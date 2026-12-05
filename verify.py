#!/usr/bin/env python3
"""Fresh, source-specific prover builds. Run only trusted local proof projects."""

from __future__ import annotations
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import time
from datetime import datetime, timezone

ROOT = Path(__file__).resolve().parent
EXAMPLES = json.loads((ROOT / "library/catalog.json").read_text())
SOURCES = {s: spec["source"] for s, spec in EXAMPLES["fibonacci"]["systems"].items()}


def summarize(systems):
    required = ("lean4", "coq", "isabelle")
    return {
        "systems": systems,
        "verified_systems": sum(
            s.get("status") == "verified" for s in systems.values()
        ),
        "triple_certified": all(
            systems.get(k, {}).get("status") == "verified" for k in required
        ),
        "meaning": "Each named source built successfully; see COVERAGE.md for shared statements and assumptions.",
    }


def run(command, cwd, timeout, input_text=None):
    result = subprocess.run(
        command,
        cwd=cwd,
        input=input_text,
        text=True,
        capture_output=True,
        timeout=timeout,
    )
    return result.returncode, result.stdout + "\n" + result.stderr


def without_comments(text, opening, closing):
    # Nested block comments used by all four source languages.
    depth, i, out = 0, 0, []
    while i < len(text):
        if text.startswith(opening, i):
            depth += 1
            i += len(opening)
        elif depth and text.startswith(closing, i):
            depth -= 1
            i += len(closing)
        else:
            if not depth:
                out.append(text[i])
            i += 1
    if depth:
        raise ValueError("unterminated source comment")
    return "".join(out)


def lean_audits_pass(log, names):
    reports = re.findall(
        r"^'(.+?)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",
        log, re.M,
    )
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    return bool(names) and [name for name, _ in reports] == names and all(
        all(axiom.strip() in allowed for axiom in axioms.split(",") if axiom.strip())
        for _, axioms in reports
    )


def verify_system(
    system,
    *,
    lean_project=None,
    output=None,
    timeout=300,
    root=ROOT,
    example="fibonacci",
):
    config = EXAMPLES[example]["systems"][system]
    source = Path(root) / config["source"]
    result = {
        "status": "error",
        "source": str(source),
        "system": system,
        "example": example,
        "checked_at": datetime.now(timezone.utc).isoformat(),
    }
    log = ""
    try:
        data = source.read_bytes()
        result["source_sha256"] = hashlib.sha256(data).hexdigest()
        code = without_comments(
            data.decode(),
            "/-" if system == "lean4" else "(*",
            "-/" if system == "lean4" else "*)",
        )
        forbidden = {
            "lean4": r"\b(sorry|admit|axiom)\b",
            "coq": r"\b(Admitted|Admit|Axiom|Parameter|Conjecture)\b",
            "isabelle": r"\b(sorry|oops|axiomatization|oracle)\b",
            "hol_light": r"\b(new_axiom|mk_thm|new_oracle)\b",
        }
        if re.search(forbidden[system], code):
            raise ValueError(
                "unfinished proof or additional axiom declaration in source"
            )
        with tempfile.TemporaryDirectory(prefix="fibonacci-check-") as tmp:
            tmp = Path(tmp)
            if system == "lean4":
                lake = os.environ.get("LAKE_BIN", "lake")
                cwd = Path(
                    lean_project or os.environ.get("LEAN_PROJECT", Path(root) / "Lean")
                ).resolve()
                pin = (Path(root) / "Lean/lean-toolchain").read_text().strip()
                if (cwd / "lean-toolchain").read_text().strip() != pin:
                    raise ValueError(
                        "Lean project toolchain does not match pinned version"
                    )
                manifest = json.loads((cwd / "lake-manifest.json").read_text())
                mathlib = next(
                    p for p in manifest["packages"] if p["name"] == "mathlib"
                )
                if mathlib["rev"] != "56a005855ea17e0b0958f73ec801ae140b0a1679":
                    raise ValueError("Mathlib revision differs from the reference pin")
                result["dependency_manifest_sha256"] = hashlib.sha256(
                    (cwd / "lake-manifest.json").read_bytes()
                ).hexdigest()
                names = config["audit"] + config.get("additional_audit", [])
                audit = "\n".join("#print axioms " + n for n in names)
                target = tmp / "Fibonacci.lean"
                target.write_text(data.decode() + "\n" + audit + "\n")
                command = [lake, "env", "lean", str(target)]
                version_command = [lake, "env", "lean", "--version"]
            elif system == "coq":
                coqc = os.environ.get("COQC_BIN", "coqc")
                cwd = tmp
                target = tmp / "Fibonacci.v"
                names = config["audit"]
                target.write_text(
                    data.decode()
                    + "\n"
                    + "\n".join("Print Assumptions " + n + "." for n in names)
                    + "\n"
                )
                command = [coqc, str(target)]
                version_command = [coqc, "--version"]
            elif system == "isabelle":
                isabelle = os.environ.get("ISABELLE_BIN", "isabelle")
                cwd = tmp
                theory = config["theory"]
                (tmp / (theory + ".thy")).write_bytes(data)
                session_theory = theory
                if audited := config.get("audit", []) + config.get("additional_audit", []):
                    session_theory = "Theorem_Audit"
                    declarations = " ".join(f"{theory}.{name}" for name in audited)
                    (tmp / (session_theory + ".thy")).write_text(
                        f"theory {session_theory} imports {theory} begin\n"
                        f"lemmas checked_declarations = {declarations}\nend\n"
                    )
                (tmp / "ROOT").write_text(
                    f"session {json.dumps('Library_' + example)} = HOL +\n  options [quick_and_dirty = false]\n  theories {session_theory}\n"
                )
                command = [isabelle, "build", "-c", "-D", str(tmp)]
                version_command = [isabelle, "version"]
            else:
                hol = os.environ.get("HOL_LIGHT_BIN", "hol.sh")
                cwd = tmp
                target = tmp / source.name
                target.write_bytes(data)
                command = [hol]
                version_command = [hol, "-version"]
            rc, version = run(version_command, cwd, 30)
            if rc:
                raise RuntimeError("prover version command failed: " + version)
            result["version"] = version.strip()
            if system == "lean4" and "4.35.0" not in version:
                raise ValueError("unexpected Lean executable version")
            if system == "coq" and "9.1.1" not in version:
                raise ValueError("expected Rocq 9.1.1")
            if system == "isabelle" and "Isabelle2025-2" not in version:
                raise ValueError("expected Isabelle2025-2")
            result["command"] = command
            stdin = None
            if system == "hol_light":
                checks = [
                    f"(aconv (concl {name}) `{statement}` && hyp {name} = [])"
                    for name, statement in config["audit"].items()
                ]
                if not checks:
                    raise ValueError("missing HOL Light theorem audits")
                condition = " && ".join(checks)
                stdin = (
                    f"loadt {json.dumps(str(target))};;\n"
                    f'let _ = if {condition} then print_endline "FIBONACCI_HOL_CHECK_PASSED" '
                    'else failwith "unexpected theorem conclusion or hypotheses";;\n'
                )
            build_start = time.monotonic()
            rc, log = run(command, cwd, timeout, stdin)
            result["build_seconds"] = round(time.monotonic() - build_start, 3)
            result["exit_code"] = rc
            failed = (
                rc != 0
                or re.search(r"declaration uses .sorry.|sorryAx", log) is not None
            )
            if system == "lean4" and not failed:
                failed = not lean_audits_pass(log, names)
            if system == "coq" and not failed:
                allowed = {
                    "ClassicalDedekindReals.sig_not_dec",
                    "ClassicalDedekindReals.sig_forall_dec",
                    "FunctionalExtensionality.functional_extensionality_dep",
                }
                if config.get("classical_logic") is True:
                    allowed.add("Classical_Prop.classic")
                result["allowed_standard_assumptions"] = sorted(allowed)
                assumptions = set(re.findall(r"^([^\W\d][\w.']*)\s*:", log, re.M)) - {
                    "Axioms"
                }
                audit_count = len(
                    re.findall(r"^Axioms:|^Closed under the global context", log, re.M)
                )
                failed = audit_count != len(names) or bool(assumptions - allowed)
                result["assumptions"] = sorted(assumptions)
            if system == "hol_light":
                failed = (
                    failed
                    or not re.search(
                        r"^(?:#[ \t]*)?FIBONACCI_HOL_CHECK_PASSED[ \t]*$", log, re.M
                    )
                    or bool(re.search(r"Exception:|Error:|Error in included file", log))
                )
            result["status"] = "failed" if failed else "verified"
            if failed:
                result["reason"] = log[-5000:]
    except subprocess.TimeoutExpired as e:
        result.update(status="timeout", reason=f"prover exceeded {e.timeout} seconds")
        log = str(e.stdout or "") + "\n" + str(e.stderr or "")
    except (OSError, ValueError, RuntimeError, StopIteration, KeyError) as e:
        result.update(status="error", reason=str(e))
    if output:
        output = Path(output)
        output.mkdir(parents=True, exist_ok=True)
        (output / (system + ".log")).write_text(log)
        result["log"] = str(output / (system + ".log"))
        (output / (system + ".json")).write_text(json.dumps(result, indent=2) + "\n")
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--example", choices=list(EXAMPLES), default="fibonacci")
    parser.add_argument(
        "--list", action="store_true", help="list examples and available backends"
    )
    parser.add_argument("--lean-project")
    parser.add_argument("--output", default="verification-output")
    parser.add_argument("--timeout", type=int, default=300)
    parser.add_argument(
        "--systems",
        nargs="+",
        choices=list(SOURCES),
        default=None,
    )
    args = parser.parse_args()
    if args.list:
        for key, config in EXAMPLES.items():
            print(f"{key}: {config['title']} ({', '.join(config['systems'])})")
        return 0
    systems = args.systems or ["lean4", "coq", "isabelle"]
    unsupported = set(systems) - set(EXAMPLES[args.example]["systems"])
    if unsupported:
        parser.error(
            "No source for selected example/backend: " + ", ".join(sorted(unsupported))
        )
    results = {
        s: verify_system(
            s,
            lean_project=args.lean_project,
            output=args.output,
            timeout=args.timeout,
            example=args.example,
        )
        for s in systems
    }
    summary = summarize(results)
    summary["example"] = args.example
    summary["meaning"] = (
        "Selected source builds and declared dependency audits passed only where status is verified. See library/README.md and COVERAGE.md for statement coverage."
    )
    Path(args.output).mkdir(parents=True, exist_ok=True)
    (Path(args.output) / "summary.json").write_text(
        json.dumps(summary, indent=2) + "\n"
    )
    print(json.dumps(summary, indent=2))
    return 0 if all(r["status"] == "verified" for r in results.values()) else 1


if __name__ == "__main__":
    raise SystemExit(main())
