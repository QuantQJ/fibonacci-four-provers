"""Generate the source comparison from the catalog, prover sources, and build records."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re

LIB = Path(__file__).resolve().parent
ROOT = LIB.parent
EVIDENCE = LIB / "evidence" / "2026-12-03"
SYSTEMS = ("lean4", "coq", "isabelle", "hol_light")
LABELS = ("Lean", "Rocq", "Isabelle", "HOL Light")
DECLARATION = {
    "lean4": r"^(?:@\[[^\n]*?\]\s*)?(?:theorem|lemma)\s+(\w+)",
    "coq": r"^(?:Theorem|Lemma|Corollary|Definition)\s+(\w+)",
    "isabelle": r"^(?:lemma|lemmas|theorem|corollary)\s+(\w+)",
    "hol_light": r"^let\s+(\w+)\b",
}
NEXT = {
    "lean4": r"^(?:@\[|(?:private|protected|theorem|lemma|def|abbrev|namespace|end|variable|section|open|set_option|instance|attribute)\b)",
    "isabelle": r"^(?:lemma|lemmas|theorem|corollary|definition|primrec|fun|locale|end|begin|interpretation|abbreviation|declare|function|termination|type_synonym|section|text)\b",
}


def masked_comments(source, system):
    """Replace comment characters with spaces so source coordinates survive."""
    opener, closer = ("/-", "-/") if system == "lean4" else ("(*", "*)")
    tokens = [re.escape(opener), re.escape(closer)]
    if system == "lean4":
        tokens.append(r"--[^\n]*")
    depth = 0
    start = 0
    pieces = []

    def blank(s):
        return re.sub(r"[^\n]", " ", s)

    for token in re.finditer("|".join(tokens), source):
        between = source[start:token.start()]
        pieces.append(blank(between) if depth else between)
        pieces.append(blank(token.group()))
        if token.group() == opener:
            depth += 1
        elif token.group() == closer:
            depth -= 1
        start = token.end()
    if depth:
        raise ValueError("Unbalanced block comment")
    return "".join(pieces) + source[start:]


def proof_bounds(system, block):
    """Offsets of the first proof token and the end of the proof in a declaration."""
    if system == "hol_light":
        end = block.index(";;") + 2
        # For a prove call the tactic follows the quoted goal. Other bindings
        # construct the theorem by applying rules or theorem-producing functions.
        goal = re.match(r"let\s+\w+\s*=\s*prove\s*\(\s*`[^`]*`\s*,\s*", block[:end], re.S)
        start = goal.end() if goal else re.search(r"=\s*", block).end()
        return start, end
    if system == "coq":
        next_decl = re.search(DECLARATION[system], block[1:], re.M)
        if next_decl:
            block = block[:next_decl.start() + 1]
        start = re.search(r"\bProof\b", block)
        end = re.search(r"\b(?:Qed|Defined)\.", block)
        if not (start and end and start.start() < end.start()):
            raise ValueError("Missing Rocq proof delimiters")
        return start.start(), end.end()
    if system == "isabelle" and block.startswith("lemmas "):
        return None, None
    boundary = re.search(NEXT[system], block[block.index("\n") + 1:], re.M)
    if boundary:
        block = block[:block.index("\n") + 1 + boundary.start()]
    if system == "isabelle":
        # Mask quoted propositions, including ones spanning several lines.
        visible = re.sub(r'"[^"]*"', lambda m: re.sub(r"[^\n]", " ", m[0]), block)
        start = re.search(r"\b(?:proof|by|using|unfolding|apply)\b", visible)
    else:
        # A local let in a proposition can itself contain :=.
        depth = 0
        local_let = False
        start = None
        for token in re.finditer(r"[({⦃⟨\[]|[)}⦄⟩\]]|\blet\b|:=", block):
            value = token.group()
            if value in "({⦃⟨[":
                depth += 1
            elif value in ")}⦄⟩]":
                depth -= 1
            elif not depth and value == "let":
                local_let = True
            elif not depth and value == ":=":
                if not local_let:
                    start = token
                    break
                local_let = False
    if not start:
        raise ValueError("Missing proof opener")
    return start.start(), len(block.rstrip())


def source_links(config, system, names):
    source = ROOT / config["source"]
    code = masked_comments(source.read_text(), system)
    declarations = {}
    wanted = set(names)
    for found in re.finditer(DECLARATION[system], code, re.M):
        name = found[1]
        if name not in wanted:
            continue
        if name in declarations:
            raise ValueError(f"Ambiguous {name} in {source}")
        offset = found.start()
        line = code.count("\n", 0, offset) + 1
        block = code[offset:]
        try:
            start, end = proof_bounds(system, block)
        except (ValueError, AttributeError) as error:
            raise ValueError(f"{source}:{line} ({name}): {error}") from error
        length = "alias" if start is None else str(1 + block.count("\n", start, end))
        link = f"{os.path.relpath(source, LIB)}#L{line}"
        declarations[name] = (link, length)
    if missing := wanted - declarations.keys():
        raise ValueError(f"Missing from {source}: {sorted(missing)}")
    return declarations


def table(columns):
    return ["| " + " | ".join(columns) + " |", "|" + "---|" * len(columns)]


def row(cells):
    return "| " + " | ".join(cells) + " |"


def library_collections(catalog):
    """Collections of the four-prover library; scoped layers such as the RH interface are listed apart."""
    return {name: item for name, item in catalog.items() if "verification_scope" not in item}


def render():
    catalog = library_collections(json.loads((LIB / "catalog.json").read_text()))
    mappings = json.loads((LIB / "hol_correspondences.json").read_text())
    if mappings.keys() - catalog.keys():
        raise ValueError("Unrecognized collection in HOL Light correspondences")
    out = ["# Theorem source comparison", "",
           "Open a cell to read its declaration. Each cell gives the source line and the physical length of the proof in lines. The count starts at the Lean assignment, the Rocq proof opener, the first Isabelle proof command, or the HOL Light tactic or theorem-producing expression. It includes intervening blank lines. Isabelle aliases link to the declaration that instantiates the result.", "",
           "The catalog records Lean, Rocq and Isabelle declaration names, including aliases in the original Fibonacci collection. HOL Light links follow the explicit correspondence file. They identify the same mathematical result on the shared domain, sometimes with different hypotheses, encodings or indexing. **Unmapped** means that this index has no recorded correspondence for the row. **No port** means the collection has no HOL Light suite in the catalog.", "",
           "The [coverage notes](../COVERAGE.md) explain the index shift in Cassini and how the original four implementations express matrix inversion.", "",
           "## Collection build times", "",
           "Elapsed seconds for the recorded prover command, including startup and dependencies loaded by that command. Runs can overlap and use preinstalled toolchains. Each value opens its verifier record. A dash indicates a system outside the collection.", "",
           *table(["Collection", *LABELS])]
    inventories = {}
    for suite, item in catalog.items():
        cells = [f"[{suite}](#{suite})"]
        for system in SYSTEMS:
            cfg = item["systems"].get(system)
            if cfg is None:
                cells.append("—")
                continue
            record = EVIDENCE / suite / (system + ".json")
            report = json.loads(record.read_text())
            digest = hashlib.sha256((ROOT / cfg["source"]).read_bytes()).hexdigest()
            if report["status"] != "verified" or digest != report["source_sha256"]:
                raise ValueError(f"Stale or unsuccessful evidence in {record}")
            elapsed = report.get("build_seconds")
            label = "Unmeasured" if elapsed is None else f"{elapsed:.3f} s"
            cells.append(f"[{label}]({record.relative_to(LIB)})")
        out.append(row(cells))
        cfg = item["systems"].get("hol_light")
        if cfg:
            inventories[suite] = source_links(cfg, "hol_light", cfg["audit"])
    out += ["", "## Four-prover coverage", "",
            "Each row counts shared Lean, Rocq and Isabelle statements in one collection. A four-prover row also links to a corresponding audited HOL Light conclusion.", "",
            *table(["Collection", "Shared statements", "Four linked proofs", "Awaiting a HOL Light link"])]
    total_shared = total_linked = 0
    for suite, item in catalog.items():
        names = {name.rsplit(".", 1)[-1] for name in item["systems"]["lean4"]["audit"]}
        shared = len(names)
        linked = len(names.intersection(mappings.get(suite, {})))
        total_shared += shared
        total_linked += linked
        out.append(row([f"[{suite}](#{suite})", str(shared), str(linked), str(shared - linked)]))
    out.append(row(["**Total**", str(total_shared), str(total_linked), str(total_shared - total_linked)]))
    for suite, item in catalog.items():
        systems = item["systems"]
        names = [qual.rsplit(".", 1)[-1] for qual in systems["lean4"]["audit"]]
        aliases = item.get("theorem_aliases", {})
        actual = {}
        for system in SYSTEMS[:3]:
            renames = aliases.get(system, {})
            if renames.keys() - set(names):
                raise ValueError(f"Unknown {system} alias in {suite}")
            actual[system] = {name: renames.get(name, name) for name in names}
            audited = {qual.rsplit(".", 1)[-1] for qual in systems[system]["audit"]}
            if set(actual[system].values()) != audited or len(audited) != len(names):
                raise ValueError(f"Unaligned {system} names in {suite}")
        matches = mappings.get(suite, {})
        additional_lean = [name.rsplit(".", 1)[-1] for name in systems["lean4"].get("additional_audit", [])]
        if matches.keys() - set(names) - set(additional_lean):
            raise ValueError(f"Unknown theorem correspondence in {suite}")
        links = {s: source_links(systems[s], s, actual[s].values()) for s in SYSTEMS[:3]}
        out += ["", f"## {suite}", "", item["title"] + ".", "",
                *table(["Theorem", *LABELS])]
        for name in names:
            cells = [f"`{name}`"]
            for system, src in links.items():
                declaration = actual[system][name]
                path, length = src[declaration]
                label = f"`{declaration}` · " if declaration != name else ""
                cells.append(f"[{label}L{path.split('#L')[-1]} · {length}]({path})")
            hol = matches.get(name)
            if hol:
                path, length = inventories[suite][hol]
                cells.append(f"[`{hol}` · L{path.split('#L')[-1]} · {length}]({path})")
            else:
                cells.append("Unmapped" if suite in inventories else "No port")
            out.append(row(cells))
        if additional_lean:
            extra = source_links(systems["lean4"], "lean4", additional_lean)
            additional_isabelle = systems["isabelle"].get("additional_audit", [])
            if set(additional_isabelle) - set(additional_lean):
                raise ValueError(f"Unaligned additional Isabelle declarations in {suite}")
            isabelle_links = source_links(systems["isabelle"], "isabelle", additional_isabelle)
            out += ["", "### Additional declarations", "",
                    *table(["Theorem", "Lean", "Isabelle", "HOL Light"])]
            for name, (path, length) in extra.items():
                hol = matches.get(name)
                cell = "Unmapped"
                if hol:
                    hol_path, hol_length = inventories[suite][hol]
                    cell = f"[`{hol}` · {hol_length}]({hol_path})"
                isa_cell = "Unmapped"
                if name in isabelle_links:
                    isa_path, isa_length = isabelle_links[name]
                    isa_cell = f"[L{isa_path.split('#L')[-1]} · {isa_length}]({isa_path})"
                out.append(row([f"`{name}`", f"[L{path.split('#L')[-1]} · {length}]({path})", isa_cell, cell]))
    out += ["", "## HOL Light conclusion inventory", "",
            "Every name below has a kernel record checking both the conclusion and the empty hypothesis list. The inventory includes helper theorems and results that can cover more than one shared statement.", ""]
    for suite, proofs in inventories.items():
        out += [f"### {catalog[suite]['title']}", "", *table(["HOL Light declaration", "Proof lines"])]
        for name, (path, length) in proofs.items():
            out.append(row([f"[`{name}`]({path})", length]))
        out.append("")
    out.append("Regenerate with `python3 library/theorem_index.py`. Use `--check` to detect stale output.")
    return "\n".join(out) + "\n"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    target = LIB / "THEOREMS.md"
    content = render()
    if args.check:
        if not target.exists() or target.read_text() != content:
            raise SystemExit("The theorem source comparison needs regeneration")
    else:
        target.write_text(content)
