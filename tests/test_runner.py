import importlib.util
import json
import os
import subprocess
import sys
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

spec = importlib.util.spec_from_file_location(
    "runner", Path(__file__).resolve().parents[1] / "verify.py"
)
runner = importlib.util.module_from_spec(spec)
spec.loader.exec_module(runner)


class RunnerTests(unittest.TestCase):
    def test_all_named_systems_required(self):
        for failed in ["lean4", "coq", "isabelle"]:
            systems = {
                s: {"status": "verified"}
                for s in ["lean4", "coq", "isabelle", "hol_light"]
            }
            systems[failed] = {"status": "created"}
            self.assertFalse(runner.summarize(systems)["triple_certified"])
        self.assertTrue(
            runner.summarize(
                {s: {"status": "verified"} for s in ["lean4", "coq", "isabelle"]}
            )["triple_certified"]
        )

    def test_full_rebuild_preserves_failed_run_and_ignores_old_success(self):
        with tempfile.TemporaryDirectory() as temp:
            output = Path(temp)
            old = output / "run-old"
            old.mkdir()
            (old / "inventory.json").write_text('{"verified_builds": 36}')
            result = subprocess.run(
                [sys.executable, str(runner.ROOT / "reproducibility/check.py"), temp],
                env={**os.environ, "LEAN_PROJECT": str(runner.ROOT / "Lean"),
                     "LAKE_BIN": str(output / "missing-lake")},
                capture_output=True, text=True,
            )
            self.assertEqual(result.returncode, 1)
            fresh, = set(output.iterdir()) - {old}
            report = json.loads((fresh / "fibonacci/lean4.json").read_text())
            self.assertEqual(report["status"], "error")
            self.assertIn("missing-lake", report["reason"])
            self.assertFalse((fresh / "inventory.json").exists())
            self.assertTrue((old / "inventory.json").is_file())

    def test_stale_compiled_file_does_not_pass(self):
        with tempfile.TemporaryDirectory() as d:
            root = Path(d)
            (root / "Coq").mkdir()
            (root / runner.SOURCES["coq"]).write_text(
                "Lemma demo : True. Proof. exact I. Qed."
            )
            (root / "Coq/Fibonacci_Diagonalization.vo").write_bytes(b"stale")
            with patch.dict("os.environ", {"COQC_BIN": "/missing/compiler"}):
                self.assertEqual(
                    runner.verify_system("coq", root=root)["status"], "error"
                )

    def test_additional_axiom_is_rejected(self):
        with tempfile.TemporaryDirectory() as d:
            root = Path(d)
            (root / "Coq").mkdir()
            (root / runner.SOURCES["coq"]).write_text("Axiom invented : False.")
            with patch.object(runner, "run") as run:
                result = runner.verify_system("coq", root=root)
            run.assert_not_called()
            self.assertEqual(result["status"], "error")

    def test_conjecture_cannot_supply_a_proof(self):
        with tempfile.TemporaryDirectory() as d:
            root = Path(d)
            (root / "Coq").mkdir()
            names = [
                "phi_sq",
                "binet_formula",
                "lucas_binet_formula",
                "cassini_identity",
                "pell_lucas_identity",
                "q_matrix_fibonacci",
            ]
            code = "Conjecture accidental_assumption : False.\n" + "\n".join(
                "Theorem " + n + " : False. Proof. exact accidental_assumption. Qed."
                for n in names
            )
            (root / runner.SOURCES["coq"]).write_text(code)
            with patch.object(
                runner,
                "run",
                side_effect=[
                    (0, "The Rocq Prover, version 9.1.1"),
                    (0, "Axioms:\naccidental_assumption : False\n" * 6),
                ],
            ):
                self.assertNotEqual(
                    runner.verify_system("coq", root=root)["status"], "verified"
                )

    def test_selected_example_checks_its_own_declarations(self):
        with tempfile.TemporaryDirectory() as d:
            root = Path(d)
            source = root / "library/pell/Rocq/Example.v"
            source.parent.mkdir(parents=True)
            source.write_text("From Stdlib Require Import Reals.")

            def fake_run(command, cwd, timeout, input_text=None):
                if "--version" in command:
                    return 0, "The Rocq Prover, version 9.1.1"
                text = Path(command[-1]).read_text()
                self.assertIn("Print Assumptions norm_composition.", text)
                self.assertIn("Print Assumptions pell_two_signed.", text)
                self.assertNotIn("Print Assumptions binet_formula.", text)
                return 0, "Closed under the global context\n" * text.count("Print Assumptions ")

            with patch.object(runner, "run", side_effect=fake_run):
                result = runner.verify_system("coq", root=root, example="pell")
            self.assertEqual(result["status"], "verified")
            self.assertEqual(result["example"], "pell")

    def test_missing_selected_audit_fails(self):
        expected = len(runner.EXAMPLES["pell"]["systems"]["coq"]["audit"])
        with tempfile.TemporaryDirectory() as d:
            root = Path(d)
            source = root / "library/pell/Rocq/Example.v"
            source.parent.mkdir(parents=True)
            source.write_text("From Stdlib Require Import Reals.")
            with patch.object(
                runner,
                "run",
                side_effect=[
                    (0, "The Rocq Prover, version 9.1.1"),
                    (0, "Closed under the global context\n" * (expected - 1)),
                ],
            ):
                result = runner.verify_system("coq", root=root, example="pell")
            self.assertEqual(result["status"], "failed")

    def test_lean_accepts_axiom_free_theorems_and_checks_names(self):
        log = ("'A.base' does not depend on any axioms\n"
               "'A.step' depends on axioms: [propext, Quot.sound]\n")
        names = ["A.base", "A.step"]
        self.assertTrue(runner.lean_audits_pass(log, names))
        self.assertFalse(runner.lean_audits_pass(log, ["A.base", "A.other"]))
        self.assertFalse(runner.lean_audits_pass(log.replace("Quot.sound", "extra"), names))

    def test_hol_audits_selected_closed_theorems(self):
        def fake_run(command, cwd, timeout, input_text=None):
            if input_text is None:
                return 0, "HOL Light"
            for name in ["TEN_TERM_WINDOW", "FIB_TEN_WINDOW", "LUCAS_TEN_WINDOW"]:
                self.assertIn("aconv (concl " + name + ")", input_text)
                self.assertIn("hyp " + name + " = []", input_text)
            self.assertNotIn("CROSS_KERNEL_CERTIFIED", input_text)
            return 0, "Exception: Failure wrong statement"

        with patch.object(runner, "run", side_effect=fake_run):
            result = runner.verify_system("hol_light", example="sequence")
        self.assertEqual(result["status"], "failed")

    def test_hol_accepts_multiline_prompt_and_rejects_echo(self):
        for text, expected in [
            ("#   FIBONACCI_HOL_CHECK_PASSED\n", "verified"),
            ('# print_endline "FIBONACCI_HOL_CHECK_PASSED";;', "failed"),
        ]:
            with patch.object(runner, "run", side_effect=[(0, "HOL Light"), (0, text)]):
                result = runner.verify_system("hol_light", example="sequence")
            self.assertEqual(result["status"], expected)

    def test_hyphenated_example_session_is_quoted(self):
        with tempfile.TemporaryDirectory() as d:
            root = Path(d)
            source = root / "library/rh-interface/Isabelle/Example.thy"
            source.parent.mkdir(parents=True)
            source.write_text("theory Example imports Main begin end")

            def fake_run(command, cwd, timeout, input_text=None):
                if command[-1] == "version":
                    return 0, "Isabelle2025-2"
                self.assertIn(
                    'session "Library_rh-interface" = HOL',
                    (Path(cwd) / "ROOT").read_text(),
                )
                return 0, "Finished"

            with patch.object(runner, "run", side_effect=fake_run):
                result = runner.verify_system(
                    "isabelle", root=root, example="rh-interface"
                )
            self.assertEqual(result["status"], "verified")

    def test_classical_logic_is_explicit_per_example(self):
        for example, expected in [("pell", "failed"), ("rh-decay", "verified")]:
            with self.subTest(example=example), tempfile.TemporaryDirectory() as d:
                root = Path(d)
                source = root / runner.EXAMPLES[example]["systems"]["coq"]["source"]
                source.parent.mkdir(parents=True)
                source.write_text("From Stdlib Require Import Reals.")
                audit = (
                    "Axioms:\nClassical_Prop.classic : forall P : Prop, P \/ ~ P\n" * 4
                )
                with patch.object(
                    runner,
                    "run",
                    side_effect=[(0, "The Rocq Prover, version 9.1.1"), (0, audit)],
                ):
                    self.assertEqual(
                        runner.verify_system("coq", root=root, example=example)[
                            "status"
                        ],
                        expected,
                    )

    def test_nested_comment_filter(self):
        self.assertEqual(
            runner.without_comments("a (* x (* y *) z *) b", "(*", "*)"), "a  b"
        )
        with self.assertRaises(ValueError):
            runner.without_comments("(* missing", "(*", "*)")

    def test_theory_presence_does_not_pass(self):
        with tempfile.TemporaryDirectory() as d:
            root = Path(d)
            (root / "Isabelle").mkdir()
            (root / runner.SOURCES["isabelle"]).write_text(
                "theory Certification imports Main begin end"
            )
            with patch.dict("os.environ", {"ISABELLE_BIN": "/missing/isabelle"}):
                self.assertEqual(
                    runner.verify_system("isabelle", root=root)["status"], "error"
                )


if __name__ == "__main__":
    unittest.main()
