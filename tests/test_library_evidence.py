import hashlib
import json
import os
from pathlib import Path
import re
import unittest

from library.theorem_index import DECLARATION, EVIDENCE, LIB, ROOT, SYSTEMS, library_collections


class LibraryEvidenceTests(unittest.TestCase):
    def setUp(self):
        everything = json.loads((LIB / "catalog.json").read_text())
        self.catalog = library_collections(everything)
        self.scoped = {name: item for name, item in everything.items() if name not in self.catalog}

    def test_build_reports_match_sources_and_collection_summaries(self):
        self.check_build_reports(EVIDENCE)
        if fresh := os.environ.get("FIBONACCI_FRESH_LEDGER"):
            self.check_build_reports(Path(fresh))

    def test_scoped_layer_reports_match_sources(self):
        self.check_build_reports(LIB / "evidence" / "2026-12-04", self.scoped)

    def check_build_reports(self, ledger, collections=None):
        for suite, item in (self.catalog if collections is None else collections).items():
            directory = ledger / suite
            summary = json.loads((directory / "summary.json").read_text())
            systems = item["systems"]
            self.assertEqual(set(summary["systems"]), set(systems), suite)
            self.assertEqual(summary["verified_systems"], len(systems), suite)
            for system, config in systems.items():
                with self.subTest(suite=suite, system=system):
                    report = json.loads((directory / (system + ".json")).read_text())
                    self.assertEqual(report, summary["systems"][system])
                    self.assertEqual((report["example"], report["system"]), (suite, system))
                    self.assertEqual((report["status"], report["exit_code"]), ("verified", 0))
                    source_hash = hashlib.sha256((ROOT / config["source"]).read_bytes()).hexdigest()
                    self.assertEqual(report["source_sha256"], source_hash)
                    log_path = directory / (system + ".log")
                    self.assertEqual(Path(report["log"]).name, log_path.name)
                    self.assertGreater(log_path.stat().st_size, 0)
                    if system == "hol_light":
                        self.assertRegex(log_path.read_text(),
                                         r"(?m)^(?:#[ \t]*)?FIBONACCI_HOL_CHECK_PASSED[ \t]*$")

    def test_matrix_links_resolve_to_the_expected_declarations(self):
        matrix = (LIB / "THEOREMS.md").read_text()
        hol = json.loads((LIB / "hol_correspondences.json").read_text())
        for suite, item in self.catalog.items():
            systems = item["systems"]
            aliases = item.get("theorem_aliases", {})
            section = matrix.split(f"\n## {suite}\n", 1)[1].split("\n## ", 1)[0]
            main_table = section.split("\n### ", 1)[0]
            rows = dict(re.findall(r"^\| `(\w+)` \| (.*)$", main_table, re.M))
            names = [name.rsplit(".", 1)[-1] for name in systems["lean4"]["audit"]]
            self.assertEqual(set(rows), set(names), suite)
            sources = {s: (ROOT / cfg["source"]).read_text().splitlines() for s, cfg in systems.items()}
            for name in names:
                with self.subTest(suite=suite, theorem=name):
                    cells = rows[name].removesuffix(" |").split(" | ")
                    self.assertEqual(len(cells), len(SYSTEMS))
                    for system, cell in zip(SYSTEMS, cells):
                        expected = aliases.get(system, {}).get(name, name)
                        if system == "hol_light":
                            expected = hol.get(suite, {}).get(name)
                            if expected is None:
                                self.assertIn(cell, ("Unmapped", "No port"))
                                continue
                        target = re.search(r"\]\(([^)]+)#L(\d+)\)$", cell)
                        self.assertIsNotNone(target, cell)
                        path, line = target.groups()
                        self.assertEqual((LIB / path).resolve(), (ROOT / systems[system]["source"]).resolve())
                        position = int(line)
                        self.assertGreaterEqual(position, 1)
                        self.assertLessEqual(position, len(sources[system]))
                        declaration = re.match(DECLARATION[system], sources[system][position - 1])
                        self.assertIsNotNone(declaration, cell)
                        self.assertEqual(declaration[1], expected)
