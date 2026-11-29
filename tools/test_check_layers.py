"""Regression tests for architectural boundaries. Author: codex."""
import pathlib
import tempfile
import unittest
import check_layers as layers


class LayerTests(unittest.TestCase):
    def errors(self, sources, root_extra=""):
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            for name, content in sources.items():
                path = root.joinpath(*name.split(".")).with_suffix(".lean")
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text(content)
            (root / "EVIPaper.lean").write_text(
                "\n".join("public import " + m for m in sources) + "\n" + root_extra)
            return layers.check(root)[2]

    def test_boundaries(self):
        cases = [
            ("Found.Defs.A", "Found.G.B", False),
            ("Found.G.A", "Found.Defs.B", True),
            ("Found.G.A", "Contracts.B", False),
            ("Found.G.A", "Sec2.B", False),
            ("Contracts.A", "Found.G.B", True),
            ("Contracts.A", "Sec2.B", False),
            ("Sec2.A", "Sec3.B", False),
            ("Sec3.A", "Sec2.B", True),
            ("Sec3.A", "Contracts.B", True),
            ("Sec3.A", "Inst.Sec2.B", False),
            ("Inst.Sec3.A", "Sec3.B", True),
            ("Inst.Sec3.A", "Inst.Sec2.B", True),
            ("Inst.Sec3.A", "Inst.Sec3.B", False),
            ("Inst.Sec3.A", "Contracts.B", False),
        ]
        for a, b, expected in cases:
            with self.subTest(a=a, b=b):
                errors = self.errors({"EVIPaper." + a: "import EVIPaper." + b,
                                      "EVIPaper." + b: "import Mathlib"})
                self.assertEqual(not errors, expected, errors)

    def test_cycle(self):
        errors = self.errors({"EVIPaper.Found.G.A": "import EVIPaper.Found.G.B",
                              "EVIPaper.Found.G.B": "import EVIPaper.Found.G.A"})
        self.assertTrue(any("cycle" in e for e in errors))

    def test_missing_module(self):
        errors = self.errors({"EVIPaper.Sec2.A": "import EVIPaper.Sec2.Missing"})
        self.assertTrue(any("missing module" in e for e in errors))

    def test_tokens_and_comments(self):
        clean = '/- sorry /- axiom -/ -/\n-- admit\ndef s := "unsafe"\n'
        self.assertEqual(self.errors({"EVIPaper.Sec2.A": clean}), [])
        self.assertTrue(self.errors({"EVIPaper.Sec2.A": clean + "theorem x : True := by sorry"}))
        self.assertTrue(self.errors({"EVIPaper.Sec2.A": clean}, "axiom bad : False"))

    def test_unknown_layer(self):
        self.assertTrue(self.errors({"EVIPaper.Mystery.A": "import Mathlib"}))

    def test_root_coverage(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            (root / "EVIPaper/Sec2").mkdir(parents=True)
            (root / "EVIPaper/Sec2/A.lean").write_text("import Mathlib")
            (root / "EVIPaper.lean").write_text("")
            self.assertTrue(any("not imported" in e for e in layers.check(root)[2]))


if __name__ == "__main__":
    unittest.main()
