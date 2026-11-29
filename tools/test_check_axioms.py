"""Regression tests for canonical names in Lean axiom reports. Author: codex."""
import unittest

from check_axioms import check_log


def reports(*names):
    return "".join(f"'{name}' does not depend on any axioms\n" for name in names)


class AxiomReportTests(unittest.TestCase):
    def test_wrapped_list_prime_and_axiom_free_report(self):
        log = "'A.x'' depends on axioms: [propext,\n Classical.choice, Quot.sound]\n" + reports("B.y")
        self.assertEqual(check_log(["B.y", "A.x'"], log)[1], [])

    def test_reexport_repeats_canonical_name(self):
        failures = check_log(["Sec2.f", "Sec5.f"], reports("Sec2.f", "Sec2.f"))[1]
        self.assertIn("1 missing report(s) for Sec5.f", failures)
        self.assertIn("1 unexpected report(s) for Sec2.f", failures)

    def test_same_count_distinct_but_wrong_declaration(self):
        self.assertTrue(check_log(["A", "B"], reports("A", "C"))[1])

    def test_repeated_request_even_if_reports_match(self):
        self.assertTrue(check_log(["A", "A"], reports("A", "A"))[1])

    def test_missing_and_empty(self):
        self.assertTrue(check_log(["A"], "")[1])
        self.assertTrue(check_log([], "")[1])

    def test_nonstandard_axiom_and_diagnostics(self):
        for log in ["'A' depends on axioms: [Custom.axiom]\n",
                    reports("A") + "warning: sample\n",
                    reports("A") + "error: sample\n"]:
            with self.subTest(log=log):
                self.assertTrue(check_log(["A"], log)[1])


if __name__ == "__main__":
    unittest.main()
