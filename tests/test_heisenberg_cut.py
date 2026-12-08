"""Pytest zero-float exact verification suite for ARR-2025-1Q29S482V08T1VV0 (v2)."""
from __future__ import annotations

import pathlib
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "src"))

import ast_zero_float_audit
import exact_verify


def test_ast_zero_float_compliance() -> None:
    violations = ast_zero_float_audit.run_audit(ROOT)
    assert violations == [], f"Zero-float violations: {violations}"


def test_suite_1_tridiagonal_determinants() -> None:
    res = exact_verify.verify_suite_1_tridiagonal_determinants()
    assert res["status"] == "PASS"
    assert res["checked_eps"] == [1, 2, 3, 4, 5, 6]


def test_suite_2_rank1_factorization_and_zeno() -> None:
    res = exact_verify.verify_suite_2_rank1_factorization_and_zeno()
    assert res["status"] == "PASS"
    assert res["rank1_det_remainder"] == 0
    assert res["c_plus_factor_remainder"] == 0
    assert res["c_minus_factor_remainder"] == 0
    assert res["zeno_numerator_remainder"] == 0


def test_suite_3_topological_zero_mode() -> None:
    res = exact_verify.verify_suite_3_topological_zero_mode()
    assert res["status"] == "PASS"


def test_suite_4_qubit_sandwich_and_dual_rail() -> None:
    res = exact_verify.verify_suite_4_qubit_sandwich_and_dual_rail()
    assert res["status"] == "PASS"
    assert res["sandwich_verified"] is True
    assert res["dual_rail_trace_preserving"] is True


def test_suite_5_bohr_operator_system_vs_subalgebra() -> None:
    res = exact_verify.verify_suite_5_bohr_operator_system_vs_subalgebra()
    assert res["status"] == "PASS"
    assert res["counterexample_closed"] is False
    assert res["clustered_closed"] is True


def test_suite_6_comoving_window_and_floors() -> None:
    res = exact_verify.verify_suite_6_comoving_window_and_floors()
    assert res["status"] == "PASS"
    assert res["vanishing_distance_eps0"] == "20"


def test_lean_audit_file_and_declaration_count() -> None:
    audit_path = ROOT / "lean" / "AuditAxioms.lean"
    text = audit_path.read_text(encoding="utf-8")
    lines = [ln.strip() for ln in text.splitlines() if ln.strip().startswith("#print axioms ")]
    assert len(lines) == 36
    lean_text = (ROOT / "lean" / "HeisenbergCutResourceBoundary.lean").read_text(encoding="utf-8")
    assert "sorry" not in lean_text
    assert "native_decide" not in lean_text
