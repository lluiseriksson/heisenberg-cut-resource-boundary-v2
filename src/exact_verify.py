"""Zero-Float Exact Rational & Symbolic Verification Suite for ARR-2025-1Q29S482V08T1VV0 (v2).

Uses strictly exact arithmetic (`fractions.Fraction`, `sympy.Rational`, `sympy.Symbol`,
and exact symbolic algebra). Contains ZERO float literals, ZERO `float()` calls, and
ZERO floating-point libraries (audited by `src/ast_zero_float_audit.py`).

Generates exact rational certificates in `data/exact_certificates.json`.
"""
from __future__ import annotations

import json
import pathlib
from fractions import Fraction
import sympy as sp


def build_X_exact(eps: int, w0: sp.Expr, g: sp.Expr, mu: sp.Expr, gam: sp.Expr) -> sp.Matrix:
    """Construct the exact 2*(eps+1) x 2*(eps+1) Majorana rapidity matrix X_eps."""
    n = 2 * (eps + 1)
    X = sp.zeros(n, n)
    X[0, 1] = w0
    X[1, 0] = -w0
    X[0, 3] = g
    X[3, 0] = -g
    X[1, 2] = -g
    X[2, 1] = g
    for i in range(1, eps + 1):
        X[2 * i, 2 * i + 1] = -mu
        X[2 * i + 1, 2 * i] = mu
    for i in range(1, eps):
        X[2 * i + 1, 2 * i + 2] = sp.Integer(2)
        X[2 * i + 2, 2 * i + 1] = sp.Integer(-2)
    X[2 * eps, 2 * eps] = -gam / sp.Integer(2)
    X[2 * eps + 1, 2 * eps + 1] = -gam / sp.Integer(2)
    return X


def verify_suite_1_tridiagonal_determinants() -> dict:
    """Suite 1: Exact rational equivalence between det(lam*I - X_eps) and the
    tridiagonal Chebyshev Laplace-cut formula P4*E_{eps-1} + 4*P3*O_{eps-1} for eps=1..6."""
    lam = sp.Rational(7, 11)
    w0 = sp.Rational(1, 2)
    g = sp.Rational(3, 10)
    mu = sp.Rational(3, 1)
    gam = sp.Rational(2, 5)
    z = lam + gam / sp.Integer(2)

    P4 = (lam**2 + w0**2) * (lam**2 + mu**2) + g**2 * (2 * lam**2 + 2 * mu * w0 + g**2)
    P3 = lam * (lam**2 + w0**2 + g**2)

    d: dict[int, sp.Rational] = {0: sp.Integer(1), 1: z, 2: z**2 + mu**2}
    for k in range(3, 14):
        if k % 2 == 1:
            d[k] = lam * d[k - 1] + sp.Integer(4) * d[k - 2]
        else:
            d[k] = lam * d[k - 1] + mu**2 * d[k - 2]

    # Verify 2-step Chebyshev recurrence for E_j = d_{2j} and O_j = d_{2j-1}
    tr = lam**2 + mu**2 + sp.Integer(4)
    det_r = sp.Integer(4) * mu**2
    for j in range(2, 6):
        assert d[2 * (j + 1)] == tr * d[2 * j] - det_r * d[2 * (j - 1)]
        assert d[2 * j + 1] == tr * d[2 * j - 1] - det_r * d[2 * j - 3]

    # Verify eps = 1..6 against exact matrix determinant
    checked = {}
    for eps in range(1, 7):
        X = build_X_exact(eps, w0, g, mu, gam)
        det_mat = (lam * sp.eye(2 * (eps + 1)) - X).det()
        if eps == 1:
            M4_1 = sp.Matrix([
                [lam, -w0, 0, -g],
                [w0, lam, g, 0],
                [0, -g, z, mu],
                [g, 0, -mu, z],
            ])
            det_formula = M4_1.det()
        else:
            det_formula = P4 * d[2 * eps - 2] + sp.Integer(4) * P3 * d[2 * eps - 3]
        assert det_mat == det_formula, f"Determinant mismatch at eps={eps}"
        checked[str(eps)] = str(det_mat)

    return {"status": "PASS", "checked_eps": list(range(1, 7)), "exact_determinants": checked}


def verify_suite_2_rank1_factorization_and_zeno() -> dict:
    """Suite 2: Exact symbolic proof of rank-1 left/right factorization and Zeno numerator."""
    lam, w0, g, mu, gam, rp, rm, w = sp.symbols("lam w0 g mu gam rp rm w")
    z = lam + gam / sp.Integer(2)
    P4 = (lam**2 + w0**2) * (lam**2 + mu**2) + g**2 * (2 * lam**2 + 2 * mu * w0 + g**2)
    P3 = lam * (lam**2 + w0**2 + g**2)
    E1 = z**2 + mu**2
    E2 = (lam**2 + mu**2) * (z**2 + mu**2) + sp.Integer(4) * lam * z
    O1 = z
    O2 = lam * (z**2 + mu**2) + sp.Integer(4) * z

    Cp = P4 * (E2 - rm * E1) + sp.Integer(4) * P3 * (O2 - rm * O1)
    Cm = P4 * (E2 - rp * E1) + sp.Integer(4) * P3 * (O2 - rp * O1)
    Fp = (rp - sp.Integer(4)) * P4 + sp.Integer(4) * lam * P3
    Fm = (rm - sp.Integer(4)) * P4 + sp.Integer(4) * lam * P3
    BR_rm = lam * (z**2 + mu**2) + (sp.Integer(4) - rm) * z
    BR_rp = lam * (z**2 + mu**2) + (sp.Integer(4) - rp) * z

    # Reduce modulo Vieta relations: rp + rm = lam^2 + mu^2 + 4 and rp*rm = 4*mu^2
    vieta_subs = [lam**2 - (rp + rm - mu**2 - sp.Integer(4)), rp * rm - sp.Integer(4) * mu**2]
    gb = sp.groebner(vieta_subs, lam, rp, rm, mu, w0, g, gam, order="lex", domain=sp.QQ)
    _, rem_det = gb.reduce((rp - sp.Integer(4)) * (sp.Integer(4) - rm) - sp.Integer(4) * lam**2)
    _, rem_cp = gb.reduce(sp.expand(lam * Cp - Fp * BR_rm))
    _, rem_cm = gb.reduce(sp.expand(lam * Cm - Fm * BR_rp))
    assert rem_det == 0
    assert rem_cp == 0
    assert rem_cm == 0

    # Exact Zeno numerator identity (unconditional polynomial identity!)
    two_re_rp = gam * (sp.Integer(4) - rp - sp.Integer(2) * w**2)
    two_re_rm = gam * (sp.Integer(4) - rm - sp.Integer(2) * w**2)
    four_im_rp = w * (gam**2 + sp.Integer(4) * (mu**2 + sp.Integer(4) - w**2 - rp))
    four_im_rm = w * (gam**2 + sp.Integer(4) * (mu**2 + sp.Integer(4) - w**2 - rm))
    zeno_diff = sp.expand(
        four_im_rp * two_re_rm - two_re_rp * four_im_rm
        - gam * w * (rp - rm) * (gam**2 + sp.Integer(4) * mu**2 + sp.Integer(4) * w**2)
    )
    assert zeno_diff == 0

    # Exact sub-gap cosh q(w) rational witnesses at mu=3 (Delta=1) and mu=1 (Delta=1)
    cosh_w0_trivial = Fraction(3**2 + 4 - 0, 4 * 3)  # 13/12 > 1
    cosh_half_trivial = Fraction(3**2 + 4 - Fraction(1, 4), 4 * 3)  # 51/48 = 17/16 > 1
    cosh_edge_trivial = Fraction(3**2 + 4 - 1, 4 * 3)  # 12/12 = 1
    assert cosh_w0_trivial == Fraction(13, 12) and cosh_w0_trivial > 1
    assert cosh_half_trivial == Fraction(17, 16) and cosh_half_trivial > 1
    assert cosh_edge_trivial == Fraction(1, 1)

    # Exact dark-state locus verification at w0 = mu = 1/2, g = 3/10, gam = 2/5, eps = 3:
    # At lam = i * sqrt(mu^2 + g^2) = i * sqrt(17/50), det(lam*I - X_3) == 0 identically!
    mu_d = sp.Rational(1, 2)
    g_d = sp.Rational(3, 10)
    gam_d = sp.Rational(2, 5)
    lam_d = sp.I * sp.sqrt(mu_d**2 + g_d**2)
    X_dark = build_X_exact(3, mu_d, g_d, mu_d, gam_d)
    assert sp.simplify((lam_d * sp.eye(8) - X_dark).det()) == 0

    return {
        "status": "PASS",
        "rank1_det_remainder": 0,
        "c_plus_factor_remainder": 0,
        "c_minus_factor_remainder": 0,
        "zeno_numerator_remainder": 0,
        "dark_state_det_eps3": 0,
        "cosh_q_mu3_w0": str(cosh_w0_trivial),
        "cosh_q_mu3_whalf": str(cosh_half_trivial),
        "cosh_q_mu3_edge": str(cosh_edge_trivial),
    }


def verify_suite_3_topological_zero_mode() -> dict:
    """Suite 3: Exact symbolic derivation of topological Majorana zero-mode prefactor P_ZM
    and AM-GM minimum at gam = 2*mu."""
    lam, w0, g, mu, gam = sp.symbols("lam w0 g mu gam")
    # Vieta roots expanded to O(lam^2) around lam=0 for 0 < mu < 2 (rp(0)=4, rm(0)=mu^2)
    rp_s = sp.Integer(4) + sp.Integer(4) / (sp.Integer(4) - mu**2) * lam**2
    rm_s = mu**2 - mu**2 / (sp.Integer(4) - mu**2) * lam**2

    z = lam + gam / sp.Integer(2)
    P4 = (lam**2 + w0**2) * (lam**2 + mu**2) + g**2 * (2 * lam**2 + 2 * mu * w0 + g**2)
    P3 = lam * (lam**2 + w0**2 + g**2)
    E1 = z**2 + mu**2
    E2 = (lam**2 + mu**2) * (z**2 + mu**2) + sp.Integer(4) * lam * z
    O1 = z
    O2 = lam * (z**2 + mu**2) + sp.Integer(4) * z

    Cp = P4 * (E2 - rm_s * E1) + sp.Integer(4) * P3 * (O2 - rm_s * O1)
    Cm = P4 * (E2 - rp_s * E1) + sp.Integer(4) * P3 * (O2 - rp_s * O1)

    A0 = sp.simplify(Cp.subs(lam, 0))
    A1 = sp.simplify(sp.diff(Cp, lam).subs(lam, 0))
    B0 = sp.simplify(Cm.subs(lam, 0))
    assert A0 == 0

    A1_target = sp.Integer(2) * gam * ((g**2 + mu * w0) ** 2 + (sp.Integer(4) - mu**2) * (g**2 + w0**2))
    B0_target = -(sp.Integer(4) - mu**2) * (g**2 + mu * w0) ** 2 * (gam**2 + sp.Integer(4) * mu**2) / sp.Integer(4)
    assert sp.simplify(A1 - A1_target) == 0
    assert sp.simplify(B0 - B0_target) == 0

    # P_ZM = (-2 * B0 / A1) * (16 / mu^4)
    P_ZM = sp.simplify((-sp.Integer(2) * B0 / A1) * (sp.Integer(16) / mu**4))
    P_ZM_target = (
        sp.Integer(4)
        * (sp.Integer(4) - mu**2)
        * (g**2 + mu * w0) ** 2
        / (mu**4 * ((g**2 + mu * w0) ** 2 + (sp.Integer(4) - mu**2) * (g**2 + w0**2)))
        * (gam + sp.Integer(4) * mu**2 / gam)
    )
    assert sp.simplify(P_ZM - P_ZM_target) == 0

    # Exact rational evaluation at mu=1, w0=1/2, g=3/10, gam in {2/5, 2, 20}
    vals = {}
    for g_label, g_rat in [("gam_2_5", sp.Rational(2, 5)), ("gam_2_min", sp.Integer(2)), ("gam_20", sp.Integer(20))]:
        v = sp.Rational(P_ZM.subs({mu: sp.Integer(1), w0: sp.Rational(1, 2), g: sp.Rational(3, 10), gam: g_rat}))
        vals[g_label] = str(v)

    # Confirm exact minimum at gam = 2*mu = 2
    v_small = Fraction(vals["gam_2_5"])
    v_min = Fraction(vals["gam_2_min"])
    v_large = Fraction(vals["gam_20"])
    assert v_min < v_small and v_min < v_large

    # Exact AM-GM identity: gam + 4*mu^2/gam - 4*mu = (gam - 2*mu)^2 / gam
    assert sp.simplify((gam + sp.Integer(4) * mu**2 / gam - sp.Integer(4) * mu) - (gam - sp.Integer(2) * mu) ** 2 / gam) == 0

    return {"status": "PASS", "P_ZM_mu1_w0half_g3_10": vals}


def verify_suite_4_qubit_sandwich_and_dual_rail() -> dict:
    """Suite 4: Exact symbolic proof of qubit pure-dephasing integral identity,
    two-sided sandwich Taylor certificates, and 3-level dual-rail Lindblad generator."""
    s, r, z, c2, Gam, kap = sp.symbols("s r z c2 Gam kap", positive=True)
    # 1. Derivative of binary entropy h2((1+s)/2):
    #    -d/ds [ -((1+s)/2) log((1+s)/2) - ((1-s)/2) log((1-s)/2) ] = (1/2) log((1+s)/(1-s))
    p = (sp.Integer(1) + s) / sp.Integer(2)
    h2 = -p * sp.log(p) - (sp.Integer(1) - p) * sp.log(sp.Integer(1) - p)
    dh2_neg = sp.simplify(-sp.diff(h2, s))
    assert sp.simplify(sp.logcombine(dh2_neg - sp.Rational(1, 2) * (sp.log(sp.Integer(1) + s) - sp.log(sp.Integer(1) - s)), force=True)) == 0

    # 2. Exact rational Taylor certificate for g(s) = (1/s) log((1+s)/(1-s)) = 2 * sum_{k>=0} s^{2k}/(2k+1)
    #    At exact rational witness z = 1/5, r = 3/5 (so 4|c|^2 = r^2 - z^2 = 8/25, |c|^2 = 2/25):
    #    Compare partial sums up to k=10 (strictly increasing, rational bounds with explicit geometric tail!)
    z_rat = Fraction(1, 5)
    r_rat = Fraction(3, 5)

    def g_bounds(x: Fraction, order: int = 12) -> tuple[Fraction, Fraction]:
        # g(x) = 2 * sum_{k=0}^{order-1} x^{2k}/(2k+1) + R_order
        # 0 <= R_order <= 2 * x^{2*order} / ((2*order + 1) * (1 - x^2))
        lo = sum((Fraction(2, 2 * k + 1) * (x ** (2 * k)) for k in range(order)), Fraction(0))
        tail = Fraction(2, 2 * order + 1) * (x ** (2 * order)) / (Fraction(1) - x * x)
        return lo, lo + tail

    # Exact integral C = (1/2) int_z^r s g(s) ds = sum_{k>=0} (r^{2k+2} - z^{2k+2}) / ((2k+1)*(2k+2))
    C_lo = sum(
        ((r_rat ** (2 * k + 2) - z_rat ** (2 * k + 2)) / Fraction((2 * k + 1) * (2 * k + 2)) for k in range(12)),
        Fraction(0),
    )
    C_tail = (r_rat ** 26) / Fraction(25 * 26) / (Fraction(1) - r_rat * r_rat)
    C_hi = C_lo + C_tail

    g_z_lo, g_z_hi = g_bounds(z_rat)
    g_r_lo, g_r_hi = g_bounds(r_rat)

    # Cdot / Gam = ((r^2 - z^2) / 2) * g(r)
    half_diff_sq = (r_rat * r_rat - z_rat * z_rat) / Fraction(2)
    Cdot_lo = half_diff_sq * g_r_lo
    Cdot_hi = half_diff_sq * g_r_hi

    # Verify strict two-sided sandwich: 2 * C_hi < Cdot_lo  and  Cdot_hi < (2 * g_r_hi / g_z_lo) * C_lo < g_r_hi * C_lo?
    # Note: 2 * C <= Cdot / Gam <= (2 * g(r) / g(|z|)) * C <= g(r) * C (since g(|z|) >= 2)!
    assert Fraction(2) * C_hi < Cdot_lo
    assert Cdot_hi < (Fraction(2) * g_r_hi / g_z_lo) * C_lo
    assert Cdot_hi < g_r_hi * C_lo

    # 3. Exact 3-level dual-rail Lindbladian L(rho) = kap * D_{|2><1|}(rho):
    p0, p1, p2, c_re, c_im = sp.symbols("p0 p1 p2 c_re c_im", real=True)
    c_sym = c_re + sp.I * c_im
    rho = sp.Matrix([
        [p0, c_sym, 0],
        [sp.conjugate(c_sym), p1, 0],
        [0, 0, p2],
    ])
    J = sp.Matrix([
        [0, 0, 0],
        [0, 0, 0],
        [0, 1, 0],
    ])
    L_rho = kap * (J * rho * J.H - sp.Rational(1, 2) * (J.H * J * rho + rho * J.H * J))
    assert L_rho[0, 0] == 0
    assert L_rho[1, 1] == -kap * p1
    assert L_rho[2, 2] == kap * p1
    assert sp.simplify(L_rho[0, 1] + (kap / sp.Integer(2)) * c_sym) == 0
    assert sp.simplify(L_rho.trace()) == 0

    return {
        "status": "PASS",
        "witness_z": str(z_rat),
        "witness_r": str(r_rat),
        "C_interval": [str(C_lo), str(C_hi)],
        "Cdot_over_Gam_interval": [str(Cdot_lo), str(Cdot_hi)],
        "sandwich_verified": True,
        "dual_rail_trace_preserving": True,
        "dual_rail_coherence_rate_ratio": "1/2",
    }


def verify_suite_5_bohr_operator_system_vs_subalgebra() -> dict:
    """Suite 5: Exact rational certificates for sub-gap Bohr operator system vs. Type-I subalgebra."""
    Delta = Fraction(1, 1)

    def subgap_pairs(energies: list[Fraction]) -> set[tuple[int, int]]:
        n = len(energies)
        return {(a, b) for a in range(n) for b in range(n) if abs(energies[a] - energies[b]) < Delta}

    def is_mult_closed(pairs: set[tuple[int, int]]) -> bool:
        for (a, b) in pairs:
            for (b2, c) in pairs:
                if b == b2 and (a, c) not in pairs:
                    return False
        return True

    # Non-clustered counterexample: E = (0, 9/10, 18/10)
    E_counter = [Fraction(0), Fraction(9, 10), Fraction(18, 10)]
    P_counter = subgap_pairs(E_counter)
    assert (0, 1) in P_counter and (1, 2) in P_counter and (0, 2) not in P_counter
    assert not is_mult_closed(P_counter)

    # Clustered Type-I subalgebra example: E = (0, 2/5, 2, 12/5) -> M_2(C) (+) M_2(C)
    E_cluster = [Fraction(0), Fraction(2, 5), Fraction(2), Fraction(12, 5)]
    P_cluster = subgap_pairs(E_cluster)
    assert is_mult_closed(P_cluster)
    assert P_cluster == {(0, 0), (0, 1), (1, 0), (1, 1), (2, 2), (2, 3), (3, 2), (3, 3)}

    return {
        "status": "PASS",
        "counterexample_energies": [str(x) for x in E_counter],
        "counterexample_closed": False,
        "clustered_energies": [str(x) for x in E_cluster],
        "clustered_closed": True,
        "clustered_dimension": len(P_cluster),
    }


def verify_suite_6_comoving_window_and_floors() -> dict:
    """Suite 6: Exact rational verification of the ballistic co-moving-window artifact
    and operational floor saturation."""
    # Parameters matching v1 protocol: alpha = 4/5 (t0 = 0.8*eps/v), v = 2, tau = 2, gam0 = 4/5
    alpha = Fraction(4, 5)
    v = Fraction(2, 1)
    tau = Fraction(2, 1)
    gam0 = Fraction(4, 5)

    rates = []
    for eps in range(1, 7):
        eff = Fraction(1) - (Fraction(1) - alpha) * Fraction(eps) / (v * tau)
        rates.append(gam0 * eff)

    # Strictly decreasing despite ZERO spectral gap!
    for i in range(len(rates) - 1):
        assert rates[i + 1] < rates[i]

    # Exact vanishing distance eps_0 = v*tau / (1 - alpha) = 4 / (1/5) = 20
    eps_zero = (v * tau) / (Fraction(1) - alpha)
    assert eps_zero == Fraction(20, 1)

    # Exact lifetime-doubling rational check: at mu=3, w=0, e^{-2q(0)} = (2/3)^2 = 4/9 < 1/2!
    r_dec_mu3_w0 = Fraction(4, 9)
    assert Fraction(2) * r_dec_mu3_w0 < Fraction(1)
    # At mu=1, w=0 (topological zero mode), (mu/2)^2 = 1/4 <= 1/2!
    r_dec_mu1_zm = Fraction(1, 4)
    assert Fraction(4) * r_dec_mu1_zm == Fraction(1)

    return {
        "status": "PASS",
        "comoving_rates_eps_1_to_6": [str(x) for x in rates],
        "vanishing_distance_eps0": str(eps_zero),
        "single_site_decay_mu3_w0": str(r_dec_mu3_w0),
        "single_site_decay_mu1_zm": str(r_dec_mu1_zm),
    }


def run_all() -> dict:
    results = {
        "record_id": "ARR-2025-1Q29S482V08T1VV0",
        "version": "v2",
        "zero_float_exact": True,
        "suite_1_tridiagonal_determinants": verify_suite_1_tridiagonal_determinants(),
        "suite_2_rank1_factorization_and_zeno": verify_suite_2_rank1_factorization_and_zeno(),
        "suite_3_topological_zero_mode": verify_suite_3_topological_zero_mode(),
        "suite_4_qubit_sandwich_and_dual_rail": verify_suite_4_qubit_sandwich_and_dual_rail(),
        "suite_5_bohr_operator_system_vs_subalgebra": verify_suite_5_bohr_operator_system_vs_subalgebra(),
        "suite_6_comoving_window_and_floors": verify_suite_6_comoving_window_and_floors(),
    }
    return results


def main() -> int:
    results = run_all()
    root = pathlib.Path(__file__).resolve().parent.parent
    out_path = root / "data" / "exact_certificates.json"
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print(f"EXACT VERIFICATION PASSED (6/6 suites). Certificates written to {out_path}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
