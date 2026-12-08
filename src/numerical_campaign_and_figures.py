"""Separated Deterministic Floating-Point Numerical Validation & Figure Generator
for ARR-2025-1Q29S482V08T1VV0 (v2).

NOTE: This module is intentionally quarantined from the AST-audited zero-float exact
verification suite (`src/exact_verify.py` and `tests/test_heisenberg_cut.py`). It
provides independent floating-point cross-checks (exact Liouvillian rapidities,
brute-force Fock-space Lindblad integration, TFIM critical-point and fixed-window
controls) and renders the two vector PDF figures included in the manuscript.
"""
from __future__ import annotations

import json
import pathlib
import numpy as np
import scipy.sparse as sp_sparse
import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt


def build_X(eps: int, w0: float, g: float, mu: float, gam: float) -> np.ndarray:
    n = 2 * (eps + 1)
    X = np.zeros((n, n), dtype=float)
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
        X[2 * i + 1, 2 * i + 2] = 2.0
        X[2 * i + 2, 2 * i + 1] = -2.0
    X[2 * eps, 2 * eps] = -gam / 2.0
    X[2 * eps + 1, 2 * eps + 1] = -gam / 2.0
    return X


def closed_form_subgap_roots(w0: float, g: float, mu: float, gam: float) -> list[dict]:
    """Solve semi-infinite secular equation F_+(i*w) = 0 on (0, |mu-2|) and compute
    exact closed-form exponent 2*q(w_b) and exact closed-form prefactor P_inf."""
    Delta = abs(mu - 2.0)
    if Delta < 1e-12:
        return []

    def chi(w: float) -> float:
        return (mu**2 + 4.0 - w**2) / (4.0 * mu)

    def F_plus(w: float) -> float:
        c = chi(w)
        eq = c + np.sqrt(max(0.0, c**2 - 1.0))
        rp = 2.0 * mu * eq
        P4 = (w0**2 - w**2) * (mu**2 - w**2) + g**2 * (-2.0 * w**2 + 2.0 * mu * w0 + g**2)
        P3_term = -4.0 * w**2 * (g**2 + w0**2 - w**2)
        return (rp - 4.0) * P4 + P3_term

    ws = np.linspace(1e-7, Delta - 1e-7, 4000)
    c_arr = (mu**2 + 4.0 - ws**2) / (4.0 * mu)
    eq_arr = c_arr + np.sqrt(np.maximum(0.0, c_arr**2 - 1.0))
    rp_arr = 2.0 * mu * eq_arr
    P4_arr = (w0**2 - ws**2) * (mu**2 - ws**2) + g**2 * (-2.0 * ws**2 + 2.0 * mu * w0 + g**2)
    P3_arr = -4.0 * ws**2 * (g**2 + w0**2 - ws**2)
    vals = (rp_arr - 4.0) * P4_arr + P3_arr
    sign_changes = np.where(vals[:-1] * vals[1:] <= 0.0)[0]
    roots = []
    for k in sign_changes:
        a, b = float(ws[k]), float(ws[k + 1])
        fa = float(vals[k])
        for _ in range(90):
            m = 0.5 * (a + b)
            fm = F_plus(m)
            if fa * fm <= 0.0:
                b = m
            else:
                a, fa = m, fm
        wb = 0.5 * (a + b)
        c = chi(wb)
        q = float(np.arccosh(c))
        rp = 2.0 * mu * np.exp(q)
        rm = 2.0 * mu * np.exp(-q)
        h = 1e-7
        dF_dw = (F_plus(wb + h) - F_plus(wb - h)) / (2.0 * h)
        P4 = (w0**2 - wb**2) * (mu**2 - wb**2) + g**2 * (-2.0 * wb**2 + 2.0 * mu * w0 + g**2)
        P3_term = -4.0 * wb**2 * (g**2 + w0**2 - wb**2)
        Fm = (rm - 4.0) * P4 + P3_term
        num_im = (gam * wb / 8.0) * (rp - rm) * (gam**2 + 4.0 * mu**2 + 4.0 * wb**2)
        re_rm = (gam / 2.0) * (4.0 - rm - 2.0 * wb**2)
        im_rm = wb * (gam**2 + 4.0 * rp) / 4.0
        im_ratio = num_im / (re_rm**2 + im_rm**2)
        P_inf = 2.0 * (Fm / dF_dw) * im_ratio * np.exp(4.0 * q)
        roots.append({"wb": wb, "two_q": 2.0 * q, "P_inf": float(P_inf)})
    return roots


def exact_P_ZM(w0: float, g: float, mu: float, gam: float) -> float:
    return (
        4.0
        * (4.0 - mu**2)
        * (g**2 + mu * w0) ** 2
        / (mu**4 * ((g**2 + mu * w0) ** 2 + (4.0 - mu**2) * (g**2 + w0**2)))
        * (gam + 4.0 * mu**2 / gam)
    )


def probe_rapidity_exact(eps: int, w0: float, g: float, mu: float, gam: float, target_w: float | None = None) -> tuple[float, float]:
    X = build_X(eps, w0, g, mu, gam)
    evals, evecs = np.linalg.eig(X)
    if target_w is not None:
        idx = int(np.argmin(np.abs(evals - 1j * target_w)))
    else:
        weights = np.abs(evecs[0, :]) ** 2 + np.abs(evecs[1, :]) ** 2
        # Pick eigenvalue with positive/nonneg imaginary part and maximal probe weight
        mask = np.imag(evals) >= -1e-12
        cand = np.where(mask)[0]
        idx = int(cand[np.argmax(weights[cand])])
    ev = evals[idx]
    return float(-2.0 * np.real(ev)), float(abs(np.imag(ev)))


def fock_space_crosscheck() -> dict:
    """Validate quadratic Majorana Lyapunov equation against brute-force 8x8 Fock-space
    Lindblad RK4 integration for probe + 2 buffer sites (n=3)."""
    I = np.eye(2, dtype=complex)
    sX = np.array([[0, 1], [1, 0]], dtype=complex)
    sY = np.array([[0, -1j], [1j, 0]], dtype=complex)
    sZ = np.array([[1, 0], [0, -1]], dtype=complex)

    def kron_all(ops):
        out = ops[0]
        for op in ops[1:]:
            out = np.kron(out, op)
        return out

    n = 3
    cs = [kron_all([sZ] * j + [(sX + 1j * sY) / 2.0] + [I] * (n - 1 - j)) for j in range(n)]
    w0, g, mu, gam = 0.5, 0.3, 3.0, 0.4
    H = (
        w0 * cs[0].conj().T @ cs[0]
        + g * (cs[0].conj().T @ cs[1] + cs[1].conj().T @ cs[0])
        - (cs[1].conj().T @ cs[2] + cs[2].conj().T @ cs[1])
        + (cs[1] @ cs[2] + cs[2].conj().T @ cs[1].conj().T)
        - mu * (cs[1].conj().T @ cs[1] + cs[2].conj().T @ cs[2])
    )
    L = np.sqrt(gam) * cs[2]
    LdL = L.conj().T @ L

    # Initial state |1, 0, 0> (probe occupied)
    psi0 = cs[0].conj().T @ np.array([1, 0, 0, 0, 0, 0, 0, 0], dtype=complex)
    rho = np.outer(psi0, psi0.conj())

    # Majorana covariance matrix Gamma_{ab} = (i/2)<[a_a, a_b]>
    a = []
    for j in range(n):
        a.append(cs[j] + cs[j].conj().T)
        a.append(-1j * (cs[j] - cs[j].conj().T))
    Gamma = np.zeros((2 * n, 2 * n), dtype=float)
    for p in range(2 * n):
        for q in range(2 * n):
            Gamma[p, q] = np.real(0.5j * np.trace(rho @ (a[p] @ a[q] - a[q] @ a[p])))

    X = build_X(2, w0, g, mu, gam)
    # Im(M) for L = sqrt(gam) c_2: ell_4 = sqrt(gam)/2, ell_5 = i*sqrt(gam)/2
    # M_{45} = (gam/4)*i, M_{54} = -(gam/4)*i => -4*Im(M)_{45} = -gam, -4*Im(M)_{54} = +gam
    Y = np.zeros((2 * n, 2 * n), dtype=float)
    Y[4, 5] = -gam
    Y[5, 4] = gam

    def drho(r):
        return -1j * (H @ r - r @ H) + L @ r @ L.conj().T - 0.5 * (LdL @ r + r @ LdL)

    def dG(G):
        return X @ G + G @ X.T + Y

    dt = 0.01
    max_err = 0.0
    n_op = cs[0].conj().T @ cs[0]
    for _ in range(200):
        # RK4 rho
        k1 = drho(rho)
        k2 = drho(rho + 0.5 * dt * k1)
        k3 = drho(rho + 0.5 * dt * k2)
        k4 = drho(rho + dt * k3)
        rho = rho + (dt / 6.0) * (k1 + 2 * k2 + 2 * k3 + k4)
        # RK4 Gamma
        g1 = dG(Gamma)
        g2 = dG(Gamma + 0.5 * dt * g1)
        g3 = dG(Gamma + 0.5 * dt * g2)
        g4 = dG(Gamma + dt * g3)
        Gamma = Gamma + (dt / 6.0) * (g1 + 2 * g2 + 2 * g3 + g4)
        occ_fock = float(np.real(np.trace(rho @ n_op)))
        occ_lyap = 0.5 * (1.0 + Gamma[0, 1])
        max_err = max(max_err, abs(occ_fock - occ_lyap))

    return {"n_modes": n, "dt": dt, "steps": 200, "max_occupation_deviation": float(max_err)}


def run_tfim_window_control(N: int = 7) -> dict:
    """Exact full-density-matrix Lindblad RK4 integration for the TFIM co-moving-window
    vs. critical-point (h=1.0) vs. fixed-window ([3,5]) diagnostic (Section 5)."""
    dim = 1 << N
    # Build diagonal H_z and off-diagonal H_x action via bit ops for fast vectorized RK4!
    idx = np.arange(dim, dtype=np.int32)
    # Spin representation: bit j = 0 -> |up> (+1), bit j = 1 -> |down> (-1)
    # Wait: H = -J sum sigma_i^x sigma_{i+1}^x - h sum sigma_i^z
    # In computational (sigma^z) basis: sigma_j^z |s> = (1 - 2*bit_j) |s>
    z_sum = np.zeros(dim, dtype=float)
    for j in range(N):
        z_sum += 1.0 - 2.0 * ((idx >> j) & 1)

    # Precompute bit-flip index arrays for sigma_j^x sigma_{j+1}^x as sparse CSR (only N nonzeros/row!)
    xx_flips = [idx ^ ((1 << j) | (1 << (j + 1))) for j in range(N - 1)]
    rows = np.concatenate([idx for _ in xx_flips])
    cols = np.concatenate(xx_flips)
    vals_xx = -np.ones(len(rows), dtype=complex)
    H_xx_csr = sp_sparse.csr_matrix((vals_xx, (rows, cols)), shape=(dim, dim))

    def cx_site0(rho: np.ndarray) -> float:
        idx0 = np.arange(0, dim, 2)
        idx1 = idx0 + 1
        d = np.real(np.diag(rho))
        p00 = float(np.sum(d[idx0]))
        p11 = float(np.sum(d[idx1]))
        rho01 = complex(np.sum(rho[idx0, idx1]))
        rho_r = np.array([[p00, rho01], [np.conj(rho01), p11]], dtype=complex)
        H_had = np.array([[1, 1], [1, -1]], dtype=complex) / np.sqrt(2.0)
        rho_x = H_had @ rho_r @ H_had
        diag_x = np.clip(np.real(np.diag(rho_x)), 1e-15, 1.0)
        ev = np.clip(np.linalg.eigvalsh(rho_x), 1e-15, 1.0)
        return max(0.0, float(-np.sum(diag_x * np.log(diag_x)) + np.sum(ev * np.log(ev))))

    dt = 0.05
    t_max = 6.0
    n_steps = int(round(t_max / dt))
    ts = np.linspace(0.0, t_max, n_steps + 1)
    tau = 2.0
    v = 2.0
    gam = 0.8

    results: dict[str, dict] = {}
    for h_label, h_val in [("gapped_h1.5", 1.5), ("critical_h1.0", 1.0)]:
        H_csr = H_xx_csr + sp_sparse.diags(-h_val * z_sum, format="csr")
        # First compute unitary baseline (gamma = 0) via statevector RK4
        psi = np.zeros(dim, dtype=complex)
        psi[0] = 1.0

        def dpsi(p):
            return -1j * (H_csr @ p)

        cx_unit = np.zeros(n_steps + 1)
        for step in range(n_steps + 1):
            p0 = psi[0::2]
            p1 = psi[1::2]
            r00 = float(np.real(np.vdot(p0, p0)))
            r11 = float(np.real(np.vdot(p1, p1)))
            r01 = complex(np.vdot(p1, p0))
            rr = np.array([[r00, r01], [np.conj(r01), r11]], dtype=complex)
            Hh = np.array([[1, 1], [1, -1]], dtype=complex) / np.sqrt(2.0)
            rx = Hh @ rr @ Hh
            d_x = np.clip(np.real(np.diag(rx)), 1e-15, 1.0)
            ev = np.clip(np.linalg.eigvalsh(rx), 1e-15, 1.0)
            cx_unit[step] = max(0.0, float(-np.sum(d_x * np.log(d_x)) + np.sum(ev * np.log(ev))))
            if step < n_steps:
                k1 = dpsi(psi)
                k2 = dpsi(psi + 0.5 * dt * k1)
                k3 = dpsi(psi + 0.5 * dt * k2)
                k4 = dpsi(psi + dt * k3)
                psi = psi + (dt / 6.0) * (k1 + 2 * k2 + 2 * k3 + k4)

        eps_list = list(range(1, N - 1))
        k_comov_tot = []
        k_comov_unit = []
        k_comov_exc = []
        k_fixed_tot = []
        k_fixed_exc = []

        for eps in eps_list:
            sink_site = eps + 1
            bit = 1 << sink_site
            mask_up = (idx & bit) == 0
            idx_up = np.where(mask_up)[0]
            idx_dn = idx_up | bit
            # Sparse Heff = -i H - (gam/2) P_up (real symmetric H => Heff^T = Heff, Heff^H = +i H - (gam/2) P_up)
            Heff_csr = (-1j * H_csr - sp_sparse.diags(0.5 * gam * mask_up.astype(float), format="csr")).tocsr()
            HeffH_csr = (1j * H_csr - sp_sparse.diags(0.5 * gam * mask_up.astype(float), format="csr")).tocsr()

            def drho(r):
                out = Heff_csr @ r + (HeffH_csr @ r.T).T
                out[np.ix_(idx_dn, idx_dn)] += gam * r[np.ix_(idx_up, idx_up)]
                return out

            rho = np.zeros((dim, dim), dtype=complex)
            rho[0, 0] = 1.0
            cx_diss = np.zeros(n_steps + 1)
            for step in range(n_steps + 1):
                cx_diss[step] = cx_site0(rho)
                if step < n_steps:
                    k1 = drho(rho)
                    k2 = drho(rho + 0.5 * dt * k1)
                    k3 = drho(rho + 0.5 * dt * k2)
                    k4 = drho(rho + dt * k3)
                    rho = rho + (dt / 6.0) * (k1 + 2 * k2 + 2 * k3 + k4)

            t0 = 0.8 * eps / v
            c0 = float(np.interp(t0, ts, cx_diss))
            c1 = float(np.interp(t0 + tau, ts, cx_diss))
            u0 = float(np.interp(t0, ts, cx_unit))
            u1 = float(np.interp(t0 + tau, ts, cx_unit))
            kt = (1.0 / tau) * np.log(max(c0, 1e-15) / max(c1, 1e-15))
            ku = (1.0 / tau) * np.log(max(u0, 1e-15) / max(u1, 1e-15))
            k_comov_tot.append(float(kt))
            k_comov_unit.append(float(ku))
            k_comov_exc.append(float(kt - ku))

            # Fixed window [3.0, 5.0]
            fc0 = float(np.interp(3.0, ts, cx_diss))
            fc1 = float(np.interp(5.0, ts, cx_diss))
            fu0 = float(np.interp(3.0, ts, cx_unit))
            fu1 = float(np.interp(5.0, ts, cx_unit))
            fkt = (1.0 / 2.0) * np.log(max(fc0, 1e-15) / max(fc1, 1e-15))
            fku = (1.0 / 2.0) * np.log(max(fu0, 1e-15) / max(fu1, 1e-15))
            k_fixed_tot.append(float(fkt))
            k_fixed_exc.append(float(fkt - fku))

        # Fit log slopes over eps=1..6 for positive excess
        xs = np.array(eps_list, dtype=float)
        slope_raw = float(-np.polyfit(xs, np.log(np.maximum(k_comov_tot, 1e-12)), 1)[0])
        slope_exc = float(-np.polyfit(xs, np.log(np.maximum(k_comov_exc, 1e-12)), 1)[0])
        results[h_label] = {
            "eps": eps_list,
            "k_comov_tot": k_comov_tot,
            "k_comov_unit": k_comov_unit,
            "k_comov_exc": k_comov_exc,
            "k_fixed_tot": k_fixed_tot,
            "k_fixed_exc": k_fixed_exc,
            "slope_raw": slope_raw,
            "slope_exc": slope_exc,
        }
    return {"N_spins": N, "dt": dt, "gamma": gam, "tau": tau, "sweeps": results}


def main() -> int:
    root = pathlib.Path(__file__).resolve().parent.parent
    data_dir = root / "data"
    fig_dir = root / "figures"
    data_dir.mkdir(parents=True, exist_ok=True)
    fig_dir.mkdir(parents=True, exist_ok=True)

    # 1. Table 1 exact benchmark rows (trivial, strong Zeno, topological finite-w, topological ZM)
    table1_specs = [
        {"label": "Trivial (w0=0.0, g=0.3, gam=0.4)", "phase": "trivial", "mu": 3.0, "w0": 0.0, "g": 0.3, "gam": 0.4, "eps": 20, "mode": "subgap"},
        {"label": "Trivial (w0=0.5, g=0.3, gam=0.4)", "phase": "trivial", "mu": 3.0, "w0": 0.5, "g": 0.3, "gam": 0.4, "eps": 20, "mode": "subgap"},
        {"label": "Trivial (w0=0.9, g=0.3, gam=0.4)", "phase": "trivial", "mu": 3.0, "w0": 0.9, "g": 0.3, "gam": 0.4, "eps": 25, "mode": "subgap"},
        {"label": "Trivial (w0=0.5, g=0.1, gam=0.4)", "phase": "trivial", "mu": 3.0, "w0": 0.5, "g": 0.1, "gam": 0.4, "eps": 20, "mode": "subgap"},
        {"label": "Zeno (w0=0.5, g=0.3, gam=20.0)", "phase": "trivial_zeno", "mu": 3.0, "w0": 0.5, "g": 0.3, "gam": 20.0, "eps": 20, "mode": "subgap"},
        {"label": "Zeno (w0=0.5, g=0.3, gam=200.0)", "phase": "trivial_zeno", "mu": 3.0, "w0": 0.5, "g": 0.3, "gam": 200.0, "eps": 20, "mode": "subgap"},
        {"label": "Topological (mu=1, w0=0.5, g=0.3)", "phase": "topological", "mu": 1.0, "w0": 0.5, "g": 0.3, "gam": 0.4, "eps": 20, "mode": "subgap"},
        {"label": "Topological (mu=1, w0=0.0, g=0.3)", "phase": "topological", "mu": 1.0, "w0": 0.0, "g": 0.3, "gam": 0.4, "eps": 20, "mode": "subgap"},
        {"label": "Topo ZM (mu=1, w0=0.5, gam=0.4)", "phase": "topological_zm", "mu": 1.0, "w0": 0.5, "g": 0.3, "gam": 0.4, "eps": 16, "mode": "zm"},
        {"label": "Topo ZM min (mu=1, w0=0.5, gam=2.0)", "phase": "topological_zm", "mu": 1.0, "w0": 0.5, "g": 0.3, "gam": 2.0, "eps": 16, "mode": "zm"},
        {"label": "Topo ZM (mu=1, w0=0.5, gam=200.0)", "phase": "topological_zm", "mu": 1.0, "w0": 0.5, "g": 0.3, "gam": 200.0, "eps": 16, "mode": "zm"},
    ]
    table1_rows = []
    for spc in table1_specs:
        if spc["mode"] == "subgap":
            roots = closed_form_subgap_roots(spc["w0"], spc["g"], spc["mu"], spc["gam"])
            # Pick the root closest to w0 (or the sole nonzero root)
            rt = min(roots, key=lambda r: abs(r["wb"] - spc["w0"]))
            kap_ex, wb_ex = probe_rapidity_exact(spc["eps"], spc["w0"], spc["g"], spc["mu"], spc["gam"], rt["wb"])
            kap_pred = rt["P_inf"] * np.exp(-rt["two_q"] * spc["eps"])
            row = {
                **spc,
                "wb": rt["wb"],
                "two_q": rt["two_q"],
                "P_inf": rt["P_inf"],
                "kap_exact": kap_ex,
                "kap_pred": float(kap_pred),
                "rel_err": float(abs(kap_ex - kap_pred) / abs(kap_ex)),
            }
        else:
            Pzm = exact_P_ZM(spc["w0"], spc["g"], spc["mu"], spc["gam"])
            two_q = 2.0 * float(np.log(2.0 / spc["mu"]))
            kap_ex, wb_ex = probe_rapidity_exact(spc["eps"], spc["w0"], spc["g"], spc["mu"], spc["gam"], 0.0)
            kap_pred = Pzm * (spc["mu"] / 2.0) ** (2 * spc["eps"])
            row = {
                **spc,
                "wb": 0.0,
                "two_q": two_q,
                "P_inf": float(Pzm),
                "kap_exact": kap_ex,
                "kap_pred": float(kap_pred),
                "rel_err": float(abs(kap_ex - kap_pred) / abs(kap_ex)),
            }
        table1_rows.append(row)

    fock_val = fock_space_crosscheck()
    tfim_val = run_tfim_window_control(N=7)

    # 2. Generate Figure 1: (a) Exact rate inheritance + parameter-free analytic curves;
    #                        (b) Zeno 1/gamma suppression vs Topological ZM inverted-U law
    plt.rcParams.update({
        "font.family": "serif",
        "font.size": 9.5,
        "axes.labelsize": 10,
        "axes.titlesize": 10.5,
        "legend.fontsize": 8.0,
        "xtick.labelsize": 8.8,
        "ytick.labelsize": 8.8,
    })

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.4, 4.1))
    eps_grid = np.arange(4, 31, 2)
    palette = [("#1f4e79", "o", 0.0), ("#2e7d32", "s", 0.5), ("#c62828", "^", 0.9)]
    for col, mk, w0v in palette:
        rt = closed_form_subgap_roots(w0v, 0.3, 3.0, 0.4)[0]
        kaps = []
        valid_e = []
        for e in eps_grid:
            k_e, _ = probe_rapidity_exact(int(e), w0v, 0.3, 3.0, 0.4, rt["wb"])
            if k_e > 1e-13:
                kaps.append(k_e)
                valid_e.append(e)
        ve = np.array(valid_e)
        pred = rt["P_inf"] * np.exp(-rt["two_q"] * ve)
        ax1.semilogy(ve, kaps, mk, color=col, markersize=4.8, label=rf"$\omega_0={w0v}$ (exact)")
        ax1.semilogy(ve, pred, "--", color=col, linewidth=1.2, alpha=0.85)

    # In-band (w0=2.0, mu=3.0) and critical (w0=0.5, mu=2.0) controls
    inband_k = [probe_rapidity_exact(int(e), 2.0, 0.3, 3.0, 0.4)[0] for e in eps_grid[:10]]
    crit_k = [probe_rapidity_exact(int(e), 0.5, 0.3, 2.0, 0.4)[0] for e in eps_grid[:10]]
    ax1.semilogy(eps_grid[:10], inband_k, "d-", color="#666666", markersize=4.0, linewidth=1.0, label=r"in-band $\omega_0=2$ ($\mu=3$)")
    ax1.semilogy(eps_grid[:10], crit_k, "x-", color="#9c27b0", markersize=4.5, linewidth=1.0, label=r"critical $\mu=2$ ($\Delta=0$)")
    ax1.set_xlabel(r"Buffer width $\varepsilon$ (sites)")
    ax1.set_ylabel(r"Exact probe decay rate $\kappa(\varepsilon)$")
    ax1.set_title(r"(a) Exact Liouvillian $\kappa(\varepsilon)$ vs. parameter-free $P_\infty e^{-2q(\omega_b)\varepsilon}$")
    ax1.set_ylim(1e-13, 1.0)
    ax1.grid(True, which="major", alpha=0.25)
    ax1.legend(loc="lower left", frameon=True, framealpha=0.92)

    # Panel (b): gamma sweep showing Zeno 1/gamma vs Topological ZM inverted-U (gamma + 4mu^2/gamma)
    gams = np.logspace(-1.5, 2.5, 45)
    # Trivial sub-gap finite-frequency prefactor P_inf(gamma) at mu=3, w0=0.5, g=0.3
    P_fin_curve = [closed_form_subgap_roots(0.5, 0.3, 3.0, float(gm))[0]["P_inf"] for gm in gams]
    # Exact eigenvalue check points at eps=16 (rescaled by e^{2q*16})
    rt_ref = closed_form_subgap_roots(0.5, 0.3, 3.0, 0.4)[0]
    gams_pts = np.array([0.05, 0.2, 0.8, 3.0, 10.0, 40.0, 200.0])
    P_fin_pts = [probe_rapidity_exact(16, 0.5, 0.3, 3.0, float(gm), rt_ref["wb"])[0] * np.exp(rt_ref["two_q"] * 16) for gm in gams_pts]

    # Topological ZM prefactor P_ZM(gamma) at mu=1, w0=0.5, g=0.3 (scaled by 1e-3 for visual comparison or twin axis!)
    P_zm_curve = [exact_P_ZM(0.5, 0.3, 1.0, float(gm)) for gm in gams]
    P_zm_pts = [probe_rapidity_exact(14, 0.5, 0.3, 1.0, float(gm), 0.0)[0] * (2.0 ** 28) for gm in gams_pts]

    ax2.loglog(gams, P_fin_curve, "-", color="#1f4e79", linewidth=1.7, label=r"Sub-gap $\omega_b>0$: $P_\infty(\gamma)$ (Zeno $1/\gamma$)")
    ax2.loglog(gams_pts, P_fin_pts, "o", color="#1f4e79", markersize=5.0)
    ax2.set_xlabel(r"Far-boundary loss rate $\gamma$")
    ax2.set_ylabel(r"Finite-$\omega_b$ prefactor $P_\infty(\gamma)$ ($\mu=3$)", color="#1f4e79")
    ax2.tick_params(axis="y", labelcolor="#1f4e79")
    ax2.grid(True, which="major", alpha=0.25)

    ax2b = ax2.twinx()
    ax2b.loglog(gams, P_zm_curve, "--", color="#b71c1c", linewidth=1.7, label=r"Topo ZM $\omega=0$: $P_{\mathrm{ZM}}(\gamma)$ (min at $2\mu$)")
    ax2b.loglog(gams_pts, P_zm_pts, "s", color="#b71c1c", markersize=4.8)
    ax2b.axvline(2.0, color="#b71c1c", linestyle=":", linewidth=1.1, alpha=0.75)
    ax2b.set_ylabel(r"Topological ZM prefactor $P_{\mathrm{ZM}}(\gamma)$ ($\mu=1$)", color="#b71c1c")
    ax2b.tick_params(axis="y", labelcolor="#b71c1c")
    ax2.set_title(r"(b) Zeno $1/\gamma$ peak vs. inverted-U $\gamma + 4\mu^2/\gamma$ minimum")

    lines1, labels1 = ax2.get_legend_handles_labels()
    lines2, labels2 = ax2b.get_legend_handles_labels()
    ax2.legend(lines1 + lines2, labels1 + labels2, loc="lower center", frameon=True, framealpha=0.92, fontsize=7.8)

    fig.tight_layout()
    fig1_path = fig_dir / "fig1_exact_rate_inheritance_and_zeno.pdf"
    fig.savefig(fig1_path, bbox_inches="tight")
    plt.close(fig)

    # 3. Generate Figure 2: (a) Topological phase (mu=1) exact finite-w + Majorana ZM curves;
    #                        (b) Exact TFIM co-moving-window critical control & fixed-window breakdown
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.4, 4.1))
    eps_t = np.arange(4, 21, 2)
    rt_t1 = closed_form_subgap_roots(0.5, 0.3, 1.0, 0.4)[0]
    rt_t0 = closed_form_subgap_roots(0.0, 0.3, 1.0, 0.4)[0]
    k_t1 = [probe_rapidity_exact(int(e), 0.5, 0.3, 1.0, 0.4, rt_t1["wb"])[0] for e in eps_t]
    k_t0 = [probe_rapidity_exact(int(e), 0.0, 0.3, 1.0, 0.4, rt_t0["wb"])[0] for e in eps_t]
    k_zm = [probe_rapidity_exact(int(e), 0.5, 0.3, 1.0, 0.4, 0.0)[0] for e in eps_t]
    Pzm_ref = exact_P_ZM(0.5, 0.3, 1.0, 0.4)

    ax1.semilogy(eps_t, k_t1, "o", color="#1f4e79", markersize=5.0, label=r"$\omega_0=0.5$ ($\omega_b=0.5777$, exact)")
    ax1.semilogy(eps_t, rt_t1["P_inf"] * np.exp(-rt_t1["two_q"] * eps_t), "--", color="#1f4e79", linewidth=1.2)
    ax1.semilogy(eps_t, k_t0, "^", color="#2e7d32", markersize=5.0, label=r"$\omega_0=0.0$ ($\omega_b=0.2598$, hybridized)")
    ax1.semilogy(eps_t, rt_t0["P_inf"] * np.exp(-rt_t0["two_q"] * eps_t), "--", color="#2e7d32", linewidth=1.2)
    ax1.semilogy(eps_t, k_zm, "s", color="#b71c1c", markersize=5.0, label=r"Majorana ZM ($\omega=0$, $P_{\mathrm{ZM}}(\mu/2)^{2\varepsilon}$)")
    ax1.semilogy(eps_t, Pzm_ref * (0.5 ** (2 * eps_t)), ":", color="#b71c1c", linewidth=1.4)
    ax1.set_xlabel(r"Buffer width $\varepsilon$ (sites)")
    ax1.set_ylabel(r"Exact decay rate $\kappa(\varepsilon)$")
    ax1.set_title(r"(a) Topological Kitaev buffer ($\mu=1$, $\Delta=1$, $\gamma=0.4$)")
    ax1.set_ylim(1e-13, 1.0)
    ax1.grid(True, which="major", alpha=0.25)
    ax1.legend(loc="lower left", frameon=True, framealpha=0.92)

    # Panel (b): TFIM exact critical-point & fixed-window controls
    sw_g = tfim_val["sweeps"]["gapped_h1.5"]
    sw_c = tfim_val["sweeps"]["critical_h1.0"]
    ep_tf = sw_g["eps"]
    ax2.plot(ep_tf, sw_g["k_comov_exc"], "o-", color="#1f4e79", linewidth=1.6, label=rf"Co-moving excess, $h=1.5$ (slope {sw_g['slope_exc']:.2f})")
    ax2.plot(ep_tf, sw_c["k_comov_exc"], "s-", color="#b71c1c", linewidth=1.6, label=rf"Co-moving excess, $h=1.0$ critical (slope {sw_c['slope_exc']:.2f})")
    ax2.plot(ep_tf, sw_g["k_fixed_tot"], "^--", color="#2e7d32", linewidth=1.3, label=r"Fixed window $[3,5]$, $h=1.5$ (non-monotone)")
    ax2.plot(ep_tf, sw_c["k_fixed_tot"], "d:", color="#7b1fa2", linewidth=1.3, label=r"Fixed window $[3,5]$, $h=1.0$ (critical)")
    ax2.set_xlabel(r"Sink separation $\varepsilon$ (sites, $N=7$ TFIM)")
    ax2.set_ylabel(r"Windowed proxy $\kappa_{\mathrm{int}}(\varepsilon)$")
    ax2.set_title(r"(b) TFIM exact control: co-moving artifact vs. fixed window")
    ax2.grid(True, which="major", alpha=0.25)
    ax2.legend(loc="upper right", frameon=True, framealpha=0.92, fontsize=7.6)

    fig.tight_layout()
    fig2_path = fig_dir / "fig2_topological_and_window_controls.pdf"
    fig.savefig(fig2_path, bbox_inches="tight")
    plt.close(fig)

    out_json = {
        "record_id": "ARR-2025-1Q29S482V08T1VV0",
        "version": "v2",
        "table1_rows": table1_rows,
        "fock_space_crosscheck": fock_val,
        "tfim_window_control": tfim_val,
        "figures": [fig1_path.name, fig2_path.name],
    }
    (data_dir / "numerical_campaign.json").write_text(json.dumps(out_json, indent=2) + "\n", encoding="utf-8")
    print(f"NUMERICAL CAMPAIGN COMPLETE. Fock err={fock_val['max_occupation_deviation']:.2e}, "
          f"TFIM exc slopes: gapped={sw_g['slope_exc']:.3f} vs critical={sw_c['slope_exc']:.3f}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
