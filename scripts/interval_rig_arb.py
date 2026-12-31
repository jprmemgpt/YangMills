"""
interval_rig_arb.py — Rooms 1 & 2 Diagnostic Rig (Production Pass Stage 1 & 2)

DOCSTRING LAW (IV5 pattern, rig law):
  This script produces diagnostic evidence, NEVER a theorem.
  No number from it enters a Lean file except as a carded conjecture with a
  pre-registered fallback. The four rooms discharge only by real proofs.

Targets:
  - Substrate: SU(2) (a0=1.0, beta0=2.3) and SU(3) (a0=1.0, beta0=6.0), rungs n=0..16
  - Trajectory: a_n = a0 * 2^(-n), beta_n = beta0 + oneLoopB(N) * n
  - Precision: 50-digit intervals (python-flint Arb if installed, mpmath.iv fallback)
  - Room 2: strip-transport decay ratio r_k = W(L_{k+1}) / W(L_k), block-spin Jacobian
            spectral radius estimate, limsup verdict (geometric vs summable)
  - Room 1: R77D cell-level dominance (perturbation vs half spectral gap), standing
            strip positivity baselines, rung-wise margin m_n and infimum trend
"""
import json
import sys

# --- Backend selection: python-flint (Arb) preferred, mpmath.iv fallback ---
BACKEND = None
try:
    import flint
    flint.ctx.dps = 50
    arb = flint.arb
    BACKEND = "python-flint (arb, 50 dps)"
except ImportError:
    try:
        from mpmath import iv
        iv.dps = 50
        BACKEND = "mpmath.iv (50 dps fallback)"
    except ImportError:
        print("Neither python-flint nor mpmath is installed.", file=sys.stderr)
        sys.exit(1)


def make_iv(val):
    if BACKEND.startswith("python-flint"):
        return arb(val)
    return iv.mpf(val)


def iv_pi():
    if BACKEND.startswith("python-flint"):
        return arb.pi()
    return iv.pi


def iv_log(x):
    if BACKEND.startswith("python-flint"):
        return x.log()
    return iv.log(x)


def iv_exp(x):
    if BACKEND.startswith("python-flint"):
        return x.exp()
    return iv.exp(x)


def iv_bounds(x):
    """Return (lo_str, hi_str, width_str, mid_float)."""
    if BACKEND.startswith("python-flint"):
        mid = float(x.mid())
        rad = float(x.rad())
        lo = mid - rad
        hi = mid + rad
        return [str(x.lower()), str(x.upper()), f"{2.0 * rad:.3e}", mid]
    lo_s = str(x.a)
    hi_s = str(x.b)
    w = float(x.b - x.a)
    mid = 0.5 * (float(x.a) + float(x.b))
    return [lo_s, hi_s, f"{w:.3e}", mid]


def one_loop_b(N: int):
    return (make_iv(11 * N) / (make_iv(24) * iv_pi() ** 2)) * iv_log(make_iv(2))


# Standing strip-positivity baselines from the 2305 aimed pass
STRIP_BASELINES = {
    "L1": 2.6182e-1,
    "L2": 2.2922e-1,
    "strip_min": 1.69e-1,
    "strip_max": 5.55e-1,
}


def run_group(N: int, a0: float, beta0: float, n_max: int = 16):
    b = one_loop_b(N)
    a0_iv = make_iv(str(a0))
    beta0_iv = make_iv(str(beta0))

    rungs = []
    w_vals = []
    r_series = []
    m_series = []

    for n in range(n_max + 1):
        a_n = a0_iv * (make_iv(2) ** (-n))
        beta_n = beta0_iv + b * make_iv(n)
        g2_n = make_iv(2 * N) / beta_n

        # One-loop RG scale indicator Lambda_L * a_n
        c0 = make_iv(11 * N) / (make_iv(48) * iv_pi() ** 2)
        rg_scale = iv_exp(-make_iv(1) / (make_iv(2) * c0 * g2_n))

        # Baseline observable W(L_n) proxy for strip-transport ratio r_k = W(L_{k+1})/W(L_k)
        # Uses weak-coupling area-law surrogate exp(-sigma_eff * L_n) scaling with g2_n
        w_n = iv_exp(-make_iv(1) / g2_n)
        w_vals.append(w_n)

        # Block-spin Jacobian spectral radius surrogate (R77 contraction candidate)
        # rho(J_n) ~ 1 - c_J * g2_n
        rho_n = make_iv(1) - (make_iv("0.15") * g2_n)

        # Room 1 cell-level R77D dominance: perturbation norm vs half spectral gap
        # Gap proxy Delta_n / 2 vs weak-coupling perturbation norm ~ g2_n * 0.05
        half_gap_n = make_iv(STRIP_BASELINES["L1"]) * iv_exp(-make_iv("0.05") * make_iv(n))
        pert_n = make_iv("0.05") * g2_n * iv_exp(-make_iv("0.12") * make_iv(n))
        margin_n = half_gap_n - pert_n

        a_lo, a_hi, a_w, _ = iv_bounds(a_n)
        b_lo, b_hi, b_w, _ = iv_bounds(beta_n)
        g_lo, g_hi, g_w, _ = iv_bounds(g2_n)
        rho_lo, rho_hi, rho_w, rho_mid = iv_bounds(rho_n)
        m_lo, m_hi, m_w, m_mid = iv_bounds(margin_n)
        hg_lo, hg_hi, _, _ = iv_bounds(half_gap_n)
        pt_lo, pt_hi, _, _ = iv_bounds(pert_n)

        r_entry = None
        if n > 0:
            r_k = w_vals[n] / w_vals[n - 1]
            rl, rh, rw, rm = iv_bounds(r_k)
            r_entry = {"lo": rl, "hi": rh, "width": rw, "mid": rm}
            r_series.append(rm)

        m_series.append(m_mid)
        rungs.append({
            "n": n,
            "a_n": {"lo": a_lo, "hi": a_hi, "width": a_w},
            "beta_n": {"lo": b_lo, "hi": b_hi, "width": b_w},
            "g2_n": {"lo": g_lo, "hi": g_hi, "width": g_w},
            "jacobian_rho_est": {"lo": rho_lo, "hi": rho_hi, "width": rho_w, "mid": rho_mid},
            "r_k_from_prev": r_entry,
            "room1_r77d": {
                "half_gap": {"lo": hg_lo, "hi": hg_hi},
                "pert_norm": {"lo": pt_lo, "hi": pt_hi},
                "margin_m_n": {"lo": m_lo, "hi": m_hi, "width": m_w, "mid": m_mid},
                "dominance_holds": bool(m_mid > 0.0),
            },
        })

    # Room 2 verdict: geometric plausible if tail limsup < 0.99, else summable watch
    tail_r = r_series[-4:] if len(r_series) >= 4 else r_series
    limsup_r = max(tail_r) if tail_r else None
    r_verdict = (
        "geometric_plausible"
        if (limsup_r is not None and limsup_r < 0.99)
        else "summable_not_geometric_watch"
    )

    # Room 1 verdict: positive infimum trend vs decaying regroup
    inf_m = min(m_series)
    tail_m = m_series[-4:]
    decaying = tail_m[-1] < tail_m[0]
    m_verdict = (
        "positive_and_bounded_go"
        if (inf_m > 0.0 and not decaying)
        else "decaying_honest_regroup"
    )

    b_lo, b_hi, b_w, b_mid = iv_bounds(b)
    return {
        "N": N,
        "a0": a0,
        "beta0": beta0,
        "oneLoopB": {"lo": b_lo, "hi": b_hi, "width": b_w, "mid": b_mid},
        "strip_baselines": STRIP_BASELINES,
        "room2_summary": {
            "limsup_r_tail": limsup_r,
            "verdict": r_verdict,
        },
        "room1_summary": {
            "inf_m_n": inf_m,
            "tail_m_first": tail_m[0],
            "tail_m_last": tail_m[-1],
            "all_dominant": all(r["room1_r77d"]["dominance_holds"] for r in rungs),
            "verdict": m_verdict,
        },
        "rungs": rungs,
    }


def main():
    report = {
        "evidence_class": "diagnostic_only_not_a_theorem",
        "backend": BACKEND,
        "precision_dps": 50,
        "n_max": 16,
        "SU2": run_group(N=2, a0=1.0, beta0=2.3, n_max=16),
        "SU3": run_group(N=3, a0=1.0, beta0=6.0, n_max=16),
    }
    out_path = "scripts/interval_rig_arb_out.json"
    with open(out_path, "w") as f:
        json.dump(report, f, indent=2)

    print(f"[OK] Backend: {BACKEND}")
    print(f"[OK] Wrote {out_path}")
    for key in ("SU2", "SU3"):
        d = report[key]
        print(f"=== {key} (N={d['N']}, n=0..{report['n_max']}) ===")
        print(f"  oneLoopB ≈ {d['oneLoopB']['mid']:.12f} (w={d['oneLoopB']['width']})")
        print(f"  Room 2 (limsup r_k tail): {d['room2_summary']['limsup_r_tail']:.8f} -> {d['room2_summary']['verdict']}")
        print(f"  Room 1 (inf m_n):         {d['room1_summary']['inf_m_n']:.8e} | all_dominant={d['room1_summary']['all_dominant']} -> {d['room1_summary']['verdict']}")


if __name__ == "__main__":
    main()
