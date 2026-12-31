"""
interval_rig_arb.py — Rooms 1 & 2 Diagnostic Rig (v2: Gen's Three Rulings Applied)

DOCSTRING LAW (IV5 pattern, rig law):
  This script produces diagnostic evidence, NEVER a theorem.
  No number from it enters a Lean file except as a carded conjecture with a
  pre-registered fallback. The four rooms discharge only by real proofs.

Backend:
  - mpmath.iv at 50 dps is certified for diagnostic runs.
  - python-flint (Arb) is used automatically if installed, and is mandatory
    only at certificate-grade production intervals.

Live Data Hook:
  - If `scripts/live_cell_data.json` exists, loads live cell-level W(L) tables,
    strip-positivity sector bounds, R77D perturbation norms, and block-spin
    Jacobian spectral radii per (group, n).
  - Otherwise runs clearly flagged `surrogate_pending_live_data` mode so
    evidence class and trend verdict are never conflated.
"""
import json
import os
import sys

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
        BACKEND = "mpmath.iv (50 dps certified diagnostic)"
    except ImportError:
        print("Neither python-flint nor mpmath is installed.", file=sys.stderr)
        sys.exit(1)


def make_iv(val):
    return arb(val) if BACKEND.startswith("python-flint") else iv.mpf(val)


def iv_pi():
    return arb.pi() if BACKEND.startswith("python-flint") else iv.pi


def iv_log(x):
    return x.log() if BACKEND.startswith("python-flint") else iv.log(x)


def iv_exp(x):
    return x.exp() if BACKEND.startswith("python-flint") else iv.exp(x)


def iv_bounds(x):
    if BACKEND.startswith("python-flint"):
        mid = float(x.mid())
        rad = float(x.rad())
        return [str(x.lower()), str(x.upper()), f"{2.0 * rad:.3e}", mid]
    lo_s, hi_s = str(x.a), str(x.b)
    w = float(x.b - x.a)
    mid = 0.5 * (float(x.a) + float(x.b))
    return [lo_s, hi_s, f"{w:.3e}", mid]


def one_loop_b(N: int):
    return (make_iv(11 * N) / (make_iv(24) * iv_pi() ** 2)) * iv_log(make_iv(2))


STRIP_BASELINES = {
    "L1": 2.6182e-1,
    "L2": 2.2922e-1,
    "strip_min": 1.69e-1,
    "strip_max": 5.55e-1,
}


def load_live_data(path="scripts/live_cell_data.json"):
    if os.path.exists(path):
        with open(path) as f:
            return json.load(f), "live_cell_data"
    return None, "surrogate_pending_live_data"


def run_group(group_name: str, N: int, a0: float, beta0: float, live_group, evidence_class: str, n_max: int = 16):
    b = one_loop_b(N)
    a0_iv = make_iv(str(a0))
    beta0_iv = make_iv(str(beta0))

    rungs = []
    w_vals = []
    r_series = []
    m_series = []
    rho_series = []

    for n in range(n_max + 1):
        a_n = a0_iv * (make_iv(2) ** (-n))
        beta_n = beta0_iv + b * make_iv(n)
        g2_n = make_iv(2 * N) / beta_n

        # Pull live cell data if supplied, else N-explicit surrogate flagged clearly
        live_row = None
        if live_group and "rungs" in live_group:
            live_row = next((row for row in live_group["rungs"] if row.get("n") == n), None)

        if live_row is not None:
            w_n = make_iv(str(live_row["W_L"]))
            rho_n = make_iv(str(live_row["jacobian_rho"]))
            half_gap_n = make_iv(str(live_row["half_gap"]))
            pert_n = make_iv(str(live_row["pert_norm"]))
        else:
            # Explicit N-bearing surrogate (does NOT cancel N) — diagnostic pipeline only
            casimir_f = make_iv(N * N - 1) / make_iv(2 * N)
            w_n = iv_exp(-casimir_f / (make_iv(1) + g2_n))
            rho_n = make_iv(1) - (make_iv("0.15") * casimir_f * g2_n)
            half_gap_n = make_iv(STRIP_BASELINES["L1"]) * iv_exp(-make_iv("0.05") * make_iv(n))
            pert_n = make_iv("0.05") * casimir_f * g2_n * iv_exp(-make_iv("0.12") * make_iv(n))

        w_vals.append(w_n)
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
        rho_series.append(rho_mid)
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

    # Room 2 trend (never conflated with evidence class)
    tail_r = r_series[-4:] if len(r_series) >= 4 else r_series
    limsup_r = max(tail_r) if tail_r else None
    if limsup_r is not None and limsup_r < 0.70:
        r_trend = "strong_geometric_cluster_tilt"
    elif limsup_r is not None and limsup_r < 0.99:
        r_trend = "weak_geometric_balaban_summable_tilt"
    else:
        r_trend = "summable_not_geometric_watch"

    # Room 1 trend: inf > 0 and all dominant = conditional GO shape
    inf_m = min(m_series)
    all_dom = all(r["room1_r77d"]["dominance_holds"] for r in rungs)
    m_trend = "conditional_go_shape" if (inf_m > 0.0 and all_dom) else "regroup_shape"

    b_lo, b_hi, b_w, b_mid = iv_bounds(b)
    return {
        "N": N,
        "a0": a0,
        "beta0": beta0,
        "evidence_class": evidence_class,
        "oneLoopB": {"lo": b_lo, "hi": b_hi, "width": b_w, "mid": b_mid},
        "strip_baselines": STRIP_BASELINES,
        "series": {
            "m_n": m_series,
            "r_k": r_series,
            "jacobian_rho": rho_series,
        },
        "room2_summary": {
            "limsup_r_tail": limsup_r,
            "trend_verdict": r_trend,
            "status": "suspended_pending_live_data" if evidence_class != "live_cell_data" else "live_adjudication_ready",
        },
        "room1_summary": {
            "inf_m_n": inf_m,
            "all_dominant": all_dom,
            "trend_verdict": m_trend,
            "status": "conditional_go_pending_live_data" if evidence_class != "live_cell_data" else "live_adjudication_ready",
        },
        "rungs": rungs,
    }


def main():
    live_data, evidence_class = load_live_data()
    report = {
        "evidence_class": evidence_class,
        "backend": BACKEND,
        "precision_dps": 50,
        "n_max": 16,
        "SU2": run_group("SU2", N=2, a0=1.0, beta0=2.3,
                         live_group=(live_data or {}).get("SU2"),
                         evidence_class=evidence_class, n_max=16),
        "SU3": run_group("SU3", N=3, a0=1.0, beta0=6.0,
                         live_group=(live_data or {}).get("SU3"),
                         evidence_class=evidence_class, n_max=16),
    }
    out_path = "scripts/interval_rig_arb_out.json"
    with open(out_path, "w") as f:
        json.dump(report, f, indent=2)

    print(f"[OK] Backend: {BACKEND}")
    print(f"[OK] Evidence class: {evidence_class}")
    print(f"[OK] Wrote {out_path} (full m_n, r_k, jacobian_rho series included)")
    for key in ("SU2", "SU3"):
        d = report[key]
        print(f"=== {key} (N={d['N']}, n=0..{report['n_max']}) ===")
        print(f"  oneLoopB ≈ {d['oneLoopB']['mid']:.12f} (w={d['oneLoopB']['width']})")
        print(f"  Room 2 (limsup r_k tail): {d['room2_summary']['limsup_r_tail']:.8f} -> {d['room2_summary']['trend_verdict']} [{d['room2_summary']['status']}]")
        print(f"  Room 1 (inf m_n):         {d['room1_summary']['inf_m_n']:.8e} | all_dominant={d['room1_summary']['all_dominant']} -> {d['room1_summary']['trend_verdict']} [{d['room1_summary']['status']}]")


if __name__ == "__main__":
    main()
