"""
interval_rig_arb.py — Rooms 1 & 2 Diagnostic Rig (v3: Ruler Check + Trend Fields + Partial Live Pass)

DOCSTRING LAW (IV5 pattern, rig law):
  This script produces diagnostic evidence, NEVER a theorem.
  No number from it enters a Lean file except as a carded conjecture with a
  pre-registered fallback. The four rooms discharge only by real proofs.

UNITS RULING:
  - Raw cell margins (half_gap - pert_norm) are in dimensionless LATTICE units (m_lat_n).
  - Certificate `mkPhysicalMarginCertificate` demands PHYSICAL units: m_phys_n = m_lat_n / a_n.
  - Both are exported explicitly; Room 1 verdicts key on m_phys_n when live data is present.

PRE-REGISTERED FALLBACKS (carded before live data):
  (a) live m_phys_n floors > 0         -> go_confirmed_room_1
  (b) live m_phys_n decays toward 0    -> honest_regroup_ruler_or_respacing
  (c) live rho stabilizes below 1      -> geometric_alive
  (d) live rho drifts toward 1         -> summable_modulus_balaban_tilt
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


def estimate_ratio_trend(ratios):
    if len(ratios) < 2:
        return "insufficient_points"
    delta = ratios[-1] - ratios[0]
    if delta < -1e-5:
        return "accelerating_decay"
    if delta > 1e-5:
        return "decelerating_or_flattening"
    return "flat_ratio"


def estimate_rho_asymptote(rho_series):
    if len(rho_series) < 3:
        return {"mode": "insufficient_points", "linear_rung_to_1": None, "tail_slope": None}
    n0 = max(0, len(rho_series) - 5)
    tail = rho_series[n0:]
    slope = (tail[-1] - tail[0]) / max(1, len(tail) - 1)
    if slope > 1e-6 and tail[-1] < 1.0:
        rungs_left = (1.0 - tail[-1]) / slope
        rung_hit = (len(rho_series) - 1) + rungs_left
        return {
            "mode": "drifting_up_toward_1",
            "tail_slope": round(slope, 6),
            "linear_rung_to_1": round(rung_hit, 1),
        }
    return {
        "mode": "stabilized_below_1" if tail[-1] < 1.0 else "at_or_above_1",
        "tail_slope": round(slope, 6),
        "linear_rung_to_1": None,
    }


def run_group(group_name: str, N: int, a0: float, beta0: float, live_group, evidence_class: str, n_max: int = 16):
    b = one_loop_b(N)
    a0_iv = make_iv(str(a0))
    beta0_iv = make_iv(str(beta0))

    rungs = []
    w_vals = []
    r_series = []
    m_lat_series = []
    m_phys_series = []
    rho_series = []
    live_count = 0

    for n in range(n_max + 1):
        a_n = a0_iv * (make_iv(2) ** (-n))
        beta_n = beta0_iv + b * make_iv(n)
        g2_n = make_iv(2 * N) / beta_n

        live_row = None
        if live_group and "rungs" in live_group:
            live_row = next((row for row in live_group["rungs"] if row.get("n") == n), None)

        if live_row is not None:
            row_source = "live_cell_data"
            live_count += 1
            w_n = make_iv(str(live_row["W_L"]))
            rho_n = make_iv(str(live_row["jacobian_rho"]))
            half_gap_n = make_iv(str(live_row["half_gap"]))
            pert_n = make_iv(str(live_row["pert_norm"]))
        else:
            row_source = "surrogate_tautological_decay"
            casimir_f = make_iv(N * N - 1) / make_iv(2 * N)
            w_n = iv_exp(-casimir_f / (make_iv(1) + g2_n))
            rho_n = make_iv(1) - (make_iv("0.15") * casimir_f * g2_n)
            half_gap_n = make_iv(STRIP_BASELINES["L1"]) * iv_exp(-make_iv("0.05") * make_iv(n))
            pert_n = make_iv("0.05") * casimir_f * g2_n * iv_exp(-make_iv("0.12") * make_iv(n))

        w_vals.append(w_n)
        margin_lat_n = half_gap_n - pert_n
        margin_phys_n = margin_lat_n / a_n

        a_lo, a_hi, a_w, _ = iv_bounds(a_n)
        b_lo, b_hi, b_w, _ = iv_bounds(beta_n)
        g_lo, g_hi, g_w, _ = iv_bounds(g2_n)
        rho_lo, rho_hi, rho_w, rho_mid = iv_bounds(rho_n)
        ml_lo, ml_hi, ml_w, ml_mid = iv_bounds(margin_lat_n)
        mp_lo, mp_hi, mp_w, mp_mid = iv_bounds(margin_phys_n)

        r_entry = None
        if n > 0:
            r_k = w_vals[n] / w_vals[n - 1]
            rl, rh, rw, rm = iv_bounds(r_k)
            r_entry = {"lo": rl, "hi": rh, "width": rw, "mid": rm}
            r_series.append(rm)

        m_lat_series.append(ml_mid)
        m_phys_series.append(mp_mid)
        rho_series.append(rho_mid)

        rungs.append({
            "n": n,
            "source": row_source,
            "a_n": {"lo": a_lo, "hi": a_hi, "width": a_w},
            "beta_n": {"lo": b_lo, "hi": b_hi, "width": b_w},
            "g2_n": {"lo": g_lo, "hi": g_hi, "width": g_w},
            "jacobian_rho_est": {"lo": rho_lo, "hi": rho_hi, "width": rho_w, "mid": rho_mid},
            "r_k_from_prev": r_entry,
            "room1_r77d": {
                "margin_lat_n": {"lo": ml_lo, "hi": ml_hi, "width": ml_w, "mid": ml_mid},
                "margin_phys_n": {"lo": mp_lo, "hi": mp_hi, "width": mp_w, "mid": mp_mid},
                "dominance_holds": bool(ml_mid > 0.0),
            },
        })

    lat_tail_ratios = [m_lat_series[i] / m_lat_series[i - 1] for i in range(max(1, len(m_lat_series) - 4), len(m_lat_series))]
    phys_tail_ratios = [m_phys_series[i] / m_phys_series[i - 1] for i in range(max(1, len(m_phys_series) - 4), len(m_phys_series))]
    rho_asym = estimate_rho_asymptote(rho_series)
    tail_r = r_series[-4:] if len(r_series) >= 4 else r_series
    limsup_r = max(tail_r) if tail_r else None
    b_lo, b_hi, b_w, b_mid = iv_bounds(b)

    tautology_flag = "tail_shape_uninformative_for_room_1" if live_count == 0 else f"partial_or_full_live_count_{live_count}"

    return {
        "N": N,
        "a0": a0,
        "beta0": beta0,
        "live_rungs_count": live_count,
        "evidence_class": evidence_class,
        "room1_tautology_flag": tautology_flag,
        "oneLoopB": {"lo": b_lo, "hi": b_hi, "width": b_w, "mid": b_mid},
        "series": {
            "m_lat_n": m_lat_series,
            "m_phys_n": m_phys_series,
            "r_k": r_series,
            "jacobian_rho": rho_series,
        },
        "trend_fields": {
            "m_n_lat_ratio_trend": estimate_ratio_trend(lat_tail_ratios),
            "m_n_phys_ratio_trend": estimate_ratio_trend(phys_tail_ratios),
            "m_n_lat_tail_ratios": [round(x, 6) for x in lat_tail_ratios],
            "m_n_phys_tail_ratios": [round(x, 6) for x in phys_tail_ratios],
            "rho_asymptote_estimate": rho_asym,
        },
        "room2_summary": {
            "limsup_r_tail": limsup_r,
            "fallback_route": "summable_modulus_balaban_tilt" if (limsup_r is not None and limsup_r >= 0.99) else "geometric_alive",
        },
        "room1_summary": {
            "inf_m_lat_n": min(m_lat_series),
            "inf_m_phys_n": min(m_phys_series),
            "all_dominant": all(r["room1_r77d"]["dominance_holds"] for r in rungs),
            "units_verdict": "m_phys_growing_go_shape" if m_phys_series[-1] > m_phys_series[0] else "m_phys_decaying_regroup",
        },
        "rungs": rungs,
    }


def main():
    live_data, evidence_class = load_live_data()
    report = {
        "evidence_class": evidence_class,
        "units_ruling": "raw=lattice; certificate=physical (m_phys_n = m_lat_n / a_n)",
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

    print(f"[OK] Backend: {BACKEND} | Evidence: {evidence_class}")
    print(f"[OK] Units ruling: {report['units_ruling']}")
    for key in ("SU2", "SU3"):
        d = report[key]
        tf = d["trend_fields"]
        print(f"=== {key} (live_rungs={d['live_rungs_count']}, tautology={d['room1_tautology_flag']}) ===")
        print(f"  m_lat:  inf={d['room1_summary']['inf_m_lat_n']:.6f} | tail_ratios={tf['m_n_lat_tail_ratios']} ({tf['m_n_lat_ratio_trend']})")
        print(f"  m_phys: inf={d['room1_summary']['inf_m_phys_n']:.6f} | tail_ratios={tf['m_n_phys_tail_ratios']} ({tf['m_n_phys_ratio_trend']}) -> {d['room1_summary']['units_verdict']}")
        print(f"  rho asymptote: {tf['rho_asymptote_estimate']}")


if __name__ == "__main__":
    main()
