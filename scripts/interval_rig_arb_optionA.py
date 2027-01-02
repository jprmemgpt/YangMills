"""
interval_rig_arb_optionA.py — Re-Issued 50-dps mpmath.iv Pass on Audited Option-A Receipts
(4^4 Option-A + 6^4 n=5 Option-A + 8^4 n=6 Option-A STRICT; pre-audit interval_rig_arb_out.json preserved as history)

DOCSTRING LAW (IV5 pattern, rig law):
  Diagnostic evidence only — NEVER a theorem.
"""
import json
import mpmath as mp

mp.iv.dps = 50

def iv_val(val, err):
    v = mp.mpf(str(val)); e = mp.mpf(str(err))
    return mp.iv.mpf([v - e, v + e])

def summarize_sky(name, rungs):
    out_rungs = []
    min_mlat_lo = None
    min_mphys_lo = None
    ratios = []
    for i, r in enumerate(rungs):
        n = r["n"]
        ml_iv = iv_val(r["m_lat"], r["m_lat_std"])
        mp_iv = ml_iv * (2 ** n)
        ml_lo, ml_hi = float(ml_iv.a), float(ml_iv.b)
        mp_lo, mp_hi = float(mp_iv.a), float(mp_iv.b)
        min_mlat_lo = ml_lo if min_mlat_lo is None else min(min_mlat_lo, ml_lo)
        min_mphys_lo = mp_lo if min_mphys_lo is None else min(min_mphys_lo, mp_lo)
        if i > 0:
            prev_mp = iv_val(rungs[i-1]["m_lat"], rungs[i-1]["m_lat_std"]) * (2 ** rungs[i-1]["n"])
            ratios.append(float((mp_iv / prev_mp).mid))
        out_rungs.append({
            "n": n, "source": r["source"],
            "m_lat_iv": [f"{ml_lo:.10f}", f"{ml_hi:.10f}"],
            "m_phys_iv": [f"{mp_lo:.10f}", f"{mp_hi:.10f}"],
        })
    print(f"=== {name} (audited live rungs={len(rungs)}) ===")
    print(f"  m_lat  inf (lower bound across live rungs): {min_mlat_lo:.6f}")
    print(f"  m_phys inf (lower bound across live rungs): {min_mphys_lo:.6f}")
    print(f"  m_phys step ratios: {[round(x, 4) for x in ratios]}")
    return {
        "live_rungs": len(rungs),
        "m_lat_inf": f"{min_mlat_lo:.10f}",
        "m_phys_inf": f"{min_mphys_lo:.10f}",
        "m_phys_step_ratios": [round(x, 6) for x in ratios],
        "rungs": out_rungs,
    }

def main():
    with open("scripts/live_cell_data_optionA.json") as f:
        cA = json.load(f)
    with open("scripts/live_deep_data.json") as f:
        d = json.load(f)

    su2_rungs = [{"n": r["n"], "m_lat": r["m_lat"], "m_lat_std": r["m_lat_std"], "source": "4^4_optionA"} for r in cA["groups"]["SU2"]]
    su2_5 = d["SU2_optionA_600"]
    su2_rungs.append({"n": 5, "m_lat": su2_5["m_lat"], "m_lat_std": su2_5["m_lat_std"], "source": "6^4_optionA_600"})

    su3_rungs = [{"n": r["n"], "m_lat": r["m_lat"], "m_lat_std": r["m_lat_std"], "source": "4^4_optionA"} for r in cA["groups"]["SU3"]]
    su3_5 = d["SU3_optionA"]
    su3_5_std = (float(su3_5["half_gap_std"])**2 + float(su3_5["pert_norm_std"])**2) ** 0.5
    su3_rungs.append({"n": 5, "m_lat": su3_5["m_lat"], "m_lat_std": f"{su3_5_std:.10f}", "source": "6^4_optionA"})
    su3_6 = d["SU3_8pow4_n6_optionA_strict"]
    su3_rungs.append({"n": 6, "m_lat": su3_6["m_lat"], "m_lat_std": su3_6["m_lat_std"], "source": "8^4_optionA_strict"})

    out = {
        "evidence_class": "audited_optionA_live_rungs",
        "units_ruling": "raw=lattice; certificate=physical (m_phys_n = m_lat_n * 2^n)",
        "backend": "mpmath.iv",
        "precision_dps": 50,
        "pre_audit_history": "scripts/interval_rig_arb_out.json",
        "SU2": summarize_sky("SU2", su2_rungs),
        "SU3": summarize_sky("SU3", su3_rungs),
    }
    with open("scripts/interval_rig_arb_optionA_out.json", "w") as f:
        json.dump(out, f, indent=2)
    print("[OK] Wrote scripts/interval_rig_arb_optionA_out.json")

if __name__ == "__main__":
    main()
