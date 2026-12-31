"""
interval_rig_proto.py — Dyadic-matched mpmath.iv prototype rig for:
  - C1.3 physical trajectory: a_n = a0 * 2^(-n), beta_n = beta0 + oneLoopB(N) * n
  - C2   PhysicalMarginCertificate (hclust uniform mass-floor enclosure)
  - C2.1 PhysicalCauchyCertificate (htend Cauchy modulus enclosure)
"""
import json
import sys

try:
    from mpmath import iv, mp
except ImportError:
    print("mpmath not found. Install with: python3 -m pip install mpmath", file=sys.stderr)
    sys.exit(1)

iv.dps = 50  # 50-digit rigorous interval precision

def one_loop_b(N: int):
    return (iv.mpf(11 * N) / (iv.mpf(24) * iv.pi ** 2)) * iv.log(iv.mpf(2))

def dyadic_rungs(N: int, a0: float, beta0: float, n_max: int = 8):
    b = one_loop_b(N)
    a0_iv = iv.mpf(str(a0))
    beta0_iv = iv.mpf(str(beta0))
    rows = []
    for n in range(n_max + 1):
        a_n = a0_iv * (iv.mpf(2) ** (-n))
        beta_n = beta0_iv + b * iv.mpf(n)
        # Placeholder baseline lattice observables on rung n:
        # 1) Dyadic spacing ratio & inverse coupling g_n^2 = 2N / beta_n
        g2_n = iv.mpf(2 * N) / beta_n
        # 2) One-loop RG invariant scale indicator Lambda_L * a_n (should scale like 2^(-n))
        rg_scale = iv.exp(-iv.mpf(1) / (iv.mpf(2) * (iv.mpf(11 * N) / (iv.mpf(48) * iv.pi ** 2)) * g2_n))
        rows.append({
            "n": n,
            "a_n": [str(a_n.a), str(a_n.b)],
            "beta_n": [str(beta_n.a), str(beta_n.b)],
            "g2_n": [str(g2_n.a), str(g2_n.b)],
            "rg_scale": [str(rg_scale.a), str(rg_scale.b)],
        })
    return {
        "N": N,
        "oneLoopB": [str(b.a), str(b.b)],
        "a0": a0,
        "beta0": beta0,
        "rungs": rows,
    }

def main():
    report = {
        "precision_dps": iv.dps,
        "SU2": dyadic_rungs(N=2, a0=1.0, beta0=2.3, n_max=8),
        "SU3": dyadic_rungs(N=3, a0=1.0, beta0=6.0, n_max=8),
    }
    out_path = "scripts/interval_rig_proto_out.json"
    with open(out_path, "w") as f:
        json.dump(report, f, indent=2)
    print(f"[OK] Wrote {out_path}")
    for group in ("SU2", "SU3"):
        d = report[group]
        print(f"=== {group} (N={d['N']}) ===")
        print(f"  oneLoopB in [{d['oneLoopB'][0][:14]}, {d['oneLoopB'][1][:14]}]")
        for r in d["rungs"][:4]:
            print(f"  n={r['n']}: a_n=[{r['a_n'][0][:10]}, {r['a_n'][1][:10]}]  "
                  f"beta_n=[{r['beta_n'][0][:12]}, {r['beta_n'][1][:12]}]  "
                  f"g2_n=[{r['g2_n'][0][:10]}, {r['g2_n'][1][:10]}]")

if __name__ == "__main__":
    main()
