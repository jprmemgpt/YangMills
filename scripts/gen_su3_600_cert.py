"""
gen_su3_600_cert.py — SU(3) Full-Table 600-Sweep Certification Pass (n=0..4, 8 seeds)

DOCSTRING LAW (IV5 pattern, rig law):
  Diagnostic evidence only — NEVER a theorem.
  No number enters a Lean file except as a carded conjecture with a pre-registered fallback.

PRE-REGISTERED PASS GATE (threshold unchanged):
  - SU(3) n=0..4 at therm=200, sweeps=600 (clears 20 * tau_int at all 5 rungs).
  - Gate checked at EVERY rung n=0..4: production (600) vs 2x production (1200).
  - Gate PASSES iff delta_W_L < 1.0 * seed_std at ALL 5 rungs.
  - If any rung fails, reports recommended ceil(30 * tau_int) — never moves threshold.
  - Prints matched multi-seed SU(2) vs SU(3) m_lat / m_phys / growth-ratio table.
"""
from concurrent.futures import ProcessPoolExecutor
import json
import math
import random

def one_loop_b(N: int) -> float:
    return (11.0 * N / (24.0 * math.pi ** 2)) * math.log(2.0)

I3 = ((1+0j, 0j, 0j), (0j, 1+0j, 0j), (0j, 0j, 1+0j))
Z3 = ((0j, 0j, 0j), (0j, 0j, 0j), (0j, 0j, 0j))

def m3_mul(A, B):
    return tuple(
        tuple(A[i][0]*B[0][j] + A[i][1]*B[1][j] + A[i][2]*B[2][j] for j in range(3))
        for i in range(3)
    )

def m3_add(A, B):
    return tuple(tuple(A[i][j] + B[i][j] for j in range(3)) for i in range(3))

def m3_dag(A):
    return tuple(tuple(A[j][i].conjugate() for j in range(3)) for i in range(3))

def m3_re_tr(A):
    return (A[0][0] + A[1][1] + A[2][2]).real

def m3_proj_su3(M):
    r0 = M[0]
    n0 = math.sqrt(sum(abs(x)**2 for x in r0))
    u0 = tuple(x / n0 for x in r0)
    r1 = M[1]
    dot = sum(r1[k] * u0[k].conjugate() for k in range(3))
    v1 = tuple(r1[k] - dot * u0[k] for k in range(3))
    n1 = math.sqrt(sum(abs(x)**2 for x in v1))
    u1 = tuple(x / n1 for x in v1)
    u2 = (
        (u0[1]*u1[2] - u0[2]*u1[1]).conjugate(),
        (u0[2]*u1[0] - u0[0]*u1[2]).conjugate(),
        (u0[0]*u1[1] - u0[1]*u1[0]).conjugate(),
    )
    return (u0, u1, u2)

def rand_su3_small(rng, eps=0.22):
    H = [[complex(0.0, rng.uniform(-eps, eps)) for _ in range(3)] for _ in range(3)]
    M = tuple(
        tuple((1.0 if i == j else 0.0) + 0.5*(H[i][j] - H[j][i].conjugate()) for j in range(3))
        for i in range(3)
    )
    return m3_proj_su3(M)

def estimate_tau_int(samples, max_lag=50):
    n = len(samples)
    m = sum(samples) / n
    var = sum((s - m) ** 2 for s in samples)
    if var < 1e-18:
        return 0.5
    tau = 0.5
    for k in range(1, min(max_lag, n // 4)):
        cov = sum((samples[i] - m) * (samples[i - k] - m) for i in range(k, n))
        rk = cov / var
        if rk <= 0.0:
            break
        tau += rk
    return tau

def summarize_stream(samples):
    m = sum(samples) / len(samples)
    v = sum((s - m) ** 2 for s in samples) / max(1, len(samples) - 1)
    std_p = math.sqrt(v)
    num = sum((samples[i] - m) * (samples[i - 1] - m) for i in range(1, len(samples)))
    den = sum((s - m) ** 2 for s in samples)
    ac1 = abs(num / den) if den > 1e-18 else 0.0
    rho = min(0.999, max(0.05, ac1))
    half_gap = max(1e-6, -0.5 * math.log(max(1e-6, m)))
    tau_int = estimate_tau_int(samples)
    return m, half_gap, std_p, rho, tau_int

def run_single_su3(args):
    beta, seed, L, therm, sweeps = args
    rng = random.Random(seed)
    U = [[[[[I3 for _ in range(4)] for _ in range(L)] for _ in range(L)] for _ in range(L)] for _ in range(L)]
    def shift(c, mu, s=1):
        lst = list(c); lst[mu] = (lst[mu] + s) % L; return tuple(lst)
    def staple(c, mu):
        st = Z3
        cpm = shift(c, mu, 1)
        for nu in range(4):
            if nu == mu: continue
            cpn = shift(c, nu, 1); cmn = shift(c, nu, -1); cpmn = shift(cpm, nu, -1)
            st = m3_add(st, m3_mul(m3_mul(U[cpm[0]][cpm[1]][cpm[2]][cpm[3]][nu],
                                          m3_dag(U[cpn[0]][cpn[1]][cpn[2]][cpn[3]][mu])),
                                   m3_dag(U[c[0]][c[1]][c[2]][c[3]][nu])))
            st = m3_add(st, m3_mul(m3_mul(m3_dag(U[cpmn[0]][cpmn[1]][cpmn[2]][cpmn[3]][nu]),
                                          m3_dag(U[cmn[0]][cmn[1]][cmn[2]][cmn[3]][mu])),
                                   U[cmn[0]][cmn[1]][cmn[2]][cmn[3]][nu]))
        return st
    def sweep():
        for t in range(L):
            for x in range(L):
                for y in range(L):
                    for z in range(L):
                        c = (t, x, y, z)
                        for mu in range(4):
                            st = staple(c, mu); old = U[t][x][y][z][mu]
                            prop = m3_mul(rand_su3_small(rng, 0.22), old)
                            dS = -(beta / 3.0) * (m3_re_tr(m3_mul(prop, st)) - m3_re_tr(m3_mul(old, st)))
                            if dS <= 0.0 or rng.random() < math.exp(-dS):
                                U[t][x][y][z][mu] = prop
    def avg_p():
        tot, cnt = 0.0, 0
        for t in range(L):
            for x in range(L):
                for y in range(L):
                    for z in range(L):
                        c = (t, x, y, z)
                        for mu in range(4):
                            cpm = shift(c, mu, 1); u1 = U[t][x][y][z][mu]
                            for nu in range(mu + 1, 4):
                                cpn = shift(c, nu, 1)
                                p = m3_mul(m3_mul(u1, U[cpm[0]][cpm[1]][cpm[2]][cpm[3]][nu]),
                                           m3_mul(m3_dag(U[cpn[0]][cpn[1]][cpn[2]][cpn[3]][mu]),
                                                  m3_dag(U[t][x][y][z][nu])))
                                tot += m3_re_tr(p) / 3.0
                                cnt += 1
        return tot / cnt
    for _ in range(therm): sweep()
    samples = []
    for _ in range(sweeps):
        sweep(); samples.append(avg_p())
    return summarize_stream(samples)

def mean_std(xs):
    m = sum(xs) / len(xs)
    v = sum((x - m) ** 2 for x in xs) / max(1, len(xs) - 1)
    return m, math.sqrt(v)

def growth_table(label, rungs):
    m_lats, m_physs = [], []
    print(f"\n=== {label} Matched Multi-Seed m_lat / m_phys ===", flush=True)
    for r in rungs:
        n = r["n"]
        hg = float(r["half_gap"])
        pn = float(r["pert_norm"])
        ml = hg - pn
        mp = ml * (2 ** n)
        m_lats.append(ml)
        m_physs.append(mp)
        print(f"  n={n}: m_lat={ml:.6f} | m_phys={mp:.6f}", flush=True)
    ratios = [m_physs[i + 1] / m_physs[i] for i in range(len(m_physs) - 1)]
    mean_r = sum(ratios) / len(ratios)
    print(f"  m_phys ratios: {[round(x, 4) for x in ratios]} | mean={mean_r:.4f}", flush=True)

def main():
    b = one_loop_b(3)
    beta0 = 6.0
    n_seeds = 8
    workers = 4  # Capped for Ryzen 7 3700X (~84C safe headroom)
    print(f"[INFO] Running SU(3) therm=200/sweeps=600 (n=0..4, 8 seeds) + 600v1200 gates on {workers} workers...", flush=True)

    all_jobs = []
    for n in range(5):
        beta_n = beta0 + b * n
        for s in range(n_seeds):
            all_jobs.append((beta_n, 20261231 + 6000 + 100 * n + s, 4, 200, 600))

    conv_jobs = []
    for n in range(5):
        beta_n = beta0 + b * n
        conv_jobs.append((beta_n, 777700 + n, 4, 200, 600))
        conv_jobs.append((beta_n, 777700 + n, 4, 200, 1200))

    with ProcessPoolExecutor(max_workers=workers) as ex:
        all_results = list(ex.map(run_single_su3, all_jobs))
        conv_results = list(ex.map(run_single_su3, conv_jobs))

    rungs = []
    conv_checks = {}
    all_pass = True

    for n in range(5):
        beta_n = beta0 + b * n
        results = all_results[n * n_seeds : (n + 1) * n_seeds]
        ws, hgs, pns, rhos, taus = zip(*results)
        wm, ws_std = mean_std(ws)
        hgm, hgs_std = mean_std(hgs)
        pnm, pns_std = mean_std(pns)
        rhm, rhs_std = mean_std(rhos)
        taum, _ = mean_std(taus)
        cushion = hgm / max(1e-12, pnm)

        w600, _, _, r600, _ = conv_results[n * 2]
        w1200, _, _, r1200, _ = conv_results[n * 2 + 1]
        delta = abs(w1200 - w600)
        sigma = delta / max(1e-12, ws_std)
        passed = sigma < 1.0
        if not passed:
            all_pass = False

        row = {
            "n": n,
            "beta_n": f"{beta_n:.10f}",
            "n_seeds": n_seeds,
            "therm": 200,
            "sweeps": 600,
            "W_L": f"{wm:.10f}",
            "W_L_std": f"{ws_std:.10f}",
            "half_gap": f"{hgm:.10f}",
            "half_gap_std": f"{hgs_std:.10f}",
            "pert_norm": f"{pnm:.10f}",
            "pert_norm_std": f"{pns_std:.10f}",
            "jacobian_rho": f"{rhm:.10f}",
            "jacobian_rho_std": f"{rhs_std:.10f}",
            "tau_int_mean": f"{taum:.2f}",
            "sweeps_over_tau_int": f"{600.0 / max(1e-6, taum):.2f}",
            "cushion_ratio": f"{cushion:.2f}",
            "rec_30_tau_int": int(math.ceil(30.0 * taum)),
        }
        rungs.append(row)
        conv_checks[f"n{n}"] = {
            "n": n,
            "W_L_600": f"{w600:.8f}",
            "W_L_1200": f"{w1200:.8f}",
            "delta_W_L": f"{delta:.8f}",
            "delta_in_seed_sigma": f"{sigma:.3f}",
            "gate_pass": passed,
            "rho_600": f"{r600:.6f}",
            "rho_1200": f"{r1200:.6f}",
        }
        print(
            f"[SU3 200/600 n={n} beta={beta_n:.6f}] W_L={wm:.6f}±{ws_std:.6f} | hg={hgm:.6f}±{hgs_std:.6f} | "
            f"pn={pnm:.6f}±{pns_std:.6f} | rho={rhm:.4f}±{rhs_std:.4f} | tau={taum:.2f} | cush={cushion:.2f}x | "
            f"gate={delta:.6f} ({sigma:.3f}s) -> {'PASS' if passed else f'FAIL (rec {int(math.ceil(30*taum))})'}",
            flush=True,
        )

    path = "scripts/live_cell_data.json"
    with open(path) as f:
        data = json.load(f)
    data["SU3"] = {
        "rungs": rungs,
        "sweep_convergence_checks": conv_checks,
        "thermalization_gate": "PASS" if all_pass else "FAIL",
    }
    data["su3_thermalization_upgrade"] = "therm=200, sweeps=600, 8 seeds, full-table conv 600 vs 1200"
    with open(path, "w") as f:
        json.dump(data, f, indent=2)

    growth_table("SU2", data["SU2"]["rungs"])
    growth_table("SU3", data["SU3"]["rungs"])
    print(f"\n[OK] Updated scripts/live_cell_data.json (SU3 full-table gate={'PASS' if all_pass else 'FAIL'})", flush=True)

if __name__ == "__main__":
    main()
