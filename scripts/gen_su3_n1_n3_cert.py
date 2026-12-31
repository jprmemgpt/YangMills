"""
gen_su3_n1_n3_cert.py — Targeted ceil(30*tau_int) Cert Pass for SU(3) n=1 & n=3
                        + Delta-Method Growth-Ratio Error Propagation (SU2 vs SU3)

DOCSTRING LAW (IV5 pattern, rig law):
  Diagnostic evidence only — NEVER a theorem.
  No number enters a Lean file except as a carded conjecture with a pre-registered fallback.

PRE-REGISTERED FALLBACK GATE (threshold unchanged):
  - n=0, n=2, n=4 stand untouched from commit 40e9a89 (no reruns).
  - n=1: therm=200, sweeps=780 (8 seeds) | gate: 780 vs 1560, delta_W_L < 1.0 * seed_std.
  - n=3: therm=200, sweeps=751 (8 seeds) | gate: 751 vs 1502, delta_W_L < 1.0 * seed_std.
  - If either bites again, reports ceil(40 * tau_int) with re-measured tau_int.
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

def estimate_tau_int(samples, max_lag=60):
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

def delta_method_growth(label, rungs):
    m_lats, m_physs, mp_stds = [], [], []
    print(f"\n=== {label} Growth Ratios (Delta-Method Propagated Stds) ===", flush=True)
    for r in rungs:
        n = r["n"]
        hg, hg_s = float(r["half_gap"]), float(r["half_gap_std"])
        pn, pn_s = float(r["pert_norm"]), float(r["pert_norm_std"])
        ml = hg - pn
        ml_s = math.sqrt(hg_s**2 + pn_s**2)
        mp = ml * (2 ** n)
        mp_s = ml_s * (2 ** n)
        m_lats.append(ml)
        m_physs.append(mp)
        mp_stds.append(mp_s)
        print(f"  n={n}: m_phys={mp:.6f}±{mp_s:.6f} (m_lat={ml:.6f}±{ml_s:.6f})", flush=True)
    ratios, r_stds = [], []
    for i in range(len(m_physs) - 1):
        R = m_physs[i + 1] / m_physs[i]
        rel = math.sqrt((mp_stds[i + 1] / m_physs[i + 1])**2 + (mp_stds[i] / m_physs[i])**2)
        R_s = R * rel
        ratios.append(R)
        r_stds.append(R_s)
        print(f"  R_{i}->{i+1}: {R:.4f}±{R_s:.4f}", flush=True)
    mean_r = sum(ratios) / len(ratios)
    mean_r_s = math.sqrt(sum(s**2 for s in r_stds)) / len(r_stds)
    print(f"  mean ratio: {mean_r:.4f}±{mean_r_s:.4f} (quadrature/indep seed bars)", flush=True)
    return {"m_phys": m_physs, "m_phys_std": mp_stds, "ratios": ratios, "ratio_stds": r_stds, "mean_ratio": mean_r, "mean_ratio_std": mean_r_s}

def main():
    b = one_loop_b(3)
    beta0 = 6.0
    n_seeds = 8
    workers = 4
    targets = [(1, 780), (3, 751)]

    path = "scripts/live_cell_data.json"
    with open(path) as f:
        data = json.load(f)

    print(f"[INFO] Running SU(3) ceil(30*tau_int) cert pass for n=1 (780/1560) & n=3 (751/1502) on {workers} workers...", flush=True)
    all_jobs, conv_jobs = [], []
    for n, sw in targets:
        beta_n = beta0 + b * n
        for s in range(n_seeds):
            all_jobs.append((beta_n, 20261231 + 9000 + 100 * n + s, 4, 200, sw))
        conv_jobs.append((beta_n, 666600 + n, 4, 200, sw))
        conv_jobs.append((beta_n, 666600 + n, 4, 200, sw * 2))

    with ProcessPoolExecutor(max_workers=workers) as ex:
        all_results = list(ex.map(run_single_su3, all_jobs))
        conv_results = list(ex.map(run_single_su3, conv_jobs))

    for idx, (n, sw) in enumerate(targets):
        beta_n = beta0 + b * n
        res = all_results[idx * n_seeds : (idx + 1) * n_seeds]
        ws, hgs, pns, rhos, taus = zip(*res)
        wm, ws_std = mean_std(ws)
        hgm, hgs_std = mean_std(hgs)
        pnm, pns_std = mean_std(pns)
        rhm, rhs_std = mean_std(rhos)
        taum, _ = mean_std(taus)
        cushion = hgm / max(1e-12, pnm)

        w1, _, _, r1, _ = conv_results[idx * 2]
        w2, _, _, r2, _ = conv_results[idx * 2 + 1]
        delta = abs(w2 - w1)
        sigma = delta / max(1e-12, ws_std)
        passed = sigma < 1.0
        rec40 = int(math.ceil(40.0 * taum))

        data["SU3"]["rungs"][n] = {
            "n": n,
            "beta_n": f"{beta_n:.10f}",
            "n_seeds": n_seeds,
            "therm": 200,
            "sweeps": sw,
            "W_L": f"{wm:.10f}",
            "W_L_std": f"{ws_std:.10f}",
            "half_gap": f"{hgm:.10f}",
            "half_gap_std": f"{hgs_std:.10f}",
            "pert_norm": f"{pnm:.10f}",
            "pert_norm_std": f"{pns_std:.10f}",
            "jacobian_rho": f"{rhm:.10f}",
            "jacobian_rho_std": f"{rhs_std:.10f}",
            "tau_int_mean": f"{taum:.2f}",
            "sweeps_over_tau_int": f"{sw / max(1e-6, taum):.2f}",
            "cushion_ratio": f"{cushion:.2f}",
            "rec_40_tau_int": rec40,
        }
        data["SU3"]["sweep_convergence_checks"][f"n{n}"] = {
            "n": n,
            f"W_L_{sw}": f"{w1:.8f}",
            f"W_L_{sw*2}": f"{w2:.8f}",
            "delta_W_L": f"{delta:.8f}",
            "delta_in_seed_sigma": f"{sigma:.3f}",
            "gate_pass": passed,
            f"rho_{sw}": f"{r1:.6f}",
            f"rho_{sw*2}": f"{r2:.6f}",
        }
        print(
            f"[SU3 200/{sw} n={n} beta={beta_n:.6f}] W_L={wm:.6f}±{ws_std:.6f} | hg={hgm:.6f}±{hgs_std:.6f} | "
            f"pn={pnm:.6f}±{pns_std:.6f} | rho={rhm:.4f}±{rhs_std:.4f} | tau={taum:.2f} | cush={cushion:.2f}x | "
            f"gate={delta:.6f} ({sigma:.3f}s) -> {'PASS' if passed else f'FAIL (rec 40*tau={rec40})'}",
            flush=True,
        )

    all_pass = all(data["SU3"]["sweep_convergence_checks"][f"n{k}"]["gate_pass"] for k in range(5))
    data["SU3"]["thermalization_gate"] = "PASS" if all_pass else "FAIL"
    data["su3_thermalization_upgrade"] = "n=0,2,4 at 200/600; n=1 at 200/780; n=3 at 200/751 (ceil 30*tau_int fallback)"

    g2 = delta_method_growth("SU2", data["SU2"]["rungs"])
    g3 = delta_method_growth("SU3", data["SU3"]["rungs"])
    diff = g3["mean_ratio"] - g2["mean_ratio"]
    diff_s = math.sqrt(g3["mean_ratio_std"]**2 + g2["mean_ratio_std"]**2)
    z = diff / max(1e-12, diff_s)
    print(f"\n[GROWTH SEP] SU3 - SU2 mean ratio = {diff:+.4f}±{diff_s:.4f} ({z:+.2f} sigma)", flush=True)
    data["growth_ratio_propagation"] = {"SU2_mean": round(g2["mean_ratio"], 6), "SU2_std": round(g2["mean_ratio_std"], 6), "SU3_mean": round(g3["mean_ratio"], 6), "SU3_std": round(g3["mean_ratio_std"], 6), "diff": round(diff, 6), "diff_std": round(diff_s, 6), "sigma": round(z, 3)}

    with open(path, "w") as f:
        json.dump(data, f, indent=2)
    print(f"\n[OK] Updated {path} (SU3 full-table gate={'PASS' if all_pass else 'FAIL'})", flush=True)

if __name__ == "__main__":
    main()
