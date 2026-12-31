"""
gen_su3_therm_upgrade.py — Parallelized SU(3) Thermalization Upgrade Pass (n=0..4, 8 seeds)

DOCSTRING LAW (IV5 pattern, rig law):
  Diagnostic evidence only — NEVER a theorem.
  No number enters a Lean file except as a carded conjecture with a pre-registered fallback.

PRE-REGISTERED PASS GATE:
  - SU(3) n=0..4 with therm >= 200, sweeps >= 400 (and reports tau_int check).
  - Multi-rung sweep-convergence check at BOTH n=0 and n=4 (400 vs 800 sweeps).
  - Gate PASSES iff delta_W_L < 1.0 * seed_std at EVERY checked rung.
  - Fix the thermalization, never the rho (rho ~0.96 is the group's fingerprint).
"""
from concurrent.futures import ProcessPoolExecutor
import json
import math
import os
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

def estimate_tau_int(samples, max_lag=40):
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

def main():
    b = one_loop_b(3)
    beta0 = 6.0
    n_seeds = 8
    workers = 4
    print(f"[INFO] Running SU(3) therm+200/400 across {workers} workers...", flush=True)

    rungs = []
    seed_stds = {}

    with ProcessPoolExecutor(max_workers=workers) as ex:
        all_jobs = []
        for n in range(5):
            beta_n = beta0 + b * n
            for s in range(n_seeds):
                all_jobs.append((beta_n, 20261231 + 3000 + 100 * n + s, 4, 200, 400))
        all_results = list(ex.map(run_single_su3, all_jobs))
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
            seed_stds[n] = ws_std
            row = {
                "n": n,
                "beta_n": f"{beta_n:.10f}",
                "n_seeds": n_seeds,
                "therm": 200,
                "sweeps": 400,
                "W_L": f"{wm:.10f}",
                "W_L_std": f"{ws_std:.10f}",
                "half_gap": f"{hgm:.10f}",
                "half_gap_std": f"{hgs_std:.10f}",
                "pert_norm": f"{pnm:.10f}",
                "pert_norm_std": f"{pns_std:.10f}",
                "jacobian_rho": f"{rhm:.10f}",
                "jacobian_rho_std": f"{rhs_std:.10f}",
                "tau_int_mean": f"{taum:.2f}",
                "sweeps_over_tau_int": f"{400.0 / max(1e-6, taum):.2f}",
                "cushion_ratio": f"{cushion:.2f}",
            }
            rungs.append(row)
            print(f"[SU3 therm+200/400 n={n} beta={beta_n:.6f}] W_L={wm:.6f}±{ws_std:.6f} | hg={hgm:.6f}±{hgs_std:.6f} | pn={pnm:.6f}±{pns_std:.6f} | rho={rhm:.4f}±{rhs_std:.4f} | tau_int={taum:.2f} | cushion={cushion:.2f}x", flush=True)

        # Multi-rung sweep-convergence checks in parallel (n=0 and n=4, 400 vs 800 sweeps)
        conv_jobs = [
            (beta0 + b * 0, 888800, 4, 200, 400),
            (beta0 + b * 0, 888800, 4, 200, 800),
            (beta0 + b * 4, 888804, 4, 200, 400),
            (beta0 + b * 4, 888804, 4, 200, 800),
        ]
        c_res = list(ex.map(run_single_su3, conv_jobs))

    conv_checks = {}
    all_pass = True
    for idx, n_chk in enumerate((0, 4)):
        w400, _, _, r400, _ = c_res[idx * 2]
        w800, _, _, r800, _ = c_res[idx * 2 + 1]
        delta = abs(w800 - w400)
        sigma = delta / max(1e-12, seed_stds[n_chk])
        passed = sigma < 1.0
        if not passed:
            all_pass = False
        conv_checks[f"n{n_chk}"] = {
            "n": n_chk,
            "W_L_400": f"{w400:.8f}",
            "W_L_800": f"{w800:.8f}",
            "delta_W_L": f"{delta:.8f}",
            "delta_in_seed_sigma": f"{sigma:.3f}",
            "gate_pass": passed,
            "rho_400": f"{r400:.6f}",
            "rho_800": f"{r800:.6f}",
        }
        print(f"  [SU3 sweep-conv n={n_chk}] 400={w400:.6f} vs 800={w800:.6f} (delta={delta:.6f}, {sigma:.3f} sigma) -> {'PASS' if passed else 'FAIL'}", flush=True)

    path = "scripts/live_cell_data.json"
    with open(path) as f:
        data = json.load(f)
    data["SU3"] = {
        "rungs": rungs,
        "sweep_convergence_checks": conv_checks,
        "thermalization_gate": "PASS" if all_pass else "FAIL",
    }
    data["su3_thermalization_upgrade"] = "therm=200, sweeps=400, 8 seeds, multi-rung conv n=0 & n=4"
    with open(path, "w") as f:
        json.dump(data, f, indent=2)
    print(f"[OK] Updated scripts/live_cell_data.json (SU3 gate={'PASS' if all_pass else 'FAIL'})", flush=True)

if __name__ == "__main__":
    main()
