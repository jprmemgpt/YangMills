"""
gen_deep_n5_su3_1749.py — Second-Branch Fallback: ceil(40*tau_int_fresh) = 1749 sweeps
                          for SU(3) n=5 on 6^4 Lattice

DOCSTRING LAW (IV5 pattern, rig law):
  Diagnostic evidence only — NEVER a theorem.
  No number enters a Lean file except as a carded conjecture with a pre-registered fallback.

PRE-REGISTERED FALLBACK GATE (threshold unchanged):
  - SU(2) n=5 on 6^4 stands certified untouched from commit 1c67f90 (0.021 sigma).
  - SU(3) n=5 on 6^4: therm=200, sweeps=1749 (4 seeds) | gate: 1749 vs 3498, delta_W_L < 1.0 * seed_std.
  - Two-tier tau_int record: ruling-time tau=43.72 feeds formula (1749); fresh tau feeds audit.
  - If this bites a THIRD time, NO third sweep-doubling branch: escalate to METHODS audit.
  - Prints the seven frozen SU(2) (n, beta) pairs (n=0..6) for 6dp cold-check.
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
    return tuple(tuple(A[i][0]*B[0][j] + A[i][1]*B[1][j] + A[i][2]*B[2][j] for j in range(3)) for i in range(3))
def m3_add(A, B):
    return tuple(tuple(A[i][j] + B[i][j] for j in range(3)) for i in range(3))
def m3_dag(A):
    return tuple(tuple(A[j][i].conjugate() for j in range(3)) for i in range(3))
def m3_re_tr(A):
    return (A[0][0] + A[1][1] + A[2][2]).real
def m3_proj_su3(M):
    r0 = M[0]; n0 = math.sqrt(sum(abs(x)**2 for x in r0)); u0 = tuple(x / n0 for x in r0)
    r1 = M[1]; dot = sum(r1[k] * u0[k].conjugate() for k in range(3))
    v1 = tuple(r1[k] - dot * u0[k] for k in range(3)); n1 = math.sqrt(sum(abs(x)**2 for x in v1))
    u1 = tuple(x / n1 for x in v1)
    u2 = ((u0[1]*u1[2] - u0[2]*u1[1]).conjugate(),
          (u0[2]*u1[0] - u0[0]*u1[2]).conjugate(),
          (u0[0]*u1[1] - u0[1]*u1[0]).conjugate())
    return (u0, u1, u2)
def rand_su3_small(rng, eps=0.22):
    H = [[complex(0.0, rng.uniform(-eps, eps)) for _ in range(3)] for _ in range(3)]
    M = tuple(tuple((1.0 if i == j else 0.0) + 0.5*(H[i][j] - H[j][i].conjugate()) for j in range(3)) for i in range(3))
    return m3_proj_su3(M)

def estimate_tau_int(samples, max_lag=120):
    n = len(samples); m = sum(samples) / n
    var = sum((s - m) ** 2 for s in samples)
    if var < 1e-18: return 0.5
    tau = 0.5
    for k in range(1, min(max_lag, n // 4)):
        rk = sum((samples[i] - m) * (samples[i - k] - m) for i in range(k, n)) / var
        if rk <= 0.0: break
        tau += rk
    return tau

def summarize(samples):
    m = sum(samples) / len(samples)
    v = sum((s - m) ** 2 for s in samples) / max(1, len(samples) - 1)
    std_p = math.sqrt(v)
    num = sum((samples[i] - m) * (samples[i - 1] - m) for i in range(1, len(samples)))
    den = sum((s - m) ** 2 for s in samples)
    rho = min(0.999, max(0.05, abs(num / den) if den > 1e-18 else 0.0))
    hg = max(1e-6, -0.5 * math.log(max(1e-6, m)))
    return m, hg, std_p, rho, estimate_tau_int(samples)

def run_su3(args):
    beta, seed, L, therm, sweeps = args
    rng = random.Random(seed)
    U = [[[[[I3 for _ in range(4)] for _ in range(L)] for _ in range(L)] for _ in range(L)] for _ in range(L)]
    def sh(c, mu, s=1):
        lst = list(c); lst[mu] = (lst[mu] + s) % L; return tuple(lst)
    def stp(c, mu):
        st = Z3; cpm = sh(c, mu, 1)
        for nu in range(4):
            if nu == mu: continue
            cpn = sh(c, nu, 1); cmn = sh(c, nu, -1); cpmn = sh(cpm, nu, -1)
            st = m3_add(st, m3_mul(m3_mul(U[cpm[0]][cpm[1]][cpm[2]][cpm[3]][nu], m3_dag(U[cpn[0]][cpn[1]][cpn[2]][cpn[3]][mu])), m3_dag(U[c[0]][c[1]][c[2]][c[3]][nu])))
            st = m3_add(st, m3_mul(m3_mul(m3_dag(U[cpmn[0]][cpmn[1]][cpmn[2]][cpmn[3]][nu]), m3_dag(U[cmn[0]][cmn[1]][cmn[2]][cmn[3]][mu])), U[cmn[0]][cmn[1]][cmn[2]][cmn[3]][nu]))
        return st
    def sweep():
        for t in range(L):
            for x in range(L):
                for y in range(L):
                    for z in range(L):
                        c = (t, x, y, z)
                        for mu in range(4):
                            st = stp(c, mu); old = U[t][x][y][z][mu]
                            prop = m3_mul(rand_su3_small(rng, 0.22), old)
                            dS = -(beta / 3.0) * (m3_re_tr(m3_mul(prop, st)) - m3_re_tr(m3_mul(old, st)))
                            if dS <= 0.0 or rng.random() < math.exp(-dS): U[t][x][y][z][mu] = prop
    def avg_p():
        tot, cnt = 0.0, 0
        for t in range(L):
            for x in range(L):
                for y in range(L):
                    for z in range(L):
                        c = (t, x, y, z)
                        for mu in range(4):
                            cpm = sh(c, mu, 1); u1 = U[t][x][y][z][mu]
                            for nu in range(mu + 1, 4):
                                cpn = sh(c, nu, 1)
                                p = m3_mul(m3_mul(u1, U[cpm[0]][cpm[1]][cpm[2]][cpm[3]][nu]),
                                           m3_mul(m3_dag(U[cpn[0]][cpn[1]][cpn[2]][cpn[3]][mu]), m3_dag(U[t][x][y][z][nu])))
                                tot += m3_re_tr(p) / 3.0; cnt += 1
        return tot / cnt
    for _ in range(therm): sweep()
    samples = []
    for _ in range(sweeps): sweep(); samples.append(avg_p())
    return summarize(samples)

def mean_std(xs):
    m = sum(xs) / len(xs)
    v = sum((x - m) ** 2 for x in xs) / max(1, len(xs) - 1)
    return m, math.sqrt(v)

def main():
    L, n, n_seeds, therm, sweeps, workers = 6, 5, 4, 200, 1749, 4
    beta_n = 6.0 + one_loop_b(3) * n
    print(f"[INFO] Running SU(3) 6^4 n=5 ceil(40*tau_int_fresh) fallback: therm={therm}, sweeps={sweeps} (gate {sweeps} vs {sweeps*2}) on {workers}w (~51 min)...", flush=True)

    jobs = [(beta_n, 20270000 + 3000 + 200 + s, L, therm, sweeps) for s in range(n_seeds)]
    conv_jobs = [(beta_n, 555503 + 200, L, therm, sweeps), (beta_n, 555503 + 200, L, therm, sweeps * 2)]

    with ProcessPoolExecutor(max_workers=workers) as ex:
        res = list(ex.map(run_su3, jobs))
        c1, c2 = list(ex.map(run_su3, conv_jobs))

    ws, hgs, pns, rhos, taus = zip(*res)
    wm, ws_std = mean_std(ws); hgm, hgs_std = mean_std(hgs); pnm, pns_std = mean_std(pns)
    rhm, rhs_std = mean_std(rhos); taum, _ = mean_std(taus)
    ml = hgm - pnm; mp = ml * (2 ** n)
    delta = abs(c2[0] - c1[0]); sigma = delta / max(1e-12, ws_std)
    passed = sigma < 1.0

    with open("scripts/live_deep_data.json") as f:
        out = json.load(f)

    out["SU3"] = {
        "beta_n": f"{beta_n:.10f}", "therm": therm, "sweeps": sweeps,
        "W_L": f"{wm:.10f}", "W_L_std": f"{ws_std:.10f}",
        "half_gap": f"{hgm:.10f}", "half_gap_std": f"{hgs_std:.10f}",
        "pert_norm": f"{pnm:.10f}", "pert_norm_std": f"{pns_std:.10f}",
        "m_lat": f"{ml:.10f}", "m_phys": f"{mp:.10f}",
        "jacobian_rho": f"{rhm:.10f}", "jacobian_rho_std": f"{rhs_std:.10f}",
        "tau_int_ruling": "43.72", "tau_int_fresh": f"{taum:.2f}",
        "sweeps_over_tau_fresh": f"{sweeps / max(1e-6, taum):.2f}",
        "cushion_ratio": f"{hgm / max(1e-12, pnm):.2f}",
        "gate_delta": f"{delta:.8f}", "gate_sigma": f"{sigma:.3f}", "gate_pass": passed,
        "third_bite_action": "PASS" if passed else "ESCALATE_TO_METHODS_AUDIT",
    }
    b2 = one_loop_b(2)
    su2_traj = {f"n{k}": f"{2.3 + b2 * k:.10f}" for k in range(7)}
    out["SU2_frozen_trajectory"] = su2_traj

    with open("scripts/live_deep_data.json", "w") as f:
        json.dump(out, f, indent=2)

    print(
        f"[SU3 6^4 n=5 200/{sweeps} beta={beta_n:.6f}] W_L={wm:.6f}±{ws_std:.6f} | m_lat={ml:.6f} | m_phys={mp:.6f} | "
        f"rho={rhm:.4f}±{rhs_std:.4f} | tau_fresh={taum:.2f} (sw/tau={sweeps/max(1e-6,taum):.1f}x) | "
        f"gate={delta:.6f} ({sigma:.3f}s) -> {'PASS' if passed else 'FAIL (THIRD BITE -> METHODS AUDIT)'}",
        flush=True,
    )
    print("\n=== Frozen SU(2) Trajectory (beta0=2.3, oneLoopB(2)) ===", flush=True)
    for k in range(7):
        print(f"  n={k}: beta={su2_traj[f'n{k}']}", flush=True)
    print(f"\n[OK] Updated scripts/live_deep_data.json (SU3 n=5 gate={'PASS' if passed else 'FAIL'})", flush=True)

if __name__ == "__main__":
    main()
