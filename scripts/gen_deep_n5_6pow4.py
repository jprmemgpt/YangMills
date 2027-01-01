"""
gen_deep_n5_6pow4.py — Deeper Lane Opening: n=5 on 6^4 Lattice (SU2 & SU3)

DOCSTRING LAW (IV5 pattern, rig law):
  Diagnostic evidence only — NEVER a theorem.
  No number enters a Lean file except as a carded conjecture with a pre-registered fallback.

PRE-REGISTERED DEEPER-LANE CARD:
  - Certified 4^4 shallow baselines (scripts/live_cell_data.json) remain untouched.
  - Deeper rungs (n >= 5) step off 4^4 onto 6^4 (and later 8^4+) to hold physical volume fixed.
  - Prints honest wall-clock timing probe BEFORE launching the parallel pool.
  - Same pass gate: production vs 2x production window, delta_W_L < 1.0 * seed_std.
  - Two-tier tau_int record: ruling-time tau feeds formula, fresh tau feeds audit.
"""
from concurrent.futures import ProcessPoolExecutor
import json
import math
import random
import time

def one_loop_b(N: int) -> float:
    return (11.0 * N / (24.0 * math.pi ** 2)) * math.log(2.0)

# --- SU(2) quaternion ops ---
def qmul(p, q):
    return (
        p[0]*q[0] - p[1]*q[1] - p[2]*q[2] - p[3]*q[3],
        p[0]*q[1] + p[1]*q[0] + p[2]*q[3] - p[3]*q[2],
        p[0]*q[2] - p[1]*q[3] + p[2]*q[0] + p[3]*q[1],
        p[0]*q[3] + p[1]*q[2] - p[2]*q[1] + p[3]*q[0],
    )
def qdag(p): return (p[0], -p[1], -p[2], -p[3])
def qadd(p, q): return (p[0]+q[0], p[1]+q[1], p[2]+q[2], p[3]+q[3])
def qnorm(p):
    n = math.sqrt(p[0]*p[0] + p[1]*p[1] + p[2]*p[2] + p[3]*p[3])
    return (p[0]/n, p[1]/n, p[2]/n, p[3]/n)
def rand_su2_small(rng, eps=0.35):
    x1, x2, x3 = rng.uniform(-eps, eps), rng.uniform(-eps, eps), rng.uniform(-eps, eps)
    r2 = x1*x1 + x2*x2 + x3*x3
    return qnorm((1.0, x1, x2, x3)) if r2 >= 1.0 else (math.sqrt(1.0 - r2), x1, x2, x3)

# --- SU(3) 3x3 matrix ops ---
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

def estimate_tau_int(samples, max_lag=50):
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

def run_su2(args):
    beta, seed, L, therm, sweeps = args
    rng = random.Random(seed)
    I2 = (1.0, 0.0, 0.0, 0.0); Z2 = (0.0, 0.0, 0.0, 0.0)
    U = [[[[[I2 for _ in range(4)] for _ in range(L)] for _ in range(L)] for _ in range(L)] for _ in range(L)]
    def sh(c, mu, s=1):
        lst = list(c); lst[mu] = (lst[mu] + s) % L; return tuple(lst)
    def stp(c, mu):
        st = Z2; cpm = sh(c, mu, 1)
        for nu in range(4):
            if nu == mu: continue
            cpn = sh(c, nu, 1); cmn = sh(c, nu, -1); cpmn = sh(cpm, nu, -1)
            st = qadd(st, qmul(qmul(U[cpm[0]][cpm[1]][cpm[2]][cpm[3]][nu], qdag(U[cpn[0]][cpn[1]][cpn[2]][cpn[3]][mu])), qdag(U[c[0]][c[1]][c[2]][c[3]][nu])))
            st = qadd(st, qmul(qmul(qdag(U[cpmn[0]][cpmn[1]][cpmn[2]][cpmn[3]][nu]), qdag(U[cmn[0]][cmn[1]][cmn[2]][cmn[3]][mu])), U[cmn[0]][cmn[1]][cmn[2]][cmn[3]][nu]))
        return st
    def sweep():
        for t in range(L):
            for x in range(L):
                for y in range(L):
                    for z in range(L):
                        c = (t, x, y, z)
                        for mu in range(4):
                            st = stp(c, mu); old = U[t][x][y][z][mu]
                            prop = qmul(rand_su2_small(rng, 0.35), old)
                            dS = -beta * (qmul(prop, st)[0] - qmul(old, st)[0])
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
                                p = qmul(qmul(u1, U[cpm[0]][cpm[1]][cpm[2]][cpm[3]][nu]),
                                         qmul(qdag(U[cpn[0]][cpn[1]][cpn[2]][cpn[3]][mu]), qdag(U[t][x][y][z][nu])))
                                tot += p[0]; cnt += 1
        return tot / cnt
    for _ in range(therm): sweep()
    samples = []
    for _ in range(sweeps): sweep(); samples.append(avg_p())
    return summarize(samples)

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
    L = 6
    n = 5
    n_seeds = 4
    therm, sweeps = 200, 400
    workers = 4

    # 1. Honest timing probe on 6^4 before full pool
    t0 = time.time()
    run_su2((2.3 + one_loop_b(2) * n, 1, L, 1, 2))
    t_su2 = (time.time() - t0) / 3.0
    t0 = time.time()
    run_su3((6.0 + one_loop_b(3) * n, 1, L, 1, 2))
    t_su3 = (time.time() - t0) / 3.0
    est_min = (n_seeds * (therm + sweeps) + (therm + sweeps) + (therm + 2 * sweeps)) * (t_su2 + t_su3) / workers / 60.0
    print(f"[COST PROBE L=6] SU2={t_su2:.3f}s/sweep | SU3={t_su3:.3f}s/sweep | est wall-time ({workers}w, {n_seeds} seeds + gate) ≈ {est_min:.1f} min", flush=True)

    out = {"lattice": f"{L}^4", "n": n, "n_seeds": n_seeds, "therm": therm, "sweeps": sweeps, "cost_probe": {"su2_s_per_sweep": round(t_su2, 4), "su3_s_per_sweep": round(t_su3, 4), "est_minutes_4w": round(est_min, 2)}}

    with ProcessPoolExecutor(max_workers=workers) as ex:
        for grp, beta0, N, fn in (("SU2", 2.3, 2, run_su2), ("SU3", 6.0, 3, run_su3)):
            beta_n = beta0 + one_loop_b(N) * n
            jobs = [(beta_n, 20270000 + N * 1000 + s, L, therm, sweeps) for s in range(n_seeds)]
            res = list(ex.map(fn, jobs))
            c1, c2 = list(ex.map(fn, [(beta_n, 555500 + N, L, therm, sweeps), (beta_n, 555500 + N, L, therm, sweeps * 2)]))
            ws, hgs, pns, rhos, taus = zip(*res)
            wm, ws_std = mean_std(ws); hgm, hgs_std = mean_std(hgs); pnm, pns_std = mean_std(pns)
            rhm, rhs_std = mean_std(rhos); taum, _ = mean_std(taus)
            ml = hgm - pnm; mp = ml * (2 ** n)
            delta = abs(c2[0] - c1[0]); sigma = delta / max(1e-12, ws_std)
            passed = sigma < 1.0
            out[grp] = {
                "beta_n": f"{beta_n:.10f}", "W_L": f"{wm:.10f}", "W_L_std": f"{ws_std:.10f}",
                "half_gap": f"{hgm:.10f}", "half_gap_std": f"{hgs_std:.10f}",
                "pert_norm": f"{pnm:.10f}", "pert_norm_std": f"{pns_std:.10f}",
                "m_lat": f"{ml:.10f}", "m_phys": f"{mp:.10f}",
                "jacobian_rho": f"{rhm:.10f}", "jacobian_rho_std": f"{rhs_std:.10f}",
                "tau_int_ruling": f"{taum:.2f}", "cushion_ratio": f"{hgm / max(1e-12, pnm):.2f}",
                "gate_delta": f"{delta:.8f}", "gate_sigma": f"{sigma:.3f}", "gate_pass": passed,
                "rec_30_tau_int": int(math.ceil(30.0 * taum)),
            }
            print(f"[{grp} 6^4 n={n} beta={beta_n:.6f}] W_L={wm:.6f}±{ws_std:.6f} | m_phys={mp:.6f} | rho={rhm:.4f}±{rhs_std:.4f} | tau={taum:.2f} | gate={delta:.6f} ({sigma:.3f}s) -> {'PASS' if passed else 'FAIL'}", flush=True)

    with open("scripts/live_deep_data.json", "w") as f:
        json.dump(out, f, indent=2)
    print("[OK] Wrote scripts/live_deep_data.json", flush=True)

if __name__ == "__main__":
    main()
