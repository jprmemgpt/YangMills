"""
gen_deep_n5_su3_optionA.py — Option A Re-Run for SU(3) 6^4 n=5 (4 Seeds, 4 Workers)

DOCSTRING LAW (IV5 pattern, rig law):
  Diagnostic evidence only — NEVER a theorem.
  No number enters a Lean file except as a carded conjecture with a pre-registered fallback.

OPTION A PRE-REGISTERED SIZING (from METHODS audit 91f9a48):
  - tau_measured = 111.53 (max_lag=480/600 plateau)
  - therm = 200 | discard = ceil(20 * 111.53) = 2231 (total burn-in = 2431)
  - Two equal measurement windows: W1 = 1116 sweeps, W2 = 1116 sweeps (total = 4663 sweeps/seed)
  - Fresh tau_int reported at max_lag = 600
  - Uncertainty via blocked SEM at block = 335 (~2 * tau_exp)
  - Gate: |mean(W2) - mean(W1)| < 1.0 * seed_std (threshold unmoved)
"""
from concurrent.futures import ProcessPoolExecutor
import json
import math
import random
import time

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

def acf_tau(samples, max_lag=600):
    n = len(samples); m = sum(samples) / n
    var = sum((s - m) ** 2 for s in samples)
    if var < 1e-18: return 0.5
    tau = 0.5
    for k in range(1, min(max_lag, n // 2) + 1):
        rk = sum((samples[i] - m) * (samples[i - k] - m) for i in range(k, n)) / var
        if rk <= 0.0: break
        tau += rk
    return tau

def blocked_sem(samples, block=335):
    nb = len(samples) // block
    if nb < 2: return 0.0
    bmeans = [sum(samples[i*block:(i+1)*block]) / block for i in range(nb)]
    bm = sum(bmeans) / nb
    bvar = sum((x - bm) ** 2 for x in bmeans) / (nb - 1)
    return math.sqrt(bvar / nb)

def run_option_a(args):
    beta, seed, L, therm, discard, win = args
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

    for _ in range(therm + discard):
        sweep()
    meas = []
    for _ in range(2 * win):
        sweep()
        meas.append(avg_p())
    w1, w2 = meas[:win], meas[win:]
    m1, m2 = sum(w1) / len(w1), sum(w2) / len(w2)
    m = sum(meas) / len(meas)
    v = sum((s - m) ** 2 for s in meas) / max(1, len(meas) - 1)
    std_p = math.sqrt(v)
    num = sum((meas[i] - m) * (meas[i - 1] - m) for i in range(1, len(meas)))
    den = sum((s - m) ** 2 for s in meas)
    rho = min(0.999, max(0.05, abs(num / den) if den > 1e-18 else 0.0))
    hg = max(1e-6, -0.5 * math.log(max(1e-6, m)))
    tau600 = acf_tau(meas, max_lag=600)
    bsem = blocked_sem(meas, block=335)
    return m, m1, m2, hg, std_p, rho, tau600, bsem

def mean_std(xs):
    m = sum(xs) / len(xs)
    v = sum((x - m) ** 2 for x in xs) / max(1, len(xs) - 1)
    return m, math.sqrt(v)

def main():
    L, n, n_seeds = 6, 5, 4
    therm, discard, win = 200, 2231, 1116
    workers = 4
    beta_n = 6.0 + one_loop_b(3) * n
    print(f"[INFO] Option A SU(3) 6^4 n=5: therm={therm}, discard={discard}, W1=W2={win} (total={therm+discard+2*win}/seed), 4 seeds on {workers}w (~45 min)...", flush=True)
    t0 = time.time()
    jobs = [(beta_n, 20270500 + s, L, therm, discard, win) for s in range(n_seeds)]
    with ProcessPoolExecutor(max_workers=workers) as ex:
        res = list(ex.map(run_option_a, jobs))
    elapsed = (time.time() - t0) / 60.0

    ms, m1s, m2s, hgs, pns, rhos, taus, bsems = zip(*res)
    wm, ws_std = mean_std(ms)
    w1_mean = sum(m1s) / len(m1s)
    w2_mean = sum(m2s) / len(m2s)
    hgm, hgs_std = mean_std(hgs)
    pnm, pns_std = mean_std(pns)
    rhm, rhs_std = mean_std(rhos)
    tau_m, _ = mean_std(taus)
    bsem_m = sum(bsems) / len(bsems)

    ml = hgm - pnm
    mp = ml * (2 ** n)
    delta = abs(w2_mean - w1_mean)
    sigma = delta / max(1e-12, ws_std)
    passed = sigma < 1.0

    with open("scripts/live_deep_data.json") as f:
        out = json.load(f)

    out["SU3_optionA"] = {
        "beta_n": f"{beta_n:.10f}",
        "therm": therm, "discard": discard, "win": win, "total_sweeps_per_seed": therm + discard + 2 * win,
        "elapsed_min": round(elapsed, 2),
        "W_L": f"{wm:.10f}", "W_L_std": f"{ws_std:.10f}",
        "W1_mean": f"{w1_mean:.10f}", "W2_mean": f"{w2_mean:.10f}",
        "half_gap": f"{hgm:.10f}", "half_gap_std": f"{hgs_std:.10f}",
        "pert_norm": f"{pnm:.10f}", "pert_norm_std": f"{pns_std:.10f}",
        "m_lat": f"{ml:.10f}", "m_phys": f"{mp:.10f}",
        "jacobian_rho": f"{rhm:.10f}", "jacobian_rho_std": f"{rhs_std:.10f}",
        "tau_int_max600": f"{tau_m:.2f}",
        "blocked_sem_335": f"{bsem_m:.8f}",
        "cushion_ratio": f"{hgm / max(1e-12, pnm):.2f}",
        "gate_delta": f"{delta:.8f}", "gate_sigma": f"{sigma:.3f}", "gate_pass": passed,
    }
    with open("scripts/live_deep_data.json", "w") as f:
        json.dump(out, f, indent=2)

    print(
        f"[SU3 OptionA 6^4 n=5 ({elapsed:.1f} min)] W_L={wm:.6f}±{ws_std:.6f} (bSEM@335={bsem_m:.6f}) | "
        f"m_lat={ml:.6f} | m_phys={mp:.6f} | rho={rhm:.4f}±{rhs_std:.4f} | tau@600={tau_m:.2f} | "
        f"W1={w1_mean:.6f} W2={w2_mean:.6f} gate={delta:.6f} ({sigma:.3f}s) -> {'PASS' if passed else 'FAIL'}",
        flush=True,
    )
    print(f"[OK] Updated scripts/live_deep_data.json (SU3 Option A gate={'PASS' if passed else 'FAIL'})", flush=True)

if __name__ == "__main__":
    main()
