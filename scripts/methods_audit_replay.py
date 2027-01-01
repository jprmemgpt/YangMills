"""
methods_audit_replay.py — Deterministic Replay & METHODS Audit for SU(3) 6^4 n=5 + 4^4 Spot-Check

DOCSTRING LAW (IV5 pattern, rig law):
  Diagnostic evidence only — NEVER a theorem.
  No new production sweeps on n=5: replays exact banked deterministic seed 555703 (3498 sweeps)
  plus 4^4 shallow spot-check seeds (n=0, n=4) to dump raw per-sweep W_L streams to disk.

PRE-REGISTERED AUDIT SCOPE:
  (a) Re-estimate tau_int with max_lag raised to 120, 240, 360, 480, 600 (>= 6*tau_fresh).
  (b) Classify long-lag ACF tail: exponential (log R vs lag) vs algebraic (log R vs log lag).
  (c) Block-averaged std scaling vs block size to diagnose std floor / slow mode.
  (d) Select gate design prospectively from Option A / B / C.
  (e) Shallow 4^4 spot-check (n=0, n=4) with raised max_lag.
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

def replay_su3(args):
    label, beta, seed, L, therm, sweeps = args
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
    for _ in range(sweeps):
        sweep(); samples.append(avg_p())
    return label, seed, L, beta, samples

def acf(samples, max_lag):
    n = len(samples); m = sum(samples) / n
    var = sum((s - m) ** 2 for s in samples)
    if var < 1e-18: return [1.0] + [0.0] * max_lag
    out = [1.0]
    for k in range(1, min(max_lag, n // 2) + 1):
        out.append(sum((samples[i] - m) * (samples[i - k] - m) for i in range(k, n)) / var)
    return out

def tau_from_acf(r, max_lag):
    tau = 0.5
    for k in range(1, min(max_lag, len(r) - 1) + 1):
        if r[k] <= 0.0:
            break
        tau += r[k]
    return tau

def linreg_r2(xs, ys):
    n = len(xs)
    if n < 3: return 0.0, 0.0, 0.0
    mx, my = sum(xs)/n, sum(ys)/n
    sxx = sum((x-mx)**2 for x in xs)
    syy = sum((y-my)**2 for y in ys)
    sxy = sum((x-mx)*(y-my) for x, y in zip(xs, ys))
    if sxx < 1e-18 or syy < 1e-18: return 0.0, 0.0, 0.0
    slope = sxy / sxx
    intercept = my - slope * mx
    r2 = (sxy * sxy) / (sxx * syy)
    return slope, intercept, r2

def audit_stream(label, samples, lags, blocks):
    n = len(samples)
    m = sum(samples) / n
    r = acf(samples, max(lags))
    taus = {str(L): round(tau_from_acf(r, L), 2) for L in lags}
    # Long-lag positive ACF fit: exp vs algebraic
    pts = [(k, r[k]) for k in range(20, min(max(lags), len(r) - 1) + 1) if r[k] > 0.01]
    exp_s, _, exp_r2 = linreg_r2([k for k, _ in pts], [math.log(v) for _, v in pts])
    alg_s, _, alg_r2 = linreg_r2([math.log(k) for k, _ in pts], [math.log(v) for _, v in pts])
    # Block-averaged std of mean
    blk_stats = {}
    for b in blocks:
        nb = n // b
        if nb < 3: continue
        bmeans = [sum(samples[i*b:(i+1)*b]) / b for i in range(nb)]
        bm = sum(bmeans) / nb
        bvar = sum((x - bm) ** 2 for x in bmeans) / (nb - 1)
        blk_stats[str(b)] = round(math.sqrt(bvar / nb), 6)
    print(f"\n=== AUDIT: {label} (n={n}, mean={m:.6f}) ===", flush=True)
    print(f"  (a) tau_int by max_lag: {taus}", flush=True)
    print(f"  (b) Tail fit ({len(pts)} pts, lag>=20, r>0.01): exp R2={exp_r2:.4f} (tau_exp={-1.0/exp_s if exp_s < 0 else float('inf'):.1f}) | alg R2={alg_r2:.4f} (p={-alg_s:.3f})", flush=True)
    print(f"  (c) Blocked SEM vs block size: {blk_stats}", flush=True)
    return {"mean": m, "taus": taus, "exp_r2": round(exp_r2, 4), "exp_slope": round(exp_s, 6), "alg_r2": round(alg_r2, 4), "alg_p": round(-alg_s, 4), "blocked_sem": blk_stats}

def main():
    b3 = one_loop_b(3)
    jobs = [
        ("SU3_6pow4_n5_seed555703", 6.0 + b3 * 5, 555703, 6, 200, 3498),
        ("SU3_4pow4_n0_seed777700", 6.0 + b3 * 0, 777700, 4, 200, 600),
        ("SU3_4pow4_n4_seed777704", 6.0 + b3 * 4, 777704, 4, 200, 600),
    ]
    print("[INFO] Running deterministic METHODS audit replay on 3 workers (no new production sweeps)...", flush=True)
    with ProcessPoolExecutor(max_workers=3) as ex:
        results = list(ex.map(replay_su3, jobs))

    report = {}
    for label, seed, L, beta, samples in results:
        if L == 6:
            with open("scripts/banked_su3_n5_3498.json", "w") as f:
                json.dump({"label": label, "seed": seed, "L": L, "beta": beta, "therm": 200, "sweeps": len(samples), "W_L": samples}, f)
            report[label] = audit_stream(label, samples, [120, 240, 360, 480, 600], [20, 40, 60, 100, 150, 250])
        else:
            report[label] = audit_stream(label, samples, [60, 120, 180, 240], [20, 40, 60, 100])

    with open("scripts/methods_audit_report.json", "w") as f:
        json.dump(report, f, indent=2)
    print("\n[OK] Saved scripts/banked_su3_n5_3498.json & scripts/methods_audit_report.json", flush=True)

if __name__ == "__main__":
    main()
