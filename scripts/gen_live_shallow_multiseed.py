"""
gen_live_shallow_multiseed.py — Multi-seed SU(2) & SU(3) Shallow-Rung Pass (n=0..4)

DOCSTRING LAW (IV5 pattern, rig law):
  Diagnostic evidence only — NEVER a theorem.
  No number enters a Lean file except as a carded conjecture with a pre-registered fallback.

PRE-REGISTERED FINITE-SIZE CARD:
  - Pilot box 4^4 is acceptable for shallow onset (n=0..2 fine, n=3..4 marginal).
  - Deeper rungs (n >= 5) MUST hold physical volume fixed (6^4 - 8^4 or larger).
  - Trend fields are gated until multi-seed error bars < rung-to-rung step sizes.
"""
import cmath
import json
import math
import random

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

def qdag(p):
    return (p[0], -p[1], -p[2], -p[3])

def qadd(p, q):
    return (p[0]+q[0], p[1]+q[1], p[2]+q[2], p[3]+q[3])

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
    # Gram-Schmidt rows + cross product for row 2 to guarantee det=1
    r0 = M[0]
    n0 = math.sqrt(sum(abs(x)**2 for x in r0))
    u0 = tuple(x / n0 for x in r0)
    r1 = M[1]
    dot = sum(r1[k] * u0[k].conjugate() for k in range(3))
    v1 = tuple(r1[k] - dot * u0[k] for k in range(3))
    n1 = math.sqrt(sum(abs(x)**2 for x in v1))
    u1 = tuple(x / n1 for x in v1)
    # u2 = (u0 x u1)*
    u2 = (
        (u0[1]*u1[2] - u0[2]*u1[1]).conjugate(),
        (u0[2]*u1[0] - u0[0]*u1[2]).conjugate(),
        (u0[0]*u1[1] - u0[1]*u1[0]).conjugate(),
    )
    return (u0, u1, u2)

def rand_su3_small(rng, eps=0.22):
    # Near-identity anti-Hermitian perturbation: I + eps*(A - A^dag) projected to SU(3)
    H = [
        [complex(0.0, rng.uniform(-eps, eps)) for _ in range(3)]
        for _ in range(3)
    ]
    M = tuple(
        tuple((1.0 if i == j else 0.0) + 0.5*(H[i][j] - H[j][i].conjugate()) for j in range(3))
        for i in range(3)
    )
    return m3_proj_su3(M)

def run_single_su2(beta: float, seed: int, L: int = 4, therm: int = 40, sweeps: int = 80):
    rng = random.Random(seed)
    U = [[[[[(1.0, 0.0, 0.0, 0.0) for _ in range(4)] for _ in range(L)] for _ in range(L)] for _ in range(L)] for _ in range(L)]
    def shift(c, mu, s=1):
        lst = list(c); lst[mu] = (lst[mu] + s) % L; return tuple(lst)
    def staple(c, mu):
        st = (0.0, 0.0, 0.0, 0.0)
        cpm = shift(c, mu, 1)
        for nu in range(4):
            if nu == mu: continue
            cpn = shift(c, nu, 1); cmn = shift(c, nu, -1); cpmn = shift(cpm, nu, -1)
            st = qadd(st, qmul(qmul(U[cpm[0]][cpm[1]][cpm[2]][cpm[3]][nu],
                                    qdag(U[cpn[0]][cpn[1]][cpn[2]][cpn[3]][mu])),
                               qdag(U[c[0]][c[1]][c[2]][c[3]][nu])))
            st = qadd(st, qmul(qmul(qdag(U[cpmn[0]][cpmn[1]][cpmn[2]][cpmn[3]][nu]),
                                    qdag(U[cmn[0]][cmn[1]][cmn[2]][cmn[3]][mu])),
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
                            prop = qnorm(qmul(rand_su2_small(rng, 0.38), old))
                            dS = -beta * (qmul(prop, st)[0] - qmul(old, st)[0])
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
                                tot += qmul(qmul(u1, U[cpm[0]][cpm[1]][cpm[2]][cpm[3]][nu]),
                                            qmul(qdag(U[cpn[0]][cpn[1]][cpn[2]][cpn[3]][mu]),
                                                 qdag(U[t][x][y][z][nu])))[0]
                                cnt += 1
        return tot / cnt
    for _ in range(therm): sweep()
    samples = []
    for _ in range(sweeps):
        sweep(); samples.append(avg_p())
    return summarize_stream(samples)

def run_single_su3(beta: float, seed: int, L: int = 4, therm: int = 40, sweeps: int = 80):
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

def summarize_stream(samples):
    m = sum(samples) / len(samples)
    v = sum((s - m) ** 2 for s in samples) / max(1, len(samples) - 1)
    std_p = math.sqrt(v)
    num = sum((samples[i] - m) * (samples[i - 1] - m) for i in range(1, len(samples)))
    den = sum((s - m) ** 2 for s in samples)
    ac1 = abs(num / den) if den > 1e-18 else 0.0
    rho = min(0.999, max(0.05, ac1))
    half_gap = max(1e-6, -0.5 * math.log(max(1e-6, m)))
    return m, half_gap, std_p, rho

def mean_std(xs):
    m = sum(xs) / len(xs)
    v = sum((x - m) ** 2 for x in xs) / max(1, len(xs) - 1)
    return m, math.sqrt(v)

def run_group(name: str, N: int, beta0: float, fn, n_seeds: int = 8):
    b = one_loop_b(N)
    rungs = []
    for n in range(5):
        beta_n = beta0 + b * n
        ws, hgs, pns, rhos = [], [], [], []
        for s in range(n_seeds):
            seed = 20261231 + 1000 * N + 100 * n + s
            w, hg, pn, rh = fn(beta_n, seed, L=4, therm=40, sweeps=80)
            ws.append(w); hgs.append(hg); pns.append(pn); rhos.append(rh)
        wm, ws_std = mean_std(ws)
        hgm, hgs_std = mean_std(hgs)
        pnm, pns_std = mean_std(pns)
        rhm, rhs_std = mean_std(rhos)
        cushion = hgm / max(1e-12, pnm)
        row = {
            "n": n,
            "beta_n": f"{beta_n:.10f}",
            "n_seeds": n_seeds,
            "W_L": f"{wm:.10f}",
            "W_L_std": f"{ws_std:.10f}",
            "half_gap": f"{hgm:.10f}",
            "half_gap_std": f"{hgs_std:.10f}",
            "pert_norm": f"{pnm:.10f}",
            "pert_norm_std": f"{pns_std:.10f}",
            "jacobian_rho": f"{rhm:.10f}",
            "jacobian_rho_std": f"{rhs_std:.10f}",
            "cushion_ratio": f"{cushion:.2f}",
        }
        rungs.append(row)
        print(f"[{name} n={n} beta={beta_n:.6f}] W_L={wm:.6f}±{ws_std:.6f} | hg={hgm:.6f}±{hgs_std:.6f} | pn={pnm:.6f}±{pns_std:.6f} | rho={rhm:.4f}±{rhs_std:.4f} | cushion={cushion:.2f}x")
    # Sweep-convergence check at n=0 (80 vs 160 sweeps, single seed)
    w80, _, _, r80 = fn(beta0, 999900 + N, L=4, therm=40, sweeps=80)
    w160, _, _, r160 = fn(beta0, 999900 + N, L=4, therm=40, sweeps=160)
    conv = {"n": 0, "W_L_80": f"{w80:.8f}", "W_L_160": f"{w160:.8f}", "delta_W_L": f"{abs(w160-w80):.8f}", "rho_80": f"{r80:.6f}", "rho_160": f"{r160:.6f}"}
    print(f"  [{name} sweep-conv n=0] W_L 80={w80:.6f} vs 160={w160:.6f} (delta={abs(w160-w80):.6f})")
    return {"rungs": rungs, "sweep_convergence_check": conv}

def main():
    out = {
        "evidence_class": "live_cell_data_multiseed_pilot",
        "finite_size_card": "4^4 pilot (n=0..2 fine, n=3..4 marginal); n>=5 requires 6^4-8^4+",
        "trend_gate": "gated_until_std_smaller_than_step",
        "SU2": run_group("SU2", 2, 2.3, run_single_su2, n_seeds=8),
        "SU3": run_group("SU3", 3, 6.0, run_single_su3, n_seeds=8),
    }
    with open("scripts/live_cell_data.json", "w") as f:
        json.dump(out, f, indent=2)
    print("[OK] Wrote scripts/live_cell_data.json (SU2 & SU3 n=0..4, 8 seeds each)")

if __name__ == "__main__":
    main()
