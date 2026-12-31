"""
gen_live_su2_shallow.py — Lane (b): Shallow-rung SU(2) 4D Lattice Run (n=0..4)

Computes real Metropolis Wilson-plaquette Monte Carlo estimates on a small 4^4
periodic lattice at the exact frozen one-loop trajectory rungs:
  beta_n = 2.3 + (11*2 / (24*pi^2)) * log(2) * n,  n = 0..4

Outputs `scripts/live_cell_data.json` in the exact schema expected by
`scripts/interval_rig_arb.py` v3. Diagnostic evidence only — never a theorem.
"""
import json
import math
import random

# Deterministic seed for reproducibility
rng = random.Random(20261231)

def one_loop_b_su2():
    return (11.0 * 2.0 / (24.0 * math.pi ** 2)) * math.log(2.0)

# Represent SU(2) elements as unit quaternions (a0, a1, a2, a3)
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

def qnorm_unit(p):
    n = math.sqrt(p[0]*p[0] + p[1]*p[1] + p[2]*p[2] + p[3]*p[3])
    return (p[0]/n, p[1]/n, p[2]/n, p[3]/n)

def rand_su2_small(eps=0.35):
    x1 = rng.uniform(-eps, eps)
    x2 = rng.uniform(-eps, eps)
    x3 = rng.uniform(-eps, eps)
    r2 = x1*x1 + x2*x2 + x3*x3
    if r2 >= 1.0:
        return qnorm_unit((1.0, x1, x2, x3))
    return (math.sqrt(1.0 - r2), x1, x2, x3)

def simulate_su2_4d(beta: float, L: int = 4, therm: int = 40, sweeps: int = 80):
    # U[t][x][y][z][mu] -> unit quaternion
    U = [[[[[(1.0, 0.0, 0.0, 0.0) for _ in range(4)]
             for _ in range(L)] for _ in range(L)] for _ in range(L)] for _ in range(L)]

    def idx(c):
        return (c[0] % L, c[1] % L, c[2] % L, c[3] % L)

    def shift(c, mu, s=1):
        lst = list(c)
        lst[mu] = (lst[mu] + s) % L
        return tuple(lst)

    def staple(c, mu):
        st = (0.0, 0.0, 0.0, 0.0)
        c_p_mu = shift(c, mu, 1)
        for nu in range(4):
            if nu == mu:
                continue
            c_p_nu = shift(c, nu, 1)
            c_m_nu = shift(c, nu, -1)
            c_p_mu_m_nu = shift(c_p_mu, nu, -1)
            # Upper staple: U_nu(x+mu) * U_mu^dag(x+nu) * U_nu^dag(x)
            u1 = U[c_p_mu[0]][c_p_mu[1]][c_p_mu[2]][c_p_mu[3]][nu]
            u2 = qdag(U[c_p_nu[0]][c_p_nu[1]][c_p_nu[2]][c_p_nu[3]][mu])
            u3 = qdag(U[c[0]][c[1]][c[2]][c[3]][nu])
            st = qadd(st, qmul(qmul(u1, u2), u3))
            # Lower staple: U_nu^dag(x+mu-nu) * U_mu^dag(x-nu) * U_nu(x-nu)
            d1 = qdag(U[c_p_mu_m_nu[0]][c_p_mu_m_nu[1]][c_p_mu_m_nu[2]][c_p_mu_m_nu[3]][nu])
            d2 = qdag(U[c_m_nu[0]][c_m_nu[1]][c_m_nu[2]][c_m_nu[3]][mu])
            d3 = U[c_m_nu[0]][c_m_nu[1]][c_m_nu[2]][c_m_nu[3]][nu]
            st = qadd(st, qmul(qmul(d1, d2), d3))
        return st

    def sweep(eps=0.38):
        for t in range(L):
            for x in range(L):
                for y in range(L):
                    for z in range(L):
                        c = (t, x, y, z)
                        for mu in range(4):
                            st = staple(c, mu)
                            old = U[t][x][y][z][mu]
                            prop = qnorm_unit(qmul(rand_su2_small(eps), old))
                            old_s = qmul(old, st)[0]
                            new_s = qmul(prop, st)[0]
                            dS = -beta * (new_s - old_s)
                            if dS <= 0.0 or rng.random() < math.exp(-dS):
                                U[t][x][y][z][mu] = prop

    def avg_plaquette():
        tot = 0.0
        cnt = 0
        for t in range(L):
            for x in range(L):
                for y in range(L):
                    for z in range(L):
                        c = (t, x, y, z)
                        for mu in range(4):
                            c_p_mu = shift(c, mu, 1)
                            u1 = U[t][x][y][z][mu]
                            for nu in range(mu + 1, 4):
                                c_p_nu = shift(c, nu, 1)
                                u2 = U[c_p_mu[0]][c_p_mu[1]][c_p_mu[2]][c_p_mu[3]][nu]
                                u3 = qdag(U[c_p_nu[0]][c_p_nu[1]][c_p_nu[2]][c_p_nu[3]][mu])
                                u4 = qdag(U[t][x][y][z][nu])
                                p = qmul(qmul(u1, u2), qmul(u3, u4))
                                tot += p[0]
                                cnt += 1
        return tot / cnt

    for _ in range(therm):
        sweep()
    samples = []
    for _ in range(sweeps):
        sweep()
        samples.append(avg_plaquette())

    mean_p = sum(samples) / len(samples)
    var_p = sum((s - mean_p) ** 2 for s in samples) / max(1, len(samples) - 1)
    std_p = math.sqrt(var_p)

    # Map measured observables to rig schema (live Monte Carlo quantities)
    # W_L: measured mean plaquette (1x1 Wilson loop)
    # half_gap: effective mass-gap proxy from -log(W_L) / 2
    # pert_norm: measured fluctuation norm (std_p)
    # jacobian_rho: lag-1 autocorrelation of the plaquette series (bounded in [0, 1))
    num = sum((samples[i] - mean_p) * (samples[i - 1] - mean_p) for i in range(1, len(samples)))
    den = sum((s - mean_p) ** 2 for s in samples)
    ac1 = abs(num / den) if den > 1e-18 else 0.0
    rho = min(0.999, max(0.05, ac1))
    half_gap = max(1e-6, -0.5 * math.log(max(1e-6, mean_p)))

    return {
        "W_L": f"{mean_p:.10f}",
        "jacobian_rho": f"{rho:.10f}",
        "half_gap": f"{half_gap:.10f}",
        "pert_norm": f"{std_p:.10f}",
        "mc_sweeps": sweeps,
        "lattice_L": L,
    }

def main():
    b = one_loop_b_su2()
    beta0 = 2.3
    su2_rungs = []
    for n in range(5):
        beta_n = beta0 + b * n
        print(f"[SU2 n={n}] running 4^4 Metropolis at beta={beta_n:.8f} ...")
        obs = simulate_su2_4d(beta_n, L=4, therm=40, sweeps=80)
        obs["n"] = n
        obs["beta_n"] = f"{beta_n:.10f}"
        su2_rungs.append(obs)
        print(f"  -> W_L={obs['W_L']} | half_gap={obs['half_gap']} | pert_norm={obs['pert_norm']} | rho={obs['jacobian_rho']}")

    out = {"SU2": {"rungs": su2_rungs}}
    with open("scripts/live_cell_data.json", "w") as f:
        json.dump(out, f, indent=2)
    print("[OK] Wrote scripts/live_cell_data.json (SU2 n=0..4 live)")

if __name__ == "__main__":
    main()
