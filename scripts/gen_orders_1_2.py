"""
gen_orders_1_2.py — Order 1 (SU2 6^4 n=5 Option A) & Order 2 (SU2 4^4 n=2, SU3 4^4 n=0)

DOCSTRING LAW (IV5 pattern, rig law):
  Diagnostic evidence only — NEVER a theorem.
  No number enters a Lean file except as a carded conjecture with a pre-registered fallback.
"""
from concurrent.futures import ProcessPoolExecutor
import json, math, random, time

def one_loop_b(N: int) -> float:
    return (11.0 * N / (24.0 * math.pi ** 2)) * math.log(2.0)

def qmul(p, q):
    return (p[0]*q[0]-p[1]*q[1]-p[2]*q[2]-p[3]*q[3], p[0]*q[1]+p[1]*q[0]+p[2]*q[3]-p[3]*q[2],
            p[0]*q[2]-p[1]*q[3]+p[2]*q[0]+p[3]*q[1], p[0]*q[3]+p[1]*q[2]-p[2]*q[1]+p[3]*q[0])
def qdag(p): return (p[0], -p[1], -p[2], -p[3])
def qadd(p, q): return (p[0]+q[0], p[1]+q[1], p[2]+q[2], p[3]+q[3])
def qnorm(p):
    n = math.sqrt(p[0]*p[0]+p[1]*p[1]+p[2]*p[2]+p[3]*p[3])
    return (p[0]/n, p[1]/n, p[2]/n, p[3]/n)
def rand_su2_small(rng, eps=0.35):
    x1, x2, x3 = rng.uniform(-eps, eps), rng.uniform(-eps, eps), rng.uniform(-eps, eps)
    r2 = x1*x1 + x2*x2 + x3*x3
    return qnorm((1.0, x1, x2, x3)) if r2 >= 1.0 else (math.sqrt(1.0 - r2), x1, x2, x3)

I3 = ((1+0j,0j,0j),(0j,1+0j,0j),(0j,0j,1+0j)); Z3 = ((0j,0j,0j),(0j,0j,0j),(0j,0j,0j))
def m3_mul(A, B): return tuple(tuple(A[i][0]*B[0][j]+A[i][1]*B[1][j]+A[i][2]*B[2][j] for j in range(3)) for i in range(3))
def m3_add(A, B): return tuple(tuple(A[i][j]+B[i][j] for j in range(3)) for i in range(3))
def m3_dag(A): return tuple(tuple(A[j][i].conjugate() for j in range(3)) for i in range(3))
def m3_re_tr(A): return (A[0][0]+A[1][1]+A[2][2]).real
def m3_proj_su3(M):
    r0=M[0]; n0=math.sqrt(sum(abs(x)**2 for x in r0)); u0=tuple(x/n0 for x in r0)
    r1=M[1]; dot=sum(r1[k]*u0[k].conjugate() for k in range(3))
    v1=tuple(r1[k]-dot*u0[k] for k in range(3)); n1=math.sqrt(sum(abs(x)**2 for x in v1)); u1=tuple(x/n1 for x in v1)
    u2=((u0[1]*u1[2]-u0[2]*u1[1]).conjugate(),(u0[2]*u1[0]-u0[0]*u1[2]).conjugate(),(u0[0]*u1[1]-u0[1]*u1[0]).conjugate())
    return (u0,u1,u2)
def rand_su3_small(rng, eps=0.22):
    H=[[complex(0.0,rng.uniform(-eps,eps)) for _ in range(3)] for _ in range(3)]
    return m3_proj_su3(tuple(tuple((1.0 if i==j else 0.0)+0.5*(H[i][j]-H[j][i].conjugate()) for j in range(3)) for i in range(3)))

def acf_tau(samples, max_lag):
    n = len(samples); m = sum(samples) / n
    var = sum((s - m) ** 2 for s in samples)
    if var < 1e-18: return 0.5
    tau = 0.5
    for k in range(1, min(max_lag, n // 2) + 1):
        rk = sum((samples[i] - m) * (samples[i - k] - m) for i in range(k, n)) / var
        if rk <= 0.0: break
        tau += rk
    return tau

def blocked_sem(samples, block):
    nb = len(samples) // block
    if nb < 2: return 0.0, nb, max(0, nb - 1)
    bmeans = [sum(samples[i*block:(i+1)*block]) / block for i in range(nb)]
    bm = sum(bmeans) / nb
    bvar = sum((x - bm) ** 2 for x in bmeans) / (nb - 1)
    return math.sqrt(bvar / nb), nb, nb - 1

def run_seed(args):
    grp, beta, seed, L, discard, win, max_lag, block, keep_stream = args
    rng = random.Random(seed)
    def sh(c, mu, s=1): lst=list(c); lst[mu]=(lst[mu]+s)%L; return tuple(lst)
    if grp == "SU2":
        I2=(1.0,0.0,0.0,0.0); Z2=(0.0,0.0,0.0,0.0)
        U=[[[[[I2 for _ in range(4)] for _ in range(L)] for _ in range(L)] for _ in range(L)] for _ in range(L)]
        def sweep():
            for t in range(L):
                for x in range(L):
                    for y in range(L):
                        for z in range(L):
                            c=(t,x,y,z)
                            for mu in range(4):
                                st=Z2; cpm=sh(c,mu,1)
                                for nu in range(4):
                                    if nu==mu: continue
                                    cpn=sh(c,nu,1); cmn=sh(c,nu,-1); cpmn=sh(cpm,nu,-1)
                                    st=qadd(st,qmul(qmul(U[cpm[0]][cpm[1]][cpm[2]][cpm[3]][nu],qdag(U[cpn[0]][cpn[1]][cpn[2]][cpn[3]][mu])),qdag(U[c[0]][c[1]][c[2]][c[3]][nu])))
                                    st=qadd(st,qmul(qmul(qdag(U[cpmn[0]][cpmn[1]][cpmn[2]][cpmn[3]][nu]),qdag(U[cmn[0]][cmn[1]][cmn[2]][cmn[3]][mu])),U[cmn[0]][cmn[1]][cmn[2]][cmn[3]][nu]))
                                old=U[t][x][y][z][mu]; prop=qmul(rand_su2_small(rng,0.35),old)
                                dS=-beta*(qmul(prop,st)[0]-qmul(old,st)[0])
                                if dS<=0.0 or rng.random()<math.exp(-dS): U[t][x][y][z][mu]=prop
        def avg_p():
            tot,cnt=0.0,0
            for t in range(L):
                for x in range(L):
                    for y in range(L):
                        for z in range(L):
                            c=(t,x,y,z)
                            for mu in range(4):
                                cpm=sh(c,mu,1); u1=U[t][x][y][z][mu]
                                for nu in range(mu+1,4):
                                    cpn=sh(c,nu,1)
                                    tot+=qmul(qmul(u1,U[cpm[0]][cpm[1]][cpm[2]][cpm[3]][nu]),qmul(qdag(U[cpn[0]][cpn[1]][cpn[2]][cpn[3]][mu]),qdag(U[t][x][y][z][nu])))[0]; cnt+=1
            return tot/cnt
    else:
        U=[[[[[I3 for _ in range(4)] for _ in range(L)] for _ in range(L)] for _ in range(L)] for _ in range(L)]
        def sweep():
            for t in range(L):
                for x in range(L):
                    for y in range(L):
                        for z in range(L):
                            c=(t,x,y,z)
                            for mu in range(4):
                                st=Z3; cpm=sh(c,mu,1)
                                for nu in range(4):
                                    if nu==mu: continue
                                    cpn=sh(c,nu,1); cmn=sh(c,nu,-1); cpmn=sh(cpm,nu,-1)
                                    st=m3_add(st,m3_mul(m3_mul(U[cpm[0]][cpm[1]][cpm[2]][cpm[3]][nu],m3_dag(U[cpn[0]][cpn[1]][cpn[2]][cpn[3]][mu])),m3_dag(U[c[0]][c[1]][c[2]][c[3]][nu])))
                                    st=m3_add(st,m3_mul(m3_mul(m3_dag(U[cpmn[0]][cpmn[1]][cpmn[2]][cpmn[3]][nu]),m3_dag(U[cmn[0]][cmn[1]][cmn[2]][cmn[3]][mu])),U[cmn[0]][cmn[1]][cmn[2]][cmn[3]][nu]))
                                old=U[t][x][y][z][mu]; prop=m3_mul(rand_su3_small(rng,0.22),old)
                                dS=-(beta/3.0)*(m3_re_tr(m3_mul(prop,st))-m3_re_tr(m3_mul(old,st)))
                                if dS<=0.0 or rng.random()<math.exp(-dS): U[t][x][y][z][mu]=prop
        def avg_p():
            tot,cnt=0.0,0
            for t in range(L):
                for x in range(L):
                    for y in range(L):
                        for z in range(L):
                            c=(t,x,y,z)
                            for mu in range(4):
                                cpm=sh(c,mu,1); u1=U[t][x][y][z][mu]
                                for nu in range(mu+1,4):
                                    cpn=sh(c,nu,1)
                                    tot+=m3_re_tr(m3_mul(m3_mul(u1,U[cpm[0]][cpm[1]][cpm[2]][cpm[3]][nu]),m3_mul(m3_dag(U[cpn[0]][cpn[1]][cpn[2]][cpn[3]][mu]),m3_dag(U[t][x][y][z][nu]))))/3.0; cnt+=1
            return tot/cnt
    for _ in range(discard): sweep()
    meas = []
    for _ in range(2 * win):
        sweep(); meas.append(avg_p())
    w1, w2 = meas[:win], meas[win:]
    m = sum(meas) / len(meas)
    v = sum((s - m) ** 2 for s in meas) / max(1, len(meas) - 1)
    std_p = math.sqrt(v)
    num = sum((meas[i] - m) * (meas[i - 1] - m) for i in range(1, len(meas)))
    den = sum((s - m) ** 2 for s in meas)
    rho = min(0.999, max(0.05, abs(num / den) if den > 1e-18 else 0.0))
    hg = max(1e-6, -0.5 * math.log(max(1e-6, m)))
    tau = acf_tau(meas, max_lag=max_lag)
    bsem, nb, dof = blocked_sem(meas, block=block)
    return m, sum(w1)/len(w1), sum(w2)/len(w2), hg, std_p, rho, tau, bsem, nb, dof, (meas if keep_stream else None)

def mean_std(xs):
    m = sum(xs) / len(xs)
    v = sum((x - m) ** 2 for x in xs) / max(1, len(xs) - 1)
    return m, math.sqrt(v)

def main():
    t0 = time.time()
    tasks = [
        ("SU2_6pow4_n5_OptionA", "SU2", 2, 2.3, 6, 5, 8, 300, 300, 200, 100),
        ("SU2_4pow4_n2_OptionA", "SU2", 2, 2.3, 4, 2, 8, 238, 300, 120, 60),
        ("SU3_4pow4_n0_OptionA", "SU3", 3, 6.0, 4, 0, 8, 967, 600, 400, 150),
    ]
    out = {}
    with ProcessPoolExecutor(max_workers=4) as ex:
        for name, grp, N, beta0, L, n, n_seeds, discard, win, max_lag, block in tasks:
            beta = beta0 + one_loop_b(N) * n
            jobs = [(grp, beta, 20278000 + N*1000 + n*10 + s, L, discard, win, max_lag, block, (name=="SU3_4pow4_n0_OptionA" and s==0)) for s in range(n_seeds)]
            res = list(ex.map(run_seed, jobs))
            ms, m1s, m2s, hgs, pns, rhos, taus, bsems, nbs, dofs, streams = zip(*res)
            wm, ws_std = mean_std(ms); w1m, w2m = sum(m1s)/len(m1s), sum(m2s)/len(m2s)
            hgm, hgs_std = mean_std(hgs); pnm, pns_std = mean_std(pns)
            rhm, rhs_std = mean_std(rhos); taum, _ = mean_std(taus)
            bsem_ps = sum(bsems)/len(bsems); bsem_pool = bsem_ps / math.sqrt(n_seeds)
            ml = hgm - pnm; ml_std = math.sqrt(hgs_std**2 + pns_std**2)
            mp = ml * (2 ** n)
            delta = abs(w2m - w1m); sigma = delta / max(1e-12, ws_std)
            passed = sigma < 1.0
            if streams[0] is not None:
                with open("scripts/banked_su3_4pow4_n0_stream.json", "w") as f:
                    json.dump({"name": name, "L": L, "n": n, "beta": beta, "discard": discard, "W_L": streams[0]}, f)
            out[name] = {
                "beta_n": f"{beta:.10f}", "L": L, "n": n, "n_seeds": n_seeds,
                "discard": discard, "win": win, "max_lag": max_lag,
                "W_L": f"{wm:.10f}", "W_L_std": f"{ws_std:.10f}", "W_L_seed_std_dof": n_seeds - 1,
                "bSEM_per_seed_mean": f"{bsem_ps:.8f}", "bSEM_pooled_est": f"{bsem_pool:.8f}",
                "bSEM_block": block, "bSEM_nb_per_seed": nbs[0], "bSEM_dof_per_seed": dofs[0],
                "m_lat": f"{ml:.10f}", "m_lat_std": f"{ml_std:.10f}",
                "m_phys": f"{mp:.10f}", "rho": f"{rhm:.6f}", "rho_std": f"{rhs_std:.6f}",
                "tau_eq_mean": f"{taum:.2f}",
                "gate_delta": f"{delta:.8f}", "gate_sigma": f"{sigma:.3f}", "gate_pass": passed,
            }
            print(f"[{name}] W_L={wm:.6f}±{ws_std:.6f} (bSEM_ps={bsem_ps:.6f}, pool={bsem_pool:.6f}, nb={nbs[0]}, dof={dofs[0]}) | m_lat={ml:.6f}±{ml_std:.6f} | m_phys={mp:.6f} | rho={rhm:.4f} | tau_eq={taum:.2f} | gate={delta:.6f} ({sigma:.3f}s) -> {'PASS' if passed else 'FAIL'}", flush=True)
    out["elapsed_min"] = round((time.time() - t0) / 60.0, 2)
    with open("scripts/orders_1_2_out.json", "w") as f:
        json.dump(out, f, indent=2)
    print(f"\n[OK] Wrote scripts/orders_1_2_out.json ({out['elapsed_min']} min)", flush=True)

if __name__ == "__main__":
    main()
