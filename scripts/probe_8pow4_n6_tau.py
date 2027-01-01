"""
probe_8pow4_n6_tau.py — Order 4a: 1-seed 8^4 SU(3) n=6 tau-probe stream (therm=200 + 3000 sweeps)

DOCSTRING LAW (IV5 pattern, rig law):
  Diagnostic evidence only — NEVER a theorem.
  Banks full raw per-sweep W_L stream; reports transient-inclusive & post-burn-in equilibrium tau_int.
"""
import json, math, random, time

def one_loop_b(N: int) -> float:
    return (11.0 * N / (24.0 * math.pi ** 2)) * math.log(2.0)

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

def main():
    L, n, therm, sweeps = 8, 6, 200, 3000
    beta = 6.0 + one_loop_b(3) * n
    seed = 20270860
    rng = random.Random(seed)
    U = [[[[[I3 for _ in range(4)] for _ in range(L)] for _ in range(L)] for _ in range(L)] for _ in range(L)]
    def sh(c, mu, s=1): lst=list(c); lst[mu]=(lst[mu]+s)%L; return tuple(lst)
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
        tot, cnt = 0.0, 0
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

    print(f"[INFO] Starting 8^4 SU(3) n=6 tau-probe: therm={therm}, sweeps={sweeps}, beta={beta:.6f} (~84 min on 1 core)...", flush=True)
    t0 = time.time()
    for _ in range(therm): sweep()
    samples = []
    for s in range(1, sweeps + 1):
        sweep()
        samples.append(avg_p())
        if s % 500 == 0:
            print(f"  progress {s}/{sweeps} ({(time.time()-t0)/60.0:.1f} min) W_L={samples[-1]:.6f}", flush=True)
    dt = (time.time() - t0) / sweeps
    lags = [120, 240, 360, 480, 600, 800]
    t_all = {str(l): round(acf_tau(samples, l), 2) for l in lags}
    eq = samples[1500:]
    t_eq = {str(l): round(acf_tau(eq, l), 2) for l in [120, 240, 360, 480, 600]}
    with open("scripts/banked_su3_8pow4_n6_probe.json", "w") as f:
        json.dump({"L": L, "n": n, "beta": beta, "seed": seed, "therm": therm, "sweeps": sweeps, "sec_per_sweep": dt, "W_L": samples, "tau_transient": t_all, "tau_eq_second_half": t_eq}, f)
    print(f"\n[DONE 8^4 n=6 probe] {dt:.3f} s/sweep | mean_all={sum(samples)/len(samples):.6f} | mean_eq={sum(eq)/len(eq):.6f}", flush=True)
    print(f"  tau_transient (0..3000):   {t_all}", flush=True)
    print(f"  tau_eq (1500..3000):       {t_eq}", flush=True)
    print("[OK] Saved scripts/banked_su3_8pow4_n6_probe.json", flush=True)

if __name__ == "__main__":
    main()
