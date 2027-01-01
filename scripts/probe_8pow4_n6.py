"""probe_8pow4_n6.py — Short Cost & Post-Burn-In tau Probe on 8^4 (n=6, SU3)."""
import math, random, time

def one_loop_b(N): return (11.0 * N / (24.0 * math.pi ** 2)) * math.log(2.0)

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

def main():
    L, n, sweeps = 8, 6, 40
    beta = 6.0 + one_loop_b(3) * n
    rng = random.Random(20270806)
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
    t0=time.time()
    for _ in range(sweeps): sweep()
    dt=(time.time()-t0)/sweeps
    print(f"[PROBE 8^4 SU(3) n=6 beta={beta:.6f}] {dt:.3f} s/sweep ({sweeps} sweeps in {time.time()-t0:.1f}s)")
    print(f"  If tau_eq ~ 51 (6^4 level): 20*tau discard = 1020 sweeps -> {1020*dt/60:.1f} min/seed")
    print(f"  If tau_eq ~ 112 (2x 6^4):   20*tau discard = 2240 sweeps -> {2240*dt/60:.1f} min/seed")

if __name__ == "__main__":
    main()
