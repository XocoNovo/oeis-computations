# Contrôle indépendant : q(n) par quotient de séries E(x^2)/E(x) (python-flint),
# non-divisibilité testée avec les entiers natifs de Python (pas GMP), couverture de base par énumération,
# condition de croissance t <= W revérifiée. Usage : python3 check.py N fichier_indices
import sys, flint, time
from multiprocessing import Pool
N=int(sys.argv[1]); idx=[int(l) for l in open(sys.argv[2])]
flint.ctx.cap=N+1
t0=time.time()
def E(stride):
    c=[0]*(N+1); j=0
    while True:
        done=True
        for g,s in ((j*(3*j-1)//2,(-1)**j),(j*(3*j+1)//2,(-1)**j)):
            if g*stride<=N: c[g*stride]=s; done=False
        if done: break
        j+=1
    return flint.fmpz_series(c,prec=N+1)
Q=E(2)/E(1); q=[int(Q[i]) for i in range(N+1)]
print("q par séries :", time.time()-t0, "s ; q(100) =", q[100], flush=True)
vals=[q[i] for i in idx]
# base
base=[v for i,v in zip(idx,vals) if i<=47]; S=sum(base); bits=1
for v in base: bits|=bits<<v
cov=[x for x in range(148,8535) if not (bits>>x)&1]
print("base", len(base), "somme", S, "trous dans [148,8534] :", len(cov))
HI=8534; ok=True
for i,v in zip(idx,vals):
    if i<=47: continue
    if v>HI-148+1: ok=False; print("t>W", i); break
    HI+=v
print("croissance ok" if ok else "ÉCHEC", "; HI a", len(str(HI)), "chiffres, HI =", str(HI)[:6], "...", flush=True)
# rejets : chaque indice non retenu (>=12) doit être divisible par un retenu antérieur
ret=set(idx); bad=0
def chunk(args):
    lo,hi=args; c=0
    for j in range(lo,hi):
        b=vals[j]
        for a in vals[:j]:
            if b%a==0: c+=1; break
    return c
def rej(args):
    lo,hi=args; c=0
    for m in range(lo,hi):
        if m in ret: continue
        if not any(q[m]%q[i]==0 for i in idx if i<m): c+=1
    return c
if __name__=="__main__":
    n=len(vals); cuts=[0]+[int(n*((k/64)**0.5)) for k in range(1,64)]+[n]
    with Pool(4) as p:
        d=sum(p.map(chunk,[(cuts[k],cuts[k+1]) for k in range(64)]))
        print("paires retenues divisibles :", d, "sur", n*(n-1)//2, "paires", time.time()-t0, "s", flush=True)
        r=sum(p.map(rej,[(12+k*(N-11)//64,12+(k+1)*(N-11)//64) for k in range(64)]))
        print("indices écartés sans diviseur retenu :", r, time.time()-t0, "s")
