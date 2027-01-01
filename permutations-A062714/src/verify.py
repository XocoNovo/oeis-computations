# Verificateur independant : python3 verif.py fichier n
# 1) derniere fin gloutonne par sous-ensemble ; 2) avec --brut, essaie toutes les permutations une par une.
import sys, itertools
w=[int(x) for x in open(sys.argv[1]).read().split()]; n=int(sys.argv[2]); L=len(w)
assert set(w)==set(range(1,n+1)), "alphabet"
INF=L+1
nxt=[[INF]*(n+1) for _ in range(L+2)]
for p in range(L-1,-1,-1):
    nxt[p]=nxt[p+1][:]; nxt[p][w[p]]=p+1
e=[0]*(1<<n)
for S in range(1,1<<n):
    e[S]=max(nxt[e[S^(1<<c)]][c+1] for c in range(n) if S>>c&1)
print("longueur",L,"n",n,"UNIVERSEL" if e[-1]<=L else "INCOMPLET")
if "--brut" in sys.argv:
    miss=0
    def rec(p,used):
        global miss
        if used==(1<<n)-1: return
        for c in range(n):
            if not used>>c&1:
                q=nxt[p][c+1]
                if q>L:
                    m=1
                    for k in range(2,n-bin(used).count("1")): m*=k
                    miss+=m
                else: rec(q,used|1<<c)
    rec(0,0); print("permutations manquantes (enumeration):",miss)
