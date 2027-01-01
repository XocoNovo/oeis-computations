# Checks that no word in the list can be shortened by deleting one term.
# usage: python3 minimality.py word.txt n   (subset dynamic programming, one run per deleted term)
import sys
from multiprocessing import Pool
W=[int(x) for x in open(sys.argv[1]).read().split()]; n=int(sys.argv[2])
def universal(w):
    L=len(w); INF=L+1
    nxt=[[INF]*n for _ in range(L+2)]
    for p in range(L-1,-1,-1):
        nxt[p]=nxt[p+1][:]; nxt[p][w[p]-1]=p+1
    e=[0]*(1<<n)
    for S in range(1,1<<n):
        m=0; T=S
        while T:
            b=T&-T; v=nxt[e[S^b]][b.bit_length()-1]
            if v>m: m=v
            T^=b
        e[S]=m
    return e[-1]<=L
def deleted(i): return universal(W[:i]+W[i+1:])
if __name__=="__main__":
    with Pool() as p: r=p.map(deleted,range(len(W)))
    print("full word universal:",universal(W),"; single deletions that stay universal:",sum(r),"of",len(W))
