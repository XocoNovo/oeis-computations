# (A) pour 1 <= n <= 147 : recherche exhaustive d'une somme de valeurs q(m), m>=1, distinctes, sans divisibilité
q=[1]+[0]*200
for k in range(1,201):
    for n in range(200,k-1,-1): q[n]+=q[n-k]
vals=sorted(set(q[1:200]))
def f(n,start,used):
    if n==0: return []
    for i in range(start,len(vals)):
        v=vals[i]
        if v>n: break
        if v==1 and used: continue
        if any(v%u==0 or u%v==0 for u in used): continue
        r=f(n-v,i+1,used+[v])
        if r is not None: return [v]+r
    return None
bad=[n for n in range(1,148) if f(n,0,[]) is None]
print("q(1..20)=",q[1:21]); print("échecs n<=147 :",bad); print("147 =",f(147,0,[]))
