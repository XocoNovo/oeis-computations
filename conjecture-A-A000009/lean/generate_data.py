import sys, math, bisect, time, flint
T = int(sys.argv[1]); CAP = int(sys.argv[2]); out = sys.argv[3]
N = T - 1
t0 = time.time()
flint.ctx.cap = N + 1
def E(stride):
    c = [0]*(N+1); j = 0
    while True:
        done = True
        for g, s in ((j*(3*j-1)//2, (-1)**j), (j*(3*j+1)//2, (-1)**j)):
            if g*stride <= N: c[g*stride] = s; done = False
        if done: break
        j += 1
    return flint.fmpz_series(c, prec=N+1)
Q = E(2)/E(1); q = [int(Q[i]) for i in range(N+1)]
print("q", time.time()-t0, file=sys.stderr, flush=True)
assert q[:12] == [1,1,1,2,2,3,4,5,6,8,10,12] and q[100] == 444793
K = math.isqrt(T-1)
while (K+1)*(K+1) < T: K += 1
h = q[T-1].bit_length()
b = h
while not (1 + (2*K+1)*(2**h-1) < 2**b): b += 1
kk = 0
while 2**kk < T: kk += 1
base = [12,13,14,15,16,17,18,22,23,24,25,28,30,31,36,39,40,44,47]
vals = [q[m] for m in base]
S = 1
for v in vals: S |= S << v
w = 8534 + 1 - 148
assert (S >> 148) % 2**w == 2**w - 1
H = 8534; used = set(base); ts = []; cur = list(vals)
while len(cur) < CAP:
    lim = H - 147
    mm = bisect.bisect_right(q, lim) - 1
    cand = None
    while mm > 47:
        if mm not in used:
            v = q[mm]
            if all(v % u and u % v for u in cur):
                cand = mm; break
        mm -= 1
    if cand is None: break
    used.add(cand); ts.append(cand); cur.append(q[cand]); H += q[cand]
ts.sort()
Hc = 8534
for m in ts:
    assert q[m] + 148 <= Hc + 1, ("sorted growth fails", m)
    Hc += q[m]
assert Hc == H
print("T", T, "K", K, "h", h, "b", b, "kk", kk, "Tb", T*b, "nvals", len(cur), "HI", str(H)[0] + "." + str(H)[1:5] + "e" + str(len(str(H)) - 1), "time", time.time()-t0, file=sys.stderr)
byval = {}
for m in range(1, 48): byval.setdefault(q[m], m)
vlist = sorted(byval, reverse=True)
def dfs(n, start, chosen):
    if n == 0: return list(chosen)
    for i in range(start, len(vlist)):
        v = vlist[i]
        if v <= n and all(v % u and u % v for u in chosen):
            r = dfs(n-v, i+1, chosen+[v])
            if r is not None: return r
    return None
small = []
for n in range(1, 148):
    r = dfs(n, 0, []); assert r is not None, n
    small.append([byval[v] for v in r])
def lst(xs): return "[" + ", ".join(map(str, xs)) + "]"
L = ["import CompDefs\n\nset_option maxRecDepth 100000\n\nnamespace A9\n"]
L.append(f"def pb : ℕ := {b}\ndef pT : ℕ := {T}\ndef pK : ℕ := {K}\ndef ph : ℕ := {h}\ndef pk : ℕ := {kk}\n")
L.append(f"def baseIdx : List ℕ := {lst(base)}\n")
L.append(f"def tsIdx : List ℕ := {lst(ts)}\n")
L.append(f"def baseVals : List ℕ := {lst(vals)}\n")
L.append(f"def tsVals : List ℕ := {lst([q[m] for m in ts])}\n")
L.append("def smallIdx : List (List ℕ) := [" + ", ".join(lst(s) for s in small) + "]\n")
L.append(f"def HI : ℕ := {H}\n")
CV = [q[m] for m in ts][::-1] + vals
n = len(CV); P = int(sys.argv[4]) if len(sys.argv) > 4 else 150000
blocks = []; a = 0
while a < n:
    c = 0; pairs = 0
    while a + c < n and (c == 0 or pairs + (n - 1 - (a + c)) <= P):
        pairs += n - 1 - (a + c); c += 1
    blocks.append((a, c)); a += c
L.append(f"def CVL : List ℕ := {lst(CV)}\n")
L.append("def ndBlocks : List (ℕ × ℕ) := [" + ", ".join(f"({a}, {c})" for a, c in blocks) + "]\n")
L.append("\nend A9\n")
import glob, os
for f in glob.glob("K_nd_*.lean"): os.remove(f)
for j, (a, c) in enumerate(blocks):
    open(f"K_nd_{j}.lean", "w").write(f"import KDefs\n\nnamespace A9\n\nset_option maxRecDepth 100000\n\ntheorem nd_{j} : ndBlock {a} {c} = true := by decide +kernel\n\nend A9\n")
nd = "import " + "\nimport ".join(f"K_nd_{j}" for j in range(len(blocks))) + "\n\nnamespace A9\n\n"
nd += "theorem nd_all : (ndBlocks.all fun p => ndBlock p.1 p.2) = true := by\n  simp only [ndBlocks, List.all_cons, List.all_nil, " + ", ".join(f"nd_{j}" for j in range(len(blocks))) + ", Bool.and_self]\n\nend A9\n"
open("NdAll.lean", "w").write(nd)
ks = sorted(f[:-5] for f in glob.glob("K_h_*.lean"))
open("Kern.lean", "w").write("\n".join("import " + k for k in ks) + "\nimport NdAll\n")
print("blocks", len(blocks), file=sys.stderr)
open(out, "w").write("".join(L).replace("ℕ", "Nat"))
