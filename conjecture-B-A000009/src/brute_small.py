# Controle naif en entiers exacts (Python) pour les petits n : series P = 1/E, Q = prod(1+x^k)
import sys
N = int(sys.argv[1])
p = [1] + [0]*N
for k in range(1, N+1):
    for m in range(k, N+1): p[m] += p[m-k]
q = [1] + [0]*N
for k in range(1, N+1):
    for m in range(N, k-1, -1): q[m] += q[m-k]
viol = [n for n in range(1, N+1) if p[n] % q[n] in (0, 1, q[n]-1)]
best = sorted(((min(p[n] % q[n], q[n] - p[n] % q[n]) / q[n], n) for n in range(8, N+1)))[:3]
print("violations:", viol); print("plus serres:", best)
