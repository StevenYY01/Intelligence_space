"""REPORT ONLY. This script prints and does not assert. It cannot fail and its exit status carries no information. Do not use it as a check.

Extract the maximising triple for the quasi-triangle ratio and produce a
valid counterexample to K = 1 + eta, to replace the one printed in Appendix E."""
import numpy as np
from scipy.optimize import minimize

def d(x, y, eta):
    return x*abs(x-y)/(x+y) + eta*max(0.0, y-x)

def neg_ratio(p, eta):
    i, j, k = np.exp(p)
    s = d(i, j, eta) + d(j, k, eta)
    if s <= 0:
        return 0.0
    return -d(i, k, eta)/s

best = None
rs = np.random.default_rng(7)
for _ in range(4000):
    p0 = rs.uniform(-6, 6, 3)
    r = minimize(neg_ratio, p0, args=(0.1,), method="Nelder-Mead",
                 options={"xatol":1e-12, "fatol":1e-14, "maxiter":20000})
    if best is None or r.fun < best.fun:
        best = r

i, j, k = np.exp(best.x)
scale = 1.0/i
i, j, k = i*scale, j*scale, k*scale   # ratio is scale-invariant
print(f"sharp constant K* = {-best.fun:.9f}")
print(f"maximising triple (normalised to ||i||=1): i={i:.6f}, j={j:.6f}, k={k:.6f}")
print(f"eta threshold: K=1+eta fails whenever eta < {-best.fun-1:.6f}")
print()
print("Verification of a clean counterexample at eta = 0.1:")
eta = 0.1
for (a,b,c) in [(1.0, round(j,4), round(k,4))]:
    lhs = d(a, c, eta); rhs = d(a, b, eta) + d(b, c, eta)
    print(f"  i={a}, j={b}, k={c}, eta={eta}")
    print(f"  d(i|k)          = {lhs:.6f}")
    print(f"  d(i|j)+d(j|k)   = {rhs:.6f}")
    print(f"  required K      = {lhs/rhs:.6f}")
    print(f"  (1+eta)*sum     = {(1+eta)*rhs:.6f}   -> K=1+eta {'FAILS' if lhs > (1+eta)*rhs else 'holds'}")
    print(f"  2*sum           = {2*rhs:.6f}   -> K=2 {'FAILS' if lhs > 2*rhs else 'holds'}")
