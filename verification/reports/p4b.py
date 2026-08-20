"""REPORT ONLY. This script prints and does not assert. It cannot fail and its exit status carries no information. Do not use it as a check.

Is the quasi-triangle blow-up on the CMO gauge real, or a clipping artefact?
An explicit family, all points strictly inside the positive orthant."""
import numpy as np

def nu(v):
    v = np.asarray(v, float)
    return float(np.exp(np.mean(np.log(v))))     # (c m o)^(1/3), no clipping

def d(x, y, eta):
    nx, ny = nu(x), nu(y)
    return nx*float(np.linalg.norm(np.asarray(x,float)-np.asarray(y,float)))/(nx+ny) \
           + eta*max(0.0, ny-nx)

print("Family: i = (t,t,t),  j = (s,s,1),  k = (s,s,1) with a shifted third axis")
print("All coordinates strictly positive. eta = 1.0")
print()
print(f"{'s':>10} {'t':>10} {'nu(j)':>12} {'d(i|k)':>10} {'d(i|j)+d(j|k)':>16} {'ratio':>12}")
eta = 1.0
for s in [1e-3, 1e-4, 1e-5, 1e-6, 1e-7, 1e-8]:
    t = 1e-4
    i = np.array([t, t, t])
    j = np.array([s, s, s])          # very low gauge, small ambient norm
    k = np.array([s, s, 1.0])        # very low gauge, ambient norm ~ 1
    num = d(i, k, eta)
    den = d(i, j, eta) + d(j, k, eta)
    print(f"{s:>10.0e} {t:>10.0e} {nu(j):>12.3e} {num:>10.6f} {den:>16.6e} {num/den:>12.2f}")

print()
print("Same family with the gauge replaced by the l2 norm (non-degenerate):")
def nu2(v): return float(np.linalg.norm(np.asarray(v,float)))
def d2(x, y, eta):
    nx, ny = nu2(x), nu2(y)
    return nx*float(np.linalg.norm(np.asarray(x,float)-np.asarray(y,float)))/(nx+ny) \
           + eta*max(0.0, ny-nx)
print(f"{'s':>10} {'ratio':>12}")
for s in [1e-3, 1e-5, 1e-7, 1e-9]:
    t = 1e-4
    i = np.array([t, t, t]); j = np.array([s, s, s]); k = np.array([s, s, 1.0])
    print(f"{s:>10.0e} {d2(i,k,eta)/(d2(i,j,eta)+d2(j,k,eta)):>12.4f}")
