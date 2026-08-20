# -*- coding: utf-8 -*-
"""
REPORT ONLY. This script prints and does not assert. It cannot fail and its exit status carries no information. Do not use it as a check.

Recompute the companion figures against the definitions of the current paper.

The earlier scripts were written against an older version. Two changes matter.
The paper's principal dynamical results now concern the driven recursion
x(n+1) = rho(x n) * x n + eps, not the undriven power law; and the numbering
has moved, so every reference has to be checked rather than carried over.
Anything depending on the unpublished environment-coupling paper is excluded
here, since a reader cannot check its definitions.
"""
import numpy as np

ALPHA = 0.5                      # self-action exponent used throughout
rho = lambda x: x ** ALPHA       # power-law model of Section 9.1
psi = lambda x: x * (1 - rho(x)) # sustainment function, Eq (28)

ic       = 1.0                                   # critical capability
eps_c    = ALPHA * (1 + ALPHA) ** (-(1 + ALPHA) / ALPHA)
ceiling  = (1 + ALPHA) ** (-1 / ALPHA)

print("=" * 66)
print("Constants of the power-law model at alpha = %.1f" % ALPHA)
print("=" * 66)
print("  critical capability i_c        %.6f   (paper: 1)" % ic)
print("  critical drive eps_c           %.6f   (paper: 0.148148 = 4/27)" % eps_c)
print("  sustainment ceiling            %.6f   (paper: 0.4444 = 4/9)" % ceiling)

# ---------------------------------------------------------------- orbits
def driven_orbit(x0, eps, n):
    xs = [x0]
    for _ in range(n):
        xs.append(rho(xs[-1]) * xs[-1] + eps)
    return np.array(xs)

print()
print("=" * 66)
print("Figure 1  Driven phase structure (Theorem 1)")
print("=" * 66)
cases = [("subcritical, no drive",      0.30, 0.0),
         ("subcritical, drive below eps_c", 0.30, 0.05),
         ("drive above eps_c",          0.30, 0.20),
         ("supercritical",              1.50, 0.0)]
for label, x0, eps in cases:
    o = driven_orbit(x0, eps, 40)
    end = o[-1]
    fate = "diverges" if end > 10 or not np.isfinite(end) else "settles at %.6f" % end
    print("  %-30s x0=%.2f eps=%.3f -> %s" % (label, x0, eps, fate))

# the sustained level solves psi(x) = eps on the rising branch
from scipy.optimize import brentq
print()
print("  sustained levels, solving psi(x) = eps below the ceiling:")
for eps in (0.02, 0.05, 0.10, 0.14):
    if eps < eps_c:
        x = brentq(lambda t: psi(t) - eps, 1e-9, ceiling)
        print("    eps=%.3f  ->  x = %.6f   (ceiling %.6f)" % (eps, x, ceiling))

# --------------------------------------------------- separation, Prop B.1
print()
print("=" * 66)
print("Figure 2  Separation in the undriven power-law model (Prop B.1)")
print("=" * 66)
print("  R_n = (1+eps)^((1+alpha)^n) for an initial advantage eps")
for e in (1e-3, 1e-2):
    for n in (1, 3, 5, 8):
        print("    eps=%-6g n=%d   R_n = %.6f" % (e, n, (1 + e) ** ((1 + ALPHA) ** n)))

# ------------------------------------------ constraint vacuity, Theorem 4
print()
print("=" * 66)
print("Figure 3  Constraint vacuity (Theorem 4)")
print("=" * 66)
def dim_growth(K0, n, p2):
    """Active dimension count under the combinatorial recurrence of 6.1:
    each step adds a fraction p2 of the available pairs."""
    ks = [K0]
    for _ in range(n):
        k = ks[-1]
        ks.append(int(round(k + p2 * k * (k - 1) / 2)))
    return ks

for K0, p2 in [(50, 0.3), (50, 0.1), (10, 0.3)]:
    ks = dim_growth(K0, 4, p2)
    print("  K_H = %d, p2 = %.1f" % (K0, p2))
    print("    %-4s %-14s %-14s %s" % ("n", "active dims", "coverage", "surplus"))
    for n, k in enumerate(ks):
        print("    %-4d %-14s %-14.6g %s" % (n, "{:,}".format(k), K0 / k, "{:,}".format(k - K0)))
    print()
