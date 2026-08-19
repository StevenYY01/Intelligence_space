# -*- coding: utf-8 -*-
"""The alignment window of Section 10.3, recomputed from the current definitions."""
import numpy as np
from scipy.optimize import brentq

A=0.5; BETA=0.5; THETA=0.3
rho=lambda x: x**A
psi=lambda x: x*(1-rho(x))
eps_c=A*(1+A)**(-(1+A)/A)
ceiling=(1+A)**(-1/A)

def roots(eps):
    """stable (lower) and unstable (upper) fixed points of the driven map.
    At zero drive the lower root is the origin and the upper is the critical
    capability; brentq cannot bracket the lower one there, so it is given."""
    if eps >= eps_c: return None, None
    if eps <= 0: return 0.0, 1.0
    lo=brentq(lambda t: psi(t)-eps, 1e-12, ceiling)
    hi=brentq(lambda t: psi(t)-eps, ceiling, 1-1e-12)
    return lo, hi

def window(eps, excess, observer):
    """steps until comparability from observer to system falls below theta"""
    lo, hi = roots(eps)
    if hi is None: return None
    x = hi*(1+excess)
    if (observer/x)**BETA < THETA: return 0
    for n in range(1, 400):
        x = rho(x)*x + eps
        if (observer/x)**BETA < THETA: return n
    return 400

print("eps_c = %.6f   ceiling = %.6f" % (eps_c, ceiling))
print()
print("FIXED convention, observer at 0.9  (paper: 14/8/5 at eps=0; 15/9/5; 17/10/6; 22/12/7; 37/18/9)")
for eps in (0.0, 0.03704, 0.07407, 0.11111, 0.14074):
    print("  eps=%-8.5f " % eps, [window(eps, e, 0.9) for e in (0.01, 0.1, 0.5)])
print()
print("DERIVED convention, observer at the stable fixed point")
print("  (paper: 0/0/0; 0/0/0; 12/5/0; 19/10/4; 35/17/7)")
for eps in (0.0, 0.03704, 0.07407, 0.11111, 0.14074):
    lo,hi = roots(eps)
    print("  eps=%-8.5f obs=%-9.6f thr=%-9.6f" % (eps, lo, hi),
          [window(eps, e, lo) for e in (0.01, 0.1, 0.5)])
