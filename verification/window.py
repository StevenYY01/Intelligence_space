# -*- coding: utf-8 -*-
"""The alignment window of Section 10.3, recomputed from the current definitions."""
import sys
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
FIXED_EXPECTED = {
    # The figures Section 10.3 states in prose for the fixed convention.
    0.00000: [14, 8, 5],
    0.03704: [15, 9, 5],
    0.07407: [17, 10, 6],
    0.11111: [22, 12, 7],
    0.14074: [37, 18, 9],
}
print("FIXED convention, observer at 0.9")
fixed_failures = []
for eps, want in FIXED_EXPECTED.items():
    got = [window(eps, e, 0.9) for e in (0.01, 0.1, 0.5)]
    mark = "" if got == want else "   <-- Section 10.3 states %s" % want
    print("  eps=%-8.5f %s%s" % (eps, got, mark))
    if got != want:
        fixed_failures.append((eps, got, want))
print()
print("DERIVED convention, observer at the stable fixed point")
print("  (paper: 0/0/0; 0/0/0; 12/5/0; 19/10/4; 35/17/7)")
EXPECTED = {
    # drive: (stable level, unstable level, windows at excesses 1e-2, 1e-1, 5e-1)
    0.00000: (0.000000, 1.000000, [0, 0, 0]),
    0.03704: (0.047340, 0.921200, [0, 0, 0]),
    0.07407: (0.111103, 0.829356, [12, 5, 0]),
    0.11111: (0.201686, 0.712390, [19, 10, 4]),
    0.14074: (0.332270, 0.561577, [35, 17, 7]),
}

failures = list(fixed_failures)
print("  %-10s %-11s %-11s %s" % ("drive", "stable", "unstable", "windows"))
for eps, (lo_e, hi_e, w_e) in EXPECTED.items():
    lo, hi = roots(eps)
    w = [window(eps, e, lo) for e in (0.01, 0.1, 0.5)]
    ok = (abs(lo - lo_e) < 5e-6 and abs(hi - hi_e) < 5e-6 and w == w_e)
    print("  %-10.5f %-11.6f %-11.6f %s%s"
          % (eps, lo, hi, w, "" if ok else "   <-- differs from Section 10.3"))
    if not ok:
        failures.append((eps, (lo, hi, w), (lo_e, hi_e, w_e)))

print()
if failures:
    # The tabulated values were checked digit by digit against Section 10.3.
    # A difference means the definitions in the paper and the definitions here
    # have parted company, which is the thing this script exists to detect.
    print("%d row(s) no longer reproduce Section 10.3:" % len(failures))
    for eps, got, want in failures:
        print("  drive %.5f: computed %s, tabulated %s" % (eps, got, want))
    sys.exit(1)
print("All %d rows reproduce Section 10.3." % len(EXPECTED))
sys.exit(0)
