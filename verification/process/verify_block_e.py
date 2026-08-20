"""
Line-by-line numerical verification of Block E (v4.6 Stage 1.1).

Each claim in Theorem 1, Corollary 7.1, Corollary 7.2, Proposition B.0' and the
two tables is checked independently. Failures are reported explicitly; nothing
is asserted that is not computed.

Model under test: x_{n+1} = g(x) = rho(x) * x + eps, with rho continuous,
strictly increasing, rho(x) < 1 for x < i_c and rho(x) > 1 for x > i_c.
"""

import sys
import numpy as np

TOL = 1e-9
failures = []


def check(name, condition, detail=""):
    status = "PASS" if condition else "FAIL"
    if not condition:
        failures.append(name)
    print(f"  [{status}] {name}" + (f"   {detail}" if detail else ""))


def section(t):
    print()
    print("=" * 78)
    print(t)
    print("=" * 78)


# ---------------------------------------------------------------------------
# Model family
# ---------------------------------------------------------------------------

def rho_power(x, a):
    return x ** a


def rho_exp(x, beta):
    """Non-power-law test case; i_c = 1 since rho(1) = 1."""
    return np.exp(beta * (x - 1.0))


def rho_rippled(x, a=0.5, amp=0.02, freq=6.0):
    """Strictly increasing on (0,1) but with psi non-concave; rho(1) = 1."""
    return x ** a + amp * np.sin(freq * np.pi * x)


def psi(x, rho, i_c=1.0):
    return x * (1.0 - rho(x))


def fixed_points(rho, eps, i_c=1.0, n=4_000_001):
    xs = np.linspace(1e-14, i_c * (1 - 1e-14), n)
    f = psi(xs, rho) - eps
    roots = []
    idx = np.where(np.sign(f[:-1]) * np.sign(f[1:]) < 0)[0]
    for m in idx:
        lo, hi = xs[m], xs[m + 1]
        for _ in range(200):
            mid = 0.5 * (lo + hi)
            if (psi(lo, rho) - eps) * (psi(mid, rho) - eps) <= 0.0:
                hi = mid
            else:
                lo = mid
        roots.append(0.5 * (lo + hi))
    return roots


def g_prime(x, rho, h=1e-7):
    return ((rho(x + h) * (x + h)) - (rho(x - h) * (x - h))) / (2 * h)


def run(x0, rho, eps, steps=5000, cap=1e10):
    x = x0
    for _ in range(steps):
        x = rho(x) * x + eps
        if x > cap or not np.isfinite(x):
            return np.inf
    return x


# ---------------------------------------------------------------------------
section("E1. Closed forms for the power-law model")
# ---------------------------------------------------------------------------

print("Claimed: argmax psi = (1+a)^(-1/a),  eps_c = a (1+a)^(-(1+a)/a)")
print()
for a in [0.1, 0.25, 0.5, 1.0, 2.0]:
    r = lambda x: rho_power(x, a)
    xs = np.linspace(1e-9, 1 - 1e-9, 8_000_001)
    v = psi(xs, r)
    x_num, e_num = xs[v.argmax()], v.max()
    x_cf = (1.0 + a) ** (-1.0 / a)
    e_cf = a * (1.0 + a) ** (-(1.0 + a) / a)
    check(f"a={a}: argmax matches closed form",
          abs(x_num - x_cf) < 1e-5, f"num={x_num:.8f} cf={x_cf:.8f}")
    check(f"a={a}: eps_c matches closed form",
          abs(e_num - e_cf) < 1e-9, f"num={e_num:.10f} cf={e_cf:.10f}")

print()
print("Claimed: psi is strictly concave for the power-law model")
for a in [0.1, 0.5, 1.0, 2.0]:
    xs = np.linspace(1e-6, 1 - 1e-6, 200_001)
    d2 = -a * (1.0 + a) * xs ** (a - 1.0)
    check(f"a={a}: psi'' < 0 everywhere on (0,1)", bool((d2 < 0).all()))

print()
print("Claimed: psi -> 0 at both endpoints")
for a in [0.1, 0.5, 1.0]:
    r = lambda x: rho_power(x, a)
    check(f"a={a}: psi(0+) -> 0", psi(1e-10, r) < 1e-9,
          f"psi(1e-10)={psi(1e-10, r):.3e}")
    check(f"a={a}: psi(i_c-) -> 0", psi(1 - 1e-10, r) < 1e-9,
          f"psi(1-1e-10)={psi(1 - 1e-10, r):.3e}")

# ---------------------------------------------------------------------------
section("E2. Fixed-point count as a function of the drive")
# ---------------------------------------------------------------------------

for a in [0.1, 0.5, 1.0]:
    r = lambda x: rho_power(x, a)
    e_c = a * (1.0 + a) ** (-(1.0 + a) / a)
    print(f"alpha = {a}, eps_c = {e_c:.8f}")
    for frac, expect in [(0.1, 2), (0.5, 2), (0.9, 2), (1.1, 0), (2.0, 0)]:
        eps = frac * e_c
        n = len(fixed_points(r, eps))
        check(f"  a={a}, eps={frac:.1f}*eps_c: {expect} fixed point(s)",
              n == expect, f"found {n}")
    print()

# ---------------------------------------------------------------------------
section("E3. Stability, and independence of g' from eps")
# ---------------------------------------------------------------------------

a = 0.5
r = lambda x: rho_power(x, a)
e_c = a * (1.0 + a) ** (-(1.0 + a) / a)
x_star = (1.0 + a) ** (-1.0 / a)

print("Claimed: g'(x) does not depend on eps, and psi' = 1 - g'")
for x in [0.1, 0.3, 0.4444, 0.7, 0.95]:
    gp = g_prime(x, r)
    psip = (psi(x + 1e-7, r) - psi(x - 1e-7, r)) / 2e-7
    check(f"  psi'({x}) = 1 - g'({x})", abs(psip - (1.0 - gp)) < 1e-5,
          f"psi'={psip:.8f} 1-g'={1.0 - gp:.8f}")

print()
print("Claimed: x_- stable (|g'|<1), x_+ unstable (|g'|>1), x_- < x* < x_+")
for frac in [0.1, 0.3, 0.6, 0.9, 0.99]:
    eps = frac * e_c
    roots = fixed_points(r, eps)
    if len(roots) != 2:
        check(f"  eps={frac:.2f}*eps_c: two roots", False, f"got {len(roots)}")
        continue
    xm, xp = roots
    check(f"  eps={frac:.2f}*eps_c: x_-<x*<x_+", xm < x_star < xp,
          f"{xm:.6f} < {x_star:.6f} < {xp:.6f}")
    check(f"  eps={frac:.2f}*eps_c: |g'(x_-)|<1", g_prime(xm, r) < 1.0,
          f"g'={g_prime(xm, r):.6f}")
    check(f"  eps={frac:.2f}*eps_c: |g'(x_+)|>1", g_prime(xp, r) > 1.0,
          f"g'={g_prime(xp, r):.6f}")

# ---------------------------------------------------------------------------
section("E4. Basin claim: x_0 < x_+ converges to x_-, x_0 > x_+ diverges")
# ---------------------------------------------------------------------------

for frac in [0.3, 0.7, 0.95]:
    eps = frac * e_c
    xm, xp = fixed_points(r, eps)
    for x0, expect in [(1e-6, "converge"), (xm * 0.5, "converge"),
                       (xp * 0.999, "converge"), (xp * 1.001, "diverge"),
                       (0.999, "diverge"), (5.0, "diverge")]:
        out = run(x0, r, eps)
        got = "diverge" if not np.isfinite(out) else "converge"
        detail = f"x0={x0:.6f} -> {'inf' if got == 'diverge' else f'{out:.6f}'}"
        ok = got == expect
        if got == "converge":
            ok = ok and abs(out - xm) < 1e-6
        check(f"  eps={frac:.2f}*eps_c, {detail}", ok, f"expected {expect}")
    print()

# ---------------------------------------------------------------------------
section("E5. Corollary 7.1: x_+(eps) strictly decreasing; limits")
# ---------------------------------------------------------------------------

eps_grid = np.linspace(1e-6, e_c * 0.9999, 400)
xp_vals, xm_vals = [], []
for eps in eps_grid:
    roots = fixed_points(r, eps, n=1_000_001)
    if len(roots) == 2:
        xm_vals.append(roots[0])
        xp_vals.append(roots[1])
    else:
        xm_vals.append(np.nan)
        xp_vals.append(np.nan)
xp_vals = np.array(xp_vals)
xm_vals = np.array(xm_vals)

check("x_+ strictly decreasing in eps", bool((np.diff(xp_vals) < 0).all()))
check("x_+ -> i_c = 1 as eps -> 0+", abs(xp_vals[0] - 1.0) < 1e-3,
      f"x_+(1e-6) = {xp_vals[0]:.6f}")
check("x_+ -> argmax psi as eps -> eps_c-", abs(xp_vals[-1] - x_star) < 1e-3,
      f"x_+ = {xp_vals[-1]:.6f}, x* = {x_star:.6f}")

print()
print("Claimed (Prediction 1'): the sustained level x_- increases with the drive")
check("x_- strictly increasing in eps", bool((np.diff(xm_vals) > 0).all()))
check("x_- -> argmax psi as eps -> eps_c-", abs(xm_vals[-1] - x_star) < 1e-3,
      f"x_- = {xm_vals[-1]:.6f}, x* = {x_star:.6f}")

print()
print("NEW claim to consider: the sustained level is bounded above by argmax psi")
check("x_-(eps) < argmax psi for all admissible eps",
      bool((xm_vals < x_star).all()),
      f"max x_- = {np.nanmax(xm_vals):.6f} < x* = {x_star:.6f}")

# ---------------------------------------------------------------------------
section("E6. Tables printed in Block E")
# ---------------------------------------------------------------------------

print("Table 1: argmax psi and eps_c")
for a, xs_c, es_c in [(0.1, 0.3855, 0.0350), (0.5, 0.4444, 0.1481),
                      (1.0, 0.5000, 0.2500)]:
    x_cf = (1.0 + a) ** (-1.0 / a)
    e_cf = a * (1.0 + a) ** (-(1.0 + a) / a)
    check(f"  a={a}: argmax = {xs_c}", abs(x_cf - xs_c) < 5e-5, f"{x_cf:.6f}")
    check(f"  a={a}: eps_c = {es_c}", abs(e_cf - es_c) < 5e-5, f"{e_cf:.6f}")

print()
print("Table 2: effective threshold x_+(eps), alpha = 0.5")
for eps, claimed in [(0.02, 0.9587), (0.05, 0.8909), (0.10, 0.7516),
                     (0.14, 0.5674)]:
    roots = fixed_points(r, eps)
    check(f"  eps={eps}: x_+ = {claimed}",
          len(roots) == 2 and abs(roots[1] - claimed) < 5e-5,
          f"{roots[1]:.6f}" if len(roots) == 2 else "no roots")
check("  eps=0.16: no fixed point", len(fixed_points(r, 0.16)) == 0)

# ---------------------------------------------------------------------------
section("E7. Theorem 1 beyond the power-law model")
# ---------------------------------------------------------------------------

print("Non-power-law self-action: rho(x) = exp(beta (x-1)), i_c = 1")
for beta in [0.5, 1.0, 3.0]:
    rr = lambda x: rho_exp(x, beta)
    xs = np.linspace(1e-9, 1 - 1e-9, 4_000_001)
    e_c_num = psi(xs, rr).max()
    print(f"  beta={beta}: eps_c = {e_c_num:.8f}, "
          f"argmax = {xs[psi(xs, rr).argmax()]:.6f}")
    for frac, expect in [(0.5, 2), (1.1, 0)]:
        n = len(fixed_points(rr, frac * e_c_num))
        check(f"    eps={frac}*eps_c: {expect} fixed point(s)", n == expect,
              f"found {n}")
    out = run(0.2, rr, 1.2 * e_c_num)
    check(f"    eps>eps_c from x0=0.2 diverges", not np.isfinite(out))

print()
print("Non-concave psi: rho(x) = x^0.5 + 0.02 sin(6 pi x), i_c = 1")
rr = rho_rippled
xs = np.linspace(1e-6, 1 - 1e-6, 2_000_001)
drho = np.diff(rr(xs))
check("  rho strictly increasing on (0,1)", bool((drho > 0).all()),
      f"min diff = {drho.min():.3e}")
check("  rho(1) = 1", abs(rr(1.0) - 1.0) < 1e-12, f"{rr(1.0):.12f}")
v = psi(xs, rr)
e_c_num = v.max()
print(f"  eps_c = {e_c_num:.8f}")
counts = {}
for frac in np.linspace(0.05, 0.99, 40):
    counts[len(fixed_points(rr, frac * e_c_num, n=2_000_001))] = \
        counts.get(len(fixed_points(rr, frac * e_c_num, n=2_000_001)), 0) + 1
print(f"  fixed-point counts over 40 drive values: {counts}")
check("  more than two fixed points occur for some eps",
      any(k > 2 for k in counts), f"counts observed: {sorted(counts)}")

# ---------------------------------------------------------------------------
section("E8. Proposition B.0': drive does not alter the supercritical rate")
# ---------------------------------------------------------------------------

a = 0.5
for eps in [0.0, 0.1, 1.0, 10.0]:
    x = 1.5
    prev = np.log(x)
    ratios = []
    for _ in range(12):
        x = x ** (1.0 + a) + eps
        cur = np.log(x)
        ratios.append(cur / prev)
        prev = cur
    check(f"  eps={eps}: ln-ratio -> 1+a = {1.0 + a}",
          abs(ratios[-1] - (1.0 + a)) < 1e-6, f"final = {ratios[-1]:.10f}")

print()
print("Undriven orbit is a lower bound for the driven orbit:")
xu, xd = 1.5, 1.5
ok = True
for _ in range(10):
    xu = xu ** 1.5
    xd = xd ** 1.5 + 0.1
    ok = ok and xd >= xu
check("  driven >= undriven at every step", ok)

# ---------------------------------------------------------------------------
section("SUMMARY")
# ---------------------------------------------------------------------------

if failures:
    print(f"{len(failures)} check(s) FAILED:")
    for f in failures:
        print(f"  - {f}")
    # Exit non-zero. Without this the script prints the word FAILED and returns
    # success, so nothing downstream can act on it. A negative control found
    # this pattern in six scripts at once.
    sys.exit(1)
else:
    print("All checks passed.")
    sys.exit(0)
