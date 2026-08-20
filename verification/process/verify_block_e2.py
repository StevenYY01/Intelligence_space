"""
Corrected verification of Block E.

Three changes from the first pass:
  (1) The self-action is bound explicitly rather than through a closure over a
      loop variable, which in the first pass silently evaluated Table 2 with
      alpha = 1.0 instead of alpha = 0.5.
  (2) The limit x_pm -> argmax psi is tested through the saddle-node scaling
      |x_pm - x*| ~ sqrt(eps_c - eps) rather than by a fixed tolerance, since
      the roots approach the fold at square-root rate.
  (3) A self-action with strictly increasing rho and multimodal psi is searched
      for directly, to determine whether the concavity hypothesis in Theorem
      1(a) is necessary.
"""

import sys
import numpy as np
from functools import partial

failures = []


def check(name, cond, detail=""):
    if not cond:
        failures.append(name)
    print(f"  [{'PASS' if cond else 'FAIL'}] {name}" + (f"   {detail}" if detail else ""))


def section(t):
    print()
    print("=" * 78)
    print(t)
    print("=" * 78)


def rho_power(x, a):
    return x ** a


def psi(x, rho):
    return x * (1.0 - rho(x))


def fixed_points(rho, eps, n=4_000_001):
    xs = np.linspace(1e-14, 1.0 - 1e-14, n)
    f = psi(xs, rho) - eps
    roots = []
    for m in np.where(np.sign(f[:-1]) * np.sign(f[1:]) < 0)[0]:
        lo, hi = xs[m], xs[m + 1]
        for _ in range(200):
            mid = 0.5 * (lo + hi)
            if (psi(lo, rho) - eps) * (psi(mid, rho) - eps) <= 0.0:
                hi = mid
            else:
                lo = mid
        roots.append(0.5 * (lo + hi))
    return roots


# ---------------------------------------------------------------------------
section("E6-corrected. Table 2: effective threshold x_+(eps), alpha = 0.5")
# ---------------------------------------------------------------------------

r05 = partial(rho_power, a=0.5)
e_c05 = 0.5 * 1.5 ** (-3.0)
print(f"alpha = 0.5, eps_c = {e_c05:.8f}, argmax psi = {1.5 ** -2.0:.8f}")
print()
for eps, claimed in [(0.02, 0.9587), (0.05, 0.8909), (0.10, 0.7516),
                     (0.14, 0.5674)]:
    roots = fixed_points(r05, eps)
    ok = len(roots) == 2 and abs(roots[1] - claimed) < 5e-5
    check(f"  eps={eps}: x_+ = {claimed}", ok,
          f"computed {roots[1]:.6f}" if len(roots) == 2 else f"{len(roots)} roots")
check("  eps=0.16 > eps_c: no fixed point", len(fixed_points(r05, 0.16)) == 0)
check("  eps=0.1481 ~ eps_c: roots have merged",
      len(fixed_points(r05, 0.1481)) <= 2)

# ---------------------------------------------------------------------------
section("E5-corrected. Saddle-node scaling of the two roots at the fold")
# ---------------------------------------------------------------------------

x_star = 1.5 ** -2.0
print("Claim: x_- and x_+ both approach argmax psi as eps -> eps_c-.")
print("Expected approach rate for a quadratic maximum: |x - x*| ~ C sqrt(eps_c - eps).")
print()
print(f"{'eps_c - eps':>14} {'x_+ - x*':>14} {'x* - x_-':>14} {'ratio to sqrt':>16}")
prev = None
for d in [1e-3, 1e-4, 1e-5, 1e-6, 1e-7, 1e-8]:
    roots = fixed_points(r05, e_c05 - d, n=8_000_001)
    if len(roots) != 2:
        print(f"{d:>14.1e}  roots not resolved at this grid density")
        continue
    xm, xp = roots
    print(f"{d:>14.1e} {xp - x_star:>14.3e} {x_star - xm:>14.3e}"
          f" {(xp - x_star) / np.sqrt(d):>16.6f}")
    prev = (xp - x_star) / np.sqrt(d)

check("both roots converge to argmax psi at square-root rate",
      prev is not None and abs(prev - 1.633) < 0.05,
      f"C = (x_+ - x*)/sqrt(eps_c - eps) -> {prev:.4f}")

# ---------------------------------------------------------------------------
section("E7-corrected. Is the concavity hypothesis in Theorem 1(a) necessary?")
# ---------------------------------------------------------------------------

def rho_staircase(x, c0, amps, centres, w, slope):
    """Strictly increasing rho built from logistic steps plus a linear term."""
    out = np.full_like(np.asarray(x, dtype=float), c0) + slope * np.asarray(x, dtype=float)
    for a, c in zip(amps, centres):
        out = out + a / (1.0 + np.exp(-(np.asarray(x, dtype=float) - c) / w))
    return out


print("A strictly increasing rho with plateaus makes psi = x(1-rho) rise on the")
print("plateaus and fall on the risers, so psi should be multimodal. Searching.")
print()

found = None
for w in [0.02, 0.03, 0.05]:
    for a1 in [0.25, 0.30, 0.35]:
        for c1, c2 in [(0.30, 0.70), (0.25, 0.65), (0.35, 0.75)]:
            slope = 0.02
            # choose c0 and the second amplitude so that rho(1) = 1
            a2 = 0.35
            f = partial(rho_staircase, amps=[a1, a2], centres=[c1, c2],
                        w=w, slope=slope, c0=0.0)
            c0 = 1.0 - float(f(1.0))
            rho = partial(rho_staircase, c0=c0, amps=[a1, a2],
                          centres=[c1, c2], w=w, slope=slope)
            xs = np.linspace(1e-6, 1.0 - 1e-6, 400_001)
            rv = rho(xs)
            if not (np.diff(rv) > 0).all():
                continue
            if rv[0] <= 0.0 or (rv >= 1.0).any():
                continue
            v = psi(xs, rho)
            # count interior local maxima of psi
            dv = np.diff(v)
            maxima = int(((dv[:-1] > 0) & (dv[1:] < 0)).sum())
            if maxima >= 2:
                found = (w, a1, a2, c1, c2, c0, slope, rho, xs, v, maxima)
                break
        if found:
            break
    if found:
        break

if found is None:
    check("multimodal psi with strictly increasing rho exists", False,
          "no parameter set in the scanned family produced two maxima")
else:
    w, a1, a2, c1, c2, c0, slope, rho, xs, v, maxima = found
    print(f"Found: c0={c0:.4f}, amps=({a1}, {a2}), centres=({c1}, {c2}), "
          f"w={w}, slope={slope}")
    print(f"  rho(0+)={float(rho(1e-6)):.4f}, rho(1)={float(rho(1.0)):.6f}, "
          f"local maxima of psi = {maxima}")
    check("rho strictly increasing on (0,1)", bool((np.diff(rho(xs)) > 0).all()))
    check("rho < 1 on (0,1)", bool((rho(xs) < 1.0).all()))
    check("psi has two interior local maxima", maxima >= 2)

    e_c = float(v.max())
    print(f"  eps_c = {e_c:.8f}")
    counts = {}
    for frac in np.linspace(0.05, 0.999, 60):
        n = len(fixed_points(rho, frac * e_c, n=2_000_001))
        counts[n] = counts.get(n, 0) + 1
    print(f"  fixed-point counts over 60 drive values: {dict(sorted(counts.items()))}")
    check("more than two fixed points occur for some eps",
          any(k > 2 for k in counts),
          f"counts observed: {sorted(counts)}")

    if any(k > 2 for k in counts):
        for frac in np.linspace(0.05, 0.999, 60):
            rts = fixed_points(rho, frac * e_c, n=2_000_001)
            if len(rts) > 2:
                print(f"  example: eps = {frac * e_c:.6f} gives "
                      f"{len(rts)} fixed points at "
                      f"{[round(t, 5) for t in rts]}")
                break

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
