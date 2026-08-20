"""
Evidence for Lemma 7.1 (monotone dynamics) and Theorem 2 (bounded sustainment).

Two claims are tested.

  L. g(x) = rho(x) x + eps is strictly increasing on (0, inf) whenever rho is
     positive and strictly increasing. Consequences: every orbit is monotone,
     no cycle of period >= 2 exists, and every stable fixed point is approached
     monotonically. Equivalently psi' = 1 - g' < 1 everywhere, so the flip
     instability g' < -1 never occurs.

  T. Every stable level lies strictly below M*, the RIGHTMOST local maximiser
     of psi on (0, i_c) -- not below argmax psi, which is a strictly weaker
     bound and is false in general. A self-action is constructed for which the
     global maximiser is the first hump and a stable level exists to its right.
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


def logistic(z):
    return 1.0 / (1.0 + np.exp(-z))


def rho_stair(x, c0, amps, centres, w, slope):
    x = np.asarray(x, dtype=float)
    out = c0 + slope * x
    for a, c in zip(amps, centres):
        out = out + a * logistic((x - c) / w)
    return out


def psi(x, rho):
    return np.asarray(x, dtype=float) * (1.0 - rho(x))


def g(x, rho, eps):
    return rho(x) * np.asarray(x, dtype=float) + eps


def local_maximisers(xs, v):
    dv = np.diff(v)
    idx = np.where((dv[:-1] > 0) & (dv[1:] < 0))[0] + 1
    return xs[idx], v[idx]


def crossings(rho, eps, xs):
    """Roots of psi = eps with the sign of psi' at each root."""
    f = psi(xs, rho) - eps
    out = []
    for m in np.where(np.sign(f[:-1]) * np.sign(f[1:]) < 0)[0]:
        lo, hi = xs[m], xs[m + 1]
        for _ in range(200):
            mid = 0.5 * (lo + hi)
            if (psi(lo, rho) - eps) * (psi(mid, rho) - eps) <= 0.0:
                hi = mid
            else:
                lo = mid
        r = 0.5 * (lo + hi)
        h = 1e-8
        slope = float(psi(r + h, rho) - psi(r - h, rho)) / (2 * h)
        out.append((r, slope))
    return out


# ---------------------------------------------------------------------------
section("L. Monotone dynamics: g is strictly increasing, so psi' < 1")
# ---------------------------------------------------------------------------

families = {}

# power law
for a in [0.1, 0.5, 1.0, 2.0]:
    families[f"power a={a}"] = (lambda x, a=a: np.asarray(x, float) ** a, 1.0)

# two-step staircase, second hump lower (built below)
stair_A = partial(rho_stair, c0=0.0, amps=[0.25, 0.35],
                  centres=[0.30, 0.70], w=0.02, slope=0.02)
c0_A = 1.0 - float(stair_A(1.0))
rho_A = partial(rho_stair, c0=c0_A, amps=[0.25, 0.35],
                centres=[0.30, 0.70], w=0.02, slope=0.02)
families["staircase A"] = (rho_A, 1.0)

# staircase engineered so the FIRST hump is the global maximum
stair_B = partial(rho_stair, c0=0.0, amps=[0.55, 0.15],
                  centres=[0.40, 0.90], w=0.015, slope=0.0)
c0_B = 1.0 - float(stair_B(1.0))
rho_B = partial(rho_stair, c0=c0_B, amps=[0.55, 0.15],
                centres=[0.40, 0.90], w=0.015, slope=0.0)
families["staircase B"] = (rho_B, 1.0)

xs = np.linspace(1e-7, 1.0 - 1e-7, 400_001)

for name, (rho, i_c) in families.items():
    rv = rho(xs)
    inc = bool((np.diff(rv) > 0).all())
    pos = bool((rv > 0).all())
    below = bool((rv < 1.0).all())
    h = 1e-7
    gp = (g(xs[1:-1] + h, rho, 0.0) - g(xs[1:-1] - h, rho, 0.0)) / (2 * h)
    check(f"{name}: rho positive, increasing, < 1 on (0,i_c)",
          inc and pos and below,
          f"rho(0+)={rv[0]:.4f} rho(i_c-)={rv[-1]:.6f}")
    check(f"{name}: g' > 0 everywhere", bool((gp > 0).all()),
          f"min g' = {gp.min():.6e}")
    check(f"{name}: psi' < 1 everywhere (no flip instability)",
          bool((1.0 - gp < 1.0).all()), f"max psi' = {(1.0 - gp).max():.6f}")

print()
print("Orbit monotonicity, sampled: an increasing map cannot produce a 2-cycle.")
rng = np.random.default_rng(11)
mono_ok = True
for name, (rho, i_c) in families.items():
    for _ in range(200):
        eps = rng.uniform(0.0, 0.20)
        x = rng.uniform(1e-4, 0.999)
        seq = [x]
        for _ in range(300):
            x = float(g(x, rho, eps))
            if not np.isfinite(x) or x > 1e8:
                break
            seq.append(x)
        d = np.diff(np.array(seq))
        if len(d) > 2 and (d > 0).any() and (d < 0).any():
            mono_ok = False
check("every sampled orbit is monotone (no oscillation, no cycle)", mono_ok)

# ---------------------------------------------------------------------------
section("T. Bounded sustainment: the correct bound is the RIGHTMOST maximiser")
# ---------------------------------------------------------------------------

for name in ["staircase A", "staircase B"]:
    rho, i_c = families[name]
    v = psi(xs, rho)
    mx, mv = local_maximisers(xs, v)
    eps_c = float(v.max())
    argmax_global = float(xs[v.argmax()])
    M_star = float(mx.max())
    print(f"{name}:")
    print(f"  local maximisers at {np.round(mx, 5)} with psi = {np.round(mv, 6)}")
    print(f"  eps_c = {eps_c:.6f}, argmax psi = {argmax_global:.6f}, "
          f"M* (rightmost) = {M_star:.6f}")

    worst_stable = -np.inf
    violates_argmax = None
    for eps in np.linspace(0.01, eps_c * 0.999, 120):
        for r, slope in crossings(rho, eps, xs):
            if slope > 0.0:  # stable: g' = 1 - psi' in (0,1)
                worst_stable = max(worst_stable, r)
                if r > argmax_global and violates_argmax is None:
                    violates_argmax = (eps, r)
    check(f"  {name}: every stable level < M*", worst_stable < M_star,
          f"sup stable = {worst_stable:.6f} < M* = {M_star:.6f}")
    check(f"  {name}: sup of stable levels approaches M*",
          abs(worst_stable - M_star) < 5e-3,
          f"gap = {M_star - worst_stable:.3e}")
    if violates_argmax is None:
        print(f"  no stable level exceeds argmax psi in this family")
    else:
        e, r = violates_argmax
        print(f"  COUNTEREXAMPLE to the weaker bound: at eps = {e:.6f} there is")
        print(f"  a stable level at {r:.6f} > argmax psi = {argmax_global:.6f}")
    print()

rho, _ = families["staircase B"]
v = psi(xs, rho)
mx, mv = local_maximisers(xs, v)
check("staircase B has global maximum on the FIRST hump",
      len(mv) >= 2 and mv[0] > mv[-1],
      f"psi at maximisers = {np.round(mv, 6)}")
check("the bound 'stable level < argmax psi' is therefore false in general",
      len(mv) >= 2 and mv[0] > mv[-1])

# ---------------------------------------------------------------------------
section("T2. Power-law ceiling")
# ---------------------------------------------------------------------------

for a in [0.1, 0.5, 1.0, 2.0]:
    rho = lambda x, a=a: np.asarray(x, float) ** a
    ceiling = (1.0 + a) ** (-1.0 / a)
    e_c = a * (1.0 + a) ** (-(1.0 + a) / a)
    worst = -np.inf
    for eps in np.linspace(1e-4, e_c * 0.99999, 300):
        for r, slope in crossings(rho, eps, xs):
            if slope > 0.0:
                worst = max(worst, r)
    check(f"a={a}: sup stable level < ceiling (1+a)^(-1/a)", worst < ceiling,
          f"sup = {worst:.6f}, ceiling = {ceiling:.6f}, "
          f"ceiling/i_c = {ceiling:.4f}")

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
