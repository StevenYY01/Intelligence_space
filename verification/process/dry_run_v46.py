"""
Dry run for the v4.53 -> v4.6 revision plan of the intelligence space framework.

Four independent checks:
  1. Driven recursion (Stage 0, option B): fixed-point structure of
     x_{n+1} = x^{1+a} + eps in the power-law model, where the critical
     threshold is i_c = 1.
  2. Supercritical robustness: whether a bounded exogenous term perturbs
     the super-exponential conclusion of Proposition B.0.
  3. Appendix F.1: the spherical-cap argument for Proposition 8.2.
  4. Appendix E: sharp quasi-triangle constant K for the metric of Eq (4).

All numbers are computed, not asserted. No empirical data is used; every
quantity below is a property of the stated model.
"""

import numpy as np


def section(title):
    print()
    print("=" * 78)
    print(title)
    print("=" * 78)


# ---------------------------------------------------------------------------
# 1. Driven recursion: x_{n+1} = x^{1+a} + eps, critical threshold i_c = 1
# ---------------------------------------------------------------------------

def phi(x, a):
    """Displacement of the undriven map from the identity: x - x^(1+a)."""
    return x - x ** (1.0 + a)


def eps_critical(a):
    """
    Largest exogenous drive admitting a fixed point in (0, 1).

    Fixed points solve x = x^(1+a) + eps, i.e. phi(x) = eps.
    phi attains its maximum on (0,1) at x* = (1+a)^(-1/a).
    """
    x_star = (1.0 + a) ** (-1.0 / a)
    return x_star, phi(x_star, a)


def fixed_points(a, eps, grid=2_000_001):
    """Locate all roots of phi(x) = eps on (0, 1) by sign change plus bisection."""
    xs = np.linspace(1e-12, 1.0, grid)
    f = phi(xs, a) - eps
    roots = []
    sign_change = np.where(np.sign(f[:-1]) * np.sign(f[1:]) < 0)[0]
    for idx in sign_change:
        lo, hi = xs[idx], xs[idx + 1]
        for _ in range(200):
            mid = 0.5 * (lo + hi)
            if (phi(lo, a) - eps) * (phi(mid, a) - eps) <= 0.0:
                hi = mid
            else:
                lo = mid
        roots.append(0.5 * (lo + hi))
    return roots


def multiplier(x, a):
    """Derivative of the driven map; |g'| < 1 means the fixed point is stable."""
    return (1.0 + a) * x ** a


def orbit(x0, a, eps, steps, cap=1e12):
    x = x0
    for _ in range(steps):
        x = x ** (1.0 + a) + eps
        if x > cap or not np.isfinite(x):
            return np.inf
    return x


section("1. Driven recursion: fixed-point structure below the threshold")

print("Model: x_{n+1} = x^(1+a) + eps.  Undriven critical threshold i_c = 1.")
print("Plan claimed a stable subcritical fixed point at eps/(1-rho).")
print("That formula assumes constant rho; here rho(x) = x^a. Recomputing.")
print()

for a in [0.1, 0.5, 1.0]:
    x_star, e_c = eps_critical(a)
    print(f"alpha = {a}")
    print(f"  argmax of phi on (0,1):      x* = {x_star:.6f}")
    print(f"  maximal admissible drive:  eps_c = {e_c:.6f}")
    for eps in [0.25 * e_c, 0.75 * e_c, 1.05 * e_c]:
        roots = fixed_points(a, eps)
        tag = "eps < eps_c" if eps < e_c else "eps > eps_c"
        if roots:
            desc = ", ".join(
                f"x={r:.6f} (|g'|={multiplier(r, a):.4f},"
                f" {'stable' if multiplier(r, a) < 1 else 'unstable'})"
                for r in roots
            )
        else:
            desc = "no fixed point in (0,1)"
        print(f"  eps = {eps:.6f} [{tag}]: {desc}")
    print()

section("1b. Consequence: does a subcritical state escape to supercritical?")

a = 0.5
x_star, e_c = eps_critical(a)
print(f"alpha = {a}, eps_c = {e_c:.6f}, undriven threshold i_c = 1.0")
print()
print("Starting from x0 = 0.20 (well below i_c) and iterating 400 steps:")
for eps in [0.05, 0.10, 0.14, 0.1481, 0.16, 0.30]:
    end = orbit(0.20, a, eps, 400)
    roots = fixed_points(a, eps)
    limit = f"{end:.6f}" if np.isfinite(end) else "diverges"
    upper = f"{roots[-1]:.6f}" if len(roots) == 2 else "none"
    print(f"  eps = {eps:.4f}:  limit = {limit:>10s}   unstable fixed point = {upper}")

print()
print("Effective threshold as a function of the drive (alpha = 0.5):")
for eps in [0.0, 0.02, 0.05, 0.10, 0.14]:
    roots = fixed_points(a, eps)
    if len(roots) == 2:
        print(f"  eps = {eps:.3f}:  effective threshold = {roots[-1]:.6f}"
              f"  (undriven i_c = 1.0)")
    else:
        print(f"  eps = {eps:.3f}:  no interior threshold; all orbits escape")


# ---------------------------------------------------------------------------
# 2. Supercritical robustness
# ---------------------------------------------------------------------------

section("2. Supercritical robustness of Proposition B.0 under bounded drive")

a = 0.5
x0 = 1.5
print(f"alpha = {a}, x0 = {x0} (supercritical). Comparing eps = 0 with eps > 0.")
print()
print(f"{'n':>3} {'undriven':>18} {'eps=0.10':>18} {'ratio':>12}")
xu, xd = x0, x0
for n in range(1, 9):
    xu = xu ** (1.0 + a)
    xd = xd ** (1.0 + a) + 0.10
    print(f"{n:>3} {xu:>18.6e} {xd:>18.6e} {xd / xu:>12.6f}")
print()
print("Per-step log-growth ratio ln(x_{n+1})/ln(x_n) (double-exponential => 1+a):")
xd = x0
prev = np.log(xd)
for n in range(1, 9):
    xd = xd ** (1.0 + a) + 0.10
    cur = np.log(xd)
    print(f"  n = {n}: {cur / prev:.8f}   (target 1+alpha = {1.0 + a})")
    prev = cur


# ---------------------------------------------------------------------------
# 3. Appendix F.1: the spherical-cap argument
# ---------------------------------------------------------------------------

section("3. Appendix F.1 / Proposition 8.2: gradient alignment of random steps")

rng = np.random.default_rng(20260814)
n_samples = 400_000

print("Paper claims E[cos(angle)] = O(1/d) and that expected improvement is")
print("non-positive for large d. Measuring both against the exact values.")
print()
print(f"{'d':>6} {'E[cos]':>14} {'E|cos|':>14} {'sqrt(2/pi d)':>14} {'1/d':>12}")
for d in [10, 100, 1_000, 10_000]:
    v = rng.standard_normal((n_samples, d))
    v /= np.linalg.norm(v, axis=1, keepdims=True)
    cos = v[:, 0]  # inner product with a fixed unit direction
    print(f"{d:>6} {cos.mean():>14.6e} {np.abs(cos).mean():>14.6e}"
          f" {np.sqrt(2.0 / (np.pi * d)):>14.6e} {1.0 / d:>12.6e}")

print()
print("With selection (accept the step only if it improves): (1+1)-ES on")
print("P(theta) = -||theta||^2, sigma = 0.01, expected improvement per trial.")
print()
print(f"{'d':>6} {'E[improvement]':>18} {'positive?':>12} {'scaled by sqrt(d)':>20}")
for d in [10, 100, 1_000, 10_000]:
    theta = np.zeros(d)
    theta[0] = 1.0
    sigma = 0.01
    trials = 200_000
    u = rng.standard_normal((trials, d))
    u /= np.linalg.norm(u, axis=1, keepdims=True)
    cand = theta + sigma * u
    base = -np.dot(theta, theta)
    vals = -np.einsum("ij,ij->i", cand, cand)
    gain = np.maximum(vals - base, 0.0).mean()
    print(f"{d:>6} {gain:>18.6e} {str(gain > 0.0):>12} {gain * np.sqrt(d):>20.6e}")


# ---------------------------------------------------------------------------
# 4. Appendix E: sharp quasi-triangle constant
# ---------------------------------------------------------------------------

section("4. Appendix E: sharp quasi-triangle constant for Eq (4)")


def d_quasi(x, y, eta):
    """d(x|y) = ||x|| * ||x-y|| / (||x||+||y||) + eta * max(0, ||y||-||x||)."""
    return x * abs(x - y) / (x + y) + eta * max(0.0, y - x)


print("Checking the counterexample printed in Appendix E:")
i, j, k, eta = 0.5, 1.0, 0.1, 1.0
dik = d_quasi(i, k, eta)
dij = d_quasi(i, j, eta)
djk = d_quasi(j, k, eta)
print(f"  i={i}, j={j}, k={k}, eta={eta}")
print(f"  d(i|k) = {dik:.6f}   (paper states 0.583)")
print(f"  d(i|j) = {dij:.6f}, d(j|k) = {djk:.6f}, sum = {dij + djk:.6f}")
print(f"  required K = d(i|k)/(d(i|j)+d(j|k)) = {dik / (dij + djk):.6f}")
print(f"  1 + eta = {1.0 + eta:.6f}  -> inequality with K=1+eta "
      f"{'HOLDS' if dik <= (1.0 + eta) * (dij + djk) else 'FAILS'}")
print()
print("Note: at eta = 1.0 the constants 1+eta and 2 coincide, so this")
print("configuration cannot separate the two claims in principle.")
print()

print("Searching for the sharp constant K(eta) = sup d(i|k)/(d(i|j)+d(j|k)):")
print()
print(f"{'eta':>8} {'sup ratio':>14} {'1+eta':>10} {'argmax (i, j, k)':>34}")
grid = np.concatenate([np.logspace(-4, 2, 240), np.linspace(1e-4, 20.0, 240)])
for eta in [0.1, 0.5, 1.0, 2.0, 5.0]:
    best, arg = 0.0, None
    for i in grid:
        for k in grid:
            dik = d_quasi(i, k, eta)
            if dik <= 0.0:
                continue
            worst = np.inf
            worst_j = None
            for j in grid:
                s = d_quasi(i, j, eta) + d_quasi(j, k, eta)
                if s < worst:
                    worst, worst_j = s, j
            if worst > 0.0 and dik / worst > best:
                best, arg = dik / worst, (i, worst_j, k)
    print(f"{eta:>8.2f} {best:>14.6f} {1.0 + eta:>10.2f}"
          f" {str(tuple(round(v, 5) for v in arg)):>34}")

print()
print("Dry run complete.")
