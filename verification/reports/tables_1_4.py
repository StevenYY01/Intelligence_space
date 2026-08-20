"""
REPORT ONLY. This script prints and does not assert. It cannot fail and its exit status carries no information. Do not use it as a check.

Stage 1.4: regeneration of the Section 10.3 tables.

Baseline reproduction first. v4.53 Eq (26) is, in the power-law model with
i_c = 1 and a reference held at the critical point,

    tau = ln[ ln M / ln(1 + e0) ] / ln(1 + alpha),

which follows from ||i_n|| = (1 + e0)^((1+alpha)^n). The implementation below
iterates the orbit directly and must reproduce the published figures before any
parameter is varied.

With an exogenous drive the reference can no longer be i_c, which is not a
fixed point of the driven map. The natural reference is x_+(eps), the unstable
fixed point of Theorem 1, which is stationary. At eps = 0 it coincides with
i_c, so the driven tables reduce to the published ones.
"""

import numpy as np


def section(t):
    print()
    print("=" * 78)
    print(t)
    print("=" * 78)


def psi(x, a):
    return x - x ** (1.0 + a)


def eps_c(a):
    return a * (1.0 + a) ** (-(1.0 + a) / a)


def x_plus(a, eps, n=2_000_001):
    """Unstable fixed point of x -> x^(1+a) + eps in (0,1); i_c = 1 at eps = 0."""
    if eps == 0.0:
        return 1.0
    xs = np.linspace(1e-12, 1.0 - 1e-12, n)
    f = psi(xs, a) - eps
    idx = np.where(np.sign(f[:-1]) * np.sign(f[1:]) < 0)[0]
    if len(idx) == 0:
        return np.nan
    m = idx[-1]
    lo, hi = xs[m], xs[m + 1]
    for _ in range(200):
        mid = 0.5 * (lo + hi)
        if (psi(lo, a) - eps) * (psi(mid, a) - eps) <= 0.0:
            hi = mid
        else:
            lo = mid
    return 0.5 * (lo + hi)


def tau_separation(a, e0, M, eps=0.0, nmax=100000):
    """Steps for the orbit to reach a factor M above the stationary reference."""
    ref = x_plus(a, eps)
    if not np.isfinite(ref):
        return np.nan
    x = ref * (1.0 + e0)
    for n in range(nmax):
        if x / ref >= M:
            return n
        x = x ** (1.0 + a) + eps
        if not np.isfinite(x):
            return np.nan
    return np.nan


def n_star_a(a, e0, theta, beta, aH, eps=0.0, nmax=100000):
    """Alignment window, regime III.3a (power law)."""
    ref = x_plus(a, eps)
    x = ref * (1.0 + e0)
    for n in range(nmax):
        if (aH / x) ** beta < theta:
            return n
        x = x ** (1.0 + a) + eps
        if not np.isfinite(x):
            return np.nan
    return np.nan


def n_star_b(lmax, e0, theta, beta, aH, nmax=100000):
    """Alignment window, regime III.3b: rho(x) = exp(lmax (1 - 2/(1+x)))."""
    x = 1.0 + e0
    for n in range(nmax):
        if (aH / x) ** beta < theta:
            return n
        x = x * np.exp(lmax * (1.0 - 2.0 / (1.0 + x)))
        if not np.isfinite(x):
            return np.nan
    return np.nan


# ---------------------------------------------------------------------------
section("A0. Baseline reproduction of the v4.53 separation-time table")
# ---------------------------------------------------------------------------

published = {
    (0.1, 0.1): (33.4, 44.9, 52.2),
    (0.5, 0.01): (13.4, 16.1, 17.8),
    (0.5, 0.1): (7.9, 10.6, 12.3),
    (0.5, 0.5): (4.3, 7.0, 8.7),
    (1.0, 0.1): (4.6, 6.2, 7.2),
}
print("Closed form tau = ln[ln M / ln(1+e0)] / ln(1+alpha), against the paper:")
print(f"{'alpha':>6} {'e0':>6} {'M=10':>16} {'M=1e3':>16} {'M=1e6':>16}")
for (a, e0), pub in published.items():
    row = []
    for M in [10.0, 1e3, 1e6]:
        cf = np.log(np.log(M) / np.log(1 + e0)) / np.log(1 + a)
        row.append(cf)
    print(f"{a:>6.1f} {e0:>6.2f}" + "".join(
        f"  {c:>7.2f} (pub {p:>5.1f})" for c, p in zip(row, pub)))

print()
print("The published values are the closed form, not the integer step count.")
print("Integer steps from the iterated orbit (what a system actually takes):")
print(f"{'alpha':>6} {'e0':>6} {'M=10':>8} {'M=1e3':>8} {'M=1e6':>8}")
for (a, e0) in published:
    print(f"{a:>6.1f} {e0:>6.2f}"
          + "".join(f" {tau_separation(a, e0, M):>8.0f}" for M in [10.0, 1e3, 1e6]))

# ---------------------------------------------------------------------------
section("A1. Separation time with an exogenous drive (integer steps)")
# ---------------------------------------------------------------------------

for a in [0.1, 0.5, 1.0]:
    ec = eps_c(a)
    print(f"alpha = {a},  eps_c = {ec:.6f}")
    print(f"{'eps':>10} {'x_+(eps)':>10} {'e0':>6} {'M=10':>8} {'M=1e3':>8} {'M=1e6':>8}")
    for eps in [0.0, 0.25 * ec, 0.75 * ec]:
        xp = x_plus(a, eps)
        for e0 in [0.01, 0.1, 0.5]:
            print(f"{eps:>10.5f} {xp:>10.6f} {e0:>6.2f}"
                  + "".join(f" {tau_separation(a, e0, M, eps):>8.0f}"
                            for M in [10.0, 1e3, 1e6]))
    print()

# ---------------------------------------------------------------------------
section("B0. Baseline reproduction of the v4.53 alignment-window table")
# ---------------------------------------------------------------------------

beta, theta, aH = 0.5, 0.3, 0.9
pub_w = {0.1: (58, 34, 19), 0.5: (14, 8, 5), 1.0: (8, 5, 3)}
print(f"beta = {beta}, theta = {theta}, ||i_H|| = {aH}")
print(f"{'alpha':>6} {'e0=0.01':>18} {'e0=0.1':>18} {'e0=0.5':>18}")
for a, pub in pub_w.items():
    cells = []
    for e0, p in zip([0.01, 0.1, 0.5], pub):
        n = n_star_a(a, e0, theta, beta, aH)
        cells.append(f"{n:>6.0f} (pub {p:>3d})")
    print(f"{a:>6.1f}" + "".join(f" {c:>18}" for c in cells))

# ---------------------------------------------------------------------------
section("B1. Alignment window with drive, both regimes")
# ---------------------------------------------------------------------------

print("Regime III.3a. ||i_H|| held at 0.9 (as published), then at x_-(eps).")
print()
for a in [0.1, 0.5, 1.0]:
    ec = eps_c(a)
    print(f"alpha = {a}, eps_c = {ec:.6f}")
    print(f"{'eps':>10} {'e0=0.01':>10} {'e0=0.1':>10} {'e0=0.5':>10}")
    for eps in [0.0, 0.25 * ec, 0.75 * ec]:
        print(f"{eps:>10.5f}" + "".join(
            f" {n_star_a(a, e0, theta, beta, aH, eps):>10.0f}"
            for e0 in [0.01, 0.1, 0.5]))
    print()

print("Regime III.3b, lambda_max as shown, eps = 0:")
print(f"{'lambda_max':>12} {'e0=0.01':>10} {'e0=0.1':>10} {'e0=0.5':>10}")
for lmax in [np.log(1.5), np.log(2.0), np.log(4.0)]:
    print(f"{lmax:>12.6f}" + "".join(
        f" {n_star_b(lmax, e0, theta, beta, aH):>10.0f}"
        for e0 in [0.01, 0.1, 0.5]))

print()
print("Same, at a demanding comprehensibility threshold theta = 1e-6:")
print(f"{'regime':>14} {'e0=0.01':>10} {'e0=0.1':>10} {'e0=0.5':>10}")
for a in [0.5]:
    print(f"{'III.3a a=0.5':>14}" + "".join(
        f" {n_star_a(a, e0, 1e-6, beta, aH):>10.0f}" for e0 in [0.01, 0.1, 0.5]))
for lmax in [np.log(2.0)]:
    print(f"{'III.3b ln2':>14}" + "".join(
        f" {n_star_b(lmax, e0, 1e-6, beta, aH):>10.0f}" for e0 in [0.01, 0.1, 0.5]))

# ---------------------------------------------------------------------------
section("C. Derived supercritical excess for an investment-driven crossing")
# ---------------------------------------------------------------------------

print("From Stage 1.2: the crossing excess is determined, not chosen.")
print(f"{'alpha':>7} {'eps_c':>10} {'e0 derived':>12} {'window at that e0':>20}")
for a in [0.1, 0.5, 1.0, 2.0]:
    ec = eps_c(a)
    eps = ec * 1.001
    x = 1e-3
    for _ in range(200000):
        x = x ** (1.0 + a) + eps
        if x > 1.0:
            break
    e0 = x - 1.0
    w = n_star_a(a, e0, theta, beta, aH)
    print(f"{a:>7.1f} {ec:>10.6f} {e0:>12.6f} {w:>20.0f}")
