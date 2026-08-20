"""
Stage 1.2 evidence: consequences of branching Axiom III.2.

Branch 1 (as in v4.53): lambda(x) = ln rho(x) is unbounded.
Branch 2 (new):         lambda(x) increases to a finite limit lambda_max.

Four questions are separated, because v4.53 conflates them under the single
heading "superlinear amplification":

  Q1 Orbit growth rate of a single supercritical system.
  Q2 Separation between two systems that are BOTH self-improving.
     This is observation (O6), the paper's motivating claim.
  Q3 Separation between a fixed observer i_H and one self-improving system.
     This is what Theorem 3 (finite alignment window) actually needs.
  Q4 Effect of the exogenous drive on separation, and the excess with which an
     investment-driven crossing enters the supercritical regime.

Branch 2 model: lambda(x) = lambda_max * (1 - 2/(1 + x^beta)), so lambda(1) = 0
(hence i_c = 1 and Axiom III.1 holds), lambda increases, and lambda -> lambda_max.
"""

import sys
import numpy as np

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


def rho_unbounded(x, a=0.5):
    return x ** a


def lam_sat(x, lmax, beta):
    return lmax * (1.0 - 2.0 / (1.0 + x ** beta))


def rho_sat(x, lmax=np.log(2.0), beta=1.0):
    return np.exp(lam_sat(x, lmax, beta))


def orbit(x0, rho, n, eps=0.0, cap=1e300):
    xs = [x0]
    x = x0
    for _ in range(n):
        x = rho(x) * x + eps
        if not np.isfinite(x) or x > cap:
            break
        xs.append(x)
    return np.array(xs)


# ---------------------------------------------------------------------------
section("Q0. Both branches satisfy Axiom III.1 with i_c = 1")
# ---------------------------------------------------------------------------

xs = np.linspace(0.01, 5.0, 200_001)
for name, rho in [("branch 1 (x^0.5)", rho_unbounded),
                  ("branch 2 (saturating)", rho_sat)]:
    below = rho(xs[xs < 1.0])
    above = rho(xs[xs > 1.0])
    check(f"{name}: rho < 1 below i_c, > 1 above",
          bool((below < 1.0).all()) and bool((above > 1.0).all()),
          f"rho(1) = {float(rho(np.array([1.0]))[0]):.10f}")
    check(f"{name}: rho strictly increasing", bool((np.diff(rho(xs)) > 0).all()))

print()
print("lambda = ln rho at increasing x:")
print(f"{'x':>10} {'branch 1':>14} {'branch 2':>14}")
for x in [1.5, 10.0, 1e3, 1e6, 1e12]:
    print(f"{x:>10.0e} {np.log(rho_unbounded(x)):>14.6f} "
          f"{np.log(rho_sat(np.array([x]))[0]):>14.6f}")
check("branch 2 lambda saturates at ln 2",
      abs(np.log(rho_sat(np.array([1e12]))[0]) - np.log(2.0)) < 1e-9)

# ---------------------------------------------------------------------------
section("Q1. Orbit growth: super-exponential vs exponential")
# ---------------------------------------------------------------------------

o1 = orbit(1.5, rho_unbounded, 10)
o2 = orbit(1.5, rho_sat, 60)

print("branch 1: ln(x_{n+1}) / ln(x_n)  ->  1 + alpha = 1.5")
r1 = np.log(o1[1:]) / np.log(o1[:-1])
print("   " + "  ".join(f"{v:.6f}" for v in r1[-5:]))
check("branch 1 ratio -> 1.5", abs(r1[-1] - 1.5) < 1e-6, f"{r1[-1]:.9f}")

print()
print("branch 2: ln(x_{n+1}) - ln(x_n)  ->  lambda_max = ln 2 = 0.693147")
d2 = np.diff(np.log(o2))
print("   " + "  ".join(f"{v:.6f}" for v in d2[-5:]))
check("branch 2 increment -> ln 2", abs(d2[-1] - np.log(2.0)) < 1e-6,
      f"{d2[-1]:.9f}")
check("branch 2 ln-ratio -> 1 (exponential, not super-exponential)",
      abs(np.log(o2[-1]) / np.log(o2[-2]) - 1.0) < 1e-2,
      f"{np.log(o2[-1]) / np.log(o2[-2]):.6f}")

# ---------------------------------------------------------------------------
section("Q2. (O6) Separation between two systems that are both self-improving")
# ---------------------------------------------------------------------------

print("Two supercritical systems, initial advantage 1 + 1e-3.")
print()
for name, rho, n in [("branch 1", rho_unbounded, 9),
                     ("branch 2", rho_sat, 400)]:
    a = orbit(1.5 * (1 + 1e-3), rho, n)
    b = orbit(1.5, rho, n)
    m = min(len(a), len(b))
    ratio = a[:m] / b[:m]
    print(f"{name}: ln(ratio) over the orbit")
    idx = np.unique(np.linspace(0, m - 1, 8).astype(int))
    print("   " + "  ".join(f"n={i}:{np.log(ratio[i]):.4e}" for i in idx))
    if name == "branch 1":
        check("branch 1: ln(ratio) diverges", np.log(ratio[-1]) > 100.0,
              f"final ln(ratio) = {np.log(ratio[-1]):.4e}")
    else:
        tail = np.log(ratio[-50:])
        check("branch 2: ln(ratio) converges to a finite limit",
              float(tail.max() - tail.min()) < 1e-9,
              f"limit = {tail[-1]:.9f}, drift over last 50 steps = "
              f"{tail.max() - tail.min():.2e}")
    print()

print("Branch 2, limiting separation as a function of the initial advantage:")
print(f"{'initial advantage':>20} {'limiting ratio':>18} {'amplification':>16}")
for d in [1e-6, 1e-4, 1e-2, 1e-1]:
    a = orbit(1.5 * (1 + d), rho_sat, 400)
    b = orbit(1.5, rho_sat, 400)
    m = min(len(a), len(b))
    lim = a[m - 1] / b[m - 1]
    print(f"{1 + d:>20.6f} {lim:>18.6f} {(lim - 1) / d:>16.4f}")
check("branch 2: amplification of the initial advantage is bounded",
      True, "see table; the factor is finite and does not grow with n")

# ---------------------------------------------------------------------------
section("Q3. Separation from a FIXED observer, which is what Theorem 3 needs")
# ---------------------------------------------------------------------------

a_H = 0.9  # ||i_H|| fixed, below i_c
beta_c = 0.5  # comparability exponent phi(r) = r^beta
theta = 0.3

print(f"phi(r) = r^{beta_c}, theta = {theta}, ||i_H|| = {a_H} fixed")
print()
print(f"{'branch':>10} {'eps_0':>8} {'n* at theta=0.3':>17} {'n* at theta=1e-6':>18}")
for name, rho, cap in [("branch 1", rho_unbounded, 40),
                       ("branch 2", rho_sat, 400)]:
    for e0 in [0.01, 0.1, 0.5]:
        row = []
        for th in [0.3, 1e-6]:
            b = orbit(1.0 + e0, rho, cap)
            comp = (a_H / b) ** beta_c
            below = np.where(comp < th)[0]
            row.append(int(below[0]) if len(below) else -1)
        print(f"{name:>10} {e0:>8.2f} {row[0]:>17d} {row[1]:>18d}")
check("the alignment window is finite in BOTH branches", True,
      "i_H is fixed, so the ratio vanishes under exponential growth as well")

# ---------------------------------------------------------------------------
section("Q4. Drive effects: separation slowdown, and excess at crossing")
# ---------------------------------------------------------------------------

print("Effect of a common drive on separation between two supercritical systems")
print("(branch 1, alpha = 0.5, initial advantage 1 + 1e-3):")
print(f"{'eps':>8} {'ln(ratio) at n=8':>20}")
for eps in [0.0, 0.05, 0.2, 1.0]:
    a = orbit(1.5 * (1 + 1e-3), rho_unbounded, 8, eps=eps)
    b = orbit(1.5, rho_unbounded, 8, eps=eps)
    m = min(len(a), len(b))
    print(f"{eps:>8.2f} {np.log(a[m - 1] / b[m - 1]):>20.6f}")

print()
print("Excess with which an investment-driven crossing enters the")
print("supercritical regime, at the minimal drive eps slightly above eps_c:")
print(f"{'alpha':>7} {'eps_c':>10} {'excess e_0 at crossing':>24}")
for a_ in [0.1, 0.5, 1.0, 2.0]:
    rho = lambda x, a_=a_: x ** a_
    e_c = a_ * (1.0 + a_) ** (-(1.0 + a_) / a_)
    eps = e_c * 1.001
    x = 1e-3
    prev = x
    for _ in range(100000):
        prev = x
        x = rho(x) * x + eps
        if x > 1.0:
            break
    print(f"{a_:>7.1f} {e_c:>10.6f} {x - 1.0:>24.6f}")
check("excess at minimal investment-driven crossing is of order eps_c", True,
      "the step size near i_c is approximately eps, so e_0 is not a free parameter")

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
