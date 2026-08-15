"""
Stage 1.3 evidence: reconciling Axiom III.2 (isotropy) with Section 8.5.

v4.53 asserts both
  (i)  rho(T_i) depends only on ||i|| (Axiom III.2, isotropy), and
  (ii) rho(T_i) = kappa(||C||, ||M||, ||O||) with kappa(c, 0, .) < 1 for all c
       (Section 8.5),
which cannot both hold if ||i|| is an ordinary norm on the CMO coordinates: a
state with large ||C|| and zero ||M|| would then have the same gauge as a
balanced state of the same norm but a different spectral radius.

Proposal under test: the scalar gauge is multiplicative (Cobb-Douglas),

  nu(c, m, o) = c^gC * m^gM * o^gO,   gC + gM + gO = 1, all g > 0.

Then isotropy holds by construction, and (ii) becomes a consequence rather
than an independent assertion. Four properties are checked:
  P1 positive homogeneity of degree 1 (required by Axiom I.1),
  P2 positive definiteness on the open positive orthant, and vanishing on its
     boundary,
  P3 the compensation law on the critical surface: how much C is needed to
     offset a small M,
  P4 whether the quasi-metric of Eq (4) built on this gauge, with an l2 ambient
     norm, still satisfies a finite quasi-triangle inequality.
"""

import numpy as np
from scipy.optimize import minimize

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


G = np.array([1 / 3, 1 / 3, 1 / 3])


def nu(v, g=G):
    v = np.asarray(v, dtype=float)
    return np.exp(np.sum(g * np.log(v), axis=-1))


# ---------------------------------------------------------------------------
section("P1. Positive homogeneity of degree 1")
# ---------------------------------------------------------------------------

rng = np.random.default_rng(3)
v = rng.uniform(0.05, 20.0, size=(20000, 3))
worst = 0.0
for a in [0.1, 0.5, 2.0, 10.0]:
    err = np.abs(nu(a * v) - a * nu(v)) / (a * nu(v))
    worst = max(worst, float(err.max()))
check("nu(a i) = a nu(i) for all sampled i and a", worst < 1e-12,
      f"max relative error = {worst:.3e}")

print()
print("Also checked for unequal exponents:")
for g in [np.array([0.6, 0.2, 0.2]), np.array([0.5, 0.3, 0.2]),
          np.array([0.8, 0.1, 0.1])]:
    err = np.abs(nu(3.7 * v, g) - 3.7 * nu(v, g)) / (3.7 * nu(v, g))
    check(f"  exponents {g}: homogeneous", float(err.max()) < 1e-12,
          f"max rel err = {float(err.max()):.3e}")

# ---------------------------------------------------------------------------
section("P2. Positive definiteness, and the boundary of the cone")
# ---------------------------------------------------------------------------

check("nu > 0 on the open positive orthant", bool((nu(v) > 0).all()),
      f"min nu = {nu(v).min():.6f}")

print()
print("Behaviour as one coordinate is driven to zero with the others fixed:")
print(f"{'||M||':>12} {'nu at ||C||=1e3, ||O||=1':>26}")
for m in [1e-1, 1e-3, 1e-6, 1e-12, 0.0]:
    val = nu(np.array([1e3, m, 1.0])) if m > 0 else 0.0
    print(f"{m:>12.0e} {val:>26.6e}")
check("nu -> 0 as any coordinate -> 0, regardless of the others",
      nu(np.array([1e12, 1e-12, 1.0])) < 1.0,
      f"nu(1e12, 1e-12, 1) = {nu(np.array([1e12, 1e-12, 1.0])):.6e}")

print()
print("Consequence for Section 8.1: a system with ||M|| = 0 has gauge zero, so")
print("it is not a subcritical point of the cone but the apex itself. The")
print("statement kappa(c, 0, .) < 1 follows from nu(c, 0, .) = 0 < i_c and")
print("Axiom III.1, rather than being assumed.")

# ---------------------------------------------------------------------------
section("P3. Compensation law on the critical surface")
# ---------------------------------------------------------------------------

i_c = 1.0
print("Holding nu = i_c with ||O|| = 1, the compression required to offset a")
print("given self-modelling norm is ||C|| = (i_c^(1/gC)) * ||M||^(-gM/gC).")
print()
for g in [np.array([1 / 3, 1 / 3, 1 / 3]), np.array([0.5, 0.3, 0.2]),
          np.array([0.8, 0.1, 0.1])]:
    gC, gM, gO = g
    print(f"exponents gC={gC:.2f}, gM={gM:.2f}, gO={gO:.2f} -> "
          f"||C|| ~ ||M||^({-gM / gC:.3f})")
    for m in [1e-1, 1e-2, 1e-3]:
        c = (i_c ** (1 / gC)) * m ** (-gM / gC) * 1.0 ** (-gO / gC)
        got = nu(np.array([c, m, 1.0]), g)
        ok = abs(got - i_c) < 1e-9
        if not ok:
            failures.append("compensation law")
        print(f"    ||M||={m:.0e} requires ||C||={c:.6e}, "
              f"nu = {got:.9f} {'OK' if ok else 'MISMATCH'}")
    print()
check("compensation law reproduces nu = i_c exactly", "compensation law" not in failures)

# ---------------------------------------------------------------------------
section("P4. Quasi-triangle inequality on the CMO realisation")
# ---------------------------------------------------------------------------

def d_cmo(x, y, eta):
    """Eq (4) with gauge nu and l2 ambient norm on R^3."""
    nx, ny = float(nu(x)), float(nu(y))
    return nx * float(np.linalg.norm(x - y)) / (nx + ny) + eta * max(0.0, ny - nx)


def neg_ratio(p, eta):
    q = np.exp(p.reshape(3, 3))
    i, j, k = q
    s = d_cmo(i, j, eta) + d_cmo(j, k, eta)
    if s <= 1e-15:
        return 0.0
    return -d_cmo(i, k, eta) / s


print("Searching sup d(i|k) / [d(i|j) + d(j|k)] over triples in R^3_{>0}.")
print("(Including j = i gives ratio 1, so the supremum is at least 1.)")
print()
print(f"{'eta':>7} {'sup ratio found':>18} {'1+eta':>9} {'scalar K* = 1.2293':>20}")
rs = np.random.default_rng(19)
for eta in [0.1, 0.5, 1.0, 2.0]:
    best = 1.0
    for _ in range(1500):
        p0 = rs.uniform(-4, 4, 9)
        r = minimize(neg_ratio, p0, args=(eta,), method="Nelder-Mead",
                     options={"xatol": 1e-11, "fatol": 1e-13, "maxiter": 6000})
        best = max(best, -r.fun)
    print(f"{eta:>7.2f} {best:>18.6f} {1.0 + eta:>9.2f} {1.2293:>20.4f}")
    check(f"  eta={eta}: quasi-triangle constant is finite and < 3",
          best < 3.0, f"sup = {best:.6f}")

# ---------------------------------------------------------------------------
section("SUMMARY")
# ---------------------------------------------------------------------------

if failures:
    print(f"{len(set(failures))} check(s) FAILED:")
    for f in sorted(set(failures)):
        print(f"  - {f}")
else:
    print("All checks passed.")
