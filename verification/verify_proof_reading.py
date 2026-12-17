"""
Numerical evidence for the corrections made by the stepwise reading of the
proofs in version 4.76 (audit/PROOF_READING.md). Each section recomputes, from
the definitions in the paper, a number the corrected text states or a
counterexample to a statement the reading found false. Every check is an
assertion; the script exits non-zero when any fails.

Sections
  1. Matrix model of Section 9.4: the normalised fidelity is symmetric, Axiom
     IV.3 fails, the fidelity of a fixed state with the iterates of a
     supercritical one does not tend to zero (former Equation (66)), Axiom I.3
     fails, and the norm-weighted repair satisfies Axioms IV.1 and IV.2 and
     decays but still fails Axiom IV.3.
  2. Appendix E: the supremum of the quasi-triangle ratio of the symmetric part
     of Equation (4), over the positive reals and over every normed ambient
     space (every four-point metric embeds in l-infinity).
  3. Theorem 1(a): a finite level set with an odd number of points, at a drive
     equal to the value of the sustainment function at a non-global local
     maximiser of the staircase model of the Remark after Theorem 2.
  4. Proposition B.1b: the bound of part (i) under the regularity hypothesis,
     and two counterexamples showing that the hypothesis is needed for the
     bound and for part (ii).
  5. Proposition 8.3: the quasi-triangle ratios of the proof, which hold at
     asymmetry parameter one.
  6. Axiom I.3 in the multi-dimensional model of Section 9.3, and Proposition
     G.1 without unitarity.
"""
import sys

import numpy as np
from scipy.linalg import sqrtm
from scipy.optimize import linprog, minimize

failures = []


def check(name, cond, detail=""):
    if not cond:
        failures.append(name)
    print("  [%s] %s%s" % ("PASS" if cond else "FAIL", name, ("   " + detail) if detail else ""))


def section(title):
    print()
    print("=" * 78)
    print(title)
    print("=" * 78)


# --------------------------------------------------------------------------- 1
section("1. Matrix model of Section 9.4")


def fidelity(A, B):
    """Equation (65): normalised Uhlmann-Jozsa fidelity."""
    sA = np.real(sqrtm(A))
    return float(np.real(np.trace(sqrtm(sA @ B @ sA))) / np.sqrt(np.trace(A) * np.trace(B)))


def mpow(A, p):
    w, V = np.linalg.eigh(A)
    return (V * w ** p) @ V.T


def mpow_normalised(A, p):
    """A to the power p divided by its largest eigenvalue, so that large powers
    do not overflow; the fidelity (65) is invariant under this rescaling."""
    w, V = np.linalg.eigh(A)
    return (V * (w / w[-1]) ** p) @ V.T


def rot(t):
    return np.array([[np.cos(t), -np.sin(t)], [np.sin(t), np.cos(t)]])


def gauge(A):
    """Equation (57): the largest eigenvalue."""
    return float(np.linalg.eigvalsh(A)[-1])


rng = np.random.default_rng(0)
worst = 0.0
for _ in range(500):
    X = rng.standard_normal((3, 3))
    Y = rng.standard_normal((3, 3))
    A = X @ X.T + 0.1 * np.eye(3)
    B = Y @ Y.T + 0.1 * np.eye(3)
    worst = max(worst, abs(fidelity(A, B) - fidelity(B, A)))
check("fidelity (65) is symmetric, so Axiom IV.2 fails", worst < 1e-9,
      "largest |F(A,B) - F(B,A)| over 500 random pairs %.1e" % worst)

alpha = 0.5
A1 = np.diag([2.0, 0.5])
B1 = rot(0.7) @ np.diag([3.0, 0.2]) @ rot(0.7).T
A2 = np.diag([2.0, 1.5])
target = fidelity(A1, B1)


def mismatch(t):
    return fidelity(A2, rot(t) @ np.diag([3.0, 0.2]) @ rot(t).T) - target


grid = np.linspace(0.0, np.pi / 2, 2001)
vals = [mismatch(t) for t in grid]
brackets = [k for k in range(len(grid) - 1) if vals[k] * vals[k + 1] < 0]
if not brackets:
    raise RuntimeError("no rotation angle matches the fidelity of the first pair")
lo, hi = grid[brackets[0]], grid[brackets[0] + 1]
for _ in range(80):
    mid = 0.5 * (lo + hi)
    if mismatch(lo) * mismatch(mid) <= 0:
        hi = mid
    else:
        lo = mid
B2 = rot(lo) @ np.diag([3.0, 0.2]) @ rot(lo).T
f1 = fidelity(mpow(A1, 1 + alpha), mpow(B1, 1 + alpha))
f2 = fidelity(mpow(A2, 1 + alpha), mpow(B2, 1 + alpha))
same_input = (abs(gauge(A1) - gauge(A2)) < 1e-12 and abs(gauge(B1) - gauge(B2)) < 1e-12
              and abs(fidelity(A1, B1) - fidelity(A2, B2)) < 1e-10)
check("two pairs with gauges (2, 3) and equal fidelity", same_input,
      "fidelity %.10f" % fidelity(A1, B1))
check("Axiom IV.3 fails: the fidelities differ after self-application",
      abs(f1 - f2) > 1e-3, "%.10f against %.10f" % (f1, f2))
check("the stated values 0.8592238022, 0.8030752038 and 0.7898591944",
      abs(fidelity(A1, B1) - 0.8592238022) < 1e-9 and abs(f1 - 0.8030752038) < 1e-9
      and abs(f2 - 0.7898591944) < 1e-9)

A = np.diag([2.0, 0.5])
B = rot(0.4) @ np.diag([0.9, 0.3]) @ rot(0.4).T
v = np.array([1.0, 0.0])
limit = float(np.sqrt(v @ B @ v / np.trace(B)))
iter_vals = {k: fidelity(B, mpow_normalised(A, (1 + alpha) ** k)) for k in (5, 10, 20, 40)}
check("supercritical A (gauge 2) and subcritical B (gauge 0.9)",
      gauge(A) > 1 and gauge(B) < 1)
check("former Equation (66) is false: F(B, A_k) tends to sqrt(<v,Bv>/tr B), not to zero",
      abs(iter_vals[20] - limit) < 1e-9 and abs(iter_vals[40] - limit) < 1e-9 and limit > 0.5,
      "limit %.6f; k=5: %.6f, k=10: %.6f, k=20: %.6f" % (limit, iter_vals[5], iter_vals[10],
                                                          iter_vals[20]))
check("the stated limit 0.821083", abs(limit - 0.821083) < 5e-7)

ratio_at_A = gauge(mpow(A, 1 + alpha)) / gauge(A)
check("the operator-norm supremum of T_A is attained at B = A (Axiom II.4)",
      abs(ratio_at_A - gauge(A) ** alpha) < 1e-12)


def qdist(x, y, norm, eta=1.0):
    """Equation (4) with the given gauge; the subtraction is in the ambient space."""
    a, b = norm(x), norm(y)
    return a * norm(x - y) / (a + b) + eta * max(0.0, b - a)


def opnorm(X):
    return float(np.max(np.abs(np.linalg.eigvalsh(X))))


seq = [np.diag([1.0, 1.0 / n]) for n in range(1, 201)]
tail = max(qdist(seq[n], seq[m], opnorm) for n in range(100, 199) for m in range(n + 1, 200))
check("Axiom I.3 fails in the matrix model: diag(1, 1/n) has gauge one, is forward Cauchy,"
      " and its limit diag(1, 0) is singular",
      all(abs(gauge(S) - 1.0) < 1e-15 for S in seq) and tail < 5e-3,
      "sup of d(A_n | A_m) over 100 < n < m < 200 is %.2e" % tail)

beta = 0.5


def weighted(Am, Bm):
    """The repaired comparability: fidelity times the gauge ratio to the power beta/2."""
    return fidelity(Am, Bm) * (gauge(Am) / gauge(Bm)) ** (beta / 2)


ok = True
for _ in range(200):
    X = rng.standard_normal((2, 2))
    Y = rng.standard_normal((2, 2))
    P = X @ X.T + 0.05 * np.eye(2)
    Q = Y @ Y.T + 0.05 * np.eye(2)
    lhs = weighted(P, Q)
    rhs = weighted(Q, P) * (gauge(P) / gauge(Q)) ** beta
    ok = ok and abs(lhs - rhs) < 1e-9 * max(1.0, lhs)
check("repaired comparability satisfies Axiom IV.2 with phi(r) = r^beta", ok)
decay = [fidelity(B, mpow_normalised(A, (1 + alpha) ** k))
         * np.exp(beta / 2 * (np.log(gauge(B)) - (1 + alpha) ** k * np.log(gauge(A))))
         for k in (2, 4, 8, 12)]
check("repaired comparability decays along the supercritical orbit",
      all(decay[i + 1] < decay[i] for i in range(3)) and decay[-1] < 1e-6,
      ", ".join("%.3e" % x for x in decay))
w1 = weighted(mpow(A1, 1 + alpha), mpow(B1, 1 + alpha))
w2 = weighted(mpow(A2, 1 + alpha), mpow(B2, 1 + alpha))
check("repaired comparability still fails Axiom IV.3 on the same two pairs",
      abs(weighted(A1, B1) - weighted(A2, B2)) < 1e-10 and abs(w1 - w2) > 1e-3,
      "%.10f against %.10f" % (w1, w2))

# --------------------------------------------------------------------------- 2
section("2. Appendix E: supremum of the quasi-triangle ratio of the symmetric part")


def ds_ratio_scalar(b, c):
    """Decreasing norms 1 > b > c on the positive reals, where Z = X + Y."""
    a = 1.0
    num = a * (a - c) / (a + c)
    den = a * (a - b) / (a + b) + b * (b - c) / (b + c)
    return num / den


best = minimize(lambda z: -ds_ratio_scalar(1 / (1 + np.exp(-z[0])),
                                           1 / (1 + np.exp(-z[0])) / (1 + np.exp(-z[1]))),
                [0.0, 1.0], method="Nelder-Mead",
                options={"xatol": 1e-12, "fatol": 1e-15, "maxiter": 20000})
b_opt = 1 / (1 + np.exp(-best.x[0]))
c_opt = b_opt / (1 + np.exp(-best.x[1]))
sup_real = -best.fun
check("supremum on the positive reals 1.229307", abs(sup_real - 1.229307) < 5e-7,
      "%.9f at norms 1, %.6f, %.6f" % (sup_real, b_opt, c_opt))
check("maximising middle norm is 2 sqrt(3) - 3 = 0.464102",
      abs(b_opt - (2 * np.sqrt(3) - 3)) < 1e-5)

euclid = 0.0
for _ in range(20000):
    P = rng.standard_normal((3, 3)) * np.exp(rng.uniform(-4, 4, (3, 1)))
    x, y, z = P
    a, b, c = (np.linalg.norm(u) for u in (x, y, z))
    den = a * np.linalg.norm(x - y) / (a + b) + b * np.linalg.norm(y - z) / (b + c)
    if den > 0:
        euclid = max(euclid, a * np.linalg.norm(x - z) / (a + c) / den)
check("random configurations in Euclidean R^3 stay below the scalar supremum",
      euclid <= sup_real + 1e-9, "largest found %.6f" % euclid)


def lp_value(b, c, a=1.0):
    """Largest ratio for norms a, b, c over every metric on {0, i, j, k}, a
    linear-fractional programme solved after the Charnes-Cooper transform."""
    A_ub, b_ub = [], []

    def le(row):
        A_ub.append(row)
        b_ub.append(0.0)

    le([1, 0, 0, -(a + b)]); le([-1, 0, 0, a - b]); le([-1, 0, 0, b - a])
    le([0, 1, 0, -(b + c)]); le([0, -1, 0, b - c]); le([0, -1, 0, c - b])
    le([0, 0, 1, -(a + c)]); le([0, 0, -1, a - c]); le([0, 0, -1, c - a])
    le([-1, -1, 1, 0]); le([1, -1, -1, 0]); le([-1, 1, -1, 0])
    r = linprog(c=[0, 0, -a / (a + c), 0], A_ub=A_ub, b_ub=b_ub,
                A_eq=[[a / (a + b), b / (b + c), 0, 0]], b_eq=[1.0],
                bounds=[(0, None)] * 4, method="highs")
    if r.status != 0:
        raise RuntimeError("linear programme failed at b=%g c=%g: %s" % (b, c, r.message))
    return -r.fun, r.x


coarse = max(((lp_value(np.exp(lb), np.exp(lc))[0], (lb, lc))
              for lb in np.linspace(-4, 2, 31) for lc in np.linspace(-6, 2, 41)))
res = minimize(lambda z: -lp_value(np.exp(z[0]), np.exp(z[1]))[0], coarse[1],
               method="Nelder-Mead", options={"xatol": 1e-12, "fatol": 1e-14, "maxiter": 20000})
sup_normed, xs = lp_value(*np.exp(res.x))
Xd, Yd, Zd, t = xs
nb, nc = np.exp(res.x)
check("supremum over all normed ambient spaces 1.254196631",
      abs(sup_normed - 1.254196631) < 1e-8,
      "%.9f at norms 1, %.6f, %.6f; X=%.6f Y=%.6f Z=%.6f"
      % (sup_normed, nb, nc, Xd / t, Yd / t, Zd / t))
check("the maximiser has strictly decreasing norms, so the asymmetric term vanishes",
      1.0 > nb > nc > 0)
check("the maximiser is not Euclidean-realisable: it exceeds the Euclidean supremum",
      sup_normed > sup_real + 1e-3)
check("the constant two of Proposition E.1(b) holds with room", sup_normed < 2.0)

# --------------------------------------------------------------------------- 3
section("3. Theorem 1(a): an odd level set at a tangency")


def logistic(z):
    return 1.0 / (1.0 + np.exp(-z))


amps, centres, width = [0.55, 0.15], [0.40, 0.90], 0.015
c0 = 1.0 - sum(a * logistic((1.0 - c) / width) for a, c in zip(amps, centres))


def rho(x):
    x = np.asarray(x, dtype=float)
    return c0 + sum(a * logistic((x - c) / width) for a, c in zip(amps, centres))


def psi(x):
    return np.asarray(x, dtype=float) * (1.0 - rho(x))


xs_grid = np.linspace(1e-6, 1.0 - 1e-6, 2_000_001)
pv = psi(xs_grid)
dpv = np.diff(pv)
peaks = np.where((dpv[:-1] > 0) & (dpv[1:] < 0))[0] + 1
check("the sustainment function has two local maximisers",
      len(peaks) == 2, ", ".join("%.5f (%.6f)" % (xs_grid[k], pv[k]) for k in peaks))
lo_, hi_ = xs_grid[peaks[-1] - 5], xs_grid[peaks[-1] + 5]
gr = (np.sqrt(5) - 1) / 2
for _ in range(200):
    m1, m2 = hi_ - gr * (hi_ - lo_), lo_ + gr * (hi_ - lo_)
    if psi(m1) > psi(m2):
        hi_ = m2
    else:
        lo_ = m1
ceiling = 0.5 * (lo_ + hi_)
drive = float(psi(ceiling))
check("ceiling 0.83987 with value 0.123574, below the critical drive 0.239263",
      abs(ceiling - 0.83987) < 5e-6 and abs(drive - 0.123574) < 5e-7
      and abs(pv.max() - 0.239263) < 5e-7, "drive %.12f" % drive)
sgn = np.sign(pv - drive)
crossings = [xs_grid[k] for k in np.where(sgn[:-1] * sgn[1:] < 0)[0]]
h = 1e-4
kinds = []
for r in crossings + [ceiling]:
    left, right = float(psi(r - h)) - drive, float(psi(r + h)) - drive
    kinds.append("stable" if left < 0 < right else "unstable" if left > 0 > right else "tangent")
check("three fixed points: 0.176582 stable, 0.414994 unstable, 0.839873 tangent",
      len(crossings) == 2 and abs(crossings[0] - 0.176582) < 2e-6
      and abs(crossings[1] - 0.414994) < 2e-6 and abs(ceiling - 0.839873) < 2e-6
      and kinds == ["stable", "unstable", "tangent"],
      ", ".join("%.6f %s" % (r, k) for r, k in zip(crossings + [ceiling], kinds)))

# --------------------------------------------------------------------------- 4
section("4. Proposition B.1b: the regularity hypothesis")

sat = np.log(2.0)


def lam_sat(u):
    """Growth rate of the saturating model in logarithmic coordinates."""
    return sat * np.tanh(u / 2.0)


def dlam_sat(u):
    return sat / 2.0 / np.cosh(u / 2.0) ** 2


u2 = np.log(1.5)
d0 = np.log(1.001)
u1 = u2 + d0
for _ in range(400):
    u1, u2 = u1 + lam_sat(u1), u2 + lam_sat(u2)
d_inf = u1 - u2
lam0 = lam_sat(np.log(1.5))
tv = sat - lam0
old_bound = d0 * np.exp(tv / lam0)
new_bound = d0 * np.exp(dlam_sat(np.log(1.5)) + tv / lam0)
check("limiting separation 5.784988e-3", abs(d_inf - 5.784988e-3) < 5e-10, "%.6e" % d_inf)
check("bound under the monotone-derivative hypothesis holds",
      d_inf <= new_bound, "%.6e against %.6e (former form %.6e)" % (d_inf, new_bound, old_bound))
check("the stated value of the bound 7.611237e-2", abs(new_bound - 7.611237e-2) < 5e-9)


def piecewise(knots, values):
    """Continuous piecewise-linear function through the given points, extended
    by its last slope."""
    knots = np.asarray(knots)
    values = np.asarray(values)

    def f(u):
        if u <= knots[-1]:
            return float(np.interp(u, knots, values))
        s = (values[-1] - values[-2]) / (knots[-1] - knots[-2])
        return float(values[-1] + s * (u - knots[-1]))
    return f


# Former bound fails without regularity: a steep rise between the two orbits at
# the first step, the rate then saturating at 0.5.
lam_a = piecewise([0.0, 0.1, 0.1 + 0.5e-3, 50.0], [0.0, 0.1, 0.4, 0.5])
v2, v1 = 0.1, 0.1 + 1e-3
d_start = v1 - v2
for _ in range(2000):
    v1, v2 = v1 + lam_a(v1), v2 + lam_a(v2)
bound_a = d_start * np.exp((0.5 - 0.1) / 0.1)
check("without regularity the former bound of B.1b(i) fails under saturation",
      (v1 - v2) > 5 * bound_a, "separation %.4f against bound %.4f" % (v1 - v2, bound_a))

# Part (ii) fails without regularity: an unbounded, strictly increasing,
# continuous rate that is almost flat between the two orbits at every step.
k_u2, k_u1 = 1.0, 1.0 + 1e-3
knots, values = [0.0, k_u2], [0.0, 1.0]
seps = []
for k in range(1, 61):
    slope = 1.0 / k ** 2
    knots.append(k_u1)
    values.append(values[-1] + slope * (k_u1 - k_u2))
    lam_u2, lam_u1 = values[-2], values[-1]
    n_u2, n_u1 = k_u2 + lam_u2, k_u1 + lam_u1
    if not n_u2 > k_u1:
        raise RuntimeError("the orbits overlap; the construction needs a larger step")
    knots.append(n_u2)
    values.append(values[-1] + 1.0)
    k_u2, k_u1 = n_u2, n_u1
    seps.append(k_u1 - k_u2)
rate = piecewise(knots, values)
strict = all(values[i + 1] > values[i] for i in range(len(values) - 1))
check("without regularity B.1b(ii) fails: unbounded rate, bounded separation",
      strict and values[-1] > 50 and max(seps) < 1e-3 * np.exp(np.pi ** 2 / 6),
      "rate reaches %.1f, separation stays below %.6f" % (values[-1], max(seps)))

# --------------------------------------------------------------------------- 5
section("5. Proposition 8.3: ratios at asymmetry parameter one")


def gm(v):
    return float(np.prod(v) ** (1.0 / 3.0))


ratios, euclid_ratios = [], []
for t in (1e-4, 1e-5, 1e-6, 1e-7, 1e-8):
    P = np.array([1e-4] * 3)
    Q = np.array([t] * 3)
    R = np.array([t, t, 1.0])

    def dist(x, y, g):
        a, b = g(x), g(y)
        return a * np.linalg.norm(x - y) / (a + b) + 1.0 * max(0.0, b - a)

    ratios.append(dist(P, R, gm) / (dist(P, Q, gm) + dist(Q, R, gm)))
    euclid_ratios.append(dist(P, R, np.linalg.norm)
                         / (dist(P, Q, np.linalg.norm) + dist(Q, R, np.linalg.norm)))
stated = [1.00, 8.19, 49.16, 170.87, 410.53]
check("ratios 1.00, 8.19, 49.16, 170.87, 410.53 at asymmetry parameter one",
      all(abs(r - s) < 0.006 for r, s in zip(ratios, stated)),
      ", ".join("%.2f" % r for r in ratios))
check("with the Euclidean gauge the ratios stay at most one",
      all(0.999 < r <= 1.0 for r in euclid_ratios),
      ", ".join("%.4f" % r for r in euclid_ratios))

# --------------------------------------------------------------------------- 6
section("6. Axiom I.3 in Section 9.3 and Proposition G.1 without unitarity")

dim = 80
fs = [np.array([2.0 ** (-k) if k <= n else 0.0 for k in range(dim)]) for n in range(dim)]
tail = max(qdist(fs[n], fs[m], np.linalg.norm) for n in range(40, dim - 1)
           for m in range(n + 1, dim))
norms = [np.linalg.norm(f) for f in fs]
check("Axiom I.3 fails in Section 9.3: norms in [1, 2/sqrt(3)], forward Cauchy,"
      " limit of infinite support",
      min(norms) >= 1.0 and max(norms) <= 2 / np.sqrt(3) + 1e-12 and tail < 1e-11
      and all(np.count_nonzero(fs[n]) == n + 1 for n in range(dim)),
      "sup of d(f_n | f_m) over 40 < n < m is %.1e" % tail)

steps = 12


def psi_state(n):
    v = np.zeros(steps + 2)
    v[: n + 1] = 1.0
    return np.exp(2.0 ** n) * v if n < 9 else None


ok = True
logs = []
for n in range(8):
    p, q = psi_state(n), psi_state(n + 1)

    def U(phi, p=p, q=q):
        return float(p @ phi) / float(p @ p) * q
    ok = ok and np.allclose(U(p), q) and np.count_nonzero(q) == np.count_nonzero(p) + 1
    x, y = rng.standard_normal(steps + 2), rng.standard_normal(steps + 2)
    ok = ok and np.allclose(U(2.0 * x - 3.0 * y), 2.0 * U(x) - 3.0 * U(y))
    logs.append(2.0 ** n + 0.5 * np.log(n + 1))
check("Proposition G.1 without unitarity: linear state-dependent maps with growing support",
      ok)
check("log-norm 2^n + log(n+1)/2 outgrows n log c for c = e^10 from step 7",
      all(logs[n] - 10.0 * n > logs[n - 1] - 10.0 * (n - 1) for n in range(7, 8)))

print()
if failures:
    print("FAILED: %d check(s): %s" % (len(failures), ", ".join(failures)))
    sys.exit(1)
print("All checks passed.")
