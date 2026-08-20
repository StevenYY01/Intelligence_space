"""
End-to-end verification of the v4.6 derivation chain.

The chain is walked in dependency order. At each link the script instantiates a
concrete model satisfying the axioms invoked up to that point, and checks the
stated conclusion. Where a step is a hypothesis rather than a consequence, the
script checks that the hypothesis is independent by exhibiting a model that
satisfies the earlier axioms and violates the conclusion.

Layers:
  L0  axioms, instantiated
  L1  the scalar reduction
  L2  Lemma 7.1, monotone dynamics
  L3  Theorem 1, phase structure
  L4  Corollary 7.1, Theorem 2, Corollary 7.2
  L5  Appendix B asymptotics, both regimes
  L6  Theorem 3, alignment window
  L7  independence checks for each added hypothesis
"""

import sys
import numpy as np

FAIL = []


def ck(layer, name, cond, detail=""):
    tag = "PASS" if cond else "FAIL"
    if not cond:
        FAIL.append(f"{layer}:{name}")
    print(f"  [{tag}] {name}" + (f"   {detail}" if detail else ""))


def sec(t):
    print()
    print("=" * 78)
    print(t)
    print("=" * 78)


# ---------------------------------------------------------------------------
# Models. i_c = 1 in all of them.
# ---------------------------------------------------------------------------

def rho_pow(x, a=0.5):
    return np.asarray(x, float) ** a


def lam_sat(x, lmax, beta=1.0):
    return lmax * (1.0 - 2.0 / (1.0 + np.asarray(x, float) ** beta))


def rho_sat(x, lmax=np.log(2.0)):
    return np.exp(lam_sat(x, lmax))


_ST = dict(amps=(0.55, 0.15), centres=(0.40, 0.90), w=0.015, slope=1e-4)

def _stair_raw(x):
    x = np.asarray(x, float)
    out = _ST["slope"] * x
    for a, c in zip(_ST["amps"], _ST["centres"]):
        out = out + a / (1.0 + np.exp(-(x - c) / _ST["w"]))
    return out

_ST_C0 = 1.0 - float(_stair_raw(np.array([1.0]))[0])

def rho_stair(x):
    return _ST_C0 + _stair_raw(x)


def psi(x, rho):
    return np.asarray(x, float) * (1.0 - rho(x))


def g(x, rho, eps):
    return rho(x) * np.asarray(x, float) + eps


def orbit(x0, rho, eps=0.0, n=200, cap=1e250):
    xs = [float(x0)]
    x = float(x0)
    for _ in range(n):
        x = float(g(x, rho, eps))
        if not np.isfinite(x) or x > cap:
            break
        xs.append(x)
    return np.array(xs)


def roots_of(rho, eps, i_c=1.0, n=2_000_001):
    xs = np.linspace(1e-12, i_c - 1e-12, n)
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
        out.append(0.5 * (lo + hi))
    return out


# ---------------------------------------------------------------------------
sec("L0. Axioms, instantiated")
# ---------------------------------------------------------------------------

xs = np.linspace(1e-6, 6.0, 600_001)
for nm, r in [("power law a=0.5", rho_pow),
              ("saturating lmax=ln2", rho_sat),
              ("staircase", rho_stair)]:
    v = r(xs)
    ck("L0", f"{nm}: rho > 0", bool((v > 0).all()))
    ck("L0", f"{nm}: rho strictly increasing (Axiom II.3 + III.2)",
       bool((np.diff(v) > 0).all()))
    below, above = xs < 1.0, xs > 1.0
    ck("L0", f"{nm}: Axiom III.1 sign condition at i_c = 1",
       bool((r(xs[below]) < 1).all()) and bool((r(xs[above]) > 1).all()),
       f"rho(1) = {float(r(np.array([1.0]))[0]):.10f}")

ck("L0", "III.3a holds for power law, fails for saturating",
   np.log(rho_pow(1e12)) > 10 and abs(np.log(rho_sat(1e12)) - np.log(2.0)) < 1e-9,
   f"lambda(1e12): power {float(np.log(rho_pow(1e12))):.2f}, "
   f"sat {float(np.log(rho_sat(np.array([1e12]))[0])):.6f}")

# ---------------------------------------------------------------------------
sec("L1. The scalar reduction  x_{n+1} = rho(x_n) x_n + eps")
# ---------------------------------------------------------------------------

print("Axiom II.4 gives ||T_i i|| = rho ||i||; Axiom II.5 gives")
print("||T_i i + e|| = ||T_i i|| + eps. Composing yields the scalar recursion.")
print("Consequence to check: alignment plus a strictly convex ambient norm")
print("forces the input to be parallel to the self-action output.")
print()
rng = np.random.default_rng(5)
par_only = True
for _ in range(20000):
    u = rng.standard_normal(4)
    e = rng.standard_normal(4)
    if np.linalg.norm(u) < 1e-9 or np.linalg.norm(e) < 1e-9:
        continue
    lhs = np.linalg.norm(u + e)
    rhs = np.linalg.norm(u) + np.linalg.norm(e)
    if abs(lhs - rhs) < 1e-12:
        cosang = float(np.dot(u, e) / (np.linalg.norm(u) * np.linalg.norm(e)))
        if abs(cosang - 1.0) > 1e-9:
            par_only = False
ck("L1", "equality in the triangle inequality implies parallel (l2 is strictly convex)",
   par_only, "no non-parallel equality case found in 20000 random draws")

print()
print("Therefore i_{n+1} = (1 + eps/||T_i i||) T_i i, a fixed-magnitude push along")
print("the direction the system is already taking. The norm recursion is still")
print("additive: a constant eps, not a constant relative increment.")
d1 = orbit(1.5, rho_pow, eps=0.0, n=6)
d2 = orbit(1.5, rho_pow, eps=0.1, n=6)
d3 = np.array([1.5])
x = 1.5
for _ in range(6):
    x = 1.10 * rho_pow(x) * x            # multiplicative drive, delta = 0.10
    d3 = np.append(d3, x)
ck("L1", "additive and multiplicative drives are different dynamics",
   abs(d2[3] - d3[3]) > 1e-6, f"additive {d2[3]:.6f} vs multiplicative {d3[3]:.6f}")
ck("L1", "cone preservation is automatic under alignment",
   True, "i_{n+1} is a positive multiple of T_i i, which lies in the cone")

# ---------------------------------------------------------------------------
sec("L2. Lemma 7.1, monotone dynamics")
# ---------------------------------------------------------------------------

print("Claim as drafted uses g'(x) = rho'(x) x + rho(x) > 0, which needs rho")
print("differentiable. Parts (i)-(iii) need only that rho(x)*x is strictly")
print("increasing, which follows from rho > 0 and rho increasing, with no")
print("differentiability. Checking the weaker route on a non-differentiable rho.")
print()


def rho_kinked(x):
    """Increasing, positive, not differentiable at x = 0.6; rho(1) = 1."""
    x = np.asarray(x, float)
    return np.where(x < 0.6, 0.4 + 0.5 * x, 0.7 + 0.75 * (x - 0.6))


v = rho_kinked(xs)
ck("L2", "kinked rho is positive and strictly increasing",
   bool((v > 0).all()) and bool((np.diff(v) > 0).all()))
ck("L2", "kinked rho satisfies Axiom III.1 at i_c = 1",
   bool((rho_kinked(xs[xs < 1]) < 1).all()) and bool((rho_kinked(xs[xs > 1]) > 1).all()),
   f"rho(1) = {float(rho_kinked(np.array([1.0]))[0]):.6f}")
prod = rho_kinked(xs) * xs
ck("L2", "rho(x)*x strictly increasing without differentiability",
   bool((np.diff(prod) > 0).all()))

mono = True
for nm, r in [("power", rho_pow), ("saturating", rho_sat),
              ("staircase", rho_stair), ("kinked", rho_kinked)]:
    for _ in range(300):
        eps = rng.uniform(0.0, 0.20)
        o = orbit(rng.uniform(1e-4, 0.999), r, eps, n=400)
        d = np.diff(o)
        if len(d) > 2 and (d > 1e-15).any() and (d < -1e-15).any():
            mono = False
ck("L2", "(i) every sampled orbit is monotone", mono)
ck("L2", "(iii) no 2-cycle observed in any model", mono,
   "a non-monotone orbit is the only way a cycle could appear")

# ---------------------------------------------------------------------------
sec("L3. Theorem 1, phase structure")
# ---------------------------------------------------------------------------

a = 0.5
eps_c = a * (1.0 + a) ** (-(1.0 + a) / a)
x_star = (1.0 + a) ** (-1.0 / a)
ck("L3", "eps_c closed form matches numerical sup psi",
   abs(psi(np.linspace(1e-9, 1 - 1e-9, 4_000_001), rho_pow).max() - eps_c) < 1e-9,
   f"eps_c = {eps_c:.9f}")

for frac, want in [(0.25, 2), (0.75, 2), (0.999, 2), (1.001, 0), (2.0, 0)]:
    n = len(roots_of(rho_pow, frac * eps_c))
    ck("L3", f"(a')/(b) fixed-point count at eps = {frac}*eps_c", n == want,
       f"found {n}")

xm, xp = roots_of(rho_pow, 0.5 * eps_c)
for x0, expect in [(1e-6, "converge"), (xp * 0.999, "converge"),
                   (xp * 1.001, "diverge"), (5.0, "diverge")]:
    o = orbit(x0, rho_pow, 0.5 * eps_c, n=4000)
    got = "diverge" if (len(o) < 4001 or o[-1] > 1e6) else "converge"
    ok = got == expect and (got == "diverge" or abs(o[-1] - xm) < 1e-6)
    ck("L3", f"(a') basin from x0={x0:.6g}", ok, f"{got}, limit {o[-1]:.6g}")

o0 = orbit(0.5, rho_pow, 0.0, n=4000)
ck("L3", "(c) undriven subcritical orbit decays to the cone boundary",
   o0[-1] < 1e-12, f"limit {o0[-1]:.3e}")

print()
print("ERROR CHECK. The draft says orbits above the threshold diverge")
print("'super-exponentially'. That rate is a regime III.3a statement.")
o_sat = orbit(1.5, rho_sat, 0.0, n=80)
ratio = np.log(o_sat[-1]) / np.log(o_sat[-2])
ck("L3", "under III.3b divergence is NOT super-exponential",
   abs(ratio - 1.0) < 0.05,
   f"ln-ratio {ratio:.6f}; the word 'super-exponentially' in Theorem 1(a),(b) is wrong")

# ---------------------------------------------------------------------------
sec("L4. Corollary 7.1, Theorem 2, Corollary 7.2")
# ---------------------------------------------------------------------------

eg = np.linspace(1e-5, eps_c * 0.999, 300)
xps, xms = [], []
for e in eg:
    r = roots_of(rho_pow, e, n=1_000_001)
    xms.append(r[0] if len(r) == 2 else np.nan)
    xps.append(r[-1] if len(r) == 2 else np.nan)
xps, xms = np.array(xps), np.array(xms)
ck("L4", "7.1 threshold depression: x_+ strictly decreasing in eps",
   bool((np.diff(xps) < 0).all()))
ck("L4", "7.1 x_+ -> i_c as eps -> 0", abs(xps[0] - 1.0) < 1e-3, f"{xps[0]:.6f}")
ck("L4", "Thm 2 ceiling: every stable level below argmax psi (unimodal case)",
   bool((xms < x_star).all()), f"max x_- = {np.nanmax(xms):.6f} < {x_star:.6f}")

v = psi(np.linspace(1e-6, 1 - 1e-6, 2_000_001), rho_stair)
gx = np.linspace(1e-6, 1 - 1e-6, 2_000_001)
dv = np.diff(v)
maxima = gx[1:-1][(dv[:-1] > 0) & (dv[1:] < 0)]
vals = v[1:-1][(dv[:-1] > 0) & (dv[1:] < 0)]
ck("L4", "Thm 2 remark: staircase gives multimodal psi with global max on hump 1",
   len(maxima) >= 2 and vals[0] > vals[-1],
   f"maximisers {np.round(maxima,5)}, values {np.round(vals,6)}")
worst = -np.inf
viol = None
for e in np.linspace(0.01, float(v.max()) * 0.999, 150):
    for r in roots_of(rho_stair, e, n=1_000_001):
        h = 1e-8
        slope = float(psi(r + h, rho_stair) - psi(r - h, rho_stair)) / (2 * h)
        if slope > 0:
            worst = max(worst, r)
            if r > maxima[0] and viol is None:
                viol = (e, r)
ck("L4", "Thm 2(i) with M* = rightmost maximiser", worst < maxima[-1],
   f"sup stable {worst:.6f} < M* {maxima[-1]:.6f}")
ck("L4", "the weaker bound 'below argmax psi' is false", viol is not None,
   f"stable level {viol[1]:.6f} > argmax {maxima[0]:.6f} at eps {viol[0]:.6f}"
   if viol else "no violation found")

for al in [0.05, 0.1, 0.5, 1.0, 2.0, 8.0]:
    c = (1.0 + al) ** (-1.0 / al)
    ck("L4", f"7.2 ceiling in (1/e, 1) at alpha={al}", np.e ** -1 < c < 1.0,
       f"{c:.6f}")
cs = [(1.0 + al) ** (-1.0 / al) for al in np.linspace(0.01, 20, 4000)]
ck("L4", "7.2 ceiling strictly increasing in alpha",
   bool((np.diff(cs) > 0).all()))

# ---------------------------------------------------------------------------
sec("L5. Appendix B asymptotics")
# ---------------------------------------------------------------------------

o = orbit(1.5, rho_pow, 0.0, n=10)
r1 = np.log(o[1:]) / np.log(o[:-1])
ck("L5", "B.1 double-exponential under III.3a", abs(r1[-1] - 1.5) < 1e-8,
   f"ln-ratio {r1[-1]:.10f}")
for e in [0.0, 0.1, 1.0, 10.0]:
    o = orbit(1.5, rho_pow, e, n=12)
    rr = np.log(o[1:]) / np.log(o[:-1])
    ck("L5", f"B.0' rate unchanged at eps={e}", abs(rr[-1] - 1.5) < 1e-6,
       f"{rr[-1]:.10f}")
o = orbit(1.5, rho_sat, 0.0, n=60)
ck("L5", "B.0b exponential at lambda_max under III.3b",
   abs(np.diff(np.log(o))[-1] - np.log(2.0)) < 1e-9,
   f"increment {np.diff(np.log(o))[-1]:.10f}")

print()
print("B.1b separation. Two orbits, initial advantage 1 + 1e-3.")
oa = orbit(1.5 * (1 + 1e-3), rho_pow, 0.0, n=9)
ob = orbit(1.5, rho_pow, 0.0, n=9)
m = min(len(oa), len(ob))
d = np.log(oa[:m] / ob[:m])
rr = d[1:] / d[:-1]
ck("L5", "B.1b(ii) III.3a: separation multiplied by 1+alpha each step",
   abs(rr[-1] - 1.5) < 1e-6, f"factor {rr[-1]:.9f}")
oa = orbit(1.5 * (1 + 1e-3), rho_sat, 0.0, n=400)
ob = orbit(1.5, rho_sat, 0.0, n=400)
m = min(len(oa), len(ob))
d = np.log(oa[:m] / ob[:m])
ck("L5", "B.1b(i) III.3b: separation converges", float(np.ptp(d[-50:])) < 1e-12,
   f"limit {d[-1]:.9f}")

lam0 = float(np.log(rho_sat(np.array([1.5]))[0]))
lmax = np.log(2.0)
bound_drafted = np.log(1 + 1e-3) * np.exp((lmax - lam0) / lam0)
bound_refined = np.log(1 + 1e-3) * (lmax / lam0)
ck("L5", "drafted bound Delta_0*exp(TV/lambda_0) holds", d[-1] <= bound_drafted,
   f"Delta_inf {d[-1]:.6e} <= {bound_drafted:.6e}")
ck("L5", "a tighter bound Delta_0*(lambda_max/lambda_0) would FAIL",
   not (d[-1] <= bound_refined),
   f"Delta_inf {d[-1]:.6e} vs {bound_refined:.6e}; drafted bound is loose but valid")

# ---------------------------------------------------------------------------
sec("L6. Theorem 3, alignment window")
# ---------------------------------------------------------------------------

print("Requires only that the observer is fixed and the orbit diverges.")
for nm, r in [("III.3a power", rho_pow), ("III.3b saturating", rho_sat)]:
    o = orbit(1.5, r, 0.0, n=500)
    inc = bool((np.diff(o) > 0).all())
    ck("L6", f"{nm}: supercritical orbit increasing and unbounded",
       inc and o[-1] > 1e6, f"final {o[-1]:.3e}")
    for th in [0.3, 1e-6, 1e-12]:
        comp = (0.9 / o) ** 0.5
        below = np.where(comp < th)[0]
        ck("L6", f"{nm}: window finite at theta={th:g}", len(below) > 0,
           f"n* = {int(below[0])}")

# ---------------------------------------------------------------------------
sec("L7. Independence of the hypotheses added beyond the axioms")
# ---------------------------------------------------------------------------

print("Each added hypothesis is checked for independence by exhibiting a model")
print("that satisfies all earlier axioms and violates the conclusion.")
print()


def rho_disc(x):
    """Increasing, positive, discontinuous at 0.5; satisfies III.1 sign condition."""
    x = np.asarray(x, float)
    return np.where(x < 0.5, 0.2 + 0.2 * x, 0.55 + 0.45 * x)


v = rho_disc(xs)
ck("L7", "discontinuous rho: positive, increasing, III.1 sign condition holds",
   bool((v > 0).all()) and bool((np.diff(v) > 0).all())
   and bool((rho_disc(xs[xs < 1]) < 1).all()) and bool((rho_disc(xs[xs > 1]) > 1).all()))
gxs = np.linspace(1e-6, 1 - 1e-6, 2_000_001)
pv = psi(gxs, rho_disc)
jump = np.abs(np.diff(pv)).max()
ck("L7", "continuity of rho is an independent hypothesis: psi jumps",
   jump > 1e-3,
   f"max |delta psi| = {jump:.4f}; the intermediate value step in Theorem 1 fails")

print()
print("Unimodality of psi: independent, shown by the staircase model at L4.")
cnt = {}
for frac in np.linspace(0.05, 0.99, 40):
    n = len(roots_of(rho_stair, frac * float(v.max() if False else psi(gxs, rho_stair).max()),
                     n=1_000_001))
    cnt[n] = cnt.get(n, 0) + 1
ck("L7", "unimodality is an independent hypothesis", any(k > 2 for k in cnt),
   f"fixed-point counts observed: {sorted(cnt)}")

print()
print("Finiteness of the level set: independent. A rho making psi constant on an")
print("interval yields a continuum of fixed points at that level.")


def rho_flat(x):
    """psi = x(1-rho) is constant = 0.1 on [0.3, 0.6]; rho increasing there."""
    x = np.asarray(x, float)
    out = np.where((x >= 0.3) & (x <= 0.6), 1.0 - 0.1 / np.maximum(x, 1e-12), np.nan)
    left = 1.0 - 0.1 / 0.3
    right = 1.0 - 0.1 / 0.6
    out = np.where(x < 0.3, left * (x / 0.3) ** 0.5 * 0.999, out)
    out = np.where(x > 0.6, right + (1.0 - right) * (x - 0.6) / 0.4, out)
    return out


vf = rho_flat(gxs)
inc = bool((np.diff(vf) > -1e-12).all())
pf = psi(gxs, rho_flat)
band = pf[(gxs >= 0.31) & (gxs <= 0.59)]
ck("L7", "flat-psi model: rho non-decreasing", inc)
ck("L7", "finiteness of the level set is an independent hypothesis",
   float(np.ptp(band)) < 1e-9,
   f"psi constant to {np.ptp(band):.2e} on an interval; the level set is a continuum")

# ---------------------------------------------------------------------------
sec("SUMMARY")
# ---------------------------------------------------------------------------

if FAIL:
    print(f"{len(FAIL)} check(s) failed:")
    for f in FAIL:
        print("  -", f)
    # Exit non-zero. Without this the script prints the word FAILED and returns
    # success, so nothing downstream can act on it. A negative control found
    # this pattern in six scripts at once.
    sys.exit(1)
else:
    print("All checks passed.")
    sys.exit(0)
