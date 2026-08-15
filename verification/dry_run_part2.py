"""
Dry run, parts 3 and 4, recomputed with exact distributions and a vectorised
search. Part 3 uses the fact that the first coordinate t of a uniform point on
S^(d-1) satisfies t^2 ~ Beta(1/2, (d-1)/2), which removes the O(n*d) sampling
cost. Part 4 evaluates the quasi-triangle ratio by a min-plus matrix product.
"""

import numpy as np

rng = np.random.default_rng(20260814)


def first_coordinate(n, d):
    """Exact sample of the first coordinate of a uniform point on S^(d-1)."""
    b = rng.beta(0.5, (d - 1) / 2.0, size=n)
    return np.sqrt(b) * rng.choice([-1.0, 1.0], size=n)


print("=" * 78)
print("3. Appendix F.1 / Proposition 8.2: gradient alignment of random steps")
print("=" * 78)
print()
print("Claim under test: E[cos] = O(1/d), and expected improvement is")
print("non-positive for large d when the self-model is absent.")
print()
print(f"{'d':>7} {'E[cos]':>14} {'E|cos|':>14} {'sqrt(2/pi d)':>14} {'1/d':>13}")

n = 2_000_000
for d in [10, 100, 1_000, 10_000, 100_000]:
    t = first_coordinate(n, d)
    print(f"{d:>7} {t.mean():>14.3e} {np.abs(t).mean():>14.6e}"
          f" {np.sqrt(2.0 / (np.pi * d)):>14.6e} {1.0 / d:>13.3e}")

print()
print("Expected improvement of (1+1)-ES on P(theta) = -||theta||^2 with")
print("theta = e_1 and step size sigma. Accepting only improving proposals,")
print("the exact gain is max(0, -2*sigma*t - sigma^2) with t as above.")
print()
print(f"{'d':>7} {'sigma':>8} {'E[gain]':>16} {'positive':>10} {'E[gain]*sqrt(d)':>18}")

for sigma in [0.01, 0.001]:
    for d in [10, 100, 1_000, 10_000, 100_000]:
        t = first_coordinate(n, d)
        gain = np.maximum(0.0, -2.0 * sigma * t - sigma ** 2).mean()
        print(f"{d:>7} {sigma:>8} {gain:>16.6e} {str(gain > 0.0):>10}"
              f" {gain * np.sqrt(d):>18.6e}")
    print()

print("=" * 78)
print("4. Appendix E: sharp quasi-triangle constant for Eq (4)")
print("=" * 78)


def d_matrix(v, eta):
    """D[p, q] = d(v_p | v_q) for the quasi-metric of Eq (4)."""
    x = v[:, None]
    y = v[None, :]
    return x * np.abs(x - y) / (x + y) + eta * np.maximum(0.0, y - x)


print()
print("First: the counterexample printed in Appendix E.")
i, j, k, eta = 0.5, 1.0, 0.1, 1.0


def d_scalar(x, y, e):
    return x * abs(x - y) / (x + y) + e * max(0.0, y - x)


dik = d_scalar(i, k, eta)
dij = d_scalar(i, j, eta)
djk = d_scalar(j, k, eta)
print(f"  i={i}, j={j}, k={k}, eta={eta}")
print(f"  d(i|k) = {dik:.6f}     paper states 0.583")
print(f"  d(i|j) = {dij:.6f}, d(j|k) = {djk:.6f}, sum = {dij + djk:.6f}")
print(f"  ratio d(i|k)/(d(i|j)+d(j|k)) = {dik / (dij + djk):.6f}")
print(f"  K=1+eta={1.0 + eta:.3f} inequality: "
      f"{'HOLDS' if dik <= (1.0 + eta) * (dij + djk) else 'FAILS'}")
print()
print("  At eta = 1 the two competing constants 1+eta and 2 are equal, so no")
print("  configuration with eta = 1 can separate them.")
print()

v = np.unique(np.concatenate([
    np.logspace(-6, 3, 700),
    np.linspace(1e-6, 50.0, 700),
]))
print(f"Grid: {v.size} norm values spanning {v.min():.1e} to {v.max():.1e}")
print()
print(f"{'eta':>7} {'sup ratio':>13} {'1+eta':>9} {'2':>5} "
      f"{'K=1+eta holds':>15} {'K=2 holds':>11}")

for eta in [0.05, 0.1, 0.5, 1.0, 2.0, 5.0, 10.0]:
    D = d_matrix(v, eta).astype(np.float32)
    best = 0.0
    # min-plus product in row blocks to bound memory
    block = 64
    for s in range(0, v.size, block):
        e = min(s + block, v.size)
        M = (D[s:e, :, None] + D[None, :, :]).min(axis=1)
        with np.errstate(divide="ignore", invalid="ignore"):
            r = np.where(M > 0.0, D[s:e] / M, 0.0)
        best = max(best, float(np.nanmax(r)))
    print(f"{eta:>7.2f} {best:>13.6f} {1.0 + eta:>9.2f} {2.0:>5.1f} "
          f"{str(best <= 1.0 + eta + 1e-6):>15} {str(best <= 2.0 + 1e-6):>11}")

print()
print("Dry run part 2 complete.")
