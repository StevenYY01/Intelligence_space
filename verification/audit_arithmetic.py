#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
audit_arithmetic.py
Recompute the equations of the paper whose content is arithmetic.

Each check restates the equation from the paper's own definitions and compares
with an independent computation. Nothing here is read from a stored result.

Run:  python3 audit_arithmetic.py
Exit: 0 if every check passes, 1 otherwise.
"""
import sys
import numpy as np
import numpy.linalg as la

FAILS = []


def check(label, condition, detail=""):
    status = "OK  " if condition else "FAIL"
    if not condition:
        FAILS.append(label)
    print("%s %-14s %s" % (status, label, detail))


def main():
    alpha, eps = 0.5, 0.01

    print("Equations whose content is arithmetic\n")

    # (B.7) the separation recursion, (B.6) its closed form
    R = 1.0 + eps
    for _ in range(8):
        R = R ** (1 + alpha)
    closed = (1 + eps) ** ((1 + alpha) ** 8)
    check("(B.6)/(B.7)", abs(R - closed) < 1e-9,
          "iterated %.12f, closed form %.12f" % (R, closed))

    # (B.8) and (31), the separation time
    M = 1e6
    tau = np.log(np.log(M) / np.log(1 + eps)) / np.log(1 + alpha)
    check("(B.8), (31)", abs((1 + eps) ** ((1 + alpha) ** tau) - M) / M < 1e-9,
          "tau = %.6f returns the target ratio" % tau)

    # (30) the ceiling, for general critical capability and exponent
    worst = 0.0
    for ic in (1.0, 2.5, 0.4):
        for al in (0.3, 0.5, 1.2):
            xs = np.linspace(1e-9, ic, 400001)
            psi = xs * (1 - (xs / ic) ** al)
            worst = max(worst, abs(xs[np.argmax(psi)] - ic * (1 + al) ** (-1 / al)))
    check("(30)", worst < 2e-5,
          "ceiling = i_c (1+a)^(-1/a), worst deviation %.2e over nine pairs" % worst)

    # (49) and (50), the comparability functional and phi
    beta = 0.5
    f = lambda i, j: i ** ((1 + beta) / 2) * j ** ((1 - beta) / 2)
    worst = max(abs(f(i, j) / f(j, i) - (i / j) ** beta)
                for i, j in [(2., 1.), (5., 3.), (.7, 4.), (10., .1)])
    check("(49), (50)", worst < 1e-12,
          "phi(r) = r^beta, hence increasing; worst deviation %.2e" % worst)

    # (54) the dimension recurrence, in both forms
    same = True
    for d0 in (2, 3, 5, 10):
        a_, b_ = [d0], [d0]
        for _ in range(4):
            a_.append(a_[-1] + a_[-1] * (a_[-1] - 1) // 2)
            b_.append(b_[-1] * (b_[-1] + 1) // 2)
        same = same and a_ == b_
    check("(54)", same, "d + C(d,2) = d(d+1)/2 over four starting dimensions")

    # (B.3) the telescoping sum
    c, N, n = 1.7, 3, 11
    check("(B.3)", abs(sum(np.log(c) for _ in range(N, n)) - (n - N) * np.log(c)) < 1e-12,
          "sum of (n-N) copies of ln c")

    # (60), (61), (62) the matrix model
    rng = np.random.default_rng(0)
    bad = 0
    for _ in range(6):
        B = rng.normal(size=(4, 4))
        A = B @ B.T + 4 * np.eye(4)
        w, V = la.eigh(A)
        half = V @ np.diag(w ** (alpha / 2)) @ V.T
        if not np.allclose(half @ A @ half, V @ np.diag(w ** (1 + alpha)) @ V.T, atol=1e-9):
            bad += 1
    check("(60)", bad == 0, "A^(a/2) A A^(a/2) = A^(1+a) on six SPD matrices")

    B = rng.normal(size=(4, 4))
    A = B @ B.T + 4 * np.eye(4)
    w, V = la.eigh(A)
    X = A.copy()
    for _ in range(3):
        ww, VV = la.eigh(X)
        hf = VV @ np.diag(ww ** (alpha / 2)) @ VV.T
        X = hf @ X @ hf
    target = V @ np.diag(w ** ((1 + alpha) ** 3)) @ V.T
    check("(61)", np.allclose(X, target, rtol=1e-7), "A^(*3) = A^((1+a)^3)")
    check("(62)",
          abs(la.eigvalsh(X).max() - w.max() ** ((1 + alpha) ** 3))
          / w.max() ** ((1 + alpha) ** 3) < 1e-9,
          "spectral radius = mu_max^((1+a)^3)")

    # (B.9) the alignment window, against the three figures the paper states
    # for threshold 0.3, exponents 0.5, observer level 0.9, unit initial
    # comparability and unit critical capability.
    theta, C0, aH, ic = 0.3, 1.0, 0.9, 1.0
    window = lambda al, be, e0: (
        (np.log(be * np.log(aH) - np.log(theta) + np.log(C0))
         - np.log(be * np.log(ic * (1 + e0)))) / np.log1p(al))
    stated = {0.01: 13.43, 0.1: 7.85, 0.5: 4.28}
    off = max(abs(window(0.5, 0.5, e0) - v) for e0, v in stated.items())
    check("(B.9)", off < 5e-3,
          "13.43, 7.85, 4.28 at excess 0.01, 0.1, 0.5; worst deviation %.2e" % off)

    # ------------------------------------------------------------------
    # The limiting cases.
    #
    # Every finite conclusion the paper draws from these two exponents is
    # checked to fail as the exponent goes to zero. Passing at one value of a
    # parameter shows that a formula evaluates; showing that the conclusion
    # degenerates when the hypothesis is withdrawn shows that the hypothesis
    # carries the conclusion. Both limits are approached from above and the
    # error is required to be monotone, so that a check cannot pass on a
    # single lucky point.
    # ------------------------------------------------------------------

    als = np.array([1e-2, 1e-3, 1e-4, 1e-5, 1e-6])
    bes = np.array([1e-2, 1e-3, 1e-4, 1e-5, 1e-6])

    # (30) as alpha -> 0. The ceiling i_c (1+a)^(-1/a) does not degenerate: it
    # tends to i_c/e, and the error is first order in alpha with coefficient
    # 1/(2e).
    ceilings = np.exp(-np.log1p(als) / als)
    err = np.abs(ceilings - np.exp(-1.0))
    check("(30) a->0",
          np.all(np.diff(err) < 0) and abs(err[-1] / als[-1] - np.exp(-1.0) / 2) < 1e-5,
          "ceiling -> i_c/e = %.9f; error/alpha -> 1/(2e) = %.9f"
          % (np.exp(-1.0), np.exp(-1.0) / 2))

    # (B.6)/(B.7) as alpha -> 0. The separation ratio stops growing: after any
    # fixed number of steps it returns the initial ratio, so the
    # super-exponential divergence of Proposition B.0 is a consequence of
    # alpha > 0 and not of the recursion alone.
    ratios8 = np.array([np.exp(np.log1p(eps) * (1 + a) ** 8) for a in als])
    check("(B.6) a->0",
          np.all(np.diff(ratios8) < 0) and abs(ratios8[-1] - (1 + eps)) < 1e-6,
          "R_8 -> 1 + eps = %.6f, no divergence left at alpha = 0" % (1 + eps))

    # (B.8)/(31) as alpha -> 0. The separation time is unbounded, and the
    # product tau ln(1+alpha) is the constant the closed form says it is.
    taus = np.log(np.log(M) / np.log1p(eps)) / np.log1p(als)
    const = np.log(np.log(M) / np.log1p(eps))
    check("(B.8) a->0",
          np.all(np.diff(taus) > 0) and taus[-1] > 7e6
          and max(abs(t * np.log1p(a) - const) for t, a in zip(taus, als)) < 1e-9,
          "tau = %.3e at alpha = 1e-6; tau ln(1+alpha) constant" % taus[-1])

    # (49)/(50) as beta -> 0. The asymmetry ratio (i/j)^beta tends to one, so
    # controlled asymmetry degenerates to symmetry; and phi(r) = r^beta tends
    # to one at every fixed r > 0, so the requirement of Axiom IV.2 that
    # phi(r) -> 0 as r -> 0 is lost in the limit rather than weakened.
    asym = np.array([max(abs((i / j) ** b - 1.0)
                         for i, j in [(2., 1.), (5., 3.), (.7, 4.), (10., .1)])
                     for b in bes])
    phi_at_small_r = np.array([1e-6 ** b for b in bes])
    check("(50) b->0",
          np.all(np.diff(asym) < 0) and asym[-1] < 1e-5
          and abs(phi_at_small_r[-1] - 1.0) < 2e-5,
          "asymmetry -> 1 (worst %.2e); phi(1e-6) -> 1, not 0" % asym[-1])

    # (B.9) in both limits. The proof records the first ("since alpha > 0 and
    # all quantities are finite"); the second is not stated there and follows
    # from the same expression: the denominator beta ln(i_c(1+eps_0)) goes to
    # zero while the numerator does not, so the window is unbounded as the
    # comparability exponent vanishes as well.
    win_b = np.array([window(0.5, b, 0.01) for b in bes])
    win_a = np.array([window(a, 0.5, 0.01) for a in als])
    check("(B.9) b->0", np.all(np.diff(win_b) > 0) and win_b[-1] > 30.0,
          "window = %.2f at beta = 1e-6, rising without bound" % win_b[-1])
    check("(B.9) a->0", np.all(np.diff(win_a) > 0) and win_a[-1] > 5e6,
          "window = %.3e at alpha = 1e-6, rising without bound" % win_a[-1])

    print()
    if FAILS:
        print("%d check(s) failed: %s" % (len(FAILS), ", ".join(FAILS)))
        return 1
    print("All arithmetic checks passed.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
