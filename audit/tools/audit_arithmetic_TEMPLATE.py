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

    print()
    if FAILS:
        print("%d check(s) failed: %s" % (len(FAILS), ", ".join(FAILS)))
        return 1
    print("All arithmetic checks passed.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
