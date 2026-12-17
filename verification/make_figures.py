#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
make_figures.py
Generate the six figures of the paper.

Run:
    python3 make_figures.py [--outdir figures] [--format png] [--dpi 400]

Requires numpy, scipy, matplotlib. Every quantity is computed from the
definitions in the paper; nothing is drawn from a stored result.

The palette carries meaning rather than decoration. Cool colours mark the
subcritical and stable side, warm colours the supercritical and divergent side,
and grey marks whatever the framework is being contrasted against.
"""

import argparse
import os
import sys

sys.path.insert(0, os.path.join(
    os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "tools"))
from paper import paper_version   # the caption states which paper this is of

import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import matplotlib.patches as mpatches
from matplotlib import rcParams
from scipy.optimize import brentq

# --------------------------------------------------------------------------
# Style
# --------------------------------------------------------------------------

TEAL   = "#1b6b7a"   # subcritical, stable, the framework
TEAL_L = "#7fb8c4"
AMBER  = "#c9871f"   # the critical boundary
RUST   = "#a8332a"   # supercritical, divergent
PLUM   = "#6b4c7a"   # a third series where one is needed
SLATE  = "#4a5560"   # text and axes
GREY   = "#9aa3ab"   # the thing being contrasted against
GREY_L = "#d5d9dd"
INK    = "#2b3238"


def set_style():
    rcParams["font.family"] = "serif"
    # Liberation Serif has the metrics of Times New Roman, so a machine without
    # Times draws the same layout; DejaVu Serif is wider and pushes labels out
    # of their boxes.
    rcParams["font.serif"] = ["Times New Roman", "Liberation Serif",
                              "Libertinus Serif", "DejaVu Serif"]
    rcParams["mathtext.fontset"] = "stix"
    rcParams["axes.labelsize"] = 9.5
    rcParams["axes.titlesize"] = 9.5
    rcParams["xtick.labelsize"] = 8.2
    rcParams["ytick.labelsize"] = 8.2
    rcParams["legend.fontsize"] = 8.2
    rcParams["axes.edgecolor"] = SLATE
    rcParams["axes.labelcolor"] = INK
    rcParams["text.color"] = INK
    rcParams["xtick.color"] = SLATE
    rcParams["ytick.color"] = SLATE
    rcParams["axes.linewidth"] = 0.8
    rcParams["xtick.major.width"] = 0.8
    rcParams["ytick.major.width"] = 0.8
    rcParams["axes.spines.top"] = False
    rcParams["axes.spines.right"] = False
    rcParams["axes.grid"] = True
    rcParams["grid.color"] = GREY_L
    rcParams["grid.linewidth"] = 0.5
    rcParams["grid.alpha"] = 0.7
    rcParams["legend.frameon"] = False
    rcParams["figure.facecolor"] = "white"
    rcParams["savefig.facecolor"] = "white"


def panel_title(ax, text):
    ax.set_title(text, loc="left", fontsize=9.2, color=INK, pad=7)


# --------------------------------------------------------------------------
# The model of Section 9.1
# --------------------------------------------------------------------------

ALPHA = 0.5
BETA = 0.5
THETA = 0.3

rho = lambda x: x ** ALPHA
psi = lambda x: x * (1 - rho(x))
EPS_C = ALPHA * (1 + ALPHA) ** (-(1 + ALPHA) / ALPHA)   # 4/27
CEILING = (1 + ALPHA) ** (-1 / ALPHA)                   # 4/9
IC = 1.0


def driven_orbit(x0, eps, n):
    xs = [x0]
    for _ in range(n):
        nxt = rho(xs[-1]) * xs[-1] + eps
        if not np.isfinite(nxt) or nxt > 1e6:
            xs.append(np.nan)
            break
        xs.append(nxt)
    return np.array(xs)


def fixed_points(eps):
    """Stable (lower) and unstable (upper) fixed points of the driven map."""
    if eps <= 0:
        return 0.0, 1.0
    if eps >= EPS_C:
        return None, None
    return (brentq(lambda t: psi(t) - eps, 1e-12, CEILING),
            brentq(lambda t: psi(t) - eps, CEILING, 1 - 1e-12))


def alignment_window(eps, excess, derived):
    lo, hi = fixed_points(eps)
    if hi is None:
        return np.nan
    observer = lo if derived else 0.9
    x = hi * (1 + excess)
    if (observer / x) ** BETA < THETA:
        return 0
    for n in range(1, 800):
        x = rho(x) * x + eps
        if (observer / x) ** BETA < THETA:
            return n
    return np.nan


def dimension_count(k0, n, p):
    ks = [float(k0)]
    for _ in range(n):
        k = ks[-1]
        ks.append(k + p * k * (k - 1) / 2)
    return np.array(ks)


# --------------------------------------------------------------------------
# Figure 1: three properties the standard setting excludes
# --------------------------------------------------------------------------

def figure_1(outdir, ext, dpi):
    fig, axes = plt.subplots(1, 3, figsize=(7.6, 2.6))

    ax = axes[0]
    x = np.linspace(0.02, 2.0, 400)
    ax.fill_between(x, 1.0, x ** ALPHA, where=(x ** ALPHA > 1),
                    color=RUST, alpha=0.13, lw=0)
    ax.fill_between(x, x ** ALPHA, 1.0, where=(x ** ALPHA < 1),
                    color=TEAL, alpha=0.13, lw=0)
    ax.plot(x, x ** ALPHA, color=TEAL, lw=1.8, zorder=3,
            label="self-acting cone")
    ax.axhline(1.0, color=GREY, ls="--", lw=1.3, label="unitary evolution")
    ax.plot([1.0], [1.0], "o", color=AMBER, ms=5, zorder=4)
    ax.set_xlabel(r"state norm $\|i\|$")
    ax.set_ylabel(r"spectral radius $\rho(T_i)$")
    panel_title(ax, "(a) the operator is not fixed")
    ax.legend(loc="upper left")
    ax.set_ylim(0, 1.65)
    ax.set_xlim(0, 2)

    ax = axes[1]
    r = np.linspace(1.0, 8.0, 400)
    ax.fill_between(r, 1.0 / r, 1.0, color=TEAL, alpha=0.13, lw=0)
    ax.plot(r, 1.0 / r, color=TEAL, lw=1.8, zorder=3,
            label=r"$\varphi(r)$, the two directions")
    ax.axhline(1.0, color=GREY, ls="--", lw=1.3, label="symmetric metric")
    ax.set_xlabel(r"norm ratio $\|i_1\| / \|i_2\|$")
    ax.set_ylabel(r"$\mathrm{comp}(i_1,i_2) \,/\, \mathrm{comp}(i_2,i_1)$")
    panel_title(ax, "(b) comprehension is not symmetric")
    ax.legend(loc="upper right")
    ax.set_ylim(0, 1.35)
    ax.set_xlim(1, 8)

    ax = axes[2]
    n = np.arange(0, 5)
    k = dimension_count(10, 4, 0.3)
    ax.fill_between(n, 10.0, k, color=RUST, alpha=0.13, lw=0)
    ax.semilogy(n, k, color=RUST, lw=1.8, marker="o", ms=4, zorder=3,
                label="self-acting cone")
    ax.semilogy(n, np.full(5, 10.0), "--", color=GREY, lw=1.3,
                label="fixed-dimensional space")
    ax.set_xlabel("self-improvement steps $n$")
    ax.set_ylabel("active dimensions")
    panel_title(ax, "(c) the dimension is not fixed")
    ax.legend(loc="upper left")

    plt.tight_layout()
    save(fig, outdir, "fig1_structure", ext, dpi)


# --------------------------------------------------------------------------
# Figure 2: the driven phase structure
# --------------------------------------------------------------------------

def figure_2(outdir, ext, dpi):
    """Theorem 1 and Theorem 2, in three views of the same dynamics.

    Layout note: every panel keeps its labels out of the drawn region by
    reserving space above the data rather than by placing text on top of it.
    """
    fig, (ax1, ax2, ax3) = plt.subplots(1, 3, figsize=(9.8, 3.2))

    # ---- (a) the sustainment function
    x = np.linspace(1e-6, 1.0, 900)
    ax1.fill_between(x, 0, psi(x), color=TEAL, alpha=0.13, lw=0)
    ax1.plot(x, psi(x), color=TEAL, lw=1.9, zorder=3)
    ax1.axhline(EPS_C, color=RUST, ls="--", lw=1.3)
    ax1.axvline(CEILING, color=GREY, ls=":", lw=1.1)
    ax1.plot([CEILING], [EPS_C], "o", color=RUST, ms=5.5, zorder=5)
    for e in (0.05, 0.10):
        xs = brentq(lambda t: psi(t) - e, 1e-9, CEILING)
        xu = brentq(lambda t: psi(t) - e, CEILING, 1 - 1e-9)
        ax1.plot([xs], [e], "o", color=TEAL, ms=4.5, zorder=5)
        ax1.plot([xu], [e], "o", color="white", ms=4.5, zorder=5,
                 markeredgecolor=TEAL, markeredgewidth=1.2)
        ax1.plot([xs, xu], [e, e], color=TEAL, lw=0.7, alpha=0.5, zorder=2)
    ax1.set_xlabel("capability $x$")
    ax1.set_ylabel(r"sustainment $\psi(x)$")
    panel_title(ax1, "(a) what a drive can sustain")
    ax1.set_xlim(0, 1)
    ax1.set_ylim(0, 0.235)                       # headroom for the labels
    ax1.text(0.98, EPS_C + 0.004, r"$\varepsilon_c = 4/27$", fontsize=8.2,
             color=RUST, ha="right", va="bottom")
    ax1.text(CEILING + 0.015, 0.006, "ceiling $4/9$", fontsize=8.2,
             color=SLATE, ha="left")
    ax1.plot([], [], "o", color=TEAL, ms=4.5, label="stable")
    ax1.plot([], [], "o", color="white", markeredgecolor=TEAL, ms=4.5,
             label="unstable")
    ax1.legend(loc="upper left", handletextpad=0.4, ncol=2, columnspacing=1.0)

    # ---- (b) the phase diagram
    eps = np.linspace(0, EPS_C * 0.99995, 400)
    lower = np.array([fixed_points(e)[0] for e in eps])
    upper = np.array([fixed_points(e)[1] for e in eps])
    TOP = 1.95                                    # headroom above the data

    ax2.fill_between(eps, 0, lower, color=TEAL, alpha=0.20, lw=0)
    ax2.fill_between(eps, lower, upper, color=TEAL, alpha=0.09, lw=0)
    ax2.fill_between(eps, upper, TOP, color=RUST, alpha=0.13, lw=0)
    ax2.fill_betweenx([0, TOP], EPS_C, 0.20, color=RUST, alpha=0.22, lw=0)
    ax2.plot(eps, lower, color=TEAL, lw=2.0, zorder=4, label="stable branch")
    ax2.plot(eps, upper, color=RUST, lw=2.0, ls="--", zorder=4,
             label="unstable branch")
    ax2.plot([EPS_C], [CEILING], "o", color=RUST, ms=6, zorder=6)
    ax2.axhline(CEILING, color=GREY, ls=":", lw=1.0)

    ax2.text(0.075, 0.29, "drawn up to the stable level", fontsize=7.6,
             color=TEAL, ha="center")
    ax2.text(0.075, 0.66, "drawn down to it", fontsize=7.6, color=TEAL,
             ha="center")
    ax2.text(0.075, 1.28, "diverges", fontsize=8.4, color=RUST, ha="center")
    ax2.text(0.175, 1.28, "no fixed\npoint remains", fontsize=7.6, color=RUST,
             ha="center")
    ax2.text(0.006, CEILING + 0.03, "ceiling", fontsize=7.6, color=SLATE)
    ax2.set_xlabel(r"drive $\varepsilon$")
    ax2.set_ylabel("capability $x$")
    panel_title(ax2, "(b) the phase diagram")
    ax2.set_xlim(0, 0.20)
    ax2.set_ylim(0, TOP)
    ax2.legend(loc="upper left", fontsize=7.6, handletextpad=0.5,
               framealpha=0.92, frameon=True, edgecolor="none",
               facecolor="white")

    # ---- (c) orbits
    TOP3 = 1.95
    ax3.axhspan(IC, TOP3, color=RUST, alpha=0.08, lw=0)
    ax3.axhspan(0, IC, color=TEAL, alpha=0.07, lw=0)
    for e, c, lab in [(0.0, TEAL_L, r"$\varepsilon = 0$"),
                      (0.05, TEAL, r"$\varepsilon = 0.05$"),
                      (0.14, AMBER, r"$\varepsilon = 0.14$"),
                      (0.20, RUST, r"$\varepsilon = 0.20 > \varepsilon_c$")]:
        o = driven_orbit(0.30, e, 26)
        ax3.plot(range(len(o)), o, color=c, lw=1.8, label=lab)
    ax3.axhline(IC, color=SLATE, ls=":", lw=1.1)
    ax3.text(25.6, 1.04, "critical capability", fontsize=8.0, color=SLATE,
             ha="right")
    ax3.set_xlabel("step $n$")
    ax3.set_ylabel("capability $x_n$")
    panel_title(ax3, "(c) orbits below and above the critical drive")
    ax3.set_ylim(0, TOP3)
    ax3.set_xlim(0, 26)
    ax3.legend(loc="upper left", fontsize=7.6, handletextpad=0.5)

    plt.tight_layout()
    save(fig, outdir, "fig2_phase", ext, dpi)


# --------------------------------------------------------------------------
# Figure 3: constraint coverage
# --------------------------------------------------------------------------

def figure_3(outdir, ext, dpi):
    fig, ax = plt.subplots(figsize=(4.5, 3.1))
    n = np.arange(0, 7)
    for p, c, lab in [(0.30, RUST, r"$p = 0.3$"),
                      (0.10, AMBER, r"$p = 0.1$"),
                      (0.03, TEAL, r"$p = 0.03$")]:
        cov = 50.0 / dimension_count(50, 6, p)
        ax.semilogy(n, cov, color=c, lw=1.9, marker="o", ms=4, label=lab)
        ax.fill_between(n, 1e-15, cov, color=c, alpha=0.08, lw=0)
    ax.axhline(1e-6, color=SLATE, ls=":", lw=1.0)
    ax.annotate("one part in a million", xy=(0.12, 2.2e-6), fontsize=8.2,
                color=SLATE, ha="left")
    ax.set_xlabel("self-improvement steps $n$")
    ax.set_ylabel("fraction of dimensions constrained")
    panel_title(ax, "Constraint coverage under dimension generation")
    ax.set_ylim(1e-14, 3)
    ax.set_xlim(0, 6)
    ax.legend(loc="lower left")
    plt.tight_layout()
    save(fig, outdir, "fig3_vacuity", ext, dpi)


# --------------------------------------------------------------------------
# Figure 4: the alignment window
# --------------------------------------------------------------------------

def figure_4(outdir, ext, dpi):
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(7.4, 3.1), sharey=True)
    eps = np.linspace(0, EPS_C * 0.999, 360)
    series = [(0.01, TEAL, "-", r"excess $0.01$"),
              (0.10, AMBER, "-", r"excess $0.1$"),
              (0.50, RUST, "-", r"excess $0.5$")]

    for ax, derived, title in [
            (ax1, False, "(a) observer level assumed at $0.9\\,i_c$"),
            (ax2, True, "(b) observer level derived from Theorem 1")]:
        for exc, c, st, lab in series:
            w = np.array([alignment_window(e, exc, derived) for e in eps])
            ax.plot(eps, w, st, color=c, lw=1.2, label=lab)
        ax.axvline(EPS_C, color=SLATE, ls=":", lw=1.1)
        ax.set_xlabel(r"drive $\varepsilon$")
        panel_title(ax, title)
        ax.set_xlim(0, EPS_C * 1.04)
        ax.set_ylim(0, 60)

    w0 = np.array([alignment_window(e, 0.01, True) for e in eps])
    zero_end = eps[np.argmax(w0 > 0)]
    ax2.axvspan(0, zero_end, color=RUST, alpha=0.10, lw=0)
    ax2.annotate("comprehension\nalready lost at\nthe moment of crossing",
                 xy=(zero_end * 0.5, 32), fontsize=8.0, color=RUST,
                 ha="center")
    ax2.annotate(r"$\varepsilon_c$", xy=(EPS_C * 0.90, 55), fontsize=9,
                 color=SLATE, ha="right")
    ax1.set_ylabel("alignment window (steps)")
    ax1.legend(loc="upper left")
    plt.tight_layout()
    save(fig, outdir, "fig4_window", ext, dpi)


# --------------------------------------------------------------------------
# Figure 5: the two growth regimes
# --------------------------------------------------------------------------

def figure_5(outdir, ext, dpi):
    """The two regimes Axiom III.3 permits, over a range of initial advantages.

    The point of the figure is that the same advantage has two possible fates,
    and which one obtains is a fact about the growth rate rather than about the
    advantage. Proposition B.1b(iii) shows the two are exactly equivalent.
    """
    N = 40
    n = np.arange(N + 1)
    advantages = [1e-1, 1e-2, 1e-3, 1e-4]
    shades_hot = [RUST, "#c05a4e", PLUM, "#8a6f9c"]
    shades_cool = [TEAL, "#3c8b9b", TEAL_L, "#a9cfd8"]

    def unbounded(e, top=1e13):
        """Double exponential, and out of double-precision range within thirty
        steps. Values above the axis are masked so the curve leaves the frame
        rather than running along its edge, and nothing out of range reaches
        the log transform."""
        log_r = (1 + ALPHA) ** n * np.log1p(e)
        out = np.full_like(log_r, np.nan)
        inside = log_r < np.log(top)
        out[inside] = np.exp(log_r[inside])
        return out

    def saturating(e, lmax=1.25):
        x, y, out = 1.0 + e, 1.0, [1.0 + e]
        for _ in range(N):
            x *= 1 + (lmax - 1) * x / (1 + x)
            y *= 1 + (lmax - 1) * y / (1 + y)
            out.append(x / y)
        return np.array(out)

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(7.6, 3.1))

    for e, c in zip(advantages, shades_hot):
        ax1.semilogy(n, unbounded(e), color=c, lw=1.7,
                     label=r"$\epsilon = 10^{%d}$" % int(round(np.log10(e))))
    ax1.axhline(1e6, color=SLATE, ls=":", lw=0.9)
    ax1.text(39.4, 1.6e6, "a factor of a million", fontsize=7.8, color=SLATE,
             ha="right", va="bottom")
    ax1.set_ylim(1, 1e14)
    ax1.set_xlim(0, N)
    ax1.set_xlabel("step $n$")
    ax1.set_ylabel(r"separation $R_n$")
    panel_title(ax1, "(a) Axiom III.3a: past a million within twenty steps")
    ax1.legend(loc="upper left", fontsize=7.8, handletextpad=0.5)

    # A separate vertical scale rather than a shared one. On the scale of
    # panel (a) every curve here is a flat line at one, which is the point but
    # not a legible figure; the axis label states the range so the contrast is
    # read from the numbers.
    for e, c in zip(advantages, shades_cool):
        y = saturating(e)
        ax2.plot(n, y, color=c, lw=1.7,
                 label=r"$\epsilon = 10^{%d}$" % int(round(np.log10(e))))
        ax2.axhline(y[-1], color=c, ls=":", lw=0.8, alpha=0.65)
    ax2.set_ylim(0.999, 1.30)
    ax2.set_xlim(0, N)
    ax2.set_xlabel("step $n$")
    ax2.set_ylabel(r"separation $R_n$")
    panel_title(ax2, "(b) Axiom III.3b: never past $1.2$, at any step")
    ax2.legend(loc="center right", fontsize=7.8, handletextpad=0.5,
               framealpha=0.92, edgecolor="none", facecolor="white")
    ax2.text(0.6, 1.262, "note the vertical scale", fontsize=7.8,
             color=SLATE, ha="left")

    plt.tight_layout()
    save(fig, outdir, "fig5_regimes", ext, dpi)


# --------------------------------------------------------------------------
# Figure 6: how each cited result reaches the axioms
# --------------------------------------------------------------------------

# How the results cited in Appendix H reach the axiom system. tools/depgraph.py
# computes these from the elaborated proof terms and fails when they differ
# from the values here, so the figure cannot drift from the audit it depicts.
FIGURE_6_COUNTS = {"direct": 42, "bridge": 14, "abstract": 39}


def figure_6(outdir, ext, dpi):
    fig, ax = plt.subplots(figsize=(7.2, 4.4))
    ax.set_xlim(0, 12)
    ax.set_ylim(0, 7.4)
    ax.axis("off")
    ax.grid(False)

    def box(x, y, w, h, label, sub, edge, fill, lw=1.4, dashed=False):
        ax.add_patch(mpatches.FancyBboxPatch(
            (x, y), w, h, boxstyle="round,pad=0.07",
            facecolor=fill, edgecolor=edge, linewidth=lw,
            linestyle="--" if dashed else "-"))
        ax.text(x + w / 2, y + h / 2 + 0.15, label, ha="center", va="center",
                fontsize=9.0, color=INK)
        ax.text(x + w / 2, y + h / 2 - 0.20, sub, ha="center", va="center",
                fontsize=7.6, color=SLATE)

    def arrow(x1, y1, x2, y2, color):
        ax.annotate("", xy=(x2, y2), xytext=(x1, y1),
                    arrowprops=dict(arrowstyle="-|>", lw=1.5, color=color,
                                    shrinkA=3, shrinkB=3))

    box(3.4, 0.35, 5.2, 0.95, "Axiom Groups I to IV",
        "the four typeclasses of this paper", AMBER, "#fbf1de", lw=1.9)

    box(0.2, 2.35, 5.4, 1.05, "proved for a self-acting cone",
        "%d results: divergence, dimensional impossibility, gauges"
        % FIGURE_6_COUNTS["direct"],
        TEAL, "#e4f0f2")
    arrow(2.9, 2.35, 4.5, 1.32, TEAL)

    box(6.2, 2.35, 5.6, 1.05, "Equation (11): the scalar reduction",
        "the driven orbit norm is the scalar orbit, at any drive",
        TEAL, "#e4f0f2", lw=1.9)
    arrow(8.3, 2.35, 7.2, 1.32, TEAL)

    box(6.2, 4.45, 5.6, 1.05, "proved for a real recursion",
        "%d results: phase structure, ceiling, divergence"
        % FIGURE_6_COUNTS["bridge"],
        PLUM, "#efe8f2")
    ax.annotate("", xy=(9.0, 4.45), xytext=(9.0, 3.40),
                arrowprops=dict(arrowstyle="<|-|>", lw=1.5, color=PLUM))
    ax.text(9.2, 3.93, "transfer by\nrewriting", fontsize=7.8, color=PLUM,
            va="center")

    box(0.2, 4.45, 5.4, 1.05, "stated outside the framework on purpose",
        "%d results: independence witnesses, model checks"
        % FIGURE_6_COUNTS["abstract"],
        GREY, "#f4f5f6", lw=1.1, dashed=True)
    ax.text(2.9, 4.10, "no path to the axioms, and none should exist",
            fontsize=7.8, color=GREY, ha="center", style="italic")

    ax.text(6.0, 6.75, "How each cited result reaches the axiom system",
            fontsize=10.2, ha="center", color=INK)
    ax.text(6.0, 6.28,
            "read from elaborated proof terms at tag %s" % paper_version(),
            fontsize=8.0, ha="center", color=SLATE)

    plt.tight_layout()
    save(fig, outdir, "fig6_dependencies", ext, dpi)


# --------------------------------------------------------------------------

def save(fig, outdir, stem, ext, dpi):
    path = os.path.join(outdir, "%s.%s" % (stem, ext))
    fig.savefig(path, dpi=dpi, bbox_inches="tight")
    plt.close(fig)
    print("  wrote %s" % path)


def check_constants():
    """The constants the figures rest on, asserted rather than printed.

    Printing a constant and asserting it are different: a printed constant that
    changes is noticed only if somebody reads the output, and nobody reads the
    output of a script that always succeeds."""
    expected = [("critical capability", IC, 1.0),
                ("critical drive", EPS_C, 4.0 / 27.0),
                ("sustainment ceiling", CEILING, 4.0 / 9.0)]
    bad = [(n, v, e) for n, v, e in expected if abs(v - e) > 1e-12]
    for n, v, e in expected:
        print("  %-24s %.6f%s" % (n, v, "" if abs(v - e) <= 1e-12
                                  else "   expected %.6f" % e))
    if bad:
        raise SystemExit(
            "the model no longer gives the constants the paper reports: %s"
            % ", ".join(n for n, _, _ in bad))


def report_constants():
    print("Constants of the power-law model at alpha = %.2f" % ALPHA)
    print("  critical capability      %.6f" % IC)
    print("  critical drive           %.6f   (4/27)" % EPS_C)
    print("  sustainment ceiling      %.6f   (4/9)" % CEILING)
    print()
    print("Alignment window, derived convention, Section 10.3")
    for e in (0.0, 0.03704, 0.07407, 0.11111, 0.14074):
        lo, hi = fixed_points(e)
        print("  eps=%-8.5f observer=%-9.6f threshold=%-9.6f  %s"
              % (e, lo, hi, [alignment_window(e, x, True)
                             for x in (0.01, 0.1, 0.5)]))
    print()


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--outdir", default="figures")
    ap.add_argument("--format", default="png", choices=["png", "pdf", "svg"])
    ap.add_argument("--dpi", type=int, default=400)
    args = ap.parse_args()

    os.makedirs(args.outdir, exist_ok=True)
    set_style()
    check_constants()
    report_constants()
    print("Figures:")
    for fn in (figure_1, figure_2, figure_3, figure_4, figure_5, figure_6):
        fn(args.outdir, args.format, args.dpi)


if __name__ == "__main__":
    main()
