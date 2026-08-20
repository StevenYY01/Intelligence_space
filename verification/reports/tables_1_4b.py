"""REPORT ONLY. This script prints and does not assert. It cannot fail and its exit status carries no information. Do not use it as a check.

Completes B1: the alignment window when the human observer is itself a
driven subcritical system sustained at x_-(eps), rather than held at 0.9."""
import numpy as np

def psi(x,a): return x - x**(1.0+a)
def eps_c(a): return a*(1.0+a)**(-(1.0+a)/a)

def fixed_pts(a, eps, n=2_000_001):
    if eps == 0.0: return 0.0, 1.0
    xs = np.linspace(1e-12, 1-1e-12, n); f = psi(xs,a)-eps
    idx = np.where(np.sign(f[:-1])*np.sign(f[1:])<0)[0]
    out=[]
    for m in idx:
        lo,hi = xs[m],xs[m+1]
        for _ in range(200):
            mid=0.5*(lo+hi)
            if (psi(lo,a)-eps)*(psi(mid,a)-eps)<=0: hi=mid
            else: lo=mid
        out.append(0.5*(lo+hi))
    return (out[0], out[-1]) if len(out)==2 else (np.nan, np.nan)

def window(a, e0, eps, aH, theta=0.3, beta=0.5, nmax=100000):
    xm, xp = fixed_pts(a, eps)
    if not np.isfinite(xp): return np.nan
    x = xp*(1.0+e0)
    for n in range(nmax):
        if (aH/x)**beta < theta: return n
        x = x**(1.0+a) + eps
        if not np.isfinite(x): return np.nan
    return np.nan

print("Alignment window, theta=0.3, beta=0.5, regime III.3a")
print("Two conventions for the observer: fixed at 0.9, and derived as x_-(eps).")
print()
for a in [0.1, 0.5, 1.0]:
    ec = eps_c(a)
    print(f"alpha = {a}, eps_c = {ec:.6f}")
    print(f"{'eps':>9} {'x_-':>9} {'x_+':>9} | {'fixed 0.9':>26} | {'derived x_-':>26}")
    print(f"{'':>9} {'':>9} {'':>9} | {'e0=.01':>8}{'e0=.1':>9}{'e0=.5':>9} |"
          f"{'e0=.01':>8}{'e0=.1':>9}{'e0=.5':>9}")
    for eps in [0.0, 0.25*ec, 0.5*ec, 0.75*ec, 0.95*ec]:
        xm, xp = fixed_pts(a, eps)
        r1 = [window(a,e0,eps,0.9) for e0 in (0.01,0.1,0.5)]
        r2 = [window(a,e0,eps,xm)  for e0 in (0.01,0.1,0.5)]
        print(f"{eps:>9.5f} {xm:>9.6f} {xp:>9.6f} |"
              + "".join(f"{v:>8.0f}" if np.isfinite(v) else f"{'-':>8}" for v in r1)
              + " |" + "".join(f"{v:>8.0f}" if np.isfinite(v) else f"{'-':>8}" for v in r2))
    print()
