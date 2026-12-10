"""Checks for the Hadamard matrices of order 2^s q^2 (q = 3 mod 4 a prime power, 2^s || q+1).

Notation follows paper/main.tex.  N = 2^(s-1), zeta = exp(i pi / N), K = Q(zeta + 1/zeta).
An element of Q(zeta) is an integer coefficient vector of length N in the power basis
1, zeta, ..., zeta^(N-1) (zeta^N = -1) divided by a common denominator, and a quaternion
z1 + z2*i with z1, z2 in K(j) = Q(zeta) (j <-> zeta^(N/2)) is the pair (z1, z2).
All algebraic identities are checked in exact integer arithmetic.

Usage:
  verify.py identities S          exact level identities and the +-1 property of every entry
  verify.py full S p [e]          build H for q = p^e and check H^T H = 2^S q^2 I exactly
  verify.py spectral S p [e]      check the block correlations at every frequency (floating point FFT)
  verify.py shifts S p k          exact block correlations at the zero shift and k fixed nonzero shifts
  verify.py control S p           negative control: sigma negated on one class of lines; H^T H must fail
"""
import itertools
import sys

import numpy as np


# ---------------------------------------------------------------- arithmetic in Z[zeta]/(zeta^N + 1)
class Level:
    """Exact integer arithmetic.  Quantities with denominator 2 are stored doubled (names ending in 2)."""

    def __init__(self, s):
        assert s >= 2
        self.s, self.N = s, 2 ** (s - 1)
        self.M4 = self._phi_matrix()

    def mono(self, k):                      # zeta^k
        N = self.N
        k %= 2 * N
        out = np.zeros(N, dtype=np.int64)
        out[k % N] = 1 if k < N else -1
        return out

    def mul(self, a, b):                    # negacyclic product
        N = self.N
        r = np.convolve(a, b)
        out = r[:N].copy()
        out[:N - 1] -= r[N:]
        return out

    def conj(self, a):                      # zeta -> zeta^{-1}
        out = a.copy()
        out[1:] = -a[:0:-1]
        return out

    # quaternions (z1, z2) = z1 + z2 i, with i z = conj(z) i
    def qmul(self, a, b):
        return (self.mul(a[0], b[0]) - self.mul(a[1], self.conj(b[1])),
                self.mul(a[0], b[1]) + self.mul(a[1], self.conj(b[0])))

    def qconj(self, a):                     # conj(z1 + z2 i) = conj(z1) - z2 i
        return (self.conj(a[0]), -a[1])

    def re2(self, a):                       # 2 Re(a), an element of K inside Q(zeta)
        return a[0] + self.conj(a[0])

    def norm(self, a):
        return self.mul(a[0], self.conj(a[0])) + self.mul(a[1], self.conj(a[1]))

    def is_const(self, x, value):
        return x[0] == value and not x[1:].any()

    def _phi_matrix(self):
        """4*Phi as an integer matrix acting on the 2N coefficients of (z1, z2).

        Phi lists the coordinates in the Q-basis b_m, b_m i, b_m j, b_m k of the quaternions over K,
        b_m = (zeta^m + zeta^(1-m))/(1+zeta), m = 1..N/2.  For x in K the b_m-coordinate is
        Tr_{K/Q}(gamma x b_m) = (1/2)[zeta^0]((zeta^m + zeta^-m + zeta^(m-1) + zeta^(1-m)) x) (Lemma 1).
        z1 + z2 i = x1 + x2 i + y1 j - y2 k, where z = x + y j and j <-> zeta^(N/2).
        """
        N = self.N
        jj = self.mono(N // 2)
        ws = [self.mono(m) + self.mono(-m) + self.mono(m - 1) + self.mono(1 - m) for m in range(1, N // 2 + 1)]
        cols = []
        for comp in (0, 1):
            for k in range(N):
                z = self.mono(k)
                x2 = z + self.conj(z)                       # 2x
                y2 = self.mul(-jj, z - self.conj(z))        # 2y
                parts = (x2, 0 * x2, y2, 0 * y2) if comp == 0 else (0 * x2, x2, 0 * y2, -y2)
                cols.append([self.mul(w, part)[0] for part in parts for w in ws])   # 4 c_m = [zeta^0](w * 2x)
        return np.array(cols, dtype=np.int64).T

    def phi8(self, a2):                     # 8 Phi(a) from a2 = 2a
        return self.M4 @ np.concatenate(a2)

    def gamma_elt(self, a, b):              # eps^a i^b, eps <-> zeta
        z = np.zeros(self.N, dtype=np.int64)
        return (self.mono(a), z) if b == 0 else (z, self.mono(a))

    def gamma(self):
        return [(a, b) for a in range(2 * self.N) for b in (0, 1)]

    def data(self):
        """tau0, 2*a0, Sigma', V of the construction (all integral)."""
        N = self.N
        one = self.mono(0)
        zero = np.zeros(N, dtype=np.int64)
        h = sum(((-1) ** k) * self.mono(k) for k in range(N))         # 2/(1+zeta)
        sgm = sum(self.mono(k) for k in range(N))                     # 2/(1-zeta)
        assert self.is_const(self.mul(one + self.mono(1), h), 2)
        assert self.is_const(self.mul(one - self.mono(1), sgm), 2)
        tau0 = (one, h)                                               # 1 + 2(1+eps)^{-1} i
        a0_2 = (self.mul(one - self.mono(1), h), zero)                # 2(1-eps)(1+eps)^{-1}
        sig = (sgm, sgm.copy())                                       # 2(1-eps)^{-1}(1+i)
        syl = np.array([[1]])                                         # Sylvester matrix of order N/2
        while syl.shape[0] < N // 2:
            syl = np.block([[syl, syl], [syl, -syl]])
        gs = []
        for row in syl:
            g = sum(int(row[m]) * self.mono(2 * m) for m in range(N // 2))
            gs += [g, self.mul(self.mono(1), g)]
        V = [(g, zero) for g in gs] + [(zero, g) for g in gs]          # G and G i
        return tau0, a0_2, sig, V

    def entry_vectors(self):
        """For each v in V: 8 Phi(g v (tau0 +- a0)) for g in Gamma, and 8 Phi(Sigma' v a0)."""
        tau0, a0_2, sig, V = self.data()
        wp2 = (2 * tau0[0] + a0_2[0], 2 * tau0[1] + a0_2[1])
        wm2 = (2 * tau0[0] - a0_2[0], 2 * tau0[1] - a0_2[1])
        table, origin = {}, []
        for vi, v in enumerate(V):
            for sign, w2 in ((1, wp2), (-1, wm2)):
                vw2 = self.qmul(v, w2)
                for g in self.gamma():
                    table[g, vi, sign] = self.phi8(self.qmul(self.gamma_elt(*g), vw2))
            origin.append(self.phi8(self.qmul(self.qmul(sig, v), a0_2)))
        return table, origin


def identities(s):
    L = Level(s)
    N = L.N
    tau0, a0_2, sig, V = L.data()
    gN = 2 * L.mono(0) + L.mono(1) + L.mono(-1)                     # N gamma = 2 + zeta + 1/zeta
    ok = {}
    # Lemma 1: (4 Phi)^T (4 Phi) = 16 B on the coefficient basis, B(u,w) = Tr_{K/Q}(gamma Re(conj(u) w))
    # and 16 B = 16 (N/2) (1/N) [zeta^0](N gamma * 2Re/2) = 4 [zeta^0](N gamma * 2Re).
    basis = [(L.mono(k), 0 * L.mono(0)) for k in range(N)] + [(0 * L.mono(0), L.mono(k)) for k in range(N)]
    B16 = np.array([[4 * L.mul(gN, L.re2(L.qmul(L.qconj(u), w)))[0] for w in basis] for u in basis])
    ok["Lemma 1 (Phi isometry)"] = np.array_equal(L.M4.T @ L.M4, B16)
    # identities used in the proof (2a0 is stored; Tr_{K/Q} x = (N/2)[zeta^0]x on K)
    ok["<tau0,a0> = 0"] = not L.re2(L.qmul(L.qconj(tau0), a0_2)).any()
    ok["gamma(N(tau0)+N(a0)) = 8/N"] = L.is_const(L.mul(gN, 4 * L.norm(tau0) + L.norm(a0_2)), 32)
    ok["gamma N(Sigma') N(a0) = 8/N"] = L.is_const(L.mul(gN, L.mul(L.norm(sig), L.norm(a0_2))), 32)
    ysum = [sum(L.gamma_elt(c // 2, c % 2)[t] for c in range(2 * N)) for t in (0, 1)]
    ok["Sigma' = sum of Y_c"] = all(np.array_equal(ysum[t], sig[t]) for t in (0, 1))
    tr4 = np.array([[N * L.re2(L.qmul(L.qconj(v), w))[0] for w in V] for v in V])   # 4 Tr_{K/Q} Re
    ok["Tr Re(conj(v) v') = (N^2/4) delta"] = np.array_equal(tr4, N * N * np.eye(2 * N, dtype=np.int64))
    table, origin = L.entry_vectors()
    ok["all entries +-1"] = all((np.abs(x) == 8).all() for x in list(table.values()) + origin)
    print("s=%d (N=%d): " % (s, N) + "; ".join("%s: %s" % kv for kv in ok.items()))
    return all(ok.values())


# ---------------------------------------------------------------- the finite field F_{q^2}, q = p^e
def field_logs(p, n):
    """Return {element of F_{p^n} as an n-tuple: discrete log} for a primitive polynomial found by search."""
    m = p ** n - 1
    primes = [r for r in range(2, m + 1) if m % r == 0 and all(r % d for d in range(2, int(r ** .5) + 1))]

    def mulmod(x, y, f):
        r = [0] * (2 * n - 1)
        for i, u in enumerate(x):
            if u:
                for j, v in enumerate(y):
                    r[i + j] = (r[i + j] + u * v) % p
        for k in range(2 * n - 2, n - 1, -1):
            c = r[k]
            if c:
                for j in range(n):
                    r[k - n + j] = (r[k - n + j] - c * f[j]) % p
        return tuple(r[:n])

    def power(x, k, f):
        res = tuple([1] + [0] * (n - 1))
        while k:
            if k & 1:
                res = mulmod(res, x, f)
            x = mulmod(x, x, f)
            k >>= 1
        return res

    X = tuple([0, 1] + [0] * (n - 2))
    one = tuple([1] + [0] * (n - 1))
    for f in itertools.product(range(p), repeat=n):        # x^n = -(f0 + f1 x + ...); f is the low part
        if f[0] == 0:
            continue
        if power(X, m, f) == one and all(power(X, m // r, f) != one for r in primes):
            logs, w = {}, one
            for k in range(m):
                logs[w] = k
                w = mulmod(w, X, f)
            return logs
    raise ValueError("no primitive polynomial")


def blocks(s, p, e=1, flip_class=None):
    """Return f with f[v, c][x] = Phi_c(F_v(x)), x in F_{q^2} = (Z/p)^(2e), and q.

    flip_class (negative control): negate sigma on one class of lines, so that class contributes -Y_c.
    """
    L = Level(s)
    N = L.N
    q = p ** e
    if (q + 1) % (2 ** s) or ((q + 1) // 2 ** s) % 2 == 0:
        raise ValueError("need 2^s || q+1")
    D = 2 * N
    k = (q + 1) // D
    # sigma on the representatives z^r, r = 0..q: class c = r mod 2N; Y(z^(2N m + c)) = (-1)^m Y_c.
    # In each class put sigma(z^(2Nm+c)) = (-1)^m * (+1 for the first (nu+1)/2 values of m, nu = (q+1)/2^s, -1 after),
    # so that the class contributes ((nu+1)/2 - (nu-1)/2) Y_c = Y_c.
    sgn = [0] * (q + 1)
    for c in range(D):
        for m in range(k):
            sgn[D * m + c] = (-1) ** m * (1 if m < (k + 1) // 2 else -1)
            if c == flip_class:
                sgn[D * m + c] *= -1
    table8, origin8 = L.entry_vectors()
    table = {key: (val // 8).astype(np.int8) for key, val in table8.items()}
    n = 2 * e
    f = np.zeros((D, D) + (p,) * n, dtype=np.int8)
    for vi in range(D):
        f[(vi, slice(None)) + (0,) * n] = (origin8[vi] // 8).astype(np.int8)
    for x, R in field_logs(p, n).items():
        # x = z^R; Y(z^R) = eps^floor(R/2) i^(R mod 2); sigma(z^R) = eta(z^((q+1)u)) sigma(z^r), R = (q+1)u + r
        Y = ((R // 2) % (2 * N), R % 2)
        sg = (-1) ** (R // (q + 1)) * sgn[R % (q + 1)]
        for vi in range(D):
            f[(vi, slice(None)) + x] = table[Y, vi, sg]
    assert set(np.unique(f)) <= {-1, 1}
    return f, q


def full(s, p, e=1, flip_class=None):
    f, q = blocks(s, p, e, flip_class)
    D = f.shape[0]
    n = 2 * e
    pts = list(itertools.product(range(p), repeat=n))
    idx = {x: i for i, x in enumerate(pts)}
    order = D * q * q
    H = np.zeros((order, order), dtype=np.float64)
    for xi, x in enumerate(pts):            # row (x, c), column (x', v): Phi_c(F_v(x' - x))
        for xpi, xp in enumerate(pts):
            d = tuple((a - b) % p for a, b in zip(xp, x))
            H[xi * D:(xi + 1) * D, xpi * D:(xpi + 1) * D] = f[(slice(None), slice(None)) + d].T
    G = H.T @ H                              # integers below 2^53: exact in float64
    ok = np.array_equal(G, order * np.eye(order))
    tag = "" if flip_class is None else " [control: sigma negated on line class %d]" % flip_class
    print("s=%d q=%d order %d%s: entries +-1: %s; H^T H = %d I exactly: %s"
          % (s, q, order, tag, bool(np.isin(H, (-1, 1)).all()), order, ok))
    return ok


def spectral(s, p, e=1):
    f, q = blocks(s, p, e)
    D = f.shape[0]
    n = 2 * e
    axes = tuple(range(1, n + 1))
    tot, target, worst = q * q, D * q * q, 0.0
    chunks = max(1, int(np.ceil(tot * D * D * 16 / 2.5e8)))
    for sel in np.array_split(np.arange(tot), chunks):
        Fh = np.empty((D, D, len(sel)), dtype=np.complex128)
        for v in range(D):
            Fh[v] = np.fft.fftn(f[v].astype(float), axes=axes).reshape(D, tot)[:, sel]
        T = np.einsum('ucy,vcy->yuv', np.conj(Fh), Fh)
        worst = max(worst, float(np.abs(T - target * np.eye(D)[None]).max()))
    ok = worst < 1e-6
    print("s=%d q=%d order %d: Gram of transformed blocks = %d I at all %d frequencies: %s (max deviation < 1e-6: %s)"
          % (s, q, D * tot, target, tot, ok, worst < 1e-6))
    return ok


def shifts(s, p, k):
    f, q = blocks(s, p, 1)
    D = f.shape[0]
    rng = np.random.default_rng(20261210)
    sh = [(0, 0)] + [tuple(int(t) for t in rng.integers(0, p, 2)) for _ in range(k)]
    sh = [d for i, d in enumerate(sh) if i == 0 or d != (0, 0)]
    ok = True
    for d in sh:
        C = np.zeros((D, D))
        for c in range(D):
            A = f[:, c].reshape(D, -1).astype(np.float32)
            B = np.roll(f[:, c], shift=(-d[0], -d[1]), axis=(1, 2)).reshape(D, -1).astype(np.float32)
            C += (A @ B.T).astype(np.float64)      # partial sums below 2^24: exact in float32
        want = D * q * q * np.eye(D) if d == (0, 0) else np.zeros((D, D))
        ok &= bool(np.array_equal(C, want))
    print("s=%d q=%d order %d: exact block correlations at shifts %s: %s" % (s, q, D * q * q, sh, ok))
    return ok


if __name__ == "__main__":
    cmd, s = sys.argv[1], int(sys.argv[2])
    if cmd == "identities":
        good = identities(s)
    elif cmd == "full":
        good = full(s, int(sys.argv[3]), int(sys.argv[4]) if len(sys.argv) > 4 else 1)
    elif cmd == "control":                  # must report False: the sign condition on sigma is needed
        good = not full(s, int(sys.argv[3]), 1, flip_class=0)
    elif cmd == "spectral":
        good = spectral(s, int(sys.argv[3]), int(sys.argv[4]) if len(sys.argv) > 4 else 1)
    elif cmd == "shifts":
        good = shifts(s, int(sys.argv[3]), int(sys.argv[4]))
    else:
        raise SystemExit(__doc__)
    sys.exit(0 if good else 1)
