"""Finite periodic dynamics. Exact spectral integrals and time integration by parts."""

import numpy as np
from pathlib import Path
import runpy
from numpy.polynomial.legendre import leggauss

lib = runpy.run_path(str(Path(__file__).with_name("hubbard.py")))
Box, check = lib["Box"], lib["check"]


def test(U):
    B = Box(4, True)
    H = B.H(U, 0.4)
    e, V = np.linalg.eigh(H.toarray())
    lam = e[:, None] - e[None, :]

    def transform(A):
        return V.T @ (A @ V)

    def ev(t):
        return np.exp(1j * t * lam)

    def primitive(t):
        return t * np.exp(0.5j * t * lam) * np.sinc(0.5 * t * lam / np.pi)

    T = 0.81
    t = 0.47
    Y = transform(B.Y(U, [1.0]))
    J = transform(B.J)
    G = Y * primitive(T) / T
    DG = 1j * lam * G
    check("averaged derivative", DG - Y * (ev(T) - 1) / T)
    q = [transform(B.S[x][2]) for x in B.sites]
    j = [transform(B.j[x][2]) for x in B.sites]
    M1, M2 = [transform(B.j[0][a]) for a in range(2)]
    Z1, Z2 = [transform(B.S[2][a] + B.S[3][a]) for a in range(2)]
    K1, K2 = [transform(B.j[1][a] - B.j[3][a]) for a in range(2)]
    for k in 2 * np.pi * np.arange(B.L) / B.L:
        Qk = sum(np.exp(1j * k * i) * x for i, x in enumerate(q))
        Jk = sum(np.exp(1j * k * i) * x for i, x in enumerate(j))
        check(
            "momentum continuity",
            (ev(t) - 1) * Qk - (np.exp(1j * k) - 1) * primitive(t) * Jk,
        )
    z, w = leggauss(28)

    def integral(h):
        return sum(y * h((x + 1) * T / 2) for x, y in zip(z, w)) * T / 2

    # The first factor is integrated, the second evolves up to the same time.
    def pair(s, A, C):
        return (primitive(s) * A) @ (ev(s) * C)

    lhs = integral(lambda s: ev(s) * (M1 @ Z2 - M2 @ Z1))
    rhs = (
        pair(T, M1, Z2)
        - pair(T, M2, Z1)
        - integral(lambda s: pair(s, M1, K2) - pair(s, M2, K1))
    )
    check("separated ends integration", lhs - rhs)
    for beta in [0.2, 1.0, 4.0]:
        p = np.exp(-beta * (e - e.min()))
        p /= p.sum()

        def ip(X, Y):
            return np.sum(p[:, None] * X.conj() * Y) / B.L

        A = primitive(t) * J
        check("average test vector", ip(G, ev(t) * J - J) + ip(DG, A))
        check(
            "Fejer spectral",
            ip(A, A)
            - t
            * t
            * np.sum(p[:, None] * abs(J) ** 2 * np.sinc(0.5 * t * lam / np.pi) ** 2)
            / B.L,
        )
        check(
            "Kubo area",
            integral(lambda s: (1 - s / T) * ip(J, ev(s) * J).real)
            - ip(primitive(T) * J, primitive(T) * J) / (2 * T),
        )
        j0 = transform(B.j[0][2])
        for k in 2 * np.pi * np.arange(B.L) / B.L:
            Jk = sum(np.exp(1j * k * i) * x for i, x in enumerate(j))
            check("fiber identity", ip(Jk, Jk) - B.L * ip(j0, Jk))


for U in [-4.0, 3.0]:
    test(U)
for k, v in lib["errors"].items():
    print(f"{k}  {v:.3e}")
