"""Exact open-chain checks of the finite-temperature cubic construction.
Run with python -IB, using only the adjacent hubbard.py.
"""

import runpy
from pathlib import Path
import numpy as np

lib = runpy.run_path(str(Path(__file__).with_name("hubbard.py")))
Box, cross, derivative, check = (
    lib[k] for k in ["Box", "cross", "derivative", "check"]
)


def jordan(x, y):
    return (x @ y + y @ x) * 0.5


def test(U, mu, beta):
    b = Box(4)
    H = b.H(U, mu)
    S = b.S
    J = b.j
    O = b.O
    e, v = np.linalg.eigh(H.toarray())
    p = np.exp(-beta * (e - e.min()))
    p /= p.sum()
    rho = (v * p) @ v.T

    def mean(A):
        return np.sum(A.multiply(rho.T))

    sites = b.sites
    bonds = b.bonds
    g = np.array([[mean(S[i][1] @ S[k][1]).real for k in sites] for i in sites])
    chi = g.sum() / b.L
    for i in bonds:
        for k in sites:
            for a in range(3):
                for c in range(3):
                    check(
                        "j-S symmetrized contractions", mean(jordan(J[i][a], S[k][c]))
                    )

    # Use a symmetric kernel that varies with the centre of the three sites.
    def G(i, j, k):
        return np.cos(0.32 * (i + j + k)) * np.exp(
            -0.07 * ((i - j) ** 2 + (j - k) ** 2 + (k - i) ** 2)
        )

    def F(x, k):
        return G(x, x + 1, k)

    def DG(x, y, k):
        return G(x + 1, y, k) - G(x, y, k)

    def K(x):
        return b.T(x, x + 2)[2] + b.T(x + 2, x)[2] - 2 * S[x + 1][2]

    L = [
        sum(
            np.sign(y - x) * G(x, y, k) * g[y, k]
            for y in sites
            if y != x
            for k in sites
        )
        for x in sites
    ]
    area = sum(
        G(i, j, k) * jordan(cross(S[i], S[j]), S[k][1])
        for i in sites
        for j in sites
        if i < j
        for k in sites
    )
    sub = sum(L[x] * S[x][0] for x in sites)
    cur = sum(F(x, k) * jordan(J[x][2], S[k][1]) for x in bonds for k in sites)
    P = (area - sub + cur / U) / (2 * chi)
    rhs = O
    principal = O
    ordered = O
    for x in bonds:
        coeff = 0.0
        for k in sites:
            for y in sites:
                if y in [x, x + 1]:
                    continue
                a = np.sign(y - x) * DG(x, y, k)
                term = jordan(cross(J[x], S[y]), S[k][1])
                rhs = rhs + a * term
                ordered = ordered + a * (term - g[y, k] * J[x][0])
                coeff += a * g[y, k]
        expected = sum(
            G(x + 1, x, k) * g[x, k] + G(x, x + 1, k) * g[x + 1, k] for k in sites
        )
        check("pair cancellation", coeff - L[x + 1] + L[x] - expected)
        principal = principal + expected * J[x][0]
        rhs = rhs - (L[x + 1] - L[x]) * J[x][0]
    check("ordered cubic", rhs - ordered - principal)
    for x in bonds:
        for i in sites:
            for j in range(i + 1, b.L):
                rhs = rhs + DG(x, i, j) * jordan(cross(S[i], S[j]), J[x][1])
        for k in bonds:
            rhs = rhs + (F(x, k + 1) - F(x, k)) / U * jordan(J[x][2], J[k][1])
    for k in sites:
        for x in range(b.L - 2):
            rhs = rhs + (F(x, k) - F(x + 1, k)) / U * jordan(K(x), S[k][1])
        rhs = rhs + 2 / U * jordan(
            F(0, k) * S[0][2] - F(b.L - 2, k) * S[-1][2], S[k][1]
        )
    check("cubic identity with boundary", derivative(H, P) - rhs / (2 * chi))
    print(f"{U:3g} {mu:5g} {beta:4g} {chi:.9g} {g[0, 1]:.9g}")


print("open L=4, U mu beta chi g01")
for U in [-4, 4]:
    for mu in [0, 0.7]:
        for beta in [0.1, 1.0, 3.0]:
            test(U, mu, beta)
for k, v in lib["errors"].items():
    print(f"{k}  {v:.3e}")
