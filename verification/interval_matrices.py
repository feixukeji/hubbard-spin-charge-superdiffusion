"""Low coefficients of the auxiliary matrix series, computed in open Fock space."""

from pathlib import Path
import runpy
import numpy as np
from scipy.sparse import kron, eye, csr_matrix

lib = runpy.run_path(str(Path(__file__).with_name("hubbard.py")))
Box, cross, D, check = (lib[k] for k in ["Box", "cross", "derivative", "check"])
e = [
    -0.5j * np.array(m)
    for m in [[[0, 1], [1, 0]], [[0, -1j], [1j, 0]], [[1, 0], [0, -1]]]
]


def comm(A, B):
    return A @ B - B @ A


def mat(v):
    return sum(kron(t, a, format="csr") for t, a in zip(e, v))


def cube(s, a):
    return sum((s[a] @ x @ x + x @ s[a] @ x + x @ x @ s[a]) / 3 for x in s)


def test(L, U):
    b = Box(L)
    H = kron(eye(2), b.H(U, 0.39), format="csr")

    def coeff(i, j):
        s = [sum(u[a] for u in b.S[i:j]) for a in range(3)]
        y = [
            sum(
                (
                    cross(b.S[x], b.S[z], a)
                    for x in range(i, j)
                    for z in range(x + 1, j)
                ),
                b.O,
            )
            + sum((b.j[x][a] / U for x in range(i, j - 1)), b.O)
            for a in range(3)
        ]
        z = [comm(y[(a + 1) % 3], y[(a + 2) % 3]) / 1j for a in range(3)]
        x = mat(s)
        w = mat(y) * 0.5
        l = (
            mat([z[a] / 4 - cube(s, a) / 12 for a in range(3)])
            - 1j * kron(eye(2), sum(t @ t for t in s), format="csr") / 24
        )
        return [
            eye(2 * b.d, format="csr"),
            x,
            w + x @ x * 0.5,
            l + (x @ w + w @ x) * 0.5 + x @ x @ x / 6,
        ]

    C = coeff(0, L)
    l = mat(b.S[0]) / U
    r = -mat(b.S[-1]) / U

    def end(x, j):
        return mat(
            [
                sum(
                    (
                        (1 if a1 == (a + 1) % 3 else -1)
                        * comm(b.S[x][a1], b.j[j][3 - a - a1])
                        for a1 in range(3)
                        if a1 != a
                    ),
                    b.O,
                )
                / (2j * U**2)
                for a in range(3)
            ]
        )

    check("degree 1", D(H, C[1]))
    check("degree 2", D(H, C[2]) - l - r)
    check(
        "degree 3",
        D(H, C[3])
        - l @ coeff(1, L)[1]
        - coeff(0, L - 1)[1] @ r
        - end(0, 0)
        + end(L - 1, L - 2)
        - U * l @ l
        + U * r @ r,
    )
    rods = {}
    for i in range(L - 1, -1, -1):
        for j in range(i + 1, L + 1):
            part = coeff(i, j)
            for k in range(i + 1, j):
                rest = coeff(k, j)
                for a in range(4):
                    for c in range(a + 1):
                        part[a] = part[a] - rods[i, k][c] @ rest[a - c]
            rods[i, j] = part
            for a in range(int(j - i == 1), min(4, j - i)):
                check("rod support", part[a])

    # Cyclic trace of tilings, including rods wrapping the last cut.
    def rot(A, n):
        # Moving modes through the cut also exchanges the two blocks of fermions.
        idx = np.arange(b.d)
        p = 2 * (n % L)
        f = ((idx << p) % b.d) + (idx >> (2 * L - p))
        f = np.argsort(np.r_[f, b.d + f])
        sign = np.array(
            [
                (-1.0)
                ** (
                    (int(i) >> (2 * L - p)).bit_count()
                    * (int(i) % 2 ** (2 * L - p)).bit_count()
                )
                for i in idx
            ]
        )
        sign = np.r_[sign, sign][f]
        return A[f][:, f].multiply(sign[:, None]).multiply(sign[None, :]).tocsr()

    def ptr(A):
        return (A[: b.d, : b.d] + A[b.d :, b.d :]).tocsr()

    if L >= 4:
        R = Box(L, True)
        for a in range(1, 4):
            t = C[a]
            for m in range(2, a + 1):
                for k in range(1, m):
                    for q in range(m, a + 1):
                        t = t + rot(rods[0, m][q] @ coeff(m, L)[a - q], -k)
            check("cyclic trace degree " + str(a), D(R.H(U, 0.39), ptr(t)))

        # The physical coefficients of a quaternionic auxiliary matrix.
        def parts(Q):
            a = Q[: b.d, : b.d]
            c = Q[: b.d, b.d :]
            d = Q[b.d :, : b.d]
            f = Q[b.d :, b.d :]
            return [(a + f) * 0.5, 1j * (c + d), d - c, 1j * (a - f)]

        def realpart(Q):
            s, *u = [(x + x.conj().T) * 0.5 for x in parts(Q)]
            return (kron(eye(2), s, format="csr") + mat(u)).tocsr()

        from functools import lru_cache

        O = kron(eye(2), b.O, format="csr")

        @lru_cache(None)
        def W(i, k, a):
            return (
                realpart(rods[i, k][a]) if 0 <= a <= 3 and k > i and k - i <= 3 else O
            )

        @lru_cache(None)
        def line(i, k, a):
            if a < 0:
                return O
            if i == k:
                return eye(2 * b.d, format="csr") if a == 0 else O
            return sum(
                (
                    W(i, j, q) @ line(j, k, a - q)
                    for j in range(i + 1, k + 1)
                    for q in range(min(3, a) + 1)
                ),
                O,
            )

        def endpoint(i, k, a, left):
            X = mat(b.S[i])
            if k - i == 1 and a in (2, 3):
                return (1 if left else -1) * realpart((X if a == 2 else X @ X) / U)
            if k - i == 2 and a == 3:
                return realpart(end(i, i) if left else -end(i + 1, i))
            return O

        ring = []
        for a in [2, 3, 4]:
            t = line(0, L, a)
            for m in range(2, 4):
                for k in range(1, m):
                    for q in range(m, min(a, 3) + 1):
                        t = t + rot(W(0, m, q) @ line(m, L, a - q), -k)
            X = ptr(t)
            check("Hermitian trace", X - X.conj().T)
            check("spin scalar", comm(X, R.M))
            if a < 4:
                check("Hermitian cyclic conservation", D(R.H(U, 0.39), X))
            ring.append(X)
        # Independent local insertion formula for R'_4.
        total = O
        residuals = []
        for m in range(2, 5):
            z4 = O
            for k in range(1, m):
                bond = kron(eye(2), b.h[k - 1], format="csr")
                for q in range(1, 4):
                    z4 = z4 + D(bond, W(0, k, q) @ W(k, m, 4 - q))
                    z4 = (
                        z4
                        + W(0, k, q) @ endpoint(k, m, 4 - q, True)
                        + endpoint(0, k, q, False) @ W(k, m, 4 - q)
                    )
            residuals.extend(parts(z4))
            for x in range(L):
                total = total + rot(z4, x)
        check("degree 4 residual", D(R.H(U, 0.39), ring[-1]) - ptr(total))

        # Marked J M moment at infinite temperature. For k=3 split off
        # spectator spins off each bond and the two endpoint terms.
        def tr(A):
            return A.diagonal().mean()

        distant = -sum(
            R.j[i][a] @ R.S[k][a]
            for i in R.bonds
            for k in R.sites
            if k not in (i, (i + 1) % L)
            for a in range(3)
        ) / (4 * U)
        JM = R.J @ R.M
        check(
            "marked distant pair",
            tr(JM @ distant) / (L / 8) ** 2 + (1 - 2 / L) / (2 * U),
        )
        levels, v = np.linalg.eigh(R.H(U, 0.39).toarray())
        for beta in [0.0, 1.0, 4.0]:
            p = np.exp(-beta * (levels - levels.min()))
            p /= p.sum()
            rho = (v * p) @ v.T

            def mean(A):
                return A.multiply(rho.T).sum()

            for Q in residuals:
                check("degree 4 centering", mean(Q))
            check("J-S summed", mean(R.J @ R.S[0][2]))
            check("stationarity of degree 4", mean(D(R.H(U, 0.39), ring[-1])))
            chi = mean(R.M @ R.M).real / L
            print(
                f"{U:5g} {beta:4g} {chi:.9g} {mean(JM @ ring[1]).real / (L * chi) ** 2:.9g} {tr(JM @ distant).real / (L / 8) ** 2:.9g}"
            )


print("ring L=4 mu=.39, U beta chi normalized_J_M_X3 tracial_distant")
for U in [4.0, -2.5]:
    for L in range(2, 5):
        test(L, U)
for k, v in lib["errors"].items():
    print(f"{k}  {v:.3e}")
