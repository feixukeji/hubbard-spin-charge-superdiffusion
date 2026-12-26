"""Small-system canonical anticommutation relations, thermal and dynamical checks.
Run with OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python -IB hubbard.py
"""

import numpy as np
from scipy.sparse import csr_matrix, eye
from collections import defaultdict

errors = defaultdict(float)


def check(key, res, tol=2e-10):
    r = (
        np.max(np.abs(res.data), initial=0.0)
        if isinstance(res, csr_matrix)
        else np.max(np.abs(res))
    )
    assert np.isfinite(r) and r < tol, (key, r)
    errors[key] = max(float(r), errors[key])


def cross(x, y, a=2):
    b, c = (a + 1) % 3, (a + 2) % 3
    return x[b] @ y[c] - x[c] @ y[b]


class Box:
    def __init__(self, L, ring=False, ph=False):
        self.L = L
        self.ring = ring
        self.sites = range(L)
        self.bonds = range(L if ring else L - 1)
        d = 4**L
        self.d = d
        self.I = eye(d, format="csr")
        self.O = 0 * self.I

        def annihilate(m):
            # Modes are ordered by site. Count occupied modes before m for the sign.
            cols = [n for n in range(d) if (n >> m) & 1]
            rows = np.array(cols) - (1 << m)
            return csr_matrix(
                (
                    [(-1.0) ** (int(n).bit_count()) for n in (rows % (1 << m))],
                    (rows, cols),
                ),
                shape=(d, d),
            )

        c = [[annihilate(2 * x + s) for s in range(2)] for x in self.sites]
        if ph:
            for x in self.sites:
                c[x][1] = ((-1) ** x) * c[x][1].T.tocsr()

        def T(x, y):
            a, b, p, q = [
                c[x % L][s].T @ c[y % L][t] for s, t in [(0, 0), (1, 1), (0, 1), (1, 0)]
            ]
            return [(p + q) / 2, (p - q) / (2j), (a - b) / 2, (a + b) / 2]

        self.T = T
        S = self.S = [T(x, x) for x in self.sites]
        self.q = [s[3] - self.I * 0.5 for s in S]
        self.M = sum(s[2] for s in S)
        self.N = sum(self.q)
        self.V = sum(self.q[x] @ self.q[x] - S[x][2] @ S[x][2] for x in self.sites)
        self.h = []
        self.j = []
        for x in self.bonds:
            t = T(x, x + 1)
            self.h.append(-2 * (t[3] + t[3].T))
            self.j.append([-1j * (m - m.conj().T) for m in t])
        self.H0 = sum(self.h)
        self.J = sum(j[2] for j in self.j)
        self.P = sum(x * S[x][2] for x in self.sites)

    def H(self, U, mu=0, h=0):
        return self.H0 + U * self.V - 2 * mu * self.N - 2 * h * self.M

    def Y(self, U, w):
        return self.J * (w[0] / U) + sum(
            w[r - 1] * cross(self.S[i], self.S[(i + r) % self.L])
            for r in range(1, len(w) + 1)
            for i in (self.sites if self.ring else range(self.L - r))
        )


def derivative(H, A):
    return 1j * (H @ A - A @ H)


def dtest(B, U, mu):
    H = B.H(U, mu)
    S = B.S
    j = B.j
    L = B.L
    for x in B.sites:
        for a in range(3):
            left = j[x - 1][a] if x or B.ring else B.O
            right = j[x % L][a] if x < L - 1 or B.ring else B.O
            check("spin continuity", derivative(H, S[x][a]) - left + right)
        check(
            "charge continuity",
            derivative(H, B.q[x])
            - (j[x - 1][3] if x or B.ring else B.O)
            + (j[x][3] if x < L - 1 or B.ring else B.O),
        )

    def K(x, a):
        return B.T(x, x + 2)[a] + B.T(x + 2, x)[a] - 2 * S[(x + 1) % L][a]

    for x in B.bonds:
        for a in range(3):
            k = K(x, a) if B.ring or x < L - 2 else B.O
            z = K(x - 1, a) if B.ring or x else B.O
            A = cross(S[x], j[x], a) - cross(j[x], S[(x + 1) % L], a)
            bd = (
                B.O
                if B.ring
                else 2 * ((x == 0) * 1 * S[0][a] - (x == L - 2) * 1 * S[-1][a])
            )
            check("Dj", derivative(H, j[x][a]) - k + z + U * A - bd)
    if B.ring:
        w = [1.0, 0.375]
        rhs = B.O
        for x in B.sites:
            for r, v in enumerate([0.625, 0.375], 1):
                rhs = rhs + v * cross(
                    j[x], [S[(x + r + 1) % L][a] + S[(x - r) % L][a] for a in range(3)]
                )
        Y = B.Y(U, w)
        check("cutoff", derivative(H, Y) - rhs)
        check("trace JY", (B.J @ Y).diagonal().mean() / L - 1 / (4 * U))
        check(
            "trace YY",
            (Y @ Y).diagonal().mean() / L - np.dot(w, w) / 32 - 1 / (4 * U**2),
        )
    else:
        check("DP", derivative(H, B.P) - B.J)
        check(
            "edge DY",
            derivative(H, B.Y(U, [1.0] * (L - 1))) - (2 / U) * (S[0][2] - S[-1][2]),
        )
    if L % 2 == 0 or not B.ring:
        D = Box(L, B.ring, True)
        check("Shiba Hamiltonian", D.H(U, mu) - B.H(-U, 0, mu))
        for x in B.sites:
            check("Shiba q", D.S[x][2] - B.q[x])
        for x in B.bonds:
            check("Shiba j", D.j[x][2] - j[x][3])


def thermal(B, U, mu):
    """Compare the weighted open-chain overlap, polarization and thermal spectra."""
    L = B.L
    S = B.S
    H = B.H(U, mu)
    e, v = np.linalg.eigh(H.toarray())
    delta = e[None, :] - e[:, None]

    def eigen(A):
        return v.T @ (A @ v)

    def diag(A):
        return np.einsum("ij,ij->j", v, A @ v)

    J = eigen(B.J)
    Y = eigen(B.Y(U, [1.0] * (L - 1)))
    edge = diag(S[0][2] @ B.M)
    bulk = diag(B.M @ B.M) / L
    corr = diag(-B.P @ (S[0][2] - S[-1][2])) / L
    stat = (
        diag(
            sum(
                (k - i) * (S[i][0] @ S[k][0] + S[i][1] @ S[k][1])
                for k in B.sites
                for i in range(k)
            )
            + B.H0 / (4 * U)
        )
        / L
    )
    P = eigen(B.P)
    for beta in [0.01, 1.0, 4.0, 8.0]:
        p = np.exp(-beta * (e - e.min()))
        p /= p.sum()
        b = p @ edge
        ps = 1 / (1 + np.exp(-beta * U / 2) * np.cosh(beta * mu))
        floor = np.exp(-2 * beta) * ps / 4
        assert b + 1e-14 >= floor and p @ bulk + 1e-14 >= floor * np.exp(-2 * beta)
        g = np.broadcast_to(p[:, None], J.shape).copy()
        np.divide(
            p[:, None] - p[None, :], beta * delta, out=g, where=abs(beta * delta) > 1e-7
        )
        near = abs(beta * delta) <= 1e-7
        g[near] = ((p[:, None] + p[None, :]) / 2)[near]
        prod = J * Y.T / L
        ov = (p @ prod.sum(axis=1)).real
        du = (g * prod).sum().real
        check("endpoint overlap", ov - 2 * (p @ corr) / U)
        check("Duhamel static", du + p @ stat / beta)
        check(
            "Duhamel endpoint",
            du + 2 * (g * P * eigen(S[0][2] - S[-1][2]).T).sum() / (L * U),
        )
        check(
            "Duhamel multiplier",
            np.max(
                abs(
                    g
                    - (p[:, None] + p[None, :])
                    / 2
                    * np.divide(
                        np.tanh(beta * delta / 2),
                        beta * delta / 2,
                        out=np.ones_like(delta),
                        where=delta != 0,
                    )
                )
            ),
        )
        for t in [0.38, 2.14]:
            integ = t * np.exp(-0.5j * t * delta) * np.sinc(t * delta / (2 * np.pi))
            I = J * integ
            check("integrated current", I - P * (np.exp(-1j * t * delta) - 1))
            E = (p @ (abs(I) ** 2).sum(axis=1)) / L
            a = np.array([eigen(s[2]) for s in S])
            moment = (
                sum(
                    (x - y) ** 2
                    * np.sum(
                        p[:, None] * a[x] * a[y].T * (np.exp(1j * t * delta) - 1)
                    ).real
                    for x in B.sites
                    for y in B.sites
                )
                / L
            )
            check("second moment", moment - E)
            tri = t * 0.5 * np.sinc(t * delta / (2 * np.pi)) ** 2
            check("Kubo", np.sum(p[:, None] * abs(J) ** 2 * tri) / L - E / (2 * t))
        print(
            f"{L} {U:3g} {mu:5g} {beta:5g} {b:.9g} {floor:.9g} {2 * b / U:.9g} {2 * floor / abs(U):.9g} {ov:.9g} {du:.9g} {(p @ bulk):.9g}"
        )


def main():
    for L, ring in [(4, False), (5, False), (5, True), (6, True)]:
        for U in [-4, 2.5]:
            dtest(Box(L, ring), U, 0.37)
    print(
        "open L U mu beta edge lower_edge proxy_2edge/U lower_abs_proxy JY/L Duhamel/L bulk"
    )
    B = Box(4)
    for U, mu in [(u, 0.0) for u in [-8, -4, -2, 2, 4, 8]] + [(-4, 0.7), (4, -0.7)]:
        thermal(B, U, mu)
    print("maximum absolute residuals")
    for k, r in errors.items():
        print(f"{k}  {r:.3e}")


if __name__ == "__main__":
    main()
