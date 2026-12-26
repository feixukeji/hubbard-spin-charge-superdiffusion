"""Sector diagonalization on open chains. Normalization is grand canonical."""

import numpy as np
from itertools import combinations
from scipy.sparse import csr_matrix, kron, eye, diags


def states(L, n):
    """Return occupations minus one half and the open hopping matrix for one species."""
    masks = [sum(1 << x for x in xs) for xs in combinations(range(L), n)]
    index = {k: i for i, k in enumerate(masks)}
    rows = []
    cols = []
    for i, m in enumerate(masks):
        for x in range(L - 1):
            if (m >> x) & 3 in [1, 2]:
                rows.append(i)
                cols.append(index[m ^ (3 << x)])
    return ((np.array(masks)[:, None] >> np.arange(L)) & 1) - 0.5, csr_matrix(
        (-np.ones(len(rows)), (rows, cols)), shape=(len(masks),) * 2
    )


def solve(L, U, mu, beta):
    basis = [states(L, n) for n in range(L + 1)]
    levels = []
    data = []
    for n, (u, h) in enumerate(basis):
        for m, (v, k) in enumerate(basis):
            H = kron(h, eye(len(v))) + kron(eye(len(u)), k)
            H += diags(U * (u @ v.T).ravel() - mu * (m + n - L))
            spin = (n - m) / 2
            if n == m:
                e = np.linalg.eigvalsh(H.toarray())
                x = np.zeros_like(e)
            else:
                e, P = np.linalg.eigh(H.toarray())
                x = ((u[:, 0, None] - v[:, 0]).ravel() / 2) @ (P * P)
            levels.extend(e)
            data.extend(zip(x * spin, np.full_like(e, spin**2 / L)))
    a = -beta * np.array(levels)
    w = np.exp(a - a.max())
    return np.log(w.sum()) + a.max(), *(w @ np.array(data) / w.sum())


print("L U mu beta edge lower_deleteZ lower_exp bulk lower_bulk 2edge/U")
for U, mu, beta in [
    (-8.0, 0.0, 4.0),
    (-4.0, 0.4, 1.0),
    (4.0, 0.0, 1.0),
    (4.0, 0.0, 4.0),
]:
    prev = 0
    z1 = solve(1, U, mu, beta)[0]
    for L in range(1, 7):
        z, b, chi = solve(L, U, mu, beta)
        ps = 1 / (1 + np.exp(-beta * U / 2) * np.cosh(beta * mu))
        cut = ps * np.exp(z1 + prev - z) / 4
        lo = ps * np.exp(-2 * beta) / 4
        assert b >= cut * (1 - 1e-10) and cut >= lo and chi >= lo * np.exp(-2 * beta)
        print(
            L,
            U,
            mu,
            beta,
            *(
                f"{x:.10g}"
                for x in [b, cut, lo, chi, lo * np.exp(-2 * beta), 2 * b / U]
            ),
        )
        prev = z
