"""Deterministic auxiliary checks of the classical test functions. No sampling of Hubbard states."""

import numpy as np
from scipy.linalg import expm
from scipy.integrate import quad
from itertools import product

pauli = np.array([[[0, 1], [1, 0]], [[0, -1j], [1j, 0]], [[1, 0], [0, -1]]], complex)
E = -0.5j * pauli
Id = np.eye(2)


def deriv(A, H):
    """Read the directional derivative from the upper block of an exponential."""
    Z = 0 * A
    return expm(np.block([[A, H], [Z, A]]))[: len(A), len(A) :]


def coeff2(A, H):
    Z = 0 * A
    return 2 * expm(np.block([[A, H, Z], [Z, A, H], [Z, Z, A]]))[: len(A), 2 * len(A) :]


def mixed(A, H, K):
    return (coeff2(A, H + K) - coeff2(A, H - K)) / 4


def moment(r):
    # Tensor equation for |Tr(G)|^2. Shift B_3 by h, differentiate
    # once in h and once in drift. The endpoint trace is cyclic.
    z = r * (1 + 1j)
    left = np.array([np.kron(a, Id) for a in E])
    right = np.array([np.kron(Id, a.conj()) for a in E])
    noise = z * left + z.conjugate() * right
    H = noise[2]
    Q = left[2] + right[2]
    K = z * z * left[2] + z.conjugate() ** 2 * right[2]
    A = sum(x @ x for x in noise) / 2
    m1 = np.trace(mixed(A, H, K))
    m2 = 2 * r * np.trace(coeff2(A, H)) - 2 * r * r * np.trace(deriv(A, H) @ Q)
    return abs(m1 - m2) / max(abs(m1), abs(m2), 1.0)


def sphere():
    rng = np.random.default_rng(50117)
    maxerr = 0.0
    for r in [0.57, 1.0, 3.0]:
        for k in range(16):
            v = rng.normal(size=2) + 1j * rng.normal(size=2)
            v /= np.linalg.norm(v)
            n = np.array([np.vdot(v, p @ v).real for p in pauli])
            # Independent generator evaluation on v* A v / (v* v)
            vals = np.r_[1.0, n]
            gen = np.zeros(4)
            for a in range(3):
                X = r * (1 + 1j) * E[a]
                y = X @ v
                t = X @ y
                mats = [Id, *pauli]
                first = 2 * np.array([np.vdot(v, p @ y).real for p in mats])
                second = 2 * np.array(
                    [(np.vdot(y, p @ y) + np.vdot(v, p @ t)).real for p in mats]
                )
                fields = np.eye(3)[a] - n * n[a] + np.cross(np.eye(3)[a], n)
                maxerr = max(
                    maxerr,
                    abs(first[0] / 2 - r * n[a] / 2),
                    np.max(abs(first[1:] - first[0] * n - r * fields)),
                )
                gen[0] += (second[0] - first[0] ** 2) / 4
                gen[1:] += 0.5 * (
                    second[1:]
                    - n * second[0]
                    - 2 * (first[1:] - first[0] * n) * first[0]
                )
            maxerr = max(maxerr, np.max(abs(gen - np.r_[r * r / 2, -2 * r * r * n])))
    return maxerr


def poly():
    # Extract the z^3 coefficient in the trace with one marked chirality.
    e = 0.0
    for a, b in product(range(3), repeat=2):
        e = max(e, abs(np.trace(E[a] @ E[b]) + 0.5 * (a == b)))
    return e


print("trace contraction", poly())
print(
    "rotation and drift identity, |Tr|^2 test, relative",
    max(moment(r) for r in [0.4, 0.97, 1.5, 2.2]),
)
print("sphere generator, absolute", sphere())
print("r 2E[(m^2-1)log norm], comparison integral for the bulk term")
for r in [2, 4, 8, 16, 32]:
    val = 2 * quad(lambda s: 1 - np.exp(-2 * r * r * s), 0, 1)[0] / 3
    exact = 2 / 3 * (1 + np.expm1(-2 * r * r) / (2 * r * r))
    assert abs(val - exact) < 1e-10
    print(r, f"{val:.9f}")
assert sphere() < 1e-11 and max(moment(r) for r in [0.4, 0.97, 1.5, 2.2]) < 1e-10
