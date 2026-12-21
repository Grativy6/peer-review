"""Exact one-point check using only Python 3.9+ standard library.

Run python3 check.py. No downloaded data or network. This tests the
leading-order static two-mass tensor and a single change of observer.
It makes no claim that a hypersurface integrating a local strain exists.
"""
from itertools import combinations, product
from math import prod
from typing import NamedTuple


def check(label, got, expected):
    if got != expected:
        raise ValueError(f"{label}: got {got}, expected {expected}")
    print("OK ", label)


class Quad(NamedTuple):
    """Exact a + b sqrt(6)."""
    a: int
    b: int = 0

    def __add__(self, other):
        return Quad(self.a + other.a, self.b + other.b)

    def __sub__(self, other):
        return Quad(self.a - other.a, self.b - other.b)

    def __mul__(self, other):
        return Quad(self.a * other.a + 6 * self.b * other.b,
                    self.a * other.b + self.b * other.a)


zero, one, three, root = Quad(0), Quad(1), Quad(3), Quad(0, 1)
axes = range(4)
pairs = list(combinations(axes, 2))


def metric(x, y):
    return sum((x[i] * y[i] for i in range(1, 4)), zero) - x[0] * y[0]


def wedge(x, y, i, j):
    return x[i] * y[j] - x[j] * y[i]


def contract(x, u, y, v, C):
    # C diagonal on bivectors. Each wedge performs both antisymmetrizations.
    return sum((Quad(C[i, j]) * wedge(x, u, i, j) * wedge(y, v, i, j)
                for i, j in pairs), zero)


def section_4():
    # The source positions are z = +/-2, the field point has rho = sqrt(5).
    # Sum m*(r^2 I - 3 r r^T)/|r|^5. Mixed terms cancel by reflection.
    r2, h2 = 5, 4
    check("inside the open annulus", h2 < 2*r2 and r2 < 2*h2, True)
    numer = [r2+h2-3*k for k in (r2, h2, 0)]
    check("static numerator per mass", numer, [-6, -3, 9])
    e = [x//3 for x in numer]  # common positive normalization
    check("trace and determinant", (sum(e), prod(e)), (0, 6))
    # Index order 0, rho, z, phi. C_0i0i = e_i, C_ijij = -e_k.
    C = {(0, i): e[i-1] for i in range(1, 4)}
    C.update({(i, j): -e[6-i-j-1] for i, j in combinations(range(1, 4), 2)})
    # Diagonal bivector representation and B=0 imply off-diagonal Ricci=0.
    sig = (-1, 1, 1, 1)
    ric = [sum(sig[j]*C[tuple(sorted((i, j)))] for j in axes if j != i)
           for i in axes]
    check("vacuum traces", ric, [0]*4)

    # U and P below are sqrt(3) times the unit boosted time and phi axes.
    U = [three, zero, zero, root]
    P = [root, zero, zero, three]
    basis = [U, [zero, one, zero, zero], [zero, zero, one, zero], P]
    check("boosted tetrad Gram matrix", [metric(basis[i], basis[j])
          for i, j in product(axes, repeat=2)], [Quad((-3, 1, 1, 3)[i]) if i == j
          else zero for i, j in product(axes, repeat=2)])
    electric = []
    for i, j in product(range(1, 4), repeat=2):
        raw = contract(basis[i], U, basis[j], U, C)
        norm = 3 * (3 if i == j == 3 else 1)
        if i != j and raw != zero:
            raise ValueError("nonzero cross term")
        if raw.b or raw.a % norm:
            raise ValueError("unexpected nonintegral component")
        electric.append(raw.a // norm)
    check("all nine boosted electric components", electric,
          [-4, 0, 0, 0, 1, 0, 0, 0, 3])
    ep = electric[::4]
    check("boosted determinant", prod(ep), -12)

    # Second route, O diag(e) O^T. O has imaginary off-diagonal entries.
    c2, s2 = 3, 2
    x, y, z = e
    check("unit hyperbolic relation", c2-s2, 1)
    check("complex rotation, real diagonal", [c2*x-s2*y, c2*y-s2*x, z], ep)
    im_squared = c2*s2*(x-y)**2
    check("complex determinant", (ep[0]*ep[1]+im_squared)*ep[2], prod(e))
    # Principal strains k_i = numerators_i / sqrt(12).
    k = [-3, 12, 4]
    check("pointwise Gauss relation", [a*(sum(k)-a) for a in k],
          [12*value for value in ep])
    check("vacuum Hamiltonian", sum(i*j for i, j in combinations(k, 2)), 0)
    print(f"Normalized det E: {prod(e)} -> {prod(ep)}. det Q stays {prod(e)}.")


if __name__ == "__main__":
    section_4()

