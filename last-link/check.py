"""Exact finite controls for The last link. No third-party packages."""
from fractions import Fraction as F
from itertools import product
from math import isqrt


def require(condition, message):
    if not condition:
        raise ValueError(message)


def scale(q, A):
    return tuple(tuple(q * x for x in row) for row in A)


def mul(A, B):
    cols = list(zip(*B))
    return tuple(tuple(sum(x * y for x, y in zip(row, col)) for col in cols)
                 for row in A)


def norm(A):
    """A real matrix on complex Euclidean space. Check column orthogonality."""
    gram = mul(tuple(zip(*A)), A)
    n = len(gram)
    require(all(gram[i][j] == 0 for i in range(n) for j in range(n) if i != j),
            "This shortcut needs orthogonal columns")
    a = F(max(gram[i][i] for i in range(n)))
    q = F(isqrt(a.numerator), isqrt(a.denominator))
    require(q*q == a, "Irrational norm in rational test")
    return q


def examine(a, t, scalar=F(1)):
    require(0 < a <= t <= 1 and scalar != 0, "Outside the tested family")
    weights = [a, F(1), F(1), t]
    T = scale(scalar, tuple(tuple(weights[j] if i == j+1 else F(0)
                                  for j in range(5)) for i in range(5)))
    powers = [tuple(tuple(F(i == j) for j in range(5)) for i in range(5))]
    for _ in range(5):
        powers.append(mul(T, powers[-1]))
    moments = tuple(P[3][0] for P in powers)
    require(moments == (0, 0, 0, a*scalar**3, 0, 0), "Wrong observed entries")
    require(norm(powers[5]) == 0 and norm(powers[4]) > 0, "Wrong nilpotency order")
    require(norm(T) == abs(scalar) and norm(powers[2]) == scalar**2,
            "First or second norm changed")
    n3 = norm(powers[3])
    require(n3 == t*abs(scalar)**3, "Wrong cube norm")
    q = scale(1/norm(T), T)
    p = scale(1/n3, powers[3])
    require(norm(q) == norm(p) == 1, "Inadmissible witness")
    ordinary = abs(mul(q, powers[2])[3][0])
    lower = ordinary / norm(T)**2
    higher = abs(p[3][0])
    require((lower, higher) == (a, a/t), "Incorrect normalized values")
    return lower, higher, moments, ordinary


def main():
    half = F(1, 2)
    print("a     t     normalized ordinary   modified")
    for t in (half, F(3, 4), F(1)):
        left, right, _, _ = examine(half, t)
        print(f"{str(half):5} {str(t):5} {str(left):21} {right}")
    require(examine(half, half)[2] == examine(half, F(1))[2], "Moment mismatch")
    count = 0
    for i, j in product(range(1, 11), repeat=2):
        if i > j:
            continue
        a, t = F(i, 10), F(j, 10)
        for c in (F(1), F(-2), F(1, 3)):
            left, right, _, raw = examine(a, t, c)
            require(raw == c*c*a and left <= right, "Scale or bound mismatch")
            count += 1
    print(f"PASS. {count} rational scale checks. Lean covers the universal bounds.")


if __name__ == "__main__":
    main()
