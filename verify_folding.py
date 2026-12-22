"""Finite coefficient certificate for rational folding at radius one.

Run with Python 3.10+. Only the standard library is required.
Appendix A of the manuscript proves why all 510 windows suffice for arbitrary words.
"""

from fractions import Fraction
from functools import cache
from itertools import product
from math import prod


# Each row gives (k, power of s, order of primitive roots, multiplicity).
FACTORS = (
    (Fraction(1, 2), 1, 3, 2),
    (1, 1, 1, 1),
    (1, 1, 9, 1),
    (1, 3, 1, 2),
    (1, 5, 1, 1),
    (1, 7, 3, 1),
)
ORDER = 8
ONE = (1,) + (0,) * ORDER
Z = (0, 1) + (0,) * (ORDER - 1)


def root_sum(order, power):
    """Sum of power-th powers over primitive roots of the given order."""
    if order == 1:
        return 1
    if order in (3, 9):
        return order * (power % order == 0) - (order//3) * (power % (order//3) == 0)
    raise ValueError(order)


def scale(a, k):
    return tuple(k*x for x in a)


def add(a, b):
    return tuple(x+y for x, y in zip(a, b))


def multiply(a, b):
    return tuple(sum(a[j]*b[i-j] for j in range(i+1)) for i in range(ORDER+1))


def inverse(a):
    """Reciprocal of a formal series with constant term one."""
    if a[0] != 1:
        raise ValueError("Invalid constant term")
    b = [1]
    for i in range(1, ORDER+1):
        b.append(-sum(a[j]*b[i-j] for j in range(1, i+1)))
    return tuple(b)


def logarithm(a):
    """Solve a (log a)' = a' coefficient by coefficient."""
    if a[0] != 1:
        raise ValueError("Invalid constant term")
    b = [0]
    for i in range(1, ORDER+1):
        b.append(a[i] - sum(Fraction(j, i)*b[j]*a[i-j] for j in range(1, i)))
    return tuple(b)


@cache
def parameters(k):
    """Compute t=z/P and (log P)/2 to degree eight."""
    p = ONE
    numerator = scale(multiply(Z, Z), -(1-k)**2)
    for _ in range(ORDER//2):
        p = add(ONE, multiply(numerator, inverse(p)))
    return multiply(Z, inverse(p)), scale(logarithm(p), Fraction(1, 2))


@cache
def local_coefficient(k, x):
    """Return the solution r and the log coefficient at degree len(x)."""
    if not x:
        return ONE, 0
    t, half_log_p = parameters(k)
    next_r, _ = local_coefficient(k, x[1:])
    h = scale(multiply(t, next_r), x[0])
    den = add(ONE, scale(h, -k))
    r = add(ONE, multiply(h, inverse(den)))
    j = len(x)
    return r, half_log_p[j] + logarithm(den)[j]


def coefficient(x):
    """Coefficient of s^len(x) summed over the prescribed factors."""
    result = 0
    for k, power, order, multiplicity in FACTORS:
        if len(x) % power == 0:
            j = len(x) // power
            _, value = local_coefficient(k, x[:j])
            result += multiplicity * root_sum(order, j) * value
    return result


def target(x):
    """The pointwise bound before adding the difference of potentials."""
    j = len(x)
    if j <= 3:
        return 0
    d = tuple(int(a == b) for a, b in zip(x, x[1:]))
    n1 = d[0]*d[1]
    if j == 4:
        return -4*n1
    if j == 5:
        return 128*n1
    n3 = d[0]*d[3]
    if j == 6:
        return 128*n1 - 8*n3
    if j == 7:
        return 128*(n1+n3)
    n5 = d[0]*d[5]
    n0_or_na = int(d[:6] in ((0, 0, 0, 0, 0, 0), (1, 0, 1, 0, 1, 0)))
    return 128*(n1+n3) - n5 - n0_or_na


def verify_degree(j):
    """Construct a potential and check its inequality on every edge."""
    edges = []
    for x in product((1, -1), repeat=j):
        value = coefficient(x)
        edges.append((x[:-1], x[1:], value - target(x)))
    potential = {u: 0 for u, _, _ in edges}
    for _ in range(len(potential)-1):
        for u, v, excess in edges:
            potential[v] = max(potential[v], potential[u] + excess)

    for u, v, excess in edges:
        difference = potential[v] - potential[u]
        if excess > difference or (j <= 4 and excess != difference):
            raise ArithmeticError(f"Degree {j} failed on {u} -> {v}")
    print(f"degree {j}, windows {len(edges)}, maximum potential {max(potential.values())}")
    return len(edges)


if __name__ == "__main__":
    dimension = prod((multiplicity+1)**root_sum(order, 0)
                     for _, _, order, multiplicity in FACTORS)
    count = sum(verify_degree(j) for j in range(1, ORDER+1))
    if dimension != 27648 or count != 510:
        raise ArithmeticError("Unexpected dimension or number of windows")
    print(f"Verified {count} windows for dimension {dimension}.")
