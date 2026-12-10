"""Certify lower and upper sustainable prices for the seven maximal four-vertex graphs.

Lower witnesses list outgoing call masses in millionths, in increasing neighbor order.
Upper certificates use row-simplex bisection and exact linear feasibility in three
variables. Every leaf is checked at all vertices with integer arithmetic.
"""
from fractions import Fraction as F
from itertools import combinations, product
from math import lcm

from check_networks import ARCS, P, V, exposures, row_simplices


# A feasible routing, followed by the price to certify as an upper bound.
CASES = {
    0x1ff: ([[0, 389808, 110192], [389808, 0, 110192], [0, 389808, 110192], []], F(54176, 100000)),
    0x27f: ([[256040, 116923, 127037], [0, 256211, 243789], [500000], [500000]], F(58323, 100000)),
    0x2df: ([[0, 145848, 354152], [260395, 239605], [69619, 430381], [500000]], F(55161, 100000)),
    0x2fd: ([[217284, 282716], [0, 420949, 79051], [392241, 107759], [500000]], F(58661, 100000)),
    0x36f: ([[250000, 250000, 0], [321281, 178719], [321281, 178719], [500000]], F(53231, 100000)),
    0x3fc: ([[500000], [0, 500000, 0], [0, 500000, 0], [500000]], F(1, 2)),
    0x7ed: ([[250000, 250000], [250000, 250000], [0, 250000, 250000], [250000, 250000]], F(0)),
}


def witness(graph, weights):
    rows = [[F(0)] * 4 for _ in V]
    for i in V:
        neighbors = [j for k, (x, j) in enumerate(ARCS) if x == i and graph & (1 << k)]
        for j, w in zip(neighbors, weights[i], strict=True):
            rows[i][j] = F(w, 1_000_000)
        assert min(rows[i]) >= 0 and sum(rows[i]) <= P
    return min(exposures(rows))


def minor(rows, target):
    """Determinant of I-Q with the target row and column deleted."""
    rest = [i for i in V if i != target]
    (a, b, c), (d, e, f), (g, h, k) = [
        [int(i == j) - rows[i][j] for j in rest] for i in rest
    ]
    return a * (e*k - f*h) - b * (d*k - f*g) + c * (d*h - e*g)


def residuals(rows, upper):
    # By Cramer's rule each entry is affine in each row separately.
    return tuple(minor(rows, i) * (value - upper) for i, value in enumerate(exposures(rows)))


def separates(values, weights):
    return all(sum(w * f for w, f in zip(weights, v)) <= 0 for v in values)


def feasible_point(constraints, dimension):
    """Intersect half-spaces a.x <= b. On a violation, search its boundary.

    If the new intersection is nonempty, the segment from the current feasible
    point to any new feasible point crosses this boundary inside all earlier
    half-spaces. Eliminating one coordinate there reduces the dimension by one.
    """
    point = [F(0)] * dimension
    for index, (normal, bound) in enumerate(constraints):
        if sum(a*x for a, x in zip(normal, point)) <= bound:
            continue
        pivot = next((j for j, a in enumerate(normal) if a), None)
        if pivot is None:
            return None
        a = normal[pivot]
        sign = 1 if a > 0 else -1
        rest = [j for j in range(dimension) if j != pivot]
        restricted = [
            ([sign * (a*v[j] - v[pivot]*normal[j]) for j in rest],
             sign * (a*rhs - v[pivot]*bound))
            for v, rhs in constraints[:index]
        ]
        reduced = feasible_point(restricted, dimension - 1)
        if reduced is None:
            return None
        coordinate = (F(bound) - sum(normal[j]*x for j, x in zip(rest, reduced))) / a
        point = reduced[:pivot] + [coordinate] + reduced[pivot:]
    return point


def separator(values):
    # Eliminate the fourth weight using sum(weights) = 1.
    inequalities = [([-int(i == j) for j in range(3)], 0) for i in range(3)]
    inequalities.append(([1, 1, 1], 1))
    inequalities.extend(([v[j] - v[3] for j in range(3)], -v[3]) for v in values)
    point = feasible_point(inequalities, 3)
    if point is None:
        return None
    weights = point + [1 - sum(point)]
    scale = lcm(*(w.denominator for w in weights))
    integers = tuple(int(w * scale) for w in weights)
    assert min(integers) >= 0 and sum(integers) == scale and separates(values, integers)
    return integers


def upper_leaves(graph, upper):
    cells = row_simplices(graph)
    corners = list(product(*(range(len(row)) for row in cells)))
    fractions = [residuals([cells[i][c[i]] for i in V], upper) for c in corners]
    scale = lcm(*(f.denominator for row in fractions for f in row))
    initial = {c: tuple(int(f * scale) for f in row) for c, row in zip(corners, fractions)}
    separators = [tuple(int(i == j) for i in V) for j in V]

    def certify(cells, table):
        values = list(table.values())
        if any(separates(values, weights) for weights in separators):
            return 1
        weights = separator(values)
        if weights is not None:
            separators.append(weights)
            return 1
        if any(min(v) > 0 for v in values):
            raise ValueError("A vertex routing exceeds the proposed upper bound")
        edges = [(sum(abs(a-b) for a, b in zip(row[u], row[v])), i, u, v)
                 for i, row in enumerate(cells) for u, v in combinations(range(len(row)), 2)]
        _, i, u, v = max(edges)
        row = cells[i]
        midpoint = tuple((a+b)/2 for a, b in zip(row[u], row[v]))
        leaves = 0
        for end, other in ((u, v), (v, u)):
            half = row[:end] + (midpoint,) + row[end+1:]
            child = {}
            # Double the common scale. A bisected edge takes its endpoint sum.
            for corner, val in table.items():
                opposite = corner[:i] + (other,) + corner[i+1:]
                peer = table[opposite] if corner[i] == end else val
                child[corner] = tuple(a+b for a, b in zip(val, peer))
            leaves += certify(cells[:i] + (half,) + cells[i+1:], child)
        return leaves

    return certify(cells, initial)


if __name__ == "__main__":
    for graph, (weights, upper) in CASES.items():
        lower = witness(graph, weights)
        leaves = upper_leaves(graph, upper)
        assert 0 <= upper - lower < F(1, 100000)
        print(f"{graph:03x}  {lower} <= T(G) <= {upper}  ({leaves} leaves)", flush=True)
