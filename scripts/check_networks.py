"""Exact first-hit checks, with a continuous routing search on every four-vertex digraph.

Run with --certificates to print a cycle order for each labelled feasible graph.
The 12-bit mask uses non-loop arcs in lexicographic (source, destination) order.
"""

import argparse
from fractions import Fraction as F
from functools import cache
from itertools import combinations, permutations

P = F(1, 2)
PRICE = F(7, 8)
V = range(4)
ARCS = tuple(permutations(V, 2))


def first_hits(rows, target):
    """Solve H[target] = 1, H[i] = Q[i] dot H otherwise, by rational elimination."""
    n = len(rows)
    matrix = [[F(i == j) - (0 if i == target else rows[i][j])
               for j in range(n)] + [F(i == target)] for i in range(n)]
    for k in range(n):
        pivot = next(i for i in range(k, n) if matrix[i][k])
        matrix[k], matrix[pivot] = matrix[pivot], matrix[k]
        matrix[k] = [x / matrix[k][k] for x in matrix[k]]
        for i in range(n):
            if i != k:
                multiple = matrix[i][k]
                matrix[i] = [x - multiple * y for x, y in zip(matrix[i], matrix[k])]
    h = [row[-1] for row in matrix]
    assert h[target] == 1
    assert all(h[i] == sum(q * x for q, x in zip(row, h))
               for i, row in enumerate(rows) if i != target)
    return h


def exposures(rows):
    return [sum(first_hits(rows, i)) - 1 for i in range(len(rows))]


def uniform_rows(neighbors):
    return [tuple(P / len(peers) if j in peers else F(0) for j in range(len(neighbors)))
            for peers in neighbors]


def examples():
    cycle3 = exposures(uniform_rows([[1], [2], [0]]))
    random3 = exposures(uniform_rows([[1, 2], [0, 2], [0, 1]]))
    assert cycle3 == [F(3, 4)] * 3
    assert random3 == [F(2, 3)] * 3
    path = exposures(uniform_rows([[1], [2], [3], []]))
    pairs = exposures(uniform_rows([[1], [0], [3], [2]]))
    # Delete 1 -> 2 from 0 -> 1 -> 2 -> 3 -> 0.
    broken = exposures(uniform_rows([[1], [], [3], [0]]))
    assert path == [0, P, F(3, 4), PRICE]
    assert pairs == [P] * 4
    assert broken == [F(3, 4), PRICE, 0, P]
    for name, values in [('3-cycle', cycle3), ('3-uniform', random3), ('path', path),
                         ('two pairs', pairs), ('broken cycle', broken)]:
        print(name, ', '.join(map(str, values)))


def mask(arcs):
    return sum(1 << ARCS.index(edge) for edge in arcs)


def cycles():
    for tail in permutations(range(1, 4)):
        order = (0,) + tail
        successors = dict(zip(order, order[1:] + (0,)))
        assert exposures(uniform_rows([[successors[i]] for i in V])) == [PRICE] * 4
        yield mask(successors.items()), order


def row_simplices(graph):
    """Full row mass dominates smaller mass entrywise for fixed target first hits."""
    rows = []
    for i in V:
        vertices = [tuple(P if k == j else F(0) for k in V) for j in V
                    if i != j and graph & mask([(i, j)])]
        rows.append(tuple(vertices) or ((F(0),) * 4,))
    return tuple(rows)


def target_upper(rows, target):
    """Upper Bellman iteration, relaxing the common row selection across targets.

    H <= 1. Every admissible row in a cell is a convex combination of its vertices.
    Thus each update from above bounds every solution of the first-hit linear equations
    throughout that cell. Any finite iteration suffices for a strict exclusion.
    """
    h = (F(1),) * 4
    for _ in range(8):
        updated = tuple(F(1) if i == target else
                        max(sum(q * x for q, x in zip(vertex, h)) for vertex in rows[i])
                        for i in V)
        if updated == h or sum(updated) - 1 < PRICE:
            return sum(updated) - 1
        h = updated
    return sum(h) - 1


def exclude(rows):
    """Bisect a row simplex on its longest edge until a column misses the price."""
    if any(target_upper(rows, i) < PRICE for i in V):
        return 1
    edges = [(sum(abs(a - b) for a, b in zip(row[u], row[v])), i, u, v)
             for i, row in enumerate(rows) for u, v in combinations(range(len(row)), 2)]
    if not edges:
        raise ValueError(f"Unexcluded fixed routing: {rows}")
    _, i, u, v = max(edges)
    row = rows[i]
    mid = tuple((a + b) / 2 for a, b in zip(row[u], row[v]))
    leaves = 0
    # Each point belongs to a half according to which endpoint has larger barycentric weight.
    for k in (u, v):
        half = row[:k] + (mid,) + row[k+1:]
        leaves += exclude(rows[:i] + (half,) + rows[i+1:])
    return leaves


def canonical(graph):
    arcs = [edge for k, edge in enumerate(ARCS) if graph & (1 << k)]
    return min(mask((perm[i], perm[j]) for i, j in arcs) for perm in permutations(V))


@cache
def exclusion(graph):
    return exclude(row_simplices(graph))


def census(show_certificates):
    witnesses = tuple(cycles())
    positive = 0
    negative = set()
    for graph in range(1 << len(ARCS)):
        witness = next((order for arcs, order in witnesses if graph & arcs == arcs), None)
        if witness is None:
            negative.add(graph)
        else:
            positive += 1
            if show_certificates:
                print(f'{graph:03x}', *witness)
    maximal = [g for g in negative if all((g | (1 << k)) not in negative
                                         for k in range(len(ARCS)) if not g & (1 << k))]
    assert all(any(g & top == g for top in maximal) for g in negative)
    representatives = {canonical(g) for g in maximal}
    leaves = sum(exclusion(g) for g in representatives)
    print(f'{positive} cycle certificates, {len(negative)} non-Hamiltonian graphs; '
          f'{len(maximal)} maximal, {len(representatives)} up to relabelling, '
          f'{leaves} rational exclusion leaves')
    for g in sorted(representatives):
        print(f'  maximal representative {g:03x}: {exclusion(g)} leaves')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--certificates', action='store_true')
    examples()
    census(parser.parse_args().certificates)
