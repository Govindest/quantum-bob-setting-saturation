"""Exact deterministic decompositions after every single Bob-setting deletion."""

from fractions import Fraction as Q
from itertools import product


def coordinates(x, a, k):
    alice = [(i, v) for i in range(x) for v in range(1, a)]
    return ([(i, v, -1) for i, v in alice] + [(-1, 0, j) for j in range(k)]
            + [(i, v, j) for i, v in alice for j in range(k)])


def point(coords, alice, bob):
    return tuple(int((True if i < 0 else alice[i] == v)
                     and (True if j < 0 else bob[j])) for i, v, j in coords)


def scenario(x, a):
    """Return deterministic facet coefficients and observables in the XZ plane."""
    strings = list(product(range(a), repeat=x))
    if x == 2:
        pairs = list(product(range(1, a), repeat=2))
        left = {0: (1, 0), 1: (0, 1)}
        bob = {j: int(u == 1 and v > 1) for j, (u, v) in enumerate(pairs)}
        bob[0] = (Q(3, 5), Q(-4, 5))
        bob[len(pairs)] = (Q(-3, 5), Q(-4, 5))

        def coefficients(s):
            r, c = s
            return (1 + (a-2)*(r != 0) - (c != 0),
                    [-(r == u) + (c == v) for u, v in pairs] + [(r != 0)+(c != 0)-1])

        return strings, left, bob, coefficients

    lines = [{j: int(j == (i-1) % x) for j in range(x) if j != i} for i in range(x)]

    def contains(cell, s):
        return all(s[j] == v for j, v in cell.items())

    cells = lines + [dict(enumerate(s)) for s in strings if not any(contains(c, s) for c in lines)]
    assert all(sum(contains(c, s) for c in cells) == 1 for s in strings)
    left = {**lines[0], 1: (1, 0), 0: (0, 1)}
    bob = dict.fromkeys(range(len(cells)), 0)
    bob[0] = 1
    for bit, direction in enumerate(((Q(3, 5), Q(-4, 5)), (Q(3, 5), Q(4, 5)))):
        s = tuple(bit if i == 0 else 1 if i == 1 else left[i] for i in range(x))
        bob[next(j for j, c in enumerate(cells) if contains(c, s))] = direction

    def coefficients(s):
        return 1, [sum(s[j] != v for j, v in c.items()) - 1 for c in cells]

    return strings, left, bob, coefficients


def qpoint(coords, left, right):
    def lm(i, v):
        return (Q(1, 2) if v == 1 else Q(0)) if isinstance(left[i], tuple) else Q(left[i] == v)

    def rm(j):
        return Q(1, 2) if isinstance(right[j], tuple) else Q(right[j])

    out = []
    for i, v, j in coords:
        if i == -1:
            out.append(rm(j))
        elif j == -1:
            out.append(lm(i, v))
        elif v == 1 and isinstance(left[i], tuple) and isinstance(right[j], tuple):
            out.append((1 + sum(z*w for z, w in zip(left[i], right[j]))) / Q(4))
        else:
            out.append(lm(i, v) * rm(j))
    return tuple(out)


class Basis:
    def __init__(self):
        self.rows = {}
        self.chosen = []

    def add(self, v, index):
        row, weights = list(map(Q, v)), {index: Q(1)}
        for i, (w, data) in self.rows.items():
            factor = row[i]
            if factor:
                row = [c-factor*d for c, d in zip(row, w)]
                for key, value in data.items():
                    weights[key] = weights.get(key, 0) - factor*value
        pivot = next((i for i, x in enumerate(row) if x), None)
        if pivot is not None:
            factor = row[pivot]
            self.rows[pivot] = ([x/factor for x in row], {k:y/factor for k,y in weights.items()})
            self.chosen.append(index)

    def solve(self, v):
        weights, row = {}, list(map(Q, v))
        for i, (w, data) in self.rows.items():
            factor = row[i]
            if factor:
                row = [c-factor*d for c,d in zip(row,w)]
                for k, y in data.items():
                    weights[k] = weights.get(k, 0) + factor*y
        assert not any(row)
        return weights


def evaluate_f(p, x, a, k, law):
    d = dict(zip(coordinates(x, a, k), p))
    origin = (0,)*x
    g, ell = law(origin)
    score = Q(g)
    for j in range(k):
        score += ell[j]*d[-1,0,j]
    for i in range(x):
        for v in range(1,a):
            at = tuple(v if h == i else 0 for h in range(x))
            h, e = law(at)
            score += (h-g)*d[i,v,-1]
            score += sum((t-s)*d[i,v,j] for j,(t,s) in enumerate(zip(e,ell)))
    return score


def certify(x, a):
    strings, left, right, law = scenario(x, a)
    k = len(right)
    assert k == a**x-x*(a-1)
    coords = coordinates(x,a,k)
    points, strategies = [], []
    facet = Basis()
    for s in strings:
        g, ell = law(s)
        b = tuple(int(e < 0) for e in ell)
        assert g + sum(e*t for e,t in zip(ell,b)) == 0
        # All tie combinations lie in the affine span of the base and single flips.
        choices = [b] + [tuple(1 if h == j else t for h,t in enumerate(b))
                         for j,e in enumerate(ell) if e == 0]
        for choice in choices:
            v = point(coords,s,choice)
            old = len(facet.chosen)
            facet.add((1,)+v, old)
            if len(facet.chosen) > old:
                points.append(v)
                strategies.append((s,choice))
    d = len(coords)
    assert len(points) == d
    assert all(evaluate_f(v,x,a,k,law) == 0 for v in points)
    p0 = tuple(sum(col)/Q(d) for col in zip(*points))
    q = qpoint(coords,left,right)
    assert evaluate_f(q,x,a,k,law) == Q(-1,5)

    shifts = []
    for omission in range(k):
        keep = [i for i,t in enumerate(coords) if t[2] != omission]
        basis = Basis()
        for index,v in enumerate(points):
            basis.add((1,)+tuple(v[i] for i in keep), index)
        assert len(basis.chosen) == 1+len(keep)
        delta = basis.solve((0,)+tuple(q[i]-p0[i] for i in keep))
        shifts.append((keep,delta))
    c = max(abs(t) for _,weights in shifts for t in weights.values())
    eps = 1 / (2*d*(1+c))
    p = tuple(y+eps*(z-y) for y,z in zip(p0,q))
    assert evaluate_f(p,x,a,k,law) == -eps/5
    certificates = []
    for keep,delta in shifts:
        weights = tuple(Q(1,d)+eps*delta.get(i,0) for i in range(d))
        assert sum(weights) == 1 and min(weights) >= Q(1,2*d)
        assert all(sum(w*v[i] for w,v in zip(weights,points)) == p[i] for i in keep)
        certificates.append(weights)
    print(f"X={x} A={a} K={k} D={d} epsilon={eps}; all {k} deletions exact; F={-eps/5}")
    return {
        'X': x, 'A': a, 'K': k, 'D': d, 'epsilon': str(eps),
        'strategies': strategies,
        'deletion_weights': [[str(weight) for weight in row] for row in certificates],
        'coordinates': coords, 'behavior': [str(value) for value in p],
    }


if __name__ == "__main__":
    import argparse
    import json
    from pathlib import Path

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--emit', type=Path, help='Export exact rational certificates as JSON')
    args = parser.parse_args()
    results = [certify(*parameters) for parameters in ((2, 2), (2, 3), (3, 2), (4, 2))]
    if args.emit:
        args.emit.write_text(json.dumps(results, indent=2) + '\n')
