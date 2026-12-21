"""Exact checks for the one-edge pair. Run with Python 3.10+, no packages."""
from itertools import combinations, product
from collections import defaultdict
from argparse import ArgumentParser

def graph(edges, vertices=()):
    g = {v: set() for v in vertices}
    for u, v in edges:
        assert u != v
        g.setdefault(u, set()).add(v)
        g.setdefault(v, set()).add(u)
    return g

def edges(g):
    return {tuple(sorted((u, v))) for u in g for v in g[u]}

def block(i):
    b = [(a, b) for a in 'aLM' for b in 'bRT' if (a, b) != ('a', 'b')]
    b += list(zip('axhy', 'xhyb'))
    return [(f'{i}{a}', f'{i}{b}') for a, b in b]

def pair(r):
    m = 3*r + 1
    e = [('z3', 'z2'), ('z2', 'z1'), ('z1', 's1')]
    for i in range(1, m+1):
        e.extend(block(i))
        e.append((f's{i}', f'{i}h'))
        if i > 1:
            e.append((f's{i-1}', f's{i}'))
    return graph(e + [('z3', f's{m}')]), graph(e)

def induced(g, vertices):
    return {v: g[v] & vertices for v in vertices}

def connected(g):
    reached, frontier = set(), [next(iter(g))]
    while frontier:
        v = frontier.pop()
        if v not in reached:
            reached.add(v)
            frontier.extend(g[v] - reached)
    return len(reached) == len(g)

def neighborhoods(g):
    delta = min(map(len, g.values()))
    def n(k):
        return set().union(*(ns for ns in g.values() if len(ns) == k))
    minimum_neighbors = n(delta)
    return n(2), {v for v in g if len(g[v] & minimum_neighbors) == 1}

# Generic exact min-sum variable elimination over binary decisions.
# A factor maps the local bit string to an integer cost. When a bit is
# removed we tabulate the best choice conditional on every surviving bit
# in its factors. The variable order affects only runtime and memory.
def optimum(factors):
    by_var = defaultdict(set)
    active = {}
    constant = 0
    def add(key, args, costs):
        nonlocal constant
        if args:
            active[key] = args, costs
            for v in args:
                by_var[v].add(key)
        else:
            constant += costs[()]
    for idx, (args, f) in enumerate(factors):
        add(idx, args, {s: f(s) for s in product((0, 1), repeat=len(args))})
    def scope(v):
        return {x for j in by_var[v] for x in active[j][0]}
    while by_var:
        v = min(by_var, key=lambda x: (len(scope(x)), x))
        args = tuple(sorted(scope(v) - {v}))
        group = []
        for key in list(by_var[v]):
            vs, costs = active.pop(key)
            for x in vs:
                by_var[x].remove(key)
            group.append((tuple((v, *args).index(x) for x in vs), costs))
        del by_var[v]
        def cost(bits):
            return sum(table[tuple(bits[i] for i in indices)] for indices, table in group)
        new = {s: min(cost((0, *s)), cost((1, *s)))
               for s in product((0, 1), repeat=len(args))}
        idx += 1
        add(idx, args, new)
    return constant

def gamma(g):
    # Select a vertex at cost 1 or require at least two selected neighbours.
    # Full selection costs n, so a single penalty n+1 is prohibitive.
    return optimum([((v, *sorted(g[v])), lambda x:
                     1 if x[0] else (0 if sum(x[1:]) >= 2 else len(g)+1))
                    for v in sorted(g)])

def matching(g):
    # One binary variable per edge, at most one chosen edge per vertex.
    es = sorted(edges(g))
    factors = [((e,), lambda x: -x[0]) for e in es]
    for v in sorted(g):
        incident = tuple(tuple(sorted((v, u))) for u in sorted(g[v]))
        factors.append((incident, lambda x: (len(es)+1) * int(sum(x) > 1)))
    return -optimum(factors)

def dominates(g, selected, exempt=()):
    return all(v in selected or v in exempt or len(g[v] & selected) >= 2 for v in g)

def masks(items):
    xs = tuple(items)
    for n in range(len(xs) + 1):
        for part in combinations(xs, n):
            yield set(part)

def self_test():
    # Compare both optimizers with direct enumeration on ALL labeled graphs
    # through order five, including graphs with isolated vertices.
    count = 0
    for n in range(1, 6):
        vertices = range(n)
        for es in masks(combinations(vertices, 2)):
            g = graph(es, vertices)
            assert gamma(g) == next(len(s) for s in masks(vertices) if dominates(g, s))
            assert matching(g) == max(len(s) for s in masks(es)
                                      if len(set().union(*s)) == 2*len(s))
            count += 1
    g = graph(block(0))
    valid = [s for s in masks(g) if dominates(g, s, {'0h'})]
    assert min(map(len, valid)) == 5
    print(f'{count} small graphs agree with brute force. Block: {len(valid)}/512 pass, minimum 5.')

def verify(r):
    m = 3*r + 1
    closed, opened = pair(r)
    assert edges(closed) ^ edges(opened) == {tuple(sorted((f's{m}', 'z3')))}
    selected = {'z1', 'z3'} | {f's{i}' for i in range(3, m, 3)}
    witness = {('z1', 'z2')}
    for i in range(1, m+1):
        selected.update(f'{i}{x}' for x in 'abhLM')
        witness.update([(f'{i}h', f's{i}'), (f'{i}a', f'{i}x'), (f'{i}b', f'{i}y'),
                        (f'{i}L', f'{i}R'), (f'{i}M', f'{i}T')])
    values = []
    for is_closed, g in [(True, closed), (False, opened)]:
        assert connected(g) and len(g) == 10*m + 3 and max(map(len, g.values())) == 3
        assert sum(len(ns) == 1 for ns in g.values()) == int(not is_closed)
        assert dominates(g, selected) and len(selected) == 5*m+r+2
        assert all(y in g[x] for x, y in witness)
        assert len(witness) == 5*m+1 and len(set().union(*witness)) == 2*len(witness)
        b, x = neighborhoods(g)
        actual = gamma(g), matching(g), matching(induced(g, b)), len(x)
        expect = (5*m+r+2, 5*m+1, 3, 5*m-2 if is_closed else 2)
        assert actual == expect, (r, is_closed, actual, expect)
        values.append(sum(actual[1:]))
    assert values[0] - values[1] == 5*m-4 and len(selected) - values[1] == r-4
    print(f'{r:3} {len(closed):5} {len(selected):6} {len(witness):5} {actual[2]:4} '
          f'{values[0]:7} {values[1]:5} {r-4:+5}')

if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O. Checks require assertions.')
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('r', type=int, nargs='*', default=list(range(1, 13)))
    args = parser.parse_args()
    if min(args.r) < 1:
        parser.error('r must be positive')
    self_test()
    print('  r     n  gamma    mu  muB  closed  open   gap')
    for r in args.r:
        verify(r)
