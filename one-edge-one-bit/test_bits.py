"""Finite checks of Review 03. Python 3.10+ standard library, no random inputs."""

from itertools import combinations, product
from collections import Counter

from check import graph, neighborhoods
from observations import distances


def classify(lists, v, has_leaf):
    """The decoder sees only the supplied lists, v and the common bit."""
    d = 1 if has_leaf else 2
    return sum(any(len(lists[u]) == d for u in lists[w]) for w in lists[v]) == 1


def check_decoder():
    counts = Counter()
    for n in range(3, 7):
        possible = list(combinations(range(n), 2))
        for word in product([0, 1], repeat=len(possible)):
            g = graph([e for e, bit in zip(possible, word) if bit], range(n))
            if max(map(len, g.values())) > 3:
                continue
            reached, todo = {0}, [0]
            for v in todo:
                fresh = g[v] - reached
                reached.update(fresh)
                todo.extend(fresh)
            if len(reached) < n:
                continue
            counts[n] += 1
            has_leaf = any(len(row) == 1 for row in g.values())
            _, expected = neighborhoods(g)
            for v in g:
                data = {w: g[w] for w, d in distances(g, v).items() if d <= 2}
                assert classify(data, v, has_leaf) == (v in expected)
    assert counts == {3: 4, 4: 38, 5: 472, 6: 7540}
    print(f"Radius two: {sum(counts.values()):,} connected labeled graphs. {dict(counts)}")


def branches(word, padding):
    end = len(word) + 3 + padding
    edges = [(i, i+1) for i in range(end)]
    for i, bit in enumerate(word):
        v, a, x, y = [(i, role) for role in 'vaxy']
        edges.extend([(i+2, v), (v, a), (a, x), (a, y)])
        if bit:
            edges.append((x, y))
    return graph(edges)


def readings(g, k):
    for i in range(k):
        row = distances(g, (i, 'v'))
        yield row, {w: g[w] for w, d in row.items() if d <= 1}


def check_branches():
    total = 0
    for k in range(1, 11):
        for padding in range(5):
            baseline = list(readings(branches([0]*k, padding), k))
            seen = set()
            for word in product([0, 1], repeat=k):
                g = branches(word, padding)
                assert len(g) == 5*k + 4 + padding
                assert min(map(len, g.values())) == 1 and max(map(len, g.values())) == 3
                assert list(readings(g, k)) == baseline
                _, X = neighborhoods(g)
                labels = tuple((i, 'v') in X for i in range(k))
                assert labels == tuple(not bit for bit in word)
                seen.add(labels)
            assert len(seen) == 2**k
            total += len(seen)
    print(f"Radius one: {total:,} graphs. Every answer vector occurred for each k and padding.")


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("Assertions must be enabled. Remove -O.")
    check_decoder()
    check_branches()
