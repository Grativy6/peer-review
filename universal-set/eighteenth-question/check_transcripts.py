"""Bucket complete input squares by ordered queries and replies. Python 3.10+."""
from collections import Counter, defaultdict
from check import levels

if not __debug__:
    raise SystemExit("Assertions must be enabled.")


def ask(bits, n, *, repeat=False):
    log = []

    def cell(i, j):
        sign = (bits >> (n*i + j)) & 1
        log.append((i, j, sign))
        return sign

    diagonal = [cell(i, i) for i in range(n)]
    if repeat:
        cell(0, 0)
    for j, sign in enumerate(diagonal):
        if sign != diagonal[0]:
            cell(0, j)
            break
    return tuple(log)


def exhaust(n):
    groups = defaultdict(lambda: [0, 0])
    for square in range(1 << (n*n)):
        groups[ask(square, n)][int(levels(square, n))] += 1
    counts = Counter()
    for log, (bad, good) in groups.items():
        k = len({(i, j) for i, j, _ in log})
        assert k == len(log)
        assert good == 1 and bad == 2**(n*n-k)-1
        counts[k, bad] += 1
    assert len(groups) == 2**(n+1)-2
    assert counts[n, 2**(n*n-n)-1] == 2
    print(f"n={n}   inputs={1 << (n*n)}   logs={len(groups)}")
    for (k, bad), number in sorted(counts.items()):
        print(f"  distinct={k}   logs={number}   invalid per log={bad}   valid per log=1")


if __name__ == "__main__":
    for n in range(1, 5):
        exhaust(n)
    # A repeated question lengthens every log by one without separating inputs.
    n = 3
    standard = Counter(ask(x, n) for x in range(1 << (n*n)))
    repeated = Counter(ask(x, n, repeat=True) for x in range(1 << (n*n)))
    assert len(repeated) == len(standard)
    for log, count in repeated.items():
        assert log[n] == log[0] and standard[log[:n] + log[n+1:]] == count
    print("Repeat control at n=3 passed. All 14 logs retained their input counts.")
