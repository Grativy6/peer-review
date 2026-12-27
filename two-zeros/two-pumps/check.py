"""Offline arithmetic replay for WhichAlarm.html. Python 3.10+ and stdlib."""
from itertools import product
from collections import defaultdict


def watered(failures, repair):
    return tuple((not failed or fixed) for failed, fixed in zip(failures, repair, strict=True))


def two_pumps():
    both, neither = (1, 1), (0, 0)
    warnings = {"self-model": (1, 0), "standard": (0, 1)}
    answers = {}
    for failures in product(range(2), repeat=2):
        receipt = tuple(sum(watered(failures, policy)) for policy in (neither, both))
        if receipt != (1, 2):
            continue
        scores = {name: sum(watered(failures, action)) for name, action in warnings.items()}
        assert sorted(scores.values()) == [1, 2]
        bit = failures[0]
        assert bit not in answers
        answers[bit] = max(scores, key=scores.get)
        print("Peach failed", bool(bit), "totals", receipt, "one repair", scores)
    assert answers == {0: "standard", 1: "self-model"}


def all_overlaps(limit):
    # Enumerate every pair of warning and untreated failure sets.
    pairs = 0
    for n in range(limit + 1):
        possible = defaultdict(set)
        for warnings, failures in product(range(1 << n), repeat=2):
            pairs += 1
            possible[warnings.bit_count(), failures.bit_count()].add((warnings & failures).bit_count())
        for a, f in product(range(n + 1), repeat=2):
            lo, hi = max(0, a + f - n), min(a, f)
            assert possible[a, f] == set(range(lo, hi + 1)), (n, a, f)
    print(f"All {pairs:,} labelled set pairs, n = 0 through {limit}. Exact ranges verified.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    two_pumps()
    all_overlaps(10)
