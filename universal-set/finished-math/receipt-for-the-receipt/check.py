"""Exhaustive finite diagnostics. This script makes no claim about a limit."""
from itertools import product


def require(ok):
    if not ok:
        raise AssertionError("Filing control failed")


def check_tree(n, k, rules):
    # The bit for (date i, complete current page w) sits at the given offset.
    def next_bit(i, w):
        offset = (1 << n) * ((1 << i) - 1)
        return (rules >> (offset + w)) & 1

    def step(i, w):
        return w | (next_bit(i, w) << (n+i))

    old_count = 1 << n
    fixed = set(range(old_count))
    repaired = fixed.copy()
    for i in range(k):
        m = 1 << (n+i)
        fixed = {step(i, w) for w in fixed}
        kept = {step(i, w) for w in repaired}
        extra = {w ^ m for w in kept}
        require(len(extra) == m and kept.isdisjoint(extra))
        repaired = kept | extra
        require(repaired == set(range(2*m)))
        require(len(fixed) == old_count and len(repaired - fixed) == old_count*((2 << i)-1))

    # Recover the initial set and the dates the row disagrees with its own
    # predictions. All pairs occur exactly once, even under adaptive policies.
    by_flags = {}
    for w in repaired:
        a = w & (old_count-1)
        flags = 0
        for i in range(k):
            past = w & ((1 << (n+i))-1)
            direction = (w >> (n+i)) & 1
            flags |= (direction ^ next_bit(i, past)) << i
        require((a, flags) not in by_flags)
        by_flags[a, flags] = w
        require((flags == 0) == (w in fixed))
    for a, flags in product(range(old_count), range(1 << k)):
        w = a
        for i in range(k):
            bit = next_bit(i, w) ^ ((flags >> i) & 1)
            w |= bit << (n+i)
        require(by_flags[a, flags] == w)


def check_second():
    # All 17-item starting pages under three two-step rules. For a rule on
    # each round, keep the new bit out, put it in or ask for current parity.
    old = 1 << 17
    for how1, how2 in product(range(3), repeat=2):
        def choose(which, x):
            return which if which < 2 else x.bit_count() % 2
        first = {a | (choose(how1, a) << 17) for a in range(old)}
        fixed = {b | (choose(how2, b) << 18) for b in first}
        before_second_repair = {b | (choose(how2, b) << 18) for b in range(old*2)}
        require(len(fixed) == old and fixed <= before_second_repair)
        require(4*old-len(fixed) == 393216)
        require(4*old-len(before_second_repair) == 262144)
    print("17 original items. Nine rule pairs. Second-round deficits 393216 and 262144.")


if __name__ == "__main__":
    total = 0
    for n, k in [(0, 4), (1, 3), (2, 2), (3, 1)]:
        policies = 1 << ((1 << n)*((1 << k)-1))
        for rules in range(policies):
            check_tree(n, k, rules)
        total += policies
        print(f"{n} original, {k} rounds, all {policies} policies passed")
    print(f"Total small policy tables checked = {total}")
    check_second()
