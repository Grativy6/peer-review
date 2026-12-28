"""Enumerate small finite controls. No limit is inferred from a finite run."""
from itertools import product


def need(ok):
    if not ok:
        raise SystemExit("control failed")


def words(n):
    return list(product((0, 1), repeat=n))


def first_forced(xs, outputs, position):
    for k in range(len(xs[0])+1):
        answers = {b for x, b in zip(xs, outputs) if x[:k] == xs[position][:k]}
        if len(answers) == 1:
            return k
    raise AssertionError("inconsistent truth table")


def drawer(n):
    # The zero tail is an explicit convention, never inferred from the preview.
    xs = words(n)
    tables = set()
    for first in xs:
        address = first.index(1) if 1 in first else 0
        outputs = tuple(y[address] for y in xs)
        tables.add(outputs)
        for pos in range(len(xs)):
            need(first_forced(xs, outputs, pos) == address+1)
    need(len(tables) == n)
    return len(xs)**2


def reverse(n):
    # All possible answer tables at this deadline. Each candidate address
    # is tried, so two different tables cannot share a message.
    addresses = words(n)
    responses = set()
    for row in range(1 << len(addresses)):
        responses.add(bytes((row >> i) & 1 for i, _ in enumerate(addresses)))
    need(len(responses) == 1 << (1 << n))
    return len(responses)


def parity(n):
    # Give a pair of explicit ultimately-zero continuations for each k.
    for k in range(n):
        a = (1,)*k + (0,0)
        b = (1,)*(k+1) + (0,)
        need(a[:k] == b[:k] and a.index(0)%2 != b.index(0)%2)


if __name__ == "__main__":
    total = sum(drawer(n) for n in range(1,7))
    print(f"Drawer test, widths 1 to 6. {total} input pairs, exact stopping lengths.")
    for n in range(5):
        print(f"Reverse lookup, width {n}. {reverse(n)} different response tables.")
    parity(128)
    print("Parity pairs agree through k and disagree on first-zero parity for k = 0 to 127.")
    print("17-bit lookup. Address count =", 1 << 17, "(arithmetic only).")
