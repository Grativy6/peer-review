"""Small exhaustive controls and a 17-item example. Only Python integers."""
from itertools import product


def test(ok):
    if not ok:
        raise SystemExit("Control failed")


def check_policy(n, policy):
    # Read each original subset as its n-bit characteristic function.
    count = 1 << n
    kept = {a | (policy(a) << n) for a in range(count)}
    missing = set(range(2*count)) - kept
    test(len(kept) == len(missing) == count)
    test({entry ^ count for entry in kept} == missing)
    test({entry & (count-1) for entry in missing} == set(range(count)))


def check_diagonal(items, labels):
    # Each book is a list of rows on items followed by the label columns.
    books = 0
    for book in product(range(1 << (items+labels)), repeat=labels):
        anti = sum((1-((row >> (items+j)) & 1)) << (items+j)
                   for j, row in enumerate(book))
        for subset in range(1 << items):
            last = anti | subset
            test(last & ((1 << items)-1) == subset and last not in book)
        books += 1
    return books


if __name__ == "__main__":
    for n in range(5):
        total = 1 << (1 << n)
        for policy in range(total):
            check_policy(n, lambda a: (policy >> a) & 1)
        print(f"{n} original items. All {total} policies passed.")
    for policy in (lambda a: 0, lambda a: 1, lambda a: a.bit_count() & 1):
        check_policy(17, policy)
    print("17 original items. Three policies. Each kept 131072 and missed 131072.")
    books = sum(check_diagonal(n, k) for n in range(3) for k in range(4))
    print(f"Checked {books} small books with every old subset prescribed.")
