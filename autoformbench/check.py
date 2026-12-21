"""Replay AutoformBench v1 Tables 9–10. Offline, Python 3.9+, standard library.

Use a local checkout of facebookresearch/autoformbench at
af1aa38fd44e019e566bce0b5a168609a886d8e6. See README.md for scope.
"""
import argparse
import csv
from decimal import Decimal
from itertools import combinations_with_replacement
from pathlib import Path

TOTALS = {
    "gpt-6-astra": 281, "opus-5": 211, "gpt-5.6-sol": 201,
    "fable-5": 181, "deepseek-v4.1-flash": 180, "gemini-3.7-flash": 179,
    "kimi-k3": 165, "sonnet-5": 152, "opus-4.8": 150,
}
# Transcribed from Tables 9 and 10. First letter Sol, second Gemini.
POPULATION = {"SS": 173, "FF": 134, "SF": 28, "FS": 6}
PANEL = {"SS": 37, "FF": 28, "SF": 6, "FS": 1}
REPEATS = {
    "gpt-5.6-sol": ((43, 44, 43), 45, 69),
    "gemini-3.7-flash": ((38, 36, 38), 39, 69),
}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def read_rows(path):
    result = {}
    with path.open(encoding="utf-8-sig", newline="") as handle:
        for row in csv.DictReader(handle):
            key = row["problem_id"]
            require(key and key not in result, f"Missing or duplicate ID {key!r} in {path}")
            result[key] = row
    return result


def headline(root):
    tasks = read_rows(root / "MANIFEST.csv")
    require(len(tasks) == 341, "Unexpected task count")
    solved = {}
    above = []
    for model, expected in TOTALS.items():
        rows = read_rows(root / "leaderboard_data" / (model + ".csv"))
        require(rows.keys() == tasks.keys(), f"{model} has different IDs")
        solved[model] = set()
        for key, row in rows.items():
            cost = Decimal(row["cost_usd"])
            require(cost.is_finite() and cost >= 0, f"{model} {key} invalid cost")
            require(row["passed"] in ("true", "false"), f"{model} {key} invalid flag")
            if row["passed"] == "true":
                solved[model].add(key)
            if cost > Decimal("200"):
                above.append((model, key, cost, row["passed"]))
        require(len(solved[model]) == expected, f"{model} unexpected solve count")
    print(f"{len(tasks) * len(solved)} records. All nine headline totals match.")
    for model, key, cost, flag in above:
        print(f"Recorded over $200: {model} {key} {cost} passed={flag}")
    print("Figure 16 explains retry accounting. No score adjustment made.")
    labels = {key: "".join("S" if key in solved[m] else "F" for m in REPEATS)
              for key in tasks}
    counts = {k: sum(label == k for label in labels.values()) for k in POPULATION}
    require(counts == POPULATION, "Historical strata differ from Table 9")
    return counts


def quotas(counts, n):
    total = sum(counts.values())
    parts = {k: divmod(v * n, total) for k, v in counts.items()}
    order = sorted(parts, key=lambda k: parts[k][1], reverse=True)
    extra = n - sum(q for q, r in parts.values())
    if 0 < extra < len(parts):
        require(parts[order[extra-1]][1] != parts[order[extra]][1], "Boundary tie")
    return {k: q + int(k in order[:extra]) for k, (q, r) in parts.items()}


def summary(masks):
    return (tuple(sum(int(w[j]) for w in masks) for j in range(3)),
            sum(w != "000" for w in masks),
            sum(w in ("000", "111") for w in masks))


def histories(n, target):
    # All unordered multisets of mixed outcomes. Run order within each mask is fixed.
    _, union, unanimous = target
    fail = n - union
    success = unanimous - fail
    mixed = n - unanimous
    require(min(fail, success, mixed) >= 0, "Impossible counts")
    fixed = ["111"] * success + ["000"] * fail
    for rest in combinations_with_replacement(["001", "010", "011", "100", "101", "110"], mixed):
        masks = fixed + list(rest)
        if summary(masks) == target:
            yield masks


def endpoints(old, target):
    """Test two synthetic repeat assignments on the same ordered historical slots."""
    n, h = len(old), sum(old)
    masks = list(histories(n, target))
    require(masks, "No compatible repeat outcomes")
    p, f = masks[0].count("111"), masks[0].count("000")
    low = max(0, p + h - n) + max(0, f - h)
    high = min(p, h) + min(f, n - h)
    # Independent count check. a,b,c count former successes among 111,000,mixed.
    scores = {a + f - b for a in range(p+1) for b in range(f+1)
              if 0 <= h - a - b <= n - p - f}
    require((min(scores), max(scores)) == (low, high), "Bounds mismatch")
    if n > p + f:
        require(scores == set(range(low, high+1)), "Missing agreement count")
    for seq in masks:
        for best, expected in [(False, low), (True, high)]:
            # A former success first gets 000 at the minimum, 111 at the maximum.
            ordered = iter(sorted(seq, reverse=best))
            slots = sorted(range(n), key=old.__getitem__, reverse=True)
            witness = [""] * n
            for slot in slots:
                witness[slot] = next(ordered)
            require(summary(witness) == target, "Repeat statistics changed")
            score = sum(w == ("111" if s else "000") for s, w in zip(old, witness))
            require(score == expected, "Witness missed bound")
    return h, p, f, len(masks), low, high


def main(root):
    n = sum(PANEL.values())
    if root is not None:
        counts = headline(root)
    else:
        print("Tables only. CSV replay skipped.")
        counts = POPULATION
    q = quotas(counts, n)
    require(q == PANEL, "Panel quotas differ from Table 9")
    print(f"Historical counts: {counts}\nPanel quotas: {q}")
    print(f"Outside both-solved stratum: {n - q['SS']}/{n}")
    # These 72 anonymous slots carry both models' historical labels simultaneously.
    slots = [k for k, v in q.items() for _ in range(v)]
    for j, (model, target) in enumerate(REPEATS.items()):
        old = [label[j] == "S" for label in slots]
        h, p, f, ways, lo, hi = endpoints(old, target)
        print(f"{model}: historical successes={h}, 111={p}, 000={f}, "
              f"possible repeat histograms={ways}, four-way agreement={lo}..{hi} of {n}")
    print("Every integer in both ranges is possible under Tables 9 and 10 alone.")
    print("These are synthetic possibilities. Observed four-way agreement is unknown.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checkout", type=Path, nargs="?", help="optional pinned checkout")
    main(parser.parse_args().checkout)
