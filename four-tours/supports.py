#!/usr/bin/env python3
"""Recount the possible six-bin supports from the displayed integer sums.

Second implementation of the finite search. Uses forward differences
and integer triangular back substitution. Independent of Maple and Lean.
"""
from itertools import combinations
from math import prod


def discrete(nodes, power_sums):
    """Return the unique nonnegative integer solution on these five nodes, or None."""
    s = list(power_sums)
    rhs = []
    for a in nodes:
        rhs.append(s[0])
        s = [v-a*u for u,v in zip(s,s[1:])]
    # Row j now integrates (X-nodes[0])...(X-nodes[j-1]).
    weights = [0]*5
    for j in range(4,-1,-1):
        val = rhs[j]
        for k in range(j+1,5):
            val -= weights[k]*prod(nodes[k]-v for v in nodes[:j])
        divisor = prod(nodes[j]-v for v in nodes[:j])
        n,rem = divmod(val,divisor)
        if rem or n<0:
            return None
        weights[j] = n
    return weights


def tables(sums):
    grid = range(-12,13)
    count = 0
    for xs in combinations(grid,5):
        if discrete(xs,sums) is not None:
            raise ValueError("Found a smaller support")
        count += 1
    print("Supports padded to five:",count,"feasible: 0")
    possible = {}
    tested = pivots = 0
    for xs in combinations(grid,6):
        tested += 1
        pivot = max(xs,key=abs)
        other = tuple(x for x in xs if x!=pivot)
        for n in range(1,min(sums[0],sums[4]//pivot**4)+1):
            pivots += 1
            residual = [v-n*pivot**j for j,v in enumerate(sums)]
            if residual[4]<0:
                raise ValueError("Pivot overran the budget")
            weights = discrete(other,residual)
            if weights is None:
                continue
            if not min(weights):
                raise ValueError("Zero count in minimal support")
            data = dict(zip(other,weights))
            data[pivot] = n
            if any(sum(data[x]*x**j for x in xs)!=v for j,v in enumerate(sums)):
                raise ValueError("Failed forward check")
            possible.setdefault(xs,[]).append(tuple(data[x] for x in xs))
    print("Six-bin sets:",tested,"pivot choices:",pivots,
          "feasible sets:",len(possible),"count vectors:",sum(map(len,possible.values())))
    return possible


def main():
    # Express both display rows using the same top-side convention.
    a = tables((200,20,1092,674,19848))
    b = tables((200,5,1055,-67,16127))
    if len(a)!=1 or len(b)!=8 or set(a)&set(b):
        raise ValueError("Unexpected six-bin sets")
    if min(len(set(l)|set(r)) for l in a for r in b)!=8:
        raise ValueError("Unexpected minimum union of individual minima")
    print("PASS. No common six-bin set. Keeping both at six would require at least eight pooled.")


if __name__=="__main__":
    main()
