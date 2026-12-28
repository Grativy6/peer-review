"""Finite incidence check only. No finite structure here is a model of NF."""
from itertools import product
import json


def observe(n, code, swap=True):
    # Each address has two distinct external tokens, even a and odd b.
    # Original row i has all b(i,j) and one extra marker common to all.
    anchor = 2*n*n
    rows = [{anchor} for _ in range(n)]
    probes = [set() for _ in range(n)]
    for i,j in product(range(n), repeat=2):
        q = i*n+j
        a,b = 2*q,2*q+1
        probes[j].add(a)
        rows[i].add(a if swap and (code >> q) & 1 else b)
    pairs = list(product(range(n),repeat=2))
    order = sum(1 << (n*i+j) for i,j in pairs if rows[i] <= rows[j])
    member = sum(1 << (n*i+j) for i,j in pairs if rows[i] & probes[j])
    return order,member


def main():
    if not __debug__: raise SystemExit("Enable assertions")
    log=[]
    for n in range(5):
        diag=sum(1 << (i*n+i) for i in range(n))
        coins=set()
        for goal in range(1 << (n*n)):
            order,decoded=observe(n,goal)
            assert order==diag and decoded==goal
            coins.add(decoded)
        assert len(coins)==1 << (n*n)
        if n:
            # Removing all swaps makes the one-loop target fail.
            assert observe(n,1,False)==(diag,0)
        log.append(len(coins))
    n=17
    diag=sum(1 << (i*n+i) for i in range(n))
    full=(1 << (n*n))-1
    cycle=sum(1 << (i*n+(i+1)%n) for i in range(n))
    targets=[0,diag,full,full^diag,cycle]+[1<<q for q in range(n*n)]
    assert len(set(targets))==294
    for goal in targets: assert observe(n,goal)==(diag,goal)
    print(json.dumps(dict(exhaustive_sizes_0_to_4=log,total=sum(log),
        size_17_checked=len(targets),size_17_possible=str(1 << 289)),indent=2))


if __name__=='__main__': main()
