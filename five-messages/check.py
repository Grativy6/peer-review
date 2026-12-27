"""Shannon's Figure 2. Exact support enumeration, Python 3.10+ standard library."""
from collections import Counter, defaultdict
from itertools import combinations, product
from math import comb

DIGITS = range(5)


def check(ok, label):
    if not ok:
        raise ArithmeticError(label)


def outputs(word):
    a,b = word
    return frozenset(((a+i)%5,(b+j)%5) for i,j in product((0,1),repeat=2))


def parts(v=(0,)):
    """All partitions of the five received symbols, up to renaming blocks."""
    if len(v)==5:
        yield v
    else:
        for j in range(max(v)+2):
            yield from parts(v+(j,))


def possibilities():
    cells=list(product(DIGITS,repeat=2))
    regions={c:outputs(c) for c in cells}
    check(all(len(v)==4 for v in regions.values()),"four histories")
    count=0
    exact=[]
    for C in combinations(cells,5):
        count+=1
        if len(set().union(*(regions[w] for w in C)))==20:
            exact.append(C)
    check(count==comb(25,5),"coverage")
    expected={tuple((i,(b+s*i)%5) for i in DIGITS) for b in DIGITS for s in (2,-2)}
    check(len(exact)==10 and set(exact)==expected,"classification")
    print(count,"sets of five distinct words tested,",len(exact),"zero-error sets")
    return exact


def law(C,ps):
    # For each partition of the first reading, optimize the decoder per
    # second-reading column and count correct histories (equal weights).
    scores={}
    for p in ps:
        bins=defaultdict(Counter)
        for i,word in enumerate(C):
            for y,z in outputs(word):
                bins[p[y],z][i]+=1
        check(sum(sum(d.values()) for d in bins.values())==20,"missing history")
        scores[p]=tuple(sum(max(c.values()) for (_,j),c in bins.items() if j==z)
                        for z in DIGITS)
    best=tuple(max(sum(v) for p,v in scores.items() if max(p)<m) for m in range(1,6))
    check(best==(10,16,18,19,20),"single-pass scores")
    # Allow a question based only on z. The partition p may now depend
    # on its answer class. Enumerate the classes of z too.
    frontier=[]
    for m in range(1,6):
        masks=[sum((v[j]==4)<<j for j in DIGITS) for p,v in scores.items() if max(p)<m]
        def works(q):
            for value in set(q):
                required=sum((q[j]==value)<<j for j in DIGITS)
                if not any(T&required==required for T in masks):
                    return False
            return True
        for k in range(1,6):
            found=any(works(q) for q in ps if max(q)<k)
            check(found==(m>=2 and k*m>=5),"resource law")
            if found: frontier.append((k,m))
    # Independent check on the single-pass scores using the output table
    # rather than the word transition list.
    table={cell:i for i,w in enumerate(C) for cell in outputs(w)}
    for p in ps:
        blocks=[{y for y in DIGITS if p[y]==tag} for tag in set(p)]
        total=0
        for S in blocks:
            for z in DIGITS:
                symbols=[table[y,z] for y in S if (y,z) in table]
                total+=max((symbols.count(i) for i in DIGITS),default=0)
        check(total==sum(scores[p]),"transpose check")
    return best,frontier


def main():
    ps=list(parts())
    check(len(ps)==len(set(ps))==52,"Bell count")
    check(Counter(max(p)+1 for p in ps)=={1:1,2:15,3:25,4:10,5:1},"Stirling counts")
    codes=possibilities()
    answers=[law(C,ps) for C in codes]
    check(all(a==answers[0] for a in answers),"symmetry")
    print("First-read partitions per code:",len(ps))
    print("Best correct counts out of 20 for 1 through 5 early labels:",*answers[0][0])
    print("Feasible budgets (questions, reply labels) through 5:",sorted(answers[0][1]))
    print("PASS. Exact finite computation for Figure 2, block length two.")


if __name__=="__main__":
    main()
