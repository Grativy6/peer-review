"""Second method for the page-four count. Python 3.9+, no downloads.

First build the entire answer by vertex tours and complements. Only then
load layers.py and compare the actual sets. Run python3 -B crosscheck.py.
"""
from contextlib import redirect_stdout
from io import StringIO
from itertools import product
from collections import Counter
from hashlib import sha256


def verify(test, label):
    if not test:
        raise RuntimeError(label)


def tours(m):
    # The least significant digit is i. A printed code instead lists k first
    # among the digits that change, so it reads 000,001,002,010,...,222.
    vertices = list(product(range(m), repeat=3))
    order = [i+m*j+m*m*k for i,j,k in vertices]
    size = m**3
    adj = [tuple(v + (q if v//q%m < m-1 else (1-m)*q)
                 for q in (1,m,m*m)) for v in range(size)]
    path = [-1]*size
    answer = set()

    def step(current, left):
        if left == 0:
            if 0 in adj[current]:
                path[current] = adj[current].index(0)
                answer.add(bytes(path[v] for v in order))
            return
        for label,nxt in enumerate(adj[current]):
            bit=1<<nxt
            if left & bit:
                path[current] = label
                step(nxt,left ^ bit)

    step(0, (1<<size)-2)
    return answer


def covers(cycles):
    # For each first tour, strike out all second tours sharing any arc.
    # At every vertex the remaining direction is forced.
    A,B,C = [sorted(x for x in cycles if x[0]==i) for i in range(3)]
    forbidden = [[0]*3 for _ in range(len(A[0]))]
    for i,b in enumerate(B):
        bit=1<<i
        for v,j in enumerate(b):
            forbidden[v][j] |= bit
    C=set(C)
    answer=set()
    for a in A:
        left=(1<<len(B))-1
        for v,j in enumerate(a):
            left &= ~forbidden[v][j]
        while left:
            bit=left & -left
            left ^= bit
            b=B[bit.bit_length()-1]
            c=bytes(3^x^y for x,y in zip(a,b))
            if c in C:
                answer.add((a,b,c))
    return answer


def moved(word, power=1):
    # Push each vertex AND its chosen neighbor through the coordinate map.
    result = bytearray([255]*27)
    for start,axis in enumerate(word):
        v = [start//9,(start//3)%3,start%3]
        u = v[:]
        u[axis] = (u[axis]+1)%3
        v = v[power:]+v[:power]
        u = u[power:]+u[:power]
        diff = [(b-a)%3 for a,b in zip(v,u)]
        verify(sum(diff)==1, "rotation did not preserve an arc")
        result[9*v[0]+3*v[1]+v[2]]=diff.index(1)
    verify(255 not in result, "vertex not covered")
    return bytes(result)


def build_lift(m):
    # Explicit table of all m^3 vertices. The third index of the base
    # word is recovered from the folded sum, never by folding k itself.
    label = lambda x: int(x>0)+int(x==m-1)
    triples = list(product(range(m), repeat=3))
    number = {v:n for n,v in enumerate(triples)}
    table = []
    for i,j,k in triples:
        x,y=label(i),label(j)
        z=(label((i+j+k)%m)-x-y)%3
        table.append((9*x+3*y+z,
                      (number[((i+1)%m, j, k)],number[(i,(j+1)%m,k)],number[(i,j,(k+1)%m)])))
    return table


def accepts(word, table):
    here=0
    seen=set()
    while here not in seen:
        seen.add(here)
        slot,exits=table[here]
        here=exits[word[slot]]
    return here==0 and len(seen)==len(table)


def fingerprint(rows):
    return sha256(b''.join(b'/'.join(bytes(48+x for x in code) for code in row)+b'\n'
                            for row in sorted(rows))).hexdigest()


def inspect_pair(D,rc,rd):
    # The same tour occurs in two decompositions at 3, 5 and 7.
    good=min(rd)
    bad=min(d for d in D if sum(c in rc for c in d)==1)
    verify(good[0]==bad[0] and bad[0] in rc, "shared first tour")
    table=build_lift(5)
    for name,d in (("A",good),("B",bad)):
        print(name,"/".join("".join(map(str,c)) for c in d))
        print("Rotated at 5:",[accepts(moved(c),table) for c in d])
    middle=moved(bad[1])
    def successor(i,j,k):
        slot,exits=table[25*i+5*j+k]
        return exits[middle[slot]]
    verify(successor(1,1,3)==successor(2,0,3)==2*25+1*5+3,"missing collision")
    print("B, middle tour after rotation at 5: 113 and 203 both enter 213")


def compare_previous(path,rc,rd):
    # Prior data use the images of the qualifying starting objects.
    import json
    from pathlib import Path
    ref=json.loads(Path(path).read_text(encoding="utf-8"))
    def mask(word):
        return sum(1<<(3*i+d) for i,d in enumerate(word))
    a=ref["cycle_level"]["mappings"]["jki"]["intersection_cycle_masks_hex"]
    b=ref["decomposition_level"]["mappings"]["jki"]["intersection_triples_hex"]
    verify({mask(moved(c)) for c in rc}=={int(n,16) for n in a},"different cycle set")
    verify({tuple(sorted(mask(moved(c)) for c in d)) for d in rd}==
           {tuple(sorted(int(n,16) for n in row)) for row in b},"different triple set")
    print("PASS. Both image sets match the specified prior data.")


def main():
    verify(not covers(tours(2)), "side two should have no triple")
    base=tours(3)
    triples=covers(base)
    verify(all(all({a,b,c}=={0,1,2} for a,b,c in zip(*D)) for D in triples), "bad cover")
    rot={c:moved(c) for c in base}
    verify(set(rot.values())==base,"base tour image")
    verify(all(rot[rot[c]]==moved(c,2) and rot[moved(c,2)]==c for c in base),"wrong rotation")
    print("All base cycles and unlabelled triples:",len(base),len(triples))
    C=base
    for m in (5,7):
        table=build_lift(m)
        C={c for c in C if accepts(c,table)}
        D={d for d in triples if set(d)<=C}
        rc={c for c in C if rot[c] in C}
        rd={d for d in D if {rot[c] for c in d}<=C}
        inv={d for d in D if all(rot[rot[c]] in C for c in d)}
        histogram=Counter(sum(c in rc for c in d) for d in D)
        print("Through",m,"cycles",len(C),"pairs",len(rc),"triples",len(D),
              "rotatable triples",len(rd),"both directions",len(rd&inv))
        print("Pieces surviving rotation",sorted(histogram.items()))
        verify(len(rd)==len(inv),"inverse count")
        verify(not any(rot[c] in rc for c in rc),"three orientations")
        if m==5:
            bound=rd.copy()
            five=C.copy()
    verify(rd == bound, "a rotated pair was lost at 7")
    print("Triples passing identity and one specified rotation at 5:",len(bound))
    print("Lifting to 7 removes",len(five-C),"cycles but no rotated pairs.")
    print("Rotated-pair fingerprint",fingerprint(rd))
    # Compare sets, not the printed totals. No calls to layers.py above.
    import layers
    with redirect_stdout(StringIO()):
        verify(layers.catalogue()==(base,triples),"different base catalogues")
        C5,D5 = layers.survivors({c for c in base if layers.period(c,5)==125},triples)
        verify(C5 == five, "different side-five cycles")
        verify(D5 == {d for d in triples if set(d)<=five}, "different side-five triples")
        verify({d for d in D5 if layers.turn(d) in D5} == bound, "different side-five pairs")
        verify(layers.analyze()==(C,D,rc,rd),"different final lists")
    verify(all(layers.rotate(c)==rot[c] for c in base),"different rotation")
    print("PASS. The two enumerators agree.")
    inspect_pair(D,rc,rd)
    import sys
    if len(sys.argv) == 2:
        compare_previous(sys.argv[1],rc,rd)
    elif len(sys.argv) != 1:
        raise SystemExit("Usage: python3 -B crosscheck.py [symmetry_counts.json]")


if __name__=="__main__":
    main()
