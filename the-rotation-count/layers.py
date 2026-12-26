"""An independent layer-by-layer count for p. 4 of Knuth, Claude's Cycles.
Only the Python standard library is needed. Directions are 0,1,2 = i,j,k.
Each code has 27 digits in lexicographic (i,j,k) order.
"""
from itertools import product
from collections import Counter
from hashlib import sha256

VERTICES = tuple(product(range(3), repeat=3))


def require(condition, why):
    if not condition:
        raise ValueError(why)


def matchings():
    """A step increases s=i+j+k by one. Enumerate bijections on (i,j)."""
    def search(ds, images):
        if len(ds) == 9:
            yield tuple(ds), tuple(images)
            return
        i, j = divmod(len(ds), 3)
        for direction in range(3):
            dest = 3*((i + (direction == 0)) % 3) + (j + (direction == 1)) % 3
            if dest not in images:
                yield from search(ds+[direction], images+[dest])
    return dict(search([], []))


def full_turn(a, b, c):
    """Composition on the nine points in s=0 must be one 9-cycle."""
    i = 0
    for _ in range(8):
        i = c[b[a[i]]]
        if not i:
            return False
    return c[b[a[i]]] == 0


def catalogue():
    maps = matchings()
    pos = {d:n for n,d in enumerate(maps)}
    directions,perms = list(maps),list(maps.values())
    codes = {}
    for i, j, k in product(range(len(maps)), repeat=3):
        if full_turn(perms[i],perms[j],perms[k]):
            layers = directions[i],directions[j],directions[k]
            codes[i,j,k] = bytes(layers[(a+b+c)%3][3*a+b] for a,b,c in VERTICES)
    require(len(codes)==len(set(codes.values())), "Repeated cycle code")
    triples = []
    for a,b in product(maps, repeat=2):
        if any(i==j for i,j in zip(a,b)):
            continue
        c = tuple(3-i-j for i,j in zip(a,b))
        require(c in maps,"Complement is not a matching")
        triples.append((pos[a],pos[b],pos[c]))
    # Order the three colors by their outgoing directions at 000, just once.
    base = [d for d in triples if tuple(directions[i][0] for i in d)==(0,1,2)]
    decomps = set()
    for l0,l1,l2 in product(base, triples, triples):
        x,y,z = zip(l0,l1,l2)
        if x in codes and y in codes and z in codes:
            decomps.add((codes[x],codes[y],codes[z]))
    print("Bijections, ordered partitions per layer, anchored first layers:",
          len(maps),len(triples),len(base))
    return set(codes.values()), decomps


def rotate(c):
    """Move (i,j,k) to (j,k,i). The old i increment is now a k increment."""
    return bytes((c[9*k+3*i+j]-1)%3 for i, j, k in VERTICES)


def turn(D):
    return tuple(sorted(rotate(c) for c in D))


def period(c,m):
    """Return length at 000, or zero if 000 runs into another cycle."""
    def short(v):
        return 0 if not v else (2 if v==m-1 else 1)
    i=j=k=0
    for step in range(1,m**3+1):
        a,b,s=short(i),short(j),short((i+j+k)%m)
        direction=c[9*a+3*b+(s-a-b)%3]
        if direction == 0:
            i = (i+1) % m
        elif direction == 1:
            j = (j+1) % m
        else:
            k = (k+1) % m
        if i == j == k == 0:
            return step
    return 0


def codestr(c):
    return ''.join(map(str,c))


def digest(rows):
    return sha256(''.join(r+'\n' for r in sorted(rows)).encode('ascii')).hexdigest()


def survivors(C,D):
    return (C, {d for d in D if all(c in C for c in d)})


def analyze():
    all_c,all_d=catalogue()
    require(all(period(c,3)==27 and rotate(c) in all_c and rotate(rotate(rotate(c)))==c
                for c in all_c),"Base or rotation mismatch")
    require(all(turn(d) in all_d and turn(turn(turn(d)))==d for d in all_d),"Color mismatch")
    C,D=all_c,all_d
    for m in [3,5,7]:
        if m>3:
            C,D=survivors({c for c in C if period(c,m)==m**3},all_d)
        rc={c for c in C if rotate(c) in C}
        rd={d for d in D if turn(d) in D}
        print("Through",m,"cycles",len(C),"both",len(rc),"all three",sum(rotate(c) in rc for c in rc),
              "decompositions",len(D),"both",len(rd),"all three",sum(turn(d) in rd for d in rd))
        print("Number of surviving pieces per triple",dict(sorted(Counter(sum(c in rc for c in d) for d in D).items())))
    print("Cycle fingerprint",digest(codestr(c) for c in C))
    print("Decomposition fingerprint",digest('/'.join(map(codestr,d)) for d in D))
    print("Rotated-pair fingerprint",digest('/'.join(map(codestr,d)) for d in rd))
    return C,D,rc,rd


if __name__=="__main__":
    analyze()
