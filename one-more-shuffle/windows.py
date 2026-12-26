"""Independent word recurrence and sharper score budget, using no random draws."""
from collections import defaultdict
from fractions import Fraction
from math import comb, factorial
from itertools import permutations


def check(test):
    if not test:
        raise ArithmeticError("word count check failed")


def refined(N, cap):
    # Onto words, with the used digits relabeled to 1..d in increasing order.
    state = {(1, 1, 1): 1}
    for t in range(2, N+1):
        nxt = defaultdict(int)
        for (d,l,r),c in state.items():
            # Append an old digit. A repeated maximum moves its last index.
            if d>1:
                nxt[d,l,r] += c*(d-1)
            nxt[d,l,t] += c
            # Append a new digit and interleave it in the alphabet.
            if d < cap:
                nxt[d+1,t,r] += c
                nxt[d+1,l,t] += c
                if d>1:
                    nxt[d+1,l,r] += c*(d-1)
        state = nxt
    # For each fixed pair of endpoints invert the triangular system.
    W = {}
    for (d,l,r),c in sorted(state.items()):
        extra = sum(comb(N-w,d-w)*W.get((w,l,r),0) for w in range(1,d))
        check(c>=extra)
        if c>extra:
            W[d,l,r] = c-extra
    return W, state


def small():
    for N in range(2,8):
        actual = defaultdict(int)
        for p in permutations(range(1,N+1)):
            w = 1+sum(p.index(i)>p.index(i+1) for i in range(1,N))
            actual[w,p.index(1)+1,p.index(N)+1] += 1
        got,_ = refined(N,N)
        check(actual==got and sum(got.values())==factorial(N))


def credit(N,w,l,r):
    # Insert at every physical slot. Count mass guaranteed by the score
    # budget, in units of 1/2**N. Use actual gaps in the displayed linear deck.
    n=N+1
    ans=0
    for j in range(N+1):
        left = r-1+int(r>j)    # index of face N, starting with index 0
        right = l-1+int(l>j)  # index of face 1
        score=(j-left)%n+(right-j)%n-1
        final=w-1+int(left>j)+int(j>right)
        if 2*n*(final-1)<(n//2+1)*(score-1):
            ans+=comb(N,j)
    return ans


def main():
    small()
    N=51
    W,onto=refined(N,16)
    for a in (1,2,4,8,16):
        total = (2*a)**N
        weight = lambda w: comb(a+N-w,N)
        check(sum(c*weight(w) for (w,l,r),c in W.items() if w<=a)==a**N)
        wins=sum(c*weight(w)*credit(N,w,l,r) for (w,l,r),c in W.items() if w<=a)
        # Check the earlier span bound by choosing the two outside digits,
        # the interior used alphabet and one of the onto words.
        span=0
        for b in range(1,a+1):
            scores=defaultdict(int)
            for (d,l,r),c in onto.items():
                if d==1 and b==1:
                    scores[l,r]+=c*a
                elif 2<=d<=b:
                    scores[l,r]+=c*(a+1-b)*comb(b-2,d-2)
            span+=sum(c*credit(N,b,l,r) for (l,r),c in scores.items())
        check(span<=wins<=total)
        print(f"a={a:2}  span {span*10**12//total}/10^12   winding {wins*10**12//total}/10^12")
        if a==8:
            check(Fraction(wins,total)>Fraction(99,100))
    print("PASS. Winding counts vs permutations, word mass, and comparison of bounds.")


if __name__ == "__main__":
    main()
