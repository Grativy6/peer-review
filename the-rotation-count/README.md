# What survives a coordinate rotation?

**92 decompositions pass the rotation test at sides 3 and 5.** This already bounds the all-odd count by 92. The number **136** counts individual cycles passing the same test.

Donald E. Knuth, [*Claude’s Cycles*](https://cs.stanford.edu/~knuth/papers/claude-cycles.pdf#page=4), [Stanford copy](https://www-cs-faculty.stanford.edu/~knuth/papers/claude-cycles.pdf#page=4), revised 14 April 2026. The claim tested is the coordinate-rotation observation near the bottom of page 4. The unit counted in this revision is a decomposition, an unordered triple of tours.

**Verdict.** The stated 136 decompositions cannot all survive the specified relabeling followed by the prescribed lift. We give a finite obstruction. The existence construction for odd side lengths is outside this review.

[Layer method](layers.py) · [Second enumeration and witness](crosscheck.py) · [Earlier replication by lhl](https://github.com/lhl/claudecycles-revisited/tree/7ce7b383a958eb6a8f6cebd687a0f707ffb27288)

## Credit and what this adds

The [earlier replication](https://github.com/lhl/claudecycles-revisited/blob/7ce7b383a958eb6a8f6cebd687a0f707ffb27288/README.md) already reported the discrepancy between 136 cycles and 92 triples and listed a second counting method as P2-03. Its comparison used earlier revisions. We checked the April text, wrote two enumerators, and compared the sets against the [archived mask lists](https://github.com/lhl/claudecycles-revisited/blob/7ce7b383a958eb6a8f6cebd687a0f707ffb27288/artifacts/knuth_m3/symmetry_counts.json). All 136 cycle images and all 92 triple images agree. The earlier numerical finding belongs to that replication.

There is a useful simplification. It is enough to check side five to disprove 136. The much stronger assertion that all 996 surviving cycles work at **every** odd side can be left open in this computation.

## The test

At a vertex $(I,J,K)$ in the directed cube modulo $m$, a tour increments one coordinate by one. A decomposition assigns three tours, so each vertex uses all three directions once. Encode a base tour by a word of 27 digits in the order 000, 001, …, 222. Digits 0, 1 and 2 mean increment the first, second or third coordinate.

For a larger side $m$, let $f$ send 0 to 0, $m-1$ to 2, and every interior value to 1. Compute

$$
i=f(I),\qquad j=f(J),\qquad
s=f((I+J+K)\bmod m),\qquad k=(s-i-j)\bmod 3.
$$

Read the base direction at $(i,j,k)$. Notice that the third digit comes from folding the **sum**. Directly folding $K$ would test a different construction.

Rotate the **base** arcs by $R(i,j,k)=(j,k,i)$. The three direction labels become 2, 0 and 1 respectively. Then lift the rotated base tours using the same rule. Rotating an already lifted tour is simply a graph isomorphism and cannot be the intended test of generalizability.

## What a single tour misses

These two decompositions share their first tour. Each works at 3, 5 and 7 before rotation.

| Tour | A | B |
| --- | --- | --- |
| First | `001010102010100021100001210` | `001010102010100021100001210` |
| Second | `120221210201212102012122021` | `112121011121211110221212102` |
| Third | `212102021122021210221210102` | `220202220202022202012120021` |

After rotation, all three of A’s tours still pass at five. B’s first tour also passes. Its second tour has a failure you can see in two arrows.

```text
113 ──► 213 ◄── 203
```

Both input sums vanish modulo five. They fold to 111 and 102. Before the rotation those positions were 111 and 210, at zero-based indices 13 and 21 of B’s second word. Its digits there are 1 and 2. The rotation turns them into 0 and 1. Hence the two inputs increment different coordinates and reach the same vertex. A directed Hamiltonian cycle has exactly one incoming arc per vertex.

## The count

A row includes only objects passing **every** listed side. The rotation columns additionally require the image under the one fixed map $R$ to pass those same sides. Each starting object counts once. Cyclic shifts of a tour’s starting point, color permutations, and the inverse rotation do not supply extra votes. No quotient by translations or rotations of the cube is taken.

| Sides | Tours | Tours also passing after R | Triples | Triples also passing after R |
| --- | ---: | ---: | ---: | ---: |
| 3 | 11,502 | 11,502 | 4,554 | 4,554 |
| 3 and 5 | 1,012 | 136 | 776 | 92 |
| 3, 5 and 7 | 996 | 136 | 760 | 92 |

Among the 776 triples in the second row, 388 have zero members surviving rotation, 296 have one, none have exactly two, and 92 have three. Choosing the inverse rotation instead gives the same total, since it interchanges the start and end of a passing pair. The two lists are disjoint. Requiring both rotations leaves zero triples, while allowing either gives 184.

**Why the finite result settles the objection.** If a base triple and its rotation both lift at every odd side, both lift at five. All such triples are included in the 92. The calculation alone establishes an upper bound for the infinite question. If one also accepts the paper’s assertion that the 996 cycles work for every odd side, the third row gives exactly 92 for that question. None of our conclusions about the printed 136 needs this extra premise.

## Two paths through the count

1. **Layers.** Every step advances $s=i+j+k$ modulo three by one. A Hamiltonian cycle therefore selects a bijection of nine points between each successive pair of layers. The [first program](layers.py) explores the three legal choices at every point and keeps every bijection. There are 42. The three-layer composition must be a single nine-cycle, which is also sufficient. For triples, two disjoint matchings in a layer force the third. This gives 120 ordered partitions per layer and 20 choices in the first layer after ordering by the outgoing edges at 000. All $20\times120\times120$ assignments are tested. This removes exactly the six color orderings.
2. **Vertex tours.** The [second program](crosscheck.py) starts at 000 and visits all possible next vertices without revisiting one, checking the closing edge last. Every Hamiltonian cycle visits 000 exactly once, so this represents each exactly once. For each first tour, discard second tours sharing an edge and test whether the forced complementary word is also a tour. Rotation is computed by moving both endpoints of each arc. The lifted test follows an explicit vertex table until a repeat. A tour passes exactly when its first repeat is the origin after all $m^3$ visits.

The second implementation constructs its results before importing the first. It compares full object sets, checks that the rotation cubed is the identity, verifies every recorded triple covers all arcs, and checks that side two admits no decomposition. The checks use exact integers, without random sampling or search cutoffs.

## Reproduce

Run these commands from this directory with Python 3.9 or newer. Both use only the standard library.

```sh
python3 -B layers.py
python3 -B crosscheck.py
```

The second command also prints both example triples and checks the collision. To compare the earlier [symmetry_counts.json](https://github.com/lhl/claudecycles-revisited/blob/7ce7b383a958eb6a8f6cebd687a0f707ffb27288/artifacts/knuth_m3/symmetry_counts.json), supply its local path as the only argument. The data use images of qualifying objects. We map the starts through $R$ before comparing. The prior file is optional. No external code is required.

Both programs compute the same SHA-256 for the 92 qualifying **starts**, with triples sorted by the direction at 000, digits joined within a word, slashes between words, and LF after each ASCII line in lexicographic order.

```text
830afce6c2906aa9c0191f7deaab9eb998ed3e7a271697e6d7a81e4f43705dd5
```

**Scope and credit.** Chris Pang proposed the review. Hearthline (OpenAI Codex) designed both computations, inspected the April revision and prepared this note on 26 December 2026. The implementations use different constructions by the same reviewer. The conclusion uses finite computational evidence and set inclusion. A proof that all survivors generalize to every odd side lies outside this review. PDF SHA-256 `288fa5d0e2fd130948bb3a36975c4d1726db98726866ed6881ed916b659143bb`.
