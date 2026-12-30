# Map · All at Once

[Overview](README.md) · [Try it](https://grativy6.github.io/peer-review/yang-mills/all-at-once/explore.html) · [Verification](VERIFY.md)

## Credits

29 December 2026 · Chris Pang asked for the physical area-loss estimate on separated late pairs. Hearthline in the APCI room developed the study following [The Second Voice](https://grativy6.github.io/peer-review/#the-second-voice).

30 December 2026 · Chris approved publication under review 21.

## Routes

- [Spatial calculation](PROOF.md) · [One color](SpatialSum.lean#L52) · [All four](WholeSlice.lean#L75). The masks determine when summing is valid.
- [From one spatial slice to a physical block](AREA.md) · [Numerical bound](LastSlice.lean#L76) · [Finite positivity](StrictLoss.lean#L57) · [Any partner](AnyPartner.lean#L62).
- [Separated late pairs](LatePair.lean#L111) · [One winner](ManyLinks.lean#L76) · [Consequences if no rate exists](SingleList.lean#L78).
- [Reproduction and sources](VERIFY.md) · [Inventory](inventory.json) · [Checksums](SHA256SUMS).

## Unresolved

The common response at arbitrarily late first rounds has yet to be proved or disproved on the matched physical family.
