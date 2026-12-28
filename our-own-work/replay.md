# What a fresh run changed

[Review 18](README.md) · [Scope and software](coverage.md) · [Public source versions](sources.json) · [How to replay](VERIFY.md)

**The clearest software lesson is a pair of opposite mistakes.** A text check can miss a reversed inequality. A numerical check can report a failed replication when the recorded decisions all agree. Keep the strict tests, but state exactly what each one measures.

## Riemann–Pang Ledger v1.0

The public package README line 22 gives the check. Its five-token rule is in `tools/verify_release.py` lines 738–757. The Word and PDF documents in the ZIP match the loose Corpus copies. I held the documents, package policy and verifier fixed.

| Extractor | Word sequences | PDF sequences | Shared | Score | Full verifier |
|---|---:|---:|---:|---:|---|
| pypdf 6.7.0 | 9,018 | 8,923 | 7,887 | 0.874584 | Pass |
| pypdf 6.21.4 | 9,018 | 8,722 | 7,131 | 0.790752 | Fail |

The score divides the number of common distinct five-token sequences by the larger of the two set sizes. The cutoff is 0.80. Both checks verified 15 evidence pins. The tests used identical published Word and PDF files.

**Negative control.** The tokenizer keeps ASCII letters, numbers and underscore. In the isolated comparison I changed the first ≤ to ≥ in the extracted Word text. All 9,018 sequences stayed identical. The pair check gave 1.0. Only that comparison was tested on the deliberately altered text. The package’s independent file hashes would detect changed bytes. There is no allegation that a printed inequality actually changed.

**Proposed fix.** Record the extractor, normalization and extracted-text digest alongside the score. Keep formula checks separate. Test the inequality reversal, a dropped minus sign, a displaced exponent and harmless spacing. Keep the historical cutoff fixed. A new rule should get its own validation cases.

## DARK Toy D v0.2

The stored extension result is 12/12. The fresh Linux run yields 10/12. **P02 fails and P12 depends on it.** The second failure is downstream. The stored and new inherited runs agree that D12 and D16 fail.

The published code in `dark_toy_d_v02/suite.py` lines 289–293 compares the entire parsed v0.1 summary for equality. Lines 345–353 require this for P02. Lines 594–621 route that result into readiness. Recalculation with NumPy 2.3.5 found these three changed entries. Indices are zero-based.

| Quantity | Frozen | New |
|---|---:|---:|
| Second singular value in the no-nuisance case | 3.87214 × 10⁻¹⁴ | 2.20237 × 10⁻¹⁴ |
| Residual of the corresponding best fit | 4.63224 × 10⁻¹⁴ | 3.90090 × 10⁻¹⁴ |
| Value at outcome index 13 | 2.49125 × 10⁻¹⁶ | 2.79026 × 10⁻¹⁶ |

Those are small absolute changes near zero. Their relative magnitudes can be large. No categorical field changed in this inherited comparison. NumPy 2.5.4 on Linux gave eight numeric differences, again with D12 and D16 retained. A separate Windows check of the inherited engine with NumPy 2.3.5 and a local implementation of the same summary normalization found 15 differences. The Windows probe did not run the entire extension. It would be unjustified to blame NumPy alone.

D12 and D16 remain visible in the new output. The strict equality comparison in P02 still fails. The manifest written alongside regenerated files checks the new bytes. It cannot certify the earlier result.

In a successor version, retain a separate exact reproduction flag, record Python, NumPy, numerical library, architecture and thread configuration, and predeclare a numerical comparison based on the measured quantity and rank threshold. Require exact identifiers, counts, routing and categorical outcomes. Any uncertainty interval touching the decision boundary should trigger review. Include an intentionally rank-changing mutation. Do not choose tolerances from these cases and call them preregistered.

### Other DARK fixtures

| Version | Recomputed control outcome | Test suite |
|---|---|---|
| A 0.1 | 14/14 | 8 passed |
| B 0.1 | 14/14 | 10 passed |
| C 0.1 | 11/14, C03 C06 C14 failed | 9 passed |
| D 0.1 | 14/16, D12 D16 failed | 12 passed |
| D 0.2 | 10/12 extension, P02 P12 failed | 15 passed, 1 failed |
| E 0.1 | 14/16, E15 E16 failed | 20 passed |
| E 0.2 | 18/18 | 22 passed |

The unit tests check, among other things, that certain failures are retained. Their passing cannot be read as a scientific pass. Every run was a finite toy simulation. No observational data, physical laws or forecasts were validated.

## What else replayed

- **MIND 0.4.** We reran 50 finite assertions, including 38 inherited and 12 new checks. Differences in the comparison were confined to Python version and run time.
- **Context Parallax 1.0.** All 15 package checks passed with the supplied inputs. The run rescored retained responses. There were no new model calls. The Lean companion checked 33 selected declarations on the recorded predecessor statements.
- **Trav 0.1.** Standard checks differed only in environment/time fields. The optional rotor run differed on 41 numeric fields, largest absolute change $4.89\times10^{-15}$ or less. Reported tolerance is $10^{-10}$. That bound belongs to the specified invariant tests. No universal equivalence tolerance is inferred.
- **BRIDGE 0.6.** Archive check passed. It tests file identities. The earlier Word draft and the newer PDF/TeX edition remain separately labelled.
- **Single-Cut Transport.** The historical 0.2 script reproduced the original receipt byte for byte at its default ceiling of 8. Both 1.0 finite verifier results match their supplied records under the scripts’ comparison rule. Separately, the 4.37.0-rc1 Lean run matched the exact seven listed axiom reports. I also checked the helper `holes_append` and the bundled kernel. The earlier Lean collection’s 0.1 checks have a different target.
- **RPL supplements.** The exact matrix toy passed 18 unit tests. The 4C 1.7 verifier passed its result and manifest checks and 238 tests. The separate discovery run found the same 238 tests. These are overlapping checks. The selected 0.71 evidence retains references to an external project layout, including `prime_event_scan.py`, absent here. The large discovery scan and selected outward bound were not rerun. No infinite conclusion follows.
- **BRRRT 2.0.** The public build script expects the preparation layout indicated by its payload mapping. Restoring that layout in a separate directory reproduced the public ZIP twice using the original publication inputs. This is a packaging check only.

## Errors in this review’s own setup

Two checks initially launched in the tools directory instead of the package root. After correcting the directory, we supplied the missing PDF extractor for RPL. The comparisons above are the completed runs. The first SC-22 test harness also omitted the leaf entry in one declared tree. The corrected fixtures and their scope are supplied here.

## Unresolved

These runs establish specified program and arithmetic outcomes in the recorded environments. No release was altered, no policy decision was made and no host permission, human independence or empirical validity follows.
