# The checksums describe the previous files

[Review 18](README.md) · [PECAN v1.0.4 deposit](https://zenodo.org/records/21760884) · [Proposed four-file checksum sheet](PECAN-1.0.4-SHA256SUMS.proposed.txt)

**A reader downloading all five files cannot check the deposited Word and PDF files against the included checksum sheet.** The four listed names all have an extra `_AUTHOR_INSPECTION_DRAFT` suffix. Removing that suffix fixes the two supporting files’ names. The Word and PDF fingerprints themselves still differ.

I retrieved all five public targets. The publisher’s file-level checksums match the downloaded data individually. The mismatch is inside the materials, between the historical release sheet and what it names. SHA-256 prefixes are shown here for readability. The proposal has the full values and current names.

| File | Listed digest prefix | Deposited digest prefix | Check |
|---|---|---|---|
| Compatibility and change account | `dac17e5a4d33` | `dac17e5a4d33` | Same bytes under a new name |
| Conformance results | `22c9e7fd390c` | `22c9e7fd390c` | Same bytes under a new name |
| Protocol Word document | `abbcb16973f1` | `d90ff29d6566` | Earlier and later drafts |
| Protocol PDF | `6d8053414e83` | `8ba43bbda138` | Earlier and later drafts |

## Where the two older digests went

The [published conformance JSON](https://zenodo.org/api/records/21760884/files/PECAN_v1.0.4_Conformance_Results.json/content) still identifies its status as `AUTHOR_INSPECTION_DRAFT`. Its target fields at lines 17 and 18 reproduce exactly the old document digests. It records 22 passes, including a document quality check. The [checksum sheet](https://zenodo.org/api/records/21760884/files/SHA256SUMS.txt/content) is consistent with that earlier pair.

The two earlier document hashes were both identified in the author’s retained inspection edition. The two released documents have different hashes. The public JSON and public checksum list suffice to reproduce the mismatch without access to those earlier files.

An ordered text comparison of the available Word versions aligns 774 exact paragraphs. The specification’s case list survives that comparison. This does not transfer version-specific rendering checks to the published files.

## Two repairs with different reach

1. **Immediate file verification.** [The proposed sheet](PECAN-1.0.4-SHA256SUMS.proposed.txt) names the four actual deposited payloads. I verified it locally against the two Corpus documents and both downloaded support files. It excludes itself. It neither revises the previous sheet nor changes what the old results cover.
2. **Conformance lineage.** Preserve the old results as an inspection record. Issue a separately named successor comparison for the final files, explicitly carrying over only checks established on unchanged material. Repeat the version-sensitive and render checks on the final pair. If a new public package is approved later, bind that package’s complete actual contents at release time.

The newer PPPS comparison files make a useful control. I found no equivalent checksum mismatch in the inspected PEA 1.1.3 and PPP 0.6 joint release or SEED 0.3 sheet. Their result counts differ from manuscript example counts because the checks cover different objects. The SEED record expressly marks C1–14 as preserved specifications without runtime execution.

## Unresolved

This proposed list checks the four current payloads only. It confers no new verdict on the conformance checks. See [public edition identifiers](sources.json).
