# Source and provenance

**AIMath Project.** Research direction and oversight by なしみるく (Nashimiruku). AI assistance included mathematical arguments, Lean formalization, programming, independent technical review and editing. The [review record](REVIEW.md) identifies what was checked. This release makes no claim of external peer review or priority.

## Frozen inputs

The [10 December 2026 snapshot](https://github.com/51mns/TSP-Mixed-Hierarchy/tree/55c7ad5ee98f1f8d74eb76a153161fb30ce22c9e) is a reconstruction using project work dated 27 November 2026. Gluing.lean and Hierarchy.lean match that earlier Lean snapshot byte for byte. Byte identity with an earlier complete source bundle is not asserted.

The [fixed-input manifest](evidence/upstream.sha256) covers all 65 Lean files in the repository root, `verify.sh` and the two witness data files. These 68 inputs are unchanged. K5Data.lean expands a compact table originally produced by search with exact checking. The compact source JSON had SHA-256 `4cb2c7c6fa156bd6819d5e9ef2f711e5159cb70aeca24ac1f793231c284a5f5c`. Its 42 representatives yield 243 inputs by relabelling. The compact source is not bundled. The included [expanded JSON](mixed_tsp/data/k5.json) is a fresh transcription of the frozen Lean data by [extract_k5.py](tools/extract_k5.py). The independent text format is checked against the same rows.

The [22-vertex example](witness/REPORT.md) instantiates the project's earlier two-trail substitution at parameter 2. The distances in `examples/witness22.json` and the solver's bundled copy are obtained from the fixed edge multiplicities. The earlier construction's parameter is independent of $k$ in Theorem 3.

## Additions

The [previous width-six paper](https://github.com/51mns/TSP-Mixed-Hierarchy/tree/94d1d63bfa835c40ea9bd26c7d248274ad8b980e/paper) introduced deterministic support optimization. Its `support_dp.py` remains byte-identical at SHA-256 `8fbd60213dea6470c039af7ab59046d7a5a53e11711c67645e089401021899cb`. The comparison tool checks this hash before importing it. The integrated paper adds the eight-mask alternative, reduction and rerooting proofs, the sharpness family, revised literature comparisons and the formal-scope statement. It adapts the original project note with attribution under [CC BY 4.0](LICENSE-CC-BY-4.0).

The separate `lean/` directory contains the 16 algorithm modules and six components of the sharpness proof. [MixedSupport.lean](lean/MixedSupport.lean) adapts GlobalDistribution, CriticalDistribution and MixedHierarchy from the project's Apache-2.0 proof sources and records the additional support constraints. The implementation, tests and reproduction commands are included in this release. See the existing [license scope](LICENSE-SCOPE.md) and [dependency notices](THIRD_PARTY_NOTICES.md). No additional redistribution permission for third-party material or earlier unbundled inputs is implied.

The [package manifest](PACKAGE-MANIFEST.json) and `SHA256SUMS.txt` identify the versioned files. The release also provides the committed source archive and its external checksums.
