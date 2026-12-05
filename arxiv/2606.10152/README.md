# Connectivity of Districting Metagraphs (`arXiv:2606.10152`)

Lean 4 formalization of Mehmet Emre, Daniel C. Jerison, and Ellen Veomett, *Connectivity of Districting Metagraphs* (`arXiv:2606.10152v2`, DOI `10.1007/s44007-026-00252-7`, *La Matematica*), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Scope & Main Results

All definitions, lemmas, theorems, and Appendix A invariant classifications in `Connectivity_full_revision.tex` (`arXiv:2606.10152v2`) are formalized inside `namespace Papers.arxiv_2606_10152` and re-exported by `Papers/arxiv_2606_10152.lean`:

| Paper Reference | Main Lean Declaration(s) | Module |
| --- | --- | --- |
| Section 2.1, Definition *Even triangle* | `fullTriangle`, `evenTriangle`, `even_card_evenTriangle`, `isTriangularDominoTiling_iff_isDistricting_two` | `Papers/arxiv_2606_10152/TriangleDefs.lean` |
| Section 2.4, Small base cases (`n ≤ 4`) | `connected_evenTriangle_zero`, `connected_evenTriangle_one`, `connected_evenTriangle_two`, `not_connected_evenTriangle_three`, `not_connected_evenTriangle_four` | `Papers/arxiv_2606_10152/TriangleDefs.lean` |
| Section 2.4, Base cases (`5 ≤ n ≤ 9`) | `connected_evenTriangle_five` – `connected_evenTriangle_nine` | `Papers/arxiv_2606_10152/TriangularBaseCases.lean` |
| Section 2.2, Lemma 1 (`lemma:inductive-gadget`) | `inductiveGadget_reachable` | `Papers/arxiv_2606_10152/InductiveGadgetDataB.lean` |
| Section 2.2 & 2.5, Bottom-corner gadgets | `bot7Full_reachable`, `bot8Full_reachable`, `bot8Clip_reachable`, `bot9Clip_reachable` | `Papers/arxiv_2606_10152/BottomGadgets.lean`, `BottomGadget9Clipped.lean` |
| Section 2.2 & 2.5, Theorem 1 (`thm:main_result_triangular_lattice`) | `connected_reComMetagraph_evenTriangle`, `connected_reComMetagraph_evenTriangle_iff`, `diam_reComMetagraph_evenTriangle_le`, `diam_reComMetagraph_evenTriangle_isTheta`, `diam_reComMetagraph_evenTriangle_isBigO`, `isBigO_sq_diam_reComMetagraph_evenTriangle`, `otherTiling`, `sq_le_mul_diam_evenTriangle` | `Papers/arxiv_2606_10152/TriangularDiameter.lean`, `TriangularInductive.lean` |
| Section 3, Theorem 2 (`thm:locked-6`) | `lockedSixGraph`, `isPlanarDrawing_lockedSixGraph`, `faces_characterization_lockedSixGraph`, `maxDegree_lockedSixGraph`, `isLockedDistricting_lockedSixDistricting`, `locked_six_districts_family` | `Papers/arxiv_2606_10152/LockedSixCore.lean`, `LockedSixGraph.lean`, `LockedSixPlanar.lean`, `LockedSixDistrictsCore.lean`, `LockedSixLadders.lean`, `LockedSixDistricts.lean` |
| Section 4, Theorem 3 (`thm:3_by_n_rectangle`) | `reachable_horizontalRowDistricting`, `connected_reComMetagraph_thin_rectangle` | `Papers/arxiv_2606_10152/ThinRectangleLeft.lean`, `ThinRectangleCase1.lean`, `ThinRectangle.lean` |
| Appendix A (`sec:invariants`), ReCom invariants | `TileModule`, `IsReComVector`, `reComInvariantSubmodule`, `dotProduct_tilingCountVec_eq_of_reachable`, `reComInvariantSubmodule_int_dir`, `reComInvariantSubmodule_zmod2_dir`, `tilingCountVec_zmod2_dir_eq`, `finrank_reComInvariantSubmodule_real_parity`, `finrank_reComInvariantSubmodule_zmod2_parity`, `repairedParityZMod2Item5_mem`, `not_mem_reComInvariantSubmodule_literalParityZMod2Item5`, `exists_adj_tilings_literalParityZMod2Item5_ne` | `Papers/arxiv_2606_10152/ReComInvariants.lean` |

### Notes on Formalization Structure

- **Finite computer-assisted cases (Section 2)**: Instead of invoking external search code as an axiom, `DominoCertificateCore.lean` and `DominoCertificate.lean` implement a sound, kernel-checked symmetric-difference lexicographic pruning certificate verifier. Base cases `n = 5..9`, the four bottom-corner gadgets (`7-full`, `8-full`, `8-clipped`, `9-clipped`), and Lemma 1 (`inductive-gadget`) are verified directly in Lean under standard Lean axioms.
- **Diameter `Θ(n^2)` bounds (Theorem 1, Section 2.5)**: `TriangularDiameter.lean` establishes the constant walk-length bound for finite cover gadgets (`exists_walk_length_le_of_reachable`) and constructs the `Ω(n^2)` lower-bound tiling `otherTiling n` obtained by rotating vertical tiles inside the `⌊n/4⌋ - 1` blue parallelograms. `TriangularInductive.lean` propagates linear walk-length bounds across the rightmost two columns and strong induction to obtain both `O(n^2)` and `Ω(n^2)` diameter bounds (`Asymptotics.IsTheta Filter.atTop`).
- **Appendix A formalization note**: Appendix A.3 (`Connectivity_full_revision.tex:1159-1166`) states dimension `5` for `I_{ℤ₂}(T_{ℤ₂})` and lists a fifth functional that is not invariant under a unit-diamond ReCom flip. `ReComInvariants.lean` proves the exact dimension `6` with an explicit basis, proves the repaired item-5 invariant, and provides both an algebraic and a concrete `4`-cell ReCom-adjacent counterexample to literal item 5. See `## Formalization Notes`.
- **Shared mathematical foundations**: General districting partitions, ReCom metagraphs, locking/restriction lemmas, the Monotone Ladder Lock Theorem, and triangular-lattice domino geometry live in `PaperLib.Combinatorics.SimpleGraph.Districting.{Basic,Locking,MonotoneLadder}` and `PaperLib.Combinatorics.Grid.TriangularDomino`.

## Module Map

- `Papers/arxiv_2606_10152.lean` — Top-level umbrella re-exporting all modules below.
- `Papers/arxiv_2606_10152/TriangleDefs.lean` — `fullTriangle`, `evenTriangle`, canonical `targetTiling`, right-two-column peeling equivalence, and exact `n ≤ 4` metagraph classification.
- `Papers/arxiv_2606_10152/DominoCertificateCore.lean` & `DominoCertificate.lean` — Sound bitmask/tree certificate verifier for finite-graph domino ReCom reachability and connectivity.
- `Papers/arxiv_2606_10152/TriangularBaseCases.lean` — Certified ReCom connectivity for `evenTriangle n` (`n = 5, 6, 7, 8, 9`).
- `Papers/arxiv_2606_10152/BottomGadgets.lean` & `BottomGadget9Clipped.lean` — Certified reachability for the four bottom-corner gadgets (`7-full`, `8-full`, `8-clipped`, `9-clipped`).
- `Papers/arxiv_2606_10152/InductiveGadgetDataA.lean` & `InductiveGadgetDataB.lean` — Certified reachability for Lemma 1 (`inductive-gadget`).
- `Papers/arxiv_2606_10152/TriangularDiameter.lean` — Finite-cover path-length bound, symmetric-difference ReCom distance bound, and `Ω(n^2)` diameter lower-bound construction `otherTiling n`.
- `Papers/arxiv_2606_10152/TriangularInductive.lean` — Inductive gadget sliding, bottom-corner completion, `O(n^2)` diameter upper bound, and Theorem 1 (`connected_reComMetagraph_evenTriangle`, `connected_reComMetagraph_evenTriangle_iff`: connectivity iff `n ≠ 3 ∧ n ≠ 4` and diameter in `Θ(n^2)`).
- `Papers/arxiv_2606_10152/LockedSixCore.lean`, `LockedSixGraph.lean`, `LockedSixPlanar.lean`, `LockedSixDistrictsCore.lean`, `LockedSixLadders.lean`, `LockedSixDistricts.lean` — Infinite family `lockedSixGraph k`, straight-line planar inner-triangulation proof, exact maximum degree `8`, `6`-district partition, monotone ladder locking proofs, and Theorem 2 (`locked_six_districts_family`).
- `Papers/arxiv_2606_10152/ThinRectangleLeft.lean`, `ThinRectangleCase1.lean`, `ThinRectangle.lean` — Left-contiguous reduction, Case 1 (disconnecting district), Case 2a/2b (all complements connected), and Theorem 3 (`connected_reComMetagraph_thin_rectangle`).
- `Papers/arxiv_2606_10152/ReComInvariants.lean` — Appendix A recombination invariants over `ℤ`, `ℝ`, and `ℤ₂`.

## Formalization Notes

Source: Mehmet Emre, Daniel C. Jerison, and Ellen Veomett, *Connectivity of Districting Metagraphs*, `arXiv:2606.10152v2` (DOI `10.1007/s44007-026-00252-7`, *La Matematica*), `Connectivity_full_revision.tex`.

### 1. Appendix A.3 (`Connectivity_full_revision.tex:1159-1166`): Dimension and Item 5 of `I_{ℤ₂}(T_{ℤ₂})`

### Source Statement
In Appendix A.3 ("Domino tilings of the hexagonal grid", `Connectivity_full_revision.tex:1159-1166`), the text states that over `ℤ₂`, the space `I_{ℤ₂}(T_{ℤ₂})` of recombination invariants on the `12` parity-typed domino tiles `T_{ℤ₂}` has dimension `5`, with basis vectors given by items 1–5 (`Connectivity_full_revision.tex:1161-1165`), where item 5 (`Connectivity_full_revision.tex:1165`) is:

> "The parity of the number of tiles of type `a` with sum of coordinates odd, plus the parity of the number of tiles of type `b` with sum of coordinates even, plus the parity of the number of tiles of type `c` with odd first coordinate."

### Discrepancy and Counterexample
1. **Dimension**: Over `𝔽₂`, the `12` canonical ReCom move vectors on `T_{ℤ₂}` have rank `6` (the integer cokernel has `2`-torsion, dropping the rank from `8` over `ℝ` to `6` over `𝔽₂`). Consequently, `dim_{𝔽₂} I_{ℤ₂}(T_{ℤ₂}) = 6`, not `5`.
2. **Literal Item 5 is not ReCom-invariant**: In the oblique coordinates `(u, v) = (q.2, q.2 - q.1)` corresponding to the base-hexagon convention of the domino-center figure in Appendix A (`Connectivity_full_revision.tex:1136-1149`), literal item 5 evaluates to `u + v` on `a`-tiles (`.nwSe`), `u + v + 1` on `b`-tiles (`.ns`), and `u` on `c`-tiles (`.neSw`). On the `4`-cell unit diamond `Reg = {(0, 0), (0, 1), (1, 1), (1, 2)}`, the ReCom move replacing the two `b`-dominoes `{(0, 0), (0, 1)}` (base parity `(0, 0)`) and `{(1, 1), (1, 2)}` (base parity `(1, 0)`) with the two `a`-dominoes `{(0, 0), (1, 1)}` (base parity `(1, 0)`) and `{(0, 1), (1, 2)}` (base parity `(0, 1)`) changes the value of literal item 5 from `1` to `0` in `ℤ₂`.

### Formalized Counterexample and Adjusted formulation (`Papers/arxiv_2606_10152/ReComInvariants.lean`)
- **Counterexamples**:
  - `not_mem_reComInvariantSubmodule_literalParityZMod2Item5`: proves `literalParityZMod2Item5 ∉ reComInvariantSubmodule (ZMod 2) parityTileType`.
  - `exists_adj_tilings_literalParityZMod2Item5_ne`: constructs the two ReCom-adjacent `2`-districtings `P₁` and `P₂` of the `4`-cell unit diamond `triangularDiamondNsNwSe (0, 0)` on which `literalParityZMod2Item5` takes values `1` and `0` in `ZMod 2`.
- **Exact Classification and Repaired Item 5**:
  - `reComInvariantSubmodule_zmod2_parity`, `linearIndependent_parityZMod2BasisVec`, and `finrank_reComInvariantSubmodule_zmod2_parity` prove that `Module.finrank (ZMod 2) (reComInvariantSubmodule (ZMod 2) parityTileType) = 6`, with explicit basis `parityZMod2BasisVec : Fin 6 → ParityDominoTile → ZMod 2` consisting of items 1–4 of `Connectivity_full_revision.tex:1161-1164` together with the two invariants `#b_{v odd} + #c_{v odd}` (`parityZMod2BasisVec 4`) and `#a_{u+v odd} + #c_{u+v odd}` (`parityZMod2BasisVec 5`).
  - `repairedParityZMod2Item5_mem` proves that replacing `#b_{u+v even}` in item 5 by `#b_{v odd}` yields `repairedParityZMod2Item5 = parityZMod2BasisVec 4 + parityZMod2BasisVec 5 ∈ reComInvariantSubmodule (ZMod 2) parityTileType`.

## Source & Attribution

- **Title**: *Connectivity of Districting Metagraphs*
- **Author(s)**: Mehmet Emre, Daniel C. Jerison, Ellen Veomett
- **Copyright**: Copyright © 2026 Mehmet Emre, Daniel C. Jerison, Ellen Veomett (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.10152 (`arXiv:2606.10152v2`); DOI: https://doi.org/10.1007/s44007-026-00252-7
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
