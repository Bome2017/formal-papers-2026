# Exact Diameter Compression for Four-Point Sumset Cardinalities (`arXiv:2610.02216`)

Lean 4 formalization of Enkai Zhang, *Exact diameter compression for four-point sumset
cardinalities* (`arXiv:2610.02216`), proving every theorem, proposition, lemma, and corollary of
the compiled manuscript under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Exact diameter compression for four-point sumset cardinalities*
- **Author(s)**: Enkai Zhang
- **Copyright**: Copyright © 2026 Enkai Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.02216 (`arXiv:2610.02216`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Main Results

All declarations live in `namespace Papers.arxiv_2610_02216` and depend only on standard Lean
axioms (no custom axioms, no `sorry`, no `native_decide`).

- **Exact compression** (`MainResults.lean`: `theorem_compression`,
  `theorem_compression_le_ten`, `theorem_compression_ge_eleven`,
  `theorem_compression_ge_seventeen`): for every integer `h ≥ 2`,
  `universalDiameter h 4 = Nat.choose (h + 2) 2 + h % 2` when `2 ≤ h ≤ 10`, and
  `universalDiameter h 4 = (h - 3) * (h - 1)` when `h ≥ 11`. The uniform branch `h ≥ 17` is
  proved directly from `theorem_uniform_upper` and `rigidityDiam_le_universalDiameter` without
  finite certificates.
- **Defect-seventeen rigidity** (`Rigidity.lean`: `theorem_rigidity`,
  `theorem_rigidity_normalized`, `rigidityDiam_le_universalDiameter`; `Construction.lean`:
  `prop_family`, `lemma_Alist`, `lemma_Blist`): for `h ≥ 9` and `d_h = (h - 3) * (h - 1)`,
  every four-element integer set `A` with `|hA| = M_h - 17` satisfies
  `normDiam A ∈ {d_h, d_h + 1, d_h + 2}`, `minDefectDiam h 17 = d_h`, and the minimum is
  attained by the primitive family `uniformFamily h`.
- **Asymptotic quadratic law & separating example** (`MainResults.lean`: `cor_asymptotic`,
  `example_counterexample_eleven`):
  `Filter.Tendsto (fun h : ℕ ↦ (universalDiameter h 4 : ℝ) / (h : ℝ) ^ 2) Filter.atTop (𝓝 1)`,
  and at `h = 11` the set `{0, 7, 17, 80}` realizes cardinality `347` at minimal normalized
  diameter `80` whereas maximal cardinality `364` is already attained inside `[0, 79]`.
- **Finite calculation & coverage criterion** (`Computation.lean`: `cor_coverage`,
  `testBit_bitsetIter_iff`, `theorem_finite`, `universalDiameter_le_max_sq_maxRulerDiam`;
  `RulerLowerBound.lean`: `maxRulerDiam_le_universalDiameter`; `FiniteCertificates.lean`:
  `universalDiameter_le_target_of_le_sixteen`): establishes the finite coverage criterion,
  correctness of the bitwise sumset recurrence, and the exact values of `universalDiameter h 4`
  for `2 ≤ h ≤ 20`. Note that the auxiliary column `|R(h, 4)|` of Table 4 and the appendix Python
  reproduction script descriptions (`app:reproduction`) are not formalized separately; the
  computer-assisted values of `ν(h, 4)` for `2 ≤ h ≤ 20` are proved formally by Minkowski lower
  bounds (`RulerLowerBound.lean`), defect-seventeen rigidity (`Rigidity.lean`), and kernel-checked
  relation-lattice basis certificates (`FiniteCertificates.lean`).

## Module Structure

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2610_02216/Basic.lean` | Multiset counts, cardinality spectra, `universalDiameter`, `diam`, `diffGcd`, `normDiam`, `defect`, `minDefectDiam`, four-point normalization, and `replacement_le_universalDiameter`. |
| `Papers/arxiv_2610_02216/Relations.lean` | Homogeneous relation lattice `relLattice`, `relDeg`, `activeRelFinset`, `activeRank`, `product_diameter_bound`, `transHeight`, `fibers_with_few_active_directions`, `triangle_height_sum`, and `rank_le_one_card`. |
| `Papers/arxiv_2610_02216/LatticeTools.lean` | Explicit `ℤ`-bases of `relLattice`, `crossVec` normal recovery, `cramer_coeff_bound`, `L / 3L` and `L / 2L` pigeonhole bounds, and exact defect formulas for at most three active directions. |
| `Papers/arxiv_2610_02216/SmallDefects.lean` | Small-defect structure (`h ≥ 7`, `defect ≤ 19`): `lemma_short`, `lemma_fibers`, `lemma_triangle`, and `prop_small_defect_counting`. |
| `Papers/arxiv_2610_02216/Construction.lean` | Defect-seventeen families `familyA`, `familyB`, `uniformFamily`, complete active-relation lists `lemma_Alist` / `lemma_Blist`, unique triple fibers, and `prop_family`. |
| `Papers/arxiv_2610_02216/Rigidity.lean` | Defect-seventeen rigidity (`h ≥ 9`): `lemma_seventeen`, `lemma_basis`, exponent-assignment classification (normal forms A--I), `theorem_rigidity_normalized`, `theorem_rigidity`, and `rigidityDiam_le_universalDiameter`. |
| `Papers/arxiv_2610_02216/LargeRepresentatives.lean` | General-threshold and `h ≥ 17` large-representative classification (`large_ranktwo_general`, `large_defects_general`, `lemma_large_ranktwo`, `prop_large_defects`) and principal rank-one sets (`principalSet_spec`, `lemma_principal_representative`). |
| `Papers/arxiv_2610_02216/ShortRealizations.lean` | Uniform short realizations for sums of up to three basic defects in `{1, 4, 10, 20}` (`lemma_two_defects`, `threeFamily_activeList_and_defect`, `lemma_three_defects`). |
| `Papers/arxiv_2610_02216/SpecialRealizations.lean` | Special defects `23`, `26`, `29` (`evenDefect29Set_spec`, `lemma_special_three`) and uniform upper bound (`theorem_uniform_upper`). |
| `Papers/arxiv_2610_02216/RulerLowerBound.lean` | Minkowski convex-body lower bounds on four-mark `B_h`-rulers (`choose_le_normDiam_of_defect_zero`, `maxRulerDiam_le_universalDiameter`). |
| `Papers/arxiv_2610_02216/FiniteCertificates.lean` | Relation-lattice basis certificates proving `universalDiameter_le_target_of_le_sixteen` for `2 ≤ h ≤ 16`. |
| `Papers/arxiv_2610_02216/Computation.lean` | Finite coverage criterion (`cor_coverage`), bitwise sumset recurrence (`testBit_bitsetIter_iff`), Shin's bound (`universalDiameter_le_max_sq_maxRulerDiam`), and `theorem_finite` (`2 ≤ h ≤ 20`). |
| `Papers/arxiv_2610_02216/MainResults.lean` | Exact compression (`theorem_compression`, `theorem_compression_ge_seventeen`), order-eleven separating example (`example_counterexample_eleven`), and asymptotic limit (`cor_asymptotic`). |
| `Papers/arxiv_2610_02216.lean` | Public umbrella module re-exporting all modules above. |

## Verification

Verified via scoped `lake build`, `lake exe runLinter --no-build`, `lake exe module-system 'Papers.arxiv_2610_02216'`, and `lake exe axioms --module 'Papers.arxiv_2610_02216'`. See `## Formalization Notes` for formalization notes (`None.`).
