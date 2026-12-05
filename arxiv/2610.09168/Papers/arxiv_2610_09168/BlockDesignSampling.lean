module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jiahua Chen,
"Low-Order Inclusion Probabilities Do Not Determine Asymptotic Normality",
arXiv:2610.09168 (v1), https://arxiv.org/abs/2610.09168v1. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Statistics.SurveySampling.BlockDesign
public import Papers.arxiv_2610_09168.PermutationConcentration
public import Papers.arxiv_2610_09168.ProjectivePlaneBIBD

import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Block-Design Sampling, Strength-`t` Inclusion Equivalence, and Projective-Plane Sampling

This module formalizes the introductory finite-population sampling moment identities of Section 1,
Section 2 (`\label{sec:connection}`, including `\label{thm:tdesign}`), the projective-plane BIBD
and cyclic Singer shift sampling corollaries of Subsections 3.3–3.4, and the higher-order inclusion
insufficiency discussion interface of Section 6 of Jiahua Chen,
"Low-Order Inclusion Probabilities Do Not Determine Asymptotic Normality", `arXiv:2610.09168v1`.

1. **SRSWOR Moments and Explicit BIBD Parameter Identities (Sections 1 & 2)**:
   - Selection probability $\binom{N}{n}^{-1}$ of every $n$-subset under SRSWOR, unbiasedness of
     the sample mean $\bar y_n$ for the population mean $\bar Y_N = N^{-1} \sum_{i=1}^N y_i$, and
     the sample-mean variance identity $\mathrm{var}(\bar y_n) = (n^{-1} - N^{-1}) V_N^2$ with
     $V_N^2 = (N - 1)^{-1} \sum_{i=1}^N (y_i - \bar Y_N)^2$.
   - Uniform point-replication identities $NR = Bn$ and $R(n - 1) = \lambda(N - 1)$ for any
     $(N, n, \lambda)$-BIBD ($2 \le N$), explicit first- and second-order block-sampling inclusion
     formulas $\pi_i = R / B = n / N$ and $\pi_{ij} = \lambda / B = n(n - 1) / (N(N - 1))$
     ($i \ne j$), and the equivalence between equality of Horvitz–Thompson first two moments and
     equality of sample-total first two moments under constant first-order inclusion probability
     $\pi_i = n / N$.
2. **Strength-`t` Block-Design Inclusion Equivalence**:
   - Both distinct-tuple (`u : Fin s ↪ U`) and `Finset` (`#C = s`) formulations of the order-$s$
     joint inclusion probability identity
     $\pi_{i_1 \cdots i_s} = n^{(s)} / N^{(s)} = \binom{n}{s} / \binom{N}{s}$ and its agreement
     with SRSWOR for all $1 \le s \le t$.
3. **Projective-Plane BIBD Sampling and Cyclic Shift Sampling (Subsections 3.3–3.4)**:
   - The uniform projective-plane block sampling law `Projectivization.pg2SamplingMeasure F` on
     $PG(2, F)$, its probability-measure instance, fixed-size $(q + 1)$ support, explicit first-
     and second-order inclusion probabilities, exact equality of sample-total and Horvitz–Thompson
     means and variances with SRSWOR for every population response, pushforward representation via
     `Projectivization.pg2LineBlock`, cyclic Singer shift implementation on `ZMod (q ^ 2 + q + 1)`,
     and prime-power asymptotic parameter growth on `GaloisField p m`.
4. **Higher-Order Inclusion Insufficiency Interface**:
   - Order-$t$ inclusion-matching and fixed-size support of arbitrary strength-$t$ block-design
     sequences, reduction of `ProbabilityTheory.HigherOrderInclusionInsufficiencyAt t` to
     strength-$t$ block-design sequences, and moment-matching versus limit-law separation under
     `ProbabilityTheory.HigherOrderInclusionInsufficiencyConjecture`.

## Main declarations

- `Papers.arxiv_2610_09168.isBIBD_card_filter_mem_mul_sub_one_eq`,
  `Papers.arxiv_2610_09168.isBIBD_card_filter_mem_eq_div`,
  `Papers.arxiv_2610_09168.isBIBD_card_filter_mem_congr`,
  `Papers.arxiv_2610_09168.isBIBD_mul_card_filter_mem_eq_card_mul`,
  `Papers.arxiv_2610_09168.isBIBD_replication_identities`
- `Papers.arxiv_2610_09168.uniformSubsetMeasure_real_singleton_of_card_eq`,
  `Papers.arxiv_2610_09168.finitePopMean`, `Papers.arxiv_2610_09168.finitePopVar`,
  `Papers.arxiv_2610_09168.integral_subsetSampleMean_uniformSubsetMeasure`,
  `Papers.arxiv_2610_09168.integral_subsetSampleMean_uniformSubsetMeasure_eq_finitePopMean`,
  `Papers.arxiv_2610_09168.variance_subsetSampleMean_uniformSubsetMeasure_eq_finitePopVar`,
  `Papers.arxiv_2610_09168.variance_subsetSampleMean_uniformSubsetMeasure_eq_inv_sub_inv_mul`
- `Papers.arxiv_2610_09168.uniformBlockMeasure_powersetCard_eq_one`,
  `Papers.arxiv_2610_09168.uniformBlockMeasure_powersetCard_eq_one_of_isTDesign`,
  `Papers.arxiv_2610_09168.uniformBlockMeasure_powersetCard_eq_one_of_isBIBD`,
  `Papers.arxiv_2610_09168.inclusionProb_uniformBlockMeasure_eq_card_filter_div`,
  `Papers.arxiv_2610_09168.inclusionProb_uniformBlockMeasure_of_isBIBD_eq_replication`,
  `Papers.arxiv_2610_09168.inclusionProb_uniformBlockMeasure_of_isBIBD_eq_div_card_blocks`,
  `Papers.arxiv_2610_09168.pairInclusionProb_uniformBlockMeasure_of_isBIBD_eq_div_card_blocks`,
  `Papers.arxiv_2610_09168.integral_horvitzThompsonEst_eq_iff_integral_sampleTotal_eq`,
  `Papers.arxiv_2610_09168.variance_horvitzThompsonEst_eq_iff_variance_sampleTotal_eq`,
  `Papers.arxiv_2610_09168.horvitzThompsonEst_first_two_moments_eq_iff_sampleTotal`
- `Papers.arxiv_2610_09168.tdesign_tuple_inclusionProb_eq`,
  `Papers.arxiv_2610_09168.tdesign_tuple_inclusionProb_eq_descFactorial`,
  `Papers.arxiv_2610_09168.tdesign_tuple_inclusionProb_eq_choose`,
  `Papers.arxiv_2610_09168.tdesign_tuple_inclusionProb_eq_uniformSubsetMeasure`,
  `Papers.arxiv_2610_09168.tdesign_inclusionProb_eq_srswor`,
  `Papers.arxiv_2610_09168.map_uniformOn_univ_shift_eq_uniformBlockMeasure`,
  `Papers.arxiv_2610_09168.map_mapEmbedding_uniformBlockMeasure`
- `Papers.arxiv_2610_09168.pg2SamplingMeasure`,
  `Papers.arxiv_2610_09168.pg2SamplingMeasure_def`,
  `Papers.arxiv_2610_09168.isProbabilityMeasure_pg2SamplingMeasure`,
  `Papers.arxiv_2610_09168.pg2SamplingMeasure_powersetCard_eq_one`,
  `Papers.arxiv_2610_09168.inclusionProb_pg2SamplingMeasure`,
  `Papers.arxiv_2610_09168.pairInclusionProb_pg2SamplingMeasure_of_ne`,
  `Papers.arxiv_2610_09168.pairInclusionProb_pg2SamplingMeasure_of_ne_eq_inv`,
  `Papers.arxiv_2610_09168.inclusionProb_pg2SamplingMeasure_eq_uniformSubsetMeasure`,
  `Papers.arxiv_2610_09168.pairInclusionProb_pg2SamplingMeasure_eq_uniformSubsetMeasure`,
  `Papers.arxiv_2610_09168.integral_sampleTotal_pg2SamplingMeasure_eq_uniformSubsetMeasure`,
  `Papers.arxiv_2610_09168.variance_sampleTotal_pg2SamplingMeasure_eq_uniformSubsetMeasure`
- `Papers.arxiv_2610_09168.integral_horvitzThompsonEst_pg2SamplingMeasure_eq_uniformSubsetMeasure`
- `Papers.arxiv_2610_09168.variance_horvitzThompsonEst_pg2SamplingMeasure_eq_uniformSubsetMeasure`
- `Papers.arxiv_2610_09168.pg2SamplingMeasure_eq_map_pg2LineBlock`,
  `Papers.arxiv_2610_09168.map_sampleTotal_pg2SamplingMeasure`,
  `Papers.arxiv_2610_09168.map_sampleTotal_pg2PrescribedPop_pg2SamplingMeasure`,
  `Papers.arxiv_2610_09168.map_uniformOn_zmod_cyclic_shift_eq_pg2SamplingMeasure`,
  `Papers.arxiv_2610_09168.map_sampleTotal_zmod_cyclic_shift_eq_pg2SamplingMeasure`,
  `Papers.arxiv_2610_09168.exists_cyclic_shift_pg2SamplingMeasure`,
  `Papers.arxiv_2610_09168.tendsto_pg2_galoisField_params_and_inclusion_eq`
- `Papers.arxiv_2610_09168.tdesign_seq_inclusion_matching`,
  `Papers.arxiv_2610_09168.higherOrderInclusionInsufficiencyAt_of_isTDesign_seq`,
  `Papers.arxiv_2610_09168.insufficiencyAt_of_higherOrderInclusionInsufficiencyConjecture`,
  `Papers.arxiv_2610_09168.exists_moment_eq_and_limit_ne_of_higherOrderInclusionInsufficiencyAt`

## Source correspondence

- `main_2026Oct6.tex` (`arXiv:2610.09168v1`):
  - Section 1 (Introduction, SRSWOR and Horvitz–Thompson moment structure):
    `uniformSubsetMeasure_real_singleton_of_card_eq`,
    `finitePopMean`, `finitePopVar`,
    `integral_subsetSampleMean_uniformSubsetMeasure`,
    `integral_subsetSampleMean_uniformSubsetMeasure_eq_finitePopMean`,
    `variance_subsetSampleMean_uniformSubsetMeasure_eq_finitePopVar`,
    `variance_subsetSampleMean_uniformSubsetMeasure_eq_inv_sub_inv_mul`.
  - Section 2, BIBD parameters, inclusion probabilities, and moment
    equivalence:
    `isBIBD_card_filter_mem_mul_sub_one_eq`, `isBIBD_card_filter_mem_eq_div`,
    `isBIBD_card_filter_mem_congr`, `isBIBD_mul_card_filter_mem_eq_card_mul`,
    `isBIBD_replication_identities`,
    `uniformBlockMeasure_powersetCard_eq_one_of_isBIBD`,
    `inclusionProb_uniformBlockMeasure_eq_card_filter_div`,
    `inclusionProb_uniformBlockMeasure_of_isBIBD_eq_replication`,
    `inclusionProb_uniformBlockMeasure_of_isBIBD_eq_div_card_blocks`,
    `pairInclusionProb_uniformBlockMeasure_of_isBIBD_eq_div_card_blocks`,
    `integral_horvitzThompsonEst_eq_iff_integral_sampleTotal_eq`,
    `variance_horvitzThompsonEst_eq_iff_variance_sampleTotal_eq`,
    `horvitzThompsonEst_first_two_moments_eq_iff_sampleTotal`.
  - `\label{thm:tdesign}`:
    `tdesign_tuple_inclusionProb_eq`,
    `tdesign_tuple_inclusionProb_eq_descFactorial`,
    `tdesign_tuple_inclusionProb_eq_choose`,
    `tdesign_tuple_inclusionProb_eq_uniformSubsetMeasure`,
    `tdesign_inclusionProb_eq_srswor`.
  - Subsection `\label{subsec:BIBD}` (sampling corollaries of $PG(2, q)$):
    `pg2SamplingMeasure`,
    `isProbabilityMeasure_pg2SamplingMeasure`,
    `pg2SamplingMeasure_powersetCard_eq_one`,
    `inclusionProb_pg2SamplingMeasure`,
    `pairInclusionProb_pg2SamplingMeasure_of_ne`,
    `pairInclusionProb_pg2SamplingMeasure_of_ne_eq_inv`,
    `inclusionProb_pg2SamplingMeasure_eq_uniformSubsetMeasure`,
    `pairInclusionProb_pg2SamplingMeasure_eq_uniformSubsetMeasure`,
    `integral_sampleTotal_pg2SamplingMeasure_eq_uniformSubsetMeasure`,
    `variance_sampleTotal_pg2SamplingMeasure_eq_uniformSubsetMeasure`,
    `integral_horvitzThompsonEst_pg2SamplingMeasure_eq_uniformSubsetMeasure`,
    `variance_horvitzThompsonEst_pg2SamplingMeasure_eq_uniformSubsetMeasure`,
    `pg2SamplingMeasure_eq_map_pg2LineBlock`,
    `map_sampleTotal_pg2SamplingMeasure`,
    `map_sampleTotal_pg2PrescribedPop_pg2SamplingMeasure`,
    `tendsto_pg2_galoisField_params_and_inclusion_eq`.
  - Subsection `\label{subsec:cyclic}` (cyclic translation sampling implementation):
    `map_uniformOn_univ_shift_eq_uniformBlockMeasure`,
    `map_mapEmbedding_uniformBlockMeasure`,
    `map_uniformOn_zmod_cyclic_shift_eq_pg2SamplingMeasure`,
    `map_sampleTotal_zmod_cyclic_shift_eq_pg2SamplingMeasure`,
    `exists_cyclic_shift_pg2SamplingMeasure`.
  - Section 6:
    `tdesign_seq_inclusion_matching`,
    `higherOrderInclusionInsufficiencyAt_of_isTDesign_seq`,
    `insufficiencyAt_of_higherOrderInclusionInsufficiencyConjecture`,
    `exists_moment_eq_and_limit_ne_of_higherOrderInclusionInsufficiencyAt`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset Matrix MeasureTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2610_09168

open ProbabilityTheory Projectivization GaloisField
open scoped Papers.arxiv_2610_09168

/-! ### 1. Combinatorial BIBD Point-Replication and Block-Counting Identities -/

section BIBDReplication

variable {U : Type*} [Fintype U]

/-- Point-replication relation $R(n - 1) = \lambda(N - 1)$ in an `(N, n, lam)`-BIBD `B` on `U`:
for every unit `i : U`, `#(B.filter (i ∈ ·)) * (n - 1) = lam * (N - 1)`. -/
theorem isBIBD_card_filter_mem_mul_sub_one_eq [DecidableEq U] {N n lam : ℕ}
    {B : Finset (Finset U)} (hB : B.IsBIBD N n lam) (i : U) :
    #(B.filter (i ∈ ·)) * (n - 1) = lam * (N - 1) := by
  have hT : B.IsTDesign 2 N n lam := (Finset.isBIBD_def N n lam B).mp hB
  simpa using hT.card_filter_mem_mul_eq (by decide : 1 ≤ 2) i

/-- Explicit point-replication count in an `(N, n, lam)`-BIBD `B` on `U` (`2 ≤ N`): every unit
`i : U` lies in `lam * (N - 1) / (n - 1)` blocks of `B`. -/
theorem isBIBD_card_filter_mem_eq_div [DecidableEq U] {N n lam : ℕ}
    {B : Finset (Finset U)} (hB : B.IsBIBD N n lam) (hN : 2 ≤ N) (i : U) :
    #(B.filter (i ∈ ·)) = lam * (N - 1) / (n - 1) := by
  have hT : B.IsTDesign 2 N n lam := (Finset.isBIBD_def N n lam B).mp hB
  have hn2 : 2 ≤ n := (hT.le_of_isTDesign hN).1
  rw [← isBIBD_card_filter_mem_mul_sub_one_eq hB i, Nat.mul_div_cancel _ (by omega)]

/-- Uniform point replication in an `(N, n, lam)`-BIBD `B` (`2 ≤ N`): any two population units
`i, j : U` appear in the same number of blocks of `B`. -/
theorem isBIBD_card_filter_mem_congr [DecidableEq U] {N n lam : ℕ}
    {B : Finset (Finset U)} (hB : B.IsBIBD N n lam) (hN : 2 ≤ N) (i j : U) :
    #(B.filter (i ∈ ·)) = #(B.filter (j ∈ ·)) := by
  rw [isBIBD_card_filter_mem_eq_div hB hN i, isBIBD_card_filter_mem_eq_div hB hN j]

/-- Total incidence identity $NR = Bn$ in an `(N, n, lam)`-BIBD `B` (`2 ≤ N`): for every unit
`i : U`, `N * #(B.filter (i ∈ ·)) = #B * n`. -/
theorem isBIBD_mul_card_filter_mem_eq_card_mul [DecidableEq U] {N n lam : ℕ}
    {B : Finset (Finset U)} (hB : B.IsBIBD N n lam) (hN : 2 ≤ N) (i : U) :
    N * #(B.filter (i ∈ ·)) = #B * n := by
  have hsum : ∑ j : U, #(B.filter (j ∈ ·)) = ∑ β ∈ B, #β := by
    calc ∑ j : U, #(B.filter (j ∈ ·))
        = ∑ j : U, ∑ β ∈ B, if j ∈ β then 1 else 0 :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.card_filter _ _
      _ = ∑ β ∈ B, ∑ j : U, if j ∈ β then 1 else 0 := Finset.sum_comm
      _ = ∑ β ∈ B, #β := Finset.sum_congr rfl fun β _ ↦ by
          rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hL : ∑ j : U, #(B.filter (j ∈ ·)) = N * #(B.filter (i ∈ ·)) := by
    rw [Finset.sum_congr rfl fun j _ ↦ isBIBD_card_filter_mem_congr hB hN j i, Finset.sum_const,
      Finset.card_univ, hB.card_ground, smul_eq_mul]
  have hR : ∑ β ∈ B, #β = #B * n := by
    rw [Finset.sum_congr rfl fun β hβ ↦ hB.card_block hβ, Finset.sum_const, smul_eq_mul]
  linarith

/-- Standard BIBD parameter identities $NR = Bn$ and $R(n - 1) = \lambda(N - 1)$ for any
`(N, n, lam)`-BIBD `B` on `U` (`2 ≤ N`), stated with `R = lam * (N - 1) / (n - 1)` without
requiring `[DecidableEq U]`. -/
theorem isBIBD_replication_identities {N n lam : ℕ} {B : Finset (Finset U)}
    (hB : B.IsBIBD N n lam) (hN : 2 ≤ N) :
    let R := lam * (N - 1) / (n - 1)
    N * R = #B * n ∧ R * (n - 1) = lam * (N - 1) := by
  classical
  intro R
  have hUN : Fintype.card U = N := hB.card_ground
  obtain ⟨i⟩ : Nonempty U := Fintype.card_pos_iff.mp (by omega)
  have hR : #(B.filter (i ∈ ·)) = R := isBIBD_card_filter_mem_eq_div hB hN i
  exact ⟨hR ▸ isBIBD_mul_card_filter_mem_eq_card_mul hB hN i,
    hR ▸ isBIBD_card_filter_mem_mul_sub_one_eq hB i⟩

end BIBDReplication

/-! ### 2. SRSWOR Moments, BIBD Inclusion Formulas, and Strength-`t` Inclusion Equivalence -/

section SRSWORMoments

/-- Under SRSWOR of size `n` on a finite population `U`, every subset `s : Finset U` of size
`#s = n` is selected with probability `((Fintype.card U).choose n : ℝ)⁻¹`. -/
theorem uniformSubsetMeasure_real_singleton_of_card_eq {U : Type*} [Fintype U] {n : ℕ}
    {s : Finset U} (hs : #s = n) :
    (uniformSubsetMeasure U n).real {s} = ((Fintype.card U).choose n : ℝ)⁻¹ := by
  classical
  have hmem : s ∈ (Finset.univ : Finset U).powersetCard n :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ s, hs⟩
  have hinter : (Finset.univ : Finset U).powersetCard n ∩ {s} = {s} :=
    Finset.inter_eq_right.mpr (Finset.singleton_subset_iff.mpr hmem)
  rw [uniformSubsetMeasure_def, Measure.real,
    show ({s} : Set (Finset U)) = (({s} : Finset (Finset U)) : Set (Finset U)) by simp,
    uniformOn_apply_finset, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
    hinter, Finset.card_singleton, Finset.card_powersetCard, Finset.card_univ, Nat.cast_one,
    one_div]

/-- Finite-population mean $\bar Y_N = |U|⁻¹ \sum_{i \in U} y_i$ of a response `y : U → ℝ` on a
finite population `U` (evaluating to `0` when `U` is empty). -/
noncomputable def finitePopMean {U : Type*} [Fintype U] (y : U → ℝ) : ℝ :=
  (Fintype.card U : ℝ)⁻¹ * ∑ i : U, y i

/-- Function-level unfolding of `ProbabilityTheory.finitePopMean`. -/
theorem finitePopMean_def {U : Type*} [Fintype U] :
    finitePopMean (U := U) = fun y ↦ (Fintype.card U : ℝ)⁻¹ * ∑ i : U, y i := rfl

@[simp, grind =]
theorem finitePopMean_apply {U : Type*} [Fintype U] (y : U → ℝ) :
    finitePopMean y = (Fintype.card U : ℝ)⁻¹ * ∑ i : U, y i := rfl

/-- Finite-population variance $V_N^2 = (|U| - 1)⁻¹ \sum_{i \in U} (y_i - \bar Y_N)^2$ of a
response `y : U → ℝ` on a finite population `U` (with `2 ≤ Fintype.card U` in variance theorems so
`|U| - 1 > 0`). -/
noncomputable def finitePopVar {U : Type*} [Fintype U] (y : U → ℝ) : ℝ :=
  ((Fintype.card U : ℝ) - 1)⁻¹ * ∑ i : U, (y i - finitePopMean y) ^ 2

/-- Function-level unfolding of `ProbabilityTheory.finitePopVar`. -/
theorem finitePopVar_def {U : Type*} [Fintype U] :
    finitePopVar (U := U) =
      fun y ↦ ((Fintype.card U : ℝ) - 1)⁻¹ * ∑ i : U, (y i - finitePopMean y) ^ 2 := rfl

@[simp, grind =]
theorem finitePopVar_apply {U : Type*} [Fintype U] (y : U → ℝ) :
    finitePopVar y = ((Fintype.card U : ℝ) - 1)⁻¹ * ∑ i : U, (y i - finitePopMean y) ^ 2 := rfl

private lemma subsetSampleMean_ae_eq_inv_mul_sampleTotal {U : Type*} [Fintype U] {n : ℕ}
    (hn : n ≤ Fintype.card U) (y : U → ℝ) :
    subsetSampleMean (id : Finset U → Finset U) y =ᵐ[uniformSubsetMeasure U n]
      fun S ↦ (n : ℝ)⁻¹ * sampleTotal id y S := by
  rw [EventuallyEq, ae_iff]
  have _ := isProbabilityMeasure_uniformSubsetMeasure (U := U) hn
  have hself : uniformSubsetMeasure U n
      (((Finset.univ : Finset U).powersetCard n : Finset (Finset U)) : Set (Finset U)) = 1 := by
    rw [uniformSubsetMeasure_def]
    exact uniformOn_self (Finset.finite_toSet _)
      (Finset.powersetCard_nonempty.mpr (by simpa using hn))
  have hcompl_zero : uniformSubsetMeasure U n
      (((Finset.univ : Finset U).powersetCard n : Finset (Finset U)) : Set (Finset U))ᶜ = 0 := by
    rw [prob_compl_eq_one_sub (Finset.finite_toSet _).measurableSet, hself, tsub_self]
  have hsub : {S : Finset U | subsetSampleMean id y S ≠ (n : ℝ)⁻¹ * sampleTotal id y S} ⊆
      (((Finset.univ : Finset U).powersetCard n : Finset (Finset U)) : Set (Finset U))ᶜ :=
    fun S hS hmem ↦ hS (by
      simp [subsetSampleMean_apply, sampleTotal_apply, (Finset.mem_powersetCard.mp hmem).2])
  exact measure_mono_null hsub hcompl_zero

/-- **Unbiasedness of the SRSWOR sample mean**: for `1 ≤ n ≤ Fintype.card U` and any finite
population response `y : U → ℝ`, the expectation of `subsetSampleMean id y` under
`uniformSubsetMeasure U n` equals `(Fintype.card U : ℝ)⁻¹ * ∑ i : U, y i`. -/
theorem integral_subsetSampleMean_uniformSubsetMeasure {U : Type*} [Fintype U] {n : ℕ}
    (hn1 : 1 ≤ n) (hn : n ≤ Fintype.card U) (y : U → ℝ) :
    ∫ S, subsetSampleMean id y S ∂(uniformSubsetMeasure U n) =
      (Fintype.card U : ℝ)⁻¹ * ∑ i : U, y i := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN_ne : (Fintype.card U : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [integral_congr_ae (subsetSampleMean_ae_eq_inv_mul_sampleTotal hn y), integral_const_mul,
    integral_sampleTotal_uniformSubsetMeasure hn1 hn y]
  field_simp [hn_ne, hN_ne]

/-- Expectation of `subsetSampleMean id y` under SRSWOR (`1 ≤ n ≤ Fintype.card U`) equals
`finitePopMean y`. -/
theorem integral_subsetSampleMean_uniformSubsetMeasure_eq_finitePopMean {U : Type*} [Fintype U]
    {n : ℕ} (hn1 : 1 ≤ n) (hn : n ≤ Fintype.card U) (y : U → ℝ) :
    ∫ S, subsetSampleMean id y S ∂(uniformSubsetMeasure U n) = finitePopMean y :=
  integral_subsetSampleMean_uniformSubsetMeasure hn1 hn y

/-- **SRSWOR sample-mean variance formula** (`2 ≤ Fintype.card U`, `1 ≤ n ≤ Fintype.card U`):
`Var[subsetSampleMean id y; uniformSubsetMeasure U n] = (n⁻¹ - |U|⁻¹) * finitePopVar y`. -/
theorem variance_subsetSampleMean_uniformSubsetMeasure_eq_finitePopVar {U : Type*} [Fintype U]
    {n : ℕ} (hU : 2 ≤ Fintype.card U) (hn1 : 1 ≤ n) (hn : n ≤ Fintype.card U) (y : U → ℝ) :
    Var[subsetSampleMean id y; uniformSubsetMeasure U n] =
      ((n : ℝ)⁻¹ - (Fintype.card U : ℝ)⁻¹) * finitePopVar y := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN_ne : (Fintype.card U : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN1_ne : (Fintype.card U : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (Fintype.card U : ℝ) := by exact_mod_cast hU
    linarith
  have hssq : ∑ i : U, (y i - (Fintype.card U : ℝ)⁻¹ * ∑ j : U, y j) ^ 2 =
      (Fintype.card U : ℝ)⁻¹ *
        ((Fintype.card U : ℝ) * ∑ i : U, y i ^ 2 - (∑ i : U, y i) ^ 2) := by
    set S₁ : ℝ := ∑ j : U, y j
    have hexp : ∀ i : U, (y i - (Fintype.card U : ℝ)⁻¹ * S₁) ^ 2 =
        y i ^ 2 - 2 * ((Fintype.card U : ℝ)⁻¹ * S₁) * y i +
          ((Fintype.card U : ℝ)⁻¹ * S₁) ^ 2 := fun i ↦ by ring
    rw [Finset.sum_congr rfl fun i _ ↦ hexp i, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp [hN_ne]
    ring
  rw [variance_subsetSampleMean_uniformSubsetMeasure hU hn1 hn y, finitePopVar_apply,
    finitePopMean_apply, hssq]
  field_simp [hn_ne, hN_ne, hN1_ne]

/-- Inline expanded form of the SRSWOR sample-mean variance identity
$\mathrm{var}(\bar y_n) = (n^{-1} - N^{-1}) V_N^2$ (`2 ≤ Fintype.card U`,
`1 ≤ n ≤ Fintype.card U`). -/
theorem variance_subsetSampleMean_uniformSubsetMeasure_eq_inv_sub_inv_mul {U : Type*} [Fintype U]
    {n : ℕ} (hU : 2 ≤ Fintype.card U) (hn1 : 1 ≤ n) (hn : n ≤ Fintype.card U) (y : U → ℝ) :
    Var[subsetSampleMean id y; uniformSubsetMeasure U n] =
      ((n : ℝ)⁻¹ - (Fintype.card U : ℝ)⁻¹) *
        (((Fintype.card U : ℝ) - 1)⁻¹ *
          ∑ i : U, (y i - (Fintype.card U : ℝ)⁻¹ * ∑ j : U, y j) ^ 2) := by
  simpa only [finitePopVar_apply, finitePopMean_apply] using
    variance_subsetSampleMean_uniformSubsetMeasure_eq_finitePopVar hU hn1 hn y

end SRSWORMoments

section BIBDInclusionAndMoments

/-- Uniform block sampling from any nonempty `n`-uniform block family `B` on a finite population
`U` assigns probability `1` to the fixed-size subset event `(Finset.univ).powersetCard n`. -/
theorem uniformBlockMeasure_powersetCard_eq_one {U : Type*} [Fintype U] {n : ℕ}
    {B : Finset (Finset U)} (hB : B.Nonempty) (hcard : ∀ β ∈ B, #β = n) :
    uniformBlockMeasure B
      (((Finset.univ : Finset U).powersetCard n : Finset (Finset U)) : Set (Finset U)) = 1 := by
  have _ := isProbabilityMeasure_uniformBlockMeasure hB
  have hself : uniformBlockMeasure B (B : Set (Finset U)) = 1 := by
    rw [uniformBlockMeasure_def]
    exact uniformOn_self B.finite_toSet (by simpa using hB)
  have hsub : (B : Set (Finset U)) ⊆
      (((Finset.univ : Finset U).powersetCard n : Finset (Finset U)) : Set (Finset U)) :=
    fun β hβ ↦ Finset.mem_coe.mpr
      (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ β, hcard β (Finset.mem_coe.mp hβ)⟩)
  exact le_antisymm prob_le_one (hself ▸ measure_mono hsub)

/-- Uniform block sampling from any `t`-`(N, n, lam)`-design `B` (`t ≤ N`) is supported with
probability `1` on `n`-element subsets `(Finset.univ).powersetCard n`. -/
theorem uniformBlockMeasure_powersetCard_eq_one_of_isTDesign {U : Type*} [Fintype U]
    {t N n lam : ℕ} {B : Finset (Finset U)} (hB : B.IsTDesign t N n lam) (htN : t ≤ N) :
    uniformBlockMeasure B
      (((Finset.univ : Finset U).powersetCard n : Finset (Finset U)) : Set (Finset U)) = 1 :=
  uniformBlockMeasure_powersetCard_eq_one (hB.nonempty htN) fun _ hβ ↦ hB.card_block hβ

/-- Uniform block sampling from any `(N, n, lam)`-BIBD `B` (`2 ≤ N`) is supported with probability
`1` on `n`-element subsets `(Finset.univ).powersetCard n`. -/
theorem uniformBlockMeasure_powersetCard_eq_one_of_isBIBD {U : Type*} [Fintype U]
    {N n lam : ℕ} {B : Finset (Finset U)} (hB : B.IsBIBD N n lam) (hN : 2 ≤ N) :
    uniformBlockMeasure B
      (((Finset.univ : Finset U).powersetCard n : Finset (Finset U)) : Set (Finset U)) = 1 :=
  uniformBlockMeasure_powersetCard_eq_one_of_isTDesign
    ((Finset.isBIBD_def N n lam B).mp hB) hN

/-- Under uniform block sampling from a finite block family `B` on `U`, the first-order inclusion
probability of unit `i : U` equals `#(B.filter (i ∈ ·)) / #B`. -/
theorem inclusionProb_uniformBlockMeasure_eq_card_filter_div {U : Type*} [Finite U]
    [DecidableEq U] (B : Finset (Finset U)) (i : U) :
    inclusionProb (uniformBlockMeasure B) id i = (#(B.filter (i ∈ ·)) : ℝ) / (#B : ℝ) := by
  let _ : Fintype U := Fintype.ofFinite U
  have hset : {S : Finset U | i ∈ S} =
      ((Finset.univ.filter (fun S : Finset U ↦ i ∈ S) : Finset (Finset U)) : Set (Finset U)) := by
    ext S; simp
  have hinter : B ∩ Finset.univ.filter (fun S : Finset U ↦ i ∈ S) = B.filter (i ∈ ·) := by
    ext S; simp
  rw [inclusionProb_def]
  change (uniformBlockMeasure B).real {S : Finset U | i ∈ S} = _
  rw [uniformBlockMeasure_def, Measure.real, hset, uniformOn_apply_finset, ENNReal.toReal_div,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast, hinter]

/-- Explicit first-order inclusion probability chain $\pi_i = R / B = n / N$ for uniform block
sampling from an `(N, n, lam)`-BIBD `B` (`2 ≤ N`), with `R = #(B.filter (i ∈ ·))`. -/
theorem inclusionProb_uniformBlockMeasure_of_isBIBD_eq_replication {U : Type*} [Fintype U]
    [DecidableEq U] {N n lam : ℕ} {B : Finset (Finset U)} (hB : B.IsBIBD N n lam)
    (hN : 2 ≤ N) (i : U) :
    inclusionProb (uniformBlockMeasure B) id i = (#(B.filter (i ∈ ·)) : ℝ) / (#B : ℝ) ∧
      (#(B.filter (i ∈ ·)) : ℝ) / (#B : ℝ) = (n : ℝ) / (N : ℝ) := by
  have h1 := inclusionProb_uniformBlockMeasure_eq_card_filter_div B i
  exact ⟨h1, h1.symm.trans (inclusionProb_uniformBlockMeasure_of_isBIBD hB hN i)⟩

/-- First-order BIBD inclusion probability chain $\pi_i = R / B = n / N$ (`2 ≤ N`) stated with
`R = lam * (N - 1) / (n - 1)` without requiring `[DecidableEq U]`. -/
theorem inclusionProb_uniformBlockMeasure_of_isBIBD_eq_div_card_blocks {U : Type*} [Fintype U]
    {N n lam : ℕ} {B : Finset (Finset U)} (hB : B.IsBIBD N n lam) (hN : 2 ≤ N) (i : U) :
    let R := lam * (N - 1) / (n - 1)
    inclusionProb (uniformBlockMeasure B) id i = (R : ℝ) / (#B : ℝ) ∧
      (R : ℝ) / (#B : ℝ) = (n : ℝ) / (N : ℝ) := by
  classical
  intro R
  have hR : #(B.filter (i ∈ ·)) = R := isBIBD_card_filter_mem_eq_div hB hN i
  simpa only [hR] using inclusionProb_uniformBlockMeasure_of_isBIBD_eq_replication hB hN i

/-- Explicit off-diagonal second-order inclusion probability chain
$\pi_{ij} = \lambda / B = n(n - 1) / (N(N - 1))$ (`i ≠ j`) under uniform block sampling from an
`(N, n, lam)`-BIBD `B`. -/
theorem pairInclusionProb_uniformBlockMeasure_of_isBIBD_eq_div_card_blocks {U : Type*} [Fintype U]
    {N n lam : ℕ} {B : Finset (Finset U)} (hB : B.IsBIBD N n lam) {i j : U} (hij : i ≠ j) :
    pairInclusionProb (uniformBlockMeasure B) id i j = (lam : ℝ) / (#B : ℝ) ∧
      (lam : ℝ) / (#B : ℝ) = ((n : ℝ) * ((n : ℝ) - 1)) / ((N : ℝ) * ((N : ℝ) - 1)) := by
  classical
  have hset : {S : Finset U | i ∈ S ∧ j ∈ S} =
      ((Finset.univ.filter (fun S : Finset U ↦ i ∈ S ∧ j ∈ S) : Finset (Finset U)) :
        Set (Finset U)) := by ext S; simp
  have hinter : B ∩ Finset.univ.filter (fun S : Finset U ↦ i ∈ S ∧ j ∈ S) =
      B.filter (fun β ↦ i ∈ β ∧ j ∈ β) := by ext S; simp
  have h1 : pairInclusionProb (uniformBlockMeasure B) id i j = (lam : ℝ) / (#B : ℝ) := by
    rw [pairInclusionProb_def]
    change (uniformBlockMeasure B).real {S : Finset U | i ∈ S ∧ j ∈ S} = _
    rw [uniformBlockMeasure_def, Measure.real, hset, uniformOn_apply_finset, ENNReal.toReal_div,
      ENNReal.toReal_natCast, ENNReal.toReal_natCast, hinter, hB.card_filter_pair_eq hij]
  exact ⟨h1, h1.symm.trans (pairInclusionProb_uniformBlockMeasure_of_isBIBD_of_ne hB hij)⟩

/-- When two sampling designs `(μ₁, S₁)` and `(μ₂, S₂)` share the same positive constant
first-order inclusion probability `π_i = n / N` (`1 ≤ n`, `1 ≤ N`), equality of their
Horvitz–Thompson expectations is equivalent to equality of their sample-total expectations. -/
theorem integral_horvitzThompsonEst_eq_iff_integral_sampleTotal_eq {Ω₁ Ω₂ U : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂}
    {S₁ : Ω₁ → Finset U} {S₂ : Ω₂ → Finset U} {n N : ℕ} (hn : 1 ≤ n) (hN : 1 ≤ N)
    (hπ₁ : ∀ i : U, inclusionProb μ₁ S₁ i = (n : ℝ) / (N : ℝ))
    (hπ₂ : ∀ i : U, inclusionProb μ₂ S₂ i = (n : ℝ) / (N : ℝ)) (y : U → ℝ) :
    (∫ ω, horvitzThompsonEst μ₁ S₁ y ω ∂μ₁ = ∫ ω, horvitzThompsonEst μ₂ S₂ y ω ∂μ₂) ↔
      (∫ ω, sampleTotal S₁ y ω ∂μ₁ = ∫ ω, sampleTotal S₂ y ω ∂μ₂) := by
  have hc_ne : ((n : ℝ) / (N : ℝ))⁻¹ ≠ 0 :=
    inv_ne_zero (div_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (Nat.cast_ne_zero.mpr (by omega)))
  have hf₁ : horvitzThompsonEst μ₁ S₁ y = fun ω ↦ ((n : ℝ) / (N : ℝ))⁻¹ * sampleTotal S₁ y ω :=
    funext (horvitzThompsonEst_eq_inv_mul_sampleTotal hπ₁ y)
  have hf₂ : horvitzThompsonEst μ₂ S₂ y = fun ω ↦ ((n : ℝ) / (N : ℝ))⁻¹ * sampleTotal S₂ y ω :=
    funext (horvitzThompsonEst_eq_inv_mul_sampleTotal hπ₂ y)
  rw [hf₁, hf₂, integral_const_mul, integral_const_mul, mul_right_inj' hc_ne]

/-- When two sampling designs `(μ₁, S₁)` and `(μ₂, S₂)` share the same positive constant
first-order inclusion probability `π_i = n / N` (`1 ≤ n`, `1 ≤ N`), equality of their
Horvitz–Thompson variances is equivalent to equality of their sample-total variances. -/
theorem variance_horvitzThompsonEst_eq_iff_variance_sampleTotal_eq {Ω₁ Ω₂ U : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂}
    {S₁ : Ω₁ → Finset U} {S₂ : Ω₂ → Finset U} {n N : ℕ} (hn : 1 ≤ n) (hN : 1 ≤ N)
    (hπ₁ : ∀ i : U, inclusionProb μ₁ S₁ i = (n : ℝ) / (N : ℝ))
    (hπ₂ : ∀ i : U, inclusionProb μ₂ S₂ i = (n : ℝ) / (N : ℝ)) (y : U → ℝ) :
    (Var[horvitzThompsonEst μ₁ S₁ y; μ₁] = Var[horvitzThompsonEst μ₂ S₂ y; μ₂]) ↔
      (Var[sampleTotal S₁ y; μ₁] = Var[sampleTotal S₂ y; μ₂]) := by
  have hc2_ne : (((n : ℝ) / (N : ℝ))⁻¹) ^ 2 ≠ 0 := pow_ne_zero 2
    (inv_ne_zero (div_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (Nat.cast_ne_zero.mpr (by omega))))
  have hf₁ : horvitzThompsonEst μ₁ S₁ y = fun ω ↦ ((n : ℝ) / (N : ℝ))⁻¹ * sampleTotal S₁ y ω :=
    funext (horvitzThompsonEst_eq_inv_mul_sampleTotal hπ₁ y)
  have hf₂ : horvitzThompsonEst μ₂ S₂ y = fun ω ↦ ((n : ℝ) / (N : ℝ))⁻¹ * sampleTotal S₂ y ω :=
    funext (horvitzThompsonEst_eq_inv_mul_sampleTotal hπ₂ y)
  rw [hf₁, hf₂, variance_const_mul, variance_const_mul, mul_right_inj' hc2_ne]

/-- Under constant first-order inclusion probabilities `π_i = n / N` (`1 ≤ n`, `1 ≤ N`), equality
of the first two moments (expectation and variance) of the Horvitz–Thompson estimators is
equivalent to equality of the first two moments of the corresponding sample totals. -/
theorem horvitzThompsonEst_first_two_moments_eq_iff_sampleTotal {Ω₁ Ω₂ U : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂}
    {S₁ : Ω₁ → Finset U} {S₂ : Ω₂ → Finset U} {n N : ℕ} (hn : 1 ≤ n) (hN : 1 ≤ N)
    (hπ₁ : ∀ i : U, inclusionProb μ₁ S₁ i = (n : ℝ) / (N : ℝ))
    (hπ₂ : ∀ i : U, inclusionProb μ₂ S₂ i = (n : ℝ) / (N : ℝ)) (y : U → ℝ) :
    (∫ ω, horvitzThompsonEst μ₁ S₁ y ω ∂μ₁ = ∫ ω, horvitzThompsonEst μ₂ S₂ y ω ∂μ₂ ∧
        Var[horvitzThompsonEst μ₁ S₁ y; μ₁] = Var[horvitzThompsonEst μ₂ S₂ y; μ₂]) ↔
      (∫ ω, sampleTotal S₁ y ω ∂μ₁ = ∫ ω, sampleTotal S₂ y ω ∂μ₂ ∧
        Var[sampleTotal S₁ y; μ₁] = Var[sampleTotal S₂ y; μ₂]) :=
  and_congr (integral_horvitzThompsonEst_eq_iff_integral_sampleTotal_eq hn hN hπ₁ hπ₂ y)
    (variance_horvitzThompsonEst_eq_iff_variance_sampleTotal_eq hn hN hπ₁ hπ₂ y)

end BIBDInclusionAndMoments

section TDesignInclusionTheorem

private lemma setOf_forall_mem_eq_subset_map {U : Type*} {s : ℕ} (u : Fin s ↪ U) :
    {S : Finset U | ∀ k : Fin s, u k ∈ S} = {S : Finset U | Finset.univ.map u ⊆ S} := by
  ext S; simp [Finset.subset_iff]

/-- **Strength-`t` block-design joint inclusion theorem (distinct-tuple form)**: if `B` is a
`t`-`(N, n, lam)`-design on a finite population `U` with `t ≤ N`, then for every `1 ≤ s ≤ t` and
every tuple `u : Fin s ↪ U` of `s` distinct units, the joint inclusion probability
`(uniformBlockMeasure B).real {S | ∀ k, u k ∈ S}` equals `n^{(s)} / N^{(s)}`,
`n.choose s / N.choose s`, and the SRSWOR joint inclusion probability
`(uniformSubsetMeasure U n).real {S | ∀ k, u k ∈ S}`. -/
theorem tdesign_tuple_inclusionProb_eq {U : Type*} [Fintype U]
    {t N n lam s : ℕ} {B : Finset (Finset U)} (hB : B.IsTDesign t N n lam)
    (htN : t ≤ N) (hs1 : 1 ≤ s) (hst : s ≤ t) (u : Fin s ↪ U) :
    (uniformBlockMeasure B).real {S | ∀ k : Fin s, u k ∈ S} =
        (Nat.descFactorial n s : ℝ) / (Nat.descFactorial N s : ℝ) ∧
      (uniformBlockMeasure B).real {S | ∀ k : Fin s, u k ∈ S} =
        (n.choose s : ℝ) / (N.choose s : ℝ) ∧
      (uniformBlockMeasure B).real {S | ∀ k : Fin s, u k ∈ S} =
        (uniformSubsetMeasure U n).real {S | ∀ k : Fin s, u k ∈ S} := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hs1
  let C : Finset U := Finset.univ.map u
  have hC : #C = m + 1 := by rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hB_eq : (uniformBlockMeasure B).real {S | ∀ k : Fin (m + 1), u k ∈ S} =
      jointInclusionProb (uniformBlockMeasure B) id C := by
    rw [setOf_forall_mem_eq_subset_map, jointInclusionProb_def]; rfl
  have hSRS_eq : (uniformSubsetMeasure U n).real {S | ∀ k : Fin (m + 1), u k ∈ S} =
      jointInclusionProb (uniformSubsetMeasure U n) id C := by
    rw [setOf_forall_mem_eq_subset_map, jointInclusionProb_def]; rfl
  rw [hB_eq, hSRS_eq]
  exact ⟨jointInclusionProb_uniformBlockMeasure_eq_descFactorial_of_isTDesign hB htN hst hC,
    jointInclusionProb_uniformBlockMeasure_of_isTDesign hB htN hst hC,
    jointInclusionProb_uniformBlockMeasure_eq_uniformSubsetMeasure_of_isTDesign hB htN hst hC⟩

/-- Falling-factorial formula `(uniformBlockMeasure B).real {S | ∀ k, u k ∈ S} = n^{(s)} / N^{(s)}`
for `s` distinct units `u : Fin s ↪ U` (`1 ≤ s ≤ t`) under uniform sampling from a
`t`-`(N, n, lam)`-design (`t ≤ N`). -/
theorem tdesign_tuple_inclusionProb_eq_descFactorial {U : Type*} [Fintype U]
    {t N n lam s : ℕ} {B : Finset (Finset U)} (hB : B.IsTDesign t N n lam)
    (htN : t ≤ N) (hs1 : 1 ≤ s) (hst : s ≤ t) (u : Fin s ↪ U) :
    (uniformBlockMeasure B).real {S | ∀ k : Fin s, u k ∈ S} =
      (Nat.descFactorial n s : ℝ) / (Nat.descFactorial N s : ℝ) :=
  (tdesign_tuple_inclusionProb_eq hB htN hs1 hst u).1

/-- Binomial-ratio formula
`(uniformBlockMeasure B).real {S | ∀ k, u k ∈ S} = n.choose s / N.choose s` for `s` distinct units
`u : Fin s ↪ U` (`1 ≤ s ≤ t`) under uniform sampling from a `t`-`(N, n, lam)`-design (`t ≤ N`). -/
theorem tdesign_tuple_inclusionProb_eq_choose {U : Type*} [Fintype U]
    {t N n lam s : ℕ} {B : Finset (Finset U)} (hB : B.IsTDesign t N n lam)
    (htN : t ≤ N) (hs1 : 1 ≤ s) (hst : s ≤ t) (u : Fin s ↪ U) :
    (uniformBlockMeasure B).real {S | ∀ k : Fin s, u k ∈ S} =
      (n.choose s : ℝ) / (N.choose s : ℝ) :=
  (tdesign_tuple_inclusionProb_eq hB htN hs1 hst u).2.1

/-- Agreement of distinct-tuple joint inclusion probabilities of order `1 ≤ s ≤ t` between uniform
sampling from a `t`-`(N, n, lam)`-design (`t ≤ N`) and SRSWOR of size `n`. -/
theorem tdesign_tuple_inclusionProb_eq_uniformSubsetMeasure {U : Type*} [Fintype U]
    {t N n lam s : ℕ} {B : Finset (Finset U)} (hB : B.IsTDesign t N n lam)
    (htN : t ≤ N) (hs1 : 1 ≤ s) (hst : s ≤ t) (u : Fin s ↪ U) :
    (uniformBlockMeasure B).real {S | ∀ k : Fin s, u k ∈ S} =
      (uniformSubsetMeasure U n).real {S | ∀ k : Fin s, u k ∈ S} :=
  (tdesign_tuple_inclusionProb_eq hB htN hs1 hst u).2.2

/-- **Strength-`t` block-design joint inclusion theorem (`Finset` form)**: for any
`t`-`(N, n, lam)`-design `B` on `U` (`t ≤ N`), any `1 ≤ s ≤ t`, and any `s`-element subset
`C : Finset U` (`#C = s`), `jointInclusionProb (uniformBlockMeasure B) id C` equals
`n^{(s)} / N^{(s)}`, `n.choose s / N.choose s`, and
`jointInclusionProb (uniformSubsetMeasure U n) id C`. -/
theorem tdesign_inclusionProb_eq_srswor {U : Type*} [Fintype U]
    {t N n lam s : ℕ} {B : Finset (Finset U)} (hB : B.IsTDesign t N n lam)
    (htN : t ≤ N) (hs1 : 1 ≤ s) (hst : s ≤ t) {C : Finset U} (hC : #C = s) :
    jointInclusionProb (uniformBlockMeasure B) id C =
        (Nat.descFactorial n s : ℝ) / (Nat.descFactorial N s : ℝ) ∧
      jointInclusionProb (uniformBlockMeasure B) id C =
        (n.choose s : ℝ) / (N.choose s : ℝ) ∧
      jointInclusionProb (uniformBlockMeasure B) id C =
        jointInclusionProb (uniformSubsetMeasure U n) id C := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hs1
  exact ⟨jointInclusionProb_uniformBlockMeasure_eq_descFactorial_of_isTDesign hB htN hst hC,
    jointInclusionProb_uniformBlockMeasure_of_isTDesign hB htN hst hC,
    jointInclusionProb_uniformBlockMeasure_eq_uniformSubsetMeasure_of_isTDesign hB htN hst hC⟩

end TDesignInclusionTheorem

section DifferenceSetShiftSampling

/-- For any `(v, k, l)`-difference set `D` (`2 ≤ k < v`) in a finite commutative additive group
`G`, selecting `j : G` uniformly from `Set.univ` and taking the translate `D.image (· + j)` pushes
forward to `uniformBlockMeasure D.differenceSetDevelopment`. -/
theorem map_uniformOn_univ_shift_eq_uniformBlockMeasure {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] [MeasurableSpace G] [MeasurableSingletonClass G] {v k l : ℕ} {D : Finset G}
    (hD : D.IsDifferenceSet v k l) (hk : 2 ≤ k) (hkv : k < v) :
    (uniformOn (Set.univ : Set G)).map (fun j : G ↦ D.image (· + j)) =
      uniformBlockMeasure D.differenceSetDevelopment := by
  have hbij : Set.BijOn (fun j : G ↦ D.image (· + j)) (Set.univ : Set G)
      (D.differenceSetDevelopment : Set (Finset G)) := by
    refine ⟨fun j _ ↦ Finset.mem_coe.mpr (Finset.mem_differenceSetDevelopment_iff.mpr ⟨j, rfl⟩),
      fun j₁ _ j₂ _ h ↦ hD.injective_image_add_right hk hkv h, fun β hβ ↦ ?_⟩
    rcases Finset.mem_differenceSetDevelopment_iff.mp (Finset.mem_coe.mp hβ) with ⟨j, rfl⟩
    exact ⟨j, Set.mem_univ j, rfl⟩
  rw [uniformBlockMeasure_def]
  exact hbij.map_uniformOn

/-- Transporting `uniformBlockMeasure B` along a bijection `e : V ≃ W` of countable types yields
`uniformBlockMeasure` on the mapped block family. -/
theorem map_mapEmbedding_uniformBlockMeasure {V W : Type*} [Countable V] [Countable W]
    (e : V ≃ W) (B : Finset (Finset V)) :
    (uniformBlockMeasure B).map (fun S : Finset V ↦ S.map e.toEmbedding) =
      uniformBlockMeasure (B.map (Finset.mapEmbedding e.toEmbedding).toEmbedding) := by
  rw [uniformBlockMeasure_def, uniformBlockMeasure_def]
  exact Function.Embedding.map_uniformOn_finset
    (Finset.mapEmbedding e.toEmbedding).toEmbedding B

end DifferenceSetShiftSampling

/-! ### 3. Projective-Plane BIBD Sampling and Cyclic Singer Shift Equivalence -/

section PG2SamplingPlan

/-- Uniform projective-plane BIBD sampling plan on `Projectivization F (Fin 3 → F)`, selecting one
of the `q ^ 2 + q + 1` projective line blocks in `pg2Blocks F` uniformly at random. -/
noncomputable def pg2SamplingMeasure (F : Type*) [Field F] [Fintype F] :
    Measure (Finset (Projectivization F (Fin 3 → F))) :=
  uniformBlockMeasure (pg2Blocks F)

/-- Definitional unfolding of `Projectivization.pg2SamplingMeasure`. -/
theorem pg2SamplingMeasure_def (F : Type*) [Field F] [Fintype F] :
    pg2SamplingMeasure F = uniformBlockMeasure (pg2Blocks F) := rfl

/-- Over any finite field `F`, `Projectivization.pg2SamplingMeasure F` is a probability measure. -/
instance isProbabilityMeasure_pg2SamplingMeasure (F : Type*) [Field F] [Fintype F] :
    IsProbabilityMeasure (pg2SamplingMeasure F) := by
  rw [pg2SamplingMeasure_def]
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  exact isProbabilityMeasure_uniformBlockMeasure
    ((Finset.isBIBD_def _ _ _ _).mp (isBIBD_pg2Blocks (F := F)) |>.nonempty (by nlinarith))

variable {F : Type*} [Field F] [Fintype F]

/-- `pg2SamplingMeasure F` is supported with probability `1` on fixed-size subsets of cardinality
`Fintype.card F + 1`. -/
theorem pg2SamplingMeasure_powersetCard_eq_one :
    pg2SamplingMeasure F
      (((Finset.univ : Finset (Projectivization F (Fin 3 → F))).powersetCard
          (Fintype.card F + 1) :
        Finset (Finset (Projectivization F (Fin 3 → F)))) :
        Set (Finset (Projectivization F (Fin 3 → F)))) = 1 := by
  rw [pg2SamplingMeasure_def]
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  exact uniformBlockMeasure_powersetCard_eq_one_of_isBIBD (isBIBD_pg2Blocks (F := F))
    (by nlinarith)

/-- First-order inclusion probability under projective-plane BIBD sampling: for every projective
point `P`, `π_P = (q + 1) / (q ^ 2 + q + 1)` where `q = Fintype.card F`. -/
theorem inclusionProb_pg2SamplingMeasure (P : Projectivization F (Fin 3 → F)) :
    inclusionProb (pg2SamplingMeasure F) id P =
      ((Fintype.card F : ℝ) + 1) / ((Fintype.card F : ℝ) ^ 2 + Fintype.card F + 1) := by
  rw [pg2SamplingMeasure_def]
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  rw [inclusionProb_uniformBlockMeasure_of_isBIBD (isBIBD_pg2Blocks (F := F)) (by nlinarith) P]
  push_cast; rfl

/-- Off-diagonal pairwise inclusion probability under projective-plane BIBD sampling (`P₁ ≠ P₂`):
`π_{P₁ P₂} = ((q + 1) * q) / ((q ^ 2 + q + 1) * (q ^ 2 + q))` where `q = Fintype.card F`. -/
theorem pairInclusionProb_pg2SamplingMeasure_of_ne
    {P₁ P₂ : Projectivization F (Fin 3 → F)} (h : P₁ ≠ P₂) :
    pairInclusionProb (pg2SamplingMeasure F) id P₁ P₂ =
      (((Fintype.card F : ℝ) + 1) * (Fintype.card F : ℝ)) /
        (((Fintype.card F : ℝ) ^ 2 + Fintype.card F + 1) *
          ((Fintype.card F : ℝ) ^ 2 + Fintype.card F)) := by
  rw [pg2SamplingMeasure_def,
    pairInclusionProb_uniformBlockMeasure_of_isBIBD_of_ne (isBIBD_pg2Blocks (F := F)) h]
  push_cast
  congr 1 <;> ring

/-- Simplified reciprocal form `π_{P₁ P₂} = (q ^ 2 + q + 1)⁻¹` for distinct points `P₁ ≠ P₂` under
`pg2SamplingMeasure F` (reflecting unique projective line incidence `λ = 1`). -/
theorem pairInclusionProb_pg2SamplingMeasure_of_ne_eq_inv
    {P₁ P₂ : Projectivization F (Fin 3 → F)} (h : P₁ ≠ P₂) :
    pairInclusionProb (pg2SamplingMeasure F) id P₁ P₂ =
      ((Fintype.card F : ℝ) ^ 2 + Fintype.card F + 1)⁻¹ := by
  rw [pg2SamplingMeasure_def,
    (pairInclusionProb_uniformBlockMeasure_of_isBIBD_eq_div_card_blocks
      (isBIBD_pg2Blocks (F := F)) h).1,
    card_pg2Blocks]
  push_cast; rw [one_div]

/-- Every projective point `P` has the same first-order inclusion probability under
`pg2SamplingMeasure F` as under SRSWOR of size `Fintype.card F + 1`. -/
theorem inclusionProb_pg2SamplingMeasure_eq_uniformSubsetMeasure
    (P : Projectivization F (Fin 3 → F)) :
    inclusionProb (pg2SamplingMeasure F) id P =
      inclusionProb
        (uniformSubsetMeasure (Projectivization F (Fin 3 → F)) (Fintype.card F + 1)) id P := by
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hle : Fintype.card F + 1 ≤ Fintype.card (Projectivization F (Fin 3 → F)) := by
    rw [card_pg2]; nlinarith
  rw [inclusionProb_pg2SamplingMeasure,
    inclusionProb_uniformSubsetMeasure (by omega) hle P, card_pg2]
  push_cast; rfl

/-- Every pair of projective points `P₁, P₂` (diagonal and off-diagonal) has the same second-order
inclusion probability under `pg2SamplingMeasure F` as under SRSWOR of size `Fintype.card F + 1`. -/
theorem pairInclusionProb_pg2SamplingMeasure_eq_uniformSubsetMeasure
    (P₁ P₂ : Projectivization F (Fin 3 → F)) :
    pairInclusionProb (pg2SamplingMeasure F) id P₁ P₂ =
      pairInclusionProb
        (uniformSubsetMeasure (Projectivization F (Fin 3 → F)) (Fintype.card F + 1)) id P₁ P₂ := by
  by_cases h : P₁ = P₂
  · subst h
    simp [inclusionProb_pg2SamplingMeasure_eq_uniformSubsetMeasure P₁]
  · have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
    have hle : Fintype.card F + 1 ≤ Fintype.card (Projectivization F (Fin 3 → F)) := by
      rw [card_pg2]; nlinarith
    rw [pairInclusionProb_pg2SamplingMeasure_of_ne h,
      pairInclusionProb_uniformSubsetMeasure_of_ne hle h, card_pg2]
    push_cast
    congr 1 <;> ring

/-- Exact equality of sample-total expectations between `pg2SamplingMeasure F` and SRSWOR of size
`Fintype.card F + 1` for every finite-population response `y`. -/
theorem integral_sampleTotal_pg2SamplingMeasure_eq_uniformSubsetMeasure
    (y : Projectivization F (Fin 3 → F) → ℝ) :
    ∫ S, sampleTotal id y S ∂(pg2SamplingMeasure F) =
      ∫ S, sampleTotal id y S
        ∂(uniformSubsetMeasure (Projectivization F (Fin 3 → F)) (Fintype.card F + 1)) := by
  rw [pg2SamplingMeasure_def]
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  exact integral_sampleTotal_uniformBlockMeasure_eq_uniformSubsetMeasure
    (isBIBD_pg2Blocks (F := F)) (by nlinarith) y

/-- Exact equality of sample-total variances between `pg2SamplingMeasure F` and SRSWOR of size
`Fintype.card F + 1` for every finite-population response `y`. -/
theorem variance_sampleTotal_pg2SamplingMeasure_eq_uniformSubsetMeasure
    (y : Projectivization F (Fin 3 → F) → ℝ) :
    Var[sampleTotal id y; pg2SamplingMeasure F] =
      Var[sampleTotal id y;
        uniformSubsetMeasure (Projectivization F (Fin 3 → F)) (Fintype.card F + 1)] := by
  rw [pg2SamplingMeasure_def]
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  exact variance_sampleTotal_uniformBlockMeasure_eq_uniformSubsetMeasure
    (isBIBD_pg2Blocks (F := F)) (by nlinarith) y

/-- Exact equality of Horvitz–Thompson expectations between `pg2SamplingMeasure F` and SRSWOR of
size `Fintype.card F + 1` for every finite-population response `y`. -/
theorem integral_horvitzThompsonEst_pg2SamplingMeasure_eq_uniformSubsetMeasure
    (y : Projectivization F (Fin 3 → F) → ℝ) :
    ∫ S, horvitzThompsonEst (pg2SamplingMeasure F) id y S ∂(pg2SamplingMeasure F) =
      ∫ S, horvitzThompsonEst
          (uniformSubsetMeasure (Projectivization F (Fin 3 → F)) (Fintype.card F + 1)) id y S
        ∂(uniformSubsetMeasure (Projectivization F (Fin 3 → F)) (Fintype.card F + 1)) := by
  rw [pg2SamplingMeasure_def]
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  exact integral_horvitzThompsonEst_uniformBlockMeasure_eq_uniformSubsetMeasure
    (isBIBD_pg2Blocks (F := F)) (by nlinarith) y

/-- Exact equality of Horvitz–Thompson variances between `pg2SamplingMeasure F` and SRSWOR of size
`Fintype.card F + 1` for every finite-population response `y`. -/
theorem variance_horvitzThompsonEst_pg2SamplingMeasure_eq_uniformSubsetMeasure
    (y : Projectivization F (Fin 3 → F) → ℝ) :
    Var[horvitzThompsonEst (pg2SamplingMeasure F) id y; pg2SamplingMeasure F] =
      Var[horvitzThompsonEst
          (uniformSubsetMeasure (Projectivization F (Fin 3 → F)) (Fintype.card F + 1)) id y;
        uniformSubsetMeasure (Projectivization F (Fin 3 → F)) (Fintype.card F + 1)] := by
  rw [pg2SamplingMeasure_def]
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  exact variance_horvitzThompsonEst_uniformBlockMeasure_eq_uniformSubsetMeasure
    (isBIBD_pg2Blocks (F := F)) (by nlinarith) y

variable (F) in
/-- Selecting a projective line ray `L : Projectivization F (Fin 3 → F)` uniformly at random and
forming `pg2LineBlock L` pushes forward to `pg2SamplingMeasure F`. -/
theorem pg2SamplingMeasure_eq_map_pg2LineBlock :
    (uniformOn (Set.univ : Set (Projectivization F (Fin 3 → F)))).map pg2LineBlock =
      pg2SamplingMeasure F := by
  rw [pg2SamplingMeasure_def, uniformBlockMeasure_def, pg2Blocks_def]
  simpa only [Finset.coe_univ, Function.Embedding.coeFn_mk] using
    Function.Embedding.map_uniformOn_finset
      (⟨pg2LineBlock, pg2LineBlock_injective⟩ :
        Projectivization F (Fin 3 → F) ↪ Finset (Projectivization F (Fin 3 → F)))
      (Finset.univ : Finset (Projectivization F (Fin 3 → F)))

/-- Under `pg2SamplingMeasure F`, the law of `sampleTotal id y` coincides with the empirical law of
the incidence-matrix block-total vector `pg2IncidenceMatrix F *ᵥ y` over uniform `L`. -/
theorem map_sampleTotal_pg2SamplingMeasure (y : Projectivization F (Fin 3 → F) → ℝ) :
    (pg2SamplingMeasure F).map (sampleTotal id y) =
      (uniformOn (Set.univ : Set (Projectivization F (Fin 3 → F)))).map
        (pg2IncidenceMatrix F *ᵥ y) := by
  rw [← pg2SamplingMeasure_eq_map_pg2LineBlock F,
    Measure.map_map (measurable_sampleTotal_id y) (measurable_of_finite pg2LineBlock)]
  congr 1; ext L
  simp [sampleTotal_apply, mulVec_pg2IncidenceMatrix_apply]

/-- For any centered vector `w : Projectivization F (Fin 3 → F) → ℝ` (`∑ L, w L = 0`), the law of
`sampleTotal id (pg2PrescribedPop w)` under `pg2SamplingMeasure F` equals the uniform empirical
distribution of `w`. -/
theorem map_sampleTotal_pg2PrescribedPop_pg2SamplingMeasure
    {w : Projectivization F (Fin 3 → F) → ℝ}
    (hw : ∑ L : Projectivization F (Fin 3 → F), w L = 0) :
    (pg2SamplingMeasure F).map (sampleTotal id (pg2PrescribedPop w)) =
      (uniformOn (Set.univ : Set (Projectivization F (Fin 3 → F)))).map w := by
  rw [map_sampleTotal_pg2SamplingMeasure, pg2IncidenceMatrix_mulVec_pg2PrescribedPop hw]

/-- **Cyclic shift sampling equivalence**: for any cyclic labeling
`e : ZMod (q ^ 2 + q + 1) ≃ Projectivization F (Fin 3 → F)` and Singer `(q ^ 2 + q + 1, q + 1, 1)`
difference set `D` whose development maps onto `pg2Blocks F`, selecting `j` uniformly from
`ZMod (q ^ 2 + q + 1)` and taking `(D.image (· + j)).map e.toEmbedding` yields
`pg2SamplingMeasure F`. -/
theorem map_uniformOn_zmod_cyclic_shift_eq_pg2SamplingMeasure
    (e : ZMod (Fintype.card F ^ 2 + Fintype.card F + 1) ≃ Projectivization F (Fin 3 → F))
    (D : Finset (ZMod (Fintype.card F ^ 2 + Fintype.card F + 1)))
    (hD : D.IsDifferenceSet (Fintype.card F ^ 2 + Fintype.card F + 1) (Fintype.card F + 1) 1)
    (hdev : D.differenceSetDevelopment.map (Finset.mapEmbedding e.toEmbedding).toEmbedding =
      pg2Blocks F) :
    (uniformOn (Set.univ : Set (ZMod (Fintype.card F ^ 2 + Fintype.card F + 1)))).map
        (fun j ↦ (D.image (· + j)).map e.toEmbedding) =
      pg2SamplingMeasure F := by
  let q := Fintype.card F
  let N := q ^ 2 + q + 1
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hcomp : (fun j : ZMod N ↦ (D.image (· + j)).map e.toEmbedding) =
      (fun S : Finset (ZMod N) ↦ S.map e.toEmbedding) ∘ (fun j : ZMod N ↦ D.image (· + j)) := rfl
  rw [hcomp, ← Measure.map_map (measurable_of_finite _) (measurable_of_finite _),
    map_uniformOn_univ_shift_eq_uniformBlockMeasure hD (by omega) (by nlinarith),
    map_mapEmbedding_uniformBlockMeasure e, hdev, pg2SamplingMeasure_def]

/-- Sample-total evaluation via cyclic shift sampling on `ZMod (q ^ 2 + q + 1)`: selecting `j`
uniformly and summing `∑ d ∈ D, y (e (d + j))` has exact distribution
`(pg2SamplingMeasure F).map (sampleTotal id y)`. -/
theorem map_sampleTotal_zmod_cyclic_shift_eq_pg2SamplingMeasure
    (e : ZMod (Fintype.card F ^ 2 + Fintype.card F + 1) ≃ Projectivization F (Fin 3 → F))
    (D : Finset (ZMod (Fintype.card F ^ 2 + Fintype.card F + 1)))
    (hD : D.IsDifferenceSet (Fintype.card F ^ 2 + Fintype.card F + 1) (Fintype.card F + 1) 1)
    (hdev : D.differenceSetDevelopment.map (Finset.mapEmbedding e.toEmbedding).toEmbedding =
      pg2Blocks F)
    (y : Projectivization F (Fin 3 → F) → ℝ) :
    (uniformOn (Set.univ : Set (ZMod (Fintype.card F ^ 2 + Fintype.card F + 1)))).map
        (fun j ↦ ∑ d ∈ D, y (e (d + j))) =
      (pg2SamplingMeasure F).map (sampleTotal id y) := by
  rw [← map_uniformOn_zmod_cyclic_shift_eq_pg2SamplingMeasure e D hD hdev,
    Measure.map_map (measurable_sampleTotal_id y) (measurable_of_finite _)]
  congr 1; ext j
  rw [Function.comp_apply, sampleTotal_apply, id_eq, Finset.sum_map,
    Finset.sum_image (fun _ _ _ _ h ↦ add_right_cancel h)]
  rfl

variable (F) in
/-- **Existence of explicit cyclic Singer shift sampling for $PG(2, F)$**: there exist a point
labeling `e : ZMod N ≃ Projectivization F (Fin 3 → F)` (`N = q ^ 2 + q + 1`) and a Singer
`(N, q + 1, 1)`-difference set `D` such that drawing `j` uniformly from `ZMod N` and taking the
translated block `(D + j)` transported by `e` has exact distribution `pg2SamplingMeasure F`. -/
theorem exists_cyclic_shift_pg2SamplingMeasure :
    let q := Fintype.card F
    let N := q ^ 2 + q + 1
    ∃ (e : ZMod N ≃ Projectivization F (Fin 3 → F)) (D : Finset (ZMod N)),
      D.IsDifferenceSet N (q + 1) 1 ∧
      (uniformOn (Set.univ : Set (ZMod N))).map
          (fun j ↦ (D.image (· + j)).map e.toEmbedding) =
        pg2SamplingMeasure F := by
  intro q N
  obtain ⟨e, D, hD, hdev⟩ := exists_cyclic_singer_pg2Blocks F
  exact ⟨e, D, hD, map_uniformOn_zmod_cyclic_shift_eq_pg2SamplingMeasure e D hD hdev⟩

/-- Prime-power sequence of projective-plane BIBD sampling plans on `GaloisField p m` for a fixed
prime `p`: both the sample size `n m = p ^ m + 1` and the population size
`N m = (p ^ m) ^ 2 + p ^ m + 1` tend to `∞` as `m → ∞`, and at every `m ≥ 1` the sampling plan
`pg2SamplingMeasure (GaloisField p m)` is supported on `(p ^ m + 1)`-subsets with exact first- and
second-order inclusion agreement with SRSWOR. -/
theorem tendsto_pg2_galoisField_params_and_inclusion_eq (p : ℕ) [Fact p.Prime] :
    Tendsto (fun m : ℕ ↦ p ^ m + 1) atTop atTop ∧
      Tendsto (fun m : ℕ ↦ (p ^ m) ^ 2 + p ^ m + 1) atTop atTop ∧
      ∀ m : ℕ, 1 ≤ m →
        let _ : Fintype (GaloisField p m) := Fintype.ofFinite (GaloisField p m)
        pg2SamplingMeasure (GaloisField p m)
            (((Finset.univ :
                Finset (Projectivization (GaloisField p m)
                  (Fin 3 → GaloisField p m))).powersetCard (p ^ m + 1) :
              Finset (Finset (Projectivization (GaloisField p m)
                (Fin 3 → GaloisField p m)))) :
              Set (Finset (Projectivization (GaloisField p m)
                (Fin 3 → GaloisField p m)))) = 1 ∧
          (∀ P, inclusionProb (pg2SamplingMeasure (GaloisField p m)) id P =
            inclusionProb
              (uniformSubsetMeasure
                (Projectivization (GaloisField p m) (Fin 3 → GaloisField p m)) (p ^ m + 1))
              id P) ∧
          (∀ P₁ P₂, pairInclusionProb (pg2SamplingMeasure (GaloisField p m)) id P₁ P₂ =
            pairInclusionProb
              (uniformSubsetMeasure
                (Projectivization (GaloisField p m) (Fin 3 → GaloisField p m)) (p ^ m + 1))
              id P₁ P₂) := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have hpow : Tendsto (fun m : ℕ ↦ p ^ m) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt hp
  have hn : Tendsto (fun m : ℕ ↦ p ^ m + 1) atTop atTop :=
    tendsto_atTop_mono (fun m ↦ Nat.le_add_right (p ^ m) 1) hpow
  have hN : Tendsto (fun m : ℕ ↦ (p ^ m) ^ 2 + p ^ m + 1) atTop atTop :=
    tendsto_atTop_mono (fun m ↦ by nlinarith) hn
  refine ⟨hn, hN, fun m hm ↦ ?_⟩
  let _ : Fintype (GaloisField p m) := Fintype.ofFinite (GaloisField p m)
  have hcard : Fintype.card (GaloisField p m) = p ^ m := by
    rw [Fintype.card_eq_nat_card, GaloisField.card p m (by omega)]
  refine ⟨by simpa only [hcard] using pg2SamplingMeasure_powersetCard_eq_one (F := GaloisField p m),
    fun P ↦ by simpa only [hcard] using
      inclusionProb_pg2SamplingMeasure_eq_uniformSubsetMeasure (F := GaloisField p m) P,
    fun P₁ P₂ ↦ by simpa only [hcard] using
      pairInclusionProb_pg2SamplingMeasure_eq_uniformSubsetMeasure (F := GaloisField p m) P₁ P₂⟩

end PG2SamplingPlan

/-! ### 4. Strength-`t` Design Sequences and the Higher-Order Inclusion Conjecture -/

section HigherOrderDiscussion

/-- Any sequence of `t`-`(N k, n k, lam k)`-designs `B k` on finite populations `U k` with
`t ≤ N k` induces probability sampling plans `uniformBlockMeasure (B k)` supported on fixed-size
`(n k)`-subsets that satisfy `n k ≤ Fintype.card (U k)` and match all SRSWOR joint inclusion
probabilities of orders `1 ≤ s ≤ t`. -/
theorem tdesign_seq_inclusion_matching {U : ℕ → Type*} [∀ k, Fintype (U k)]
    {t : ℕ} {N n lam : ℕ → ℕ} {B : ∀ k, Finset (Finset (U k))}
    (hB : ∀ k, (B k).IsTDesign t (N k) (n k) (lam k)) (htN : ∀ k, t ≤ N k) :
    (∀ k, IsProbabilityMeasure (uniformBlockMeasure (B k))) ∧
      (∀ k, n k ≤ Fintype.card (U k)) ∧
      (∀ k, uniformBlockMeasure (B k)
        (((Finset.univ : Finset (U k)).powersetCard (n k) :
          Finset (Finset (U k))) : Set (Finset (U k))) = 1) ∧
      (∀ k s, 1 ≤ s → s ≤ t → ∀ C : Finset (U k), #C = s →
        jointInclusionProb (uniformBlockMeasure (B k)) id C =
          jointInclusionProb (uniformSubsetMeasure (U k) (n k)) id C) :=
  ⟨fun k ↦ isProbabilityMeasure_uniformBlockMeasure ((hB k).nonempty (htN k)),
    fun k ↦ (hB k).card_ground ▸ ((hB k).le_of_isTDesign (htN k)).2,
    fun k ↦ uniformBlockMeasure_powersetCard_eq_one_of_isTDesign (hB k) (htN k),
    fun k _ hs1 hst _ hC ↦ (tdesign_inclusionProb_eq_srswor (hB k) (htN k) hs1 hst hC).2.2⟩

/-- **Strength-`t` block-design reduction for `HigherOrderInclusionInsufficiencyAt t`**: if `B k`
is a sequence of `t`-`(N k, n k, lam k)`-designs on `U k : Type` (`t ≤ N k`, `n k → ∞`) and
`f k : U k → ℝ` is a sequence of populations whose sample totals converge weakly to `N(0, 1)` under
SRSWOR and to a non-Gaussian limit `ν` under `uniformBlockMeasure (B k)`, then
`HigherOrderInclusionInsufficiencyAt t` holds. -/
theorem higherOrderInclusionInsufficiencyAt_of_isTDesign_seq
    {U : ℕ → Type} [hFin : ∀ k, Fintype (U k)]
    {t : ℕ} {N n lam : ℕ → ℕ} {B : ∀ k, Finset (Finset (U k))}
    (hB : ∀ k, (B k).IsTDesign t (N k) (n k) (lam k)) (htN : ∀ k, t ≤ N k)
    (hn : Tendsto n atTop atTop) {f : ∀ k, U k → ℝ} {ν : ProbabilityMeasure ℝ}
    (hSRS : Tendsto
      (fun k ↦ ProbabilityMeasure.map
        ⟨uniformSubsetMeasure (U k) (n k),
          isProbabilityMeasure_uniformSubsetMeasure
            ((hB k).card_ground ▸ ((hB k).le_of_isTDesign (htN k)).2)⟩
        (sampleTotal id (f k)))
      atTop (𝓝 (⟨gaussianReal 0 1, inferInstance⟩ : ProbabilityMeasure ℝ)))
    (hBlk : Tendsto
      (fun k ↦ ProbabilityMeasure.map
        ⟨uniformBlockMeasure (B k),
          isProbabilityMeasure_uniformBlockMeasure ((hB k).nonempty (htN k))⟩
        (sampleTotal id (f k)))
      atTop (𝓝 ν))
    (hν : (ν : Measure ℝ) ≠ gaussianReal 0 1) :
    HigherOrderInclusionInsufficiencyAt t := by
  obtain ⟨hProb, h_le, hsupp, hinc⟩ := tdesign_seq_inclusion_matching hB htN
  rw [higherOrderInclusionInsufficiencyAt_iff]
  exact ⟨U, hFin, n, fun k ↦ uniformBlockMeasure (B k), hProb, f, ν, h_le, hn, hsupp, hinc,
    hSRS, hBlk, hν⟩

/-- Under `ProbabilityTheory.HigherOrderInclusionInsufficiencyConjecture`, agreement of all joint
inclusion probabilities with SRSWOR through any fixed order `t ≥ 1` fails to determine asymptotic
normality (`HigherOrderInclusionInsufficiencyAt t`). -/
theorem HigherOrderInclusionInsufficiencyConjecture.insufficiencyAt
    (h : HigherOrderInclusionInsufficiencyConjecture) :
    ∀ t : ℕ, 1 ≤ t → HigherOrderInclusionInsufficiencyAt t :=
  higherOrderInclusionInsufficiencyConjecture_iff.mp h

/-- For any order `t ≥ 2`, `HigherOrderInclusionInsufficiencyAt t` yields fixed-size sampling plans
and finite populations agreeing with SRSWOR in all inclusion probabilities through order `t` whose
sample totals have identical expectations and variances at every stage `k` while converging to
`N(0, 1)` under SRSWOR and to a distinct limit law `ν ≠ gaussianReal 0 1` under the alternative
plans. -/
theorem exists_moment_eq_and_limit_ne_of_higherOrderInclusionInsufficiencyAt {t : ℕ}
    (ht : 2 ≤ t) (h : HigherOrderInclusionInsufficiencyAt t) :
    ∃ (U : ℕ → Type) (_ : ∀ k, Fintype (U k)) (n : ℕ → ℕ)
      (μ : ∀ k, Measure (Finset (U k))) (_ : ∀ k, IsProbabilityMeasure (μ k))
      (f : ∀ k, U k → ℝ) (ν : ProbabilityMeasure ℝ)
      (h_le : ∀ k, n k ≤ Fintype.card (U k)),
      Tendsto n atTop atTop ∧
      (∀ k, μ k (((Finset.univ : Finset (U k)).powersetCard (n k) :
          Finset (Finset (U k))) : Set (Finset (U k))) = 1) ∧
      (∀ k s, 1 ≤ s → s ≤ t → ∀ C : Finset (U k), #C = s →
        jointInclusionProb (μ k) id C =
          jointInclusionProb (uniformSubsetMeasure (U k) (n k)) id C) ∧
      (∀ k, ∫ S, sampleTotal id (f k) S ∂(μ k) =
        ∫ S, sampleTotal id (f k) S ∂(uniformSubsetMeasure (U k) (n k))) ∧
      (∀ k, Var[sampleTotal id (f k); μ k] =
        Var[sampleTotal id (f k); uniformSubsetMeasure (U k) (n k)]) ∧
      Tendsto
        (fun k ↦ ProbabilityMeasure.map
          ⟨uniformSubsetMeasure (U k) (n k), isProbabilityMeasure_uniformSubsetMeasure (h_le k)⟩
          (sampleTotal id (f k)))
        atTop (𝓝 (⟨gaussianReal 0 1, inferInstance⟩ : ProbabilityMeasure ℝ)) ∧
      Tendsto
        (fun k ↦ ProbabilityMeasure.map ⟨μ k, inferInstance⟩ (sampleTotal id (f k)))
        atTop (𝓝 ν) ∧
      (ν : Measure ℝ) ≠ gaussianReal 0 1 := by
  rcases higherOrderInclusionInsufficiencyAt_iff.mp h with
    ⟨U, hFin, n, μ, hProb, f, ν, h_le, hn, hsupp, hinc, hSRS, hμ, hν⟩
  have hπ₁ : ∀ k (i : U k),
      inclusionProb (μ k) id i = inclusionProb (uniformSubsetMeasure (U k) (n k)) id i :=
    fun k i ↦ by
      rw [← jointInclusionProb_singleton, ← jointInclusionProb_singleton]
      exact hinc k 1 le_rfl (by omega) {i} (Finset.card_singleton i)
  have hπ₂ : ∀ k (i j : U k), i ≠ j →
      pairInclusionProb (μ k) id i j =
        pairInclusionProb (uniformSubsetMeasure (U k) (n k)) id i j :=
    fun k i j hij ↦ by
      classical
      rw [pairInclusionProb_eq_jointInclusionProb_pair,
        pairInclusionProb_eq_jointInclusionProb_pair]
      exact hinc k 2 (by omega) ht {i, j} (Finset.card_pair hij)
  have hmean : ∀ k, ∫ S, sampleTotal id (f k) S ∂(μ k) =
      ∫ S, sampleTotal id (f k) S ∂(uniformSubsetMeasure (U k) (n k)) := fun k ↦ by
    have _ := isProbabilityMeasure_uniformSubsetMeasure (h_le k)
    exact integral_sampleTotal_eq_of_inclusionProb_eq
      (fun ℓ ↦ measurableSet_mem_finset ℓ) (fun ℓ ↦ measurableSet_mem_finset ℓ) (hπ₁ k) (f k)
  have hvar : ∀ k, Var[sampleTotal id (f k); μ k] =
      Var[sampleTotal id (f k); uniformSubsetMeasure (U k) (n k)] := fun k ↦ by
    have _ := isProbabilityMeasure_uniformSubsetMeasure (h_le k)
    exact variance_sampleTotal_eq_of_pairInclusionProb_eq
      (fun ℓ ↦ measurableSet_mem_finset ℓ) (fun ℓ ↦ measurableSet_mem_finset ℓ)
      (hπ₁ k) (hπ₂ k) (f k)
  exact ⟨U, hFin, n, μ, hProb, f, ν, h_le, hn, hsupp, hinc, hmean, hvar, hSRS, hμ, hν⟩

end HigherOrderDiscussion

end Papers.arxiv_2610_09168
