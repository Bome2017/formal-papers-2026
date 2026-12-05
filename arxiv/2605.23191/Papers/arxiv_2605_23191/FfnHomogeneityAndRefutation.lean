module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guoming Li, Shangyu Zhang, Junwei Pan,
   Wentao Ning, Jin Chen, Gengsheng Xue, Chao Zhou, Shudong Huang, Haijie Gu, Menglin Yang,
   "Expand More, Shrink Less: Shaping Effective-Rank Dynamics for Dense Scaling in
   Recommendation", arXiv:2605.23191 (v1), https://arxiv.org/abs/2605.23191, DOI:
   https://doi.org/10.1145/3770855.3818049. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_23191.Defs

import PaperLib.Probability.Concentration.HansonWright.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Independence.Basic
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.Probability.Distributions.Rademacher.Basic

/-!
# Homogeneity Barrier and Probabilistic Refutation for Standard FFNs (`arXiv:2605.23191v1`)

This module formalizes both parts of the effective-rank failure theorem for standard feedforward
networks (`thm:ffn_failure`, `app:thm:ffn_failure`, and `thm:homogeneity_signed_app`) under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), all inside
`Papers.arxiv_2605_23191`.

## Main results

* **Part 1 — Deterministic homogeneity barrier (`thm:homogeneity_signed_app`)**:
  `standardFFN_vecMulVec_decomp`, `exists_vecMulVec_of_rank_le_one`, `standardFFN_rank_le_two`,
  `standardFFN_erank_le_two`, `standardFFN_rank_le_one_of_same_sign`,
  `standardFFN_rank_eq_one_of_same_sign_ne_zero`, and the zero-output counterexample
  `homogeneity_same_sign_zero_counterexample`.
* **Part 2 — Probabilistic contraction impossibility and joint refutation
  (`app:thm:ffn_failure`)**:
  `isPosHomog_sq_add_neg_sq`, `directionalResponseRatio_eq_const_of_symmetric`,
  `not_hasResponseGap_of_symmetric_isPosHomog`,
  `not_hasResponseGap_of_neg_identDistrib_isPosHomog`, the joint-hypothesis counterexamples
  `ffn_prob_contraction_counterexample_leakyRelu` and `ffn_prob_contraction_counterexample_relu`,
  and the rank-`2` standing-hypothesis witness `ffn_standing_hypotheses_nonvacuity_witness`.
-/

public section

namespace Papers.arxiv_2605_23191

open scoped Matrix Matrix.Norms.Frobenius NNReal ENNReal

/-! ### 1. Deterministic Homogeneity Barrier -/

section HomogeneityBarrier

private theorem rank_vecMulVec_le_one {T D : ℕ} (c : Fin T → ℝ) (v : Fin D → ℝ) :
    (Matrix.vecMulVec c v).rank ≤ 1 := by
  rw [Matrix.rank_le_iff_exists_eq_mul]
  refine ⟨Matrix.of (fun i _ ↦ c i), Matrix.of (fun _ j ↦ v j), ?_⟩
  ext i j
  simp [Matrix.mul_apply, Matrix.vecMulVec_apply]

private theorem one_le_rank_of_ne_zero {T D : ℕ} {M : Matrix (Fin T) (Fin D) ℝ} (hM : M ≠ 0) :
    1 ≤ M.rank := by
  by_contra hlt
  have h0 : M.rank ≤ 0 := (Nat.lt_one_iff.mp (lt_of_not_ge hlt)).le
  obtain ⟨L, R, hLR⟩ := Matrix.exists_eq_mul_of_rank_le M h0
  apply hM
  rw [hLR]
  ext i j
  simp [Matrix.mul_apply]

/-- For a rank-one outer product `X = vecMulVec c v` and positively homogeneous `φ`,
`standardFFN φ X A B` decomposes as a sum of two outer products corresponding to positive and
negative row signs. -/
theorem standardFFN_vecMulVec_decomp {T D m : ℕ} {φ : ℝ → ℝ} (hφ : IsPosHomog φ)
    (c : Fin T → ℝ) (v : Fin D → ℝ) (A : Matrix (Fin D) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin D) ℝ) :
    standardFFN φ (Matrix.vecMulVec c v) A B =
      Matrix.vecMulVec (fun t ↦ max (c t) 0)
        (fun d ↦ ∑ j : Fin m, φ (∑ r : Fin D, v r * A r j) * B j d) +
      Matrix.vecMulVec (fun t ↦ max (-c t) 0)
        (fun d ↦ ∑ j : Fin m, φ (-∑ r : Fin D, v r * A r j) * B j d) := by
  rw [isPosHomog_def] at hφ
  ext t d
  simp only [standardFFN_apply, Matrix.add_apply, Matrix.vecMulVec_apply]
  have hrow : ∀ j : Fin m, ∑ r : Fin D, (c t * v r) * A r j =
      c t * ∑ r : Fin D, v r * A r j := fun j ↦ by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ by ring
  simp_rw [hrow]
  rcases le_or_gt 0 (c t) with hc | hc
  · rw [max_eq_left hc, max_eq_right (neg_nonpos.mpr hc), zero_mul, add_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hφ (c t) hc]
    ring
  · have hnc : 0 ≤ -c t := neg_nonneg.mpr hc.le
    rw [max_eq_right hc.le, max_eq_left hnc, zero_mul, zero_add, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hmul : c t * ∑ r : Fin D, v r * A r j =
        (-c t) * (-∑ r : Fin D, v r * A r j) := by ring
    rw [hmul, hφ (-c t) hnc]
    ring

/-- Every matrix of algebraic rank at most `1` is an outer product `Matrix.vecMulVec c v`. -/
theorem exists_vecMulVec_of_rank_le_one {T D : ℕ} {X : Matrix (Fin T) (Fin D) ℝ}
    (hX : X.rank ≤ 1) :
    ∃ (c : Fin T → ℝ) (v : Fin D → ℝ), X = Matrix.vecMulVec c v := by
  obtain ⟨L, R, hLR⟩ := Matrix.exists_eq_mul_of_rank_le X hX
  refine ⟨fun i ↦ L i 0, fun j ↦ R 0 j, ?_⟩
  rw [hLR]
  ext i j
  simp [Matrix.mul_apply, Matrix.vecMulVec_apply]

/-- Deterministic homogeneity barrier on algebraic rank (`thm:ffn_failure` item 1):
if `X.rank ≤ 1` and `φ` is positively homogeneous, then `(standardFFN φ X A B).rank ≤ 2`. -/
theorem standardFFN_rank_le_two {T D m : ℕ} {φ : ℝ → ℝ} (hφ : IsPosHomog φ)
    {X : Matrix (Fin T) (Fin D) ℝ} (hX : X.rank ≤ 1)
    (A : Matrix (Fin D) (Fin m) ℝ) (B : Matrix (Fin m) (Fin D) ℝ) :
    (standardFFN φ X A B).rank ≤ 2 := by
  obtain ⟨c, v, rfl⟩ := exists_vecMulVec_of_rank_le_one hX
  rw [standardFFN_vecMulVec_decomp hφ c v A B]
  exact (Matrix.rank_add_le _ _).trans
    (Nat.add_le_add (rank_vecMulVec_le_one _ _) (rank_vecMulVec_le_one _ _))

/-- Deterministic homogeneity barrier on effective rank (`thm:ffn_failure` item 1):
if `X.rank ≤ 1` and `φ` is positively homogeneous, then `effectiveRank (standardFFN φ X A B) ≤ 2`.
-/
theorem standardFFN_erank_le_two {T D m : ℕ} {φ : ℝ → ℝ} (hφ : IsPosHomog φ)
    {X : Matrix (Fin T) (Fin D) ℝ} (hX : X.rank ≤ 1)
    (A : Matrix (Fin D) (Fin m) ℝ) (B : Matrix (Fin m) (Fin D) ℝ) :
    effectiveRank (standardFFN φ X A B) ≤ 2 := by
  rw [effectiveRank_eq_stableRank]
  exact (Matrix.stableRank_le_rank _).trans
    (by exact_mod_cast standardFFN_rank_le_two hφ hX A B)

/-- When `X = vecMulVec c v` has row scalars of uniform sign, `standardFFN φ X A B` has both
algebraic rank and effective rank at most `1`. -/
theorem standardFFN_rank_le_one_of_same_sign {T D m : ℕ} {φ : ℝ → ℝ} (hφ : IsPosHomog φ)
    {X : Matrix (Fin T) (Fin D) ℝ} {c : Fin T → ℝ} {v : Fin D → ℝ}
    (hX : X = Matrix.vecMulVec c v) (hsign : (∀ t, 0 ≤ c t) ∨ (∀ t, c t ≤ 0))
    (A : Matrix (Fin D) (Fin m) ℝ) (B : Matrix (Fin m) (Fin D) ℝ) :
    (standardFFN φ X A B).rank ≤ 1 ∧ effectiveRank (standardFFN φ X A B) ≤ 1 := by
  subst hX
  have hrank : (standardFFN φ (Matrix.vecMulVec c v) A B).rank ≤ 1 := by
    rw [standardFFN_vecMulVec_decomp hφ c v A B]
    rcases hsign with hc | hc
    · have hzero : (fun t ↦ max (-c t) 0) = 0 :=
        funext fun t ↦ max_eq_right (neg_nonpos.mpr (hc t))
      have hmat : Matrix.vecMulVec (fun t ↦ max (-c t) 0)
          (fun d ↦ ∑ j : Fin m, φ (-∑ r : Fin D, v r * A r j) * B j d) = 0 := by
        ext t d; simp [Matrix.vecMulVec_apply, hzero]
      rw [hmat, add_zero]
      exact rank_vecMulVec_le_one _ _
    · have hzero : (fun t ↦ max (c t) 0) = 0 := funext fun t ↦ max_eq_right (hc t)
      have hmat : Matrix.vecMulVec (fun t ↦ max (c t) 0)
          (fun d ↦ ∑ j : Fin m, φ (∑ r : Fin D, v r * A r j) * B j d) = 0 := by
        ext t d; simp [Matrix.vecMulVec_apply, hzero]
      rw [hmat, zero_add]
      exact rank_vecMulVec_le_one _ _
  refine ⟨hrank, ?_⟩
  rw [effectiveRank_eq_stableRank]
  exact (Matrix.stableRank_le_rank _).trans (by exact_mod_cast hrank)

/-- Sharp repair of the single-sign equality claim (`thm:homogeneity_signed_app`): when all row
scalars share a sign AND `standardFFN φ X A B ≠ 0`, both the algebraic rank and the effective
rank of `standardFFN φ X A B` equal `1`. -/
theorem standardFFN_rank_eq_one_of_same_sign_ne_zero {T D m : ℕ} {φ : ℝ → ℝ} (hφ : IsPosHomog φ)
    {X : Matrix (Fin T) (Fin D) ℝ} {c : Fin T → ℝ} {v : Fin D → ℝ}
    (hX : X = Matrix.vecMulVec c v) (hsign : (∀ t, 0 ≤ c t) ∨ (∀ t, c t ≤ 0))
    (A : Matrix (Fin D) (Fin m) ℝ) (B : Matrix (Fin m) (Fin D) ℝ)
    (hne : standardFFN φ X A B ≠ 0) :
    (standardFFN φ X A B).rank = 1 ∧ effectiveRank (standardFFN φ X A B) = 1 := by
  have hle := (standardFFN_rank_le_one_of_same_sign hφ hX hsign A B).1
  have hrank : (standardFFN φ X A B).rank = 1 := le_antisymm hle (one_le_rank_of_ne_zero hne)
  refine ⟨hrank, ?_⟩
  rw [effectiveRank_eq_stableRank]
  exact Matrix.stableRank_eq_one_of_rank_eq_one hrank

/-- Refutation of the unqualified single-sign equality claim in `thm:ffn_failure` item 1 and
`thm:homogeneity_signed_app`: for `X = ![![1, 0], ![1, 0]]`, `A = ![![-1, -1], ![0, 0]]`, `B = 1`,
and `φ = Real.relu`, `X` has algebraic rank `1` and strictly positive row scalars, yet
`standardFFN Real.relu X A B = 0`, so its rank and effective rank are both `0 ≠ 1`. -/
theorem homogeneity_same_sign_zero_counterexample :
    let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![1, 0]]
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![-1, -1], ![0, 0]]
    let B : Matrix (Fin 2) (Fin 2) ℝ := 1
    let c : Fin 2 → ℝ := ![1, 1]
    let v : Fin 2 → ℝ := ![1, 0]
    X = Matrix.vecMulVec c v ∧
    (∀ t, 0 < c t) ∧
    X.rank = 1 ∧
    IsPosHomog Real.relu ∧
    A ≠ 0 ∧ B ≠ 0 ∧
    standardFFN Real.relu X A B = 0 ∧
    (standardFFN Real.relu X A B).rank = 0 ∧
    effectiveRank (standardFFN Real.relu X A B) = 0 := by
  intro X A B c v
  have hXc : X = Matrix.vecMulVec c v := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [X, c, v, Matrix.vecMulVec_apply]
  have hcpos : ∀ t, 0 < c t := fun t ↦ by fin_cases t <;> norm_num [c]
  have hXne : X ≠ 0 := fun h0 ↦ by
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h0
    norm_num [X] at h00
  have hXrank : X.rank = 1 :=
    le_antisymm (hXc ▸ rank_vecMulVec_le_one c v) (one_le_rank_of_ne_zero hXne)
  have hAne : A ≠ 0 := fun h0 ↦ by
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h0
    norm_num [A] at h00
  have hFFN : standardFFN Real.relu X A B = 0 := by
    ext t d
    have hpre : ∀ j : Fin 2, ∑ r : Fin 2, X t r * A r j = -1 := fun j ↦ by
      fin_cases t <;> fin_cases j <;> norm_num [X, A, Fin.sum_univ_two]
    simp [standardFFN_apply, hpre, Real.relu_of_nonpos]
  refine ⟨hXc, hcpos, hXrank, isPosHomog_relu, hAne, one_ne_zero, hFFN, ?_, ?_⟩
  · rw [hFFN]; exact Matrix.rank_zero
  · rw [hFFN, effectiveRank_eq_stableRank]; exact Matrix.stableRank_zero

end HomogeneityBarrier

/-! ### 2. Impossibility of Response-Gap under Symmetric Pre-Activations -/

section SymmetricImpossibility

/-- Pointwise quadratic identity for positively homogeneous functions:
`φ z ^ 2 + φ (-z) ^ 2 = (φ 1 ^ 2 + φ (-1) ^ 2) * z ^ 2` for every `z : ℝ`. -/
theorem isPosHomog_sq_add_neg_sq {φ : ℝ → ℝ} (hφ : IsPosHomog φ) (z : ℝ) :
    φ z ^ 2 + φ (-z) ^ 2 = (φ 1 ^ 2 + φ (-1) ^ 2) * z ^ 2 := by
  rw [isPosHomog_def] at hφ
  rcases le_or_gt 0 z with hz | hz
  · have h1 : φ z = z * φ 1 := by simpa using hφ z hz 1
    have h2 : φ (-z) = z * φ (-1) := by simpa using hφ z hz (-1)
    rw [h1, h2]; ring
  · have hnz : 0 ≤ -z := neg_nonneg.mpr hz.le
    have h1 : φ z = (-z) * φ (-1) := by simpa [mul_neg, mul_one] using hφ (-z) hnz (-1)
    have h2 : φ (-z) = (-z) * φ 1 := by simpa using hφ (-z) hnz 1
    rw [h1, h2]; ring

private theorem isPosHomog_eq_ite {φ : ℝ → ℝ} (hφ : IsPosHomog φ) (z : ℝ) :
    φ z = if 0 ≤ z then z * φ 1 else (-z) * φ (-1) := by
  rw [isPosHomog_def] at hφ
  split_ifs with hz
  · simpa using hφ z hz 1
  · have hnz : 0 ≤ -z := by linarith
    simpa [mul_neg, mul_one] using hφ (-z) hnz (-1)

private theorem isPosHomog_measurable {φ : ℝ → ℝ} (hφ : IsPosHomog φ) : Measurable φ := by
  have heq : φ = fun z ↦ if 0 ≤ z then z * φ 1 else (-z) * φ (-1) :=
    funext (isPosHomog_eq_ite hφ)
  rw [heq]
  exact Measurable.ite measurableSet_Ici (measurable_id.mul_const _) (measurable_neg.mul_const _)

/-- Whenever `φ` is positively homogeneous and the linear projection `Z_u = ⟨u, h⟩` has a
symmetric distribution with positive second moment, the directional response ratio `ρ(u)` equals
the direction-independent constant `(φ 1 ^ 2 + φ (-1) ^ 2) / 2`. -/
theorem directionalResponseRatio_eq_const_of_symmetric {Ω : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} {m : ℕ} {φ : ℝ → ℝ} (hφ : IsPosHomog φ)
    (h : Ω → (Fin m → ℝ)) (u : EuclideanSpace ℝ (Fin m))
    (hsymm : ProbabilityTheory.IdentDistrib
      (fun ω ↦ -∑ i : Fin m, u i * h ω i) (fun ω ↦ ∑ i : Fin m, u i * h ω i) μ μ)
    (hpos : 0 < ∫ ω, (∑ i : Fin m, u i * h ω i) ^ 2 ∂μ) :
    directionalResponseRatio μ φ h u = (φ 1 ^ 2 + φ (-1) ^ 2) / 2 := by
  let Z : Ω → ℝ := fun ω ↦ ∑ i : Fin m, u i * h ω i
  have hZ_int : MeasureTheory.Integrable (fun ω ↦ Z ω ^ 2) μ := by
    by_contra hnot
    exact lt_irrefl 0 (MeasureTheory.integral_undef hnot ▸ hpos)
  have hm_sq : Measurable (fun x : ℝ ↦ φ x ^ 2) :=
    (measurable_id.pow_const 2).comp (isPosHomog_measurable hφ)
  have hφ_int : MeasureTheory.Integrable (fun ω ↦ φ (Z ω) ^ 2) μ := by
    refine (hZ_int.const_mul (φ 1 ^ 2 + φ (-1) ^ 2)).mono'
      (hm_sq.comp_aemeasurable hsymm.aemeasurable_snd).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), ← isPosHomog_sq_add_neg_sq hφ (Z ω)]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hident_sq : ProbabilityTheory.IdentDistrib
      (fun ω ↦ φ (-Z ω) ^ 2) (fun ω ↦ φ (Z ω) ^ 2) μ μ := hsymm.comp hm_sq
  have hcongr : ∫ ω, (φ (Z ω) ^ 2 + φ (-Z ω) ^ 2) ∂μ =
      ∫ ω, (φ 1 ^ 2 + φ (-1) ^ 2) * Z ω ^ 2 ∂μ :=
    MeasureTheory.integral_congr_ae
      (Filter.Eventually.of_forall fun ω ↦ isPosHomog_sq_add_neg_sq hφ (Z ω))
  have htwice : 2 * ∫ ω, φ (Z ω) ^ 2 ∂μ = (φ 1 ^ 2 + φ (-1) ^ 2) * ∫ ω, Z ω ^ 2 ∂μ := by
    calc
      2 * ∫ ω, φ (Z ω) ^ 2 ∂μ
          = (∫ ω, φ (Z ω) ^ 2 ∂μ) + (∫ ω, φ (-Z ω) ^ 2 ∂μ) := by
              rw [hident_sq.integral_eq, two_mul]
      _ = ∫ ω, (φ (Z ω) ^ 2 + φ (-Z ω) ^ 2) ∂μ :=
            (MeasureTheory.integral_add hφ_int (hident_sq.symm.integrable_snd hφ_int)).symm
      _ = ∫ ω, (φ 1 ^ 2 + φ (-1) ^ 2) * Z ω ^ 2 ∂μ := hcongr
      _ = (φ 1 ^ 2 + φ (-1) ^ 2) * ∫ ω, Z ω ^ 2 ∂μ :=
            MeasureTheory.integral_const_mul _ _
  rw [directionalResponseRatio_def]
  change (∫ ω, φ (Z ω) ^ 2 ∂μ) / (∫ ω, Z ω ^ 2 ∂μ) = (φ 1 ^ 2 + φ (-1) ^ 2) / 2
  rw [div_eq_div_iff (ne_of_gt hpos) (by norm_num)]
  linarith

/-- Response-Gap impossibility theorem: whenever `φ` is positively homogeneous and every unit
direction with positive second moment yields a symmetric projection `⟨u, h⟩`, `HasResponseGap`
cannot hold. -/
theorem not_hasResponseGap_of_symmetric_isPosHomog {Ω : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} {m : ℕ} {φ : ℝ → ℝ} (hφ : IsPosHomog φ)
    (h : Ω → (Fin m → ℝ))
    (hsymm : ∀ u : EuclideanSpace ℝ (Fin m), ‖u‖ = 1 →
      (0 < ∫ ω, (∑ i : Fin m, u i * h ω i) ^ 2 ∂μ) →
      ProbabilityTheory.IdentDistrib
        (fun ω ↦ -∑ i : Fin m, u i * h ω i) (fun ω ↦ ∑ i : Fin m, u i * h ω i) μ μ) :
    ¬ HasResponseGap μ φ h := by
  rw [hasResponseGap_iff]
  rintro ⟨Utop, Ulow, ⟨uTop, huTop⟩, ⟨uLow, huLow⟩, _, huTopNorm, huLowNorm, hpos,
    cLow, cTop, _, hlt, htop, hlow⟩
  have h1 := directionalResponseRatio_eq_const_of_symmetric hφ h uTop
    (hsymm uTop (huTopNorm uTop huTop) (hpos uTop (Or.inl huTop)))
    (hpos uTop (Or.inl huTop))
  have h2 := directionalResponseRatio_eq_const_of_symmetric hφ h uLow
    (hsymm uLow (huLowNorm uLow huLow) (hpos uLow (Or.inr huLow)))
    (hpos uLow (Or.inr huLow))
  have htop' := htop uTop huTop
  have hlow' := hlow uLow huLow
  rw [h1] at htop'; rw [h2] at hlow'; linarith

/-- Corollary for any symmetric pre-activation random vector `h` (`IdentDistrib (-h) h`):
`HasResponseGap` is impossible for every positively homogeneous activation `φ`. -/
theorem not_hasResponseGap_of_neg_identDistrib_isPosHomog {Ω : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} {m : ℕ} {φ : ℝ → ℝ} (hφ : IsPosHomog φ)
    (h : Ω → (Fin m → ℝ))
    (hsymm : ProbabilityTheory.IdentDistrib (fun ω ↦ -h ω) h μ μ) :
    ¬ HasResponseGap μ φ h := by
  refine not_hasResponseGap_of_symmetric_isPosHomog hφ h fun u _ _ ↦ ?_
  let L : (Fin m → ℝ) → ℝ := fun v ↦ ∑ i : Fin m, u i * v i
  have hmL : Measurable L :=
    Finset.measurable_sum Finset.univ fun i _ ↦ (measurable_pi_apply i).const_mul _
  have hcomp := hsymm.comp hmL
  have heq1 : L ∘ (fun ω ↦ -h ω) = fun ω ↦ -∑ i : Fin m, u i * h ω i := by
    ext ω; simp [L, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
  have heq2 : L ∘ h = fun ω ↦ ∑ i : Fin m, u i * h ω i := rfl
  rwa [heq1, heq2] at hcomp

end SymmetricImpossibility

/-! ### 3. Joint-Hypothesis Probabilistic Refutation and Non-Vacuity Witness -/

section ProbabilisticRefutation

private noncomputable def asymTwoPointProb : MeasureTheory.Measure Bool :=
  ((1 / 5 : ℝ≥0) : ℝ≥0∞) • MeasureTheory.Measure.dirac true +
    ((4 / 5 : ℝ≥0) : ℝ≥0∞) • MeasureTheory.Measure.dirac false

private noncomputable def radBoolProb : MeasureTheory.Measure Bool :=
  ((1 / 2 : ℝ≥0) : ℝ≥0∞) • MeasureTheory.Measure.dirac true +
    ((1 / 2 : ℝ≥0) : ℝ≥0∞) • MeasureTheory.Measure.dirac false

private instance instIsProbabilityMeasureAsymTwoPointProb :
    MeasureTheory.IsProbabilityMeasure asymTwoPointProb := by
  refine ⟨?_⟩
  simp only [asymTwoPointProb, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, MeasureTheory.measure_univ, mul_one]
  norm_cast; norm_num

private instance instIsProbabilityMeasureRadBoolProb :
    MeasureTheory.IsProbabilityMeasure radBoolProb := by
  refine ⟨?_⟩
  simp only [radBoolProb, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, MeasureTheory.measure_univ, mul_one]
  norm_cast; norm_num

private noncomputable def ffnCoordProb (D m : ℕ)
    (idx : (Fin D × Fin m) ⊕ (Fin m × Fin D)) : MeasureTheory.Measure Bool :=
  Sum.elim (fun _ ↦ asymTwoPointProb) (fun _ ↦ radBoolProb) idx

private instance instIsProbabilityMeasureFfnCoordProb (D m : ℕ)
    (idx : (Fin D × Fin m) ⊕ (Fin m × Fin D)) :
    MeasureTheory.IsProbabilityMeasure (ffnCoordProb D m idx) := by
  cases idx <;> simp only [ffnCoordProb, Sum.elim_inl, Sum.elim_inr] <;> infer_instance

private abbrev FfnSample (D m : ℕ) : Type := ((Fin D × Fin m) ⊕ (Fin m × Fin D)) → Bool

private noncomputable def ffnProductMeasure (D m : ℕ) : MeasureTheory.Measure (FfnSample D m) :=
  MeasureTheory.Measure.pi (ffnCoordProb D m)

private instance instIsProbabilityMeasureFfnProductMeasure (D m : ℕ) :
    MeasureTheory.IsProbabilityMeasure (ffnProductMeasure D m) := by
  dsimp [ffnProductMeasure]; infer_instance

private noncomputable def asymVal (D : ℕ) (b : Bool) : ℝ :=
  if b then 2 / Real.sqrt D else -1 / (2 * Real.sqrt D)

private noncomputable def radVal (D : ℕ) (b : Bool) : ℝ :=
  if b then 1 / Real.sqrt D else -(1 / Real.sqrt D)

private noncomputable def sampleA (D m : ℕ) (ω : FfnSample D m) : Matrix (Fin D) (Fin m) ℝ :=
  Matrix.of fun i j ↦ asymVal D (ω (Sum.inl (i, j)))

private noncomputable def sampleB (D m : ℕ) (ω : FfnSample D m) : Matrix (Fin m) (Fin D) ℝ :=
  Matrix.of fun i j ↦ radVal D (ω (Sum.inr (i, j)))

private theorem integral_twoPointBool (p q : ℝ≥0) (f : Bool → ℝ) :
    ∫ b, f b ∂((p : ℝ≥0∞) • MeasureTheory.Measure.dirac true +
      (q : ℝ≥0∞) • MeasureTheory.Measure.dirac false) = (p : ℝ) * f true + (q : ℝ) * f false := by
  have ht := (MeasureTheory.integrable_dirac (a := true) (f := f) (by simp)).smul_measure
    ENNReal.coe_ne_top (c := (p : ℝ≥0∞))
  have hf := (MeasureTheory.integrable_dirac (a := false) (f := f) (by simp)).smul_measure
    ENNReal.coe_ne_top (c := (q : ℝ≥0∞))
  rw [MeasureTheory.integral_add_measure ht hf, MeasureTheory.integral_smul_measure,
    MeasureTheory.integral_smul_measure, MeasureTheory.integral_dirac,
    MeasureTheory.integral_dirac]
  simp [smul_eq_mul]

private theorem integral_asymTwoPointProb (f : Bool → ℝ) :
    ∫ b, f b ∂asymTwoPointProb = (1 / 5 : ℝ) * f true + (4 / 5 : ℝ) * f false := by
  simpa [asymTwoPointProb] using integral_twoPointBool (1 / 5) (4 / 5) f

private theorem integral_radBoolProb (f : Bool → ℝ) :
    ∫ b, f b ∂radBoolProb = (1 / 2 : ℝ) * f true + (1 / 2 : ℝ) * f false := by
  simpa [radBoolProb] using integral_twoPointBool (1 / 2) (1 / 2) f

private theorem integral_asymVal_eq_zero {D : ℕ} (hD : 0 < D) :
    ∫ b, asymVal D b ∂asymTwoPointProb = 0 := by
  rw [integral_asymTwoPointProb]
  have hsq : Real.sqrt D ≠ 0 := Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr hD)
  simp only [asymVal, ite_true, ite_false, Bool.false_eq_true]; field_simp; ring

private theorem integral_asymVal_sq {D : ℕ} (hD : 0 < D) :
    ∫ b, asymVal D b ^ 2 ∂asymTwoPointProb = 1 / (D : ℝ) := by
  rw [integral_asymTwoPointProb]
  have hDpos : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have hsq2 : Real.sqrt D ^ 2 = D := Real.sq_sqrt hDpos.le
  simp only [asymVal, ite_true, ite_false, Bool.false_eq_true]; field_simp; rw [hsq2]; ring

private theorem integral_radVal_eq_zero {D : ℕ} :
    ∫ b, radVal D b ∂radBoolProb = 0 := by
  rw [integral_radBoolProb]
  simp only [radVal, ite_true, ite_false, Bool.false_eq_true]; ring

private theorem integral_radVal_sq {D : ℕ} (hD : 0 < D) :
    ∫ b, radVal D b ^ 2 ∂radBoolProb = 1 / (D : ℝ) := by
  rw [integral_radBoolProb]
  have hDpos : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have hsq2 : Real.sqrt D ^ 2 = D := Real.sq_sqrt hDpos.le
  simp only [radVal, ite_true, ite_false, Bool.false_eq_true]; field_simp; rw [hsq2]; ring

private theorem hasSubgaussianMGF_asymVal {D : ℕ} (hD : 2 ≤ D) :
    ProbabilityTheory.HasSubgaussianMGF (asymVal D) 1 asymTwoPointProb := by
  have hDpos : 0 < D := lt_of_lt_of_le (by norm_num) hD
  have hsq_ge : Real.sqrt 2 ≤ Real.sqrt D := Real.sqrt_le_sqrt (by exact_mod_cast hD)
  have hsq_gt1 : 1 < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsq_pos : 0 < Real.sqrt D := lt_of_lt_of_le (lt_trans zero_lt_one hsq_gt1) hsq_ge
  have hmem : ∀ b, asymVal D b ∈ Set.Icc (-1 / 2 : ℝ) (3 / 2) := by
    intro b
    cases b <;> simp only [asymVal, ite_true, ite_false, Bool.false_eq_true, Set.mem_Icc]
    · refine ⟨?_, by rw [neg_div]; exact (neg_nonpos.mpr (by positivity)).trans (by norm_num)⟩
      rw [neg_div, neg_div, neg_le_neg_iff]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    · refine ⟨(by norm_num : (-1 / 2 : ℝ) ≤ 0).trans (by positivity), ?_⟩
      have h2le : 2 / Real.sqrt D ≤ 2 / Real.sqrt 2 :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) hsq_ge
      refine h2le.trans ?_
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have hsg := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
    (measurable_of_countable (asymVal D)).aemeasurable
    (Filter.Eventually.of_forall hmem) (integral_asymVal_eq_zero hDpos)
  have hparam : (‖(3 / 2 : ℝ) - (-1 / 2 : ℝ)‖₊ / 2) ^ 2 = (1 : ℝ≥0) := by ext; norm_num
  simpa only [hparam] using hsg

private theorem hasSubgaussianMGF_radVal {D : ℕ} (hD : 2 ≤ D) :
    ProbabilityTheory.HasSubgaussianMGF (radVal D) 1 radBoolProb := by
  have hsq_ge : Real.sqrt 2 ≤ Real.sqrt D := Real.sqrt_le_sqrt (by exact_mod_cast hD)
  have hsq_gt1 : 1 < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsq_ge1 : 1 ≤ Real.sqrt D := (le_of_lt hsq_gt1).trans hsq_ge
  have hmem : ∀ b, radVal D b ∈ Set.Icc (-1 : ℝ) 1 := by
    intro b
    have hpos : 0 ≤ 1 / Real.sqrt D := by positivity
    have hle1 : 1 / Real.sqrt D ≤ 1 := div_le_one_of_le₀ hsq_ge1 (by positivity)
    cases b <;> simp only [radVal, ite_true, ite_false, Bool.false_eq_true, Set.mem_Icc] <;>
      constructor <;> linarith
  have hsg := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
    (measurable_of_countable (radVal D)).aemeasurable
    (Filter.Eventually.of_forall hmem) integral_radVal_eq_zero
  have hparam : (‖(1 : ℝ) - (-1 : ℝ)‖₊ / 2) ^ 2 = (1 : ℝ≥0) := by ext; norm_num
  simpa only [hparam] using hsg

private theorem identDistrib_sampleA {D m : ℕ} (i : Fin D) (j : Fin m) :
    ProbabilityTheory.IdentDistrib (fun ω ↦ sampleA D m ω i j) (asymVal D)
      (ffnProductMeasure D m) asymTwoPointProb := by
  have hmp := MeasureTheory.measurePreserving_eval (ffnCoordProb D m) (Sum.inl (i, j))
  have hid : ProbabilityTheory.IdentDistrib
      (Function.eval (Sum.inl (i, j))) id (ffnProductMeasure D m) asymTwoPointProb := by
    refine ⟨(measurable_pi_apply _).aemeasurable, measurable_id.aemeasurable, ?_⟩
    rw [ffnProductMeasure, hmp.map_eq, MeasureTheory.Measure.map_id]; rfl
  exact hid.comp (measurable_of_countable (asymVal D))

private theorem identDistrib_sampleB {D m : ℕ} (i : Fin m) (j : Fin D) :
    ProbabilityTheory.IdentDistrib (fun ω ↦ sampleB D m ω i j) (radVal D)
      (ffnProductMeasure D m) radBoolProb := by
  have hmp := MeasureTheory.measurePreserving_eval (ffnCoordProb D m) (Sum.inr (i, j))
  have hid : ProbabilityTheory.IdentDistrib
      (Function.eval (Sum.inr (i, j))) id (ffnProductMeasure D m) radBoolProb := by
    refine ⟨(measurable_pi_apply _).aemeasurable, measurable_id.aemeasurable, ?_⟩
    rw [ffnProductMeasure, hmp.map_eq, MeasureTheory.Measure.map_id]; rfl
  exact hid.comp (measurable_of_countable (radVal D))

private theorem sample_joint_iIndepFun (D m : ℕ) :
    ProbabilityTheory.iIndepFun
      (Sum.elim (fun (p : Fin D × Fin m) ω ↦ sampleA D m ω p.1 p.2)
        (fun (q : Fin m × Fin D) ω ↦ sampleB D m ω q.1 q.2))
      (ffnProductMeasure D m) := by
  have hpi := ProbabilityTheory.iIndepFun_pi (μ := ffnCoordProb D m)
    (X := fun idx b ↦ Sum.elim (fun _ ↦ asymVal D) (fun _ ↦ radVal D) idx b)
    (fun _ ↦ (measurable_of_countable _).aemeasurable)
  rw [ffnProductMeasure]; convert hpi using 1; ext idx ω; cases idx <;> rfl

private theorem sampleA_isIID {D m : ℕ} (hD : 2 ≤ D) :
    IsIIDMeanZeroVarSubgaussianMatrix (ffnProductMeasure D m) (sampleA D m)
      (1 / (D : ℝ≥0)) 1 := by
  have hDpos : 0 < D := lt_of_lt_of_le (by norm_num) hD
  rw [isIIDMeanZeroVarSubgaussianMatrix_iff]
  refine ⟨inferInstance, (sample_joint_iIndepFun D m).precomp Sum.inl_injective, ?_, ?_, ?_, ?_⟩
  · intro i₁ j₁ i₂ j₂; exact (identDistrib_sampleA i₁ j₁).trans (identDistrib_sampleA i₂ j₂).symm
  · intro i j; rw [(identDistrib_sampleA i j).integral_eq, integral_asymVal_eq_zero hDpos]
  · intro i j; rw [(identDistrib_sampleA i j).pow.integral_eq, integral_asymVal_sq hDpos]; simp
  · intro i j
    exact (hasSubgaussianMGF_asymVal hD).congr_identDistrib (identDistrib_sampleA i j).symm

private theorem sampleB_isIID {D m : ℕ} (hD : 2 ≤ D) :
    IsIIDMeanZeroVarSubgaussianMatrix (ffnProductMeasure D m) (sampleB D m)
      (1 / (D : ℝ≥0)) 1 := by
  have hDpos : 0 < D := lt_of_lt_of_le (by norm_num) hD
  rw [isIIDMeanZeroVarSubgaussianMatrix_iff]
  refine ⟨inferInstance, (sample_joint_iIndepFun D m).precomp Sum.inr_injective, ?_, ?_, ?_, ?_⟩
  · intro i₁ j₁ i₂ j₂; exact (identDistrib_sampleB i₁ j₁).trans (identDistrib_sampleB i₂ j₂).symm
  · intro i j; rw [(identDistrib_sampleB i j).integral_eq, integral_radVal_eq_zero]
  · intro i j; rw [(identDistrib_sampleB i j).pow.integral_eq, integral_radVal_sq hDpos]; simp
  · intro i j
    exact (hasSubgaussianMGF_radVal hD).congr_identDistrib (identDistrib_sampleB i j).symm

private theorem rank_le_cols {T m : ℕ} (M : Matrix (Fin T) (Fin m) ℝ) : M.rank ≤ m := by
  rw [Matrix.rank_le_iff_exists_eq_mul]; exact ⟨M, 1, (Matrix.mul_one M).symm⟩

private theorem erank_collinear_one_neg_one :
    effectiveRank (Matrix.of ![![1, 0], ![-1, 0]] : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
  let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![-1, 0]]
  have hXne : X ≠ 0 := fun h0 ↦ by
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h0; norm_num [X] at h00
  have hXc : X = Matrix.vecMulVec ![1, -1] ![1, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [X, Matrix.vecMulVec_apply]
  have hXle : X.rank ≤ 1 := by rw [hXc]; exact rank_vecMulVec_le_one _ _
  rw [effectiveRank_eq_stableRank]
  exact Matrix.stableRank_eq_one_of_rank_eq_one (le_antisymm hXle (one_le_rank_of_ne_zero hXne))

private theorem leakyRelu_half_of_nonneg {x : ℝ} (hx : 0 ≤ x) : Real.leakyRelu (1 / 2) x = x := by
  rw [Real.leakyRelu_def]; exact max_eq_left (by linarith)

private theorem leakyRelu_half_of_nonpos {x : ℝ} (hx : x ≤ 0) :
    Real.leakyRelu (1 / 2) x = (1 / 2) * x := by
  rw [Real.leakyRelu_def]; exact max_eq_right (by linarith)

private theorem hasResponseGap_scaled_asym {D m : ℕ} [NeZero m] (hD : 0 < D) {φ : ℝ → ℝ}
    (hφ : IsPosHomog φ) {μ : MeasureTheory.Measure (FfnSample D m)}
    {h : FfnSample D m → (Fin m → ℝ)} {k : ℝ} (hk : 0 < k)
    (hident : ProbabilityTheory.IdentDistrib (fun ω ↦ h ω 0) (fun b ↦ k * asymVal D b)
      μ asymTwoPointProb)
    {cLow cTop : ℝ} (hc0 : 0 ≤ cLow) (hclt : cLow < cTop)
    (hnum_top : ∫ b, φ (k * asymVal D b) ^ 2 ∂asymTwoPointProb =
      cTop * ∫ b, (k * asymVal D b) ^ 2 ∂asymTwoPointProb)
    (hnum_low : ∫ b, φ (-(k * asymVal D b)) ^ 2 ∂asymTwoPointProb =
      cLow * ∫ b, (k * asymVal D b) ^ 2 ∂asymTwoPointProb) :
    HasResponseGap μ φ h := by
  rw [hasResponseGap_iff]
  let e0 : Fin m → ℝ := Pi.single 0 (1 : ℝ)
  let uTop : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 e0
  let uLow : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (-e0)
  have huTop_norm : ‖uTop‖ = 1 := by
    rw [EuclideanSpace.norm_eq]; simp [uTop, e0, Pi.single_apply]
  have huLow_norm : ‖uLow‖ = 1 := by
    rw [EuclideanSpace.norm_eq]; simp [uLow, e0, Pi.single_apply]
  have hne_u : uTop ≠ uLow := fun h0 ↦ by
    have h00 := congrArg (fun u : EuclideanSpace ℝ (Fin m) ↦ u 0) h0
    simp only [uTop, uLow, Pi.neg_apply, e0, Pi.single_eq_same] at h00
    linarith
  have hdot_top : ∀ ω, ∑ i : Fin m, uTop i * h ω i = h ω 0 := fun ω ↦ by
    simp [uTop, e0, Pi.single_apply]
  have hdot_low : ∀ ω, ∑ i : Fin m, uLow i * h ω i = -h ω 0 := fun ω ↦ by
    simp [uLow, e0, Pi.single_apply]
  have hvar_pos : 0 < ∫ b, (k * asymVal D b) ^ 2 ∂asymTwoPointProb := by
    have hsq : (fun b ↦ (k * asymVal D b) ^ 2) = fun b ↦ k ^ 2 * asymVal D b ^ 2 := by
      ext b; ring
    rw [hsq, MeasureTheory.integral_const_mul, integral_asymVal_sq hD]; positivity
  have hvar : ∫ ω, h ω 0 ^ 2 ∂μ = ∫ b, (k * asymVal D b) ^ 2 ∂asymTwoPointProb :=
    hident.pow.integral_eq
  have hvar_neg : ∫ ω, (-h ω 0) ^ 2 ∂μ = ∫ b, (k * asymVal D b) ^ 2 ∂asymTwoPointProb := by
    simpa [neg_sq] using hvar
  have hm_sq : Measurable (fun x : ℝ ↦ φ x ^ 2) :=
    (measurable_id.pow_const 2).comp (isPosHomog_measurable hφ)
  have hφ_top : ∫ ω, φ (h ω 0) ^ 2 ∂μ = ∫ b, φ (k * asymVal D b) ^ 2 ∂asymTwoPointProb :=
    (hident.comp hm_sq).integral_eq
  have hφ_low : ∫ ω, φ (-h ω 0) ^ 2 ∂μ =
      ∫ b, φ (-(k * asymVal D b)) ^ 2 ∂asymTwoPointProb :=
    ((hident.comp measurable_neg).comp hm_sq).integral_eq
  refine ⟨{uTop}, {uLow}, ⟨uTop, rfl⟩, ⟨uLow, rfl⟩, Set.disjoint_singleton.mpr hne_u,
    fun _ hu ↦ Set.mem_singleton_iff.mp hu ▸ huTop_norm,
    fun _ hu ↦ Set.mem_singleton_iff.mp hu ▸ huLow_norm,
    fun _ hu ↦ by rcases hu with hu | hu <;> rw [Set.mem_singleton_iff.mp hu] <;>
      [simp_rw [hdot_top, hvar]; simp_rw [hdot_low, hvar_neg]] <;> exact hvar_pos,
    cLow, cTop, hc0, hclt,
    fun _ hu ↦ by
      rw [Set.mem_singleton_iff.mp hu, directionalResponseRatio_def]
      simp_rw [hdot_top, hφ_top, hvar, hnum_top]; rw [mul_div_cancel_right₀ _ hvar_pos.ne'],
    fun _ hu ↦ by
      rw [Set.mem_singleton_iff.mp hu, directionalResponseRatio_def]
      simp_rw [hdot_low, hφ_low, hvar_neg, hnum_low]; rw [mul_div_cancel_right₀ _ hvar_pos.ne']⟩

private theorem hasResponseGap_collinear_leakyRelu :
    let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![-1, 0]]
    HasResponseGap (ffnProductMeasure 2 1) (Real.leakyRelu (1 / 2))
      (fun ω ↦ (X * sampleA 2 1 ω) 0) := by
  intro X
  have hident : ProbabilityTheory.IdentDistrib (fun ω ↦ ((X * sampleA 2 1 ω) 0) 0)
      (fun b ↦ 1 * asymVal 2 b) (ffnProductMeasure 2 1) asymTwoPointProb := by
    have hrow : (fun ω ↦ ((X * sampleA 2 1 ω) 0) 0) = fun ω ↦ sampleA 2 1 ω 0 0 := by
      ext ω; simp [X, Matrix.mul_apply, Fin.sum_univ_two]
    simpa [hrow] using identDistrib_sampleA (D := 2) (m := 1) 0 0
  have hsq_ne : Real.sqrt 2 ≠ 0 := by positivity
  have hpos_val : 0 ≤ 2 / Real.sqrt 2 := by positivity
  have hneg_val : -1 / (2 * Real.sqrt 2) ≤ 0 := by
    rw [neg_div]; exact neg_nonpos.mpr (by positivity)
  refine hasResponseGap_scaled_asym (by norm_num) (isPosHomog_leakyRelu (1 / 2))
    one_pos hident (by norm_num) (by norm_num : (2 / 5 : ℝ) < 17 / 20) ?_ ?_
  · rw [integral_asymTwoPointProb, integral_asymTwoPointProb]
    simp only [one_mul, asymVal, ite_true, ite_false, Bool.false_eq_true, Nat.cast_ofNat]
    rw [leakyRelu_half_of_nonneg hpos_val, leakyRelu_half_of_nonpos hneg_val]
    field_simp; norm_num
  · rw [integral_asymTwoPointProb, integral_asymTwoPointProb]
    simp only [one_mul, asymVal, ite_true, ite_false, Bool.false_eq_true, Nat.cast_ofNat]
    rw [leakyRelu_half_of_nonpos (neg_nonpos.mpr hpos_val),
      leakyRelu_half_of_nonneg (neg_nonneg.mpr hneg_val)]
    field_simp; norm_num

private theorem hasResponseGap_collinear_relu {D m : ℕ} [NeZero m] (hD : 0 < D)
    {h : FfnSample D m → (Fin m → ℝ)} {k : ℝ} (hk : 0 < k)
    (hident : ProbabilityTheory.IdentDistrib (fun ω ↦ h ω 0) (fun b ↦ k * asymVal D b)
      (ffnProductMeasure D m) asymTwoPointProb) :
    HasResponseGap (ffnProductMeasure D m) Real.relu h := by
  have hDpos : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have hsqD : Real.sqrt D ^ 2 = D := Real.sq_sqrt hDpos.le
  have hsq_ne : Real.sqrt D ≠ 0 := Real.sqrt_ne_zero'.mpr hDpos
  have hpos_val : 0 ≤ k * (2 / Real.sqrt D) := by positivity
  have hneg_val : k * (-1 / (2 * Real.sqrt D)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hk.le (by rw [neg_div]; exact neg_nonpos.mpr (by positivity))
  refine hasResponseGap_scaled_asym hD isPosHomog_relu hk hident
    (by norm_num) (by norm_num : (1 / 5 : ℝ) < 4 / 5) ?_ ?_
  · rw [integral_asymTwoPointProb, integral_asymTwoPointProb]
    simp only [asymVal, ite_true, ite_false, Bool.false_eq_true]
    rw [Real.relu_of_nonneg hpos_val, Real.relu_of_nonpos hneg_val]
    field_simp; rw [hsqD]; ring
  · rw [integral_asymTwoPointProb, integral_asymTwoPointProb]
    simp only [asymVal, ite_true, ite_false, Bool.false_eq_true]
    rw [Real.relu_of_nonpos (neg_nonpos.mpr hpos_val),
      Real.relu_of_nonneg (neg_nonneg.mpr hneg_val)]
    field_simp; rw [hsqD]; ring

private theorem contraction_prob_zero_of_ne_zero {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) {T D m : ℕ} (φ : ℝ → ℝ) (X : Matrix (Fin T) (Fin D) ℝ)
    (A : Ω → Matrix (Fin D) (Fin m) ℝ) (B : Ω → Matrix (Fin m) (Fin D) ℝ)
    (hX1 : effectiveRank X = 1) (hffn : ∀ ω, standardFFN φ X (A ω) (B ω) ≠ 0) :
    ∀ α ∈ Set.Ioo (0 : ℝ) 1, ∀ c : ℝ, 0 < c →
      μ.real {ω | effectiveRank (standardFFN φ X (A ω) (B ω)) ≤ α * effectiveRank X} = 0 ∧
      μ.real {ω | effectiveRank (standardFFN φ X (A ω) (B ω)) ≤ α * effectiveRank X} <
        1 - Real.exp (-c * effectiveRank X) := by
  intro α hα c hc
  have hempty : {ω | effectiveRank (standardFFN φ X (A ω) (B ω)) ≤ α * effectiveRank X} = ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
    have h1 : 1 ≤ effectiveRank (standardFFN φ X (A ω) (B ω)) := by
      rw [effectiveRank_eq_stableRank]; exact Matrix.one_le_stableRank (hffn ω)
    have hlt : α * effectiveRank X < 1 := by rw [hX1, mul_one]; exact hα.2
    linarith
  have hreal0 :
      μ.real {ω | effectiveRank (standardFFN φ X (A ω) (B ω)) ≤ α * effectiveRank X} = 0 := by
    rw [hempty, MeasureTheory.measureReal_empty]
  have hexp_lt : Real.exp (-c * effectiveRank X) < 1 := by
    rw [hX1, mul_one, Real.exp_lt_one_iff]; linarith
  exact ⟨hreal0, by linarith⟩

private theorem erank_eq_one_of_ne_zero_width_one {T D : ℕ} (φ : ℝ → ℝ)
    (X : Matrix (Fin T) (Fin D) ℝ) (A : Matrix (Fin D) (Fin 1) ℝ) (B : Matrix (Fin 1) (Fin D) ℝ)
    (hne : standardFFN φ X A B ≠ 0) :
    effectiveRank (standardFFN φ X A B) = 1 := by
  have hrank_le : (standardFFN φ X A B).rank ≤ 1 := by
    rw [standardFFN_def, Matrix.rank_le_iff_exists_eq_mul]
    exact ⟨(X * A).map φ, B, rfl⟩
  rw [effectiveRank_eq_stableRank]
  exact Matrix.stableRank_eq_one_of_rank_eq_one
    (le_antisymm hrank_le (one_le_rank_of_ne_zero hne))

/-- **Refutation (`Real.leakyRelu (1 / 2)`)**: All standing hypotheses of `thm:ffn_failure`
item 2 hold jointly on a concrete product probability space (`T = 2, D = 2, m = 1`,
`X = ![![1, 0], ![-1, 0]]`, asymmetric variance-`1/2` sub-Gaussian `A`, scaled Rademacher `B`,
`HasSpectralConcentration`, and `HasResponseGap`), yet `standardFFN φ X (A ω) (B ω) ≠ 0` and
`effectiveRank = 1` for every `ω`, so probabilistic contraction fails for every `α ∈ (0, 1)` and
`c > 0`. -/
theorem ffn_prob_contraction_counterexample_leakyRelu :
    let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![-1, 0]]
    let φ : ℝ → ℝ := Real.leakyRelu (1 / 2)
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : MeasureTheory.Measure Ω)
      (A : Ω → Matrix (Fin 2) (Fin 1) ℝ) (B : Ω → Matrix (Fin 1) (Fin 2) ℝ),
      MeasureTheory.IsProbabilityMeasure μ ∧
      (effectiveRank X = 1 ∧ effectiveRank X / (2 : ℝ) ≤ (1 / 2 : ℝ)) ∧
      IsPosHomog φ ∧
      IsIIDMeanZeroVarSubgaussianMatrix μ A (1 / 2) 1 ∧
      IsIIDMeanZeroVarSubgaussianMatrix μ B (1 / 2) 1 ∧
      ProbabilityTheory.iIndepFun
        (Sum.elim (fun (p : Fin 2 × Fin 1) ω ↦ A ω p.1 p.2)
          (fun (q : Fin 1 × Fin 2) ω ↦ B ω q.1 q.2)) μ ∧
      (∀ ω, HasSpectralConcentration (X * A ω) 1 1) ∧
      HasResponseGap μ φ (fun ω ↦ (X * A ω) 0) ∧
      (∀ ω, standardFFN φ X (A ω) (B ω) ≠ 0 ∧
        effectiveRank (standardFFN φ X (A ω) (B ω)) = 1) ∧
      ∀ α ∈ Set.Ioo (0 : ℝ) 1, ∀ c : ℝ, 0 < c →
        μ.real {ω | effectiveRank (standardFFN φ X (A ω) (B ω)) ≤ α * effectiveRank X} = 0 ∧
        μ.real {ω | effectiveRank (standardFFN φ X (A ω) (B ω)) ≤ α * effectiveRank X} <
          1 - Real.exp (-c * effectiveRank X) := by
  intro X φ
  let μ := ffnProductMeasure 2 1
  let A := sampleA 2 1
  let B := sampleB 2 1
  have hX1 : effectiveRank X = 1 := erank_collinear_one_neg_one
  have hffn_ne : ∀ ω, standardFFN φ X (A ω) (B ω) ≠ 0 := by
    intro ω h0
    have hsq : Real.sqrt 2 ≠ 0 := by positivity
    have ha_ne : A ω 0 0 ≠ 0 := by
      cases hbool : ω (Sum.inl (0, 0)) <;> simp [A, sampleA, asymVal, hbool, hsq]
    have hb_ne : B ω 0 0 ≠ 0 := by
      cases hbool : ω (Sum.inr (0, 0)) <;> simp [B, sampleB, radVal, hbool, hsq]
    have hφ_ne : φ (A ω 0 0) ≠ 0 := by
      rcases lt_or_gt_of_ne ha_ne with ha | ha
      · rw [show φ (A ω 0 0) = (1 / 2) * A ω 0 0 from leakyRelu_half_of_nonpos ha.le]
        exact mul_ne_zero (by norm_num) ha_ne
      · rw [show φ (A ω 0 0) = A ω 0 0 from leakyRelu_half_of_nonneg ha.le]; exact ha_ne
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h0
    simp only [standardFFN_apply, Fin.sum_univ_two, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Matrix.zero_apply] at h00
    rw [show X 0 0 * A ω 0 0 + X 0 1 * A ω 1 0 = A ω 0 0 by simp [X]] at h00
    exact mul_ne_zero hφ_ne hb_ne h00
  exact ⟨FfnSample 2 1, inferInstance, μ, A, B, inferInstance, ⟨hX1, by rw [hX1]⟩,
    isPosHomog_leakyRelu (1 / 2), sampleA_isIID (by norm_num), sampleB_isIID (by norm_num),
    sample_joint_iIndepFun 2 1,
    fun ω ↦ hasSpectralConcentration_of_rank_le (by norm_num) (rank_le_cols (X * A ω)) le_rfl,
    hasResponseGap_collinear_leakyRelu,
    fun ω ↦ ⟨hffn_ne ω, erank_eq_one_of_ne_zero_width_one φ X (A ω) (B ω) (hffn_ne ω)⟩,
    contraction_prob_zero_of_ne_zero μ φ X A B hX1 hffn_ne⟩

/-- **Refutation (`Real.relu`)**: All standing hypotheses of `thm:ffn_failure` item 2 hold
jointly for `φ = Real.relu` on the same concrete product probability space (`T = 2, D = 2, m = 1`,
`X = ![![1, 0], ![-1, 0]]`), yet because `X` has opposite-sign rows, one pre-activation is
always positive, so `standardFFN Real.relu X (A ω) (B ω) ≠ 0` and `effectiveRank = 1` for every
`ω`, refuting probabilistic contraction for every `α ∈ (0, 1)` and `c > 0`. -/
theorem ffn_prob_contraction_counterexample_relu :
    let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![-1, 0]]
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : MeasureTheory.Measure Ω)
      (A : Ω → Matrix (Fin 2) (Fin 1) ℝ) (B : Ω → Matrix (Fin 1) (Fin 2) ℝ),
      MeasureTheory.IsProbabilityMeasure μ ∧
      (effectiveRank X = 1 ∧ effectiveRank X / (2 : ℝ) ≤ (1 / 2 : ℝ)) ∧
      IsPosHomog Real.relu ∧
      IsIIDMeanZeroVarSubgaussianMatrix μ A (1 / 2) 1 ∧
      IsIIDMeanZeroVarSubgaussianMatrix μ B (1 / 2) 1 ∧
      ProbabilityTheory.iIndepFun
        (Sum.elim (fun (p : Fin 2 × Fin 1) ω ↦ A ω p.1 p.2)
          (fun (q : Fin 1 × Fin 2) ω ↦ B ω q.1 q.2)) μ ∧
      (∀ ω, HasSpectralConcentration (X * A ω) 1 1) ∧
      HasResponseGap μ Real.relu (fun ω ↦ (X * A ω) 0) ∧
      (∀ ω, standardFFN Real.relu X (A ω) (B ω) ≠ 0 ∧
        effectiveRank (standardFFN Real.relu X (A ω) (B ω)) = 1) ∧
      ∀ α ∈ Set.Ioo (0 : ℝ) 1, ∀ c : ℝ, 0 < c →
        μ.real {ω | effectiveRank (standardFFN Real.relu X (A ω) (B ω)) ≤ α * effectiveRank X} =
          0 ∧
        μ.real {ω | effectiveRank (standardFFN Real.relu X (A ω) (B ω)) ≤ α * effectiveRank X} <
          1 - Real.exp (-c * effectiveRank X) := by
  intro X
  let μ := ffnProductMeasure 2 1
  let A := sampleA 2 1
  let B := sampleB 2 1
  have hX1 : effectiveRank X = 1 := erank_collinear_one_neg_one
  have hffn_ne : ∀ ω, standardFFN Real.relu X (A ω) (B ω) ≠ 0 := by
    intro ω h0
    have hsq : Real.sqrt 2 ≠ 0 := by positivity
    have hb_ne : B ω 0 0 ≠ 0 := by
      cases hbool : ω (Sum.inr (0, 0)) <;> simp [B, sampleB, radVal, hbool, hsq]
    cases hbool : ω (Sum.inl (0, 0))
    · have ha : A ω 0 0 < 0 := by
        rw [show A ω 0 0 = -(1 / (2 * Real.sqrt 2)) by simp [A, sampleA, asymVal, hbool]; ring]
        exact neg_lt_zero.mpr (by positivity)
      have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 0) h0
      simp only [standardFFN_apply, Fin.sum_univ_two, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, Matrix.zero_apply] at h10
      rw [show X 1 0 * A ω 0 0 + X 1 1 * A ω 1 0 = -A ω 0 0 by simp [X],
        Real.relu_of_nonneg (neg_nonneg.mpr ha.le)] at h10
      exact mul_ne_zero (neg_ne_zero.mpr ha.ne) hb_ne h10
    · have ha : 0 < A ω 0 0 := by simp [A, sampleA, asymVal, hbool]
      have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h0
      simp only [standardFFN_apply, Fin.sum_univ_two, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, Matrix.zero_apply] at h00
      rw [show X 0 0 * A ω 0 0 + X 0 1 * A ω 1 0 = A ω 0 0 by simp [X],
        Real.relu_of_nonneg ha.le] at h00
      exact mul_ne_zero ha.ne' hb_ne h00
  have hident : ProbabilityTheory.IdentDistrib (fun ω ↦ ((X * A ω) 0) 0)
      (fun b ↦ 1 * asymVal 2 b) μ asymTwoPointProb := by
    have hrow : (fun ω ↦ ((X * A ω) 0) 0) = fun ω ↦ A ω 0 0 := by
      ext ω; simp [X, Matrix.mul_apply, Fin.sum_univ_two]
    simpa [hrow] using identDistrib_sampleA (D := 2) (m := 1) 0 0
  exact ⟨FfnSample 2 1, inferInstance, μ, A, B, inferInstance, ⟨hX1, by rw [hX1]⟩,
    isPosHomog_relu, sampleA_isIID (by norm_num), sampleB_isIID (by norm_num),
    sample_joint_iIndepFun 2 1,
    fun ω ↦ hasSpectralConcentration_of_rank_le (by norm_num) (rank_le_cols (X * A ω)) le_rfl,
    hasResponseGap_collinear_relu (by norm_num) one_pos hident,
    fun ω ↦ ⟨hffn_ne ω, erank_eq_one_of_ne_zero_width_one Real.relu X (A ω) (B ω) (hffn_ne ω)⟩,
    contraction_prob_zero_of_ne_zero μ Real.relu X A B hX1 hffn_ne⟩

/-- **Standing-hypothesis non-vacuity witness**: on `T = 2, D = 3, m = 2` with rank-`2` input
`X = ![![2, 0, 0], ![0, 1, 0]]`, `1 < effectiveRank X < (X.rank : ℝ)`,
`effectiveRank X / 3 ≤ 1 / 2`, asymmetric variance-`1/3` sub-Gaussian `A`, scaled Rademacher
`B`, `HasSpectralConcentration (X * A ω) 1 (1 / 2)`, and `HasResponseGap` all hold jointly. -/
theorem ffn_standing_hypotheses_nonvacuity_witness :
    let X : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![2, 0, 0], ![0, 1, 0]]
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : MeasureTheory.Measure Ω)
      (A : Ω → Matrix (Fin 3) (Fin 2) ℝ) (B : Ω → Matrix (Fin 2) (Fin 3) ℝ),
      MeasureTheory.IsProbabilityMeasure μ ∧
      X.rank = 2 ∧
      1 < effectiveRank X ∧ effectiveRank X < (X.rank : ℝ) ∧
      effectiveRank X / (3 : ℝ) ≤ (1 / 2 : ℝ) ∧
      IsPosHomog Real.relu ∧
      IsIIDMeanZeroVarSubgaussianMatrix μ A (1 / 3) 1 ∧
      IsIIDMeanZeroVarSubgaussianMatrix μ B (1 / 3) 1 ∧
      ProbabilityTheory.iIndepFun
        (Sum.elim (fun (p : Fin 3 × Fin 2) ω ↦ A ω p.1 p.2)
          (fun (q : Fin 2 × Fin 3) ω ↦ B ω q.1 q.2)) μ ∧
      (∀ ω, HasSpectralConcentration (X * A ω) 1 (1 / 2)) ∧
      HasResponseGap μ Real.relu (fun ω ↦ (X * A ω) 0) := by
  intro X
  let μ := ffnProductMeasure 3 2
  let A := sampleA 3 2
  let B := sampleB 3 2
  obtain ⟨_, h1lt, hlt_rank⟩ := Matrix.stableRank_witness_fin_two_three
  have hrank_le : X.rank ≤ 2 := by
    rw [Matrix.rank_le_iff_exists_eq_mul]; exact ⟨1, X, (Matrix.one_mul X).symm⟩
  have hrank_eq : X.rank = 2 := by
    have hgt1_nat : 1 < X.rank := by exact_mod_cast h1lt.trans hlt_rank
    omega
  have herank_le : effectiveRank X ≤ 5 / 4 := by
    have hfrob : ‖X‖ ^ 2 = 5 := by
      rw [Matrix.frobenius_norm_def]
      have hsum : ∑ i : Fin 2, ∑ j : Fin 3, ‖X i j‖ ^ (2 : ℝ) = 5 := by
        norm_num [X, Fin.sum_univ_two, Fin.sum_univ_three]
      rw [hsum, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    have hsp_ge : 2 ≤ Matrix.spectralNorm X := by
      let e0 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (![1, 0, 0] : Fin 3 → ℝ)
      have he0 : ‖e0‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [e0, Fin.sum_univ_three]
      have hXe0 : ‖X.toEuclideanLin e0‖ = 2 := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
        have h0 : (X *ᵥ e0.ofLp) 0 = 2 := by
          norm_num [X, e0, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        have h1 : (X *ᵥ e0.ofLp) 1 = 0 := by
          norm_num [X, e0, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        change √(‖(X *ᵥ e0.ofLp) 0‖ ^ 2 + ‖(X *ᵥ e0.ofLp) 1‖ ^ 2) = 2
        rw [h0, h1, show ‖(2 : ℝ)‖ ^ 2 + ‖(0 : ℝ)‖ ^ 2 = 2 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
      have hbd := Matrix.norm_toEuclideanLin_le_spectralNorm X e0
      rwa [hXe0, he0, mul_one] at hbd
    rw [effectiveRank_def, hfrob]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith : (4 : ℝ) ≤ _)
  have hident : ProbabilityTheory.IdentDistrib (fun ω ↦ ((X * A ω) 0) 0)
      (fun b ↦ 2 * asymVal 3 b) μ asymTwoPointProb := by
    have hrow : (fun ω ↦ ((X * A ω) 0) 0) = fun ω ↦ 2 * A ω 0 0 := by
      ext ω; simp [X, Matrix.mul_apply, Fin.sum_univ_three]
    rw [hrow]; exact (identDistrib_sampleA (D := 3) (m := 2) 0 0).comp (measurable_const_mul 2)
  refine ⟨FfnSample 3 2, inferInstance, μ, A, B, inferInstance, hrank_eq,
    by simpa [effectiveRank_eq_stableRank] using h1lt,
    by simpa [effectiveRank_eq_stableRank] using hlt_rank,
    by linarith, isPosHomog_relu, sampleA_isIID (by norm_num), sampleB_isIID (by norm_num),
    sample_joint_iIndepFun 3 2, fun ω ↦ ?_,
    hasResponseGap_collinear_relu (by norm_num) (by norm_num : (0 : ℝ) < 2) hident⟩
  rw [hasSpectralConcentration_iff]
  let hS := isHermitian_scaled_gram (X * A ω)
  have htr : ((1 / (2 : ℝ)) • ((X * A ω)ᵀ * (X * A ω))).trace =
      hS.eigenvalues 0 + hS.eigenvalues 1 := by
    simpa [Fin.sum_univ_two] using hS.trace_eq_sum_eigenvalues
  rcases le_total (hS.eigenvalues 0) (hS.eigenvalues 1) with h01 | h10
  · refine ⟨{1}, by simp, ?_⟩; simp only [Finset.sum_singleton]
    change (1 / 2 : ℝ) * ((1 / (2 : ℝ)) • ((X * A ω)ᵀ * (X * A ω))).trace ≤ hS.eigenvalues 1
    rw [htr]; linarith
  · refine ⟨{0}, by simp, ?_⟩; simp only [Finset.sum_singleton]
    change (1 / 2 : ℝ) * ((1 / (2 : ℝ)) • ((X * A ω)ᵀ * (X * A ω))).trace ≤ hS.eigenvalues 0
    rw [htr]; linarith

end ProbabilisticRefutation

end Papers.arxiv_2605_23191
