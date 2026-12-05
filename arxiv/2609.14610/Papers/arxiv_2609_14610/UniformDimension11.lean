module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cedric Phillips, "Two short proofs of
   incompatibility for correlation matrices", arXiv:2609.14610,
   https://arxiv.org/abs/2609.14610. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_14610.Reduction

import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Incompatibility for Spearman Correlation Matrices in Dimension `≥ 11`

This module formalizes Section 3 of Cedric Phillips,
*Two short proofs of incompatibility for correlation matrices* (`arXiv:2609.14610`):

1. **Reznick's 11-term quartic identity (`\eqref{eq:reznick}`, `\eqref{eq:cub11}`)**: Explicit
   construction of the eleven vectors `b_0, ..., b_10` in `ℝ^4` from Reznick (1992, Eq. (9.27)(i)),
   their normalized unit directions `a_0, ..., a_10`, and cubature weights `w_0 = 1 / 16`,
   `w_1 = ... = w_10 = 3 / 32` satisfying `∑ j, w_j * ⟪a_j, x⟫ ^ 4 = (1 / 8) * |x| ^ 4`.
2. **Eleven-dimensional counterexample (`M ∈ P_11 \ S_11`)**: The `11 × 11` Gram matrix
   `reznickCounterexampleMatrix = A * Aᵀ` belongs to `Matrix.elliptope 11`, has rank `4` with
   rank decomposition `A`, and fails membership in `ProbabilityTheory.spearmanMatrices 11` because
   any latent factor `V` in `ℝ^4` would simultaneously satisfy `𝔼[|V|^4] = 72 / 5` and
   `𝔼[|V|^4] ≥ (𝔼[|V|^2])^2 = 16`.
3. **Incompatibility for all `d ≥ 11`**: Combining the `11 × 11` witness with
   block-identity padding establishes
   `ProbabilityTheory.spearmanMatrices d ≠ Matrix.elliptope d` for every `d ≥ 11`.

## Main declarations

* `Papers.arxiv_2609_14610.reznickRawVecs`,
  `Papers.arxiv_2609_14610.reznickUnitVecs`,
  `Papers.arxiv_2609_14610.reznickWeights`: the eleven vectors and weights from Reznick's
  quartic cubature formula on `ℝ^4`.
* `Papers.arxiv_2609_14610.reznick_quartic_identity`,
  `Papers.arxiv_2609_14610.reznick_cubature_identity`: polynomial and normalized quartic
  cubature identities (`\eqref{eq:reznick}`, `\eqref{eq:cub11}`).
* `Papers.arxiv_2609_14610.reznickFactorMatrix`,
  `Papers.arxiv_2609_14610.reznickCounterexampleMatrix`,
  `Papers.arxiv_2609_14610.reznickCounterexampleMatrix_mem_elliptope`,
  `Papers.arxiv_2609_14610.reznickCounterexampleMatrix_notMem_spearmanMatrices`:
  explicit `11 × 11` correlation matrix outside `S_11`.
* `Papers.arxiv_2609_14610.spearmanMatrices_ne_elliptope_of_le_eleven`:
  Theorem 3.1, `S_d ≠ P_d` for every `d ≥ 11`.

## Source correspondence

* Section 3, `\eqref{eq:reznick}` & `\eqref{eq:cub11}`:
  `reznickRawVecs`, `reznickUnitVecs`, `reznickWeights`, `reznick_quartic_identity`,
  `reznick_cubature_identity`.
* Section 3, `\label{thm:11}`:
  `reznickCounterexampleMatrix_mem_elliptope`,
  `reznickCounterexampleMatrix_notMem_spearmanMatrices`,
  `spearmanMatrices_ne_elliptope_of_le_eleven`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Matrix

namespace Papers.arxiv_2609_14610

/-! ### 1. Reznick's eleven-term quartic cubature configuration on `ℝ^4` -/

section ReznickIdentity

/-- The eleven unnormalized coefficient vectors `b_0, ..., b_10` in `ℝ^4` appearing in
Reznick's quartic identity (`\eqref{eq:reznick}`). -/
def reznickRawVecs (j : Fin 11) : Fin 4 → ℝ :=
  match j with
  | 0 => ![1, 1, 1, 1]
  | 1 => ![3, -1, -1, -1]
  | 2 => ![-1, 3, -1, -1]
  | 3 => ![-1, -1, 3, -1]
  | 4 => ![-1, -1, -1, 3]
  | 5 => ![1 + Real.sqrt 2, 1 + Real.sqrt 2, 1 - Real.sqrt 2, 1 - Real.sqrt 2]
  | 6 => ![1 + Real.sqrt 2, 1 - Real.sqrt 2, 1 + Real.sqrt 2, 1 - Real.sqrt 2]
  | 7 => ![1 + Real.sqrt 2, 1 - Real.sqrt 2, 1 - Real.sqrt 2, 1 + Real.sqrt 2]
  | 8 => ![1 - Real.sqrt 2, 1 + Real.sqrt 2, 1 + Real.sqrt 2, 1 - Real.sqrt 2]
  | 9 => ![1 - Real.sqrt 2, 1 + Real.sqrt 2, 1 - Real.sqrt 2, 1 + Real.sqrt 2]
  | 10 => ![1 - Real.sqrt 2, 1 - Real.sqrt 2, 1 + Real.sqrt 2, 1 + Real.sqrt 2]

/-- Multiplicities `c_0 = 6` and `c_1 = ... = c_10 = 1` in Reznick's quartic identity. -/
def reznickMults (j : Fin 11) : ℝ :=
  if j = 0 then 6 else 1

/-- Cubature weights `w_0 = 1 / 16` and `w_1 = ... = w_10 = 3 / 32`. -/
def reznickWeights (j : Fin 11) : ℝ :=
  if j = 0 then 1 / 16 else 3 / 32

/-- Normalized unit vectors `a_j = b_j / |b_j|` in `ℝ^4` for `j : Fin 11`. -/
def reznickUnitVecs (j : Fin 11) : Fin 4 → ℝ :=
  if j = 0 then (1 / 2 : ℝ) • reznickRawVecs 0 else (1 / Real.sqrt 12 : ℝ) • reznickRawVecs j

/-- Definitional equation for `reznickWeights`. -/
theorem reznickWeights_def (j : Fin 11) :
    reznickWeights j = if j = 0 then 1 / 16 else 3 / 32 :=
  rfl

/-- Definitional equation for `reznickUnitVecs`. -/
theorem reznickUnitVecs_def (j : Fin 11) :
    reznickUnitVecs j =
      if j = 0 then (1 / 2 : ℝ) • reznickRawVecs 0 else (1 / Real.sqrt 12 : ℝ) • reznickRawVecs j :=
  rfl

@[simp]
theorem reznickWeights_zero : reznickWeights 0 = 1 / 16 :=
  rfl

@[simp]
theorem reznickWeights_of_ne_zero {j : Fin 11} (hj : j ≠ 0) :
    reznickWeights j = 3 / 32 :=
  ite_eq_right hj

/-- The cubature weights sum to `1`. -/
theorem sum_reznickWeights : ∑ j : Fin 11, reznickWeights j = 1 := by
  rw [Fin.sum_univ_succ]
  simp
  norm_num

/-- Each `reznickRawVecs j` has Euclidean norm squared `4` for `j = 0` and `12` for `j ≠ 0`. -/
theorem sum_sq_reznickRawVecs (j : Fin 11) :
    ∑ s : Fin 4, (reznickRawVecs j s) ^ 2 = if j = 0 then 4 else 12 := by
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  fin_cases j <;>
    simp [reznickRawVecs, Fin.sum_univ_four] <;>
    nlinarith [hsq2]

/-- Each normalized vector `reznickUnitVecs j` is a unit vector in `ℝ^4`. -/
theorem sum_sq_reznickUnitVecs (j : Fin 11) :
    ∑ s : Fin 4, (reznickUnitVecs j s) ^ 2 = 1 := by
  by_cases hj : j = 0
  · subst hj
    simp only [reznickUnitVecs, ↓reduceIte, Pi.smul_apply, smul_eq_mul, mul_pow,
      ← Finset.mul_sum, sum_sq_reznickRawVecs]
    norm_num
  · simp only [reznickUnitVecs, hj, ↓reduceIte, Pi.smul_apply, smul_eq_mul, mul_pow,
      ← Finset.mul_sum, sum_sq_reznickRawVecs]
    have hsq12 : (Real.sqrt 12) ^ 2 = 12 := Real.sq_sqrt (by norm_num)
    have hpow4 : (1 / Real.sqrt 12) ^ 2 = 1 / 12 := by
      rw [div_pow, one_pow, hsq12]
    rw [hpow4]
    norm_num

private lemma poly_reznick_identity (x₀ x₁ x₂ x₃ s : ℝ) (hs : s ^ 2 = 2) :
    6 * (x₀ + x₁ + x₂ + x₃) ^ 4 +
      ((3 * x₀ - x₁ - x₂ - x₃) ^ 4 +
       (-x₀ + 3 * x₁ - x₂ - x₃) ^ 4 +
       (-x₀ - x₁ + 3 * x₂ - x₃) ^ 4 +
       (-x₀ - x₁ - x₂ + 3 * x₃) ^ 4) +
      (((1 + s) * x₀ + (1 + s) * x₁ + (1 - s) * x₂ + (1 - s) * x₃) ^ 4 +
       ((1 + s) * x₀ + (1 - s) * x₁ + (1 + s) * x₂ + (1 - s) * x₃) ^ 4 +
       ((1 + s) * x₀ + (1 - s) * x₁ + (1 - s) * x₂ + (1 + s) * x₃) ^ 4 +
       ((1 - s) * x₀ + (1 + s) * x₁ + (1 + s) * x₂ + (1 - s) * x₃) ^ 4 +
       ((1 - s) * x₀ + (1 + s) * x₁ + (1 - s) * x₂ + (1 + s) * x₃) ^ 4 +
       ((1 - s) * x₀ + (1 - s) * x₁ + (1 + s) * x₂ + (1 + s) * x₃) ^ 4) =
    192 * (x₀ ^ 2 + x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2) ^ 2 := by
  have hs4 : s ^ 4 = 4 := by linear_combination (s ^ 2 + 2) * hs
  ring_nf
  simp only [hs, hs4]
  ring

private lemma sum_fin_eleven (f : Fin 11 → ℝ) :
    ∑ j : Fin 11, f j =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 := by
  simp only [Fin.sum_univ_succ, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    add_assoc]
  rfl

/-- **Reznick's quartic polynomial identity (`\eqref{eq:reznick}`)**:
`∑ j : Fin 11, reznickMults j * (reznickRawVecs j ⬝ᵥ x) ^ 4 = 192 * (∑ s : Fin 4, x s ^ 2) ^ 2`. -/
theorem reznick_quartic_identity (x : Fin 4 → ℝ) :
    ∑ j : Fin 11, reznickMults j * (reznickRawVecs j ⬝ᵥ x) ^ 4 =
      192 * (∑ s : Fin 4, x s ^ 2) ^ 2 := by
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hraw : ∀ j : Fin 11, reznickRawVecs j ⬝ᵥ x =
      reznickRawVecs j 0 * x 0 + reznickRawVecs j 1 * x 1 +
      reznickRawVecs j 2 * x 2 + reznickRawVecs j 3 * x 3 := by
    intro j
    simp only [dotProduct, Fin.sum_univ_four]
  rw [sum_fin_eleven]
  simp_rw [hraw]
  simp [reznickMults, reznickRawVecs, Fin.sum_univ_four]
  have hid := poly_reznick_identity (x 0) (x 1) (x 2) (x 3) (Real.sqrt 2) hsq2
  linear_combination hid

/-- **Normalized eleven-term quartic cubature identity (`\eqref{eq:cub11}`)**:
`∑ j : Fin 11, reznickWeights j * (reznickUnitVecs j ⬝ᵥ x) ^ 4` equals
`(1 / 8) * (∑ s : Fin 4, x s ^ 2) ^ 2`. -/
theorem reznick_cubature_identity (x : Fin 4 → ℝ) :
    ∑ j : Fin 11, reznickWeights j * (reznickUnitVecs j ⬝ᵥ x) ^ 4 =
      (1 / 8) * (∑ s : Fin 4, x s ^ 2) ^ 2 := by
  have hsq12 : (Real.sqrt 12) ^ 2 = 12 := Real.sq_sqrt (by norm_num)
  have hterm : ∀ j : Fin 11,
      reznickWeights j * (reznickUnitVecs j ⬝ᵥ x) ^ 4 =
        (1 / 1536) * (reznickMults j * (reznickRawVecs j ⬝ᵥ x) ^ 4) := by
    intro j
    by_cases hj : j = 0
    · subst hj
      have hdot : reznickUnitVecs 0 ⬝ᵥ x = (1 / 2) * (reznickRawVecs 0 ⬝ᵥ x) := by
        simp [reznickUnitVecs, dotProduct, Finset.mul_sum, mul_assoc]
      rw [reznickWeights_zero, hdot]
      simp only [reznickMults, ↓reduceIte]
      ring
    · have hdot : reznickUnitVecs j ⬝ᵥ x = (1 / Real.sqrt 12) * (reznickRawVecs j ⬝ᵥ x) := by
        simp [reznickUnitVecs, hj, dotProduct, Finset.mul_sum, mul_assoc]
      rw [reznickWeights_of_ne_zero hj, hdot]
      simp only [reznickMults, hj, ↓reduceIte, one_mul]
      have h4 : (1 / Real.sqrt 12) ^ 4 = 1 / 144 := by
        calc (1 / Real.sqrt 12) ^ 4 = ((1 / Real.sqrt 12) ^ 2) ^ 2 := by ring
          _ = (1 / ((Real.sqrt 12) ^ 2)) ^ 2 := by rw [div_pow, one_pow]
          _ = 1 / 144 := by rw [hsq12]; norm_num
      calc (3 / 32 : ℝ) * ((1 / Real.sqrt 12) * (reznickRawVecs j ⬝ᵥ x)) ^ 4
          = (3 / 32 : ℝ) * (1 / Real.sqrt 12) ^ 4 * (reznickRawVecs j ⬝ᵥ x) ^ 4 := by ring
        _ = (1 / 1536) * (reznickRawVecs j ⬝ᵥ x) ^ 4 := by rw [h4]; norm_num
  simp_rw [hterm, ← Finset.mul_sum, reznick_quartic_identity]
  ring

end ReznickIdentity

/-! ### 2. Eleven-dimensional counterexample and Theorem 3.1 -/

section UniformIncompatibility

/-- The `11 × 4` matrix `A` whose rows are the eleven unit vectors `reznickUnitVecs j`. -/
def reznickFactorMatrix : Matrix (Fin 11) (Fin 4) ℝ :=
  Matrix.of reznickUnitVecs

/-- The `11 × 11` Gram matrix `M = A * Aᵀ` of the eleven Reznick unit vectors. -/
def reznickCounterexampleMatrix : Matrix (Fin 11) (Fin 11) ℝ :=
  reznickFactorMatrix * reznickFactorMatrixᵀ

/-- Definitional equation for `reznickFactorMatrix`. -/
theorem reznickFactorMatrix_def :
    reznickFactorMatrix = Matrix.of reznickUnitVecs :=
  rfl

/-- Definitional equation for `reznickCounterexampleMatrix`. -/
theorem reznickCounterexampleMatrix_def :
    reznickCounterexampleMatrix = reznickFactorMatrix * reznickFactorMatrixᵀ :=
  rfl

@[simp]
theorem reznickFactorMatrix_apply (j : Fin 11) (s : Fin 4) :
    reznickFactorMatrix j s = reznickUnitVecs j s :=
  rfl

theorem reznickFactorMatrix_mem_unitRowMatrices :
    reznickFactorMatrix ∈ Matrix.unitRowMatrices 11 4 := by
  rw [Matrix.mem_unitRowMatrices_iff]
  intro j
  exact sum_sq_reznickUnitVecs j

/-- `reznickCounterexampleMatrix` belongs to the `11`-dimensional elliptope `P_11`. -/
theorem reznickCounterexampleMatrix_mem_elliptope :
    reznickCounterexampleMatrix ∈ Matrix.elliptope 11 :=
  Matrix.mul_transpose_self_mem_elliptope reznickFactorMatrix_mem_unitRowMatrices

/-- The `11 × 4` factor matrix has full column rank `4`, so it is a rank decomposition of
`reznickCounterexampleMatrix`. -/
theorem reznickCounterexampleMatrix_isRankDecomposition :
    reznickCounterexampleMatrix.IsRankDecomposition reznickFactorMatrix := by
  refine ⟨rfl, ?_⟩
  have hker : LinearMap.ker reznickFactorMatrix.mulVecLin = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro v hv
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv
    have hdot : ∀ j : Fin 11, reznickUnitVecs j ⬝ᵥ v = 0 := fun j ↦ congrFun hv j
    have hcub := reznick_cubature_identity v
    simp only [hdot, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      Finset.sum_const_zero] at hcub
    have hsum0 : ∑ s : Fin 4, v s ^ 2 = 0 := by
      have hsq0 : (∑ s : Fin 4, v s ^ 2) ^ 2 = 0 := by linarith
      exact sq_eq_zero_iff.mp hsq0
    ext s
    have hs0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg (v i)).mp
      hsum0 s (Finset.mem_univ s)
    exact sq_eq_zero_iff.mp hs0
  have hdim := LinearMap.finrank_range_add_finrank_ker reznickFactorMatrix.mulVecLin
  rw [hker, finrank_bot, add_zero, Module.finrank_pi] at hdim
  simpa only [Matrix.rank, Fintype.card_fin] using hdim

/-- `reznickCounterexampleMatrix` is not a Spearman rank correlation matrix (`M ∉ S_11`). -/
theorem reznickCounterexampleMatrix_notMem_spearmanMatrices :
    reznickCounterexampleMatrix ∉ ProbabilityTheory.spearmanMatrices 11 := by
  rw [spearmanMatrices_eq_corrMatricesOfMarginal,
    mem_corrMatricesOfMarginal_iff_exists_latentStandardizedFactor
      isStandardizedLaw_stdUniformMeasure reznickCounterexampleMatrix_isRankDecomposition]
  rintro ⟨Ω, _, P, hP, V, hVLp, _, hVCov, hAV⟩
  let S : Ω → ℝ := fun ω ↦ ∑ s : Fin 4, (V ω s) ^ 2
  have hrow_int : ∀ j : Fin 11,
      Integrable (fun ω ↦ ((reznickFactorMatrix *ᵥ V ω) j) ^ 4) P := fun j ↦ by
    have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ x ^ 4)
        (P.map fun ω ↦ (reznickFactorMatrix *ᵥ V ω) j) :=
      (continuous_pow 4).aestronglyMeasurable
    change Integrable ((fun x : ℝ ↦ x ^ 4) ∘ fun ω ↦ (reznickFactorMatrix *ᵥ V ω) j) P
    rw [← integrable_map_measure hmeas (hAV j).aemeasurable, (hAV j).map_eq]
    have hU : pdf.IsUniform (id : ℝ → ℝ) (Set.Icc (-Real.sqrt 3) (Real.sqrt 3))
        stdUniformMeasure :=
      (isUniform_Icc_iff_hasLaw_uniformMeasure _ _).mpr HasLaw.id
    have h4 := hU.memLp_of_Icc (by linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]) 4
    have h4' : Integrable (fun x : ℝ ↦ ‖x‖ ^ (4 : ℝ)) stdUniformMeasure :=
      h4.integrable_norm_rpow (by norm_num) (by norm_num)
    refine h4'.congr (.of_forall fun x ↦ ?_)
    dsimp only
    rw [Real.norm_eq_abs]
    calc |x| ^ (4 : ℝ) = |x| ^ (4 : ℕ) := by norm_cast
      _ = (|x| ^ 2) ^ 2 := by ring
      _ = (x ^ 2) ^ 2 := by rw [sq_abs]
      _ = x ^ 4 := by ring
  have hSLp : MemLp S 2 P := by
    have h1 : ∀ s : Fin 4, MemLp (fun ω ↦ (V ω s) ^ 2) 2 P := by
      intro s
      have hpow4 : Integrable (fun ω ↦ ((V ω s) ^ 2) ^ 2) P := by
        have hcub_int : Integrable
            (fun ω ↦ ∑ j : Fin 11, reznickWeights j * ((reznickFactorMatrix *ᵥ V ω) j) ^ 4) P :=
          integrable_finsetSum Finset.univ fun j _ ↦ (hrow_int j).const_mul (reznickWeights j)
        have h_eq : (fun ω ↦ ∑ j : Fin 11,
              reznickWeights j * ((reznickFactorMatrix *ᵥ V ω) j) ^ 4) =
            fun ω ↦ (1 / 8 : ℝ) * (S ω) ^ 2 := by
          ext ω
          simpa only [S, Matrix.mulVec, reznickFactorMatrix_apply] using
            reznick_cubature_identity (V ω)
        rw [h_eq, integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (by norm_num))] at hcub_int
        refine hcub_int.mono' (((hVLp s).aestronglyMeasurable.pow 2).pow 2) (.of_forall fun ω ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (sq_nonneg _) 2)]
        have hle : (V ω s) ^ 2 ≤ S ω :=
          Finset.single_le_sum (fun i _ ↦ sq_nonneg (V ω i)) (Finset.mem_univ s)
        have hsq_le : ((V ω s) ^ 2) ^ 2 ≤ (S ω) ^ 2 :=
          pow_le_pow_left₀ (sq_nonneg _) hle 2
        linarith [show ((V ω s) ^ 2) ^ 2 = (V ω s) ^ 4 by ring]
      exact (memLp_two_iff_integrable_sq ((hVLp s).aestronglyMeasurable.pow 2)).mpr hpow4
    exact memLp_finsetSum Finset.univ fun s _ ↦ h1 s
  have hS_mean : ∫ ω, S ω ∂P = 4 := by
    have hInt : ∀ s : Fin 4, Integrable (fun ω ↦ (V ω s) ^ 2) P :=
      fun s ↦ (hSLp.integrable one_le_two).mono' ((hVLp s).aestronglyMeasurable.pow 2)
        (.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          exact Finset.single_le_sum (fun i _ ↦ sq_nonneg (V ω i)) (Finset.mem_univ s))
    simp only [S]
    rw [integral_finsetSum Finset.univ fun s _ ↦ hInt s]
    have hterm : ∀ s : Fin 4, ∫ ω, (V ω s) ^ 2 ∂P = 1 := fun s ↦ by
      have hsq : (∫ ω, (V ω s) ^ 2 ∂P) = ∫ ω, V ω s * V ω s ∂P :=
        integral_congr_ae (.of_forall fun ω ↦ sq _)
      rw [hsq, hVCov s s, Matrix.one_apply_eq]
    simp_rw [hterm]
    norm_num
  have hS_fourth : ∫ ω, (S ω) ^ 2 ∂P = 72 / 5 := by
    have hrow : ∀ j : Fin 11,
        ∫ ω, ((reznickFactorMatrix *ᵥ V ω) j) ^ 4 ∂P = 9 / 5 := fun j ↦ by
      have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ x ^ 4)
          (P.map fun ω ↦ (reznickFactorMatrix *ᵥ V ω) j) :=
        (continuous_pow 4).aestronglyMeasurable
      rw [← integral_map (hAV j).aemeasurable hmeas, (hAV j).map_eq,
        integral_pow_four_stdUniformMeasure]
    have hsum : ∫ ω, ∑ j : Fin 11,
        reznickWeights j * ((reznickFactorMatrix *ᵥ V ω) j) ^ 4 ∂P = 9 / 5 := by
      rw [integral_finsetSum Finset.univ fun j _ ↦ (hrow_int j).const_mul (reznickWeights j)]
      simp_rw [integral_const_mul, hrow, ← Finset.sum_mul, sum_reznickWeights, one_mul]
    have h_eq : (fun ω ↦ ∑ j : Fin 11,
          reznickWeights j * ((reznickFactorMatrix *ᵥ V ω) j) ^ 4) =
        fun ω ↦ (1 / 8 : ℝ) * (S ω) ^ 2 := by
      ext ω
      simpa only [S, Matrix.mulVec, reznickFactorMatrix_apply] using
        reznick_cubature_identity (V ω)
    rw [h_eq, integral_const_mul] at hsum
    linarith
  have hjensen : (∫ ω, S ω ∂P) ^ 2 ≤ ∫ ω, (S ω) ^ 2 ∂P := by
    have hvar : 0 ≤ Var[S; P] := variance_nonneg S P
    rw [variance_eq_sub hSLp] at hvar
    have hsq : (∫ ω, (S ^ 2) ω ∂P) = ∫ ω, (S ω) ^ 2 ∂P := rfl
    rw [hsq] at hvar
    linarith
  rw [hS_mean, hS_fourth] at hjensen
  norm_num at hjensen

/-- **Theorem 3.1**: For every `d ≥ 11`, the set of `d × d` Spearman rank
correlation matrices is strictly smaller than the elliptope `Matrix.elliptope d`. -/
theorem spearmanMatrices_ne_elliptope_of_le_eleven {d : ℕ} (hd : 11 ≤ d) :
    ProbabilityTheory.spearmanMatrices d ≠ Matrix.elliptope d := by
  have hnot : reznickCounterexampleMatrix ∉ corrMatricesOfMarginal 11 stdUniformMeasure := by
    rw [← spearmanMatrices_eq_corrMatricesOfMarginal]
    exact reznickCounterexampleMatrix_notMem_spearmanMatrices
  rw [spearmanMatrices_eq_corrMatricesOfMarginal]
  obtain ⟨R, hR_ell, hR_notMem⟩ := exists_mem_elliptope_diff_corrMatricesOfMarginal_of_le hd
    ⟨reznickCounterexampleMatrix_mem_elliptope, hnot⟩
  intro heq
  exact hR_notMem (heq ▸ hR_ell)

end UniformIncompatibility

end Papers.arxiv_2609_14610

end
