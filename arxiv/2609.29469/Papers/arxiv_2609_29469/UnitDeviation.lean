module

/- Source paper attribution (adapted work):
   Title: A geometric proof of Peck's theorem
   Authors: Kavita Dhanda, Josh Flynn, Alan Haynes
   Source: https://arxiv.org/abs/2609.29469 (arXiv:2609.29469, 2026-09-24, math.NT)
   Copyright: Copyright (c) 2026 Kavita Dhanda, Josh Flynn, Alan Haynes
   License: Creative Commons Attribution 4.0 International (CC BY 4.0)
   License URL: https://creativecommons.org/licenses/by/4.0/
   Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
   Disclaimer of warranties: Provided as-is without warranties per Section 5 of CC BY 4.0.
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
   Non-endorsement: Prepared without endorsement by the original authors or arXiv. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2609_29469.ErrorMap
public import Papers.arxiv_2609_29469.Multiplier

/-!
# Unit Deviation Vector, Error Matrix, and Multiplication-Matrix Splitting

This module formalizes the normalized conjugate deviation vector `ε(u) ∈ V_ℝ` with entries
`ε_k(u) = u^{1/d} σ_k(u) - 1`, the block-diagonal error matrix `E = unitDeviationMatrix hdim ξ`
satisfying `‖E x‖ ≤ 2 ‖ξ‖ ‖x‖`, the Section 3 multiplication-matrix decomposition
`M_u = diag(u, u^{-1/d} I_d) + u^{-1/d} E`, and the splitting of `R M_u σ(α₁*)` from Section 3 of
Dhanda, Flynn, and Haynes, *A geometric proof of Peck's theorem* (`arXiv:2609.29469`).

## Main declarations

* `Papers.arxiv_2609_29469.unitDeviation`,
  `Papers.arxiv_2609_29469.sigmaConj_eq_rpow_mul_one_add_unitDeviation`: the normalized
  unit deviation `ε_k = u^{1/d} σ_k(u) - 1` and its recovery of `σ_k(u)`.
* `Papers.arxiv_2609_29469.unitDeviationMatrix`,
  `Papers.arxiv_2609_29469.norm_unitDeviationMatrix_mulVec_le`: the `(d + 1) × (d + 1)` real
  error matrix `E` and its operator norm bound `‖E x‖ ≤ 2 ‖ξ‖ ‖x‖`.
* `Papers.arxiv_2609_29469.mulMatrix_eq_diag_add_smul_unitDeviationMatrix`,
  `Papers.arxiv_2609_29469.rectifyingFrame_mulVec_mulMatrix_dualBasis_one_split`: matrix
  decomposition `M_u = diag(u, u^{-1/d} I_d) + u^{-1/d} E` and Section 3 splitting of
  `R M_u σ(α₁*)`.

## Source correspondence

* Section 3, `M_u` split and error matrix `E` (lines 288–299): `unitDeviation`,
  `unitDeviationMatrix`, `norm_unitDeviationMatrix_mulVec_le`,
  `mulMatrix_eq_diag_add_smul_unitDeviationMatrix`,
  `rectifyingFrame_mulVec_mulMatrix_dualBasis_one_split`.

## Formalization Notes

None.
-/

public section

open Matrix Module NumberField NumberField.InfinitePlace

namespace Papers.arxiv_2609_29469

private lemma fin_two_cases_unitDev (b : Fin 2) : b = 0 ∨ b = 1 := by
  fin_cases b <;> simp

section UnitDeviation

variable {d : ℕ} {K : IntermediateField ℚ ℝ} [NumberField K]
variable (hdim : Module.finrank ℚ K = d + 1)

/-- Normalized conjugate deviation vector `ε(u) ∈ V_ℝ` with entries
`ε_k(u) = u^{1/d} σ_k(u) - 1` for a unit `u ∈ Z_Λˣ`. -/
noncomputable def unitDeviation {Λ : Submodule ℤ K} (u : (multiplierRing Λ)ˣ) :
    conjugateSpace hdim where
  val k := ((((u : K) : ℝ) ^ ((1 : ℝ) / d) : ℝ) : ℂ) * sigmaConj hdim k (u : K) - 1
  property := by
    refine ⟨fun k ↦ ?_, fun j ↦ ?_⟩
    · dsimp only
      rw [sigmaConj_real_apply]
      simp only [Complex.sub_im, Complex.one_im, sub_zero]
      rw [← Complex.ofReal_mul, Complex.ofReal_im]
    · dsimp only
      rw [sigmaConj_conj]
      change ((((u : K) : ℝ) ^ ((1 : ℝ) / d) : ℝ) : ℂ) *
            star (sigmaConj hdim (complexPosIdx hdim j) (u : K)) - 1 =
          star (((((u : K) : ℝ) ^ ((1 : ℝ) / d) : ℝ) : ℂ) *
            sigmaConj hdim (complexPosIdx hdim j) (u : K) - 1)
      simp

/-- Definitional unfolding of `unitDeviation`. -/
theorem unitDeviation_def {Λ : Submodule ℤ K} (u : (multiplierRing Λ)ˣ) :
    (unitDeviation hdim u : Fin d → ℂ) =
      fun k ↦ ((((u : K) : ℝ) ^ ((1 : ℝ) / d) : ℝ) : ℂ) * sigmaConj hdim k (u : K) - 1 := by
  rw [unitDeviation]

@[simp, grind =]
theorem coe_unitDeviation_apply {Λ : Submodule ℤ K} (u : (multiplierRing Λ)ˣ) (k : Fin d) :
    (unitDeviation hdim u : Fin d → ℂ) k =
      ((((u : K) : ℝ) ^ ((1 : ℝ) / d) : ℝ) : ℂ) * sigmaConj hdim k (u : K) - 1 := by
  rw [unitDeviation]

/-- Recovery of `σ_k(u)` from `unitDeviation`: `σ_k(u) = u^{-1/d} (1 + ε_k(u))` for `u > 0`. -/
theorem sigmaConj_eq_rpow_mul_one_add_unitDeviation {Λ : Submodule ℤ K}
    (u : (multiplierRing Λ)ˣ) (hu : (0 : ℝ) < (u : K)) (k : Fin d) :
    sigmaConj hdim k (u : K) =
      ((((u : K) : ℝ) ^ (-(1 : ℝ) / d) : ℝ) : ℂ) *
        (1 + (unitDeviation hdim u : Fin d → ℂ) k) := by
  have h1 : 1 + (unitDeviation hdim u : Fin d → ℂ) k =
      ((((u : K) : ℝ) ^ ((1 : ℝ) / d) : ℝ) : ℂ) * sigmaConj hdim k (u : K) := by
    simp [coe_unitDeviation_apply]
  have hrpow : (((u : K) : ℝ) ^ (-(1 : ℝ) / d)) * (((u : K) : ℝ) ^ ((1 : ℝ) / d)) = 1 := by
    rw [← Real.rpow_add hu, neg_div, neg_add_cancel, Real.rpow_zero]
  have hc : ((((u : K) : ℝ) ^ (-(1 : ℝ) / d) : ℝ) : ℂ) *
      ((((u : K) : ℝ) ^ ((1 : ℝ) / d) : ℝ) : ℂ) = 1 := by
    exact_mod_cast hrpow
  calc sigmaConj hdim k (u : K)
      = 1 * sigmaConj hdim k (u : K) := (one_mul _).symm
    _ = (((((u : K) : ℝ) ^ (-(1 : ℝ) / d) : ℝ) : ℂ) *
          ((((u : K) : ℝ) ^ ((1 : ℝ) / d) : ℝ) : ℂ)) * sigmaConj hdim k (u : K) := by rw [hc]
    _ = ((((u : K) : ℝ) ^ (-(1 : ℝ) / d) : ℝ) : ℂ) *
          (((((u : K) : ℝ) ^ ((1 : ℝ) / d) : ℝ) : ℂ) * sigmaConj hdim k (u : K)) :=
        mul_assoc _ _ _
    _ = ((((u : K) : ℝ) ^ (-(1 : ℝ) / d) : ℝ) : ℂ) *
          (1 + (unitDeviation hdim u : Fin d → ℂ) k) := by rw [h1]

private noncomputable def mulPointwiseConj (ξ : conjugateSpace hdim) :
    conjugateSpace hdim →ₗ[ℝ] conjugateSpace hdim where
  toFun η :=
    ⟨fun k ↦ (ξ : Fin d → ℂ) k * (η : Fin d → ℂ) k, mul_mem_conjugateSpace hdim ξ.2 η.2⟩
  map_add' η₁ η₂ := by ext k; simp [mul_add]
  map_smul' c η := by ext k; simp [Complex.real_smul]; ring

private noncomputable def unitDeviationLinearMap (ξ : conjugateSpace hdim) :
    (Fin (d + 1) → ℝ) →ₗ[ℝ] (Fin (d + 1) → ℝ) where
  toFun v :=
    Fin.cons 0
      (coordRealEquiv hdim (mulPointwiseConj hdim ξ ((coordRealEquiv hdim).symm (Fin.tail v))))
  map_add' v₁ v₂ := by
    have htail : Fin.tail (v₁ + v₂) = Fin.tail v₁ + Fin.tail v₂ := rfl
    rw [htail, map_add, map_add, map_add]
    ext j
    refine Fin.cases (by simp) (fun i ↦ by simp) j
  map_smul' c v := by
    have htail : Fin.tail (c • v) = c • Fin.tail v := rfl
    rw [htail, map_smul, map_smul, map_smul]
    ext j
    refine Fin.cases (by simp) (fun i ↦ by simp) j

/-- The `(d + 1) × (d + 1)` real block-diagonal error matrix `E` associated with
`ξ ∈ conjugateSpace hdim`, having `0` in row/column `0`, `ξ_k` at real places, and `2 × 2` real
multiplication blocks for `ξ_{r+j}` at complex places. -/
noncomputable def unitDeviationMatrix (ξ : conjugateSpace hdim) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  LinearMap.toMatrix' (unitDeviationLinearMap hdim ξ)

/-- Action of `unitDeviationMatrix hdim ξ` on a vector `v : Fin (d + 1) → ℝ`. -/
theorem unitDeviationMatrix_mulVec (ξ : conjugateSpace hdim) (v : Fin (d + 1) → ℝ) :
    unitDeviationMatrix hdim ξ *ᵥ v =
      Fin.cons 0
        (coordRealEquiv hdim
          ⟨fun k ↦ (ξ : Fin d → ℂ) k * ((coordRealEquiv hdim).symm (Fin.tail v) : Fin d → ℂ) k,
            mul_mem_conjugateSpace hdim ξ.2 ((coordRealEquiv hdim).symm (Fin.tail v)).2⟩) := by
  rw [unitDeviationMatrix, LinearMap.toMatrix'_mulVec]
  rfl

@[simp]
theorem unitDeviationMatrix_mulVec_zero (ξ : conjugateSpace hdim) (v : Fin (d + 1) → ℝ) :
    (unitDeviationMatrix hdim ξ *ᵥ v) 0 = 0 := by
  rw [unitDeviationMatrix_mulVec, Fin.cons_zero]

@[simp]
theorem unitDeviationMatrix_mulVec_real (ξ : conjugateSpace hdim) (v : Fin (d + 1) → ℝ)
    (k : Fin (nrRealPlaces K - 1)) :
    (unitDeviationMatrix hdim ξ *ᵥ v) (realIdx hdim k).succ =
      ((ξ : Fin d → ℂ) (realIdx hdim k)).re * v (realIdx hdim k).succ := by
  rw [unitDeviationMatrix_mulVec, Fin.cons_succ, coordRealEquiv_apply_real]
  dsimp
  rw [coordRealEquiv_symm_apply_real, Complex.mul_re, ξ.2.1 k, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero]
  rfl

@[simp]
theorem unitDeviationMatrix_mulVec_complex_re (ξ : conjugateSpace hdim) (v : Fin (d + 1) → ℝ)
    (j : Fin (nrComplexPlaces K)) :
    (unitDeviationMatrix hdim ξ *ᵥ v) (complexReIdx hdim j).succ =
      ((ξ : Fin d → ℂ) (complexPosIdx hdim j)).re * v (complexReIdx hdim j).succ -
        ((ξ : Fin d → ℂ) (complexPosIdx hdim j)).im * v (complexImIdx hdim j).succ := by
  rw [unitDeviationMatrix_mulVec, Fin.cons_succ, coordRealEquiv_apply_complex_re]
  dsimp
  rw [coordRealEquiv_symm_apply_complexPos, Complex.mul_re]
  rfl

@[simp]
theorem unitDeviationMatrix_mulVec_complex_im (ξ : conjugateSpace hdim) (v : Fin (d + 1) → ℝ)
    (j : Fin (nrComplexPlaces K)) :
    (unitDeviationMatrix hdim ξ *ᵥ v) (complexImIdx hdim j).succ =
      ((ξ : Fin d → ℂ) (complexPosIdx hdim j)).re * v (complexImIdx hdim j).succ +
        ((ξ : Fin d → ℂ) (complexPosIdx hdim j)).im * v (complexReIdx hdim j).succ := by
  rw [unitDeviationMatrix_mulVec, Fin.cons_succ, coordRealEquiv_apply_complex_im]
  dsimp
  rw [coordRealEquiv_symm_apply_complexPos, Complex.mul_im]
  change ((ξ : Fin d → ℂ) (complexPosIdx hdim j)).re * v (complexImIdx hdim j).succ +
      ((ξ : Fin d → ℂ) (complexPosIdx hdim j)).im * v (complexReIdx hdim j).succ =
    ((ξ : Fin d → ℂ) (complexPosIdx hdim j)).re * v (complexImIdx hdim j).succ +
      ((ξ : Fin d → ℂ) (complexPosIdx hdim j)).im * v (complexReIdx hdim j).succ
  rfl

private lemma entry_eq_mulVec {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (i : Fin m)
    (j : Fin n) :
    M i j = (M *ᵥ Pi.single j 1) i :=
  (congrFun (Matrix.mulVec_single_one M j) i).symm

theorem unitDeviationMatrix_zero_row (ξ : conjugateSpace hdim) (c : Fin (d + 1)) :
    unitDeviationMatrix hdim ξ 0 c = 0 := by
  rw [entry_eq_mulVec (unitDeviationMatrix hdim ξ), unitDeviationMatrix_mulVec_zero]

theorem unitDeviationMatrix_col_zero (ξ : conjugateSpace hdim) (i : Fin (d + 1)) :
    unitDeviationMatrix hdim ξ i 0 = 0 := by
  rw [entry_eq_mulVec (unitDeviationMatrix hdim ξ)]
  obtain ⟨w, rfl⟩ := (mixedIndexEquiv hdim).surjective i
  rcases w with ⟨⟩ | k | ⟨j, b⟩
  · rw [mixedIndexEquiv_inl, unitDeviationMatrix_mulVec_zero]
  · rw [mixedIndexEquiv_inr, tailIndexEquiv_inl, unitDeviationMatrix_mulVec_real,
      Pi.single_eq_of_ne (Fin.succ_ne_zero _), mul_zero]
  · rcases fin_two_cases_unitDev b with rfl | rfl
    · rw [mixedIndexEquiv_inr, tailIndexEquiv_inr_zero, unitDeviationMatrix_mulVec_complex_re,
        Pi.single_eq_of_ne (Fin.succ_ne_zero _), Pi.single_eq_of_ne (Fin.succ_ne_zero _),
        mul_zero, mul_zero, sub_zero]
    · rw [mixedIndexEquiv_inr, tailIndexEquiv_inr_one, unitDeviationMatrix_mulVec_complex_im,
        Pi.single_eq_of_ne (Fin.succ_ne_zero _), Pi.single_eq_of_ne (Fin.succ_ne_zero _),
        mul_zero, mul_zero, add_zero]

theorem unitDeviationMatrix_row_real (ξ : conjugateSpace hdim) (k : Fin (nrRealPlaces K - 1))
    (c : Fin (d + 1)) :
    unitDeviationMatrix hdim ξ (realIdx hdim k).succ c =
      if c = (realIdx hdim k).succ then ((ξ : Fin d → ℂ) (realIdx hdim k)).re else 0 := by
  rw [entry_eq_mulVec (unitDeviationMatrix hdim ξ), unitDeviationMatrix_mulVec_real]
  simp [Pi.single_apply, eq_comm]

theorem unitDeviationMatrix_row_complexRe (ξ : conjugateSpace hdim) (j : Fin (nrComplexPlaces K))
    (c : Fin (d + 1)) :
    unitDeviationMatrix hdim ξ (complexReIdx hdim j).succ c =
      if c = (complexReIdx hdim j).succ then ((ξ : Fin d → ℂ) (complexPosIdx hdim j)).re
      else if c = (complexImIdx hdim j).succ then -((ξ : Fin d → ℂ) (complexPosIdx hdim j)).im
      else 0 := by
  rw [entry_eq_mulVec (unitDeviationMatrix hdim ξ), unitDeviationMatrix_mulVec_complex_re]
  have hne : (complexReIdx hdim j).succ ≠ (complexImIdx hdim j).succ := by
    simp [Fin.succ_inj, complexReIdx_ne_complexImIdx]
  by_cases h1 : c = (complexReIdx hdim j).succ
  · subst h1; simp [hne]
  · by_cases h2 : c = (complexImIdx hdim j).succ
    · subst h2; simp [hne.symm]
    · simp [h1, h2, Ne.symm h1, Ne.symm h2]

theorem unitDeviationMatrix_row_complexIm (ξ : conjugateSpace hdim) (j : Fin (nrComplexPlaces K))
    (c : Fin (d + 1)) :
    unitDeviationMatrix hdim ξ (complexImIdx hdim j).succ c =
      if c = (complexReIdx hdim j).succ then ((ξ : Fin d → ℂ) (complexPosIdx hdim j)).im
      else if c = (complexImIdx hdim j).succ then ((ξ : Fin d → ℂ) (complexPosIdx hdim j)).re
      else 0 := by
  rw [entry_eq_mulVec (unitDeviationMatrix hdim ξ), unitDeviationMatrix_mulVec_complex_im]
  have hne : (complexReIdx hdim j).succ ≠ (complexImIdx hdim j).succ := by
    simp [Fin.succ_inj, complexReIdx_ne_complexImIdx]
  by_cases h1 : c = (complexReIdx hdim j).succ
  · subst h1; simp [hne]
  · by_cases h2 : c = (complexImIdx hdim j).succ
    · subst h2; simp [hne.symm]
    · simp [h1, h2, Ne.symm h1, Ne.symm h2]

/-- Norm bound for the error matrix `E`: `‖E x‖ ≤ 2 ‖ξ‖ ‖x‖` for every `x : Fin (d + 1) → ℝ`. -/
theorem norm_unitDeviationMatrix_mulVec_le (ξ : conjugateSpace hdim) (x : Fin (d + 1) → ℝ) :
    ‖unitDeviationMatrix hdim ξ *ᵥ x‖ ≤ 2 * ‖(ξ : Fin d → ℂ)‖ * ‖x‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
  obtain ⟨w, rfl⟩ := (mixedIndexEquiv hdim).surjective i
  rcases w with ⟨⟩ | k | ⟨j, b⟩
  · rw [mixedIndexEquiv_inl, unitDeviationMatrix_mulVec_zero, norm_zero]
    positivity
  · rw [mixedIndexEquiv_inr, tailIndexEquiv_inl, unitDeviationMatrix_mulVec_real, Real.norm_eq_abs,
      abs_mul]
    have hre : |((ξ : Fin d → ℂ) (realIdx hdim k)).re| ≤ ‖(ξ : Fin d → ℂ)‖ :=
      (Complex.abs_re_le_norm _).trans (norm_le_pi_norm (ξ : Fin d → ℂ) _)
    have hx : |x (realIdx hdim k).succ| ≤ ‖x‖ := by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm x (realIdx hdim k).succ
    calc |((ξ : Fin d → ℂ) (realIdx hdim k)).re| * |x (realIdx hdim k).succ|
        ≤ ‖(ξ : Fin d → ℂ)‖ * ‖x‖ := mul_le_mul hre hx (abs_nonneg _) (norm_nonneg _)
      _ ≤ 2 * ‖(ξ : Fin d → ℂ)‖ * ‖x‖ := by
        nlinarith [norm_nonneg (ξ : Fin d → ℂ), norm_nonneg x]
  · have hre : |((ξ : Fin d → ℂ) (complexPosIdx hdim j)).re| ≤ ‖(ξ : Fin d → ℂ)‖ :=
      (Complex.abs_re_le_norm _).trans (norm_le_pi_norm (ξ : Fin d → ℂ) _)
    have him : |((ξ : Fin d → ℂ) (complexPosIdx hdim j)).im| ≤ ‖(ξ : Fin d → ℂ)‖ :=
      (Complex.abs_im_le_norm _).trans (norm_le_pi_norm (ξ : Fin d → ℂ) _)
    have hx1 : |x (complexReIdx hdim j).succ| ≤ ‖x‖ := by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm x (complexReIdx hdim j).succ
    have hx2 : |x (complexImIdx hdim j).succ| ≤ ‖x‖ := by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm x (complexImIdx hdim j).succ
    rcases fin_two_cases_unitDev b with rfl | rfl
    · rw [mixedIndexEquiv_inr, tailIndexEquiv_inr_zero, unitDeviationMatrix_mulVec_complex_re,
        Real.norm_eq_abs]
      calc |((ξ : Fin d → ℂ) (complexPosIdx hdim j)).re * x (complexReIdx hdim j).succ -
            ((ξ : Fin d → ℂ) (complexPosIdx hdim j)).im * x (complexImIdx hdim j).succ|
          ≤ |((ξ : Fin d → ℂ) (complexPosIdx hdim j)).re * x (complexReIdx hdim j).succ| +
            |((ξ : Fin d → ℂ) (complexPosIdx hdim j)).im * x (complexImIdx hdim j).succ| :=
          abs_sub _ _
        _ = |((ξ : Fin d → ℂ) (complexPosIdx hdim j)).re| * |x (complexReIdx hdim j).succ| +
            |((ξ : Fin d → ℂ) (complexPosIdx hdim j)).im| * |x (complexImIdx hdim j).succ| := by
          simp_rw [abs_mul]
        _ ≤ ‖(ξ : Fin d → ℂ)‖ * ‖x‖ + ‖(ξ : Fin d → ℂ)‖ * ‖x‖ :=
          add_le_add (mul_le_mul hre hx1 (abs_nonneg _) (norm_nonneg _))
            (mul_le_mul him hx2 (abs_nonneg _) (norm_nonneg _))
        _ = 2 * ‖(ξ : Fin d → ℂ)‖ * ‖x‖ := by ring
    · rw [mixedIndexEquiv_inr, tailIndexEquiv_inr_one, unitDeviationMatrix_mulVec_complex_im,
        Real.norm_eq_abs]
      calc |((ξ : Fin d → ℂ) (complexPosIdx hdim j)).re * x (complexImIdx hdim j).succ +
            ((ξ : Fin d → ℂ) (complexPosIdx hdim j)).im * x (complexReIdx hdim j).succ|
          ≤ |((ξ : Fin d → ℂ) (complexPosIdx hdim j)).re * x (complexImIdx hdim j).succ| +
            |((ξ : Fin d → ℂ) (complexPosIdx hdim j)).im * x (complexReIdx hdim j).succ| :=
          abs_add_le _ _
        _ = |((ξ : Fin d → ℂ) (complexPosIdx hdim j)).re| * |x (complexImIdx hdim j).succ| +
            |((ξ : Fin d → ℂ) (complexPosIdx hdim j)).im| * |x (complexReIdx hdim j).succ| := by
          simp_rw [abs_mul]
        _ ≤ ‖(ξ : Fin d → ℂ)‖ * ‖x‖ + ‖(ξ : Fin d → ℂ)‖ * ‖x‖ :=
          add_le_add (mul_le_mul hre hx2 (abs_nonneg _) (norm_nonneg _))
            (mul_le_mul him hx1 (abs_nonneg _) (norm_nonneg _))
        _ = 2 * ‖(ξ : Fin d → ℂ)‖ * ‖x‖ := by ring

open NumberField.mixedEmbedding in
/-- **Section 3 matrix decomposition**: for a positive unit `u ∈ Z_Λˣ` (`u > 0`),
`M_u = diag(u, u^{-1/d}, ..., u^{-1/d}) + u^{-1/d} E` with
`E = unitDeviationMatrix hdim (unitDeviation hdim u)`. -/
theorem mulMatrix_eq_diag_add_smul_unitDeviationMatrix {Λ : Submodule ℤ K}
    (u : (multiplierRing Λ)ˣ) (hu : (0 : ℝ) < (u : K)) :
    mulMatrix hdim (u : K) =
      Matrix.diagonal
          (Fin.cons ((u : K) : ℝ) (fun _ : Fin d ↦ ((u : K) : ℝ) ^ (-(1 : ℝ) / d))) +
        (((u : K) : ℝ) ^ (-(1 : ℝ) / d)) • unitDeviationMatrix hdim (unitDeviation hdim u) := by
  let rpow : ℝ := ((u : K) : ℝ) ^ (-(1 : ℝ) / d)
  let D : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
    Matrix.diagonal (Fin.cons ((u : K) : ℝ) (fun _ : Fin d ↦ rpow))
  let E : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
    unitDeviationMatrix hdim (unitDeviation hdim u)
  have hmulVec : ∀ v : Fin (d + 1) → ℝ, mulMatrix hdim (u : K) *ᵥ v = (D + rpow • E) *ᵥ v := by
    intro v
    ext i
    rw [mulMatrix_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Matrix.mulVec_diagonal]
    obtain ⟨w, rfl⟩ := (mixedIndexEquiv hdim).surjective i
    rcases w with ⟨⟩ | k | ⟨j, b⟩
    · rw [mixedIndexEquiv_inl, mixedToRealEquiv_apply_zero, Prod.fst_mul, Pi.mul_apply,
        mixedEmbedding_apply_isReal, embedding_of_isReal_realPlace,
        mixedToRealEquiv_symm_apply_realPlace, Fin.cons_zero, unitDeviationMatrix_mulVec_zero,
        mul_zero, add_zero]
    · rw [mixedIndexEquiv_inr, tailIndexEquiv_inl, mixedToRealEquiv_apply_real, Prod.fst_mul,
        Pi.mul_apply, mixedEmbedding_apply_isReal, mixedToRealEquiv_symm_apply_otherReal,
        Fin.cons_succ, unitDeviationMatrix_mulVec_real]
      have hre_emb : embedding_of_isReal (otherRealEquiv K k).2.1 (u : K) =
          (sigmaConj hdim (realIdx hdim k) (u : K)).re := by
        rw [sigmaConj_real]
        exact (congrArg Complex.re
          (embedding_of_isReal_apply (otherRealEquiv K k).2.1 (u : K))).symm
      have hre_sig : (sigmaConj hdim (realIdx hdim k) (u : K)).re =
          rpow * (1 + ((unitDeviation hdim u : Fin d → ℂ) (realIdx hdim k)).re) := by
        rw [sigmaConj_eq_rpow_mul_one_add_unitDeviation hdim u hu (realIdx hdim k)]
        simp [rpow]
      rw [hre_emb, hre_sig]
      ring
    · have hsig_re : (sigmaConj hdim (complexPosIdx hdim j) (u : K)).re =
          rpow * (1 + ((unitDeviation hdim u : Fin d → ℂ) (complexPosIdx hdim j)).re) := by
        rw [sigmaConj_eq_rpow_mul_one_add_unitDeviation hdim u hu (complexPosIdx hdim j)]
        simp [rpow]
      have hsig_im : (sigmaConj hdim (complexPosIdx hdim j) (u : K)).im =
          rpow * ((unitDeviation hdim u : Fin d → ℂ) (complexPosIdx hdim j)).im := by
        rw [sigmaConj_eq_rpow_mul_one_add_unitDeviation hdim u hu (complexPosIdx hdim j)]
        simp [rpow]
      rcases fin_two_cases_unitDev b with rfl | rfl
      · rw [mixedIndexEquiv_inr, tailIndexEquiv_inr_zero, mixedToRealEquiv_apply_complex_re,
          Prod.snd_mul, Pi.mul_apply, Complex.mul_re, mixedEmbedding_apply_isComplex,
          ← sigmaConj_complex_pos hdim j, mixedToRealEquiv_symm_apply_complex_re,
          mixedToRealEquiv_symm_apply_complex_im, Fin.cons_succ,
          unitDeviationMatrix_mulVec_complex_re, hsig_re, hsig_im]
        ring
      · rw [mixedIndexEquiv_inr, tailIndexEquiv_inr_one, mixedToRealEquiv_apply_complex_im,
          Prod.snd_mul, Pi.mul_apply, Complex.mul_im, mixedEmbedding_apply_isComplex,
          ← sigmaConj_complex_pos hdim j, mixedToRealEquiv_symm_apply_complex_re,
          mixedToRealEquiv_symm_apply_complex_im, Fin.cons_succ,
          unitDeviationMatrix_mulVec_complex_im, hsig_re, hsig_im]
        ring
  ext i c
  rw [entry_eq_mulVec (mulMatrix hdim (u : K)), entry_eq_mulVec (D + rpow • E), hmulVec]

/-- **Section 3 error decomposition**: writing `α₁* = b.traceDual 1`,
`R M_u σ(α₁*) = (α₁* (u - u^{-1/d}), u^{-1/d} e₁)^t + u^{-1/d} R E σ(α₁*)`, and the tail of
`R E σ(α₁*)` equals `errorMap hdim b hd (unitDeviation hdim u)`. -/
theorem rectifyingFrame_mulVec_mulMatrix_dualBasis_one_split
    (b : Module.Basis (Fin (d + 1)) ℚ K) (hb0 : b 0 = 1) (hd : 0 < d)
    {Λ : Submodule ℤ K} (u : (multiplierRing Λ)ˣ) (hu : (0 : ℝ) < (u : K)) :
    let α₁star : K := b.traceDual (⟨0, hd⟩ : Fin d).succ
    let rpow : ℝ := ((u : K) : ℝ) ^ (-(1 : ℝ) / d)
    let E : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := unitDeviationMatrix hdim (unitDeviation hdim u)
    rectifyingFrame hdim b *ᵥ (mulMatrix hdim (u : K) *ᵥ minkowskiEmb hdim α₁star) =
      Fin.cons ((α₁star : ℝ) * (((u : K) : ℝ) - rpow))
          (rpow • Pi.single (⟨0, hd⟩ : Fin d) 1) +
        rpow • (rectifyingFrame hdim b *ᵥ (E *ᵥ minkowskiEmb hdim α₁star)) ∧
      Fin.tail (rectifyingFrame hdim b *ᵥ (E *ᵥ minkowskiEmb hdim α₁star)) =
        errorMap hdim b hd (unitDeviation hdim u) := by
  intro α₁star rpow E
  let D : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
    Matrix.diagonal (Fin.cons ((u : K) : ℝ) (fun _ : Fin d ↦ rpow))
  have hdiag : D *ᵥ minkowskiEmb hdim α₁star =
      ((α₁star : ℝ) * (((u : K) : ℝ) - rpow)) • (Pi.single 0 1 : Fin (d + 1) → ℝ) +
        rpow • minkowskiEmb hdim α₁star := by
    ext j
    rw [Matrix.mulVec_diagonal]
    refine Fin.cases ?_ (fun i ↦ ?_) j
    · simp only [Fin.cons_zero, minkowskiEmb_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Pi.single_eq_same, mul_one]
      ring
    · simp only [Fin.cons_succ, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Pi.single_eq_of_ne (Fin.succ_ne_zero i), mul_zero, zero_add]
  have hsplit :
      rectifyingFrame hdim b *ᵥ (mulMatrix hdim (u : K) *ᵥ minkowskiEmb hdim α₁star) =
        Fin.cons ((α₁star : ℝ) * (((u : K) : ℝ) - rpow))
            (rpow • Pi.single (⟨0, hd⟩ : Fin d) 1) +
          rpow • (rectifyingFrame hdim b *ᵥ (E *ᵥ minkowskiEmb hdim α₁star)) := by
    rw [mulMatrix_eq_diag_add_smul_unitDeviationMatrix hdim u hu]
    change rectifyingFrame hdim b *ᵥ ((D + rpow • E) *ᵥ minkowskiEmb hdim α₁star) = _
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.mulVec_add, Matrix.mulVec_smul, hdiag,
      Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      rectifyingFrame_mulVec_single_zero hdim hb0,
      rectifyingFrame_mulVec_dualBasis_one hdim b hd]
    congr 1
    ext j
    refine Fin.cases ?_ (fun i ↦ ?_) j
    · simp
    · simp
  have htail :
      Fin.tail (rectifyingFrame hdim b *ᵥ (E *ᵥ minkowskiEmb hdim α₁star)) =
        errorMap hdim b hd (unitDeviation hdim u) := by
    have hcoord_tail :
        (coordRealEquiv hdim).symm (Fin.tail (minkowskiEmb hdim α₁star)) =
          ⟨fun k ↦ sigmaConj hdim k α₁star, sigmaConjTail_mem_conjugateSpace hdim α₁star⟩ := by
      apply (coordRealEquiv hdim).injective
      ext r
      rw [LinearEquiv.apply_symm_apply, coordRealEquiv_sigmaConjTail]
      rfl
    ext i
    change (rectifyingFrame hdim b *ᵥ (E *ᵥ minkowskiEmb hdim α₁star)) i.succ =
      errorMap hdim b hd (unitDeviation hdim u) i
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
      rectifyingFrame_succ_zero hdim hb0 i, zero_mul, zero_add, errorMap_def, Matrix.mulVec,
      dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [rectifyingFrameSub_apply]
    congr 1
    have hEj : (E *ᵥ minkowskiEmb hdim α₁star) j.succ =
        coordRealEquiv hdim
          ⟨fun k ↦ sigmaConj hdim k α₁star * (unitDeviation hdim u : Fin d → ℂ) k,
            mul_mem_conjugateSpace hdim (sigmaConjTail_mem_conjugateSpace hdim α₁star)
              (unitDeviation hdim u).2⟩ j := by
      dsimp [E]
      rw [unitDeviationMatrix_mulVec, Fin.cons_succ, hcoord_tail]
      exact congrFun (congrArg (coordRealEquiv hdim) (by ext k; exact mul_comm _ _)) j
    exact hEj
  exact ⟨hsplit, htail⟩

end UnitDeviation

end Papers.arxiv_2609_29469
