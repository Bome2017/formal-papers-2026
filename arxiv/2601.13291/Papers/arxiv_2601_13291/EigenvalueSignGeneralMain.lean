/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Cabada, Paula Cambeses-Franco,
   "Second order periodic boundary value problems with reflection and piecewise constant
   arguments", arXiv:2601.13291 (v1), https://arxiv.org/abs/2601.13291. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_13291.EigenvalueSignGeneralUnshift
public import Papers.arxiv_2601_13291.GreensHmmZero

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# General-Period Sharp Repaired Theorem `\ref{teoautovalor}`

Assembles the full general-period (`T > 0`) sharp repaired characterization of the positivity
region of the Green's kernel `H_{m, M}` of Problem `(tot1)` in terms of the first positive
shifted Dirichlet eigenvalue `λ₁ > 0` for Cabada–Cambeses-Franco (`arXiv:2601.13291v1`) under
standard Lean axioms:

* **Unit derivative jump for `m = 0`**: `hasGreensUnitJumpAt_greensHmmZeroGeneral`.
* **Invertibility of coupling matrices from Green's kernel existence**:
  `greensMatrix_isUnit_det_of_isGreensKernelTot1` and
  `greensMatrixZero_isUnit_det_of_isGreensKernelTot1`.
* **Endpoint invertibility on a positive branch (`m > 0`)**:
  `greensMatrix_isUnit_det_of_pos_branch`.
* **Full general-`T` sharp repaired Theorem `\ref{teoautovalor}`**: `teoautovalor_general` for all
  `T > 0` and `0 ≤ m < (π / (2 T))²`, together with the `T > 1` non-vacuity witness
  `teoautovalor_general_witness_gt_one`.
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped Interval Matrix

namespace Papers.arxiv_2601_13291

/-! ### Section 1: Unit derivative jump for `greensHmmZeroGeneral` -/

/-- For `T > 0` and invertible `greensMatrixZero T M`, `greensHmmZeroGeneral T M` satisfies the
unit derivative jump condition `HasGreensUnitJumpAt T s₀` at every `s₀ ∈ [0, T]`. -/
theorem hasGreensUnitJumpAt_greensHmmZeroGeneral {T M s₀ : ℝ} (hT : 0 < T)
    (hdet : IsUnit (greensMatrixZero T M).det) (hs₀ : s₀ ∈ Icc (0 : ℝ) T) :
    HasGreensUnitJumpAt T s₀ (greensHmmZeroGeneral T M) := by
  rcases lt_or_eq_of_le hs₀.2 with hs_lt | rfl
  · rw [hasGreensUnitJumpAt_iff_lt hs_lt]
    exact greensHmmZeroGeneral_diag_jump hT hdet s₀
  · rw [hasGreensUnitJumpAt_iff_eq]
    exact greensHmmZeroGeneral_endpoint_jump hT hdet

/-! ### Section 2: Coupling matrix invertibility from Green's kernel existence -/

private lemma integrableOn_cell_lincomb {T : ℝ} (c : ℝ) (w : jumpIndices T → ℝ) :
    IntegrableOn (fun r ↦ c * ∑ j : jumpIndices T, w j * cellInd (j : ℤ) r) (symInterval T) := by
  have hsum : ∀ s : Finset (jumpIndices T),
      IntegrableOn (fun r ↦ ∑ j ∈ s, w j * cellInd (j : ℤ) r) (symInterval T) := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      simp_rw [Finset.sum_cons]
      exact ((integrableOn_cellInd T (a : ℤ)).const_mul (w a)).add ih
  exact (hsum Finset.univ).const_mul c

/-- Existence of a continuous Green's kernel of Problem `(tot1)` in the non-resonant regime
`IsNonResonantSimp T m` forces the coupling matrix `greensMatrix T m M` to be invertible. -/
theorem greensMatrix_isUnit_det_of_isGreensKernelTot1 {T m M : ℝ} (hT : 0 < T)
    (hm : IsNonResonantSimp T m) {H : ℝ → ℝ → ℝ} (hH : IsGreensKernelTot1 T m M H) :
    IsUnit (greensMatrix T m M).det := by
  by_contra hnot
  have hdet0 : (greensMatrix T m M).det = 0 := not_not.mp (isUnit_iff_ne_zero.not.mp hnot)
  obtain ⟨w, hw_ne, hw_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  let σ : ℝ → ℝ := fun r ↦ -M * ∑ j : jumpIndices T, w j * cellInd (j : ℤ) r
  have hσ_int : IntegrableOn σ (symInterval T) := integrableOn_cell_lincomb (-M) w
  let u : ℝ → ℝ := fun t ↦ ∫ r in (-T)..T, greensGm T m t r * σ r
  have hu0 : IsLinearSolW21 T m 0 σ u := isLinearSolW21_integral_greensGm hT hm hσ_int
  have hu_eq : ∀ t : ℝ, u t = -M * ∑ j : jumpIndices T, w j * cellGmInt T m (j : ℤ) t := by
    intro t
    have hgm_cont : Continuous (fun r ↦ greensGm T m t r) :=
      (greensGm_continuous T m).comp (continuous_const.prodMk continuous_id)
    have hint_j : ∀ j ∈ (Finset.univ : Finset (jumpIndices T)),
        IntervalIntegrable (fun r ↦ w j * (greensGm T m t r * cellInd (j : ℤ) r))
          volume (-T) T := fun j _ ↦ by
      have hcell : IntervalIntegrable (cellInd (j : ℤ)) volume (-T) T := by
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith), ← symInterval_def]
        exact integrableOn_cellInd T (j : ℤ)
      exact (hcell.continuousOn_mul hgm_cont.continuousOn).const_mul (w j)
    have hfun : (fun r ↦ greensGm T m t r * σ r) =
        fun r ↦ -M * ∑ j : jumpIndices T, w j * (greensGm T m t r * cellInd (j : ℤ) r) := by
      ext r; dsimp only [σ]
      rw [← mul_assoc, mul_comm (greensGm T m t r) (-M), mul_assoc, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ by ring
    dsimp only [u]
    rw [hfun, intervalIntegral.integral_const_mul, finset_sum_intervalIntegral Finset.univ hint_j]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [intervalIntegral.integral_const_mul, ← cellGmInt_def]
  have hu_at : ∀ l : jumpIndices T, u (l : ℝ) = w l := by
    intro l
    have hl0 := congr_fun hw_mul l
    rw [Matrix.mulVec, dotProduct, Pi.zero_apply] at hl0
    have hsplit : (∑ j : jumpIndices T, greensMatrix T m M l j * w j) =
        w l + M * ∑ j : jumpIndices T, w j * cellGmInt T m (j : ℤ) (l : ℝ) := by
      have hterm : ∀ j : jumpIndices T,
          greensMatrix T m M l j * w j =
            (if l = j then w j else 0) + M * (w j * cellGmInt T m (j : ℤ) (l : ℝ)) := fun j ↦ by
        rw [greensMatrix_def, ← cellGmInt_eq_ite]
        by_cases hlj : l = j <;> simp [hlj] <;> ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq, ← Finset.mul_sum]
      simp
    rw [hsplit] at hl0
    rw [hu_eq (l : ℝ)]; linarith
  have hσ_eq : ∀ r ∈ symInterval T, σ r = -M * u (piecewiseArg r) := by
    intro r hr
    let k : jumpIndices T := ⟨piecewiseArgInt r, piecewiseArgInt_mem_jumpIndices hr⟩
    have hsum_k : (∑ j : jumpIndices T, w j * cellInd (j : ℤ) r) = w k := by
      rw [Finset.sum_eq_single k]
      · simp [cellInd_apply, k]
      · intro j _ hjk
        have hne : piecewiseArgInt r ≠ (j : ℤ) := fun h ↦ hjk (Subtype.ext h.symm)
        simp [cellInd_apply, hne]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    dsimp only [σ]
    rw [hsum_k, ← hu_at k, piecewiseArg_def]
  have huM : IsLinearSolW21 T m M 0 u := by
    obtain ⟨hu_w21, hae0, hbc1, hbc2⟩ := (isLinearSolW21_iff).mp hu0
    refine (isLinearSolW21_iff).mpr ⟨hu_w21, ?_, hbc1, hbc2⟩
    filter_upwards [hae0, ae_restrict_mem (symInterval_def T ▸ measurableSet_Icc)] with t ht hmem
    refine ht.congr_deriv ?_
    rw [hσ_eq t hmem, Pi.zero_apply]; ring
  have huniq := (isGreensKernelTot1_iff.mp hH).2.2.2 0 u integrableOn_zero huM
  have hw0 : w = 0 := by
    ext l
    rw [Pi.zero_apply, ← hu_at l, huniq (l : ℝ) (jumpIndices_cast_mem_symInterval hT l)]
    simp
  exact hw_ne hw0

/-- Existence of a continuous Green's kernel of Problem `(tot1)` at `m = 0`, `M ≠ 0` forces the
zero-`m` coupling matrix `greensMatrixZero T M` to be invertible. -/
theorem greensMatrixZero_isUnit_det_of_isGreensKernelTot1 {T M : ℝ} (hT : 0 < T)
    (_hM : M ≠ 0) {H : ℝ → ℝ → ℝ} (hH : IsGreensKernelTot1 T 0 M H) :
    IsUnit (greensMatrixZero T M).det := by
  by_contra hnot
  have hdet0 : (greensMatrixZero T M).det = 0 := not_not.mp (isUnit_iff_ne_zero.not.mp hnot)
  obtain ⟨w, hw_ne, hw_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  have hweight_zero : ∑ l : jumpIndices T, cellWeight T (l : ℤ) * w l = 0 := by
    have h0 : ∑ l : jumpIndices T, cellWeight T (l : ℤ) * (greensMatrixZero T M *ᵥ w) l = 0 :=
      Finset.sum_eq_zero fun l _ ↦ by rw [hw_mul, Pi.zero_apply, mul_zero]
    have hsplit : (∑ l : jumpIndices T, cellWeight T (l : ℤ) * (greensMatrixZero T M *ᵥ w) l) =
        (∑ l : jumpIndices T, cellWeight T (l : ℤ) * w l) +
          M * ∑ j : jumpIndices T, w j *
            (∑ l ∈ jumpIndices T, cellWeight T l * cellZeroInt T (j : ℤ) (l : ℝ)) := by
      have hrow : ∀ l : jumpIndices T,
          (greensMatrixZero T M *ᵥ w) l =
            w l + M * ∑ j : jumpIndices T, cellZeroInt T (j : ℤ) (l : ℝ) * w j := fun l ↦ by
        rw [Matrix.mulVec, dotProduct]
        have hterm : ∀ j : jumpIndices T,
            greensMatrixZero T M l j * w j =
              (if l = j then w j else 0) + M * (cellZeroInt T (j : ℤ) (l : ℝ) * w j) := fun j ↦ by
          rw [greensMatrixZero_def]
          by_cases hlj : l = j <;> simp [hlj] <;> ring
        simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq, ← Finset.mul_sum]
        simp
      simp_rw [hrow, mul_add, Finset.sum_add_distrib]
      congr 1
      calc ∑ l : jumpIndices T, cellWeight T (l : ℤ) *
              (M * ∑ j : jumpIndices T, cellZeroInt T (j : ℤ) (l : ℝ) * w j)
          = ∑ l : jumpIndices T, ∑ j : jumpIndices T,
              M * (w j * (cellWeight T (l : ℤ) * cellZeroInt T (j : ℤ) (l : ℝ))) := by
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ = ∑ j : jumpIndices T, ∑ l : jumpIndices T,
              M * (w j * (cellWeight T (l : ℤ) * cellZeroInt T (j : ℤ) (l : ℝ))) := Finset.sum_comm
        _ = M * ∑ j : jumpIndices T, w j *
              (∑ l ∈ jumpIndices T, cellWeight T l * cellZeroInt T (j : ℤ) (l : ℝ)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [← Finset.mul_sum, ← Finset.mul_sum,
              Finset.sum_coe_sort (jumpIndices T)
                (fun l ↦ cellWeight T l * cellZeroInt T (j : ℤ) (l : ℝ))]
    rw [hsplit] at h0
    have horth : (∑ j : jumpIndices T, w j *
        (∑ l ∈ jumpIndices T, cellWeight T l * cellZeroInt T (j : ℤ) (l : ℝ))) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by rw [sum_cellWeight_mul_cellZeroInt hT (j : ℤ), mul_zero]
    rw [horth, mul_zero, add_zero] at h0
    exact h0
  let σ : ℝ → ℝ := fun r ↦ -M * ∑ j : jumpIndices T, w j * cellInd (j : ℤ) r
  have hσ_int : IntegrableOn σ (symInterval T) := integrableOn_cell_lincomb (-M) w
  have hσ_avg : ∫ r in (-T)..T, σ r = 0 := by
    have hint_j : ∀ j ∈ (Finset.univ : Finset (jumpIndices T)),
        IntervalIntegrable (fun r ↦ w j * cellInd (j : ℤ) r) volume (-T) T := fun j _ ↦ by
      have hcell : IntervalIntegrable (cellInd (j : ℤ)) volume (-T) T := by
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith), ← symInterval_def]
        exact integrableOn_cellInd T (j : ℤ)
      exact hcell.const_mul (w j)
    dsimp only [σ]
    rw [intervalIntegral.integral_const_mul, finset_sum_intervalIntegral Finset.univ hint_j]
    have hsum : (∑ j : jumpIndices T, ∫ r in (-T)..T, w j * cellInd (j : ℤ) r) = 0 := by
      have h1 : (∑ j : jumpIndices T, ∫ r in (-T)..T, w j * cellInd (j : ℤ) r) =
          ∑ j : jumpIndices T, cellWeight T (j : ℤ) * w j :=
        Finset.sum_congr rfl fun j _ ↦ by
          rw [intervalIntegral.integral_const_mul, ← cellWeight_def]; ring
      rw [h1, hweight_zero]
    rw [hsum, mul_zero]
  let u : ℝ → ℝ := fun t ↦ ∫ r in (-T)..T, periodicTiltedGreen T t r * σ r
  have hu_base := isW21On_integral_periodicTiltedGreen_mul hT hσ_int
  have hu_eq : ∀ t : ℝ, u t = -M * ∑ j : jumpIndices T, w j * cellZeroInt T (j : ℤ) t := by
    intro t
    have hK_cont : Continuous (fun r ↦ periodicTiltedGreen T t r) :=
      (periodicTiltedGreen_continuous T).comp (continuous_const.prodMk continuous_id)
    have hint_j : ∀ j ∈ (Finset.univ : Finset (jumpIndices T)),
        IntervalIntegrable (fun r ↦ w j * (periodicTiltedGreen T t r * cellInd (j : ℤ) r))
          volume (-T) T := fun j _ ↦ by
      have hcell : IntervalIntegrable (cellInd (j : ℤ)) volume (-T) T := by
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith), ← symInterval_def]
        exact integrableOn_cellInd T (j : ℤ)
      exact (hcell.continuousOn_mul hK_cont.continuousOn).const_mul (w j)
    have hfun : (fun r ↦ periodicTiltedGreen T t r * σ r) =
        fun r ↦ -M * ∑ j : jumpIndices T,
          w j * (periodicTiltedGreen T t r * cellInd (j : ℤ) r) := by
      ext r; dsimp only [σ]
      rw [← mul_assoc, mul_comm (periodicTiltedGreen T t r) (-M), mul_assoc, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ by ring
    dsimp only [u]
    rw [hfun, intervalIntegral.integral_const_mul, finset_sum_intervalIntegral Finset.univ hint_j]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [intervalIntegral.integral_const_mul, ← cellZeroInt_def]
  have hu_at : ∀ l : jumpIndices T, u (l : ℝ) = w l := by
    intro l
    have hl0 := congr_fun hw_mul l
    rw [Matrix.mulVec, dotProduct, Pi.zero_apply] at hl0
    have hsplit : (∑ j : jumpIndices T, greensMatrixZero T M l j * w j) =
        w l + M * ∑ j : jumpIndices T, w j * cellZeroInt T (j : ℤ) (l : ℝ) := by
      have hterm : ∀ j : jumpIndices T,
          greensMatrixZero T M l j * w j =
            (if l = j then w j else 0) + M * (w j * cellZeroInt T (j : ℤ) (l : ℝ)) := fun j ↦ by
        rw [greensMatrixZero_def]
        by_cases hlj : l = j <;> simp [hlj] <;> ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq, ← Finset.mul_sum]
      simp
    rw [hsplit] at hl0
    rw [hu_eq (l : ℝ)]; linarith
  have hσ_eq : ∀ r ∈ symInterval T, σ r = -M * u (piecewiseArg r) := by
    intro r hr
    let k : jumpIndices T := ⟨piecewiseArgInt r, piecewiseArgInt_mem_jumpIndices hr⟩
    have hsum_k : (∑ j : jumpIndices T, w j * cellInd (j : ℤ) r) = w k := by
      rw [Finset.sum_eq_single k]
      · simp [cellInd_apply, k]
      · intro j _ hjk
        have hne : piecewiseArgInt r ≠ (j : ℤ) := fun h ↦ hjk (Subtype.ext h.symm)
        simp [cellInd_apply, hne]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    dsimp only [σ]
    rw [hsum_k, ← hu_at k, piecewiseArg_def]
  have huM : IsLinearSolW21 T 0 M 0 u := by
    refine (isLinearSolW21_iff).mpr ⟨hu_base.2.1, ?_, hu_base.2.2.1, hu_base.2.2.2.1⟩
    filter_upwards [hu_base.2.2.2.2, ae_restrict_mem (symInterval_def T ▸ measurableSet_Icc)] with
      t ht hmem
    refine ht.congr_deriv ?_
    rw [hσ_avg, mul_zero, sub_zero, hσ_eq t hmem, Pi.zero_apply]; ring
  have huniq := (isGreensKernelTot1_iff.mp hH).2.2.2 0 u integrableOn_zero huM
  have hw0 : w = 0 := by
    ext l
    rw [Pi.zero_apply, ← hu_at l, huniq (l : ℝ) (jumpIndices_cast_mem_symInterval hT l)]
    simp
  exact hw_ne hw0

/-! ### Section 3: Invertibility at the endpoint of a positive branch (`m > 0`) -/

private lemma cellGmInt_eq_zero_of_abs_eq_T {T m : ℝ} (hT : 0 < T) {j : ℤ}
    (hj : (j : ℝ) = T ∨ (j : ℝ) = -T) (t : ℝ) :
    cellGmInt T m j t = 0 := by
  rw [cellGmInt_eq_ite]
  have hae : ∀ᵐ r ∂volume, r ∈ Ι (-T) T →
      (if piecewiseArgInt r = j then greensGm T m t r else 0) = 0 := by
    filter_upwards [ae_ne_point T] with r hrT hr
    rw [uIoc_of_le (by linarith)] at hr
    have hr_lt : r < T := lt_of_le_of_ne hr.2 hrT
    have hnot : piecewiseArgInt r ≠ j := by
      intro heq
      have hcast : (piecewiseArgInt r : ℝ) = (j : ℝ) := by exact_mod_cast heq
      rcases le_total 0 r with h0 | h0
      · rw [piecewiseArgInt_of_nonneg h0] at hcast
        have hfl0 : (0 : ℝ) ≤ (⌊r⌋ : ℝ) := by exact_mod_cast Int.floor_nonneg.mpr h0
        have hflr : (⌊r⌋ : ℝ) ≤ r := Int.floor_le r
        rcases hj with hT_eq | hnegT_eq <;> linarith
      · rw [piecewiseArgInt_of_nonpos h0, Int.cast_neg] at hcast
        have hfl0 : (0 : ℝ) ≤ (⌊-r⌋ : ℝ) := by
          exact_mod_cast Int.floor_nonneg.mpr (neg_nonneg.mpr h0)
        have hflr : (⌊-r⌋ : ℝ) ≤ -r := Int.floor_le (-r)
        rcases hj with hT_eq | hnegT_eq <;> linarith [hr.1]
    exact ite_eq_right_iff.mpr fun h ↦ absurd h hnot
  rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_zero]

private lemma greensHmmExplicit_at_index {T m M : ℝ}
    (hdet : IsUnit (greensMatrix T m M).det) (l : jumpIndices T) (s : ℝ) :
    greensHmmExplicit T m M (l : ℝ) s =
      ∑ b : jumpIndices T, (greensMatrix T m M)⁻¹ l b * greensGm T m (b : ℝ) s := by
  rw [greensHmmExplicit_def]
  simp_rw [← cellGmInt_eq_ite]
  have hM_cell : ∀ a : jumpIndices T,
      M * cellGmInt T m (a : ℤ) (l : ℝ) = greensMatrix T m M l a - if l = a then 1 else 0 := by
    intro a; rw [greensMatrix_def, ← cellGmInt_eq_ite]; ring
  have hmul : greensMatrix T m M * (greensMatrix T m M)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv (greensMatrix T m M) hdet
  have hsum : (M * ∑ b : jumpIndices T, ∑ a : jumpIndices T,
      greensGm T m (b : ℝ) s * (greensMatrix T m M)⁻¹ a b * cellGmInt T m (a : ℤ) (l : ℝ)) =
      greensGm T m (l : ℝ) s -
        ∑ b : jumpIndices T, (greensMatrix T m M)⁻¹ l b * greensGm T m (b : ℝ) s := by
    rw [Finset.mul_sum]
    have hinner : ∀ b : jumpIndices T,
        M * ∑ a : jumpIndices T,
          greensGm T m (b : ℝ) s * (greensMatrix T m M)⁻¹ a b * cellGmInt T m (a : ℤ) (l : ℝ) =
        greensGm T m (b : ℝ) s * ((if l = b then (1 : ℝ) else 0) -
          (greensMatrix T m M)⁻¹ l b) := fun b ↦ by
      rw [Finset.mul_sum]
      have h1 : (∑ a : jumpIndices T,
          M * (greensGm T m (b : ℝ) s * (greensMatrix T m M)⁻¹ a b *
            cellGmInt T m (a : ℤ) (l : ℝ))) =
          greensGm T m (b : ℝ) s * ∑ a : jumpIndices T,
            (greensMatrix T m M l a - if l = a then 1 else 0) * (greensMatrix T m M)⁻¹ a b := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [← hM_cell a]; ring
      rw [h1]; congr 1
      simp_rw [sub_mul, Finset.sum_sub_distrib]
      have ha : (∑ a : jumpIndices T, greensMatrix T m M l a * (greensMatrix T m M)⁻¹ a b) =
          if l = b then 1 else 0 := by
        have h := congr_fun (congr_fun hmul l) b
        simpa [Matrix.mul_apply, Matrix.one_apply] using h
      have hb : (∑ a : jumpIndices T, (if l = a then (1 : ℝ) else 0) * (greensMatrix T m M)⁻¹ a b) =
          (greensMatrix T m M)⁻¹ l b := by
        simp [ite_mul]
      rw [ha, hb]
    simp_rw [hinner, mul_sub, Finset.sum_sub_distrib]
    congr 1
    · simp [mul_ite]
    · exact Finset.sum_congr rfl fun b _ ↦ by ring
  linarith

private lemma greensMatrix_mulVec_greensHmmExplicit {T m M : ℝ}
    (hdet : IsUnit (greensMatrix T m M).det) (j : jumpIndices T) (s : ℝ) :
    ∑ l : jumpIndices T, greensMatrix T m M j l * greensHmmExplicit T m M (l : ℝ) s =
      greensGm T m (j : ℝ) s := by
  simp_rw [greensHmmExplicit_at_index hdet, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hmul : greensMatrix T m M * (greensMatrix T m M)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv (greensMatrix T m M) hdet
  have hinner : ∀ b : jumpIndices T,
      (∑ l : jumpIndices T, greensMatrix T m M j l *
        ((greensMatrix T m M)⁻¹ l b * greensGm T m (b : ℝ) s)) =
      if j = b then greensGm T m (b : ℝ) s else 0 := fun b ↦ by
    have h1 : (∑ l : jumpIndices T, greensMatrix T m M j l *
        ((greensMatrix T m M)⁻¹ l b * greensGm T m (b : ℝ) s)) =
        (∑ l : jumpIndices T, greensMatrix T m M j l * (greensMatrix T m M)⁻¹ l b) *
          greensGm T m (b : ℝ) s := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun l _ ↦ by ring
    have ha : (∑ l : jumpIndices T, greensMatrix T m M j l * (greensMatrix T m M)⁻¹ l b) =
        if j = b then 1 else 0 := by
      have h := congr_fun (congr_fun hmul j) b
      simpa [Matrix.mul_apply, Matrix.one_apply] using h
    rw [h1, ha]; split_ifs <;> simp
  simp_rw [hinner, Finset.sum_ite_eq]
  simp

/-- Invertibility of `greensMatrix T m M_star` at the endpoint `M_star > 0` of any positive
branch for `0 < m < (π / (2 T))²`: if `IsUnit (greensMatrix T m M').det` and
`greensHmmExplicit T m M' t s > 0` on `[-T, T] × [-T, T]` for every `M' ∈ [0, M_star)`, then
`IsUnit (greensMatrix T m M_star).det`. -/
theorem greensMatrix_isUnit_det_of_pos_branch {T m M_star : ℝ} (hT : 0 < T)
    (hm0 : 0 < m) (hm : m < (Real.pi / (2 * T)) ^ 2) (hM : 0 < M_star)
    (hbranch : ∀ M' ∈ Ico 0 M_star, IsUnit (greensMatrix T m M').det ∧
      ∀ t ∈ symInterval T, ∀ s ∈ symInterval T, 0 < greensHmmExplicit T m M' t s) :
    IsUnit (greensMatrix T m M_star).det := by
  have hnr : IsNonResonantSimp T m := isNonResonantSimp_of_pos_lt_pi_div_two_sq hT hm0 hm
  by_contra hnot
  have hdet_zero : (greensMatrix T m M_star)ᵀ.det = 0 := by
    rw [Matrix.det_transpose]; exact not_not.mp (isUnit_iff_ne_zero.not.mp hnot)
  obtain ⟨y, hy_ne, hy_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet_zero
  have hy_bdry : ∀ l : jumpIndices T, ((l : ℝ) = T ∨ (l : ℝ) = -T) → y l = 0 := by
    intro l hl
    have h0 := congr_fun hy_mul l
    rw [Matrix.mulVec, dotProduct] at h0
    have hterm : ∀ j : jumpIndices T, (greensMatrix T m M_star)ᵀ l j * y j =
        (if l = j then (1 : ℝ) else 0) * y j := fun j ↦ by
      rw [Matrix.transpose_apply, greensMatrix_def, ← cellGmInt_eq_ite,
        cellGmInt_eq_zero_of_abs_eq_T hT hl (j : ℝ), mul_zero, add_zero]
      by_cases hlj : l = j <;> simp [hlj, eq_comm]
    simp_rw [hterm, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq] at h0
    simp only [Finset.mem_univ, ↓reduceIte] at h0
    exact h0
  have hK₀ : IsGreensKernelTot1 T m 0 (greensGm T m) := isGreensKernelTot1_greensGm hT hnr
  have hpos₀ : ∀ t ∈ symInterval T, ∀ s ∈ symInterval T, 0 < greensGm T m t s :=
    greensGm_pos_of_pos_lt_pi_div_two_sq hT hm0 hm
  have hH_ub : ∀ M' ∈ Ioo 0 M_star, ∀ t ∈ symInterval T, ∀ s ∈ symInterval T,
      greensHmmExplicit T m M' t s ≤ greensGm T m t s := by
    intro M' hM' t ht s hs
    obtain ⟨hdet', hpos'⟩ := hbranch M' ⟨hM'.1.le, hM'.2⟩
    have hK' : IsGreensKernelTot1 T m M' (greensHmmExplicit T m M') := by
      rw [← greensHmm_of_nonResonant hnr hdet']
      exact isGreensKernelTot1_greensHmm_of_nonResonant hT hnr hdet'
    have hres := greensKernelTot1_resolvent_eq hK₀ hK' ht hs
    have hint_nn : 0 ≤ ∫ r in (-T)..T,
        greensHmmExplicit T m M' t r * greensGm T m (piecewiseArg r) s := by
      refine intervalIntegral.integral_nonneg (by linarith) fun r hr ↦ mul_nonneg ?_ ?_
      · exact (hpos' t ht r (mem_symInterval_iff.mpr hr)).le
      · exact (hpos₀ (piecewiseArg r)
          (piecewiseArg_mem_symInterval hT.le (mem_symInterval_iff.mpr hr)) s hs).le
    have hsub : 0 ≤ M' - 0 := by linarith [hM'.1]
    linarith [mul_nonneg hsub hint_nn]
  have hlim : ∀ s ∈ symInterval T, ∑ j : jumpIndices T, y j * greensGm T m (j : ℝ) s = 0 := by
    intro s hs
    let L : ℝ := ∑ j : jumpIndices T, y j * greensGm T m (j : ℝ) s
    let B₀ : ℝ := ∑ j : jumpIndices T, ∑ l : jumpIndices T,
      |y j| * |cellGmInt T m (l : ℤ) (j : ℝ)| * greensGm T m (l : ℝ) s
    have hB₀_nn : 0 ≤ B₀ := Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun l _ ↦
      mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        (hpos₀ (l : ℝ) (jumpIndices_cast_mem_symInterval hT l) s hs).le
    rw [← abs_eq_zero]
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (abs_nonneg _)
    let δ : ℝ := min (M_star / 2) (ε / (B₀ + 1))
    have hδ_pos : 0 < δ := by positivity
    let M' : ℝ := M_star - δ
    have hM'_Ioo : M' ∈ Ioo 0 M_star := by
      dsimp only [M', δ]
      exact ⟨by linarith [min_le_left (M_star / 2) (ε / (B₀ + 1))], by linarith⟩
    obtain ⟨hdet', hpos'⟩ := hbranch M' ⟨hM'_Ioo.1.le, hM'_Ioo.2⟩
    let H' : jumpIndices T → ℝ := fun l ↦ greensHmmExplicit T m M' (l : ℝ) s
    have hdot_zero : ∑ j : jumpIndices T, y j * ∑ l : jumpIndices T,
        greensMatrix T m M_star j l * H' l = 0 := by
      calc ∑ j : jumpIndices T, y j * ∑ l : jumpIndices T, greensMatrix T m M_star j l * H' l
          = ∑ l : jumpIndices T, (∑ j : jumpIndices T,
              (greensMatrix T m M_star)ᵀ l j * y j) * H' l := by
            simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ by
              rw [Matrix.transpose_apply]; ring
        _ = 0 := Finset.sum_eq_zero fun l _ ↦ by
            have hl := congr_fun hy_mul l
            rw [Matrix.mulVec, dotProduct, Pi.zero_apply] at hl
            rw [hl, zero_mul]
    have hL_eq : L = (M' - M_star) * ∑ j : jumpIndices T, ∑ l : jumpIndices T,
        y j * cellGmInt T m (l : ℤ) (j : ℝ) * H' l := by
      have h1 : ∀ j : jumpIndices T,
          y j * greensGm T m (j : ℝ) s =
            y j * ∑ l : jumpIndices T, greensMatrix T m M' j l * H' l := fun j ↦ by
        rw [greensMatrix_mulVec_greensHmmExplicit hdet' j s]
      dsimp only [L]
      simp_rw [h1]
      have hsub : (∑ j : jumpIndices T, y j * ∑ l : jumpIndices T,
          greensMatrix T m M' j l * H' l) =
          (∑ j : jumpIndices T, y j * ∑ l : jumpIndices T, greensMatrix T m M' j l * H' l) -
          (∑ j : jumpIndices T, y j * ∑ l : jumpIndices T,
            greensMatrix T m M_star j l * H' l) := by
        rw [hdot_zero, sub_zero]
      rw [hsub, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [greensMatrix_def, greensMatrix_def, ← cellGmInt_eq_ite]
      split_ifs <;> ring
    have hL_bd : |L| ≤ δ * B₀ := by
      have hM_abs : |M' - M_star| = δ := by
        rw [show M' - M_star = -δ by dsimp only [M']; ring, abs_neg, abs_of_pos hδ_pos]
      rw [hL_eq, abs_mul, hM_abs]
      refine mul_le_mul_of_nonneg_left ?_ hδ_pos.le
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j _ ↦ ?_)
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun l _ ↦ ?_)
      rw [abs_mul, abs_mul, abs_of_pos (hpos' (l : ℝ) (jumpIndices_cast_mem_symInterval hT l) s hs)]
      exact mul_le_mul_of_nonneg_left
        (hH_ub M' hM'_Ioo (l : ℝ) (jumpIndices_cast_mem_symInterval hT l) s hs)
        (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    have hδ_le : δ * (B₀ + 1) ≤ ε :=
      (le_div_iff₀ (by positivity : 0 < B₀ + 1)).mp (min_le_right _ _)
    linarith [hL_bd, hδ_le]
  have hy_all : y = 0 := by
    ext l₀
    rw [Pi.zero_apply]
    by_cases hbdry : (l₀ : ℝ) = T ∨ (l₀ : ℝ) = -T
    · exact hy_bdry l₀ hbdry
    · push Not at hbdry
      have hl₀_mem := mem_symInterval_iff.mp (jumpIndices_cast_mem_symInterval hT l₀)
      have hl₀_Ioo : (l₀ : ℝ) ∈ Ioo (-T) T :=
        ⟨lt_of_le_of_ne hl₀_mem.1 hbdry.2.symm, lt_of_le_of_ne hl₀_mem.2 hbdry.1⟩
      let t₀ : ℝ := (l₀ : ℝ)
      let g : ℝ → ℝ := fun s ↦ ∑ j : jumpIndices T, y j * greensGm T m (j : ℝ) s
      have hg_deriv_zero : ∀ s ∈ Ioo (-T) T, deriv g s = 0 := fun s hs ↦ by
        have hd : HasDerivAt g 0 s := by
          refine (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq ?_
          filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr
          exact hlim r (mem_symInterval_iff.mpr ⟨hr.1.le, hr.2.le⟩)
        exact hd.deriv
      have htend_zero_L : Tendsto (deriv g) (𝓝[<] t₀) (𝓝 0) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Ioo_mem_nhdsLT hl₀_Ioo.1] with s hs
        exact (hg_deriv_zero s ⟨hs.1, hs.2.trans hl₀_Ioo.2⟩).symm
      have htend_zero_R : Tendsto (deriv g) (𝓝[>] t₀) (𝓝 0) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT hl₀_Ioo.2] with s hs
        exact (hg_deriv_zero s ⟨hl₀_Ioo.1.trans hs.1, hs.2⟩).symm
      have hg_deriv_off : ∀ s : ℝ, s ≠ t₀ → (∀ j : jumpIndices T, j ≠ l₀ → s ≠ (j : ℝ)) →
          deriv g s = y l₀ * deriv (fun σ ↦ greensGm T m t₀ σ) s +
            ∑ j ∈ Finset.univ.erase l₀, y j * deriv (fun σ ↦ greensGm T m (j : ℝ) σ) s := by
        intro s hst hsj
        have hs_all : ∀ j : jumpIndices T, (j : ℝ) ≠ s := fun j h ↦ by
          by_cases hj : j = l₀
          · subst hj; exact hst h.symm
          · exact hsj j hj h.symm
        have hd : HasDerivAt g
            (∑ j : jumpIndices T, y j * deriv (fun σ ↦ greensGm T m (j : ℝ) σ) s) s :=
          HasDerivAt.fun_sum fun (j : jumpIndices T) _ ↦
            (greensGm_hasDerivAt_s hT hnr (hs_all j)).const_mul (y j)
        rw [hd.deriv, ← Finset.add_sum_erase Finset.univ
          (fun j : jumpIndices T ↦ y j * deriv (fun σ ↦ greensGm T m (j : ℝ) σ) s)
          (Finset.mem_univ l₀)]
      let L_rest : ℝ := ∑ j ∈ Finset.univ.erase l₀,
        y j * deriv (fun σ ↦ greensGm T m (j : ℝ) σ) t₀
      have hrest_cont : ContinuousAt
          (fun s ↦ ∑ j ∈ Finset.univ.erase l₀,
            y j * deriv (fun σ ↦ greensGm T m (j : ℝ) σ) s) t₀ :=
        continuousAt_finset_sum_zero (Finset.univ.erase l₀) fun j hj ↦ by
          have hne : (j : ℝ) ≠ t₀ := fun h ↦
            (Finset.mem_erase.mp hj).1 (Subtype.ext (Int.cast_injective h))
          exact continuousAt_const.mul
            ((greensGm_deriv_s_continuousAt hT hnr hne).comp
              (continuous_const.prodMk continuous_id).continuousAt)
      have hoff_nhds : {s : ℝ | ∀ j : jumpIndices T, j ≠ l₀ → s ≠ (j : ℝ)} ∈ 𝓝 t₀ := by
        rw [show {s : ℝ | ∀ j : jumpIndices T, j ≠ l₀ → s ≠ (j : ℝ)} =
            ⋂ j ∈ Finset.univ.erase l₀, {s : ℝ | s ≠ (j : ℝ)} by ext; simp]
        exact Filter.biInter_finset_mem (Finset.univ.erase l₀) |>.mpr fun j hj ↦
          isOpen_ne.mem_nhds
            (fun h ↦ (Finset.mem_erase.mp hj).1 (Subtype.ext (Int.cast_injective h.symm)))
      have htend_L : Tendsto (deriv g) (𝓝[<] t₀)
          (𝓝 (y l₀ * (greensGmSmoothDerivT T m t₀ t₀ - 1) + L_rest)) := by
        refine (((greensGm_deriv_s_tendsto_left hT hnr t₀).const_mul (y l₀)).add
          (hrest_cont.tendsto.mono_left nhdsWithin_le_nhds)).congr' ?_
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hoff_nhds] with s hst hsj
        exact (hg_deriv_off s (mem_Iio.mp hst).ne hsj).symm
      have htend_R : Tendsto (deriv g) (𝓝[>] t₀)
          (𝓝 (y l₀ * greensGmSmoothDerivT T m t₀ t₀ + L_rest)) := by
        refine (((greensGm_deriv_s_tendsto_right hT hnr t₀).const_mul (y l₀)).add
          (hrest_cont.tendsto.mono_left nhdsWithin_le_nhds)).congr' ?_
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hoff_nhds] with s hst hsj
        exact (hg_deriv_off s (mem_Ioi.mp hst).ne' hsj).symm
      have hL_eq : y l₀ * (greensGmSmoothDerivT T m t₀ t₀ - 1) + L_rest = 0 :=
        tendsto_nhds_unique htend_L htend_zero_L
      have hR_eq : y l₀ * greensGmSmoothDerivT T m t₀ t₀ + L_rest = 0 :=
        tendsto_nhds_unique htend_R htend_zero_R
      linarith
  exact hy_ne hy_all

/-! ### Section 4: Joint continuity, compactness, and diagonal-zero helpers -/

private lemma continuous_greensMatrixZero (T : ℝ) :
    Continuous (fun M : ℝ ↦ greensMatrixZero T M) :=
  continuous_pi fun l ↦ continuous_pi fun j ↦ by
    simp_rw [greensMatrixZero_def]
    exact continuous_const.add (continuous_id.mul continuous_const)

private lemma continuous_greensMatrix (T m : ℝ) :
    Continuous (fun M : ℝ ↦ greensMatrix T m M) :=
  continuous_pi fun l ↦ continuous_pi fun j ↦ by
    simp_rw [greensMatrix_def]
    exact continuous_const.add (continuous_id.mul continuous_const)

private lemma continuousAt_matrix_inv_entry {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ℝ → Matrix ι ι ℝ} (hA : Continuous A) {M₀ : ℝ} (hdet : IsUnit (A M₀).det) (i j : ι) :
    ContinuousAt (fun M : ℝ ↦ (A M)⁻¹ i j) M₀ := by
  have hfun : (fun M : ℝ ↦ (A M)⁻¹ i j) = fun M ↦ (A M).det⁻¹ * (A M).adjugate i j := by
    ext M; rw [Matrix.inv_def]; simp [Ring.inverse_eq_inv]
  rw [hfun]
  have hdet_ne : (A M₀).det ≠ 0 := isUnit_iff_ne_zero.mp hdet
  exact ((hA.matrix_det.continuousAt).inv₀ hdet_ne).mul
    (((continuous_apply j).comp ((continuous_apply i).comp hA.matrix_adjugate)).continuousAt)

private lemma continuousAt_greensHmmZeroGeneral_joint {T M₀ : ℝ} (hT : 0 < T) (hM₀ : M₀ ≠ 0)
    (hdet : IsUnit (greensMatrixZero T M₀).det) (t₀ s₀ : ℝ) :
    ContinuousAt (fun p : ℝ × ℝ × ℝ ↦ greensHmmZeroGeneral T p.1 p.2.1 p.2.2) (M₀, t₀, s₀) := by
  have hfun : (fun p : ℝ × ℝ × ℝ ↦ greensHmmZeroGeneral T p.1 p.2.1 p.2.2) =
      fun p ↦ 1 / (2 * T * p.1) + periodicTiltedGreen T p.2.1 p.2.2 -
        p.1 * ∑ i : jumpIndices T, ∑ j : jumpIndices T,
          cellZeroInt T (i : ℤ) p.2.1 * (greensMatrixZero T p.1)⁻¹ i j *
            (1 / (2 * T * p.1) + periodicTiltedGreen T (j : ℝ) p.2.2) := by
    ext p; exact greensHmmZeroGeneral_def T p.1 p.2.1 p.2.2
  rw [hfun]
  have hinv_M : ContinuousAt (fun p : ℝ × ℝ × ℝ ↦ 1 / (2 * T * p.1)) (M₀, t₀, s₀) :=
    continuousAt_const.div (continuousAt_const.mul continuous_fst.continuousAt)
      (mul_ne_zero (mul_ne_zero two_ne_zero hT.ne') hM₀)
  have hK_ts : ContinuousAt (fun p : ℝ × ℝ × ℝ ↦ periodicTiltedGreen T p.2.1 p.2.2)
      (M₀, t₀, s₀) :=
    (periodicTiltedGreen_continuous T).continuousAt.comp continuous_snd.continuousAt
  refine (hinv_M.add hK_ts).sub (continuous_fst.continuousAt.mul
    (continuousAt_finset_sum_zero (Finset.univ : Finset (jumpIndices T)) fun i _ ↦
      continuousAt_finset_sum_zero (Finset.univ : Finset (jumpIndices T)) fun j _ ↦ ?_))
  have hc_i : ContinuousAt (fun p : ℝ × ℝ × ℝ ↦ cellZeroInt T (i : ℤ) p.2.1) (M₀, t₀, s₀) :=
    (cellZeroInt_continuous T (i : ℤ)).continuousAt.comp
      (continuous_fst.comp continuous_snd).continuousAt
  have hAinv : ContinuousAt (fun p : ℝ × ℝ × ℝ ↦ (greensMatrixZero T p.1)⁻¹ i j) (M₀, t₀, s₀) :=
    (continuousAt_matrix_inv_entry (continuous_greensMatrixZero T) hdet i j).comp
      (f := Prod.fst) (x := (M₀, t₀, s₀)) continuous_fst.continuousAt
  have hK_js : ContinuousAt (fun p : ℝ × ℝ × ℝ ↦ periodicTiltedGreen T (j : ℝ) p.2.2)
      (M₀, t₀, s₀) :=
    (periodicTiltedGreen_continuous T).continuousAt.comp
      (continuous_const.prodMk (continuous_snd.comp continuous_snd)).continuousAt
  exact (hc_i.mul hAinv).mul (hinv_M.add hK_js)

private lemma continuousAt_greensHmmExplicit_joint {T m M₀ : ℝ} (hT : 0 < T)
    (hm : IsNonResonantSimp T m) (hdet : IsUnit (greensMatrix T m M₀).det) (t₀ s₀ : ℝ) :
    ContinuousAt (fun p : ℝ × ℝ × ℝ ↦ greensHmmExplicit T m p.1 p.2.1 p.2.2) (M₀, t₀, s₀) := by
  have hfun : (fun p : ℝ × ℝ × ℝ ↦ greensHmmExplicit T m p.1 p.2.1 p.2.2) =
      fun p ↦ greensGm T m p.2.1 p.2.2 -
        p.1 * ∑ j : jumpIndices T, ∑ i : jumpIndices T,
          greensGm T m (j : ℝ) p.2.2 * (greensMatrix T m p.1)⁻¹ i j *
            cellGmInt T m (i : ℤ) p.2.1 := by
    ext p; rw [greensHmmExplicit_def]; simp_rw [← cellGmInt_eq_ite]
  rw [hfun]
  have hG_ts : ContinuousAt (fun p : ℝ × ℝ × ℝ ↦ greensGm T m p.2.1 p.2.2) (M₀, t₀, s₀) :=
    (greensGm_continuous T m).continuousAt.comp continuous_snd.continuousAt
  refine hG_ts.sub (continuous_fst.continuousAt.mul
    (continuousAt_finset_sum_zero (Finset.univ : Finset (jumpIndices T)) fun j _ ↦
      continuousAt_finset_sum_zero (Finset.univ : Finset (jumpIndices T)) fun i _ ↦ ?_))
  have hG_js : ContinuousAt (fun p : ℝ × ℝ × ℝ ↦ greensGm T m (j : ℝ) p.2.2) (M₀, t₀, s₀) :=
    (greensGm_continuous T m).continuousAt.comp
      (continuous_const.prodMk (continuous_snd.comp continuous_snd)).continuousAt
  have hAinv : ContinuousAt (fun p : ℝ × ℝ × ℝ ↦ (greensMatrix T m p.1)⁻¹ i j) (M₀, t₀, s₀) :=
    (continuousAt_matrix_inv_entry (continuous_greensMatrix T m) hdet i j).comp
      (f := Prod.fst) (x := (M₀, t₀, s₀)) continuous_fst.continuousAt
  have hcell_i : Continuous (cellGmInt T m (i : ℤ)) :=
    continuous_iff_continuousAt.mpr fun x ↦
      (differentiableAt_cellGmInt hT hm (i : ℤ) x).continuousAt
  have hc_i : ContinuousAt (fun p : ℝ × ℝ × ℝ ↦ cellGmInt T m (i : ℤ) p.2.1) (M₀, t₀, s₀) :=
    hcell_i.continuousAt.comp (continuous_fst.comp continuous_snd).continuousAt
  exact (hG_js.mul hAinv).mul hc_i

private lemma exists_nhds_det_isUnit {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ℝ → Matrix ι ι ℝ} (hA : Continuous A) {M₀ : ℝ} (hdet : IsUnit (A M₀).det) :
    ∃ δ > 0, ∀ M' ∈ Ioo (M₀ - δ) (M₀ + δ), IsUnit (A M').det := by
  have hne : (A M₀).det ≠ 0 := isUnit_iff_ne_zero.mp hdet
  have hev : ∀ᶠ M' in 𝓝 M₀, (A M').det ≠ 0 :=
    hA.matrix_det.continuousAt.eventually_ne hne
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, hball⟩ := hev
  refine ⟨δ, hδ, fun M' hM' ↦ isUnit_iff_ne_zero.mpr (hball ?_)⟩
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [hM'.1], by linarith [hM'.2]⟩

private lemma exists_nhds_pos_of_pos_on_compact {T M₀ : ℝ}
    {F : ℝ → ℝ → ℝ → ℝ}
    (hcont : ∀ t ∈ symInterval T, ∀ s ∈ symInterval T,
      ContinuousAt (fun p : ℝ × ℝ × ℝ ↦ F p.1 p.2.1 p.2.2) (M₀, t, s))
    (hpos : ∀ t ∈ symInterval T, ∀ s ∈ symInterval T, 0 < F M₀ t s) :
    ∃ δ > 0, ∀ M' ∈ Ioo (M₀ - δ) (M₀ + δ),
      ∀ t ∈ symInterval T, ∀ s ∈ symInterval T, 0 < F M' t s := by
  by_contra hnot
  push Not at hnot
  have hseq : ∀ n : ℕ, ∃ M' : ℝ, ∃ q : ℝ × ℝ,
      M' ∈ Ioo (M₀ - 1 / ((n : ℝ) + 1)) (M₀ + 1 / ((n : ℝ) + 1)) ∧
      q ∈ symInterval T ×ˢ symInterval T ∧ F M' q.1 q.2 ≤ 0 := fun n ↦ by
    obtain ⟨M', hM', t, ht, s, hs, hle⟩ := hnot (1 / ((n : ℝ) + 1)) (by positivity)
    exact ⟨M', (t, s), hM', ⟨ht, hs⟩, hle⟩
  choose Mseq qseq hMseq hqseq hle using hseq
  have hcomp : IsCompact (symInterval T ×ˢ symInterval T) := by
    rw [symInterval_def]; exact isCompact_Icc.prod isCompact_Icc
  obtain ⟨q, hq, φ, hφ_mono, hφ_tend⟩ := hcomp.tendsto_subseq hqseq
  have hM_tend : Tendsto (Mseq ∘ φ) atTop (𝓝 M₀) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun k hk ↦ ?_⟩
    have hNk : N ≤ φ k := hk.trans (hφ_mono.id_le k)
    have hmem := hMseq (φ k)
    simp only [Function.comp_apply, Real.dist_eq, abs_lt]
    have hinv : 1 / ((φ k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hNk 1)
    exact ⟨by linarith [hmem.1, hinv, hN], by linarith [hmem.2, hinv, hN]⟩
  have hF_tend : Tendsto (fun k ↦ F (Mseq (φ k)) (qseq (φ k)).1 (qseq (φ k)).2) atTop
      (𝓝 (F M₀ q.1 q.2)) :=
    (hcont q.1 hq.1 q.2 hq.2).tendsto.comp (hM_tend.prodMk_nhds hφ_tend)
  have hle0 : F M₀ q.1 q.2 ≤ 0 :=
    le_of_tendsto hF_tend (Eventually.of_forall fun k ↦ hle (φ k))
  linarith [hpos q.1 hq.1 q.2 hq.2]

private lemma exists_diag_zero_of_not_all_pos {T m lam1 : ℝ} (hT : 0 < T) (hm : 0 ≤ m)
    (hlam : 0 < lam1) {F : ℝ → ℝ → ℝ → ℝ}
    (hcont : ∀ t ∈ symInterval T, ∀ s ∈ symInterval T,
      ContinuousAt (fun p : ℝ × ℝ × ℝ ↦ F p.1 p.2.1 p.2.2) (lam1, t, s))
    (hcar_sub : ∀ M' ∈ Ioo 0 lam1, SatisfiesPropCarah T m M' (F M'))
    (hpos_sub : ∀ M' ∈ Ioo 0 lam1, ∀ t ∈ symInterval T, ∀ s ∈ symInterval T, 0 < F M' t s)
    (hsym_lam : ∀ t ∈ symInterval T, ∀ s ∈ symInterval T, F lam1 t s = F lam1 (-t) (-s))
    (hnot_pos : ¬ (∀ t ∈ symInterval T, ∀ s ∈ symInterval T, 0 < F lam1 t s)) :
    (∀ t ∈ symInterval T, ∀ s ∈ symInterval T, 0 ≤ F lam1 t s) ∧
      ∃ s₀ ∈ Icc (0 : ℝ) T, F lam1 s₀ s₀ = 0 := by
  let Mseq : ℕ → ℝ := fun n ↦ lam1 - lam1 / ((n : ℝ) + 2)
  have hMseq_mem : ∀ n : ℕ, Mseq n ∈ Ioo 0 lam1 := fun n ↦ by
    dsimp only [Mseq]
    have h1 : lam1 / ((n : ℝ) + 2) < lam1 :=
      div_lt_self hlam (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have h2 : 0 < lam1 / ((n : ℝ) + 2) := by positivity
    exact ⟨by linarith, by linarith⟩
  have hMseq_tend : Tendsto Mseq atTop (𝓝 lam1) := by
    have hdiv : Tendsto (fun n : ℕ ↦ lam1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      have hnat : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      simpa using tendsto_const_nhds.div_atTop hnat
    simpa [Mseq] using (tendsto_const_nhds (x := lam1)).sub hdiv
  have hnn : ∀ t ∈ symInterval T, ∀ s ∈ symInterval T, 0 ≤ F lam1 t s := by
    intro t ht s hs
    have htend : Tendsto (fun n ↦ F (Mseq n) t s) atTop (𝓝 (F lam1 t s)) :=
      (hcont t ht s hs).tendsto.comp
        (hMseq_tend.prodMk_nhds (tendsto_const_nhds.prodMk_nhds tendsto_const_nhds))
    exact ge_of_tendsto htend
      (Eventually.of_forall fun n ↦ (hpos_sub (Mseq n) (hMseq_mem n) t ht s hs).le)
  refine ⟨hnn, ?_⟩
  push Not at hnot_pos
  obtain ⟨t₀, ht₀, s₀', hs₀', hle0⟩ := hnot_pos
  have hF_zero : F lam1 t₀ s₀' = 0 := le_antisymm hle0 (hnn t₀ ht₀ s₀' hs₀')
  have hmin_seq : ∀ n : ℕ, ∃ r ∈ symInterval T,
      F (Mseq n) r r ≤ F (Mseq n) t₀ s₀' := fun n ↦ by
    obtain ⟨r, hr, hmin⟩ := propPosicion_part1 hT hm (hMseq_mem n).1.le
      (hcar_sub (Mseq n) (hMseq_mem n)) (hpos_sub (Mseq n) (hMseq_mem n))
    exact ⟨r, hr, hmin t₀ ht₀ s₀' hs₀'⟩
  choose rseq hrseq hrle using hmin_seq
  have hcomp : IsCompact (symInterval T) := by rw [symInterval_def]; exact isCompact_Icc
  obtain ⟨r, hr, φ, hφ_mono, hφ_tend⟩ := hcomp.tendsto_subseq hrseq
  have hMφ : Tendsto (Mseq ∘ φ) atTop (𝓝 lam1) := hMseq_tend.comp hφ_mono.tendsto_atTop
  have hL_tend : Tendsto (fun k ↦ F (Mseq (φ k)) (rseq (φ k)) (rseq (φ k))) atTop
      (𝓝 (F lam1 r r)) :=
    (hcont r hr r hr).tendsto.comp (hMφ.prodMk_nhds (hφ_tend.prodMk_nhds hφ_tend))
  have hR_tend : Tendsto (fun k ↦ F (Mseq (φ k)) t₀ s₀') atTop (𝓝 (F lam1 t₀ s₀')) :=
    (hcont t₀ ht₀ s₀' hs₀').tendsto.comp
      (hMφ.prodMk_nhds (tendsto_const_nhds.prodMk_nhds tendsto_const_nhds))
  have hrr_le : F lam1 r r ≤ 0 := by
    rw [← hF_zero]
    exact le_of_tendsto_of_tendsto hL_tend hR_tend (Eventually.of_forall fun k ↦ hrle (φ k))
  have hrr_eq : F lam1 r r = 0 := le_antisymm hrr_le (hnn r hr r hr)
  rw [mem_symInterval_iff] at hr
  rcases le_or_gt 0 r with hr0 | hr0
  · exact ⟨r, ⟨hr0, hr.2⟩, hrr_eq⟩
  · refine ⟨-r, ⟨by linarith, by linarith [hr.1]⟩, ?_⟩
    rw [← hsym_lam r (mem_symInterval_iff.mpr hr) r (mem_symInterval_iff.mpr hr), hrr_eq]

/-! ### Section 5: General-`T` Theorem `\ref{teoautovalor}` (`m = 0` and `0 < m`) -/

private lemma greensHmm_eqOn_greensHmmZeroGeneral {T M : ℝ} (hT : 0 < T) (hM : M ≠ 0)
    (hdet : IsUnit (greensMatrixZero T M).det) :
    IsGreensKernelTot1 T 0 M (greensHmm T 0 M) ∧
      ∀ t ∈ symInterval T, ∀ s ∈ symInterval T,
        greensHmm T 0 M t s = greensHmmZeroGeneral T M t s := by
  have hKgen := isGreensKernelTot1_greensHmmZeroGeneral hT hM hdet
  have hK : IsGreensKernelTot1 T 0 M (greensHmm T 0 M) := by
    by_cases hT1 : T ≤ 1
    · exact isGreensKernelTot1_greensHmm_of_zero_small rfl hM hT hT1
    · have hnot : ¬ (IsNonResonantSimp T 0 ∧ IsUnit (greensMatrix T 0 M).det) := fun h ↦
        (isNonResonantSimp_iff.mp h.1) 0 (by simp)
      have hnot0 : ¬ ((0 : ℝ) = 0 ∧ M ≠ 0 ∧ 0 < T ∧ T ≤ 1) := fun h ↦ hT1 h.2.2.2
      exact greensHmm_of_isGreensKernel hnot hnot0 hKgen
  exact ⟨hK, isGreensKernelTot1_eqOn hK hKgen⟩

private lemma teoautovalor_general_zero {T : ℝ} (hT : 0 < T) :
    ∃ lam1 > 0,
      (∃ s₀ ∈ Icc (0 : ℝ) T, IsDirichletEigenShift T 0 s₀ lam1) ∧
      (∀ s₀ ∈ Icc (0 : ℝ) T, ∀ μ : ℝ, 0 < μ → IsDirichletEigenShift T 0 s₀ μ → lam1 ≤ μ) ∧
      ∀ M : ℝ, 0 ≤ M → 0 < (0 : ℝ) + M →
        (∀ H : ℝ → ℝ → ℝ, IsGreensKernelTot1 T 0 M H →
          ((∀ t ∈ symInterval T, ∀ s ∈ symInterval T, 0 < H t s) ↔ -(0 : ℝ) < M ∧ M < lam1)) ∧
        (M < lam1 →
          IsGreensKernelTot1 T 0 M (greensHmm T 0 M) ∧
            ∀ t ∈ symInterval T, ∀ s ∈ symInterval T, 0 < greensHmm T 0 M t s) := by
  let S : Set ℝ := {M : ℝ | 0 < M ∧ ∀ M' ∈ Ioo 0 M,
    IsUnit (greensMatrixZero T M').det ∧
    ∀ t ∈ symInterval T, ∀ s ∈ symInterval T, 0 < greensHmmZeroGeneral T M' t s}
  obtain ⟨ε, hε_pos, hε_mem⟩ := greensHmmZeroGeneral_pos_of_small hT
  have hS_ne : S.Nonempty := ⟨ε, hε_pos, hε_mem⟩
  have hS_bdd : BddAbove S := by
    refine ⟨(Real.pi / T) ^ 2, fun M hM ↦ ?_⟩
    by_contra hgt; push Not at hgt
    let M' : ℝ := ((Real.pi / T) ^ 2 + M) / 2
    have hM'_mem : M' ∈ Ioo 0 M :=
      ⟨by have := hM.1; dsimp only [M']; positivity, by dsimp only [M']; linarith⟩
    obtain ⟨hdet', hpos'⟩ := hM.2 M' hM'_mem
    have hK' := isGreensKernelTot1_greensHmmZeroGeneral hT hM'_mem.1.ne' hdet'
    exact not_greensKernel_pos_of_gt_pi_div_T_sq hT le_rfl (by dsimp only [M']; linarith) hK' hpos'
  let lam1 : ℝ := sSup S
  have hlam1_pos : 0 < lam1 := lt_of_lt_of_le hε_pos (le_csSup hS_bdd ⟨hε_pos, hε_mem⟩)
  have hbranch : ∀ M' ∈ Ioo 0 lam1, IsUnit (greensMatrixZero T M').det ∧
      ∀ t ∈ symInterval T, ∀ s ∈ symInterval T, 0 < greensHmmZeroGeneral T M' t s := by
    intro M' hM'
    obtain ⟨M₀, hM₀_mem, hlt⟩ := exists_lt_of_lt_csSup hS_ne hM'.2
    exact hM₀_mem.2 M' ⟨hM'.1, hlt⟩
  have hdet_lam1 : IsUnit (greensMatrixZero T lam1).det :=
    greensMatrixZero_isUnit_det_of_pos_branch hT hlam1_pos hbranch
  have hcont_lam1 : ∀ t ∈ symInterval T, ∀ s ∈ symInterval T,
      ContinuousAt (fun p : ℝ × ℝ × ℝ ↦ greensHmmZeroGeneral T p.1 p.2.1 p.2.2) (lam1, t, s) :=
    fun t _ s _ ↦ continuousAt_greensHmmZeroGeneral_joint hT hlam1_pos.ne' hdet_lam1 t s
  have hnot_pos_lam1 :
      ¬ (∀ t ∈ symInterval T, ∀ s ∈ symInterval T, 0 < greensHmmZeroGeneral T lam1 t s) := by
    intro hpos_lam1
    obtain ⟨δ₁, hδ₁, hdet_nhds⟩ := exists_nhds_det_isUnit (continuous_greensMatrixZero T) hdet_lam1
    obtain ⟨δ₂, hδ₂, hpos_nhds⟩ := exists_nhds_pos_of_pos_on_compact hcont_lam1 hpos_lam1
    let δ : ℝ := min δ₁ δ₂
    have hδ_pos : 0 < δ := lt_min hδ₁ hδ₂
    have hδ1 : δ ≤ δ₁ := min_le_left δ₁ δ₂
    have hδ2 : δ ≤ δ₂ := min_le_right δ₁ δ₂
    have hmem_S : lam1 + δ / 2 ∈ S := by
      refine ⟨by linarith, fun M' hM' ↦ ?_⟩
      rcases lt_trichotomy M' lam1 with hlt | rfl | hgt
      · exact hbranch M' ⟨hM'.1, hlt⟩
      · exact ⟨hdet_lam1, hpos_lam1⟩
      · exact ⟨hdet_nhds M' ⟨by linarith, by linarith [hM'.2]⟩,
          hpos_nhds M' ⟨by linarith, by linarith [hM'.2]⟩⟩
    have hle : lam1 + δ / 2 ≤ lam1 := le_csSup hS_bdd hmem_S
    linarith
  have hcar_lam1 := satisfiesPropCarah_greensHmmZeroGeneral hT hlam1_pos.ne' hdet_lam1
  obtain ⟨hnn_lam1, s₀, hs₀, hzero⟩ := exists_diag_zero_of_not_all_pos hT le_rfl hlam1_pos
    hcont_lam1
    (fun M' hM' ↦ satisfiesPropCarah_greensHmmZeroGeneral hT hM'.1.ne' (hbranch M' hM').1)
    (fun M' hM' ↦ (hbranch M' hM').2) hcar_lam1.symm_neg hnot_pos_lam1
  have hjump_lam1 := hasGreensUnitJumpAt_greensHmmZeroGeneral hT hdet_lam1 hs₀
  have hs₀_mem : s₀ ∈ symInterval T := mem_symInterval_iff.mpr ⟨by linarith [hs₀.1], hs₀.2⟩
  obtain ⟨z, hz_w21, hz_nn, hzNeg, hzPos, _, hz_ne, hz_ae⟩ :=
    isDirichletEigenShift_of_greensKernel_zero hT hs₀ hcar_lam1 hjump_lam1 hzero
      (fun t ht ↦ hnn_lam1 t ht s₀ hs₀_mem)
  refine ⟨lam1, hlam1_pos,
    ⟨s₀, hs₀, (isDirichletEigenShift_def _ _ _ _).mpr ⟨z, hz_w21, hz_ne, hzNeg, hzPos, hz_ae⟩⟩,
    fun s₁ hs₁ μ hμ_pos hμ_eig ↦ ?_, fun M hM0 hmM ↦ ?_⟩
  · by_contra hlt; push Not at hlt
    obtain ⟨hdet_μ, hpos_μ⟩ := hbranch μ ⟨hμ_pos, hlt⟩
    exact not_isDirichletEigenShift_of_greensKernel_pos hT hs₁
      (isGreensKernelTot1_greensHmmZeroGeneral hT hμ_pos.ne' hdet_μ)
      (satisfiesPropCarah_greensHmmZeroGeneral hT hμ_pos.ne' hdet_μ)
      (hasGreensUnitJumpAt_greensHmmZeroGeneral hT hdet_μ hs₁) hpos_μ hμ_eig
  · have hM_pos : 0 < M := by linarith
    refine ⟨fun H hH ↦ ⟨fun hpos_H ↦ ⟨by linarith, ?_⟩, fun ⟨_, hlt⟩ ↦ ?_⟩, fun hlt ↦ ?_⟩
    · by_contra hge; push Not at hge
      have hdet_M := greensMatrixZero_isUnit_det_of_isGreensKernelTot1 hT hM_pos.ne' hH
      have hK_gen := isGreensKernelTot1_greensHmmZeroGeneral hT hM_pos.ne' hdet_M
      have heq_M := isGreensKernelTot1_eqOn hH hK_gen
      have hpos_gen : ∀ t ∈ symInterval T, ∀ s ∈ symInterval T,
          0 < greensHmmZeroGeneral T M t s := fun t ht s hs ↦ by
        rw [← heq_M t ht s hs]; exact hpos_H t ht s hs
      rcases eq_or_lt_of_le hge with rfl | hgt
      · exact hnot_pos_lam1 hpos_gen
      · exact not_greensKernel_pos_of_gt_nonneg_shift_eigen hT hs₀ hgt hK_gen
          (satisfiesPropCarah_greensHmmZeroGeneral hT hM_pos.ne' hdet_M)
          (hasGreensUnitJumpAt_greensHmmZeroGeneral hT hdet_M hs₀)
          hz_w21 hz_nn hzNeg hzPos hz_ne hz_ae hpos_gen
    · obtain ⟨hdet_M, hpos_gen⟩ := hbranch M ⟨hM_pos, hlt⟩
      have heq_M := isGreensKernelTot1_eqOn hH
        (isGreensKernelTot1_greensHmmZeroGeneral hT hM_pos.ne' hdet_M)
      exact fun t ht s hs ↦ by rw [heq_M t ht s hs]; exact hpos_gen t ht s hs
    · obtain ⟨hdet_M, hpos_gen⟩ := hbranch M ⟨hM_pos, hlt⟩
      obtain ⟨hK_M, heq_M⟩ := greensHmm_eqOn_greensHmmZeroGeneral hT hM_pos.ne' hdet_M
      exact ⟨hK_M, fun t ht s hs ↦ by rw [heq_M t ht s hs]; exact hpos_gen t ht s hs⟩

private lemma teoautovalor_general_pos {T m : ℝ} (hT : 0 < T) (hm0 : 0 < m)
    (hm : m < (Real.pi / (2 * T)) ^ 2) :
    ∃ lam1 > 0,
      (∃ s₀ ∈ Icc (0 : ℝ) T, IsDirichletEigenShift T m s₀ lam1) ∧
      (∀ s₀ ∈ Icc (0 : ℝ) T, ∀ μ : ℝ, 0 < μ → IsDirichletEigenShift T m s₀ μ → lam1 ≤ μ) ∧
      ∀ M : ℝ, 0 ≤ M → 0 < m + M →
        (∀ H : ℝ → ℝ → ℝ, IsGreensKernelTot1 T m M H →
          ((∀ t ∈ symInterval T, ∀ s ∈ symInterval T, 0 < H t s) ↔ -m < M ∧ M < lam1)) ∧
        (M < lam1 →
          IsGreensKernelTot1 T m M (greensHmm T m M) ∧
            ∀ t ∈ symInterval T, ∀ s ∈ symInterval T, 0 < greensHmm T m M t s) := by
  have hnr : IsNonResonantSimp T m := isNonResonantSimp_of_pos_lt_pi_div_two_sq hT hm0 hm
  let S : Set ℝ := {M : ℝ | 0 < M ∧ ∀ M' ∈ Ico 0 M,
    IsUnit (greensMatrix T m M').det ∧
    ∀ t ∈ symInterval T, ∀ s ∈ symInterval T, 0 < greensHmmExplicit T m M' t s}
  have hA0 : greensMatrix T m 0 = 1 := by
    ext l j; rw [greensMatrix_def, Matrix.one_apply]; simp
  have hdet0 : IsUnit (greensMatrix T m 0).det := by rw [hA0, Matrix.det_one]; exact isUnit_one
  have hH0_eq : greensHmmExplicit T m 0 = greensGm T m := by
    ext t s; rw [greensHmmExplicit_def]; simp
  have hpos0 : ∀ t ∈ symInterval T, ∀ s ∈ symInterval T, 0 < greensHmmExplicit T m 0 t s := by
    rw [hH0_eq]; exact greensGm_pos_of_pos_lt_pi_div_two_sq hT hm0 hm
  have hcont0 : ∀ t ∈ symInterval T, ∀ s ∈ symInterval T,
      ContinuousAt (fun p : ℝ × ℝ × ℝ ↦ greensHmmExplicit T m p.1 p.2.1 p.2.2) (0, t, s) :=
    fun t _ s _ ↦ continuousAt_greensHmmExplicit_joint hT hnr hdet0 t s
  obtain ⟨δ₀₁, hδ₀₁, hdet0_nhds⟩ := exists_nhds_det_isUnit (continuous_greensMatrix T m) hdet0
  obtain ⟨δ₀₂, hδ₀₂, hpos0_nhds⟩ := exists_nhds_pos_of_pos_on_compact hcont0 hpos0
  let ε : ℝ := min δ₀₁ δ₀₂
  have hε_pos : 0 < ε := lt_min hδ₀₁ hδ₀₂
  have hε_mem : ε ∈ S := by
    refine ⟨hε_pos, fun M' hM' ↦ ?_⟩
    exact ⟨hdet0_nhds M' ⟨by linarith [hM'.1, hδ₀₁],
      lt_of_lt_of_le hM'.2 (by linarith [min_le_left δ₀₁ δ₀₂])⟩,
      hpos0_nhds M' ⟨by linarith [hM'.1, hδ₀₂],
        lt_of_lt_of_le hM'.2 (by linarith [min_le_right δ₀₁ δ₀₂])⟩⟩
  have hS_ne : S.Nonempty := ⟨ε, hε_mem⟩
  have hS_bdd : BddAbove S := by
    refine ⟨(Real.pi / T) ^ 2, fun M hM ↦ ?_⟩
    by_contra hgt; push Not at hgt
    let M' : ℝ := ((Real.pi / T) ^ 2 + M) / 2
    have hM'_mem : M' ∈ Ico 0 M :=
      ⟨by have := hM.1; dsimp only [M']; positivity, by dsimp only [M']; linarith⟩
    obtain ⟨hdet', hpos'⟩ := hM.2 M' hM'_mem
    have hK' : IsGreensKernelTot1 T m M' (greensHmmExplicit T m M') := by
      rw [← greensHmm_of_nonResonant hnr hdet']
      exact isGreensKernelTot1_greensHmm_of_nonResonant hT hnr hdet'
    exact not_greensKernel_pos_of_gt_pi_div_T_sq hT hm0.le (by dsimp only [M']; linarith) hK' hpos'
  let lam1 : ℝ := sSup S
  have hlam1_pos : 0 < lam1 := lt_of_lt_of_le hε_pos (le_csSup hS_bdd hε_mem)
  have hbranch : ∀ M' ∈ Ico 0 lam1, IsUnit (greensMatrix T m M').det ∧
      ∀ t ∈ symInterval T, ∀ s ∈ symInterval T, 0 < greensHmmExplicit T m M' t s := by
    intro M' hM'
    obtain ⟨M₀, hM₀_mem, hlt⟩ := exists_lt_of_lt_csSup hS_ne hM'.2
    exact hM₀_mem.2 M' ⟨hM'.1, hlt⟩
  have hdet_lam1 : IsUnit (greensMatrix T m lam1).det :=
    greensMatrix_isUnit_det_of_pos_branch hT hm0 hm hlam1_pos hbranch
  have hcont_lam1 : ∀ t ∈ symInterval T, ∀ s ∈ symInterval T,
      ContinuousAt (fun p : ℝ × ℝ × ℝ ↦ greensHmmExplicit T m p.1 p.2.1 p.2.2) (lam1, t, s) :=
    fun t _ s _ ↦ continuousAt_greensHmmExplicit_joint hT hnr hdet_lam1 t s
  have hnot_pos_lam1 :
      ¬ (∀ t ∈ symInterval T, ∀ s ∈ symInterval T, 0 < greensHmmExplicit T m lam1 t s) := by
    intro hpos_lam1
    obtain ⟨δ₁, hδ₁, hdet_nhds⟩ := exists_nhds_det_isUnit (continuous_greensMatrix T m) hdet_lam1
    obtain ⟨δ₂, hδ₂, hpos_nhds⟩ := exists_nhds_pos_of_pos_on_compact hcont_lam1 hpos_lam1
    let δ : ℝ := min δ₁ δ₂
    have hδ_pos : 0 < δ := lt_min hδ₁ hδ₂
    have hδ1 : δ ≤ δ₁ := min_le_left δ₁ δ₂
    have hδ2 : δ ≤ δ₂ := min_le_right δ₁ δ₂
    have hmem_S : lam1 + δ / 2 ∈ S := by
      refine ⟨by linarith, fun M' hM' ↦ ?_⟩
      rcases lt_trichotomy M' lam1 with hlt | rfl | hgt
      · exact hbranch M' ⟨hM'.1, hlt⟩
      · exact ⟨hdet_lam1, hpos_lam1⟩
      · exact ⟨hdet_nhds M' ⟨by linarith, by linarith [hM'.2]⟩,
          hpos_nhds M' ⟨by linarith, by linarith [hM'.2]⟩⟩
    have hle : lam1 + δ / 2 ≤ lam1 := le_csSup hS_bdd hmem_S
    linarith
  have hcar_lam1 : SatisfiesPropCarah T m lam1 (greensHmmExplicit T m lam1) := by
    rw [← greensHmm_of_nonResonant hnr hdet_lam1]
    exact satisfiesPropCarah_greensHmm_of_nonResonant hT hnr hdet_lam1
  obtain ⟨hnn_lam1, s₀, hs₀, hzero⟩ := exists_diag_zero_of_not_all_pos hT hm0.le hlam1_pos
    hcont_lam1
    (fun M' hM' ↦ by
      have hdet' := (hbranch M' ⟨hM'.1.le, hM'.2⟩).1
      rw [← greensHmm_of_nonResonant hnr hdet']
      exact satisfiesPropCarah_greensHmm_of_nonResonant hT hnr hdet')
    (fun M' hM' ↦ (hbranch M' ⟨hM'.1.le, hM'.2⟩).2) hcar_lam1.symm_neg hnot_pos_lam1
  have hjump_lam1 : HasGreensUnitJumpAt T s₀ (greensHmmExplicit T m lam1) := by
    rw [← greensHmm_of_nonResonant hnr hdet_lam1]
    exact hasGreensUnitJumpAt_greensHmm_of_nonResonant hT hnr hdet_lam1 hs₀
  have hs₀_mem : s₀ ∈ symInterval T := mem_symInterval_iff.mpr ⟨by linarith [hs₀.1], hs₀.2⟩
  obtain ⟨z, hz_w21, hz_nn, hzNeg, hzPos, _, hz_ne, hz_ae⟩ :=
    isDirichletEigenShift_of_greensKernel_zero hT hs₀ hcar_lam1 hjump_lam1 hzero
      (fun t ht ↦ hnn_lam1 t ht s₀ hs₀_mem)
  refine ⟨lam1, hlam1_pos,
    ⟨s₀, hs₀, (isDirichletEigenShift_def _ _ _ _).mpr ⟨z, hz_w21, hz_ne, hzNeg, hzPos, hz_ae⟩⟩,
    fun s₁ hs₁ μ hμ_pos hμ_eig ↦ ?_, fun M hM0 _ ↦ ?_⟩
  · by_contra hlt; push Not at hlt
    obtain ⟨hdet_μ, hpos_μ⟩ := hbranch μ ⟨hμ_pos.le, hlt⟩
    have hpos_μ' : ∀ t ∈ symInterval T, ∀ s ∈ symInterval T, 0 < greensHmm T m μ t s := by
      rw [greensHmm_of_nonResonant hnr hdet_μ]; exact hpos_μ
    exact not_isDirichletEigenShift_of_greensKernel_pos hT hs₁
      (isGreensKernelTot1_greensHmm_of_nonResonant hT hnr hdet_μ)
      (satisfiesPropCarah_greensHmm_of_nonResonant hT hnr hdet_μ)
      (hasGreensUnitJumpAt_greensHmm_of_nonResonant hT hnr hdet_μ hs₁) hpos_μ' hμ_eig
  · refine ⟨fun H hH ↦ ⟨fun hpos_H ↦ ⟨by linarith, ?_⟩, fun ⟨_, hlt⟩ ↦ ?_⟩, fun hlt ↦ ?_⟩
    · by_contra hge; push Not at hge
      have hdet_M := greensMatrix_isUnit_det_of_isGreensKernelTot1 hT hnr hH
      have hK_M := isGreensKernelTot1_greensHmm_of_nonResonant hT hnr hdet_M
      have heq_M := isGreensKernelTot1_eqOn hH hK_M
      have hpos_M : ∀ t ∈ symInterval T, ∀ s ∈ symInterval T, 0 < greensHmm T m M t s :=
        fun t ht s hs ↦ by rw [← heq_M t ht s hs]; exact hpos_H t ht s hs
      have hpos_exp : ∀ t ∈ symInterval T, ∀ s ∈ symInterval T,
          0 < greensHmmExplicit T m M t s := by
        rw [← greensHmm_of_nonResonant hnr hdet_M]; exact hpos_M
      rcases eq_or_lt_of_le hge with rfl | hgt
      · exact hnot_pos_lam1 hpos_exp
      · exact not_greensKernel_pos_of_gt_nonneg_shift_eigen hT hs₀ hgt hK_M
          (satisfiesPropCarah_greensHmm_of_nonResonant hT hnr hdet_M)
          (hasGreensUnitJumpAt_greensHmm_of_nonResonant hT hnr hdet_M hs₀)
          hz_w21 hz_nn hzNeg hzPos hz_ne hz_ae hpos_M
    · obtain ⟨hdet_M, hpos_exp⟩ := hbranch M ⟨hM0, hlt⟩
      have heq_M := isGreensKernelTot1_eqOn hH
        (isGreensKernelTot1_greensHmm_of_nonResonant hT hnr hdet_M)
      exact fun t ht s hs ↦ by
        rw [heq_M t ht s hs, greensHmm_of_nonResonant hnr hdet_M]
        exact hpos_exp t ht s hs
    · obtain ⟨hdet_M, hpos_exp⟩ := hbranch M ⟨hM0, hlt⟩
      exact ⟨isGreensKernelTot1_greensHmm_of_nonResonant hT hnr hdet_M, by
        rw [greensHmm_of_nonResonant hnr hdet_M]; exact hpos_exp⟩

/-- Full general-period (`T > 0`) sharp repaired Theorem `\ref{teoautovalor}`: for every `T > 0`
and `0 ≤ m < (π / (2 T))²`, there exists a smallest positive shifted Dirichlet eigenvalue
`lam1 > 0` across all shifts `s₀ ∈ [0, T]` such that for every `M ≥ 0` with `m + M > 0`, any
continuous Green's kernel `H` of Problem `(tot1)` satisfies `H > 0` on `[-T, T] × [-T, T]` if and
only if `-m < M < lam1`, and whenever `M < lam1`, `greensHmm T m M` is a strictly positive
continuous Green's kernel of Problem `(tot1)`. -/
theorem teoautovalor_general {T m : ℝ} (hT : 0 < T) (hm0 : 0 ≤ m)
    (hm : m < (Real.pi / (2 * T)) ^ 2) :
    ∃ lam1 > 0,
      (∃ s₀ ∈ Icc (0 : ℝ) T, IsDirichletEigenShift T m s₀ lam1) ∧
      (∀ s₀ ∈ Icc (0 : ℝ) T, ∀ μ : ℝ, 0 < μ → IsDirichletEigenShift T m s₀ μ → lam1 ≤ μ) ∧
      ∀ M : ℝ, 0 ≤ M → 0 < m + M →
        (∀ H : ℝ → ℝ → ℝ, IsGreensKernelTot1 T m M H →
          ((∀ t ∈ symInterval T, ∀ s ∈ symInterval T, 0 < H t s) ↔ -m < M ∧ M < lam1)) ∧
        (M < lam1 →
          IsGreensKernelTot1 T m M (greensHmm T m M) ∧
            ∀ t ∈ symInterval T, ∀ s ∈ symInterval T, 0 < greensHmm T m M t s) := by
  rcases hm0.eq_or_lt with rfl | hm_pos
  · exact teoautovalor_general_zero hT
  · exact teoautovalor_general_pos hT hm_pos hm

/-! ### Section 6: Non-vacuity witness for `T > 1` -/

/-- Non-vacuity witness for `teoautovalor_general` in the large-period regime `T > 1`:
at `T = 2`, `m = 1 / 10`, and `M = 0`, all standing hypotheses hold and `greensHmm 2 (1 / 10) 0`
is the strictly positive continuous Green's kernel of Problem `(tot1)`. -/
theorem teoautovalor_general_witness_gt_one :
    let T : ℝ := 2
    let m : ℝ := 1 / 10
    let M : ℝ := 0
    ∃ lam1 : ℝ,
      1 < T ∧ 0 ≤ m ∧ m < (Real.pi / (2 * T)) ^ 2 ∧ 0 ≤ M ∧ 0 < m + M ∧
      0 < lam1 ∧ M < lam1 ∧
      IsGreensKernelTot1 T m M (greensHmm T m M) ∧
      ∀ t ∈ symInterval T, ∀ s ∈ symInterval T, 0 < greensHmm T m M t s := by
  dsimp only
  have hm_lt : (1 / 10 : ℝ) < (Real.pi / (2 * 2)) ^ 2 := by
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    nlinarith
  obtain ⟨lam1, hlam1_pos, _, _, hM⟩ :=
    teoautovalor_general (T := 2) (m := 1 / 10) (by norm_num) (by norm_num) hm_lt
  obtain ⟨_, hker⟩ := hM 0 le_rfl (by norm_num)
  obtain ⟨hK, hpos⟩ := hker hlam1_pos
  exact ⟨lam1, by norm_num, by norm_num, hm_lt, le_rfl, by norm_num, hlam1_pos, hlam1_pos,
    hK, hpos⟩

end Papers.arxiv_2601_13291
