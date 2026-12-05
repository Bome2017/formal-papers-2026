module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victory C. Obieke, Ameh Emmanuel Sunday,
   "An Energy Stable Approach for Learning Derivative Operators from Noisy Data for Maxwells
   Equations", arXiv:2601.01902 (v7), https://arxiv.org/abs/2601.01902. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_01902.FDRecovery

/-!
# Intended-Domain Non-Vacuity Witness for Section 4.1 FD Moment Recovery

Concrete Section 4.1 (`subsec:fd-recovery`, `main_inline_references.tex:552-564`) finite-difference
moment-constraint recovery and ablation witness on `N = 4`, `R = 1`, `L = 4`, `dx = 1`, `rho = 1`,
`M = 1`.

## Main results

* `Papers.arxiv_2601_01902.fd_recovery_witness_four_one`.

## Source correspondence

* Section 4.1 (`subsec:fd-recovery`, `main_inline_references.tex:548-573`):
  `fd_recovery_witness_four_one`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2601_01902

open Set
open scoped BigOperators Matrix

section PrivateHelpers

private lemma dotProduct_self_nonneg {ι : Type*} [Fintype ι] (v : ι → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

private lemma sum_stencilIdx_one (f : StencilIdx 1 → ℝ) :
    (∑ ℓ : StencilIdx 1, f ℓ) =
      f (stencilNegNat 1 le_rfl) + f stencilZero + f (stencilOfNat 1 le_rfl) := by
  have h0 : stencilEquivFin 1 0 = stencilNegNat 1 le_rfl := by ext; simp
  have h1 : stencilEquivFin 1 1 = stencilZero := by ext; simp
  have h2 : stencilEquivFin 1 2 = stencilOfNat 1 le_rfl := by ext; simp
  rw [← Equiv.sum_comp (stencilEquivFin 1), Fin.sum_univ_three, h0, h1, h2]

private lemma stencilNegNat_one_cast_real :
    ((stencilNegNat 1 le_rfl : StencilIdx 1).1 : ℝ) = -1 := by
  rw [coe_stencilNegNat]; push_cast; norm_num

private lemma stencilZero_one_cast_real :
    ((stencilZero : StencilIdx 1).1 : ℝ) = 0 := by
  rw [coe_stencilZero]; push_cast; norm_num

private lemma stencilOfNat_one_cast_real :
    ((stencilOfNat 1 le_rfl : StencilIdx 1).1 : ℝ) = 1 := by
  rw [coe_stencilOfNat]; push_cast; norm_num

end PrivateHelpers

/-- Concrete Section 4.1 (`subsec:fd-recovery`, `main_inline_references.tex:552-564`)
finite-difference moment-constraint recovery and ablation witness on `N = 4`, `R = 1`, `L = 4`,
`dx = 1`, `rho = 1`, `M = 1`:
1. On periodic Fourier training data `(E, H)` with target `b = A *ᵥ centeredDiffStencil 1`
   (`b ≠ 0`), moment-constrained ADMM at `lam = 0` recovers `centeredDiffStencil 1` with `μ = 0`
   and unique QP optimality on `{w | fdMomentMatrix *ᵥ w = fdMomentRhs 1} ∩ boxSet 1 1`.
2. Without moment constraints (skew-symmetry `constraintMatrix 1 *ᵥ w = 0` only), on constant
   training data `(E₀, H₀) = (1, 1)` (`b₀ = A₀ *ᵥ centeredDiffStencil 1 = 0`), standard ADMM from
   `(0, 0)` yields `0 ≠ centeredDiffStencil 1`, whereas moment-constrained ADMM still recovers
   `centeredDiffStencil 1` identically. -/
theorem fd_recovery_witness_four_one :
    let E : Fin 1 → ZMod 4 → ℝ :=
      fun _ i ↦ fourierSeriesField 4 1 (fun _ ↦ 1) (fun _ ↦ 0) (gridPoint 4 4 i)
    let H : Fin 1 → ZMod 4 → ℝ :=
      fun _ i ↦ fourierSeriesField 4 1 (fun _ ↦ 1) (fun _ ↦ Real.pi / 2) (gridPoint 4 4 i)
    let A := designMatrix 1 E H
    let wFD := centeredDiffStencil 1
    let b := A *ᵥ wFD
    let S : Set (StencilIdx 1 → ℝ) := {w | fdMomentMatrix *ᵥ w = fdMomentRhs 1} ∩ boxSet 1 1
    let E₀ : Fin 1 → ZMod 4 → ℝ := fun _ _ ↦ 1
    let H₀ : Fin 1 → ZMod 4 → ℝ := fun _ _ ↦ 1
    let A₀ := designMatrix 1 E₀ H₀
    let b₀ := A₀ *ᵥ wFD
    wFD ≠ 0 ∧ b ≠ 0 ∧
      IsUnit (fdMomentMatrix * fdMomentMatrixᵀ).det ∧
      fdMomentMatrix *ᵥ wFD = fdMomentRhs 1 ∧
      wFD ∈ boxSet 1 1 ∧
      admmKKTPrimal A b fdMomentMatrix (fdMomentRhs 1) 0 1 wFD 0 = wFD ∧
      admmKKTDual A b fdMomentMatrix (fdMomentRhs 1) 0 1 wFD 0 = 0 ∧
      (∃! wStar ∈ S, ∀ w ∈ S, lsObj A b 0 wStar ≤ lsObj A b 0 w) ∧
      admmPrimalUpdate A₀ b₀ 0 0 1 0 0 = 0 ∧
      admmPrimalUpdate A₀ b₀ 0 0 1 0 0 ≠ wFD ∧
      admmKKTPrimal A₀ b₀ fdMomentMatrix (fdMomentRhs 1) 0 1 0 0 = wFD := by
  intro E H A wFD b S E₀ H₀ A₀ b₀
  have hwFD_ne : wFD ≠ 0 := by
    intro h0
    have hv := congrFun h0 (stencilOfNat 1 le_rfl)
    rw [Pi.zero_apply] at hv
    dsimp only [wFD] at hv
    rw [centeredDiffStencil_apply, stencilOfNat_one_cast_real] at hv
    norm_num at hv
  have hH0 : H 0 0 = 1 := by
    have hv0 : (0 : ZMod 4).val = 0 := by decide
    simp only [H, fourierSeriesField_apply, Fin.sum_univ_one, Fin.val_zero, gridPoint_apply,
      gridStep_def, hv0]
    have harg : 2 * Real.pi * ((0 + 1 : ℕ) : ℝ) * (↑(0 : ℕ) * (4 / ↑(4 : ℕ))) / 4 +
        Real.pi / 2 = Real.pi / 2 := by push_cast; ring
    rw [harg, Real.sin_pi_div_two, mul_one]
  have hH2 : H 0 2 = -1 := by
    have hv2 : (2 : ZMod 4).val = 2 := by decide
    simp only [H, fourierSeriesField_apply, Fin.sum_univ_one, Fin.val_zero, gridPoint_apply,
      gridStep_def, hv2]
    have harg : 2 * Real.pi * ((0 + 1 : ℕ) : ℝ) * (↑(2 : ℕ) * (4 / ↑(4 : ℕ))) / 4 +
        Real.pi / 2 = Real.pi / 2 + Real.pi := by push_cast; ring
    rw [harg, Real.sin_add_pi, Real.sin_pi_div_two, one_mul]
  have hb_ne : b ≠ 0 := by
    intro hb0
    have hv := congrFun hb0 (0, false, 1)
    rw [Pi.zero_apply] at hv
    dsimp only [b, A] at hv
    rw [designMatrix_mulVec_false, convOp_apply, sum_stencilIdx_one] at hv
    have hz_neg : (1 : ZMod 4) + stencilIdxToZMod 4 (stencilNegNat 1 le_rfl) = 0 := by
      rw [stencilIdxToZMod_apply, coe_stencilNegNat]; push_cast; ring
    have hz_zero : (1 : ZMod 4) + stencilIdxToZMod 4 (stencilZero : StencilIdx 1) = 1 := by
      rw [stencilIdxToZMod_apply, coe_stencilZero]; push_cast; ring
    have hz_pos : (1 : ZMod 4) + stencilIdxToZMod 4 (stencilOfNat 1 le_rfl) = 2 := by
      rw [stencilIdxToZMod_apply, coe_stencilOfNat]; push_cast; ring
    rw [hz_neg, hz_zero, hz_pos, hH0, hH2] at hv
    dsimp only [wFD] at hv
    rw [centeredDiffStencil_apply, centeredDiffStencil_apply, centeredDiffStencil_apply,
      stencilNegNat_one_cast_real, stencilZero_one_cast_real, stencilOfNat_one_cast_real,
      zero_div, zero_mul] at hv
    norm_num at hv
  have hM_le : 1 / (2 * |(1 : ℝ)|) ≤ (1 : ℝ) := by norm_num
  obtain ⟨hw_rec, hμ_rec, _, _, _, hS_uniq⟩ := fdMoment_admm_recovery_lam_zero A 1 zero_lt_one hM_le
  have hmem_box : wFD ∈ boxSet 1 1 := (centeredDiffStencil_mem_boxSet_iff 1 1).mpr hM_le
  have hA₀_skew : ∀ w : StencilIdx 1 → ℝ, IsSkewStencil w → A₀ *ᵥ w = 0 := by
    intro w hw
    have hsum0 : ∑ ℓ : StencilIdx 1, w ℓ = 0 := by
      have hsym : w (stencilNegNat 1 le_rfl) = -w (stencilOfNat 1 le_rfl) := by
        have h := hw.neg_apply (stencilOfNat 1 le_rfl)
        rwa [stencilNeg_stencilOfNat] at h
      rw [sum_stencilIdx_one, hw.zero_apply, hsym]; ring
    ext ⟨s, bflag, i⟩
    dsimp only [A₀]
    rw [designMatrix_mulVec_eq, Pi.zero_apply]
    cases bflag
    · simp only [Bool.false_eq_true, ↓reduceIte, convOp_apply, H₀, mul_one]
      exact hsum0
    · simp only [↓reduceIte, convOp_apply, E₀, mul_one]
      exact hsum0
  have hb₀ : b₀ = 0 := hA₀_skew wFD (isSkewStencil_centeredDiffStencil 1)
  have hprimal₀ : admmPrimalUpdate A₀ b₀ 0 0 1 0 0 = 0 := by
    symm
    refine (isMinOn_admmAugLag_iff_eq_admmPrimalUpdate A₀ b₀ le_rfl zero_lt_one 0 0
      (zero_mem_eqFeasibleSet_zero 1)).mp fun w _ ↦ ?_
    change admmAugLag A₀ b₀ 0 1 0 0 0 ≤ admmAugLag A₀ b₀ 0 1 0 0 w
    have h0_val : admmAugLag A₀ b₀ 0 1 0 0 0 = 0 := by
      simp [admmAugLag_apply, hb₀, lsObj_apply]
    rw [h0_val, admmAugLag_apply, hb₀]
    have h1 : 0 ≤ lsObj A₀ 0 0 w := lsObj_nonneg A₀ 0 le_rfl w
    have h2 : 0 ≤ (1 / 2 : ℝ) * ((w - 0 + 0) ⬝ᵥ (w - 0 + 0)) :=
      mul_nonneg (by norm_num) (dotProduct_self_nonneg _)
    linarith
  exact ⟨hwFD_ne, hb_ne, isUnit_det_fdMomentMatrix_mul_transpose,
    fdMomentMatrix_mulVec_centeredDiffStencil 1, hmem_box, hw_rec, hμ_rec, hS_uniq,
    hprimal₀, fun h ↦ hwFD_ne (hprimal₀.symm.trans h).symm,
    admmKKTPrimal_fdMoment_eq_centeredDiffStencil A₀ b₀ 1 (by norm_num) 0 0⟩

end Papers.arxiv_2601_01902
