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

public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import Papers.arxiv_2609_29469.BalanceBox
public import Papers.arxiv_2609_29469.BiquadErrorMap
public import Papers.arxiv_2609_29469.WeightedPeck

import Mathlib.Analysis.Complex.ExponentialBounds
import Papers.arxiv_2609_29469.ApproxBounds

/-!
# Peck's Unequal-Weight Theorem for Real Biquadratic Fields

Formalization of the Section 5 box isomorphism `biquadY`, the `L = 1` norm bound, the flattened
exponential error `\eqref{eqn.FlatError}`, and Peck's unequal-weight theorem (`thm.Biquad`) for
`ℚ(√a, √b)` from Sections 1 and 5 of Dhanda, Flynn, and Haynes, *A geometric proof of Peck's
theorem* (`arXiv:2609.29469`).

## Main declarations

* `Papers.arxiv_2609_29469.biquadY`, `Papers.arxiv_2609_29469.biquadY_norm_bound`: the `L = 1`
  box isomorphism `Y : H ≃ₗ[ℝ] ℝ²` on the trace-zero hyperplane.
* `Papers.arxiv_2609_29469.errorMap_biquad_unitDeviation`: the flattened exponential error
  formula `\eqref{eqn.FlatError}` for totally positive multiplier units.
* `Papers.arxiv_2609_29469.biquad_weighted_peck_core`,
  `Papers.arxiv_2609_29469.biquad_weighted_peck`: Peck's unequal-weight theorem (`thm.Biquad`,
  `\eqref{eqn.BiquadConc}`) for `ℚ(√a, √b)` over all admissible pairs `f : Fin 2 → ℝ → ℝ`.

## Source correspondence

* `PeckGeomV2.11.tex` (arXiv:2609.29469), Section 1 (`thm.Biquad`, `\eqref{eqn.BiquadConc}`,
  lines 115–124) and Section 5 (lines 521–560, `\eqref{eqn.FlatError}`, `\eqref{eqn.BiquadErrors}`):
  `biquadY`, `biquadY_norm_bound`, `errorMap_biquad_unitDeviation`, `biquad_weighted_peck_core`,
  `biquad_weighted_peck`.

## Formalization Notes

None.
-/

public section

open Module NumberField NumberField.InfinitePlace

namespace Papers.arxiv_2609_29469

section BiquadBox

private noncomputable def biquadYInvFun (k₁ k₂ : Fin 3) (y : Fin 2 → ℝ) (k : Fin 3) : ℂ :=
  if k = k₁ then (((2 * y 0 - y 1) / 3 : ℝ) : ℂ)
  else if k = k₂ then (((2 * y 1 - y 0) / 3 : ℝ) : ℂ)
  else ((-(y 0 + y 1) / 3 : ℝ) : ℂ)

private lemma biquadYInvFun_im_eq_zero (k₁ k₂ : Fin 3) (y : Fin 2 → ℝ) (k : Fin 3) :
    (biquadYInvFun k₁ k₂ y k).im = 0 := by
  dsimp [biquadYInvFun]
  split_ifs <;> simp

private lemma biquadYInvFun_mem_conjugateSpace {K : IntermediateField ℚ ℝ} [NumberField K]
    (hdim : Module.finrank ℚ K = 3 + 1) (hnc : nrComplexPlaces K = 0)
    (k₁ k₂ : Fin 3) (y : Fin 2 → ℝ) :
    biquadYInvFun k₁ k₂ y ∈ conjugateSpace hdim := by
  rw [mem_conjugateSpace]
  exact ⟨fun k ↦ biquadYInvFun_im_eq_zero k₁ k₂ y _,
    fun j ↦ False.elim (by rw [hnc] at j; exact Fin.elim0 j)⟩

private lemma biquadYInvFun_mem_traceZeroSpace {K : IntermediateField ℚ ℝ} [NumberField K]
    (hdim : Module.finrank ℚ K = 3 + 1) (hnc : nrComplexPlaces K = 0)
    {k₁ k₂ k₃ : Fin 3} (hk₁₂ : k₁ ≠ k₂) (hk₁₃ : k₁ ≠ k₃) (hk₂₃ : k₂ ≠ k₃)
    (y : Fin 2 → ℝ) :
    (⟨biquadYInvFun k₁ k₂ y,
        biquadYInvFun_mem_conjugateSpace hdim hnc k₁ k₂ y⟩ : conjugateSpace hdim) ∈
      traceZeroSpace hdim := by
  rw [mem_traceZeroSpace]
  change ∑ k : Fin 3, biquadYInvFun k₁ k₂ y k = 0
  rw [sum_fin_three_of_pairwise_ne hk₁₂ hk₁₃ hk₂₃]
  simp only [biquadYInvFun, ↓reduceIte, hk₁₂.symm, hk₁₃.symm, hk₂₃.symm]
  push_cast
  ring

/-- The canonical linear isomorphism `Y : H ≃ₗ[ℝ] ℝ²` for a totally real quartic field
sending `ξ ↦ ((ξ k₁).re - (ξ k₃).re, (ξ k₂).re - (ξ k₃).re)`. -/
noncomputable def biquadY {K : IntermediateField ℚ ℝ} [NumberField K]
    (hdim : Module.finrank ℚ K = 3 + 1) (hnc : nrComplexPlaces K = 0)
    (k₁ k₂ k₃ : Fin 3) (hk₁₂ : k₁ ≠ k₂) (hk₁₃ : k₁ ≠ k₃) (hk₂₃ : k₂ ≠ k₃) :
    traceZeroSpace hdim ≃ₗ[ℝ] (Fin 2 → ℝ) where
  toFun ξ :=
    ![(((ξ : conjugateSpace hdim) : Fin 3 → ℂ) k₁).re -
        (((ξ : conjugateSpace hdim) : Fin 3 → ℂ) k₃).re,
      (((ξ : conjugateSpace hdim) : Fin 3 → ℂ) k₂).re -
        (((ξ : conjugateSpace hdim) : Fin 3 → ℂ) k₃).re]
  map_add' ξ η := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c ξ := by
    ext i
    fin_cases i <;> simp [Complex.real_smul] <;> ring
  invFun y :=
    ⟨⟨biquadYInvFun k₁ k₂ y, biquadYInvFun_mem_conjugateSpace hdim hnc k₁ k₂ y⟩,
      biquadYInvFun_mem_traceZeroSpace hdim hnc hk₁₂ hk₁₃ hk₂₃ y⟩
  left_inv ξ := by
    have hsum : ∑ k : Fin 3, ((ξ : conjugateSpace hdim) : Fin 3 → ℂ) k = 0 :=
      (mem_traceZeroSpace hdim).mp ξ.2
    have hsum_re : (((ξ : conjugateSpace hdim) : Fin 3 → ℂ) k₁).re +
        (((ξ : conjugateSpace hdim) : Fin 3 → ℂ) k₂).re +
        (((ξ : conjugateSpace hdim) : Fin 3 → ℂ) k₃).re = 0 := by
      have hre := congrArg Complex.re hsum
      rw [Complex.zero_re, Complex.re_sum, sum_fin_three_of_pairwise_ne hk₁₂ hk₁₃ hk₂₃] at hre
      exact hre
    ext1; ext1; ext k
    refine Complex.ext ?_ ((biquadYInvFun_im_eq_zero k₁ k₂ _ k).trans
      (conjugateSpace_im_eq_zero_of_nrComplexPlaces_zero hdim hnc ξ.1 k).symm)
    rcases (fin_three_cases_of_pairwise_ne hk₁₂ hk₁₃ hk₂₃).2 k with rfl | rfl | rfl
    · dsimp [biquadYInvFun]
      simp only [↓reduceIte, Complex.ofReal_re]
      change (2 * ((((ξ : conjugateSpace hdim) : Fin 3 → ℂ) k).re -
          (((ξ : conjugateSpace hdim) : Fin 3 → ℂ) k₃).re) -
        ((((ξ : conjugateSpace hdim) : Fin 3 → ℂ) k₂).re -
          (((ξ : conjugateSpace hdim) : Fin 3 → ℂ) k₃).re)) / 3 = _
      linarith
    · dsimp [biquadYInvFun]
      simp only [hk₁₂.symm, ↓reduceIte, Complex.ofReal_re]
      change (2 * ((((ξ : conjugateSpace hdim) : Fin 3 → ℂ) k).re -
          (((ξ : conjugateSpace hdim) : Fin 3 → ℂ) k₃).re) -
        ((((ξ : conjugateSpace hdim) : Fin 3 → ℂ) k₁).re -
          (((ξ : conjugateSpace hdim) : Fin 3 → ℂ) k₃).re)) / 3 = _
      linarith
    · dsimp [biquadYInvFun]
      simp only [hk₁₃.symm, hk₂₃.symm, ↓reduceIte, Complex.ofReal_re]
      change -(((((ξ : conjugateSpace hdim) : Fin 3 → ℂ) k₁).re -
          (((ξ : conjugateSpace hdim) : Fin 3 → ℂ) k).re) +
        ((((ξ : conjugateSpace hdim) : Fin 3 → ℂ) k₂).re -
          (((ξ : conjugateSpace hdim) : Fin 3 → ℂ) k).re)) / 3 = _
      linarith
  right_inv y := by
    ext i
    fin_cases i <;>
      simp [biquadYInvFun, hk₁₂.symm, hk₁₃.symm, hk₂₃.symm] <;> ring

@[simp, grind =]
theorem biquadY_apply_zero {K : IntermediateField ℚ ℝ} [NumberField K]
    (hdim : Module.finrank ℚ K = 3 + 1) (hnc : nrComplexPlaces K = 0)
    (k₁ k₂ k₃ : Fin 3) (hk₁₂ : k₁ ≠ k₂) (hk₁₃ : k₁ ≠ k₃) (hk₂₃ : k₂ ≠ k₃)
    (ξ : traceZeroSpace hdim) :
    biquadY hdim hnc k₁ k₂ k₃ hk₁₂ hk₁₃ hk₂₃ ξ 0 =
      (((ξ : conjugateSpace hdim) : Fin 3 → ℂ) k₁).re -
        (((ξ : conjugateSpace hdim) : Fin 3 → ℂ) k₃).re := by
  rw [biquadY]; rfl

@[simp, grind =]
theorem biquadY_apply_one {K : IntermediateField ℚ ℝ} [NumberField K]
    (hdim : Module.finrank ℚ K = 3 + 1) (hnc : nrComplexPlaces K = 0)
    (k₁ k₂ k₃ : Fin 3) (hk₁₂ : k₁ ≠ k₂) (hk₁₃ : k₁ ≠ k₃) (hk₂₃ : k₂ ≠ k₃)
    (ξ : traceZeroSpace hdim) :
    biquadY hdim hnc k₁ k₂ k₃ hk₁₂ hk₁₃ hk₂₃ ξ 1 =
      (((ξ : conjugateSpace hdim) : Fin 3 → ℂ) k₂).re -
        (((ξ : conjugateSpace hdim) : Fin 3 → ℂ) k₃).re := by
  rw [biquadY]; rfl

/-- **Equation `\eqref{eqn.LDef}` with `L = 1`**: for any permutation `(k₁, k₂, k₃)` of `Fin 3`,
`max ‖p‖ ‖θ(p)‖ ≤ 1 * ‖Y(θ(p))‖`. -/
theorem biquadY_norm_bound {K : IntermediateField ℚ ℝ} [NumberField K]
    (hdim : Module.finrank ℚ K = 3 + 1) (hnc : nrComplexPlaces K = 0)
    (k₁ k₂ k₃ : Fin 3) (hk₁₂ : k₁ ≠ k₂) (hk₁₃ : k₁ ≠ k₃) (hk₂₃ : k₂ ≠ k₃)
    (p : Fin 2 → ℝ) :
    max ‖p‖ ‖((thetaEquiv (by omega : 0 < 3) hdim p : conjugateSpace hdim) : Fin 3 → ℂ)‖ ≤
      1 * ‖biquadY hdim hnc k₁ k₂ k₃ hk₁₂ hk₁₃ hk₂₃
        (thetaEquiv (by omega : 0 < 3) hdim p)‖ := by
  let ξ := thetaEquiv (by omega : 0 < 3) hdim p
  let B : ℝ := ‖biquadY hdim hnc k₁ k₂ k₃ hk₁₂ hk₁₃ hk₂₃ ξ‖
  have hB : 0 ≤ B := norm_nonneg _
  have hsum : ∑ k : Fin 3, ((ξ : conjugateSpace hdim) : Fin 3 → ℂ) k = 0 :=
    (mem_traceZeroSpace hdim).mp ξ.2
  have hsum_re : (((ξ : conjugateSpace hdim) : Fin 3 → ℂ) k₁).re +
      (((ξ : conjugateSpace hdim) : Fin 3 → ℂ) k₂).re +
      (((ξ : conjugateSpace hdim) : Fin 3 → ℂ) k₃).re = 0 := by
    have hre := congrArg Complex.re hsum
    rw [Complex.zero_re, Complex.re_sum, sum_fin_three_of_pairwise_ne hk₁₂ hk₁₃ hk₂₃] at hre
    exact hre
  have hy0 : |(((ξ : conjugateSpace hdim) : Fin 3 → ℂ) k₁).re -
      (((ξ : conjugateSpace hdim) : Fin 3 → ℂ) k₃).re| ≤ B := by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm (biquadY hdim hnc k₁ k₂ k₃ hk₁₂ hk₁₃ hk₂₃ ξ) 0
  have hy1 : |(((ξ : conjugateSpace hdim) : Fin 3 → ℂ) k₂).re -
      (((ξ : conjugateSpace hdim) : Fin 3 → ℂ) k₃).re| ≤ B := by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm (biquadY hdim hnc k₁ k₂ k₃ hk₁₂ hk₁₃ hk₂₃ ξ) 1
  have habs_sub : ∀ {x y z : ℝ}, 3 * x = 2 * y - z → |y| ≤ B → |z| ≤ B → 3 * |x| ≤ 3 * B := by
    intro x y z hxyz hy hz
    rw [abs_le] at hy hz
    have h3x : |3 * x| ≤ 3 * B := by rw [hxyz, abs_le]; constructor <;> linarith
    rwa [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)] at h3x
  have hre_le : ∀ k : Fin 3, |(((ξ : conjugateSpace hdim) : Fin 3 → ℂ) k).re| ≤ B := by
    intro k
    have hx₁ : 3 * |(((ξ : conjugateSpace hdim) : Fin 3 → ℂ) k₁).re| ≤ 3 * B :=
      habs_sub (by linarith) hy0 hy1
    have hx₂ : 3 * |(((ξ : conjugateSpace hdim) : Fin 3 → ℂ) k₂).re| ≤ 3 * B :=
      habs_sub (by linarith) hy1 hy0
    have hx₃ : 3 * |(((ξ : conjugateSpace hdim) : Fin 3 → ℂ) k₃).re| ≤ 3 * B := by
      have h3 : 3 * (((ξ : conjugateSpace hdim) : Fin 3 → ℂ) k₃).re =
          -(((((ξ : conjugateSpace hdim) : Fin 3 → ℂ) k₁).re -
              (((ξ : conjugateSpace hdim) : Fin 3 → ℂ) k₃).re) +
            ((((ξ : conjugateSpace hdim) : Fin 3 → ℂ) k₂).re -
              (((ξ : conjugateSpace hdim) : Fin 3 → ℂ) k₃).re)) := by linarith
      rw [abs_le] at hy0 hy1
      have h3x : |3 * (((ξ : conjugateSpace hdim) : Fin 3 → ℂ) k₃).re| ≤ 3 * B := by
        rw [h3, abs_le]; constructor <;> linarith
      rwa [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)] at h3x
    rcases (fin_three_cases_of_pairwise_ne hk₁₂ hk₁₃ hk₂₃).2 k with rfl | rfl | rfl <;> linarith
  have hξ_le : ‖((ξ : conjugateSpace hdim) : Fin 3 → ℂ)‖ ≤ B := by
    rw [pi_norm_le_iff_of_nonneg hB]
    intro k
    rw [conjugateSpace_apply_eq_re_of_nrComplexPlaces_zero hdim hnc ξ.1 k, Complex.norm_real,
      Real.norm_eq_abs]
    exact hre_le k
  have hp_le : ‖p‖ ≤ B := by
    have hr : nrRealPlaces K - 1 = 3 := by
      have := nrRealPlaces_sub_one_add_two_mul_nrComplexPlaces hdim
      omega
    rw [pi_norm_le_iff_of_nonneg hB]
    intro i
    have hlt : i.val < (nrRealPlaces K - 1) + nrComplexPlaces K - 1 := by omega
    have hreal_i := thetaEquiv_apply_realIdx_of_lt (by omega : 0 < 3) hdim p ⟨i.val, by omega⟩ hlt
    have hidx_eq : thetaIndexEquiv (by omega : 0 < 3) hdim (Sum.inl ⟨i.val, hlt⟩) = i := by
      ext; rw [thetaIndexEquiv_inl_val]
    rw [hidx_eq] at hreal_i
    have hre_eq : (((ξ : conjugateSpace hdim) : Fin 3 → ℂ) (realIdx hdim ⟨i.val, by omega⟩)).re =
        p i := by
      simpa using congrArg Complex.re hreal_i
    rw [Real.norm_eq_abs, ← hre_eq]
    exact hre_le _
  rw [one_mul]
  exact max_le hp_le hξ_le

/-- **Equation `\eqref{eqn.FlatError}`**: for any totally positive unit `u ∈ Z_Λˣ` with `u > 1`,
`Ψ₁(ε(u)) = 2 α₁* α₂ exp(ζ_{k₃}) (exp(y₂) - 1)` and
`Ψ₂(ε(u)) = 2 α₁* α₃ exp(ζ_{k₃}) (exp(y₃) - 1)`. -/
theorem errorMap_biquad_unitDeviation {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hna : ¬ IsSquare a) (hnb : ¬ IsSquare b) (hnab : ¬ IsSquare (a * b)) :
    let hα := isRealNumberFieldBasis_biquad ha hb hna hnb hnab
    have : NumberField (IntermediateField.adjoin ℚ (Set.range (biquadAlpha a b))) := hα.numberField
    let hnc := biquad_nrComplexPlaces_eq_zero ha hb hna hnb hnab
    ∀ {k₁ k₂ k₃ : Fin 3} (hk₁₂ : k₁ ≠ k₂) (hk₁₃ : k₁ ≠ k₃) (hk₂₃ : k₂ ≠ k₃),
      sigmaConj hα.finrank_eq k₁ (hα.basis 2) = -(Real.sqrt (a : ℝ) : ℂ) →
      sigmaConj hα.finrank_eq k₁ (hα.basis 3) = (Real.sqrt (b : ℝ) : ℂ) →
      sigmaConj hα.finrank_eq k₁ (hα.basis 1) = -(Real.sqrt ((a * b : ℕ) : ℝ) : ℂ) →
      sigmaConj hα.finrank_eq k₂ (hα.basis 2) = (Real.sqrt (a : ℝ) : ℂ) →
      sigmaConj hα.finrank_eq k₂ (hα.basis 3) = -(Real.sqrt (b : ℝ) : ℂ) →
      sigmaConj hα.finrank_eq k₂ (hα.basis 1) = -(Real.sqrt ((a * b : ℕ) : ℝ) : ℂ) →
      sigmaConj hα.finrank_eq k₃ (hα.basis 2) = -(Real.sqrt (a : ℝ) : ℂ) →
      sigmaConj hα.finrank_eq k₃ (hα.basis 3) = -(Real.sqrt (b : ℝ) : ℂ) →
      sigmaConj hα.finrank_eq k₃ (hα.basis 1) = (Real.sqrt ((a * b : ℕ) : ℝ) : ℂ) →
      ∀ (u : (multiplierRing (basisLattice hα.basis))ˣ),
        NumberField.IsTotallyPositive (u : IntermediateField.adjoin ℚ
            (Set.range (biquadAlpha a b))) →
        let ζ := zetaVec (by omega : 0 < 3) hα.finrank_eq u
        let Y := biquadY hα.finrank_eq hnc k₁ k₂ k₃ hk₁₂ hk₁₃ hk₂₃
        let ε := unitDeviation hα.finrank_eq u
        errorMap hα.finrank_eq hα.basis (by omega) ε 1 =
            2 * (hα.basis.traceDual 1 : ℝ) * (hα.basis 2 : ℝ) *
              Real.exp (((ζ : conjugateSpace hα.finrank_eq) : Fin 3 → ℂ) k₃).re *
              (Real.exp (Y ζ 0) - 1) ∧
          errorMap hα.finrank_eq hα.basis (by omega) ε 2 =
            2 * (hα.basis.traceDual 1 : ℝ) * (hα.basis 3 : ℝ) *
              Real.exp (((ζ : conjugateSpace hα.finrank_eq) : Fin 3 → ℂ) k₃).re *
              (Real.exp (Y ζ 1) - 1) := by
  intro hα _ hnc k₁ k₂ k₃ hk₁₂ hk₁₃ hk₂₃ hk₁a hk₁b hk₁ab hk₂a hk₂b hk₂ab
    hk₃a hk₃b hk₃ab u hu ζ Y ε
  have hε_exp : ∀ k : Fin 3, ((ε : Fin 3 → ℂ) k).re =
      Real.exp (((ζ : conjugateSpace hα.finrank_eq) : Fin 3 → ℂ) k).re - 1 := fun k ↦ by
    have hunit := unitDeviation_eq_exp_zetaVec_sub_one (by omega : 0 < 3) hα.finrank_eq u hu k
    have hζ_eq := conjugateSpace_apply_eq_re_of_nrComplexPlaces_zero hα.finrank_eq hnc ζ.1 k
    have hre := congrArg Complex.re hunit
    rw [hζ_eq, ← Complex.ofReal_exp, Complex.sub_re, Complex.ofReal_re, Complex.one_re] at hre
    exact hre
  have h1 := errorMap_biquad_one ha hb hna hnb hnab hk₁₂ hk₁₃ hk₂₃
    hk₁a hk₂a hk₃a hk₁ab hk₂ab hk₃ab ε
  have h2 := errorMap_biquad_two ha hb hna hnb hnab hk₁₂ hk₁₃ hk₂₃
    hk₁b hk₂b hk₃b hk₁ab hk₂ab hk₃ab ε
  rw [hε_exp k₁, hε_exp k₃, sub_sub_sub_cancel_right] at h1
  rw [hε_exp k₂, hε_exp k₃, sub_sub_sub_cancel_right] at h2
  have hexp1 : Real.exp (((ζ : conjugateSpace hα.finrank_eq) : Fin 3 → ℂ) k₁).re -
      Real.exp (((ζ : conjugateSpace hα.finrank_eq) : Fin 3 → ℂ) k₃).re =
      Real.exp (((ζ : conjugateSpace hα.finrank_eq) : Fin 3 → ℂ) k₃).re *
        (Real.exp (Y ζ 0) - 1) := by
    rw [mul_sub, mul_one, ← Real.exp_add]
    have hy0 : Y ζ 0 = (((ζ : conjugateSpace hα.finrank_eq) : Fin 3 → ℂ) k₁).re -
        (((ζ : conjugateSpace hα.finrank_eq) : Fin 3 → ℂ) k₃).re :=
      biquadY_apply_zero _ _ _ _ _ _ _ _ _
    rw [hy0, add_sub_cancel]
  have hexp2 : Real.exp (((ζ : conjugateSpace hα.finrank_eq) : Fin 3 → ℂ) k₂).re -
      Real.exp (((ζ : conjugateSpace hα.finrank_eq) : Fin 3 → ℂ) k₃).re =
      Real.exp (((ζ : conjugateSpace hα.finrank_eq) : Fin 3 → ℂ) k₃).re *
        (Real.exp (Y ζ 1) - 1) := by
    rw [mul_sub, mul_one, ← Real.exp_add]
    have hy1 : Y ζ 1 = (((ζ : conjugateSpace hα.finrank_eq) : Fin 3 → ℂ) k₂).re -
        (((ζ : conjugateSpace hα.finrank_eq) : Fin 3 → ℂ) k₃).re :=
      biquadY_apply_one _ _ _ _ _ _ _ _ _
    rw [hy1, add_sub_cancel]
  rw [hexp1, ← mul_assoc] at h1
  rw [hexp2, ← mul_assoc] at h2
  exact ⟨h1, h2⟩

private lemma exp_half_lt_two : Real.exp (1 / 2 : ℝ) < 2 := by
  have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have hlt : Real.exp 1 < 4 := Real.exp_one_lt_d9.trans (by norm_num)
  nlinarith [Real.exp_pos (1 / 2 : ℝ)]

private lemma nat_ge_two_of_pos_of_not_isSquare {n : ℕ} (hn : 0 < n) (hns : ¬ IsSquare n) :
    2 ≤ n := by
  have h1 : n ≠ 1 := by
    rintro rfl
    exact hns ⟨1, by norm_num⟩
  omega

private lemma biquad_coeff_lt_one_half {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hnm : ¬ IsSquare m) :
    2 * (1 / (4 * Real.sqrt ((n * m : ℕ) : ℝ))) * Real.sqrt (n : ℝ) < 1 / 2 := by
  have hn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast nat_ge_two_of_pos_of_not_isSquare hm hnm
  have hm_gt1 : (1 : ℝ) < Real.sqrt (m : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  rw [Nat.cast_mul, Real.sqrt_mul (Nat.cast_pos.mpr hn).le]
  have hsimp : 2 * (1 / (4 * (Real.sqrt (n : ℝ) * Real.sqrt (m : ℝ)))) * Real.sqrt (n : ℝ) =
      1 / (2 * Real.sqrt (m : ℝ)) := by
    field_simp [hn_pos.ne']
    ring
  rw [hsimp, div_lt_div_iff₀ (by positivity) (by norm_num)]
  linarith

/-- **Core proof of Peck's unequal-weight conjecture (`thm.Biquad`) for `ℚ(√a, √b)`**:
for positive integers `a, b` with none of `a, b, ab` a square, there exist `C > 0` and
`T₀ ≥ 3` depending only on `a, b` such that for every admissible pair `f : Fin 2 → ℝ → ℝ` and
every `T ≥ T₀`, there is a positive integer `n ≤ T` satisfying
`‖n √(ab)‖ ≤ C n^{-1/3}`, `‖n √a‖ ≤ C n^{-1/3} / f₀(T)`, and
`‖n √b‖ ≤ C n^{-1/3} / f₁(T)`. -/
theorem biquad_weighted_peck_core {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hna : ¬ IsSquare a) (hnb : ¬ IsSquare b) (hnab : ¬ IsSquare (a * b)) :
    ∃ C > (0 : ℝ), ∃ T₀ ≥ (3 : ℝ),
      ∀ (f : Fin 2 → ℝ → ℝ),
        (∀ T ≥ (3 : ℝ), (∀ i : Fin 2, 1 ≤ f i T) ∧ ∏ i : Fin 2, f i T = Real.log T) →
        ∀ T ≥ T₀, ∃ n : ℕ, 0 < n ∧ (n : ℝ) ≤ T ∧
          Real.distInt ((n : ℝ) * biquadAlpha a b 0) ≤ C * (n : ℝ) ^ (-(1 : ℝ) / 3) ∧
          ∀ i : Fin 2,
            Real.distInt ((n : ℝ) * biquadAlpha a b i.succ) ≤
              C * (n : ℝ) ^ (-(1 : ℝ) / 3) / f i T := by
  let hα := isRealNumberFieldBasis_biquad ha hb hna hnb hnab
  let K := IntermediateField.adjoin ℚ (Set.range (biquadAlpha a b))
  have : NumberField K := hα.numberField
  let hdim : Module.finrank ℚ K = 3 + 1 := hα.finrank_eq
  let hnc := biquad_nrComplexPlaces_eq_zero ha hb hna hnb hnab
  let bas := hα.basis
  have hb0 : bas 0 = 1 := hα.basis_zero
  let Λ := basisLattice bas
  obtain ⟨k₁, k₂, k₃, hk₁₂, hk₁₃, hk₂₃, hk₁a, hk₁b, hk₁ab, hk₂a, hk₂b, hk₂ab,
    hk₃a, hk₃b, hk₃ab⟩ := exists_biquad_sigmaConj ha hb hna hnb hnab
  let Y := biquadY hdim hnc k₁ k₂ k₃ hk₁₂ hk₁₃ hk₂₃
  obtain ⟨C', hC'2, _, _, hbounds⟩ := approx_den_and_error_bounds hdim bas hb0 (by omega : 0 < 3)
  obtain ⟨J, hJ_pos, hbox⟩ := exists_balanced_unit_box_of_bound (d := 3) (by omega) hdim Λ Y
    one_pos (biquadY_norm_bound hdim hnc k₁ k₂ k₃ hk₁₂ hk₁₃ hk₂₃)
  have hC'0 : 0 < C' := by linarith
  let α₁star : ℝ := (bas.traceDual 1 : ℝ)
  let α₂ : ℝ := (bas 2 : ℝ)
  let α₃ : ℝ := (bas 3 : ℝ)
  have hα₁star_eq : α₁star = 1 / (4 * Real.sqrt ((a * b : ℕ) : ℝ)) :=
    biquad_traceDual_one ha hb hna hnb hnab
  have hα₂_eq : α₂ = Real.sqrt (a : ℝ) := (hα.basis_succ 1).trans (biquadAlpha_one a b)
  have hα₃_eq : α₃ = Real.sqrt (b : ℝ) := (hα.basis_succ 2).trans (biquadAlpha_two a b)
  have hα₁star_pos : 0 < α₁star := by
    rw [hα₁star_eq]
    have hrt : 0 < Real.sqrt ((a * b : ℕ) : ℝ) :=
      Real.sqrt_pos.mpr (Nat.cast_pos.mpr (mul_pos ha hb))
    exact one_div_pos.mpr (mul_pos (by norm_num) hrt)
  have hα₂_pos : 0 < α₂ := by rw [hα₂_eq]; exact Real.sqrt_pos.mpr (Nat.cast_pos.mpr ha)
  have hα₃_pos : 0 < α₃ := by rw [hα₃_eq]; exact Real.sqrt_pos.mpr (Nat.cast_pos.mpr hb)
  let M₀ : ℝ := max (16 * J) (1 / 8)
  have hM₀_pos : 0 < M₀ := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  let C : ℝ := C' ^ ((1 : ℝ) / 3) * max 2 (max (16 * α₁star * α₂ * M₀) (16 * α₁star * α₃ * M₀))
  have hC_pos : 0 < C := mul_pos (Real.rpow_pos_of_pos hC'0 _)
    (lt_of_lt_of_le (by norm_num) (le_max_left _ _))
  let T₀ : ℝ := max (max 3 (C' ^ 2)) (Real.exp ((128 * J) ^ 2))
  have hT₀_ge3 : 3 ≤ T₀ := (le_max_left _ _).trans (le_max_left _ _)
  refine ⟨C, hC_pos, T₀, hT₀_ge3, fun f hf T hT ↦ ?_⟩
  have hT3 : 3 ≤ T := hT₀_ge3.trans hT
  have hT_pos : 0 < T := by linarith
  have hT_sq : C' ^ 2 ≤ T := ((le_max_right _ _).trans (le_max_left _ _)).trans hT
  have hT_exp : Real.exp ((128 * J) ^ 2) ≤ T := (le_max_right _ _).trans hT
  have hT_div_gt : 1 < T / C' := by
    rw [one_lt_div hC'0]
    have h4 : C' < C' ^ 2 := by nlinarith
    exact h4.trans_le hT_sq
  have hlog_half : (1 / 2 : ℝ) * Real.log T ≤ Real.log (T / C') := by
    have h2log : 2 * Real.log C' ≤ Real.log T := by
      have hpow : Real.log (C' ^ 2) = 2 * Real.log C' := by rw [Real.log_pow, Nat.cast_ofNat]
      rw [← hpow]
      exact Real.log_le_log (sq_pos_of_pos hC'0) hT_sq
    rw [Real.log_div hT_pos.ne' hC'0.ne']
    linarith
  have hlogT_ge : (128 * J) ^ 2 ≤ Real.log T := (Real.le_log_iff_exp_le hT_pos).mpr hT_exp
  have hlogT_pos : 0 < Real.log T := by
    have hpos : (0 : ℝ) < (128 * J) ^ 2 := sq_pos_of_pos (by positivity)
    linarith
  have hlog_div_pos : 0 < Real.log (T / C') := lt_of_lt_of_le (by positivity) hlog_half
  have hlog_div_le : Real.log (T / C') ≤ Real.log T := by
    apply Real.log_le_log (by linarith)
    exact div_le_self hT_pos.le (by linarith)
  let J' : ℝ := J * Real.log T / Real.log (T / C')
  have hJ'_pos : 0 < J' := by positivity
  have hJ'_le : J' ≤ 2 * J := by
    dsimp [J']
    rw [div_le_iff₀ hlog_div_pos]
    calc J * Real.log T = (2 * J) * ((1 / 2 : ℝ) * Real.log T) := by ring
      _ ≤ (2 * J) * Real.log (T / C') := mul_le_mul_of_nonneg_left hlog_half (by positivity)
  have hsqrt_log : 128 * J ≤ Real.sqrt (Real.log T) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 128 * J)]
    exact Real.sqrt_le_sqrt hlogT_ge
  obtain ⟨hf_ge, hf_prod⟩ := hf T hT3
  have hf_prod' : f 0 T * f 1 T = Real.log T := by simpa [Fin.prod_univ_two] using hf_prod
  let i₁ : Fin 2 := if f 1 T ≤ f 0 T then 0 else 1
  let i₂ : Fin 2 := if f 1 T ≤ f 0 T then 1 else 0
  have hi_ne : i₁ ≠ i₂ := by
    dsimp [i₁, i₂]
    split_ifs <;> decide
  have hi_le : f i₂ T ≤ f i₁ T := by
    dsimp [i₁, i₂]
    split_ifs with h
    · exact h
    · exact (not_le.mp h).le
  have hfi₁_ge_sqrt : Real.sqrt (Real.log T) ≤ f i₁ T := by
    have hsq : Real.log T ≤ f i₁ T ^ 2 := by
      have hprod_eq : f i₁ T * f i₂ T = Real.log T := by
        dsimp [i₁, i₂]
        split_ifs
        · exact hf_prod'
        · rw [mul_comm]; exact hf_prod'
      have h1 : 0 ≤ f i₁ T := by linarith [hf_ge i₁]
      nlinarith [hi_le, hprod_eq]
    calc Real.sqrt (Real.log T) ≤ Real.sqrt (f i₁ T ^ 2) := Real.sqrt_le_sqrt hsq
      _ = f i₁ T := Real.sqrt_sq (by linarith [hf_ge i₁])
  let μ : Fin 2 → ℝ := fun i ↦ if i = i₁ then 8 * J' else 1 / 8
  have hμ_pos : ∀ i : Fin 2, 0 < μ i := fun i ↦ by
    dsimp [μ]; split_ifs <;> positivity
  have hμ_le_M₀ : ∀ i : Fin 2, μ i ≤ M₀ := fun i ↦ by
    dsimp [μ, M₀]
    split_ifs
    · exact le_trans (by linarith) (le_max_left _ _)
    · exact le_max_right _ _
  let η : Fin 2 → ℝ := fun i ↦ μ i / f i T
  have hη_pos : ∀ i : Fin 2, 0 < η i := fun i ↦ div_pos (hμ_pos i) (by linarith [hf_ge i])
  have hη_prod : ∏ i : Fin 2, η i = J / Real.log (T / C') := by
    rw [Fin.prod_univ_two]
    have hμ_prod : μ 0 * μ 1 = J' := by
      by_cases h : f 1 T ≤ f 0 T
      · simp [μ, i₁, h]; ring
      · simp [μ, i₁, h]
    calc (μ 0 / f 0 T) * (μ 1 / f 1 T)
        = (μ 0 * μ 1) / (f 0 T * f 1 T) := by ring
      _ = J' / Real.log T := by rw [hμ_prod, hf_prod']
      _ = J / Real.log (T / C') := by
          dsimp [J']
          field_simp [hlogT_pos.ne', hlog_div_pos.ne']
  have hη_i₂_le : η i₂ ≤ 1 / 8 := by
    have hμ₂ : μ i₂ = 1 / 8 := by dsimp [μ]; simp only [hi_ne.symm, ↓reduceIte]
    dsimp [η]
    rw [hμ₂]
    exact div_le_self (by norm_num) (hf_ge i₂)
  have hη_i₁_le : η i₁ ≤ 1 / 8 := by
    have hμ₁ : μ i₁ = 8 * J' := by dsimp [μ]; simp only [↓reduceIte]
    dsimp [η]
    rw [hμ₁]
    have hf_pos : 0 < f i₁ T := by linarith [hf_ge i₁]
    rw [div_le_iff₀ hf_pos]
    calc 8 * J' ≤ 16 * J := by linarith
      _ = (1 / 8 : ℝ) * (128 * J) := by ring
      _ ≤ (1 / 8 : ℝ) * Real.sqrt (Real.log T) := mul_le_mul_of_nonneg_left hsqrt_log (by norm_num)
      _ ≤ (1 / 8 : ℝ) * f i₁ T := mul_le_mul_of_nonneg_left hfi₁_ge_sqrt (by norm_num)
  have hη_norm : ‖η‖ ≤ 1 / 8 := by
    rw [pi_norm_le_iff_of_nonneg (by norm_num)]
    intro i
    rw [Real.norm_eq_abs, abs_of_pos (hη_pos i)]
    have hi_cases : i = i₁ ∨ i = i₂ := by
      by_cases h : f 1 T ≤ f 0 T <;> fin_cases i <;> simp [i₁, i₂, h]
    rcases hi_cases with rfl | rfl
    · exact hη_i₁_le
    · exact hη_i₂_le
  have hη_box_bound : 1 * ‖η‖ ≤ 1 / 4 := by linarith
  obtain ⟨u, hu_tp, hu1, huT, hy_bound, hζ_bound, _⟩ :=
    hbox η hT_div_gt hη_pos hη_prod hη_box_bound
  have hu0 : (0 : ℝ) < (u : K) := zero_lt_one.trans hu1
  let ζ := zetaVec (by omega : 0 < 3) hdim u
  let ε := unitDeviation hdim u
  have hζ_le_half : ‖((ζ : conjugateSpace hdim) : Fin 3 → ℂ)‖ ≤ 1 / 2 := by
    linarith [hζ_bound, hη_norm]
  have hζ_coord_le : ∀ k : Fin 3,
      |(((ζ : conjugateSpace hdim) : Fin 3 → ℂ) k).re| ≤ 1 / 2 := fun k ↦ by
    have hk := norm_le_pi_norm ((ζ : conjugateSpace hdim) : Fin 3 → ℂ) k
    rw [conjugateSpace_apply_eq_re_of_nrComplexPlaces_zero hdim hnc ζ.1 k, Complex.norm_real,
      Real.norm_eq_abs] at hk
    exact hk.trans hζ_le_half
  have hε_coord_le : ∀ k : Fin 3, |((ε : Fin 3 → ℂ) k).re| ≤ 1 := fun k ↦ by
    have hunit := unitDeviation_eq_exp_zetaVec_sub_one (by omega : 0 < 3) hdim u hu_tp k
    have hζ_eq := conjugateSpace_apply_eq_re_of_nrComplexPlaces_zero hdim hnc ζ.1 k
    have hre := congrArg Complex.re hunit
    rw [hζ_eq, ← Complex.ofReal_exp, Complex.sub_re, Complex.ofReal_re, Complex.one_re] at hre
    have hε_eq : ((ε : Fin 3 → ℂ) k).re =
        Real.exp (((ζ : conjugateSpace hdim) : Fin 3 → ℂ) k).re - 1 := hre
    rw [hε_eq]
    have h1 := Real.abs_exp_sub_one_le (by linarith [hζ_coord_le k] :
      |(((ζ : conjugateSpace hdim) : Fin 3 → ℂ) k).re| ≤ 1)
    linarith [hζ_coord_le k, h1]
  have hε_norm_le : ‖(ε : Fin 3 → ℂ)‖ ≤ 1 := by
    rw [pi_norm_le_iff_of_nonneg (by norm_num)]
    intro k
    rw [conjugateSpace_apply_eq_re_of_nrComplexPlaces_zero hdim hnc ε k, Complex.norm_real,
      Real.norm_eq_abs]
    exact hε_coord_le k
  obtain ⟨_, hq_le, _, _⟩ := hbounds u hu1 hε_norm_le
  obtain ⟨hflat1, hflat2⟩ := errorMap_biquad_unitDeviation ha hb hna hnb hnab hk₁₂ hk₁₃ hk₂₃
    hk₁a hk₁b hk₁ab hk₂a hk₂b hk₂ab hk₃a hk₃b hk₃ab u hu_tp
  have hexp_z3_lt : Real.exp (((ζ : conjugateSpace hdim) : Fin 3 → ℂ) k₃).re < 2 := by
    have hle : (((ζ : conjugateSpace hdim) : Fin 3 → ℂ) k₃).re ≤ 1 / 2 :=
      (le_abs_self _).trans (hζ_coord_le k₃)
    exact (Real.exp_le_exp.mpr hle).trans_lt exp_half_lt_two
  have hPsi0_le : |errorMap hdim bas (by omega) ε 0| ≤ 1 := by
    rw [errorMap_biquad_zero ha hb hna hnb hnab hk₁₂ hk₁₃ hk₂₃ hk₁ab hk₂ab hk₃ab ε]
    have htri : |(1 / 2 : ℝ) * (((ε : Fin 3 → ℂ) k₁).re + ((ε : Fin 3 → ℂ) k₂).re)| ≤
        (1 / 2 : ℝ) * (|((ε : Fin 3 → ℂ) k₁).re| + |((ε : Fin 3 → ℂ) k₂).re|) := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (by norm_num)
    linarith [hε_coord_le k₁, hε_coord_le k₂]
  have hPsi_tail_le : ∀ i : Fin 2, |errorMap hdim bas (by omega) ε i.succ| ≤
      16 * α₁star * (bas i.succ.succ : ℝ) * η i := by
    intro i
    have hy_le1 : |Y ζ i| ≤ 1 := by
      have hi_le' : |Y ζ i| ≤ 2 * η i := hy_bound i
      have hηi : η i ≤ 1 / 8 := by
        simpa [Real.norm_eq_abs, abs_of_pos (hη_pos i)] using
          (norm_le_pi_norm η i).trans hη_norm
      linarith
    have hexp_y_le : |Real.exp (Y ζ i) - 1| ≤ 4 * η i := by
      calc |Real.exp (Y ζ i) - 1| ≤ 2 * |Y ζ i| := Real.abs_exp_sub_one_le hy_le1
        _ ≤ 2 * (2 * η i) := mul_le_mul_of_nonneg_left (hy_bound i) (by norm_num)
        _ = 4 * η i := by ring
    have hcoeff_pos : 0 < 2 * α₁star * (bas i.succ.succ : ℝ) := by
      fin_cases i
      · exact mul_pos (mul_pos (by norm_num) hα₁star_pos) hα₂_pos
      · exact mul_pos (mul_pos (by norm_num) hα₁star_pos) hα₃_pos
    have hflat_i : errorMap hdim bas (by omega) ε i.succ =
        2 * α₁star * (bas i.succ.succ : ℝ) *
          Real.exp (((ζ : conjugateSpace hdim) : Fin 3 → ℂ) k₃).re *
          (Real.exp (Y ζ i) - 1) := by
      fin_cases i
      · exact hflat1
      · exact hflat2
    rw [hflat_i, abs_mul, abs_mul, abs_of_pos hcoeff_pos, abs_of_pos (Real.exp_pos _)]
    calc (2 * α₁star * (bas i.succ.succ : ℝ) *
            Real.exp (((ζ : conjugateSpace hdim) : Fin 3 → ℂ) k₃).re) *
          |Real.exp (Y ζ i) - 1|
        ≤ (2 * α₁star * (bas i.succ.succ : ℝ) * 2) * (4 * η i) := by
          gcongr
      _ = 16 * α₁star * (bas i.succ.succ : ℝ) * η i := by ring
  have hurpow_le1 : ((u : K) : ℝ) ^ (-(1 : ℝ) / 3) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hu1.le (by norm_num)
  have hurpow_pos : 0 < ((u : K) : ℝ) ^ (-(1 : ℝ) / 3) := Real.rpow_pos_of_pos hu0 _
  have htail_err : ∀ i : Fin 2,
      |(approxNum hdim bas (by omega) u i.succ : ℝ) -
          (approxDen hdim bas (by omega) u : ℝ) * (bas i.succ.succ : ℝ)| ≤
        16 * α₁star * (bas i.succ.succ : ℝ) * η i * ((u : K) : ℝ) ^ (-(1 : ℝ) / 3) := fun i ↦ by
    have herr := approx_error_eq_errorMap hdim hb0 (hd := by omega) u hu1 i.succ
    have hne0 : i.succ ≠ (⟨0, by omega⟩ : Fin 3) := Fin.succ_ne_zero i
    simp only [hne0, ↓reduceIte, zero_add, Nat.cast_ofNat] at herr
    rw [herr, abs_mul, abs_of_pos hurpow_pos, mul_comm]
    gcongr
    exact hPsi_tail_le i
  have hcoeff_bound : ∀ i : Fin 2, 2 * α₁star * (bas i.succ.succ : ℝ) < 1 / 2 := fun i ↦ by
    fin_cases i
    · change 2 * α₁star * α₂ < 1 / 2
      rw [hα₁star_eq, hα₂_eq]
      exact biquad_coeff_lt_one_half ha hb hnb
    · change 2 * α₁star * α₃ < 1 / 2
      rw [hα₁star_eq, hα₃_eq, mul_comm a b]
      exact biquad_coeff_lt_one_half hb ha hna
  have hsmall_tail : ∀ i : Fin 2,
      |(approxNum hdim bas (by omega) u i.succ : ℝ) -
          (approxDen hdim bas (by omega) u : ℝ) * (bas i.succ.succ : ℝ)| < 1 := fun i ↦ by
    have h1 := htail_err i
    have hηi : η i ≤ 1 / 8 := by
      simpa [Real.norm_eq_abs, abs_of_pos (hη_pos i)] using
        (norm_le_pi_norm η i).trans hη_norm
    have h2 : 16 * α₁star * (bas i.succ.succ : ℝ) * η i * ((u : K) : ℝ) ^ (-(1 : ℝ) / 3) ≤
        (8 * (2 * α₁star * (bas i.succ.succ : ℝ))) * (1 / 8 : ℝ) * 1 := by
      have hpos_left : 0 ≤ 16 * α₁star * (bas i.succ.succ : ℝ) := by
        fin_cases i
        · exact mul_nonneg (mul_nonneg (by norm_num) hα₁star_pos.le) hα₂_pos.le
        · exact mul_nonneg (mul_nonneg (by norm_num) hα₁star_pos.le) hα₃_pos.le
      calc 16 * α₁star * (bas i.succ.succ : ℝ) * η i * ((u : K) : ℝ) ^ (-(1 : ℝ) / 3)
          ≤ 16 * α₁star * (bas i.succ.succ : ℝ) * (1 / 8) * 1 := by gcongr
        _ = (8 * (2 * α₁star * (bas i.succ.succ : ℝ))) * (1 / 8) * 1 := by ring
    linarith [hcoeff_bound i]
  have hq_ne : approxDen hdim bas (by omega) u ≠ 0 := by
    refine approx_den_ne_zero hdim hu1 fun j hj ↦ ?_
    obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.mpr hj
    exact hsmall_tail i
  obtain ⟨hn_pos, hn_abs, hdist⟩ := distInt_mul_natAbs_le hq_ne (approxNum hdim bas (by omega) u)
    (biquadAlpha a b)
  let n : ℕ := (approxDen hdim bas (by omega) u).natAbs
  have hn_real_pos : (0 : ℝ) < n := by exact_mod_cast hn_pos
  have hn_le_T : (n : ℝ) ≤ T := by
    calc (n : ℝ) = |(approxDen hdim bas (by omega) u : ℝ)| := hn_abs
      _ ≤ C' * ((u : K) : ℝ) := hq_le
      _ ≤ C' * (T / C') := mul_le_mul_of_nonneg_left huT hC'0.le
      _ = T := mul_div_cancel₀ _ hC'0.ne'
  have hurpow_le_n :
      ((u : K) : ℝ) ^ (-(1 : ℝ) / 3) ≤ C' ^ ((1 : ℝ) / 3) * (n : ℝ) ^ (-(1 : ℝ) / 3) := by
    have hn_div : (n : ℝ) / C' ≤ ((u : K) : ℝ) :=
      (div_le_iff₀' hC'0).mpr (hn_abs.symm ▸ hq_le)
    have hr := Real.rpow_le_rpow_of_nonpos (z := -(1 : ℝ) / 3) (div_pos hn_real_pos hC'0) hn_div
      (by norm_num)
    have hsplit : ((n : ℝ) / C') ^ (-(1 : ℝ) / 3) =
        C' ^ ((1 : ℝ) / 3) * (n : ℝ) ^ (-(1 : ℝ) / 3) := by
      rw [Real.div_rpow hn_real_pos.le hC'0.le, div_eq_mul_inv, ← Real.rpow_neg hC'0.le,
        neg_div, neg_neg, mul_comm]
    exact hr.trans_eq hsplit
  refine ⟨n, hn_pos, hn_le_T, ?_, ?_⟩
  · have herr0 := approx_error_eq_errorMap hdim hb0 (hd := by omega) u hu1 (⟨0, by omega⟩ : Fin 3)
    simp only [↓reduceIte, Nat.cast_ofNat] at herr0
    have hbas0' : (bas (0 : Fin 3).succ : ℝ) = biquadAlpha a b 0 := hα.basis_succ 0
    rw [show (⟨0, by omega⟩ : Fin 3) = 0 from rfl, hbas0'] at herr0
    have h0_le : |(approxNum hdim bas (by omega) u 0 : ℝ) -
        (approxDen hdim bas (by omega) u : ℝ) * biquadAlpha a b 0| ≤
        2 * ((u : K) : ℝ) ^ (-(1 : ℝ) / 3) := by
      rw [herr0, abs_mul, abs_of_pos hurpow_pos]
      have h1add : |1 + errorMap hdim bas (by omega) ε 0| ≤ 2 := by
        calc |1 + errorMap hdim bas (by omega) ε 0|
            ≤ |(1 : ℝ)| + |errorMap hdim bas (by omega) ε 0| := abs_add_le _ _
          _ ≤ 1 + 1 := by rw [abs_one]; linarith
          _ = 2 := by norm_num
      linarith [mul_le_mul_of_nonneg_right h1add hurpow_pos.le]
    calc Real.distInt ((n : ℝ) * biquadAlpha a b 0)
        ≤ |(approxNum hdim bas (by omega) u 0 : ℝ) -
            (approxDen hdim bas (by omega) u : ℝ) * biquadAlpha a b 0| := hdist 0
      _ ≤ 2 * ((u : K) : ℝ) ^ (-(1 : ℝ) / 3) := h0_le
      _ ≤ 2 * (C' ^ ((1 : ℝ) / 3) * (n : ℝ) ^ (-(1 : ℝ) / 3)) := by gcongr
      _ = (C' ^ ((1 : ℝ) / 3) * 2) * (n : ℝ) ^ (-(1 : ℝ) / 3) := by ring
      _ ≤ C * (n : ℝ) ^ (-(1 : ℝ) / 3) := by
          dsimp [C]
          gcongr
          exact le_max_left _ _
  · intro i
    have hbas_i : (bas i.succ.succ : ℝ) = biquadAlpha a b i.succ := hα.basis_succ i.succ
    have hti := htail_err i
    rw [show |(approxNum hdim bas (by omega) u i.succ : ℝ) -
        (approxDen hdim bas (by omega) u : ℝ) * (bas i.succ.succ : ℝ)| =
        |(approxNum hdim bas (by omega) u i.succ : ℝ) -
          (approxDen hdim bas (by omega) u : ℝ) * biquadAlpha a b i.succ| by rw [hbas_i]] at hti
    have hf_pos : 0 < f i T := by linarith [hf_ge i]
    have hmax_i : 16 * α₁star * (bas i.succ.succ : ℝ) * M₀ ≤
        max 2 (max (16 * α₁star * α₂ * M₀) (16 * α₁star * α₃ * M₀)) := by
      fin_cases i
      · exact (le_max_left _ _).trans (le_max_right _ _)
      · exact (le_max_right _ _).trans (le_max_right _ _)
    calc Real.distInt ((n : ℝ) * biquadAlpha a b i.succ)
        ≤ |(approxNum hdim bas (by omega) u i.succ : ℝ) -
            (approxDen hdim bas (by omega) u : ℝ) * biquadAlpha a b i.succ| := hdist i.succ
      _ ≤ 16 * α₁star * (bas i.succ.succ : ℝ) * (μ i / f i T) *
            ((u : K) : ℝ) ^ (-(1 : ℝ) / 3) := hti
      _ ≤ 16 * α₁star * (bas i.succ.succ : ℝ) * (M₀ / f i T) *
            (C' ^ ((1 : ℝ) / 3) * (n : ℝ) ^ (-(1 : ℝ) / 3)) := by
          have hpos_left : 0 ≤ 16 * α₁star * (bas i.succ.succ : ℝ) := by
            fin_cases i
            · exact mul_nonneg (mul_nonneg (by norm_num) hα₁star_pos.le) hα₂_pos.le
            · exact mul_nonneg (mul_nonneg (by norm_num) hα₁star_pos.le) hα₃_pos.le
          have hdiv_le : μ i / f i T ≤ M₀ / f i T :=
            div_le_div_of_nonneg_right (hμ_le_M₀ i) hf_pos.le
          exact mul_le_mul (mul_le_mul_of_nonneg_left hdiv_le hpos_left) hurpow_le_n
            hurpow_pos.le (mul_nonneg hpos_left (div_nonneg hM₀_pos.le hf_pos.le))
      _ = (C' ^ ((1 : ℝ) / 3) * (16 * α₁star * (bas i.succ.succ : ℝ) * M₀)) *
            (n : ℝ) ^ (-(1 : ℝ) / 3) / f i T := by ring
      _ ≤ C * (n : ℝ) ^ (-(1 : ℝ) / 3) / f i T := by
          dsimp [C]
          gcongr

/-- **Theorem (`thm.Biquad`, `\eqref{eqn.BiquadConc}`)**: for positive integers `a, b` with none
of `a, b, a * b` a square, there exist `C > 0` and `T₀ ≥ 3` depending only on `a` and `b` such
that for every admissible pair `f : Fin (3 - 1) → ℝ → ℝ` (`IsAdmissible f`) and every `T ≥ T₀`,
there is a positive integer `n ≤ T` satisfying `‖n √(ab)‖ ≤ C n^{-1/3}`,
`‖n √a‖ ≤ C n^{-1/3} / f 0 T`, and `‖n √b‖ ≤ C n^{-1/3} / f 1 T`. -/
theorem biquad_weighted_peck {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hna : ¬ IsSquare a) (hnb : ¬ IsSquare b) (hnab : ¬ IsSquare (a * b)) :
    ∃ C > (0 : ℝ), ∃ T₀ ≥ (3 : ℝ),
      ∀ (f : Fin (3 - 1) → ℝ → ℝ), IsAdmissible f →
        ∀ T ≥ T₀, ∃ n : ℕ, 0 < n ∧ (n : ℝ) ≤ T ∧
          Real.distInt ((n : ℝ) * biquadAlpha a b 0) ≤ C * (n : ℝ) ^ (-(1 : ℝ) / 3) ∧
          ∀ i : Fin (3 - 1),
            Real.distInt ((n : ℝ) * biquadAlpha a b i.succ) ≤
              C * (n : ℝ) ^ (-(1 : ℝ) / 3) / f i T := by
  obtain ⟨C, hC, T₀, hT₀, hcore⟩ := biquad_weighted_peck_core ha hb hna hnb hnab
  exact ⟨C, hC, T₀, hT₀, fun f hf ↦ hcore f ((isAdmissible_iff f).mp hf)⟩

end BiquadBox

end Papers.arxiv_2609_29469
