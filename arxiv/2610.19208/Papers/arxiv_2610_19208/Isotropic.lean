module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nora Serdyukova, "Pointwise minimax lower bounds under a multi-index constraint: the price of an
unknown orientation", arXiv:2610.19208 (v1, 2026-10-13), https://arxiv.org/abs/2610.19208v1.
Original paper copyright (c) 2026 Nora Serdyukova, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Papers.arxiv_2610_19208.Model

import PaperLib.Statistics.Nonparametric.Regression
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Isotropic Multi-Index Link and Rate Equivalence (`arXiv:2610.19208v1`)

This module formalizes the isotropic case $m = d$, $\boldsymbol{\beta} = (\beta, \dots, \beta)$
with $0 < \beta \le 1$ of Nora Serdyukova, *"Pointwise minimax lower bounds under a multi-index
constraint: the price of an unknown orientation"* (`arXiv:2610.19208v1`), showing that the
multi-index class $\mathbb{F}_{d, d}(\beta, L)$ is sandwiched between two isotropic Hölder
classes $\mathbb{H}_d(\beta, L)$ and $\mathbb{H}_d(\beta, d^{1 - \beta/2} L)$, so no
logarithmic loss occurs in the pointwise minimax rate.

## Main declarations

- `anisotropicHolderClass_subset_multiIndexClass`,
  `multiIndexClass_subset_anisotropicHolderClass`,
  `isotropic_multiIndexClass_sandwich`: function-class inclusions
  $\mathbb{H}_d(\beta, L) \subseteq \mathbb{F}_{d, d}(\beta, L) \subseteq
  \mathbb{H}_d(\beta, d^{1 - \beta/2} L)$ for $0 < \beta \le 1$.
- `not_multiIndexClass_subset_anisotropicHolderClass_two`,
  `not_anisotropicHolderClass_subset_multiIndexClass_two`: strict-inclusion
  separation witnesses at $d = 2$, $\beta = 1$, $L = 1$.
- `minimaxERisk_mono_class`,
  `isotropic_minimaxERisk_sandwich`,
  `isotropic_minimaxRate_transfer`: monotonicity of pointwise minimax $L^r$
  risk under function-class inclusion and rate transfer to $\mathbb{F}_{d, d}(\beta, L)$.
- `isotropic_stone_minimaxRate_of_bounded_design`,
  `isotropic_stone_gaussian_witness`: concrete Stone (1980)
  $n^{-\beta/(2\beta+d)}$ minimax rate equivalence over $\mathbb{F}_{d, d}(\beta, L)$ for
  $1 \le r \le 2$, instantiated at standard multivariate Gaussian design and standard normal noise.

## Source correspondence

From `multi-index_reg_submission_1.tex` (`arXiv:2610.19208v1`):

- Section 2, `\label{prop:iso}` and Section 3.5:
  `anisotropicHolderClass_subset_multiIndexClass`,
  `multiIndexClass_subset_anisotropicHolderClass`,
  `isotropic_multiIndexClass_sandwich`,
  `minimaxERisk_mono_class`,
  `isotropic_minimaxERisk_sandwich`,
  `isotropic_minimaxRate_transfer`,
  `isotropic_stone_minimaxRate_of_bounded_design`,
  `isotropic_stone_gaussian_witness`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal BigOperators Topology

namespace Papers.arxiv_2610_19208

open EuclideanSpace

/-! ### 1. Isotropic class sandwich (`0 < β ≤ 1`) and strict-separation witnesses -/


/-- Every isotropic Hölder function `f ∈ H_d(β, L)` belongs to the square multi-index class
`F_{d,d}(β, L)` via the identity matrix `Θ = 1`. -/
theorem anisotropicHolderClass_subset_multiIndexClass (d : ℕ) (β L : ℝ) :
    anisotropicHolderClass (fun _ : Fin d ↦ β) L ⊆
      multiIndexClass d d (fun _ : Fin d ↦ β) L := by
  intro f hf
  refine ⟨1, one_mem_stiefelMatrices d, f, hf, ?_⟩
  ext x
  change f x = f ((Matrix.toLpLin 2 2 (1 : Matrix (Fin d) (Fin d) ℝ)) x)
  rw [Matrix.toLpLin_one]
  rfl

/-- For `1 ≤ d`, `0 < β ≤ 1`, and `L > 0`, every multi-index function `F(x) = f(Θ x)` in
`F_{d,d}(β, L)` lies in the isotropic Hölder class `H_d(β, d^(1 - β/2) * L)`. -/
theorem multiIndexClass_subset_anisotropicHolderClass {d : ℕ} (hd : 1 ≤ d) {β L : ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hL : 0 < L) :
    multiIndexClass d d (fun _ : Fin d ↦ β) L ⊆
      anisotropicHolderClass (fun _ : Fin d ↦ β) ((d : ℝ) ^ (1 - β / 2) * L) := by
  rintro F ⟨Θ, hΘ, f, hf, rfl⟩
  rw [stiefelMatrices_self_iff_mem_orthogonalGroup] at hΘ
  rw [mem_anisotropicHolderClass_iff] at hf ⊢
  exact hf.comp_orthogonalGroup_of_le_one hd hβ0 hβ1 hL hΘ

/-- Combined isotropic class sandwich: for `1 ≤ d`, `0 < β ≤ 1`, and `L > 0`,
`H_d(β, L) ⊆ F_{d,d}(β, L) ⊆ H_d(β, d^(1 - β/2) * L)`. -/
theorem isotropic_multiIndexClass_sandwich {d : ℕ} (hd : 1 ≤ d) {β L : ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hL : 0 < L) :
    anisotropicHolderClass (fun _ : Fin d ↦ β) L ⊆
        multiIndexClass d d (fun _ : Fin d ↦ β) L ∧
      multiIndexClass d d (fun _ : Fin d ↦ β) L ⊆
        anisotropicHolderClass (fun _ : Fin d ↦ β) ((d : ℝ) ^ (1 - β / 2) * L) :=
  ⟨anisotropicHolderClass_subset_multiIndexClass d β L,
    multiIndexClass_subset_anisotropicHolderClass hd hβ0 hβ1 hL⟩

private lemma clampUnit_abs_le (u : ℝ) : |max (-1 : ℝ) (min 1 u)| ≤ 1 :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

private lemma clampUnit_lip (a b : ℝ) :
    |max (-1 : ℝ) (min 1 a) - max (-1 : ℝ) (min 1 b)| ≤ |a - b| := by
  have hmin : ∀ x y : ℝ, |min (1 : ℝ) x - min 1 y| ≤ |x - y| := fun x y ↦ by
    rcases le_total x 1 with hx | hx <;> rcases le_total y 1 with hy | hy
    · rw [min_eq_right hx, min_eq_right hy]
    · rw [min_eq_right hx, min_eq_left hy]
      exact abs_le.mpr ⟨by linarith [abs_sub_le x y 0, neg_le_abs (x - y)],
        by linarith [abs_nonneg (x - y)]⟩
    · rw [min_eq_left hx, min_eq_right hy]
      exact abs_le.mpr ⟨by linarith [abs_nonneg (x - y)],
        by linarith [le_abs_self (x - y)]⟩
    · rw [min_eq_left hx, min_eq_left hy, sub_self, abs_zero]
      exact abs_nonneg _
  have hmax : ∀ x y : ℝ, |max (-1 : ℝ) x - max (-1 : ℝ) y| ≤ |x - y| := fun x y ↦ by
    rcases le_total (-1 : ℝ) x with hx | hx <;> rcases le_total (-1 : ℝ) y with hy | hy
    · rw [max_eq_right hx, max_eq_right hy]
    · rw [max_eq_right hx, max_eq_left hy]
      exact abs_le.mpr ⟨by linarith [abs_nonneg (x - y)],
        by linarith [le_abs_self (x - y)]⟩
    · rw [max_eq_left hx, max_eq_right hy]
      exact abs_le.mpr ⟨by linarith [neg_le_abs (x - y)],
        by linarith [abs_nonneg (x - y)]⟩
    · rw [max_eq_left hx, max_eq_left hy, sub_self, abs_zero]
      exact abs_nonneg _
  exact (hmax _ _).trans (hmin a b)

/-- Strict-inclusion witness on `ℝ²` at `β = 1, L = 1`: `F_{2,2}(1, 1)` is strictly larger than
`H_2(1, 1)`, witnessed by rotating `f(z) = max (-1) (min 1 (z 0 + z 1))` by `45°`. -/
theorem not_multiIndexClass_subset_anisotropicHolderClass_two :
    ¬ multiIndexClass 2 2 (fun _ : Fin 2 ↦ (1 : ℝ)) 1 ⊆
      anisotropicHolderClass (fun _ : Fin 2 ↦ (1 : ℝ)) 1 := by
  intro hsub
  let s : ℝ := √2
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by norm_num)
  have hs_sq : s ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  let Θ : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i.1 = 0 then s⁻¹ else if j.1 = 0 then -s⁻¹ else s⁻¹
  have hΘ : Θ ∈ stiefelMatrices 2 2 := by
    have hΘ00 : Θ 0 0 = s⁻¹ := rfl
    have hΘ01 : Θ 0 1 = s⁻¹ := rfl
    have hΘ10 : Θ 1 0 = -s⁻¹ := rfl
    have hΘ11 : Θ 1 1 = s⁻¹ := rfl
    rw [mem_stiefelMatrices_iff]
    ext i j
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;>
      rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, Matrix.transpose_apply]
    · rw [hΘ00, hΘ01, Matrix.one_apply_eq]
      calc s⁻¹ * s⁻¹ + s⁻¹ * s⁻¹ = 2 * (s ^ 2)⁻¹ := by ring
        _ = 1 := by rw [hs_sq]; norm_num
    · rw [hΘ00, hΘ01, hΘ10, hΘ11, Matrix.one_apply_ne (by decide)]
      ring
    · rw [hΘ10, hΘ11, hΘ00, hΘ01, Matrix.one_apply_ne (by decide)]
      ring
    · rw [hΘ10, hΘ11, Matrix.one_apply_eq]
      calc (-s⁻¹) * (-s⁻¹) + s⁻¹ * s⁻¹ = 2 * (s ^ 2)⁻¹ := by ring
        _ = 1 := by rw [hs_sq]; norm_num
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ max (-1) (min 1 (z 0 + z 1))
  have hf_cont : Continuous f :=
    continuous_const.max (continuous_const.min
      ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).add
        (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1)))
  have hf_mem : f ∈ anisotropicHolderClass (fun _ : Fin 2 ↦ (1 : ℝ)) 1 := by
    rw [mem_anisotropicHolderClass_iff]
    intro k
    refine ⟨fun l hl _ ↦ ?_, fun l hl ↦ ?_, fun l hl z ↦ ?_, fun z τ ↦ ?_⟩
    · simp only [Real.strictFloorNat_one] at hl
      exact (Nat.not_lt_zero l hl).elim
    · simp only [Real.strictFloorNat_one] at hl
      cases Nat.le_zero.mp hl
      rwa [coordIterDeriv_zero_eq]
    · simp only [Real.strictFloorNat_one] at hl
      cases Nat.le_zero.mp hl
      rw [coordIterDeriv_zero]
      exact clampUnit_abs_le _
    · simp only [Real.strictFloorNat_one, coordIterDeriv_zero, Nat.cast_zero, sub_zero,
        Real.rpow_one, one_mul]
      refine (clampUnit_lip _ _).trans_eq ?_
      fin_cases k
      · have h0 : (z + τ • EuclideanSpace.single 0 (1 : ℝ)).ofLp 0 = z 0 + τ := by
          simp [EuclideanSpace.single]
        have h1 : (z + τ • EuclideanSpace.single 0 (1 : ℝ)).ofLp 1 = z 1 := by
          simp [EuclideanSpace.single]
        change |(z + τ • EuclideanSpace.single 0 (1 : ℝ)).ofLp 0 +
            (z + τ • EuclideanSpace.single 0 (1 : ℝ)).ofLp 1 - (z 0 + z 1)| = |τ|
        rw [h0, h1]
        ring_nf
      · have h0 : (z + τ • EuclideanSpace.single 1 (1 : ℝ)).ofLp 0 = z 0 := by
          simp [EuclideanSpace.single]
        have h1 : (z + τ • EuclideanSpace.single 1 (1 : ℝ)).ofLp 1 = z 1 + τ := by
          simp [EuclideanSpace.single]
        change |(z + τ • EuclideanSpace.single 1 (1 : ℝ)).ofLp 0 +
            (z + τ • EuclideanSpace.single 1 (1 : ℝ)).ofLp 1 - (z 0 + z 1)| = |τ|
        rw [h0, h1]
        ring_nf
  let F : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ f (Matrix.toEuclideanLin Θ x)
  have hF_multi : F ∈ multiIndexClass 2 2 (fun _ : Fin 2 ↦ (1 : ℝ)) 1 :=
    ⟨Θ, hΘ, f, hf_mem, rfl⟩
  have hF_holder := (mem_anisotropicHolderClass_iff).mp (hsub hF_multi)
  have hbound := hF_holder.holder_coordIterDeriv 1 0 (1 / 2)
  simp only [Real.strictFloorNat_one, coordIterDeriv_zero, Nat.cast_zero, sub_zero,
    Real.rpow_one, one_mul, zero_add] at hbound
  have hF0 : F 0 = 0 := by
    simp only [F, f, map_zero, PiLp.zero_apply, add_zero]
    norm_num
  have hFstep : F ((1 / 2 : ℝ) • EuclideanSpace.single 1 1) = s⁻¹ := by
    have h0 : (Matrix.toEuclideanLin Θ ((1 / 2 : ℝ) • EuclideanSpace.single 1 1)).ofLp 0 =
        s⁻¹ * (1 / 2) := by
      change (Θ.mulVec ((1 / 2 : ℝ) • EuclideanSpace.single 1 (1 : ℝ)).ofLp) 0 = _
      simp [Θ, Matrix.mulVec, dotProduct, EuclideanSpace.single]
    have h1 : (Matrix.toEuclideanLin Θ ((1 / 2 : ℝ) • EuclideanSpace.single 1 1)).ofLp 1 =
        s⁻¹ * (1 / 2) := by
      change (Θ.mulVec ((1 / 2 : ℝ) • EuclideanSpace.single 1 (1 : ℝ)).ofLp) 1 = _
      simp [Θ, Matrix.mulVec, dotProduct, EuclideanSpace.single]
    have hs_gt1 : 1 < s := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
    have hsum_lt1 : s⁻¹ < 1 := inv_lt_one_of_one_lt₀ hs_gt1
    change f (Matrix.toEuclideanLin Θ ((1 / 2 : ℝ) • EuclideanSpace.single 1 1)) = s⁻¹
    dsimp only [f]
    rw [show (Matrix.toEuclideanLin Θ ((1 / 2 : ℝ) • EuclideanSpace.single 1 1)) 0 +
        (Matrix.toEuclideanLin Θ ((1 / 2 : ℝ) • EuclideanSpace.single 1 1)) 1 = s⁻¹ by
      rw [h0, h1]; ring]
    rw [min_eq_right hsum_lt1.le, max_eq_right (by linarith [inv_pos.mpr hs_pos])]
  rw [hFstep, hF0, sub_zero, abs_of_pos (inv_pos.mpr hs_pos),
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at hbound
  have hs_lt2 : s < 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hcontra : (1 / 2 : ℝ) < s⁻¹ := by
    rw [one_div]
    exact (inv_lt_inv₀ (by norm_num) hs_pos).mpr hs_lt2
  linarith

/-- Strict-inclusion witness on `ℝ²` at `β = 1, L = 1`: `H_2(1, 2^(1 - 1/2))` is not contained in
`F_{2,2}(1, 1)`, witnessed by the constant function `g ≡ 2^(1 - 1/2)`. -/
theorem not_anisotropicHolderClass_subset_multiIndexClass_two :
    ¬ anisotropicHolderClass (fun _ : Fin 2 ↦ (1 : ℝ)) ((2 : ℝ) ^ (1 - 1 / 2 : ℝ)) ⊆
      multiIndexClass 2 2 (fun _ : Fin 2 ↦ (1 : ℝ)) 1 := by
  intro hsub
  let C : ℝ := (2 : ℝ) ^ (1 - 1 / 2 : ℝ)
  have hC_eq : C = √2 := by
    dsimp only [C]
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, Real.sqrt_eq_rpow]
  have hC_pos : 0 < C := by rw [hC_eq]; exact Real.sqrt_pos.mpr (by norm_num)
  let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ C
  have hg_mem : g ∈ anisotropicHolderClass (fun _ : Fin 2 ↦ (1 : ℝ)) C := by
    rw [mem_anisotropicHolderClass_iff]
    intro k
    refine ⟨fun l hl _ ↦ ?_, fun l hl ↦ ?_, fun l hl _ ↦ ?_, fun _ τ ↦ ?_⟩
    · simp only [Real.strictFloorNat_one] at hl
      exact (Nat.not_lt_zero l hl).elim
    · simp only [Real.strictFloorNat_one] at hl
      cases Nat.le_zero.mp hl
      rw [coordIterDeriv_zero_eq]
      exact continuous_const
    · simp only [Real.strictFloorNat_one] at hl
      cases Nat.le_zero.mp hl
      rw [coordIterDeriv_zero, abs_of_pos hC_pos]
    · simp only [Real.strictFloorNat_one, coordIterDeriv_zero]
      dsimp only [g]
      rw [sub_self, abs_zero]
      exact mul_nonneg hC_pos.le (Real.rpow_nonneg (abs_nonneg τ) _)
  have hbd := abs_le_of_mem_multiIndexClass (m := 2) (by decide) (hsub hg_mem) 0
  have hC_gt1 : 1 < C := by
    rw [hC_eq, ← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  dsimp only [g] at hbd
  rw [abs_of_pos hC_pos] at hbd
  linarith


/-! ### 2. Minimax risk monotonicity, rate transfer, and Stone (1980) instantiation -/


/-- Pointwise minimax extended-real $L^r$ estimation risk is monotone with respect to inclusion
of regression function classes. -/
theorem minimaxERisk_mono_class {d : ℕ} (n : ℕ) (r : ℝ)
    (t : EuclideanSpace ℝ (Fin d)) (μX : Measure (EuclideanSpace ℝ (Fin d)))
    (με : Measure ℝ) {FF₁ FF₂ : Set (EuclideanSpace ℝ (Fin d) → ℝ)} (hsub : FF₁ ⊆ FF₂) :
    (⨅ Fhat : {Fhat : (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) → ℝ | Measurable Fhat},
      ⨆ F : FF₁, pointwiseRegressionERisk n r t μX με Fhat.1 F.1) ≤
    (⨅ Fhat : {Fhat : (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) → ℝ | Measurable Fhat},
      ⨆ F : FF₂, pointwiseRegressionERisk n r t μX με Fhat.1 F.1) := by
  refine iInf_mono fun Fhat ↦ iSup_le fun F ↦ ?_
  exact le_iSup (fun G : FF₂ ↦ pointwiseRegressionERisk n r t μX με Fhat.1 G.1) ⟨F.1, hsub F.2⟩

/-- Pointwise minimax $L^r$ risk sandwich for the isotropic multi-index class `F_{d,d}(β, L)`
when `1 ≤ d`, `0 < β ≤ 1`, and `L > 0`. -/
theorem isotropic_minimaxERisk_sandwich {d : ℕ} (hd : 1 ≤ d) {β L : ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hL : 0 < L) (n : ℕ) (r : ℝ)
    (t : EuclideanSpace ℝ (Fin d)) (μX : Measure (EuclideanSpace ℝ (Fin d)))
    (με : Measure ℝ) :
    (⨅ Fhat : {Fhat : (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) → ℝ | Measurable Fhat},
      ⨆ F : EuclideanSpace.anisotropicHolderClass (fun _ : Fin d ↦ β) L,
        pointwiseRegressionERisk n r t μX με Fhat.1 F.1) ≤
      (⨅ Fhat : {Fhat : (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) → ℝ | Measurable Fhat},
        ⨆ F : multiIndexClass d d (fun _ : Fin d ↦ β) L,
          pointwiseRegressionERisk n r t μX με Fhat.1 F.1) ∧
    (⨅ Fhat : {Fhat : (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) → ℝ | Measurable Fhat},
      ⨆ F : multiIndexClass d d (fun _ : Fin d ↦ β) L,
        pointwiseRegressionERisk n r t μX με Fhat.1 F.1) ≤
      (⨅ Fhat : {Fhat : (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) → ℝ | Measurable Fhat},
        ⨆ F : EuclideanSpace.anisotropicHolderClass (fun _ : Fin d ↦ β)
            ((d : ℝ) ^ (1 - β / 2) * L),
          pointwiseRegressionERisk n r t μX με Fhat.1 F.1) :=
  ⟨minimaxERisk_mono_class n r t μX με
      (anisotropicHolderClass_subset_multiIndexClass d β L),
    minimaxERisk_mono_class n r t μX με
      (multiIndexClass_subset_anisotropicHolderClass hd hβ0 hβ1 hL)⟩

/-- Minimax rate transfer: whenever `rate` lower-bounds the pointwise minimax $L^r$ risk over
`H_d(β, L)` and upper-bounds it over `H_d(β, d^(1 - β/2) * L)`, `rate` is both a lower and upper
bound on the pointwise minimax $L^r$ risk over `F_{d,d}(β, L)`. -/
theorem isotropic_minimaxRate_transfer {d : ℕ} (hd : 1 ≤ d) {β L : ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hL : 0 < L)
    (r : ℝ) (t : EuclideanSpace ℝ (Fin d))
    (μX : Measure (EuclideanSpace ℝ (Fin d))) (με : Measure ℝ)
    (rate : ℕ → ℝ)
    (hlower : ∃ c₁ > 0, ∀ᶠ n in Filter.atTop,
      ENNReal.ofReal (c₁ * rate n) ≤
        ⨅ Fhat : {Fhat : (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) → ℝ | Measurable Fhat},
          ⨆ F : EuclideanSpace.anisotropicHolderClass (fun _ : Fin d ↦ β) L,
            pointwiseRegressionERisk n r t μX με Fhat.1 F.1)
    (hupper : ∃ c₂ > 0, ∀ᶠ n in Filter.atTop,
      (⨅ Fhat : {Fhat : (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) → ℝ | Measurable Fhat},
        ⨆ F : EuclideanSpace.anisotropicHolderClass (fun _ : Fin d ↦ β)
            ((d : ℝ) ^ (1 - β / 2) * L),
          pointwiseRegressionERisk n r t μX με Fhat.1 F.1) ≤
        ENNReal.ofReal (c₂ * rate n)) :
    (∃ c₁ > 0, ∀ᶠ n in Filter.atTop,
      ENNReal.ofReal (c₁ * rate n) ≤
        ⨅ Fhat : {Fhat : (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) → ℝ | Measurable Fhat},
          ⨆ F : multiIndexClass d d (fun _ : Fin d ↦ β) L,
            pointwiseRegressionERisk n r t μX με Fhat.1 F.1) ∧
    (∃ c₂ > 0, ∀ᶠ n in Filter.atTop,
      (⨅ Fhat : {Fhat : (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) → ℝ | Measurable Fhat},
        ⨆ F : multiIndexClass d d (fun _ : Fin d ↦ β) L,
          pointwiseRegressionERisk n r t μX με Fhat.1 F.1) ≤
        ENNReal.ofReal (c₂ * rate n)) := by
  refine ⟨?_, ?_⟩
  · rcases hlower with ⟨c₁, hc₁, hlow⟩
    refine ⟨c₁, hc₁, hlow.mono fun n hn ↦ ?_⟩
    exact hn.trans (isotropic_minimaxERisk_sandwich hd hβ0 hβ1 hL n r t μX με).1
  · rcases hupper with ⟨c₂, hc₂, hup⟩
    refine ⟨c₂, hc₂, hup.mono fun n hn ↦ ?_⟩
    exact (isotropic_minimaxERisk_sandwich hd hβ0 hβ1 hL n r t μX με).2.trans hn

private lemma measurePreserving_regressionSampleLaw {d : ℕ} (n : ℕ)
    {μX : Measure (EuclideanSpace ℝ (Fin d))} {με : Measure ℝ}
    [IsProbabilityMeasure μX] [IsProbabilityMeasure με]
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : Measurable F) :
    MeasurePreserving
      (fun p : (Fin n → EuclideanSpace ℝ (Fin d)) × (Fin n → ℝ) ↦
        fun i : Fin n ↦ (p.1 i, F (p.1 i) + p.2 i))
      ((Measure.pi fun _ : Fin n ↦ μX).prod (Measure.pi fun _ : Fin n ↦ με))
      (regressionSampleLaw n F μX με) := by
  have h1 := (measurePreserving_arrowProdEquivProdArrow
    (EuclideanSpace ℝ (Fin d)) ℝ (Fin n) (fun _ ↦ μX) (fun _ ↦ με)).symm
  let g : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin d) × ℝ :=
    fun q ↦ (q.1, F q.1 + q.2)
  have hg_meas : Measurable g :=
    measurable_fst.prodMk ((hF.comp measurable_fst).add measurable_snd)
  have _ : IsProbabilityMeasure (regressionPairLaw F μX με) :=
    isProbabilityMeasure_regressionPairLaw hF μX με
  have h2 : MeasurePreserving (fun ω i ↦ g (ω i))
      (Measure.pi fun _ : Fin n ↦ μX.prod με)
      (regressionSampleLaw n F μX με) := by
    refine ⟨Measurable.of_eval fun i ↦ hg_meas.comp (measurable_pi_apply i), ?_⟩
    rw [regressionSampleLaw_def]
    simp only [regressionPairLaw_def]
    exact Measure.pi_map_pi (fun _ ↦ hg_meas.aemeasurable)
  exact h2.comp h1

private lemma pointwiseRegressionERisk_le_two {d : ℕ} (n : ℕ) {r : ℝ} (hr0 : 0 < r) (hr2 : r ≤ 2)
    (t : EuclideanSpace ℝ (Fin d)) (μX : Measure (EuclideanSpace ℝ (Fin d))) (με : Measure ℝ)
    [IsProbabilityMeasure μX] [IsProbabilityMeasure με]
    {Fhat : (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) → ℝ} (hFhat : Measurable Fhat)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : Measurable F) :
    pointwiseRegressionERisk n r t μX με Fhat F ≤
      pointwiseRegressionERisk n 2 t μX με Fhat F := by
  have _ : IsProbabilityMeasure (regressionSampleLaw n F μX με) :=
    isProbabilityMeasure_regressionSampleLaw n hF μX με
  have herisk_eq : ∀ q : ℝ, 0 ≤ q →
      pointwiseRegressionERisk n q t μX με Fhat F =
        eLpNorm' (fun ω ↦ Fhat ω - F t) q (regressionSampleLaw n F μX με) := by
    intro q hq
    rw [pointwiseRegressionERisk_def, estimatorLpERisk_def, eLpNorm']
    congr 1
    refine lintegral_congr fun ω ↦ ?_
    rw [Real.dist_eq, ← eNorm_norm (Fhat ω - F t), Real.norm_eq_abs,
      Real.eNorm_eq_ofReal (abs_nonneg _), ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq]
  rw [herisk_eq r hr0.le, herisk_eq 2 (by norm_num)]
  exact eLpNorm'_le_eLpNorm'_of_exponent_le hr0 hr2 _
    (hFhat.sub measurable_const).aestronglyMeasurable

private lemma measurable_nadarayaWatsonEstimator_sample {d : ℕ} (n : ℕ) {K : ℝ → ℝ}
    (hK : Measurable K) (h : ℝ) (t : EuclideanSpace ℝ (Fin d)) :
    Measurable (fun ω : Fin n → EuclideanSpace ℝ (Fin d) × ℝ ↦
      nadarayaWatsonEstimator K h (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) t) := by
  have hK_coord : ∀ i : Fin n,
      Measurable (fun ω : Fin n → EuclideanSpace ℝ (Fin d) × ℝ ↦ K (dist t (ω i).1 / h)) :=
    fun i ↦ hK.comp (((continuous_const.dist continuous_id).measurable.comp
      (measurable_fst.comp (measurable_pi_apply i))).div_const h)
  have hdenom : Measurable (fun ω : Fin n → EuclideanSpace ℝ (Fin d) × ℝ ↦
      nadarayaWatsonDenom K h (fun i ↦ (ω i).1) t) :=
    Finset.measurable_sum Finset.univ fun i _ ↦ hK_coord i
  have hweight : ∀ i : Fin n,
      Measurable (fun ω : Fin n → EuclideanSpace ℝ (Fin d) × ℝ ↦
        nadarayaWatsonWeight K h (fun i ↦ (ω i).1) t i) := fun i ↦
    Measurable.ite (measurableSet_eq_fun hdenom measurable_const)
      measurable_const ((hK_coord i).div hdenom)
  exact Finset.measurable_sum Finset.univ fun i _ ↦
    (hweight i).mul (measurable_snd.comp (measurable_pi_apply i))

private lemma isotropic_stone_upper_bound {d : ℕ} (hd : 1 ≤ d) {β L' : ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hL' : 0 < L') {r : ℝ} (hr1 : 1 ≤ r) (hr2 : r ≤ 2)
    (t : EuclideanSpace ℝ (Fin d))
    (μX : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μX]
    (hball_mass : ∃ ρ > 0, ∃ c₀ > 0, ∀ r' ∈ Ioc 0 ρ,
      c₀ * r' ^ d ≤ μX.real (Metric.closedBall t r'))
    (με : Measure ℝ) [IsProbabilityMeasure με]
    (hε_lp : MemLp id 2 με) (hε_mean : ∫ y, y ∂με = 0) :
    ∃ c₂ > 0, ∀ᶠ n in Filter.atTop,
      (⨅ Fhat : {Fhat : (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) → ℝ | Measurable Fhat},
        ⨆ F : EuclideanSpace.anisotropicHolderClass (fun _ : Fin d ↦ β) L',
          pointwiseRegressionERisk n r t μX με Fhat.1 F.1) ≤
        ENNReal.ofReal (c₂ * (n : ℝ) ^ (-β / (2 * β + d))) := by
  have : NeZero d := ⟨by omega⟩
  rcases hball_mass with ⟨ρ, hρ, c₀, hc₀, hball⟩
  let K : ℝ → ℝ := Set.indicator (Set.Icc (0 : ℝ) 1) 1
  have hK_meas : Measurable K := measurable_const.indicator measurableSet_Icc
  have hK : ∀ u ≥ 0,
      (1 : ℝ) * (Set.Icc (0 : ℝ) 1).indicator 1 u ≤ K u ∧
        K u ≤ (1 : ℝ) * (Set.Icc (0 : ℝ) 1).indicator 1 u := fun _ _ ↦ ⟨by simp [K], by simp [K]⟩
  let v : ℝ := Var[id; με]
  have hv_nn : 0 ≤ v := variance_nonneg _ _
  let L'' : ℝ := (d : ℝ) ^ (1 - β / 2) * L'
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hL''_pos : 0 < L'' := mul_pos (Real.rpow_pos_of_pos hd_pos _) hL'
  let C : ℝ := L'' ^ 2 * (1 : ℝ) ^ (2 * β) + (2 * 1 * v / 1 + v + L' ^ 2) / (c₀ * (1 : ℝ) ^ (d : ℝ))
  have hC_pos : 0 < C := by
    dsimp only [C]
    positivity
  refine ⟨√C, Real.sqrt_pos.mpr hC_pos, ?_⟩
  have h_tend : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-1 / (2 * β + d))) atTop (𝓝 0) := by
    have hexp : 0 < (1 : ℝ) / (2 * β + d) := by positivity
    simpa only [Function.comp_def, neg_div, one_div] using
      (tendsto_rpow_neg_atTop hexp).comp tendsto_natCast_atTop_atTop
  have h_ev_ρ : ∀ᶠ (n : ℕ) in Filter.atTop, (n : ℝ) ^ (-1 / (2 * β + d)) < ρ :=
    h_tend.eventually (gt_mem_nhds hρ)
  filter_upwards [eventually_ge_atTop (1 : ℕ), h_ev_ρ] with n hn1 hnρ
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn1
  let h : ℝ := (1 : ℝ) * (n : ℝ) ^ (-1 / (2 * β + d))
  have hh_pos : 0 < h := by
    dsimp only [h]
    rw [one_mul]
    exact Real.rpow_pos_of_pos hn_pos _
  have hh_mem : h ∈ Ioc 0 ρ := ⟨hh_pos, by simpa [h] using hnρ.le⟩
  have hball_h : c₀ * h ^ (d : ℝ) ≤ μX.real (Metric.closedBall t (1 * h)) := by
    rw [one_mul, Real.rpow_natCast]
    exact hball h hh_mem
  let Fhat₀ : (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) → ℝ :=
    fun ω ↦ nadarayaWatsonEstimator K h (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) t
  have hFhat₀_meas : Measurable Fhat₀ := measurable_nadarayaWatsonEstimator_sample n hK_meas h t
  refine iInf_le_of_le ⟨Fhat₀, hFhat₀_meas⟩ (iSup_le fun ⟨F, hF⟩ ↦ ?_)
  have hF_holder : EuclideanSpace.IsAnisotropicHolder (fun _ : Fin d ↦ β) L' F :=
    (EuclideanSpace.mem_anisotropicHolderClass_iff).mp hF
  have hF_meas : Measurable F := hF_holder.continuous.measurable
  have hF_t : F t ^ 2 ≤ L' ^ 2 := by
    have habs : |F t| ≤ L' := hF_holder.abs_le t
    exact sq_le_sq.mpr (by rw [abs_of_pos hL']; exact habs)
  have hF_lip : ∀ u, |F u - F t| ≤ L'' * dist t u ^ β := fun u ↦ by
    have hsub := hF_holder.abs_sub_le_rpow_norm_of_le_one hd hβ0 hβ1 hL'.le t (u - t)
    rw [add_sub_cancel] at hsub
    simpa only [L'', dist_comm, dist_eq_norm, norm_sub_rev] using hsub
  let μ_ε : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ με
  have hε_indep : Pairwise fun i j ↦
      (fun ε : Fin n → ℝ ↦ ε i) ⟂ᵢ[μ_ε] (fun ε : Fin n → ℝ ↦ ε j) :=
    fun _ _ hij ↦ (iIndepFun_pi (μ := fun _ : Fin n ↦ με) (X := fun _ ↦ id)
      (fun _ ↦ aemeasurable_id)).indepFun hij
  have hε_lp_i : ∀ i : Fin n, MemLp (fun ε : Fin n → ℝ ↦ ε i) 2 μ_ε :=
    fun i ↦ hε_lp.comp_measurePreserving (measurePreserving_eval (fun _ : Fin n ↦ με) i)
  have hε_mean_i : ∀ i : Fin n, ∫ ε : Fin n → ℝ, ε i ∂μ_ε = 0 := fun i ↦ by
    have hmp := measurePreserving_eval (fun _ : Fin n ↦ με) i
    have hint := integral_map (μ := μ_ε) (φ := Function.eval i) (f := id)
      (measurable_pi_apply i).aemeasurable aestronglyMeasurable_id
    rw [hmp.map_eq] at hint
    simp only [id_eq] at hint
    rw [← hint, hε_mean]
  have hε_var_i : ∀ i : Fin n, Var[fun ε : Fin n → ℝ ↦ ε i; μ_ε] ≤ v := fun i ↦ by
    have hmp := measurePreserving_eval (fun _ : Fin n ↦ με) i
    change Var[id ∘ Function.eval i; μ_ε] ≤ v
    rw [← variance_map aemeasurable_id (measurable_pi_apply i).aemeasurable, hmp.map_eq]
  have hmse := mse_nadarayaWatsonEstimator_prod_le_minimax μX μ_ε (r := 1) (c₁ := 1) (c₂ := 1)
    (c₀ := c₀) (d := (d : ℝ)) (c := 1) (h := h) (L := L'') (β := β) (v := v) (z := t) (m := F)
    one_pos le_rfl hK_meas hK hF_meas hL''_pos.le hβ0 hF_lip hc₀ hd_pos one_pos (by simp [h])
    hball_h hε_indep hε_lp_i hε_mean_i hε_var_i
  have hint_prod := integrable_nadarayaWatsonEstimator_sub_sq_prod μX μ_ε (r := 1) (c₁ := 1)
    (c₂ := 1) (h := h) (L := L'') (β := β) (v := v) (z := t) (m := F)
    one_pos le_rfl hK_meas hK hF_meas hL''_pos.le hβ0 hF_lip hh_pos
    hε_indep hε_lp_i hε_mean_i hε_var_i
  have hmp := measurePreserving_regressionSampleLaw n (μX := μX) (με := με) hF_meas
  let g_sample : (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) → ℝ := fun ω ↦ (Fhat₀ ω - F t) ^ 2
  have hg_meas : Measurable g_sample := (hFhat₀_meas.sub measurable_const).pow_const 2
  have hg_comp : (fun p : (Fin n → EuclideanSpace ℝ (Fin d)) × (Fin n → ℝ) ↦
      g_sample (fun i ↦ (p.1 i, F (p.1 i) + p.2 i))) =
      fun p ↦ (nadarayaWatsonEstimator K h p.1 (fun i ↦ F (p.1 i) + p.2 i) t - F t) ^ 2 := by
    ext p; rfl
  have hint_sample : Integrable g_sample (regressionSampleLaw n F μX με) := by
    refine (hmp.integrable_comp hg_meas.aestronglyMeasurable).mp ?_
    simpa [Function.comp_def, hg_comp] using hint_prod
  have hint_eq : ∫ ω, g_sample ω ∂(regressionSampleLaw n F μX με) =
      ∫ p : (Fin n → EuclideanSpace ℝ (Fin d)) × (Fin n → ℝ),
        (nadarayaWatsonEstimator K h p.1 (fun i ↦ F (p.1 i) + p.2 i) t - F t) ^ 2
        ∂((Measure.pi fun _ : Fin n ↦ μX).prod μ_ε) := by
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hg_meas.aestronglyMeasurable]
  have hint_dist : Integrable (fun ω ↦ dist (Fhat₀ ω) (F t) ^ (2 : ℝ))
      (regressionSampleLaw n F μX με) := by
    have hfun : (fun ω ↦ dist (Fhat₀ ω) (F t) ^ (2 : ℝ)) = g_sample := by
      ext ω
      rw [Real.dist_eq, Real.rpow_two, sq_abs]
    rwa [hfun]
  have hmse_C : ∫ ω, g_sample ω ∂(regressionSampleLaw n F μX με) ≤
      C * (n : ℝ) ^ (-2 * β / (2 * β + d)) := by
    rw [hint_eq]
    refine hmse.trans ?_
    simp only [Fintype.card_fin]
    have hpow_nn : 0 ≤ (n : ℝ) ^ (-2 * β / (2 * β + d)) :=
      Real.rpow_nonneg hn_pos.le _
    refine mul_le_mul_of_nonneg_right ?_ hpow_nn
    dsimp only [C]
    gcongr
  have hrisk_le : pointwiseRegressionERisk n 2 t μX με Fhat₀ F ≤
      ENNReal.ofReal (√C * (n : ℝ) ^ (-β / (2 * β + d))) := by
    rw [← ofReal_pointwiseRegressionRisk_eq n two_pos t μX με Fhat₀ F hint_dist]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [pointwiseRegressionRisk_def, estimatorLpRisk_def]
    have hdist_eq : (fun ω ↦ dist (Fhat₀ ω) (F t) ^ (2 : ℝ)) = g_sample := by
      ext ω
      rw [Real.dist_eq, Real.rpow_two, sq_abs]
    rw [hdist_eq]
    have hnn_int : 0 ≤ ∫ ω, g_sample ω ∂(regressionSampleLaw n F μX με) :=
      integral_nonneg fun _ ↦ sq_nonneg _
    calc (∫ ω, g_sample ω ∂(regressionSampleLaw n F μX με)) ^ (1 / (2 : ℝ))
        ≤ (C * (n : ℝ) ^ (-2 * β / (2 * β + d))) ^ (1 / (2 : ℝ)) :=
          Real.rpow_le_rpow hnn_int hmse_C (by norm_num)
      _ = C ^ (1 / (2 : ℝ)) * ((n : ℝ) ^ (-2 * β / (2 * β + d))) ^ (1 / (2 : ℝ)) :=
          Real.mul_rpow hC_pos.le (Real.rpow_nonneg hn_pos.le _)
      _ = √C * (n : ℝ) ^ (-β / (2 * β + d)) := by
          rw [← Real.sqrt_eq_rpow, ← Real.rpow_mul hn_pos.le]
          congr 2
          ring
  exact (pointwiseRegressionERisk_le_two n (by linarith) hr2 t μX με hFhat₀_meas hF_meas).trans
    hrisk_le

private lemma integral_sq_bump_scale_shift {d : ℕ}
    (w : ContDiffBump (0 : ℝ)) (c_w δ : ℝ) (hδ : 0 < δ)
    (t : EuclideanSpace ℝ (Fin d)) :
    let W : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ c_w * ∏ k : Fin d, (⇑w) (z k)
    let F₁ : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun x ↦ W (WithLp.toLp 2 fun k ↦ (x k - t k) / δ)
    Integrable (fun x ↦ F₁ x ^ 2) volume ∧
      ∫ x : EuclideanSpace ℝ (Fin d), F₁ x ^ 2 =
        c_w ^ 2 * δ ^ d * (∫ u : ℝ, (⇑w) u ^ 2) ^ d := by
  intro W F₁
  have hw2_cont : Continuous (fun u : ℝ ↦ (⇑w) u ^ 2) := w.continuous.pow 2
  have hw2_supp : HasCompactSupport (fun u : ℝ ↦ (⇑w) u ^ 2) :=
    w.hasCompactSupport.comp_left (g := fun u : ℝ ↦ u ^ 2) (by norm_num)
  have hw2_int : Integrable (fun u : ℝ ↦ (⇑w) u ^ 2) volume :=
    hw2_cont.integrable_of_hasCompactSupport hw2_supp
  have hterm_int : ∀ k : Fin d,
      Integrable (fun u : ℝ ↦ (⇑w) ((u - t k) / δ) ^ 2) volume := fun k ↦ by
    have hsc : Integrable (fun u : ℝ ↦ (⇑w) (δ⁻¹ * u) ^ 2) volume :=
      (integrable_comp_mul_left_iff (fun u ↦ (⇑w) u ^ 2) (inv_ne_zero hδ.ne')).mpr hw2_int
    have hsh : Integrable (fun u : ℝ ↦ (⇑w) (δ⁻¹ * (u - t k)) ^ 2) volume := by
      simpa [sub_eq_add_neg] using hsc.comp_sub_right (t k)
    refine hsh.congr (ae_of_all _ fun u ↦ ?_)
    simp only [div_eq_inv_mul]
  have hpi_int : Integrable (fun y : Fin d → ℝ ↦ ∏ k : Fin d, (⇑w) ((y k - t k) / δ) ^ 2)
      volume :=
    Integrable.fintype_prod hterm_int
  have he_mp := PiLp.volume_preserving_toLp (Fin d)
  have he_emb : MeasurableEmbedding (@WithLp.toLp 2 (Fin d → ℝ)) :=
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding
  have hprod_int : Integrable
      (fun x : EuclideanSpace ℝ (Fin d) ↦ ∏ k : Fin d, (⇑w) ((x k - t k) / δ) ^ 2) volume := by
    rw [← he_mp.integrable_comp_emb he_emb]
    simpa [Function.comp_def] using hpi_int
  have hfun_sq : (fun x : EuclideanSpace ℝ (Fin d) ↦ F₁ x ^ 2) =
      fun x ↦ c_w ^ 2 * ∏ k : Fin d, (⇑w) ((x k - t k) / δ) ^ 2 := by
    ext x
    simp only [F₁, W, mul_pow, Finset.prod_pow]
  refine ⟨by rw [hfun_sq]; exact hprod_int.const_mul (c_w ^ 2), ?_⟩
  rw [hfun_sq, integral_const_mul]
  have he_int : ∫ x : EuclideanSpace ℝ (Fin d), ∏ k : Fin d, (⇑w) ((x k - t k) / δ) ^ 2 =
      ∫ y : Fin d → ℝ, ∏ k : Fin d, (⇑w) ((y k - t k) / δ) ^ 2 := by
    rw [← he_mp.integral_comp he_emb]
  rw [he_int, integral_fintype_prod_volume_eq_prod (f := fun k u ↦ (⇑w) ((u - t k) / δ) ^ 2)]
  have hterm_eq : ∀ k : Fin d,
      ∫ u : ℝ, (⇑w) ((u - t k) / δ) ^ 2 = δ * ∫ u : ℝ, (⇑w) u ^ 2 := fun k ↦ by
    have hshift : ∫ u : ℝ, (⇑w) ((u - t k) / δ) ^ 2 = ∫ u : ℝ, (⇑w) (u / δ) ^ 2 :=
      integral_sub_right_eq_self (fun u : ℝ ↦ (⇑w) (u / δ) ^ 2) (t k)
    rw [hshift, Measure.integral_comp_div (fun u : ℝ ↦ (⇑w) u ^ 2) δ, smul_eq_mul, abs_of_pos hδ]
  simp_rw [hterm_eq, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring

private lemma isotropic_stone_lower_bound {d : ℕ} (hd : 1 ≤ d) {β L : ℝ}
    (hβ0 : 0 < β) (hL : 0 < L) {r : ℝ} (hr1 : 1 ≤ r)
    (t : EuclideanSpace ℝ (Fin d))
    (μX : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μX]
    {𝔤 : ℝ} (hdesign : HasBoundedProjectedDensities μX 𝔤)
    (με : Measure ℝ) [IsProbabilityMeasure με]
    {p : ℝ → ℝ} {q Q : ℝ} (hp : HasPositiveNoiseDensity με p)
    (hnoise : HasNoiseRatioBound p q Q) :
    ∃ c₁ > 0, ∀ᶠ (n : ℕ) in Filter.atTop,
      ENNReal.ofReal (c₁ * (n : ℝ) ^ (-β / (2 * β + d))) ≤
        ⨅ Fhat : {Fhat : (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) → ℝ | Measurable Fhat},
          ⨆ F : EuclideanSpace.anisotropicHolderClass (fun _ : Fin d ↦ β) L,
            pointwiseRegressionERisk n r t μX με Fhat.1 F.1 := by
  have : NeZero d := ⟨by omega⟩
  let w : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  obtain ⟨c_w, hcw_pos, _, hW_holder⟩ :=
    EuclideanSpace.exists_pos_product_bump_isAnisotropicHolder (m := d)
      (fun _ : Fin d ↦ β) (fun _ ↦ hβ0) w
  let W : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ c_w * ∏ k : Fin d, (⇑w) (z k)
  have hW0 : W 0 = c_w := by
    have hw0 : (⇑w) (0 : ℝ) = 1 := w.one_of_mem_closedBall (Metric.mem_closedBall_self w.rIn_pos.le)
    simp [W, hw0]
  let I_w : ℝ := ∫ u : ℝ, (⇑w) u ^ 2
  have hIw_nn : 0 ≤ I_w := integral_nonneg fun _ ↦ sq_nonneg _
  have hQ_pos : 0 < Q := hnoise.2.1
  have h𝔤_pos : 0 < 𝔤 := hdesign.1
  let C_chi : ℝ := Q * 𝔤 * L ^ 2 * c_w ^ 2 * I_w ^ d
  have hC_chi_nn : 0 ≤ C_chi := by positivity
  let c_chi : ℝ := Real.exp C_chi
  have hc_chi_ge1 : 1 ≤ c_chi := Real.one_le_exp hC_chi_nn
  have hklp_pos : 0 < klpMinimaxFactor c_chi := klpMinimaxFactor_pos hc_chi_ge1
  refine ⟨klpMinimaxFactor c_chi * L * c_w, by positivity, ?_⟩
  have h_tend : Tendsto (fun n : ℕ ↦ L * (n : ℝ) ^ (-β / (2 * β + d))) atTop (𝓝 0) := by
    have hexp : 0 < β / (2 * β + d) := by positivity
    simpa only [Function.comp_def, neg_div, mul_zero] using
      ((tendsto_rpow_neg_atTop hexp).comp tendsto_natCast_atTop_atTop).const_mul L
  have h_ev_q : ∀ᶠ (n : ℕ) in Filter.atTop, L * (n : ℝ) ^ (-β / (2 * β + d)) < q :=
    h_tend.eventually (gt_mem_nhds hnoise.1)
  filter_upwards [eventually_ge_atTop (1 : ℕ), h_ev_q] with n hn1 hnq
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  let δ : ℝ := (n : ℝ) ^ (-1 / (2 * β + d))
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos hn_pos _
  have hδ_le1 : δ ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hn_ge1
      (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))
  let F₁ : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x ↦ L * δ ^ β * W (WithLp.toLp 2 fun k ↦ (x k - t k) / δ)
  have hF₁_holder : EuclideanSpace.IsAnisotropicHolder (fun _ : Fin d ↦ β) L F₁ := by
    have hsc := hW_holder.comp_anisotropicScale_shift (fun _ ↦ hβ0) hL hδ_pos hδ_le1 hβ0 t
    have hF₁_eq : (fun z : EuclideanSpace ℝ (Fin d) ↦
        L * δ ^ β * W (WithLp.toLp 2 fun k ↦ (z k - t k) / δ ^ (β / β))) = F₁ := by
      ext z
      simp only [F₁, div_self hβ0.ne', Real.rpow_one]
    rw [← hF₁_eq]
    exact hsc
  have hF₁_mem : F₁ ∈ EuclideanSpace.anisotropicHolderClass (fun _ : Fin d ↦ β) L :=
    (EuclideanSpace.mem_anisotropicHolderClass_iff).mpr hF₁_holder
  have hF₀_mem : (0 : EuclideanSpace ℝ (Fin d) → ℝ) ∈
      EuclideanSpace.anisotropicHolderClass (fun _ : Fin d ↦ β) L :=
    (EuclideanSpace.mem_anisotropicHolderClass_iff).mpr
      (EuclideanSpace.isAnisotropicHolder_zero hL.le)
  have hF₁_meas : Measurable F₁ := hF₁_holder.continuous.measurable
  have hδ_rpow_β : δ ^ β = (n : ℝ) ^ (-β / (2 * β + d)) := by
    dsimp only [δ]
    rw [← Real.rpow_mul hn_pos.le]
    congr 1
    ring
  have hF₁_bd : ∀ x, |F₁ x| ≤ q := fun x ↦ by
    have hW_bd : |W (WithLp.toLp 2 fun k ↦ (x k - t k) / δ)| ≤ 1 := hW_holder.abs_le _
    calc |F₁ x| = L * δ ^ β * |W (WithLp.toLp 2 fun k ↦ (x k - t k) / δ)| := by
          dsimp only [F₁]
          rw [abs_mul, abs_of_nonneg (mul_nonneg hL.le (Real.rpow_nonneg hδ_pos.le _))]
      _ ≤ L * δ ^ β * 1 := mul_le_mul_of_nonneg_left hW_bd (by positivity)
      _ = L * (n : ℝ) ^ (-β / (2 * β + d)) := by rw [mul_one, hδ_rpow_β]
      _ ≤ q := hnq.le
  have hP_prob : ∀ F ∈ EuclideanSpace.anisotropicHolderClass (fun _ : Fin d ↦ β) L,
      IsProbabilityMeasure (regressionSampleLaw n F μX με) := fun F hF ↦
    isProbabilityMeasure_regressionSampleLaw n
      ((EuclideanSpace.mem_anisotropicHolderClass_iff).mp hF).continuous.measurable μX με
  have hZ_meas : ∀ _ : Fin 1, Measurable (sampleLR n p F₁) :=
    fun _ ↦ measurable_sampleLR n hp.1 hF₁_meas
  have hZ_nn : ∀ (_ : Fin 1) ω, 0 ≤ sampleLR n p F₁ ω :=
    fun _ ω ↦ sampleLR_nonneg n hp.2.1 F₁ ω
  have hZ_dens : ∀ _ : Fin 1,
      regressionSampleLaw n F₁ μX με =
        (regressionSampleLaw n (0 : EuclideanSpace ℝ (Fin d) → ℝ) μX με).withDensity
          (fun ω ↦ ENNReal.ofReal (sampleLR n p F₁ ω)) :=
    fun _ ↦ regressionSampleLaw_eq_withDensity_sampleLR n hp hF₁_meas
  let lam : ℝ := L * c_w * (n : ℝ) ^ (-β / (2 * β + d))
  have hlam_nn : 0 ≤ lam := by positivity
  have hsep : ∀ _ : Fin 1, lam ≤ dist (F₁ t) ((0 : EuclideanSpace ℝ (Fin d) → ℝ) t) := fun _ ↦ by
    have hF₁t : F₁ t = L * δ ^ β * c_w := by
      dsimp only [F₁]
      rw [show (WithLp.toLp 2 fun k : Fin d ↦ (t k - t k) / δ) = 0 by
        ext k; simp, hW0]
    rw [Pi.zero_apply, dist_zero_right, Real.norm_eq_abs, hF₁t, hδ_rpow_β,
      abs_of_nonneg (by positivity : 0 ≤ L * (n : ℝ) ^ (-β / (2 * β + d)) * c_w)]
    exact le_of_eq (by ring)
  have hlr := integral_sampleLR_mul_le_exp n (μX := μX) hp hnoise hF₁_meas hF₁_meas hF₁_bd hF₁_bd
  have hZ_int : Integrable (fun ω ↦ (((1 : ℕ) : ℝ)⁻¹ * ∑ _ : Fin 1, sampleLR n p F₁ ω) ^ 2)
      (regressionSampleLaw n 0 μX με) := by
    simpa [sq] using hlr.1
  have hvol_sq := integral_sq_bump_scale_shift w c_w δ hδ_pos t
  have hF₁_sq_vol : Integrable (fun x ↦ F₁ x ^ 2) volume ∧
      ∫ x : EuclideanSpace ℝ (Fin d), F₁ x ^ 2 =
        L ^ 2 * δ ^ (2 * β) * c_w ^ 2 * δ ^ d * I_w ^ d := by
    have hfun : (fun x ↦ F₁ x ^ 2) =
        fun x ↦ (L * δ ^ β) ^ 2 * (W (WithLp.toLp 2 fun k ↦ (x k - t k) / δ)) ^ 2 := by
      ext x; dsimp only [F₁]; ring
    rw [hfun]
    refine ⟨hvol_sq.1.const_mul _, ?_⟩
    rw [integral_const_mul, hvol_sq.2]
    rw [mul_pow, ← Real.rpow_natCast (δ ^ β) 2, ← Real.rpow_mul hδ_pos.le, Nat.cast_ofNat,
      mul_comm β 2]
    dsimp only [I_w]
    ring
  have hdesign_sq := integral_le_of_hasBoundedProjectedDensities hd hdesign
    (hF₁_meas.pow_const 2) (fun _ ↦ sq_nonneg _) hF₁_sq_vol.1
  have hZ_bound : ∫ ω, (((1 : ℕ) : ℝ)⁻¹ * ∑ _ : Fin 1, sampleLR n p F₁ ω) ^ 2
      ∂(regressionSampleLaw n 0 μX με) ≤ c_chi := by
    have hfun_sq : (fun ω ↦ (((1 : ℕ) : ℝ)⁻¹ * ∑ _ : Fin 1, sampleLR n p F₁ ω) ^ 2) =
        fun ω ↦ sampleLR n p F₁ ω * sampleLR n p F₁ ω := by
      ext ω; simp [sq]
    rw [hfun_sq]
    refine hlr.2.trans (Real.exp_le_exp.mpr ?_)
    have hX_eq : (fun x ↦ |F₁ x * F₁ x|) = fun x ↦ F₁ x ^ 2 := by
      ext x; rw [← sq, abs_sq]
    rw [hX_eq]
    have hδ_comb : δ ^ (2 * β) * δ ^ d = (n : ℝ)⁻¹ := by
      dsimp only [δ]
      rw [← Real.rpow_natCast ((n : ℝ) ^ (-1 / (2 * β + d))) d,
        ← Real.rpow_add (Real.rpow_pos_of_pos hn_pos _),
        ← Real.rpow_mul hn_pos.le]
      have hexp : (-1 / (2 * β + d)) * (2 * β + d) = -1 := by
        have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
        field_simp [show (2 * β + d : ℝ) ≠ 0 by positivity]
      rw [hexp, Real.rpow_neg_one]
    have hprod_le : (n : ℝ) * Q * ∫ x, F₁ x ^ 2 ∂μX ≤ C_chi := by
      calc (n : ℝ) * Q * ∫ x, F₁ x ^ 2 ∂μX
          ≤ (n : ℝ) * Q * (𝔤 * ∫ x, F₁ x ^ 2) :=
            mul_le_mul_of_nonneg_left hdesign_sq.2 (by positivity)
        _ = (n : ℝ) * Q * (𝔤 * (L ^ 2 * δ ^ (2 * β) * c_w ^ 2 * δ ^ d * I_w ^ d)) := by
            rw [hF₁_sq_vol.2]
        _ = Q * 𝔤 * L ^ 2 * c_w ^ 2 * I_w ^ d * ((n : ℝ) * (δ ^ (2 * β) * δ ^ d)) := by ring
        _ = Q * 𝔤 * L ^ 2 * c_w ^ 2 * I_w ^ d * ((n : ℝ) * (n : ℝ)⁻¹) := by rw [hδ_comb]
        _ = C_chi := by rw [mul_inv_cancel₀ hn_pos.ne', mul_one]
    exact hprod_le
  have hmin := minimax_erisk_ge_of_many_hypotheses_chiSq_measurable
    (Θ := EuclideanSpace.anisotropicHolderClass (fun _ : Fin d ↦ β) L)
    (fun F ↦ regressionSampleLaw n F μX με) hP_prob (fun F ↦ F t) zero_lt_one
    (θ₀ := 0) hF₀_mem (θ := fun _ ↦ F₁) (fun _ ↦ hF₁_mem) (fun _ ↦ sampleLR n p F₁)
    hZ_meas hZ_nn hZ_dens hlam_nn hr1 hsep hZ_int hZ_bound
  dsimp only [lam] at hmin
  simpa only [pointwiseRegressionERisk_def, mul_assoc] using hmin

/-- Concrete Stone (1980) minimax rate equivalence over the isotropic multi-index class
`F_{d,d}(β, L)`: under bounded projected design densities, a positive local ball-mass lower bound
`c₀ * r'^d ≤ μX.real (closedBall t r')` near `t`, shift-ratio noise condition, and centered $L^2$
noise, the pointwise $L^r$ (`1 ≤ r ≤ 2`) minimax risk over `F_{d,d}(β, L)` is of exact order
`n ^ (-β / (2 * β + d))` (with no logarithmic factor). -/
theorem isotropic_stone_minimaxRate_of_bounded_design {d : ℕ} (hd : 1 ≤ d) {β L : ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hL : 0 < L) {r : ℝ} (hr1 : 1 ≤ r) (hr2 : r ≤ 2)
    (t : EuclideanSpace ℝ (Fin d))
    (μX : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μX]
    {𝔤 : ℝ} (hdesign : HasBoundedProjectedDensities μX 𝔤)
    (hball_mass : ∃ ρ > 0, ∃ c₀ > 0, ∀ r' ∈ Ioc 0 ρ,
      c₀ * r' ^ d ≤ μX.real (Metric.closedBall t r'))
    (με : Measure ℝ) [IsProbabilityMeasure με]
    {p : ℝ → ℝ} {q Q : ℝ} (hp : HasPositiveNoiseDensity με p)
    (hnoise : HasNoiseRatioBound p q Q)
    (hε_lp : MemLp id 2 με) (hε_mean : ∫ y, y ∂με = 0) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀,
      ENNReal.ofReal (c₁ * (n : ℝ) ^ (-β / (2 * β + d))) ≤
        (⨅ Fhat : {Fhat : (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) → ℝ | Measurable Fhat},
          ⨆ F : multiIndexClass d d (fun _ : Fin d ↦ β) L,
            pointwiseRegressionERisk n r t μX με Fhat.1 F.1) ∧
      (⨅ Fhat : {Fhat : (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) → ℝ | Measurable Fhat},
        ⨆ F : multiIndexClass d d (fun _ : Fin d ↦ β) L,
          pointwiseRegressionERisk n r t μX με Fhat.1 F.1) ≤
        ENNReal.ofReal (c₂ * (n : ℝ) ^ (-β / (2 * β + d))) := by
  have hL'_pos : 0 < (d : ℝ) ^ (1 - β / 2) * L :=
    mul_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hd) _) hL
  have hlow := isotropic_stone_lower_bound hd hβ0 hL hr1 t μX hdesign με hp hnoise
  have hup := isotropic_stone_upper_bound hd hβ0 hβ1 hL'_pos hr1 hr2 t μX hball_mass με
    hε_lp hε_mean
  obtain ⟨⟨c₁, hc₁, hlow_ev⟩, ⟨c₂, hc₂, hup_ev⟩⟩ :=
    isotropic_minimaxRate_transfer hd hβ0 hβ1 hL r t μX με
      (fun n ↦ (n : ℝ) ^ (-β / (2 * β + d))) hlow hup
  rw [eventually_atTop] at hlow_ev hup_ev
  rcases hlow_ev with ⟨N₁, hN₁⟩
  rcases hup_ev with ⟨N₂, hN₂⟩
  exact ⟨c₁, hc₁, c₂, hc₂, max N₁ N₂, fun n hn ↦
    ⟨hN₁ n (le_trans (le_max_left _ _) hn), hN₂ n (le_trans (le_max_right _ _) hn)⟩⟩

private lemma pi_fin_withDensity_eq {α : Type*} [MeasurableSpace α] (n : ℕ) (μ₀ : Measure α)
    [SigmaFinite μ₀] {f : α → ℝ≥0∞} (hf : Measurable f) [SigmaFinite (μ₀.withDensity f)] :
    Measure.pi (fun _ : Fin n ↦ μ₀.withDensity f) =
      (Measure.pi fun _ : Fin n ↦ μ₀).withDensity (fun ω ↦ ∏ k : Fin n, f (ω k)) := by
  induction n with
  | zero =>
    refine Measure.pi_eq fun s _ ↦ ?_
    simp [Finset.univ_eq_empty]
  | succ n ih =>
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ α) 0).symm
    have hmp₁ :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ μ₀.withDensity f) 0).symm
    have hmp₀ := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ μ₀) 0).symm
    have heq₁ : Measure.pi (fun _ : Fin (n + 1) ↦ μ₀.withDensity f) =
        ((μ₀.withDensity f).prod (Measure.pi fun _ : Fin n ↦ μ₀.withDensity f)).map e :=
      hmp₁.map_eq.symm
    have heq₀ : Measure.pi (fun _ : Fin (n + 1) ↦ μ₀) =
        (μ₀.prod (Measure.pi fun _ : Fin n ↦ μ₀)).map e := hmp₀.map_eq.symm
    have hprod_wd :
        (μ₀.withDensity f).prod (Measure.pi fun _ : Fin n ↦ μ₀.withDensity f) =
          (μ₀.prod (Measure.pi fun _ : Fin n ↦ μ₀)).withDensity
            (fun q : α × (Fin n → α) ↦ f q.1 * ∏ k : Fin n, f (q.2 k)) := by
      have hmeas_prod : Measurable (fun ω : Fin n → α ↦ ∏ k : Fin n, f (ω k)) :=
        Finset.measurable_prod Finset.univ fun k _ ↦ hf.comp (measurable_pi_apply k)
      rw [ih, prod_withDensity hf hmeas_prod]
    rw [heq₁, hprod_wd]
    refine Measure.ext_of_lintegral _ fun φ hφ ↦ ?_
    have hprod_f_meas : Measurable (fun ω : Fin (n + 1) → α ↦ ∏ k : Fin (n + 1), f (ω k)) :=
      Finset.measurable_prod Finset.univ fun k _ ↦ hf.comp (measurable_pi_apply k)
    have hq_meas : Measurable (fun q : α × (Fin n → α) ↦ f q.1 * ∏ k : Fin n, f (q.2 k)) :=
      (hf.comp measurable_fst).mul
        ((Finset.measurable_prod Finset.univ fun k _ ↦
          hf.comp (measurable_pi_apply k)).comp measurable_snd)
    have hφe : Measurable (fun q : α × (Fin n → α) ↦ φ (e q)) := hφ.comp e.measurable
    rw [lintegral_map hφ e.measurable,
      lintegral_withDensity_eq_lintegral_mul _ hq_meas hφe,
      lintegral_withDensity_eq_lintegral_mul _ hprod_f_meas hφ,
      heq₀, lintegral_map (hprod_f_meas.mul hφ) e.measurable]
    refine lintegral_congr fun q ↦ ?_
    simp only [Pi.mul_apply, e, MeasurableEquiv.piFinSuccAbove_symm_apply]
    congr 1
    rw [Fin.prod_univ_succ]
    simp

private lemma stdGaussian_closedBall_lower_bound {d : ℕ} (hd : 1 ≤ d)
    (t : EuclideanSpace ℝ (Fin d)) :
    ∃ ρ > 0, ∃ c₀ > 0, ∀ r' ∈ Ioc 0 ρ,
      c₀ * r' ^ d ≤ (stdGaussian (EuclideanSpace ℝ (Fin d))).real (Metric.closedBall t r') := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  let R : ℝ := ‖t‖ + 1
  let δ₀ : ℝ := (√(2 * π))⁻¹ * Real.exp (-R ^ 2 / 2)
  have hδ₀_pos : 0 < δ₀ := by positivity
  let C_d : ℝ := √π ^ d / Real.Gamma ((d : ℝ) / 2 + 1)
  have hGamma_pos : 0 < Real.Gamma ((d : ℝ) / 2 + 1) :=
    Real.Gamma_pos_of_pos (by positivity)
  have hCd_pos : 0 < C_d := div_pos (pow_pos (Real.sqrt_pos.mpr Real.pi_pos) d) hGamma_pos
  refine ⟨1, one_pos, δ₀ ^ d * C_d, mul_pos (pow_pos hδ₀_pos d) hCd_pos, fun r' hr' ↦ ?_⟩
  have hr'_pos : 0 < r' := hr'.1
  have hr'_le1 : r' ≤ 1 := hr'.2
  have _ : SigmaFinite (volume.withDensity (gaussianPDF 0 1)) := by
    rw [← gaussianReal_of_var_ne_zero 0 one_ne_zero]
    infer_instance
  have hpi_wd : (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) =
      (Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ)).withDensity
        (fun x ↦ ∏ k : Fin d, gaussianPDF 0 1 (x k)) := by
    simp_rw [gaussianReal_of_var_ne_zero (0 : ℝ) one_ne_zero]
    exact pi_fin_withDensity_eq d volume (measurable_gaussianPDF 0 1)
  have hB_meas : MeasurableSet (Metric.closedBall t r') :=
    Metric.isClosed_closedBall.measurableSet
  have hstd_eq : stdGaussian (EuclideanSpace ℝ (Fin d)) (Metric.closedBall t r') =
      ∫⁻ z in Metric.closedBall t r', ∏ k : Fin d, gaussianPDF 0 1 (z k) ∂volume := by
    rw [← map_pi_eq_stdGaussian (ι := Fin d),
      Measure.map_apply (PiLp.volume_preserving_toLp (Fin d)).measurable hB_meas, hpi_wd,
      withDensity_apply _ ((PiLp.volume_preserving_toLp (Fin d)).measurable hB_meas),
      ← (PiLp.volume_preserving_toLp (Fin d)).setLIntegral_comp_preimage_emb
        (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding
        (fun z ↦ ∏ k : Fin d, gaussianPDF 0 1 (z k)) (Metric.closedBall t r')]
    rfl
  have hdens_ge : ∀ z ∈ Metric.closedBall t r',
      ENNReal.ofReal (δ₀ ^ d) ≤ ∏ k : Fin d, gaussianPDF 0 1 (z k) := fun z hz ↦ by
    have hnorm_z : ‖z‖ ≤ R := by
      have hdist : ‖z - t‖ ≤ r' := by simpa [dist_eq_norm] using Metric.mem_closedBall.mp hz
      calc ‖z‖ = ‖t + (z - t)‖ := by rw [add_sub_cancel]
        _ ≤ ‖t‖ + ‖z - t‖ := norm_add_le _ _
        _ ≤ ‖t‖ + 1 := add_le_add le_rfl (hdist.trans hr'_le1)
    have hcoord : ∀ k : Fin d, δ₀ ≤ gaussianPDFReal 0 1 (z k) := fun k ↦ by
      have hk_abs : |z k| ≤ R := (PiLp.norm_apply_le z k).trans hnorm_z
      have hsq : (z k) ^ 2 ≤ R ^ 2 := by
        rw [← sq_abs (z k)]
        exact pow_le_pow_left₀ (abs_nonneg _) hk_abs 2
      have hexp : Real.exp (-R ^ 2 / 2) ≤ Real.exp (-(z k) ^ 2 / 2) :=
        Real.exp_le_exp.mpr (by linarith)
      simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
      exact mul_le_mul_of_nonneg_left hexp (by positivity)
    have hprod_le : δ₀ ^ d ≤ ∏ k : Fin d, gaussianPDFReal 0 1 (z k) := by
      calc δ₀ ^ d = ∏ _k : Fin d, δ₀ := by simp
        _ ≤ ∏ k : Fin d, gaussianPDFReal 0 1 (z k) := by
            gcongr with k _
            exact hcoord k
    rw [show ∏ k : Fin d, gaussianPDF 0 1 (z k) =
        ENNReal.ofReal (∏ k : Fin d, gaussianPDFReal 0 1 (z k)) from
      (ENNReal.ofReal_prod_of_nonneg fun k _ ↦ gaussianPDFReal_nonneg 0 1 (z k)).symm]
    exact ENNReal.ofReal_le_ofReal hprod_le
  have hlower_enn :
      ENNReal.ofReal (δ₀ ^ d * C_d * r' ^ d) ≤
        stdGaussian (EuclideanSpace ℝ (Fin d)) (Metric.closedBall t r') := by
    have hvol : ENNReal.ofReal (δ₀ ^ d) * volume (Metric.closedBall t r') =
        ENNReal.ofReal (δ₀ ^ d * C_d * r' ^ d) := by
      rw [EuclideanSpace.volume_closedBall, Fintype.card_fin,
        ← ENNReal.ofReal_pow hr'_pos.le, ← ENNReal.ofReal_mul (pow_nonneg hr'_pos.le _),
        ← ENNReal.ofReal_mul (pow_nonneg hδ₀_pos.le _)]
      congr 1
      ring
    calc ENNReal.ofReal (δ₀ ^ d * C_d * r' ^ d)
        = ENNReal.ofReal (δ₀ ^ d) * volume (Metric.closedBall t r') := hvol.symm
      _ = ∫⁻ _z in Metric.closedBall t r', ENNReal.ofReal (δ₀ ^ d) ∂volume := by
          rw [setLIntegral_const]
      _ ≤ ∫⁻ z in Metric.closedBall t r', ∏ k : Fin d, gaussianPDF 0 1 (z k) ∂volume :=
          setLIntegral_mono' hB_meas hdens_ge
      _ = stdGaussian (EuclideanSpace ℝ (Fin d)) (Metric.closedBall t r') := hstd_eq.symm
  have hne_top : stdGaussian (EuclideanSpace ℝ (Fin d)) (Metric.closedBall t r') ≠ ⊤ :=
    measure_ne_top _ _
  have htoReal := ENNReal.toReal_mono hne_top hlower_enn
  rw [ENNReal.toReal_ofReal (by positivity)] at htoReal
  simpa [measureReal_def, mul_assoc] using htoReal

/-- Concrete Gaussian instantiation of the Stone (1980) minimax rate equivalence over
`F_{d,d}(β, L)`: for standard multivariate Gaussian design `stdGaussian (EuclideanSpace ℝ (Fin d))`
and standard normal noise `gaussianReal 0 1`, the pointwise $L^r$ (`1 ≤ r ≤ 2`) minimax risk
scales as `n ^ (-β / (2 * β + d))`. -/
theorem isotropic_stone_gaussian_witness {d : ℕ} (hd : 1 ≤ d) {β L : ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hL : 0 < L) {r : ℝ} (hr1 : 1 ≤ r) (hr2 : r ≤ 2)
    (t : EuclideanSpace ℝ (Fin d)) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀,
      ENNReal.ofReal (c₁ * (n : ℝ) ^ (-β / (2 * β + d))) ≤
        (⨅ Fhat : {Fhat : (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) → ℝ | Measurable Fhat},
          ⨆ F : multiIndexClass d d (fun _ : Fin d ↦ β) L,
            pointwiseRegressionERisk n r t
              (stdGaussian (EuclideanSpace ℝ (Fin d))) (gaussianReal 0 1) Fhat.1 F.1) ∧
      (⨅ Fhat : {Fhat : (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) → ℝ | Measurable Fhat},
        ⨆ F : multiIndexClass d d (fun _ : Fin d ↦ β) L,
          pointwiseRegressionERisk n r t
            (stdGaussian (EuclideanSpace ℝ (Fin d))) (gaussianReal 0 1) Fhat.1 F.1) ≤
        ENNReal.ofReal (c₂ * (n : ℝ) ^ (-β / (2 * β + d))) :=
  isotropic_stone_minimaxRate_of_bounded_design hd hβ0 hβ1 hL hr1 hr2 t
    (stdGaussian (EuclideanSpace ℝ (Fin d)))
    (hasBoundedProjectedDensities_stdGaussian d)
    (stdGaussian_closedBall_lower_bound hd t)
    (gaussianReal 0 1)
    hasPositiveNoiseDensity_gaussianReal_zero_one
    hasNoiseRatioBound_gaussianPDFReal_zero_one
    (memLp_id_gaussianReal 2)
    integral_id_gaussianReal


end Papers.arxiv_2610_19208
