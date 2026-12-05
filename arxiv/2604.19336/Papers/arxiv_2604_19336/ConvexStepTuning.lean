module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harekrushna Sahu, Pratik Jawanpuria, Pranay
   Sharma, "FedSEA: Achieving Benefit of Parallelization in Federated Online Learning",
   arXiv:2604.19336 (v1), https://arxiv.org/abs/2604.19336v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.MeanInequalities

/-!
# Tuned Constant Step Size and Algebraic Tradeoff for Smooth Convex FedSEA

Defines the tuned constant step size `tunedConvexStepSize` for `FedSEA` under $L$-smooth convex
local losses, establishes positivity and the smoothness/drift step-size bounds required by the
virtual-iterate and consensus-error analyses, and proves the algebraic balancing inequality yielding
the tuned $\mathcal{O}(\sqrt{T} + M\tau^2 + T^{1/3})$ regret bound.

## Main declarations

* `Papers.arxiv_2604_19336.tunedConvexStepSize`: tuned constant step size balancing initial
  comparator distance, stochastic gradient variance, temporal heterogeneity, and spatial drift.
* `Papers.arxiv_2604_19336.tunedConvexStepSize_pos`: strict positivity of `tunedConvexStepSize`.
* `Papers.arxiv_2604_19336.eight_mul_lipschitz_mul_tunedConvexStepSize_le_one`,
  `Papers.arxiv_2604_19336.sixteen_mul_lipschitz_mul_tunedConvexStepSize_le_one`,
  `Papers.arxiv_2604_19336.eight_mul_drift_mul_tunedConvexStepSize_le_one`, and
  `Papers.arxiv_2604_19336.four_mul_sqrt_six_mul_tunedConvexStepSize_le_one`: smoothness and
  client-drift step-size admissibility bounds.
* `Papers.arxiv_2604_19336.tunedConvexStepSize_algebra_bound`: algebraic upper bound turning the
  constant-step regret polynomial into the tuned regret bound.

## Source correspondence

Supports Theorem 1 (`\label{theorem 1}`, Equation `(10)`) in Section 3.2 of
`main.tex` (`arXiv:2604.19336v1`).

## Formalization Notes

See `README.md#formalization-notes` for the spatial-drift cubic-root term in Equation `(10)`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2604_19336

section TunedStepSize

private lemma sq_mul_div_sq_rpow_one_third {D Z : ℝ} (hD : 0 < D) (hZ : 0 ≤ Z) :
    D ^ 2 * (Z / D ^ 2) ^ (1 / 3 : ℝ) = (D ^ 4 * Z) ^ (1 / 3 : ℝ) := by
  have hD6 : D ^ 2 = ((D ^ 6 : ℝ)) ^ (1 / 3 : ℝ) := by
    rw [← Real.rpow_natCast D 6, ← Real.rpow_mul hD.le]
    norm_num
  have hmul : (D ^ 6 : ℝ) * (Z / D ^ 2) = D ^ 4 * Z := by field_simp
  calc D ^ 2 * (Z / D ^ 2) ^ (1 / 3 : ℝ)
      = ((D ^ 6 : ℝ)) ^ (1 / 3 : ℝ) * (Z / D ^ 2) ^ (1 / 3 : ℝ) := by rw [hD6]
    _ = ((D ^ 6 : ℝ) * (Z / D ^ 2)) ^ (1 / 3 : ℝ) :=
        (Real.mul_rpow (by positivity) (by positivity)).symm
    _ = (D ^ 4 * Z) ^ (1 / 3 : ℝ) := by rw [hmul]

private lemma mul_inv_rpow_one_third_sq {D Z : ℝ} (hD : 0 < D) (hZ : 0 < Z) :
    Z * ((Z / D ^ 2) ^ (1 / 3 : ℝ))⁻¹ ^ 2 = (D ^ 4 * Z) ^ (1 / 3 : ℝ) := by
  set u : ℝ := (Z / D ^ 2) ^ (1 / 3 : ℝ)
  have hu_pos : 0 < u := Real.rpow_pos_of_pos (by positivity) _
  have hu3 : u ^ 3 = Z / D ^ 2 := by
    rw [← Real.rpow_natCast u 3, ← Real.rpow_mul (by positivity)]
    norm_num
  have hZ_eq : Z = D ^ 2 * u ^ 3 := by
    rw [hu3]
    field_simp
  calc Z * u⁻¹ ^ 2 = (D ^ 2 * u ^ 3) * u⁻¹ ^ 2 := by rw [hZ_eq]
    _ = D ^ 2 * u := by field_simp [hu_pos.ne']
    _ = (D ^ 4 * Z) ^ (1 / 3 : ℝ) := sq_mul_div_sq_rpow_one_third hD hZ.le

/-- Tuned constant step size for `FedSEA` in the smooth convex regime, balancing initial
comparator distance, stochastic gradient variance, temporal drift, and spatial client drift
subject to the smoothness step-size restrictions. -/
def tunedConvexStepSize (L : ℝ) (M τ : ℕ) (D_X : ℝ) (T : ℕ)
    (σBarSq ζBarSq KBarSq : ℝ) : ℝ :=
  let d := max D_X 0
  let l := max L 0
  let denom := 16 * l * (τ : ℝ) +
    2 * Real.sqrt ((T : ℝ) * (max σBarSq 0 / (M : ℝ) + l * max KBarSq 0)) / d +
    (3 / 2 : ℝ) * ((T : ℝ) * l * ((τ : ℝ) - 1) ^ 2 * max ζBarSq 0 / d ^ 2) ^ (1 / 3 : ℝ)
  if denom ≤ 0 then 1 else denom⁻¹

/-- Defining formula for `Papers.arxiv_2604_19336.tunedConvexStepSize`. -/
theorem tunedConvexStepSize_def (L : ℝ) (M τ : ℕ) (D_X : ℝ) (T : ℕ)
    (σBarSq ζBarSq KBarSq : ℝ) :
    tunedConvexStepSize L M τ D_X T σBarSq ζBarSq KBarSq =
      let d := max D_X 0
      let l := max L 0
      let denom := 16 * l * (τ : ℝ) +
        2 * Real.sqrt ((T : ℝ) * (max σBarSq 0 / (M : ℝ) + l * max KBarSq 0)) / d +
        (3 / 2 : ℝ) * ((T : ℝ) * l * ((τ : ℝ) - 1) ^ 2 * max ζBarSq 0 / d ^ 2) ^ (1 / 3 : ℝ)
      if denom ≤ 0 then 1 else denom⁻¹ := rfl

/-- The tuned convex step size is strictly positive for all parameter values. -/
theorem tunedConvexStepSize_pos (L : ℝ) (M τ : ℕ) (D_X : ℝ) (T : ℕ)
    (σBarSq ζBarSq KBarSq : ℝ) :
    0 < tunedConvexStepSize L M τ D_X T σBarSq ζBarSq KBarSq := by
  rw [tunedConvexStepSize_def]
  dsimp only
  split_ifs with hden
  · exact zero_lt_one
  · exact inv_pos.mpr (lt_of_not_ge hden)

private lemma sixteen_mul_tau_mul_lipschitz_mul_tunedConvexStepSize_le_one {L : ℝ} (hL : 0 ≤ L)
    (M : ℕ) {τ : ℕ} (hτ : 1 ≤ τ) (D_X : ℝ) (T : ℕ) (σBarSq ζBarSq KBarSq : ℝ) :
    16 * L * (τ : ℝ) * tunedConvexStepSize L M τ D_X T σBarSq ζBarSq KBarSq ≤ 1 := by
  rw [tunedConvexStepSize_def]
  dsimp only
  rw [max_eq_left hL]
  set d := max D_X 0
  set denom := 16 * L * (τ : ℝ) +
      2 * Real.sqrt ((T : ℝ) * (max σBarSq 0 / (M : ℝ) + L * max KBarSq 0)) / d +
      (3 / 2 : ℝ) * ((T : ℝ) * L * ((τ : ℝ) - 1) ^ 2 * max ζBarSq 0 / d ^ 2) ^ (1 / 3 : ℝ)
  have h16_le_den : 16 * L * (τ : ℝ) ≤ denom := by
    have ht2 :
        0 ≤ 2 * Real.sqrt ((T : ℝ) * (max σBarSq 0 / (M : ℝ) + L * max KBarSq 0)) / d :=
      div_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) (le_max_right D_X 0)
    have ht3 : 0 ≤ (3 / 2 : ℝ) *
        ((T : ℝ) * L * ((τ : ℝ) - 1) ^ 2 * max ζBarSq 0 / d ^ 2) ^ (1 / 3 : ℝ) :=
      mul_nonneg (by norm_num) (Real.rpow_nonneg (by positivity) _)
    dsimp [denom]
    linarith
  split_ifs with hden
  · have h16_nn : 0 ≤ 16 * L * (τ : ℝ) := by positivity
    rw [le_antisymm (h16_le_den.trans hden) h16_nn, mul_one]
    exact zero_le_one
  · have hden_pos : 0 < denom := lt_of_not_ge hden
    exact (mul_le_mul_of_nonneg_right h16_le_den (inv_nonneg.mpr hden_pos.le)).trans_eq
      (mul_inv_cancel₀ hden_pos.ne')

/-- Tight smoothness step-size bound `16 * L * η ≤ 1` for `tunedConvexStepSize`. -/
theorem sixteen_mul_lipschitz_mul_tunedConvexStepSize_le_one {L : ℝ} (hL : 0 ≤ L)
    (M : ℕ) {τ : ℕ} (hτ : 1 ≤ τ) (D_X : ℝ) (T : ℕ) (σBarSq ζBarSq KBarSq : ℝ) :
    16 * L * tunedConvexStepSize L M τ D_X T σBarSq ζBarSq KBarSq ≤ 1 := by
  have h16 := sixteen_mul_tau_mul_lipschitz_mul_tunedConvexStepSize_le_one hL M hτ D_X T
    σBarSq ζBarSq KBarSq
  have hη := tunedConvexStepSize_pos L M τ D_X T σBarSq ζBarSq KBarSq
  have hτ1 : (1 : ℝ) ≤ (τ : ℝ) := by exact_mod_cast hτ
  have hnn : 0 ≤ 16 * L * tunedConvexStepSize L M τ D_X T σBarSq ζBarSq KBarSq := by positivity
  calc 16 * L * tunedConvexStepSize L M τ D_X T σBarSq ζBarSq KBarSq
      = (16 * L * tunedConvexStepSize L M τ D_X T σBarSq ζBarSq KBarSq) * 1 := (mul_one _).symm
    _ ≤ (16 * L * tunedConvexStepSize L M τ D_X T σBarSq ζBarSq KBarSq) * (τ : ℝ) :=
        mul_le_mul_of_nonneg_left hτ1 hnn
    _ = 16 * L * (τ : ℝ) * tunedConvexStepSize L M τ D_X T σBarSq ζBarSq KBarSq := by ring
    _ ≤ 1 := h16

/-- Smoothness step-size bound `8 * L * η ≤ 1` for `tunedConvexStepSize`. -/
theorem eight_mul_lipschitz_mul_tunedConvexStepSize_le_one {L : ℝ} (hL : 0 ≤ L)
    (M : ℕ) {τ : ℕ} (hτ : 1 ≤ τ) (D_X : ℝ) (T : ℕ) (σBarSq ζBarSq KBarSq : ℝ) :
    8 * L * tunedConvexStepSize L M τ D_X T σBarSq ζBarSq KBarSq ≤ 1 := by
  have h16 := sixteen_mul_lipschitz_mul_tunedConvexStepSize_le_one hL M hτ D_X T
    σBarSq ζBarSq KBarSq
  have hnn := mul_nonneg hL (tunedConvexStepSize_pos L M τ D_X T σBarSq ζBarSq KBarSq).le
  linarith

/-- Tight client-drift step-size bound `8 * L * (τ - 1) * η ≤ 1` for `tunedConvexStepSize`. -/
theorem eight_mul_drift_mul_tunedConvexStepSize_le_one {L : ℝ} (hL : 0 ≤ L)
    (M : ℕ) {τ : ℕ} (hτ : 1 ≤ τ) (D_X : ℝ) (T : ℕ) (σBarSq ζBarSq KBarSq : ℝ) :
    8 * L * ((τ : ℝ) - 1) * tunedConvexStepSize L M τ D_X T σBarSq ζBarSq KBarSq ≤ 1 := by
  have h16 := sixteen_mul_tau_mul_lipschitz_mul_tunedConvexStepSize_le_one hL M hτ D_X T
    σBarSq ζBarSq KBarSq
  have hτ1 : (0 : ℝ) ≤ (τ : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hτ)
  have hη := tunedConvexStepSize_pos L M τ D_X T σBarSq ζBarSq KBarSq
  have hnn : 0 ≤ L * ((τ : ℝ) - 1) *
      tunedConvexStepSize L M τ D_X T σBarSq ζBarSq KBarSq := by positivity
  have hle : (τ : ℝ) - 1 ≤ (τ : ℝ) := by linarith
  have hLη : 0 ≤ L * tunedConvexStepSize L M τ D_X T σBarSq ζBarSq KBarSq :=
    mul_nonneg hL hη.le
  calc 8 * L * ((τ : ℝ) - 1) * tunedConvexStepSize L M τ D_X T σBarSq ζBarSq KBarSq
      = 8 * ((τ : ℝ) - 1) * (L * tunedConvexStepSize L M τ D_X T σBarSq ζBarSq KBarSq) := by
        ring
    _ ≤ 16 * (τ : ℝ) * (L * tunedConvexStepSize L M τ D_X T σBarSq ζBarSq KBarSq) :=
        mul_le_mul_of_nonneg_right (by linarith) hLη
    _ = 16 * L * (τ : ℝ) * tunedConvexStepSize L M τ D_X T σBarSq ζBarSq KBarSq := by ring
    _ ≤ 1 := h16

/-- Client-drift step-size bound `4 * √6 * L * (τ - 1) * η ≤ 1` for `tunedConvexStepSize`. -/
theorem four_mul_sqrt_six_mul_tunedConvexStepSize_le_one {L : ℝ} (hL : 0 ≤ L)
    (M : ℕ) {τ : ℕ} (hτ : 1 ≤ τ) (D_X : ℝ) (T : ℕ) (σBarSq ζBarSq KBarSq : ℝ) :
    4 * Real.sqrt 6 * L * ((τ : ℝ) - 1) *
        tunedConvexStepSize L M τ D_X T σBarSq ζBarSq KBarSq ≤ 1 := by
  have h16 := sixteen_mul_tau_mul_lipschitz_mul_tunedConvexStepSize_le_one hL M hτ D_X T
    σBarSq ζBarSq KBarSq
  have hs6 : Real.sqrt 6 ≤ 3 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hτ1 : (0 : ℝ) ≤ (τ : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hτ)
  have hη := tunedConvexStepSize_pos L M τ D_X T σBarSq ζBarSq KBarSq
  have hLη : 0 ≤ L * tunedConvexStepSize L M τ D_X T σBarSq ζBarSq KBarSq :=
    mul_nonneg hL hη.le
  have hcoef : 4 * Real.sqrt 6 * ((τ : ℝ) - 1) ≤ 16 * (τ : ℝ) := by nlinarith
  calc 4 * Real.sqrt 6 * L * ((τ : ℝ) - 1) *
        tunedConvexStepSize L M τ D_X T σBarSq ζBarSq KBarSq
      = (4 * Real.sqrt 6 * ((τ : ℝ) - 1)) *
          (L * tunedConvexStepSize L M τ D_X T σBarSq ζBarSq KBarSq) := by ring
    _ ≤ (16 * (τ : ℝ)) *
          (L * tunedConvexStepSize L M τ D_X T σBarSq ζBarSq KBarSq) :=
        mul_le_mul_of_nonneg_right hcoef hLη
    _ = 16 * L * (τ : ℝ) * tunedConvexStepSize L M τ D_X T σBarSq ζBarSq KBarSq := by ring
    _ ≤ 1 := h16

/-- Algebraic balancing inequality for `tunedConvexStepSize`, turning the constant-step regret
polynomial into the tuned regret bound. -/
theorem tunedConvexStepSize_algebra_bound {L : ℝ} (hL : 0 < L) {M : ℕ} [NeZero M]
    {τ : ℕ} (hτ : 1 ≤ τ) {D_X : ℝ} (hD : 0 < D_X) {T : ℕ} (hT : 1 ≤ T)
    {σBarSq ζBarSq KBarSq : ℝ} (hσ : 0 ≤ σBarSq) (hζ : 0 ≤ ζBarSq) (hK : 0 ≤ KBarSq) :
    let η := tunedConvexStepSize L M τ D_X T σBarSq ζBarSq KBarSq
    (4 / 7 : ℝ) * (D_X ^ 2 / η) +
      T * η * ((4 / 7 : ℝ) * (σBarSq / M) + (16 / 7 : ℝ) * L * KBarSq) +
      (512 / 105 : ℝ) * T * η ^ 2 * L * ((τ : ℝ) - 1) * σBarSq +
      (256 / 105 : ℝ) * T * η ^ 2 * L * ((τ : ℝ) - 1) ^ 2 * ζBarSq ≤
      4 * D_X * Real.sqrt (T * (σBarSq / M + L * KBarSq)) +
      22 * L * D_X ^ 2 * M * (τ : ℝ) ^ 2 +
      2 * (D_X ^ 4 * (T * L * ((τ : ℝ) - 1) ^ 2 * ζBarSq)) ^ (1 / 3 : ℝ) := by
  intro η
  set A : ℝ := σBarSq / (M : ℝ) + L * KBarSq
  set Z : ℝ := (T : ℝ) * L * ((τ : ℝ) - 1) ^ 2 * ζBarSq
  have hA_nn : 0 ≤ A := by positivity
  have hZ_nn : 0 ≤ Z := by positivity
  set d₁ : ℝ := 16 * L * (τ : ℝ)
  set d₂ : ℝ := 2 * Real.sqrt ((T : ℝ) * A) / D_X
  set d₃ : ℝ := (3 / 2 : ℝ) * (Z / D_X ^ 2) ^ (1 / 3 : ℝ)
  set denom : ℝ := d₁ + d₂ + d₃
  have hτ_pos : (0 : ℝ) < τ := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hτ)
  have hd₁_pos : 0 < d₁ := by positivity
  have hd₂_nn : 0 ≤ d₂ := by positivity
  have hd₃_nn : 0 ≤ d₃ := mul_nonneg (by norm_num) (Real.rpow_nonneg (by positivity) _)
  have hden_pos : 0 < denom := by linarith
  have hη_nn := (tunedConvexStepSize_pos L M τ D_X T σBarSq ζBarSq KBarSq).le
  have hη_eq : η = denom⁻¹ := by
    change tunedConvexStepSize L M τ D_X T σBarSq ζBarSq KBarSq = denom⁻¹
    rw [tunedConvexStepSize_def]
    dsimp only
    rw [max_eq_left hD.le, max_eq_left hL.le, max_eq_left hσ, max_eq_left hζ, max_eq_left hK]
    split_ifs with hle
    · exact False.elim (not_le.mpr hden_pos hle)
    · rfl
  have hdist_split : (4 / 7 : ℝ) * (D_X ^ 2 / η) =
      (64 / 7 : ℝ) * L * D_X ^ 2 * (τ : ℝ) + (8 / 7 : ℝ) * D_X * Real.sqrt ((T : ℝ) * A) +
      (6 / 7 : ℝ) * (D_X ^ 4 * Z) ^ (1 / 3 : ℝ) := by
    rw [hη_eq, div_inv_eq_mul]
    have hd2_eq : D_X ^ 2 * d₂ = 2 * D_X * Real.sqrt ((T : ℝ) * A) := by
      dsimp [d₂]
      field_simp
    have hd3_eq : D_X ^ 2 * d₃ = (3 / 2 : ℝ) * (D_X ^ 4 * Z) ^ (1 / 3 : ℝ) := by
      dsimp [d₃]
      rw [mul_left_comm, sq_mul_div_sq_rpow_one_third hD hZ_nn]
    dsimp [denom]
    rw [mul_add, mul_add, mul_add, hd2_eq, hd3_eq]
    dsimp [d₁]
    ring
  have hlin_bound : (T : ℝ) * η * ((4 / 7 : ℝ) * (σBarSq / M) + (16 / 7 : ℝ) * L * KBarSq) ≤
      (8 / 7 : ℝ) * D_X * Real.sqrt ((T : ℝ) * A) := by
    have hcoef : (4 / 7 : ℝ) * (σBarSq / M) + (16 / 7 : ℝ) * L * KBarSq ≤ (16 / 7 : ℝ) * A := by
      have h1 : 0 ≤ σBarSq / (M : ℝ) := by positivity
      dsimp [A]
      linarith
    have hm1 : (T : ℝ) * η * ((4 / 7 : ℝ) * (σBarSq / M) + (16 / 7 : ℝ) * L * KBarSq) ≤
        (16 / 7 : ℝ) * ((T : ℝ) * A) * η := by
      have hm := mul_le_mul_of_nonneg_left hcoef (mul_nonneg (Nat.cast_nonneg T) hη_nn)
      linarith
    rcases hA_nn.eq_or_lt with hA0 | hA_pos
    · exact hm1.trans (by rw [← hA0]; simp)
    · have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hT)
      have hTA_pos : 0 < (T : ℝ) * A := mul_pos hT_pos hA_pos
      have hd₂_pos : 0 < d₂ := by positivity
      have hη_le : η ≤ d₂⁻¹ := hη_eq ▸ inv_anti₀ hd₂_pos (by linarith)
      have hs_ne : Real.sqrt ((T : ℝ) * A) ≠ 0 := (Real.sqrt_pos.mpr hTA_pos).ne'
      have hd2_inv : ((T : ℝ) * A) * d₂⁻¹ = (1 / 2 : ℝ) * D_X * Real.sqrt ((T : ℝ) * A) := by
        dsimp [d₂]
        rw [inv_div]
        calc ((T : ℝ) * A) * (D_X / (2 * Real.sqrt ((T : ℝ) * A)))
            = (Real.sqrt ((T : ℝ) * A) * Real.sqrt ((T : ℝ) * A)) *
                (D_X / (2 * Real.sqrt ((T : ℝ) * A))) := by rw [Real.mul_self_sqrt hTA_pos.le]
          _ = (1 / 2 : ℝ) * D_X * Real.sqrt ((T : ℝ) * A) := by field_simp
      calc (T : ℝ) * η * ((4 / 7 : ℝ) * (σBarSq / M) + (16 / 7 : ℝ) * L * KBarSq)
          ≤ (16 / 7 : ℝ) * (((T : ℝ) * A) * η) := hm1.trans_eq (mul_assoc _ _ _)
        _ ≤ (16 / 7 : ℝ) * (((T : ℝ) * A) * d₂⁻¹) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hη_le hTA_pos.le) (by norm_num)
        _ = (8 / 7 : ℝ) * D_X * Real.sqrt ((T : ℝ) * A) := by rw [hd2_inv]; ring
  have hvar_drift_bound : (512 / 105 : ℝ) * (T : ℝ) * η ^ 2 * L * ((τ : ℝ) - 1) * σBarSq ≤
      (128 / 105 : ℝ) * L * D_X ^ 2 * (M : ℝ) * ((τ : ℝ) - 1) := by
    have hτ1 : (0 : ℝ) ≤ (τ : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hτ)
    rcases hσ.eq_or_lt with hσ0 | hσ_pos
    · rw [← hσ0]
      simp only [mul_zero]
      positivity
    · have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
      have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hT)
      have hσM_le_A : σBarSq / (M : ℝ) ≤ A := by
        have hLK := mul_nonneg hL.le hK
        dsimp [A]
        linarith
      have hTA_pos : 0 < (T : ℝ) * A := mul_pos hT_pos ((div_pos hσ_pos hM_pos).trans_le hσM_le_A)
      have hd₂_pos : 0 < d₂ := by positivity
      have hη_le : η ≤ D_X / (2 * Real.sqrt ((T : ℝ) * A)) :=
        hη_eq ▸ (inv_anti₀ hd₂_pos (by linarith)).trans_eq (by dsimp [d₂]; rw [inv_div])
      have hη_sq : η ^ 2 ≤ D_X ^ 2 / (4 * ((T : ℝ) * (σBarSq / (M : ℝ)))) :=
        (sq_le_sq' (by linarith) hη_le).trans_eq
          (by rw [div_pow, mul_pow, Real.sq_sqrt hTA_pos.le]) |>.trans
          (div_le_div_of_nonneg_left (sq_nonneg D_X) (by positivity) (by nlinarith))
      calc (512 / 105 : ℝ) * (T : ℝ) * η ^ 2 * L * ((τ : ℝ) - 1) * σBarSq
          = ((512 / 105 : ℝ) * (T : ℝ) * L * ((τ : ℝ) - 1) * σBarSq) * η ^ 2 := by ring
        _ ≤ ((512 / 105 : ℝ) * (T : ℝ) * L * ((τ : ℝ) - 1) * σBarSq) *
              (D_X ^ 2 / (4 * ((T : ℝ) * (σBarSq / (M : ℝ))))) :=
            mul_le_mul_of_nonneg_left hη_sq (by positivity)
        _ = (128 / 105 : ℝ) * L * D_X ^ 2 * (M : ℝ) * ((τ : ℝ) - 1) := by field_simp; ring
  have hhet_drift_bound : (256 / 105 : ℝ) * (T : ℝ) * η ^ 2 * L * ((τ : ℝ) - 1) ^ 2 * ζBarSq ≤
      (1024 / 945 : ℝ) * (D_X ^ 4 * Z) ^ (1 / 3 : ℝ) := by
    rw [show (256 / 105 : ℝ) * (T : ℝ) * η ^ 2 * L * ((τ : ℝ) - 1) ^ 2 * ζBarSq =
      (256 / 105 : ℝ) * (Z * η ^ 2) by dsimp [Z]; ring]
    rcases hZ_nn.eq_or_lt with hZ0 | hZ_pos
    · rw [← hZ0, zero_mul, mul_zero]
      exact mul_nonneg (by norm_num) (Real.rpow_nonneg (by positivity) _)
    · have hd₃_pos : 0 < d₃ := mul_pos (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)
      have hη_le : η ≤ (2 / 3 : ℝ) * ((Z / D_X ^ 2) ^ (1 / 3 : ℝ))⁻¹ :=
        hη_eq ▸ (inv_anti₀ hd₃_pos (by linarith)).trans_eq (by dsimp [d₃]; rw [mul_inv]; norm_num)
      have hη_sq : η ^ 2 ≤ (4 / 9 : ℝ) * ((Z / D_X ^ 2) ^ (1 / 3 : ℝ))⁻¹ ^ 2 :=
        (sq_le_sq' (by linarith) hη_le).trans_eq (by ring)
      calc (256 / 105 : ℝ) * (Z * η ^ 2)
          ≤ (256 / 105 : ℝ) * (Z * ((4 / 9 : ℝ) * ((Z / D_X ^ 2) ^ (1 / 3 : ℝ))⁻¹ ^ 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hη_sq hZ_nn) (by norm_num)
        _ = (1024 / 945 : ℝ) * (Z * ((Z / D_X ^ 2) ^ (1 / 3 : ℝ))⁻¹ ^ 2) := by ring
        _ = (1024 / 945 : ℝ) * (D_X ^ 4 * Z) ^ (1 / 3 : ℝ) := by
            rw [mul_inv_rpow_one_third_sq hD hZ_pos]
  have hgrp1 : (8 / 7 : ℝ) * D_X * Real.sqrt ((T : ℝ) * A) +
      (8 / 7 : ℝ) * D_X * Real.sqrt ((T : ℝ) * A) ≤ 4 * D_X * Real.sqrt ((T : ℝ) * A) := by
    have hnn := mul_nonneg hD.le (Real.sqrt_nonneg ((T : ℝ) * A))
    linarith
  have hgrp2 : (64 / 7 : ℝ) * L * D_X ^ 2 * (τ : ℝ) +
      (128 / 105 : ℝ) * L * D_X ^ 2 * (M : ℝ) * ((τ : ℝ) - 1) ≤
      22 * L * D_X ^ 2 * (M : ℝ) * (τ : ℝ) ^ 2 := by
    have hM_ge : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr (NeZero.pos M)
    have hτ_ge : (1 : ℝ) ≤ (τ : ℝ) := by exact_mod_cast hτ
    have hLD_nn : 0 ≤ L * D_X ^ 2 := mul_nonneg hL.le (sq_nonneg D_X)
    have hτ_le : (τ : ℝ) ≤ (M : ℝ) * (τ : ℝ) ^ 2 := by nlinarith
    have hMτ_le : (M : ℝ) * ((τ : ℝ) - 1) ≤ (M : ℝ) * (τ : ℝ) ^ 2 := by nlinarith
    have h1 : (64 / 7 : ℝ) * L * D_X ^ 2 * (τ : ℝ) ≤
        (64 / 7 : ℝ) * L * D_X ^ 2 * (M : ℝ) * (τ : ℝ) ^ 2 := by
      calc (64 / 7 : ℝ) * L * D_X ^ 2 * (τ : ℝ)
          = (64 / 7 : ℝ) * (L * D_X ^ 2) * (τ : ℝ) := by ring
        _ ≤ (64 / 7 : ℝ) * (L * D_X ^ 2) * ((M : ℝ) * (τ : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left hτ_le (by positivity)
        _ = (64 / 7 : ℝ) * L * D_X ^ 2 * (M : ℝ) * (τ : ℝ) ^ 2 := by ring
    have h2 : (128 / 105 : ℝ) * L * D_X ^ 2 * (M : ℝ) * ((τ : ℝ) - 1) ≤
        (128 / 105 : ℝ) * L * D_X ^ 2 * (M : ℝ) * (τ : ℝ) ^ 2 := by
      calc (128 / 105 : ℝ) * L * D_X ^ 2 * (M : ℝ) * ((τ : ℝ) - 1)
          = (128 / 105 : ℝ) * (L * D_X ^ 2) * ((M : ℝ) * ((τ : ℝ) - 1)) := by ring
        _ ≤ (128 / 105 : ℝ) * (L * D_X ^ 2) * ((M : ℝ) * (τ : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left hMτ_le (by positivity)
        _ = (128 / 105 : ℝ) * L * D_X ^ 2 * (M : ℝ) * (τ : ℝ) ^ 2 := by ring
    have hnn : 0 ≤ L * D_X ^ 2 * (M : ℝ) * (τ : ℝ) ^ 2 := by positivity
    linarith
  have hgrp3 : (6 / 7 : ℝ) * (D_X ^ 4 * Z) ^ (1 / 3 : ℝ) +
      (1024 / 945 : ℝ) * (D_X ^ 4 * Z) ^ (1 / 3 : ℝ) ≤ 2 * (D_X ^ 4 * Z) ^ (1 / 3 : ℝ) := by
    have hnn : 0 ≤ (D_X ^ 4 * Z) ^ (1 / 3 : ℝ) := Real.rpow_nonneg (by positivity) _
    linarith
  dsimp only [A, Z] at hdist_split hlin_bound hvar_drift_bound hhet_drift_bound hgrp1 hgrp2 hgrp3
  linarith

end TunedStepSize

end Papers.arxiv_2604_19336
