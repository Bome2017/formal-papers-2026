module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ghurumuruhan Ganesan, "Maximum Spanning
   Trees of Random Geometric Graphs With Independent Edge Weights", arXiv:2608.08529 (v1),
   https://arxiv.org/abs/2608.08529v1. Original paper copyright (c) 2026 Ghurumuruhan Ganesan,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original authors is implied. See
   Papers/arxiv_2608_08529/README.md.
-/

public import Mathlib.Probability.Distributions.Pareto
public import Papers.arxiv_2608_08529.Quantile
public import Papers.arxiv_2608_08529.Model

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Illustrative Edge-Weight Examples and Joint Non-Vacuity Witness

This module formalizes the two illustrative edge-weight tail families analyzed in Section 2 of
Ghurumuruhan Ganesan, *Maximum Spanning Trees of Random Geometric Graphs With Independent Edge
Weights* (`arXiv:2608.08529v1`), together with a concrete joint non-vacuity witness on the planar
unit square `[0, 1]²`:

* **Power-law tail weights (`IsPowerLawTail`)**: two-sided polynomial tail bounds
  `A₁ / x ^ s ≤ ccdf μW x ≤ A₂ / x ^ s` for `x ≥ x₀` imply `IsTailRegular μW (A₂ / A₁) x₀ s`,
  polynomial quantile growth `B₁ * z ^ (1 / s) ≤ weightQuantile μW z ≤ B₂ * z ^ (1 / s)` for
  large `z`, and `L²` convergence of `τ_n / 𝔼[τ_n]` under the variance-ratio exponent condition in
  eq. `\eqref{l2_conv_power}`.
* **Exponential-decay tail weights (`IsExponentialTail`)**: two-sided stretched-exponential tail
  bounds `exp (-A₁ * x ^ α) ≤ ccdf μW x ≤ exp (-A₂ * x ^ α)` for `x ≥ x₀` imply logarithmic
  quantile growth `B₁ * (log z) ^ (1 / α) ≤ weightQuantile μW z ≤ B₂ * (log z) ^ (1 / α)` for
  large `z`, tail regularity `IsTailRegular μW ((A₁ / A₂) ^ (s / α)) x₀' s` for all `0 < A₂ ≤ A₁`
  and `s > 0` (`IsExponentialTail.isTailRegular_general`, specializing to `C = 1` when `A₁ = A₂`,
  and yielding `C = 1` for `a > (A₁ / A₂) ^ (1 / α)`), and `L²` convergence of `τ_n / 𝔼[τ_n]`
  under the sparsity regime `(1 / 2) * (1 / 2 - β) < θ < 1 / 2 - β` in eq. `\eqref{l2_conv_expo}`.
* **Joint intended-domain non-vacuity witness
  (`exists_joint_hasBoundedSquareDensity_isTailRegular`)**: combines the uniform measure
  `μX = volume.restrict unitSquare` (`HasBoundedSquareDensity μX 1 1`) with the Pareto weight law
  `μW = paretoMeasure 1 4` (`IsPowerLawTail μW 1 1 1 4`, `IsTailRegular μW 1 1 4` with
  `s = 4 > 3`), showing that all hypotheses of Theorem 1(a), Theorem 1(b), and Theorem 2 are
  jointly satisfiable on a genuine non-degenerate planar BRGG.

## Main declarations

* `Papers.arxiv_2608_08529.IsPowerLawTail`,
  `Papers.arxiv_2608_08529.isPowerLawTail_iff`,
  `Papers.arxiv_2608_08529.IsPowerLawTail.isTailRegular`,
  `Papers.arxiv_2608_08529.IsPowerLawTail.weightQuantile_bounds`,
  `Papers.arxiv_2608_08529.powerLaw_l2_upper_and_tendsto`: power-law tail regularity,
  quantile asymptotics, and `L²`-convergence rate check (`\eqref{tau_n_power_law}`,
  `\eqref{l2_conv_power}`).
* `Papers.arxiv_2608_08529.IsExponentialTail`,
  `Papers.arxiv_2608_08529.isExponentialTail_iff`,
  `Papers.arxiv_2608_08529.IsExponentialTail.isTailRegular`,
  `Papers.arxiv_2608_08529.IsExponentialTail.isTailRegular_general`,
  `Papers.arxiv_2608_08529.IsExponentialTail.eventually_ccdf_mul_le`,
  `Papers.arxiv_2608_08529.IsExponentialTail.weightQuantile_bounds`,
  `Papers.arxiv_2608_08529.exponential_l2_upper_and_tendsto`: exponential-decay tail
  regularity, logarithmic quantile asymptotics, and `L²`-convergence rate check
  (`\eqref{tau_n_exponential}`, `\eqref{l2_conv_expo}`).
* `Papers.arxiv_2608_08529.paretoFour_isPowerLawTail`,
  `Papers.arxiv_2608_08529.exists_joint_hasBoundedSquareDensity_isTailRegular`: concrete
  Pareto-4 + uniform-square witness satisfying all main theorem hypotheses jointly.

## Source correspondence

Formalizes the illustrative examples in Section 2 of
`max_wt_mst15.tex`:
* Power-law example following Theorem 1 (`\eqref{tau_n_power_law}`):
  `IsPowerLawTail`, `IsPowerLawTail.isTailRegular`, `IsPowerLawTail.weightQuantile_bounds`.
* Exponential example following Theorem 1 (`\eqref{tau_n_exponential}`):
  `IsExponentialTail`, `IsExponentialTail.isTailRegular`,
  `IsExponentialTail.isTailRegular_general`, `IsExponentialTail.eventually_ccdf_mul_le`,
  `IsExponentialTail.weightQuantile_bounds`.
* Power-law and exponential `L²`-convergence examples following Theorem 2 (`\eqref{l2_conv_power}`,
  `\eqref{l2_conv_expo}`): `powerLaw_l2_upper_and_tendsto`, `exponential_l2_upper_and_tendsto`.

## Formalization Notes

Statement note on `max_wt_mst15.tex` (exponential example following
Theorem 1): when `0 < A₂ < A₁` in `exp (-A₁ * x ^ α) ≤ F_c(x) ≤ exp (-A₂ * x ^ α)`, the claimed
constant-`1` inequality `exp (-A₂ * (a * x) ^ α) ≤ a ^ (-s) * exp (-A₁ * x ^ α)` holds for large
`x` when `a > (A₁ / A₂) ^ (1 / α)` (`IsExponentialTail.eventually_ccdf_mul_le`) and fails when
`1 < a < (A₁ / A₂) ^ (1 / α)` (disproved in `Errata.lean`); uniform tail regularity over all
`a > 1` holds with constant `C = (A₁ / A₂) ^ (s / α)` (`IsExponentialTail.isTailRegular_general`),
specializing to `C = 1` when `A₁ = A₂` (`IsExponentialTail.isTailRegular`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Topology

namespace Papers.arxiv_2608_08529

/-! ### 1. Power-Law Weight Distributions -/

section PowerLaw

/-- Two-sided power-law tail decay for a weight distribution `μW` on `ℝ`: `0 < A₁ ≤ A₂`,
`0 < x₀`, `0 < s`, and `A₁ / x ^ s ≤ ccdf μW x ≤ A₂ / x ^ s` for all `x ≥ x₀`. -/
def IsPowerLawTail (μW : Measure ℝ) (A₁ A₂ x₀ s : ℝ) : Prop :=
  0 < A₁ ∧ A₁ ≤ A₂ ∧ 0 < x₀ ∧ 0 < s ∧
    ∀ x ≥ x₀, A₁ / x ^ s ≤ ccdf μW x ∧ ccdf μW x ≤ A₂ / x ^ s

/-- Unfolding characterization of `Papers.arxiv_2608_08529.IsPowerLawTail`. -/
@[simp, grind =]
theorem isPowerLawTail_iff {μW : Measure ℝ} {A₁ A₂ x₀ s : ℝ} :
    IsPowerLawTail μW A₁ A₂ x₀ s ↔
      0 < A₁ ∧ A₁ ≤ A₂ ∧ 0 < x₀ ∧ 0 < s ∧
        ∀ x ≥ x₀, A₁ / x ^ s ≤ ccdf μW x ∧ ccdf μW x ≤ A₂ / x ^ s :=
  Iff.rfl

/-- Positivity of the lower tail constant `A₁` in `IsPowerLawTail`. -/
theorem IsPowerLawTail.A₁_pos {μW : Measure ℝ} {A₁ A₂ x₀ s : ℝ}
    (h : IsPowerLawTail μW A₁ A₂ x₀ s) : 0 < A₁ :=
  h.1

/-- Ordering `A₁ ≤ A₂` of tail constants in `IsPowerLawTail`. -/
theorem IsPowerLawTail.A₁_le_A₂ {μW : Measure ℝ} {A₁ A₂ x₀ s : ℝ}
    (h : IsPowerLawTail μW A₁ A₂ x₀ s) : A₁ ≤ A₂ :=
  h.2.1

/-- Positivity of the threshold `x₀` in `IsPowerLawTail`. -/
theorem IsPowerLawTail.x₀_pos {μW : Measure ℝ} {A₁ A₂ x₀ s : ℝ}
    (h : IsPowerLawTail μW A₁ A₂ x₀ s) : 0 < x₀ :=
  h.2.2.1

/-- Positivity of the power-law exponent `s` in `IsPowerLawTail`. -/
theorem IsPowerLawTail.s_pos {μW : Measure ℝ} {A₁ A₂ x₀ s : ℝ}
    (h : IsPowerLawTail μW A₁ A₂ x₀ s) : 0 < s :=
  h.2.2.2.1

/-- Two-sided power-law `ccdf` bounds for `x ≥ x₀`. -/
theorem IsPowerLawTail.ccdf_bounds {μW : Measure ℝ} {A₁ A₂ x₀ s : ℝ}
    (h : IsPowerLawTail μW A₁ A₂ x₀ s) {x : ℝ} (hx : x₀ ≤ x) :
    A₁ / x ^ s ≤ ccdf μW x ∧ ccdf μW x ≤ A₂ / x ^ s :=
  h.2.2.2.2 x hx

/-- A power-law weight distribution with constants `A₁, A₂` and exponent `s` satisfies
`IsTailRegular μW (A₂ / A₁) x₀ s`. -/
theorem IsPowerLawTail.isTailRegular {μW : Measure ℝ} {A₁ A₂ x₀ s : ℝ}
    (h : IsPowerLawTail μW A₁ A₂ x₀ s) : IsTailRegular μW (A₂ / A₁) x₀ s := by
  have hA₁ : 0 < A₁ := h.A₁_pos
  have hA₂ : 0 < A₂ := hA₁.trans_le h.A₁_le_A₂
  have hx₀ : 0 < x₀ := h.x₀_pos
  have hs : 0 < s := h.s_pos
  refine ⟨div_pos hA₂ hA₁, hx₀, hs, ?_⟩
  intro a ha x hx
  have hx_pos : 0 < x := hx₀.trans hx
  have hax_ge : x₀ ≤ a * x := by nlinarith
  have hup := (h.ccdf_bounds hax_ge).2
  have hlow := (h.ccdf_bounds hx.le).1
  have ha_pos : 0 < a := zero_lt_one.trans ha
  have hpow_mul : (a * x) ^ s = a ^ s * x ^ s := Real.mul_rpow ha_pos.le hx_pos.le
  have hfactor : A₂ / (a ^ s * x ^ s) = ((A₂ / A₁) / a ^ s) * (A₁ / x ^ s) := by
    have has_ne : a ^ s ≠ 0 := (Real.rpow_pos_of_pos ha_pos s).ne'
    have hxs_ne : x ^ s ≠ 0 := (Real.rpow_pos_of_pos hx_pos s).ne'
    field_simp [hA₁.ne', has_ne, hxs_ne]
  calc
    ccdf μW (a * x) ≤ A₂ / (a * x) ^ s := hup
    _ = ((A₂ / A₁) / a ^ s) * (A₁ / x ^ s) := by rw [hpow_mul, hfactor]
    _ ≤ ((A₂ / A₁) / a ^ s) * ccdf μW x :=
        mul_le_mul_of_nonneg_left hlow (by positivity)

/-- Two-sided polynomial quantile growth `B₁ * z ^ (1 / s) ≤ weightQuantile μW z ≤ B₂ * z ^ (1 / s)`
for all sufficiently large `z` under `IsPowerLawTail μW A₁ A₂ x₀ s`. -/
theorem IsPowerLawTail.weightQuantile_bounds {μW : Measure ℝ} {A₁ A₂ x₀ s : ℝ}
    (h : IsPowerLawTail μW A₁ A₂ x₀ s) :
    ∃ B₁ > 0, ∃ B₂ > 0, ∃ Z₀ ≥ (1 : ℝ), ∀ z ≥ Z₀,
      B₁ * z ^ (1 / s) ≤ weightQuantile μW z ∧ weightQuantile μW z ≤ B₂ * z ^ (1 / s) := by
  have hA₁ : 0 < A₁ := h.A₁_pos
  have hA₂ : 0 < A₂ := hA₁.trans_le h.A₁_le_A₂
  have hx₀ : 0 < x₀ := h.x₀_pos
  have hs : 0 < s := h.s_pos
  let B₁ : ℝ := (A₁ / 2) ^ (1 / s)
  let B₂ : ℝ := (2 * A₂) ^ (1 / s)
  let Z₀ : ℝ := max 1 (max (2 * x₀ ^ s / A₁) (x₀ ^ s / (2 * A₂)))
  have hB₁ : 0 < B₁ := Real.rpow_pos_of_pos (by positivity) _
  have hB₂ : 0 < B₂ := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨B₁, hB₁, B₂, hB₂, Z₀, le_max_left _ _, ?_⟩
  intro z hz
  have hz1 : 1 ≤ z := (le_max_left _ _).trans hz
  have hz0 : 0 < z := zero_lt_one.trans_le hz1
  have hz_low : 2 * x₀ ^ s / A₁ ≤ z :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hz
  have hz_hi : x₀ ^ s / (2 * A₂) ≤ z :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hz
  set S : Set ℝ := {y : ℝ | 0 < y ∧ z⁻¹ ≤ ccdf μW y}
  have hB₂_pow : (B₂ * z ^ (1 / s)) ^ s = 2 * A₂ * z := by
    dsimp [B₂]
    rw [Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul (by positivity), ← Real.rpow_mul hz0.le,
      one_div_mul_cancel hs.ne', Real.rpow_one, Real.rpow_one]
  have hx₀_le_upper : x₀ ≤ B₂ * z ^ (1 / s) := by
    have hpow : x₀ ^ s ≤ (B₂ * z ^ (1 / s)) ^ s := by
      rw [hB₂_pow]
      rw [div_le_iff₀ (by positivity)] at hz_hi
      linarith
    exact le_of_pow_or_rpow_le (by positivity) hs hpow
  have hS_bdd : BddAbove S := by
    refine ⟨B₂ * z ^ (1 / s), fun y hy ↦ le_of_not_gt fun hgt ↦ ?_⟩
    have hy_x₀ : x₀ ≤ y := hx₀_le_upper.trans hgt.le
    have hpow_lt : 2 * A₂ * z < y ^ s := by
      rw [← hB₂_pow]
      exact Real.rpow_lt_rpow (by positivity) hgt hs
    have hccdf_lt : ccdf μW y < z⁻¹ := by
      have h1 := (h.ccdf_bounds hy_x₀).2
      have h2 : A₂ / y ^ s < A₂ / (2 * A₂ * z) :=
        div_lt_div_of_pos_left hA₂ (by positivity) hpow_lt
      have h3 : A₂ / (2 * A₂ * z) = (2 * z)⁻¹ := by
        field_simp [hA₂.ne', hz0.ne']
      have h4 : (2 * z)⁻¹ < z⁻¹ :=
        inv_strictAnti₀ hz0 (by linarith)
      linarith
    exact hy.2.not_gt hccdf_lt
  refine ⟨?_, ?_⟩
  · set x : ℝ := B₁ * z ^ (1 / s)
    have hx_pos : 0 < x := by positivity
    have hx_pow : x ^ s = (A₁ / 2) * z := by
      dsimp [x, B₁]
      rw [Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul (by positivity), ← Real.rpow_mul hz0.le,
        one_div_mul_cancel hs.ne', Real.rpow_one, Real.rpow_one]
    have hx_x₀ : x₀ ≤ x := by
      have hpow : x₀ ^ s ≤ x ^ s := by
        rw [hx_pow]
        rw [div_le_iff₀ hA₁] at hz_low
        linarith
      exact le_of_pow_or_rpow_le hx_pos.le hs hpow
    have hccdf_ge : z⁻¹ ≤ ccdf μW x := by
      have h1 := (h.ccdf_bounds hx_x₀).1
      have h2 : A₁ / x ^ s = 2 * z⁻¹ := by
        rw [hx_pow]
        field_simp [hA₁.ne', hz0.ne']
      have h3 : z⁻¹ ≤ 2 * z⁻¹ := by
        have : 0 < z⁻¹ := inv_pos.mpr hz0
        linarith
      linarith
    have hx_mem : x ∈ S := ⟨hx_pos, hccdf_ge⟩
    rw [weightQuantile_def]
    exact le_csSup hS_bdd hx_mem
  · rw [weightQuantile_def]
    refine Real.sSup_le (fun y hy ↦ le_of_not_gt fun hgt ↦ ?_) (by positivity)
    have hy_x₀ : x₀ ≤ y := hx₀_le_upper.trans hgt.le
    have hpow_lt : 2 * A₂ * z < y ^ s := by
      rw [← hB₂_pow]
      exact Real.rpow_lt_rpow (by positivity) hgt hs
    have hccdf_lt : ccdf μW y < z⁻¹ := by
      have h1 := (h.ccdf_bounds hy_x₀).2
      have h2 : A₂ / y ^ s < A₂ / (2 * A₂ * z) :=
        div_lt_div_of_pos_left hA₂ (by positivity) hpow_lt
      have h3 : A₂ / (2 * A₂ * z) = (2 * z)⁻¹ := by
        field_simp [hA₂.ne', hz0.ne']
      have h4 : (2 * z)⁻¹ < z⁻¹ :=
        inv_strictAnti₀ hz0 (by linarith)
      linarith
    exact hy.2.not_gt hccdf_lt
where
  le_of_pow_or_rpow_le {u v p : ℝ} (hv : 0 ≤ v) (hp : 0 < p)
      (h : u ^ p ≤ v ^ p) : u ≤ v := by
    by_contra hlt
    push Not at hlt
    exact (Real.rpow_lt_rpow hv hlt hp).not_ge h

/-- Cutoff exponent inequalities and `L²`-convergence ratio decay (`\eqref{l2_conv_power}`) for
power-law edge weights with `r_n = n ^ (-θ)`, `p_n = n ^ (-β)`, and
`L_n = n ^ max (4 / (2 + s)) (6 / (6 + s))`. -/
theorem powerLaw_l2_upper_and_tendsto {θ β s : ℝ} (hθ : 0 < θ) (hβ : 0 < β) (hs : 3 < s)
    (hcond : (1 - 2 * θ - β) * (2 - 2 / s) + 2 * max (4 / (2 + s)) (6 / (6 + s)) < 1) :
    let r : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (-θ)
    let p : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (-β)
    let L : ℕ → ℝ := fun n ↦ (n : ℝ) ^ max (4 / (2 + s)) (6 / (6 + s))
    (∀ n ≥ 1, r n ≤ 1 ∧ p n ≤ 1) ∧
    (∀ n : ℕ, (n : ℝ) ^ 4 / (L n) ^ s ≤ (L n) ^ 2 ∧
      (n : ℝ) ^ 2 / (L n) ^ (s / 3) ≤ (L n) ^ 2) ∧
    Tendsto (fun n : ℕ ↦ ((n : ℝ) * (r n) ^ 2 * (p n)) ^ (2 - 2 / s) * (L n) ^ 2 / (n : ℝ))
      atTop (𝓝 0) := by
  intro r p L
  let γ : ℝ := max (4 / (2 + s)) (6 / (6 + s))
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact ⟨Real.rpow_le_one_of_one_le_of_nonpos hn1 (by linarith),
      Real.rpow_le_one_of_one_le_of_nonpos hn1 (by linarith)⟩
  · intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        zero_div]
      exact ⟨sq_nonneg _, sq_nonneg _⟩
    · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
      have hLs : (L n) ^ s = (n : ℝ) ^ (γ * s) := by
        dsimp [L, γ]
        rw [← Real.rpow_mul hnpos.le]
      have hLs3 : (L n) ^ (s / 3) = (n : ℝ) ^ (γ * (s / 3)) := by
        dsimp [L, γ]
        rw [← Real.rpow_mul hnpos.le]
      have hL2 : (L n) ^ 2 = (n : ℝ) ^ (2 * γ) := by
        dsimp [L, γ]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hnpos.le, Nat.cast_ofNat, mul_comm]
      have h4_eq : (n : ℝ) ^ 4 / (L n) ^ s = (n : ℝ) ^ (4 - γ * s) := by
        rw [hLs, ← Real.rpow_natCast (n : ℝ) 4, ← Real.rpow_sub hnpos, Nat.cast_ofNat]
      have h2_eq : (n : ℝ) ^ 2 / (L n) ^ (s / 3) = (n : ℝ) ^ (2 - γ * (s / 3)) := by
        rw [hLs3, ← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_sub hnpos, Nat.cast_ofNat]
      have hexp1 : 4 - γ * s ≤ 2 * γ := by
        have hγ1 : 4 / (2 + s) ≤ γ := le_max_left _ _
        rw [div_le_iff₀ (by linarith)] at hγ1
        linarith
      have hexp2 : 2 - γ * (s / 3) ≤ 2 * γ := by
        have hγ2 : 6 / (6 + s) ≤ γ := le_max_right _ _
        rw [div_le_iff₀ (by linarith)] at hγ2
        linarith
      rw [h4_eq, h2_eq, hL2]
      exact ⟨Real.rpow_le_rpow_of_exponent_le hn1 hexp1,
        Real.rpow_le_rpow_of_exponent_le hn1 hexp2⟩
  · let δ : ℝ := (1 - 2 * θ - β) * (2 - 2 / s) + 2 * γ - 1
    have hδ : δ < 0 := by dsimp [δ, γ]; linarith
    have htend_rpow : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ δ) atTop (𝓝 0) := by
      have h1 := (tendsto_rpow_neg_atTop (neg_pos.mpr hδ)).comp tendsto_natCast_atTop_atTop
      simpa only [Function.comp_def, neg_neg] using h1
    refine htend_rpow.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hr2 : (r n) ^ 2 = (n : ℝ) ^ (-2 * θ) := by
      dsimp [r]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hnpos.le, Nat.cast_ofNat]
      ring_nf
    have hbase : (n : ℝ) * (r n) ^ 2 * (p n) = (n : ℝ) ^ (1 - 2 * θ - β) := by
      rw [hr2]
      dsimp [p]
      nth_rw 1 [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_add hnpos, ← Real.rpow_add hnpos]
      ring_nf
    have hL2 : (L n) ^ 2 = (n : ℝ) ^ (2 * γ) := by
      dsimp [L, γ]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hnpos.le, Nat.cast_ofNat, mul_comm]
    rw [hbase, ← Real.rpow_mul hnpos.le, hL2, ← Real.rpow_add hnpos]
    nth_rw 3 [← Real.rpow_one (n : ℝ)]
    rw [← Real.rpow_sub hnpos]

end PowerLaw

/-! ### 2. Exponential-Decay Weight Distributions -/

section ExponentialDecay

/-- Two-sided stretched-exponential tail decay for a weight distribution `μW` on `ℝ`:
`0 < A₂ ≤ A₁`, `0 < x₀`, `0 < α`, and
`Real.exp (-A₁ * x ^ α) ≤ ccdf μW x ∧ ccdf μW x ≤ Real.exp (-A₂ * x ^ α)` for all `x ≥ x₀`. -/
def IsExponentialTail (μW : Measure ℝ) (A₁ A₂ x₀ α : ℝ) : Prop :=
  0 < A₂ ∧ A₂ ≤ A₁ ∧ 0 < x₀ ∧ 0 < α ∧
    ∀ x ≥ x₀, Real.exp (-A₁ * x ^ α) ≤ ccdf μW x ∧ ccdf μW x ≤ Real.exp (-A₂ * x ^ α)

/-- Unfolding characterization of `Papers.arxiv_2608_08529.IsExponentialTail`. -/
@[simp, grind =]
theorem isExponentialTail_iff {μW : Measure ℝ} {A₁ A₂ x₀ α : ℝ} :
    IsExponentialTail μW A₁ A₂ x₀ α ↔
      0 < A₂ ∧ A₂ ≤ A₁ ∧ 0 < x₀ ∧ 0 < α ∧
        ∀ x ≥ x₀, Real.exp (-A₁ * x ^ α) ≤ ccdf μW x ∧ ccdf μW x ≤ Real.exp (-A₂ * x ^ α) :=
  Iff.rfl

/-- Positivity of the upper-bound rate constant `A₂` in `IsExponentialTail`. -/
theorem IsExponentialTail.A₂_pos {μW : Measure ℝ} {A₁ A₂ x₀ α : ℝ}
    (h : IsExponentialTail μW A₁ A₂ x₀ α) : 0 < A₂ :=
  h.1

/-- Ordering `A₂ ≤ A₁` of rate constants in `IsExponentialTail`. -/
theorem IsExponentialTail.A₂_le_A₁ {μW : Measure ℝ} {A₁ A₂ x₀ α : ℝ}
    (h : IsExponentialTail μW A₁ A₂ x₀ α) : A₂ ≤ A₁ :=
  h.2.1

/-- Positivity of the threshold `x₀` in `IsExponentialTail`. -/
theorem IsExponentialTail.x₀_pos {μW : Measure ℝ} {A₁ A₂ x₀ α : ℝ}
    (h : IsExponentialTail μW A₁ A₂ x₀ α) : 0 < x₀ :=
  h.2.2.1

/-- Positivity of the stretching exponent `α` in `IsExponentialTail`. -/
theorem IsExponentialTail.α_pos {μW : Measure ℝ} {A₁ A₂ x₀ α : ℝ}
    (h : IsExponentialTail μW A₁ A₂ x₀ α) : 0 < α :=
  h.2.2.2.1

/-- Two-sided stretched-exponential `ccdf` bounds for `x ≥ x₀`. -/
theorem IsExponentialTail.ccdf_bounds {μW : Measure ℝ} {A₁ A₂ x₀ α : ℝ}
    (h : IsExponentialTail μW A₁ A₂ x₀ α) {x : ℝ} (hx : x₀ ≤ x) :
    Real.exp (-A₁ * x ^ α) ≤ ccdf μW x ∧ ccdf μW x ≤ Real.exp (-A₂ * x ^ α) :=
  h.2.2.2.2 x hx

/-- When `A₁ = A₂ = A`, an exponential-decay weight distribution satisfies
`IsTailRegular μW 1 x₀' s` for every `s > 0` and a suitable threshold `x₀' > 0`. -/
theorem IsExponentialTail.isTailRegular {μW : Measure ℝ} {A x₀ α : ℝ}
    (h : IsExponentialTail μW A A x₀ α) {s : ℝ} (hs : 0 < s) :
    ∃ x₀' > 0, IsTailRegular μW 1 x₀' s := by
  have hA : 0 < A := h.A₂_pos
  have hx₀ : 0 < x₀ := h.x₀_pos
  have hα : 0 < α := h.α_pos
  let x₀' : ℝ := max x₀ ((s / (A * α)) ^ (1 / α))
  refine ⟨x₀', lt_of_lt_of_le hx₀ (le_max_left _ _), zero_lt_one,
    lt_of_lt_of_le hx₀ (le_max_left _ _), hs, ?_⟩
  intro a ha x hx
  have hx_x₀ : x₀ ≤ x := (le_max_left _ _).trans hx.le
  have hax_ge : x₀ ≤ a * x := by nlinarith
  have ha_pos : 0 < a := zero_lt_one.trans ha
  have hx_pos : 0 < x := hx₀.trans_le hx_x₀
  have hup := (h.ccdf_bounds hax_ge).2
  have hlow := (h.ccdf_bounds hx_x₀).1
  have hlog_bound : α * Real.log a ≤ a ^ α - 1 := by
    have hexp := Real.add_one_le_exp (α * Real.log a)
    have hpow : Real.exp (α * Real.log a) = a ^ α := by
      rw [Real.rpow_def_of_pos ha_pos]
      ring_nf
    linarith
  have hx_pow_gt : s / (A * α) < x ^ α := by
    have h1 : (s / (A * α)) ^ (1 / α) < x :=
      lt_of_le_of_lt (le_max_right _ _) hx
    have h2 := Real.rpow_lt_rpow (by positivity) h1 hα
    rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hα.ne', Real.rpow_one] at h2
  have hlog_pos : 0 < Real.log a := Real.log_pos ha
  have hexp_cmp : s * Real.log a ≤ A * (a * x) ^ α - A * x ^ α := by
    have hpow_mul : (a * x) ^ α = a ^ α * x ^ α := Real.mul_rpow ha_pos.le hx_pos.le
    rw [hpow_mul]
    have h1 : A * α * Real.log a ≤ A * (a ^ α - 1) := by
      nlinarith [hlog_bound]
    have h2 : s * Real.log a ≤ A * α * x ^ α * Real.log a := by
      have hsA : s ≤ A * α * x ^ α := by
        rw [div_lt_iff₀ (by positivity)] at hx_pow_gt
        linarith
      exact mul_le_mul_of_nonneg_right hsA hlog_pos.le
    calc
      s * Real.log a ≤ (A * α * Real.log a) * x ^ α := by linarith [h2]
      _ ≤ (A * (a ^ α - 1)) * x ^ α :=
          mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hx_pos.le α)
      _ = A * (a ^ α * x ^ α) - A * x ^ α := by ring
  have hrel : Real.exp (-A * (a * x) ^ α) ≤ (1 / a ^ s) * Real.exp (-A * x ^ α) := by
    have hinv_eq : (1 / a ^ s) * Real.exp (-A * x ^ α) =
        Real.exp (-s * Real.log a - A * x ^ α) := by
      rw [one_div, ← Real.rpow_neg ha_pos.le, Real.rpow_def_of_pos ha_pos, ← Real.exp_add]
      congr 1
      ring
    rw [hinv_eq]
    exact Real.exp_le_exp.mpr (by linarith)
  calc
    ccdf μW (a * x) ≤ Real.exp (-A * (a * x) ^ α) := hup
    _ ≤ (1 / a ^ s) * Real.exp (-A * x ^ α) := hrel
    _ ≤ (1 / a ^ s) * ccdf μW x := mul_le_mul_of_nonneg_left hlow (by positivity)

/-- For general `0 < A₂ ≤ A₁` in `IsExponentialTail μW A₁ A₂ x₀ α`, every `s > 0` and every
dilation factor `a > (A₁ / A₂) ^ (1 / α)` admit a threshold `x₀' > 0` such that
`ccdf μW (a * x) ≤ (1 / a ^ s) * ccdf μW x` for all `x > x₀'`. -/
theorem IsExponentialTail.eventually_ccdf_mul_le {μW : Measure ℝ} {A₁ A₂ x₀ α : ℝ}
    (h : IsExponentialTail μW A₁ A₂ x₀ α) {s a : ℝ} (hs : 0 < s)
    (ha : (A₁ / A₂) ^ (1 / α) < a) :
    ∃ x₀' > 0, ∀ x > x₀', ccdf μW (a * x) ≤ (1 / a ^ s) * ccdf μW x := by
  have hA₂ : 0 < A₂ := h.A₂_pos
  have hA₁ : 0 < A₁ := hA₂.trans_le h.A₂_le_A₁
  have hx₀ : 0 < x₀ := h.x₀_pos
  have hα : 0 < α := h.α_pos
  have ha1 : 1 < a := by
    have h1 : 1 ≤ A₁ / A₂ := (one_le_div hA₂).mpr h.A₂_le_A₁
    exact lt_of_le_of_lt (Real.one_le_rpow h1 (by positivity)) ha
  have ha_pos : 0 < a := zero_lt_one.trans ha1
  have hgap : 0 < A₂ * a ^ α - A₁ := by
    have h1 := Real.rpow_lt_rpow (by positivity) ha hα
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα.ne', Real.rpow_one,
      div_lt_iff₀ hA₂] at h1
    linarith
  let x₀' : ℝ := max x₀ ((s * Real.log a / (A₂ * a ^ α - A₁)) ^ (1 / α))
  refine ⟨x₀', lt_of_lt_of_le hx₀ (le_max_left _ _), ?_⟩
  intro x hx
  have hx_x₀ : x₀ ≤ x := (le_max_left _ _).trans hx.le
  have hax_ge : x₀ ≤ a * x := by nlinarith
  have hx_pos : 0 < x := hx₀.trans_le hx_x₀
  have hup := (h.ccdf_bounds hax_ge).2
  have hlow := (h.ccdf_bounds hx_x₀).1
  have hlog_pos : 0 < Real.log a := Real.log_pos ha1
  have hx_pow_gt : s * Real.log a / (A₂ * a ^ α - A₁) < x ^ α := by
    have h1 : (s * Real.log a / (A₂ * a ^ α - A₁)) ^ (1 / α) < x :=
      lt_of_le_of_lt (le_max_right _ _) hx
    have h2 := Real.rpow_lt_rpow (by positivity) h1 hα
    rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hα.ne', Real.rpow_one] at h2
  have hexp_cmp : s * Real.log a ≤ A₂ * (a * x) ^ α - A₁ * x ^ α := by
    rw [div_lt_iff₀ hgap] at hx_pow_gt
    rw [Real.mul_rpow ha_pos.le hx_pos.le]
    nlinarith [show (A₂ * a ^ α - A₁) * x ^ α = A₂ * (a ^ α * x ^ α) - A₁ * x ^ α by ring]
  have hrel : Real.exp (-A₂ * (a * x) ^ α) ≤ (1 / a ^ s) * Real.exp (-A₁ * x ^ α) := by
    have hinv_eq : (1 / a ^ s) * Real.exp (-A₁ * x ^ α) =
        Real.exp (-s * Real.log a - A₁ * x ^ α) := by
      rw [one_div, ← Real.rpow_neg ha_pos.le, Real.rpow_def_of_pos ha_pos, ← Real.exp_add]
      congr 1
      ring
    rw [hinv_eq]
    exact Real.exp_le_exp.mpr (by linarith)
  calc
    ccdf μW (a * x) ≤ Real.exp (-A₂ * (a * x) ^ α) := hup
    _ ≤ (1 / a ^ s) * Real.exp (-A₁ * x ^ α) := hrel
    _ ≤ (1 / a ^ s) * ccdf μW x := mul_le_mul_of_nonneg_left hlow (by positivity)

/-- For general `0 < A₂ ≤ A₁` in `IsExponentialTail μW A₁ A₂ x₀ α` and `[IsFiniteMeasure μW]`,
every `s > 0` admits a threshold `x₀' > 0` such that
`IsTailRegular μW ((A₁ / A₂) ^ (s / α)) x₀' s`. -/
theorem IsExponentialTail.isTailRegular_general {μW : Measure ℝ} [IsFiniteMeasure μW]
    {A₁ A₂ x₀ α : ℝ} (h : IsExponentialTail μW A₁ A₂ x₀ α) {s : ℝ} (hs : 0 < s) :
    ∃ x₀' > 0, IsTailRegular μW ((A₁ / A₂) ^ (s / α)) x₀' s := by
  have hA₂ : 0 < A₂ := h.A₂_pos
  have hA₁ : 0 < A₁ := hA₂.trans_le h.A₂_le_A₁
  have hx₀ : 0 < x₀ := h.x₀_pos
  have hα : 0 < α := h.α_pos
  let K : ℝ := (A₁ / A₂) ^ (1 / α)
  let C : ℝ := (A₁ / A₂) ^ (s / α)
  have hK_ge1 : 1 ≤ K := Real.one_le_rpow ((one_le_div hA₂).mpr h.A₂_le_A₁) (by positivity)
  have hK_pos : 0 < K := zero_lt_one.trans_le hK_ge1
  have hC_pos : 0 < C := Real.rpow_pos_of_pos (div_pos hA₁ hA₂) _
  have hC_eq : C = K ^ s := by
    dsimp [C, K]
    rw [← Real.rpow_mul (div_pos hA₁ hA₂).le, one_div_mul_eq_div]
  have hK_pow_α : K ^ α = A₁ / A₂ := by
    dsimp [K]
    rw [← Real.rpow_mul (div_pos hA₁ hA₂).le, one_div_mul_cancel hα.ne', Real.rpow_one]
  let x₀' : ℝ := max x₀ ((s / (A₁ * α)) ^ (1 / α))
  refine ⟨x₀', lt_of_lt_of_le hx₀ (le_max_left _ _), hC_pos,
    lt_of_lt_of_le hx₀ (le_max_left _ _), hs, ?_⟩
  intro a ha x hx
  have hx_x₀ : x₀ ≤ x := (le_max_left _ _).trans hx.le
  have hx_pos : 0 < x := hx₀.trans_le hx_x₀
  have ha_pos : 0 < a := zero_lt_one.trans ha
  by_cases haK : a ≤ K
  · have ha_pow : a ^ s ≤ C := by
      rw [hC_eq]
      exact Real.rpow_le_rpow ha_pos.le haK hs.le
    have h1_le : 1 ≤ C / a ^ s := (one_le_div (Real.rpow_pos_of_pos ha_pos s)).mpr ha_pow
    have hax_le : x ≤ a * x := le_mul_of_one_le_left hx_pos.le ha.le
    calc
      ccdf μW (a * x) ≤ ccdf μW x := ccdf_antitone μW hax_le
      _ = 1 * ccdf μW x := (one_mul _).symm
      _ ≤ (C / a ^ s) * ccdf μW x := mul_le_mul_of_nonneg_right h1_le (ccdf_nonneg _ _)
  · push Not at haK
    let b : ℝ := a / K
    have hb1 : 1 < b := (one_lt_div hK_pos).mpr haK
    have hb_pos : 0 < b := zero_lt_one.trans hb1
    have hax_ge : x₀ ≤ a * x := by nlinarith
    have hup := (h.ccdf_bounds hax_ge).2
    have hlow := (h.ccdf_bounds hx_x₀).1
    have hlog_bound : α * Real.log b ≤ b ^ α - 1 := by
      have hexp := Real.add_one_le_exp (α * Real.log b)
      have hpow : Real.exp (α * Real.log b) = b ^ α := by
        rw [Real.rpow_def_of_pos hb_pos]
        ring_nf
      linarith
    have hx_pow_gt : s / (A₁ * α) < x ^ α := by
      have h1 : (s / (A₁ * α)) ^ (1 / α) < x := lt_of_le_of_lt (le_max_right _ _) hx
      have h2 := Real.rpow_lt_rpow (by positivity) h1 hα
      rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hα.ne', Real.rpow_one] at h2
    have hlog_pos : 0 < Real.log b := Real.log_pos hb1
    have hexp_cmp : s * Real.log b ≤ A₁ * (b * x) ^ α - A₁ * x ^ α := by
      have hpow_mul : (b * x) ^ α = b ^ α * x ^ α := Real.mul_rpow hb_pos.le hx_pos.le
      rw [hpow_mul]
      have h1 : A₁ * α * Real.log b ≤ A₁ * (b ^ α - 1) := by nlinarith [hlog_bound]
      have h2 : s * Real.log b ≤ A₁ * α * x ^ α * Real.log b := by
        have hsA : s ≤ A₁ * α * x ^ α := by
          rw [div_lt_iff₀ (by positivity)] at hx_pow_gt
          linarith
        exact mul_le_mul_of_nonneg_right hsA hlog_pos.le
      calc
        s * Real.log b ≤ (A₁ * α * Real.log b) * x ^ α := by linarith [h2]
        _ ≤ (A₁ * (b ^ α - 1)) * x ^ α :=
            mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hx_pos.le α)
        _ = A₁ * (b ^ α * x ^ α) - A₁ * x ^ α := by ring
    have hA_eq : A₂ * (a * x) ^ α = A₁ * (b * x) ^ α := by
      have habK : a = b * K := (div_mul_cancel₀ a hK_pos.ne').symm
      rw [habK, Real.mul_rpow (by positivity) hx_pos.le,
        Real.mul_rpow hb_pos.le hK_pos.le, Real.mul_rpow hb_pos.le hx_pos.le, hK_pow_α]
      field_simp [hA₂.ne']
    have hC_div_eq : C / a ^ s = 1 / b ^ s := by
      have habK : a = b * K := (div_mul_cancel₀ a hK_pos.ne').symm
      rw [habK, Real.mul_rpow hb_pos.le hK_pos.le, ← hC_eq]
      field_simp [hC_pos.ne', (Real.rpow_pos_of_pos hb_pos s).ne']
    have hrel : Real.exp (-A₂ * (a * x) ^ α) ≤ (C / a ^ s) * Real.exp (-A₁ * x ^ α) := by
      rw [hC_div_eq]
      have hinv_eq : (1 / b ^ s) * Real.exp (-A₁ * x ^ α) =
          Real.exp (-s * Real.log b - A₁ * x ^ α) := by
        rw [one_div, ← Real.rpow_neg hb_pos.le, Real.rpow_def_of_pos hb_pos, ← Real.exp_add]
        congr 1
        ring
      rw [hinv_eq, show -A₂ * (a * x) ^ α = -(A₂ * (a * x) ^ α) by ring, hA_eq]
      exact Real.exp_le_exp.mpr (by linarith)
    calc
      ccdf μW (a * x) ≤ Real.exp (-A₂ * (a * x) ^ α) := hup
      _ ≤ (C / a ^ s) * Real.exp (-A₁ * x ^ α) := hrel
      _ ≤ (C / a ^ s) * ccdf μW x := mul_le_mul_of_nonneg_left hlow (by positivity)

/-- Two-sided logarithmic quantile growth
`B₁ * (Real.log z) ^ (1 / α) ≤ weightQuantile μW z ≤ B₂ * (Real.log z) ^ (1 / α)`
for all sufficiently large `z` under `IsExponentialTail μW A₁ A₂ x₀ α`. -/
theorem IsExponentialTail.weightQuantile_bounds {μW : Measure ℝ} {A₁ A₂ x₀ α : ℝ}
    (h : IsExponentialTail μW A₁ A₂ x₀ α) :
    ∃ B₁ > 0, ∃ B₂ > 0, ∃ Z₀ > (1 : ℝ), ∀ z ≥ Z₀,
      B₁ * (Real.log z) ^ (1 / α) ≤ weightQuantile μW z ∧
        weightQuantile μW z ≤ B₂ * (Real.log z) ^ (1 / α) := by
  have hA₂ : 0 < A₂ := h.A₂_pos
  have hA₁ : 0 < A₁ := hA₂.trans_le h.A₂_le_A₁
  have hx₀ : 0 < x₀ := h.x₀_pos
  have hα : 0 < α := h.α_pos
  let B₁ : ℝ := (1 / (2 * A₁)) ^ (1 / α)
  let B₂ : ℝ := (2 / A₂) ^ (1 / α)
  let Z₀ : ℝ := max 2 (max (Real.exp (2 * A₁ * x₀ ^ α)) (Real.exp ((A₂ / 2) * x₀ ^ α)))
  have hB₁ : 0 < B₁ := Real.rpow_pos_of_pos (by positivity) _
  have hB₂ : 0 < B₂ := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨B₁, hB₁, B₂, hB₂, Z₀, lt_of_lt_of_le one_lt_two (le_max_left _ _), ?_⟩
  intro z hz
  have hz2 : 2 ≤ z := (le_max_left _ _).trans hz
  have hz1 : 1 < z := lt_of_lt_of_le one_lt_two hz2
  have hz0 : 0 < z := zero_lt_one.trans hz1
  have hlog_pos : 0 < Real.log z := Real.log_pos hz1
  have hz_low : Real.exp (2 * A₁ * x₀ ^ α) ≤ z :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hz
  have hz_hi : Real.exp ((A₂ / 2) * x₀ ^ α) ≤ z :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hz
  set S : Set ℝ := {y : ℝ | 0 < y ∧ z⁻¹ ≤ ccdf μW y}
  have hB₂_pow : (B₂ * (Real.log z) ^ (1 / α)) ^ α = (2 / A₂) * Real.log z := by
    dsimp [B₂]
    rw [Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul (by positivity), ← Real.rpow_mul hlog_pos.le,
      one_div_mul_cancel hα.ne', Real.rpow_one, Real.rpow_one]
  have hx₀_le_upper : x₀ ≤ B₂ * (Real.log z) ^ (1 / α) := by
    have hlog_hi : (A₂ / 2) * x₀ ^ α ≤ Real.log z := by
      rw [Real.le_log_iff_exp_le hz0]
      exact hz_hi
    have hpow : x₀ ^ α ≤ (B₂ * (Real.log z) ^ (1 / α)) ^ α := by
      rw [hB₂_pow]
      have hmul : 2 * ((A₂ / 2) * x₀ ^ α) ≤ 2 * Real.log z := by linarith
      have heq : 2 * ((A₂ / 2) * x₀ ^ α) = A₂ * x₀ ^ α := by ring
      rw [heq] at hmul
      rw [div_mul_eq_mul_div, le_div_iff₀ hA₂]
      linarith
    by_contra hlt
    push Not at hlt
    exact (Real.rpow_lt_rpow (by positivity) hlt hα).not_ge hpow
  have hS_bdd : BddAbove S := by
    refine ⟨B₂ * (Real.log z) ^ (1 / α), fun y hy ↦ le_of_not_gt fun hgt ↦ ?_⟩
    have hy_x₀ : x₀ ≤ y := hx₀_le_upper.trans hgt.le
    have hpow_lt : (2 / A₂) * Real.log z < y ^ α := by
      rw [← hB₂_pow]
      exact Real.rpow_lt_rpow (by positivity) hgt hα
    have hccdf_lt : ccdf μW y < z⁻¹ := by
      have h1 := (h.ccdf_bounds hy_x₀).2
      have hmul : 2 * Real.log z < A₂ * y ^ α := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ hA₂] at hpow_lt
        linarith
      have h2 : Real.exp (-A₂ * y ^ α) < Real.exp (-2 * Real.log z) :=
        Real.exp_lt_exp.mpr (by linarith)
      have h3 : Real.exp (-2 * Real.log z) = (z ^ 2)⁻¹ := by
        rw [show -2 * Real.log z = -(2 * Real.log z) by ring, Real.exp_neg,
          show (2 : ℝ) * Real.log z = (2 : ℕ) * Real.log z by norm_num,
          Real.exp_nat_mul, Real.exp_log hz0]
      have h4 : (z ^ 2)⁻¹ < z⁻¹ := by
        refine inv_strictAnti₀ hz0 ?_
        nlinarith
      linarith
    exact hy.2.not_gt hccdf_lt
  refine ⟨?_, ?_⟩
  · set x : ℝ := B₁ * (Real.log z) ^ (1 / α)
    have hx_pos : 0 < x := by positivity
    have hx_pow : x ^ α = (1 / (2 * A₁)) * Real.log z := by
      dsimp [x, B₁]
      rw [Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul (by positivity), ← Real.rpow_mul hlog_pos.le,
        one_div_mul_cancel hα.ne', Real.rpow_one, Real.rpow_one]
    have hx_x₀ : x₀ ≤ x := by
      have hlog_low : 2 * A₁ * x₀ ^ α ≤ Real.log z := by
        rw [Real.le_log_iff_exp_le hz0]
        exact hz_low
      have hpow : x₀ ^ α ≤ x ^ α := by
        rw [hx_pow, one_div_mul_eq_div, le_div_iff₀ (by positivity)]
        linarith
      by_contra hlt
      push Not at hlt
      exact (Real.rpow_lt_rpow hx_pos.le hlt hα).not_ge hpow
    have hccdf_ge : z⁻¹ ≤ ccdf μW x := by
      have h1 := (h.ccdf_bounds hx_x₀).1
      have hmul : A₁ * x ^ α = Real.log z / 2 := by
        rw [hx_pow]
        field_simp [hA₁.ne']
      have h2 : Real.exp (-A₁ * x ^ α) = Real.exp (-(Real.log z / 2)) := by
        congr 1
        linarith
      have h3 : z⁻¹ ≤ Real.exp (-(Real.log z / 2)) := by
        nth_rw 1 [← Real.exp_log hz0]
        rw [← Real.exp_neg]
        exact Real.exp_le_exp.mpr (by linarith)
      linarith
    have hx_mem : x ∈ S := ⟨hx_pos, hccdf_ge⟩
    rw [weightQuantile_def]
    exact le_csSup hS_bdd hx_mem
  · rw [weightQuantile_def]
    refine Real.sSup_le (fun y hy ↦ le_of_not_gt fun hgt ↦ ?_) (by positivity)
    have hy_x₀ : x₀ ≤ y := hx₀_le_upper.trans hgt.le
    have hpow_lt : (2 / A₂) * Real.log z < y ^ α := by
      rw [← hB₂_pow]
      exact Real.rpow_lt_rpow (by positivity) hgt hα
    have hccdf_lt : ccdf μW y < z⁻¹ := by
      have h1 := (h.ccdf_bounds hy_x₀).2
      have hmul : 2 * Real.log z < A₂ * y ^ α := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ hA₂] at hpow_lt
        linarith
      have h2 : Real.exp (-A₂ * y ^ α) < Real.exp (-2 * Real.log z) :=
        Real.exp_lt_exp.mpr (by linarith)
      have h3 : Real.exp (-2 * Real.log z) = (z ^ 2)⁻¹ := by
        rw [show -2 * Real.log z = -(2 * Real.log z) by ring, Real.exp_neg,
          show (2 : ℝ) * Real.log z = (2 : ℕ) * Real.log z by norm_num,
          Real.exp_nat_mul, Real.exp_log hz0]
      have h4 : (z ^ 2)⁻¹ < z⁻¹ := by
        refine inv_strictAnti₀ hz0 ?_
        nlinarith
      linarith
    exact hy.2.not_gt hccdf_lt

private lemma tendsto_rpow_log_div_rpow_atTop {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun x : ℝ ↦ (Real.log x) ^ b / x ^ a) atTop (𝓝 0) := by
  let k : ℕ := Nat.ceil b + 1
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hb_le_k : b ≤ (k : ℝ) := (Nat.le_ceil b).trans (by exact_mod_cast Nat.le_succ _)
  have hb_le_kk : b ≤ ((k * k : ℕ) : ℝ) := by
    have hk1 : 1 ≤ k := Nat.le_add_left 1 _
    have hkk : k ≤ k * k := Nat.le_mul_self k
    exact hb_le_k.trans (by exact_mod_cast hkk)
  let c : ℝ := a / (k : ℝ)
  have hc : 0 < c := div_pos ha hk_pos
  have h1 : Tendsto (fun u : ℝ ↦ Real.log u ^ k / u) atTop (𝓝 0) := by
    have h := Real.tendsto_pow_log_div_mul_add_atTop 1 0 k one_ne_zero
    simpa only [one_mul, add_zero] using h
  have h2 : Tendsto (fun x : ℝ ↦ Real.log (x ^ c) ^ k / x ^ c) atTop (𝓝 0) :=
    h1.comp (tendsto_rpow_atTop hc)
  have h3 : Tendsto (fun x : ℝ ↦ (Real.log (x ^ c) ^ k / x ^ c) ^ k) atTop (𝓝 0) := by
    simpa only [zero_pow (by positivity : k ≠ 0)] using h2.pow k
  have h4 : Tendsto (fun x : ℝ ↦ (c ^ k) ^ k * (Real.log x ^ (k * k) / x ^ a)) atTop (𝓝 0) := by
    refine h3.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [Real.log_rpow hx, mul_pow, div_pow, mul_pow, ← pow_mul, ← pow_mul,
      ← Real.rpow_natCast (x ^ c) k, ← Real.rpow_mul hx.le]
    have hca : c * (k : ℝ) = a := div_mul_cancel₀ a hk_pos.ne'
    rw [hca, mul_div_assoc]
  have h5 : Tendsto (fun x : ℝ ↦ Real.log x ^ (k * k) / x ^ a) atTop (𝓝 0) := by
    have hck_ne : (c ^ k) ^ k ≠ 0 := by positivity
    have hmul := h4.const_mul ((c ^ k) ^ k)⁻¹
    rw [mul_zero] at hmul
    refine hmul.congr' ?_
    filter_upwards with x
    simp [hck_ne]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h5 ?_ ?_
  · filter_upwards [eventually_ge_atTop (Real.exp 1)] with x hx
    have hx1 : 1 ≤ x := (Real.one_le_exp zero_le_one).trans hx
    have hx0 : 0 < x := zero_lt_one.trans_le hx1
    exact div_nonneg (Real.rpow_nonneg (Real.log_nonneg hx1) _) (Real.rpow_nonneg hx0.le _)
  · filter_upwards [eventually_ge_atTop (Real.exp 1)] with x hx
    have hx1 : 1 ≤ x := (Real.one_le_exp zero_le_one).trans hx
    have hx0 : 0 < x := zero_lt_one.trans_le hx1
    have hlog1 : 1 ≤ Real.log x := by
      rw [Real.le_log_iff_exp_le hx0]
      exact hx
    refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg hx0.le a)
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hlog1 hb_le_kk

/-- Edge-probability bounds and `L²`-convergence ratio decay (`\eqref{l2_conv_expo}`) for
exponential-decay edge weights with `r_n = n ^ (-θ)`, `p_n = n ^ (-β)`, and
`(1 / 2) * (1 / 2 - β) < θ < 1 / 2 - β`. -/
theorem exponential_l2_upper_and_tendsto {θ β ζ : ℝ} (hθ : 0 < θ) (hβ : 0 < β) (hζ : 0 < ζ)
    (hθ_low : (1 / 2) * (1 / 2 - β) < θ) (hθ_hi : θ < 1 / 2 - β) :
    let r : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (-θ)
    let p : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (-β)
    (∀ n ≥ 1, r n ≤ 1 ∧ p n ≤ 1) ∧
    0 < 1 - 2 * θ - 2 * β ∧
    Tendsto (fun n : ℕ ↦ ((n : ℝ) * (r n) ^ 2 * (p n)) ^ 2 * (Real.log (n : ℝ)) ^ (2 * ζ) / (n : ℝ))
      atTop (𝓝 0) := by
  intro r p
  refine ⟨?_, by linarith, ?_⟩
  · intro n hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact ⟨Real.rpow_le_one_of_one_le_of_nonpos hn1 (by linarith),
      Real.rpow_le_one_of_one_le_of_nonpos hn1 (by linarith)⟩
  · let a : ℝ := 4 * θ + 2 * β - 1
    let b : ℝ := 2 * ζ
    have ha : 0 < a := by dsimp [a]; linarith
    have hb : 0 < b := by dsimp [b]; linarith
    have hnat_tendsto : Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ b / (n : ℝ) ^ a) atTop (𝓝 0) :=
      (tendsto_rpow_log_div_rpow_atTop ha hb).comp tendsto_natCast_atTop_atTop
    refine hnat_tendsto.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
    have hr2 : (r n) ^ 2 = (n : ℝ) ^ (-2 * θ) := by
      dsimp [r]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hnpos.le, Nat.cast_ofNat]
      ring_nf
    have hbase : (n : ℝ) * (r n) ^ 2 * (p n) = (n : ℝ) ^ (1 - 2 * θ - β) := by
      rw [hr2]
      dsimp [p]
      nth_rw 1 [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_add hnpos, ← Real.rpow_add hnpos]
      ring_nf
    have hsq : ((n : ℝ) * (r n) ^ 2 * (p n)) ^ 2 = (n : ℝ) ^ (2 - 4 * θ - 2 * β) := by
      rw [hbase, ← Real.rpow_natCast, ← Real.rpow_mul hnpos.le, Nat.cast_ofNat]
      ring_nf
    have hdiv : ((n : ℝ) * (r n) ^ 2 * (p n)) ^ 2 / (n : ℝ) = (n : ℝ) ^ (-a) := by
      rw [hsq]
      nth_rw 2 [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_sub hnpos]
      congr 1
      dsimp [a]
      ring
    calc
      (Real.log (n : ℝ)) ^ b / (n : ℝ) ^ a
          = (n : ℝ) ^ (-a) * (Real.log (n : ℝ)) ^ b := by
              rw [Real.rpow_neg hnpos.le, inv_mul_eq_div]
      _ = (((n : ℝ) * (r n) ^ 2 * (p n)) ^ 2 / (n : ℝ)) * (Real.log (n : ℝ)) ^ b := by
          rw [hdiv]
      _ = ((n : ℝ) * (r n) ^ 2 * (p n)) ^ 2 * (Real.log (n : ℝ)) ^ (2 * ζ) / (n : ℝ) := by
          dsimp [b]; ring

end ExponentialDecay

/-! ### 3. Joint Intended-Domain Non-Vacuity Witness -/

section NonVacuity

/-- The Pareto distribution `paretoMeasure 1 4` satisfies
`IsPowerLawTail (paretoMeasure 1 4) 1 1 1 4` with exact tail
`ccdf (paretoMeasure 1 4) x = 1 / x ^ (4 : ℝ)` for `x ≥ 1`. -/
theorem paretoFour_isPowerLawTail :
    IsPowerLawTail (paretoMeasure 1 4) 1 1 1 4 := by
  refine ⟨one_pos, le_rfl, one_pos, by norm_num, fun x hx1 ↦ ?_⟩
  have hx0 : 0 < x := zero_lt_one.trans_le hx1
  have hint_eq : ∫⁻ y in Set.Ioi x, paretoPDF 1 4 y = ENNReal.ofReal (x ^ (-4 : ℝ)) := by
    have hfun : Set.EqOn (paretoPDF 1 4)
        (fun y : ℝ ↦ ENNReal.ofReal ((4 : ℝ) * y ^ (-(5 : ℝ)))) (Set.Ioi x) := by
      intro y hy
      rw [paretoPDF_of_le (hx1.trans hy.le)]
      norm_num
    rw [setLIntegral_congr_fun measurableSet_Ioi hfun]
    have hnonneg : 0 ≤ᵐ[volume.restrict (Set.Ioi x)] fun y : ℝ ↦ (4 : ℝ) * y ^ (-5 : ℝ) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      have : 0 < y := hx0.trans hy
      positivity
    have hint : ∫ y in Set.Ioi x, (4 : ℝ) * y ^ (-5 : ℝ) = x ^ (-4 : ℝ) := by
      rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hx0]
      norm_num
      ring
    rw [← hint, ← ofReal_integral_eq_lintegral_ofReal _ hnonneg]
    exact ((integrableOn_Ioi_rpow_iff hx0).mpr (by norm_num)).const_mul 4
  have hccdf : ccdf (paretoMeasure 1 4) x = 1 / x ^ (4 : ℝ) := by
    rw [ccdf_def, measureReal_def, paretoMeasure, withDensity_apply _ measurableSet_Ioi, hint_eq,
      ENNReal.toReal_ofReal (by positivity), Real.rpow_neg hx0.le, one_div]
  rw [hccdf]
  exact ⟨le_rfl, le_rfl⟩

/-- Joint intended-domain non-vacuity witness: the uniform vertex law
`μX = volume.restrict unitSquare` and Pareto weight law `μW = paretoMeasure 1 4` jointly satisfy
`HasBoundedSquareDensity μX 1 1`, `IsProbabilityMeasure μW`, `∀ᵐ w ∂μW, 0 < w`, and
`IsTailRegular μW 1 1 4` with `s = 4 > 3`, so all hypotheses of Theorem 1(a), Theorem 1(b), and
Theorem 2 hold simultaneously on a non-degenerate planar BRGG. -/
theorem exists_joint_hasBoundedSquareDensity_isTailRegular :
    ∃ (μX : Measure Point2) (ε₁ ε₂ : ℝ) (μW : Measure ℝ) (C x₀ s : ℝ),
      HasBoundedSquareDensity μX ε₁ ε₂ ∧
      IsProbabilityMeasure μW ∧
      (∀ᵐ w ∂μW, 0 < w) ∧
      IsTailRegular μW C x₀ s ∧
      3 < s := by
  let μX : Measure Point2 := volume.restrict unitSquare
  let μW : Measure ℝ := paretoMeasure 1 4
  have hprobX : IsProbabilityMeasure μX := ⟨by
    dsimp [μX]
    rw [Measure.restrict_apply_univ, volume_unitSquare]⟩
  have hdens : HasBoundedSquareDensity μX 1 1 :=
    { ε₁_pos := zero_lt_one
      ε₁_le_ε₂ := le_rfl
      isProb := hprobX
      exists_density := ⟨fun _ ↦ 1, measurable_const, fun _ _ ↦ ⟨le_rfl, le_rfl⟩, by
        simp [μX]⟩ }
  have hprobW : IsProbabilityMeasure μW := isProbabilityMeasure_paretoMeasure one_pos (by norm_num)
  have haeW : ∀ᵐ w ∂μW, 0 < w := by
    have hs : MeasurableSet {w : ℝ | ¬ 0 < w} :=
      (measurableSet_lt measurable_const measurable_id).compl
    rw [ae_iff]
    dsimp only [μW]
    rw [paretoMeasure, withDensity_apply' _]
    change (∫⁻ w in {w : ℝ | ¬ 0 < w}, ENNReal.ofReal (paretoPDFReal 1 4 w) ∂volume) = 0
    rw [setLIntegral_eq_zero_iff hs (measurable_paretoPDFReal 1 4).ennreal_ofReal]
    exact ae_of_all _ fun w hw ↦ paretoPDF_of_lt ((not_lt.mp hw).trans_lt one_pos)
  have hreg : IsTailRegular μW 1 1 4 := by
    simpa only [div_one] using paretoFour_isPowerLawTail.isTailRegular
  exact ⟨μX, 1, 1, μW, 1, 1, 4, hdens, hprobW, haeW, hreg, by norm_num⟩

end NonVacuity

end Papers.arxiv_2608_08529

end
