module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathan Grieve, "Seshadri slope
   $\K$-semistability for the blow-up of projective space along a linear subspace",
   arXiv:2609.12319, https://arxiv.org/abs/2609.12319. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_12319.SlopeInvariants

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit Seshadri Slope Stability Calculations for Low-Dimensional Examples

This module formalizes the explicit Chow ring relations, numerical slope quantities, closed-form
integrals, and Seshadri slope $\mathrm{K}$-stability dichotomies for the three low-dimensional
projective bundle families:

1. Hirzebruch surfaces $\mathbb{F}_a \simeq \mathbb{P}(\mathcal{O}_{\mathbb{P}^1} \oplus
   \mathcal{O}_{\mathbb{P}^1}(a))$ ($r = 1, s = 1, a \ge 1$) at $\epsilon \in [0, 1)$ and the
   sign dichotomy at $\epsilon = 0$.
2. The specialized Hirzebruch surfaces $\mathbb{F}_1$ ($a = 1$) and $\mathbb{F}_2$ ($a = 2$)
   for $\epsilon \in [0, 1)$.
3. The blow-up $\mathrm{Bl}_{\mathbb{P}^1}(\mathbb{P}^3) \simeq
   \mathbb{P}(\mathcal{O}_{\mathbb{P}^1}^{\oplus 2} \oplus \mathcal{O}_{\mathbb{P}^1}(1))$
   ($r = 2, s = 1, a = 1$) for $\epsilon \in [0, 1)$.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2609_12319

open MeasureTheory

/-! ### Private Polynomial Integration Helper -/

private lemma integral_poly3 (c₀ c₁ c₂ c₃ b : ℝ) :
    (∫ t in (0 : ℝ)..b, (c₀ + c₁ * t + c₂ * t ^ 2 + c₃ * t ^ 3)) =
      c₀ * b + c₁ * b ^ 2 / 2 + c₂ * b ^ 3 / 3 + c₃ * b ^ 4 / 4 := by
  let F : ℝ → ℝ := fun t ↦ c₀ * t + c₁ * t ^ 2 / 2 + c₂ * t ^ 3 / 3 + c₃ * t ^ 4 / 4
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) b,
      HasDerivAt F (c₀ + c₁ * t + c₂ * t ^ 2 + c₃ * t ^ 3) t := by
    intro t _
    have h0 : HasDerivAt (fun s : ℝ ↦ c₀ * s) c₀ t := by
      simpa using HasDerivAt.const_mul c₀ (hasDerivAt_id' t)
    have h1 : HasDerivAt (fun s : ℝ ↦ c₁ * s ^ 2 / 2) (c₁ * t) t := by
      convert (HasDerivAt.const_mul c₁ (hasDerivAt_pow 2 t)).div_const 2 using 1
      ring
    have h2 : HasDerivAt (fun s : ℝ ↦ c₂ * s ^ 3 / 3) (c₂ * t ^ 2) t := by
      convert (HasDerivAt.const_mul c₂ (hasDerivAt_pow 3 t)).div_const 3 using 1
      ring
    have h3 : HasDerivAt (fun s : ℝ ↦ c₃ * s ^ 4 / 4) (c₃ * t ^ 3) t := by
      convert (HasDerivAt.const_mul c₃ (hasDerivAt_pow 4 t)).div_const 4 using 1
      ring
    exact ((h0.add h1).add h2).add h3
  have hint : IntervalIntegrable (fun t : ℝ ↦ c₀ + c₁ * t + c₂ * t ^ 2 + c₃ * t ^ 3)
      volume 0 b :=
    (((continuous_const.add (continuous_const.mul continuous_id)).add
      (continuous_const.mul (continuous_id.pow 2))).add
      (continuous_const.mul (continuous_id.pow 3))).intervalIntegrable 0 b
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  simpa [F] using hftc

/-! ## Part 1: Hirzebruch Surfaces $\mathbb{F}_a$ ($r = 1, s = 1, a \ge 1$) -/

/-- On the Hirzebruch surface `𝔽_a`, every power `N^i` with `i > 1` vanishes in the Chow ring. -/
theorem classN_pow_of_gt_one_FFa (R : Type*) [CommRing R] (a : ℤ) {i : ℕ} (hi : 1 < i) :
    classN R 1 1 a ^ i = 0 :=
  classN_pow_of_gt R 1 1 a hi

/-- On the Hirzebruch surface `𝔽_a`, the tautological class satisfies `M^2 = a M N`. -/
theorem classM_sq_FFa (R : Type*) [CommRing R] (a : ℤ) :
    classM R 1 1 a ^ 2 = (a : R) • (classM R 1 1 a * classN R 1 1 a) := by
  have h := classM_pow_succ R 1 1 a
  simpa [pow_one, mul_comm] using h

/-- On the Hirzebruch surface `𝔽_a`, every power `M^i` with `i > 2` vanishes in the Chow ring. -/
theorem classM_pow_of_gt_two_FFa (R : Type*) [CommRing R] (a : ℤ) {i : ℕ} (hi : 2 < i) :
    classM R 1 1 a ^ i = 0 :=
  classM_pow_of_gt_dim R 1 1 a hi

/-- Explicit leading volume coefficient `α₀(t)` on `𝔽_a`. -/
theorem alpha0_FFa (a : ℤ) (ε t : ℝ) :
    alpha0 1 1 a ε t = ((1 - ε - t) ^ 2 * (a : ℝ) + 2 * (1 - ε - t) * (ε + t)) / 2 := by
  rw [alpha0_eq_sum]
  have hIcc : Finset.Icc 1 (1 + 1) = {1, 2} := by decide
  rw [hIcc]
  norm_num [Finset.sum_pair, Nat.factorial, Nat.choose]
  ring

/-- Explicit subleading canonical coefficient `α₁(t)` on `𝔽_a`. -/
theorem alpha1_FFa (a : ℤ) (ε t : ℝ) :
    alpha1 1 1 a ε t = (1 - ε - t) * (a : ℝ) + (ε + t) - ((a : ℝ) - 2) * (1 - ε - t) / 2 := by
  rw [alpha1_eq_sum (by omega : 1 ≤ 1)]
  have hIcc1 : Finset.Icc (1 - 1) (1 + 1 - 1) = {0, 1} := by decide
  have hIcc2 : Finset.Icc 1 (1 + 1 - 1) = {1} := by decide
  rw [hIcc1, hIcc2]
  norm_num [Finset.sum_pair, Nat.factorial, Nat.choose]
  ring

/-- Explicit derivative `α₀'(t)` on `𝔽_a`. -/
theorem deriv_alpha0_FFa (a : ℤ) (ε t : ℝ) :
    deriv (alpha0 1 1 a ε) t = -((1 - ε - t) * (a : ℝ) + (ε + t) - (1 - ε - t)) := by
  rw [deriv_alpha0_eq_sum (by omega : 1 ≤ 1)]
  have hIcc1 : Finset.Icc (1 - 1) (1 + 1 - 1) = {0, 1} := by decide
  have hIcc2 : Finset.Icc 1 (1 + 1 - 1) = {1} := by decide
  rw [hIcc1, hIcc2]
  norm_num [Finset.sum_pair, Nat.factorial, Nat.choose]
  ring

/-- Explicit total slope `μ(L_ε)` on `𝔽_a`. -/
theorem slopeMu_FFa (a : ℤ) (ε : ℝ) :
    slopeMu 1 1 a ε =
      ((1 - ε) * (a : ℝ) + ε - ((a : ℝ) - 2) * (1 - ε) / 2) /
        (((1 - ε) ^ 2 * (a : ℝ) + 2 * ε * (1 - ε)) / 2) := by
  rw [slopeMu_def, alpha1_FFa, alpha0_FFa]
  ring

/-- Explicit denominator integral `∫₀^(1 - ε) α₀(t) dt` on `𝔽_a`. -/
theorem integral_alpha0_FFa (a : ℤ) (ε : ℝ) :
    (∫ t in (0 : ℝ)..(1 - ε), alpha0 1 1 a ε t) =
      -(1 / 6) * ((a : ℝ) - 2) * ε ^ 3 + (1 / 2) * ((a : ℝ) - 1) * ε ^ 2 -
        (1 / 2) * (a : ℝ) * ε + (1 / 6) * (a : ℝ) + 1 / 6 := by
  have hfun : alpha0 1 1 a ε = fun t : ℝ ↦
      ((1 - ε) ^ 2 * (a : ℝ) / 2 + (1 - ε) * ε) +
        (1 - 2 * ε - (1 - ε) * (a : ℝ)) * t +
        ((a : ℝ) / 2 - 1) * t ^ 2 + 0 * t ^ 3 := by
    ext t
    rw [alpha0_FFa]
    ring
  rw [hfun, integral_poly3]
  ring

/-- Explicit numerator integral `∫₀^(1 - ε) (α₁(t) + α₀'(t) / 2) dt` on `𝔽_a`. -/
theorem integral_num_FFa (a : ℤ) (ε : ℝ) :
    (∫ t in (0 : ℝ)..(1 - ε), (alpha1 1 1 a ε t + deriv (alpha0 1 1 a ε) t / 2)) =
      ε ^ 2 / 2 - (3 / 2) * ε + 1 := by
  have hfun : (fun t : ℝ ↦ alpha1 1 1 a ε t + deriv (alpha0 1 1 a ε) t / 2) =
      fun t : ℝ ↦ (3 / 2 - ε) + (-1) * t + 0 * t ^ 2 + 0 * t ^ 3 := by
    ext t
    rw [alpha1_FFa, deriv_alpha0_FFa]
    ring
  rw [hfun, integral_poly3]
  ring

/-- Explicit slope along `E` at threshold `c = 1 - ε` on `𝔽_a`. -/
theorem slopeMuAlong_FFa (a : ℤ) (ε : ℝ) :
    slopeMuAlong 1 1 a ε (1 - ε) =
      (ε ^ 2 / 2 - (3 / 2) * ε + 1) /
        (-(1 / 6) * ((a : ℝ) - 2) * ε ^ 3 + (1 / 2) * ((a : ℝ) - 1) * ε ^ 2 -
          (1 / 2) * (a : ℝ) * ε + (1 / 6) * (a : ℝ) + 1 / 6) := by
  rw [slopeMuAlong_def, integral_num_FFa, integral_alpha0_FFa]

/-- Closed-form slope difference `μ₁(L₀; E) - μ(L₀)` on `𝔽_a` for `a ≥ 1`. -/
theorem slopeDiff_FFa_zero {a : ℤ} (ha : 1 ≤ a) :
    slopeMuAlong 1 1 a 0 1 - slopeMu 1 1 a 0 =
      (-(a : ℝ) ^ 2 + 3 * (a : ℝ) - 2) / ((a : ℝ) ^ 2 + (a : ℝ)) := by
  have h1 : slopeMuAlong 1 1 a 0 (1 - 0) = slopeMuAlong 1 1 a 0 1 := by norm_num
  rw [← h1, slopeMuAlong_FFa, slopeMu_FFa]
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (show (0 : ℤ) < a by omega)
  have hd1 : -(1 / 6) * ((a : ℝ) - 2) * (0 : ℝ) ^ 3 + (1 / 2) * ((a : ℝ) - 1) * (0 : ℝ) ^ 2 -
      (1 / 2) * (a : ℝ) * 0 + (1 / 6) * (a : ℝ) + 1 / 6 ≠ 0 := by linarith
  have hd2 : ((1 - (0 : ℝ)) ^ 2 * (a : ℝ) + 2 * 0 * (1 - 0)) / 2 ≠ 0 := by linarith
  have hd3 : (a : ℝ) ^ 2 + (a : ℝ) ≠ 0 := by positivity
  rw [div_sub_div _ _ hd1 hd2, div_eq_div_iff (mul_ne_zero hd1 hd2) hd3]
  ring

/-- On `𝔽_a` (`a ≥ 1`), `μ₁(L₀; E) - μ(L₀) = 0` if and only if `a = 1` or `a = 2`. -/
theorem slopeDiff_FFa_zero_eq_zero_iff {a : ℤ} (ha : 1 ≤ a) :
    slopeMuAlong 1 1 a 0 1 - slopeMu 1 1 a 0 = 0 ↔ a = 1 ∨ a = 2 := by
  rw [slopeDiff_FFa_zero ha]
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (show (0 : ℤ) < a by omega)
  have hden_pos : (0 : ℝ) < (a : ℝ) ^ 2 + (a : ℝ) := by positivity
  rw [div_eq_zero_iff, or_iff_left hden_pos.ne']
  have hfac : -(a : ℝ) ^ 2 + 3 * (a : ℝ) - 2 = -(((a : ℝ) - 1) * ((a : ℝ) - 2)) := by ring
  rw [hfac, neg_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  constructor
  · rintro (h | h)
    · left; exact_mod_cast h
    · right; exact_mod_cast h
  · rintro (rfl | rfl) <;> norm_num

/-- On `𝔽_a` (`a ≥ 1`), `μ₁(L₀; E) - μ(L₀) < 0` if and only if `a ≠ 1` and `a ≠ 2`. -/
theorem slopeDiff_FFa_zero_lt_zero_iff {a : ℤ} (ha : 1 ≤ a) :
    slopeMuAlong 1 1 a 0 1 - slopeMu 1 1 a 0 < 0 ↔ a ≠ 1 ∧ a ≠ 2 := by
  rw [slopeDiff_FFa_zero ha]
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (show (0 : ℤ) < a by omega)
  have hden_pos : (0 : ℝ) < (a : ℝ) ^ 2 + (a : ℝ) := by positivity
  rw [div_lt_iff₀ hden_pos, zero_mul]
  constructor
  · intro hnum
    constructor
    · rintro rfl; norm_num at hnum
    · rintro rfl; norm_num at hnum
  · rintro ⟨h1, h2⟩
    have ha3 : (3 : ℝ) ≤ (a : ℝ) := by exact_mod_cast (show (3 : ℤ) ≤ a by omega)
    nlinarith

/-- On `𝔽_a` (`a ≥ 1`), the tautological class `M = L₀` is Seshadri slope `K`-semistable along
`E` at threshold `c = 1`. -/
theorem isSeshadriSlopeKSemistable_FFa_zero {a : ℤ} (ha : 1 ≤ a) :
    IsSeshadriSlopeKSemistable 1 1 a 0 1 := by
  rw [isSeshadriSlopeKSemistable_iff]
  by_cases h12 : a = 1 ∨ a = 2
  · have h0 := (slopeDiff_FFa_zero_eq_zero_iff ha).mpr h12
    linarith
  · have hlt := (slopeDiff_FFa_zero_lt_zero_iff ha).mpr (by tauto)
    linarith

/-- On `𝔽_a` (`a ≥ 1`), the tautological class `M = L₀` is Seshadri slope `K`-stable along `E`
at threshold `c = 1` if and only if `a ≠ 1` and `a ≠ 2`. -/
theorem isSeshadriSlopeKStable_FFa_zero_iff {a : ℤ} (ha : 1 ≤ a) :
    IsSeshadriSlopeKStable 1 1 a 0 1 ↔ a ≠ 1 ∧ a ≠ 2 := by
  rw [isSeshadriSlopeKStable_iff, ← sub_neg, slopeDiff_FFa_zero_lt_zero_iff ha]

/-- On `𝔽_a` (`a ≥ 1`), the Donaldson–Futaki invariant of the deformation to the normal cone at
`ε = 0, c = 1` is nonnegative. -/
theorem dncDonaldsonFutaki_FFa_zero_nonneg {a : ℤ} (ha : 1 ≤ a) :
    0 ≤ dncDonaldsonFutaki 1 1 a 0 1 := by
  have hα0 : 0 < alpha0 1 1 a 0 0 := alpha0_zero_pos ha le_rfl zero_lt_one
  have hI0 : 0 < ∫ t in (0 : ℝ)..1, alpha0 1 1 a 0 t := by
    simpa using integral_alpha0_pos (r := 1) (s := 1) ha le_rfl zero_lt_one
  exact (dncDonaldsonFutaki_nonneg_iff (by omega) hα0 hI0).mpr
    (isSeshadriSlopeKSemistable_FFa_zero ha)

/-- On `𝔽_a` (`a ≥ 1`), the Donaldson–Futaki invariant at `ε = 0, c = 1` is strictly positive if
and only if `a ≠ 1` and `a ≠ 2`. -/
theorem dncDonaldsonFutaki_FFa_zero_pos_iff {a : ℤ} (ha : 1 ≤ a) :
    0 < dncDonaldsonFutaki 1 1 a 0 1 ↔ a ≠ 1 ∧ a ≠ 2 := by
  have hα0 : 0 < alpha0 1 1 a 0 0 := alpha0_zero_pos ha le_rfl zero_lt_one
  have hI0 : 0 < ∫ t in (0 : ℝ)..1, alpha0 1 1 a 0 t := by
    simpa using integral_alpha0_pos (r := 1) (s := 1) ha le_rfl zero_lt_one
  rw [dncDonaldsonFutaki_pos_iff (by omega) hα0 hI0, isSeshadriSlopeKStable_FFa_zero_iff ha]

/-- On `𝔽_a` (`a ≥ 1`), the Donaldson–Futaki invariant at `ε = 0, c = 1` vanishes if and only if
`a = 1` or `a = 2`. -/
theorem dncDonaldsonFutaki_FFa_zero_eq_zero_iff {a : ℤ} (ha : 1 ≤ a) :
    dncDonaldsonFutaki 1 1 a 0 1 = 0 ↔ a = 1 ∨ a = 2 := by
  have hα0 : 0 < alpha0 1 1 a 0 0 := alpha0_zero_pos ha le_rfl zero_lt_one
  have hI0 : 0 < ∫ t in (0 : ℝ)..1, alpha0 1 1 a 0 t := by
    simpa using integral_alpha0_pos (r := 1) (s := 1) ha le_rfl zero_lt_one
  rw [dncDonaldsonFutaki_eq_zero_iff (by omega) hα0 hI0, slopeDiff_FFa_zero_eq_zero_iff ha]

/-! ## Part 2: Specialized Hirzebruch Surfaces $\mathbb{F}_1$ and $\mathbb{F}_2$ -/

/-- Explicit slope along `E` at `c = 1 - ε` on `𝔽₁`. -/
theorem slopeMuAlong_FF1 (ε : ℝ) :
    slopeMuAlong 1 1 1 ε (1 - ε) =
      (ε ^ 2 / 2 - (3 / 2) * ε + 1) / ((1 / 6) * ε ^ 3 - (1 / 2) * ε + 2 / 6) := by
  rw [slopeMuAlong_FFa]
  congr 1
  ring

/-- Explicit total slope `μ(L_ε)` on `𝔽₁`. -/
theorem slopeMu_FF1 (ε : ℝ) :
    slopeMu 1 1 1 ε = (ε - 3) / (ε ^ 2 - 1) := by
  rw [slopeMu_FFa]
  have hnum : (1 - ε) * ((1 : ℤ) : ℝ) + ε - (((1 : ℤ) : ℝ) - 2) * (1 - ε) / 2 =
      (-(ε - 3)) / 2 := by norm_num; ring
  have hden : ((1 - ε) ^ 2 * ((1 : ℤ) : ℝ) + 2 * ε * (1 - ε)) / 2 =
      (-(ε ^ 2 - 1)) / 2 := by norm_num; ring
  rw [hnum, hden, div_div_div_cancel_right₀ (by norm_num : (2 : ℝ) ≠ 0), neg_div_neg_eq]

/-- Closed-form slope difference `μ_{1 - ε}(L_ε; E) - μ(L_ε)` on `𝔽₁` for `ε ∈ [0, 1)`. -/
theorem slopeDiff_FF1 {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    slopeMuAlong 1 1 1 ε (1 - ε) - slopeMu 1 1 1 ε = 2 * ε / (ε ^ 2 + 3 * ε + 2) := by
  rw [slopeMuAlong_FF1, slopeMu_FF1]
  have hd1 : (1 / 6) * ε ^ 3 - (1 / 2) * ε + 2 / 6 ≠ 0 := by
    have hfac : (1 / 6) * ε ^ 3 - (1 / 2) * ε + 2 / 6 = (1 / 6) * (1 - ε) ^ 2 * (ε + 2) := by ring
    rw [hfac]
    have h1ε : 0 < 1 - ε := by linarith
    positivity
  have hd2 : ε ^ 2 - 1 ≠ 0 := by nlinarith
  have hd3 : ε ^ 2 + 3 * ε + 2 ≠ 0 := by positivity
  rw [div_sub_div _ _ hd1 hd2, div_eq_div_iff (mul_ne_zero hd1 hd2) hd3]
  ring

/-- On `𝔽₁`, the slope difference vanishes at `ε = 0`. -/
theorem slopeDiff_FF1_zero :
    slopeMuAlong 1 1 1 0 1 - slopeMu 1 1 1 0 = 0 := by
  simpa using slopeDiff_FF1 (ε := 0) le_rfl zero_lt_one

/-- On `𝔽₁`, the slope difference is strictly positive for every `ε ∈ (0, 1)`. -/
theorem slopeDiff_FF1_pos {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    0 < slopeMuAlong 1 1 1 ε (1 - ε) - slopeMu 1 1 1 ε := by
  rw [slopeDiff_FF1 hε0.le hε1]
  positivity

/-- On `𝔽₁`, the ample polarization `L_ε` (`0 < ε < 1`) is not Seshadri slope `K`-semistable
along `E` at threshold `c = 1 - ε`. -/
theorem not_isSeshadriSlopeKSemistable_FF1 {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ¬ IsSeshadriSlopeKSemistable 1 1 1 ε (1 - ε) := by
  rw [isSeshadriSlopeKSemistable_iff, not_le]
  linarith [slopeDiff_FF1_pos hε0 hε1]

/-- On `𝔽₁`, the Donaldson–Futaki invariant is strictly negative for every `ε ∈ (0, 1)`. -/
theorem dncDonaldsonFutaki_FF1_neg {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    dncDonaldsonFutaki 1 1 1 ε (1 - ε) < 0 := by
  have hα0 : 0 < alpha0 1 1 1 ε 0 := alpha0_zero_pos le_rfl hε0.le hε1
  have hI0 : 0 < ∫ t in (0 : ℝ)..(1 - ε), alpha0 1 1 1 ε t :=
    integral_alpha0_pos le_rfl hε0.le hε1
  have hnot := not_isSeshadriSlopeKSemistable_FF1 hε0 hε1
  rw [← dncDonaldsonFutaki_nonneg_iff (by omega) hα0 hI0, not_le] at hnot
  exact hnot

/-- Explicit slope along `E` at `c = 1 - ε` on `𝔽₂`. -/
theorem slopeMuAlong_FF2 (ε : ℝ) :
    slopeMuAlong 1 1 2 ε (1 - ε) =
      (ε ^ 2 / 2 - (3 / 2) * ε + 1) / ((1 / 2) * ε ^ 2 - ε + 1 / 2) := by
  rw [slopeMuAlong_FFa]
  congr 1
  norm_num
  ring

/-- Explicit total slope `μ(L_ε)` on `𝔽₂`. -/
theorem slopeMu_FF2 (ε : ℝ) :
    slopeMu 1 1 2 ε = (2 * (1 - ε) + ε) / ((1 - ε) ^ 2 + ε * (1 - ε)) := by
  rw [slopeMu_FFa]
  congr 1 <;> norm_num <;> ring

/-- On `𝔽₂`, the slope difference `μ_{1 - ε}(L_ε; E) - μ(L_ε)` vanishes identically for `ε < 1`. -/
theorem slopeDiff_FF2 {ε : ℝ} (hε1 : ε < 1) :
    slopeMuAlong 1 1 2 ε (1 - ε) - slopeMu 1 1 2 ε = 0 := by
  rw [slopeMuAlong_FF2, slopeMu_FF2, sub_eq_zero]
  have h1ε : 0 < 1 - ε := by linarith
  have hd1 : (1 / 2) * ε ^ 2 - ε + 1 / 2 ≠ 0 := by
    have hfac : (1 / 2) * ε ^ 2 - ε + 1 / 2 = (1 / 2) * (1 - ε) ^ 2 := by ring
    rw [hfac]
    positivity
  have hd2 : (1 - ε) ^ 2 + ε * (1 - ε) ≠ 0 := by
    have hfac : (1 - ε) ^ 2 + ε * (1 - ε) = 1 - ε := by ring
    rw [hfac]
    exact h1ε.ne'
  rw [div_eq_div_iff hd1 hd2]
  ring

/-- On `𝔽₂`, `L_ε` is Seshadri slope `K`-semistable along `E` for all `ε < 1`. -/
theorem isSeshadriSlopeKSemistable_FF2 {ε : ℝ} (hε1 : ε < 1) :
    IsSeshadriSlopeKSemistable 1 1 2 ε (1 - ε) := by
  rw [isSeshadriSlopeKSemistable_iff]
  linarith [slopeDiff_FF2 hε1]

/-- On `𝔽₂`, `L_ε` is never Seshadri slope `K`-stable along `E` for `ε < 1`. -/
theorem not_isSeshadriSlopeKStable_FF2 {ε : ℝ} (hε1 : ε < 1) :
    ¬ IsSeshadriSlopeKStable 1 1 2 ε (1 - ε) := by
  rw [isSeshadriSlopeKStable_iff]
  linarith [slopeDiff_FF2 hε1]

/-- On `𝔽₂`, the Donaldson–Futaki invariant vanishes identically for `ε ∈ [0, 1)`. -/
theorem dncDonaldsonFutaki_FF2_eq_zero {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    dncDonaldsonFutaki 1 1 2 ε (1 - ε) = 0 := by
  have hα0 : 0 < alpha0 1 1 2 ε 0 := alpha0_zero_pos (by omega) hε0 hε1
  have hI0 : 0 < ∫ t in (0 : ℝ)..(1 - ε), alpha0 1 1 2 ε t :=
    integral_alpha0_pos (by omega) hε0 hε1
  exact (dncDonaldsonFutaki_eq_zero_iff (by omega) hα0 hI0).mpr (slopeDiff_FF2 hε1)

/-! ## Part 3: Blow-Up $\mathrm{Bl}_{\mathbb{P}^1}(\mathbb{P}^3)$ ($r = 2, s = 1, a = 1$) -/

/-- Explicit leading volume coefficient `α₀(t)` on `Bl_{ℙ^1}(ℙ^3)`. -/
theorem alpha0_blP3 (ε t : ℝ) :
    alpha0 2 1 1 ε t = ((1 - ε - t) ^ 3 + 3 * (1 - ε - t) ^ 2 * (ε + t)) / 6 := by
  rw [alpha0_eq_sum]
  have hIcc : Finset.Icc 2 (2 + 1) = {2, 3} := by decide
  rw [hIcc]
  norm_num [Finset.sum_pair, Nat.factorial, Nat.choose]
  ring

/-- Explicit subleading canonical coefficient `α₁(t)` on `Bl_{ℙ^1}(ℙ^3)`. -/
theorem alpha1_blP3 (ε t : ℝ) :
    alpha1 2 1 1 ε t =
      (3 * (1 - ε - t) ^ 2 + 6 * (1 - ε - t) * (ε + t) + (1 - ε - t) ^ 2) / 4 := by
  rw [alpha1_eq_sum (by omega : 1 ≤ 2)]
  have hIcc1 : Finset.Icc (2 - 1) (2 + 1 - 1) = {1, 2} := by decide
  have hIcc2 : Finset.Icc 2 (2 + 1 - 1) = {2} := by decide
  rw [hIcc1, hIcc2]
  norm_num [Finset.sum_pair, Nat.factorial, Nat.choose]
  ring

/-- Explicit derivative `α₀'(t)` on `Bl_{ℙ^1}(ℙ^3)`. -/
theorem deriv_alpha0_blP3 (ε t : ℝ) :
    deriv (alpha0 2 1 1 ε) t = (1 - ε - t) ^ 2 - (1 - ε - t) := by
  rw [deriv_alpha0_eq_sum (by omega : 1 ≤ 2)]
  have hIcc1 : Finset.Icc (2 - 1) (2 + 1 - 1) = {1, 2} := by decide
  have hIcc2 : Finset.Icc 2 (2 + 1 - 1) = {2} := by decide
  rw [hIcc1, hIcc2]
  norm_num [Finset.sum_pair, Nat.factorial, Nat.choose]
  ring

/-- Explicit denominator integral `∫₀^(1 - ε) α₀(t) dt` on `Bl_{ℙ^1}(ℙ^3)`. -/
theorem integral_alpha0_blP3 (ε : ℝ) :
    (∫ t in (0 : ℝ)..(1 - ε), alpha0 2 1 1 ε t) =
      -(1 / 12) * ε ^ 4 + (1 / 6) * ε ^ 3 - (1 / 6) * ε + 1 / 12 := by
  have hfun : alpha0 2 1 1 ε = fun t : ℝ ↦
      ((1 - ε) ^ 2 / 2 - (1 - ε) ^ 3 / 3) +
        ((1 - ε) ^ 2 - (1 - ε)) * t +
        (1 / 2 - (1 - ε)) * t ^ 2 + (1 / 3) * t ^ 3 := by
    ext t
    rw [alpha0_blP3]
    ring
  rw [hfun, integral_poly3]
  ring

/-- Explicit numerator integral `∫₀^(1 - ε) (α₁(t) + α₀'(t) / 2) dt` on `Bl_{ℙ^1}(ℙ^3)`. -/
theorem integral_num_blP3 (ε : ℝ) :
    (∫ t in (0 : ℝ)..(1 - ε), (alpha1 2 1 1 ε t + deriv (alpha0 2 1 1 ε) t / 2)) =
      (1 / 2) * ε ^ 2 - ε + 1 / 2 := by
  have hfun : (fun t : ℝ ↦ alpha1 2 1 1 ε t + deriv (alpha0 2 1 1 ε) t / 2) =
      fun t : ℝ ↦ (1 - ε) + (-1) * t + 0 * t ^ 2 + 0 * t ^ 3 := by
    ext t
    rw [alpha1_blP3, deriv_alpha0_blP3]
    ring
  rw [hfun, integral_poly3]
  ring

/-- Unsimplified rational formula for `μ_{1 - ε}(L_ε; E)` on `Bl_{ℙ^1}(ℙ^3)`. -/
theorem slopeMuAlong_blP3_raw (ε : ℝ) :
    slopeMuAlong 2 1 1 ε (1 - ε) =
      ((1 / 2) * ε ^ 2 - ε + 1 / 2) /
        (-(1 / 12) * ε ^ 4 + (1 / 6) * ε ^ 3 - (1 / 6) * ε + 1 / 12) := by
  rw [slopeMuAlong_def, integral_num_blP3, integral_alpha0_blP3]

/-- Simplified formula `μ_{1 - ε}(L_ε; E) = -6 / (ε^2 - 1)` on `Bl_{ℙ^1}(ℙ^3)` for
`ε ∈ [0, 1)`. -/
theorem slopeMuAlong_blP3 {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    slopeMuAlong 2 1 1 ε (1 - ε) = -(6 / (ε ^ 2 - 1)) := by
  rw [slopeMuAlong_blP3_raw, show -(6 / (ε ^ 2 - 1)) = (-6) / (ε ^ 2 - 1) by rw [neg_div]]
  have hd1 : -(1 / 12) * ε ^ 4 + (1 / 6) * ε ^ 3 - (1 / 6) * ε + 1 / 12 ≠ 0 := by
    have hfac : -(1 / 12) * ε ^ 4 + (1 / 6) * ε ^ 3 - (1 / 6) * ε + 1 / 12 =
        (1 / 12) * (1 - ε) ^ 3 * (1 + ε) := by ring
    rw [hfac]
    have h1ε : 0 < 1 - ε := by linarith
    positivity
  have hd2 : ε ^ 2 - 1 ≠ 0 := by nlinarith
  rw [div_eq_div_iff hd1 hd2]
  ring

/-- Unsimplified rational formula for `μ(L_ε)` on `Bl_{ℙ^1}(ℙ^3)`. -/
theorem slopeMu_blP3_raw (ε : ℝ) :
    slopeMu 2 1 1 ε =
      (-(ε ^ 2 / 2) - ε / 2 + 1) / (ε ^ 3 / 3 - ε ^ 2 / 2 + 1 / 6) := by
  rw [slopeMu_def, alpha1_blP3, alpha0_blP3]
  congr 1 <;> ring

/-- Simplified formula `μ(L_ε) = (-6 ε - 12) / (4 ε^2 - 2 ε - 2)` on `Bl_{ℙ^1}(ℙ^3)` for
`ε ∈ [0, 1)`. -/
theorem slopeMu_blP3 {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    slopeMu 2 1 1 ε = (-6 * ε - 12) / (4 * ε ^ 2 - 2 * ε - 2) := by
  rw [slopeMu_blP3_raw]
  have hd1 : ε ^ 3 / 3 - ε ^ 2 / 2 + 1 / 6 ≠ 0 := by
    have hfac : ε ^ 3 / 3 - ε ^ 2 / 2 + 1 / 6 = (1 / 6) * (1 - ε) ^ 2 * (2 * ε + 1) := by ring
    rw [hfac]
    have h1ε : 0 < 1 - ε := by linarith
    positivity
  have hd2 : 4 * ε ^ 2 - 2 * ε - 2 ≠ 0 := by
    have hfac : 4 * ε ^ 2 - 2 * ε - 2 = -2 * (1 - ε) * (2 * ε + 1) := by ring
    rw [hfac]
    have h1ε : 0 < 1 - ε := by linarith
    nlinarith
  rw [div_eq_div_iff hd1 hd2]
  ring

/-- Closed-form slope difference `μ_{1 - ε}(L_ε; E) - μ(L_ε) = 3 ε / (2 ε^2 + 3 ε + 1)` on
`Bl_{ℙ^1}(ℙ^3)` for `ε ∈ [0, 1)`. -/
theorem slopeDiff_blP3 {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    slopeMuAlong 2 1 1 ε (1 - ε) - slopeMu 2 1 1 ε = 3 * ε / (2 * ε ^ 2 + 3 * ε + 1) := by
  rw [slopeMuAlong_blP3 hε0 hε1, slopeMu_blP3 hε0 hε1, ← neg_div]
  have hd1 : ε ^ 2 - 1 ≠ 0 := by nlinarith
  have hd2 : 4 * ε ^ 2 - 2 * ε - 2 ≠ 0 := by
    have hfac : 4 * ε ^ 2 - 2 * ε - 2 = -2 * (1 - ε) * (2 * ε + 1) := by ring
    rw [hfac]
    have h1ε : 0 < 1 - ε := by linarith
    nlinarith
  have hd3 : 2 * ε ^ 2 + 3 * ε + 1 ≠ 0 := by positivity
  rw [div_sub_div _ _ hd1 hd2, div_eq_div_iff (mul_ne_zero hd1 hd2) hd3]
  ring

/-- On `Bl_{ℙ^1}(ℙ^3)`, the slope difference is nonnegative for all `ε ∈ [0, 1)`. -/
theorem slopeDiff_blP3_nonneg {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    0 ≤ slopeMuAlong 2 1 1 ε (1 - ε) - slopeMu 2 1 1 ε := by
  rw [slopeDiff_blP3 hε0 hε1]
  positivity

/-- On `Bl_{ℙ^1}(ℙ^3)`, the tautological class `M = L₀` is Seshadri slope `K`-semistable yet not
Seshadri slope `K`-stable along `E` at threshold `c = 1`, with vanishing Donaldson–Futaki
invariant. -/
theorem blP3_zero_semistable_not_stable :
    IsSeshadriSlopeKSemistable 2 1 1 0 1 ∧
      ¬ IsSeshadriSlopeKStable 2 1 1 0 1 ∧
      dncDonaldsonFutaki 2 1 1 0 1 = 0 := by
  have hdiff : slopeMuAlong 2 1 1 0 1 - slopeMu 2 1 1 0 = 0 := by
    simpa using slopeDiff_blP3 (ε := 0) le_rfl zero_lt_one
  have hα0 : 0 < alpha0 2 1 1 0 0 := alpha0_zero_pos le_rfl le_rfl zero_lt_one
  have hI0 : 0 < ∫ t in (0 : ℝ)..1, alpha0 2 1 1 0 t := by
    simpa using integral_alpha0_pos (r := 2) (s := 1) le_rfl le_rfl zero_lt_one
  refine ⟨?_, ?_, ?_⟩
  · rw [isSeshadriSlopeKSemistable_iff]; linarith
  · rw [isSeshadriSlopeKStable_iff]; linarith
  · exact (dncDonaldsonFutaki_eq_zero_iff (by omega) hα0 hI0).mpr hdiff

/-- On `Bl_{ℙ^1}(ℙ^3)`, every ample class `L_ε` (`0 < ε < 1`) fails Seshadri slope
`K`-semistability along `E` at threshold `c = 1 - ε`, with strictly negative Donaldson–Futaki
invariant. -/
theorem blP3_pos_not_semistable {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ¬ IsSeshadriSlopeKSemistable 2 1 1 ε (1 - ε) ∧
      dncDonaldsonFutaki 2 1 1 ε (1 - ε) < 0 := by
  have hpos : 0 < slopeMuAlong 2 1 1 ε (1 - ε) - slopeMu 2 1 1 ε := by
    rw [slopeDiff_blP3 hε0.le hε1]
    positivity
  have hα0 : 0 < alpha0 2 1 1 ε 0 := alpha0_zero_pos le_rfl hε0.le hε1
  have hI0 : 0 < ∫ t in (0 : ℝ)..(1 - ε), alpha0 2 1 1 ε t :=
    integral_alpha0_pos le_rfl hε0.le hε1
  have hnot : ¬ IsSeshadriSlopeKSemistable 2 1 1 ε (1 - ε) := by
    rw [isSeshadriSlopeKSemistable_iff, not_le]
    linarith
  refine ⟨hnot, ?_⟩
  rw [← dncDonaldsonFutaki_nonneg_iff (by omega) hα0 hI0, not_le] at hnot
  exact hnot

end Papers.arxiv_2609_12319
