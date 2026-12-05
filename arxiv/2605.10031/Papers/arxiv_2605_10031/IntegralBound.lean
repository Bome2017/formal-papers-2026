module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amey Bhangale, Yezhou Zhang, "A
   4.509-Approximation Algorithm for Generalized Min Sum Set Cover", arXiv:2605.10031,
   https://arxiv.org/abs/2605.10031. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_10031.TailBound
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Jump Exponential Integral Bound (Claim 2.7) and Numerical Ratio at `β = 2.043`

This module formalizes **Claim** (`main.tex:559–617`), its
recursive telescoping across `k` covering regimes (`main.tex:619–628`), the antitone piecewise
multi-jump curve `multiJumpEnv`, and the exact numerical bound
`2.043 * e^{1 / 2.043} * (1 + e^{-1} / (2.043 - 1)) ≤ 4.509` from Amey Bhangale and Yezhou Zhang,
*"A 4.509-Approximation Algorithm for Generalized Min Sum Set Cover"* (`arXiv:2605.10031`).

## Main definitions

- `gapTailSum`: partial gap sum `S_i = ∑_{j = i}^{k - 1} δ_j`.
- `multiJumpTail` and `multiJumpEnv`: the piecewise upper-envelope curve switching between shifted
  `P^i` branches at the jump points `1 + δ_i` (`0 = δ_k ≤ δ_{k-1} ≤ … ≤ δ_1`).
- `betaGMSSC`: the paper's chosen kernel parameter `β = 2043 / 1000 = 2.043`.

## Main results

- `claim_max_integral`: **Claim** for all `i ≥ 2`, `0 ≤ a ≤ b`,
  `Δ ≥ 0`, `1 < β`, and `exp 1 ≤ (2β - 1) / (β - 1)`.
- `multiJumpEnv_props` and `multiJumpEnv_integral_le`: properties and recursive telescoping
  bounding `∫_{Ioi 1} multiJumpEnv k δ x * exp (x / β) dx` by `(β / (β - 1)) * exp (1 / β - 1)`.
- `exp_one_le_ratio_betaGMSSC` and `gmssc_ratio_le_4509`: verified numerical bounds at `β = 2.043`.
-/

public section

namespace Papers.arxiv_2605_10031

open MeasureTheory Set Filter Topology
open scoped BigOperators

/-- The paper's GMSSC kernel parameter `β = 2.043 = 2043 / 1000` (`main.tex:649`). -/
noncomputable abbrev betaGMSSC : ℝ := 2043 / 1000

/-! ### Elementary Exponential Integrals -/

private lemma integral_exp_linear_Ioc {α c a b : ℝ} (hα : α ≠ 0) (hab : a ≤ b) :
    ∫ x in Set.Ioc a b, Real.exp (α * x + c) =
      (Real.exp (α * b + c) - Real.exp (α * a + c)) / α := by
  have hderiv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun t ↦ Real.exp (α * t + c) / α) (Real.exp (α * x + c)) x := by
    intro x _
    have hlin : HasDerivAt (fun t ↦ α * t + c) α x := by
      simpa using ((hasDerivAt_id x).const_mul α).add_const c
    have hexp := hlin.exp.div_const α
    convert hexp using 1
    field_simp [hα]
  have hint : IntervalIntegrable (fun x ↦ Real.exp (α * x + c)) volume a b :=
    (by fun_prop : Continuous fun x ↦ Real.exp (α * x + c)).intervalIntegrable a b
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [intervalIntegral.integral_of_le hab] at hftc
  rw [hftc, sub_div]

private lemma integrableOn_exp_linear_Ioi {α c a : ℝ} (hα : α < 0) :
    IntegrableOn (fun x ↦ Real.exp (α * x + c)) (Set.Ioi a) := by
  have heq : (fun x ↦ Real.exp (α * x + c)) = fun x ↦ Real.exp c * Real.exp (α * x) := by
    ext x; rw [← Real.exp_add, add_comm]
  rw [heq]
  exact (integrableOn_exp_mul_Ioi hα a).const_mul (Real.exp c)

private lemma integral_exp_linear_Ioi {α c a : ℝ} (hα : α < 0) :
    ∫ x in Set.Ioi a, Real.exp (α * x + c) = -Real.exp (α * a + c) / α := by
  have hderiv : ∀ x ∈ Set.Ici a,
      HasDerivAt (fun t ↦ Real.exp (α * t + c) / α) (Real.exp (α * x + c)) x := by
    intro x _
    have hlin : HasDerivAt (fun t ↦ α * t + c) α x := by
      simpa using ((hasDerivAt_id x).const_mul α).add_const c
    convert hlin.exp.div_const α using 1
    field_simp [ne_of_lt hα]
  have htend : Tendsto (fun t ↦ Real.exp (α * t + c) / α) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t ↦ α * t + c) atTop atBot :=
      (tendsto_id.const_mul_atTop_of_neg hα).atBot_add tendsto_const_nhds
    have h2 : Tendsto (fun t ↦ Real.exp (α * t + c)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp h1
    simpa using h2.div_const α
  have h := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
    (integrableOn_exp_linear_Ioi hα) htend
  rw [h, zero_sub, neg_div]

private lemma tailBoundSmooth_mul_exp_eq (i : ℕ) (s β x : ℝ) :
    tailBoundSmooth i (x + s) * Real.exp (x / β) =
      Real.exp ((-Real.sqrt (i : ℝ) + 1 / β) * x +
        Real.sqrt (i : ℝ) * (((i : ℝ) - 1) / (i : ℝ) - s)) := by
  rw [tailBoundSmooth_eq_exp, ← Real.exp_add]
  congr 1; ring

private lemma tailBoundSmooth_coeff_neg {i : ℕ} (hi : 1 ≤ i) {β : ℝ} (hβ : 1 < β) :
    -Real.sqrt (i : ℝ) + 1 / β < 0 := by
  have h1 : 1 ≤ Real.sqrt (i : ℝ) := by
    rw [Real.le_sqrt zero_le_one (Nat.cast_nonneg i)]; norm_num; exact_mod_cast hi
  have h2 : 1 / β < 1 := (div_lt_one (by linarith)).mpr hβ
  linarith

private lemma tailBoundSmooth_integrableOn_Ioi {i : ℕ} (hi : 1 ≤ i) {β : ℝ} (hβ : 1 < β)
    (s a : ℝ) :
    IntegrableOn (fun x ↦ tailBoundSmooth i (x + s) * Real.exp (x / β)) (Set.Ioi a) := by
  simp_rw [tailBoundSmooth_mul_exp_eq]
  exact integrableOn_exp_linear_Ioi (tailBoundSmooth_coeff_neg hi hβ)

private lemma tailBoundSmooth_one_integral_Ioi {β : ℝ} (hβ : 1 < β) (s a : ℝ) :
    ∫ x in Set.Ioi a, tailBoundSmooth 1 (x + s) * Real.exp (x / β) =
      (β / (β - 1)) * Real.exp (-(a + s) + a / β) := by
  simp_rw [tailBoundSmooth_mul_exp_eq]
  have hneg : -Real.sqrt ((1 : ℕ) : ℝ) + 1 / β < 0 := tailBoundSmooth_coeff_neg le_rfl hβ
  rw [integral_exp_linear_Ioi hneg]
  simp only [Nat.cast_one, Real.sqrt_one, sub_self, zero_div, zero_sub, one_mul]
  have hβ0 : β ≠ 0 := by linarith
  have hβ1 : β - 1 ≠ 0 := by linarith
  have hcoeff : -1 + 1 / β = -(β - 1) / β := by field_simp [hβ0]; ring
  rw [hcoeff]
  have hexp : (-1 + 1 / β) * a + -s = -(a + s) + a / β := by ring
  rw [show -(β - 1) / β * a + -s = -(a + s) + a / β by rw [← hcoeff]; exact hexp]
  field_simp [hβ0, hβ1]

/-- Exact value of the single-curve baseline integral:
`∫_{Ioi 1} P^1(x) e^{x / β} dx = (β / (β - 1)) * e^{1 / β - 1}`. -/
theorem integral_tailBoundSmooth_one {β : ℝ} (hβ : 1 < β) :
    ∫ x in Set.Ioi (1 : ℝ), tailBoundSmooth 1 x * Real.exp (x / β) =
      (β / (β - 1)) * Real.exp (1 / β - 1) := by
  have h := tailBoundSmooth_one_integral_Ioi hβ 0 1
  simp only [add_zero] at h
  rw [h]
  congr 2; ring

/-! ### Claim (`\label{claim:max_integral}`, `main.tex:559–617`) -/

private lemma exp_inv_sqrt_div_le {u c : ℝ} (hu : 1 ≤ u) (hc0 : 0 < c) (hc1 : c < 1) :
    Real.exp (-1 / u) / (u - c) ≤ Real.exp (-1) / (1 - c) := by
  have hu_pos : 0 < u := by linarith
  have huc : 0 < u - c := by linarith
  have h1c : 0 < 1 - c := by linarith
  rw [div_le_div_iff₀ huc h1c]
  have hlog : Real.log (1 / u) ≤ 1 / u - 1 := Real.log_le_sub_one_of_pos (div_pos one_pos hu_pos)
  rw [Real.log_div one_ne_zero (ne_of_gt hu_pos), Real.log_one, zero_sub] at hlog
  have hexp_u : Real.exp (1 - 1 / u) ≤ u :=
    calc Real.exp (1 - 1 / u) ≤ Real.exp (Real.log u) := Real.exp_le_exp.mpr (by linarith)
      _ = u := Real.exp_log hu_pos
  have hlin : (1 - c) * Real.exp (1 - 1 / u) ≤ u - c := by nlinarith
  have hmul := mul_le_mul_of_nonneg_right hlin (le_of_lt (Real.exp_pos (-1)))
  have hrew : (1 - c) * Real.exp (1 - 1 / u) * Real.exp (-1) = Real.exp (-1 / u) * (1 - c) := by
    rw [mul_assoc, ← Real.exp_add, show 1 - 1 / u + -1 = -1 / u by ring, mul_comm]
  linarith

/-- **Claim (`\label{claim:max_integral}`, `main.tex:559–617`)**: for every `i ≥ 2`, `0 ≤ a ≤ b`,
`Δ ≥ 0`, `1 < β`, and `exp 1 ≤ (2β - 1) / (β - 1)` (in particular for `β = 2.043`),
jumping from `P^i` to `P^1` at `1 + b` never exceeds the single `P^1` integral from `1 + a`. -/
theorem claim_max_integral {i : ℕ} (hi : 2 ≤ i) {a b Δ β : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hΔ : 0 ≤ Δ) (hβ : 1 < β)
    (hE : Real.exp 1 ≤ (2 * β - 1) / (β - 1)) :
    (∫ x in Set.Ioc (1 + a) (1 + b),
        tailBoundSmooth i (x + (a + Δ) / (i : ℝ)) * Real.exp (x / β)) +
      (∫ x in Set.Ioi (1 + b),
        tailBoundSmooth 1 (x + b + (a + Δ) / ((i - 1 : ℕ) : ℝ)) * Real.exp (x / β)) ≤
      ∫ x in Set.Ioi (1 + a),
        tailBoundSmooth 1 (x + a + Δ / (i : ℝ)) * Real.exp (x / β) := by
  have hi_pos : (0 : ℝ) < (i : ℝ) := by exact_mod_cast (by omega : 0 < i)
  have hi2 : (2 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
  have him1_cast : ((i - 1 : ℕ) : ℝ) = (i : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ i), Nat.cast_one]
  have him1_pos : (0 : ℝ) < (i : ℝ) - 1 := by linarith
  have hsi_pos : 0 < Real.sqrt (i : ℝ) := Real.sqrt_pos.mpr hi_pos
  have hsi_sq : Real.sqrt (i : ℝ) ^ 2 = (i : ℝ) := Real.sq_sqrt (le_of_lt hi_pos)
  have hsi_ge1 : 1 ≤ Real.sqrt (i : ℝ) := by
    rw [Real.le_sqrt zero_le_one (le_of_lt hi_pos)]; linarith
  have hβ_pos : 0 < β := by linarith
  have hβ1_pos : 0 < β - 1 := by linarith
  set αi : ℝ := Real.sqrt (i : ℝ) - 1 / β
  have hαi_pos : 0 < αi := by
    have : 1 / β < 1 := (div_lt_one hβ_pos).mpr hβ
    linarith
  set α1 : ℝ := 1 - 1 / β
  have hα1_pos : 0 < α1 := by
    have : 1 / β < 1 := (div_lt_one hβ_pos).mpr hβ
    linarith
  have hα1_inv : 1 / α1 = β / (β - 1) := by
    dsimp [α1]; field_simp [ne_of_gt hβ_pos, ne_of_gt hβ1_pos]
  -- Closed-form smooth function `L(t)` agreeing with the LHS on `[a, ∞)`.
  let Ci : ℝ := Real.sqrt (i : ℝ) * (((i : ℝ) - 1) / (i : ℝ) - (a + Δ) / (i : ℝ))
  let L : ℝ → ℝ := fun t ↦
    (Real.exp (-αi * (1 + a) + Ci) - Real.exp (-αi * (1 + t) + Ci)) / αi +
      (β / (β - 1)) * Real.exp (-(1 + 2 * t + (a + Δ) / ((i : ℝ) - 1)) + (1 + t) / β)
  let Linf : ℝ := Real.exp (-αi * (1 + a) + Ci) / αi
  let RHS : ℝ := (β / (β - 1)) * Real.exp (-(1 + 2 * a + Δ / (i : ℝ)) + (1 + a) / β)
  -- Identify the three integrals with `L(b)` and `RHS`.
  have hI1 : ∫ x in Set.Ioc (1 + a) (1 + b),
      tailBoundSmooth i (x + (a + Δ) / (i : ℝ)) * Real.exp (x / β) =
      (Real.exp (-αi * (1 + a) + Ci) - Real.exp (-αi * (1 + b) + Ci)) / αi := by
    have hfun : (fun x ↦ tailBoundSmooth i (x + (a + Δ) / (i : ℝ)) * Real.exp (x / β)) =
        fun x ↦ Real.exp (-αi * x + Ci) := by
      ext x
      rw [tailBoundSmooth_mul_exp_eq]
      congr 1
      dsimp [αi, Ci]
      ring
    rw [hfun, integral_exp_linear_Ioc (neg_ne_zero.mpr (ne_of_gt hαi_pos)) (by linarith),
      div_neg, neg_div', neg_sub]
  have hI2 : ∫ x in Set.Ioi (1 + b),
      tailBoundSmooth 1 (x + b + (a + Δ) / ((i - 1 : ℕ) : ℝ)) * Real.exp (x / β) =
      (β / (β - 1)) * Real.exp (-(1 + 2 * b + (a + Δ) / ((i : ℝ) - 1)) + (1 + b) / β) := by
    have h := tailBoundSmooth_one_integral_Ioi hβ (b + (a + Δ) / ((i - 1 : ℕ) : ℝ)) (1 + b)
    have heq : (fun x ↦ tailBoundSmooth 1 (x + b + (a + Δ) / ((i - 1 : ℕ) : ℝ)) *
        Real.exp (x / β)) =
        fun x ↦ tailBoundSmooth 1 (x + (b + (a + Δ) / ((i - 1 : ℕ) : ℝ))) * Real.exp (x / β) := by
      ext x; ring_nf
    rw [heq, h, him1_cast]
    congr 2; ring
  have hI3 : ∫ x in Set.Ioi (1 + a),
      tailBoundSmooth 1 (x + a + Δ / (i : ℝ)) * Real.exp (x / β) = RHS := by
    have h := tailBoundSmooth_one_integral_Ioi hβ (a + Δ / (i : ℝ)) (1 + a)
    have heq : (fun x ↦ tailBoundSmooth 1 (x + a + Δ / (i : ℝ)) * Real.exp (x / β)) =
        fun x ↦ tailBoundSmooth 1 (x + (a + Δ / (i : ℝ))) * Real.exp (x / β) := by
      ext x; ring_nf
    rw [heq, h]
    dsimp [RHS]; congr 2; ring
  rw [hI1, hI2, hI3]
  change L b ≤ RHS
  -- Endpoint 1: `L a ≤ RHS`.
  have hLa : L a ≤ RHS := by
    dsimp [L, RHS]
    rw [sub_self, zero_div, zero_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have h1 : Δ / (i : ℝ) ≤ (a + Δ) / ((i : ℝ) - 1) := by
      have hnum : Δ ≤ a + Δ := by linarith
      calc Δ / (i : ℝ) ≤ Δ / ((i : ℝ) - 1) :=
            div_le_div_of_nonneg_left hΔ him1_pos (by linarith)
        _ ≤ (a + Δ) / ((i : ℝ) - 1) :=
            div_le_div_of_nonneg_right hnum (le_of_lt him1_pos)
    linarith
  -- Endpoint 2: `Linf ≤ RHS`.
  have hLinf : Linf ≤ RHS := by
    have hfrac : Real.exp (-1 / Real.sqrt (i : ℝ)) / αi ≤ Real.exp (-1) / α1 :=
      exp_inv_sqrt_div_le hsi_ge1 (div_pos one_pos hβ_pos) ((div_lt_one hβ_pos).mpr hβ)
    have hfrac' : Real.exp (-1 / Real.sqrt (i : ℝ)) / αi ≤ (β / (β - 1)) * Real.exp (-1) := by
      rw [← hα1_inv]; linarith [show Real.exp (-1) / α1 = 1 / α1 * Real.exp (-1) by ring]
    have hcomb1 : 2 * a ≤ ((i : ℝ) + 1) / Real.sqrt (i : ℝ) * a := by
      have hge2 : 2 ≤ ((i : ℝ) + 1) / Real.sqrt (i : ℝ) := by
        rw [le_div_iff₀ hsi_pos]
        nlinarith [sq_nonneg (Real.sqrt (i : ℝ) - 1), hsi_sq]
      exact mul_le_mul_of_nonneg_right hge2 ha
    have hcomb2 : Δ / (i : ℝ) ≤ Δ / Real.sqrt (i : ℝ) := by
      have hle : Real.sqrt (i : ℝ) ≤ (i : ℝ) := by
        have : Real.sqrt (i : ℝ) ^ 2 ≤ (i : ℝ) ^ 2 := by rw [hsi_sq]; nlinarith
        nlinarith
      exact div_le_div_of_nonneg_left hΔ hsi_pos hle
    have hexp_le : Real.exp (-(((i : ℝ) + 1) * a + Δ) / Real.sqrt (i : ℝ) + (1 + a) / β) ≤
        Real.exp (-(2 * a + Δ / (i : ℝ)) + (1 + a) / β) := by
      apply Real.exp_le_exp.mpr
      have hsplit : (((i : ℝ) + 1) * a + Δ) / Real.sqrt (i : ℝ) =
          ((i : ℝ) + 1) / Real.sqrt (i : ℝ) * a + Δ / Real.sqrt (i : ℝ) := by ring
      rw [neg_div, hsplit]
      linarith
    have hLinf_eq : Linf = (Real.exp (-1 / Real.sqrt (i : ℝ)) / αi) *
        Real.exp (-(((i : ℝ) + 1) * a + Δ) / Real.sqrt (i : ℝ) + (1 + a) / β) := by
      dsimp [Linf, αi, Ci]
      rw [div_mul_eq_mul_div, ← Real.exp_add]
      congr 2
      have h1 : Real.sqrt (i : ℝ) * ((i : ℝ) - 1) / (i : ℝ) =
          Real.sqrt (i : ℝ) - 1 / Real.sqrt (i : ℝ) := by
        field_simp [ne_of_gt hi_pos, ne_of_gt hsi_pos]
        rw [hsi_sq]
      have h2 : Real.sqrt (i : ℝ) * ((a + Δ) / (i : ℝ)) = (a + Δ) / Real.sqrt (i : ℝ) := by
        field_simp [ne_of_gt hi_pos, ne_of_gt hsi_pos]
        rw [hsi_sq]; ring
      have h3 : Real.sqrt (i : ℝ) * a = (i : ℝ) * a / Real.sqrt (i : ℝ) := by
        field_simp [ne_of_gt hsi_pos]
        rw [hsi_sq]; ring
      have h4 : Real.sqrt (i : ℝ) * (((i : ℝ) - 1) / (i : ℝ) - (a + Δ) / (i : ℝ)) =
          Real.sqrt (i : ℝ) * ((i : ℝ) - 1) / (i : ℝ) -
            Real.sqrt (i : ℝ) * ((a + Δ) / (i : ℝ)) := by
        ring
      rw [h4, h1, h2]
      have h5 : -(((i : ℝ) + 1) * a + Δ) / Real.sqrt (i : ℝ) =
          -((i : ℝ) * a / Real.sqrt (i : ℝ)) - (a + Δ) / Real.sqrt (i : ℝ) := by ring
      rw [h5, ← h3]
      ring
    have hRHS_eq : RHS = ((β / (β - 1)) * Real.exp (-1)) *
        Real.exp (-(2 * a + Δ / (i : ℝ)) + (1 + a) / β) := by
      dsimp [RHS]
      rw [mul_assoc, ← Real.exp_add]
      congr 2; ring
    rw [hLinf_eq, hRHS_eq]
    exact mul_le_mul hfrac' hexp_le (le_of_lt (Real.exp_pos _)) (by positivity)
  -- Derivative of `L(t)` factored as `pos(t) * (exp(g(t)) - E)`.
  let E : ℝ := (2 * β - 1) / (β - 1)
  let g : ℝ → ℝ := fun t ↦
    (2 - Real.sqrt (i : ℝ)) * t + (1 - 1 / Real.sqrt (i : ℝ)) +
      (1 / ((i : ℝ) - 1) - 1 / Real.sqrt (i : ℝ)) * (a + Δ)
  let P2 : ℝ → ℝ := fun t ↦
    Real.exp (-(1 + 2 * t + (a + Δ) / ((i : ℝ) - 1)) + (1 + t) / β)
  have hL_deriv : ∀ t : ℝ, HasDerivAt L (P2 t * (Real.exp (g t) - E)) t := by
    intro t
    have hd1 : HasDerivAt
        (fun s ↦ (Real.exp (-αi * (1 + a) + Ci) - Real.exp (-αi * (1 + s) + Ci)) / αi)
        (Real.exp (-αi * (1 + t) + Ci)) t := by
      have ha1 : HasDerivAt (fun s ↦ -αi * (1 + s) + Ci) (-αi) t := by
        have h := (((hasDerivAt_id t).const_add (1 : ℝ)).const_mul (-αi)).add_const Ci
        convert h using 1
        · rfl
        · ring
      have hs1 :=
        ((hasDerivAt_const t (Real.exp (-αi * (1 + a) + Ci))).fun_sub ha1.exp).div_const αi
      convert hs1 using 1
      field_simp [ne_of_gt hαi_pos]
      ring
    have hd2 : HasDerivAt
        (fun s ↦ (β / (β - 1)) *
          Real.exp (-(1 + 2 * s + (a + Δ) / ((i : ℝ) - 1)) + (1 + s) / β))
        (-E * P2 t) t := by
      have ha2 : HasDerivAt
          (fun s ↦ -(1 + 2 * s + (a + Δ) / ((i : ℝ) - 1)) + (1 + s) / β)
          (-(2 - 1 / β)) t := by
        have h1 : HasDerivAt (fun s ↦ -(1 + 2 * s + (a + Δ) / ((i : ℝ) - 1))) (-2) t := by
          have h := ((((hasDerivAt_id t).const_mul (2 : ℝ)).const_add (1 : ℝ)).add_const
            ((a + Δ) / ((i : ℝ) - 1))).fun_neg
          convert h using 1
          · ext s; simp only [id_eq]
          · ring
        have h2 : HasDerivAt (fun s ↦ (1 + s) / β) (1 / β) t := by
          have h := ((hasDerivAt_id t).const_add (1 : ℝ)).div_const β
          convert h using 1
          · ext s; simp only [id_eq]
        convert h1.fun_add h2 using 1
        ring
      have hs2 := ha2.exp.const_mul (β / (β - 1))
      convert hs2 using 1
      dsimp [E, P2]
      field_simp [ne_of_gt hβ_pos, ne_of_gt hβ1_pos]
    convert hd1.fun_add hd2 using 1
    have hprod : P2 t * Real.exp (g t) = Real.exp (-αi * (1 + t) + Ci) := by
      dsimp [P2, g, αi, Ci]
      rw [← Real.exp_add]
      congr 1
      have h1 : Real.sqrt (i : ℝ) * (((i : ℝ) - 1) / (i : ℝ) - (a + Δ) / (i : ℝ)) =
          Real.sqrt (i : ℝ) - 1 / Real.sqrt (i : ℝ) - (a + Δ) / Real.sqrt (i : ℝ) := by
        field_simp [ne_of_gt hi_pos, ne_of_gt hsi_pos]
        rw [hsi_sq]
      rw [h1]
      ring
    linarith [hprod]
  have hL_cont : Continuous L := continuous_iff_continuousAt.mpr fun t ↦ (hL_deriv t).continuousAt
  have hL_tend : Tendsto L atTop (𝓝 Linf) := by
    have h1 : Tendsto (fun t ↦ Real.exp (-αi * (1 + t) + Ci)) atTop (𝓝 0) := by
      have ha : Tendsto (fun t ↦ -αi * (1 + t) + Ci) atTop atBot := by
        have hrew : (fun t ↦ -αi * (1 + t) + Ci) = fun t ↦ (-αi) * t + (-αi + Ci) := by
          ext t; ring
        rw [hrew]
        exact (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hαi_pos)).atBot_add
          tendsto_const_nhds
      exact Real.tendsto_exp_atBot.comp ha
    have h2 : Tendsto P2 atTop (𝓝 0) := by
      have hcoeff : -2 + 1 / β < 0 := by
        have : 1 / β < 1 := (div_lt_one hβ_pos).mpr hβ; linarith
      have ha : Tendsto (fun t ↦ -(1 + 2 * t + (a + Δ) / ((i : ℝ) - 1)) + (1 + t) / β)
          atTop atBot := by
        have hrew : (fun t ↦ -(1 + 2 * t + (a + Δ) / ((i : ℝ) - 1)) + (1 + t) / β) =
            fun t ↦ (-2 + 1 / β) * t + (-1 - (a + Δ) / ((i : ℝ) - 1) + 1 / β) := by
          ext t; ring
        rw [hrew]
        exact (tendsto_id.const_mul_atTop_of_neg hcoeff).atBot_add tendsto_const_nhds
      exact Real.tendsto_exp_atBot.comp ha
    have hL1 : Tendsto
        (fun t ↦ (Real.exp (-αi * (1 + a) + Ci) - Real.exp (-αi * (1 + t) + Ci)) / αi)
        atTop (𝓝 Linf) := by
      simpa [Linf] using (tendsto_const_nhds.sub h1).div_const αi
    have hL2 : Tendsto (fun t ↦ (β / (β - 1)) * P2 t) atTop (𝓝 0) := by
      simpa using h2.const_mul (β / (β - 1))
    simpa [L, P2] using hL1.add hL2
  -- Case split on `i ≥ 4` vs `i ∈ {2, 3}`!
  by_cases hi4 : 4 ≤ i
  · -- `i ≥ 4`: `L'(t) ≤ 0` on `[a, b]` since `2 - √i ≤ 0` and `1/(i - 1) ≤ 1/√i`.
    have hsi_ge2 : 2 ≤ Real.sqrt (i : ℝ) := by
      rw [Real.le_sqrt (by norm_num) (le_of_lt hi_pos)]
      have : (4 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi4
      linarith
    have hsi_le_im1 : Real.sqrt (i : ℝ) ≤ (i : ℝ) - 1 := by
      have : Real.sqrt (i : ℝ) ^ 2 ≤ ((i : ℝ) - 1) ^ 2 := by
        rw [hsi_sq]
        have : (4 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi4
        nlinarith
      nlinarith
    have hinv_le : 1 / ((i : ℝ) - 1) ≤ 1 / Real.sqrt (i : ℝ) :=
      one_div_le_one_div_of_le hsi_pos hsi_le_im1
    have hanti : AntitoneOn L (Set.Icc a b) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc a b) hL_cont.continuousOn
        (fun t _ ↦ (hL_deriv t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
      rw [(hL_deriv t).deriv]
      rw [interior_Icc] at ht
      have ht0 : 0 ≤ t := le_trans ha (le_of_lt ht.1)
      have hgt1 : g t ≤ 1 := by
        dsimp [g]
        have h1 : (2 - Real.sqrt (i : ℝ)) * t ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by linarith) ht0
        have h2 : (1 / ((i : ℝ) - 1) - 1 / Real.sqrt (i : ℝ)) * (a + Δ) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
        have h3 : 0 < 1 / Real.sqrt (i : ℝ) := div_pos one_pos hsi_pos
        linarith
      have hexp_le : Real.exp (g t) ≤ E := le_trans (Real.exp_le_exp.mpr hgt1) hE
      exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt (Real.exp_pos _)) (sub_nonpos.mpr hexp_le)
    exact le_trans (hanti (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) hab) hLa
  · -- `i = 2` or `i = 3`: `2 - √i > 0`, so `g` is monotone increasing!
    have hi3 : i ≤ 3 := by omega
    have hsi_lt2 : Real.sqrt (i : ℝ) < 2 := by
      have : Real.sqrt (i : ℝ) ^ 2 < (2 : ℝ) ^ 2 := by
        rw [hsi_sq]
        have : (i : ℝ) ≤ 3 := by exact_mod_cast hi3
        linarith
      nlinarith
    have hg_mono : Monotone g := fun t₁ t₂ ht ↦ by dsimp [g]; nlinarith
    by_cases hsign : Real.exp (g b) ≤ E
    · -- `L' ≤ 0` on `[a, b]` -> `L b ≤ L a ≤ RHS`.
      have hanti : AntitoneOn L (Set.Icc a b) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc a b) hL_cont.continuousOn
          (fun t _ ↦ (hL_deriv t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
        rw [(hL_deriv t).deriv]
        rw [interior_Icc] at ht
        have hle : Real.exp (g t) ≤ E :=
          le_trans (Real.exp_le_exp.mpr (hg_mono (le_of_lt ht.2))) hsign
        exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt (Real.exp_pos _)) (sub_nonpos.mpr hle)
      exact le_trans (hanti (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) hab) hLa
    · -- `L' ≥ 0` on `[b, ∞)` -> `L b ≤ Linf ≤ RHS`.
      have hE_lt : E < Real.exp (g b) := lt_of_not_ge hsign
      have hmono : MonotoneOn L (Set.Ici b) := by
        refine monotoneOn_of_deriv_nonneg (convex_Ici b) hL_cont.continuousOn
          (fun t _ ↦ (hL_deriv t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
        rw [(hL_deriv t).deriv]
        rw [interior_Ici] at ht
        have hbt : b ≤ t := le_of_lt ht
        have hge : E ≤ Real.exp (g t) :=
          le_trans (le_of_lt hE_lt) (Real.exp_le_exp.mpr (hg_mono hbt))
        exact mul_nonneg (le_of_lt (Real.exp_pos _)) (sub_nonneg.mpr hge)
      have hle_inf : L b ≤ Linf :=
        ge_of_tendsto hL_tend (eventually_atTop.mpr ⟨b, fun t ht ↦ hmono le_rfl ht ht⟩)
      exact le_trans hle_inf hLinf

/-! ### Multi-Jump Piecewise Curve `Φ` and Recursive Telescoping -/

/-- Partial tail sum `S_i = ∑_{j = i}^{k - 1} δ_j` appearing in the shifted arguments of `P^i`. -/
@[expose]
def gapTailSum (k : ℕ) (δ : ℕ → ℝ) (i : ℕ) : ℝ :=
  ∑ j ∈ Finset.Ico i k, δ j

/-- Recursive piecewise curve `multiJumpTail m k δ x` on `(1 + δ_m, ∞)` for `1 ≤ m ≤ k`,
using `P^m(x + S_m / m)` on `(1 + δ_m, 1 + δ_{m-1}]` and recursing to `m - 1` above
`1 + δ_{m-1}`. -/
@[expose]
noncomputable def multiJumpTail : (m : ℕ) → (k : ℕ) → (ℕ → ℝ) → ℝ → ℝ
  | 0, _, _, _ => 1
  | 1, k, δ, x => tailBoundSmooth 1 (x + gapTailSum k δ 1)
  | m + 2, k, δ, x =>
    if x ≤ 1 + δ (m + 1) then
      tailBoundSmooth (m + 2) (x + gapTailSum k δ (m + 2) / ((m + 2 : ℕ) : ℝ))
    else
      multiJumpTail (m + 1) k δ x

/-- Top-level piecewise curve `Φ_k(x)` defined on `ℝ`: `1` for `x ≤ 1`, and
`multiJumpTail k k δ x` for `x > 1`. -/
@[expose]
noncomputable def multiJumpEnv (k : ℕ) (δ : ℕ → ℝ) (x : ℝ) : ℝ :=
  if 1 < x then multiJumpTail k k δ x else 1

/-- `gapTailSum k δ k = 0`. -/
theorem gapTailSum_self (k : ℕ) (δ : ℕ → ℝ) : gapTailSum k δ k = 0 := by
  simp [gapTailSum]

/-- Recurrence `S_i = δ_i + S_{i+1}` for `i < k`. -/
theorem gapTailSum_succ (k : ℕ) (δ : ℕ → ℝ) {i : ℕ} (hi : i < k) :
    gapTailSum k δ i = δ i + gapTailSum k δ (i + 1) := by
  unfold gapTailSum
  rw [← Finset.sum_Ico_consecutive δ (le_of_lt (Nat.lt_succ_self i)) (Nat.succ_le_of_lt hi)]
  simp

/-- Nonnegativity of `gapTailSum k δ i` when `δ` is nonnegative. -/
theorem gapTailSum_nonneg (k : ℕ) {δ : ℕ → ℝ} (hδ : ∀ j, 0 ≤ δ j) (i : ℕ) :
    0 ≤ gapTailSum k δ i :=
  Finset.sum_nonneg fun j _ ↦ hδ j

/-- If `δ` is nonnegative and non-increasing on `[1, k)` and `δ i = 0`, then
`gapTailSum k δ i = 0`. -/
theorem gapTailSum_eq_zero_of_zero {k i : ℕ} (hi1 : 1 ≤ i) {δ : ℕ → ℝ}
    (hδ0 : ∀ j, 0 ≤ δ j) (hδ_anti : ∀ j, 1 ≤ j → j < k → δ (j + 1) ≤ δ j) (hzero : δ i = 0) :
    gapTailSum k δ i = 0 := by
  unfold gapTailSum
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hj_lo : i ≤ j := (Finset.mem_Ico.mp hj).1
  have hj_hi : j < k := (Finset.mem_Ico.mp hj).2
  have hmono_back : ∀ m : ℕ, i + m < k → δ (i + m) ≤ δ i := by
    intro m
    induction m with
    | zero => intro _; exact le_rfl
    | succ m ihm =>
      intro hm
      exact le_trans (hδ_anti (i + m) (by omega) (by omega)) (ihm (by omega))
  have hle : δ j ≤ δ i := by
    have := hmono_back (j - i) (by omega)
    rwa [show i + (j - i) = j by omega] at this
  exact le_antisymm (hzero ▸ hle) (hδ0 j)

/-- For `x > 1`, `multiJumpEnv k δ x` equals `multiJumpTail k k δ x`. -/
theorem multiJumpEnv_of_one_lt {k : ℕ} {δ : ℕ → ℝ} {x : ℝ} (hx : 1 < x) :
    multiJumpEnv k δ x = multiJumpTail k k δ x := by
  simp [multiJumpEnv, hx]

/-- Active branch decomposition for `multiJumpTail m k δ x` on `(1 + δ_m, ∞)`. -/
theorem multiJumpTail_active_branch : ∀ {m k : ℕ}, 1 ≤ m → m ≤ k →
    ∀ {δ : ℕ → ℝ} {x : ℝ}, 1 + δ m < x →
    ∃ i : ℕ, 1 ≤ i ∧ i ≤ m ∧
      multiJumpTail m k δ x = tailBoundSmooth i (x + gapTailSum k δ i / (i : ℝ)) ∧
      (i < m → 1 + δ i < x) ∧
      (1 < i → x ≤ 1 + δ (i - 1)) := by
  intro m
  induction m with
  | zero => intro _ hm; omega
  | succ m ih =>
    intro k _ hmk δ x hx
    cases m with
    | zero =>
      refine ⟨1, le_rfl, le_rfl, ?_, fun h ↦ by omega, fun h ↦ by omega⟩
      simp [multiJumpTail]
    | succ m =>
      by_cases hle : x ≤ 1 + δ (m + 1)
      · refine ⟨m + 2, by omega, le_rfl, ?_, fun h ↦ by omega, fun _ ↦ hle⟩
        simp [multiJumpTail, hle]
      · have hgt : 1 + δ (m + 1) < x := not_le.mp hle
        obtain ⟨i, hi1, him, heq, hlt, hhi⟩ := ih (k := k) (by omega) (by omega) hgt
        refine ⟨i, hi1, by omega, ?_, ?_, hhi⟩
        · simp [multiJumpTail, hle, heq]
        · intro hlt2
          rcases eq_or_lt_of_le him with rfl | hlt1
          · exact hgt
          · exact hlt hlt1

/-- Above the largest jump threshold `1 + δ_1`, `multiJumpEnv k δ y ≤ exp (-y)`. -/
theorem multiJumpEnv_le_exp_neg_of_gt {k : ℕ} (hk : 1 ≤ k) {δ : ℕ → ℝ}
    (hδ0 : ∀ j, 0 ≤ δ j) (hδ_anti : ∀ j, 1 ≤ j → j < k → δ (j + 1) ≤ δ j)
    {y : ℝ} (hy : 1 + δ 1 < y) :
    multiJumpEnv k δ y ≤ Real.exp (-y) := by
  have hy1 : 1 < y := by linarith [hδ0 1]
  rw [multiJumpEnv_of_one_lt hy1]
  have hmt : ∀ m : ℕ, 1 ≤ m → m ≤ k →
      multiJumpTail m k δ y = tailBoundSmooth 1 (y + gapTailSum k δ 1) := by
    intro m
    induction m with
    | zero => intro h; omega
    | succ m ihm =>
      intro _ hmk
      cases m with
      | zero => simp [multiJumpTail]
      | succ m =>
        have hδ_le1 : δ (m + 1) ≤ δ 1 := by
          have hback : ∀ d : ℕ, 1 + d < k → δ (1 + d) ≤ δ 1 := by
            intro d; induction d with
            | zero => intro _; exact le_rfl
            | succ d ihd =>
              intro hd
              exact le_trans (hδ_anti (1 + d) (by omega) (by omega)) (ihd (by omega))
          have := hback m (by omega)
          rwa [show 1 + m = m + 1 by omega] at this
        have hnot : ¬ y ≤ 1 + δ (m + 1) := not_le.mpr (by linarith)
        simp only [multiJumpTail, hnot, ↓reduceIte]
        exact ihm (by omega) (by omega)
  rw [hmt k hk le_rfl, tailBoundSmooth_one]
  exact Real.exp_le_exp.mpr (by linarith [gapTailSum_nonneg k hδ0 1])

/-- At any jump point `x = 1 + δ_m` (`1 ≤ m < k`), switching from `P^{m+1}(x + S_{m+1}/(m+1))`
to `P^m(x + S_m/m)` strictly decreases (or preserves) the value. -/
private lemma tailBoundSmooth_jump_le {m k : ℕ} (hm : 1 ≤ m) (hmk : m < k) {δ : ℕ → ℝ}
    (hδ0 : ∀ j, 0 ≤ δ j) :
    tailBoundSmooth m ((1 + δ m) + gapTailSum k δ m / (m : ℝ)) ≤
      tailBoundSmooth (m + 1) ((1 + δ m) + gapTailSum k δ (m + 1) / ((m + 1 : ℕ) : ℝ)) := by
  rw [tailBoundSmooth_eq_exp, tailBoundSmooth_eq_exp]
  apply Real.exp_le_exp.mpr
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hsm_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
  have hsm1_pos : 0 < Real.sqrt ((m + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hm1_pos
  have hsm_sq : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt (le_of_lt hm_pos)
  have hsm1_sq : Real.sqrt ((m + 1 : ℕ) : ℝ) ^ 2 = ((m + 1 : ℕ) : ℝ) :=
    Real.sq_sqrt (le_of_lt hm1_pos)
  set A : ℝ := 1 + ((m + 1 : ℕ) : ℝ) * δ m + gapTailSum k δ (m + 1)
  have hA_pos : 0 < A := by
    have h1 := hδ0 m
    have h2 := gapTailSum_nonneg k hδ0 (m + 1)
    dsimp [A]; positivity
  have hLHS : -Real.sqrt (m : ℝ) *
      (1 + δ m + gapTailSum k δ m / (m : ℝ) - ((m : ℝ) - 1) / (m : ℝ)) =
      -(A / Real.sqrt (m : ℝ)) := by
    rw [gapTailSum_succ k δ hmk]
    dsimp [A]
    push_cast
    field_simp [ne_of_gt hm_pos, ne_of_gt hsm_pos]
    rw [hsm_sq]; ring
  have hRHS : -Real.sqrt ((m + 1 : ℕ) : ℝ) *
      (1 + δ m + gapTailSum k δ (m + 1) / ((m + 1 : ℕ) : ℝ) -
        (((m + 1 : ℕ) : ℝ) - 1) / ((m + 1 : ℕ) : ℝ)) =
      -(A / Real.sqrt ((m + 1 : ℕ) : ℝ)) := by
    dsimp [A]
    have hsq' : Real.sqrt ((m : ℝ) + 1) ^ 2 = (m : ℝ) + 1 := Real.sq_sqrt (by positivity)
    push_cast
    field_simp [ne_of_gt (by positivity : (0 : ℝ) < (m : ℝ) + 1),
      ne_of_gt (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < (m : ℝ) + 1))]
    rw [hsq']; ring
  rw [hLHS, hRHS]
  have hsq_le : Real.sqrt (m : ℝ) ≤ Real.sqrt ((m + 1 : ℕ) : ℝ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ m)
  have hdiv := div_le_div_of_nonneg_left (le_of_lt hA_pos) hsm_pos hsq_le
  linarith

/-- For `1 ≤ m ≤ k`, `multiJumpTail m k δ` is antitone on `[1 + δ m, ∞)`, nonnegative, and `≤ 1`. -/
private lemma multiJumpTail_props : ∀ (m : ℕ) {k : ℕ} {δ : ℕ → ℝ},
    1 ≤ m → m ≤ k → (∀ j, 0 ≤ δ j) →
    (∀ j, 1 ≤ j → j < k → δ (j + 1) ≤ δ j) →
    AntitoneOn (multiJumpTail m k δ) (Set.Ici (1 + δ m)) ∧
    (∀ x ≥ 1 + δ m, 0 ≤ multiJumpTail m k δ x) ∧
    (∀ x ≥ 1 + δ m, multiJumpTail m k δ x ≤ 1) ∧
    (∀ x ≥ 1 + δ m, multiJumpTail m k δ x ≤
      tailBoundSmooth m ((1 + δ m) + gapTailSum k δ m / (m : ℝ))) := by
  intro m
  induction m with
  | zero => intro _ _ hm; omega
  | succ m ih =>
    intro k δ _ hmk hδ0 hδ_anti
    cases m with
    | zero =>
      simp only [multiJumpTail]
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro x _ y _ hxy; exact tailBoundSmooth_antitone 1 (by linarith)
      · intro x _; exact le_of_lt (Real.exp_pos _)
      · intro x hx
        exact tailBoundSmooth_le_one le_rfl (by linarith [hδ0 1, gapTailSum_nonneg k hδ0 1])
      · intro x hx
        simp only [Nat.zero_add, Nat.cast_one, div_one]
        exact tailBoundSmooth_antitone 1 (by linarith)
    | succ m =>
      have ⟨hanti_sub, hnn_sub, hle1_sub, htop_sub⟩ :=
        ih (k := k) (δ := δ) (by omega) (by omega) hδ0 hδ_anti
      have hδ_le : δ (m + 2) ≤ δ (m + 1) := hδ_anti (m + 1) (by omega) (by omega)
      have hjump := tailBoundSmooth_jump_le (m := m + 1) (k := k) (by omega) (by omega) hδ0
      have hanti : AntitoneOn (multiJumpTail (m + 2) k δ) (Set.Ici (1 + δ (m + 2))) := by
        intro x hx y hy hxy
        simp only [multiJumpTail]
        split_ifs with hy_le hx_le hx_le
        · exact tailBoundSmooth_antitone (m + 2) (by linarith)
        · exfalso; linarith
        · have hy_ge : 1 + δ (m + 1) ≤ y := le_of_lt (not_le.mp hy_le)
          have h1 := htop_sub y hy_ge
          have h2 : tailBoundSmooth (m + 2)
              ((1 + δ (m + 1)) + gapTailSum k δ (m + 2) / ((m + 2 : ℕ) : ℝ)) ≤
              tailBoundSmooth (m + 2) (x + gapTailSum k δ (m + 2) / ((m + 2 : ℕ) : ℝ)) :=
            tailBoundSmooth_antitone (m + 2) (by linarith)
          exact le_trans (le_trans h1 hjump) h2
        · exact hanti_sub (le_of_lt (not_le.mp hx_le)) (le_of_lt (not_le.mp hy_le)) hxy
      refine ⟨hanti, ?_, ?_, ?_⟩
      · intro x hx
        simp only [multiJumpTail]
        split_ifs with hle
        · exact le_of_lt (Real.exp_pos _)
        · exact hnn_sub x (le_of_lt (not_le.mp hle))
      · intro x hx
        simp only [multiJumpTail]
        split_ifs with hle
        · exact tailBoundSmooth_le_one (by omega)
            (by linarith [hδ0 (m + 2), gapTailSum_nonneg k hδ0 (m + 2),
              div_nonneg (gapTailSum_nonneg k hδ0 (m + 2)) (Nat.cast_nonneg (α := ℝ) (m + 2))])
        · exact hle1_sub x (le_of_lt (not_le.mp hle))
      · intro x hx
        have h1 := hanti le_rfl hx hx
        have hbase : multiJumpTail (m + 2) k δ (1 + δ (m + 2)) =
            tailBoundSmooth (m + 2)
              ((1 + δ (m + 2)) + gapTailSum k δ (m + 2) / ((m + 2 : ℕ) : ℝ)) := by
          simp [multiJumpTail, hδ_le]
        rwa [hbase] at h1

/-- `multiJumpEnv k δ` is antitone on `[1, ∞)`, nonnegative, and `≤ 1`. -/
theorem multiJumpEnv_props {k : ℕ} (hk : 1 ≤ k) {δ : ℕ → ℝ}
    (hδ0 : ∀ j, 0 ≤ δ j) (hδk : δ k = 0)
    (hδ_anti : ∀ j, 1 ≤ j → j < k → δ (j + 1) ≤ δ j) :
    AntitoneOn (multiJumpEnv k δ) (Set.Ici 1) ∧
    (∀ x ≥ 1, 0 ≤ multiJumpEnv k δ x) ∧
    (∀ x ≥ 1, multiJumpEnv k δ x ≤ 1) := by
  have ⟨hanti, hnn, hle1, _⟩ := multiJumpTail_props k hk le_rfl hδ0 hδ_anti
  rw [hδk, add_zero] at hanti hnn hle1
  refine ⟨?_, ?_, ?_⟩
  · intro x hx y hy hxy
    simp only [multiJumpEnv]
    split_ifs with hy1 hx1 hx1
    · exact hanti hx hy hxy
    · exact hle1 y hy
    · exfalso; linarith
    · exact le_rfl
  · intro x hx
    simp only [multiJumpEnv]
    split_ifs
    · exact hnn x hx
    · exact zero_le_one
  · intro x hx
    simp only [multiJumpEnv]
    split_ifs
    · exact hle1 x hx
    · exact le_rfl

private lemma gapTailSum_eq_add_succ {k : ℕ} {δ : ℕ → ℝ} (hδk : δ k = 0) {i : ℕ} (hi : i ≤ k) :
    gapTailSum k δ i = δ i + gapTailSum k δ (i + 1) := by
  rcases lt_or_eq_of_le hi with hlt | rfl
  · exact gapTailSum_succ k δ hlt
  · simp [gapTailSum, hδk]

/-- Integrability and recursive integral upper bound for `multiJumpTail m k δ` on `(1 + δ m, ∞)`:
bounded by `∫_{Ioi (1 + δ m)} P^1(x + δ m + S_{m+1} / m) e^{x/β} dx`. -/
private theorem multiJumpTail_integral_le : ∀ (m : ℕ) {k : ℕ} {δ : ℕ → ℝ} {β : ℝ},
    1 ≤ m → m ≤ k → (∀ j, 0 ≤ δ j) → δ k = 0 →
    (∀ j, 1 ≤ j → j < k → δ (j + 1) ≤ δ j) →
    1 < β → Real.exp 1 ≤ (2 * β - 1) / (β - 1) →
    IntegrableOn (fun x ↦ multiJumpTail m k δ x * Real.exp (x / β)) (Set.Ioi (1 + δ m)) ∧
    ∫ x in Set.Ioi (1 + δ m), multiJumpTail m k δ x * Real.exp (x / β) ≤
      ∫ x in Set.Ioi (1 + δ m),
        tailBoundSmooth 1 (x + δ m + gapTailSum k δ (m + 1) / (m : ℝ)) * Real.exp (x / β) := by
  intro m
  induction m with
  | zero => intro _ _ _ _ hm; omega
  | succ m ih =>
    intro k δ β _ hmk hδ0 hδk hδ_anti hβ hE
    cases m with
    | zero =>
      have hgt1 : gapTailSum k δ 1 = δ 1 + gapTailSum k δ 2 :=
        gapTailSum_eq_add_succ hδk hmk
      have heq : (fun x ↦ multiJumpTail 1 k δ x * Real.exp (x / β)) =
          fun x ↦ tailBoundSmooth 1 (x + δ 1 + gapTailSum k δ 2 / ((1 : ℕ) : ℝ)) *
            Real.exp (x / β) := by
        ext x
        simp only [multiJumpTail, Nat.cast_one, div_one, hgt1, add_assoc]
      rw [heq]
      refine ⟨?_, le_rfl⟩
      have heq' : (fun x ↦ tailBoundSmooth 1 (x + δ 1 + gapTailSum k δ 2 / ((1 : ℕ) : ℝ)) *
          Real.exp (x / β)) =
          fun x ↦ tailBoundSmooth 1 (x + (δ 1 + gapTailSum k δ 2)) * Real.exp (x / β) := by
        ext x; simp [add_assoc]
      rw [heq']
      exact tailBoundSmooth_integrableOn_Ioi le_rfl hβ _ _
    | succ m =>
      have ⟨hint_hi, hbound_hi⟩ := ih (k := k) (δ := δ) (β := β) (by omega) (by omega)
        hδ0 hδk hδ_anti hβ hE
      have hδ_le : δ (m + 2) ≤ δ (m + 1) := hδ_anti (m + 1) (by omega) (by omega)
      have hsplit_sum : gapTailSum k δ (m + 2) = δ (m + 2) + gapTailSum k δ (m + 3) :=
        gapTailSum_eq_add_succ hδk hmk
      have hunion : Set.Ioc (1 + δ (m + 2)) (1 + δ (m + 1)) ∪ Set.Ioi (1 + δ (m + 1)) =
          Set.Ioi (1 + δ (m + 2)) :=
        Set.Ioc_union_Ioi_eq_Ioi (by linarith)
      have hdisj : Disjoint (Set.Ioc (1 + δ (m + 2)) (1 + δ (m + 1)))
          (Set.Ioi (1 + δ (m + 1))) := by
        rw [Set.disjoint_left]
        intro x hx1 hx2
        linarith [hx1.2, show 1 + δ (m + 1) < x from hx2]
      have hlo_eq : ∀ x ∈ Set.Ioc (1 + δ (m + 2)) (1 + δ (m + 1)),
          multiJumpTail (m + 2) k δ x * Real.exp (x / β) =
          tailBoundSmooth (m + 2) (x + (δ (m + 2) + gapTailSum k δ (m + 3)) / ((m + 2 : ℕ) : ℝ)) *
            Real.exp (x / β) := by
        intro x hx
        simp only [multiJumpTail, hx.2, ↓reduceIte, hsplit_sum]
      have hhi_eq : ∀ x ∈ Set.Ioi (1 + δ (m + 1)),
          multiJumpTail (m + 2) k δ x * Real.exp (x / β) =
          multiJumpTail (m + 1) k δ x * Real.exp (x / β) := by
        intro x hx
        have hnot : ¬ x ≤ 1 + δ (m + 1) := not_le.mpr hx
        simp only [multiJumpTail, hnot, ↓reduceIte]
      have hint_lo : IntegrableOn (fun x ↦ multiJumpTail (m + 2) k δ x * Real.exp (x / β))
          (Set.Ioc (1 + δ (m + 2)) (1 + δ (m + 1))) :=
        IntegrableOn.congr_fun
          ((tailBoundSmooth_integrableOn_Ioi (by omega) hβ
            ((δ (m + 2) + gapTailSum k δ (m + 3)) / ((m + 2 : ℕ) : ℝ))
            (1 + δ (m + 2))).mono_set Set.Ioc_subset_Ioi_self)
          (fun x hx ↦ (hlo_eq x hx).symm) measurableSet_Ioc
      have hint_hi' : IntegrableOn (fun x ↦ multiJumpTail (m + 2) k δ x * Real.exp (x / β))
          (Set.Ioi (1 + δ (m + 1))) :=
        IntegrableOn.congr_fun hint_hi (fun x hx ↦ (hhi_eq x hx).symm) measurableSet_Ioi
      have hint_all : IntegrableOn (fun x ↦ multiJumpTail (m + 2) k δ x * Real.exp (x / β))
          (Set.Ioi (1 + δ (m + 2))) := by
        rw [← hunion]
        exact hint_lo.union hint_hi'
      refine ⟨hint_all, ?_⟩
      conv_lhs => rw [← hunion]
      rw [MeasureTheory.setIntegral_union hdisj measurableSet_Ioi hint_lo hint_hi',
        setIntegral_congr_fun measurableSet_Ioc hlo_eq,
        setIntegral_congr_fun measurableSet_Ioi hhi_eq]
      have hstep :
          (∫ x in Set.Ioc (1 + δ (m + 2)) (1 + δ (m + 1)),
            tailBoundSmooth (m + 2)
              (x + (δ (m + 2) + gapTailSum k δ (m + 3)) / ((m + 2 : ℕ) : ℝ)) *
              Real.exp (x / β)) +
          (∫ x in Set.Ioi (1 + δ (m + 1)), multiJumpTail (m + 1) k δ x * Real.exp (x / β)) ≤
          (∫ x in Set.Ioc (1 + δ (m + 2)) (1 + δ (m + 1)),
            tailBoundSmooth (m + 2)
              (x + (δ (m + 2) + gapTailSum k δ (m + 3)) / ((m + 2 : ℕ) : ℝ)) *
              Real.exp (x / β)) +
          (∫ x in Set.Ioi (1 + δ (m + 1)),
            tailBoundSmooth 1
              (x + δ (m + 1) + (δ (m + 2) + gapTailSum k δ (m + 3)) / ((m + 1 : ℕ) : ℝ)) *
              Real.exp (x / β)) := by
        rw [← hsplit_sum]
        exact add_le_add le_rfl hbound_hi
      have hclaim := claim_max_integral (i := m + 2) (by omega)
        (a := δ (m + 2)) (b := δ (m + 1)) (Δ := gapTailSum k δ (m + 3)) (β := β)
        (hδ0 (m + 2)) hδ_le (gapTailSum_nonneg k hδ0 (m + 3)) hβ hE
      have hsub : m + 2 - 1 = m + 1 := by omega
      rw [hsub] at hclaim
      exact le_trans hstep hclaim

/-- **Recursive multi-jump integral bound (`main.tex:619–628`)**: for any `k ≥ 1`, non-increasing
nonnegative thresholds `δ_1 ≥ δ_2 ≥ … ≥ δ_k = 0`, `1 < β`, and `exp 1 ≤ (2β - 1) / (β - 1)`,
the piecewise upper-envelope curve `multiJumpEnv k δ` satisfies
`∫_{Ioi 1} multiJumpEnv k δ x * e^{x / β} dx ≤ (β / (β - 1)) * e^{1 / β - 1}`. -/
theorem multiJumpEnv_integral_le {k : ℕ} (hk : 1 ≤ k) {δ : ℕ → ℝ} {β : ℝ}
    (hδ0 : ∀ j, 0 ≤ δ j) (hδk : δ k = 0)
    (hδ_anti : ∀ j, 1 ≤ j → j < k → δ (j + 1) ≤ δ j)
    (hβ : 1 < β) (hE : Real.exp 1 ≤ (2 * β - 1) / (β - 1)) :
    IntegrableOn (fun x ↦ multiJumpEnv k δ x * Real.exp (x / β)) (Set.Ioi 1) ∧
    ∫ x in Set.Ioi (1 : ℝ), multiJumpEnv k δ x * Real.exp (x / β) ≤
      (β / (β - 1)) * Real.exp (1 / β - 1) := by
  have ⟨hint, hle⟩ := multiJumpTail_integral_le k hk le_rfl hδ0 hδk hδ_anti hβ hE
  rw [hδk, add_zero] at hint hle
  have hgt_zero : gapTailSum k δ (k + 1) = 0 := by
    simp [gapTailSum]
  have heq_on : ∀ x ∈ Set.Ioi (1 : ℝ),
      multiJumpEnv k δ x * Real.exp (x / β) = multiJumpTail k k δ x * Real.exp (x / β) := by
    intro x hx
    simp only [multiJumpEnv, show (1 : ℝ) < x from hx, ↓reduceIte]
  refine ⟨IntegrableOn.congr_fun hint (fun x hx ↦ (heq_on x hx).symm) measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi heq_on]
  refine le_trans hle ?_
  have hrhs : (fun x ↦ tailBoundSmooth 1 (x + 0 + gapTailSum k δ (k + 1) / (k : ℝ)) *
      Real.exp (x / β)) = fun x ↦ tailBoundSmooth 1 x * Real.exp (x / β) := by
    ext x; simp [hgt_zero]
  rw [hrhs, integral_tailBoundSmooth_one hβ]

/-- `1 < betaGMSSC` (`2.043 > 1`). -/
theorem one_lt_betaGMSSC : 1 < betaGMSSC := by
  dsimp [betaGMSSC]; norm_num

/-- `0 < betaGMSSC` (`2.043 > 0`). -/
theorem betaGMSSC_pos : 0 < betaGMSSC := lt_trans zero_lt_one one_lt_betaGMSSC

/-- Exact numerical verification that `exp 1 ≤ (2 β - 1) / (β - 1)` for `β = 2.043`. -/
theorem exp_one_le_ratio_betaGMSSC :
    Real.exp 1 ≤ (2 * betaGMSSC - 1) / (betaGMSSC - 1) := by
  have h := Real.exp_one_lt_d9
  dsimp [betaGMSSC]
  linarith

/-- Exact numerical verification of the paper's `4.509` approximation ratio at `β = 2.043`:
`β e^{1 / β} (1 + e^{-1} / (β - 1)) ≤ 4.509` (`main.tex:648–649`). -/
theorem gmssc_ratio_le_4509 :
    betaGMSSC * Real.exp (1 / betaGMSSC) * (1 + Real.exp (-1) / (betaGMSSC - 1)) ≤
      4509 / 1000 := by
  have hexp_inv : Real.exp (1 / betaGMSSC) ≤ 16315 / 10000 := by
    have hx : (1 / betaGMSSC : ℝ) = 1000 / 2043 := by dsimp [betaGMSSC]; norm_num
    rw [hx]
    have hbd := Real.exp_bound' (x := (1000 / 2043 : ℝ)) (by norm_num) (by norm_num)
      (n := 8) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hbd
    norm_num at hbd
    linarith
  have hexp_neg1 : Real.exp (-1) ≤ 36788 / 100000 := by
    have h := Real.exp_one_gt_d9
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
    linarith
  have h1 : 1 + Real.exp (-1) / (betaGMSSC - 1) ≤ 1 + (36788 / 100000) / (betaGMSSC - 1) :=
    add_le_add le_rfl (div_le_div_of_nonneg_right hexp_neg1 (by dsimp [betaGMSSC]; norm_num))
  have hprod : betaGMSSC * Real.exp (1 / betaGMSSC) * (1 + Real.exp (-1) / (betaGMSSC - 1)) ≤
      (betaGMSSC * (16315 / 10000)) * (1 + (36788 / 100000) / (betaGMSSC - 1)) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hexp_inv (by dsimp [betaGMSSC]; norm_num)) h1
      (by dsimp [betaGMSSC]; positivity) (by dsimp [betaGMSSC]; norm_num)
  refine le_trans hprod ?_
  dsimp [betaGMSSC]
  norm_num

end Papers.arxiv_2605_10031
