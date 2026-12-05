module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Cugini, "Pathwise Random Hamiltonian
   Simulation", arXiv:2608.29756, https://arxiv.org/abs/2608.29756. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TauCeti.Analysis.SpecialFunctions.Gamma.Real

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.SpecialFunctions.Gamma.SectorialDigamma
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Basic

/-!
# Principal Lambert `W₀` Function and Real Stirling / Digamma Asymptotics

This file provides the analytic prerequisites for Appendix C (`main.tex:655-845`) of
*Pathwise Random Hamiltonian Simulation* (`arXiv:2608.29756`):

1. The principal branch `lambertW0 : ℝ → ℝ` of the Lambert `W` function on `[0, ∞)`, satisfying
   `W₀(x) e^{W₀(x)} = x` for `x ≥ 0`, with monotonicity, continuity, exact derivative
   `W₀'(x) = W₀(x) / (x (1 + W₀(x)))`, small-argument asymptotic `W₀(x) ~ x` as `x → 0⁺`,
   and large-argument asymptotic `W₀(x) ~ log x` as `x → ∞`.
2. Real-axis specializations of TauCeti's Stirling (`abs_log_norm_Gamma_sub_stirling_le`) and
   second-order digamma (`norm_digamma_sub_log_add_inv_two_mul_le_of_abs_arg_le`) bounds on
   `(0, ∞)`.

## Main definitions

- `Papers.arxiv_2608_29756.lambertW0`: principal Lambert `W₀` branch on `[0, ∞)` (extended by
  `0` for `x < 0`).

## Main results

- `Papers.arxiv_2608_29756.lambertW0_mul_exp`, `Papers.arxiv_2608_29756.lambertW0_eq_iff`:
  defining functional equation `W₀(x) e^{W₀(x)} = x`.
- `Papers.arxiv_2608_29756.hasDerivAt_lambertW0`: derivative of `W₀` on `(0, ∞)`.
- `Papers.arxiv_2608_29756.lambertW0_isEquivalent_id_atZero`,
  `Papers.arxiv_2608_29756.lambertW0_isEquivalent_log_atTop`: boundary asymptotics of `W₀`.
- `Papers.arxiv_2608_29756.abs_log_Gamma_sub_stirling_le_real`,
  `Papers.arxiv_2608_29756.abs_digamma_sub_log_add_inv_two_mul_le_real`: real-axis Stirling
  and second-order digamma bounds from `TauCeti`.
-/

namespace Papers.arxiv_2608_29756

open Asymptotics Filter Real Set
open scoped Topology

public section

/-! ### Principal Lambert `W₀` Branch on `[0, ∞)` -/

private lemma strictMonoOn_mul_exp : StrictMonoOn (fun w : ℝ ↦ w * Real.exp w) (Ici 0) := by
  intro a ha b hb hab
  have ha0 : 0 ≤ a := ha
  have hexp : Real.exp a < Real.exp b := Real.exp_lt_exp.mpr hab
  have h1 : a * Real.exp a ≤ a * Real.exp b :=
    mul_le_mul_of_nonneg_left (le_of_lt hexp) ha0
  have h2 : a * Real.exp b < b * Real.exp b :=
    mul_lt_mul_of_pos_right hab (Real.exp_pos b)
  exact lt_of_le_of_lt h1 h2

private lemma exists_lambertW0 {x : ℝ} (hx : 0 ≤ x) :
    ∃ w : ℝ, 0 ≤ w ∧ w * Real.exp w = x := by
  have hcont : ContinuousOn (fun w : ℝ ↦ w * Real.exp w) (Icc 0 x) :=
    (continuous_id.mul Real.continuous_exp).continuousOn
  have h0 : (0 : ℝ) * Real.exp 0 = 0 := by simp
  have hx_le : x ≤ x * Real.exp x := by
    have h1 : 1 ≤ Real.exp x := Real.one_le_exp hx
    nlinarith
  have hmem : x ∈ Icc ((0 : ℝ) * Real.exp 0) (x * Real.exp x) := ⟨by linarith, hx_le⟩
  obtain ⟨w, hwIcc, hw⟩ := intermediate_value_Icc hx hcont hmem
  exact ⟨w, hwIcc.1, hw⟩

/-- Principal branch `W₀(x)` of the Lambert `W` function on `[0, ∞)`, satisfying
`W₀(x) * exp (W₀(x)) = x` for all `x ≥ 0` (and returning `0` for `x < 0`). -/
noncomputable def lambertW0 (x : ℝ) : ℝ :=
  if hx : 0 ≤ x then Classical.choose (exists_lambertW0 hx) else 0

/-- For `x ≥ 0`, `0 ≤ W₀(x)`. -/
theorem lambertW0_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ lambertW0 x := by
  simp only [lambertW0, hx, ↓reduceDIte]
  exact (Classical.choose_spec (exists_lambertW0 hx)).1

/-- Defining equation `W₀(x) * exp (W₀(x)) = x` for `x ≥ 0`. -/
theorem lambertW0_mul_exp {x : ℝ} (hx : 0 ≤ x) :
    lambertW0 x * Real.exp (lambertW0 x) = x := by
  simp only [lambertW0, hx, ↓reduceDIte]
  exact (Classical.choose_spec (exists_lambertW0 hx)).2

/-- Uniqueness characterization: for `x ≥ 0` and `w ≥ 0`, `W₀(x) = w ↔ w * exp w = x`. -/
theorem lambertW0_eq_iff {x w : ℝ} (hx : 0 ≤ x) (hw : 0 ≤ w) :
    lambertW0 x = w ↔ w * Real.exp w = x := by
  constructor
  · rintro rfl; exact lambertW0_mul_exp hx
  · intro heq
    exact strictMonoOn_mul_exp.injOn (lambertW0_nonneg hx) hw
      ((lambertW0_mul_exp hx).trans heq.symm)

/-- Left inverse property: `W₀(w * exp w) = w` for `w ≥ 0`. -/
theorem lambertW0_mul_exp_self {w : ℝ} (hw : 0 ≤ w) :
    lambertW0 (w * Real.exp w) = w :=
  (lambertW0_eq_iff (mul_nonneg hw (le_of_lt (Real.exp_pos w))) hw).mpr rfl

/-- `W₀(0) = 0`. -/
theorem lambertW0_zero : lambertW0 0 = 0 :=
  (lambertW0_eq_iff le_rfl le_rfl).mpr (by simp)

/-- For `x > 0`, `W₀(x) > 0`. -/
theorem lambertW0_pos {x : ℝ} (hx : 0 < x) : 0 < lambertW0 x := by
  have hnn := lambertW0_nonneg (le_of_lt hx)
  rcases eq_or_lt_of_le hnn with h0 | hpos
  · have hmul := lambertW0_mul_exp (le_of_lt hx)
    rw [← h0, zero_mul] at hmul
    linarith
  · exact hpos

/-- For `x ≥ 0`, `W₀(x) ≤ x`. -/
theorem lambertW0_le_self {x : ℝ} (hx : 0 ≤ x) : lambertW0 x ≤ x := by
  have hnn := lambertW0_nonneg hx
  have h1 : 1 ≤ Real.exp (lambertW0 x) := Real.one_le_exp hnn
  have hmul := lambertW0_mul_exp hx
  nlinarith

/-- Logarithmic identity `W₀(x) + log (W₀(x)) = log x` for `x > 0`. -/
theorem lambertW0_add_log {x : ℝ} (hx : 0 < x) :
    lambertW0 x + Real.log (lambertW0 x) = Real.log x := by
  have hw := lambertW0_pos hx
  have hmul := lambertW0_mul_exp (le_of_lt hx)
  have hlog := congrArg Real.log hmul
  rw [Real.log_mul (ne_of_gt hw) (ne_of_gt (Real.exp_pos _)), Real.log_exp] at hlog
  linarith

/-- `W₀` is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_lambertW0 : StrictMonoOn lambertW0 (Ici 0) := by
  intro a ha b hb hab
  by_contra hle
  push Not at hle
  have hmul := strictMonoOn_mul_exp.monotoneOn (lambertW0_nonneg hb) (lambertW0_nonneg ha) hle
  rw [lambertW0_mul_exp hb, lambertW0_mul_exp ha] at hmul
  linarith

/-- `W₀` is continuous on `[0, ∞)`. -/
theorem continuousOn_lambertW0 : ContinuousOn lambertW0 (Ici 0) := by
  let f : Ici (0 : ℝ) → Ici (0 : ℝ) :=
    fun w ↦ ⟨w.1 * Real.exp w.1, mul_nonneg w.2 (le_of_lt (Real.exp_pos w.1))⟩
  have hf_strict : StrictMono f := fun a b hab ↦
    strictMonoOn_mul_exp a.2 b.2 hab
  have hf_surj : Function.Surjective f := by
    rintro ⟨x, hx⟩
    exact ⟨⟨lambertW0 x, lambertW0_nonneg hx⟩, Subtype.ext (lambertW0_mul_exp hx)⟩
  let e : Ici (0 : ℝ) ≃o Ici (0 : ℝ) := StrictMono.orderIsoOfSurjective f hf_strict hf_surj
  have he_symm : ∀ x : Ici (0 : ℝ), (e.symm x).1 = lambertW0 x.1 := by
    intro x
    have h1 : f (e.symm x) = x := e.apply_symm_apply x
    have h2 : (e.symm x).1 * Real.exp (e.symm x).1 = x.1 := congrArg Subtype.val h1
    exact ((lambertW0_eq_iff x.2 (e.symm x).2).mpr h2).symm
  have hcont_sub : Continuous (fun x : Ici (0 : ℝ) ↦ lambertW0 x.1) := by
    have h := (continuous_subtype_val.comp e.symm.toHomeomorph.continuous)
    exact h.congr he_symm
  exact continuousOn_iff_continuous_domRestrict.mpr hcont_sub

/-- `W₀` is continuous at every `x > 0`. -/
theorem continuousAt_lambertW0 {x : ℝ} (hx : 0 < x) : ContinuousAt lambertW0 x :=
  continuousOn_lambertW0.continuousAt (Ici_mem_nhds hx)

/-- Exact derivative of `W₀` on `(0, ∞)`:
`W₀'(x) = W₀(x) / (x * (1 + W₀(x)))`. -/
theorem hasDerivAt_lambertW0 {x : ℝ} (hx : 0 < x) :
    HasDerivAt lambertW0 (lambertW0 x / (x * (1 + lambertW0 x))) x := by
  set w := lambertW0 x
  have hw_pos : 0 < w := lambertW0_pos hx
  have hmul : w * Real.exp w = x := lambertW0_mul_exp (le_of_lt hx)
  have hf_deriv : HasDerivAt (fun t : ℝ ↦ t * Real.exp t) ((1 + w) * Real.exp w) w := by
    have h := (hasDerivAt_id w).mul (Real.hasDerivAt_exp w)
    have heq : (id * Real.exp : ℝ → ℝ) = fun t ↦ t * Real.exp t := rfl
    rw [heq] at h
    convert h using 1
    simp only [id_eq]
    ring
  have hf'_ne : (1 + w) * Real.exp w ≠ 0 := by positivity
  have hinv_eq : ∀ᶠ y in 𝓝 x, (fun t : ℝ ↦ t * Real.exp t) (lambertW0 y) = y := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact lambertW0_mul_exp (le_of_lt hy)
  have hderiv := hf_deriv.of_local_left_inverse (continuousAt_lambertW0 hx) hf'_ne hinv_eq
  have hval : ((1 + w) * Real.exp w)⁻¹ = w / (x * (1 + w)) := by
    rw [← hmul]
    have h1 : 1 + w ≠ 0 := by positivity
    have h2 : Real.exp w ≠ 0 := ne_of_gt (Real.exp_pos w)
    have h3 : w ≠ 0 := ne_of_gt hw_pos
    field_simp
  rwa [hval] at hderiv

/-- `W₀(x) → ∞` as `x → ∞`. -/
theorem tendsto_lambertW0_atTop : Tendsto lambertW0 atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  let B := max b 0
  refine ⟨B * Real.exp B, fun x hx ↦ ?_⟩
  have hB : 0 ≤ B := le_max_right b 0
  have hBx : 0 ≤ B * Real.exp B := mul_nonneg hB (le_of_lt (Real.exp_pos B))
  have hle : lambertW0 (B * Real.exp B) ≤ lambertW0 x :=
    strictMonoOn_lambertW0.monotoneOn hBx (le_trans hBx hx) hx
  rw [lambertW0_mul_exp_self hB] at hle
  exact le_trans (le_max_left b 0) hle

/-- Small-argument asymptotic `W₀(x) ~ x` as `x → 0⁺` (`main.tex:817`). -/
theorem lambertW0_isEquivalent_id_atZero : lambertW0 ~[𝓝[>] (0 : ℝ)] id := by
  rw [isEquivalent_iff_tendsto_one]
  · have hcont0 : Tendsto lambertW0 (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h : Tendsto lambertW0 (𝓝[≥] (0 : ℝ)) (𝓝 (lambertW0 0)) :=
        continuousOn_lambertW0.continuousWithinAt (show (0 : ℝ) ∈ Ici 0 from le_rfl)
      rw [lambertW0_zero] at h
      exact h.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
    have hneg0 : Tendsto (fun x : ℝ ↦ -lambertW0 x) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using hcont0.neg
    have hexp : Tendsto (fun x : ℝ ↦ Real.exp (-lambertW0 x)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      have h := (Real.continuous_exp.tendsto 0).comp hneg0
      simp only [Real.exp_zero] at h
      exact h
    refine hexp.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx_pos : 0 < x := hx
    have hmul := lambertW0_mul_exp (le_of_lt hx_pos)
    have hexp_ne : Real.exp (lambertW0 x) ≠ 0 := ne_of_gt (Real.exp_pos _)
    have hw_ne : lambertW0 x ≠ 0 := ne_of_gt (lambertW0_pos hx_pos)
    change Real.exp (-lambertW0 x) = lambertW0 x / x
    rw [Real.exp_neg, eq_div_iff (ne_of_gt hx_pos), inv_mul_eq_iff_eq_mul₀ hexp_ne,
      mul_comm, hmul]
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact ne_of_gt hx

/-- Large-argument asymptotic `W₀(x) ~ log x` as `x → ∞`. -/
theorem lambertW0_isEquivalent_log_atTop : lambertW0 ~[atTop] Real.log := by
  rw [isEquivalent_iff_tendsto_one]
  · have hlogw_div : Tendsto (fun x : ℝ ↦ Real.log (lambertW0 x) / lambertW0 x) atTop (𝓝 0) := by
      have h0 := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
      have h1 : Tendsto (fun w : ℝ ↦ Real.log w / w) atTop (𝓝 0) :=
        h0.congr fun w ↦ by simp
      exact h1.comp tendsto_lambertW0_atTop
    have hlim : Tendsto (fun x : ℝ ↦ (1 + Real.log (lambertW0 x) / lambertW0 x)⁻¹) atTop (𝓝 1) := by
      have h := (tendsto_const_nhds.add hlogw_div).inv₀ (by norm_num : (1 : ℝ) + 0 ≠ 0)
      simpa using h
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have hx0 : 0 < x := lt_trans zero_lt_one hx
    have hw0 : 0 < lambertW0 x := lambertW0_pos hx0
    have hadd := lambertW0_add_log hx0
    change (1 + Real.log (lambertW0 x) / lambertW0 x)⁻¹ = lambertW0 x / Real.log x
    rw [← hadd]
    have hne1 : lambertW0 x ≠ 0 := ne_of_gt hw0
    have hne2 : lambertW0 x + Real.log (lambertW0 x) ≠ 0 := by
      rw [hadd]; exact ne_of_gt (Real.log_pos hx)
    field_simp
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    exact ne_of_gt (Real.log_pos hx)

/-- Positivity of the constant `W₀(1/e)` appearing in `main.tex:770, 810, 839`. -/
theorem lambertW0_inv_exp_pos : 0 < lambertW0 (Real.exp (-1)) :=
  lambertW0_pos (Real.exp_pos _)

/-- `W₀(1/e) < 1`. -/
theorem lambertW0_inv_exp_lt_one : lambertW0 (Real.exp (-1)) < 1 := by
  have h1 : Real.exp (-1) < 1 * Real.exp 1 := by
    rw [one_mul]; exact Real.exp_lt_exp.mpr (by norm_num)
  have hlt := strictMonoOn_lambertW0 (le_of_lt (Real.exp_pos _))
    (mul_nonneg zero_le_one (le_of_lt (Real.exp_pos 1))) h1
  rwa [lambertW0_mul_exp_self zero_le_one] at hlt

/-! ### Real-Axis Stirling and Second-Order Digamma Bounds (from `TauCeti`) -/

/-- Real-axis Stirling bound from `TauCeti.abs_log_norm_Gamma_sub_stirling_le`: for `x > 0`,
`|log (Γ x) - ((x - 1/2) log x - x + log (2π) / 2)| ≤ 2 / x`. -/
theorem abs_log_Gamma_sub_stirling_le_real {x : ℝ} (hx : 0 < x) :
    |Real.log (Real.Gamma x) -
      ((x - 1 / 2) * Real.log x - x + Real.log (2 * Real.pi) / 2)| ≤ 2 / x := by
  have hδ : (0 : ℝ) < Real.pi / 2 := Real.pi_div_two_pos
  have hδπ : Real.pi / 2 < Real.pi := by linarith [Real.pi_pos]
  have hs0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hx)
  have harg : (x : ℂ).arg = 0 := Complex.arg_ofReal_of_nonneg (le_of_lt hx)
  have hs : |(x : ℂ).arg| ≤ Real.pi - Real.pi / 2 := by
    rw [harg, abs_zero]; linarith [Real.pi_pos]
  have h := TauCeti.abs_log_norm_Gamma_sub_stirling_le hδ hδπ hs hs0
  have hG : ‖Complex.Gamma (x : ℂ)‖ = Real.Gamma x := by
    rw [Complex.Gamma_ofReal, Complex.norm_real,
      Real.norm_of_nonneg (le_of_lt (Real.Gamma_pos_of_pos hx))]
  have hnorm : ‖(x : ℂ)‖ = x := by
    rw [Complex.norm_real, Real.norm_of_nonneg (le_of_lt hx)]
  have hcos : Real.cos (Real.pi / 2) = 0 := Real.cos_pi_div_two
  rw [hG, hnorm, harg, hcos] at h
  simpa using h

/-- Real-axis second-order digamma bound from
`Complex.norm_digamma_sub_log_add_inv_two_mul_le_of_abs_arg_le`: for `x > 0`,
`|ψ(x) - log x + 1 / (2 x)| ≤ 2 / x²`. -/
theorem abs_digamma_sub_log_add_inv_two_mul_le_real {x : ℝ} (hx : 0 < x) :
    |Real.digamma x - Real.log x + (2 * x)⁻¹| ≤ 2 / x ^ 2 := by
  have hδ : (0 : ℝ) < Real.pi / 2 := Real.pi_div_two_pos
  have hδπ : Real.pi / 2 < Real.pi := by linarith [Real.pi_pos]
  have harg : (x : ℂ).arg = 0 := Complex.arg_ofReal_of_nonneg (le_of_lt hx)
  have hs : |(x : ℂ).arg| ≤ Real.pi - Real.pi / 2 := by
    rw [harg, abs_zero]; linarith [Real.pi_pos]
  have h := Complex.norm_digamma_sub_log_add_inv_two_mul_le_of_abs_arg_le (s := (x : ℂ)) hδ hδπ hs
  have hnorm : ‖(x : ℂ)‖ = x := by
    rw [Complex.norm_real, Real.norm_of_nonneg (le_of_lt hx)]
  have hcos : Real.cos (Real.pi / 2) = 0 := Real.cos_pi_div_two
  have hdig : Complex.digamma (x : ℂ) = (Real.digamma x : ℂ) := Complex.digamma_ofReal
  have hlog : Complex.log (x : ℂ) = (Real.log x : ℂ) := (Complex.ofReal_log (le_of_lt hx)).symm
  have hLHS : ‖Complex.digamma (x : ℂ) - Complex.log (x : ℂ) + (2 * (x : ℂ))⁻¹‖ =
      |Real.digamma x - Real.log x + (2 * x)⁻¹| := by
    rw [hdig, hlog, show (2 * (x : ℂ))⁻¹ = (((2 * x)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_sub, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs]
  rw [hLHS, hnorm, hcos] at h
  simpa using h

end

end Papers.arxiv_2608_29756
