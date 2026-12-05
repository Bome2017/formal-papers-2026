module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shauvik Biswas, "Can wormholes have
   vanishing Love numbers?", arXiv:2605.03025 (v2), https://arxiv.org/abs/2605.03025v2, DOI:
   https://doi.org/10.1103/z8hm-fvx3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2605_03025.ScalarWaveEquation

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Papers.arxiv_2605_03025.DadhichWormhole

/-!
# Static Scalar `l = 2` Modes, Throat Regularity, and Love Asymptotics

Formalizes the second part of Appendix B (`\label{app-B}`, `main.tex:454–465`) of Shauvik Biswas,
*"Can wormholes have vanishing Love numbers?"*, `arXiv:2605.03025v2`:

- Second independent `l = 2` static scalar mode `scalarQ2Mode`, radial ODE
  `scalarOpOs_scalarQ2Mode`, throat divergence, and `O(r⁻³)` decay (`scalarQ2Mode_isBigO_inv_cube`).
- Exact `O(p)` particular integral `exactScalarSol` (`scalarInnerGs`, `exactScalarOuterF`), throat
  finiteness and proper-distance derivative boundedness when `c₂ = 0`, coordinate-derivative
  regularity iff `A = 0 ∧ c₂ = 0`, vanishing scalar Love number under coordinate regularity
  (`vanishing_scalar_love_of_coord_regular`), and the un-cancellable `-(1 / 8) (log x) / x³`
  asymptotic tail when `A ≠ 0` (`no_laurent_cancel_exactScalarSol`).

All theorems are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2605_03025

open Asymptotics Filter MeasureTheory Set
open scoped ContDiff Topology

/-! ### 1. Exact Static `l = 2` Scalar Modes and Helpers -/

private lemma c2_hasDeriv {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 2 f x) :
    (∀ᶠ t in 𝓝 x, HasDerivAt f (deriv f t) t) ∧
      HasDerivAt (deriv f) (deriv (deriv f) x) x :=
  ⟨((hf.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).eventually (by simp)).mono fun _t ht ↦
      (ht.differentiableAt (by norm_num)).hasDerivAt,
    ((hf.derivWithin (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiableAt
      (by norm_num)).hasDerivAt⟩

private lemma hasDeriv2_of_nhds {f f' : ℝ → ℝ} {f'' x : ℝ}
    (h1 : ∀ᶠ t in 𝓝 x, HasDerivAt f (f' t) t) (h2 : HasDerivAt f' f'' x) :
    (∀ᶠ t in 𝓝 x, HasDerivAt f (deriv f t) t) ∧ HasDerivAt (deriv f) (deriv (deriv f) x) x :=
  ⟨h1.mono fun _ ht ↦ ht.differentiableAt.hasDerivAt,
    (h2.congr_of_eventuallyEq (h1.mono fun _ ht ↦ ht.deriv)).differentiableAt.hasDerivAt⟩


private lemma one_lt_log_of_four_le {x : ℝ} (hx : 4 ≤ x) : 1 < Real.log x := by
  rw [← Real.log_exp 1]
  exact Real.log_lt_log (Real.exp_pos 1)
    (lt_of_lt_of_le (lt_trans Real.exp_one_lt_d9 (by norm_num)) hx)

private lemma hasDerivAt_const_div_pow (c : ℝ) (n : ℕ) {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ c / x ^ (n + 1)) (-((n + 1 : ℕ) : ℝ) * c / t ^ (n + 2)) t := by
  refine (((hasDerivAt_pow (n + 1) t).inv (pow_ne_zero _ ht)).const_mul c).congr_of_eventuallyEq
    (Eventually.of_forall fun x ↦ by simp [div_eq_mul_inv]) |>.congr_deriv ?_
  simp only [Nat.add_one_sub_one]; field_simp [ht]
  rw [mul_assoc, ← pow_add, ← pow_mul]; ring

private lemma tendsto_const_div_pow_zero (c : ℝ) {n : ℕ} (hn : n ≠ 0) :
    Tendsto (fun t : ℝ ↦ c / t ^ n) atTop (𝓝 0) := by
  simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop hn)).const_mul c

private lemma tendsto_log_div_pow_zero {n : ℕ} (hn : 0 < n) :
    Tendsto (fun t : ℝ ↦ Real.log t / t ^ n) atTop (𝓝 0) := by
  refine (isLittleO_log_rpow_atTop (by positivity : (0 : ℝ) < n)).tendsto_div_nhds_zero.congr'
    ((eventually_gt_atTop (0 : ℝ)).mono fun t _ ↦ ?_)
  dsimp only; rw [Real.rpow_natCast]

private lemma tendsto_nhdsGT_continuousAt {f : ℝ → ℝ} {a L : ℝ}
    (hf : ContinuousAt f a) (hL : f a = L) : Tendsto f (𝓝[>] a) (𝓝 L) :=
  hL ▸ hf.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi a))


private lemma scalarOpOs_add_deriv {M : ℝ} {l : ℕ} {χ₁ χ₂ : ℝ → ℝ} {r : ℝ}
    (h1a : ∀ᶠ t in 𝓝 r, HasDerivAt χ₁ (deriv χ₁ t) t)
    (h1b : HasDerivAt (deriv χ₁) (deriv (deriv χ₁) r) r)
    (h2a : ∀ᶠ t in 𝓝 r, HasDerivAt χ₂ (deriv χ₂ t) t)
    (h2b : HasDerivAt (deriv χ₂) (deriv (deriv χ₂) r) r) :
    scalarOpOs M l (fun u ↦ χ₁ u + χ₂ u) r = scalarOpOs M l χ₁ r + scalarOpOs M l χ₂ r := by
  have hd1 : deriv (fun u ↦ χ₁ u + χ₂ u) =ᶠ[𝓝 r] fun u ↦ deriv χ₁ u + deriv χ₂ u :=
    (h1a.and h2a).mono fun _ hu ↦ (hu.1.fun_add hu.2).deriv
  rw [scalarOpOs_def, scalarOpOs_def, scalarOpOs_def, hd1.deriv_eq, (h1b.fun_add h2b).deriv,
    hd1.self_of_nhds]; ring

private lemma scalarOpOs_const_mul_deriv {M c : ℝ} {l : ℕ} {χ : ℝ → ℝ} {r : ℝ}
    (ha : ∀ᶠ t in 𝓝 r, HasDerivAt χ (deriv χ t) t)
    (hb : HasDerivAt (deriv χ) (deriv (deriv χ) r) r) :
    scalarOpOs M l (fun u ↦ c * χ u) r = c * scalarOpOs M l χ r := by
  have hd1 : deriv (fun u ↦ c * χ u) =ᶠ[𝓝 r] fun u ↦ c * deriv χ u :=
    ha.mono fun _ hu ↦ (hu.const_mul c).deriv
  rw [scalarOpOs_def, scalarOpOs_def, hd1.deriv_eq, (hb.const_mul c).deriv, hd1.self_of_nhds]; ring


/-- Second independent `l = 2` static scalar mode `scalarQ2Mode` (`\label{l=2-NLO-scalar}`,
`main.tex:455–457`). -/
def scalarQ2Mode (M r : ℝ) : ℝ :=
  (3 / 2) * (1 - r / M) +
    ((2 * M ^ 2 - 6 * M * r + 3 * r ^ 2) / (4 * M ^ 2)) * Real.log (r / (r - 2 * M))

theorem scalarQ2Mode_def (M r : ℝ) :
    scalarQ2Mode M r = (3 / 2) * (1 - r / M) +
      ((2 * M ^ 2 - 6 * M * r + 3 * r ^ 2) / (4 * M ^ 2)) * Real.log (r / (r - 2 * M)) := by rfl

private lemma hasDerivAt_log_div_sub (M : ℝ) {r : ℝ} (hr0 : 0 < r) (hrm : 0 < r - 2 * M) :
    HasDerivAt (fun t ↦ Real.log (t / (t - 2 * M))) (-(2 * M) / (r * (r - 2 * M))) r := by
  have hdiv : HasDerivAt (fun t ↦ t / (t - 2 * M)) (-(2 * M) / (r - 2 * M) ^ 2) r :=
    ((hasDerivAt_id' r).fun_div ((hasDerivAt_id' r).sub_const (2 * M)) hrm.ne').congr_deriv
      (by field_simp [hrm.ne']; ring)
  refine (hdiv.log (div_pos hr0 hrm).ne').congr_deriv ?_; field_simp [hr0.ne', hrm.ne']

private lemma hasDerivAt_scalarQ2Mode {M r : ℝ} (hM : 0 < M) (hr : 2 * M < r) :
    HasDerivAt (scalarQ2Mode M)
      (-3 / (2 * M) + (3 * (r - M) / (2 * M ^ 2)) * Real.log (r / (r - 2 * M)) -
        (2 * M ^ 2 - 6 * M * r + 3 * r ^ 2) / (2 * M * r * (r - 2 * M))) r := by
  rw [show scalarQ2Mode M = fun t ↦ (3 / 2) * (1 - t / M) +
      ((2 * M ^ 2 - 6 * M * t + 3 * t ^ 2) / (4 * M ^ 2)) * Real.log (t / (t - 2 * M)) from
    funext (scalarQ2Mode_def M)]
  have h1 : HasDerivAt (fun t ↦ (3 / 2 : ℝ) * (1 - t / M)) (-(3 / (2 * M))) r :=
    (((hasDerivAt_id' r).div_const M).const_sub 1 |>.const_mul (3 / 2 : ℝ)).congr_deriv (by ring)
  have h2 : HasDerivAt (fun t ↦ (2 * M ^ 2 - 6 * M * t + 3 * t ^ 2) / (4 * M ^ 2))
      (3 * (r - M) / (2 * M ^ 2)) r := by
    have ha := ((hasDerivAt_const r (2 * M ^ 2)).fun_sub
      ((hasDerivAt_id' r).const_mul (6 * M))).fun_add ((hasDerivAt_pow 2 r).const_mul 3)
    refine (ha.div_const (4 * M ^ 2)).congr_deriv ?_; field_simp [hM.ne']; ring
  have hr0 : 0 < r := by linarith
  have hrm : 0 < r - 2 * M := by linarith
  refine (h1.fun_add (h2.fun_mul (hasDerivAt_log_div_sub M hr0 hrm))).congr_deriv ?_
  field_simp [hM.ne', hr0.ne', hrm.ne']; ring

private lemma hasDerivAt_deriv_scalarQ2Mode {M r : ℝ} (hM : 0 < M) (hr : 2 * M < r) :
    HasDerivAt (deriv (scalarQ2Mode M))
      (3 / (2 * M ^ 2) * Real.log (r / (r - 2 * M)) +
        (3 * (r - M) / (2 * M ^ 2)) * (-(2 * M) / (r * (r - 2 * M))) -
        ((-6 * M + 6 * r) * (2 * M * r * (r - 2 * M)) -
          (2 * M ^ 2 - 6 * M * r + 3 * r ^ 2) * (4 * M * r - 4 * M ^ 2)) /
          (2 * M * r * (r - 2 * M)) ^ 2) r := by
  have hr0 : 0 < r := by linarith
  have hrm : 0 < r - 2 * M := by linarith
  have hev : deriv (scalarQ2Mode M) =ᶠ[𝓝 r] fun t ↦
      -3 / (2 * M) + (3 * (t - M) / (2 * M ^ 2)) * Real.log (t / (t - 2 * M)) -
        (2 * M ^ 2 - 6 * M * t + 3 * t ^ 2) / (2 * M * t * (t - 2 * M)) :=
    eventually_of_mem (Ioi_mem_nhds hr) fun t ht ↦ (hasDerivAt_scalarQ2Mode hM ht).deriv
  have h1 : HasDerivAt (fun t ↦ -3 / (2 * M) + (3 * (t - M) / (2 * M ^ 2)) *
      Real.log (t / (t - 2 * M)))
      (3 / (2 * M ^ 2) * Real.log (r / (r - 2 * M)) +
        (3 * (r - M) / (2 * M ^ 2)) * (-(2 * M) / (r * (r - 2 * M)))) r :=
    ((hasDerivAt_const r (-3 / (2 * M))).fun_add ((((hasDerivAt_id' r).sub_const M).const_mul 3
      |>.div_const (2 * M ^ 2)).fun_mul (hasDerivAt_log_div_sub M hr0 hrm))).congr_deriv (by ring)
  have hn : HasDerivAt (fun t ↦ 2 * M ^ 2 - 6 * M * t + 3 * t ^ 2) (-6 * M + 6 * r) r := by
    convert ((hasDerivAt_const r (2 * M ^ 2)).fun_sub
      ((hasDerivAt_id' r).const_mul (6 * M))).fun_add ((hasDerivAt_pow 2 r).const_mul 3) using 1
    ring
  have hd : HasDerivAt (fun t ↦ 2 * M * t * (t - 2 * M)) (4 * M * r - 4 * M ^ 2) r :=
    (((hasDerivAt_id' r).const_mul (2 * M)).fun_mul
      ((hasDerivAt_id' r).sub_const (2 * M))).congr_deriv (by ring)
  exact (h1.fun_sub (hn.fun_div hd
    (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hM.ne') hr0.ne')
      hrm.ne'))).congr_of_eventuallyEq hev

/-- `scalarQ2Mode M` lies in the kernel of `scalarOpOs M 2` for `2 * M < r`. -/
theorem scalarOpOs_scalarQ2Mode {M r : ℝ} (hM : 0 < M) (hr : 2 * M < r) :
    scalarOpOs M 2 (scalarQ2Mode M) r = 0 := by
  rw [scalarOpOs_def, (hasDerivAt_deriv_scalarQ2Mode hM hr).deriv,
    (hasDerivAt_scalarQ2Mode hM hr).deriv, scalarQ2Mode_def]
  field_simp [hM.ne', (by linarith : 0 < r).ne', (by linarith : 0 < r - 2 * M).ne']; ring

/-- `scalarQ2Mode M r` diverges to `+∞` (`atTop`) as `r → (2 * M)+` (since `log(r/(r - 2M)) → +∞`
with positive leading coefficient `1 / 2`). -/
theorem tendsto_scalarQ2Mode_atTop {M : ℝ} (hM : 0 < M) :
    Tendsto (scalarQ2Mode M) (𝓝[>] (2 * M)) atTop := by
  have h2M : 0 < 2 * M := by positivity
  have hinv : Tendsto (fun r ↦ (1 - 2 * M / r)) (𝓝[>] (2 * M)) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_nhdsGT_continuousAt (by fun_prop (disch := exact h2M.ne'))
        (by field_simp [h2M.ne']; ring),
      eventually_of_mem self_mem_nhdsWithin fun r hr ↦ by
        rw [mem_Ioi, sub_pos, div_lt_one (by linarith [mem_Ioi.mp hr])]; exact hr⟩
  have hlog : Tendsto (fun r ↦ Real.log (r / (r - 2 * M))) (𝓝[>] (2 * M)) atTop :=
    (tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp hinv)).congr'
      (eventually_of_mem self_mem_nhdsWithin fun r hr ↦ by
        have hr0 : 0 < r := by linarith [mem_Ioi.mp hr]
        have hrm : 0 < r - 2 * M := sub_pos.mpr hr
        dsimp only [Function.comp_def]
        rw [show 1 - 2 * M / r = (r / (r - 2 * M))⁻¹ by field_simp [hr0.ne', hrm.ne'],
          Real.log_inv, neg_neg])
  have hcoef : Tendsto (fun r ↦ (2 * M ^ 2 - 6 * M * r + 3 * r ^ 2) / (4 * M ^ 2))
      (𝓝[>] (2 * M)) (𝓝 (1 / 2 : ℝ)) :=
    tendsto_nhdsGT_continuousAt (by fun_prop) (by field_simp [hM.ne']; ring)
  have hlin : Tendsto (fun r ↦ (3 / 2 : ℝ) * (1 - r / M)) (𝓝[>] (2 * M)) (𝓝 (-3 / 2 : ℝ)) :=
    tendsto_nhdsGT_continuousAt (by fun_prop) (by field_simp [hM.ne']; ring)
  exact (hlin.add_atTop (Tendsto.pos_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2) hcoef hlog)).congr'
    (Eventually.of_forall fun r ↦ (scalarQ2Mode_def M r).symm)

private lemma tendsto_sub_mul_deriv_scalarQ2Mode {M : ℝ} (hM : 0 < M) :
    Tendsto (fun r ↦ (r - 2 * M) * deriv (scalarQ2Mode M) r) (𝓝[>] (2 * M)) (𝓝 (-1 / 2 : ℝ)) := by
  have h2M : 0 < 2 * M := by positivity
  have hsub0 : Tendsto (fun r : ℝ ↦ r - 2 * M) (𝓝[>] (2 * M)) (𝓝 0) :=
    tendsto_nhdsGT_continuousAt (by fun_prop) (sub_self _)
  have hlog_mul : Tendsto (fun r ↦ (r - 2 * M) * Real.log (r / (r - 2 * M)))
      (𝓝[>] (2 * M)) (𝓝 0) := by
    have h0 : Tendsto (fun r ↦ (r - 2 * M) * (-Real.log (r - 2 * M))) (𝓝[>] (2 * M)) (𝓝 0) := by
      have ht := (tendsto_log_mul_rpow_nhdsGT_zero one_pos).comp (tendsto_nhdsWithin_iff.mpr
        ⟨hsub0, eventually_of_mem self_mem_nhdsWithin fun _r hr ↦ sub_pos.mpr hr⟩)
      simpa [Function.comp_def, Real.rpow_one, mul_comm, neg_mul] using ht.neg
    have h1 : Tendsto (fun r ↦ (r - 2 * M) * Real.log r) (𝓝[>] (2 * M)) (𝓝 0) :=
      tendsto_nhdsGT_continuousAt (by fun_prop (disch := exact h2M.ne')) (by simp)
    simpa using (h1.add h0).congr' (eventually_of_mem self_mem_nhdsWithin fun r hr ↦ by
      rw [Real.log_div (by linarith [mem_Ioi.mp hr] : 0 < r).ne' (sub_pos.mpr hr).ne']; ring)
  have ha : Tendsto (fun r : ℝ ↦ (r - 2 * M) * (-3 / (2 * M))) (𝓝[>] (2 * M)) (𝓝 0) := by
    simpa using hsub0.mul_const (-3 / (2 * M))
  have hb : Tendsto (fun r ↦ (3 * (r - M) / (2 * M ^ 2)) *
      ((r - 2 * M) * Real.log (r / (r - 2 * M)))) (𝓝[>] (2 * M)) (𝓝 0) := by
    simpa using (tendsto_nhdsGT_continuousAt (by fun_prop :
      ContinuousAt (fun r ↦ 3 * (r - M) / (2 * M ^ 2)) (2 * M)) rfl).mul hlog_mul
  have hc : Tendsto (fun r ↦ (2 * M ^ 2 - 6 * M * r + 3 * r ^ 2) / (2 * M * r))
      (𝓝[>] (2 * M)) (𝓝 (1 / 2 : ℝ)) :=
    tendsto_nhdsGT_continuousAt (by fun_prop (disch := positivity)) (by field_simp [hM.ne']; ring)
  have hfac : Tendsto (fun r ↦ (r - 2 * M) * (-3 / (2 * M) + (3 * (r - M) / (2 * M ^ 2)) *
      Real.log (r / (r - 2 * M))) - (2 * M ^ 2 - 6 * M * r + 3 * r ^ 2) / (2 * M * r))
      (𝓝[>] (2 * M)) (𝓝 (-1 / 2 : ℝ)) := by
    have hsum := (ha.add hb).sub hc
    rw [zero_add, zero_sub, show -(1 / 2 : ℝ) = -1 / 2 by ring] at hsum
    exact hsum.congr fun r ↦ by ring
  refine hfac.congr' (eventually_of_mem self_mem_nhdsWithin fun r hr ↦ ?_)
  have hr_gt : 2 * M < r := mem_Ioi.mp hr
  dsimp only; rw [(hasDerivAt_scalarQ2Mode hM hr_gt).deriv]
  field_simp [hM.ne', (by linarith : 0 < r).ne', (sub_pos.mpr hr_gt).ne']

/-- The radial coordinate derivative `deriv (scalarQ2Mode M)` diverges to `-∞` (`atBot`) as
`r → (2 * M)+`. -/
theorem tendsto_deriv_scalarQ2Mode_atBot {M : ℝ} (hM : 0 < M) :
    Tendsto (deriv (scalarQ2Mode M)) (𝓝[>] (2 * M)) atBot := by
  have hinv_top : Tendsto (fun r : ℝ ↦ (r - 2 * M)⁻¹) (𝓝[>] (2 * M)) atTop :=
    tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_nhdsGT_continuousAt (by fun_prop) (sub_self _),
        eventually_of_mem self_mem_nhdsWithin fun _ hr ↦ sub_pos.mpr hr⟩)
  exact (hinv_top.atTop_mul_neg (by norm_num : (-1 / 2 : ℝ) < 0)
    (tendsto_sub_mul_deriv_scalarQ2Mode hM)).congr'
    (eventually_of_mem self_mem_nhdsWithin fun r hr ↦
      inv_mul_cancel_left₀ (sub_pos.mpr hr).ne' _)

/-- `scalarQ2Mode M` is `O(r⁻³)` at infinity (the decaying `r^{-(l+1)}` `l = 2` scalar Love
mode). -/
theorem scalarQ2Mode_isBigO_inv_cube {M : ℝ} (hM : 0 < M) :
    scalarQ2Mode M =O[atTop] (fun r ↦ 1 / r ^ 3) := by
  refine IsBigO.of_bound (30 * M ^ 3) ((eventually_ge_atTop (4 * M)).mono fun r hr ↦ ?_)
  have hr0 : 0 < r := by linarith
  set t := 2 * M / r
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 / 2 := by dsimp [t]; rw [div_le_iff₀ hr0]; linarith
  have hlog := Real.abs_log_sub_add_sum_range_le (x := t) (by rw [abs_of_nonneg ht0]; linarith) 5
  rw [abs_of_nonneg ht0, show (5 + 1 : ℕ) = 6 by rfl] at hlog
  set R := (∑ i ∈ Finset.range 5, t ^ (i + 1) / (i + 1)) + Real.log (1 - t)
  have hR : |R| ≤ 2 * t ^ 6 := hlog.trans ((div_le_div_of_nonneg_left (pow_nonneg ht0 6)
    (by norm_num : (0 : ℝ) < 1 / 2) (by linarith)).trans (by ring_nf; rfl))
  have hsum : (∑ i ∈ Finset.range 5, t ^ (i + 1) / (i + 1)) =
      t + t ^ 2 / 2 + t ^ 3 / 3 + t ^ 4 / 4 + t ^ 5 / 5 := by simp [Finset.sum_range_succ]; ring
  have hlog_eq : Real.log (r / (r - 2 * M)) = -Real.log (1 - t) := by
    rw [show 1 - t = (r / (r - 2 * M))⁻¹ by
      dsimp [t]; field_simp [hr0.ne', (by linarith : r - 2 * M ≠ 0)], Real.log_inv, neg_neg]
  have hid : scalarQ2Mode M r = (2 * M ^ 3) / (15 * r ^ 3) - (38 * M ^ 4) / (5 * r ^ 4) +
      (16 * M ^ 5) / (5 * r ^ 5) - ((2 * M ^ 2 - 6 * M * r + 3 * r ^ 2) / (4 * M ^ 2)) * R := by
    rw [scalarQ2Mode_def, hlog_eq, show -Real.log (1 - t) = (∑ i ∈ Finset.range 5,
      t ^ (i + 1) / (i + 1)) - R by simp [R], hsum]
    dsimp [t]; field_simp [hM.ne', hr0.ne']; ring
  have hpoly_le : |(2 * M ^ 2 - 6 * M * r + 3 * r ^ 2) / (4 * M ^ 2)| ≤
    3 * r ^ 2 / (4 * M ^ 2) := by
    rw [abs_div, abs_of_pos (by positivity : 0 < 4 * M ^ 2)]
    exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by nlinarith, by nlinarith⟩) (by positivity)
  have h4mr : 4 * M * r ^ 3 ≤ r ^ 4 := by
    calc 4 * M * r ^ 3 ≤ r * r ^ 3 := by gcongr
      _ = r ^ 4 := by ring
  have hR_le : |((2 * M ^ 2 - 6 * M * r + 3 * r ^ 2) / (4 * M ^ 2)) * R| ≤ 24 * M ^ 3 / r ^ 3 := by
    rw [abs_mul]
    calc _ ≤ (3 * r ^ 2 / (4 * M ^ 2)) * (2 * t ^ 6) :=
          mul_le_mul hpoly_le hR (abs_nonneg _) (by positivity)
      _ = 96 * M ^ 4 / r ^ 4 := by dsimp [t]; field_simp [hM.ne', hr0.ne']; ring
      _ ≤ 24 * M ^ 3 / r ^ 3 := by
          rw [div_le_div_iff₀ (pow_pos hr0 4) (pow_pos hr0 3)]
          nlinarith [mul_le_mul_of_nonneg_left h4mr (by positivity : 0 ≤ 24 * M ^ 3)]
  have h1 : 38 * M ^ 4 / (5 * r ^ 4) ≤ 2 * M ^ 3 / r ^ 3 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h4mr (by positivity : 0 ≤ 10 * M ^ 3), pow_pos hM 4,
      pow_pos hr0 3]
  have h2 : 16 * M ^ 5 / (5 * r ^ 5) ≤ M ^ 3 / r ^ 3 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h16 : 16 * M ^ 2 * r ^ 3 ≤ r ^ 5 := by
      calc 16 * M ^ 2 * r ^ 3 ≤ r ^ 2 * r ^ 3 := by gcongr; nlinarith
        _ = r ^ 5 := by ring
    nlinarith [mul_le_mul_of_nonneg_left h16 (pow_pos hM 3).le, pow_pos hM 3, pow_pos hr0 5]
  have h3 : 2 * M ^ 3 / (15 * r ^ 3) ≤ M ^ 3 / r ^ 3 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [pow_pos hM 3, pow_pos hr0 3]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 1 / r ^ 3), mul_one_div,
    hid]
  have habs : |2 * M ^ 3 / (15 * r ^ 3) - 38 * M ^ 4 / (5 * r ^ 4) + 16 * M ^ 5 / (5 * r ^ 5) -
      (2 * M ^ 2 - 6 * M * r + 3 * r ^ 2) / (4 * M ^ 2) * R| ≤
      2 * M ^ 3 / (15 * r ^ 3) + 38 * M ^ 4 / (5 * r ^ 4) + 16 * M ^ 5 / (5 * r ^ 5) +
      |(2 * M ^ 2 - 6 * M * r + 3 * r ^ 2) / (4 * M ^ 2) * R| := by
    refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
      ((abs_sub _ _).trans (add_le_add
        (le_of_eq (abs_of_pos (by positivity : 0 < 2 * M ^ 3 / (15 * r ^ 3))))
        (le_of_eq (abs_of_pos (by positivity : 0 < 38 * M ^ 4 / (5 * r ^ 4))))))
      (le_of_eq (abs_of_pos (by positivity : 0 < 16 * M ^ 5 / (5 * r ^ 5)))))) le_rfl)
  have h28 : 2 * M ^ 3 / (15 * r ^ 3) + 38 * M ^ 4 / (5 * r ^ 4) + 16 * M ^ 5 / (5 * r ^ 5) +
      |(2 * M ^ 2 - 6 * M * r + 3 * r ^ 2) / (4 * M ^ 2) * R| ≤ 28 * (M ^ 3 / r ^ 3) := by
    have hsum28 : M ^ 3 / r ^ 3 + 2 * M ^ 3 / r ^ 3 + M ^ 3 / r ^ 3 + 24 * M ^ 3 / r ^ 3 =
        28 * (M ^ 3 / r ^ 3) := by ring
    linarith
  have h30 : 28 * (M ^ 3 / r ^ 3) ≤ 30 * M ^ 3 / r ^ 3 := by
    rw [show 30 * M ^ 3 / r ^ 3 = 30 * (M ^ 3 / r ^ 3) by ring]
    linarith [div_nonneg (pow_pos hM 3).le (pow_pos hr0 3).le]
  exact habs.trans (h28.trans h30)

/-! ### 4. Exact Particular Solution, Throat Dichotomy, and Large-`r` Non-Cancellation -/

/-- Exact inner antiderivative `scalarInnerGs` for the `O(p)` scalar perturbation source
on `s ∈ (0, 1)` (`main.tex:456–460`). -/
def scalarInnerGs (s : ℝ) : ℝ :=
  3 * (-10 * s ^ 7 + 58 * s ^ 5 - 6 * s ^ 3 + 54 * s) / (8 * (1 - s ^ 2) ^ 4) +
    (15 / 8) * Real.log ((1 + s) / (1 - s))

theorem scalarInnerGs_def (s : ℝ) :
    scalarInnerGs s = 3 * (-10 * s ^ 7 + 58 * s ^ 5 - 6 * s ^ 3 + 54 * s) / (8 * (1 - s ^ 2) ^ 4) +
      (15 / 8) * Real.log ((1 + s) / (1 - s)) := by rfl

/-- Outer variation-of-parameters integral `exactScalarOuterF` in dimensionless `x = r / M`. -/
def exactScalarOuterF (x : ℝ) : ℝ :=
  - ∫ t in Ioi x,
    scalarInnerGs (Real.sqrt (1 - 2 / t)) / (t * (t - 2) * (3 * t ^ 2 - 6 * t + 2) ^ 2)

theorem exactScalarOuterF_def (x : ℝ) :
    exactScalarOuterF x = - ∫ t in Ioi x,
      scalarInnerGs (Real.sqrt (1 - 2 / t)) / (t * (t - 2) * (3 * t ^ 2 - 6 * t + 2) ^ 2) := by
  rfl

/-- Exact general `O(p)` static `l = 2` scalar perturbation solution (`main.tex:454–457`)
with arbitrary homogeneous constants `(c₁, c₂)` and exact particular integral `A (...)`. -/
def exactScalarSol (A M c1 c2 r : ℝ) : ℝ :=
  c1 * chi0Mode 1 M r + c2 * scalarQ2Mode M r +
    A * (3 * (r / M) ^ 2 - 6 * (r / M) + 2) * exactScalarOuterF (r / M)

theorem exactScalarSol_def (A M c1 c2 r : ℝ) :
    exactScalarSol A M c1 c2 r = c1 * chi0Mode 1 M r + c2 * scalarQ2Mode M r +
      A * (3 * (r / M) ^ 2 - 6 * (r / M) + 2) * exactScalarOuterF (r / M) := by rfl

private lemma scalarHomH_pos {x : ℝ} (hx : 2 < x) : 0 < 3 * x ^ 2 - 6 * x + 2 := by nlinarith

private lemma sqrt_one_sub_two_div_Ioo {x : ℝ} (hx : 2 < x) : Real.sqrt (1 - 2 / x) ∈ Ioo 0 1 :=
  ⟨Real.sqrt_pos.mpr (by rw [sub_pos, div_lt_one (by linarith)]; exact hx),
    by rw [Real.sqrt_lt' one_pos, one_pow]; exact sub_lt_self 1 (div_pos two_pos (by linarith))⟩

private lemma hasDerivAt_scalarInnerGs {x : ℝ} (hx : 2 < x) :
    HasDerivAt (fun t ↦ scalarInnerGs (Real.sqrt (1 - 2 / t)))
      (3 * (x - 1) * (3 * x ^ 2 - 6 * x + 2) / Real.sqrt (1 - 2 / x)) x := by
  set s := Real.sqrt (1 - 2 / x) with hs_def
  have hs := sqrt_one_sub_two_div_Ioo hx
  have h1ms : 0 < 1 - s := sub_pos.mpr hs.2
  have hs_sq : s ^ 2 = 1 - 2 / x :=
    Real.sq_sqrt (sub_nonneg.mpr ((div_le_one (by linarith)).mpr hx.le))
  have hx0 : x ≠ 0 := by linarith
  have h1ms2 : 1 - s ^ 2 = 2 / x := by rw [hs_sq]; ring
  have h1ms2_ne : 1 - s ^ 2 ≠ 0 := by rw [h1ms2]; positivity
  have hnum : HasDerivAt (fun u ↦ 3 * (-10 * u ^ 7 + 58 * u ^ 5 - 6 * u ^ 3 + 54 * u))
      (3 * (-70 * s ^ 6 + 290 * s ^ 4 - 18 * s ^ 2 + 54)) s := by
    refine ((((((hasDerivAt_pow 7 s).const_mul (-10)).fun_add
      ((hasDerivAt_pow 5 s).const_mul 58)).fun_sub ((hasDerivAt_pow 3 s).const_mul 6)).fun_add
      ((hasDerivAt_id' s).const_mul 54)).const_mul 3).congr_deriv ?_
    norm_num; ring
  have hden : HasDerivAt (fun u ↦ 8 * (1 - u ^ 2) ^ 4) (-64 * s * (1 - s ^ 2) ^ 3) s :=
    ((((hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_pow 2 s)).pow 4).const_mul 8).congr_deriv
      (by norm_num; ring)
  have hlog : HasDerivAt (fun u ↦ Real.log ((1 + u) / (1 - u))) (2 / (1 - s ^ 2)) s := by
    refine (((((hasDerivAt_id' s).const_add 1).fun_div ((hasDerivAt_const s (1 : ℝ)).fun_sub
      (hasDerivAt_id' s)) h1ms.ne')).log (div_pos (by linarith [hs.1]) h1ms).ne').congr_deriv ?_
    field_simp [h1ms.ne', (show 1 + s ≠ 0 by linarith [hs.1]), h1ms2_ne]; ring
  have hsr : HasDerivAt (fun t ↦ Real.sqrt (1 - 2 / t)) (1 / (x ^ 2 * s)) x := by
    have hg : HasDerivAt (fun t : ℝ ↦ 1 - 2 / t) (2 / x ^ 2) x :=
      (((hasDerivAt_inv hx0).const_mul 2).const_sub 1).congr_of_eventuallyEq
        (Eventually.of_forall fun t ↦ by simp [div_eq_mul_inv]) |>.congr_deriv (by ring)
    refine (hg.sqrt (sub_pos.mpr ((div_lt_one (by linarith)).mpr hx)).ne').congr_deriv ?_
    rw [← hs_def]; field_simp [hx0, hs.1.ne']
  refine ((((hnum.fun_div hden (mul_ne_zero (by norm_num) (pow_ne_zero 4 h1ms2_ne))).fun_add
    (hlog.const_mul (15 / 8 : ℝ))).comp x hsr).congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ by simp [scalarInnerGs])).congr_deriv ?_
  have hs_ne : s ≠ 0 := hs.1.ne'
  rw [show s ^ 7 = s * (s ^ 2) ^ 3 by ring, show s ^ 5 = s * (s ^ 2) ^ 2 by ring,
    show s ^ 3 = s * s ^ 2 by ring, show s ^ 6 = (s ^ 2) ^ 3 by ring,
    show s ^ 4 = (s ^ 2) ^ 2 by ring, h1ms2, hs_sq]
  field_simp [hs_ne, hx0]
  ring_nf
  rw [hs_sq]
  field_simp [hx0]; ring

private lemma abs_scalarInnerGs_le {t : ℝ} (ht : 2 < t) :
    |scalarInnerGs (Real.sqrt (1 - 2 / t))| ≤
      (3 * t ^ 4 + (15 / 4) * t) * Real.sqrt (1 - 2 / t) := by
  set s := Real.sqrt (1 - 2 / t)
  have hs := sqrt_one_sub_two_div_Ioo ht
  have h1ms : 0 < 1 - s := sub_pos.mpr hs.2
  have hs_sq : s ^ 2 = 1 - 2 / t :=
    Real.sq_sqrt (sub_nonneg.mpr ((div_le_one (by linarith)).mpr ht.le))
  have h1ms2 : 1 - s ^ 2 = 2 / t := by rw [hs_sq]; ring
  have hpoly : |-10 * s ^ 6 + 58 * s ^ 4 - 6 * s ^ 2 + 54| ≤ 128 := by
    have h1 : s ^ 2 ≤ 1 := pow_le_one₀ hs.1.le hs.2.le
    have h4 : s ^ 4 ≤ 1 := by nlinarith
    have h6 : s ^ 6 ≤ 1 := by nlinarith
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have hrat_le : |3 * (-10 * s ^ 7 + 58 * s ^ 5 - 6 * s ^ 3 + 54 * s) / (8 * (1 - s ^ 2) ^ 4)| ≤
      3 * t ^ 4 * s := by
    rw [show 3 * (-10 * s ^ 7 + 58 * s ^ 5 - 6 * s ^ 3 + 54 * s) =
        3 * s * (-10 * s ^ 6 + 58 * s ^ 4 - 6 * s ^ 2 + 54) by ring,
      abs_div, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_of_nonneg hs.1.le,
      show 8 * (1 - s ^ 2) ^ 4 = 128 / t ^ 4 by rw [h1ms2]; ring,
      abs_of_pos (by positivity : 0 < 128 / t ^ 4), div_div_eq_mul_div, div_le_iff₀ (by norm_num)]
    calc 3 * s * |-10 * s ^ 6 + 58 * s ^ 4 - 6 * s ^ 2 + 54| * t ^ 4
        ≤ 3 * s * 128 * t ^ 4 := by gcongr
      _ = 3 * t ^ 4 * s * 128 := by ring
  have hlog_le : Real.log ((1 + s) / (1 - s)) ≤ 2 * t * s := by
    refine (Real.log_le_sub_one_of_pos (div_pos (by linarith [hs.1]) h1ms)).trans ?_
    have hts : t * (1 - s ^ 2) = 2 := by rw [h1ms2]; field_simp [(show t ≠ 0 by linarith)]
    rw [show (1 + s) / (1 - s) - 1 = (1 + s) * (t * s) by
      field_simp [h1ms.ne']; linear_combination -s * hts]
    nlinarith [hs.1, hs.2, show 0 ≤ t * s by positivity]
  rw [scalarInnerGs_def]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 15 / 8),
    abs_of_nonneg (Real.log_nonneg (by rw [le_div_iff₀ h1ms]; linarith [hs.1]))]
  nlinarith

private lemma continuousOn_scalarOuter_integrand :
    ContinuousOn (fun t ↦ scalarInnerGs (Real.sqrt (1 - 2 / t)) /
      (t * (t - 2) * (3 * t ^ 2 - 6 * t + 2) ^ 2)) (Ioi 2) := fun t ht ↦ by
  have hs := sqrt_one_sub_two_div_Ioo ht
  have ht0 : t ≠ 0 := by linarith [mem_Ioi.mp ht]
  have htm : t - 2 ≠ 0 := by linarith [mem_Ioi.mp ht]
  have hH : (3 * t ^ 2 - 6 * t + 2) ^ 2 ≠ 0 := pow_ne_zero 2 (scalarHomH_pos ht).ne'
  have hc : ContinuousAt scalarInnerGs (Real.sqrt (1 - 2 / t)) := by
    rw [show scalarInnerGs = fun s ↦ 3 * (-10 * s ^ 7 + 58 * s ^ 5 - 6 * s ^ 3 + 54 * s) /
        (8 * (1 - s ^ 2) ^ 4) + (15 / 8) * Real.log ((1 + s) / (1 - s)) from
      funext scalarInnerGs_def]
    have h1 : 1 - Real.sqrt (1 - 2 / t) ≠ 0 := (sub_pos.mpr hs.2).ne'
    have h2 : 8 * (1 - Real.sqrt (1 - 2 / t) ^ 2) ^ 4 ≠ 0 :=
      mul_ne_zero (by norm_num) (pow_ne_zero 4 (by nlinarith [hs.1, hs.2]))
    have h3 : (1 + Real.sqrt (1 - 2 / t)) / (1 - Real.sqrt (1 - 2 / t)) ≠ 0 :=
      (div_pos (by linarith [hs.1]) (sub_pos.mpr hs.2)).ne'
    fun_prop (disch := first | exact h1 | exact h2 | exact h3)
  have hsr : ContinuousAt (fun u : ℝ ↦ Real.sqrt (1 - 2 / u)) t :=
    Real.continuous_sqrt.continuousAt.comp (by fun_prop (disch := exact ht0))
  have hnum_c : ContinuousAt (fun u ↦ scalarInnerGs (Real.sqrt (1 - 2 / u))) t :=
    ContinuousAt.comp (g := scalarInnerGs) (f := fun u : ℝ ↦ Real.sqrt (1 - 2 / u)) hc hsr
  have hden_c : ContinuousAt (fun u ↦ u * (u - 2) * (3 * u ^ 2 - 6 * u + 2) ^ 2) t := by
    fun_prop
  exact (hnum_c.div hden_c (mul_ne_zero (mul_ne_zero ht0 htm) hH)).continuousWithinAt

private lemma scalarOuter_integrand_dom {t : ℝ} (ht : 2 < t) :
    ‖scalarInnerGs (Real.sqrt (1 - 2 / t)) / (t * (t - 2) * (3 * t ^ 2 - 6 * t + 2) ^ 2)‖ ≤
      56 * (1 / (2 * (t - 1) * Real.sqrt (t - 2))) := by
  have ht0 : 0 < t := by linarith
  have ht1 : 0 < t - 1 := by linarith
  have htm : 0 < t - 2 := sub_pos.mpr ht
  have hH2_ge : t ^ 4 / 4 ≤ (3 * t ^ 2 - 6 * t + 2) ^ 2 := by
    have := pow_le_pow_left₀ (by positivity : 0 ≤ t ^ 2 / 2)
      (by nlinarith : t ^ 2 / 2 ≤ 3 * t ^ 2 - 6 * t + 2) 2
    linarith [show (t ^ 2 / 2) ^ 2 = t ^ 4 / 4 by ring]
  have hGs_bd : |scalarInnerGs (Real.sqrt (1 - 2 / t))| ≤ 7 * t ^ 4 * Real.sqrt (1 - 2 / t) :=
    (abs_scalarInnerGs_le ht).trans
      (mul_le_mul_of_nonneg_right (by nlinarith [show 1 ≤ t ^ 2 by nlinarith]) (Real.sqrt_nonneg _))
  have hs_eq : Real.sqrt (1 - 2 / t) = Real.sqrt (t - 2) / Real.sqrt t := by
    rw [show 1 - 2 / t = (t - 2) / t by field_simp [ht0.ne'], Real.sqrt_div htm.le]
  have hst : 1 ≤ Real.sqrt t := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
  have hden_pos : 0 < t * (t - 2) * (3 * t ^ 2 - 6 * t + 2) ^ 2 := by positivity [scalarHomH_pos ht]
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hden_pos]
  calc |scalarInnerGs (Real.sqrt (1 - 2 / t))| / (t * (t - 2) * (3 * t ^ 2 - 6 * t + 2) ^ 2)
      ≤ (7 * t ^ 4 * (Real.sqrt (t - 2) / Real.sqrt t)) / (t * (t - 2) * (t ^ 4 / 4)) := by
        rw [← hs_eq]
        exact div_le_div₀ (by positivity) hGs_bd (by positivity)
          (mul_le_mul_of_nonneg_left hH2_ge (by positivity))
    _ = 28 / (t * Real.sqrt t * Real.sqrt (t - 2)) := by
        field_simp [ht0.ne', htm.ne', (Real.sqrt_pos.mpr ht0).ne', (Real.sqrt_pos.mpr htm).ne']
        rw [Real.sq_sqrt htm.le]; ring
    _ ≤ 28 / ((t - 1) * Real.sqrt (t - 2)) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity)
          (mul_le_mul_of_nonneg_right (by nlinarith [hst]) (Real.sqrt_nonneg _))
    _ = 56 * (1 / (2 * (t - 1) * Real.sqrt (t - 2))) := by
        field_simp [ht1.ne', (Real.sqrt_pos.mpr htm).ne']; ring

private lemma dom_arctan_integrable {a : ℝ} (ha : 2 ≤ a) :
    IntegrableOn (fun t ↦ 1 / (2 * (t - 1) * Real.sqrt (t - 2))) (Ioi a) ∧
      ∫ t in Ioi a, 1 / (2 * (t - 1) * Real.sqrt (t - 2)) =
        Real.pi / 2 - Real.arctan (Real.sqrt (a - 2)) := by
  let g : ℝ → ℝ := fun t ↦ Real.arctan (Real.sqrt (t - 2))
  have hcont : ContinuousWithinAt g (Ici a) a :=
    (Real.continuous_arctan.continuousAt.comp
      (Real.continuous_sqrt.continuousAt.comp
        (continuous_id.sub continuous_const).continuousAt)).continuousWithinAt
  have hderiv : ∀ t ∈ Ioi a, HasDerivAt g (1 / (2 * (t - 1) * Real.sqrt (t - 2))) t := fun t ht ↦ by
    have htm : 0 < t - 2 := by linarith [ha.trans_lt (mem_Ioi.mp ht)]
    have hsr : HasDerivAt (fun u ↦ Real.sqrt (u - 2)) (1 / (2 * Real.sqrt (t - 2))) t := by
      refine (((hasDerivAt_id' t).sub_const 2).sqrt htm.ne').congr_deriv ?_; simp [div_eq_mul_inv]
    refine ((Real.hasDerivAt_arctan (Real.sqrt (t - 2))).comp t hsr).congr_deriv ?_
    rw [Real.sq_sqrt htm.le]; field_simp [(Real.sqrt_pos.mpr htm).ne', (by linarith : t - 1 ≠ 0)]
    ring
  have gpos : ∀ t ∈ Ioi a, 0 ≤ 1 / (2 * (t - 1) * Real.sqrt (t - 2)) := fun t ht ↦ by
    have : 0 < t - 1 := by linarith [ha.trans_lt (mem_Ioi.mp ht)]
    positivity
  have htend : Tendsto g atTop (𝓝 (Real.pi / 2)) :=
    (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
      (Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_right atTop (-2) tendsto_id))
  exact ⟨integrableOn_Ioi_deriv_of_nonneg hcont hderiv gpos htend,
    integral_Ioi_of_hasDerivAt_of_nonneg hcont hderiv gpos htend⟩

/-- Integrability of the `exactScalarOuterF` integrand on `Ioi x` for all `2 ≤ x` (including the
throat `x = 2`). -/
theorem integrableOn_scalarInnerGs {x : ℝ} (hx : 2 ≤ x) :
    IntegrableOn (fun t ↦ scalarInnerGs (Real.sqrt (1 - 2 / t)) /
      (t * (t - 2) * (3 * t ^ 2 - 6 * t + 2) ^ 2)) (Ioi x) :=
  ((dom_arctan_integrable hx).1.const_mul 56).mono'
    ((continuousOn_scalarOuter_integrand.mono (Ioi_subset_Ioi hx)).aestronglyMeasurable
      measurableSet_Ioi)
    ((ae_restrict_mem measurableSet_Ioi).mono fun _ ht ↦
      scalarOuter_integrand_dom (hx.trans_lt (mem_Ioi.mp ht)))

/-- Derivative of `exactScalarOuterF` on `2 < x`. -/
theorem hasDerivAt_exactScalarOuterF {x : ℝ} (hx : 2 < x) :
    HasDerivAt exactScalarOuterF
      (scalarInnerGs (Real.sqrt (1 - 2 / x)) / (x * (x - 2) * (3 * x ^ 2 - 6 * x + 2) ^ 2)) x := by
  set y : ℝ := (2 + x) / 2
  set f := fun t ↦ scalarInnerGs (Real.sqrt (1 - 2 / t)) /
    (t * (t - 2) * (3 * t ^ 2 - 6 * t + 2) ^ 2)
  have ⟨hy2, hyx⟩ : 2 < y ∧ y < x := ⟨by dsimp [y]; linarith, by dsimp [y]; linarith⟩
  refine ((intervalIntegral.integral_hasDerivAt_right
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hyx.le).mpr
      ((integrableOn_scalarInnerGs hy2.le).mono_set Ioc_subset_Ioi_self))
    (isOpen_Ioi.nhdsWithin_eq (mem_Ioi.mpr hx) ▸
      continuousOn_scalarOuter_integrand.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Ioi x)
    (continuousOn_scalarOuter_integrand.continuousAt (isOpen_Ioi.mem_nhds hx))).sub_const
    (∫ t in Ioi y, f t)).congr_of_eventuallyEq (Filter.eventually_of_mem (Ioi_mem_nhds hyx)
    fun z hz ↦ by
      have := intervalIntegral.integral_interval_add_Ioi (integrableOn_scalarInnerGs hy2.le)
        (integrableOn_scalarInnerGs (hy2.trans hz).le)
      change -∫ t in Ioi z, f t = (∫ t in y..z, f t) - ∫ t in Ioi y, f t; linarith)

private lemma exactScalarOuterF_dimless_ode {x : ℝ} (hx : 2 < x) :
    let H : ℝ → ℝ := fun t ↦ 3 * t ^ 2 - 6 * t + 2
    let P : ℝ → ℝ := fun t ↦ H t * exactScalarOuterF t
    (∀ᶠ t in 𝓝 x, HasDerivAt P (deriv P t) t) ∧
      HasDerivAt (deriv P) (deriv (deriv P) x) x ∧
      x * (x - 2) * deriv (deriv P) x + 2 * (x - 1) * deriv P x - 6 * P x =
        3 * (x - 1) / Real.sqrt (1 - 2 / x) := by
  intro H P
  let G : ℝ → ℝ := fun t ↦ scalarInnerGs (Real.sqrt (1 - 2 / t))
  let W : ℝ → ℝ := fun t ↦ t * (t - 2) * H t
  have hx0 : x ≠ 0 := by linarith
  have hxm : x - 2 ≠ 0 := by linarith
  have hH0 : H x ≠ 0 := (scalarHomH_pos hx).ne'
  have hW0 : W x ≠ 0 := mul_ne_zero (mul_ne_zero hx0 hxm) hH0
  have hsr_pos : 0 < Real.sqrt (1 - 2 / x) := (sqrt_one_sub_two_div_Ioo hx).1
  have hH_d1 : ∀ t : ℝ, HasDerivAt H (6 * t - 6) t := fun t ↦
    ((((hasDerivAt_pow 2 t).const_mul 3).fun_sub ((hasDerivAt_id' t).const_mul 6)).add_const
      2).congr_deriv (by norm_num; ring)
  have hP_d1 : ∀ t ∈ Ioi (2 : ℝ),
      HasDerivAt P ((6 * t - 6) * exactScalarOuterF t + G t / W t) t := fun t ht ↦ by
    refine ((hH_d1 t).fun_mul (hasDerivAt_exactScalarOuterF ht)).congr_deriv ?_
    have ht0 : H t ≠ 0 := (scalarHomH_pos ht).ne'
    dsimp only [G, W, H]; field_simp [ht0]
  have hev_P' : deriv P =ᶠ[𝓝 x] fun t ↦ (6 * t - 6) * exactScalarOuterF t + G t / W t :=
    eventually_of_mem (Ioi_mem_nhds hx) fun t ht ↦ (hP_d1 t ht).deriv
  have hW_d1 : HasDerivAt W ((2 * x - 2) * H x + x * (x - 2) * (6 * x - 6)) x :=
    (((hasDerivAt_id' x).fun_mul ((hasDerivAt_id' x).sub_const 2)).congr_deriv (by ring)).fun_mul
      (hH_d1 x)
  have hP_d2 : HasDerivAt (deriv P)
      (6 * exactScalarOuterF x + (6 * x - 6) * (G x / (W x * H x)) +
        ((3 * (x - 1) * H x / Real.sqrt (1 - 2 / x)) * W x -
          G x * ((2 * x - 2) * H x + x * (x - 2) * (6 * x - 6))) / W x ^ 2) x := by
    have ht1 : HasDerivAt (fun t ↦ (6 * t - 6) * exactScalarOuterF t)
        (6 * exactScalarOuterF x + (6 * x - 6) * (G x / (W x * H x))) x := by
      have hl : HasDerivAt (fun t : ℝ ↦ 6 * t - 6) 6 x :=
        (((hasDerivAt_id' x).const_mul 6).sub_const 6).congr_deriv (by ring)
      refine (hl.fun_mul (hasDerivAt_exactScalarOuterF hx)).congr_deriv ?_
      dsimp only [G, W, H]; ring_nf
    exact (ht1.fun_add ((hasDerivAt_scalarInnerGs hx).fun_div hW_d1 hW0)).congr_of_eventuallyEq
      hev_P'
  refine ⟨eventually_of_mem (Ioi_mem_nhds hx) fun t ht ↦ (hP_d1 t ht).differentiableAt.hasDerivAt,
    hP_d2.differentiableAt.hasDerivAt, ?_⟩
  rw [hP_d2.deriv, (hP_d1 x hx).deriv]; dsimp only [P, W]
  field_simp [hx0, hxm, hH0, hsr_pos.ne']; dsimp only [H]; ring

private lemma hasDerivAt_const_mul_comp_div {A M : ℝ} {P : ℝ → ℝ} {p' t : ℝ}
    (hP : HasDerivAt P p' (t / M)) :
    HasDerivAt (fun u ↦ A * P (u / M)) ((A / M) * p') t :=
  ((HasDerivAt.comp t hP ((hasDerivAt_id' t).div_const M)).const_mul A).congr_deriv (by ring)

private lemma c2_const_mul {c : ℝ} {χ : ℝ → ℝ} {r : ℝ}
    (h1 : ∀ᶠ t in 𝓝 r,
      HasDerivAt χ (deriv χ t) t) (h2 : HasDerivAt (deriv χ) (deriv (deriv χ) r) r) :
    (∀ᶠ t in 𝓝 r, HasDerivAt (fun u ↦ c * χ u) (deriv (fun u ↦ c * χ u) t) t) ∧
      HasDerivAt (deriv (fun u ↦ c * χ u)) (deriv (deriv (fun u ↦ c * χ u)) r) r := by
  have hev : deriv (fun u ↦ c * χ u) =ᶠ[𝓝 r] fun u ↦ c * deriv χ u :=
    h1.mono fun _ ht ↦ (ht.const_mul c).deriv
  have hd := (h2.const_mul c).congr_of_eventuallyEq hev
  exact ⟨h1.mono fun _ ht ↦ (ht.const_mul c).differentiableAt.hasDerivAt,
    hd.differentiableAt.hasDerivAt⟩

private lemma c2_add {χ₁ χ₂ : ℝ → ℝ} {r : ℝ}
    (h1a : ∀ᶠ t in 𝓝 r, HasDerivAt χ₁ (deriv χ₁ t) t)
    (h1b : HasDerivAt (deriv χ₁) (deriv (deriv χ₁) r) r)
    (h2a : ∀ᶠ t in 𝓝 r, HasDerivAt χ₂ (deriv χ₂ t) t)
    (h2b : HasDerivAt (deriv χ₂) (deriv (deriv χ₂) r) r) :
    (∀ᶠ t in 𝓝 r, HasDerivAt (fun u ↦ χ₁ u + χ₂ u) (deriv (fun u ↦ χ₁ u + χ₂ u) t) t) ∧
      HasDerivAt (deriv (fun u ↦ χ₁ u + χ₂ u)) (deriv (deriv (fun u ↦ χ₁ u + χ₂ u)) r) r := by
  have hev : deriv (fun u ↦ χ₁ u + χ₂ u) =ᶠ[𝓝 r] fun u ↦ deriv χ₁ u + deriv χ₂ u :=
    (h1a.and h2a).mono fun _ hu ↦ (hu.1.fun_add hu.2).deriv
  have hd := (h1b.fun_add h2b).congr_of_eventuallyEq hev
  exact ⟨(h1a.and h2a).mono fun _ hu ↦ (hu.1.fun_add hu.2).differentiableAt.hasDerivAt,
    hd.differentiableAt.hasDerivAt⟩

/-- Exact verification that `exactScalarSol A M c1 c2` solves `O_s[χ] = S_s[r]` on `2 * M < r`. -/
theorem scalarOpOs_exactScalarSol (A M c1 c2 r : ℝ) (hM : 0 < M) (hr : 2 * M < r) :
    scalarOpOs M 2 (exactScalarSol A M c1 c2) r =
      scalarSourceSs M (deriv (chi0Mode A M)) r := by
  let P : ℝ → ℝ := fun t ↦ (3 * t ^ 2 - 6 * t + 2) * exactScalarOuterF t
  have hx : 2 < r / M := (lt_div_iff₀ hM).mpr hr
  obtain ⟨hP1, hP2, hPode⟩ := exactScalarOuterF_dimless_ode hx
  have hAP1 : ∀ᶠ t in 𝓝 r, HasDerivAt (fun u ↦ A * P (u / M))
      (deriv (fun u ↦ A * P (u / M)) t) t :=
    ((continuous_id.div_const M).continuousAt.eventually hP1).mono fun _ ht ↦
      (hasDerivAt_const_mul_comp_div ht).differentiableAt.hasDerivAt
  have hAP_eq : deriv (fun u ↦ A * P (u / M)) =ᶠ[𝓝 r] fun u ↦ (A / M) * deriv P (u / M) :=
    ((continuous_id.div_const M).continuousAt.eventually hP1).mono fun _ ht ↦
      (hasDerivAt_const_mul_comp_div ht).deriv
  have hd_ap2 : HasDerivAt (fun u ↦ (A / M) * deriv P (u / M))
      ((A / M ^ 2) * deriv (deriv P) (r / M)) r :=
    (hasDerivAt_const_mul_comp_div hP2).congr_deriv (by ring)
  have hAP2 : HasDerivAt (deriv (fun u ↦ A * P (u / M)))
      (deriv (deriv (fun u ↦ A * P (u / M))) r) r :=
    (hd_ap2.congr_of_eventuallyEq hAP_eq).differentiableAt.hasDerivAt
  have hAP_op : scalarOpOs M 2 (fun u ↦ A * P (u / M)) r =
      scalarSourceSs M (deriv (chi0Mode A M)) r := by
    rw [scalarOpOs_def, hAP_eq.deriv_eq, hd_ap2.deriv, hAP_eq.self_of_nhds, scalarSourceSs_def,
      (hasDerivAt_chi0Mode A M r hM.ne').deriv,
      show Real.sqrt (1 - 2 * M / r) = Real.sqrt (1 - 2 / (r / M)) from by
        congr 1; field_simp [hM.ne']]
    calc r * (r - 2 * M) * (A / M ^ 2 * deriv (deriv P) (r / M)) +
          2 * (r - M) * (A / M * deriv P (r / M)) - 2 * (2 + 1) * (A * P (r / M))
        = A * ((r / M) * (r / M - 2) * deriv (deriv P) (r / M) +
            2 * (r / M - 1) * deriv P (r / M) - 6 * P (r / M)) := by
          field_simp [hM.ne']; ring
      _ = A * (3 * (r / M - 1) / Real.sqrt (1 - 2 / (r / M))) := by rw [hPode]
      _ = M / Real.sqrt (1 - 2 / (r / M)) * (3 * A * (r - M) / M ^ 2) := by
          field_simp [hM.ne', (sqrt_one_sub_two_div_Ioo hx).1.ne']
  have hc1 := c2_hasDeriv (((contDiff_chi0Mode 1 M).contDiffAt (x := r)).of_le (by norm_num))
  have hc2 := hasDeriv2_of_nhds
    (eventually_of_mem (Ioi_mem_nhds hr) fun t ht ↦
      (hasDerivAt_scalarQ2Mode hM ht).differentiableAt.hasDerivAt)
    (hasDerivAt_deriv_scalarQ2Mode hM hr)
  have h1m := c2_const_mul (c := c1) hc1.1 hc1.2
  have h2m := c2_const_mul (c := c2) hc2.1 hc2.2
  have h12 := c2_add h1m.1 h1m.2 h2m.1 h2m.2
  rw [show exactScalarSol A M c1 c2 =
      fun u ↦ (c1 * chi0Mode 1 M u + c2 * scalarQ2Mode M u) + A * P (u / M) from
    funext fun u ↦ by rw [exactScalarSol_def]; dsimp [P]; ring,
    scalarOpOs_add_deriv h12.1 h12.2 hAP1 hAP2,
    scalarOpOs_add_deriv h1m.1 h1m.2 h2m.1 h2m.2,
    scalarOpOs_const_mul_deriv hc1.1 hc1.2, scalarOpOs_const_mul_deriv hc2.1 hc2.2,
    scalarOpOs_chi0Mode 1 M r hM.ne', scalarOpOs_scalarQ2Mode hM hr, hAP_op]
  ring

private lemma tendsto_div_M_throat {M : ℝ} (hM : 0 < M) :
    Tendsto (fun r ↦ r / M) (𝓝[>] (2 * M)) (𝓝[>] 2) :=
  tendsto_nhdsWithin_iff.mpr ⟨tendsto_nhdsGT_continuousAt (by fun_prop) (by field_simp [hM.ne']),
    eventually_of_mem self_mem_nhdsWithin fun _ hr ↦ (lt_div_iff₀ hM).mpr hr⟩

private lemma tendsto_sqrt_dadhich_throat {M : ℝ} (hM : 0 < M) :
    Tendsto (fun r ↦ Real.sqrt (1 - 2 * M / r)) (𝓝[>] (2 * M)) (𝓝[>] 0) :=
  have h2M : 0 < 2 * M := by positivity
  tendsto_nhdsWithin_iff.mpr ⟨tendsto_nhdsGT_continuousAt (by fun_prop (disch := exact h2M.ne'))
      (by field_simp [h2M.ne']; simp),
    eventually_of_mem self_mem_nhdsWithin fun r hr ↦
      Real.sqrt_pos.mpr (by rw [sub_pos, div_lt_one (by linarith [mem_Ioi.mp hr])]; exact hr)⟩

/-- `exactScalarOuterF` has a finite right limit `exactScalarOuterF 2` at the throat `x = 2`. -/
theorem tendsto_exactScalarOuterF_throat :
    Tendsto exactScalarOuterF (𝓝[>] 2) (𝓝 (exactScalarOuterF 2)) := by
  let f := fun t ↦ scalarInnerGs (Real.sqrt (1 - 2 / t)) /
    (t * (t - 2) * (3 * t ^ 2 - 6 * t + 2) ^ 2)
  have hii : IntervalIntegrable f volume 2 3 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (2 : ℝ) ≤ 3)).mpr
      ((integrableOn_scalarInnerGs le_rfl).mono_set Ioc_subset_Ioi_self)
  have hcont : ContinuousWithinAt (fun x ↦ ∫ t in (2 : ℝ)..x, f t) (Set.uIcc (2 : ℝ) 3) 2 :=
    (intervalIntegral.continuousOn_primitive_interval' hii (left_mem_uIcc)) 2 left_mem_uIcc
  have hlt3 : Iio (3 : ℝ) ∈ 𝓝[>] (2 : ℝ) :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (2 : ℝ) < 3))
  have hmem : Set.uIcc (2 : ℝ) 3 ∈ 𝓝[>] (2 : ℝ) :=
    Filter.mem_of_superset (inter_mem self_mem_nhdsWithin hlt3) fun x (hx : 2 < x ∧ x < 3) ↦
      Set.uIcc_of_le (by norm_num : (2 : ℝ) ≤ 3) ▸ ⟨hx.1.le, hx.2.le⟩
  have ht0 : Tendsto (fun x ↦ ∫ t in (2 : ℝ)..x, f t) (𝓝[>] 2) (𝓝 0) := by
    simpa [intervalIntegral.integral_same] using
      hcont.tendsto.mono_left (le_inf nhdsWithin_le_nhds (Filter.le_principal_iff.mpr hmem))
  have hlim : Tendsto (fun x ↦ -((∫ t in Ioi (2 : ℝ), f t) - ∫ t in (2 : ℝ)..x, f t))
      (𝓝[>] 2) (𝓝 (exactScalarOuterF 2)) := by
    simpa [exactScalarOuterF_def, sub_zero] using
      ((tendsto_const_nhds (x := ∫ t in Ioi (2 : ℝ), f t)).sub ht0).neg
  exact (hlim.congr'
    (eventually_of_mem (inter_mem self_mem_nhdsWithin hlt3) fun x (hx : 2 < x ∧ x < 3) ↦ by
      have hadd := intervalIntegral.integral_interval_add_Ioi (a := 2) (b := x)
        (integrableOn_scalarInnerGs le_rfl) (integrableOn_scalarInnerGs hx.1.le)
      change -((∫ t in Ioi 2, f t) - ∫ t in 2..x, f t) = -∫ t in Ioi x, f t; linarith)).congr
    fun x ↦ by rw [exactScalarOuterF_def]

/-- When `c₂ = 0`, `exactScalarSol A M c1 0` has a finite right limit at the throat `r → (2 * M)+`
(refuting the `(log (1 - 2M/r))²` divergence claimed at `main.tex:459`). -/
theorem tendsto_exactScalarSol_throat_finite {A M c1 : ℝ} (hM : 0 < M) :
    Tendsto (exactScalarSol A M c1 0) (𝓝[>] (2 * M)) (𝓝 (c1 + 2 * A * exactScalarOuterF 2)) := by
  have hchi : Tendsto (chi0Mode 1 M) (𝓝[>] (2 * M)) (𝓝 1) :=
    tendsto_nhdsGT_continuousAt ((contDiff_chi0Mode 1 M).continuous).continuousAt
      (by rw [chi0Mode_def]; field_simp [hM.ne']; ring)
  have hH : Tendsto (fun r ↦ A * (3 * (r / M) ^ 2 - 6 * (r / M) + 2)) (𝓝[>] (2 * M)) (𝓝 (2 * A)) :=
    tendsto_nhdsGT_continuousAt (by fun_prop) (by field_simp [hM.ne']; ring)
  have htot : Tendsto (fun r ↦ c1 * chi0Mode 1 M r +
      A * (3 * (r / M) ^ 2 - 6 * (r / M) + 2) * exactScalarOuterF (r / M)) (𝓝[>] (2 * M))
      (𝓝 (c1 + 2 * A * exactScalarOuterF 2)) := by
    simpa [mul_one, mul_assoc] using (hchi.const_mul c1).add
      (hH.mul (tendsto_exactScalarOuterF_throat.comp (tendsto_div_M_throat hM)))
  exact htot.congr fun r ↦ by rw [exactScalarSol_def, zero_mul, add_zero]

theorem exists_tendsto_exactScalarSol_throat_of_c2_zero {A M c1 : ℝ} (hM : 0 < M) :
    ∃ L : ℝ, Tendsto (exactScalarSol A M c1 0) (𝓝[>] (2 * M)) (𝓝 L) :=
  ⟨_, tendsto_exactScalarSol_throat_finite hM⟩

private lemma hasDerivAt_scalarInnerGs_zero : HasDerivAt scalarInnerGs 24 (0 : ℝ) := by
  have hnum : HasDerivAt (fun u : ℝ ↦ 3 * (-10 * u ^ 7 + 58 * u ^ 5 - 6 * u ^ 3 + 54 * u)) 162 0 :=
    ((((((hasDerivAt_pow 7 (0 : ℝ)).const_mul (-10)).fun_add
      ((hasDerivAt_pow 5 (0 : ℝ)).const_mul 58)).fun_sub
      ((hasDerivAt_pow 3 (0 : ℝ)).const_mul 6)).fun_add
      ((hasDerivAt_id' (0 : ℝ)).const_mul 54)).const_mul 3).congr_deriv (by norm_num)
  have hden : HasDerivAt (fun u : ℝ ↦ 8 * (1 - u ^ 2) ^ 4) 0 0 :=
    ((((hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub (hasDerivAt_pow 2 (0 : ℝ))).pow 4).const_mul
      8).congr_deriv (by norm_num)
  have hlog : HasDerivAt (fun u : ℝ ↦ Real.log ((1 + u) / (1 - u))) 2 0 :=
    ((((hasDerivAt_id' (0 : ℝ)).const_add 1).fun_div
      ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub (hasDerivAt_id' (0 : ℝ))) (by norm_num)).log
      (by norm_num)).congr_deriv (by norm_num)
  exact (((hnum.fun_div hden (by norm_num)).fun_add
    (hlog.const_mul (15 / 8 : ℝ))).congr_of_eventuallyEq
    (Eventually.of_forall fun u ↦ (scalarInnerGs_def u).symm)).congr_deriv (by norm_num)

private lemma tendsto_scalarInnerGs_div :
    Tendsto (fun s ↦ scalarInnerGs s / s) (𝓝[>] 0) (𝓝 24) := by
  have h0 : scalarInnerGs 0 = 0 := by rw [scalarInnerGs_def]; norm_num
  refine ((hasDerivAt_iff_tendsto_slope_zero.mp hasDerivAt_scalarInnerGs_zero).mono_left
    (nhdsWithin_mono (0 : ℝ) (fun _ hs ↦ (mem_Ioi.mp hs).ne'))).congr'
    (eventually_of_mem self_mem_nhdsWithin fun s _ ↦ by simp [h0, div_eq_mul_inv, mul_comm])

private lemma hasDerivAt_exactScalarSol {A M c1 c2 r : ℝ} (hM : 0 < M) (hr : 2 * M < r) :
    HasDerivAt (exactScalarSol A M c1 c2)
      (c1 * (3 * (r - M) / M ^ 2) + c2 * deriv (scalarQ2Mode M) r +
        (A / M) * ((6 * (r / M) - 6) * exactScalarOuterF (r / M) +
          scalarInnerGs (Real.sqrt (1 - 2 * M / r)) /
            ((r / M) * (r / M - 2) * (3 * (r / M) ^ 2 - 6 * (r / M) + 2)))) r := by
  have hx : 2 < r / M := (lt_div_iff₀ hM).mpr hr
  have h1 : HasDerivAt (fun u ↦ c1 * chi0Mode 1 M u) (c1 * (3 * (r - M) / M ^ 2)) r :=
    ((hasDerivAt_chi0Mode 1 M r hM.ne').const_mul c1).congr_deriv (by ring)
  have h2 : HasDerivAt (fun u ↦ c2 * scalarQ2Mode M u) (c2 * deriv (scalarQ2Mode M) r) r := by
    rw [(hasDerivAt_scalarQ2Mode hM hr).deriv]
    exact (hasDerivAt_scalarQ2Mode hM hr).const_mul c2
  have hH : HasDerivAt (fun u ↦ A * (3 * (u / M) ^ 2 - 6 * (u / M) + 2))
      ((A / M) * (6 * (r / M) - 6)) r :=
    ((((((hasDerivAt_id' r).div_const M).pow 2).const_mul 3).fun_sub
      (((hasDerivAt_id' r).div_const M).const_mul 6)).add_const 2).const_mul A |>.congr_deriv
      (by ring)
  have hF : HasDerivAt (fun u ↦ exactScalarOuterF (u / M))
      ((scalarInnerGs (Real.sqrt (1 - 2 * M / r)) /
        ((r / M) * (r / M - 2) * (3 * (r / M) ^ 2 - 6 * (r / M) + 2) ^ 2)) / M) r := by
    refine ((hasDerivAt_exactScalarOuterF hx).comp r
      ((hasDerivAt_id' r).div_const M)).congr_deriv ?_
    rw [show 1 - 2 / (r / M) = 1 - 2 * M / r by field_simp [hM.ne']]; ring
  have h3 : HasDerivAt (fun u ↦ A * (3 * (u / M) ^ 2 - 6 * (u / M) + 2) * exactScalarOuterF (u / M))
      ((A / M) * ((6 * (r / M) - 6) * exactScalarOuterF (r / M) +
        scalarInnerGs (Real.sqrt (1 - 2 * M / r)) /
          ((r / M) * (r / M - 2) * (3 * (r / M) ^ 2 - 6 * (r / M) + 2)))) r := by
    refine (hH.fun_mul hF).congr_deriv ?_
    field_simp [hM.ne', (scalarHomH_pos hx).ne']
  exact ((h1.fun_add h2).fun_add h3).congr_of_eventuallyEq
    (Eventually.of_forall fun u ↦ (exactScalarSol_def A M c1 c2 u).symm)

/-- When `c₂ = 0`, the proper-distance derivative `√(1 - 2M/r) * χ'(r)` converges to `3A / M`
as `r → (2 * M)+` (hence is bounded near the throat). -/
theorem proper_deriv_exactScalarSol_tendsto {A M c1 : ℝ} (hM : 0 < M) :
    Tendsto (fun r ↦ Real.sqrt (1 - 2 * M / r) * deriv (exactScalarSol A M c1 0) r)
      (𝓝[>] (2 * M)) (𝓝 (3 * A / M)) := by
  have hσ_tend := tendsto_sqrt_dadhich_throat hM
  have hσ0 : Tendsto (fun r ↦ Real.sqrt (1 - 2 * M / r)) (𝓝[>] (2 * M)) (𝓝 0) :=
    hσ_tend.mono_right nhdsWithin_le_nhds
  have h_chi : Tendsto (fun r ↦ Real.sqrt (1 - 2 * M / r) * (c1 * (3 * (r - M) / M ^ 2)))
      (𝓝[>] (2 * M)) (𝓝 0) := by
    simpa using hσ0.mul (tendsto_nhdsGT_continuousAt
      (by fun_prop : ContinuousAt (fun r ↦ c1 * (3 * (r - M) / M ^ 2)) (2 * M)) rfl)
  have h_out : Tendsto (fun r ↦ Real.sqrt (1 - 2 * M / r) *
      ((A / M) * ((6 * (r / M) - 6) * exactScalarOuterF (r / M)))) (𝓝[>] (2 * M)) (𝓝 0) := by
    have h6 : Tendsto (fun r ↦ 6 * (r / M) - 6) (𝓝[>] (2 * M)) (𝓝 6) :=
      tendsto_nhdsGT_continuousAt (by fun_prop) (by field_simp [hM.ne']; ring)
    simpa using hσ0.mul ((tendsto_const_nhds (x := A / M)).mul
      (h6.mul (tendsto_exactScalarOuterF_throat.comp (tendsto_div_M_throat hM))))
  have h_src : Tendsto (fun r ↦ (A / M) * ((scalarInnerGs (Real.sqrt (1 - 2 * M / r)) /
      Real.sqrt (1 - 2 * M / r)) / ((r / M) ^ 2 * (3 * (r / M) ^ 2 - 6 * (r / M) + 2))))
      (𝓝[>] (2 * M)) (𝓝 (3 * A / M)) := by
    have hden : Tendsto (fun r ↦ (r / M) ^ 2 * (3 * (r / M) ^ 2 - 6 * (r / M) + 2))
        (𝓝[>] (2 * M)) (𝓝 8) :=
      tendsto_nhdsGT_continuousAt (by fun_prop) (by field_simp [hM.ne']; ring)
    have hq := (tendsto_const_nhds (x := A / M)).mul
      ((tendsto_scalarInnerGs_div.comp hσ_tend).div hden (by norm_num))
    rwa [show A / M * (24 / 8) = 3 * A / M by ring] at hq
  have htot := (h_chi.add h_out).add h_src
  rw [zero_add, zero_add] at htot
  refine htot.congr' (eventually_of_mem self_mem_nhdsWithin fun r hr ↦ ?_)
  have hr_gt : 2 * M < r := mem_Ioi.mp hr
  have hr0 : 0 < r := by linarith
  have hσ_pos : 0 < Real.sqrt (1 - 2 * M / r) :=
    Real.sqrt_pos.mpr (by rw [sub_pos, div_lt_one hr0]; exact hr_gt)
  have hσ_sq : Real.sqrt (1 - 2 * M / r) ^ 2 = 1 - 2 * M / r :=
    Real.sq_sqrt (sub_nonneg.mpr ((div_le_one hr0).mpr hr_gt.le))
  dsimp only
  rw [(hasDerivAt_exactScalarSol (A := A) (c1 := c1) (c2 := 0) hM hr_gt).deriv, zero_mul, add_zero,
    show (r / M) * (r / M - 2) = (r / M) ^ 2 * Real.sqrt (1 - 2 * M / r) ^ 2 by
      rw [hσ_sq]; field_simp [hM.ne', hr0.ne']]
  field_simp [hM.ne', hr0.ne', hσ_pos.ne', (scalarHomH_pos ((lt_div_iff₀ hM).mpr hr_gt)).ne']
  ring

theorem proper_deriv_exactScalarSol_isBounded {A M c1 : ℝ} (hM : 0 < M) :
    ∃ C : ℝ, ∀ᶠ r in 𝓝[>] (2 * M),
      |Real.sqrt (1 - 2 * M / r) * deriv (exactScalarSol A M c1 0) r| ≤ C := by
  refine ⟨|3 * A / M| + 1, ?_⟩
  filter_upwards [(proper_deriv_exactScalarSol_tendsto (A := A) (c1 := c1) hM).eventually
    (Metric.ball_mem_nhds _ one_pos)] with r hr
  rw [Real.dist_eq] at hr
  linarith [abs_sub_abs_le_abs_sub (Real.sqrt (1 - 2 * M / r) * deriv (exactScalarSol A M c1 0) r)
    (3 * A / M)]

/-- Coordinate-derivative regularity at the throat `r → (2 * M)+` holds if and only if
`A = 0 ∧ c₂ = 0`. -/
theorem throat_coord_deriv_regular_exactScalarSol_iff {A M c1 c2 : ℝ} (hM : 0 < M) :
    (∃ L : ℝ, Tendsto (deriv (exactScalarSol A M c1 c2)) (𝓝[>] (2 * M)) (𝓝 L)) ↔
      A = 0 ∧ c2 = 0 := by
  constructor
  · rintro ⟨L, hL⟩
    have hsub0 : Tendsto (fun r : ℝ ↦ r - 2 * M) (𝓝[>] (2 * M)) (𝓝 0) :=
      tendsto_nhdsGT_continuousAt (by fun_prop) (sub_self _)
    have hprod0 : Tendsto (fun r ↦ (r - 2 * M) * deriv (exactScalarSol A M c1 c2) r)
        (𝓝[>] (2 * M)) (𝓝 0) := by simpa using hsub0.mul hL
    have hσ0 : Tendsto (fun r ↦ Real.sqrt (1 - 2 * M / r)) (𝓝[>] (2 * M)) (𝓝 0) :=
      (tendsto_sqrt_dadhich_throat hM).mono_right nhdsWithin_le_nhds
    have hgs0 : Tendsto (fun r ↦ scalarInnerGs (Real.sqrt (1 - 2 * M / r)))
        (𝓝[>] (2 * M)) (𝓝 0) := by
      have hc : Tendsto scalarInnerGs (𝓝 0) (𝓝 0) := by
        simpa [show scalarInnerGs 0 = 0 by rw [scalarInnerGs_def]; norm_num] using
          hasDerivAt_scalarInnerGs_zero.continuousAt.tendsto
      exact hc.comp hσ0
    have h_chi : Tendsto (fun r ↦ (r - 2 * M) * (c1 * (3 * (r - M) / M ^ 2)))
        (𝓝[>] (2 * M)) (𝓝 0) := tendsto_nhdsGT_continuousAt (by fun_prop) (by simp)
    have h_out : Tendsto (fun r ↦ (r - 2 * M) *
        ((A / M) * ((6 * (r / M) - 6) * exactScalarOuterF (r / M)))) (𝓝[>] (2 * M)) (𝓝 0) := by
      have h6 : Tendsto (fun r ↦ 6 * (r / M) - 6) (𝓝[>] (2 * M)) (𝓝 6) :=
        tendsto_nhdsGT_continuousAt (by fun_prop) (by field_simp [hM.ne']; ring)
      simpa using hsub0.mul ((tendsto_const_nhds (x := A / M)).mul
        (h6.mul (tendsto_exactScalarOuterF_throat.comp (tendsto_div_M_throat hM))))
    have h_src : Tendsto (fun r ↦ A * scalarInnerGs (Real.sqrt (1 - 2 * M / r)) /
        ((r / M) * (3 * (r / M) ^ 2 - 6 * (r / M) + 2))) (𝓝[>] (2 * M)) (𝓝 0) := by
      have hden : Tendsto (fun r ↦ (r / M) * (3 * (r / M) ^ 2 - 6 * (r / M) + 2))
          (𝓝[>] (2 * M)) (𝓝 4) :=
        tendsto_nhdsGT_continuousAt (by fun_prop) (by field_simp [hM.ne']; ring)
      have hq := ((tendsto_const_nhds (x := A)).mul hgs0).div hden (by norm_num)
      rw [mul_zero, zero_div] at hq; exact hq
    have hprod_c2 : Tendsto (fun r ↦ (r - 2 * M) * deriv (exactScalarSol A M c1 c2) r)
        (𝓝[>] (2 * M)) (𝓝 (-(c2 / 2))) := by
      have hq := ((h_chi.add ((tendsto_sub_mul_deriv_scalarQ2Mode hM).const_mul c2)).add
        h_out).add h_src
      rw [zero_add, add_zero, add_zero, show c2 * (-1 / 2) = -(c2 / 2) by ring] at hq
      refine hq.congr' (eventually_of_mem self_mem_nhdsWithin fun r hr ↦ ?_)
      have hr_gt : 2 * M < r := mem_Ioi.mp hr
      have hx : 2 < r / M := (lt_div_iff₀ hM).mpr hr_gt
      dsimp only; rw [(hasDerivAt_exactScalarSol (A := A) (c1 := c1) (c2 := c2) hM hr_gt).deriv]
      field_simp [hM.ne', (by linarith : r / M ≠ 0), (by linarith : r / M - 2 ≠ 0),
        (scalarHomH_pos hx).ne']; ring
    have hc2 : c2 = 0 := by linarith [tendsto_nhds_unique hprod0 hprod_c2]
    subst hc2
    have hσL : Tendsto (fun r ↦ Real.sqrt (1 - 2 * M / r) * deriv (exactScalarSol A M c1 0) r)
        (𝓝[>] (2 * M)) (𝓝 0) := by simpa using hσ0.mul hL
    have hA : 3 * A / M = 0 := tendsto_nhds_unique (proper_deriv_exactScalarSol_tendsto hM) hσL
    exact ⟨by linarith [(div_eq_zero_iff.mp hA).resolve_right hM.ne'], rfl⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨3 * c1 / M, ?_⟩
    have hev : deriv (exactScalarSol 0 M c1 0) =ᶠ[𝓝[>] (2 * M)]
        fun r ↦ c1 * (3 * (r - M) / M ^ 2) :=
      eventually_of_mem self_mem_nhdsWithin fun r hr ↦ by
        rw [(hasDerivAt_exactScalarSol (A := 0) (c1 := c1) (c2 := 0) hM (mem_Ioi.mp hr)).deriv]
        ring
    exact (tendsto_nhdsGT_continuousAt
      (by fun_prop : ContinuousAt (fun r ↦ c1 * (3 * (r - M) / M ^ 2)) (2 * M))
      (by field_simp [hM.ne']; ring)).congr' hev.symm

/-- Under coordinate-derivative regularity at the throat (`main.tex:460–462`), `A = 0 ∧ c₂ = 0`
and the total `O(p)` scalar perturbation reduces purely to the growing `r²` homogeneous mode
(vanishing scalar Love number). -/
theorem vanishing_scalar_love_of_coord_regular {A M c1 c2 : ℝ} (hM : 0 < M)
    (hreg : ∃ L : ℝ, Tendsto (deriv (exactScalarSol A M c1 c2)) (𝓝[>] (2 * M)) (𝓝 L)) :
    A = 0 ∧ c2 = 0 ∧ ∀ p r : ℝ,
      chi0Mode A M r + p * exactScalarSol A M c1 c2 r =
        p * c1 * (2 * M ^ 2 - 6 * M * r + 3 * r ^ 2) / (2 * M ^ 2) := by
  obtain ⟨rfl, rfl⟩ := (throat_coord_deriv_regular_exactScalarSol_iff hM).mp hreg
  refine ⟨rfl, rfl, fun p r ↦ ?_⟩
  rw [chi0Mode_def, exactScalarSol_def, chi0Mode_def]; ring

private def exactScalarOuterAsymp (t : ℝ) : ℝ :=
  -(1 / (4 * t)) - 5 / (12 * t ^ 2) - 3 / (4 * t ^ 3) - 103 / (72 * t ^ 4) +
    (-(1 / 24) * Real.log t - 1319 / 480 - (1 / 24) * Real.log 2) / t ^ 5

private lemma hasDerivAt_exactScalarOuterAsymp {t : ℝ} (ht : 0 < t) :
    HasDerivAt exactScalarOuterAsymp
      (1 / (4 * t ^ 2) + 5 / (6 * t ^ 3) + 9 / (4 * t ^ 4) + 103 / (18 * t ^ 5) +
        ((5 / 24) * Real.log t + (1315 / 96 + (5 / 24) * Real.log 2)) / t ^ 6) t := by
  have mk := fun (c : ℝ) (n : ℕ) ↦ hasDerivAt_const_div_pow c n ht.ne'
  have h5 : HasDerivAt
      (fun x : ℝ ↦ (-(1 / 24) * Real.log x - 1319 / 480 - (1 / 24) * Real.log 2) / x ^ 5)
      (((5 / 24) * Real.log t + (1315 / 96 + (5 / 24) * Real.log 2)) / t ^ 6) t := by
    have hn : HasDerivAt
        (fun x : ℝ ↦ -(1 / 24) * Real.log x - 1319 / 480 - (1 / 24) * Real.log 2)
        (-(1 / (24 * t))) t :=
      ((((Real.hasDerivAt_log ht.ne').const_mul (-(1 / 24))).sub_const _).sub_const _).congr_deriv
        (by ring)
    refine (hn.fun_div (hasDerivAt_pow 5 t) (pow_ne_zero 5 ht.ne')).congr_deriv ?_
    field_simp [ht.ne']; ring
  refine ((((((mk (-(1 / 4)) 0).fun_add (mk (-(5 / 12)) 1)).fun_add
    (mk (-(3 / 4)) 2)).fun_add (mk (-(103 / 72)) 3)).fun_add h5).congr_of_eventuallyEq
    (Eventually.of_forall fun x ↦ by rw [exactScalarOuterAsymp]; ring)).congr_deriv ?_
  norm_num; ring

private lemma sqrt_one_sub_two_u_approx {u : ℝ} (hu0 : 0 < u) (hu4 : u ≤ 1 / 4) :
    |Real.sqrt (1 - 2 * u) - (1 - u - u ^ 2 / 2 - u ^ 3 / 2 - 5 * u ^ 4 / 8)| ≤ 4 * u ^ 5 := by
  set s := Real.sqrt (1 - 2 * u)
  set S4 := 1 - u - u ^ 2 / 2 - u ^ 3 / 2 - 5 * u ^ 4 / 8
  have hu2 : u ^ 2 ≤ 1 / 16 := by nlinarith [sq_nonneg u]
  have hu3 : u ^ 3 ≤ 1 / 64 := by nlinarith [pow_nonneg hu0.le 3]
  have hu4p : u ^ 4 ≤ 1 / 256 := by nlinarith [pow_nonneg hu0.le 4]
  have hS4_ge : 1 / 2 ≤ S4 := by dsimp [S4]; linarith
  have hs_ge : 1 / 2 ≤ s := by
    rw [show (1 / 2 : ℝ) = Real.sqrt (1 / 4) from by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by ring, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have hbd : |s ^ 2 - S4 ^ 2| ≤ 4 * u ^ 5 := by
    rw [show s ^ 2 = 1 - 2 * u from Real.sq_sqrt (by linarith),
      show 1 - 2 * u - S4 ^ 2 =
        -u ^ 5 * (7 / 4 + 7 * u / 8 + 5 * u ^ 2 / 8 + 25 * u ^ 3 / 64) by dsimp [S4]; ring,
      abs_mul, abs_neg, abs_pow, abs_of_pos hu0]
    have hpoly : |7 / 4 + 7 * u / 8 + 5 * u ^ 2 / 8 + 25 * u ^ 3 / 64| ≤ 4 :=
      abs_le.mpr ⟨by nlinarith [sq_nonneg u, pow_nonneg hu0.le 3],
        by nlinarith [sq_nonneg u, pow_nonneg hu0.le 3]⟩
    exact (mul_le_mul_of_nonneg_left hpoly (by positivity)).trans_eq (by ring)
  rw [show s ^ 2 - S4 ^ 2 = (s - S4) * (s + S4) by ring, abs_mul,
    abs_of_pos (by linarith : 0 < s + S4)] at hbd
  nlinarith [abs_nonneg (s - S4)]

private lemma scalarInnerGs_rat_approx {u : ℝ} (hu0 : 0 < u) (hu4 : u ≤ 1 / 4) :
    let s := Real.sqrt (1 - 2 * u)
    let D0 := (1 - 2 * u) * (3 - 6 * u + 2 * u ^ 2) ^ 2
    let Pnum := 3 * u ^ 2 * (5 * u ^ 3 + 7 * u ^ 2 - 10 * u + 6)
    let R4 := u ^ 2 / 4 + 5 * u ^ 3 / 6 + 9 * u ^ 4 / 4 + 103 * u ^ 5 / 18 + 1315 * u ^ 6 / 96
    |s * Pnum / (8 * D0) - R4| ≤ 3200 * u ^ 7 := by
  intro s D0 Pnum R4
  have hu2 : u ^ 2 ≤ 1 / 16 := by nlinarith [sq_nonneg u]
  have hu3 : u ^ 3 ≤ 1 / 64 := by nlinarith [pow_nonneg hu0.le 3]
  have hu4p : u ^ 4 ≤ 1 / 256 := by nlinarith [pow_nonneg hu0.le 4]
  have hD0_ge : 9 / 8 ≤ D0 := by
    have hsq : (3 / 2 : ℝ) ^ 2 ≤ (3 - 6 * u + 2 * u ^ 2) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) (by nlinarith) 2
    dsimp [D0]; nlinarith [show 1 / 2 ≤ 1 - 2 * u by linarith]
  have hPnum_bd : |Pnum| ≤ 84 * u ^ 2 := by
    dsimp [Pnum]; rw [abs_mul, abs_of_pos (by positivity : 0 < 3 * u ^ 2)]
    have : |5 * u ^ 3 + 7 * u ^ 2 - 10 * u + 6| ≤ 28 :=
      abs_le.mpr ⟨by nlinarith [sq_nonneg u, pow_nonneg hu0.le 3],
        by nlinarith [sq_nonneg u, pow_nonneg hu0.le 3]⟩
    nlinarith
  set S4 := 1 - u - u ^ 2 / 2 - u ^ 3 / 2 - 5 * u ^ 4 / 8
  have hpoly_bd : |S4 * Pnum - (8 * D0) * R4| ≤ 28000 * u ^ 7 := by
    rw [show S4 * Pnum - (8 * D0) * R4 = u ^ 7 * (9017 / 4 - 205439 * u / 24 +
        785101 * u ^ 2 / 72 - 47989 * u ^ 3 / 9 + 2630 * u ^ 4 / 3) by
        dsimp [S4, Pnum, D0, R4]; ring,
      abs_mul, abs_pow, abs_of_pos hu0]
    have hpoly : |9017 / 4 - 205439 * u / 24 + 785101 * u ^ 2 / 72 - 47989 * u ^ 3 / 9 +
        2630 * u ^ 4 / 3| ≤ 28000 :=
      abs_le.mpr ⟨by nlinarith [sq_nonneg u, pow_nonneg hu0.le 3, pow_nonneg hu0.le 4],
        by nlinarith [sq_nonneg u, pow_nonneg hu0.le 3, pow_nonneg hu0.le 4]⟩
    exact (mul_le_mul_of_nonneg_left hpoly (by positivity)).trans_eq (by ring)
  have hQ_pos : 0 < 8 * D0 := by linarith
  rw [show s * Pnum / (8 * D0) - R4 = ((s - S4) * Pnum + (S4 * Pnum - (8 * D0) * R4)) / (8 * D0) by
    field_simp [hQ_pos.ne']; ring, abs_div, abs_of_pos hQ_pos]
  have h1 : |s - S4| * |Pnum| ≤ 4 * u ^ 5 * (84 * u ^ 2) :=
    mul_le_mul (sqrt_one_sub_two_u_approx hu0 hu4) hPnum_bd (abs_nonneg _) (by positivity)
  have hnum_bd : |(s - S4) * Pnum + (S4 * Pnum - (8 * D0) * R4)| ≤ 28800 * u ^ 7 :=
    (abs_add_le _ _).trans (by rw [abs_mul]; linarith [show 0 ≤ u ^ 7 by positivity])
  calc |(s - S4) * Pnum + (S4 * Pnum - (8 * D0) * R4)| / (8 * D0)
      ≤ (28800 * u ^ 7) / 9 := div_le_div₀ (by positivity) hnum_bd (by norm_num) (by linarith)
    _ = 3200 * u ^ 7 := by ring

private lemma abs_integrand_sub_asymp_le {t : ℝ} (ht : 4 ≤ t) :
    |scalarInnerGs (Real.sqrt (1 - 2 / t)) / (t * (t - 2) * (3 * t ^ 2 - 6 * t + 2) ^ 2) -
      (1 / (4 * t ^ 2) + 5 / (6 * t ^ 3) + 9 / (4 * t ^ 4) + 103 / (18 * t ^ 5) +
        ((5 / 24) * Real.log t + (1315 / 96 + (5 / 24) * Real.log 2)) / t ^ 6)| ≤
      4500 * (Real.log t / t ^ 7) := by
  have ht0 : 0 < t := by linarith
  set u := 1 / t
  have hu0 : 0 < u := by positivity
  have hu4 : u ≤ 1 / 4 := by dsimp [u]; rw [div_le_iff₀ ht0]; linarith
  have hu2 : u ^ 2 ≤ 1 / 16 := by nlinarith [sq_nonneg u]
  have hu3 : u ^ 3 ≤ 1 / 64 := by nlinarith [pow_nonneg hu0.le 3]
  have hu4p : u ^ 4 ≤ 1 / 256 := by nlinarith [pow_nonneg hu0.le 4]
  set s := Real.sqrt (1 - 2 / t)
  have hs_sq : s ^ 2 = 1 - 2 * u := by
    dsimp [s, u]; rw [Real.sq_sqrt (sub_nonneg.mpr ((div_le_iff₀ ht0).mpr (by linarith)))]; ring
  have hs_lt1 : s < 1 := by
    dsimp [s]; rw [Real.sqrt_lt' one_pos, one_pow]; exact sub_lt_self 1 (by positivity)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by
    rw [show 1 - 2 / t = 1 - 2 * u by dsimp [u]; ring]; linarith)
  set D0 := (1 - 2 * u) * (3 - 6 * u + 2 * u ^ 2) ^ 2
  have hD0_ge : 9 / 8 ≤ D0 := by
    have hsq : (3 / 2 : ℝ) ^ 2 ≤ (3 - 6 * u + 2 * u ^ 2) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) (by nlinarith) 2
    dsimp [D0]; nlinarith [show 1 / 2 ≤ 1 - 2 * u by linarith]
  have hD0_pos : 0 < D0 := by linarith
  have hden_eq : t * (t - 2) * (3 * t ^ 2 - 6 * t + 2) ^ 2 = D0 / u ^ 6 := by
    dsimp [D0, u]; field_simp [ht0.ne']
  set Pnum := 3 * u ^ 2 * (5 * u ^ 3 + 7 * u ^ 2 - 10 * u + 6)
  set R4 := u ^ 2 / 4 + 5 * u ^ 3 / 6 + 9 * u ^ 4 / 4 + 103 * u ^ 5 / 18 + 1315 * u ^ 6 / 96
  have hrat_eq : 3 * (-10 * s ^ 7 + 58 * s ^ 5 - 6 * s ^ 3 + 54 * s) / (8 * (1 - s ^ 2) ^ 4) /
      (t * (t - 2) * (3 * t ^ 2 - 6 * t + 2) ^ 2) = s * Pnum / (8 * D0) := by
    rw [show s ^ 7 = s * (s ^ 2) ^ 3 by ring, show s ^ 5 = s * (s ^ 2) ^ 2 by ring,
      show s ^ 3 = s * s ^ 2 by ring, hs_sq, hden_eq]
    dsimp [Pnum]; field_simp [hD0_pos.ne', hu0.ne']; ring
  have hrat_bd : |s * Pnum / (8 * D0) - R4| ≤ 3200 * u ^ 7 := by
    rw [show s = Real.sqrt (1 - 2 * u) by dsimp [s, u]; congr 1; ring]
    exact scalarInnerGs_rat_approx hu0 hu4
  have h1ms2 : 1 - s ^ 2 = 2 * u := by rw [hs_sq]; ring
  have hlog_split : Real.log ((1 + s) / (1 - s)) =
      Real.log t + Real.log 2 + 2 * Real.log ((1 + s) / 2) := by
    have h1ms : 0 < 1 - s := sub_pos.mpr hs_lt1
    have h1ps : 0 < (1 + s) / 2 := by positivity
    have hts : t * (1 - s ^ 2) = 2 := by rw [hs_sq]; dsimp [u]; field_simp [ht0.ne']; ring
    rw [show (1 + s) / (1 - s) = (t * 2) * ((1 + s) / 2) ^ 2 by
        rw [show (t * 2) * ((1 + s) / 2) ^ 2 = (t * (1 + s) ^ 2) / 2 by ring, ← hts]
        field_simp [h1ms.ne', ht0.ne', (show 1 - s ^ 2 ≠ 0 by rw [h1ms2]; positivity),
          (show 1 + s ≠ 0 by positivity)]; ring,
      Real.log_mul (by positivity) (pow_pos h1ps 2).ne', Real.log_mul ht0.ne' two_ne_zero,
      Real.log_pow]; ring
  have hlog_half_bd : |Real.log ((1 + s) / 2)| ≤ 2 * u := by
    have h1ps : 0 < (1 + s) / 2 := by positivity
    rw [abs_of_nonpos (Real.log_nonpos h1ps.le (by linarith)), ← Real.log_inv]
    refine (Real.log_le_sub_one_of_pos (inv_pos.mpr h1ps)).trans ?_
    rw [show ((1 + s) / 2)⁻¹ - 1 = 2 * u / (1 + s) ^ 2 by
      field_simp [show 1 + s ≠ 0 by positivity]; linarith [h1ms2]]
    exact div_le_self (by positivity) (by nlinarith)
  have hlog_eq : (15 / 8 : ℝ) * Real.log ((1 + s) / (1 - s)) /
      (t * (t - 2) * (3 * t ^ 2 - 6 * t + 2) ^ 2) - (5 / 24) * u ^ 6 * (Real.log t + Real.log 2) =
      u ^ 6 * ((15 / 8 - (5 / 24) * D0) / D0) * (Real.log t + Real.log 2) +
        u ^ 6 * ((15 / 4) / D0) * Real.log ((1 + s) / 2) := by
    rw [hlog_split, hden_eq]; field_simp [hD0_pos.ne', hu0.ne']; ring
  have h15_poly : 15 / 8 - (5 / 24) * D0 =
      u * (45 / 4 - 25 * u + 25 * u ^ 2 - 65 * u ^ 3 / 6 + 5 * u ^ 4 / 3) := by dsimp [D0]; ring
  have hlog_t1 : 1 < Real.log t := one_lt_log_of_four_le ht
  have hlog_2 : Real.log 2 ≤ Real.log t := Real.log_le_log two_pos (by linarith)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog_bd : |(15 / 8 : ℝ) * Real.log ((1 + s) / (1 - s)) /
      (t * (t - 2) * (3 * t ^ 2 - 6 * t + 2) ^ 2) - (5 / 24) * u ^ 6 * (Real.log t + Real.log 2)| ≤
      160 * (Real.log t / t ^ 7) := by
    rw [hlog_eq]
    have ht1 : |u ^ 6 * ((15 / 8 - (5 / 24) * D0) / D0) * (Real.log t + Real.log 2)| ≤
        150 * (u ^ 7 * Real.log t) := by
      have hlog_sum_pos : 0 < Real.log t + Real.log 2 := by linarith
      rw [h15_poly, abs_mul, abs_mul, abs_div, abs_mul, abs_of_pos (pow_pos hu0 6),
        abs_of_pos hu0, abs_of_pos hD0_pos, abs_of_pos hlog_sum_pos]
      have hdiv : |45 / 4 - 25 * u + 25 * u ^ 2 - 65 * u ^ 3 / 6 + 5 * u ^ 4 / 3| / D0 ≤ 75 :=
        (div_le_self (abs_nonneg _) (by linarith)).trans
          (abs_le.mpr ⟨by nlinarith [sq_nonneg u, pow_nonneg hu0.le 3, pow_nonneg hu0.le 4],
            by nlinarith [sq_nonneg u, pow_nonneg hu0.le 3, pow_nonneg hu0.le 4]⟩)
      calc u ^ 6 * (u * |45 / 4 - 25 * u + 25 * u ^ 2 - 65 * u ^ 3 / 6 + 5 * u ^ 4 / 3| / D0) *
            (Real.log t + Real.log 2)
          ≤ u ^ 6 * (u * 75) * (2 * Real.log t) := by
            gcongr
            · rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hdiv hu0.le
            · linarith
        _ = 150 * (u ^ 7 * Real.log t) := by ring
    have ht2 : |u ^ 6 * ((15 / 4) / D0) * Real.log ((1 + s) / 2)| ≤ 8 * (u ^ 7 * Real.log t) := by
      rw [abs_mul, abs_mul, abs_div, abs_of_pos (pow_pos hu0 6),
        abs_of_pos (by norm_num : (0 : ℝ) < 15 / 4), abs_of_pos hD0_pos]
      have hD : (15 / 4 : ℝ) / D0 ≤ 4 := by rw [div_le_iff₀ hD0_pos]; linarith
      calc u ^ 6 * ((15 / 4) / D0) * |Real.log ((1 + s) / 2)|
          ≤ u ^ 6 * 4 * (2 * u) := by gcongr
        _ = 8 * (u ^ 7 * 1) := by ring
        _ ≤ 8 * (u ^ 7 * Real.log t) := by gcongr
    have hfin := (abs_add_le _ _).trans (add_le_add ht1 ht2)
    rw [show u ^ 7 * Real.log t = Real.log t / t ^ 7 by dsimp [u]; ring] at hfin
    linarith [div_pos (zero_lt_one.trans hlog_t1) (pow_pos ht0 7)]
  have hid : scalarInnerGs (Real.sqrt (1 - 2 / t)) / (t * (t - 2) * (3 * t ^ 2 - 6 * t + 2) ^ 2) -
      (1 / (4 * t ^ 2) + 5 / (6 * t ^ 3) + 9 / (4 * t ^ 4) + 103 / (18 * t ^ 5) +
        ((5 / 24) * Real.log t + (1315 / 96 + (5 / 24) * Real.log 2)) / t ^ 6) =
      (s * Pnum / (8 * D0) - R4) +
        ((15 / 8 : ℝ) * Real.log ((1 + s) / (1 - s)) / (t * (t - 2) * (3 * t ^ 2 - 6 * t + 2) ^ 2) -
          (5 / 24) * u ^ 6 * (Real.log t + Real.log 2)) := by
    rw [← hrat_eq, scalarInnerGs_def, add_div]; dsimp [R4, u]; ring
  have hu7 : u ^ 7 ≤ Real.log t / t ^ 7 := by
    rw [show u ^ 7 = 1 / t ^ 7 by dsimp [u]; ring]
    exact div_le_div_of_nonneg_right hlog_t1.le (by positivity)
  rw [hid]
  calc |(s * Pnum / (8 * D0) - R4) +
        ((15 / 8 : ℝ) * Real.log ((1 + s) / (1 - s)) / (t * (t - 2) * (3 * t ^ 2 - 6 * t + 2) ^ 2) -
          (5 / 24) * u ^ 6 * (Real.log t + Real.log 2))|
      ≤ |s * Pnum / (8 * D0) - R4| +
          |(15 / 8 : ℝ) * Real.log ((1 + s) / (1 - s)) / (t * (t - 2) * (3 * t ^ 2 - 6 * t +
            2) ^ 2) -
            (5 / 24) * u ^ 6 * (Real.log t + Real.log 2)| := abs_add_le _ _
    _ ≤ 3200 * u ^ 7 + 160 * (Real.log t / t ^ 7) := add_le_add hrat_bd hlog_bd
    _ ≤ 4500 * (Real.log t / t ^ 7) := by
        have : 0 ≤ Real.log t / t ^ 7 := div_nonneg (zero_lt_one.trans hlog_t1).le (by positivity)
        linarith

private lemma integral_Ioi_log_div_pow_seven {x : ℝ} (hx : 4 ≤ x) :
    IntegrableOn (fun t ↦ Real.log t / t ^ 7) (Ioi x) ∧
      ∫ t in Ioi x, Real.log t / t ^ 7 = (6 * Real.log x + 1) / (36 * x ^ 6) := by
  let g : ℝ → ℝ := fun t ↦ -(6 * Real.log t + 1) / (36 * t ^ 6)
  have hcont : ContinuousWithinAt g (Ici x) x :=
    (by dsimp [g]; fun_prop (disch := positivity) : ContinuousAt g x).continuousWithinAt
  have hderiv : ∀ t ∈ Ioi x, HasDerivAt g (Real.log t / t ^ 7) t := fun t ht ↦ by
    have ht0 : 0 < t := by linarith [hx.trans (mem_Ioi.mp ht).le]
    have hn := ((((Real.hasDerivAt_log ht0.ne').const_mul 6).add_const 1).neg)
    have hd := (hasDerivAt_pow 6 t).const_mul 36
    refine (hn.fun_div hd (by positivity)).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, Pi.neg_apply]; field_simp [ht0.ne']; ring
  have hnonneg : ∀ t ∈ Ioi x, 0 ≤ Real.log t / t ^ 7 := fun t ht ↦
    div_nonneg (lt_trans zero_lt_one (one_lt_log_of_four_le (hx.trans (mem_Ioi.mp ht).le))).le
      (pow_nonneg (by linarith [hx.trans (mem_Ioi.mp ht).le]) 7)
  have htend : Tendsto g atTop (𝓝 0) := by
    have htot := ((tendsto_log_div_pow_zero (n := 6) (by norm_num)).const_mul (-(1 / 6 : ℝ))).sub
      (tendsto_const_div_pow_zero (1 / 36 : ℝ) (n := 6) (by norm_num))
    rw [mul_zero, sub_zero] at htot
    exact htot.congr fun t ↦ by dsimp [g]; ring
  exact ⟨integrableOn_Ioi_deriv_of_nonneg hcont hderiv hnonneg htend,
    by rw [integral_Ioi_of_hasDerivAt_of_nonneg hcont hderiv hnonneg htend]; dsimp [g]; ring⟩

/-- Large-`x` asymptotic expansion of `(3 * x^2 - 6 * x + 2) * exactScalarOuterF x` to order
`O(log x / x^4)`, exhibiting the exact `-(1 / 8) * (Real.log x / x^3)` non-polynomial tail. -/
theorem exactScalarOuterF_asymptotic :
    (fun x ↦ (3 * x ^ 2 - 6 * x + 2) * exactScalarOuterF x -
        (-3 / 4 * x + 1 / 4 - 1 / (4 * x) - 5 / (8 * x ^ 2) -
          (1 / 8) * Real.log x / x ^ 3 - (557 / 480 + (1 / 8) * Real.log 2) / x ^ 3)) =O[atTop]
      (fun x ↦ Real.log x / x ^ 4) := by
  refine IsBigO.of_bound 2650 ((eventually_ge_atTop (4 : ℝ)).mono fun x hx4 ↦ ?_)
  have hx0 : 0 < x := by linarith
  have hx2 : 2 ≤ x := by linarith
  have hlog1 : 1 < Real.log x := one_lt_log_of_four_le hx4
  have hlog_pos : 0 < Real.log x := zero_lt_one.trans hlog1
  have hlog2_le : Real.log 2 ≤ Real.log x := Real.log_le_log two_pos (by linarith)
  let V' : ℝ → ℝ := fun t ↦ 1 / (4 * t ^ 2) + 5 / (6 * t ^ 3) + 9 / (4 * t ^ 4) +
    103 / (18 * t ^ 5) + ((5 / 24) * Real.log t + (1315 / 96 + (5 / 24) * Real.log 2)) / t ^ 6
  let f : ℝ → ℝ := fun t ↦ scalarInnerGs (Real.sqrt (1 - 2 / t)) /
    (t * (t - 2) * (3 * t ^ 2 - 6 * t + 2) ^ 2)
  have hint_diff : IntegrableOn (fun t ↦ V' t - f t) (Ioi x) := by
    have hcont_V' : ContinuousOn V' (Ioi x) := fun t ht ↦ by
      have ht0 : 0 < t := by linarith [hx4.trans (mem_Ioi.mp ht).le]
      exact (by dsimp [V']; fun_prop (disch := positivity) : ContinuousAt V' t).continuousWithinAt
    refine ((integral_Ioi_log_div_pow_seven hx4).1.const_mul 4500).mono'
      ((hcont_V'.sub
        (continuousOn_scalarOuter_integrand.mono (Ioi_subset_Ioi hx2))).aestronglyMeasurable
        measurableSet_Ioi)
      ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ ?_)
    rw [Real.norm_eq_abs, abs_sub_comm]
    exact abs_integrand_sub_asymp_le (hx4.trans (mem_Ioi.mp ht).le)
  have hF_diff : exactScalarOuterF x - exactScalarOuterAsymp x = ∫ t in Ioi x, (V' t - f t) := by
    have hV_tend : Tendsto exactScalarOuterAsymp atTop (𝓝 0) := by
      have hp5 : Tendsto (fun t : ℝ ↦ (-(1 / 24) * Real.log t - 1319 / 480 -
          (1 / 24) * Real.log 2) / t ^ 5) atTop (𝓝 0) := by
        have htot := ((tendsto_log_div_pow_zero (n :=
          5) (by norm_num)).const_mul (-(1 / 24 : ℝ))).add
          (tendsto_const_div_pow_zero (-(1319 / 480) - (1 / 24) * Real.log 2) (n :=
            5) (by norm_num))
        rw [mul_zero, zero_add] at htot; exact htot.congr fun t ↦ by ring
      have htot := ((((tendsto_const_div_pow_zero (-(1 / 4 : ℝ)) (n := 1) one_ne_zero).add
        (tendsto_const_div_pow_zero (-(5 / 12 : ℝ)) (n := 2) (by norm_num))).add
        (tendsto_const_div_pow_zero (-(3 / 4 : ℝ)) (n := 3) (by norm_num))).add
        (tendsto_const_div_pow_zero (-(103 / 72 : ℝ)) (n := 4) (by norm_num))).add hp5
      rw [add_zero, add_zero, add_zero, add_zero] at htot
      exact htot.congr fun t ↦ by rw [exactScalarOuterAsymp]; ring
    have hint_V' : IntegrableOn V' (Ioi x) :=
      (hint_diff.add (integrableOn_scalarInnerGs hx2)).congr_fun
        (fun t _ ↦ sub_add_cancel (V' t) (f t)) measurableSet_Ioi
    have hV_int : ∫ t in Ioi x, V' t = -exactScalarOuterAsymp x := by
      have hv := integral_Ioi_of_hasDerivAt_of_tendsto'
        (fun t ht ↦ hasDerivAt_exactScalarOuterAsymp (by linarith [hx4.trans (mem_Ici.mp ht)]))
        hint_V' hV_tend
      linarith
    rw [exactScalarOuterF_def, integral_sub hint_V' (integrableOn_scalarInnerGs hx2), hV_int]; ring
  have hF_bd : |exactScalarOuterF x - exactScalarOuterAsymp x| ≤ 875 * (Real.log x / x ^ 6) := by
    have hnorm := norm_integral_le_integral_norm (f := fun t ↦ V' t - f t) (μ :=
      volume.restrict (Ioi x))
    rw [Real.norm_eq_abs] at hnorm
    have hle : ∫ t in Ioi x, ‖V' t - f t‖ ≤ ∫ t in Ioi x, 4500 * (Real.log t / t ^ 7) := by
      refine integral_mono_ae hint_diff.norm ((integral_Ioi_log_div_pow_seven hx4).1.const_mul 4500)
        ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ ?_)
      dsimp only; rw [Real.norm_eq_abs, abs_sub_comm]
      exact abs_integrand_sub_asymp_le (hx4.trans (mem_Ioi.mp ht).le)
    rw [integral_const_mul, (integral_Ioi_log_div_pow_seven hx4).2] at hle
    have h61 : 6 * Real.log x + 1 ≤ 7 * Real.log x := by linarith
    calc |exactScalarOuterF x - exactScalarOuterAsymp x|
        = |∫ t in Ioi x, V' t - f t| := by rw [hF_diff]
      _ ≤ 4500 * ((6 * Real.log x + 1) / (36 * x ^ 6)) := hnorm.trans hle
      _ ≤ 4500 * ((7 * Real.log x) / (36 * x ^ 6)) := by gcongr
      _ = 875 * (Real.log x / x ^ 6) := by ring
  have hid : (3 * x ^ 2 - 6 * x + 2) * exactScalarOuterF x -
      (-3 / 4 * x + 1 / 4 - 1 / (4 * x) - 5 / (8 * x ^ 2) -
        (1 / 8) * Real.log x / x ^ 3 - (557 / 480 + (1 / 8) * Real.log 2) / x ^ 3) =
      (3 * x ^ 2 - 6 * x + 2) * (exactScalarOuterF x - exactScalarOuterAsymp x) +
        (Real.log x / 4 + Real.log 2 / 4 + 9811 / 720) / x ^ 4 +
        (-Real.log x / 12 - 1319 / 240 - Real.log 2 / 12) / x ^ 5 := by
    rw [exactScalarOuterAsymp]; field_simp [hx0.ne']; ring
  have h1 : |(3 * x ^ 2 - 6 * x + 2) * (exactScalarOuterF x - exactScalarOuterAsymp x)| ≤
      2625 * (Real.log x / x ^ 4) := by
    rw [abs_mul]
    calc |3 * x ^ 2 - 6 * x + 2| * |exactScalarOuterF x - exactScalarOuterAsymp x|
        ≤ (3 * x ^ 2) * (875 * (Real.log x / x ^ 6)) :=
          mul_le_mul (abs_le.mpr ⟨by nlinarith, by nlinarith⟩) hF_bd (abs_nonneg _) (by positivity)
      _ = 2625 * (Real.log x / x ^ 4) := by field_simp [hx0.ne']; ring
  have h2 : |(Real.log x / 4 + Real.log 2 / 4 + 9811 / 720) / x ^ 4| ≤
      15 * (Real.log x / x ^ 4) := by
    rw [abs_div, abs_of_pos (pow_pos hx0 4), div_le_iff₀ (pow_pos hx0 4)]
    have hbd : |Real.log x / 4 + Real.log 2 / 4 + 9811 / 720| ≤ 15 * Real.log x :=
      abs_le.mpr ⟨by linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)], by linarith⟩
    calc _ ≤ 15 * Real.log x := hbd
      _ = 15 * (Real.log x / x ^ 4) * x ^ 4 := by field_simp [hx0.ne']
  have h3 : |(-Real.log x / 12 - 1319 / 240 - Real.log 2 / 12) / x ^ 5| ≤
      10 * (Real.log x / x ^ 4) := by
    rw [abs_div, abs_of_pos (pow_pos hx0 5), div_le_iff₀ (pow_pos hx0 5)]
    have hbd : |-Real.log x / 12 - 1319 / 240 - Real.log 2 / 12| ≤ 10 * Real.log x :=
      abs_le.mpr ⟨by linarith, by linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]⟩
    calc _ ≤ 10 * Real.log x := hbd
      _ ≤ 10 * Real.log x * x := le_mul_of_one_le_right (by positivity) (by linarith)
      _ = 10 * (Real.log x / x ^ 4) * x ^ 5 := by field_simp [hx0.ne']
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (div_pos hlog_pos (pow_pos hx0 4)), hid]
  linarith [abs_add_le ((3 * x ^ 2 - 6 * x + 2) * (exactScalarOuterF x - exactScalarOuterAsymp x) +
    (Real.log x / 4 + Real.log 2 / 4 + 9811 / 720) / x ^ 4)
    ((-Real.log x / 12 - 1319 / 240 - Real.log 2 / 12) / x ^ 5),
    abs_add_le ((3 * x ^ 2 - 6 * x + 2) * (exactScalarOuterF x - exactScalarOuterAsymp x))
    ((Real.log x / 4 + Real.log 2 / 4 + 9811 / 720) / x ^ 4)]

private lemma not_isLittleO_sum_pow_add_log : ∀ (n : ℕ) (a : ℕ → ℝ) {cLog : ℝ}, cLog ≠ 0 →
    ¬ ((fun x ↦ (∑ i ∈ Finset.range n, a i * x ^ i) + cLog * Real.log x) =o[atTop] Real.log)
  | 0, _a, _c, hc, h => by
    rcases ((isLittleO_iff.mp (by simpa using h) (half_pos (abs_pos.mpr hc))).and
      (Ici_mem_atTop (4 : ℝ))).exists with ⟨x, hbd, hx4⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos
      (by linarith [one_lt_log_of_four_le hx4] : 0 < Real.log x)] at hbd
    nlinarith [one_lt_log_of_four_le hx4, abs_pos.mpr hc]
  | 1, a, _c, hc, h => not_isLittleO_sum_pow_add_log 0 a hc
    (by simpa using h.sub ((isLittleO_const_id_atTop (a 0)).comp_tendsto Real.tendsto_log_atTop))
  | n + 2, a, cLog, hc, h => by
    have hsplit : (fun x ↦ a (n + 1) * x ^ (n + 1) + ((∑ i ∈ Finset.range (n + 1), a i * x ^ i)
        + cLog * Real.log x)) =o[atTop] Real.log := h.congr' (Eventually.of_forall fun x ↦ by
      dsimp only; rw [Finset.sum_range_succ]; ring) .rfl
    have hsum : (fun x : ℝ ↦ ∑ i ∈ Finset.range (n + 1), a i * x ^ i) =o[atTop]
        (fun x : ℝ ↦ x ^ (n + 1)) := (IsLittleO.sum fun i hi ↦ (isLittleO_pow_pow_atTop_of_lt
      (Finset.mem_range.mp hi)).const_mul_left (a i)).congr' (Eventually.of_forall fun _ ↦
      by simp) .rfl
    have hlog_pow : Real.log =o[atTop] (fun x : ℝ ↦ x ^ (n + 1)) :=
      (isLittleO_log_rpow_atTop (by positivity : (0 : ℝ) < (n + 1 : ℕ))).congr' .rfl
        ((eventually_gt_atTop (0 : ℝ)).mono fun x _ ↦ by dsimp only; rw [Real.rpow_natCast])
    have hpow : (fun x : ℝ ↦ a (n + 1) * x ^ (n + 1)) =o[atTop] (fun x : ℝ ↦ x ^ (n + 1)) := by
      simpa using (hsplit.trans hlog_pow).sub (hsum.add (hlog_pow.const_mul_left cLog))
    have han : a (n + 1) = 0 := tendsto_const_nhds_iff.mp (hpow.tendsto_div_nhds_zero.congr'
      ((eventually_ge_atTop (1 : ℝ)).mono fun x hx ↦
        mul_div_cancel_right₀ _ (pow_ne_zero (n + 1) (by linarith))))
    exact not_isLittleO_sum_pow_add_log (n + 1) a hc (hsplit.congr' (Eventually.of_forall fun x ↦
      by dsimp only; rw [han, zero_mul, zero_add]) .rfl)

/-- Non-cancellation of the `-(A * M^3 / 8) * (log r / r^3)` asymptotic tail when `A ≠ 0`: no
Laurent polynomial in `r` matches `exactScalarSol A M c1 c2` to `o(log r / r^3)` as `r → ∞`. -/
theorem no_laurent_cancel_exactScalarSol {A M : ℝ} (hA : A ≠ 0) (hM : 0 < M)
    (c1 c2 a2 a1 a0 am1 am2 am3 : ℝ) :
    ¬ ((fun r ↦ exactScalarSol A M c1 c2 r -
        (a2 * r ^ 2 + a1 * r + a0 + am1 / r + am2 / r ^ 2 + am3 / r ^ 3)) =o[atTop]
        (fun r ↦ Real.log r / r ^ 3)) := by
  intro hcand
  have htend : Tendsto (fun r ↦ r / M) atTop atTop := by
    simpa [div_eq_mul_inv] using (tendsto_id.atTop_mul_const (inv_pos.mpr hM))
  have hasymp_r := exactScalarOuterF_asymptotic.comp_tendsto htend
  have hlog_ratio : (fun r ↦ Real.log (r / M) / (r / M) ^ 4) =o[atTop] (fun r ↦ Real.log r / r ^ 3)
    := by
    have h1 : (fun r ↦ Real.log (r / M) / (r / M) ^ 4) =O[atTop] (fun r ↦ Real.log r / r ^ 4) := by
      refine IsBigO.of_bound (2 * M ^ 4)
        ((eventually_ge_atTop (max 4 (max M M⁻¹))).mono fun r hr ↦ ?_)
      have hr4 : 4 ≤ r := (le_max_left 4 _).trans hr
      have hrM : M ≤ r := (le_max_left M M⁻¹).trans ((le_max_right 4 _).trans hr)
      have hrMi : M⁻¹ ≤ r := (le_max_right M M⁻¹).trans ((le_max_right 4 _).trans hr)
      have hr0 : 0 < r := by linarith
      have hlog1 : 1 < Real.log r := one_lt_log_of_four_le hr4
      have hlog_rm : |Real.log (r / M)| ≤ 2 * Real.log r := by
        rw [Real.log_div hr0.ne' hM.ne']
        have hM_le : |Real.log M| ≤ Real.log r := by
          by_cases hM1 : 1 ≤ M
          · rw [abs_of_nonneg (Real.log_nonneg hM1)]; exact Real.log_le_log hM hrM
          · push Not at hM1
            rw [abs_of_nonpos (Real.log_nonpos hM.le hM1.le), ← Real.log_inv]
            exact Real.log_le_log (inv_pos.mpr hM) hrMi
        exact (abs_sub _ _).trans (by rw [abs_of_pos (by linarith)]; linarith)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < (r / M) ^ 4),
        abs_of_pos (div_pos (by linarith) (pow_pos hr0 4)),
        show (r / M) ^ 4 = r ^ 4 / M ^ 4 by ring, div_div_eq_mul_div]
      calc |Real.log (r / M)| * M ^ 4 / r ^ 4
          ≤ (2 * Real.log r) * M ^ 4 / r ^ 4 := by gcongr
        _ = 2 * M ^ 4 * (Real.log r / r ^ 4) := by ring
    exact h1.trans_isLittleO (((isBigO_refl (fun r : ℝ ↦ Real.log r / r ^ 4) atTop).mul_isLittleO
      (isLittleO_const_id_atTop (1 : ℝ))).congr' (Eventually.of_forall fun _ ↦ by simp)
      ((eventually_ge_atTop (1 : ℝ)).mono fun r hr ↦ by
        simp only [id_eq]; field_simp [show r ≠ 0 by linarith]))
  have hasymp_o := (hasymp_r.trans_isLittleO hlog_ratio).const_mul_left A
  have hQ2_o : (fun r ↦ c2 * scalarQ2Mode M r) =o[atTop] (fun r ↦ Real.log r / r ^ 3) :=
    (((scalarQ2Mode_isBigO_inv_cube hM).const_mul_left c2).mul_isLittleO
      ((isLittleO_const_id_atTop (1 : ℝ)).comp_tendsto Real.tendsto_log_atTop)).congr'
      (Eventually.of_forall fun _ ↦ by simp)
      (Eventually.of_forall fun _ ↦ by simp only [Function.comp_def, id_eq]; ring)
  let cLog : ℝ := -(A * M ^ 3 / 8)
  have hcLog : cLog ≠ 0 :=
    neg_ne_zero.mpr (div_ne_zero (mul_ne_zero hA (pow_pos hM 3).ne') (by norm_num))
  let coef : ℕ → ℝ := fun
    | 0 => A * M ^ 3 * (Real.log M / 8 - 557 / 480 - Real.log 2 / 8) - am3
    | 1 => -(5 * A * M ^ 2 / 8) - am2
    | 2 => -(A * M / 4) - am1
    | 3 => c1 + A / 4 - a0
    | 4 => -(3 * c1 / M) - 3 * A / (4 * M) - a1
    | 5 => 3 * c1 / (2 * M ^ 2) - a2
    | _ + 6 => 0
  exact not_isLittleO_sum_pow_add_log 6 coef hcLog (((isBigO_refl (fun r : ℝ ↦ r ^ 3)
    atTop).mul_isLittleO ((hcand.sub hasymp_o).sub hQ2_o)).congr'
    ((eventually_ge_atTop (1 : ℝ)).mono fun r hr ↦ by
      have hr0 : r ≠ 0 := by linarith
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      dsimp [coef, cLog]
      rw [exactScalarSol_def, chi0Mode_def, Real.log_div hr0 hM.ne']
      field_simp [hr0, hM.ne']; ring)
    ((eventually_ge_atTop (1 : ℝ)).mono fun r hr ↦ by field_simp [show r ≠ 0 by linarith]))

/-- Specialization of `no_laurent_cancel_exactScalarSol` to `A = 1, M = 1`. -/
theorem no_laurent_cancel_exactScalarSol_one (c1 c2 a2 a1 a0 am1 am2 am3 : ℝ) :
    ¬ ((fun x ↦ exactScalarSol 1 1 c1 c2 x -
        (a2 * x ^ 2 + a1 * x + a0 + am1 / x + am2 / x ^ 2 + am3 / x ^ 3)) =o[atTop]
        (fun x ↦ Real.log x / x ^ 3)) :=
  no_laurent_cancel_exactScalarSol one_ne_zero one_pos c1 c2 a2 a1 a0 am1 am2 am3

end Papers.arxiv_2605_03025
end
end
