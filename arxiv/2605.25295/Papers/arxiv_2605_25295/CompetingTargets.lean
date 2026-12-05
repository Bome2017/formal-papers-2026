module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emmanuel Akame Mfoumou, David Holcman,
   "Accelerated Simulation Algorithms for Extreme First-Passage Problems with General Emission
   Profiles", arXiv:2605.25295, https://arxiv.org/abs/2605.25295v1, DOI:
   https://doi.org/10.1098/rspa.2025.0990. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Papers.arxiv_2605_25295.ShortTimeSurvival

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Competing Targets: 1D Two-Target Splitting Probability and Boundary-Layer Asymptotics

Exact 1D two-target splitting integral, symmetry at equal distances, asymptotic splitting function
`splittingProbAsymp`, Heaviside limit, arbitrary-order Appendix C Gamma expansions (`λ < 1` and
`λ > 1`), and logistic boundary-layer limit (`λ → 1`) under standard Lean axioms for
`arXiv:2605.25295` (Section 7, lines 796–874; Appendix C, lines 917–960).
-/

public section

namespace Papers.arxiv_2605_25295

open Asymptotics Filter Finset MeasureTheory Set
open scoped Topology

/-! ### 1. Exact 1D Two-Target Splitting Integral and Symmetry -/

/-- Exact 1D two-target splitting integral `Pr(τ₁ⁿ < τ₂ⁿ)` from short-time exit laws. -/
noncomputable def splittingIntegralExact (n : ℕ) (D a₁ a₂ : ℝ) : ℝ :=
  ∫ s in Set.Ioi 0, Real.exp (-(n : ℝ) * (shortTimeExit1D D a₂ s + shortTimeExit1D D a₁ s)) *
    ((n : ℝ) * Real.sqrt (4 * D * s) / (a₁ * Real.sqrt Real.pi) *
      (1 / (2 * s) + a₁ ^ 2 / (4 * D * s ^ 2)) * Real.exp (-a₁ ^ 2 / (4 * D * s)))
theorem splittingIntegralExact_def (n : ℕ) (D a₁ : ℝ) :
    splittingIntegralExact n D a₁ = fun a₂ ↦ ∫ s in Set.Ioi 0,
      Real.exp (-(n : ℝ) * (shortTimeExit1D D a₂ s + shortTimeExit1D D a₁ s)) *
        ((n : ℝ) * Real.sqrt (4 * D * s) / (a₁ * Real.sqrt Real.pi) *
          (1 / (2 * s) + a₁ ^ 2 / (4 * D * s ^ 2)) * Real.exp (-a₁ ^ 2 / (4 * D * s))) := (rfl)
@[simp] theorem splittingIntegralExact_apply (n : ℕ) (D a₁ a₂ : ℝ) :
    splittingIntegralExact n D a₁ a₂ = ∫ s in Set.Ioi 0,
      Real.exp (-(n : ℝ) * (shortTimeExit1D D a₂ s + shortTimeExit1D D a₁ s)) *
        ((n : ℝ) * Real.sqrt (4 * D * s) / (a₁ * Real.sqrt Real.pi) *
          (1 / (2 * s) + a₁ ^ 2 / (4 * D * s ^ 2)) * Real.exp (-a₁ ^ 2 / (4 * D * s))) := (rfl)

/-- Dimensionless `u`-variable representation of the 1D two-target splitting integral. -/
noncomputable def splittingIntegralU (n : ℕ) (a₁ a₂ : ℝ) : ℝ :=
  ((n : ℝ) / Real.sqrt Real.pi) * ∫ u in Set.Ioi 0,
    Real.exp (-((n : ℝ) / Real.sqrt Real.pi) * (Real.sqrt u * Real.exp (-1 / u) +
      (a₁ / a₂) * Real.sqrt u * Real.exp (-a₂ ^ 2 / (a₁ ^ 2 * u)))) *
      Real.exp (-1 / u) * Real.sqrt u * (1 / (2 * u) + 1 / u ^ 2)
theorem splittingIntegralU_def (n : ℕ) (a₁ : ℝ) :
    splittingIntegralU n a₁ = fun a₂ ↦ ((n : ℝ) / Real.sqrt Real.pi) * ∫ u in Set.Ioi 0,
      Real.exp (-((n : ℝ) / Real.sqrt Real.pi) * (Real.sqrt u * Real.exp (-1 / u) +
        (a₁ / a₂) * Real.sqrt u * Real.exp (-a₂ ^ 2 / (a₁ ^ 2 * u)))) *
        Real.exp (-1 / u) * Real.sqrt u * (1 / (2 * u) + 1 / u ^ 2) := (rfl)
@[simp] theorem splittingIntegralU_apply (n : ℕ) (a₁ a₂ : ℝ) :
    splittingIntegralU n a₁ a₂ = ((n : ℝ) / Real.sqrt Real.pi) * ∫ u in Set.Ioi 0,
      Real.exp (-((n : ℝ) / Real.sqrt Real.pi) * (Real.sqrt u * Real.exp (-1 / u) +
        (a₁ / a₂) * Real.sqrt u * Real.exp (-a₂ ^ 2 / (a₁ ^ 2 * u)))) *
        Real.exp (-1 / u) * Real.sqrt u * (1 / (2 * u) + 1 / u ^ 2) := (rfl)

/-- Derivative identity for `-exp (-n * shortTimeExit1D D a₁ s)` on `(0, ∞)`. -/
theorem hasDerivAt_neg_exp_shortTimeExit1D (n : ℕ) {D a₁ s : ℝ} (hD : 0 < D) (hs : 0 < s) :
    HasDerivAt (fun s ↦ -Real.exp (-(n : ℝ) * shortTimeExit1D D a₁ s))
      ((n : ℝ) * Real.sqrt (4 * D * s) / (a₁ * Real.sqrt Real.pi) *
        (1 / (2 * s) + a₁ ^ 2 / (4 * D * s ^ 2)) * Real.exp (-a₁ ^ 2 / (4 * D * s)) *
        Real.exp (-(n : ℝ) * shortTimeExit1D D a₁ s)) s :=
  (((hasDerivAt_shortTimeExit1D (δ := a₁) hD hs).const_mul (-(n : ℝ))).exp.neg).congr_deriv
    (by rw [shortTimeExit1D_of_pos hs]; ring)

private noncomputable def exactSplitIntegrand (n : ℕ) (D a₁ a₂ s : ℝ) : ℝ :=
  Real.exp (-(n : ℝ) * (shortTimeExit1D D a₂ s + shortTimeExit1D D a₁ s)) *
    ((n : ℝ) * Real.sqrt (4 * D * s) / (a₁ * Real.sqrt Real.pi) *
      (1 / (2 * s) + a₁ ^ 2 / (4 * D * s ^ 2)) * Real.exp (-a₁ ^ 2 / (4 * D * s)))

/-- Change of variables `u = 4 D s / a₁²` equating `splittingIntegralExact` and
`splittingIntegralU`. -/
theorem splittingIntegralExact_eq_splittingIntegralU (n : ℕ) {D a₁ a₂ : ℝ} (hD : 0 < D)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) :
    splittingIntegralExact n D a₁ a₂ = splittingIntegralU n a₁ a₂ := by
  let c : ℝ := a₁ ^ 2 / (4 * D); have hc : 0 < c := by positivity
  have hscale := integral_comp_mul_left_Ioi' (exactSplitIntegrand n D a₁ a₂) 0 hc
  dsimp only [exactSplitIntegrand] at hscale; rw [mul_zero, smul_eq_mul] at hscale
  rw [splittingIntegralExact_apply, splittingIntegralU_apply, ← hscale, ← integral_const_mul,
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
  have hpi := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  rw [shortTimeExit1D_of_pos (mul_pos hc hu), shortTimeExit1D_of_pos (mul_pos hc hu),
    show Real.sqrt (4 * D * (c * u)) = a₁ * Real.sqrt u by
      rw [show 4 * D * (c * u) = a₁ ^ 2 * u by dsimp [c]; field_simp [hD.ne'],
        Real.sqrt_mul (sq_nonneg a₁), Real.sqrt_sq ha₁.le],
    show -a₁ ^ 2 / (4 * D * (c * u)) = -1 / u by dsimp [c]; field_simp [hD.ne', ha₁.ne', hu.ne'],
    show -a₂ ^ 2 / (4 * D * (c * u)) = -a₂ ^ 2 / (a₁ ^ 2 * u) by
      dsimp [c]; field_simp [hD.ne', ha₁.ne', hu.ne'],
    show -(n : ℝ) * (a₁ * Real.sqrt u / (a₂ * Real.sqrt Real.pi) * Real.exp (-a₂ ^ 2 /
      (a₁ ^ 2 * u)) + a₁ * Real.sqrt u / (a₁ * Real.sqrt Real.pi) * Real.exp (-1 / u)) =
      -((n : ℝ) / Real.sqrt Real.pi) * (Real.sqrt u * Real.exp (-1 / u) + a₁ / a₂ * Real.sqrt u *
      Real.exp (-a₂ ^ 2 / (a₁ ^ 2 * u))) by field_simp [ha₁.ne', ha₂.ne', hpi]; ring]
  dsimp [c]; field_simp [hD.ne', ha₁.ne', hu.ne', hpi]

private lemma exactSplitIntegrand_continuousOn (n : ℕ) {D a₁ a₂ : ℝ} (hD : 0 < D)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) : ContinuousOn (exactSplitIntegrand n D a₁ a₂) (Set.Ioi 0) :=
  (Real.continuous_exp.comp (continuous_const.mul ((continuous_shortTimeExit1D hD ha₂).add
    (continuous_shortTimeExit1D hD ha₁)))).continuousOn.mul (ContinuousOn.mul (ContinuousOn.mul
      ((continuous_const.mul (continuous_const.mul continuous_id).sqrt).div_const _).continuousOn
      ((continuousOn_const.div (continuousOn_const.mul continuousOn_id) fun _ (hs : 0 < _) ↦
        mul_ne_zero two_ne_zero hs.ne').add (continuousOn_const.div (continuousOn_const.mul
        (continuousOn_id.pow 2)) fun _ (hs : 0 < _) ↦ mul_ne_zero (mul_ne_zero four_ne_zero
          hD.ne') (pow_ne_zero 2 hs.ne')))) ((continuousOn_const.div (continuousOn_const.mul
        continuousOn_id) fun _ (hs : 0 < _) ↦ mul_ne_zero (mul_ne_zero four_ne_zero hD.ne')
        hs.ne').rexp))

/-- Complementarity `splittingIntegralExact n D a₁ a₂ + splittingIntegralExact n D a₂ a₁ = 1`
for positive `n, D, a₁, a₂`. -/
theorem splittingIntegralExact_add_symm {n : ℕ} (hn : 0 < n) {D a₁ a₂ : ℝ} (hD : 0 < D)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) :
    splittingIntegralExact n D a₁ a₂ + splittingIntegralExact n D a₂ a₁ = 1 := by
  let f₁ := exactSplitIntegrand n D a₁ a₂; let f₂ := exactSplitIntegrand n D a₂ a₁
  let g : ℝ → ℝ := fun s ↦ -(Real.exp (-(n : ℝ) * shortTimeExit1D D a₁ s) *
    Real.exp (-(n : ℝ) * shortTimeExit1D D a₂ s))
  have hg_cont : ContinuousWithinAt g (Set.Ici 0) 0 := ((Real.continuous_exp.comp
    (continuous_const.mul (continuous_shortTimeExit1D hD ha₁))).mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_shortTimeExit1D hD ha₂)))).neg.continuousWithinAt
  have hg_deriv : ∀ s ∈ Set.Ioi 0, HasDerivAt g (f₁ s + f₂ s) s := fun s hs ↦ by
    let hd a := ((hasDerivAt_shortTimeExit1D (δ := a) hD hs).const_mul (-(n : ℝ))).exp
    refine ((hd a₁).mul (hd a₂)).neg.congr_deriv ?_
    dsimp [f₁, f₂, exactSplitIntegrand]; rw [shortTimeExit1D_of_pos hs, shortTimeExit1D_of_pos hs]
    simp only [mul_add, Real.exp_add]; ring
  have hnn : ∀ a b : ℝ, 0 < a → ∀ s ∈ Set.Ioi (0 : ℝ), 0 ≤ exactSplitIntegrand n D a b s :=
    fun _ _ ha s (hs : 0 < s) ↦ by dsimp [exactSplitIntegrand]; positivity
  have hlim : ∀ {a : ℝ}, 0 < a → Tendsto (fun s ↦ Real.exp (-(n : ℝ) * shortTimeExit1D D a s))
      atTop (𝓝 0) := fun ha ↦ Real.tendsto_exp_atBot.comp ((tendsto_neg_atTop_atBot.comp
    ((tendsto_shortTimeExit1D_atTop hD ha).const_mul_atTop (Nat.cast_pos.mpr hn))).congr
    fun _ ↦ by dsimp; ring)
  have hg_lim : Tendsto g atTop (𝓝 0) := by simpa [g] using ((hlim ha₁).mul (hlim ha₂)).neg
  have hg_nn : ∀ s ∈ Set.Ioi 0, 0 ≤ f₁ s + f₂ s :=
    fun s hs ↦ add_nonneg (hnn a₁ a₂ ha₁ s hs) (hnn a₂ a₁ ha₂ s hs)
  have hmono : ∀ {a b : ℝ}, 0 < a → 0 < b → (∀ s ∈ Set.Ioi 0,
      exactSplitIntegrand n D a b s ≤ f₁ s + f₂ s) →
      IntegrableOn (exactSplitIntegrand n D a b) (Set.Ioi 0) := fun ha hb hle ↦
    (integrableOn_Ioi_deriv_of_nonneg hg_cont hg_deriv hg_nn hg_lim).mono'
      ((exactSplitIntegrand_continuousOn n hD ha hb).aestronglyMeasurable measurableSet_Ioi)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
          rw [Real.norm_of_nonneg (hnn _ _ ha s hs)]; exact hle s hs)
  have hval := integral_Ioi_of_hasDerivAt_of_nonneg hg_cont hg_deriv hg_nn hg_lim
  rw [integral_add (hmono ha₁ ha₂ fun s hs ↦ le_add_of_nonneg_right (hnn a₂ a₁ ha₂ s hs))
      (hmono ha₂ ha₁ fun s hs ↦ le_add_of_nonneg_left (hnn a₁ a₂ ha₁ s hs)),
    show g 0 = -1 by simp [g], sub_neg_eq_add, zero_add] at hval
  simpa [splittingIntegralExact_apply, f₁, f₂, exactSplitIntegrand] using hval

/-- Exact symmetry at equal distances `a₁ = a₂ = a`: `splittingIntegralExact n D a a = 1 / 2`. -/
theorem splittingIntegralExact_self {n : ℕ} (hn : 0 < n) {D a : ℝ} (hD : 0 < D) (ha : 0 < a) :
    splittingIntegralExact n D a a = 1 / 2 := by
  linarith [splittingIntegralExact_add_symm hn hD ha ha]

/-! ### 2. Euler-Gamma Integrals and Global Alternating Taylor Remainder Bound -/

private lemma integrableOn_Ioi_rpow_mul_exp_neg_mul_of_gt {p c : ℝ} (hp : -1 < p) (hc : 0 < c) :
    IntegrableOn (fun u ↦ u ^ p * Real.exp (-c * u)) (Set.Ioi 0) := by
  have hcomp := (integrableOn_Ioi_comp_mul_left_iff (fun x : ℝ ↦ Real.exp (-x) * x ^ p) 0 hc).mpr
    (by simpa [mul_zero, add_sub_cancel_right] using
      Real.GammaIntegral_convergent (s := p + 1) (by linarith))
  refine IntegrableOn.congr_fun (hcomp.const_mul (c ^ p)⁻¹) (fun u (hu : 0 < u) ↦ ?_)
    measurableSet_Ioi
  rw [Real.mul_rpow hc.le hu.le, neg_mul]; field_simp [(Real.rpow_pos_of_pos hc p).ne']

private lemma integral_Ioi_rpow_mul_exp_neg_mul_of_gt {p c : ℝ} (hp : -1 < p) (hc : 0 < c) :
    ∫ u in Set.Ioi 0, u ^ p * Real.exp (-c * u) = Real.Gamma (p + 1) / c ^ (p + 1) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := p + 1) (r := c) (by linarith) hc
  simp only [add_sub_cancel_right, ← neg_mul] at h
  rw [h, Real.div_rpow zero_le_one hc.le, Real.one_rpow, one_div, mul_comm, ← div_eq_mul_inv]

/-- Euler-Gamma integral identity `∫₀^∞ u^p exp(-c u) du = Γ(p + 1) / c^(p + 1)`. -/
theorem integral_Ioi_rpow_mul_exp_neg_mul {p c : ℝ} (hp : 0 < p) (hc : 0 < c) :
    ∫ u in Set.Ioi 0, u ^ p * Real.exp (-c * u) = Real.Gamma (p + 1) / c ^ (p + 1) :=
  integral_Ioi_rpow_mul_exp_neg_mul_of_gt (by linarith) hc

private lemma integrableOn_Ioi_rpow_mul_exp_neg_mul_rpow_of_gt {r c k : ℝ} (hr : 0 < r)
    (hc : 0 < c) (hk : -1 < k) :
    IntegrableOn (fun v ↦ v ^ k * Real.exp (-c * v ^ r)) (Set.Ioi 0) := by
  have hk1 : 0 < k + 1 := by linarith
  refine IntegrableOn.congr_fun ((integrableOn_Ioi_comp_rpow_iff' (fun u ↦ u ^ ((k + 1) / r - 1) *
    Real.exp (-c * u)) hr.ne').mpr (integrableOn_Ioi_rpow_mul_exp_neg_mul_of_gt
    (by linarith [div_pos hk1 hr]) hc)) (fun v (hv : 0 < v) ↦ ?_) measurableSet_Ioi
  dsimp only [smul_eq_mul]; rw [← Real.rpow_mul hv.le, ← mul_assoc, ← Real.rpow_add hv,
    show r - 1 + r * ((k + 1) / r - 1) = k by field_simp [hr.ne']; ring]

/-- Power-substituted Euler-Gamma integral
`∫₀^∞ v^k exp(-c v^r) dv = (1/r) Γ((k+1)/r) / c^((k+1)/r)`. -/
theorem integral_Ioi_rpow_mul_exp_neg_mul_rpow {r c k : ℝ} (hr : 0 < r) (hc : 0 < c)
    (hk : 0 ≤ k) : ∫ v in Set.Ioi 0, v ^ k * Real.exp (-c * v ^ r) =
      (1 / r) * Real.Gamma ((k + 1) / r) / c ^ ((k + 1) / r) := by
  have hk1 : 0 < k + 1 := by linarith
  have hcomp := integral_comp_rpow_Ioi_of_pos
    (g := fun u ↦ u ^ ((k + 1) / r - 1) * Real.exp (-c * u)) hr
  have hL : (∫ v in Set.Ioi 0, (r * v ^ (r - 1)) • ((v ^ r) ^ ((k + 1) / r - 1) *
      Real.exp (-c * v ^ r))) = r * ∫ v in Set.Ioi 0, v ^ k * Real.exp (-c * v ^ r) := by
    rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioi fun v hv ↦ ?_
    dsimp only [smul_eq_mul]; rw [← Real.rpow_mul hv.le, show r * v ^ (r - 1) * (v ^ (r *
      ((k + 1) / r - 1)) * Real.exp (-c * v ^ r)) = r * (v ^ (r - 1) * v ^ (r * ((k + 1) / r -
      1)) * Real.exp (-c * v ^ r)) by ring, ← Real.rpow_add hv,
      show r - 1 + r * ((k + 1) / r - 1) = k by field_simp [hr.ne']; ring]
  rw [hL, integral_Ioi_rpow_mul_exp_neg_mul_of_gt (by linarith [div_pos hk1 hr]) hc,
    show (k + 1) / r - 1 + 1 = (k + 1) / r by ring] at hcomp
  rw [← mul_right_inj' hr.ne', hcomp]; field_simp [hr.ne']

private lemma integral_Ioi_exp_neg_mul {c : ℝ} (hc : 0 < c) :
    ∫ u in Set.Ioi 0, Real.exp (-c * u) = 1 / c := by
  simpa using integral_Ioi_rpow_mul_exp_neg_mul_of_gt (p := 0) (by norm_num) hc

private lemma integral_exp_neg_mul_div_sqrt_pi {c : ℝ} (hc : 0 < c) :
    (1 / Real.sqrt Real.pi) * ∫ u in Set.Ioi 0, Real.exp (-(c / Real.sqrt Real.pi) * u) =
      1 / c := by
  have hpi := Real.sqrt_pos.mpr Real.pi_pos
  rw [integral_Ioi_exp_neg_mul (div_pos hc hpi)]; field_simp [hpi.ne']

private lemma nonneg_Ici_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} (hf0 : f 0 = 0)
    (hd : ∀ t : ℝ, HasDerivAt f (f' t) t) (hnn : ∀ t : ℝ, 0 ≤ t → 0 ≤ f' t)
    {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x := by
  have hm := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun t _ ↦ (hd t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hd t).differentiableAt.differentiableWithinAt)
    fun t ht ↦ by rw [interior_Ici] at ht; rw [(hd t).deriv]; exact hnn t ht.le
  simpa [hf0] using hm (Set.mem_Ici.mpr le_rfl) hx hx

private noncomputable def taylorRem (m : ℕ) (t : ℝ) : ℝ :=
  (-1 : ℝ) ^ (m + 1) * (Real.exp (-t) - ∑ k ∈ Finset.range (m + 1), (-t) ^ k / (k.factorial : ℝ))

private lemma exp_neg_taylor_alt_bounds (m : ℕ) : ∀ {x : ℝ}, 0 ≤ x →
    0 ≤ taylorRem m x ∧ taylorRem m x ≤ x ^ (m + 1) / ((m + 1).factorial : ℝ) := by
  induction m with
  | zero =>
    intro x _; simp only [taylorRem, zero_add, pow_one, Finset.sum_range_one, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, Nat.factorial_one]
    exact ⟨by linarith [Real.exp_le_one_iff.mpr (by linarith : -x ≤ 0)],
      by linarith [Real.add_one_le_exp (-x)]⟩
  | succ m ih =>
    intro x hx
    have hS0 : taylorRem (m + 1) 0 = 0 := by simp [taylorRem, Finset.sum_range_succ']
    have hsum_d : ∀ t : ℝ, HasDerivAt (fun u ↦ ∑ k ∈ Finset.range (m + 2), (-u) ^ k /
        (k.factorial : ℝ)) (-(∑ k ∈ Finset.range (m + 1), (-t) ^ k / (k.factorial : ℝ))) t :=
      fun t ↦ by
        rw [show (fun u : ℝ ↦ ∑ k ∈ Finset.range (m + 2), (-u) ^ k / (k.factorial : ℝ)) = fun u ↦
            1 + ∑ k ∈ Finset.range (m + 1), (-u) ^ (k + 1) / ((k + 1).factorial : ℝ) by
            ext u; rw [Finset.sum_range_succ']; simp [add_comm]]
        have hd := (HasDerivAt.fun_sum (u := Finset.range (m + 1))
          (A := fun k u ↦ (-u) ^ (k + 1) / ((k + 1).factorial : ℝ))
          (A' := fun k ↦ -((-t) ^ k / (k.factorial : ℝ))) fun k _ ↦ by
            refine (((hasDerivAt_neg t).pow (k + 1)).div_const _).congr_deriv ?_
            rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
            field_simp [Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)]).const_add (1 : ℝ)
        simpa [Finset.sum_neg_distrib] using hd
    have hderiv : ∀ t : ℝ, HasDerivAt (taylorRem (m + 1)) (taylorRem m t) t := fun t ↦
      (((hasDerivAt_neg t).exp.sub (hsum_d t)).const_mul ((-1 : ℝ) ^ (m + 2))).congr_deriv
        (by dsimp [taylorRem]; rw [pow_succ (-1 : ℝ) (m + 1)]; ring)
    exact ⟨nonneg_Ici_of_hasDerivAt_nonneg hS0 hderiv (fun t ht ↦ (ih ht).1) hx,
      sub_nonneg.mp (nonneg_Ici_of_hasDerivAt_nonneg (by simp [hS0]) (fun t ↦
        (((hasDerivAt_pow (m + 2) t).div_const _).congr_deriv (by
          rw [show m + 2 - 1 = m + 1 from rfl, Nat.factorial_succ, Nat.cast_mul]
          field_simp [Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (m + 1))])).sub (hderiv t))
        (fun t ht ↦ sub_nonneg.mpr (ih ht).2) hx)⟩

private lemma isBigO_taylor_expansion {F S : ℕ → ℝ} {e C : ℝ} (m : ℕ) (a : ℕ → ℝ) (w : ℝ → ℝ)
    (x : ℕ → ℝ → ℝ) (ha : ∀ n ≥ 1, 0 ≤ a n) (hw : ∀ u ∈ Set.Ioi 0, 0 ≤ w u)
    (hx : ∀ n ≥ 1, ∀ u ∈ Set.Ioi 0, 0 ≤ x n u)
    (hp : ∀ n ≥ 1, IntegrableOn (fun u ↦ w u * Real.exp (-x n u)) (Set.Ioi 0))
    (ht : ∀ n ≥ 1, ∀ k : ℕ,
      IntegrableOn (fun u ↦ w u * ((-x n u) ^ k / (k.factorial : ℝ))) (Set.Ioi 0))
    (hF : ∀ n ≥ 1, F n = a n * ∫ u in Set.Ioi 0, w u * Real.exp (-x n u))
    (hS : ∀ n ≥ 1, S n = a n * ∑ k ∈ Finset.range (m + 1),
      ∫ u in Set.Ioi 0, w u * ((-x n u) ^ k / (k.factorial : ℝ)))
    (hrem : ∀ n ≥ 1, a n * ((-1 : ℝ) ^ (m + 1) * ∫ u in Set.Ioi 0,
      w u * ((-x n u) ^ (m + 1) / ((m + 1).factorial : ℝ))) = C * (n : ℝ) ^ (-e)) :
    (fun n : ℕ ↦ F n - S n) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-e)) := by
  refine IsBigO.of_bound C (eventually_ge_atTop 1 |>.mono fun n hn ↦ ?_)
  have hsum (u : ℝ) : ∑ k ∈ Finset.range (m + 1), w u * ((-x n u) ^ k / (k.factorial : ℝ)) =
      w u * ∑ k ∈ Finset.range (m + 1), (-x n u) ^ k / (k.factorial : ℝ) :=
    (Finset.mul_sum ..).symm
  have hs : IntegrableOn (fun u ↦ w u * ∑ k ∈ Finset.range (m + 1), (-x n u) ^ k /
      (k.factorial : ℝ)) (Set.Ioi 0) := IntegrableOn.congr_fun
    (integrable_finsetSum _ fun k _ ↦ ht n hn k) (fun u _ ↦ hsum u) measurableSet_Ioi
  have hr (u : ℝ) : (-1 : ℝ) ^ (m + 1) * (w u * ((-x n u) ^ (m + 1) /
      ((m + 1).factorial : ℝ))) = w u * (x n u ^ (m + 1) / ((m + 1).factorial : ℝ)) := by
    rw [mul_left_comm, ← mul_div_assoc, ← mul_pow, neg_one_mul, neg_neg]
  rw [hF n hn, hS n hn, ← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_nonneg (ha n hn)]
  refine (mul_le_mul_of_nonneg_left ?_ (ha n hn)).trans_eq ((hrem n hn).trans (by
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]))
  rw [← integral_finsetSum _ fun k _ ↦ ht n hn k, setIntegral_congr_fun measurableSet_Ioi
      fun u _ ↦ hsum u, ← integral_sub (hp n hn) hs, ← integral_const_mul,
    setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ hr u]
  refine (norm_integral_le_integral_norm _).trans (setIntegral_mono_on ((hp n hn).sub hs).norm
    (IntegrableOn.congr_fun ((ht n hn (m + 1)).const_mul ((-1 : ℝ) ^ (m + 1)))
      (fun u _ ↦ hr u) measurableSet_Ioi) measurableSet_Ioi fun u hu ↦ ?_)
  have h := exp_neg_taylor_alt_bounds m (hx n hn u hu); dsimp only [Pi.sub_apply]
  rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg (hw u hu), show |Real.exp (-x n u) -
      ∑ k ∈ Finset.range (m + 1), (-x n u) ^ k / (k.factorial : ℝ)| = taylorRem m (x n u) by
      rw [← abs_of_nonneg h.1]; dsimp [taylorRem]; simp [abs_mul]]
  exact mul_le_mul_of_nonneg_left h.2 (hw u hu)

private lemma isEquivalent_of_bigO_double_neg {f L : ℕ → ℝ} {α c₀ : ℝ} (hα : 0 < α)
    (hc₀ : 0 < c₀) (hO : (fun n : ℕ ↦ f n - L n) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-(2 * α))))
    (hL : ∀ᶠ n : ℕ in atTop, L n = c₀ * (n : ℝ) ^ (-α)) : f ~[atTop] L := by
  have h0 : Tendsto (fun n : ℕ ↦ c₀⁻¹ * (n : ℝ) ^ (-α)) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop hα).comp tendsto_natCast_atTop_atTop).const_mul c₀⁻¹
  refine (hO.trans_isLittleO ((isLittleO_of_tendsto' (eventually_ge_atTop 1 |>.mono fun n hn hgn ↦
    ((mul_pos hc₀ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _)).ne' hgn).elim)
    (h0.congr' (eventually_ge_atTop 1 |>.mono fun n hn ↦ by
      have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      dsimp only; rw [show -(2 * α) = -α + -α by ring, Real.rpow_add hn']
      field_simp [hc₀.ne', (Real.rpow_pos_of_pos hn' (-α)).ne']))).congr'
      EventuallyEq.rfl (EventuallyEq.symm hL))).isEquivalent

/-! ### 3. Asymptotic Splitting Function `Sp(λ, n)` and Heaviside Limit -/

/-- Asymptotic 1D two-target splitting function `Sp(λ, n)`. -/
noncomputable def splittingProbAsymp (lam : ℝ) (n : ℕ) : ℝ :=
  (1 / Real.sqrt Real.pi) * ∫ u in Set.Ioi 0,
    Real.exp (-(u + lam * (n : ℝ) ^ (1 - 1 / lam ^ 2) * u ^ (1 / lam ^ 2)) / Real.sqrt Real.pi)
theorem splittingProbAsymp_def (lam : ℝ) :
    splittingProbAsymp lam = fun n : ℕ ↦ (1 / Real.sqrt Real.pi) * ∫ u in Set.Ioi 0,
      Real.exp (-(u + lam * (n : ℝ) ^ (1 - 1 / lam ^ 2) * u ^ (1 / lam ^ 2)) /
        Real.sqrt Real.pi) := (rfl)
@[simp] theorem splittingProbAsymp_apply (lam : ℝ) (n : ℕ) :
    splittingProbAsymp lam n = (1 / Real.sqrt Real.pi) * ∫ u in Set.Ioi 0,
      Real.exp (-(u + lam * (n : ℝ) ^ (1 - 1 / lam ^ 2) * u ^ (1 / lam ^ 2)) /
        Real.sqrt Real.pi) := (rfl)

/-- Heaviside limit function `H(λ)` (`1` for `λ < 1`, `1/2` at `λ = 1`, `0` for `λ > 1`). -/
noncomputable def heavisideSplitting (lam : ℝ) : ℝ :=
  if lam < 1 then 1 else if lam = 1 then 1 / 2 else 0
theorem heavisideSplitting_def :
    heavisideSplitting = fun lam ↦ if lam < 1 then 1 else if lam = 1 then 1 / 2 else 0 := (rfl)
@[simp] theorem heavisideSplitting_apply (lam : ℝ) :
    heavisideSplitting lam = if lam < 1 then 1 else if lam = 1 then 1 / 2 else 0 := (rfl)

private lemma spIntegrand_general_le_exp {a p u : ℝ} (ha : 0 ≤ a) (hu : 0 ≤ u) :
    Real.exp (-(u + a * u ^ p) / Real.sqrt Real.pi) ≤ Real.exp (-(1 / Real.sqrt Real.pi) * u) :=
  Real.exp_le_exp.mpr (by
    have := mul_nonneg ha (Real.rpow_nonneg hu p)
    rw [show -(1 / Real.sqrt Real.pi) * u = -u / Real.sqrt Real.pi by ring]
    exact div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))

private lemma spIntegrand_general_integrableOn {a p : ℝ} (ha : 0 ≤ a) :
    IntegrableOn (fun u : ℝ ↦ Real.exp (-(u + a * u ^ p) / Real.sqrt Real.pi)) (Set.Ioi 0) :=
  (exp_neg_integrableOn_Ioi 0 (by positivity : 0 < 1 / Real.sqrt Real.pi)).mono'
    ((ContinuousOn.rexp (ContinuousOn.div_const (ContinuousOn.neg (continuousOn_id.add
      (continuousOn_const.mul (continuousOn_id.rpow_const fun _ (hu : 0 < _) ↦
        Or.inl hu.ne')))) _)).aestronglyMeasurable measurableSet_Ioi)
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact spIntegrand_general_le_exp ha hu.le)

private lemma tendsto_spIntegral_of_tendsto {a p : ℕ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (ha_nn : ∀ᶠ n : ℕ in atTop, 0 ≤ a n)
    (hlim : ∀ u ∈ Set.Ioi 0, Tendsto (fun n : ℕ ↦ a n * u ^ p n) atTop (𝓝 (L * u))) :
    Tendsto (fun n : ℕ ↦ (1 / Real.sqrt Real.pi) * ∫ u in Set.Ioi 0,
      Real.exp (-(u + a n * u ^ p n) / Real.sqrt Real.pi)) atTop (𝓝 (1 / (1 + L))) := by
  have hlim_int : Tendsto (fun n : ℕ ↦ ∫ u in Set.Ioi 0, Real.exp (-(u + a n * u ^ p n) /
      Real.sqrt Real.pi)) atTop (𝓝 (∫ u in Set.Ioi 0,
      Real.exp (-((1 + L) / Real.sqrt Real.pi) * u))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun u ↦ Real.exp (-(1 / Real.sqrt Real.pi) * u))
      (ha_nn.mono fun _ hn ↦ (spIntegrand_general_integrableOn hn).aestronglyMeasurable)
      (ha_nn.mono fun _ hn ↦ by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact spIntegrand_general_le_exp hn hu.le)
      (exp_neg_integrableOn_Ioi 0 (by positivity)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have harg := (((hlim u hu).const_add u).neg).div_const (Real.sqrt Real.pi)
    rw [show -(u + L * u) / Real.sqrt Real.pi = -((1 + L) / Real.sqrt Real.pi) * u by ring]
      at harg
    exact (Real.continuous_exp.tendsto _).comp harg
  have hfinal := hlim_int.const_mul (1 / Real.sqrt Real.pi)
  rwa [integral_exp_neg_mul_div_sqrt_pi (by linarith)] at hfinal

/-- Equivalence between the `w`-form and `u`-form of `splittingProbAsymp` via `u = n * w`. -/
theorem splittingProbAsymp_eq_wForm {n : ℕ} (hn : 0 < n) {lam : ℝ} (hlam : 0 < lam) :
    ((n : ℝ) / Real.sqrt Real.pi) * ∫ w in Set.Ioi 0,
      Real.exp (-((n : ℝ) / Real.sqrt Real.pi) * (w + lam * w ^ (1 / lam ^ 2))) =
      splittingProbAsymp lam n := by
  have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsub := integral_comp_mul_left_Ioi (fun u ↦ Real.exp (-(u + lam * (n : ℝ) ^
    (1 - 1 / lam ^ 2) * u ^ (1 / lam ^ 2)) / Real.sqrt Real.pi)) 0 hn'
  rw [mul_zero, smul_eq_mul] at hsub
  rw [show (∫ w in Set.Ioi 0, Real.exp (-((n : ℝ) / Real.sqrt Real.pi) * (w + lam * w ^
      (1 / lam ^ 2)))) = ∫ w in Set.Ioi 0, Real.exp (-((n : ℝ) * w + lam * (n : ℝ) ^
      (1 - 1 / lam ^ 2) * ((n : ℝ) * w) ^ (1 / lam ^ 2)) / Real.sqrt Real.pi) from
    setIntegral_congr_fun measurableSet_Ioi fun w (hw : 0 < w) ↦ by
      congr 1; rw [mul_assoc lam, Real.mul_rpow hn'.le hw.le, ← mul_assoc ((n : ℝ) ^ _),
        ← Real.rpow_add hn', show 1 - 1 / lam ^ 2 + 1 / lam ^ 2 = 1 by
        field_simp [hlam.ne']; ring, Real.rpow_one]; ring,
    hsub, splittingProbAsymp_apply, ← mul_assoc, show ((n : ℝ) / Real.sqrt Real.pi) * (n : ℝ)⁻¹ =
      1 / Real.sqrt Real.pi by field_simp [hn'.ne']]

/-- Exact value `splittingProbAsymp 1 n = 1 / 2` for all `0 < n`. -/
theorem splittingProbAsymp_one {n : ℕ} (hn : 0 < n) : splittingProbAsymp 1 n = 1 / 2 := by
  rw [splittingProbAsymp_apply, show (∫ u in Set.Ioi 0, Real.exp (-(u + 1 * (n : ℝ) ^
      (1 - 1 / (1 : ℝ) ^ 2) * u ^ (1 / (1 : ℝ) ^ 2)) / Real.sqrt Real.pi)) =
      ∫ u in Set.Ioi 0, Real.exp (-(2 / Real.sqrt Real.pi) * u) from
    setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by
      rw [show 1 - 1 / (1 : ℝ) ^ 2 = 0 by norm_num, Real.rpow_def_of_pos (Nat.cast_pos.mpr hn),
        mul_zero, Real.exp_zero]; simp only [one_pow, div_one, mul_one, one_mul, Real.rpow_one]
      congr 1; ring, integral_exp_neg_mul_div_sqrt_pi two_pos]

/-- Strict positivity `0 < splittingProbAsymp lam n` for `0 < lam` and `0 < n`. -/
theorem splittingProbAsymp_pos {lam : ℝ} (hlam : 0 < lam) {n : ℕ} (hn : 0 < n) :
    0 < splittingProbAsymp lam n := by
  rw [splittingProbAsymp_apply]
  refine mul_pos (by positivity) ((setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall
    fun _ ↦ (Real.exp_pos _).le) (spIntegrand_general_integrableOn (by positivity))).mpr ?_)
  rw [Set.inter_eq_right.mpr fun _ _ ↦ (Real.exp_pos _).ne', Real.volume_Ioi]
  exact ENNReal.zero_lt_top

/-- Strict upper bound `splittingProbAsymp lam n < 1` for `0 < lam` and `0 < n`. -/
theorem splittingProbAsymp_lt_one {lam : ℝ} (hlam : 0 < lam) {n : ℕ} (hn : 0 < n) :
    splittingProbAsymp lam n < 1 := by
  have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn; have hsqrt := Real.sqrt_pos.mpr Real.pi_pos
  let f₁ : ℝ → ℝ := fun u ↦ Real.exp (-(1 / Real.sqrt Real.pi) * u)
  let f₂ : ℝ → ℝ := fun u ↦ Real.exp (-(u + lam * (n : ℝ) ^ (1 - 1 / lam ^ 2) *
    u ^ (1 / lam ^ 2)) / Real.sqrt Real.pi)
  have hf₁ : IntegrableOn f₁ (Set.Ioi 0) := exp_neg_integrableOn_Ioi 0 (by positivity)
  have hf₂ : IntegrableOn f₂ (Set.Ioi 0) := spIntegrand_general_integrableOn (by positivity)
  have hsub : Set.Ioi 0 ⊆ Function.support (fun u ↦ f₁ u - f₂ u) ∩ Set.Ioi 0 := fun u hu ↦ by
    refine ⟨Function.mem_support.mpr (sub_ne_zero.mpr (Real.exp_lt_exp.mpr ?_).ne'), hu⟩
    have hpos : 0 < lam * (n : ℝ) ^ (1 - 1 / lam ^ 2) * u ^ (1 / lam ^ 2) :=
      mul_pos (mul_pos hlam (Real.rpow_pos_of_pos hn' _)) (Real.rpow_pos_of_pos hu _)
    rw [show -(1 / Real.sqrt Real.pi) * u = -u / Real.sqrt Real.pi by ring]
    exact div_lt_div_of_pos_right (by linarith) hsqrt
  have hdiff : 0 < ∫ u in Set.Ioi 0, (f₁ u - f₂ u) := (setIntegral_pos_iff_support_of_nonneg_ae
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
        exact sub_nonneg.mpr (spIntegrand_general_le_exp (a := lam * (n : ℝ) ^ (1 - 1 / lam ^ 2))
          (p := 1 / lam ^ 2) (by positivity) hu.le)) (hf₁.sub hf₂)).mpr
    (lt_of_lt_of_le (by rw [Real.volume_Ioi]; exact ENNReal.zero_lt_top) (measure_mono hsub))
  rw [integral_sub hf₁ hf₂] at hdiff
  have hfull : (1 / Real.sqrt Real.pi) * ∫ u in Set.Ioi 0, f₁ u = 1 := by
    simpa [f₁] using integral_exp_neg_mul_div_sqrt_pi one_pos
  rw [splittingProbAsymp_apply]; nlinarith [show (0 : ℝ) < 1 / Real.sqrt Real.pi by positivity]

private lemma largeIntegrand_integrableOn {lam : ℝ} (h1 : 1 < lam) (n : ℕ) :
    IntegrableOn (fun v : ℝ ↦ Real.exp (-(lam / Real.sqrt Real.pi) * v ^ (1 / lam ^ 2)) *
      Real.exp (-v / (Real.sqrt Real.pi * (n : ℝ) ^ (lam ^ 2 - 1)))) (Set.Ioi 0) :=
  (integrableOn_Ioi_rpow_mul_exp_neg_mul_rpow_of_gt (r := 1 / lam ^ 2)
    (c := lam / Real.sqrt Real.pi) (k := 0) (by positivity) (by positivity) (by norm_num)).mono'
    (((ContinuousOn.rexp (continuousOn_const.mul (continuousOn_id.rpow_const fun _ (hv : 0 < _) ↦
      Or.inl hv.ne'))).mul ((continuousOn_id.neg.div_const _).rexp)).aestronglyMeasurable
      measurableSet_Ioi)
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with v (hv : 0 < v)
        rw [Real.norm_of_nonneg (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le, Real.rpow_zero,
          one_mul]
        exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.exp_le_one_iff.mpr
          (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hv.le) (by positivity))))

private lemma splittingProbAsymp_large_eq {lam : ℝ} (h1 : 1 < lam) {n : ℕ} (hn : 0 < n) :
    splittingProbAsymp lam n = (1 / Real.sqrt Real.pi) * (n : ℝ) ^ (-(lam ^ 2 - 1)) *
      ∫ v in Set.Ioi 0, Real.exp (-(lam / Real.sqrt Real.pi) * v ^ (1 / lam ^ 2)) *
        Real.exp (-v / (Real.sqrt Real.pi * (n : ℝ) ^ (lam ^ 2 - 1))) := by
  have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn; have hlam : 0 < lam := one_pos.trans h1
  have hsub := integral_comp_mul_left_Ioi' (fun u ↦ Real.exp (-(u + lam * (n : ℝ) ^
    (1 - 1 / lam ^ 2) * u ^ (1 / lam ^ 2)) / Real.sqrt Real.pi)) 0
    (Real.rpow_pos_of_pos hn' _ : 0 < (n : ℝ) ^ (-(lam ^ 2 - 1)))
  rw [mul_zero, smul_eq_mul] at hsub; rw [splittingProbAsymp_apply, ← hsub, ← mul_assoc]; congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun v (hv : 0 < v) ↦ ?_
  rw [mul_assoc lam, show (n : ℝ) ^ (1 - 1 / lam ^ 2) * ((n : ℝ) ^ (-(lam ^ 2 - 1)) * v) ^
      (1 / lam ^ 2) = v ^ (1 / lam ^ 2) by
    rw [Real.mul_rpow (Real.rpow_pos_of_pos hn' _).le hv.le, ← mul_assoc, ← Real.rpow_mul hn'.le,
      ← Real.rpow_add hn', show 1 - 1 / lam ^ 2 + -(lam ^ 2 - 1) * (1 / lam ^ 2) = 0 by
      field_simp [hlam.ne']; ring, Real.rpow_zero, one_mul], ← Real.exp_add, Real.rpow_neg hn'.le]
  congr 1; field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne', (Real.rpow_pos_of_pos hn'
    (lam ^ 2 - 1)).ne']; ring

/-- Heaviside limit `Sp(λ, n) → H(λ)` as `n → ∞` for every `0 < λ`. -/
theorem tendsto_splittingProbAsymp_heaviside {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun n : ℕ ↦ splittingProbAsymp lam n) atTop (𝓝 (heavisideSplitting lam)) := by
  rcases lt_trichotomy lam 1 with hlt | rfl | hgt
  · rw [show heavisideSplitting lam = 1 by rw [heavisideSplitting_apply]; split_ifs <;> linarith]
    have hscale : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 - 1 / lam ^ 2)) atTop (𝓝 0) :=
      ((tendsto_rpow_neg_atTop (sub_pos.mpr ((one_lt_div (sq_pos_of_pos hlam)).mpr
        (by nlinarith : lam ^ 2 < 1)))).comp tendsto_natCast_atTop_atTop).congr
        fun _ ↦ by simp [Function.comp_apply]
    have hlim := tendsto_spIntegral_of_tendsto (a := fun n ↦ lam * (n : ℝ) ^ (1 - 1 / lam ^ 2))
      (p := fun _ ↦ 1 / lam ^ 2) (L := 0) le_rfl (Eventually.of_forall fun _ ↦ by positivity)
      fun u _ ↦ by
        have h0 := (hscale.const_mul lam).mul_const (u ^ (1 / lam ^ 2))
        rwa [show lam * 0 * u ^ (1 / lam ^ 2) = 0 * u by ring] at h0
    rw [add_zero, div_one] at hlim
    exact hlim.congr' (Eventually.of_forall fun _ ↦ by simp [mul_assoc])
  · rw [show heavisideSplitting 1 = 1 / 2 by rw [heavisideSplitting_apply]; norm_num]
    exact tendsto_const_nhds.congr'
      (eventually_ge_atTop 1 |>.mono fun _ hn ↦ (splittingProbAsymp_one hn).symm)
  · rw [show heavisideSplitting lam = 0 by rw [heavisideSplitting_apply]; split_ifs <;> linarith]
    have hmaj : IntegrableOn (fun v ↦ Real.exp (-(lam / Real.sqrt Real.pi) * v ^ (1 / lam ^ 2)))
        (Set.Ioi 0) := (integrableOn_Ioi_rpow_mul_exp_neg_mul_rpow_of_gt (by positivity :
      0 < 1 / lam ^ 2) (by positivity : 0 < lam / Real.sqrt Real.pi) (k := 0)
      (by norm_num)).congr_fun (fun _ _ ↦ by simp) measurableSet_Ioi
    let C : ℝ := (1 / Real.sqrt Real.pi) * ∫ v in Set.Ioi 0,
      Real.exp (-(lam / Real.sqrt Real.pi) * v ^ (1 / lam ^ 2))
    refine squeeze_zero' (eventually_ge_atTop 1 |>.mono fun n hn ↦
      (splittingProbAsymp_pos hlam hn).le) (eventually_ge_atTop 1 |>.mono fun n hn ↦ ?_)
      (by simpa using ((tendsto_rpow_neg_atTop (by nlinarith : 0 < lam ^ 2 - 1)).comp
        tendsto_natCast_atTop_atTop).const_mul C)
    rw [splittingProbAsymp_large_eq hgt hn]
    have hle := setIntegral_mono_on (largeIntegrand_integrableOn hgt n) hmaj measurableSet_Ioi
      fun v (hv : 0 < v) ↦ mul_le_of_le_one_right (Real.exp_pos _).le (Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hv.le) (by positivity)))
    exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq (by dsimp [C]; ring)

/-! ### 4. Appendix C Arbitrary-Order and Leading-Order Gamma Expansions -/

/-- Complement `1 - Sp(λ, n)` of the asymptotic splitting probability. -/
noncomputable def splittingComplement (lam : ℝ) (n : ℕ) : ℝ := 1 - splittingProbAsymp lam n
theorem splittingComplement_def (lam : ℝ) :
    splittingComplement lam = fun n ↦ 1 - splittingProbAsymp lam n := (rfl)
@[simp] theorem splittingComplement_apply (lam : ℝ) (n : ℕ) :
    splittingComplement lam n = 1 - splittingProbAsymp lam n := (rfl)

private lemma sp_arg_split_small {lam : ℝ} {n : ℕ} (hn' : (0 : ℝ) < n) (u : ℝ) :
    -(u + lam * (n : ℝ) ^ (1 - 1 / lam ^ 2) * u ^ (1 / lam ^ 2)) / Real.sqrt Real.pi =
      -u / Real.sqrt Real.pi +
        -(lam * u ^ (1 / lam ^ 2) / (Real.sqrt Real.pi * (n : ℝ) ^ (1 / lam ^ 2 - 1))) := by
  rw [show 1 - 1 / lam ^ 2 = -(1 / lam ^ 2 - 1) by ring, Real.rpow_neg hn'.le]
  field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne',
    (Real.rpow_pos_of_pos hn' (1 / lam ^ 2 - 1)).ne']; ring

private lemma splittingProbAsymp_small_eq {lam : ℝ} {n : ℕ} (hn : 0 < n) :
    splittingProbAsymp lam n = (1 / Real.sqrt Real.pi) * ∫ u in Set.Ioi 0,
      Real.exp (-u / Real.sqrt Real.pi) * Real.exp (-(lam * u ^ (1 / lam ^ 2) /
        (Real.sqrt Real.pi * (n : ℝ) ^ (1 / lam ^ 2 - 1)))) := by
  rw [splittingProbAsymp_apply]; congr 1
  exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by
    rw [← Real.exp_add, sp_arg_split_small (Nat.cast_pos.mpr hn) u]

/-- Integral representation of `splittingComplement lam n` for `0 < lam` and `0 < n`. -/
theorem splittingComplement_eq_integral {lam : ℝ} (hlam : 0 < lam) {n : ℕ} (hn : 0 < n) :
    splittingComplement lam n = (1 / Real.sqrt Real.pi) * ∫ u in Set.Ioi 0,
      Real.exp (-u / Real.sqrt Real.pi) * (1 - Real.exp (-(lam * u ^ (1 / lam ^ 2) /
        (Real.sqrt Real.pi * (n : ℝ) ^ (1 / lam ^ 2 - 1))))) := by
  have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hf₁ : IntegrableOn (fun u : ℝ ↦ Real.exp (-u / Real.sqrt Real.pi)) (Set.Ioi 0) := by
    simpa [neg_div, div_eq_mul_inv, mul_comm] using
      exp_neg_integrableOn_Ioi 0 (by positivity : 0 < 1 / Real.sqrt Real.pi)
  have hfull : (1 / Real.sqrt Real.pi) * ∫ u in Set.Ioi 0, Real.exp (-u / Real.sqrt Real.pi) =
      1 := by
    simpa [show (fun u : ℝ ↦ Real.exp (-u / Real.sqrt Real.pi)) = fun u ↦
      Real.exp (-(1 / Real.sqrt Real.pi) * u) by ext; ring] using
      integral_exp_neg_mul_div_sqrt_pi one_pos
  rw [splittingComplement_apply, splittingProbAsymp_apply]; conv_lhs => lhs; rw [← hfull]
  rw [← mul_sub, ← integral_sub hf₁ (spIntegrand_general_integrableOn
    (a := lam * (n : ℝ) ^ (1 - 1 / lam ^ 2)) (by positivity))]
  congr 1; exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by
    rw [mul_sub, mul_one, ← Real.exp_add, sp_arg_split_small hn' u]

private lemma small_term_eq (lam : ℝ) (n k : ℕ) {u : ℝ} (hu : 0 < u) :
    Real.exp (-u / Real.sqrt Real.pi) * ((-(lam * u ^ (1 / lam ^ 2) /
        (Real.sqrt Real.pi * (n : ℝ) ^ (1 / lam ^ 2 - 1)))) ^ k / (k.factorial : ℝ)) =
      ((-1 : ℝ) ^ k / (k.factorial : ℝ) * (lam / (Real.sqrt Real.pi * (n : ℝ) ^
        (1 / lam ^ 2 - 1))) ^ k) * (u ^ ((k : ℝ) / lam ^ 2) *
        Real.exp (-(1 / Real.sqrt Real.pi) * u)) := by
  rw [show -(lam * u ^ (1 / lam ^ 2) / (Real.sqrt Real.pi * (n : ℝ) ^ (1 / lam ^ 2 - 1))) =
      (-1 : ℝ) * ((lam / (Real.sqrt Real.pi * (n : ℝ) ^ (1 / lam ^ 2 - 1))) * u ^ (1 / lam ^ 2))
      by ring, mul_pow, mul_pow, ← Real.rpow_natCast (u ^ (1 / lam ^ 2)) k, ← Real.rpow_mul hu.le,
    show 1 / lam ^ 2 * (k : ℝ) = (k : ℝ) / lam ^ 2 by ring,
    show -u / Real.sqrt Real.pi = -(1 / Real.sqrt Real.pi) * u by ring]; ring

private lemma small_taylor_term_integral {lam : ℝ} {n : ℕ} (hn : 0 < n) (k : ℕ) :
    (1 / Real.sqrt Real.pi) * ∫ u in Set.Ioi 0, Real.exp (-u / Real.sqrt Real.pi) *
      ((-(lam * u ^ (1 / lam ^ 2) / (Real.sqrt Real.pi * (n : ℝ) ^ (1 / lam ^ 2 - 1)))) ^ k /
        (k.factorial : ℝ)) = ((-1 : ℝ) ^ k / (k.factorial : ℝ)) *
      Real.Gamma ((k : ℝ) / lam ^ 2 + 1) * (Real.sqrt Real.pi / (n : ℝ)) ^
        ((k : ℝ) * (1 / lam ^ 2 - 1)) * lam ^ k := by
  have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn; have hpi := Real.sqrt_pos.mpr Real.pi_pos
  have hint : (∫ u in Set.Ioi 0, Real.exp (-u / Real.sqrt Real.pi) * ((-(lam * u ^ (1 / lam ^ 2) /
      (Real.sqrt Real.pi * (n : ℝ) ^ (1 / lam ^ 2 - 1)))) ^ k / (k.factorial : ℝ))) =
      ((-1 : ℝ) ^ k / (k.factorial : ℝ) * (lam / (Real.sqrt Real.pi * (n : ℝ) ^
        (1 / lam ^ 2 - 1))) ^ k) * ∫ u in Set.Ioi 0, u ^ ((k : ℝ) / lam ^ 2) *
        Real.exp (-(1 / Real.sqrt Real.pi) * u) := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ small_term_eq lam n k hu
  have hk0 : -1 < (k : ℝ) / lam ^ 2 := by linarith [div_nonneg (Nat.cast_nonneg k) (sq_nonneg lam)]
  rw [hint, integral_Ioi_rpow_mul_exp_neg_mul_of_gt hk0 (by positivity),
    Real.div_rpow zero_le_one hpi.le, Real.one_rpow, div_div_eq_mul_div, div_one, div_pow,
    mul_pow, ← Real.rpow_natCast (Real.sqrt Real.pi) k,
    ← Real.rpow_natCast ((n : ℝ) ^ (1 / lam ^ 2 - 1)) k, ← Real.rpow_mul hn'.le,
    Real.div_rpow hpi.le hn'.le,
    show (1 / lam ^ 2 - 1) * (k : ℝ) = (k : ℝ) * (1 / lam ^ 2 - 1) by ring,
    show Real.sqrt Real.pi ^ ((k : ℝ) / lam ^ 2 + 1) = Real.sqrt Real.pi ^
      ((k : ℝ) * (1 / lam ^ 2 - 1)) * Real.sqrt Real.pi ^ ((k : ℝ) + 1) by
      rw [← Real.rpow_add hpi]; congr 1; ring, Real.rpow_add hpi, Real.rpow_one]
  field_simp [hpi.ne', (Real.rpow_pos_of_pos hn' _).ne', (Real.rpow_pos_of_pos hpi (k : ℝ)).ne']

/-- Arbitrary `m`-term Appendix C expansion of `Sp(λ, n)` for `0 < λ < 1`. -/
theorem splittingProbAsymp_small_expansion (m : ℕ) {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) :
    (fun n : ℕ ↦ splittingProbAsymp lam n - ∑ k ∈ Finset.range (m + 1),
      ((-1 : ℝ) ^ k / (k.factorial : ℝ)) * Real.Gamma ((k : ℝ) / lam ^ 2 + 1) *
      (Real.sqrt Real.pi / (n : ℝ)) ^ ((k : ℝ) * (1 / lam ^ 2 - 1)) * lam ^ k)
      =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-(((m + 1 : ℕ) : ℝ) * (1 / lam ^ 2 - 1)))) := by
  have hpi := Real.sqrt_pos.mpr Real.pi_pos
  let C : ℝ := (1 / ((m + 1).factorial : ℝ)) * Real.Gamma (((m + 1 : ℕ) : ℝ) / lam ^ 2 + 1) *
    (Real.sqrt Real.pi) ^ (((m + 1 : ℕ) : ℝ) * (1 / lam ^ 2 - 1)) * lam ^ (m + 1)
  refine isBigO_taylor_expansion (C := C) m (fun _ ↦ 1 / Real.sqrt Real.pi)
    (fun u ↦ Real.exp (-u / Real.sqrt Real.pi))
    (fun n u ↦ lam * u ^ (1 / lam ^ 2) / (Real.sqrt Real.pi * (n : ℝ) ^ (1 / lam ^ 2 - 1)))
    (fun _ _ ↦ by positivity) (fun _ _ ↦ (Real.exp_pos _).le) (fun _ _ _ (hu : 0 < _) ↦ by
      positivity)
    (fun n hn ↦ (spIntegrand_general_integrableOn (a := lam * (n : ℝ) ^ (1 - 1 / lam ^ 2))
      (p := 1 / lam ^ 2) (by positivity)).congr_fun (fun u _ ↦ by dsimp only; rw [← Real.exp_add,
        sp_arg_split_small (lam := lam) (Nat.cast_pos.mpr hn) u]) measurableSet_Ioi)
    (fun n _ k ↦ IntegrableOn.congr_fun ((integrableOn_Ioi_rpow_mul_exp_neg_mul_of_gt
      (p := (k : ℝ) / lam ^ 2) (by linarith [div_nonneg (Nat.cast_nonneg k) (sq_nonneg lam)])
      (by positivity : 0 < 1 / Real.sqrt Real.pi)).const_mul _)
      (fun u hu ↦ (small_term_eq lam n k hu).symm) measurableSet_Ioi)
    (fun _ hn ↦ splittingProbAsymp_small_eq hn)
    (fun _ hn ↦ by simp_rw [← small_taylor_term_integral hn]; rw [← Finset.mul_sum])
    fun n hn ↦ ?_
  have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsq : (-1 : ℝ) ^ (m + 1) * (-1 : ℝ) ^ (m + 1) = 1 := by rw [← mul_pow]; norm_num
  rw [mul_left_comm, small_taylor_term_integral hn (m + 1), Real.div_rpow hpi.le hn'.le,
    Real.rpow_neg hn'.le]
  dsimp [C]; linear_combination (C * ((n : ℝ) ^ (((m + 1 : ℕ) : ℝ) * (1 / lam ^ 2 - 1)))⁻¹) * hsq

/-- Leading 2-term asymptotic equivalence for `1 - Sp(λ, n)` when `0 < λ < 1`. -/
theorem splittingComplement_small_isEquivalent {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) :
    (fun n : ℕ ↦ 1 - splittingProbAsymp lam n) ~[atTop]
      (fun n : ℕ ↦ lam * Real.Gamma (1 + 1 / lam ^ 2) *
        (Real.sqrt Real.pi / (n : ℝ)) ^ (1 / lam ^ 2 - 1)) := by
  have hexp := sub_pos.mpr ((one_lt_div (sq_pos_of_pos h0)).mpr (by nlinarith : lam ^ 2 < 1))
  have hpi := Real.sqrt_pos.mpr Real.pi_pos
  refine isEquivalent_of_bigO_double_neg hexp (by positivity : 0 < lam * Real.Gamma
      (1 + 1 / lam ^ 2) * (Real.sqrt Real.pi) ^ (1 / lam ^ 2 - 1))
    ((splittingProbAsymp_small_expansion 1 h0 h1).neg_left.congr' (eventually_ge_atTop 1 |>.mono
      fun _ _ ↦ by
        dsimp only; rw [Finset.sum_range_succ, Finset.sum_range_one]
        simp only [pow_zero, Nat.factorial_zero, Nat.cast_zero, zero_div, zero_add,
          Real.Gamma_one, zero_mul, Real.rpow_zero, mul_one, div_one, pow_one, Nat.factorial_one,
          Nat.cast_one, one_mul]; rw [add_comm 1 (1 / lam ^ 2)]; ring)
      (Eventually.of_forall fun _ ↦ by simp)) (eventually_ge_atTop 1 |>.mono fun n hn ↦ by
      have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      rw [Real.div_rpow hpi.le hn'.le, Real.rpow_neg hn'.le]; ring)

private lemma large_term_eq (lam : ℝ) (n k : ℕ) (v : ℝ) :
    Real.exp (-(lam / Real.sqrt Real.pi) * v ^ (1 / lam ^ 2)) *
        ((-(v / (Real.sqrt Real.pi * (n : ℝ) ^ (lam ^ 2 - 1)))) ^ k / (k.factorial : ℝ)) =
      ((-1 : ℝ) ^ k / (k.factorial : ℝ) * (1 / (Real.sqrt Real.pi * (n : ℝ) ^
        (lam ^ 2 - 1))) ^ k) * (v ^ (k : ℝ) * Real.exp (-(lam / Real.sqrt Real.pi) *
        v ^ (1 / lam ^ 2))) := by
  rw [show -(v / (Real.sqrt Real.pi * (n : ℝ) ^ (lam ^ 2 - 1))) = (-1 : ℝ) *
      (1 / (Real.sqrt Real.pi * (n : ℝ) ^ (lam ^ 2 - 1))) * v by ring, mul_pow, mul_pow,
    Real.rpow_natCast]; ring

private lemma large_taylor_term_integral {lam : ℝ} (h1 : 1 < lam) {n : ℕ} (hn : 0 < n) (k : ℕ) :
    (1 / Real.sqrt Real.pi) * (n : ℝ) ^ (-(lam ^ 2 - 1)) *
      ∫ v in Set.Ioi 0, Real.exp (-(lam / Real.sqrt Real.pi) * v ^ (1 / lam ^ 2)) *
        ((-(v / (Real.sqrt Real.pi * (n : ℝ) ^ (lam ^ 2 - 1)))) ^ k / (k.factorial : ℝ)) =
      ((-1 : ℝ) ^ (k + 2) * Real.Gamma (((k + 1 : ℕ) : ℝ) * lam ^ 2 + 1) /
        ((k + 1).factorial : ℝ)) * (Real.sqrt Real.pi / (n : ℝ)) ^
        (((k + 1 : ℕ) : ℝ) * (lam ^ 2 - 1)) * (1 / lam ^ (((k + 1 : ℕ) : ℝ) * lam ^ 2)) := by
  have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlam : 0 < lam := one_pos.trans h1; have hpi := Real.sqrt_pos.mpr Real.pi_pos
  have h1pi : Real.sqrt Real.pi ^ (k : ℝ) * Real.sqrt Real.pi = Real.sqrt Real.pi ^ ((k : ℝ) + 1) :=
    by rw [Real.rpow_add hpi, Real.rpow_one]
  have hint : (∫ v in Set.Ioi 0, Real.exp (-(lam / Real.sqrt Real.pi) * v ^ (1 / lam ^ 2)) *
      ((-(v / (Real.sqrt Real.pi * (n : ℝ) ^ (lam ^ 2 - 1)))) ^ k / (k.factorial : ℝ))) =
      ((-1 : ℝ) ^ k / (k.factorial : ℝ) * (1 / (Real.sqrt Real.pi * (n : ℝ) ^
        (lam ^ 2 - 1))) ^ k) * (∫ v in Set.Ioi 0, v ^ (k : ℝ) *
        Real.exp (-(lam / Real.sqrt Real.pi) * v ^ (1 / lam ^ 2))) := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ large_term_eq lam n k v
  rw [hint, integral_Ioi_rpow_mul_exp_neg_mul_rpow (by positivity) (by positivity)
      (Nat.cast_nonneg k), show ((k : ℝ) + 1) / (1 / lam ^ 2) = ((k + 1 : ℕ) : ℝ) * lam ^ 2 by
      push_cast; field_simp [hlam.ne'], Real.Gamma_add_one (by positivity), Nat.factorial_succ,
    Nat.cast_mul, Real.div_rpow hlam.le hpi.le, Real.div_rpow hpi.le hn'.le, one_div, one_div,
    inv_pow, mul_pow, ← Real.rpow_natCast (Real.sqrt Real.pi) k,
    ← Real.rpow_natCast ((n : ℝ) ^ (lam ^ 2 - 1)) k, ← Real.rpow_mul hn'.le, Real.rpow_neg hn'.le,
    one_div, show (lam ^ 2 - 1) * (k : ℝ) = (k : ℝ) * (lam ^ 2 - 1) by ring,
    show (((k + 1 : ℕ) : ℝ) * (lam ^ 2 - 1)) = (k : ℝ) * (lam ^ 2 - 1) + (lam ^ 2 - 1) by
      push_cast; ring, Real.rpow_add hn',
    show Real.sqrt Real.pi ^ (((k + 1 : ℕ) : ℝ) * lam ^ 2) = Real.sqrt Real.pi ^
      ((k : ℝ) * (lam ^ 2 - 1) + (lam ^ 2 - 1)) * (Real.sqrt Real.pi ^ (k : ℝ) *
        Real.sqrt Real.pi) by rw [h1pi, ← Real.rpow_add hpi]; congr 1; push_cast; ring,
    show (-1 : ℝ) ^ (k + 2) = (-1 : ℝ) ^ k by rw [pow_add]; norm_num]
  have hkn : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  field_simp [hpi.ne', hlam.ne', hkn, (Real.rpow_pos_of_pos hpi (k : ℝ)).ne',
    (Real.rpow_pos_of_pos hn' ((k : ℝ) * (lam ^ 2 - 1))).ne',
    (Real.rpow_pos_of_pos hn' (lam ^ 2 - 1)).ne',
    (Real.rpow_pos_of_pos hlam (((k + 1 : ℕ) : ℝ) * lam ^ 2)).ne']

/-- Arbitrary `m`-term Appendix C expansion of `Sp(λ, n)` for `1 < λ`. -/
theorem splittingProbAsymp_large_expansion (m : ℕ) {lam : ℝ} (h1 : 1 < lam) :
    (fun n : ℕ ↦ splittingProbAsymp lam n - ∑ j ∈ Finset.Icc 1 (m + 1),
      ((-1 : ℝ) ^ (j + 1) * Real.Gamma ((j : ℝ) * lam ^ 2 + 1) / (j.factorial : ℝ)) *
      (Real.sqrt Real.pi / (n : ℝ)) ^ ((j : ℝ) * (lam ^ 2 - 1)) *
      (1 / lam ^ ((j : ℝ) * lam ^ 2)))
      =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-(((m + 2 : ℕ) : ℝ) * (lam ^ 2 - 1)))) := by
  have hlam : 0 < lam := one_pos.trans h1; have hpi := Real.sqrt_pos.mpr Real.pi_pos
  let C : ℝ := (Real.Gamma (((m + 2 : ℕ) : ℝ) * lam ^ 2 + 1) / ((m + 2).factorial : ℝ)) *
    (Real.sqrt Real.pi) ^ (((m + 2 : ℕ) : ℝ) * (lam ^ 2 - 1)) *
    (1 / lam ^ (((m + 2 : ℕ) : ℝ) * lam ^ 2))
  refine isBigO_taylor_expansion (C := C) m (fun n ↦ (1 / Real.sqrt Real.pi) * (n : ℝ) ^
      (-(lam ^ 2 - 1))) (fun v ↦ Real.exp (-(lam / Real.sqrt Real.pi) * v ^ (1 / lam ^ 2)))
    (fun n v ↦ v / (Real.sqrt Real.pi * (n : ℝ) ^ (lam ^ 2 - 1))) (fun _ _ ↦ by positivity)
    (fun _ _ ↦ (Real.exp_pos _).le) (fun _ _ _ (hv : 0 < _) ↦ div_nonneg hv.le (by positivity))
    (fun n _ ↦ (largeIntegrand_integrableOn h1 n).congr_fun
      (fun v _ ↦ by dsimp; rw [neg_div]) measurableSet_Ioi)
    (fun n _ k ↦ IntegrableOn.congr_fun ((integrableOn_Ioi_rpow_mul_exp_neg_mul_rpow_of_gt
      (r := 1 / lam ^ 2) (c := lam / Real.sqrt Real.pi) (k := (k : ℝ)) (by positivity)
      (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) k])).const_mul _)
      (fun v _ ↦ (large_term_eq lam n k v).symm) measurableSet_Ioi)
    (fun n hn ↦ by
      rw [splittingProbAsymp_large_eq h1 hn]; congr 1
      exact setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ by rw [neg_div])
    (fun n hn ↦ by
      rw [show Finset.Icc 1 (m + 1) = Finset.Ico 1 (m + 2) from rfl, Finset.sum_Ico_eq_sum_range,
        show m + 2 - 1 = m + 1 from rfl]
      simp_rw [add_comm 1 _, ← large_taylor_term_integral h1 hn]; rw [← Finset.mul_sum])
    fun n hn ↦ ?_
  have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsq : (-1 : ℝ) ^ (m + 1) * (-1 : ℝ) ^ (m + 1 + 2) = 1 := by
    rw [pow_add (_ : ℝ) _ 2, ← mul_assoc, ← mul_pow]; norm_num
  rw [mul_left_comm, large_taylor_term_integral h1 hn (m + 1), show m + 1 + 1 = m + 2 from rfl,
    Real.div_rpow hpi.le hn'.le, Real.rpow_neg hn'.le]
  dsimp [C]; linear_combination (C * ((n : ℝ) ^ (((m + 2 : ℕ) : ℝ) * (lam ^ 2 - 1)))⁻¹) * hsq

/-- Leading-order asymptotic equivalence for `Sp(λ, n)` when `1 < λ`. -/
theorem splittingProbAsymp_large_isEquivalent {lam : ℝ} (h1 : 1 < lam) :
    (fun n : ℕ ↦ splittingProbAsymp lam n) ~[atTop]
      (fun n : ℕ ↦ lam * Real.Gamma (lam ^ 2) *
        (Real.sqrt Real.pi / ((n : ℝ) * lam)) ^ (lam ^ 2 - 1)) := by
  have hlam : 0 < lam := one_pos.trans h1; have hpi := Real.sqrt_pos.mpr Real.pi_pos
  refine isEquivalent_of_bigO_double_neg (by nlinarith : 0 < lam ^ 2 - 1)
    (by positivity : 0 < lam * Real.Gamma (lam ^ 2) * (Real.sqrt Real.pi / lam) ^ (lam ^ 2 - 1))
    ((splittingProbAsymp_large_expansion 0 h1).congr' (eventually_ge_atTop 1 |>.mono fun n hn ↦ by
      have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      simp only [zero_add, Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, one_mul,
        Nat.reduceAdd, neg_one_pow_two, Nat.factorial_one, div_one]
      rw [Real.Gamma_add_one (sq_pos_of_pos hlam).ne', Real.div_rpow hpi.le hn'.le,
        Real.div_rpow hpi.le (by positivity), Real.mul_rpow hn'.le hlam.le,
        show lam ^ (lam ^ 2) = lam ^ ((lam ^ 2 - 1) + 1) by congr 1; ring,
        Real.rpow_add hlam, Real.rpow_one]
      field_simp [hlam.ne', (Real.rpow_pos_of_pos hlam (lam ^ 2 - 1)).ne',
        (Real.rpow_pos_of_pos hn' (lam ^ 2 - 1)).ne']) (Eventually.of_forall fun _ ↦ by simp))
    (eventually_ge_atTop 1 |>.mono fun n hn ↦ by
      have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      rw [Real.div_rpow hpi.le hlam.le, Real.div_rpow hpi.le (by positivity),
        Real.mul_rpow hn'.le hlam.le, Real.rpow_neg hn'.le]
      field_simp [hlam.ne', (Real.rpow_pos_of_pos hn' (lam ^ 2 - 1)).ne',
        (Real.rpow_pos_of_pos hlam (lam ^ 2 - 1)).ne'])

/-! ### 5. Boundary-Layer Logistic Limit Near `λ = 1` -/

/-- Boundary-layer scaling `λ_n(X) = 1 + X / log n` near the discontinuity `λ = 1`. -/
noncomputable def boundaryLayerLambda (X : ℝ) (n : ℕ) : ℝ := 1 + X / Real.log (n : ℝ)
theorem boundaryLayerLambda_def (X : ℝ) :
    boundaryLayerLambda X = fun n : ℕ ↦ 1 + X / Real.log (n : ℝ) := (rfl)
@[simp] theorem boundaryLayerLambda_apply (X : ℝ) (n : ℕ) :
    boundaryLayerLambda X n = 1 + X / Real.log (n : ℝ) := (rfl)

/-- Logistic boundary-layer profile `1 / (1 + exp (2 X))`. -/
noncomputable def boundaryLayerProfile (X : ℝ) : ℝ := 1 / (1 + Real.exp (2 * X))
theorem boundaryLayerProfile_def :
    boundaryLayerProfile = fun X ↦ 1 / (1 + Real.exp (2 * X)) := (rfl)
@[simp] theorem boundaryLayerProfile_apply (X : ℝ) :
    boundaryLayerProfile X = 1 / (1 + Real.exp (2 * X)) := (rfl)

private lemma tendsto_boundaryLayerLambda (X : ℝ) :
    Tendsto (boundaryLayerLambda X) atTop (𝓝 1) := by
  simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_const_nhds.div_atTop
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop) :
      Tendsto (fun n : ℕ ↦ X / Real.log (n : ℝ)) atTop (𝓝 0))).congr
    fun n ↦ (boundaryLayerLambda_apply X n).symm

private lemma tendsto_boundaryLayer_scale (X : ℝ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 - 1 / (boundaryLayerLambda X n) ^ 2))
      atTop (𝓝 (Real.exp (2 * X))) := by
  have hdiv : Tendsto (fun n : ℕ ↦ X / Real.log (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have harg : Tendsto (fun n : ℕ ↦ X * (2 + X / Real.log (n : ℝ)) /
      (1 + X / Real.log (n : ℝ)) ^ 2) atTop (𝓝 (2 * X)) :=
    ((((tendsto_const_nhds (x := (2 : ℝ))).add hdiv).const_mul X).div (((tendsto_const_nhds
      (x := (1 : ℝ))).add hdiv).pow 2) (by norm_num)).congr (fun _ ↦ rfl) |>.trans
      (by simp [mul_comm])
  refine ((Real.continuous_exp.tendsto _).comp harg).congr' ?_
  filter_upwards [eventually_ge_atTop 2, (tendsto_boundaryLayerLambda X).eventually
    (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with n hn2 hpos
  have hn' : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hlam_ne : 1 + X / Real.log (n : ℝ) ≠ 0 := by rw [← boundaryLayerLambda_apply]; linarith
  dsimp only [Function.comp_apply]
  rw [Real.rpow_def_of_pos (zero_lt_one.trans hn'), boundaryLayerLambda_apply]; congr 1
  have h1d : (X / Real.log (n : ℝ)) * (2 + X / Real.log (n : ℝ)) /
      (1 + X / Real.log (n : ℝ)) ^ 2 = 1 - 1 / (1 + X / Real.log (n : ℝ)) ^ 2 := by
    field_simp [hlam_ne]; ring
  rw [← h1d]; field_simp [(Real.log_pos hn').ne']

/-- Dominated Convergence boundary-layer limit `Sp(1 + X / log n, n) → 1 / (1 + e^{2 X})`. -/
theorem tendsto_splittingProbAsymp_boundaryLayer (X : ℝ) :
    Tendsto (fun n : ℕ ↦ splittingProbAsymp (boundaryLayerLambda X n) n)
      atTop (𝓝 (boundaryLayerProfile X)) := by
  have hlam := tendsto_boundaryLayerLambda X; have hscale := tendsto_boundaryLayer_scale X
  have hlim := tendsto_spIntegral_of_tendsto (a := fun n ↦ boundaryLayerLambda X n *
      (n : ℝ) ^ (1 - 1 / (boundaryLayerLambda X n) ^ 2))
    (p := fun n ↦ 1 / (boundaryLayerLambda X n) ^ 2) (L := Real.exp (2 * X)) (Real.exp_pos _).le
    ((hlam.eventually (Ioi_mem_nhds zero_lt_one)).mono fun n hn ↦
      mul_nonneg hn.le (Real.rpow_nonneg (Nat.cast_nonneg n) _))
    fun u (hu : 0 < u) ↦ by
      have hexp : Tendsto (fun n : ℕ ↦ 1 / (boundaryLayerLambda X n) ^ 2) atTop (𝓝 1) :=
        ((tendsto_const_nhds (x := (1 : ℝ))).div (hlam.pow 2) (by norm_num)).congr
          (fun _ ↦ rfl) |>.trans (by simp)
      have hupow : Tendsto (fun n : ℕ ↦ u ^ (1 / (boundaryLayerLambda X n) ^ 2)) atTop (𝓝 u) :=
        ((continuousAt_const.rpow continuousAt_id (Or.inl hu.ne')).tendsto.comp hexp).congr
          (fun _ ↦ rfl) |>.trans (by simp)
      simpa using (hlam.mul hscale).mul hupow
  rw [← boundaryLayerProfile_apply X] at hlim
  exact hlim.congr' (Eventually.of_forall fun _ ↦ by simp [mul_assoc])

/-- Closed-form evaluation of the linearized boundary-layer integral. -/
theorem linearizedBoundaryLayer_integral {n : ℕ} (hn : 0 < n) (lam : ℝ) :
    (1 / Real.sqrt Real.pi) * ∫ u in Set.Ioi 0,
      Real.exp (-(u / Real.sqrt Real.pi) * (1 + (n : ℝ) ^ (2 * (lam - 1)))) =
      1 / (1 + (n : ℝ) ^ (2 * (lam - 1))) := by
  rw [show (∫ u in Set.Ioi 0, Real.exp (-(u / Real.sqrt Real.pi) *
        (1 + (n : ℝ) ^ (2 * (lam - 1))))) = ∫ u in Set.Ioi 0,
      Real.exp (-((1 + (n : ℝ) ^ (2 * (lam - 1))) / Real.sqrt Real.pi) * u) from
      setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring,
    integral_exp_neg_mul_div_sqrt_pi
      (add_pos zero_lt_one (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _))]

/-- Limit of the linearized boundary-layer approximation `1 / (1 + n ^ (2 * (λ_n - 1)))`. -/
theorem tendsto_linearizedBoundaryLayer (X : ℝ) :
    Tendsto (fun n : ℕ ↦ 1 / (1 + (n : ℝ) ^ (2 * (boundaryLayerLambda X n - 1))))
      atTop (𝓝 (boundaryLayerProfile X)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn2
  have hn' : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  rw [boundaryLayerProfile_apply, boundaryLayerLambda_apply,
    Real.rpow_def_of_pos (zero_lt_one.trans hn')]
  congr 3; field_simp [(Real.log_pos hn').ne']; ring

end Papers.arxiv_2605_25295
