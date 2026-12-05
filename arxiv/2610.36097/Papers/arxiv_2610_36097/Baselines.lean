module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack J. Mayo, "Minimax-Optimal Small-Loss
   Bounds for Online Linear Optimisation on $\ell_p$ Balls", arXiv:2610.36097 (v1),
   https://arxiv.org/abs/2610.36097. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_36097.AlgebraAndSwitchingCore
public import Papers.arxiv_2610_36097.SupportGeometry
public import PaperLib.Optimization.OnlineConvex.MetaGrad
public import TauCeti.Analysis.InnerProductSpace.JohnEllipsoid

import PaperLib.Geometry.Convex.MinkowskiNorm
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Baseline Reductions: Doubling, Euclidean Cone Weights, and MetaGrad

Formalizes the shifted-loss doubling wrapper (`lem:doubling`), the Euclidean small-loss bound via
symmetric-cone multiplicative weights (`prop:euclidean-prior`), and the general-body and $\ell_p$
small-loss bounds from full-matrix MetaGrad (`prop:metagrad-prior`) from Jack J. Mayo,
*Minimax-Optimal Small-Loss Bounds for Online Linear Optimisation on $\ell_p$ Balls*
(`arXiv:2610.36097v1`, `olo_paper_baseline_proofs.tex`), under standard Lean axioms only.
-/

public section

noncomputable section

open Filter Finset Metric Set Topology
open scoped BigOperators InnerProductSpace Gradient

namespace Papers.arxiv_2610_36097

/-! ### 1. Support Function on General Bodies and Doubling (`lem:doubling`) -/

section BodyDoubling

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Support function `h_K(y) = sup_{x ∈ K} ⟪x, y⟫` of a subset `K ⊆ E`. -/
def bodySupport (K : Set E) (y : E) : ℝ := sSup ((fun x ↦ ⟪x, y⟫_ℝ) '' K)

/-- Pointwise unfolding of `bodySupport`. -/
theorem bodySupport_apply (K : Set E) (y : E) :
    bodySupport K y = sSup ((fun x ↦ ⟪x, y⟫_ℝ) '' K) := by rfl

/-- Shifted loss `ℓ_K^+(x, θ) = h_K(θ) + ⟪x, θ⟫` relative to `K`. -/
def bodyShiftedLoss (K : Set E) (x θ : E) : ℝ := bodySupport K θ + ⟪x, θ⟫_ℝ

/-- Pointwise unfolding of `bodyShiftedLoss`. -/
theorem bodyShiftedLoss_apply (K : Set E) (x θ : E) :
    bodyShiftedLoss K x θ = bodySupport K θ + ⟪x, θ⟫_ℝ := by rfl

/-- Cancellation slack `Δ_T = ∑_{t < T} h_K(θ_t) - h_K(-∑_{t < T} θ_t)` on `K`. -/
def bodySlack (K : Set E) (θ : ℕ → E) (T : ℕ) : ℝ :=
  (∑ t ∈ Finset.range T, bodySupport K (θ t)) - bodySupport K (-∑ t ∈ Finset.range T, θ t)

/-- Pointwise unfolding of `bodySlack`. -/
theorem bodySlack_apply (K : Set E) (θ : ℕ → E) (T : ℕ) : bodySlack K θ T =
    (∑ t ∈ Finset.range T, bodySupport K (θ t)) - bodySupport K (-∑ t ∈ Finset.range T, θ t) :=
  by rfl

/-- Best-comparator regret `Reg_T = ∑_{t < T} ⟪x_t, θ_t⟫ + h_K(-∑_{t < T} θ_t)` on `K`. -/
def bodyRegret (K : Set E) (x θ : ℕ → E) (T : ℕ) : ℝ :=
  (∑ t ∈ Finset.range T, ⟪x t, θ t⟫_ℝ) + bodySupport K (-∑ t ∈ Finset.range T, θ t)

/-- Pointwise unfolding of `bodyRegret`. -/
theorem bodyRegret_apply (K : Set E) (x θ : ℕ → E) (T : ℕ) : bodyRegret K x θ T =
    (∑ t ∈ Finset.range T, ⟪x t, θ t⟫_ℝ) + bodySupport K (-∑ t ∈ Finset.range T, θ t) :=
  by rfl

/-- Upper bound `⟪x, y⟫ ≤ bodySupport K y` for any `x ∈ K` when `K` is compact. -/
theorem inner_le_bodySupport {K : Set E} (hKc : IsCompact K) {x : E} (hx : x ∈ K) (y : E) :
    ⟪x, y⟫_ℝ ≤ bodySupport K y :=
  le_csSup (hKc.image (continuous_id.inner continuous_const)).bddAbove ⟨x, hx, rfl⟩

/-- Attainment of `bodySupport K y` on any nonempty compact set `K`. -/
theorem exists_inner_eq_bodySupport {K : Set E} (hKc : IsCompact K) (hKne : K.Nonempty)
    (y : E) : ∃ x ∈ K, ⟪x, y⟫_ℝ = bodySupport K y := by
  have hc : Continuous fun x : E ↦ ⟪x, y⟫_ℝ := continuous_id.inner continuous_const
  obtain ⟨x, hxK, hxmax⟩ := hKc.exists_isMaxOn hKne hc.continuousOn
  exact ⟨x, hxK, le_antisymm (inner_le_bodySupport hKc hxK y)
    (csSup_le (hKne.image _) fun _ ⟨z, hzK, h⟩ ↦ h ▸ hxmax hzK)⟩

/-- Evenness `bodySupport K (-y) = bodySupport K y` for centrally symmetric `K`. -/
theorem bodySupport_neg {K : Set E} (hKsym : ∀ x ∈ K, -x ∈ K) (y : E) :
    bodySupport K (-y) = bodySupport K y := by
  rw [bodySupport_apply, bodySupport_apply]; congr 1; ext r
  exact ⟨fun ⟨x, hx, h⟩ ↦ ⟨-x, hKsym x hx, by simpa using h⟩,
    fun ⟨x, hx, h⟩ ↦ ⟨-x, hKsym x hx, by simpa using h⟩⟩

/-- `bodySupport K 0 = 0` for any nonempty set `K`. -/
@[simp] theorem bodySupport_zero {K : Set E} (hKne : K.Nonempty) : bodySupport K 0 = 0 := by
  obtain ⟨x, hx⟩ := hKne
  have him : ((fun z : E ↦ ⟪z, (0 : E)⟫_ℝ) '' K) = {0} := by
    ext r; simp only [inner_zero_right, Set.mem_image, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ ⟨x, hx, h.symm⟩⟩
  rw [bodySupport_apply, him, csSup_singleton]

/-- Nonnegativity of `bodySupport K y` when `0 ∈ K` and `K` is compact. -/
theorem bodySupport_nonneg {K : Set E} (hKc : IsCompact K) (hK0 : (0 : E) ∈ K) (y : E) :
    0 ≤ bodySupport K y := by simpa using inner_le_bodySupport hKc hK0 y

/-- On `lpBall d p` (`1 < p`), `bodySupport (lpBall d p)` equals `supportFun p`. -/
theorem bodySupport_lpBall {d : ℕ} {p : ℝ} (hp : 1 < p) (y : EuclideanSpace ℝ (Fin d)) :
    bodySupport (lpBall d p) y = supportFun p y := (supportFun_eq_sSup_lpBall hp y).symm

/-- On `lpBall d p` (`1 < p`), `bodySlack (lpBall d p)` equals `slack p`. -/
theorem bodySlack_lpBall {d : ℕ} {p : ℝ} (hp : 1 < p)
    (θ : ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ) : bodySlack (lpBall d p) θ T = slack p θ T := by
  simp only [bodySlack_apply, slack_apply, cumLossNorm_apply, negCumLoss_apply,
    bodySupport_lpBall hp]

/-- On `lpBall d p` (`1 < p`), `bodyRegret (lpBall d p)` equals `regret p`. -/
theorem bodyRegret_lpBall {d : ℕ} {p : ℝ} (hp : 1 < p)
    (x θ : ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ) :
    bodyRegret (lpBall d p) x θ T = regret p x θ T := by
  simp only [bodyRegret_apply, regret_apply, negCumLoss_apply, bodySupport_lpBall hp]

/-- Lemma `lem:doubling` on a centrally symmetric compact set `K`: if each fixed-budget learner
`L B s₀` plays in `K` and guarantees `∑ t ∈ Ico s₀ e, ⟪L B s₀ θ t - u, θ t⟫ ≤ C0 * √(b * B)`
whenever its prefix shifted loss is at most `B + 2`, then the doubling scheme plays in `K` and
satisfies `Reg_T ≤ C * (b + √(b * Δ_T))` with `C = (3 / 2) * C1 ^ 2 + C1` depending only on
`C0` (`C1 = √2 * C0 / (1 - 2 ^ (-1 / 2))`). -/
theorem doubling_scheme_regret {K : Set E} (hKc : IsCompact K) (hKne : K.Nonempty)
    (hKsym : ∀ x ∈ K, -x ∈ K) {b C0 : ℝ} (hb : 0 < b) (hC0 : 0 < C0)
    (L : ℝ → ℕ → (ℕ → E) → ℕ → E) (θ : ℕ → E) (T : ℕ)
    (hθ : ∀ t < T, bodySupport K (θ t) ≤ 1)
    (hmem : ∀ B s₀ t, b ≤ B → s₀ ≤ t → L B s₀ θ t ∈ K)
    (h_prefix : ∀ B s₀ e, b ≤ B → s₀ ≤ e → e ≤ T →
      (∑ t ∈ Finset.Ico s₀ e, bodyShiftedLoss K (L B s₀ θ t) (θ t)) ≤ B + 2 →
      ∀ u ∈ K, (∑ t ∈ Finset.Ico s₀ e, ⟪L B s₀ θ t - u, θ t⟫_ℝ) ≤ C0 * Real.sqrt (b * B)) :
    let C1 := Real.sqrt 2 * C0 / (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))
    let C := (3 / 2 : ℝ) * C1 ^ 2 + C1
    (∀ t, doublingAction (bodySupport K) b L θ t ∈ K) ∧ 0 ≤ bodySlack K θ T ∧
      bodyRegret K (doublingAction (bodySupport K) b L θ) θ T ≤
        C * (b + Real.sqrt (b * bodySlack K θ T)) := by
  intro C1 C
  have h_sl : ∀ B s₀ t, b ≤ B → s₀ ≤ t → t < T →
      0 ≤ bodySupport K (θ t) + ⟪L B s₀ θ t, θ t⟫_ℝ ∧
        bodySupport K (θ t) + ⟪L B s₀ θ t, θ t⟫_ℝ ≤ 2 := fun B s₀ t hB hs₀ ht ↦ by
    have hxK := hmem B s₀ t hB hs₀
    have hlow := inner_le_bodySupport hKc (hKsym _ hxK) (θ t); rw [inner_neg_left] at hlow
    exact ⟨by linarith, by linarith [inner_le_bodySupport hKc hxK (θ t), hθ t ht]⟩
  obtain ⟨hslack_nn, _, hreg_le⟩ := doubling_regret_le (bodySupport K)
    (fun _ hu y ↦ inner_le_bodySupport hKc hu y) (exists_inner_eq_bodySupport hKc hKne)
    (bodySupport_neg hKsym) hb hC0 L θ T h_sl (by simpa only [bodyShiftedLoss_apply] using h_prefix)
  refine ⟨fun t ↦ doublingAction_mem _ hb L θ hmem t, hslack_nn, ?_⟩
  rw [bodyRegret_apply, bodySlack_apply]
  exact hreg_le.trans (by
    rw [← bodySlack_apply, mul_add]; exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (by dsimp [C]; linarith [sq_nonneg C1]) (Real.sqrt_nonneg _)))

end BodyDoubling

/-! ### 2. Euclidean Small-Loss Bound via Lorentz-Cone Weights (`prop:euclidean-prior`) -/

section EuclideanPrior

/-- At `p = 2`, `primalNorm 2 x = ‖x‖`. -/
theorem primalNorm_two {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : primalNorm 2 x = ‖x‖ := by
  rw [primalNorm_apply, Convex.lpVecNorm_apply, EuclideanSpace.norm_eq]
  have h : ∑ i : Fin d, |x.ofLp i| ^ (2 : ℝ) = ∑ i : Fin d, ‖x i‖ ^ 2 := Finset.sum_congr rfl
    fun i _ ↦ by rw [Real.norm_eq_abs, ← Real.rpow_natCast |x.ofLp i| 2, Nat.cast_ofNat]
  rw [h, Real.sqrt_eq_rpow, one_div]

/-- Membership characterization for the Euclidean unit ball `lpBall d 2`. -/
theorem mem_lpBall_two_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ lpBall d 2 ↔ ‖x‖ ≤ 1 := by rw [mem_lpBall_iff, primalNorm_two]

/-- Lorentz-cone log-cosh potential `Φ_η(y) = (2 / η) * log (cosh ((η / 2) * ‖y‖))`. -/
def euclideanPot {d : ℕ} (η : ℝ) (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (2 / η) * Real.log (Real.cosh ((η / 2) * ‖y‖))

/-- Function-level unfolding of `euclideanPot`. -/
theorem euclideanPot_def {d : ℕ} (η : ℝ) :
    euclideanPot (d := d) η = fun y ↦ (2 / η) * Real.log (Real.cosh ((η / 2) * ‖y‖)) := by rfl

/-- Pointwise unfolding of `euclideanPot`. -/
theorem euclideanPot_apply {d : ℕ} (η : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    euclideanPot η y = (2 / η) * Real.log (Real.cosh ((η / 2) * ‖y‖)) := by rfl

/-- At `y = 0`, `euclideanPot η 0 = 0`. -/
@[simp] theorem euclideanPot_zero {d : ℕ} (η : ℝ) :
    euclideanPot (d := d) η 0 = 0 := by simp [euclideanPot_apply]

/-- Normalized Lorentz-cone multiplicative weights action
`x_η(y) = tanh((η / 2) * ‖y‖) * y / ‖y‖` (`0` at `y = 0`). -/
def euclideanBaseAction {d : ℕ} (η : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  if y = 0 then 0 else (Real.tanh ((η / 2) * ‖y‖) / ‖y‖) • y

/-- Function-level unfolding of `euclideanBaseAction`. -/
theorem euclideanBaseAction_def {d : ℕ} (η : ℝ) : euclideanBaseAction (d := d) η =
    fun y ↦ if y = 0 then 0 else (Real.tanh ((η / 2) * ‖y‖) / ‖y‖) • y := by rfl

/-- Pointwise unfolding of `euclideanBaseAction`. -/
theorem euclideanBaseAction_apply {d : ℕ} (η : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    euclideanBaseAction η y = if y = 0 then 0 else (Real.tanh ((η / 2) * ‖y‖) / ‖y‖) • y :=
  by rfl

/-- At `y = 0`, `euclideanBaseAction η 0 = 0`. -/
@[simp] theorem euclideanBaseAction_zero {d : ℕ} (η : ℝ) :
    euclideanBaseAction (d := d) η 0 = 0 := by simp [euclideanBaseAction_apply]

/-- For `η > 0`, `euclideanBaseAction η y` always lies in the Euclidean unit ball `lpBall d 2`. -/
theorem euclideanBaseAction_mem {d : ℕ} {η : ℝ} (hη : 0 < η) (y : EuclideanSpace ℝ (Fin d)) :
    euclideanBaseAction η y ∈ lpBall d 2 := by
  rw [mem_lpBall_two_iff, euclideanBaseAction_apply]; split_ifs with hy
  · simp
  · have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy
    have htn : 0 ≤ Real.tanh ((η / 2) * ‖y‖) := by
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_nonneg (Real.sinh_nonneg_iff.mpr (by positivity)) (Real.cosh_pos _).le
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_nonneg htn, abs_of_pos hyn,
      div_mul_cancel₀ _ hyn.ne']; exact (Real.tanh_lt_one _).le

/-- Nonnegativity `0 ≤ euclideanPot η y` for `η > 0`. -/
theorem euclideanPot_nonneg {d : ℕ} {η : ℝ} (hη : 0 < η) (y : EuclideanSpace ℝ (Fin d)) :
    0 ≤ euclideanPot η y := mul_nonneg (by positivity) (Real.log_nonneg (Real.one_le_cosh _))

/-- Lower bound `‖y‖ - (2 * Real.log 2) / η ≤ euclideanPot η y` for `η > 0`. -/
theorem norm_sub_div_le_euclideanPot {d : ℕ} {η : ℝ} (hη : 0 < η) (y : EuclideanSpace ℝ (Fin d)) :
    ‖y‖ - (2 * Real.log 2) / η ≤ euclideanPot η y := by
  have hcosh : Real.exp ((η / 2) * ‖y‖) / 2 ≤ Real.cosh ((η / 2) * ‖y‖) := by
    rw [Real.cosh_eq]; linarith [Real.exp_pos (-((η / 2) * ‖y‖))]
  have hlog : (η / 2) * ‖y‖ - Real.log 2 ≤ Real.log (Real.cosh ((η / 2) * ‖y‖)) :=
    (by rw [Real.log_div (Real.exp_pos _).ne' two_ne_zero, Real.log_exp] :
      (η / 2) * ‖y‖ - Real.log 2 = Real.log (Real.exp ((η / 2) * ‖y‖) / 2)) ▸
      Real.log_le_log (by positivity) hcosh
  rw [euclideanPot_apply, show ‖y‖ - (2 * Real.log 2) / η =
    (2 / η) * ((η / 2) * ‖y‖ - Real.log 2) by field_simp [hη.ne']]
  exact mul_le_mul_of_nonneg_left hlog (by positivity)

private lemma sinh_div_monotoneOn : MonotoneOn (fun t : ℝ ↦ Real.sinh t / t) (Set.Ioi 0) := by
  let g : ℝ → ℝ := fun t ↦ t * Real.cosh t - Real.sinh t
  have hg_d : ∀ t : ℝ, HasDerivAt g (t * Real.sinh t) t := fun t ↦
    (((hasDerivAt_id' t).mul (Real.hasDerivAt_cosh t)).sub (Real.hasDerivAt_sinh t)).congr_deriv
      (by ring)
  have hg_mono : MonotoneOn g (Set.Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun t _ ↦ (hg_d t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hg_d t).differentiableAt.differentiableWithinAt) fun t ht ↦ by
      rw [(hg_d t).deriv]; exact mul_nonneg (interior_subset ht)
        (Real.sinh_nonneg_iff.mpr (interior_subset ht))
  have hf_d : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt (fun s : ℝ ↦ Real.sinh s / s) (g t / t ^ 2) t :=
    fun t ht ↦ ((Real.hasDerivAt_sinh t).div (hasDerivAt_id' t) ht.ne').congr_deriv
      (by dsimp [g]; ring)
  refine monotoneOn_of_deriv_nonneg (convex_Ioi 0)
    (fun t ht ↦ (hf_d t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hf_d t (interior_subset ht)).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
  rw [(hf_d t (interior_subset ht)).deriv]
  have hg_nn : g 0 ≤ g t := hg_mono (Set.mem_Ici.mpr le_rfl)
    (Set.mem_Ici.mpr (interior_subset ht).le) (interior_subset ht).le
  simp only [g, zero_mul, Real.sinh_zero, sub_zero] at hg_nn; exact div_nonneg hg_nn (sq_nonneg t)

private lemma convexOn_cosh_sqrt :
    ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun z ↦ Real.cosh (Real.sqrt z)) := by
  let f : ℝ → ℝ := fun z ↦ Real.cosh (Real.sqrt z)
  have hf_d : ∀ z ∈ Set.Ioi (0 : ℝ),
      HasDerivAt f (Real.sinh (Real.sqrt z) / (2 * Real.sqrt z)) z := fun z hz ↦
    ((Real.hasDerivAt_cosh (Real.sqrt z)).comp z (Real.hasDerivAt_sqrt hz.ne')).congr_deriv
      (by ring)
  have hf'_mono : MonotoneOn (deriv f) (interior (Set.Ici 0)) := by
    rw [interior_Ici]; intro a ha b hb hab; rw [(hf_d a ha).deriv, (hf_d b hb).deriv]
    have hm := sinh_div_monotoneOn (Real.sqrt_pos.mpr ha) (Real.sqrt_pos.mpr hb)
      (Real.sqrt_le_sqrt hab)
    linarith [mul_le_mul_of_nonneg_left hm (by norm_num : (0 : ℝ) ≤ 1 / 2),
      show Real.sinh (Real.sqrt a) / (2 * Real.sqrt a) =
        (1 / 2) * (Real.sinh (Real.sqrt a) / Real.sqrt a) by ring,
      show Real.sinh (Real.sqrt b) / (2 * Real.sqrt b) =
        (1 / 2) * (Real.sinh (Real.sqrt b) / Real.sqrt b) by ring]
  refine hf'_mono.convexOn_of_deriv (convex_Ici 0)
    (Real.continuous_cosh.comp Real.continuous_sqrt).continuousOn ?_
  rw [interior_Ici]; exact fun z hz ↦ (hf_d z hz).differentiableAt.differentiableWithinAt

private lemma cosh_norm_sub_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : E) (hu : u ≠ 0) (hv : v ≠ 0) : Real.cosh ‖u - v‖ ≤
      Real.cosh ‖u‖ * Real.cosh ‖v‖ - (⟪u, v⟫_ℝ / (‖u‖ * ‖v‖)) * Real.sinh ‖u‖ * Real.sinh ‖v‖ := by
  have hu0 : 0 < ‖u‖ := norm_pos_iff.mpr hu; have hv0 : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let α : ℝ := ⟪u, v⟫_ℝ / (‖u‖ * ‖v‖)
  obtain ⟨hα1, hα2⟩ := abs_le.mp (show |α| ≤ 1 by
    rw [abs_div, abs_of_pos (mul_pos hu0 hv0), div_le_one (mul_pos hu0 hv0)]
    exact abs_real_inner_le_norm u v)
  have hz : ‖u - v‖ ^ 2 = ((1 + α) / 2) * (‖u‖ - ‖v‖) ^ 2 + ((1 - α) / 2) * (‖u‖ + ‖v‖) ^ 2 := by
    have hinner : ‖u‖ * ‖v‖ * α = ⟪u, v⟫_ℝ := by dsimp [α]; field_simp [hu0.ne', hv0.ne']
    rw [norm_sub_sq_real]; linear_combination 2 * hinner
  have hconv := convexOn_cosh_sqrt.2 (Set.mem_Ici.mpr (sq_nonneg (‖u‖ - ‖v‖)))
    (Set.mem_Ici.mpr (sq_nonneg (‖u‖ + ‖v‖))) (by linarith : 0 ≤ (1 + α) / 2)
    (by linarith : 0 ≤ (1 - α) / 2) (by ring)
  simp only [smul_eq_mul] at hconv
  rw [← hz, Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs,
    Real.cosh_abs, Real.cosh_abs, Real.cosh_sub, Real.cosh_add] at hconv
  exact hconv.trans_eq (by dsimp [α]; ring)

private lemma exp_neg_sub_bound {t : ℝ} (ht : 0 ≤ t) : t - (1 - Real.exp (-t)) ≤ t ^ 2 / 2 := by
  let h : ℝ → ℝ := fun s ↦ 1 - s + s ^ 2 / 2 - Real.exp (-s)
  have hd : ∀ s : ℝ, HasDerivAt h (-1 + s + Real.exp (-s)) s := fun s ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x + x ^ 2 / 2) (-1 + s) s :=
      (((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id' s)).add
        (((hasDerivAt_id' s).pow 2).div_const 2)).congr_deriv (by simp)
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-s)) s :=
      ((Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_id' s).neg).congr_deriv (by simp)
    exact (h1.sub h2).congr_deriv (by ring)
  have hmono : MonotoneOn h (Set.Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun s _ ↦ (hd s).continuousAt.continuousWithinAt)
    (fun s _ ↦ (hd s).differentiableAt.differentiableWithinAt) fun s _ ↦ by
      rw [(hd s).deriv]; linarith [Real.add_one_le_exp (-s)]
  have hle := hmono (Set.mem_Ici.mpr le_rfl) ht ht; dsimp [h] at hle; norm_num at hle; linarith

private lemma euclideanPot_bregman_aux {d : ℕ} {η : ℝ} (hη : 0 < η)
    (y θ : EuclideanSpace ℝ (Fin d)) :
    euclideanPot η (y - θ) - euclideanPot η y + ⟪euclideanBaseAction η y, θ⟫_ℝ ≤
      (η / 2) * ‖θ‖ * shiftedLoss 2 (euclideanBaseAction η y) θ := by
  rw [shiftedLoss_apply, supportFun_two]; by_cases hθ : θ = 0; · subst hθ; simp
  have hθn : 0 < ‖θ‖ := norm_pos_iff.mpr hθ
  let u := (η / 2) • y; let v := (η / 2) • θ
  have hun : ‖u‖ = (η / 2) * ‖y‖ := by simp [u, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hvn : ‖v‖ = (η / 2) * ‖θ‖ := by simp [v, norm_smul, Real.norm_of_nonneg (by positivity)]
  have huvn : ‖u - v‖ = (η / 2) * ‖y - θ‖ := by
    rw [show u - v = (η / 2) • (y - θ) by dsimp [u, v]; module, norm_smul,
      Real.norm_of_nonneg (by positivity)]
  let γ : ℝ := ⟪euclideanBaseAction η y, θ⟫_ℝ / ‖θ‖
  have hγ_nn : 0 ≤ 1 + γ := by
    have hcs := (abs_real_inner_le_norm (euclideanBaseAction η y) θ).trans
      (mul_le_of_le_one_left hθn.le (mem_lpBall_two_iff.mp (euclideanBaseAction_mem hη y)))
    have hdiv : |γ| ≤ 1 := by dsimp [γ]; rw [abs_div, abs_of_pos hθn, div_le_one hθn]; exact hcs
    linarith [(abs_le.mp hdiv).1]
  have hcosh_le : Real.cosh ‖u - v‖ ≤ Real.cosh ‖u‖ * (Real.cosh ‖v‖ - γ * Real.sinh ‖v‖) := by
    by_cases hy : y = 0; · subst hy; simp [u, γ, euclideanBaseAction_zero]
    have hy_ne : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
    have hcs := cosh_norm_sub_le u v (by rw [ne_eq, ← norm_eq_zero, hun]; positivity)
      (by rw [ne_eq, ← norm_eq_zero, hvn]; positivity)
    have h1 : ⟪u, v⟫_ℝ / (‖u‖ * ‖v‖) = ⟪y, θ⟫_ℝ / (‖y‖ * ‖θ‖) := by
      simp only [u, v, real_inner_smul_left, real_inner_smul_right, hun, hvn]
      field_simp [hη.ne', hy_ne, hθn.ne']
    have h2 : Real.sinh ‖u‖ = Real.tanh ((η / 2) * ‖y‖) * Real.cosh ‖u‖ := by
      rw [hun, Real.tanh_eq_sinh_div_cosh, div_mul_cancel₀ _ (Real.cosh_pos _).ne']
    have h3 : γ = Real.tanh ((η / 2) * ‖y‖) * (⟪y, θ⟫_ℝ / (‖y‖ * ‖θ‖)) := by
      dsimp [γ]; rw [euclideanBaseAction_apply, ite_eq_right_iff.mpr (fun h ↦ (hy h).elim),
        real_inner_smul_left]; field_simp [hy_ne, hθn.ne']
    rw [show ⟪u, v⟫_ℝ / (‖u‖ * ‖v‖) * Real.sinh ‖u‖ = Real.cosh ‖u‖ * γ by
      rw [h1, h2, h3]; ring] at hcs; linarith [hcs]
  have hprod : Real.exp (-‖v‖) * Real.cosh ‖u - v‖ / Real.cosh ‖u‖ ≤
      1 - ((1 - Real.exp (-(2 * ‖v‖))) / 2) * (1 + γ) := by
    have hexp1 : Real.exp (-‖v‖) * Real.exp ‖v‖ = 1 := by simp [← Real.exp_add]
    have hexp2 : Real.exp (-‖v‖) * Real.exp (-‖v‖) = Real.exp (-(2 * ‖v‖)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hid1 : Real.exp (-‖v‖) * (Real.cosh ‖v‖ - γ * Real.sinh ‖v‖) =
        1 - ((1 - Real.exp (-(2 * ‖v‖))) / 2) * (1 + γ) := by
      rw [Real.cosh_eq ‖v‖, Real.sinh_eq ‖v‖]
      linear_combination (1 - γ) / 2 * hexp1 + (1 + γ) / 2 * hexp2
    have hdiv := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hcosh_le (Real.exp_pos (-‖v‖)).le) (Real.cosh_pos ‖u‖).le
    have hsimp : Real.exp (-‖v‖) * (Real.cosh ‖u‖ * (Real.cosh ‖v‖ - γ * Real.sinh ‖v‖)) /
        Real.cosh ‖u‖ = Real.exp (-‖v‖) * (Real.cosh ‖v‖ - γ * Real.sinh ‖v‖) := by
      field_simp [(Real.cosh_pos ‖u‖).ne']
    exact (hdiv.trans_eq hsimp).trans_eq hid1
  have hlog : -‖v‖ + Real.log (Real.cosh ‖u - v‖) - Real.log (Real.cosh ‖u‖) ≤
      -((1 - Real.exp (-(2 * ‖v‖))) / 2) * (1 + γ) := by
    have h1 := (Real.log_le_sub_one_of_pos (by positivity :
      0 < Real.exp (-‖v‖) * Real.cosh ‖u - v‖ / Real.cosh ‖u‖)).trans (sub_le_sub_right hprod 1)
    rw [Real.log_div (by positivity) (Real.cosh_pos _).ne',
      Real.log_mul (Real.exp_pos _).ne' (Real.cosh_pos _).ne', Real.log_exp] at h1; linarith
  have hpot : euclideanPot η (y - θ) - euclideanPot η y + ⟪euclideanBaseAction η y, θ⟫_ℝ ≤
      (‖θ‖ - (1 - Real.exp (-(η * ‖θ‖))) / η) * (1 + γ) := by
    have hscaled := mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ 2 / η)
    have h2v : 2 * ‖v‖ = η * ‖θ‖ := by rw [hvn]; ring
    have h2vn : (2 / η) * ‖v‖ = ‖θ‖ := by rw [hvn]; field_simp [hη.ne']
    have hγθ : ⟪euclideanBaseAction η y, θ⟫_ℝ = ‖θ‖ * γ := by dsimp [γ]; field_simp [hθn.ne']
    rw [euclideanPot_apply, euclideanPot_apply, ← hun, ← huvn, hγθ]; rw [h2v] at hscaled
    have hrew : (2 / η) * (-((1 - Real.exp (-(η * ‖θ‖))) / 2) * (1 + γ)) + ‖θ‖ + ‖θ‖ * γ =
        (‖θ‖ - (1 - Real.exp (-(η * ‖θ‖))) / η) * (1 + γ) := by field_simp [hη.ne']; ring
    linarith
  have hexp_t : ‖θ‖ - (1 - Real.exp (-(η * ‖θ‖))) / η ≤ (η / 2) * ‖θ‖ ^ 2 := by
    have hb := div_le_div_of_nonneg_right (exp_neg_sub_bound (mul_nonneg hη.le hθn.le)) hη.le
    rw [show ‖θ‖ - (1 - Real.exp (-(η * ‖θ‖))) / η =
      (η * ‖θ‖ - (1 - Real.exp (-(η * ‖θ‖)))) / η by field_simp [hη.ne'],
      show (η / 2) * ‖θ‖ ^ 2 = ((η * ‖θ‖) ^ 2 / 2) / η by field_simp [hη.ne']]; exact hb
  exact hpot.trans ((mul_le_mul_of_nonneg_right hexp_t hγ_nn).trans_eq
    (by dsimp [γ]; field_simp [hθn.ne']))

private lemma hasDerivAt_euclideanScalarPot {η : ℝ} (hη : 0 < η) (r : ℝ) :
    HasDerivAt (fun t ↦ (2 / η) * Real.log (Real.cosh ((η / 2) * t)))
      (Real.tanh ((η / 2) * r)) r :=
  (((Real.hasDerivAt_cosh _).comp r (by simpa using (hasDerivAt_id' r).const_mul (η / 2))).log
    (Real.cosh_pos _).ne').const_mul (2 / η) |>.congr_deriv
      (by dsimp; rw [Real.tanh_eq_sinh_div_cosh]; field_simp [hη.ne'])

/-- Gradient identity `HasGradientAt (euclideanPot η) (euclideanBaseAction η y) y` for `η > 0`. -/
theorem euclideanPot_hasGradientAt {d : ℕ} {η : ℝ} (hη : 0 < η) (y : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (euclideanPot η) (euclideanBaseAction η y) y := by
  by_cases hy : y = 0
  · subst hy; rw [HasGradientAt, HasGradientAtFilter, euclideanBaseAction_zero, map_zero]
    change HasFDerivAt (euclideanPot η) (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) 0
    rw [hasFDerivAt_iff_tendsto]
    refine squeeze_zero (g := fun z ↦ (η / 2) * ‖z‖) (fun _ ↦ by positivity) (fun z ↦ ?_)
      (((continuous_const (y := η / 2)).mul continuous_norm).tendsto' 0 0 (by simp))
    simp only [euclideanPot_zero, sub_zero, zero_apply, Real.norm_eq_abs,
      abs_of_nonneg (euclideanPot_nonneg hη z)]
    have h0 := euclideanPot_bregman_aux hη 0 (-z)
    simp only [zero_sub, neg_neg, euclideanPot_zero, sub_zero, euclideanBaseAction_zero,
      inner_zero_left, add_zero, shiftedLoss_apply, supportFun_two, norm_neg] at h0
    by_cases hz : z = 0; · simp [hz]
    have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hdiv : ‖z‖⁻¹ * euclideanPot η z ≤ ‖z‖⁻¹ * (η / 2 * ‖z‖ * ‖z‖) :=
      mul_le_mul_of_nonneg_left h0 (inv_nonneg.mpr hzn.le)
    exact hdiv.trans_eq (by field_simp [hzn.ne'])
  · have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy
    have hsqrt := (Real.hasDerivAt_sqrt (pow_ne_zero 2 hyn.ne')).comp_hasFDerivAt y
      (hasStrictFDerivAt_norm_sq y).hasFDerivAt
    have hfn : ((fun x ↦ Real.sqrt x) ∘ fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ 2) = norm := by
      ext z; exact Real.sqrt_sq (norm_nonneg z)
    rw [hfn, Real.sqrt_sq hyn.le] at hsqrt
    have hnorm : HasFDerivAt (norm : EuclideanSpace ℝ (Fin d) → ℝ) ((‖y‖)⁻¹ • innerSL ℝ y) y := by
      refine hsqrt.congr_fderiv ?_; ext v; simp [two_smul]; field_simp [hyn.ne']; ring
    rw [HasGradientAt, HasGradientAtFilter, euclideanBaseAction_apply,
      ite_eq_right_iff.mpr (fun h ↦ (hy h).elim)]
    refine ((hasDerivAt_euclideanScalarPot hη ‖y‖).comp_hasFDerivAt y hnorm).congr_fderiv ?_
    ext v; simp; ring

/-- Explicit gradient formula `gradient (euclideanPot η) y = euclideanBaseAction η y`. -/
theorem gradient_euclideanPot {d : ℕ} {η : ℝ} (hη : 0 < η) (y : EuclideanSpace ℝ (Fin d)) :
    gradient (euclideanPot η) y = euclideanBaseAction η y :=
  (euclideanPot_hasGradientAt hη y).gradient

/-- Shifted-loss Bregman stability of `euclideanPot η` for any `η > 0` and `y, θ`:
`D_{Φ_η}(y - θ, y) ≤ (η / 2) * ‖θ‖ * ℓ^+(x_η(y), θ)`. -/
theorem bregmanDiv_euclideanPot_le {d : ℕ} {η : ℝ} (hη : 0 < η) (y θ : EuclideanSpace ℝ (Fin d)) :
    bregmanDiv (euclideanPot η) (y - θ) y ≤
      (η / 2) * ‖θ‖ * shiftedLoss 2 (euclideanBaseAction η y) θ := by
  rw [bregmanDiv_apply, gradient_euclideanPot hη y, show (y - θ) - y = -θ by abel,
    inner_neg_right, sub_neg_eq_add]; exact euclideanPot_bregman_aux hη y θ

/-- Negative cumulative loss over an epoch starting at `s₀`: `-∑ r ∈ Ico s₀ t, θ r`. -/
def euclideanEpochNegSum {d : ℕ} (s₀ t : ℕ) (θ : ℕ → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) := - ∑ r ∈ Finset.Ico s₀ t, θ r

/-- Pointwise unfolding of `euclideanEpochNegSum`. -/
theorem euclideanEpochNegSum_apply {d : ℕ} (s₀ t : ℕ) (θ : ℕ → EuclideanSpace ℝ (Fin d)) :
    euclideanEpochNegSum s₀ t θ = - ∑ r ∈ Finset.Ico s₀ t, θ r := by rfl

/-- Fixed-budget epoch base learner playing `euclideanBaseAction (1 / (2 * √B))` on the
epoch's negative cumulative loss. -/
def euclideanEpochLearner {d : ℕ} (B : ℝ) (s₀ : ℕ)
    (θ : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) : EuclideanSpace ℝ (Fin d) :=
  euclideanBaseAction (1 / (2 * Real.sqrt B)) (euclideanEpochNegSum s₀ t θ)

/-- Pointwise unfolding of `euclideanEpochLearner`. -/
theorem euclideanEpochLearner_apply {d : ℕ} (B : ℝ) (s₀ : ℕ)
    (θ : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) : euclideanEpochLearner B s₀ θ t =
    euclideanBaseAction (1 / (2 * Real.sqrt B)) (euclideanEpochNegSum s₀ t θ) := by rfl

private lemma sum_Ico_sub_succ (f : ℕ → ℝ) {s₀ e : ℕ} (hse : s₀ ≤ e) :
    ∑ t ∈ Finset.Ico s₀ e, (f t - f (t + 1)) = f s₀ - f e := by
  induction e, hse using Nat.le_induction with
  | base => simp | succ k hk ih => rw [Finset.sum_Ico_succ_top hk, ih]; ring

/-- Per-epoch regret bound: for `1 ≤ B`, any prefix `[s₀, e)` with shifted loss at most `B + 2`
has comparator regret at most `(3 / 4 + 4 * Real.log 2) * √B`. -/
theorem euclideanEpoch_prefix_regret_le {d : ℕ} {B : ℝ} (hB : 1 ≤ B) {s₀ e : ℕ} (hse : s₀ ≤ e)
    (θ : ℕ → EuclideanSpace ℝ (Fin d)) (hθ : ∀ t ∈ Finset.Ico s₀ e, supportFun 2 (θ t) ≤ 1)
    (h_sl : ∑ t ∈ Finset.Ico s₀ e, shiftedLoss 2 (euclideanEpochLearner B s₀ θ t) (θ t) ≤ B + 2)
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ lpBall d 2) :
    ∑ t ∈ Finset.Ico s₀ e, ⟪euclideanEpochLearner B s₀ θ t - u, θ t⟫_ℝ ≤
      (3 / 4 + 4 * Real.log 2) * Real.sqrt B := by
  have hBpos : 0 < B := lt_of_lt_of_le zero_lt_one hB
  let η : ℝ := 1 / (2 * Real.sqrt B); have hη : 0 < η := by positivity
  let Y : ℕ → EuclideanSpace ℝ (Fin d) := fun t ↦ euclideanEpochNegSum s₀ t θ
  have hY_s0 : Y s₀ = 0 := by simp [Y, euclideanEpochNegSum_apply]
  have hY_succ : ∀ t, s₀ ≤ t → Y (t + 1) = Y t - θ t := fun t ht ↦ by
    simp only [Y, euclideanEpochNegSum_apply, Finset.sum_Ico_succ_top ht, neg_add, sub_eq_add_neg]
  have hsum_act := Finset.sum_le_sum fun t ht ↦ by
    have hb := euclideanPot_bregman_aux hη (Y t) (θ t)
    have hact_eq : euclideanBaseAction η (Y t) = euclideanEpochLearner B s₀ θ t := rfl
    have hmem : euclideanEpochLearner B s₀ θ t ∈ lpBall d 2 :=
      hact_eq ▸ euclideanBaseAction_mem hη (Y t)
    rw [hact_eq, ← hY_succ t (Finset.mem_Ico.mp ht).1] at hb
    have hθ_norm : ‖θ t‖ ≤ 1 := by simpa [supportFun_two] using hθ t ht
    change ⟪euclideanEpochLearner B s₀ θ t, θ t⟫_ℝ ≤ euclideanPot η (Y t) -
      euclideanPot η (Y (t + 1)) + (η / 2) * shiftedLoss 2 (euclideanEpochLearner B s₀ θ t) (θ t)
    nlinarith [mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hθ_norm (by positivity : 0 ≤ η / 2))
      (shiftedLoss_nonneg one_lt_two hmem (θ t))]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_Ico_sub_succ (fun t ↦ euclideanPot η (Y t)) hse, hY_s0, euclideanPot_zero, zero_sub]
    at hsum_act
  have hu_bound : ∑ t ∈ Finset.Ico s₀ e, ⟪-u, θ t⟫_ℝ ≤
      euclideanPot η (Y e) + (2 * Real.log 2) / η := by
    have hsum_eq : ∑ t ∈ Finset.Ico s₀ e, ⟪-u, θ t⟫_ℝ = ⟪u, Y e⟫_ℝ := by
      simp only [inner_neg_left, Finset.sum_neg_distrib, Y, euclideanEpochNegSum_apply,
        inner_neg_right, inner_sum]
    have hcs : ⟪u, Y e⟫_ℝ ≤ ‖Y e‖ := ((abs_le.mp (abs_real_inner_le_norm u (Y e))).2).trans
      (mul_le_of_le_one_left (norm_nonneg _) (mem_lpBall_two_iff.mp hu))
    linarith [norm_sub_div_le_euclideanPot hη (Y e)]
  have hsub : ∑ t ∈ Finset.Ico s₀ e, ⟪euclideanEpochLearner B s₀ θ t - u, θ t⟫_ℝ =
      (∑ t ∈ Finset.Ico s₀ e, ⟪euclideanEpochLearner B s₀ θ t, θ t⟫_ℝ) +
        ∑ t ∈ Finset.Ico s₀ e, ⟪-u, θ t⟫_ℝ := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ ↦ by rw [sub_eq_add_neg, inner_add_left]
  have hmul_sl := mul_le_mul_of_nonneg_left h_sl (by positivity : 0 ≤ η / 2)
  have hterm1 : (η / 2) * (B + 2) ≤ (3 / 4 : ℝ) * Real.sqrt B :=
    (mul_le_mul_of_nonneg_left (by linarith : B + 2 ≤ 3 * B)
      (by positivity : 0 ≤ η / 2)).trans_eq <| by
      dsimp [η]; field_simp [hBpos.ne']; rw [Real.sq_sqrt hBpos.le]; ring
  have hterm2 : (2 * Real.log 2) / η = 4 * Real.log 2 * Real.sqrt B := by
    dsimp [η]; field_simp [hBpos.ne']; ring
  linarith

/-- Anytime Euclidean small-loss learner obtained by restarting `euclideanEpochLearner` via
shifted-loss doubling (`b = 1`). -/
def euclideanPriorAction {d : ℕ} (θ : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    EuclideanSpace ℝ (Fin d) := doublingAction (supportFun 2) 1 (euclideanEpochLearner (d := d)) θ t

/-- Function-level unfolding of `euclideanPriorAction`. -/
theorem euclideanPriorAction_def {d : ℕ} (θ : ℕ → EuclideanSpace ℝ (Fin d)) :
    euclideanPriorAction θ = doublingAction (supportFun 2) 1 (euclideanEpochLearner (d := d)) θ :=
  by rfl

/-- Pointwise unfolding of `euclideanPriorAction`. -/
theorem euclideanPriorAction_apply {d : ℕ} (θ : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    euclideanPriorAction θ t =
      doublingAction (supportFun 2) 1 (euclideanEpochLearner (d := d)) θ t := by rfl

/-- `euclideanPriorAction` is causal and plays inside the Euclidean unit ball `lpBall d 2`. -/
theorem euclideanPriorAction_causal (d : ℕ) :
    IsCausalAction d (lpBall d 2) (fun t θ ↦ euclideanPriorAction θ t) := by
  rw [isCausalAction_def]; refine ⟨fun t θ ↦ ?_, fun t θ₁ θ₂ hθ ↦ ?_⟩
  · rw [euclideanPriorAction_apply]
    exact doublingAction_mem (supportFun 2) zero_lt_one (euclideanEpochLearner (d := d)) θ
      (fun B s₀ r hB _ ↦ euclideanBaseAction_mem (by positivity : 0 < 1 / (2 * Real.sqrt B)) _) t
  · rw [euclideanPriorAction_apply, euclideanPriorAction_apply]
    refine doublingAction_causal (supportFun 2) 1 (euclideanEpochLearner (d := d))
      (fun B s₀ r φ₁ φ₂ hφ ↦ ?_) hθ
    simp only [euclideanEpochLearner_apply, euclideanEpochNegSum_apply]
    congr 2; exact Finset.sum_congr rfl fun s hs ↦ hφ s (Finset.mem_Ico.mp hs).2

/-- Proposition `prop:euclidean-prior`: on `lpBall d 2` with `‖θ_t‖₂ ≤ 1`, restarted
Lorentz-cone multiplicative weights `euclideanPriorAction` is causal and satisfies
`Reg_T ≤ C * (1 + √Δ_T)` simultaneously for every dimension `d` and horizon `T`, with a
universal dimension-independent constant `C`. -/
theorem euclidean_prior_regret :
    ∃ C : ℝ, 0 < C ∧ ∀ (d T : ℕ) (θ : ℕ → EuclideanSpace ℝ (Fin d)),
      (∀ t < T, supportFun 2 (θ t) ≤ 1) →
      IsCausalAction d (lpBall d 2) (fun t φ ↦ euclideanPriorAction φ t) ∧
        regret 2 (euclideanPriorAction θ) θ T ≤ C * (1 + Real.sqrt (slack 2 θ T)) := by
  let C0 : ℝ := 3 / 4 + 4 * Real.log 2
  have hC0 : 0 < C0 := by dsimp [C0]; linarith [Real.log_pos one_lt_two]
  let C1 : ℝ := Real.sqrt 2 * C0 / (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))
  let C : ℝ := (3 / 2 : ℝ) * C1 ^ 2 + C1
  have hq : (2 : ℝ) ^ (-(1 / 2 : ℝ)) < 1 :=
    (Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by norm_num : -(1 / 2 : ℝ) < 0)).trans_eq
      (Real.rpow_zero 2)
  have hC1_pos : 0 < C1 := div_pos (mul_pos (Real.sqrt_pos.mpr zero_lt_two) hC0) (sub_pos.2 hq)
  refine ⟨C, by dsimp [C]; positivity, fun d T θ hθ ↦ ⟨euclideanPriorAction_causal d, ?_⟩⟩
  have hmem : ∀ (B : ℝ) (s₀ t : ℕ), 1 ≤ B → s₀ ≤ t → t < T →
      euclideanEpochLearner B s₀ θ t ∈ lpBall d 2 := fun B s₀ t hB _ _ ↦ by
    rw [euclideanEpochLearner_apply]
    exact euclideanBaseAction_mem (by positivity : 0 < 1 / (2 * Real.sqrt B)) _
  have hpref : ∀ (B : ℝ) (s₀ e : ℕ), 1 ≤ B → s₀ ≤ e → e ≤ T →
      (∑ t ∈ Finset.Ico s₀ e, shiftedLoss 2 (euclideanEpochLearner B s₀ θ t) (θ t)) ≤ B + 2 →
      ∀ u ∈ lpBall d 2,
        (∑ t ∈ Finset.Ico s₀ e, ⟪euclideanEpochLearner B s₀ θ t - u, θ t⟫_ℝ) ≤
          C0 * Real.sqrt (1 * B) := fun B s₀ e hB hse heT hsl u hu ↦ by
    simpa only [one_mul] using euclideanEpoch_prefix_regret_le hB hse θ
      (fun t ht ↦ hθ t ((Finset.mem_Ico.mp ht).2.trans_le heT)) hsl hu
  have hdbl := doubling_regret_lpBall (d := d) (p := 2) one_lt_two (b := 1) zero_lt_one hC0
    (euclideanEpochLearner (d := d)) θ T hθ hmem hpref
  rw [euclideanPriorAction_def]
  exact hdbl.trans (by
    have hC1_le : C1 ≤ C := by dsimp [C]; linarith [sq_nonneg C1]
    have hsplit : C * 1 + C1 * Real.sqrt (1 * slack 2 θ T) ≤ C * (1 + Real.sqrt (slack 2 θ T)) := by
      rw [one_mul, mul_add, mul_one]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hC1_le (Real.sqrt_nonneg _))
    simpa only [C, C1] using hsplit)

end EuclideanPrior

/-! ### 3. General-Body and $\ell_p$ Bounds from MetaGrad (`prop:metagrad-prior`) -/

section MetaGradPrior

private lemma sq_sub_le_two_mul_add {a c : ℝ} (ha0 : 0 ≤ a) (ha2 : a ≤ 2)
    (hc0 : 0 ≤ c) (hc2 : c ≤ 2) : (a - c) ^ 2 ≤ 2 * (a + c) := by
  rcases le_total c a with hca | hac
  · nlinarith [pow_le_pow_left₀ (sub_nonneg.2 hca) (by linarith : a - c ≤ a) 2]
  · nlinarith [pow_le_pow_left₀ (sub_nonneg.2 hac) (by linarith : c - a ≤ c) 2,
      show (a - c) ^ 2 = (c - a) ^ 2 by ring]

private lemma metaGradGamma_le_mul_log {d T : ℕ} (hd : 1 ≤ d) (hT : 1 ≤ T) :
    Optimization.metaGradGamma d (Real.sqrt d) 2 1 T ≤
      ((Real.log 2)⁻¹ + 9 / 4 + 8) * ((d : ℝ) * Real.log ((T : ℝ) + 1)) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hd_ge : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hT_ge : (2 : ℝ) ≤ (T : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hT
  have hlog_pos : 0 < Real.log ((T : ℝ) + 1) := Real.log_pos (by linarith)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hd_log : Real.log ((T : ℝ) + 1) ≤ (d : ℝ) * Real.log ((T : ℝ) + 1) :=
    le_mul_of_one_le_left hlog_pos.le hd_ge
  have ht1 : (1 : ℝ) ≤ (Real.log 2)⁻¹ * ((d : ℝ) * Real.log ((T : ℝ) + 1)) :=
    (inv_mul_cancel₀ hlog2_pos.ne').symm.trans_le <| (mul_le_mul_of_nonneg_left
      (Real.log_le_log zero_lt_two hT_ge) (inv_nonneg.mpr hlog2_pos.le)).trans (by gcongr)
  have ht2 : (9 / 4 : ℝ) * d * Real.log (1 + (Real.sqrt d ^ 2 * 1 ^ 2 * T) / (8 * 2 ^ 2 * d)) ≤
      (9 / 4 : ℝ) * ((d : ℝ) * Real.log ((T : ℝ) + 1)) := by
    have harg : 1 + (Real.sqrt d ^ 2 * 1 ^ 2 * (T : ℝ)) / (8 * 2 ^ 2 * d) ≤ (T : ℝ) + 1 := by
      rw [Real.sq_sqrt hd_pos.le, one_pow, mul_one,
        show (d : ℝ) * (T : ℝ) / (8 * 2 ^ 2 * d) = (T : ℝ) / 32 by field_simp [hd_pos.ne']; ring]
      linarith [show (0 : ℝ) ≤ (T : ℝ) from Nat.cast_nonneg T]
    exact (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) harg)
      (by positivity)).trans_eq (by ring)
  have ht3 : 2 * Real.log ((Nat.log 2 (4 * (T + 1)) : ℝ) + 2) ≤
      8 * ((d : ℝ) * Real.log ((T : ℝ) + 1)) := by
    have hnat_lt : (Nat.log 2 (4 * (T + 1)) : ℝ) ≤ 4 * ((T : ℝ) + 1) := by
      exact_mod_cast (Nat.log_lt_of_lt_pow (by positivity) Nat.lt_two_pow_self).le
    have h3 : (8 : ℝ) ≤ ((T : ℝ) + 1) ^ 3 :=
      (by norm_num : (8 : ℝ) = 2 ^ 3).trans_le (pow_le_pow_left₀ zero_le_two hT_ge 3)
    have hnat_le : (Nat.log 2 (4 * (T + 1)) : ℝ) + 2 ≤ ((T : ℝ) + 1) ^ 4 :=
      (by linarith : (Nat.log 2 (4 * (T + 1)) : ℝ) + 2 ≤ 6 * ((T : ℝ) + 1)).trans
        ((mul_le_mul_of_nonneg_right (by linarith : (6 : ℝ) ≤ ((T : ℝ) + 1) ^ 3)
          (by positivity : (0 : ℝ) ≤ (T : ℝ) + 1)).trans_eq (by ring))
    have hlog_le : Real.log ((Nat.log 2 (4 * (T + 1)) : ℝ) + 2) ≤ 4 * Real.log ((T : ℝ) + 1) :=
      (Real.log_le_log (by positivity) hnat_le).trans_eq (by rw [Real.log_pow]; simp)
    linarith
  rw [Optimization.metaGradGamma_def]; linarith

private lemma bodySlack_nonneg_and_sum_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K : Set E} (hKc : IsCompact K) (hKne : K.Nonempty)
    (hKsym : ∀ x ∈ K, -x ∈ K) (θ : ℕ → E) (T : ℕ) : ∃ uStar ∈ K,
      ⟪uStar, -∑ t ∈ Finset.range T, θ t⟫_ℝ = bodySupport K (-∑ t ∈ Finset.range T, θ t) ∧
      0 ≤ bodySlack K θ T ∧
      bodySlack K θ T = ∑ t ∈ Finset.range T, bodyShiftedLoss K uStar (θ t) := by
  obtain ⟨uStar, huStar, huStar_eq⟩ :=
    exists_inner_eq_bodySupport hKc hKne (-∑ t ∈ Finset.range T, θ t)
  have heq : bodySlack K θ T = ∑ t ∈ Finset.range T, bodyShiftedLoss K uStar (θ t) := by
    simp only [bodySlack_apply, bodyShiftedLoss_apply, Finset.sum_add_distrib, ← inner_sum]
    rw [show ⟪uStar, ∑ t ∈ Finset.range T, θ t⟫_ℝ = -⟪uStar, -∑ t ∈ Finset.range T, θ t⟫_ℝ by
      rw [inner_neg_right, neg_neg], huStar_eq]; ring
  refine ⟨uStar, huStar, huStar_eq, heq ▸ Finset.sum_nonneg fun t _ ↦ ?_, heq⟩
  rw [bodyShiftedLoss_apply]; have h := inner_le_bodySupport hKc (hKsym uStar huStar) (θ t)
  rw [inner_neg_left] at h; linarith

/-- Universal constant in the coordinate-normalized MetaGrad small-loss regret bound. -/
def mgNormConst : ℝ := let c := (Real.log 2)⁻¹ + 9 / 4 + 8; max (51 * c) (6 * Real.sqrt c)

/-- Positivity of `mgNormConst`. -/
theorem mgNormConst_pos : 0 < mgNormConst := by
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [mgNormConst]; exact lt_max_of_lt_left (by positivity)

/-- Coordinate-normalized `prop:metagrad-prior`: when `B_2^d ⊆ U ⊆ √d B_2^d` for symmetric
closed convex `U`, `Optimization.metaGradFullAction U (√d) 2` has regret bounded by
`mgNormConst * (d * log(T + 1) + √(d * Δ_T * log(T + 1)))` uniformly over `d, U, T, θ`. -/
theorem metagrad_normalized_regret {d : ℕ} (hd : 1 ≤ d)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU_conv : Convex ℝ U) (hU_closed : IsClosed U)
    (hU_sym : ∀ x ∈ U, -x ∈ U) (hU_low : closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 ⊆ U)
    (hU_upp : U ⊆ closedBall (0 : EuclideanSpace ℝ (Fin d)) (Real.sqrt d))
    (T : ℕ) (θ : ℕ → EuclideanSpace ℝ (Fin d)) (hθ : ∀ t < T, bodySupport U (θ t) ≤ 1) :
    bodyRegret U (Optimization.metaGradFullAction U (Real.sqrt d) 2 θ) θ T ≤
      mgNormConst * ((d : ℝ) * Real.log ((T : ℝ) + 1) +
        Real.sqrt ((d : ℝ) * bodySlack U θ T * Real.log ((T : ℝ) + 1))) := by
  have hU_ne : U.Nonempty := ⟨0, hU_low (mem_closedBall_self zero_le_one)⟩
  have hU_cpt : IsCompact U :=
    Metric.isCompact_of_isClosed_isBounded hU_closed (Metric.isBounded_closedBall.subset hU_upp)
  have hσ_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)
  let x := Optimization.metaGradFullAction U (Real.sqrt d) 2 θ
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simp [bodyRegret_apply, bodySupport_zero hU_ne, bodySlack_apply]
  have hσ_bdd : ∀ u ∈ U, ‖u‖ ≤ Real.sqrt d := fun u hu ↦ by
    simpa [mem_closedBall_zero_iff] using hU_upp hu
  have hgG : ∀ t < T, ‖θ t‖ ≤ 1 := fun t ht ↦ by
    by_cases hzt : θ t = 0; · simp [hzt]
    have htn : 0 < ‖θ t‖ := norm_pos_iff.mpr hzt
    have hw_mem : (‖θ t‖)⁻¹ • θ t ∈ U := hU_low <| by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr htn.le),
        inv_mul_cancel₀ htn.ne']
    have hw_in := inner_le_bodySupport hU_cpt hw_mem (θ t)
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq,
      show (‖θ t‖)⁻¹ * ‖θ t‖ ^ 2 = ‖θ t‖ by field_simp [htn.ne']] at hw_in
    linarith [hθ t ht]
  have hgD : ∀ t < T, ∀ u ∈ U, ∀ v ∈ U, |⟪u - v, θ t⟫_ℝ| ≤ 2 := fun t ht u hu v hv ↦ by
    have hbd : ∀ a ∈ U, ∀ b ∈ U, ⟪a - b, θ t⟫_ℝ ≤ 2 := fun a ha b hb ↦ by
      rw [inner_sub_left, sub_eq_add_neg, ← inner_neg_left]
      linarith [inner_le_bodySupport hU_cpt ha (θ t),
        inner_le_bodySupport hU_cpt (hU_sym b hb) (θ t), hθ t ht]
    have h2 : -⟪u - v, θ t⟫_ℝ ≤ 2 := by rw [← inner_neg_left, neg_sub]; exact hbd v hv u hu
    exact abs_le.mpr ⟨by linarith, hbd u hu v hv⟩
  obtain ⟨uStar, huStar, huStar_eq, hΔ_nn, hΔ_eq⟩ :=
    bodySlack_nonneg_and_sum_eq hU_cpt hU_ne hU_sym θ T
  have hmg := Optimization.metaGradFullAction_regret_le hd hU_closed hU_ne hU_conv hσ_pos
    zero_lt_two hσ_bdd hgG hgD huStar
  change ∑ t ∈ Finset.range T, ⟪x t - uStar, θ t⟫_ℝ ≤ _ at hmg
  let R := bodyRegret U x θ T; let Δ := bodySlack U θ T
  let Γ := Optimization.metaGradGamma d (Real.sqrt d) 2 1 T
  have hR_eq : R = ∑ t ∈ Finset.range T, ⟪x t - uStar, θ t⟫_ℝ := by
    dsimp [R]; rw [bodyRegret_apply, ← huStar_eq]; simp_rw [inner_sub_left, Finset.sum_sub_distrib,
      ← inner_sum, show ⟪uStar, ∑ t ∈ Finset.range T, θ t⟫_ℝ =
        -⟪uStar, -∑ t ∈ Finset.range T, θ t⟫_ℝ by rw [inner_neg_right, neg_neg]]; ring
  have hx_mem : ∀ t, x t ∈ U :=
    fun t ↦ Optimization.metaGradFullAction_mem hU_closed hU_ne hU_conv hσ_bdd 2 θ t
  have hsl_bound : ∀ u ∈ U, ∀ t < T,
      0 ≤ bodyShiftedLoss U u (θ t) ∧ bodyShiftedLoss U u (θ t) ≤ 2 := fun u hu t ht ↦ by
    rw [bodyShiftedLoss_apply]
    have hlow := inner_le_bodySupport hU_cpt (hU_sym u hu) (θ t); rw [inner_neg_left] at hlow
    exact ⟨by linarith, by linarith [inner_le_bodySupport hU_cpt hu (θ t), hθ t ht]⟩
  have hS_eq : ∑ t ∈ Finset.range T, bodyShiftedLoss U (x t) (θ t) = Δ + R := by
    dsimp [Δ, R]; rw [bodySlack_apply, bodyRegret_apply]
    simp_rw [bodyShiftedLoss_apply, Finset.sum_add_distrib]; ring
  have hS_nn : 0 ≤ Δ + R := hS_eq ▸ Finset.sum_nonneg fun t ht ↦
    (hsl_bound (x t) (hx_mem t) t (Finset.mem_range.mp ht)).1
  have hV_le : ∑ t ∈ Finset.range T, ⟪x t - uStar, θ t⟫_ℝ ^ 2 ≤ 2 * (2 * Δ + R) := by
    have h1 : ∑ t ∈ Finset.range T, ⟪x t - uStar, θ t⟫_ℝ ^ 2 ≤
        ∑ t ∈ Finset.range T, 2 * (bodyShiftedLoss U (x t) (θ t) +
          bodyShiftedLoss U uStar (θ t)) := Finset.sum_le_sum fun t ht ↦ by
      have hx := hsl_bound (x t) (hx_mem t) t (Finset.mem_range.mp ht)
      have hu := hsl_bound uStar huStar t (Finset.mem_range.mp ht)
      rw [show ⟪x t - uStar, θ t⟫_ℝ = bodyShiftedLoss U (x t) (θ t) -
        bodyShiftedLoss U uStar (θ t) by simp only [bodyShiftedLoss_apply, inner_sub_left]; ring]
      exact sq_sub_le_two_mul_add hx.1 hx.2 hu.1 hu.2
    rw [← Finset.mul_sum, Finset.sum_add_distrib, hS_eq, ← hΔ_eq] at h1; linarith
  have hΓ_ge : 1 ≤ Γ := Optimization.one_le_metaGradGamma d (Real.sqrt d) 2 1 T
  have hR_le_sqrt : R ≤ 16 * Γ + (3 * Real.sqrt (2 * Γ)) * Real.sqrt (2 * Δ + R) := by
    rw [← hR_eq] at hmg
    have hsqrt : Real.sqrt ((∑ t ∈ Finset.range T, ⟪x t - uStar, θ t⟫_ℝ ^ 2) * Γ) ≤
        Real.sqrt (2 * Γ) * Real.sqrt (2 * Δ + R) :=
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hV_le (by linarith))).trans_eq <| by
        rw [← Real.sqrt_mul (by linarith : 0 ≤ 2 * Γ)]; ring_nf
    linarith [hmg]
  have hcl := exact_closure (by positivity : 0 ≤ 16 * Γ) (by positivity : 0 ≤ 3 * Real.sqrt (2 * Γ))
    (by linarith : 0 ≤ 2 * Δ) (by linarith : 0 ≤ 2 * Δ + R) hR_le_sqrt
  rw [show (3 * Real.sqrt (2 * Γ)) ^ 2 = 18 * Γ by rw [mul_pow, Real.sq_sqrt (by linarith)]; ring,
    show (3 * Real.sqrt (2 * Γ)) * Real.sqrt (2 * Δ) = 6 * Real.sqrt (Γ * Δ) by
      rw [mul_assoc, ← Real.sqrt_mul (by linarith), show 2 * Γ * (2 * Δ) = 2 ^ 2 * (Γ * Δ) by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two]; ring] at hcl
  let c : ℝ := (Real.log 2)⁻¹ + 9 / 4 + 8
  have hc_pos : 0 < c := by have := Real.log_pos one_lt_two; dsimp [c]; positivity
  have hΓ_le : Γ ≤ c * ((d : ℝ) * Real.log ((T : ℝ) + 1)) := metaGradGamma_le_mul_log hd hT
  have hlog_nn : 0 ≤ Real.log ((T : ℝ) + 1) :=
    Real.log_nonneg (by exact_mod_cast Nat.le_add_left 1 T)
  have htermA : 51 * Γ ≤ mgNormConst * ((d : ℝ) * Real.log ((T : ℝ) + 1)) :=
    (by nlinarith [mul_le_mul_of_nonneg_left hΓ_le (by norm_num : (0 : ℝ) ≤ 51)] :
      51 * Γ ≤ (51 * c) * ((d : ℝ) * Real.log ((T : ℝ) + 1))).trans <| by
      rw [mgNormConst]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  have htermB : 6 * Real.sqrt (Γ * Δ) ≤
      mgNormConst * Real.sqrt ((d : ℝ) * Δ * Real.log ((T : ℝ) + 1)) := by
    have h1 : Real.sqrt (Γ * Δ) ≤
        Real.sqrt c * Real.sqrt ((d : ℝ) * Δ * Real.log ((T : ℝ) + 1)) :=
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hΓ_le hΔ_nn)).trans_eq <| by
        rw [← Real.sqrt_mul hc_pos.le]; dsimp [Δ]; ring_nf
    refine (by linarith : 6 * Real.sqrt (Γ * Δ) ≤ (6 * Real.sqrt c) * _).trans ?_
    rw [mgNormConst]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)
  rw [mul_add]
  exact (by linarith : R ≤ 51 * Γ + 6 * Real.sqrt (Γ * Δ)).trans (add_le_add htermA htermB)

/-- Existence of John coordinates `A : ℝ^d ≃_L ℝ^d` placing a centered symmetric compact convex
body `K` in John position `closedBall 0 1 ⊆ A '' K ⊆ closedBall 0 (√d)`. -/
theorem exists_john_coord_equiv {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK_conv : Convex ℝ K) (hK_cpt : IsCompact K)
    (hK_int : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior K) (hK_sym : ∀ x ∈ K, -x ∈ K) :
    ∃ A : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d),
      closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 ⊆ A '' K ∧
        A '' K ⊆ closedBall (0 : EuclideanSpace ℝ (Fin d)) (Real.sqrt d) := by
  let hK : Convex.IsCenteredSymmetricConvexBody K :=
    (Convex.isCenteredSymmetricConvexBody_iff K).mpr
      ⟨hK_conv, hK_cpt.isClosed, hK_cpt.isBounded, hK_int, hK_sym⟩
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) =
      Module.finrank ℝ (Convex.MinkowskiNormedSpace K hK) :=
    (Convex.MinkowskiNormedSpace.finrank_eq).symm
  obtain ⟨T₀, hT₀⟩ := TauCeti.exists_isMaxVolumeEllipsoid hdim
  let e := Convex.MinkowskiNormedSpace.continuousLinearEquiv K hK
  let A : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) := (T₀.trans e).symm
  refine ⟨A, fun z hz ↦ ?_, ?_⟩
  · rw [mem_closedBall_zero_iff] at hz
    have hnorm : ‖T₀ z‖ ≤ 1 := ((T₀ : EuclideanSpace ℝ (Fin d) →L[ℝ]
      Convex.MinkowskiNormedSpace K hK).le_of_opNorm_le hT₀.norm_le_one z).trans (by simpa using hz)
    exact ⟨A.symm z, Convex.MinkowskiNormedSpace.mem_closedBall_zero_one_iff.mp
      (mem_closedBall_zero_iff.mpr hnorm), A.apply_symm_apply z⟩
  · rintro _ ⟨x, hxK, rfl⟩; rw [mem_closedBall_zero_iff]
    let fx : Convex.MinkowskiNormedSpace K hK := e.symm x
    have hfx : ‖fx‖ ≤ 1 := by
      rw [← mem_closedBall_zero_iff, Convex.MinkowskiNormedSpace.mem_closedBall_zero_one_iff]
      simpa [fx, e] using hxK
    have h1 : (T₀.trans e) (A x) = x := (T₀.trans e).apply_symm_apply x
    have hT_eq : T₀ (A x) = fx := e.injective (by simpa [fx] using h1)
    have hbound := hT₀.norm_le_sqrt_finrank_mul_norm_apply (A x)
    rw [finrank_euclideanSpace_fin, hT_eq] at hbound
    exact hbound.trans (mul_le_of_le_one_right (Real.sqrt_nonneg _) hfx)

/-- Anytime MetaGrad learner on a general centered symmetric convex body `K`, run in John
coordinates `A` of `K` with adjoint loss transform `(A⁻¹)† θ_t`. -/
def metagradBodyAction {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d)))
    (θ : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) : EuclideanSpace ℝ (Fin d) :=
  @dite (EuclideanSpace ℝ (Fin d))
    (∃ A : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d),
      closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 ⊆ A '' K ∧
        A '' K ⊆ closedBall (0 : EuclideanSpace ℝ (Fin d)) (Real.sqrt d))
    (Classical.propDecidable _)
    (fun h ↦ let A := Classical.choose h
      let B := (A.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)).adjoint
      A.symm (Optimization.metaGradFullAction (A '' K) (Real.sqrt d) 2 (fun s ↦ B (θ s)) t))
    (fun _ ↦ 0)

/-- Pointwise unfolding of `metagradBodyAction`. -/
theorem metagradBodyAction_apply {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d)))
    (θ : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    metagradBodyAction K θ t =
      @dite (EuclideanSpace ℝ (Fin d))
        (∃ A : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d),
          closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 ⊆ A '' K ∧
            A '' K ⊆ closedBall (0 : EuclideanSpace ℝ (Fin d)) (Real.sqrt d))
        (Classical.propDecidable _)
        (fun h ↦ let A := Classical.choose h
          let B := (A.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)).adjoint
          A.symm (Optimization.metaGradFullAction (A '' K) (Real.sqrt d) 2 (fun s ↦ B (θ s)) t))
        (fun _ ↦ 0) := by rfl

private lemma metagradBodyAction_pos {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (h : ∃ A : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d),
      closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 ⊆ A '' K ∧
        A '' K ⊆ closedBall (0 : EuclideanSpace ℝ (Fin d)) (Real.sqrt d))
    (θ : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    let A := Classical.choose h
    let B := (A.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)).adjoint
    metagradBodyAction K θ t =
      A.symm (Optimization.metaGradFullAction (A '' K) (Real.sqrt d) 2 (fun s ↦ B (θ s)) t) := by
  classical
  rw [metagradBodyAction_apply]; split_ifs; rfl

/-- `metagradBodyAction K` is causal and plays inside any centered symmetric compact convex body
`K`. -/
theorem metagradBodyAction_causal {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK_conv : Convex ℝ K) (hK_cpt : IsCompact K)
    (hK_int : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior K) (hK_sym : ∀ x ∈ K, -x ∈ K) :
    IsCausalAction d K (fun t θ ↦ metagradBodyAction K θ t) := by
  have hex := exists_john_coord_equiv hK_conv hK_cpt hK_int hK_sym
  let A := Classical.choose hex; obtain ⟨hA_low, hA_upp⟩ := Classical.choose_spec hex
  let B := (A.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)).adjoint
  rw [isCausalAction_def]; refine ⟨fun t θ ↦ ?_, fun t θ₁ θ₂ hθ ↦ ?_⟩
  · rw [metagradBodyAction_pos hex]
    rcases Optimization.metaGradFullAction_mem (hK_cpt.image A.continuous).isClosed
        ⟨0, hA_low (mem_closedBall_self zero_le_one)⟩ (hK_conv.linear_image A.toLinearMap)
        (fun u hu ↦ by simpa [mem_closedBall_zero_iff] using hA_upp hu) 2
        (fun s ↦ B (θ s)) t with ⟨x, hx, hAx⟩
    change A.symm (Optimization.metaGradFullAction (A '' K) (Real.sqrt d) 2
      (fun s ↦ B (θ s)) t) ∈ K
    rw [← hAx, A.symm_apply_apply]; exact hx
  · rw [metagradBodyAction_pos hex, metagradBodyAction_pos hex]; congr 1
    exact Optimization.metaGradFullAction_congr (A '' K) (Real.sqrt d) 2
      (g₁ := fun s ↦ B (θ₁ s)) (g₂ := fun s ↦ B (θ₂ s)) fun s hs ↦ by rw [hθ s hs]

/-- Proposition `prop:metagrad-prior` for a general centered symmetric compact convex body `K`:
`metagradBodyAction K` (MetaGrad Full run in John coordinates) is causal in `K` and satisfies
`Reg_T ≤ C * (d * log (T + 1) + √(d * Δ_T * log (T + 1)))` with an absolute constant `C`. -/
theorem metagrad_prior_regret :
    ∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ) (K : Set (EuclideanSpace ℝ (Fin d))),
      Convex ℝ K → IsCompact K → (0 : EuclideanSpace ℝ (Fin d)) ∈ interior K →
      (∀ x ∈ K, -x ∈ K) → IsCausalAction d K (fun t θ ↦ metagradBodyAction K θ t) ∧
        ∀ (T : ℕ) (θ : ℕ → EuclideanSpace ℝ (Fin d)), (∀ t < T, bodySupport K (θ t) ≤ 1) →
          bodyRegret K (metagradBodyAction K θ) θ T ≤ C * ((d : ℝ) * Real.log ((T : ℝ) + 1) +
            Real.sqrt ((d : ℝ) * bodySlack K θ T * Real.log ((T : ℝ) + 1))) := by
  refine ⟨mgNormConst, mgNormConst_pos, fun d K hK_conv hK_cpt hK_int hK_sym ↦
    ⟨metagradBodyAction_causal hK_conv hK_cpt hK_int hK_sym, fun T θ hθ ↦ ?_⟩⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hsub : ∀ v : EuclideanSpace ℝ (Fin 0), v = 0 := fun v ↦ Subsingleton.elim v 0
    simp [bodyRegret_apply, bodySlack_apply, hsub, bodySupport_zero ⟨0, interior_subset hK_int⟩]
  have hex := exists_john_coord_equiv hK_conv hK_cpt hK_int hK_sym
  let A := Classical.choose hex; obtain ⟨hA_low, hA_upp⟩ := Classical.choose_spec hex
  let B := (A.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)).adjoint
  let U : Set (EuclideanSpace ℝ (Fin d)) := A '' K
  let g : ℕ → EuclideanSpace ℝ (Fin d) := fun s ↦ B (θ s)
  have hadj : ∀ x y : EuclideanSpace ℝ (Fin d), ⟪A x, B y⟫_ℝ = ⟪x, y⟫_ℝ := fun x y ↦ by
    dsimp [B]; rw [ContinuousLinearMap.adjoint_inner_right]; simp
  have hadj_symm : ∀ u y : EuclideanSpace ℝ (Fin d), ⟪A.symm u, y⟫_ℝ = ⟪u, B y⟫_ℝ := fun u y ↦ by
    dsimp [B]; rw [ContinuousLinearMap.adjoint_inner_right]; rfl
  have hsup_eq : ∀ y : EuclideanSpace ℝ (Fin d), bodySupport U (B y) = bodySupport K y := by
    intro y; rw [bodySupport_apply, bodySupport_apply]; congr 1; ext r; constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, h⟩; exact ⟨x, hx, by dsimp only at h; rwa [hadj] at h⟩
    · rintro ⟨x, hx, h⟩; exact ⟨A x, ⟨x, hx, rfl⟩, by dsimp only at h ⊢; rwa [hadj]⟩
  have hreg_eq : bodyRegret K (metagradBodyAction K θ) θ T =
      bodyRegret U (Optimization.metaGradFullAction U (Real.sqrt d) 2 g) g T := by
    rw [bodyRegret_apply, bodyRegret_apply, ← hsup_eq, map_neg, map_sum]
    congr 1; exact Finset.sum_congr rfl fun t _ ↦ by
      rw [metagradBodyAction_pos hex]; exact hadj_symm _ (θ t)
  have hslack_eq : bodySlack K θ T = bodySlack U g T := by
    rw [bodySlack_apply, bodySlack_apply, ← hsup_eq, map_neg, map_sum]
    congr 1; exact Finset.sum_congr rfl fun t _ ↦ (hsup_eq (θ t)).symm
  rw [hreg_eq, hslack_eq]
  exact metagrad_normalized_regret hd (hK_conv.linear_image A.toLinearMap)
    (hK_cpt.image A.continuous).isClosed
    (by rintro _ ⟨x, hx, rfl⟩; exact ⟨-x, hK_sym x hx, map_neg A x⟩)
    hA_low hA_upp T g fun t ht ↦ by dsimp [g]; rw [hsup_eq]; exact hθ t ht

/-- Specialization of Proposition `prop:metagrad-prior` to unit $\ell_p$ balls `lpBall d p`
(`1 < p`). -/
theorem metagrad_prior_lpBall_regret :
    ∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ) {p : ℝ}, 1 < p →
      IsCausalAction d (lpBall d p) (fun t θ ↦ metagradBodyAction (lpBall d p) θ t) ∧
        ∀ (T : ℕ) (θ : ℕ → EuclideanSpace ℝ (Fin d)), (∀ t < T, supportFun p (θ t) ≤ 1) →
          regret p (metagradBodyAction (lpBall d p) θ) θ T ≤ C * ((d : ℝ) * Real.log ((T : ℝ) + 1) +
            Real.sqrt ((d : ℝ) * slack p θ T * Real.log ((T : ℝ) + 1))) := by
  obtain ⟨C, hC, hgen⟩ := metagrad_prior_regret
  refine ⟨C, hC, fun d p hp ↦ ?_⟩
  have hp0 : 0 < p := zero_lt_one.trans hp
  obtain ⟨hcausal, hreg⟩ := hgen d (lpBall d p) (convex_lpBall hp.le) (isCompact_lpBall hp0)
    (by rw [mem_interior_lpBall_iff hp0, primalNorm_zero hp0.ne']; exact zero_lt_one)
    fun x hx ↦ by rw [mem_lpBall_iff, primalNorm_neg]; exact mem_lpBall_iff.mp hx
  refine ⟨hcausal, fun T θ hθ ↦ ?_⟩
  rw [← bodyRegret_lpBall hp, ← bodySlack_lpBall hp]
  exact hreg T θ fun t ht ↦ by rw [bodySupport_lpBall hp]; exact hθ t ht

end MetaGradPrior

end Papers.arxiv_2610_36097
