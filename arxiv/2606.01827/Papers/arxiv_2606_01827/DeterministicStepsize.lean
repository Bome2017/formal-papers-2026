module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitris Oikonomou, Nicolas Loizou,
   "Adaptive Sharpness-Aware Minimization with a Polyak-type Step size: A Theory-Grounded
   Scheduler", arXiv:2606.01827 (main.tex), https://arxiv.org/abs/2606.01827.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Papers.arxiv_2606_01827.PerturbationBounds

import Mathlib.Analysis.Convex.Jensen

/-!
# Deterministic Polyak Scheduler and Descent Property for USAM

Formalization of Section 2.2 and Appendix C of *Adaptive Sharpness-Aware Minimization with a
Polyak-type Step size* (`arXiv:2606.01827`), including the deterministic Polyak Scheduler
(`\eqref{eq:usam-ps}`), its ReLU-safeguarded variational counterpart, Cesàro iterate averaging,
non-negativity and step-size lower bound, and one-step descent and iterate
distance monotonicity.

## Main declarations

- Deterministic USAM Polyak Scheduler and trajectory:
  `Papers.arxiv_2606_01827.usamDetPolyakNumerator`,
  `Papers.arxiv_2606_01827.usamDetPolyakStepsize`,
  `Papers.arxiv_2606_01827.usamDetPolyakStepsizeRelu`,
  `Papers.arxiv_2606_01827.usamDetPolyakStep`,
  `Papers.arxiv_2606_01827.usamDetPolyakIter`, `Papers.arxiv_2606_01827.cesaroAvg`,
  `Papers.arxiv_2606_01827.usamDetPolyakStepsize_zero_rho`,
  `Papers.arxiv_2606_01827.usamDetPolyakStep_zero_rho`,
  `Papers.arxiv_2606_01827.usamDetPolyakStepsizeRelu_le_quad`.
- Section 2.2 / Appendix C properties:
  `Papers.arxiv_2606_01827.convexOn_apply_cesaroAvg_le`,
  `Papers.arxiv_2606_01827.usamDetPolyakNumerator_ge_of_lower`,
  `Papers.arxiv_2606_01827.usamDetPolyakNumerator_nonneg_of_lower`,
  `Papers.arxiv_2606_01827.usamDetPolyakStepsizeRelu_eq`,
  `Papers.arxiv_2606_01827.usamDetPolyakStepsize_nonneg`,
  `Papers.arxiv_2606_01827.usamDetPolyakStepsize_ge_of_lower`,
  `Papers.arxiv_2606_01827.usamDetPolyakStepsize_ge`,
  `Papers.arxiv_2606_01827.usamDetPolyakStep_descent`,
  `Papers.arxiv_2606_01827.usamDetPolyakIter_descent`,
  `Papers.arxiv_2606_01827.usamDetPolyakIter_norm_sub_le`,
  `Papers.arxiv_2606_01827.usamDetPolyakIter_norm_sub_antitone`.

## Source correspondence

Formalizes Section 2.2 (`\label{prop:det-ss}`, `\eqref{eq:usam-ps}`, `\eqref{eq:gamma-ineq}`,
`\eqref{eq:det-descent}`) and
Appendix C (`\label{sec:proofs-polyak-usam}`, `\eqref{eq:cruc}`) of
`main.tex` (`arXiv:2606.01827`).

## Formalization Notes

None for the declarations in this file (`0 ≤ ρ ≤ 1 / L` suffices for step-size non-negativity and
one-step descent).
-/

public section

open Finset Set
open scoped Gradient InnerProductSpace

namespace Papers.arxiv_2606_01827

section Definitions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Numerator of the deterministic USAM Polyak step size:
`f (usamPerturb f ρ x) - fStar - ρ * ⟪∇ f (usamPerturb f ρ x), ∇ f x⟫_ℝ`. -/
noncomputable def usamDetPolyakNumerator (f : E → ℝ) (fStar ρ : ℝ) (x : E) : ℝ :=
  f (usamPerturb f ρ x) - fStar - ρ * ⟪∇ f (usamPerturb f ρ x), ∇ f x⟫_ℝ

/-- Definitional formula for `Papers.arxiv_2606_01827.usamDetPolyakNumerator`. -/
theorem usamDetPolyakNumerator_def (f : E → ℝ) (fStar ρ : ℝ) (x : E) :
    usamDetPolyakNumerator f fStar ρ x =
      f (usamPerturb f ρ x) - fStar - ρ * ⟪∇ f (usamPerturb f ρ x), ∇ f x⟫_ℝ := by
  rfl

/-- At `ρ = 0`, `usamDetPolyakNumerator` reduces to `f x - fStar`. -/
@[simp, grind =]
theorem usamDetPolyakNumerator_zero_rho (f : E → ℝ) (fStar : ℝ) (x : E) :
    usamDetPolyakNumerator f fStar 0 x = f x - fStar := by
  simp [usamDetPolyakNumerator_def]

/-- Deterministic USAM Polyak Scheduler:
`(f (usamPerturb f ρ x) - fStar - ρ * ⟪∇ f (usamPerturb f ρ x), ∇ f x⟫_ℝ) /`
`‖∇ f (usamPerturb f ρ x)‖ ^ 2`. -/
noncomputable def usamDetPolyakStepsize (f : E → ℝ) (fStar ρ : ℝ) (x : E) : ℝ :=
  usamDetPolyakNumerator f fStar ρ x / ‖∇ f (usamPerturb f ρ x)‖ ^ 2

/-- Definitional formula for `Papers.arxiv_2606_01827.usamDetPolyakStepsize`. -/
theorem usamDetPolyakStepsize_def (f : E → ℝ) (fStar ρ : ℝ) (x : E) :
    usamDetPolyakStepsize f fStar ρ x =
      usamDetPolyakNumerator f fStar ρ x / ‖∇ f (usamPerturb f ρ x)‖ ^ 2 := by
  rfl

/-- ReLU-safeguarded deterministic USAM Polyak step size:
`max (usamDetPolyakNumerator f fStar ρ x) 0 / ‖∇ f (usamPerturb f ρ x)‖ ^ 2`. -/
noncomputable def usamDetPolyakStepsizeRelu (f : E → ℝ) (fStar ρ : ℝ) (x : E) : ℝ :=
  max (usamDetPolyakNumerator f fStar ρ x) 0 / ‖∇ f (usamPerturb f ρ x)‖ ^ 2

/-- Definitional formula for `Papers.arxiv_2606_01827.usamDetPolyakStepsizeRelu`. -/
theorem usamDetPolyakStepsizeRelu_def (f : E → ℝ) (fStar ρ : ℝ) (x : E) :
    usamDetPolyakStepsizeRelu f fStar ρ x =
      max (usamDetPolyakNumerator f fStar ρ x) 0 / ‖∇ f (usamPerturb f ρ x)‖ ^ 2 := by
  rfl

/-- At `ρ = 0`, `usamDetPolyakStepsize` recovers the classical Polyak step size
`gdPolyakStepsize`. -/
@[simp, grind =]
theorem usamDetPolyakStepsize_zero_rho (f : E → ℝ) (fStar : ℝ) (x : E) :
    usamDetPolyakStepsize f fStar 0 x = gdPolyakStepsize f fStar x := by
  simp [usamDetPolyakStepsize_def, gdPolyakStepsize_def]

/-- At a stationary point `∇ f x = 0`, `usamDetPolyakStepsize` evaluates to `0`. -/
@[simp, grind =]
theorem usamDetPolyakStepsize_of_grad_eq_zero {f : E → ℝ} (fStar ρ : ℝ) {x : E}
    (hx : ∇ f x = 0) : usamDetPolyakStepsize f fStar ρ x = 0 := by
  simp [usamDetPolyakStepsize_def, hx]

/-- Nonnegativity of `usamDetPolyakStepsizeRelu`. -/
theorem usamDetPolyakStepsizeRelu_nonneg (f : E → ℝ) (fStar ρ : ℝ) (x : E) :
    0 ≤ usamDetPolyakStepsizeRelu f fStar ρ x :=
  div_nonneg (le_max_right _ _) (sq_nonneg _)

/-- Variational characterization of `usamDetPolyakStepsizeRelu`: when
`∇ f (usamPerturb f ρ x) ≠ 0`, `usamDetPolyakStepsizeRelu f fStar ρ x` minimizes the one-step
quadratic upper bound `-2 * γ * usamDetPolyakNumerator f fStar ρ x + γ ^ 2 * ‖∇ f e‖ ^ 2` over all
`0 ≤ γ`. -/
theorem usamDetPolyakStepsizeRelu_le_quad {f : E → ℝ} (fStar ρ : ℝ) {x : E}
    (hge : ∇ f (usamPerturb f ρ x) ≠ 0) {γ : ℝ} (hγ : 0 ≤ γ) :
    -2 * usamDetPolyakStepsizeRelu f fStar ρ x * usamDetPolyakNumerator f fStar ρ x +
        usamDetPolyakStepsizeRelu f fStar ρ x ^ 2 * ‖∇ f (usamPerturb f ρ x)‖ ^ 2 ≤
      -2 * γ * usamDetPolyakNumerator f fStar ρ x + γ ^ 2 * ‖∇ f (usamPerturb f ρ x)‖ ^ 2 := by
  set A := usamDetPolyakNumerator f fStar ρ x
  set g := ‖∇ f (usamPerturb f ρ x)‖
  have hg_ne : g ≠ 0 := norm_ne_zero_iff.mpr hge
  have hg2_pos : 0 < g ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hge)
  by_cases hA : 0 ≤ A
  · have hrel : usamDetPolyakStepsizeRelu f fStar ρ x = A / g ^ 2 := by
      rw [usamDetPolyakStepsizeRelu_def, max_eq_left hA]
    rw [hrel]
    have hdiff : -2 * γ * A + γ ^ 2 * g ^ 2 -
        (-2 * (A / g ^ 2) * A + (A / g ^ 2) ^ 2 * g ^ 2) =
        (γ * g ^ 2 - A) ^ 2 / g ^ 2 := by
      field_simp
      ring
    have hnn : 0 ≤ (γ * g ^ 2 - A) ^ 2 / g ^ 2 := div_nonneg (sq_nonneg _) hg2_pos.le
    linarith
  · have hrel : usamDetPolyakStepsizeRelu f fStar ρ x = 0 := by
      rw [usamDetPolyakStepsizeRelu_def, max_eq_right (le_of_not_ge hA), zero_div]
    rw [hrel]
    have h1 : 0 ≤ -2 * γ * A := by nlinarith
    have h2 : 0 ≤ γ ^ 2 * g ^ 2 := mul_nonneg (sq_nonneg _) hg2_pos.le
    linarith

/-- Single deterministic USAM step with the Polyak Scheduler. -/
noncomputable def usamDetPolyakStep (f : E → ℝ) (fStar ρ : ℝ) (x : E) : E :=
  usamStep f ρ (usamDetPolyakStepsize f fStar ρ x) x

/-- Definitional formula for `Papers.arxiv_2606_01827.usamDetPolyakStep`. -/
theorem usamDetPolyakStep_def (f : E → ℝ) (fStar ρ : ℝ) (x : E) :
    usamDetPolyakStep f fStar ρ x = usamStep f ρ (usamDetPolyakStepsize f fStar ρ x) x := by
  rfl

/-- At a stationary point `∇ f x = 0`, `usamDetPolyakStep` leaves `x` fixed. -/
@[simp, grind =]
theorem usamDetPolyakStep_of_grad_eq_zero {f : E → ℝ} (fStar ρ : ℝ) {x : E} (hx : ∇ f x = 0) :
    usamDetPolyakStep f fStar ρ x = x := by
  simp [usamDetPolyakStep_def, hx]

/-- At `ρ = 0`, `usamDetPolyakStep` recovers classical gradient descent with the Polyak step
size `gdPolyakStepsize`. -/
@[simp, grind =]
theorem usamDetPolyakStep_zero_rho (f : E → ℝ) (fStar : ℝ) (x : E) :
    usamDetPolyakStep f fStar 0 x = x - gdPolyakStepsize f fStar x • ∇ f x := by
  simp [usamDetPolyakStep_def]

/-- Deterministic USAM iterate sequence with Polyak Scheduler and radius schedule `ρ : ℕ → ℝ`. -/
noncomputable def usamDetPolyakIter (f : E → ℝ) (fStar : ℝ) (ρ : ℕ → ℝ) (x₀ : E) : ℕ → E
  | 0 => x₀
  | t + 1 => usamDetPolyakStep f fStar (ρ t) (usamDetPolyakIter f fStar ρ x₀ t)

/-- At `t = 0`, `usamDetPolyakIter` equals the initial point `x₀`. -/
@[simp, grind =]
theorem usamDetPolyakIter_zero (f : E → ℝ) (fStar : ℝ) (ρ : ℕ → ℝ) (x₀ : E) :
    usamDetPolyakIter f fStar ρ x₀ 0 = x₀ := by
  rfl

/-- One-step recurrence for `usamDetPolyakIter`. -/
@[simp, grind =]
theorem usamDetPolyakIter_succ (f : E → ℝ) (fStar : ℝ) (ρ : ℕ → ℝ) (x₀ : E) (t : ℕ) :
    usamDetPolyakIter f fStar ρ x₀ (t + 1) =
      usamDetPolyakStep f fStar (ρ t) (usamDetPolyakIter f fStar ρ x₀ t) := by
  rfl

end Definitions

section CesaroAvg

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- Cesàro average `(T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, x t` over `T` iterates. -/
noncomputable def cesaroAvg (x : ℕ → E) (T : ℕ) : E :=
  ProbabilityTheory.miniBatchAvg x (Finset.range T)

/-- Definitional formula for `Papers.arxiv_2606_01827.cesaroAvg`. -/
theorem cesaroAvg_def (x : ℕ → E) (T : ℕ) :
    cesaroAvg x T = (T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, x t := by
  simp [cesaroAvg, ProbabilityTheory.miniBatchAvg_def]

/-- Bridge identifying `cesaroAvg x T` with `ProbabilityTheory.miniBatchAvg x (Finset.range T)`. -/
theorem cesaroAvg_eq_miniBatchAvg (x : ℕ → E) (T : ℕ) :
    cesaroAvg x T = ProbabilityTheory.miniBatchAvg x (Finset.range T) := by
  rfl

/-- At `T = 0`, `cesaroAvg` evaluates to `0`. -/
@[simp, grind =]
theorem cesaroAvg_zero (x : ℕ → E) : cesaroAvg x 0 = 0 := by
  simp [cesaroAvg_def]

/-- At `T = 1`, `cesaroAvg` equals `x 0`. -/
@[simp, grind =]
theorem cesaroAvg_one (x : ℕ → E) : cesaroAvg x 1 = x 0 := by
  simp [cesaroAvg_def]

end CesaroAvg

/-- Jensen's inequality for `cesaroAvg` of a convex function `f` on `Set.univ` (`1 ≤ T`). -/
theorem convexOn_apply_cesaroAvg_le {E : Type*} [AddCommGroup E] [Module ℝ E]
    {f : E → ℝ} (hf : ConvexOn ℝ univ f) (x : ℕ → E) {T : ℕ} (hT : 1 ≤ T) :
    f (cesaroAvg x T) ≤ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, f (x t) := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have hj := hf.map_sum_le (t := Finset.range T) (w := fun _ ↦ (T : ℝ)⁻¹) (p := x)
    (fun _ _ ↦ inv_nonneg.mpr hT_pos.le)
    (by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_inv_cancel₀ hT_pos.ne'])
    (fun _ _ ↦ mem_univ _)
  rw [cesaroAvg_def, Finset.smul_sum]
  simpa only [smul_eq_mul, ← Finset.mul_sum] using hj

section PolyakSchedulerProperties

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Lower bound on `usamDetPolyakNumerator` relative to any global lower bound `ℓ` of an
`L`-smooth function `f` (`0 < L`). -/
theorem usamDetPolyakNumerator_ge_of_lower {L ℓ ρ : ℝ} {f : E → ℝ}
    (hL : 0 < L) (hsmooth : TauCeti.HasLipschitzGrad L f (∇ f))
    (hlow : ∀ y : E, ℓ ≤ f y) (x : E) :
    (1 - L ^ 2 * ρ ^ 2) / (2 * L) * ‖∇ f x‖ ^ 2 ≤ usamDetPolyakNumerator f ℓ ρ x := by
  have hsm := usam_smooth_mul_inner_grad_le hsmooth ρ x
  have hself := smooth_grad_self_bound_of_lower hL hsmooth hlow x
  have hnum : usamDetPolyakNumerator f ℓ ρ x ≥ f x - ℓ - L * ρ ^ 2 / 2 * ‖∇ f x‖ ^ 2 := by
    rw [usamDetPolyakNumerator_def]
    linarith
  have halg : 1 / (2 * L) * ‖∇ f x‖ ^ 2 - L * ρ ^ 2 / 2 * ‖∇ f x‖ ^ 2 =
      (1 - L ^ 2 * ρ ^ 2) / (2 * L) * ‖∇ f x‖ ^ 2 := by
    have hL0 : L ≠ 0 := hL.ne'
    field_simp
  linarith

/-- Nonnegativity of `usamDetPolyakNumerator` when `0 < L`, `0 ≤ ρ ≤ 1 / L`, and `ℓ` is a global
lower bound on `f`. -/
theorem usamDetPolyakNumerator_nonneg_of_lower {L ℓ ρ : ℝ} {f : E → ℝ}
    (hL : 0 < L) (hsmooth : TauCeti.HasLipschitzGrad L f (∇ f))
    (hlow : ∀ y : E, ℓ ≤ f y) (hρ0 : 0 ≤ ρ) (hρL : ρ ≤ 1 / L) (x : E) :
    0 ≤ usamDetPolyakNumerator f ℓ ρ x := by
  have hge := usamDetPolyakNumerator_ge_of_lower hL hsmooth hlow (ρ := ρ) x
  have hLρ : L * ρ ≤ 1 := (le_div_iff₀' hL).mp hρL
  have h1 : 0 ≤ 1 - L ^ 2 * ρ ^ 2 := by
    have hsq : L ^ 2 * ρ ^ 2 = (L * ρ) ^ 2 := by ring
    nlinarith [mul_nonneg hL.le hρ0]
  have hden : 0 < 2 * L := mul_pos two_pos hL
  exact (mul_nonneg (div_nonneg h1 hden.le) (sq_nonneg _)).trans hge

/-- In the regime `0 ≤ ρ ≤ 1 / L`, the ReLU safeguard on `usamDetPolyakStepsizeRelu` is
redundant. -/
theorem usamDetPolyakStepsizeRelu_eq {L ℓ ρ : ℝ} {f : E → ℝ}
    (hL : 0 < L) (hsmooth : TauCeti.HasLipschitzGrad L f (∇ f))
    (hlow : ∀ y : E, ℓ ≤ f y) (hρ0 : 0 ≤ ρ) (hρL : ρ ≤ 1 / L) (x : E) :
    usamDetPolyakStepsizeRelu f ℓ ρ x = usamDetPolyakStepsize f ℓ ρ x := by
  rw [usamDetPolyakStepsizeRelu_def, usamDetPolyakStepsize_def,
    max_eq_left (usamDetPolyakNumerator_nonneg_of_lower hL hsmooth hlow hρ0 hρL x)]

/-- Unconditional nonnegativity of `usamDetPolyakStepsize` for `0 < L` and `0 ≤ ρ ≤ 1 / L`. -/
theorem usamDetPolyakStepsize_nonneg {L ℓ ρ : ℝ} {f : E → ℝ}
    (hL : 0 < L) (hsmooth : TauCeti.HasLipschitzGrad L f (∇ f))
    (hlow : ∀ y : E, ℓ ≤ f y) (hρ0 : 0 ≤ ρ) (hρL : ρ ≤ 1 / L) (x : E) :
    0 ≤ usamDetPolyakStepsize f ℓ ρ x := by
  rw [usamDetPolyakStepsize_def]
  exact div_nonneg (usamDetPolyakNumerator_nonneg_of_lower hL hsmooth hlow hρ0 hρL x)
    (sq_nonneg _)

/-- **Non-negativity and lower bound for the deterministic USAM Polyak Scheduler**: for convex
`L`-smooth `f` (`0 < L`), global lower bound `ℓ`, `0 ≤ ρ ≤ 1 / L`, and non-stationary `x`
(`∇ f x ≠ 0`), `0 ≤ (1 - L * ρ) / (2 * L * (1 + L * ρ))` and
`(1 - L * ρ) / (2 * L * (1 + L * ρ)) ≤ usamDetPolyakStepsize f ℓ ρ x`. -/
theorem usamDetPolyakStepsize_ge_of_lower {L ℓ ρ : ℝ} {f : E → ℝ}
    (hL : 0 < L) (hf_conv : ConvexOn ℝ univ f)
    (hsmooth : TauCeti.HasLipschitzGrad L f (∇ f))
    (hlow : ∀ y : E, ℓ ≤ f y) (hρ0 : 0 ≤ ρ) (hρL : ρ ≤ 1 / L) {x : E} (hx : ∇ f x ≠ 0) :
    0 ≤ (1 - L * ρ) / (2 * L * (1 + L * ρ)) ∧
      (1 - L * ρ) / (2 * L * (1 + L * ρ)) ≤ usamDetPolyakStepsize f ℓ ρ x := by
  have hLρ : L * ρ ≤ 1 := (le_div_iff₀' hL).mp hρL
  have h1_sub : 0 ≤ 1 - L * ρ := sub_nonneg.mpr hLρ
  have h1_add : 0 < 1 + L * ρ := by linarith [mul_nonneg hL.le hρ0]
  have hlb_nn : 0 ≤ (1 - L * ρ) / (2 * L * (1 + L * ρ)) := by positivity
  refine ⟨hlb_nn, ?_⟩
  have hf_diff : Differentiable ℝ f := fun z ↦ (hsmooth.hasFDerivAt z).differentiableAt
  have hnum := usamDetPolyakNumerator_ge_of_lower hL hsmooth hlow (ρ := ρ) x
  have hgx_pos : 0 < ‖∇ f x‖ := norm_pos_iff.mpr hx
  have hge_ge := usam_norm_grad_le_norm_grad_perturb hf_conv hf_diff hρ0 x
  have hge_pos : 0 < ‖∇ f (usamPerturb f ρ x)‖ := hgx_pos.trans_le hge_ge
  have hge_up := (usam_smooth_norm_grad_bounds hsmooth hρ0 x).2
  have hge_sq_up : ‖∇ f (usamPerturb f ρ x)‖ ^ 2 ≤ (1 + L * ρ) ^ 2 * ‖∇ f x‖ ^ 2 := by
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hge_up 2
    simpa [mul_pow] using hsq
  have hden1 : 0 < ‖∇ f (usamPerturb f ρ x)‖ ^ 2 := sq_pos_of_pos hge_pos
  have hdiv1 : (1 - L ^ 2 * ρ ^ 2) / (2 * L) * ‖∇ f x‖ ^ 2 / ‖∇ f (usamPerturb f ρ x)‖ ^ 2 ≤
      usamDetPolyakStepsize f ℓ ρ x := by
    rw [usamDetPolyakStepsize_def]
    exact div_le_div_of_nonneg_right hnum hden1.le
  have hdiv2 : ((1 - L ^ 2 * ρ ^ 2) / (2 * L) * ‖∇ f x‖ ^ 2) / ((1 + L * ρ) ^ 2 * ‖∇ f x‖ ^ 2) ≤
      (1 - L ^ 2 * ρ ^ 2) / (2 * L) * ‖∇ f x‖ ^ 2 / ‖∇ f (usamPerturb f ρ x)‖ ^ 2 := by
    have hnum_nn : 0 ≤ (1 - L ^ 2 * ρ ^ 2) / (2 * L) * ‖∇ f x‖ ^ 2 :=
      mul_nonneg (div_nonneg (by nlinarith [mul_nonneg hL.le hρ0]) (mul_pos two_pos hL).le)
        (sq_nonneg _)
    exact div_le_div_of_nonneg_left hnum_nn hden1 hge_sq_up
  have heq : ((1 - L ^ 2 * ρ ^ 2) / (2 * L) * ‖∇ f x‖ ^ 2) / ((1 + L * ρ) ^ 2 * ‖∇ f x‖ ^ 2) =
      (1 - L * ρ) / (2 * L * (1 + L * ρ)) := by
    have hL0 : L ≠ 0 := hL.ne'
    have h1a0 : 1 + L * ρ ≠ 0 := h1_add.ne'
    have hgx0 : ‖∇ f x‖ ≠ 0 := hgx_pos.ne'
    field_simp
    ring
  linarith

/-- Specialization of `usamDetPolyakStepsize_ge_of_lower` to `ℓ = f xStar` at a global minimizer
`xStar` for non-stationary `x` (`∇ f x ≠ 0`). -/
theorem usamDetPolyakStepsize_ge {L ρ : ℝ} {f : E → ℝ}
    (hL : 0 < L) (hf_conv : ConvexOn ℝ univ f)
    (hsmooth : TauCeti.HasLipschitzGrad L f (∇ f))
    {xStar : E} (hmin : IsMinOn f univ xStar) (hρ0 : 0 ≤ ρ) (hρL : ρ ≤ 1 / L)
    {x : E} (hx : ∇ f x ≠ 0) :
    0 ≤ (1 - L * ρ) / (2 * L * (1 + L * ρ)) ∧
      (1 - L * ρ) / (2 * L * (1 + L * ρ)) ≤ usamDetPolyakStepsize f (f xStar) ρ x :=
  usamDetPolyakStepsize_ge_of_lower hL hf_conv hsmooth (fun y ↦ hmin (mem_univ y)) hρ0 hρL hx

/-- One-step descent inequality for `usamDetPolyakStep`: for convex `L`-smooth `f` (`0 < L`),
global minimizer `xStar`, and `0 ≤ ρ ≤ 1 / L`,
`‖usamDetPolyakStep f (f xStar) ρ x - xStar‖ ^ 2 ≤`
`‖x - xStar‖ ^ 2 - (1 - L * ρ) ^ 2 / (2 * L) * (f x - f xStar)`. -/
theorem usamDetPolyakStep_descent {L ρ : ℝ} {f : E → ℝ}
    (hL : 0 < L) (hf_conv : ConvexOn ℝ univ f)
    (hsmooth : TauCeti.HasLipschitzGrad L f (∇ f))
    {xStar : E} (hmin : IsMinOn f univ xStar) (hρ0 : 0 ≤ ρ) (hρL : ρ ≤ 1 / L) (x : E) :
    ‖usamDetPolyakStep f (f xStar) ρ x - xStar‖ ^ 2 ≤
      ‖x - xStar‖ ^ 2 - (1 - L * ρ) ^ 2 / (2 * L) * (f x - f xStar) := by
  have hf_diff : Differentiable ℝ f := fun z ↦ (hsmooth.hasFDerivAt z).differentiableAt
  by_cases hx : ∇ f x = 0
  · have htan := (convexOn_iff_tangent_grad hf_diff).mp hf_conv xStar x
    rw [hx, inner_zero_left, add_zero] at htan
    have hfx : f x = f xStar := le_antisymm htan (hmin (mem_univ x))
    rw [usamDetPolyakStep_of_grad_eq_zero _ _ hx, hfx, sub_self, mul_zero, sub_zero]
  · have hlow : ∀ y : E, f xStar ≤ f y := fun y ↦ hmin (mem_univ y)
    have hγ_nn : 0 ≤ usamDetPolyakStepsize f (f xStar) ρ x :=
      usamDetPolyakStepsize_nonneg hL hsmooth hlow hρ0 hρL x
    have hstep := norm_usamStep_sub_sq_le_of_convexOn hf_conv hf_diff hγ_nn x xStar
      (ρ := ρ)
    set e := usamPerturb f ρ x
    set A := usamDetPolyakNumerator f (f xStar) ρ x
    have hge_ne : ∇ f e ≠ 0 := by
      have hpos : 0 < ‖∇ f x‖ := norm_pos_iff.mpr hx
      exact norm_pos_iff.mp
        (hpos.trans_le (usam_norm_grad_le_norm_grad_perturb hf_conv hf_diff hρ0 x))
    have hge_sq_pos : 0 < ‖∇ f e‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hge_ne)
    have hquad : -2 * usamDetPolyakStepsize f (f xStar) ρ x * A +
        usamDetPolyakStepsize f (f xStar) ρ x ^ 2 * ‖∇ f e‖ ^ 2 = -(A ^ 2 / ‖∇ f e‖ ^ 2) := by
      rw [usamDetPolyakStepsize_def]
      dsimp only [A, e]
      have hne : ‖∇ f e‖ ^ 2 ≠ 0 := hge_sq_pos.ne'
      field_simp
      ring
    rw [← usamDetPolyakStep_def, ← usamDetPolyakNumerator_def] at hstep
    change ‖usamDetPolyakStep f (f xStar) ρ x - xStar‖ ^ 2 - ‖x - xStar‖ ^ 2 ≤
        -2 * usamDetPolyakStepsize f (f xStar) ρ x * A +
          usamDetPolyakStepsize f (f xStar) ρ x ^ 2 * ‖∇ f e‖ ^ 2 at hstep
    rw [hquad] at hstep
    have hA_low1 : f x - f xStar - L * ρ ^ 2 / 2 * ‖∇ f x‖ ^ 2 ≤ A := by
      have hsm := usam_smooth_mul_inner_grad_le hsmooth ρ x
      dsimp only [A, e]
      rw [usamDetPolyakNumerator_def]
      linarith
    have hself := smooth_grad_self_bound hL hsmooth hmin x
    have hA_low2 : (1 - L ^ 2 * ρ ^ 2) * (f x - f xStar) ≤ A := by
      have hmul : L * ρ ^ 2 / 2 * ‖∇ f x‖ ^ 2 ≤
          L * ρ ^ 2 / 2 * (2 * L * (f x - f xStar)) := by
        have : ‖∇ f x‖ ^ 2 ≤ 2 * L * (f x - f xStar) := by
          have h2L : 0 < 2 * L := mul_pos two_pos hL
          rw [one_div, inv_mul_le_iff₀ h2L] at hself
          linarith
        exact mul_le_mul_of_nonneg_left this (by positivity)
      nlinarith
    have hLρ : L * ρ ≤ 1 := (le_div_iff₀' hL).mp hρL
    have h1_sub : 0 ≤ 1 - L * ρ := sub_nonneg.mpr hLρ
    have h1_add : 0 < 1 + L * ρ := by linarith [mul_nonneg hL.le hρ0]
    have hgap_nn : 0 ≤ f x - f xStar := sub_nonneg.mpr (hmin (mem_univ x))
    have hA_fac : (1 - L * ρ) * (1 + L * ρ) * (f x - f xStar) ≤ A := by
      have hid : (1 - L * ρ) * (1 + L * ρ) = 1 - L ^ 2 * ρ ^ 2 := by ring
      rwa [hid]
    have hA_sq : ((1 - L * ρ) * (1 + L * ρ) * (f x - f xStar)) ^ 2 ≤ A ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (mul_nonneg h1_sub h1_add.le) hgap_nn) hA_fac 2
    have hge_up : ‖∇ f e‖ ^ 2 ≤ 2 * L * (1 + L * ρ) ^ 2 * (f x - f xStar) := by
      have h1 : ‖∇ f e‖ ^ 2 ≤ (1 + L * ρ) ^ 2 * ‖∇ f x‖ ^ 2 := by
        have hsq :=
          pow_le_pow_left₀ (norm_nonneg _) (usam_smooth_norm_grad_bounds hsmooth hρ0 x).2 2
        simpa [e, mul_pow] using hsq
      have h2 : ‖∇ f x‖ ^ 2 ≤ 2 * L * (f x - f xStar) := by
        have h2L : 0 < 2 * L := mul_pos two_pos hL
        rw [one_div, inv_mul_le_iff₀ h2L] at hself
        linarith
      nlinarith [sq_nonneg (1 + L * ρ)]
    have hquot : (1 - L * ρ) ^ 2 / (2 * L) * (f x - f xStar) ≤ A ^ 2 / ‖∇ f e‖ ^ 2 := by
      rcases hgap_nn.eq_or_lt with hgap0 | hgap_pos
      · rw [← hgap0, mul_zero]
        exact div_nonneg (sq_nonneg _) hge_sq_pos.le
      · have hden_pos : 0 < 2 * L * (1 + L * ρ) ^ 2 * (f x - f xStar) :=
          mul_pos (mul_pos (mul_pos two_pos hL) (sq_pos_of_pos h1_add)) hgap_pos
        have h1 : ((1 - L * ρ) * (1 + L * ρ) * (f x - f xStar)) ^ 2 /
            (2 * L * (1 + L * ρ) ^ 2 * (f x - f xStar)) ≤ A ^ 2 / ‖∇ f e‖ ^ 2 := by
          calc ((1 - L * ρ) * (1 + L * ρ) * (f x - f xStar)) ^ 2 /
                (2 * L * (1 + L * ρ) ^ 2 * (f x - f xStar))
              ≤ A ^ 2 / (2 * L * (1 + L * ρ) ^ 2 * (f x - f xStar)) :=
                div_le_div_of_nonneg_right hA_sq hden_pos.le
            _ ≤ A ^ 2 / ‖∇ f e‖ ^ 2 :=
                div_le_div_of_nonneg_left (sq_nonneg A) hge_sq_pos hge_up
        have hid : ((1 - L * ρ) * (1 + L * ρ) * (f x - f xStar)) ^ 2 /
            (2 * L * (1 + L * ρ) ^ 2 * (f x - f xStar)) =
            (1 - L * ρ) ^ 2 / (2 * L) * (f x - f xStar) := by
          have hL0 : L ≠ 0 := hL.ne'
          have h1a0 : 1 + L * ρ ≠ 0 := h1_add.ne'
          have hgap0' : f x - f xStar ≠ 0 := hgap_pos.ne'
          field_simp
        rwa [hid] at h1
    linarith

/-- One-step descent property along the deterministic USAM trajectory. -/
theorem usamDetPolyakIter_descent {L : ℝ} {f : E → ℝ} {ρ : ℕ → ℝ} (x₀ : E)
    (hL : 0 < L) (hf_conv : ConvexOn ℝ univ f)
    (hsmooth : TauCeti.HasLipschitzGrad L f (∇ f))
    {xStar : E} (hmin : IsMinOn f univ xStar)
    (hρ0 : ∀ t, 0 ≤ ρ t) (hρL : ∀ t, ρ t ≤ 1 / L) (t : ℕ) :
    ‖usamDetPolyakIter f (f xStar) ρ x₀ (t + 1) - xStar‖ ^ 2 ≤
      ‖usamDetPolyakIter f (f xStar) ρ x₀ t - xStar‖ ^ 2 -
        (1 - L * ρ t) ^ 2 / (2 * L) *
          (f (usamDetPolyakIter f (f xStar) ρ x₀ t) - f xStar) :=
  usamDetPolyakStep_descent hL hf_conv hsmooth hmin (hρ0 t) (hρL t)
    (usamDetPolyakIter f (f xStar) ρ x₀ t)

/-- One-step distance monotonicity of `usamDetPolyakIter`. -/
theorem usamDetPolyakIter_norm_sub_le {L : ℝ} {f : E → ℝ} {ρ : ℕ → ℝ} (x₀ : E)
    (hL : 0 < L) (hf_conv : ConvexOn ℝ univ f)
    (hsmooth : TauCeti.HasLipschitzGrad L f (∇ f))
    {xStar : E} (hmin : IsMinOn f univ xStar)
    (hρ0 : ∀ t, 0 ≤ ρ t) (hρL : ∀ t, ρ t ≤ 1 / L) (t : ℕ) :
    ‖usamDetPolyakIter f (f xStar) ρ x₀ (t + 1) - xStar‖ ≤
      ‖usamDetPolyakIter f (f xStar) ρ x₀ t - xStar‖ := by
  have hdesc := usamDetPolyakIter_descent x₀ hL hf_conv hsmooth hmin hρ0 hρL t
  have hdrop : 0 ≤ (1 - L * ρ t) ^ 2 / (2 * L) *
      (f (usamDetPolyakIter f (f xStar) ρ x₀ t) - f xStar) :=
    mul_nonneg (div_nonneg (sq_nonneg _) (mul_pos two_pos hL).le)
      (sub_nonneg.mpr (hmin (mem_univ _)))
  have hsq : ‖usamDetPolyakIter f (f xStar) ρ x₀ (t + 1) - xStar‖ ^ 2 ≤
      ‖usamDetPolyakIter f (f xStar) ρ x₀ t - xStar‖ ^ 2 := by
    linarith
  by_contra! hlt
  nlinarith [norm_nonneg (usamDetPolyakIter f (f xStar) ρ x₀ (t + 1) - xStar),
    norm_nonneg (usamDetPolyakIter f (f xStar) ρ x₀ t - xStar)]

/-- The sequence `t ↦ ‖usamDetPolyakIter f (f xStar) ρ x₀ t - xStar‖` is non-increasing. -/
theorem usamDetPolyakIter_norm_sub_antitone {L : ℝ} {f : E → ℝ} {ρ : ℕ → ℝ} (x₀ : E)
    (hL : 0 < L) (hf_conv : ConvexOn ℝ univ f)
    (hsmooth : TauCeti.HasLipschitzGrad L f (∇ f))
    {xStar : E} (hmin : IsMinOn f univ xStar)
    (hρ0 : ∀ t, 0 ≤ ρ t) (hρL : ∀ t, ρ t ≤ 1 / L) :
    Antitone (fun t ↦ ‖usamDetPolyakIter f (f xStar) ρ x₀ t - xStar‖) :=
  antitone_nat_of_succ_le (usamDetPolyakIter_norm_sub_le x₀ hL hf_conv hsmooth hmin hρ0 hρL)

end PolyakSchedulerProperties

end Papers.arxiv_2606_01827
