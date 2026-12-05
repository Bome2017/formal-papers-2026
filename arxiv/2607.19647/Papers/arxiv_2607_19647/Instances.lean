module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clemens Sirotenko, "On the Universality of
   Simple Trust-Region Algorithms", arXiv:2607.19647, https://arxiv.org/abs/2607.19647. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2607_19647.BasicTR
public import Papers.arxiv_2607_19647.UniCAT

import PaperLib.Optimization.FirstOrder.ConvexGradient
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Gradient-Decrease Obstruction, Trajectory Builders, and 2D Witnesses (`arXiv:2607.19647`)

Sharpness obstruction for gradient-based fractional Cauchy decrease when `α ≠ 1`, constructive
inexact basic trust-region and exact UniCAT trajectory builders on finite-dimensional real Hilbert
spaces, genuine two-dimensional non-quadratic strongly convex and nonconvex objectives on
`EuclideanSpace ℝ (Fin 2)` inhabiting all standing assumptions across every Hölder exponent
`ν ∈ [0, 1]`, and end-to-end complexity and local fast convergence instantiations.

## Main declarations

- **Gradient-based fractional decrease sharpness**: `gradient_fcd_holds_of_alpha_eq_one`,
  `gradient_fcd_obstruction_of_alpha_ne_one`, `gradient_fcd_obstruction_of_alpha_lt_one`,
  `gradient_fcd_iff_alpha_eq_one`.
- **Finite-dimensional trajectory constructors**: `exists_inexact_basicTRTrajectory`,
  `exists_uniCATTrajectory`, `exists_basicTRTrajectory_and_uniCATTrajectory`.
- **Non-quadratic strongly convex 2D witness**: `cosPerturbedStrongConvex`,
  `cosPerturbedStrongConvex_def`, `cosPerturbedStrongConvex_zero`,
  `minimizerSet_cosPerturbedStrongConvex`, `infValue_cosPerturbedStrongConvex`,
  `gradHessian_cosPerturbedStrongConvex_nonconstant`, `strongConvexOn_cosPerturbedStrongConvex`,
  `gradHessian_cosPerturbedStrongConvex_zero_posDef`, `boundedHessian_cosPerturbedStrongConvex`,
  `nonconvexAssumptions_cosPerturbedStrongConvex`, `convexAssumptions_cosPerturbedStrongConvex`,
  `infValue_lt_cosPerturbedStrongConvex_single`.
- **Genuinely nonconvex 2D witness**: `cosPerturbedNonconvex`, `cosPerturbedNonconvex_def`,
  `cosPerturbedNonconvex_zero`, `not_convexOn_cosPerturbedNonconvex`,
  `gradHessian_cosPerturbedNonconvex_zero_indefinite`, `boundedHessian_cosPerturbedNonconvex`,
  `nonconvexAssumptions_cosPerturbedNonconvex`.
- **End-to-end 2D instantiations across `ν ∈ [0, 1]`**:
  `cosPerturbedStrongConvex_basicTR_end_to_end`, `cosPerturbedNonconvex_basicTR_end_to_end`,
  `cosPerturbedStrongConvex_uniCAT_end_to_end`, `cosPerturbedNonconvex_uniCAT_end_to_end`.

## Source correspondence

Clemens Sirotenko, *"On the Universality of Simple Trust-Region Algorithms"*, `arXiv:2607.19647`
(`arxiv_submission1.tex`):
- `\label{rem:testability_of_fcd}` (`arxiv_submission1.tex:1161-1173`):
  `gradient_fcd_holds_of_alpha_eq_one`, `gradient_fcd_obstruction_of_alpha_ne_one`,
  `gradient_fcd_obstruction_of_alpha_lt_one`, `gradient_fcd_iff_alpha_eq_one`.
- `\label{alg:abstract_tr_algorithm}`, `\label{var:variant2}`:
  `exists_inexact_basicTRTrajectory`, `exists_uniCATTrajectory`,
  `exists_basicTRTrajectory_and_uniCATTrajectory`.
- `\label{ass:nonconvex_assumptions}`, Sections 4–5 end-to-end instantiations:
  `cosPerturbedStrongConvex`, `cosPerturbedNonconvex`,
  `cosPerturbedStrongConvex_basicTR_end_to_end`, `cosPerturbedNonconvex_basicTR_end_to_end`,
  `cosPerturbedStrongConvex_uniCAT_end_to_end`, `cosPerturbedNonconvex_uniCAT_end_to_end`.

## Formalization Notes

None.
-/

public section

open Filter Optimization PaperLib.Optimization.FirstOrder Set
open scoped ContDiff Gradient InnerProductSpace Topology

namespace Papers.arxiv_2607_19647

section GradientFCDObstruction

private lemma trModel_half_norm_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (x s : H) :
    trModel (fun w : H ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2) x s = (1 / 2 : ℝ) * ‖x + s‖ ^ 2 := by
  have hgH := gradHessian_half_norm_sq x
  rw [trModel_eq, hgH.1, hgH.2, ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq,
    norm_add_sq_real]; ring

/-- On any real Hilbert space `H`, `w ↦ (1 / 2) * ‖w‖ ^ 2` satisfies the gradient-based fractional
decrease bound of order `α = 1` with `κ₁ = 1 / 2` and `κ₂ = 1` for every `Δ > 0`. -/
theorem gradient_fcd_holds_of_alpha_eq_one {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (x sStar : H) {Δ : ℝ} (hΔ : 0 < Δ)
    (hsStar : IsMinOn (trModel (fun w : H ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2) x)
      (Metric.closedBall 0 Δ) sStar) :
    (1 / 2 : ℝ) * ‖gradient (fun w : H ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2) x‖ *
        min (1 * ‖gradient (fun w : H ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2) x‖ ^ (1 : ℝ)) Δ ≤
      predDecrease (fun w : H ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2) x sStar := by
  rw [(gradHessian_half_norm_sq x).1, Real.rpow_one, one_mul, predDecrease_def, trModel_zero]
  rcases le_or_gt ‖x‖ Δ with hxΔ | hxΔ
  · have hmem : -x ∈ Metric.closedBall (0 : H) Δ := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_neg]; exact hxΔ
    have hm : trModel (fun w : H ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2) x sStar ≤
        trModel (fun w : H ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2) x (-x) := hsStar hmem
    rw [trModel_half_norm_sq x (-x), add_neg_cancel, norm_zero] at hm
    rw [min_eq_left hxΔ]; nlinarith
  · have hx_pos : 0 < ‖x‖ := lt_trans hΔ hxΔ
    set u : H := -(Δ / ‖x‖) • x
    have hu_mem : u ∈ Metric.closedBall (0 : H) Δ := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, norm_neg,
        Real.norm_of_nonneg (div_nonneg hΔ.le hx_pos.le), div_mul_cancel₀ Δ hx_pos.ne']
    have hxu : x + u = (1 - Δ / ‖x‖) • x := by simp only [u]; module
    have hnonneg : 0 ≤ 1 - Δ / ‖x‖ := sub_nonneg.mpr ((div_le_one hx_pos).mpr hxΔ.le)
    have hmu : trModel (fun w : H ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2) x u = (1 / 2 : ℝ) * (‖x‖ - Δ) ^ 2 := by
      rw [trModel_half_norm_sq, hxu, norm_smul, Real.norm_of_nonneg hnonneg]
      field_simp [hx_pos.ne']
    have hm : trModel (fun w : H ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2) x sStar ≤
        trModel (fun w : H ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2) x u := hsStar hu_mem
    have hle := hm.trans_eq hmu
    rw [min_eq_right hxΔ.le]; nlinarith

/-- For every `α ≠ 1` and `κ₁, κ₂ > 0`, `t ↦ (1 / 2) * t ^ 2` violates the uniform gradient-based
fractional decrease inequality of order `α` across trust-region radii `Δ > 0`. -/
theorem gradient_fcd_obstruction_of_alpha_ne_one {α κ₁ κ₂ : ℝ}
    (hα : α ≠ 1) (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) :
    ¬ ∀ (x Δ sStar : ℝ), 0 < Δ →
        IsMinOn (trModel (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2) x) (Metric.closedBall 0 Δ) sStar →
        κ₁ * ‖gradient (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2) x‖ *
          min (κ₂ * ‖gradient (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2) x‖ ^ α) Δ ≤
        predDecrease (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2) x sStar := by
  intro hall
  have hf_eq : (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2) = fun t : ℝ ↦ (1 / 2 : ℝ) * ‖t‖ ^ 2 := by
    ext t; rw [Real.norm_eq_abs, sq_abs]
  have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr hα.symm
  have hc_pos : 0 < κ₁ * κ₂ := mul_pos hκ₁ hκ₂
  set x : ℝ := (κ₁ * κ₂) ^ (1 / (1 - α))
  have hx_pos : 0 < x := Real.rpow_pos_of_pos hc_pos _
  have hx_pow : x ^ (1 - α) = κ₁ * κ₂ := by
    rw [show x = (κ₁ * κ₂) ^ (1 / (1 - α)) from rfl, ← Real.rpow_mul hc_pos.le,
      one_div_mul_cancel h1α, Real.rpow_one]
  set Δ : ℝ := max x (κ₂ * x ^ α) + 1
  have hΔ_pos : 0 < Δ := by linarith [le_max_left x (κ₂ * x ^ α)]
  have hmin : IsMinOn (trModel (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2) x)
      (Metric.closedBall 0 Δ) (-x) := by
    rw [isMinOn_iff]; intro s _
    rw [hf_eq, trModel_half_norm_sq, trModel_half_norm_sq, add_neg_cancel, norm_zero]
    nlinarith [sq_nonneg ‖x + s‖]
  have hinst := hall x Δ (-x) hΔ_pos hmin
  rw [hf_eq, (gradHessian_half_norm_sq x).1, predDecrease_def, trModel_zero,
    trModel_half_norm_sq, add_neg_cancel, norm_zero, Real.norm_of_nonneg hx_pos.le,
    min_eq_left (by linarith [le_max_right x (κ₂ * x ^ α)])] at hinst
  have hx_sq : x ^ 2 = x * x ^ α * (κ₁ * κ₂) := by
    calc x ^ 2 = x ^ (2 : ℝ) := (Real.rpow_two x).symm
      _ = x ^ (1 + α + (1 - α)) := by ring_nf
      _ = x ^ (1 + α) * x ^ (1 - α) := Real.rpow_add hx_pos (1 + α) (1 - α)
      _ = (x ^ (1 : ℝ) * x ^ α) * x ^ (1 - α) := by rw [Real.rpow_add hx_pos 1 α]
      _ = x * x ^ α * (κ₁ * κ₂) := by rw [Real.rpow_one, hx_pow]
  have hprod_pos : 0 < κ₁ * x * (κ₂ * x ^ α) :=
    mul_pos (mul_pos hκ₁ hx_pos) (mul_pos hκ₂ (Real.rpow_pos_of_pos hx_pos α))
  nlinarith

/-- Sublinear specialization (`α < 1`): no `κ₁, κ₂ > 0` satisfy the uniform gradient-based
fractional decrease condition on `t ↦ (1 / 2) * t ^ 2` across all `Δ > 0`. -/
theorem gradient_fcd_obstruction_of_alpha_lt_one {α κ₁ κ₂ : ℝ}
    (hα : α < 1) (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) :
    ¬ ∀ (x Δ sStar : ℝ), 0 < Δ →
        IsMinOn (trModel (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2) x) (Metric.closedBall 0 Δ) sStar →
        κ₁ * ‖gradient (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2) x‖ *
          min (κ₂ * ‖gradient (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2) x‖ ^ α) Δ ≤
        predDecrease (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2) x sStar :=
  gradient_fcd_obstruction_of_alpha_ne_one hα.ne hκ₁ hκ₂

/-- On `t ↦ (1 / 2) * t ^ 2`, constants `κ₁, κ₂ > 0` satisfying the uniform gradient-based
fractional decrease condition for all `Δ > 0` exist if and only if `α = 1`. -/
theorem gradient_fcd_iff_alpha_eq_one (α : ℝ) :
    (∃ κ₁ > 0, ∃ κ₂ > 0, ∀ (x Δ sStar : ℝ), 0 < Δ →
      IsMinOn (trModel (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2) x) (Metric.closedBall 0 Δ) sStar →
      κ₁ * ‖gradient (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2) x‖ *
        min (κ₂ * ‖gradient (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2) x‖ ^ α) Δ ≤
      predDecrease (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2) x sStar) ↔ α = 1 := by
  refine ⟨fun ⟨κ₁, hκ₁, κ₂, hκ₂, hall⟩ ↦ by_contra fun hne ↦
    gradient_fcd_obstruction_of_alpha_ne_one hne hκ₁ hκ₂ hall, fun h ↦ ?_⟩
  subst h; refine ⟨1 / 2, by norm_num, 1, zero_lt_one, fun x Δ sStar hΔ hsStar ↦ ?_⟩
  have hf_eq : (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2) = fun t : ℝ ↦ (1 / 2 : ℝ) * ‖t‖ ^ 2 := by
    ext t; rw [Real.norm_eq_abs, sq_abs]
  rw [hf_eq] at hsStar ⊢; exact gradient_fcd_holds_of_alpha_eq_one x sStar hΔ hsStar
end GradientFCDObstruction

section TrajectoryBuilders
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

private lemma predDecrease_smul_ge_of_isMinOn_closedBall {f : H → ℝ} {x sStar : H}
    {Δ θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hmem : sStar ∈ Metric.closedBall (0 : H) Δ)
    (hmin : IsMinOn (trModel f x) (Metric.closedBall 0 Δ) sStar) :
    θ ^ 2 * predDecrease f x sStar ≤ predDecrease f x (θ • sStar) := by
  have hneg_mem : -sStar ∈ Metric.closedBall (0 : H) Δ := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_neg]
    rwa [Metric.mem_closedBall, dist_zero_right] at hmem
  have hle : trModel f x sStar ≤ trModel f x (-sStar) := hmin hneg_mem
  rw [trModel_eq, trModel_eq, inner_neg_right, ContinuousLinearMap.map_neg, inner_neg_left,
    inner_neg_right, neg_neg] at hle
  have hg_nonpos : ⟪gradient f x, sStar⟫_ℝ ≤ 0 := by linarith
  rw [predDecrease_eq, predDecrease_eq, inner_smul_right, ContinuousLinearMap.map_smul,
    inner_smul_left, inner_smul_right]; simp only [conj_trivial]
  nlinarith [mul_nonneg (mul_nonneg hθ0 (sub_nonneg.mpr hθ1)) (neg_nonneg.mpr hg_nonpos)]

private noncomputable def chooseExactStep (f : H → ℝ) (z : H) (r : ℝ) : H :=
  if hr : 0 ≤ r then
    (exists_isMinOn_closedBall_quadraticModel (f z) (gradient f z) (gradHessian f z) hr).choose
  else 0

private lemma chooseExactStep_spec (f : H → ℝ) (z : H) {r : ℝ} (hr_pos : 0 < r) :
    chooseExactStep f z r ∈ Metric.closedBall (0 : H) r ∧
      IsMinOn (trModel f z) (Metric.closedBall 0 r) (chooseExactStep f z r) := by
  have hr : 0 ≤ r := hr_pos.le
  have hspec := (exists_isMinOn_closedBall_quadraticModel (f z) (gradient f z)
    (gradHessian f z) hr).choose_spec
  have htr : quadraticModel (f z) (gradient f z) (gradHessian f z) 0 = trModel f z :=
    funext fun u ↦ (trModel_def f z u).symm
  simp only [chooseExactStep, hr, ↓reduceDIte]; exact ⟨hspec.1, htr ▸ hspec.2⟩

private noncomputable def nextRadius (ρ η₁ η₂ γ₂ γ₃ Δ : ℝ) : ℝ :=
  if ρ < η₁ then γ₂ * Δ else if ρ < η₂ then Δ else γ₃ * Δ

private noncomputable def nextTRPair (f : H → ℝ) (ϑ η₁ η₂ γ₂ γ₃ : ℝ)
    (stepOf : H → ℝ → H) (p : H × ℝ) : H × ℝ :=
  @ite (H × ℝ) (gradient f p.1 = 0) (Classical.propDecidable _) p
    (let sk := stepOf p.1 p.2; let ρ := acceptRatio f ϑ p.1 sk
     (@ite H (η₁ ≤ ρ) (Classical.propDecidable _) (p.1 + sk) p.1, nextRadius ρ η₁ η₂ γ₂ γ₃ p.2))

private def iterState {α : Type*} (init : α) (step : α → α) : ℕ → α
  | 0 => init | k + 1 => step (iterState init step k)

private lemma isTRFrameworkTrajectory_of_stepRule (f : H → ℝ) (x₀ : H)
    {Δ₀ ϑ η₁ η₂ γ₁ γ₂ γ₃ : ℝ} (hΔ₀ : 0 < Δ₀) (hparams : IsTRParameters ϑ η₁ η₂ γ₁ γ₂ γ₃)
    (stepOf : H → ℝ → H) (hstep_zero : ∀ z r, gradient f z = 0 → stepOf z r = 0)
    (hstep_feas : ∀ z r, 0 < r → ‖stepOf z r‖ ≤ r) :
    let state := iterState (x₀, Δ₀) (nextTRPair f ϑ η₁ η₂ γ₂ γ₃ stepOf)
    (∀ k, 0 < (state k).2) ∧
      IsTRFrameworkTrajectory f ϑ η₁ η₂ γ₁ γ₂ γ₃
        (fun k ↦ (state k).1) (fun k ↦ stepOf (state k).1 (state k).2) (fun k ↦ (state k).2) := by
  classical
  intro state
  have hγ₂_pos : 0 < γ₂ := lt_of_lt_of_le hparams.2.2.2.2.1 hparams.2.2.2.2.2.1
  have hγ₃_ge : 1 ≤ γ₃ := hparams.2.2.2.2.2.2.2
  have hsucc : ∀ k, state (k + 1) = nextTRPair f ϑ η₁ η₂ γ₂ γ₃ stepOf (state k) := fun _ ↦ rfl
  have hΔ_pos : ∀ k : ℕ, 0 < (state k).2 := fun k ↦ by
    induction k with
    | zero => exact hΔ₀
    | succ k ih =>
      rw [hsucc k]; by_cases hg : gradient f (state k).1 = 0
      · simp [nextTRPair, hg, ih]
      · simp only [nextTRPair, hg, ↓reduceIte, nextRadius]; split_ifs
        · exact mul_pos hγ₂_pos ih
        · exact ih
        · exact mul_pos (lt_of_lt_of_le zero_lt_one hγ₃_ge) ih
  refine ⟨hΔ_pos, ⟨hparams, hΔ₀, fun k ↦ hstep_feas (state k).1 (state k).2 (hΔ_pos k),
    fun k hg ↦ by
      rw [hsucc k]; exact ⟨hstep_zero _ _ hg, by simp [nextTRPair, hg], by simp [nextTRPair, hg]⟩,
    fun k hg ↦ by rw [hsucc k]; simp [nextTRPair, hg],
    fun k hg h1 ↦ by
      rw [hsucc k]; simp only [nextTRPair, hg, ↓reduceIte, nextRadius, h1]
      exact ⟨mul_le_mul_of_nonneg_right hparams.2.2.2.2.2.1 (hΔ_pos k).le, le_rfl⟩,
    fun k hg h1 h2 ↦ by
      rw [hsucc k]; simp only [nextTRPair, hg, ↓reduceIte, nextRadius, not_lt.mpr h1, h2]
      exact ⟨mul_le_of_le_one_left (hΔ_pos k).le hparams.2.2.2.2.2.2.1.le, le_rfl⟩,
    fun k hg h2 ↦ by
      rw [hsucc k]
      have hnot1 : ¬ acceptRatio f ϑ (state k).1 (stepOf (state k).1 (state k).2) < η₁ :=
        not_lt.mpr (hparams.2.2.1.trans h2)
      simp only [nextTRPair, hg, ↓reduceIte, nextRadius, hnot1, not_lt.mpr h2]
      exact ⟨le_mul_of_one_le_left (hΔ_pos k).le hγ₃_ge, le_rfl⟩⟩⟩

/-- On any finite-dimensional real Hilbert space `H`, every `f : H → ℝ`, `x₀ : H`, `Δ₀ > 0`,
`τBar > 0`, and `IsTRParameters 0 η₁ η₂ γ₁ γ₂ γ₃` admit a genuinely inexact basic trust-region
trajectory starting at `(x₀, Δ₀)` with `0 < τ k < τBar`, `τ k ≤ ‖gradient f (x k)‖ ^ 2`, and
`s k ≠ sStar` at every active iteration. -/
theorem exists_inexact_basicTRTrajectory (f : H → ℝ) (x₀ : H)
    {Δ₀ η₁ η₂ γ₁ γ₂ γ₃ τBar : ℝ} (hΔ₀ : 0 < Δ₀) (hτBar : 0 < τBar)
    (hparams : IsTRParameters 0 η₁ η₂ γ₁ γ₂ γ₃) :
    ∃ (x s : ℕ → H) (Δ τ : ℕ → ℝ),
      x 0 = x₀ ∧ Δ 0 = Δ₀ ∧ IsBasicTRTrajectory f η₁ η₂ γ₁ γ₂ γ₃ τBar x s Δ τ ∧
      (∀ k : ℕ, τ k ≤ ‖gradient f (x k)‖ ^ 2) ∧
      ∀ k : ℕ, gradient f (x k) ≠ 0 →
        0 < τ k ∧ τ k ≤ ‖gradient f (x k)‖ ^ 2 ∧
        ∃ sStar ∈ Metric.closedBall (0 : H) (Δ k),
          IsMinOn (trModel f (x k)) (Metric.closedBall 0 (Δ k)) sStar ∧ s k ≠ sStar ∧
          predDecrease f (x k) (s k) ≥ (1 / (1 + τ k)) * predDecrease f (x k) sStar := by
  classical
  let tauOf : H → ℝ := fun z ↦
    if gradient f z = 0 then 0 else (1 / 2 : ℝ) * min τBar (‖gradient f z‖ ^ 2)
  let stepOf : H → ℝ → H := fun z r ↦
    if gradient f z = 0 then 0 else (1 / Real.sqrt (1 + tauOf z)) • chooseExactStep f z r
  have htau_props : ∀ z : H, gradient f z ≠ 0 →
      0 < tauOf z ∧ tauOf z < τBar ∧ tauOf z ≤ ‖gradient f z‖ ^ 2 := fun z hg ↦ by
    have hg_sq : 0 < ‖gradient f z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hg)
    simp only [tauOf, hg, ↓reduceIte]
    exact ⟨mul_pos (by norm_num) (lt_min hτBar hg_sq),
      by linarith [min_le_left τBar (‖gradient f z‖ ^ 2)],
      by linarith [min_le_right τBar (‖gradient f z‖ ^ 2)]⟩
  have htheta_bounds : ∀ z : H, gradient f z ≠ 0 →
      0 < 1 / Real.sqrt (1 + tauOf z) ∧ 1 / Real.sqrt (1 + tauOf z) < 1 := fun z hg ↦ by
    have hgt1 : 1 < Real.sqrt (1 + tauOf z) := by
      rw [Real.lt_sqrt zero_le_one]; linarith [(htau_props z hg).1]
    exact ⟨div_pos zero_lt_one (lt_trans zero_lt_one hgt1),
      (div_lt_one (lt_trans zero_lt_one hgt1)).mpr hgt1⟩
  have hstep_zero : ∀ z r, gradient f z = 0 → stepOf z r = 0 := fun z r hg ↦ by simp [stepOf, hg]
  have hstep_feas : ∀ z r, 0 < r → ‖stepOf z r‖ ≤ r := fun z r hr ↦ by
    by_cases hg : gradient f z = 0
    · rw [hstep_zero z r hg, norm_zero]; exact hr.le
    · have hθ := htheta_bounds z hg
      have hmem := (chooseExactStep_spec f z hr).1
      rw [Metric.mem_closedBall, dist_zero_right] at hmem
      simp only [stepOf, hg, ↓reduceIte, norm_smul, Real.norm_of_nonneg hθ.1.le]
      exact (mul_le_mul hθ.2.le hmem (norm_nonneg _) zero_le_one).trans_eq (one_mul r)
  obtain ⟨hΔ_pos, hframe⟩ :=
    isTRFrameworkTrajectory_of_stepRule f x₀ hΔ₀ hparams stepOf hstep_zero hstep_feas
  set state := iterState (x₀, Δ₀) (nextTRPair f 0 η₁ η₂ γ₂ γ₃ stepOf)
  set x : ℕ → H := fun k ↦ (state k).1; set Δ : ℕ → ℝ := fun k ↦ (state k).2
  set s : ℕ → H := fun k ↦ stepOf (x k) (Δ k); set τ : ℕ → ℝ := fun k ↦ tauOf (x k)
  have hinexact : ∀ k : ℕ, gradient f (x k) ≠ 0 →
      chooseExactStep f (x k) (Δ k) ∈ Metric.closedBall (0 : H) (Δ k) ∧
        IsMinOn (trModel f (x k)) (Metric.closedBall 0 (Δ k)) (chooseExactStep f (x k) (Δ k)) ∧
        s k ≠ chooseExactStep f (x k) (Δ k) ∧
        predDecrease f (x k) (s k) ≥
          (1 / (1 + τ k)) * predDecrease f (x k) (chooseExactStep f (x k) (Δ k)) := fun k hg ↦ by
    obtain ⟨hmem, hmin⟩ := chooseExactStep_spec f (x k) (hΔ_pos k)
    have hτ := (htau_props (x k) hg).1; have hθ := htheta_bounds (x k) hg
    have hs_eq : s k = (1 / Real.sqrt (1 + τ k)) • chooseExactStep f (x k) (Δ k) := by
      simp [s, stepOf, hg, τ]
    have hne : s k ≠ chooseExactStep f (x k) (Δ k) := by
      rw [hs_eq]; intro heq
      have hsub : (1 / Real.sqrt (1 + τ k) - 1) • chooseExactStep f (x k) (Δ k) = 0 := by
        rw [sub_smul, one_smul, heq, sub_self]
      rcases smul_eq_zero.mp hsub with hscalar | hvec
      · linarith [hθ.2]
      · have hp_pos : 0 < predDecrease f (x k) (chooseExactStep f (x k) (Δ k)) :=
          predDecrease_pos_of_inexact (sStar := chooseExactStep f (x k) (Δ k)) (hΔ_pos k) hg
            le_rfl hmin (by simp)
        rw [hvec, predDecrease_zero] at hp_pos; exact lt_irrefl 0 hp_pos
    have hsq : (1 / Real.sqrt (1 + τ k)) ^ 2 = 1 / (1 + τ k) := by
      rw [div_pow, one_pow, Real.sq_sqrt (by linarith)]
    refine ⟨hmem, hmin, hne, ?_⟩; rw [hs_eq, ← hsq]
    exact predDecrease_smul_ge_of_isMinOn_closedBall hθ.1.le hθ.2.le hmem hmin
  have htau_all : ∀ k : ℕ, τ k ≤ ‖gradient f (x k)‖ ^ 2 := fun k ↦ by
    by_cases hg : gradient f (x k) = 0
    · simp [τ, tauOf, hg]
    · exact (htau_props (x k) hg).2.2
  refine ⟨x, s, Δ, τ, rfl, rfl, ⟨hframe, hτBar, fun k hg ↦ (htau_props (x k) hg).1.le,
    fun k hg ↦ (htau_props (x k) hg).2.1, fun k hg ↦
      let ⟨_, hmin, _, hdec⟩ := hinexact k hg; ⟨chooseExactStep f (x k) (Δ k), hmin, hdec⟩⟩,
    htau_all, fun k hg ↦ ?_⟩
  obtain ⟨hτ_pos, _, hτ_le⟩ := htau_props (x k) hg
  obtain ⟨hmem, hmin, hne, hdec⟩ := hinexact k hg
  exact ⟨hτ_pos, hτ_le, chooseExactStep f (x k) (Δ k), hmem, hmin, hne, hdec⟩

/-- On any finite-dimensional real Hilbert space `H`, every `f : H → ℝ`, `x₀ : H`, `Δ₀ > 0`,
`ϑ > 0`, and `IsTRParameters ϑ η₁ η₂ γ₁ γ₂ γ₃` admit an exact UniCAT trajectory starting at
`(x₀, Δ₀)`. -/
theorem exists_uniCATTrajectory (f : H → ℝ) (x₀ : H)
    {Δ₀ ϑ η₁ η₂ γ₁ γ₂ γ₃ : ℝ} (hΔ₀ : 0 < Δ₀) (hϑ : 0 < ϑ)
    (hparams : IsTRParameters ϑ η₁ η₂ γ₁ γ₂ γ₃) :
    ∃ (x s : ℕ → H) (Δ : ℕ → ℝ),
      x 0 = x₀ ∧ Δ 0 = Δ₀ ∧ IsUniCATTrajectory f ϑ η₁ η₂ γ₁ γ₂ γ₃ x s Δ := by
  classical
  let stepOf : H → ℝ → H := fun z r ↦
    if gradient f z = 0 then 0 else chooseExactStep f z r
  have hstep_zero : ∀ z r, gradient f z = 0 → stepOf z r = 0 := fun z r hg ↦ by simp [stepOf, hg]
  have hstep_feas : ∀ z r, 0 < r → ‖stepOf z r‖ ≤ r := fun z r hr ↦ by
    by_cases hg : gradient f z = 0
    · rw [hstep_zero z r hg, norm_zero]; exact hr.le
    · have hmem := (chooseExactStep_spec f z hr).1
      rw [Metric.mem_closedBall, dist_zero_right] at hmem; simpa [stepOf, hg] using hmem
  obtain ⟨hΔ_pos, hframe⟩ :=
    isTRFrameworkTrajectory_of_stepRule f x₀ hΔ₀ hparams stepOf hstep_zero hstep_feas
  refine ⟨_, _, _, rfl, rfl, ⟨hframe, hϑ, fun k hg ↦ ?_⟩⟩
  simpa [stepOf, hg] using (chooseExactStep_spec f _ (hΔ_pos k)).2

/-- Combined constructive trajectory existence on any finite-dimensional real Hilbert space `H`:
every `f : H → ℝ`, `x₀ : H`, `Δ₀ > 0`, `ϑ > 0`, `τBar > 0`, and `IsTRParameters ϑ η₁ η₂ γ₁ γ₂ γ₃`
admit both a genuinely inexact `IsBasicTRTrajectory` and an exact `IsUniCATTrajectory` starting at
`(x₀, Δ₀)`. -/
theorem exists_basicTRTrajectory_and_uniCATTrajectory (f : H → ℝ) (x₀ : H)
    {Δ₀ ϑ η₁ η₂ γ₁ γ₂ γ₃ τBar : ℝ} (hΔ₀ : 0 < Δ₀) (hϑ : 0 < ϑ) (hτBar : 0 < τBar)
    (hparams : IsTRParameters ϑ η₁ η₂ γ₁ γ₂ γ₃) :
    (∃ (x s : ℕ → H) (Δ τ : ℕ → ℝ),
      x 0 = x₀ ∧ Δ 0 = Δ₀ ∧ IsBasicTRTrajectory f η₁ η₂ γ₁ γ₂ γ₃ τBar x s Δ τ ∧
      (∀ k : ℕ, τ k ≤ ‖gradient f (x k)‖ ^ 2) ∧
      ∀ k : ℕ, gradient f (x k) ≠ 0 → 0 < τ k ∧ τ k ≤ ‖gradient f (x k)‖ ^ 2) ∧
    (∃ (x s : ℕ → H) (Δ : ℕ → ℝ),
      x 0 = x₀ ∧ Δ 0 = Δ₀ ∧ IsUniCATTrajectory f ϑ η₁ η₂ γ₁ γ₂ γ₃ x s Δ) := by
  obtain ⟨xB, sB, ΔB, τB, hxB, hΔB, hbasic, htau_all, hactive⟩ :=
    exists_inexact_basicTRTrajectory f x₀ hΔ₀ hτBar ⟨le_rfl, hparams.2⟩
  exact ⟨⟨xB, sB, ΔB, τB, hxB, hΔB, hbasic, htau_all,
      fun k hg ↦ ⟨(hactive k hg).1, (hactive k hg).2.1⟩⟩,
    exists_uniCATTrajectory f x₀ hΔ₀ hϑ hparams⟩

end TrajectoryBuilders

section TwoDWitnesses

private abbrev Vec2 := EuclideanSpace ℝ (Fin 2)
private noncomputable def e₀Vec2 : Vec2 := EuclideanSpace.single 0 1
private noncomputable def proj₀Op : Vec2 →L[ℝ] Vec2 :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight e₀Vec2
private lemma e₀Vec2_norm : ‖e₀Vec2‖ = 1 := by simp [e₀Vec2]
private lemma proj₀Op_apply (v : Vec2) : proj₀Op v = (v 0) • e₀Vec2 := rfl

private lemma norm_proj₀Op_le : ‖proj₀Op‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  rw [proj₀Op_apply, norm_smul, e₀Vec2_norm, mul_one, one_mul]; exact PiLp.norm_apply_le v 0

private noncomputable def cosPerturbedAux (c : ℝ) (x : Vec2) : ℝ :=
  ‖x‖ ^ 2 + c * (Real.cos (x 0) - 1)

private lemma contDiff_cosPerturbedAux (c : ℝ) : ContDiff ℝ 2 (cosPerturbedAux c) := by
  have hnsq : ContDiff ℝ 2 (fun x : Vec2 ↦ ‖x‖ ^ 2) := by
    have heq : (fun x : Vec2 ↦ ‖x‖ ^ 2) = fun x : Vec2 ↦ ⟪x, x⟫_ℝ :=
      funext fun x ↦ (real_inner_self_eq_norm_sq x).symm
    rw [heq]; exact contDiff_id.inner ℝ contDiff_id
  have hcos : ContDiff ℝ 2 (fun x : Vec2 ↦ Real.cos (x 0)) :=
    Real.contDiff_cos.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  exact hnsq.add (contDiff_const.mul (hcos.sub contDiff_const))

private lemma hasGradientAt_cosPerturbedAux (c : ℝ) (x : Vec2) :
    HasGradientAt (cosPerturbedAux c) ((2 : ℝ) • x - (c * Real.sin (x 0)) • e₀Vec2) x := by
  rw [hasGradientAt_iff_hasFDerivAt_innerSL]
  have hnsq : HasFDerivAt (fun z : Vec2 ↦ ‖z‖ ^ 2) ((2 : ℕ) • innerSL ℝ x) x := by
    simpa only [id_eq, ContinuousLinearMap.comp_id] using (hasFDerivAt_id x).norm_sq
  have hcos : HasFDerivAt (fun z : Vec2 ↦ Real.cos (z 0))
      ((-Real.sin (x 0)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) x := by
    exact (Real.hasDerivAt_cos (x 0)).comp_hasFDerivAt x
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
  refine (hnsq.add ((hcos.sub_const 1).const_mul c)).congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
    innerSL_apply_apply, inner_sub_left, inner_smul_left, conj_trivial, e₀Vec2,
    EuclideanSpace.inner_single_left, one_mul]
  change 2 * ⟪x, v⟫_ℝ + c * (-Real.sin (x 0) * v 0) = 2 * ⟪x, v⟫_ℝ - c * Real.sin (x 0) * v 0
  ring

private lemma gradHessian_cosPerturbedAux (c : ℝ) (x : Vec2) :
    gradHessian (cosPerturbedAux c) x =
      (2 : ℝ) • ContinuousLinearMap.id ℝ Vec2 - (c * Real.cos (x 0)) • proj₀Op := by
  have hg_eq : gradient (cosPerturbedAux c) =
      fun z : Vec2 ↦ (2 : ℝ) • z - (c * Real.sin (z 0)) • e₀Vec2 :=
    funext fun z ↦ (hasGradientAt_cosPerturbedAux c z).gradient
  have hsin : HasFDerivAt (fun z : Vec2 ↦ c * Real.sin (z 0))
      ((c * Real.cos (x 0)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) x := by
    have hs : HasFDerivAt (fun z : Vec2 ↦ Real.sin (z 0))
        (Real.cos (x 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) x := by
      exact (Real.hasDerivAt_sin (x 0)).comp_hasFDerivAt x
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
    simpa [smul_smul, mul_assoc] using hs.const_mul c
  have h2 : HasFDerivAt (fun z : Vec2 ↦ (c * Real.sin (z 0)) • e₀Vec2)
      ((c * Real.cos (x 0)) • proj₀Op) x :=
    (hsin.smul_const e₀Vec2).congr_fderiv (by ext v; simp [proj₀Op, mul_smul])
  rw [gradHessian_def, hg_eq]
  exact (((hasFDerivAt_id x).const_smul (2 : ℝ)).sub h2).fderiv

private lemma abs_cos_sub_cos_le_two_mul_rpow (a b : ℝ) {d ν : ℝ}
    (hd_ge : |a - b| ≤ d) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) :
    |Real.cos a - Real.cos b| ≤ 2 * d ^ ν := by
  have hd_nn : 0 ≤ d := (abs_nonneg _).trans hd_ge
  have hlip : |Real.cos a - Real.cos b| ≤ |a - b| := by
    simpa [Real.dist_eq, one_mul] using Real.lipschitzWith_cos.dist_le_mul a b
  have hbdd2 : |Real.cos a - Real.cos b| ≤ 2 :=
    (abs_sub _ _).trans (by linarith [Real.abs_cos_le_one a, Real.abs_cos_le_one b])
  rcases eq_or_lt_of_le hd_nn with rfl | hd_pos
  · rw [sub_eq_zero.mp (abs_nonpos_iff.mp hd_ge), sub_self, abs_zero]
    exact mul_nonneg zero_le_two (Real.rpow_nonneg le_rfl ν)
  · rcases le_or_gt d 1 with hd1 | hd1
    · have hdrpow : d ≤ d ^ ν := by
        simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hd_pos hd1 hν1
      linarith [Real.rpow_nonneg hd_pos.le ν]
    · linarith [Real.one_le_rpow hd1.le hν0]

private lemma holder_gradHessian_cosPerturbedAux (c : ℝ) {ν : ℝ}
    (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) (x y : Vec2) :
    ‖gradHessian (cosPerturbedAux c) x - gradHessian (cosPerturbedAux c) y‖ ≤
      (2 * |c|) * ‖x - y‖ ^ ν := by
  rw [gradHessian_cosPerturbedAux, gradHessian_cosPerturbedAux]
  have hdiff : ((2 : ℝ) • ContinuousLinearMap.id ℝ Vec2 - (c * Real.cos (x 0)) • proj₀Op) -
      ((2 : ℝ) • ContinuousLinearMap.id ℝ Vec2 - (c * Real.cos (y 0)) • proj₀Op) =
      (c * (Real.cos (y 0) - Real.cos (x 0))) • proj₀Op := by module
  have hcoord : |y 0 - x 0| ≤ ‖x - y‖ := by rw [abs_sub_comm]; exact PiLp.norm_apply_le (x - y) 0
  have hcos := abs_cos_sub_cos_le_two_mul_rpow (y 0) (x 0) hcoord hν0 hν1
  rw [hdiff, norm_smul, Real.norm_eq_abs, abs_mul]
  calc |c| * |Real.cos (y 0) - Real.cos (x 0)| * ‖proj₀Op‖
      ≤ |c| * |Real.cos (y 0) - Real.cos (x 0)| * 1 :=
        mul_le_mul_of_nonneg_left norm_proj₀Op_le (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    _ ≤ |c| * (2 * ‖x - y‖ ^ ν) * 1 := by gcongr
    _ = (2 * |c|) * ‖x - y‖ ^ ν := by ring

private lemma norm_gradHessian_cosPerturbedAux_le (c : ℝ) (x : Vec2) :
    ‖gradHessian (cosPerturbedAux c) x‖ ≤ 2 + |c| := by
  rw [gradHessian_cosPerturbedAux]
  calc ‖(2 : ℝ) • ContinuousLinearMap.id ℝ Vec2 - (c * Real.cos (x 0)) • proj₀Op‖
      ≤ ‖(2 : ℝ) • ContinuousLinearMap.id ℝ Vec2‖ + ‖(c * Real.cos (x 0)) • proj₀Op‖ :=
        norm_sub_le _ _
    _ = 2 * ‖ContinuousLinearMap.id ℝ Vec2‖ + |c| * |Real.cos (x 0)| * ‖proj₀Op‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg zero_le_two, Real.norm_eq_abs, abs_mul]
    _ ≤ 2 * 1 + |c| * 1 * 1 := by
        gcongr
        · exact ContinuousLinearMap.norm_id_le
        · exact Real.abs_cos_le_one (x 0)
        · exact norm_proj₀Op_le
    _ = 2 + |c| := by ring

/-- Non-quadratic `1`-strongly convex witness `f(x) = ‖x‖ ^ 2 + cos(x₀) - 1` on `ℝ²`. -/
noncomputable def cosPerturbedStrongConvex (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ‖x‖ ^ 2 + Real.cos (x 0) - 1

theorem cosPerturbedStrongConvex_def (x : EuclideanSpace ℝ (Fin 2)) :
    cosPerturbedStrongConvex x = ‖x‖ ^ 2 + Real.cos (x 0) - 1 := by rfl

private lemma cosPerturbedStrongConvex_eq_aux : cosPerturbedStrongConvex = cosPerturbedAux 1 := by
  ext x; rw [cosPerturbedStrongConvex_def, cosPerturbedAux]; ring

/-- Value of `cosPerturbedStrongConvex` at the origin equals `0`. -/
@[simp] theorem cosPerturbedStrongConvex_zero : cosPerturbedStrongConvex 0 = 0 := by
  simp [cosPerturbedStrongConvex_def]

/-- Global `1`-strong convexity of `cosPerturbedStrongConvex` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem strongConvexOn_cosPerturbedStrongConvex :
    StrongConvexOn univ 1 cosPerturbedStrongConvex := by
  rw [cosPerturbedStrongConvex_eq_aux, strongConvexOn_iff_inner_sub_le_of_hasGradientAt
    convex_univ (fun z _ ↦ hasGradientAt_cosPerturbedAux 1 z)]
  intro x _ y _
  have hsub : ((2 : ℝ) • y - (1 * Real.sin (y 0)) • e₀Vec2) -
      ((2 : ℝ) • x - (1 * Real.sin (x 0)) • e₀Vec2) =
      (2 : ℝ) • (y - x) - (Real.sin (y 0) - Real.sin (x 0)) • e₀Vec2 := by module
  rw [hsub, inner_sub_left, inner_smul_left, inner_smul_left, real_inner_self_eq_norm_sq]
  simp only [conj_trivial, e₀Vec2, EuclideanSpace.inner_single_left, one_mul, PiLp.sub_apply]
  have hsin : |Real.sin (y 0) - Real.sin (x 0)| ≤ |y 0 - x 0| := by
    simpa [Real.dist_eq, one_mul] using Real.lipschitzWith_sin.dist_le_mul (y 0) (x 0)
  have hprod : (Real.sin (y 0) - Real.sin (x 0)) * (y 0 - x 0) ≤ (y 0 - x 0) ^ 2 := by
    calc (Real.sin (y 0) - Real.sin (x 0)) * (y 0 - x 0)
        ≤ |Real.sin (y 0) - Real.sin (x 0)| * |y 0 - x 0| := by
          rw [← abs_mul]; exact le_abs_self _
      _ ≤ |y 0 - x 0| * |y 0 - x 0| := mul_le_mul_of_nonneg_right hsin (abs_nonneg _)
      _ = (y 0 - x 0) ^ 2 := by rw [← sq, sq_abs]
  have hc : |y 0 - x 0| ≤ ‖y - x‖ := PiLp.norm_apply_le (y - x) 0
  nlinarith [abs_nonneg (y 0 - x 0), sq_abs (y 0 - x 0)]

private lemma half_norm_sq_le_cosPerturbedStrongConvex (x : Vec2) :
    (1 / 2 : ℝ) * ‖x‖ ^ 2 ≤ cosPerturbedStrongConvex x := by
  have hsc := strongConvexOn_cosPerturbedStrongConvex
  rw [cosPerturbedStrongConvex_eq_aux] at hsc ⊢
  have htan := (strongConvexOn_iff_tangent_le_of_hasGradientAt convex_univ
    (fun z _ ↦ hasGradientAt_cosPerturbedAux 1 z)).mp hsc 0 (mem_univ 0) x (mem_univ x)
  have hg0 : (2 : ℝ) • (0 : Vec2) - (1 * Real.sin ((0 : Vec2) 0)) • e₀Vec2 = 0 := by simp
  have hf0 : cosPerturbedAux 1 0 = 0 := by simp [cosPerturbedAux]
  rw [hf0, hg0, sub_zero, inner_zero_left] at htan; linarith

/-- The global minimizer set of `cosPerturbedStrongConvex` is the singleton `{0}`. -/
theorem minimizerSet_cosPerturbedStrongConvex : minimizerSet cosPerturbedStrongConvex = {0} := by
  ext x; rw [mem_minimizerSet_iff, mem_singleton_iff]; refine ⟨fun hx ↦ ?_, ?_⟩
  · have hle : cosPerturbedStrongConvex x ≤ 0 := by
      simpa [cosPerturbedStrongConvex_zero] using hx (mem_univ 0)
    have hlb := half_norm_sq_le_cosPerturbedStrongConvex x
    exact norm_le_zero_iff.mp (by nlinarith [norm_nonneg x])
  · rintro rfl y _; rw [cosPerturbedStrongConvex_zero]
    exact (mul_nonneg (by norm_num) (sq_nonneg ‖y‖)).trans
      (half_norm_sq_le_cosPerturbedStrongConvex y)

/-- The global infimum value of `cosPerturbedStrongConvex` equals `0`. -/
theorem infValue_cosPerturbedStrongConvex : infValue cosPerturbedStrongConvex = 0 := by
  have hmem : (0 : Vec2) ∈ minimizerSet cosPerturbedStrongConvex := by
    rw [minimizerSet_cosPerturbedStrongConvex]; exact mem_singleton 0
  rw [infValue_eq_of_mem_minimizerSet hmem, cosPerturbedStrongConvex_zero]

/-- The Hessian of `cosPerturbedStrongConvex` is non-constant (`∇² f(0) ≠ ∇² f(π e₀)`). -/
theorem gradHessian_cosPerturbedStrongConvex_nonconstant :
    gradHessian cosPerturbedStrongConvex 0 ≠
      gradHessian cosPerturbedStrongConvex (EuclideanSpace.single 0 Real.pi) := by
  intro heq; rw [cosPerturbedStrongConvex_eq_aux] at heq
  have h0 := congr_arg (fun T : Vec2 →L[ℝ] Vec2 ↦ (T e₀Vec2) 0) heq
  rw [gradHessian_cosPerturbedAux, gradHessian_cosPerturbedAux] at h0
  simp [proj₀Op, e₀Vec2, Real.cos_pi] at h0; norm_num at h0

/-- Strict positive definiteness of `gradHessian cosPerturbedStrongConvex 0` along `v ≠ 0`. -/
theorem gradHessian_cosPerturbedStrongConvex_zero_posDef (v : EuclideanSpace ℝ (Fin 2))
    (hv : v ≠ 0) : 0 < ⟪v, gradHessian cosPerturbedStrongConvex 0 v⟫_ℝ := by
  rw [cosPerturbedStrongConvex_eq_aux, gradHessian_cosPerturbedAux]
  simp only [PiLp.zero_apply, Real.cos_zero, mul_one, sub_apply, smul_apply,
    ContinuousLinearMap.id_apply, proj₀Op_apply, inner_sub_right, inner_smul_right,
    real_inner_self_eq_norm_sq, e₀Vec2, EuclideanSpace.inner_single_right, conj_trivial]
  have hc : |v 0| ≤ ‖v‖ := PiLp.norm_apply_le v 0
  have hv_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
  nlinarith [abs_nonneg (v 0), sq_abs (v 0)]

/-- Uniform boundedness of the Hessian operator norms of `cosPerturbedStrongConvex`. -/
theorem boundedHessian_cosPerturbedStrongConvex : BoundedHessian cosPerturbedStrongConvex := by
  rw [boundedHessian_iff, cosPerturbedStrongConvex_eq_aux]; refine ⟨3, ?_⟩; rintro _ ⟨x, rfl⟩
  exact (norm_gradHessian_cosPerturbedAux_le 1 x).trans_eq (by norm_num)

/-- Standing `NonconvexAssumptions cosPerturbedStrongConvex ν 2` hold for all `ν ∈ [0, 1]`. -/
theorem nonconvexAssumptions_cosPerturbedStrongConvex {ν : ℝ} (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) :
    NonconvexAssumptions cosPerturbedStrongConvex ν 2 :=
  ⟨cosPerturbedStrongConvex_eq_aux ▸ contDiff_cosPerturbedAux 1,
    ⟨0, fun _ ⟨x, hx⟩ ↦ hx ▸ (mul_nonneg (by norm_num) (sq_nonneg ‖x‖)).trans
      (half_norm_sq_le_cosPerturbedStrongConvex x)⟩,
    minimizerSet_cosPerturbedStrongConvex ▸ singleton_nonempty 0, two_pos, hν0, hν1,
    fun x y ↦ by
      rw [cosPerturbedStrongConvex_eq_aux]
      simpa using holder_gradHessian_cosPerturbedAux 1 hν0 hν1 x y⟩

/-- Strict optimality gap `infValue cosPerturbedStrongConvex < cosPerturbedStrongConvex (e₀)`. -/
theorem infValue_lt_cosPerturbedStrongConvex_single :
    infValue cosPerturbedStrongConvex < cosPerturbedStrongConvex (EuclideanSpace.single 0 1) := by
  rw [infValue_cosPerturbedStrongConvex]
  have hlb := half_norm_sq_le_cosPerturbedStrongConvex e₀Vec2
  rw [e₀Vec2_norm] at hlb; change 0 < cosPerturbedStrongConvex e₀Vec2; linarith

/-- Standing `ConvexAssumptions cosPerturbedStrongConvex e₀ ν 2` hold for all `ν ∈ [0, 1]`. -/
theorem convexAssumptions_cosPerturbedStrongConvex {ν : ℝ} (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) :
    ConvexAssumptions cosPerturbedStrongConvex (EuclideanSpace.single 0 1) ν 2 := by
  refine ⟨nonconvexAssumptions_cosPerturbedStrongConvex hν0 hν1,
    strongConvexOn_cosPerturbedStrongConvex.convexOn fun r ↦ by positivity, ⟨2, ?_⟩⟩
  rintro r ⟨x, hx, rfl⟩
  rw [minimizerSet_cosPerturbedStrongConvex, Metric.infDist_singleton, dist_zero_right]
  have hlb := half_norm_sq_le_cosPerturbedStrongConvex x
  have hub : cosPerturbedStrongConvex (EuclideanSpace.single 0 1) ≤ 1 := by
    rw [cosPerturbedStrongConvex_def]
    have hn : ‖(EuclideanSpace.single 0 1 : Vec2)‖ = 1 := e₀Vec2_norm
    rw [hn]; linarith [Real.cos_le_one ((EuclideanSpace.single 0 1 : Vec2) 0)]
  nlinarith [norm_nonneg x]

/-- Genuinely nonconvex smooth witness `f(x) = ‖x‖ ^ 2 + 3 * (cos(x₀) - 1)` on `ℝ²`. -/
noncomputable def cosPerturbedNonconvex (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ‖x‖ ^ 2 + 3 * (Real.cos (x 0) - 1)

theorem cosPerturbedNonconvex_def (x : EuclideanSpace ℝ (Fin 2)) :
    cosPerturbedNonconvex x = ‖x‖ ^ 2 + 3 * (Real.cos (x 0) - 1) := by rfl

private lemma cosPerturbedNonconvex_eq_aux : cosPerturbedNonconvex = cosPerturbedAux 3 := by rfl

/-- Value of `cosPerturbedNonconvex` at the origin equals `0`. -/
@[simp] theorem cosPerturbedNonconvex_zero : cosPerturbedNonconvex 0 = 0 := by
  simp [cosPerturbedNonconvex_def]

/-- `cosPerturbedNonconvex` is not globally convex on `EuclideanSpace ℝ (Fin 2)`, as witnessed by
the strict midpoint violation at `0 = (1 / 2) • ((π / 2) e₀) + (1 / 2) • (-(π / 2) e₀)`. -/
theorem not_convexOn_cosPerturbedNonconvex : ¬ ConvexOn ℝ univ cosPerturbedNonconvex := by
  intro hconv; set y : Vec2 := (Real.pi / 2) • e₀Vec2
  have hmid : (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • (-y) = 0 := by module
  have hineq := hconv.2 (mem_univ y) (mem_univ (-y)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [hmid, cosPerturbedNonconvex_zero, smul_eq_mul, smul_eq_mul] at hineq
  have hy_norm : ‖y‖ = Real.pi / 2 := by
    rw [norm_smul, e₀Vec2_norm, mul_one, Real.norm_of_nonneg (by positivity)]
  have hy0 : y 0 = Real.pi / 2 := by simp [y, e₀Vec2]
  have hny0 : (-y) 0 = -(Real.pi / 2) := by simp [y, e₀Vec2]
  have hfy : cosPerturbedNonconvex y = (Real.pi / 2) ^ 2 - 3 := by
    rw [cosPerturbedNonconvex_def, hy_norm, hy0, Real.cos_pi_div_two]; ring
  have hfny : cosPerturbedNonconvex (-y) = (Real.pi / 2) ^ 2 - 3 := by
    rw [cosPerturbedNonconvex_def, norm_neg, hy_norm, hny0, Real.cos_neg, Real.cos_pi_div_two]
    ring
  rw [hfy, hfny] at hineq; nlinarith [Real.pi_lt_d2, Real.pi_pos]

/-- Indefinite Hessian witness at `0`: negative curvature `-1 < 0` along `e₀` and positive
curvature `2 > 0` along `e₁`. -/
theorem gradHessian_cosPerturbedNonconvex_zero_indefinite :
    ⟪EuclideanSpace.single 0 (1 : ℝ),
        gradHessian cosPerturbedNonconvex 0 (EuclideanSpace.single 0 (1 : ℝ))⟫_ℝ < 0 ∧
      0 < ⟪EuclideanSpace.single 1 (1 : ℝ),
        gradHessian cosPerturbedNonconvex 0 (EuclideanSpace.single 1 (1 : ℝ))⟫_ℝ := by
  rw [cosPerturbedNonconvex_eq_aux, gradHessian_cosPerturbedAux]; constructor
  · simp [proj₀Op, e₀Vec2, EuclideanSpace.inner_single_left]; norm_num
  · simp [proj₀Op, e₀Vec2, EuclideanSpace.inner_single_left]

/-- Uniform boundedness of the Hessian operator norms of `cosPerturbedNonconvex`. -/
theorem boundedHessian_cosPerturbedNonconvex : BoundedHessian cosPerturbedNonconvex := by
  rw [boundedHessian_iff, cosPerturbedNonconvex_eq_aux]; refine ⟨5, ?_⟩; rintro _ ⟨x, rfl⟩
  exact (norm_gradHessian_cosPerturbedAux_le 3 x).trans_eq (by norm_num)

private lemma norm_sq_sub_six_le_cosPerturbedNonconvex (x : Vec2) :
    ‖x‖ ^ 2 - 6 ≤ cosPerturbedNonconvex x := by
  rw [cosPerturbedNonconvex_def]; linarith [Real.neg_one_le_cos (x 0)]

/-- Standing `NonconvexAssumptions cosPerturbedNonconvex ν 6` hold for all `ν ∈ [0, 1]`. -/
theorem nonconvexAssumptions_cosPerturbedNonconvex {ν : ℝ} (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) :
    NonconvexAssumptions cosPerturbedNonconvex ν 6 := by
  have hC2 : ContDiff ℝ 2 cosPerturbedNonconvex := contDiff_cosPerturbedAux 3
  have hne_min : (minimizerSet cosPerturbedNonconvex).Nonempty := by
    have h0K : (0 : Vec2) ∈ Metric.closedBall (0 : Vec2) 3 :=
      Metric.mem_closedBall_self (by norm_num)
    obtain ⟨xStar, _, hxStar_min⟩ :=
      (isCompact_closedBall (0 : Vec2) 3).exists_isMinOn ⟨0, h0K⟩ hC2.continuous.continuousOn
    refine ⟨xStar, ?_⟩; rw [mem_minimizerSet_iff, isMinOn_iff]; intro x _
    by_cases hxK : x ∈ Metric.closedBall (0 : Vec2) 3
    · exact hxStar_min hxK
    · have hxStar_le0 : cosPerturbedNonconvex xStar ≤ 0 :=
        (hxStar_min h0K).trans_eq cosPerturbedNonconvex_zero
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at hxK
      have hsq9 : 9 < ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
      linarith [norm_sq_sub_six_le_cosPerturbedNonconvex x]
  exact ⟨hC2, ⟨-6, fun _ ⟨x, hx⟩ ↦ hx ▸ by
      linarith [norm_sq_sub_six_le_cosPerturbedNonconvex x, sq_nonneg ‖x‖]⟩,
    hne_min, by norm_num, hν0, hν1, fun x y ↦ by
      rw [cosPerturbedNonconvex_eq_aux]
      exact (holder_gradHessian_cosPerturbedAux 3 hν0 hν1 x y).trans_eq (by norm_num)⟩

end TwoDWitnesses

section EndToEndInstantiations

private lemma isTRParameters_standard_zero :
    IsTRParameters 0 (1 / 8) (1 / 4) (1 / 4) (1 / 2) 2 := by
  rw [isTRParameters_iff]; norm_num

private lemma isTRParameters_standard_one :
    IsTRParameters 1 (1 / 8) (1 / 4) (1 / 4) (1 / 2) 2 := by
  rw [isTRParameters_iff]; norm_num

private lemma isMinOn_univ_zero_cosPerturbedStrongConvex :
    IsMinOn cosPerturbedStrongConvex univ (0 : EuclideanSpace ℝ (Fin 2)) := by
  rw [← mem_minimizerSet_iff, minimizerSet_cosPerturbedStrongConvex]
  exact mem_singleton 0

/-- End-to-end instantiation of the basic inexact trust-region method (`BasicTR`) on the
non-quadratic strongly convex 2D objective `cosPerturbedStrongConvex` across all `ν ∈ [0, 1]`,
simultaneously realizing `O(ε^{-2})` nonconvex stationarity complexity, universal
`O(ε^{-1/(1+ν)})` convex suboptimality complexity, and global-to-local Q-superlinear / order
`1 + ν` convergence to the unique minimizer `0`. -/
theorem cosPerturbedStrongConvex_basicTR_end_to_end {ν : ℝ} (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) :
    ∃ (x s : ℕ → EuclideanSpace ℝ (Fin 2)) (Δ τ : ℕ → ℝ),
      x 0 = EuclideanSpace.single 0 1 ∧ Δ 0 = 1 ∧
      IsBasicTRTrajectory cosPerturbedStrongConvex (1 / 8) (1 / 4) (1 / 4) (1 / 2) 2 1 x s Δ τ ∧
      (∀ k : ℕ, gradient cosPerturbedStrongConvex (x k) ≠ 0 → 0 < τ k) ∧
      (∀ ε > 0,
        ‖gradient cosPerturbedStrongConvex (x (kTRNcvx cosPerturbedStrongConvex x ε))‖ ≤ ε) ∧
      (∃ C > 0, ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
        (kTRNcvx cosPerturbedStrongConvex x ε : ℝ) ≤ C * ε ^ (-2 : ℝ)) ∧
      (∀ ε > 0,
        cosPerturbedStrongConvex (x (kCvx cosPerturbedStrongConvex x ε)) -
          infValue cosPerturbedStrongConvex ≤ ε) ∧
      (∃ C > 0, ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
        (kCvx cosPerturbedStrongConvex x ε : ℝ) ≤ C * ε ^ (-constAlpha ν)) ∧
      Tendsto x atTop (𝓝 0) ∧
      ConvergesQSuperlinearlyTo x 0 ∧
      (0 < ν → ∃ C > 0, ∀ᶠ k in atTop, ‖x (k + 1)‖ ≤ C * ‖x k‖ ^ (1 + ν)) := by
  obtain ⟨x, s, Δ, τ, hx0, hΔ0, htraj, htau_all, hactive⟩ :=
    exists_inexact_basicTRTrajectory cosPerturbedStrongConvex (EuclideanSpace.single 0 1)
      zero_lt_one zero_lt_one isTRParameters_standard_zero
  have hncvx := nonconvexAssumptions_cosPerturbedStrongConvex hν0 hν1
  have hcvx : ConvexAssumptions cosPerturbedStrongConvex (x 0) ν 2 :=
    hx0 ▸ convexAssumptions_cosPerturbedStrongConvex hν0 hν1
  have hncvx_res := tr_nonconvex_complexity hncvx boundedHessian_cosPerturbedStrongConvex htraj
  obtain ⟨_, _, _, _, _, _, hncvx_bd⟩ := hncvx_res.1
  have hcvx_res := tr_convex_complexity hcvx htraj
  obtain ⟨_, hlim, _, _, _, _, _, _, hsuper, hord⟩ :=
    tr_fast_convergence_strong_convex hcvx zero_lt_one strongConvexOn_cosPerturbedStrongConvex
      htraj isMinOn_univ_zero_cosPerturbedStrongConvex
  have htau_ev : ∀ᶠ k in atTop, τ k ≤ ‖gradient cosPerturbedStrongConvex (x k)‖ ^ 2 :=
    Eventually.of_forall htau_all
  refine ⟨x, s, Δ, τ, hx0, hΔ0, htraj, fun k hg ↦ (hactive k hg).1,
    fun ε hε ↦ norm_gradient_kTRNcvx_le _ x (hncvx_bd ε hε).1,
    hncvx_res.2,
    fun ε hε ↦ functionGap_kCvx_le (hcvx_res.1 ε hε),
    hcvx_res.2, hlim, hsuper htau_ev, fun hν_pos ↦ ?_⟩
  obtain ⟨C, hC_pos, hev⟩ := hord hν_pos htau_ev
  exact ⟨C, hC_pos, hev.mono fun k hk ↦ by simpa only [sub_zero] using hk⟩

/-- End-to-end instantiation of the basic inexact trust-region method (`BasicTR`) on the genuinely
nonconvex 2D objective `cosPerturbedNonconvex` across all `ν ∈ [0, 1]` from any initial point
`x₀ : EuclideanSpace ℝ (Fin 2)`. -/
theorem cosPerturbedNonconvex_basicTR_end_to_end (x₀ : EuclideanSpace ℝ (Fin 2))
    {ν : ℝ} (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) :
    ∃ (x s : ℕ → EuclideanSpace ℝ (Fin 2)) (Δ τ : ℕ → ℝ),
      x 0 = x₀ ∧ Δ 0 = 1 ∧
      IsBasicTRTrajectory cosPerturbedNonconvex (1 / 8) (1 / 4) (1 / 4) (1 / 2) 2 1 x s Δ τ ∧
      (∀ k : ℕ, gradient cosPerturbedNonconvex (x k) ≠ 0 → 0 < τ k) ∧
      (∀ ε > 0,
        ‖gradient cosPerturbedNonconvex (x (kTRNcvx cosPerturbedNonconvex x ε))‖ ≤ ε) ∧
      (∃ C > 0, ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
        (kTRNcvx cosPerturbedNonconvex x ε : ℝ) ≤ C * ε ^ (-2 : ℝ)) := by
  obtain ⟨x, s, Δ, τ, hx0, hΔ0, htraj, _, hactive⟩ :=
    exists_inexact_basicTRTrajectory cosPerturbedNonconvex x₀ zero_lt_one zero_lt_one
      isTRParameters_standard_zero
  have hncvx := nonconvexAssumptions_cosPerturbedNonconvex hν0 hν1
  have hres := tr_nonconvex_complexity hncvx boundedHessian_cosPerturbedNonconvex htraj
  obtain ⟨_, _, _, _, _, _, hbd⟩ := hres.1
  exact ⟨x, s, Δ, τ, hx0, hΔ0, htraj, fun k hg ↦ (hactive k hg).1,
    fun ε hε ↦ norm_gradient_kTRNcvx_le _ x (hbd ε hε).1,
    hres.2⟩

/-- End-to-end instantiation of exact UniCAT on the non-quadratic strongly convex 2D objective
`cosPerturbedStrongConvex` across all `ν ∈ [0, 1]`, simultaneously realizing universal
`O(ε^{-(2+ν)/(1+ν)})` nonconvex stationarity complexity, universal `O(ε^{-1/(1+ν)})` convex
suboptimality complexity, and global-to-local exact-Newton Q-superlinear (`ν = 0`) and order
`1 + ν` (`0 < ν`) convergence to `0` on a single trajectory. -/
theorem cosPerturbedStrongConvex_uniCAT_end_to_end {ν : ℝ} (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) :
    ∃ (x s : ℕ → EuclideanSpace ℝ (Fin 2)) (Δ : ℕ → ℝ),
      x 0 = EuclideanSpace.single 0 1 ∧ Δ 0 = 1 ∧
      IsUniCATTrajectory cosPerturbedStrongConvex 1 (1 / 8) (1 / 4) (1 / 4) (1 / 2) 2 x s Δ ∧
      (∀ ε > 0,
        let k := kCATNcvx cosPerturbedStrongConvex x s ε
        ‖gradient cosPerturbedStrongConvex (x k)‖ ≤ ε ∨
          ‖gradient cosPerturbedStrongConvex (x k + s k)‖ ≤ ε) ∧
      (∃ C > 0, ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
        (kCATNcvx cosPerturbedStrongConvex x s ε : ℝ) ≤ C * ε ^ (-((2 + ν) / (1 + ν)))) ∧
      (∀ ε > 0,
        cosPerturbedStrongConvex (x (kCvx cosPerturbedStrongConvex x ε)) -
          infValue cosPerturbedStrongConvex ≤ ε) ∧
      (∃ C > 0, ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
        (kCvx cosPerturbedStrongConvex x ε : ℝ) ≤ C * ε ^ (-constAlpha ν)) ∧
      Tendsto x atTop (𝓝 0) ∧
      (∃ K₀ : ℕ, ∃ Δlow > 0, ∀ k ≥ K₀,
        Δlow ≤ Δ k ∧ (gradHessian cosPerturbedStrongConvex (x k)).IsInvertible ∧ ‖s k‖ < Δ k ∧
        s k = -(gradHessian cosPerturbedStrongConvex (x k)).inverse
          (gradient cosPerturbedStrongConvex (x k))) ∧
      (ν = 0 → ConvergesQSuperlinearlyTo x 0) ∧
      (0 < ν → ∃ C > 0, ∀ᶠ k in atTop, ‖x (k + 1)‖ ≤ C * ‖x k‖ ^ (1 + ν)) := by
  obtain ⟨x, s, Δ, hx0, hΔ0, htraj⟩ :=
    exists_uniCATTrajectory cosPerturbedStrongConvex (EuclideanSpace.single 0 1)
      zero_lt_one zero_lt_one isTRParameters_standard_one
  have hη₂_ncvx : (1 / 4 : ℝ) < 1 / (1 + 1) := by norm_num
  have hη₂_cvx : (1 / 4 : ℝ) < 1 / (1 + 1 / 2) := by norm_num
  have hncvx := nonconvexAssumptions_cosPerturbedStrongConvex hν0 hν1
  have hcvx : ConvexAssumptions cosPerturbedStrongConvex (x 0) ν 2 :=
    hx0 ▸ convexAssumptions_cosPerturbedStrongConvex hν0 hν1
  have hncvx_res := cat_nonconvex_complexity hncvx htraj hη₂_ncvx
  have hcvx_res := cat_convex_complexity hcvx htraj hη₂_cvx
  obtain ⟨_, hlim, K₀, Δlow, hΔlow_pos, _, hΔ_lb, hnewton, hsuper, hord⟩ :=
    cat_fast_convergence_strong_convex hcvx zero_lt_one strongConvexOn_cosPerturbedStrongConvex
      htraj hη₂_cvx isMinOn_univ_zero_cosPerturbedStrongConvex
  refine ⟨x, s, Δ, hx0, hΔ0, htraj,
    fun ε hε ↦ norm_gradient_le_at_kCATNcvx hncvx htraj hη₂_ncvx hε,
    hncvx_res.2.2,
    fun ε hε ↦ functionGap_kCvx_le (hcvx_res.1 ε hε),
    hcvx_res.2, hlim,
    ⟨K₀, Δlow, hΔlow_pos, fun k hk ↦ ⟨hΔ_lb k hk, (hnewton k hk).1, (hnewton k hk).2.1,
      (hnewton k hk).2.2⟩⟩,
    hsuper, fun hν_pos ↦ ?_⟩
  obtain ⟨C, hC_pos, hev⟩ := hord hν_pos
  exact ⟨C, hC_pos, hev.mono fun k hk ↦ by simpa only [sub_zero] using hk⟩

/-- End-to-end instantiation of exact UniCAT on the genuinely nonconvex 2D objective
`cosPerturbedNonconvex` across all `ν ∈ [0, 1]` from any initial point
`x₀ : EuclideanSpace ℝ (Fin 2)`. -/
theorem cosPerturbedNonconvex_uniCAT_end_to_end (x₀ : EuclideanSpace ℝ (Fin 2))
    {ν : ℝ} (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) :
    ∃ (x s : ℕ → EuclideanSpace ℝ (Fin 2)) (Δ : ℕ → ℝ),
      x 0 = x₀ ∧ Δ 0 = 1 ∧
      IsUniCATTrajectory cosPerturbedNonconvex 1 (1 / 8) (1 / 4) (1 / 4) (1 / 2) 2 x s Δ ∧
      (∀ ε > 0,
        let k := kCATNcvx cosPerturbedNonconvex x s ε
        ‖gradient cosPerturbedNonconvex (x k)‖ ≤ ε ∨
          ‖gradient cosPerturbedNonconvex (x k + s k)‖ ≤ ε) ∧
      (∃ C > 0, ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
        (kCATNcvx cosPerturbedNonconvex x s ε : ℝ) ≤ C * ε ^ (-((2 + ν) / (1 + ν)))) := by
  obtain ⟨x, s, Δ, hx0, hΔ0, htraj⟩ :=
    exists_uniCATTrajectory cosPerturbedNonconvex x₀ zero_lt_one zero_lt_one
      isTRParameters_standard_one
  have hη₂_ncvx : (1 / 4 : ℝ) < 1 / (1 + 1) := by norm_num
  have hncvx := nonconvexAssumptions_cosPerturbedNonconvex hν0 hν1
  have hres := cat_nonconvex_complexity hncvx htraj hη₂_ncvx
  exact ⟨x, s, Δ, hx0, hΔ0, htraj,
    fun ε hε ↦ norm_gradient_le_at_kCATNcvx hncvx htraj hη₂_ncvx hε,
    hres.2.2⟩

end EndToEndInstantiations

end Papers.arxiv_2607_19647
