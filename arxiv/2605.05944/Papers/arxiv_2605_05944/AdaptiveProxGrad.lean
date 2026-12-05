module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zimeng Wang, Alp Yurtsever, "Universal
   Adaptive Proximal Gradient Methods via Gradient Mapping Accumulation", arXiv:2605.05944 (v1),
   https://arxiv.org/abs/2605.05944v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticApproximation.MartingaleDifference
public import Papers.arxiv_2605_05944.ProximalRegularity

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Tactic.Positivity

/-!
# Adaptive Proximal Gradient Algorithm and Stochastic Noise Model

This module formalizes the adaptive proximal gradient method of Wang and Yurtsever
(`arXiv:2605.05944v1`) on canonical Hilbert-space proximal carriers (`TauCeti.proxGradStep`,
`TauCeti.gradMapping`), together with cumulative gradient-mapping norm identities, proximal argmin
equivalences, bounded-domain increment bounds, stochastic adaptedness, `L²` inner-product
integrability, and mini-batch variance reduction under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_05944.adaProxIter`, `Papers.arxiv_2605_05944.adaProxScale`,
  `Papers.arxiv_2605_05944.adaProxStepSize`, `Papers.arxiv_2605_05944.adaProxModelGradMap`,
  `Papers.arxiv_2605_05944.adaProxFullGradMap`, `Papers.arxiv_2605_05944.adaProxAvgIter`:
  adaptive proximal gradient iterates, denominator scales `S_k`, step sizes `η_k = η / S_k`,
  stochastic and full gradient mappings, and ergodic averages.
* `Papers.arxiv_2605_05944.adaProxScale_sq_eq_add_sum`,
  `Papers.arxiv_2605_05944.isMinOn_iff_eq_adaProxIter_succ`,
  `Papers.arxiv_2605_05944.seq_bounded_of_dom_subset_closedBall`: cumulative squared
  gradient-mapping identity, proximal subproblem optimality, and bounded-domain sufficient
  condition.
* `Papers.arxiv_2605_05944.stronglyAdapted_adaProx_of_seq`,
  `Papers.arxiv_2605_05944.stronglyAdapted_adaProxFullGradMap`,
  `Papers.arxiv_2605_05944.minibatch_noise_variance_le`,
  `Papers.arxiv_2605_05944.minibatch_noise_variance_le_of_subfiltration`: filtration adaptedness
  and mini-batch variance bound `σ² / b_k`.

## Source correspondence

Read against `main.tex` (`arXiv:2605.05944v1`):

* `\label{def:Gt}`,
  `\label{Alg:adaprox}` (`main.tex:346-388`): `adaProxIter`, `adaProxScale`, `adaProxStepSize`,
  `adaProxModelGradMap`, `adaProxFullGradMap`, `adaProxAvgIter`, `adaProxScale_sq_eq_add_sum`,
  `isMinOn_iff_eq_adaProxIter_succ`.
* `\label{ass:seq-bd}` bounded-domain sufficient condition (`main.tex:390-393`):
  `seq_bounded_of_dom_subset_closedBall`.
* `\label{ass:bd-stoch}` and `\label{eq:var-bd}` (`main.tex:520-538`):
  `minibatch_noise_variance_le`, `minibatch_noise_variance_le_of_subfiltration`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set Topology TauCeti
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2605_05944

/-! ### Adaptive Proximal Gradient Method -/

section AdaptiveProximalGradient

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private def adaProxRec (stepGrad : ℕ → H → H) (h : H → EReal) (γ η : ℝ) (x₀ : H) :
    ℕ → H × ℝ
  | 0 => (x₀, γ)
  | k + 1 =>
    let p := adaProxRec stepGrad h γ η x₀ k
    let τ : ℝ≥0 := Real.toNNReal (η / p.2)
    let xNext := proxGradStep (fun _ ↦ stepGrad k p.1) h τ p.1
    let sNext := p.2 * Real.sqrt (1 + ‖xNext - p.1‖ ^ 2 / η ^ 2)
    (xNext, sNext)

/-- Iterate sequence `x_k` of the adaptive proximal gradient method driven by step-gradient map
`stepGrad`, regularizer `h`, hyperparameters `γ, η`, and initial point `x₀`. -/
def adaProxIter (stepGrad : ℕ → H → H) (h : H → EReal) (γ η : ℝ) (x₀ : H) (k : ℕ) : H :=
  (adaProxRec stepGrad h γ η x₀ k).1

/-- Denominator scale sequence `S_k` of the adaptive proximal gradient method. -/
def adaProxScale (stepGrad : ℕ → H → H) (h : H → EReal) (γ η : ℝ) (x₀ : H) (k : ℕ) : ℝ :=
  (adaProxRec stepGrad h γ η x₀ k).2

/-- Adaptive step size `η_k = Real.toNNReal (η / S_k)` at step `k`. -/
def adaProxStepSize (stepGrad : ℕ → H → H) (h : H → EReal) (γ η : ℝ) (x₀ : H) (k : ℕ) : ℝ≥0 :=
  Real.toNNReal (η / adaProxScale stepGrad h γ η x₀ k)

/-- Step-gradient mapping `G̃_k = gradMapping (fun _ ↦ g_k) h η_k x_k` evaluated along the
adaptive proximal gradient trajectory. -/
def adaProxModelGradMap (stepGrad : ℕ → H → H) (h : H → EReal) (γ η : ℝ) (x₀ : H) (k : ℕ) : H :=
  gradMapping (fun _ ↦ stepGrad k (adaProxIter stepGrad h γ η x₀ k)) h
    (adaProxStepSize stepGrad h γ η x₀ k) (adaProxIter stepGrad h γ η x₀ k)

/-- Exact objective gradient mapping `G_k = gradMapping gradF h η_k x_k` evaluated at `x_k` with
adaptive step size `η_k`. -/
def adaProxFullGradMap (gradF : H → H) (stepGrad : ℕ → H → H) (h : H → EReal) (γ η : ℝ)
    (x₀ : H) (k : ℕ) : H :=
  gradMapping gradF h (adaProxStepSize stepGrad h γ η x₀ k) (adaProxIter stepGrad h γ η x₀ k)

/-- Ergodic average `x̄_t = t⁻¹ • ∑_{k=0}^{t-1} x_{k+1}` of the adaptive proximal gradient
iterates. -/
def adaProxAvgIter (stepGrad : ℕ → H → H) (h : H → EReal) (γ η : ℝ) (x₀ : H) (t : ℕ) : H :=
  (t : ℝ)⁻¹ • ∑ k ∈ range t, adaProxIter stepGrad h γ η x₀ (k + 1)

@[simp]
theorem adaProxIter_zero (stepGrad : ℕ → H → H) (h : H → EReal) (γ η : ℝ) (x₀ : H) :
    adaProxIter stepGrad h γ η x₀ 0 = x₀ := by rfl

@[simp]
theorem adaProxScale_zero (stepGrad : ℕ → H → H) (h : H → EReal) (γ η : ℝ) (x₀ : H) :
    adaProxScale stepGrad h γ η x₀ 0 = γ := by rfl

theorem adaProxStepSize_apply (stepGrad : ℕ → H → H) (h : H → EReal) (γ η : ℝ) (x₀ : H)
    (k : ℕ) :
    adaProxStepSize stepGrad h γ η x₀ k =
      Real.toNNReal (η / adaProxScale stepGrad h γ η x₀ k) := by rfl

theorem adaProxIter_succ (stepGrad : ℕ → H → H) (h : H → EReal) (γ η : ℝ) (x₀ : H) (k : ℕ) :
    adaProxIter stepGrad h γ η x₀ (k + 1) =
      proxGradStep (fun _ ↦ stepGrad k (adaProxIter stepGrad h γ η x₀ k)) h
        (adaProxStepSize stepGrad h γ η x₀ k) (adaProxIter stepGrad h γ η x₀ k) := by rfl

theorem adaProxScale_succ (stepGrad : ℕ → H → H) (h : H → EReal) (γ η : ℝ) (x₀ : H) (k : ℕ) :
    adaProxScale stepGrad h γ η x₀ (k + 1) =
      adaProxScale stepGrad h γ η x₀ k *
        Real.sqrt (1 + ‖adaProxIter stepGrad h γ η x₀ (k + 1) -
          adaProxIter stepGrad h γ η x₀ k‖ ^ 2 / η ^ 2) := by rfl

theorem adaProxModelGradMap_apply (stepGrad : ℕ → H → H) (h : H → EReal) (γ η : ℝ) (x₀ : H)
    (k : ℕ) :
    adaProxModelGradMap stepGrad h γ η x₀ k =
      gradMapping (fun _ ↦ stepGrad k (adaProxIter stepGrad h γ η x₀ k)) h
        (adaProxStepSize stepGrad h γ η x₀ k) (adaProxIter stepGrad h γ η x₀ k) := by rfl

theorem adaProxFullGradMap_apply (gradF : H → H) (stepGrad : ℕ → H → H) (h : H → EReal)
    (γ η : ℝ) (x₀ : H) (k : ℕ) :
    adaProxFullGradMap gradF stepGrad h γ η x₀ k =
      gradMapping gradF h (adaProxStepSize stepGrad h γ η x₀ k)
        (adaProxIter stepGrad h γ η x₀ k) := by rfl

theorem adaProxAvgIter_apply (stepGrad : ℕ → H → H) (h : H → EReal) (γ η : ℝ) (x₀ : H)
    (t : ℕ) :
    adaProxAvgIter stepGrad h γ η x₀ t =
      (t : ℝ)⁻¹ • ∑ k ∈ range t, adaProxIter stepGrad h γ η x₀ (k + 1) := by rfl

/-- Under full-gradient updates `stepGrad = fun _ ↦ gradF`, the exact gradient mapping and the
model gradient mapping coincide at every step. -/
@[simp]
theorem adaProxFullGradMap_eq_modelGradMap (gradF : H → H) (h : H → EReal) (γ η : ℝ) (x₀ : H)
    (k : ℕ) :
    adaProxFullGradMap gradF (fun _ ↦ gradF) h γ η x₀ k =
      adaProxModelGradMap (fun _ ↦ gradF) h γ η x₀ k := by
  rw [adaProxFullGradMap_apply, adaProxModelGradMap_apply]
  set τ := adaProxStepSize (fun _ ↦ gradF) h γ η x₀ k
  set xk := adaProxIter (fun _ ↦ gradF) h γ η x₀ k
  rw [gradMapping_def, gradMapping_def, proxGradStep_def, proxGradStep_def]

/-- Positivity of the denominator scales `S_k` for `γ > 0`. -/
theorem adaProxScale_pos (stepGrad : ℕ → H → H) (h : H → EReal) {γ : ℝ} (hγ : 0 < γ) (η : ℝ)
    (x₀ : H) (k : ℕ) :
    0 < adaProxScale stepGrad h γ η x₀ k := by
  induction k with
  | zero => simpa using hγ
  | succ k ih =>
    rw [adaProxScale_succ]
    have hrad : 0 < 1 + ‖adaProxIter stepGrad h γ η x₀ (k + 1) -
        adaProxIter stepGrad h γ η x₀ k‖ ^ 2 / η ^ 2 :=
      add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (sq_nonneg _) (sq_nonneg _))
    exact mul_pos ih (Real.sqrt_pos.2 hrad)

/-- One-step monotonicity `S_k ≤ S_{k+1}` for `γ > 0`. -/
theorem adaProxScale_le_succ (stepGrad : ℕ → H → H) (h : H → EReal) {γ : ℝ} (hγ : 0 < γ) (η : ℝ)
    (x₀ : H) (k : ℕ) :
    adaProxScale stepGrad h γ η x₀ k ≤ adaProxScale stepGrad h γ η x₀ (k + 1) := by
  rw [adaProxScale_succ]
  have hpos := (adaProxScale_pos stepGrad h hγ η x₀ k).le
  have hge1 : 1 ≤ Real.sqrt (1 + ‖adaProxIter stepGrad h γ η x₀ (k + 1) -
      adaProxIter stepGrad h γ η x₀ k‖ ^ 2 / η ^ 2) := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (1 + ‖adaProxIter stepGrad h γ η x₀ (k + 1) -
            adaProxIter stepGrad h γ η x₀ k‖ ^ 2 / η ^ 2) :=
          Real.sqrt_le_sqrt (le_add_of_nonneg_right (div_nonneg (sq_nonneg _) (sq_nonneg _)))
  exact le_mul_of_one_le_right hpos hge1

/-- Monotonicity of `k ↦ S_k` for `γ > 0`. -/
theorem adaProxScale_mono (stepGrad : ℕ → H → H) (h : H → EReal) {γ : ℝ} (hγ : 0 < γ) (η : ℝ)
    (x₀ : H) :
    Monotone (adaProxScale stepGrad h γ η x₀) :=
  monotone_nat_of_le_succ (adaProxScale_le_succ stepGrad h hγ η x₀)

/-- Uniform lower bound `γ ≤ S_k` for `γ > 0`. -/
theorem le_adaProxScale (stepGrad : ℕ → H → H) (h : H → EReal) {γ : ℝ} (hγ : 0 < γ) (η : ℝ)
    (x₀ : H) (k : ℕ) :
    γ ≤ adaProxScale stepGrad h γ η x₀ k := by
  simpa using adaProxScale_mono stepGrad h hγ η x₀ (Nat.zero_le k)

/-- Positivity of the adaptive step size `η_k = η / S_k` for `γ, η > 0`. -/
theorem adaProxStepSize_pos (stepGrad : ℕ → H → H) (h : H → EReal) {γ η : ℝ}
    (hγ : 0 < γ) (hη : 0 < η) (x₀ : H) (k : ℕ) :
    0 < adaProxStepSize stepGrad h γ η x₀ k :=
  Real.toNNReal_pos.2 (div_pos hη (adaProxScale_pos stepGrad h hγ η x₀ k))

/-- Real coercion `(adaProxStepSize ... k : ℝ) = η / S_k` when `γ > 0` and `η ≥ 0`. -/
theorem coe_adaProxStepSize (stepGrad : ℕ → H → H) (h : H → EReal) {γ η : ℝ}
    (hγ : 0 < γ) (hη : 0 ≤ η) (x₀ : H) (k : ℕ) :
    (adaProxStepSize stepGrad h γ η x₀ k : ℝ) = η / adaProxScale stepGrad h γ η x₀ k :=
  Real.coe_toNNReal _ (div_nonneg hη (adaProxScale_pos stepGrad h hγ η x₀ k).le)

/-- Argmin characterization of the adaptive proximal gradient update: `z = x_{k+1}` if and only if
`z` minimizes `w ↦ ⟪g_k, w⟫ + (S_k / (2 * η)) * ‖w - x_k‖^2 + h w`. -/
theorem isMinOn_iff_eq_adaProxIter_succ [CompleteSpace H] {stepGrad : ℕ → H → H} {h : H → EReal}
    (hh : IsProper h) (hlsc : LowerSemicontinuous h)
    (hconv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    {γ η : ℝ} (hγ : 0 < γ) (hη : 0 < η) (x₀ : H) (k : ℕ) (z : H) :
    let xk := adaProxIter stepGrad h γ η x₀ k
    let Sk := adaProxScale stepGrad h γ η x₀ k
    IsMinOn (fun w : H ↦
        ((⟪stepGrad k xk, w⟫ + Sk / (2 * η) * ‖w - xk‖ ^ 2 : ℝ) : EReal) + h w) univ z ↔
      z = adaProxIter stepGrad h γ η x₀ (k + 1) := by
  intro xk Sk
  have hτ : 0 < adaProxStepSize stepGrad h γ η x₀ k :=
    adaProxStepSize_pos stepGrad h hγ hη x₀ k
  have hSk : 0 < Sk := adaProxScale_pos stepGrad h hγ η x₀ k
  have hcoe : (adaProxStepSize stepGrad h γ η x₀ k : ℝ) = η / Sk :=
    coe_adaProxStepSize stepGrad h hγ hη.le x₀ k
  have hfn : (fun w : H ↦
      ((⟪stepGrad k xk, w⟫ + Sk / (2 * η) * ‖w - xk‖ ^ 2 : ℝ) : EReal) + h w) =
      (fun w : H ↦ ((⟪stepGrad k xk, w⟫ +
        ‖w - xk‖ ^ 2 / (2 * (adaProxStepSize stepGrad h γ η x₀ k : ℝ)) : ℝ) : EReal) + h w) := by
    ext w; congr 2
    rw [hcoe]; field_simp [hη.ne', hSk.ne']
  rw [hfn, adaProxIter_succ]
  exact isMinOn_model_iff_eq_proxGradStep hh hlsc hconv hτ (stepGrad k xk) xk z

/-- Step-difference relation `x_k - x_{k+1} = (η / S_k) • G̃_k`. -/
theorem adaProxIter_sub_succ (stepGrad : ℕ → H → H) (h : H → EReal) {γ η : ℝ}
    (hγ : 0 < γ) (hη : 0 < η) (x₀ : H) (k : ℕ) :
    adaProxIter stepGrad h γ η x₀ k - adaProxIter stepGrad h γ η x₀ (k + 1) =
      (η / adaProxScale stepGrad h γ η x₀ k) • adaProxModelGradMap stepGrad h γ η x₀ k := by
  have hτ : 0 < adaProxStepSize stepGrad h γ η x₀ k :=
    adaProxStepSize_pos stepGrad h hγ hη x₀ k
  have hcoe := coe_adaProxStepSize stepGrad h hγ hη.le x₀ k
  rw [adaProxModelGradMap_apply, gradMapping_of_pos _ h hτ, ← adaProxIter_succ, hcoe, smul_smul]
  have hpos : η / adaProxScale stepGrad h γ η x₀ k ≠ 0 :=
    (div_pos hη (adaProxScale_pos stepGrad h hγ η x₀ k)).ne'
  rw [mul_inv_cancel₀ hpos, one_smul]

/-- Norm relation `‖x_{k+1} - x_k‖ = (η / S_k) * ‖G̃_k‖`. -/
theorem norm_adaProxIter_succ_sub (stepGrad : ℕ → H → H) (h : H → EReal) {γ η : ℝ}
    (hγ : 0 < γ) (hη : 0 < η) (x₀ : H) (k : ℕ) :
    ‖adaProxIter stepGrad h γ η x₀ (k + 1) - adaProxIter stepGrad h γ η x₀ k‖ =
      (η / adaProxScale stepGrad h γ η x₀ k) * ‖adaProxModelGradMap stepGrad h γ η x₀ k‖ := by
  rw [norm_sub_rev, adaProxIter_sub_succ stepGrad h hγ hη x₀ k, norm_smul, Real.norm_eq_abs,
    abs_of_pos (div_pos hη (adaProxScale_pos stepGrad h hγ η x₀ k))]

/-- One-step squared scale recursion `S_{k+1}^2 = S_k^2 + ‖G̃_k‖^2`. -/
theorem adaProxScale_succ_sq (stepGrad : ℕ → H → H) (h : H → EReal) {γ η : ℝ}
    (hγ : 0 < γ) (hη : 0 < η) (x₀ : H) (k : ℕ) :
    (adaProxScale stepGrad h γ η x₀ (k + 1)) ^ 2 =
      (adaProxScale stepGrad h γ η x₀ k) ^ 2 + ‖adaProxModelGradMap stepGrad h γ η x₀ k‖ ^ 2 := by
  rw [adaProxScale_succ, mul_pow, Real.sq_sqrt (by positivity),
    norm_adaProxIter_succ_sub stepGrad h hγ hη x₀ k]
  have hSk : adaProxScale stepGrad h γ η x₀ k ≠ 0 :=
    (adaProxScale_pos stepGrad h hγ η x₀ k).ne'
  field_simp [hη.ne', hSk]

/-- Cumulative gradient-mapping norm identity `S_k^2 = γ^2 + ∑_{j=0}^{k-1} ‖G̃_j‖^2`. -/
theorem adaProxScale_sq_eq_add_sum (stepGrad : ℕ → H → H) (h : H → EReal) {γ η : ℝ}
    (hγ : 0 < γ) (hη : 0 < η) (x₀ : H) (k : ℕ) :
    (adaProxScale stepGrad h γ η x₀ k) ^ 2 =
      γ ^ 2 + ∑ j ∈ range k, ‖adaProxModelGradMap stepGrad h γ η x₀ j‖ ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [adaProxScale_succ_sq stepGrad h hγ hη x₀ k, ih, sum_range_succ, add_assoc]

/-- Square-root formula `S_k = √(γ^2 + ∑_{j=0}^{k-1} ‖G̃_j‖^2)`. -/
theorem adaProxScale_eq_sqrt (stepGrad : ℕ → H → H) (h : H → EReal) {γ η : ℝ}
    (hγ : 0 < γ) (hη : 0 < η) (x₀ : H) (k : ℕ) :
    adaProxScale stepGrad h γ η x₀ k =
      Real.sqrt (γ ^ 2 + ∑ j ∈ range k, ‖adaProxModelGradMap stepGrad h γ η x₀ j‖ ^ 2) := by
  rw [← adaProxScale_sq_eq_add_sum stepGrad h hγ hη x₀ k,
    Real.sqrt_sq (adaProxScale_pos stepGrad h hγ η x₀ k).le]

/-- Every adaptive proximal gradient iterate lies in the effective domain `{x | h x ≠ ⊤}` when
`h x₀ ≠ ⊤`. -/
theorem apply_adaProxIter_ne_top [CompleteSpace H] {stepGrad : ℕ → H → H} {h : H → EReal}
    (hh : IsProper h) (hlsc : LowerSemicontinuous h)
    (hconv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    {γ η : ℝ} (hγ : 0 < γ) (hη : 0 < η) {x₀ : H} (hx₀ : h x₀ ≠ ⊤) (k : ℕ) :
    h (adaProxIter stepGrad h γ η x₀ k) ≠ ⊤ := by
  cases k with
  | zero => simpa using hx₀
  | succ k =>
    rw [adaProxIter_succ]
    exact apply_proxGradStep_ne_top _ hh hlsc hconv
      (adaProxStepSize_pos stepGrad h hγ hη x₀ k) _

/-- Under convexity of `f` and `h`, the ergodic average `x̄_t` lies in `dom h` and satisfies
`F(x̄_t) ≤ t⁻¹ * ∑_{k=0}^{t-1} F(x_{k+1})`. -/
theorem compositeObj_adaProxAvgIter_le [CompleteSpace H] {f : H → ℝ} {stepGrad : ℕ → H → H}
    {h : H → EReal} (hh : IsProper h) (hlsc : LowerSemicontinuous h)
    (hf_conv : ConvexOn ℝ univ f) (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    {γ η : ℝ} (hγ : 0 < γ) (hη : 0 < η) {x₀ : H} {t : ℕ} (ht : 1 ≤ t) :
    h (adaProxAvgIter stepGrad h γ η x₀ t) ≠ ⊤ ∧
    compositeObj f h (adaProxAvgIter stepGrad h γ η x₀ t) ≤
      (t : ℝ)⁻¹ * ∑ k ∈ range t, compositeObj f h (adaProxIter stepGrad h γ η x₀ (k + 1)) := by
  rw [adaProxAvgIter_apply]
  refine compositeObj_avg_le hh hf_conv hh_conv ht fun k _ ↦ ?_
  rw [adaProxIter_succ]
  exact apply_proxGradStep_ne_top _ hh hlsc hh_conv
    (adaProxStepSize_pos stepGrad h hγ hη x₀ k) _

/-- Under bounded step increments `‖x_{k+1} - x_k‖ ≤ D`, the squared gradient mapping satisfies
`‖G̃_k‖^2 ≤ (D^2 / η^2) * S_k^2`. -/
theorem norm_adaProxModelGradMap_sq_le {stepGrad : ℕ → H → H} {h : H → EReal}
    {γ η D : ℝ} (hγ : 0 < γ) (hη : 0 < η) {x₀ : H} {k : ℕ}
    (hbd : ‖adaProxIter stepGrad h γ η x₀ (k + 1) - adaProxIter stepGrad h γ η x₀ k‖ ≤ D) :
    ‖adaProxModelGradMap stepGrad h γ η x₀ k‖ ^ 2 ≤
      (D ^ 2 / η ^ 2) * (adaProxScale stepGrad h γ η x₀ k) ^ 2 := by
  have hSk : 0 < adaProxScale stepGrad h γ η x₀ k := adaProxScale_pos stepGrad h hγ η x₀ k
  have hnorm := norm_adaProxIter_succ_sub stepGrad h hγ hη x₀ k
  have hle : (η / adaProxScale stepGrad h γ η x₀ k) *
      ‖adaProxModelGradMap stepGrad h γ η x₀ k‖ ≤ D := hnorm ▸ hbd
  have hmul : η * ‖adaProxModelGradMap stepGrad h γ η x₀ k‖ ≤
      D * adaProxScale stepGrad h γ η x₀ k := by
    have := mul_le_mul_of_nonneg_right hle hSk.le
    rwa [div_mul_eq_mul_div, div_mul_cancel₀ _ hSk.ne'] at this
  have hsq : (η * ‖adaProxModelGradMap stepGrad h γ η x₀ k‖) ^ 2 ≤
      (D * adaProxScale stepGrad h γ η x₀ k) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hmul 2
  calc ‖adaProxModelGradMap stepGrad h γ η x₀ k‖ ^ 2
      = (η * ‖adaProxModelGradMap stepGrad h γ η x₀ k‖) ^ 2 / η ^ 2 := by
        field_simp [hη.ne']
    _ ≤ (D * adaProxScale stepGrad h γ η x₀ k) ^ 2 / η ^ 2 :=
        div_le_div_of_nonneg_right hsq (by positivity)
    _ = (D ^ 2 / η ^ 2) * (adaProxScale stepGrad h γ η x₀ k) ^ 2 := by ring

/-- Geometric upper bound `S_k ≤ γ * (√(1 + D^2 / η^2))^k` under `‖x_{j+1} - x_j‖ ≤ D`. -/
theorem adaProxScale_le_geom {stepGrad : ℕ → H → H} {h : H → EReal}
    {γ η D : ℝ} (hγ : 0 < γ) (hη : 0 < η) {x₀ : H} (k : ℕ)
    (hbd : ∀ j < k,
      ‖adaProxIter stepGrad h γ η x₀ (j + 1) - adaProxIter stepGrad h γ η x₀ j‖ ≤ D) :
    adaProxScale stepGrad h γ η x₀ k ≤ γ * (Real.sqrt (1 + D ^ 2 / η ^ 2)) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [adaProxScale_succ, pow_succ _ k, ← mul_assoc]
    refine mul_le_mul (ih fun j hj ↦ hbd j (Nat.lt_succ_of_lt hj)) ?_ (Real.sqrt_nonneg _)
      (by positivity)
    apply Real.sqrt_le_sqrt
    gcongr
    exact hbd k (Nat.lt_succ_self k)

omit [InnerProductSpace ℝ H] in
/-- Bounded effective domain `dom h ⊆ closedBall c R` automatically implies bounded iterate
increments `‖u - v‖ ≤ 2 * R` and distance to `xStar ∈ dom h` at most `2 * R`. -/
theorem seq_bounded_of_dom_subset_closedBall {h : H → EReal} {c : H} {R : ℝ}
    (hdom : ∀ x : H, h x ≠ ⊤ → x ∈ Metric.closedBall c R)
    {u v : H} (hu : h u ≠ ⊤) (hv : h v ≠ ⊤) :
    ‖u - v‖ ≤ 2 * R := by
  have hu' : ‖u - c‖ ≤ R := by simpa [Metric.mem_closedBall, dist_eq_norm] using hdom u hu
  have hv' : ‖v - c‖ ≤ R := by simpa [Metric.mem_closedBall, dist_eq_norm] using hdom v hv
  calc ‖u - v‖ = ‖(u - c) - (v - c)‖ := by abel_nf
    _ ≤ ‖u - c‖ + ‖v - c‖ := norm_sub_le _ _
    _ ≤ 2 * R := by linarith

end AdaptiveProximalGradient

/-! ### Stochastic Adaptedness and Mini-Batch Variance Reduction -/

section StochasticProperties

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Cauchy–Schwarz `L¹` integrability of `ω ↦ ⟪X ω, Y ω⟫` for `X, Y ∈ L²(μ)`. -/
theorem integrable_inner_of_memLp_two {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {X Y : Ω → H} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    Integrable (fun ω ↦ ⟪X ω, Y ω⟫) μ :=
  memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 hX hY)

/-- Adaptedness of `x_k`, `S_k`, and `G̃_k` for the adaptive proximal gradient method driven by
any stochastic step-gradient sequence `g : ℕ → Ω → H` with `g k` strongly
`ℱ (k + 1)`-measurable. -/
theorem stronglyAdapted_adaProx_of_seq [CompleteSpace H] {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) {g : ℕ → Ω → H}
    (hg : ∀ k, StronglyMeasurable[ℱ (k + 1)] (g k))
    {h : H → EReal} (hh : IsProper h) (hlsc : LowerSemicontinuous h)
    (hconv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    {γ η : ℝ} (hγ : 0 < γ) (hη : 0 < η) (x₀ : H) :
    StronglyAdapted ℱ (fun k ω ↦ adaProxIter (fun j _ ↦ g j ω) h γ η x₀ k) ∧
    StronglyAdapted ℱ (fun k ω ↦ adaProxScale (fun j _ ↦ g j ω) h γ η x₀ k) ∧
    (∀ k, StronglyMeasurable[ℱ (k + 1)]
      (fun ω ↦ adaProxModelGradMap (fun j _ ↦ g j ω) h γ η x₀ k)) := by
  have hxS : ∀ k,
      StronglyMeasurable[ℱ k] (fun ω ↦ adaProxIter (fun j _ ↦ g j ω) h γ η x₀ k) ∧
      StronglyMeasurable[ℱ k] (fun ω ↦ adaProxScale (fun j _ ↦ g j ω) h γ η x₀ k) := by
    intro k
    induction k with
    | zero => exact ⟨stronglyMeasurable_const, stronglyMeasurable_const⟩
    | succ k ih =>
      rcases ih with ⟨hxk, hSk⟩
      have hxk' := hxk.mono (ℱ.mono (Nat.le_succ k))
      have hSk' := hSk.mono (ℱ.mono (Nat.le_succ k))
      have hτ_sm : StronglyMeasurable[ℱ (k + 1)]
          (fun ω ↦ adaProxStepSize (fun j _ ↦ g j ω) h γ η x₀ k) :=
        continuous_real_toNNReal.comp_stronglyMeasurable (stronglyMeasurable_const.div hSk')
      have hz_sm : StronglyMeasurable[ℱ (k + 1)]
          (fun ω ↦ adaProxIter (fun j _ ↦ g j ω) h γ η x₀ k -
            (adaProxStepSize (fun j _ ↦ g j ω) h γ η x₀ k : ℝ) • g k ω) :=
        hxk'.sub ((NNReal.continuous_coe.comp_stronglyMeasurable hτ_sm).smul (hg k))
      have hxNext : StronglyMeasurable[ℱ (k + 1)]
          (fun ω ↦ adaProxIter (fun j _ ↦ g j ω) h γ η x₀ (k + 1)) := by
        have hsm := stronglyMeasurable_proximalMap_comp hh hlsc hconv hτ_sm
          (fun ω ↦ adaProxStepSize_pos (fun j _ ↦ g j ω) h hγ hη x₀ k) hz_sm
        rw [show (fun ω ↦ adaProxIter (fun j _ ↦ g j ω) h γ η x₀ (k + 1)) =
            (fun ω ↦ proximalMap h (adaProxStepSize (fun j _ ↦ g j ω) h γ η x₀ k)
              (adaProxIter (fun j _ ↦ g j ω) h γ η x₀ k -
                (adaProxStepSize (fun j _ ↦ g j ω) h γ η x₀ k : ℝ) • g k ω)) by
          ext ω; rw [adaProxIter_succ, proxGradStep_def]]
        exact hsm
      have hsNext : StronglyMeasurable[ℱ (k + 1)]
          (fun ω ↦ adaProxScale (fun j _ ↦ g j ω) h γ η x₀ (k + 1)) := by
        have hnorm_sq : StronglyMeasurable[ℱ (k + 1)]
            ((fun _ : Ω ↦ (1 : ℝ)) +
              ((fun ω ↦ ‖(hxNext.sub hxk' |> fun _ ↦
                  adaProxIter (fun j _ ↦ g j ω) h γ η x₀ (k + 1) -
                    adaProxIter (fun j _ ↦ g j ω) h γ η x₀ k)‖ ^ 2) /
                fun _ : Ω ↦ η ^ 2)) :=
          stronglyMeasurable_const.add (((hxNext.sub hxk').norm.pow 2).div stronglyMeasurable_const)
        have hmul := hSk'.mul (Real.continuous_sqrt.comp_stronglyMeasurable hnorm_sq)
        rw [show (fun ω ↦ adaProxScale (fun j _ ↦ g j ω) h γ η x₀ (k + 1)) =
            ((fun ω ↦ adaProxScale (fun j _ ↦ g j ω) h γ η x₀ k) *
              (Real.sqrt ∘ ((fun _ : Ω ↦ (1 : ℝ)) +
                ((fun ω ↦ ‖adaProxIter (fun j _ ↦ g j ω) h γ η x₀ (k + 1) -
                  adaProxIter (fun j _ ↦ g j ω) h γ η x₀ k‖ ^ 2) /
                  fun _ : Ω ↦ η ^ 2)))) by
          ext ω; simp [adaProxScale_succ]]
        exact hmul
      exact ⟨hxNext, hsNext⟩
  refine ⟨fun k ↦ (hxS k).1, fun k ↦ (hxS k).2, fun k ↦ ?_⟩
  have hSk' := (hxS k).2.mono (ℱ.mono (Nat.le_succ k))
  have hxk' := (hxS k).1.mono (ℱ.mono (Nat.le_succ k))
  have hsm := (hSk'.div (stronglyMeasurable_const (b := η))).smul (hxk'.sub (hxS (k + 1)).1)
  rw [show (fun ω ↦ adaProxModelGradMap (fun j _ ↦ g j ω) h γ η x₀ k) =
      (((fun ω ↦ adaProxScale (fun j _ ↦ g j ω) h γ η x₀ k) / fun _ : Ω ↦ η) •
        ((fun ω ↦ adaProxIter (fun j _ ↦ g j ω) h γ η x₀ k) -
          fun ω ↦ adaProxIter (fun j _ ↦ g j ω) h γ η x₀ (k + 1))) by
    ext ω
    change adaProxModelGradMap (fun j _ ↦ g j ω) h γ η x₀ k =
      (adaProxScale (fun j _ ↦ g j ω) h γ η x₀ k / η) •
        (adaProxIter (fun j _ ↦ g j ω) h γ η x₀ k -
          adaProxIter (fun j _ ↦ g j ω) h γ η x₀ (k + 1))
    rw [adaProxIter_sub_succ _ h hγ hη x₀ k, smul_smul]
    have hSk_ne : adaProxScale (fun j _ ↦ g j ω) h γ η x₀ k ≠ 0 :=
      (adaProxScale_pos _ h hγ η x₀ k).ne'
    have h1 : adaProxScale (fun j _ ↦ g j ω) h γ η x₀ k / η *
        (η / adaProxScale (fun j _ ↦ g j ω) h γ η x₀ k) = 1 := by
      field_simp [hη.ne', hSk_ne]
    rw [h1, one_smul]]
  exact hsm

/-- Filtration adaptedness of the exact gradient mapping `G_k` when `gradF` is continuous. -/
theorem stronglyAdapted_adaProxFullGradMap [CompleteSpace H] {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) {gradF : H → H} (hgrad_cont : Continuous gradF)
    {g : ℕ → Ω → H} (hg : ∀ k, StronglyMeasurable[ℱ (k + 1)] (g k))
    {h : H → EReal} (hh : IsProper h) (hlsc : LowerSemicontinuous h)
    (hconv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    {γ η : ℝ} (hγ : 0 < γ) (hη : 0 < η) (x₀ : H) :
    StronglyAdapted ℱ (fun k ω ↦ adaProxFullGradMap gradF (fun j _ ↦ g j ω) h γ η x₀ k) := by
  obtain ⟨hx, hS, _⟩ := stronglyAdapted_adaProx_of_seq ℱ hg hh hlsc hconv hγ hη x₀
  intro k
  change StronglyMeasurable[ℱ k]
    (fun ω ↦ adaProxFullGradMap gradF (fun j _ ↦ g j ω) h γ η x₀ k)
  have hxk_sm : StronglyMeasurable[ℱ k]
      (fun ω ↦ adaProxIter (fun j _ ↦ g j ω) h γ η x₀ k) := hx k
  have hSk_sm : StronglyMeasurable[ℱ k]
      (fun ω ↦ adaProxScale (fun j _ ↦ g j ω) h γ η x₀ k) := hS k
  have hτ_sm : StronglyMeasurable[ℱ k]
      (fun ω ↦ adaProxStepSize (fun j _ ↦ g j ω) h γ η x₀ k) :=
    continuous_real_toNNReal.comp_stronglyMeasurable (stronglyMeasurable_const.div hSk_sm)
  have hz_sm : StronglyMeasurable[ℱ k]
      (fun ω ↦ adaProxIter (fun j _ ↦ g j ω) h γ η x₀ k -
        (adaProxStepSize (fun j _ ↦ g j ω) h γ η x₀ k : ℝ) •
          gradF (adaProxIter (fun j _ ↦ g j ω) h γ η x₀ k)) :=
    hxk_sm.sub ((NNReal.continuous_coe.comp_stronglyMeasurable hτ_sm).smul
      (hgrad_cont.comp_stronglyMeasurable hxk_sm))
  have hp_sm := stronglyMeasurable_proximalMap_comp hh hlsc hconv hτ_sm
    (fun ω ↦ adaProxStepSize_pos (fun j _ ↦ g j ω) h hγ hη x₀ k) hz_sm
  have hsm := (hSk_sm.div (stronglyMeasurable_const (b := η))).smul (hxk_sm.sub hp_sm)
  rw [show (fun ω ↦ adaProxFullGradMap gradF (fun j _ ↦ g j ω) h γ η x₀ k) =
      (((fun ω ↦ adaProxScale (fun j _ ↦ g j ω) h γ η x₀ k) / fun _ : Ω ↦ η) •
        ((fun ω ↦ adaProxIter (fun j _ ↦ g j ω) h γ η x₀ k) -
          fun ω ↦ proximalMap h (adaProxStepSize (fun j _ ↦ g j ω) h γ η x₀ k)
            (adaProxIter (fun j _ ↦ g j ω) h γ η x₀ k -
              (adaProxStepSize (fun j _ ↦ g j ω) h γ η x₀ k : ℝ) •
                gradF (adaProxIter (fun j _ ↦ g j ω) h γ η x₀ k)))) by
    ext ω
    change adaProxFullGradMap gradF (fun j _ ↦ g j ω) h γ η x₀ k =
      (adaProxScale (fun j _ ↦ g j ω) h γ η x₀ k / η) •
        (adaProxIter (fun j _ ↦ g j ω) h γ η x₀ k -
          proximalMap h (adaProxStepSize (fun j _ ↦ g j ω) h γ η x₀ k)
            (adaProxIter (fun j _ ↦ g j ω) h γ η x₀ k -
              (adaProxStepSize (fun j _ ↦ g j ω) h γ η x₀ k : ℝ) •
                gradF (adaProxIter (fun j _ ↦ g j ω) h γ η x₀ k)))
    have hτ_pos := adaProxStepSize_pos (fun j _ ↦ g j ω) h hγ hη x₀ k
    have hcoe := coe_adaProxStepSize (fun j _ ↦ g j ω) h hγ hη.le x₀ k
    rw [adaProxFullGradMap_apply, gradMapping_of_pos _ h hτ_pos, proxGradStep_def, hcoe,
      inv_div]]
  exact hsm

/-- Mini-batch noise unbiasedness and variance bound `∫ ω, ‖δ_batch ω‖^2 ∂μ ≤ σ^2 / b` for `b`
pairwise-orthogonal `L²` sample noise vectors with conditional expectation `0` and conditional
second moment bounded by `σ^2`. -/
theorem minibatch_noise_variance_le [CompleteSpace H] {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {mPrev mCurr : MeasurableSpace Ω}
    (hmPrev : mPrev ≤ mΩ)
    {b : ℕ} (hb : 1 ≤ b) {σ : ℝ} {δSample : ℕ → Ω → H}
    (hmeas : ∀ j < b, StronglyMeasurable[mCurr] (δSample j))
    (hL2 : ∀ j < b, MemLp (δSample j) 2 μ)
    (hunbiased : ∀ j < b, μ[δSample j | mPrev] =ᵐ[μ] 0)
    (hvar : ∀ j < b, μ[fun ω ↦ ‖δSample j ω‖ ^ 2 | mPrev] ≤ᵐ[μ] fun _ ↦ σ ^ 2)
    (horth : ∀ i < b, ∀ j < b, i ≠ j → ∫ ω, ⟪δSample i ω, δSample j ω⟫ ∂μ = 0) :
    let δBatch : Ω → H := fun ω ↦ (b : ℝ)⁻¹ • ∑ j ∈ range b, δSample j ω
    StronglyMeasurable[mCurr] δBatch ∧
    MemLp δBatch 2 μ ∧
    μ[δBatch | mPrev] =ᵐ[μ] 0 ∧
    (∫ ω, ‖∑ j ∈ range b, δSample j ω‖ ^ 2 ∂μ ≤ σ ^ 2 * (b : ℝ)) ∧
    (∫ ω, ‖δBatch ω‖ ^ 2 ∂μ ≤ σ ^ 2 / (b : ℝ)) := by
  intro δBatch
  have hsum_sm : StronglyMeasurable[mCurr] (fun ω ↦ ∑ j ∈ range b, δSample j ω) := by
    rw [show (fun ω ↦ ∑ j ∈ range b, δSample j ω) = ∑ j ∈ range b, δSample j by
      ext ω; simp [Finset.sum_apply]]
    exact Finset.stronglyMeasurable_sum (range b) fun j hj ↦ hmeas j (mem_range.1 hj)
  have hBatch_sm : StronglyMeasurable[mCurr] δBatch := hsum_sm.const_smul (b : ℝ)⁻¹
  have hsum_L2_le : ∀ m ≤ b, MemLp (fun ω ↦ ∑ j ∈ range m, δSample j ω) 2 μ := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      have hm1 := (ih (by omega)).add (hL2 m (by omega))
      rw [show (fun ω ↦ ∑ j ∈ range (m + 1), δSample j ω) =
          (fun ω ↦ ∑ j ∈ range m, δSample j ω) + δSample m by
        ext ω; simp [sum_range_succ]]
      exact hm1
  have hsum_L2 := hsum_L2_le b le_rfl
  have hBatch_L2 : MemLp δBatch 2 μ := hsum_L2.const_smul (b : ℝ)⁻¹
  have hsum_cond_le : ∀ m ≤ b, μ[fun ω ↦ ∑ j ∈ range m, δSample j ω | mPrev] =ᵐ[μ] 0 := by
    intro m hm
    induction m with
    | zero =>
      have : (fun ω : Ω ↦ ∑ j ∈ range 0, δSample j ω) = (0 : Ω → H) := by ext ω; simp
      rw [this]; simp
    | succ m ih =>
      have hIntS : Integrable (fun ω ↦ ∑ j ∈ range m, δSample j ω) μ :=
        (hsum_L2_le m (by omega)).integrable one_le_two
      have hIntM : Integrable (δSample m) μ := (hL2 m (by omega)).integrable one_le_two
      have heq : (fun ω ↦ ∑ j ∈ range (m + 1), δSample j ω) =
          (fun ω ↦ ∑ j ∈ range m, δSample j ω) + δSample m := by
        ext ω; simp [sum_range_succ]
      rw [heq]
      filter_upwards [condExp_add hIntS hIntM mPrev, ih (by omega),
        hunbiased m (by omega)] with ω h1 h2 h3
      simp [h1, h2, h3]
  have hsum_cond := hsum_cond_le b le_rfl
  have hBatch_cond : μ[δBatch | mPrev] =ᵐ[μ] 0 := by
    have hBatch_eq : δBatch = (b : ℝ)⁻¹ • (fun ω ↦ ∑ j ∈ range b, δSample j ω) := by ext ω; rfl
    rw [hBatch_eq]
    filter_upwards [condExp_smul (b : ℝ)⁻¹ (fun ω ↦ ∑ j ∈ range b, δSample j ω) mPrev,
      hsum_cond] with ω h1 h2
    rw [h1]
    simp [h2]
  have hvar_each : ∀ j < b, ∫ ω, ‖δSample j ω‖ ^ 2 ∂μ ≤ σ ^ 2 := by
    intro j hj
    have h1 : ∫ ω, ‖δSample j ω‖ ^ 2 ∂μ = ∫ ω, μ[fun ω' ↦ ‖δSample j ω'‖ ^ 2 | mPrev] ω ∂μ :=
      (integral_condExp hmPrev).symm
    rw [h1]
    calc ∫ ω, μ[fun ω' ↦ ‖δSample j ω'‖ ^ 2 | mPrev] ω ∂μ
        ≤ ∫ _ω, σ ^ 2 ∂μ := integral_mono_ae integrable_condExp (integrable_const _) (hvar j hj)
      _ = σ ^ 2 := by simp
  have hsum_sq_eq : ∀ m ≤ b,
      ∫ ω, ‖∑ j ∈ range m, δSample j ω‖ ^ 2 ∂μ =
        ∑ j ∈ range m, ∫ ω, ‖δSample j ω‖ ^ 2 ∂μ := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      have ihm := ih (by omega)
      have hS_L2 := hsum_L2_le m (by omega)
      have hm_L2 : MemLp (δSample m) 2 μ := hL2 m (by omega)
      have hint_S : Integrable (fun ω ↦ ‖∑ j ∈ range m, δSample j ω‖ ^ 2) μ :=
        hS_L2.integrable_norm_pow (by norm_num)
      have hint_m : Integrable (fun ω ↦ ‖δSample m ω‖ ^ 2) μ :=
        hm_L2.integrable_norm_pow (by norm_num)
      have hint_ip : Integrable (fun ω ↦ ⟪∑ j ∈ range m, δSample j ω, δSample m ω⟫) μ :=
        integrable_inner_of_memLp_two hS_L2 hm_L2
      have hint_2ip : Integrable (fun ω ↦ 2 * ⟪∑ j ∈ range m, δSample j ω, δSample m ω⟫) μ :=
        hint_ip.const_mul 2
      have hint_Sip : Integrable (fun ω ↦ ‖∑ j ∈ range m, δSample j ω‖ ^ 2 +
          2 * ⟪∑ j ∈ range m, δSample j ω, δSample m ω⟫) μ :=
        hint_S.add hint_2ip
      have hip_zero : ∫ ω, ⟪∑ j ∈ range m, δSample j ω, δSample m ω⟫ ∂μ = 0 := by
        have hrec : ∀ r ≤ m, ∫ ω, ⟪∑ j ∈ range r, δSample j ω, δSample m ω⟫ ∂μ = 0 := by
          intro r hr
          induction r with
          | zero => simp
          | succ r ihr =>
            have hSr_ip : Integrable (fun ω ↦ ⟪∑ j ∈ range r, δSample j ω, δSample m ω⟫) μ :=
              integrable_inner_of_memLp_two (hsum_L2_le r (by omega)) hm_L2
            have hr_ip : Integrable (fun ω ↦ ⟪δSample r ω, δSample m ω⟫) μ :=
              integrable_inner_of_memLp_two (hL2 r (by omega)) hm_L2
            simp_rw [sum_range_succ, inner_add_left]
            rw [integral_add hSr_ip hr_ip, ihr (by omega),
              horth r (by omega) m (by omega) (by omega), add_zero]
        exact hrec m le_rfl
      simp_rw [sum_range_succ, norm_add_sq_real]
      rw [integral_add hint_Sip hint_m, integral_add hint_S hint_2ip, integral_const_mul,
        hip_zero, mul_zero, add_zero, ihm]
  have hsum_var : ∫ ω, ‖∑ j ∈ range b, δSample j ω‖ ^ 2 ∂μ ≤ σ ^ 2 * (b : ℝ) := by
    rw [hsum_sq_eq b le_rfl]
    calc ∑ j ∈ range b, ∫ ω, ‖δSample j ω‖ ^ 2 ∂μ
        ≤ ∑ _j ∈ range b, σ ^ 2 := sum_le_sum fun j hj ↦ hvar_each j (mem_range.1 hj)
      _ = σ ^ 2 * (b : ℝ) := by rw [sum_const, card_range, nsmul_eq_mul, mul_comm]
  have hb_pos : (0 : ℝ) < b := by exact_mod_cast hb
  have hBatch_var : ∫ ω, ‖δBatch ω‖ ^ 2 ∂μ ≤ σ ^ 2 / (b : ℝ) := by
    have hnorm : (fun ω ↦ ‖δBatch ω‖ ^ 2) =
        (fun ω ↦ ((b : ℝ) ^ 2)⁻¹ * ‖∑ j ∈ range b, δSample j ω‖ ^ 2) := by
      ext ω
      simp only [δBatch, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hb_pos), mul_pow,
        inv_pow]
    rw [hnorm, integral_const_mul]
    calc ((b : ℝ) ^ 2)⁻¹ * ∫ ω, ‖∑ j ∈ range b, δSample j ω‖ ^ 2 ∂μ
        ≤ ((b : ℝ) ^ 2)⁻¹ * (σ ^ 2 * (b : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum_var (by positivity)
      _ = σ ^ 2 / (b : ℝ) := by field_simp [hb_pos.ne']
  exact ⟨hBatch_sm, hBatch_L2, hBatch_cond, hsum_var, hBatch_var⟩

/-- Sequential within-batch martingale-difference samples automatically satisfy pairwise
orthogonality and therefore the mini-batch variance bound `σ^2 / b`. -/
theorem minibatch_noise_variance_le_of_subfiltration [CompleteSpace H] {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {mPrev mCurr : MeasurableSpace Ω} (hmPrev : mPrev ≤ mΩ) (𝒢 : Filtration ℕ mΩ)
    (h𝒢0 : mPrev ≤ 𝒢 0) {b : ℕ} (hb : 1 ≤ b) (h𝒢b : 𝒢 b ≤ mCurr) {σ : ℝ} {δSample : ℕ → Ω → H}
    (hmd : IsMartingaleDifference δSample 𝒢 μ)
    (hL2 : ∀ j < b, MemLp (δSample j) 2 μ)
    (hvar : ∀ j < b, μ[fun ω ↦ ‖δSample j ω‖ ^ 2 | mPrev] ≤ᵐ[μ] fun _ ↦ σ ^ 2) :
    let δBatch : Ω → H := fun ω ↦ (b : ℝ)⁻¹ • ∑ j ∈ range b, δSample j ω
    StronglyMeasurable[mCurr] δBatch ∧
    MemLp δBatch 2 μ ∧
    μ[δBatch | mPrev] =ᵐ[μ] 0 ∧
    (∫ ω, ‖∑ j ∈ range b, δSample j ω‖ ^ 2 ∂μ ≤ σ ^ 2 * (b : ℝ)) ∧
    (∫ ω, ‖δBatch ω‖ ^ 2 ∂μ ≤ σ ^ 2 / (b : ℝ)) := by
  refine minibatch_noise_variance_le hmPrev hb
    (fun j hj ↦ (hmd.stronglyMeasurable_succ j).mono ((𝒢.mono (Nat.succ_le_of_lt hj)).trans h𝒢b))
    hL2 ?_ hvar ?_
  · intro j _
    have hle : mPrev ≤ 𝒢 j := h𝒢0.trans (𝒢.mono (Nat.zero_le j))
    calc μ[δSample j | mPrev]
        =ᵐ[μ] μ[μ[δSample j | 𝒢 j] | mPrev] := (condExp_condExp_of_le hle (𝒢.le j)).symm
      _ =ᵐ[μ] μ[(0 : Ω → H) | mPrev] := condExp_congr_ae (hmd.condExp_ae_eq_zero j)
      _ =ᵐ[μ] 0 := by simp
  · intro i hi j hj hij
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · have him : StronglyMeasurable[𝒢 j] (δSample i) :=
        (hmd.stronglyMeasurable_succ i).mono (𝒢.mono (Nat.succ_le_of_lt hlt))
      exact hmd.integral_inner_left_eq_zero him (hL2 i hi) (hL2 j hj)
    · exact absurd rfl hij
    · have hjm : StronglyMeasurable[𝒢 i] (δSample j) :=
        (hmd.stronglyMeasurable_succ j).mono (𝒢.mono (Nat.succ_le_of_lt hgt))
      exact hmd.integral_inner_right_eq_zero hjm (hL2 i hi) (hL2 j hj)

end StochasticProperties

end Papers.arxiv_2605_05944
