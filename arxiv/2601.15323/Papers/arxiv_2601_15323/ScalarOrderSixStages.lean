module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos E. Cadenas R., Yorman J. Mendoza N,
   "A new iterative three-point method for solving systems of nonlinear equations",
   arXiv:2601.15323 (v1), https://arxiv.org/abs/2601.15323. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_15323.OrderFiveConvergence
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic

/-!
# Scalar Order-6 Coefficients, Normalized Residual, and Stage Bounds

Provides the normalized scalar Taylor coefficients `scalarTaylorCoeff`, exact 6th-order asymptotic
error constant `scalarOrderSixCoeff` and operator `scalarOrderSixOp`, local Taylor expansion of the
normalized residual `scalarNormRes`, and quantitative error bounds for the four algebraic stages
of the scalar Parhi--Gupta three-point step around a simple root.
-/

@[expose] public section

open scoped Topology Ring Nat
open Filter Set Metric Finset

namespace Papers.arxiv_2601_15323

section ScalarOrderSixStages

/-- Scalar normalized `j`-th Taylor coefficient `a_j = (j!)⁻¹ f^{(j)}(α) / f'(α)` at `α`. -/
noncomputable def scalarTaylorCoeff (j : ℕ) (f : ℝ → ℝ) (α : ℝ) : ℝ :=
  ((j ! : ℝ)⁻¹) * (iteratedDeriv j f α / deriv f α)

/-- Unfolding lemma for `scalarTaylorCoeff`. -/
theorem scalarTaylorCoeff_def (j : ℕ) (f : ℝ → ℝ) (α : ℝ) :
    scalarTaylorCoeff j f α = ((j ! : ℝ)⁻¹) * (iteratedDeriv j f α / deriv f α) :=
  rfl

/-- Exact 6th-order asymptotic error constant
`c₆ = a₂⁵ - 2 a₂³ a₃ - (5 / 4) a₂ a₃²` of the scalar Parhi--Gupta three-point method. -/
noncomputable def scalarOrderSixCoeff (f : ℝ → ℝ) (α : ℝ) : ℝ :=
  let a₂ := scalarTaylorCoeff 2 f α
  let a₃ := scalarTaylorCoeff 3 f α
  a₂ ^ 5 - 2 * a₂ ^ 3 * a₃ - (5 / 4 : ℝ) * a₂ * a₃ ^ 2

/-- Unfolding lemma for `scalarOrderSixCoeff`. -/
theorem scalarOrderSixCoeff_def (f : ℝ → ℝ) (α : ℝ) :
    scalarOrderSixCoeff f α =
      let a₂ := scalarTaylorCoeff 2 f α
      let a₃ := scalarTaylorCoeff 3 f α
      a₂ ^ 5 - 2 * a₂ ^ 3 * a₃ - (5 / 4 : ℝ) * a₂ * a₃ ^ 2 :=
  rfl

/-- Bounded 6-linear error operator `(e₁, …, e₆) ↦ scalarOrderSixCoeff f α * ∏ i, eᵢ` on `ℝ`
representing the exact 6th-order leading error of `scalarParhiGuptaStep`. -/
noncomputable def scalarOrderSixOp (f : ℝ → ℝ) (α : ℝ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin 6 ↦ ℝ) ℝ :=
  (scalarOrderSixCoeff f α) • ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin 6) ℝ

/-- Evaluation of `scalarOrderSixOp f α` on the diagonal `(e, e, e, e, e, e)`. -/
@[simp]
theorem scalarOrderSixOp_apply (f : ℝ → ℝ) (α e : ℝ) :
    scalarOrderSixOp f α (fun _ ↦ e) = scalarOrderSixCoeff f α * e ^ 6 := by
  simp [scalarOrderSixOp, Finset.prod_const]

/-- Normalized shifted residual `g(e) = f'(α)⁻¹ * f(α + e)` around `α`. -/
noncomputable def scalarNormRes (f : ℝ → ℝ) (α e : ℝ) : ℝ :=
  (deriv f α)⁻¹ * f (α + e)

/-- Unfolding lemma for `scalarNormRes`. -/
theorem scalarNormRes_def (f : ℝ → ℝ) (α e : ℝ) :
    scalarNormRes f α e = (deriv f α)⁻¹ * f (α + e) :=
  rfl

lemma scalarNormRes_zero {f : ℝ → ℝ} {α : ℝ} (hα : f α = 0) :
    scalarNormRes f α 0 = 0 := by
  simp [scalarNormRes, hα]

lemma contDiffOn_scalarNormRes {f : ℝ → ℝ} {α r : ℝ}
    (hf : ContDiffOn ℝ 7 f (Metric.ball α r)) :
    ContDiffOn ℝ 7 (scalarNormRes f α) (Metric.ball 0 r) := by
  have hshift : MapsTo (fun e : ℝ ↦ α + e) (Metric.ball 0 r) (Metric.ball α r) := fun e he ↦ by
    simpa [mem_ball, dist_eq_norm] using he
  exact contDiffOn_const.mul (hf.comp (contDiffOn_const.add contDiffOn_id) hshift)

lemma deriv_scalarNormRes {f : ℝ → ℝ} {α e : ℝ} (hf : DifferentiableAt ℝ f (α + e)) :
    deriv (scalarNormRes f α) e = (deriv f α)⁻¹ * deriv f (α + e) := by
  have h1 : HasDerivAt (fun t : ℝ ↦ f (α + t)) (deriv f (α + e) * 1) e :=
    HasDerivAt.comp e hf.hasDerivAt ((hasDerivAt_id e).const_add α)
  have h2 : HasDerivAt (scalarNormRes f α) ((deriv f α)⁻¹ * (deriv f (α + e) * 1)) e :=
    h1.const_mul (deriv f α)⁻¹
  simpa [mul_one] using h2.deriv

lemma iteratedDeriv_scalarNormRes_zero {j : ℕ} {f : ℝ → ℝ} {α : ℝ}
    (hf : ContDiffAt ℝ j f α) :
    iteratedDeriv j (scalarNormRes f α) 0 = (j ! : ℝ) * scalarTaylorCoeff j f α := by
  have hshift : iteratedDeriv j (fun t : ℝ ↦ f (α + t)) 0 = iteratedDeriv j f α := by
    rw [iteratedDeriv_comp_const_add]; simp
  have hcomp : ContDiffAt ℝ j (fun t : ℝ ↦ f (α + t)) 0 := by
    have hf0 : ContDiffAt ℝ j f (α + 0) := by simpa using hf
    have hc : ContDiffAt ℝ j (f ∘ fun t : ℝ ↦ α + t) 0 :=
      hf0.comp 0 (contDiffAt_const.add contDiffAt_id)
    simpa [Function.comp_def] using hc
  have hmul : iteratedDeriv j (scalarNormRes f α) 0 =
      (deriv f α)⁻¹ * iteratedDeriv j (fun t : ℝ ↦ f (α + t)) 0 := by
    unfold scalarNormRes
    exact iteratedDeriv_const_mul (deriv f α)⁻¹ hcomp
  rw [hmul, hshift, scalarTaylorCoeff_def, ← mul_assoc,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)), one_mul, div_eq_inv_mul]

lemma scalarParhiGuptaStep_add_root_sub_self {f : ℝ → ℝ} {α e : ℝ}
    (hdα : deriv f α ≠ 0)
    (hf₀ : DifferentiableAt ℝ f (α + e))
    (hf₁ : DifferentiableAt ℝ f (α + (e - scalarNormRes f α e / deriv (scalarNormRes f α) e))) :
    scalarParhiGuptaStep f (α + e) - α =
      scalarParhiGuptaStep (scalarNormRes f α) e := by
  set g := scalarNormRes f α
  have hd0 : deriv f (α + e) = deriv f α * deriv g e := by
    rw [deriv_scalarNormRes hf₀, mul_inv_cancel_left₀ hdα]
  have hf_e : f (α + e) = deriv f α * g e := by
    simp [g, scalarNormRes, mul_inv_cancel_left₀ hdα]
  have hd1 : deriv f (α + (e - g e / deriv g e)) = deriv f α * deriv g (e - g e / deriv g e) := by
    rw [deriv_scalarNormRes hf₁, mul_inv_cancel_left₀ hdα]
  have hfz : ∀ z : ℝ, f (α + z) = deriv f α * g z := fun z ↦ by
    simp [g, scalarNormRes, mul_inv_cancel_left₀ hdα]
  rw [scalarParhiGuptaStep_def, scalarParhiGuptaStep_def]
  dsimp only
  rw [hf_e, hd0]
  by_cases h0 : deriv g e = 0
  · simp [h0, hd0, div_zero]
  · have hy' : α + e - deriv f α * g e / (deriv f α * deriv g e) =
        α + (e - g e / deriv g e) := by
      field_simp [hdα, h0]; ring
    rw [hy', hd1]
    by_cases hsum : deriv g e + deriv g (e - g e / deriv g e) = 0
    · have hsum' : deriv f α * deriv g e + deriv f α * deriv g (e - g e / deriv g e) = 0 := by
        linear_combination deriv f α * hsum
      simp [hsum, hsum']
    · have hz' : α + e - 2 * (deriv f α * g e) /
          (deriv f α * deriv g e + deriv f α * deriv g (e - g e / deriv g e)) =
          α + (e - 2 * g e / (deriv g e + deriv g (e - g e / deriv g e))) := by
        field_simp [hdα, hsum]; ring
      rw [hz', hfz]
      by_cases hdiff : 3 * deriv g (e - g e / deriv g e) - deriv g e = 0
      · have hdiff' :
            3 * (deriv f α * deriv g (e - g e / deriv g e)) - deriv f α * deriv g e = 0 := by
          linear_combination deriv f α * hdiff
        simp [hdiff, hdiff']
      · field_simp [hdα, h0, hsum, hdiff]; ring

private lemma taylorPolyEval_real_eq_sum {g : ℝ → ℝ} (p : ℕ) (e : ℝ) :
    taylorPolyEval g p 0 e =
      ∑ k ∈ Finset.range p, (k ! : ℝ)⁻¹ * iteratedDeriv k g 0 * e ^ k := by
  rw [taylorPolyEval_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [sub_zero, iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod,
    Finset.prod_const, Finset.card_fin, smul_eq_mul, smul_eq_mul]
  ring

lemma exists_ball_scalarNormRes_taylor
    {f : ℝ → ℝ} {α r : ℝ} (hr : 0 < r) (hα : f α = 0) (hdα : deriv f α ≠ 0)
    (hf : ContDiffOn ℝ 7 f (Metric.ball α r)) :
    ∃ δ > 0, δ ≤ r ∧ ∃ C ≥ 0,
      ∀ t ∈ Metric.ball (0 : ℝ) δ,
        let g := scalarNormRes f α
        let a₂ := scalarTaylorCoeff 2 f α
        let a₃ := scalarTaylorCoeff 3 f α
        let a₄ := scalarTaylorCoeff 4 f α
        let a₅ := scalarTaylorCoeff 5 f α
        let a₆ := scalarTaylorCoeff 6 f α
        |g t - t| ≤ C * |t| ^ 2 ∧
        |g t - (t + a₂ * t ^ 2 + a₃ * t ^ 3 + a₄ * t ^ 4 + a₅ * t ^ 5)| ≤ C * |t| ^ 6 ∧
        |g t - (t + a₂ * t ^ 2 + a₃ * t ^ 3 + a₄ * t ^ 4 + a₅ * t ^ 5 + a₆ * t ^ 6)| ≤
          C * |t| ^ 7 ∧
        |deriv g t - 1| ≤ C * |t| ∧
        |deriv g t - (1 + 2 * a₂ * t + 3 * a₃ * t ^ 2 + 4 * a₄ * t ^ 3)| ≤ C * |t| ^ 4 ∧
        |deriv g t - (1 + 2 * a₂ * t + 3 * a₃ * t ^ 2 + 4 * a₄ * t ^ 3 +
          5 * a₅ * t ^ 4 + 6 * a₆ * t ^ 5)| ≤ C * |t| ^ 6 := by
  have hfα : ContDiffAt ℝ 7 f α :=
    hf.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))
  have hg7 : ContDiffOn ℝ 7 (scalarNormRes f α) (Metric.ball 0 r) :=
    contDiffOn_scalarNormRes hf
  have hdg6 : ContDiffOn ℝ 6 (deriv (scalarNormRes f α)) (Metric.ball 0 r) := by
    have hfd := hg7.fderiv_of_isOpen Metric.isOpen_ball (m := 6) (by norm_num)
    have h1 : deriv (scalarNormRes f α) = fun t ↦ fderiv ℝ (scalarNormRes f α) t 1 := by
      ext t
      by_cases ht : DifferentiableAt ℝ (scalarNormRes f α) t
      · exact ht.hasFDerivAt.hasDerivAt.deriv
      · rw [deriv_zero_of_not_differentiableAt ht, fderiv_zero_of_not_differentiableAt ht,
          zero_apply]
    rw [h1]
    exact hfd.clm_apply contDiffOn_const
  obtain ⟨δ₂, hδ₂, _, C₂, _, hT₂⟩ :=
    exists_ball_taylorPolyEval_sub_le (p := 2) (by norm_num) hr (hg7.of_le (by norm_num))
  obtain ⟨δ₆, hδ₆, _, C₆, _, hT₆⟩ :=
    exists_ball_taylorPolyEval_sub_le (p := 6) (by norm_num) hr (hg7.of_le (by norm_num))
  obtain ⟨δ₇, hδ₇, _, C₇, _, hT₇⟩ :=
    exists_ball_taylorPolyEval_sub_le (p := 7) (by norm_num) hr hg7
  obtain ⟨δd₁, hδd₁, _, Cd₁, _, hdT₁⟩ :=
    exists_ball_taylorPolyEval_sub_le (p := 1) (by norm_num) hr (hdg6.of_le (by norm_num))
  obtain ⟨δd₄, hδd₄, _, Cd₄, _, hdT₄⟩ :=
    exists_ball_taylorPolyEval_sub_le (p := 4) (by norm_num) hr (hdg6.of_le (by norm_num))
  obtain ⟨δd₆, hδd₆, _, Cd₆, _, hdT₆⟩ :=
    exists_ball_taylorPolyEval_sub_le (p := 6) (by norm_num) hr hdg6
  let δ : ℝ := min (min (min δ₂ δ₆) (min δ₇ δd₁)) (min (min δd₄ δd₆) (min r 1))
  have hδ : 0 < δ := lt_min
    (lt_min (lt_min hδ₂ hδ₆) (lt_min hδ₇ hδd₁))
    (lt_min (lt_min hδd₄ hδd₆) (lt_min hr zero_lt_one))
  have hδr : δ ≤ r := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  let C : ℝ := max (max C₂ (max C₆ C₇)) (max Cd₁ (max Cd₄ Cd₆))
  have hcoeff : ∀ j ≤ 6, (j ! : ℝ)⁻¹ * iteratedDeriv j (scalarNormRes f α) 0 =
      scalarTaylorCoeff j f α := fun j hj ↦ by
    have hj7 : (j : WithTop ℕ∞) ≤ 7 := by exact_mod_cast le_trans hj (by decide : 6 ≤ 7)
    rw [iteratedDeriv_scalarNormRes_zero (hfα.of_le hj7), ← mul_assoc,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)), one_mul]
  have hc0 : iteratedDeriv 0 (scalarNormRes f α) 0 = 0 := by
    simpa using scalarNormRes_zero hα
  have hc1 : iteratedDeriv 1 (scalarNormRes f α) 0 = 1 := by
    rw [iteratedDeriv_one, deriv_scalarNormRes (by simpa using hfα.differentiableAt (by norm_num)),
      add_zero, inv_mul_cancel₀ hdα]
  have hdc0 : iteratedDeriv 0 (deriv (scalarNormRes f α)) 0 = 1 := by
    rw [iteratedDeriv_zero, ← iteratedDeriv_one]; exact hc1
  have hdc : ∀ j ≤ 5, (j ! : ℝ)⁻¹ * iteratedDeriv j (deriv (scalarNormRes f α)) 0 =
      ((j + 1 : ℕ) : ℝ) * scalarTaylorCoeff (j + 1) f α := fun j hj ↦ by
    have hj7 : ((j + 1 : ℕ) : WithTop ℕ∞) ≤ 7 := by
      exact_mod_cast Nat.succ_le_succ (le_trans hj (by decide : 5 ≤ 6))
    have hfac : ((j ! : ℝ)⁻¹) * ((j + 1 : ℕ) : ℝ) * (j ! : ℝ) = ((j + 1 : ℕ) : ℝ) := by
      have hne : (j ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
      field_simp [hne]
    rw [← iteratedDeriv_succ', iteratedDeriv_scalarNormRes_zero (hfα.of_le hj7),
      Nat.factorial_succ, Nat.cast_mul, ← mul_assoc, ← mul_assoc, hfac]
  refine ⟨δ, hδ, hδr, C, by positivity, fun t ht ↦ ?_⟩
  have h2 := hT₂ t (Metric.ball_subset_ball
    ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))) ht)
  have h6 := hT₆ t (Metric.ball_subset_ball
    ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))) ht)
  have h7 := hT₇ t (Metric.ball_subset_ball
    ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))) ht)
  have hd1 := hdT₁ t (Metric.ball_subset_ball
    ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))) ht)
  have hd4 := hdT₄ t (Metric.ball_subset_ball
    ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))) ht)
  have hd6 := hdT₆ t (Metric.ball_subset_ball
    ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))) ht)
  simp only [taylorPolyEval_real_eq_sum, Finset.sum_range_succ, Finset.sum_range_zero,
    sub_zero, Real.norm_eq_abs, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one,
    inv_one, one_mul, zero_add, pow_zero, pow_one, mul_one, hc0, hc1, hdc0]
    at h2 h6 h7 hd1 hd4 hd6
  have c2 := hcoeff 2 (by decide)
  have c3 := hcoeff 3 (by decide)
  have c4 := hcoeff 4 (by decide)
  have c5 := hcoeff 5 (by decide)
  have c6 := hcoeff 6 (by decide)
  have d1 := hdc 1 (by decide)
  simp only [Nat.factorial_one, Nat.cast_one, inv_one, one_mul] at d1
  have d2 := hdc 2 (by decide)
  have d3 := hdc 3 (by decide)
  have d4 := hdc 4 (by decide)
  have d5 := hdc 5 (by decide)
  rw [c2, c3, c4, c5] at h6
  rw [c2, c3, c4, c5, c6] at h7
  rw [d1, d2, d3] at hd4
  rw [d1, d2, d3, d4, d5] at hd6
  push_cast at hd4 hd6
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact h2.trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_left _ _)) (by positivity))
  · convert h6.trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))
      (by positivity)) using 2
  · convert h7.trans (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))
      (by positivity)) using 2
  · exact hd1.trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_right _ _)) (by positivity))
  · convert hd4.trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
      (by positivity)) using 2
  · convert hd6.trans (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
      (by positivity)) using 2

/-- Sixth-order coefficient `Z₆` in the scalar expansion of `z = e - 2 g(e) / (g'(e) + g'(y))`. -/
noncomputable def scalarStageZ6 (a₂ a₃ a₄ a₅ a₆ : ℝ) : ℝ :=
  let Z₃ := (1 / 2 : ℝ) * a₃ + a₂ ^ 2
  let Z₄ := a₄ + (3 / 2 : ℝ) * a₂ * a₃ - 3 * a₂ ^ 3
  let Z₅ := (3 / 2 : ℝ) * a₅ + 2 * a₂ * a₄ - (3 / 4 : ℝ) * a₃ ^ 2 -
    9 * a₂ ^ 2 * a₃ + 6 * a₂ ^ 4
  let S₂ := (3 / 2 : ℝ) * a₃ + a₂ ^ 2
  let S₃ := 2 * a₄ + 2 * a₂ * a₃ - 2 * a₂ ^ 3
  let S₅ := 3 * a₆ + 4 * a₂ * a₅ - 10 * a₂ ^ 2 * a₄ + 14 * a₂ ^ 3 * a₃ - 8 * a₂ ^ 5
  S₅ - a₆ - a₂ * Z₅ - S₂ * Z₄ - S₃ * Z₃

/-- Bounding constant for the Stage 1 Newton step `y = e - g₀ / d₀`. -/
noncomputable def scalarStage1Const (a₂ a₃ a₄ a₅ C : ℝ) : ℝ :=
  let Y₂ := a₂
  let Y₃ := 2 * a₃ - 2 * a₂ ^ 2
  let Y₄ := 3 * a₄ - 7 * a₂ * a₃ + 4 * a₂ ^ 3
  let Y₅ := 4 * a₅ - 10 * a₂ * a₄ - 6 * a₃ ^ 2 + 20 * a₂ ^ 2 * a₃ - 8 * a₂ ^ 4
  let M_Y := |Y₂| + |Y₃| + |Y₄| + |Y₅| + 1
  2 * ((1 + M_Y) * C + C +
    (|Y₂| + |Y₃| + |Y₄| + |Y₅|) * (2 * |a₂| + 3 * |a₃| + 4 * |a₄| + 5 * |a₅|))

lemma scalarStage1Const_nonneg {a₂ a₃ a₄ a₅ C : ℝ} (hC : 0 ≤ C) :
    0 ≤ scalarStage1Const a₂ a₃ a₄ a₅ C := by
  dsimp only [scalarStage1Const]; positivity

lemma scalar_stage1_newton_bound
    {a₂ a₃ a₄ a₅ e g₀ d₀ C : ℝ} (hC : 0 ≤ C) (he1 : |e| ≤ 1)
    (hd₀_half : 1 / 2 ≤ |d₀|)
    (hg₅ : |g₀ - (e + a₂ * e ^ 2 + a₃ * e ^ 3 + a₄ * e ^ 4 + a₅ * e ^ 5)| ≤ C * |e| ^ 6)
    (hd₅ : |d₀ - (1 + 2 * a₂ * e + 3 * a₃ * e ^ 2 + 4 * a₄ * e ^ 3 + 5 * a₅ * e ^ 4)| ≤
      C * |e| ^ 5) :
    let Y₂ := a₂
    let Y₃ := 2 * a₃ - 2 * a₂ ^ 2
    let Y₄ := 3 * a₄ - 7 * a₂ * a₃ + 4 * a₂ ^ 3
    let Y₅ := 4 * a₅ - 10 * a₂ * a₄ - 6 * a₃ ^ 2 + 20 * a₂ ^ 2 * a₃ - 8 * a₂ ^ 4
    let Y := Y₂ * e ^ 2 + Y₃ * e ^ 3 + Y₄ * e ^ 4 + Y₅ * e ^ 5
    |(e - g₀ / d₀) - Y| ≤ scalarStage1Const a₂ a₃ a₄ a₅ C * |e| ^ 6 := by
  let Y₂ := a₂
  let Y₃ := 2 * a₃ - 2 * a₂ ^ 2
  let Y₄ := 3 * a₄ - 7 * a₂ * a₃ + 4 * a₂ ^ 3
  let Y₅ := 4 * a₅ - 10 * a₂ * a₄ - 6 * a₃ ^ 2 + 20 * a₂ ^ 2 * a₃ - 8 * a₂ ^ 4
  let Y := Y₂ * e ^ 2 + Y₃ * e ^ 3 + Y₄ * e ^ 4 + Y₅ * e ^ 5
  let P_g := e + a₂ * e ^ 2 + a₃ * e ^ 3 + a₄ * e ^ 4 + a₅ * e ^ 5
  let P_d := 1 + 2 * a₂ * e + 3 * a₃ * e ^ 2 + 4 * a₄ * e ^ 3 + 5 * a₅ * e ^ 4
  let M_Y := |Y₂| + |Y₃| + |Y₄| + |Y₅| + 1
  have hd₀_ne : d₀ ≠ 0 := by intro h; rw [h, abs_zero] at hd₀_half; linarith
  have hid : (e - g₀ / d₀) - Y =
      ((e - Y) * (d₀ - P_d) - (g₀ - P_g) + ((e - Y) * P_d - P_g)) / d₀ := by
    field_simp [hd₀_ne]; ring
  have hpoly : (e - Y) * P_d - P_g =
      e ^ 6 * (-(Y₂ * (5 * a₅) + Y₃ * (4 * a₄) + Y₄ * (3 * a₃) + Y₅ * (2 * a₂)) -
        e * (Y₃ * (5 * a₅) + Y₄ * (4 * a₄) + Y₅ * (3 * a₃)) -
        e ^ 2 * (Y₄ * (5 * a₅) + Y₅ * (4 * a₄)) -
        e ^ 3 * (Y₅ * (5 * a₅))) := by
    dsimp only [Y, Y₂, Y₃, Y₄, Y₅, P_d, P_g]; ring
  have he_pows : |e| ^ 2 ≤ |e| ∧ |e| ^ 3 ≤ |e| ∧ |e| ^ 4 ≤ |e| ∧ |e| ^ 5 ≤ |e| := by
    have h0 : 0 ≤ |e| := abs_nonneg e
    have h2 : |e| ^ 2 ≤ |e| := by rw [sq]; exact mul_le_of_le_one_right h0 he1
    have h3 : |e| ^ 3 ≤ |e| := by
      calc |e| ^ 3 = |e| ^ 2 * |e| := by ring
        _ ≤ 1 * |e| := mul_le_mul_of_nonneg_right (pow_le_one₀ h0 he1) h0
        _ = |e| := one_mul _
    have h4 : |e| ^ 4 ≤ |e| := by
      calc |e| ^ 4 = |e| ^ 3 * |e| := by ring
        _ ≤ 1 * |e| := mul_le_mul_of_nonneg_right (pow_le_one₀ h0 he1) h0
        _ = |e| := one_mul _
    have h5 : |e| ^ 5 ≤ |e| := by
      calc |e| ^ 5 = |e| ^ 4 * |e| := by ring
        _ ≤ 1 * |e| := mul_le_mul_of_nonneg_right (pow_le_one₀ h0 he1) h0
        _ = |e| := one_mul _
    exact ⟨h2, h3, h4, h5⟩
  have hY_le : |Y| ≤ M_Y * |e| := by
    dsimp only [Y, M_Y]
    have htri : |Y₂ * e ^ 2 + Y₃ * e ^ 3 + Y₄ * e ^ 4 + Y₅ * e ^ 5| ≤
        |Y₂| * |e| ^ 2 + |Y₃| * |e| ^ 3 + |Y₄| * |e| ^ 4 + |Y₅| * |e| ^ 5 := by
      have t1 := (abs_add_le (Y₂ * e ^ 2 + Y₃ * e ^ 3 + Y₄ * e ^ 4) (Y₅ * e ^ 5)).trans
        (add_le_add ((abs_add_le (Y₂ * e ^ 2 + Y₃ * e ^ 3) (Y₄ * e ^ 4)).trans
          (add_le_add (abs_add_le (Y₂ * e ^ 2) (Y₃ * e ^ 3)) le_rfl)) le_rfl)
      simpa only [abs_mul, abs_pow] using t1
    calc |Y₂ * e ^ 2 + Y₃ * e ^ 3 + Y₄ * e ^ 4 + Y₅ * e ^ 5|
        ≤ |Y₂| * |e| ^ 2 + |Y₃| * |e| ^ 3 + |Y₄| * |e| ^ 4 + |Y₅| * |e| ^ 5 := htri
      _ ≤ |Y₂| * |e| + |Y₃| * |e| + |Y₄| * |e| + |Y₅| * |e| :=
          add_le_add (add_le_add (add_le_add
            (mul_le_mul_of_nonneg_left he_pows.1 (abs_nonneg _))
            (mul_le_mul_of_nonneg_left he_pows.2.1 (abs_nonneg _)))
            (mul_le_mul_of_nonneg_left he_pows.2.2.1 (abs_nonneg _)))
            (mul_le_mul_of_nonneg_left he_pows.2.2.2 (abs_nonneg _))
      _ ≤ (|Y₂| + |Y₃| + |Y₄| + |Y₅| + 1) * |e| := by nlinarith only [abs_nonneg e]
  have heY_le : |e - Y| ≤ (1 + M_Y) * |e| := by
    calc |e - Y| ≤ |e| + |Y| := abs_sub _ _
      _ ≤ |e| + M_Y * |e| := by gcongr
      _ = (1 + M_Y) * |e| := by ring
  have hpoly_le : |(e - Y) * P_d - P_g| ≤
      (|Y₂| + |Y₃| + |Y₄| + |Y₅|) * (2 * |a₂| + 3 * |a₃| + 4 * |a₄| + 5 * |a₅|) * |e| ^ 6 := by
    rw [hpoly, abs_mul, abs_pow]
    have h1 : |e| ≤ 1 := he1
    have h2 : |e| ^ 2 ≤ 1 := pow_le_one₀ (abs_nonneg _) he1
    have h3 : |e| ^ 3 ≤ 1 := pow_le_one₀ (abs_nonneg _) he1
    have b0 : |Y₂ * (5 * a₅) + Y₃ * (4 * a₄) + Y₄ * (3 * a₃) + Y₅ * (2 * a₂)| ≤
        |Y₂| * (5 * |a₅|) + |Y₃| * (4 * |a₄|) + |Y₄| * (3 * |a₃|) + |Y₅| * (2 * |a₂|) := by
      have t := (abs_add_le (Y₂ * (5 * a₅) + Y₃ * (4 * a₄) + Y₄ * (3 * a₃))
        (Y₅ * (2 * a₂))).trans (add_le_add ((abs_add_le (Y₂ * (5 * a₅) + Y₃ * (4 * a₄))
        (Y₄ * (3 * a₃))).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
      simpa only [abs_mul, Nat.abs_ofNat] using t
    have b1 : |Y₃ * (5 * a₅) + Y₄ * (4 * a₄) + Y₅ * (3 * a₃)| ≤
        |Y₃| * (5 * |a₅|) + |Y₄| * (4 * |a₄|) + |Y₅| * (3 * |a₃|) := by
      have t := (abs_add_le (Y₃ * (5 * a₅) + Y₄ * (4 * a₄)) (Y₅ * (3 * a₃))).trans
        (add_le_add (abs_add_le _ _) le_rfl)
      simpa only [abs_mul, Nat.abs_ofNat] using t
    have b2 : |Y₄ * (5 * a₅) + Y₅ * (4 * a₄)| ≤ |Y₄| * (5 * |a₅|) + |Y₅| * (4 * |a₄|) := by
      simpa only [abs_mul, Nat.abs_ofNat] using abs_add_le (Y₄ * (5 * a₅)) (Y₅ * (4 * a₄))
    have b3 : |Y₅ * (5 * a₅)| ≤ |Y₅| * (5 * |a₅|) := by
      simp only [abs_mul, Nat.abs_ofNat]; exact le_rfl
    have htr : |-(Y₂ * (5 * a₅) + Y₃ * (4 * a₄) + Y₄ * (3 * a₃) + Y₅ * (2 * a₂)) -
        e * (Y₃ * (5 * a₅) + Y₄ * (4 * a₄) + Y₅ * (3 * a₃)) -
        e ^ 2 * (Y₄ * (5 * a₅) + Y₅ * (4 * a₄)) -
        e ^ 3 * (Y₅ * (5 * a₅))| ≤
        |Y₂ * (5 * a₅) + Y₃ * (4 * a₄) + Y₄ * (3 * a₃) + Y₅ * (2 * a₂)| +
        |e| * |Y₃ * (5 * a₅) + Y₄ * (4 * a₄) + Y₅ * (3 * a₃)| +
        |e| ^ 2 * |Y₄ * (5 * a₅) + Y₅ * (4 * a₄)| +
        |e| ^ 3 * |Y₅ * (5 * a₅)| := by
      have t := (abs_sub
        (-(Y₂ * (5 * a₅) + Y₃ * (4 * a₄) + Y₄ * (3 * a₃) + Y₅ * (2 * a₂)) -
         e * (Y₃ * (5 * a₅) + Y₄ * (4 * a₄) + Y₅ * (3 * a₃)) -
         e ^ 2 * (Y₄ * (5 * a₅) + Y₅ * (4 * a₄)))
        (e ^ 3 * (Y₅ * (5 * a₅)))).trans
        (add_le_add ((abs_sub
          (-(Y₂ * (5 * a₅) + Y₃ * (4 * a₄) + Y₄ * (3 * a₃) + Y₅ * (2 * a₂)) -
           e * (Y₃ * (5 * a₅) + Y₄ * (4 * a₄) + Y₅ * (3 * a₃)))
          (e ^ 2 * (Y₄ * (5 * a₅) + Y₅ * (4 * a₄)))).trans
          (add_le_add (abs_sub
            (-(Y₂ * (5 * a₅) + Y₃ * (4 * a₄) + Y₄ * (3 * a₃) + Y₅ * (2 * a₂)))
            (e * (Y₃ * (5 * a₅) + Y₄ * (4 * a₄) + Y₅ * (3 * a₃)))) le_rfl)) le_rfl)
      simpa only [abs_neg, abs_mul, abs_pow] using t
    have hrem : |-(Y₂ * (5 * a₅) + Y₃ * (4 * a₄) + Y₄ * (3 * a₃) + Y₅ * (2 * a₂)) -
        e * (Y₃ * (5 * a₅) + Y₄ * (4 * a₄) + Y₅ * (3 * a₃)) -
        e ^ 2 * (Y₄ * (5 * a₅) + Y₅ * (4 * a₄)) -
        e ^ 3 * (Y₅ * (5 * a₅))| ≤
        (|Y₂| + |Y₃| + |Y₄| + |Y₅|) * (2 * |a₂| + 3 * |a₃| + 4 * |a₄| + 5 * |a₅|) := by
      calc _ ≤ (|Y₂| * (5 * |a₅|) + |Y₃| * (4 * |a₄|) + |Y₄| * (3 * |a₃|) + |Y₅| * (2 * |a₂|)) +
            |e| * (|Y₃| * (5 * |a₅|) + |Y₄| * (4 * |a₄|) + |Y₅| * (3 * |a₃|)) +
            |e| ^ 2 * (|Y₄| * (5 * |a₅|) + |Y₅| * (4 * |a₄|)) +
            |e| ^ 3 * (|Y₅| * (5 * |a₅|)) := by
              refine htr.trans ?_; gcongr
        _ ≤ (|Y₂| * (5 * |a₅|) + |Y₃| * (4 * |a₄|) + |Y₄| * (3 * |a₃|) + |Y₅| * (2 * |a₂|)) +
            1 * (|Y₃| * (5 * |a₅|) + |Y₄| * (4 * |a₄|) + |Y₅| * (3 * |a₃|)) +
            1 * (|Y₄| * (5 * |a₅|) + |Y₅| * (4 * |a₄|)) +
            1 * (|Y₅| * (5 * |a₅|)) := by gcongr
        _ ≤ (|Y₂| + |Y₃| + |Y₄| + |Y₅|) * (2 * |a₂| + 3 * |a₃| + 4 * |a₄| + 5 * |a₅|) := by
            nlinarith only [abs_nonneg Y₂, abs_nonneg Y₃, abs_nonneg Y₄, abs_nonneg Y₅,
              abs_nonneg a₂, abs_nonneg a₃, abs_nonneg a₄, abs_nonneg a₅]
    calc |e| ^ 6 * _ ≤ |e| ^ 6 * ((|Y₂| + |Y₃| + |Y₄| + |Y₅|) *
          (2 * |a₂| + 3 * |a₃| + 4 * |a₄| + 5 * |a₅|)) := by gcongr
      _ = _ := by ring
  dsimp only [Y₂, Y₃, Y₄, Y₅, Y]
  rw [hid, abs_div]
  have hnum : |(e - Y) * (d₀ - P_d) - (g₀ - P_g) + ((e - Y) * P_d - P_g)| ≤
      (scalarStage1Const a₂ a₃ a₄ a₅ C / 2) * |e| ^ 6 := by
    calc |(e - Y) * (d₀ - P_d) - (g₀ - P_g) + ((e - Y) * P_d - P_g)|
        ≤ |e - Y| * |d₀ - P_d| + |g₀ - P_g| + |(e - Y) * P_d - P_g| := by
          rw [← abs_mul]
          exact (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
      _ ≤ ((1 + M_Y) * |e|) * (C * |e| ^ 5) + C * |e| ^ 6 +
            (|Y₂| + |Y₃| + |Y₄| + |Y₅|) * (2 * |a₂| + 3 * |a₃| + 4 * |a₄| + 5 * |a₅|) *
              |e| ^ 6 := by gcongr
      _ = (scalarStage1Const a₂ a₃ a₄ a₅ C / 2) * |e| ^ 6 := by
          dsimp only [scalarStage1Const]; ring
  calc _ ≤ ((scalarStage1Const a₂ a₃ a₄ a₅ C / 2) * |e| ^ 6) / (1 / 2) :=
        div_le_div₀ (mul_nonneg (div_nonneg (scalarStage1Const_nonneg hC) (by norm_num))
          (by positivity)) hnum (by norm_num) hd₀_half
    _ = scalarStage1Const a₂ a₃ a₄ a₅ C * |e| ^ 6 := by ring

lemma scalar_stage2_d1_bound
    {a₂ a₃ a₄ a₅ C₁ K_y e y d₁ : ℝ}
    (hC₁ : 0 ≤ C₁) (hKy : 0 ≤ K_y) (he1 : |e| ≤ 1)
    (hd1_4 : |d₁ - (1 + 2 * a₂ * y + 3 * a₃ * y ^ 2 + 4 * a₄ * y ^ 3)| ≤ C₁ * |y| ^ 4)
    (hy_sub : |y - (a₂ * e ^ 2 + (2 * a₃ - 2 * a₂ ^ 2) * e ^ 3 +
      (3 * a₄ - 7 * a₂ * a₃ + 4 * a₂ ^ 3) * e ^ 4 +
      (4 * a₅ - 10 * a₂ * a₄ - 6 * a₃ ^ 2 + 20 * a₂ ^ 2 * a₃ - 8 * a₂ ^ 4) * e ^ 5)| ≤
      K_y * |e| ^ 6)
    (hy_norm : |y| ≤ (|a₂| + |2 * a₃ - 2 * a₂ ^ 2| + |3 * a₄ - 7 * a₂ * a₃ + 4 * a₂ ^ 3| +
      |4 * a₅ - 10 * a₂ * a₄ - 6 * a₃ ^ 2 + 20 * a₂ ^ 2 * a₃ - 8 * a₂ ^ 4| + K_y + 1) * |e| ^ 2) :
    let Y₂ := a₂
    let Y₃ := 2 * a₃ - 2 * a₂ ^ 2
    let Y₄ := 3 * a₄ - 7 * a₂ * a₃ + 4 * a₂ ^ 3
    let Y₅ := 4 * a₅ - 10 * a₂ * a₄ - 6 * a₃ ^ 2 + 20 * a₂ ^ 2 * a₃ - 8 * a₂ ^ 4
    let P_Y := Y₂ * e ^ 2 + Y₃ * e ^ 3 + Y₄ * e ^ 4 + Y₅ * e ^ 5
    let M_Y := |Y₂| + |Y₃| + |Y₄| + |Y₅|
    let C_y := M_Y + K_y + 1
    let M_Y45 := |Y₄| + |Y₅|
    let K_d₁ := C₁ * C_y ^ 4 + 2 * |a₂| * K_y +
      3 * |a₃| * (K_y * (C_y + M_Y) + 2 * (|Y₂| + |Y₃|) * M_Y45 + M_Y45 ^ 2) +
      4 * |a₄| * C_y ^ 3
    |d₁ - (1 + 2 * a₂ * P_Y + 3 * a₃ * (Y₂ * e ^ 2 + Y₃ * e ^ 3) ^ 2)| ≤ K_d₁ * |e| ^ 6 := by
  intro Y₂ Y₃ Y₄ Y₅ P_Y M_Y C_y M_Y45 K_d₁
  have h0 : 0 ≤ |e| := abs_nonneg e
  have hPY_norm : |P_Y| ≤ M_Y * |e| ^ 2 := by
    dsimp only [P_Y, M_Y]
    have hp3_2 : |e| ^ 3 ≤ |e| ^ 2 := pow_le_pow_of_le_one h0 he1 (by decide)
    have hp4_3 : |e| ^ 4 ≤ |e| ^ 3 := pow_le_pow_of_le_one h0 he1 (by decide)
    have hp5_4 : |e| ^ 5 ≤ |e| ^ 4 := pow_le_pow_of_le_one h0 he1 (by decide)
    have htri := (abs_add_le (Y₂ * e ^ 2 + Y₃ * e ^ 3 + Y₄ * e ^ 4) (Y₅ * e ^ 5)).trans
      (add_le_add ((abs_add_le (Y₂ * e ^ 2 + Y₃ * e ^ 3) (Y₄ * e ^ 4)).trans
        (add_le_add (abs_add_le (Y₂ * e ^ 2) (Y₃ * e ^ 3)) le_rfl)) le_rfl)
    simp only [abs_mul, abs_pow] at htri
    nlinarith only [htri, hp3_2, hp4_3, hp5_4, abs_nonneg Y₂, abs_nonneg Y₃, abs_nonneg Y₄,
      abs_nonneg Y₅]
  have hsplit : d₁ - (1 + 2 * a₂ * P_Y + 3 * a₃ * (Y₂ * e ^ 2 + Y₃ * e ^ 3) ^ 2) =
      (d₁ - (1 + 2 * a₂ * y + 3 * a₃ * y ^ 2 + 4 * a₄ * y ^ 3)) +
      2 * a₂ * (y - P_Y) + 3 * a₃ * (y - P_Y) * (y + P_Y) +
      3 * a₃ * (e ^ 6 * (2 * (Y₂ + Y₃ * e) * (Y₄ + Y₅ * e) + (Y₄ + Y₅ * e) ^ 2 * e ^ 2)) +
      4 * a₄ * y ^ 3 := by dsimp only [P_Y]; ring
  have htri := (abs_add_le
    ((d₁ - (1 + 2 * a₂ * y + 3 * a₃ * y ^ 2 + 4 * a₄ * y ^ 3)) +
     2 * a₂ * (y - P_Y) + 3 * a₃ * (y - P_Y) * (y + P_Y) +
     3 * a₃ * (e ^ 6 * (2 * (Y₂ + Y₃ * e) * (Y₄ + Y₅ * e) + (Y₄ + Y₅ * e) ^ 2 * e ^ 2)))
    (4 * a₄ * y ^ 3)).trans
    (add_le_add ((abs_add_le
      ((d₁ - (1 + 2 * a₂ * y + 3 * a₃ * y ^ 2 + 4 * a₄ * y ^ 3)) +
       2 * a₂ * (y - P_Y) + 3 * a₃ * (y - P_Y) * (y + P_Y))
      (3 * a₃ * (e ^ 6 * (2 * (Y₂ + Y₃ * e) * (Y₄ + Y₅ * e) +
        (Y₄ + Y₅ * e) ^ 2 * e ^ 2)))).trans
      (add_le_add ((abs_add_le
        ((d₁ - (1 + 2 * a₂ * y + 3 * a₃ * y ^ 2 + 4 * a₄ * y ^ 3)) +
         2 * a₂ * (y - P_Y))
        (3 * a₃ * (y - P_Y) * (y + P_Y))).trans
        (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)) le_rfl)
  have hp8_6 : |e| ^ 8 ≤ |e| ^ 6 := pow_le_pow_of_le_one h0 he1 (by decide)
  have ht1 : |d₁ - (1 + 2 * a₂ * y + 3 * a₃ * y ^ 2 + 4 * a₄ * y ^ 3)| ≤
      C₁ * C_y ^ 4 * |e| ^ 6 := by
    calc _ ≤ C₁ * |y| ^ 4 := hd1_4
      _ ≤ C₁ * (C_y * |e| ^ 2) ^ 4 := by gcongr
      _ = C₁ * C_y ^ 4 * |e| ^ 8 := by ring
      _ ≤ C₁ * C_y ^ 4 * |e| ^ 6 := by gcongr
  have ht2 : |2 * a₂ * (y - P_Y)| ≤ 2 * |a₂| * K_y * |e| ^ 6 := by
    simp only [abs_mul, Nat.abs_ofNat]
    calc 2 * |a₂| * |y - P_Y| ≤ 2 * |a₂| * (K_y * |e| ^ 6) := by gcongr
      _ = _ := by ring
  have ht3 : |3 * a₃ * (y - P_Y) * (y + P_Y)| ≤ 3 * |a₃| * K_y * (C_y + M_Y) * |e| ^ 6 := by
    simp only [abs_mul, Nat.abs_ofNat]
    have hyPY : |y + P_Y| ≤ C_y + M_Y := by
      calc _ ≤ |y| + |P_Y| := abs_add_le _ _
        _ ≤ C_y * 1 + M_Y * 1 := by
            have he2_1 : |e| ^ 2 ≤ 1 := pow_le_one₀ h0 he1
            nlinarith only [hy_norm, hPY_norm, he2_1, show 0 ≤ C_y by positivity,
              show 0 ≤ M_Y by positivity]
        _ = C_y + M_Y := by rw [mul_one, mul_one]
    calc 3 * |a₃| * |y - P_Y| * |y + P_Y|
        ≤ 3 * |a₃| * (K_y * |e| ^ 6) * (C_y + M_Y) := by gcongr
      _ = _ := by ring
  have ht4 : |3 * a₃ * (e ^ 6 * (2 * (Y₂ + Y₃ * e) * (Y₄ + Y₅ * e) +
        (Y₄ + Y₅ * e) ^ 2 * e ^ 2))| ≤
      3 * |a₃| * (2 * (|Y₂| + |Y₃|) * M_Y45 + M_Y45 ^ 2) * |e| ^ 6 := by
    simp only [abs_mul, abs_pow, Nat.abs_ofNat]
    have h12 : |Y₂ + Y₃ * e| ≤ |Y₂| + |Y₃| := by
      calc _ ≤ |Y₂| + |Y₃| * |e| := by simpa [abs_mul] using abs_add_le Y₂ (Y₃ * e)
        _ ≤ |Y₂| + |Y₃| := by nlinarith only [he1, abs_nonneg Y₃]
    have h45 : |Y₄ + Y₅ * e| ≤ M_Y45 := by
      dsimp only [M_Y45]
      calc _ ≤ |Y₄| + |Y₅| * |e| := by simpa [abs_mul] using abs_add_le Y₄ (Y₅ * e)
        _ ≤ |Y₄| + |Y₅| := by nlinarith only [he1, abs_nonneg Y₅]
    have hmid : |2 * (Y₂ + Y₃ * e) * (Y₄ + Y₅ * e) + (Y₄ + Y₅ * e) ^ 2 * e ^ 2| ≤
        2 * (|Y₂| + |Y₃|) * M_Y45 + M_Y45 ^ 2 := by
      have htr := abs_add_le (2 * (Y₂ + Y₃ * e) * (Y₄ + Y₅ * e)) ((Y₄ + Y₅ * e) ^ 2 * e ^ 2)
      simp only [abs_mul, abs_pow, Nat.abs_ofNat] at htr
      have ha : 2 * |Y₂ + Y₃ * e| * |Y₄ + Y₅ * e| ≤ 2 * (|Y₂| + |Y₃|) * M_Y45 := by gcongr
      have hb : |Y₄ + Y₅ * e| ^ 2 * |e| ^ 2 ≤ M_Y45 ^ 2 * 1 := by
        gcongr; exact pow_le_one₀ h0 he1
      linarith
    calc 3 * |a₃| * (|e| ^ 6 * |2 * (Y₂ + Y₃ * e) * (Y₄ + Y₅ * e) + (Y₄ + Y₅ * e) ^ 2 * e ^ 2|)
        ≤ 3 * |a₃| * (|e| ^ 6 * (2 * (|Y₂| + |Y₃|) * M_Y45 + M_Y45 ^ 2)) := by gcongr
      _ = _ := by ring
  have ht5 : |4 * a₄ * y ^ 3| ≤ 4 * |a₄| * C_y ^ 3 * |e| ^ 6 := by
    simp only [abs_mul, abs_pow, Nat.abs_ofNat]
    calc _ ≤ 4 * |a₄| * (C_y * |e| ^ 2) ^ 3 := by gcongr
      _ = _ := by ring
  rw [hsplit]; dsimp only [K_d₁]; linarith

/-- Bounding constant for the Stage 3 point `z = e - 2 * g₀ / (d₀ + d₁)`. -/
noncomputable def scalarStage3Const (a₂ a₃ a₄ a₅ a₆ C_d₁ : ℝ) : ℝ :=
  let Y₃ := 2 * a₃ - 2 * a₂ ^ 2
  let S₁ := a₂
  let S₂ := (3 / 2 : ℝ) * a₃ + a₂ ^ 2
  let S₃ := 2 * a₄ + 2 * a₂ * a₃ - 2 * a₂ ^ 3
  let S₄ := (5 / 2 : ℝ) * a₅ + 3 * a₂ * a₄ - (11 / 2 : ℝ) * a₂ ^ 2 * a₃ + 4 * a₂ ^ 4
  let S₅ := 3 * a₆ + 4 * a₂ * a₅ - 10 * a₂ ^ 2 * a₄ + 14 * a₂ ^ 3 * a₃ - 8 * a₂ ^ 5
  let Z₃ := (1 / 2 : ℝ) * a₃ + a₂ ^ 2
  let Z₄ := a₄ + (3 / 2 : ℝ) * a₂ * a₃ - 3 * a₂ ^ 3
  let Z₅ := (3 / 2 : ℝ) * a₅ + 2 * a₂ * a₄ - (3 / 4 : ℝ) * a₃ ^ 2 -
    9 * a₂ ^ 2 * a₃ + 6 * a₂ ^ 4
  let Z₆ := scalarStageZ6 a₂ a₃ a₄ a₅ a₆
  let M_Z := |Z₃| + |Z₄| + |Z₅| + |Z₆| + 1
  let M_S := |S₁| + |S₂| + |S₃| + |S₄| + |S₅|
  2 * C_d₁ + (1 + M_Z) * (2 * C_d₁ + 3 * |a₃| * Y₃ ^ 2) +
    2 * (|Z₃| + |Z₄| + |Z₅| + |Z₆|) * M_S

lemma scalarStage3Const_nonneg {a₂ a₃ a₄ a₅ a₆ C_d₁ : ℝ} (hC : 0 ≤ C_d₁) :
    0 ≤ scalarStage3Const a₂ a₃ a₄ a₅ a₆ C_d₁ := by
  dsimp only [scalarStage3Const]; positivity

lemma scalar_stage3_z_bound
    {a₂ a₃ a₄ a₅ a₆ e g₀ d₀ d₁ C_d₁ : ℝ} (hC : 0 ≤ C_d₁) (he1 : |e| ≤ 1)
    (hsum_one : 1 ≤ |d₀ + d₁|)
    (hg₆ : |g₀ - (e + a₂ * e ^ 2 + a₃ * e ^ 3 + a₄ * e ^ 4 + a₅ * e ^ 5 + a₆ * e ^ 6)| ≤
      C_d₁ * |e| ^ 7)
    (hd0_₆ : |d₀ - (1 + 2 * a₂ * e + 3 * a₃ * e ^ 2 + 4 * a₄ * e ^ 3 +
      5 * a₅ * e ^ 4 + 6 * a₆ * e ^ 5)| ≤ C_d₁ * |e| ^ 6)
    (hd1_₆ : |d₁ - (1 + 2 * a₂ * (a₂ * e ^ 2 + (2 * a₃ - 2 * a₂ ^ 2) * e ^ 3 +
      (3 * a₄ - 7 * a₂ * a₃ + 4 * a₂ ^ 3) * e ^ 4 +
      (4 * a₅ - 10 * a₂ * a₄ - 6 * a₃ ^ 2 + 20 * a₂ ^ 2 * a₃ - 8 * a₂ ^ 4) * e ^ 5) +
      3 * a₃ * (a₂ * e ^ 2 + (2 * a₃ - 2 * a₂ ^ 2) * e ^ 3) ^ 2)| ≤ C_d₁ * |e| ^ 6) :
    let Z₃ := (1 / 2 : ℝ) * a₃ + a₂ ^ 2
    let Z₄ := a₄ + (3 / 2 : ℝ) * a₂ * a₃ - 3 * a₂ ^ 3
    let Z₅ := (3 / 2 : ℝ) * a₅ + 2 * a₂ * a₄ - (3 / 4 : ℝ) * a₃ ^ 2 -
      9 * a₂ ^ 2 * a₃ + 6 * a₂ ^ 4
    let Z₆ := scalarStageZ6 a₂ a₃ a₄ a₅ a₆
    let Z := Z₃ * e ^ 3 + Z₄ * e ^ 4 + Z₅ * e ^ 5 + Z₆ * e ^ 6
    |(e - 2 * g₀ / (d₀ + d₁)) - Z| ≤ scalarStage3Const a₂ a₃ a₄ a₅ a₆ C_d₁ * |e| ^ 7 := by
  let Y₂ := a₂
  let Y₃ := 2 * a₃ - 2 * a₂ ^ 2
  let Y₄ := 3 * a₄ - 7 * a₂ * a₃ + 4 * a₂ ^ 3
  let Y₅ := 4 * a₅ - 10 * a₂ * a₄ - 6 * a₃ ^ 2 + 20 * a₂ ^ 2 * a₃ - 8 * a₂ ^ 4
  let S₁ := a₂
  let S₂ := (3 / 2 : ℝ) * a₃ + a₂ ^ 2
  let S₃ := 2 * a₄ + 2 * a₂ * a₃ - 2 * a₂ ^ 3
  let S₄ := (5 / 2 : ℝ) * a₅ + 3 * a₂ * a₄ - (11 / 2 : ℝ) * a₂ ^ 2 * a₃ + 4 * a₂ ^ 4
  let S₅ := 3 * a₆ + 4 * a₂ * a₅ - 10 * a₂ ^ 2 * a₄ + 14 * a₂ ^ 3 * a₃ - 8 * a₂ ^ 5
  let Z₃ := (1 / 2 : ℝ) * a₃ + a₂ ^ 2
  let Z₄ := a₄ + (3 / 2 : ℝ) * a₂ * a₃ - 3 * a₂ ^ 3
  let Z₅ := (3 / 2 : ℝ) * a₅ + 2 * a₂ * a₄ - (3 / 4 : ℝ) * a₃ ^ 2 -
    9 * a₂ ^ 2 * a₃ + 6 * a₂ ^ 4
  let Z₆ := scalarStageZ6 a₂ a₃ a₄ a₅ a₆
  let Z := Z₃ * e ^ 3 + Z₄ * e ^ 4 + Z₅ * e ^ 5 + Z₆ * e ^ 6
  let P_g := e + a₂ * e ^ 2 + a₃ * e ^ 3 + a₄ * e ^ 4 + a₅ * e ^ 5 + a₆ * e ^ 6
  let P_S := 1 + S₁ * e + S₂ * e ^ 2 + S₃ * e ^ 3 + S₄ * e ^ 4 + S₅ * e ^ 5
  let M_Z := |Z₃| + |Z₄| + |Z₅| + |Z₆| + 1
  let M_S := |S₁| + |S₂| + |S₃| + |S₄| + |S₅|
  have hsum_ne : d₀ + d₁ ≠ 0 := by intro h; rw [h, abs_zero] at hsum_one; linarith
  have hD_sum : |(d₀ + d₁) - 2 * P_S| ≤ (2 * C_d₁ + 3 * |a₃| * Y₃ ^ 2) * |e| ^ 6 := by
    have hsplit : (d₀ + d₁) - 2 * P_S =
        (d₀ - (1 + 2 * a₂ * e + 3 * a₃ * e ^ 2 + 4 * a₄ * e ^ 3 +
          5 * a₅ * e ^ 4 + 6 * a₆ * e ^ 5)) +
        (d₁ - (1 + 2 * a₂ * (Y₂ * e ^ 2 + Y₃ * e ^ 3 + Y₄ * e ^ 4 + Y₅ * e ^ 5) +
          3 * a₃ * (Y₂ * e ^ 2 + Y₃ * e ^ 3) ^ 2)) +
        3 * a₃ * Y₃ ^ 2 * e ^ 6 := by
      dsimp only [P_S, S₁, S₂, S₃, S₄, S₅, Y₂, Y₃, Y₄, Y₅]; ring
    rw [hsplit]
    have htri := (abs_add_le
      ((d₀ - (1 + 2 * a₂ * e + 3 * a₃ * e ^ 2 + 4 * a₄ * e ^ 3 +
        5 * a₅ * e ^ 4 + 6 * a₆ * e ^ 5)) +
       (d₁ - (1 + 2 * a₂ * (Y₂ * e ^ 2 + Y₃ * e ^ 3 + Y₄ * e ^ 4 + Y₅ * e ^ 5) +
         3 * a₃ * (Y₂ * e ^ 2 + Y₃ * e ^ 3) ^ 2)))
      (3 * a₃ * Y₃ ^ 2 * e ^ 6)).trans (add_le_add (abs_add_le _ _) le_rfl)
    have h3 : |3 * a₃ * Y₃ ^ 2 * e ^ 6| = 3 * |a₃| * Y₃ ^ 2 * |e| ^ 6 := by
      simp [abs_mul, abs_pow, sq_abs]
    rw [h3] at htri
    calc _ ≤ C_d₁ * |e| ^ 6 + C_d₁ * |e| ^ 6 + 3 * |a₃| * Y₃ ^ 2 * |e| ^ 6 :=
          htri.trans (add_le_add (add_le_add hd0_₆ hd1_₆) le_rfl)
      _ = (2 * C_d₁ + 3 * |a₃| * Y₃ ^ 2) * |e| ^ 6 := by ring
  have hid : (e - 2 * g₀ / (d₀ + d₁)) - Z =
      ((e - Z) * ((d₀ + d₁) - 2 * P_S) - 2 * (g₀ - P_g) + 2 * ((e - Z) * P_S - P_g)) /
        (d₀ + d₁) := by
    field_simp [hsum_ne]; ring
  have hpoly : (e - Z) * P_S - P_g =
      -e ^ 7 * ((Z₃ * S₄ + Z₄ * S₃ + Z₅ * S₂ + Z₆ * S₁) +
        e * (Z₃ * S₅ + Z₄ * S₄ + Z₅ * S₃ + Z₆ * S₂) +
        e ^ 2 * (Z₄ * S₅ + Z₅ * S₄ + Z₆ * S₃) +
        e ^ 3 * (Z₅ * S₅ + Z₆ * S₄) +
        e ^ 4 * (Z₆ * S₅)) := by
    dsimp only [Z, Z₆, scalarStageZ6, Z₃, Z₄, Z₅, P_S, S₁, S₂, S₃, S₄, S₅, P_g]; ring
  have heZ_le : |e - Z| ≤ (1 + M_Z) * |e| := by
    have h0 : 0 ≤ |e| := abs_nonneg e
    have hp3 : |e| ^ 3 ≤ |e| := by calc |e| ^ 3 = |e| ^ 2 * |e| := by ring
      _ ≤ 1 * |e| := mul_le_mul_of_nonneg_right (pow_le_one₀ h0 he1) h0
      _ = |e| := one_mul _
    have hp4 : |e| ^ 4 ≤ |e| := by calc |e| ^ 4 = |e| ^ 3 * |e| := by ring
      _ ≤ 1 * |e| := mul_le_mul_of_nonneg_right (pow_le_one₀ h0 he1) h0
      _ = |e| := one_mul _
    have hp5 : |e| ^ 5 ≤ |e| := by calc |e| ^ 5 = |e| ^ 4 * |e| := by ring
      _ ≤ 1 * |e| := mul_le_mul_of_nonneg_right (pow_le_one₀ h0 he1) h0
      _ = |e| := one_mul _
    have hp6 : |e| ^ 6 ≤ |e| := by calc |e| ^ 6 = |e| ^ 5 * |e| := by ring
      _ ≤ 1 * |e| := mul_le_mul_of_nonneg_right (pow_le_one₀ h0 he1) h0
      _ = |e| := one_mul _
    have hZ_tri : |Z| ≤ |Z₃| * |e| ^ 3 + |Z₄| * |e| ^ 4 + |Z₅| * |e| ^ 5 + |Z₆| * |e| ^ 6 := by
      dsimp only [Z]
      have t := (abs_add_le (Z₃ * e ^ 3 + Z₄ * e ^ 4 + Z₅ * e ^ 5) (Z₆ * e ^ 6)).trans
        (add_le_add ((abs_add_le (Z₃ * e ^ 3 + Z₄ * e ^ 4) (Z₅ * e ^ 5)).trans
          (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
      simpa only [abs_mul, abs_pow] using t
    calc |e - Z| ≤ |e| + |Z| := abs_sub _ _
      _ ≤ |e| + (|Z₃| * |e| ^ 3 + |Z₄| * |e| ^ 4 + |Z₅| * |e| ^ 5 + |Z₆| * |e| ^ 6) :=
          add_le_add le_rfl hZ_tri
      _ ≤ |e| + (|Z₃| * |e| + |Z₄| * |e| + |Z₅| * |e| + |Z₆| * |e|) := by gcongr
      _ ≤ (1 + M_Z) * |e| := by dsimp only [M_Z]; nlinarith only [abs_nonneg e]
  have hpoly_le : 2 * |(e - Z) * P_S - P_g| ≤ 2 * (|Z₃| + |Z₄| + |Z₅| + |Z₆|) * M_S * |e| ^ 7 := by
    rw [hpoly, abs_mul, abs_neg, abs_pow]
    have h0 : 0 ≤ |e| := abs_nonneg e
    have h1 : |e| ≤ 1 := he1
    have h2 : |e| ^ 2 ≤ 1 := pow_le_one₀ h0 he1
    have h3 : |e| ^ 3 ≤ 1 := pow_le_one₀ h0 he1
    have h4 : |e| ^ 4 ≤ 1 := pow_le_one₀ h0 he1
    have c0 : |Z₃ * S₄ + Z₄ * S₃ + Z₅ * S₂ + Z₆ * S₁| ≤
        |Z₃| * |S₄| + |Z₄| * |S₃| + |Z₅| * |S₂| + |Z₆| * |S₁| := by
      have t := (abs_add_le (Z₃ * S₄ + Z₄ * S₃ + Z₅ * S₂) (Z₆ * S₁)).trans
        (add_le_add ((abs_add_le (Z₃ * S₄ + Z₄ * S₃) (Z₅ * S₂)).trans
          (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
      simpa only [abs_mul] using t
    have c1 : |Z₃ * S₅ + Z₄ * S₄ + Z₅ * S₃ + Z₆ * S₂| ≤
        |Z₃| * |S₅| + |Z₄| * |S₄| + |Z₅| * |S₃| + |Z₆| * |S₂| := by
      have t := (abs_add_le (Z₃ * S₅ + Z₄ * S₄ + Z₅ * S₃) (Z₆ * S₂)).trans
        (add_le_add ((abs_add_le (Z₃ * S₅ + Z₄ * S₄) (Z₅ * S₃)).trans
          (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
      simpa only [abs_mul] using t
    have c2 : |Z₄ * S₅ + Z₅ * S₄ + Z₆ * S₃| ≤ |Z₄| * |S₅| + |Z₅| * |S₄| + |Z₆| * |S₃| := by
      have t := (abs_add_le (Z₄ * S₅ + Z₅ * S₄) (Z₆ * S₃)).trans
        (add_le_add (abs_add_le _ _) le_rfl)
      simpa only [abs_mul] using t
    have c3 : |Z₅ * S₅ + Z₆ * S₄| ≤ |Z₅| * |S₅| + |Z₆| * |S₄| := by
      simpa only [abs_mul] using abs_add_le (Z₅ * S₅) (Z₆ * S₄)
    have c4 : |Z₆ * S₅| ≤ |Z₆| * |S₅| := (abs_mul Z₆ S₅).le
    have hrem : |(Z₃ * S₄ + Z₄ * S₃ + Z₅ * S₂ + Z₆ * S₁) +
        e * (Z₃ * S₅ + Z₄ * S₄ + Z₅ * S₃ + Z₆ * S₂) +
        e ^ 2 * (Z₄ * S₅ + Z₅ * S₄ + Z₆ * S₃) +
        e ^ 3 * (Z₅ * S₅ + Z₆ * S₄) +
        e ^ 4 * (Z₆ * S₅)| ≤ (|Z₃| + |Z₄| + |Z₅| + |Z₆|) * M_S := by
      have htr : |(Z₃ * S₄ + Z₄ * S₃ + Z₅ * S₂ + Z₆ * S₁) +
          e * (Z₃ * S₅ + Z₄ * S₄ + Z₅ * S₃ + Z₆ * S₂) +
          e ^ 2 * (Z₄ * S₅ + Z₅ * S₄ + Z₆ * S₃) +
          e ^ 3 * (Z₅ * S₅ + Z₆ * S₄) +
          e ^ 4 * (Z₆ * S₅)| ≤
          |Z₃ * S₄ + Z₄ * S₃ + Z₅ * S₂ + Z₆ * S₁| +
          |e| * |Z₃ * S₅ + Z₄ * S₄ + Z₅ * S₃ + Z₆ * S₂| +
          |e| ^ 2 * |Z₄ * S₅ + Z₅ * S₄ + Z₆ * S₃| +
          |e| ^ 3 * |Z₅ * S₅ + Z₆ * S₄| +
          |e| ^ 4 * |Z₆ * S₅| := by
        have t := (abs_add_le
          ((Z₃ * S₄ + Z₄ * S₃ + Z₅ * S₂ + Z₆ * S₁) +
           e * (Z₃ * S₅ + Z₄ * S₄ + Z₅ * S₃ + Z₆ * S₂) +
           e ^ 2 * (Z₄ * S₅ + Z₅ * S₄ + Z₆ * S₃) +
           e ^ 3 * (Z₅ * S₅ + Z₆ * S₄))
          (e ^ 4 * (Z₆ * S₅))).trans
          (add_le_add ((abs_add_le
            ((Z₃ * S₄ + Z₄ * S₃ + Z₅ * S₂ + Z₆ * S₁) +
             e * (Z₃ * S₅ + Z₄ * S₄ + Z₅ * S₃ + Z₆ * S₂) +
             e ^ 2 * (Z₄ * S₅ + Z₅ * S₄ + Z₆ * S₃))
            (e ^ 3 * (Z₅ * S₅ + Z₆ * S₄))).trans
            (add_le_add ((abs_add_le
              ((Z₃ * S₄ + Z₄ * S₃ + Z₅ * S₂ + Z₆ * S₁) +
               e * (Z₃ * S₅ + Z₄ * S₄ + Z₅ * S₃ + Z₆ * S₂))
              (e ^ 2 * (Z₄ * S₅ + Z₅ * S₄ + Z₆ * S₃))).trans
              (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)) le_rfl)
        simpa only [abs_mul, abs_pow] using t
      calc _ ≤ (|Z₃| * |S₄| + |Z₄| * |S₃| + |Z₅| * |S₂| + |Z₆| * |S₁|) +
            |e| * (|Z₃| * |S₅| + |Z₄| * |S₄| + |Z₅| * |S₃| + |Z₆| * |S₂|) +
            |e| ^ 2 * (|Z₄| * |S₅| + |Z₅| * |S₄| + |Z₆| * |S₃|) +
            |e| ^ 3 * (|Z₅| * |S₅| + |Z₆| * |S₄|) +
            |e| ^ 4 * (|Z₆| * |S₅|) := by
              refine htr.trans ?_; gcongr
        _ ≤ (|Z₃| * |S₄| + |Z₄| * |S₃| + |Z₅| * |S₂| + |Z₆| * |S₁|) +
            1 * (|Z₃| * |S₅| + |Z₄| * |S₄| + |Z₅| * |S₃| + |Z₆| * |S₂|) +
            1 * (|Z₄| * |S₅| + |Z₅| * |S₄| + |Z₆| * |S₃|) +
            1 * (|Z₅| * |S₅| + |Z₆| * |S₄|) +
            1 * (|Z₆| * |S₅|) := by gcongr
        _ ≤ (|Z₃| + |Z₄| + |Z₅| + |Z₆|) * M_S := by
            dsimp only [M_S]
            nlinarith only [abs_nonneg Z₃, abs_nonneg Z₄, abs_nonneg Z₅, abs_nonneg Z₆,
              abs_nonneg S₁, abs_nonneg S₂, abs_nonneg S₃, abs_nonneg S₄, abs_nonneg S₅]
    calc 2 * (|e| ^ 7 * _) ≤ 2 * (|e| ^ 7 * ((|Z₃| + |Z₄| + |Z₅| + |Z₆|) * M_S)) := by gcongr
      _ = 2 * (|Z₃| + |Z₄| + |Z₅| + |Z₆|) * M_S * |e| ^ 7 := by ring
  dsimp only [Z₃, Z₄, Z₅, Z₆, Z]
  rw [hid, abs_div]
  have hnum : |(e - Z) * ((d₀ + d₁) - 2 * P_S) - 2 * (g₀ - P_g) + 2 * ((e - Z) * P_S - P_g)| ≤
      scalarStage3Const a₂ a₃ a₄ a₅ a₆ C_d₁ * |e| ^ 7 := by
    calc _ ≤ |e - Z| * |(d₀ + d₁) - 2 * P_S| + 2 * |g₀ - P_g| + 2 * |(e - Z) * P_S - P_g| := by
          have t := (abs_add_le ((e - Z) * ((d₀ + d₁) - 2 * P_S) - 2 * (g₀ - P_g))
            (2 * ((e - Z) * P_S - P_g))).trans
            (add_le_add (abs_sub _ _) le_rfl)
          simpa only [abs_mul, Nat.abs_ofNat] using t
      _ ≤ ((1 + M_Z) * |e|) * ((2 * C_d₁ + 3 * |a₃| * Y₃ ^ 2) * |e| ^ 6) +
            2 * (C_d₁ * |e| ^ 7) + 2 * (|Z₃| + |Z₄| + |Z₅| + |Z₆|) * M_S * |e| ^ 7 := by gcongr
      _ = scalarStage3Const a₂ a₃ a₄ a₅ a₆ C_d₁ * |e| ^ 7 := by
          dsimp only [scalarStage3Const]; ring
  exact (div_le_div₀ (mul_nonneg (scalarStage3Const_nonneg hC) (pow_nonneg (abs_nonneg e) 7))
    hnum zero_lt_one hsum_one).trans (by simp)

lemma scalar_stage4_gz_bound
    {a₂ a₃ a₄ a₅ a₆ C₁ K_z e z g_z : ℝ}
    (hC₁ : 0 ≤ C₁) (hKz : 0 ≤ K_z) (he1 : |e| ≤ 1) (hz1 : |z| ≤ 1)
    (hgz_6 : |g_z - (z + a₂ * z ^ 2 + a₃ * z ^ 3 + a₄ * z ^ 4 + a₅ * z ^ 5)| ≤ C₁ * |z| ^ 6)
    (hz_sub : |z - (((1 / 2 : ℝ) * a₃ + a₂ ^ 2) * e ^ 3 +
      (a₄ + (3 / 2 : ℝ) * a₂ * a₃ - 3 * a₂ ^ 3) * e ^ 4 +
      ((3 / 2 : ℝ) * a₅ + 2 * a₂ * a₄ - (3 / 4 : ℝ) * a₃ ^ 2 -
        9 * a₂ ^ 2 * a₃ + 6 * a₂ ^ 4) * e ^ 5 +
      scalarStageZ6 a₂ a₃ a₄ a₅ a₆ * e ^ 6)| ≤ K_z * |e| ^ 7)
    (hz_norm : |z| ≤ (|(1 / 2 : ℝ) * a₃ + a₂ ^ 2| +
      |a₄ + (3 / 2 : ℝ) * a₂ * a₃ - 3 * a₂ ^ 3| +
      |(3 / 2 : ℝ) * a₅ + 2 * a₂ * a₄ - (3 / 4 : ℝ) * a₃ ^ 2 -
        9 * a₂ ^ 2 * a₃ + 6 * a₂ ^ 4| +
      |scalarStageZ6 a₂ a₃ a₄ a₅ a₆| + K_z + 1) * |e| ^ 3) :
    let Z₃ := (1 / 2 : ℝ) * a₃ + a₂ ^ 2
    let Z₄ := a₄ + (3 / 2 : ℝ) * a₂ * a₃ - 3 * a₂ ^ 3
    let Z₅ := (3 / 2 : ℝ) * a₅ + 2 * a₂ * a₄ - (3 / 4 : ℝ) * a₃ ^ 2 -
      9 * a₂ ^ 2 * a₃ + 6 * a₂ ^ 4
    let Z₆ := scalarStageZ6 a₂ a₃ a₄ a₅ a₆
    let C_z := |Z₃| + |Z₄| + |Z₅| + |Z₆| + K_z + 1
    let M_Z456 := |Z₄| + |Z₅| + |Z₆|
    let K_gz := (C₁ + |a₃| + |a₄| + |a₅|) * C_z ^ 3 + K_z +
      |a₂| * (K_z * (C_z + |Z₃| + M_Z456) + 2 * |Z₃| * M_Z456 + M_Z456 ^ 2)
    |g_z - (Z₃ * e ^ 3 + Z₄ * e ^ 4 + Z₅ * e ^ 5 + (Z₆ + a₂ * Z₃ ^ 2) * e ^ 6)| ≤
      K_gz * |e| ^ 7 := by
  intro Z₃ Z₄ Z₅ Z₆ C_z M_Z456 K_gz
  let P_Z := Z₃ * e ^ 3 + Z₄ * e ^ 4 + Z₅ * e ^ 5 + Z₆ * e ^ 6
  have h0 : 0 ≤ |e| := abs_nonneg e
  have hz0 : 0 ≤ |z| := abs_nonneg z
  have hp4_3 : |e| ^ 4 ≤ |e| ^ 3 := pow_le_pow_of_le_one h0 he1 (by decide)
  have hp5_4 : |e| ^ 5 ≤ |e| ^ 4 := pow_le_pow_of_le_one h0 he1 (by decide)
  have hp6_5 : |e| ^ 6 ≤ |e| ^ 5 := pow_le_pow_of_le_one h0 he1 (by decide)
  have hgz3 : |g_z - (z + a₂ * z ^ 2)| ≤ (C₁ + |a₃| + |a₄| + |a₅|) * C_z ^ 3 * |e| ^ 7 := by
    have hsp : g_z - (z + a₂ * z ^ 2) =
        (g_z - (z + a₂ * z ^ 2 + a₃ * z ^ 3 + a₄ * z ^ 4 + a₅ * z ^ 5)) +
          (a₃ * z ^ 3 + a₄ * z ^ 4 + a₅ * z ^ 5) := by ring
    have hzp4 : |z| ^ 4 ≤ |z| ^ 3 := pow_le_pow_of_le_one hz0 hz1 (by decide)
    have hzp5 : |z| ^ 5 ≤ |z| ^ 3 := pow_le_pow_of_le_one hz0 hz1 (by decide)
    have hzp6 : |z| ^ 6 ≤ |z| ^ 3 := pow_le_pow_of_le_one hz0 hz1 (by decide)
    have hz_e7 : |z| ^ 3 ≤ C_z ^ 3 * |e| ^ 7 := by
      have hp9 : |e| ^ 9 ≤ |e| ^ 7 := pow_le_pow_of_le_one h0 he1 (by decide)
      calc |z| ^ 3 ≤ (C_z * |e| ^ 3) ^ 3 := by gcongr
        _ = C_z ^ 3 * |e| ^ 9 := by ring
        _ ≤ C_z ^ 3 * |e| ^ 7 := by gcongr
    calc |g_z - (z + a₂ * z ^ 2)|
        ≤ C₁ * |z| ^ 6 + (|a₃| * |z| ^ 3 + |a₄| * |z| ^ 4 + |a₅| * |z| ^ 5) := by
          rw [hsp]
          have htri := (abs_add_le
            (g_z - (z + a₂ * z ^ 2 + a₃ * z ^ 3 + a₄ * z ^ 4 + a₅ * z ^ 5))
            (a₃ * z ^ 3 + a₄ * z ^ 4 + a₅ * z ^ 5)).trans
            (add_le_add hgz_6 ((abs_add_le (a₃ * z ^ 3 + a₄ * z ^ 4) (a₅ * z ^ 5)).trans
              (add_le_add (abs_add_le (a₃ * z ^ 3) (a₄ * z ^ 4)) le_rfl)))
          simp only [abs_mul, abs_pow] at htri; exact htri
      _ ≤ (C₁ + |a₃| + |a₄| + |a₅|) * |z| ^ 3 := by
          nlinarith only [hzp4, hzp5, hzp6, hC₁, abs_nonneg a₃, abs_nonneg a₄, abs_nonneg a₅]
      _ ≤ (C₁ + |a₃| + |a₄| + |a₅|) * (C_z ^ 3 * |e| ^ 7) := by gcongr
      _ = (C₁ + |a₃| + |a₄| + |a₅|) * C_z ^ 3 * |e| ^ 7 := by ring
  have hsplit_gz : (z + a₂ * z ^ 2) -
      (Z₃ * e ^ 3 + Z₄ * e ^ 4 + Z₅ * e ^ 5 + (Z₆ + a₂ * Z₃ ^ 2) * e ^ 6) =
      (z - P_Z) + a₂ * (z - P_Z) * (z + P_Z) +
      a₂ * (e ^ 7 * (2 * Z₃ * (Z₄ + Z₅ * e + Z₆ * e ^ 2) +
        (Z₄ + Z₅ * e + Z₆ * e ^ 2) ^ 2 * e)) := by dsimp only [P_Z]; ring
  have htri := (abs_add_le ((z - P_Z) + a₂ * (z - P_Z) * (z + P_Z))
    (a₂ * (e ^ 7 * (2 * Z₃ * (Z₄ + Z₅ * e + Z₆ * e ^ 2) +
      (Z₄ + Z₅ * e + Z₆ * e ^ 2) ^ 2 * e)))).trans
    (add_le_add (abs_add_le (z - P_Z) (a₂ * (z - P_Z) * (z + P_Z))) le_rfl)
  have hb_zPZ : |a₂ * (z - P_Z) * (z + P_Z)| ≤
      |a₂| * K_z * (C_z + |Z₃| + M_Z456) * |e| ^ 7 := by
    simp only [abs_mul]
    have hzPZ : |z + P_Z| ≤ C_z + |Z₃| + M_Z456 := by
      have hPZ : |P_Z| ≤ (|Z₃| + M_Z456) * |e| ^ 3 := by
        dsimp only [P_Z, M_Z456]
        have ht := (abs_add_le (Z₃ * e ^ 3 + Z₄ * e ^ 4 + Z₅ * e ^ 5) (Z₆ * e ^ 6)).trans
          (add_le_add ((abs_add_le (Z₃ * e ^ 3 + Z₄ * e ^ 4) (Z₅ * e ^ 5)).trans
            (add_le_add (abs_add_le (Z₃ * e ^ 3) (Z₄ * e ^ 4)) le_rfl)) le_rfl)
        simp only [abs_mul, abs_pow] at ht
        nlinarith only [ht, hp4_3, hp5_4, hp6_5, abs_nonneg Z₃, abs_nonneg Z₄, abs_nonneg Z₅,
          abs_nonneg Z₆]
      have he3_1 : |e| ^ 3 ≤ 1 := pow_le_one₀ h0 he1
      calc _ ≤ |z| + |P_Z| := abs_add_le _ _
        _ ≤ C_z * 1 + (|Z₃| + M_Z456) * 1 := by
            nlinarith only [hz_norm, hPZ, he3_1, show 0 ≤ C_z by positivity,
              show 0 ≤ |Z₃| + M_Z456 by positivity]
        _ = C_z + |Z₃| + M_Z456 := by dsimp only [C_z]; ring
    calc _ ≤ |a₂| * (K_z * |e| ^ 7) * (C_z + |Z₃| + M_Z456) := by gcongr
      _ = _ := by ring
  have hb_tail : |a₂ * (e ^ 7 * (2 * Z₃ * (Z₄ + Z₅ * e + Z₆ * e ^ 2) +
        (Z₄ + Z₅ * e + Z₆ * e ^ 2) ^ 2 * e))| ≤
      |a₂| * (2 * |Z₃| * M_Z456 + M_Z456 ^ 2) * |e| ^ 7 := by
    simp only [abs_mul, abs_pow]
    have h456 : |Z₄ + Z₅ * e + Z₆ * e ^ 2| ≤ M_Z456 := by
      dsimp only [M_Z456]
      have ht := (abs_add_le (Z₄ + Z₅ * e) (Z₆ * e ^ 2)).trans
        (add_le_add (abs_add_le _ _) le_rfl)
      simp only [abs_mul, abs_pow] at ht
      have he2_1 : |e| ^ 2 ≤ 1 := pow_le_one₀ h0 he1
      nlinarith only [ht, he1, he2_1, abs_nonneg Z₅, abs_nonneg Z₆]
    have hmid : |2 * Z₃ * (Z₄ + Z₅ * e + Z₆ * e ^ 2) + (Z₄ + Z₅ * e + Z₆ * e ^ 2) ^ 2 * e| ≤
        2 * |Z₃| * M_Z456 + M_Z456 ^ 2 := by
      have ht := abs_add_le (2 * Z₃ * (Z₄ + Z₅ * e + Z₆ * e ^ 2))
        ((Z₄ + Z₅ * e + Z₆ * e ^ 2) ^ 2 * e)
      simp only [abs_mul, abs_pow, Nat.abs_ofNat] at ht
      have ha : 2 * |Z₃| * |Z₄ + Z₅ * e + Z₆ * e ^ 2| ≤ 2 * |Z₃| * M_Z456 := by gcongr
      have hb : |Z₄ + Z₅ * e + Z₆ * e ^ 2| ^ 2 * |e| ≤ M_Z456 ^ 2 * 1 := by gcongr
      linarith
    calc |a₂| * (|e| ^ 7 * |2 * Z₃ * (Z₄ + Z₅ * e + Z₆ * e ^ 2) +
            (Z₄ + Z₅ * e + Z₆ * e ^ 2) ^ 2 * e|)
        ≤ |a₂| * (|e| ^ 7 * (2 * |Z₃| * M_Z456 + M_Z456 ^ 2)) := by gcongr
      _ = _ := by ring
  have hsp2 : g_z - (Z₃ * e ^ 3 + Z₄ * e ^ 4 + Z₅ * e ^ 5 + (Z₆ + a₂ * Z₃ ^ 2) * e ^ 6) =
      (g_z - (z + a₂ * z ^ 2)) + ((z + a₂ * z ^ 2) -
        (Z₃ * e ^ 3 + Z₄ * e ^ 4 + Z₅ * e ^ 5 + (Z₆ + a₂ * Z₃ ^ 2) * e ^ 6)) := by ring
  rw [hsp2, hsplit_gz]
  have htri0 := abs_add_le (g_z - (z + a₂ * z ^ 2))
    ((z - P_Z) + a₂ * (z - P_Z) * (z + P_Z) +
      a₂ * (e ^ 7 * (2 * Z₃ * (Z₄ + Z₅ * e + Z₆ * e ^ 2) +
        (Z₄ + Z₅ * e + Z₆ * e ^ 2) ^ 2 * e)))
  dsimp only [K_gz]; linarith

/-- Bounding constant for the Stage 4 final three-point update. -/
noncomputable def scalarStage4Const (a₂ a₃ a₄ a₅ Z₆ C_d₁ K_z K_gz : ℝ) : ℝ :=
  let M₃ := 2 * a₂ * a₃ - 2 * a₂ ^ 3
  let Z₃ := (1 / 2 : ℝ) * a₃ + a₂ ^ 2
  let Z₄ := a₄ + (3 / 2 : ℝ) * a₂ * a₃ - 3 * a₂ ^ 3
  let Z₅ := (3 / 2 : ℝ) * a₅ + 2 * a₂ * a₄ - (3 / 4 : ℝ) * a₃ ^ 2 -
    9 * a₂ ^ 2 * a₃ + 6 * a₂ ^ 4
  let R_D0 := 6 * a₂ * (4 * a₂ * a₃ - 4 * a₂ ^ 3) +
    (6 * a₂ ^ 2 - 3 * a₃) * (3 * a₃) - 16 * a₂ * a₄
  let R_D1 := 3 * a₃ * (12 * a₂ * a₃ - 12 * a₂ ^ 3 - 4 * a₄) + 4 * a₄ * (6 * a₂ ^ 2 - 3 * a₃)
  let R_D2 := 4 * a₄ * (12 * a₂ * a₃ - 12 * a₂ ^ 3 - 4 * a₄)
  let B_d0 := 1 + 2 * |a₂| + 3 * |a₃| + 4 * |a₄| + C_d₁
  let B_diff := 2 + 2 * |a₂| + |6 * a₂ ^ 2 - 3 * a₃| + |12 * a₂ * a₃ - 12 * a₂ ^ 3 - 4 * a₄|
  let B_D4 := 4 * C_d₁ * B_d0 + B_diff * C_d₁ + |R_D0| + |R_D1| + |R_D2|
  let B_ND4 := 2 * C_d₁ + |M₃| * (2 * |a₂| + |2 * a₂ ^ 2 + 3 * a₃| + 4 * |a₄|) +
    (1 + |M₃|) * B_D4
  let B_gz3 := |Z₃| + |Z₄| + |Z₅| + |Z₆ + a₂ * Z₃ ^ 2| + K_gz
  K_z + (1 + |M₃|) * K_gz + 4 * B_ND4 * B_gz3 +
    |M₃| * (|Z₄| + |Z₅| + |Z₆ + a₂ * Z₃ ^ 2|)

lemma scalarStage4Const_nonneg {a₂ a₃ a₄ a₅ Z₆ C_d₁ K_z K_gz : ℝ}
    (hCd₁ : 0 ≤ C_d₁) (hKz : 0 ≤ K_z) (hKgz : 0 ≤ K_gz) :
    0 ≤ scalarStage4Const a₂ a₃ a₄ a₅ Z₆ C_d₁ K_z K_gz := by
  dsimp only [scalarStage4Const]; positivity

lemma scalar_stage4_final_bound
    {a₂ a₃ a₄ a₅ Z₆ e d₀ d₁ z g_z C_d₁ K_z K_gz : ℝ}
    (hCd₁ : 0 ≤ C_d₁) (hKgz : 0 ≤ K_gz) (he1 : |e| ≤ 1)
    (hd₀_half : 1 / 2 ≤ |d₀|) (hdiff_half : 1 / 2 ≤ |3 * d₁ - d₀|)
    (hd0_4 : |d₀ - (1 + 2 * a₂ * e + 3 * a₃ * e ^ 2 + 4 * a₄ * e ^ 3)| ≤ C_d₁ * |e| ^ 4)
    (hd1_4 : |d₁ - (1 + 2 * a₂ ^ 2 * e ^ 2 + (4 * a₂ * a₃ - 4 * a₂ ^ 3) * e ^ 3)| ≤
      C_d₁ * |e| ^ 4)
    (hz_7 : |z - (((1 / 2 : ℝ) * a₃ + a₂ ^ 2) * e ^ 3 +
      (a₄ + (3 / 2 : ℝ) * a₂ * a₃ - 3 * a₂ ^ 3) * e ^ 4 +
      ((3 / 2 : ℝ) * a₅ + 2 * a₂ * a₄ - (3 / 4 : ℝ) * a₃ ^ 2 -
        9 * a₂ ^ 2 * a₃ + 6 * a₂ ^ 4) * e ^ 5 + Z₆ * e ^ 6)| ≤ K_z * |e| ^ 7)
    (hgz_7 : |g_z - (((1 / 2 : ℝ) * a₃ + a₂ ^ 2) * e ^ 3 +
      (a₄ + (3 / 2 : ℝ) * a₂ * a₃ - 3 * a₂ ^ 3) * e ^ 4 +
      ((3 / 2 : ℝ) * a₅ + 2 * a₂ * a₄ - (3 / 4 : ℝ) * a₃ ^ 2 -
        9 * a₂ ^ 2 * a₃ + 6 * a₂ ^ 4) * e ^ 5 +
      (Z₆ + a₂ * ((1 / 2 : ℝ) * a₃ + a₂ ^ 2) ^ 2) * e ^ 6)| ≤ K_gz * |e| ^ 7) :
    |(z - ((d₀ + d₁) / (3 * d₁ - d₀)) * (g_z / d₀)) -
      (a₂ ^ 5 - 2 * a₂ ^ 3 * a₃ - (5 / 4 : ℝ) * a₂ * a₃ ^ 2) * e ^ 6| ≤
      scalarStage4Const a₂ a₃ a₄ a₅ Z₆ C_d₁ K_z K_gz * |e| ^ 7 := by
  let P_d0 := 1 + 2 * a₂ * e + 3 * a₃ * e ^ 2 + 4 * a₄ * e ^ 3
  let P_d1 := 1 + 2 * a₂ ^ 2 * e ^ 2 + (4 * a₂ * a₃ - 4 * a₂ ^ 3) * e ^ 3
  let P_D := 2 + 2 * a₂ * e + (2 * a₂ ^ 2 + 3 * a₃) * e ^ 2 + 4 * a₄ * e ^ 3
  let M₃ := 2 * a₂ * a₃ - 2 * a₂ ^ 3
  let P_M := 1 + M₃ * e ^ 3
  let Z₃ := (1 / 2 : ℝ) * a₃ + a₂ ^ 2
  let Z₄ := a₄ + (3 / 2 : ℝ) * a₂ * a₃ - 3 * a₂ ^ 3
  let Z₅ := (3 / 2 : ℝ) * a₅ + 2 * a₂ * a₄ - (3 / 4 : ℝ) * a₃ ^ 2 -
    9 * a₂ ^ 2 * a₃ + 6 * a₂ ^ 4
  let P_Z := Z₃ * e ^ 3 + Z₄ * e ^ 4 + Z₅ * e ^ 5 + Z₆ * e ^ 6
  let P_gz := Z₃ * e ^ 3 + Z₄ * e ^ 4 + Z₅ * e ^ 5 + (Z₆ + a₂ * Z₃ ^ 2) * e ^ 6
  let c₆ := a₂ ^ 5 - 2 * a₂ ^ 3 * a₃ - (5 / 4 : ℝ) * a₂ * a₃ ^ 2
  let R_D0 := 6 * a₂ * (4 * a₂ * a₃ - 4 * a₂ ^ 3) +
    (6 * a₂ ^ 2 - 3 * a₃) * (3 * a₃) - 16 * a₂ * a₄
  let R_D1 := 3 * a₃ * (12 * a₂ * a₃ - 12 * a₂ ^ 3 - 4 * a₄) + 4 * a₄ * (6 * a₂ ^ 2 - 3 * a₃)
  let R_D2 := 4 * a₄ * (12 * a₂ * a₃ - 12 * a₂ ^ 3 - 4 * a₄)
  let B_d0 := 1 + 2 * |a₂| + 3 * |a₃| + 4 * |a₄| + C_d₁
  let B_diff := 2 + 2 * |a₂| + |6 * a₂ ^ 2 - 3 * a₃| + |12 * a₂ * a₃ - 12 * a₂ ^ 3 - 4 * a₄|
  let B_D4 := 4 * C_d₁ * B_d0 + B_diff * C_d₁ + |R_D0| + |R_D1| + |R_D2|
  let B_ND4 := 2 * C_d₁ + |M₃| * (2 * |a₂| + |2 * a₂ ^ 2 + 3 * a₃| + 4 * |a₄|) +
    (1 + |M₃|) * B_D4
  let B_gz3 := |Z₃| + |Z₄| + |Z₅| + |Z₆ + a₂ * Z₃ ^ 2| + K_gz
  have h0 : 0 ≤ |e| := abs_nonneg e
  have hp1 : |e| ≤ 1 := he1
  have hp2 : |e| ^ 2 ≤ 1 := pow_le_one₀ h0 he1
  have hp3 : |e| ^ 3 ≤ 1 := pow_le_one₀ h0 he1
  have hd0_ne : d₀ ≠ 0 := by intro h; rw [h, abs_zero] at hd₀_half; linarith
  have hdiff_ne : 3 * d₁ - d₀ ≠ 0 := by intro h; rw [h, abs_zero] at hdiff_half; linarith
  let D := (3 * d₁ - d₀) * d₀
  have hD_quarter : 1 / 4 ≤ |D| := by
    dsimp only [D]; rw [abs_mul]
    calc (1 / 4 : ℝ) = (1 / 2) * (1 / 2) := by norm_num
      _ ≤ |3 * d₁ - d₀| * |d₀| := mul_le_mul hdiff_half hd₀_half (by norm_num) (by positivity)
  have hD_ne : D ≠ 0 := by intro h; rw [h, abs_zero] at hD_quarter; linarith
  have hd0_abs : |d₀| ≤ B_d0 := by
    have hP : |P_d0| ≤ 1 + 2 * |a₂| + 3 * |a₃| + 4 * |a₄| := by
      dsimp only [P_d0]
      have htri := (abs_add_le (1 + 2 * a₂ * e + 3 * a₃ * e ^ 2) (4 * a₄ * e ^ 3)).trans
        (add_le_add ((abs_add_le (1 + 2 * a₂ * e) (3 * a₃ * e ^ 2)).trans
          (add_le_add (abs_add_le 1 (2 * a₂ * e)) le_rfl)) le_rfl)
      simp only [abs_one, abs_mul, abs_pow, Nat.abs_ofNat] at htri
      nlinarith only [htri, hp1, hp2, hp3, abs_nonneg a₂, abs_nonneg a₃, abs_nonneg a₄]
    have hp4 : |e| ^ 4 ≤ 1 := pow_le_one₀ h0 he1
    calc |d₀| = |(d₀ - P_d0) + P_d0| := by ring_nf
      _ ≤ |d₀ - P_d0| + |P_d0| := abs_add_le _ _
      _ ≤ C_d₁ * |e| ^ 4 + (1 + 2 * |a₂| + 3 * |a₃| + 4 * |a₄|) := add_le_add hd0_4 hP
      _ ≤ B_d0 := by dsimp only [B_d0]; nlinarith only [hp4, hCd₁]
  have h3P : |3 * P_d1 - P_d0| ≤ B_diff := by
    have hsp : 3 * P_d1 - P_d0 = 2 - 2 * a₂ * e + (6 * a₂ ^ 2 - 3 * a₃) * e ^ 2 +
        (12 * a₂ * a₃ - 12 * a₂ ^ 3 - 4 * a₄) * e ^ 3 := by
      dsimp only [P_d1, P_d0]; ring
    rw [hsp]
    have htri := (abs_add_le (2 - 2 * a₂ * e + (6 * a₂ ^ 2 - 3 * a₃) * e ^ 2)
      ((12 * a₂ * a₃ - 12 * a₂ ^ 3 - 4 * a₄) * e ^ 3)).trans
      (add_le_add ((abs_add_le (2 - 2 * a₂ * e) ((6 * a₂ ^ 2 - 3 * a₃) * e ^ 2)).trans
        (add_le_add (abs_sub 2 (2 * a₂ * e)) le_rfl)) le_rfl)
    simp only [abs_mul, abs_pow, Nat.abs_ofNat] at htri
    dsimp only [B_diff]
    nlinarith only [htri, hp1, hp2, hp3, abs_nonneg a₂,
      abs_nonneg (6 * a₂ ^ 2 - 3 * a₃), abs_nonneg (12 * a₂ * a₃ - 12 * a₂ ^ 3 - 4 * a₄)]
  have hD_rem : |D - P_D| ≤ B_D4 * |e| ^ 4 := by
    have hsplit : D - P_D = (3 * (d₁ - P_d1) - (d₀ - P_d0)) * d₀ +
        (3 * P_d1 - P_d0) * (d₀ - P_d0) +
        e ^ 4 * (R_D0 + R_D1 * e + R_D2 * e ^ 2) := by
      dsimp only [D, P_d1, P_d0, P_D, R_D0, R_D1, R_D2]; ring
    have hR : |R_D0 + R_D1 * e + R_D2 * e ^ 2| ≤ |R_D0| + |R_D1| + |R_D2| := by
      have htri := (abs_add_le (R_D0 + R_D1 * e) (R_D2 * e ^ 2)).trans
        (add_le_add (abs_add_le R_D0 (R_D1 * e)) le_rfl)
      simp only [abs_mul, abs_pow] at htri
      nlinarith only [htri, hp1, hp2, abs_nonneg R_D1, abs_nonneg R_D2]
    rw [hsplit]
    have htri := (abs_add_le ((3 * (d₁ - P_d1) - (d₀ - P_d0)) * d₀ +
        (3 * P_d1 - P_d0) * (d₀ - P_d0))
      (e ^ 4 * (R_D0 + R_D1 * e + R_D2 * e ^ 2))).trans
      (add_le_add (abs_add_le ((3 * (d₁ - P_d1) - (d₀ - P_d0)) * d₀)
        ((3 * P_d1 - P_d0) * (d₀ - P_d0))) le_rfl)
    have ht1 : |(3 * (d₁ - P_d1) - (d₀ - P_d0)) * d₀| ≤ 4 * C_d₁ * B_d0 * |e| ^ 4 := by
      rw [abs_mul]
      have hsub : |3 * (d₁ - P_d1) - (d₀ - P_d0)| ≤ 4 * C_d₁ * |e| ^ 4 := by
        calc _ ≤ |3 * (d₁ - P_d1)| + |d₀ - P_d0| := abs_sub _ _
          _ = 3 * |d₁ - P_d1| + |d₀ - P_d0| := by rw [abs_mul, Nat.abs_ofNat]
          _ ≤ 3 * (C_d₁ * |e| ^ 4) + C_d₁ * |e| ^ 4 :=
              add_le_add (mul_le_mul_of_nonneg_left hd1_4 (by norm_num)) hd0_4
          _ = 4 * C_d₁ * |e| ^ 4 := by ring
      calc _ ≤ (4 * C_d₁ * |e| ^ 4) * B_d0 :=
            mul_le_mul hsub hd0_abs (abs_nonneg _) (by positivity)
        _ = 4 * C_d₁ * B_d0 * |e| ^ 4 := by ring
    have ht2 : |(3 * P_d1 - P_d0) * (d₀ - P_d0)| ≤ B_diff * C_d₁ * |e| ^ 4 := by
      rw [abs_mul]
      calc _ ≤ B_diff * (C_d₁ * |e| ^ 4) :=
            mul_le_mul h3P hd0_4 (abs_nonneg _) (by positivity)
        _ = B_diff * C_d₁ * |e| ^ 4 := by ring
    have ht3 : |e ^ 4 * (R_D0 + R_D1 * e + R_D2 * e ^ 2)| ≤
        (|R_D0| + |R_D1| + |R_D2|) * |e| ^ 4 := by
      rw [abs_mul, abs_pow]; nlinarith only [hR, pow_nonneg h0 4]
    dsimp only [B_D4]; linarith
  have hPM_abs : |P_M| ≤ 1 + |M₃| := by
    dsimp only [P_M]
    calc _ ≤ |1| + |M₃ * e ^ 3| := abs_add_le _ _
      _ ≤ 1 + |M₃| * 1 := by rw [abs_one, abs_mul, abs_pow]; gcongr
      _ = 1 + |M₃| := by ring
  have hND_rem : |(d₀ + d₁) - P_M * D| ≤ B_ND4 * |e| ^ 4 := by
    have hsplit : (d₀ + d₁) - P_M * D = (d₀ - P_d0) + (d₁ - P_d1) -
        e ^ 4 * (M₃ * (2 * a₂ + (2 * a₂ ^ 2 + 3 * a₃) * e + 4 * a₄ * e ^ 2)) -
        P_M * (D - P_D) := by
      dsimp only [P_d0, P_d1, P_M, P_D, M₃]; ring
    have hmid : |e ^ 4 * (M₃ * (2 * a₂ + (2 * a₂ ^ 2 + 3 * a₃) * e + 4 * a₄ * e ^ 2))| ≤
        |M₃| * (2 * |a₂| + |2 * a₂ ^ 2 + 3 * a₃| + 4 * |a₄|) * |e| ^ 4 := by
      rw [abs_mul, abs_pow, abs_mul]
      have htri := (abs_add_le (2 * a₂ + (2 * a₂ ^ 2 + 3 * a₃) * e) (4 * a₄ * e ^ 2)).trans
        (add_le_add (abs_add_le _ _) le_rfl)
      simp only [abs_mul, abs_pow, Nat.abs_ofNat] at htri
      have hpoly_le : |2 * a₂ + (2 * a₂ ^ 2 + 3 * a₃) * e + 4 * a₄ * e ^ 2| ≤
          2 * |a₂| + |2 * a₂ ^ 2 + 3 * a₃| + 4 * |a₄| := by
        nlinarith only [htri, hp1, hp2, abs_nonneg a₂, abs_nonneg (2 * a₂ ^ 2 + 3 * a₃),
          abs_nonneg a₄]
      calc |e| ^ 4 * (|M₃| * |2 * a₂ + (2 * a₂ ^ 2 + 3 * a₃) * e + 4 * a₄ * e ^ 2|)
          ≤ |e| ^ 4 * (|M₃| * (2 * |a₂| + |2 * a₂ ^ 2 + 3 * a₃| + 4 * |a₄|)) := by gcongr
        _ = _ := by ring
    rw [hsplit]
    have htri := (abs_sub (_ : ℝ) (P_M * (D - P_D))).trans (add_le_add
      ((abs_sub ((d₀ - P_d0) + (d₁ - P_d1))
        (e ^ 4 * (M₃ * (2 * a₂ + (2 * a₂ ^ 2 + 3 * a₃) * e + 4 * a₄ * e ^ 2)))).trans
        (add_le_add (abs_add_le (d₀ - P_d0) (d₁ - P_d1)) le_rfl)) le_rfl)
    have hp_prod : |P_M * (D - P_D)| ≤ (1 + |M₃|) * B_D4 * |e| ^ 4 := by
      rw [abs_mul]
      calc _ ≤ (1 + |M₃|) * (B_D4 * |e| ^ 4) :=
            mul_le_mul hPM_abs hD_rem (abs_nonneg _) (by positivity)
        _ = _ := by ring
    dsimp only [B_ND4]; linarith
  have hgz_abs : |g_z| ≤ B_gz3 * |e| ^ 3 := by
    have hp4 : |e| ^ 4 ≤ |e| ^ 3 := pow_le_pow_of_le_one h0 he1 (by decide)
    have hp5 : |e| ^ 5 ≤ |e| ^ 3 := pow_le_pow_of_le_one h0 he1 (by decide)
    have hp6 : |e| ^ 6 ≤ |e| ^ 3 := pow_le_pow_of_le_one h0 he1 (by decide)
    have hp7 : |e| ^ 7 ≤ |e| ^ 3 := pow_le_pow_of_le_one h0 he1 (by decide)
    have hP : |P_gz| ≤ (|Z₃| + |Z₄| + |Z₅| + |Z₆ + a₂ * Z₃ ^ 2|) * |e| ^ 3 := by
      dsimp only [P_gz]
      have htri := (abs_add_le (Z₃ * e ^ 3 + Z₄ * e ^ 4 + Z₅ * e ^ 5)
        ((Z₆ + a₂ * Z₃ ^ 2) * e ^ 6)).trans (add_le_add
        ((abs_add_le (Z₃ * e ^ 3 + Z₄ * e ^ 4) (Z₅ * e ^ 5)).trans
          (add_le_add (abs_add_le (Z₃ * e ^ 3) (Z₄ * e ^ 4)) le_rfl)) le_rfl)
      simp only [abs_mul, abs_pow] at htri
      nlinarith only [htri, hp4, hp5, hp6, abs_nonneg Z₃, abs_nonneg Z₄, abs_nonneg Z₅,
        abs_nonneg (Z₆ + a₂ * Z₃ ^ 2)]
    calc |g_z| = |(g_z - P_gz) + P_gz| := by ring_nf
      _ ≤ |g_z - P_gz| + |P_gz| := abs_add_le _ _
      _ ≤ K_gz * |e| ^ 7 + (|Z₃| + |Z₄| + |Z₅| + |Z₆ + a₂ * Z₃ ^ 2|) * |e| ^ 3 :=
          add_le_add hgz_7 hP
      _ ≤ B_gz3 * |e| ^ 3 := by
          dsimp only [B_gz3]
          nlinarith only [hp7, hKgz]
  have hmain : (z - ((d₀ + d₁) / (3 * d₁ - d₀)) * (g_z / d₀)) - c₆ * e ^ 6 =
      (z - P_Z) - P_M * (g_z - P_gz) - (((d₀ + d₁) - P_M * D) / D) * g_z -
        e ^ 7 * (M₃ * (Z₄ + Z₅ * e + (Z₆ + a₂ * Z₃ ^ 2) * e ^ 2)) := by
    have hdiv : ((d₀ + d₁) / (3 * d₁ - d₀)) * (g_z / d₀) = ((d₀ + d₁) / D) * g_z := by
      dsimp only [D]; field_simp [hd0_ne, hdiff_ne]
    have hpoly_id : P_Z - P_M * P_gz - c₆ * e ^ 6 =
        -e ^ 7 * (M₃ * (Z₄ + Z₅ * e + (Z₆ + a₂ * Z₃ ^ 2) * e ^ 2)) := by
      dsimp only [P_Z, P_M, P_gz, c₆, M₃, Z₃, Z₄, Z₅]; ring
    have hfrac : ((d₀ + d₁) / D) * g_z = P_M * g_z + (((d₀ + d₁) - P_M * D) / D) * g_z := by
      field_simp [hD_ne]; ring
    rw [hdiv, hfrac]
    linarith
  rw [hmain]
  have htri := (abs_sub ((z - P_Z) - P_M * (g_z - P_gz) - (((d₀ + d₁) - P_M * D) / D) * g_z)
    (e ^ 7 * (M₃ * (Z₄ + Z₅ * e + (Z₆ + a₂ * Z₃ ^ 2) * e ^ 2)))).trans
    (add_le_add ((abs_sub ((z - P_Z) - P_M * (g_z - P_gz))
      ((((d₀ + d₁) - P_M * D) / D) * g_z)).trans
      (add_le_add (abs_sub (z - P_Z) (P_M * (g_z - P_gz))) le_rfl)) le_rfl)
  have ht_gz : |P_M * (g_z - P_gz)| ≤ (1 + |M₃|) * K_gz * |e| ^ 7 := by
    rw [abs_mul]
    calc _ ≤ (1 + |M₃|) * (K_gz * |e| ^ 7) :=
          mul_le_mul hPM_abs hgz_7 (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have ht_frac : |(((d₀ + d₁) - P_M * D) / D) * g_z| ≤ 4 * B_ND4 * B_gz3 * |e| ^ 7 := by
    rw [abs_mul, abs_div]
    have hq : |(d₀ + d₁) - P_M * D| / |D| ≤ 4 * B_ND4 * |e| ^ 4 := by
      calc _ ≤ (B_ND4 * |e| ^ 4) / (1 / 4) :=
            div_le_div₀ (by positivity) hND_rem (by norm_num) hD_quarter
        _ = 4 * B_ND4 * |e| ^ 4 := by ring
    calc _ ≤ (4 * B_ND4 * |e| ^ 4) * (B_gz3 * |e| ^ 3) :=
          mul_le_mul hq hgz_abs (abs_nonneg _) (by positivity)
      _ = 4 * B_ND4 * B_gz3 * |e| ^ 7 := by ring
  have ht_tail : |e ^ 7 * (M₃ * (Z₄ + Z₅ * e + (Z₆ + a₂ * Z₃ ^ 2) * e ^ 2))| ≤
      |M₃| * (|Z₄| + |Z₅| + |Z₆ + a₂ * Z₃ ^ 2|) * |e| ^ 7 := by
    rw [abs_mul, abs_pow, abs_mul]
    have htri2 := (abs_add_le (Z₄ + Z₅ * e) ((Z₆ + a₂ * Z₃ ^ 2) * e ^ 2)).trans
      (add_le_add (abs_add_le _ _) le_rfl)
    simp only [abs_mul, abs_pow] at htri2
    have hp_le : |Z₄ + Z₅ * e + (Z₆ + a₂ * Z₃ ^ 2) * e ^ 2| ≤
        |Z₄| + |Z₅| + |Z₆ + a₂ * Z₃ ^ 2| := by
      nlinarith only [htri2, hp1, hp2, abs_nonneg Z₅, abs_nonneg (Z₆ + a₂ * Z₃ ^ 2)]
    calc |e| ^ 7 * (|M₃| * |Z₄ + Z₅ * e + (Z₆ + a₂ * Z₃ ^ 2) * e ^ 2|)
        ≤ |e| ^ 7 * (|M₃| * (|Z₄| + |Z₅| + |Z₆ + a₂ * Z₃ ^ 2|)) := by gcongr
      _ = _ := by ring
  dsimp only [P_Z, Z₃, Z₄, Z₅, scalarStage4Const]
  linarith only [htri, hz_7, ht_gz, ht_frac, ht_tail]

end ScalarOrderSixStages

end Papers.arxiv_2601_15323
