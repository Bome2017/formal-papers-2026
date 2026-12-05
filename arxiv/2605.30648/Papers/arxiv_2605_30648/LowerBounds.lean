module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sharan Vaswani, Yifan Sun, Reza Babanezhad,
   "Convergence of Steepest Descent and Adam under Non-Uniform Smoothness", arXiv:2605.30648
   (v1), https://arxiv.org/abs/2605.30648. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_30648.Defs
public import Papers.arxiv_2605_30648.ModelsAndAlgorithms
public import Papers.arxiv_2605_30648.NUSProperties
public import Papers.arxiv_2605_30648.NUSLogAndLineSearch

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# `Ω(1 / T)` Lower Bounds for Effective-Step-Size Momentum Methods on Logistic Loss

Formalizes `thm:slow` (`Sections/LB.tex`, `Appendix/LB-Proofs.tex`), its four algorithm
instantiations (GD, Heavy-Ball, AdaGrad, AMSGrad), the AMSGrad initial-scaling erratum
counterexample (`Appendix/LB-Proofs.tex:77,84`), and a joint intended-domain non-vacuity witness
for the standing assumptions of `arXiv:2605.30648v1`.
-/

public section

namespace Papers.arxiv_2605_30648

open scoped ENNReal NNReal RealInnerProductSpace BigOperators
open Set Finset

/-! ### 1. Calculus and elementary bounds for the 1D logistic loss -/

section ScalarLogisticCalculus

/-- Derivative of `scalarLogisticLoss θ = ln(1 + exp(-θ))` (`Appendix/LB-Proofs.tex:6`). -/
theorem hasDerivAt_scalarLogisticLoss (θ : ℝ) :
    HasDerivAt scalarLogisticLoss (-(1 + Real.exp θ)⁻¹) θ := by
  rw [show scalarLogisticLoss = fun t : ℝ ↦ Real.log (1 + Real.exp (-t)) from
    funext scalarLogisticLoss_def]
  convert (((hasDerivAt_id' θ).fun_neg.exp).const_add 1).log (by positivity) using 1
  have hexp : Real.exp θ ≠ 0 := (Real.exp_pos θ).ne'
  rw [Real.exp_neg]; field_simp; ring

@[simp] theorem deriv_scalarLogisticLoss (θ : ℝ) :
    deriv scalarLogisticLoss θ = -(1 + Real.exp θ)⁻¹ :=
  (hasDerivAt_scalarLogisticLoss θ).deriv

theorem scalarLogisticLoss_nonneg (θ : ℝ) : 0 ≤ scalarLogisticLoss θ := by
  rw [scalarLogisticLoss_def]; exact Real.log_nonneg (by linarith [Real.exp_pos (-θ)])

/-- Lower bound `exp(-θ) / 2 ≤ ln(1 + exp(-θ))` for `θ ≥ 0` (`Appendix/LB-Proofs.tex:48-50`). -/
theorem scalarLogisticLoss_ge_half_exp_neg {θ : ℝ} (hθ : 0 ≤ θ) :
    Real.exp (-θ) / 2 ≤ scalarLogisticLoss θ := by
  rw [scalarLogisticLoss_def]
  let g : ℝ → ℝ := fun t ↦ Real.log (1 + t) - t / 2
  have hg_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g (1 / (1 + t) - 1 / 2) t := fun t ht ↦
    (((hasDerivAt_id' t).const_add 1).log (by linarith [ht.1])).sub
      ((hasDerivAt_id' t).div_const 2)
  have hg_mono : MonotoneOn g (Icc 0 1) := monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    (fun t ht ↦ (hg_deriv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hg_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    fun t ht ↦ by
      have ht' : t ∈ Icc (0 : ℝ) 1 := interior_subset ht
      rw [(hg_deriv t ht').deriv, one_div, one_div, sub_nonneg,
        inv_le_inv₀ two_pos (by linarith [ht'.1])]; linarith [ht'.2]
  have hx1 : Real.exp (-θ) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hθ)
  have hle := hg_mono ⟨le_rfl, zero_le_one⟩ ⟨(Real.exp_pos (-θ)).le, hx1⟩ (Real.exp_pos (-θ)).le
  simp only [g, add_zero, Real.log_one, zero_div, sub_self] at hle; linarith

/-- Exponential increment bound `exp(c x) - 1 ≤ c exp(c) x` for `c ≥ 0` and `x ∈ [0, 1]`
(`Appendix/LB-Proofs.tex:42`). -/
theorem exp_mul_sub_one_le {c x : ℝ} (hc : 0 ≤ c) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp (c * x) - 1 ≤ c * Real.exp c * x := by
  let h : ℝ → ℝ := fun t ↦ c * Real.exp c * t - (Real.exp (c * t) - 1)
  have hh_deriv (t : ℝ) : HasDerivAt h (c * Real.exp c - Real.exp (c * t) * c) t := by
    have h1 := (hasDerivAt_id' t).const_mul (c * Real.exp c)
    have h2 := (((hasDerivAt_id' t).const_mul c).exp).sub_const 1
    rw [mul_one] at h1 h2; exact h1.sub h2
  have hh_diff : Differentiable ℝ h := fun t ↦ (hh_deriv t).differentiableAt
  have hh_mono : MonotoneOn h (Icc 0 1) := monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    hh_diff.continuous.continuousOn hh_diff.differentiableOn fun t ht ↦ by
      have ht' : t ∈ Icc (0 : ℝ) 1 := interior_subset ht
      rw [(hh_deriv t).deriv]
      nlinarith [Real.exp_le_exp.mpr (by nlinarith [ht'.2] : c * t ≤ c)]
  have hle := hh_mono ⟨le_rfl, zero_le_one⟩ ⟨hx0, hx1⟩ hx0
  simp only [h, mul_zero, Real.exp_zero, sub_self] at hle; linarith

/-- At `β = 0`, `scalarMomentum f 0 θ t = deriv f (θ t)` for `t ≥ 1`. -/
theorem scalarMomentum_zero (f : ℝ → ℝ) (θ : ℕ → ℝ) {t : ℕ} (ht : 1 ≤ t) :
    scalarMomentum f 0 θ t = deriv f (θ t) := by
  rw [scalarMomentum_def, sub_zero, one_mul, Finset.sum_eq_single t]
  · simp
  · intro s hs hne
    simp [zero_pow (Nat.sub_ne_zero_of_lt (lt_of_le_of_ne (Finset.mem_Icc.mp hs).2 hne))]
  · exact fun hnot ↦ False.elim (hnot (Finset.mem_Icc.mpr ⟨ht, le_rfl⟩))

end ScalarLogisticCalculus

/-! ### 2. General `Ω(1 / T)` lower bound (`thm:slow`, `Sections/LB.tex`) -/

section GeneralLowerBound

private lemma sum_Icc_geom {r : ℝ} (t : ℕ) :
    ∑ s ∈ Finset.Icc 1 t, r ^ (t - s) = ∑ j ∈ Finset.range t, r ^ j :=
  Finset.sum_nbij (fun s ↦ t - s)
    (fun _ hs ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hs; omega))
    (fun _ h₁ _ h₂ h ↦ by
      have := Finset.mem_Icc.mp h₁; have := Finset.mem_Icc.mp h₂; dsimp only at h; omega)
    (fun j hj ↦ ⟨t - j, Finset.mem_Icc.mpr ⟨by have := Finset.mem_range.mp hj; omega,
      by have := Finset.mem_range.mp hj; omega⟩,
      by dsimp only; have := Finset.mem_range.mp hj; omega⟩)
    (fun _ _ ↦ rfl)

private lemma neg_scalarMomentum_logistic {β : ℝ} {θ : ℕ → ℝ} (t : ℕ) :
    -scalarMomentum scalarLogisticLoss β θ t =
      (1 - β) * ∑ s ∈ Finset.Icc 1 t, β ^ (t - s) * (1 + Real.exp (θ s))⁻¹ := by
  rw [scalarMomentum_def, ← mul_neg, ← Finset.sum_neg_distrib]
  exact congrArg ((1 - β) * ·) (Finset.sum_congr rfl fun s _ ↦ by
    rw [deriv_scalarLogisticLoss, mul_neg, neg_neg])

private lemma scalarMomentum_logistic_nonpos {β : ℝ} (hβ : β ∈ Set.Ico (0 : ℝ) 1)
    (θ : ℕ → ℝ) (t : ℕ) : scalarMomentum scalarLogisticLoss β θ t ≤ 0 := by
  rw [← neg_nonneg, neg_scalarMomentum_logistic]
  exact mul_nonneg (sub_nonneg.mpr hβ.2.le)
    (Finset.sum_nonneg fun s _ ↦ mul_nonneg (pow_nonneg hβ.1 _) (by positivity))

private lemma trajectory_mono {β : ℝ} {η θ : ℕ → ℝ}
    (htraj : IsEffectiveMomentumTrajectory scalarLogisticLoss β η θ) :
    ∀ s t : ℕ, 1 ≤ s → s ≤ t → θ s ≤ θ t := by
  rcases isEffectiveMomentumTrajectory_iff.mp htraj with ⟨_, hβ, hη_nonneg, _, hstep⟩
  intro s t hs hst; induction hst with
  | refl => exact le_rfl
  | @step m hsm ih =>
    have hm1 := hs.trans hsm
    exact ih.trans (by
      rw [hstep m hm1]; nlinarith [hη_nonneg m hm1, scalarMomentum_logistic_nonpos hβ θ m])

private lemma trajectory_nonneg {β : ℝ} {η θ : ℕ → ℝ}
    (htraj : IsEffectiveMomentumTrajectory scalarLogisticLoss β η θ) {t : ℕ} (ht : 1 ≤ t) :
    0 ≤ θ t := by
  simpa [(isEffectiveMomentumTrajectory_iff.mp htraj).1] using trajectory_mono htraj 1 t le_rfl ht

private lemma neg_scalarMomentum_logistic_le_half {β : ℝ} {η θ : ℕ → ℝ}
    (htraj : IsEffectiveMomentumTrajectory scalarLogisticLoss β η θ) (t : ℕ) :
    -scalarMomentum scalarLogisticLoss β θ t ≤ 1 / 2 := by
  have hβ := (isEffectiveMomentumTrajectory_iff.mp htraj).2.1
  rw [neg_scalarMomentum_logistic]
  have hsum : ∑ s ∈ Finset.Icc 1 t, β ^ (t - s) * (1 + Real.exp (θ s))⁻¹ ≤
      (1 / 2 : ℝ) * ∑ s ∈ Finset.Icc 1 t, β ^ (t - s) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun s hs ↦ ?_
    have hinv : (1 + Real.exp (θ s))⁻¹ ≤ 1 / 2 := by
      have := Real.one_le_exp (trajectory_nonneg htraj (Finset.mem_Icc.mp hs).1)
      rw [one_div, inv_le_inv₀ (by positivity) two_pos]; linarith
    exact (mul_le_mul_of_nonneg_left hinv (pow_nonneg hβ.1 _)).trans_eq (mul_comm _ _)
  have hgeom : (1 - β) * ∑ s ∈ Finset.Icc 1 t, β ^ (t - s) ≤ 1 := by
    rw [sum_Icc_geom, mul_comm, geom_sum_mul_neg]; linarith [pow_nonneg hβ.1 t]
  linarith [mul_le_mul_of_nonneg_left hsum (sub_nonneg.mpr hβ.2.le)]

private lemma trajectory_add_sub_le_half_eta1 {β : ℝ} {η θ : ℕ → ℝ}
    (htraj : IsEffectiveMomentumTrajectory scalarLogisticLoss β η θ)
    {s : ℕ} (hs : 1 ≤ s) (k : ℕ) : θ (s + k) - θ s ≤ (k : ℝ) * (η 1 / 2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rcases isEffectiveMomentumTrajectory_iff.mp htraj with ⟨_, hβ, hη_nonneg, hη_anti, hstep⟩
    have hm := hs.trans (Nat.le_add_right s k)
    have hstep_le : θ (s + k + 1) - θ (s + k) ≤ η 1 / 2 := by
      rw [hstep (s + k) hm, show θ (s + k) - η (s + k) *
        scalarMomentum scalarLogisticLoss β θ (s + k) - θ (s + k) =
        η (s + k) * (-scalarMomentum scalarLogisticLoss β θ (s + k)) by ring]
      exact (mul_le_mul (hη_anti 1 (s + k) le_rfl hm)
        (neg_scalarMomentum_logistic_le_half htraj (s + k))
        (neg_nonneg.mpr (scalarMomentum_logistic_nonpos hβ θ (s + k)))
        (hη_nonneg 1 le_rfl)).trans_eq (by ring)
    rw [← add_assoc]; push_cast; linarith

private lemma logistic_grad_ratio_le_exp {a b : ℝ} (hab : a ≤ b) :
    (1 + Real.exp a)⁻¹ ≤ (1 + Real.exp b)⁻¹ * Real.exp (b - a) := by
  have hprod : 1 + Real.exp b ≤ (1 + Real.exp a) * Real.exp (b - a) := by
    have heq : Real.exp a * Real.exp (b - a) = Real.exp b := by rw [← Real.exp_add]; ring_nf
    nlinarith [Real.one_le_exp (sub_nonneg.mpr hab)]
  simpa [div_eq_inv_mul] using (show (1 + Real.exp a)⁻¹ ≤ Real.exp (b - a) / (1 + Real.exp b) by
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]; linarith)

private lemma beta_mul_exp_half_lt_one {β η₁ : ℝ} (hβ : β ∈ Set.Ico (0 : ℝ) 1)
    (hη₁ : 0 < β → η₁ ≤ Real.log (1 / β)) : β * Real.exp (η₁ / 2) < 1 := by
  rcases eq_or_lt_of_le hβ.1 with rfl | hβ_pos
  · simp
  · have hexp : Real.exp η₁ ≤ 1 / β := by
      have h := Real.exp_le_exp.mpr (hη₁ hβ_pos); rwa [Real.exp_log (one_div_pos.mpr hβ_pos)] at h
    have hdouble : (Real.exp (η₁ / 2)) ^ 2 = Real.exp η₁ := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have hsq : (β * Real.exp (η₁ / 2)) ^ 2 < 1 := by
      calc (β * Real.exp (η₁ / 2)) ^ 2 = β ^ 2 * Real.exp η₁ := by rw [mul_pow, hdouble]
        _ ≤ β ^ 2 * (1 / β) := mul_le_mul_of_nonneg_left hexp (sq_nonneg β)
        _ = β := by field_simp [hβ_pos.ne']
        _ < 1 := hβ.2
    nlinarith [mul_nonneg hβ.1 (Real.exp_pos (η₁ / 2)).le]

/-- Explicit `Ω(1 / T)` lower bound for any effective-step-size momentum trajectory on the 1D
logistic loss, valid uniformly up to and including the boundary `η₁ = ln(1 / β)`. -/
theorem effective_momentum_logistic_lower_bound_half {β : ℝ} {η θ : ℕ → ℝ}
    (htraj : IsEffectiveMomentumTrajectory scalarLogisticLoss β η θ)
    (hη₁ : 0 < β → η 1 ≤ Real.log (1 / β)) :
    let C₀ : ℝ := η 1 * (1 - β) / (1 - β * Real.exp (η 1 / 2))
    ∀ T : ℕ, 1 / (2 * (1 + C₀ * Real.exp C₀ * (T : ℝ))) ≤ scalarLogisticLoss (θ (T + 1)) := by
  intro C₀ T
  rcases isEffectiveMomentumTrajectory_iff.mp htraj with ⟨hθ1, hβ, hη_nonneg, hη_anti, hstep⟩
  set r : ℝ := β * Real.exp (η 1 / 2)
  have h1r : 0 < 1 - r := sub_pos.mpr (beta_mul_exp_half_lt_one hβ hη₁)
  have hC0_nonneg : 0 ≤ C₀ :=
    div_nonneg (mul_nonneg (hη_nonneg 1 le_rfl) (sub_nonneg.mpr hβ.2.le)) h1r.le
  have hmom_bound : ∀ t : ℕ, 1 ≤ t → -scalarMomentum scalarLogisticLoss β θ t ≤
      ((1 - β) / (1 - r)) * (1 + Real.exp (θ t))⁻¹ := fun t ht ↦ by
    rw [neg_scalarMomentum_logistic]
    have hsum : ∑ s ∈ Finset.Icc 1 t, β ^ (t - s) * (1 + Real.exp (θ s))⁻¹ ≤
        (1 + Real.exp (θ t))⁻¹ * ∑ s ∈ Finset.Icc 1 t, r ^ (t - s) := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun s hs ↦ ?_
      rcases Finset.mem_Icc.mp hs with ⟨hs1, hst⟩
      have hdiff : θ t - θ s ≤ ((t - s : ℕ) : ℝ) * (η 1 / 2) := by
        simpa [Nat.add_sub_of_le hst] using trajectory_add_sub_le_half_eta1 htraj hs1 (t - s)
      have hexp : Real.exp (θ t - θ s) ≤ (Real.exp (η 1 / 2)) ^ (t - s) :=
        (Real.exp_le_exp.mpr hdiff).trans_eq (Real.exp_nat_mul (η 1 / 2) (t - s))
      calc β ^ (t - s) * (1 + Real.exp (θ s))⁻¹
          ≤ β ^ (t - s) * ((1 + Real.exp (θ t))⁻¹ * Real.exp (θ t - θ s)) :=
            mul_le_mul_of_nonneg_left
              (logistic_grad_ratio_le_exp (trajectory_mono htraj s t hs1 hst)) (pow_nonneg hβ.1 _)
        _ ≤ β ^ (t - s) * ((1 + Real.exp (θ t))⁻¹ * (Real.exp (η 1 / 2)) ^ (t - s)) := by
            gcongr; exact pow_nonneg hβ.1 _
        _ = (1 + Real.exp (θ t))⁻¹ * (β * Real.exp (η 1 / 2)) ^ (t - s) := by rw [mul_pow]; ring
    have hgeom : ∑ s ∈ Finset.Icc 1 t, r ^ (t - s) ≤ (1 - r)⁻¹ := by
      rw [sum_Icc_geom, ← one_div, le_div_iff₀ h1r, geom_sum_mul_neg]
      linarith [pow_nonneg (mul_nonneg hβ.1 (Real.exp_pos (η 1 / 2)).le) t]
    have hle := hsum.trans (mul_le_mul_of_nonneg_left hgeom (by positivity))
    exact (mul_le_mul_of_nonneg_left hle (sub_nonneg.mpr hβ.2.le)).trans_eq
      (by rw [div_eq_mul_inv]; ring)
  have hexp_step : ∀ t : ℕ, 1 ≤ t →
      Real.exp (θ (t + 1)) - Real.exp (θ t) ≤ C₀ * Real.exp C₀ := fun t ht ↦ by
    have hm_nonneg := neg_nonneg.mpr (scalarMomentum_logistic_nonpos hβ θ t)
    have hdiff_le : θ (t + 1) - θ t ≤ C₀ * Real.exp (-θ t) := by
      rw [hstep t ht, show θ t - η t * scalarMomentum scalarLogisticLoss β θ t - θ t =
        η t * (-scalarMomentum scalarLogisticLoss β θ t) by ring]
      have hinv : (1 + Real.exp (θ t))⁻¹ ≤ Real.exp (-θ t) := by
        rw [Real.exp_neg]; exact inv_anti₀ (Real.exp_pos _) (by linarith)
      calc η t * (-scalarMomentum scalarLogisticLoss β θ t)
          ≤ η 1 * (-scalarMomentum scalarLogisticLoss β θ t) :=
            mul_le_mul_of_nonneg_right (hη_anti 1 t le_rfl ht) hm_nonneg
        _ ≤ η 1 * (((1 - β) / (1 - r)) * (1 + Real.exp (θ t))⁻¹) :=
            mul_le_mul_of_nonneg_left (hmom_bound t ht) (hη_nonneg 1 le_rfl)
        _ = C₀ * (1 + Real.exp (θ t))⁻¹ := by dsimp only [C₀, r]; ring
        _ ≤ C₀ * Real.exp (-θ t) := mul_le_mul_of_nonneg_left hinv hC0_nonneg
    have hmul := exp_mul_sub_one_le hC0_nonneg (Real.exp_pos _).le
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (trajectory_nonneg htraj ht)))
    calc Real.exp (θ (t + 1)) - Real.exp (θ t)
        = Real.exp (θ t) * (Real.exp (θ (t + 1) - θ t) - 1) := by
          rw [mul_sub, mul_one, ← Real.exp_add, add_sub_cancel]
      _ ≤ Real.exp (θ t) * (C₀ * Real.exp C₀ * Real.exp (-θ t)) := by
          gcongr; exact le_trans (sub_le_sub_right (Real.exp_le_exp.mpr hdiff_le) 1) hmul
      _ = C₀ * Real.exp C₀ := by
          rw [← mul_assoc, mul_comm (Real.exp (θ t)), mul_assoc _ (Real.exp (θ t)),
            ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have hexp_bound : ∀ k : ℕ, Real.exp (θ (k + 1)) ≤ 1 + C₀ * Real.exp C₀ * (k : ℝ) := fun k ↦ by
    induction k with
    | zero => simp [hθ1]
    | succ k ih => have hk := hexp_step (k + 1) (Nat.succ_pos k); push_cast; linarith
  have hle : 1 / (1 + C₀ * Real.exp C₀ * (T : ℝ)) ≤ Real.exp (-θ (T + 1)) := by
    rw [Real.exp_neg, one_div, inv_le_inv₀ (by positivity) (Real.exp_pos _)]; exact hexp_bound T
  exact ((div_le_div_of_nonneg_right hle zero_le_two).trans
    (scalarLogisticLoss_ge_half_exp_neg (trajectory_nonneg htraj (Nat.succ_pos T)))).trans_eq'
    (by rw [div_div, mul_comm])

/-- Explicit paper constant `C = η₁ (1 - β) / (1 - β exp(η₁))` when `β = 0` or
`η₁ < ln(1 / β)` (`Appendix/LB-Proofs.tex:31,50`). -/
theorem effective_momentum_logistic_lower_bound_explicit {β : ℝ} {η θ : ℕ → ℝ}
    (htraj : IsEffectiveMomentumTrajectory scalarLogisticLoss β η θ)
    (hstrict : β = 0 ∨ η 1 < Real.log (1 / β)) :
    let C : ℝ := η 1 * (1 - β) / (1 - β * Real.exp (η 1))
    ∀ T : ℕ, 1 / (2 * (1 + C * Real.exp C * (T : ℝ))) ≤ scalarLogisticLoss (θ (T + 1)) := by
  intro C T
  rcases isEffectiveMomentumTrajectory_iff.mp htraj with ⟨_, hβ, hη_nonneg, _, _⟩
  have hη₁ : 0 < β → η 1 ≤ Real.log (1 / β) := fun hβ_pos ↦
    hstrict.elim (fun h0 ↦ absurd (h0 ▸ hβ_pos) (lt_irrefl 0)) le_of_lt
  set C₀ : ℝ := η 1 * (1 - β) / (1 - β * Real.exp (η 1 / 2))
  have h1r_strict : 0 < 1 - β * Real.exp (η 1) := by
    rcases hstrict with rfl | hlt; · norm_num
    rcases eq_or_lt_of_le hβ.1 with rfl | hβ_pos; · norm_num
    have hexp : Real.exp (η 1) < 1 / β := by
      have h := Real.exp_lt_exp.mpr hlt; rwa [Real.exp_log (one_div_pos.mpr hβ_pos)] at h
    linarith [(mul_lt_mul_of_pos_left hexp hβ_pos).trans_eq (mul_one_div_cancel hβ_pos.ne')]
  have hden_le : 1 - β * Real.exp (η 1) ≤ 1 - β * Real.exp (η 1 / 2) := by
    have hexp := Real.exp_le_exp.mpr (by linarith [hη_nonneg 1 le_rfl] : η 1 / 2 ≤ η 1)
    nlinarith [hβ.1]
  have hC0_nonneg : 0 ≤ C₀ := div_nonneg
    (mul_nonneg (hη_nonneg 1 le_rfl) (sub_nonneg.mpr hβ.2.le)) (h1r_strict.le.trans hden_le)
  have hC_le : C₀ ≤ C := div_le_div_of_nonneg_left
    (mul_nonneg (hη_nonneg 1 le_rfl) (sub_nonneg.mpr hβ.2.le)) h1r_strict hden_le
  have hprod_le : C₀ * Real.exp C₀ ≤ C * Real.exp C :=
    mul_le_mul hC_le (Real.exp_le_exp.mpr hC_le) (Real.exp_pos _).le (hC0_nonneg.trans hC_le)
  have hden0 : 0 < 1 + C₀ * Real.exp C₀ * (T : ℝ) := by positivity
  exact (show 1 / (2 * (1 + C * Real.exp C * (T : ℝ))) ≤
      1 / (2 * (1 + C₀ * Real.exp C₀ * (T : ℝ))) by gcongr).trans
    (effective_momentum_logistic_lower_bound_half htraj hη₁ T)

/-- Theorem (`thm:slow`, `Sections/LB.tex:5-8`, `Appendix/LB-Proofs.tex:4-53`):
any effective-step-size momentum trajectory on the 1D logistic loss starting at `θ₁ = 0` with
`β ∈ [0, 1)` and `η₁ ≤ ln(1 / β)` (for `β > 0`) converges at rate at most `Ω(1 / T)`. -/
theorem effective_momentum_logistic_lower_bound {β : ℝ} {η θ : ℕ → ℝ}
    (htraj : IsEffectiveMomentumTrajectory scalarLogisticLoss β η θ)
    (hη₁ : 0 < β → η 1 ≤ Real.log (1 / β)) :
    ∃ C > 0, ∀ T : ℕ, 1 / (2 * (1 + C * (T : ℝ))) ≤ scalarLogisticLoss (θ (T + 1)) := by
  rcases isEffectiveMomentumTrajectory_iff.mp htraj with ⟨_, hβ, hη_nonneg, _, _⟩
  set C₀ : ℝ := η 1 * (1 - β) / (1 - β * Real.exp (η 1 / 2))
  have hC0_nonneg : 0 ≤ C₀ := div_nonneg (mul_nonneg (hη_nonneg 1 le_rfl)
    (sub_nonneg.mpr hβ.2.le)) (sub_pos.mpr (beta_mul_exp_half_lt_one hβ hη₁)).le
  refine ⟨C₀ * Real.exp C₀ + 1, by positivity, fun T ↦ ?_⟩
  have hden0 : 0 < 1 + C₀ * Real.exp C₀ * (T : ℝ) := by positivity
  exact (show 1 / (2 * (1 + (C₀ * Real.exp C₀ + 1) * (T : ℝ))) ≤
      1 / (2 * (1 + C₀ * Real.exp C₀ * (T : ℝ))) by gcongr; linarith).trans
    (effective_momentum_logistic_lower_bound_half htraj hη₁ T)

end GeneralLowerBound

/-! ### 3. Algorithm instantiations (`Appendix/LB-Proofs.tex:55-85`) -/

section AlgorithmInstantiations

/-- 1D constant-step-size GD trajectory starting at `θ₁ = 0` (`Appendix/LB-Proofs.tex:58-62`). -/
def IsScalarGDTrajectory (f : ℝ → ℝ) (η₀ : ℝ) (θ : ℕ → ℝ) : Prop :=
  θ 1 = 0 ∧ 0 < η₀ ∧ ∀ t : ℕ, 1 ≤ t → θ (t + 1) = θ t - η₀ * deriv f (θ t)

@[simp] theorem isScalarGDTrajectory_iff {f : ℝ → ℝ} {η₀ : ℝ} {θ : ℕ → ℝ} :
    IsScalarGDTrajectory f η₀ θ ↔
      θ 1 = 0 ∧ 0 < η₀ ∧ ∀ t : ℕ, 1 ≤ t → θ (t + 1) = θ t - η₀ * deriv f (θ t) := by rfl

theorem IsScalarGDTrajectory.isEffectiveMomentumTrajectory {f : ℝ → ℝ} {η₀ : ℝ} {θ : ℕ → ℝ}
    (h : IsScalarGDTrajectory f η₀ θ) : IsEffectiveMomentumTrajectory f 0 (fun _ ↦ η₀) θ := by
  rcases isScalarGDTrajectory_iff.mp h with ⟨hθ1, hη₀, hstep⟩
  exact isEffectiveMomentumTrajectory_iff.mpr ⟨hθ1, ⟨le_rfl, zero_lt_one⟩, fun _ _ ↦ hη₀.le,
    fun _ _ _ _ ↦ le_rfl, fun t ht ↦ by rw [scalarMomentum_zero f θ ht]; exact hstep t ht⟩

/-- `Ω(1 / T)` lower bound for constant-step-size GD on 1D logistic loss. -/
theorem scalarGD_logistic_lower_bound {η₀ : ℝ} {θ : ℕ → ℝ}
    (h : IsScalarGDTrajectory scalarLogisticLoss η₀ θ) :
    ∃ C > 0, ∀ T : ℕ, 1 / (2 * (1 + C * (T : ℝ))) ≤ scalarLogisticLoss (θ (T + 1)) :=
  effective_momentum_logistic_lower_bound h.isEffectiveMomentumTrajectory
    (fun h0 ↦ absurd h0 (lt_irrefl 0))

/-- 1D Heavy-Ball trajectory starting at `θ₁ = 0` with `β ∈ (0, 1)` and `0 < η₀ ≤ ln(1 / β)`
(`Appendix/LB-Proofs.tex:65-69`). -/
def IsScalarHeavyBallTrajectory (f : ℝ → ℝ) (β η₀ : ℝ) (θ : ℕ → ℝ) : Prop :=
  θ 1 = 0 ∧ β ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 < η₀ ∧ η₀ ≤ Real.log (1 / β) ∧
    ∀ t : ℕ, 1 ≤ t → θ (t + 1) = θ t - η₀ * scalarMomentum f β θ t

@[simp] theorem isScalarHeavyBallTrajectory_iff {f : ℝ → ℝ} {β η₀ : ℝ} {θ : ℕ → ℝ} :
    IsScalarHeavyBallTrajectory f β η₀ θ ↔
      θ 1 = 0 ∧ β ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 < η₀ ∧ η₀ ≤ Real.log (1 / β) ∧
        ∀ t : ℕ, 1 ≤ t → θ (t + 1) = θ t - η₀ * scalarMomentum f β θ t := by rfl

theorem IsScalarHeavyBallTrajectory.isEffectiveMomentumTrajectory {f : ℝ → ℝ} {β η₀ : ℝ}
    {θ : ℕ → ℝ} (h : IsScalarHeavyBallTrajectory f β η₀ θ) :
    IsEffectiveMomentumTrajectory f β (fun _ ↦ η₀) θ := by
  rcases isScalarHeavyBallTrajectory_iff.mp h with ⟨hθ1, hβ, hη₀, _, hstep⟩
  exact isEffectiveMomentumTrajectory_iff.mpr
    ⟨hθ1, ⟨hβ.1.le, hβ.2⟩, fun _ _ ↦ hη₀.le, fun _ _ _ _ ↦ le_rfl, hstep⟩

/-- `Ω(1 / T)` lower bound for Heavy-Ball momentum on 1D logistic loss. -/
theorem scalarHeavyBall_logistic_lower_bound {β η₀ : ℝ} {θ : ℕ → ℝ}
    (h : IsScalarHeavyBallTrajectory scalarLogisticLoss β η₀ θ) :
    ∃ C > 0, ∀ T : ℕ, 1 / (2 * (1 + C * (T : ℝ))) ≤ scalarLogisticLoss (θ (T + 1)) :=
  effective_momentum_logistic_lower_bound h.isEffectiveMomentumTrajectory
    (fun _ ↦ (isScalarHeavyBallTrajectory_iff.mp h).2.2.2.1)

/-- Scalar AdaGrad accumulator `v_t = ∑_{s=1}^t (f'(θ_s))²` (`Appendix/LB-Proofs.tex:73`). -/
noncomputable def adagradAccum (f : ℝ → ℝ) (θ : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | t + 1 => adagradAccum f θ t + (deriv f (θ (t + 1))) ^ 2

@[simp] theorem adagradAccum_zero (f : ℝ → ℝ) (θ : ℕ → ℝ) : adagradAccum f θ 0 = 0 := by rfl
@[simp] theorem adagradAccum_succ (f : ℝ → ℝ) (θ : ℕ → ℝ) (t : ℕ) :
    adagradAccum f θ (t + 1) = adagradAccum f θ t + (deriv f (θ (t + 1))) ^ 2 := by rfl

theorem adagradAccum_eq_sum (f : ℝ → ℝ) (θ : ℕ → ℝ) (t : ℕ) :
    adagradAccum f θ t = ∑ s ∈ Finset.Icc 1 t, (deriv f (θ s)) ^ 2 := by
  induction t with
  | zero => simp
  | succ t ih => rw [adagradAccum_succ, ih, Finset.sum_Icc_succ_top (Nat.le_add_left 1 t)]

theorem adagradAccum_mono (f : ℝ → ℝ) (θ : ℕ → ℝ) : Monotone (adagradAccum f θ) :=
  monotone_nat_of_le_succ fun t ↦ by
    rw [adagradAccum_succ]; exact le_add_of_nonneg_right (sq_nonneg _)

/-- 1D AdaGrad trajectory starting at `θ₁ = 0` (`Appendix/LB-Proofs.tex:71-75`). -/
def IsScalarAdaGradTrajectory (f : ℝ → ℝ) (η₀ : ℝ) (θ : ℕ → ℝ) : Prop :=
  θ 1 = 0 ∧ 0 < η₀ ∧
    ∀ t : ℕ, 1 ≤ t → θ (t + 1) = θ t - (η₀ / Real.sqrt (adagradAccum f θ t)) * deriv f (θ t)

@[simp] theorem isScalarAdaGradTrajectory_iff {f : ℝ → ℝ} {η₀ : ℝ} {θ : ℕ → ℝ} :
    IsScalarAdaGradTrajectory f η₀ θ ↔
      θ 1 = 0 ∧ 0 < η₀ ∧ ∀ t : ℕ, 1 ≤ t →
        θ (t + 1) = θ t - (η₀ / Real.sqrt (adagradAccum f θ t)) * deriv f (θ t) := by rfl

theorem IsScalarAdaGradTrajectory.isEffectiveMomentumTrajectory {η₀ : ℝ} {θ : ℕ → ℝ}
    (h : IsScalarAdaGradTrajectory scalarLogisticLoss η₀ θ) :
    IsEffectiveMomentumTrajectory scalarLogisticLoss 0
      (fun t ↦ η₀ / Real.sqrt (adagradAccum scalarLogisticLoss θ t)) θ := by
  rcases isScalarAdaGradTrajectory_iff.mp h with ⟨hθ1, hη₀, hstep⟩
  have hv1 : adagradAccum scalarLogisticLoss θ 1 = 1 / 4 := by
    rw [adagradAccum_succ, adagradAccum_zero, zero_add, hθ1, deriv_scalarLogisticLoss,
      Real.exp_zero]; norm_num
  have hv_pos (t : ℕ) (ht : 1 ≤ t) : 0 < adagradAccum scalarLogisticLoss θ t := by
    linarith [adagradAccum_mono scalarLogisticLoss θ ht]
  refine isEffectiveMomentumTrajectory_iff.mpr
    ⟨hθ1, ⟨le_rfl, zero_lt_one⟩, fun t ht ↦ by positivity, fun s t hs hst ↦
      div_le_div_of_nonneg_left hη₀.le (Real.sqrt_pos.mpr (hv_pos s hs))
        (Real.sqrt_le_sqrt (adagradAccum_mono scalarLogisticLoss θ hst)),
      fun t ht ↦ by rw [scalarMomentum_zero scalarLogisticLoss θ ht]; exact hstep t ht⟩

/-- `Ω(1 / T)` lower bound for AdaGrad on 1D logistic loss. -/
theorem scalarAdaGrad_logistic_lower_bound {η₀ : ℝ} {θ : ℕ → ℝ}
    (h : IsScalarAdaGradTrajectory scalarLogisticLoss η₀ θ) :
    ∃ C > 0, ∀ T : ℕ, 1 / (2 * (1 + C * (T : ℝ))) ≤ scalarLogisticLoss (θ (T + 1)) :=
  effective_momentum_logistic_lower_bound h.isEffectiveMomentumTrajectory
    (fun h0 ↦ absurd h0 (lt_irrefl 0))

/-- Scalar AMSGrad second moment `v_t` (`v₀ = 0`, `Appendix/LB-Proofs.tex:80`). -/
noncomputable def amsgradSecondMoment (β₂ : ℝ) (f : ℝ → ℝ) (θ : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | t + 1 => β₂ * amsgradSecondMoment β₂ f θ t + (1 - β₂) * (deriv f (θ (t + 1))) ^ 2

@[simp] theorem amsgradSecondMoment_zero (β₂ : ℝ) (f : ℝ → ℝ) (θ : ℕ → ℝ) :
    amsgradSecondMoment β₂ f θ 0 = 0 := by rfl
@[simp] theorem amsgradSecondMoment_succ (β₂ : ℝ) (f : ℝ → ℝ) (θ : ℕ → ℝ) (t : ℕ) :
    amsgradSecondMoment β₂ f θ (t + 1) =
      β₂ * amsgradSecondMoment β₂ f θ t + (1 - β₂) * (deriv f (θ (t + 1))) ^ 2 := by rfl

theorem amsgradSecondMoment_eq_sum (β₂ : ℝ) (f : ℝ → ℝ) (θ : ℕ → ℝ) (t : ℕ) :
    amsgradSecondMoment β₂ f θ t =
      (1 - β₂) * ∑ s ∈ Finset.Icc 1 t, β₂ ^ (t - s) * (deriv f (θ s)) ^ 2 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [amsgradSecondMoment_succ, ih, Finset.sum_Icc_succ_top (Nat.le_add_left 1 t),
      Nat.sub_self, pow_zero, one_mul, mul_add, ← mul_assoc, mul_comm β₂ (1 - β₂),
      mul_assoc, Finset.mul_sum]
    congr 2; refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [Nat.succ_sub (Finset.mem_Icc.mp hs).2, Nat.succ_eq_add_one, pow_succ']; ring

/-- Scalar AMSGrad running-max second moment `v̂_t` (`v̂₀ = 0`, `Appendix/LB-Proofs.tex:79`). -/
noncomputable def amsgradMaxSecondMoment (β₂ : ℝ) (f : ℝ → ℝ) (θ : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | t + 1 => max (amsgradMaxSecondMoment β₂ f θ t) (amsgradSecondMoment β₂ f θ (t + 1))

@[simp] theorem amsgradMaxSecondMoment_zero (β₂ : ℝ) (f : ℝ → ℝ) (θ : ℕ → ℝ) :
    amsgradMaxSecondMoment β₂ f θ 0 = 0 := by rfl
@[simp] theorem amsgradMaxSecondMoment_succ (β₂ : ℝ) (f : ℝ → ℝ) (θ : ℕ → ℝ) (t : ℕ) :
    amsgradMaxSecondMoment β₂ f θ (t + 1) =
      max (amsgradMaxSecondMoment β₂ f θ t) (amsgradSecondMoment β₂ f θ (t + 1)) := by rfl

theorem amsgradMaxSecondMoment_mono (β₂ : ℝ) (f : ℝ → ℝ) (θ : ℕ → ℝ) :
    Monotone (amsgradMaxSecondMoment β₂ f θ) :=
  monotone_nat_of_le_succ fun _ ↦ le_max_left _ _

/-- 1D AMSGrad trajectory starting at `θ₁ = 0` with corrected initial step-size bound
`η₀ ≤ (√(1 - β₂) / 2) ln(1 / β₁)` (`Appendix/LB-Proofs.tex:77-85`; see
`README.md#formalization-notes`). -/
def IsScalarAMSGradTrajectory (f : ℝ → ℝ) (β₁ β₂ η₀ : ℝ) (θ : ℕ → ℝ) : Prop :=
  θ 1 = 0 ∧ β₁ ∈ Set.Ioo (0 : ℝ) 1 ∧ β₂ ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 < η₀ ∧
    η₀ ≤ (Real.sqrt (1 - β₂) / 2) * Real.log (1 / β₁) ∧
    ∀ t : ℕ, 1 ≤ t → θ (t + 1) = θ t -
      (η₀ / Real.sqrt (amsgradMaxSecondMoment β₂ f θ t)) * scalarMomentum f β₁ θ t

@[simp] theorem isScalarAMSGradTrajectory_iff {f : ℝ → ℝ} {β₁ β₂ η₀ : ℝ} {θ : ℕ → ℝ} :
    IsScalarAMSGradTrajectory f β₁ β₂ η₀ θ ↔
      θ 1 = 0 ∧ β₁ ∈ Set.Ioo (0 : ℝ) 1 ∧ β₂ ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 < η₀ ∧
        η₀ ≤ (Real.sqrt (1 - β₂) / 2) * Real.log (1 / β₁) ∧
        ∀ t : ℕ, 1 ≤ t → θ (t + 1) = θ t -
          (η₀ / Real.sqrt (amsgradMaxSecondMoment β₂ f θ t)) * scalarMomentum f β₁ θ t := by rfl

private lemma amsgradMaxSecondMoment_logistic_one {β₂ : ℝ} (hβ₂ : β₂ < 1) {θ : ℕ → ℝ}
    (hθ1 : θ 1 = 0) : amsgradMaxSecondMoment β₂ scalarLogisticLoss θ 1 = (1 - β₂) / 4 := by
  rw [amsgradMaxSecondMoment_succ, amsgradMaxSecondMoment_zero, amsgradSecondMoment_succ,
    amsgradSecondMoment_zero, mul_zero, zero_add, hθ1, deriv_scalarLogisticLoss, Real.exp_zero,
    show (1 - β₂) * (-(1 + 1 : ℝ)⁻¹) ^ 2 = (1 - β₂) / 4 by ring, max_eq_right (by linarith)]

theorem IsScalarAMSGradTrajectory.isEffectiveMomentumTrajectory {β₁ β₂ η₀ : ℝ} {θ : ℕ → ℝ}
    (h : IsScalarAMSGradTrajectory scalarLogisticLoss β₁ β₂ η₀ θ) :
    IsEffectiveMomentumTrajectory scalarLogisticLoss β₁
      (fun t ↦ η₀ / Real.sqrt (amsgradMaxSecondMoment β₂ scalarLogisticLoss θ t)) θ := by
  rcases isScalarAMSGradTrajectory_iff.mp h with ⟨hθ1, hβ₁, hβ₂, hη₀, _, hstep⟩
  have hv1_pos : 0 < amsgradMaxSecondMoment β₂ scalarLogisticLoss θ 1 := by
    rw [amsgradMaxSecondMoment_logistic_one hβ₂.2 hθ1]; linarith [hβ₂.2]
  have hv_pos (t : ℕ) (ht : 1 ≤ t) : 0 < amsgradMaxSecondMoment β₂ scalarLogisticLoss θ t :=
    hv1_pos.trans_le (amsgradMaxSecondMoment_mono β₂ scalarLogisticLoss θ ht)
  exact isEffectiveMomentumTrajectory_iff.mpr
    ⟨hθ1, ⟨hβ₁.1.le, hβ₁.2⟩, fun t ht ↦ by positivity, fun s t hs hst ↦
      div_le_div_of_nonneg_left hη₀.le (Real.sqrt_pos.mpr (hv_pos s hs))
        (Real.sqrt_le_sqrt (amsgradMaxSecondMoment_mono β₂ scalarLogisticLoss θ hst)), hstep⟩

/-- `Ω(1 / T)` lower bound for AMSGrad on 1D logistic loss (`Appendix/LB-Proofs.tex:77-85`). -/
theorem scalarAMSGrad_logistic_lower_bound {β₁ β₂ η₀ : ℝ} {θ : ℕ → ℝ}
    (h : IsScalarAMSGradTrajectory scalarLogisticLoss β₁ β₂ η₀ θ) :
    ∃ C > 0, ∀ T : ℕ, 1 / (2 * (1 + C * (T : ℝ))) ≤ scalarLogisticLoss (θ (T + 1)) := by
  rcases isScalarAMSGradTrajectory_iff.mp h with ⟨hθ1, _, hβ₂, _, hη_bound, _⟩
  refine effective_momentum_logistic_lower_bound h.isEffectiveMomentumTrajectory fun _ ↦ ?_
  have hsqrt : Real.sqrt (amsgradMaxSecondMoment β₂ scalarLogisticLoss θ 1) =
      Real.sqrt (1 - β₂) / 2 := by
    rw [amsgradMaxSecondMoment_logistic_one hβ₂.2 hθ1, Real.sqrt_div (sub_nonneg.mpr hβ₂.2.le),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  rw [hsqrt, div_le_iff₀ (div_pos (Real.sqrt_pos.mpr (sub_pos.mpr hβ₂.2)) two_pos), mul_comm]
  exact hη_bound

/-- Erratum counterexample for `Appendix/LB-Proofs.tex:77,84`: with `β₁ = 1 / 2`, `β₂ = 3 / 4`,
and `η₀ = (1 / 2) ln 2 ≤ (1 / 2) ln(1 / β₁)`, `η₁ = η₀ / √v̂₁ = 2 ln 2 > ln(1 / β₁)`. -/
theorem amsgrad_unscaled_eta_counterexample :
    ∃ β₁ β₂ η₀ : ℝ, β₁ ∈ Set.Ioo (0 : ℝ) 1 ∧ β₂ ∈ Set.Ioo (0 : ℝ) 1 ∧
      0 < η₀ ∧ η₀ ≤ (1 / 2) * Real.log (1 / β₁) ∧ ∀ θ : ℕ → ℝ, θ 1 = 0 →
        Real.log (1 / β₁) <
          η₀ / Real.sqrt (amsgradMaxSecondMoment β₂ scalarLogisticLoss θ 1) := by
  refine ⟨1 / 2, 3 / 4, (1 / 2) * Real.log 2, by norm_num, by norm_num, ?_, ?_, fun θ hθ1 ↦ ?_⟩
  · have hlog2 := Real.log_pos one_lt_two; positivity
  · norm_num
  · have hv1 : amsgradMaxSecondMoment (3 / 4) scalarLogisticLoss θ 1 = 1 / 16 := by
      rw [amsgradMaxSecondMoment_logistic_one (by norm_num : (3 / 4 : ℝ) < 1) hθ1]; norm_num
    have hsqrt : Real.sqrt (1 / 16 : ℝ) = 1 / 4 := by
      rw [show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hlog2 := Real.log_pos one_lt_two
    rw [hv1, hsqrt]; norm_num; linarith

end AlgorithmInstantiations

/-! ### 4. Joint intended-domain non-vacuity of the standing assumptions -/

section JointNonVacuity

private lemma hasGradientAt_iff_hasFDerivAt_innerSL {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {g x : E} :
    HasGradientAt f g x ↔ HasFDerivAt f (innerSL ℝ g) x := by
  rw [hasGradientAt_iff_hasFDerivAt]; rfl

/-- Joint intended-domain non-vacuity of the standing assumptions (`assn:non-negative`,
`assn:nus`, `assn:pl`, `assn:gnus`) via a non-degenerate anisotropic quadratic on `ℝ²` and
an exponential objective on `ℝ¹` with `H₁ = 1 > 0`. -/
theorem standing_assumptions_jointly_satisfiable :
    (∃ f : EuclideanSpace ℝ (Fin 2) → ℝ,
      IsNonnegC2 f ∧ IsNUS 2 2 2 0 f ∧ IsUniformLojasiewicz 2 (1 / 2) 1 f ∧ optVal f = 0) ∧
    (∃ f_exp : EuclideanSpace ℝ (Fin 1) → ℝ,
      IsNonnegC2 f_exp ∧ IsNUS 2 2 0 1 f_exp ∧ IsUniformLojasiewicz 2 1 1 f_exp ∧
        optVal f_exp = 0 ∧ IsGNUS 2 2 0 1 f_exp) := by
  constructor
  · let q₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
    let q₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun θ ↦ (q₀ θ) ^ 2 / 2 + (q₁ θ) ^ 2
    let H : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun v ↦ WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then q₀ v else 2 * q₁ v
          map_add' := fun u v ↦ by ext i; fin_cases i <;> simp [q₀, q₁, mul_add]
          map_smul' := fun c v ↦ by ext i; fin_cases i <;> simp [q₀, q₁, mul_left_comm] }
    have hH (v : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
        (H v).ofLp i = if i = 0 then v.ofLp 0 else 2 * v.ofLp 1 := rfl
    have hf_c2 : IsNonnegC2 f := isNonnegC2_iff.mpr
      ⟨((q₀.contDiff.pow 2).div_const 2).add (q₁.contDiff.pow 2),
        fun _ ↦ by dsimp [f]; positivity⟩
    have hf_opt : optVal f = 0 :=
      le_antisymm (by simpa [f, q₀, q₁] using hf_c2.optVal_le 0) hf_c2.optVal_nonneg
    have hf_grad : ∀ θ : EuclideanSpace ℝ (Fin 2), gradient f θ = H θ := fun θ ↦ by
      refine (hasGradientAt_iff_hasFDerivAt_innerSL.mpr ?_).gradient
      have hp0 := ((hasDerivAt_pow 2 (q₀ θ)).div_const 2).comp_hasFDerivAt θ q₀.hasFDerivAt
      have hp1 := (hasDerivAt_pow 2 (q₁ θ)).comp_hasFDerivAt θ q₁.hasFDerivAt
      exact (hp0.add hp1).congr_fderiv (ContinuousLinearMap.ext fun v ↦ by
        simp [q₀, q₁, innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_two, hH]; ring)
    have hH_norm : ‖H‖ ≤ 2 := ContinuousLinearMap.opNorm_le_bound H zero_le_two fun v ↦ by
      have hsq : ‖H v‖ ^ 2 ≤ (2 * ‖v‖) ^ 2 := by
        rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
          Fin.sum_univ_two]; simp only [hH, Real.norm_eq_abs, sq_abs]
        norm_num; nlinarith [sq_nonneg (v.ofLp 0), sq_nonneg (v.ofLp 1)]
      nlinarith [norm_nonneg (H v), norm_nonneg v]
    refine ⟨f, hf_c2,
      isNUS_iff.mpr ⟨ENNReal.HolderConjugate.instTwoTwo, zero_le_two, le_rfl, fun θ ↦ by
        rw [hessianOpNorm_def, hessianCLM_def, show gradient f = fun x ↦ H x from funext hf_grad,
          H.fderiv, clmLpOpNorm_two_two, zero_mul, add_zero]; exact hH_norm⟩,
      isUniformLojasiewicz_iff.mpr ⟨by norm_num, zero_lt_one, fun θ ↦ by
        rw [hf_opt, sub_zero, one_mul, ← Real.sqrt_eq_rpow, lpNorm_two, hf_grad θ]
        refine (Real.sqrt_le_sqrt ?_).trans_eq (Real.sqrt_sq (norm_nonneg _))
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [f, q₀, q₁, PiLp.proj_apply, hH, Real.norm_eq_abs, sq_abs]
        norm_num; nlinarith [sq_nonneg (θ.ofLp 0), sq_nonneg (θ.ofLp 1)]⟩,
      hf_opt⟩
  · let p₀ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
    let f_exp : EuclideanSpace ℝ (Fin 1) → ℝ := fun θ ↦ Real.exp (-p₀ θ)
    have hf_c2 : IsNonnegC2 f_exp := isNonnegC2_iff.mpr
      ⟨(Real.contDiff_exp.of_le le_top).comp p₀.contDiff.neg, fun _ ↦ (Real.exp_pos _).le⟩
    have hf_opt : optVal f_exp = 0 := le_antisymm
      (le_of_forall_pos_le_add fun ε hε ↦ by
        rw [zero_add]; exact (by simp [f_exp, p₀, Real.exp_log hε] :
          f_exp (WithLp.toLp 2 fun _ ↦ -Real.log ε) = ε) ▸ hf_c2.optVal_le _)
      hf_c2.optVal_nonneg
    let e₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
    have hf_fderiv (θ : EuclideanSpace ℝ (Fin 1)) :
        HasFDerivAt f_exp (Real.exp (-p₀ θ) • (-p₀)) θ :=
      (Real.hasDerivAt_exp ((-p₀) θ)).comp_hasFDerivAt θ (-p₀).hasFDerivAt
    have hf_grad (θ : EuclideanSpace ℝ (Fin 1)) : gradient f_exp θ = (-f_exp θ) • e₀ :=
      (hasGradientAt_iff_hasFDerivAt_innerSL.mpr ((hf_fderiv θ).congr_fderiv
        (ContinuousLinearMap.ext fun v ↦ by
          simp [f_exp, e₀, p₀, innerSL_apply_apply, PiLp.inner_apply]))).gradient
    have hgrad_norm (θ : EuclideanSpace ℝ (Fin 1)) : lpNorm 2 (gradient f_exp θ) = f_exp θ := by
      rw [lpNorm_two, hf_grad θ, norm_smul, Real.norm_eq_abs, abs_neg,
        abs_of_pos (Real.exp_pos _), (by rw [PiLp.norm_eq_of_L2]; simp [e₀] : ‖e₀‖ = 1), mul_one]
    have hhess_norm (θ : EuclideanSpace ℝ (Fin 1)) : hessianOpNorm 2 2 f_exp θ ≤ f_exp θ := by
      have hd : HasFDerivAt (fun x ↦ (-f_exp x) • e₀)
          ((-(Real.exp (-p₀ θ) • -p₀)).smulRight e₀) θ :=
        ((hf_fderiv θ).neg.smul_const e₀).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun _ ↦ rfl)
      have hf_hess : hessianCLM f_exp θ =
          f_exp θ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
        rw [hessianCLM_def, show gradient f_exp = fun x ↦ (-f_exp x) • e₀ from funext hf_grad,
          hd.fderiv]; ext v i; fin_cases i; simp [f_exp, e₀, p₀]
      rw [hessianOpNorm_def, hf_hess, clmLpOpNorm_two_two, norm_smul, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right (Real.exp_pos _).le
        (ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 1)))
    exact ⟨f_exp, hf_c2,
      isNUS_iff.mpr ⟨ENNReal.HolderConjugate.instTwoTwo, le_rfl, zero_le_one,
        fun θ ↦ by simpa using hhess_norm θ⟩,
      isUniformLojasiewicz_iff.mpr ⟨⟨zero_lt_one, le_rfl⟩, zero_lt_one,
        fun θ ↦ by rw [hf_opt, sub_zero, Real.rpow_one, one_mul, hgrad_norm θ]⟩,
      hf_opt, isGNUS_iff.mpr ⟨ENNReal.HolderConjugate.instTwoTwo, le_rfl, zero_le_one,
        fun θ ↦ by simpa [hgrad_norm θ] using hhess_norm θ⟩⟩

end JointNonVacuity

end Papers.arxiv_2605_30648
