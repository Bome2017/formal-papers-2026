module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Meikle, Adri Olde Daalhuis,
   "Second-Order Linear $q$-Difference Equations", arXiv:2611.12688 (v1),
   https://arxiv.org/abs/2611.12688v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2611_12688.AppendixTheta
public import Papers.arxiv_2611_12688.Defs
public import Papers.arxiv_2611_12688.PartialFractions
public import Papers.arxiv_2611_12688.ThetaIdentities

import PaperLib.Analysis.Asymptotics.CoshLaplace
import PaperLib.NumberTheory.ModularForms.JacobiTheta.LogDeriv
import PaperLib.NumberTheory.ModularForms.JacobiTheta.TrigTheta
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.LogDerivUniformlyOn
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Function.JacobianOneDim
import TauCeti.Analysis.Complex.UniformLimit
import TauCeti.Topology.Algebra.InfiniteSum.NatInt

/-!
# Logarithmic-Derivative, Difference, and Theta-Quotient Identities for $\theta_q$

Formalizes the remaining Appendix A Lemma `\ref{lemmaparfrac}` identities
(`\eqref{PartFrac2a}`, `\eqref{lemmaparfrac1}`, `\eqref{lemmaparfrac2}`, `\eqref{lemmaparfrac3}`)
and the §1.3 $\lambda$-difference identity `\eqref{difflambdas}` in `arXiv:2611.12688v1`.
(The reciprocal expansion `\eqref{PqReciprocal}` of $\mathcal{P}_q$ is formalized in
`Papers.arxiv_2611_12688.PqReciprocal`.)
-/

public section

namespace Papers.arxiv_2611_12688

open Complex Filter MeasureTheory Set
open scoped Real FourierTransform Topology

/-! ### Common Helpers -/

section Helpers

private lemma q_norm_lt_one' {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : ‖(q : ℂ)‖ < 1 := by
  simpa [Real.norm_of_nonneg hq0.le] using hq1

private lemma q_ne_zero' {q : ℝ} (hq0 : 0 < q) : (q : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr hq0.ne'

private lemma log_q_ne_zero'' {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    (Real.log q : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.log_neg hq0 hq1).ne

private lemma qPochhammerInf_self_ne_zero' {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    TauCeti.qPochhammerInf (q : ℂ) (q : ℂ) ≠ 0 :=
  TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one (q_norm_lt_one' hq0 hq1) (q_norm_lt_one' hq0 hq1)

private lemma qThetaFn_differentiableAt {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {x : ℂ}
    (hx0 : x ≠ 0) : DifferentiableAt ℂ (qThetaFn (q : ℂ)) x := by
  have hd := TauCeti.differentiableOn_qTheta (q_norm_lt_one' hq0 hq1)
  have hneg : DifferentiableOn ℂ (fun t : ℂ ↦ TauCeti.qTheta (q : ℂ) (-t)) {0}ᶜ :=
    hd.comp differentiable_neg.differentiableOn fun t ht ↦ by simpa using ht
  have hmul : DifferentiableOn ℂ
      (fun t : ℂ ↦ TauCeti.qPochhammerInf (q : ℂ) (q : ℂ) * TauCeti.qTheta (q : ℂ) (-t))
      {0}ᶜ :=
    (differentiableOn_const _).mul hneg
  exact (hmul.congr fun t _ ↦ qThetaFn_def (q : ℂ) t).differentiableAt
    (isOpen_compl_singleton.mem_nhds hx0)

end Helpers

/-! ### Logarithmic-Derivative Identities `\eqref{lemmaparfrac1}` and `\eqref{lemmaparfrac2}` -/

section LogDerivIdentities

private lemma one_add_qpow_mul_ne_zero {q : ℝ} (hq0 : 0 < q) {x : ℂ} (hx0 : x ≠ 0)
    (hx : ∀ k : ℤ, x ≠ -((q : ℂ) ^ k)) (n : ℕ) :
    1 + (q : ℂ) ^ (n + 1) * x ≠ 0 ∧ 1 + (q : ℂ) ^ (n + 1) * x⁻¹ ≠ 0 := by
  have hqn : (q : ℂ) ^ (n + 1) ≠ 0 := pow_ne_zero _ (q_ne_zero' hq0)
  refine ⟨fun h ↦ hx (-(n + 1 : ℤ)) ?_, fun h ↦ hx (n + 1 : ℤ) ?_⟩
  · have h1 : (q : ℂ) ^ (n + 1) * x = -1 := eq_neg_of_add_eq_zero_right h
    rw [show (-(n + 1 : ℤ)) = -((n + 1 : ℕ) : ℤ) by push_cast; rfl, zpow_neg, zpow_natCast]
    exact mul_left_cancel₀ hqn (by rw [h1, mul_neg, mul_inv_cancel₀ hqn])
  · have h1 : (q : ℂ) ^ (n + 1) * x⁻¹ = -1 := eq_neg_of_add_eq_zero_right h
    rw [show (n + 1 : ℤ) = ((n + 1 : ℕ) : ℤ) by push_cast; rfl, zpow_natCast]
    exact mul_left_cancel₀ (inv_ne_zero hx0) (by
      calc x⁻¹ * x = 1 := inv_mul_cancel₀ hx0
        _ = -((q : ℂ) ^ (n + 1) * x⁻¹) := by rw [h1, neg_neg]
        _ = x⁻¹ * -((q : ℂ) ^ (n + 1)) := by ring)

private lemma tprod_one_add_qpow_mul_ne_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {x : ℂ}
    (hx0 : x ≠ 0) (hx : ∀ k : ℤ, x ≠ -((q : ℂ) ^ k)) :
    (∏' n : ℕ, (1 + (q : ℂ) ^ (n + 1) * x)) ≠ 0 ∧
      (∏' n : ℕ, (1 + (q : ℂ) ^ (n + 1) * x⁻¹)) ≠ 0 := by
  have hqnorm := q_norm_lt_one' hq0 hq1
  refine ⟨?_, ?_⟩
  · simpa only [sub_neg_eq_add, mul_neg] using
      TauCeti.tprod_one_sub_pow_mul_ne_zero hqnorm (w := -x) fun n ↦ by
        simpa [mul_neg, sub_neg_eq_add] using (one_add_qpow_mul_ne_zero hq0 hx0 hx n).1
  · simpa only [sub_neg_eq_add, mul_neg] using
      TauCeti.tprod_one_sub_pow_mul_ne_zero hqnorm (w := -x⁻¹) fun n ↦ by
        simpa [mul_neg, sub_neg_eq_add] using (one_add_qpow_mul_ne_zero hq0 hx0 hx n).2

private lemma mul_logDeriv_qThetaFn_eq {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {x : ℂ}
    (hx0 : x ≠ 0) (hx : ∀ k : ℤ, x ≠ -((q : ℂ) ^ k)) :
    x * deriv (qThetaFn (q : ℂ)) x / qThetaFn (q : ℂ) x =
      x / (x + 1) +
        ∑' n : ℕ, (x / (x + (q : ℂ) ^ (-(n + 1 : ℤ))) +
          (x / (x + (q : ℂ) ^ (n + 1 : ℤ)) - 1)) := by
  have hqnorm := q_norm_lt_one' hq0 hq1
  have hqne := q_ne_zero' hq0
  let p1 : ℂ → ℂ := fun z ↦ ∏' n : ℕ, (1 + (q : ℂ) ^ (n + 1) * z)
  let p2 : ℂ → ℂ := fun z ↦ ∏' n : ℕ, (1 + (q : ℂ) ^ (n + 1) * z⁻¹)
  have hp1_diff : DifferentiableOn ℂ p1 {0}ᶜ := by
    simpa [p1, mul_neg, sub_neg_eq_add] using
      TauCeti.differentiableOn_tprod_one_sub_pow_mul isOpen_compl_singleton
        (differentiableOn_const (q : ℂ)) (fun _ _ ↦ hqnorm) differentiableOn_id.neg
  have hp2_diff : DifferentiableOn ℂ p2 {0}ᶜ := by
    simpa [p2, mul_neg, sub_neg_eq_add] using
      TauCeti.differentiableOn_tprod_one_sub_pow_mul isOpen_compl_singleton
        (differentiableOn_const (q : ℂ)) (fun _ _ ↦ hqnorm)
        (differentiableOn_inv.mono fun _ h ↦ h).neg
  have hp1_ne : p1 x ≠ 0 := (tprod_one_add_qpow_mul_ne_zero hq0 hq1 hx0 hx).1
  have hp2_ne : p2 x ≠ 0 := (tprod_one_add_qpow_mul_ne_zero hq0 hq1 hx0 hx).2
  have hx1_ne : 1 + x ≠ 0 := fun h ↦ hx 0 (by simpa [add_comm] using eq_neg_of_add_eq_zero_right h)
  have hθ_eq : ∀ z : ℂ, qThetaFn (q : ℂ) z =
      TauCeti.qPochhammerInf (q : ℂ) (q : ℂ) * ((1 + z) * (p1 z * p2 z)) := fun z ↦ by
    rw [qThetaFn_def, TauCeti.qTheta_eq_mul_tprod_mul_tprod hqnorm]
    simp only [sub_neg_eq_add, mul_neg, inv_neg, p1, p2]
  have hmem : ({0}ᶜ : Set ℂ) ∈ 𝓝 x := isOpen_compl_singleton.mem_nhds hx0
  have hld_θ : logDeriv (qThetaFn (q : ℂ)) x =
      logDeriv (fun z : ℂ ↦ 1 + z) x + (logDeriv p1 x + logDeriv p2 x) := by
    have hfun : qThetaFn (q : ℂ) =
        fun z ↦ TauCeti.qPochhammerInf (q : ℂ) (q : ℂ) * ((1 + z) * (p1 z * p2 z)) :=
      funext hθ_eq
    rw [hfun, logDeriv_const_mul _ _ (qPochhammerInf_self_ne_zero' hq0 hq1)]
    have h1 := logDeriv_mul x (f := fun z ↦ 1 + z) (g := fun z ↦ p1 z * p2 z) hx1_ne
      (mul_ne_zero hp1_ne hp2_ne) (by fun_prop)
      ((hp1_diff.differentiableAt hmem).mul (hp2_diff.differentiableAt hmem))
    have h2 := logDeriv_mul x (f := p1) (g := p2) hp1_ne hp2_ne
      (hp1_diff.differentiableAt hmem) (hp2_diff.differentiableAt hmem)
    exact h1.trans (congrArg _ h2)
  have hld_1 : logDeriv (fun z : ℂ ↦ 1 + z) x = (x + 1)⁻¹ := by
    have hd : HasDerivAt (fun z : ℂ ↦ 1 + z) 1 x := (hasDerivAt_id x).const_add 1
    rw [logDeriv_apply, hd.deriv, one_div, add_comm]
  have hp1_tend : MultipliableLocallyUniformlyOn
      (fun n : ℕ ↦ fun z : ℂ ↦ 1 + (q : ℂ) ^ (n + 1) * z) {0}ᶜ := by
    simpa [mul_neg, sub_neg_eq_add] using
      (TauCeti.hasProdLocallyUniformlyOn_one_sub_pow_mul (U := {0}ᶜ) isOpen_compl_singleton
        continuousOn_const (fun _ _ ↦ hqnorm) continuousOn_neg).multipliableLocallyUniformlyOn
  have hp2_tend : MultipliableLocallyUniformlyOn
      (fun n : ℕ ↦ fun z : ℂ ↦ 1 + (q : ℂ) ^ (n + 1) * z⁻¹) {0}ᶜ := by
    simpa [mul_neg, sub_neg_eq_add] using
      (TauCeti.hasProdLocallyUniformlyOn_one_sub_pow_mul (U := {0}ᶜ) isOpen_compl_singleton
        continuousOn_const (fun _ _ ↦ hqnorm)
        (continuousOn_inv₀.mono fun _ h ↦ h).neg).multipliableLocallyUniformlyOn
  have hsum1 : Summable fun n : ℕ ↦
      logDeriv (fun z : ℂ ↦ 1 + (q : ℂ) ^ (n + 1) * z) x := by
    refine ((summable_geometric_of_lt_one (norm_nonneg _) hqnorm).mul_left
      (2 * ‖(q : ℂ)‖)).of_norm_bounded_eventually ?_
    have hlt : Tendsto (fun n : ℕ ↦ ‖(q : ℂ) ^ (n + 1) * x‖) atTop (𝓝 0) := by
      simpa [norm_mul, norm_pow, pow_succ, mul_assoc] using
        ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hqnorm).mul_const
          (‖(q : ℂ)‖ * ‖x‖))
    rw [← Nat.cofinite_eq_atTop] at hlt
    filter_upwards [hlt.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n hn
    have hd : HasDerivAt (fun z : ℂ ↦ 1 + (q : ℂ) ^ (n + 1) * z) ((q : ℂ) ^ (n + 1)) x := by
      simpa using ((hasDerivAt_id x).const_mul _).const_add 1
    have hld : logDeriv (fun z : ℂ ↦ 1 + (q : ℂ) ^ (n + 1) * z) x =
        (q : ℂ) ^ (n + 1) / (1 + (q : ℂ) ^ (n + 1) * x) := by
      rw [logDeriv_apply, hd.deriv]
    rw [hld, norm_div]
    have hden : 1 / 2 ≤ ‖1 + (q : ℂ) ^ (n + 1) * x‖ := by
      have := norm_sub_norm_le 1 (-(q : ℂ) ^ (n + 1) * x)
      simp only [norm_one, norm_neg, sub_neg_eq_add, neg_mul] at this
      linarith
    calc ‖(q : ℂ) ^ (n + 1)‖ / ‖1 + (q : ℂ) ^ (n + 1) * x‖
        ≤ ‖(q : ℂ) ^ (n + 1)‖ / (1 / 2) :=
          div_le_div_of_nonneg_left (norm_nonneg _) (by norm_num) hden
      _ = 2 * ‖(q : ℂ)‖ * ‖(q : ℂ)‖ ^ n := by simp [norm_pow, pow_succ]; ring
  have hsum2 : Summable fun n : ℕ ↦
      logDeriv (fun z : ℂ ↦ 1 + (q : ℂ) ^ (n + 1) * z⁻¹) x := by
    refine ((summable_geometric_of_lt_one (norm_nonneg _) hqnorm).mul_left
      (2 * ‖(q : ℂ)‖ * ‖x⁻¹‖ ^ 2)).of_norm_bounded_eventually ?_
    have hlt : Tendsto (fun n : ℕ ↦ ‖(q : ℂ) ^ (n + 1) * x⁻¹‖) atTop (𝓝 0) := by
      simpa [norm_mul, norm_pow, pow_succ, mul_assoc] using
        ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hqnorm).mul_const
          (‖(q : ℂ)‖ * ‖x⁻¹‖))
    rw [← Nat.cofinite_eq_atTop] at hlt
    filter_upwards [hlt.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n hn
    have hld : logDeriv (fun z : ℂ ↦ 1 + (q : ℂ) ^ (n + 1) * z⁻¹) x =
        -((q : ℂ) ^ (n + 1) * x⁻¹ ^ 2) / (1 + (q : ℂ) ^ (n + 1) * x⁻¹) := by
      rw [logDeriv_apply, (((hasDerivAt_inv hx0).const_mul _).const_add 1).deriv]
      ring
    simp only [hld, norm_div, norm_neg, norm_mul, norm_pow]
    have hden : 1 / 2 ≤ ‖1 + (q : ℂ) ^ (n + 1) * x⁻¹‖ := by
      have := norm_sub_norm_le 1 (-(q : ℂ) ^ (n + 1) * x⁻¹)
      simp only [norm_one, norm_neg, sub_neg_eq_add, neg_mul] at this
      linarith
    calc ‖(q : ℂ)‖ ^ (n + 1) * ‖x⁻¹‖ ^ 2 / ‖1 + (q : ℂ) ^ (n + 1) * x⁻¹‖
        ≤ ‖(q : ℂ)‖ ^ (n + 1) * ‖x⁻¹‖ ^ 2 / (1 / 2) :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) hden
      _ = 2 * ‖(q : ℂ)‖ * ‖x⁻¹‖ ^ 2 * ‖(q : ℂ)‖ ^ n := by simp [pow_succ]; ring
  have hld_p1 : logDeriv p1 x = ∑' n : ℕ, (q : ℂ) ^ (n + 1) / (1 + (q : ℂ) ^ (n + 1) * x) := by
    rw [show p1 = (fun z : ℂ ↦ ∏' n : ℕ, (1 + (q : ℂ) ^ (n + 1) * z)) from rfl,
      logDeriv_tprod_eq_tsum (f := fun n z ↦ 1 + (q : ℂ) ^ (n + 1) * z)
        isOpen_compl_singleton hx0
        (fun n ↦ (one_add_qpow_mul_ne_zero hq0 hx0 hx n).1)
        (fun n ↦ by fun_prop) hsum1 hp1_tend hp1_ne]
    refine tsum_congr fun n ↦ ?_
    have hd : HasDerivAt (fun z : ℂ ↦ 1 + (q : ℂ) ^ (n + 1) * z) ((q : ℂ) ^ (n + 1)) x := by
      simpa using ((hasDerivAt_id x).const_mul _).const_add 1
    rw [logDeriv_apply, hd.deriv]
  have hld_p2 : logDeriv p2 x =
      ∑' n : ℕ, -((q : ℂ) ^ (n + 1) * x⁻¹ ^ 2) / (1 + (q : ℂ) ^ (n + 1) * x⁻¹) := by
    rw [show p2 = (fun z : ℂ ↦ ∏' n : ℕ, (1 + (q : ℂ) ^ (n + 1) * z⁻¹)) from rfl,
      logDeriv_tprod_eq_tsum (f := fun n z ↦ 1 + (q : ℂ) ^ (n + 1) * z⁻¹)
        isOpen_compl_singleton hx0
        (fun n ↦ (one_add_qpow_mul_ne_zero hq0 hx0 hx n).2)
        (fun n ↦ ((differentiableOn_inv.mono fun _ h ↦ h).const_mul
          ((q : ℂ) ^ (n + 1))).const_add 1)
        hsum2 hp2_tend hp2_ne]
    refine tsum_congr fun n ↦ ?_
    rw [logDeriv_apply, (((hasDerivAt_inv hx0).const_mul _).const_add 1).deriv]; ring
  have hld_mul1 : x * logDeriv p1 x =
      ∑' n : ℕ, x / (x + (q : ℂ) ^ (-(n + 1 : ℤ))) := by
    rw [hld_p1, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    have hqn : (q : ℂ) ^ (n + 1) ≠ 0 := pow_ne_zero _ hqne
    have h1 := (one_add_qpow_mul_ne_zero hq0 hx0 hx n).1
    have h2 : x + (q : ℂ) ^ (-(n + 1 : ℤ)) ≠ 0 := by
      rw [← sub_neg_eq_add]; exact sub_ne_zero.mpr (hx (-(n + 1 : ℤ)))
    rw [show (-(n + 1 : ℤ)) = -((n + 1 : ℕ) : ℤ) by push_cast; rfl, zpow_neg, zpow_natCast]
    field_simp [hqn, h1, h2]
    ring
  have hld_mul2 : x * logDeriv p2 x =
      ∑' n : ℕ, (x / (x + (q : ℂ) ^ (n + 1 : ℤ)) - 1) := by
    rw [hld_p2, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    have h1 := (one_add_qpow_mul_ne_zero hq0 hx0 hx n).2
    have h2 : x + (q : ℂ) ^ (n + 1) ≠ 0 := by
      rw [← sub_neg_eq_add]; exact sub_ne_zero.mpr (by exact_mod_cast hx (n + 1 : ℤ))
    rw [show (n + 1 : ℤ) = ((n + 1 : ℕ) : ℤ) by push_cast; rfl, zpow_natCast]
    calc x * (-((q : ℂ) ^ (n + 1) * x⁻¹ ^ 2) / (1 + (q : ℂ) ^ (n + 1) * x⁻¹))
        = -((q : ℂ) ^ (n + 1)) / (x + (q : ℂ) ^ (n + 1)) := by
          field_simp [hx0, h1, h2]
      _ = x / (x + (q : ℂ) ^ (n + 1)) - 1 := by
          rw [div_sub_one h2, sub_add_cancel_left, neg_div]
  have hsum_m1 : Summable fun n : ℕ ↦ x / (x + (q : ℂ) ^ (-(n + 1 : ℤ))) := by
    refine (hsum1.mul_left x).congr fun n ↦ ?_
    have hqn : (q : ℂ) ^ (n + 1) ≠ 0 := pow_ne_zero _ hqne
    have h1 := (one_add_qpow_mul_ne_zero hq0 hx0 hx n).1
    have h2 : x + (q : ℂ) ^ (-(n + 1 : ℤ)) ≠ 0 := by
      rw [← sub_neg_eq_add]; exact sub_ne_zero.mpr (hx (-(n + 1 : ℤ)))
    have hd : HasDerivAt (fun z : ℂ ↦ 1 + (q : ℂ) ^ (n + 1) * z) ((q : ℂ) ^ (n + 1)) x := by
      simpa using ((hasDerivAt_id x).const_mul _).const_add 1
    rw [logDeriv_apply, hd.deriv,
      show (-(n + 1 : ℤ)) = -((n + 1 : ℕ) : ℤ) by push_cast; rfl, zpow_neg, zpow_natCast]
    field_simp [hqn, h1, h2]; ring
  have hsum_m2 : Summable fun n : ℕ ↦ (x / (x + (q : ℂ) ^ (n + 1 : ℤ)) - 1) := by
    refine (hsum2.mul_left x).congr fun n ↦ ?_
    have h1 := (one_add_qpow_mul_ne_zero hq0 hx0 hx n).2
    have h2 : x + (q : ℂ) ^ (n + 1) ≠ 0 := by
      rw [← sub_neg_eq_add]; exact sub_ne_zero.mpr (by exact_mod_cast hx (n + 1 : ℤ))
    have hd : HasDerivAt (fun z : ℂ ↦ 1 + (q : ℂ) ^ (n + 1) * z⁻¹)
        ((q : ℂ) ^ (n + 1) * (-(x ^ 2)⁻¹)) x :=
      ((hasDerivAt_inv hx0).const_mul _).const_add 1
    rw [logDeriv_apply, hd.deriv,
      show (n + 1 : ℤ) = ((n + 1 : ℕ) : ℤ) by push_cast; rfl, zpow_natCast]
    calc x * ((q : ℂ) ^ (n + 1) * -(x ^ 2)⁻¹ / (1 + (q : ℂ) ^ (n + 1) * x⁻¹))
        = -((q : ℂ) ^ (n + 1)) / (x + (q : ℂ) ^ (n + 1)) := by
          field_simp [hx0, h1, h2]
      _ = x / (x + (q : ℂ) ^ (n + 1)) - 1 := by
          rw [div_sub_one h2, sub_add_cancel_left, neg_div]
  have hld_apply : x * deriv (qThetaFn (q : ℂ)) x / qThetaFn (q : ℂ) x =
      x * logDeriv (qThetaFn (q : ℂ)) x := by
    rw [logDeriv_apply]; ring
  rw [hld_apply, hld_θ, mul_add, mul_add, hld_1, hld_mul1, hld_mul2, ← hsum_m1.tsum_add hsum_m2]
  rw [← div_eq_mul_inv]

/-- Partial-fraction expansion of the logarithmic derivative difference `\eqref{lemmaparfrac1}`:
for $0 < q < 1$ and $x, y \notin \{0, -1, -q^{\pm 1}, -q^{\pm 2}, \dots\}$,
$$\frac{x \theta_q'(x)}{\theta_q(x)} - \frac{y \theta_q'(y)}{\theta_q(y)} =
\sum_{n=-\infty}^{\infty} \left(\frac{x}{x + q^n} - \frac{y}{y + q^n}\right).$$ -/
theorem logDeriv_qThetaFn_sub {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {x y : ℂ}
    (hx0 : x ≠ 0) (hy0 : y ≠ 0)
    (hx : ∀ k : ℤ, x ≠ -((q : ℂ) ^ k)) (hy : ∀ k : ℤ, y ≠ -((q : ℂ) ^ k)) :
    x * deriv (qThetaFn (q : ℂ)) x / qThetaFn (q : ℂ) x -
      y * deriv (qThetaFn (q : ℂ)) y / qThetaFn (q : ℂ) y =
      ∑' n : ℤ, (x / (x + (q : ℂ) ^ n) - y / (y + (q : ℂ) ^ n)) := by
  have hqnorm := q_norm_lt_one' hq0 hq1
  have hqne := q_ne_zero' hq0
  have hterm_pos : ∀ (n : ℕ) {w : ℂ}, w ≠ 0 → (∀ k : ℤ, w ≠ -((q : ℂ) ^ k)) →
      ‖w / (w + (q : ℂ) ^ (n + 1 : ℤ)) - 1‖ =
        ‖(q : ℂ) ^ (n + 1) / (w + (q : ℂ) ^ (n + 1))‖ := fun n w _ hw ↦ by
    have hw2 : w + (q : ℂ) ^ (n + 1) ≠ 0 := by
      rw [← sub_neg_eq_add]; exact sub_ne_zero.mpr (by exact_mod_cast hw (n + 1 : ℤ))
    rw [show (n + 1 : ℤ) = ((n + 1 : ℕ) : ℤ) by push_cast; rfl, zpow_natCast,
      div_sub_one hw2, sub_add_cancel_left, norm_div, norm_neg, ← norm_div]
  have hsum_pos : ∀ {w : ℂ}, w ≠ 0 → (∀ k : ℤ, w ≠ -((q : ℂ) ^ k)) →
      Summable fun n : ℕ ↦ (w / (w + (q : ℂ) ^ (n + 1 : ℤ)) - 1) := by
    intro w hw0 hw
    refine ((summable_geometric_of_lt_one (norm_nonneg _) hqnorm).mul_left
      (2 * ‖(q : ℂ)‖ / ‖w‖)).of_norm_bounded_eventually ?_
    have hlt : Tendsto (fun n : ℕ ↦ ‖(q : ℂ) ^ (n + 1)‖) atTop (𝓝 0) := by
      simpa [norm_pow, Function.comp_def] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hqnorm).comp
          (tendsto_add_atTop_nat 1)
    rw [← Nat.cofinite_eq_atTop] at hlt
    filter_upwards [hlt.eventually (gt_mem_nhds (half_pos (norm_pos_iff.mpr hw0)))] with n hn
    rw [hterm_pos n hw0 hw, norm_div]
    have hden : ‖w‖ / 2 ≤ ‖w + (q : ℂ) ^ (n + 1)‖ := by
      have := norm_sub_norm_le w (-((q : ℂ) ^ (n + 1)))
      simp only [norm_neg, sub_neg_eq_add] at this; linarith
    calc ‖(q : ℂ) ^ (n + 1)‖ / ‖w + (q : ℂ) ^ (n + 1)‖
        ≤ ‖(q : ℂ) ^ (n + 1)‖ / (‖w‖ / 2) :=
          div_le_div_of_nonneg_left (norm_nonneg _) (half_pos (norm_pos_iff.mpr hw0)) hden
      _ = (2 * ‖(q : ℂ)‖ / ‖w‖) * ‖(q : ℂ)‖ ^ n := by simp [norm_pow, pow_succ]; ring
  have hsum_neg : ∀ {w : ℂ}, w ≠ 0 → (∀ k : ℤ, w ≠ -((q : ℂ) ^ k)) →
      Summable fun n : ℕ ↦ w / (w + (q : ℂ) ^ (-(n + 1 : ℤ))) := by
    intro w hw0 hw
    refine ((summable_geometric_of_lt_one (norm_nonneg _) hqnorm).mul_left
      (2 * ‖w‖ * ‖(q : ℂ)‖)).of_norm_bounded_eventually ?_
    have hlt : Tendsto (fun n : ℕ ↦ ‖(q : ℂ) ^ (n + 1)‖ * ‖w‖) atTop (𝓝 0) := by
      simpa [norm_pow, Function.comp_def] using
        ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hqnorm).comp
          (tendsto_add_atTop_nat 1)).mul_const ‖w‖
    rw [← Nat.cofinite_eq_atTop] at hlt
    filter_upwards [hlt.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n hn
    rw [show (-(n + 1 : ℤ)) = -((n + 1 : ℕ) : ℤ) by push_cast; rfl, zpow_neg, zpow_natCast,
      norm_div]
    have hden : (2 * ‖(q : ℂ) ^ (n + 1)‖)⁻¹ ≤ ‖w + ((q : ℂ) ^ (n + 1))⁻¹‖ := by
      have h1 := norm_sub_norm_le ((q : ℂ) ^ (n + 1))⁻¹ (-w)
      simp only [norm_neg, sub_neg_eq_add, add_comm] at h1
      have hinv : ‖w‖ ≤ (2 * ‖(q : ℂ) ^ (n + 1)‖)⁻¹ := by
        rw [← one_div, le_div_iff₀ (mul_pos two_pos (norm_pos_iff.mpr (pow_ne_zero _ hqne)))]
        linarith
      rw [norm_inv] at h1
      have hhalf : ‖(q : ℂ) ^ (n + 1)‖⁻¹ - (2 * ‖(q : ℂ) ^ (n + 1)‖)⁻¹ =
          (2 * ‖(q : ℂ) ^ (n + 1)‖)⁻¹ := by ring
      linarith
    have hden' : ‖w + ((q : ℂ) ^ (n + 1))⁻¹‖⁻¹ ≤ 2 * ‖(q : ℂ) ^ (n + 1)‖ := by
      have hw_ne : w + ((q : ℂ) ^ (n + 1))⁻¹ ≠ 0 := by
        have h := hw (-(n + 1 : ℤ))
        rw [show (-(n + 1 : ℤ)) = -((n + 1 : ℕ) : ℤ) by push_cast; rfl, zpow_neg,
          zpow_natCast] at h
        rw [← sub_neg_eq_add]
        exact sub_ne_zero.mpr h
      rw [inv_le_iff_one_le_mul₀' (norm_pos_iff.mpr hw_ne)]
      have hpos : 0 < 2 * ‖(q : ℂ) ^ (n + 1)‖ :=
        mul_pos two_pos (norm_pos_iff.mpr (pow_ne_zero _ hqne))
      calc (1 : ℝ) = (2 * ‖(q : ℂ) ^ (n + 1)‖)⁻¹ * (2 * ‖(q : ℂ) ^ (n + 1)‖) :=
            (inv_mul_cancel₀ hpos.ne').symm
        _ ≤ ‖w + ((q : ℂ) ^ (n + 1))⁻¹‖ * (2 * ‖(q : ℂ) ^ (n + 1)‖) :=
          mul_le_mul_of_nonneg_right hden hpos.le
    calc ‖w‖ / ‖w + ((q : ℂ) ^ (n + 1))⁻¹‖
        = ‖w‖ * ‖w + ((q : ℂ) ^ (n + 1))⁻¹‖⁻¹ := div_eq_mul_inv _ _
      _ ≤ ‖w‖ * (2 * ‖(q : ℂ) ^ (n + 1)‖) := mul_le_mul_of_nonneg_left hden' (norm_nonneg _)
      _ = (2 * ‖w‖ * ‖(q : ℂ)‖) * ‖(q : ℂ)‖ ^ n := by simp [norm_pow, pow_succ]; ring
  have hxpos := hsum_pos hx0 hx
  have hxneg := hsum_neg hx0 hx
  have hypos := hsum_pos hy0 hy
  have hyneg := hsum_neg hy0 hy
  have hdiff_pos : Summable fun n : ℕ ↦
      (x / (x + (q : ℂ) ^ (n + 1 : ℤ)) - y / (y + (q : ℂ) ^ (n + 1 : ℤ))) :=
    (hxpos.sub hypos).congr fun n ↦ by ring
  have hdiff_neg : Summable fun n : ℕ ↦
      (x / (x + (q : ℂ) ^ (-(n + 1 : ℤ))) - y / (y + (q : ℂ) ^ (-(n + 1 : ℤ)))) :=
    hxneg.sub hyneg
  have hsplit_int : (∑' n : ℤ, (x / (x + (q : ℂ) ^ n) - y / (y + (q : ℂ) ^ n))) =
      (x / (x + 1) - y / (y + 1)) +
        ((∑' n : ℕ, (x / (x + (q : ℂ) ^ (n + 1 : ℤ)) - y / (y + (q : ℂ) ^ (n + 1 : ℤ)))) +
         (∑' n : ℕ, (x / (x + (q : ℂ) ^ (-(n + 1 : ℤ))) -
           y / (y + (q : ℂ) ^ (-(n + 1 : ℤ)))))) := by
    have hsum_int : Summable fun n : ℤ ↦
        (x / (x + (q : ℂ) ^ n) - y / (y + (q : ℂ) ^ n)) := by
      rw [summable_int_iff_summable_nat_and_neg]
      refine ⟨?_, ?_⟩
      · exact (summable_nat_add_iff 1).mp (hdiff_pos.congr fun n ↦ by push_cast; ring)
      · exact (summable_nat_add_iff 1).mp (hdiff_neg.congr fun n ↦ by push_cast; ring)
    have h1 := tsum_int_eq_zero_add_tsum_pnat hsum_int
    rw [tsum_pnat_eq_tsum_succ (f := fun k : ℕ ↦
          x / (x + (q : ℂ) ^ (k : ℤ)) - y / (y + (q : ℂ) ^ (k : ℤ))),
      tsum_pnat_eq_tsum_succ (f := fun k : ℕ ↦
          x / (x + (q : ℂ) ^ (-(k : ℤ))) - y / (y + (q : ℂ) ^ (-(k : ℤ))))] at h1
    simp only [zpow_zero] at h1
    rw [h1]
    have hpos_eq : (∑' n : ℕ, (x / (x + (q : ℂ) ^ ((n + 1 : ℕ) : ℤ)) -
          y / (y + (q : ℂ) ^ ((n + 1 : ℕ) : ℤ)))) =
        ∑' n : ℕ, (x / (x + (q : ℂ) ^ (n + 1 : ℤ)) - y / (y + (q : ℂ) ^ (n + 1 : ℤ))) :=
      tsum_congr fun n ↦ by push_cast; ring
    have hneg_eq : (∑' n : ℕ, (x / (x + (q : ℂ) ^ (-((n + 1 : ℕ) : ℤ))) -
          y / (y + (q : ℂ) ^ (-((n + 1 : ℕ) : ℤ))))) =
        ∑' n : ℕ, (x / (x + (q : ℂ) ^ (-(n + 1 : ℤ))) - y / (y + (q : ℂ) ^ (-(n + 1 : ℤ)))) :=
      tsum_congr fun n ↦ by push_cast; ring
    rw [hpos_eq, hneg_eq]; ring
  rw [mul_logDeriv_qThetaFn_eq hq0 hq1 hx0 hx, mul_logDeriv_qThetaFn_eq hq0 hq1 hy0 hy,
    hsplit_int]
  have hsub1 : (∑' n : ℕ, (x / (x + (q : ℂ) ^ (-(n + 1 : ℤ))) +
        (x / (x + (q : ℂ) ^ (n + 1 : ℤ)) - 1))) -
      (∑' n : ℕ, (y / (y + (q : ℂ) ^ (-(n + 1 : ℤ))) +
        (y / (y + (q : ℂ) ^ (n + 1 : ℤ)) - 1))) =
      (∑' n : ℕ, (x / (x + (q : ℂ) ^ (-(n + 1 : ℤ))) - y / (y + (q : ℂ) ^ (-(n + 1 : ℤ))))) +
        (∑' n : ℕ, (x / (x + (q : ℂ) ^ (n + 1 : ℤ)) - y / (y + (q : ℂ) ^ (n + 1 : ℤ)))) := by
    rw [← (hxneg.add hxpos).tsum_sub (hyneg.add hypos), ← hdiff_neg.tsum_add hdiff_pos]
    refine tsum_congr fun n ↦ by ring
  rw [show (x / (x + 1) + ∑' n : ℕ, (x / (x + (q : ℂ) ^ (-(n + 1 : ℤ))) +
        (x / (x + (q : ℂ) ^ (n + 1 : ℤ)) - 1))) -
      (y / (y + 1) + ∑' n : ℕ, (y / (y + (q : ℂ) ^ (-(n + 1 : ℤ))) +
        (y / (y + (q : ℂ) ^ (n + 1 : ℤ)) - 1))) =
      (x / (x + 1) - y / (y + 1)) +
        ((∑' n : ℕ, (x / (x + (q : ℂ) ^ (-(n + 1 : ℤ))) +
          (x / (x + (q : ℂ) ^ (n + 1 : ℤ)) - 1))) -
         (∑' n : ℕ, (y / (y + (q : ℂ) ^ (-(n + 1 : ℤ))) +
          (y / (y + (q : ℂ) ^ (n + 1 : ℤ)) - 1)))) by ring, hsub1]
  ring

/-- Termwise derivative of the logarithmic derivative `\eqref{lemmaparfrac2}`:
for $0 < q < 1$ and $x \notin \{0, -1, -q^{\pm 1}, -q^{\pm 2}, \dots\}$,
$$\left(\frac{x \theta_q'(x)}{\theta_q(x)}\right)' =
\sum_{n=-\infty}^{\infty} \frac{q^n}{(x + q^n)^2}.$$ -/
theorem deriv_mul_logDeriv_qThetaFn {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {x : ℂ}
    (hx0 : x ≠ 0) (hx : ∀ k : ℤ, x ≠ -((q : ℂ) ^ k)) :
    deriv (fun t : ℂ ↦ t * deriv (qThetaFn (q : ℂ)) t / qThetaFn (q : ℂ) t) x =
      ∑' n : ℤ, (q : ℂ) ^ n / (x + (q : ℂ) ^ n) ^ 2 := by
  have hqnorm := q_norm_lt_one' hq0 hq1
  have hqne := q_ne_zero' hq0
  have hxnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hdist_pos : ∃ δ : ℝ, 0 < δ ∧ ∀ n : ℤ, δ ≤ ‖x + (q : ℂ) ^ n‖ := by
    let N₁ : ℕ := Nat.ceil (Real.log (‖x‖ / 2) / Real.log q) + 1
    let N₂ : ℕ := Nat.ceil (Real.log (2 * ‖x‖) / (-Real.log q)) + 1
    have hlogq : Real.log q < 0 := Real.log_neg hq0 hq1
    have hqN₁ : ∀ n : ℕ, N₁ ≤ n → q ^ n ≤ ‖x‖ / 2 := fun n hn ↦ by
      have h1 : Real.log (‖x‖ / 2) / Real.log q ≤ (n : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast le_trans (Nat.le_add_right _ 1) hn)
      rw [div_le_iff_of_neg hlogq] at h1
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hq0, mul_comm]
      exact (Real.exp_le_exp.mpr h1).trans_eq (Real.exp_log (half_pos hxnorm))
    have hqN₂ : ∀ n : ℕ, N₂ ≤ n → 2 * ‖x‖ ≤ q ^ (-(n : ℤ)) := fun n hn ↦ by
      have h1 : Real.log (2 * ‖x‖) / (-Real.log q) ≤ (n : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast le_trans (Nat.le_add_right _ 1) hn)
      rw [div_le_iff₀ (neg_pos.mpr hlogq)] at h1
      rw [zpow_neg, zpow_natCast, ← Real.rpow_natCast, Real.rpow_def_of_pos hq0, ← Real.exp_neg]
      exact (Real.exp_log (mul_pos two_pos hxnorm)).symm.trans_le
        (Real.exp_le_exp.mpr (by linarith))
    let S : Finset ℤ := Finset.Icc (-(N₂ : ℤ)) (N₁ : ℤ)
    let mS : ℝ := S.inf' ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
      fun n ↦ ‖x + (q : ℂ) ^ n‖
    have hmS : 0 < mS := (Finset.lt_inf'_iff _).mpr fun n _ ↦ by
      have hne : x + (q : ℂ) ^ n ≠ 0 := by rw [← sub_neg_eq_add]; exact sub_ne_zero.mpr (hx n)
      exact norm_pos_iff.mpr hne
    refine ⟨min (min (‖x‖ / 2) ‖x‖) mS, lt_min (lt_min (half_pos hxnorm) hxnorm) hmS, fun n ↦ ?_⟩
    rcases le_or_gt (-(N₂ : ℤ)) n with hlo | hlo
    · rcases le_or_gt n (N₁ : ℤ) with hhi | hhi
      · exact (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_Icc.mpr ⟨hlo, hhi⟩))
      · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = (m : ℤ) := ⟨n.toNat, by omega⟩
        have hm : N₁ ≤ m := by omega
        have h1 := norm_sub_norm_le x (-((q : ℂ) ^ (m : ℤ)))
        rw [norm_neg, sub_neg_eq_add, zpow_natCast, Complex.norm_pow, Complex.norm_real,
          Real.norm_of_nonneg hq0.le] at h1
        rw [zpow_natCast]
        exact (min_le_left _ _).trans ((min_le_left _ _).trans (by linarith [hqN₁ m hm]))
    · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = -(m : ℤ) := ⟨(-n).toNat, by omega⟩
      have hm : N₂ ≤ m := by omega
      have h1 := norm_sub_norm_le ((q : ℂ) ^ (-(m : ℤ))) (-x)
      rw [norm_neg, sub_neg_eq_add, add_comm, Complex.norm_zpow, Complex.norm_real,
        Real.norm_of_nonneg hq0.le] at h1
      have h2 := hqN₂ m hm
      exact (min_le_left _ _).trans ((min_le_right _ _).trans (by linarith))
  obtain ⟨δ, hδ_pos, hδ_le⟩ := hdist_pos
  let r : ℝ := min (‖x‖ / 2) (δ / 2)
  have hr_pos : 0 < r := lt_min (half_pos hxnorm) (half_pos hδ_pos)
  have hball_ne : ∀ w ∈ Metric.ball x r, w ≠ 0 ∧ ∀ k : ℤ, w ≠ -((q : ℂ) ^ k) := fun w hw ↦ by
    rw [Metric.mem_ball, dist_eq_norm] at hw
    have hw_norm : ‖x‖ / 2 < ‖w‖ := by
      have := norm_sub_norm_le x w
      rw [norm_sub_rev] at this
      linarith [hw.trans_le (min_le_left _ _)]
    refine ⟨norm_pos_iff.mp ((half_pos hxnorm).trans hw_norm), fun k hk ↦ ?_⟩
    have hkd : δ / 2 < ‖w + (q : ℂ) ^ k‖ := by
      have := norm_sub_norm_le (x + (q : ℂ) ^ k) (x - w)
      rw [show (x + (q : ℂ) ^ k) - (x - w) = w + (q : ℂ) ^ k by ring, norm_sub_rev] at this
      linarith [hδ_le k, hw.trans_le (min_le_right _ _)]
    rw [hk, neg_add_cancel, norm_zero] at hkd
    linarith [half_pos hδ_pos]
  have hy1 : (1 : ℂ) ≠ 0 := one_ne_zero
  have hy1_np : ∀ k : ℤ, (1 : ℂ) ≠ -((q : ℂ) ^ k) := fun k hk ↦ by
    have hre := congrArg Complex.re hk
    rw [Complex.one_re, Complex.neg_re, ← Complex.ofReal_zpow, Complex.ofReal_re] at hre
    linarith [zpow_pos hq0 k]
  let g : ℤ → ℂ → ℂ := fun n w ↦ w / (w + (q : ℂ) ^ n) - x / (x + (q : ℂ) ^ n)
  let g' : ℤ → ℂ → ℂ := fun n w ↦ (q : ℂ) ^ n / (w + (q : ℂ) ^ n) ^ 2
  have hg_deriv : ∀ n w, w ∈ Metric.ball x r → HasDerivAt (g n) (g' n w) w := fun n w hw ↦ by
    have hwn := (hball_ne w hw).2 n
    have hadd : w + (q : ℂ) ^ n ≠ 0 := by rw [← sub_neg_eq_add]; exact sub_ne_zero.mpr hwn
    have hd := ((hasDerivAt_id w).div ((hasDerivAt_id w).add_const ((q : ℂ) ^ n)) hadd).sub_const
      (x / (x + (q : ℂ) ^ n))
    convert hd using 1
    · funext t; simp [g]
    · dsimp [g']; field_simp [hadd]; ring
  have hlogq : Real.log q < 0 := Real.log_neg hq0 hq1
  let N₃ : ℕ := Nat.ceil (Real.log (3 * ‖x‖) / (-Real.log q)) + 1
  have hqN₃ : ∀ m : ℕ, N₃ ≤ m → 3 * ‖x‖ ≤ q ^ (-(m : ℤ)) := fun m hm ↦ by
    have h1 : Real.log (3 * ‖x‖) / (-Real.log q) ≤ (m : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_trans (Nat.le_add_right _ 1) hm)
    rw [div_le_iff₀ (neg_pos.mpr hlogq)] at h1
    rw [zpow_neg, zpow_natCast, ← Real.rpow_natCast, Real.rpow_def_of_pos hq0, ← Real.exp_neg]
    exact (Real.exp_log (mul_pos (by norm_num) hxnorm)).symm.trans_le
      (Real.exp_le_exp.mpr (by linarith))
  let C₃ : ℝ := max 4 (max (4 / δ ^ 2) (4 * q ^ (-2 * (N₃ : ℤ)) / δ ^ 2))
  let u : ℤ → ℝ := fun n ↦ C₃ * q ^ n.natAbs
  have hu_sum : Summable u := by
    refine Summable.mul_left C₃ ?_
    rw [summable_int_iff_summable_nat_and_neg]
    exact ⟨(summable_geometric_of_lt_one hq0.le hq1).congr (fun n ↦ by simp),
      (summable_geometric_of_lt_one hq0.le hq1).congr (fun n ↦ by simp)⟩
  have hg_bd : ∀ n w, w ∈ Metric.ball x r → ‖g' n w‖ ≤ u n := fun n w hw ↦ by
    have hw_ball : ‖w - x‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hw
    have hw_lt : ‖w‖ < 3 * ‖x‖ / 2 := by
      have := norm_le_norm_add_norm_sub' w x
      linarith [hw_ball.trans_le (min_le_left _ _)]
    have hkd : δ / 2 ≤ ‖w + (q : ℂ) ^ n‖ := by
      have := norm_sub_norm_le (x + (q : ℂ) ^ n) (x - w)
      rw [show (x + (q : ℂ) ^ n) - (x - w) = w + (q : ℂ) ^ n by ring, norm_sub_rev] at this
      linarith [hδ_le n, hw_ball.trans_le (min_le_right _ _)]
    have h4C : 4 / δ ^ 2 ≤ C₃ := (le_max_left _ _).trans (le_max_right _ _)
    dsimp [g', u]
    rw [norm_div, norm_pow, Complex.norm_zpow, Complex.norm_real, Real.norm_of_nonneg hq0.le]
    rcases le_or_gt 0 n with hn | hn
    · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = (m : ℤ) := ⟨n.toNat, by omega⟩
      simp only [Int.natAbs_natCast, zpow_natCast]
      calc q ^ m / ‖w + (q : ℂ) ^ (m : ℕ)‖ ^ 2
          ≤ q ^ m / (δ / 2) ^ 2 :=
            div_le_div_of_nonneg_left (pow_nonneg hq0.le _) (by positivity)
              (pow_le_pow_left₀ (by positivity) hkd 2)
        _ = (4 / δ ^ 2) * q ^ m := by ring
        _ ≤ C₃ * q ^ m := mul_le_mul_of_nonneg_right h4C (pow_nonneg hq0.le _)
    · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = -(m : ℤ) := ⟨(-n).toNat, by omega⟩
      simp only [Int.natAbs_neg, Int.natAbs_natCast]
      rcases lt_or_ge m N₃ with hm | hm
      · have h1 : q ^ (-(m : ℤ)) / (δ / 2) ^ 2 = (4 * q ^ (-2 * (m : ℤ)) / δ ^ 2) * q ^ m := by
          rw [show (-2 * (m : ℤ)) = -(m : ℤ) + -(m : ℤ) by ring, zpow_add₀ hq0.ne',
            zpow_neg, zpow_natCast]
          field_simp [hq0.ne']; ring
        have h2 : q ^ (-2 * (m : ℤ)) ≤ q ^ (-2 * (N₃ : ℤ)) :=
          zpow_le_zpow_right_of_le_one₀ hq0 hq1.le (by omega)
        calc q ^ (-(m : ℤ)) / ‖w + (q : ℂ) ^ (-(m : ℤ))‖ ^ 2
            ≤ q ^ (-(m : ℤ)) / (δ / 2) ^ 2 :=
              div_le_div_of_nonneg_left (zpow_nonneg hq0.le _) (by positivity)
                (pow_le_pow_left₀ (by positivity) hkd 2)
          _ = (4 * q ^ (-2 * (m : ℤ)) / δ ^ 2) * q ^ m := h1
          _ ≤ (4 * q ^ (-2 * (N₃ : ℤ)) / δ ^ 2) * q ^ m := by gcongr
          _ ≤ C₃ * q ^ m :=
              mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _))
                (pow_nonneg hq0.le _)
      · have hbig := hqN₃ m hm
        have hden : q ^ (-(m : ℤ)) / 2 ≤ ‖w + (q : ℂ) ^ (-(m : ℤ))‖ := by
          have := norm_sub_norm_le ((q : ℂ) ^ (-(m : ℤ))) (-w)
          simp only [norm_neg, sub_neg_eq_add, add_comm, Complex.norm_zpow, Complex.norm_real,
            Real.norm_of_nonneg hq0.le] at this
          linarith
        have hqm_pos : 0 < q ^ (-(m : ℤ)) := zpow_pos hq0 _
        calc q ^ (-(m : ℤ)) / ‖w + (q : ℂ) ^ (-(m : ℤ))‖ ^ 2
            ≤ q ^ (-(m : ℤ)) / (q ^ (-(m : ℤ)) / 2) ^ 2 :=
              div_le_div_of_nonneg_left hqm_pos.le (by positivity)
                (pow_le_pow_left₀ (by positivity) hden 2)
          _ = 4 * q ^ m := by rw [zpow_neg, zpow_natCast]; field_simp [pow_ne_zero m hq0.ne']; ring
          _ ≤ C₃ * q ^ m := mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hq0.le _)
  have hg_sum0 : Summable fun n : ℤ ↦ g n x := by
    simp only [g, sub_self, summable_zero]
  have hderiv_tsum : HasDerivAt (fun w : ℂ ↦ ∑' n : ℤ, g n w)
      (∑' n : ℤ, g' n x) x :=
    hasDerivAt_tsum_of_isPreconnected hu_sum Metric.isOpen_ball
      (convex_ball x r).isPreconnected hg_deriv hg_bd (Metric.mem_ball_self hr_pos) hg_sum0
      (Metric.mem_ball_self hr_pos)
  have hcongr : (fun w : ℂ ↦ ∑' n : ℤ, g n w) =ᶠ[𝓝 x]
      (fun w : ℂ ↦ w * deriv (qThetaFn (q : ℂ)) w / qThetaFn (q : ℂ) w -
        x * deriv (qThetaFn (q : ℂ)) x / qThetaFn (q : ℂ) x) := by
    filter_upwards [Metric.ball_mem_nhds x hr_pos] with w hw
    exact (logDeriv_qThetaFn_sub hq0 hq1 (hball_ne w hw).1 hx0 (hball_ne w hw).2 hx).symm
  have hderiv_sub : HasDerivAt
      (fun w : ℂ ↦ w * deriv (qThetaFn (q : ℂ)) w / qThetaFn (q : ℂ) w -
        x * deriv (qThetaFn (q : ℂ)) x / qThetaFn (q : ℂ) x)
      (∑' n : ℤ, g' n x) x := hderiv_tsum.congr_of_eventuallyEq hcongr.symm
  have hderiv_main : HasDerivAt
      (fun w : ℂ ↦ w * deriv (qThetaFn (q : ℂ)) w / qThetaFn (q : ℂ) w)
      (∑' n : ℤ, g' n x) x := by
    simpa only [sub_add_cancel] using hderiv_sub.add_const
      (x * deriv (qThetaFn (q : ℂ)) x / qThetaFn (q : ℂ) x)
  exact hderiv_main.deriv

private lemma qThetaFn_inv_logDeriv {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {y : ℂ} (hy0 : y ≠ 0)
    (hy : ∀ k : ℤ, y ≠ -((q : ℂ) ^ k)) :
    y⁻¹ * deriv (qThetaFn (q : ℂ)) y⁻¹ / qThetaFn (q : ℂ) y⁻¹ =
      1 - y * deriv (qThetaFn (q : ℂ)) y / qThetaFn (q : ℂ) y := by
  have hqnorm := q_norm_lt_one' hq0 hq1
  have hyinv0 : y⁻¹ ≠ 0 := inv_ne_zero hy0
  have hθy : qThetaFn (q : ℂ) y ≠ 0 := qThetaFn_ne_zero hqnorm hy0 hy
  have hθyinv : qThetaFn (q : ℂ) y⁻¹ ≠ 0 := by
    rw [qThetaFn_inv hqnorm hy0]; exact mul_ne_zero hyinv0 hθy
  have hd_eq : (fun t : ℂ ↦ qThetaFn (q : ℂ) t⁻¹) =ᶠ[𝓝 y]
      (fun t : ℂ ↦ t⁻¹ * qThetaFn (q : ℂ) t) := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hy0] with t ht
    exact qThetaFn_inv hqnorm ht
  have hd1 : HasDerivAt (fun t : ℂ ↦ qThetaFn (q : ℂ) t⁻¹)
      (deriv (qThetaFn (q : ℂ)) y⁻¹ * (-(y ^ 2)⁻¹)) y :=
    (qThetaFn_differentiableAt hq0 hq1 hyinv0).hasDerivAt.comp y (hasDerivAt_inv hy0)
  have hd2 : HasDerivAt (fun t : ℂ ↦ t⁻¹ * qThetaFn (q : ℂ) t)
      (-(y ^ 2)⁻¹ * qThetaFn (q : ℂ) y + y⁻¹ * deriv (qThetaFn (q : ℂ)) y) y :=
    (hasDerivAt_inv hy0).mul (qThetaFn_differentiableAt hq0 hq1 hy0).hasDerivAt
  have hdeq := (hd1.congr_of_eventuallyEq hd_eq.symm).unique hd2
  have hdeq' : deriv (qThetaFn (q : ℂ)) (1 / y) =
      qThetaFn (q : ℂ) y - y * deriv (qThetaFn (q : ℂ)) y := by
    rw [← one_div] at hdeq
    field_simp [hy0] at hdeq
    linear_combination -hdeq
  rw [qThetaFn_inv hqnorm hy0, ← one_div, hdeq']
  field_simp [hy0, hθy]

private lemma jacobiTheta₁_eq_mul_qThetaFn {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (u : ℂ) :
    jacobiTheta₁ u ((Real.log q : ℂ) / (2 * Real.pi * Complex.I)) =
      Complex.I * Complex.exp (2 * Real.pi * Complex.I *
        ((Real.log q : ℂ) / (2 * Real.pi * Complex.I)) / 8) *
        Complex.exp (-Complex.I * u) *
        qThetaFn (q : ℂ) (-Complex.exp (2 * Complex.I * u)) := by
  let τ : ℂ := (Real.log q : ℂ) / (2 * Real.pi * Complex.I)
  have hτ : 0 < τ.im := by
    have hlogq : Real.log q < 0 := Real.log_neg hq0 hq1
    have hτim : τ.im = -Real.log q / (2 * Real.pi) := by
      dsimp [τ]
      rw [show (2 * Real.pi * Complex.I : ℂ) = ((2 * Real.pi : ℝ) : ℂ) * Complex.I by
        push_cast; ring, div_mul_eq_div_div, div_I, Complex.neg_im, Complex.mul_im,
        Complex.I_re, Complex.I_im, Complex.div_ofReal_re, Complex.div_ofReal_im]
      simp; ring
    rw [hτim]; exact div_pos (neg_pos.mpr hlogq) (by positivity)
  have hexpq : Complex.exp (2 * Real.pi * Complex.I * τ) = (q : ℂ) := by
    dsimp [τ]
    have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    rw [mul_div_cancel₀ _ h2piI, ← Complex.ofReal_exp, Real.exp_log hq0]
  rw [jacobiTheta₁_eq_mul_qPochhammerInf_exp hτ u, hexpq]
  have hexp_neg2 : Complex.exp (-2 * Complex.I * u) = (Complex.exp (2 * Complex.I * u))⁻¹ := by
    rw [show (-2 * Complex.I * u) = -(2 * Complex.I * u) by ring, Complex.exp_neg]
  have hqnorm := q_norm_lt_one' hq0 hq1
  have hm2_tail : Multipliable fun n : ℕ ↦
      1 - (q : ℂ) ^ (n + 1 + 1) * (Complex.exp (2 * Complex.I * u))⁻¹ :=
    (TauCeti.multipliable_one_sub_pow_mul hqnorm
      ((q : ℂ) * (Complex.exp (2 * Complex.I * u))⁻¹)).congr fun n ↦ by ring
  have hqp2 : TauCeti.qPochhammerInf ((q : ℂ) * Complex.exp (-2 * Complex.I * u)) (q : ℂ) =
      ∏' n : ℕ, (1 - (q : ℂ) ^ (n + 1) * (Complex.exp (2 * Complex.I * u))⁻¹) := by
    have h1 : TauCeti.qPochhammerInf ((q : ℂ) * Complex.exp (-2 * Complex.I * u)) (q : ℂ) =
        (1 - (q : ℂ) * (Complex.exp (2 * Complex.I * u))⁻¹) *
          ∏' n : ℕ, (1 - (q : ℂ) ^ (n + 1) * ((q : ℂ) * (Complex.exp (2 * Complex.I * u))⁻¹)) := by
      rw [TauCeti.qPochhammerInf_def, hexp_neg2]
    have h2 : ∏' n : ℕ, (1 - (q : ℂ) ^ (n + 1) * (Complex.exp (2 * Complex.I * u))⁻¹) =
        (1 - (q : ℂ) ^ (0 + 1) * (Complex.exp (2 * Complex.I * u))⁻¹) *
          ∏' n : ℕ, (1 - (q : ℂ) ^ (n + 1 + 1) * (Complex.exp (2 * Complex.I * u))⁻¹) :=
      tprod_eq_zero_mul' hm2_tail
    rw [h1, h2]
    congr 1
    · simp only [zero_add, pow_one]
    · refine tprod_congr fun n ↦ by ring
  rw [TauCeti.qPochhammerInf_def (Complex.exp (2 * Complex.I * u)) (q : ℂ), hqp2,
    qThetaFn_def, neg_neg, TauCeti.qTheta_eq_mul_tprod_mul_tprod hqnorm]
  dsimp [τ]
  simp only [mul_assoc]

private lemma logDeriv_jacobiTheta₁_eq_qThetaFn {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {u : ℂ}
    (hu : ∀ k : ℤ, -Complex.exp (2 * Complex.I * u) ≠ -((q : ℂ) ^ k)) :
    logDeriv (fun t : ℂ ↦ jacobiTheta₁ t ((Real.log q : ℂ) / (2 * Real.pi * Complex.I))) u =
      -Complex.I + 2 * Complex.I *
        ((-Complex.exp (2 * Complex.I * u)) *
          deriv (qThetaFn (q : ℂ)) (-Complex.exp (2 * Complex.I * u)) /
          qThetaFn (q : ℂ) (-Complex.exp (2 * Complex.I * u))) := by
  let τ : ℂ := (Real.log q : ℂ) / (2 * Real.pi * Complex.I)
  let c₀ : ℂ := Complex.I * Complex.exp (2 * Real.pi * Complex.I * τ / 8)
  let w : ℂ := -Complex.exp (2 * Complex.I * u)
  have hw0 : w ≠ 0 := neg_ne_zero.mpr (Complex.exp_ne_zero _)
  have hc₀ : c₀ ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.exp_ne_zero _)
  have hθw : qThetaFn (q : ℂ) w ≠ 0 := qThetaFn_ne_zero (q_norm_lt_one' hq0 hq1) hw0 hu
  have hfun : (fun t : ℂ ↦ jacobiTheta₁ t τ) =
      fun t : ℂ ↦ c₀ * Complex.exp (-Complex.I * t) *
        qThetaFn (q : ℂ) (-Complex.exp (2 * Complex.I * t)) :=
    funext (jacobiTheta₁_eq_mul_qThetaFn hq0 hq1)
  have hd_exp : HasDerivAt (fun t : ℂ ↦ Complex.exp (-Complex.I * t))
      (-Complex.I * Complex.exp (-Complex.I * u)) u := by
    simpa [mul_comm] using ((hasDerivAt_id u).const_mul (-Complex.I)).cexp
  have hd_θ : HasDerivAt (fun t : ℂ ↦ qThetaFn (q : ℂ) (-Complex.exp (2 * Complex.I * t)))
      (deriv (qThetaFn (q : ℂ)) w * (-(2 * Complex.I * Complex.exp (2 * Complex.I * u)))) u := by
    have hcomp := (qThetaFn_differentiableAt hq0 hq1 hw0).hasDerivAt.comp u
      ((hasDerivAt_id u).const_mul (2 * Complex.I)).cexp.neg
    simpa [Function.comp_def, Pi.neg_apply, id_eq, w, mul_comm, mul_left_comm, mul_assoc]
      using hcomp
  have hd_full : HasDerivAt (fun t : ℂ ↦ jacobiTheta₁ t τ)
      (c₀ * ((-Complex.I * Complex.exp (-Complex.I * u)) * qThetaFn (q : ℂ) w +
        Complex.exp (-Complex.I * u) *
          (deriv (qThetaFn (q : ℂ)) w *
            (-(2 * Complex.I * Complex.exp (2 * Complex.I * u)))))) u := by
    rw [hfun]; exact ((hd_exp.mul hd_θ).const_mul c₀).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ by dsimp; ring)
  rw [logDeriv_apply, hd_full.deriv, jacobiTheta₁_eq_mul_qThetaFn hq0 hq1 u]
  have hexp0 : Complex.exp (-Complex.I * u) ≠ 0 := Complex.exp_ne_zero _
  change c₀ * ((-Complex.I * Complex.exp (-Complex.I * u)) * qThetaFn (q : ℂ) w +
      Complex.exp (-Complex.I * u) *
        (deriv (qThetaFn (q : ℂ)) w * (-(2 * Complex.I * Complex.exp (2 * Complex.I * u))))) /
    (c₀ * Complex.exp (-Complex.I * u) * qThetaFn (q : ℂ) w) =
    -Complex.I + 2 * Complex.I * (w * deriv (qThetaFn (q : ℂ)) w / qThetaFn (q : ℂ) w)
  have hnegw : -Complex.exp (2 * Complex.I * u) = w := rfl
  field_simp [hc₀, hexp0, hθw]
  dsimp [w]; ring

/-- Four-term logarithmic-derivative addition formula `\eqref{lemmaparfrac3}`:
for $0 < q < 1$ and $x, y, z$ avoiding $0$ and the poles $-q^k$,
$$\frac{x\theta_q'(x)}{\theta_q(x)} - \frac{x\theta_q'(x/z)}{z\theta_q(x/z)}
  - \frac{y\theta_q'(y)}{\theta_q(y)} + \frac{y\theta_q'(y/z)}{z\theta_q(y/z)}
= \frac{(q; q)_\infty^3 \theta_q(-z) \theta_q(-x/y) \theta_q(-xy/z)}
       {\theta_q(x)\theta_q(y)\theta_q(x/z)\theta_q(z/y)}.$$ -/
theorem four_term_logDeriv_qThetaFn {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {x y z : ℂ}
    (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hz0 : z ≠ 0)
    (hx : ∀ k : ℤ, x ≠ -((q : ℂ) ^ k)) (hy : ∀ k : ℤ, y ≠ -((q : ℂ) ^ k))
    (hxz : ∀ k : ℤ, x / z ≠ -((q : ℂ) ^ k)) (hzy : ∀ k : ℤ, z / y ≠ -((q : ℂ) ^ k)) :
    x * deriv (qThetaFn (q : ℂ)) x / qThetaFn (q : ℂ) x -
      (x / z) * deriv (qThetaFn (q : ℂ)) (x / z) / qThetaFn (q : ℂ) (x / z) -
      y * deriv (qThetaFn (q : ℂ)) y / qThetaFn (q : ℂ) y +
      (y / z) * deriv (qThetaFn (q : ℂ)) (y / z) / qThetaFn (q : ℂ) (y / z) =
      TauCeti.qPochhammerInf (q : ℂ) (q : ℂ) ^ 3 *
        qThetaFn (q : ℂ) (-z) * qThetaFn (q : ℂ) (-x / y) *
        qThetaFn (q : ℂ) (-x * y / z) /
        (qThetaFn (q : ℂ) x * qThetaFn (q : ℂ) y *
          qThetaFn (q : ℂ) (x / z) * qThetaFn (q : ℂ) (z / y)) := by
  have hqnorm := q_norm_lt_one' hq0 hq1
  have h2I : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  let τ : ℂ := (Real.log q : ℂ) / (2 * Real.pi * Complex.I)
  have hτ : 0 < τ.im := by
    have hlogq : Real.log q < 0 := Real.log_neg hq0 hq1
    have hτim : τ.im = -Real.log q / (2 * Real.pi) := by
      dsimp [τ]
      rw [show (2 * Real.pi * Complex.I : ℂ) = ((2 * Real.pi : ℝ) : ℂ) * Complex.I by
        push_cast; ring, div_mul_eq_div_div, div_I, Complex.neg_im, Complex.mul_im,
        Complex.I_re, Complex.I_im, Complex.div_ofReal_re, Complex.div_ofReal_im]
      simp; ring
    rw [hτim]; exact div_pos (neg_pos.mpr hlogq) (by positivity)
  have hexpq : Complex.exp (2 * Real.pi * Complex.I * τ) = (q : ℂ) := by
    dsimp [τ]
    have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    rw [mul_div_cancel₀ _ h2piI, ← Complex.ofReal_exp, Real.exp_log hq0]
  let y₁ : ℂ := Complex.log (-x) / (2 * Complex.I)
  let y₂ : ℂ := Complex.log (-y⁻¹) / (2 * Complex.I)
  let y₃ : ℂ := Complex.log (-(y / z)) / (2 * Complex.I)
  have hw₁ : -Complex.exp (2 * Complex.I * y₁) = x := by
    dsimp [y₁]; rw [mul_div_cancel₀ _ h2I, Complex.exp_log (neg_ne_zero.mpr hx0), neg_neg]
  have hw₂ : -Complex.exp (2 * Complex.I * y₂) = y⁻¹ := by
    dsimp [y₂]
    rw [mul_div_cancel₀ _ h2I, Complex.exp_log (neg_ne_zero.mpr (inv_ne_zero hy0)), neg_neg]
  have hw₃ : -Complex.exp (2 * Complex.I * y₃) = y / z := by
    dsimp [y₃]
    rw [mul_div_cancel₀ _ h2I, Complex.exp_log (neg_ne_zero.mpr (div_ne_zero hy0 hz0)), neg_neg]
  have hw₁₂₃ : -Complex.exp (2 * Complex.I * (y₁ + y₂ + y₃)) = x / z := by
    rw [mul_add, mul_add, Complex.exp_add, Complex.exp_add,
      show Complex.exp (2 * Complex.I * y₁) = -x by linear_combination -hw₁,
      show Complex.exp (2 * Complex.I * y₂) = -y⁻¹ by linear_combination -hw₂,
      show Complex.exp (2 * Complex.I * y₃) = -(y / z) by linear_combination -hw₃]
    field_simp [hy0, hz0]
  have hw₁₂ : -Complex.exp (2 * Complex.I * (y₁ + y₂)) = -x / y := by
    rw [mul_add, Complex.exp_add,
      show Complex.exp (2 * Complex.I * y₁) = -x by linear_combination -hw₁,
      show Complex.exp (2 * Complex.I * y₂) = -y⁻¹ by linear_combination -hw₂]
    ring
  have hw₂₃ : -Complex.exp (2 * Complex.I * (y₂ + y₃)) = -z⁻¹ := by
    rw [mul_add, Complex.exp_add,
      show Complex.exp (2 * Complex.I * y₂) = -y⁻¹ by linear_combination -hw₂,
      show Complex.exp (2 * Complex.I * y₃) = -(y / z) by linear_combination -hw₃]
    field_simp [hy0, hz0]
  have hw₁₃ : -Complex.exp (2 * Complex.I * (y₁ + y₃)) = -x * y / z := by
    rw [mul_add, Complex.exp_add,
      show Complex.exp (2 * Complex.I * y₁) = -x by linear_combination -hw₁,
      show Complex.exp (2 * Complex.I * y₃) = -(y / z) by linear_combination -hw₃]
    ring
  have hy_inv_np : ∀ k : ℤ, y⁻¹ ≠ -((q : ℂ) ^ k) := fun k hk ↦ hy (-k) (by
    rw [zpow_neg, ← inv_neg, ← inv_inv y, inv_inj]; exact hk)
  have hyz_np : ∀ k : ℤ, y / z ≠ -((q : ℂ) ^ k) := fun k hk ↦ hzy (-k) (by
    rw [zpow_neg, ← inv_neg, ← inv_div, inv_inj]; exact hk)
  have hθ_x : qThetaFn (q : ℂ) x ≠ 0 := qThetaFn_ne_zero hqnorm hx0 hx
  have hθ_y : qThetaFn (q : ℂ) y ≠ 0 := qThetaFn_ne_zero hqnorm hy0 hy
  have hθ_xz : qThetaFn (q : ℂ) (x / z) ≠ 0 := qThetaFn_ne_zero hqnorm (div_ne_zero hx0 hz0) hxz
  have hθ_zy : qThetaFn (q : ℂ) (z / y) ≠ 0 := qThetaFn_ne_zero hqnorm (div_ne_zero hz0 hy0) hzy
  let c₀ : ℂ := Complex.I * Complex.exp (2 * Real.pi * Complex.I * τ / 8)
  have hc₀_ne : c₀ ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.exp_ne_zero _)
  have hjt_ne : ∀ u : ℂ, qThetaFn (q : ℂ) (-Complex.exp (2 * Complex.I * u)) ≠ 0 →
      jacobiTheta₁ u τ ≠ 0 := fun u hu ↦ by
    rw [jacobiTheta₁_eq_mul_qThetaFn hq0 hq1 u]
    exact mul_ne_zero (mul_ne_zero hc₀_ne (Complex.exp_ne_zero _)) hu
  have h4 := logDeriv_jacobiTheta₁_four_term hτ
    (hjt_ne y₁ (by rwa [hw₁]))
    (hjt_ne y₂ (by rw [hw₂, qThetaFn_inv hqnorm hy0]; exact mul_ne_zero (inv_ne_zero hy0) hθ_y))
    (hjt_ne y₃ (by
      rw [hw₃, show y / z = (z / y)⁻¹ by rw [inv_div], qThetaFn_inv hqnorm (div_ne_zero hz0 hy0)]
      exact mul_ne_zero (inv_ne_zero (div_ne_zero hz0 hy0)) hθ_zy))
    (hjt_ne (y₁ + y₂ + y₃) (by rwa [hw₁₂₃]))
  have hlhs1 : logDeriv (fun w ↦ jacobiTheta₁ w τ) y₁ =
      -Complex.I + 2 * Complex.I * (x * deriv (qThetaFn (q : ℂ)) x / qThetaFn (q : ℂ) x) := by
    have := logDeriv_jacobiTheta₁_eq_qThetaFn hq0 hq1 (u := y₁) (by simpa [hw₁] using hx)
    simpa [hw₁] using this
  have hlhs2 : logDeriv (fun w ↦ jacobiTheta₁ w τ) y₂ =
      Complex.I - 2 * Complex.I * (y * deriv (qThetaFn (q : ℂ)) y / qThetaFn (q : ℂ) y) := by
    have := logDeriv_jacobiTheta₁_eq_qThetaFn hq0 hq1 (u := y₂) (by simpa [hw₂] using hy_inv_np)
    rw [hw₂, qThetaFn_inv_logDeriv hq0 hq1 hy0 hy] at this
    linear_combination this
  have hlhs3 : logDeriv (fun w ↦ jacobiTheta₁ w τ) y₃ =
      -Complex.I + 2 * Complex.I *
        ((y / z) * deriv (qThetaFn (q : ℂ)) (y / z) / qThetaFn (q : ℂ) (y / z)) := by
    have := logDeriv_jacobiTheta₁_eq_qThetaFn hq0 hq1 (u := y₃) (by simpa [hw₃] using hyz_np)
    simpa [hw₃] using this
  have hlhs123 : logDeriv (fun w ↦ jacobiTheta₁ w τ) (y₁ + y₂ + y₃) =
      -Complex.I + 2 * Complex.I *
        ((x / z) * deriv (qThetaFn (q : ℂ)) (x / z) / qThetaFn (q : ℂ) (x / z)) := by
    have := logDeriv_jacobiTheta₁_eq_qThetaFn hq0 hq1 (u := y₁ + y₂ + y₃)
      (by simpa [hw₁₂₃] using hxz)
    simpa [hw₁₂₃] using this
  rw [hlhs1, hlhs2, hlhs3, hlhs123] at h4
  have hlhs_simp : (-Complex.I + 2 * Complex.I *
        (x * deriv (qThetaFn (q : ℂ)) x / qThetaFn (q : ℂ) x)) +
      (Complex.I - 2 * Complex.I *
        (y * deriv (qThetaFn (q : ℂ)) y / qThetaFn (q : ℂ) y)) +
      (-Complex.I + 2 * Complex.I *
        ((y / z) * deriv (qThetaFn (q : ℂ)) (y / z) / qThetaFn (q : ℂ) (y / z))) -
      (-Complex.I + 2 * Complex.I *
        ((x / z) * deriv (qThetaFn (q : ℂ)) (x / z) / qThetaFn (q : ℂ) (x / z))) =
      2 * Complex.I *
        (x * deriv (qThetaFn (q : ℂ)) x / qThetaFn (q : ℂ) x -
          (x / z) * deriv (qThetaFn (q : ℂ)) (x / z) / qThetaFn (q : ℂ) (x / z) -
          y * deriv (qThetaFn (q : ℂ)) y / qThetaFn (q : ℂ) y +
          (y / z) * deriv (qThetaFn (q : ℂ)) (y / z) / qThetaFn (q : ℂ) (y / z)) := by
    ring
  rw [hlhs_simp] at h4
  have hc₀_val : deriv (fun w ↦ jacobiTheta₁ w τ) 0 =
      (-2 * Complex.I) * c₀ * TauCeti.qPochhammerInf (q : ℂ) (q : ℂ) ^ 3 := by
    rw [deriv_jacobiTheta₁_zero hτ, hexpq]
    dsimp [c₀]; ring_nf; rw [Complex.I_sq]; ring
  have hj1 := jacobiTheta₁_eq_mul_qThetaFn hq0 hq1 y₁
  have hj2 := jacobiTheta₁_eq_mul_qThetaFn hq0 hq1 y₂
  have hj3 := jacobiTheta₁_eq_mul_qThetaFn hq0 hq1 y₃
  have hj123 := jacobiTheta₁_eq_mul_qThetaFn hq0 hq1 (y₁ + y₂ + y₃)
  have hj12 := jacobiTheta₁_eq_mul_qThetaFn hq0 hq1 (y₁ + y₂)
  have hj23 := jacobiTheta₁_eq_mul_qThetaFn hq0 hq1 (y₂ + y₃)
  have hj13 := jacobiTheta₁_eq_mul_qThetaFn hq0 hq1 (y₁ + y₃)
  rw [hw₁] at hj1
  rw [hw₂, qThetaFn_inv hqnorm hy0] at hj2
  rw [hw₃, show y / z = (z / y)⁻¹ by rw [inv_div], qThetaFn_inv hqnorm (div_ne_zero hz0 hy0),
    inv_div] at hj3
  rw [hw₁₂₃] at hj123
  rw [hw₁₂] at hj12
  rw [hw₂₃, show -z⁻¹ = (-z)⁻¹ by rw [inv_neg], qThetaFn_inv hqnorm (neg_ne_zero.mpr hz0)] at hj23
  rw [hw₁₃] at hj13
  let e1 := Complex.exp (-Complex.I * y₁)
  let e2 := Complex.exp (-Complex.I * y₂)
  let e3 := Complex.exp (-Complex.I * y₃)
  let e123 := Complex.exp (-Complex.I * (y₁ + y₂ + y₃))
  have he1 : e1 ≠ 0 := Complex.exp_ne_zero _
  have he2 : e2 ≠ 0 := Complex.exp_ne_zero _
  have he3 : e3 ≠ 0 := Complex.exp_ne_zero _
  have he123 : e123 ≠ 0 := Complex.exp_ne_zero _
  have hnum_exp : Complex.exp (-Complex.I * (y₁ + y₂)) * Complex.exp (-Complex.I * (y₂ + y₃)) *
      Complex.exp (-Complex.I * (y₁ + y₃)) = e1 * e2 * e3 * e123 := by
    dsimp [e1, e2, e3, e123]
    simp only [← Complex.exp_add]
    congr 1; ring
  have hprod_ne : e1 * e2 * e3 * e123 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero he1 he2) he3) he123
  have hrhs_simp :
      deriv (fun w ↦ jacobiTheta₁ w τ) 0 * jacobiTheta₁ (y₁ + y₂) τ *
          jacobiTheta₁ (y₂ + y₃) τ * jacobiTheta₁ (y₁ + y₃) τ /
        (jacobiTheta₁ y₁ τ * jacobiTheta₁ y₂ τ * jacobiTheta₁ y₃ τ *
          jacobiTheta₁ (y₁ + y₂ + y₃) τ) =
      2 * Complex.I *
        (TauCeti.qPochhammerInf (q : ℂ) (q : ℂ) ^ 3 * qThetaFn (q : ℂ) (-z) *
          qThetaFn (q : ℂ) (-x / y) * qThetaFn (q : ℂ) (-x * y / z) /
          (qThetaFn (q : ℂ) x * qThetaFn (q : ℂ) y *
            qThetaFn (q : ℂ) (x / z) * qThetaFn (q : ℂ) (z / y))) := by
    rw [hc₀_val, hj1, hj2, hj3, hj123, hj12, hj23, hj13]
    change ((-2 * Complex.I) * c₀ * TauCeti.qPochhammerInf (q : ℂ) (q : ℂ) ^ 3) *
        (c₀ * Complex.exp (-Complex.I * (y₁ + y₂)) * qThetaFn (q : ℂ) (-x / y)) *
        (c₀ * Complex.exp (-Complex.I * (y₂ + y₃)) * ((-z)⁻¹ * qThetaFn (q : ℂ) (-z))) *
        (c₀ * Complex.exp (-Complex.I * (y₁ + y₃)) * qThetaFn (q : ℂ) (-x * y / z)) /
      ((c₀ * e1 * qThetaFn (q : ℂ) x) *
        (c₀ * e2 * (y⁻¹ * qThetaFn (q : ℂ) y)) *
        (c₀ * e3 * (y / z * qThetaFn (q : ℂ) (z / y))) *
        (c₀ * e123 * qThetaFn (q : ℂ) (x / z))) = _
    calc _ = (-2 * Complex.I) *
          (Complex.exp (-Complex.I * (y₁ + y₂)) * Complex.exp (-Complex.I * (y₂ + y₃)) *
            Complex.exp (-Complex.I * (y₁ + y₃)) / (e1 * e2 * e3 * e123)) *
          ((-1) * (TauCeti.qPochhammerInf (q : ℂ) (q : ℂ) ^ 3 * qThetaFn (q : ℂ) (-z) *
            qThetaFn (q : ℂ) (-x / y) * qThetaFn (q : ℂ) (-x * y / z) /
            (qThetaFn (q : ℂ) x * qThetaFn (q : ℂ) y *
              qThetaFn (q : ℂ) (x / z) * qThetaFn (q : ℂ) (z / y)))) := by
          field_simp [hc₀_ne, he1, he2, he3, he123, hy0, hz0, hθ_x, hθ_y, hθ_xz, hθ_zy]
      _ = (-2 * Complex.I) * 1 * ((-1) * _) := by rw [hnum_exp, div_self hprod_ne]
      _ = _ := by ring
  rw [hrhs_simp] at h4
  exact mul_left_cancel₀ h2I h4

/-- Difference of two $\lambda$-resummations `\eqref{difflambdas}`:
$P_q^{(d)}(z; \lambda_1) - P_q^{(d)}(z; \lambda_2) =
\frac{\lambda_1 \theta_q'(\lambda_1)}{\theta_q(\lambda_1)} -
\frac{\lambda_1 \theta_q'(\lambda_1/z)}{z \theta_q(\lambda_1/z)} -
\frac{\lambda_2 \theta_q'(\lambda_2)}{\theta_q(\lambda_2)} +
\frac{\lambda_2 \theta_q'(\lambda_2/z)}{z \theta_q(\lambda_2/z)} =
\frac{(q;q)_\infty^3 \theta_q(-z) \theta_q(-\lambda_1/\lambda_2)
\theta_q(-\lambda_1\lambda_2/z)}
{\theta_q(\lambda_1)\theta_q(\lambda_2)\theta_q(\lambda_1/z)\theta_q(z/\lambda_2)}$. -/
theorem pUniversalD_sub_pUniversalD {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {z lam₁ lam₂ : ℂ}
    (h1 : lam₁ ≠ 0) (h2 : lam₂ ≠ 0) (hz : z ≠ 0)
    (hl1 : ∀ k : ℤ, lam₁ ≠ -((q : ℂ) ^ k)) (hl2 : ∀ k : ℤ, lam₂ ≠ -((q : ℂ) ^ k))
    (hl1z : ∀ k : ℤ, lam₁ / z ≠ -((q : ℂ) ^ k)) (hzl2 : ∀ k : ℤ, z / lam₂ ≠ -((q : ℂ) ^ k)) :
    pUniversalD q z lam₁ - pUniversalD q z lam₂ =
      lam₁ * deriv (qThetaFn (q : ℂ)) lam₁ / qThetaFn (q : ℂ) lam₁ -
        lam₁ * deriv (qThetaFn (q : ℂ)) (lam₁ / z) / (z * qThetaFn (q : ℂ) (lam₁ / z)) -
        lam₂ * deriv (qThetaFn (q : ℂ)) lam₂ / qThetaFn (q : ℂ) lam₂ +
        lam₂ * deriv (qThetaFn (q : ℂ)) (lam₂ / z) / (z * qThetaFn (q : ℂ) (lam₂ / z)) ∧
      pUniversalD q z lam₁ - pUniversalD q z lam₂ =
        TauCeti.qPochhammerInf (q : ℂ) (q : ℂ) ^ 3 *
          qThetaFn (q : ℂ) (-z) * qThetaFn (q : ℂ) (-lam₁ / lam₂) *
          qThetaFn (q : ℂ) (-lam₁ * lam₂ / z) /
          (qThetaFn (q : ℂ) lam₁ * qThetaFn (q : ℂ) lam₂ *
            qThetaFn (q : ℂ) (lam₁ / z) * qThetaFn (q : ℂ) (z / lam₂)) := by
  have hsub : pUniversalD q z lam₁ - pUniversalD q z lam₂ =
      lam₁ * deriv (qThetaFn (q : ℂ)) lam₁ / qThetaFn (q : ℂ) lam₁ -
        (lam₁ / z) * deriv (qThetaFn (q : ℂ)) (lam₁ / z) / qThetaFn (q : ℂ) (lam₁ / z) -
        lam₂ * deriv (qThetaFn (q : ℂ)) lam₂ / qThetaFn (q : ℂ) lam₂ +
        (lam₂ / z) * deriv (qThetaFn (q : ℂ)) (lam₂ / z) / qThetaFn (q : ℂ) (lam₂ / z) := by
    rw [pUniversalD_def, pUniversalD_def]; ring
  refine ⟨by rw [hsub]; ring, ?_⟩
  rw [hsub]; exact four_term_logDeriv_qThetaFn hq0 hq1 h1 h2 hz hl1 hl2 hl1z hzl2

end LogDerivIdentities

/-! ### Mellin--Barnes / Poisson-Summation Quotient Identity `\eqref{PartFrac2a}` -/

section PartFrac2a

open scoped RealInnerProductSpace

private noncomputable def partFrac2aBeta (q : ℝ) (a : ℂ) (n : ℤ) : ℂ :=
  (2 * (n : ℂ) * Real.pi * Complex.I + Complex.log a) / (Real.log q : ℂ)

private lemma partFrac2aBeta_re {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {a : ℂ} (hqa : q < ‖a‖)
    (ha1 : ‖a‖ < 1) (n : ℤ) :
    (partFrac2aBeta q a n).re = Real.log ‖a‖ / Real.log q ∧
      0 < Real.log ‖a‖ / Real.log q ∧ Real.log ‖a‖ / Real.log q < 1 := by
  have hlogq : Real.log q < 0 := Real.log_neg hq0 hq1
  have ha0 : 0 < ‖a‖ := hq0.trans hqa
  have hre : (partFrac2aBeta q a n).re = Real.log ‖a‖ / Real.log q := by
    dsimp [partFrac2aBeta]
    rw [Complex.div_ofReal_re, Complex.add_re, Complex.log_re,
      show (2 * (n : ℂ) * Real.pi * Complex.I).re = 0 by
        simp [Complex.mul_re, Complex.I_re, Complex.I_im],
      zero_add]
  refine ⟨hre, div_pos_of_neg_of_neg (Real.log_neg ha0 ha1) hlogq, ?_⟩
  rw [div_lt_one_of_neg hlogq]
  exact Real.log_lt_log hq0 hqa

private lemma partFrac2aBeta_im (a : ℂ) (q : ℝ) (n : ℤ) :
    (partFrac2aBeta q a n).im =
      (Complex.log a).im / Real.log q + 2 * (n : ℝ) * Real.pi / Real.log q := by
  dsimp [partFrac2aBeta]
  rw [Complex.div_ofReal_im, Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    mul_one, mul_zero, add_zero,
    show (2 * (n : ℂ) * Real.pi).re = 2 * (n : ℝ) * Real.pi by simp [Complex.mul_re]]
  ring

private lemma sin_partFrac2aBeta_ne_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {a : ℂ} (hqa : q < ‖a‖) (ha1 : ‖a‖ < 1) (n : ℤ) :
    Complex.sin ((Real.pi : ℂ) / (Real.log q : ℂ) *
      (2 * (n : ℂ) * Real.pi * Complex.I + Complex.log a)) ≠ 0 := by
  rw [show (Real.pi : ℂ) / (Real.log q : ℂ) *
      (2 * (n : ℂ) * Real.pi * Complex.I + Complex.log a) =
      (Real.pi : ℂ) * partFrac2aBeta q a n by dsimp [partFrac2aBeta]; ring]
  intro hsin
  obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.mp hsin
  have hβ : partFrac2aBeta q a n = (k : ℂ) :=
    mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) (by simpa [mul_comm] using hk)
  have ⟨heq, h0, h1⟩ := partFrac2aBeta_re hq0 hq1 hqa ha1 n
  have hre : (partFrac2aBeta q a n).re = (k : ℝ) := by simpa using congrArg Complex.re hβ
  have h0' : (0 : ℤ) < k := by exact_mod_cast (heq ▸ hre) ▸ h0
  have h1' : k < (1 : ℤ) := by exact_mod_cast (heq ▸ hre) ▸ h1
  omega

private lemma norm_sin_pi_mul_ge (w : ℂ) :
    |Real.exp w.im - Real.exp (-w.im)| / 2 ≤ ‖Complex.sin w‖ := by
  have h2sin : 2 * Complex.I * Complex.sin w =
      Complex.exp (w * Complex.I) - Complex.exp (-w * Complex.I) := by
    rw [Complex.sin]; field_simp [Complex.I_ne_zero]; ring_nf; rw [Complex.I_sq]; ring
  have hnorm : 2 * ‖Complex.sin w‖ =
      ‖Complex.exp (w * Complex.I) - Complex.exp (-w * Complex.I)‖ := by
    rw [← h2sin, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one]
  have hrev := abs_norm_sub_norm_le (Complex.exp (-w * Complex.I)) (Complex.exp (w * Complex.I))
  rw [norm_sub_rev, ← hnorm, Complex.norm_exp, Complex.norm_exp] at hrev
  simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, neg_neg, zero_sub] at hrev
  linarith

private lemma partFrac2a_term_bound {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {a : ℂ} (hqa : q < ‖a‖) (ha1 : ‖a‖ < 1) {θ₀ m₀ M₀ : ℝ}
    (hθ₀ : 0 ≤ θ₀) (hθ_lt : θ₀ < Real.pi) (hm₀ : 0 < m₀) :
    ∃ g : ℤ → ℝ, Summable g ∧
      ∀ n : ℤ, ∀ y : ℂ, m₀ ≤ ‖y‖ → ‖y‖ ≤ M₀ → |y.arg| ≤ θ₀ → y ≠ 0 →
        ‖y ^ (-partFrac2aBeta q a n) / Complex.sin ((Real.pi : ℂ) / (Real.log q : ℂ) *
          (2 * (n : ℂ) * Real.pi * Complex.I + Complex.log a))‖ ≤ g n := by
  have hlogq : Real.log q < 0 := Real.log_neg hq0 hq1
  let L : ℝ := -Real.log q
  have hL : 0 < L := neg_pos.mpr hlogq
  let α : ℝ := Real.log ‖a‖ / Real.log q
  let y₀ : ℝ := (Complex.log a).im / Real.log q
  have hα_pos : 0 < α := (partFrac2aBeta_re hq0 hq1 hqa ha1 0).2.1
  let N₀ : ℕ := Nat.ceil ((Real.pi * |y₀| + Real.log 2) * L / (2 * Real.pi ^ 2)) + 1
  let c_sin : ℝ := (1 / 4 : ℝ) * Real.exp (-Real.pi * |y₀|)
  have hsin_tail : ∀ n : ℤ, N₀ ≤ n.natAbs →
      c_sin * Real.exp (2 * Real.pi ^ 2 / L * (n.natAbs : ℝ)) ≤
        ‖Complex.sin ((Real.pi : ℂ) * partFrac2aBeta q a n)‖ := by
    intro n hn
    let w : ℂ := (Real.pi : ℂ) * partFrac2aBeta q a n
    have hw_im : w.im = Real.pi * (partFrac2aBeta q a n).im := by simp [w, Complex.mul_im]
    have him_abs : 2 * Real.pi ^ 2 / L * (n.natAbs : ℝ) - Real.pi * |y₀| ≤ |w.im| := by
      rw [hw_im, partFrac2aBeta_im a q n, abs_mul, abs_of_pos Real.pi_pos]
      have htri : 2 * (n.natAbs : ℝ) * Real.pi / L - |y₀| ≤
          |(Complex.log a).im / Real.log q + 2 * (n : ℝ) * Real.pi / Real.log q| := by
        have h := abs_sub_abs_le_abs_sub (2 * (n : ℝ) * Real.pi / Real.log q)
          (-((Complex.log a).im / Real.log q))
        rw [sub_neg_eq_add, add_comm, abs_neg] at h
        have h1 : |2 * (n : ℝ) * Real.pi / Real.log q| = 2 * (n.natAbs : ℝ) * Real.pi / L := by
          rw [abs_div, abs_mul, abs_mul, abs_two, abs_of_pos Real.pi_pos,
            show |(n : ℝ)| = (n.natAbs : ℝ) by simp,
            show |Real.log q| = L by dsimp [L]; exact abs_of_neg hlogq]
        have h2 : |(Complex.log a).im / Real.log q| = |y₀| := rfl
        linarith
      have hpi : 2 * Real.pi ^ 2 / L * (n.natAbs : ℝ) - Real.pi * |y₀| =
          Real.pi * (2 * (n.natAbs : ℝ) * Real.pi / L - |y₀|) := by ring
      rw [hpi]
      exact mul_le_mul_of_nonneg_left htri Real.pi_pos.le
    have hlog2_le : Real.log 2 ≤ |w.im| := by
      have hceil : (Real.pi * |y₀| + Real.log 2) * L / (2 * Real.pi ^ 2) < (n.natAbs : ℝ) := by
        have h1 : (Real.pi * |y₀| + Real.log 2) * L / (2 * Real.pi ^ 2) ≤ ((N₀ - 1 : ℕ) : ℝ) :=
          Nat.le_ceil _
        have h2 : ((N₀ - 1 : ℕ) : ℝ) < (n.natAbs : ℝ) := by
          exact_mod_cast (by omega : N₀ - 1 < n.natAbs)
        linarith
      have h3 : Real.pi * |y₀| + Real.log 2 < 2 * Real.pi ^ 2 / L * (n.natAbs : ℝ) := by
        have hpos : 0 < 2 * Real.pi ^ 2 / L := by positivity
        calc Real.pi * |y₀| + Real.log 2
            = (2 * Real.pi ^ 2 / L) * ((Real.pi * |y₀| + Real.log 2) * L / (2 * Real.pi ^ 2)) := by
              field_simp [hL.ne', Real.pi_ne_zero]
          _ < (2 * Real.pi ^ 2 / L) * (n.natAbs : ℝ) := mul_lt_mul_of_pos_left hceil hpos
      linarith
    have hge_half : Real.exp |w.im| / 2 ≤ |Real.exp w.im - Real.exp (-w.im)| := by
      have hexp2 : Real.exp (-|w.im|) ≤ Real.exp |w.im| / 2 := by
        have h2 : 2 ≤ Real.exp |w.im| := by
          simpa [Real.exp_log two_pos] using Real.exp_le_exp.mpr hlog2_le
        rw [Real.exp_neg, le_div_iff₀ two_pos, inv_mul_le_iff₀ (Real.exp_pos _)]
        nlinarith
      have hsub_eq : |Real.exp w.im - Real.exp (-w.im)| = Real.exp |w.im| - Real.exp (-|w.im|) := by
        rcases le_or_gt 0 w.im with hw | hw
        · rw [abs_of_nonneg hw, abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith)))]
        · rw [abs_of_neg hw, neg_neg, abs_of_neg (sub_neg.mpr (Real.exp_lt_exp.mpr (by linarith)))]
          ring
      linarith
    calc c_sin * Real.exp (2 * Real.pi ^ 2 / L * (n.natAbs : ℝ))
        = Real.exp (2 * Real.pi ^ 2 / L * (n.natAbs : ℝ) - Real.pi * |y₀|) / 4 := by
          dsimp [c_sin]
          rw [Real.exp_sub, show -Real.pi * |y₀| = -(Real.pi * |y₀|) by ring, Real.exp_neg]
          field_simp
      _ ≤ Real.exp |w.im| / 4 := by gcongr
      _ ≤ |Real.exp w.im - Real.exp (-w.im)| / 2 := by linarith
      _ ≤ ‖Complex.sin w‖ := norm_sin_pi_mul_ge w
  let r₀ : ℝ := Real.exp (-((Real.pi - θ₀) * 2 * Real.pi / L))
  have hr₀_pos : 0 < r₀ := Real.exp_pos _
  have hr₀_lt1 : r₀ < 1 := by
    rw [Real.exp_lt_one_iff, neg_lt_zero]
    exact div_pos (mul_pos (mul_pos (sub_pos.mpr hθ_lt) two_pos) Real.pi_pos) hL
  let C_tail : ℝ := m₀ ^ (-α) * Real.exp (θ₀ * |y₀|) / c_sin
  let S_fin : Finset ℤ := Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ)
  let M_fin : ℝ := S_fin.sup' ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩ fun n ↦
    m₀ ^ (-α) * Real.exp (|(partFrac2aBeta q a n).im| * θ₀) /
      ‖Complex.sin ((Real.pi : ℂ) * partFrac2aBeta q a n)‖
  let K : ℝ := max C_tail (M_fin / r₀ ^ N₀)
  refine ⟨fun n : ℤ ↦ K * r₀ ^ n.natAbs, ?_, ?_⟩
  · refine Summable.mul_left K ?_
    rw [summable_int_iff_summable_nat_and_neg]
    exact ⟨(summable_geometric_of_lt_one hr₀_pos.le hr₀_lt1).congr (fun n ↦ by simp),
      (summable_geometric_of_lt_one hr₀_pos.le hr₀_lt1).congr (fun n ↦ by simp)⟩
  · intro n y hm _ harg hy0
    have hsin_eq : (Real.pi : ℂ) / (Real.log q : ℂ) *
        (2 * (n : ℂ) * Real.pi * Complex.I + Complex.log a) =
        (Real.pi : ℂ) * partFrac2aBeta q a n := by
      dsimp [partFrac2aBeta]; ring
    rw [norm_div, hsin_eq]
    have hre_neg : (-partFrac2aBeta q a n).re = -α := by
      rw [Complex.neg_re, (partFrac2aBeta_re hq0 hq1 hqa ha1 n).1]
    have hnum : ‖y ^ (-partFrac2aBeta q a n)‖ ≤
        m₀ ^ (-α) * Real.exp (|(partFrac2aBeta q a n).im| * θ₀) := by
      rw [Complex.norm_cpow_of_ne_zero hy0, hre_neg, Complex.neg_im, div_eq_mul_inv,
        ← Real.exp_neg]
      have hpow : ‖y‖ ^ (-α) ≤ m₀ ^ (-α) :=
        Real.rpow_le_rpow_of_nonpos hm₀ hm (neg_nonpos.mpr hα_pos.le)
      have hexp : Real.exp (-(y.arg * -(partFrac2aBeta q a n).im)) ≤
          Real.exp (|(partFrac2aBeta q a n).im| * θ₀) := by
        rw [Real.exp_le_exp]
        calc -(y.arg * -(partFrac2aBeta q a n).im)
            = y.arg * (partFrac2aBeta q a n).im := by ring
          _ ≤ |y.arg * (partFrac2aBeta q a n).im| := le_abs_self _
          _ = |y.arg| * |(partFrac2aBeta q a n).im| := abs_mul _ _
          _ ≤ θ₀ * |(partFrac2aBeta q a n).im| := mul_le_mul_of_nonneg_right harg (abs_nonneg _)
          _ = |(partFrac2aBeta q a n).im| * θ₀ := mul_comm _ _
      exact mul_le_mul hpow hexp (Real.exp_pos _).le (Real.rpow_nonneg hm₀.le _)
    have hsin_pos : 0 < ‖Complex.sin ((Real.pi : ℂ) * partFrac2aBeta q a n)‖ :=
      norm_pos_iff.mpr (by rw [← hsin_eq]; exact sin_partFrac2aBeta_ne_zero hq0 hq1 hqa ha1 n)
    rcases lt_or_ge n.natAbs N₀ with hn | hn
    · have hmem : n ∈ S_fin := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hM : m₀ ^ (-α) * Real.exp (|(partFrac2aBeta q a n).im| * θ₀) /
          ‖Complex.sin ((Real.pi : ℂ) * partFrac2aBeta q a n)‖ ≤ M_fin :=
        Finset.le_sup' (fun m ↦ m₀ ^ (-α) * Real.exp (|(partFrac2aBeta q a m).im| * θ₀) /
          ‖Complex.sin ((Real.pi : ℂ) * partFrac2aBeta q a m)‖) hmem
      have hr_pow : r₀ ^ N₀ ≤ r₀ ^ n.natAbs := pow_le_pow_of_le_one hr₀_pos.le hr₀_lt1.le hn.le
      have hM_nn : 0 ≤ M_fin := le_trans (by positivity) hM
      calc ‖y ^ (-partFrac2aBeta q a n)‖ / ‖Complex.sin ((Real.pi : ℂ) * partFrac2aBeta q a n)‖
          ≤ M_fin := (div_le_div_of_nonneg_right hnum hsin_pos.le).trans hM
        _ = (M_fin / r₀ ^ N₀) * r₀ ^ N₀ := by field_simp [hr₀_pos.ne']
        _ ≤ (M_fin / r₀ ^ N₀) * r₀ ^ n.natAbs :=
            mul_le_mul_of_nonneg_left hr_pow (div_nonneg hM_nn (pow_nonneg hr₀_pos.le _))
        _ ≤ K * r₀ ^ n.natAbs :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hr₀_pos.le _)
    · have hsin_bd := hsin_tail n hn
      have him_ub : |(partFrac2aBeta q a n).im| ≤ |y₀| + 2 * Real.pi / L * (n.natAbs : ℝ) := by
        rw [partFrac2aBeta_im a q n]
        calc |(Complex.log a).im / Real.log q + 2 * (n : ℝ) * Real.pi / Real.log q|
            ≤ |(Complex.log a).im / Real.log q| + |2 * (n : ℝ) * Real.pi / Real.log q| :=
              abs_add_le _ _
          _ = |y₀| + 2 * Real.pi / L * (n.natAbs : ℝ) := by
              congr 1; rw [abs_div, abs_mul, abs_mul, abs_two, abs_of_pos Real.pi_pos,
                show |(n : ℝ)| = (n.natAbs : ℝ) by simp,
                show |Real.log q| = L by dsimp [L]; exact abs_of_neg hlogq]; ring
      have hc_sin_pos : 0 < c_sin := by positivity
      have hdiv_bd : m₀ ^ (-α) * Real.exp (|(partFrac2aBeta q a n).im| * θ₀) /
            ‖Complex.sin ((Real.pi : ℂ) * partFrac2aBeta q a n)‖ ≤ C_tail * r₀ ^ n.natAbs := by
        calc m₀ ^ (-α) * Real.exp (|(partFrac2aBeta q a n).im| * θ₀) /
              ‖Complex.sin ((Real.pi : ℂ) * partFrac2aBeta q a n)‖
            ≤ m₀ ^ (-α) * Real.exp ((|y₀| + 2 * Real.pi / L * (n.natAbs : ℝ)) * θ₀) /
                (c_sin * Real.exp (2 * Real.pi ^ 2 / L * (n.natAbs : ℝ))) := by
              refine div_le_div₀ (by positivity) ?_ (by positivity) hsin_bd; gcongr
          _ = (m₀ ^ (-α) * c_sin⁻¹) *
                (Real.exp ((|y₀| + 2 * Real.pi / L * (n.natAbs : ℝ)) * θ₀) *
                  Real.exp (-(2 * Real.pi ^ 2 / L * (n.natAbs : ℝ)))) := by
              rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv, ← Real.exp_neg]; ring
          _ = C_tail * r₀ ^ n.natAbs := by
              rw [← Real.exp_add, show (|y₀| + 2 * Real.pi / L * (n.natAbs : ℝ)) * θ₀ +
                -(2 * Real.pi ^ 2 / L * (n.natAbs : ℝ)) =
                θ₀ * |y₀| + (n.natAbs : ℝ) * -((Real.pi - θ₀) * 2 * Real.pi / L) by ring,
                Real.exp_add, Real.exp_nat_mul]
              dsimp [C_tail, r₀]; ring
      exact ((div_le_div_of_nonneg_right hnum hsin_pos.le).trans hdiv_bd).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hr₀_pos.le _))

private lemma partFrac2a_positive_real {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {a : ℂ} (hqa : q < ‖a‖) (ha1 : ‖a‖ < 1) {x : ℝ} (hx0 : 0 < x) :
    qThetaFn (q : ℂ) (a * (x : ℂ)) / qThetaFn (q : ℂ) (x : ℂ) =
      (-Real.pi * qThetaFn (q : ℂ) (-a) /
        (TauCeti.qPochhammerInf (q : ℂ) (q : ℂ) ^ 3 * (Real.log q : ℂ))) *
        ∑' n : ℤ, (x : ℂ) ^ (-partFrac2aBeta q a n) /
          Complex.sin ((Real.pi : ℂ) / (Real.log q : ℂ) *
            (2 * (n : ℂ) * Real.pi * Complex.I + Complex.log a)) := by
  have ha0 : a ≠ 0 := norm_pos_iff.mp (hq0.trans hqa)
  have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx0.ne'
  have hx_nopole : ∀ k : ℤ, (x : ℂ) ≠ -((q : ℂ) ^ k) := fun k hk ↦ by
    have hre := congrArg Complex.re hk
    rw [Complex.ofReal_re, Complex.neg_re, ← Complex.ofReal_zpow, Complex.ofReal_re] at hre
    linarith [zpow_pos hq0 k]
  rw [qThetaFn_mul_div_qThetaFn_eq_tsum hq0 hq1 hqa ha1 hx_ne hx_nopole]
  let L : ℝ := -Real.log q
  have hL : 0 < L := neg_pos.mpr (Real.log_neg hq0 hq1)
  let s : ℝ := Real.log x
  let α : ℂ := Complex.log a / (Real.log q : ℂ)
  have hα_re : 0 < α.re ∧ α.re < 1 :=
    (show α.re = Real.log ‖a‖ / Real.log q by
      dsimp [α]; rw [Complex.div_ofReal_re, Complex.log_re]) ▸
    (partFrac2aBeta_re hq0 hq1 hqa ha1 0).2
  let f : ℝ → ℂ := fun y ↦
    Complex.exp (-α * (L : ℂ) * (y : ℂ)) / (Complex.exp ((s - L * y : ℝ) : ℂ) + 1)
  have hf_den_ne : ∀ y : ℝ, Complex.exp ((s - L * y : ℝ) : ℂ) + 1 ≠ 0 := fun y h ↦ by
    have hre := congrArg Complex.re h
    rw [Complex.add_re, ← Complex.ofReal_exp, Complex.ofReal_re, Complex.one_re,
      Complex.zero_re] at hre
    linarith [Real.exp_pos (s - L * y)]
  have hf_cont : Continuous f := Continuous.div
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
    ((Complex.continuous_exp.comp (Complex.continuous_ofReal.comp
      (continuous_const.sub (continuous_const.mul continuous_id)))).add continuous_const)
    hf_den_ne
  have hf_at_int : ∀ m : ℤ, f (m : ℝ) = a ^ m / (1 + (x : ℂ) * (q : ℂ) ^ m) := fun m ↦ by
    dsimp [f]
    have hαL : -α * (L : ℂ) = Complex.log a := by
      dsimp [α, L]; rw [Complex.ofReal_neg]; field_simp [log_q_ne_zero'' hq0 hq1]
    have hnum : Complex.exp (-α * (L : ℂ) * (m : ℂ)) = a ^ m := by
      rw [hαL, mul_comm, Complex.exp_int_mul, Complex.exp_log ha0]
    have hden : Complex.exp ((s - L * (m : ℝ) : ℝ) : ℂ) = (x : ℂ) * (q : ℂ) ^ m := by
      rw [← Complex.ofReal_exp, show s - L * (m : ℝ) = Real.log x + Real.log q * (m : ℝ) by
        dsimp [s, L]; ring, Real.exp_add, Real.exp_log hx0, Real.exp_mul, Real.exp_log hq0,
        Real.rpow_intCast, Complex.ofReal_mul, Complex.ofReal_zpow]
    rw [hnum, hden, add_comm]
  have hf_decay : Asymptotics.IsBigO (Filter.cocompact ℝ) f (fun y : ℝ ↦ |y| ^ (-2 : ℝ)) := by
    let c : ℝ := min α.re (1 - α.re) * L
    have hc : 0 < c := mul_pos (lt_min hα_re.1 (sub_pos.mpr hα_re.2)) hL
    have hbound : ∀ y : ℝ, ‖f y‖ ≤ max 1 (Real.exp (-s)) * Real.exp (-c * |y|) := fun y ↦ by
      dsimp [f]
      rw [norm_div, Complex.norm_exp,
        show (-α * (L : ℂ) * (y : ℂ)).re = -α.re * L * y by simp [Complex.mul_re],
        show ‖Complex.exp ((s - L * y : ℝ) : ℂ) + 1‖ = Real.exp (s - L * y) + 1 by
          rw [← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_add,
            Complex.norm_real, Real.norm_of_nonneg (by positivity)]]
      rcases le_or_gt 0 y with hy | hy
      · have hc1 : c ≤ α.re * L := mul_le_mul_of_nonneg_right (min_le_left _ _) hL.le
        calc Real.exp (-α.re * L * y) / (Real.exp (s - L * y) + 1)
            ≤ Real.exp (-α.re * L * y) :=
              div_le_self (Real.exp_pos _).le (by linarith [Real.exp_pos (s - L * y)])
          _ ≤ Real.exp (-c * |y|) := by rw [abs_of_nonneg hy, Real.exp_le_exp]; nlinarith
          _ ≤ max 1 (Real.exp (-s)) * Real.exp (-c * |y|) :=
              le_mul_of_one_le_left (Real.exp_pos _).le (le_max_left _ _)
      · have hc2 : c ≤ (1 - α.re) * L := mul_le_mul_of_nonneg_right (min_le_right _ _) hL.le
        have hcle : (1 - α.re) * L * y ≤ -c * |y| := by rw [abs_of_neg hy]; nlinarith
        calc Real.exp (-α.re * L * y) / (Real.exp (s - L * y) + 1)
            ≤ Real.exp (-α.re * L * y) / Real.exp (s - L * y) :=
              div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.exp_pos _) (by linarith)
          _ = Real.exp (-s) * Real.exp ((1 - α.re) * L * y) := by
              rw [div_eq_mul_inv, ← Real.exp_neg, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
          _ ≤ Real.exp (-s) * Real.exp (-c * |y|) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hcle) (Real.exp_pos _).le
          _ ≤ max 1 (Real.exp (-s)) * Real.exp (-c * |y|) :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
    refine Asymptotics.isBigO_iff.mpr ⟨max 1 (Real.exp (-s)) * (2 / c ^ 2), ?_⟩
    filter_upwards [tendsto_norm_cocompact_atTop.eventually_ge_atTop 1] with y hy
    have hsum_le := Real.sum_le_exp_of_nonneg (mul_nonneg hc.le (abs_nonneg y)) 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hsum_le
    norm_num at hsum_le
    have hy0 : (0 : ℝ) < |y| := lt_of_lt_of_le zero_lt_one hy
    have hexp_inv : Real.exp (-c * |y|) ≤ (2 / c ^ 2) * |y| ^ (-2 : ℝ) := by
      rw [show -c * |y| = -(c * |y|) by ring, Real.exp_neg,
        show |y| ^ (-2 : ℝ) = (|y| ^ 2)⁻¹ by rw [Real.rpow_neg (abs_nonneg y), Real.rpow_two]]
      calc (Real.exp (c * |y|))⁻¹ ≤ ((c * |y|) ^ 2 / 2)⁻¹ :=
            inv_anti₀ (by positivity) (by
              have h1c : 0 ≤ 1 + c * |y| := by positivity
              linarith)
        _ = (2 / c ^ 2) * (|y| ^ 2)⁻¹ := by field_simp [hc.ne', hy0.ne']
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg y) _)]
    calc ‖f y‖ ≤ max 1 (Real.exp (-s)) * Real.exp (-c * |y|) := hbound y
      _ ≤ (max 1 (Real.exp (-s)) * (2 / c ^ 2)) * |y| ^ (-2 : ℝ) := by
          nlinarith [hexp_inv, show (0 : ℝ) ≤ max 1 (Real.exp (-s)) by positivity]
  have hFf_eq : ∀ n : ℤ, 𝓕 f (n : ℝ) = (-Real.pi / (Real.log q : ℂ)) *
      ((x : ℂ) ^ (-partFrac2aBeta q a (-n)) /
        Complex.sin ((Real.pi : ℂ) / (Real.log q : ℂ) *
          (2 * ((-n : ℤ) : ℂ) * Real.pi * Complex.I + Complex.log a))) := by
    intro n
    rw [Real.fourier_eq']
    have hlin : (fun y : ℝ ↦ Complex.exp (↑(-2 * Real.pi * ⟪y, (n : ℝ)⟫) * Complex.I) • f y) =
        fun y : ℝ ↦ Complex.exp (-(partFrac2aBeta q a (-n)) * (s : ℂ)) *
          (Complex.exp (partFrac2aBeta q a (-n) * ((s - L * y : ℝ) : ℂ)) /
            (Complex.exp ((s - L * y : ℝ) : ℂ) + 1)) := by
      ext y; dsimp [f, α, partFrac2aBeta, L]
      rw [mul_div_assoc', mul_div_assoc', ← Complex.exp_add, ← Complex.exp_add]; congr 2
      simp only [conj_trivial, Complex.ofReal_neg, Complex.ofReal_sub, Complex.ofReal_mul,
        Int.cast_neg]
      field_simp [log_q_ne_zero'' hq0 hq1]; push_cast; ring
    rw [hlin, integral_const_mul]
    have hsub : (∫ y : ℝ, Complex.exp (partFrac2aBeta q a (-n) * ((s - L * y : ℝ) : ℂ)) /
          (Complex.exp ((s - L * y : ℝ) : ℂ) + 1)) =
        (L : ℂ)⁻¹ * ∫ u : ℝ, Complex.exp (partFrac2aBeta q a (-n) * (u : ℂ)) /
          (Complex.exp (u : ℂ) + 1) := by
      let g : ℝ → ℂ := fun u ↦
        Complex.exp (partFrac2aBeta q a (-n) * (u : ℂ)) / (Complex.exp (u : ℂ) + 1)
      calc (∫ y : ℝ, g (s - L * y))
          = ∫ y : ℝ, g (-(L * y - s)) := by simp only [neg_sub]
        _ = ∫ t : ℝ, g (-(L * t)) := by
            simpa [mul_sub, mul_div_cancel₀ _ hL.ne'] using
              integral_sub_right_eq_self (fun t : ℝ ↦ g (-(L * t))) (s / L)
        _ = ∫ t : ℝ, g (L * t) := by
            simpa [Function.comp_def, mul_neg] using
              integral_neg_eq_self (fun t : ℝ ↦ g (L * t)) volume
        _ = (L : ℂ)⁻¹ * ∫ u : ℝ, g u := by
            rw [Measure.integral_comp_mul_left g L, abs_of_pos (inv_pos.mpr hL),
              Complex.real_smul, Complex.ofReal_inv]
    have hβ_re := partFrac2aBeta_re hq0 hq1 hqa ha1 (-n)
    rw [hsub, Complex.integral_exp_div_exp_add_one (hβ_re.1.symm ▸ hβ_re.2.1)
      (hβ_re.1.symm ▸ hβ_re.2.2),
      show Complex.exp (-(partFrac2aBeta q a (-n)) * (s : ℂ)) =
          (x : ℂ) ^ (-partFrac2aBeta q a (-n)) by
        rw [Complex.cpow_def_of_ne_zero hx_ne, ← Complex.ofReal_log hx0.le]
        congr 1; dsimp [s]; ring,
      show (Real.pi : ℂ) * partFrac2aBeta q a (-n) =
          (Real.pi : ℂ) / (Real.log q : ℂ) *
            (2 * ((-n : ℤ) : ℂ) * Real.pi * Complex.I + Complex.log a) by
        dsimp [partFrac2aBeta]; ring,
      show (L : ℂ)⁻¹ = -((Real.log q : ℂ)⁻¹) by dsimp [L]; rw [Complex.ofReal_neg, inv_neg]]
    ring
  have hFf_sum : Summable fun n : ℤ ↦ 𝓕 f (n : ℝ) := by
    obtain ⟨g, hg_sum, hg_bd⟩ := partFrac2a_term_bound hq0 hq1 hqa ha1
      (le_refl (0 : ℝ)) Real.pi_pos (m₀ := ‖(x : ℂ)‖) (M₀ := ‖(x : ℂ)‖) (norm_pos_iff.mpr hx_ne)
    exact ((hg_sum.comp_injective neg_injective).of_norm_bounded fun n ↦
      hg_bd (-n) (x : ℂ) (le_refl _) (le_refl _)
        (by simp [Complex.arg_ofReal_of_nonneg hx0.le]) hx_ne).mul_left
      (-Real.pi / (Real.log q : ℂ)) |>.congr fun n ↦ (hFf_eq n).symm
  have hpoisson := Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable hf_cont one_lt_two
    hf_decay hFf_sum 0
  simp only [zero_add, QuotientAddGroup.mk_zero, fourier_eval_zero, mul_one] at hpoisson
  have hneg : (∑' n : ℤ, (x : ℂ) ^ (-partFrac2aBeta q a (-n)) /
        Complex.sin ((Real.pi : ℂ) / (Real.log q : ℂ) *
          (2 * ((-n : ℤ) : ℂ) * Real.pi * Complex.I + Complex.log a))) =
      ∑' n : ℤ, (x : ℂ) ^ (-partFrac2aBeta q a n) /
        Complex.sin ((Real.pi : ℂ) / (Real.log q : ℂ) *
          (2 * (n : ℂ) * Real.pi * Complex.I + Complex.log a)) := by
    simpa [Equiv.neg_apply] using (Equiv.neg ℤ).tsum_eq fun n : ℤ ↦
      (x : ℂ) ^ (-partFrac2aBeta q a n) / Complex.sin ((Real.pi : ℂ) / (Real.log q : ℂ) *
        (2 * (n : ℂ) * Real.pi * Complex.I + Complex.log a))
  rw [show (∑' m : ℤ, a ^ m / (1 + (x : ℂ) * (q : ℂ) ^ m)) = ∑' n : ℤ, 𝓕 f (n : ℝ) by
      rw [← hpoisson]; exact tsum_congr fun m ↦ (hf_at_int m).symm,
    tsum_congr hFf_eq, tsum_mul_left, hneg]
  ring

/-- Mellin--Barnes / Poisson-summation quotient expansion `\eqref{PartFrac2a}`:
for $0 < q < 1$, $q < \|a\| < 1$, and $x \in \mathbb{C} \setminus (-\infty, 0]$,
$$\frac{\theta_q(ax)}{\theta_q(x)} = \frac{-\pi\,\theta_q(-a)}{(q; q)_\infty^3 \ln q}
\sum_{n=-\infty}^{\infty} \frac{x^{-(2n\pi i + \ln a)/\ln q}}
{\sin\!\left(\frac{\pi}{\ln q}(2n\pi i + \ln a)\right)}.$$ -/
theorem qThetaFn_mul_div_qThetaFn_eq_tsum_sin {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {a x : ℂ} (hqa : q < ‖a‖) (ha1 : ‖a‖ < 1) (hx : x ∈ Complex.slitPlane) :
    qThetaFn (q : ℂ) (a * x) / qThetaFn (q : ℂ) x =
      (-Real.pi * qThetaFn (q : ℂ) (-a) /
        (TauCeti.qPochhammerInf (q : ℂ) (q : ℂ) ^ 3 * (Real.log q : ℂ))) *
        ∑' n : ℤ,
          x ^ (-(2 * (n : ℂ) * Real.pi * Complex.I + Complex.log a) / (Real.log q : ℂ)) /
            Complex.sin (Real.pi / (Real.log q : ℂ) *
              (2 * (n : ℂ) * Real.pi * Complex.I + Complex.log a)) := by
  have ha0 : a ≠ 0 := norm_pos_iff.mp (hq0.trans hqa)
  have hqnorm := q_norm_lt_one' hq0 hq1
  let lhs : ℂ → ℂ := fun z ↦ qThetaFn (q : ℂ) (a * z) / qThetaFn (q : ℂ) z
  let u : ℤ → ℂ → ℂ := fun n z ↦ z ^ (-partFrac2aBeta q a n) /
    Complex.sin ((Real.pi : ℂ) / (Real.log q : ℂ) *
      (2 * (n : ℂ) * Real.pi * Complex.I + Complex.log a))
  let C : ℂ := -Real.pi * qThetaFn (q : ℂ) (-a) /
    (TauCeti.qPochhammerInf (q : ℂ) (q : ℂ) ^ 3 * (Real.log q : ℂ))
  let rhs : ℂ → ℂ := fun z ↦ C * ∑' n : ℤ, u n z
  have hslit_ne : ∀ z ∈ Complex.slitPlane, z ≠ 0 ∧ ∀ k : ℤ, z ≠ -((q : ℂ) ^ k) := fun z hz ↦ by
    refine ⟨fun h ↦ Complex.zero_notMem_slitPlane (h ▸ hz), fun k hk ↦ ?_⟩
    rw [hk, Complex.mem_slitPlane_iff, Complex.neg_re, Complex.neg_im,
      ← Complex.ofReal_zpow, Complex.ofReal_re, Complex.ofReal_im] at hz
    rcases hz with hre | him
    · linarith [zpow_pos hq0 k]
    · simp at him
  have hlhs_an : AnalyticOnNhd ℂ lhs Complex.slitPlane :=
    DifferentiableOn.analyticOnNhd (fun z hz ↦
      (((qThetaFn_differentiableAt hq0 hq1 (mul_ne_zero ha0 (hslit_ne z hz).1)).comp z
        ((differentiableAt_const a).mul differentiableAt_id)).div
        (qThetaFn_differentiableAt hq0 hq1 (hslit_ne z hz).1)
        (qThetaFn_ne_zero hqnorm (hslit_ne z hz).1 (hslit_ne z hz).2)).differentiableWithinAt)
      Complex.isOpen_slitPlane
  have hrhs_an : AnalyticOnNhd ℂ rhs Complex.slitPlane := by
    refine DifferentiableOn.analyticOnNhd
      (DifferentiableOn.const_mul (fun z hz ↦ ?_) C) Complex.isOpen_slitPlane
    have hz_arg : |z.arg| < Real.pi := abs_lt.mpr
      ⟨Complex.neg_pi_lt_arg z, lt_of_le_of_ne (Complex.arg_le_pi z)
        (Complex.mem_slitPlane_iff_arg.mp hz).1⟩
    let θ₀ : ℝ := (|z.arg| + Real.pi) / 2
    have hθ_lt : θ₀ < Real.pi := by dsimp [θ₀]; linarith
    have hθ_gt : |z.arg| < θ₀ := by dsimp [θ₀]; linarith
    have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr (hslit_ne z hz).1
    obtain ⟨r, hr_pos, hr_mem⟩ := Metric.eventually_nhds_iff_ball.mp
      (((Complex.continuousAt_arg hz).abs.eventually (gt_mem_nhds hθ_gt)).and
        (Complex.isOpen_slitPlane.mem_nhds hz))
    obtain ⟨g, hg_sum, hg_bd⟩ := partFrac2a_term_bound hq0 hq1 hqa ha1 (by dsimp [θ₀]; positivity)
      hθ_lt (half_pos hnorm_pos) (M₀ := ‖z‖ + ‖z‖ / 2)
    have hbound : ∀ n : ℤ, ∀ w ∈ Metric.ball z (min r (‖z‖ / 2)), ‖u n w‖ ≤ g n := fun n w hw ↦ by
      have hwr : w ∈ Metric.ball z r := (Metric.ball_subset_ball (min_le_left _ _)) hw
      rw [Metric.mem_ball, dist_eq_norm] at hw
      have hw_dist : ‖w - z‖ < ‖z‖ / 2 := hw.trans_le (min_le_right _ _)
      exact hg_bd n w (by linarith [norm_sub_norm_le z w, norm_sub_rev z w])
        (by linarith [norm_le_norm_add_norm_sub' w z])
        (hr_mem w hwr).1.le (hslit_ne w (hr_mem w hwr).2).1
    exact (((tendstoUniformlyOn_tsum hg_sum hbound).differentiableOn
      (Eventually.of_forall fun F ↦ DifferentiableOn.fun_sum fun n _ w hw ↦
        ((DifferentiableAt.cpow_const differentiableAt_id
          (hr_mem w ((Metric.ball_subset_ball (min_le_left _ _)) hw)).2).div_const
          _).differentiableWithinAt)
      Metric.isOpen_ball).differentiableAt
      (Metric.ball_mem_nhds z (lt_min hr_pos (half_pos hnorm_pos)))).differentiableWithinAt
  have hmem_cl : (1 : ℂ) ∈ closure ({z | lhs z = rhs z} \ {1}) := by
    rw [mem_closure_iff_seq_limit]
    refine ⟨fun k : ℕ ↦ ((1 + 1 / ((k : ℝ) + 1) : ℝ) : ℂ), fun k ↦
      ⟨by simpa [lhs, rhs, C, u, partFrac2aBeta, neg_div] using
          partFrac2a_positive_real hq0 hq1 hqa ha1 (x := 1 + 1 / ((k : ℝ) + 1)) (by positivity),
        fun h ↦ by
        have hre := congrArg Complex.re h
        rw [Complex.ofReal_re, Complex.one_re] at hre
        exact (ne_of_gt (lt_add_of_pos_right 1 (by positivity))) hre⟩, ?_⟩
    have hreal : Tendsto (fun k : ℕ ↦ (1 : ℝ) + 1 / ((k : ℝ) + 1)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
    simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp hreal
  have hpre : IsPreconnected Complex.slitPlane := (Complex.starConvex_one_slitPlane.isPathConnected
    Complex.one_mem_slitPlane).isConnected.isPreconnected
  simpa only [lhs, rhs, C, u, partFrac2aBeta, neg_div] using
    (hlhs_an.eqOn_of_preconnected_of_mem_closure hrhs_an hpre Complex.one_mem_slitPlane hmem_cl hx)

end PartFrac2a

end Papers.arxiv_2611_12688

