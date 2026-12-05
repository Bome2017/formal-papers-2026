module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaimin Shah, Martina Cardone, Alex Dytso,
   "Functional Properties of the Focal-Entropy", arXiv:2603.02533 (v1),
   https://arxiv.org/abs/2603.02533v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Shannon
public import Papers.arxiv_2603_02533.FocalEntropy

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Instances.ENNReal.Lemmas
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.Probability.ProbabilityMassFunction.Finite
import TauCeti.Topology.Instances.ENNReal

/-!
# Relationship Between Focal-Entropy and Relative Entropy (`arXiv:2603.02533`, Section 4.6)

Formalization of Section 4.6 (and Appendix C.9–C.11) of Jaimin Shah, Martina Cardone, and
Alex Dytso, *Functional Properties of the Focal-Entropy* (`arXiv:2603.02533v1`), proved in Lean
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* **Exponentially tilted distribution & log-partition function**: `focalLogPartition`,
  `focalLogPartition_def`, `focalLogPartition_zero`, `focalLogPartition_pure`,
  `summable_rpow_one_sub_rpow`, `exp_focalLogPartition`, `focalTiltedPMF`,
  `focalTiltedPMF_def`, `focalTiltedPMF_apply_of_nonneg`, `focalTiltedPMF_apply`,
  `focalTiltedPMF_zero`, `toReal_focalTiltedPMF`, `focalTiltedPMF_support`,
  `focalLoss_eq_logLoss_focalTiltedPMF_sub`.
* **Properties of $h_\gamma(P_X)$**: `focalLogPartition_monotoneOn`,
  `focalLogPartition_strictMonoOn`, `focalLogPartition_nonneg`, `focalLogPartition_le`.
* **Relative-entropy decompositions**: `focalEntropy_add_focalLogPartition_eq_crossEntropy`,
  `focalEntropy_lt_top_iff_crossEntropy_tilted_lt_top`,
  `focalEntropy_add_focalLogPartition_eq_shannon_add_klDiv`,
  `focalEntropyReal_eq_klDiv_add_shannon_sub`,
  `focalEntropyReal_eq_discreteKLDiv_add_shannon_sub`, `focalEntropyReal_eq_crossEntropy_sub`,
  `focalRho`, `focalRho_def`, `focalRho_nonneg`, `focalRho_le_one`, `focalRho_zero`,
  `focalRho_pos_iff`, `focalRatioPMF`, `focalRatioPMF_def`, `focalRatioPMF_apply_of_pos`,
  `focalRatioPMF_apply`, `toReal_focalRatioPMF`, `focalRatioPMF_support_subset`,
  `focalRatioPMF_support`, `focalEntropy_eq_ofReal_focalRho_mul_shannon_add_klDiv`,
  `focalEntropyReal_eq_focalRho_mul_klDiv_add_shannon`, `focalEntropyReal_eq_focalRho_mul`.
* **Minimum cross-entropy vs. minimum focal-entropy**:
  `iInf_focalEntropy_le_iInf_pmfCrossEntropy`, `iInf_pmfCrossEntropy_le_iInf_focalEntropy_add`,
  `sub_iInf_focalEntropy_nonneg_and_le`.

## Source correspondence

* `AISTATS_arXiv_v2.tex` (Section 4.6, ll. 977–1039; Appendix
  C.9–C.11, ll. 1847–1956): Eqs. (63)–(65) (`focalLoss_eq_logLoss_focalTiltedPMF_sub`,
  `focalTiltedPMF`, `focalLogPartition`), Lemma 3 (`lemma:Prophgamma`:
  `focalLogPartition_strictMonoOn`, `focalLogPartition_monotoneOn`, `focalLogPartition_nonneg`,
  `focalLogPartition_le`), Proposition 17 (`prop:RelatEntropyRelation`, Eqs. (66)–(69):
  `focalEntropy_add_focalLogPartition_eq_crossEntropy`, `focalEntropyReal_eq_crossEntropy_sub`,
  `focalEntropyReal_eq_discreteKLDiv_add_shannon_sub`,
  `focalEntropyReal_eq_klDiv_add_shannon_sub`, `focalRho`, `focalRatioPMF`,
  `focalEntropyReal_eq_focalRho_mul`, `focalEntropyReal_eq_focalRho_mul_klDiv_add_shannon`), and
  Proposition 18 (`prop:MinFocalCrossRel`, Eq. (70): `iInf_focalEntropy_le_iInf_pmfCrossEntropy`,
  `iInf_pmfCrossEntropy_le_iInf_focalEntropy_add`, `sub_iInf_focalEntropy_nonneg_and_le`).

## Formalization Notes

Two boundary-case refinements in Section 4.6 of
`AISTATS_arXiv_v2.tex` (`arXiv:2603.02533v1`) are resolved in the
formal statements above (see `README.md#formalization-notes`):

1. **Lemma 3 (`lemma:Prophgamma`), Property 1 on point-mass distributions**: if $P_X = \delta_{x_0}$
   (`¬ P.support.Nontrivial`), then $P_X(x_0) = 1$ gives $P_X(x_0)^{(1 - P_X(x_0))^\gamma} =
   1^{0^\gamma} = 1$ for all $\gamma \ge 0$, so $h_\gamma(P_X) = 0$ is constant rather than
   strictly increasing. Strict monotonicity holds whenever `P.support.Nontrivial`, while
   non-strict monotonicity (`focalLogPartition_monotoneOn`) holds for all $P_X$.
2. **Proposition 17 (`prop:RelatEntropyRelation`), Eq. (69) when $\rho_\gamma(P_X, Q_X) = 0$**:
   when $\gamma > 0$ and $Q_X(X) = 1$ $P_X$-almost surely (which under $P_X \ll Q_X$ occurs when
   $P_X = Q_X = \delta_{x_0}$), the normalizing factor $\rho_\gamma(P_X, Q_X) = 0$ vanishes;
   `focalRho_pos_iff` characterizes $\rho_\gamma(P_X, Q_X) > 0$ as
   $\gamma = 0 \vee \exists x \in \mathrm{supp}(P_X),\, Q_X(x) < 1$, and `focalRatioPMF` uses
   $P_X$ as a fallback outside `0 ≤ γ ∧ 0 < focalRho γ P Q`.
-/

public section

noncomputable section

open Filter Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2603_02533

/-! ### Private analytic and summation helpers -/

private lemma summable_of_tsum_ofReal_lt_top {X : Type*} {f : X → ℝ} (hf : ∀ x, 0 ≤ f x)
    (hfin : (∑' x : X, ENNReal.ofReal (f x)) < ⊤) : Summable f := by
  have hnn : Summable (fun x : X ↦ (f x).toNNReal) :=
    ENNReal.tsum_coe_ne_top_iff_summable.mp hfin.ne
  simpa [Real.coe_toNNReal _ (hf _)] using NNReal.summable_coe.mpr hnn

private lemma pmf_summable_toReal {X : Type*} (P : PMF X) :
    Summable (fun x : X ↦ (P x).toReal) := by
  refine summable_of_tsum_ofReal_lt_top (fun _ ↦ ENNReal.toReal_nonneg) ?_
  simp_rw [ENNReal.ofReal_toReal (P.apply_ne_top _)]; rw [P.tsum_coe]; exact ENNReal.one_lt_top

private lemma pmf_tsum_toReal {X : Type*} (P : PMF X) : (∑' x : X, (P x).toReal) = 1 := by
  have h1 : ENNReal.ofReal (∑' x : X, (P x).toReal) = 1 := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ ENNReal.toReal_nonneg) (pmf_summable_toReal P)]
    simp_rw [ENNReal.ofReal_toReal (P.apply_ne_top _)]; exact P.tsum_coe
  have h2 := congrArg ENNReal.toReal h1
  rwa [ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ ENNReal.toReal_nonneg), ENNReal.toReal_one] at h2

private lemma pmf_toReal_pos_of_mem_support {X : Type*} {P : PMF X} {x : X}
    (hx : x ∈ P.support) : 0 < (P x).toReal :=
  ENNReal.toReal_pos ((P.mem_support_iff x).mp hx) (P.apply_ne_top x)

private lemma pmf_toReal_le_one {X : Type*} (P : PMF X) (x : X) : (P x).toReal ≤ 1 :=
  ENNReal.toReal_mono ENNReal.one_ne_top (P.coe_le_one x)

private lemma pmf_toReal_lt_one_of_nontrivial {X : Type*} {P : PMF X}
    (hnt : P.support.Nontrivial) (x : X) : (P x).toReal < 1 := by
  classical
  by_cases hx : x ∈ P.support
  · obtain ⟨y, hy, hyx⟩ := hnt.exists_ne x
    have hsum := (pmf_summable_toReal P).sum_le_tsum {x, y} (fun _ _ ↦ ENNReal.toReal_nonneg)
    rw [Finset.sum_pair hyx.symm, pmf_tsum_toReal P] at hsum
    linarith [pmf_toReal_pos_of_mem_support hy]
  · rw [(P.apply_eq_zero_iff x).mpr hx, ENNReal.toReal_zero]; exact zero_lt_one

private lemma hasSum_ofReal_of_tsum_eq_one {X : Type*} {g : X → ℝ} (hg_nn : ∀ x, 0 ≤ g x)
    (hg_summ : Summable g) (hg_sum : (∑' x, g x) = 1) :
    HasSum (fun x : X ↦ ENNReal.ofReal (g x)) 1 := by
  have h1 : (∑' x : X, ENNReal.ofReal (g x)) = 1 := by
    rw [← ENNReal.ofReal_tsum_of_nonneg hg_nn hg_summ, hg_sum, ENNReal.ofReal_one]
  exact h1 ▸ CompleteLattice.summable.hasSum

private lemma crossEntropy_term_ofReal {X : Type*} {p q : PMF X} {x : X} (hqx : q x ≠ 0) :
    p x * (-ENNReal.log (q x)).toENNReal =
      ENNReal.ofReal ((p x).toReal * logLoss (q x).toReal) := by
  rw [ENNReal.log_pos_real hqx (q.apply_ne_top x), ← EReal.coe_neg, EReal.real_coe_toENNReal,
    logLoss_def, one_div, Real.log_inv,
    ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (p.apply_ne_top x)]

private lemma neg_mul_log_le_exp_neg_one {p : ℝ} (hp : 0 ≤ p) :
    p * (-Real.log p) ≤ Real.exp (-1) := by
  rcases eq_or_lt_of_le hp with rfl | hp_pos
  · simp [Real.exp_nonneg]
  · have h := Real.self_sub_one_le_mul_log (mul_nonneg hp_pos.le (Real.exp_pos 1).le)
    rw [Real.log_mul hp_pos.ne' (Real.exp_pos 1).ne', Real.log_exp] at h
    rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos 1)]
    linarith

private lemma one_sub_max_mul_le_one_sub_rpow {p γ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hγ : 0 ≤ γ) : 1 - max 1 γ * p ≤ (1 - p) ^ γ := by
  rcases le_or_gt γ 1 with hγ1 | hγ1
  · rw [max_eq_left hγ1, one_mul]
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge' (sub_nonneg.mpr hp1) (by linarith) hγ hγ1
  · rw [max_eq_right hγ1.le]
    have h := one_add_mul_self_le_rpow_one_add (by linarith : -1 ≤ -p) hγ1.le
    simpa [sub_eq_add_neg, mul_neg] using h

private lemma rpow_one_sub_rpow_le_exp_mul {p γ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hγ : 0 ≤ γ) :
    p ^ ((1 - p) ^ γ) ≤ Real.exp (max 1 γ / Real.exp 1) * p := by
  rcases eq_or_lt_of_le hp0 with rfl | hp_pos
  · simp
  · rcases eq_or_lt_of_le hp1 with rfl | hp1'
    · simp only [sub_self, Real.one_rpow, mul_one]
      exact Real.one_le_exp (by positivity)
    · have hexp_ge := one_sub_max_mul_le_one_sub_rpow hp0 hp1 hγ
      have hlog_neg : Real.log p ≤ 0 := Real.log_nonpos hp0 hp1
      have hmul1 : (1 - p) ^ γ * Real.log p ≤ (1 - max 1 γ * p) * Real.log p :=
        mul_le_mul_of_nonpos_right hexp_ge hlog_neg
      have hmul2 : max 1 γ * (p * (-Real.log p)) ≤ max 1 γ * Real.exp (-1) :=
        mul_le_mul_of_nonneg_left (neg_mul_log_le_exp_neg_one hp0) (by positivity)
      have hsum : (1 - p) ^ γ * Real.log p ≤ Real.log p + max 1 γ / Real.exp 1 := by
        rw [Real.exp_neg, ← div_eq_mul_inv] at hmul2
        linarith
      rw [Real.rpow_def_of_pos hp_pos, mul_comm (Real.log p)]
      calc Real.exp ((1 - p) ^ γ * Real.log p)
          ≤ Real.exp (Real.log p + max 1 γ / Real.exp 1) := Real.exp_le_exp.mpr hsum
        _ = Real.exp (max 1 γ / Real.exp 1) * p := by
            rw [Real.exp_add, Real.exp_log hp_pos, mul_comm]

private lemma self_le_rpow_one_sub_rpow {p γ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hγ : 0 ≤ γ) :
    p ≤ p ^ ((1 - p) ^ γ) := by
  rcases eq_or_lt_of_le hp0 with rfl | hp_pos
  · simp
  · have h_exp : (1 - p) ^ γ ≤ 1 := by
      simpa only [Real.rpow_zero] using
        Real.rpow_le_rpow_of_exponent_ge' (sub_nonneg.mpr hp1) (by linarith) le_rfl hγ
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hp_pos hp1 h_exp

private lemma rpow_one_sub_rpow_le_of_le {p γ₁ γ₂ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hγ₁ : 0 ≤ γ₁) (hγ : γ₁ ≤ γ₂) :
    p ^ ((1 - p) ^ γ₁) ≤ p ^ ((1 - p) ^ γ₂) := by
  rcases eq_or_lt_of_le hp0 with rfl | hp_pos
  · simp
  · have h_exp : (1 - p) ^ γ₂ ≤ (1 - p) ^ γ₁ :=
      Real.rpow_le_rpow_of_exponent_ge' (sub_nonneg.mpr hp1) (by linarith) hγ₁ hγ
    exact Real.rpow_le_rpow_of_exponent_ge hp_pos hp1 h_exp

private lemma rpow_one_sub_rpow_lt_of_lt {p γ₁ γ₂ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hγ : γ₁ < γ₂) :
    p ^ ((1 - p) ^ γ₁) < p ^ ((1 - p) ^ γ₂) := by
  have h_exp : (1 - p) ^ γ₂ < (1 - p) ^ γ₁ :=
    Real.rpow_lt_rpow_of_exponent_gt (sub_pos.mpr hp1) (by linarith) hγ
  exact Real.rpow_lt_rpow_of_exponent_gt hp0 hp1 h_exp

private lemma hasDerivAt_rpow_one_sub_rpow {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ p ^ ((1 - p) ^ s))
      (p ^ ((1 - p) ^ t) * (1 - p) ^ t * (-Real.log p * -Real.log (1 - p))) t := by
  have hsub : 0 < 1 - p := sub_pos.mpr hp1
  have hrpow : HasDerivAt (fun s : ℝ ↦ (1 - p) ^ s) ((1 - p) ^ t * Real.log (1 - p)) t := by
    have hd : HasDerivAt (fun s : ℝ ↦ s * Real.log (1 - p)) (Real.log (1 - p)) t := by
      simpa using (hasDerivAt_id t).mul_const (Real.log (1 - p))
    refine (hd.exp.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards with s; rw [Real.rpow_def_of_pos hsub, mul_comm]
    · rw [Real.rpow_def_of_pos hsub, mul_comm (Real.log (1 - p)) t]
  have hexp := (hrpow.mul_const (Real.log p)).exp
  refine (hexp.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards with s; rw [Real.rpow_def_of_pos hp0, mul_comm]
  · rw [mul_comm ((1 - p) ^ t), ← Real.rpow_def_of_pos hp0]; ring

private lemma neg_log_mul_neg_log_one_sub_le_one {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (-Real.log p) * (-Real.log (1 - p)) ≤ 1 := by
  have hsub : 0 < 1 - p := sub_pos.mpr hp1
  have h1 : 0 ≤ -Real.log p := neg_nonneg.mpr (Real.log_nonpos hp0.le hp1.le)
  have h2 : 0 ≤ -Real.log (1 - p) := neg_nonneg.mpr (Real.log_nonpos hsub.le (by linarith))
  have hb1 : -Real.log p ≤ (1 - p) / p := by
    have hlog := Real.log_le_sub_one_of_pos (one_div_pos.mpr hp0)
    rw [one_div, Real.log_inv] at hlog
    have := hp0.ne'
    calc -Real.log p ≤ p⁻¹ - 1 := hlog
      _ = (1 - p) / p := by field_simp
  have hb2 : -Real.log (1 - p) ≤ p / (1 - p) := by
    have hlog := Real.log_le_sub_one_of_pos (one_div_pos.mpr hsub)
    rw [one_div, Real.log_inv] at hlog
    have := hsub.ne'
    calc -Real.log (1 - p) ≤ (1 - p)⁻¹ - 1 := hlog
      _ = p / (1 - p) := by field_simp; ring
  have hmul : (-Real.log p) * (-Real.log (1 - p)) ≤ ((1 - p) / p) * (p / (1 - p)) :=
    mul_le_mul hb1 hb2 h2 (div_nonneg hsub.le hp0.le)
  have hp_ne : p ≠ 0 := hp0.ne'
  have hsub_ne : 1 - p ≠ 0 := hsub.ne'
  exact hmul.trans_eq (by field_simp)

private lemma rpow_one_sub_rpow_le_one_add_mul {p γ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    p ^ ((1 - p) ^ γ) ≤ (1 + Real.exp (1 / Real.exp 1) * γ) * p := by
  rcases eq_or_lt_of_le hp0 with rfl | hp_pos
  · simp
  · rcases eq_or_lt_of_le hp1 with rfl | hp1'
    · simp only [sub_self, Real.one_rpow, mul_one]
      linarith [mul_nonneg (Real.exp_pos (1 / Real.exp 1)).le hγ0]
    · rcases eq_or_lt_of_le hγ0 with rfl | hγ_pos
      · simp
      · let f : ℝ → ℝ := fun s ↦ p ^ ((1 - p) ^ s)
        let f' : ℝ → ℝ := fun s ↦
          p ^ ((1 - p) ^ s) * (1 - p) ^ s * (-Real.log p * -Real.log (1 - p))
        have hcont : ContinuousOn f (Icc 0 γ) :=
          (continuous_iff_continuousAt.mpr fun s ↦
            (hasDerivAt_rpow_one_sub_rpow hp_pos hp1' s).continuousAt).continuousOn
        obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope f f' hγ_pos hcont
          (fun s _ ↦ hasDerivAt_rpow_one_sub_rpow hp_pos hp1' s)
        have hsub : 0 < 1 - p := sub_pos.mpr hp1'
        have hc1 : c ≤ 1 := hc_mem.2.le.trans hγ1
        have hexp_ge : 1 - p ≤ (1 - p) ^ c := by
          simpa only [Real.rpow_one] using
            Real.rpow_le_rpow_of_exponent_ge hsub (by linarith) hc1
        have hp_le1 : p ^ ((1 - p) ^ c) ≤ p ^ ((1 - p) ^ (1 : ℝ)) := by
          rw [Real.rpow_one]
          exact Real.rpow_le_rpow_of_exponent_ge hp_pos hp1 hexp_ge
        have hp_le2 : p ^ ((1 - p) ^ (1 : ℝ)) ≤ Real.exp (1 / Real.exp 1) * p := by
          simpa using rpow_one_sub_rpow_le_exp_mul hp0 hp1 zero_le_one
        have h1p_le : (1 - p) ^ c ≤ 1 := by
          simpa only [Real.rpow_zero] using
            Real.rpow_le_rpow_of_exponent_ge hsub (by linarith) hc_mem.1.le
        have hlog_le : -Real.log p * -Real.log (1 - p) ≤ 1 :=
          neg_log_mul_neg_log_one_sub_le_one hp_pos hp1'
        have hfc_le : f' c ≤ Real.exp (1 / Real.exp 1) * p := by
          dsimp only [f']
          have h1 : p ^ ((1 - p) ^ c) * (1 - p) ^ c ≤ (Real.exp (1 / Real.exp 1) * p) * 1 :=
            mul_le_mul (hp_le1.trans hp_le2) h1p_le (Real.rpow_nonneg hsub.le c) (by positivity)
          have h2 : (p ^ ((1 - p) ^ c) * (1 - p) ^ c) * (-Real.log p * -Real.log (1 - p)) ≤
              (Real.exp (1 / Real.exp 1) * p) * 1 :=
            mul_le_mul (by linarith) hlog_le
              (mul_nonneg (neg_nonneg.mpr (Real.log_nonpos hp0 hp1))
                (neg_nonneg.mpr (Real.log_nonpos hsub.le (by linarith))))
              (by positivity)
          linarith
        have hslope : (f γ - f 0) / γ ≤ Real.exp (1 / Real.exp 1) * p := by
          simpa [sub_zero, hc_eq] using hfc_le
        have hdiff := (div_le_iff₀ hγ_pos).mp hslope
        dsimp only [f] at hdiff
        simp only [Real.rpow_zero, Real.rpow_one] at hdiff
        linarith

private lemma discreteKLDiv_add_pmfShannonEntropyReal {X : Type*} [Fintype X] {r s : PMF X}
    (hsub : r.support ⊆ s.support) :
    InformationTheory.discreteKLDiv (fun x ↦ (r x).toReal) (fun x ↦ (s x).toReal) +
      InformationTheory.pmfShannonEntropyReal r =
      ∑ x : X, (r x).toReal * logLoss (s x).toReal := by
  rw [InformationTheory.discreteKLDiv_eq_sum, InformationTheory.pmfShannonEntropyReal_def,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hrx : r x = 0
  · simp [hrx]
  · have hsx : s x ≠ 0 := hsub ((r.mem_support_iff x).mpr hrx)
    have hr_pos : 0 < (r x).toReal := ENNReal.toReal_pos hrx (r.apply_ne_top x)
    have hs_pos : 0 < (s x).toReal := ENNReal.toReal_pos hsx (s.apply_ne_top x)
    rw [Real.negMulLog_def, Real.log_div hr_pos.ne' hs_pos.ne', logLoss_def, one_div, Real.log_inv]
    ring

/-! ### Exponentially Tilted Distribution & Log-Partition Function (Eqs. (63)–(65)) -/

/-- The focal log-partition function
$h_\gamma(P_X) = \log \left(\sum_{x \in \mathcal{X}} P_X(x)^{(1 - P_X(x))^\gamma}\right)$. -/
@[expose] def focalLogPartition {X : Type*} (γ : ℝ) (P : PMF X) : ℝ :=
  Real.log (∑' x : X, (P x).toReal ^ (1 - (P x).toReal) ^ γ)

/-- Definitional unfolding of `focalLogPartition`. -/
theorem focalLogPartition_def {X : Type*} (γ : ℝ) (P : PMF X) :
    focalLogPartition γ P = Real.log (∑' x : X, (P x).toReal ^ (1 - (P x).toReal) ^ γ) := rfl

/-- Summability of $x \mapsto P_X(x)^{(1 - P_X(x))^\gamma}$ for any $\gamma \ge 0$ and any
probability mass function $P_X$ on an arbitrary type $X$. -/
theorem summable_rpow_one_sub_rpow {X : Type*} {γ : ℝ} (hγ : 0 ≤ γ) (P : PMF X) :
    Summable (fun x : X ↦ (P x).toReal ^ (1 - (P x).toReal) ^ γ) := by
  refine Summable.of_nonneg_of_le (fun x ↦ Real.rpow_nonneg ENNReal.toReal_nonneg _)
    (fun x ↦ rpow_one_sub_rpow_le_exp_mul ENNReal.toReal_nonneg (pmf_toReal_le_one P x) hγ)
    ((pmf_summable_toReal P).mul_left (Real.exp (max 1 γ / Real.exp 1)))

private lemma one_le_tsum_rpow_one_sub_rpow {X : Type*} {γ : ℝ} (hγ : 0 ≤ γ) (P : PMF X) :
    1 ≤ ∑' x : X, (P x).toReal ^ (1 - (P x).toReal) ^ γ := by
  calc (1 : ℝ) = ∑' x : X, (P x).toReal := (pmf_tsum_toReal P).symm
    _ ≤ ∑' x : X, (P x).toReal ^ (1 - (P x).toReal) ^ γ :=
        (pmf_summable_toReal P).tsum_le_tsum
          (fun x ↦ self_le_rpow_one_sub_rpow ENNReal.toReal_nonneg (pmf_toReal_le_one P x) hγ)
          (summable_rpow_one_sub_rpow hγ P)

/-- Exponential of the focal log-partition function:
$\exp(h_\gamma(P_X)) = \sum_{x \in \mathcal{X}} P_X(x)^{(1 - P_X(x))^\gamma}$ for $\gamma \ge 0$. -/
theorem exp_focalLogPartition {X : Type*} {γ : ℝ} (hγ : 0 ≤ γ) (P : PMF X) :
    Real.exp (focalLogPartition γ P) = ∑' x : X, (P x).toReal ^ (1 - (P x).toReal) ^ γ :=
  Real.exp_log (zero_lt_one.trans_le (one_le_tsum_rpow_one_sub_rpow hγ P))

/-- At $\gamma = 0$, the focal log-partition function vanishes: $h_0(P_X) = 0$. -/
@[simp, grind =]
theorem focalLogPartition_zero {X : Type*} (P : PMF X) : focalLogPartition 0 P = 0 := by
  rw [focalLogPartition_def]
  have hsum : (∑' x : X, (P x).toReal ^ (1 - (P x).toReal) ^ (0 : ℝ)) = 1 := by
    simpa [Real.rpow_zero, Real.rpow_one] using pmf_tsum_toReal P
  rw [hsum, Real.log_one]

/-- On a Dirac point mass $P_X = \delta_{x_0}$, $h_\gamma(\delta_{x_0}) = 0$ for all $\gamma$. -/
@[simp, grind =]
theorem focalLogPartition_pure {X : Type*} (γ : ℝ) (x₀ : X) :
    focalLogPartition γ (PMF.pure x₀) = 0 := by
  classical
  rw [focalLogPartition_def, tsum_eq_single x₀]
  · simp [PMF.pure_apply]
  · intro x hx
    simp [PMF.pure_apply, hx]

private lemma hasSum_focalTiltedPMF {X : Type*} {γ : ℝ} (hγ : 0 ≤ γ) (P : PMF X) :
    HasSum (fun x : X ↦ ENNReal.ofReal
      ((P x).toReal ^ (1 - (P x).toReal) ^ γ / Real.exp (focalLogPartition γ P))) 1 := by
  refine hasSum_ofReal_of_tsum_eq_one
    (fun x ↦ div_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _) (Real.exp_pos _).le)
    ((summable_rpow_one_sub_rpow hγ P).div_const _) ?_
  rw [tsum_div_const, exp_focalLogPartition hγ P,
    div_self (zero_lt_one.trans_le (one_le_tsum_rpow_one_sub_rpow hγ P)).ne']

/-- The exponentially tilted distribution $P_X^{(\gamma)}$ defined for $\gamma \ge 0$ by
$P_X^{(\gamma)}(x) = P_X(x)^{(1 - P_X(x))^\gamma} / \exp(h_\gamma(P_X))$, with fallback $P_X$ for
$\gamma < 0$. -/
def focalTiltedPMF {X : Type*} (γ : ℝ) (P : PMF X) : PMF X :=
  if hγ : 0 ≤ γ then
    ⟨fun x ↦ ENNReal.ofReal
      ((P x).toReal ^ (1 - (P x).toReal) ^ γ / Real.exp (focalLogPartition γ P)),
      hasSum_focalTiltedPMF hγ P⟩
  else P

/-- Pointwise evaluation of `focalTiltedPMF` for any $\gamma \in \mathbb{R}$. -/
theorem focalTiltedPMF_apply {X : Type*} (γ : ℝ) (P : PMF X) (x : X) :
    focalTiltedPMF γ P x =
      if 0 ≤ γ then
        ENNReal.ofReal
          ((P x).toReal ^ (1 - (P x).toReal) ^ γ / Real.exp (focalLogPartition γ P))
      else P x := by
  by_cases hγ : 0 ≤ γ
  · have h : focalTiltedPMF γ P =
        ⟨fun x ↦ ENNReal.ofReal
          ((P x).toReal ^ (1 - (P x).toReal) ^ γ / Real.exp (focalLogPartition γ P)),
          hasSum_focalTiltedPMF hγ P⟩ := dite_eq_left hγ
    rw [ite_eq_left hγ, h]; rfl
  · have h : focalTiltedPMF γ P = P := dite_eq_right hγ
    rw [ite_eq_right hγ, h]

/-- Definitional unfolding of `focalTiltedPMF` as a mass function on `X`. -/
theorem focalTiltedPMF_def {X : Type*} (γ : ℝ) (P : PMF X) :
    (focalTiltedPMF γ P : X → ℝ≥0∞) = fun x ↦
      if 0 ≤ γ then
        ENNReal.ofReal
          ((P x).toReal ^ (1 - (P x).toReal) ^ γ / Real.exp (focalLogPartition γ P))
      else P x :=
  funext (focalTiltedPMF_apply γ P)

/-- Pointwise evaluation of `focalTiltedPMF` for $\gamma \ge 0$. -/
theorem focalTiltedPMF_apply_of_nonneg {X : Type*} {γ : ℝ} (hγ : 0 ≤ γ) (P : PMF X) (x : X) :
    focalTiltedPMF γ P x =
      ENNReal.ofReal
        ((P x).toReal ^ (1 - (P x).toReal) ^ γ / Real.exp (focalLogPartition γ P)) := by
  rw [focalTiltedPMF_apply, ite_eq_left hγ]

/-- At $\gamma = 0$, the tilted distribution coincides with $P_X$: $P_X^{(0)} = P_X$. -/
@[simp, grind =]
theorem focalTiltedPMF_zero {X : Type*} (P : PMF X) : focalTiltedPMF 0 P = P := by
  ext x
  rw [focalTiltedPMF_apply_of_nonneg le_rfl P x, focalLogPartition_zero, Real.exp_zero, div_one]
  simp [ENNReal.ofReal_toReal (P.apply_ne_top x)]

/-- Real-valued probability mass of `focalTiltedPMF` for $\gamma \ge 0$:
$P_X^{(\gamma)}(x) = P_X(x)^{(1 - P_X(x))^\gamma} / \exp(h_\gamma(P_X))$. -/
theorem toReal_focalTiltedPMF {X : Type*} {γ : ℝ} (hγ : 0 ≤ γ) (P : PMF X) (x : X) :
    (focalTiltedPMF γ P x).toReal =
      (P x).toReal ^ (1 - (P x).toReal) ^ γ / Real.exp (focalLogPartition γ P) := by
  rw [focalTiltedPMF_apply_of_nonneg hγ P x,
    ENNReal.toReal_ofReal (div_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _)
      (Real.exp_pos _).le)]

/-- Support preservation under exponential tilting: for $\gamma \ge 0$,
$\mathrm{supp}(P_X^{(\gamma)}) = \mathrm{supp}(P_X)$. -/
theorem focalTiltedPMF_support {X : Type*} {γ : ℝ} (hγ : 0 ≤ γ) (P : PMF X) :
    (focalTiltedPMF γ P).support = P.support := by
  ext x
  rw [PMF.mem_support_iff, PMF.mem_support_iff, focalTiltedPMF_apply_of_nonneg hγ P x,
    ne_eq, ENNReal.ofReal_eq_zero, not_le, div_pos_iff_of_pos_right (Real.exp_pos _)]
  constructor
  · intro hpos hpx
    simp [hpx] at hpos
  · intro hpx
    exact Real.rpow_pos_of_pos (ENNReal.toReal_pos hpx (P.apply_ne_top x)) _

/-- Pointwise focal-loss identity (Eq. (63)): for $\gamma \ge 0$ and $x \in \mathrm{supp}(P_X)$,
$\mathsf{L}_\gamma(P_X(x)) = \mathsf{L}_0(P_X^{(\gamma)}(x)) - h_\gamma(P_X)$. -/
theorem focalLoss_eq_logLoss_focalTiltedPMF_sub {X : Type*} {γ : ℝ} (hγ : 0 ≤ γ)
    {P : PMF X} {x : X} (hx : x ∈ P.support) :
    focalLoss γ (P x).toReal =
      logLoss (focalTiltedPMF γ P x).toReal - focalLogPartition γ P := by
  have hp_pos : 0 < (P x).toReal := pmf_toReal_pos_of_mem_support hx
  have hrpow_pos : 0 < (P x).toReal ^ (1 - (P x).toReal) ^ γ := Real.rpow_pos_of_pos hp_pos _
  have hexp_pos : 0 < Real.exp (focalLogPartition γ P) := Real.exp_pos _
  rw [toReal_focalTiltedPMF hγ P x, logLoss_def, one_div_div,
    Real.log_div hexp_pos.ne' hrpow_pos.ne', Real.log_exp, Real.log_rpow hp_pos,
    focalLoss_def, one_div, Real.log_inv]
  ring

/-! ### Properties of the Focal Log-Partition Function (Lemma 3) -/

/-- Non-strict monotonicity of $\gamma \mapsto h_\gamma(P_X)$ on $[0, \infty)$ for any $P_X$. -/
theorem focalLogPartition_monotoneOn {X : Type*} (P : PMF X) :
    MonotoneOn (fun γ : ℝ ↦ focalLogPartition γ P) (Ici 0) := by
  intro γ₁ hγ₁ γ₂ hγ₂ hγ
  dsimp only
  rw [focalLogPartition_def, focalLogPartition_def]
  exact Real.log_le_log (zero_lt_one.trans_le (one_le_tsum_rpow_one_sub_rpow hγ₁ P))
    ((summable_rpow_one_sub_rpow hγ₁ P).tsum_le_tsum
      (fun x ↦ rpow_one_sub_rpow_le_of_le ENNReal.toReal_nonneg (pmf_toReal_le_one P x) hγ₁ hγ)
      (summable_rpow_one_sub_rpow hγ₂ P))

/-- Strict monotonicity of $\gamma \mapsto h_\gamma(P_X)$ on $[0, \infty)$ when $P_X$ is not a
Dirac point mass (`P.support.Nontrivial`). -/
theorem focalLogPartition_strictMonoOn {X : Type*} {P : PMF X} (hnt : P.support.Nontrivial) :
    StrictMonoOn (fun γ : ℝ ↦ focalLogPartition γ P) (Ici 0) := by
  intro γ₁ hγ₁ γ₂ hγ₂ hγ
  dsimp only
  obtain ⟨x₀, hx₀⟩ := P.support_nonempty
  rw [focalLogPartition_def, focalLogPartition_def]
  exact Real.log_lt_log (zero_lt_one.trans_le (one_le_tsum_rpow_one_sub_rpow hγ₁ P))
    ((summable_rpow_one_sub_rpow hγ₁ P).tsum_lt_tsum
      (fun x ↦ rpow_one_sub_rpow_le_of_le ENNReal.toReal_nonneg (pmf_toReal_le_one P x) hγ₁ hγ.le)
      (rpow_one_sub_rpow_lt_of_lt (pmf_toReal_pos_of_mem_support hx₀)
        (pmf_toReal_lt_one_of_nontrivial hnt x₀) hγ)
      (summable_rpow_one_sub_rpow hγ₂ P))

/-- Lower bound $0 \le h_\gamma(P_X)$ for all $\gamma \ge 0$. -/
theorem focalLogPartition_nonneg {X : Type*} {γ : ℝ} (hγ : 0 ≤ γ) (P : PMF X) :
    0 ≤ focalLogPartition γ P := by
  rw [← focalLogPartition_zero P]
  exact focalLogPartition_monotoneOn P (mem_Ici.mpr le_rfl) (mem_Ici.mpr hγ) hγ

/-- Uniform linear upper bound $h_\gamma(P_X) \le e^{1/e} \gamma$ for all $\gamma \ge 0$. -/
theorem focalLogPartition_le {X : Type*} {γ : ℝ} (hγ : 0 ≤ γ) (P : PMF X) :
    focalLogPartition γ P ≤ Real.exp (1 / Real.exp 1) * γ := by
  have hZ_pos : 0 < ∑' x : X, (P x).toReal ^ (1 - (P x).toReal) ^ γ :=
    zero_lt_one.trans_le (one_le_tsum_rpow_one_sub_rpow hγ P)
  rcases le_or_gt γ 1 with hγ1 | hγ1
  · have hsum_le : (∑' x : X, (P x).toReal ^ (1 - (P x).toReal) ^ γ) ≤
        1 + Real.exp (1 / Real.exp 1) * γ := by
      calc (∑' x : X, (P x).toReal ^ (1 - (P x).toReal) ^ γ)
          ≤ ∑' x : X, (1 + Real.exp (1 / Real.exp 1) * γ) * (P x).toReal :=
            (summable_rpow_one_sub_rpow hγ P).tsum_le_tsum
              (fun x ↦ rpow_one_sub_rpow_le_one_add_mul ENNReal.toReal_nonneg
                (pmf_toReal_le_one P x) hγ hγ1)
              ((pmf_summable_toReal P).mul_left _)
        _ = (1 + Real.exp (1 / Real.exp 1) * γ) * ∑' x : X, (P x).toReal := tsum_mul_left
        _ = 1 + Real.exp (1 / Real.exp 1) * γ := by rw [pmf_tsum_toReal P, mul_one]
    have h1_pos : 0 < 1 + Real.exp (1 / Real.exp 1) * γ := by positivity
    calc focalLogPartition γ P
        ≤ Real.log (1 + Real.exp (1 / Real.exp 1) * γ) := Real.log_le_log hZ_pos hsum_le
      _ ≤ (1 + Real.exp (1 / Real.exp 1) * γ) - 1 := Real.log_le_sub_one_of_pos h1_pos
      _ = Real.exp (1 / Real.exp 1) * γ := by ring
  · have hsum_le : (∑' x : X, (P x).toReal ^ (1 - (P x).toReal) ^ γ) ≤
        Real.exp (γ / Real.exp 1) := by
      calc (∑' x : X, (P x).toReal ^ (1 - (P x).toReal) ^ γ)
          ≤ ∑' x : X, Real.exp (γ / Real.exp 1) * (P x).toReal := by
            refine (summable_rpow_one_sub_rpow hγ P).tsum_le_tsum (fun x ↦ ?_)
              ((pmf_summable_toReal P).mul_left _)
            simpa only [max_eq_right hγ1.le] using
              rpow_one_sub_rpow_le_exp_mul ENNReal.toReal_nonneg (pmf_toReal_le_one P x) hγ
        _ = Real.exp (γ / Real.exp 1) * ∑' x : X, (P x).toReal := tsum_mul_left
        _ = Real.exp (γ / Real.exp 1) := by rw [pmf_tsum_toReal P, mul_one]
    have hcoeff : (Real.exp 1)⁻¹ ≤ Real.exp (1 / Real.exp 1) :=
      (inv_le_one_of_one_le₀ (Real.one_le_exp zero_le_one)).trans (Real.one_le_exp (by positivity))
    calc focalLogPartition γ P
        ≤ Real.log (Real.exp (γ / Real.exp 1)) := Real.log_le_log hZ_pos hsum_le
      _ = (Real.exp 1)⁻¹ * γ := by rw [Real.log_exp, div_eq_inv_mul]
      _ ≤ Real.exp (1 / Real.exp 1) * γ := mul_le_mul_of_nonneg_right hcoeff hγ

/-! ### Relationship with Relative Entropy (Proposition 17, Eqs. (66)–(69)) -/

/-- Extended cross-entropy identity (Eq. (67) in $\mathbb{R}_{\ge 0}^\infty$): for $\gamma \ge 0$
and $P_X \ll Q_X$, $H_\gamma(P_X, Q_X) + h_\gamma(Q_X) = H(P_X, Q_X^{(\gamma)})$. -/
theorem focalEntropy_add_focalLogPartition_eq_crossEntropy {X : Type*} {γ : ℝ} (hγ : 0 ≤ γ)
    {P Q : PMF X} (hsub : P.support ⊆ Q.support) :
    focalEntropy γ P Q + ENNReal.ofReal (focalLogPartition γ Q) =
      InformationTheory.pmfCrossEntropy P (focalTiltedPMF γ Q) := by
  have hlog_nn : 0 ≤ focalLogPartition γ Q := focalLogPartition_nonneg hγ Q
  rw [focalEntropy_eq_tsum_of_support_subset γ hsub, InformationTheory.pmfCrossEntropy_def]
  have hone : ENNReal.ofReal (focalLogPartition γ Q) =
      ∑' x : X, P x * ENNReal.ofReal (focalLogPartition γ Q) := by
    rw [ENNReal.tsum_mul_right, P.tsum_coe, one_mul]
  rw [hone, ← tsum_add]
  refine tsum_congr fun x ↦ ?_
  by_cases hpx : P x = 0
  · simp [hpx]
  · have hxp : x ∈ P.support := (P.mem_support_iff x).mpr hpx
    have hxq : x ∈ Q.support := hsub hxp
    have hqx : Q x ≠ 0 := (Q.mem_support_iff x).mp hxq
    have htilted_ne : focalTiltedPMF γ Q x ≠ 0 := by
      rw [← PMF.mem_support_iff, focalTiltedPMF_support hγ Q]
      exact hxq
    have hfl_nn : 0 ≤ focalLoss γ (Q x).toReal :=
      focalLoss_nonneg (ENNReal.toReal_pos hqx (Q.apply_ne_top x)) (pmf_toReal_le_one Q x)
    have h1 : P x * ENNReal.ofReal (focalLoss γ (Q x).toReal) =
        ENNReal.ofReal ((P x).toReal * focalLoss γ (Q x).toReal) := by
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (P.apply_ne_top x)]
    have h2 : P x * ENNReal.ofReal (focalLogPartition γ Q) =
        ENNReal.ofReal ((P x).toReal * focalLogPartition γ Q) := by
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (P.apply_ne_top x)]
    rw [crossEntropy_term_ofReal htilted_ne, h1, h2,
      ← ENNReal.ofReal_add (mul_nonneg ENNReal.toReal_nonneg hfl_nn)
        (mul_nonneg ENNReal.toReal_nonneg hlog_nn),
      focalLoss_eq_logLoss_focalTiltedPMF_sub hγ hxq]
    congr 1
    ring

/-- Finiteness equivalence with tilted cross-entropy: for $\gamma \ge 0$ and $P_X \ll Q_X$,
$H_\gamma(P_X, Q_X) < \infty$ if and only if $H(P_X, Q_X^{(\gamma)}) < \infty$. -/
theorem focalEntropy_lt_top_iff_crossEntropy_tilted_lt_top {X : Type*} {γ : ℝ} (hγ : 0 ≤ γ)
    {P Q : PMF X} (hsub : P.support ⊆ Q.support) :
    focalEntropy γ P Q < ⊤ ↔ InformationTheory.pmfCrossEntropy P (focalTiltedPMF γ Q) < ⊤ := by
  rw [← focalEntropy_add_focalLogPartition_eq_crossEntropy hγ hsub, ENNReal.add_lt_top]
  exact ⟨fun h ↦ ⟨h, ENNReal.ofReal_lt_top⟩, fun h ↦ h.1⟩

/-- Extended KL-divergence identity (Eq. (66) in $\mathbb{R}_{\ge 0}^\infty$ on arbitrary types):
for $\gamma \ge 0$ and $P_X \ll Q_X$,
$H_\gamma(P_X, Q_X) + h_\gamma(Q_X) = H(P_X) + D(P_X \Vert Q_X^{(\gamma)})$. -/
theorem focalEntropy_add_focalLogPartition_eq_shannon_add_klDiv {X : Type*} {γ : ℝ} (hγ : 0 ≤ γ)
    {P Q : PMF X} (hsub : P.support ⊆ Q.support) :
    focalEntropy γ P Q + ENNReal.ofReal (focalLogPartition γ Q) =
      InformationTheory.pmfShannonEntropy P +
        @InformationTheory.klDiv X ⊤ (@PMF.toMeasure X ⊤ P)
          (@PMF.toMeasure X ⊤ (focalTiltedPMF γ Q)) := by
  rw [focalEntropy_add_focalLogPartition_eq_crossEntropy hγ hsub,
    InformationTheory.pmfCrossEntropy_eq_pmfShannonEntropy_add_klDiv_top]

/-- Real-valued cross-entropy identity (Eq. (67)): for $\gamma \ge 0$, $P_X \ll Q_X$, and
$H_\gamma(P_X, Q_X) < \infty$,
$H_{\gamma,\mathbb{R}}(P_X, Q_X) = H(P_X, Q_X^{(\gamma)})_{\mathbb{R}} - h_\gamma(Q_X)$. -/
theorem focalEntropyReal_eq_crossEntropy_sub {X : Type*} {γ : ℝ} (hγ : 0 ≤ γ)
    {P Q : PMF X} (hsub : P.support ⊆ Q.support) (hfin : focalEntropy γ P Q < ⊤) :
    focalEntropyReal γ P Q =
      (InformationTheory.pmfCrossEntropy P (focalTiltedPMF γ Q)).toReal -
        focalLogPartition γ Q := by
  have h := congrArg ENNReal.toReal (focalEntropy_add_focalLogPartition_eq_crossEntropy hγ hsub)
  rw [ENNReal.toReal_add hfin.ne ENNReal.ofReal_ne_top, toReal_focalEntropy_of_lt_top hfin,
    ENNReal.toReal_ofReal (focalLogPartition_nonneg hγ Q)] at h
  linarith

/-- Real-valued KL-divergence identity on arbitrary types (Eq. (66)): for $\gamma \ge 0$,
$P_X \ll Q_X$, and $H_\gamma(P_X, Q_X) < \infty$, $H_{\gamma,\mathbb{R}}(P_X, Q_X) =
D(P_X \Vert Q_X^{(\gamma)})_{\mathbb{R}} + H(P_X)_{\mathbb{R}} - h_\gamma(Q_X)$. -/
theorem focalEntropyReal_eq_klDiv_add_shannon_sub {X : Type*} {γ : ℝ} (hγ : 0 ≤ γ)
    {P Q : PMF X} (hsub : P.support ⊆ Q.support) (hfin : focalEntropy γ P Q < ⊤) :
    focalEntropyReal γ P Q =
      (@InformationTheory.klDiv X ⊤ (@PMF.toMeasure X ⊤ P)
        (@PMF.toMeasure X ⊤ (focalTiltedPMF γ Q))).toReal +
        (InformationTheory.pmfShannonEntropy P).toReal - focalLogPartition γ Q := by
  have heq := focalEntropy_add_focalLogPartition_eq_shannon_add_klDiv hγ hsub
  have hlhs_lt : focalEntropy γ P Q + ENNReal.ofReal (focalLogPartition γ Q) < ⊤ :=
    ENNReal.add_lt_top.mpr ⟨hfin, ENNReal.ofReal_lt_top⟩
  have hsh_lt : InformationTheory.pmfShannonEntropy P < ⊤ :=
    (le_self_add.trans_eq heq.symm).trans_lt hlhs_lt
  have hkl_lt : @InformationTheory.klDiv X ⊤ (@PMF.toMeasure X ⊤ P)
      (@PMF.toMeasure X ⊤ (focalTiltedPMF γ Q)) < ⊤ :=
    (le_add_self.trans_eq heq.symm).trans_lt hlhs_lt
  have h := congrArg ENNReal.toReal heq
  rw [ENNReal.toReal_add hfin.ne ENNReal.ofReal_ne_top,
    ENNReal.toReal_add hsh_lt.ne hkl_lt.ne, toReal_focalEntropy_of_lt_top hfin,
    ENNReal.toReal_ofReal (focalLogPartition_nonneg hγ Q)] at h
  linarith

/-- Real-valued KL-divergence identity on finite alphabets (Eq. (66)): for $\gamma \ge 0$ and
$P_X \ll Q_X$ on a finite type $X$, $H_{\gamma,\mathbb{R}}(P_X, Q_X) =
D_{\mathrm{KL}}(P_X \Vert Q_X^{(\gamma)}) + H(P_X) - h_\gamma(Q_X)$. -/
theorem focalEntropyReal_eq_discreteKLDiv_add_shannon_sub {X : Type*} [Fintype X] {γ : ℝ}
    (hγ : 0 ≤ γ) {P Q : PMF X} (hsub : P.support ⊆ Q.support) :
    focalEntropyReal γ P Q =
      InformationTheory.discreteKLDiv (fun x ↦ (P x).toReal)
        (fun x ↦ (focalTiltedPMF γ Q x).toReal) +
        InformationTheory.pmfShannonEntropyReal P - focalLogPartition γ Q := by
  have hsub' : P.support ⊆ (focalTiltedPMF γ Q).support := by
    rwa [focalTiltedPMF_support hγ Q]
  rw [discreteKLDiv_add_pmfShannonEntropyReal hsub']
  have hsum : (∑ x : X, (P x).toReal * logLoss (focalTiltedPMF γ Q x).toReal) =
      focalEntropyReal γ P Q + focalLogPartition γ Q := by
    rw [focalEntropyReal_fintype]
    have hlog : focalLogPartition γ Q = ∑ x : X, (P x).toReal * focalLogPartition γ Q := by
      rw [← Finset.sum_mul, P.sum_toReal_eq_one, one_mul]
    rw [hlog, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hpx : P x = 0
    · simp [hpx]
    · have hxq : x ∈ Q.support := hsub ((P.mem_support_iff x).mpr hpx)
      rw [focalLoss_eq_logLoss_focalTiltedPMF_sub hγ hxq]
      ring
  linarith

/-- The expected focal modulating weight
$\rho_\gamma(P_X, Q_X) = \mathbb{E}_{X \sim P_X}[(1 - Q_X(X))^\gamma]$. -/
@[expose] def focalRho {X : Type*} (γ : ℝ) (P Q : PMF X) : ℝ :=
  ∑' x : X, (P x).toReal * (1 - (Q x).toReal) ^ γ

/-- Definitional unfolding of `focalRho`. -/
theorem focalRho_def {X : Type*} (γ : ℝ) (P Q : PMF X) :
    focalRho γ P Q = ∑' x : X, (P x).toReal * (1 - (Q x).toReal) ^ γ := rfl

private lemma summable_focalRho_term {X : Type*} {γ : ℝ} (hγ : 0 ≤ γ) (P Q : PMF X) :
    Summable (fun x : X ↦ (P x).toReal * (1 - (Q x).toReal) ^ γ) := by
  refine Summable.of_nonneg_of_le
    (fun x ↦ mul_nonneg ENNReal.toReal_nonneg
      (Real.rpow_nonneg (sub_nonneg.mpr (pmf_toReal_le_one Q x)) γ))
    (fun x ↦ mul_le_of_le_one_right ENNReal.toReal_nonneg
      (Real.rpow_le_one (sub_nonneg.mpr (pmf_toReal_le_one Q x))
        (by linarith [ENNReal.toReal_nonneg (a := Q x)]) hγ))
    (pmf_summable_toReal P)

/-- Nonnegativity of `focalRho` for all $\gamma \in \mathbb{R}$. -/
theorem focalRho_nonneg {X : Type*} (γ : ℝ) (P Q : PMF X) :
    0 ≤ focalRho γ P Q :=
  tsum_nonneg fun x ↦ mul_nonneg ENNReal.toReal_nonneg
    (Real.rpow_nonneg (sub_nonneg.mpr (pmf_toReal_le_one Q x)) γ)

/-- Upper bound $\rho_\gamma(P_X, Q_X) \le 1$ for $\gamma \ge 0$. -/
theorem focalRho_le_one {X : Type*} {γ : ℝ} (hγ : 0 ≤ γ) (P Q : PMF X) :
    focalRho γ P Q ≤ 1 := by
  calc focalRho γ P Q
      = ∑' x : X, (P x).toReal * (1 - (Q x).toReal) ^ γ := focalRho_def γ P Q
    _ ≤ ∑' x : X, (P x).toReal :=
        (summable_focalRho_term hγ P Q).tsum_le_tsum
          (fun x ↦ mul_le_of_le_one_right ENNReal.toReal_nonneg
            (Real.rpow_le_one (sub_nonneg.mpr (pmf_toReal_le_one Q x))
              (by linarith [ENNReal.toReal_nonneg (a := Q x)]) hγ))
          (pmf_summable_toReal P)
    _ = 1 := pmf_tsum_toReal P

/-- At $\gamma = 0$, $\rho_0(P_X, Q_X) = 1$. -/
@[simp, grind =]
theorem focalRho_zero {X : Type*} (P Q : PMF X) : focalRho 0 P Q = 1 := by
  rw [focalRho_def]
  simpa [Real.rpow_zero] using pmf_tsum_toReal P

/-- Characterization of strict positivity $\rho_\gamma(P_X, Q_X) > 0$ for $\gamma \ge 0$:
$\rho_\gamma(P_X, Q_X) > 0 \iff \gamma = 0 \vee \exists x \in \mathrm{supp}(P_X),\, Q_X(x) < 1$. -/
theorem focalRho_pos_iff {X : Type*} {γ : ℝ} (hγ : 0 ≤ γ) (P Q : PMF X) :
    0 < focalRho γ P Q ↔ γ = 0 ∨ ∃ x ∈ P.support, Q x < 1 := by
  rcases eq_or_lt_of_le hγ with rfl | hγ_pos
  · simp [focalRho_zero]
  · simp only [hγ_pos.ne', false_or]
    constructor
    · intro hpos
      by_contra! hall
      have hzero : focalRho γ P Q = 0 := by
        rw [focalRho_def]
        refine (tsum_congr fun x ↦ ?_).trans tsum_zero
        by_cases hpx : P x = 0
        · simp [hpx]
        · have hqx : Q x = 1 :=
            le_antisymm (Q.coe_le_one x) (hall x ((P.mem_support_iff x).mpr hpx))
          simp [hqx, Real.zero_rpow hγ_pos.ne']
      linarith
    · rintro ⟨x₀, hx₀p, hqx₀⟩
      have hq_lt1 : (Q x₀).toReal < 1 := by
        simpa using (ENNReal.toReal_lt_toReal (Q.apply_ne_top x₀) ENNReal.one_ne_top).mpr hqx₀
      have hterm_pos : 0 < (P x₀).toReal * (1 - (Q x₀).toReal) ^ γ :=
        mul_pos (pmf_toReal_pos_of_mem_support hx₀p) (Real.rpow_pos_of_pos (sub_pos.mpr hq_lt1) γ)
      rw [focalRho_def]
      exact hterm_pos.trans_le ((summable_focalRho_term hγ P Q).le_tsum x₀ fun x _ ↦
        mul_nonneg ENNReal.toReal_nonneg
          (Real.rpow_nonneg (sub_nonneg.mpr (pmf_toReal_le_one Q x)) γ))

private lemma hasSum_focalRatioPMF {X : Type*} {γ : ℝ} (hγ : 0 ≤ γ)
    {P Q : PMF X} (hrho : 0 < focalRho γ P Q) :
    HasSum (fun x : X ↦ ENNReal.ofReal
      ((P x).toReal * (1 - (Q x).toReal) ^ γ / focalRho γ P Q)) 1 := by
  refine hasSum_ofReal_of_tsum_eq_one
    (fun x ↦ div_nonneg (mul_nonneg ENNReal.toReal_nonneg
      (Real.rpow_nonneg (sub_nonneg.mpr (pmf_toReal_le_one Q x)) γ)) hrho.le)
    ((summable_focalRho_term hγ P Q).div_const _) ?_
  rw [tsum_div_const, ← focalRho_def, div_self hrho.ne']

/-- The focal-modulated distribution $R_X(x) = P_X(x)(1 - Q_X(x))^\gamma / \rho_\gamma(P_X, Q_X)$
(Eq. (69)) when $\gamma \ge 0$ and $\rho_\gamma(P_X, Q_X) > 0$, with fallback $P_X$ otherwise. -/
def focalRatioPMF {X : Type*} (γ : ℝ) (P Q : PMF X) : PMF X :=
  if h : 0 ≤ γ ∧ 0 < focalRho γ P Q then
    ⟨fun x ↦ ENNReal.ofReal ((P x).toReal * (1 - (Q x).toReal) ^ γ / focalRho γ P Q),
      hasSum_focalRatioPMF h.1 h.2⟩
  else P

/-- Pointwise evaluation of `focalRatioPMF` for any $\gamma, P_X, Q_X$. -/
theorem focalRatioPMF_apply {X : Type*} (γ : ℝ) (P Q : PMF X) (x : X) :
    focalRatioPMF γ P Q x =
      if 0 ≤ γ ∧ 0 < focalRho γ P Q then
        ENNReal.ofReal ((P x).toReal * (1 - (Q x).toReal) ^ γ / focalRho γ P Q)
      else P x := by
  by_cases h : 0 ≤ γ ∧ 0 < focalRho γ P Q
  · have heq : focalRatioPMF γ P Q =
        ⟨fun x ↦ ENNReal.ofReal ((P x).toReal * (1 - (Q x).toReal) ^ γ / focalRho γ P Q),
          hasSum_focalRatioPMF h.1 h.2⟩ := dite_eq_left h
    rw [ite_eq_left h, heq]; rfl
  · have heq : focalRatioPMF γ P Q = P := dite_eq_right h
    rw [ite_eq_right h, heq]

/-- Definitional unfolding of `focalRatioPMF` as a mass function on `X`. -/
theorem focalRatioPMF_def {X : Type*} (γ : ℝ) (P Q : PMF X) :
    (focalRatioPMF γ P Q : X → ℝ≥0∞) = fun x ↦
      if 0 ≤ γ ∧ 0 < focalRho γ P Q then
        ENNReal.ofReal ((P x).toReal * (1 - (Q x).toReal) ^ γ / focalRho γ P Q)
      else P x :=
  funext (focalRatioPMF_apply γ P Q)

/-- Pointwise evaluation of `focalRatioPMF` when $\gamma \ge 0$ and $\rho_\gamma(P_X, Q_X) > 0$. -/
theorem focalRatioPMF_apply_of_pos {X : Type*} {γ : ℝ} (hγ : 0 ≤ γ) {P Q : PMF X}
    (hrho : 0 < focalRho γ P Q) (x : X) :
    focalRatioPMF γ P Q x =
      ENNReal.ofReal ((P x).toReal * (1 - (Q x).toReal) ^ γ / focalRho γ P Q) := by
  rw [focalRatioPMF_apply, ite_eq_left ⟨hγ, hrho⟩]

/-- Real-valued probability mass of `focalRatioPMF` when $\gamma \ge 0$ and
$\rho_\gamma(P_X, Q_X) > 0$. -/
theorem toReal_focalRatioPMF {X : Type*} {γ : ℝ} (hγ : 0 ≤ γ) {P Q : PMF X}
    (hrho : 0 < focalRho γ P Q) (x : X) :
    (focalRatioPMF γ P Q x).toReal =
      (P x).toReal * (1 - (Q x).toReal) ^ γ / focalRho γ P Q := by
  rw [focalRatioPMF_apply_of_pos hγ hrho x,
    ENNReal.toReal_ofReal (div_nonneg (mul_nonneg ENNReal.toReal_nonneg
      (Real.rpow_nonneg (sub_nonneg.mpr (pmf_toReal_le_one Q x)) γ)) hrho.le)]

/-- Support inclusion $\mathrm{supp}(R_X) \subseteq \mathrm{supp}(P_X)$ for all
$\gamma, P_X, Q_X$. -/
theorem focalRatioPMF_support_subset {X : Type*} (γ : ℝ) (P Q : PMF X) :
    (focalRatioPMF γ P Q).support ⊆ P.support := by
  intro x hx
  rw [PMF.mem_support_iff, focalRatioPMF_apply] at hx
  split_ifs at hx with h
  · rw [ne_eq, ENNReal.ofReal_eq_zero, not_le] at hx
    rw [PMF.mem_support_iff]
    intro hpx
    simp [hpx] at hx
  · exact hx

/-- Support equality $\mathrm{supp}(R_X) = \mathrm{supp}(P_X)$ whenever $\gamma \ge 0$,
$P_X \ll Q_X$, and $\rho_\gamma(P_X, Q_X) > 0$. -/
theorem focalRatioPMF_support {X : Type*} {γ : ℝ} (hγ : 0 ≤ γ) {P Q : PMF X}
    (hsub : P.support ⊆ Q.support) (hrho : 0 < focalRho γ P Q) :
    (focalRatioPMF γ P Q).support = P.support := by
  refine subset_antisymm (focalRatioPMF_support_subset γ P Q) fun x hx ↦ ?_
  rw [PMF.mem_support_iff, focalRatioPMF_apply_of_pos hγ hrho x,
    ne_eq, ENNReal.ofReal_eq_zero, not_le, div_pos_iff_of_pos_right hrho]
  refine mul_pos (pmf_toReal_pos_of_mem_support hx) ?_
  rcases eq_or_lt_of_le hγ with rfl | hγ_pos
  · simp
  · rcases lt_or_eq_of_le (Q.coe_le_one x) with hqx | hqx1
    · have hq_lt1 : (Q x).toReal < 1 := by
        simpa using (ENNReal.toReal_lt_toReal (Q.apply_ne_top x) ENNReal.one_ne_top).mpr hqx
      exact Real.rpow_pos_of_pos (sub_pos.mpr hq_lt1) γ
    · exfalso
      have hsuppQ : Q.support = {x} := (Q.apply_eq_one_iff x).mp hqx1
      have hzero : focalRho γ P Q = 0 := by
        rw [focalRho_def]
        refine (tsum_congr fun y ↦ ?_).trans tsum_zero
        by_cases hpy : P y = 0
        · simp [hpy]
        · have hyx : y = x := by
            have hyQ : y ∈ Q.support := hsub ((P.mem_support_iff y).mpr hpy)
            rwa [hsuppQ, Set.mem_singleton_iff] at hyQ
          subst hyx
          simp [hqx1, Real.zero_rpow hγ_pos.ne']
      linarith

/-- Extended focal-entropy factorization (Eq. (68) in $\mathbb{R}_{\ge 0}^\infty$ on arbitrary
types): for $\gamma \ge 0$, $P_X \ll Q_X$, and $\rho_\gamma(P_X, Q_X) > 0$,
$H_\gamma(P_X, Q_X) = \rho_\gamma(P_X, Q_X) (H(R_X) + D(R_X \Vert Q_X))$. -/
theorem focalEntropy_eq_ofReal_focalRho_mul_shannon_add_klDiv {X : Type*} {γ : ℝ} (hγ : 0 ≤ γ)
    {P Q : PMF X} (hsub : P.support ⊆ Q.support) (hrho : 0 < focalRho γ P Q) :
    focalEntropy γ P Q =
      ENNReal.ofReal (focalRho γ P Q) *
        (InformationTheory.pmfShannonEntropy (focalRatioPMF γ P Q) +
          @InformationTheory.klDiv X ⊤ (@PMF.toMeasure X ⊤ (focalRatioPMF γ P Q))
            (@PMF.toMeasure X ⊤ Q)) := by
  rw [← InformationTheory.pmfCrossEntropy_eq_pmfShannonEntropy_add_klDiv_top,
    focalEntropy_eq_tsum_of_support_subset γ hsub, InformationTheory.pmfCrossEntropy_def,
    ← ENNReal.tsum_mul_left]
  refine tsum_congr fun x ↦ ?_
  by_cases hpx : P x = 0
  · have hrx : focalRatioPMF γ P Q x = 0 := by
      rw [focalRatioPMF_apply_of_pos hγ hrho x, hpx, ENNReal.toReal_zero, zero_mul, zero_div,
        ENNReal.ofReal_zero]
    simp [hpx, hrx]
  · have hxp : x ∈ P.support := (P.mem_support_iff x).mpr hpx
    have hxq : x ∈ Q.support := hsub hxp
    have hqx : Q x ≠ 0 := (Q.mem_support_iff x).mp hxq
    rw [← ENNReal.ofReal_toReal (P.apply_ne_top x),
      ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      crossEntropy_term_ofReal hqx,
      ← ENNReal.ofReal_mul hrho.le,
      toReal_focalRatioPMF hγ hrho x]
    congr 1
    have hrho_ne : focalRho γ P Q ≠ 0 := hrho.ne'
    rw [focalLoss_def, ← logLoss_def]
    field_simp

/-- Real-valued focal-entropy factorization on arbitrary types (Eq. (68)): for $\gamma \ge 0$,
$P_X \ll Q_X$, $\rho_\gamma(P_X, Q_X) > 0$, and $H_\gamma(P_X, Q_X) < \infty$,
$H_{\gamma,\mathbb{R}}(P_X, Q_X) =
\rho_\gamma(P_X, Q_X) (D(R_X \Vert Q_X)_{\mathbb{R}} + H(R_X)_{\mathbb{R}})$. -/
theorem focalEntropyReal_eq_focalRho_mul_klDiv_add_shannon {X : Type*} {γ : ℝ} (hγ : 0 ≤ γ)
    {P Q : PMF X} (hsub : P.support ⊆ Q.support) (hrho : 0 < focalRho γ P Q)
    (hfin : focalEntropy γ P Q < ⊤) :
    focalEntropyReal γ P Q =
      focalRho γ P Q *
        ((@InformationTheory.klDiv X ⊤ (@PMF.toMeasure X ⊤ (focalRatioPMF γ P Q))
          (@PMF.toMeasure X ⊤ Q)).toReal +
          (InformationTheory.pmfShannonEntropy (focalRatioPMF γ P Q)).toReal) := by
  have heq := focalEntropy_eq_ofReal_focalRho_mul_shannon_add_klDiv hγ hsub hrho
  set S : ℝ≥0∞ := InformationTheory.pmfShannonEntropy (focalRatioPMF γ P Q) +
    @InformationTheory.klDiv X ⊤ (@PMF.toMeasure X ⊤ (focalRatioPMF γ P Q))
      (@PMF.toMeasure X ⊤ Q)
  have hS_ne_top : S ≠ ⊤ := by
    intro htop
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hrho).ne'] at heq
    exact hfin.ne heq
  have hS_lt : S < ⊤ := lt_top_iff_ne_top.mpr hS_ne_top
  have hsh_lt : InformationTheory.pmfShannonEntropy (focalRatioPMF γ P Q) < ⊤ :=
    le_self_add.trans_lt hS_lt
  have hkl_lt : @InformationTheory.klDiv X ⊤ (@PMF.toMeasure X ⊤ (focalRatioPMF γ P Q))
      (@PMF.toMeasure X ⊤ Q) < ⊤ :=
    le_add_self.trans_lt hS_lt
  have h := congrArg ENNReal.toReal heq
  rw [toReal_focalEntropy_of_lt_top hfin,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hrho.le,
    ENNReal.toReal_add hsh_lt.ne hkl_lt.ne, add_comm] at h
  exact h

/-- Real-valued focal-entropy factorization on finite alphabets (Eq. (68)): for $\gamma \ge 0$,
$P_X \ll Q_X$, and $\rho_\gamma(P_X, Q_X) > 0$ on a finite type $X$,
$H_{\gamma,\mathbb{R}}(P_X, Q_X) =
\rho_\gamma(P_X, Q_X) (D_{\mathrm{KL}}(R_X \Vert Q_X) + H(R_X))$. -/
theorem focalEntropyReal_eq_focalRho_mul {X : Type*} [Fintype X] {γ : ℝ} (hγ : 0 ≤ γ)
    {P Q : PMF X} (hsub : P.support ⊆ Q.support) (hrho : 0 < focalRho γ P Q) :
    focalEntropyReal γ P Q =
      focalRho γ P Q *
        (InformationTheory.discreteKLDiv (fun x ↦ (focalRatioPMF γ P Q x).toReal)
          (fun x ↦ (Q x).toReal) +
          InformationTheory.pmfShannonEntropyReal (focalRatioPMF γ P Q)) := by
  have hsubR : (focalRatioPMF γ P Q).support ⊆ Q.support :=
    (focalRatioPMF_support_subset γ P Q).trans hsub
  rw [discreteKLDiv_add_pmfShannonEntropyReal hsubR, Finset.mul_sum, focalEntropyReal_fintype]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [toReal_focalRatioPMF hγ hrho x]
  have hrho_ne : focalRho γ P Q ≠ 0 := hrho.ne'
  rw [focalLoss_def, ← logLoss_def]
  field_simp

/-! ### Minimum Cross-Entropy vs. Minimum Focal-Entropy (Proposition 18, Eq. (70)) -/

/-- Lower comparison in $\mathbb{R}_{\ge 0}^\infty$: for all $\gamma \ge 0$ and all $P_X$,
$\inf_{Q_X} H_\gamma(P_X, Q_X) \le \inf_{Q_X} H(P_X, Q_X)$. -/
theorem iInf_focalEntropy_le_iInf_pmfCrossEntropy {X : Type*} {γ : ℝ} (hγ : 0 ≤ γ) (P : PMF X) :
    (⨅ Q, focalEntropy γ P Q) ≤ ⨅ Q, InformationTheory.pmfCrossEntropy P Q :=
  le_iInf fun Q ↦ (iInf_le _ Q).trans (focalEntropy_le_crossEntropy hγ P Q)

/-- Upper comparison in $\mathbb{R}_{\ge 0}^\infty$: for all $\gamma \ge 0$ and all $P_X$,
$\inf_{Q_X} H(P_X, Q_X) \le \inf_{Q_X} H_\gamma(P_X, Q_X) + e^{1/e} \gamma$. -/
theorem iInf_pmfCrossEntropy_le_iInf_focalEntropy_add {X : Type*} {γ : ℝ} (hγ : 0 ≤ γ)
    (P : PMF X) :
    (⨅ Q, InformationTheory.pmfCrossEntropy P Q) ≤
      (⨅ Q, focalEntropy γ P Q) + ENNReal.ofReal (Real.exp (1 / Real.exp 1) * γ) := by
  rw [← tsub_le_iff_right]
  refine le_iInf fun Q ↦ ?_
  rw [tsub_le_iff_right]
  by_cases hsub : P.support ⊆ Q.support
  · calc (⨅ Q', InformationTheory.pmfCrossEntropy P Q')
        ≤ InformationTheory.pmfCrossEntropy P (focalTiltedPMF γ Q) :=
          iInf_le _ (focalTiltedPMF γ Q)
      _ = focalEntropy γ P Q + ENNReal.ofReal (focalLogPartition γ Q) :=
          (focalEntropy_add_focalLogPartition_eq_crossEntropy hγ hsub).symm
      _ ≤ focalEntropy γ P Q + ENNReal.ofReal (Real.exp (1 / Real.exp 1) * γ) :=
          add_le_add_right (ENNReal.ofReal_le_ofReal (focalLogPartition_le hγ Q)) _
  · rw [focalEntropy_eq_top_of_not_support_subset γ hsub, top_add]
    exact le_top

/-- Real-valued sandwich inequality (Eq. (70)): when $H(P_X) < \infty$ and $\gamma \ge 0$,
$0 \le \inf_{Q_X} H(P_X, Q_X) - \inf_{Q_X} H_\gamma(P_X, Q_X) \le e^{1/e} \gamma$. -/
theorem sub_iInf_focalEntropy_nonneg_and_le {X : Type*} {γ : ℝ} (hγ : 0 ≤ γ)
    {P : PMF X} (hP : InformationTheory.pmfShannonEntropy P < ⊤) :
    0 ≤ (⨅ Q, InformationTheory.pmfCrossEntropy P Q).toReal -
          (⨅ Q, focalEntropy γ P Q).toReal ∧
      (⨅ Q, InformationTheory.pmfCrossEntropy P Q).toReal -
        (⨅ Q, focalEntropy γ P Q).toReal ≤ Real.exp (1 / Real.exp 1) * γ := by
  have hI0_lt : (⨅ Q, InformationTheory.pmfCrossEntropy P Q) < ⊤ :=
    (iInf_le _ P).trans_lt (by simpa [InformationTheory.pmfCrossEntropy_self] using hP)
  have hIγ_lt : (⨅ Q, focalEntropy γ P Q) < ⊤ :=
    (iInf_focalEntropy_le_iInf_pmfCrossEntropy hγ P).trans_lt hI0_lt
  constructor
  · have hle := ENNReal.toReal_mono hI0_lt.ne (iInf_focalEntropy_le_iInf_pmfCrossEntropy hγ P)
    linarith
  · have hrhs_ne_top :
        (⨅ Q, focalEntropy γ P Q) + ENNReal.ofReal (Real.exp (1 / Real.exp 1) * γ) ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨hIγ_lt.ne, ENNReal.ofReal_ne_top⟩
    have hle := ENNReal.toReal_mono hrhs_ne_top (iInf_pmfCrossEntropy_le_iInf_focalEntropy_add hγ P)
    rw [ENNReal.toReal_add hIγ_lt.ne ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (mul_nonneg (Real.exp_pos _).le hγ)] at hle
    linarith

end Papers.arxiv_2603_02533

end

end
