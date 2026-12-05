module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yann McLatchie, Louis Sharrock, David T.
   Frazier, Jeremias Knoblauch, "Markov chain Monte Carlo for predictively oriented posteriors",
   arXiv:2610.01818 (v1), https://arxiv.org/abs/2610.01818v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_01818.Defs
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs

import PaperLib.InformationTheory.Renyi.Hellinger
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Topology.Order.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.InformationTheory.KullbackLeibler.Pinsker

/-!
# Posterior Concentration in Probability

Finite-$n$ and asymptotic $1 - o(1)$ posterior concentration in probability under local Lipschitz
identifiability, together with concrete non-vacuous
witnesses on `Bool` (Pinsker / KL) and $\mathbb{R}$ (Gaussian Hellinger).

## Main declarations

* `posterior_concentration_in_prob`, `tendsto_posterior_concentration`: non-asymptotic and
  $1 - o(1)$ asymptotic posterior concentration.
* `exists_posterior_concentration_witness`, `exists_posterior_concentration_real_witness`:
  non-vacuous intended-domain witnesses on `Bool` and $\mathbb{R}$.

## Source correspondence

* `mcmc-pro-v3.tex` (`arXiv:2610.01818v1`):
  Appendix B.5.

## Formalization Notes

None.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2610_01818

section PosteriorConcentration

variable {Θ 𝓧 : Type*} [MeasurableSpace Θ] [MeasurableSpace 𝓧]

private lemma integrable_rpow_of_nonneg_of_integrable {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ} {r : ℝ}
    (hf_nn : ∀ x, 0 ≤ f x) (hf_int : Integrable f μ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    Integrable (fun x ↦ f x ^ r) μ := by
  refine ((integrable_const (1 : ℝ)).add hf_int).mono'
    ((Real.continuous_rpow_const hr0).measurable.comp_aemeasurable
      hf_int.aemeasurable).aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (hf_nn x) _), Pi.add_apply]
  exact Real.rpow_le_one_add (hf_nn x) hr0 hr1

/-- **Theorem B.4** (`\label{thm:posterior-concentration}`, finite-$n$ bound): under local
Lipschitz identifiability (`HasPosteriorIdentifiabilityLipschitz`) and a predictive divergence
rate bound $\mathbb{E}_0[D(P_{\overline{Q}_{n,m}}, P_0)] \le C_{\mathrm{pred}} \gamma$, for any
$M > 0$ with $M \gamma^{1/a} \le \varepsilon$, the tail probability satisfies
$P_0^{\otimes n}\{\mathsf{d}_1(\overline{Q}_{n,m}, Q^\star) > C M \gamma^{1/a}\} \le
(K C_{\mathrm{pred}})^{1/a} / M$. -/
theorem posterior_concentration_in_prob
    {P : Kernel Θ 𝓧} {S : Measure 𝓧 → 𝓧 → ℝ}
    {P₀ : Measure 𝓧} [IsProbabilityMeasure P₀] {π₀ Q_star : Measure Θ}
    {d₁ : Measure Θ → Measure Θ → ℝ} {d₂ D : Measure 𝓧 → Measure 𝓧 → ℝ}
    {C ε a K C_pred γ M lam : ℝ} {n m : ℕ}
    (hconc : HasPosteriorIdentifiabilityLipschitz P P₀ π₀ Q_star d₁ d₂ D C ε a K)
    (hC_pred : 0 ≤ C_pred) (hγ : 0 < γ) (hM : 0 < M)
    (hsmall : M * γ ^ ((1 : ℝ) / a) ≤ ε)
    (hpost_prob : ∀ x : Fin n → 𝓧, IsProbabilityMeasure (particleProPosterior P S π₀ lam m x))
    (hint_d₂ : Integrable (fun x : Fin n → 𝓧 ↦
      d₂ (inducedPredictive P (particleProPosterior P S π₀ lam m x)) P₀)
      (Measure.pi fun _ : Fin n ↦ P₀))
    (hint_D : Integrable (fun x : Fin n → 𝓧 ↦
      D (inducedPredictive P (particleProPosterior P S π₀ lam m x)) P₀)
      (Measure.pi fun _ : Fin n ↦ P₀))
    (hpred_rate : (∫ x : Fin n → 𝓧,
      D (inducedPredictive P (particleProPosterior P S π₀ lam m x)) P₀
      ∂(Measure.pi fun _ : Fin n ↦ P₀)) ≤ C_pred * γ) :
    ((Measure.pi fun _ : Fin n ↦ P₀)
      {x : Fin n → 𝓧 |
        C * M * γ ^ ((1 : ℝ) / a) < d₁ (particleProPosterior P S π₀ lam m x) Q_star}).toReal ≤
      (K * C_pred) ^ ((1 : ℝ) / a) / M := by
  let Pn : Measure (Fin n → 𝓧) := Measure.pi fun _ : Fin n ↦ P₀
  have hPn_prob : IsProbabilityMeasure Pn :=
    Measure.pi.instIsProbabilityMeasure (fun _ : Fin n ↦ P₀)
  have ha_pos : 0 < a := zero_lt_one.trans_le hconc.exp_ge_one
  have ha_inv_pos : 0 < (1 : ℝ) / a := div_pos zero_lt_one ha_pos
  have ha_inv_le_one : (1 : ℝ) / a ≤ 1 := (div_le_one ha_pos).mpr hconc.exp_ge_one
  have hint_D_rpow : Integrable (fun x : Fin n → 𝓧 ↦
      (D (inducedPredictive P (particleProPosterior P S π₀ lam m x)) P₀) ^ ((1 : ℝ) / a)) Pn :=
    integrable_rpow_of_nonneg_of_integrable (fun _ ↦ hconc.D_nonneg _ _) hint_D
      ha_inv_pos.le ha_inv_le_one
  have hsub : {x : Fin n → 𝓧 |
      C * M * γ ^ ((1 : ℝ) / a) < d₁ (particleProPosterior P S π₀ lam m x) Q_star} ⊆
      {x : Fin n → 𝓧 | M * γ ^ ((1 : ℝ) / a) ≤
        d₂ (inducedPredictive P (particleProPosterior P S π₀ lam m x)) P₀} := by
    intro x hx; simp only [mem_ofPred_eq] at hx ⊢; by_contra hlt; push Not at hlt
    have hcontr : d₁ (particleProPosterior P S π₀ lam m x) Q_star ≤
        C * M * γ ^ ((1 : ℝ) / a) := by
      have hlip := hconc.local_lip (particleProPosterior P S π₀ lam m x) (hpost_prob x)
        (by rw [hconc.predictive_eq]; exact hlt.le.trans hsmall)
      rw [hconc.predictive_eq] at hlip
      calc d₁ (particleProPosterior P S π₀ lam m x) Q_star
          ≤ C * d₂ (inducedPredictive P (particleProPosterior P S π₀ lam m x)) P₀ := hlip
        _ ≤ C * (M * γ ^ ((1 : ℝ) / a)) := mul_le_mul_of_nonneg_left hlt.le hconc.const_nonneg
        _ = C * M * γ ^ ((1 : ℝ) / a) := by ring
    linarith
  have hjensen : (∫ x, d₂ (inducedPredictive P (particleProPosterior P S π₀ lam m x)) P₀ ∂Pn) ≤
      (K * C_pred) ^ ((1 : ℝ) / a) * γ ^ ((1 : ℝ) / a) := by
    have hpt_rpow : ∀ x : Fin n → 𝓧,
        d₂ (inducedPredictive P (particleProPosterior P S π₀ lam m x)) P₀ ≤
          K ^ ((1 : ℝ) / a) *
            (D (inducedPredictive P (particleProPosterior P S π₀ lam m x)) P₀) ^ ((1 : ℝ) / a) :=
      fun x ↦ by
        have hd₂_nn := hconc.d₂_nonneg
          (inducedPredictive P (particleProPosterior P S π₀ lam m x)) P₀
        have hD_nn := hconc.D_nonneg
          (inducedPredictive P (particleProPosterior P S π₀ lam m x)) P₀
        have hpt_a := hconc.power_dom (particleProPosterior P S π₀ lam m x) (hpost_prob x)
        rw [hconc.predictive_eq] at hpt_a
        calc d₂ (inducedPredictive P (particleProPosterior P S π₀ lam m x)) P₀
            = ((d₂ (inducedPredictive P (particleProPosterior P S π₀ lam m x)) P₀) ^ a) ^
                ((1 : ℝ) / a) := by
              rw [← Real.rpow_mul hd₂_nn, mul_one_div_cancel ha_pos.ne', Real.rpow_one]
          _ ≤ (K * D (inducedPredictive P (particleProPosterior P S π₀ lam m x)) P₀) ^
                ((1 : ℝ) / a) :=
              Real.rpow_le_rpow (Real.rpow_nonneg hd₂_nn a) hpt_a ha_inv_pos.le
          _ = K ^ ((1 : ℝ) / a) *
                (D (inducedPredictive P (particleProPosterior P S π₀ lam m x)) P₀) ^
                  ((1 : ℝ) / a) := Real.mul_rpow hconc.scale_pos.le hD_nn
    have hjen_neg := (Real.concaveOn_rpow ha_inv_pos.le ha_inv_le_one).neg.map_integral_le
      (by fun_prop) isClosed_Ici (Filter.Eventually.of_forall fun x ↦ hconc.D_nonneg _ _)
      hint_D hint_D_rpow.neg
    change -(∫ x, (D (inducedPredictive P (particleProPosterior P S π₀ lam m x)) P₀) ∂Pn) ^
        ((1 : ℝ) / a) ≤
      ∫ x, -(D (inducedPredictive P (particleProPosterior P S π₀ lam m x)) P₀) ^
        ((1 : ℝ) / a) ∂Pn at hjen_neg
    rw [integral_neg, neg_le_neg_iff] at hjen_neg
    calc (∫ x, d₂ (inducedPredictive P (particleProPosterior P S π₀ lam m x)) P₀ ∂Pn)
        ≤ ∫ x, K ^ ((1 : ℝ) / a) *
            (D (inducedPredictive P (particleProPosterior P S π₀ lam m x)) P₀) ^
              ((1 : ℝ) / a) ∂Pn :=
          integral_mono hint_d₂ (hint_D_rpow.const_mul _) hpt_rpow
      _ = K ^ ((1 : ℝ) / a) *
            ∫ x, (D (inducedPredictive P (particleProPosterior P S π₀ lam m x)) P₀) ^
              ((1 : ℝ) / a) ∂Pn := integral_const_mul _ _
      _ ≤ K ^ ((1 : ℝ) / a) * (C_pred * γ) ^ ((1 : ℝ) / a) :=
          mul_le_mul_of_nonneg_left (hjen_neg.trans (Real.rpow_le_rpow
            (integral_nonneg fun x ↦ hconc.D_nonneg _ _) hpred_rate ha_inv_pos.le))
            (Real.rpow_nonneg hconc.scale_pos.le _)
      _ = (K * C_pred) ^ ((1 : ℝ) / a) * γ ^ ((1 : ℝ) / a) := by
          rw [Real.mul_rpow hconc.scale_pos.le hC_pred, Real.mul_rpow hC_pred hγ.le, mul_assoc]
  have hγ_rpow_pos : 0 < γ ^ ((1 : ℝ) / a) := Real.rpow_pos_of_pos hγ _
  have hthresh_pos : 0 < M * γ ^ ((1 : ℝ) / a) := mul_pos hM hγ_rpow_pos
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun x ↦ hconc.d₂_nonneg _ _) hint_d₂ (M * γ ^ ((1 : ℝ) / a))
  have hprod : (M * γ ^ ((1 : ℝ) / a)) *
      Pn.real {x : Fin n → 𝓧 |
        C * M * γ ^ ((1 : ℝ) / a) < d₁ (particleProPosterior P S π₀ lam m x) Q_star} ≤
      (K * C_pred) ^ ((1 : ℝ) / a) * γ ^ ((1 : ℝ) / a) :=
    (mul_le_mul_of_nonneg_left (measureReal_mono hsub) hthresh_pos.le).trans
      (hmarkov.trans hjensen)
  calc Pn.real {x : Fin n → 𝓧 |
        C * M * γ ^ ((1 : ℝ) / a) < d₁ (particleProPosterior P S π₀ lam m x) Q_star}
      ≤ ((K * C_pred) ^ ((1 : ℝ) / a) * γ ^ ((1 : ℝ) / a)) / (M * γ ^ ((1 : ℝ) / a)) :=
        (le_div_iff₀' hthresh_pos).mpr hprod
    _ = (K * C_pred) ^ ((1 : ℝ) / a) / M := by field_simp [hM.ne', hγ_rpow_pos.ne']

/-- **Theorem B.4** (`\label{thm:posterior-concentration}`, asymptotic $1 - o(1)$ form):
for sequences $m_n, \lambda_n, \gamma_n > 0$ and $M_n \to \infty$ with
$M_n \gamma_n^{1/a} \to 0$, if eventually $\mathbb{E}_0[D(P_{\overline{Q}_{n,m_n}}, P_0)] \le
C_{\mathrm{pred}} \gamma_n$, then
$P_0^{\otimes n}\{\mathsf{d}_1(\overline{Q}_{n,m_n}, Q^\star) \le M_n \gamma_n^{1/a}\} \to 1$. -/
theorem tendsto_posterior_concentration
    {P : Kernel Θ 𝓧} {S : Measure 𝓧 → 𝓧 → ℝ}
    {P₀ : Measure 𝓧} [IsProbabilityMeasure P₀] {π₀ Q_star : Measure Θ}
    {d₁ : Measure Θ → Measure Θ → ℝ} {d₂ D : Measure 𝓧 → Measure 𝓧 → ℝ}
    {C ε a K C_pred : ℝ} (m_seq : ℕ → ℕ) (lam_seq γ M_seq : ℕ → ℝ)
    (hconc : HasPosteriorIdentifiabilityLipschitz P P₀ π₀ Q_star d₁ d₂ D C ε a K)
    (hC_pred : 0 ≤ C_pred)
    (hγ_pos : ∀ᶠ n in atTop, 0 < γ n)
    (hM_tendsto : Tendsto M_seq atTop atTop)
    (hsmall_tendsto : Tendsto (fun n ↦ M_seq n * (γ n) ^ ((1 : ℝ) / a)) atTop (𝓝 0))
    (hpost_prob : ∀ᶠ n in atTop,
      ∀ x : Fin n → 𝓧, IsProbabilityMeasure (particleProPosterior P S π₀ (lam_seq n) (m_seq n) x))
    (hint_d₂ : ∀ᶠ n in atTop, Integrable (fun x : Fin n → 𝓧 ↦
      d₂ (inducedPredictive P (particleProPosterior P S π₀ (lam_seq n) (m_seq n) x)) P₀)
      (Measure.pi fun _ : Fin n ↦ P₀))
    (hint_D : ∀ᶠ n in atTop, Integrable (fun x : Fin n → 𝓧 ↦
      D (inducedPredictive P (particleProPosterior P S π₀ (lam_seq n) (m_seq n) x)) P₀)
      (Measure.pi fun _ : Fin n ↦ P₀))
    (hpred_rate : ∀ᶠ n in atTop, (∫ x : Fin n → 𝓧,
      D (inducedPredictive P (particleProPosterior P S π₀ (lam_seq n) (m_seq n) x)) P₀
      ∂(Measure.pi fun _ : Fin n ↦ P₀)) ≤ C_pred * γ n) :
    Tendsto (fun n ↦ ((Measure.pi fun _ : Fin n ↦ P₀)
      {x : Fin n → 𝓧 | d₁ (particleProPosterior P S π₀ (lam_seq n) (m_seq n) x) Q_star ≤
        M_seq n * (γ n) ^ ((1 : ℝ) / a)}).toReal) atTop (𝓝 1) := by
  let C' : ℝ := max C 1
  have hC'_pos : 0 < C' := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  have hC_le_C' : C ≤ C' := le_max_left C 1
  have h1_le_C' : 1 ≤ C' := le_max_right C 1
  have hev_M_pos : ∀ᶠ n in atTop, 0 < M_seq n / C' :=
    (hM_tendsto.atTop_div_const hC'_pos).eventually (Filter.eventually_gt_atTop 0)
  have hev_small : ∀ᶠ n in atTop, M_seq n * (γ n) ^ ((1 : ℝ) / a) ≤ ε :=
    hsmall_tendsto.eventually (ge_mem_nhds hconc.eps_pos)
  have hlow : ∀ᶠ n in atTop,
      1 - C' * (K * C_pred) ^ ((1 : ℝ) / a) / M_seq n ≤
        ((Measure.pi fun _ : Fin n ↦ P₀)
          {x : Fin n → 𝓧 | d₁ (particleProPosterior P S π₀ (lam_seq n) (m_seq n) x) Q_star ≤
            M_seq n * (γ n) ^ ((1 : ℝ) / a)}).toReal := by
    filter_upwards [hγ_pos, hev_M_pos, hev_small, hpost_prob, hint_d₂, hint_D, hpred_rate] with
      n hγn hMn_pos hsmall_n hprob_n hd₂_n hD_n hrate_n
    let Pn : Measure (Fin n → 𝓧) := Measure.pi fun _ : Fin n ↦ P₀
    have hPn_prob : IsProbabilityMeasure Pn :=
      Measure.pi.instIsProbabilityMeasure (fun _ : Fin n ↦ P₀)
    have hM_pos_n : 0 < M_seq n := by
      have := mul_pos hMn_pos hC'_pos; rwa [div_mul_cancel₀ _ hC'_pos.ne'] at this
    have hsmall' : (M_seq n / C') * (γ n) ^ ((1 : ℝ) / a) ≤ ε :=
      (mul_le_mul_of_nonneg_right (div_le_self hM_pos_n.le h1_le_C')
        (Real.rpow_nonneg hγn.le _)).trans hsmall_n
    have htail := posterior_concentration_in_prob hconc hC_pred hγn hMn_pos hsmall'
      hprob_n hd₂_n hD_n hrate_n
    let E : Set (Fin n → 𝓧) := {x | d₁ (particleProPosterior P S π₀ (lam_seq n) (m_seq n) x)
      Q_star ≤ M_seq n * (γ n) ^ ((1 : ℝ) / a)}
    have hEc_sub : Eᶜ ⊆ {x : Fin n → 𝓧 | C * (M_seq n / C') * (γ n) ^ ((1 : ℝ) / a) <
        d₁ (particleProPosterior P S π₀ (lam_seq n) (m_seq n) x) Q_star} := fun x hx ↦ by
      simp only [E, mem_compl_iff, mem_ofPred_eq, not_le] at hx ⊢
      have hCM : C * (M_seq n / C') ≤ M_seq n :=
        (mul_le_mul_of_nonneg_right hC_le_C' hMn_pos.le).trans_eq (mul_div_cancel₀ _ hC'_pos.ne')
      exact (mul_le_mul_of_nonneg_right hCM (Real.rpow_nonneg hγn.le _)).trans_lt hx
    have hcompl_le : Pn.real Eᶜ ≤ C' * (K * C_pred) ^ ((1 : ℝ) / a) / M_seq n :=
      ((measureReal_mono (μ := Pn) hEc_sub).trans htail).trans_eq (by
        rw [div_div_eq_mul_div, mul_comm _ C'])
    have huniv : (1 : ℝ) ≤ Pn.real E + Pn.real Eᶜ := by
      have h := measureReal_union_le (μ := Pn) E Eᶜ
      rwa [union_compl_self, probReal_univ] at h
    change 1 - C' * (K * C_pred) ^ ((1 : ℝ) / a) / M_seq n ≤ Pn.real E
    linarith
  have hupp : ∀ᶠ n in atTop,
      ((Measure.pi fun _ : Fin n ↦ P₀)
        {x : Fin n → 𝓧 | d₁ (particleProPosterior P S π₀ (lam_seq n) (m_seq n) x) Q_star ≤
          M_seq n * (γ n) ^ ((1 : ℝ) / a)}).toReal ≤ 1 :=
    Filter.Eventually.of_forall fun n ↦ by
      let Pn : Measure (Fin n → 𝓧) := Measure.pi fun _ : Fin n ↦ P₀
      have hPn_prob : IsProbabilityMeasure Pn :=
        Measure.pi.instIsProbabilityMeasure (fun _ : Fin n ↦ P₀)
      exact (measureReal_mono (μ := Pn) (Set.subset_univ _)).trans_eq probReal_univ
  have hdiv_tendsto :
      Tendsto (fun n ↦ 1 - C' * (K * C_pred) ^ ((1 : ℝ) / a) / M_seq n) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hM_tendsto)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hdiv_tendsto tendsto_const_nhds hlow hupp

private lemma inducedPredictive_kernel_id {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) :
    inducedPredictive Kernel.id μ = μ := by
  ext s hs
  rw [inducedPredictive_def, Measure.bind_apply hs (Kernel.aemeasurable _)]
  have hdir : (fun a : Ω ↦ (Kernel.id : Kernel Ω Ω) a s) = s.indicator 1 := by
    ext a; rw [Kernel.id_apply, Measure.dirac_apply' _ hs]
  rw [hdir, lintegral_indicator_one hs]

/-- Concrete non-vacuous intended-domain witness for `HasPosteriorIdentifiabilityLipschitz`
and `posterior_concentration_in_prob` on `Bool` ($\Theta = \mathcal{X} = \mathrm{Bool}$) with
full-support target $P_0 = \frac{1}{2}\delta_{\mathrm{true}} + \frac{1}{2}\delta_{\mathrm{false}}$,
total variation $\mathsf{d}_1 = \mathsf{d}_2 = \mathrm{tvDist}$, and KL divergence
$D = d_{\mathrm{KL}}$ with Pinsker exponent $a = 2$ and scale $K = 2$. -/
theorem exists_posterior_concentration_witness :
    ∃ (P : Kernel Bool Bool) (P₀ : Measure Bool) (π₀ Q_star : Measure Bool),
      IsMarkovKernel P ∧ IsProbabilityMeasure P₀ ∧ IsProbabilityMeasure π₀ ∧
      HasPosteriorIdentifiabilityLipschitz P P₀ π₀ Q_star
        (fun Q Q' ↦ tvDist Q Q') (fun μ ν ↦ tvDist μ ν)
        (fun μ ν ↦ (klDiv μ ν).toReal) 1 1 2 2 := by
  let P₀ : Measure Bool := (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false
  have hP₀ : IsProbabilityMeasure P₀ := ⟨by simp [P₀, ENNReal.inv_two_add_inv_two]⟩
  refine ⟨Kernel.id, P₀, P₀, P₀, inferInstance, hP₀, hP₀,
    { isProb := hP₀, kl_ne_top := by simp, predictive_eq := by simp [inducedPredictive_def],
      d₁_nonneg := fun _ _ ↦ tvDist_nonneg, d₂_nonneg := fun _ _ ↦ tvDist_nonneg,
      D_nonneg := fun _ _ ↦ ENNReal.toReal_nonneg, const_nonneg := zero_le_one,
      eps_pos := zero_lt_one, exp_ge_one := one_le_two, scale_pos := zero_lt_two,
      local_lip := fun Q _ _ ↦ by simp [inducedPredictive_def], power_dom := fun Q hQ ↦ ?_ }⟩
  rw [inducedPredictive_kernel_id Q, inducedPredictive_kernel_id P₀]
  have hkl_ne_top : klDiv Q P₀ ≠ ∞ := by
    rw [klDiv_ne_top_iff]; refine ⟨fun s hs ↦ ?_, Integrable.of_finite⟩
    rcases Set.eq_empty_or_nonempty s with rfl | ⟨b, hb⟩
    · simp
    · cases b <;> exact absurd (measure_mono_null (Set.singleton_subset_iff.mpr hb) hs)
        (by simp [P₀])
  have htoReal := ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) hkl_ne_top)
    (TauCeti.etvDist_sq_le_two_mul_klDiv (μ := Q) (ν := P₀))
  rw [ENNReal.toReal_pow, ENNReal.toReal_mul] at htoReal
  simpa [tvDist, Real.rpow_two] using htoReal

/-- Concrete continuous-domain witness for `HasPosteriorIdentifiabilityLipschitz` on
$\Theta = \mathbb{R}$, $\mathcal{X} = \mathbb{R}$ with Gaussian prior/target
$P_0 = \Pi = Q^\star = \mathcal{N}(0, 1)$, $\mathsf{d}_1 = \mathsf{d}_2 = \mathrm{tvDist}$,
and squared Hellinger divergence $D(\mu, \nu) = H^2(\mu, \nu)$ ($a = 2, K = 8$). -/
theorem exists_posterior_concentration_real_witness :
    ∃ (P : Kernel ℝ ℝ) (P₀ : Measure ℝ) (π₀ Q_star : Measure ℝ),
      IsMarkovKernel P ∧ IsProbabilityMeasure P₀ ∧ IsProbabilityMeasure π₀ ∧
      HasPosteriorIdentifiabilityLipschitz P P₀ π₀ Q_star
        (fun Q Q' ↦ tvDist Q Q') (fun μ ν ↦ tvDist μ ν)
        (fun μ ν ↦ (ehellingerSq μ ν).toReal) 1 1 2 8 := by
  let P₀ : Measure ℝ := gaussianReal 0 1
  refine ⟨Kernel.id, P₀, P₀, P₀, inferInstance, inferInstance, inferInstance,
    { isProb := inferInstance, kl_ne_top := by simp,
      predictive_eq := by simp [inducedPredictive_def],
      d₁_nonneg := fun _ _ ↦ tvDist_nonneg, d₂_nonneg := fun _ _ ↦ tvDist_nonneg,
      D_nonneg := fun _ _ ↦ ENNReal.toReal_nonneg, const_nonneg := zero_le_one,
      eps_pos := zero_lt_one, exp_ge_one := one_le_two, scale_pos := by norm_num,
      local_lip := fun Q _ _ ↦ by simp [inducedPredictive_def], power_dom := fun Q hQ ↦ ?_ }⟩
  rw [inducedPredictive_kernel_id Q, inducedPredictive_kernel_id P₀]
  have hsq_le_one : ehellingerSq Q P₀ ≤ 1 :=
    (ehellingerSq_add_ehellingerAffinity (μ := Q) (ν := P₀)) ▸ le_self_add
  have htoReal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (by norm_num) (hsq_le_one.trans_lt ENNReal.one_lt_top).ne)
    (etvDist_sq_le_eight_mul_ehellingerSq (μ := Q) (ν := P₀))
  rw [ENNReal.toReal_pow, ENNReal.toReal_mul] at htoReal
  simpa [tvDist, Real.rpow_two] using htoReal

end PosteriorConcentration

end Papers.arxiv_2610_01818
