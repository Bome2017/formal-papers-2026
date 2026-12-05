module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Denis Zorba, Michal Valko, "An analysis of
   Mirror-Descent Soft Actor-Critic", arXiv:2609.35466 (v1), https://arxiv.org/abs/2609.35466.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_35466.BoundedLogDensityAndThreePoint

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import TauCeti.InformationTheory.KullbackLeibler.ChangeOfReference

/-!
# Variational Optimality and Mirror-Descent Regret Bounds

Formalization of the proximal variational optimality of `mirrorTarget`, statewise mirror-descent
regret, and summed mirror-descent regret for *An analysis of Mirror-Descent Soft Actor-Critic*
(`arXiv:2609.35466v1`):

* `mirrorTarget_minimizes_proximal`: $\pi^{n+1}(\cdot \mid s)$
  minimizes the linearized soft Bellman objective plus $\lambda^{-1} \mathrm{KL}(\cdot \mid
  \pi^n(\cdot \mid s))$ over $M_\Lambda$.
* `mirror_regret_statewise`: statewise mirror-descent
  regret inequality.
* `mirror_regret_sum`: telescoped regret integrated against
  $d_\rho^{\pi^*}$ over $k = 0, \ldots, n - 1$.

## Source correspondence

* `main_arxiv.tex` (`arXiv:2609.35466v1`):
  * Section 9 (`\label{eq:mirror_regret_statewise}`, Eq. (749)–(841)).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_35466

open MeasureTheory ProbabilityTheory InformationTheory Set Filter
open scoped ENNReal NNReal Topology

/-- Variational optimality of the mirror-descent target:
$\pi^{n+1}(\cdot \mid s)$ minimizes $m \mapsto \int_A \lambda(\widehat{Q}^n(s, a) + \tau
\log \frac{d\pi^n}{d\Lambda}(s, a))\,m(da) + \mathrm{KL}(m \mid \pi^n(\cdot \mid s))$ over
$M_\Lambda$. -/
theorem mirrorTarget_minimizes_proximal {S : Type*} [MeasurableSpace S] {M : ℕ}
    (mdp : EntropyRegMDP S M) {lam : ℝ} (hlam : 0 < lam)
    (QHat : ℕ → BoundedBorelMap (S × ActionSpace M) ℝ) (n : ℕ) (s : S)
    {m : Measure (ActionSpace M)} (hm : HasBoundedLogDensity m) :
    let mPrev := mirrorTarget mdp lam QHat n s
    let mNext := mirrorTarget mdp lam QHat (n + 1) s
    let pot := fun a ↦ lam * (QHat n (s, a) + mdp.tau * llr mPrev (actionLebesgue M) a)
    (∫ a, pot a ∂mNext) + (klDiv mNext mPrev).toReal ≤
      (∫ a, pot a ∂m) + (klDiv m mPrev).toReal := by
  intro mPrev mNext pot
  have hmPrev := hasBoundedLogDensity_mirrorTarget mdp lam QHat n s
  have hmNext := hasBoundedLogDensity_mirrorTarget mdp lam QHat (n + 1) s
  let _ := hmPrev.isProbabilityMeasure
  let _ := hmNext.isProbabilityMeasure
  let _ := hm.isProbabilityMeasure
  obtain ⟨C₀, _, hC₀⟩ := (hasBoundedLogDensity_iff.mp hmPrev).2.2.2
  have hpot_meas : Measurable pot :=
    (((QHat n).measurable.comp (measurable_const.prodMk measurable_id)).add
      ((measurable_llr _ _).const_mul mdp.tau)).const_mul lam
  have hpot_bdd : ∃ B : ℝ, ∀ᵐ a ∂mPrev, B ≤ pot a := by
    refine ⟨-(lam * (‖QHat n‖ + mdp.tau * C₀)), ?_⟩
    filter_upwards [hmPrev.ac_lebesgue.ae_le hC₀] with a ha
    have hq := neg_le_of_abs_le ((QHat n).norm_coe_le_norm (s, a))
    have hl := neg_le_of_abs_le ha
    dsimp only [pot, mPrev]
    have htau : -(mdp.tau * C₀) ≤ mdp.tau * llr ((mirrorTarget mdp lam QHat n) s)
        (actionLebesgue M) a := by
      have hmul := mul_le_mul_of_nonneg_left hl mdp.tau_pos.le
      linarith
    nlinarith [hlam]
  have hpot_int : Integrable pot m := by
    refine Integrable.of_bound hpot_meas.aestronglyMeasurable
      (lam * (‖QHat n‖ + mdp.tau * C₀)) ?_
    filter_upwards [hm.ac_lebesgue.ae_le hC₀] with a ha
    rw [Real.norm_eq_abs]
    dsimp only [pot]
    rw [abs_mul, abs_of_pos hlam]
    refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) hlam.le
    rw [abs_mul, abs_of_pos mdp.tau_pos]
    exact add_le_add ((QHat n).norm_coe_le_norm (s, a))
      (mul_le_mul_of_nonneg_left ha mdp.tau_pos.le)
  have hmNext_eq : mNext = gibbsPosterior mPrev pot :=
    mirrorTarget_succ_eq_gibbsPosterior mdp lam QHat n s
  have hlo := neg_log_gibbsPartition_le_toReal_klDiv_add_integral (γ := mPrev) (μ := m)
    hpot_meas.aemeasurable hpot_bdd hpot_int (hm.klDiv_ne_top hmPrev)
  have hatt := toReal_klDiv_gibbsPosterior_add_integral (γ := mPrev) (c := pot)
    hpot_meas.aemeasurable hpot_bdd
  rw [← hmNext_eq] at hatt
  linarith

/-- **Statewise mirror-descent regret** (`\label{eq:mirror_regret_statewise}`,
`main_arxiv.tex` L832–837): for every $n \ge 0$ and $s \in S$,
$\int_A \widehat{Q}^n(s, a)(\pi^n - \pi^*)(da \mid s) + \tau (\mathrm{H}(\pi^*(\cdot \mid s)) -
\mathrm{H}(\pi^n(\cdot \mid s))) \le \lambda^{-1}(\mathrm{KL}(\pi^* \mid \pi^n)(s) -
\mathrm{KL}(\pi^* \mid \pi^{n+1})(s)) + \frac{\lambda}{2}(\widehat{Q}_{\max} + \tau C_{\log})^2$
with $C_{\log} = \frac{2\widehat{Q}_{\max}}{\tau}$. -/
theorem mirror_regret_statewise {S : Type*} [MeasurableSpace S] {M : ℕ}
    (mdp : EntropyRegMDP S M) {lam QMax : ℝ} (hlam : 0 < lam)
    (hτlam : mdp.tau * lam ≤ 1) (hQMax : 0 ≤ QMax)
    (QHat : ℕ → BoundedBorelMap (S × ActionSpace M) ℝ) (hQ : ∀ k, ‖QHat k‖ ≤ QMax)
    (n : ℕ) (s : S) :
    (∫ a, QHat n (s, a) ∂(mirrorTarget mdp lam QHat n s)) -
      (∫ a, QHat n (s, a) ∂(optPolicy mdp s)) +
      mdp.tau * (actionEntropy (optPolicy mdp s) -
        actionEntropy (mirrorTarget mdp lam QHat n s)) ≤
      lam⁻¹ * ((klDiv (optPolicy mdp s) (mirrorTarget mdp lam QHat n s)).toReal -
        (klDiv (optPolicy mdp s) (mirrorTarget mdp lam QHat (n + 1) s)).toReal) +
        (lam / 2) * (QMax + mdp.tau * (2 * QMax / mdp.tau)) ^ 2 := by
  let Λ := actionLebesgue M
  let mPrev := mirrorTarget mdp lam QHat n s
  let mNext := mirrorTarget mdp lam QHat (n + 1) s
  let mStar := optPolicy mdp s
  have hmPrev := hasBoundedLogDensity_mirrorTarget mdp lam QHat n s
  have hmNext := hasBoundedLogDensity_mirrorTarget mdp lam QHat (n + 1) s
  have hmStar := hasBoundedLogDensity_optPolicy mdp s
  let _ := hmPrev.isProbabilityMeasure
  let _ := hmNext.isProbabilityMeasure
  let _ := hmStar.isProbabilityMeasure
  set Clog := 2 * QMax / mdp.tau
  have hClog_nn : 0 ≤ Clog := div_nonneg (mul_nonneg zero_le_two hQMax) mdp.tau_pos.le
  have hbound_nn : 0 ≤ QMax + mdp.tau * Clog :=
    add_nonneg hQMax (mul_nonneg mdp.tau_pos.le hClog_nn)
  have hClog_ae := abs_llr_mirrorTarget_le mdp hlam hτlam hQMax QHat hQ n s
  let fnTrunc : ActionSpace M → ℝ := fun a ↦
    if |llr mPrev Λ a| ≤ Clog then QHat n (s, a) + mdp.tau * llr mPrev Λ a else 0
  have hfn_meas : Measurable fnTrunc :=
    Measurable.ite ((continuous_abs.measurable.comp (measurable_llr _ _)) measurableSet_Iic)
      (((QHat n).measurable.comp (measurable_const.prodMk measurable_id)).add
        ((measurable_llr _ _).const_mul mdp.tau))
      measurable_const
  let fB : BoundedBorelMap (ActionSpace M) ℝ :=
    BoundedBorelMap.ofFunction fnTrunc hfn_meas ⟨QMax + mdp.tau * Clog, hbound_nn, fun a ↦ by
      dsimp only [fnTrunc]
      split_ifs with h
      · rw [Real.norm_eq_abs]
        calc |QHat n (s, a) + mdp.tau * llr mPrev Λ a|
            ≤ |QHat n (s, a)| + |mdp.tau * llr mPrev Λ a| := abs_add_le _ _
          _ ≤ QMax + mdp.tau * Clog := by
              rw [abs_mul, abs_of_pos mdp.tau_pos]
              exact add_le_add (((QHat n).norm_coe_le_norm (s, a)).trans (hQ n))
                (mul_le_mul_of_nonneg_left h mdp.tau_pos.le)
      · simpa using hbound_nn⟩
  have hG_eq : ∀ {μ : Measure (ActionSpace M)} (hμ : HasBoundedLogDensity μ),
      ∫ a, lam * (QHat n (s, a) + mdp.tau * llr mPrev Λ a) ∂μ = lam * ∫ a, fB a ∂μ := by
    intro μ hμ
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hμ.ac_lebesgue.ae_le hClog_ae] with a ha
    rw [BoundedBorelMap.ofFunction_apply]
    dsimp only [fnTrunc]
    split_ifs with hgood
    · rfl
    · exact absurd ha hgood
  let G : Measure (ActionSpace M) → ℝ := fun μ ↦
    ∫ a, lam * (QHat n (s, a) + mdp.tau * llr mPrev Λ a) ∂μ
  have hG_cvx : ∀ ⦃m₁ m₂ : Measure (ActionSpace M)⦄,
      HasBoundedLogDensity m₁ → HasBoundedLogDensity m₂ →
      ∀ ⦃t : ℝ⦄, 0 ≤ t → t ≤ 1 →
        G (ENNReal.ofReal (1 - t) • m₁ + ENNReal.ofReal t • m₂) ≤ (1 - t) * G m₁ + t * G m₂ := by
    intro m₁ m₂ hm₁ hm₂ t ht₀ ht₁
    have hmix := hasBoundedLogDensity_convex_mix hm₁ hm₂ ht₀ ht₁
    let _ := hm₁.isProbabilityMeasure; let _ := hm₂.isProbabilityMeasure
    let _ := hmix.isProbabilityMeasure
    dsimp only [G]
    rw [hG_eq hmix, hG_eq hm₁, hG_eq hm₂,
      integral_add_measure ((fB.integrable m₁).smul_measure ENNReal.ofReal_ne_top)
        ((fB.integrable m₂).smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure,
      ENNReal.toReal_ofReal (sub_nonneg.mpr ht₁), ENNReal.toReal_ofReal ht₀, smul_eq_mul,
      smul_eq_mul]
    exact le_of_eq (by ring)
  have htp := three_point_kl_mirror hG_cvx hmPrev hmNext
    (fun m hm ↦ mirrorTarget_minimizes_proximal mdp hlam QHat n s hm) hmStar
  have htp_div : ∫ a, fB a ∂mNext - ∫ a, fB a ∂mStar ≤
      lam⁻¹ * ((klDiv mStar mPrev).toReal - (klDiv mStar mNext).toReal -
        (klDiv mNext mPrev).toReal) := by
    dsimp only [G] at htp
    rw [hG_eq hmNext, hG_eq hmStar] at htp
    have h1 : lam * ((∫ a, fB a ∂mNext) - ∫ a, fB a ∂mStar) ≤
        (klDiv mStar mPrev).toReal - (klDiv mStar mNext).toReal - (klDiv mNext mPrev).toReal := by
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hlam.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hlam.ne', one_mul] at h2
  have hfB_norm : ‖fB‖ ≤ QMax + mdp.tau * Clog := by
    refine (BoundedBorelMap.norm_le hbound_nn).mpr fun a ↦ ?_
    rw [BoundedBorelMap.ofFunction_apply]
    dsimp only [fnTrunc]
    split_ifs with h
    · rw [Real.norm_eq_abs]
      calc |QHat n (s, a) + mdp.tau * llr mPrev Λ a|
          ≤ |QHat n (s, a)| + |mdp.tau * llr mPrev Λ a| := abs_add_le _ _
        _ ≤ QMax + mdp.tau * Clog := by
            rw [abs_mul, abs_of_pos mdp.tau_pos]
            exact add_le_add (((QHat n).norm_coe_le_norm (s, a)).trans (hQ n))
              (mul_le_mul_of_nonneg_left h mdp.tau_pos.le)
    · simpa using hbound_nn
  have hPinsker : ∫ a, fB a ∂mPrev - ∫ a, fB a ∂mNext ≤
      (QMax + mdp.tau * Clog) * √(2 * (klDiv mNext mPrev).toReal) := by
    calc ∫ a, fB a ∂mPrev - ∫ a, fB a ∂mNext
        ≤ |∫ a, fB a ∂mPrev - ∫ a, fB a ∂mNext| := le_abs_self _
      _ = |∫ a, fB a ∂mNext - ∫ a, fB a ∂mPrev| := abs_sub_comm _ _
      _ ≤ ‖fB‖ * √(2 * (klDiv mNext mPrev).toReal) :=
          abs_integral_sub_le_norm_mul_sqrt_two_klDiv mNext mPrev
            (hmNext.klDiv_ne_top hmPrev) fB
      _ ≤ (QMax + mdp.tau * Clog) * √(2 * (klDiv mNext mPrev).toReal) := by gcongr
  have hYoung : (QMax + mdp.tau * Clog) * √(2 * (klDiv mNext mPrev).toReal) -
      lam⁻¹ * (klDiv mNext mPrev).toReal ≤ (lam / 2) * (QMax + mdp.tau * Clog) ^ 2 := by
    have hkl_nn : 0 ≤ (klDiv mNext mPrev).toReal := ENNReal.toReal_nonneg
    have hsq : √(2 * (klDiv mNext mPrev).toReal) ^ 2 = 2 * (klDiv mNext mPrev).toReal :=
      Real.sq_sqrt (by positivity)
    have hquad : 0 ≤ (lam * (QMax + mdp.tau * Clog) -
        √(2 * (klDiv mNext mPrev).toReal)) ^ 2 := sq_nonneg _
    have h2 : 2 * lam * ((QMax + mdp.tau * Clog) * √(2 * (klDiv mNext mPrev).toReal)) ≤
        lam ^ 2 * (QMax + mdp.tau * Clog) ^ 2 + 2 * (klDiv mNext mPrev).toReal := by linarith
    have h3 := div_le_div_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ 2 * lam)
    have hlam_ne := hlam.ne'
    calc (QMax + mdp.tau * Clog) * √(2 * (klDiv mNext mPrev).toReal) -
          lam⁻¹ * (klDiv mNext mPrev).toReal
        = (2 * lam * ((QMax + mdp.tau * Clog) * √(2 * (klDiv mNext mPrev).toReal))) / (2 * lam) -
            lam⁻¹ * (klDiv mNext mPrev).toReal := by field_simp
      _ ≤ (lam ^ 2 * (QMax + mdp.tau * Clog) ^ 2 + 2 * (klDiv mNext mPrev).toReal) / (2 * lam) -
            lam⁻¹ * (klDiv mNext mPrev).toReal := sub_le_sub_right h3 _
      _ = (lam / 2) * (QMax + mdp.tau * Clog) ^ 2 := by field_simp; ring
  have hLHS : (∫ a, QHat n (s, a) ∂mPrev) - (∫ a, QHat n (s, a) ∂mStar) +
      mdp.tau * (actionEntropy mStar - actionEntropy mPrev) ≤
      ∫ a, fB a ∂mPrev - ∫ a, fB a ∂mStar := by
    have hf_split : ∀ {μ : Measure (ActionSpace M)} (hμ : HasBoundedLogDensity μ),
        ∫ a, fB a ∂μ = (∫ a, QHat n (s, a) ∂μ) + mdp.tau * ∫ a, llr mPrev Λ a ∂μ := by
      intro μ hμ
      let _ := hμ.isProbabilityMeasure
      have hcongr : (fB : ActionSpace M → ℝ) =ᵐ[μ]
          fun a ↦ QHat n (s, a) + mdp.tau * llr mPrev Λ a := by
        filter_upwards [hμ.ac_lebesgue.ae_le hClog_ae] with a ha
        rw [BoundedBorelMap.ofFunction_apply]
        dsimp only [fnTrunc]
        split_ifs with hgood
        · rfl
        · exact absurd ha hgood
      have hQ_int : Integrable (fun a ↦ QHat n (s, a)) μ :=
        ((QHat n).compL (Prod.mk s) (measurable_const.prodMk measurable_id)).integrable μ |>.congr
          (Eventually.of_forall fun a ↦ BoundedBorelMap.compL_apply (Prod.mk s) _ (QHat n) a)
      rw [integral_congr_ae hcongr, integral_add hQ_int
        ((hμ.integrable_llr_lebesgue hmPrev).const_mul mdp.tau), integral_const_mul]
    rw [hf_split hmPrev, hf_split hmStar,
      hmPrev.integral_llr_eq_neg_actionEntropy_sub_klDiv hmPrev,
      hmStar.integral_llr_eq_neg_actionEntropy_sub_klDiv hmPrev, klDiv_self, ENNReal.toReal_zero,
      sub_zero]
    linarith [mul_nonneg mdp.tau_pos.le (ENNReal.toReal_nonneg (a := klDiv mStar mPrev))]
  linarith

/-- **Summed mirror-descent regret** (`\label{eq:bound_after_sum}`, `main_arxiv.tex` L838–841):
summing over $k = 0, \ldots, n - 1$ and integrating against $d_\rho^{\pi^*}$ yields
$\sum_{k=0}^{n-1} \int_S (\int_A \widehat{Q}^k(s, a)(\pi^k - \pi^*)(da \mid s) + \tau
(\mathrm{H}(\pi^*(\cdot \mid s)) - \mathrm{H}(\pi^k(\cdot \mid s)))) d_\rho^{\pi^*}(ds) \le
\lambda^{-1} \int_S \mathrm{KL}(\pi^* \mid \pi^0)(s) d_\rho^{\pi^*}(ds) +
\frac{n\lambda}{2}(\widehat{Q}_{\max} + \tau C_{\log})^2$. -/
theorem mirror_regret_sum {S : Type*} [MeasurableSpace S] {M : ℕ}
    (mdp : EntropyRegMDP S M) (ρ : Measure S) [IsProbabilityMeasure ρ]
    {lam QMax : ℝ} (hlam : 0 < lam) (hτlam : mdp.tau * lam ≤ 1) (hQMax : 0 ≤ QMax)
    (QHat : ℕ → BoundedBorelMap (S × ActionSpace M) ℝ) (hQ : ∀ k, ‖QHat k‖ ≤ QMax) (n : ℕ) :
    ∑ k ∈ Finset.range n,
      ∫ s, ((∫ a, QHat k (s, a) ∂(mirrorTarget mdp lam QHat k s)) -
        (∫ a, QHat k (s, a) ∂(optPolicy mdp s)) +
        mdp.tau * (actionEntropy (optPolicy mdp s) -
          actionEntropy (mirrorTarget mdp lam QHat k s)))
        ∂(occMeasure mdp (optPolicy mdp) ρ) ≤
      lam⁻¹ * ∫ s, (klDiv (optPolicy mdp s) (mirrorTarget mdp lam QHat 0 s)).toReal
        ∂(occMeasure mdp (optPolicy mdp) ρ) +
        (n : ℝ) * lam / 2 * (QMax + mdp.tau * (2 * QMax / mdp.tau)) ^ 2 := by
  let μ := occMeasure mdp (optPolicy mdp) ρ
  let _ : IsProbabilityMeasure μ := show IsProbabilityMeasure (occMeasure mdp (optPolicy mdp) ρ)
    from inferInstance
  have hkl_int : ∀ k : ℕ,
      Integrable (fun s ↦ (klDiv (optPolicy mdp s) (mirrorTarget mdp lam QHat k s)).toReal) μ := by
    intro k
    have hm : Measurable fun s : S ↦
        (klDiv (optPolicy mdp s) (mirrorTarget mdp lam QHat k s)).toReal :=
      (Kernel.measurable_klDiv (optPolicy mdp) (mirrorTarget mdp lam QHat k)).ennreal_toReal
    set B := (‖optQValue mdp‖ + ‖optBellmanValue mdp‖) / mdp.tau + 2 * QMax / mdp.tau
    refine Integrable.of_bound hm.aestronglyMeasurable B (Eventually.of_forall fun s ↦ ?_)
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    have hmStar := hasBoundedLogDensity_optPolicy mdp s
    have hmT := hasBoundedLogDensity_mirrorTarget mdp lam QHat k s
    let _ := hmStar.isProbabilityMeasure
    let _ := hmT.isProbabilityMeasure
    rw [toReal_klDiv_of_measure_eq (hmStar.ac_of hmT) (by rw [measure_univ, measure_univ])]
    have hchain := TauCeti.llr_add_llr (hmStar.ac_of hmT) hmStar.ac_lebesgue
    have hsub : llr (optPolicy mdp s) (mirrorTarget mdp lam QHat k s) =ᵐ[optPolicy mdp s]
        fun a ↦ llr (optPolicy mdp s) (actionLebesgue M) a -
          llr (mirrorTarget mdp lam QHat k s) (actionLebesgue M) a :=
      Filter.Eventually.mono hchain fun a ha ↦ by
        simp only [Pi.add_apply] at ha
        linarith
    calc ∫ a, llr (optPolicy mdp s) (mirrorTarget mdp lam QHat k s) a ∂(optPolicy mdp s)
        ≤ ∫ _, B ∂(optPolicy mdp s) := by
          refine integral_mono_ae (hmStar.integrable_llr hmT) (integrable_const B) ?_
          filter_upwards [hsub, hmStar.ac_lebesgue.ae_le (llr_optPolicy_ae_eq mdp s),
            hmStar.ac_lebesgue.ae_le
              (abs_llr_mirrorTarget_le mdp hlam hτlam hQMax QHat hQ k s)] with a ha1 ha2 ha3
          rw [ha1, ha2]
          have hq : |-(optQValue mdp (s, a) - optBellmanValue mdp s) / mdp.tau| ≤
              (‖optQValue mdp‖ + ‖optBellmanValue mdp‖) / mdp.tau := by
            rw [abs_div, abs_neg, abs_of_pos mdp.tau_pos]
            refine div_le_div_of_nonneg_right ?_ mdp.tau_pos.le
            exact (abs_sub _ _).trans (add_le_add ((optQValue mdp).norm_coe_le_norm (s, a))
              ((optBellmanValue mdp).norm_coe_le_norm s))
          linarith [(abs_le.mp hq).2, (abs_le.mp ha3).1]
      _ = B := by rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hreg_int : ∀ k : ℕ, Integrable (fun s ↦
      (∫ a, QHat k (s, a) ∂(mirrorTarget mdp lam QHat k s)) -
        (∫ a, QHat k (s, a) ∂(optPolicy mdp s)) +
        mdp.tau * (actionEntropy (optPolicy mdp s) -
          actionEntropy (mirrorTarget mdp lam QHat k s))) μ := by
    intro k
    have hi1 : Integrable (fun s ↦ ∫ a, QHat k (s, a) ∂(mirrorTarget mdp lam QHat k s)) μ :=
      Integrable.of_bound
        ((QHat k).measurable.stronglyMeasurable.integral_kernel_prod_right').aestronglyMeasurable
        ‖QHat k‖ (Eventually.of_forall fun s ↦ by
          let _ : IsProbabilityMeasure (mirrorTarget mdp lam QHat k s) := inferInstance
          have hle := norm_integral_le_of_norm_le_const
            (μ := mirrorTarget mdp lam QHat k s) (C := ‖QHat k‖)
            (Eventually.of_forall fun a ↦ (QHat k).norm_coe_le_norm (s, a))
          rwa [probReal_univ, mul_one] at hle)
    have hi2 : Integrable (fun s ↦ ∫ a, QHat k (s, a) ∂(optPolicy mdp s)) μ :=
      Integrable.of_bound
        ((QHat k).measurable.stronglyMeasurable.integral_kernel_prod_right').aestronglyMeasurable
        ‖QHat k‖ (Eventually.of_forall fun s ↦ by
          let _ : IsProbabilityMeasure (optPolicy mdp s) := inferInstance
          have hle := norm_integral_le_of_norm_le_const (μ := optPolicy mdp s) (C := ‖QHat k‖)
            (Eventually.of_forall fun a ↦ (QHat k).norm_coe_le_norm (s, a))
          rwa [probReal_univ, mul_one] at hle)
    have hi3 : Integrable (fun s ↦ actionEntropy (optPolicy mdp s)) μ :=
      (actionEntropyBorelMap (optPolicy mdp) (hasBoundedActionEntropy_optPolicy mdp)).integrable μ
        |>.congr (Eventually.of_forall fun s ↦ actionEntropyBorelMap_apply _ _ s)
    have hi4 : Integrable (fun s ↦ actionEntropy (mirrorTarget mdp lam QHat k s)) μ := by
      have hm : Measurable fun s : S ↦ actionEntropy (mirrorTarget mdp lam QHat k s) := by
        simp_rw [actionEntropy_def]
        exact (Kernel.measurable_klDiv (mirrorTarget mdp lam QHat k)
          (Kernel.const S (actionLebesgue M))).ennreal_toReal.neg
      refine Integrable.of_bound hm.aestronglyMeasurable (2 * QMax / mdp.tau)
        (Eventually.of_forall fun s ↦ ?_)
      have hmT := hasBoundedLogDensity_mirrorTarget mdp lam QHat k s
      let _ := hmT.isProbabilityMeasure
      rw [Real.norm_eq_abs, actionEntropy_eq_neg_integral_llr _ hmT.ac_lebesgue, abs_neg]
      have hle := norm_integral_le_of_norm_le_const (μ := mirrorTarget mdp lam QHat k s)
        (C := 2 * QMax / mdp.tau) (hmT.ac_lebesgue.ae_le (by
          filter_upwards [abs_llr_mirrorTarget_le mdp hlam hτlam hQMax QHat hQ k s] with a ha
          rwa [Real.norm_eq_abs]))
      simpa [probReal_univ, mul_one, Real.norm_eq_abs] using hle
    exact (hi1.sub hi2).add ((hi3.sub hi4).const_mul mdp.tau)
  set C := (QMax + mdp.tau * (2 * QMax / mdp.tau)) ^ 2
  have hstep : ∀ k : ℕ,
      ∫ s, ((∫ a, QHat k (s, a) ∂(mirrorTarget mdp lam QHat k s)) -
          (∫ a, QHat k (s, a) ∂(optPolicy mdp s)) +
          mdp.tau * (actionEntropy (optPolicy mdp s) -
            actionEntropy (mirrorTarget mdp lam QHat k s))) ∂μ ≤
        lam⁻¹ * ((∫ s, (klDiv (optPolicy mdp s) (mirrorTarget mdp lam QHat k s)).toReal ∂μ) -
          (∫ s, (klDiv (optPolicy mdp s) (mirrorTarget mdp lam QHat (k + 1) s)).toReal ∂μ)) +
          (lam / 2) * C := by
    intro k
    have hrhs_int : Integrable (fun s ↦
        lam⁻¹ * ((klDiv (optPolicy mdp s) (mirrorTarget mdp lam QHat k s)).toReal -
          (klDiv (optPolicy mdp s) (mirrorTarget mdp lam QHat (k + 1) s)).toReal) +
          (lam / 2) * C) μ :=
      (((hkl_int k).sub (hkl_int (k + 1))).const_mul lam⁻¹).add (integrable_const _)
    calc ∫ s, ((∫ a, QHat k (s, a) ∂(mirrorTarget mdp lam QHat k s)) -
            (∫ a, QHat k (s, a) ∂(optPolicy mdp s)) +
            mdp.tau * (actionEntropy (optPolicy mdp s) -
              actionEntropy (mirrorTarget mdp lam QHat k s))) ∂μ
        ≤ ∫ s, (lam⁻¹ * ((klDiv (optPolicy mdp s) (mirrorTarget mdp lam QHat k s)).toReal -
            (klDiv (optPolicy mdp s) (mirrorTarget mdp lam QHat (k + 1) s)).toReal) +
            (lam / 2) * C) ∂μ :=
          integral_mono (hreg_int k) hrhs_int fun s ↦
            mirror_regret_statewise mdp hlam hτlam hQMax QHat hQ k s
      _ = lam⁻¹ * ((∫ s, (klDiv (optPolicy mdp s) (mirrorTarget mdp lam QHat k s)).toReal ∂μ) -
            (∫ s, (klDiv (optPolicy mdp s) (mirrorTarget mdp lam QHat (k + 1) s)).toReal ∂μ)) +
            (lam / 2) * C := by
          rw [integral_add
              (f := fun s ↦ lam⁻¹ * ((klDiv (optPolicy mdp s)
                (mirrorTarget mdp lam QHat k s)).toReal -
                (klDiv (optPolicy mdp s) (mirrorTarget mdp lam QHat (k + 1) s)).toReal))
              (g := fun _ ↦ (lam / 2) * C)
              (((hkl_int k).sub (hkl_int (k + 1))).const_mul lam⁻¹) (integrable_const _),
            integral_const_mul,
            integral_sub (f := fun s ↦ (klDiv (optPolicy mdp s)
              (mirrorTarget mdp lam QHat k s)).toReal)
              (g := fun s ↦ (klDiv (optPolicy mdp s)
                (mirrorTarget mdp lam QHat (k + 1) s)).toReal)
              (hkl_int k) (hkl_int (k + 1)),
            integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hsum_le : (∑ k ∈ Finset.range n,
      ∫ s, ((∫ a, QHat k (s, a) ∂(mirrorTarget mdp lam QHat k s)) -
          (∫ a, QHat k (s, a) ∂(optPolicy mdp s)) +
          mdp.tau * (actionEntropy (optPolicy mdp s) -
            actionEntropy (mirrorTarget mdp lam QHat k s))) ∂μ) ≤
      lam⁻¹ * ((∫ s, (klDiv (optPolicy mdp s) (mirrorTarget mdp lam QHat 0 s)).toReal ∂μ) -
        (∫ s, (klDiv (optPolicy mdp s) (mirrorTarget mdp lam QHat n s)).toReal ∂μ)) +
        (n : ℝ) * ((lam / 2) * C) := by
    calc (∑ k ∈ Finset.range n, _)
        ≤ ∑ k ∈ Finset.range n,
            (lam⁻¹ * ((∫ s, (klDiv (optPolicy mdp s) (mirrorTarget mdp lam QHat k s)).toReal ∂μ) -
              (∫ s, (klDiv (optPolicy mdp s) (mirrorTarget mdp lam QHat (k + 1) s)).toReal ∂μ)) +
              (lam / 2) * C) := Finset.sum_le_sum fun k _ ↦ hstep k
      _ = _ := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum,
            Finset.sum_range_sub' (fun k ↦ ∫ s, (klDiv (optPolicy mdp s)
              (mirrorTarget mdp lam QHat k s)).toReal ∂μ) n,
            Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hkl_nn : 0 ≤ ∫ s, (klDiv (optPolicy mdp s) (mirrorTarget mdp lam QHat n s)).toReal ∂μ :=
    integral_nonneg fun _ ↦ ENNReal.toReal_nonneg
  have hdrop : lam⁻¹ * ((∫ s, (klDiv (optPolicy mdp s) (mirrorTarget mdp lam QHat 0 s)).toReal ∂μ) -
        (∫ s, (klDiv (optPolicy mdp s) (mirrorTarget mdp lam QHat n s)).toReal ∂μ)) +
      (n : ℝ) * ((lam / 2) * C) ≤
      lam⁻¹ * (∫ s, (klDiv (optPolicy mdp s) (mirrorTarget mdp lam QHat 0 s)).toReal ∂μ) +
        (n : ℝ) * lam / 2 * C := by
    have hinv : 0 ≤ lam⁻¹ := inv_nonneg.mpr hlam.le
    nlinarith
  exact hsum_le.trans hdrop

end Papers.arxiv_2609_35466
