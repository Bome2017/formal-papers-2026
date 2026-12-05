module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhaoyang Chu, Hongwei Liu, Yakui Huang,
   "Parameter-Free Adaptive Extragradient Methods for Generalized-Smooth Variational
   Inequalities", arXiv:2610.14839 (v1), https://arxiv.org/abs/2610.14839. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2610_14839.AEGVRDescent

import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.Integration
import Mathlib.Topology.Bases

/-!
# Almost-Sure Convergence and Stability of AEG-VR

Formalization of Theorem 4.1 and Lemma 4.4 for Algorithm 4 (AEG-VR) from Chu–Liu–Huang,
*"Parameter-Free Adaptive Extragradient Methods for Generalized-Smooth Variational
Inequalities"* (`arXiv:2610.14839v1`; see `AEGVRDescent.lean` for Lemmas 4.1–4.3
and `AEGVRRates.lean` for the expected-rate theorems of Section 4.2):

1. **Almost-sure Lyapunov and residual convergence (`th41_i_lyapunov`, `th41_i_summable`)**:
   almost-sure convergence and boundedness of the stochastic Lyapunov sequence `aegvrPhi` and
   summability of the residual distance and iterate-difference terms.
2. **Positive stepsize lower bound (`aegvrH1`, `aegvrLambdaUnder`, `th41_ii_lower_bound`)**:
   almost-sure positive pathwise lower bound `0 < aegvrLambdaUnder ω ≤ λ_k(ω)` for all `k ≥ 0`.
3. **Almost-sure iterate convergence (`th41_iii_convergence`)**: almost-sure convergence of both
   `{t^k}` and `{s^k}` to a common `viSolSet`-valued random variable.
4. **Eventual stability (`aegvrStabilityIndex`, `aegvrStabilityIndex_measurable`,
   `lem_vr_eventual_stability`)**: measurable stability index `K` beyond which the safeguard is
   inactive and the stepsize-ratio coefficient is bounded below by `(1 - 2β) / 2`, together with
   almost-sure boundedness of `dist(t^{k+1/2}, U^*)`.

## Main declarations

- `Papers.arxiv_2610_14839.th41_i_lyapunov`, `Papers.arxiv_2610_14839.th41_i_summable`.
- `Papers.arxiv_2610_14839.aegvrH1`, `Papers.arxiv_2610_14839.aegvrLambdaUnder`,
  `Papers.arxiv_2610_14839.th41_ii_lower_bound`.
- `Papers.arxiv_2610_14839.th41_iii_convergence`.
- `Papers.arxiv_2610_14839.aegvrStabilityIndex`,
  `Papers.arxiv_2610_14839.aegvrStabilityIndex_measurable`,
  `Papers.arxiv_2610_14839.lem_vr_eventual_stability`.

## Source correspondence

Anchored to `AEG-20261004-article.tex` (`arXiv:2610.14839v1`),
Section 4.2:
- Theorem 4.1 (`\label{th41}`, `\eqref{eq:vr-lambda-lower}`–`\eqref{eq:vr-as-convergence}`):
  `th41_i_lyapunov`, `th41_i_summable`, `aegvrH1`, `aegvrLambdaUnder`, `th41_ii_lower_bound`,
  `th41_iii_convergence`.
- Lemma 4.4 (`\label{lem:vr-eventual-stability}`, `\eqref{eq:vr-eventual-stability}`–
  `\eqref{eq:vr-prediction-distance-bound}`): `aegvrStabilityIndex`,
  `aegvrStabilityIndex_measurable`, `lem_vr_eventual_stability`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2610_14839

section Theorem41

private lemma measurable_norm_sub_sq {m : ℕ} {Ω : Type*} (m₀ : MeasurableSpace Ω)
    {X Y : Ω → EuclideanSpace ℝ (Fin m)}
    (hX : Measurable[m₀] X) (hY : Measurable[m₀] Y) :
    Measurable[m₀] (fun ω ↦ ‖X ω - Y ω‖ ^ 2) :=
  Measurable.pow_const (Measurable.norm (Measurable.sub hX hY)) 2

private lemma th41_i_aux {m N : ℕ} [NeZero N] {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Set (EuclideanSpace ℝ (Fin m))} (hU : IsVIDomain U)
    {F_comp : Fin N → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {L₀ L₁ : Fin N → ℝ} {α : ℝ} (hL₀ : ∀ i, 0 ≤ L₀ i) (hL₁ : ∀ i, 0 ≤ L₁ i)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hF : IsFiniteSumAlphaSmooth U F_comp L₀ L₁ α)
    {p μ : ℝ} (hμ : 0 < μ) (hsol : IsQuasiSharpVI U (finiteSumOperator F_comp) p μ)
    {t₀ : EuclideanSpace ℝ (Fin m)} (ht₀ : t₀ ∈ U)
    {lam₀ β P₁ w : ℝ} (hlam₀ : 0 < lam₀) (hβ0 : 0 < β) (hβ1 : β < 1 / 2)
    (hP₁0 : 0 < P₁) (hP₁1 : P₁ < 1)
    (hw_cond : ((1 + β) / (1 - β - β ^ 2)) * Real.sqrt (aegvrLambdaBar lam₀) < w)
    (ξ : ℕ → Ω → Fin N) (ζ : ℕ → Ω → Bool)
    (hξ : ∀ j, Measurable (ξ j)) (hζ : ∀ j, Measurable (ζ j))
    (hξ_indep : ∀ k,
      Indep (MeasurableSpace.comap (ξ k) inferInstance) (aegvrFiltration ξ ζ hξ hζ k) P)
    (hξ_unif : ∀ k (i : Fin N), P {ω | ξ k ω = i} = (N : ℝ≥0∞)⁻¹)
    (hζ_indep : ∀ k,
      Indep (MeasurableSpace.comap (ζ k) inferInstance) (aegvrSigmaG ξ ζ hξ hζ k) P)
    (hζ_bern : ∀ k, P {ω | ζ k ω = true} = ENNReal.ofReal P₁)
    (t_star : EuclideanSpace ℝ (Fin m))
    (ht_star : t_star ∈ viSolSet U (finiteSumOperator F_comp)) :
    (∀ᵐ ω ∂P, ∃ phi_lim ≥ 0, Tendsto
      (fun k ↦ aegvrPhi U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β P₁ w ξ ζ t_star k ω)
      atTop (𝓝 phi_lim)) ∧
    (∀ᵐ ω ∂P, Summable (fun k ↦
      2 * μ * aegvrStep U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k ω *
        Metric.infDist
          (aegvrTHalf U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k ω)
          (viSolSet U (finiteSumOperator F_comp)) ^ p +
      (1 - 2 * β) *
        ‖aegvrS U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k ω -
          aegvrTHalf U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k ω‖ ^ 2 +
      β *
        ‖aegvrT U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k ω -
          aegvrTHalf U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k ω‖ ^ 2)) := by
  have hFc : ∀ i, ContinuousOn (F_comp i) U := fun i ↦ (hF i).1
  have hw0 : 0 ≤ w := (w_pos_of_cond hlam₀ hβ0 hβ1 hw_cond).le
  have hβ_lt1 : β < 1 := by linarith
  have h1mβ : 0 < 1 - β := by linarith
  have h1m2β : 0 < 1 - 2 * β := by linarith
  have h1mP1 : 0 < 1 - P₁ := by linarith
  let t := aegvrT U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ
  let s := aegvrS U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ
  let lam := aegvrStep U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ
  let tH := aegvrTHalf U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ
  let ℱ := aegvrFiltration ξ ζ hξ hζ
  let phi := aegvrPhi U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β P₁ w ξ ζ t_star
  let z : ℕ → Ω → ℝ := fun k ω ↦
    2 * μ * lam k ω * Metric.infDist (tH k ω) (viSolSet U (finiteSumOperator F_comp)) ^ p +
      (1 - 2 * β) * ‖s k ω - tH k ω‖ ^ 2 + β * ‖t k ω - tH k ω‖ ^ 2
  let indA : ℕ → Ω → ℝ := fun k ↦
    (aegvrEventA U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k).indicator
      (fun _ ↦ (1 : ℝ))
  let dlam : ℕ → Ω → ℝ := fun k ω ↦ max (lam k ω - lam (k + 1) ω) 0
  let C_hat : ℝ := (1 + β) * aegvrR lam₀ β w +
    Real.sqrt (β * aegvrMBar L₀ L₁ α lam₀ β w * aegvrLambdaBar lam₀ / 2)
  let a : ℕ → Ω → ℝ := fun k ω ↦ (1 - P₁) * P[indA k | ℱ k] ω
  let b : ℕ → Ω → ℝ := fun k ω ↦
    aegvrMBar L₀ L₁ α lam₀ β w * P[dlam k | ℱ k] ω +
      2 * (1 - β) * (1 / P₁ - 1) * C_hat ^ 2 * P[indA k | ℱ k] ω
  have hphi_meas : ∀ k, Measurable[ℱ k] (phi k) := fun k ↦ by
    have ht := aegvrT_measurable U hU.nonempty hU.isClosed hU.convex F_comp hFc ht₀ lam₀ β w ξ ζ
      hξ hζ k
    have hs := aegvrS_measurable U hU.nonempty hU.isClosed hU.convex F_comp hFc ht₀ lam₀ β w ξ ζ
      hξ hζ k
    exact ((measurable_norm_sub_sq (ℱ k) ht measurable_const).const_mul β).add
      ((measurable_norm_sub_sq (ℱ k) hs measurable_const).const_mul ((1 - β) / P₁))
  have hphi_adp : StronglyAdapted ℱ phi := fun k ↦ (hphi_meas k).stronglyMeasurable
  have hz_adp : StronglyAdapted ℱ z := fun k ↦ by
    have ht := aegvrT_measurable U hU.nonempty hU.isClosed hU.convex F_comp hFc ht₀ lam₀ β w ξ ζ
      hξ hζ k
    have hs := aegvrS_measurable U hU.nonempty hU.isClosed hU.convex F_comp hFc ht₀ lam₀ β w ξ ζ
      hξ hζ k
    have hlam := aegvrStep_measurable U hU.nonempty hU.isClosed hU.convex F_comp hFc ht₀ lam₀ β w
      ξ ζ hξ hζ k
    have htHalf := aegvrTHalf_measurable U hU.nonempty hU.isClosed hU.convex F_comp hFc ht₀ lam₀ β
      w ξ ζ hξ hζ k
    have hdist : Measurable[ℱ k] (fun ω ↦
        Metric.infDist (tH k ω) (viSolSet U (finiteSumOperator F_comp))) :=
      (Metric.continuous_infDist_pt _).measurable.comp htHalf
    exact (((hlam.const_mul (2 * μ)).mul (hdist.pow_const p)).add
      ((measurable_norm_sub_sq (ℱ k) hs htHalf).const_mul (1 - 2 * β))).add
      ((measurable_norm_sub_sq (ℱ k) ht htHalf).const_mul β) |>.stronglyMeasurable
  have ha_adp : StronglyAdapted ℱ a := fun k ↦ stronglyMeasurable_condExp.const_mul (1 - P₁)
  have hb_adp : StronglyAdapted ℱ b := fun k ↦
    (stronglyMeasurable_condExp.const_mul (aegvrMBar L₀ L₁ α lam₀ β w)).add
      (stronglyMeasurable_condExp.const_mul (2 * (1 - β) * (1 / P₁ - 1) * C_hat ^ 2))
  have hphi_int : ∀ k, Integrable (phi k) P := fun k ↦ by
    obtain ⟨hb_t, hb_s, _, _, _⟩ :=
      exists_bound_aegvr_all U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k
    have ht := (aegvrT_measurable U hU.nonempty hU.isClosed hU.convex F_comp hFc ht₀ lam₀ β w ξ ζ
      hξ hζ k).mono (ℱ.le k) le_rfl
    have hs := (aegvrS_measurable U hU.nonempty hU.isClosed hU.convex F_comp hFc ht₀ lam₀ β w ξ ζ
      hξ hζ k).mono (ℱ.le k) le_rfl
    exact ((integrable_norm_sub_sq ht measurable_const hb_t ⟨_, fun _ ↦ le_rfl⟩).smul β).add
      ((integrable_norm_sub_sq hs measurable_const hb_s ⟨_, fun _ ↦ le_rfl⟩).smul ((1 - β) / P₁))
  have hphi_nonneg : ∀ k, 0 ≤ᵐ[P] phi k := fun k ↦ ae_of_all P fun ω ↦ by
    change 0 ≤ β * ‖t k ω - t_star‖ ^ 2 + ((1 - β) / P₁) * ‖s k ω - t_star‖ ^ 2
    positivity
  have hz_nonneg : ∀ k, 0 ≤ᵐ[P] z k := fun k ↦ ae_of_all P fun ω ↦ by
    have hlam_pos := (aegvrStep_pos_and_le U hU.nonempty hU.isClosed hU.convex F_comp t₀ hlam₀ hβ0
      w ξ ζ k ω).1
    have h1 : 0 ≤ 2 * μ * lam k ω *
        Metric.infDist (tH k ω) (viSolSet U (finiteSumOperator F_comp)) ^ p :=
      mul_nonneg (mul_nonneg (mul_nonneg two_pos.le hμ.le) hlam_pos.le)
        (Real.rpow_nonneg Metric.infDist_nonneg p)
    have h2 : 0 ≤ (1 - 2 * β) * ‖s k ω - tH k ω‖ ^ 2 := by positivity
    have h3 : 0 ≤ β * ‖t k ω - tH k ω‖ ^ 2 := by positivity
    exact add_nonneg (add_nonneg h1 h2) h3
  have hindA_int : ∀ k, Integrable (indA k) P := fun k ↦
    (integrable_const (1 : ℝ)).indicator (aegvrSigmaG_le ξ ζ hξ hζ k _
      (measurableSet_aegvrEventA_sigmaG U hU.nonempty hU.isClosed hU.convex F_comp hFc ht₀ lam₀ β
        w ξ ζ hξ hζ k))
  have hdlam_int : ∀ k, Integrable (dlam k) P := fun k ↦ by
    have hlam := (aegvrStep_measurable U hU.nonempty hU.isClosed hU.convex F_comp hFc ht₀ lam₀ β w
      ξ ζ hξ hζ k).mono (ℱ.le k) le_rfl
    have hlam1 := (aegvrStep_measurable U hU.nonempty hU.isClosed hU.convex F_comp hFc ht₀ lam₀ β w
      ξ ζ hξ hζ (k + 1)).mono (ℱ.le (k + 1)) le_rfl
    refine Integrable.of_bound ((hlam.sub hlam1).max measurable_const).aestronglyMeasurable
      (aegvrLambdaBar lam₀) (ae_of_all P fun ω ↦ ?_)
    have h1 := (aegvrStep_pos_and_le U hU.nonempty hU.isClosed hU.convex F_comp t₀ hlam₀ hβ0 w ξ ζ
      (k + 1) ω).1
    have h2 := aegvrStep_le_lambdaBar U hU.nonempty hU.isClosed hU.convex F_comp t₀ hlam₀ hβ0 w ξ ζ
      k ω
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    exact max_le (by linarith) (aegvrLambdaBar_pos hlam₀).le
  have hindA_cond_nn : ∀ k, 0 ≤ᵐ[P] P[indA k | ℱ k] := fun k ↦
    condExp_nonneg (ae_of_all P fun ω ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) ω)
  have hdlam_cond_nn : ∀ k, 0 ≤ᵐ[P] P[dlam k | ℱ k] := fun k ↦
    condExp_nonneg (ae_of_all P fun ω ↦ le_max_right _ _)
  have ha_nonneg : ∀ k, 0 ≤ᵐ[P] a k := fun k ↦
    (hindA_cond_nn k).mono fun ω hω ↦ mul_nonneg h1mP1.le hω
  have hb_nonneg : ∀ k, 0 ≤ᵐ[P] b k := fun k ↦ by
    filter_upwards [hdlam_cond_nn k, hindA_cond_nn k] with ω h1 h2
    have hM0 := aegvrMBar_nonneg L₀ L₁ α lam₀ hβ0 w
    have hP1_inv : 0 < 1 / P₁ - 1 := sub_pos.mpr (one_lt_one_div hP₁0 hP₁1)
    have hC0 : 0 ≤ 2 * (1 - β) * (1 / P₁ - 1) * C_hat ^ 2 := by positivity
    exact add_nonneg (mul_nonneg hM0 h1) (mul_nonneg hC0 h2)
  have hcond_rec : ∀ k ≥ 1,
      P[phi (k + 1) | ℱ k] ≤ᵐ[P] fun ω ↦ (1 + a k ω) * phi k ω - z k ω + b k ω := by
    intro k hk
    have h𝒢_le := aegvrSigmaG_le ξ ζ hξ hζ k
    have hℱ𝒢 := aegvrFiltration_le_sigmaG ξ ζ hξ hζ k
    have hA_meas := measurableSet_aegvrEventA_sigmaG U hU.nonempty hU.isClosed hU.convex F_comp hFc
      ht₀ lam₀ β w ξ ζ hξ hζ k
    have ht1_meas := aegvrT_succ_measurable U hU.nonempty hU.isClosed hU.convex F_comp hFc ht₀ lam₀
      β w ξ ζ hξ hζ k
    have hs_meas := (aegvrS_measurable U hU.nonempty hU.isClosed hU.convex F_comp hFc ht₀ lam₀ β w
      ξ ζ hξ hζ k).mono hℱ𝒢 le_rfl
    obtain ⟨_, hb_s, _, _, _⟩ :=
      exists_bound_aegvr_all U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k
    have hb_t1 :=
      (exists_bound_aegvr_all U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ (k + 1)).1
    let nt1 : Ω → ℝ := fun ω ↦ ‖t (k + 1) ω - t_star‖ ^ 2
    let nsk : Ω → ℝ := fun ω ↦ ‖s k ω - t_star‖ ^ 2
    let ns1 : Ω → ℝ := fun ω ↦ ‖s (k + 1) ω - t_star‖ ^ 2
    have hnt1_meas : StronglyMeasurable[aegvrSigmaG ξ ζ hξ hζ k] nt1 :=
      (measurable_norm_sub_sq
        (aegvrSigmaG ξ ζ hξ hζ k) ht1_meas measurable_const).stronglyMeasurable
    have hnt1_int : Integrable nt1 P :=
      integrable_norm_sub_sq (ht1_meas.mono h𝒢_le le_rfl) measurable_const hb_t1
        ⟨_, fun _ ↦ le_rfl⟩
    have hnsk_int : Integrable nsk P :=
      integrable_norm_sub_sq (hs_meas.mono h𝒢_le le_rfl) measurable_const hb_s
        ⟨_, fun _ ↦ le_rfl⟩
    have hns1_int : Integrable ns1 P := by
      have hs1 := (aegvrS_measurable U hU.nonempty hU.isClosed hU.convex F_comp hFc ht₀ lam₀ β w ξ ζ
        hξ hζ (k + 1)).mono (ℱ.le (k + 1)) le_rfl
      have hb_s1 :=
        (exists_bound_aegvr_all U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ
          (k + 1)).2.1
      exact integrable_norm_sub_sq hs1 measurable_const hb_s1 ⟨_, fun _ ↦ le_rfl⟩
    have hsnap := condExp_snapshot_sq_diff U hU.nonempty hU.isClosed hU.convex F_comp hFc ht₀ lam₀
      β P₁ w hP₁0.le ξ ζ hξ hζ hζ_indep hζ_bern t_star k
    have hphi_eq : phi (k + 1) = β • nt1 + ((1 - β) / P₁) • ns1 := by ext ω; rfl
    have hcond_phi_G : P[phi (k + 1) | aegvrSigmaG ξ ζ hξ hζ k] =ᵐ[P]
        β • nt1 + ((1 - β) / P₁) • P[ns1 | aegvrSigmaG ξ ζ hξ hζ k] := by
      rw [hphi_eq]
      have ha := condExp_add (hnt1_int.smul β) (hns1_int.smul ((1 - β) / P₁))
        (aegvrSigmaG ξ ζ hξ hζ k)
      have hs1 : P[β • nt1 | aegvrSigmaG ξ ζ hξ hζ k] =ᵐ[P]
          β • P[nt1 | aegvrSigmaG ξ ζ hξ hζ k] := condExp_smul _ _ _
      have hs2 : P[((1 - β) / P₁) • ns1 | aegvrSigmaG ξ ζ hξ hζ k] =ᵐ[P]
          ((1 - β) / P₁) • P[ns1 | aegvrSigmaG ξ ζ hξ hζ k] := condExp_smul _ _ _
      have hsm : P[nt1 | aegvrSigmaG ξ ζ hξ hζ k] = nt1 :=
        condExp_of_stronglyMeasurable h𝒢_le hnt1_meas hnt1_int
      filter_upwards [ha, hs1, hs2] with ω h1 h2 h3
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 h3 ⊢
      rw [h1, h2, h3, hsm]
    let g_G : Ω → ℝ :=
      (nt1 + ((1 - β) * (1 / P₁ - 1)) • nsk) + (1 - P₁) • (indA k * phi k) +
        (2 * (1 - β) * (1 / P₁ - 1) * C_hat ^ 2) • indA k
    have hind_phi_int : Integrable (indA k * phi k) P := by
      have hb : ∀ᵐ ω ∂P, ‖indA k ω‖ ≤ (1 : ℝ) := ae_of_all P fun ω ↦ by
        by_cases hω : ω ∈ aegvrEventA U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k
        · simp [indA, hω]
        · simp [indA, hω]
      exact (hphi_int k).bdd_mul
        ((stronglyMeasurable_const.indicator hA_meas).mono h𝒢_le).aestronglyMeasurable hb
    have hg_G_int : Integrable g_G P :=
      (((hnt1_int.add (hnsk_int.smul ((1 - β) * (1 / P₁ - 1)))).add
        (hind_phi_int.smul (1 - P₁))).add
        ((hindA_int k).smul (2 * (1 - β) * (1 / P₁ - 1) * C_hat ^ 2)))
    have hphi_G_le : P[phi (k + 1) | aegvrSigmaG ξ ζ hξ hζ k] ≤ᵐ[P] g_G := by
      filter_upwards [hcond_phi_G, hsnap] with ω h1 h2
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2
      rw [h1, h2]
      set A_k := aegvrEventA U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k
      have hcompl : A_kᶜ.indicator (fun _ ↦ (1 : ℝ)) ω = 1 - indA k ω := by
        by_cases hω : ω ∈ A_k
        · simp [A_k, indA, hω]
        · simp [A_k, indA, hω]
      have hident : β * nt1 ω + ((1 - β) / P₁) *
          (indA k ω * nt1 ω + A_kᶜ.indicator (fun _ ↦ (1 : ℝ)) ω *
            (P₁ * nt1 ω + (1 - P₁) * nsk ω)) =
          nt1 ω + (1 - β) * (1 / P₁ - 1) * nsk ω +
            (1 - β) * (1 / P₁ - 1) * indA k ω * (nt1 ω - nsk ω) := by
        rw [hcompl]
        field_simp [hP₁0.ne']
        ring
      have hdiff_sq : nt1 ω - nsk ω ≤ nsk ω + 2 * ‖t (k + 1) ω - s k ω‖ ^ 2 := by
        set u := s k ω - t_star
        set v := t (k + 1) ω - s k ω
        have huv : nt1 ω = ‖u + v‖ ^ 2 := by
          have hs : t (k + 1) ω - t_star = u + v := by dsimp only [u, v]; abel
          rw [← hs]
        have hcs : 2 * inner ℝ u v ≤ ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
          linarith [real_inner_le_norm u v, two_mul_le_add_sq ‖u‖ ‖v‖]
        rw [huv, norm_add_sq_real]
        change ‖u‖ ^ 2 + 2 * inner ℝ u v + ‖v‖ ^ 2 - ‖u‖ ^ 2 ≤ ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2
        linarith
      have hChat_le : ‖t (k + 1) ω - s k ω‖ ^ 2 ≤ C_hat ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _)
          (aegvr_succ_sub_s_le hU hL₀ hL₁ hα0 hα1 hF ht₀ hlam₀ hβ0 hw0 ξ ζ hk ω) 2
      have hnsk_phi : (1 - β) * (1 / P₁ - 1) * nsk ω ≤ (1 - P₁) * phi k ω := by
        have hphi_ge : ((1 - β) / P₁) * nsk ω ≤ phi k ω := by
          have h0 : 0 ≤ β * ‖t k ω - t_star‖ ^ 2 := by positivity
          change ((1 - β) / P₁) * nsk ω ≤ β * ‖t k ω - t_star‖ ^ 2 + ((1 - β) / P₁) * nsk ω
          linarith
        have hmul := mul_le_mul_of_nonneg_left hphi_ge h1mP1.le
        have heq : (1 - P₁) * (((1 - β) / P₁) * nsk ω) = (1 - β) * (1 / P₁ - 1) * nsk ω := by
          field_simp [hP₁0.ne']
        linarith
      have hP1_inv : 0 < 1 / P₁ - 1 := sub_pos.mpr (one_lt_one_div hP₁0 hP₁1)
      have hind_nn : 0 ≤ (1 - β) * (1 / P₁ - 1) * indA k ω := by
        have h1' : 0 ≤ indA k ω := indicator_nonneg (fun _ _ ↦ zero_le_one) ω
        positivity
      have hextra : (1 - β) * (1 / P₁ - 1) * indA k ω * (nt1 ω - nsk ω) ≤
          (1 - P₁) * (indA k ω * phi k ω) +
            2 * (1 - β) * (1 / P₁ - 1) * C_hat ^ 2 * indA k ω := by
        calc (1 - β) * (1 / P₁ - 1) * indA k ω * (nt1 ω - nsk ω)
            ≤ (1 - β) * (1 / P₁ - 1) * indA k ω * (nsk ω + 2 * C_hat ^ 2) :=
              mul_le_mul_of_nonneg_left (by linarith) hind_nn
          _ = indA k ω * ((1 - β) * (1 / P₁ - 1) * nsk ω) +
                2 * (1 - β) * (1 / P₁ - 1) * C_hat ^ 2 * indA k ω := by ring
          _ ≤ indA k ω * ((1 - P₁) * phi k ω) +
                2 * (1 - β) * (1 / P₁ - 1) * C_hat ^ 2 * indA k ω :=
              add_le_add (mul_le_mul_of_nonneg_left hnsk_phi
                (indicator_nonneg (fun _ _ ↦ zero_le_one) ω)) le_rfl
          _ = (1 - P₁) * (indA k ω * phi k ω) +
                2 * (1 - β) * (1 / P₁ - 1) * C_hat ^ 2 * indA k ω := by ring
      simp only [g_G, Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
      linarith
    have htower : P[P[phi (k + 1) | aegvrSigmaG ξ ζ hξ hζ k] | ℱ k] =ᵐ[P] P[phi (k + 1) | ℱ k] :=
      condExp_condExp_of_le hℱ𝒢 h𝒢_le
    have hmono_F := condExp_mono integrable_condExp hg_G_int hphi_G_le (m := ℱ k)
    have hlin1 := condExp_add
      ((hnt1_int.add (hnsk_int.smul ((1 - β) * (1 / P₁ - 1)))).add (hind_phi_int.smul (1 - P₁)))
      ((hindA_int k).smul (2 * (1 - β) * (1 / P₁ - 1) * C_hat ^ 2)) (ℱ k)
    have hlin2 := condExp_add
      (hnt1_int.add (hnsk_int.smul ((1 - β) * (1 / P₁ - 1)))) (hind_phi_int.smul (1 - P₁)) (ℱ k)
    have hlin3 := condExp_add hnt1_int (hnsk_int.smul ((1 - β) * (1 / P₁ - 1))) (ℱ k)
    have hs1 : P[((1 - β) * (1 / P₁ - 1)) • nsk | ℱ k] =ᵐ[P]
        ((1 - β) * (1 / P₁ - 1)) • P[nsk | ℱ k] := condExp_smul _ _ _
    have hs2 : P[(1 - P₁) • (indA k * phi k) | ℱ k] =ᵐ[P]
        (1 - P₁) • P[indA k * phi k | ℱ k] := condExp_smul _ _ _
    have hs3 : P[(2 * (1 - β) * (1 / P₁ - 1) * C_hat ^ 2) • indA k | ℱ k] =ᵐ[P]
        (2 * (1 - β) * (1 / P₁ - 1) * C_hat ^ 2) • P[indA k | ℱ k] := condExp_smul _ _ _
    have hsm_nsk : P[nsk | ℱ k] = nsk :=
      condExp_of_stronglyMeasurable (ℱ.le k)
        (measurable_norm_sub_sq (ℱ k) (aegvrS_measurable U hU.nonempty hU.isClosed hU.convex
          F_comp hFc ht₀ lam₀ β w ξ ζ hξ hζ k) measurable_const).stronglyMeasurable
        hnsk_int
    have hpull_phi : P[indA k * phi k | ℱ k] =ᵐ[P] P[indA k | ℱ k] * phi k :=
      condExp_mul_of_stronglyMeasurable_right (hphi_meas k).stronglyMeasurable hind_phi_int
        (hindA_int k)
    have hlem42 := lem42 hU hL₀ hL₁ hα0 hα1 hF hsol ht₀ hlam₀ hβ0 hβ_lt1 hw0 ξ ζ hξ hζ
      hξ_indep hξ_unif ht_star hk
    have ht1h_ae : (0 : Ω → ℝ) ≤ᵐ[P] P[fun ω' ↦ ‖t (k + 1) ω' - tH k ω'‖ ^ 2 | ℱ k] :=
      condExp_nonneg (ae_of_all P fun _ ↦ sq_nonneg _)
    filter_upwards [htower, hmono_F, hlin1, hlin2, hlin3, hs1, hs2, hs3, hpull_phi, hlem42,
      ht1h_ae] with ω htw hm ha1 ha2 ha3 h_s1 h_s2 h_s3 hp hl42 ht1h_nn
    simp only [Pi.mul_apply] at hp
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hm ha1 ha2 ha3 h_s1 h_s2 h_s3 hl42 ⊢
    rw [← htw]
    rw [ha1, ha2, ha3, h_s1, h_s2, h_s3, hsm_nsk, hp] at hm
    have hcoeff_s : (1 - β) + (1 - β) * (1 / P₁ - 1) = (1 - β) / P₁ := by
      field_simp [hP₁0.ne']
      ring
    have hcomb : (1 - β) * ‖s k ω - t_star‖ ^ 2 +
        (1 - β) * (1 / P₁ - 1) * ‖s k ω - t_star‖ ^ 2 =
        ((1 - β) / P₁) * ‖s k ω - t_star‖ ^ 2 := by
      rw [← add_mul, hcoeff_s]
    have hphi_def : phi k ω = β * ‖t k ω - t_star‖ ^ 2 + ((1 - β) / P₁) * ‖s k ω - t_star‖ ^ 2 :=
      rfl
    have hdrop : 0 ≤ (1 - β) * P[fun ω' ↦ ‖t (k + 1) ω' - tH k ω'‖ ^ 2 | ℱ k] ω :=
      mul_nonneg h1mβ.le ht1h_nn
    dsimp only [a, b, z, dlam, nsk] at hm ⊢
    change P[nt1 | ℱ k] ω ≤
      β * ‖t k ω - t_star‖ ^ 2 + (1 - β) * ‖s k ω - t_star‖ ^ 2 -
        2 * μ * lam k ω * Metric.infDist (tH k ω) (viSolSet U (finiteSumOperator F_comp)) ^ p -
        (1 - β) * P[fun ω' ↦ ‖t (k + 1) ω' - tH k ω'‖ ^ 2 | ℱ k] ω -
        (1 - 2 * β) * ‖s k ω - tH k ω‖ ^ 2 - β * ‖t k ω - tH k ω‖ ^ 2 +
        aegvrMBar L₀ L₁ α lam₀ β w *
          P[fun ω' ↦ max (lam k ω' - lam (k + 1) ω') 0 | ℱ k] ω at hl42
    linarith
  have hdlam_sum_int : Summable (fun k ↦ ∫ ω, dlam k ω ∂P) :=
    (lem41 hU F_comp hFc ht₀ hlam₀ hβ0 w ξ ζ hξ hζ).2.2
  have hdlam_cond_sum : ∀ᵐ ω ∂P, Summable (fun k ↦ P[dlam k | ℱ k] ω) := by
    refine ae_summable_of_nonneg_of_summable_integral (fun _ ↦ integrable_condExp)
      hdlam_cond_nn ?_
    exact hdlam_sum_int.congr fun k ↦ (integral_condExp (ℱ.le k)).symm
  have hindA_cond_sum : ∀ᵐ ω ∂P, Summable (fun k ↦ P[indA k | ℱ k] ω) := by
    set C_A : ℝ := β * aegvrMBar L₀ L₁ α lam₀ β w / (2 * (w - (1 + β) * aegvrR lam₀ β w) ^ 2)
    have hle_cond : ∀ k ≥ 1, P[indA k | ℱ k] ≤ᵐ[P] fun ω ↦ C_A * P[dlam k | ℱ k] ω := by
      intro k hk
      have hpt : indA k ≤ᵐ[P] C_A • dlam k := ae_of_all P fun ω ↦
        indicator_aegvrEventA_le hU hL₀ hL₁ hα0 hα1 hF ht₀ hlam₀ hβ0 hβ1 hw_cond ξ ζ hk ω
      have hm := condExp_mono (hindA_int k) ((hdlam_int k).smul C_A) hpt (m := ℱ k)
      have hs : P[C_A • dlam k | ℱ k] =ᵐ[P] C_A • P[dlam k | ℱ k] := condExp_smul _ _ _
      filter_upwards [hm, hs] with ω h1 h2
      simpa only [Pi.smul_apply, smul_eq_mul] using h1.trans_eq h2
    filter_upwards [hdlam_cond_sum, ae_all_iff.mpr hindA_cond_nn,
      ae_all_iff.mpr fun k ↦ hle_cond (k + 1) (by omega)] with ω hd_sum hind_nn hle_k
    rw [← summable_nat_add_iff 1]
    exact Summable.of_nonneg_of_le (fun k ↦ hind_nn (k + 1)) (fun k ↦ hle_k k)
      (((summable_nat_add_iff 1).mpr hd_sum).mul_left C_A)
  have ha_sum : ∀ᵐ ω ∂P, Summable (fun k ↦ a k ω) :=
    hindA_cond_sum.mono fun ω hω ↦ hω.mul_left (1 - P₁)
  have hb_sum : ∀ᵐ ω ∂P, Summable (fun k ↦ b k ω) := by
    filter_upwards [hdlam_cond_sum, hindA_cond_sum] with ω h1 h2
    exact (h1.mul_left (aegvrMBar L₀ L₁ α lam₀ β w)).add
      (h2.mul_left (2 * (1 - β) * (1 / P₁ - 1) * C_hat ^ 2))
  exact lem_rs_stochastic_from hphi_adp hz_adp ha_adp hb_adp
    (fun k _ ↦ hphi_int k) (fun k _ ↦ hphi_nonneg k) (fun k _ ↦ hz_nonneg k)
    (fun k _ ↦ ha_nonneg k) (fun k _ ↦ hb_nonneg k) hcond_rec ha_sum hb_sum

/-- **Almost-sure Lyapunov convergence**: for every `t_star ∈ U^*`, the stochastic Lyapunov
sequence `aegvrPhi ... t_star k` converges almost surely to a finite nonnegative limit and is
almost surely bounded above. -/
theorem th41_i_lyapunov {m N : ℕ} [NeZero N] {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Set (EuclideanSpace ℝ (Fin m))} (hU : IsVIDomain U)
    {F_comp : Fin N → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {L₀ L₁ : Fin N → ℝ} {α : ℝ} (hL₀ : ∀ i, 0 ≤ L₀ i) (hL₁ : ∀ i, 0 ≤ L₁ i)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hF : IsFiniteSumAlphaSmooth U F_comp L₀ L₁ α)
    {p μ : ℝ} (hμ : 0 < μ) (hsol : IsQuasiSharpVI U (finiteSumOperator F_comp) p μ)
    {t₀ : EuclideanSpace ℝ (Fin m)} (ht₀ : t₀ ∈ U)
    {lam₀ β P₁ w : ℝ} (hlam₀ : 0 < lam₀) (hβ0 : 0 < β) (hβ1 : β < 1 / 2)
    (hP₁0 : 0 < P₁) (hP₁1 : P₁ < 1)
    (hw_cond : ((1 + β) / (1 - β - β ^ 2)) * Real.sqrt (aegvrLambdaBar lam₀) < w)
    (ξ : ℕ → Ω → Fin N) (ζ : ℕ → Ω → Bool)
    (hξ : ∀ j, Measurable (ξ j)) (hζ : ∀ j, Measurable (ζ j))
    (hξ_indep : ∀ k,
      Indep (MeasurableSpace.comap (ξ k) inferInstance) (aegvrFiltration ξ ζ hξ hζ k) P)
    (hξ_unif : ∀ k (i : Fin N), P {ω | ξ k ω = i} = (N : ℝ≥0∞)⁻¹)
    (hζ_indep : ∀ k,
      Indep (MeasurableSpace.comap (ζ k) inferInstance) (aegvrSigmaG ξ ζ hξ hζ k) P)
    (hζ_bern : ∀ k, P {ω | ζ k ω = true} = ENNReal.ofReal P₁)
    (t_star : EuclideanSpace ℝ (Fin m))
    (ht_star : t_star ∈ viSolSet U (finiteSumOperator F_comp)) :
    ∀ᵐ ω ∂P,
      (∃ phi_lim ≥ 0, Tendsto
        (fun k ↦ aegvrPhi U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β P₁ w ξ ζ t_star k ω)
        atTop (𝓝 phi_lim)) ∧
      BddAbove (Set.range fun k ↦
        aegvrPhi U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β P₁ w ξ ζ t_star k ω) := by
  have hlim := (th41_i_aux hU hL₀ hL₁ hα0 hα1 hF hμ hsol ht₀ hlam₀ hβ0 hβ1 hP₁0 hP₁1 hw_cond
    ξ ζ hξ hζ hξ_indep hξ_unif hζ_indep hζ_bern t_star ht_star).1
  filter_upwards [hlim] with ω ⟨phi_lim, hphi0, htend⟩
  exact ⟨⟨phi_lim, hphi0, htend⟩, htend.bddAbove_range⟩

/-- **Almost-sure residual summability**: almost-sure summability of
`λ_k · dist^p(t^{k+1/2}, U^*)`, `‖s^k - t^{k+1/2}‖^2`, and `‖t^k - t^{k+1/2}‖^2`. -/
theorem th41_i_summable {m N : ℕ} [NeZero N] {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Set (EuclideanSpace ℝ (Fin m))} (hU : IsVIDomain U)
    {F_comp : Fin N → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {L₀ L₁ : Fin N → ℝ} {α : ℝ} (hL₀ : ∀ i, 0 ≤ L₀ i) (hL₁ : ∀ i, 0 ≤ L₁ i)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hF : IsFiniteSumAlphaSmooth U F_comp L₀ L₁ α)
    {p μ : ℝ} (hμ : 0 < μ) (hsol : IsQuasiSharpVI U (finiteSumOperator F_comp) p μ)
    {t₀ : EuclideanSpace ℝ (Fin m)} (ht₀ : t₀ ∈ U)
    {lam₀ β P₁ w : ℝ} (hlam₀ : 0 < lam₀) (hβ0 : 0 < β) (hβ1 : β < 1 / 2)
    (hP₁0 : 0 < P₁) (hP₁1 : P₁ < 1)
    (hw_cond : ((1 + β) / (1 - β - β ^ 2)) * Real.sqrt (aegvrLambdaBar lam₀) < w)
    (ξ : ℕ → Ω → Fin N) (ζ : ℕ → Ω → Bool)
    (hξ : ∀ j, Measurable (ξ j)) (hζ : ∀ j, Measurable (ζ j))
    (hξ_indep : ∀ k,
      Indep (MeasurableSpace.comap (ξ k) inferInstance) (aegvrFiltration ξ ζ hξ hζ k) P)
    (hξ_unif : ∀ k (i : Fin N), P {ω | ξ k ω = i} = (N : ℝ≥0∞)⁻¹)
    (hζ_indep : ∀ k,
      Indep (MeasurableSpace.comap (ζ k) inferInstance) (aegvrSigmaG ξ ζ hξ hζ k) P)
    (hζ_bern : ∀ k, P {ω | ζ k ω = true} = ENNReal.ofReal P₁) :
    (∀ᵐ ω ∂P, Summable (fun k ↦
      aegvrStep U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k ω *
        Metric.infDist
          (aegvrTHalf U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k ω)
          (viSolSet U (finiteSumOperator F_comp)) ^ p)) ∧
    (∀ᵐ ω ∂P, Summable (fun k ↦
      ‖aegvrS U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k ω -
        aegvrTHalf U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k ω‖ ^ 2)) ∧
    (∀ᵐ ω ∂P, Summable (fun k ↦
      ‖aegvrT U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k ω -
        aegvrTHalf U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k ω‖ ^ 2)) := by
  obtain ⟨t_star, ht_star⟩ := hsol.sol_nonempty
  have hz_sum := (th41_i_aux hU hL₀ hL₁ hα0 hα1 hF hμ hsol ht₀ hlam₀ hβ0 hβ1 hP₁0 hP₁1 hw_cond
    ξ ζ hξ hζ hξ_indep hξ_unif hζ_indep hζ_bern t_star ht_star).2
  have h1m2β : 0 < 1 - 2 * β := by linarith
  let t := aegvrT U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ
  let s := aegvrS U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ
  let lam := aegvrStep U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ
  let tH := aegvrTHalf U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ
  have hterm_nn : ∀ ω k,
      0 ≤ 2 * μ * lam k ω * Metric.infDist (tH k ω) (viSolSet U (finiteSumOperator F_comp)) ^ p ∧
      0 ≤ (1 - 2 * β) * ‖s k ω - tH k ω‖ ^ 2 ∧
      0 ≤ β * ‖t k ω - tH k ω‖ ^ 2 := fun ω k ↦ by
    have hlam_pos := (aegvrStep_pos_and_le U hU.nonempty hU.isClosed hU.convex F_comp t₀ hlam₀ hβ0
      w ξ ζ k ω).1
    exact ⟨mul_nonneg (mul_nonneg (by positivity) hlam_pos.le)
      (Real.rpow_nonneg Metric.infDist_nonneg p), by positivity, by positivity⟩
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [hz_sum] with ω hω
    have hs : Summable (fun k ↦ (2 * μ) *
        (lam k ω * Metric.infDist (tH k ω) (viSolSet U (finiteSumOperator F_comp)) ^ p)) := by
      refine Summable.of_nonneg_of_le
        (fun k ↦ by rw [← mul_assoc]; exact (hterm_nn ω k).1)
        (fun k ↦ ?_) hω
      rw [← mul_assoc]
      linarith [(hterm_nn ω k).2.1, (hterm_nn ω k).2.2]
    exact (hs.mul_left (2 * μ)⁻¹).congr fun k ↦ by dsimp only [lam, tH]; field_simp [hμ.ne']
  · filter_upwards [hz_sum] with ω hω
    have hs : Summable (fun k ↦ (1 - 2 * β) * ‖s k ω - tH k ω‖ ^ 2) := by
      refine Summable.of_nonneg_of_le (fun k ↦ (hterm_nn ω k).2.1) (fun k ↦ ?_) hω
      linarith [(hterm_nn ω k).1, (hterm_nn ω k).2.2]
    exact (hs.mul_left (1 - 2 * β)⁻¹).congr fun k ↦ by dsimp only [s, tH]; field_simp [h1m2β.ne']
  · filter_upwards [hz_sum] with ω hω
    have hs : Summable (fun k ↦ β * ‖t k ω - tH k ω‖ ^ 2) := by
      refine Summable.of_nonneg_of_le (fun k ↦ (hterm_nn ω k).2.2) (fun k ↦ ?_) hω
      linarith [(hterm_nn ω k).1, (hterm_nn ω k).2.1]
    exact (hs.mul_left β⁻¹).congr fun k ↦ by dsimp only [t, tH]; field_simp [hβ0.ne']

/-- Pathwise supremum of component operator norms along the snapshot trajectory:
`H₁(ω) = sup_{k ≥ 0} max_{i ∈ [N]} ‖F_i(s^k(ω))‖`. -/
noncomputable def aegvrH1 {m N : ℕ} [NeZero N] {Ω : Type*}
    (U : Set (EuclideanSpace ℝ (Fin m))) (hU_ne : U.Nonempty)
    (hU_closed : IsClosed U) (hU_conv : Convex ℝ U)
    (F_comp : Fin N → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (t₀ : EuclideanSpace ℝ (Fin m)) (lam₀ β w : ℝ)
    (ξ : ℕ → Ω → Fin N) (ζ : ℕ → Ω → Bool) (ω : Ω) : ℝ :=
  ⨆ k : ℕ, Finset.univ.sup' Finset.univ_nonempty fun i : Fin N ↦
    ‖F_comp i (aegvrS U hU_ne hU_closed hU_conv F_comp t₀ lam₀ β w ξ ζ k ω)‖

private lemma aegvrH1_nonneg {m N : ℕ} [NeZero N] {Ω : Type*}
    (U : Set (EuclideanSpace ℝ (Fin m))) (hU_ne : U.Nonempty)
    (hU_closed : IsClosed U) (hU_conv : Convex ℝ U)
    (F_comp : Fin N → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (t₀ : EuclideanSpace ℝ (Fin m)) (lam₀ β w : ℝ)
    (ξ : ℕ → Ω → Fin N) (ζ : ℕ → Ω → Bool) (ω : Ω) :
    0 ≤ aegvrH1 U hU_ne hU_closed hU_conv F_comp t₀ lam₀ β w ξ ζ ω :=
  Real.iSup_nonneg fun k ↦
    (norm_nonneg _).trans (Finset.le_sup' (fun i : Fin N ↦
      ‖F_comp i (aegvrS U hU_ne hU_closed hU_conv F_comp t₀ lam₀ β w ξ ζ k ω)‖)
      (Finset.mem_univ 0))

/-- Random positive stepsize lower bound `\underline{λ}(ω)` for AEG-VR, computed in `ℝ≥0∞` so that
zero denominators are interpreted as `⊤`. -/
noncomputable def aegvrLambdaUnder {m N : ℕ} [NeZero N] {Ω : Type*}
    (U : Set (EuclideanSpace ℝ (Fin m))) (hU_ne : U.Nonempty)
    (hU_closed : IsClosed U) (hU_conv : Convex ℝ U)
    (F_comp : Fin N → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (L₀ L₁ : Fin N → ℝ) (α : ℝ)
    (t₀ : EuclideanSpace ℝ (Fin m)) (lam₀ β w : ℝ)
    (ξ : ℕ → Ω → Fin N) (ζ : ℕ → Ω → Bool) (ω : Ω) : ℝ :=
  let H₁ := aegvrH1 U hU_ne hU_closed hU_conv F_comp t₀ lam₀ β w ξ ζ ω
  let R := aegvrR lam₀ β w
  let lam₁ := aegvrStep U hU_ne hU_closed hU_conv F_comp t₀ lam₀ β w ξ ζ 1 ω
  let cand₃ : ℝ≥0∞ :=
    if α < 1 then
      ENNReal.ofReal β /
        ENNReal.ofReal (maxCompK₀ L₀ α + maxCompK₁ L₁ α * H₁ ^ α +
          maxCompK₂ L₁ α * R ^ (α / (1 - α)))
    else
      ENNReal.ofReal β /
        ENNReal.ofReal ((maxCompL₀ L₀ + maxCompL₁ L₁ * H₁) *
          Real.exp (maxCompL₁ L₁ * R))
  (min (ENNReal.ofReal lam₀)
    (min (ENNReal.ofReal lam₁) (min cand₃ (ENNReal.ofReal (H₁ ^ 2))⁻¹))).toReal

private lemma aegvrLambdaUnder_pos {m N : ℕ} [NeZero N] {Ω : Type*}
    (U : Set (EuclideanSpace ℝ (Fin m))) (hU_ne : U.Nonempty)
    (hU_closed : IsClosed U) (hU_conv : Convex ℝ U)
    (F_comp : Fin N → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (L₀ L₁ : Fin N → ℝ) (α : ℝ)
    (t₀ : EuclideanSpace ℝ (Fin m)) {lam₀ β : ℝ} (hlam₀ : 0 < lam₀) (hβ0 : 0 < β) (w : ℝ)
    (ξ : ℕ → Ω → Fin N) (ζ : ℕ → Ω → Bool) (ω : Ω) :
    0 < aegvrLambdaUnder U hU_ne hU_closed hU_conv F_comp L₀ L₁ α t₀ lam₀ β w ξ ζ ω := by
  dsimp only [aegvrLambdaUnder]
  set H₁ := aegvrH1 U hU_ne hU_closed hU_conv F_comp t₀ lam₀ β w ξ ζ ω
  set R := aegvrR lam₀ β w
  set lam₁ := aegvrStep U hU_ne hU_closed hU_conv F_comp t₀ lam₀ β w ξ ζ 1 ω
  set cand₃ : ℝ≥0∞ :=
    if α < 1 then
      ENNReal.ofReal β /
        ENNReal.ofReal (maxCompK₀ L₀ α + maxCompK₁ L₁ α * H₁ ^ α +
          maxCompK₂ L₁ α * R ^ (α / (1 - α)))
    else
      ENNReal.ofReal β /
        ENNReal.ofReal ((maxCompL₀ L₀ + maxCompL₁ L₁ * H₁) *
          Real.exp (maxCompL₁ L₁ * R))
  have hlam₁ : 0 < lam₁ :=
    (aegvrStep_pos_and_le U hU_ne hU_closed hU_conv F_comp t₀ hlam₀ hβ0 w ξ ζ 1 ω).1
  have hc3 : 0 < cand₃ := by
    dsimp only [cand₃]
    split_ifs
    · exact ENNReal.div_pos (ENNReal.ofReal_pos.mpr hβ0).ne' ENNReal.ofReal_ne_top
    · exact ENNReal.div_pos (ENNReal.ofReal_pos.mpr hβ0).ne' ENNReal.ofReal_ne_top
  have hne_top : min (ENNReal.ofReal lam₀)
      (min (ENNReal.ofReal lam₁) (min cand₃ (ENNReal.ofReal (H₁ ^ 2))⁻¹)) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_left _ _)
  exact ENNReal.toReal_pos
    (lt_min (ENNReal.ofReal_pos.mpr hlam₀)
      (lt_min (ENNReal.ofReal_pos.mpr hlam₁)
        (lt_min hc3 (ENNReal.inv_pos.mpr ENNReal.ofReal_ne_top)))).ne'
    hne_top

private lemma aegvrNextStep_eq {m N : ℕ}
    (F_comp : Fin N → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (β : ℝ) (k : ℕ) (ξ_k : Fin N)
    (s_k tHalf sNext : EuclideanSpace ℝ (Fin m)) (lam_k : ℝ) :
    aegvrNextStep F_comp β k ξ_k s_k tHalf sNext lam_k =
      (min (ENNReal.ofReal ((1 + aegvrEta k) * lam_k))
        (min (if F_comp ξ_k tHalf = F_comp ξ_k s_k then ⊤
          else ENNReal.ofReal (β * ‖tHalf - s_k‖) /
            ENNReal.ofReal ‖F_comp ξ_k tHalf - F_comp ξ_k s_k‖)
          (⨆ i : Fin N, ENNReal.ofReal (‖F_comp i sNext‖ ^ 2))⁻¹)).toReal :=
  rfl

private lemma aegvrStep_ge_of_bounds {m N : ℕ} [NeZero N] {Ω : Type*}
    {U : Set (EuclideanSpace ℝ (Fin m))} (hU : IsVIDomain U)
    {F_comp : Fin N → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {L₀ L₁ : Fin N → ℝ} {α : ℝ} (hL₀ : ∀ i, 0 ≤ L₀ i) (hL₁ : ∀ i, 0 ≤ L₁ i)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hF : IsFiniteSumAlphaSmooth U F_comp L₀ L₁ α)
    {t₀ : EuclideanSpace ℝ (Fin m)} (ht₀ : t₀ ∈ U)
    {lam₀ β w : ℝ} (hlam₀ : 0 < lam₀) (hβ0 : 0 < β) (hw : 0 ≤ w)
    (ξ : ℕ → Ω → Fin N) (ζ : ℕ → Ω → Bool) (ω : Ω)
    {lu H₁ : ℝ} (hH₁0 : 0 ≤ H₁)
    (hF_H₁ : ∀ k (i : Fin N),
      ‖F_comp i (aegvrS U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k ω)‖ ≤ H₁)
    (hlu0 : ENNReal.ofReal lu ≤ ENNReal.ofReal lam₀)
    (hlu1 : ENNReal.ofReal lu ≤ ENNReal.ofReal
      (aegvrStep U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ 1 ω))
    (hlu3 : ENNReal.ofReal lu ≤ if α < 1 then
      ENNReal.ofReal β / ENNReal.ofReal (maxCompK₀ L₀ α + maxCompK₁ L₁ α * H₁ ^ α +
        maxCompK₂ L₁ α * aegvrR lam₀ β w ^ (α / (1 - α)))
      else ENNReal.ofReal β / ENNReal.ofReal ((maxCompL₀ L₀ + maxCompL₁ L₁ * H₁) *
        Real.exp (maxCompL₁ L₁ * aegvrR lam₀ β w)))
    (hlu4 : ENNReal.ofReal lu ≤ (ENNReal.ofReal (H₁ ^ 2))⁻¹) (k : ℕ) :
    lu ≤ aegvrStep U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k ω := by
  have hmem := aegvr_mem_U U hU.nonempty hU.isClosed hU.convex F_comp ht₀ lam₀ β w ξ ζ
  have hR0 : 0 ≤ aegvrR lam₀ β w := aegvrR_nonneg hβ0.le hw
  induction k with
  | zero =>
    have h0 := (ENNReal.ofReal_le_ofReal_iff hlam₀.le).mp hlu0
    simpa [aegvrStep_zero] using h0
  | succ k ih =>
    cases k with
    | zero =>
      have hlam1_pos := (aegvrStep_pos_and_le U hU.nonempty hU.isClosed hU.convex F_comp t₀ hlam₀
        hβ0 w ξ ζ 1 ω).1
      exact (ENNReal.ofReal_le_ofReal_iff hlam1_pos.le).mp hlu1
    | succ n =>
      have hlam_n1_pos : 0 < aegvrStep U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ
          (n + 1) ω :=
        (aegvrStep_pos_and_le U hU.nonempty hU.isClosed hU.convex F_comp t₀ hlam₀ hβ0 w ξ ζ
          (n + 1) ω).1
      have hlam_n2_pos : 0 < aegvrStep U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ
          (n + 2) ω :=
        (aegvrStep_pos_and_le U hU.nonempty hU.isClosed hU.convex F_comp t₀ hlam₀ hβ0 w ξ ζ
          (n + 2) ω).1
      rw [← ENNReal.ofReal_le_ofReal_iff hlam_n2_pos.le, aegvrStep_succ, aegvrNextStep_eq]
      have hne : min (ENNReal.ofReal ((1 + aegvrEta (n + 1)) *
          aegvrStep U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ (n + 1) ω))
          (min (if F_comp (ξ (n + 1) ω)
              (aegvrTHalf U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ (n + 1) ω) =
              F_comp (ξ (n + 1) ω)
              (aegvrS U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ (n + 1) ω)
            then ⊤
            else ENNReal.ofReal (β *
              ‖aegvrTHalf U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ (n + 1) ω -
                aegvrS U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ (n + 1) ω‖) /
              ENNReal.ofReal ‖F_comp (ξ (n + 1) ω)
                (aegvrTHalf U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ (n + 1) ω) -
                F_comp (ξ (n + 1) ω)
                (aegvrS U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ
                  (n + 1) ω)‖)
            (⨆ i : Fin N, ENNReal.ofReal (‖F_comp i
              (aegvrS U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ
                (n + 1 + 1) ω)‖ ^ 2))⁻¹) ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_left _ _)
      rw [ENNReal.ofReal_toReal hne]
      refine le_min ?_ (le_min ?_ ?_)
      · refine ENNReal.ofReal_le_ofReal ?_
        have h1 : lu ≤ 1 * aegvrStep U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ
            (n + 1) ω := by simpa only [one_mul] using ih
        have h2 : 1 ≤ 1 + aegvrEta (n + 1) := le_add_of_nonneg_right (aegvrEta_pos (n + 1)).le
        exact h1.trans (mul_le_mul_of_nonneg_right h2 hlam_n1_pos.le)
      · split_ifs with hFeq
        · exact le_top
        · set s_n1 := aegvrS U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ (n + 1) ω
          set tH_n1 := aegvrTHalf U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ
            (n + 1) ω
          set Δx := ‖tH_n1 - s_n1‖
          set ΔF := ‖F_comp (ξ (n + 1) ω) tH_n1 - F_comp (ξ (n + 1) ω) s_n1‖
          have hΔF_pos : 0 < ΔF := norm_sub_pos_iff.mpr hFeq
          have hgap := aegvr_prediction_gap U hU.nonempty hU.isClosed hU.convex F_comp ht₀ hlam₀
            hβ0 hw ξ ζ (by omega : 1 ≤ n + 1) ω
          have hFs_le : ‖F_comp (ξ (n + 1) ω) s_n1‖ ≤ H₁ := hF_H₁ (n + 1) (ξ (n + 1) ω)
          rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hΔF_pos).ne')
            (Or.inl ENNReal.ofReal_ne_top)]
          rcases lt_or_ge α 1 with hα_lt | hα_ge
          · set D : ℝ := maxCompK₀ L₀ α + maxCompK₁ L₁ α * H₁ ^ α +
              maxCompK₂ L₁ α * aegvrR lam₀ β w ^ (α / (1 - α))
            have hK0 := maxCompK₀_nonneg hL₀ α
            have hK1 := maxCompK₁_nonneg hL₁ α
            have hK2 := maxCompK₂_nonneg hL₁ hα_lt
            have h1mα : 0 < 1 - α := sub_pos.mpr hα_lt
            have hD0 : 0 ≤ D := by positivity
            have hcomp := norm_comp_sub_le_of_lt_one hU hL₀ hL₁ hα0 hα_lt hF (ξ (n + 1) ω)
              (hmem (n + 1) ω).2.2 (hmem (n + 1) ω).2.1
            have hexp_nn : 0 ≤ α / (1 - α) := (div_pos hα0 h1mα).le
            have hΔF_le : ΔF ≤ Δx * D := by
              refine hcomp.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
              dsimp only [D]
              gcongr
            have hlu_D : ENNReal.ofReal lu ≤ ENNReal.ofReal β / ENNReal.ofReal D := by
              simpa [D, ite_eq_left_iff.mpr fun h ↦ (h hα_lt).elim] using hlu3
            have hmul_D := ENNReal.mul_le_of_le_div' hlu_D
            rw [mul_comm] at hmul_D
            calc ENNReal.ofReal lu * ENNReal.ofReal ΔF
                ≤ ENNReal.ofReal lu * ENNReal.ofReal (Δx * D) :=
                  mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hΔF_le) bot_le
              _ = (ENNReal.ofReal lu * ENNReal.ofReal D) * ENNReal.ofReal Δx := by
                  rw [ENNReal.ofReal_mul (norm_nonneg _), mul_comm (ENNReal.ofReal Δx), mul_assoc]
              _ ≤ ENNReal.ofReal β * ENNReal.ofReal Δx :=
                  mul_le_mul_of_nonneg_right hmul_D bot_le
              _ = ENNReal.ofReal (β * Δx) := (ENNReal.ofReal_mul hβ0.le).symm
          · have hα_eq : α = 1 := le_antisymm hα1 hα_ge
            have hF1 : IsFiniteSumAlphaSmooth U F_comp L₀ L₁ 1 := hα_eq ▸ hF
            set D : ℝ := (maxCompL₀ L₀ + maxCompL₁ L₁ * H₁) *
              Real.exp (maxCompL₁ L₁ * aegvrR lam₀ β w)
            have hL0' := maxCompL₀_nonneg hL₀
            have hL1' := maxCompL₁_nonneg hL₁
            have hD0 : 0 ≤ D := by positivity
            have hcomp := norm_comp_sub_le_of_eq_one hU hL₀ hL₁ hF1 (ξ (n + 1) ω)
              (hmem (n + 1) ω).2.2 (hmem (n + 1) ω).2.1
            have hΔF_le : ΔF ≤ Δx * D := by
              refine hcomp.trans ?_
              dsimp only [D]
              rw [← mul_assoc]
              gcongr
            have hlu_D : ENNReal.ofReal lu ≤ ENNReal.ofReal β / ENNReal.ofReal D := by
              simpa [D, ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr hα_ge h).elim] using hlu3
            have hmul_D := ENNReal.mul_le_of_le_div' hlu_D
            rw [mul_comm] at hmul_D
            calc ENNReal.ofReal lu * ENNReal.ofReal ΔF
                ≤ ENNReal.ofReal lu * ENNReal.ofReal (Δx * D) :=
                  mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hΔF_le) bot_le
              _ = (ENNReal.ofReal lu * ENNReal.ofReal D) * ENNReal.ofReal Δx := by
                  rw [ENNReal.ofReal_mul (norm_nonneg _), mul_comm (ENNReal.ofReal Δx), mul_assoc]
              _ ≤ ENNReal.ofReal β * ENNReal.ofReal Δx :=
                  mul_le_mul_of_nonneg_right hmul_D bot_le
              _ = ENNReal.ofReal (β * Δx) := (ENNReal.ofReal_mul hβ0.le).symm
      · have hsup_le : (⨆ i : Fin N, ENNReal.ofReal (‖F_comp i
            (aegvrS U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ
              (n + 2) ω)‖ ^ 2)) ≤ ENNReal.ofReal (H₁ ^ 2) :=
          iSup_le fun i ↦ ENNReal.ofReal_le_ofReal
            (pow_le_pow_left₀ (norm_nonneg _) (hF_H₁ (n + 2) i) 2)
        exact hlu4.trans (ENNReal.inv_le_inv.mpr hsup_le)

/-- Almost-sure positive stepsize lower bound `0 < \underline{λ}(ω) ≤ λ_k(ω)` for all `k ≥ 0`. -/
theorem th41_ii_lower_bound {m N : ℕ} [NeZero N] {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Set (EuclideanSpace ℝ (Fin m))} (hU : IsVIDomain U)
    {F_comp : Fin N → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {L₀ L₁ : Fin N → ℝ} {α : ℝ} (hL₀ : ∀ i, 0 ≤ L₀ i) (hL₁ : ∀ i, 0 ≤ L₁ i)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hF : IsFiniteSumAlphaSmooth U F_comp L₀ L₁ α)
    {p μ : ℝ} (hμ : 0 < μ) (hsol : IsQuasiSharpVI U (finiteSumOperator F_comp) p μ)
    {t₀ : EuclideanSpace ℝ (Fin m)} (ht₀ : t₀ ∈ U)
    {lam₀ β P₁ w : ℝ} (hlam₀ : 0 < lam₀) (hβ0 : 0 < β) (hβ1 : β < 1 / 2)
    (hP₁0 : 0 < P₁) (hP₁1 : P₁ < 1)
    (hw_cond : ((1 + β) / (1 - β - β ^ 2)) * Real.sqrt (aegvrLambdaBar lam₀) < w)
    (ξ : ℕ → Ω → Fin N) (ζ : ℕ → Ω → Bool)
    (hξ : ∀ j, Measurable (ξ j)) (hζ : ∀ j, Measurable (ζ j))
    (hξ_indep : ∀ k,
      Indep (MeasurableSpace.comap (ξ k) inferInstance) (aegvrFiltration ξ ζ hξ hζ k) P)
    (hξ_unif : ∀ k (i : Fin N), P {ω | ξ k ω = i} = (N : ℝ≥0∞)⁻¹)
    (hζ_indep : ∀ k,
      Indep (MeasurableSpace.comap (ζ k) inferInstance) (aegvrSigmaG ξ ζ hξ hζ k) P)
    (hζ_bern : ∀ k, P {ω | ζ k ω = true} = ENNReal.ofReal P₁) :
    ∀ᵐ ω ∂P,
      0 < aegvrLambdaUnder U hU.nonempty hU.isClosed hU.convex F_comp L₀ L₁ α t₀ lam₀ β w ξ ζ ω ∧
      ∀ k, aegvrLambdaUnder U hU.nonempty hU.isClosed hU.convex F_comp L₀ L₁ α t₀ lam₀ β w ξ ζ ω ≤
        aegvrStep U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k ω := by
  have hFc : ∀ i, ContinuousOn (F_comp i) U := fun i ↦ (hF i).1
  have hw0 : 0 ≤ w := (w_pos_of_cond hlam₀ hβ0 hβ1 hw_cond).le
  obtain ⟨t_star, ht_star⟩ := hsol.sol_nonempty
  have hlyap := th41_i_lyapunov hU hL₀ hL₁ hα0 hα1 hF hμ hsol ht₀ hlam₀ hβ0 hβ1 hP₁0 hP₁1 hw_cond
    ξ ζ hξ hζ hξ_indep hξ_unif hζ_indep hζ_bern t_star ht_star
  filter_upwards [hlyap] with ω ⟨_, hphi_bdd⟩
  have hlu_pos :
      0 < aegvrLambdaUnder U hU.nonempty hU.isClosed hU.convex F_comp L₀ L₁ α t₀ lam₀ β w ξ ζ ω :=
    aegvrLambdaUnder_pos U hU.nonempty hU.isClosed hU.convex F_comp L₀ L₁ α t₀ hlam₀ hβ0 w ξ ζ ω
  refine ⟨hlu_pos, ?_⟩
  obtain ⟨Cphi, hCphi⟩ := hphi_bdd
  have hCphi0 : 0 ≤ Cphi := by
    have h0 : 0 ≤ aegvrPhi U hU.nonempty hU.isClosed hU.convex
        F_comp t₀ lam₀ β P₁ w ξ ζ t_star 0 ω := by
      have h1mβ : 0 < 1 - β := by linarith
      change 0 ≤ β * ‖aegvrT U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ 0 ω -
          t_star‖ ^ 2 +
        ((1 - β) / P₁) *
          ‖aegvrS U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ 0 ω -
            t_star‖ ^ 2
      positivity
    exact h0.trans (hCphi ⟨0, rfl⟩)
  set Cs : ℝ := ‖t_star‖ + Real.sqrt (P₁ / (1 - β) * Cphi)
  have hCs0 : 0 ≤ Cs := by positivity
  have hs_bdd : ∀ k,
      ‖aegvrS U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k ω‖ ≤ Cs := by
    intro k
    have hk_le := hCphi ⟨k, rfl⟩
    have h1mβ : 0 < 1 - β := by linarith
    have ht_nn : 0 ≤ β *
        ‖aegvrT U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k ω -
          t_star‖ ^ 2 := by positivity
    have hs_sq : ‖aegvrS U hU.nonempty hU.isClosed hU.convex
        F_comp t₀ lam₀ β w ξ ζ k ω - t_star‖ ^ 2 ≤
        P₁ / (1 - β) * Cphi := by
      have hphi_eq : aegvrPhi U hU.nonempty hU.isClosed hU.convex
          F_comp t₀ lam₀ β P₁ w ξ ζ t_star k ω =
          β * ‖aegvrT U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k ω -
              t_star‖ ^ 2 +
            ((1 - β) / P₁) *
              ‖aegvrS U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k ω -
                t_star‖ ^ 2 := rfl
      have hmul : ((1 - β) / P₁) *
          ‖aegvrS U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k ω -
            t_star‖ ^ 2 ≤ Cphi := by linarith
      have h1 := mul_le_mul_of_nonneg_left hmul (div_pos hP₁0 h1mβ).le
      have heq : (P₁ / (1 - β)) * (((1 - β) / P₁) *
          ‖aegvrS U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k ω -
            t_star‖ ^ 2) =
          ‖aegvrS U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k ω -
            t_star‖ ^ 2 := by
        field_simp [hP₁0.ne', h1mβ.ne']
      linarith
    have hsub := Real.le_sqrt_of_sq_le hs_sq
    calc ‖aegvrS U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k ω‖
        = ‖t_star + (aegvrS U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k ω -
            t_star)‖ := by congr 1; abel
      _ ≤ ‖t_star‖ +
            ‖aegvrS U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k ω -
              t_star‖ := norm_add_le _ _
      _ ≤ Cs := by dsimp only [Cs]; linarith
  have hmem := aegvr_mem_U U hU.nonempty hU.isClosed hU.convex F_comp ht₀ lam₀ β w ξ ζ
  have hF_bdd : ∃ M ≥ 0, ∀ k (i : Fin N),
      ‖F_comp i (aegvrS U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k ω)‖ ≤ M := by
    have hex : ∀ i : Fin N, ∃ Mi ≥ 0, ∀ k,
        ‖F_comp i (aegvrS U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k ω)‖ ≤ Mi :=
      fun i ↦ comp_on_U_bound hU.isClosed (hFc i) (fun k ↦ (hmem k ω).2.1) hs_bdd
    choose M hM0 hM using hex
    refine ⟨Finset.univ.sup' Finset.univ_nonempty M,
      (hM0 0).trans (Finset.le_sup' M (Finset.mem_univ 0)), fun k i ↦
      (hM i k).trans (Finset.le_sup' M (Finset.mem_univ i))⟩
  obtain ⟨M, _, hM⟩ := hF_bdd
  have hsup_bdd : BddAbove (Set.range fun k : ℕ ↦
      Finset.univ.sup' Finset.univ_nonempty fun i : Fin N ↦
        ‖F_comp i (aegvrS U hU.nonempty hU.isClosed hU.convex
          F_comp t₀ lam₀ β w ξ ζ k ω)‖) := by
    refine ⟨M, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ hM k i
  have hH₁0 := aegvrH1_nonneg U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ ω
  have hF_H₁ : ∀ k (i : Fin N),
      ‖F_comp i (aegvrS U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k ω)‖ ≤
        aegvrH1 U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ ω :=
    fun k i ↦ (Finset.le_sup' (fun j : Fin N ↦
      ‖F_comp j (aegvrS U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k ω)‖)
      (Finset.mem_univ i)).trans (le_ciSup hsup_bdd k)
  have hlu_enn : ENNReal.ofReal
      (aegvrLambdaUnder U hU.nonempty hU.isClosed hU.convex F_comp L₀ L₁ α t₀ lam₀ β w ξ ζ ω) =
      min (ENNReal.ofReal lam₀) (min (ENNReal.ofReal
        (aegvrStep U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ 1 ω))
        (min (if α < 1 then ENNReal.ofReal β / ENNReal.ofReal
            (maxCompK₀ L₀ α + maxCompK₁ L₁ α *
              aegvrH1 U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ ω ^ α +
              maxCompK₂ L₁ α * aegvrR lam₀ β w ^ (α / (1 - α)))
          else ENNReal.ofReal β / ENNReal.ofReal
            ((maxCompL₀ L₀ + maxCompL₁ L₁ *
              aegvrH1 U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ ω) *
              Real.exp (maxCompL₁ L₁ * aegvrR lam₀ β w)))
          (ENNReal.ofReal
            (aegvrH1 U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ ω ^ 2))⁻¹)) :=
    ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_left _ _))
  exact aegvrStep_ge_of_bounds hU hL₀ hL₁ hα0 hα1 hF ht₀ hlam₀ hβ0 hw0 ξ ζ ω hH₁0 hF_H₁
    (hlu_enn ▸ min_le_left _ _)
    (hlu_enn ▸ (min_le_right _ _).trans (min_le_left _ _))
    (hlu_enn ▸ (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    (hlu_enn ▸ (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))

private lemma aegvr_pathwise_convergence {m : ℕ}
    {U_star : Set (EuclideanSpace ℝ (Fin m))} (hU_ne : U_star.Nonempty)
    (hU_closed : IsClosed U_star) {D : Set (EuclideanSpace ℝ (Fin m))}
    (hD_dense : ∀ u ∈ U_star, ∀ ε > 0, ∃ x ∈ D, ‖u - x‖ < ε)
    {p β P₁ : ℝ} (hp : 0 < p) (hβ0 : 0 < β) (hβ1 : β < 1 / 2) (hP₁0 : 0 < P₁)
    {t s tHalf : ℕ → EuclideanSpace ℝ (Fin m)} {lam : ℕ → ℝ} {lu : ℝ}
    (hlu_pos : 0 < lu) (hlu : ∀ k, lu ≤ lam k)
    (hsum_dist : Summable (fun k ↦ lam k * Metric.infDist (tHalf k) U_star ^ p))
    (hsum_sh : Summable (fun k ↦ ‖s k - tHalf k‖ ^ 2))
    (hsum_th : Summable (fun k ↦ ‖t k - tHalf k‖ ^ 2))
    (hphi_bdd : BddAbove (Set.range fun k ↦
      β * ‖t k - Classical.choose hU_ne‖ ^ 2 +
        ((1 - β) / P₁) * ‖s k - Classical.choose hU_ne‖ ^ 2))
    (hphi_dense : ∀ x ∈ D, ∃ phi_lim : ℝ, Tendsto (fun k ↦
      β * ‖t k - x‖ ^ 2 + ((1 - β) / P₁) * ‖s k - x‖ ^ 2) atTop (𝓝 phi_lim)) :
    ∃ u ∈ U_star, Tendsto t atTop (𝓝 u) ∧ Tendsto s atTop (𝓝 u) := by
  have hinf_rpow_sum : Summable (fun k ↦ Metric.infDist (tHalf k) U_star ^ p) := by
    refine Summable.of_nonneg_of_le (fun k ↦ Real.rpow_nonneg Metric.infDist_nonneg p)
      (fun k ↦ ?_) (hsum_dist.mul_left lu⁻¹)
    calc Metric.infDist (tHalf k) U_star ^ p
        = lu⁻¹ * (lu * Metric.infDist (tHalf k) U_star ^ p) := by field_simp [hlu_pos.ne']
      _ ≤ lu⁻¹ * (lam k * Metric.infDist (tHalf k) U_star ^ p) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hlu k)
            (Real.rpow_nonneg Metric.infDist_nonneg p)) (inv_nonneg.mpr hlu_pos.le)
  have hinf_zero : Tendsto (fun k ↦ Metric.infDist (tHalf k) U_star) atTop (𝓝 0) := by
    have hrpow : Tendsto (fun k ↦ (Metric.infDist (tHalf k) U_star ^ p) ^ (1 / p))
        atTop (𝓝 ((0 : ℝ) ^ (1 / p))) :=
      (continuous_id.rpow_const (fun _ ↦ Or.inr (by positivity))).continuousAt.tendsto.comp
        hinf_rpow_sum.tendsto_atTop_zero
    rw [Real.zero_rpow (by positivity)] at hrpow
    refine hrpow.congr fun k ↦ ?_
    rw [← Real.rpow_mul Metric.infDist_nonneg, mul_one_div_cancel hp.ne', Real.rpow_one]
  have hsh_zero : Tendsto (fun k ↦ ‖s k - tHalf k‖) atTop (𝓝 0) := by
    simpa [Real.sqrt_zero] using hsum_sh.tendsto_atTop_zero.sqrt
  have hth_zero : Tendsto (fun k ↦ ‖t k - tHalf k‖) atTop (𝓝 0) := by
    simpa [Real.sqrt_zero] using hsum_th.tendsto_atTop_zero.sqrt
  have hts_zero : Tendsto (fun k ↦ ‖t k - s k‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (by simpa only [add_zero] using hth_zero.add hsh_zero)
    have hs : t k - s k = (t k - tHalf k) - (s k - tHalf k) := by abel
    rw [hs]
    exact norm_sub_le _ _
  have ht_inf_zero : Tendsto (fun k ↦ Metric.infDist (t k) U_star) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ Metric.infDist_nonneg) (fun k ↦ ?_)
      (by simpa only [add_zero] using hinf_zero.add hth_zero)
    have h1 := @Metric.infDist_le_infDist_add_dist _ _ U_star (t k) (tHalf k)
    rw [dist_eq_norm] at h1
    exact h1
  obtain ⟨Cphi, hCphi⟩ := hphi_bdd
  have hCphi0 : 0 ≤ Cphi := by
    have h0 : 0 ≤ β * ‖t 0 - Classical.choose hU_ne‖ ^ 2 +
        ((1 - β) / P₁) * ‖s 0 - Classical.choose hU_ne‖ ^ 2 := by
      have h1mβ : 0 < 1 - β := by linarith
      positivity
    exact h0.trans (hCphi ⟨0, rfl⟩)
  set Mt : ℝ := ‖Classical.choose hU_ne‖ + Real.sqrt (Cphi / β)
  have ht_bdd : ∀ k, t k ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) Mt := by
    intro k
    rw [Metric.mem_closedBall, dist_zero_right]
    have h1mβ : 0 < 1 - β := by linarith
    have hs_nn : 0 ≤ ((1 - β) / P₁) * ‖s k - Classical.choose hU_ne‖ ^ 2 := by positivity
    have hk_le : β * ‖t k - Classical.choose hU_ne‖ ^ 2 ≤ Cphi := by linarith [hCphi ⟨k, rfl⟩]
    have hsq : ‖t k - Classical.choose hU_ne‖ ^ 2 ≤ Cphi / β := (le_div_iff₀' hβ0).mpr hk_le
    have hsub := Real.le_sqrt_of_sq_le hsq
    calc ‖t k‖
        = ‖Classical.choose hU_ne + (t k - Classical.choose hU_ne)‖ := by congr 1; abel
      _ ≤ ‖Classical.choose hU_ne‖ + ‖t k - Classical.choose hU_ne‖ := norm_add_le _ _
      _ ≤ Mt := by dsimp only [Mt]; linarith
  have hcluster_mem : ∀ u : EuclideanSpace ℝ (Fin m), MapClusterPt u atTop t → u ∈ U_star := by
    intro u hu
    obtain ⟨φ, hφ_mono, htφ⟩ := hu.tendsto_subseq
    have hzero : Metric.infDist u U_star = 0 :=
      tendsto_nhds_unique ((Metric.continuous_infDist_pt U_star).continuousAt.tendsto.comp htφ)
        (ht_inf_zero.comp hφ_mono.tendsto_atTop)
    exact (hU_closed.mem_iff_infDist_zero hU_ne).mpr hzero
  have hcluster_uniq : ∀ u' u'' : EuclideanSpace ℝ (Fin m),
      MapClusterPt u' atTop t → MapClusterPt u'' atTop t → u' = u'' := by
    intro u' u'' hu' hu''
    have hu'_mem : u' ∈ U_star := hcluster_mem u' hu'
    have hdist_eq : ∀ x ∈ D, ‖u' - x‖ = ‖u'' - x‖ := by
      intro x hx
      obtain ⟨phi_lim, hphi⟩ := hphi_dense x hx
      have hdiff_zero : Tendsto (fun k ↦
          ((1 - β) / P₁) * (‖s k - x‖ ^ 2 - ‖t k - x‖ ^ 2)) atTop (𝓝 0) := by
        have h1mβ : 0 < 1 - β := by linarith
        have hbd : ∀ k, |‖s k - x‖ ^ 2 - ‖t k - x‖ ^ 2| ≤
            ‖t k - s k‖ * (2 * Mt + ‖t k - s k‖ + 2 * ‖x‖) := by
          intro k
          have htk_mt : ‖t k‖ ≤ Mt := by simpa [dist_zero_right] using ht_bdd k
          have hsk_mt : ‖s k‖ ≤ Mt + ‖t k - s k‖ := by
            calc ‖s k‖ = ‖t k - (t k - s k)‖ := by congr 1; abel
              _ ≤ ‖t k‖ + ‖t k - s k‖ := norm_sub_le _ _
              _ ≤ Mt + ‖t k - s k‖ := add_le_add htk_mt le_rfl
          have hsub_norm : |‖s k - x‖ - ‖t k - x‖| ≤ ‖t k - s k‖ := by
            have h1 : ‖s k - x‖ - ‖t k - x‖ ≤ ‖(s k - x) - (t k - x)‖ := norm_sub_norm_le _ _
            have h2 : ‖t k - x‖ - ‖s k - x‖ ≤ ‖(t k - x) - (s k - x)‖ := norm_sub_norm_le _ _
            have heq1 : (s k - x) - (t k - x) = -(t k - s k) := by abel
            have heq2 : (t k - x) - (s k - x) = t k - s k := by abel
            rw [heq1, norm_neg] at h1
            rw [heq2] at h2
            exact abs_sub_le_iff.mpr ⟨h1, h2⟩
          have hsum_norm : ‖s k - x‖ + ‖t k - x‖ ≤ 2 * Mt + ‖t k - s k‖ + 2 * ‖x‖ := by
            linarith [norm_sub_le (s k) x, norm_sub_le (t k) x]
          have heq : ‖s k - x‖ ^ 2 - ‖t k - x‖ ^ 2 =
              (‖s k - x‖ - ‖t k - x‖) * (‖s k - x‖ + ‖t k - x‖) := by ring
          rw [heq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
          exact mul_le_mul hsub_norm hsum_norm (add_nonneg (norm_nonneg _) (norm_nonneg _))
            (norm_nonneg _)
        have hlim_prod : Tendsto (fun k ↦
            ‖t k - s k‖ * (2 * Mt + ‖t k - s k‖ + 2 * ‖x‖)) atTop (𝓝 0) := by
          have h1 := hts_zero.mul (((tendsto_const_nhds (x := 2 * Mt)).add hts_zero).add
            (tendsto_const_nhds (x := 2 * ‖x‖)))
          simpa only [zero_mul] using h1
        have habs_zero : Tendsto (fun k ↦
            |((1 - β) / P₁) * (‖s k - x‖ ^ 2 - ‖t k - x‖ ^ 2)|) atTop (𝓝 0) := by
          have hlim_prod' : Tendsto (fun k ↦
              ((1 - β) / P₁) * (‖t k - s k‖ * (2 * Mt + ‖t k - s k‖ + 2 * ‖x‖)))
              atTop (𝓝 0) := by
            simpa only [mul_comm, zero_mul] using hlim_prod.const_mul ((1 - β) / P₁)
          refine squeeze_zero (fun _ ↦ abs_nonneg _) (fun k ↦ ?_) hlim_prod'
          rw [abs_mul, abs_of_pos (div_pos h1mβ hP₁0)]
          exact mul_le_mul_of_nonneg_left (hbd k) (div_pos h1mβ hP₁0).le
        exact (tendsto_zero_iff_abs_tendsto_zero _).2 habs_zero
      let ψ : EuclideanSpace ℝ (Fin m) → ℝ := fun u ↦ (β + (1 - β) / P₁) * ‖u - x‖ ^ 2
      have ht_only : Tendsto (ψ ∘ t) atTop (𝓝 phi_lim) := by
        have hsub := hphi.sub hdiff_zero
        rw [sub_zero] at hsub
        exact hsub.congr fun k ↦ by dsimp only [ψ, Function.comp_apply]; ring
      have hψ_cont : Continuous ψ :=
        continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2)
      obtain ⟨φ', hφ'_mono, htφ'⟩ := hu'.tendsto_subseq
      obtain ⟨φ'', hφ''_mono, htφ''⟩ := hu''.tendsto_subseq
      have heq1 : ψ u' = phi_lim :=
        tendsto_nhds_unique (hψ_cont.continuousAt.tendsto.comp htφ')
          (ht_only.comp hφ'_mono.tendsto_atTop)
      have heq2 : ψ u'' = phi_lim :=
        tendsto_nhds_unique (hψ_cont.continuousAt.tendsto.comp htφ'')
          (ht_only.comp hφ''_mono.tendsto_atTop)
      have hcoeff_pos : 0 < β + (1 - β) / P₁ := by
        have h1mβ : 0 < 1 - β := by linarith
        positivity
      have hsq_eq : ‖u' - x‖ ^ 2 = ‖u'' - x‖ ^ 2 :=
        mul_left_cancel₀ hcoeff_pos.ne' (heq1.trans heq2.symm)
      simpa [Real.sqrt_sq (norm_nonneg _)] using congrArg Real.sqrt hsq_eq
    refine eq_of_forall_dist_le fun ε hε ↦ ?_
    obtain ⟨x, hxD, hux⟩ := hD_dense u' hu'_mem (ε / 2) (half_pos hε)
    have hu''x : ‖u'' - x‖ < ε / 2 := (hdist_eq x hxD) ▸ hux
    rw [dist_eq_norm]
    calc ‖u' - u''‖
        = ‖(u' - x) - (u'' - x)‖ := by congr 1; abel
      _ ≤ ‖u' - x‖ + ‖u'' - x‖ := norm_sub_le _ _
      _ ≤ ε / 2 + ε / 2 := add_le_add hux.le hu''x.le
      _ = ε := add_halves ε
  obtain ⟨u₀, _, φ, hφ_mono, htφ⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) Mt).tendsto_subseq ht_bdd
  have hu₀_map : MapClusterPt u₀ atTop t :=
    (mapClusterPt_comp.mp htφ.mapClusterPt).mono hφ_mono.tendsto_atTop
  have hu₀_mem : u₀ ∈ U_star := hcluster_mem u₀ hu₀_map
  have ht_tend : Tendsto t atTop (𝓝 u₀) :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) Mt).tendsto_nhds_of_unique_mapClusterPt
      (Eventually.of_forall ht_bdd) (fun u' _ hu' ↦ hcluster_uniq u' u₀ hu' hu₀_map)
  have hs_tend : Tendsto s atTop (𝓝 u₀) := by
    have hdiff : Tendsto (fun k ↦ t k - s k) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr hts_zero
    have hsub := ht_tend.sub hdiff
    simpa only [sub_zero, sub_sub_cancel] using hsub
  exact ⟨u₀, hu₀_mem, ht_tend, hs_tend⟩

/-- Almost-sure convergence of AEG-VR: there exists a `viSolSet U (finiteSumOperator F_comp)`-valued
measurable random variable `\bar{t}` such that `t^k → \bar{t}` and `s^k → \bar{t}` almost surely. -/
theorem th41_iii_convergence {m N : ℕ} [NeZero N] {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Set (EuclideanSpace ℝ (Fin m))} (hU : IsVIDomain U)
    {F_comp : Fin N → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {L₀ L₁ : Fin N → ℝ} {α : ℝ} (hL₀ : ∀ i, 0 ≤ L₀ i) (hL₁ : ∀ i, 0 ≤ L₁ i)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hF : IsFiniteSumAlphaSmooth U F_comp L₀ L₁ α)
    {p μ : ℝ} (hp : 0 < p) (hμ : 0 < μ) (hsol : IsQuasiSharpVI U (finiteSumOperator F_comp) p μ)
    {t₀ : EuclideanSpace ℝ (Fin m)} (ht₀ : t₀ ∈ U)
    {lam₀ β P₁ w : ℝ} (hlam₀ : 0 < lam₀) (hβ0 : 0 < β) (hβ1 : β < 1 / 2)
    (hP₁0 : 0 < P₁) (hP₁1 : P₁ < 1)
    (hw_cond : ((1 + β) / (1 - β - β ^ 2)) * Real.sqrt (aegvrLambdaBar lam₀) < w)
    (ξ : ℕ → Ω → Fin N) (ζ : ℕ → Ω → Bool)
    (hξ : ∀ j, Measurable (ξ j)) (hζ : ∀ j, Measurable (ζ j))
    (hξ_indep : ∀ k,
      Indep (MeasurableSpace.comap (ξ k) inferInstance) (aegvrFiltration ξ ζ hξ hζ k) P)
    (hξ_unif : ∀ k (i : Fin N), P {ω | ξ k ω = i} = (N : ℝ≥0∞)⁻¹)
    (hζ_indep : ∀ k,
      Indep (MeasurableSpace.comap (ζ k) inferInstance) (aegvrSigmaG ξ ζ hξ hζ k) P)
    (hζ_bern : ∀ k, P {ω | ζ k ω = true} = ENNReal.ofReal P₁) :
    ∃ t_bar : Ω → EuclideanSpace ℝ (Fin m),
      Measurable t_bar ∧
      ∀ᵐ ω ∂P,
        t_bar ω ∈ viSolSet U (finiteSumOperator F_comp) ∧
        Tendsto (fun k ↦ aegvrT U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k ω)
          atTop (𝓝 (t_bar ω)) ∧
        Tendsto (fun k ↦ aegvrS U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k ω)
          atTop (𝓝 (t_bar ω)) := by
  have hFc : ∀ i, ContinuousOn (F_comp i) U := fun i ↦ (hF i).1
  set U_star := viSolSet U (finiteSumOperator F_comp)
  have hU_star_ne : U_star.Nonempty := hsol.sol_nonempty
  have hU_star_closed : IsClosed U_star :=
    isClosed_viSolSet_of_isVIDomain hU (continuousOn_finiteSumOperator hFc)
  obtain ⟨D, hD_countable, hD_sub_U, hD_dense⟩ :=
    TopologicalSpace.exists_countable_dense_subset U_star
  have hD_eps : ∀ u ∈ U_star, ∀ ε > 0, ∃ x ∈ D, ‖u - x‖ < ε := by
    intro u hu ε hε
    obtain ⟨x, hxD, hdx⟩ := Metric.mem_closure_iff.mp (hD_dense hu) ε hε
    exact ⟨x, hxD, by simpa only [dist_eq_norm] using hdx⟩
  have hae_dense : ∀ᵐ ω ∂P, ∀ x ∈ D, ∃ phi_lim ≥ 0, Tendsto
      (fun k ↦ aegvrPhi U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β P₁ w ξ ζ x k ω)
      atTop (𝓝 phi_lim) := by
    rw [ae_ball_iff hD_countable]
    intro x hx
    exact (th41_i_lyapunov hU hL₀ hL₁ hα0 hα1 hF hμ hsol ht₀ hlam₀ hβ0 hβ1 hP₁0 hP₁1 hw_cond
      ξ ζ hξ hζ hξ_indep hξ_unif hζ_indep hζ_bern x (hD_sub_U hx)).mono fun ω h ↦ h.1
  have hlyap₀ := th41_i_lyapunov hU hL₀ hL₁ hα0 hα1 hF hμ hsol ht₀ hlam₀ hβ0 hβ1 hP₁0 hP₁1 hw_cond
    ξ ζ hξ hζ hξ_indep hξ_unif hζ_indep hζ_bern (Classical.choose hU_star_ne)
    (Classical.choose_spec hU_star_ne)
  obtain ⟨hsum_dist, hsum_sh, hsum_th⟩ := th41_i_summable hU hL₀ hL₁ hα0 hα1 hF hμ hsol ht₀
    hlam₀ hβ0 hβ1 hP₁0 hP₁1 hw_cond ξ ζ hξ hζ hξ_indep hξ_unif hζ_indep hζ_bern
  have hlow := th41_ii_lower_bound hU hL₀ hL₁ hα0 hα1 hF hμ hsol ht₀ hlam₀ hβ0 hβ1 hP₁0 hP₁1 hw_cond
    ξ ζ hξ hζ hξ_indep hξ_unif hζ_indep hζ_bern
  have hae_exists : ∀ᵐ ω ∂P, ∃ u ∈ U_star,
      Tendsto (fun k ↦ aegvrT U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k ω)
        atTop (𝓝 u) ∧
      Tendsto (fun k ↦ aegvrS U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k ω)
        atTop (𝓝 u) := by
    filter_upwards [hlyap₀, hsum_dist, hsum_sh, hsum_th, hlow, hae_dense] with ω
      ⟨_, hphi_bdd⟩ hd hsh hth ⟨hlu_pos, hlu⟩ hdense
    exact aegvr_pathwise_convergence hU_star_ne hU_star_closed hD_eps hp hβ0 hβ1 hP₁0
      hlu_pos hlu hd hsh hth hphi_bdd fun x hx ↦
      let ⟨phi_lim, _, hlim⟩ := hdense x hx
      ⟨phi_lim, hlim⟩
  have ht_meas : ∀ k, AEMeasurable
      (aegvrT U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k) P := fun k ↦
    ((aegvrT_measurable U hU.nonempty hU.isClosed hU.convex F_comp hFc ht₀ lam₀ β w ξ ζ hξ hζ
      k).mono ((aegvrFiltration ξ ζ hξ hζ).le k) le_rfl).aemeasurable
  have hae_tend : ∀ᵐ ω ∂P, ∃ u : EuclideanSpace ℝ (Fin m),
      Tendsto (fun k ↦ aegvrT U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k ω)
        atTop (𝓝 u) :=
    hae_exists.mono fun ω ⟨u, _, ht, _⟩ ↦ ⟨u, ht⟩
  obtain ⟨t_bar, ht_bar_meas, ht_bar_tend⟩ :=
    measurable_limit_of_tendsto_metrizable_ae ht_meas hae_tend
  refine ⟨t_bar, ht_bar_meas, ?_⟩
  filter_upwards [hae_exists, ht_bar_tend] with ω ⟨u, hu_mem, ht_u, hs_u⟩ ht_tb
  have heq : t_bar ω = u := tendsto_nhds_unique ht_tb ht_u
  rw [heq]
  exact ⟨hu_mem, ht_u, hs_u⟩

end Theorem41

section Lemma44

/-- Stepwise stability predicate at index `k` for `aegvrStabilityIndex`. -/
def aegvrStabilityPred {m N : ℕ} (Ω : Type*)
    (U : Set (EuclideanSpace ℝ (Fin m))) (hU_ne : U.Nonempty)
    (hU_closed : IsClosed U) (hU_conv : Convex ℝ U)
    (F_comp : Fin N → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (t₀ : EuclideanSpace ℝ (Fin m)) (lam₀ β w : ℝ)
    (ξ : ℕ → Ω → Fin N) (ζ : ℕ → Ω → Bool) (ω : Ω) (k : ℕ) : Prop :=
  ‖aegvrT U hU_ne hU_closed hU_conv F_comp t₀ lam₀ β w ξ ζ (k + 1) ω -
      aegvrS U hU_ne hU_closed hU_conv F_comp t₀ lam₀ β w ξ ζ k ω‖ ≤ w ∧
    (1 - 2 * β) / 2 ≤ 1 - β - β *
      (aegvrStep U hU_ne hU_closed hU_conv F_comp t₀ lam₀ β w ξ ζ k ω ^ 2 /
        aegvrStep U hU_ne hU_closed hU_conv F_comp t₀ lam₀ β w ξ ζ (k + 1) ω ^ 2)

/-- Random stability index `K(ω) : ℕ` beyond which `‖t^{k+1} - s^k‖ ≤ w` and
`1 - β - β (λ_k / λ_{k+1})^2 ≥ (1 - 2β) / 2`. -/
noncomputable def aegvrStabilityIndex {m N : ℕ} {Ω : Type*}
    (U : Set (EuclideanSpace ℝ (Fin m))) (hU_ne : U.Nonempty)
    (hU_closed : IsClosed U) (hU_conv : Convex ℝ U)
    (F_comp : Fin N → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (t₀ : EuclideanSpace ℝ (Fin m)) (lam₀ β w : ℝ)
    (ξ : ℕ → Ω → Fin N) (ζ : ℕ → Ω → Bool) (ω : Ω) : ℕ :=
  sInf {K : ℕ | ∀ k ≥ K,
    aegvrStabilityPred Ω U hU_ne hU_closed hU_conv F_comp t₀ lam₀ β w ξ ζ ω k}

private lemma sInf_nat_eq_zero_iff_of_mono {Q : ℕ → Prop} :
    sInf {K : ℕ | Q K} = 0 ↔ (¬ ∃ K, Q K) ∨ Q 0 := by
  rw [Nat.sInf_eq_zero]
  simp only [Set.mem_ofPred_eq, Set.eq_empty_iff_forall_notMem, not_exists]
  exact or_comm

private lemma sInf_nat_eq_succ_iff_of_mono {Q : ℕ → Prop} (hmono : ∀ {a b}, a ≤ b → Q a → Q b)
    (n : ℕ) :
    sInf {K : ℕ | Q K} = n + 1 ↔ Q (n + 1) ∧ ¬ Q n := by
  constructor
  · intro h
    have hne : {K : ℕ | Q K}.Nonempty := by
      by_contra hem
      rw [Set.not_nonempty_iff_eq_empty] at hem
      simp [hem] at h
    have hm1 : Q (n + 1) := h ▸ Nat.sInf_mem hne
    refine ⟨hm1, fun hn ↦ ?_⟩
    have hle : sInf {K : ℕ | Q K} ≤ n := Nat.sInf_le hn
    omega
  · rintro ⟨hm1, hn⟩
    refine le_antisymm (Nat.sInf_le hm1) (le_csInf ⟨n + 1, hm1⟩ fun k hk ↦ ?_)
    by_contra hlt
    exact hn (hmono (by omega) hk)

/-- Measurability of `aegvrStabilityIndex`. -/
theorem aegvrStabilityIndex_measurable {m N : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (U : Set (EuclideanSpace ℝ (Fin m))) (hU_ne : U.Nonempty)
    (hU_closed : IsClosed U) (hU_conv : Convex ℝ U)
    (F_comp : Fin N → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (hF : ∀ i, ContinuousOn (F_comp i) U)
    {t₀ : EuclideanSpace ℝ (Fin m)} (ht₀ : t₀ ∈ U) (lam₀ β w : ℝ)
    (ξ : ℕ → Ω → Fin N) (ζ : ℕ → Ω → Bool)
    (hξ : ∀ j, Measurable (ξ j)) (hζ : ∀ j, Measurable (ζ j)) :
    Measurable
      (aegvrStabilityIndex U hU_ne hU_closed hU_conv F_comp t₀ lam₀ β w ξ ζ) := by
  have hP_meas : ∀ k, MeasurableSet
      {ω | aegvrStabilityPred Ω U hU_ne hU_closed hU_conv F_comp t₀ lam₀ β w ξ ζ ω k} := by
    intro k
    have ht1 : Measurable
        (aegvrT U hU_ne hU_closed hU_conv F_comp t₀ lam₀ β w ξ ζ (k + 1)) :=
      (aegvrT_succ_measurable U hU_ne hU_closed hU_conv F_comp hF ht₀ lam₀ β w ξ ζ hξ hζ
        k).mono (aegvrSigmaG_le ξ ζ hξ hζ k) le_rfl
    have hs : Measurable (aegvrS U hU_ne hU_closed hU_conv F_comp t₀ lam₀ β w ξ ζ k) :=
      (aegvrS_measurable U hU_ne hU_closed hU_conv F_comp hF ht₀ lam₀ β w ξ ζ hξ hζ
        k).mono ((aegvrFiltration ξ ζ hξ hζ).le k) le_rfl
    have hlam : Measurable (aegvrStep U hU_ne hU_closed hU_conv F_comp t₀ lam₀ β w ξ ζ k) :=
      (aegvrStep_measurable U hU_ne hU_closed hU_conv F_comp hF ht₀ lam₀ β w ξ ζ hξ hζ
        k).mono ((aegvrFiltration ξ ζ hξ hζ).le k) le_rfl
    have hlam1 : Measurable
        (aegvrStep U hU_ne hU_closed hU_conv F_comp t₀ lam₀ β w ξ ζ (k + 1)) :=
      (aegvrStep_measurable U hU_ne hU_closed hU_conv F_comp hF ht₀ lam₀ β w ξ ζ hξ hζ
        (k + 1)).mono ((aegvrFiltration ξ ζ hξ hζ).le (k + 1)) le_rfl
    have hm1 : MeasurableSet {ω |
        ‖aegvrT U hU_ne hU_closed hU_conv F_comp t₀ lam₀ β w ξ ζ (k + 1) ω -
          aegvrS U hU_ne hU_closed hU_conv F_comp t₀ lam₀ β w ξ ζ k ω‖ ≤ w} :=
      measurableSet_le (ht1.sub hs).norm measurable_const
    have hm2 : MeasurableSet {ω | (1 - 2 * β) / 2 ≤ 1 - β - β *
        (aegvrStep U hU_ne hU_closed hU_conv F_comp t₀ lam₀ β w ξ ζ k ω ^ 2 /
          aegvrStep U hU_ne hU_closed hU_conv F_comp t₀ lam₀ β w ξ ζ (k + 1) ω ^ 2)} :=
      measurableSet_le measurable_const
        (measurable_const.sub (measurable_const.mul ((hlam.pow_const 2).div (hlam1.pow_const 2))))
    exact hm1.inter hm2
  let Q : Ω → ℕ → Prop := fun ω K ↦
    ∀ k ≥ K, aegvrStabilityPred Ω U hU_ne hU_closed hU_conv F_comp t₀ lam₀ β w ξ ζ ω k
  have hQ_meas : ∀ K, MeasurableSet {ω | Q ω K} := fun K ↦ by
    have heq : {ω | Q ω K} = ⋂ k ≥ K,
        {ω | aegvrStabilityPred Ω U hU_ne hU_closed hU_conv F_comp t₀ lam₀ β w ξ ζ ω k} := by
      ext ω; simp [Q]
    rw [heq]
    exact MeasurableSet.biInter (to_countable _) fun k _ ↦ hP_meas k
  have hmono : ∀ ω {a b}, a ≤ b → Q ω a → Q ω b := fun ω a b hab ha k hk ↦ ha k (hab.trans hk)
  refine measurable_to_countable' fun n ↦ ?_
  cases n with
  | zero =>
    have heq : aegvrStabilityIndex U hU_ne hU_closed hU_conv F_comp t₀ lam₀ β w ξ ζ ⁻¹' {0} =
        (⋃ K, {ω | Q ω K})ᶜ ∪ {ω | Q ω 0} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_compl_iff,
        Set.mem_iUnion, Set.mem_ofPred_eq]
      dsimp only [aegvrStabilityIndex]
      exact sInf_nat_eq_zero_iff_of_mono
    rw [heq]
    exact (MeasurableSet.iUnion hQ_meas).compl.union (hQ_meas 0)
  | succ m =>
    have heq : aegvrStabilityIndex U hU_ne hU_closed hU_conv F_comp t₀ lam₀ β w ξ ζ ⁻¹' {m + 1} =
        {ω | Q ω (m + 1)} ∩ {ω | Q ω m}ᶜ := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_compl_iff,
        Set.mem_ofPred_eq]
      dsimp only [aegvrStabilityIndex]
      exact sInf_nat_eq_succ_iff_of_mono (hmono ω) m
    rw [heq]
    exact (hQ_meas (m + 1)).inter (hQ_meas m).compl

/-- **Eventual stability of AEG-VR**: almost surely, for all `k ≥ aegvrStabilityIndex ... ω`,
`‖t^{k+1}(ω) - s^k(ω)‖ ≤ w` and `1 - β - β (λ_k(ω) / λ_{k+1}(ω))^2 ≥ (1 - 2β) / 2`, and
`sup_{k ≥ 0} dist(t^{k+1/2}(ω), U^*) < ∞` almost surely. -/
theorem lem_vr_eventual_stability {m N : ℕ} [NeZero N] {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Set (EuclideanSpace ℝ (Fin m))} (hU : IsVIDomain U)
    {F_comp : Fin N → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {L₀ L₁ : Fin N → ℝ} {α : ℝ} (hL₀ : ∀ i, 0 ≤ L₀ i) (hL₁ : ∀ i, 0 ≤ L₁ i)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hF : IsFiniteSumAlphaSmooth U F_comp L₀ L₁ α)
    {p μ : ℝ} (hp : 0 < p) (hμ : 0 < μ) (hsol : IsQuasiSharpVI U (finiteSumOperator F_comp) p μ)
    {t₀ : EuclideanSpace ℝ (Fin m)} (ht₀ : t₀ ∈ U)
    {lam₀ β P₁ w : ℝ} (hlam₀ : 0 < lam₀) (hβ0 : 0 < β) (hβ1 : β < 1 / 2)
    (hP₁0 : 0 < P₁) (hP₁1 : P₁ < 1)
    (hw_cond : ((1 + β) / (1 - β - β ^ 2)) * Real.sqrt (aegvrLambdaBar lam₀) < w)
    (ξ : ℕ → Ω → Fin N) (ζ : ℕ → Ω → Bool)
    (hξ : ∀ j, Measurable (ξ j)) (hζ : ∀ j, Measurable (ζ j))
    (hξ_indep : ∀ k,
      Indep (MeasurableSpace.comap (ξ k) inferInstance) (aegvrFiltration ξ ζ hξ hζ k) P)
    (hξ_unif : ∀ k (i : Fin N), P {ω | ξ k ω = i} = (N : ℝ≥0∞)⁻¹)
    (hζ_indep : ∀ k,
      Indep (MeasurableSpace.comap (ζ k) inferInstance) (aegvrSigmaG ξ ζ hξ hζ k) P)
    (hζ_bern : ∀ k, P {ω | ζ k ω = true} = ENNReal.ofReal P₁) :
    ∀ᵐ ω ∂P,
      (∀ k ≥ aegvrStabilityIndex U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ ω,
        ‖aegvrT U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ (k + 1) ω -
            aegvrS U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k ω‖ ≤ w ∧
          (1 - 2 * β) / 2 ≤ 1 - β - β *
            (aegvrStep U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k ω ^ 2 /
              aegvrStep U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ
                (k + 1) ω ^ 2)) ∧
      BddAbove (Set.range fun k : ℕ ↦
        Metric.infDist
          (aegvrTHalf U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k ω)
          (viSolSet U (finiteSumOperator F_comp))) := by
  have hFc : ∀ i, ContinuousOn (F_comp i) U := fun i ↦ (hF i).1
  have hw0 : 0 ≤ w := (w_pos_of_cond hlam₀ hβ0 hβ1 hw_cond).le
  have hthresh :=
    (lem_finite_threshold (P := P) hU hL₀ hL₁ hα0 hα1 hF ht₀ hlam₀ hβ0 hβ1 hw_cond ξ ζ).1
  have hlam_path := (lem41 (P := P) hU F_comp hFc ht₀ hlam₀ hβ0 w ξ ζ hξ hζ).1
  have hlow := th41_ii_lower_bound hU hL₀ hL₁ hα0 hα1 hF hμ hsol ht₀ hlam₀ hβ0 hβ1 hP₁0 hP₁1 hw_cond
    ξ ζ hξ hζ hξ_indep hξ_unif hζ_indep hζ_bern
  obtain ⟨t_bar, _, ht_bar⟩ := th41_iii_convergence hU hL₀ hL₁ hα0 hα1 hF hp hμ hsol ht₀ hlam₀ hβ0
    hβ1 hP₁0 hP₁1 hw_cond ξ ζ hξ hζ hξ_indep hξ_unif hζ_indep hζ_bern
  filter_upwards [hthresh, hlow, ht_bar] with ω hA_ev ⟨hlu_pos, hlu⟩ ⟨htb_mem, _, hs_tend⟩
  refine ⟨?_, ?_⟩
  · have hex : {K : ℕ | ∀ k ≥ K,
        aegvrStabilityPred Ω U hU.nonempty hU.isClosed hU.convex
          F_comp t₀ lam₀ β w ξ ζ ω k}.Nonempty := by
      obtain ⟨_, ⟨lam_inf, _, hlam_tend⟩, _⟩ := hlam_path ω
      have hlam_inf_pos : 0 < lam_inf := hlu_pos.trans_le (ge_of_tendsto' hlam_tend hlu)
      have hnext : Tendsto
          (fun k ↦ aegvrStep U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ (k + 1) ω)
          atTop (𝓝 lam_inf) :=
        (tendsto_add_atTop_iff_nat 1).mpr hlam_tend
      have hratio : Tendsto (fun k ↦ 1 - β - β *
          (aegvrStep U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k ω ^ 2 /
            aegvrStep U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ
              (k + 1) ω ^ 2))
          atTop (𝓝 (1 - 2 * β)) := by
        have hlim_eq : 1 - β - β * (lam_inf ^ 2 / lam_inf ^ 2) = 1 - 2 * β := by
          field_simp [hlam_inf_pos.ne']
          ring
        rw [← hlim_eq]
        exact tendsto_const_nhds.sub (tendsto_const_nhds.mul
          ((hlam_tend.pow 2).div (hnext.pow 2) (sq_pos_of_pos hlam_inf_pos).ne'))
      have hratio_ev : ∀ᶠ k in atTop, (1 - 2 * β) / 2 ≤ 1 - β - β *
          (aegvrStep U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k ω ^ 2 /
            aegvrStep U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ
              (k + 1) ω ^ 2) :=
        ((tendsto_order.mp hratio).1 ((1 - 2 * β) / 2) (by linarith)).mono fun _ h ↦ h.le
      have hw_ev : ∀ᶠ k in atTop,
          ‖aegvrT U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ (k + 1) ω -
            aegvrS U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k ω‖ ≤ w := by
        refine hA_ev.mono fun k hk ↦ ?_
        have hmemA : ω ∈ aegvrEventA U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k ↔
            w < ‖aegvrT U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ (k + 1) ω -
              aegvrS U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k ω‖ := Iff.rfl
        exact le_of_not_gt (mt hmemA.mpr hk)
      exact eventually_atTop.mp (hw_ev.and hratio_ev)
    exact Nat.sInf_mem hex
  · have hdiff_zero : Tendsto (fun k ↦
        ‖aegvrS U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k ω - t_bar ω‖)
        atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_sub_nhds_zero_iff.mpr hs_tend)
    obtain ⟨Ms, hMs⟩ := hdiff_zero.bddAbove_range
    refine ⟨max
      ‖aegvrTHalf U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ 0 ω - t_bar ω‖
      (aegvrR lam₀ β w + Ms), ?_⟩
    rintro _ ⟨k, rfl⟩
    cases k with
    | zero =>
      have h1 : Metric.infDist
          (aegvrTHalf U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ 0 ω)
          (viSolSet U (finiteSumOperator F_comp)) ≤
          ‖aegvrTHalf U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ 0 ω -
            t_bar ω‖ := by
        simpa only [dist_eq_norm] using Metric.infDist_le_dist_of_mem htb_mem
      exact h1.trans (le_max_left _ _)
    | succ r =>
      have hgap := aegvr_prediction_gap U hU.nonempty hU.isClosed hU.convex F_comp ht₀ hlam₀ hβ0 hw0
        ξ ζ (by omega : 1 ≤ r + 1) ω
      have htri : Metric.infDist
          (aegvrTHalf U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ (r + 1) ω)
          (viSolSet U (finiteSumOperator F_comp)) ≤
          aegvrR lam₀ β w + Ms := by
        have h1 : Metric.infDist
            (aegvrTHalf U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ (r + 1) ω)
            (viSolSet U (finiteSumOperator F_comp)) ≤
            ‖aegvrTHalf U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ (r + 1) ω -
              t_bar ω‖ := by
          simpa only [dist_eq_norm] using Metric.infDist_le_dist_of_mem htb_mem
        have h2 : ‖aegvrTHalf U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ (r + 1) ω -
            t_bar ω‖ ≤
            ‖aegvrTHalf U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ (r + 1) ω -
              aegvrS U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ (r + 1) ω‖ +
            ‖aegvrS U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ (r + 1) ω -
              t_bar ω‖ := by
          have hs : aegvrTHalf U hU.nonempty hU.isClosed hU.convex
              F_comp t₀ lam₀ β w ξ ζ (r + 1) ω - t_bar ω =
              (aegvrTHalf U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ (r + 1) ω -
                aegvrS U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ (r + 1) ω) +
              (aegvrS U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ (r + 1) ω -
                t_bar ω) := by
            abel
          rw [hs]
          exact norm_add_le _ _
        have h3 : ‖aegvrS U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ (r + 1) ω -
            t_bar ω‖ ≤ Ms := hMs ⟨r + 1, rfl⟩
        linarith
      exact htri.trans (le_max_right _ _)

end Lemma44

end Papers.arxiv_2610_14839
