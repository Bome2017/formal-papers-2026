module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noé Corneille, Kristin Kirchner, and Pietro
   Pezzoli Frigerio, "Convergence in Hölder norms for Markovian approximations of stochastic
   Volterra equations", arXiv:2609.17472 (v1), https://arxiv.org/abs/2609.17472. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5; see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Probability.Moments.Covariance
public import Papers.arxiv_2609_17472.MarkovianAuxSde
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Basic
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Localization
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.Process.ExitExhaustion
import TauCeti.Probability.Process.HittingTime
import TauCeti.Probability.Process.StochasticInterval

/-!
# Markovian Ornstein–Uhlenbeck Reconstruction and Closed-Form Sinc RL-fBM Covariance

This module completes the finite-dimensional Markovian Ornstein–Uhlenbeck representation of
stochastic Volterra equations with exponential-sum convolution kernels and establishes the
closed-form double-sum covariance of the calibrated sinc Riemann–Liouville fractional Brownian
motion:
1. Existence and uniqueness up to `P`-indistinguishability of `(Y, Z)` solving the coupled
   Ornstein–Uhlenbeck SDE system `IsMarkovianAuxSDE` on `[0, T]`, together with its
   variation-of-constants integral representation and linear reconstruction
   `XHat_t = X₀ + Y_t w₁ + Z_t w₂` (`IsMarkovianAuxSDE.variation_of_constants_ae_eq`,
   `exists_unique_markovianAuxSDE_and_reconstruct`,
   `markovReconstruct_indist_on_of_isMarkovianAuxSDE`).
2. Closed-form double-sum covariance identity for the calibrated sinc Riemann–Liouville
   fractional Brownian motion (`sincRlfBmIntegralCov`, `sincRlfBmClosedCov`,
   `sincRlfBmIntegralCov_eq_closedCov`, `integral_mul_sincRlfBm_eq_closedCov`,
   `covariance_sincRlfBm_eq_closedCov`) and removable-singularity limit
   `(1 - exp(-s R)) / R → s` as `R → 0` (`tendsto_one_sub_exp_neg_mul_div`,
   `tendsto_one_sub_exp_neg_mul_div_nhdsWithin_Ioi`).

## Main declarations

* `Papers.arxiv_2609_17472.exists_unique_markovianAuxSDE_and_reconstruct`
* `Papers.arxiv_2609_17472.markovReconstruct_indist_on_of_isMarkovianAuxSDE`
* `Papers.arxiv_2609_17472.IsMarkovianAuxSDE.variation_of_constants_ae_eq`
* `Papers.arxiv_2609_17472.sincRlfBmIntegralCov`, `Papers.arxiv_2609_17472.sincRlfBmClosedCov`
* `Papers.arxiv_2609_17472.sincRlfBmIntegralCov_eq_closedCov`
* `Papers.arxiv_2609_17472.integral_mul_sincRlfBm_eq_closedCov`,
  `Papers.arxiv_2609_17472.covariance_sincRlfBm_eq_closedCov`
* `Papers.arxiv_2609_17472.tendsto_one_sub_exp_neg_mul_div`,
  `Papers.arxiv_2609_17472.tendsto_one_sub_exp_neg_mul_div_nhdsWithin_Ioi`

## Source correspondence

Formalizes material from Noé Corneille, Kristin Kirchner, and Pietro Pezzoli Frigerio,
*Convergence in Hölder norms for Markovian approximations of stochastic Volterra equations*
(`arXiv:2609.17472v1`), Subsections 5.1 and 6.2:

* Proposition 5.1 — `IsMarkovianAuxSDE.variation_of_constants_ae_eq`,
  `exists_unique_markovianAuxSDE_and_reconstruct`,
  `markovReconstruct_indist_on_of_isMarkovianAuxSDE`.
* Subsection 6.2 (closed-form sinc RL-fBM covariance) — `sincRlfBmIntegralCov`,
  `sincRlfBmClosedCov`, `sincRlfBmIntegralCov_eq_closedCov`,
  `integral_mul_sincRlfBm_eq_closedCov`, `covariance_sincRlfBm_eq_closedCov`,
  `tendsto_one_sub_exp_neg_mul_div`, `tendsto_one_sub_exp_neg_mul_div_nhdsWithin_Ioi`.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_17472

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Matrix.Norms.Frobenius Real Topology

/-! ### Existence, uniqueness, and reconstruction for the Markovian auxiliary SDE -/

private lemma cont_entry {m N : ℕ} (k : Fin m) (i : Fin N) :
    Continuous fun M : Matrix (Fin m) (Fin N) ℝ ↦ M k i :=
  (continuous_apply i).comp (continuous_apply k)

private lemma intOn_Ioc {E : Type*} [NormedAddCommGroup E] {f : ℝ≥0 → E}
    (hf : Continuous f) (s : ℝ≥0) : IntegrableOn f (Set.Ioc (0 : ℝ≥0) s) nnvolume :=
  hf.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self

private lemma ae_ne_const_Ioc (s r : ℝ≥0) :
    ∀ᵐ u ∂(nnvolume.restrict (Set.Ioc (0 : ℝ≥0) s)), u ≠ r := by
  rw [ae_iff, show {u : ℝ≥0 | ¬u ≠ r} = {r} by ext u; simp]
  exact le_antisymm ((Measure.restrict_le_self _).trans_eq (by simp)) zero_le

private lemma integral_Ioo_toNNReal_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (t : ℝ≥0) (f : ℝ≥0 → E) :
    (∫ s in Set.Ioo 0 (t : ℝ), f s.toNNReal ∂volume) =
      ∫ s in Set.Ioc (0 : ℝ≥0) t, f s ∂nnvolume := by
  rw [← integral_Ioc_eq_integral_Ioo, ← map_coe_timeMeasure t,
    NNReal.isClosedEmbedding_coe.measurableEmbedding.integral_map]
  simp only [Real.toNNReal_coe, timeMeasure_def, ← nnvolume_def]

private lemma le_hittingAfter_Ici {Ω : Type*} {f : ℝ≥0 → Ω → ℝ} {c : ℝ} {u : ℝ≥0} {ω : Ω}
    (hc : Continuous (fun s ↦ f s ω)) (hu : 0 < u)
    (hle : (u : WithTop ℝ≥0) ≤ hittingAfter f (Set.Ici c) 0 ω) : f u ω ≤ c := by
  let seq (n : ℕ) : ℝ≥0 := ((n + 1 : ℝ≥0) / (n + 2 : ℝ≥0)) * u
  have hlt (n : ℕ) : seq n < u := by
    simpa only [one_mul] using mul_lt_mul_of_pos_right (show (n + 1 : ℝ≥0) / (n + 2 : ℝ≥0) < 1 by
      rw [div_lt_one (by positivity)]; exact_mod_cast Nat.lt_succ_self (n + 1)) hu
  have htend : Tendsto seq atTop (𝓝 u) := by
    rw [← NNReal.tendsto_coe]
    have h1 : Tendsto (fun n : ℕ ↦ (1 - 1 / ((n : ℝ) + 2)) * (u : ℝ)) atTop
        (𝓝 ((1 - 0) * (u : ℝ))) :=
      (tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))).mul_const (u : ℝ)
    simpa only [sub_zero, one_mul] using h1.congr fun n ↦ by
      simp only [seq, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_add, NNReal.coe_natCast,
        NNReal.coe_one, NNReal.coe_ofNat]; field_simp; ring
  exact le_of_tendsto (hc.continuousAt.tendsto.comp htend) (.of_forall fun n ↦
    le_of_lt (not_le.mp (notMem_of_lt_hittingAfter ((WithTop.coe_lt_coe.mpr (hlt n)).trans_le hle)
      zero_le)))

/-- Existence, uniqueness up to `P`-indistinguishability, and linear reconstruction for the coupled
Markovian Ornstein–Uhlenbeck auxiliary SDE system (`IsMarkovianAuxSDE`) associated with a
continuous convolution stochastic Volterra process whose drift and diffusion kernels are finite
exponential sums `markovApproxKernel w₁ ρ₁` and `markovApproxKernel w₂ ρ₂`. -/
theorem exists_unique_markovianAuxSDE_and_reconstruct {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {m d N₁ N₂ : ℕ} {W : Fin d → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hWc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    (hnull : ∀ s : Set Ω, P s = 0 → MeasurableSet[ℱ 0] s)
    {X₀ : Ω → EuclideanSpace ℝ (Fin m)} {b : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {σ : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin d) ℝ} {L : ℝ}
    (hLip : HasLipschitzSVECoeffs b σ L) (w₁ ρ₁ : Fin N₁ → ℝ) (w₂ ρ₂ : Fin N₂ → ℝ) (T : ℝ≥0)
    {XHat : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    (hXHat : IsContinuousConvSVE hW X₀ b σ (markovApproxKernel w₁ ρ₁)
      (markovApproxKernel w₂ ρ₂) XHat) :
    ∃ (Y : ℝ≥0 → Ω → Matrix (Fin m) (Fin N₁) ℝ) (Z : ℝ≥0 → Ω → Matrix (Fin m) (Fin N₂) ℝ),
      Y 0 = 0 ∧ Z 0 = 0 ∧
      IsMarkovianAuxSDE hW X₀ b σ w₁ ρ₁ w₂ ρ₂ T Y Z ∧
      (∀ᵐ ω ∂P, ∀ t ∈ Set.Icc (0 : ℝ≥0) T, XHat t ω = markovReconstruct X₀ w₁ w₂ Y Z t ω) ∧
      ∀ (Y' : ℝ≥0 → Ω → Matrix (Fin m) (Fin N₁) ℝ) (Z' : ℝ≥0 → Ω → Matrix (Fin m) (Fin N₂) ℝ),
        IsMarkovianAuxSDE hW X₀ b σ w₁ ρ₁ w₂ ρ₂ T Y' Z' →
        ∀ᵐ ω ∂P, ∀ t ∈ Set.Icc (0 : ℝ≥0) T, Y' t ω = Y t ω ∧ Z' t ω = Z t ω := by
  have := hW.isProbabilityMeasure
  obtain ⟨_, _, _, _, hX₀, hXHat_ad, hXHat_cont, hXHat_eq⟩ :=
    isContinuousSVE_iff.mp (isContinuousConvSVE_iff.mp hXHat).2.2
  have hXHat_pred := hXHat_ad.stronglyAdapted.isStronglyPredictable_of_continuous hXHat_cont
  have hcv (k : Fin m) : Continuous fun v : EuclideanSpace ℝ (Fin m) ↦ v k :=
    (EuclideanSpace.proj k).continuous
  let Y : ℝ≥0 → Ω → Matrix (Fin m) (Fin N₁) ℝ := fun t ω ↦ Matrix.of fun k i ↦
    Real.exp (-ρ₁ i * (t : ℝ)) *
      ∫ s in Set.Ioc (0 : ℝ≥0) t, Real.exp (ρ₁ i * (s : ℝ)) * b (XHat s ω) k ∂nnvolume
  have hY0 : Y 0 = 0 := by ext ω k i; simp [Y]
  have hY_cont : ∀ ω, Continuous (fun t ↦ Y t ω) := fun ω ↦
    continuous_pi fun k ↦ continuous_pi fun i ↦
      (Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).mul
        (continuous_integral_Ioc_of_forall_integrable fun S ↦ intOn_Ioc
          ((Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).mul
            (((hcv k).comp hLip.continuous_drift).comp (hXHat_cont ω))) S)
  have hY_ad : Adapted ℱ Y := fun t ↦ by
    have hki (k : Fin m) (i : Fin N₁) : Measurable[ℱ t] (fun ω ↦ Y t ω k i) := by
      have hpred : IsStronglyPredictable ℱ
          (fun s ω ↦ Real.exp (ρ₁ i * (s : ℝ)) * b (XHat s ω) k) :=
        (((Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).measurable.comp
          ℱ.measurable_fst_predictable).stronglyMeasurable).mul
          (((hcv k).comp hLip.continuous_drift).comp_stronglyMeasurable hXHat_pred)
      exact measurable_const.mul
        ((isStronglyPredictable_integral_Ioc hpred).stronglyAdapted t).measurable
    let _ : MeasurableSpace Ω := ℱ t
    exact measurable_pi_iff.mpr fun k ↦ measurable_pi_iff.mpr fun i ↦ hki k i
  let Ψ_exp (k : Fin m) (n : Fin N₂) (j : Fin d) (s : ℝ≥0) (ω : Ω) : ℝ :=
    Real.exp (ρ₂ n * (s : ℝ)) * σ (XHat s ω) k j
  have hΨ_loc (k : Fin m) (n : Fin N₂) (j : Fin d) :=
    locallyBrownianIntegrable_predictableVersion_of_continuous
      (hW.coord_isFilteredPreBrownianReal j) (hWc j) (Φ := Ψ_exp k n j)
      (fun u ↦ measurable_const.mul
        (((cont_entry k j).comp hLip.continuous_diffusion).measurable.comp (hXHat_ad u)))
      (fun ω ↦ (Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).mul
        (((cont_entry k j).comp hLip.continuous_diffusion).comp (hXHat_cont ω)))
  let M_raw (k : Fin m) (n : Fin N₂) := multiLocalItoIntegral hW (fun j ↦ Ψ_exp k n j)
  let G_good : Set Ω := {ω | ∀ (k : Fin m) (n : Fin N₂),
    Continuous (fun t ↦ M_raw k n t ω) ∧ M_raw k n 0 ω = 0}
  have hG_ae : ∀ᵐ ω ∂P, ω ∈ G_good := by
    filter_upwards [ae_all_iff.mpr fun k ↦ ae_all_iff.mpr fun n ↦
        hW.ae_continuous_multiLocalItoIntegral hWc (fun j ↦ (hΨ_loc k n j).1),
      ae_all_iff.mpr fun k ↦ ae_all_iff.mpr fun n ↦
        hW.multiLocalItoIntegral_zero_time_ae_eq hWc (fun j ↦ (hΨ_loc k n j).1)]
      with ω hc hz k n; exact ⟨hc k n, hz k n⟩
  have hG_m0 : MeasurableSet[ℱ 0] G_good := by
    simpa only [compl_compl] using (hnull G_goodᶜ (ae_iff.mp hG_ae)).compl
  let Z : ℝ≥0 → Ω → Matrix (Fin m) (Fin N₂) ℝ := fun t ω ↦ Matrix.of fun k n ↦
    G_good.indicator (fun ω' ↦ Real.exp (-ρ₂ n * (t : ℝ)) * M_raw k n t ω') ω
  have hZ0 : Z 0 = 0 := by
    ext ω k n; dsimp only [Z, Matrix.of_apply, Pi.zero_apply, Matrix.zero_apply]
    by_cases hω : ω ∈ G_good
    · rw [Set.indicator_of_mem hω, (hω k n).2, mul_zero]
    · exact Set.indicator_of_notMem hω _
  have hZ_cont : ∀ ω, Continuous (fun t ↦ Z t ω) := fun ω ↦
    continuous_pi fun k ↦ continuous_pi fun n ↦ by
      dsimp only [Z, Matrix.of_apply]
      by_cases hω : ω ∈ G_good
      · simp_rw [Set.indicator_of_mem hω]
        exact (Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).mul
          (hω k n).1
      · simp_rw [Set.indicator_of_notMem hω]; exact continuous_const
  have hZ_ad : Adapted ℱ Z := fun t ↦ by
    let _ : MeasurableSpace Ω := ℱ t
    exact measurable_pi_iff.mpr fun k ↦ measurable_pi_iff.mpr fun n ↦
      (measurable_const.mul ((hW.isStronglyPredictable_multiLocalItoIntegral
        (fun j ↦ Ψ_exp k n j)).stronglyAdapted t).measurable).indicator (ℱ.mono zero_le _ hG_m0)
  have hker_cont {N : ℕ} (w ρ : Fin N → ℝ) : Continuous (markovApproxKernel w ρ) := by
    rw [markovApproxKernel_def]
    exact continuous_finsetSum Finset.univ fun i _ ↦
      continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have hrecon_pt (t : ℝ≥0) : XHat t =ᵐ[P] markovReconstruct X₀ w₁ w₂ Y Z t := by
    have hdrift (ω : Ω) (k : Fin m) :
        (sveDriftIntegral (convVolterraKernel (markovApproxKernel w₁ ρ₁)) b XHat t ω) k =
          ∑ i : Fin N₁, Y t ω k i * w₁ i := by
      rw [sveDriftIntegral_apply, show (∫ u in Set.Ioo 0 (t : ℝ),
            convVolterraKernel (markovApproxKernel w₁ ρ₁) (t : ℝ) u • b (XHat u.toNNReal ω)) =
          ∫ s in Set.Ioc (0 : ℝ≥0) t,
            convVolterraKernel (markovApproxKernel w₁ ρ₁) (t : ℝ) (s : ℝ) •
              b (XHat s ω) ∂nnvolume by
          rw [← integral_Ioo_toNNReal_eq t (fun s ↦ convVolterraKernel (markovApproxKernel w₁ ρ₁)
            (t : ℝ) (s : ℝ) • b (XHat s ω))]
          exact setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by
            rw [Real.coe_toNNReal u hu.1.le]]
      have hint_v : IntegrableOn (fun s : ℝ≥0 ↦ convVolterraKernel (markovApproxKernel w₁ ρ₁)
          (t : ℝ) (s : ℝ) • b (XHat s ω)) (Set.Ioc (0 : ℝ≥0) t) nnvolume := by
        have hc : Continuous fun s : ℝ≥0 ↦
            markovApproxKernel w₁ ρ₁ ((t : ℝ) - (s : ℝ)) • b (XHat s ω) :=
          ((hker_cont w₁ ρ₁).comp (continuous_const.sub NNReal.continuous_coe)).smul
            (hLip.continuous_drift.comp (hXHat_cont ω))
        refine (intOn_Ioc hc t).congr ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_ne_const_Ioc t t] with s hs hst
        simp [convVolterraKernel_apply, s.coe_nonneg,
          NNReal.coe_lt_coe.mpr (lt_of_le_of_ne hs.2 hst)]
      have hproj := (EuclideanSpace.proj (𝕜 := ℝ) k).integral_comp_comm hint_v
      change (EuclideanSpace.proj (𝕜 := ℝ) k) (∫ s in Set.Ioc (0 : ℝ≥0) t,
        convVolterraKernel (markovApproxKernel w₁ ρ₁) (t : ℝ) (s : ℝ) •
          b (XHat s ω) ∂nnvolume) = _
      rw [← hproj]
      have hint_i (i : Fin N₁) : IntegrableOn (fun s : ℝ≥0 ↦
          w₁ i * Real.exp (-ρ₁ i * ((t : ℝ) - (s : ℝ))) * b (XHat s ω) k)
          (Set.Ioc (0 : ℝ≥0) t) nnvolume := intOn_Ioc ((continuous_const.mul
        (Real.continuous_exp.comp
          (continuous_const.mul (continuous_const.sub NNReal.continuous_coe)))).mul
        (((hcv k).comp hLip.continuous_drift).comp (hXHat_cont ω))) t
      have hae : (fun s : ℝ≥0 ↦ (convVolterraKernel (markovApproxKernel w₁ ρ₁) (t : ℝ) (s : ℝ) •
            b (XHat s ω)) k) =ᵐ[nnvolume.restrict (Set.Ioc (0 : ℝ≥0) t)]
          fun s : ℝ≥0 ↦
            ∑ i : Fin N₁, w₁ i * Real.exp (-ρ₁ i * ((t : ℝ) - (s : ℝ))) * b (XHat s ω) k :=
        ((ae_restrict_mem measurableSet_Ioc).and (ae_ne_const_Ioc t t)).mono fun s ⟨hs, hst⟩ ↦ by
          simp [convVolterraKernel_apply, s.coe_nonneg,
            NNReal.coe_lt_coe.mpr (lt_of_le_of_ne hs.2 hst),
            markovApproxKernel_apply, Finset.sum_mul]
      change (∫ s in Set.Ioc (0 : ℝ≥0) t, (convVolterraKernel (markovApproxKernel w₁ ρ₁)
        (t : ℝ) (s : ℝ) • b (XHat s ω)) k ∂nnvolume) = _
      rw [integral_congr_ae hae, integral_finsetSum Finset.univ fun i _ ↦ hint_i i]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [Y, Matrix.of_apply]
      rw [mul_comm (Real.exp (-ρ₁ i * (t : ℝ)) * _), ← mul_assoc, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
      rw [show Real.exp (-ρ₁ i * ((t : ℝ) - (s : ℝ))) =
        Real.exp (-ρ₁ i * (t : ℝ)) * Real.exp (ρ₁ i * (s : ℝ)) by
          rw [← Real.exp_add]; congr 1; ring]
      ring
    have hstoch (k : Fin m) :
        (fun ω ↦ localVolterraStochIntegral hW (convVolterraKernel (markovApproxKernel w₂ ρ₂))
            (fun u ω' ↦ σ (XHat u ω')) t ω k) =ᵐ[P] fun ω ↦ ∑ n : Fin N₂, Z t ω k n * w₂ n := by
      have hcoord (j : Fin d) :
          (hW.coord_isFilteredPreBrownianReal j).localItoIntegral (predictableVersion ℱ P
            fun u ω' ↦ if (u : ℝ) ∈ Set.Ioc 0 (t : ℝ) then
              convVolterraKernel (markovApproxKernel w₂ ρ₂) (t : ℝ) (u : ℝ) * σ (XHat u ω') k j
            else 0) t =ᵐ[P] fun ω ↦ ∑ n : Fin N₂, (w₂ n * Real.exp (-ρ₂ n * (t : ℝ))) *
              (hW.coord_isFilteredPreBrownianReal j).localItoIntegral (Ψ_exp k n j) t ω := by
        let B := hW.coord_isFilteredPreBrownianReal j
        let Φ_t : ℝ≥0 → Ω → ℝ := fun u ω' ↦ if (u : ℝ) ∈ Set.Ioc 0 (t : ℝ) then
          convVolterraKernel (markovApproxKernel w₂ ρ₂) (t : ℝ) (u : ℝ) * σ (XHat u ω') k j else 0
        let Ψ_sum : ℝ≥0 → Ω → ℝ := fun u ω' ↦
          ∑ n : Fin N₂, (w₂ n * Real.exp (-ρ₂ n * (t : ℝ))) * Ψ_exp k n j u ω'
        let Ψ_cut : ℝ≥0 → Ω → ℝ := fun u ω' ↦ if u ≤ t then Ψ_sum u ω' else 0
        have hfin (s : Finset (Fin N₂)) :
            LocallyBrownianIntegrable ℱ P
                (fun u ω' ↦ ∑ n ∈ s, (w₂ n * Real.exp (-ρ₂ n * (t : ℝ))) * Ψ_exp k n j u ω') ∧
              B.localItoIntegral
                (fun u ω' ↦ ∑ n ∈ s, (w₂ n * Real.exp (-ρ₂ n * (t : ℝ))) * Ψ_exp k n j u ω') t
                  =ᵐ[P] fun ω ↦ ∑ n ∈ s, (w₂ n * Real.exp (-ρ₂ n * (t : ℝ))) *
                    B.localItoIntegral (Ψ_exp k n j) t ω := by
          induction s using Finset.induction_on with
          | empty =>
            simpa only [Finset.sum_empty] using
              ⟨(locallyBrownianIntegrable_const_iff (P := P)).mpr stronglyMeasurable_const,
                (B.localItoIntegral_zero_indist (hWc j)).ae_eq_eval t⟩
          | insert x s hx ih =>
            have ht' := (hΨ_loc k x j).1.const_mul (w₂ x * Real.exp (-ρ₂ x * (t : ℝ)))
            rw [show (fun u ω' ↦
                  ∑ n ∈ insert x s, (w₂ n * Real.exp (-ρ₂ n * (t : ℝ))) * Ψ_exp k n j u ω') =
                (fun u ω' ↦ (w₂ x * Real.exp (-ρ₂ x * (t : ℝ))) * Ψ_exp k x j u ω') +
                  fun u ω' ↦ ∑ n ∈ s, (w₂ n * Real.exp (-ρ₂ n * (t : ℝ))) * Ψ_exp k n j u ω' by
                ext u ω'; simp [Finset.sum_insert hx]]
            refine ⟨ht'.add ih.1, ?_⟩
            filter_upwards [(B.localItoIntegral_add_indist (hWc j) ht' ih.1).ae_eq_eval t,
              (B.localItoIntegral_const_mul_indist (hWc j) _ (hΨ_loc k x j).1).ae_eq_eval t, ih.2]
              with ω e1 e2 e3
            dsimp only [Pi.add_apply] at e1; rw [e1, e2, e3, Finset.sum_insert hx]
        have hΨ_sum_loc : LocallyBrownianIntegrable ℱ P Ψ_sum := (hfin Finset.univ).1
        have hΨ_cut : LocallyBrownianIntegrable ℱ P Ψ_cut := hΨ_sum_loc.ite_le_const t
        have hΦ_prog : IsStronglyProgressive ℱ Φ_t := fun S ↦ by
          let _ : MeasurableSpace (Set.Iic S × Ω) := MeasurableSpace.prod inferInstance (ℱ S)
          have hcoe : Measurable fun p : Set.Iic S × Ω ↦ (p.1.1 : ℝ) :=
            NNReal.continuous_coe.measurable.comp (measurable_subtype_coe.comp measurable_fst)
          exact StronglyMeasurable.ite (hcoe measurableSet_Ioc)
            ((((isVolterraKernel_convVolterraKernel (hker_cont w₂ ρ₂).measurable
              Set.univ).1.of_uncurry_left.comp hcoe).stronglyMeasurable).mul
                (((cont_entry k j).comp hLip.continuous_diffusion).comp_stronglyMeasurable
                  (hXHat_pred.isStronglyProgressive S))) stronglyMeasurable_const
        have hpred_eq (S : ℝ≥0) : Function.uncurry (predictableVersion ℱ P Φ_t)
            =ᵐ[(timeMeasure S).prod P] Function.uncurry Ψ_cut := by
          refine (predictableVersion_ae_prod hΦ_prog S).trans ?_
          have hne : ∀ᵐ u ∂timeMeasure S, u ∈ Set.Ioc 0 S ∧ u ≠ t := by
            rw [timeMeasure_def, ← nnvolume_def]
            exact (ae_restrict_mem measurableSet_Ioc).and (ae_ne_const_Ioc S t)
          refine (Measure.quasiMeasurePreserving_fst.ae hne).mono fun p ⟨huS, hut⟩ ↦ ?_
          dsimp only [Function.uncurry, Φ_t, Ψ_cut, Ψ_sum, Ψ_exp]
          by_cases hle : p.1 ≤ t
          · have hlt : (p.1 : ℝ) < (t : ℝ) := NNReal.coe_lt_coe.mpr (lt_of_le_of_ne hle hut)
            rw [ite_eq_left ⟨NNReal.coe_pos.mpr huS.1, hlt.le⟩, ite_eq_left hle,
              convVolterraKernel_apply, ite_eq_left ⟨p.1.coe_nonneg, hlt⟩,
              markovApproxKernel_apply, Finset.sum_mul]
            refine Finset.sum_congr rfl fun n _ ↦ ?_
            rw [show Real.exp (-ρ₂ n * ((t : ℝ) - (p.1 : ℝ))) =
              Real.exp (-ρ₂ n * (t : ℝ)) * Real.exp (ρ₂ n * (p.1 : ℝ)) by
                rw [← Real.exp_add]; congr 1; ring]
            ring
          · rw [ite_eq_right (fun hm ↦ hle (NNReal.coe_le_coe.mp hm.2)), ite_eq_right hle]
        have hp_loc :=
          hΨ_cut.congr_prod (isStronglyPredictable_predictableVersion ℱ P Φ_t) fun S ↦ by
            rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def]; exact (hpred_eq S).symm
        have hcongr := (B.localItoIntegral_congr_indist (hWc j) hp_loc hΨ_cut.isStronglyPredictable
          fun S ↦ by
            have hswap := Measure.ae_ae_of_ae_prod
              ((Measure.measurePreserving_swap (μ := P)
                (ν := timeMeasure S)).quasiMeasurePreserving.ae_eq_comp (hpred_eq S))
            simpa [Function.uncurry, timeMeasure_def, ← nnvolume_def] using hswap).ae_eq_eval t
        have hstop := (B.stoppedProcess_localItoIntegral_indist (hWc j) hΨ_sum_loc
          (isStoppingTime_const ℱ t)).ae_eq_eval t
        filter_upwards [hcongr, hstop, (hfin Finset.univ).2] with ω e1 e2 e3
        have e2' : B.localItoIntegral Ψ_sum t ω = B.localItoIntegral Ψ_cut t ω := by
          have hst := stoppedProcess_eq_of_le (u := B.localItoIntegral Ψ_sum)
            (τ := fun _ : Ω ↦ (t : WithTop ℝ≥0)) (i := t) (ω := ω) le_rfl
          simpa only [hst, WithTop.coe_le_coe] using e2
        exact e1.trans (e2'.symm.trans e3)
      filter_upwards [hG_ae, ae_all_iff.mpr hcoord] with ω hω hj
      simp only [localVolterraStochIntegral_apply, multiLocalItoIntegral_apply]
      rw [Finset.sum_congr rfl fun j _ ↦ hj j, Finset.sum_comm]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      dsimp only [Z, Matrix.of_apply, M_raw]
      rw [Set.indicator_of_mem hω, multiLocalItoIntegral_apply, ← Finset.mul_sum]; ring
    filter_upwards [hXHat_eq t, ae_all_iff.mpr hstoch] with ω hω hs
    ext k; simpa only [PiLp.add_apply, markovReconstruct_apply, hdrift ω k, hs k] using
      congrArg (fun v : EuclideanSpace ℝ (Fin m) ↦ v k) hω
  have hrecon_all : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, XHat t ω = markovReconstruct X₀ w₁ w₂ Y Z t ω :=
    (indist_iff_forall_ae_eq (.of_forall hXHat_cont)
      (.of_forall fun ω ↦ continuous_markovReconstruct X₀ w₁ w₂ (hY_cont ω) (hZ_cont ω))).mpr
      hrecon_pt
  have hSDE : IsMarkovianAuxSDE hW X₀ b σ w₁ ρ₁ w₂ ρ₂ T Y Z := by
    rw [isMarkovianAuxSDE_iff]
    refine ⟨hY_ad, hZ_ad, hY_cont, hZ_cont, fun t _ ↦ ⟨fun i k ↦ ?_, fun n k ↦ ?_⟩⟩
    · filter_upwards [hrecon_all] with ω hω
      rw [setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by rw [← hω s.toNNReal],
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le t.coe_nonneg]
      let f_b (s : ℝ) : ℝ := Real.exp (ρ₁ i * s) * b (XHat s.toNNReal ω) k
      have hfb : Continuous f_b := (Real.continuous_exp.comp (continuous_const.mul
        continuous_id)).mul (((hcv k).comp hLip.continuous_drift).comp
          ((hXHat_cont ω).comp continuous_real_toNNReal))
      let F (r : ℝ) : ℝ := Real.exp (-ρ₁ i * r) * ∫ s in (0 : ℝ)..r, f_b s
      have hFeq (r : ℝ) (hr : 0 ≤ r) : F r = Y r.toNNReal ω k i := by
        dsimp only [F, Y, Matrix.of_apply]
        rw [Real.coe_toNNReal r hr, intervalIntegral.integral_of_le hr,
          integral_Ioc_eq_integral_Ioo,
          ← integral_Ioo_toNNReal_eq r.toNNReal
            (fun s ↦ Real.exp (ρ₁ i * (s : ℝ)) * b (XHat s ω) k),
          Real.coe_toNNReal r hr]
        exact congrArg _ (setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
          dsimp only [f_b]; rw [Real.coe_toNNReal s hs.1.le])
      have hd (r : ℝ) : HasDerivAt F (-ρ₁ i * F r + b (XHat r.toNNReal ω) k) r := by
        have hd1 : HasDerivAt (fun x : ℝ ↦ Real.exp (-ρ₁ i * x))
            (-ρ₁ i * Real.exp (-ρ₁ i * r)) r := by
          simpa [mul_comm] using ((hasDerivAt_id r).const_mul (-ρ₁ i)).exp
        have hd2 : HasDerivAt (fun x : ℝ ↦ ∫ s in (0 : ℝ)..x, f_b s) (f_b r) r :=
          intervalIntegral.integral_hasDerivAt_right (hfb.intervalIntegrable 0 r)
            (hfb.stronglyMeasurableAtFilter volume (𝓝 r)) hfb.continuousAt
        refine (hd1.mul hd2).congr_deriv ?_
        dsimp only [F, f_b]
        have hexp : Real.exp (-ρ₁ i * r) * Real.exp (ρ₁ i * r) = 1 := by
          rw [← Real.exp_add]; simp
        linear_combination (b (XHat r.toNNReal ω) k) * hexp
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := (t : ℝ))
        (fun r _ ↦ hd r) (((continuous_const.mul ((Real.continuous_exp.comp (continuous_const.mul
          continuous_id)).mul (intervalIntegral.continuous_primitive
            (fun a b ↦ hfb.intervalIntegrable a b) 0))).add
          (((hcv k).comp hLip.continuous_drift).comp
            ((hXHat_cont ω).comp continuous_real_toNNReal))).intervalIntegrable 0 _)
      rw [show F 0 = 0 by simp [F], sub_zero, hFeq (t : ℝ) t.coe_nonneg, Real.toNNReal_coe] at hftc
      rw [← hftc]; exact intervalIntegral.integral_congr fun r hr ↦ by
        rw [Set.uIcc_of_le t.coe_nonneg] at hr; rw [hFeq r hr.1]
    · have hK_eq (K : ℕ) : ∀ᵐ ω ∂P,
          (t : WithTop ℝ≥0) <
            hittingAfter (fun s ω' ↦ ‖XHat s ω'‖) (Set.Ici ((K : ℝ) + 1)) 0 ω →
            Z t ω k n = (∫ s in Set.Ioo 0 (t : ℝ), -ρ₂ n * Z s.toNNReal ω k n ∂volume) +
              multiLocalItoIntegral hW (fun j ↦ predictableVersion ℱ P
                (fun s ω' ↦ σ (markovReconstruct X₀ w₁ w₂ Y Z s ω') k j)) t ω := by
        let τ := hittingAfter (fun s ω' ↦ ‖XHat s ω'‖) (Set.Ici ((K : ℝ) + 1)) 0
        have hτ_ad : Adapted ℱ (fun s ω' ↦ ‖XHat s ω'‖) := fun s ↦
          continuous_norm.measurable.comp (hXHat_ad s)
        have hτ : IsStoppingTime ℱ τ :=
          hτ_ad.isStoppingTime_hittingAfter_of_isClosed (fun ω ↦ (hXHat_cont ω).norm) isClosed_Ici 0
        let Ψ_K (j : Fin d) (u : ℝ≥0) (ω : Ω) : ℝ :=
          if (u : WithTop ℝ≥0) ≤ τ ω then σ (XHat u ω) k j else 0
        have hΨK (j : Fin d) : BrownianIntegrable ℱ P (Ψ_K j) := by
          have hσ_pred : IsStronglyPredictable ℱ (fun u ω ↦ σ (XHat u ω) k j) :=
            ((cont_entry k j).comp hLip.continuous_diffusion).comp_stronglyMeasurable hXHat_pred
          have hpred : IsStronglyPredictable ℱ (Ψ_K j) := hσ_pred.ite_le hτ
          refine ⟨hpred, fun S ↦ ?_⟩
          rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def]
          have hfst : ∀ᵐ p ∂((timeMeasure S).prod P), 0 < p.1 :=
            Measure.quasiMeasurePreserving_fst.ae (by
              rw [timeMeasure_def]
              exact (ae_restrict_mem measurableSet_Ioc).mono fun _ hu ↦ hu.1)
          refine MemLp.of_bound (hpred.mono ℱ.predictable_le_prod).aestronglyMeasurable
            (‖σ 0‖ + L * ((K : ℝ) + 1)) (hfst.mono fun p hp ↦ ?_)
          dsimp only [Function.uncurry, Ψ_K]; split_ifs with hle
          · calc ‖σ (XHat p.1 p.2) k j‖
                ≤ ‖σ (XHat p.1 p.2)‖ :=
                  Matrix.norm_apply_le_frobenius_norm (σ (XHat p.1 p.2)) k j
              _ ≤ ‖σ 0‖ + L * ‖XHat p.1 p.2‖ := hLip.norm_diffusion_le _
              _ ≤ ‖σ 0‖ + L * ((K : ℝ) + 1) := by
                nlinarith [hLip.pos, le_hittingAfter_Ici (hXHat_cont p.2).norm hp hle]
          · rw [norm_zero]
            exact add_nonneg (norm_nonneg _) (mul_nonneg hLip.pos.le (by positivity))
        obtain ⟨hHK, hibp⟩ := exp_neg_mul_indepMultiIto_ae_eq hW hWc hΨK (ρ₂ n) t
        have hM_eq : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, (s : WithTop ℝ≥0) ≤ τ ω →
            M_raw k n s ω =
              indepMultiIto hW (fun j u ω' ↦ Real.exp (ρ₂ n * (u : ℝ)) * Ψ_K j u ω') s ω := by
          have h1 :=
            hW.stoppedProcess_multiLocalItoIntegral_indist hWc (fun j ↦ (hΨ_loc k n j).1) hτ
          rw [show (fun (j : Fin d) (u : ℝ≥0) (ω' : Ω) ↦
                if (u : WithTop ℝ≥0) ≤ τ ω' then Ψ_exp k n j u ω' else 0) =
              fun (j : Fin d) (u : ℝ≥0) (ω' : Ω) ↦ Real.exp (ρ₂ n * (u : ℝ)) * Ψ_K j u ω' by
              ext j u ω'; dsimp only [Ψ_exp, Ψ_K]; split_ifs <;> ring] at h1
          filter_upwards [h1, hW.multiLocalItoIntegral_eq_indepMultiIto_indist hWc hHK]
            with ω e1 e2 s hs
          have e1' := e1 s; rw [stoppedProcess_eq_of_le hs] at e1'; exact e1'.trans (e2 s)
        have hloc_r : ∀ᵐ ω ∂P, (t : WithTop ℝ≥0) < τ ω → multiLocalItoIntegral hW
            (fun j ↦ predictableVersion ℱ P
              (fun s ω' ↦ σ (markovReconstruct X₀ w₁ w₂ Y Z s ω') k j))
            t ω = indepMultiIto hW Ψ_K t ω := by
          have hc (j : Fin d) : ∀ᵐ ω ∂P, (t : WithTop ℝ≥0) < τ ω →
              (hW.coord_isFilteredPreBrownianReal j).localItoIntegral (predictableVersion ℱ P
                (fun s ω' ↦ σ (markovReconstruct X₀ w₁ w₂ Y Z s ω') k j)) t ω =
                (hW.coord_isFilteredPreBrownianReal j).itoIntegral (Ψ_K j) t ω := by
            let B := hW.coord_isFilteredPreBrownianReal j
            have hΦr := locallyBrownianIntegrable_predictableVersion_of_continuous B (hWc j)
              (Φ := fun s ω' ↦ σ (markovReconstruct X₀ w₁ w₂ Y Z s ω') k j)
              (fun u ↦ ((cont_entry k j).comp hLip.continuous_diffusion).measurable.comp
                (adapted_markovReconstruct hX₀ w₁ w₂ hY_ad hZ_ad u))
              (fun ω ↦ ((cont_entry k j).comp hLip.continuous_diffusion).comp
                (continuous_markovReconstruct X₀ w₁ w₂ (hY_cont ω) (hZ_cont ω)))
            filter_upwards [hΦr.2.2.ae_eq_eval t,
              B.localItoIntegral_eq_itoIntegral_on_event_ae (hWc j) hΦr.1 (hΨK j) t, hrecon_all]
              with ω e1 e2 hrec hlt
            rw [e1]; exact e2 fun s hs ↦ by
              dsimp only [Ψ_K]
              rw [ite_eq_left ((WithTop.coe_le_coe.mpr hs.2).trans hlt.le), hrec s]
          filter_upwards [ae_all_iff.mpr hc] with ω hω hlt
          simp only [multiLocalItoIntegral_apply, indepMultiIto_apply]
          exact Finset.sum_congr rfl fun j _ ↦ hω j hlt
        filter_upwards [hG_ae, hibp, hM_eq, hloc_r] with ω hω hibp_ω hM_ω hloc_ω hlt
        rw [integral_Ioo_toNNReal_eq t (fun s ↦ -ρ₂ n * Z s ω k n), hloc_ω hlt,
          show Z t ω k n = Real.exp (-ρ₂ n * (t : ℝ)) * M_raw k n t ω by
            dsimp [Z]; exact Set.indicator_of_mem hω _,
          hM_ω t hlt.le, hibp_ω]
        congr 1; refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
        rw [show Z s ω k n = Real.exp (-ρ₂ n * (s : ℝ)) * M_raw k n s ω by
          dsimp [Z]; exact Set.indicator_of_mem hω _,
          hM_ω s ((WithTop.coe_le_coe.mpr hs.2).trans hlt.le)]; ring
      filter_upwards [ae_all_iff.mpr hK_eq] with ω hω
      obtain ⟨K, hK⟩ := (Continuous.eventually_lt_hittingAfter_compl (X := fun s ω' ↦ ‖XHat s ω'‖)
        (ω := ω) (hXHat_cont ω).norm (U := fun K : ℕ ↦ Set.Iio ((K : ℝ) + 1)) (fun _ ↦ isOpen_Iio)
        (fun _ _ hmn _ hx ↦ lt_of_lt_of_le hx (by gcongr))
        (fun s ↦ by
          obtain ⟨K, hK⟩ := exists_nat_gt ‖XHat s ω‖
          exact ⟨K, by change ‖XHat s ω‖ < (K : ℝ) + 1; linarith⟩)
        t).exists
      rw [Set.compl_Iio] at hK; exact hω K hK
  exact ⟨Y, Z, hY0, hZ0, hSDE, hrecon_all.mono fun ω hω t _ ↦ hω t,
    fun Y' Z' hSDE' ↦ hSDE'.indist_on_of_hasLipschitzSVECoeffs hWc hX₀ hLip hSDE⟩

/-- Every continuous solution `(Y, Z)` of the coupled Markovian Ornstein–Uhlenbeck auxiliary SDE
system `IsMarkovianAuxSDE` on `[0, T]` reconstructs the convolution SVE solution `XHat` via
`XHat_t = X₀ + Y_t w₁ + Z_t w₂` up to `P`-indistinguishability on `[0, T]`. -/
theorem markovReconstruct_indist_on_of_isMarkovianAuxSDE {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {m d N₁ N₂ : ℕ} {W : Fin d → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hWc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    (hnull : ∀ s : Set Ω, P s = 0 → MeasurableSet[ℱ 0] s)
    {X₀ : Ω → EuclideanSpace ℝ (Fin m)} {b : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {σ : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin d) ℝ} {L : ℝ}
    (hLip : HasLipschitzSVECoeffs b σ L) {w₁ ρ₁ : Fin N₁ → ℝ} {w₂ ρ₂ : Fin N₂ → ℝ} {T : ℝ≥0}
    {XHat : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    (hXHat : IsContinuousConvSVE hW X₀ b σ (markovApproxKernel w₁ ρ₁)
      (markovApproxKernel w₂ ρ₂) XHat)
    {Y : ℝ≥0 → Ω → Matrix (Fin m) (Fin N₁) ℝ} {Z : ℝ≥0 → Ω → Matrix (Fin m) (Fin N₂) ℝ}
    (hSDE : IsMarkovianAuxSDE hW X₀ b σ w₁ ρ₁ w₂ ρ₂ T Y Z) :
    ∀ᵐ ω ∂P, ∀ t ∈ Set.Icc (0 : ℝ≥0) T, XHat t ω = markovReconstruct X₀ w₁ w₂ Y Z t ω := by
  obtain ⟨Y₀, Z₀, -, -, -, hrec, huniq⟩ :=
    exists_unique_markovianAuxSDE_and_reconstruct hW hWc hnull hLip w₁ ρ₁ w₂ ρ₂ T hXHat
  filter_upwards [hrec, huniq Y Z hSDE] with ω h1 h2 t ht
  rw [h1 t ht, markovReconstruct_def, markovReconstruct_def, (h2 t ht).1, (h2 t ht).2]

/-- Variation-of-constants integral representation on `[0, T]` for any continuous solution `(Y, Z)`
of the coupled Markovian Ornstein–Uhlenbeck auxiliary SDE system `IsMarkovianAuxSDE`: each column
`Y_t^i` equals `∫_0^t exp(-ρ_{1,i}(t - s)) b(X₀ + Y_s w₁ + Z_s w₂) ds` `P`-a.s., and each column
`Z_t^n` equals `∫_0^t exp(-ρ_{2,n}(t - s)) σ(X₀ + Y_s w₁ + Z_s w₂) dW_s` `P`-a.s. -/
theorem IsMarkovianAuxSDE.variation_of_constants_ae_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {m d N₁ N₂ : ℕ} {W : Fin d → ℝ≥0 → Ω → ℝ}
    {hW : IsFilteredIndepPreBrownian ℱ W P} (hWc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {X₀ : Ω → EuclideanSpace ℝ (Fin m)} (hX₀ : Measurable[ℱ 0] X₀)
    {b : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {σ : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin d) ℝ} {L : ℝ}
    (hLip : HasLipschitzSVECoeffs b σ L) {w₁ ρ₁ : Fin N₁ → ℝ} {w₂ ρ₂ : Fin N₂ → ℝ} {T : ℝ≥0}
    {Y : ℝ≥0 → Ω → Matrix (Fin m) (Fin N₁) ℝ} {Z : ℝ≥0 → Ω → Matrix (Fin m) (Fin N₂) ℝ}
    (hSDE : IsMarkovianAuxSDE hW X₀ b σ w₁ ρ₁ w₂ ρ₂ T Y Z)
    {t : ℝ≥0} (ht : t ∈ Set.Icc (0 : ℝ≥0) T) :
    (∀ (i : Fin N₁) (k : Fin m),
      (fun ω ↦ Y t ω k i) =ᵐ[P] fun ω ↦
        ∫ s in Set.Ioo 0 (t : ℝ),
          Real.exp (-ρ₁ i * ((t : ℝ) - s)) *
            b (markovReconstruct X₀ w₁ w₂ Y Z s.toNNReal ω) k ∂volume) ∧
    (∀ (n : Fin N₂) (k : Fin m),
      (fun ω ↦ Z t ω k n) =ᵐ[P] fun ω ↦
        localVolterraStochIntegral hW
          (convVolterraKernel (fun r ↦ Real.exp (-ρ₂ n * r)))
          (fun u ω' ↦ σ (markovReconstruct X₀ w₁ w₂ Y Z u ω')) t ω k) := by
  have := hW.isProbabilityMeasure
  obtain ⟨hY_ad, hZ_ad, hY_cont, hZ_cont, hEq⟩ := isMarkovianAuxSDE_iff.mp hSDE
  let X := markovReconstruct X₀ w₁ w₂ Y Z
  have hX_ad := adapted_markovReconstruct hX₀ w₁ w₂ hY_ad hZ_ad
  have hX_cont (ω : Ω) := continuous_markovReconstruct X₀ w₁ w₂ (hY_cont ω) (hZ_cont ω)
  have hX_pred := hX_ad.stronglyAdapted.isStronglyPredictable_of_continuous hX_cont
  have hcv (k : Fin m) : Continuous fun v : EuclideanSpace ℝ (Fin m) ↦ v k :=
    (EuclideanSpace.proj k).continuous
  refine ⟨fun i k ↦ ?_, fun n k ↦ ?_⟩
  · let g (u : ℝ) (ω : Ω) : ℝ := -ρ₁ i * Y u.toNNReal ω k i + b (X u.toNNReal ω) k
    have hg_c (ω : Ω) : Continuous (fun u ↦ g u ω) :=
      (continuous_const.mul (((cont_entry k i).comp (hY_cont ω)).comp
        continuous_real_toNNReal)).add ((((hcv k).comp hLip.continuous_drift).comp
          (hX_cont ω)).comp continuous_real_toNNReal)
    have hall : ∀ᵐ ω ∂P, ∀ s : ℝ≥0,
        Y (min s T) ω k i = ∫ u in (0 : ℝ)..((min s T : ℝ≥0) : ℝ), g u ω := by
      refine (indist_iff_forall_ae_eq
        (X := fun s ω ↦ Y (min s T) ω k i)
        (Y := fun s ω ↦ ∫ u in (0 : ℝ)..((min s T : ℝ≥0) : ℝ), g u ω)
        (.of_forall fun ω ↦ ((cont_entry k i).comp (hY_cont ω)).comp
          (continuous_id.min continuous_const))
        (.of_forall fun ω ↦ (intervalIntegral.continuous_primitive
          (fun a b ↦ (hg_c ω).intervalIntegrable a b) 0).comp
            (NNReal.continuous_coe.comp (continuous_id.min continuous_const)))).mpr fun s ↦ ?_
      filter_upwards [(hEq (min s T) ⟨zero_le, min_le_right s T⟩).1 i k] with ω hω
      rw [intervalIntegral.integral_of_le (min s T).coe_nonneg, integral_Ioc_eq_integral_Ioo]
      exact hω
    filter_upwards [hall] with ω hω
    let F (r : ℝ) : ℝ := ∫ u in (0 : ℝ)..r, g u ω
    have hFeq {r : ℝ} (hr0 : 0 ≤ r) (hrT : r ≤ (T : ℝ)) : F r = Y r.toNNReal ω k i := by
      have hmin : min r.toNNReal T = r.toNNReal :=
        min_eq_left (by rw [← NNReal.coe_le_coe, Real.coe_toNNReal r hr0]; exact hrT)
      have h := hω r.toNNReal
      rw [hmin, Real.coe_toNNReal r hr0] at h
      exact h.symm
    have hd (r : ℝ) : HasDerivAt (fun x : ℝ ↦ Real.exp (ρ₁ i * x) * F x)
        (Real.exp (ρ₁ i * r) * (ρ₁ i * F r + g r ω)) r := by
      have hd1 : HasDerivAt (fun x : ℝ ↦ Real.exp (ρ₁ i * x))
          (ρ₁ i * Real.exp (ρ₁ i * r)) r := by
        simpa [mul_comm] using ((hasDerivAt_id r).const_mul (ρ₁ i)).exp
      have hd2 : HasDerivAt F (g r ω) r :=
        intervalIntegral.integral_hasDerivAt_right ((hg_c ω).intervalIntegrable 0 r)
          ((hg_c ω).stronglyMeasurableAtFilter volume (𝓝 r)) (hg_c ω).continuousAt
      exact (hd1.mul hd2).congr_deriv (by ring)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := (t : ℝ))
      (fun r _ ↦ hd r) (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        ((continuous_const.mul (intervalIntegral.continuous_primitive
          (fun a b ↦ (hg_c ω).intervalIntegrable a b) 0)).add (hg_c ω))).intervalIntegrable 0 _)
    have hcongr : (∫ s in (0 : ℝ)..(t : ℝ), Real.exp (ρ₁ i * s) * (ρ₁ i * F s + g s ω)) =
        ∫ s in Set.Ioo 0 (t : ℝ), Real.exp (ρ₁ i * s) * b (X s.toNNReal ω) k ∂volume := by
      rw [intervalIntegral.integral_of_le t.coe_nonneg, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      rw [hFeq hs.1.le (hs.2.le.trans (NNReal.coe_le_coe.mpr ht.2))]; dsimp only [g]; ring
    rw [show F 0 = 0 by simp [F], mul_zero, sub_zero,
      hFeq t.coe_nonneg (NNReal.coe_le_coe.mpr ht.2), Real.toNNReal_coe, hcongr] at hftc
    calc Y t ω k i
        = Real.exp (-ρ₁ i * (t : ℝ)) * (Real.exp (ρ₁ i * (t : ℝ)) * Y t ω k i) := by
          rw [← mul_assoc, ← Real.exp_add]; simp
      _ = Real.exp (-ρ₁ i * (t : ℝ)) *
            ∫ s in Set.Ioo 0 (t : ℝ), Real.exp (ρ₁ i * s) * b (X s.toNNReal ω) k ∂volume := by
          rw [← hftc]
      _ = ∫ s in Set.Ioo 0 (t : ℝ),
            Real.exp (-ρ₁ i * ((t : ℝ) - s)) * b (X s.toNNReal ω) k ∂volume := by
          rw [← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
          rw [← mul_assoc, ← Real.exp_add]; congr 1; congr 1; ring
  · let Ψ_exp (j : Fin d) (s : ℝ≥0) (ω : Ω) : ℝ := Real.exp (ρ₂ n * (s : ℝ)) * σ (X s ω) k j
    have hΨ_loc (j : Fin d) := locallyBrownianIntegrable_predictableVersion_of_continuous
      (hW.coord_isFilteredPreBrownianReal j) (hWc j) (Φ := Ψ_exp j)
      (fun u ↦ measurable_const.mul
        (((cont_entry k j).comp hLip.continuous_diffusion).measurable.comp (hX_ad u)))
      (fun ω ↦ (Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).mul
        (((cont_entry k j).comp hLip.continuous_diffusion).comp (hX_cont ω)))
    let M := multiLocalItoIntegral hW Ψ_exp
    let ZTil (s : ℝ≥0) (ω : Ω) : ℝ := Real.exp (-ρ₂ n * (s : ℝ)) * M s ω
    have hcZTil : ∀ᵐ ω ∂P, Continuous (fun s ↦ ZTil s ω) :=
      (hW.ae_continuous_multiLocalItoIntegral hWc (fun j ↦ (hΨ_loc j).1)).mono fun ω hc ↦
        (Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).mul hc
    have hZTil_sde (s : ℝ≥0) : ZTil s =ᵐ[P] fun ω ↦
        (∫ u in Set.Ioo 0 (s : ℝ), -ρ₂ n * ZTil u.toNNReal ω ∂volume) +
          multiLocalItoIntegral hW
            (fun j ↦ predictableVersion ℱ P (fun u ω' ↦ σ (X u ω') k j)) s ω := by
      have hK_eq (K : ℕ) : ∀ᵐ ω ∂P,
          (s : WithTop ℝ≥0) < hittingAfter (fun r ω' ↦ ‖X r ω'‖) (Set.Ici ((K : ℝ) + 1)) 0 ω →
            ZTil s ω = (∫ u in Set.Ioo 0 (s : ℝ), -ρ₂ n * ZTil u.toNNReal ω ∂volume) +
              multiLocalItoIntegral hW
                (fun j ↦ predictableVersion ℱ P (fun u ω' ↦ σ (X u ω') k j)) s ω := by
        let τ := hittingAfter (fun r ω' ↦ ‖X r ω'‖) (Set.Ici ((K : ℝ) + 1)) 0
        have hτ_ad : Adapted ℱ (fun r ω' ↦ ‖X r ω'‖) := fun r ↦
          continuous_norm.measurable.comp (hX_ad r)
        have hτ : IsStoppingTime ℱ τ :=
          hτ_ad.isStoppingTime_hittingAfter_of_isClosed (fun ω ↦ (hX_cont ω).norm) isClosed_Ici 0
        let Ψ_K (j : Fin d) (u : ℝ≥0) (ω : Ω) : ℝ :=
          if (u : WithTop ℝ≥0) ≤ τ ω then σ (X u ω) k j else 0
        have hΨK (j : Fin d) : BrownianIntegrable ℱ P (Ψ_K j) := by
          have hσ_pred : IsStronglyPredictable ℱ (fun u ω ↦ σ (X u ω) k j) :=
            ((cont_entry k j).comp hLip.continuous_diffusion).comp_stronglyMeasurable hX_pred
          have hpred : IsStronglyPredictable ℱ (Ψ_K j) := hσ_pred.ite_le hτ
          refine ⟨hpred, fun S ↦ ?_⟩
          rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def]
          have hfst : ∀ᵐ p ∂((timeMeasure S).prod P), 0 < p.1 :=
            Measure.quasiMeasurePreserving_fst.ae (by
              rw [timeMeasure_def]
              exact (ae_restrict_mem measurableSet_Ioc).mono fun _ hu ↦ hu.1)
          refine MemLp.of_bound (hpred.mono ℱ.predictable_le_prod).aestronglyMeasurable
            (‖σ 0‖ + L * ((K : ℝ) + 1)) (hfst.mono fun p hp ↦ ?_)
          dsimp only [Function.uncurry, Ψ_K]; split_ifs with hle
          · calc ‖σ (X p.1 p.2) k j‖
                ≤ ‖σ (X p.1 p.2)‖ := Matrix.norm_apply_le_frobenius_norm (σ (X p.1 p.2)) k j
              _ ≤ ‖σ 0‖ + L * ‖X p.1 p.2‖ := hLip.norm_diffusion_le _
              _ ≤ ‖σ 0‖ + L * ((K : ℝ) + 1) := by
                nlinarith [hLip.pos, le_hittingAfter_Ici (hX_cont p.2).norm hp hle]
          · rw [norm_zero]
            exact add_nonneg (norm_nonneg _) (mul_nonneg hLip.pos.le (by positivity))
        obtain ⟨hHK, hibp⟩ := exp_neg_mul_indepMultiIto_ae_eq hW hWc hΨK (ρ₂ n) s
        have hM_eq : ∀ᵐ ω ∂P, ∀ r : ℝ≥0, (r : WithTop ℝ≥0) ≤ τ ω →
            M r ω =
              indepMultiIto hW (fun j u ω' ↦ Real.exp (ρ₂ n * (u : ℝ)) * Ψ_K j u ω') r ω := by
          have h1 := hW.stoppedProcess_multiLocalItoIntegral_indist hWc (fun j ↦ (hΨ_loc j).1) hτ
          rw [show (fun (j : Fin d) (u : ℝ≥0) (ω' : Ω) ↦
                if (u : WithTop ℝ≥0) ≤ τ ω' then Ψ_exp j u ω' else 0) =
              fun (j : Fin d) (u : ℝ≥0) (ω' : Ω) ↦ Real.exp (ρ₂ n * (u : ℝ)) * Ψ_K j u ω' by
              ext j u ω'; dsimp only [Ψ_exp, Ψ_K]; split_ifs <;> ring] at h1
          filter_upwards [h1, hW.multiLocalItoIntegral_eq_indepMultiIto_indist hWc hHK]
            with ω e1 e2 r hr
          have e1' := e1 r; rw [stoppedProcess_eq_of_le hr] at e1'; exact e1'.trans (e2 r)
        have hloc_r : ∀ᵐ ω ∂P, (s : WithTop ℝ≥0) < τ ω →
            multiLocalItoIntegral hW
              (fun j ↦ predictableVersion ℱ P (fun u ω' ↦ σ (X u ω') k j)) s ω =
              indepMultiIto hW Ψ_K s ω := by
          have hc (j : Fin d) : ∀ᵐ ω ∂P, (s : WithTop ℝ≥0) < τ ω →
              (hW.coord_isFilteredPreBrownianReal j).localItoIntegral
                (predictableVersion ℱ P (fun u ω' ↦ σ (X u ω') k j)) s ω =
                (hW.coord_isFilteredPreBrownianReal j).itoIntegral (Ψ_K j) s ω := by
            let B := hW.coord_isFilteredPreBrownianReal j
            have hΦr := locallyBrownianIntegrable_predictableVersion_of_continuous B (hWc j)
              (Φ := fun u ω' ↦ σ (X u ω') k j)
              (fun u ↦ ((cont_entry k j).comp hLip.continuous_diffusion).measurable.comp (hX_ad u))
              (fun ω ↦ ((cont_entry k j).comp hLip.continuous_diffusion).comp (hX_cont ω))
            filter_upwards [hΦr.2.2.ae_eq_eval s,
              B.localItoIntegral_eq_itoIntegral_on_event_ae (hWc j) hΦr.1 (hΨK j) s]
              with ω e1 e2 hlt
            rw [e1]; exact e2 fun u hu ↦
              (ite_eq_left ((WithTop.coe_le_coe.mpr hu.2).trans hlt.le)).symm
          filter_upwards [ae_all_iff.mpr hc] with ω hω hlt
          simp only [multiLocalItoIntegral_apply, indepMultiIto_apply]
          exact Finset.sum_congr rfl fun j _ ↦ hω j hlt
        filter_upwards [hibp, hM_eq, hloc_r] with ω hibp_ω hM_ω hloc_ω hlt
        rw [integral_Ioo_toNNReal_eq s (fun u ↦ -ρ₂ n * ZTil u ω), hloc_ω hlt]
        dsimp only [ZTil]
        rw [hM_ω s hlt.le, hibp_ω]
        congr 1; refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
        rw [hM_ω u ((WithTop.coe_le_coe.mpr hu.2).trans hlt.le)]; ring
      filter_upwards [ae_all_iff.mpr hK_eq] with ω hω
      obtain ⟨K, hK⟩ := (Continuous.eventually_lt_hittingAfter_compl (X := fun r ω' ↦ ‖X r ω'‖)
        (ω := ω) (hX_cont ω).norm (U := fun K : ℕ ↦ Set.Iio ((K : ℝ) + 1)) (fun _ ↦ isOpen_Iio)
        (fun _ _ hmn _ hx ↦ lt_of_lt_of_le hx (by gcongr))
        (fun r ↦ by
          obtain ⟨K, hK⟩ := exists_nat_gt ‖X r ω‖
          exact ⟨K, by change ‖X r ω‖ < (K : ℝ) + 1; linarith⟩)
        s).exists
      rw [Set.compl_Iio] at hK; exact hω K hK
    let D (s : ℝ≥0) (ω : Ω) : ℝ := Z s ω k n - ZTil s ω
    have hcD : ∀ᵐ ω ∂P, Continuous (fun s ↦ D s ω) :=
      hcZTil.mono fun ω hc ↦ ((cont_entry k n).comp (hZ_cont ω)).sub hc
    have hD_all : ∀ᵐ ω ∂P, ∀ s : ℝ≥0,
        D (min s T) ω = ∫ u in (0 : ℝ)..((min s T : ℝ≥0) : ℝ), -ρ₂ n * D u.toNNReal ω := by
      refine (indist_iff_forall_ae_eq
        (X := fun s ω ↦ D (min s T) ω)
        (Y := fun s ω ↦ ∫ u in (0 : ℝ)..((min s T : ℝ≥0) : ℝ), -ρ₂ n * D u.toNNReal ω)
        (hcD.mono fun ω hc ↦ hc.comp (continuous_id.min continuous_const))
        (hcD.mono fun ω hc ↦ (intervalIntegral.continuous_primitive (fun a b ↦
          (continuous_const.mul (hc.comp continuous_real_toNNReal)).intervalIntegrable a b) 0).comp
            (NNReal.continuous_coe.comp (continuous_id.min continuous_const)))).mpr fun s ↦ ?_
      let s' : ℝ≥0 := min s T
      filter_upwards [hcZTil, (hEq s' ⟨zero_le, min_le_right s T⟩).2 n k,
        hZTil_sde s'] with ω hc eZ eZT
      have hi1 : IntervalIntegrable (fun u : ℝ ↦ -ρ₂ n * Z u.toNNReal ω k n) volume 0 (s' : ℝ) :=
        (continuous_const.mul (((cont_entry k n).comp (hZ_cont ω)).comp
          continuous_real_toNNReal)).intervalIntegrable 0 _
      have hi2 : IntervalIntegrable (fun u : ℝ ↦ -ρ₂ n * ZTil u.toNNReal ω) volume 0 (s' : ℝ) :=
        (continuous_const.mul (hc.comp continuous_real_toNNReal)).intervalIntegrable 0 _
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le s'.coe_nonneg]
        at eZ eZT
      have hsub := intervalIntegral.integral_sub hi1 hi2
      have hcongr : (∫ u in (0 : ℝ)..(s' : ℝ),
          (-ρ₂ n * Z u.toNNReal ω k n - -ρ₂ n * ZTil u.toNNReal ω)) =
          ∫ u in (0 : ℝ)..(s' : ℝ), -ρ₂ n * D u.toNNReal ω :=
        intervalIntegral.integral_congr fun _ _ ↦ by dsimp only [D]; ring
      change D s' ω = ∫ u in (0 : ℝ)..(s' : ℝ), -ρ₂ n * D u.toNNReal ω
      dsimp only [D]; linarith
    have hZ_eq_ZTil : (fun ω ↦ Z t ω k n) =ᵐ[P] ZTil t := by
      filter_upwards [hcD, hD_all] with ω hc hω
      let G (r : ℝ) : ℝ := ∫ u in (0 : ℝ)..r, -ρ₂ n * D u.toNNReal ω
      have hDc : Continuous fun u : ℝ ↦ -ρ₂ n * D u.toNNReal ω :=
        continuous_const.mul (hc.comp continuous_real_toNNReal)
      have hGeq {r : ℝ} (hr0 : 0 ≤ r) (hrT : r ≤ (T : ℝ)) : G r = D r.toNNReal ω := by
        have hmin : min r.toNNReal T = r.toNNReal :=
          min_eq_left (by rw [← NNReal.coe_le_coe, Real.coe_toNNReal r hr0]; exact hrT)
        have h := hω r.toNNReal
        rw [hmin, Real.coe_toNNReal r hr0] at h
        exact h.symm
      have hd (r : ℝ) : HasDerivAt (fun x : ℝ ↦ Real.exp (ρ₂ n * x) * G x)
          (Real.exp (ρ₂ n * r) * (ρ₂ n * (G r - D r.toNNReal ω))) r := by
        have hd1 : HasDerivAt (fun x : ℝ ↦ Real.exp (ρ₂ n * x))
            (ρ₂ n * Real.exp (ρ₂ n * r)) r := by
          simpa [mul_comm] using ((hasDerivAt_id r).const_mul (ρ₂ n)).exp
        have hd2 : HasDerivAt G (-ρ₂ n * D r.toNNReal ω) r :=
          intervalIntegral.integral_hasDerivAt_right (hDc.intervalIntegrable 0 r)
            (hDc.stronglyMeasurableAtFilter volume (𝓝 r)) hDc.continuousAt
        exact (hd1.mul hd2).congr_deriv (by ring)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := (t : ℝ))
        (fun r _ ↦ hd r) (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
          (continuous_const.mul ((intervalIntegral.continuous_primitive
            (fun a b ↦ hDc.intervalIntegrable a b) 0).sub
              (hc.comp continuous_real_toNNReal)))).intervalIntegrable 0 _)
      have hzero : (∫ r in (0 : ℝ)..(t : ℝ),
          Real.exp (ρ₂ n * r) * (ρ₂ n * (G r - D r.toNNReal ω))) = 0 := by
        refine (intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun r hr ↦ ?_).trans
          intervalIntegral.integral_zero
        rw [Set.uIcc_of_le t.coe_nonneg] at hr
        rw [hGeq hr.1 (hr.2.trans (NNReal.coe_le_coe.mpr ht.2)), sub_self, mul_zero, mul_zero]
      rw [show G 0 = 0 by simp [G], mul_zero, sub_zero,
        hGeq t.coe_nonneg (NNReal.coe_le_coe.mpr ht.2), Real.toNNReal_coe, hzero] at hftc
      have hD0 : D t ω = 0 :=
        (mul_eq_zero.mp hftc.symm).resolve_left (Real.exp_pos _).ne'
      exact sub_eq_zero.mp hD0
    have hZTil_vol : ZTil t =ᵐ[P] fun ω ↦ localVolterraStochIntegral hW
        (convVolterraKernel (fun r ↦ Real.exp (-ρ₂ n * r)))
        (fun u ω' ↦ σ (X u ω')) t ω k := by
      have hcoord (j : Fin d) :
          (hW.coord_isFilteredPreBrownianReal j).localItoIntegral (predictableVersion ℱ P
            fun u ω' ↦ if (u : ℝ) ∈ Set.Ioc 0 (t : ℝ) then
              convVolterraKernel (fun r ↦ Real.exp (-ρ₂ n * r)) (t : ℝ) (u : ℝ) * σ (X u ω') k j
            else 0) t =ᵐ[P] fun ω ↦ Real.exp (-ρ₂ n * (t : ℝ)) *
              (hW.coord_isFilteredPreBrownianReal j).localItoIntegral (Ψ_exp j) t ω := by
        let B := hW.coord_isFilteredPreBrownianReal j
        let Φ_t : ℝ≥0 → Ω → ℝ := fun u ω' ↦ if (u : ℝ) ∈ Set.Ioc 0 (t : ℝ) then
          convVolterraKernel (fun r ↦ Real.exp (-ρ₂ n * r)) (t : ℝ) (u : ℝ) * σ (X u ω') k j else 0
        let Ψ_s : ℝ≥0 → Ω → ℝ := fun u ω' ↦ Real.exp (-ρ₂ n * (t : ℝ)) * Ψ_exp j u ω'
        let Ψ_cut : ℝ≥0 → Ω → ℝ := fun u ω' ↦ if u ≤ t then Ψ_s u ω' else 0
        have hΨs_loc : LocallyBrownianIntegrable ℱ P Ψ_s :=
          (hΨ_loc j).1.const_mul (Real.exp (-ρ₂ n * (t : ℝ)))
        have hΨ_cut : LocallyBrownianIntegrable ℱ P Ψ_cut := hΨs_loc.ite_le_const t
        have hker_m : Measurable fun r : ℝ ↦ Real.exp (-ρ₂ n * r) :=
          (Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable
        have hΦ_prog : IsStronglyProgressive ℱ Φ_t := fun S ↦ by
          let _ : MeasurableSpace (Set.Iic S × Ω) := MeasurableSpace.prod inferInstance (ℱ S)
          have hcoe : Measurable fun p : Set.Iic S × Ω ↦ (p.1.1 : ℝ) :=
            NNReal.continuous_coe.measurable.comp (measurable_subtype_coe.comp measurable_fst)
          exact StronglyMeasurable.ite (hcoe measurableSet_Ioc)
            ((((isVolterraKernel_convVolterraKernel hker_m Set.univ).1.of_uncurry_left.comp
              hcoe).stronglyMeasurable).mul
                (((cont_entry k j).comp hLip.continuous_diffusion).comp_stronglyMeasurable
                  (hX_pred.isStronglyProgressive S))) stronglyMeasurable_const
        have hpred_eq (S : ℝ≥0) : Function.uncurry (predictableVersion ℱ P Φ_t)
            =ᵐ[(timeMeasure S).prod P] Function.uncurry Ψ_cut := by
          refine (predictableVersion_ae_prod hΦ_prog S).trans ?_
          have hne : ∀ᵐ u ∂timeMeasure S, u ∈ Set.Ioc 0 S ∧ u ≠ t := by
            rw [timeMeasure_def, ← nnvolume_def]
            exact (ae_restrict_mem measurableSet_Ioc).and (ae_ne_const_Ioc S t)
          refine (Measure.quasiMeasurePreserving_fst.ae hne).mono fun p ⟨huS, hut⟩ ↦ ?_
          dsimp only [Function.uncurry, Φ_t, Ψ_cut, Ψ_s, Ψ_exp]
          by_cases hle : p.1 ≤ t
          · have hlt : (p.1 : ℝ) < (t : ℝ) := NNReal.coe_lt_coe.mpr (lt_of_le_of_ne hle hut)
            rw [ite_eq_left ⟨NNReal.coe_pos.mpr huS.1, hlt.le⟩, ite_eq_left hle,
              convVolterraKernel_apply, ite_eq_left ⟨p.1.coe_nonneg, hlt⟩,
              show Real.exp (-ρ₂ n * ((t : ℝ) - (p.1 : ℝ))) =
                Real.exp (-ρ₂ n * (t : ℝ)) * Real.exp (ρ₂ n * (p.1 : ℝ)) by
                  rw [← Real.exp_add]; congr 1; ring]
            ring
          · rw [ite_eq_right (fun hm ↦ hle (NNReal.coe_le_coe.mp hm.2)), ite_eq_right hle]
        have hp_loc :=
          hΨ_cut.congr_prod (isStronglyPredictable_predictableVersion ℱ P Φ_t) fun S ↦ by
            rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def]; exact (hpred_eq S).symm
        have hcongr := (B.localItoIntegral_congr_indist (hWc j) hp_loc hΨ_cut.isStronglyPredictable
          fun S ↦ by
            have hswap := Measure.ae_ae_of_ae_prod
              ((Measure.measurePreserving_swap (μ := P)
                (ν := timeMeasure S)).quasiMeasurePreserving.ae_eq_comp (hpred_eq S))
            simpa [Function.uncurry, timeMeasure_def, ← nnvolume_def] using hswap).ae_eq_eval t
        have hstop := (B.stoppedProcess_localItoIntegral_indist (hWc j) hΨs_loc
          (isStoppingTime_const ℱ t)).ae_eq_eval t
        have hcmul := (B.localItoIntegral_const_mul_indist (hWc j) (Real.exp (-ρ₂ n * (t : ℝ)))
          (hΨ_loc j).1).ae_eq_eval t
        filter_upwards [hcongr, hstop, hcmul] with ω e1 e2 e3
        have e2' : B.localItoIntegral Ψ_s t ω = B.localItoIntegral Ψ_cut t ω := by
          have hst := stoppedProcess_eq_of_le (u := B.localItoIntegral Ψ_s)
            (τ := fun _ : Ω ↦ (t : WithTop ℝ≥0)) (i := t) (ω := ω) le_rfl
          simpa only [hst, WithTop.coe_le_coe] using e2
        exact e1.trans (e2'.symm.trans e3)
      filter_upwards [ae_all_iff.mpr hcoord] with ω hj
      simp only [ZTil, M, localVolterraStochIntegral_apply, multiLocalItoIntegral_apply]
      rw [Finset.mul_sum]
      exact (Finset.sum_congr rfl fun j _ ↦ hj j).symm
    exact hZ_eq_ZTil.trans hZTil_vol

/-! ### Closed-form sinc RL-fBM covariance identity -/

/-- Exact `L²(0, s)` kernel inner-product covariance
`∫ u in (0, s), k̂(t - u) * k̂(s - u) du` of the calibrated sinc-approximated
Riemann–Liouville fractional Brownian motion (`r = 2`). -/
def sincRlfBmIntegralCov (H δ h β t s : ℝ) : ℝ :=
  ∫ u in Set.Ioo 0 s, fracSincKernel2 H δ h β (t - u) * fracSincKernel2 H δ h β (s - u)

theorem sincRlfBmIntegralCov_def (H δ h β t s : ℝ) :
    sincRlfBmIntegralCov H δ h β t s =
      ∫ u in Set.Ioo 0 s, fracSincKernel2 H δ h β (t - u) * fracSincKernel2 H δ h β (s - u) := by
  rfl

@[simp, grind =]
theorem sincRlfBmIntegralCov_apply (H δ h β t s : ℝ) :
    sincRlfBmIntegralCov H δ h β t s =
      ∫ u in Set.Ioo 0 s, fracSincKernel2 H δ h β (t - u) * fracSincKernel2 H δ h β (s - u) := by
  rfl

/-- Closed-form double-sum covariance of the calibrated sinc-approximated Riemann–Liouville
fractional Brownian motion for `0 ≤ s ≤ t`. -/
def sincRlfBmClosedCov (H δ h β t s : ℝ) : ℝ :=
  ∑ ℓ₁ ∈ Finset.Icc (-(fracSincMNeg H δ h : ℤ)) (fracSincMPos2 H β δ h : ℤ),
    ∑ ℓ₂ ∈ Finset.Icc (-(fracSincMNeg H δ h : ℤ)) (fracSincMPos2 H β δ h : ℤ),
      (h ^ 2 * Real.exp ((1 / 2 - H) * ((ℓ₁ : ℝ) + (ℓ₂ : ℝ)) * h) /
        (Real.Gamma (H + 1 / 2) ^ 2 * Real.Gamma (1 / 2 - H) ^ 2)) *
        Real.exp (-(t - s) * Real.exp ((ℓ₁ : ℝ) * h)) *
        ((1 - Real.exp (-s * (Real.exp ((ℓ₁ : ℝ) * h) + Real.exp ((ℓ₂ : ℝ) * h)))) /
          (Real.exp ((ℓ₁ : ℝ) * h) + Real.exp ((ℓ₂ : ℝ) * h)))

theorem sincRlfBmClosedCov_def (H δ h β t s : ℝ) :
    sincRlfBmClosedCov H δ h β t s =
      ∑ ℓ₁ ∈ Finset.Icc (-(fracSincMNeg H δ h : ℤ)) (fracSincMPos2 H β δ h : ℤ),
        ∑ ℓ₂ ∈ Finset.Icc (-(fracSincMNeg H δ h : ℤ)) (fracSincMPos2 H β δ h : ℤ),
          (h ^ 2 * Real.exp ((1 / 2 - H) * ((ℓ₁ : ℝ) + (ℓ₂ : ℝ)) * h) /
            (Real.Gamma (H + 1 / 2) ^ 2 * Real.Gamma (1 / 2 - H) ^ 2)) *
            Real.exp (-(t - s) * Real.exp ((ℓ₁ : ℝ) * h)) *
            ((1 - Real.exp (-s * (Real.exp ((ℓ₁ : ℝ) * h) + Real.exp ((ℓ₂ : ℝ) * h)))) /
              (Real.exp ((ℓ₁ : ℝ) * h) + Real.exp ((ℓ₂ : ℝ) * h))) := by
  rfl

@[simp, grind =]
theorem sincRlfBmClosedCov_apply (H δ h β t s : ℝ) :
    sincRlfBmClosedCov H δ h β t s =
      ∑ ℓ₁ ∈ Finset.Icc (-(fracSincMNeg H δ h : ℤ)) (fracSincMPos2 H β δ h : ℤ),
        ∑ ℓ₂ ∈ Finset.Icc (-(fracSincMNeg H δ h : ℤ)) (fracSincMPos2 H β δ h : ℤ),
          (h ^ 2 * Real.exp ((1 / 2 - H) * ((ℓ₁ : ℝ) + (ℓ₂ : ℝ)) * h) /
            (Real.Gamma (H + 1 / 2) ^ 2 * Real.Gamma (1 / 2 - H) ^ 2)) *
            Real.exp (-(t - s) * Real.exp ((ℓ₁ : ℝ) * h)) *
            ((1 - Real.exp (-s * (Real.exp ((ℓ₁ : ℝ) * h) + Real.exp ((ℓ₂ : ℝ) * h)))) /
              (Real.exp ((ℓ₁ : ℝ) * h) + Real.exp ((ℓ₂ : ℝ) * h))) := by
  rfl

/-- Deterministic closed-form identity equating `∫_0^s k̂(t - u) k̂(s - u) du` to the finite
double sum `sincRlfBmClosedCov H δ h β t s` for `0 ≤ s`. -/
theorem sincRlfBmIntegralCov_eq_closedCov (H δ h β t : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    sincRlfBmIntegralCov H δ h β t s = sincRlfBmClosedCov H δ h β t s := by
  let S : Finset ℤ := Finset.Icc (-(fracSincMNeg H δ h : ℤ)) (fracSincMPos2 H β δ h : ℤ)
  have hexp_int {r₁ r₂ : ℝ} (hr : 0 < r₁ + r₂) :
      (∫ u in Set.Ioo 0 s, Real.exp (-(t - u) * r₁) * Real.exp (-(s - u) * r₂)) =
        Real.exp (-(t - s) * r₁) * ((1 - Real.exp (-s * (r₁ + r₂))) / (r₁ + r₂)) := by
    let R := r₁ + r₂
    have hR : R ≠ 0 := hr.ne'
    simp_rw [show ∀ u, Real.exp (-(t - u) * r₁) * Real.exp (-(s - u) * r₂) =
        Real.exp (u * R - t * r₁ - s * r₂) from
        fun u ↦ by rw [← Real.exp_add]; congr 1; dsimp [R]; ring]
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hs]
    have hd (u : ℝ) : HasDerivAt (fun v ↦ Real.exp (v * R - t * r₁ - s * r₂) / R)
        (Real.exp (u * R - t * r₁ - s * r₂)) u := by
      have h1 : HasDerivAt (fun v : ℝ ↦ (v * R - t * r₁) - s * r₂) R u := by
        simpa using (((hasDerivAt_id u).mul_const R).sub_const (t * r₁)).sub_const (s * r₂)
      exact (h1.exp.div_const R).congr_deriv (by field_simp [hR])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hd u)
      ((by fun_prop : Continuous fun u ↦
        Real.exp (u * R - t * r₁ - s * r₂)).intervalIntegrable 0 s)]
    rw [show s * R - t * r₁ - s * r₂ = -(t - s) * r₁ by dsimp [R]; ring,
      show 0 * R - t * r₁ - s * r₂ = -(t - s) * r₁ + -s * R by dsimp [R]; ring, Real.exp_add]
    dsimp [R]; ring
  have hexpand (u : ℝ) : fracSincKernel2 H δ h β (t - u) * fracSincKernel2 H δ h β (s - u) =
      ∑ ℓ₁ ∈ S, ∑ ℓ₂ ∈ S,
        (h ^ 2 * Real.exp ((1 / 2 - H) * ((ℓ₁ : ℝ) + (ℓ₂ : ℝ)) * h) /
          (Real.Gamma (H + 1 / 2) ^ 2 * Real.Gamma (1 / 2 - H) ^ 2)) *
          (Real.exp (-(t - u) * Real.exp ((ℓ₁ : ℝ) * h)) *
            Real.exp (-(s - u) * Real.exp ((ℓ₂ : ℝ) * h))) := by
    rw [fracSincKernel2_apply, fracSincKernel2_apply, sincFracQuad_eq_sum_exp,
      sincFracQuad_eq_sum_exp,
      show ∀ (A B : ℝ), (Real.Gamma (H + 1 / 2))⁻¹ * (h / Real.Gamma (1 / 2 - H) * A) *
        ((Real.Gamma (H + 1 / 2))⁻¹ * (h / Real.Gamma (1 / 2 - H) * B)) =
        (h ^ 2 / (Real.Gamma (H + 1 / 2) ^ 2 * Real.Gamma (1 / 2 - H) ^ 2)) * (A * B)
        from fun _ _ ↦ by ring,
      Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ₁ _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ₂ _ ↦ ?_
    rw [show Real.exp ((1 / 2 - H) * ((ℓ₁ : ℝ) + (ℓ₂ : ℝ)) * h) =
        Real.exp ((1 / 2 - H) * ((ℓ₁ : ℝ) * h)) * Real.exp ((1 / 2 - H) * ((ℓ₂ : ℝ) * h)) by
          rw [← Real.exp_add]; congr 1; ring]
    ring
  have hint (ℓ₁ ℓ₂ : ℤ) : IntegrableOn (fun u : ℝ ↦
      (h ^ 2 * Real.exp ((1 / 2 - H) * ((ℓ₁ : ℝ) + (ℓ₂ : ℝ)) * h) /
        (Real.Gamma (H + 1 / 2) ^ 2 * Real.Gamma (1 / 2 - H) ^ 2)) *
        (Real.exp (-(t - u) * Real.exp ((ℓ₁ : ℝ) * h)) *
          Real.exp (-(s - u) * Real.exp ((ℓ₂ : ℝ) * h)))) (Set.Ioo 0 s) volume :=
    ((by fun_prop : Continuous _).continuousOn.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  rw [sincRlfBmIntegralCov_apply, sincRlfBmClosedCov_apply]; simp_rw [hexpand]
  rw [integral_finsetSum S fun ℓ₁ _ ↦ integrable_finsetSum S fun ℓ₂ _ ↦ hint ℓ₁ ℓ₂]
  refine Finset.sum_congr rfl fun ℓ₁ _ ↦ ?_
  rw [integral_finsetSum S fun ℓ₂ _ ↦ hint ℓ₁ ℓ₂]
  exact Finset.sum_congr rfl fun ℓ₂ _ ↦ by
    rw [integral_const_mul, hexp_int (add_pos (Real.exp_pos _) (Real.exp_pos _)), ← mul_assoc]

private lemma sincRlfBm_ae_eq_itoIntegral {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin 1 → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hWc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun r ↦ W j r ω))
    {H δ h β : ℝ} {k₁ : ℝ → ℝ} {XHat : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1)}
    (hXHat : IsContinuousConvSVE hW 0 0 (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
      k₁ (fracSincKernel2 H δ h β) XHat) {r t : ℝ≥0} (hrt : r ≤ t) :
    BrownianIntegrable ℱ P
        (fun u (_ : Ω) ↦ if u ≤ r then fracSincKernel2 H δ h β ((r : ℝ) - (u : ℝ)) else 0) ∧
      (fun ω ↦ XHat r ω 0) =ᵐ[P] (hW.coord_isFilteredPreBrownianReal 0).itoIntegral
        (fun u (_ : Ω) ↦ if u ≤ r then fracSincKernel2 H δ h β ((r : ℝ) - (u : ℝ)) else 0) t := by
  have := hW.isProbabilityMeasure
  let B₀ := hW.coord_isFilteredPreBrownianReal 0
  let kHat := fracSincKernel2 H δ h β
  have hk_cont : Continuous kHat := by
    rw [show kHat = fracSincKernel2 H δ h β from rfl, fracSincKernel2_def]
    exact continuous_const.mul (continuous_sincFracQuad _ _ _ _)
  let f : ℝ≥0 → Ω → ℝ := fun u _ ↦ if u ≤ r then kHat ((r : ℝ) - (u : ℝ)) else 0
  have hf_pred : IsStronglyPredictable ℱ f := Measurable.isStronglyPredictable_ite_zero
    ((hk_cont.measurable.comp (continuous_const.sub NNReal.continuous_coe).measurable).comp
      ℱ.measurable_fst_predictable) measurableSet_Iic
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := (r : ℝ))).exists_bound_of_continuousOn
    hk_cont.continuousOn
  have hf_bi : BrownianIntegrable ℱ P f := ⟨hf_pred, fun S ↦ by
    rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def]
    exact MemLp.of_bound (hf_pred.mono ℱ.predictable_le_prod).aestronglyMeasurable (max M 0)
      (.of_forall fun p ↦ by
        dsimp only [Function.uncurry, f]; split_ifs with hp
        · exact (hM _ ⟨sub_nonneg.mpr (NNReal.coe_le_coe.mpr hp),
            sub_le_self _ p.1.coe_nonneg⟩).trans (le_max_left M 0)
        · rw [norm_zero]; exact le_max_right M 0)⟩
  refine ⟨hf_bi, ?_⟩
  let g : ℝ≥0 → Ω → ℝ := fun u _ ↦ if (u : ℝ) ∈ Set.Ioc 0 (r : ℝ) then
    convVolterraKernel kHat (r : ℝ) (u : ℝ) * (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 else 0
  have hg_prog : IsStronglyProgressive ℱ g := fun S ↦ by
    let _ : MeasurableSpace (Set.Iic S × Ω) := MeasurableSpace.prod inferInstance (ℱ S)
    have hcoe : Measurable fun p : Set.Iic S × Ω ↦ (p.1.1 : ℝ) :=
      NNReal.continuous_coe.measurable.comp (measurable_subtype_coe.comp measurable_fst)
    exact StronglyMeasurable.ite (hcoe measurableSet_Ioc)
      ((((isVolterraKernel_convVolterraKernel hk_cont.measurable Set.univ).1.of_uncurry_left.comp
        hcoe).mul measurable_const).stronglyMeasurable) stronglyMeasurable_const
  have hg_eq_f (S : ℝ≥0) : Function.uncurry (predictableVersion ℱ P g)
      =ᵐ[(timeMeasure S).prod P] Function.uncurry f := by
    refine (predictableVersion_ae_prod hg_prog S).trans ?_
    have hne : ∀ᵐ u ∂timeMeasure S, u ∈ Set.Ioc 0 S ∧ u ≠ r := by
      rw [timeMeasure_def, ← nnvolume_def]
      exact (ae_restrict_mem measurableSet_Ioc).and (ae_ne_const_Ioc S r)
    refine (Measure.quasiMeasurePreserving_fst.ae hne).mono fun p ⟨huS, hur⟩ ↦ ?_
    dsimp only [Function.uncurry, g, f]
    by_cases hle : p.1 ≤ r
    · have hlt : (p.1 : ℝ) < (r : ℝ) := NNReal.coe_lt_coe.mpr (lt_of_le_of_ne hle hur)
      simp [hle, show (p.1 : ℝ) ∈ Set.Ioc 0 (r : ℝ) from ⟨NNReal.coe_pos.mpr huS.1, hlt.le⟩,
        convVolterraKernel_apply, p.1.coe_nonneg, hlt]
    · simp [hle, show (p.1 : ℝ) ∉ Set.Ioc 0 (r : ℝ) from fun hm ↦ hle (NNReal.coe_le_coe.mp hm.2)]
  have hpg_bi := hf_bi.congr (isStronglyPredictable_predictableVersion ℱ P g) fun S ↦ by
    rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def]; exact (hg_eq_f S).symm
  have h3 := (B₀.itoIntegral_indicator_Iic_indist (hWc 0) hf_bi r).ae_eq_eval t
  rw [show (fun u ω ↦ if u ≤ r then f u ω else 0) = f by
    ext u ω; dsimp [f]; split_ifs <;> rfl] at h3
  filter_upwards [(isContinuousSVE_iff.mp (isContinuousConvSVE_iff.mp hXHat).2.2).2.2.2.2.2.2.2 r,
    (B₀.localItoIntegral_eq_itoIntegral_indist (hWc 0) hpg_bi).ae_eq_eval r,
    (B₀.itoIntegral_congr_indist (hWc 0) hpg_bi hf_pred hg_eq_f).ae_eq_eval r, h3]
    with ω hω e1 e2 e3
  have e3' : B₀.itoIntegral f t ω = B₀.itoIntegral f (min t r) ω := e3
  rw [min_eq_right hrt] at e3'
  have hsimp : (0 : EuclideanSpace ℝ (Fin 1)) 0 +
      sveDriftIntegral (convVolterraKernel k₁) 0 XHat r ω 0 +
      localVolterraStochIntegral hW (convVolterraKernel kHat)
        (fun _ _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) r ω 0 =
      B₀.localItoIntegral (predictableVersion ℱ P g) r ω := by
    simp [sveDriftIntegral_apply, localVolterraStochIntegral_apply,
      multiLocalItoIntegral_apply, g, kHat]
  exact (congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hω).trans
    (hsimp.trans (e1.trans (e2.trans e3'.symm)))

/-- Stochastic second-moment identity for the 1D additive-noise calibrated sinc Riemann–Liouville
fractional Brownian motion `XHat` (`X₀ = 0`, `b = 0`, `σ = 1`) for `s ≤ t`. -/
theorem integral_mul_sincRlfBm_eq_closedCov {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin 1 → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hWc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun r ↦ W j r ω))
    (H δ h β : ℝ) {k₁ : ℝ → ℝ} {XHat : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1)}
    (hXHat : IsContinuousConvSVE hW 0 0 (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
      k₁ (fracSincKernel2 H δ h β) XHat) {s t : ℝ≥0} (hst : s ≤ t) :
    ∫ ω, XHat t ω 0 * XHat s ω 0 ∂P = sincRlfBmClosedCov H δ h β (t : ℝ) (s : ℝ) := by
  have := hW.isProbabilityMeasure
  obtain ⟨hft, hXt⟩ := sincRlfBm_ae_eq_itoIntegral hW hWc hXHat le_rfl
  obtain ⟨hfs, hXs⟩ := sincRlfBm_ae_eq_itoIntegral hW hWc hXHat hst
  let B₀ := hW.coord_isFilteredPreBrownianReal 0; let kHat := fracSincKernel2 H δ h β
  have hint_p : Integrable (fun p : ℝ≥0 × Ω ↦ (if p.1 ≤ t then kHat ((t : ℝ) - (p.1 : ℝ)) else 0) *
      (if p.1 ≤ s then kHat ((s : ℝ) - (p.1 : ℝ)) else 0)) ((timeMeasure t).prod P) :=
    (hft.memLp_timeMeasure t).integrable_mul (hfs.memLp_timeMeasure t)
  rw [integral_congr_ae (by filter_upwards [hXt, hXs] with ω ht hs; rw [ht, hs]),
    B₀.integral_mul_itoIntegral (hWc 0) hft hfs t, integral_prod _ hint_p]
  simp only [integral_const, probReal_univ, one_smul]
  have hfun (u : ℝ≥0) : (if u ≤ t then kHat ((t : ℝ) - (u : ℝ)) else 0) *
      (if u ≤ s then kHat ((s : ℝ) - (u : ℝ)) else 0) =
      (Set.Iic (s : ℝ)).indicator
        (fun v : ℝ ↦ kHat ((t : ℝ) - v) * kHat ((s : ℝ) - v)) (u : ℝ) := by
    by_cases hus : u ≤ s
    · rw [ite_eq_left (hus.trans hst), ite_eq_left hus,
        Set.indicator_of_mem (NNReal.coe_le_coe.mpr hus)]
    · rw [ite_eq_right hus, mul_zero,
        Set.indicator_of_notMem (fun hm ↦ hus (NNReal.coe_le_coe.mp hm))]
  simp_rw [hfun]
  rw [← NNReal.isClosedEmbedding_coe.measurableEmbedding.integral_map, map_coe_timeMeasure t,
    setIntegral_indicator measurableSet_Iic,
    show Set.Ioc 0 (t : ℝ) ∩ Set.Iic (s : ℝ) = Set.Ioc 0 (s : ℝ) by
      ext v; exact ⟨fun ⟨⟨h0, _⟩, hs⟩ ↦ ⟨h0, hs⟩,
        fun ⟨h0, hs⟩ ↦ ⟨⟨h0, hs.trans (NNReal.coe_le_coe.mpr hst)⟩, hs⟩⟩,
    integral_Ioc_eq_integral_Ioo, ← sincRlfBmIntegralCov_apply]
  exact sincRlfBmIntegralCov_eq_closedCov H δ h β (t : ℝ) s.coe_nonneg

/-- Exact `ProbabilityTheory.covariance` identity for the 1D additive-noise calibrated sinc
Riemann–Liouville fractional Brownian motion `XHat` (`X₀ = 0`, `b = 0`, `σ = 1`) for `s ≤ t`. -/
theorem covariance_sincRlfBm_eq_closedCov {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin 1 → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hWc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun r ↦ W j r ω))
    (H δ h β : ℝ) {k₁ : ℝ → ℝ} {XHat : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1)}
    (hXHat : IsContinuousConvSVE hW 0 0 (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
      k₁ (fracSincKernel2 H δ h β) XHat) {s t : ℝ≥0} (hst : s ≤ t) :
    covariance (fun ω ↦ XHat t ω 0) (fun ω ↦ XHat s ω 0) P =
      sincRlfBmClosedCov H δ h β (t : ℝ) (s : ℝ) := by
  have := hW.isProbabilityMeasure
  obtain ⟨hft, hXt⟩ := sincRlfBm_ae_eq_itoIntegral hW hWc hXHat le_rfl
  obtain ⟨hfs, hXs⟩ := sincRlfBm_ae_eq_itoIntegral hW hWc hXHat hst
  let B₀ := hW.coord_isFilteredPreBrownianReal 0
  rw [covariance_eq_sub ((B₀.memLp_itoIntegral (hWc 0) hft t).ae_eq hXt.symm)
    ((B₀.memLp_itoIntegral (hWc 0) hfs t).ae_eq hXs.symm)]
  change (∫ ω, XHat t ω 0 * XHat s ω 0 ∂P) - (∫ ω, XHat t ω 0 ∂P) * ∫ ω, XHat s ω 0 ∂P = _
  rw [(integral_congr_ae hXt).trans (B₀.integral_itoIntegral_eq_zero (hWc 0) hft t),
    (integral_congr_ae hXs).trans (B₀.integral_itoIntegral_eq_zero (hWc 0) hfs t),
    zero_mul, sub_zero]
  exact integral_mul_sincRlfBm_eq_closedCov hW hWc H δ h β hXHat hst

/-- Analytical removable-singularity limit `lim_{R → 0, R ≠ 0} (1 - exp(-s R)) / R = s` for
the exponential covariance kernel. -/
theorem tendsto_one_sub_exp_neg_mul_div (s : ℝ) :
    Tendsto (fun R : ℝ ↦ (1 - Real.exp (-s * R)) / R) (𝓝[≠] 0) (𝓝 s) := by
  have hd : HasDerivAt (fun R : ℝ ↦ -Real.exp (-s * R)) s 0 :=
    (((hasDerivAt_id (0 : ℝ)).const_mul (-s)).exp.neg).congr_deriv (by simp)
  refine hd.tendsto_slope_zero.congr fun R ↦ ?_
  simp only [smul_eq_mul, zero_add, mul_zero, Real.exp_zero]; ring

/-- Right-hand removable-singularity limit `lim_{R → 0+} (1 - exp(-s R)) / R = s`. -/
theorem tendsto_one_sub_exp_neg_mul_div_nhdsWithin_Ioi (s : ℝ) :
    Tendsto (fun R : ℝ ↦ (1 - Real.exp (-s * R)) / R) (𝓝[>] 0) (𝓝 s) :=
  (tendsto_one_sub_exp_neg_mul_div s).mono_left (nhdsWithin_mono 0 fun _ hR ↦ ne_of_gt hR)

end Papers.arxiv_2609_17472

end
