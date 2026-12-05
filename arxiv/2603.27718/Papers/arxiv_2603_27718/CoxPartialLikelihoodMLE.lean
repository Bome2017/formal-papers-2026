module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heather Battey, Nancy Reid, "Induced
   replication and the assessment of models", arXiv:2603.27718 (v3),
   https://arxiv.org/abs/2603.27718. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_27718.CoxBlockSplitting
public import Papers.arxiv_2603_27718.CoxPartialLikelihoodBounds
public import Papers.arxiv_2603_27718.CoxScoreAsymptotics
public import Papers.arxiv_2603_27718.CoxScoreLindeberg
public import Papers.arxiv_2603_27718.PlugInAsymptotics
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Real
import Papers.arxiv_2603_27718.GaussianWeakConvergence
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Moments.Chebyshev

/-!
# Full-Sample Cox Partial-Likelihood MLE Consistency and Plug-In Block PIT Convergence

This module completes Section 7 (`secSynthetic`, `examplePH`, `eqPartialLik`,
`inducedRepl20261115.tex`, lines 682–716; note line 711 prints product index `l` with
`\mathscr{R}_j`) of H. S. Battey and N. Reid, *Induced replication and the assessment of models*
(`arXiv:2603.27718v3`), under standard Lean axioms:

* `Papers.«arxiv-2603.27718».tendsto_measureReal_not_exists_isMaxOn_coxPartialLogLikelihood`:
  existence of a global full-sample Cox partial-likelihood maximizer with probability tending to
  `1` as `N n → ∞`.
* `Papers.«arxiv-2603.27718».tendstoInMeasure_scale_mul_coxPartialLikelihood_mle`,
  `tendstoInMeasure_coxPartialLikelihood_mle`,
  `tendstoInMeasure_coxPartialLikelihood_mle_fixedSpace`:
  full-sample Cox partial-likelihood MLE consistency and `c n`-rate convergence
  (`(c n)^2 / N n → 0`, including `c n = √(b n)` when `N n = m n * b n` with `m n → ∞`).
* `Papers.«arxiv-2603.27718».tendstoInDistribution_blockCoxScore_plugIn_of_isCoxPHLaw`,
  `tendstoInDistribution_blockCoxScore_studentized_plugIn_of_isCoxPHLaw`,
  `tendstoInDistribution_blockCoxScore_plugIn_of_mle`: asymptotic normality and `Uniform(0, 1)` PIT
  convergence of population-normalized and Studentized block Cox scores with estimated `β_hat n`
  as `b n → ∞` and `m n → ∞`.
* `Papers.«arxiv-2603.27718».tendstoInDistribution_blockCoxScore_plugIn_fixed_block`: fixed-block
  plug-in continuity corollary via Section 4.3 (`secEstimateParam`, `eqUhat`, lines 375–377;
  formalized in `tendstoInDistribution_uhat`).
* `Papers.«arxiv-2603.27718».exists_coxPHLaw_nonvacuity_witness`: unconditional non-vacuity witness
  instantiating all standing Cox proportional-hazards hypotheses simultaneously.
-/

public section

namespace Papers.arxiv_2603_27718

open MeasureTheory ProbabilityTheory TauCeti.Probability Set Filter
open scoped ENNReal NNReal Topology

/-! ### Part 1: Full-sample Cox partial-likelihood MLE existence, consistency, and rate -/

section FullSampleCoxMLE

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [OpensMeasurableSpace E]

private lemma map_pi_comp_mle {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} [IsProbabilityMeasure μ] {f : α → β} (hf : Measurable f) (n : ℕ) :
    (Measure.pi fun _ : Fin n ↦ μ).map (fun x : Fin n → α ↦ fun i ↦ f (x i)) =
      Measure.pi fun _ : Fin n ↦ μ.map f := by
  have _ : IsProbabilityMeasure (μ.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  have hm : Measurable (fun x : Fin n → α ↦ fun i ↦ f (x i)) :=
    measurable_pi_iff.mpr fun i ↦ hf.comp (measurable_pi_apply i)
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have hpre : (fun x : Fin n → α ↦ fun i ↦ f (x i)) ⁻¹' Set.univ.pi s =
      Set.univ.pi fun i ↦ f ⁻¹' s i := by ext x; simp
  rw [hpre, Measure.pi_pi]
  exact Finset.prod_congr rfl fun i _ ↦ (Measure.map_apply hf (hs i)).symm

private lemma integrable_finset_sum_mle {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x :=
      funext fun x ↦ Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_mle {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x :=
      funext fun x ↦ Finset.sum_insert ha
    rw [hfun, integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_mle s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      Finset.sum_insert ha, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

omit [OpensMeasurableSpace E] in
private lemma coxPHLaw_triple_setup {μ : Measure (ℝ × Bool × E)} {μ₀ : Measure ℝ} {β_star : E}
    (hph : IsCoxPHLaw (μ.map fun x : ℝ × Bool × E ↦ (x.1, x.2.2)) μ₀ β_star) :
    IsProbabilityMeasure μ ∧
      ((μ.map fun x : ℝ × Bool × E ↦ (x.1, x.2.2)).map Prod.snd =
        μ.map fun x : ℝ × Bool × E ↦ x.2.2) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ x : ℝ × Bool × E ∂μ, ‖x.2.2‖ ≤ C := by
  have hproj_meas : Measurable (fun x : ℝ × Bool × E ↦ (x.1, x.2.2)) :=
    measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  have hprob : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hproj_meas.aemeasurable).mp
      ((isCoxPHLaw_def _ μ₀ β_star).mp hph).1
  have hmap_snd : (μ.map fun x : ℝ × Bool × E ↦ (x.1, x.2.2)).map Prod.snd =
      μ.map fun x : ℝ × Bool × E ↦ x.2.2 := by
    rw [Measure.map_map measurable_snd hproj_meas]; rfl
  obtain ⟨C, hC_nn, hC_proj⟩ := ae_bounded_of_isCoxPHLaw hph
  rw [hmap_snd] at hC_proj
  exact ⟨hprob, hmap_snd, C, hC_nn,
    ae_of_ae_map (measurable_snd.comp measurable_snd).aemeasurable hC_proj⟩

omit [InnerProductSpace ℝ E] [OpensMeasurableSpace E] in
private lemma ae_obs_norm_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure (ℝ × Bool × E)} [IsProbabilityMeasure μ] {N : ℕ} {C : ℝ}
    (hC_μ : ∀ᵐ x : ℝ × Bool × E ∂μ, ‖x.2.2‖ ≤ C) {obs : Ω → Fin N → ℝ × Bool × E}
    (hobs : HasLaw obs (Measure.pi fun _ : Fin N ↦ μ) P) :
    ∀ᵐ ω ∂P, ∀ k : Fin N, ‖(obs ω k).2.2‖ ≤ C :=
  ae_of_ae_map hobs.aemeasurable
    (hobs.map_eq ▸ ae_pi_mem_of_ae (S := {x : ℝ × Bool × E | ‖x.2.2‖ ≤ C}) hC_μ N)

private lemma coxAsympInfo_lipschitz_dir {μ : Measure (ℝ × E)} {μ₀ : Measure ℝ} {β_star : E}
    (hph : IsCoxPHLaw μ μ₀ β_star) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ u₁ u₂ : E,
      |coxAsympInfo μ β_star β_star u₁ - coxAsympInfo μ β_star β_star u₂| ≤
        K * (‖u₁‖ + ‖u₂‖) * ‖u₁ - u₂‖ := by
  let μ_Z := μ.map Prod.snd
  have _ : IsProbabilityMeasure μ_Z := isProb_snd_of_isCoxPHLaw hph
  obtain ⟨C, hC_nn, hC⟩ := ae_bounded_of_isCoxPHLaw hph
  set r₀ : ℝ := Real.exp (-(‖β_star‖ * C))
  set A : ℝ := Real.exp (‖β_star‖ * C) * C ^ 2
  refine ⟨2 * r₀⁻¹ * A, by positivity, fun u₁ u₂ ↦ ?_⟩
  have hint_g : ∀ u : E, IntegrableOn (fun x : ℝ ↦ coxAsympRiskTwo μ_Z β_star β_star u x -
      (coxAsympRiskOne μ_Z β_star β_star u x) ^ 2 / coxAsympRiskZero μ_Z β_star β_star x) (Ioi 0) :=
    fun u ↦ by
      have hae : AEStronglyMeasurable (fun x : ℝ ↦ coxAsympRiskTwo μ_Z β_star β_star u x -
          (coxAsympRiskOne μ_Z β_star β_star u x) ^ 2 / coxAsympRiskZero μ_Z β_star β_star x)
          (volume.restrict (Ioi 0)) :=
        (((continuous_coxAsympRiskTwo hC β_star β_star u).sub
          ((continuous_coxAsympRiskOne hC β_star β_star u).pow 2 |>.div
            (continuous_coxAsympRiskZero hC β_star β_star)
            fun x hx ↦ (coxAsympRiskZero_pos_of_nonneg hC β_star β_star hx).2.ne')).mono
          Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
      have hdom : IntegrableOn (fun x : ℝ ↦
          (Real.exp (‖β_star‖ * C) * (‖u‖ * max C 0) ^ 2) * Real.exp (-(r₀ * x))) (Ioi 0) :=
        ((integrableOn_exp_mul_Ioi (a := -r₀) (neg_lt_zero.mpr (Real.exp_pos _)) 0).congr_fun
          (fun _ _ ↦ by ring_nf) measurableSet_Ioi).const_mul _
      refine hdom.mono' hae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      obtain ⟨hnn, hle⟩ := coxAsympInfo_integrand_nonneg_and_le hC β_star β_star u hx.le
      rw [Real.norm_of_nonneg hnn]; exact hle.trans_eq (by ring)
  rw [coxAsympInfo_def, coxAsympInfo_def, ← integral_sub (hint_g u₁) (hint_g u₂)]
  have hdom : IntegrableOn (fun x : ℝ ↦ (2 * A * (‖u₁‖ + ‖u₂‖) * ‖u₁ - u₂‖) *
      Real.exp (-(r₀ * x))) (Ioi 0) :=
    ((integrableOn_exp_mul_Ioi (a := -r₀) (neg_lt_zero.mpr (Real.exp_pos _)) 0).congr_fun
      (fun _ _ ↦ by ring_nf) measurableSet_Ioi).const_mul _
  have hpt : ∀ x ∈ Ioi (0 : ℝ),
      |(coxAsympRiskTwo μ_Z β_star β_star u₁ x -
          (coxAsympRiskOne μ_Z β_star β_star u₁ x) ^ 2 / coxAsympRiskZero μ_Z β_star β_star x) -
        (coxAsympRiskTwo μ_Z β_star β_star u₂ x -
          (coxAsympRiskOne μ_Z β_star β_star u₂ x) ^ 2 / coxAsympRiskZero μ_Z β_star β_star x)| ≤
      (2 * A * (‖u₁‖ + ‖u₂‖) * ‖u₁ - u₂‖) * Real.exp (-(r₀ * x)) := by
    intro x hx; have hx_nn : 0 ≤ x := hx.le
    let w : E → ℝ := fun z ↦ Real.exp (-(coxRelativeRisk β_star z * x)) * coxRelativeRisk β_star z
    have hw_le : ∀ z, ‖z‖ ≤ C → w z ≤ Real.exp (-(r₀ * x)) * Real.exp (‖β_star‖ * C) := fun z hz ↦
      mul_le_mul (Real.exp_le_exp.mpr (by
        linarith [mul_le_mul_of_nonneg_right
          (exp_neg_le_coxRelativeRisk_of_norm_le β_star z hz) hx_nn]))
        (coxRelativeRisk_le_exp_of_norm_le β_star z hz) (coxRelativeRisk_pos _ _).le
        (Real.exp_pos _).le
    have hdiff1 : |coxAsympRiskOne μ_Z β_star β_star u₁ x -
      coxAsympRiskOne μ_Z β_star β_star u₂ x| ≤
        Real.exp (-(r₀ * x)) * Real.exp (‖β_star‖ * C) * C * ‖u₁ - u₂‖ := by
      rw [coxAsympRiskOne_def, coxAsympRiskOne_def,
        ← integral_sub (integrable_coxExpWeight_mul_inner hC β_star β_star u₁ hx_nn)
          (integrable_coxExpWeight_mul_inner hC β_star β_star u₂ hx_nn)]
      refine abs_integral_le_integral_abs.trans ((integral_mono_ae
        ((integrable_coxExpWeight_mul_inner hC β_star β_star u₁ hx_nn).sub
          (integrable_coxExpWeight_mul_inner hC β_star β_star u₂ hx_nn)).abs
        (integrable_const (Real.exp (-(r₀ * x)) * Real.exp (‖β_star‖ * C) * C * ‖u₁ - u₂‖))
        (hC.mono fun z hz ↦ ?_)).trans_eq (by simp))
      dsimp only [Pi.sub_apply]
      rw [← mul_sub, ← inner_sub_left, abs_mul,
        abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (coxRelativeRisk_pos _ _).le)]
      exact (mul_le_mul (hw_le z hz) ((abs_real_inner_le_norm (u₁ - u₂) z).trans
        (mul_le_mul_of_nonneg_left hz (norm_nonneg _))) (abs_nonneg _) (by positivity)).trans_eq
        (by ring)
    have hdiff2 : |coxAsympRiskTwo μ_Z β_star β_star u₁ x -
      coxAsympRiskTwo μ_Z β_star β_star u₂ x| ≤
        A * (‖u₁‖ + ‖u₂‖) * ‖u₁ - u₂‖ * Real.exp (-(r₀ * x)) := by
      have hint2 : ∀ u : E, Integrable (fun z ↦ w z * (inner ℝ u z) ^ 2) μ_Z := fun u ↦ by
        have hm : Measurable (fun z : E ↦ w z * (inner ℝ u z) ^ 2) :=
          ((Real.continuous_exp.measurable.comp
            ((measurable_coxRelativeRisk_score.mul measurable_const).neg)).mul
            measurable_coxRelativeRisk_score).mul
            ((continuous_const.inner continuous_id).measurable.pow_const 2)
        refine Integrable.of_bound hm.aestronglyMeasurable
          (Real.exp (‖β_star‖ * C) * (‖u‖ * C) ^ 2) (hC.mono fun z hz ↦ ?_)
        rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le
          (coxRelativeRisk_pos _ _).le) (sq_nonneg _))]
        have hin : (inner ℝ u z) ^ 2 ≤ (‖u‖ * C) ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) ((abs_real_inner_le_norm u z).trans
            (mul_le_mul_of_nonneg_left hz (norm_nonneg u))) 2
        exact mul_le_mul ((mul_le_of_le_one_left (coxRelativeRisk_pos _ _).le
          (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (coxRelativeRisk_pos _ _).le
            hx_nn)))).trans (coxRelativeRisk_le_exp_of_norm_le β_star z hz)) hin (sq_nonneg _)
          (Real.exp_pos _).le
      rw [coxAsympRiskTwo_def, coxAsympRiskTwo_def, ← integral_sub (hint2 u₁) (hint2 u₂)]
      refine abs_integral_le_integral_abs.trans ((integral_mono_ae
        ((hint2 u₁).sub (hint2 u₂)).abs
        (integrable_const (A * (‖u₁‖ + ‖u₂‖) * ‖u₁ - u₂‖ * Real.exp (-(r₀ * x))))
        (hC.mono fun z hz ↦ ?_)).trans_eq (by simp))
      dsimp only [Pi.sub_apply]
      rw [← mul_sub, sq_sub_sq, ← inner_add_left, ← inner_sub_left, abs_mul,
        abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (coxRelativeRisk_pos _ _).le), abs_mul]
      have h1 : |inner ℝ (u₁ + u₂) z| ≤ (‖u₁‖ + ‖u₂‖) * C :=
        (abs_real_inner_le_norm _ _).trans (mul_le_mul (norm_add_le u₁ u₂) hz (norm_nonneg _)
          (by positivity))
      have h2 : |inner ℝ (u₁ - u₂) z| ≤ ‖u₁ - u₂‖ * C :=
        (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hz (norm_nonneg _))
      exact (mul_le_mul (hw_le z hz) (mul_le_mul h1 h2 (abs_nonneg _) (by positivity))
        (by positivity) (by positivity)).trans_eq (by dsimp only [A]; ring)
    have hdiff_rat : |(coxAsympRiskOne μ_Z β_star β_star u₁ x) ^ 2 /
          coxAsympRiskZero μ_Z β_star β_star x -
        (coxAsympRiskOne μ_Z β_star β_star u₂ x) ^ 2 / coxAsympRiskZero μ_Z β_star β_star x| ≤
        A * (‖u₁‖ + ‖u₂‖) * ‖u₁ - u₂‖ * Real.exp (-(r₀ * x)) := by
      have hs0_pos := (coxAsympRiskZero_pos_of_nonneg hC β_star β_star hx_nn).2
      rw [← sub_div, sq_sub_sq, mul_div_assoc, abs_mul, abs_div, abs_of_pos hs0_pos]
      have hm1 := coxAsympMean_abs_le hC_nn hC β_star β_star u₁ hx_nn
      have hm2 := coxAsympMean_abs_le hC_nn hC β_star β_star u₂ hx_nn
      rw [coxAsympMean_def, abs_div, abs_of_pos hs0_pos, div_le_iff₀ hs0_pos] at hm1 hm2
      have hsum_le : |coxAsympRiskOne μ_Z β_star β_star u₁ x +
          coxAsympRiskOne μ_Z β_star β_star u₂ x| / coxAsympRiskZero μ_Z β_star β_star x ≤
          (‖u₁‖ + ‖u₂‖) * C := by
        rw [div_le_iff₀ hs0_pos]; exact (abs_add_le _ _).trans (by nlinarith)
      rw [← mul_div_assoc, mul_comm (|coxAsympRiskOne μ_Z β_star β_star u₁ x + _|),
        mul_div_assoc]
      exact (mul_le_mul hdiff1 hsum_le (div_nonneg (abs_nonneg _) hs0_pos.le)
        (by positivity)).trans_eq
        (by dsimp only [A]; ring)
    have htri : |(coxAsympRiskTwo μ_Z β_star β_star u₁ x -
          (coxAsympRiskOne μ_Z β_star β_star u₁ x) ^ 2 / coxAsympRiskZero μ_Z β_star β_star x) -
        (coxAsympRiskTwo μ_Z β_star β_star u₂ x -
          (coxAsympRiskOne μ_Z β_star β_star u₂ x) ^ 2 / coxAsympRiskZero μ_Z β_star β_star x)| ≤
        |coxAsympRiskTwo μ_Z β_star β_star u₁ x - coxAsympRiskTwo μ_Z β_star β_star u₂ x| +
        |(coxAsympRiskOne μ_Z β_star β_star u₁ x) ^ 2 / coxAsympRiskZero μ_Z β_star β_star x -
          (coxAsympRiskOne μ_Z β_star β_star u₂ x) ^ 2 / coxAsympRiskZero μ_Z β_star β_star x| := by
      rw [show (coxAsympRiskTwo μ_Z β_star β_star u₁ x -
          (coxAsympRiskOne μ_Z β_star β_star u₁ x) ^ 2 / coxAsympRiskZero μ_Z β_star β_star x) -
        (coxAsympRiskTwo μ_Z β_star β_star u₂ x -
          (coxAsympRiskOne μ_Z β_star β_star u₂ x) ^ 2 / coxAsympRiskZero μ_Z β_star β_star x) =
        (coxAsympRiskTwo μ_Z β_star β_star u₁ x - coxAsympRiskTwo μ_Z β_star β_star u₂ x) -
        ((coxAsympRiskOne μ_Z β_star β_star u₁ x) ^ 2 / coxAsympRiskZero μ_Z β_star β_star x -
          (coxAsympRiskOne μ_Z β_star β_star u₂ x) ^ 2 / coxAsympRiskZero μ_Z β_star β_star x) by
        ring]
      exact abs_sub _ _
    exact (htri.trans (add_le_add hdiff2 hdiff_rat)).trans_eq (by ring)
  have hI_exp : ∫ x in Ioi (0 : ℝ), Real.exp (-(r₀ * x)) = r₀⁻¹ := by
    simpa [neg_mul] using integral_exp_mul_Ioi (a := -r₀) (neg_lt_zero.mpr (Real.exp_pos _)) (0 : ℝ)
  refine abs_integral_le_integral_abs.trans ((setIntegral_mono_on ((hint_g u₁).sub (hint_g u₂)).abs
    hdom measurableSet_Ioi hpt).trans_eq ?_)
  rw [integral_const_mul, hI_exp]; dsimp only [r₀, A]; ring

private lemma exists_pos_inf_coxAsympInfo_sphere [FiniteDimensional ℝ E] [Nontrivial E]
    {μ : Measure (ℝ × E)} {μ₀ : Measure ℝ} {β_star : E} (hph : IsCoxPHLaw μ μ₀ β_star)
    (hnondeg : ∀ v : E, v ≠ 0 → ¬ ∃ c : ℝ, ∀ᵐ z ∂(μ.map Prod.snd), inner ℝ v z = c) :
    ∃ lam_min : ℝ, 0 < lam_min ∧ ∀ u : E, ‖u‖ = 1 → lam_min ≤ coxAsympInfo μ β_star β_star u := by
  obtain ⟨K, _, hlip⟩ := coxAsympInfo_lipschitz_dir hph
  have hcont : Continuous (coxAsympInfo μ β_star β_star) := by
    rw [Metric.continuous_iff]; intro u ε hε
    refine ⟨min 1 (ε / (K * (2 * ‖u‖ + 1) + 1)), lt_min zero_lt_one (by positivity), fun w hw ↦ ?_⟩
    rw [Real.dist_eq]
    have hdw : ‖w - u‖ < min 1 (ε / (K * (2 * ‖u‖ + 1) + 1)) := by rwa [dist_eq_norm] at hw
    have hw_le : ‖w‖ ≤ ‖u‖ + 1 := by
      have := norm_sub_norm_le w u; linarith [(lt_min_iff.mp hdw).1]
    have h2 : K * (‖w‖ + ‖u‖) * ‖w - u‖ ≤ (K * (2 * ‖u‖ + 1) + 1) * ‖w - u‖ := by
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have hK : 0 ≤ K := by nlinarith [hlip 0 0]
      nlinarith
    have hpos : 0 < K * (2 * ‖u‖ + 1) + 1 := by positivity
    exact (hlip w u).trans_lt (h2.trans_lt
      ((mul_lt_mul_of_pos_left (lt_min_iff.mp hdw).2 hpos).trans_eq (mul_div_cancel₀ _ hpos.ne')))
  obtain ⟨u₀, hu₀_mem, hu₀_min⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr zero_le_one) hcont.continuousOn
  have hu₀_ne : u₀ ≠ 0 := by
    intro h0; rw [mem_sphere_zero_iff_norm, h0, norm_zero] at hu₀_mem; norm_num at hu₀_mem
  exact ⟨coxAsympInfo μ β_star β_star u₀, (coxAsympInfo_pos_iff hph β_star u₀).mpr
    (hnondeg u₀ hu₀_ne), fun u hu ↦ hu₀_min (mem_sphere_zero_iff_norm.mpr hu)⟩

private lemma tendsto_measureReal_inf_sphere_coxInfoQuadForm [FiniteDimensional ℝ E] [Nontrivial E]
    {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {μ : Measure (ℝ × Bool × E)} {μ₀ : Measure ℝ} {β_star : E}
    (h₀ : IsBaselineSurvival μ₀)
    (hph : IsCoxPHLaw (μ.map fun x : ℝ × Bool × E ↦ (x.1, x.2.2)) μ₀ β_star)
    (huncens : ∀ᵐ x ∂μ, x.2.1 = true)
    (hnondeg : ∀ v : E, v ≠ 0 →
      ¬ ∃ c : ℝ, ∀ᵐ z ∂(μ.map fun x : ℝ × Bool × E ↦ x.2.2), inner ℝ v z = c)
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    {obs : (n : ℕ) → Ω n → Fin (N n) → ℝ × Bool × E}
    (hobs : ∀ n, HasLaw (obs n) (Measure.pi fun _ : Fin (N n) ↦ μ) (P n)) :
    ∃ lam_min : ℝ, 0 < lam_min ∧
      Tendsto (fun n ↦ (P n).real {ω | ∃ u : E, ‖u‖ = 1 ∧
        (N n : ℝ)⁻¹ * coxInfoQuadForm (fun k ↦ (obs n ω k).1) (fun k ↦ (obs n ω k).2.1)
          (fun k ↦ (obs n ω k).2.2) β_star u < lam_min / 2}) atTop (𝓝 0) := by
  obtain ⟨hprob, hmap_snd, C, _, hC_μ⟩ := coxPHLaw_triple_setup hph
  obtain ⟨lam_min, hlam_pos, hlam_inf⟩ := exists_pos_inf_coxAsympInfo_sphere hph
    (fun v hv ↦ hmap_snd.symm ▸ hnondeg v hv)
  set δ : ℝ := lam_min / (32 * (C ^ 2 + 1))
  obtain ⟨t, ht_sub, ht_fin, ht_cov⟩ := Metric.finite_approx_of_totallyBounded
    (isCompact_sphere (0 : E) 1).totallyBounded δ (by positivity)
  let F : Finset E := ht_fin.toFinset
  refine ⟨lam_min, hlam_pos, ?_⟩
  have hsum_lim : Tendsto (fun n ↦ ∑ u₀ ∈ F, (P n).real {ω | lam_min / 4 ≤
      |(N n : ℝ)⁻¹ * coxInfoQuadForm (fun k ↦ (obs n ω k).1) (fun k ↦ (obs n ω k).2.1)
        (fun k ↦ (obs n ω k).2.2) β_star u₀ -
      coxAsympInfo (μ.map fun x : ℝ × Bool × E ↦ (x.1, x.2.2)) β_star β_star u₀|}) atTop (𝓝 0) := by
    have hpt_lim : ∀ u₀ ∈ F, Tendsto (fun n ↦ (P n).real {ω | lam_min / 4 ≤
        |(N n : ℝ)⁻¹ * coxInfoQuadForm (fun k ↦ (obs n ω k).1) (fun k ↦ (obs n ω k).2.1)
          (fun k ↦ (obs n ω k).2.2) β_star u₀ -
        coxAsympInfo (μ.map fun x : ℝ × Bool × E ↦ (x.1, x.2.2)) β_star β_star u₀|}) atTop (𝓝 0) :=
      fun u₀ _ ↦ tendstoInMeasure_coxInfoQuadForm_of_isCoxPHLaw h₀ hph huncens hN hobs (v := u₀)
        (lam_min / 4) (by positivity)
    classical
    have hfin : ∀ s : Finset E,
        (∀ u₀ ∈ s, Tendsto (fun n ↦ (P n).real {ω | lam_min / 4 ≤
          |(N n : ℝ)⁻¹ * coxInfoQuadForm (fun k ↦ (obs n ω k).1) (fun k ↦ (obs n ω k).2.1)
            (fun k ↦ (obs n ω k).2.2) β_star u₀ -
          coxAsympInfo (μ.map fun x : ℝ × Bool × E ↦ (x.1, x.2.2)) β_star β_star u₀|})
          atTop (𝓝 0)) →
        Tendsto (fun n ↦ ∑ u₀ ∈ s, (P n).real {ω | lam_min / 4 ≤
          |(N n : ℝ)⁻¹ * coxInfoQuadForm (fun k ↦ (obs n ω k).1) (fun k ↦ (obs n ω k).2.1)
            (fun k ↦ (obs n ω k).2.2) β_star u₀ -
          coxAsympInfo (μ.map fun x : ℝ × Bool × E ↦ (x.1, x.2.2)) β_star β_star u₀|})
          atTop (𝓝 0) := by
      intro s hs
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        have hsum_eq : (fun n ↦ ∑ u₀ ∈ insert a s, (P n).real {ω | lam_min / 4 ≤
            |(N n : ℝ)⁻¹ * coxInfoQuadForm (fun k ↦ (obs n ω k).1) (fun k ↦ (obs n ω k).2.1)
              (fun k ↦ (obs n ω k).2.2) β_star u₀ -
            coxAsympInfo (μ.map fun x : ℝ × Bool × E ↦ (x.1, x.2.2)) β_star β_star u₀|}) =
            fun n ↦ (P n).real {ω | lam_min / 4 ≤
              |(N n : ℝ)⁻¹ * coxInfoQuadForm (fun k ↦ (obs n ω k).1) (fun k ↦ (obs n ω k).2.1)
                (fun k ↦ (obs n ω k).2.2) β_star a -
              coxAsympInfo (μ.map fun x : ℝ × Bool × E ↦ (x.1, x.2.2)) β_star β_star a|} +
            ∑ u₀ ∈ s, (P n).real {ω | lam_min / 4 ≤
              |(N n : ℝ)⁻¹ * coxInfoQuadForm (fun k ↦ (obs n ω k).1) (fun k ↦ (obs n ω k).2.1)
                (fun k ↦ (obs n ω k).2.2) β_star u₀ -
              coxAsympInfo (μ.map fun x : ℝ × Bool × E ↦ (x.1, x.2.2)) β_star β_star u₀|} :=
          funext fun n ↦ Finset.sum_insert ha
        rw [hsum_eq]
        simpa using (hs a (Finset.mem_insert_self a s)).add
          (ih fun u hu ↦ hs u (Finset.mem_insert_of_mem hu))
    exact hfin F hpt_lim
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hsum_lim
  filter_upwards with n
  have hsub_ae : ∀ᵐ ω ∂(P n),
      (∃ u : E, ‖u‖ = 1 ∧ (N n : ℝ)⁻¹ * coxInfoQuadForm (fun k ↦ (obs n ω k).1)
        (fun k ↦ (obs n ω k).2.1) (fun k ↦ (obs n ω k).2.2) β_star u < lam_min / 2) →
      ω ∈ ⋃ u₀ ∈ F, {ω | lam_min / 4 ≤
        |(N n : ℝ)⁻¹ * coxInfoQuadForm (fun k ↦ (obs n ω k).1) (fun k ↦ (obs n ω k).2.1)
          (fun k ↦ (obs n ω k).2.2) β_star u₀ -
        coxAsympInfo (μ.map fun x : ℝ × Bool × E ↦ (x.1, x.2.2)) β_star β_star u₀|} := by
    filter_upwards [ae_obs_norm_le hC_μ (hobs n)] with ω hω ⟨u, hu1, hlt⟩
    rcases mem_iUnion₂.mp (ht_cov (mem_sphere_zero_iff_norm.mpr hu1)) with ⟨u₀, hu₀_t, hu_ball⟩
    have hu₀1 : ‖u₀‖ = 1 := mem_sphere_zero_iff_norm.mp (ht_sub hu₀_t)
    have hlip_emp := abs_coxInfoQuadForm_sub_le (fun k ↦ (obs n ω k).1) (fun k ↦ (obs n ω k).2.1)
      (fun k ↦ (obs n ω k).2.2) hω β_star u u₀ hu1.le hu₀1.le
    have hdist : ‖u - u₀‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hu_ball
    have hdiff_lt : 8 * C ^ 2 * ‖u - u₀‖ ≤ lam_min / 4 := by
      have hC_le : 8 * C ^ 2 ≤ 8 * (C ^ 2 + 1) := by linarith
      calc 8 * C ^ 2 * ‖u - u₀‖
          ≤ 8 * (C ^ 2 + 1) * δ :=
            mul_le_mul hC_le hdist.le (norm_nonneg _) (by positivity)
        _ = lam_min / 4 := by
            dsimp only [δ]; field_simp [show (C ^ 2 + 1 : ℝ) ≠ 0 by positivity]; ring
    have hinfo_u₀ := hlam_inf u₀ hu₀1
    refine mem_iUnion₂.mpr ⟨u₀, ht_fin.mem_toFinset.mpr hu₀_t, ?_⟩
    simp only [mem_ofPred_eq]
    have h1 := (abs_le.mp hlip_emp).1
    have h2 := neg_le_abs ((N n : ℝ)⁻¹ * coxInfoQuadForm (fun k ↦ (obs n ω k).1)
      (fun k ↦ (obs n ω k).2.1) (fun k ↦ (obs n ω k).2.2) β_star u₀ -
      coxAsympInfo (μ.map fun x : ℝ × Bool × E ↦ (x.1, x.2.2)) β_star β_star u₀)
    linarith
  exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae
    (hsub_ae.mono fun ω hω hmem ↦ hω hmem))).trans (measureReal_biUnion_finset_le _ _)

private lemma measurable_coxWeightedScore_Ioi_pi (N : ℕ) (β_star v : E) :
    Measurable (fun X : Fin N → ℝ × E ↦ coxWeightedScore (fun k ↦ coxRelativeRisk β_star (X k).2)
      (fun k ↦ inner ℝ (X k).2 v) ((Ioi (0 : ℝ)).indicator (fun _ ↦ 1)) (fun k ↦ (X k).1)) := by
  have heq : (fun X : Fin N → ℝ × E ↦ coxWeightedScore (fun k ↦ coxRelativeRisk β_star (X k).2)
      (fun k ↦ inner ℝ (X k).2 v) ((Ioi (0 : ℝ)).indicator (fun _ ↦ 1)) (fun k ↦ (X k).1)) =
      fun X ↦ ∑ i : Fin N, ((Ioi (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) (X i).1) *
        (inner ℝ (X i).2 v - (∑ j : Fin N, if (X i).1 ≤ (X j).1 then
          coxRelativeRisk β_star (X j).2 * inner ℝ (X j).2 v else 0) /
        (∑ j : Fin N, if (X i).1 ≤ (X j).1 then coxRelativeRisk β_star (X j).2 else 0)) := by
    ext X; rw [coxWeightedScore_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [coxWeightedMean_apply]
    have hf : ∀ g : Fin N → ℝ, ∑ j ∈ coxRiskSet (fun k ↦ (X k).1) i, g j =
        ∑ j : Fin N, if (X i).1 ≤ (X j).1 then g j else 0 := fun g ↦ by
      rw [← Finset.sum_filter]
      exact Finset.sum_congr (by ext j; simp [mem_coxRiskSet_iff]) fun _ _ ↦ rfl
    rw [hf, hf]
  rw [heq]; refine Finset.measurable_sum _ fun i _ ↦ ?_
  have he_i : Measurable (fun X : Fin N → ℝ × E ↦ (X i).1) :=
    measurable_fst.comp (measurable_pi_apply i)
  refine ((measurable_const.indicator measurableSet_Ioi).comp he_i).mul
    ((((continuous_id.inner continuous_const : Continuous fun x : E ↦ inner ℝ x v).measurable.comp
      (measurable_snd.comp (measurable_pi_apply i))).sub
    ((Finset.measurable_sum _ fun j _ ↦ Measurable.ite
      (measurableSet_le he_i (measurable_fst.comp (measurable_pi_apply j)))
      ((measurable_coxRelativeRisk_score.comp (measurable_snd.comp (measurable_pi_apply j))).mul
        ((continuous_id.inner continuous_const : Continuous fun x : E ↦ inner ℝ x v).measurable.comp
          (measurable_snd.comp (measurable_pi_apply j)))) measurable_const).div
    (Finset.measurable_sum _ fun j _ ↦ Measurable.ite
      (measurableSet_le he_i (measurable_fst.comp (measurable_pi_apply j)))
      (measurable_coxRelativeRisk_score.comp (measurable_snd.comp (measurable_pi_apply j)))
      measurable_const))))

private lemma integral_sq_inner_coxScore_pi_le {μ : Measure (ℝ × Bool × E)} {μ₀ : Measure ℝ}
    {β_star : E} (h₀ : IsBaselineSurvival μ₀)
    (hph : IsCoxPHLaw (μ.map fun x : ℝ × Bool × E ↦ (x.1, x.2.2)) μ₀ β_star)
    (huncens : ∀ᵐ x ∂μ, x.2.1 = true)
    {C : ℝ} (hC : ∀ᵐ z ∂((μ.map fun x : ℝ × Bool × E ↦ (x.1, x.2.2)).map Prod.snd), ‖z‖ ≤ C)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : ℕ} {obs : Ω → Fin N → ℝ × Bool × E}
    (hobs : HasLaw obs (Measure.pi fun _ : Fin N ↦ μ) P) (v : E) :
    Integrable (fun ω ↦ (inner ℝ (coxScore (fun k ↦ (obs ω k).1) (fun k ↦ (obs ω k).2.1)
      (fun k ↦ (obs ω k).2.2) β_star) v) ^ 2) P ∧
    ∫ ω, (inner ℝ (coxScore (fun k ↦ (obs ω k).1) (fun k ↦ (obs ω k).2.1)
      (fun k ↦ (obs ω k).2.2) β_star) v) ^ 2 ∂P ≤ 4 * (‖v‖ * C) ^ 2 * (N : ℝ) := by
  let proj : ℝ × Bool × E → ℝ × E := fun x ↦ (x.1, x.2.2)
  have hproj_meas : Measurable proj := measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  let μ' : Measure (ℝ × E) := μ.map proj
  obtain ⟨hprob, _, _, _, _⟩ := coxPHLaw_triple_setup hph
  have _ : IsProbabilityMeasure (μ'.map Prod.snd) := isProb_snd_of_isCoxPHLaw hph
  let ν : Measure (ℝ × E) := ((μ'.map Prod.snd) ⊗ₘ coxExpKernel β_star).map Prod.swap
  have hlam_meas : Measurable (cumHazardFun μ₀) := by
    have heq : cumHazardFun μ₀ = fun t ↦ -Real.log (survivalFun μ₀ t) :=
      funext fun t ↦ cumHazardFun_def μ₀ t
    rw [heq]; exact (Real.measurable_log.comp (antitone_survivalFun μ₀).measurable).neg
  let ψ : ℝ × Bool × E → ℝ × E := fun x ↦ (cumHazardFun μ₀ x.1, x.2.2)
  have hψ_meas : Measurable ψ :=
    (hlam_meas.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)
  have hmap_ψ : μ.map ψ = ν := by
    let ψ' : ℝ × E → ℝ × E := fun p ↦ (cumHazardFun μ₀ p.1, p.2)
    have hψ'_meas : Measurable ψ' := (hlam_meas.comp measurable_fst).prodMk measurable_snd
    have hcomp : ψ = ψ' ∘ proj := rfl
    rw [hcomp, ← Measure.map_map hψ'_meas hproj_meas]
    exact map_cumHazardFun_prod_of_isCoxPHLaw h₀ hph
  let Φ : (Fin N → ℝ × Bool × E) → (Fin N → ℝ × E) := fun f k ↦ ψ (f k)
  have hΦ_meas : Measurable Φ := measurable_pi_iff.mpr fun k ↦ hψ_meas.comp (measurable_pi_apply k)
  let G : (Fin N → ℝ × E) → ℝ := fun X ↦
    (coxWeightedScore (fun k ↦ coxRelativeRisk β_star (X k).2) (fun k ↦ inner ℝ (X k).2 v)
      ((Ioi (0 : ℝ)).indicator (fun _ ↦ 1)) (fun k ↦ (X k).1)) ^ 2
  have hG_meas : Measurable G := (measurable_coxWeightedScore_Ioi_pi N β_star v).pow_const 2
  have hP_Φ : HasLaw (Φ ∘ obs) (Measure.pi fun _ : Fin N ↦ ν) P := by
    refine ⟨hΦ_meas.comp_aemeasurable hobs.aemeasurable, ?_⟩
    rw [← AEMeasurable.map_map_of_aemeasurable hΦ_meas.aemeasurable hobs.aemeasurable, hobs.map_eq,
      map_pi_comp_mle hψ_meas N, hmap_ψ]
  have hobs' : HasLaw (fun ω k ↦ proj (obs ω k)) (Measure.pi fun _ : Fin N ↦ μ') P := by
    have hm : Measurable (fun f : Fin N → ℝ × Bool × E ↦ fun k ↦ proj (f k)) :=
      measurable_pi_iff.mpr fun k ↦ hproj_meas.comp (measurable_pi_apply k)
    refine ⟨hm.comp_aemeasurable hobs.aemeasurable, ?_⟩
    change P.map ((fun f : Fin N → ℝ × Bool × E ↦ fun k ↦ proj (f k)) ∘ obs) = _
    rw [← AEMeasurable.map_map_of_aemeasurable hm.aemeasurable hobs.aemeasurable, hobs.map_eq]
    exact map_pi_comp_mle hproj_meas N
  have hord := ae_order_iff_cumHazardFun_pi h₀ hph hobs'
  have hunc : ∀ᵐ ω ∂P, ∀ k : Fin N, (obs ω k).2.1 = true :=
    ae_of_ae_map hobs.aemeasurable
      (hobs.map_eq ▸ ae_pi_mem_of_ae (S := {x : ℝ × Bool × E | x.2.1 = true}) huncens N)
  have hpos_ae : ∀ᵐ ω ∂P, ∀ k : Fin N, 0 < (Φ (obs ω) k).1 ∧ ‖(Φ (obs ω) k).2‖ ≤ C :=
    ae_of_ae_map hP_Φ.aemeasurable (hP_Φ.map_eq ▸ ae_pi_mem_of_ae
      (S := {p : ℝ × E | 0 < p.1 ∧ ‖p.2‖ ≤ C}) (ae_pos_and_norm_le_coxExpSwap hC β_star) N)
  have hae_eq : (fun ω ↦ (inner ℝ (coxScore (fun k ↦ (obs ω k).1) (fun k ↦ (obs ω k).2.1)
      (fun k ↦ (obs ω k).2.2) β_star) v) ^ 2) =ᵐ[P] (fun ω ↦ G (Φ (obs ω))) := by
    filter_upwards [hord, hunc, hpos_ae] with ω hω_ord hω_unc hω_pos
    have hδ : (fun k ↦ (obs ω k).2.1) = fun _ ↦ true := funext hω_unc
    rw [hδ, coxScore_congr_order (fun i j ↦ hω_ord i j),
      ← coxWeightedScore_one_eq_inner_coxScore]
    dsimp only [G, Φ, ψ]; congr 1
    rw [coxWeightedScore_apply, coxWeightedScore_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk_pos : (0 : ℝ) < cumHazardFun μ₀ (obs ω k).1 := (hω_pos k).1
    simp [hk_pos, mem_Ioi, proj]
  have hG_int : Integrable G (Measure.pi fun _ : Fin N ↦ ν) := by
    refine Integrable.of_bound hG_meas.aestronglyMeasurable (((N : ℝ) * (2 * (‖v‖ * C))) ^ 2)
      ((ae_pi_mem_of_ae (S := {p : ℝ × E | 0 < p.1 ∧ ‖p.2‖ ≤ C})
        (ae_pos_and_norm_le_coxExpSwap hC β_star) N).mono fun X hX ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2; rw [coxWeightedScore_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦ ?_).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]))
    have hf1 : |(Ioi (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) (X i).1| ≤ 1 := by
      by_cases hi : (X i).1 ∈ Ioi 0 <;> simp [hi]
    have hw1 : |inner ℝ (X i).2 v| ≤ ‖v‖ * C := by
      rw [real_inner_comm]
      exact (abs_real_inner_le_norm v (X i).2).trans
        (mul_le_mul_of_nonneg_left (hX i).2 (norm_nonneg v))
    have hm1 := coxWeightedMean_abs_le (fun j ↦ (hX j).2) β_star v i (e := fun k ↦ (X k).1)
    rw [abs_mul]
    have hsub_abs : |inner ℝ (X i).2 v -
        coxWeightedMean (fun k ↦ coxRelativeRisk β_star (X k).2)
          (fun k ↦ inner ℝ (X k).2 v) (fun k ↦ (X k).1) i| ≤ 2 * (‖v‖ * C) := by
      calc |inner ℝ (X i).2 v -
            coxWeightedMean (fun k ↦ coxRelativeRisk β_star (X k).2)
              (fun k ↦ inner ℝ (X k).2 v) (fun k ↦ (X k).1) i|
          ≤ |inner ℝ (X i).2 v| +
            |coxWeightedMean (fun k ↦ coxRelativeRisk β_star (X k).2)
              (fun k ↦ inner ℝ (X k).2 v) (fun k ↦ (X k).1) i| := abs_sub _ _
        _ ≤ ‖v‖ * C + ‖v‖ * C := add_le_add hw1 hm1
        _ = 2 * (‖v‖ * C) := by ring
    exact (mul_le_mul hf1 hsub_abs (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  refine ⟨((integrable_map_measure hG_meas.aestronglyMeasurable hP_Φ.aemeasurable).mp
    (hP_Φ.map_eq.symm ▸ hG_int)).congr hae_eq.symm, ?_⟩
  rw [integral_congr_ae hae_eq]
  have hint_comp := hP_Φ.integral_comp hG_meas.aestronglyMeasurable
  dsimp only [Function.comp_apply] at hint_comp
  rw [hint_comp]
  let φ : (Fin N → E) × (Fin N → ℝ) → (Fin N → ℝ × E) := fun p i ↦ (p.2 i, p.1 i)
  have hφ : Measurable φ := measurable_pi_iff.mpr fun i ↦
    ((measurable_pi_apply i).comp measurable_snd).prodMk
      ((measurable_pi_apply i).comp measurable_fst)
  have hP_eq := pi_coxExpKernel_eq_map N (μ'.map Prod.snd) β_star
  have hG_comp : Integrable (fun q ↦ G (φ q))
      ((Measure.pi fun _ : Fin N ↦ μ'.map Prod.snd) ⊗ₘ coxExpPiKernel N β_star) :=
    (integrable_map_measure hG_meas.aestronglyMeasurable hφ.aemeasurable).mp (hP_eq ▸ hG_int)
  rw [hP_eq, integral_map hφ.aemeasurable hG_meas.aestronglyMeasurable,
    Measure.integral_compProd hG_comp]
  refine (integral_mono_ae hG_comp.integral_compProd
    (integrable_const (4 * (‖v‖ * C) ^ 2 * (N : ℝ))) ?_).trans_eq (by simp)
  filter_upwards [ae_pi_mem_of_ae (S := {z : E | ‖z‖ ≤ C}) hC N] with z hz
  rw [Kernel.prodMkLeft_apply, coxExpPiKernel_apply]
  have hw : ∀ i : Fin N, |inner ℝ (z i) v| ≤ ‖v‖ * C := fun i ↦ by
    rw [real_inner_comm]
    exact (abs_real_inner_le_norm v (z i)).trans (mul_le_mul_of_nonneg_left (hz i) (norm_nonneg v))
  dsimp only [G, φ]
  exact (integral_coxWeightedScore_sq_indicator_Ioi_le (fun i ↦ coxRelativeRisk β_star (z i))
    (fun i ↦ inner ℝ (z i) v) (fun i ↦ coxRelativeRisk_pos β_star (z i)) hw le_rfl).trans_eq
    (by simp)

private lemma tendsto_measureReal_scale_norm_coxScore_ge [FiniteDimensional ℝ E]
    {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {μ : Measure (ℝ × Bool × E)} {μ₀ : Measure ℝ} {β_star : E}
    (h₀ : IsBaselineSurvival μ₀)
    (hph : IsCoxPHLaw (μ.map fun x : ℝ × Bool × E ↦ (x.1, x.2.2)) μ₀ β_star)
    (huncens : ∀ᵐ x ∂μ, x.2.1 = true)
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    {c : ℕ → ℝ} (hc : Tendsto (fun n ↦ (c n) ^ 2 / (N n : ℝ)) atTop (𝓝 0))
    {obs : (n : ℕ) → Ω n → Fin (N n) → ℝ × Bool × E}
    (hobs : ∀ n, HasLaw (obs n) (Measure.pi fun _ : Fin (N n) ↦ μ) (P n))
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n ↦ (P n).real {ω | δ ≤ |c n| * ‖(N n : ℝ)⁻¹ •
      coxScore (fun k ↦ (obs n ω k).1) (fun k ↦ (obs n ω k).2.1)
        (fun k ↦ (obs n ω k).2.2) β_star‖}) atTop (𝓝 0) := by
  obtain ⟨C, _, hC⟩ := ae_bounded_of_isCoxPHLaw hph
  let d := Module.finrank ℝ E
  let e : OrthonormalBasis (Fin d) ℝ E := stdOrthonormalBasis ℝ E
  have hbound_lim : Tendsto (fun n ↦ ((4 * (d : ℝ) * C ^ 2) * ((c n) ^ 2 / (N n : ℝ))) / δ ^ 2)
      atTop (𝓝 0) := by
    simpa [mul_zero, zero_div] using (hc.const_mul (4 * (d : ℝ) * C ^ 2)).div_const (δ ^ 2)
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hbound_lim
  filter_upwards [hN.eventually (eventually_ge_atTop 1)] with n hn
  have hN_pos : (0 : ℝ) < (N n : ℝ) := Nat.cast_pos.mpr (by omega)
  let Y : Ω n → ℝ := fun ω ↦ |c n| * ‖(N n : ℝ)⁻¹ •
    coxScore (fun k ↦ (obs n ω k).1) (fun k ↦ (obs n ω k).2.1)
      (fun k ↦ (obs n ω k).2.2) β_star‖
  have hY_sq : (fun ω ↦ ‖Y ω‖ ^ 2) = fun ω ↦
      ((c n) ^ 2 * ((N n : ℝ)⁻¹) ^ 2) * ∑ j : Fin d,
        (inner ℝ (coxScore (fun k ↦ (obs n ω k).1) (fun k ↦ (obs n ω k).2.1)
          (fun k ↦ (obs n ω k).2.2) β_star) (e j)) ^ 2 := by
    ext ω; dsimp only [Y]
    rw [Real.norm_eq_abs, sq_abs, mul_pow, sq_abs, norm_smul, Real.norm_of_nonneg
      (inv_nonneg.mpr hN_pos.le), mul_pow, ← mul_assoc]
    congr 1
    rw [← e.sum_sq_norm_inner_right (coxScore (fun k ↦ (obs n ω k).1) (fun k ↦ (obs n ω k).2.1)
      (fun k ↦ (obs n ω k).2.2) β_star)]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [real_inner_comm, Real.norm_eq_abs, sq_abs]
  have hcomp := fun j : Fin d ↦
    integral_sq_inner_coxScore_pi_le h₀ hph huncens hC (hobs n) (e j)
  have hY_sq_int : Integrable (fun ω ↦ ‖Y ω‖ ^ 2) (P n) := by
    rw [hY_sq]; exact (integrable_finset_sum_mle _ fun j _ ↦ (hcomp j).1).const_mul _
  have hcheb := TauCeti.meas_ge_le_integral_norm_sq_div_sq hY_sq_int hδ
  have hset_eq : {ω : Ω n | δ ≤ Y ω} = {ω : Ω n | δ ≤ ‖Y ω‖} := by
    ext ω; simp [Y, Real.norm_eq_abs]
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hset_eq ▸ hcheb)
  rw [ENNReal.toReal_ofReal (div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (sq_nonneg _))] at hr
  refine hr.trans (div_le_div_of_nonneg_right ?_ (sq_nonneg _))
  rw [hY_sq, integral_const_mul, integral_finset_sum_mle _ fun j _ ↦ (hcomp j).1]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦
    (hcomp j).2.trans_eq (by rw [e.orthonormal.1 j, one_mul])) (by positivity)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hN_pos.ne']

/-- Existence of a global full-sample Cox partial-likelihood maximizer with probability tending
to `1` as `N n → ∞`. -/
theorem tendsto_measureReal_not_exists_isMaxOn_coxPartialLogLikelihood [FiniteDimensional ℝ E]
    {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {μ : Measure (ℝ × Bool × E)} {μ₀ : Measure ℝ} {β_star : E}
    (h₀ : IsBaselineSurvival μ₀)
    (hph : IsCoxPHLaw (μ.map fun x : ℝ × Bool × E ↦ (x.1, x.2.2)) μ₀ β_star)
    (huncens : ∀ᵐ x ∂μ, x.2.1 = true)
    (hnondeg : ∀ v : E, v ≠ 0 →
      ¬ ∃ c : ℝ, ∀ᵐ z ∂(μ.map fun x : ℝ × Bool × E ↦ x.2.2), inner ℝ v z = c)
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    {obs : (n : ℕ) → Ω n → Fin (N n) → ℝ × Bool × E}
    (hobs : ∀ n, HasLaw (obs n) (Measure.pi fun _ : Fin (N n) ↦ μ) (P n)) :
    Tendsto (fun n ↦ (P n).real {ω | ¬ ∃ β_hat : E,
      IsMaxOn (coxPartialLogLikelihood (fun k ↦ (obs n ω k).1) (fun k ↦ (obs n ω k).2.1)
        (fun k ↦ (obs n ω k).2.2)) Set.univ β_hat}) atTop (𝓝 0) := by
  by_cases hnt : Nontrivial E
  · have : Nontrivial E := hnt
    obtain ⟨hprob, _, C, _, hC_μ⟩ := coxPHLaw_triple_setup hph
    obtain ⟨lam_min, hlam_pos, hinf_lim⟩ :=
      tendsto_measureReal_inf_sphere_coxInfoQuadForm h₀ hph huncens hnondeg hN hobs
    set κ : ℝ := Real.exp (-(2 * C)) * (lam_min / 2) / 4
    have hc1 : Tendsto (fun n ↦ (1 : ℝ) ^ 2 / (N n : ℝ)) atTop (𝓝 0) :=
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hN)).congr fun n ↦ by
        simp
    have hsc1 := tendsto_measureReal_scale_norm_coxScore_ge h₀ hph huncens hN hc1 hobs
      (by positivity : 0 < κ)
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
      (by simpa using hinf_lim.add hsc1)
    filter_upwards [hN.eventually (eventually_ge_atTop 1)] with n hn
    have hsub_ae : ∀ᵐ ω ∂(P n),
        (¬ ∃ β_hat : E, IsMaxOn (coxPartialLogLikelihood (fun k ↦ (obs n ω k).1)
          (fun k ↦ (obs n ω k).2.1) (fun k ↦ (obs n ω k).2.2)) Set.univ β_hat) →
        (∃ u : E, ‖u‖ = 1 ∧ (N n : ℝ)⁻¹ * coxInfoQuadForm (fun k ↦ (obs n ω k).1)
          (fun k ↦ (obs n ω k).2.1) (fun k ↦ (obs n ω k).2.2) β_star u < lam_min / 2) ∨
        κ ≤ |(1 : ℝ)| * ‖(N n : ℝ)⁻¹ • coxScore (fun k ↦ (obs n ω k).1)
          (fun k ↦ (obs n ω k).2.1) (fun k ↦ (obs n ω k).2.2) β_star‖ := by
      filter_upwards [ae_obs_norm_le hC_μ (hobs n)] with ω hω hno
      by_contra hnot; push Not at hnot; rw [abs_one, one_mul] at hnot
      obtain ⟨β_hat, hmax_hat, _⟩ := exists_isMaxOn_coxPartialLogLikelihood hn
        (fun k ↦ (obs n ω k).1) (fun k ↦ (obs n ω k).2.1) (fun k ↦ (obs n ω k).2.2) hω
        (by positivity : 0 < lam_min / 2) zero_lt_one le_rfl hnot.1 (by simpa [κ] using hnot.2)
      exact hno ⟨β_hat, hmax_hat⟩
    have hmono : {ω : Ω n | ¬ ∃ β_hat : E, IsMaxOn (coxPartialLogLikelihood
          (fun k ↦ (obs n ω k).1) (fun k ↦ (obs n ω k).2.1) (fun k ↦ (obs n ω k).2.2))
          Set.univ β_hat} ≤ᵐ[P n]
        {ω : Ω n | ∃ u : E, ‖u‖ = 1 ∧ (N n : ℝ)⁻¹ * coxInfoQuadForm (fun k ↦ (obs n ω k).1)
          (fun k ↦ (obs n ω k).2.1) (fun k ↦ (obs n ω k).2.2) β_star u < lam_min / 2} ∪
        {ω : Ω n | κ ≤ |(1 : ℝ)| * ‖(N n : ℝ)⁻¹ • coxScore (fun k ↦ (obs n ω k).1)
          (fun k ↦ (obs n ω k).2.1) (fun k ↦ (obs n ω k).2.2) β_star‖} :=
      hsub_ae.mono fun ω hω (hmem : ¬ _) ↦ hω hmem
    have hu := measureReal_union_le
      {ω : Ω n | ∃ u : E, ‖u‖ = 1 ∧ (N n : ℝ)⁻¹ * coxInfoQuadForm (fun k ↦ (obs n ω k).1)
        (fun k ↦ (obs n ω k).2.1) (fun k ↦ (obs n ω k).2.2) β_star u < lam_min / 2}
      {ω : Ω n | κ ≤ |(1 : ℝ)| * ‖(N n : ℝ)⁻¹ • coxScore (fun k ↦ (obs n ω k).1)
        (fun k ↦ (obs n ω k).2.1) (fun k ↦ (obs n ω k).2.2) β_star‖} (μ := P n)
    have hle : (P n).real {ω | ¬ ∃ β_hat : E, IsMaxOn (coxPartialLogLikelihood
        (fun k ↦ (obs n ω k).1) (fun k ↦ (obs n ω k).2.1)
        (fun k ↦ (obs n ω k).2.2)) Set.univ β_hat} ≤ _ :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hmono)
    simpa only [abs_one, one_mul] using hle.trans hu
  · have : Subsingleton E := not_nontrivial_iff_subsingleton.mp hnt
    refine tendsto_const_nhds.congr fun n ↦ ?_
    have hempty : {ω : Ω n | ¬ ∃ β_hat : E, IsMaxOn (coxPartialLogLikelihood
        (fun k ↦ (obs n ω k).1) (fun k ↦ (obs n ω k).2.1) (fun k ↦ (obs n ω k).2.2))
        Set.univ β_hat} = ∅ :=
      eq_empty_of_forall_notMem fun ω hω ↦ hω ⟨β_star, fun β _ ↦ by
        rw [Subsingleton.elim β β_star]
        exact le_rfl⟩
    rw [hempty, measureReal_empty]

/-- Scaled rate of convergence in probability for the full-sample Cox partial-likelihood MLE:
for any sequence `c : ℕ → ℝ` with `(c n)^2 / N n → 0` (such as `c n = √(b n)` when
`N n = m n * b n` with `m n → ∞`) and any estimator `β_hat` attaining the global partial-likelihood
maximum whenever it exists, `β_hat n ω` is a global maximizer with probability tending to `1` and
`‖c n • (β_hat n ω - β_star)‖ →_P 0`. -/
theorem tendstoInMeasure_scale_mul_coxPartialLikelihood_mle [FiniteDimensional ℝ E]
    {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {μ : Measure (ℝ × Bool × E)} {μ₀ : Measure ℝ} {β_star : E}
    (h₀ : IsBaselineSurvival μ₀)
    (hph : IsCoxPHLaw (μ.map fun x : ℝ × Bool × E ↦ (x.1, x.2.2)) μ₀ β_star)
    (huncens : ∀ᵐ x ∂μ, x.2.1 = true)
    (hnondeg : ∀ v : E, v ≠ 0 →
      ¬ ∃ c : ℝ, ∀ᵐ z ∂(μ.map fun x : ℝ × Bool × E ↦ x.2.2), inner ℝ v z = c)
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    {c : ℕ → ℝ} (hc : Tendsto (fun n ↦ (c n) ^ 2 / (N n : ℝ)) atTop (𝓝 0))
    {obs : (n : ℕ) → Ω n → Fin (N n) → ℝ × Bool × E}
    (hobs : ∀ n, HasLaw (obs n) (Measure.pi fun _ : Fin (N n) ↦ μ) (P n))
    {β_hat : (n : ℕ) → Ω n → E}
    (hmax : ∀ n ω, (∃ β : E, IsMaxOn (coxPartialLogLikelihood (fun k ↦ (obs n ω k).1)
        (fun k ↦ (obs n ω k).2.1) (fun k ↦ (obs n ω k).2.2)) Set.univ β) →
      IsMaxOn (coxPartialLogLikelihood (fun k ↦ (obs n ω k).1) (fun k ↦ (obs n ω k).2.1)
        (fun k ↦ (obs n ω k).2.2)) Set.univ (β_hat n ω)) :
    Tendsto (fun n ↦ (P n).real {ω | ¬ IsMaxOn (coxPartialLogLikelihood (fun k ↦ (obs n ω k).1)
      (fun k ↦ (obs n ω k).2.1) (fun k ↦ (obs n ω k).2.2)) Set.univ (β_hat n ω)}) atTop (𝓝 0) ∧
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ (P n).real {ω | ε ≤ ‖c n • (β_hat n ω - β_star)‖}) atTop (𝓝 0) := by
  have hex_lim := tendsto_measureReal_not_exists_isMaxOn_coxPartialLogLikelihood
    h₀ hph huncens hnondeg hN hobs
  let A_set : (n : ℕ) → Set (Ω n) := fun n ↦ {ω | ¬ IsMaxOn (coxPartialLogLikelihood
    (fun k ↦ (obs n ω k).1) (fun k ↦ (obs n ω k).2.1) (fun k ↦ (obs n ω k).2.2)) Set.univ
    (β_hat n ω)}
  let B_set : (n : ℕ) → Set (Ω n) := fun n ↦ {ω | ¬ ∃ β : E, IsMaxOn (coxPartialLogLikelihood
    (fun k ↦ (obs n ω k).1) (fun k ↦ (obs n ω k).2.1) (fun k ↦ (obs n ω k).2.2)) Set.univ β}
  refine ⟨squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg)
    (Filter.Eventually.of_forall fun n ↦ measureReal_mono (show A_set n ⊆ B_set n from
      fun ω hω hex ↦ hω (hmax n ω hex)))
    hex_lim, fun ε hε ↦ ?_⟩
  by_cases hnt : Nontrivial E
  · have : Nontrivial E := hnt
    obtain ⟨hprob, _, C, _, hC_μ⟩ := coxPHLaw_triple_setup hph
    obtain ⟨lam_min, hlam_pos, hinf_lim⟩ :=
      tendsto_measureReal_inf_sphere_coxInfoQuadForm h₀ hph huncens hnondeg hN hobs
    set κ : ℝ := Real.exp (-(2 * C)) * (lam_min / 2) / 4
    have hκ_pos : 0 < κ := by positivity
    have hc1 : Tendsto (fun n ↦ (1 : ℝ) ^ 2 / (N n : ℝ)) atTop (𝓝 0) :=
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hN)).congr fun n ↦ by
        simp
    have hsc1 := tendsto_measureReal_scale_norm_coxScore_ge h₀ hph huncens hN hc1 hobs hκ_pos
    have hsc2 := tendsto_measureReal_scale_norm_coxScore_ge h₀ hph huncens hN hc hobs
      (mul_pos hκ_pos hε)
    have hsum_lim := (hinf_lim.add hsc1).add hsc2
    rw [add_zero, add_zero] at hsum_lim
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hsum_lim
    filter_upwards [hN.eventually (eventually_ge_atTop 1)] with n hn
    have hsub_ae : ∀ᵐ ω ∂(P n),
        ε ≤ ‖c n • (β_hat n ω - β_star)‖ →
        (∃ u : E, ‖u‖ = 1 ∧ (N n : ℝ)⁻¹ * coxInfoQuadForm (fun k ↦ (obs n ω k).1)
          (fun k ↦ (obs n ω k).2.1) (fun k ↦ (obs n ω k).2.2) β_star u < lam_min / 2) ∨
        κ ≤ |(1 : ℝ)| * ‖(N n : ℝ)⁻¹ • coxScore (fun k ↦ (obs n ω k).1)
          (fun k ↦ (obs n ω k).2.1) (fun k ↦ (obs n ω k).2.2) β_star‖ ∨
        κ * ε ≤ |c n| * ‖(N n : ℝ)⁻¹ • coxScore (fun k ↦ (obs n ω k).1)
          (fun k ↦ (obs n ω k).2.1) (fun k ↦ (obs n ω k).2.2) β_star‖ := by
      filter_upwards [ae_obs_norm_le hC_μ (hobs n)] with ω hω hge
      rw [norm_smul, Real.norm_eq_abs] at hge
      by_cases hcn : c n = 0
      · rw [hcn, abs_zero, zero_mul] at hge; linarith
      have hcn_pos : 0 < |c n| := abs_pos.mpr hcn
      by_contra hnot; push Not at hnot
      obtain ⟨hinfo_good, hsc1_lt, hsc2_lt⟩ := hnot
      rw [abs_one, one_mul] at hsc1_lt
      let r : ℝ := min 1 (ε / |c n|)
      have hr_pos : 0 < r := lt_min zero_lt_one (div_pos hε hcn_pos)
      have hsc_lt : ‖(N n : ℝ)⁻¹ • coxScore (fun k ↦ (obs n ω k).1) (fun k ↦ (obs n ω k).2.1)
          (fun k ↦ (obs n ω k).2.2) β_star‖ < κ * r := by
        dsimp only [r]; rw [mul_min_of_nonneg _ _ hκ_pos.le, mul_one, lt_min_iff]
        refine ⟨hsc1_lt, ?_⟩
        rw [← mul_div_assoc, lt_div_iff₀ hcn_pos]
        rwa [mul_comm] at hsc2_lt
      obtain ⟨β_ex, hmax_ex, _⟩ := exists_isMaxOn_coxPartialLogLikelihood hn
        (fun k ↦ (obs n ω k).1) (fun k ↦ (obs n ω k).2.1) (fun k ↦ (obs n ω k).2.2) hω
        (by positivity : 0 < lam_min / 2) hr_pos (min_le_left _ _) hinfo_good hsc_lt
      have hloc := norm_sub_lt_of_isMaxOn_coxPartialLogLikelihood hn
        (fun k ↦ (obs n ω k).1) (fun k ↦ (obs n ω k).2.1) (fun k ↦ (obs n ω k).2.2) hω
        (by positivity : 0 < lam_min / 2) hr_pos (min_le_left _ _) hinfo_good hsc_lt
        (hmax n ω ⟨β_ex, hmax_ex⟩ (mem_univ β_star))
      have hlt_eps : |c n| * ‖β_hat n ω - β_star‖ < ε :=
        (mul_lt_mul_of_pos_left (hloc.trans_le (min_le_right _ _)) hcn_pos).trans_eq
          (mul_div_cancel₀ _ hcn_pos.ne')
      linarith
    let S₁ : Set (Ω n) := {ω | ∃ u : E, ‖u‖ = 1 ∧ (N n : ℝ)⁻¹ * coxInfoQuadForm
      (fun k ↦ (obs n ω k).1) (fun k ↦ (obs n ω k).2.1) (fun k ↦ (obs n ω k).2.2) β_star u <
        lam_min / 2}
    let S₂ : Set (Ω n) := {ω | κ ≤ |(1 : ℝ)| * ‖(N n : ℝ)⁻¹ • coxScore (fun k ↦ (obs n ω k).1)
      (fun k ↦ (obs n ω k).2.1) (fun k ↦ (obs n ω k).2.2) β_star‖}
    let S₃ : Set (Ω n) := {ω | κ * ε ≤ |c n| * ‖(N n : ℝ)⁻¹ • coxScore (fun k ↦ (obs n ω k).1)
      (fun k ↦ (obs n ω k).2.1) (fun k ↦ (obs n ω k).2.2) β_star‖}
    have hmono : {ω : Ω n | ε ≤ ‖c n • (β_hat n ω - β_star)‖} ≤ᵐ[P n] (S₁ ∪ S₂) ∪ S₃ :=
      hsub_ae.mono fun ω hω (hmem : ε ≤ _) ↦ by
        rcases hω hmem with h1 | h2 | h3
        · exact Or.inl (Or.inl h1)
        · exact Or.inl (Or.inr h2)
        · exact Or.inr h3
    have hle : (P n).real {ω | ε ≤ ‖c n • (β_hat n ω - β_star)‖} ≤ (P n).real ((S₁ ∪ S₂) ∪ S₃) :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hmono)
    have hadd_le : (P n).real ((S₁ ∪ S₂) ∪ S₃) ≤ ((P n).real S₁ + (P n).real S₂) + (P n).real S₃ :=
      (measureReal_union_le (S₁ ∪ S₂) S₃).trans (add_le_add (measureReal_union_le S₁ S₂) le_rfl)
    exact hle.trans (hadd_le.trans_eq (by ring))
  · have : Subsingleton E := not_nontrivial_iff_subsingleton.mp hnt
    refine tendsto_const_nhds.congr fun n ↦ ?_
    have hempty : {ω : Ω n | ε ≤ ‖c n • (β_hat n ω - β_star)‖} = ∅ :=
      eq_empty_of_forall_notMem fun ω hω ↦ by
        have hsub : β_hat n ω - β_star = 0 := Subsingleton.elim _ _
        simp [hsub] at hω; linarith
    rw [hempty, measureReal_empty]

/-- Full-sample Cox partial-likelihood MLE consistency: `‖β_hat n ω - β_star‖ →_P 0` as
`N n → ∞`. -/
theorem tendstoInMeasure_coxPartialLikelihood_mle [FiniteDimensional ℝ E]
    {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {μ : Measure (ℝ × Bool × E)} {μ₀ : Measure ℝ} {β_star : E}
    (h₀ : IsBaselineSurvival μ₀)
    (hph : IsCoxPHLaw (μ.map fun x : ℝ × Bool × E ↦ (x.1, x.2.2)) μ₀ β_star)
    (huncens : ∀ᵐ x ∂μ, x.2.1 = true)
    (hnondeg : ∀ v : E, v ≠ 0 →
      ¬ ∃ c : ℝ, ∀ᵐ z ∂(μ.map fun x : ℝ × Bool × E ↦ x.2.2), inner ℝ v z = c)
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    {obs : (n : ℕ) → Ω n → Fin (N n) → ℝ × Bool × E}
    (hobs : ∀ n, HasLaw (obs n) (Measure.pi fun _ : Fin (N n) ↦ μ) (P n))
    {β_hat : (n : ℕ) → Ω n → E}
    (hmax : ∀ n ω, (∃ β : E, IsMaxOn (coxPartialLogLikelihood (fun k ↦ (obs n ω k).1)
        (fun k ↦ (obs n ω k).2.1) (fun k ↦ (obs n ω k).2.2)) Set.univ β) →
      IsMaxOn (coxPartialLogLikelihood (fun k ↦ (obs n ω k).1) (fun k ↦ (obs n ω k).2.1)
        (fun k ↦ (obs n ω k).2.2)) Set.univ (β_hat n ω)) :
    Tendsto (fun n ↦ (P n).real {ω | ¬ IsMaxOn (coxPartialLogLikelihood (fun k ↦ (obs n ω k).1)
      (fun k ↦ (obs n ω k).2.1) (fun k ↦ (obs n ω k).2.2)) Set.univ (β_hat n ω)}) atTop (𝓝 0) ∧
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ (P n).real {ω | ε ≤ ‖β_hat n ω - β_star‖}) atTop (𝓝 0) := by
  have hc1 : Tendsto (fun n ↦ (1 : ℝ) ^ 2 / (N n : ℝ)) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hN)).congr fun n ↦ by
      simp
  have h := tendstoInMeasure_scale_mul_coxPartialLikelihood_mle h₀ hph huncens hnondeg hN hc1
    hobs hmax
  exact ⟨h.1, fun ε hε ↦ by simpa using h.2 ε hε⟩

/-- Fixed-probability-space `TendstoInMeasure` formulation of full-sample Cox partial-likelihood
MLE consistency (`β_hat n →_P β_star`). -/
theorem tendstoInMeasure_coxPartialLikelihood_mle_fixedSpace [FiniteDimensional ℝ E]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure (ℝ × Bool × E)} {μ₀ : Measure ℝ} {β_star : E}
    (h₀ : IsBaselineSurvival μ₀)
    (hph : IsCoxPHLaw (μ.map fun x : ℝ × Bool × E ↦ (x.1, x.2.2)) μ₀ β_star)
    (huncens : ∀ᵐ x ∂μ, x.2.1 = true)
    (hnondeg : ∀ v : E, v ≠ 0 →
      ¬ ∃ c : ℝ, ∀ᵐ z ∂(μ.map fun x : ℝ × Bool × E ↦ x.2.2), inner ℝ v z = c)
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    {obs : (n : ℕ) → Ω → Fin (N n) → ℝ × Bool × E}
    (hobs : ∀ n, HasLaw (obs n) (Measure.pi fun _ : Fin (N n) ↦ μ) P)
    {β_hat : ℕ → Ω → E}
    (hmax : ∀ n ω, (∃ β : E, IsMaxOn (coxPartialLogLikelihood (fun k ↦ (obs n ω k).1)
        (fun k ↦ (obs n ω k).2.1) (fun k ↦ (obs n ω k).2.2)) Set.univ β) →
      IsMaxOn (coxPartialLogLikelihood (fun k ↦ (obs n ω k).1) (fun k ↦ (obs n ω k).2.1)
        (fun k ↦ (obs n ω k).2.2)) Set.univ (β_hat n ω)) :
    TendstoInMeasure P β_hat atTop (fun _ ↦ β_star) := by
  rw [tendstoInMeasure_iff_norm]; intro ε hε
  have h := (tendstoInMeasure_coxPartialLikelihood_mle (P := fun _ : ℕ ↦ P)
    h₀ hph huncens hnondeg hN hobs hmax).2 ε hε
  have hlim : Tendsto (fun n ↦ ENNReal.ofReal (P.real {ω | ε ≤ ‖β_hat n ω - β_star‖}))
      atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact (ENNReal.continuous_ofReal.tendsto 0).comp h
  refine hlim.congr fun n ↦ ?_
  dsimp only [Measure.real]
  rw [ENNReal.ofReal_toReal (measure_ne_top P _)]

end FullSampleCoxMLE

/-! ### Part 2: Plug-in block score asymptotic normality and uniform PIT convergence -/

section PlugInBlockCoxAsymptotics

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E]

private lemma measurable_coxRiskSum_prod (b : ℕ) (i : Fin b) :
    Measurable fun p : (Fin b → ℝ × Bool × E) × E ↦
      coxRiskSum (fun k ↦ (p.1 k).1) (fun k ↦ (p.1 k).2.2) p.2 i := by
  have heq : (fun p : (Fin b → ℝ × Bool × E) × E ↦
      coxRiskSum (fun k ↦ (p.1 k).1) (fun k ↦ (p.1 k).2.2) p.2 i) =
      fun p ↦ ∑ j : Fin b,
        if (p.1 i).1 ≤ (p.1 j).1 then Real.exp (inner ℝ p.2 (p.1 j).2.2) else 0 := by
    ext p; rw [coxRiskSum_def, coxRiskSet_def, Finset.sum_filter]
  rw [heq]
  refine Finset.measurable_sum Finset.univ fun j _ ↦ Measurable.ite
    (measurableSet_le (measurable_fst.comp ((measurable_pi_apply i).comp measurable_fst))
      (measurable_fst.comp ((measurable_pi_apply j).comp measurable_fst)))
    (Real.continuous_exp.measurable.comp (continuous_inner.measurable.comp
      (measurable_snd.prodMk
        (measurable_snd.comp (measurable_snd.comp ((measurable_pi_apply j).comp measurable_fst))))))
    measurable_const

private lemma measurable_coxRiskWeight_prod (b : ℕ) (i j : Fin b) :
    Measurable fun p : (Fin b → ℝ × Bool × E) × E ↦
      coxRiskWeight (fun k ↦ (p.1 k).1) (fun k ↦ (p.1 k).2.2) p.2 i j := by
  have heq : (fun p : (Fin b → ℝ × Bool × E) × E ↦
      coxRiskWeight (fun k ↦ (p.1 k).1) (fun k ↦ (p.1 k).2.2) p.2 i j) =
      fun p ↦ if (p.1 i).1 ≤ (p.1 j).1 then
        Real.exp (inner ℝ p.2 (p.1 j).2.2) /
          coxRiskSum (fun k ↦ (p.1 k).1) (fun k ↦ (p.1 k).2.2) p.2 i
        else 0 := funext fun _ ↦ coxRiskWeight_eq_ite _ _ _ _ _
  rw [heq]
  exact Measurable.ite
    (measurableSet_le (measurable_fst.comp ((measurable_pi_apply i).comp measurable_fst))
      (measurable_fst.comp ((measurable_pi_apply j).comp measurable_fst)))
    ((Real.continuous_exp.measurable.comp (continuous_inner.measurable.comp
      (measurable_snd.prodMk (measurable_snd.comp (measurable_snd.comp
        ((measurable_pi_apply j).comp measurable_fst)))))).div (measurable_coxRiskSum_prod b i))
    measurable_const

private lemma measurable_coxRiskMean_prod (b : ℕ) (i : Fin b) :
    Measurable fun p : (Fin b → ℝ × Bool × E) × E ↦
      coxRiskMean (fun k ↦ (p.1 k).1) (fun k ↦ (p.1 k).2.2) p.2 i := by
  have heq : (fun p : (Fin b → ℝ × Bool × E) × E ↦
      coxRiskMean (fun k ↦ (p.1 k).1) (fun k ↦ (p.1 k).2.2) p.2 i) =
      fun p ↦ ∑ j : Fin b,
        coxRiskWeight (fun k ↦ (p.1 k).1) (fun k ↦ (p.1 k).2.2) p.2 i j • (p.1 j).2.2 := by
    ext p; rw [coxRiskMean_def]
    exact Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ by
      rw [coxRiskWeight_of_notMem hj, zero_smul]
  rw [heq]
  exact Finset.measurable_sum Finset.univ fun j _ ↦
    (measurable_coxRiskWeight_prod b i j).smul
      (measurable_snd.comp (measurable_snd.comp ((measurable_pi_apply j).comp measurable_fst)))

private lemma measurable_coxScore_prod (b : ℕ) :
    Measurable fun p : (Fin b → ℝ × Bool × E) × E ↦
      coxScore (fun k ↦ (p.1 k).1) (fun k ↦ (p.1 k).2.1) (fun k ↦ (p.1 k).2.2) p.2 := by
  have heq : (fun p : (Fin b → ℝ × Bool × E) × E ↦
      coxScore (fun k ↦ (p.1 k).1) (fun k ↦ (p.1 k).2.1) (fun k ↦ (p.1 k).2.2) p.2) =
      fun p ↦ ∑ i : Fin b, if (p.1 i).2.1 = true then
        (p.1 i).2.2 - coxRiskMean (fun k ↦ (p.1 k).1) (fun k ↦ (p.1 k).2.2) p.2 i else 0 := by
    ext p; rw [coxScore_def, Finset.sum_filter]
  rw [heq]
  exact Finset.measurable_sum Finset.univ fun i _ ↦ Measurable.ite
    ((measurable_fst.comp (measurable_snd.comp ((measurable_pi_apply i).comp measurable_fst)))
      (measurableSet_singleton true))
    ((measurable_snd.comp (measurable_snd.comp
      ((measurable_pi_apply i).comp measurable_fst))).sub (measurable_coxRiskMean_prod b i))
    measurable_const

private lemma measurable_coxInfoQuadForm_prod (b : ℕ) (v : E) :
    Measurable fun p : (Fin b → ℝ × Bool × E) × E ↦
      coxInfoQuadForm (fun k ↦ (p.1 k).1) (fun k ↦ (p.1 k).2.1) (fun k ↦ (p.1 k).2.2) p.2 v := by
  have heq : (fun p : (Fin b → ℝ × Bool × E) × E ↦
      coxInfoQuadForm (fun k ↦ (p.1 k).1) (fun k ↦ (p.1 k).2.1) (fun k ↦ (p.1 k).2.2) p.2 v) =
      fun p ↦ ∑ i : Fin b, if (p.1 i).2.1 = true then
        ∑ j : Fin b, coxRiskWeight (fun k ↦ (p.1 k).1) (fun k ↦ (p.1 k).2.2) p.2 i j *
          (inner ℝ v ((p.1 j).2.2 -
            coxRiskMean (fun k ↦ (p.1 k).1) (fun k ↦ (p.1 k).2.2) p.2 i)) ^ 2
        else 0 := by
    ext p; rw [coxInfoQuadForm_def, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; split_ifs <;> [skip; rfl]
    exact Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ by
      rw [coxRiskWeight_of_notMem hj, zero_mul]
  rw [heq]
  refine Finset.measurable_sum Finset.univ fun i _ ↦ Measurable.ite
    ((measurable_fst.comp (measurable_snd.comp ((measurable_pi_apply i).comp measurable_fst)))
      (measurableSet_singleton true)) ?_ measurable_const
  exact Finset.measurable_sum Finset.univ fun j _ ↦
    (measurable_coxRiskWeight_prod b i j).mul
      (((continuous_const.inner continuous_id).measurable.comp ((measurable_snd.comp
        (measurable_snd.comp ((measurable_pi_apply j).comp measurable_fst))).sub
        (measurable_coxRiskMean_prod b i))).pow_const 2)

private lemma abs_sqrt_sub_one_le_mle {x : ℝ} (hx : 0 ≤ x) : |√x - 1| ≤ |x - 1| := by
  have h1 : (√x - 1) * (√x + 1) = x - 1 := by nlinarith [Real.sq_sqrt hx]
  have h2 : 1 ≤ √x + 1 := by linarith [Real.sqrt_nonneg x]
  calc |√x - 1| = |√x - 1| * 1 := (mul_one _).symm
    _ ≤ |√x - 1| * (√x + 1) := mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
    _ = |x - 1| := by rw [← abs_of_pos (by linarith : 0 < √x + 1), ← abs_mul, h1]

/-- Plug-in block Cox score asymptotic normality and `Uniform(0, 1)` PIT convergence when
`√(b n) * ‖β_hat n ω - β_star‖ →_P 0` (Section 7, `examplePH`, `eqPartialLik`, lines 682–716). -/
theorem tendstoInDistribution_blockCoxScore_plugIn_of_isCoxPHLaw
    {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {μ : Measure (ℝ × Bool × E)} {μ₀ : Measure ℝ} {β_star v : E}
    (h₀ : IsBaselineSurvival μ₀)
    (hph : IsCoxPHLaw (μ.map fun x : ℝ × Bool × E ↦ (x.1, x.2.2)) μ₀ β_star)
    (huncens : ∀ᵐ x ∂μ, x.2.1 = true)
    (hnonconst : ¬ ∃ c : ℝ, ∀ᵐ z ∂(μ.map fun x : ℝ × Bool × E ↦ x.2.2), inner ℝ v z = c)
    {m b : ℕ → ℕ} (hb : Tendsto b atTop atTop) (j : (n : ℕ) → Fin (m n))
    [∀ n, MeasurableSpace (Equiv.Perm (Fin (m n * b n)))]
    [∀ n, MeasurableSingletonClass (Equiv.Perm (Fin (m n * b n)))]
    {obs : (n : ℕ) → Ω n → Fin (m n * b n) → ℝ × Bool × E}
    (hobs : ∀ n, HasLaw (obs n) (Measure.pi fun _ : Fin (m n * b n) ↦ μ) (P n))
    {π : (n : ℕ) → Ω n → Equiv.Perm (Fin (m n * b n))}
    (hπ : ∀ n, AEMeasurable (π n) (P n))
    (hindep : ∀ n, IndepFun (π n) (obs n) (P n))
    {β_hat : (n : ℕ) → Ω n → E} (hβ_aem : ∀ n, AEMeasurable (β_hat n) (P n))
    (hrate : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ (P n).real {ω | ε ≤ √(b n : ℝ) * ‖β_hat n ω - β_star‖}) atTop (𝓝 0)) :
    let I_inf : ℝ := coxAsympInfo (μ.map fun x : ℝ × Bool × E ↦ (x.1, x.2.2)) β_star β_star v
    let S_hat : (n : ℕ) → Ω n → ℝ := fun n ω ↦ (√(I_inf * (b n : ℝ)))⁻¹ *
      inner ℝ (blockCoxScore (m n) (b n) (π n ω) (fun i ↦ (obs n ω i).1)
        (fun i ↦ (obs n ω i).2.1) (fun i ↦ (obs n ω i).2.2) (j n) (β_hat n ω)) v
    TendstoInDistribution S_hat atTop (id : ℝ → ℝ) P (gaussianReal 0 1) ∧
    TendstoInDistribution (fun n ω ↦ cdf (gaussianReal 0 1) (S_hat n ω)) atTop (id : ℝ → ℝ) P
      (uniformMeasure 0 1) := by
  intro I_inf S_hat
  obtain ⟨hprob, hmap_snd, C, _, hC_μ⟩ := coxPHLaw_triple_setup hph
  have hI_pos : 0 < I_inf := by
    dsimp only [I_inf]; rw [coxAsympInfo_pos_iff hph β_star v, hmap_snd]; exact hnonconst
  have hstar_clt := (tendstoInDistribution_blockCoxScore_of_isCoxPHLaw h₀ hph huncens hnonconst
    hb j hobs hπ hindep).1
  have hShat_aem : ∀ n, AEMeasurable (S_hat n) (P n) := fun n ↦ by
    have hblk := (measurable_blockSplit (m n) (b n)).comp_aemeasurable
      ((hπ n).prodMk (hobs n).aemeasurable)
    have hsc := (measurable_coxScore_prod (b n)).comp_aemeasurable
      (((measurable_pi_apply (j n)).comp_aemeasurable hblk).prodMk (hβ_aem n))
    exact (((continuous_id.inner
      (continuous_const : Continuous fun _ : E ↦ v)).measurable.comp_aemeasurable
      hsc).const_mul (√(I_inf * (b n : ℝ)))⁻¹).congr
      (Filter.Eventually.of_forall fun ω ↦ by
        simp only [Function.comp_apply, id_eq, blockCoxScore_apply, S_hat])
  have hShat_clt : TendstoInDistribution S_hat atTop (id : ℝ → ℝ) P (gaussianReal 0 1) := by
    refine tendstoInDistribution_of_tendsto_measure_dist_ge hstar_clt hShat_aem fun ε hε ↦ ?_
    set L : ℝ := (√I_inf)⁻¹ * (4 * C ^ 2 * ‖v‖) + 1
    have hL_pos : 0 < L := by positivity
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
      (hrate (ε / L) (div_pos hε hL_pos))
    filter_upwards [hb.eventually (eventually_ge_atTop 1)] with n hn
    have hb_pos : (0 : ℝ) < (b n : ℝ) := Nat.cast_pos.mpr (by omega)
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [ae_obs_norm_le hC_μ (hobs n)] with ω hω hmem
    simp only [Real.dist_eq, S_hat] at hmem ⊢
    have hlip := norm_coxScore_sub_le
      (fun k : Fin (b n) ↦ (obs n ω (blockSplitIndex (m n) (b n) (π n ω) (j n) k)).1)
      (fun k : Fin (b n) ↦ (obs n ω (blockSplitIndex (m n) (b n) (π n ω) (j n) k)).2.1)
      (fun k : Fin (b n) ↦ (obs n ω (blockSplitIndex (m n) (b n) (π n ω) (j n) k)).2.2)
      (fun k ↦ hω _) β_star (β_hat n ω)
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hb_pos.le)] at hlip
    have hdiff_le : |(√(I_inf * (b n : ℝ)))⁻¹ * inner ℝ (blockCoxScore (m n) (b n) (π n ω)
          (fun i ↦ (obs n ω i).1) (fun i ↦ (obs n ω i).2.1) (fun i ↦ (obs n ω i).2.2) (j n)
          (β_hat n ω)) v -
        (√(I_inf * (b n : ℝ)))⁻¹ * inner ℝ (blockCoxScore (m n) (b n) (π n ω)
          (fun i ↦ (obs n ω i).1) (fun i ↦ (obs n ω i).2.1) (fun i ↦ (obs n ω i).2.2) (j n)
          β_star) v| ≤ L * (√(b n : ℝ) * ‖β_hat n ω - β_star‖) := by
      rw [← mul_sub, ← inner_sub_left, abs_mul, abs_of_pos (inv_pos.mpr
        (Real.sqrt_pos.mpr (mul_pos hI_pos hb_pos))), Real.sqrt_mul hI_pos.le, mul_inv]
      have hin : |inner ℝ (blockCoxScore (m n) (b n) (π n ω) (fun i ↦ (obs n ω i).1)
            (fun i ↦ (obs n ω i).2.1) (fun i ↦ (obs n ω i).2.2) (j n) (β_hat n ω) -
          blockCoxScore (m n) (b n) (π n ω) (fun i ↦ (obs n ω i).1)
            (fun i ↦ (obs n ω i).2.1) (fun i ↦ (obs n ω i).2.2) (j n) β_star) v| ≤
          ((b n : ℝ) * (4 * C ^ 2 * ‖β_hat n ω - β_star‖)) * ‖v‖ := by
        refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg v))
        simp only [blockCoxScore_apply]
        exact (inv_mul_le_iff₀ hb_pos).mp hlip
      have hscale : (√(b n : ℝ))⁻¹ * (b n : ℝ) = √(b n : ℝ) := by
        have hsb := Real.sqrt_pos.mpr hb_pos
        have hsq := Real.mul_self_sqrt hb_pos.le
        field_simp [hsb.ne']; nlinarith
      calc (√I_inf)⁻¹ * (√(b n : ℝ))⁻¹ * _
          ≤ (√I_inf)⁻¹ * (√(b n : ℝ))⁻¹ *
              (((b n : ℝ) * (4 * C ^ 2 * ‖β_hat n ω - β_star‖)) * ‖v‖) :=
            mul_le_mul_of_nonneg_left hin (by positivity)
        _ = (√I_inf)⁻¹ * ((√(b n : ℝ))⁻¹ * (b n : ℝ)) *
              (4 * C ^ 2 * ‖v‖ * ‖β_hat n ω - β_star‖) := by ring
        _ = ((√I_inf)⁻¹ * (4 * C ^ 2 * ‖v‖)) * (√(b n : ℝ) * ‖β_hat n ω - β_star‖) := by
            rw [hscale]; ring
        _ ≤ L * (√(b n : ℝ) * ‖β_hat n ω - β_star‖) :=
            mul_le_mul_of_nonneg_right (by dsimp only [L]; linarith) (by positivity)
    exact (div_le_iff₀' hL_pos).mpr (hmem.trans hdiff_le)
  exact ⟨hShat_clt, tendstoInDistribution_cdf_gaussianReal_uniformMeasure HasLaw.id hShat_clt⟩

/-- Studentized plug-in block Cox score asymptotic normality and `Uniform(0, 1)` PIT convergence
when `√(b n) * ‖β_hat n ω - β_star‖ →_P 0` (Section 7, `secSynthetic`, `examplePH`, `eqPartialLik`,
`inducedRepl20261115.tex`, lines 682–716). -/
theorem tendstoInDistribution_blockCoxScore_studentized_plugIn_of_isCoxPHLaw
    {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {μ : Measure (ℝ × Bool × E)} {μ₀ : Measure ℝ} {β_star v : E}
    (h₀ : IsBaselineSurvival μ₀)
    (hph : IsCoxPHLaw (μ.map fun x : ℝ × Bool × E ↦ (x.1, x.2.2)) μ₀ β_star)
    (huncens : ∀ᵐ x ∂μ, x.2.1 = true)
    (hnonconst : ¬ ∃ c : ℝ, ∀ᵐ z ∂(μ.map fun x : ℝ × Bool × E ↦ x.2.2), inner ℝ v z = c)
    {m b : ℕ → ℕ} (hb : Tendsto b atTop atTop) (j : (n : ℕ) → Fin (m n))
    [∀ n, MeasurableSpace (Equiv.Perm (Fin (m n * b n)))]
    [∀ n, MeasurableSingletonClass (Equiv.Perm (Fin (m n * b n)))]
    {obs : (n : ℕ) → Ω n → Fin (m n * b n) → ℝ × Bool × E}
    (hobs : ∀ n, HasLaw (obs n) (Measure.pi fun _ : Fin (m n * b n) ↦ μ) (P n))
    {π : (n : ℕ) → Ω n → Equiv.Perm (Fin (m n * b n))}
    (hπ : ∀ n, AEMeasurable (π n) (P n))
    (hindep : ∀ n, IndepFun (π n) (obs n) (P n))
    {β_hat : (n : ℕ) → Ω n → E} (hβ_aem : ∀ n, AEMeasurable (β_hat n) (P n))
    (hrate : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ (P n).real {ω | ε ≤ √(b n : ℝ) * ‖β_hat n ω - β_star‖}) atTop (𝓝 0)) :
    let U_hat : (n : ℕ) → Ω n → ℝ := fun n ω ↦
      (√(blockCoxInfoQuadForm (m n) (b n) (π n ω) (fun i ↦ (obs n ω i).1)
        (fun i ↦ (obs n ω i).2.1) (fun i ↦ (obs n ω i).2.2) (j n) (β_hat n ω) v))⁻¹ *
        inner ℝ (blockCoxScore (m n) (b n) (π n ω) (fun i ↦ (obs n ω i).1)
          (fun i ↦ (obs n ω i).2.1) (fun i ↦ (obs n ω i).2.2) (j n) (β_hat n ω)) v
    TendstoInDistribution U_hat atTop (id : ℝ → ℝ) P (gaussianReal 0 1) ∧
    TendstoInDistribution (fun n ω ↦ cdf (gaussianReal 0 1) (U_hat n ω)) atTop (id : ℝ → ℝ) P
      (uniformMeasure 0 1) := by
  intro U_hat
  let I_inf : ℝ := coxAsympInfo (μ.map fun x : ℝ × Bool × E ↦ (x.1, x.2.2)) β_star β_star v
  obtain ⟨hprob, hmap_snd, C, hC, hC_μ⟩ := coxPHLaw_triple_setup hph
  have hI_pos : 0 < I_inf := by
    dsimp only [I_inf]; rw [coxAsympInfo_pos_iff hph β_star v, hmap_snd]; exact hnonconst
  have hnorm := (tendstoInDistribution_blockCoxScore_plugIn_of_isCoxPHLaw h₀ hph huncens hnonconst
    hb j hobs hπ hindep hβ_aem hrate).1
  have hinfo_star :=
    tendstoInMeasure_blockCoxInfoQuadForm_of_isCoxPHLaw (v := v) h₀ hph huncens hb j hobs hπ hindep
  have hcons : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ (P n).real {ω | ε ≤ ‖β_hat n ω - β_star‖}) atTop (𝓝 0) := fun ε hε ↦ by
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ (hrate ε hε)
    filter_upwards [hb.eventually (eventually_ge_atTop 1)] with n hn
    have hsb1 : (1 : ℝ) ≤ √(b n : ℝ) := by
      simpa using Real.sqrt_le_sqrt (Nat.one_le_cast.mpr hn)
    exact measureReal_mono fun ω (hω : ε ≤ ‖β_hat n ω - β_star‖) ↦
      show ε ≤ √(b n : ℝ) * ‖β_hat n ω - β_star‖ from
        hω.trans (le_mul_of_one_le_left (norm_nonneg _) hsb1)
  let s : (n : ℕ) → Ω n → ℝ := fun n ω ↦
    √(blockCoxInfoQuadForm (m n) (b n) (π n ω) (fun i ↦ (obs n ω i).1)
      (fun i ↦ (obs n ω i).2.1) (fun i ↦ (obs n ω i).2.2) (j n) (β_hat n ω) v /
        (I_inf * (b n : ℝ)))
  have hs_aem : ∀ n, AEMeasurable (s n) (P n) := fun n ↦ by
    have hblk := (measurable_blockSplit (m n) (b n)).comp_aemeasurable
      ((hπ n).prodMk (hobs n).aemeasurable)
    have hq := (measurable_coxInfoQuadForm_prod (b n) v).comp_aemeasurable
      (((measurable_pi_apply (j n)).comp_aemeasurable hblk).prodMk (hβ_aem n))
    refine Real.continuous_sqrt.measurable.comp_aemeasurable
      ((hq.div_const (I_inf * (b n : ℝ))).congr
        (Filter.Eventually.of_forall fun ω ↦ by
          simp only [Function.comp_apply, blockCoxInfoQuadForm_apply]))
  have hs_lim : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (P n).real {ω | ε ≤ |s n ω - 1|}) atTop (𝓝 0) :=
    fun ε hε ↦ by
      set L₂ : ℝ := 8 * C ^ 3 * ‖v‖ ^ 2 + 1
      have hL2_pos : 0 < L₂ := by positivity
      have hadd := (hinfo_star (ε * I_inf / 2) (by positivity)).add
        (hcons (ε * I_inf / (2 * L₂)) (by positivity))
      rw [add_zero] at hadd
      refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hadd
      filter_upwards [hb.eventually (eventually_ge_atTop 1)] with n hn
      have hb_pos : (0 : ℝ) < (b n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hsub_ae : ∀ᵐ ω ∂(P n), ε ≤ |s n ω - 1| →
          ε * I_inf / 2 ≤ |(b n : ℝ)⁻¹ * blockCoxInfoQuadForm (m n) (b n) (π n ω)
            (fun i ↦ (obs n ω i).1) (fun i ↦ (obs n ω i).2.1) (fun i ↦ (obs n ω i).2.2)
            (j n) β_star v - I_inf| ∨
          ε * I_inf / (2 * L₂) ≤ ‖β_hat n ω - β_star‖ := by
        filter_upwards [ae_obs_norm_le hC_μ (hobs n)] with ω hω hmem
        have hq_nn : 0 ≤ blockCoxInfoQuadForm (m n) (b n) (π n ω) (fun i ↦ (obs n ω i).1)
            (fun i ↦ (obs n ω i).2.1) (fun i ↦ (obs n ω i).2.2) (j n) (β_hat n ω) v := by
          rw [blockCoxInfoQuadForm_apply]
          exact coxInfoQuadForm_nonneg _ _ _ _ _
        have h1 := hmem.trans (abs_sqrt_sub_one_le_mle (div_nonneg hq_nn (by positivity)))
        have heq : blockCoxInfoQuadForm (m n) (b n) (π n ω) (fun i ↦ (obs n ω i).1)
            (fun i ↦ (obs n ω i).2.1) (fun i ↦ (obs n ω i).2.2) (j n) (β_hat n ω) v /
              (I_inf * (b n : ℝ)) - 1 =
            I_inf⁻¹ * ((b n : ℝ)⁻¹ * blockCoxInfoQuadForm (m n) (b n) (π n ω)
              (fun i ↦ (obs n ω i).1) (fun i ↦ (obs n ω i).2.1) (fun i ↦ (obs n ω i).2.2)
              (j n) (β_hat n ω) v - I_inf) := by field_simp [hI_pos.ne', hb_pos.ne']
        rw [heq, abs_mul, abs_of_pos (inv_pos.mpr hI_pos)] at h1
        have htot : ε * I_inf ≤ |(b n : ℝ)⁻¹ * blockCoxInfoQuadForm (m n) (b n) (π n ω)
            (fun i ↦ (obs n ω i).1) (fun i ↦ (obs n ω i).2.1) (fun i ↦ (obs n ω i).2.2)
            (j n) (β_hat n ω) v - I_inf| := by linarith [(le_inv_mul_iff₀ hI_pos).mp h1]
        have hlip := abs_coxInfoQuadForm_beta_sub_le
          (fun k : Fin (b n) ↦ (obs n ω (blockSplitIndex (m n) (b n) (π n ω) (j n) k)).1)
          (fun k : Fin (b n) ↦ (obs n ω (blockSplitIndex (m n) (b n) (π n ω) (j n) k)).2.1)
          (fun k : Fin (b n) ↦ (obs n ω (blockSplitIndex (m n) (b n) (π n ω) (j n) k)).2.2)
          hC (fun k ↦ hω _) β_star (β_hat n ω) v
        set q_hat := (b n : ℝ)⁻¹ * blockCoxInfoQuadForm (m n) (b n) (π n ω)
          (fun i ↦ (obs n ω i).1) (fun i ↦ (obs n ω i).2.1) (fun i ↦ (obs n ω i).2.2)
          (j n) (β_hat n ω) v
        set q_star := (b n : ℝ)⁻¹ * blockCoxInfoQuadForm (m n) (b n) (π n ω)
          (fun i ↦ (obs n ω i).1) (fun i ↦ (obs n ω i).2.1) (fun i ↦ (obs n ω i).2.2)
          (j n) β_star v
        have hq_diff : |q_hat - q_star| ≤ 8 * C ^ 3 * ‖v‖ ^ 2 * ‖β_hat n ω - β_star‖ := by
          dsimp only [q_hat, q_star]
          simp only [blockCoxInfoQuadForm_apply]
          exact hlip
        have htri : |q_hat - I_inf| ≤ |q_star - I_inf| + L₂ * ‖β_hat n ω - β_star‖ := by
          have ha := abs_add_le (q_hat - q_star) (q_star - I_inf)
          have hL : 8 * C ^ 3 * ‖v‖ ^ 2 * ‖β_hat n ω - β_star‖ ≤ L₂ * ‖β_hat n ω - β_star‖ :=
            mul_le_mul_of_nonneg_right (by dsimp only [L₂]; linarith) (norm_nonneg _)
          rw [show (q_hat - q_star) + (q_star - I_inf) = q_hat - I_inf by ring] at ha; linarith
        by_contra hnot; push Not at hnot
        have h2 : L₂ * ‖β_hat n ω - β_star‖ < ε * I_inf / 2 :=
          (mul_lt_mul_of_pos_left hnot.2 hL2_pos).trans_eq (by field_simp [hL2_pos.ne'])
        linarith
      let Q₁ : Set (Ω n) := {ω | ε * I_inf / 2 ≤ |(b n : ℝ)⁻¹ * blockCoxInfoQuadForm (m n) (b n)
        (π n ω) (fun i ↦ (obs n ω i).1) (fun i ↦ (obs n ω i).2.1) (fun i ↦ (obs n ω i).2.2)
        (j n) β_star v - I_inf|}
      let Q₂ : Set (Ω n) := {ω | ε * I_inf / (2 * L₂) ≤ ‖β_hat n ω - β_star‖}
      have hmono : {ω : Ω n | ε ≤ |s n ω - 1|} ≤ᵐ[P n] Q₁ ∪ Q₂ :=
        hsub_ae.mono fun ω hω (hmem : ε ≤ |s n ω - 1|) ↦ hω hmem
      exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hmono)).trans
        (measureReal_union_le Q₁ Q₂)
  have hZ1 : HasLaw (id : ℝ →
    ℝ) (gaussianReal 0 ⟨(1 : ℝ) ^ 2, sq_nonneg 1⟩) (gaussianReal 0 1) := by
    have hv1 : (⟨(1 : ℝ) ^ 2, sq_nonneg 1⟩ : ℝ≥0) = 1 := by ext; simp
    rw [hv1]; exact HasLaw.id
  have hdiv := tendstoInDistribution_div_gaussianReal_std zero_lt_one hnorm hZ1 HasLaw.id hs_aem
    hs_lim
  have hU_clt : TendstoInDistribution U_hat atTop (id : ℝ → ℝ) P (gaussianReal 0 1) := by
    have hU_aem : ∀ n, AEMeasurable (U_hat n) (P n) := fun n ↦ by
      have hblk := (measurable_blockSplit (m n) (b n)).comp_aemeasurable
        ((hπ n).prodMk (hobs n).aemeasurable)
      have hrow := (measurable_pi_apply (j n)).comp_aemeasurable hblk
      have hq_aem : AEMeasurable (fun ω ↦ √(blockCoxInfoQuadForm (m n) (b n) (π n ω)
          (fun i ↦ (obs n ω i).1) (fun i ↦ (obs n ω i).2.1) (fun i ↦ (obs n ω i).2.2)
          (j n) (β_hat n ω) v)) (P n) :=
        (Real.continuous_sqrt.measurable.comp_aemeasurable
          ((measurable_coxInfoQuadForm_prod (b n) v).comp_aemeasurable
            (hrow.prodMk (hβ_aem n)))).congr
          (Filter.Eventually.of_forall fun ω ↦ by
            simp only [Function.comp_apply, blockCoxInfoQuadForm_apply])
      have hs_aem' : AEMeasurable (fun ω ↦ inner ℝ (blockCoxScore (m n) (b n) (π n ω)
          (fun i ↦ (obs n ω i).1) (fun i ↦ (obs n ω i).2.1) (fun i ↦ (obs n ω i).2.2)
          (j n) (β_hat n ω)) v) (P n) :=
        (((continuous_id.inner
          (continuous_const : Continuous fun _ : E ↦ v)).measurable.comp_aemeasurable
          ((measurable_coxScore_prod (b n)).comp_aemeasurable (hrow.prodMk (hβ_aem n)))).congr
          (Filter.Eventually.of_forall fun ω ↦ by
            simp only [Function.comp_apply, id_eq, blockCoxScore_apply]))
      exact hq_aem.inv.mul hs_aem'
    refine tendstoInDistribution_of_tendsto_measure_dist_ge hdiv hU_aem fun ε hε ↦ ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hb.eventually (eventually_ge_atTop 1)] with n hn
    have hb_pos : (0 : ℝ) < (b n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hIb_ne : √(I_inf * (b n : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos hI_pos hb_pos)).ne'
    have heq : ∀ ω, ((√(I_inf * (b n : ℝ)))⁻¹ * inner ℝ (blockCoxScore (m n) (b n) (π n ω)
        (fun i ↦ (obs n ω i).1) (fun i ↦ (obs n ω i).2.1) (fun i ↦ (obs n ω i).2.2) (j n)
        (β_hat n ω)) v) / s n ω = U_hat n ω := fun ω ↦ by
      dsimp only [s, U_hat]
      have hnn : 0 ≤ blockCoxInfoQuadForm (m n) (b n) (π n ω) (fun i ↦ (obs n ω i).1)
          (fun i ↦ (obs n ω i).2.1) (fun i ↦ (obs n ω i).2.2) (j n) (β_hat n ω) v := by
        rw [blockCoxInfoQuadForm_apply]
        exact coxInfoQuadForm_nonneg _ _ _ _ _
      rw [Real.sqrt_div hnn]
      rcases eq_or_lt_of_le hnn with h0 | hpos
      · rw [← h0, Real.sqrt_zero, zero_div, div_zero, inv_zero, zero_mul]
      · have hq_ne := (Real.sqrt_pos.mpr hpos).ne'; field_simp [hIb_ne, hq_ne]
    have hempty : {ω : Ω n | ε ≤ dist (U_hat n ω)
        (((√(coxAsympInfo (μ.map fun x : ℝ × Bool × E ↦ (x.1, x.2.2)) β_star β_star v *
          (b n : ℝ)))⁻¹ * inner ℝ (blockCoxScore (m n) (b n) (π n ω)
            (fun i ↦ (obs n ω i).1) (fun i ↦ (obs n ω i).2.1)
            (fun i ↦ (obs n ω i).2.2) (j n) (β_hat n ω)) v) / s n ω)} = ∅ :=
      eq_empty_of_forall_notMem fun ω h ↦ by
        change ε ≤ dist (U_hat n ω) _ at h
        rw [dist_comm, Real.dist_eq, heq ω, sub_self, abs_zero] at h
        exact not_lt.mpr h hε
    rw [hempty, measureReal_empty]
  exact ⟨hU_clt, tendstoInDistribution_cdf_gaussianReal_uniformMeasure HasLaw.id hU_clt⟩

/-- Full-sample Cox partial-likelihood MLE plug-in block score theorem (Section 7, `secSynthetic`,
`examplePH`, `eqPartialLik`, `inducedRepl20261115.tex`, lines 682–716): for randomly split i.i.d.
data `N n = m n * b n` (`m n, b n → ∞`), plugging the MLE `β_hat n` into both the population-
normalized and Studentized block Cox scores gives N(0, 1) and `Uniform(0, 1)` PIT convergence
without any external rate assumption on `β_hat`. -/
theorem tendstoInDistribution_blockCoxScore_plugIn_of_mle [FiniteDimensional ℝ E]
    {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {μ : Measure (ℝ × Bool × E)} {μ₀ : Measure ℝ} {β_star v : E}
    (h₀ : IsBaselineSurvival μ₀)
    (hph : IsCoxPHLaw (μ.map fun x : ℝ × Bool × E ↦ (x.1, x.2.2)) μ₀ β_star)
    (huncens : ∀ᵐ x ∂μ, x.2.1 = true)
    (hnondeg : ∀ w : E, w ≠ 0 →
      ¬ ∃ c : ℝ, ∀ᵐ z ∂(μ.map fun x : ℝ × Bool × E ↦ x.2.2), inner ℝ w z = c)
    (hv : v ≠ 0)
    {m b : ℕ → ℕ} (hm : Tendsto m atTop atTop) (hb : Tendsto b atTop atTop)
    (j : (n : ℕ) → Fin (m n))
    [∀ n, MeasurableSpace (Equiv.Perm (Fin (m n * b n)))]
    [∀ n, MeasurableSingletonClass (Equiv.Perm (Fin (m n * b n)))]
    {obs : (n : ℕ) → Ω n → Fin (m n * b n) → ℝ × Bool × E}
    (hobs : ∀ n, HasLaw (obs n) (Measure.pi fun _ : Fin (m n * b n) ↦ μ) (P n))
    {π : (n : ℕ) → Ω n → Equiv.Perm (Fin (m n * b n))}
    (hπ : ∀ n, AEMeasurable (π n) (P n))
    (hindep : ∀ n, IndepFun (π n) (obs n) (P n))
    {β_hat : (n : ℕ) → Ω n → E} (hβ_aem : ∀ n, AEMeasurable (β_hat n) (P n))
    (hmax : ∀ n ω, (∃ β : E, IsMaxOn (coxPartialLogLikelihood (fun k ↦ (obs n ω k).1)
        (fun k ↦ (obs n ω k).2.1) (fun k ↦ (obs n ω k).2.2)) Set.univ β) →
      IsMaxOn (coxPartialLogLikelihood (fun k ↦ (obs n ω k).1) (fun k ↦ (obs n ω k).2.1)
        (fun k ↦ (obs n ω k).2.2)) Set.univ (β_hat n ω)) :
    let I_inf : ℝ := coxAsympInfo (μ.map fun x : ℝ × Bool × E ↦ (x.1, x.2.2)) β_star β_star v
    let S_hat : (n : ℕ) → Ω n → ℝ := fun n ω ↦ (√(I_inf * (b n : ℝ)))⁻¹ *
      inner ℝ (blockCoxScore (m n) (b n) (π n ω) (fun i ↦ (obs n ω i).1)
        (fun i ↦ (obs n ω i).2.1) (fun i ↦ (obs n ω i).2.2) (j n) (β_hat n ω)) v
    let U_hat : (n : ℕ) → Ω n → ℝ := fun n ω ↦
      (√(blockCoxInfoQuadForm (m n) (b n) (π n ω) (fun i ↦ (obs n ω i).1)
        (fun i ↦ (obs n ω i).2.1) (fun i ↦ (obs n ω i).2.2) (j n) (β_hat n ω) v))⁻¹ *
        inner ℝ (blockCoxScore (m n) (b n) (π n ω) (fun i ↦ (obs n ω i).1)
          (fun i ↦ (obs n ω i).2.1) (fun i ↦ (obs n ω i).2.2) (j n) (β_hat n ω)) v
    (TendstoInDistribution S_hat atTop (id : ℝ → ℝ) P (gaussianReal 0 1) ∧
      TendstoInDistribution (fun n ω ↦ cdf (gaussianReal 0 1) (S_hat n ω)) atTop (id : ℝ → ℝ) P
        (uniformMeasure 0 1)) ∧
    (TendstoInDistribution U_hat atTop (id : ℝ → ℝ) P (gaussianReal 0 1) ∧
      TendstoInDistribution (fun n ω ↦ cdf (gaussianReal 0 1) (U_hat n ω)) atTop (id : ℝ → ℝ) P
        (uniformMeasure 0 1)) := by
  have hN_top : Tendsto (fun n ↦ m n * b n) atTop atTop :=
    tendsto_atTop_atTop.mpr fun K ↦ by
      obtain ⟨N1, hN1⟩ := tendsto_atTop_atTop.mp hm K
      obtain ⟨N2, hN2⟩ := tendsto_atTop_atTop.mp hb 1
      exact ⟨max N1 N2, fun n hn ↦ by
        have h1 := hN1 n (le_of_max_le_left hn); have h2 :=
          hN2 n (le_of_max_le_right hn); nlinarith⟩
  have hrate_c : Tendsto (fun n ↦ (√(b n : ℝ)) ^ 2 / ((m n * b n : ℕ) : ℝ)) atTop (𝓝 0) := by
    refine ((tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hm)).congr' ?_).congr
      fun n ↦ rfl
    filter_upwards [hb.eventually (eventually_ge_atTop 1)] with n hn
    have hb_pos : (0 : ℝ) < (b n : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [Real.sq_sqrt hb_pos.le, Nat.cast_mul, Function.comp_apply, Function.comp_apply,
      inv_eq_one_div]
    field_simp [hb_pos.ne']
  have hrate : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ (P n).real {ω | ε ≤ √(b n : ℝ) * ‖β_hat n ω - β_star‖}) atTop (𝓝 0) :=
    fun ε hε ↦ by
      have h := (tendstoInMeasure_scale_mul_coxPartialLikelihood_mle h₀ hph huncens hnondeg hN_top
        hrate_c hobs hmax).2 ε hε
      simpa only [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)] using h
  exact ⟨tendstoInDistribution_blockCoxScore_plugIn_of_isCoxPHLaw h₀ hph huncens (hnondeg v hv) hb j
    hobs hπ hindep hβ_aem hrate,
    tendstoInDistribution_blockCoxScore_studentized_plugIn_of_isCoxPHLaw h₀ hph huncens
      (hnondeg v hv) hb j hobs hπ hindep hβ_aem hrate⟩

/-- Fixed-block-size plug-in corollary connecting Section 4.3 (`secEstimateParam`, `eqUhat`,
lines 375–377; formalized in `tendstoInDistribution_uhat`) to Section 7 (`secSynthetic`,
`examplePH`, `eqPartialLik`, `inducedRepl20261115.tex`, lines 682–716): for fixed block size
`b ≥ 1`, normalization `I > 0`, and consistent `β_hat n →_P β_star`, the plug-in Gaussian PIT
`Φ(I⁻¹/² ⟨S_b(β_hat n), v⟩)` converges in distribution to `Φ(I⁻¹/² ⟨S_b(β*), v⟩)` (which
converges to `Uniform(0, 1)` as `b → ∞` by `tendstoInDistribution_blockCoxScore_of_isCoxPHLaw`). -/
theorem tendstoInDistribution_blockCoxScore_plugIn_fixed_block {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {b : ℕ} (_hb : 1 ≤ b)
    (blkObs : Ω → Fin b → ℝ × Bool × E) (hblk : AEMeasurable blkObs P)
    {β_star : E} {β_hat : ℕ → Ω → E} (hβ_aem : ∀ n, AEMeasurable (β_hat n) P)
    (hβ_cons : TendstoInMeasure P β_hat atTop (fun _ ↦ β_star))
    (v : E) {I : ℝ} (_hI : 0 < I) :
    let g : (Fin b → ℝ × Bool × E) → E → ℝ := fun x β ↦
      cdf (gaussianReal 0 1) ((√I)⁻¹ * inner ℝ
        (coxScore (fun k ↦ (x k).1) (fun k ↦ (x k).2.1) (fun k ↦ (x k).2.2) β) v)
    TendstoInDistribution (fun n ω ↦ g (blkObs ω) (β_hat n ω)) atTop
      (fun ω ↦ g (blkObs ω) β_star) (fun _ ↦ P) P := by
  intro g
  have _ : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have hcont_cdf : Continuous (cdf (gaussianReal 0 1)) :=
    Measure.continuous_cdf_of_noAtoms (gaussianReal 0 1)
  have hcont_g : ∀ x : Fin b → ℝ × Bool × E, ContinuousAt (g x) β_star := fun x ↦ by
    have hcont_score : Continuous (coxScore (fun k ↦ (x k).1) (fun k ↦ (x k).2.1)
        (fun k ↦ (x k).2.2)) := by
      have heq : coxScore (fun k ↦ (x k).1) (fun k ↦ (x k).2.1) (fun k ↦ (x k).2.2) =
          fun β ↦ ∑ i ∈ Finset.univ.filter fun i ↦ (x i).2.1 = true,
            ((x i).2.2 - ∑ j ∈ coxRiskSet (fun k ↦ (x k).1) i,
              (Real.exp (inner ℝ β (x j).2.2) /
                ∑ k ∈ coxRiskSet (fun k ↦ (x k).1) i, Real.exp (inner ℝ β (x k).2.2)) •
                (x j).2.2) := by
        ext β; rw [coxScore_def]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [coxRiskMean_def]; congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [coxRiskWeight_of_mem hj, coxRiskSum_def]
      rw [heq]
      have hcont_sum : ∀ (s : Finset (Fin b)) (F : Fin b → E → E),
          (∀ i ∈ s, Continuous (F i)) → Continuous fun β ↦ ∑ i ∈ s, F i β := by
        intro s F hF; classical
        induction s using Finset.induction_on with
        | empty => simpa using continuous_const
        | insert a s ha ih =>
          have hfn : (fun β ↦ ∑ i ∈ insert a s, F i β) = fun β ↦ F a β + ∑ i ∈ s, F i β :=
            funext fun β ↦ Finset.sum_insert ha
          rw [hfn]
          exact (hF a (Finset.mem_insert_self a s)).add
            (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))
      have hcont_rsum : ∀ (s : Finset (Fin b)) (F : Fin b → E → ℝ),
          (∀ i ∈ s, Continuous (F i)) → Continuous fun β ↦ ∑ i ∈ s, F i β := by
        intro s F hF; classical
        induction s using Finset.induction_on with
        | empty => simpa using continuous_const
        | insert a s ha ih =>
          have hfn : (fun β ↦ ∑ i ∈ insert a s, F i β) = fun β ↦ F a β + ∑ i ∈ s, F i β :=
            funext fun β ↦ Finset.sum_insert ha
          rw [hfn]
          exact (hF a (Finset.mem_insert_self a s)).add
            (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))
      refine hcont_sum _ _ fun i _ ↦
        continuous_const.sub (hcont_sum _ _ fun j _ ↦ ?_)
      refine Continuous.smul ?_ continuous_const
      refine (Real.continuous_exp.comp (continuous_id.inner continuous_const)).div
        (hcont_rsum _ _ fun k _ ↦
          Real.continuous_exp.comp (continuous_id.inner continuous_const)) fun β ↦ ?_
      exact (coxRiskSum_def (fun k ↦ (x k).1) (fun k ↦ (x k).2.2) β i ▸
        coxRiskSum_pos (fun k ↦ (x k).1) (fun k ↦ (x k).2.2) β i).ne'
    exact (hcont_cdf.comp (continuous_const.mul
      (hcont_score.inner continuous_const))).continuousAt
  have hmeas_g : ∀ n, AEMeasurable (fun ω ↦ g (blkObs ω) (β_hat n ω)) P := fun n ↦
    hcont_cdf.measurable.comp_aemeasurable
      (((continuous_id.inner
        (continuous_const : Continuous fun _ : E ↦ v)).measurable.comp_aemeasurable
        ((measurable_coxScore_prod b).comp_aemeasurable (hblk.prodMk (hβ_aem n)))).const_mul _)
  exact tendstoInDistribution_uhat blkObs hβ_cons g hcont_g hmeas_g

end PlugInBlockCoxAsymptotics

/-! ### Part 3: Unconditional non-vacuity witness for Cox PH standing hypotheses -/

section NonVacuityWitness

/-- Joint non-vacuity instantiation of all standing hypotheses for the Cox partial-likelihood CLT,
observed information convergence, MLE consistency, and plug-in block PIT theorems: on `E = ℝ` with
exponential baseline `μ₀ = expMeasure 1`, non-zero regression parameter `β_star = 1`, and symmetric
two-point covariate distribution `(1/2) δ₀ + (1/2) δ₁`, all hypotheses (`IsBaselineSurvival`,
`IsCoxPHLaw`, uncensored a.e., non-degenerate covariates, and `0 < coxAsympInfo`) hold
simultaneously. -/
theorem exists_coxPHLaw_nonvacuity_witness :
    ∃ (μ : Measure (ℝ × Bool × ℝ)) (μ₀ : Measure ℝ) (β_star : ℝ),
      β_star ≠ 0 ∧
      IsBaselineSurvival μ₀ ∧
      IsCoxPHLaw (μ.map fun x : ℝ × Bool × ℝ ↦ (x.1, x.2.2)) μ₀ β_star ∧
      (∀ᵐ x ∂μ, x.2.1 = true) ∧
      (∀ v : ℝ, v ≠ 0 →
        ¬ ∃ c : ℝ, ∀ᵐ z ∂(μ.map fun x : ℝ × Bool × ℝ ↦ x.2.2), inner ℝ v z = c) ∧
      0 < coxAsympInfo (μ.map fun x : ℝ × Bool × ℝ ↦ (x.1, x.2.2)) β_star β_star 1 := by
  let μ₀ : Measure ℝ := expMeasure 1
  let μ_Z : Measure ℝ := (2⁻¹ : ℝ≥0∞) • Measure.dirac (0 : ℝ) + (2⁻¹ : ℝ≥0∞) • Measure.dirac (1 : ℝ)
  have hprob_Z : IsProbabilityMeasure μ_Z := by
    refine ⟨?_⟩
    simp only [μ_Z, add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _
      MeasurableSet.univ, indicator_univ, Pi.one_apply, mul_one]
    exact ENNReal.inv_two_add_inv_two
  let μ' : Measure (ℝ × ℝ) := (μ_Z ⊗ₘ coxExpKernel (1 : ℝ)).map Prod.swap
  let embed : ℝ × ℝ → ℝ × Bool × ℝ := fun p ↦ (p.1, true, p.2)
  have hembed : Measurable embed := measurable_fst.prodMk (measurable_const.prodMk measurable_snd)
  let μ : Measure (ℝ × Bool × ℝ) := μ'.map embed
  have hproj_meas : Measurable (fun x : ℝ × Bool × ℝ ↦ (x.1, x.2.2)) :=
    measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  have hmap_proj : μ.map (fun x : ℝ × Bool × ℝ ↦ (x.1, x.2.2)) = μ' := by
    dsimp only [μ]; rw [Measure.map_map hproj_meas hembed]
    have hid : (fun x : ℝ × Bool × ℝ ↦ (x.1, x.2.2)) ∘ embed = id := by ext ⟨_, _⟩ <;> rfl
    rw [hid, Measure.map_id]
  have hmap_snd' : μ'.map Prod.snd = μ_Z := by
    dsimp only [μ']; rw [Measure.map_map measurable_snd measurable_swap]
    exact Measure.fst_compProd (μ := μ_Z) (κ := coxExpKernel (1 : ℝ))
  have hmap_snd : (μ.map fun x : ℝ × Bool × ℝ ↦ x.2.2) = μ_Z := by
    have h1 : (fun x : ℝ × Bool × ℝ ↦ x.2.2) = Prod.snd ∘ fun x : ℝ × Bool × ℝ ↦ (x.1, x.2.2) := rfl
    rw [h1, ← Measure.map_map measurable_snd hproj_meas, hmap_proj, hmap_snd']
  have h₀ : IsBaselineSurvival μ₀ := by
    rw [isBaselineSurvival_def]
    refine ⟨isProbabilityMeasure_expMeasure one_pos, nullSingletonClass_expMeasure 1, ?_⟩
    exact measure_mono_null (fun t (ht : t < 0) ↦ (not_lt.mpr ht.le : ¬ 0 < t))
      (ae_iff.mp (ae_pos_expMeasure (1 : ℝ)))
  have hprob' : IsProbabilityMeasure μ' :=
    (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).mpr inferInstance
  have hph : IsCoxPHLaw μ' μ₀ (1 : ℝ) := by
    rw [isCoxPHLaw_def]
    refine ⟨hprob', 1, coxExpKernel (1 : ℝ), inferInstance, ?_, ?_, fun z ↦ ?_⟩
    · rw [hmap_snd']
    · rw [hmap_snd']
      have hnull : μ_Z {z : ℝ | ¬ ‖z‖ ≤ 1} = 0 := by
        simp only [μ_Z, add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply]
        simp
      exact ae_iff.mpr hnull
    · rw [coxExpKernel_apply]
      simpa using hasProportionalHazards_expMeasure_coxRelativeRisk one_pos (1 : ℝ) z
  have huncens : ∀ᵐ x ∂μ, x.2.1 = true := by
    rw [ae_iff]
    have hset : {x : ℝ × Bool × ℝ | ¬ x.2.1 = true} =
        ((fun x : ℝ × Bool × ℝ ↦ x.2.1) ⁻¹' {true})ᶜ := by ext x; rfl
    rw [hset]
    dsimp only [μ]
    have hmeas : MeasurableSet (((fun x : ℝ × Bool × ℝ ↦ x.2.1) ⁻¹' {true})ᶜ) :=
      (measurableSet_singleton true |>.preimage (measurable_fst.comp measurable_snd)).compl
    rw [Measure.map_apply hembed hmeas]
    have hpre : embed ⁻¹' ((fun x : ℝ × Bool × ℝ ↦ x.2.1) ⁻¹' {true})ᶜ = ∅ := by
      ext ⟨t, z⟩; simp [embed]
    rw [hpre, measure_empty]
  have hnondeg : ∀ v : ℝ, v ≠ 0 → ¬ ∃ c : ℝ, ∀ᵐ z ∂μ_Z, inner ℝ v z = c := by
    intro v hv ⟨c, hc⟩
    have hnull : μ_Z {z : ℝ | inner ℝ v z ≠ c} = 0 := ae_iff.mp hc
    have h0_eq : inner ℝ v (0 : ℝ) = c := by
      by_contra hne
      have h0_mem : (0 : ℝ) ∈ {z : ℝ | inner ℝ v z ≠ c} := hne
      have hge : (2⁻¹ : ℝ≥0∞) ≤ μ_Z {z : ℝ | inner ℝ v z ≠ c} := by
        dsimp only [μ_Z]; rw [add_apply, smul_apply, smul_eq_mul,
          Measure.dirac_apply_of_mem h0_mem, mul_one]; exact le_self_add
      exact (lt_of_lt_of_le (by norm_num) hge).ne' hnull
    have h1_eq : inner ℝ v (1 : ℝ) = c := by
      by_contra hne
      have h1_mem : (1 : ℝ) ∈ {z : ℝ | inner ℝ v z ≠ c} := hne
      have hge : (2⁻¹ : ℝ≥0∞) ≤ μ_Z {z : ℝ | inner ℝ v z ≠ c} := by
        dsimp only [μ_Z]
        rw [add_apply, smul_apply, smul_eq_mul, smul_apply, smul_eq_mul,
          Measure.dirac_apply_of_mem h1_mem, mul_one]
        exact le_add_self
      exact (lt_of_lt_of_le (by norm_num) hge).ne' hnull
    simp only [RCLike.inner_apply, conj_trivial, zero_mul, one_mul] at h0_eq h1_eq
    exact hv (h1_eq.trans h0_eq.symm)
  refine ⟨μ, μ₀, 1, one_ne_zero, h₀, hmap_proj ▸ hph, huncens, hmap_snd ▸ hnondeg, ?_⟩
  rw [hmap_proj, coxAsympInfo_pos_iff hph 1 1, hmap_snd']
  exact hnondeg 1 one_ne_zero

end NonVacuityWitness

end Papers.arxiv_2603_27718
