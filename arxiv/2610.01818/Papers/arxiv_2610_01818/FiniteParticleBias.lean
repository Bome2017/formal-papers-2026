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

import PaperLib.InformationTheory.KullbackLeibler.JointConvexity
import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.GiryMonad
import TauCeti.InformationTheory.KullbackLeibler.Pinsker
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Finite-Particle Bias, Entropy Curvature, and One-Particle Closeness

Nonnegativity of the finite-particle bias, relative-entropy
curvature of the predictively oriented variational objective,
finite-particle variational upper bounds, and one-particle Kullback--Leibler
and total-variation closeness.

## Main declarations

* `score_finset_sum_le`, `empiricalScore_finset_sum_le`, `empiricalPredictiveKernel`,
  `empiricalScore_meanParticleMarginal_le`, `finiteParticleBias_nonneg_of_fintype`,
  `finiteParticleBias_nonneg`: finite convex-combination Jensen inequality for convex scoring
  rules, empirical predictive Markov kernel, mixture-Jensen upper bound,
  unconditional finite-space nonnegativity, and general measurable-space nonnegativity of
  $\beta_{n,m}(Q)$.
* `proObjective_sub_eq_bregman_add_klDiv`, `proObjective_gibbsPosterior_le`: exact relative-entropy
  and Bregman curvature identity for the ideal PrO objective.
* `mul_klDiv_meanParticleMarginal_le`, `klDiv_meanParticleMarginal_ne_top`,
  `isProbabilityMeasure_particleProGibbs`, `klDiv_particleProGibbs_ne_top`,
  `isProbabilityMeasure_particleProPosterior`, `klDiv_particleProPosterior_ne_top`,
  `particleObjective_particleProGibbs_le`, `particleObjective_productPrior`,
  `proObjective_particleProPosterior_le`, `proObjective_particleProPosterior_sub_le`:
  information-processing KL lower bound, well-posedness and KL finiteness
  of $Q_{n,m}$ and $\overline{Q}_{n,m}$, and finite-particle variational bounds.
* `tvDist_div_two_le_sqrt_klDiv`, `klDiv_particleProPosterior_le_bias`,
  `klDiv_particleProPosterior_le_rate`, `tvDist_particleProPosterior_le_bias`,
  `tvDist_particleProPosterior_le_rate`: one-particle KL and Pinsker total-variation closeness.

## Implementation notes

`MeasureTheory.tvDist` is the $[0, 2]$-normalized total variation norm
$2 \sup_A |\mu(A) - \nu(A)|$, so the $[0, 1]$-normalized probability total variation distance
$d_{\mathrm{TV}}(\mu, \nu) = \sup_A |\mu(A) - \nu(A)|$ in the source equals `tvDist μ ν / 2`.

## Source correspondence

* `mcmc-pro-v3.tex` (`arXiv:2610.01818v1`):
  Section 5.1, Appendix A.1, and Appendix A.2.

## Formalization Notes

None.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2610_01818

universe u

section ConvexityAndBias

variable {Θ 𝓧 : Type*} [MeasurableSpace Θ] [MeasurableSpace 𝓧]

private lemma measure_finset_sum_apply {Ω ι : Type*} [MeasurableSpace Ω]
    (s : Finset ι) (μ : ι → Measure Ω) (A : Set Ω) :
    (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]

private lemma integrable_finset_sum_fn {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma lintegral_finset_sum_fn {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (s : Finset ι) {f : ι → Ω → ℝ≥0∞} (hf : ∀ i ∈ s, Measurable (f i)) :
    (∫⁻ ω, ∑ i ∈ s, f i ω ∂μ) = ∑ i ∈ s, ∫⁻ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [lintegral_add_left (hf a (Finset.mem_insert_self a s)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma integral_finset_sum_fn {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ ω, ∑ i ∈ s, f i ω ∂μ) = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_fn s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma isProbabilityMeasure_finset_sum_ofReal {ι : Type*} {s : Finset ι} {w : ι → ℝ}
    (P' : ι → Measure 𝓧) [∀ i, IsProbabilityMeasure (P' i)]
    (hw_nn : ∀ i ∈ s, 0 ≤ w i) (hw_sum : ∑ i ∈ s, w i = 1) :
    IsProbabilityMeasure (∑ i ∈ s, ENNReal.ofReal (w i) • P' i) where
  measure_univ := by
    rw [measure_finset_sum_apply]
    simp only [smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg hw_nn, hw_sum, ENNReal.ofReal_one]

/-- Finite convex-combination Jensen inequality for a convex scoring rule: if $S$ satisfies
`IsConvexScoringRule`, then $S(\sum_{i \in s} w_i P'_i, y) \le \sum_{i \in s} w_i S(P'_i, y)$ for
every finite convex combination of probability measures. -/
theorem score_finset_sum_le {ι : Type*} {S : Measure 𝓧 → 𝓧 → ℝ} (hS : IsConvexScoringRule S)
    (s : Finset ι) {w : ι → ℝ} (P' : ι → Measure 𝓧) [∀ i, IsProbabilityMeasure (P' i)]
    (hw_nn : ∀ i ∈ s, 0 ≤ w i) (hw_sum : ∑ i ∈ s, w i = 1) (y : 𝓧) :
    S (∑ i ∈ s, ENNReal.ofReal (w i) • P' i) y ≤ ∑ i ∈ s, w i * S (P' i) y := by
  classical
  induction s using Finset.induction_on generalizing w with
  | empty =>
    simp only [Finset.sum_empty] at hw_sum
    norm_num at hw_sum
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha] at hw_sum
    have hwa : 0 ≤ w a := hw_nn a (Finset.mem_insert_self a s)
    have hws : ∀ i ∈ s, 0 ≤ w i := fun i hi ↦ hw_nn i (Finset.mem_insert_of_mem hi)
    set W : ℝ := ∑ i ∈ s, w i
    have hW_nn : 0 ≤ W := Finset.sum_nonneg hws
    rcases eq_or_lt_of_le hW_nn with hW0 | hW_pos
    · have hw_zero : ∀ i ∈ s, w i = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg hws).mp hW0.symm
      have hwa1 : w a = 1 := by linarith
      have hsum_meas : ∑ i ∈ s, ENNReal.ofReal (w i) • P' i = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by simp [hw_zero i hi]
      have hsum_real : ∑ i ∈ s, w i * S (P' i) y = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by simp [hw_zero i hi]
      rw [Finset.sum_insert ha, Finset.sum_insert ha, hsum_meas, hsum_real, hwa1,
        ENNReal.ofReal_one, one_smul, add_zero, one_mul, add_zero]
    · let w' : ι → ℝ := fun i ↦ w i / W
      have hw'_nn : ∀ i ∈ s, 0 ≤ w' i := fun i hi ↦ div_nonneg (hws i hi) hW_pos.le
      have hw'_sum : ∑ i ∈ s, w' i = 1 := by
        simp only [w', ← Finset.sum_div]
        exact div_self hW_pos.ne'
      let Qs : Measure 𝓧 := ∑ i ∈ s, ENNReal.ofReal (w' i) • P' i
      have hQs_prob : IsProbabilityMeasure Qs :=
        isProbabilityMeasure_finset_sum_ofReal P' hw'_nn hw'_sum
      have hQs_scale : ENNReal.ofReal W • Qs = ∑ i ∈ s, ENNReal.ofReal (w i) • P' i := by
        simp only [Qs, Finset.smul_sum, smul_smul]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [← ENNReal.ofReal_mul hW_pos.le, mul_div_cancel₀ _ hW_pos.ne']
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ← hQs_scale]
      have h2 := hS.score_convex y (P' a) Qs hwa hW_pos.le hw_sum
      have hih := ih hw'_nn hw'_sum
      have hmul : W * S Qs y ≤ ∑ i ∈ s, w i * S (P' i) y := by
        calc W * S Qs y
            ≤ W * ∑ i ∈ s, w' i * S (P' i) y :=
              mul_le_mul_of_nonneg_left hih hW_pos.le
          _ = ∑ i ∈ s, w i * S (P' i) y := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              simp only [w', ← mul_assoc, mul_div_cancel₀ _ hW_pos.ne']
      linarith

/-- Finite convex-combination Jensen inequality for the empirical scoring rule $S_n$. -/
theorem empiricalScore_finset_sum_le {ι : Type*} {S : Measure 𝓧 → 𝓧 → ℝ}
    (hS : IsConvexScoringRule S) {n : ℕ} (x : Fin n → 𝓧) (s : Finset ι) {w : ι → ℝ}
    (P' : ι → Measure 𝓧) [∀ i, IsProbabilityMeasure (P' i)]
    (hw_nn : ∀ i ∈ s, 0 ≤ w i) (hw_sum : ∑ i ∈ s, w i = 1) :
    empiricalScore S x (∑ i ∈ s, ENNReal.ofReal (w i) • P' i) ≤
      ∑ i ∈ s, w i * empiricalScore S x (P' i) := by
  simp only [empiricalScore_def]
  have hle : ∑ k : Fin n, S (∑ i ∈ s, ENNReal.ofReal (w i) • P' i) (x k) ≤
      ∑ k : Fin n, ∑ i ∈ s, w i * S (P' i) (x k) :=
    Finset.sum_le_sum fun k _ ↦ score_finset_sum_le hS s P' hw_nn hw_sum (x k)
  calc (n : ℝ)⁻¹ * ∑ k : Fin n, S (∑ i ∈ s, ENNReal.ofReal (w i) • P' i) (x k)
      ≤ (n : ℝ)⁻¹ * ∑ k : Fin n, ∑ i ∈ s, w i * S (P' i) (x k) :=
        mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (Nat.cast_nonneg n))
    _ = ∑ i ∈ s, w i * ((n : ℝ)⁻¹ * ∑ k : Fin n, S (P' i) (x k)) := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.mul_sum]
        ring

/-- Every one-particle marginal of a product measure $Q^{\otimes m}$ recovers $Q$. -/
@[simp]
theorem particleMarginal_productPrior {m : ℕ} (Q : Measure Θ) [IsProbabilityMeasure Q]
    (j : Fin m) :
    particleMarginal (productPrior m Q) j = Q := by
  rw [particleMarginal_def, productPrior_def]
  exact (MeasureTheory.measurePreserving_eval (fun _ : Fin m ↦ Q) j).map_eq

/-- For $m \ge 1$, the mean one-particle marginal of $Q^{\otimes m}$ equals $Q$. -/
@[simp]
theorem meanParticleMarginal_productPrior {m : ℕ} (hm : 0 < m) (Q : Measure Θ)
    [IsProbabilityMeasure Q] :
    meanParticleMarginal (productPrior m Q) = Q := by
  have hm0 : (m : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hmtop : (m : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top m
  ext s hs
  rw [meanParticleMarginal_def, smul_apply, measure_finset_sum_apply]
  simp only [particleMarginal_productPrior, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, smul_eq_mul, ← mul_assoc, ENNReal.inv_mul_cancel hm0 hmtop, one_mul]

/-- Setwise expectation of the empirical measure $\widehat{Q}_m(\theta_{1:m})$ under any joint
measure $Q_m$ on `Fin m → Θ` equals `meanParticleMarginal Qm`. -/
theorem lintegral_empiricalMeasure_eq_meanParticleMarginal {m : ℕ}
    (Qm : Measure (Fin m → Θ)) {s : Set Θ} (hs : MeasurableSet s) :
    ∫⁻ θ, empiricalMeasure θ s ∂Qm = meanParticleMarginal Qm s := by
  have hmeas_ind : ∀ j : Fin m, Measurable (fun θ : Fin m → Θ ↦ s.indicator (1 : Θ → ℝ≥0∞) (θ j)) :=
    fun j ↦ (measurable_one.indicator hs).comp (measurable_pi_apply j)
  simp_rw [empiricalMeasure_apply _ hs]
  rw [lintegral_const_mul _ (Finset.measurable_sum Finset.univ fun j _ ↦ hmeas_ind j),
    lintegral_finset_sum_fn Finset.univ (fun j _ ↦ hmeas_ind j), meanParticleMarginal_def,
    smul_apply, measure_finset_sum_apply, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [particleMarginal_apply Qm j hs]
  have hind : (fun θ : Fin m → Θ ↦ s.indicator (1 : Θ → ℝ≥0∞) (θ j)) =
      {θ : Fin m → Θ | θ j ∈ s}.indicator 1 := by
    ext θ
    by_cases hθ : θ j ∈ s <;> simp [hθ]
  have hpre : MeasurableSet {θ : Fin m → Θ | θ j ∈ s} := hs.preimage (measurable_pi_apply j)
  rw [hind, lintegral_indicator_one hpre]

/-- Setwise expectation of $\widehat{Q}_m(\theta_{1:m})(s)$ under $Q^{\otimes m}$ equals $Q(s)$
for $m \ge 1$. -/
theorem lintegral_empiricalMeasure_productPrior {m : ℕ} (hm : 0 < m) (Q : Measure Θ)
    [IsProbabilityMeasure Q] {s : Set Θ} (hs : MeasurableSet s) :
    ∫⁻ θ, empiricalMeasure θ s ∂productPrior m Q = Q s := by
  rw [lintegral_empiricalMeasure_eq_meanParticleMarginal (productPrior m Q) hs,
    meanParticleMarginal_productPrior hm Q]

/-- Evaluation of $P_{\widehat{Q}_m(\theta_{1:m})}$ as an average of $P_{\theta_j}$. -/
theorem inducedPredictive_empiricalMeasure (P : Kernel Θ 𝓧) {m : ℕ} (θ : Fin m → Θ) :
    inducedPredictive P (empiricalMeasure θ) = (m : ℝ≥0∞)⁻¹ • ∑ j : Fin m, P (θ j) := by
  have hsum : (m : ℝ≥0∞)⁻¹ • ∑ j : Fin m, Measure.dirac (θ j) =
      ∑ j : Fin m, (m : ℝ≥0∞)⁻¹ • Measure.dirac (θ j) := Finset.smul_sum
  rw [empiricalMeasure_def, hsum, inducedPredictive_finset_sum]
  simp only [inducedPredictive_dirac, Finset.smul_sum]

/-- The empirical predictive kernel $\theta_{1:m} \mapsto P_{\widehat{Q}_m(\theta_{1:m})}$ from
`Fin m → Θ` to `𝓧`. -/
noncomputable def empiricalPredictiveKernel (P : Kernel Θ 𝓧) (m : ℕ) :
    Kernel (Fin m → Θ) 𝓧 where
  toFun θ := inducedPredictive P (empiricalMeasure θ)
  measurable' := Measure.measurable_of_measurable_coe _ fun s hs ↦ by
    have hfn : (fun θ : Fin m → Θ ↦ (inducedPredictive P (empiricalMeasure θ)) s) =
        fun θ ↦ (m : ℝ≥0∞)⁻¹ * ∑ j : Fin m, P (θ j) s := by
      ext θ
      simp [inducedPredictive_empiricalMeasure]
    rw [hfn]
    exact (Finset.measurable_sum Finset.univ fun j _ ↦
      (P.measurable_coe hs).comp (measurable_pi_apply j)).const_mul _

/-- Evaluation of `empiricalPredictiveKernel`. -/
@[simp]
theorem empiricalPredictiveKernel_apply (P : Kernel Θ 𝓧) (m : ℕ) (θ : Fin m → Θ) :
    empiricalPredictiveKernel P m θ = inducedPredictive P (empiricalMeasure θ) := by
  unfold empiricalPredictiveKernel; rfl

/-- When $m \ge 1$ and $P$ is a Markov kernel, `empiricalPredictiveKernel P m` is a Markov
kernel. -/
theorem isMarkovKernel_empiricalPredictiveKernel (P : Kernel Θ 𝓧) [IsMarkovKernel P]
    {m : ℕ} (hm : 0 < m) :
    IsMarkovKernel (empiricalPredictiveKernel P m) where
  isProbabilityMeasure θ := by
    rw [empiricalPredictiveKernel_apply]
    have := isProbabilityMeasure_empiricalMeasure hm θ
    infer_instance

/-- Mixing `empiricalPredictiveKernel P m` against any joint distribution $Q_m$ produces the
predictive distribution $P_{\overline{Q}_m}$ of the mean one-particle marginal. -/
theorem empiricalPredictiveKernel_comp_eq (P : Kernel Θ 𝓧) {m : ℕ}
    (Qm : Measure (Fin m → Θ)) :
    empiricalPredictiveKernel P m ∘ₘ Qm = inducedPredictive P (meanParticleMarginal Qm) := by
  have hsum : meanParticleMarginal Qm = ∑ j : Fin m, (m : ℝ≥0∞)⁻¹ • particleMarginal Qm j := by
    rw [meanParticleMarginal_def, Finset.smul_sum]
  ext s hs
  rw [Measure.bind_apply hs (empiricalPredictiveKernel P m).aemeasurable, hsum,
    inducedPredictive_finset_sum]
  have hlhs : (fun θ : Fin m → Θ ↦ (empiricalPredictiveKernel P m θ) s) =
      fun θ ↦ (m : ℝ≥0∞)⁻¹ * ∑ j : Fin m, P (θ j) s := by
    ext θ
    simp [inducedPredictive_empiricalMeasure]
  have hrhs : (∑ j : Fin m, (m : ℝ≥0∞)⁻¹ • inducedPredictive P (particleMarginal Qm j)) s =
      (m : ℝ≥0∞)⁻¹ * ∑ j : Fin m, (inducedPredictive P (particleMarginal Qm j)) s := by
    simp [Finset.mul_sum]
  rw [hlhs, hrhs]
  have hmeas_j : ∀ j : Fin m, Measurable (fun θ : Fin m → Θ ↦ P (θ j) s) :=
    fun j ↦ (P.measurable_coe hs).comp (measurable_pi_apply j)
  rw [lintegral_const_mul _ (Finset.measurable_sum Finset.univ fun j _ ↦ hmeas_j j),
    lintegral_finset_sum_fn Finset.univ (fun j _ ↦ hmeas_j j)]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [inducedPredictive_def, Measure.bind_apply hs P.aemeasurable, particleMarginal_def,
    lintegral_map (P.measurable_coe hs) (measurable_pi_apply j)]

/-- On any finite measurable space with measurable singletons, `IsConvexScoringRule` implies
kernel-mixture Jensen convexity unconditionally. -/
theorem score_kernel_bind_le_of_fintype {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {S : Measure 𝓧 → 𝓧 → ℝ} (hS : IsConvexScoringRule S)
    (K : Kernel Ω 𝓧) [IsMarkovKernel K] (μ : Measure Ω) [IsProbabilityMeasure μ] (y : 𝓧) :
    S (K ∘ₘ μ) y ≤ ∫ ω, S (K ω) y ∂μ := by
  have := Fintype.ofFinite Ω
  have hbind : K ∘ₘ μ = ∑ ω : Ω, ENNReal.ofReal (μ.real {ω}) • K ω := by
    ext s hs
    rw [Measure.bind_apply hs K.aemeasurable, lintegral_fintype, measure_finset_sum_apply]
    simp only [smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ {ω}), mul_comm]
  have hw_nn : ∀ ω ∈ (Finset.univ : Finset Ω), 0 ≤ μ.real {ω} :=
    fun ω _ ↦ measureReal_nonneg
  have hw_sum : ∑ ω : Ω, μ.real {ω} = 1 := by
    simp [probReal_univ]
  rw [hbind, integral_fintype Integrable.of_finite]
  simp only [smul_eq_mul]
  exact score_finset_sum_le hS Finset.univ (fun ω ↦ K ω) hw_nn hw_sum y

/-- On a finite parameter space `Θ` with measurable singletons, `IsConvexScoringRule` implies
$\beta_{n,m}(Q) \ge 0$ unconditionally. -/
theorem finiteParticleBias_nonneg_of_fintype [Finite Θ] [MeasurableSingletonClass Θ]
    (P : Kernel Θ 𝓧) [IsMarkovKernel P] {S : Measure 𝓧 → 𝓧 → ℝ} (hS : IsConvexScoringRule S)
    {n m : ℕ} (hm : 0 < m) (x : Fin n → 𝓧) (Q : Measure Θ) [IsProbabilityMeasure Q] :
    0 ≤ finiteParticleBias P S m x Q := by
  have := Fintype.ofFinite Θ
  have hK : IsMarkovKernel (empiricalPredictiveKernel P m) :=
    isMarkovKernel_empiricalPredictiveKernel P hm
  rw [finiteParticleBias_def, sub_nonneg]
  have hpred : inducedPredictive P Q = empiricalPredictiveKernel P m ∘ₘ productPrior m Q := by
    rw [empiricalPredictiveKernel_comp_eq, meanParticleMarginal_productPrior hm Q]
  rw [hpred, empiricalScore_def]
  simp_rw [finiteParticleLoss_def, empiricalScore_def]
  rw [integral_const_mul, integral_finset_sum_fn _ fun _ _ ↦ Integrable.of_finite]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
    (inv_nonneg.mpr (Nat.cast_nonneg n))
  exact score_kernel_bind_le_of_fintype hS (empiricalPredictiveKernel P m)
    (productPrior m Q) (x i)

end ConvexityAndBias

section MixtureJensenAndBias

variable {Θ 𝓧 : Type u} [MeasurableSpace Θ] [MeasurableSpace 𝓧]

/-- Mixture-Jensen upper bound: for $m \ge 1$ and any joint probability
measure $Q_m$ on `Fin m → Θ`, convexity of $S$ implies
$S_n(P_{\overline{Q}_m}) \le \int \mathsf{L}_{n,m}(\theta_{1:m})\,\mathrm{d}Q_m(\theta_{1:m})$. -/
theorem empiricalScore_meanParticleMarginal_le (P : Kernel Θ 𝓧) [IsMarkovKernel P]
    {S : Measure 𝓧 → 𝓧 → ℝ} (hS : IsConvexScoringRule S)
    {n m : ℕ} (hm : 0 < m) (x : Fin n → 𝓧)
    (Qm : Measure (Fin m → Θ)) [IsProbabilityMeasure Qm]
    (hint : ∀ i : Fin n,
      Integrable (fun θ : Fin m → Θ ↦ S (inducedPredictive P (empiricalMeasure θ)) (x i)) Qm) :
    empiricalScore S x (inducedPredictive P (meanParticleMarginal Qm)) ≤
      ∫ θ, finiteParticleLoss P S x θ ∂Qm := by
  let _ : IsMarkovKernel (empiricalPredictiveKernel P m) :=
    isMarkovKernel_empiricalPredictiveKernel P hm
  rw [← empiricalPredictiveKernel_comp_eq, empiricalScore_def]
  simp_rw [finiteParticleLoss_def, empiricalScore_def]
  rw [integral_const_mul, integral_finset_sum_fn _ fun i _ ↦ hint i]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
    (inv_nonneg.mpr (Nat.cast_nonneg n))
  have hint_i : Integrable (fun θ ↦ S (empiricalPredictiveKernel P m θ) (x i)) Qm := by
    simpa only [empiricalPredictiveKernel_apply] using hint i
  simpa only [empiricalPredictiveKernel_apply] using
    hS.score_kernel_jensen (empiricalPredictiveKernel P m) Qm (x i) hint_i

/-- **Nonnegativity of the finite-particle bias**: under
`IsConvexScoringRule S`, $\beta_{n,m}(Q) \ge 0$ for every $Q \in \mathcal{P}(\Theta)$ and
$m \ge 1$. -/
theorem finiteParticleBias_nonneg (P : Kernel Θ 𝓧) [IsMarkovKernel P]
    {S : Measure 𝓧 → 𝓧 → ℝ} (hS : IsConvexScoringRule S)
    {n m : ℕ} (hm : 0 < m) (x : Fin n → 𝓧) (Q : Measure Θ) [IsProbabilityMeasure Q]
    (hint : ∀ i : Fin n,
      Integrable (fun θ : Fin m → Θ ↦ S (inducedPredictive P (empiricalMeasure θ)) (x i))
        (productPrior m Q)) :
    0 ≤ finiteParticleBias P S m x Q := by
  rw [finiteParticleBias_def, sub_nonneg]
  nth_rw 1 [← meanParticleMarginal_productPrior hm Q]
  exact empiricalScore_meanParticleMarginal_le P hS hm x (productPrior m Q) hint

end MixtureJensenAndBias

section EntropyCurvature

variable {Θ 𝓧 : Type*} [MeasurableSpace Θ] [MeasurableSpace 𝓧]

/-- **Entropy curvature of the ideal PrO objective**: when
$Q_n = \mathrm{gibbsPosterior}\,\pi_0\,(\lambda_n g_n)$ with $\lambda_n > 0$ and $\pi_0$-a.e.
lower-bounded measurable first variation $g_n$, every probability measure $Q$ with
$d_{\mathrm{KL}}(Q; \pi_0) < \infty$ and $g_n \in L^1(Q)$ satisfies $d_{\mathrm{KL}}(Q; Q_n) <
\infty$ and
$\mathrm{proObjective}(Q) - \mathrm{proObjective}(Q_n) = \mathcal{B}_n(Q, Q_n) +
\lambda_n^{-1} d_{\mathrm{KL}}(Q; Q_n)$. -/
theorem proObjective_sub_eq_bregman_add_klDiv (P : Kernel Θ 𝓧) (S : Measure 𝓧 → 𝓧 → ℝ)
    {π₀ Qₙ Q : Measure Θ} [IsProbabilityMeasure π₀] [IsProbabilityMeasure Q]
    {lam_n : ℝ} (hlam : 0 < lam_n) {gₙ : Θ → ℝ} {n : ℕ} (x : Fin n → 𝓧)
    (hg_meas : AEMeasurable gₙ π₀) (hg_bdd : ∃ M : ℝ, ∀ᵐ θ ∂π₀, M ≤ gₙ θ)
    (hQₙ : Qₙ = gibbsPosterior π₀ (fun θ ↦ lam_n * gₙ θ))
    (hkl : klDiv Q π₀ ≠ ∞) (hgQ : Integrable gₙ Q) :
    klDiv Q Qₙ ≠ ∞ ∧
      proObjective P S π₀ lam_n x Q - proObjective P S π₀ lam_n x Qₙ =
        bregmanScoreDiv P S gₙ x Q Qₙ + (klDiv Q Qₙ).toReal / lam_n := by
  let c : Θ → ℝ := fun θ ↦ lam_n * gₙ θ
  have hc : AEMeasurable c π₀ := hg_meas.const_mul lam_n
  have hbdd : ∃ M' : ℝ, ∀ᵐ θ ∂π₀, M' ≤ c θ := by
    obtain ⟨M, hM⟩ := hg_bdd
    exact ⟨lam_n * M, hM.mono fun _ h ↦ mul_le_mul_of_nonneg_left h hlam.le⟩
  have hc_int : Integrable c Q := hgQ.const_mul lam_n
  have hne : klDiv Q Qₙ ≠ ∞ := by
    rw [hQₙ]
    exact klDiv_gibbsPosterior_ne_top_of_integrable hc hbdd hc_int hkl
  refine ⟨hne, ?_⟩
  have hid_Q := toReal_klDiv_add_integral_eq_klDiv_gibbsPosterior_sub_log hc hbdd hc_int hkl
  have hid_Qn := toReal_klDiv_gibbsPosterior_add_integral hc hbdd
  rw [← hQₙ] at hid_Q hid_Qn
  have hint_Q : ∫ θ, c θ ∂Q = lam_n * ∫ θ, gₙ θ ∂Q := integral_const_mul lam_n gₙ
  have hint_Qn : ∫ θ, c θ ∂Qₙ = lam_n * ∫ θ, gₙ θ ∂Qₙ := integral_const_mul lam_n gₙ
  rw [hint_Q] at hid_Q
  rw [hint_Qn] at hid_Qn
  have hdiff_kl : (klDiv Q π₀).toReal - (klDiv Qₙ π₀).toReal =
      (klDiv Q Qₙ).toReal - lam_n * ((∫ θ, gₙ θ ∂Q) - (∫ θ, gₙ θ ∂Qₙ)) := by linarith
  have hdiv_kl : (klDiv Q π₀).toReal / lam_n - (klDiv Qₙ π₀).toReal / lam_n =
      (klDiv Q Qₙ).toReal / lam_n - ((∫ θ, gₙ θ ∂Q) - (∫ θ, gₙ θ ∂Qₙ)) := by
    rw [← sub_div, hdiff_kl, sub_div, mul_div_cancel_left₀ _ hlam.ne']
  rw [proObjective_def, proObjective_def, bregmanScoreDiv_def]
  linarith

/-- Under `IsFirstVariationOfScore`, $Q_n$ minimizes `proObjective` over all $Q \in
\mathcal{P}_{\pi_0}(\Theta)$ with $g_n \in L^1(Q)$. -/
theorem proObjective_gibbsPosterior_le (P : Kernel Θ 𝓧) (S : Measure 𝓧 → 𝓧 → ℝ)
    {π₀ Qₙ Q : Measure Θ} [IsProbabilityMeasure π₀] [IsProbabilityMeasure Q]
    {lam_n : ℝ} (hlam : 0 < lam_n) {gₙ : Θ → ℝ} {n : ℕ} (x : Fin n → 𝓧)
    (hg_meas : AEMeasurable gₙ π₀) (hg_bdd : ∃ M : ℝ, ∀ᵐ θ ∂π₀, M ≤ gₙ θ)
    (hQₙ : Qₙ = gibbsPosterior π₀ (fun θ ↦ lam_n * gₙ θ))
    (hg_var : IsFirstVariationOfScore P S π₀ Qₙ gₙ x)
    (hkl : klDiv Q π₀ ≠ ∞) (hgQ : Integrable gₙ Q) :
    proObjective P S π₀ lam_n x Qₙ ≤ proObjective P S π₀ lam_n x Q := by
  have hcurv := (proObjective_sub_eq_bregman_add_klDiv P S hlam x hg_meas hg_bdd hQₙ hkl hgQ).2
  have hbreg : 0 ≤ bregmanScoreDiv P S gₙ x Q Qₙ :=
    (isFirstVariationOfScore_def P S π₀ Qₙ gₙ x).mp hg_var Q inferInstance hkl
  have hkl_nn : 0 ≤ (klDiv Q Qₙ).toReal / lam_n :=
    div_nonneg ENNReal.toReal_nonneg hlam.le
  linarith

end EntropyCurvature

section FiniteParticleVariationalBound

variable {Θ 𝓧 : Type*} [MeasurableSpace Θ] [MeasurableSpace 𝓧]

/-- Information-processing and convexity bound: for $m \ge 1$ and any
joint probability measure $Q_m$ on `Fin m → Θ`,
$m \cdot d_{\mathrm{KL}}(\overline{Q}_m; \pi_0) \le d_{\mathrm{KL}}(Q_m; \pi_0^{\otimes m})$. -/
theorem mul_klDiv_meanParticleMarginal_le {m : ℕ} (hm : 0 < m)
    (Qm : Measure (Fin m → Θ)) [IsProbabilityMeasure Qm]
    (π₀ : Measure Θ) [IsProbabilityMeasure π₀] :
    (m : ℝ≥0∞) * klDiv (meanParticleMarginal Qm) π₀ ≤ klDiv Qm (productPrior m π₀) := by
  have hm_nn0 : (m : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hm0 : (m : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hmtop : (m : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top m
  have hw_sum : ∑ _ : Fin m, (m : ℝ≥0)⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_inv_cancel₀ hm_nn0]
  have hmean_eq : meanParticleMarginal Qm =
      ∑ j : Fin m, ((m : ℝ≥0)⁻¹ : ℝ≥0) • particleMarginal Qm j := by
    ext s hs
    simp [meanParticleMarginal_def, ENNReal.smul_def, ENNReal.coe_inv hm_nn0, Finset.mul_sum]
  have hpi_eq : π₀ = ∑ _ : Fin m, ((m : ℝ≥0)⁻¹ : ℝ≥0) • π₀ := by
    ext s hs
    simp [ENNReal.smul_def, ENNReal.coe_inv hm_nn0, ← mul_assoc,
      ENNReal.mul_inv_cancel hm0 hmtop]
  have hconv : klDiv (meanParticleMarginal Qm) π₀ ≤
      ∑ j : Fin m, (m : ℝ≥0∞)⁻¹ * klDiv (particleMarginal Qm j) π₀ := by
    have h := klDiv_finset_sum_le (s := (Finset.univ : Finset (Fin m))) hw_sum
      (μ := fun j ↦ particleMarginal Qm j) (ν := fun _ ↦ π₀)
    rw [← hmean_eq, ← hpi_eq] at h
    refine h.trans_eq ?_
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ENNReal.coe_inv hm_nn0, ENNReal.coe_natCast]
  calc (m : ℝ≥0∞) * klDiv (meanParticleMarginal Qm) π₀
      ≤ (m : ℝ≥0∞) * ∑ j : Fin m, (m : ℝ≥0∞)⁻¹ * klDiv (particleMarginal Qm j) π₀ :=
        mul_le_mul_right hconv (m : ℝ≥0∞)
    _ = ∑ j : Fin m, klDiv (particleMarginal Qm j) π₀ := by
        rw [← Finset.mul_sum, ← mul_assoc, ENNReal.mul_inv_cancel hm0 hmtop, one_mul]
    _ ≤ klDiv Qm (productPrior m π₀) := by
        rw [productPrior_def]
        simpa [particleMarginal_def] using
          sum_klDiv_eval_le_klDiv_pi Qm (fun _ : Fin m ↦ π₀)

/-- Finiteness of $d_{\mathrm{KL}}(Q_m; \pi_0^{\otimes m})$ implies finiteness of
$d_{\mathrm{KL}}(\overline{Q}_m; \pi_0)$ for $m \ge 1$. -/
theorem klDiv_meanParticleMarginal_ne_top {m : ℕ} (hm : 0 < m)
    {Qm : Measure (Fin m → Θ)} [IsProbabilityMeasure Qm]
    {π₀ : Measure Θ} [IsProbabilityMeasure π₀]
    (hkl : klDiv Qm (productPrior m π₀) ≠ ∞) :
    klDiv (meanParticleMarginal Qm) π₀ ≠ ∞ := by
  have hm0 : (m : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hmul : (m : ℝ≥0∞) * klDiv (meanParticleMarginal Qm) π₀ ≠ ∞ :=
    ne_top_of_le_ne_top hkl (mul_klDiv_meanParticleMarginal_le hm Qm π₀)
  intro htop
  rw [htop, ENNReal.mul_top hm0] at hmul
  exact hmul rfl

private lemma scaledLoss_meas_bdd
    (P : Kernel Θ 𝓧) (S : Measure 𝓧 → 𝓧 → ℝ)
    {π₀ : Measure Θ} {lam_n : ℝ} (hlam : 0 < lam_n)
    {n m : ℕ} (hm : 0 < m) (x : Fin n → 𝓧)
    (hL_meas : AEMeasurable (finiteParticleLoss (m := m) P S x) (productPrior m π₀))
    (hL_bdd : ∃ M : ℝ, ∀ᵐ θ ∂productPrior m π₀, M ≤ finiteParticleLoss P S x θ) :
    AEMeasurable (fun θ : Fin m → Θ ↦ (m : ℝ) * lam_n * finiteParticleLoss P S x θ)
      (productPrior m π₀) ∧
    ∃ M' : ℝ, ∀ᵐ θ ∂productPrior m π₀,
      M' ≤ (m : ℝ) * lam_n * finiteParticleLoss P S x θ := by
  have hmlam : 0 < (m : ℝ) * lam_n := mul_pos (Nat.cast_pos.mpr hm) hlam
  refine ⟨hL_meas.const_mul _, ?_⟩
  obtain ⟨M, hM⟩ := hL_bdd
  exact ⟨(m : ℝ) * lam_n * M, hM.mono fun _ h ↦ mul_le_mul_of_nonneg_left h hmlam.le⟩

/-- When $\lambda_n > 0$, $m \ge 1$, and $\mathsf{L}_{n,m}$ is $\pi_0^{\otimes m}$-almost everywhere
measurable and lower-bounded, the finite-particle Gibbs measure $Q_{n,m}$ is a probability
measure. -/
theorem isProbabilityMeasure_particleProGibbs
    (P : Kernel Θ 𝓧) (S : Measure 𝓧 → 𝓧 → ℝ)
    {π₀ : Measure Θ} [IsProbabilityMeasure π₀] {lam_n : ℝ} (hlam : 0 < lam_n)
    {n m : ℕ} (hm : 0 < m) (x : Fin n → 𝓧)
    (hL_meas : AEMeasurable (finiteParticleLoss (m := m) P S x) (productPrior m π₀))
    (hL_bdd : ∃ M : ℝ, ∀ᵐ θ ∂productPrior m π₀, M ≤ finiteParticleLoss P S x θ) :
    IsProbabilityMeasure (particleProGibbs (m := m) P S π₀ lam_n x) := by
  obtain ⟨hc, hbdd⟩ := scaledLoss_meas_bdd P S hlam hm x hL_meas hL_bdd
  rw [particleProGibbs_def]
  exact isProbabilityMeasure_gibbsPosterior_of_bddBelow hc hbdd

/-- When $\lambda_n > 0$, $m \ge 1$, and $\mathsf{L}_{n,m}$ is $\pi_0^{\otimes m}$-almost everywhere
measurable and lower-bounded, $d_{\mathrm{KL}}(Q_{n,m}; \pi_0^{\otimes m}) < \infty$. -/
theorem klDiv_particleProGibbs_ne_top
    (P : Kernel Θ 𝓧) (S : Measure 𝓧 → 𝓧 → ℝ)
    {π₀ : Measure Θ} [IsProbabilityMeasure π₀] {lam_n : ℝ} (hlam : 0 < lam_n)
    {n m : ℕ} (hm : 0 < m) (x : Fin n → 𝓧)
    (hL_meas : AEMeasurable (finiteParticleLoss (m := m) P S x) (productPrior m π₀))
    (hL_bdd : ∃ M : ℝ, ∀ᵐ θ ∂productPrior m π₀, M ≤ finiteParticleLoss P S x θ) :
    klDiv (particleProGibbs (m := m) P S π₀ lam_n x) (productPrior m π₀) ≠ ∞ := by
  obtain ⟨hc, hbdd⟩ := scaledLoss_meas_bdd P S hlam hm x hL_meas hL_bdd
  rw [particleProGibbs_def]
  exact klDiv_gibbsPosterior_self_ne_top hc hbdd

/-- When $\lambda_n > 0$, $m \ge 1$, and $\mathsf{L}_{n,m}$ is $\pi_0^{\otimes m}$-almost everywhere
measurable and lower-bounded, the particle PrO posterior $\overline{Q}_{n,m}$ is a probability
measure. -/
theorem isProbabilityMeasure_particleProPosterior
    (P : Kernel Θ 𝓧) (S : Measure 𝓧 → 𝓧 → ℝ)
    {π₀ : Measure Θ} [IsProbabilityMeasure π₀] {lam_n : ℝ} (hlam : 0 < lam_n)
    {n m : ℕ} (hm : 0 < m) (x : Fin n → 𝓧)
    (hL_meas : AEMeasurable (finiteParticleLoss (m := m) P S x) (productPrior m π₀))
    (hL_bdd : ∃ M : ℝ, ∀ᵐ θ ∂productPrior m π₀, M ≤ finiteParticleLoss P S x θ) :
    IsProbabilityMeasure (particleProPosterior P S π₀ lam_n m x) := by
  let _ := isProbabilityMeasure_particleProGibbs P S hlam hm x hL_meas hL_bdd
  rw [particleProPosterior_def]
  exact isProbabilityMeasure_meanParticleMarginal hm _

/-- When $\lambda_n > 0$, $m \ge 1$, and $\mathsf{L}_{n,m}$ is $\pi_0^{\otimes m}$-almost everywhere
measurable and lower-bounded, $d_{\mathrm{KL}}(\overline{Q}_{n,m}; \pi_0) < \infty$. -/
theorem klDiv_particleProPosterior_ne_top
    (P : Kernel Θ 𝓧) (S : Measure 𝓧 → 𝓧 → ℝ)
    {π₀ : Measure Θ} [IsProbabilityMeasure π₀] {lam_n : ℝ} (hlam : 0 < lam_n)
    {n m : ℕ} (hm : 0 < m) (x : Fin n → 𝓧)
    (hL_meas : AEMeasurable (finiteParticleLoss (m := m) P S x) (productPrior m π₀))
    (hL_bdd : ∃ M : ℝ, ∀ᵐ θ ∂productPrior m π₀, M ≤ finiteParticleLoss P S x θ) :
    klDiv (particleProPosterior P S π₀ lam_n m x) π₀ ≠ ∞ := by
  let _ := isProbabilityMeasure_particleProGibbs P S hlam hm x hL_meas hL_bdd
  rw [particleProPosterior_def]
  exact klDiv_meanParticleMarginal_ne_top hm
    (klDiv_particleProGibbs_ne_top P S hlam hm x hL_meas hL_bdd)

/-- Variational optimality of the finite-particle Gibbs measure $Q_{n,m}$ for
`particleObjective`. -/
theorem particleObjective_particleProGibbs_le (P : Kernel Θ 𝓧) (S : Measure 𝓧 → 𝓧 → ℝ)
    {π₀ : Measure Θ} [IsProbabilityMeasure π₀] {lam_n : ℝ} (hlam : 0 < lam_n)
    {n m : ℕ} (hm : 0 < m) (x : Fin n → 𝓧)
    (hL_meas : AEMeasurable (finiteParticleLoss (m := m) P S x) (productPrior m π₀))
    (hL_bdd : ∃ M : ℝ, ∀ᵐ θ ∂productPrior m π₀, M ≤ finiteParticleLoss P S x θ)
    (Qm : Measure (Fin m → Θ)) [IsProbabilityMeasure Qm]
    (hkl : klDiv Qm (productPrior m π₀) ≠ ∞)
    (hL_int : Integrable (finiteParticleLoss P S x) Qm) :
    particleObjective P S π₀ lam_n x (particleProGibbs (m := m) P S π₀ lam_n x) ≤
      particleObjective P S π₀ lam_n x Qm := by
  have hmlam : 0 < (m : ℝ) * lam_n := mul_pos (Nat.cast_pos.mpr hm) hlam
  obtain ⟨hc, hbdd⟩ := scaledLoss_meas_bdd P S hlam hm x hL_meas hL_bdd
  let c : (Fin m → Θ) → ℝ := fun θ ↦ (m : ℝ) * lam_n * finiteParticleLoss P S x θ
  have hc_int : Integrable c Qm := hL_int.const_mul ((m : ℝ) * lam_n)
  have hmin := toReal_klDiv_gibbsPosterior_add_integral hc hbdd
  have hle := neg_log_gibbsPartition_le_toReal_klDiv_add_integral hc hbdd hc_int hkl
  rw [← hmin] at hle
  have hint_G : ∫ θ, c θ ∂gibbsPosterior (productPrior m π₀) c =
      ((m : ℝ) * lam_n) * ∫ θ, finiteParticleLoss P S x θ ∂gibbsPosterior (productPrior m π₀) c :=
    integral_const_mul ((m : ℝ) * lam_n) _
  have hint_Qm : ∫ θ, c θ ∂Qm = ((m : ℝ) * lam_n) * ∫ θ, finiteParticleLoss P S x θ ∂Qm :=
    integral_const_mul ((m : ℝ) * lam_n) _
  rw [hint_G, hint_Qm] at hle
  have hdiv := div_le_div_of_nonneg_right hle hmlam.le
  rw [particleObjective_def, particleObjective_def, particleProGibbs_def]
  have h1 : ((klDiv (gibbsPosterior (productPrior m π₀) c) (productPrior m π₀)).toReal +
      (m : ℝ) * lam_n * ∫ θ, finiteParticleLoss P S x θ ∂gibbsPosterior (productPrior m π₀) c) /
        ((m : ℝ) * lam_n) =
      (∫ θ, finiteParticleLoss P S x θ ∂gibbsPosterior (productPrior m π₀) c) +
        (klDiv (gibbsPosterior (productPrior m π₀) c) (productPrior m π₀)).toReal /
          ((m : ℝ) * lam_n) := by
    rw [add_div, mul_div_cancel_left₀ _ hmlam.ne', add_comm]
  have h2 : ((klDiv Qm (productPrior m π₀)).toReal +
      (m : ℝ) * lam_n * ∫ θ, finiteParticleLoss P S x θ ∂Qm) / ((m : ℝ) * lam_n) =
      (∫ θ, finiteParticleLoss P S x θ ∂Qm) +
        (klDiv Qm (productPrior m π₀)).toReal / ((m : ℝ) * lam_n) := by
    rw [add_div, mul_div_cancel_left₀ _ hmlam.ne', add_comm]
  linarith

/-- On a product measure $Q^{\otimes m}$ ($m \ge 1$), the $m$-particle objective equals the ideal
PrO objective plus $\beta_{n,m}(Q)$. -/
theorem particleObjective_productPrior (P : Kernel Θ 𝓧) (S : Measure 𝓧 → 𝓧 → ℝ)
    (π₀ : Measure Θ) [IsProbabilityMeasure π₀] (lam_n : ℝ) {n m : ℕ} (hm : 0 < m)
    (x : Fin n → 𝓧) (Q : Measure Θ) [IsProbabilityMeasure Q] :
    particleObjective P S π₀ lam_n x (productPrior m Q) =
      proObjective P S π₀ lam_n x Q + finiteParticleBias P S m x Q := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [particleObjective_def, proObjective_def, finiteParticleBias_def]
  have hkl : klDiv (productPrior m Q) (productPrior m π₀) = (m : ℝ≥0∞) * klDiv Q π₀ := by
    rw [productPrior_def, productPrior_def, klDiv_pi_const, Fintype.card_fin]
  rw [hkl, ENNReal.toReal_mul, ENNReal.toReal_natCast, mul_div_mul_left _ _ hm0]
  ring

end FiniteParticleVariationalBound

section FiniteParticleVariationalSandwich

variable {Θ 𝓧 : Type u} [MeasurableSpace Θ] [MeasurableSpace 𝓧]

/-- **Finite-particle variational upper bound** (`\label{lemma:bound}`, first display): for every
competitor $Q \in \mathcal{P}_{\pi_0}(\Theta)$ with $d_{\mathrm{KL}}(Q; \pi_0) < \infty$,
$\mathrm{proObjective}(\overline{Q}_{n,m}) \le \mathrm{proObjective}(Q) + \beta_{n,m}(Q)$. -/
theorem proObjective_particleProPosterior_le (P : Kernel Θ 𝓧) [IsMarkovKernel P]
    {S : Measure 𝓧 → 𝓧 → ℝ} (hS : IsConvexScoringRule S)
    {π₀ : Measure Θ} [IsProbabilityMeasure π₀] {lam_n : ℝ} (hlam : 0 < lam_n)
    {n m : ℕ} (hm : 0 < m) (x : Fin n → 𝓧)
    (hL_meas : AEMeasurable (finiteParticleLoss (m := m) P S x) (productPrior m π₀))
    (hL_bdd : ∃ M : ℝ, ∀ᵐ θ ∂productPrior m π₀, M ≤ finiteParticleLoss P S x θ)
    (h_int_gibbs : ∀ i : Fin n,
      Integrable (fun θ : Fin m → Θ ↦ S (inducedPredictive P (empiricalMeasure θ)) (x i))
        (particleProGibbs (m := m) P S π₀ lam_n x))
    (Q : Measure Θ) [IsProbabilityMeasure Q] (hklQ : klDiv Q π₀ ≠ ∞)
    (hL_int_Q : Integrable (finiteParticleLoss P S x) (productPrior m Q)) :
    proObjective P S π₀ lam_n x (particleProPosterior P S π₀ lam_n m x) ≤
      proObjective P S π₀ lam_n x Q + finiteParticleBias P S m x Q := by
  have hmlam : 0 < (m : ℝ) * lam_n := mul_pos (Nat.cast_pos.mpr hm) hlam
  let Qnm := particleProGibbs (m := m) P S π₀ lam_n x
  let _ : IsProbabilityMeasure Qnm :=
    isProbabilityMeasure_particleProGibbs P S hlam hm x hL_meas hL_bdd
  have hQnm_kl : klDiv Qnm (productPrior m π₀) ≠ ∞ :=
    klDiv_particleProGibbs_ne_top P S hlam hm x hL_meas hL_bdd
  have hscore_le : empiricalScore S x (inducedPredictive P (meanParticleMarginal Qnm)) ≤
      ∫ θ, finiteParticleLoss P S x θ ∂Qnm :=
    empiricalScore_meanParticleMarginal_le P hS hm x Qnm h_int_gibbs
  have hkl_le : (klDiv (meanParticleMarginal Qnm) π₀).toReal / lam_n ≤
      (klDiv Qnm (productPrior m π₀)).toReal / ((m : ℝ) * lam_n) := by
    have hmul := ENNReal.toReal_mono hQnm_kl (mul_klDiv_meanParticleMarginal_le hm Qnm π₀)
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at hmul
    have hdiv := div_le_div_of_nonneg_right hmul hmlam.le
    rwa [mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr hm.ne')] at hdiv
  have hstep1 : proObjective P S π₀ lam_n x (particleProPosterior P S π₀ lam_n m x) ≤
      particleObjective P S π₀ lam_n x Qnm := by
    rw [particleProPosterior_def, proObjective_def, particleObjective_def]
    linarith
  have hkl_prodQ : klDiv (productPrior m Q) (productPrior m π₀) ≠ ∞ := by
    rw [productPrior_def, productPrior_def, klDiv_pi_const, Fintype.card_fin]
    exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top m) hklQ
  have hstep2 : particleObjective P S π₀ lam_n x Qnm ≤
      particleObjective P S π₀ lam_n x (productPrior m Q) :=
    particleObjective_particleProGibbs_le P S hlam hm x hL_meas hL_bdd (productPrior m Q)
      hkl_prodQ hL_int_Q
  rw [particleObjective_productPrior P S π₀ lam_n hm x Q] at hstep2
  linarith

/-- **Finite-particle variational sandwich** (`\label{lemma:bound}`, second display): when $Q_n$
minimizes `proObjective` over $\{Q \in \mathcal{P}(\Theta) : d_{\mathrm{KL}}(Q; \pi_0) < \infty\}$,
$0 \le \mathrm{proObjective}(\overline{Q}_{n,m}) - \mathrm{proObjective}(Q_n) \le \beta_{n,m}(Q_n)$.
-/
theorem proObjective_particleProPosterior_sub_le (P : Kernel Θ 𝓧) [IsMarkovKernel P]
    {S : Measure 𝓧 → 𝓧 → ℝ} (hS : IsConvexScoringRule S)
    {π₀ Qₙ : Measure Θ} [IsProbabilityMeasure π₀] [IsProbabilityMeasure Qₙ]
    {lam_n : ℝ} (hlam : 0 < lam_n) {n m : ℕ} (hm : 0 < m) (x : Fin n → 𝓧)
    (hL_meas : AEMeasurable (finiteParticleLoss (m := m) P S x) (productPrior m π₀))
    (hL_bdd : ∃ M : ℝ, ∀ᵐ θ ∂productPrior m π₀, M ≤ finiteParticleLoss P S x θ)
    (h_int_gibbs : ∀ i : Fin n,
      Integrable (fun θ : Fin m → Θ ↦ S (inducedPredictive P (empiricalMeasure θ)) (x i))
        (particleProGibbs (m := m) P S π₀ lam_n x))
    (hklQn : klDiv Qₙ π₀ ≠ ∞)
    (hL_int_Qn : Integrable (finiteParticleLoss P S x) (productPrior m Qₙ))
    (hmin : ∀ Q : Measure Θ, IsProbabilityMeasure Q → klDiv Q π₀ ≠ ∞ →
      proObjective P S π₀ lam_n x Qₙ ≤ proObjective P S π₀ lam_n x Q) :
    0 ≤ proObjective P S π₀ lam_n x (particleProPosterior P S π₀ lam_n m x) -
        proObjective P S π₀ lam_n x Qₙ ∧
      proObjective P S π₀ lam_n x (particleProPosterior P S π₀ lam_n m x) -
        proObjective P S π₀ lam_n x Qₙ ≤ finiteParticleBias P S m x Qₙ := by
  have hbar_prob : IsProbabilityMeasure (particleProPosterior P S π₀ lam_n m x) :=
    isProbabilityMeasure_particleProPosterior P S hlam hm x hL_meas hL_bdd
  have hbar_kl : klDiv (particleProPosterior P S π₀ lam_n m x) π₀ ≠ ∞ :=
    klDiv_particleProPosterior_ne_top P S hlam hm x hL_meas hL_bdd
  have hlow := hmin (particleProPosterior P S π₀ lam_n m x) hbar_prob hbar_kl
  have hupp := proObjective_particleProPosterior_le P hS hlam hm x hL_meas hL_bdd
    h_int_gibbs Qₙ hklQn hL_int_Qn
  exact ⟨by linarith, by linarith⟩

end FiniteParticleVariationalSandwich

section PinskerHelper

/-- Real-valued Pinsker inequality for the $[0, 1]$-normalized probability total variation
distance `tvDist μ ν / 2`: when $d_{\mathrm{KL}}(\mu; \nu) < \infty$,
$\mathrm{tvDist}(\mu, \nu) / 2 \le \sqrt{d_{\mathrm{KL}}(\mu; \nu) / 2}$. -/
theorem tvDist_div_two_le_sqrt_klDiv {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hkl : klDiv μ ν ≠ ∞) :
    tvDist μ ν / 2 ≤ Real.sqrt ((klDiv μ ν).toReal / 2) := by
  have hetv : etvDist μ ν ^ 2 ≤ 2 * klDiv μ ν := TauCeti.etvDist_sq_le_two_mul_klDiv
  have hof : ENNReal.ofReal (tvDist μ ν ^ 2) ≤ 2 * klDiv μ ν := by
    rw [sq, ENNReal.ofReal_mul tvDist_nonneg, ofReal_tvDist, ← sq]
    exact hetv
  have hne : 2 * klDiv μ ν ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofNat_ne_top hkl
  have htoReal := ENNReal.toReal_mono hne hof
  rw [ENNReal.toReal_ofReal (sq_nonneg _), ENNReal.toReal_mul, ENNReal.toReal_ofNat] at htoReal
  have hdiv : (tvDist μ ν / 2) ^ 2 ≤ (klDiv μ ν).toReal / 2 := by linarith
  have hnn : 0 ≤ tvDist μ ν / 2 := div_nonneg tvDist_nonneg zero_le_two
  calc tvDist μ ν / 2 = Real.sqrt ((tvDist μ ν / 2) ^ 2) := (Real.sqrt_sq hnn).symm
    _ ≤ Real.sqrt ((klDiv μ ν).toReal / 2) := Real.sqrt_le_sqrt hdiv

end PinskerHelper

section KLAndTVCloseness

variable {Θ 𝓧 : Type u} [MeasurableSpace Θ] [MeasurableSpace 𝓧]

private lemma isProbabilityMeasure_gibbsIdeal
    {π₀ Qₙ : Measure Θ} [IsProbabilityMeasure π₀]
    {lam_n : ℝ} (hlam : 0 < lam_n) {gₙ : Θ → ℝ}
    (hg_meas : AEMeasurable gₙ π₀) (hg_bdd : ∃ M₀ : ℝ, ∀ᵐ θ ∂π₀, M₀ ≤ gₙ θ)
    (hQₙ : Qₙ = gibbsPosterior π₀ (fun θ ↦ lam_n * gₙ θ)) :
    IsProbabilityMeasure Qₙ := by
  obtain ⟨M₀, hM₀⟩ := hg_bdd
  rw [hQₙ]
  exact isProbabilityMeasure_gibbsPosterior_of_bddBelow (hg_meas.const_mul lam_n)
    ⟨lam_n * M₀, hM₀.mono fun _ h ↦ mul_le_mul_of_nonneg_left h hlam.le⟩

/-- **One-particle KL closeness** (`\label{lemma:kl-closeness}`, first display):
$d_{\mathrm{KL}}(\overline{Q}_{n,m}; Q_n) < \infty$ and
$d_{\mathrm{KL}}(\overline{Q}_{n,m}; Q_n) \le \lambda_n \beta_{n,m}(Q_n)$. -/
theorem klDiv_particleProPosterior_le_bias (P : Kernel Θ 𝓧) [IsMarkovKernel P]
    {S : Measure 𝓧 → 𝓧 → ℝ} (hS : IsConvexScoringRule S)
    {π₀ Qₙ : Measure Θ} [IsProbabilityMeasure π₀]
    {lam_n : ℝ} (hlam : 0 < lam_n) {gₙ : Θ → ℝ} {n m : ℕ} (hm : 0 < m) (x : Fin n → 𝓧)
    (hg_meas : AEMeasurable gₙ π₀) (hg_bdd : ∃ M : ℝ, ∀ᵐ θ ∂π₀, M ≤ gₙ θ)
    (hQₙ : Qₙ = gibbsPosterior π₀ (fun θ ↦ lam_n * gₙ θ))
    (hg_var : IsFirstVariationOfScore P S π₀ Qₙ gₙ x)
    (hL_meas : AEMeasurable (finiteParticleLoss (m := m) P S x) (productPrior m π₀))
    (hL_bdd : ∃ M : ℝ, ∀ᵐ θ ∂productPrior m π₀, M ≤ finiteParticleLoss P S x θ)
    (h_int_gibbs : ∀ i : Fin n,
      Integrable (fun θ : Fin m → Θ ↦ S (inducedPredictive P (empiricalMeasure θ)) (x i))
        (particleProGibbs (m := m) P S π₀ lam_n x))
    (hg_bar : Integrable gₙ (particleProPosterior P S π₀ lam_n m x))
    (hL_int_Qn : Integrable (finiteParticleLoss P S x) (productPrior m Qₙ)) :
    klDiv (particleProPosterior P S π₀ lam_n m x) Qₙ ≠ ∞ ∧
      (klDiv (particleProPosterior P S π₀ lam_n m x) Qₙ).toReal ≤
        lam_n * finiteParticleBias P S m x Qₙ := by
  let _ : IsProbabilityMeasure Qₙ := isProbabilityMeasure_gibbsIdeal hlam hg_meas hg_bdd hQₙ
  have hQn_kl : klDiv Qₙ π₀ ≠ ∞ := by
    obtain ⟨M, hM⟩ := hg_bdd
    rw [hQₙ]
    exact klDiv_gibbsPosterior_self_ne_top (hg_meas.const_mul lam_n)
      ⟨lam_n * M, hM.mono fun _ h ↦ mul_le_mul_of_nonneg_left h hlam.le⟩
  let _ : IsProbabilityMeasure (particleProPosterior P S π₀ lam_n m x) :=
    isProbabilityMeasure_particleProPosterior P S hlam hm x hL_meas hL_bdd
  have hbar_kl : klDiv (particleProPosterior P S π₀ lam_n m x) π₀ ≠ ∞ :=
    klDiv_particleProPosterior_ne_top P S hlam hm x hL_meas hL_bdd
  obtain ⟨hne, hcurv⟩ := proObjective_sub_eq_bregman_add_klDiv P S hlam x hg_meas hg_bdd hQₙ
    hbar_kl hg_bar
  have hbreg : 0 ≤ bregmanScoreDiv P S gₙ x (particleProPosterior P S π₀ lam_n m x) Qₙ :=
    (isFirstVariationOfScore_def P S π₀ Qₙ gₙ x).mp hg_var _ inferInstance hbar_kl
  have hupp := proObjective_particleProPosterior_le P hS hlam hm x hL_meas hL_bdd
    h_int_gibbs Qₙ hQn_kl hL_int_Qn
  have hdiv : (klDiv (particleProPosterior P S π₀ lam_n m x) Qₙ).toReal / lam_n ≤
      finiteParticleBias P S m x Qₙ := by linarith
  exact ⟨hne, ((div_le_iff₀ hlam).mp hdiv).trans_eq (mul_comm _ _)⟩

/-- **One-particle $O(\lambda_n / m)$ KL rate** (`\label{lemma:kl-closeness}`, second display):
under `HasVanishingParticleBias`, $d_{\mathrm{KL}}(\overline{Q}_{n,m}; Q_n) \le
\lambda_n C M_n(Q_n) / m$. -/
theorem klDiv_particleProPosterior_le_rate (P : Kernel Θ 𝓧) [IsMarkovKernel P]
    {S : Measure 𝓧 → 𝓧 → ℝ} (hS : IsConvexScoringRule S)
    {M : ∀ n : ℕ, (Fin n → 𝓧) → Measure Θ → ℝ} {C : ℝ}
    (h_bias : HasVanishingParticleBias P S M C)
    {π₀ Qₙ : Measure Θ} [IsProbabilityMeasure π₀]
    {lam_n : ℝ} (hlam : 0 < lam_n) {gₙ : Θ → ℝ} {n m : ℕ} (hm : 0 < m) (x : Fin n → 𝓧)
    (hg_meas : AEMeasurable gₙ π₀) (hg_bdd : ∃ M₀ : ℝ, ∀ᵐ θ ∂π₀, M₀ ≤ gₙ θ)
    (hQₙ : Qₙ = gibbsPosterior π₀ (fun θ ↦ lam_n * gₙ θ))
    (hg_var : IsFirstVariationOfScore P S π₀ Qₙ gₙ x)
    (hL_meas : AEMeasurable (finiteParticleLoss (m := m) P S x) (productPrior m π₀))
    (hL_bdd : ∃ M₀ : ℝ, ∀ᵐ θ ∂productPrior m π₀, M₀ ≤ finiteParticleLoss P S x θ)
    (h_int_gibbs : ∀ i : Fin n,
      Integrable (fun θ : Fin m → Θ ↦ S (inducedPredictive P (empiricalMeasure θ)) (x i))
        (particleProGibbs (m := m) P S π₀ lam_n x))
    (hg_bar : Integrable gₙ (particleProPosterior P S π₀ lam_n m x))
    (hL_int_Qn : Integrable (finiteParticleLoss P S x) (productPrior m Qₙ)) :
    (klDiv (particleProPosterior P S π₀ lam_n m x) Qₙ).toReal ≤
      lam_n * (C * M n x Qₙ) / (m : ℝ) := by
  let _ : IsProbabilityMeasure Qₙ := isProbabilityMeasure_gibbsIdeal hlam hg_meas hg_bdd hQₙ
  have hkl := (klDiv_particleProPosterior_le_bias P hS hlam hm x hg_meas hg_bdd hQₙ hg_var
    hL_meas hL_bdd h_int_gibbs hg_bar hL_int_Qn).2
  have hrate := ((hasVanishingParticleBias_def P S M C).mp h_bias).2 n m hm x Qₙ
  calc (klDiv (particleProPosterior P S π₀ lam_n m x) Qₙ).toReal
      ≤ lam_n * finiteParticleBias P S m x Qₙ := hkl
    _ ≤ lam_n * (C * M n x Qₙ / (m : ℝ)) := mul_le_mul_of_nonneg_left hrate.2 hlam.le
    _ = lam_n * (C * M n x Qₙ) / (m : ℝ) := (mul_div_assoc _ _ _).symm

/-- **One-particle Pinsker total-variation bias bound**:
$\mathrm{tvDist}(\overline{Q}_{n,m}, Q_n) / 2 \le \sqrt{\lambda_n \beta_{n,m}(Q_n) / 2}$. -/
theorem tvDist_particleProPosterior_le_bias (P : Kernel Θ 𝓧) [IsMarkovKernel P]
    {S : Measure 𝓧 → 𝓧 → ℝ} (hS : IsConvexScoringRule S)
    {π₀ Qₙ : Measure Θ} [IsProbabilityMeasure π₀]
    {lam_n : ℝ} (hlam : 0 < lam_n) {gₙ : Θ → ℝ} {n m : ℕ} (hm : 0 < m) (x : Fin n → 𝓧)
    (hg_meas : AEMeasurable gₙ π₀) (hg_bdd : ∃ M₀ : ℝ, ∀ᵐ θ ∂π₀, M₀ ≤ gₙ θ)
    (hQₙ : Qₙ = gibbsPosterior π₀ (fun θ ↦ lam_n * gₙ θ))
    (hg_var : IsFirstVariationOfScore P S π₀ Qₙ gₙ x)
    (hL_meas : AEMeasurable (finiteParticleLoss (m := m) P S x) (productPrior m π₀))
    (hL_bdd : ∃ M₀ : ℝ, ∀ᵐ θ ∂productPrior m π₀, M₀ ≤ finiteParticleLoss P S x θ)
    (h_int_gibbs : ∀ i : Fin n,
      Integrable (fun θ : Fin m → Θ ↦ S (inducedPredictive P (empiricalMeasure θ)) (x i))
        (particleProGibbs (m := m) P S π₀ lam_n x))
    (hg_bar : Integrable gₙ (particleProPosterior P S π₀ lam_n m x))
    (hL_int_Qn : Integrable (finiteParticleLoss P S x) (productPrior m Qₙ)) :
    tvDist (particleProPosterior P S π₀ lam_n m x) Qₙ / 2 ≤
      Real.sqrt (lam_n * finiteParticleBias P S m x Qₙ / 2) := by
  let _ : IsProbabilityMeasure Qₙ := isProbabilityMeasure_gibbsIdeal hlam hg_meas hg_bdd hQₙ
  let _ : IsProbabilityMeasure (particleProPosterior P S π₀ lam_n m x) :=
    isProbabilityMeasure_particleProPosterior P S hlam hm x hL_meas hL_bdd
  obtain ⟨hne, hkl⟩ := klDiv_particleProPosterior_le_bias P hS hlam hm x hg_meas hg_bdd hQₙ
    hg_var hL_meas hL_bdd h_int_gibbs hg_bar hL_int_Qn
  exact (tvDist_div_two_le_sqrt_klDiv _ _ hne).trans
    (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hkl zero_le_two))

/-- **One-particle Pinsker total-variation rate** (Appendix A.2): under `HasVanishingParticleBias`,
$\mathrm{tvDist}(\overline{Q}_{n,m}, Q_n) / 2 \le \sqrt{\lambda_n C M_n(Q_n) / (2 m)}$. -/
theorem tvDist_particleProPosterior_le_rate (P : Kernel Θ 𝓧) [IsMarkovKernel P]
    {S : Measure 𝓧 → 𝓧 → ℝ} (hS : IsConvexScoringRule S)
    {M : ∀ n : ℕ, (Fin n → 𝓧) → Measure Θ → ℝ} {C : ℝ}
    (h_bias : HasVanishingParticleBias P S M C)
    {π₀ Qₙ : Measure Θ} [IsProbabilityMeasure π₀]
    {lam_n : ℝ} (hlam : 0 < lam_n) {gₙ : Θ → ℝ} {n m : ℕ} (hm : 0 < m) (x : Fin n → 𝓧)
    (hg_meas : AEMeasurable gₙ π₀) (hg_bdd : ∃ M₀ : ℝ, ∀ᵐ θ ∂π₀, M₀ ≤ gₙ θ)
    (hQₙ : Qₙ = gibbsPosterior π₀ (fun θ ↦ lam_n * gₙ θ))
    (hg_var : IsFirstVariationOfScore P S π₀ Qₙ gₙ x)
    (hL_meas : AEMeasurable (finiteParticleLoss (m := m) P S x) (productPrior m π₀))
    (hL_bdd : ∃ M₀ : ℝ, ∀ᵐ θ ∂productPrior m π₀, M₀ ≤ finiteParticleLoss P S x θ)
    (h_int_gibbs : ∀ i : Fin n,
      Integrable (fun θ : Fin m → Θ ↦ S (inducedPredictive P (empiricalMeasure θ)) (x i))
        (particleProGibbs (m := m) P S π₀ lam_n x))
    (hg_bar : Integrable gₙ (particleProPosterior P S π₀ lam_n m x))
    (hL_int_Qn : Integrable (finiteParticleLoss P S x) (productPrior m Qₙ)) :
    tvDist (particleProPosterior P S π₀ lam_n m x) Qₙ / 2 ≤
      Real.sqrt (lam_n * (C * M n x Qₙ) / (2 * (m : ℝ))) := by
  let _ : IsProbabilityMeasure Qₙ := isProbabilityMeasure_gibbsIdeal hlam hg_meas hg_bdd hQₙ
  have htv := tvDist_particleProPosterior_le_bias P hS hlam hm x hg_meas hg_bdd hQₙ hg_var
    hL_meas hL_bdd h_int_gibbs hg_bar hL_int_Qn
  have hrate := ((hasVanishingParticleBias_def P S M C).mp h_bias).2 n m hm x Qₙ
  refine htv.trans (Real.sqrt_le_sqrt ?_)
  calc lam_n * finiteParticleBias P S m x Qₙ / 2
      ≤ lam_n * (C * M n x Qₙ / (m : ℝ)) / 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hrate.2 hlam.le) zero_le_two
    _ = lam_n * (C * M n x Qₙ) / (2 * (m : ℝ)) := by ring

end KLAndTVCloseness

end Papers.arxiv_2610_01818
