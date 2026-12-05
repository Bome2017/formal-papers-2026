module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tong Wu, Zhiyong Chen, Guo Lu, Li Song,
   Feng Yang, Meixia Tao, Wenjun Zhang, "Joint Source-Channel-Generation Coding: From
   Distortion-oriented Reconstruction to Semantic-consistent Generation", arXiv:2601.12808 (v1),
   https://arxiv.org/abs/2601.12808. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Conditional
public import PaperLib.InformationTheory.KullbackLeibler.VariationalEntropy

/-!
# Conditional Variational Cross-Entropy and Markov Trajectory ELBO

This module formalizes Section III.A, Eq. (4) of Wu et al., *Joint Source-Channel-Generation
Coding: From Distortion-oriented Reconstruction to Semantic-consistent Generation*
(`arXiv:2601.12808v1`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Discrete conditional variational cross-entropy** (Eq. 4, discrete case): exact KL-gap identity
   and Gibbs inequality $H(\mathbf{X} \mid \hat{\mathbf{Y}}) \le
   \mathbb{E}[-\log q_\theta(\mathbf{x} \mid \hat{\mathbf{y}})]$.
2. **General-measure trajectory ELBO and three-term Markov decomposition** (Eq. 4):
   general $\sigma$-finite density Gibbs inequality, variational ELBO marginalization, exact
   three-term Markov decomposition into Reconstruction Term, Prior Matching Term, and Posterior KL
   Sum, measure-level `klDiv` identifications, and vanishing of the prior-matching term when the
   terminal noise law is independent of $\mathbf{x}_0$.

## Main declarations

- `Papers.arxiv_2601_12808.posteriorFiberPMF`,
  `Papers.arxiv_2601_12808.condVariationalCrossEntropy`,
  `Papers.arxiv_2601_12808.condVariationalCrossEntropy_eq_add_expected_klDiv`,
  `Papers.arxiv_2601_12808.condEntropyReal_le_condVariationalCrossEntropy`.
- `Papers.arxiv_2601_12808.densityCondCrossEntropy`,
  `Papers.arxiv_2601_12808.condDensityDiffEntropy_le_densityCondCrossEntropy`,
  `Papers.arxiv_2601_12808.trajMarginalDensity`, `Papers.arxiv_2601_12808.negTrajectoryELBO`,
  `Papers.arxiv_2601_12808.densityCondCrossEntropy_le_negTrajectoryELBO`,
  `Papers.arxiv_2601_12808.condDensityDiffEntropy_le_negTrajectoryELBO`,
  `Papers.arxiv_2601_12808.markovFwdDensity`, `Papers.arxiv_2601_12808.markovRevDensity`,
  `Papers.arxiv_2601_12808.trajReconTerm`, `Papers.arxiv_2601_12808.trajPriorMatchingTerm`,
  `Papers.arxiv_2601_12808.trajPosteriorKLTerm`,
  `Papers.arxiv_2601_12808.negTrajectoryELBO_eq_three_term_decomposition`,
  `Papers.arxiv_2601_12808.condDensityDiffEntropy_le_three_term_trajectoryELBO`,
  `Papers.arxiv_2601_12808.trajPriorMatchingTerm_eq_zero_of_eq`,
  `Papers.arxiv_2601_12808.trajPriorMatchingTerm_eq_expected_klDiv`,
  `Papers.arxiv_2601_12808.trajPosteriorKLTerm_eq_expected_klDiv`,
  `Papers.arxiv_2601_12808.exists_three_term_trajectoryELBO_witness`.

## Source correspondence

- `JSCGC-arxiv.tex`, Section III.A, lines 104–113 (Eq. 4).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open InformationTheory MeasureTheory ProbabilityTheory Real Set

namespace Papers.arxiv_2601_12808

/-! ### 1A. Discrete conditional variational cross-entropy (Eq. 4, discrete case) -/

section DiscreteVariationalCrossEntropy

variable {X Y : Type*} [Fintype X] [Fintype Y]
  [MeasurableSpace X] [MeasurableSingletonClass X]
  [MeasurableSpace Y] [MeasurableSingletonClass Y]

private lemma toPMF_map_snd_apply_eq {α β : Type*} [Finite α] [Finite β]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    (ρ : Measure (α × β)) [IsProbabilityMeasure ρ] (y : β) :
    ρ.toPMF.map Prod.snd y = ρ.snd {y} := by
  rw [show ρ.toPMF.map Prod.snd = ρ.snd.toPMF by
    rw [← PMF.toMeasure_inj, ← PMF.toMeasure_map _ _ measurable_snd, ρ.toPMF_toMeasure,
      ρ.snd.toPMF_toMeasure]; rfl, Measure.toPMF_apply]

private lemma condEntropyReal_eq_sum_fiber (ρ : Measure (X × Y)) [IsProbabilityMeasure ρ] :
    condEntropyReal ρ = ∑ y : Y, if hy : ρ.toPMF.map Prod.snd y ≠ 0 then
      (ρ.toPMF.map Prod.snd y).toReal *
        pmfShannonEntropyReal ((ρ.toPMF.fiberCond Prod.snd y hy).map Prod.fst)
      else 0 := by
  have h1 : shannonEntropyReal ρ = pmfShannonEntropyReal ρ.toPMF := by
    conv_lhs => rw [← ρ.toPMF_toMeasure]
    rw [shannonEntropyReal_toMeasure]
  have h2 : pmfShannonEntropyReal (ρ.toPMF.map Prod.snd) = shannonEntropyReal ρ.snd := by
    rw [PMF.ext fun y ↦ (toPMF_map_snd_apply_eq ρ y).trans (ρ.snd.toPMF_apply y).symm,
      ← shannonEntropyReal_toMeasure, ρ.snd.toPMF_toMeasure]
  have hgrp := pmfShannonEntropyReal_grouping ρ.toPMF Prod.snd
  have hchain := shannonEntropyReal_eq_snd_add_condEntropyReal ρ
  have hsum_eq :
      (∑ y : Y, if hy : ρ.toPMF.map Prod.snd y ≠ 0 then
        (ρ.toPMF.map Prod.snd y).toReal * pmfShannonEntropyReal (ρ.toPMF.fiberCond Prod.snd y hy)
        else 0) =
      ∑ y : Y, if hy : ρ.toPMF.map Prod.snd y ≠ 0 then
        (ρ.toPMF.map Prod.snd y).toReal *
          pmfShannonEntropyReal ((ρ.toPMF.fiberCond Prod.snd y hy).map Prod.fst)
        else 0 := by
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    split_ifs with hy
    · congr 1
      exact ((pmfShannonEntropyReal_map_eq_iff _ _).mpr fun ⟨x₁, y₁⟩ hx₁ ⟨x₂, y₂⟩ hx₂ h12 ↦ by
        rw [PMF.support_fiberCond] at hx₁ hx₂
        exact Prod.ext h12 (hx₁.1.trans hx₂.1.symm)).symm
    · rfl
  linarith

/-- The **posterior fiber PMF** $p(\mathbf{x} \mid \hat{\mathbf{y}} = y)$ given positive marginal
mass `hy : ρ.toPMF.map Prod.snd y ≠ 0`. -/
def posteriorFiberPMF (ρ : Measure (X × Y)) [IsProbabilityMeasure ρ] (y : Y)
    (hy : ρ.toPMF.map Prod.snd y ≠ 0) : PMF X :=
  (ρ.toPMF.fiberCond Prod.snd y hy).map Prod.fst

/-- Definitional unfolding of `posteriorFiberPMF`. -/
lemma posteriorFiberPMF_def (ρ : Measure (X × Y)) [IsProbabilityMeasure ρ] (y : Y)
    (hy : ρ.toPMF.map Prod.snd y ≠ 0) :
    posteriorFiberPMF ρ y hy = (ρ.toPMF.fiberCond Prod.snd y hy).map Prod.fst := by
  rfl

/-- The **conditional variational cross-entropy**
$\mathbb{E}_{(\mathbf{x}, \hat{\mathbf{y}}) \sim \rho}[-\log q_\theta(\mathbf{x} \mid
\hat{\mathbf{y}})]$ relative to $q_\theta : Y \to \mathrm{PMF}\;X$. -/
def condVariationalCrossEntropy (ρ : Measure (X × Y)) [IsProbabilityMeasure ρ]
    (q_θ : Y → PMF X) : ℝ :=
  ∑ y : Y, if hy : ρ.toPMF.map Prod.snd y ≠ 0 then
    (ρ.toPMF.map Prod.snd y).toReal *
      (pmfCrossEntropy (posteriorFiberPMF ρ y hy) (q_θ y)).toReal
    else 0

/-- Definitional unfolding of `condVariationalCrossEntropy`. -/
lemma condVariationalCrossEntropy_def (ρ : Measure (X × Y)) [IsProbabilityMeasure ρ]
    (q_θ : Y → PMF X) :
    condVariationalCrossEntropy ρ q_θ =
      ∑ y : Y, if hy : ρ.toPMF.map Prod.snd y ≠ 0 then
        (ρ.toPMF.map Prod.snd y).toReal *
          (pmfCrossEntropy (posteriorFiberPMF ρ y hy) (q_θ y)).toReal
        else 0 := by
  rfl

/-- **Exact conditional cross-entropy decomposition**:
$\mathbb{E}_\rho[-\log q_\theta(\mathbf{x} \mid \hat{\mathbf{y}})] =
H(\mathbf{X} \mid \hat{\mathbf{Y}}) + \mathbb{E}_{\hat{\mathbf{y}}}[D_{\mathrm{KL}}(p(\cdot \mid
\hat{\mathbf{y}}) \Vert q_\theta(\cdot \mid \hat{\mathbf{y}}))]$. -/
theorem condVariationalCrossEntropy_eq_add_expected_klDiv (ρ : Measure (X × Y))
    [IsProbabilityMeasure ρ] (q_θ : Y → PMF X)
    (hfin : ∀ (y : Y) (hy : ρ.toPMF.map Prod.snd y ≠ 0),
      pmfCrossEntropy (posteriorFiberPMF ρ y hy) (q_θ y) ≠ ∞) :
    condVariationalCrossEntropy ρ q_θ =
      condEntropyReal ρ +
        ∑ y : Y, if hy : ρ.toPMF.map Prod.snd y ≠ 0 then
          (ρ.toPMF.map Prod.snd y).toReal *
            (klDiv (posteriorFiberPMF ρ y hy).toMeasure (q_θ y).toMeasure).toReal
          else 0 := by
  rw [condVariationalCrossEntropy_def, condEntropyReal_eq_sum_fiber, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  split_ifs with hy
  · have hdecomp := pmfCrossEntropy_eq_pmfShannonEntropy_add_klDiv
      (posteriorFiberPMF ρ y hy) (q_θ y)
    have hce_fin := hfin y hy
    rw [hdecomp] at hce_fin
    have hsh_fin : pmfShannonEntropy (posteriorFiberPMF ρ y hy) ≠ ∞ :=
      fun htop ↦ hce_fin (by simp [htop])
    have hkl_fin : klDiv (posteriorFiberPMF ρ y hy).toMeasure (q_θ y).toMeasure ≠ ∞ :=
      fun htop ↦ hce_fin (by simp [htop])
    rw [hdecomp, ENNReal.toReal_add hsh_fin hkl_fin, toReal_pmfShannonEntropy,
      posteriorFiberPMF_def, mul_add]
  · simp

/-- **Conditional variational cross-entropy upper bound** (Eq. 4, first inequality, discrete case):
$H(\mathbf{X} \mid \hat{\mathbf{Y}}) \le
\mathbb{E}_\rho[-\log q_\theta(\mathbf{x} \mid \hat{\mathbf{y}})]$. -/
theorem condEntropyReal_le_condVariationalCrossEntropy (ρ : Measure (X × Y))
    [IsProbabilityMeasure ρ] (q_θ : Y → PMF X)
    (hfin : ∀ (y : Y) (hy : ρ.toPMF.map Prod.snd y ≠ 0),
      pmfCrossEntropy (posteriorFiberPMF ρ y hy) (q_θ y) ≠ ∞) :
    condEntropyReal ρ ≤ condVariationalCrossEntropy ρ q_θ := by
  rw [condVariationalCrossEntropy_eq_add_expected_klDiv ρ q_θ hfin]
  refine le_add_of_nonneg_right (Finset.sum_nonneg fun y _ ↦ ?_)
  split_ifs
  · exact mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  · exact le_rfl

end DiscreteVariationalCrossEntropy

/-! ### 1B. General-measure trajectory ELBO and three-term Markov decomposition (Eq. 4) -/

section TrajectoryELBO

variable {Y X Z : Type*} [MeasurableSpace Y] [MeasurableSpace X] [MeasurableSpace Z]

private lemma integrable_finset_sum' {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 : Integrable (fun x ↦ f a x + ∑ i ∈ s, f i x) μ :=
      (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    exact h1.congr (Filter.Eventually.of_forall fun x ↦ by simp [Finset.sum_insert ha])

private lemma integral_finset_sum' {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hf_a := hf a (Finset.mem_insert_self a s)
    have hf_s : ∀ i ∈ s, Integrable (f i) μ := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [integral_add hf_a (integrable_finset_sum' s hf_s), ih hf_s]

/-- **Density-level conditional variational cross-entropy**
$\mathbb{E}_{(\hat{\mathbf{y}}, \mathbf{x}_0) \sim p}[-\log q_\theta(\mathbf{x}_0 \mid
\hat{\mathbf{y}})]$ on general measure spaces `(Y, mY)` and `(X, mX)`. -/
def densityCondCrossEntropy (mY : Measure Y) (mX : Measure X) (p₀Y : Y × X → ℝ)
    (qCond : Y → X → ℝ) : ℝ :=
  -∫ w, p₀Y w * Real.log (qCond w.1 w.2) ∂(mY.prod mX)

/-- Definitional unfolding of `densityCondCrossEntropy`. -/
lemma densityCondCrossEntropy_def (mY : Measure Y) (mX : Measure X) (p₀Y : Y × X → ℝ)
    (qCond : Y → X → ℝ) :
    densityCondCrossEntropy mY mX p₀Y qCond =
      -∫ w, p₀Y w * Real.log (qCond w.1 w.2) ∂(mY.prod mX) := by
  rfl

/-- **Exact conditional cross-entropy KL gap identity** on $\sigma$-finite measure spaces:
$\mathbb{E}_p[-\log q_\theta(\mathbf{x}_0 \mid \hat{\mathbf{y}})] =
h(\mathbf{X}_0 \mid \hat{\mathbf{Y}}) + \mathbb{E}_{\hat{\mathbf{y}}}[
D_{\mathrm{KL}}(p(\cdot \mid \hat{\mathbf{y}}) \Vert q_\theta(\cdot \mid \hat{\mathbf{y}}))]$. -/
theorem densityCondCrossEntropy_eq_add_expected_densityRelEntropy {mY : Measure Y} {mX : Measure X}
    [SigmaFinite mY] [SigmaFinite mX] {p₀Y : Y × X → ℝ} {qCond : Y → X → ℝ}
    (hp_nonneg : ∀ w, 0 ≤ p₀Y w) (hp_one : ∫ w, p₀Y w ∂(mY.prod mX) = 1)
    (hp_log : Integrable (fun w ↦ p₀Y w * Real.log (p₀Y w)) (mY.prod mX))
    (hp1_log : Integrable (fun y ↦ marginalFstDensity mX p₀Y y *
      Real.log (marginalFstDensity mX p₀Y y)) mY)
    (hq_ac : ∀ᵐ w ∂(mY.prod mX), p₀Y w ≠ 0 → qCond w.1 w.2 ≠ 0)
    (hq_log : Integrable (fun w ↦ p₀Y w * Real.log (qCond w.1 w.2)) (mY.prod mX)) :
    densityCondCrossEntropy mY mX p₀Y qCond =
      condDensityDiffEntropy mY mX p₀Y +
        ∫ y, marginalFstDensity mX p₀Y y *
          densityRelEntropy mX (condDensity mX p₀Y y) (qCond y) ∂mY := by
  have hgap := barberAgakov_kl_gap hp_nonneg hp_one hp_log hp1_log hq_ac hq_log
  rw [barberAgakovBound_def] at hgap
  rw [densityCondCrossEntropy_def]; linarith

/-- **Gibbs' inequality for conditional differential entropy** (Eq. 4, first inequality):
$h(\mathbf{X}_0 \mid \hat{\mathbf{Y}}) \le
\mathbb{E}_p[-\log q_\theta(\mathbf{x}_0 \mid \hat{\mathbf{y}})]$. -/
theorem condDensityDiffEntropy_le_densityCondCrossEntropy {mY : Measure Y} {mX : Measure X}
    [SigmaFinite mY] [SigmaFinite mX] {p₀Y : Y × X → ℝ} {qCond : Y → X → ℝ}
    (hp_nonneg : ∀ w, 0 ≤ p₀Y w) (hp_one : ∫ w, p₀Y w ∂(mY.prod mX) = 1)
    (hp_log : Integrable (fun w ↦ p₀Y w * Real.log (p₀Y w)) (mY.prod mX))
    (hp1_log : Integrable (fun y ↦ marginalFstDensity mX p₀Y y *
      Real.log (marginalFstDensity mX p₀Y y)) mY)
    (hq_nonneg : ∀ y x₀, 0 ≤ qCond y x₀) (hq_one : ∀ y, ∫ x₀, qCond y x₀ ∂mX = 1)
    (hq_ac : ∀ᵐ w ∂(mY.prod mX), p₀Y w ≠ 0 → qCond w.1 w.2 ≠ 0)
    (hq_log : Integrable (fun w ↦ p₀Y w * Real.log (qCond w.1 w.2)) (mY.prod mX)) :
    condDensityDiffEntropy mY mX p₀Y ≤ densityCondCrossEntropy mY mX p₀Y qCond := by
  have hba := barberAgakovBound_le_mutualInfo hp_nonneg hp_one hp_log hp1_log
    hq_nonneg hq_one hq_ac hq_log
  rw [barberAgakovBound_def] at hba
  rw [densityCondCrossEntropy_def]; linarith

/-- The **marginal generative conditional density**
$q_\theta(\mathbf{x}_0 \mid \hat{\mathbf{y}}) = \int q_\theta(\mathbf{x}_{0:T} \mid
\hat{\mathbf{y}})\,d\mathbf{x}_{1:T}$ integrated over `(Z, mZ)`. -/
def trajMarginalDensity (mZ : Measure Z) (qTraj : Y → X → Z → ℝ) (y : Y) (x₀ : X) : ℝ :=
  ∫ z, qTraj y x₀ z ∂mZ

omit [MeasurableSpace Y] [MeasurableSpace X] in
/-- Definitional unfolding of `trajMarginalDensity`. -/
lemma trajMarginalDensity_def (mZ : Measure Z) (qTraj : Y → X → Z → ℝ) (y : Y) (x₀ : X) :
    trajMarginalDensity mZ qTraj y x₀ = ∫ z, qTraj y x₀ z ∂mZ := by
  rfl

/-- The **negative trajectory Evidence Lower Bound** (Eq. 4, third expression):
$\mathbb{E}_p\big[-\log \frac{q_\theta(\mathbf{x}_{0:T} \mid \hat{\mathbf{y}})}
{p(\mathbf{x}_{1:T} \mid \mathbf{x}_0, \hat{\mathbf{y}})}\big]$. -/
def negTrajectoryELBO (mY : Measure Y) (mX : Measure X) (mZ : Measure Z)
    (p₀Y : Y × X → ℝ) (pFwd qTraj : Y → X → Z → ℝ) : ℝ :=
  ∫ w, p₀Y w * (-variationalELBO mZ (qTraj w.1 w.2) (pFwd w.1 w.2)) ∂(mY.prod mX)

/-- Definitional unfolding of `negTrajectoryELBO`. -/
lemma negTrajectoryELBO_def (mY : Measure Y) (mX : Measure X) (mZ : Measure Z)
    (p₀Y : Y × X → ℝ) (pFwd qTraj : Y → X → Z → ℝ) :
    negTrajectoryELBO mY mX mZ p₀Y pFwd qTraj =
      ∫ w, p₀Y w * (-variationalELBO mZ (qTraj w.1 w.2) (pFwd w.1 w.2)) ∂(mY.prod mX) := by
  rfl

/-- **Evidence Lower Bound (ELBO) marginalization inequality** (Eq. 4, second inequality):
$\mathbb{E}_p[-\log q_\theta(\mathbf{x}_0 \mid \hat{\mathbf{y}})] \le
\mathbb{E}_p[-\log (q_\theta(\mathbf{x}_{0:T} \mid \hat{\mathbf{y}}) /
p(\mathbf{x}_{1:T} \mid \mathbf{x}_0, \hat{\mathbf{y}}))]$. -/
theorem densityCondCrossEntropy_le_negTrajectoryELBO {mY : Measure Y} {mX : Measure X}
    {mZ : Measure Z} [SigmaFinite mZ] {p₀Y : Y × X → ℝ} {pFwd qTraj : Y → X → Z → ℝ}
    (hp₀_nonneg : ∀ w, 0 ≤ p₀Y w) (hq_nonneg : ∀ (w : Y × X) z, 0 ≤ qTraj w.1 w.2 z)
    (hq_int : ∀ w, p₀Y w ≠ 0 → Integrable (qTraj w.1 w.2) mZ)
    (hq_marg_pos : ∀ w, p₀Y w ≠ 0 → 0 < trajMarginalDensity mZ qTraj w.1 w.2)
    (hp_nonneg : ∀ (w : Y × X) z, 0 ≤ pFwd w.1 w.2 z)
    (hp_one : ∀ w, p₀Y w ≠ 0 → ∫ z, pFwd w.1 w.2 z ∂mZ = 1)
    (hp_ac : ∀ w, p₀Y w ≠ 0 → ∀ᵐ z ∂mZ, pFwd w.1 w.2 z ≠ 0 → qTraj w.1 w.2 z ≠ 0)
    (hp_log_p : ∀ w, p₀Y w ≠ 0 →
      Integrable (fun z ↦ pFwd w.1 w.2 z * Real.log (pFwd w.1 w.2 z)) mZ)
    (hp_log_q : ∀ w, p₀Y w ≠ 0 →
      Integrable (fun z ↦ pFwd w.1 w.2 z * Real.log (qTraj w.1 w.2 z)) mZ)
    (hce_int : Integrable (fun w ↦ p₀Y w *
      Real.log (trajMarginalDensity mZ qTraj w.1 w.2)) (mY.prod mX))
    (helbo_int : Integrable (fun w ↦ p₀Y w *
      (-variationalELBO mZ (qTraj w.1 w.2) (pFwd w.1 w.2))) (mY.prod mX)) :
    densityCondCrossEntropy mY mX p₀Y (trajMarginalDensity mZ qTraj) ≤
      negTrajectoryELBO mY mX mZ p₀Y pFwd qTraj := by
  rw [densityCondCrossEntropy_def, negTrajectoryELBO_def, ← integral_neg]
  refine integral_mono hce_int.neg helbo_int fun w ↦ ?_
  dsimp only [Pi.neg_apply]
  by_cases hw : p₀Y w = 0
  · simp [hw]
  · have helbo := variationalELBO_le_log_marginal mZ (qTraj w.1 w.2) (pFwd w.1 w.2)
      (hq_nonneg w) (hq_int w hw) (hq_marg_pos w hw) (hp_nonneg w) (hp_one w hw)
      (hp_ac w hw) (hp_log_p w hw) (hp_log_q w hw)
    rw [← trajMarginalDensity_def] at helbo
    rw [← mul_neg]
    exact mul_le_mul_of_nonneg_left (neg_le_neg helbo) (hp₀_nonneg w)

/-- **Combined Gibbs + ELBO upper bound on conditional differential entropy** (Eq. 4):
$h(\mathbf{X}_0 \mid \hat{\mathbf{Y}}) \le
\mathbb{E}_p[-\log (q_\theta(\mathbf{x}_{0:T} \mid \hat{\mathbf{y}}) /
p(\mathbf{x}_{1:T} \mid \mathbf{x}_0, \hat{\mathbf{y}}))]$. -/
theorem condDensityDiffEntropy_le_negTrajectoryELBO {mY : Measure Y} {mX : Measure X}
    {mZ : Measure Z} [SigmaFinite mY] [SigmaFinite mX] [SigmaFinite mZ]
    {p₀Y : Y × X → ℝ} {pFwd qTraj : Y → X → Z → ℝ}
    (hp₀_nonneg : ∀ w, 0 ≤ p₀Y w) (hp₀_one : ∫ w, p₀Y w ∂(mY.prod mX) = 1)
    (hp₀_log : Integrable (fun w ↦ p₀Y w * Real.log (p₀Y w)) (mY.prod mX))
    (hp1_log : Integrable (fun y ↦ marginalFstDensity mX p₀Y y *
      Real.log (marginalFstDensity mX p₀Y y)) mY)
    (hq_nonneg : ∀ (w : Y × X) z, 0 ≤ qTraj w.1 w.2 z)
    (hq_marg_one : ∀ y, ∫ x₀, trajMarginalDensity mZ qTraj y x₀ ∂mX = 1)
    (hq_int : ∀ w, p₀Y w ≠ 0 → Integrable (qTraj w.1 w.2) mZ)
    (hq_marg_pos : ∀ w, p₀Y w ≠ 0 → 0 < trajMarginalDensity mZ qTraj w.1 w.2)
    (hp_nonneg : ∀ (w : Y × X) z, 0 ≤ pFwd w.1 w.2 z)
    (hp_one : ∀ w, p₀Y w ≠ 0 → ∫ z, pFwd w.1 w.2 z ∂mZ = 1)
    (hp_ac : ∀ w, p₀Y w ≠ 0 → ∀ᵐ z ∂mZ, pFwd w.1 w.2 z ≠ 0 → qTraj w.1 w.2 z ≠ 0)
    (hp_log_p : ∀ w, p₀Y w ≠ 0 →
      Integrable (fun z ↦ pFwd w.1 w.2 z * Real.log (pFwd w.1 w.2 z)) mZ)
    (hp_log_q : ∀ w, p₀Y w ≠ 0 →
      Integrable (fun z ↦ pFwd w.1 w.2 z * Real.log (qTraj w.1 w.2 z)) mZ)
    (hce_int : Integrable (fun w ↦ p₀Y w *
      Real.log (trajMarginalDensity mZ qTraj w.1 w.2)) (mY.prod mX))
    (helbo_int : Integrable (fun w ↦ p₀Y w *
      (-variationalELBO mZ (qTraj w.1 w.2) (pFwd w.1 w.2))) (mY.prod mX)) :
    condDensityDiffEntropy mY mX p₀Y ≤ negTrajectoryELBO mY mX mZ p₀Y pFwd qTraj :=
  (condDensityDiffEntropy_le_densityCondCrossEntropy hp₀_nonneg hp₀_one hp₀_log hp1_log
    (fun y x₀ ↦ integral_nonneg (hq_nonneg (y, x₀))) hq_marg_one
    (Filter.Eventually.of_forall fun w hw ↦ (hq_marg_pos w hw).ne') hce_int).trans
    (densityCondCrossEntropy_le_negTrajectoryELBO hp₀_nonneg hq_nonneg hq_int hq_marg_pos
      hp_nonneg hp_one hp_ac hp_log_p hp_log_q hce_int helbo_int)

/-- **Measure-level KL identification for probability densities**: `densityRelEntropy mX p q`
equals `(klDiv (mX.withDensity (ENNReal.ofReal ∘ p)) (mX.withDensity (ENNReal.ofReal ∘ q))).toReal`
whenever `p, q` are probability densities with `p ≪ q` almost everywhere. -/
theorem densityRelEntropy_eq_toReal_klDiv_of_ac {mX : Measure X} [SigmaFinite mX] {p q : X → ℝ}
    (hp_nonneg : ∀ x, 0 ≤ p x) (hp_one : ∫ x, p x ∂mX = 1)
    (hq_nonneg : ∀ x, 0 ≤ q x) (hq_one : ∫ x, q x ∂mX = 1)
    (hpq_ac : ∀ᵐ x ∂mX, p x ≠ 0 → q x ≠ 0)
    (hp_log_p : Integrable (fun x ↦ p x * Real.log (p x)) mX)
    (hp_log_q : Integrable (fun x ↦ p x * Real.log (q x)) mX) :
    densityRelEntropy mX p q =
      (klDiv (mX.withDensity fun x ↦ ENNReal.ofReal (p x))
        (mX.withDensity fun x ↦ ENNReal.ofReal (q x))).toReal := by
  have hq_int : Integrable q mX := by
    by_contra h; rw [integral_undef h] at hq_one; norm_num at hq_one
  have hde := log_marginal_eq_klDiv_add_variationalELBO mX q p hq_nonneg hq_int
    (by rw [hq_one]; exact zero_lt_one) hp_nonneg hp_one hpq_ac hp_log_p hp_log_q
  rw [hq_one, Real.log_one, variationalELBO_eq_neg_densityRelEntropy] at hde
  simp only [div_one] at hde; linarith

/-- The **backward-factorized forward Markov trajectory density**
$p(\mathbf{x}_{1:T} \mid \mathbf{x}_0, \hat{\mathbf{y}}) =
p(\mathbf{x}_T \mid \mathbf{x}_0) \prod_{t=2}^T p(\mathbf{x}_{t-1} \mid \mathbf{x}_t,
\mathbf{x}_0, \hat{\mathbf{y}})$ on `Fin (n + 1) → X` ($T = n + 1 \ge 1$). -/
def markovFwdDensity {n : ℕ} (pPrior : X → ℝ) (pPost : Fin n → X → X → ℝ)
    (z : Fin (n + 1) → X) : ℝ :=
  pPrior (z (Fin.last n)) * ∏ k : Fin n, pPost k (z k.succ) (z k.castSucc)

omit [MeasurableSpace X] in
/-- Definitional unfolding of `markovFwdDensity`. -/
lemma markovFwdDensity_def {n : ℕ} (pPrior : X → ℝ) (pPost : Fin n → X → X → ℝ)
    (z : Fin (n + 1) → X) :
    markovFwdDensity pPrior pPost z =
      pPrior (z (Fin.last n)) * ∏ k : Fin n, pPost k (z k.succ) (z k.castSucc) := by
  rfl

/-- The **reverse generative Markov trajectory density**
$q_\theta(\mathbf{x}_{0:T} \mid \hat{\mathbf{y}}) =
q_\theta(\mathbf{x}_0 \mid \mathbf{x}_1, \hat{\mathbf{y}}) \cdot p(\mathbf{x}_T) \cdot
\prod_{t=2}^T q_\theta(\mathbf{x}_{t-1} \mid \mathbf{x}_t, \hat{\mathbf{y}})$ on
`Fin (n + 1) → X` ($T = n + 1 \ge 1$). -/
def markovRevDensity {n : ℕ} (qRecon : X → ℝ) (qPrior : X → ℝ)
    (qPost : Fin n → X → X → ℝ) (z : Fin (n + 1) → X) : ℝ :=
  qRecon (z 0) * qPrior (z (Fin.last n)) * ∏ k : Fin n, qPost k (z k.succ) (z k.castSucc)

omit [MeasurableSpace X] in
/-- Definitional unfolding of `markovRevDensity`. -/
lemma markovRevDensity_def {n : ℕ} (qRecon : X → ℝ) (qPrior : X → ℝ)
    (qPost : Fin n → X → X → ℝ) (z : Fin (n + 1) → X) :
    markovRevDensity qRecon qPrior qPost z =
      qRecon (z 0) * qPrior (z (Fin.last n)) * ∏ k : Fin n, qPost k (z k.succ) (z k.castSucc) := by
  rfl

omit [MeasurableSpace X] in
private lemma markovFwdDensity_cons {n : ℕ} (pPrior : X → ℝ) (pPost : Fin (n + 1) → X → X → ℝ)
    (x₁ : X) (z' : Fin (n + 1) → X) :
    markovFwdDensity pPrior pPost (Fin.cons (α := fun _ ↦ X) x₁ z') =
      pPost 0 (z' 0) x₁ * markovFwdDensity pPrior (fun k ↦ pPost k.succ) z' := by
  rw [markovFwdDensity_def, markovFwdDensity_def, Fin.prod_univ_succ]
  have hlast : Fin.cons (α := fun _ ↦ X) x₁ z' (Fin.last (n + 1)) = z' (Fin.last n) := by
    rw [← Fin.succ_last, Fin.cons_succ]
  have hprod : (∏ k : Fin n, pPost k.succ (Fin.cons (α := fun _ ↦ X) x₁ z' k.succ.succ)
      (Fin.cons (α := fun _ ↦ X) x₁ z' k.succ.castSucc)) =
      ∏ k : Fin n, pPost k.succ (z' k.succ) (z' k.castSucc) :=
    Finset.prod_congr rfl fun k _ ↦ by rw [Fin.cons_succ, ← Fin.succ_castSucc, Fin.cons_succ]
  rw [hlast, Fin.cons_succ, Fin.castSucc_zero, Fin.cons_zero, hprod]; ring

private lemma integral_markovFwdDensity_drop_zero {mX : Measure X} [SigmaFinite mX] {n : ℕ}
    (pPrior : X → ℝ) (pPost : Fin (n + 1) → X → X → ℝ) (F : (Fin (n + 1) → X) → ℝ)
    (hnorm₀ : ∀ x, ∫ x', pPost 0 x x' ∂mX = 1)
    (hint : Integrable (fun z : Fin (n + 2) → X ↦
      markovFwdDensity pPrior pPost z * F (Fin.tail z))
      (Measure.pi fun _ : Fin (n + 2) ↦ mX)) :
    Integrable (fun z' : Fin (n + 1) → X ↦
        markovFwdDensity pPrior (fun k ↦ pPost k.succ) z' * F z')
        (Measure.pi fun _ : Fin (n + 1) ↦ mX) ∧
      (∫ z : Fin (n + 2) → X, markovFwdDensity pPrior pPost z * F (Fin.tail z)
          ∂(Measure.pi fun _ : Fin (n + 2) ↦ mX)) =
        ∫ z' : Fin (n + 1) → X, markovFwdDensity pPrior (fun k ↦ pPost k.succ) z' * F z'
          ∂(Measure.pi fun _ : Fin (n + 1) ↦ mX) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 2) ↦ X) 0
  have hmp := (MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (n + 2) ↦ mX) 0).symm
  have hcomp_int : Integrable ((fun z : Fin (n + 2) → X ↦
      markovFwdDensity pPrior pPost z * F (Fin.tail z)) ∘ e.symm)
      (mX.prod (Measure.pi fun _ : Fin (n + 1) ↦ mX)) :=
    (hmp.integrable_comp_emb e.symm.measurableEmbedding).mpr hint
  have heq_in : ∀ z' : Fin (n + 1) → X, (∫ x₁, ((fun z : Fin (n + 2) → X ↦
      markovFwdDensity pPrior pPost z * F (Fin.tail z)) ∘ e.symm) (x₁, z') ∂mX) =
      markovFwdDensity pPrior (fun k ↦ pPost k.succ) z' * F z' := fun z' ↦ by
    have hpt : ∀ x₁, ((fun z : Fin (n + 2) → X ↦
        markovFwdDensity pPrior pPost z * F (Fin.tail z)) ∘ e.symm) (x₁, z') =
        pPost 0 (z' 0) x₁ * (markovFwdDensity pPrior (fun k ↦ pPost k.succ) z' * F z') := by
      intro x₁
      have he : e.symm (x₁, z') = Fin.cons (α := fun _ ↦ X) x₁ z' := by
        simp [e, Fin.insertNthEquiv]
      simp only [Function.comp_apply, he]
      rw [markovFwdDensity_cons, Fin.tail_cons, mul_assoc]
    simp_rw [hpt, integral_mul_const, hnorm₀ (z' 0), one_mul]
  refine ⟨hcomp_int.integral_prod_right.congr (Filter.Eventually.of_forall heq_in), ?_⟩
  rw [← hmp.integral_comp' (fun z ↦ markovFwdDensity pPrior pPost z * F (Fin.tail z))]
  change ∫ p, ((fun z : Fin (n + 2) → X ↦
      markovFwdDensity pPrior pPost z * F (Fin.tail z)) ∘ e.symm) p ∂_ = _
  rw [integral_prod_symm _ hcomp_int]
  exact integral_congr_ae (Filter.Eventually.of_forall heq_in)

/-- **Terminal-state marginalization of a backward-factorized Markov density**: integrating
`markovFwdDensity pPrior pPost z * g (z (Fin.last n))` over `Measure.pi (fun _ ↦ mX)` collapses the
normalized backward kernels `pPost` to `1` and equals `∫ x, pPrior x * g x ∂mX`. -/
theorem integral_markovFwdDensity_mul_last {mX : Measure X} [SigmaFinite mX] :
    ∀ {n : ℕ} (pPrior : X → ℝ) (pPost : Fin n → X → X → ℝ) (g : X → ℝ),
      (∀ k x, ∫ x', pPost k x x' ∂mX = 1) →
      Integrable (fun z : Fin (n + 1) → X ↦
        markovFwdDensity pPrior pPost z * g (z (Fin.last n)))
        (Measure.pi fun _ : Fin (n + 1) ↦ mX) →
      ∫ z : Fin (n + 1) → X, markovFwdDensity pPrior pPost z * g (z (Fin.last n))
          ∂(Measure.pi fun _ : Fin (n + 1) ↦ mX) =
        ∫ x, pPrior x * g x ∂mX
  | 0, pPrior, pPost, g, _, _ => by
    have hmp := MeasureTheory.measurePreserving_funUnique mX (Fin 1)
    rw [← hmp.integral_comp' (fun x ↦ pPrior x * g x)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by
      simp [markovFwdDensity_def, MeasurableEquiv.funUnique, Fin.last])
  | n + 1, pPrior, pPost, g, hnorm, hint => by
    have htail : (fun z : Fin (n + 2) → X ↦
        markovFwdDensity pPrior pPost z * g (z (Fin.last (n + 1)))) =
        fun z ↦ markovFwdDensity pPrior pPost z * g (Fin.tail z (Fin.last n)) :=
      funext fun z ↦ by simp [Fin.tail, Fin.succ_last]
    rw [htail] at hint ⊢
    obtain ⟨hred_int, hstep⟩ := integral_markovFwdDensity_drop_zero pPrior pPost
      (fun z' ↦ g (z' (Fin.last n))) (hnorm 0) hint
    rw [hstep]
    exact integral_markovFwdDensity_mul_last pPrior (fun k ↦ pPost k.succ) g
      (fun k x ↦ hnorm k.succ x) hred_int

/-- Every normalized backward-factorized Markov density integrates to `1` on `Fin (n + 1) → X`. -/
theorem integral_markovFwdDensity_eq_one {mX : Measure X} [SigmaFinite mX] {n : ℕ}
    (pPrior : X → ℝ) (pPost : Fin n → X → X → ℝ)
    (hprior : ∫ x, pPrior x ∂mX = 1) (hnorm : ∀ k x, ∫ x', pPost k x x' ∂mX = 1)
    (hint : Integrable (markovFwdDensity pPrior pPost) (Measure.pi fun _ : Fin (n + 1) ↦ mX)) :
    ∫ z : Fin (n + 1) → X, markovFwdDensity pPrior pPost z
        ∂(Measure.pi fun _ : Fin (n + 1) ↦ mX) = 1 := by
  simpa [hprior] using
    integral_markovFwdDensity_mul_last pPrior pPost (fun _ ↦ 1) hnorm (by simpa using hint)

/-- **Single-step conditional marginalization of a backward-factorized Markov density**: for any
step `k : Fin n`, integrating `g (z k.succ) (z k.castSucc)` against `markovFwdDensity pPrior pPost`
replaces `g (x_t, x_{t-1})` by `∫ x', pPost k x_t x' * g x_t x' ∂mX` given `x_t = z k.succ`. -/
theorem integral_markovFwdDensity_mul_step {mX : Measure X} [SigmaFinite mX] :
    ∀ {n : ℕ} (pPrior : X → ℝ) (pPost : Fin n → X → X → ℝ) (k : Fin n) (g : X → X → ℝ),
      (∀ j x, ∫ x', pPost j x x' ∂mX = 1) →
      Integrable (fun z : Fin (n + 1) → X ↦
        markovFwdDensity pPrior pPost z * g (z k.succ) (z k.castSucc))
        (Measure.pi fun _ : Fin (n + 1) ↦ mX) →
      Integrable (fun z : Fin (n + 1) → X ↦
        markovFwdDensity pPrior pPost z * (∫ x', pPost k (z k.succ) x' * g (z k.succ) x' ∂mX))
        (Measure.pi fun _ : Fin (n + 1) ↦ mX) →
      ∫ z : Fin (n + 1) → X, markovFwdDensity pPrior pPost z * g (z k.succ) (z k.castSucc)
          ∂(Measure.pi fun _ : Fin (n + 1) ↦ mX) =
        ∫ z : Fin (n + 1) → X, markovFwdDensity pPrior pPost z *
            (∫ x', pPost k (z k.succ) x' * g (z k.succ) x' ∂mX)
          ∂(Measure.pi fun _ : Fin (n + 1) ↦ mX)
  | 0, _, _, k, _, _, _, _ => Fin.elim0 k
  | n + 1, pPrior, pPost, k, g, hnorm, hintL, hintR => by
    revert hintL hintR
    refine Fin.cases ?_ ?_ k
    · intro hintL hintR
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 2) ↦ X) 0
      have hmp := (MeasureTheory.measurePreserving_piFinSuccAbove
        (fun _ : Fin (n + 2) ↦ mX) 0).symm
      have hcompL : Integrable ((fun z : Fin (n + 2) → X ↦ markovFwdDensity pPrior pPost z *
          g (z (0 : Fin (n + 1)).succ) (z (0 : Fin (n + 1)).castSucc)) ∘ e.symm)
          (mX.prod (Measure.pi fun _ : Fin (n + 1) ↦ mX)) :=
        (hmp.integrable_comp_emb e.symm.measurableEmbedding).mpr hintL
      have htailR : (fun z : Fin (n + 2) → X ↦ markovFwdDensity pPrior pPost z *
            ∫ x', pPost 0 (z (0 : Fin (n + 1)).succ) x' *
              g (z (0 : Fin (n + 1)).succ) x' ∂mX) =
          fun z ↦ markovFwdDensity pPrior pPost z *
            ∫ x', pPost 0 (Fin.tail z 0) x' * g (Fin.tail z 0) x' ∂mX :=
        funext fun z ↦ by simp [Fin.tail]
      rw [htailR] at hintR ⊢
      rw [(integral_markovFwdDensity_drop_zero pPrior pPost
          (fun z' ↦ ∫ x', pPost 0 (z' 0) x' * g (z' 0) x' ∂mX) (hnorm 0) hintR).2,
        ← hmp.integral_comp' (fun z ↦ markovFwdDensity pPrior pPost z *
          g (z (0 : Fin (n + 1)).succ) (z (0 : Fin (n + 1)).castSucc))]
      change ∫ p, ((fun z : Fin (n + 2) → X ↦ markovFwdDensity pPrior pPost z *
        g (z (0 : Fin (n + 1)).succ) (z (0 : Fin (n + 1)).castSucc)) ∘ e.symm) p ∂_ = _
      rw [integral_prod_symm _ hcompL]
      refine integral_congr_ae (Filter.Eventually.of_forall fun z' ↦ ?_)
      have hpt : ∀ x₁, ((fun z : Fin (n + 2) → X ↦ markovFwdDensity pPrior pPost z *
          g (z (0 : Fin (n + 1)).succ) (z (0 : Fin (n + 1)).castSucc)) ∘ e.symm) (x₁, z') =
          markovFwdDensity pPrior (fun j ↦ pPost j.succ) z' * (pPost 0 (z' 0) x₁ * g (z' 0) x₁) :=
        fun x₁ ↦ by
          have he : e.symm (x₁, z') = Fin.cons (α := fun _ ↦ X) x₁ z' := by
            simp [e, Fin.insertNthEquiv]
          simp only [Function.comp_apply, he]
          rw [markovFwdDensity_cons, Fin.cons_succ, Fin.castSucc_zero, Fin.cons_zero]; ring
      simp_rw [hpt, integral_const_mul]
    · intro j hintL hintR
      have hL : (fun z : Fin (n + 2) → X ↦ markovFwdDensity pPrior pPost z *
            g (z j.succ.succ) (z j.succ.castSucc)) =
          fun z ↦ markovFwdDensity pPrior pPost z * g (Fin.tail z j.succ) (Fin.tail z j.castSucc) :=
        funext fun z ↦ by simp [Fin.tail]
      have hR : (fun z : Fin (n + 2) → X ↦ markovFwdDensity pPrior pPost z *
            ∫ x', pPost j.succ (z j.succ.succ) x' * g (z j.succ.succ) x' ∂mX) =
          fun z ↦ markovFwdDensity pPrior pPost z *
            ∫ x', pPost j.succ (Fin.tail z j.succ) x' * g (Fin.tail z j.succ) x' ∂mX :=
        funext fun z ↦ by simp [Fin.tail]
      rw [hL] at hintL ⊢; rw [hR] at hintR ⊢
      obtain ⟨hredL, hstepL⟩ := integral_markovFwdDensity_drop_zero pPrior pPost
        (fun z' ↦ g (z' j.succ) (z' j.castSucc)) (hnorm 0) hintL
      obtain ⟨hredR, hstepR⟩ := integral_markovFwdDensity_drop_zero pPrior pPost
        (fun z' ↦ ∫ x', pPost j.succ (z' j.succ) x' * g (z' j.succ) x' ∂mX) (hnorm 0) hintR
      rw [hstepL, hstepR]
      exact integral_markovFwdDensity_mul_step pPrior (fun i ↦ pPost i.succ) j g
        (fun i x ↦ hnorm i.succ x) hredL hredR

/-- The **Reconstruction Term** $\mathbb{E}_p[-\log q_\theta(\mathbf{x}_0 \mid \mathbf{x}_1,
\hat{\mathbf{y}})]$ in Section III.A, Eq. (4). -/
def trajReconTerm {n : ℕ} (mY : Measure Y) (mX : Measure X) (p₀Y : Y × X → ℝ)
    (pPrior : X → X → ℝ) (pPost : Fin n → Y → X → X → X → ℝ) (qRecon : Y → X → X → ℝ) : ℝ :=
  ∫ w, p₀Y w * (∫ z : Fin (n + 1) → X,
    markovFwdDensity (pPrior w.2) (fun k ↦ pPost k w.1 w.2) z * (-Real.log (qRecon w.1 (z 0) w.2))
    ∂(Measure.pi fun _ : Fin (n + 1) ↦ mX)) ∂(mY.prod mX)

/-- Definitional unfolding of `trajReconTerm`. -/
lemma trajReconTerm_def {n : ℕ} (mY : Measure Y) (mX : Measure X) (p₀Y : Y × X → ℝ)
    (pPrior : X → X → ℝ) (pPost : Fin n → Y → X → X → X → ℝ) (qRecon : Y → X → X → ℝ) :
    trajReconTerm mY mX p₀Y pPrior pPost qRecon =
      ∫ w, p₀Y w * (∫ z : Fin (n + 1) → X,
        markovFwdDensity (pPrior w.2) (fun k ↦ pPost k w.1 w.2) z *
          (-Real.log (qRecon w.1 (z 0) w.2))
        ∂(Measure.pi fun _ : Fin (n + 1) ↦ mX)) ∂(mY.prod mX) := by
  rfl

/-- The **Prior Matching Term**
$\mathbb{E}_p[D_{\mathrm{KL}}(p(\mathbf{x}_T \mid \mathbf{x}_0) \Vert p(\mathbf{x}_T))]$ in
Section III.A, Eq. (4). -/
def trajPriorMatchingTerm (mY : Measure Y) (mX : Measure X) (p₀Y : Y × X → ℝ)
    (pPrior : X → X → ℝ) (qPrior : X → ℝ) : ℝ :=
  ∫ w, p₀Y w * densityRelEntropy mX (pPrior w.2) qPrior ∂(mY.prod mX)

/-- Definitional unfolding of `trajPriorMatchingTerm`. -/
lemma trajPriorMatchingTerm_def (mY : Measure Y) (mX : Measure X) (p₀Y : Y × X → ℝ)
    (pPrior : X → X → ℝ) (qPrior : X → ℝ) :
    trajPriorMatchingTerm mY mX p₀Y pPrior qPrior =
      ∫ w, p₀Y w * densityRelEntropy mX (pPrior w.2) qPrior ∂(mY.prod mX) := by
  rfl

/-- The **Posterior KL Term** at step `k : Fin n` ($t = k + 2 \in \{2, \dots, n + 1\}$):
$\mathbb{E}_p[D_{\mathrm{KL}}(p(\mathbf{x}_{t-1} \mid \mathbf{x}_t, \mathbf{x}_0,
\hat{\mathbf{y}}) \Vert q_\theta(\mathbf{x}_{t-1} \mid \mathbf{x}_t, \hat{\mathbf{y}}))]$ in
Section III.A, Eq. (4). -/
def trajPosteriorKLTerm {n : ℕ} (mY : Measure Y) (mX : Measure X) (p₀Y : Y × X → ℝ)
    (pPrior : X → X → ℝ) (pPost : Fin n → Y → X → X → X → ℝ)
    (qPost : Fin n → Y → X → X → ℝ) (k : Fin n) : ℝ :=
  ∫ w, p₀Y w * (∫ z : Fin (n + 1) → X,
    markovFwdDensity (pPrior w.2) (fun j ↦ pPost j w.1 w.2) z *
      densityRelEntropy mX (pPost k w.1 w.2 (z k.succ)) (qPost k w.1 (z k.succ))
    ∂(Measure.pi fun _ : Fin (n + 1) ↦ mX)) ∂(mY.prod mX)

/-- Definitional unfolding of `trajPosteriorKLTerm`. -/
lemma trajPosteriorKLTerm_def {n : ℕ} (mY : Measure Y) (mX : Measure X) (p₀Y : Y × X → ℝ)
    (pPrior : X → X → ℝ) (pPost : Fin n → Y → X → X → X → ℝ)
    (qPost : Fin n → Y → X → X → ℝ) (k : Fin n) :
    trajPosteriorKLTerm mY mX p₀Y pPrior pPost qPost k =
      ∫ w, p₀Y w * (∫ z : Fin (n + 1) → X,
        markovFwdDensity (pPrior w.2) (fun j ↦ pPost j w.1 w.2) z *
          densityRelEntropy mX (pPost k w.1 w.2 (z k.succ)) (qPost k w.1 (z k.succ))
        ∂(Measure.pi fun _ : Fin (n + 1) ↦ mX)) ∂(mY.prod mX) := by
  rfl

omit [MeasurableSpace X] in
private lemma neg_log_markovRev_div_markovFwd {n : ℕ}
    {pPrior qRecon qPrior : X → ℝ} {pPost qPost : Fin n → X → X → ℝ} {z : Fin (n + 1) → X}
    (hpP : pPrior (z (Fin.last n)) ≠ 0) (hqR : qRecon (z 0) ≠ 0)
    (hqP : qPrior (z (Fin.last n)) ≠ 0)
    (hpK : ∀ k : Fin n, pPost k (z k.succ) (z k.castSucc) ≠ 0)
    (hqK : ∀ k : Fin n, qPost k (z k.succ) (z k.castSucc) ≠ 0) :
    -Real.log (markovRevDensity qRecon qPrior qPost z / markovFwdDensity pPrior pPost z) =
      (-Real.log (qRecon (z 0))) +
        Real.log (pPrior (z (Fin.last n)) / qPrior (z (Fin.last n))) +
        ∑ k : Fin n, Real.log (pPost k (z k.succ) (z k.castSucc) /
          qPost k (z k.succ) (z k.castSucc)) := by
  have hprodP : ∏ k : Fin n, pPost k (z k.succ) (z k.castSucc) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ ↦ hpK k
  have hprodQ : ∏ k : Fin n, qPost k (z k.succ) (z k.castSucc) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ ↦ hqK k
  rw [markovRevDensity_def, markovFwdDensity_def,
    Real.log_div (mul_ne_zero (mul_ne_zero hqR hqP) hprodQ) (mul_ne_zero hpP hprodP),
    Real.log_mul (mul_ne_zero hqR hqP) hprodQ, Real.log_mul hqR hqP,
    Real.log_mul hpP hprodP, Real.log_prod fun k _ ↦ hqK k, Real.log_prod fun k _ ↦ hpK k,
    Real.log_div hpP hqP,
    show (∑ k : Fin n, Real.log (pPost k (z k.succ) (z k.castSucc) /
        qPost k (z k.succ) (z k.castSucc))) =
      (∑ k : Fin n, Real.log (pPost k (z k.succ) (z k.castSucc))) -
        ∑ k : Fin n, Real.log (qPost k (z k.succ) (z k.castSucc)) by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ Real.log_div (hpK k) (hqK k)]
  ring

/-- **Exact three-term Markov trajectory ELBO decomposition** (Eq. 4 equality): on
`Fin (n + 1) → X` ($T = n + 1 \ge 1$) with `Measure.pi (fun _ ↦ mX)`, `negTrajectoryELBO`
decomposes identically into `trajReconTerm + trajPriorMatchingTerm + ∑ k, trajPosteriorKLTerm k`. -/
theorem negTrajectoryELBO_eq_three_term_decomposition {mY : Measure Y} {mX : Measure X}
    [SigmaFinite mX] {n : ℕ} {p₀Y : Y × X → ℝ} {pPrior : X → X → ℝ}
    {pPost : Fin n → Y → X → X → X → ℝ} {qRecon : Y → X → X → ℝ} {qPrior : X → ℝ}
    {qPost : Fin n → Y → X → X → ℝ}
    (hpPost_one : ∀ (w : Y × X) k x, ∫ x', pPost k w.1 w.2 x x' ∂mX = 1)
    (hqR_ne : ∀ w, p₀Y w ≠ 0 → ∀ᵐ z ∂(Measure.pi fun _ : Fin (n + 1) ↦ mX),
      markovFwdDensity (pPrior w.2) (fun k ↦ pPost k w.1 w.2) z ≠ 0 → qRecon w.1 (z 0) w.2 ≠ 0)
    (hqP_ne : ∀ w, p₀Y w ≠ 0 → ∀ᵐ z ∂(Measure.pi fun _ : Fin (n + 1) ↦ mX),
      markovFwdDensity (pPrior w.2) (fun k ↦ pPost k w.1 w.2) z ≠ 0 → qPrior (z (Fin.last n)) ≠ 0)
    (hqK_ne : ∀ w, p₀Y w ≠ 0 → ∀ k : Fin n, ∀ᵐ z ∂(Measure.pi fun _ : Fin (n + 1) ↦ mX),
      markovFwdDensity (pPrior w.2) (fun j ↦ pPost j w.1 w.2) z ≠ 0 →
        qPost k w.1 (z k.succ) (z k.castSucc) ≠ 0)
    (hrecon_z : ∀ w, p₀Y w ≠ 0 → Integrable (fun z : Fin (n + 1) → X ↦
      markovFwdDensity (pPrior w.2) (fun k ↦ pPost k w.1 w.2) z *
        (-Real.log (qRecon w.1 (z 0) w.2))) (Measure.pi fun _ : Fin (n + 1) ↦ mX))
    (hprior_z : ∀ w, p₀Y w ≠ 0 → Integrable (fun z : Fin (n + 1) → X ↦
      markovFwdDensity (pPrior w.2) (fun k ↦ pPost k w.1 w.2) z *
        Real.log (pPrior w.2 (z (Fin.last n)) / qPrior (z (Fin.last n))))
      (Measure.pi fun _ : Fin (n + 1) ↦ mX))
    (hpost_z : ∀ w, p₀Y w ≠ 0 → ∀ k : Fin n, Integrable (fun z : Fin (n + 1) → X ↦
      markovFwdDensity (pPrior w.2) (fun j ↦ pPost j w.1 w.2) z *
        Real.log (pPost k w.1 w.2 (z k.succ) (z k.castSucc) /
          qPost k w.1 (z k.succ) (z k.castSucc))) (Measure.pi fun _ : Fin (n + 1) ↦ mX))
    (hpost_kl_z : ∀ w, p₀Y w ≠ 0 → ∀ k : Fin n, Integrable (fun z : Fin (n + 1) → X ↦
      markovFwdDensity (pPrior w.2) (fun j ↦ pPost j w.1 w.2) z *
        densityRelEntropy mX (pPost k w.1 w.2 (z k.succ)) (qPost k w.1 (z k.succ)))
      (Measure.pi fun _ : Fin (n + 1) ↦ mX))
    (hrecon_w : Integrable (fun w ↦ p₀Y w * ∫ z : Fin (n + 1) → X,
      markovFwdDensity (pPrior w.2) (fun k ↦ pPost k w.1 w.2) z *
        (-Real.log (qRecon w.1 (z 0) w.2)) ∂(Measure.pi fun _ : Fin (n + 1) ↦ mX)) (mY.prod mX))
    (hprior_w : Integrable (fun w ↦ p₀Y w * densityRelEntropy mX (pPrior w.2) qPrior) (mY.prod mX))
    (hpost_w : ∀ k : Fin n, Integrable (fun w ↦ p₀Y w * ∫ z : Fin (n + 1) → X,
      markovFwdDensity (pPrior w.2) (fun j ↦ pPost j w.1 w.2) z *
        densityRelEntropy mX (pPost k w.1 w.2 (z k.succ)) (qPost k w.1 (z k.succ))
      ∂(Measure.pi fun _ : Fin (n + 1) ↦ mX)) (mY.prod mX)) :
    negTrajectoryELBO mY mX (Measure.pi fun _ : Fin (n + 1) ↦ mX) p₀Y
        (fun y x₀ ↦ markovFwdDensity (pPrior x₀) (fun k ↦ pPost k y x₀))
        (fun y x₀ ↦ markovRevDensity (fun x₁ ↦ qRecon y x₁ x₀) qPrior (fun k ↦ qPost k y)) =
      trajReconTerm mY mX p₀Y pPrior pPost qRecon +
        trajPriorMatchingTerm mY mX p₀Y pPrior qPrior +
        ∑ k : Fin n, trajPosteriorKLTerm mY mX p₀Y pPrior pPost qPost k := by
  let mZ := Measure.pi (fun _ : Fin (n + 1) ↦ mX)
  have hfiber : ∀ w, p₀Y w * (-variationalELBO mZ
        (markovRevDensity (fun x₁ ↦ qRecon w.1 x₁ w.2) qPrior (fun k ↦ qPost k w.1))
        (markovFwdDensity (pPrior w.2) (fun k ↦ pPost k w.1 w.2))) =
      p₀Y w * (∫ z, markovFwdDensity (pPrior w.2) (fun k ↦ pPost k w.1 w.2) z *
        (-Real.log (qRecon w.1 (z 0) w.2)) ∂mZ) +
      p₀Y w * densityRelEntropy mX (pPrior w.2) qPrior +
      ∑ k : Fin n, p₀Y w * (∫ z, markovFwdDensity (pPrior w.2) (fun j ↦ pPost j w.1 w.2) z *
        densityRelEntropy mX (pPost k w.1 w.2 (z k.succ)) (qPost k w.1 (z k.succ)) ∂mZ) := by
    intro w
    by_cases hw : p₀Y w = 0
    · simp [hw]
    · set pF := markovFwdDensity (pPrior w.2) (fun k ↦ pPost k w.1 w.2)
      set qR := markovRevDensity (fun x₁ ↦ qRecon w.1 x₁ w.2) qPrior (fun k ↦ qPost k w.1)
      have hae_z : (fun z ↦ -(pF z * Real.log (qR z / pF z))) =ᵐ[mZ]
          fun z ↦ (pF z * (-Real.log (qRecon w.1 (z 0) w.2)) +
            pF z * Real.log (pPrior w.2 (z (Fin.last n)) / qPrior (z (Fin.last n)))) +
            ∑ k : Fin n, pF z * Real.log (pPost k w.1 w.2 (z k.succ) (z k.castSucc) /
              qPost k w.1 (z k.succ) (z k.castSucc)) := by
        filter_upwards [hqR_ne w hw, hqP_ne w hw, ae_all_iff.mpr (hqK_ne w hw)] with z hzR hzP hzK
        by_cases hfz : pF z = 0
        · simp [hfz]
        · have hfac : pPrior w.2 (z (Fin.last n)) ≠ 0 ∧
              ∀ k : Fin n, pPost k w.1 w.2 (z k.succ) (z k.castSucc) ≠ 0 := by
            rw [show pF z = pPrior w.2 (z (Fin.last n)) *
                ∏ k : Fin n, pPost k w.1 w.2 (z k.succ) (z k.castSucc) from
              markovFwdDensity_def _ _ z] at hfz
            exact ⟨left_ne_zero_of_mul hfz,
              fun k ↦ Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hfz) k (Finset.mem_univ k)⟩
          rw [← mul_neg, neg_log_markovRev_div_markovFwd hfac.1 (hzR hfz) (hzP hfz)
            hfac.2 (fun k ↦ hzK k hfz), mul_add, mul_add, Finset.mul_sum]
      have hinner : -variationalELBO mZ qR pF =
          (∫ z, pF z * (-Real.log (qRecon w.1 (z 0) w.2)) ∂mZ) +
            densityRelEntropy mX (pPrior w.2) qPrior +
            ∑ k : Fin n, ∫ z, pF z *
              densityRelEntropy mX (pPost k w.1 w.2 (z k.succ)) (qPost k w.1 (z k.succ)) ∂mZ := by
        have hadd_z : Integrable (fun z : Fin (n + 1) → X ↦
            pF z * (-Real.log (qRecon w.1 (z 0) w.2)) +
              pF z * Real.log (pPrior w.2 (z (Fin.last n)) / qPrior (z (Fin.last n)))) mZ :=
          (hrecon_z w hw).add (hprior_z w hw)
        rw [variationalELBO_def, ← integral_neg, integral_congr_ae hae_z,
          integral_add hadd_z (integrable_finset_sum' Finset.univ fun k _ ↦ hpost_z w hw k),
          integral_add (hrecon_z w hw) (hprior_z w hw),
          integral_finset_sum' Finset.univ fun k _ ↦ hpost_z w hw k,
          densityRelEntropy_def, integral_markovFwdDensity_mul_last (pPrior w.2)
            (fun k ↦ pPost k w.1 w.2) (fun x ↦ Real.log (pPrior w.2 x / qPrior x))
            (hpPost_one w) (hprior_z w hw)]
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp_rw [densityRelEntropy_def]
        exact integral_markovFwdDensity_mul_step (pPrior w.2) (fun j ↦ pPost j w.1 w.2) k
          (fun x_t x' ↦ Real.log (pPost k w.1 w.2 x_t x' / qPost k w.1 x_t x'))
          (hpPost_one w) (hpost_z w hw k)
          (by simpa only [densityRelEntropy_def] using hpost_kl_z w hw k)
      rw [hinner, mul_add, mul_add, Finset.mul_sum]
  rw [negTrajectoryELBO_def, trajReconTerm_def, trajPriorMatchingTerm_def]
  simp_rw [trajPosteriorKLTerm_def]
  have hadd_w : Integrable (fun w : Y × X ↦
      p₀Y w * (∫ z : Fin (n + 1) → X, markovFwdDensity (pPrior w.2) (fun k ↦ pPost k w.1 w.2) z *
          (-Real.log (qRecon w.1 (z 0) w.2)) ∂mZ) +
        p₀Y w * densityRelEntropy mX (pPrior w.2) qPrior) (mY.prod mX) :=
    hrecon_w.add hprior_w
  rw [show (fun w ↦ p₀Y w * -variationalELBO mZ
        (markovRevDensity (fun x₁ ↦ qRecon w.1 x₁ w.2) qPrior (fun k ↦ qPost k w.1))
        (markovFwdDensity (pPrior w.2) (fun k ↦ pPost k w.1 w.2))) = _ from funext hfiber,
    integral_add hadd_w (integrable_finset_sum' Finset.univ fun k _ ↦ hpost_w k),
    integral_add hrecon_w hprior_w, integral_finset_sum' Finset.univ fun k _ ↦ hpost_w k]

/-- **End-to-end Eq. (4) conditional entropy upper bound by the three-term Markov ELBO**:
$h(\mathbf{X}_0 \mid \hat{\mathbf{Y}}) \le \mathrm{Reconstruction} + \mathrm{PriorMatching} +
\sum_{k : \mathrm{Fin}\;n} \mathrm{PosteriorKL}(k)$. -/
theorem condDensityDiffEntropy_le_three_term_trajectoryELBO {mY : Measure Y} {mX : Measure X}
    [SigmaFinite mY] [SigmaFinite mX] {n : ℕ} {p₀Y : Y × X → ℝ} {pPrior : X → X → ℝ}
    {pPost : Fin n → Y → X → X → X → ℝ} {qRecon : Y → X → X → ℝ} {qPrior : X → ℝ}
    {qPost : Fin n → Y → X → X → ℝ}
    (hp₀_nonneg : ∀ w, 0 ≤ p₀Y w) (hp₀_one : ∫ w, p₀Y w ∂(mY.prod mX) = 1)
    (hp₀_log : Integrable (fun w ↦ p₀Y w * Real.log (p₀Y w)) (mY.prod mX))
    (hp1_log : Integrable (fun y ↦ marginalFstDensity mX p₀Y y *
      Real.log (marginalFstDensity mX p₀Y y)) mY)
    (hpPrior_nn : ∀ x₀ x, 0 ≤ pPrior x₀ x) (hpPrior_one : ∀ x₀, ∫ x, pPrior x₀ x ∂mX = 1)
    (hpPost_nn : ∀ (w : Y × X) k x x', 0 ≤ pPost k w.1 w.2 x x')
    (hpPost_one : ∀ (w : Y × X) k x, ∫ x', pPost k w.1 w.2 x x' ∂mX = 1)
    (hpFwd_int : ∀ w, p₀Y w ≠ 0 → Integrable (markovFwdDensity (pPrior w.2)
      (fun k ↦ pPost k w.1 w.2)) (Measure.pi fun _ : Fin (n + 1) ↦ mX))
    (hqRecon_nn : ∀ y x₁ x₀, 0 ≤ qRecon y x₁ x₀) (hqPrior_nn : ∀ x, 0 ≤ qPrior x)
    (hqPost_nn : ∀ k y x x', 0 ≤ qPost k y x x')
    (hq_marg_one : ∀ y, ∫ x₀, trajMarginalDensity (Measure.pi fun _ : Fin (n + 1) ↦ mX)
      (fun y x₀ ↦ markovRevDensity (fun x₁ ↦ qRecon y x₁ x₀) qPrior (fun k ↦ qPost k y)) y x₀
      ∂mX = 1)
    (hq_int : ∀ w, p₀Y w ≠ 0 → Integrable (markovRevDensity (fun x₁ ↦ qRecon w.1 x₁ w.2) qPrior
      (fun k ↦ qPost k w.1)) (Measure.pi fun _ : Fin (n + 1) ↦ mX))
    (hq_marg_pos : ∀ w, p₀Y w ≠ 0 → 0 < trajMarginalDensity (Measure.pi fun _ : Fin (n + 1) ↦ mX)
      (fun y x₀ ↦ markovRevDensity (fun x₁ ↦ qRecon y x₁ x₀) qPrior (fun k ↦ qPost k y)) w.1 w.2)
    (hqR_ne : ∀ w, p₀Y w ≠ 0 → ∀ᵐ z ∂(Measure.pi fun _ : Fin (n + 1) ↦ mX),
      markovFwdDensity (pPrior w.2) (fun k ↦ pPost k w.1 w.2) z ≠ 0 → qRecon w.1 (z 0) w.2 ≠ 0)
    (hqP_ne : ∀ w, p₀Y w ≠ 0 → ∀ᵐ z ∂(Measure.pi fun _ : Fin (n + 1) ↦ mX),
      markovFwdDensity (pPrior w.2) (fun k ↦ pPost k w.1 w.2) z ≠ 0 → qPrior (z (Fin.last n)) ≠ 0)
    (hqK_ne : ∀ w, p₀Y w ≠ 0 → ∀ k : Fin n, ∀ᵐ z ∂(Measure.pi fun _ : Fin (n + 1) ↦ mX),
      markovFwdDensity (pPrior w.2) (fun j ↦ pPost j w.1 w.2) z ≠ 0 →
        qPost k w.1 (z k.succ) (z k.castSucc) ≠ 0)
    (hp_log_p : ∀ w, p₀Y w ≠ 0 → Integrable (fun z : Fin (n + 1) → X ↦
      markovFwdDensity (pPrior w.2) (fun k ↦ pPost k w.1 w.2) z *
        Real.log (markovFwdDensity (pPrior w.2) (fun k ↦ pPost k w.1 w.2) z))
      (Measure.pi fun _ : Fin (n + 1) ↦ mX))
    (hp_log_q : ∀ w, p₀Y w ≠ 0 → Integrable (fun z : Fin (n + 1) → X ↦
      markovFwdDensity (pPrior w.2) (fun k ↦ pPost k w.1 w.2) z *
        Real.log (markovRevDensity (fun x₁ ↦ qRecon w.1 x₁ w.2) qPrior (fun k ↦ qPost k w.1) z))
      (Measure.pi fun _ : Fin (n + 1) ↦ mX))
    (hce_int : Integrable (fun w ↦ p₀Y w * Real.log (trajMarginalDensity
      (Measure.pi fun _ : Fin (n + 1) ↦ mX)
      (fun y x₀ ↦ markovRevDensity (fun x₁ ↦ qRecon y x₁ x₀) qPrior (fun k ↦ qPost k y)) w.1 w.2))
      (mY.prod mX))
    (helbo_int : Integrable (fun w ↦ p₀Y w * (-variationalELBO (Measure.pi fun _ : Fin (n + 1) ↦ mX)
      (markovRevDensity (fun x₁ ↦ qRecon w.1 x₁ w.2) qPrior (fun k ↦ qPost k w.1))
      (markovFwdDensity (pPrior w.2) (fun k ↦ pPost k w.1 w.2)))) (mY.prod mX))
    (hrecon_z : ∀ w, p₀Y w ≠ 0 → Integrable (fun z : Fin (n + 1) → X ↦
      markovFwdDensity (pPrior w.2) (fun k ↦ pPost k w.1 w.2) z *
        (-Real.log (qRecon w.1 (z 0) w.2))) (Measure.pi fun _ : Fin (n + 1) ↦ mX))
    (hprior_z : ∀ w, p₀Y w ≠ 0 → Integrable (fun z : Fin (n + 1) → X ↦
      markovFwdDensity (pPrior w.2) (fun k ↦ pPost k w.1 w.2) z *
        Real.log (pPrior w.2 (z (Fin.last n)) / qPrior (z (Fin.last n))))
      (Measure.pi fun _ : Fin (n + 1) ↦ mX))
    (hpost_z : ∀ w, p₀Y w ≠ 0 → ∀ k : Fin n, Integrable (fun z : Fin (n + 1) → X ↦
      markovFwdDensity (pPrior w.2) (fun j ↦ pPost j w.1 w.2) z *
        Real.log (pPost k w.1 w.2 (z k.succ) (z k.castSucc) /
          qPost k w.1 (z k.succ) (z k.castSucc))) (Measure.pi fun _ : Fin (n + 1) ↦ mX))
    (hpost_kl_z : ∀ w, p₀Y w ≠ 0 → ∀ k : Fin n, Integrable (fun z : Fin (n + 1) → X ↦
      markovFwdDensity (pPrior w.2) (fun j ↦ pPost j w.1 w.2) z *
        densityRelEntropy mX (pPost k w.1 w.2 (z k.succ)) (qPost k w.1 (z k.succ)))
      (Measure.pi fun _ : Fin (n + 1) ↦ mX))
    (hrecon_w : Integrable (fun w ↦ p₀Y w * ∫ z : Fin (n + 1) → X,
      markovFwdDensity (pPrior w.2) (fun k ↦ pPost k w.1 w.2) z *
        (-Real.log (qRecon w.1 (z 0) w.2)) ∂(Measure.pi fun _ : Fin (n + 1) ↦ mX)) (mY.prod mX))
    (hprior_w : Integrable (fun w ↦ p₀Y w * densityRelEntropy mX (pPrior w.2) qPrior) (mY.prod mX))
    (hpost_w : ∀ k : Fin n, Integrable (fun w ↦ p₀Y w * ∫ z : Fin (n + 1) → X,
      markovFwdDensity (pPrior w.2) (fun j ↦ pPost j w.1 w.2) z *
        densityRelEntropy mX (pPost k w.1 w.2 (z k.succ)) (qPost k w.1 (z k.succ))
      ∂(Measure.pi fun _ : Fin (n + 1) ↦ mX)) (mY.prod mX)) :
    condDensityDiffEntropy mY mX p₀Y ≤
      trajReconTerm mY mX p₀Y pPrior pPost qRecon +
        trajPriorMatchingTerm mY mX p₀Y pPrior qPrior +
        ∑ k : Fin n, trajPosteriorKLTerm mY mX p₀Y pPrior pPost qPost k := by
  rw [← negTrajectoryELBO_eq_three_term_decomposition hpPost_one hqR_ne hqP_ne hqK_ne
    hrecon_z hprior_z hpost_z hpost_kl_z hrecon_w hprior_w hpost_w]
  refine condDensityDiffEntropy_le_negTrajectoryELBO hp₀_nonneg hp₀_one hp₀_log hp1_log
    (fun w z ↦ mul_nonneg (mul_nonneg (hqRecon_nn w.1 _ w.2) (hqPrior_nn _))
      (Finset.prod_nonneg fun k _ ↦ hqPost_nn k w.1 _ _))
    hq_marg_one hq_int hq_marg_pos
    (fun w z ↦ mul_nonneg (hpPrior_nn w.2 _) (Finset.prod_nonneg fun k _ ↦ hpPost_nn w k _ _))
    (fun w hw ↦ integral_markovFwdDensity_eq_one (pPrior w.2) (fun k ↦ pPost k w.1 w.2)
      (hpPrior_one w.2) (hpPost_one w) (hpFwd_int w hw))
    (fun w hw ↦ by
      filter_upwards [hqR_ne w hw, hqP_ne w hw, ae_all_iff.mpr (hqK_ne w hw)] with z hR hP hK hfz
      rw [markovRevDensity_def]
      exact mul_ne_zero (mul_ne_zero (hR hfz) (hP hfz))
        (Finset.prod_ne_zero_iff.mpr fun k _ ↦ hK k hfz))
    hp_log_p hp_log_q hce_int helbo_int

/-- **Measure-level KL identification for `trajPriorMatchingTerm`**: under normalization and
absolute continuity, `trajPriorMatchingTerm` equals the expected `(klDiv ...).toReal`. -/
theorem trajPriorMatchingTerm_eq_expected_klDiv {mY : Measure Y} {mX : Measure X} [SigmaFinite mX]
    {p₀Y : Y × X → ℝ} {pPrior : X → X → ℝ} {qPrior : X → ℝ}
    (hpP_nn : ∀ x₀ x, 0 ≤ pPrior x₀ x) (hpP_one : ∀ x₀, ∫ x, pPrior x₀ x ∂mX = 1)
    (hqP_nn : ∀ x, 0 ≤ qPrior x) (hqP_one : ∫ x, qPrior x ∂mX = 1)
    (hac : ∀ w, p₀Y w ≠ 0 → ∀ᵐ x ∂mX, pPrior w.2 x ≠ 0 → qPrior x ≠ 0)
    (hp_log_p : ∀ w, p₀Y w ≠ 0 → Integrable (fun x ↦ pPrior w.2 x * Real.log (pPrior w.2 x)) mX)
    (hp_log_q : ∀ w, p₀Y w ≠ 0 → Integrable (fun x ↦ pPrior w.2 x * Real.log (qPrior x)) mX) :
    trajPriorMatchingTerm mY mX p₀Y pPrior qPrior =
      ∫ w, p₀Y w * (klDiv (mX.withDensity fun x ↦ ENNReal.ofReal (pPrior w.2 x))
        (mX.withDensity fun x ↦ ENNReal.ofReal (qPrior x))).toReal ∂(mY.prod mX) := by
  rw [trajPriorMatchingTerm_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
  dsimp only
  by_cases hw : p₀Y w = 0
  · simp [hw]
  · rw [densityRelEntropy_eq_toReal_klDiv_of_ac (hpP_nn w.2) (hpP_one w.2) hqP_nn hqP_one
      (hac w hw) (hp_log_p w hw) (hp_log_q w hw)]

/-- **Measure-level KL identification for `trajPosteriorKLTerm`**: under transition-kernel
normalization and absolute continuity, `trajPosteriorKLTerm` equals expected
`(klDiv ...).toReal`. -/
theorem trajPosteriorKLTerm_eq_expected_klDiv {mY : Measure Y} {mX : Measure X} [SigmaFinite mX]
    {n : ℕ} {p₀Y : Y × X → ℝ} {pPrior : X → X → ℝ} {pPost : Fin n → Y → X → X → X → ℝ}
    {qPost : Fin n → Y → X → X → ℝ} (k : Fin n)
    (hpK_nn : ∀ y x₀ x_t x', 0 ≤ pPost k y x₀ x_t x')
    (hpK_one : ∀ y x₀ x_t, ∫ x', pPost k y x₀ x_t x' ∂mX = 1)
    (hqK_nn : ∀ y x_t x', 0 ≤ qPost k y x_t x')
    (hqK_one : ∀ y x_t, ∫ x', qPost k y x_t x' ∂mX = 1)
    (hac : ∀ y x₀ x_t, ∀ᵐ x' ∂mX, pPost k y x₀ x_t x' ≠ 0 → qPost k y x_t x' ≠ 0)
    (hp_log_p : ∀ y x₀ x_t,
      Integrable (fun x' ↦ pPost k y x₀ x_t x' * Real.log (pPost k y x₀ x_t x')) mX)
    (hp_log_q : ∀ y x₀ x_t,
      Integrable (fun x' ↦ pPost k y x₀ x_t x' * Real.log (qPost k y x_t x')) mX) :
    trajPosteriorKLTerm mY mX p₀Y pPrior pPost qPost k =
      ∫ w, p₀Y w * (∫ z : Fin (n + 1) → X,
        markovFwdDensity (pPrior w.2) (fun j ↦ pPost j w.1 w.2) z *
          (klDiv (mX.withDensity fun x' ↦ ENNReal.ofReal (pPost k w.1 w.2 (z k.succ) x'))
            (mX.withDensity fun x' ↦ ENNReal.ofReal (qPost k w.1 (z k.succ) x'))).toReal
        ∂(Measure.pi fun _ : Fin (n + 1) ↦ mX)) ∂(mY.prod mX) := by
  rw [trajPosteriorKLTerm_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
  dsimp only
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  dsimp only
  rw [densityRelEntropy_eq_toReal_klDiv_of_ac (hpK_nn w.1 w.2 (z k.succ))
    (hpK_one w.1 w.2 (z k.succ)) (hqK_nn w.1 (z k.succ)) (hqK_one w.1 (z k.succ))
    (hac w.1 w.2 (z k.succ)) (hp_log_p w.1 w.2 (z k.succ)) (hp_log_q w.1 w.2 (z k.succ))]

/-- **Vanishing of the Prior Matching Term under independent terminal noise**: when the terminal
noise distribution $p(\mathbf{x}_T \mid \mathbf{x}_0) = p(\mathbf{x}_T)$ does not depend on
$\mathbf{x}_0$ (as in Proposition 1, where $\mathbf{x}_T \sim \mathcal{N}(0, \mathbf{I})$),
`trajPriorMatchingTerm` vanishes identically. -/
theorem trajPriorMatchingTerm_eq_zero_of_eq {mY : Measure Y} {mX : Measure X}
    {p₀Y : Y × X → ℝ} {qPrior : X → ℝ} :
    trajPriorMatchingTerm mY mX p₀Y (fun _ ↦ qPrior) qPrior = 0 := by
  rw [trajPriorMatchingTerm_def]
  simp

/-- **Simultaneous non-vacuity witness for the Eq. (4) three-term Markov trajectory ELBO bound**
on a finite Markov chain (`Y = X = Bool`, `mY = mX = Measure.count`, $n = 1$, $T = 2$): with
correlated non-product $p_0(y, x) = \frac{3}{8}$ if $y = x$ else $\frac{1}{8}$, uniform
$p_{\mathrm{prior}} = q_{\mathrm{prior}} = q_{\mathrm{recon}} = q_{\mathrm{post}} = \frac{1}{2}$,
and $p_{\mathrm{post}}(x_t, x') = \frac{3}{4}$ if $x' = x_t$ else $\frac{1}{4}$, all hypotheses of
`condDensityDiffEntropy_le_three_term_trajectoryELBO` hold with `trajPriorMatchingTerm = 0` and
strictly positive posterior KL sum. -/
theorem exists_three_term_trajectoryELBO_witness :
    ∃ (p₀Y : Bool × Bool → ℝ) (pPrior : Bool → Bool → ℝ)
      (pPost : Fin 1 → Bool → Bool → Bool → Bool → ℝ)
      (qRecon : Bool → Bool → Bool → ℝ) (qPrior : Bool → ℝ)
      (qPost : Fin 1 → Bool → Bool → Bool → ℝ),
      (∀ w, 0 ≤ p₀Y w) ∧ (∫ w, p₀Y w ∂((Measure.count : Measure Bool).prod Measure.count) = 1) ∧
      p₀Y (true, true) * p₀Y (false, false) ≠ p₀Y (true, false) * p₀Y (false, true) ∧
      (∀ x₀, ∫ x, pPrior x₀ x ∂Measure.count = 1) ∧
      (∀ (w : Bool × Bool) k x, ∫ x', pPost k w.1 w.2 x x' ∂Measure.count = 1) ∧
      (∀ y, ∫ x₀, trajMarginalDensity (Measure.pi fun _ : Fin 2 ↦ (Measure.count : Measure Bool))
        (fun y x₀ ↦ markovRevDensity (fun x₁ ↦ qRecon y x₁ x₀) qPrior (fun k ↦ qPost k y)) y x₀
        ∂Measure.count = 1) ∧
      trajPriorMatchingTerm Measure.count Measure.count p₀Y pPrior qPrior = 0 ∧
      0 < ∑ k : Fin 1, trajPosteriorKLTerm Measure.count Measure.count p₀Y pPrior pPost qPost k ∧
      condDensityDiffEntropy Measure.count Measure.count p₀Y ≤
        trajReconTerm Measure.count Measure.count p₀Y pPrior pPost qRecon +
        trajPriorMatchingTerm Measure.count Measure.count p₀Y pPrior qPrior +
        ∑ k : Fin 1, trajPosteriorKLTerm Measure.count Measure.count p₀Y pPrior pPost qPost k := by
  let m : Measure Bool := Measure.count
  let mZ : Measure (Fin 2 → Bool) := Measure.pi fun _ : Fin 2 ↦ m
  let p₀Y : Bool × Bool → ℝ := fun w ↦ if w.1 = w.2 then 3 / 8 else 1 / 8
  let pPrior : Bool → Bool → ℝ := fun _ _ ↦ 1 / 2
  let pPost : Fin 1 → Bool → Bool → Bool → Bool → ℝ :=
    fun _ _ _ x_t x' ↦ if x' = x_t then 3 / 4 else 1 / 4
  let qRecon : Bool → Bool → Bool → ℝ := fun _ _ _ ↦ 1 / 2
  let qPrior : Bool → ℝ := fun _ ↦ 1 / 2
  let qPost : Fin 1 → Bool → Bool → Bool → ℝ := fun _ _ _ _ ↦ 1 / 2
  have hp₀_nn : ∀ w, 0 ≤ p₀Y w := fun w ↦ by dsimp [p₀Y]; split_ifs <;> norm_num
  have hp₀_one : ∫ w, p₀Y w ∂(m.prod m) = 1 := by
    rw [integral_prod _ Integrable.of_finite]; simp [m, p₀Y, integral_count]; norm_num
  have hpPrior_one : ∀ x₀, ∫ x, pPrior x₀ x ∂m = 1 := fun _ ↦ by rw [integral_count]; simp [pPrior]
  have hpPost_one : ∀ (w : Bool × Bool) k x, ∫ x', pPost k w.1 w.2 x x' ∂m = 1 := fun _ _ x ↦ by
    rw [integral_count]; cases x <;> simp [pPost] <;> norm_num
  have hq_marg_eq : ∀ y x₀, trajMarginalDensity mZ
      (fun y x₀ ↦ markovRevDensity (fun x₁ ↦ qRecon y x₁ x₀) qPrior (fun k ↦ qPost k y)) y x₀ =
      1 / 2 := fun _ _ ↦ by
    rw [trajMarginalDensity_def]
    simp only [markovRevDensity_def, qRecon, qPrior, qPost, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, pow_one, integral_const, Measure.real, mZ, Measure.pi_univ,
      (by rw [Measure.count_univ]; simp : m Set.univ = 2), smul_eq_mul]; norm_num
  have hq_marg_one : ∀ y, ∫ x₀, trajMarginalDensity mZ
      (fun y x₀ ↦ markovRevDensity (fun x₁ ↦ qRecon y x₁ x₀) qPrior (fun k ↦ qPost k y)) y x₀
      ∂m = 1 := fun y ↦ by simp_rw [hq_marg_eq]; rw [integral_count]; simp
  have hkl_val : ∀ (w : Bool × Bool) x_t,
      densityRelEntropy m (pPost 0 w.1 w.2 x_t) (qPost 0 w.1 x_t) =
        (1 / 4) * Real.log (27 / 16) := fun _ x_t ↦ by
    have hlog : (3 : ℝ) * Real.log (3 / 2) + Real.log (1 / 2) = Real.log (27 / 16) := by
      rw [show (3 : ℝ) * Real.log (3 / 2) = Real.log ((3 / 2 : ℝ) ^ 3) by
          rw [Real.log_pow]; norm_num, ← Real.log_mul (by positivity) (by positivity)]; norm_num
    rw [densityRelEntropy_def, integral_count]
    cases x_t <;> simp only [Fintype.sum_bool, pPost, qPost, Bool.false_eq_true, ↓reduceIte,
      Bool.true_eq_false] <;> norm_num <;> linarith
  have hpost_pos : 0 < ∑ k : Fin 1, trajPosteriorKLTerm m m p₀Y pPrior pPost qPost k := by
    rw [Fin.sum_univ_one, trajPosteriorKLTerm_def]
    simp_rw [hkl_val, integral_mul_const]
    have h1 : ∀ w : Bool × Bool,
        ∫ z : Fin (1 + 1) → Bool, markovFwdDensity (pPrior w.2) (fun j ↦ pPost j w.1 w.2) z
          ∂(Measure.pi fun _ : Fin (1 + 1) ↦ m) = 1 := fun w ↦
      integral_markovFwdDensity_eq_one _ _ (hpPrior_one w.2) (hpPost_one w) Integrable.of_finite
    simp_rw [h1, one_mul, integral_mul_const, hp₀_one, one_mul]
    exact mul_pos (by norm_num) (Real.log_pos (by norm_num))
  have hfi := @Integrable.of_finite
  have hne : (1 / 2 : ℝ) ≠ 0 := by norm_num
  exact ⟨p₀Y, pPrior, pPost, qRecon, qPrior, qPost,
    hp₀_nn, hp₀_one, by simp [p₀Y]; norm_num, hpPrior_one, hpPost_one, hq_marg_one,
    trajPriorMatchingTerm_eq_zero_of_eq, hpost_pos,
    condDensityDiffEntropy_le_three_term_trajectoryELBO (mY := m) (mX := m)
      hp₀_nn hp₀_one hfi hfi (fun _ _ ↦ by norm_num) hpPrior_one
      (fun _ _ _ _ ↦ by dsimp [pPost]; split_ifs <;> norm_num) hpPost_one (fun _ _ ↦ hfi)
      (fun _ _ _ ↦ by norm_num) (fun _ ↦ by norm_num) (fun _ _ _ _ ↦ by norm_num) hq_marg_one
      (fun _ _ ↦ hfi) (fun _ _ ↦ by rw [hq_marg_eq]; norm_num)
      (fun _ _ ↦ .of_forall fun _ _ ↦ hne) (fun _ _ ↦ .of_forall fun _ _ ↦ hne)
      (fun _ _ _ ↦ .of_forall fun _ _ ↦ hne) (fun _ _ ↦ hfi) (fun _ _ ↦ hfi) hfi hfi
      (fun _ _ ↦ hfi) (fun _ _ ↦ hfi) (fun _ _ _ ↦ hfi) (fun _ _ _ ↦ hfi) hfi hfi (fun _ ↦ hfi)⟩

end TrajectoryELBO

end Papers.arxiv_2601_12808

end
