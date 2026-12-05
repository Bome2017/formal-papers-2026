module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Songyan Luo, Yunxin Zhang, "Minkowski-Type
   Wasserstein Metrics and Barycenters for Location-Scale Mixtures with Application to Domain
   Adaptation", arXiv:2606.26482v1, https://arxiv.org/abs/2606.26482. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_26482.GaussianClosedForms

import PaperLib.MeasureTheory.OptimalTransport.MixtureWasserstein.GaussianIdentifiability
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Gaussian Mixture Transport Comparison Bounds

This module formalizes Lemma 5.9, Remark 5.10, and the Jensen-direction counterexample to the
literal $p > 1$ bound in Remark 5.10 from Section 5.2 of Luo and Zhang (*Minkowski-Type
Wasserstein Metrics and Barycenters for Location-Scale Mixtures with Application to Domain
Adaptation*, `arXiv:2606.26482v1`), all proved under standard Lean axioms inside
`namespace Papers.«arxiv-2606.26482»`.

## Main declarations

- **Lemma 5.9 (Comparison between $W_\varphi^{\boldsymbol{\lambda}, \boldsymbol{\eta}}$ and
  $MW_\varphi^{\boldsymbol{\lambda}, \boldsymbol{\eta}}$ on finite mixtures)**
  (`ex_article_my.tex`, lines 1134–1167):
  `Papers.«arxiv-2606.26482».weightedPhiWasserstein_le_admissibleMixtureDist_le_add_two`.
- **Remark 5.10 (Explicit $\varphi_p$ and $\varphi_{2, x_0}$ Gaussian mixture bounds)**
  (`ex_article_my.tex`, lines 1169–1179):
  `Papers.«arxiv-2606.26482».phi_weightedPhiWasserstein_gaussian_dirac_eq`,
  `Papers.«arxiv-2606.26482».remark510_rpow_bound_corrected`,
  `Papers.«arxiv-2606.26482».remark510_piecewiseQuadLinear_bound`.
- **Erratum 3 (Counterexample to the literal $p > 1$ inequality in Remark 5.10)**
  (`ex_article_my.tex`, line 1174):
  `Papers.«arxiv-2606.26482».erratum_remark510_p_power_jensen`.

## Source correspondence

- `ex_article_my.tex` (`arXiv:2606.26482v1`), Section 5.2
  (Lemma 5.9 and Remark 5.10, lines 1134–1179).
-/

public section

namespace Papers.arxiv_2606_26482

open MeasureTheory ProbabilityTheory Real Set Filter Topology TauCeti
open scoped ENNReal NNReal BigOperators Matrix MatrixOrder Ring

/-! ### 1. Lemma 5.9: Comparing $W_\varphi^{\boldsymbol{\lambda}, \boldsymbol{\eta}}$ and
$MW_\varphi^{\boldsymbol{\lambda}, \boldsymbol{\eta}}$ -/

section Lemma59

private lemma phi_nonneg' {φ : ℝ → ℝ} (hφ : Real.IsMatkowskiMinkowski φ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ φ x := hφ.bijOn.mapsTo hx

private lemma exists_pos_of_isWeightVec {ι : Type*} [Fintype ι] {lam : ι → ℝ}
    (hlam : IsWeightVec lam) : ∃ i : ι, 0 < lam i := by
  by_contra h
  push Not at h
  have hle : ∑ i, lam i ≤ 0 := Finset.sum_nonpos fun i _ ↦ h i
  linarith [hlam.sum_eq_one]

private lemma hasFinitePhiMoment_sum_smul {X ι : Type*} [MeasurableSpace X] [PseudoMetricSpace X]
    [OpensMeasurableSpace X] [Fintype ι] {φ : ℝ → ℝ} (hφ : Real.IsMatkowskiMinkowski φ)
    {lam : ι → ℝ} (hlam : IsWeightVec lam) {μ : ι → Measure X}
    (hμ : ∀ j, HasFinitePhiMoment φ (μ j)) :
    HasFinitePhiMoment φ (∑ j, ENNReal.ofReal (lam j) • μ j) := by
  classical
  have hprob_each : ∀ j, IsProbabilityMeasure (μ j) :=
    fun j ↦ ((hasFinitePhiMoment_iff _ _).mp (hμ j)).1
  have hprob : IsProbabilityMeasure (∑ j, ENNReal.ofReal (lam j) • μ j) := by
    refine ⟨?_⟩
    simp only [sum_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ hlam.nonneg j, hlam.sum_eq_one,
      ENNReal.ofReal_one]
  rcases exists_pos_of_isWeightVec hlam with ⟨j₀, _⟩
  rcases ((hasFinitePhiMoment_iff _ _).mp (hμ j₀)).2 with ⟨y₀, _⟩
  rw [hasFinitePhiMoment_iff]
  refine ⟨hprob, y₀, ?_⟩
  rw [lintegral_finsetSum_measure]
  refine ENNReal.sum_lt_top.mpr fun j _ ↦ ?_
  rw [lintegral_smul_measure]
  have hfin : ∫⁻ x, Real.applyENNReal φ (edist x y₀) ∂(μ j) < ⊤ := by
    rcases ((hasFinitePhiMoment_iff _ _).mp (hμ j)).2 with ⟨yj, hyj⟩
    have htri : ∀ x : X,
        Real.applyENNReal φ (edist x y₀) ≤
          Real.applyENNReal φ (edist x yj + edist yj y₀) := fun x ↦
      Real.monotone_applyENNReal hφ.strictMonoOn (edist_triangle x yj y₀)
    have hinv_le : Real.invENNReal φ (∫⁻ x, Real.applyENNReal φ (edist x y₀) ∂(μ j)) ≤
        Real.invENNReal φ (∫⁻ x, Real.applyENNReal φ (edist x yj) ∂(μ j)) +
          Real.invENNReal φ (∫⁻ _x, Real.applyENNReal φ (edist yj y₀) ∂(μ j)) := by
      calc
        Real.invENNReal φ (∫⁻ x, Real.applyENNReal φ (edist x y₀) ∂(μ j))
          ≤ Real.invENNReal φ (∫⁻ x, Real.applyENNReal φ (edist x yj + edist yj y₀) ∂(μ j)) :=
            Real.monotone_invENNReal hφ.bijOn hφ.strictMonoOn (lintegral_mono htri)
        _ ≤ Real.invENNReal φ (∫⁻ x, Real.applyENNReal φ (edist x yj) ∂(μ j)) +
              Real.invENNReal φ (∫⁻ _x, Real.applyENNReal φ (edist yj y₀) ∂(μ j)) :=
            hφ.invENNReal_lintegral_add_le
              ((continuous_id.edist continuous_const).measurable.aemeasurable)
              aemeasurable_const
    have hconst_lt : ∫⁻ _x : X, Real.applyENNReal φ (edist yj y₀) ∂(μ j) < ⊤ := by
      rw [lintegral_const, measure_univ, mul_one, edist_dist,
        Real.applyENNReal_ofReal φ dist_nonneg]
      exact ENNReal.ofReal_lt_top
    have hlt_top : Real.invENNReal φ (∫⁻ x, Real.applyENNReal φ (edist x y₀) ∂(μ j)) < ⊤ :=
      lt_of_le_of_lt hinv_le (ENNReal.add_lt_top.mpr
        ⟨(invENNReal_lt_top_iff (φ := φ)).mpr hyj, (invENNReal_lt_top_iff (φ := φ)).mpr hconst_lt⟩)
    exact (invENNReal_lt_top_iff (φ := φ)).mp hlt_top
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin

private lemma phiTransportCost_dirac_right {X : Type*} [MeasurableSpace X] [PseudoMetricSpace X]
    [BorelSpace X] [SecondCountableTopology X] [MeasurableSingletonClass X] {φ : ℝ → ℝ}
    (hφ : Real.IsMatkowskiMinkowski φ) (μ : Measure X) [IsProbabilityMeasure μ] (m : X) :
    phiTransportCost φ μ (Measure.dirac m) =
      ∫⁻ x, Real.applyENNReal φ (edist x m) ∂μ := by
  have hmeas_app : Measurable (fun r : ℝ≥0∞ ↦ Real.applyENNReal φ r) :=
    (Real.monotone_applyENNReal hφ.strictMonoOn).measurable
  have hmeas_ed : Measurable (fun z : X × X ↦ Real.applyENNReal φ (edist z.1 z.2)) :=
    hmeas_app.comp continuous_edist.measurable
  have hmeas_m : Measurable (fun x : X ↦ Real.applyENNReal φ (edist x m)) :=
    hmeas_app.comp (continuous_id.edist continuous_const).measurable
  rw [phiTransportCost_def]
  apply le_antisymm
  · have hcoup : IsCoupling (μ.prod (Measure.dirac m)) μ (Measure.dirac m) :=
      ⟨by simp [Measure.fst_prod], by simp [Measure.snd_prod]⟩
    refine (iInf₂_le (μ.prod (Measure.dirac m)) hcoup).trans (le_of_eq ?_)
    rw [lintegral_prod _ hmeas_ed.aemeasurable]
    refine lintegral_congr fun x ↦ ?_
    exact lintegral_dirac m (fun y ↦ Real.applyENNReal φ (edist x y))
  · refine le_iInf₂ fun γ hγ ↦ ?_
    have hae : ∀ᵐ z : X × X ∂γ, z.2 = m := by
      have hnull : γ {z : X × X | z.2 ≠ m} = 0 := by
        have hset : {z : X × X | z.2 ≠ m} = Prod.snd ⁻¹' ({m}ᶜ : Set X) := rfl
        rw [hset, ← Measure.map_apply measurable_snd (measurableSet_singleton m).compl]
        change γ.snd ({m}ᶜ) = 0
        rw [hγ.2, Measure.dirac_apply' _ (measurableSet_singleton m).compl]
        simp
      exact ae_iff.mpr (by simpa [Classical.not_not] using hnull)
    have hcongr : ∫⁻ z, Real.applyENNReal φ (edist z.1 z.2) ∂γ =
        ∫⁻ z, Real.applyENNReal φ (edist z.1 m) ∂γ :=
      lintegral_congr_ae (hae.mono fun z hz ↦ by dsimp only; rw [hz])
    have hfst_eq : ∫⁻ z, Real.applyENNReal φ (edist z.1 m) ∂γ =
        ∫⁻ x, Real.applyENNReal φ (edist x m) ∂μ := by
      rw [← hγ.1]
      exact (lintegral_map hmeas_m measurable_fst).symm
    rw [hcongr, hfst_eq]

private lemma phiWassersteinDist_sum_le_dirac_sum {X J : Type*} [MeasurableSpace X]
    [PseudoMetricSpace X] [BorelSpace X] [SecondCountableTopology X] [MeasurableSingletonClass X]
    [Fintype J] {φ : ℝ → ℝ} (hφ : Real.IsMatkowskiMinkowski φ) {lam : J → ℝ}
    (hlam : IsWeightVec lam) {μ : J → Measure X} (hμ : ∀ j, HasFinitePhiMoment φ (μ j))
    (m : J → X) :
    phiWassersteinDist φ (∑ j, ENNReal.ofReal (lam j) • μ j)
        (∑ j, ENNReal.ofReal (lam j) • Measure.dirac (m j)) ≤
      Real.invNonneg φ (∑ j, lam j * φ (phiWassersteinDist φ (μ j) (Measure.dirac (m j)))) := by
  have hprob : ∀ j, IsProbabilityMeasure (μ j) :=
    fun j ↦ ((hasFinitePhiMoment_iff _ _).mp (hμ j)).1
  have hdir_fin : ∀ j, HasFinitePhiMoment φ (Measure.dirac (m j)) :=
    fun j ↦ hasFinitePhiMoment_dirac hφ (m j)
  let γ : Measure (X × X) := ∑ j, ENNReal.ofReal (lam j) • (μ j).prod (Measure.dirac (m j))
  have hγ : IsCoupling γ (∑ j, ENNReal.ofReal (lam j) • μ j)
      (∑ j, ENNReal.ofReal (lam j) • Measure.dirac (m j)) := by
    refine ⟨?_, ?_⟩
    · simp only [γ, fst_finset_sum, fst_smul, Measure.fst_prod]
    · simp only [γ, snd_finset_sum, snd_smul, Measure.snd_prod]
  have hcost_le :
      phiTransportCost φ (∑ j, ENNReal.ofReal (lam j) • μ j)
          (∑ j, ENNReal.ofReal (lam j) • Measure.dirac (m j)) ≤
        ENNReal.ofReal (∑ j, lam j * φ (phiWassersteinDist φ (μ j) (Measure.dirac (m j)))) := by
    rw [phiTransportCost_def]
    refine le_trans (iInf₂_le γ hγ) ?_
    simp only [γ, lintegral_finsetSum_measure, lintegral_smul_measure, smul_eq_mul]
    rw [ENNReal.ofReal_sum_of_nonneg fun j _ ↦
      mul_nonneg (hlam.nonneg j) (phi_nonneg' hφ (phiWassersteinDist_nonneg φ _ _))]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hmeas_app : Measurable (fun r : ℝ≥0∞ ↦ Real.applyENNReal φ r) :=
      (Real.monotone_applyENNReal hφ.strictMonoOn).measurable
    have hmeas_ed : Measurable (fun z : X × X ↦ Real.applyENNReal φ (edist z.1 z.2)) :=
      hmeas_app.comp continuous_edist.measurable
    have hprod_eq :
        ∫⁻ z, Real.applyENNReal φ (edist z.1 z.2) ∂((μ j).prod (Measure.dirac (m j))) =
          phiTransportCost φ (μ j) (Measure.dirac (m j)) := by
      rw [phiTransportCost_dirac_right hφ (μ j) (m j), lintegral_prod _ hmeas_ed.aemeasurable]
      refine lintegral_congr fun x ↦ ?_
      exact lintegral_dirac (m j) (fun y ↦ Real.applyENNReal φ (edist x y))
    rw [hprod_eq, phiTransportCost_eq_applyENNReal_phiWassersteinDist hφ (hμ j) (hdir_fin j),
      ENNReal.ofReal_mul (hlam.nonneg j)]
  have hsum_nn :
      0 ≤ ∑ j, lam j * φ (phiWassersteinDist φ (μ j) (Measure.dirac (m j))) :=
    Finset.sum_nonneg fun j _ ↦
      mul_nonneg (hlam.nonneg j) (phi_nonneg' hφ (phiWassersteinDist_nonneg φ _ _))
  rw [phiWassersteinDist_def, phiWassersteinEDist_def]
  have hinv := Real.monotone_invENNReal hφ.bijOn hφ.strictMonoOn hcost_le
  rw [Real.invENNReal_ofReal φ hsum_nn] at hinv
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hinv).trans
    (by rw [ENNReal.toReal_ofReal (Real.invNonneg_nonneg hφ.bijOn _)])

private lemma phiWassersteinDist_dirac_mixture_eq_discreteMixtureDist {X J₀ J₁ : Type*}
    [MeasurableSpace X] [PseudoMetricSpace X] [BorelSpace X] [SecondCountableTopology X]
    [MeasurableSingletonClass X] [Fintype J₀] [Fintype J₁] {φ : ℝ → ℝ}
    (hφ : Real.IsMatkowskiMinkowski φ) {lam₀ : J₀ → ℝ} (hlam₀ : IsWeightVec lam₀)
    {lam₁ : J₁ → ℝ} (hlam₁ : IsWeightVec lam₁) (m₀ : J₀ → X) (m₁ : J₁ → X) :
    phiWassersteinDist φ (∑ j₀, ENNReal.ofReal (lam₀ j₀) • Measure.dirac (m₀ j₀))
        (∑ j₁, ENNReal.ofReal (lam₁ j₁) • Measure.dirac (m₁ j₁)) =
      discreteMixtureDist (fun x y : X ↦ dist x y) φ lam₀ m₀ lam₁ m₁ := by
  classical
  let ν₀ := ∑ j₀, ENNReal.ofReal (lam₀ j₀) • Measure.dirac (m₀ j₀)
  let ν₁ := ∑ j₁, ENNReal.ofReal (lam₁ j₁) • Measure.dirac (m₁ j₁)
  apply le_antisymm
  · rcases exists_isDiscreteCoupling_discreteMixtureDist_eq (fun x y : X ↦ dist x y) φ
      hlam₀ hlam₁ m₀ m₁ with ⟨w, hw, hweq⟩
    let γ : Measure (X × X) :=
      ∑ j₀, ∑ j₁, ENNReal.ofReal (w j₀ j₁) • Measure.dirac (m₀ j₀, m₁ j₁)
    have hγ : IsCoupling γ ν₀ ν₁ := by
      refine ⟨?_, ?_⟩
      · simp only [γ, ν₀, fst_finset_sum, fst_smul]
        refine Finset.sum_congr rfl fun j₀ _ ↦ ?_
        have hfst : ∀ j₁, (Measure.dirac (m₀ j₀, m₁ j₁)).fst = Measure.dirac (m₀ j₀) := fun j₁ ↦ by
          change (Measure.dirac (m₀ j₀, m₁ j₁)).map Prod.fst = Measure.dirac (m₀ j₀)
          exact Measure.map_dirac (m₀ j₀, m₁ j₁)
        simp_rw [hfst, ← Finset.sum_smul]
        rw [← ENNReal.ofReal_sum_of_nonneg fun j₁ _ ↦ hw.1 j₀ j₁, hw.2.1 j₀]
      · simp only [γ, ν₁, snd_finset_sum, snd_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
        have hsnd : ∀ j₀, (Measure.dirac (m₀ j₀, m₁ j₁)).snd = Measure.dirac (m₁ j₁) := fun j₀ ↦ by
          change (Measure.dirac (m₀ j₀, m₁ j₁)).map Prod.snd = Measure.dirac (m₁ j₁)
          exact Measure.map_dirac (m₀ j₀, m₁ j₁)
        simp_rw [hsnd, ← Finset.sum_smul]
        rw [← ENNReal.ofReal_sum_of_nonneg fun j₀ _ ↦ hw.1 j₀ j₁, hw.2.2 j₁]
    have hcost_le :
        phiTransportCost φ ν₀ ν₁ ≤
          ENNReal.ofReal (∑ j₀, ∑ j₁, w j₀ j₁ * φ (dist (m₀ j₀) (m₁ j₁))) := by
      rw [phiTransportCost_def]
      refine le_trans (iInf₂_le γ hγ) ?_
      have hmeas_ed : Measurable (fun z : X × X ↦ Real.applyENNReal φ (edist z.1 z.2)) :=
        (Real.monotone_applyENNReal hφ.strictMonoOn).measurable.comp continuous_edist.measurable
      dsimp only [γ]
      simp_rw [lintegral_finsetSum_measure, lintegral_smul_measure,
        lintegral_dirac' _ hmeas_ed, smul_eq_mul]
      rw [ENNReal.ofReal_sum_of_nonneg fun j₀ _ ↦ Finset.sum_nonneg fun j₁ _ ↦
        mul_nonneg (hw.1 j₀ j₁) (phi_nonneg' hφ dist_nonneg)]
      refine Finset.sum_le_sum fun j₀ _ ↦ ?_
      rw [ENNReal.ofReal_sum_of_nonneg fun j₁ _ ↦
        mul_nonneg (hw.1 j₀ j₁) (phi_nonneg' hφ dist_nonneg)]
      refine Finset.sum_le_sum fun j₁ _ ↦ ?_
      rw [edist_dist, Real.applyENNReal_ofReal φ dist_nonneg, ENNReal.ofReal_mul (hw.1 j₀ j₁)]
    have hsum_nn : 0 ≤ ∑ j₀, ∑ j₁, w j₀ j₁ * φ (dist (m₀ j₀) (m₁ j₁)) :=
      Finset.sum_nonneg fun j₀ _ ↦ Finset.sum_nonneg fun j₁ _ ↦
        mul_nonneg (hw.1 j₀ j₁) (phi_nonneg' hφ dist_nonneg)
    rw [phiWassersteinDist_def, phiWassersteinEDist_def, hweq.2]
    have hinv := Real.monotone_invENNReal hφ.bijOn hφ.strictMonoOn hcost_le
    rw [Real.invENNReal_ofReal φ hsum_nn] at hinv
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hinv).trans
      (by rw [ENNReal.toReal_ofReal (Real.invNonneg_nonneg hφ.bijOn _)])
  · -- Lower bound: decompose any coupling `γ` of `ν₀, ν₁` on `posAtoms lam₀ m₀ × posAtoms lam₁ m₁`
    let S₀ : Finset X := posAtoms lam₀ m₀
    let S₁ : Finset X := posAtoms lam₁ m₁
    have hS₀_meas : MeasurableSet (S₀ : Set X) := S₀.measurableSet
    have hS₁_meas : MeasurableSet (S₁ : Set X) := S₁.measurableSet
    have hν₀_compl : ν₀ (S₀ : Set X)ᶜ = 0 := by
      dsimp only [ν₀]
      simp only [sum_apply, smul_apply, smul_eq_mul]
      refine Finset.sum_eq_zero fun j₀ _ ↦ ?_
      by_cases hmem : m₀ j₀ ∈ S₀
      · rw [Measure.dirac_apply' _ hS₀_meas.compl]
        simp [hmem]
      · rw [lam_eq_zero_of_notMem_posAtoms hlam₀ hmem, ENNReal.ofReal_zero, zero_mul]
    have hν₁_compl : ν₁ (S₁ : Set X)ᶜ = 0 := by
      dsimp only [ν₁]
      simp only [sum_apply, smul_apply, smul_eq_mul]
      refine Finset.sum_eq_zero fun j₁ _ ↦ ?_
      by_cases hmem : m₁ j₁ ∈ S₁
      · rw [Measure.dirac_apply' _ hS₁_meas.compl]
        simp [hmem]
      · rw [lam_eq_zero_of_notMem_posAtoms hlam₁ hmem, ENNReal.ofReal_zero, zero_mul]
    have hν₀_sing : ∀ a ∈ S₀, ν₀ {a} = ENNReal.ofReal (mergedWeight lam₀ m₀ a) := fun a _ ↦ by
      dsimp only [ν₀]
      simp only [sum_apply, smul_apply, smul_eq_mul]
      rw [mergedWeight_apply, ENNReal.ofReal_sum_of_nonneg fun j₀ _ ↦ hlam₀.nonneg j₀,
        Finset.sum_filter]
      refine Finset.sum_congr rfl fun j₀ _ ↦ ?_
      simp only [Measure.dirac_apply' _ (measurableSet_singleton a), Set.indicator_apply,
        Set.mem_singleton_iff]
      split_ifs <;> simp
    have hν₁_sing : ∀ b ∈ S₁, ν₁ {b} = ENNReal.ofReal (mergedWeight lam₁ m₁ b) := fun b _ ↦ by
      dsimp only [ν₁]
      simp only [sum_apply, smul_apply, smul_eq_mul]
      rw [mergedWeight_apply, ENNReal.ofReal_sum_of_nonneg fun j₁ _ ↦ hlam₁.nonneg j₁,
        Finset.sum_filter]
      refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
      simp only [Measure.dirac_apply' _ (measurableSet_singleton b), Set.indicator_apply,
        Set.mem_singleton_iff]
      split_ifs <;> simp
    have hD_nn : 0 ≤ discreteMixtureDist (fun x y : X ↦ dist x y) φ lam₀ m₀ lam₁ m₁ := by
      rcases exists_isDiscreteCoupling_discreteMixtureDist_eq (fun x y : X ↦ dist x y) φ
        hlam₀ hlam₁ m₀ m₁ with ⟨w, _, hweq⟩
      rw [hweq.2]; exact Real.invNonneg_nonneg hφ.bijOn _
    have hcost_ge :
        ENNReal.ofReal (φ (discreteMixtureDist (fun x y : X ↦ dist x y) φ lam₀ m₀ lam₁ m₁)) ≤
          phiTransportCost φ ν₀ ν₁ := by
      rw [phiTransportCost_def]
      refine le_iInf₂ fun γ hγ ↦ ?_
      have hprob_ν₀ : IsProbabilityMeasure ν₀ :=
        ((hasFinitePhiMoment_iff _ _).mp (hasFinitePhiMoment_sum_smul hφ hlam₀
          fun j₀ ↦ hasFinitePhiMoment_dirac hφ (m₀ j₀))).1
      have hprob_γ : IsProbabilityMeasure γ := by
        refine ⟨?_⟩
        have h1 : γ Set.univ = γ.fst Set.univ := by
          change γ (Prod.fst ⁻¹' Set.univ) = γ.map Prod.fst Set.univ
          rw [Measure.map_apply measurable_fst MeasurableSet.univ]
        rw [h1, hγ.1, measure_univ]
      have hγ_fin : ∀ s : Set (X × X), γ s ≠ ⊤ := fun s ↦ measure_ne_top γ s
      have hγ_prod_compl : γ (((S₀ ×ˢ S₁ : Finset (X × X)) : Set (X × X))ᶜ) = 0 := by
        have hsub : (((S₀ ×ˢ S₁ : Finset (X × X)) : Set (X × X))ᶜ) ⊆
            (Prod.fst ⁻¹' (S₀ : Set X)ᶜ) ∪ (Prod.snd ⁻¹' (S₁ : Set X)ᶜ) := by
          intro p hp
          simp only [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_product, not_and_or,
            Set.mem_union, Set.mem_preimage] at hp ⊢
          exact hp
        have hle := (measure_mono (μ := γ) hsub).trans (measure_union_le _ _)
        have h1 : γ (Prod.fst ⁻¹' (S₀ : Set X)ᶜ) = 0 := by
          rw [← Measure.map_apply measurable_fst hS₀_meas.compl]
          change γ.fst (S₀ : Set X)ᶜ = 0; rw [hγ.1, hν₀_compl]
        have h2 : γ (Prod.snd ⁻¹' (S₁ : Set X)ᶜ) = 0 := by
          rw [← Measure.map_apply measurable_snd hS₁_meas.compl]
          change γ.snd (S₁ : Set X)ᶜ = 0; rw [hγ.2, hν₁_compl]
        rw [h1, h2, add_zero] at hle
        exact le_antisymm hle zero_le
      have hmarg0 : ∀ a ∈ S₀, ∑ b ∈ S₁, (γ {(a, b)}).toReal = mergedWeight lam₀ m₀ a :=
        fun a ha ↦ by
        have hsum_enn : ∑ b ∈ S₁, γ {(a, b)} = ENNReal.ofReal (mergedWeight lam₀ m₀ a) := by
          have hdisj : (S₁ : Set X).PairwiseDisjoint fun b ↦ ({(a, b)} : Set (X × X)) :=
            fun b₁ _ b₂ _ hne ↦ Set.disjoint_singleton.mpr fun h ↦ hne (Prod.mk.inj h).2
          rw [← measure_biUnion_finset hdisj fun b _ ↦ measurableSet_singleton (a, b)]
          have hset_eq : (⋃ b ∈ S₁, ({(a, b)} : Set (X × X))) =
              (Prod.fst ⁻¹' ({a} : Set X)) \ (Prod.snd ⁻¹' (S₁ : Set X)ᶜ) := by
            ext ⟨x, y⟩; simp [and_comm]
          rw [hset_eq]
          have hnull_sub : γ (Prod.snd ⁻¹' (S₁ : Set X)ᶜ) = 0 := by
            rw [← Measure.map_apply measurable_snd hS₁_meas.compl]
            change γ.snd (S₁ : Set X)ᶜ = 0; rw [hγ.2, hν₁_compl]
          rw [measure_sdiff_null hnull_sub,
            ← Measure.map_apply measurable_fst (measurableSet_singleton a)]
          change γ.fst {a} = _
          rw [hγ.1, hν₀_sing a ha]
        rw [← ENNReal.toReal_sum fun b _ ↦ hγ_fin {(a, b)}, hsum_enn,
          ENNReal.toReal_ofReal (mergedWeight_pos hlam₀ ha).le]
      have hmarg1 : ∀ b ∈ S₁, ∑ a ∈ S₀, (γ {(a, b)}).toReal = mergedWeight lam₁ m₁ b :=
        fun b hb ↦ by
        have hsum_enn : ∑ a ∈ S₀, γ {(a, b)} = ENNReal.ofReal (mergedWeight lam₁ m₁ b) := by
          have hdisj : (S₀ : Set X).PairwiseDisjoint fun a ↦ ({(a, b)} : Set (X × X)) :=
            fun a₁ _ a₂ _ hne ↦ Set.disjoint_singleton.mpr fun h ↦ hne (Prod.mk.inj h).1
          rw [← measure_biUnion_finset hdisj fun a _ ↦ measurableSet_singleton (a, b)]
          have hset_eq : (⋃ a ∈ S₀, ({(a, b)} : Set (X × X))) =
              (Prod.snd ⁻¹' ({b} : Set X)) \ (Prod.fst ⁻¹' (S₀ : Set X)ᶜ) := by
            ext ⟨x, y⟩; simp [and_comm]
          rw [hset_eq]
          have hnull_sub : γ (Prod.fst ⁻¹' (S₀ : Set X)ᶜ) = 0 := by
            rw [← Measure.map_apply measurable_fst hS₀_meas.compl]
            change γ.fst (S₀ : Set X)ᶜ = 0; rw [hγ.1, hν₀_compl]
          rw [measure_sdiff_null hnull_sub,
            ← Measure.map_apply measurable_snd (measurableSet_singleton b)]
          change γ.snd {b} = _
          rw [hγ.2, hν₁_sing b hb]
        rw [← ENNReal.toReal_sum fun a _ ↦ hγ_fin {(a, b)}, hsum_enn,
          ENNReal.toReal_ofReal (mergedWeight_pos hlam₁ hb).le]
      let w : J₀ → J₁ → ℝ := fun j₀ j₁ ↦
        if m₀ j₀ ∈ S₀ ∧ m₁ j₁ ∈ S₁ then
          (lam₀ j₀ / mergedWeight lam₀ m₀ (m₀ j₀)) *
            (lam₁ j₁ / mergedWeight lam₁ m₁ (m₁ j₁)) * (γ {(m₀ j₀, m₁ j₁)}).toReal
        else 0
      have hw : IsDiscreteCoupling lam₀ lam₁ w := by
        refine ⟨fun j₀ j₁ ↦ ?_, fun j₀ ↦ ?_, fun j₁ ↦ ?_⟩
        · dsimp only [w]
          split_ifs with h
          · exact mul_nonneg
              (mul_nonneg (div_nonneg (hlam₀.nonneg j₀) (mergedWeight_pos hlam₀ h.1).le)
                (div_nonneg (hlam₁.nonneg j₁) (mergedWeight_pos hlam₁ h.2).le))
              ENNReal.toReal_nonneg
          · exact le_rfl
        · by_cases h0 : m₀ j₀ ∈ S₀
          · have hsum_f := sum_posAtoms_fiber lam₁ m₁ (fun j₁ ↦ w j₀ j₁) (fun j₁ hj₁ ↦ by
              dsimp only [w]; exact ite_eq_right_iff.mpr fun h ↦ absurd h.2 hj₁)
            rw [← hsum_f]
            have hstep : ∀ b : S₁,
                ∑ j₁ ∈ Finset.univ.filter (fun j₁ ↦ m₁ j₁ = b.1), w j₀ j₁ =
                  (lam₀ j₀ / mergedWeight lam₀ m₀ (m₀ j₀)) * (γ {(m₀ j₀, b.1)}).toReal := fun b ↦ by
              have heq : ∀ j₁ ∈ Finset.univ.filter (fun j₁ ↦ m₁ j₁ = b.1),
                  w j₀ j₁ = (lam₁ j₁ / mergedWeight lam₁ m₁ b.1) *
                    ((lam₀ j₀ / mergedWeight lam₀ m₀ (m₀ j₀)) * (γ {(m₀ j₀, b.1)}).toReal) := by
                intro j₁ hj₁
                have hmb : m₁ j₁ = b.1 := (Finset.mem_filter.mp hj₁).2
                simp only [w, h0, hmb, b.2, and_self, ↓reduceIte]
                ring
              rw [Finset.sum_congr rfl heq, ← Finset.sum_mul,
                sum_div_mergedWeight_eq_one hlam₁ b.2, one_mul]
            simp_rw [hstep, ← Finset.mul_sum]
            rw [Finset.sum_coe_sort S₁ (fun b ↦ (γ {(m₀ j₀, b)}).toReal),
              hmarg0 (m₀ j₀) h0, div_mul_cancel₀ _ (mergedWeight_pos hlam₀ h0).ne']
          · rw [lam_eq_zero_of_notMem_posAtoms hlam₀ h0]
            exact Finset.sum_eq_zero fun j₁ _ ↦ by
              dsimp only [w]; exact ite_eq_right_iff.mpr fun h ↦ absurd h.1 h0
        · by_cases h1 : m₁ j₁ ∈ S₁
          · have hsum_f := sum_posAtoms_fiber lam₀ m₀ (fun j₀ ↦ w j₀ j₁) (fun j₀ hj₀ ↦ by
              dsimp only [w]; exact ite_eq_right_iff.mpr fun h ↦ absurd h.1 hj₀)
            rw [← hsum_f]
            have hstep : ∀ a : S₀,
                ∑ j₀ ∈ Finset.univ.filter (fun j₀ ↦ m₀ j₀ = a.1), w j₀ j₁ =
                  (lam₁ j₁ / mergedWeight lam₁ m₁ (m₁ j₁)) * (γ {(a.1, m₁ j₁)}).toReal := fun a ↦ by
              have heq : ∀ j₀ ∈ Finset.univ.filter (fun j₀ ↦ m₀ j₀ = a.1),
                  w j₀ j₁ = (lam₀ j₀ / mergedWeight lam₀ m₀ a.1) *
                    ((lam₁ j₁ / mergedWeight lam₁ m₁ (m₁ j₁)) * (γ {(a.1, m₁ j₁)}).toReal) := by
                intro j₀ hj₀
                have hma : m₀ j₀ = a.1 := (Finset.mem_filter.mp hj₀).2
                simp only [w, h1, hma, a.2, and_self, ↓reduceIte]
                ring
              rw [Finset.sum_congr rfl heq, ← Finset.sum_mul,
                sum_div_mergedWeight_eq_one hlam₀ a.2, one_mul]
            simp_rw [hstep, ← Finset.mul_sum]
            rw [Finset.sum_coe_sort S₀ (fun a ↦ (γ {(a, m₁ j₁)}).toReal),
              hmarg1 (m₁ j₁) h1, div_mul_cancel₀ _ (mergedWeight_pos hlam₁ h1).ne']
          · rw [lam_eq_zero_of_notMem_posAtoms hlam₁ h1]
            exact Finset.sum_eq_zero fun j₀ _ ↦ by
              dsimp only [w]; exact ite_eq_right_iff.mpr fun h ↦ absurd h.2 h1
      have hdisc_le := discreteMixtureDist_le_of_isDiscreteCoupling (W := fun x y : X ↦ dist x y)
        hφ (fun _ _ ↦ dist_nonneg) hlam₀ hlam₁ m₀ m₁ hw
      have hphi_le : φ (discreteMixtureDist (fun x y : X ↦ dist x y) φ lam₀ m₀ lam₁ m₁) ≤
          ∑ j₀, ∑ j₁, w j₀ j₁ * φ (dist (m₀ j₀) (m₁ j₁)) := by
        have hsum_nn : 0 ≤ ∑ j₀, ∑ j₁, w j₀ j₁ * φ (dist (m₀ j₀) (m₁ j₁)) :=
          Finset.sum_nonneg fun j₀ _ ↦ Finset.sum_nonneg fun j₁ _ ↦
            mul_nonneg (hw.1 j₀ j₁) (phi_nonneg' hφ dist_nonneg)
        have h1 := hφ.strictMonoOn.monotoneOn hD_nn (Real.invNonneg_nonneg hφ.bijOn _) hdisc_le
        rwa [Real.apply_invNonneg hφ.bijOn hsum_nn] at h1
      have hsum_eq : ∑ j₀, ∑ j₁, w j₀ j₁ * φ (dist (m₀ j₀) (m₁ j₁)) =
          ∑ a ∈ S₀, ∑ b ∈ S₁, (γ {(a, b)}).toReal * φ (dist a b) := by
        rw [← sum_posAtoms_fiber lam₀ m₀ (fun j₀ ↦ ∑ j₁, w j₀ j₁ * φ (dist (m₀ j₀) (m₁ j₁)))
          (fun j₀ hj₀ ↦ Finset.sum_eq_zero fun j₁ _ ↦ by
            dsimp only [w]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h.1 hj₀, zero_mul])]
        rw [← Finset.sum_coe_sort S₀]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        have hinner : ∀ j₀ ∈ Finset.univ.filter (fun j₀ ↦ m₀ j₀ = a.1),
            ∑ j₁, w j₀ j₁ * φ (dist (m₀ j₀) (m₁ j₁)) =
              (lam₀ j₀ / mergedWeight lam₀ m₀ a.1) *
                ∑ b ∈ S₁, (γ {(a.1, b)}).toReal * φ (dist a.1 b) := fun j₀ hj₀ ↦ by
          have hma : m₀ j₀ = a.1 := (Finset.mem_filter.mp hj₀).2
          rw [← sum_posAtoms_fiber lam₁ m₁ (fun j₁ ↦ w j₀ j₁ * φ (dist (m₀ j₀) (m₁ j₁)))
            (fun j₁ hj₁ ↦ by
              dsimp only [w]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h.2 hj₁, zero_mul]),
            ← Finset.sum_coe_sort S₁, Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          have hb_eq : ∀ j₁ ∈ Finset.univ.filter (fun j₁ ↦ m₁ j₁ = b.1),
              w j₀ j₁ * φ (dist (m₀ j₀) (m₁ j₁)) =
                (lam₁ j₁ / mergedWeight lam₁ m₁ b.1) *
                  ((lam₀ j₀ / mergedWeight lam₀ m₀ a.1) *
                    ((γ {(a.1, b.1)}).toReal * φ (dist a.1 b.1))) := fun j₁ hj₁ ↦ by
            have hmb : m₁ j₁ = b.1 := (Finset.mem_filter.mp hj₁).2
            simp only [w, hma, hmb, S₀, S₁, a.2, b.2, and_self, ↓reduceIte]
            ring
          rw [Finset.sum_congr rfl hb_eq, ← Finset.sum_mul,
            sum_div_mergedWeight_eq_one hlam₁ b.2, one_mul]
        rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul,
          sum_div_mergedWeight_eq_one hlam₀ a.2, one_mul]
      have hlint_eq :
          ENNReal.ofReal (∑ a ∈ S₀, ∑ b ∈ S₁, (γ {(a, b)}).toReal * φ (dist a b)) =
            ∫⁻ z, Real.applyENNReal φ (edist z.1 z.2) ∂γ := by
        rw [← MeasureTheory.lintegral_add_compl _ (S₀ ×ˢ S₁).measurableSet,
          setLIntegral_measure_zero _ _ hγ_prod_compl, add_zero]
        have hdisj : ((S₀ ×ˢ S₁ : Finset (X × X)) : Set (X × X)).PairwiseDisjoint
            fun p ↦ ({p} : Set (X × X)) :=
          fun p₁ _ p₂ _ hne ↦ Set.disjoint_singleton.mpr hne
        have hunion : ((S₀ ×ˢ S₁ : Finset (X × X)) : Set (X × X)) =
            ⋃ p ∈ S₀ ×ˢ S₁, ({p} : Set (X × X)) := by ext p; simp
        rw [hunion, lintegral_biUnion_finset hdisj (fun p _ ↦ measurableSet_singleton p)]
        rw [ENNReal.ofReal_sum_of_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦
          mul_nonneg ENNReal.toReal_nonneg (phi_nonneg' hφ dist_nonneg), Finset.sum_product]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [ENNReal.ofReal_sum_of_nonneg fun b _ ↦
          mul_nonneg ENNReal.toReal_nonneg (phi_nonneg' hφ dist_nonneg)]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [lintegral_singleton, edist_dist, Real.applyENNReal_ofReal φ dist_nonneg,
          ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hγ_fin {(a, b)}),
          mul_comm]
      exact (ENNReal.ofReal_le_ofReal hphi_le).trans (by rw [hsum_eq, hlint_eq])
    rw [phiWassersteinDist_def, phiWassersteinEDist_def]
    have hinv := Real.monotone_invENNReal hφ.bijOn hφ.strictMonoOn hcost_ge
    rw [Real.invENNReal_ofReal φ (phi_nonneg' hφ hD_nn),
      Real.invNonneg_apply_self hφ.bijOn hφ.strictMonoOn hD_nn] at hinv
    have hfin_cost : phiTransportCost φ ν₀ ν₁ < ⊤ := by
      have h0 := hasFinitePhiMoment_sum_smul hφ hlam₀ fun j₀ ↦ hasFinitePhiMoment_dirac hφ (m₀ j₀)
      have h1 := hasFinitePhiMoment_sum_smul hφ hlam₁ fun j₁ ↦ hasFinitePhiMoment_dirac hφ (m₁ j₁)
      rw [phiTransportCost_eq_applyENNReal_phiWassersteinDist hφ h0 h1]
      exact ENNReal.ofReal_lt_top
    have hinv_ne : Real.invENNReal φ (phiTransportCost φ ν₀ ν₁) ≠ ⊤ :=
      ((invENNReal_lt_top_iff (φ := φ)).mpr hfin_cost).ne
    have hto := ENNReal.toReal_mono hinv_ne hinv
    rwa [ENNReal.toReal_ofReal hD_nn] at hto

private lemma phiWassersteinDist_le_admissibleMixtureDist_le_add_two_generic
    {X J₀ J₁ : Type*} [MetricSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [Fintype J₀] [Fintype J₁] {φ : ℝ → ℝ} (hφ : Real.IsMatkowskiMinkowski φ)
    {A : Set (Measure X)} (hA : ∀ μ ∈ A, HasFinitePhiMoment φ μ)
    {lam₀ : J₀ → ℝ} (hlam₀ : IsWeightVec lam₀)
    {lam₁ : J₁ → ℝ} (hlam₁ : IsWeightVec lam₁)
    {μ₀ : J₀ → Measure X} (hμ₀ : ∀ j₀, μ₀ j₀ ∈ A)
    {μ₁ : J₁ → Measure X} (hμ₁ : ∀ j₁, μ₁ j₁ ∈ A)
    (m₀ : J₀ → X) (m₁ : J₁ → X) :
    let ν₀ := ∑ j₀, ENNReal.ofReal (lam₀ j₀) • μ₀ j₀
    let ν₁ := ∑ j₁, ENNReal.ofReal (lam₁ j₁) • μ₁ j₁
    let E₀ := Real.invNonneg φ
      (∑ j₀, lam₀ j₀ * φ (phiWassersteinDist φ (μ₀ j₀) (Measure.dirac (m₀ j₀))))
    let E₁ := Real.invNonneg φ
      (∑ j₁, lam₁ j₁ * φ (phiWassersteinDist φ (μ₁ j₁) (Measure.dirac (m₁ j₁))))
    phiWassersteinDist φ ν₀ ν₁ ≤ admissibleMixtureDist A φ ν₀ ν₁ ∧
      admissibleMixtureDist A φ ν₀ ν₁ ≤ phiWassersteinDist φ ν₀ ν₁ + 2 * (E₀ + E₁) := by
  classical
  intro ν₀ ν₁ E₀ E₁
  have hν₀_mem : ν₀ ∈ mixtureFamily A := by
    rw [mem_mixtureFamily_iff]
    let e₀ := Fintype.equivFin J₀
    have hcard : 0 < Fintype.card J₀ := by
      rcases exists_pos_of_isWeightVec hlam₀ with ⟨j₀, _⟩
      exact Fintype.card_pos_iff.mpr ⟨j₀⟩
    refine ⟨Fintype.card J₀, ⟨hcard.ne'⟩, fun k ↦ μ₀ (e₀.symm k), fun k ↦ lam₀ (e₀.symm k),
      fun k ↦ hμ₀ _, ⟨fun k ↦ hlam₀.nonneg _, ?_⟩, ?_⟩
    · change ∑ k, lam₀ (e₀.symm k) = 1
      rw [Equiv.sum_comp e₀.symm lam₀]
      exact hlam₀.sum_eq_one
    · exact (Equiv.sum_comp e₀.symm fun j ↦ ENNReal.ofReal (lam₀ j) • μ₀ j).symm
  have hν₁_mem : ν₁ ∈ mixtureFamily A := by
    rw [mem_mixtureFamily_iff]
    let e₁ := Fintype.equivFin J₁
    have hcard : 0 < Fintype.card J₁ := by
      rcases exists_pos_of_isWeightVec hlam₁ with ⟨j₁, _⟩
      exact Fintype.card_pos_iff.mpr ⟨j₁⟩
    refine ⟨Fintype.card J₁, ⟨hcard.ne'⟩, fun k ↦ μ₁ (e₁.symm k), fun k ↦ lam₁ (e₁.symm k),
      fun k ↦ hμ₁ _, ⟨fun k ↦ hlam₁.nonneg _, ?_⟩, ?_⟩
    · change ∑ k, lam₁ (e₁.symm k) = 1
      rw [Equiv.sum_comp e₁.symm lam₁]
      exact hlam₁.sum_eq_one
    · exact (Equiv.sum_comp e₁.symm fun j ↦ ENNReal.ofReal (lam₁ j) • μ₁ j).symm
  have hμ₀_fin : ∀ j₀, HasFinitePhiMoment φ (μ₀ j₀) := fun j₀ ↦ hA _ (hμ₀ j₀)
  have hμ₁_fin : ∀ j₁, HasFinitePhiMoment φ (μ₁ j₁) := fun j₁ ↦ hA _ (hμ₁ j₁)
  have hν₀_fin : HasFinitePhiMoment φ ν₀ := hasFinitePhiMoment_sum_smul hφ hlam₀ hμ₀_fin
  have hν₁_fin : HasFinitePhiMoment φ ν₁ := hasFinitePhiMoment_sum_smul hφ hlam₁ hμ₁_fin
  let nu0_dir := ∑ j₀, ENNReal.ofReal (lam₀ j₀) • Measure.dirac (m₀ j₀)
  let nu1_dir := ∑ j₁, ENNReal.ofReal (lam₁ j₁) • Measure.dirac (m₁ j₁)
  have hnu0_fin : HasFinitePhiMoment φ nu0_dir :=
    hasFinitePhiMoment_sum_smul hφ hlam₀ fun j₀ ↦ hasFinitePhiMoment_dirac hφ (m₀ j₀)
  have hnu1_fin : HasFinitePhiMoment φ nu1_dir :=
    hasFinitePhiMoment_sum_smul hφ hlam₁ fun j₁ ↦ hasFinitePhiMoment_dirac hφ (m₁ j₁)
  have hMW_fin : admissibleMixtureCost A φ ν₀ ν₁ < ⊤ :=
    admissibleMixtureCost_lt_top hφ hA ⟨ν₀, hν₀_mem⟩ ⟨ν₁, hν₁_mem⟩
  constructor
  · rw [phiWassersteinDist_def, phiWassersteinEDist_def, admissibleMixtureDist_def]
    have hcost_le : phiTransportCost φ ν₀ ν₁ ≤ admissibleMixtureCost A φ ν₀ ν₁ := by
      rw [phiTransportCost_def, admissibleMixtureCost_def]
      refine le_iInf₂ fun γ hγ ↦ iInf₂_le γ hγ.2
    exact ENNReal.toReal_mono ((invENNReal_lt_top_iff (φ := φ)).mpr hMW_fin).ne
      (Real.monotone_invENNReal hφ.bijOn hφ.strictMonoOn hcost_le)
  · have htri1 : phiWassersteinDist φ nu0_dir nu1_dir ≤
        phiWassersteinDist φ ν₀ ν₁ + phiWassersteinDist φ ν₀ nu0_dir +
          phiWassersteinDist φ ν₁ nu1_dir := by
      have h1 := phiWassersteinDist_triangle hφ hnu0_fin hν₀_fin hnu1_fin
      have h2 := phiWassersteinDist_triangle hφ hν₀_fin hν₁_fin hnu1_fin
      rw [phiWassersteinDist_comm φ nu0_dir ν₀] at h1
      linarith
    have hE₀_ge : phiWassersteinDist φ ν₀ nu0_dir ≤ E₀ :=
      phiWassersteinDist_sum_le_dirac_sum hφ hlam₀ hμ₀_fin m₀
    have hE₁_ge : phiWassersteinDist φ ν₁ nu1_dir ≤ E₁ :=
      phiWassersteinDist_sum_le_dirac_sum hφ hlam₁ hμ₁_fin m₁
    have hdir_eq : phiWassersteinDist φ nu0_dir nu1_dir =
        discreteMixtureDist (fun x y : X ↦ dist x y) φ lam₀ m₀ lam₁ m₁ :=
      phiWassersteinDist_dirac_mixture_eq_discreteMixtureDist hφ hlam₀ hlam₁ m₀ m₁
    rcases exists_isDiscreteCoupling_discreteMixtureDist_eq
      (fun x y : X ↦ dist x y) φ hlam₀ hlam₁ m₀ m₁ with ⟨w, hw, hweq⟩
    let μ₀A : J₀ → A := fun j₀ ↦ ⟨μ₀ j₀, hμ₀ j₀⟩
    let μ₁A : J₁ → A := fun j₁ ↦ ⟨μ₁ j₁, hμ₁ j₁⟩
    have hMW_le_disc : admissibleMixtureDist A φ ν₀ ν₁ ≤
        discreteMixtureDist (fun a b : A ↦ phiWassersteinDist φ a.1 b.1)
          φ lam₀ μ₀A lam₁ μ₁A :=
      admissibleMixtureDist_le_discreteMixtureDist hφ hA hlam₀ (μ₀ := μ₀A) rfl
        hlam₁ (μ₁ := μ₁A) rfl
    have hdisc_le_w :
        discreteMixtureDist (fun a b : A ↦ phiWassersteinDist φ a.1 b.1)
          φ lam₀ μ₀A lam₁ μ₁A ≤
        Real.invNonneg φ (∑ j₀, ∑ j₁, w j₀ j₁ * φ (phiWassersteinDist φ (μ₀ j₀) (μ₁ j₁))) :=
      discreteMixtureDist_le_of_isDiscreteCoupling hφ
        (fun _ _ ↦ phiWassersteinDist_nonneg φ _ _) hlam₀ hlam₁ μ₀A μ₁A hw
    let e₀ : J₀ → ℝ := fun j₀ ↦ phiWassersteinDist φ (μ₀ j₀) (Measure.dirac (m₀ j₀))
    let e₁ : J₁ → ℝ := fun j₁ ↦ phiWassersteinDist φ (μ₁ j₁) (Measure.dirac (m₁ j₁))
    have hcomp_tri : ∀ j₀ j₁,
        phiWassersteinDist φ (μ₀ j₀) (μ₁ j₁) ≤ dist (m₀ j₀) (m₁ j₁) + e₀ j₀ + e₁ j₁ := by
      intro j₀ j₁
      have h1 := phiWassersteinDist_triangle hφ (hμ₀_fin j₀)
        (hasFinitePhiMoment_dirac hφ (m₀ j₀)) (hμ₁_fin j₁)
      have h2 := phiWassersteinDist_triangle hφ (hasFinitePhiMoment_dirac hφ (m₀ j₀))
        (hasFinitePhiMoment_dirac hφ (m₁ j₁)) (hμ₁_fin j₁)
      rw [phiWassersteinDist_dirac hφ, phiWassersteinDist_comm φ (Measure.dirac (m₁ j₁)) (μ₁ j₁)]
        at h2
      linarith
    have hw_vec : IsWeightVec (fun p : J₀ × J₁ ↦ w p.1 p.2) := by
      refine ⟨fun p ↦ hw.1 p.1 p.2, ?_⟩
      rw [Fintype.sum_prod_type]
      simp_rw [hw.2.1]
      exact hlam₀.sum_eq_one
    have hsum_mono :
        ∑ j₀, ∑ j₁, w j₀ j₁ * φ (phiWassersteinDist φ (μ₀ j₀) (μ₁ j₁)) ≤
          ∑ j₀, ∑ j₁, w j₀ j₁ * φ (dist (m₀ j₀) (m₁ j₁) + e₀ j₀ + e₁ j₁) :=
      Finset.sum_le_sum fun j₀ _ ↦ Finset.sum_le_sum fun j₁ _ ↦
        mul_le_mul_of_nonneg_left
          (hφ.strictMonoOn.monotoneOn (phiWassersteinDist_nonneg φ _ _)
            (add_nonneg (add_nonneg dist_nonneg (phiWassersteinDist_nonneg φ _ _))
              (phiWassersteinDist_nonneg φ _ _))
            (hcomp_tri j₀ j₁))
          (hw.1 j₀ j₁)
    have hmink1 := generalizedMinkowski_sum_le hφ hw_vec
      (x := fun p : J₀ × J₁ ↦ dist (m₀ p.1) (m₁ p.2) + e₀ p.1)
      (y := fun p : J₀ × J₁ ↦ e₁ p.2)
      (fun p ↦ add_nonneg dist_nonneg (phiWassersteinDist_nonneg φ _ _))
      (fun p ↦ phiWassersteinDist_nonneg φ _ _)
    have hmink2 := generalizedMinkowski_sum_le hφ hw_vec
      (x := fun p : J₀ × J₁ ↦ dist (m₀ p.1) (m₁ p.2))
      (y := fun p : J₀ × J₁ ↦ e₀ p.1)
      (fun p ↦ dist_nonneg)
      (fun p ↦ phiWassersteinDist_nonneg φ _ _)
    have hsum_d :
        ∑ p : J₀ × J₁, w p.1 p.2 * φ (dist (m₀ p.1) (m₁ p.2)) =
          ∑ j₀, ∑ j₁, w j₀ j₁ * φ (dist (m₀ j₀) (m₁ j₁)) :=
      Fintype.sum_prod_type _
    have hsum_e₀ :
        ∑ p : J₀ × J₁, w p.1 p.2 * φ (e₀ p.1) = ∑ j₀, lam₀ j₀ * φ (e₀ j₀) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j₀ _ ↦ ?_
      dsimp only
      rw [← Finset.sum_mul, hw.2.1 j₀]
    have hsum_e₁ :
        ∑ p : J₀ × J₁, w p.1 p.2 * φ (e₁ p.2) = ∑ j₁, lam₁ j₁ * φ (e₁ j₁) := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
      dsimp only
      rw [← Finset.sum_mul, hw.2.2 j₁]
    have hinv_mono :
        Real.invNonneg φ (∑ j₀, ∑ j₁, w j₀ j₁ * φ (phiWassersteinDist φ (μ₀ j₀) (μ₁ j₁))) ≤
          Real.invNonneg φ
            (∑ p : J₀ × J₁, w p.1 p.2 * φ (dist (m₀ p.1) (m₁ p.2) + e₀ p.1 + e₁ p.2)) := by
      rw [Fintype.sum_prod_type]
      exact hφ.monotoneOn_invNonneg
        (Finset.sum_nonneg fun j₀ _ ↦ Finset.sum_nonneg fun j₁ _ ↦
          mul_nonneg (hw.1 j₀ j₁) (phi_nonneg' hφ (phiWassersteinDist_nonneg φ _ _)))
        (Finset.sum_nonneg fun j₀ _ ↦ Finset.sum_nonneg fun j₁ _ ↦
          mul_nonneg (hw.1 j₀ j₁) (phi_nonneg' hφ (add_nonneg
            (add_nonneg dist_nonneg (phiWassersteinDist_nonneg φ _ _))
            (phiWassersteinDist_nonneg φ _ _))))
        hsum_mono
    have hMW_le_dir : admissibleMixtureDist A φ ν₀ ν₁ ≤
        phiWassersteinDist φ nu0_dir nu1_dir + E₀ + E₁ := by
      have hbound :
          Real.invNonneg φ
              (∑ p : J₀ × J₁, w p.1 p.2 * φ (dist (m₀ p.1) (m₁ p.2) + e₀ p.1 + e₁ p.2)) ≤
            phiWassersteinDist φ nu0_dir nu1_dir + E₀ + E₁ := by
        calc
          Real.invNonneg φ
              (∑ p : J₀ × J₁, w p.1 p.2 * φ (dist (m₀ p.1) (m₁ p.2) + e₀ p.1 + e₁ p.2))
            ≤ Real.invNonneg φ (∑ p : J₀ × J₁, w p.1 p.2 * φ (dist (m₀ p.1) (m₁ p.2) + e₀ p.1)) +
                Real.invNonneg φ (∑ p : J₀ × J₁, w p.1 p.2 * φ (e₁ p.2)) := hmink1
          _ ≤ Real.invNonneg φ (∑ p : J₀ × J₁, w p.1 p.2 * φ (dist (m₀ p.1) (m₁ p.2))) +
                Real.invNonneg φ (∑ p : J₀ × J₁, w p.1 p.2 * φ (e₀ p.1)) +
                Real.invNonneg φ (∑ p : J₀ × J₁, w p.1 p.2 * φ (e₁ p.2)) := by linarith
          _ = phiWassersteinDist φ nu0_dir nu1_dir + E₀ + E₁ := by
              rw [hsum_d, hsum_e₀, hsum_e₁, hdir_eq, hweq.2]
      exact hMW_le_disc.trans (hdisc_le_w.trans (hinv_mono.trans hbound))
    linarith

/-- **Lemma 5.9 (Comparison between $W_\varphi^{\boldsymbol{\lambda}, \boldsymbol{\eta}}$ and
$MW_\varphi^{\boldsymbol{\lambda}, \boldsymbol{\eta}}$ on finite mixtures)**
(`ex_article_my.tex`, lines 1134–1167). For any family $\mathcal{A}$ of probability measures on
$\mathbb{R}^n$ with finite weighted $\varphi$-moments, any finite mixtures
$\nu_i = \sum_{j_i} \lambda_{i, j_i} \mu_{i, j_i}$ with atoms $\mu_{i, j_i} \in \mathcal{A}$
and reference centers $m_{i, j_i} \in \mathbb{R}^n$, letting
$E_i = \varphi^{-1}\!\bigl(\sum_{j_i} \lambda_{i, j_i}
  \varphi(W_\varphi^{\boldsymbol{\lambda}, \boldsymbol{\eta}}(\mu_{i, j_i},
    \delta_{m_{i, j_i}}))\bigr)$,
$$W_\varphi^{\boldsymbol{\lambda}, \boldsymbol{\eta}}(\nu_0, \nu_1)
  \le MW_{\mathcal{A}, \varphi}^{\boldsymbol{\lambda}, \boldsymbol{\eta}}(\nu_0, \nu_1)
  \le W_\varphi^{\boldsymbol{\lambda}, \boldsymbol{\eta}}(\nu_0, \nu_1) + 2(E_0 + E_1).$$ -/
theorem weightedPhiWasserstein_le_admissibleMixtureDist_le_add_two
    {ι J₀ J₁ : Type*} [Fintype ι] [Fintype J₀] [Fintype J₁]
    {φ : ℝ → ℝ} (hφ : Real.IsMatkowskiMinkowski φ)
    {lam eta : ι → ℝ} (hlam : IsPosWeightVec lam) (heta : ∀ i, 0 < eta i)
    {A : Set (Measure (EuclideanSpace ℝ ι))}
    (hA : ∀ μ ∈ A, @HasFinitePhiMoment (EuclideanSpace ℝ ι) _
      (weightedPhiMetricSpace hφ hlam heta).toPseudoEMetricSpace φ μ)
    {lam₀ : J₀ → ℝ} (hlam₀ : IsWeightVec lam₀)
    {lam₁ : J₁ → ℝ} (hlam₁ : IsWeightVec lam₁)
    {μ₀ : J₀ → Measure (EuclideanSpace ℝ ι)} (hμ₀ : ∀ j₀, μ₀ j₀ ∈ A)
    {μ₁ : J₁ → Measure (EuclideanSpace ℝ ι)} (hμ₁ : ∀ j₁, μ₁ j₁ ∈ A)
    (m₀ : J₀ → EuclideanSpace ℝ ι) (m₁ : J₁ → EuclideanSpace ℝ ι) :
    let ν₀ := ∑ j₀, ENNReal.ofReal (lam₀ j₀) • μ₀ j₀
    let ν₁ := ∑ j₁, ENNReal.ofReal (lam₁ j₁) • μ₁ j₁
    let E₀ := Real.invNonneg φ (∑ j₀, lam₀ j₀ *
      φ (weightedPhiWassersteinDist hφ hlam heta (μ₀ j₀) (Measure.dirac (m₀ j₀))))
    let E₁ := Real.invNonneg φ (∑ j₁, lam₁ j₁ *
      φ (weightedPhiWassersteinDist hφ hlam heta (μ₁ j₁) (Measure.dirac (m₁ j₁))))
    weightedPhiWassersteinDist hφ hlam heta ν₀ ν₁ ≤
        weightedPhiAdmissibleMixtureDist hφ hlam heta A ν₀ ν₁ ∧
      weightedPhiAdmissibleMixtureDist hφ hlam heta A ν₀ ν₁ ≤
        weightedPhiWassersteinDist hφ hlam heta ν₀ ν₁ + 2 * (E₀ + E₁) := by
  have h := @phiWassersteinDist_le_admissibleMixtureDist_le_add_two_generic
    (EuclideanSpace ℝ ι) J₀ J₁ (weightedPhiMetricSpace hφ hlam heta)
    (weightedPhiMetricSpace_polishSpace hφ hlam heta) inferInstance
    (weightedPhiMetricSpace_borelSpace hφ hlam heta) _ _ _ hφ A hA lam₀ hlam₀ lam₁ hlam₁
    μ₀ hμ₀ μ₁ hμ₁ m₀ m₁
  simpa only [weightedPhiWassersteinDist_def, weightedPhiAdmissibleMixtureDist_def] using h

end Lemma59

/-! ### 2. Remark 5.10: Explicit $\varphi_p$ and $\varphi_{2, x_0}$ Gaussian Mixture Bounds -/

section Remark510

/-- Exact $\varphi$-cost between a multivariate Gaussian $\mathcal{N}(m, \Sigma)$ and the Dirac
measure $\delta_m$ under $d_{\boldsymbol{\eta}}^{\boldsymbol{\lambda}}$ (valid for every
positive-definite $\Sigma$, diagonal or not). -/
theorem phi_weightedPhiWasserstein_gaussian_dirac_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {φ : ℝ → ℝ} (hφ : Real.IsMatkowskiMinkowski φ)
    {lam eta : ι → ℝ} (hlam : IsPosWeightVec lam) (heta : ∀ i, 0 < eta i)
    (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (hint : ∀ i, Integrable (fun z : ℝ ↦ φ (eta i * |z|))
      (gaussianReal 0 (S i i).toNNReal)) :
    φ (weightedPhiWassersteinDist hφ hlam heta (multivariateGaussian m S) (Measure.dirac m)) =
      ∑ i : ι, lam i * ∫ z : ℝ, φ (eta i * |z|) ∂gaussianReal 0 (S i i).toNNReal := by
  have hmap_eval : ∀ i : ι,
      (multivariateGaussian m S).map (fun x : EuclideanSpace ℝ ι ↦ x i - m i) =
        gaussianReal 0 (S i i).toNNReal := fun i ↦ by
    have hshift : (multivariateGaussian m S).map (fun x : EuclideanSpace ℝ ι ↦ x - m) =
        multivariateGaussian 0 S := by
      have haff := TauCeti.Probability.map_affine_multivariateGaussian
        m hS.posSemidef (1 : Matrix ι ι ℝ) (-m)
      have hfn : (fun x : EuclideanSpace ℝ ι ↦
          (Matrix.toEuclideanLin (1 : Matrix ι ι ℝ)) x + (-m)) =
          fun x ↦ x - m := by
        ext x j
        simp [sub_eq_add_neg]
      have h1 : (Matrix.toEuclideanLin (1 : Matrix ι ι ℝ)) m + (-m) = 0 := by
        ext j; simp
      rw [hfn, h1, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one] at haff
      exact haff
    have heval := ProbabilityTheory.measurePreserving_eval_multivariateGaussian
      (μ := (0 : EuclideanSpace ℝ ι)) hS.posSemidef (i := i)
    have hcomp : (fun x : EuclideanSpace ℝ ι ↦ x i - m i) =
        (fun y : EuclideanSpace ℝ ι ↦ y i) ∘ (fun x : EuclideanSpace ℝ ι ↦ x - m) := by
      ext x; simp
    rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), hshift]
    simpa only [PiLp.zero_apply] using heval.map_eq
  have hcoord_int : ∀ i : ι,
      Integrable (fun x : EuclideanSpace ℝ ι ↦ φ (eta i * |x i - m i|))
        (multivariateGaussian m S) := fun i ↦ by
    have hcont : Continuous (fun z : ℝ ↦ φ (eta i * |z|)) :=
      hφ.continuousOn_Ici.comp_continuous (continuous_const.mul continuous_abs)
        fun _ ↦ mul_nonneg (heta i).le (abs_nonneg _)
    have hm_c : Measurable (fun x : EuclideanSpace ℝ ι ↦ x i - m i) := by fun_prop
    exact (integrable_map_measure hcont.aestronglyMeasurable hm_c.aemeasurable).mp
      (by rw [hmap_eval i]; exact hint i)
  have hsum_int :
      Integrable (fun x : EuclideanSpace ℝ ι ↦ ∑ i, lam i * φ (eta i * |x i - m i|))
        (multivariateGaussian m S) :=
    integrable_finsetSum _ fun i _ ↦ (hcoord_int i).const_mul (lam i)
  have hsum_nn_x : ∀ x : EuclideanSpace ℝ ι,
      0 ≤ ∑ i, lam i * φ (eta i * |x i - m i|) := fun x ↦
    Finset.sum_nonneg fun i _ ↦
      mul_nonneg (hlam.pos i).le (phi_nonneg' hφ (mul_nonneg (heta i).le (abs_nonneg _)))
  have hcost :
      @phiTransportCost (EuclideanSpace ℝ ι) _
          (weightedPhiMetricSpace hφ hlam heta).toPseudoEMetricSpace φ
          (multivariateGaussian m S) (Measure.dirac m) =
        ENNReal.ofReal (∑ i : ι, lam i * ∫ z : ℝ, φ (eta i * |z|)
          ∂gaussianReal 0 (S i i).toNNReal) := by
    rw [@phiTransportCost_dirac_right (EuclideanSpace ℝ ι) _
      (weightedPhiMetricSpace hφ hlam heta).toPseudoMetricSpace
      (weightedPhiMetricSpace_borelSpace hφ hlam heta)
      (weightedPhiMetricSpace_secondCountableTopology hφ hlam heta)
      inferInstance φ hφ (multivariateGaussian m S) inferInstance m]
    have hpt : ∀ x : EuclideanSpace ℝ ι,
        Real.applyENNReal φ (@edist (EuclideanSpace ℝ ι)
          (weightedPhiMetricSpace hφ hlam heta).toPseudoEMetricSpace.toEDist x m) =
          ENNReal.ofReal (∑ i, lam i * φ (eta i * |x i - m i|)) := fun x ↦ by
      rw [@edist_dist (EuclideanSpace ℝ ι)
          (weightedPhiMetricSpace hφ hlam heta).toPseudoMetricSpace,
        weightedPhiMetricSpace_dist_eq, weightedPhiDist_apply,
        Real.applyENNReal_ofReal φ (Real.invNonneg_nonneg hφ.bijOn _),
        Real.apply_invNonneg hφ.bijOn (hsum_nn_x x)]
    simp_rw [hpt]
    rw [← ofReal_integral_eq_lintegral_ofReal hsum_int (Eventually.of_forall hsum_nn_x)]
    congr 1
    rw [integral_finsetSum _ fun i _ ↦ (hcoord_int i).const_mul (lam i)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_const_mul]
    congr 1
    have hcont : Continuous (fun z : ℝ ↦ φ (eta i * |z|)) :=
      hφ.continuousOn_Ici.comp_continuous (continuous_const.mul continuous_abs)
        fun _ ↦ mul_nonneg (heta i).le (abs_nonneg _)
    have hm_c : Measurable (fun x : EuclideanSpace ℝ ι ↦ x i - m i) := by fun_prop
    rw [← hmap_eval i]
    exact (integral_map hm_c.aemeasurable hcont.aestronglyMeasurable).symm
  have hsum_nn : 0 ≤ ∑ i : ι, lam i * ∫ z : ℝ, φ (eta i * |z|)
      ∂gaussianReal 0 (S i i).toNNReal :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hlam.pos i).le
      (integral_nonneg fun z ↦ phi_nonneg' hφ (mul_nonneg (heta i).le (abs_nonneg z)))
  rw [weightedPhiWassersteinDist_def,
    @phiWassersteinDist_def (EuclideanSpace ℝ ι) _
      (weightedPhiMetricSpace hφ hlam heta).toPseudoEMetricSpace,
    @phiWassersteinEDist_def (EuclideanSpace ℝ ι) _
      (weightedPhiMetricSpace hφ hlam heta).toPseudoEMetricSpace,
    hcost, Real.invENNReal_ofReal φ hsum_nn,
    ENNReal.toReal_ofReal (Real.invNonneg_nonneg hφ.bijOn _),
    Real.apply_invNonneg hφ.bijOn hsum_nn]

private lemma integrable_rpow_abs_gaussianReal {p : ℝ} (hp : 1 ≤ p) {η : ℝ} (hη : 0 < η)
    (m : ℝ) (v : ℝ≥0) :
    Integrable (fun z : ℝ ↦ (η * |z|) ^ p) (gaussianReal m v) := by
  have hφ := Real.isMatkowskiMinkowski_rpow hp
  refine integrable_phi_abs_gaussianReal hφ (fun ε hε ↦ ?_) hη m v
  have hq : -1 < p := by linarith
  have hbase : IntegrableOn (fun t : ℝ ↦ t ^ p * Real.exp (-t ^ 2)) (Ioi 0) volume := by
    have hcont : ContinuousOn (fun t : ℝ ↦ t ^ p * Real.exp (-t ^ 2)) (Ioi 0) :=
      (continuousOn_id.rpow_const fun _ ht ↦ Or.inl (ne_of_gt (mem_Ioi.mp ht))).mul
        (continuous_exp.comp (continuous_neg.comp (continuous_pow 2))).continuousOn
    have haesm : AEStronglyMeasurable (fun t : ℝ ↦ t ^ p * Real.exp (-t ^ 2))
        (volume.restrict (Ioi 0)) := hcont.aestronglyMeasurable measurableSet_Ioi
    have hIoc : IntegrableOn (fun t : ℝ ↦ t ^ p * Real.exp (-t ^ 2)) (Ioc 0 1) volume := by
      refine (intervalIntegral.intervalIntegrable_rpow' hq).1.mono'
        (haesm.mono_measure (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl))
        ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.exp_pos _).le)]
      exact mul_le_of_le_one_right (Real.rpow_nonneg ht.1.le _)
        (Real.exp_le_one_iff.mpr (by nlinarith))
    have hIoi1 : IntegrableOn (fun t : ℝ ↦ t ^ p * Real.exp (-t ^ 2)) (Ioi 1) volume := by
      let N : ℕ := Nat.ceil p
      have hpN : p ≤ N := Nat.le_ceil p
      have hG : IntegrableOn (fun t : ℝ ↦ Real.exp (-t) * t ^ ((N + 1 : ℝ) - 1)) (Ioi 0) volume :=
        Real.GammaIntegral_convergent (by positivity)
      have hexp : IntegrableOn (fun t : ℝ ↦ t ^ N * Real.exp (-t)) (Ioi 1) volume := by
        refine (hG.mono_set (Ioi_subset_Ioi zero_le_one)).congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
        dsimp only; rw [add_sub_cancel_right, Real.rpow_natCast, mul_comm]
      refine hexp.mono'
        (haesm.mono_measure (Measure.restrict_mono (Ioi_subset_Ioi zero_le_one) le_rfl))
        ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ ?_)
      have ht1 : 1 < t := mem_Ioi.mp ht
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.exp_pos _).le)]
      refine mul_le_mul ?_ (Real.exp_le_exp.mpr (by nlinarith)) (Real.exp_pos _).le (by positivity)
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le ht1.le hpN
    rw [show Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 from (Ioc_union_Ioi_eq_Ioi zero_le_one).symm]
    exact hIoc.union hIoi1
  have hscale := (integrable_indicator_iff measurableSet_Ioi).mpr hbase
  have hcomp := hscale.comp_mul_left' (Real.sqrt_pos.mpr hε).ne'
  rw [← integrable_indicator_iff measurableSet_Ioi]
  refine (hcomp.const_mul ((√ε) ^ p)⁻¹).congr (Eventually.of_forall fun t ↦ ?_)
  simp only [Set.indicator_apply, mem_Ioi]
  by_cases ht : 0 < t
  · have hst : 0 < √ε * t := mul_pos (Real.sqrt_pos.mpr hε) ht
    simp only [ht, hst, ↓reduceIte]
    rw [Real.mul_rpow (Real.sqrt_nonneg ε) ht.le, mul_pow, Real.sq_sqrt hε.le]
    have hne : (√ε) ^ p ≠ 0 := (Real.rpow_pos_of_pos (Real.sqrt_pos.mpr hε) p).ne'
    field_simp [hne]
  · have hnot : ¬ 0 < √ε * t := fun h ↦ ht (pos_of_mul_pos_right h (Real.sqrt_nonneg ε))
    simp [ht, hnot]

private lemma integrable_piecewiseQuadLinear_abs_gaussianReal {x₀ η : ℝ} (hx₀ : 0 < x₀)
    (hη : 0 < η) (m : ℝ) (v : ℝ≥0) :
    Integrable (fun z : ℝ ↦ piecewiseQuadLinear x₀ (η * |z|)) (gaussianReal m v) := by
  have hφ := isMatkowskiMinkowski_piecewiseQuadLinear' hx₀
  have h2 := integrable_rpow_abs_gaussianReal (p := 2) (by norm_num) hη m v
  have hcont : Continuous (fun z : ℝ ↦ piecewiseQuadLinear x₀ (η * |z|)) :=
    hφ.continuousOn_Ici.comp_continuous (continuous_const.mul continuous_abs)
      fun _ ↦ mul_nonneg hη.le (abs_nonneg _)
  refine h2.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun z ↦ ?_)
  have hnn : 0 ≤ piecewiseQuadLinear x₀ (η * |z|) :=
    phi_nonneg' hφ (mul_nonneg hη.le (abs_nonneg z))
  rw [Real.norm_of_nonneg hnn, piecewiseQuadLinear_apply, Real.rpow_ofNat]
  split_ifs with hlt
  · exact le_rfl
  · nlinarith [sq_nonneg (η * |z| - x₀)]

/-- **Remark 5.10 (Corrected $p$-power Gaussian mixture comparison bound)**
(`ex_article_my.tex`, lines 1170–1174). For every $p \ge 1$ and finite mixtures of
positive-definite Gaussians $\nu_i = \sum_{j_i} \lambda_{i, j_i} \mathcal{N}(m_{i, j_i},
\Sigma_{i, j_i})$ in any admissible Gaussian family $\mathcal{A}$ whose members have finite
$p$-th weighted moment (such as $\mathcal{DLS}(\mu_{g_n})$ or $\mathcal{LS}(\mu_{g_n})$), letting
$s_{i, j_i, k} = \sqrt{(\Sigma_{i, j_i})_{kk}}$,
$$W_p^{\boldsymbol{\lambda}, \boldsymbol{\eta}}(\nu_0, \nu_1)
  \le MW_{\mathcal{A}, p}^{\boldsymbol{\lambda}, \boldsymbol{\eta}}(\nu_0, \nu_1)
  \le W_p^{\boldsymbol{\lambda}, \boldsymbol{\eta}}(\nu_0, \nu_1)
  + 2^{3/2} \pi^{-1/(2p)} \Gamma\!\left(\tfrac{p+1}{2}\right)^{1/p}
    \sum_{i \in \{0, 1\}} \left(\sum_{j_i} \lambda_{i, j_i}
      \sum_k \lambda_k \eta_k^p s_{i, j_i, k}^p\right)^{1/p}.$$
Notice that the $1/p$-power stays outside $\sum_{j_i} \lambda_{i, j_i}$; for $p = 1$ this
coincides with the paper's literal display, whereas for $p > 1$ pulling $(\cdot)^{1/p}$ inside
reverses Jensen's inequality (see `erratum_remark510_p_power_jensen`). -/
theorem remark510_rpow_bound_corrected {ι J₀ J₁ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype J₀] [Fintype J₁] {p : ℝ} (hp : 1 ≤ p)
    {lam eta : ι → ℝ} (hlam : IsPosWeightVec lam) (heta : ∀ i, 0 < eta i)
    {A : Set (Measure (EuclideanSpace ℝ ι))}
    (hA : ∀ μ ∈ A, @HasFinitePhiMoment (EuclideanSpace ℝ ι) _
      (weightedPhiMetricSpace (Real.isMatkowskiMinkowski_rpow hp) hlam heta).toPseudoEMetricSpace
      (fun x ↦ x ^ p) μ)
    {lam₀ : J₀ → ℝ} (hlam₀ : IsWeightVec lam₀)
    {lam₁ : J₁ → ℝ} (hlam₁ : IsWeightVec lam₁)
    (m₀ : J₀ → EuclideanSpace ℝ ι) (m₁ : J₁ → EuclideanSpace ℝ ι)
    {S₀ : J₀ → Matrix ι ι ℝ} (hS₀ : ∀ j₀, (S₀ j₀).PosDef)
    {S₁ : J₁ → Matrix ι ι ℝ} (hS₁ : ∀ j₁, (S₁ j₁).PosDef)
    (hμ₀ : ∀ j₀, multivariateGaussian (m₀ j₀) (S₀ j₀) ∈ A)
    (hμ₁ : ∀ j₁, multivariateGaussian (m₁ j₁) (S₁ j₁) ∈ A) :
    let hφ := Real.isMatkowskiMinkowski_rpow hp
    let ν₀ := ∑ j₀, ENNReal.ofReal (lam₀ j₀) • multivariateGaussian (m₀ j₀) (S₀ j₀)
    let ν₁ := ∑ j₁, ENNReal.ofReal (lam₁ j₁) • multivariateGaussian (m₁ j₁) (S₁ j₁)
    let s₀ : J₀ → ι → ℝ := fun j₀ i ↦ √(S₀ j₀ i i)
    let s₁ : J₁ → ι → ℝ := fun j₁ i ↦ √(S₁ j₁ i i)
    weightedPhiWassersteinDist hφ hlam heta ν₀ ν₁ ≤
        weightedPhiAdmissibleMixtureDist hφ hlam heta A ν₀ ν₁ ∧
      weightedPhiAdmissibleMixtureDist hφ hlam heta A ν₀ ν₁ ≤
        weightedPhiWassersteinDist hφ hlam heta ν₀ ν₁ +
          (2 : ℝ) ^ ((3 : ℝ) / 2) * π ^ (-(1 / (2 * p))) *
            Real.Gamma ((p + 1) / 2) ^ (1 / p) *
            ((∑ j₀, lam₀ j₀ * ∑ i, lam i * eta i ^ p * s₀ j₀ i ^ p) ^ (1 / p) +
             (∑ j₁, lam₁ j₁ * ∑ i, lam i * eta i ^ p * s₁ j₁ i ^ p) ^ (1 / p)) := by
  intro hφ ν₀ ν₁ s₀ s₁
  have hp_pos : 0 < p := by linarith
  have h59 := weightedPhiWasserstein_le_admissibleMixtureDist_le_add_two hφ hlam heta hA
    hlam₀ hlam₁ hμ₀ hμ₁ m₀ m₁
  refine ⟨h59.1, ?_⟩
  let C : ℝ := 2 ^ (p / 2) * Real.Gamma ((p + 1) / 2) / √π
  have hC_pos : 0 < C := by
    dsimp only [C]
    have hG : 0 < Real.Gamma ((p + 1) / 2) := Real.Gamma_pos_of_pos (by linarith)
    positivity
  have hinv_rpow : ∀ y : ℝ, 0 ≤ y → Real.invNonneg (fun x : ℝ ↦ x ^ p) y = y ^ (1 / p) := by
    intro y hy
    have hmem : y ^ (1 / p) ∈ Ici (0 : ℝ) := Real.rpow_nonneg hy _
    have hval : (y ^ (1 / p)) ^ p = y := by
      rw [← Real.rpow_mul hy, one_div_mul_cancel hp_pos.ne', Real.rpow_one]
    exact hφ.bijOn.injOn (Real.invNonneg_nonneg hφ.bijOn y) hmem
      (by rw [Real.apply_invNonneg hφ.bijOn hy, hval])
  have hgauss_cost : ∀ (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (hS : S.PosDef),
      (weightedPhiWassersteinDist hφ hlam heta (multivariateGaussian m S) (Measure.dirac m)) ^ p =
        C * ∑ i : ι, lam i * eta i ^ p * (√(S i i)) ^ p := fun m S hS ↦ by
    have hdir := phi_weightedPhiWasserstein_gaussian_dirac_eq hφ hlam heta m hS
      (fun i ↦ integrable_rpow_abs_gaussianReal hp (heta i) 0 (S i i).toNNReal)
    rw [hdir, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hSii_pos : 0 < S i i := by
      have h1 := hS.2 (x := Finsupp.single i (1 : ℝ)) (Finsupp.single_ne_zero.mpr one_ne_zero)
      simpa [Matrix.mulVec, dotProduct, Finsupp.single_apply] using h1
    have hsi_pos : 0 < √(S i i) := Real.sqrt_pos.mpr hSii_pos
    have hv_eq : (S i i).toNNReal = ⟨(√(S i i)) ^ 2, sq_nonneg _⟩ := by
      apply Subtype.ext
      change ((S i i).toNNReal : ℝ) = (√(S i i)) ^ 2
      rw [Real.coe_toNNReal _ hSii_pos.le, Real.sq_sqrt hSii_pos.le]
    rw [hv_eq]
    have hmul : (fun z : ℝ ↦ (eta i * |z|) ^ p) = fun z ↦ eta i ^ p * |z| ^ p :=
      funext fun z ↦ Real.mul_rpow (heta i).le (abs_nonneg z)
    rw [hmul, MeasureTheory.integral_const_mul,
      integral_abs_rpow_gaussianReal_eq_kummerM (by linarith) hsi_pos 0]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div,
      Real.kummerM_zero_right, mul_one]
    dsimp only [C]; ring
  have hC_pow : 2 * C ^ (1 / p) =
      (2 : ℝ) ^ ((3 : ℝ) / 2) * π ^ (-(1 / (2 * p))) * Real.Gamma ((p + 1) / 2) ^ (1 / p) := by
    dsimp only [C]
    have hG_pos : 0 < Real.Gamma ((p + 1) / 2) := Real.Gamma_pos_of_pos (by linarith)
    rw [Real.div_rpow (by positivity) (Real.sqrt_nonneg π),
      Real.mul_rpow (by positivity) hG_pos.le,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      show p / 2 * (1 / p) = (1 : ℝ) / 2 by field_simp [hp_pos.ne'],
      Real.sqrt_eq_rpow, ← Real.rpow_mul Real.pi_pos.le,
      show (1 / 2 : ℝ) * (1 / p) = 1 / (2 * p) by ring,
      div_eq_mul_inv, ← Real.rpow_neg Real.pi_pos.le]
    have h2 : (2 : ℝ) * (2 : ℝ) ^ ((1 : ℝ) / 2) = (2 : ℝ) ^ ((3 : ℝ) / 2) := by
      conv_lhs => arg 1; rw [← Real.rpow_one (2 : ℝ)]
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      norm_num
    calc
      2 * ((2 : ℝ) ^ ((1 : ℝ) / 2) * Real.Gamma ((p + 1) / 2) ^ (1 / p) * π ^ (-(1 / (2 * p))))
        = (2 * (2 : ℝ) ^ ((1 : ℝ) / 2)) * π ^ (-(1 / (2 * p))) *
            Real.Gamma ((p + 1) / 2) ^ (1 / p) := by ring
      _ = (2 : ℝ) ^ ((3 : ℝ) / 2) * π ^ (-(1 / (2 * p))) *
            Real.Gamma ((p + 1) / 2) ^ (1 / p) := by rw [h2]
  have hE₀ :
      Real.invNonneg (fun x : ℝ ↦ x ^ p)
          (∑ j₀, lam₀ j₀ *
            (weightedPhiWassersteinDist hφ hlam heta
              (multivariateGaussian (m₀ j₀) (S₀ j₀)) (Measure.dirac (m₀ j₀))) ^ p) =
        C ^ (1 / p) * (∑ j₀, lam₀ j₀ * ∑ i, lam i * eta i ^ p * s₀ j₀ i ^ p) ^ (1 / p) := by
    have hsum_nn : 0 ≤ ∑ j₀, lam₀ j₀ * ∑ i, lam i * eta i ^ p * s₀ j₀ i ^ p :=
      Finset.sum_nonneg fun j₀ _ ↦ mul_nonneg (hlam₀.nonneg j₀)
        (Finset.sum_nonneg fun i _ ↦ mul_nonneg
          (mul_nonneg (hlam.pos i).le (Real.rpow_nonneg (heta i).le _))
          (Real.rpow_nonneg (Real.sqrt_nonneg _) _))
    have hrew :
        ∑ j₀, lam₀ j₀ *
            (weightedPhiWassersteinDist hφ hlam heta
              (multivariateGaussian (m₀ j₀) (S₀ j₀)) (Measure.dirac (m₀ j₀))) ^ p =
          C * ∑ j₀, lam₀ j₀ * ∑ i, lam i * eta i ^ p * s₀ j₀ i ^ p := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j₀ _ ↦ ?_
      rw [hgauss_cost (m₀ j₀) (S₀ j₀) (hS₀ j₀)]
      dsimp only [s₀]; ring
    rw [hrew, hinv_rpow _ (mul_nonneg hC_pos.le hsum_nn),
      Real.mul_rpow hC_pos.le hsum_nn]
  have hE₁ :
      Real.invNonneg (fun x : ℝ ↦ x ^ p)
          (∑ j₁, lam₁ j₁ *
            (weightedPhiWassersteinDist hφ hlam heta
              (multivariateGaussian (m₁ j₁) (S₁ j₁)) (Measure.dirac (m₁ j₁))) ^ p) =
        C ^ (1 / p) * (∑ j₁, lam₁ j₁ * ∑ i, lam i * eta i ^ p * s₁ j₁ i ^ p) ^ (1 / p) := by
    have hsum_nn : 0 ≤ ∑ j₁, lam₁ j₁ * ∑ i, lam i * eta i ^ p * s₁ j₁ i ^ p :=
      Finset.sum_nonneg fun j₁ _ ↦ mul_nonneg (hlam₁.nonneg j₁)
        (Finset.sum_nonneg fun i _ ↦ mul_nonneg
          (mul_nonneg (hlam.pos i).le (Real.rpow_nonneg (heta i).le _))
          (Real.rpow_nonneg (Real.sqrt_nonneg _) _))
    have hrew :
        ∑ j₁, lam₁ j₁ *
            (weightedPhiWassersteinDist hφ hlam heta
              (multivariateGaussian (m₁ j₁) (S₁ j₁)) (Measure.dirac (m₁ j₁))) ^ p =
          C * ∑ j₁, lam₁ j₁ * ∑ i, lam i * eta i ^ p * s₁ j₁ i ^ p := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
      rw [hgauss_cost (m₁ j₁) (S₁ j₁) (hS₁ j₁)]
      dsimp only [s₁]; ring
    rw [hrew, hinv_rpow _ (mul_nonneg hC_pos.le hsum_nn),
      Real.mul_rpow hC_pos.le hsum_nn]
  have hbound := h59.2
  change weightedPhiAdmissibleMixtureDist hφ hlam heta A ν₀ ν₁ ≤
    weightedPhiWassersteinDist hφ hlam heta ν₀ ν₁ + 2 * (_ + _) at hbound
  rw [hE₀, hE₁] at hbound
  calc
    weightedPhiAdmissibleMixtureDist hφ hlam heta A ν₀ ν₁
      ≤ weightedPhiWassersteinDist hφ hlam heta ν₀ ν₁ +
          2 * (C ^ (1 / p) * (∑ j₀, lam₀ j₀ * ∑ i, lam i * eta i ^ p * s₀ j₀ i ^ p) ^ (1 / p) +
               C ^ (1 / p) * (∑ j₁, lam₁ j₁ * ∑ i, lam i * eta i ^ p * s₁ j₁ i ^ p) ^ (1 / p)) :=
        hbound
    _ = weightedPhiWassersteinDist hφ hlam heta ν₀ ν₁ +
          (2 * C ^ (1 / p)) *
            ((∑ j₀, lam₀ j₀ * ∑ i, lam i * eta i ^ p * s₀ j₀ i ^ p) ^ (1 / p) +
             (∑ j₁, lam₁ j₁ * ∑ i, lam i * eta i ^ p * s₁ j₁ i ^ p) ^ (1 / p)) := by ring
    _ = _ := by rw [hC_pow]

/-- **Remark 5.10 ($\varphi_{2, x_0}$ Gaussian mixture comparison bound)**
(`ex_article_my.tex`, lines 1175–1178). For every $x_0 > 0$ and finite mixtures of
positive-definite Gaussians $\nu_i = \sum_{j_i} \lambda_{i, j_i} \mathcal{N}(m_{i, j_i},
\Sigma_{i, j_i})$ with $s_{i, j_i, k} = \sqrt{(\Sigma_{i, j_i})_{kk}}$,
$$W_{2, x_0}^{\boldsymbol{\lambda}, \boldsymbol{\eta}}(\nu_0, \nu_1)
  \le MW_{\mathcal{A}, 2, x_0}^{\boldsymbol{\lambda}, \boldsymbol{\eta}}(\nu_0, \nu_1)
  \le W_{2, x_0}^{\boldsymbol{\lambda}, \boldsymbol{\eta}}(\nu_0, \nu_1)
  + 2 \sum_{i \in \{0, 1\}} \varphi_{2, x_0}^{-1}\!\left(
      \sum_{j_i} \lambda_{i, j_i} \sum_k \lambda_k \left[
        \eta_k^2 \mathrm{erf}\!\left(\frac{x_0}{\sqrt{2}\eta_k s_{i, j_i, k}}\right)
          s_{i, j_i, k}^2
        + \sqrt{\frac{2}{\pi}} \eta_k x_0 s_{i, j_i, k}
          e^{-\frac{x_0^2}{2 \eta_k^2 s_{i, j_i, k}^2}}
      \right]\right).$$ -/
theorem remark510_piecewiseQuadLinear_bound {ι J₀ J₁ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype J₀] [Fintype J₁] {x₀ : ℝ} (hx₀ : 0 < x₀)
    {lam eta : ι → ℝ} (hlam : IsPosWeightVec lam) (heta : ∀ i, 0 < eta i)
    {A : Set (Measure (EuclideanSpace ℝ ι))}
    (hA : ∀ μ ∈ A, @HasFinitePhiMoment (EuclideanSpace ℝ ι) _
      (weightedPhiMetricSpace (isMatkowskiMinkowski_piecewiseQuadLinear' hx₀)
        hlam heta).toPseudoEMetricSpace
      (piecewiseQuadLinear x₀) μ)
    {lam₀ : J₀ → ℝ} (hlam₀ : IsWeightVec lam₀)
    {lam₁ : J₁ → ℝ} (hlam₁ : IsWeightVec lam₁)
    (m₀ : J₀ → EuclideanSpace ℝ ι) (m₁ : J₁ → EuclideanSpace ℝ ι)
    {S₀ : J₀ → Matrix ι ι ℝ} (hS₀ : ∀ j₀, (S₀ j₀).PosDef)
    {S₁ : J₁ → Matrix ι ι ℝ} (hS₁ : ∀ j₁, (S₁ j₁).PosDef)
    (hμ₀ : ∀ j₀, multivariateGaussian (m₀ j₀) (S₀ j₀) ∈ A)
    (hμ₁ : ∀ j₁, multivariateGaussian (m₁ j₁) (S₁ j₁) ∈ A) :
    let hφ := isMatkowskiMinkowski_piecewiseQuadLinear' hx₀
    let ν₀ := ∑ j₀, ENNReal.ofReal (lam₀ j₀) • multivariateGaussian (m₀ j₀) (S₀ j₀)
    let ν₁ := ∑ j₁, ENNReal.ofReal (lam₁ j₁) • multivariateGaussian (m₁ j₁) (S₁ j₁)
    let s₀ : J₀ → ι → ℝ := fun j₀ i ↦ √(S₀ j₀ i i)
    let s₁ : J₁ → ι → ℝ := fun j₁ i ↦ √(S₁ j₁ i i)
    let term : ℝ → ℝ → ℝ := fun η s ↦
      η ^ 2 * TauCeti.Real.erf (x₀ / (√2 * η * s)) * s ^ 2 +
        √(2 / π) * η * x₀ * s * Real.exp (-(x₀ ^ 2) / (2 * η ^ 2 * s ^ 2))
    weightedPhiWassersteinDist hφ hlam heta ν₀ ν₁ ≤
        weightedPhiAdmissibleMixtureDist hφ hlam heta A ν₀ ν₁ ∧
      weightedPhiAdmissibleMixtureDist hφ hlam heta A ν₀ ν₁ ≤
        weightedPhiWassersteinDist hφ hlam heta ν₀ ν₁ +
          2 * (Real.invNonneg (piecewiseQuadLinear x₀)
                (∑ j₀, lam₀ j₀ * ∑ i, lam i * term (eta i) (s₀ j₀ i)) +
               Real.invNonneg (piecewiseQuadLinear x₀)
                (∑ j₁, lam₁ j₁ * ∑ i, lam i * term (eta i) (s₁ j₁ i))) := by
  intro hφ ν₀ ν₁ s₀ s₁ term
  have h59 := weightedPhiWasserstein_le_admissibleMixtureDist_le_add_two hφ hlam heta hA
    hlam₀ hlam₁ hμ₀ hμ₁ m₀ m₁
  refine ⟨h59.1, ?_⟩
  have hgauss_le : ∀ (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (hS : S.PosDef),
      piecewiseQuadLinear x₀
        (weightedPhiWassersteinDist hφ hlam heta (multivariateGaussian m S) (Measure.dirac m)) ≤
        ∑ i : ι, lam i * term (eta i) (√(S i i)) := fun m S hS ↦ by
    have hdir := phi_weightedPhiWasserstein_gaussian_dirac_eq hφ hlam heta m hS
      (fun i ↦ integrable_piecewiseQuadLinear_abs_gaussianReal hx₀ (heta i) 0 (S i i).toNNReal)
    rw [hdir]
    refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hlam.pos i).le
    have hSii_pos : 0 < S i i := by
      have h1 := hS.2 (x := Finsupp.single i (1 : ℝ)) (Finsupp.single_ne_zero.mpr one_ne_zero)
      simpa [Matrix.mulVec, dotProduct, Finsupp.single_apply] using h1
    have hsi_pos : 0 < √(S i i) := Real.sqrt_pos.mpr hSii_pos
    have hv_eq : (S i i).toNNReal = ⟨(√(S i i)) ^ 2, sq_nonneg _⟩ := by
      apply Subtype.ext
      change ((S i i).toNNReal : ℝ) = (√(S i i)) ^ 2
      rw [Real.coe_toNNReal _ hSii_pos.le, Real.sq_sqrt hSii_pos.le]
    rw [hv_eq, integral_piecewiseQuadLinear_gaussianReal_eq_erf hx₀ (heta i) hsi_pos 0]
    dsimp only [term]
    have hsqrt_eq : 2 / √(2 * π) = √(2 / π) := by
      rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have hsq2 : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hne1 : √π ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
      have hne2 : (√2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
      field_simp [hne1, hne2]
      linarith [hsq2]
    have herf_le : TauCeti.Real.erf (x₀ / (√2 * eta i * √(S i i))) ≤ 1 :=
      TauCeti.Real.erf_le_one _
    have hdrop : (TauCeti.Real.erf (x₀ / (√2 * eta i * √(S i i))) +
        TauCeti.Real.erf (x₀ / (√2 * eta i * √(S i i))) - 2) / 2 * x₀ ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg x₀)
    have hsimp :
        eta i ^ 2 * (TauCeti.Real.erf (x₀ / (√2 * eta i * √(S i i))) +
            TauCeti.Real.erf (x₀ / (√2 * eta i * √(S i i)))) / 2 * (0 ^ 2 + √(S i i) ^ 2) +
          eta i ^ 2 * (Real.exp (-((x₀ + eta i * 0) ^ 2) / (2 * eta i ^ 2 * √(S i i) ^ 2)) -
            Real.exp (-((x₀ - eta i * 0) ^ 2) / (2 * eta i ^ 2 * √(S i i) ^ 2))) / √(2 * π) *
            0 * √(S i i) +
          eta i * x₀ * (TauCeti.Real.erf ((x₀ + eta i * 0) / (√2 * eta i * √(S i i))) -
            TauCeti.Real.erf ((x₀ - eta i * 0) / (√2 * eta i * √(S i i)))) * 0 +
          eta i * x₀ * (Real.exp (-((x₀ - eta i * 0) ^ 2) / (2 * eta i ^ 2 * √(S i i) ^ 2)) +
            Real.exp (-((x₀ + eta i * 0) ^ 2) / (2 * eta i ^ 2 * √(S i i) ^ 2))) / √(2 * π) *
            √(S i i) =
          eta i ^ 2 * TauCeti.Real.erf (x₀ / (√2 * eta i * √(S i i))) * √(S i i) ^ 2 +
            √(2 / π) * eta i * x₀ * √(S i i) *
              Real.exp (-(x₀ ^ 2) / (2 * eta i ^ 2 * √(S i i) ^ 2)) := by
      simp only [mul_zero, add_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, zero_add]
      rw [← hsqrt_eq]
      ring
    simp only [mul_zero, add_zero, sub_zero] at hsimp ⊢
    linarith [hsimp, hdrop]
  have hE₀_sum_le :
      ∑ j₀, lam₀ j₀ * piecewiseQuadLinear x₀
          (weightedPhiWassersteinDist hφ hlam heta
            (multivariateGaussian (m₀ j₀) (S₀ j₀)) (Measure.dirac (m₀ j₀))) ≤
        ∑ j₀, lam₀ j₀ * ∑ i, lam i * term (eta i) (s₀ j₀ i) :=
    Finset.sum_le_sum fun j₀ _ ↦ mul_le_mul_of_nonneg_left
      (hgauss_le (m₀ j₀) (S₀ j₀) (hS₀ j₀)) (hlam₀.nonneg j₀)
  have hE₁_sum_le :
      ∑ j₁, lam₁ j₁ * piecewiseQuadLinear x₀
          (weightedPhiWassersteinDist hφ hlam heta
            (multivariateGaussian (m₁ j₁) (S₁ j₁)) (Measure.dirac (m₁ j₁))) ≤
        ∑ j₁, lam₁ j₁ * ∑ i, lam i * term (eta i) (s₁ j₁ i) :=
    Finset.sum_le_sum fun j₁ _ ↦ mul_le_mul_of_nonneg_left
      (hgauss_le (m₁ j₁) (S₁ j₁) (hS₁ j₁)) (hlam₁.nonneg j₁)
  have hE₀_nn :
      0 ≤ ∑ j₀, lam₀ j₀ * piecewiseQuadLinear x₀
        (weightedPhiWassersteinDist hφ hlam heta
          (multivariateGaussian (m₀ j₀) (S₀ j₀)) (Measure.dirac (m₀ j₀))) :=
    Finset.sum_nonneg fun j₀ _ ↦ mul_nonneg (hlam₀.nonneg j₀)
      (phi_nonneg' hφ (by
        rw [weightedPhiWassersteinDist_def]
        exact @phiWassersteinDist_nonneg (EuclideanSpace ℝ ι) _
          (weightedPhiMetricSpace hφ hlam heta).toPseudoEMetricSpace _ _ _))
  have hE₁_nn :
      0 ≤ ∑ j₁, lam₁ j₁ * piecewiseQuadLinear x₀
        (weightedPhiWassersteinDist hφ hlam heta
          (multivariateGaussian (m₁ j₁) (S₁ j₁)) (Measure.dirac (m₁ j₁))) :=
    Finset.sum_nonneg fun j₁ _ ↦ mul_nonneg (hlam₁.nonneg j₁)
      (phi_nonneg' hφ (by
        rw [weightedPhiWassersteinDist_def]
        exact @phiWassersteinDist_nonneg (EuclideanSpace ℝ ι) _
          (weightedPhiMetricSpace hφ hlam heta).toPseudoEMetricSpace _ _ _))
  have hE₀_le :
      Real.invNonneg (piecewiseQuadLinear x₀)
          (∑ j₀, lam₀ j₀ * piecewiseQuadLinear x₀
            (weightedPhiWassersteinDist hφ hlam heta
              (multivariateGaussian (m₀ j₀) (S₀ j₀)) (Measure.dirac (m₀ j₀)))) ≤
        Real.invNonneg (piecewiseQuadLinear x₀)
          (∑ j₀, lam₀ j₀ * ∑ i, lam i * term (eta i) (s₀ j₀ i)) :=
    hφ.monotoneOn_invNonneg hE₀_nn (hE₀_nn.trans hE₀_sum_le) hE₀_sum_le
  have hE₁_le :
      Real.invNonneg (piecewiseQuadLinear x₀)
          (∑ j₁, lam₁ j₁ * piecewiseQuadLinear x₀
            (weightedPhiWassersteinDist hφ hlam heta
              (multivariateGaussian (m₁ j₁) (S₁ j₁)) (Measure.dirac (m₁ j₁)))) ≤
        Real.invNonneg (piecewiseQuadLinear x₀)
          (∑ j₁, lam₁ j₁ * ∑ i, lam i * term (eta i) (s₁ j₁ i)) :=
    hφ.monotoneOn_invNonneg hE₁_nn (hE₁_nn.trans hE₁_sum_le) hE₁_sum_le
  linarith [h59.2, hE₀_le, hE₁_le]

end Remark510

end Papers.arxiv_2606_26482

end
