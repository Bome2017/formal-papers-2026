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

public import Papers.arxiv_2606_26482.MixtureMetrics

import PaperLib.MeasureTheory.OptimalTransport.MixtureWasserstein.MatkowskiMinkowski.Generators

/-!
# Two-Marginal Mixture Coupling Decomposition and Bounds

This module formalizes the dictionary inclusions, upper bound, positive-weight atom merging,
coupling decomposition lemma, and lower bound underlying Section 4.1 of Luo and Zhang
(*Minkowski-Type Wasserstein Metrics and Barycenters for Location-Scale Mixtures with Application
to Domain Adaptation*, `arXiv:2606.26482v1`), all proved under standard Lean axioms inside
`namespace Papers.«arxiv-2606.26482»`.

## Main declarations

- **Coupling dictionary inclusions and transport cost bridges**:
  `Papers.«arxiv-2606.26482».applyENNReal_invENNReal`,
  `Papers.«arxiv-2606.26482».invENNReal_lt_top_iff`,
  `Papers.«arxiv-2606.26482».optimalAtomCouplings_subset_atomCouplings`,
  `Papers.«arxiv-2606.26482».mixtureFamily_optimalAtomCouplings_subset`,
  `Papers.«arxiv-2606.26482».isProbabilityMeasure_of_mem_atomCouplings`,
  `Papers.«arxiv-2606.26482».isProbabilityMeasure_of_mem_mixtureFamily_atomCouplings`,
  `Papers.«arxiv-2606.26482».phiTransportCost_eq_applyENNReal_phiWassersteinDist`.
- **Upper bound and optimal mixture construction**:
  `Papers.«arxiv-2606.26482».fst_smul`,
  `Papers.«arxiv-2606.26482».snd_smul`,
  `Papers.«arxiv-2606.26482».fst_finset_sum`,
  `Papers.«arxiv-2606.26482».snd_finset_sum`,
  `Papers.«arxiv-2606.26482».isCoupling_sum_smul_of_isDiscreteCoupling`,
  `Papers.«arxiv-2606.26482».mem_mixtureFamily_optimalAtomCouplings_of_isOptimalPhiCoupling`,
  `Papers.«arxiv-2606.26482».lintegral_applyENNReal_sum_smul_isOptimalPhiCoupling`,
  `Papers.«arxiv-2606.26482».admissibleMixtureCost_le_of_isDiscreteCoupling`,
  `Papers.«arxiv-2606.26482».admissibleMixtureCost_lt_top`,
  `Papers.«arxiv-2606.26482».admissibleMixtureDist_le_discreteMixtureDist`,
  `Papers.«arxiv-2606.26482».admissibleMixtureDist_le_mixtureDist`.
- **Positive-atom merging, coupling decomposition, and lower bound**:
  `Papers.«arxiv-2606.26482».posAtoms`,
  `Papers.«arxiv-2606.26482».posAtoms_def`,
  `Papers.«arxiv-2606.26482».posAtoms_apply`,
  `Papers.«arxiv-2606.26482».mergedWeight`,
  `Papers.«arxiv-2606.26482».mergedWeight_def`,
  `Papers.«arxiv-2606.26482».mergedWeight_apply`,
  `Papers.«arxiv-2606.26482».lam_eq_zero_of_notMem_posAtoms`,
  `Papers.«arxiv-2606.26482».mergedWeight_pos`,
  `Papers.«arxiv-2606.26482».sum_posAtoms_fiber`,
  `Papers.«arxiv-2606.26482».sum_div_mergedWeight_eq_one`,
  `Papers.«arxiv-2606.26482».isPosWeightVec_mergedWeight`,
  `Papers.«arxiv-2606.26482».sum_smul_mergedWeight_eq`,
  `Papers.«arxiv-2606.26482».exists_isPosWeightVec_of_mem_mixtureFamily`,
  `Papers.«arxiv-2606.26482».exists_map_of_sum_smul_eq_posInj`,
  `Papers.«arxiv-2606.26482».exists_posInjRepr_of_mem_mixtureFamily`,
  `Papers.«arxiv-2606.26482».exists_coupling_decomposition_of_mem_mixtureFamily`,
  `Papers.«arxiv-2606.26482».discreteMixtureDist_le_lintegral_of_mem_mixtureFamily`,
  `Papers.«arxiv-2606.26482».mixtureDist_le_admissibleMixtureDist`.

## Source correspondence

- `ex_article_my.tex` (`arXiv:2606.26482v1`), Section 4.1
  (`\label{thm:two marginal equivalent}`, `\label{eq:admissible mixture distance}`,
  lines 635–689):
  - Dictionary inclusions $\Gamma_\varphi^d(\mathcal{A}) \subseteq \Pi(\mathcal{A})$ and
    $\mathcal{M}\Gamma_\varphi^d(\mathcal{A}) \subseteq \mathcal{M}\Pi(\mathcal{A})$.
  - Upper bound $\mathrm{MW}_{\mathcal{A},\varphi}^d(\nu_0,\nu_1) \le
    W_{\mathcal{A},\varphi}(\nu_0,\nu_1)$ via gluing pairwise optimal atom couplings along a
    discrete coupling.
  - Lower bound $W_{\mathcal{A},\varphi}(\nu_0,\nu_1) \le
    \mathrm{MW}_{\mathcal{A},\varphi}^d(\nu_0,\nu_1)$ under `IsIdentifiableMixtureFamily A` via
    merging positive-weight atoms and decomposing admissible mixture couplings.

## Formalization notes

- In the proof of Theorem 4.1 (line 682 of `ex_article_my.tex`), the displayed conditional
  component coupling $\gamma'_{j_0,j_1}$ omits the mixture weight factor $\lambda_j$ inside the
  sum $\frac{1}{w'_{j_0,j_1}} \sum_{j \in \Lambda_{0,j_0}\cap \Lambda_{1,j_1}} \gamma_j$ (which
  fails to be a probability measure when the $\lambda_j$ are non-uniform). The formalized
  decomposition `exists_coupling_decomposition_of_mem_mixtureFamily` uses the properly weighted
  convex combination $(w'_{j_0,j_1})^{-1} \sum_{j \in \Lambda_{j_0,j_1}} \lambda_j \gamma_j$.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_26482

open Filter MeasureTheory ProbabilityTheory Set TauCeti
open scoped ENNReal NNReal Topology

/-! ### 1. Coupling Dictionary Inclusions and Transport Cost Bridges -/

section InclusionsAndBridges

/-- Right inverse identity `applyENNReal φ (invENNReal φ y) = y` on `ℝ≥0∞`. -/
theorem applyENNReal_invENNReal {φ : ℝ → ℝ} (hφ : Real.IsMatkowskiMinkowski φ)
    (y : ℝ≥0∞) : Real.applyENNReal φ (Real.invENNReal φ y) = y := by
  by_cases hy : y = ⊤
  · simp [hy]
  · rw [← ENNReal.ofReal_toReal hy, Real.invENNReal_ofReal φ ENNReal.toReal_nonneg,
      Real.applyENNReal_ofReal φ (Real.invNonneg_nonneg hφ.bijOn _),
      Real.apply_invNonneg hφ.bijOn ENNReal.toReal_nonneg]

/-- Finiteness characterization `Real.invENNReal φ y < ⊤ ↔ y < ⊤`. -/
theorem invENNReal_lt_top_iff {φ : ℝ → ℝ} {y : ℝ≥0∞} :
    Real.invENNReal φ y < ⊤ ↔ y < ⊤ := by
  rw [Real.invENNReal_def]
  by_cases hy : y = ⊤
  · simp [hy]
  · simp [hy, ENNReal.ofReal_lt_top, lt_top_iff_ne_top.mpr hy]

/-- Every optimal atom coupling belongs to the pairwise atom coupling dictionary
$\Gamma_\varphi^d(\mathcal{A}) \subseteq \Pi(\mathcal{A})$. -/
theorem optimalAtomCouplings_subset_atomCouplings {X : Type*} [MeasurableSpace X]
    [PseudoEMetricSpace X] (φ : ℝ → ℝ) (A : Set (Measure X)) :
    optimalAtomCouplings φ A ⊆ atomCouplings A := by
  rintro γ hγ
  obtain ⟨μ₀, hμ₀, μ₁, hμ₁, hopt⟩ := mem_optimalAtomCouplings_iff.mp hγ
  exact mem_atomCouplings_iff.mpr
    ⟨μ₀, hμ₀, μ₁, hμ₁, ((isOptimalPhiCoupling_iff φ γ μ₀ μ₁).mp hopt).1⟩

/-- Every finite mixture of optimal atom couplings is a finite mixture of atom couplings
$\mathcal{M}\Gamma_\varphi^d(\mathcal{A}) \subseteq \mathcal{M}\Pi(\mathcal{A})$. -/
theorem mixtureFamily_optimalAtomCouplings_subset {X : Type*} [MeasurableSpace X]
    [PseudoEMetricSpace X] (φ : ℝ → ℝ) (A : Set (Measure X)) :
    mixtureFamily (optimalAtomCouplings φ A) ⊆ mixtureFamily (atomCouplings A) :=
  mixtureFamily_mono (optimalAtomCouplings_subset_atomCouplings φ A)

/-- Every coupling in `atomCouplings A` is a probability measure whenever all atoms in `A` are
probability measures. -/
theorem isProbabilityMeasure_of_mem_atomCouplings {X : Type*} [MeasurableSpace X]
    {A : Set (Measure X)} (hA : ∀ μ ∈ A, IsProbabilityMeasure μ) {γ : Measure (X × X)}
    (hγ : γ ∈ atomCouplings A) : IsProbabilityMeasure γ := by
  obtain ⟨μ₀, hμ₀, _, _, hcoup⟩ := mem_atomCouplings_iff.mp hγ
  have : IsProbabilityMeasure μ₀ := hA μ₀ hμ₀
  exact hcoup.isProbabilityMeasure

/-- Every finite mixture in `mixtureFamily (atomCouplings A)` is a probability measure whenever
all atoms in `A` are probability measures. -/
theorem isProbabilityMeasure_of_mem_mixtureFamily_atomCouplings {X : Type*} [MeasurableSpace X]
    {A : Set (Measure X)} (hA : ∀ μ ∈ A, IsProbabilityMeasure μ) {γ : Measure (X × X)}
    (hγ : γ ∈ mixtureFamily (atomCouplings A)) : IsProbabilityMeasure γ :=
  isProbabilityMeasure_of_mem_mixtureFamily
    (fun _ h ↦ isProbabilityMeasure_of_mem_atomCouplings hA h) hγ

/-- Exact relation between `phiTransportCost φ μ₀ μ₁` and `ENNReal.ofReal (φ (W_φ(μ₀, μ₁)))`
for probability measures with finite $\varphi$-moments. -/
theorem phiTransportCost_eq_applyENNReal_phiWassersteinDist {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {φ : ℝ → ℝ} (hφ : Real.IsMatkowskiMinkowski φ)
    {μ₀ μ₁ : Measure X} (hμ₀ : HasFinitePhiMoment φ μ₀) (hμ₁ : HasFinitePhiMoment φ μ₁) :
    phiTransportCost φ μ₀ μ₁ = ENNReal.ofReal (φ (phiWassersteinDist φ μ₀ μ₁)) := by
  have hlt : phiWassersteinEDist φ μ₀ μ₁ < ⊤ := phiWassersteinEDist_lt_top hφ hμ₀ hμ₁
  have hof : ENNReal.ofReal (phiWassersteinDist φ μ₀ μ₁) = phiWassersteinEDist φ μ₀ μ₁ := by
    rw [phiWassersteinDist_def, ENNReal.ofReal_toReal hlt.ne]
  calc
    phiTransportCost φ μ₀ μ₁
        = Real.applyENNReal φ (phiWassersteinEDist φ μ₀ μ₁) := by
          rw [phiWassersteinEDist_def, applyENNReal_invENNReal hφ]
    _ = Real.applyENNReal φ (ENNReal.ofReal (phiWassersteinDist φ μ₀ μ₁)) := by rw [hof]
    _ = ENNReal.ofReal (φ (phiWassersteinDist φ μ₀ μ₁)) :=
          Real.applyENNReal_ofReal φ (phiWassersteinDist_nonneg φ μ₀ μ₁)

end InclusionsAndBridges

/-! ### 2. Upper Bound and Optimal Mixture Construction -/

section UpperBound

/-- First marginal of a scalar multiple of a product measure. -/
theorem fst_smul {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (c : ℝ≥0∞) (γ : Measure (X × Y)) : (c • γ).fst = c • γ.fst := by
  ext1 s hs
  rw [Measure.fst_apply hs, smul_apply, smul_eq_mul, smul_apply, smul_eq_mul,
    Measure.fst_apply hs]

/-- Second marginal of a scalar multiple of a product measure. -/
theorem snd_smul {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (c : ℝ≥0∞) (γ : Measure (X × Y)) : (c • γ).snd = c • γ.snd := by
  ext1 s hs
  rw [Measure.snd_apply hs, smul_apply, smul_eq_mul, smul_apply, smul_eq_mul,
    Measure.snd_apply hs]

/-- First marginal distributes over finite sums of product measures. -/
theorem fst_finset_sum {ι X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (s : Finset ι) (γ : ι → Measure (X × Y)) :
    (∑ i ∈ s, γ i).fst = ∑ i ∈ s, (γ i).fst := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, Measure.fst_add, ih]

/-- Second marginal distributes over finite sums of product measures. -/
theorem snd_finset_sum {ι X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (s : Finset ι) (γ : ι → Measure (X × Y)) :
    (∑ i ∈ s, γ i).snd = ∑ i ∈ s, (γ i).snd := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, Measure.snd_add, ih]

/-- Mixing couplings `γ j₀ j₁` of `(μ₀ j₀, μ₁ j₁)` along a discrete coupling `w` of
`(lam₀, lam₁)` produces a coupling of the corresponding finite mixtures. -/
theorem isCoupling_sum_smul_of_isDiscreteCoupling {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {J₀ J₁ : Type*} [Fintype J₀] [Fintype J₁]
    {lam₀ : J₀ → ℝ} {lam₁ : J₁ → ℝ} {w : J₀ → J₁ → ℝ} (hw : IsDiscreteCoupling lam₀ lam₁ w)
    {μ₀ : J₀ → Measure X} {μ₁ : J₁ → Measure Y} {γ : J₀ → J₁ → Measure (X × Y)}
    (hγ : ∀ j₀ j₁, IsCoupling (γ j₀ j₁) (μ₀ j₀) (μ₁ j₁)) :
    IsCoupling (∑ j₀, ∑ j₁, ENNReal.ofReal (w j₀ j₁) • γ j₀ j₁)
      (∑ j₀, ENNReal.ofReal (lam₀ j₀) • μ₀ j₀)
      (∑ j₁, ENNReal.ofReal (lam₁ j₁) • μ₁ j₁) := by
  constructor
  · rw [fst_finset_sum]
    refine Finset.sum_congr rfl fun j₀ _ ↦ ?_
    rw [fst_finset_sum]
    simp_rw [fst_smul, (hγ j₀ _).fst_eq, ← Finset.sum_smul,
      ← ENNReal.ofReal_sum_of_nonneg (fun j₁ _ ↦ hw.nonneg j₀ j₁), hw.sum_snd j₀]
  · rw [snd_finset_sum]
    simp_rw [snd_finset_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
    simp_rw [snd_smul, (hγ _ j₁).snd_eq, ← Finset.sum_smul,
      ← ENNReal.ofReal_sum_of_nonneg (fun j₀ _ ↦ hw.nonneg j₀ j₁), hw.sum_fst j₁]

/-- Mixing pairwise optimal atom couplings along a discrete coupling of weight vectors belongs to
`mixtureFamily (optimalAtomCouplings φ A)`. -/
theorem mem_mixtureFamily_optimalAtomCouplings_of_isOptimalPhiCoupling {X : Type*}
    [MeasurableSpace X] [PseudoEMetricSpace X] {A : Set (Measure X)} {φ : ℝ → ℝ}
    {J₀ J₁ : Type*} [Fintype J₀] [Fintype J₁] {lam₀ : J₀ → ℝ} (hlam₀ : IsWeightVec lam₀)
    {lam₁ : J₁ → ℝ} {w : J₀ → J₁ → ℝ} (hw : IsDiscreteCoupling lam₀ lam₁ w)
    {μ₀ : J₀ → A} {μ₁ : J₁ → A} {γ : J₀ → J₁ → Measure (X × X)}
    (hγ : ∀ j₀ j₁, IsOptimalPhiCoupling φ (γ j₀ j₁) (μ₀ j₀).1 (μ₁ j₁).1) :
    (∑ j₀, ∑ j₁, ENNReal.ofReal (w j₀ j₁) • γ j₀ j₁) ∈
      mixtureFamily (optimalAtomCouplings φ A) := by
  classical
  have : Nonempty J₀ := hlam₀.nonempty
  have : Nonempty J₁ := by
    by_contra h
    rw [not_nonempty_iff] at h
    have h0 : ∑ j₀, ∑ j₁ : J₁, w j₀ j₁ = 0 := by simp
    linarith [hw.sum_sum_eq_one hlam₀]
  let n : ℕ := Fintype.card (J₀ × J₁)
  have hn : NeZero n := ⟨Fintype.card_ne_zero⟩
  let e : Fin n ≃ J₀ × J₁ := (Fintype.equivFin (J₀ × J₁)).symm
  refine mem_mixtureFamily_iff.mpr ⟨n, hn, fun k ↦ γ (e k).1 (e k).2,
    fun k ↦ w (e k).1 (e k).2, fun k ↦ ?_, ⟨fun k ↦ hw.nonneg _ _, ?_⟩, ?_⟩
  · exact mem_optimalAtomCouplings_iff.mpr
      ⟨(μ₀ (e k).1).1, (μ₀ (e k).1).2, (μ₁ (e k).2).1, (μ₁ (e k).2).2, hγ _ _⟩
  · rw [e.sum_comp (fun p : J₀ × J₁ ↦ w p.1 p.2), Fintype.sum_prod_type]
    exact hw.sum_sum_eq_one hlam₀
  · rw [e.sum_comp (fun p : J₀ × J₁ ↦ ENNReal.ofReal (w p.1 p.2) • γ p.1 p.2),
      Fintype.sum_prod_type]

/-- Exact evaluation of the $\varphi$-transport cost of a mixture of optimal atom couplings. -/
theorem lintegral_applyENNReal_sum_smul_isOptimalPhiCoupling {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {A : Set (Measure X)} {φ : ℝ → ℝ}
    (hφ : Real.IsMatkowskiMinkowski φ) (hA : ∀ μ ∈ A, HasFinitePhiMoment φ μ)
    {J₀ J₁ : Type*} [Fintype J₀] [Fintype J₁] {w : J₀ → J₁ → ℝ} (hw : ∀ j₀ j₁, 0 ≤ w j₀ j₁)
    {μ₀ : J₀ → A} {μ₁ : J₁ → A} {γ : J₀ → J₁ → Measure (X × X)}
    (hγ : ∀ j₀ j₁, IsOptimalPhiCoupling φ (γ j₀ j₁) (μ₀ j₀).1 (μ₁ j₁).1) :
    ∫⁻ z, Real.applyENNReal φ (edist z.1 z.2)
        ∂(∑ j₀, ∑ j₁, ENNReal.ofReal (w j₀ j₁) • γ j₀ j₁) =
      ENNReal.ofReal
        (∑ j₀, ∑ j₁, w j₀ j₁ * φ (phiWassersteinDist φ (μ₀ j₀).1 (μ₁ j₁).1)) := by
  simp_rw [lintegral_finsetSum_measure, lintegral_smul_measure, smul_eq_mul]
  have hterm (j₀ : J₀) (j₁ : J₁) :
      ENNReal.ofReal (w j₀ j₁) *
          ∫⁻ z, Real.applyENNReal φ (edist z.1 z.2) ∂(γ j₀ j₁) =
        ENNReal.ofReal (w j₀ j₁ * φ (phiWassersteinDist φ (μ₀ j₀).1 (μ₁ j₁).1)) := by
    rw [((isOptimalPhiCoupling_iff φ _ _ _).mp (hγ j₀ j₁)).2,
      phiTransportCost_eq_applyENNReal_phiWassersteinDist hφ
        (hA _ (μ₀ j₀).2) (hA _ (μ₁ j₁).2),
      ← ENNReal.ofReal_mul (hw j₀ j₁)]
  simp_rw [hterm]
  have hnn (j₀ : J₀) :
      0 ≤ ∑ j₁, w j₀ j₁ * φ (phiWassersteinDist φ (μ₀ j₀).1 (μ₁ j₁).1) :=
    Finset.sum_nonneg fun j₁ _ ↦
      mul_nonneg (hw j₀ j₁) (hφ.bijOn.mapsTo (phiWassersteinDist_nonneg φ _ _))
  rw [ENNReal.ofReal_sum_of_nonneg (fun j₀ _ ↦ hnn j₀)]
  refine Finset.sum_congr rfl fun j₀ _ ↦ ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun j₁ _ ↦
    mul_nonneg (hw j₀ j₁) (hφ.bijOn.mapsTo (phiWassersteinDist_nonneg φ _ _))]

/-- Any discrete coupling of finite mixture representations yields an upper bound on
`admissibleMixtureCost`. -/
theorem admissibleMixtureCost_le_of_isDiscreteCoupling {X : Type*} [PseudoMetricSpace X]
    [PolishSpace X] [MeasurableSpace X] [BorelSpace X] {A : Set (Measure X)} {φ : ℝ → ℝ}
    (hφ : Real.IsMatkowskiMinkowski φ) (hA : ∀ μ ∈ A, HasFinitePhiMoment φ μ)
    {ν₀ ν₁ : Measure X} {J₀ J₁ : Type*} [Fintype J₀] [Fintype J₁]
    {lam₀ : J₀ → ℝ} (hlam₀ : IsWeightVec lam₀) {μ₀ : J₀ → A}
    (hν₀ : ν₀ = ∑ j₀, ENNReal.ofReal (lam₀ j₀) • (μ₀ j₀).1)
    {lam₁ : J₁ → ℝ} {μ₁ : J₁ → A}
    (hν₁ : ν₁ = ∑ j₁, ENNReal.ofReal (lam₁ j₁) • (μ₁ j₁).1)
    {w : J₀ → J₁ → ℝ} (hw : IsDiscreteCoupling lam₀ lam₁ w) :
    admissibleMixtureCost A φ ν₀ ν₁ ≤
      ENNReal.ofReal
        (∑ j₀, ∑ j₁, w j₀ j₁ * φ (phiWassersteinDist φ (μ₀ j₀).1 (μ₁ j₁).1)) := by
  have : ∀ j₀, IsProbabilityMeasure (μ₀ j₀).1 := fun j₀ ↦
    ((hasFinitePhiMoment_iff φ _).mp (hA _ (μ₀ j₀).2)).1
  have : ∀ j₁, IsProbabilityMeasure (μ₁ j₁).1 := fun j₁ ↦
    ((hasFinitePhiMoment_iff φ _).mp (hA _ (μ₁ j₁).2)).1
  choose γ_atom hγ_atom using fun j₀ j₁ ↦
    exists_isOptimalPhiCoupling hφ (μ₀ j₀).1 (μ₁ j₁).1
  let γ_star : Measure (X × X) := ∑ j₀, ∑ j₁, ENNReal.ofReal (w j₀ j₁) • γ_atom j₀ j₁
  have hγ_mix : γ_star ∈ mixtureFamily (atomCouplings A) :=
    mixtureFamily_optimalAtomCouplings_subset φ A
      (mem_mixtureFamily_optimalAtomCouplings_of_isOptimalPhiCoupling hlam₀ hw hγ_atom)
  have hγ_coup : IsCoupling γ_star ν₀ ν₁ := by
    rw [hν₀, hν₁]
    exact isCoupling_sum_smul_of_isDiscreteCoupling hw
      fun j₀ j₁ ↦ ((isOptimalPhiCoupling_iff φ _ _ _).mp (hγ_atom j₀ j₁)).1
  rw [admissibleMixtureCost_def]
  refine (iInf₂_le γ_star ⟨hγ_mix, hγ_coup⟩).trans_eq ?_
  exact lintegral_applyENNReal_sum_smul_isOptimalPhiCoupling hφ hA hw.nonneg hγ_atom

/-- Finiteness of `admissibleMixtureCost` for finite mixtures of $\mathcal{P}_\varphi^d(X)$. -/
theorem admissibleMixtureCost_lt_top {X : Type*} [PseudoMetricSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] {A : Set (Measure X)} {φ : ℝ → ℝ}
    (hφ : Real.IsMatkowskiMinkowski φ) (hA : ∀ μ ∈ A, HasFinitePhiMoment φ μ)
    (ν₀ ν₁ : mixtureFamily A) :
    admissibleMixtureCost A φ ν₀.1 ν₁.1 < ⊤ := by
  obtain ⟨J₀, _, μ₀_raw, lam₀, hμ₀, hlam₀, hν₀⟩ := mem_mixtureFamily_iff.mp ν₀.2
  obtain ⟨J₁, _, μ₁_raw, lam₁, hμ₁, hlam₁, hν₁⟩ := mem_mixtureFamily_iff.mp ν₁.2
  let μ₀ : Fin J₀ → A := fun j₀ ↦ ⟨μ₀_raw j₀, hμ₀ j₀⟩
  let μ₁ : Fin J₁ → A := fun j₁ ↦ ⟨μ₁_raw j₁, hμ₁ j₁⟩
  have hle := admissibleMixtureCost_le_of_isDiscreteCoupling hφ hA hlam₀ (μ₀ := μ₀) hν₀
    (μ₁ := μ₁) hν₁ (isDiscreteCoupling_mul hlam₀ hlam₁)
  exact hle.trans_lt ENNReal.ofReal_lt_top

/-- Upper bound `admissibleMixtureDist ≤ discreteMixtureDist` for any representations of `ν₀`
and `ν₁`. -/
theorem admissibleMixtureDist_le_discreteMixtureDist {X : Type*} [PseudoMetricSpace X]
    [PolishSpace X] [MeasurableSpace X] [BorelSpace X] {A : Set (Measure X)} {φ : ℝ → ℝ}
    (hφ : Real.IsMatkowskiMinkowski φ) (hA : ∀ μ ∈ A, HasFinitePhiMoment φ μ)
    {ν₀ ν₁ : Measure X} {J₀ J₁ : Type*} [Fintype J₀] [Fintype J₁]
    {lam₀ : J₀ → ℝ} (hlam₀ : IsWeightVec lam₀) {μ₀ : J₀ → A}
    (hν₀ : ν₀ = ∑ j₀, ENNReal.ofReal (lam₀ j₀) • (μ₀ j₀).1)
    {lam₁ : J₁ → ℝ} (hlam₁ : IsWeightVec lam₁) {μ₁ : J₁ → A}
    (hν₁ : ν₁ = ∑ j₁, ENNReal.ofReal (lam₁ j₁) • (μ₁ j₁).1) :
    admissibleMixtureDist A φ ν₀ ν₁ ≤
      discreteMixtureDist (fun a b : A ↦ phiWassersteinDist φ a.1 b.1) φ lam₀ μ₀ lam₁ μ₁ := by
  obtain ⟨w, hw, _, hd⟩ := exists_isDiscreteCoupling_discreteMixtureDist_eq
    (fun a b : A ↦ phiWassersteinDist φ a.1 b.1) φ hlam₀ hlam₁ μ₀ μ₁
  have hsum_nn : 0 ≤ ∑ j₀, ∑ j₁, w j₀ j₁ * φ (phiWassersteinDist φ (μ₀ j₀).1 (μ₁ j₁).1) :=
    Finset.sum_nonneg fun j₀ _ ↦ Finset.sum_nonneg fun j₁ _ ↦
      mul_nonneg (hw.nonneg j₀ j₁) (hφ.bijOn.mapsTo (phiWassersteinDist_nonneg φ _ _))
  have hcost_le := admissibleMixtureCost_le_of_isDiscreteCoupling hφ hA hlam₀ hν₀ hν₁ hw
  have hinv_le := Real.monotone_invENNReal hφ.bijOn hφ.strictMonoOn hcost_le
  rw [Real.invENNReal_ofReal φ hsum_nn, ← hd] at hinv_le
  have hdist_nn :
      0 ≤ discreteMixtureDist (fun a b : A ↦ phiWassersteinDist φ a.1 b.1) φ lam₀ μ₀ lam₁ μ₁ := by
    rw [hd]
    exact Real.invNonneg_nonneg hφ.bijOn _
  rw [admissibleMixtureDist_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hinv_le).trans_eq
    (ENNReal.toReal_ofReal hdist_nn)

/-- Upper bound `admissibleMixtureDist ≤ mixtureDist` on `mixtureFamily A`. -/
theorem admissibleMixtureDist_le_mixtureDist {X : Type*} [PseudoMetricSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] {A : Set (Measure X)} {φ : ℝ → ℝ}
    (hφ : Real.IsMatkowskiMinkowski φ) (hA : ∀ μ ∈ A, HasFinitePhiMoment φ μ)
    (ν₀ ν₁ : mixtureFamily A) :
    admissibleMixtureDist A φ ν₀.1 ν₁.1 ≤
      mixtureDist A (fun a b : A ↦ phiWassersteinDist φ a.1 b.1) φ ν₀ ν₁ := by
  rw [mixtureDist_def]
  dsimp only
  let h₀ := mem_mixtureFamily_iff.mp ν₀.2
  let h₁ := mem_mixtureFamily_iff.mp ν₁.2
  have hs₀ := h₀.choose_spec.choose_spec.choose_spec.choose_spec
  have hs₁ := h₁.choose_spec.choose_spec.choose_spec.choose_spec
  exact admissibleMixtureDist_le_discreteMixtureDist hφ hA hs₀.2.1 hs₀.2.2 hs₁.2.1 hs₁.2.2

end UpperBound

/-! ### 3. Lower Bound and Coupling Decomposition -/

section LowerBound

/-- Finite set of distinct atoms carrying strictly positive mixture weight in `(lam, μ)`. -/
def posAtoms {ι α : Type*} [Fintype ι] [DecidableEq α]
    (lam : ι → ℝ) (μ : ι → α) : Finset α :=
  (Finset.univ.filter fun j ↦ 0 < lam j).image μ

/-- Definitional equation for `posAtoms`. -/
theorem posAtoms_def {ι α : Type*} [Fintype ι] [DecidableEq α] (lam : ι → ℝ) :
    posAtoms lam = fun μ : ι → α ↦ (Finset.univ.filter fun j ↦ 0 < lam j).image μ := by
  rfl

/-- Unfolding equation for `posAtoms`. -/
@[simp, grind =]
theorem posAtoms_apply {ι α : Type*} [Fintype ι] [DecidableEq α]
    (lam : ι → ℝ) (μ : ι → α) :
    posAtoms lam μ = (Finset.univ.filter fun j ↦ 0 < lam j).image μ := by
  rfl

/-- Sum of mixture weights over all indices mapped to atom `a`. -/
def mergedWeight {ι α : Type*} [Fintype ι] [DecidableEq α]
    (lam : ι → ℝ) (μ : ι → α) (a : α) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j ↦ μ j = a), lam j

/-- Definitional equation for `mergedWeight`. -/
theorem mergedWeight_def {ι α : Type*} [Fintype ι] [DecidableEq α]
    (lam : ι → ℝ) (μ : ι → α) :
    mergedWeight lam μ = fun a ↦ ∑ j ∈ Finset.univ.filter (fun j ↦ μ j = a), lam j := by
  rfl

/-- Unfolding equation for `mergedWeight`. -/
@[simp, grind =]
theorem mergedWeight_apply {ι α : Type*} [Fintype ι] [DecidableEq α]
    (lam : ι → ℝ) (μ : ι → α) (a : α) :
    mergedWeight lam μ a = ∑ j ∈ Finset.univ.filter (fun j ↦ μ j = a), lam j := by
  rfl

/-- Any index whose atom does not lie in `posAtoms lam μ` carries weight `0`. -/
theorem lam_eq_zero_of_notMem_posAtoms {ι α : Type*} [Fintype ι] [DecidableEq α]
    {lam : ι → ℝ} (hlam : IsWeightVec lam) {μ : ι → α} {j : ι}
    (hj : μ j ∉ posAtoms lam μ) : lam j = 0 :=
  le_antisymm (not_lt.mp fun hp ↦ hj (posAtoms_apply lam μ ▸ Finset.mem_image.mpr
    ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hp⟩, rfl⟩)) (hlam.nonneg j)

/-- Every atom in `posAtoms lam μ` has strictly positive merged weight. -/
theorem mergedWeight_pos {ι α : Type*} [Fintype ι] [DecidableEq α]
    {lam : ι → ℝ} (hlam : IsWeightVec lam) {μ : ι → α} {a : α}
    (ha : a ∈ posAtoms lam μ) : 0 < mergedWeight lam μ a := by
  rw [posAtoms_apply] at ha
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ha
  rw [mergedWeight_apply]
  exact lt_of_lt_of_le (Finset.mem_filter.mp hj).2
    (Finset.single_le_sum (fun i _ ↦ hlam.nonneg i)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩))

/-- Decomposes a finite sum over `ι` into fibers over `posAtoms lam μ` whenever `F` vanishes off
the positive-weight support. -/
theorem sum_posAtoms_fiber {ι α M : Type*} [Fintype ι] [DecidableEq α]
    [AddCommMonoid M] (lam : ι → ℝ) (μ : ι → α) (F : ι → M)
    (hzero : ∀ j, μ j ∉ posAtoms lam μ → F j = 0) :
    (∑ a : posAtoms lam μ, ∑ j ∈ Finset.univ.filter (fun j ↦ μ j = a.1), F j) =
      ∑ j : ι, F j := by
  classical
  rw [Finset.univ_eq_attach, Finset.sum_attach (posAtoms lam μ)
    (fun a ↦ ∑ j ∈ Finset.univ.filter (fun j ↦ μ j = a), F j), ← Finset.sum_biUnion]
  · refine Finset.sum_subset (Finset.subset_univ _) fun j _ hnot ↦ hzero j fun hm ↦
      hnot (Finset.mem_biUnion.mpr ⟨μ j, hm, Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩⟩)
  · intro a _ b _ hab
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro j hja hjb
    exact hab ((Finset.mem_filter.mp hja).2.symm.trans (Finset.mem_filter.mp hjb).2)

/-- Conditional weights `lam j / mergedWeight lam μ a` sum to `1` over the fiber of any
positive-weight atom `a`. -/
theorem sum_div_mergedWeight_eq_one {ι α : Type*} [Fintype ι] [DecidableEq α]
    {lam : ι → ℝ} (hlam : IsWeightVec lam) {μ : ι → α} {a : α}
    (ha : a ∈ posAtoms lam μ) :
    (∑ j ∈ Finset.univ.filter (fun j ↦ μ j = a), lam j / mergedWeight lam μ a) = 1 := by
  rw [← Finset.sum_div, ← mergedWeight_apply, div_self (mergedWeight_pos hlam ha).ne']

/-- Restricting `mergedWeight lam μ` to `posAtoms lam μ` yields a strictly positive weight vector
`IsPosWeightVec`. -/
theorem isPosWeightVec_mergedWeight {ι α : Type*} [Fintype ι] [DecidableEq α]
    {lam : ι → ℝ} (hlam : IsWeightVec lam) (μ : ι → α) :
    IsPosWeightVec (fun a : posAtoms lam μ ↦ mergedWeight lam μ a.1) := by
  rw [isPosWeightVec_iff]
  refine ⟨fun a ↦ mergedWeight_pos hlam a.2, ?_⟩
  simp only [mergedWeight_apply]
  rw [sum_posAtoms_fiber lam μ lam (fun _ hj ↦ lam_eq_zero_of_notMem_posAtoms hlam hj)]
  exact hlam.sum_eq_one

/-- Reindexing a finite mixture by its merged positive-weight atoms preserves the mixture
measure. -/
theorem sum_smul_mergedWeight_eq {Ω ι α : Type*} [MeasurableSpace Ω] [Fintype ι]
    [DecidableEq α] {lam : ι → ℝ} (hlam : IsWeightVec lam) (μ : ι → α)
    (g : α → Measure Ω) :
    (∑ a : posAtoms lam μ, ENNReal.ofReal (mergedWeight lam μ a.1) • g a.1) =
      ∑ j : ι, ENNReal.ofReal (lam j) • g (μ j) := by
  have hpart : ∀ a : posAtoms lam μ,
      ENNReal.ofReal (mergedWeight lam μ a.1) • g a.1 =
        ∑ j ∈ Finset.univ.filter (fun j ↦ μ j = a.1), ENNReal.ofReal (lam j) • g (μ j) := by
    intro a
    rw [mergedWeight_apply, ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ hlam.nonneg j),
      Finset.sum_smul]
    exact Finset.sum_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2]
  rw [Finset.sum_congr rfl fun a _ ↦ hpart a]
  exact sum_posAtoms_fiber lam μ (fun j ↦ ENNReal.ofReal (lam j) • g (μ j))
    (fun j hj ↦ by simp [lam_eq_zero_of_notMem_posAtoms hlam hj])

/-- Every element of `mixtureFamily B` admits a representation with strictly positive weights
`IsPosWeightVec`. -/
theorem exists_isPosWeightVec_of_mem_mixtureFamily {Ω : Type*} [MeasurableSpace Ω]
    {B : Set (Measure Ω)} {γ : Measure Ω} (hγ : γ ∈ mixtureFamily B) :
    ∃ (J : ℕ) (_ : NeZero J) (γ_pos : Fin J → Measure Ω) (lam : Fin J → ℝ),
      (∀ j, γ_pos j ∈ B) ∧ IsPosWeightVec lam ∧
        γ = ∑ j, ENNReal.ofReal (lam j) • γ_pos j := by
  classical
  obtain ⟨J₀, _, γ₀, lam₀, hγ₀, hlam₀, rfl⟩ := mem_mixtureFamily_iff.mp hγ
  let P : Finset (Fin J₀) := Finset.univ.filter fun j ↦ 0 < lam₀ j
  have hP_ne : P.Nonempty := by
    by_contra h_empty
    rw [Finset.not_nonempty_iff_eq_empty] at h_empty
    have hzero : ∀ j : Fin J₀, lam₀ j = 0 := fun j ↦
      le_antisymm (not_lt.mp fun hp ↦
        (h_empty ▸ Finset.notMem_empty j) (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hp⟩))
        (hlam₀.nonneg j)
    linarith [hlam₀.sum_eq_one, Finset.sum_eq_zero (s := Finset.univ) fun j _ ↦ hzero j]
  have hpos_card : 0 < Fintype.card P := Fintype.card_pos_iff.mpr hP_ne.coe_sort
  let e : Fin (Fintype.card P) ≃ P := (Fintype.equivFin P).symm
  refine ⟨Fintype.card P, ⟨hpos_card.ne'⟩, fun k ↦ γ₀ (e k).1, fun k ↦ lam₀ (e k).1,
    fun k ↦ hγ₀ _, ?_, ?_⟩
  · rw [isPosWeightVec_iff]
    refine ⟨fun k ↦ (Finset.mem_filter.mp (e k).2).2, ?_⟩
    rw [e.sum_comp (fun p : P ↦ lam₀ p.1), Finset.sum_coe_sort P lam₀]
    have hsub : ∑ j ∈ P, lam₀ j = ∑ j, lam₀ j :=
      Finset.sum_subset (Finset.filter_subset _ _) fun j _ hnot ↦
        le_antisymm (not_lt.mp fun hp ↦
          hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hp⟩)) (hlam₀.nonneg j)
    rw [hsub, hlam₀.sum_eq_one]
  · rw [e.sum_comp (fun p : P ↦ ENNReal.ofReal (lam₀ p.1) • γ₀ p.1),
      Finset.sum_coe_sort P (fun j ↦ ENNReal.ofReal (lam₀ j) • γ₀ j)]
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun j _ hnot ↦ ?_).symm
    have hj0 : lam₀ j = 0 :=
      le_antisymm (not_lt.mp fun hp ↦
        hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hp⟩)) (hlam₀.nonneg j)
    simp [hj0]

/-- Under mixture identifiability, matching a positive-weight mixture against an injective
positive-weight representation induces an assignment `f : Fin J → Fin J₀` matching atoms and fiber
weights. -/
theorem exists_map_of_sum_smul_eq_posInj {X : Type*} [MeasurableSpace X]
    {A : Set (Measure X)} (hId : IsIdentifiableMixtureFamily A)
    {J J₀ : ℕ} {lam : Fin J → ℝ} (hp : IsPosWeightVec lam) {a : Fin J → A}
    {lam₀ : Fin J₀ → ℝ} (hp₀ : IsPosWeightVec lam₀) {μ₀ : Fin J₀ → A}
    (hinj₀ : Function.Injective (fun j₀ ↦ (μ₀ j₀).1))
    (hmix : (∑ j, ENNReal.ofReal (lam j) • (a j).1) =
      ∑ j₀, ENNReal.ofReal (lam₀ j₀) • (μ₀ j₀).1) :
    ∃ f : Fin J → Fin J₀,
      (∀ j, a j = μ₀ (f j)) ∧
      (∀ j₀, ∑ j ∈ Finset.univ.filter (fun j ↦ f j = j₀), lam j = lam₀ j₀) := by
  classical
  have hS_pos := isPosWeightVec_mergedWeight hp.isWeightVec a
  let eS : Fin (Fintype.card (posAtoms lam a)) ≃ posAtoms lam a := (Fintype.equivFin _).symm
  have hsum_fin :
      (∑ k, ENNReal.ofReal (mergedWeight lam a (eS k).1) • ((eS k).1 : Measure X)) =
        ∑ j₀, ENNReal.ofReal (lam₀ j₀) • (μ₀ j₀).1 := by
    rw [eS.sum_comp (fun x : posAtoms lam a ↦ ENNReal.ofReal (mergedWeight lam a x.1) • x.1.1),
      sum_smul_mergedWeight_eq hp.isWeightVec a Subtype.val, hmix]
  have hwt_fin : IsWeightVec (fun k ↦ mergedWeight lam a (eS k).1) :=
    ⟨fun k ↦ (hS_pos.pos (eS k)).le, by
      rw [eS.sum_comp (fun x : posAtoms lam a ↦ mergedWeight lam a x.1)]
      exact hS_pos.sum_eq_one⟩
  obtain ⟨_, e, he⟩ := hId.eq_card_and_equiv_of_isWeightVec
    (fun _ _ h ↦ eS.injective (Subtype.ext (Subtype.ext h))) (fun k ↦ (eS k).1.2)
    hinj₀ (fun j₀ ↦ (μ₀ j₀).2)
    hwt_fin (fun k ↦ hS_pos.pos (eS k)) hp₀.isWeightVec hp₀.pos hsum_fin
  have ha_mem (j : Fin J) : a j ∈ posAtoms lam a :=
    posAtoms_apply lam a ▸
      Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hp.pos j⟩, rfl⟩
  let f : Fin J → Fin J₀ := fun j ↦ e (eS.symm ⟨a j, ha_mem j⟩)
  refine ⟨f, fun j ↦ ?_, fun j₀ ↦ ?_⟩
  · have h1 := (he (eS.symm ⟨a j, ha_mem j⟩)).1
    have h2 : ((eS (eS.symm ⟨a j, ha_mem j⟩)).1 : Measure X) = (a j).1 := by
      simp
    exact Subtype.ext (h1.trans h2).symm
  · let x : posAtoms lam a := eS (e.symm j₀)
    have hflt : Finset.univ.filter (fun j ↦ f j = j₀) =
        Finset.univ.filter (fun j ↦ a j = x.1) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, f, x]
      constructor
      · intro hfj
        have h1 : eS.symm ⟨a j, ha_mem j⟩ = e.symm j₀ :=
          e.injective (hfj.trans (e.apply_symm_apply j₀).symm)
        simpa using congrArg (fun k ↦ (eS k).1) h1
      · intro hax
        have h1 : (⟨a j, ha_mem j⟩ : posAtoms lam a) = x := Subtype.ext hax
        rw [h1, show eS.symm x = e.symm j₀ from eS.symm_apply_apply _, e.apply_symm_apply]
    rw [hflt, ← mergedWeight_apply]
    exact (he (e.symm j₀)).2.symm.trans (congrArg lam₀ (e.apply_symm_apply j₀))

/-- Every `ν : mixtureFamily A` admits a strictly positive, injective finite representation. -/
theorem exists_posInjRepr_of_mem_mixtureFamily {Ω : Type*} [MeasurableSpace Ω]
    {A : Set (Measure Ω)} (ν : mixtureFamily A) :
    ∃ (J : ℕ) (_ : NeZero J) (lam : Fin J → ℝ) (μ : Fin J → A),
      IsPosWeightVec lam ∧ Function.Injective (fun j ↦ (μ j).1) ∧
        ν.1 = ∑ j, ENNReal.ofReal (lam j) • (μ j).1 := by
  classical
  obtain ⟨J₀, _, μ₀_raw, lam₀, hμ₀, hlam₀, hν_eq⟩ := mem_mixtureFamily_iff.mp ν.2
  let μ₀ : Fin J₀ → A := fun j ↦ ⟨μ₀_raw j, hμ₀ j⟩
  have hp := isPosWeightVec_mergedWeight hlam₀ μ₀
  have hpos_card : 0 < Fintype.card (posAtoms lam₀ μ₀) :=
    Fintype.card_pos_iff.mpr hp.isWeightVec.nonempty
  let e : Fin (Fintype.card (posAtoms lam₀ μ₀)) ≃ posAtoms lam₀ μ₀ :=
    (Fintype.equivFin _).symm
  refine ⟨Fintype.card (posAtoms lam₀ μ₀), ⟨hpos_card.ne'⟩,
    fun k ↦ mergedWeight lam₀ μ₀ (e k).1, fun k ↦ (e k).1, ?_,
    fun k₁ k₂ h ↦ e.injective (Subtype.ext (Subtype.ext h)), ?_⟩
  · rw [isPosWeightVec_iff]
    exact ⟨fun k ↦ hp.pos (e k), by
      rw [e.sum_comp (fun a : posAtoms lam₀ μ₀ ↦ mergedWeight lam₀ μ₀ a.1)]
      exact hp.sum_eq_one⟩
  · rw [e.sum_comp (fun a : posAtoms lam₀ μ₀ ↦
        ENNReal.ofReal (mergedWeight lam₀ μ₀ a.1) • (a.1 : Measure Ω)),
      sum_smul_mergedWeight_eq hlam₀ μ₀ Subtype.val, hν_eq]

/-- **Coupling decomposition lemma**: under mixture identifiability, every admissible coupling
`γ ∈ mixtureFamily (atomCouplings A)` with marginals `(ν₀, ν₁)` decomposes as a mixture
`γ = ∑ j₀, ∑ j₁, ENNReal.ofReal (w' j₀ j₁) • γ' j₀ j₁` over some discrete coupling `w'` of
`(lam₀, lam₁)` and pairwise couplings `γ' j₀ j₁` of `(μ₀ j₀, μ₁ j₁)` (which are optimal whenever
`w' j₀ j₁ = 0`). -/
theorem exists_coupling_decomposition_of_mem_mixtureFamily {X : Type*} [PseudoEMetricSpace X]
    [PolishSpace X] [MeasurableSpace X] [BorelSpace X] {A : Set (Measure X)}
    (hId : IsIdentifiableMixtureFamily A) {φ : ℝ → ℝ} (hφ : Real.IsMatkowskiMinkowski φ)
    (hA : ∀ μ ∈ A, IsProbabilityMeasure μ)
    {ν₀ ν₁ : Measure X} {J₀ J₁ : ℕ}
    {lam₀ : Fin J₀ → ℝ} (hp₀ : IsPosWeightVec lam₀) {μ₀ : Fin J₀ → A}
    (hinj₀ : Function.Injective (fun j₀ ↦ (μ₀ j₀).1))
    (hν₀ : ν₀ = ∑ j₀, ENNReal.ofReal (lam₀ j₀) • (μ₀ j₀).1)
    {lam₁ : Fin J₁ → ℝ} (hp₁ : IsPosWeightVec lam₁) {μ₁ : Fin J₁ → A}
    (hinj₁ : Function.Injective (fun j₁ ↦ (μ₁ j₁).1))
    (hν₁ : ν₁ = ∑ j₁, ENNReal.ofReal (lam₁ j₁) • (μ₁ j₁).1)
    {γ : Measure (X × X)} (hγ_mix : γ ∈ mixtureFamily (atomCouplings A))
    (hγ_coup : IsCoupling γ ν₀ ν₁) :
    ∃ (w' : Fin J₀ → Fin J₁ → ℝ) (γ' : Fin J₀ → Fin J₁ → Measure (X × X)),
      IsDiscreteCoupling lam₀ lam₁ w' ∧
      (∀ j₀ j₁, IsCoupling (γ' j₀ j₁) (μ₀ j₀).1 (μ₁ j₁).1) ∧
      (∀ j₀ j₁, w' j₀ j₁ = 0 → IsOptimalPhiCoupling φ (γ' j₀ j₁) (μ₀ j₀).1 (μ₁ j₁).1) ∧
      γ = ∑ j₀, ∑ j₁, ENNReal.ofReal (w' j₀ j₁) • γ' j₀ j₁ := by
  classical
  obtain ⟨J, _, γ_pos, lam, hγ_atom, hp, hγ_eq⟩ :=
    exists_isPosWeightVec_of_mem_mixtureFamily hγ_mix
  choose a₀ ha₀ a₁ ha₁ hγ_pos_coup using fun j ↦ mem_atomCouplings_iff.mp (hγ_atom j)
  let a₀A : Fin J → A := fun j ↦ ⟨a₀ j, ha₀ j⟩
  let a₁A : Fin J → A := fun j ↦ ⟨a₁ j, ha₁ j⟩
  have hmix₀ : (∑ j, ENNReal.ofReal (lam j) • (a₀A j).1) =
      ∑ j₀, ENNReal.ofReal (lam₀ j₀) • (μ₀ j₀).1 := by
    rw [← hν₀, ← hγ_coup.fst_eq, hγ_eq, fst_finset_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [fst_smul, (hγ_pos_coup j).fst_eq]
  have hmix₁ : (∑ j, ENNReal.ofReal (lam j) • (a₁A j).1) =
      ∑ j₁, ENNReal.ofReal (lam₁ j₁) • (μ₁ j₁).1 := by
    rw [← hν₁, ← hγ_coup.snd_eq, hγ_eq, snd_finset_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [snd_smul, (hγ_pos_coup j).snd_eq]
  obtain ⟨f₀, hf₀_eq, hf₀_sum⟩ := exists_map_of_sum_smul_eq_posInj hId hp hp₀ hinj₀ hmix₀
  obtain ⟨f₁, hf₁_eq, hf₁_sum⟩ := exists_map_of_sum_smul_eq_posInj hId hp hp₁ hinj₁ hmix₁
  let Λ : Fin J₀ → Fin J₁ → Finset (Fin J) :=
    fun j₀ j₁ ↦ Finset.univ.filter fun j ↦ f₀ j = j₀ ∧ f₁ j = j₁
  let w' : Fin J₀ → Fin J₁ → ℝ := fun j₀ j₁ ↦ ∑ j ∈ Λ j₀ j₁, lam j
  have hw'_nonneg : ∀ j₀ j₁, 0 ≤ w' j₀ j₁ := fun j₀ j₁ ↦
    Finset.sum_nonneg fun j _ ↦ (hp.pos j).le
  have hrow_part : ∀ j₀, (∑ j₁, ∑ j ∈ Λ j₀ j₁, lam j) =
      ∑ j ∈ Finset.univ.filter (fun j ↦ f₀ j = j₀), lam j := fun j₀ ↦ by
    rw [← Finset.sum_biUnion]
    · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext j
      simp only [Λ, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
      exact ⟨fun ⟨_, h, _⟩ ↦ h, fun h ↦ ⟨f₁ j, h, rfl⟩⟩
    · intro j₁ _ j₁' _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro j hj hj'
      exact hne ((Finset.mem_filter.mp hj).2.2.symm.trans (Finset.mem_filter.mp hj').2.2)
  have hcol_part : ∀ j₁, (∑ j₀, ∑ j ∈ Λ j₀ j₁, lam j) =
      ∑ j ∈ Finset.univ.filter (fun j ↦ f₁ j = j₁), lam j := fun j₁ ↦ by
    rw [← Finset.sum_biUnion]
    · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext j
      simp only [Λ, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
      exact ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨f₀ j, rfl, h⟩⟩
    · intro j₀ _ j₀' _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro j hj hj'
      exact hne ((Finset.mem_filter.mp hj).2.1.symm.trans (Finset.mem_filter.mp hj').2.1)
  have hw' : IsDiscreteCoupling lam₀ lam₁ w' :=
    ⟨hw'_nonneg, fun j₀ ↦ (hrow_part j₀).trans (hf₀_sum j₀),
      fun j₁ ↦ (hcol_part j₁).trans (hf₁_sum j₁)⟩
  have : ∀ j₀, IsProbabilityMeasure (μ₀ j₀).1 := fun j₀ ↦ hA _ (μ₀ j₀).2
  have : ∀ j₁, IsProbabilityMeasure (μ₁ j₁).1 := fun j₁ ↦ hA _ (μ₁ j₁).2
  choose γ_opt hγ_opt using fun j₀ j₁ ↦ exists_isOptimalPhiCoupling hφ (μ₀ j₀).1 (μ₁ j₁).1
  let γ' : Fin J₀ → Fin J₁ → Measure (X × X) := fun j₀ j₁ ↦
    if 0 < w' j₀ j₁ then
      (ENNReal.ofReal (w' j₀ j₁))⁻¹ • ∑ j ∈ Λ j₀ j₁, ENNReal.ofReal (lam j) • γ_pos j
    else γ_opt j₀ j₁
  refine ⟨w', γ', hw', fun j₀ j₁ ↦ ?_, fun j₀ j₁ hw0 ↦ ?_, ?_⟩
  · dsimp only [γ']
    split_ifs with hpos
    · have hne0 : ENNReal.ofReal (w' j₀ j₁) ≠ 0 := (ENNReal.ofReal_pos.mpr hpos).ne'
      constructor
      · rw [fst_smul, fst_finset_sum]
        have hterms : ∀ j ∈ Λ j₀ j₁, (ENNReal.ofReal (lam j) • γ_pos j).fst =
            ENNReal.ofReal (lam j) • (μ₀ j₀).1 := fun j hj ↦ by
          rw [fst_smul, (hγ_pos_coup j).fst_eq, show a₀ j = (a₀A j).1 from rfl, hf₀_eq j,
            (Finset.mem_filter.mp hj).2.1]
        rw [Finset.sum_congr rfl hterms, ← Finset.sum_smul,
          ← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ (hp.pos j).le),
          smul_smul, ENNReal.inv_mul_cancel hne0 ENNReal.ofReal_ne_top, one_smul]
      · rw [snd_smul, snd_finset_sum]
        have hterms : ∀ j ∈ Λ j₀ j₁, (ENNReal.ofReal (lam j) • γ_pos j).snd =
            ENNReal.ofReal (lam j) • (μ₁ j₁).1 := fun j hj ↦ by
          rw [snd_smul, (hγ_pos_coup j).snd_eq, show a₁ j = (a₁A j).1 from rfl, hf₁_eq j,
            (Finset.mem_filter.mp hj).2.2]
        rw [Finset.sum_congr rfl hterms, ← Finset.sum_smul,
          ← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ (hp.pos j).le),
          smul_smul, ENNReal.inv_mul_cancel hne0 ENNReal.ofReal_ne_top, one_smul]
    · exact ((isOptimalPhiCoupling_iff φ _ _ _).mp (hγ_opt j₀ j₁)).1
  · simp only [γ', hw0, lt_self_iff_false, ↓reduceIte]
    exact hγ_opt j₀ j₁
  · have hcell (j₀ : Fin J₀) (j₁ : Fin J₁) :
        ENNReal.ofReal (w' j₀ j₁) • γ' j₀ j₁ =
          ∑ j ∈ Λ j₀ j₁, ENNReal.ofReal (lam j) • γ_pos j := by
      dsimp only [γ']
      split_ifs with hpos
      · have hne0 : ENNReal.ofReal (w' j₀ j₁) ≠ 0 := (ENNReal.ofReal_pos.mpr hpos).ne'
        rw [smul_smul, ENNReal.mul_inv_cancel hne0 ENNReal.ofReal_ne_top, one_smul]
      · have hw0 : w' j₀ j₁ = 0 := le_antisymm (not_lt.mp hpos) (hw'_nonneg j₀ j₁)
        have hΛ_empty : Λ j₀ j₁ = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro j hj
          have hle : lam j ≤ w' j₀ j₁ :=
            Finset.single_le_sum (fun i _ ↦ (hp.pos i).le) hj
          linarith [hp.pos j, hw0]
        simp [hw0, hΛ_empty]
    simp_rw [hcell]
    rw [hγ_eq, ← Fintype.sum_prod_type'
      (fun j₀ j₁ ↦ ∑ j ∈ Λ j₀ j₁, ENNReal.ofReal (lam j) • γ_pos j)]
    have hdisj :
        (↑(Finset.univ : Finset (Fin J₀ × Fin J₁)) : Set (Fin J₀ × Fin J₁)).PairwiseDisjoint
          (fun p ↦ Λ p.1 p.2) := by
      intro p _ q _ hpq
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro j hjp hjq
      exact hpq (Prod.ext
        ((Finset.mem_filter.mp hjp).2.1.symm.trans (Finset.mem_filter.mp hjq).2.1)
        ((Finset.mem_filter.mp hjp).2.2.symm.trans (Finset.mem_filter.mp hjq).2.2))
    rw [← Finset.sum_biUnion hdisj]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext j
    simp only [Λ, Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and, true_iff]
    exact ⟨(f₀ j, f₁ j), rfl, rfl⟩

/-- Lower bound on the $\varphi$-transport integral of any admissible coupling in
`mixtureFamily (atomCouplings A)` in terms of `discreteMixtureDist`. -/
theorem discreteMixtureDist_le_lintegral_of_mem_mixtureFamily {X : Type*}
    [PseudoMetricSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    {A : Set (Measure X)} (hId : IsIdentifiableMixtureFamily A) {φ : ℝ → ℝ}
    (hφ : Real.IsMatkowskiMinkowski φ) (hA : ∀ μ ∈ A, HasFinitePhiMoment φ μ)
    {ν₀ ν₁ : Measure X} {J₀ J₁ : ℕ}
    {lam₀ : Fin J₀ → ℝ} (hp₀ : IsPosWeightVec lam₀) {μ₀ : Fin J₀ → A}
    (hinj₀ : Function.Injective (fun j₀ ↦ (μ₀ j₀).1))
    (hν₀ : ν₀ = ∑ j₀, ENNReal.ofReal (lam₀ j₀) • (μ₀ j₀).1)
    {lam₁ : Fin J₁ → ℝ} (hp₁ : IsPosWeightVec lam₁) {μ₁ : Fin J₁ → A}
    (hinj₁ : Function.Injective (fun j₁ ↦ (μ₁ j₁).1))
    (hν₁ : ν₁ = ∑ j₁, ENNReal.ofReal (lam₁ j₁) • (μ₁ j₁).1)
    {γ : Measure (X × X)} (hγ_mix : γ ∈ mixtureFamily (atomCouplings A))
    (hγ_coup : IsCoupling γ ν₀ ν₁) :
    ENNReal.ofReal
        (φ (discreteMixtureDist (fun a b : A ↦ phiWassersteinDist φ a.1 b.1)
          φ lam₀ μ₀ lam₁ μ₁)) ≤
      ∫⁻ z, Real.applyENNReal φ (edist z.1 z.2) ∂γ := by
  obtain ⟨w', γ', hw', hγ'_coup, _, hγ_eq⟩ :=
    exists_coupling_decomposition_of_mem_mixtureFamily hId hφ
      (fun μ hμ ↦ ((hasFinitePhiMoment_iff φ μ).mp (hA μ hμ)).1)
      hp₀ hinj₀ hν₀ hp₁ hinj₁ hν₁ hγ_mix hγ_coup
  have hdisc := discreteMixtureDist_le_of_isDiscreteCoupling hφ
    (fun a b : A ↦ phiWassersteinDist_nonneg φ a.1 b.1)
    hp₀.isWeightVec hp₁.isWeightVec μ₀ μ₁ hw'
  have hsum_nn : 0 ≤ ∑ j₀, ∑ j₁, w' j₀ j₁ * φ (phiWassersteinDist φ (μ₀ j₀).1 (μ₁ j₁).1) :=
    Finset.sum_nonneg fun j₀ _ ↦ Finset.sum_nonneg fun j₁ _ ↦
      mul_nonneg (hw'.nonneg j₀ j₁) (hφ.bijOn.mapsTo (phiWassersteinDist_nonneg φ _ _))
  have hdist_nn :
      0 ≤ discreteMixtureDist (fun a b : A ↦ phiWassersteinDist φ a.1 b.1) φ lam₀ μ₀ lam₁ μ₁ := by
    rw [discreteMixtureDist_def]
    exact Real.invNonneg_nonneg hφ.bijOn _
  have hphi_le :
      φ (discreteMixtureDist (fun a b : A ↦ phiWassersteinDist φ a.1 b.1)
          φ lam₀ μ₀ lam₁ μ₁) ≤
        ∑ j₀, ∑ j₁, w' j₀ j₁ * φ (phiWassersteinDist φ (μ₀ j₀).1 (μ₁ j₁).1) := by
    calc
      φ (discreteMixtureDist (fun a b : A ↦ phiWassersteinDist φ a.1 b.1)
          φ lam₀ μ₀ lam₁ μ₁)
          ≤ φ (Real.invNonneg φ
              (∑ j₀, ∑ j₁, w' j₀ j₁ * φ (phiWassersteinDist φ (μ₀ j₀).1 (μ₁ j₁).1))) :=
            hφ.monotoneOn hdist_nn (Real.invNonneg_nonneg hφ.bijOn _) hdisc
      _ = ∑ j₀, ∑ j₁, w' j₀ j₁ * φ (phiWassersteinDist φ (μ₀ j₀).1 (μ₁ j₁).1) :=
            Real.apply_invNonneg hφ.bijOn hsum_nn
  calc
    ENNReal.ofReal
        (φ (discreteMixtureDist (fun a b : A ↦ phiWassersteinDist φ a.1 b.1)
          φ lam₀ μ₀ lam₁ μ₁))
        ≤ ENNReal.ofReal
            (∑ j₀, ∑ j₁, w' j₀ j₁ * φ (phiWassersteinDist φ (μ₀ j₀).1 (μ₁ j₁).1)) :=
          ENNReal.ofReal_le_ofReal hphi_le
    _ = ∑ j₀, ∑ j₁, ENNReal.ofReal (w' j₀ j₁) *
          ENNReal.ofReal (φ (phiWassersteinDist φ (μ₀ j₀).1 (μ₁ j₁).1)) := by
          rw [ENNReal.ofReal_sum_of_nonneg (fun j₀ _ ↦ Finset.sum_nonneg fun j₁ _ ↦
            mul_nonneg (hw'.nonneg j₀ j₁) (hφ.bijOn.mapsTo (phiWassersteinDist_nonneg φ _ _)))]
          refine Finset.sum_congr rfl fun j₀ _ ↦ ?_
          rw [ENNReal.ofReal_sum_of_nonneg fun j₁ _ ↦
            mul_nonneg (hw'.nonneg j₀ j₁) (hφ.bijOn.mapsTo (phiWassersteinDist_nonneg φ _ _))]
          refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
          rw [ENNReal.ofReal_mul (hw'.nonneg j₀ j₁)]
    _ ≤ ∑ j₀, ∑ j₁, ENNReal.ofReal (w' j₀ j₁) *
          ∫⁻ z, Real.applyENNReal φ (edist z.1 z.2) ∂(γ' j₀ j₁) := by
          refine Finset.sum_le_sum fun j₀ _ ↦ Finset.sum_le_sum fun j₁ _ ↦ ?_
          gcongr
          rw [← phiTransportCost_eq_applyENNReal_phiWassersteinDist hφ
            (hA _ (μ₀ j₀).2) (hA _ (μ₁ j₁).2), phiTransportCost_def]
          exact iInf₂_le (γ' j₀ j₁) (hγ'_coup j₀ j₁)
    _ = ∫⁻ z, Real.applyENNReal φ (edist z.1 z.2) ∂γ := by
          conv_rhs => rw [hγ_eq]
          simp_rw [lintegral_finsetSum_measure, lintegral_smul_measure, smul_eq_mul]

/-- Lower bound `mixtureDist ≤ admissibleMixtureDist` under mixture identifiability. -/
theorem mixtureDist_le_admissibleMixtureDist {X : Type*} [PseudoMetricSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] {A : Set (Measure X)}
    (hId : IsIdentifiableMixtureFamily A) {φ : ℝ → ℝ} (hφ : Real.IsMatkowskiMinkowski φ)
    (hA : ∀ μ ∈ A, HasFinitePhiMoment φ μ) (ν₀ ν₁ : mixtureFamily A) :
    mixtureDist A (fun a b : A ↦ phiWassersteinDist φ a.1 b.1) φ ν₀ ν₁ ≤
      admissibleMixtureDist A φ ν₀.1 ν₁.1 := by
  obtain ⟨J₀, _, lam₀, μ₀, hp₀, hinj₀, hν₀⟩ := exists_posInjRepr_of_mem_mixtureFamily ν₀
  obtain ⟨J₁, _, lam₁, μ₁, hp₁, hinj₁, hν₁⟩ := exists_posInjRepr_of_mem_mixtureFamily ν₁
  have hmix_eq := mixtureDist_eq_discreteMixtureDist hId
    (fun a b : A ↦ phiWassersteinDist φ a.1 b.1) φ ν₀ ν₁
    hp₀.isWeightVec hν₀ hp₁.isWeightVec hν₁
  have hcost_lb :
      ENNReal.ofReal
          (φ (mixtureDist A (fun a b : A ↦ phiWassersteinDist φ a.1 b.1) φ ν₀ ν₁)) ≤
        admissibleMixtureCost A φ ν₀.1 ν₁.1 := by
    rw [admissibleMixtureCost_def]
    refine le_iInf₂ fun γ ⟨hγ_mix, hγ_coup⟩ ↦ ?_
    rw [hmix_eq]
    exact discreteMixtureDist_le_lintegral_of_mem_mixtureFamily hId hφ hA
      hp₀ hinj₀ hν₀ hp₁ hinj₁ hν₁ hγ_mix hγ_coup
  have hinv_le := Real.monotone_invENNReal hφ.bijOn hφ.strictMonoOn hcost_lb
  have hmix_nn :
      0 ≤ mixtureDist A (fun a b : A ↦ phiWassersteinDist φ a.1 b.1) φ ν₀ ν₁ :=
    mixtureDist_nonneg _ hφ ν₀ ν₁
  rw [Real.invENNReal_ofReal φ (hφ.bijOn.mapsTo hmix_nn),
    Real.invNonneg_apply_self hφ.bijOn hφ.strictMonoOn hmix_nn] at hinv_le
  have hfin : Real.invENNReal φ (admissibleMixtureCost A φ ν₀.1 ν₁.1) < ⊤ :=
    invENNReal_lt_top_iff.mpr (admissibleMixtureCost_lt_top hφ hA ν₀ ν₁)
  rw [admissibleMixtureDist_def, ← ENNReal.toReal_ofReal hmix_nn]
  exact ENNReal.toReal_mono hfin.ne hinv_le

end LowerBound

end Papers.arxiv_2606_26482

end
