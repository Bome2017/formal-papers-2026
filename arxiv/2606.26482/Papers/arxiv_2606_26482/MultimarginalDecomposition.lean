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

public import Papers.arxiv_2606_26482.MultimarginalBarycenters
public import Papers.arxiv_2606_26482.TwoMarginalDecomposition

import PaperLib.MeasureTheory.OptimalTransport.MixtureWasserstein.MatkowskiMinkowski.Generators

/-!
# Multimarginal Mixture Transport Definitions, Polytope, and Coupling Decomposition

This module formalizes Definitions 4.4–4.5, the discrete multi-coupling polytope properties, and
the mixture-coupling decomposition lemma for Section 4.2 of Luo and Zhang (*Minkowski-Type
Wasserstein Metrics and Barycenters for Location-Scale Mixtures with Application to Domain
Adaptation*, `arXiv:2606.26482v1`), all proved under standard Lean axioms inside
`namespace Papers.«arxiv-2606.26482»`.

## Main declarations

- **Multimarginal Wasserstein and mixture definitions (Definitions 4.4–4.5)**:
  `Papers.«arxiv-2606.26482».barycenterMapCost`,
  `Papers.«arxiv-2606.26482».multiPhiTransportCost`,
  `Papers.«arxiv-2606.26482».multiPhiWassersteinDist`,
  `Papers.«arxiv-2606.26482».atomMultiCouplings`,
  `Papers.«arxiv-2606.26482».optimalAtomMultiCouplings`,
  `Papers.«arxiv-2606.26482».admissibleMultiMixtureCost`,
  `Papers.«arxiv-2606.26482».admissibleMultiMixtureDist`,
  `Papers.«arxiv-2606.26482».discreteMultiMixtureObj`,
  `Papers.«arxiv-2606.26482».discreteMultiMixtureDist`.
- **Polytope and coupling decomposition**:
  `Papers.«arxiv-2606.26482».exists_optimal_multiPhi`,
  `Papers.«arxiv-2606.26482».multiPhiTransportCost_lt_top`,
  `Papers.«arxiv-2606.26482».multiPhiTransportCost_eq_applyENNReal`,
  `Papers.«arxiv-2606.26482».isCompact_setOf_isDiscreteMultiCoupling`,
  `Papers.«arxiv-2606.26482».convex_setOf_isDiscreteMultiCoupling`,
  `Papers.«arxiv-2606.26482».exists_isMinOn_discreteMultiObj`,
  `Papers.«arxiv-2606.26482».exists_multiCoupling_decomposition`.

## Source correspondence

- `ex_article_my.tex` (`arXiv:2606.26482v1`),
  Section 4.2 (Definitions 4.4–4.5, lines 790–817; `\label{thm:multimarginal equivalent}`,
  lines 819–856).
-/

public section

noncomputable section

namespace Papers.arxiv_2606_26482

open Filter Matrix MeasureTheory ProbabilityTheory Set TauCeti
open scoped ENNReal NNReal Topology

/-! ### 1. Definitions 4.4–4.5: Multimarginal Transport and Admissible Mixtures -/

section MultiDefs

/-- Pointwise multimarginal barycenter cost `c_φ^{d,τ}(x) = ∑ k, τ k * φ(d(x k, T x))`
evaluated in `ℝ≥0∞`. -/
def barycenterMapCost {X : Type*} [PseudoMetricSpace X] (φ : ℝ → ℝ) {K : ℕ} (τ : Fin K → ℝ)
    (T : (Fin K → X) → X) (x : Fin K → X) : ℝ≥0∞ :=
  ∑ k, ENNReal.ofReal (τ k) * Real.applyENNReal φ (edist (x k) (T x))

theorem barycenterMapCost_def {X : Type*} [PseudoMetricSpace X] (φ : ℝ → ℝ) {K : ℕ}
    (τ : Fin K → ℝ) (T : (Fin K → X) → X) (x : Fin K → X) :
    barycenterMapCost φ τ T x =
      ∑ k, ENNReal.ofReal (τ k) * Real.applyENNReal φ (edist (x k) (T x)) := by
  rfl

/-- Infimal multimarginal transport cost `∫⁻ c_φ^{d,τ} dγ` over `γ ∈ Π(μ)`. -/
def multiPhiTransportCost {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] (φ : ℝ → ℝ)
    {K : ℕ} (τ : Fin K → ℝ) (T : (Fin K → X) → X) (μ : Fin K → Measure X) : ℝ≥0∞ :=
  ⨅ (γ : Measure (Fin K → X)) (_ : TauCeti.Measure.IsMultiCoupling γ μ),
    ∫⁻ x, barycenterMapCost φ τ T x ∂γ

theorem multiPhiTransportCost_def {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (φ : ℝ → ℝ) {K : ℕ} (τ : Fin K → ℝ) (T : (Fin K → X) → X) (μ : Fin K → Measure X) :
    multiPhiTransportCost φ τ T μ =
      ⨅ (γ : Measure (Fin K → X)) (_ : TauCeti.Measure.IsMultiCoupling γ μ),
        ∫⁻ x, barycenterMapCost φ τ T x ∂γ := by
  rfl

/-- Real-valued multimarginal $\varphi$-Wasserstein functional `W_φ^{d,τ}(μ)`. -/
def multiPhiWassersteinDist {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] (φ : ℝ → ℝ)
    {K : ℕ} (τ : Fin K → ℝ) (T : (Fin K → X) → X) (μ : Fin K → Measure X) : ℝ :=
  (Real.invENNReal φ (multiPhiTransportCost φ τ T μ)).toReal

theorem multiPhiWassersteinDist_def {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (φ : ℝ → ℝ) {K : ℕ} (τ : Fin K → ℝ) (T : (Fin K → X) → X) (μ : Fin K → Measure X) :
    multiPhiWassersteinDist φ τ T μ =
      (Real.invENNReal φ (multiPhiTransportCost φ τ T μ)).toReal := by
  rfl

/-- Dictionary of multi-marginal couplings $\Pi_K(\mathcal{A})$ whose marginals lie in `A`. -/
def atomMultiCouplings {X : Type*} [MeasurableSpace X] (K : ℕ) (A : Set (Measure X)) :
    Set (Measure (Fin K → X)) :=
  {γ | ∃ μ : Fin K → Measure X, (∀ k, μ k ∈ A) ∧ TauCeti.Measure.IsMultiCoupling γ μ}

@[simp, grind =]
theorem mem_atomMultiCouplings_iff {X : Type*} [MeasurableSpace X] {K : ℕ}
    {A : Set (Measure X)} {γ : Measure (Fin K → X)} :
    γ ∈ atomMultiCouplings K A ↔
      ∃ μ : Fin K → Measure X, (∀ k, μ k ∈ A) ∧ TauCeti.Measure.IsMultiCoupling γ μ := by
  rfl

/-- Dictionary of optimal multi-marginal atom couplings
$\Gamma_{\varphi,K}^{d,\tau}(\mathcal{A})$. -/
def optimalAtomMultiCouplings {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] (φ : ℝ → ℝ)
    {K : ℕ} (τ : Fin K → ℝ) (T : (Fin K → X) → X) (A : Set (Measure X)) :
    Set (Measure (Fin K → X)) :=
  {γ | ∃ μ : Fin K → Measure X, (∀ k, μ k ∈ A) ∧ TauCeti.Measure.IsMultiCoupling γ μ ∧
    ∫⁻ x, barycenterMapCost φ τ T x ∂γ = multiPhiTransportCost φ τ T μ}

@[simp, grind =]
theorem mem_optimalAtomMultiCouplings_iff {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    {φ : ℝ → ℝ} {K : ℕ} {τ : Fin K → ℝ} {T : (Fin K → X) → X} {A : Set (Measure X)}
    {γ : Measure (Fin K → X)} :
    γ ∈ optimalAtomMultiCouplings φ τ T A ↔
      ∃ μ : Fin K → Measure X, (∀ k, μ k ∈ A) ∧ TauCeti.Measure.IsMultiCoupling γ μ ∧
        ∫⁻ x, barycenterMapCost φ τ T x ∂γ = multiPhiTransportCost φ τ T μ := by
  rfl

/-- Admissible mixture-restricted multimarginal cost over
$\gamma \in \mathcal{M}\Pi_K(\mathcal{A}) \cap \Pi(\nu_0, \dots, \nu_{K-1})$. -/
def admissibleMultiMixtureCost {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (A : Set (Measure X)) (φ : ℝ → ℝ) {K : ℕ} (τ : Fin K → ℝ) (T : (Fin K → X) → X)
    (ν : Fin K → Measure X) : ℝ≥0∞ :=
  ⨅ (γ : Measure (Fin K → X))
    (_ : γ ∈ mixtureFamily (atomMultiCouplings K A) ∧ TauCeti.Measure.IsMultiCoupling γ ν),
    ∫⁻ x, barycenterMapCost φ τ T x ∂γ

theorem admissibleMultiMixtureCost_def {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (A : Set (Measure X)) (φ : ℝ → ℝ) {K : ℕ} (τ : Fin K → ℝ) (T : (Fin K → X) → X)
    (ν : Fin K → Measure X) :
    admissibleMultiMixtureCost A φ τ T ν =
      ⨅ (γ : Measure (Fin K → X))
        (_ : γ ∈ mixtureFamily (atomMultiCouplings K A) ∧ TauCeti.Measure.IsMultiCoupling γ ν),
        ∫⁻ x, barycenterMapCost φ τ T x ∂γ := by
  rfl

/-- Admissible mixture-restricted multimarginal distance
$\mathrm{MW}_{\mathcal{A},\varphi}^{d,\tau}(\nu_0,\dots,\nu_{K-1})$. -/
def admissibleMultiMixtureDist {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (A : Set (Measure X)) (φ : ℝ → ℝ) {K : ℕ} (τ : Fin K → ℝ) (T : (Fin K → X) → X)
    (ν : Fin K → Measure X) : ℝ :=
  (Real.invENNReal φ (admissibleMultiMixtureCost A φ τ T ν)).toReal

theorem admissibleMultiMixtureDist_def {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (A : Set (Measure X)) (φ : ℝ → ℝ) {K : ℕ} (τ : Fin K → ℝ) (T : (Fin K → X) → X)
    (ν : Fin K → Measure X) :
    admissibleMultiMixtureDist A φ τ T ν =
      (Real.invENNReal φ (admissibleMultiMixtureCost A φ τ T ν)).toReal := by
  rfl

/-- Discrete multimarginal objective `∑ j, w j * φ(W_φ^{d,τ}(μ_{·, j_·}))`. -/
def discreteMultiMixtureObj {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] (φ : ℝ → ℝ)
    {K : ℕ} (τ : Fin K → ℝ) (T : (Fin K → X) → X) {J : Fin K → ℕ}
    (μ : ∀ k, Fin (J k) → Measure X) (w : (∀ k, Fin (J k)) → ℝ) : ℝ :=
  ∑ j : ∀ k, Fin (J k), w j * φ (multiPhiWassersteinDist φ τ T (fun k ↦ μ k (j k)))

theorem discreteMultiMixtureObj_def {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (φ : ℝ → ℝ) {K : ℕ} (τ : Fin K → ℝ) (T : (Fin K → X) → X) {J : Fin K → ℕ}
    (μ : ∀ k, Fin (J k) → Measure X) (w : (∀ k, Fin (J k)) → ℝ) :
    discreteMultiMixtureObj φ τ T μ w =
      ∑ j : ∀ k, Fin (J k), w j * φ (multiPhiWassersteinDist φ τ T (fun k ↦ μ k (j k))) := by
  rfl

/-- Discrete multimarginal mixture distance
$W_{\mathcal{A},\varphi}^{d,\tau}(\nu_0,\dots,\nu_{K-1})$. -/
def discreteMultiMixtureDist {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] (φ : ℝ → ℝ)
    {K : ℕ} (τ : Fin K → ℝ) (T : (Fin K → X) → X) {J : Fin K → ℕ}
    (lam : ∀ k, Fin (J k) → ℝ) (μ : ∀ k, Fin (J k) → Measure X) : ℝ :=
  Real.invNonneg φ (sInf ((discreteMultiMixtureObj φ τ T μ) '' {w | IsDiscreteMultiCoupling lam w}))

theorem discreteMultiMixtureDist_def {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (φ : ℝ → ℝ) {K : ℕ} (τ : Fin K → ℝ) (T : (Fin K → X) → X) {J : Fin K → ℕ}
    (lam : ∀ k, Fin (J k) → ℝ) (μ : ∀ k, Fin (J k) → Measure X) :
    discreteMultiMixtureDist φ τ T lam μ =
      Real.invNonneg φ
        (sInf ((discreteMultiMixtureObj φ τ T μ) '' {w | IsDiscreteMultiCoupling lam w})) := by
  rfl

end MultiDefs

/-! ### 2. Multi-Marginal Identities, Marginal Sums, and Compact Polytope -/

section MultiPolytope

/-- On a metric space with a Borel barycenter map `T`, `barycenterMapCost` agrees pointwise
with the infimum over `y : X` of the weighted `φ(d(y, x k))` sum. -/
theorem barycenterMapCost_eq_of_isBorelBarycenterMap {X : Type*} [MetricSpace X]
    [MeasurableSpace X] {φ : ℝ → ℝ} (hφ : Real.IsMatkowskiMinkowski φ) {K : ℕ} {τ : Fin K → ℝ}
    (hτ : IsWeightVec τ) {T : (Fin K → X) → X} (hT : IsBorelBarycenterMap φ τ T)
    (x : Fin K → X) :
    barycenterMapCost φ τ T x =
      ⨅ y : X, ∑ k, ENNReal.ofReal (τ k) * Real.applyENNReal φ (edist y (x k)) := by
  have hterm (y : X) :
      (∑ k, ENNReal.ofReal (τ k) * Real.applyENNReal φ (edist y (x k))) =
        ENNReal.ofReal (barycenterPointObj φ τ x y) := by
    rw [barycenterPointObj_apply, ENNReal.ofReal_sum_of_nonneg fun k _ ↦
      mul_nonneg (hτ.nonneg k) (hφ.bijOn.mapsTo dist_nonneg)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [ENNReal.ofReal_mul (hτ.nonneg k), edist_dist, Real.applyENNReal_ofReal φ dist_nonneg]
  rw [barycenterMapCost_def]
  simp_rw [edist_comm (x _) (T x), hterm]
  have hmin := ((isBorelBarycenterMap_iff φ τ T).mp hT).2
  exact le_antisymm (le_iInf fun y ↦ ENNReal.ofReal_le_ofReal (hmin x y)) (iInf_le _ (T x))

/-- Integral of `barycenterMapCost` equals `barycenterMultiCost` for any Borel barycenter map. -/
theorem lintegral_barycenterMapCost_eq_barycenterMultiCost {X : Type*} [MetricSpace X]
    [MeasurableSpace X] {φ : ℝ → ℝ} (hφ : Real.IsMatkowskiMinkowski φ)
    {K : ℕ} {τ : Fin K → ℝ} (hτ : IsWeightVec τ) {T : (Fin K → X) → X}
    (hT : IsBorelBarycenterMap φ τ T) (γ : Measure (Fin K → X)) :
    (∫⁻ x, barycenterMapCost φ τ T x ∂γ) = barycenterMultiCost φ τ γ := by
  rw [barycenterMultiCost_def]
  exact lintegral_congr fun x ↦ barycenterMapCost_eq_of_isBorelBarycenterMap hφ hτ hT x

/-- Existence of an optimal multimarginal coupling attaining `multiPhiTransportCost`. -/
theorem exists_optimal_multiPhi {X : Type*} [MetricSpace X] [ProperSpace X]
    [PolishSpace X] [MeasurableSpace X] [BorelSpace X] {φ : ℝ → ℝ}
    (hφ : Real.IsMatkowskiMinkowski φ) {K : ℕ} [NeZero K] {τ : Fin K → ℝ} (hτ : IsWeightVec τ)
    {T : (Fin K → X) → X} (hT : IsBorelBarycenterMap φ τ T) (μ : Fin K → Measure X)
    [∀ k, IsProbabilityMeasure (μ k)] :
    ∃ γ : Measure (Fin K → X), TauCeti.Measure.IsMultiCoupling γ μ ∧
      ∫⁻ x, barycenterMapCost φ τ T x ∂γ = multiPhiTransportCost φ τ T μ ∧
      IsMinOn (barycenterMultiCost φ τ) {γ' | TauCeti.Measure.IsMultiCoupling γ' μ} γ := by
  obtain ⟨γ, hγ, hmin⟩ := exists_isMultiCoupling_isMinOn_barycenterMultiCost hφ hτ μ
  refine ⟨γ, hγ, ?_, hmin⟩
  rw [multiPhiTransportCost_def]
  have heq (γ' : Measure (Fin K → X)) :
      (∫⁻ x, barycenterMapCost φ τ T x ∂γ') = barycenterMultiCost φ τ γ' :=
    lintegral_barycenterMapCost_eq_barycenterMultiCost hφ hτ hT γ'
  simp_rw [heq]
  exact le_antisymm (le_iInf₂ fun γ' hγ' ↦ hmin hγ') (iInf₂_le γ hγ)

/-- Finiteness of `multiPhiTransportCost` when every marginal has finite $\varphi$-moment. -/
theorem multiPhiTransportCost_lt_top {X : Type*} [MetricSpace X] [ProperSpace X]
    [PolishSpace X] [MeasurableSpace X] [BorelSpace X] {φ : ℝ → ℝ}
    (hφ : Real.IsMatkowskiMinkowski φ) {K : ℕ} [NeZero K] {τ : Fin K → ℝ} (hτ : IsWeightVec τ)
    {T : (Fin K → X) → X} (hT : IsBorelBarycenterMap φ τ T) {μ : Fin K → Measure X}
    (hμ : ∀ k, HasFinitePhiMoment φ (μ k)) :
    multiPhiTransportCost φ τ T μ < ⊤ := by
  have (k : Fin K) : IsProbabilityMeasure (μ k) := ((hasFinitePhiMoment_iff φ _).mp (hμ k)).1
  have hle : multiPhiTransportCost φ τ T μ ≤
      ∑ k, ENNReal.ofReal (τ k) * phiTransportCost φ (μ k) (μ 0) := by
    obtain ⟨γ₀, hγ₀, hmin₀⟩ := exists_isMultiCoupling_isMinOn_barycenterMultiCost hφ hτ μ
    have hb := isPhiWassersteinBarycenter_map_borelBarycenter hφ hτ hγ₀ hmin₀ hT
    have hopt := hb.2
    have hm₀ : multiPhiTransportCost φ τ T μ ≤ barycenterMultiCost φ τ γ₀ := by
      rw [multiPhiTransportCost_def, ← lintegral_barycenterMapCost_eq_barycenterMultiCost hφ hτ hT]
      exact iInf₂_le γ₀ hγ₀
    have hmin_0 :=
      (isPhiWassersteinBarycenter_iff φ τ μ (γ₀.map T)).mp hb.1 |>.2 (μ 0) inferInstance
    exact hm₀.trans (hopt ▸ hmin_0)
  exact hle.trans_lt (ENNReal.sum_lt_top.mpr fun k _ ↦
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (phiTransportCost_lt_top hφ (hμ k) (hμ 0)))

/-- Express `multiPhiTransportCost` via `ENNReal.ofReal (φ (multiPhiWassersteinDist ...))`. -/
theorem multiPhiTransportCost_eq_applyENNReal {X : Type*} [MetricSpace X] [ProperSpace X]
    [PolishSpace X] [MeasurableSpace X] [BorelSpace X] {φ : ℝ → ℝ}
    (hφ : Real.IsMatkowskiMinkowski φ) {K : ℕ} [NeZero K] {τ : Fin K → ℝ} (hτ : IsWeightVec τ)
    {T : (Fin K → X) → X} (hT : IsBorelBarycenterMap φ τ T) {μ : Fin K → Measure X}
    (hμ : ∀ k, HasFinitePhiMoment φ (μ k)) :
    multiPhiTransportCost φ τ T μ = ENNReal.ofReal (φ (multiPhiWassersteinDist φ τ T μ)) := by
  have hlt := multiPhiTransportCost_lt_top hφ hτ hT hμ
  have hinv_lt : Real.invENNReal φ (multiPhiTransportCost φ τ T μ) < ⊤ :=
    (invENNReal_lt_top_iff).mpr hlt
  have hnn : 0 ≤ multiPhiWassersteinDist φ τ T μ := ENNReal.toReal_nonneg
  calc multiPhiTransportCost φ τ T μ
      = Real.applyENNReal φ (Real.invENNReal φ (multiPhiTransportCost φ τ T μ)) :=
          (applyENNReal_invENNReal hφ _).symm
    _ = Real.applyENNReal φ (ENNReal.ofReal (multiPhiWassersteinDist φ τ T μ)) := by
          rw [multiPhiWassersteinDist_def, ENNReal.ofReal_toReal hinv_lt.ne]
    _ = ENNReal.ofReal (φ (multiPhiWassersteinDist φ τ T μ)) :=
          Real.applyENNReal_ofReal φ hnn

/-- Scalar multiplication commutes with coordinate projection on product measures. -/
theorem map_eval_smul {X : Type*} [MeasurableSpace X] {K : ℕ} (k : Fin K) (c : ℝ≥0∞)
    (γ : Measure (Fin K → X)) : (c • γ).map (Function.eval k) = c • (γ.map (Function.eval k)) :=
  Measure.map_smul c (measurable_pi_apply k).aemeasurable

/-- Finite sums of product measures push forward coordinatewise under `Function.eval k`. -/
theorem map_eval_finset_sum {ι X : Type*} [MeasurableSpace X] {K : ℕ} (k : Fin K)
    (s : Finset ι) (γ : ι → Measure (Fin K → X)) :
    (∑ i ∈ s, γ i).map (Function.eval k) = ∑ i ∈ s, (γ i).map (Function.eval k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      Measure.map_add _ _ (measurable_pi_apply k), ih]

/-- Convex combinations of atom multi-couplings along a discrete multi-coupling `w` yield a
multi-coupling of the corresponding finite mixtures. -/
theorem isMultiCoupling_sum_smul {X : Type*} [MeasurableSpace X] {K : ℕ}
    {J : Fin K → ℕ} {lam : ∀ k, Fin (J k) → ℝ} {w : (∀ k, Fin (J k)) → ℝ}
    (hw : IsDiscreteMultiCoupling lam w) {μ : ∀ k, Fin (J k) → Measure X}
    {γ : (∀ k, Fin (J k)) → Measure (Fin K → X)}
    (hγ : ∀ j, TauCeti.Measure.IsMultiCoupling (γ j) (fun k ↦ μ k (j k))) :
    TauCeti.Measure.IsMultiCoupling (∑ j : ∀ k, Fin (J k), ENNReal.ofReal (w j) • γ j)
      (fun k ↦ ∑ jk : Fin (J k), ENNReal.ofReal (lam k jk) • μ k jk) := by
  classical
  refine ⟨fun k ↦ ?_⟩
  rw [map_eval_finset_sum]
  simp_rw [map_eval_smul, fun j ↦ (hγ j).marginal_eq k]
  have hpart :
      (Finset.univ : Finset (∀ i, Fin (J i))) =
        Finset.univ.biUnion (fun jk : Fin (J k) ↦ Finset.univ.filter fun j ↦ j k = jk) := by
    ext j; simp
  have hdisj :
      (↑(Finset.univ : Finset (Fin (J k))) : Set (Fin (J k))).PairwiseDisjoint
        (fun jk ↦ Finset.univ.filter fun j : ∀ i, Fin (J i) ↦ j k = jk) := by
    intro a _ b _ hab
    rw [Function.onFun, Finset.disjoint_left]
    intro j ha hb
    exact hab ((Finset.mem_filter.mp ha).2.symm.trans (Finset.mem_filter.mp hb).2)
  rw [hpart, Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun jk _ ↦ ?_
  have hterms : ∀ j ∈ Finset.univ.filter (fun j : ∀ i, Fin (J i) ↦ j k = jk),
      ENNReal.ofReal (w j) • μ k (j k) = ENNReal.ofReal (w j) • μ k jk := fun j hj ↦ by
    rw [(Finset.mem_filter.mp hj).2]
  rw [Finset.sum_congr rfl hterms, ← Finset.sum_smul,
    ← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ ((isDiscreteMultiCoupling_iff_sum lam w).mp hw).1 j),
    ((isDiscreteMultiCoupling_iff_sum lam w).mp hw).2 k jk]

/-- The product coupling `∏ k, lam k (j k)` belongs to `{w | IsDiscreteMultiCoupling lam w}`. -/
theorem isDiscreteMultiCoupling_product {K : ℕ} {J : Fin K → ℕ}
    (lam : ∀ k, Fin (J k) → ℝ) (hlam : ∀ k, IsWeightVec (lam k)) :
    IsDiscreteMultiCoupling lam (fun j : ∀ k, Fin (J k) ↦ ∏ k, lam k (j k)) := by
  classical
  rw [isDiscreteMultiCoupling_iff_sum]
  refine ⟨fun j ↦ Finset.prod_nonneg fun k _ ↦ (hlam k).nonneg (j k), fun i ji ↦ ?_⟩
  let e : (∀ k : {k : Fin K // k ≠ i}, Fin (J k.1)) ≃
      {j : ∀ k : Fin K, Fin (J k) // j i = ji} :=
    { toFun := fun f ↦ ⟨fun k ↦ if h : k = i then h ▸ ji else f ⟨k, h⟩, by simp⟩
      invFun := fun j k ↦ j.1 k.1
      left_inv := fun f ↦ by ext k; simp [k.2]
      right_inv := fun j ↦ by
        ext k
        by_cases h : k = i
        · subst h; simp [j.2]
        · simp [h] }
  rw [Finset.sum_subtype _ (fun _ ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _)))]
  rw [← e.sum_comp (fun j : {j : ∀ k, Fin (J k) // j i = ji} ↦ ∏ k, lam k (j.1 k))]
  have hterm (f : ∀ k : {k : Fin K // k ≠ i}, Fin (J k.1)) :
      (∏ k : Fin K, lam k ((e f).1 k)) =
        lam i ji * ∏ k : {k : Fin K // k ≠ i}, lam k.1 (f k) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    refine congr_arg₂ (· * ·) (by simp [e]) ?_
    have hp : (∏ k ∈ Finset.univ.erase i, lam k ((e f).1 k)) =
        ∏ k : {k : Fin K // k ≠ i}, lam k.1 ((e f).1 k.1) := by
      rw [← Finset.prod_subtype (Finset.univ.erase i) (fun k ↦ Finset.mem_erase.trans
        (and_iff_left (Finset.mem_univ k))) (fun k ↦ lam k ((e f).1 k))]
    rw [hp]
    exact Finset.prod_congr rfl fun k _ ↦ by simp [e, k.2]
  simp_rw [hterm, ← Finset.mul_sum]
  rw [← Fintype.prod_sum (fun (k : {k : Fin K // k ≠ i}) (jk : Fin (J k.1)) ↦ lam k.1 jk)]
  simp_rw [fun k : {k : Fin K // k ≠ i} ↦ (hlam k.1).sum_eq_one, Finset.prod_const_one, mul_one]

/-- Every discrete multi-coupling `w` sums to `1` over all multi-indices. -/
theorem isDiscreteMultiCoupling_sum_eq_one {K : ℕ} [NeZero K] {J : Fin K → ℕ}
    {lam : ∀ k, Fin (J k) → ℝ} (hlam : ∀ k, IsWeightVec (lam k)) {w : (∀ k, Fin (J k)) → ℝ}
    (hw : IsDiscreteMultiCoupling lam w) :
    ∑ j : ∀ k, Fin (J k), w j = 1 := by
  classical
  rw [isDiscreteMultiCoupling_iff_sum] at hw
  have hpart : (Finset.univ : Finset (∀ i, Fin (J i))) =
      Finset.univ.biUnion (fun j0 : Fin (J 0) ↦ Finset.univ.filter fun j ↦ j 0 = j0) := by
    ext j; simp
  have hdisj :
      (↑(Finset.univ : Finset (Fin (J 0))) : Set (Fin (J 0))).PairwiseDisjoint
        (fun j0 ↦ Finset.univ.filter fun j : ∀ i, Fin (J i) ↦ j 0 = j0) := by
    intro a _ b _ hab
    rw [Function.onFun, Finset.disjoint_left]
    intro j ha hb
    exact hab ((Finset.mem_filter.mp ha).2.symm.trans (Finset.mem_filter.mp hb).2)
  rw [hpart, Finset.sum_biUnion hdisj]
  simp_rw [fun j0 ↦ hw.2 0 j0, (hlam 0).sum_eq_one]

/-- Compactness of the discrete multimarginal transportation polytope
`{w | IsDiscreteMultiCoupling lam w}`. -/
theorem isCompact_setOf_isDiscreteMultiCoupling {K : ℕ} [NeZero K] {J : Fin K → ℕ}
    (lam : ∀ k, Fin (J k) → ℝ) (hlam : ∀ k, IsWeightVec (lam k)) :
    IsCompact {w : (∀ k, Fin (J k)) → ℝ | IsDiscreteMultiCoupling lam w} := by
  classical
  have hsub : {w : (∀ k, Fin (J k)) → ℝ | IsDiscreteMultiCoupling lam w} ⊆
      Set.pi Set.univ (fun _ ↦ Set.Icc (0 : ℝ) 1) := by
    intro w hw j _
    change IsDiscreteMultiCoupling lam w at hw
    rw [isDiscreteMultiCoupling_iff_sum] at hw
    refine ⟨hw.1 j, ?_⟩
    have hj_mem : j ∈ Finset.univ.filter (fun j' : ∀ k, Fin (J k) ↦ j' 0 = j 0) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    calc w j ≤ ∑ j' ∈ Finset.univ.filter (fun j' : ∀ k, Fin (J k) ↦ j' 0 = j 0), w j' :=
          Finset.single_le_sum (fun j' _ ↦ hw.1 j') hj_mem
      _ = lam 0 (j 0) := hw.2 0 (j 0)
      _ ≤ 1 := (hlam 0).le_one _
  have hclosed : IsClosed {w : (∀ k, Fin (J k)) → ℝ | IsDiscreteMultiCoupling lam w} := by
    have heq : {w : (∀ k, Fin (J k)) → ℝ | IsDiscreteMultiCoupling lam w} =
        (⋂ j, {w | 0 ≤ w j}) ∩
          ⋂ (i : Fin K) (ji : Fin (J i)),
            {w | (∑ j ∈ Finset.univ.filter (fun j : ∀ k, Fin (J k) ↦ j i = ji), w j) =
              lam i ji} := by
      ext w
      change IsDiscreteMultiCoupling lam w ↔ _
      rw [isDiscreteMultiCoupling_iff_sum]
      simp
    rw [heq]
    refine IsClosed.inter
      (isClosed_iInter fun j ↦ isClosed_le continuous_const (continuous_apply j))
      (isClosed_iInter fun i ↦ isClosed_iInter fun ji ↦ isClosed_eq
        (continuous_finsetSum _ fun j _ ↦ continuous_apply j) continuous_const)
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset hclosed hsub

/-- Convexity of the discrete multimarginal transportation polytope. -/
theorem convex_setOf_isDiscreteMultiCoupling {K : ℕ} {J : Fin K → ℕ}
    (lam : ∀ k, Fin (J k) → ℝ) :
    Convex ℝ {w : (∀ k, Fin (J k)) → ℝ | IsDiscreteMultiCoupling lam w} := by
  classical
  rintro w₁ hw₁ w₂ hw₂ a b ha hb hab
  change IsDiscreteMultiCoupling lam w₁ at hw₁
  change IsDiscreteMultiCoupling lam w₂ at hw₂
  change IsDiscreteMultiCoupling lam (a • w₁ + b • w₂)
  rw [isDiscreteMultiCoupling_iff_sum] at hw₁ hw₂ ⊢
  refine ⟨fun j ↦ add_nonneg (mul_nonneg ha (hw₁.1 j)) (mul_nonneg hb (hw₂.1 j)), fun i ji ↦ ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    hw₁.2 i ji, hw₂.2 i ji, ← add_mul, hab, one_mul]

/-- Existence of a minimizer `w` of `discreteMultiMixtureObj φ τ T μ` over
`{w' | IsDiscreteMultiCoupling lam w'}`. -/
theorem exists_isMinOn_discreteMultiObj {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (φ : ℝ → ℝ) {K : ℕ} [NeZero K] (τ : Fin K → ℝ) (T : (Fin K → X) → X) {J : Fin K → ℕ}
    (lam : ∀ k, Fin (J k) → ℝ) (hlam : ∀ k, IsWeightVec (lam k)) (μ : ∀ k, Fin (J k) → Measure X) :
    ∃ w : (∀ k, Fin (J k)) → ℝ, IsDiscreteMultiCoupling lam w ∧
      IsMinOn (discreteMultiMixtureObj φ τ T μ) {w' | IsDiscreteMultiCoupling lam w'} w ∧
      discreteMultiMixtureObj φ τ T μ w =
        sInf ((discreteMultiMixtureObj φ τ T μ) '' {w' | IsDiscreteMultiCoupling lam w'}) := by
  let S : Set ((∀ k, Fin (J k)) → ℝ) := {w' | IsDiscreteMultiCoupling lam w'}
  have hcomp : IsCompact S := isCompact_setOf_isDiscreteMultiCoupling lam hlam
  have hne : S.Nonempty := ⟨_, isDiscreteMultiCoupling_product lam hlam⟩
  have hcont : Continuous (discreteMultiMixtureObj φ τ T μ) :=
    continuous_finsetSum Finset.univ fun j _ ↦ (continuous_apply j).mul continuous_const
  obtain ⟨w, hwS, hwmin⟩ := hcomp.exists_isMinOn hne hcont.continuousOn
  refine ⟨w, hwS, hwmin, le_antisymm (le_csInf (hne.image _) ?_) (csInf_le ?_ ⟨w, hwS, rfl⟩)⟩
  · rintro _ ⟨w', hw', rfl⟩
    exact hwmin hw'
  · exact (hcomp.image hcont).bddBelow

end MultiPolytope

/-! ### 3. Mixture Coupling Decomposition -/

section MultiDecomposition

/-- Any convex combination of optimal atom multi-couplings along `w` lies in
`mixtureFamily (optimalAtomMultiCouplings φ τ T A)`. -/
theorem mem_mixtureFamily_optimalAtomMultiCouplings {X : Type*} [MetricSpace X]
    [MeasurableSpace X] {A : Set (Measure X)}
    {φ : ℝ → ℝ} {K : ℕ} [NeZero K] {τ : Fin K → ℝ} {T : (Fin K → X) → X} {J : Fin K → ℕ}
    {lam : ∀ k, Fin (J k) → ℝ} (hlam : ∀ k, IsWeightVec (lam k))
    {w : (∀ k, Fin (J k)) → ℝ} (hw : IsDiscreteMultiCoupling lam w)
    {μ : ∀ k, Fin (J k) → A} {γ : (∀ k, Fin (J k)) → Measure (Fin K → X)}
    (hγ_coup : ∀ j, TauCeti.Measure.IsMultiCoupling (γ j) (fun k ↦ (μ k (j k)).1))
    (hγ_opt : ∀ j, ∫⁻ x, barycenterMapCost φ τ T x ∂(γ j) =
      multiPhiTransportCost φ τ T (fun k ↦ (μ k (j k)).1)) :
    (∑ j : ∀ k, Fin (J k), ENNReal.ofReal (w j) • γ j) ∈
      mixtureFamily (optimalAtomMultiCouplings φ τ T A) := by
  classical
  have hne_fin (k : Fin K) : Nonempty (Fin (J k)) := (hlam k).nonempty
  let n : ℕ := Fintype.card (∀ k, Fin (J k))
  have hn : NeZero n := ⟨Fintype.card_ne_zero⟩
  let e : Fin n ≃ ∀ k, Fin (J k) := (Fintype.equivFin _).symm
  refine mem_mixtureFamily_iff.mpr ⟨n, hn, fun i ↦ γ (e i), fun i ↦ w (e i), fun i ↦ ?_,
    ⟨fun i ↦ ((isDiscreteMultiCoupling_iff_sum lam w).mp hw).1 _, ?_⟩, ?_⟩
  · exact mem_optimalAtomMultiCouplings_iff.mpr
      ⟨fun k ↦ (μ k (e i k)).1, fun k ↦ (μ k (e i k)).2, hγ_coup (e i), hγ_opt (e i)⟩
  · rw [e.sum_comp w]
    exact isDiscreteMultiCoupling_sum_eq_one hlam hw
  · exact (e.sum_comp fun j ↦ ENNReal.ofReal (w j) • γ j).symm

/-- Every optimal atom multi-coupling is an atom multi-coupling. -/
theorem optimalAtomMultiCouplings_subset {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (φ : ℝ → ℝ) {K : ℕ} (τ : Fin K → ℝ) (T : (Fin K → X) → X) (A : Set (Measure X)) :
    optimalAtomMultiCouplings φ τ T A ⊆ atomMultiCouplings K A := by
  rintro γ hγ
  obtain ⟨μ, hμ, hc, _⟩ := mem_optimalAtomMultiCouplings_iff.mp hγ
  exact mem_atomMultiCouplings_iff.mpr ⟨μ, hμ, hc⟩

/-- Every tuple of finite mixtures `ν : Fin K → mixtureFamily A` admits a coordinatewise strictly
positive, atom-injective finite representation. -/
theorem exists_multi_posInjRepr {Ω : Type*} [MeasurableSpace Ω] {A : Set (Measure Ω)}
    {K : ℕ} (ν : Fin K → mixtureFamily A) :
    ∃ (J : Fin K → ℕ) (_ : ∀ k, NeZero (J k)) (lam : ∀ k, Fin (J k) → ℝ)
      (μ : ∀ k, Fin (J k) → A),
      (∀ k, IsPosWeightVec (lam k)) ∧
      (∀ k, Function.Injective (fun jk ↦ (μ k jk).1)) ∧
      ∀ k, (ν k).1 = ∑ jk : Fin (J k), ENNReal.ofReal (lam k jk) • (μ k jk).1 := by
  choose J hJ lam μ hp hinj hν using fun k ↦ exists_posInjRepr_of_mem_mixtureFamily (ν k)
  exact ⟨J, hJ, lam, μ, hp, hinj, hν⟩

/-- Under `IsIdentifiableMixtureFamily A`, every admissible multimarginal mixture coupling
`γ ∈ 𝓜Π_K(A) ∩ Π(ν)` decomposes over a positive injective representation `(lam, μ)` of `ν`
as `γ = ∑ j, w' j • γ' j` with `IsDiscreteMultiCoupling lam w'` and `γ' j ∈ Π(μ_{·,j_·})`. -/
theorem exists_multiCoupling_decomposition {X : Type*} [MetricSpace X] [ProperSpace X]
    [PolishSpace X] [MeasurableSpace X] [BorelSpace X] {A : Set (Measure X)}
    (hId : IsIdentifiableMixtureFamily A) {φ : ℝ → ℝ} (hφ : Real.IsMatkowskiMinkowski φ)
    (hA : ∀ μ ∈ A, IsProbabilityMeasure μ) {K : ℕ} [NeZero K] {τ : Fin K → ℝ} (hτ : IsWeightVec τ)
    {T : (Fin K → X) → X} (hT : IsBorelBarycenterMap φ τ T) {J : Fin K → ℕ}
    {lam : ∀ k, Fin (J k) → ℝ} (hp : ∀ k, IsPosWeightVec (lam k))
    {μ : ∀ k, Fin (J k) → A} (hinj : ∀ k, Function.Injective (fun jk ↦ (μ k jk).1))
    {ν : Fin K → Measure X} (hν : ∀ k, ν k = ∑ jk, ENNReal.ofReal (lam k jk) • (μ k jk).1)
    {γ : Measure (Fin K → X)} (hγ_mix : γ ∈ mixtureFamily (atomMultiCouplings K A))
    (hγ_coup : TauCeti.Measure.IsMultiCoupling γ ν) :
    ∃ (w' : (∀ k, Fin (J k)) → ℝ) (γ' : (∀ k, Fin (J k)) → Measure (Fin K → X)),
      IsDiscreteMultiCoupling lam w' ∧
      (∀ j, TauCeti.Measure.IsMultiCoupling (γ' j) (fun k ↦ (μ k (j k)).1)) ∧
      (∀ j, w' j = 0 →
        ∫⁻ x, barycenterMapCost φ τ T x ∂(γ' j) =
          multiPhiTransportCost φ τ T (fun k ↦ (μ k (j k)).1)) ∧
      γ = ∑ j : ∀ k, Fin (J k), ENNReal.ofReal (w' j) • γ' j := by
  classical
  obtain ⟨M, _, γ_pos, lam_γ, hγ_atom, hp_γ, hγ_eq⟩ :=
    exists_isPosWeightVec_of_mem_mixtureFamily hγ_mix
  choose a ha_mem hγ_pos_coup using fun m ↦ mem_atomMultiCouplings_iff.mp (hγ_atom m)
  let aA : Fin M → ∀ k, A := fun m k ↦ ⟨a m k, ha_mem m k⟩
  have hmix (k : Fin K) :
      (∑ m, ENNReal.ofReal (lam_γ m) • (aA m k).1) =
        ∑ jk, ENNReal.ofReal (lam k jk) • (μ k jk).1 := by
    rw [← hν k, ← hγ_coup.marginal_eq k, hγ_eq, map_eval_finset_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [map_eval_smul, (hγ_pos_coup m).marginal_eq k]
  choose f hf_eq hf_sum using fun k ↦
    exists_map_of_sum_smul_eq_posInj hId hp_γ (hp k) (hinj k) (hmix k)
  let Λ : (∀ k, Fin (J k)) → Finset (Fin M) :=
    fun j ↦ Finset.univ.filter fun m ↦ ∀ k, f k m = j k
  let w' : (∀ k, Fin (J k)) → ℝ := fun j ↦ ∑ m ∈ Λ j, lam_γ m
  have hw'_nn : ∀ j, 0 ≤ w' j := fun j ↦ Finset.sum_nonneg fun m _ ↦ (hp_γ.pos m).le
  have hmarg : ∀ (k : Fin K) (jk : Fin (J k)),
      (∑ j ∈ Finset.univ.filter (fun j : ∀ i, Fin (J i) ↦ j k = jk), w' j) = lam k jk := by
    intro k jk
    dsimp only [w']
    have hdisj :
        (↑(Finset.univ.filter (fun j₀ : ∀ i, Fin (J i) ↦ j₀ k = jk)) :
            Set (∀ i, Fin (J i))).PairwiseDisjoint Λ := by
      intro j₁ _ j₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro m hm₁ hm₂
      exact hne (funext fun i ↦ ((Finset.mem_filter.mp hm₁).2 i).symm.trans
        ((Finset.mem_filter.mp hm₂).2 i))
    rw [← Finset.sum_biUnion hdisj]
    refine (Finset.sum_congr ?_ fun _ _ ↦ rfl).trans (hf_sum k jk)
    ext m
    simp only [Λ, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨j₀, hjk, hfj⟩ ↦ (hfj k).trans hjk,
      fun hfk ↦ ⟨fun i ↦ f i m, hfk, fun _ ↦ rfl⟩⟩
  have hw' : IsDiscreteMultiCoupling lam w' :=
    (isDiscreteMultiCoupling_iff_sum lam w').mpr ⟨hw'_nn, hmarg⟩
  have (j₀ : ∀ k, Fin (J k)) (k : Fin K) : IsProbabilityMeasure (μ k (j₀ k)).1 :=
    hA _ (μ k (j₀ k)).2
  choose γ_opt hγ_opt_coup hγ_opt_cost _ using fun j : ∀ k, Fin (J k) ↦
    exists_optimal_multiPhi hφ hτ hT (fun k ↦ (μ k (j k)).1)
  let γ' : (∀ k, Fin (J k)) → Measure (Fin K → X) := fun j ↦
    if 0 < w' j then (ENNReal.ofReal (w' j))⁻¹ • ∑ m ∈ Λ j, ENNReal.ofReal (lam_γ m) • γ_pos m
    else γ_opt j
  refine ⟨w', γ', hw', fun j ↦ ?_, fun j hw0 ↦ ?_, ?_⟩
  · dsimp only [γ']
    split_ifs with hpos
    · have hne0 : ENNReal.ofReal (w' j) ≠ 0 := (ENNReal.ofReal_pos.mpr hpos).ne'
      refine ⟨fun k ↦ ?_⟩
      rw [map_eval_smul, map_eval_finset_sum]
      have hterms : ∀ m ∈ Λ j, (ENNReal.ofReal (lam_γ m) • γ_pos m).map (Function.eval k) =
          ENNReal.ofReal (lam_γ m) • (μ k (j k)).1 := fun m hm ↦ by
        rw [map_eval_smul, (hγ_pos_coup m).marginal_eq k,
          show a m k = (aA m k).1 from rfl, hf_eq k m, (Finset.mem_filter.mp hm).2 k]
      rw [Finset.sum_congr rfl hterms, ← Finset.sum_smul,
        ← ENNReal.ofReal_sum_of_nonneg (fun m _ ↦ (hp_γ.pos m).le),
        smul_smul, ENNReal.inv_mul_cancel hne0 ENNReal.ofReal_ne_top, one_smul]
    · exact hγ_opt_coup j
  · simp only [γ', hw0, lt_self_iff_false, ↓reduceIte]
    exact hγ_opt_cost j
  · have hcell (j : ∀ k, Fin (J k)) :
        ENNReal.ofReal (w' j) • γ' j = ∑ m ∈ Λ j, ENNReal.ofReal (lam_γ m) • γ_pos m := by
      dsimp only [γ']
      split_ifs with hpos
      · have hne0 : ENNReal.ofReal (w' j) ≠ 0 := (ENNReal.ofReal_pos.mpr hpos).ne'
        rw [smul_smul, ENNReal.mul_inv_cancel hne0 ENNReal.ofReal_ne_top, one_smul]
      · have hw0 : w' j = 0 := le_antisymm (not_lt.mp hpos) (hw'_nn j)
        have hΛ_empty : Λ j = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro m hm
          have hle : lam_γ m ≤ w' j := Finset.single_le_sum (fun i _ ↦ (hp_γ.pos i).le) hm
          linarith [hp_γ.pos m, hw0]
        simp [hw0, hΛ_empty]
    simp_rw [hcell]
    have hdisj :
        (↑(Finset.univ : Finset (∀ k, Fin (J k))) : Set (∀ k, Fin (J k))).PairwiseDisjoint Λ := by
      intro j₁ _ j₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro m hm₁ hm₂
      exact hne (funext fun k ↦ ((Finset.mem_filter.mp hm₁).2 k).symm.trans
        ((Finset.mem_filter.mp hm₂).2 k))
    rw [hγ_eq, ← Finset.sum_biUnion hdisj]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext m
    simp only [Λ, Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and, true_iff]
    exact ⟨fun k ↦ f k m, fun _ ↦ rfl⟩

end MultiDecomposition

end Papers.arxiv_2606_26482

end
