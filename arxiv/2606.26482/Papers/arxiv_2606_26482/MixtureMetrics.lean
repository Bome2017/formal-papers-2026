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

public import Papers.arxiv_2606_26482.Defs

import PaperLib.MeasureTheory.OptimalTransport.MixtureWasserstein.MatkowskiMinkowski.Generators
import TauCeti.MeasureTheory.OptimalTransport.Existence.Basic
import TauCeti.MeasureTheory.OptimalTransport.Gluing

/-!
# $\varphi$-Wasserstein Metrics and Finite Mixture Metrics

This module formalizes Section 3 of Luo and Zhang (*Minkowski-Type Wasserstein Metrics and
Barycenters for Location-Scale Mixtures with Application to Domain Adaptation*,
`arXiv:2606.26482v1`), all proved under standard Lean axioms inside
`namespace Papers.«arxiv-2606.26482»`.

## Main declarations

- **Generalized Minkowski and integral Minkowski inequalities**:
  `Papers.«arxiv-2606.26482».generalizedMinkowski_sum_le`,
  `Papers.«arxiv-2606.26482».isMatkowskiMinkowski_iff_sum_add_le`,
  `Papers.«arxiv-2606.26482».boundary_weight_sqrt_counterexample`,
  `Papers.«arxiv-2606.26482».generalizedIntegralMinkowski_le`,
  `Papers.«arxiv-2606.26482».generalizedLIntegralMinkowski_le`.
- **$\varphi$-Wasserstein space and metric**:
  `Papers.«arxiv-2606.26482».hasFinitePhiMoment_iff_forall`,
  `Papers.«arxiv-2606.26482».exists_isOptimalPhiCoupling`,
  `Papers.«arxiv-2606.26482».phiWassersteinEDist_eq_iInf_hasLaw`,
  `Papers.«arxiv-2606.26482».phiWassersteinEDist_lt_top`,
  `Papers.«arxiv-2606.26482».phiWassersteinDist_dirac`,
  `Papers.«arxiv-2606.26482».phiWassersteinDist_triangle`,
  `Papers.«arxiv-2606.26482».phiWassersteinMetricSpace`.
- **Mixture metric $W_{\mathcal{A}, \varphi}$, representation invariance, and geodesics**:
  `Papers.«arxiv-2606.26482».exists_isDiscreteCoupling_discreteMixtureDist_eq`,
  `Papers.«arxiv-2606.26482».discreteMixtureDist_congr_repr`,
  `Papers.«arxiv-2606.26482».mixtureDist`,
  `Papers.«arxiv-2606.26482».mixtureDist_eq_discreteMixtureDist`,
  `Papers.«arxiv-2606.26482».mixtureDist_self_mem_mixtureFamily`,
  `Papers.«arxiv-2606.26482».mixtureDist_triangle`,
  `Papers.«arxiv-2606.26482».mixtureMetricSpace`,
  `Papers.«arxiv-2606.26482».exists_mixtureGeodesic_of_rpow`.

## Source correspondence

- `ex_article_my.tex` (`arXiv:2606.26482v1`):
  - Section 3 (`\label{sec:Distance between generic mixtures}`): Lemma 3.3
    (`\label{pro:generalized minkowski}`), Lemma 3.4
    (`\label{pro:generalized integral minkowski}`), Lemma 3.5
    (`\label{pro:vphi wasserstein distance}`), Definition 3.6 (`\label{def:Mixture distance}`),
    Remark 2, Theorem 3.7 (`\label{thm:mixture metric}`), and Remark 3. See
    `README.md#formalization-notes` for the Lemma 3.3 boundary-weight repair.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_26482

open Filter Matrix MeasureTheory ProbabilityTheory Set TauCeti
open scoped ENNReal InnerProductSpace MatrixOrder NNReal Topology

/-! ### 1. Generalized Minkowski and Integral Minkowski Inequalities -/

section GeneralizedMinkowski

/-- Forward discrete generalized Minkowski inequality for any probability weight vector `lam` and
any Matkowski–Minkowski generator `φ`. -/
theorem generalizedMinkowski_sum_le {φ : ℝ → ℝ} (hφ : Real.IsMatkowskiMinkowski φ)
    {ι : Type*} [Fintype ι] {lam : ι → ℝ} (hlam : IsWeightVec lam) {x y : ι → ℝ}
    (hx : ∀ j, 0 ≤ x j) (hy : ∀ j, 0 ≤ y j) :
    Real.invNonneg φ (∑ j, lam j * φ (x j + y j)) ≤
      Real.invNonneg φ (∑ j, lam j * φ (x j)) + Real.invNonneg φ (∑ j, lam j * φ (y j)) :=
  hφ.invNonneg_sum_add_le hlam hx hy

/-- Repaired characterization of `Real.IsMatkowskiMinkowski φ` via the discrete generalized
Minkowski inequality at a fixed weight vector possessing at least two strictly positive weights. -/
theorem isMatkowskiMinkowski_iff_sum_add_le {φ : ℝ → ℝ}
    (hbij : BijOn φ (Ici 0) (Ici 0)) (hmono : StrictMonoOn φ (Ici 0))
    {ι : Type*} [Fintype ι] {lam : ι → ℝ} (hlam : IsWeightVec lam)
    (hpos : ∃ i₁ i₂, i₁ ≠ i₂ ∧ 0 < lam i₁ ∧ 0 < lam i₂) :
    Real.IsMatkowskiMinkowski φ ↔
      ∀ x y : ι → ℝ, (∀ j, 0 ≤ x j) → (∀ j, 0 ≤ y j) →
        Real.invNonneg φ (∑ j, lam j * φ (x j + y j)) ≤
          Real.invNonneg φ (∑ j, lam j * φ (x j)) + Real.invNonneg φ (∑ j, lam j * φ (y j)) :=
  ⟨fun hφ _ _ hx hy ↦ hφ.invNonneg_sum_add_le hlam hx hy,
    Real.isMatkowskiMinkowski_of_invNonneg_sum_add_le hbij hmono hlam hpos⟩

/-- Boundary-weight counterexample: `Real.sqrt` is a strictly increasing bijection on `[0, ∞)`
that satisfies the discrete generalized Minkowski inequality for the boundary simplex vector
`![1, 0] : Fin 2 → ℝ`, yet fails to belong to `Real.IsMatkowskiMinkowski` because it is not convex
on `[0, ∞)`. -/
theorem boundary_weight_sqrt_counterexample :
    let lam : Fin 2 → ℝ := ![1, 0]
    BijOn Real.sqrt (Ici 0) (Ici 0) ∧
      StrictMonoOn Real.sqrt (Ici 0) ∧
      IsWeightVec lam ∧
      (∀ x y : Fin 2 → ℝ, (∀ j, 0 ≤ x j) → (∀ j, 0 ≤ y j) →
        Real.invNonneg Real.sqrt (∑ j, lam j * Real.sqrt (x j + y j)) ≤
          Real.invNonneg Real.sqrt (∑ j, lam j * Real.sqrt (x j)) +
            Real.invNonneg Real.sqrt (∑ j, lam j * Real.sqrt (y j))) ∧
      ¬ Real.IsMatkowskiMinkowski Real.sqrt := by
  dsimp only
  have hmono : StrictMonoOn Real.sqrt (Ici 0) := fun a ha _ _ hab ↦ Real.sqrt_lt_sqrt ha hab
  have hbij : BijOn Real.sqrt (Ici 0) (Ici 0) :=
    ⟨fun x _ ↦ Real.sqrt_nonneg x, hmono.injOn,
      fun y hy ↦ ⟨y ^ 2, sq_nonneg y, Real.sqrt_sq hy⟩⟩
  have hlam : IsWeightVec (![1, 0] : Fin 2 → ℝ) :=
    ⟨fun i ↦ by fin_cases i <;> norm_num, by simp [Fin.sum_univ_two]⟩
  refine ⟨hbij, hmono, hlam, fun x y hx hy ↦ ?_, fun hφ ↦ ?_⟩
  · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, zero_mul,
      add_zero]
    rw [Real.invNonneg_apply_self hbij hmono (add_nonneg (hx 0) (hy 0)),
      Real.invNonneg_apply_self hbij hmono (hx 0), Real.invNonneg_apply_self hbij hmono (hy 0)]
  · have hconv := hφ.convexOn_Ici.2 (mem_Ici.mpr (le_refl (0 : ℝ)))
      (mem_Ici.mpr (by norm_num : (0 : ℝ) ≤ 4)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hlhs : ((1 / 2 : ℝ) • (0 : ℝ) + (1 / 2 : ℝ) • (4 : ℝ)) = 2 := by norm_num
    have hrhs : (1 / 2 : ℝ) * Real.sqrt 0 + (1 / 2 : ℝ) * Real.sqrt 4 = 1 := by
      rw [Real.sqrt_zero, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      norm_num
    rw [hlhs, smul_eq_mul, smul_eq_mul, hrhs] at hconv
    have hsq : (2 : ℝ) ≤ 1 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
    norm_num at hsq

/-- Bochner probability-integral generalized Minkowski inequality for
`Real.IsMatkowskiMinkowski`. -/
theorem generalizedIntegralMinkowski_le {φ : ℝ → ℝ} (hφ : Real.IsMatkowskiMinkowski φ)
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {f₀ f₁ : X → ℝ} (hf₀_meas : AEMeasurable f₀ μ) (hf₁_meas : AEMeasurable f₁ μ)
    (hf₀_nonneg : ∀ x, 0 ≤ f₀ x) (hf₁_nonneg : ∀ x, 0 ≤ f₁ x)
    (hf₀_int : Integrable (fun x ↦ φ (f₀ x)) μ) (hf₁_int : Integrable (fun x ↦ φ (f₁ x)) μ) :
    Real.invNonneg φ (∫ x, φ (f₀ x + f₁ x) ∂μ) ≤
      Real.invNonneg φ (∫ x, φ (f₀ x) ∂μ) + Real.invNonneg φ (∫ x, φ (f₁ x) ∂μ) :=
  hφ.invNonneg_integral_add_le hf₀_meas hf₁_meas hf₀_nonneg hf₁_nonneg hf₀_int hf₁_int

/-- Extended-nonnegative Lebesgue-integral (`lintegral`) generalized Minkowski inequality on any
probability space without finiteness hypotheses. -/
theorem generalizedLIntegralMinkowski_le {φ : ℝ → ℝ} (hφ : Real.IsMatkowskiMinkowski φ)
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {f₀ f₁ : X → ℝ≥0∞} (hf₀ : AEMeasurable f₀ μ) (hf₁ : AEMeasurable f₁ μ) :
    Real.invENNReal φ (∫⁻ x, Real.applyENNReal φ (f₀ x + f₁ x) ∂μ) ≤
      Real.invENNReal φ (∫⁻ x, Real.applyENNReal φ (f₀ x) ∂μ) +
        Real.invENNReal φ (∫⁻ x, Real.applyENNReal φ (f₁ x) ∂μ) :=
  hφ.invENNReal_lintegral_add_le hf₀ hf₁

end GeneralizedMinkowski

/-! ### 2. $\varphi$-Wasserstein Space and Metric -/

section PhiWassersteinMetric

private lemma invENNReal_applyENNReal {φ : ℝ → ℝ} (hφ : Real.IsMatkowskiMinkowski φ)
    (x : ℝ≥0∞) : Real.invENNReal φ (Real.applyENNReal φ x) = x := by
  by_cases hx : x = ⊤
  · simp [hx]
  · rw [← ENNReal.ofReal_toReal hx, Real.applyENNReal_ofReal φ ENNReal.toReal_nonneg,
      Real.invENNReal_ofReal φ (hφ.bijOn.mapsTo ENNReal.toReal_nonneg),
      Real.invNonneg_apply_self hφ.bijOn hφ.strictMonoOn ENNReal.toReal_nonneg]

private lemma applyENNReal_invENNReal {φ : ℝ → ℝ} (hφ : Real.IsMatkowskiMinkowski φ)
    (y : ℝ≥0∞) : Real.applyENNReal φ (Real.invENNReal φ y) = y := by
  by_cases hy : y = ⊤
  · simp [hy]
  · rw [← ENNReal.ofReal_toReal hy, Real.invENNReal_ofReal φ ENNReal.toReal_nonneg,
      Real.applyENNReal_ofReal φ (Real.invNonneg_nonneg hφ.bijOn _),
      Real.apply_invNonneg hφ.bijOn ENNReal.toReal_nonneg]

private def applyENNRealOrderIso {φ : ℝ → ℝ} (hφ : Real.IsMatkowskiMinkowski φ) :
    ℝ≥0∞ ≃o ℝ≥0∞ where
  toFun := Real.applyENNReal φ
  invFun := Real.invENNReal φ
  left_inv := invENNReal_applyENNReal hφ
  right_inv := applyENNReal_invENNReal hφ
  map_rel_iff' {a b} := by
    simp only [Equiv.coe_fn_mk]
    refine ⟨fun h ↦ ?_, fun h ↦ Real.monotone_applyENNReal hφ.strictMonoOn h⟩
    have hinv := Real.monotone_invENNReal hφ.bijOn hφ.strictMonoOn h
    rwa [invENNReal_applyENNReal hφ a, invENNReal_applyENNReal hφ b] at hinv

private lemma invENNReal_lt_top_iff {φ : ℝ → ℝ} {y : ℝ≥0∞} :
    Real.invENNReal φ y < ⊤ ↔ y < ⊤ := by
  rw [Real.invENNReal_def]
  by_cases hy : y = ⊤
  · simp [hy]
  · simp [hy, ENNReal.ofReal_lt_top, lt_top_iff_ne_top.mpr hy]

/-- Bridge identifying `phiTransportCost` with `TauCeti.transportCost`. -/
theorem phiTransportCost_eq_transportCost {X : Type*} [MeasurableSpace X] [PseudoEMetricSpace X]
    (φ : ℝ → ℝ) (μ₀ μ₁ : Measure X) :
    phiTransportCost φ μ₀ μ₁ =
      TauCeti.transportCost (fun z : X × X ↦ Real.applyENNReal φ (edist z.1 z.2)) μ₀ μ₁ := by
  rw [phiTransportCost_def, TauCeti.transportCost_def]

/-- Bridge identifying `IsOptimalPhiCoupling` with `TauCeti.IsOptimalCoupling`. -/
theorem isOptimalPhiCoupling_iff_isOptimalCoupling {X : Type*} [MeasurableSpace X]
    [PseudoEMetricSpace X] (φ : ℝ → ℝ) (γ : Measure (X × X)) (μ₀ μ₁ : Measure X) :
    IsOptimalPhiCoupling φ γ μ₀ μ₁ ↔
      TauCeti.IsOptimalCoupling
        (fun z : X × X ↦ Real.applyENNReal φ (edist z.1 z.2)) γ μ₀ μ₁ := by
  rw [isOptimalPhiCoupling_iff, phiTransportCost_eq_transportCost]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩, fun h ↦ ⟨h.toIsCoupling, h.lintegral_eq⟩⟩

/-- Basepoint independence of `HasFinitePhiMoment` on any nonempty pseudometric space with
measurable open sets. -/
theorem hasFinitePhiMoment_iff_forall {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [Nonempty X] {φ : ℝ → ℝ} (hφ : Real.IsMatkowskiMinkowski φ)
    (μ : Measure X) :
    HasFinitePhiMoment φ μ ↔
      IsProbabilityMeasure μ ∧ ∀ y : X, ∫⁻ x, Real.applyENNReal φ (edist x y) ∂μ < ⊤ := by
  rw [hasFinitePhiMoment_iff]
  refine ⟨fun ⟨hprob, y₀, hy₀⟩ ↦ ⟨hprob, fun y ↦ ?_⟩,
    fun ⟨hprob, hall⟩ ↦ ⟨hprob, Classical.arbitrary X, hall _⟩⟩
  rw [← invENNReal_lt_top_iff (φ := φ)]
  have hf₀ : Measurable fun x : X ↦ edist x y₀ := (continuous_id.edist continuous_const).measurable
  have hmono_int : ∫⁻ x, Real.applyENNReal φ (edist x y) ∂μ ≤
      ∫⁻ x, Real.applyENNReal φ (edist x y₀ + edist y₀ y) ∂μ :=
    lintegral_mono fun x ↦
      Real.monotone_applyENNReal hφ.strictMonoOn (edist_triangle x y₀ y)
  have hmink := hφ.invENNReal_lintegral_add_le (μ := μ) hf₀.aemeasurable aemeasurable_const
    (f₁ := fun _ ↦ edist y₀ y)
  have hconst : ∫⁻ _ : X, Real.applyENNReal φ (edist y₀ y) ∂μ =
      Real.applyENNReal φ (edist y₀ y) := by simp
  calc
    Real.invENNReal φ (∫⁻ x, Real.applyENNReal φ (edist x y) ∂μ)
        ≤ Real.invENNReal φ (∫⁻ x, Real.applyENNReal φ (edist x y₀ + edist y₀ y) ∂μ) :=
          Real.monotone_invENNReal hφ.bijOn hφ.strictMonoOn hmono_int
    _ ≤ Real.invENNReal φ (∫⁻ x, Real.applyENNReal φ (edist x y₀) ∂μ) +
          Real.invENNReal φ (Real.applyENNReal φ (edist y₀ y)) := by
          simpa [hconst] using hmink
    _ < ⊤ := by
        rw [invENNReal_applyENNReal hφ]
        exact ENNReal.add_lt_top.mpr ⟨invENNReal_lt_top_iff.mpr hy₀, edist_lt_top y₀ y⟩

/-- Existence of an optimal $\varphi$-coupling on any Polish Borel pseudometric space. -/
theorem exists_isOptimalPhiCoupling {X : Type*} [PseudoEMetricSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] {φ : ℝ → ℝ} (hφ : Real.IsMatkowskiMinkowski φ)
    (μ₀ μ₁ : Measure X) [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁] :
    ∃ γ : Measure (X × X), IsOptimalPhiCoupling φ γ μ₀ μ₁ := by
  have hc : Continuous fun z : X × X ↦ Real.applyENNReal φ (edist z.1 z.2) :=
    (Real.continuous_applyENNReal hφ.bijOn hφ.strictMonoOn).comp continuous_edist
  obtain ⟨γ, hγ⟩ := TauCeti.exists_isOptimalCoupling μ₀ μ₁ hc.lowerSemicontinuous
  exact ⟨γ, (isOptimalPhiCoupling_iff_isOptimalCoupling φ γ μ₀ μ₁).mpr hγ⟩

/-- Commutation of `Real.invENNReal φ` into the coupling infimum defining `phiWassersteinEDist`. -/
theorem phiWassersteinEDist_eq_iInf_coupling {X : Type*} [MeasurableSpace X] [PseudoEMetricSpace X]
    {φ : ℝ → ℝ} (hφ : Real.IsMatkowskiMinkowski φ) (μ₀ μ₁ : Measure X) :
    phiWassersteinEDist φ μ₀ μ₁ =
      ⨅ (γ : Measure (X × X)) (_ : IsCoupling γ μ₀ μ₁),
        Real.invENNReal φ (∫⁻ z, Real.applyENNReal φ (edist z.1 z.2) ∂γ) := by
  rw [phiWassersteinEDist_def, phiTransportCost_def]
  change (applyENNRealOrderIso hφ).symm _ = _
  simp only [OrderIso.map_iInf]
  rfl

/-- Random-variable law characterization of `phiWassersteinEDist`: infimum over probability spaces
and pairs of random variables `(X₀, X₁)` with laws `μ₀` and `μ₁`. -/
theorem phiWassersteinEDist_eq_iInf_hasLaw.{u} {X : Type u} [PseudoEMetricSpace X]
    [PolishSpace X] [MeasurableSpace X] [BorelSpace X] {φ : ℝ → ℝ}
    (hφ : Real.IsMatkowskiMinkowski φ) (μ₀ μ₁ : Measure X) :
    phiWassersteinEDist φ μ₀ μ₁ =
      ⨅ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (X₀ : Ω → X) (X₁ : Ω → X)
        (_ : HasLaw X₀ μ₀ P ∧ HasLaw X₁ μ₁ P),
        Real.invENNReal φ (∫⁻ ω, Real.applyENNReal φ (edist (X₀ ω) (X₁ ω)) ∂P) := by
  have hc : Measurable fun z : X × X ↦ Real.applyENNReal φ (edist z.1 z.2) :=
    ((Real.continuous_applyENNReal hφ.bijOn hφ.strictMonoOn).comp continuous_edist).measurable
  rw [phiWassersteinEDist_eq_iInf_coupling hφ]
  apply le_antisymm
  · refine le_iInf fun Ω ↦ le_iInf fun _ ↦ le_iInf fun P ↦ le_iInf fun X₀ ↦
      le_iInf fun X₁ ↦ le_iInf fun ⟨hX₀, hX₁⟩ ↦ ?_
    let γ := P.map fun ω ↦ (X₀ ω, X₁ ω)
    have hγ : IsCoupling γ μ₀ μ₁ :=
      TauCeti.isCoupling_map_prodMk_of_aemeasurable hX₀.aemeasurable hX₁.aemeasurable
        hX₀.map_eq hX₁.map_eq
    refine iInf₂_le_of_le γ hγ ?_
    rw [lintegral_map' hc.aemeasurable (hX₀.aemeasurable.prodMk hX₁.aemeasurable)]
  · refine le_iInf₂ fun γ hγ ↦ ?_
    have hfst : HasLaw Prod.fst μ₀ γ := ⟨measurable_fst.aemeasurable, hγ.fst_eq⟩
    have hsnd : HasLaw Prod.snd μ₁ γ := ⟨measurable_snd.aemeasurable, hγ.snd_eq⟩
    exact iInf_le_of_le (X × X) <| iInf_le_of_le inferInstance <| iInf_le_of_le γ <|
      iInf_le_of_le Prod.fst <| iInf_le_of_le Prod.snd <| iInf_le_of_le ⟨hfst, hsnd⟩ le_rfl

/-- Finiteness of `phiWassersteinEDist` for measures with finite $\varphi$-moments. -/
theorem phiWassersteinEDist_lt_top {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {φ : ℝ → ℝ} (hφ : Real.IsMatkowskiMinkowski φ)
    {μ₀ μ₁ : Measure X} (hμ₀ : HasFinitePhiMoment φ μ₀) (hμ₁ : HasFinitePhiMoment φ μ₁) :
    phiWassersteinEDist φ μ₀ μ₁ < ⊤ := by
  obtain ⟨hprob₀, y, hy₀⟩ := (hasFinitePhiMoment_iff φ μ₀).mp hμ₀
  have hne : Nonempty X := ⟨y⟩
  obtain ⟨hprob₁, hall₁⟩ := (hasFinitePhiMoment_iff_forall hφ μ₁).mp hμ₁
  have hy₁ := hall₁ y
  let γ := μ₀.prod μ₁
  have hγ : IsCoupling γ μ₀ μ₁ := TauCeti.isCoupling_prod μ₀ μ₁
  have hprobγ : IsProbabilityMeasure γ := hγ.isProbabilityMeasure
  have hd : Measurable fun x : X ↦ edist x y := (continuous_id.edist continuous_const).measurable
  have hf₀ : Measurable fun z : X × X ↦ edist z.1 y := hd.comp measurable_fst
  have hf₁ : Measurable fun z : X × X ↦ edist z.2 y := hd.comp measurable_snd
  have hle_cost : phiTransportCost φ μ₀ μ₁ ≤
      ∫⁻ z, Real.applyENNReal φ (edist z.1 y + edist z.2 y) ∂γ := by
    rw [phiTransportCost_def]
    exact (iInf₂_le γ hγ).trans <| lintegral_mono fun z ↦
      Real.monotone_applyENNReal hφ.strictMonoOn
        ((edist_triangle z.1 y z.2).trans_eq (by rw [edist_comm y z.2]))
  rw [phiWassersteinEDist_def]
  calc
    Real.invENNReal φ (phiTransportCost φ μ₀ μ₁)
        ≤ Real.invENNReal φ (∫⁻ z, Real.applyENNReal φ (edist z.1 y + edist z.2 y) ∂γ) :=
          Real.monotone_invENNReal hφ.bijOn hφ.strictMonoOn hle_cost
    _ ≤ Real.invENNReal φ (∫⁻ z, Real.applyENNReal φ (edist z.1 y) ∂γ) +
          Real.invENNReal φ (∫⁻ z, Real.applyENNReal φ (edist z.2 y) ∂γ) :=
          hφ.invENNReal_lintegral_add_le hf₀.aemeasurable hf₁.aemeasurable
    _ = Real.invENNReal φ (∫⁻ x, Real.applyENNReal φ (edist x y) ∂μ₀) +
          Real.invENNReal φ (∫⁻ x, Real.applyENNReal φ (edist x y) ∂μ₁) := by
          have hm : Measurable fun x : X ↦ Real.applyENNReal φ (edist x y) :=
            (Real.continuous_applyENNReal hφ.bijOn hφ.strictMonoOn).measurable.comp hd
          rw [hγ.lintegral_comp_fst (f := fun x ↦ Real.applyENNReal φ (edist x y))
              hm.aemeasurable,
            hγ.lintegral_comp_snd (f := fun x ↦ Real.applyENNReal φ (edist x y))
              hm.aemeasurable]
    _ < ⊤ := ENNReal.add_lt_top.mpr ⟨invENNReal_lt_top_iff.mpr hy₀, invENNReal_lt_top_iff.mpr hy₁⟩

/-- Finiteness of `phiTransportCost` for measures with finite $\varphi$-moments. -/
theorem phiTransportCost_lt_top {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {φ : ℝ → ℝ} (hφ : Real.IsMatkowskiMinkowski φ)
    {μ₀ μ₁ : Measure X} (hμ₀ : HasFinitePhiMoment φ μ₀) (hμ₁ : HasFinitePhiMoment φ μ₁) :
    phiTransportCost φ μ₀ μ₁ < ⊤ := by
  have h := phiWassersteinEDist_lt_top hφ hμ₀ hμ₁
  rw [phiWassersteinEDist_def] at h
  exact invENNReal_lt_top_iff.mp h

/-- Every Dirac measure on a pseudometric space has finite $\varphi$-moment. -/
theorem hasFinitePhiMoment_dirac {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {φ : ℝ → ℝ} (hφ : Real.IsMatkowskiMinkowski φ) (x : X) :
    HasFinitePhiMoment φ (Measure.dirac x) := by
  rw [hasFinitePhiMoment_iff]
  refine ⟨inferInstance, x, ?_⟩
  have hm : Measurable fun z : X ↦ Real.applyENNReal φ (edist z x) :=
    (Real.continuous_applyENNReal hφ.bijOn hφ.strictMonoOn).measurable.comp
      (continuous_id.edist continuous_const).measurable
  rw [lintegral_dirac' _ hm, edist_self, Real.applyENNReal_zero hφ.bijOn hφ.strictMonoOn]
  exact ENNReal.zero_lt_top

/-- Exact evaluation of `phiWassersteinDist` between two Dirac point masses. -/
theorem phiWassersteinDist_dirac {X : Type*} [PseudoMetricSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] {φ : ℝ → ℝ} (hφ : Real.IsMatkowskiMinkowski φ) (x y : X) :
    phiWassersteinDist φ (Measure.dirac x) (Measure.dirac y) = dist x y := by
  have hc : Measurable fun z : X × X ↦ Real.applyENNReal φ (edist z.1 z.2) :=
    ((Real.continuous_applyENNReal hφ.bijOn hφ.strictMonoOn).comp continuous_edist).measurable
  rw [phiWassersteinDist_def, phiWassersteinEDist_def, phiTransportCost_eq_transportCost,
    TauCeti.transportCost_dirac_dirac hc, edist_dist, Real.applyENNReal_ofReal φ dist_nonneg,
    Real.invENNReal_ofReal φ (hφ.bijOn.mapsTo dist_nonneg),
    Real.invNonneg_apply_self hφ.bijOn hφ.strictMonoOn dist_nonneg,
    ENNReal.toReal_ofReal dist_nonneg]

/-- Nonnegativity of `phiWassersteinDist`. -/
theorem phiWassersteinDist_nonneg {X : Type*} [MeasurableSpace X] [PseudoEMetricSpace X]
    (φ : ℝ → ℝ) (μ₀ μ₁ : Measure X) :
    0 ≤ phiWassersteinDist φ μ₀ μ₁ := by
  rw [phiWassersteinDist_def]
  exact ENNReal.toReal_nonneg

/-- Symmetry of `phiWassersteinEDist`. -/
theorem phiWassersteinEDist_comm {X : Type*} [MeasurableSpace X] [PseudoEMetricSpace X]
    (φ : ℝ → ℝ) (μ₀ μ₁ : Measure X) :
    phiWassersteinEDist φ μ₀ μ₁ = phiWassersteinEDist φ μ₁ μ₀ := by
  rw [phiWassersteinEDist_def, phiWassersteinEDist_def, phiTransportCost_eq_transportCost,
    phiTransportCost_eq_transportCost,
    TauCeti.transportCost_comm (fun x y ↦ by simp [edist_comm])]

/-- Symmetry of `phiWassersteinDist`. -/
theorem phiWassersteinDist_comm {X : Type*} [MeasurableSpace X] [PseudoEMetricSpace X]
    (φ : ℝ → ℝ) (μ₀ μ₁ : Measure X) :
    phiWassersteinDist φ μ₀ μ₁ = phiWassersteinDist φ μ₁ μ₀ := by
  rw [phiWassersteinDist_def, phiWassersteinDist_def, phiWassersteinEDist_comm]

/-- Self-distance vanishes for `phiWassersteinEDist` on any Borel Polish space. -/
theorem phiWassersteinEDist_self {X : Type*} [PseudoEMetricSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] {φ : ℝ → ℝ} (hφ : Real.IsMatkowskiMinkowski φ)
    (μ : Measure X) :
    phiWassersteinEDist φ μ μ = 0 := by
  have hc : Measurable fun z : X × X ↦ Real.applyENNReal φ (edist z.1 z.2) :=
    ((Real.continuous_applyENNReal hφ.bijOn hφ.strictMonoOn).comp continuous_edist).measurable
  have hcost : phiTransportCost φ μ μ = 0 := by
    rw [phiTransportCost_def]
    refine nonpos_iff_eq_zero.mp ((iInf₂_le μ.diagonalCoupling μ.isCoupling_diagonalCoupling).trans
      ?_)
    rw [← μ.measurePreserving_diagonal.lintegral_comp hc]
    simp [Real.applyENNReal_zero hφ.bijOn hφ.strictMonoOn]
  rw [phiWassersteinEDist_def, hcost, Real.invENNReal_zero hφ.bijOn hφ.strictMonoOn]

/-- Self-distance vanishes for `phiWassersteinDist` on any Borel Polish space. -/
theorem phiWassersteinDist_self {X : Type*} [PseudoEMetricSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] {φ : ℝ → ℝ} (hφ : Real.IsMatkowskiMinkowski φ)
    (μ : Measure X) :
    phiWassersteinDist φ μ μ = 0 := by
  rw [phiWassersteinDist_def, phiWassersteinEDist_self hφ, ENNReal.toReal_zero]

/-- Triangle inequality for `phiWassersteinEDist` on a Polish Borel metric space via measure gluing
and the extended-nonnegative integral generalized Minkowski inequality. -/
theorem phiWassersteinEDist_triangle {X : Type*} [PseudoEMetricSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] {φ : ℝ → ℝ} (hφ : Real.IsMatkowskiMinkowski φ)
    (μ₀ μ₁ μ₂ : Measure X) [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    [IsProbabilityMeasure μ₂] :
    phiWassersteinEDist φ μ₀ μ₂ ≤
      phiWassersteinEDist φ μ₀ μ₁ + phiWassersteinEDist φ μ₁ μ₂ := by
  obtain ⟨γ₀₁, hγ₀₁_raw⟩ := exists_isOptimalPhiCoupling hφ μ₀ μ₁
  obtain ⟨γ₁₂, hγ₁₂_raw⟩ := exists_isOptimalPhiCoupling hφ μ₁ μ₂
  obtain ⟨hγ₀₁_c, hγ₀₁_eq⟩ := (isOptimalPhiCoupling_iff φ γ₀₁ μ₀ μ₁).mp hγ₀₁_raw
  obtain ⟨hγ₁₂_c, hγ₁₂_eq⟩ := (isOptimalPhiCoupling_iff φ γ₁₂ μ₁ μ₂).mp hγ₁₂_raw
  have hprob₁₂ : IsFiniteMeasure γ₁₂ := hγ₁₂_c.isFiniteMeasure
  obtain ⟨η, hη₀₁, hη₁₂⟩ := MeasureTheory.Measure.exists_glue_of_standardBorel_right
    (π := γ₀₁) (σ := γ₁₂) (hγ₀₁_c.snd_eq.trans hγ₁₂_c.fst_eq.symm)
  have hprob_η : IsProbabilityMeasure η :=
    ⟨by rw [← Measure.snd_univ, hη₁₂]; exact hγ₁₂_c.isProbabilityMeasure.measure_univ⟩
  let ζ := η.map (Prod.map id Prod.snd)
  have hζ_fst : ζ.fst = μ₀ := by
    rw [← hγ₀₁_c.fst_eq, ← hη₀₁, Measure.fst, Measure.fst,
      Measure.map_map measurable_fst (measurable_id.prodMap measurable_snd),
      Measure.map_map measurable_fst (measurable_id.prodMap measurable_fst)]
    rfl
  have hζ_snd : ζ.snd = μ₂ := by
    rw [← hγ₁₂_c.snd_eq, ← hη₁₂, Measure.snd, Measure.snd, Measure.snd,
      Measure.map_map measurable_snd (measurable_id.prodMap measurable_snd),
      Measure.map_map measurable_snd measurable_snd]
    rfl
  have hζ : IsCoupling ζ μ₀ μ₂ := ⟨hζ_fst, hζ_snd⟩
  have hc : Measurable fun z : X × X ↦ Real.applyENNReal φ (edist z.1 z.2) :=
    ((Real.continuous_applyENNReal hφ.bijOn hφ.strictMonoOn).comp continuous_edist).measurable
  have hd₀₁ : Measurable fun p : X × X × X ↦ edist p.1 p.2.1 :=
    continuous_edist.measurable.comp (measurable_id.prodMap measurable_fst)
  have hd₁₂ : Measurable fun p : X × X × X ↦ edist p.2.1 p.2.2 :=
    continuous_edist.measurable.comp measurable_snd
  have hcost_le : phiTransportCost φ μ₀ μ₂ ≤
      ∫⁻ p, Real.applyENNReal φ (edist p.1 p.2.1 + edist p.2.1 p.2.2) ∂η := by
    rw [phiTransportCost_def]
    refine (iInf₂_le ζ hζ).trans ?_
    rw [lintegral_map hc (measurable_id.prodMap measurable_snd)]
    exact lintegral_mono fun p ↦
      Real.monotone_applyENNReal hφ.strictMonoOn (edist_triangle p.1 p.2.1 p.2.2)
  have h_eq₀₁ : ∫⁻ p, Real.applyENNReal φ (edist p.1 p.2.1) ∂η = phiTransportCost φ μ₀ μ₁ := by
    rw [← hγ₀₁_eq, ← hη₀₁, lintegral_map hc (measurable_id.prodMap measurable_fst)]
    rfl
  have h_eq₁₂ : ∫⁻ p, Real.applyENNReal φ (edist p.2.1 p.2.2) ∂η = phiTransportCost φ μ₁ μ₂ := by
    rw [← hγ₁₂_eq, ← hη₁₂, Measure.snd, lintegral_map hc measurable_snd]
  rw [phiWassersteinEDist_def]
  calc
    Real.invENNReal φ (phiTransportCost φ μ₀ μ₂)
        ≤ Real.invENNReal φ
            (∫⁻ p, Real.applyENNReal φ (edist p.1 p.2.1 + edist p.2.1 p.2.2) ∂η) :=
          Real.monotone_invENNReal hφ.bijOn hφ.strictMonoOn hcost_le
    _ ≤ Real.invENNReal φ (∫⁻ p, Real.applyENNReal φ (edist p.1 p.2.1) ∂η) +
          Real.invENNReal φ (∫⁻ p, Real.applyENNReal φ (edist p.2.1 p.2.2) ∂η) :=
          hφ.invENNReal_lintegral_add_le hd₀₁.aemeasurable hd₁₂.aemeasurable
    _ = phiWassersteinEDist φ μ₀ μ₁ + phiWassersteinEDist φ μ₁ μ₂ := by
          rw [h_eq₀₁, h_eq₁₂, phiWassersteinEDist_def, phiWassersteinEDist_def]

/-- Triangle inequality for `phiWassersteinDist` on measures with finite $\varphi$-moments. -/
theorem phiWassersteinDist_triangle {X : Type*} [MetricSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] {φ : ℝ → ℝ} (hφ : Real.IsMatkowskiMinkowski φ)
    {μ₀ μ₁ μ₂ : Measure X} (hμ₀ : HasFinitePhiMoment φ μ₀)
    (hμ₁ : HasFinitePhiMoment φ μ₁) (hμ₂ : HasFinitePhiMoment φ μ₂) :
    phiWassersteinDist φ μ₀ μ₂ ≤
      phiWassersteinDist φ μ₀ μ₁ + phiWassersteinDist φ μ₁ μ₂ := by
  have _ := ((hasFinitePhiMoment_iff φ μ₀).mp hμ₀).1
  have _ := ((hasFinitePhiMoment_iff φ μ₁).mp hμ₁).1
  have _ := ((hasFinitePhiMoment_iff φ μ₂).mp hμ₂).1
  have h01 := (phiWassersteinEDist_lt_top hφ hμ₀ hμ₁).ne
  have h12 := (phiWassersteinEDist_lt_top hφ hμ₁ hμ₂).ne
  rw [phiWassersteinDist_def, phiWassersteinDist_def, phiWassersteinDist_def,
    ← ENNReal.toReal_add h01 h12]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h01, h12⟩)
    (phiWassersteinEDist_triangle hφ μ₀ μ₁ μ₂)

/-- Definiteness of `phiWassersteinDist`: vanishing distance characterizes equality of measures
with finite $\varphi$-moments. -/
theorem phiWassersteinDist_eq_zero_iff {X : Type*} [MetricSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] {φ : ℝ → ℝ} (hφ : Real.IsMatkowskiMinkowski φ)
    {μ₀ μ₁ : Measure X} (hμ₀ : HasFinitePhiMoment φ μ₀) (hμ₁ : HasFinitePhiMoment φ μ₁) :
    phiWassersteinDist φ μ₀ μ₁ = 0 ↔ μ₀ = μ₁ := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ phiWassersteinDist_self hφ μ₀⟩
  have _ := ((hasFinitePhiMoment_iff φ μ₀).mp hμ₀).1
  have _ := ((hasFinitePhiMoment_iff φ μ₁).mp hμ₁).1
  have hfin := (phiWassersteinEDist_lt_top hφ hμ₀ hμ₁).ne
  rw [phiWassersteinDist_def] at h0
  have hed : phiWassersteinEDist φ μ₀ μ₁ = 0 :=
    (ENNReal.toReal_eq_zero_iff _).mp h0 |>.resolve_right hfin
  have hcost : phiTransportCost φ μ₀ μ₁ = 0 := by
    have h1 := congrArg (Real.applyENNReal φ) hed
    rwa [phiWassersteinEDist_def, applyENNReal_invENNReal hφ,
      Real.applyENNReal_zero hφ.bijOn hφ.strictMonoOn] at h1
  obtain ⟨γ, hγ_opt⟩ := exists_isOptimalPhiCoupling hφ μ₀ μ₁
  obtain ⟨hγ_coup, hγ_int⟩ := (isOptimalPhiCoupling_iff φ γ μ₀ μ₁).mp hγ_opt
  rw [hcost] at hγ_int
  have hc : Measurable fun z : X × X ↦ Real.applyENNReal φ (edist z.1 z.2) :=
    ((Real.continuous_applyENNReal hφ.bijOn hφ.strictMonoOn).comp continuous_edist).measurable
  have hae := (lintegral_eq_zero_iff hc).mp hγ_int
  have h_eq_ae : (Prod.fst : X × X → X) =ᵐ[γ] Prod.snd := by
    filter_upwards [hae] with z hz
    have hed_z : edist z.1 z.2 = 0 := by
      have h2 := congrArg (Real.invENNReal φ) hz
      rwa [Pi.zero_apply, invENNReal_applyENNReal hφ,
        Real.invENNReal_zero hφ.bijOn hφ.strictMonoOn] at h2
    exact edist_eq_zero.mp hed_z
  calc
    μ₀ = γ.map Prod.fst := hγ_coup.fst_eq.symm
    _ = γ.map Prod.snd := Measure.map_congr h_eq_ae
    _ = μ₁ := hγ_coup.snd_eq

/-- Metric space structure on `{μ : Measure X // HasFinitePhiMoment φ μ}` induced by
`phiWassersteinDist φ`. -/
@[instance_reducible]
def phiWassersteinMetricSpace {X : Type*} [MetricSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] {φ : ℝ → ℝ} (hφ : Real.IsMatkowskiMinkowski φ) :
    MetricSpace {μ : Measure X // HasFinitePhiMoment φ μ} where
  dist μ₀ μ₁ := phiWassersteinDist φ μ₀.1 μ₁.1
  dist_self μ := phiWassersteinDist_self hφ μ.1
  dist_comm μ₀ μ₁ := phiWassersteinDist_comm φ μ₀.1 μ₁.1
  dist_triangle μ₀ μ₁ μ₂ := phiWassersteinDist_triangle hφ μ₀.2 μ₁.2 μ₂.2
  eq_of_dist_eq_zero {μ₀ μ₁} h :=
    Subtype.ext ((phiWassersteinDist_eq_zero_iff hφ μ₀.2 μ₁.2).mp h)

/-- Evaluation of `dist` in `phiWassersteinMetricSpace`. -/
@[simp]
theorem phiWassersteinMetricSpace_dist_eq {X : Type*} [MetricSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] {φ : ℝ → ℝ} (hφ : Real.IsMatkowskiMinkowski φ)
    (μ₀ μ₁ : {μ : Measure X // HasFinitePhiMoment φ μ}) :
    @Dist.dist _ (phiWassersteinMetricSpace hφ).toDist μ₀ μ₁ =
      phiWassersteinDist φ μ₀.1 μ₁.1 := by
  rfl

end PhiWassersteinMetric

/-! ### 3. Mixture Distance $W_{\mathcal{A}, \varphi}$, Representation Invariance, and Metric -/

section MixtureMetric

private def discObj {α β : Type*} (c : α → β → ℝ) {J₀ J₁ : Type*} [Fintype J₀] [Fintype J₁]
    (μ₀ : J₀ → α) (μ₁ : J₁ → β) (w : J₀ → J₁ → ℝ) : ℝ :=
  ∑ j₀, ∑ j₁, w j₀ j₁ * c (μ₀ j₀) (μ₁ j₁)

private lemma exists_isLeast_discObj {α β : Type*} (c : α → β → ℝ) {J₀ J₁ : Type*}
    [Fintype J₀] [Fintype J₁] {lam₀ : J₀ → ℝ} {lam₁ : J₁ → ℝ}
    (hlam₀ : IsWeightVec lam₀) (hlam₁ : IsWeightVec lam₁) (μ₀ : J₀ → α) (μ₁ : J₁ → β) :
    ∃ w : J₀ → J₁ → ℝ, IsDiscreteCoupling lam₀ lam₁ w ∧
      IsLeast (discObj c μ₀ μ₁ '' {w | IsDiscreteCoupling lam₀ lam₁ w})
        (discObj c μ₀ μ₁ w) := by
  classical
  have hcont : Continuous (discObj c μ₀ μ₁) := by
    have hsum : ∀ (s : Finset J₀) (g : J₀ → (J₀ → J₁ → ℝ) → ℝ),
        (∀ i ∈ s, Continuous (g i)) → Continuous fun w ↦ ∑ i ∈ s, g i w := by
      intro s g hg
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | @insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact continuous_add.comp ((hg a (Finset.mem_insert_self a s)).prodMk
          (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)))
    refine hsum _ _ fun i _ ↦ ?_
    have hsum2 : ∀ (s : Finset J₁) (g : J₁ → (J₀ → J₁ → ℝ) → ℝ),
        (∀ j ∈ s, Continuous (g j)) → Continuous fun w ↦ ∑ j ∈ s, g j w := by
      intro s g hg
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | @insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact continuous_add.comp ((hg a (Finset.mem_insert_self a s)).prodMk
          (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)))
    refine hsum2 _ _ fun j _ ↦ ?_
    have hpi : Continuous fun w : J₀ → J₁ → ℝ ↦ w i j :=
      (continuous_apply j).comp (continuous_apply i)
    exact hpi.mul continuous_const
  obtain ⟨w, hw, hmin⟩ := (isCompact_setOf_isDiscreteCoupling lam₀ lam₁).exists_isMinOn
    ⟨_, isDiscreteCoupling_mul hlam₀ hlam₁⟩ hcont.continuousOn
  refine ⟨w, hw, ⟨w, hw, rfl⟩, ?_⟩
  rintro _ ⟨w', hw', rfl⟩
  exact hmin hw'

/-- Attainment of the discrete transport infimum in `discreteMixtureDist` over the compact
nonempty polytope `IsDiscreteCoupling lam₀ lam₁`. -/
theorem exists_isDiscreteCoupling_discreteMixtureDist_eq {α : Type*} (W : α → α → ℝ) (φ : ℝ → ℝ)
    {J₀ J₁ : Type*} [Fintype J₀] [Fintype J₁] {lam₀ : J₀ → ℝ} {lam₁ : J₁ → ℝ}
    (hlam₀ : IsWeightVec lam₀) (hlam₁ : IsWeightVec lam₁) (μ₀ : J₀ → α) (μ₁ : J₁ → α) :
    ∃ w : J₀ → J₁ → ℝ, IsDiscreteCoupling lam₀ lam₁ w ∧
      (∑ j₀, ∑ j₁, w j₀ j₁ * φ (W (μ₀ j₀) (μ₁ j₁))) =
        sInf ((fun w : J₀ → J₁ → ℝ ↦ ∑ j₀, ∑ j₁, w j₀ j₁ * φ (W (μ₀ j₀) (μ₁ j₁))) ''
          {w | IsDiscreteCoupling lam₀ lam₁ w}) ∧
      discreteMixtureDist W φ lam₀ μ₀ lam₁ μ₁ =
        Real.invNonneg φ (∑ j₀, ∑ j₁, w j₀ j₁ * φ (W (μ₀ j₀) (μ₁ j₁))) := by
  obtain ⟨w, hw, hleast⟩ := exists_isLeast_discObj (fun a b ↦ φ (W a b)) hlam₀ hlam₁ μ₀ μ₁
  have hsInf :
      sInf ((fun w : J₀ → J₁ → ℝ ↦ ∑ j₀, ∑ j₁, w j₀ j₁ * φ (W (μ₀ j₀) (μ₁ j₁))) ''
        {w | IsDiscreteCoupling lam₀ lam₁ w}) =
      ∑ j₀, ∑ j₁, w j₀ j₁ * φ (W (μ₀ j₀) (μ₁ j₁)) :=
    hleast.csInf_eq
  refine ⟨w, hw, hsInf.symm, ?_⟩
  rw [discreteMixtureDist_def, hsInf]

/-- Upper bound on `discreteMixtureDist` from any feasible discrete coupling. -/
theorem discreteMixtureDist_le_of_isDiscreteCoupling {α : Type*} {W : α → α → ℝ} {φ : ℝ → ℝ}
    (hφ : Real.IsMatkowskiMinkowski φ) (hW_nonneg : ∀ a b, 0 ≤ W a b)
    {J₀ J₁ : Type*} [Fintype J₀] [Fintype J₁] {lam₀ : J₀ → ℝ} {lam₁ : J₁ → ℝ}
    (hlam₀ : IsWeightVec lam₀) (hlam₁ : IsWeightVec lam₁) (μ₀ : J₀ → α) (μ₁ : J₁ → α)
    {w : J₀ → J₁ → ℝ} (hw : IsDiscreteCoupling lam₀ lam₁ w) :
    discreteMixtureDist W φ lam₀ μ₀ lam₁ μ₁ ≤
      Real.invNonneg φ (∑ j₀, ∑ j₁, w j₀ j₁ * φ (W (μ₀ j₀) (μ₁ j₁))) := by
  obtain ⟨w₁, hw₁, hleast⟩ := exists_isLeast_discObj (fun a b ↦ φ (W a b)) hlam₀ hlam₁ μ₀ μ₁
  have hsInf :
      sInf ((fun w : J₀ → J₁ → ℝ ↦ ∑ j₀, ∑ j₁, w j₀ j₁ * φ (W (μ₀ j₀) (μ₁ j₁))) ''
        {w | IsDiscreteCoupling lam₀ lam₁ w}) =
      ∑ j₀, ∑ j₁, w₁ j₀ j₁ * φ (W (μ₀ j₀) (μ₁ j₁)) :=
    hleast.csInf_eq
  rw [discreteMixtureDist_def, hsInf]
  refine hφ.monotoneOn_invNonneg ?_ ?_ (hleast.2 ⟨w, hw, rfl⟩)
  · exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (hw₁.nonneg i j) (hφ.bijOn.mapsTo (hW_nonneg _ _))
  · exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (hw.nonneg i j) (hφ.bijOn.mapsTo (hW_nonneg _ _))

private def posAtoms {α : Type*} [DecidableEq α] {J : Type*} [Fintype J]
    (lam : J → ℝ) (μ : J → α) : Finset α :=
  (Finset.univ.filter fun j ↦ 0 < lam j).image μ

private def mergedWeight {α : Type*} [DecidableEq α] {J : Type*} [Fintype J]
    (lam : J → ℝ) (μ : J → α) (a : α) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j ↦ μ j = a), lam j

private lemma mem_posAtoms_of_pos {α : Type*} [DecidableEq α] {J : Type*} [Fintype J]
    {lam : J → ℝ} {μ : J → α} {j : J} (hj : 0 < lam j) :
    μ j ∈ posAtoms lam μ :=
  Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩, rfl⟩

private lemma lam_eq_zero_of_notMem_posAtoms {α : Type*} [DecidableEq α] {J : Type*} [Fintype J]
    {lam : J → ℝ} (hlam : IsWeightVec lam) {μ : J → α} {j : J}
    (hj : μ j ∉ posAtoms lam μ) : lam j = 0 := by
  by_contra hne
  exact hj (mem_posAtoms_of_pos (lt_of_le_of_ne (hlam.nonneg j) (Ne.symm hne)))

private lemma mergedWeight_pos {α : Type*} [DecidableEq α] {J : Type*} [Fintype J]
    {lam : J → ℝ} (hlam : IsWeightVec lam) {μ : J → α} {a : α} (ha : a ∈ posAtoms lam μ) :
    0 < mergedWeight lam μ a := by
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ha
  have hj_pos : 0 < lam j := (Finset.mem_filter.mp hj).2
  exact lt_of_lt_of_le hj_pos <| Finset.single_le_sum (fun i _ ↦ hlam.nonneg i)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩)

private lemma sum_filter_pos_eq_mergedWeight {α : Type*} [DecidableEq α] {J : Type*} [Fintype J]
    {lam : J → ℝ} (hlam : IsWeightVec lam) (μ : J → α) (a : α) :
    (∑ j ∈ Finset.univ.filter (fun j ↦ 0 < lam j ∧ μ j = a), lam j) = mergedWeight lam μ a := by
  rw [mergedWeight]
  refine Finset.sum_subset (fun j hj ↦ Finset.mem_filter.mpr
    ⟨Finset.mem_univ j, (Finset.mem_filter.mp hj).2.2⟩) fun j hj hnot ↦ ?_
  have hma : μ j = a := (Finset.mem_filter.mp hj).2
  have hn : ¬ 0 < lam j := fun hp ↦
    hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hp, hma⟩)
  exact le_antisymm (not_lt.mp hn) (hlam.nonneg j)

private lemma isPosWeightVec_mergedWeight {α : Type*} [DecidableEq α] {J : Type*} [Fintype J]
    {lam : J → ℝ} (hlam : IsWeightVec lam) (μ : J → α) :
    IsPosWeightVec (fun a : posAtoms lam μ ↦ mergedWeight lam μ a.1) := by
  classical
  rw [isPosWeightVec_iff]
  refine ⟨fun a ↦ mergedWeight_pos hlam a.2, ?_⟩
  rw [Finset.univ_eq_attach, Finset.sum_attach (posAtoms lam μ) (mergedWeight lam μ)]
  have hfib : (∑ a ∈ posAtoms lam μ, mergedWeight lam μ a) =
      ∑ j ∈ Finset.univ.filter (fun j ↦ μ j ∈ posAtoms lam μ), lam j := by
    simp only [mergedWeight]
    rw [← Finset.sum_biUnion]
    · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext j
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨a, ha, hja⟩ ↦ hja ▸ ha, fun hj ↦ ⟨μ j, hj, rfl⟩⟩
    · intro a _ b _ hab
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro j hja hjb
      exact hab ((Finset.mem_filter.mp hja).2.symm.trans (Finset.mem_filter.mp hjb).2)
  rw [hfib, Finset.sum_subset (Finset.filter_subset _ _) fun j _ hnot ↦
    lam_eq_zero_of_notMem_posAtoms hlam fun hm ↦
      hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hm⟩),
    hlam.sum_eq_one]

private lemma sum_smul_mergedWeight_eq {Ω α : Type*} [MeasurableSpace Ω] [DecidableEq α]
    {J : Type*} [Fintype J] {lam : J → ℝ} (hlam : IsWeightVec lam) (μ : J → α)
    (g : α → Measure Ω) :
    (∑ a : posAtoms lam μ, ENNReal.ofReal (mergedWeight lam μ a.1) • g a.1) =
      ∑ j : J, ENNReal.ofReal (lam j) • g (μ j) := by
  classical
  rw [Finset.univ_eq_attach, Finset.sum_attach (posAtoms lam μ)
    (fun a ↦ ENNReal.ofReal (mergedWeight lam μ a) • g a)]
  have hpart : ∀ a ∈ posAtoms lam μ,
      ENNReal.ofReal (mergedWeight lam μ a) • g a =
        ∑ j ∈ Finset.univ.filter (fun j ↦ μ j = a), ENNReal.ofReal (lam j) • g (μ j) := by
    intro a _
    rw [mergedWeight, ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ hlam.nonneg j), Finset.sum_smul]
    exact Finset.sum_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2]
  rw [Finset.sum_congr rfl hpart, ← Finset.sum_biUnion]
  · refine Finset.sum_subset (fun _ _ ↦ Finset.mem_univ _) fun j _ hnot ↦ ?_
    have hnot_mem : μ j ∉ posAtoms lam μ := fun hm ↦
      hnot (Finset.mem_biUnion.mpr ⟨μ j, hm, Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩⟩)
    simp [lam_eq_zero_of_notMem_posAtoms hlam hnot_mem]
  · intro a _ b _ hab
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro j hja hjb
    exact hab ((Finset.mem_filter.mp hja).2.symm.trans (Finset.mem_filter.mp hjb).2)

private lemma sum_posAtoms_fiber {α M : Type*} [DecidableEq α] [AddCommMonoid M]
    {J : Type*} [Fintype J] (lam : J → ℝ) (μ : J → α) (F : J → M)
    (hzero : ∀ j, μ j ∉ posAtoms lam μ → F j = 0) :
    (∑ a : posAtoms lam μ, ∑ j ∈ Finset.univ.filter (fun j ↦ μ j = a.1), F j) =
      ∑ j : J, F j := by
  classical
  rw [Finset.univ_eq_attach, Finset.sum_attach (posAtoms lam μ)
    (fun a ↦ ∑ j ∈ Finset.univ.filter (fun j ↦ μ j = a), F j), ← Finset.sum_biUnion]
  · refine Finset.sum_subset (fun _ _ ↦ Finset.mem_univ _) fun j _ hnot ↦ hzero j fun hm ↦
      hnot (Finset.mem_biUnion.mpr ⟨μ j, hm, Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩⟩)
  · intro a _ b _ hab
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro j hja hjb
    exact hab ((Finset.mem_filter.mp hja).2.symm.trans (Finset.mem_filter.mp hjb).2)

private def splitCouplingLeft {α : Type*} [DecidableEq α] {J₀ J₁ : Type*} [Fintype J₀]
    (lam₀ : J₀ → ℝ) (μ₀ : J₀ → α)
    (W_red : posAtoms lam₀ μ₀ → J₁ → ℝ) (j₀ : J₀) (j₁ : J₁) : ℝ :=
  if ha : μ₀ j₀ ∈ posAtoms lam₀ μ₀ then
    (lam₀ j₀ / mergedWeight lam₀ μ₀ (μ₀ j₀)) * W_red ⟨μ₀ j₀, ha⟩ j₁
  else 0

private lemma isDiscreteCoupling_splitCouplingLeft {α : Type*} [DecidableEq α]
    {J₀ J₁ : Type*} [Fintype J₀] [Fintype J₁] {lam₀ : J₀ → ℝ} (hlam₀ : IsWeightVec lam₀)
    (μ₀ : J₀ → α) {lam₁ : J₁ → ℝ}
    {W_red : posAtoms lam₀ μ₀ → J₁ → ℝ}
    (hW : IsDiscreteCoupling (fun a ↦ mergedWeight lam₀ μ₀ a.1) lam₁ W_red) :
    IsDiscreteCoupling lam₀ lam₁ (splitCouplingLeft lam₀ μ₀ W_red) := by
  refine ⟨fun j₀ j₁ ↦ ?_, fun j₀ ↦ ?_, fun j₁ ↦ ?_⟩
  · dsimp only [splitCouplingLeft]
    split_ifs with ha
    · exact mul_nonneg (div_nonneg (hlam₀.nonneg j₀) (mergedWeight_pos hlam₀ ha).le)
        (hW.nonneg _ j₁)
    · exact le_rfl
  · dsimp only [splitCouplingLeft]
    by_cases ha : μ₀ j₀ ∈ posAtoms lam₀ μ₀
    · simp only [ha, ↓reduceDIte, ← Finset.mul_sum, hW.sum_snd ⟨μ₀ j₀, ha⟩]
      exact div_mul_cancel₀ _ (mergedWeight_pos hlam₀ ha).ne'
    · simp [ha, lam_eq_zero_of_notMem_posAtoms hlam₀ ha]
  · rw [← sum_posAtoms_fiber lam₀ μ₀ (fun j₀ ↦ splitCouplingLeft lam₀ μ₀ W_red j₀ j₁)
      (fun j₀ hj₀ ↦ by simp [splitCouplingLeft, hj₀])]
    calc
      (∑ a : posAtoms lam₀ μ₀,
          ∑ j₀ ∈ Finset.univ.filter (fun j₀ ↦ μ₀ j₀ = a.1),
            splitCouplingLeft lam₀ μ₀ W_red j₀ j₁)
          = ∑ a : posAtoms lam₀ μ₀, W_red a j₁ := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          have hcongr : ∀ j₀ ∈ Finset.univ.filter (fun j₀ ↦ μ₀ j₀ = a.1),
              splitCouplingLeft lam₀ μ₀ W_red j₀ j₁ =
                (lam₀ j₀ / mergedWeight lam₀ μ₀ a.1) * W_red a j₁ := by
            intro j₀ hj₀
            have hma : μ₀ j₀ = a.1 := (Finset.mem_filter.mp hj₀).2
            have ha' : μ₀ j₀ ∈ posAtoms lam₀ μ₀ := hma ▸ a.2
            have hsub : (⟨μ₀ j₀, ha'⟩ : posAtoms lam₀ μ₀) = a := Subtype.ext hma
            rw [splitCouplingLeft, dite_eq_left ha', hsub, hma]
          rw [Finset.sum_congr rfl hcongr, ← Finset.sum_mul, ← Finset.sum_div, ← mergedWeight,
            div_self (mergedWeight_pos hlam₀ a.2).ne', one_mul]
      _ = lam₁ j₁ := hW.sum_fst j₁

private lemma discObj_splitCouplingLeft {α β : Type*} [DecidableEq α] (c : α → β → ℝ)
    {J₀ J₁ : Type*} [Fintype J₀] [Fintype J₁] {lam₀ : J₀ → ℝ} (hlam₀ : IsWeightVec lam₀)
    (μ₀ : J₀ → α) (μ₁ : J₁ → β) (W_red : posAtoms lam₀ μ₀ → J₁ → ℝ) :
    discObj c μ₀ μ₁ (splitCouplingLeft lam₀ μ₀ W_red) =
      discObj c Subtype.val μ₁ W_red := by
  rw [discObj, discObj, ← sum_posAtoms_fiber lam₀ μ₀
    (fun j₀ ↦ ∑ j₁, splitCouplingLeft lam₀ μ₀ W_red j₀ j₁ * c (μ₀ j₀) (μ₁ j₁))
    (fun j₀ hj₀ ↦ Finset.sum_eq_zero fun j₁ _ ↦ by simp [splitCouplingLeft, hj₀])]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
  have hcongr : ∀ j₀ ∈ Finset.univ.filter (fun j₀ ↦ μ₀ j₀ = a.1),
      splitCouplingLeft lam₀ μ₀ W_red j₀ j₁ * c (μ₀ j₀) (μ₁ j₁) =
        (lam₀ j₀ / mergedWeight lam₀ μ₀ a.1) * (W_red a j₁ * c a.1 (μ₁ j₁)) := by
    intro j₀ hj₀
    have hma : μ₀ j₀ = a.1 := (Finset.mem_filter.mp hj₀).2
    have ha' : μ₀ j₀ ∈ posAtoms lam₀ μ₀ := hma ▸ a.2
    have hsub : (⟨μ₀ j₀, ha'⟩ : posAtoms lam₀ μ₀) = a := Subtype.ext hma
    rw [splitCouplingLeft, dite_eq_left ha', hsub, hma, mul_assoc]
  rw [Finset.sum_congr rfl hcongr, ← Finset.sum_mul, ← Finset.sum_div, ← mergedWeight,
    div_self (mergedWeight_pos hlam₀ a.2).ne', one_mul]

private lemma image_discObj_mergedWeight_left {α β : Type*} [DecidableEq α] (c : α → β → ℝ)
    {J₀ J₁ : Type*} [Fintype J₀] [Fintype J₁] {lam₀ : J₀ → ℝ} (hlam₀ : IsWeightVec lam₀)
    (μ₀ : J₀ → α) (lam₁ : J₁ → ℝ) (μ₁ : J₁ → β) :
    discObj c μ₀ μ₁ '' {w | IsDiscreteCoupling lam₀ lam₁ w} =
      discObj c Subtype.val μ₁ ''
        {W_red | IsDiscreteCoupling (fun a : posAtoms lam₀ μ₀ ↦ mergedWeight lam₀ μ₀ a.1)
          lam₁ W_red} := by
  ext y
  constructor
  · rintro ⟨w, hw, rfl⟩
    let W_red : posAtoms lam₀ μ₀ → J₁ → ℝ := fun a j₁ ↦
      ∑ j₀ ∈ Finset.univ.filter (fun j₀ ↦ μ₀ j₀ = a.1), w j₀ j₁
    have hw_zero : ∀ j₀, μ₀ j₀ ∉ posAtoms lam₀ μ₀ → ∀ j₁, w j₀ j₁ = 0 := fun j₀ hj₀ j₁ ↦
      le_antisymm ((hw.le_left j₀ j₁).trans_eq (lam_eq_zero_of_notMem_posAtoms hlam₀ hj₀))
        (hw.nonneg j₀ j₁)
    have hW_red : IsDiscreteCoupling (fun a ↦ mergedWeight lam₀ μ₀ a.1) lam₁ W_red := by
      refine ⟨fun a j₁ ↦ Finset.sum_nonneg fun j₀ _ ↦ hw.nonneg j₀ j₁, fun a ↦ ?_, fun j₁ ↦ ?_⟩
      · dsimp only [W_red]
        rw [Finset.sum_comm]
        exact (Finset.sum_congr rfl fun j₀ _ ↦ hw.sum_snd j₀).trans rfl
      · dsimp only [W_red]
        rw [sum_posAtoms_fiber lam₀ μ₀ (fun j₀ ↦ w j₀ j₁) (fun j₀ hj₀ ↦ hw_zero j₀ hj₀ j₁)]
        exact hw.sum_fst j₁
    refine ⟨W_red, hW_red, ?_⟩
    rw [discObj, discObj, ← sum_posAtoms_fiber lam₀ μ₀
      (fun j₀ ↦ ∑ j₁, w j₀ j₁ * c (μ₀ j₀) (μ₁ j₁))
      (fun j₀ hj₀ ↦ Finset.sum_eq_zero fun j₁ _ ↦ by simp [hw_zero j₀ hj₀ j₁])]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j₀ hj₀ ↦ by rw [(Finset.mem_filter.mp hj₀).2]
  · rintro ⟨W_red, hW_red, rfl⟩
    exact ⟨splitCouplingLeft lam₀ μ₀ W_red,
      isDiscreteCoupling_splitCouplingLeft hlam₀ μ₀ hW_red,
      discObj_splitCouplingLeft c hlam₀ μ₀ μ₁ W_red⟩

private lemma image_discObj_swap {α β : Type*} (c : α → β → ℝ) {J₀ J₁ : Type*}
    [Fintype J₀] [Fintype J₁] (lam₀ : J₀ → ℝ) (μ₀ : J₀ → α) (lam₁ : J₁ → ℝ) (μ₁ : J₁ → β) :
    discObj c μ₀ μ₁ '' {w | IsDiscreteCoupling lam₀ lam₁ w} =
      discObj (fun b a ↦ c a b) μ₁ μ₀ '' {w | IsDiscreteCoupling lam₁ lam₀ w} := by
  ext y
  constructor <;> rintro ⟨w, hw, rfl⟩
  · refine ⟨fun j₁ j₀ ↦ w j₀ j₁, isDiscreteCoupling_symm hw, ?_⟩
    rw [discObj, discObj, Finset.sum_comm]
  · refine ⟨fun j₀ j₁ ↦ w j₁ j₀, isDiscreteCoupling_symm hw, ?_⟩
    rw [discObj, discObj, Finset.sum_comm]

private lemma image_discObj_equiv {α β : Type*} (c : α → β → ℝ)
    {I₀ I₀' I₁ I₁' : Type*} [Fintype I₀] [Fintype I₀'] [Fintype I₁] [Fintype I₁']
    (e₀ : I₀ ≃ I₀') (e₁ : I₁ ≃ I₁')
    {lam₀ : I₀ → ℝ} {lam₀' : I₀' → ℝ} {μ₀ : I₀ → α} {μ₀' : I₀' → α}
    (h₀ : ∀ i, μ₀' (e₀ i) = μ₀ i ∧ lam₀' (e₀ i) = lam₀ i)
    {lam₁ : I₁ → ℝ} {lam₁' : I₁' → ℝ} {μ₁ : I₁ → β} {μ₁' : I₁' → β}
    (h₁ : ∀ j, μ₁' (e₁ j) = μ₁ j ∧ lam₁' (e₁ j) = lam₁ j) :
    discObj c μ₀ μ₁ '' {w | IsDiscreteCoupling lam₀ lam₁ w} =
      discObj c μ₀' μ₁' '' {w' | IsDiscreteCoupling lam₀' lam₁' w'} := by
  ext y
  constructor
  · rintro ⟨w, hw, rfl⟩
    let w' : I₀' → I₁' → ℝ := fun i' j' ↦ w (e₀.symm i') (e₁.symm j')
    have hw' : IsDiscreteCoupling lam₀' lam₁' w' := by
      refine ⟨fun i' j' ↦ hw.nonneg _ _, fun i' ↦ ?_, fun j' ↦ ?_⟩
      · rw [← e₁.sum_comp]; simp [w', ← (h₀ (e₀.symm i')).2, hw.sum_snd]
      · rw [← e₀.sum_comp]; simp [w', ← (h₁ (e₁.symm j')).2, hw.sum_fst]
    refine ⟨w', hw', ?_⟩
    rw [discObj, discObj, ← e₀.sum_comp]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← e₁.sum_comp]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [w', (h₀ i).1, (h₁ j).1]
  · rintro ⟨w', hw', rfl⟩
    let w : I₀ → I₁ → ℝ := fun i j ↦ w' (e₀ i) (e₁ j)
    have hw : IsDiscreteCoupling lam₀ lam₁ w := by
      refine ⟨fun i j ↦ hw'.nonneg _ _, fun i ↦ ?_, fun j ↦ ?_⟩
      · rw [← (h₀ i).2, ← hw'.sum_snd (e₀ i), ← e₁.sum_comp]
      · rw [← (h₁ j).2, ← hw'.sum_fst (e₁ j), ← e₀.sum_comp]
    refine ⟨w, hw, ?_⟩
    rw [discObj, discObj, ← e₀.sum_comp]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← e₁.sum_comp]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [w, (h₀ i).1, (h₁ j).1]

private lemma exists_equiv_posAtoms_of_sum_eq {Ω : Type*} [MeasurableSpace Ω]
    {A : Set (Measure Ω)} (hId : IsIdentifiableMixtureFamily A) [DecidableEq A]
    {J J' : Type*} [Fintype J] [Fintype J']
    {lam : J → ℝ} (hlam : IsWeightVec lam) {μ : J → A}
    {lam' : J' → ℝ} (hlam' : IsWeightVec lam') {μ' : J' → A}
    (hmix : (∑ j, ENNReal.ofReal (lam j) • (μ j).1) =
      ∑ j', ENNReal.ofReal (lam' j') • (μ' j').1) :
    ∃ e : posAtoms lam μ ≃ posAtoms lam' μ',
      ∀ a, (e a).1 = a.1 ∧ mergedWeight lam' μ' (e a).1 = mergedWeight lam μ a.1 := by
  let e₀ := (Fintype.equivFin (posAtoms lam μ)).symm
  let e₀' := (Fintype.equivFin (posAtoms lam' μ')).symm
  have hp := isPosWeightVec_mergedWeight hlam μ
  have hp' := isPosWeightVec_mergedWeight hlam' μ'
  have hw₀ : IsWeightVec (fun k ↦ mergedWeight lam μ (e₀ k).1) :=
    ⟨fun k ↦ (hp.pos (e₀ k)).le, by
      rw [e₀.sum_comp (fun a : posAtoms lam μ ↦ mergedWeight lam μ a.1)]
      exact hp.sum_eq_one⟩
  have hw₀' : IsWeightVec (fun k ↦ mergedWeight lam' μ' (e₀' k).1) :=
    ⟨fun k ↦ (hp'.pos (e₀' k)).le, by
      rw [e₀'.sum_comp (fun a : posAtoms lam' μ' ↦ mergedWeight lam' μ' a.1)]
      exact hp'.sum_eq_one⟩
  have hinj : Function.Injective (fun k ↦ ((e₀ k).1 : A).1) :=
    fun _ _ h ↦ e₀.injective (Subtype.ext (Subtype.ext h))
  have hinj' : Function.Injective (fun k ↦ ((e₀' k).1 : A).1) :=
    fun _ _ h ↦ e₀'.injective (Subtype.ext (Subtype.ext h))
  have hsum : (∑ k, ENNReal.ofReal (mergedWeight lam μ (e₀ k).1) • ((e₀ k).1 : A).1) =
      ∑ k', ENNReal.ofReal (mergedWeight lam' μ' (e₀' k').1) • ((e₀' k').1 : A).1 := by
    rw [e₀.sum_comp (fun a : posAtoms lam μ ↦
        ENNReal.ofReal (mergedWeight lam μ a.1) • (a.1 : Measure Ω)),
      e₀'.sum_comp (fun a : posAtoms lam' μ' ↦
        ENNReal.ofReal (mergedWeight lam' μ' a.1) • (a.1 : Measure Ω)),
      sum_smul_mergedWeight_eq hlam μ Subtype.val,
      sum_smul_mergedWeight_eq hlam' μ' Subtype.val, hmix]
  obtain ⟨_, e_fin, he_fin⟩ := hId.eq_card_and_equiv_of_isWeightVec hinj (fun k ↦ (e₀ k).1.2)
    hinj' (fun k ↦ (e₀' k).1.2) hw₀ (fun k ↦ hp.pos (e₀ k)) hw₀' (fun k ↦ hp'.pos (e₀' k)) hsum
  refine ⟨e₀.symm.trans (e_fin.trans e₀'), fun a ↦ ?_⟩
  obtain ⟨hm, hw⟩ := he_fin (e₀.symm a)
  simp only [Equiv.trans_apply, Equiv.apply_symm_apply] at hm hw ⊢
  exact ⟨Subtype.ext hm, hw⟩

private lemma image_discObj_congr_repr {Ω : Type*} [MeasurableSpace Ω]
    {A : Set (Measure Ω)} (hId : IsIdentifiableMixtureFamily A) (c : A → A → ℝ)
    {J₀ J₀' J₁ J₁' : Type*} [Fintype J₀] [Fintype J₀'] [Fintype J₁] [Fintype J₁']
    {lam₀ : J₀ → ℝ} (hlam₀ : IsWeightVec lam₀) {μ₀ : J₀ → A}
    {lam₀' : J₀' → ℝ} (hlam₀' : IsWeightVec lam₀') {μ₀' : J₀' → A}
    (hmix₀ : (∑ j₀, ENNReal.ofReal (lam₀ j₀) • (μ₀ j₀).1) =
      ∑ j₀', ENNReal.ofReal (lam₀' j₀') • (μ₀' j₀').1)
    {lam₁ : J₁ → ℝ} (hlam₁ : IsWeightVec lam₁) {μ₁ : J₁ → A}
    {lam₁' : J₁' → ℝ} (hlam₁' : IsWeightVec lam₁') {μ₁' : J₁' → A}
    (hmix₁ : (∑ j₁, ENNReal.ofReal (lam₁ j₁) • (μ₁ j₁).1) =
      ∑ j₁', ENNReal.ofReal (lam₁' j₁') • (μ₁' j₁').1) :
    discObj c μ₀ μ₁ '' {w | IsDiscreteCoupling lam₀ lam₁ w} =
      discObj c μ₀' μ₁' '' {w' | IsDiscreteCoupling lam₀' lam₁' w'} := by
  classical
  obtain ⟨e₀, he₀⟩ := exists_equiv_posAtoms_of_sum_eq hId hlam₀ hlam₀' hmix₀
  obtain ⟨e₁, he₁⟩ := exists_equiv_posAtoms_of_sum_eq hId hlam₁ hlam₁' hmix₁
  rw [image_discObj_mergedWeight_left c hlam₀ μ₀ lam₁ μ₁,
    image_discObj_swap c _ Subtype.val lam₁ μ₁,
    image_discObj_mergedWeight_left (fun b a ↦ c a b) hlam₁ μ₁ _ Subtype.val,
    ← image_discObj_swap c _ Subtype.val _ Subtype.val,
    image_discObj_mergedWeight_left c hlam₀' μ₀' lam₁' μ₁',
    image_discObj_swap c _ Subtype.val lam₁' μ₁',
    image_discObj_mergedWeight_left (fun b a ↦ c a b) hlam₁' μ₁' _ Subtype.val,
    ← image_discObj_swap c _ Subtype.val _ Subtype.val]
  exact image_discObj_equiv c e₀ e₁ he₀ he₁

/-- **Representation invariance of `discreteMixtureDist`**. Under mixture identifiability of `A`,
any two finite probability representations `(lam₀, μ₀)` and `(lam₀', μ₀')` of the same mixture
measure (including representations with zero weights or duplicate atoms) and any two
representations `(lam₁, μ₁)` and `(lam₁', μ₁')` of a second mixture measure yield identical values
of `discreteMixtureDist`. -/
theorem discreteMixtureDist_congr_repr {Ω : Type*} [MeasurableSpace Ω]
    {A : Set (Measure Ω)} (hId : IsIdentifiableMixtureFamily A) (W : A → A → ℝ) (φ : ℝ → ℝ)
    {J₀ J₀' J₁ J₁' : Type*} [Fintype J₀] [Fintype J₀'] [Fintype J₁] [Fintype J₁']
    {lam₀ : J₀ → ℝ} (hlam₀ : IsWeightVec lam₀) {μ₀ : J₀ → A}
    {lam₀' : J₀' → ℝ} (hlam₀' : IsWeightVec lam₀') {μ₀' : J₀' → A}
    (hmix₀ : (∑ j₀, ENNReal.ofReal (lam₀ j₀) • (μ₀ j₀).1) =
      ∑ j₀', ENNReal.ofReal (lam₀' j₀') • (μ₀' j₀').1)
    {lam₁ : J₁ → ℝ} (hlam₁ : IsWeightVec lam₁) {μ₁ : J₁ → A}
    {lam₁' : J₁' → ℝ} (hlam₁' : IsWeightVec lam₁') {μ₁' : J₁' → A}
    (hmix₁ : (∑ j₁, ENNReal.ofReal (lam₁ j₁) • (μ₁ j₁).1) =
      ∑ j₁', ENNReal.ofReal (lam₁' j₁') • (μ₁' j₁').1) :
    discreteMixtureDist W φ lam₀ μ₀ lam₁ μ₁ =
      discreteMixtureDist W φ lam₀' μ₀' lam₁' μ₁' := by
  rw [discreteMixtureDist_def, discreteMixtureDist_def]
  change Real.invNonneg φ (sInf (discObj (fun a b ↦ φ (W a b)) μ₀ μ₁ '' _)) =
    Real.invNonneg φ (sInf (discObj (fun a b ↦ φ (W a b)) μ₀' μ₁' '' _))
  rw [image_discObj_congr_repr hId _ hlam₀ hlam₀' hmix₀ hlam₁ hlam₁' hmix₁]

/-- Mixture distance $W_{\mathcal{A}, \varphi}(\nu_0, \nu_1)$ on `mixtureFamily A`, defined by
evaluating `discreteMixtureDist W φ` on a witness parameterization of `ν₀` and `ν₁`; under
`IsIdentifiableMixtureFamily A`, `mixtureDist_eq_discreteMixtureDist` proves independence of the
chosen parameterizations. -/
def mixtureDist {Ω : Type*} [MeasurableSpace Ω] (A : Set (Measure Ω))
    (W : A → A → ℝ) (φ : ℝ → ℝ) (ν₀ ν₁ : mixtureFamily A) : ℝ :=
  let h₀ := (mem_mixtureFamily_iff.mp ν₀.2)
  let h₁ := (mem_mixtureFamily_iff.mp ν₁.2)
  let μ₀ := h₀.choose_spec.choose_spec.choose
  let lam₀ := h₀.choose_spec.choose_spec.choose_spec.choose
  let hμ₀ := h₀.choose_spec.choose_spec.choose_spec.choose_spec.1
  let μ₁ := h₁.choose_spec.choose_spec.choose
  let lam₁ := h₁.choose_spec.choose_spec.choose_spec.choose
  let hμ₁ := h₁.choose_spec.choose_spec.choose_spec.choose_spec.1
  discreteMixtureDist W φ lam₀ (fun j ↦ ⟨μ₀ j, hμ₀ j⟩) lam₁ (fun j ↦ ⟨μ₁ j, hμ₁ j⟩)

/-- Definitional equation for `mixtureDist`. -/
theorem mixtureDist_def {Ω : Type*} [MeasurableSpace Ω] (A : Set (Measure Ω))
    (W : A → A → ℝ) (φ : ℝ → ℝ) (ν₀ ν₁ : mixtureFamily A) :
    mixtureDist A W φ ν₀ ν₁ =
      let h₀ := (mem_mixtureFamily_iff.mp ν₀.2)
      let h₁ := (mem_mixtureFamily_iff.mp ν₁.2)
      discreteMixtureDist W φ
        h₀.choose_spec.choose_spec.choose_spec.choose
        (fun j ↦ ⟨h₀.choose_spec.choose_spec.choose j,
          h₀.choose_spec.choose_spec.choose_spec.choose_spec.1 j⟩)
        h₁.choose_spec.choose_spec.choose_spec.choose
        (fun j ↦ ⟨h₁.choose_spec.choose_spec.choose j,
          h₁.choose_spec.choose_spec.choose_spec.choose_spec.1 j⟩) := by
  rfl

/-- Under `IsIdentifiableMixtureFamily A`, `mixtureDist A W φ ν₀ ν₁` equals
`discreteMixtureDist W φ lam₀ μ₀ lam₁ μ₁` for **every** finite probability representation
`(lam₀, μ₀)` of `ν₀.1` and `(lam₁, μ₁)` of `ν₁.1`. -/
theorem mixtureDist_eq_discreteMixtureDist {Ω : Type*} [MeasurableSpace Ω]
    {A : Set (Measure Ω)} (hId : IsIdentifiableMixtureFamily A) (W : A → A → ℝ) (φ : ℝ → ℝ)
    (ν₀ ν₁ : mixtureFamily A) {J₀ J₁ : Type*} [Fintype J₀] [Fintype J₁]
    {lam₀ : J₀ → ℝ} (hlam₀ : IsWeightVec lam₀) {μ₀ : J₀ → A}
    (hν₀ : ν₀.1 = ∑ j₀, ENNReal.ofReal (lam₀ j₀) • (μ₀ j₀).1)
    {lam₁ : J₁ → ℝ} (hlam₁ : IsWeightVec lam₁) {μ₁ : J₁ → A}
    (hν₁ : ν₁.1 = ∑ j₁, ENNReal.ofReal (lam₁ j₁) • (μ₁ j₁).1) :
    mixtureDist A W φ ν₀ ν₁ = discreteMixtureDist W φ lam₀ μ₀ lam₁ μ₁ := by
  rw [mixtureDist_def]
  dsimp only
  let h₀ := mem_mixtureFamily_iff.mp ν₀.2
  let h₁ := mem_mixtureFamily_iff.mp ν₁.2
  have hspec₀ := h₀.choose_spec.choose_spec.choose_spec.choose_spec
  have hspec₁ := h₁.choose_spec.choose_spec.choose_spec.choose_spec
  exact discreteMixtureDist_congr_repr hId W φ hspec₀.2.1 hlam₀ (hspec₀.2.2.symm.trans hν₀)
    hspec₁.2.1 hlam₁ (hspec₁.2.2.symm.trans hν₁)

private lemma exists_posRepr_of_mem_mixtureFamily {Ω : Type*} [MeasurableSpace Ω]
    {A : Set (Measure Ω)} (ν : mixtureFamily A) :
    ∃ (J : ℕ) (_ : NeZero J) (lam : Fin J → ℝ) (μ : Fin J → A),
      IsPosWeightVec lam ∧ Function.Injective (fun j ↦ (μ j).1) ∧
        ν.1 = ∑ j, ENNReal.ofReal (lam j) • (μ j).1 := by
  classical
  obtain ⟨J₀, _, μ₀_raw, lam₀, hμ₀_mem, hlam₀, hν_eq⟩ := mem_mixtureFamily_iff.mp ν.2
  let μ₀ : Fin J₀ → A := fun j ↦ ⟨μ₀_raw j, hμ₀_mem j⟩
  let S := posAtoms lam₀ μ₀
  have hp := isPosWeightVec_mergedWeight hlam₀ μ₀
  have hne : Nonempty S := hp.isWeightVec.nonempty
  have hpos_card : 0 < Fintype.card S := Fintype.card_pos_iff.mpr hne
  let e : Fin (Fintype.card S) ≃ S := (Fintype.equivFin S).symm
  refine ⟨Fintype.card S, ⟨hpos_card.ne'⟩, fun k ↦ mergedWeight lam₀ μ₀ (e k).1,
    fun k ↦ (e k).1, ?_, ?_, ?_⟩
  · rw [isPosWeightVec_iff]
    exact ⟨fun k ↦ hp.pos (e k), by
      rw [e.sum_comp (fun a : S ↦ mergedWeight lam₀ μ₀ a.1)]
      exact hp.sum_eq_one⟩
  · intro k₁ k₂ hk
    exact e.injective (Subtype.ext (Subtype.ext hk))
  · rw [e.sum_comp (fun a : S ↦ ENNReal.ofReal (mergedWeight lam₀ μ₀ a.1) • (a.1 : Measure Ω)),
      sum_smul_mergedWeight_eq hlam₀ μ₀ Subtype.val]
    exact hν_eq

private lemma atom_nonneg_of_metric {α : Type*} {W : α → α → ℝ}
    (hW_self : ∀ a, W a a = 0) (hW_comm : ∀ a b, W a b = W b a)
    (hW_triangle : ∀ a b c, W a c ≤ W a b + W b c) (a b : α) :
    0 ≤ W a b := by
  have h1 := hW_triangle a b a
  rw [hW_self a, hW_comm b a] at h1
  linarith

/-- Restriction of `mixtureDist` to singleton atomic mixtures recovers the underlying atomic
distance `W`. -/
theorem mixtureDist_self_mem_mixtureFamily {Ω : Type*} [MeasurableSpace Ω]
    {A : Set (Measure Ω)} (hId : IsIdentifiableMixtureFamily A) {W : A → A → ℝ} {φ : ℝ → ℝ}
    (hφ : Real.IsMatkowskiMinkowski φ) (hW_nonneg : ∀ a b : A, 0 ≤ W a b)
    {μ₀ μ₁ : Measure Ω} (hμ₀ : μ₀ ∈ A) (hμ₁ : μ₁ ∈ A) :
    mixtureDist A W φ ⟨μ₀, self_mem_mixtureFamily hμ₀⟩ ⟨μ₁, self_mem_mixtureFamily hμ₁⟩ =
      W ⟨μ₀, hμ₀⟩ ⟨μ₁, hμ₁⟩ := by
  have h1 : IsWeightVec (fun _ : Fin 1 ↦ (1 : ℝ)) := ⟨fun _ ↦ zero_le_one, by simp⟩
  rw [mixtureDist_eq_discreteMixtureDist hId W φ _ _
    h1 (μ₀ := fun _ ↦ ⟨μ₀, hμ₀⟩) (by simp) h1 (μ₁ := fun _ ↦ ⟨μ₁, hμ₁⟩) (by simp)]
  obtain ⟨w, hw, h_eq⟩ := exists_isDiscreteCoupling_discreteMixtureDist_eq W φ h1 h1
    (fun _ : Fin 1 ↦ (⟨μ₀, hμ₀⟩ : A)) (fun _ : Fin 1 ↦ (⟨μ₁, hμ₁⟩ : A))
  have hw00 : w 0 0 = 1 := by simpa using hw.sum_snd 0
  rw [h_eq.2]
  simp only [Fin.sum_univ_one, hw00, one_mul]
  exact Real.invNonneg_apply_self hφ.bijOn hφ.strictMonoOn (hW_nonneg _ _)

/-- Nonnegativity of `mixtureDist` for any Matkowski–Minkowski generator `φ`. -/
theorem mixtureDist_nonneg {Ω : Type*} [MeasurableSpace Ω] {A : Set (Measure Ω)}
    (W : A → A → ℝ) {φ : ℝ → ℝ} (hφ : Real.IsMatkowskiMinkowski φ)
    (ν₀ ν₁ : mixtureFamily A) :
    0 ≤ mixtureDist A W φ ν₀ ν₁ := by
  rw [mixtureDist_def]
  dsimp only
  rw [discreteMixtureDist_def]
  exact Real.invNonneg_nonneg hφ.bijOn _

/-- Symmetry of `mixtureDist` under symmetry of the atomic metric `W`. -/
theorem mixtureDist_comm {Ω : Type*} [MeasurableSpace Ω] {A : Set (Measure Ω)}
    (hId : IsIdentifiableMixtureFamily A) {W : A → A → ℝ} (hW_comm : ∀ a b : A, W a b = W b a)
    (φ : ℝ → ℝ) (ν₀ ν₁ : mixtureFamily A) :
    mixtureDist A W φ ν₀ ν₁ = mixtureDist A W φ ν₁ ν₀ := by
  obtain ⟨J₀, _, lam₀, μ₀, hp₀, _, hν₀⟩ := exists_posRepr_of_mem_mixtureFamily ν₀
  obtain ⟨J₁, _, lam₁, μ₁, hp₁, _, hν₁⟩ := exists_posRepr_of_mem_mixtureFamily ν₁
  rw [mixtureDist_eq_discreteMixtureDist hId W φ ν₀ ν₁ hp₀.isWeightVec hν₀ hp₁.isWeightVec hν₁,
    mixtureDist_eq_discreteMixtureDist hId W φ ν₁ ν₀ hp₁.isWeightVec hν₁ hp₀.isWeightVec hν₀,
    discreteMixtureDist_def, discreteMixtureDist_def]
  change Real.invNonneg φ (sInf (discObj (fun a b ↦ φ (W a b)) μ₀ μ₁ '' _)) =
    Real.invNonneg φ (sInf (discObj (fun a b ↦ φ (W a b)) μ₁ μ₀ '' _))
  rw [image_discObj_swap]
  have hfun : (fun b a : A ↦ φ (W a b)) = fun b a : A ↦ φ (W b a) := by
    ext b a; rw [hW_comm]
  rw [hfun]

/-- Self-distance vanishes for `mixtureDist`. -/
theorem mixtureDist_self {Ω : Type*} [MeasurableSpace Ω] {A : Set (Measure Ω)}
    (hId : IsIdentifiableMixtureFamily A) {W : A → A → ℝ} {φ : ℝ → ℝ}
    (hφ : Real.IsMatkowskiMinkowski φ) (hW_self : ∀ a : A, W a a = 0)
    (hW_comm : ∀ a b : A, W a b = W b a)
    (hW_triangle : ∀ a b c : A, W a c ≤ W a b + W b c) (ν : mixtureFamily A) :
    mixtureDist A W φ ν ν = 0 := by
  obtain ⟨J, _, lam, μ, hp, _, hν⟩ := exists_posRepr_of_mem_mixtureFamily ν
  have hW_nn := atom_nonneg_of_metric hW_self hW_comm hW_triangle
  have hle : mixtureDist A W φ ν ν ≤ 0 := by
    rw [mixtureDist_eq_discreteMixtureDist hId W φ ν ν hp.isWeightVec hν hp.isWeightVec hν]
    refine (discreteMixtureDist_le_of_isDiscreteCoupling hφ hW_nn hp.isWeightVec hp.isWeightVec
      μ μ (isDiscreteCoupling_diag hp.isWeightVec.nonneg)).trans_eq ?_
    have hsum : (∑ j₀ : Fin J, ∑ j₁ : Fin J,
        (if j₀ = j₁ then lam j₀ else 0) * φ (W (μ j₀) (μ j₁))) = 0 := by
      refine Finset.sum_eq_zero fun j₀ _ ↦ Finset.sum_eq_zero fun j₁ _ ↦ ?_
      split_ifs with h
      · subst h; rw [hW_self, hφ.map_zero, mul_zero]
      · simp
    rw [hsum, hφ.invNonneg_zero]
  exact le_antisymm hle (mixtureDist_nonneg W hφ ν ν)

/-- Definiteness of `mixtureDist`: vanishing distance characterizes equality in
`mixtureFamily A`. -/
theorem mixtureDist_eq_zero_iff {Ω : Type*} [MeasurableSpace Ω] {A : Set (Measure Ω)}
    (hId : IsIdentifiableMixtureFamily A) {W : A → A → ℝ} {φ : ℝ → ℝ}
    (hφ : Real.IsMatkowskiMinkowski φ) (hW_self : ∀ a : A, W a a = 0)
    (hW_comm : ∀ a b : A, W a b = W b a)
    (hW_triangle : ∀ a b c : A, W a c ≤ W a b + W b c)
    (hW_eq_zero : ∀ a b : A, W a b = 0 → a = b) (ν₀ ν₁ : mixtureFamily A) :
    mixtureDist A W φ ν₀ ν₁ = 0 ↔ ν₀ = ν₁ := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ mixtureDist_self hId hφ hW_self hW_comm hW_triangle ν₀⟩
  obtain ⟨J₀, _, lam₀, μ₀, hp₀, _, hν₀⟩ := exists_posRepr_of_mem_mixtureFamily ν₀
  obtain ⟨J₁, _, lam₁, μ₁, hp₁, _, hν₁⟩ := exists_posRepr_of_mem_mixtureFamily ν₁
  have hW_nn := atom_nonneg_of_metric hW_self hW_comm hW_triangle
  rw [mixtureDist_eq_discreteMixtureDist hId W φ ν₀ ν₁ hp₀.isWeightVec hν₀
    hp₁.isWeightVec hν₁] at h0
  obtain ⟨w, hw, _, hd⟩ := exists_isDiscreteCoupling_discreteMixtureDist_eq W φ
    hp₀.isWeightVec hp₁.isWeightVec μ₀ μ₁
  rw [hd] at h0
  have hsum_nn : 0 ≤ ∑ j₀, ∑ j₁, w j₀ j₁ * φ (W (μ₀ j₀) (μ₁ j₁)) :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (hw.nonneg i j) (hφ.bijOn.mapsTo (hW_nn _ _))
  have hsum_zero : (∑ j₀, ∑ j₁, w j₀ j₁ * φ (W (μ₀ j₀) (μ₁ j₁))) = 0 := by
    have := congrArg φ h0
    rwa [Real.apply_invNonneg hφ.bijOn hsum_nn, hφ.map_zero] at this
  have hterm_zero : ∀ j₀ j₁, w j₀ j₁ * φ (W (μ₀ j₀) (μ₁ j₁)) = 0 := by
    intro j₀ j₁
    have hrow := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (hw.nonneg i j)
        (hφ.bijOn.mapsTo (hW_nn _ _))).mp hsum_zero j₀ (Finset.mem_univ j₀)
    exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      mul_nonneg (hw.nonneg j₀ j) (hφ.bijOn.mapsTo (hW_nn _ _))).mp hrow j₁ (Finset.mem_univ j₁)
  have hcell_eq : ∀ j₀ j₁,
      ENNReal.ofReal (w j₀ j₁) • (μ₀ j₀).1 = ENNReal.ofReal (w j₀ j₁) • (μ₁ j₁).1 := by
    intro j₀ j₁
    rcases mul_eq_zero.mp (hterm_zero j₀ j₁) with hw0 | hφ0
    · simp [hw0]
    · have hW0 : W (μ₀ j₀) (μ₁ j₁) = 0 := by
        have h1 := congrArg (Real.invNonneg φ) hφ0
        rwa [Real.invNonneg_apply_self hφ.bijOn hφ.strictMonoOn (hW_nn _ _),
          hφ.invNonneg_zero] at h1
      rw [hW_eq_zero _ _ hW0]
  apply Subtype.ext
  calc
    ν₀.1 = ∑ j₀, ENNReal.ofReal (lam₀ j₀) • (μ₀ j₀).1 := hν₀
    _ = ∑ j₀, ∑ j₁, ENNReal.ofReal (w j₀ j₁) • (μ₀ j₀).1 := by
          refine Finset.sum_congr rfl fun j₀ _ ↦ ?_
          rw [← hw.sum_snd j₀, ENNReal.ofReal_sum_of_nonneg (fun j₁ _ ↦ hw.nonneg j₀ j₁),
            Finset.sum_smul]
    _ = ∑ j₀, ∑ j₁, ENNReal.ofReal (w j₀ j₁) • (μ₁ j₁).1 :=
          Finset.sum_congr rfl fun j₀ _ ↦ Finset.sum_congr rfl fun j₁ _ ↦ hcell_eq j₀ j₁
    _ = ∑ j₁, ENNReal.ofReal (lam₁ j₁) • (μ₁ j₁).1 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
          rw [← Finset.sum_smul, ← ENNReal.ofReal_sum_of_nonneg (fun j₀ _ ↦ hw.nonneg j₀ j₁),
            hw.sum_fst j₁]
    _ = ν₁.1 := hν₁.symm

/-- **Triangle inequality for `mixtureDist`** via discrete coupling gluing on reduced
positive-weight mixture representations and the discrete generalized Minkowski inequality. -/
theorem mixtureDist_triangle {Ω : Type*} [MeasurableSpace Ω] {A : Set (Measure Ω)}
    (hId : IsIdentifiableMixtureFamily A) {W : A → A → ℝ} {φ : ℝ → ℝ}
    (hφ : Real.IsMatkowskiMinkowski φ) (hW_self : ∀ a : A, W a a = 0)
    (hW_comm : ∀ a b : A, W a b = W b a)
    (hW_triangle : ∀ a b c : A, W a c ≤ W a b + W b c)
    (ν₁ ν₀ ν₂ : mixtureFamily A) :
    mixtureDist A W φ ν₁ ν₂ ≤ mixtureDist A W φ ν₁ ν₀ + mixtureDist A W φ ν₀ ν₂ := by
  obtain ⟨J₀, _, lam₀, μ₀, hp₀, _, hν₀⟩ := exists_posRepr_of_mem_mixtureFamily ν₀
  obtain ⟨J₁, _, lam₁, μ₁, hp₁, _, hν₁⟩ := exists_posRepr_of_mem_mixtureFamily ν₁
  obtain ⟨J₂, _, lam₂, μ₂, hp₂, _, hν₂⟩ := exists_posRepr_of_mem_mixtureFamily ν₂
  have hW_nn := atom_nonneg_of_metric hW_self hW_comm hW_triangle
  obtain ⟨w01, hw01, _, hd01⟩ := exists_isDiscreteCoupling_discreteMixtureDist_eq W φ
    hp₀.isWeightVec hp₁.isWeightVec μ₀ μ₁
  obtain ⟨w02, hw02, _, hd02⟩ := exists_isDiscreteCoupling_discreteMixtureDist_eq W φ
    hp₀.isWeightVec hp₂.isWeightVec μ₀ μ₂
  let α : Fin J₀ × Fin J₁ × Fin J₂ → ℝ := fun p ↦ w01 p.1 p.2.1 * w02 p.1 p.2.2 / lam₀ p.1
  have hα_nn : ∀ p, 0 ≤ α p := fun p ↦
    div_nonneg (mul_nonneg (hw01.nonneg _ _) (hw02.nonneg _ _)) (hp₀.pos p.1).le
  have hα_wt : IsWeightVec α := by
    refine ⟨hα_nn, ?_⟩
    rw [Fintype.sum_prod_type]
    calc
      (∑ j₀, ∑ q : Fin J₁ × Fin J₂, w01 j₀ q.1 * w02 j₀ q.2 / lam₀ j₀)
          = ∑ j₀, ((∑ j₁, w01 j₀ j₁) * (∑ j₂, w02 j₀ j₂)) / lam₀ j₀ := by
          refine Finset.sum_congr rfl fun j₀ _ ↦ ?_
          rw [Fintype.sum_prod_type]
          simp_rw [← Finset.sum_div]
          rw [Finset.sum_mul]
          exact congrArg (· / lam₀ j₀)
            (Finset.sum_congr rfl fun j₁ _ ↦ (Finset.mul_sum _ _ _).symm)
      _ = ∑ j₀, lam₀ j₀ := Finset.sum_congr rfl fun j₀ _ ↦ by
          rw [hw01.sum_snd j₀, hw02.sum_snd j₀, mul_div_cancel_right₀ _ (hp₀.pos j₀).ne']
      _ = 1 := hp₀.sum_eq_one
  let w12 : Fin J₁ → Fin J₂ → ℝ := fun j₁ j₂ ↦ ∑ j₀, α (j₀, j₁, j₂)
  have hw12 : IsDiscreteCoupling lam₁ lam₂ w12 := by
    refine ⟨fun j₁ j₂ ↦ Finset.sum_nonneg fun j₀ _ ↦ hα_nn (j₀, j₁, j₂),
      fun j₁ ↦ ?_, fun j₂ ↦ ?_⟩
    · dsimp only [w12, α]
      rw [Finset.sum_comm]
      calc
        (∑ j₀, ∑ j₂, w01 j₀ j₁ * w02 j₀ j₂ / lam₀ j₀)
            = ∑ j₀, w01 j₀ j₁ := Finset.sum_congr rfl fun j₀ _ ↦ by
            rw [← Finset.sum_div, ← Finset.mul_sum, hw02.sum_snd j₀,
              mul_div_cancel_right₀ _ (hp₀.pos j₀).ne']
        _ = lam₁ j₁ := hw01.sum_fst j₁
    · dsimp only [w12, α]
      rw [Finset.sum_comm]
      calc
        (∑ j₀, ∑ j₁, w01 j₀ j₁ * w02 j₀ j₂ / lam₀ j₀)
            = ∑ j₀, w02 j₀ j₂ := Finset.sum_congr rfl fun j₀ _ ↦ by
            rw [← Finset.sum_div, ← Finset.sum_mul, hw01.sum_snd j₀,
              mul_comm (lam₀ j₀), mul_div_cancel_right₀ _ (hp₀.pos j₀).ne']
        _ = lam₂ j₂ := hw02.sum_fst j₂
  have h12_sum : (∑ j₁, ∑ j₂, w12 j₁ j₂ * φ (W (μ₁ j₁) (μ₂ j₂))) =
      ∑ p : Fin J₀ × Fin J₁ × Fin J₂, α p * φ (W (μ₁ p.2.1) (μ₂ p.2.2)) := by
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, w12, Finset.sum_mul]
    exact (Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_comm).trans Finset.sum_comm
  have htri_sum : (∑ p : Fin J₀ × Fin J₁ × Fin J₂, α p * φ (W (μ₁ p.2.1) (μ₂ p.2.2))) ≤
      ∑ p : Fin J₀ × Fin J₁ × Fin J₂,
        α p * φ (W (μ₀ p.1) (μ₁ p.2.1) + W (μ₀ p.1) (μ₂ p.2.2)) := by
    refine Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_left
      (hφ.monotoneOn (hW_nn _ _) (add_nonneg (hW_nn _ _) (hW_nn _ _)) ?_) (hα_nn p)
    calc
      W (μ₁ p.2.1) (μ₂ p.2.2) ≤ W (μ₁ p.2.1) (μ₀ p.1) + W (μ₀ p.1) (μ₂ p.2.2) :=
        hW_triangle _ _ _
      _ = W (μ₀ p.1) (μ₁ p.2.1) + W (μ₀ p.1) (μ₂ p.2.2) := by rw [hW_comm (μ₁ p.2.1)]
  have h01_sum : (∑ p : Fin J₀ × Fin J₁ × Fin J₂, α p * φ (W (μ₀ p.1) (μ₁ p.2.1))) =
      ∑ j₀, ∑ j₁, w01 j₀ j₁ * φ (W (μ₀ j₀) (μ₁ j₁)) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j₀ _ ↦ ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
    dsimp only [α]
    calc
      (∑ j₂, w01 j₀ j₁ * w02 j₀ j₂ / lam₀ j₀ * φ (W (μ₀ j₀) (μ₁ j₁)))
          = (w01 j₀ j₁ * (∑ j₂, w02 j₀ j₂) / lam₀ j₀) * φ (W (μ₀ j₀) (μ₁ j₁)) := by
          rw [← Finset.sum_mul, ← Finset.sum_div, ← Finset.mul_sum]
      _ = w01 j₀ j₁ * φ (W (μ₀ j₀) (μ₁ j₁)) := by
          rw [hw02.sum_snd j₀, mul_div_cancel_right₀ _ (hp₀.pos j₀).ne']
  have h02_sum : (∑ p : Fin J₀ × Fin J₁ × Fin J₂, α p * φ (W (μ₀ p.1) (μ₂ p.2.2))) =
      ∑ j₀, ∑ j₂, w02 j₀ j₂ * φ (W (μ₀ j₀) (μ₂ j₂)) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j₀ _ ↦ ?_
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
    dsimp only [α]
    calc
      (∑ j₁, w01 j₀ j₁ * w02 j₀ j₂ / lam₀ j₀ * φ (W (μ₀ j₀) (μ₂ j₂)))
          = ((∑ j₁, w01 j₀ j₁) * w02 j₀ j₂ / lam₀ j₀) * φ (W (μ₀ j₀) (μ₂ j₂)) := by
          rw [← Finset.sum_mul, ← Finset.sum_div, ← Finset.sum_mul]
      _ = w02 j₀ j₂ * φ (W (μ₀ j₀) (μ₂ j₂)) := by
          rw [hw01.sum_snd j₀, mul_comm (lam₀ j₀), mul_div_cancel_right₀ _ (hp₀.pos j₀).ne']
  rw [mixtureDist_comm hId hW_comm φ ν₁ ν₀,
    mixtureDist_eq_discreteMixtureDist hId W φ ν₁ ν₂ hp₁.isWeightVec hν₁ hp₂.isWeightVec hν₂,
    mixtureDist_eq_discreteMixtureDist hId W φ ν₀ ν₁ hp₀.isWeightVec hν₀ hp₁.isWeightVec hν₁,
    mixtureDist_eq_discreteMixtureDist hId W φ ν₀ ν₂ hp₀.isWeightVec hν₀ hp₂.isWeightVec hν₂,
    hd01, hd02]
  calc
    discreteMixtureDist W φ lam₁ μ₁ lam₂ μ₂
        ≤ Real.invNonneg φ (∑ j₁, ∑ j₂, w12 j₁ j₂ * φ (W (μ₁ j₁) (μ₂ j₂))) :=
          discreteMixtureDist_le_of_isDiscreteCoupling hφ hW_nn hp₁.isWeightVec
            hp₂.isWeightVec μ₁ μ₂ hw12
    _ = Real.invNonneg φ (∑ p, α p * φ (W (μ₁ p.2.1) (μ₂ p.2.2))) := by rw [h12_sum]
    _ ≤ Real.invNonneg φ (∑ p, α p * φ (W (μ₀ p.1) (μ₁ p.2.1) + W (μ₀ p.1) (μ₂ p.2.2))) :=
          hφ.monotoneOn_invNonneg
            (Finset.sum_nonneg fun p _ ↦
              mul_nonneg (hα_nn p) (hφ.bijOn.mapsTo (hW_nn _ _)))
            (Finset.sum_nonneg fun p _ ↦
              mul_nonneg (hα_nn p) (hφ.bijOn.mapsTo (add_nonneg (hW_nn _ _) (hW_nn _ _))))
            htri_sum
    _ ≤ Real.invNonneg φ (∑ p, α p * φ (W (μ₀ p.1) (μ₁ p.2.1))) +
          Real.invNonneg φ (∑ p, α p * φ (W (μ₀ p.1) (μ₂ p.2.2))) :=
          hφ.invNonneg_sum_add_le hα_wt (fun _ ↦ hW_nn _ _) (fun _ ↦ hW_nn _ _)
    _ = Real.invNonneg φ (∑ j₀, ∑ j₁, w01 j₀ j₁ * φ (W (μ₀ j₀) (μ₁ j₁))) +
          Real.invNonneg φ (∑ j₀, ∑ j₂, w02 j₀ j₂ * φ (W (μ₀ j₀) (μ₂ j₂))) := by
          rw [h01_sum, h02_sum]

/-- **Metric space structure on `mixtureFamily A`** induced by `mixtureDist A W φ` under mixture
identifiability, atomic metric axioms, and `Real.IsMatkowskiMinkowski φ`. -/
@[instance_reducible]
def mixtureMetricSpace {Ω : Type*} [MeasurableSpace Ω] (A : Set (Measure Ω))
    (W : A → A → ℝ) {φ : ℝ → ℝ} (hId : IsIdentifiableMixtureFamily A)
    (hφ : Real.IsMatkowskiMinkowski φ) (hW_self : ∀ a : A, W a a = 0)
    (hW_comm : ∀ a b : A, W a b = W b a)
    (hW_triangle : ∀ a b c : A, W a c ≤ W a b + W b c)
    (hW_eq_zero : ∀ a b : A, W a b = 0 → a = b) :
    MetricSpace (mixtureFamily A) where
  dist := mixtureDist A W φ
  dist_self := mixtureDist_self hId hφ hW_self hW_comm hW_triangle
  dist_comm := mixtureDist_comm hId hW_comm φ
  dist_triangle := mixtureDist_triangle hId hφ hW_self hW_comm hW_triangle
  eq_of_dist_eq_zero {ν₀ ν₁} :=
    (mixtureDist_eq_zero_iff hId hφ hW_self hW_comm hW_triangle hW_eq_zero ν₀ ν₁).mp

/-- Evaluation of `dist` in `mixtureMetricSpace`. -/
@[simp]
theorem mixtureMetricSpace_dist_eq {Ω : Type*} [MeasurableSpace Ω] (A : Set (Measure Ω))
    (W : A → A → ℝ) {φ : ℝ → ℝ} (hId : IsIdentifiableMixtureFamily A)
    (hφ : Real.IsMatkowskiMinkowski φ) (hW_self : ∀ a : A, W a a = 0)
    (hW_comm : ∀ a b : A, W a b = W b a)
    (hW_triangle : ∀ a b c : A, W a c ≤ W a b + W b c)
    (hW_eq_zero : ∀ a b : A, W a b = 0 → a = b) (ν₀ ν₁ : mixtureFamily A) :
    @Dist.dist _ (mixtureMetricSpace A W hId hφ hW_self hW_comm hW_triangle hW_eq_zero).toDist
      ν₀ ν₁ = mixtureDist A W φ ν₀ ν₁ := by
  rfl

/-- **Constant-speed geodesics in `(mixtureFamily A, mixtureDist A W φ)`** for power generators
`φ x = x ^ p` (`1 ≤ p`) whenever the atomic metric space `(A, W)` admits constant-speed geodesics:
interpolating componentwise along an optimal discrete coupling `w*` produces a constant-speed
geodesic in `mixtureFamily A`. -/
theorem exists_mixtureGeodesic_of_rpow {Ω : Type*} [MeasurableSpace Ω] {A : Set (Measure Ω)}
    (hId : IsIdentifiableMixtureFamily A) {W : A → A → ℝ} {φ : ℝ → ℝ} {p : ℝ}
    (hp : 1 ≤ p) (hφ_rpow : ∀ x ≥ 0, φ x = x ^ p)
    (hW_self : ∀ a : A, W a a = 0) (hW_comm : ∀ a b : A, W a b = W b a)
    (hW_triangle : ∀ a b c : A, W a c ≤ W a b + W b c)
    {γ : A → A → ℝ → A} (hγ0 : ∀ a b, γ a b 0 = a) (hγ1 : ∀ a b, γ a b 1 = b)
    (hγ_geod : ∀ a b s t, s ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 →
      W (γ a b s) (γ a b t) = |s - t| * W a b)
    (ν₀ ν₁ : mixtureFamily A) :
    ∃ c : ℝ → mixtureFamily A, c 0 = ν₀ ∧ c 1 = ν₁ ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        mixtureDist A W φ (c s) (c t) = |s - t| * mixtureDist A W φ ν₀ ν₁ := by
  have hφ : Real.IsMatkowskiMinkowski φ := by
    let ψ : ℝ → ℝ := fun x ↦ x ^ p
    have hψ : Real.IsMatkowskiMinkowski ψ := Real.isMatkowskiMinkowski_rpow hp
    have hbij : BijOn φ (Ici 0) (Ici 0) :=
      ⟨fun x hx ↦ (hφ_rpow x hx).symm ▸ hψ.bijOn.mapsTo hx,
       fun x hx y hy hxy ↦ hψ.bijOn.injOn hx hy (by
         dsimp only [ψ]
         rw [← hφ_rpow x hx, ← hφ_rpow y hy, hxy]),
       fun y hy ↦ let ⟨x, hx, hxy⟩ := hψ.bijOn.surjOn hy; ⟨x, hx, (hφ_rpow x hx).trans hxy⟩⟩
    have hmono : StrictMonoOn φ (Ici 0) := fun x hx y hy hlt ↦ by
      rw [hφ_rpow x hx, hφ_rpow y hy]; exact hψ.strictMonoOn hx hy hlt
    have hinv : ∀ y ≥ 0, Real.invNonneg φ y = Real.invNonneg ψ y := fun y hy ↦ by
      have h0 : 0 ≤ Real.invNonneg ψ y := Real.invNonneg_nonneg hψ.bijOn y
      have h1 : φ (Real.invNonneg ψ y) = y :=
        (hφ_rpow _ h0).trans (Real.apply_invNonneg hψ.bijOn hy)
      calc
        Real.invNonneg φ y = Real.invNonneg φ (φ (Real.invNonneg ψ y)) := by rw [h1]
        _ = Real.invNonneg ψ y := Real.invNonneg_apply_self hbij hmono h0
    refine ⟨hbij, hmono, ?_⟩
    refine ⟨hψ.concaveOn.1, fun q hq r hr a b ha hb hab ↦ ?_⟩
    have hqr := hψ.concaveOn.2 hq hr ha hb hab
    have hconv : a • q + b • r ∈ Ici (0 : ℝ) ×ˢ Ici (0 : ℝ) := hψ.concaveOn.1 hq hr ha hb hab
    have hconj : ∀ z ∈ Ici (0 : ℝ) ×ˢ Ici (0 : ℝ),
        Real.matkowskiConjAdd φ z = Real.matkowskiConjAdd ψ z := fun z hz ↦ by
      have hs : 0 ≤ Real.invNonneg ψ z.1 + Real.invNonneg ψ z.2 :=
        add_nonneg (Real.invNonneg_nonneg hψ.bijOn z.1) (Real.invNonneg_nonneg hψ.bijOn z.2)
      rw [Real.matkowskiConjAdd_apply, Real.matkowskiConjAdd_apply,
        hinv z.1 hz.1, hinv z.2 hz.2, hφ_rpow _ hs]
    rwa [hconj q hq, hconj r hr, hconj (a • q + b • r) hconv]
  obtain ⟨J₀, hJ₀, lam₀, μ₀, hp₀, _, hν₀⟩ := exists_posRepr_of_mem_mixtureFamily ν₀
  obtain ⟨J₁, hJ₁, lam₁, μ₁, hp₁, _, hν₁⟩ := exists_posRepr_of_mem_mixtureFamily ν₁
  have hW_nn := atom_nonneg_of_metric hW_self hW_comm hW_triangle
  obtain ⟨w, hw, _, hd⟩ := exists_isDiscreteCoupling_discreteMixtureDist_eq W φ
    hp₀.isWeightVec hp₁.isWeightVec μ₀ μ₁
  let e : Fin J₀ × Fin J₁ ≃ Fin (J₀ * J₁) := finProdFinEquiv
  have hJ_ne : NeZero (J₀ * J₁) := ⟨Nat.mul_ne_zero hJ₀.out hJ₁.out⟩
  let lam : Fin (J₀ * J₁) → ℝ := fun k ↦ w (e.symm k).1 (e.symm k).2
  have hlam : IsWeightVec lam := by
    refine ⟨fun k ↦ hw.nonneg _ _, ?_⟩
    rw [← e.sum_comp, Fintype.sum_prod_type]
    simp only [lam, Equiv.symm_apply_apply]
    exact hw.sum_sum_eq_one hp₀.isWeightVec
  let μ_t : ℝ → Fin (J₀ * J₁) → A := fun t k ↦ γ (μ₀ (e.symm k).1) (μ₁ (e.symm k).2) t
  let c : ℝ → mixtureFamily A := fun t ↦
    ⟨∑ k, ENNReal.ofReal (lam k) • (μ_t t k).1,
      mem_mixtureFamily_iff.mpr ⟨J₀ * J₁, hJ_ne, fun k ↦ (μ_t t k).1, lam,
        fun k ↦ (μ_t t k).2, hlam, rfl⟩⟩
  have hc0 : c 0 = ν₀ := by
    apply Subtype.ext
    change (∑ k, ENNReal.ofReal (lam k) • (μ_t 0 k).1) = ν₀.1
    rw [← e.sum_comp, Fintype.sum_prod_type]
    simp only [lam, μ_t, Equiv.symm_apply_apply, hγ0]
    rw [hν₀]
    refine Finset.sum_congr rfl fun j₀ _ ↦ ?_
    rw [← Finset.sum_smul, ← ENNReal.ofReal_sum_of_nonneg (fun j₁ _ ↦ hw.nonneg j₀ j₁),
      hw.sum_snd j₀]
  have hc1 : c 1 = ν₁ := by
    apply Subtype.ext
    change (∑ k, ENNReal.ofReal (lam k) • (μ_t 1 k).1) = ν₁.1
    rw [← e.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    simp only [lam, μ_t, Equiv.symm_apply_apply, hγ1]
    rw [hν₁]
    refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
    rw [← Finset.sum_smul, ← ENNReal.ofReal_sum_of_nonneg (fun j₀ _ ↦ hw.nonneg j₀ j₁),
      hw.sum_fst j₁]
  have h_inv_scale : ∀ {r y : ℝ}, 0 ≤ r → 0 ≤ y →
      Real.invNonneg φ (r ^ p * y) = r * Real.invNonneg φ y := by
    intro r y hr hy
    have hinv_nn := Real.invNonneg_nonneg hφ.bijOn y
    have h_eq : r ^ p * y = φ (r * Real.invNonneg φ y) := by
      rw [hφ_rpow _ (mul_nonneg hr hinv_nn), Real.mul_rpow hr hinv_nn,
        ← hφ_rpow _ hinv_nn, Real.apply_invNonneg hφ.bijOn hy]
    rw [h_eq, Real.invNonneg_apply_self hφ.bijOn hφ.strictMonoOn (mul_nonneg hr hinv_nn)]
  have h_upper : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      mixtureDist A W φ (c s) (c t) ≤ |s - t| * mixtureDist A W φ ν₀ ν₁ := by
    intro s hs t ht
    rw [mixtureDist_eq_discreteMixtureDist hId W φ (c s) (c t) hlam rfl hlam rfl,
      mixtureDist_eq_discreteMixtureDist hId W φ ν₀ ν₁ hp₀.isWeightVec hν₀ hp₁.isWeightVec hν₁,
      hd]
    refine (discreteMixtureDist_le_of_isDiscreteCoupling hφ hW_nn hlam hlam (μ_t s) (μ_t t)
      (isDiscreteCoupling_diag hlam.nonneg)).trans_eq ?_
    have hdiag_sum : (∑ k₀, ∑ k₁, (if k₀ = k₁ then lam k₀ else 0) * φ (W (μ_t s k₀) (μ_t t k₁))) =
        |s - t| ^ p * ∑ j₀, ∑ j₁, w j₀ j₁ * φ (W (μ₀ j₀) (μ₁ j₁)) := by
      have h1 : (∑ k₀, ∑ k₁, (if k₀ = k₁ then lam k₀ else 0) * φ (W (μ_t s k₀) (μ_t t k₁))) =
          ∑ k, lam k * φ (W (μ_t s k) (μ_t t k)) :=
        Finset.sum_congr rfl fun k₀ _ ↦ by simp
      rw [h1, ← e.sum_comp, Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j₀ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
      simp only [lam, μ_t, Equiv.symm_apply_apply, hγ_geod _ _ s t hs ht]
      rw [hφ_rpow _ (mul_nonneg (abs_nonneg _) (hW_nn _ _)),
        Real.mul_rpow (abs_nonneg _) (hW_nn _ _), ← hφ_rpow _ (hW_nn _ _)]
      ring
    rw [hdiag_sum, h_inv_scale (abs_nonneg _)
      (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
        mul_nonneg (hw.nonneg i j) (hφ.bijOn.mapsTo (hW_nn _ _)))]
  refine ⟨c, hc0, hc1, fun s hs t ht ↦ ?_⟩
  wlog hst : s ≤ t generalizing s t
  · rw [mixtureDist_comm hId hW_comm φ (c s) (c t), abs_sub_comm]
    exact this t ht s hs (le_of_not_ge hst)
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hu1 := h_upper 0 h0 s hs
  have hu2 := h_upper s hs t ht
  have hu3 := h_upper t ht 1 h1
  have habs1 : |(0 : ℝ) - s| = s := by rw [zero_sub, abs_neg, abs_of_nonneg hs.1]
  have habs2 : |s - t| = t - s := by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)]
  have habs3 : |t - 1| = 1 - t := by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht.2)]
  rw [habs1] at hu1
  rw [habs2] at hu2 ⊢
  rw [habs3] at hu3
  have htri1 := mixtureDist_triangle hId hφ hW_self hW_comm hW_triangle (c 0) (c s) (c 1)
  have htri2 := mixtureDist_triangle hId hφ hW_self hW_comm hW_triangle (c s) (c t) (c 1)
  have heq01 : mixtureDist A W φ (c 0) (c 1) = mixtureDist A W φ ν₀ ν₁ := by rw [hc0, hc1]
  linarith

end MixtureMetric

end Papers.arxiv_2606_26482

end
