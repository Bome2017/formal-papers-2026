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

public import PaperLib.MeasureTheory.OptimalTransport.DiscreteCoupling
public import PaperLib.MeasureTheory.OptimalTransport.GaussianBures
public import PaperLib.MeasureTheory.OptimalTransport.MixtureWasserstein.GaussianIdentifiability
public import PaperLib.MeasureTheory.OptimalTransport.MixtureWasserstein.MatkowskiMinkowski.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Cost.BoundedBelow
public import TauCeti.MeasureTheory.OptimalTransport.Monge
public import TauCeti.MeasureTheory.OptimalTransport.MultiMarginal.Basic

/-!
# Shared Core Definitions for `arXiv:2606.26482v1`

This module provides the shared definitions and immediate unfolding APIs inside
`namespace Papers.«arxiv-2606.26482»` for Luo and Zhang, *Minkowski-Type Wasserstein Metrics and
Barycenters for Location-Scale Mixtures with Application to Domain Adaptation*
(`arXiv:2606.26482v1`, `2026-06-25`), all proved under standard Lean axioms.

## Main declarations

- **Simplices, labels, and split multi-marginal cost**:
  `Papers.«arxiv-2606.26482».IsPosWeightVec`, `Papers.«arxiv-2606.26482».IsOneHotSimplex`,
  `Papers.«arxiv-2606.26482».splitPlanCost`.
- **Finite mixtures and discrete multi-couplings**:
  `Papers.«arxiv-2606.26482».mixtureFamily`,
  `Papers.«arxiv-2606.26482».IsDiscreteMultiCoupling`.
- **$\varphi$-Wasserstein spaces, distances, and admissible mixture distances**:
  `Papers.«arxiv-2606.26482».HasFinitePhiMoment`,
  `Papers.«arxiv-2606.26482».PhiWassersteinSpace`,
  `Papers.«arxiv-2606.26482».phiTransportCost`,
  `Papers.«arxiv-2606.26482».phiWassersteinEDist`,
  `Papers.«arxiv-2606.26482».phiWassersteinDist`,
  `Papers.«arxiv-2606.26482».IsOptimalPhiCoupling`,
  `Papers.«arxiv-2606.26482».atomCouplings`,
  `Papers.«arxiv-2606.26482».optimalAtomCouplings`,
  `Papers.«arxiv-2606.26482».admissibleMixtureCost`,
  `Papers.«arxiv-2606.26482».admissibleMixtureDist`,
  `Papers.«arxiv-2606.26482».discreteMixtureDist`.
- **Bounded-below optimal transport maps and location-scale families**:
  `Papers.«arxiv-2606.26482».IsBddBelowOptimalTransportMap`,
  `Papers.«arxiv-2606.26482».IsUniqueBddBelowOptimalTransportMap`,
  `Papers.«arxiv-2606.26482».affineMap`,
  `Papers.«arxiv-2606.26482».affineLocationScaleFamily`,
  `Papers.«arxiv-2606.26482».spdLocationScaleFamily`,
  `Papers.«arxiv-2606.26482».diagLocationScaleFamily`,
  `Papers.«arxiv-2606.26482».weightedPhiDist`,
  `Papers.«arxiv-2606.26482».piecewiseQuadLinear`.

## Source correspondence

- `ex_article_my.tex` (`arXiv:2606.26482v1`, `2026-06-25`),
  Sections 2–5 (`\label{sec:Pre}`, `\label{sec:Distance between generic mixtures}`,
  `\label{def:Mixture distance}`, `\label{thm:two marginal equivalent}`, `\label{sec:lsm}`).
  Statement-level discrepancies and compiling counterexamples are documented in
  `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_26482

open Filter Matrix MeasureTheory ProbabilityTheory Set TauCeti
open scoped ENNReal InnerProductSpace MatrixOrder NNReal Topology

/-! ### 1. Simplices, One-Hot Labels, and Split Plan Cost -/

section SimplicesAndSplitCost

/-- Strictly positive probability simplex $\Delta_+^K$: weights `w` with `0 < w i` and
`∑ i, w i = 1`. -/
def IsPosWeightVec {ι : Type*} [Fintype ι] (w : ι → ℝ) : Prop :=
  (∀ i, 0 < w i) ∧ ∑ i, w i = 1

theorem isPosWeightVec_def {ι : Type*} [Fintype ι] (w : ι → ℝ) :
    IsPosWeightVec w = ((∀ i, 0 < w i) ∧ ∑ i, w i = 1) := by
  rfl

@[simp, grind =]
theorem isPosWeightVec_iff {ι : Type*} [Fintype ι] (w : ι → ℝ) :
    IsPosWeightVec w ↔ (∀ i, 0 < w i) ∧ ∑ i, w i = 1 := by
  rfl

/-- Strict positivity of coordinates for `IsPosWeightVec`. -/
theorem IsPosWeightVec.pos {ι : Type*} [Fintype ι] {w : ι → ℝ}
    (hw : IsPosWeightVec w) (i : ι) : 0 < w i :=
  hw.1 i

/-- Sum-to-one property for `IsPosWeightVec`. -/
theorem IsPosWeightVec.sum_eq_one {ι : Type*} [Fintype ι] {w : ι → ℝ}
    (hw : IsPosWeightVec w) : ∑ i, w i = 1 :=
  hw.2

/-- Every strictly positive weight vector is a probability weight vector. -/
theorem IsPosWeightVec.isWeightVec {ι : Type*} [Fintype ι] {w : ι → ℝ}
    (hw : IsPosWeightVec w) : IsWeightVec w :=
  ⟨fun i ↦ (hw.1 i).le, hw.2⟩

/-- The uniform weight vector `(Fintype.card ι : ℝ)⁻¹` on a nonempty finite index type belongs to
`IsPosWeightVec`. -/
theorem isPosWeightVec_uniform {ι : Type*} [Fintype ι] [Nonempty ι] :
    IsPosWeightVec (fun _ : ι ↦ (Fintype.card ι : ℝ)⁻¹) :=
  ⟨fun _ ↦ by positivity, isWeightVec_uniform.sum_eq_one⟩

/-- A vector `y : ι → ℝ` is a **one-hot simplex vector** if some coordinate `l` equals `1` and all
other coordinates equal `0`. -/
def IsOneHotSimplex {ι : Type*} (y : ι → ℝ) : Prop :=
  ∃ l : ι, ∀ i, (i = l → y i = 1) ∧ (i ≠ l → y i = 0)

theorem isOneHotSimplex_def {ι : Type*} (y : ι → ℝ) :
    IsOneHotSimplex y = ∃ l : ι, ∀ i, (i = l → y i = 1) ∧ (i ≠ l → y i = 0) := by
  rfl

@[simp, grind =]
theorem isOneHotSimplex_iff {ι : Type*} (y : ι → ℝ) :
    IsOneHotSimplex y ↔ ∃ l : ι, ∀ i, (i = l → y i = 1) ∧ (i ≠ l → y i = 0) := by
  rfl

/-- Equivalence between `IsOneHotSimplex y` and `∃ l, y = Pi.single l 1`. -/
theorem isOneHotSimplex_iff_exists_single {ι : Type*} [DecidableEq ι] (y : ι → ℝ) :
    IsOneHotSimplex y ↔ ∃ l : ι, y = Pi.single l (1 : ℝ) := by
  constructor
  · rintro ⟨l, hl⟩
    refine ⟨l, funext fun i ↦ ?_⟩
    by_cases hi : i = l
    · subst hi; rw [Pi.single_eq_same]; exact (hl _).1 rfl
    · rw [Pi.single_eq_of_ne hi]; exact (hl i).2 hi
  · rintro ⟨l, rfl⟩
    exact ⟨l, fun i ↦ ⟨fun hi ↦ by simp [hi], fun hi ↦ by simp [hi]⟩⟩

/-- Every canonical basis vector `Pi.single l 1` is a one-hot simplex vector. -/
theorem isOneHotSimplex_single {ι : Type*} [DecidableEq ι] (l : ι) :
    IsOneHotSimplex (Pi.single l (1 : ℝ)) :=
  (isOneHotSimplex_iff_exists_single _).2 ⟨l, rfl⟩

/-- A vector `y : ι → ℝ` is a one-hot simplex vector iff it is a `{0, 1}`-valued weight vector. -/
theorem isOneHotSimplex_iff_isWeightVec {ι : Type*} [Fintype ι] (y : ι → ℝ) :
    IsOneHotSimplex y ↔ IsWeightVec y ∧ ∀ i, y i = 0 ∨ y i = 1 := by
  classical
  refine ⟨fun ⟨l, hl⟩ ↦ ⟨⟨fun i ↦ ?_, ?_⟩, fun i ↦ ?_⟩, fun ⟨hw, h01⟩ ↦ ?_⟩
  · by_cases hi : i = l <;> [simp [(hl i).1 hi]; simp [(hl i).2 hi]]
  · rw [Finset.sum_eq_single l (fun i _ hi ↦ (hl i).2 hi) (fun h ↦ absurd (Finset.mem_univ l) h)]
    exact (hl l).1 rfl
  · by_cases hi : i = l <;> [exact Or.inr ((hl i).1 hi); exact Or.inl ((hl i).2 hi)]
  · obtain ⟨l, hl⟩ : ∃ l, y l ≠ 0 := by
      by_contra h; push Not at h
      linarith [hw.sum_eq_one, Finset.sum_eq_zero (s := Finset.univ) fun i _ ↦ h i]
    have hyl : y l = 1 := (h01 l).resolve_left hl
    refine ⟨l, fun i ↦ ⟨fun hi ↦ hi ▸ hyl, fun hi ↦ (h01 i).resolve_right fun h1 ↦ ?_⟩⟩
    have h2 : y l + y i ≤ ∑ j, y j := by
      rw [← Finset.sum_pair hi.symm]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ ↦ hw.nonneg j
    linarith [hw.sum_eq_one]

/-- Every one-hot simplex vector belongs to the probability simplex. -/
theorem IsOneHotSimplex.isWeightVec {ι : Type*} [Fintype ι] {y : ι → ℝ}
    (hy : IsOneHotSimplex y) : IsWeightVec y :=
  ((isOneHotSimplex_iff_isWeightVec y).1 hy).1

/-- Signed transport cost `∫⁻ (c - h).toENNReal dπ + ∫ h.toReal dπ` in `EReal` for costs bounded
below by an integrable reference function `h`. -/
def splitPlanCost {Ω : Type*} [MeasurableSpace Ω] (c h : Ω → EReal) (π : Measure Ω) : EReal :=
  ((∫⁻ x, (c x - h x).toENNReal ∂π : ℝ≥0∞) : EReal) + ((∫ x, (h x).toReal ∂π : ℝ) : EReal)

theorem splitPlanCost_def {Ω : Type*} [MeasurableSpace Ω] (c h : Ω → EReal) (π : Measure Ω) :
    splitPlanCost c h π =
      ((∫⁻ x, (c x - h x).toENNReal ∂π : ℝ≥0∞) : EReal) +
        ((∫ x, (h x).toReal ∂π : ℝ) : EReal) := by
  rfl

@[simp]
theorem splitPlanCost_zero {Ω : Type*} [MeasurableSpace Ω] (c : Ω → EReal) (π : Measure Ω) :
    splitPlanCost c 0 π = ((∫⁻ x, (c x).toENNReal ∂π : ℝ≥0∞) : EReal) := by
  simp [splitPlanCost_def]

/-- On a binary product, `splitPlanCost` agrees with `TauCeti.planCostBddBelow`. -/
theorem splitPlanCost_prodEquiv_eq_planCostBddBelow {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {c : X × Y → EReal} {μ : Measure X} {ν : Measure Y}
    (h : IntegrableSplitLowerBound c μ ν) {π : Measure (X × Y)} (hπ : IsCoupling π μ ν) :
    splitPlanCost c (fun z ↦ (h.fst z.1 + h.snd z.2 : ℝ)) π = planCostBddBelow π hπ h := by
  rw [splitPlanCost_def, planCostBddBelow_def]
  simp only [IntegrableSplitLowerBound.residual_def, EReal.toReal_coe]
  have hf' : Integrable (fun z : X × Y ↦ h.fst z.1) π :=
    (hπ.measurePreserving_fst.integrable_comp h.integrable_fst.aestronglyMeasurable).2
      h.integrable_fst
  have hs' : Integrable (fun z : X × Y ↦ h.snd z.2) π :=
    (hπ.measurePreserving_snd.integrable_comp h.integrable_snd.aestronglyMeasurable).2
      h.integrable_snd
  rw [integral_add hf' hs', hπ.integral_comp_fst h.integrable_fst.aestronglyMeasurable,
    hπ.integral_comp_snd h.integrable_snd.aestronglyMeasurable, EReal.coe_add, add_assoc]

end SimplicesAndSplitCost

/-! ### 2. Finite Mixtures and Discrete Multi-Couplings -/

section MixturesAndMultiCouplings

/-- The set $\mathcal{M}(\mathcal{A})$ of finite convex-combination mixtures generated by a
dictionary of atoms `A : Set (Measure Ω)`: `ν ∈ mixtureFamily A` iff there exist `J ≥ 1`, atoms
`μ : Fin J → Measure Ω` in `A`, and weights `lam : Fin J → ℝ` in `Δ^J` with
`ν = ∑ j, ENNReal.ofReal (lam j) • μ j`. -/
def mixtureFamily {Ω : Type*} [MeasurableSpace Ω] (A : Set (Measure Ω)) : Set (Measure Ω) :=
  {ν | ∃ (J : ℕ) (_ : NeZero J) (μ : Fin J → Measure Ω) (lam : Fin J → ℝ),
    (∀ j, μ j ∈ A) ∧ IsWeightVec lam ∧ ν = ∑ j, ENNReal.ofReal (lam j) • μ j}

theorem mixtureFamily_def {Ω : Type*} [MeasurableSpace Ω] (A : Set (Measure Ω)) :
    mixtureFamily A =
      {ν | ∃ (J : ℕ) (_ : NeZero J) (μ : Fin J → Measure Ω) (lam : Fin J → ℝ),
        (∀ j, μ j ∈ A) ∧ IsWeightVec lam ∧ ν = ∑ j, ENNReal.ofReal (lam j) • μ j} := by
  rfl

@[simp, grind =]
theorem mem_mixtureFamily_iff {Ω : Type*} [MeasurableSpace Ω] {A : Set (Measure Ω)}
    {ν : Measure Ω} :
    ν ∈ mixtureFamily A ↔
      ∃ (J : ℕ) (_ : NeZero J) (μ : Fin J → Measure Ω) (lam : Fin J → ℝ),
        (∀ j, μ j ∈ A) ∧ IsWeightVec lam ∧ ν = ∑ j, ENNReal.ofReal (lam j) • μ j := by
  rfl

/-- Every atom `μ ∈ A` belongs to `mixtureFamily A`. -/
theorem self_mem_mixtureFamily {Ω : Type*} [MeasurableSpace Ω] {A : Set (Measure Ω)}
    {μ : Measure Ω} (hμ : μ ∈ A) : μ ∈ mixtureFamily A := by
  refine ⟨1, inferInstance, fun _ ↦ μ, fun _ ↦ 1, fun _ ↦ hμ, ⟨fun _ ↦ zero_le_one, by simp⟩, ?_⟩
  simp

/-- Monotonicity of `mixtureFamily` with respect to dictionary inclusion. -/
theorem mixtureFamily_mono {Ω : Type*} [MeasurableSpace Ω] {A B : Set (Measure Ω)} (hAB : A ⊆ B) :
    mixtureFamily A ⊆ mixtureFamily B := by
  rintro ν ⟨J, hJ, μ, lam, hμ, hlam, rfl⟩
  exact ⟨J, hJ, μ, lam, fun j ↦ hAB (hμ j), hlam, rfl⟩

/-- Every finite mixture of probability measures is a probability measure
($\mathcal{M}(\mathcal{A}) \subseteq \mathcal{P}(\Omega)$). -/
theorem isProbabilityMeasure_of_mem_mixtureFamily {Ω : Type*} [MeasurableSpace Ω]
    {A : Set (Measure Ω)} (hA : ∀ μ ∈ A, IsProbabilityMeasure μ) {ν : Measure Ω}
    (hν : ν ∈ mixtureFamily A) : IsProbabilityMeasure ν := by
  rcases hν with ⟨J, _, μ, lam, hμ, hlam, rfl⟩
  have hprob : ∀ j, IsProbabilityMeasure (μ j) := fun j ↦ hA (μ j) (hμ j)
  refine ⟨?_⟩
  simp only [sum_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ hlam.nonneg j, hlam.sum_eq_one, ENNReal.ofReal_one]

/-- A multi-index tensor `w : (∀ i, J i) → ℝ` is a **discrete multi-coupling** of marginal weight
vectors `lam : ∀ i, J i → ℝ` ($\mathbf{w} \in \Pi(\boldsymbol{\lambda}_0, \dots,
\boldsymbol{\lambda}_{K-1})$) if it is entrywise nonnegative and its marginal sum along every mode
`i` equals `lam i`. -/
def IsDiscreteMultiCoupling {ι : Type*} {J : ι → Type*}
    (lam : ∀ i, J i → ℝ) (w : (∀ i, J i) → ℝ) : Prop :=
  (∀ j, 0 ≤ w j) ∧
    ∀ (i : ι) (ji : J i), (∑' j : {j : ∀ k, J k // j i = ji}, w j.1) = lam i ji

theorem isDiscreteMultiCoupling_def {ι : Type*} {J : ι → Type*}
    (lam : ∀ i, J i → ℝ) (w : (∀ i, J i) → ℝ) :
    IsDiscreteMultiCoupling lam w =
      ((∀ j, 0 ≤ w j) ∧
        ∀ (i : ι) (ji : J i), (∑' j : {j : ∀ k, J k // j i = ji}, w j.1) = lam i ji) := by
  rfl

@[simp, grind =]
theorem isDiscreteMultiCoupling_iff {ι : Type*} {J : ι → Type*}
    (lam : ∀ i, J i → ℝ) (w : (∀ i, J i) → ℝ) :
    IsDiscreteMultiCoupling lam w ↔
      (∀ j, 0 ≤ w j) ∧
        ∀ (i : ι) (ji : J i), (∑' j : {j : ∀ k, J k // j i = ji}, w j.1) = lam i ji := by
  rfl

/-- Finite-sum characterization of `IsDiscreteMultiCoupling` over finite index families. -/
theorem isDiscreteMultiCoupling_iff_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    {J : ι → Type*} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
    (lam : ∀ i, J i → ℝ) (w : (∀ i, J i) → ℝ) :
    IsDiscreteMultiCoupling lam w ↔
      (∀ j, 0 ≤ w j) ∧
        ∀ (i : ι) (ji : J i),
          (∑ j ∈ Finset.univ.filter (fun j : ∀ k, J k ↦ j i = ji), w j) = lam i ji := by
  rw [isDiscreteMultiCoupling_iff]
  refine and_congr_right' (forall₂_congr fun i ji ↦ ?_)
  rw [tsum_fintype, ← Finset.sum_subtype (Finset.univ.filter fun j : ∀ k, J k ↦ j i = ji)
    (fun _ ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _)))]

end MixturesAndMultiCouplings

/-! ### 3. $\varphi$-Wasserstein Spaces, Distances, and Admissible Mixture Distances -/

section PhiWasserstein

/-- Membership predicate for the $\varphi$-Wasserstein space $\mathcal{P}_\varphi^d(X)$: `μ` is a
probability measure admitting some basepoint `y : X` with finite $\varphi$-moment
`∫⁻ x, applyENNReal φ (edist x y) ∂μ < ⊤`. -/
def HasFinitePhiMoment {X : Type*} [MeasurableSpace X] [PseudoEMetricSpace X]
    (φ : ℝ → ℝ) (μ : Measure X) : Prop :=
  IsProbabilityMeasure μ ∧ ∃ y : X, ∫⁻ x, Real.applyENNReal φ (edist x y) ∂μ < ⊤

theorem hasFinitePhiMoment_def {X : Type*} [MeasurableSpace X] [PseudoEMetricSpace X]
    (φ : ℝ → ℝ) (μ : Measure X) :
    HasFinitePhiMoment φ μ =
      (IsProbabilityMeasure μ ∧ ∃ y : X, ∫⁻ x, Real.applyENNReal φ (edist x y) ∂μ < ⊤) := by
  rfl

@[simp, grind =]
theorem hasFinitePhiMoment_iff {X : Type*} [MeasurableSpace X] [PseudoEMetricSpace X]
    (φ : ℝ → ℝ) (μ : Measure X) :
    HasFinitePhiMoment φ μ ↔
      IsProbabilityMeasure μ ∧ ∃ y : X, ∫⁻ x, Real.applyENNReal φ (edist x y) ∂μ < ⊤ := by
  rfl

/-- The $\varphi$-Wasserstein space $\mathcal{P}_\varphi^d(X)$ of Borel probability measures with
finite $\varphi$-moment. -/
def PhiWassersteinSpace (φ : ℝ → ℝ) (X : Type*) [MeasurableSpace X] [PseudoEMetricSpace X] :
    Type _ :=
  {μ : Measure X // HasFinitePhiMoment φ μ}

/-- Infimal $\varphi$-transport cost `⨅ γ ∈ Π(μ₀, μ₁), ∫⁻ φ(d(x₀, x₁)) dγ` in `ℝ≥0∞`. -/
def phiTransportCost {X : Type*} [MeasurableSpace X] [PseudoEMetricSpace X]
    (φ : ℝ → ℝ) (μ₀ μ₁ : Measure X) : ℝ≥0∞ :=
  ⨅ (γ : Measure (X × X)) (_ : IsCoupling γ μ₀ μ₁),
    ∫⁻ z, Real.applyENNReal φ (edist z.1 z.2) ∂γ

theorem phiTransportCost_def {X : Type*} [MeasurableSpace X] [PseudoEMetricSpace X]
    (φ : ℝ → ℝ) (μ₀ μ₁ : Measure X) :
    phiTransportCost φ μ₀ μ₁ =
      ⨅ (γ : Measure (X × X)) (_ : IsCoupling γ μ₀ μ₁),
        ∫⁻ z, Real.applyENNReal φ (edist z.1 z.2) ∂γ := by
  rfl

/-- Extended-nonnegative $\varphi$-Wasserstein distance `φ⁻¹(phiTransportCost φ μ₀ μ₁)`. -/
def phiWassersteinEDist {X : Type*} [MeasurableSpace X] [PseudoEMetricSpace X]
    (φ : ℝ → ℝ) (μ₀ μ₁ : Measure X) : ℝ≥0∞ :=
  Real.invENNReal φ (phiTransportCost φ μ₀ μ₁)

theorem phiWassersteinEDist_def {X : Type*} [MeasurableSpace X] [PseudoEMetricSpace X]
    (φ : ℝ → ℝ) (μ₀ μ₁ : Measure X) :
    phiWassersteinEDist φ μ₀ μ₁ = Real.invENNReal φ (phiTransportCost φ μ₀ μ₁) := by
  rfl

/-- Real-valued $\varphi$-Wasserstein distance $W_\varphi^d(\mu_0, \mu_1)$. -/
def phiWassersteinDist {X : Type*} [MeasurableSpace X] [PseudoEMetricSpace X]
    (φ : ℝ → ℝ) (μ₀ μ₁ : Measure X) : ℝ :=
  (phiWassersteinEDist φ μ₀ μ₁).toReal

theorem phiWassersteinDist_def {X : Type*} [MeasurableSpace X] [PseudoEMetricSpace X]
    (φ : ℝ → ℝ) (μ₀ μ₁ : Measure X) :
    phiWassersteinDist φ μ₀ μ₁ = (phiWassersteinEDist φ μ₀ μ₁).toReal := by
  rfl

/-- Optimality predicate $\gamma \in \Gamma_\varphi^d(\mu_0, \mu_1)$ for a coupling attaining
`phiTransportCost φ μ₀ μ₁`. -/
def IsOptimalPhiCoupling {X : Type*} [MeasurableSpace X] [PseudoEMetricSpace X]
    (φ : ℝ → ℝ) (γ : Measure (X × X)) (μ₀ μ₁ : Measure X) : Prop :=
  IsCoupling γ μ₀ μ₁ ∧
    ∫⁻ z, Real.applyENNReal φ (edist z.1 z.2) ∂γ = phiTransportCost φ μ₀ μ₁

theorem isOptimalPhiCoupling_def {X : Type*} [MeasurableSpace X] [PseudoEMetricSpace X]
    (φ : ℝ → ℝ) (γ : Measure (X × X)) (μ₀ μ₁ : Measure X) :
    IsOptimalPhiCoupling φ γ μ₀ μ₁ =
      (IsCoupling γ μ₀ μ₁ ∧
        ∫⁻ z, Real.applyENNReal φ (edist z.1 z.2) ∂γ = phiTransportCost φ μ₀ μ₁) := by
  rfl

@[simp, grind =]
theorem isOptimalPhiCoupling_iff {X : Type*} [MeasurableSpace X] [PseudoEMetricSpace X]
    (φ : ℝ → ℝ) (γ : Measure (X × X)) (μ₀ μ₁ : Measure X) :
    IsOptimalPhiCoupling φ γ μ₀ μ₁ ↔
      IsCoupling γ μ₀ μ₁ ∧
        ∫⁻ z, Real.applyENNReal φ (edist z.1 z.2) ∂γ = phiTransportCost φ μ₀ μ₁ := by
  rfl

/-- Dictionary of pairwise atom couplings $\Pi(\mathcal{A}) = \bigcup_{\mu_0, \mu_1 \in \mathcal{A}}
\Pi(\mu_0, \mu_1)$. -/
def atomCouplings {X : Type*} [MeasurableSpace X] (A : Set (Measure X)) :
    Set (Measure (X × X)) :=
  {γ | ∃ μ₀ ∈ A, ∃ μ₁ ∈ A, IsCoupling γ μ₀ μ₁}

theorem atomCouplings_def {X : Type*} [MeasurableSpace X] (A : Set (Measure X)) :
    atomCouplings A = {γ | ∃ μ₀ ∈ A, ∃ μ₁ ∈ A, IsCoupling γ μ₀ μ₁} := by
  rfl

@[simp, grind =]
theorem mem_atomCouplings_iff {X : Type*} [MeasurableSpace X] {A : Set (Measure X)}
    {γ : Measure (X × X)} :
    γ ∈ atomCouplings A ↔ ∃ μ₀ ∈ A, ∃ μ₁ ∈ A, IsCoupling γ μ₀ μ₁ := by
  rfl

/-- Dictionary of pairwise optimal atom couplings
$\Gamma_\varphi^d(\mathcal{A}) = \bigcup_{\mu_0, \mu_1 \in \mathcal{A}}
\Gamma_\varphi^d(\mu_0, \mu_1)$. -/
def optimalAtomCouplings {X : Type*} [MeasurableSpace X] [PseudoEMetricSpace X]
    (φ : ℝ → ℝ) (A : Set (Measure X)) : Set (Measure (X × X)) :=
  {γ | ∃ μ₀ ∈ A, ∃ μ₁ ∈ A, IsOptimalPhiCoupling φ γ μ₀ μ₁}

theorem optimalAtomCouplings_def {X : Type*} [MeasurableSpace X] [PseudoEMetricSpace X]
    (φ : ℝ → ℝ) (A : Set (Measure X)) :
    optimalAtomCouplings φ A = {γ | ∃ μ₀ ∈ A, ∃ μ₁ ∈ A, IsOptimalPhiCoupling φ γ μ₀ μ₁} := by
  rfl

@[simp, grind =]
theorem mem_optimalAtomCouplings_iff {X : Type*} [MeasurableSpace X] [PseudoEMetricSpace X]
    {φ : ℝ → ℝ} {A : Set (Measure X)} {γ : Measure (X × X)} :
    γ ∈ optimalAtomCouplings φ A ↔ ∃ μ₀ ∈ A, ∃ μ₁ ∈ A, IsOptimalPhiCoupling φ γ μ₀ μ₁ := by
  rfl

/-- Infimal transport cost over mixture-structured couplings
$\gamma \in \mathcal{M}\Pi(\mathcal{A}) \cap \Pi(\nu_0, \nu_1)$. -/
def admissibleMixtureCost {X : Type*} [MeasurableSpace X] [PseudoEMetricSpace X]
    (A : Set (Measure X)) (φ : ℝ → ℝ) (ν₀ ν₁ : Measure X) : ℝ≥0∞ :=
  ⨅ (γ : Measure (X × X)) (_ : γ ∈ mixtureFamily (atomCouplings A) ∧ IsCoupling γ ν₀ ν₁),
    ∫⁻ z, Real.applyENNReal φ (edist z.1 z.2) ∂γ

theorem admissibleMixtureCost_def {X : Type*} [MeasurableSpace X] [PseudoEMetricSpace X]
    (A : Set (Measure X)) (φ : ℝ → ℝ) (ν₀ ν₁ : Measure X) :
    admissibleMixtureCost A φ ν₀ ν₁ =
      ⨅ (γ : Measure (X × X)) (_ : γ ∈ mixtureFamily (atomCouplings A) ∧ IsCoupling γ ν₀ ν₁),
        ∫⁻ z, Real.applyENNReal φ (edist z.1 z.2) ∂γ := by
  rfl

/-- Mixture-restricted continuous transport distance $\mathrm{MW}_{\mathcal{A}, \varphi}^d(\nu_0,
\nu_1)$. -/
def admissibleMixtureDist {X : Type*} [MeasurableSpace X] [PseudoEMetricSpace X]
    (A : Set (Measure X)) (φ : ℝ → ℝ) (ν₀ ν₁ : Measure X) : ℝ :=
  (Real.invENNReal φ (admissibleMixtureCost A φ ν₀ ν₁)).toReal

theorem admissibleMixtureDist_def {X : Type*} [MeasurableSpace X] [PseudoEMetricSpace X]
    (A : Set (Measure X)) (φ : ℝ → ℝ) (ν₀ ν₁ : Measure X) :
    admissibleMixtureDist A φ ν₀ ν₁ =
      (Real.invENNReal φ (admissibleMixtureCost A φ ν₀ ν₁)).toReal := by
  rfl

/-- Discrete mixture distance formula for given finite mixture parameterizations
`(lam₀, μ₀)` and `(lam₁, μ₁)` with respect to an atomic metric `W` and generator `φ`. -/
def discreteMixtureDist {α : Type*} (W : α → α → ℝ) (φ : ℝ → ℝ)
    {J₀ J₁ : Type*} [Fintype J₀] [Fintype J₁]
    (lam₀ : J₀ → ℝ) (μ₀ : J₀ → α) (lam₁ : J₁ → ℝ) (μ₁ : J₁ → α) : ℝ :=
  Real.invNonneg φ (sInf ((fun w : J₀ → J₁ → ℝ ↦
    ∑ j₀, ∑ j₁, w j₀ j₁ * φ (W (μ₀ j₀) (μ₁ j₁))) ''
      {w | IsDiscreteCoupling lam₀ lam₁ w}))

theorem discreteMixtureDist_def {α : Type*} (W : α → α → ℝ) (φ : ℝ → ℝ)
    {J₀ J₁ : Type*} [Fintype J₀] [Fintype J₁]
    (lam₀ : J₀ → ℝ) (μ₀ : J₀ → α) (lam₁ : J₁ → ℝ) (μ₁ : J₁ → α) :
    discreteMixtureDist W φ lam₀ μ₀ lam₁ μ₁ =
      Real.invNonneg φ (sInf ((fun w : J₀ → J₁ → ℝ ↦
        ∑ j₀, ∑ j₁, w j₀ j₁ * φ (W (μ₀ j₀) (μ₁ j₁))) ''
          {w | IsDiscreteCoupling lam₀ lam₁ w})) := by
  rfl

end PhiWasserstein

/-! ### 4. Bounded-Below Optimal Transport Maps and Location-Scale Families -/

section LocationScaleDefs

/-- A map `T : X → Y` is a **bounded-below optimal transport map** for a real-valued cost
`c : X × Y → ℝ` between `μ` and `ν` if `T` pushes `μ` forward to `ν` (`HasLaw T ν μ`) and its
graph plan `TauCeti.graphPlan T μ` attains `TauCeti.transportCostBddBelow` for every integrable
split lower bound `h`. -/
def IsBddBelowOptimalTransportMap {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (c : X × Y → ℝ) (μ : Measure X) (ν : Measure Y) (T : X → Y) : Prop :=
  ∃ hT : HasLaw T ν μ,
    ∀ h : IntegrableSplitLowerBound (fun z ↦ (c z : EReal)) μ ν,
      planCostBddBelow (graphPlan T μ) (isCoupling_graphPlan hT) h =
        transportCostBddBelow (fun z ↦ (c z : EReal)) μ ν h

theorem isBddBelowOptimalTransportMap_def {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (c : X × Y → ℝ) (μ : Measure X) (ν : Measure Y) (T : X → Y) :
    IsBddBelowOptimalTransportMap c μ ν T =
      (∃ hT : HasLaw T ν μ,
        ∀ h : IntegrableSplitLowerBound (fun z ↦ (c z : EReal)) μ ν,
          planCostBddBelow (graphPlan T μ) (isCoupling_graphPlan hT) h =
            transportCostBddBelow (fun z ↦ (c z : EReal)) μ ν h) := by
  rfl

@[simp, grind =]
theorem isBddBelowOptimalTransportMap_iff {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (c : X × Y → ℝ) (μ : Measure X) (ν : Measure Y) (T : X → Y) :
    IsBddBelowOptimalTransportMap c μ ν T ↔
      ∃ hT : HasLaw T ν μ,
        ∀ h : IntegrableSplitLowerBound (fun z ↦ (c z : EReal)) μ ν,
          planCostBddBelow (graphPlan T μ) (isCoupling_graphPlan hT) h =
            transportCostBddBelow (fun z ↦ (c z : EReal)) μ ν h := by
  rfl

/-- Extract `ProbabilityTheory.HasLaw T ν μ` from `IsBddBelowOptimalTransportMap`. -/
theorem IsBddBelowOptimalTransportMap.hasLaw {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {c : X × Y → ℝ} {μ : Measure X} {ν : Measure Y} {T : X → Y}
    (hopt : IsBddBelowOptimalTransportMap c μ ν T) : HasLaw T ν μ :=
  hopt.1

/-- Extract attainment of `TauCeti.transportCostBddBelow` at an integrable split lower bound. -/
theorem IsBddBelowOptimalTransportMap.planCostBddBelow_eq {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {c : X × Y → ℝ} {μ : Measure X} {ν : Measure Y} {T : X → Y}
    (hopt : IsBddBelowOptimalTransportMap c μ ν T)
    (h : IntegrableSplitLowerBound (fun z ↦ (c z : EReal)) μ ν) :
    planCostBddBelow (graphPlan T μ) (isCoupling_graphPlan hopt.hasLaw) h =
      transportCostBddBelow (fun z ↦ (c z : EReal)) μ ν h :=
  hopt.2 h

/-- Attainment at a single integrable split lower bound characterizes
`IsBddBelowOptimalTransportMap`. -/
theorem isBddBelowOptimalTransportMap_iff_of_lowerBound {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {c : X × Y → ℝ} {μ : Measure X} {ν : Measure Y} {T : X → Y}
    (h : IntegrableSplitLowerBound (fun z ↦ (c z : EReal)) μ ν) :
    IsBddBelowOptimalTransportMap c μ ν T ↔
      ∃ hT : HasLaw T ν μ,
        planCostBddBelow (graphPlan T μ) (isCoupling_graphPlan hT) h =
          transportCostBddBelow (fun z ↦ (c z : EReal)) μ ν h := by
  refine ⟨fun ⟨hT, hall⟩ ↦ ⟨hT, hall h⟩, fun ⟨hT, heq⟩ ↦ ⟨hT, fun k ↦ ?_⟩⟩
  rw [planCostBddBelow_congr_lowerBound k h, transportCostBddBelow_congr_lowerBound k h]
  exact heq

/-- `T : X → Y` is a **unique bounded-below optimal transport map** for `c` from `μ` to `ν` if it
is a bounded-below optimal transport map and any other bounded-below optimal transport map agrees
with `T` `μ`-almost everywhere. -/
def IsUniqueBddBelowOptimalTransportMap {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (c : X × Y → ℝ) (μ : Measure X) (ν : Measure Y) (T : X → Y) : Prop :=
  IsBddBelowOptimalTransportMap c μ ν T ∧
    ∀ S : X → Y, IsBddBelowOptimalTransportMap c μ ν S → S =ᵐ[μ] T

theorem isUniqueBddBelowOptimalTransportMap_def {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] (c : X × Y → ℝ) (μ : Measure X) (ν : Measure Y) (T : X → Y) :
    IsUniqueBddBelowOptimalTransportMap c μ ν T =
      (IsBddBelowOptimalTransportMap c μ ν T ∧
        ∀ S : X → Y, IsBddBelowOptimalTransportMap c μ ν S → S =ᵐ[μ] T) := by
  rfl

@[simp, grind =]
theorem isUniqueBddBelowOptimalTransportMap_iff {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] (c : X × Y → ℝ) (μ : Measure X) (ν : Measure Y) (T : X → Y) :
    IsUniqueBddBelowOptimalTransportMap c μ ν T ↔
      IsBddBelowOptimalTransportMap c μ ν T ∧
        ∀ S : X → Y, IsBddBelowOptimalTransportMap c μ ν S → S =ᵐ[μ] T := by
  rfl

/-- Euclidean affine transformation $T_{A, \mathbf{b}}(\mathbf{x}) = A\mathbf{x} + \mathbf{b}$. -/
def affineMap {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (b x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  A.toEuclideanLin x + b

theorem affineMap_def {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (b : EuclideanSpace ℝ ι) :
    affineMap A b = fun x ↦ A.toEuclideanLin x + b := by
  rfl

@[simp, grind =]
theorem affineMap_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (b x : EuclideanSpace ℝ ι) :
    affineMap A b x = A.toEuclideanLin x + b := by
  rfl

/-- Dictionary $\mathcal{ALS}(\mu)$ of invertible affine location-scale pushforwards
`{μ.map (affineMap A b) | A.det ≠ 0}`. -/
def affineLocationScaleFamily {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : Measure (EuclideanSpace ℝ ι)) : Set (Measure (EuclideanSpace ℝ ι)) :=
  {ν | ∃ (A : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι), A.det ≠ 0 ∧ ν = μ.map (affineMap A b)}

theorem affineLocationScaleFamily_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : Measure (EuclideanSpace ℝ ι)) :
    affineLocationScaleFamily μ =
      {ν | ∃ (A : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι),
        A.det ≠ 0 ∧ ν = μ.map (affineMap A b)} := by
  rfl

@[simp, grind =]
theorem mem_affineLocationScaleFamily_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ ν : Measure (EuclideanSpace ℝ ι)} :
    ν ∈ affineLocationScaleFamily μ ↔
      ∃ (A : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι), A.det ≠ 0 ∧ ν = μ.map (affineMap A b) := by
  rfl

/-- Dictionary $\mathcal{LS}(\mu)$ of symmetric positive-definite affine location-scale
pushforwards `{μ.map (affineMap A b) | A.PosDef}`. -/
def spdLocationScaleFamily {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : Measure (EuclideanSpace ℝ ι)) : Set (Measure (EuclideanSpace ℝ ι)) :=
  {ν | ∃ (A : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι), A.PosDef ∧ ν = μ.map (affineMap A b)}

theorem spdLocationScaleFamily_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : Measure (EuclideanSpace ℝ ι)) :
    spdLocationScaleFamily μ =
      {ν | ∃ (A : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι),
        A.PosDef ∧ ν = μ.map (affineMap A b)} := by
  rfl

@[simp, grind =]
theorem mem_spdLocationScaleFamily_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ ν : Measure (EuclideanSpace ℝ ι)} :
    ν ∈ spdLocationScaleFamily μ ↔
      ∃ (A : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι), A.PosDef ∧ ν = μ.map (affineMap A b) := by
  rfl

/-- Dictionary $\mathcal{DLS}(\mu)$ of positive-diagonal affine location-scale pushforwards
`{μ.map (affineMap (diagonal d) b) | ∀ i, 0 < d i}`. -/
def diagLocationScaleFamily {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : Measure (EuclideanSpace ℝ ι)) : Set (Measure (EuclideanSpace ℝ ι)) :=
  {ν | ∃ (d : ι → ℝ) (b : EuclideanSpace ℝ ι),
    (∀ i, 0 < d i) ∧ ν = μ.map (affineMap (Matrix.diagonal d) b)}

theorem diagLocationScaleFamily_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : Measure (EuclideanSpace ℝ ι)) :
    diagLocationScaleFamily μ =
      {ν | ∃ (d : ι → ℝ) (b : EuclideanSpace ℝ ι),
        (∀ i, 0 < d i) ∧ ν = μ.map (affineMap (Matrix.diagonal d) b)} := by
  rfl

@[simp, grind =]
theorem mem_diagLocationScaleFamily_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ ν : Measure (EuclideanSpace ℝ ι)} :
    ν ∈ diagLocationScaleFamily μ ↔
      ∃ (d : ι → ℝ) (b : EuclideanSpace ℝ ι),
        (∀ i, 0 < d i) ∧ ν = μ.map (affineMap (Matrix.diagonal d) b) := by
  rfl

/-- Weighted Minkowski-type coordinate metric
$d_{\boldsymbol{\eta}}^{\boldsymbol{\lambda}}(\mathbf{x}, \mathbf{y}) =
\varphi^{-1}\!\bigl(\sum_j \lambda_j \varphi(\eta_j |x_j - y_j|)\bigr)$ on `EuclideanSpace ℝ ι`. -/
def weightedPhiDist {ι : Type*} [Fintype ι] (φ : ℝ → ℝ) (lam eta : ι → ℝ)
    (x y : EuclideanSpace ℝ ι) : ℝ :=
  Real.invNonneg φ (∑ j, lam j * φ (eta j * |x.ofLp j - y.ofLp j|))

theorem weightedPhiDist_def {ι : Type*} [Fintype ι] (φ : ℝ → ℝ) (lam eta : ι → ℝ) :
    weightedPhiDist φ lam eta = fun x y : EuclideanSpace ℝ ι ↦
      Real.invNonneg φ (∑ j, lam j * φ (eta j * |x.ofLp j - y.ofLp j|)) := by
  rfl

@[simp, grind =]
theorem weightedPhiDist_apply {ι : Type*} [Fintype ι] (φ : ℝ → ℝ) (lam eta : ι → ℝ)
    (x y : EuclideanSpace ℝ ι) :
    weightedPhiDist φ lam eta x y =
      Real.invNonneg φ (∑ j, lam j * φ (eta j * |x.ofLp j - y.ofLp j|)) := by
  rfl

/-- Piecewise quadratic-linear Huber-type Matkowski–Minkowski generator $\varphi_{2, x_0}(x) = x^2$
for $x < x_0$ and $2 x_0 x - x_0^2$ for $x \ge x_0$. -/
def piecewiseQuadLinear (x₀ x : ℝ) : ℝ :=
  if x < x₀ then x ^ 2 else 2 * x₀ * x - x₀ ^ 2

theorem piecewiseQuadLinear_def (x₀ : ℝ) :
    piecewiseQuadLinear x₀ = fun x ↦ if x < x₀ then x ^ 2 else 2 * x₀ * x - x₀ ^ 2 := by
  rfl

@[simp, grind =]
theorem piecewiseQuadLinear_apply (x₀ x : ℝ) :
    piecewiseQuadLinear x₀ x = if x < x₀ then x ^ 2 else 2 * x₀ * x - x₀ ^ 2 := by
  rfl

end LocationScaleDefs

end Papers.arxiv_2606_26482

end
