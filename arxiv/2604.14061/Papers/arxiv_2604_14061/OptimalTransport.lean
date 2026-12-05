module

public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.MeasureTheory.OptimalTransport.Coupling

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Information-Constrained and Regularized Optimal Transport

This module formalizes Section II-A of Jingbo Liu, *Two-Sided Bounds for Entropic Optimal
Transport via a Rate-Distortion Integral* (`arXiv:2604.14061v1`, `CC0 1.0`):

* `admissibleInfoCouplings γ μ R`: couplings `ρ` of `γ` and `μ` with
  `InformationTheory.mutualInfo ρ ≤ ENNReal.ofReal R`.
* `infoConstrainedOT γ μ R` (`{\sf w}(\gamma, \mu, R)`): supremum of `∫ p, ⟪p.1, p.2⟫ ∂ρ`
  over `admissibleInfoCouplings γ μ R`.
* `infoRegularizedOT γ μ β` (`{\sf f}(\gamma, \mu, \beta)`): supremum of
  `infoConstrainedOT γ μ R - β * R` over `R > 0`.
* Second-moment upper bounds, monotonicity in `R`, nonnegativity for centered source marginals and
  `ProbabilityTheory.stdGaussian E`, quadratic `W₂` identity (`integral_norm_sub_sq_of_isCoupling`),
  and antitonicity of `infoRegularizedOT` in `β ≥ 0`.

## Main declarations

* `Papers.«arxiv-2604.14061».admissibleInfoCouplings`
* `Papers.«arxiv-2604.14061».infoConstrainedOT`
* `Papers.«arxiv-2604.14061».infoRegularizedOT`
* `Papers.«arxiv-2604.14061».integral_norm_sub_sq_of_isCoupling`
* `Papers.«arxiv-2604.14061».infoConstrainedOT_stdGaussian_nonneg`
* `Papers.«arxiv-2604.14061».infoRegularizedOT_stdGaussian_nonneg`
* `Papers.«arxiv-2604.14061».infoRegularizedOT_antitone`

## Source correspondence

* `ISIT2026.tex`, Section II-A (lines 141–160):
  - Eq. (144): `admissibleInfoCouplings`, `infoConstrainedOT`.
  - Lines 149–152: `integral_norm_sub_sq_of_isCoupling`.
  - Eq. (156) and line 159: `infoRegularizedOT`, `infoRegularizedOT_stdGaussian_nonneg`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2604_14061

section InfoConstrainedOT

variable {E : Type*} [MeasurableSpace E]

/-- The set of admissible couplings `ρ` of `γ` and `μ` on `E` whose mutual information satisfies
`InformationTheory.mutualInfo ρ ≤ ENNReal.ofReal R`. -/
def admissibleInfoCouplings (γ μ : Measure E) (R : ℝ) : Set (Measure (E × E)) :=
  {ρ | TauCeti.IsCoupling ρ γ μ ∧ InformationTheory.mutualInfo ρ ≤ ENNReal.ofReal R}

/-- Definitional unfolding of `admissibleInfoCouplings`. -/
theorem admissibleInfoCouplings_def (γ μ : Measure E) (R : ℝ) :
    admissibleInfoCouplings γ μ R =
      {ρ | TauCeti.IsCoupling ρ γ μ ∧ InformationTheory.mutualInfo ρ ≤ ENNReal.ofReal R} := by
  rfl

/-- Characterization of membership in `admissibleInfoCouplings γ μ R`. -/
@[simp, grind =]
theorem mem_admissibleInfoCouplings_iff {γ μ : Measure E} {R : ℝ} {ρ : Measure (E × E)} :
    ρ ∈ admissibleInfoCouplings γ μ R ↔
      TauCeti.IsCoupling ρ γ μ ∧ InformationTheory.mutualInfo ρ ≤ ENNReal.ofReal R := by
  rfl

/-- The independent product coupling `γ.prod μ` belongs to `admissibleInfoCouplings γ μ R` for any
two probability measures `γ` and `μ` and any `R : ℝ`. -/
theorem prod_mem_admissibleInfoCouplings (γ μ : Measure E) [IsProbabilityMeasure γ]
    [IsProbabilityMeasure μ] (R : ℝ) :
    γ.prod μ ∈ admissibleInfoCouplings γ μ R :=
  ⟨TauCeti.isCoupling_prod γ μ, by simp [InformationTheory.mutualInfo_prod]⟩

/-- Monotonicity of `admissibleInfoCouplings γ μ R` in the mutual-information budget `R`. -/
theorem admissibleInfoCouplings_mono {γ μ : Measure E} {R₁ R₂ : ℝ} (hR : R₁ ≤ R₂) :
    admissibleInfoCouplings γ μ R₁ ⊆ admissibleInfoCouplings γ μ R₂ :=
  fun _ ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂.trans (ENNReal.ofReal_le_ofReal hR)⟩

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The **information-constrained optimal transport inner-product functional**
`{\sf w}(\gamma, \mu, R) = \sup_{P_{YZ} \in \Pi(\gamma, \mu) : I(Y; Z) \le R} \mathbb{E}[\langle Y,
Z \rangle]`. -/
def infoConstrainedOT (γ μ : Measure E) (R : ℝ) : ℝ :=
  sSup ((fun ρ : Measure (E × E) ↦ ∫ p : E × E, ⟪p.1, p.2⟫ ∂ρ) ''
    admissibleInfoCouplings γ μ R)

/-- Definitional unfolding of `infoConstrainedOT`. -/
theorem infoConstrainedOT_def (γ μ : Measure E) (R : ℝ) :
    infoConstrainedOT γ μ R =
      sSup ((fun ρ : Measure (E × E) ↦ ∫ p : E × E, ⟪p.1, p.2⟫ ∂ρ) ''
        admissibleInfoCouplings γ μ R) := by
  rfl

omit [MeasurableSpace E] in
private lemma inner_le_half_add_norm_sq (y z : E) :
    ⟪y, z⟫ ≤ (‖y‖ ^ 2 + ‖z‖ ^ 2) / 2 := by
  have h0 : 0 ≤ ‖y - z‖ ^ 2 := sq_nonneg _
  rw [norm_sub_sq_real] at h0
  linarith

omit [MeasurableSpace E] in
private lemma abs_inner_le_half_add_norm_sq (y z : E) :
    |⟪y, z⟫| ≤ (‖y‖ ^ 2 + ‖z‖ ^ 2) / 2 := by
  rw [abs_le]
  refine ⟨?_, inner_le_half_add_norm_sq y z⟩
  have h1 := inner_le_half_add_norm_sq (-y) z
  rw [inner_neg_left, norm_neg] at h1
  linarith

/-- For any coupling `ρ` of `γ` and `μ` with finite second moments, the expected inner product
`∫ p, ⟪p.1, p.2⟫ ∂ρ` is bounded above by `((∫ y, ‖y‖ ^ 2 ∂γ) + (∫ z, ‖z‖ ^ 2 ∂μ)) / 2`. -/
theorem integral_inner_le_of_isCoupling {γ μ : Measure E} {ρ : Measure (E × E)}
    (hρ : TauCeti.IsCoupling ρ γ μ) (hγ : Integrable (fun y : E ↦ ‖y‖ ^ 2) γ)
    (hμ : Integrable (fun z : E ↦ ‖z‖ ^ 2) μ) :
    ∫ p : E × E, ⟪p.1, p.2⟫ ∂ρ ≤ ((∫ y, ‖y‖ ^ 2 ∂γ) + (∫ z, ‖z‖ ^ 2 ∂μ)) / 2 := by
  by_cases hint : Integrable (fun p : E × E ↦ ⟪p.1, p.2⟫) ρ
  · have hfst : Integrable (fun p : E × E ↦ ‖p.1‖ ^ 2) ρ := hρ.integrable_comp_fst hγ
    have hsnd : Integrable (fun p : E × E ↦ ‖p.2‖ ^ 2) ρ := hρ.integrable_comp_snd hμ
    calc ∫ p : E × E, ⟪p.1, p.2⟫ ∂ρ
        ≤ ∫ p : E × E, (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) / 2 ∂ρ :=
          integral_mono hint ((hfst.add hsnd).div_const 2) fun p ↦
            inner_le_half_add_norm_sq p.1 p.2
      _ = ((∫ y, ‖y‖ ^ 2 ∂γ) + (∫ z, ‖z‖ ^ 2 ∂μ)) / 2 := by
          rw [integral_div, integral_add hfst hsnd,
            hρ.integral_comp_fst hγ.aestronglyMeasurable,
            hρ.integral_comp_snd hμ.aestronglyMeasurable]
  · rw [integral_undef hint]
    exact div_nonneg (add_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)
      (integral_nonneg fun _ ↦ sq_nonneg _)) zero_le_two

/-- The expected inner products over `admissibleInfoCouplings γ μ R` are bounded above whenever
`γ` and `μ` have finite second moments. -/
theorem bddAbove_image_admissibleInfoCouplings {γ μ : Measure E} (R : ℝ)
    (hγ : Integrable (fun y : E ↦ ‖y‖ ^ 2) γ) (hμ : Integrable (fun z : E ↦ ‖z‖ ^ 2) μ) :
    BddAbove ((fun ρ : Measure (E × E) ↦ ∫ p : E × E, ⟪p.1, p.2⟫ ∂ρ) ''
      admissibleInfoCouplings γ μ R) := by
  refine ⟨((∫ y, ‖y‖ ^ 2 ∂γ) + (∫ z, ‖z‖ ^ 2 ∂μ)) / 2, ?_⟩
  rintro _ ⟨ρ, hρ, rfl⟩
  exact integral_inner_le_of_isCoupling hρ.1 hγ hμ

/-- Second-moment upper bound on `infoConstrainedOT γ μ R`. -/
theorem infoConstrainedOT_le_half_add_integral_norm_sq {γ μ : Measure E} [IsProbabilityMeasure γ]
    [IsProbabilityMeasure μ] (R : ℝ) (hγ : Integrable (fun y : E ↦ ‖y‖ ^ 2) γ)
    (hμ : Integrable (fun z : E ↦ ‖z‖ ^ 2) μ) :
    infoConstrainedOT γ μ R ≤ ((∫ y, ‖y‖ ^ 2 ∂γ) + (∫ z, ‖z‖ ^ 2 ∂μ)) / 2 := by
  rw [infoConstrainedOT_def]
  refine csSup_le (Set.Nonempty.image _ ⟨γ.prod μ, prod_mem_admissibleInfoCouplings γ μ R⟩) ?_
  rintro _ ⟨ρ, hρ, rfl⟩
  exact integral_inner_le_of_isCoupling hρ.1 hγ hμ

/-- Any admissible coupling `ρ ∈ admissibleInfoCouplings γ μ R` yields a lower bound on
`infoConstrainedOT γ μ R` when `γ` and `μ` have finite second moments. -/
theorem le_infoConstrainedOT_of_mem {γ μ : Measure E} {R : ℝ} {ρ : Measure (E × E)}
    (hρ : ρ ∈ admissibleInfoCouplings γ μ R) (hγ : Integrable (fun y : E ↦ ‖y‖ ^ 2) γ)
    (hμ : Integrable (fun z : E ↦ ‖z‖ ^ 2) μ) :
    ∫ p : E × E, ⟪p.1, p.2⟫ ∂ρ ≤ infoConstrainedOT γ μ R := by
  rw [infoConstrainedOT_def]
  exact le_csSup (bddAbove_image_admissibleInfoCouplings R hγ hμ) ⟨ρ, hρ, rfl⟩

/-- Monotonicity of `infoConstrainedOT γ μ R` in the mutual-information budget `R₁ ≤ R₂` when
`γ` and `μ` are probability measures with finite second moments. -/
theorem infoConstrainedOT_mono {γ μ : Measure E} [IsProbabilityMeasure γ]
    [IsProbabilityMeasure μ] (hγ : Integrable (fun y : E ↦ ‖y‖ ^ 2) γ)
    (hμ : Integrable (fun z : E ↦ ‖z‖ ^ 2) μ) {R₁ R₂ : ℝ} (hR : R₁ ≤ R₂) :
    infoConstrainedOT γ μ R₁ ≤ infoConstrainedOT γ μ R₂ := by
  rw [infoConstrainedOT_def, infoConstrainedOT_def]
  exact csSup_le_csSup (bddAbove_image_admissibleInfoCouplings R₂ hγ hμ)
    (Set.Nonempty.image _ ⟨γ.prod μ, prod_mem_admissibleInfoCouplings γ μ R₁⟩)
    (Set.image_mono (admissibleInfoCouplings_mono hR))

/-- On a second-countable Borel inner product space, the inner product `(y, z) ↦ ⟪y, z⟫` is
integrable under any coupling `ρ` of two measures `γ` and `μ` with finite second moments. -/
theorem integrable_inner_of_isCoupling [BorelSpace E] [SecondCountableTopology E]
    {γ μ : Measure E} {ρ : Measure (E × E)} (hρ : TauCeti.IsCoupling ρ γ μ)
    (hγ : Integrable (fun y : E ↦ ‖y‖ ^ 2) γ) (hμ : Integrable (fun z : E ↦ ‖z‖ ^ 2) μ) :
    Integrable (fun p : E × E ↦ ⟪p.1, p.2⟫) ρ := by
  refine (((hρ.integrable_comp_fst hγ).add (hρ.integrable_comp_snd hμ)).div_const 2).mono'
    continuous_inner.aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
  rw [Real.norm_eq_abs]
  exact abs_inner_le_half_add_norm_sq p.1 p.2

/-- **Quadratic $W_2$ identity for couplings**: for any coupling `ρ` of `γ` and `μ` with finite
second moments on a second-countable Borel inner product space,
`∫ p, ‖p.1 - p.2‖ ^ 2 ∂ρ = (∫ y, ‖y‖ ^ 2 ∂γ) + (∫ z, ‖z‖ ^ 2 ∂μ) - 2 * ∫ p, ⟪p.1, p.2⟫ ∂ρ`. -/
theorem integral_norm_sub_sq_of_isCoupling [BorelSpace E] [SecondCountableTopology E]
    {γ μ : Measure E} {ρ : Measure (E × E)} (hρ : TauCeti.IsCoupling ρ γ μ)
    (hγ : Integrable (fun y : E ↦ ‖y‖ ^ 2) γ) (hμ : Integrable (fun z : E ↦ ‖z‖ ^ 2) μ) :
    ∫ p : E × E, ‖p.1 - p.2‖ ^ 2 ∂ρ =
      (∫ y, ‖y‖ ^ 2 ∂γ) + (∫ z, ‖z‖ ^ 2 ∂μ) - 2 * ∫ p : E × E, ⟪p.1, p.2⟫ ∂ρ := by
  have hfst : Integrable (fun p : E × E ↦ ‖p.1‖ ^ 2) ρ := hρ.integrable_comp_fst hγ
  have hsnd : Integrable (fun p : E × E ↦ ‖p.2‖ ^ 2) ρ := hρ.integrable_comp_snd hμ
  have hsum : Integrable (fun p : E × E ↦ ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) ρ := hfst.add hsnd
  have hinner : Integrable (fun p : E × E ↦ ⟪p.1, p.2⟫) ρ :=
    integrable_inner_of_isCoupling hρ hγ hμ
  have hcongr : (fun p : E × E ↦ ‖p.1 - p.2‖ ^ 2) =
      fun p : E × E ↦ (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) - 2 * ⟪p.1, p.2⟫ := by
    funext p
    rw [norm_sub_sq_real]
    ring
  rw [hcongr, integral_sub hsum (hinner.const_mul 2), integral_add hfst hsnd,
    integral_const_mul, hρ.integral_comp_fst hγ.aestronglyMeasurable,
    hρ.integral_comp_snd hμ.aestronglyMeasurable]

/-- Under a product measure `γ.prod μ` where `γ` has centered linear marginals
`∀ z : E, ∫ y : E, ⟪y, z⟫ ∂γ = 0`, the expected inner product vanishes. -/
theorem integral_inner_prod_eq_zero {γ μ : Measure E} [SFinite γ] [SFinite μ]
    (hcenter : ∀ z : E, ∫ y : E, ⟪y, z⟫ ∂γ = 0) :
    ∫ p : E × E, ⟪p.1, p.2⟫ ∂(γ.prod μ) = 0 := by
  by_cases hint : Integrable (fun p : E × E ↦ ⟪p.1, p.2⟫) (γ.prod μ)
  · rw [integral_prod_symm _ hint]
    simp [hcenter]
  · exact integral_undef hint

/-- When `γ` and `μ` are probability measures with finite second moments and `γ` has centered
linear marginals `∀ z : E, ∫ y : E, ⟪y, z⟫ ∂γ = 0`, `0 ≤ infoConstrainedOT γ μ R` for all
`R : ℝ`. -/
theorem infoConstrainedOT_nonneg_of_integral_eq_zero
    {γ μ : Measure E} [IsProbabilityMeasure γ] [IsProbabilityMeasure μ] (R : ℝ)
    (hγ : Integrable (fun y : E ↦ ‖y‖ ^ 2) γ) (hμ : Integrable (fun z : E ↦ ‖z‖ ^ 2) μ)
    (hcenter : ∀ z : E, ∫ y : E, ⟪y, z⟫ ∂γ = 0) :
    0 ≤ infoConstrainedOT γ μ R := by
  have hle := le_infoConstrainedOT_of_mem (prod_mem_admissibleInfoCouplings γ μ R) hγ hμ
  rwa [integral_inner_prod_eq_zero hcenter] at hle

/-- The squared norm `y ↦ ‖y‖ ^ 2` is integrable under `ProbabilityTheory.stdGaussian E`. -/
theorem integrable_norm_sq_stdGaussian [FiniteDimensional ℝ E] [BorelSpace E] :
    Integrable (fun y : E ↦ ‖y‖ ^ 2) (ProbabilityTheory.stdGaussian E) :=
  (IsGaussian.memLp_id (ProbabilityTheory.stdGaussian E) 2 (by simp)).norm.integrable_sq

/-- For `γ = ProbabilityTheory.stdGaussian E` and any probability measure `μ` with finite second
moment, `0 ≤ infoConstrainedOT (ProbabilityTheory.stdGaussian E) μ R`. -/
theorem infoConstrainedOT_stdGaussian_nonneg [FiniteDimensional ℝ E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] (R : ℝ)
    (hμ : Integrable (fun z : E ↦ ‖z‖ ^ 2) μ) :
    0 ≤ infoConstrainedOT (ProbabilityTheory.stdGaussian E) μ R := by
  refine infoConstrainedOT_nonneg_of_integral_eq_zero R integrable_norm_sq_stdGaussian hμ
    fun z ↦ ?_
  have h0 : ∫ y : E, innerSL ℝ z y ∂ProbabilityTheory.stdGaussian E = 0 :=
    integral_strongDual_stdGaussian (innerSL ℝ z)
  exact (integral_congr_ae (ae_of_all _ fun y ↦ real_inner_comm z y)).trans h0

/-- The **information-regularized optimal transport functional**
`{\sf f}(\gamma, \mu, \beta) = \sup_{R > 0} \{{\sf w}(\gamma, \mu, R) - \beta R\}`. -/
def infoRegularizedOT (γ μ : Measure E) (β : ℝ) : ℝ :=
  sSup ((fun R : ℝ ↦ infoConstrainedOT γ μ R - β * R) '' Set.Ioi (0 : ℝ))

/-- Definitional unfolding of `infoRegularizedOT`. -/
theorem infoRegularizedOT_def (γ μ : Measure E) (β : ℝ) :
    infoRegularizedOT γ μ β =
      sSup ((fun R : ℝ ↦ infoConstrainedOT γ μ R - β * R) '' Set.Ioi (0 : ℝ)) := by
  rfl

/-- The objective `R ↦ infoConstrainedOT γ μ R - β * R` is bounded above on `Set.Ioi 0` when
`γ, μ` are probability measures with finite second moments and `0 ≤ β`. -/
theorem bddAbove_image_infoRegularizedOT
    {γ μ : Measure E} [IsProbabilityMeasure γ] [IsProbabilityMeasure μ]
    (hγ : Integrable (fun y : E ↦ ‖y‖ ^ 2) γ) (hμ : Integrable (fun z : E ↦ ‖z‖ ^ 2) μ)
    {β : ℝ} (hβ : 0 ≤ β) :
    BddAbove ((fun R : ℝ ↦ infoConstrainedOT γ μ R - β * R) '' Set.Ioi (0 : ℝ)) := by
  refine ⟨((∫ y, ‖y‖ ^ 2 ∂γ) + (∫ z, ‖z‖ ^ 2 ∂μ)) / 2, ?_⟩
  rintro _ ⟨R, hR, rfl⟩
  have hRpos : 0 < R := hR
  have hle := infoConstrainedOT_le_half_add_integral_norm_sq R hγ hμ
  have hmul : 0 ≤ β * R := mul_nonneg hβ hRpos.le
  linarith

/-- Any `R > 0` provides a lower bound `infoConstrainedOT γ μ R - β * R ≤ infoRegularizedOT γ μ β`
when `0 ≤ β` and `γ, μ` are probability measures with finite second moments. -/
theorem le_infoRegularizedOT_of_pos
    {γ μ : Measure E} [IsProbabilityMeasure γ] [IsProbabilityMeasure μ]
    (hγ : Integrable (fun y : E ↦ ‖y‖ ^ 2) γ) (hμ : Integrable (fun z : E ↦ ‖z‖ ^ 2) μ)
    {β : ℝ} (hβ : 0 ≤ β) {R : ℝ} (hR : 0 < R) :
    infoConstrainedOT γ μ R - β * R ≤ infoRegularizedOT γ μ β := by
  rw [infoRegularizedOT_def]
  exact le_csSup (bddAbove_image_infoRegularizedOT hγ hμ hβ) ⟨R, hR, rfl⟩

/-- Antitonicity of `infoRegularizedOT γ μ β` in `β ∈ [0, ∞)` when `γ, μ` are probability measures
with finite second moments. -/
theorem infoRegularizedOT_antitone
    {γ μ : Measure E} [IsProbabilityMeasure γ] [IsProbabilityMeasure μ]
    (hγ : Integrable (fun y : E ↦ ‖y‖ ^ 2) γ) (hμ : Integrable (fun z : E ↦ ‖z‖ ^ 2) μ)
    {β₁ β₂ : ℝ} (hβ₁ : 0 ≤ β₁) (hβ : β₁ ≤ β₂) :
    infoRegularizedOT γ μ β₂ ≤ infoRegularizedOT γ μ β₁ := by
  rw [infoRegularizedOT_def]
  refine csSup_le (Set.Nonempty.image _ Set.nonempty_Ioi) ?_
  rintro _ ⟨R, hR, rfl⟩
  have hRpos : 0 < R := hR
  have hle : infoConstrainedOT γ μ R - β₂ * R ≤ infoConstrainedOT γ μ R - β₁ * R := by nlinarith
  exact hle.trans (le_infoRegularizedOT_of_pos hγ hμ hβ₁ hRpos)

/-- For `γ = ProbabilityTheory.stdGaussian E` and any probability measure `μ` with finite second
moment, `0 ≤ infoRegularizedOT (ProbabilityTheory.stdGaussian E) μ β` for all `0 ≤ β`. -/
theorem infoRegularizedOT_stdGaussian_nonneg [FiniteDimensional ℝ E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] (hμ : Integrable (fun z : E ↦ ‖z‖ ^ 2) μ)
    {β : ℝ} (hβ : 0 ≤ β) :
    0 ≤ infoRegularizedOT (ProbabilityTheory.stdGaussian E) μ β := by
  by_contra hlt
  push Not at hlt
  rcases eq_or_lt_of_le hβ with rfl | hβpos
  · have h1 := le_infoRegularizedOT_of_pos integrable_norm_sq_stdGaussian hμ le_rfl zero_lt_one
    have h0 := infoConstrainedOT_stdGaussian_nonneg 1 hμ
    linarith
  · set R : ℝ := -infoRegularizedOT (ProbabilityTheory.stdGaussian E) μ β / (2 * β)
    have hRpos : 0 < R := div_pos (neg_pos.mpr hlt) (by positivity)
    have h1 := le_infoRegularizedOT_of_pos integrable_norm_sq_stdGaussian hμ hβ hRpos
    have h0 := infoConstrainedOT_stdGaussian_nonneg R hμ
    have hβR : β * R = -infoRegularizedOT (ProbabilityTheory.stdGaussian E) μ β / 2 := by
      simp only [R]
      field_simp [hβpos.ne']
    linarith

end InfoConstrainedOT

end Papers.arxiv_2604_14061

end
