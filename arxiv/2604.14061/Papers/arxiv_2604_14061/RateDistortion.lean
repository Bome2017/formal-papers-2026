module

public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel
public import TauCeti.MeasureTheory.OptimalTransport.Coupling

import PaperLib.MeasureTheory.Constructions.ClopenSplitting
import PaperLib.MeasureTheory.OptimalTransport.DiscreteCoupling
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.Lemmas
import Mathlib.Topology.MetricSpace.ProperSpace.Real

/-!
# Rate-Distortion Theory and Conditional i.i.d. Coupling Equivalence

This module formalizes Section II-C (Definition 2 and eq. `\eqref{e21}`) of Jingbo Liu,
*Two-Sided Bounds for Entropic Optimal Transport via a Rate-Distortion Integral*
(`arXiv:2604.14061v1`, `CC0 1.0`):

* `distCouplings μ v` and `selfCouplingsWithin μ σ` ($\Pi_\sigma(\mu)$), explicitly requiring
  `Integrable (fun p ↦ dist p.1 p.2 ^ 2) ρ` so non-integrable couplings cannot exploit the
  Bochner `0` default.
* `ennrealRateDistortion`, `rateDistortion` ($R_\mu(v)$),
  `ennrealRadiusRateDistortion`, `radiusRateDistortion` ($r_\mu(\sigma) = R_\mu(\sigma^2)$),
  `ennrealSelfRateDistortion`, and `selfRateDistortion` ($i_\mu(\sigma)$).
* Two-sided comparison $r_\mu(\sigma) \le i_\mu(\sigma) \le r_\mu(\sigma / 2)$ via conditional
  i.i.d. coupling (`ennrealSelfRateDistortion_le_of_mem_distCouplings`) and Markov-kernel data
  processing on standard Borel spaces
  (`ennrealSelfRateDistortion_le_ennrealRadiusRateDistortion_half`).
* Finiteness (`ennrealSelfRateDistortion_ne_top_of_pos`, `ennrealSelfRateDistortion_eq_zero_of_ge`)
  and antitonicity (`selfRateDistortion_antitoneOn_Ioi`) for finite-second-moment probability
  measures on finite-dimensional real normed spaces, guarding against `⊤.toReal = 0` on `(0, ∞)`.

## Main declarations

* `Papers.«arxiv-2604.14061».distCouplings`,
  `Papers.«arxiv-2604.14061».selfCouplingsWithin`
* `Papers.«arxiv-2604.14061».ennrealRateDistortion`,
  `Papers.«arxiv-2604.14061».rateDistortion`
* `Papers.«arxiv-2604.14061».ennrealRadiusRateDistortion`,
  `Papers.«arxiv-2604.14061».radiusRateDistortion`
* `Papers.«arxiv-2604.14061».ennrealSelfRateDistortion`,
  `Papers.«arxiv-2604.14061».selfRateDistortion`
* `Papers.«arxiv-2604.14061».ennrealRadiusRateDistortion_le_ennrealSelfRateDistortion`,
  `Papers.«arxiv-2604.14061».ennrealSelfRateDistortion_le_of_mem_distCouplings`,
  `Papers.«arxiv-2604.14061».ennrealSelfRateDistortion_le_ennrealRadiusRateDistortion_half`
* `Papers.«arxiv-2604.14061».ennrealSelfRateDistortion_ne_top_of_pos`,
  `Papers.«arxiv-2604.14061».selfRateDistortion_eq_zero_of_ge`,
  `Papers.«arxiv-2604.14061».selfRateDistortion_antitoneOn_Ioi`

## Source correspondence

* `ISIT2026.tex`, Section II-C (lines 246–287):
  - Eq. (249) ($\Pi_\sigma(\mu)$): `selfCouplingsWithin`.
  - Definition 2 (`\label{def_rd}`, eqs. (258), (263), (267)): `distCouplings`,
    `ennrealRateDistortion`, `rateDistortion`, `ennrealRadiusRateDistortion`,
    `radiusRateDistortion`, `ennrealSelfRateDistortion`, `selfRateDistortion`.
  - Eq. `\eqref{e21}` ($r_\mu(\sigma) \le i_\mu(\sigma) \le r_\mu(\sigma / 2)$):
    `ennrealRadiusRateDistortion_le_ennrealSelfRateDistortion`,
    `radiusRateDistortion_le_selfRateDistortion`,
    `ennrealSelfRateDistortion_le_of_mem_distCouplings`,
    `ennrealSelfRateDistortion_le_ennrealRadiusRateDistortion_half`,
    `selfRateDistortion_le_radiusRateDistortion_half`.

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2604_14061

section RateDistortion

variable {T : Type*} [PseudoMetricSpace T] [MeasurableSpace T]

/-- The set of joint probability measures `ρ` on `T × T` with second marginal `ρ.snd = μ`,
integrable squared distortion, and `∫ p, dist p.1 p.2 ^ 2 ∂ρ ≤ v` (Definition 2, line 260). -/
def distCouplings (μ : Measure T) (v : ℝ) : Set (Measure (T × T)) :=
  {ρ | IsProbabilityMeasure ρ ∧ ρ.snd = μ ∧
    Integrable (fun p : T × T ↦ dist p.1 p.2 ^ 2) ρ ∧ ∫ p : T × T, dist p.1 p.2 ^ 2 ∂ρ ≤ v}

/-- Definitional unfolding of `distCouplings`. -/
theorem distCouplings_def (μ : Measure T) (v : ℝ) :
    distCouplings μ v =
      {ρ | IsProbabilityMeasure ρ ∧ ρ.snd = μ ∧
        Integrable (fun p : T × T ↦ dist p.1 p.2 ^ 2) ρ ∧
          ∫ p : T × T, dist p.1 p.2 ^ 2 ∂ρ ≤ v} := by
  rfl

/-- Characterization of membership in `distCouplings μ v`. -/
@[simp, grind =]
theorem mem_distCouplings_iff {μ : Measure T} {v : ℝ} {ρ : Measure (T × T)} :
    ρ ∈ distCouplings μ v ↔
      IsProbabilityMeasure ρ ∧ ρ.snd = μ ∧
        Integrable (fun p : T × T ↦ dist p.1 p.2 ^ 2) ρ ∧
          ∫ p : T × T, dist p.1 p.2 ^ 2 ∂ρ ≤ v := by
  rfl

/-- Monotonicity of `distCouplings μ v` in the distortion threshold `v`. -/
theorem distCouplings_mono {μ : Measure T} {v₁ v₂ : ℝ} (hv : v₁ ≤ v₂) :
    distCouplings μ v₁ ⊆ distCouplings μ v₂ :=
  fun _ ⟨h₁, h₂, h₃, h₄⟩ ↦ ⟨h₁, h₂, h₃, h₄.trans hv⟩

/-- The set $\Pi_\sigma(\mu)$ of self-couplings `ρ` of `μ` (`TauCeti.IsCoupling ρ μ μ`) with
integrable squared distortion satisfying `∫ p, dist p.1 p.2 ^ 2 ∂ρ ≤ σ ^ 2` (eq. (249)). -/
def selfCouplingsWithin (μ : Measure T) (σ : ℝ) : Set (Measure (T × T)) :=
  {ρ | TauCeti.IsCoupling ρ μ μ ∧
    Integrable (fun p : T × T ↦ dist p.1 p.2 ^ 2) ρ ∧ ∫ p : T × T, dist p.1 p.2 ^ 2 ∂ρ ≤ σ ^ 2}

/-- Definitional unfolding of `selfCouplingsWithin`. -/
theorem selfCouplingsWithin_def (μ : Measure T) (σ : ℝ) :
    selfCouplingsWithin μ σ =
      {ρ | TauCeti.IsCoupling ρ μ μ ∧
        Integrable (fun p : T × T ↦ dist p.1 p.2 ^ 2) ρ ∧
          ∫ p : T × T, dist p.1 p.2 ^ 2 ∂ρ ≤ σ ^ 2} := by
  rfl

/-- Characterization of membership in `selfCouplingsWithin μ σ`. -/
@[simp, grind =]
theorem mem_selfCouplingsWithin_iff {μ : Measure T} {σ : ℝ} {ρ : Measure (T × T)} :
    ρ ∈ selfCouplingsWithin μ σ ↔
      TauCeti.IsCoupling ρ μ μ ∧
        Integrable (fun p : T × T ↦ dist p.1 p.2 ^ 2) ρ ∧
          ∫ p : T × T, dist p.1 p.2 ^ 2 ∂ρ ≤ σ ^ 2 := by
  rfl

/-- For a probability measure `μ`, every self-coupling in `selfCouplingsWithin μ σ` belongs to
`distCouplings μ (σ ^ 2)`. -/
theorem selfCouplingsWithin_subset_distCouplings (μ : Measure T) [IsProbabilityMeasure μ]
    (σ : ℝ) :
    selfCouplingsWithin μ σ ⊆ distCouplings μ (σ ^ 2) :=
  fun _ ⟨hρ, hint, hdist⟩ ↦ ⟨hρ.isProbabilityMeasure, hρ.snd_eq, hint, hdist⟩

/-- Monotonicity of `selfCouplingsWithin μ σ` for `0 ≤ σ₁ ≤ σ₂`. -/
theorem selfCouplingsWithin_mono {μ : Measure T} {σ₁ σ₂ : ℝ} (hσ₁ : 0 ≤ σ₁) (hσ : σ₁ ≤ σ₂) :
    selfCouplingsWithin μ σ₁ ⊆ selfCouplingsWithin μ σ₂ :=
  fun _ ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃.trans (pow_le_pow_left₀ hσ₁ hσ 2)⟩

/-- When `(x, y) ↦ dist x y` is measurable on `T × T`, the diagonal coupling `μ.diagonalCoupling`
belongs to `selfCouplingsWithin μ σ` for every `σ`. -/
theorem diagonalCoupling_mem_selfCouplingsWithin
    (hdist : Measurable (fun p : T × T ↦ dist p.1 p.2)) (μ : Measure T) (σ : ℝ) :
    μ.diagonalCoupling ∈ selfCouplingsWithin μ σ := by
  have hmap_eq : μ.map (fun x : T ↦ (x, x)) = μ.diagonalCoupling :=
    (μ.measurePreserving_diagonal).map_eq
  have hmeas : Measurable (fun x : T ↦ (x, x)) := measurable_id.prodMk measurable_id
  have hf_meas : Measurable (fun p : T × T ↦ dist p.1 p.2 ^ 2) := hdist.pow_const 2
  have hint : Integrable (fun p : T × T ↦ dist p.1 p.2 ^ 2) μ.diagonalCoupling := by
    rw [← hmap_eq, integrable_map_measure hf_meas.aestronglyMeasurable hmeas.aemeasurable]
    simp [Function.comp_def]
  refine ⟨μ.isCoupling_diagonalCoupling, hint, ?_⟩
  rw [← hmap_eq, integral_map hmeas.aemeasurable hf_meas.aestronglyMeasurable]
  simp [sq_nonneg σ]

/-- When `(x, y) ↦ dist x y` is measurable on `T × T`, `(Measure.dirac x₀).prod (Measure.dirac x₀)`
belongs to `selfCouplingsWithin (Measure.dirac x₀) σ`. -/
theorem dirac_prod_dirac_mem_selfCouplingsWithin
    (hdist : Measurable (fun p : T × T ↦ dist p.1 p.2)) (x₀ : T) (σ : ℝ) :
    (Measure.dirac x₀).prod (Measure.dirac x₀) ∈ selfCouplingsWithin (Measure.dirac x₀) σ := by
  have hdiag : (Measure.dirac x₀).diagonalCoupling =
      (Measure.dirac x₀).prod (Measure.dirac x₀) := by
    rw [((Measure.dirac x₀).isCoupling_diagonalCoupling).eq_dirac, Measure.dirac_prod_dirac]
  rw [← hdiag]
  exact diagonalCoupling_mem_selfCouplingsWithin hdist (Measure.dirac x₀) σ

/-- Extended-real **rate-distortion function**
`R_\mu(v) = \inf_{P_{UZ} \in \mathrm{distCouplings}(\mu, v)} I(U; Z)` (Definition 2). -/
def ennrealRateDistortion (μ : Measure T) (v : ℝ) : ℝ≥0∞ :=
  ⨅ ρ ∈ distCouplings μ v, InformationTheory.mutualInfo ρ

/-- Definitional unfolding of `ennrealRateDistortion`. -/
theorem ennrealRateDistortion_def (μ : Measure T) (v : ℝ) :
    ennrealRateDistortion μ v = ⨅ ρ ∈ distCouplings μ v, InformationTheory.mutualInfo ρ := by
  rfl

/-- Real-valued **rate-distortion function** `R_\mu(v) = (ennrealRateDistortion μ v).toReal`. -/
def rateDistortion (μ : Measure T) (v : ℝ) : ℝ :=
  (ennrealRateDistortion μ v).toReal

/-- Definitional unfolding of `rateDistortion`. -/
theorem rateDistortion_def (μ : Measure T) (v : ℝ) :
    rateDistortion μ v = (ennrealRateDistortion μ v).toReal := by
  rfl

/-- Nonnegativity of `rateDistortion μ v`. -/
theorem rateDistortion_nonneg (μ : Measure T) (v : ℝ) : 0 ≤ rateDistortion μ v :=
  ENNReal.toReal_nonneg

/-- Extended-real **radius rate-distortion function** `r_\mu(\sigma) = R_\mu(\sigma^2)`. -/
def ennrealRadiusRateDistortion (μ : Measure T) (σ : ℝ) : ℝ≥0∞ :=
  ennrealRateDistortion μ (σ ^ 2)

/-- Definitional unfolding of `ennrealRadiusRateDistortion`. -/
theorem ennrealRadiusRateDistortion_def (μ : Measure T) (σ : ℝ) :
    ennrealRadiusRateDistortion μ σ = ennrealRateDistortion μ (σ ^ 2) := by
  rfl

/-- Real-valued **radius rate-distortion function** `r_\mu(\sigma) = R_\mu(\sigma^2)`. -/
def radiusRateDistortion (μ : Measure T) (σ : ℝ) : ℝ :=
  rateDistortion μ (σ ^ 2)

/-- Definitional unfolding of `radiusRateDistortion`. -/
theorem radiusRateDistortion_def (μ : Measure T) (σ : ℝ) :
    radiusRateDistortion μ σ = rateDistortion μ (σ ^ 2) := by
  rfl

/-- `radiusRateDistortion μ σ` equals `(ennrealRadiusRateDistortion μ σ).toReal`. -/
theorem radiusRateDistortion_eq_toReal (μ : Measure T) (σ : ℝ) :
    radiusRateDistortion μ σ = (ennrealRadiusRateDistortion μ σ).toReal := by
  rfl

/-- Nonnegativity of `radiusRateDistortion μ σ`. -/
theorem radiusRateDistortion_nonneg (μ : Measure T) (σ : ℝ) : 0 ≤ radiusRateDistortion μ σ :=
  ENNReal.toReal_nonneg

/-- Extended-real **self-coupling rate-distortion function**
`i_\mu(\sigma) = \inf_{P_{Z\hat{Z}} \in \Pi_\sigma(\mu)} I(Z; \hat{Z})`. -/
def ennrealSelfRateDistortion (μ : Measure T) (σ : ℝ) : ℝ≥0∞ :=
  ⨅ ρ ∈ selfCouplingsWithin μ σ, InformationTheory.mutualInfo ρ

/-- Definitional unfolding of `ennrealSelfRateDistortion`. -/
theorem ennrealSelfRateDistortion_def (μ : Measure T) (σ : ℝ) :
    ennrealSelfRateDistortion μ σ =
      ⨅ ρ ∈ selfCouplingsWithin μ σ, InformationTheory.mutualInfo ρ := by
  rfl

/-- Real-valued **self-coupling rate-distortion function**
`i_\mu(\sigma) = (ennrealSelfRateDistortion μ σ).toReal`. -/
def selfRateDistortion (μ : Measure T) (σ : ℝ) : ℝ :=
  (ennrealSelfRateDistortion μ σ).toReal

/-- Definitional unfolding of `selfRateDistortion`. -/
theorem selfRateDistortion_def (μ : Measure T) (σ : ℝ) :
    selfRateDistortion μ σ = (ennrealSelfRateDistortion μ σ).toReal := by
  rfl

/-- Nonnegativity of `selfRateDistortion μ σ`. -/
theorem selfRateDistortion_nonneg (μ : Measure T) (σ : ℝ) : 0 ≤ selfRateDistortion μ σ :=
  ENNReal.toReal_nonneg

/-- Any `ρ ∈ distCouplings μ v` gives an upper bound on `ennrealRateDistortion μ v`. -/
theorem ennrealRateDistortion_le_of_mem {μ : Measure T} {v : ℝ} {ρ : Measure (T × T)}
    (hρ : ρ ∈ distCouplings μ v) :
    ennrealRateDistortion μ v ≤ InformationTheory.mutualInfo ρ :=
  iInf₂_le ρ hρ

/-- Any self-coupling `ρ ∈ selfCouplingsWithin μ σ` gives an upper bound on
`ennrealSelfRateDistortion μ σ`. -/
theorem ennrealSelfRateDistortion_le_of_mem {μ : Measure T} {σ : ℝ} {ρ : Measure (T × T)}
    (hρ : ρ ∈ selfCouplingsWithin μ σ) :
    ennrealSelfRateDistortion μ σ ≤ InformationTheory.mutualInfo ρ :=
  iInf₂_le ρ hρ

/-- Antitonicity of `ennrealSelfRateDistortion μ` on `Set.Ici 0`. -/
theorem ennrealSelfRateDistortion_antitoneOn (μ : Measure T) :
    AntitoneOn (ennrealSelfRateDistortion μ) (Set.Ici (0 : ℝ)) :=
  fun _ hσ₁ _ _ hσ ↦ biInf_mono (selfCouplingsWithin_mono hσ₁ hσ)

/-- Antitonicity of `selfRateDistortion μ` on `Set.Ici 0` when finite at the left endpoint. -/
theorem selfRateDistortion_antitoneOn {μ : Measure T} {σ₁ σ₂ : ℝ} (hσ₁ : 0 ≤ σ₁)
    (hσ : σ₁ ≤ σ₂) (hfin : ennrealSelfRateDistortion μ σ₁ ≠ ⊤) :
    selfRateDistortion μ σ₂ ≤ selfRateDistortion μ σ₁ :=
  ENNReal.toReal_mono hfin (ennrealSelfRateDistortion_antitoneOn μ hσ₁ (hσ₁.trans hσ) hσ)

/-- The extended-real self-coupling rate-distortion function of a Dirac measure vanishes. -/
theorem ennrealSelfRateDistortion_dirac
    (hdist : Measurable (fun p : T × T ↦ dist p.1 p.2)) (x₀ : T) (σ : ℝ) :
    ennrealSelfRateDistortion (Measure.dirac x₀) σ = 0 := by
  refine le_antisymm ?_ bot_le
  refine (ennrealSelfRateDistortion_le_of_mem
    (dirac_prod_dirac_mem_selfCouplingsWithin hdist x₀ σ)).trans ?_
  simp [InformationTheory.mutualInfo_prod]

/-- The real-valued self-coupling rate-distortion function of a Dirac measure vanishes. -/
theorem selfRateDistortion_dirac
    (hdist : Measurable (fun p : T × T ↦ dist p.1 p.2)) (x₀ : T) (σ : ℝ) :
    selfRateDistortion (Measure.dirac x₀) σ = 0 := by
  rw [selfRateDistortion_def, ennrealSelfRateDistortion_dirac hdist x₀ σ, ENNReal.toReal_zero]

/-- **First inequality of Observation `\eqref{e21}` (extended-real form)**:
`ennrealRadiusRateDistortion μ σ ≤ ennrealSelfRateDistortion μ σ`. -/
theorem ennrealRadiusRateDistortion_le_ennrealSelfRateDistortion (μ : Measure T)
    [IsProbabilityMeasure μ] (σ : ℝ) :
    ennrealRadiusRateDistortion μ σ ≤ ennrealSelfRateDistortion μ σ :=
  biInf_mono (selfCouplingsWithin_subset_distCouplings μ σ)

/-- **First inequality of Observation `\eqref{e21}` (real-valued form)**:
`radiusRateDistortion μ σ ≤ selfRateDistortion μ σ` when `ennrealSelfRateDistortion μ σ ≠ ⊤`. -/
theorem radiusRateDistortion_le_selfRateDistortion (μ : Measure T) [IsProbabilityMeasure μ]
    (σ : ℝ) (hfin : ennrealSelfRateDistortion μ σ ≠ ⊤) :
    radiusRateDistortion μ σ ≤ selfRateDistortion μ σ :=
  ENNReal.toReal_mono hfin (ennrealRadiusRateDistortion_le_ennrealSelfRateDistortion μ σ)

omit [MeasurableSpace T] in
private lemma dist_sq_triangle_two (u z₁ z₂ : T) :
    dist z₁ z₂ ^ 2 ≤ 2 * dist u z₁ ^ 2 + 2 * dist u z₂ ^ 2 := by
  have htri : dist z₁ z₂ ≤ dist u z₁ + dist u z₂ := by
    rw [dist_comm u z₁]
    exact dist_triangle z₁ u z₂
  have hsq : dist z₁ z₂ ^ 2 ≤ (dist u z₁ + dist u z₂) ^ 2 :=
    pow_le_pow_left₀ dist_nonneg htri 2
  have h2 : (dist u z₁ + dist u z₂) ^ 2 ≤ 2 * dist u z₁ ^ 2 + 2 * dist u z₂ ^ 2 := by
    have : 0 ≤ (dist u z₁ - dist u z₂) ^ 2 := sq_nonneg _
    linarith
  exact hsq.trans h2

/-- **Conditional i.i.d. coupling bound for Observation `\eqref{e21}`**:
given `ρ ∈ distCouplings μ ((σ / 2) ^ 2)` on a standard Borel space `T` with measurable distance,
forming `(Z, Z')` conditionally i.i.d. given `U` yields a self-coupling of `μ` with expected squared
distortion at most `σ ^ 2` and mutual information at most `InformationTheory.mutualInfo ρ`. -/
theorem ennrealSelfRateDistortion_le_of_mem_distCouplings [StandardBorelSpace T]
    (hdist : Measurable (fun p : T × T ↦ dist p.1 p.2))
    {μ : Measure T} [IsProbabilityMeasure μ] {σ : ℝ} {ρ : Measure (T × T)}
    (hρ : ρ ∈ distCouplings μ ((σ / 2) ^ 2)) :
    ennrealSelfRateDistortion μ σ ≤ InformationTheory.mutualInfo ρ := by
  have : Nonempty T := by
    by_contra h
    rw [not_nonempty_iff] at h
    have h1 := measure_univ (μ := μ)
    rw [univ_eq_empty_iff.mpr h, measure_empty] at h1
    exact zero_ne_one h1
  have : IsProbabilityMeasure ρ := hρ.1
  have hρ_snd : ρ.snd = μ := hρ.2.1
  have hint : Integrable (fun p : T × T ↦ dist p.1 p.2 ^ 2) ρ := hρ.2.2.1
  have hρ_dist : ∫ p : T × T, dist p.1 p.2 ^ 2 ∂ρ ≤ (σ / 2) ^ 2 := hρ.2.2.2
  let κ : Kernel T T := ρ.condKernel
  have hdis : ρ.fst ⊗ₘ κ = ρ := Measure.disintegrate ρ κ
  have hκ_fst : κ ∘ₘ ρ.fst = μ := by
    rw [← Measure.snd_compProd, hdis, hρ_snd]
  let ν : Measure (T × T) := (κ ∥ₖ Kernel.id) ∘ₘ ρ
  have hν_eq : ν = (κ ×ₖ κ) ∘ₘ ρ.fst := by
    calc ν = (κ ∥ₖ Kernel.id) ∘ₘ (ρ.fst ⊗ₘ κ) := by rw [hdis]
      _ = (κ ∥ₖ Kernel.id) ∘ₘ ((Kernel.id ×ₖ κ) ∘ₘ ρ.fst) := by
          rw [Measure.compProd_eq_comp_prod]
      _ = ((κ ∥ₖ Kernel.id) ∘ₖ (Kernel.id ×ₖ κ)) ∘ₘ ρ.fst := Measure.comp_assoc
      _ = (κ ×ₖ κ) ∘ₘ ρ.fst := by
          rw [Kernel.parallelComp_comp_prod, Kernel.comp_id, Kernel.id_comp]
  have hν_fst : ν.fst = μ := by
    rw [hν_eq, Measure.fst, Measure.map_comp _ _ measurable_fst, ← Kernel.fst_eq,
      Kernel.fst_prod, hκ_fst]
  have hν_snd : ν.snd = μ := by
    rw [hν_eq, Measure.snd, Measure.map_comp _ _ measurable_snd, ← Kernel.snd_eq,
      Kernel.snd_prod, hκ_fst]
  have hν_coupl : TauCeti.IsCoupling ν μ μ := ⟨hν_fst, hν_snd⟩
  have hν_mi : InformationTheory.mutualInfo ν ≤ InformationTheory.mutualInfo ρ := by
    rw [InformationTheory.mutualInfo_def, InformationTheory.mutualInfo_def, hν_fst, hν_snd]
    have hprod : μ.prod μ = (κ ∥ₖ Kernel.id) ∘ₘ (ρ.fst.prod ρ.snd) := by
      calc μ.prod μ = (κ ∘ₘ ρ.fst).prod ρ.snd := by rw [hκ_fst, hρ_snd]
        _ = (κ ∥ₖ Kernel.id) ∘ₘ (ρ.fst.prod ρ.snd) := Measure.prod_comp_left
    rw [hprod]
    exact InformationTheory.klDiv_comp_right_le ρ (ρ.fst.prod ρ.snd) (κ ∥ₖ Kernel.id)
  let Θ : Measure (T × (T × T)) := ρ.fst ⊗ₘ (κ ×ₖ κ)
  have hΘ_snd : Θ.map Prod.snd = ν := by
    rw [← Measure.snd, Measure.snd_compProd, hν_eq]
  have hΘ_p1 : Θ.map (Prod.map id Prod.fst) = ρ := by
    rw [← Measure.compProd_map measurable_fst, ← Kernel.fst_eq, Kernel.fst_prod, hdis]
  have hΘ_p2 : Θ.map (Prod.map id Prod.snd) = ρ := by
    rw [← Measure.compProd_map measurable_snd, ← Kernel.snd_eq, Kernel.snd_prod, hdis]
  let f : T × T → ℝ := fun p ↦ dist p.1 p.2 ^ 2
  have hf_meas : Measurable f := hdist.pow_const 2
  have hint1 : Integrable (fun w : T × (T × T) ↦ f (w.1, w.2.1)) Θ :=
    (integrable_map_measure hf_meas.aestronglyMeasurable
      (measurable_id.prodMap measurable_fst).aemeasurable).mp (hΘ_p1.symm ▸ hint)
  have hint2 : Integrable (fun w : T × (T × T) ↦ f (w.1, w.2.2)) Θ :=
    (integrable_map_measure hf_meas.aestronglyMeasurable
      (measurable_id.prodMap measurable_snd).aemeasurable).mp (hΘ_p2.symm ▸ hint)
  have hdom : Integrable (fun w : T × (T × T) ↦ 2 * f (w.1, w.2.1) + 2 * f (w.1, w.2.2)) Θ :=
    (hint1.const_mul 2).add (hint2.const_mul 2)
  have hint_Θ : Integrable (fun w : T × (T × T) ↦ f w.2) Θ :=
    hdom.mono' (hf_meas.comp measurable_snd).aestronglyMeasurable (ae_of_all _ fun w ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact dist_sq_triangle_two w.1 w.2.1 w.2.2)
  have hint_ν : Integrable f ν := by
    rw [← hΘ_snd]
    exact (integrable_map_measure hf_meas.aestronglyMeasurable
      measurable_snd.aemeasurable).mpr hint_Θ
  have hν_dist : ∫ p : T × T, dist p.1 p.2 ^ 2 ∂ν ≤ σ ^ 2 := by
    calc ∫ p : T × T, f p ∂ν
        = ∫ w : T × (T × T), f w.2 ∂Θ := by
          rw [← hΘ_snd,
            integral_map measurable_snd.aemeasurable hf_meas.aestronglyMeasurable]
      _ ≤ ∫ w : T × (T × T), (2 * f (w.1, w.2.1) + 2 * f (w.1, w.2.2)) ∂Θ :=
          integral_mono hint_Θ hdom fun w ↦ dist_sq_triangle_two w.1 w.2.1 w.2.2
      _ = 2 * (∫ p : T × T, f p ∂ρ) + 2 * (∫ p : T × T, f p ∂ρ) := by
          rw [integral_add (hint1.const_mul 2) (hint2.const_mul 2),
            integral_const_mul, integral_const_mul]
          have hI1 : ∫ w : T × (T × T), f (w.1, w.2.1) ∂Θ = ∫ p : T × T, f p ∂ρ := by
            rw [← hΘ_p1, integral_map (measurable_id.prodMap measurable_fst).aemeasurable
              hf_meas.aestronglyMeasurable]
            rfl
          have hI2 : ∫ w : T × (T × T), f (w.1, w.2.2) ∂Θ = ∫ p : T × T, f p ∂ρ := by
            rw [← hΘ_p2, integral_map (measurable_id.prodMap measurable_snd).aemeasurable
              hf_meas.aestronglyMeasurable]
            rfl
          rw [hI1, hI2]
      _ ≤ 2 * (σ / 2) ^ 2 + 2 * (σ / 2) ^ 2 := by linarith
      _ = σ ^ 2 := by ring
  exact (ennrealSelfRateDistortion_le_of_mem ⟨hν_coupl, hint_ν, hν_dist⟩).trans hν_mi

/-- **Second inequality of Observation `\eqref{e21}` (extended-real form)**:
on any standard Borel space with measurable distance,
`ennrealSelfRateDistortion μ σ ≤ ennrealRadiusRateDistortion μ (σ / 2)`. -/
theorem ennrealSelfRateDistortion_le_ennrealRadiusRateDistortion_half
    [StandardBorelSpace T] (hdist : Measurable (fun p : T × T ↦ dist p.1 p.2))
    (μ : Measure T) [IsProbabilityMeasure μ] (σ : ℝ) :
    ennrealSelfRateDistortion μ σ ≤ ennrealRadiusRateDistortion μ (σ / 2) :=
  le_iInf₂ fun _ hρ ↦ ennrealSelfRateDistortion_le_of_mem_distCouplings hdist hρ

/-- **Second inequality of Observation `\eqref{e21}` (real-valued form)**:
on any standard Borel space with measurable distance,
`selfRateDistortion μ σ ≤ radiusRateDistortion μ (σ / 2)` when
`ennrealRadiusRateDistortion μ (σ / 2) ≠ ⊤`. -/
theorem selfRateDistortion_le_radiusRateDistortion_half
    [StandardBorelSpace T] (hdist : Measurable (fun p : T × T ↦ dist p.1 p.2))
    (μ : Measure T) [IsProbabilityMeasure μ] (σ : ℝ)
    (hfin : ennrealRadiusRateDistortion μ (σ / 2) ≠ ⊤) :
    selfRateDistortion μ σ ≤ radiusRateDistortion μ (σ / 2) :=
  ENNReal.toReal_mono hfin (ennrealSelfRateDistortion_le_ennrealRadiusRateDistortion_half hdist μ σ)

end RateDistortion

section NormedRateDistortion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

omit [NormedSpace ℝ E] [MeasurableSpace E] in
private lemma dist_sq_le_two_mul_norm_sq_add (x y : E) :
    dist x y ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  have h1 : dist x y ≤ ‖x‖ + ‖y‖ := dist_eq_norm x y ▸ norm_sub_le x y
  have h2 : dist x y ^ 2 ≤ (‖x‖ + ‖y‖) ^ 2 := pow_le_pow_left₀ dist_nonneg h1 2
  have h3 : (‖x‖ + ‖y‖) ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
    linarith [sq_nonneg (‖x‖ - ‖y‖)]
  exact h2.trans h3

omit [NormedSpace ℝ E] in
/-- Under any coupling `ρ` of two measures `μ₁, μ₂` with finite second moments on a second-countable
Borel normed group, `(x, y) ↦ dist x y ^ 2` is `ρ`-integrable. -/
theorem integrable_dist_sq_of_isCoupling [BorelSpace E] [SecondCountableTopology E]
    {μ₁ μ₂ : Measure E} {ρ : Measure (E × E)} (hρ : TauCeti.IsCoupling ρ μ₁ μ₂)
    (h₁ : Integrable (fun x : E ↦ ‖x‖ ^ 2) μ₁) (h₂ : Integrable (fun y : E ↦ ‖y‖ ^ 2) μ₂) :
    Integrable (fun p : E × E ↦ dist p.1 p.2 ^ 2) ρ := by
  refine (((hρ.integrable_comp_fst h₁).const_mul 2).add
    ((hρ.integrable_comp_snd h₂).const_mul 2)).mono'
    ((continuous_fst.dist continuous_snd).pow 2).aestronglyMeasurable
    (ae_of_all _ fun p ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact dist_sq_le_two_mul_norm_sq_add p.1 p.2

omit [NormedSpace ℝ E] in
/-- When `μ` is a probability measure with finite second moment `M₂ = ∫ z, ‖z‖ ^ 2 ∂μ` and
`2 * √M₂ ≤ σ`, the independent coupling `μ.prod μ` belongs to `selfCouplingsWithin μ σ`, so
`ennrealSelfRateDistortion μ σ = 0`. -/
theorem ennrealSelfRateDistortion_eq_zero_of_ge [BorelSpace E] [SecondCountableTopology E]
    {μ : Measure E} [IsProbabilityMeasure μ] (hμ : Integrable (fun z : E ↦ ‖z‖ ^ 2) μ)
    {σ : ℝ} (hσ : 2 * Real.sqrt (∫ z : E, ‖z‖ ^ 2 ∂μ) ≤ σ) :
    ennrealSelfRateDistortion μ σ = 0 := by
  have hcoupl := TauCeti.isCoupling_prod μ μ
  have hint := integrable_dist_sq_of_isCoupling hcoupl hμ hμ
  have hfst := hcoupl.integrable_comp_fst hμ
  have hsnd := hcoupl.integrable_comp_snd hμ
  have hM_nonneg : 0 ≤ ∫ z : E, ‖z‖ ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hmem : μ.prod μ ∈ selfCouplingsWithin μ σ := by
    refine ⟨hcoupl, hint, ?_⟩
    calc ∫ p : E × E, dist p.1 p.2 ^ 2 ∂(μ.prod μ)
        ≤ ∫ p : E × E, (2 * ‖p.1‖ ^ 2 + 2 * ‖p.2‖ ^ 2) ∂(μ.prod μ) :=
          integral_mono hint ((hfst.const_mul 2).add (hsnd.const_mul 2))
            fun p ↦ dist_sq_le_two_mul_norm_sq_add p.1 p.2
      _ = 4 * ∫ z : E, ‖z‖ ^ 2 ∂μ := by
          rw [integral_add (hfst.const_mul 2) (hsnd.const_mul 2), integral_const_mul,
            integral_const_mul, hcoupl.integral_comp_fst hμ.aestronglyMeasurable,
            hcoupl.integral_comp_snd hμ.aestronglyMeasurable]
          ring
      _ = (2 * Real.sqrt (∫ z : E, ‖z‖ ^ 2 ∂μ)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hM_nonneg]; ring
      _ ≤ σ ^ 2 := pow_le_pow_left₀ (by positivity) hσ 2
  refine le_antisymm ((ennrealSelfRateDistortion_le_of_mem hmem).trans ?_) bot_le
  simp [InformationTheory.mutualInfo_prod]

omit [NormedSpace ℝ E] in
/-- When `2 * √(∫ z, ‖z‖ ^ 2 ∂μ) ≤ σ`, `selfRateDistortion μ σ = 0`. -/
theorem selfRateDistortion_eq_zero_of_ge [BorelSpace E] [SecondCountableTopology E]
    {μ : Measure E} [IsProbabilityMeasure μ] (hμ : Integrable (fun z : E ↦ ‖z‖ ^ 2) μ)
    {σ : ℝ} (hσ : 2 * Real.sqrt (∫ z : E, ‖z‖ ^ 2 ∂μ) ≤ σ) :
    selfRateDistortion μ σ = 0 := by
  rw [selfRateDistortion_def, ennrealSelfRateDistortion_eq_zero_of_ge hμ hσ, ENNReal.toReal_zero]

omit [NormedSpace ℝ E] in
private lemma exists_tail_norm_sq_lt [OpensMeasurableSpace E] {μ : Measure E}
    (hμ : Integrable (fun z : E ↦ ‖z‖ ^ 2) μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℕ, ∫ z : E, (Metric.closedBall (0 : E) (R : ℝ))ᶜ.indicator (fun x ↦ ‖x‖ ^ 2) z ∂μ <
      ε := by
  let f : ℕ → E → ℝ := fun n z ↦
    (Metric.closedBall (0 : E) (n : ℝ))ᶜ.indicator (fun x ↦ ‖x‖ ^ 2) z
  have hf_meas : ∀ n : ℕ, AEStronglyMeasurable (f n) μ := fun n ↦
    hμ.aestronglyMeasurable.indicator measurableSet_closedBall.compl
  have hf_bound : ∀ n : ℕ, ∀ᵐ z ∂μ, ‖f n z‖ ≤ ‖z‖ ^ 2 := fun n ↦ ae_of_all μ fun z ↦ by
    dsimp only [f]
    by_cases hz : z ∈ (Metric.closedBall (0 : E) (n : ℝ))ᶜ
    · rw [Set.indicator_of_mem hz, Real.norm_of_nonneg (sq_nonneg _)]
    · rw [Set.indicator_of_notMem hz, norm_zero]; exact sq_nonneg _
  have hf_lim : ∀ᵐ z ∂μ, Tendsto (fun n : ℕ ↦ f n z) atTop (nhds 0) := ae_of_all μ fun z ↦ by
    refine tendsto_atTop_of_eventually_const (i₀ := Nat.ceil ‖z‖) fun n hn ↦ ?_
    have hzB : z ∈ Metric.closedBall (0 : E) (n : ℝ) := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (Nat.le_ceil ‖z‖).trans (Nat.cast_le.mpr hn)
    exact Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hzB) _
  have htend := tendsto_integral_of_dominated_convergence (fun z ↦ ‖z‖ ^ 2) hf_meas hμ hf_bound
    hf_lim
  rw [integral_zero] at htend
  exact ((tendsto_order.mp htend).2 ε hε).exists

private lemma klFun_le_of_le {M : ℝ} (hM : 0 ≤ M) {t : ℝ} (ht0 : 0 ≤ t) (htM : t ≤ M) :
    InformationTheory.klFun t ≤ M * Real.log (max M 1) + 1 := by
  rw [InformationTheory.klFun]
  have hlog1 : 0 ≤ Real.log (max M 1) := Real.log_nonneg (le_max_right M 1)
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · simp only [zero_mul, zero_add, sub_zero]
    linarith [mul_nonneg hM hlog1]
  · rcases le_or_gt t 1 with ht1 | ht1
    · have hmul_nonpos : t * Real.log t ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos ht0 (Real.log_nonpos ht0 ht1)
      linarith [mul_nonneg hM hlog1]
    · have hlog_le : Real.log t ≤ Real.log (max M 1) :=
        Real.log_le_log ht_pos (htM.trans (le_max_left M 1))
      have hmul_le : t * Real.log t ≤ M * Real.log (max M 1) :=
        mul_le_mul htM hlog_le (Real.log_nonneg ht1.le) hM
      linarith

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private lemma mutualInfo_map_fin_index_lt_top
    {μ : Measure E} [IsProbabilityMeasure μ] {K : ℕ} {idx : E → Fin (K + 1)}
    (hidx : Measurable idx) :
    InformationTheory.mutualInfo (μ.map fun z : E ↦ (idx z, z)) < ⊤ := by
  let ρ : Measure (Fin (K + 1) × E) := μ.map fun z ↦ (idx z, z)
  have hpair : Measurable (fun z : E ↦ (idx z, z)) := hidx.prodMk measurable_id
  have : IsProbabilityMeasure ρ :=
    ⟨by rw [Measure.map_apply hpair MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hρ_snd : ρ.snd = μ := by
    rw [Measure.snd, Measure.map_map measurable_snd hpair]
    exact Measure.map_id
  let ν₀ : Measure (Fin (K + 1)) :=
    MeasureTheory.uniformProbMeasure (id : Fin (K + 1) → Fin (K + 1))
  have : IsProbabilityMeasure ν₀ := MeasureTheory.isProbabilityMeasure_uniformProbMeasure id
  have hν₀_sing : ∀ i : Fin (K + 1), ν₀ {i} = ((K + 1 : ℕ) : ℝ≥0∞)⁻¹ := fun i ↦ by
    dsimp only [ν₀]
    rw [MeasureTheory.uniformProbMeasure_def,
      MeasureTheory.finiteProbMeasure_apply_of_measurableSingletonClass]
    rw [Finset.sum_eq_single i
      (fun x _ hxi ↦ by simp [Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hxi)])
      (fun hi ↦ False.elim (hi (Finset.mem_univ i)))]
    simp only [id_eq, Set.mem_singleton_iff, Set.indicator_of_mem, Pi.one_apply, mul_one,
      Fintype.card_fin]
    rw [ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr (Nat.succ_pos K)), ENNReal.ofReal_natCast]
  let cNN : ℝ≥0 := (K + 1 : ℕ)
  have hc_enn : (cNN : ℝ≥0∞) = ((K + 1 : ℕ) : ℝ≥0∞) := by simp [cNN]
  have hle_smul : ρ ≤ cNN • (ν₀.prod μ) := by
    refine Measure.le_iff.mpr fun s hs ↦ ?_
    have hprod_s : (ν₀.prod μ) s =
        ∑ i : Fin (K + 1), ((K + 1 : ℕ) : ℝ≥0∞)⁻¹ * μ (Prod.mk i ⁻¹' s) := by
      rw [Measure.prod_apply hs, lintegral_fintype]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hν₀_sing i, mul_comm]
    have hsmul_s : (cNN • (ν₀.prod μ)) s =
        ∑ i : Fin (K + 1), μ (Prod.mk i ⁻¹' s) := by
      rw [smul_apply, ENNReal.smul_def, smul_eq_mul, hc_enn, hprod_s, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← mul_assoc, ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero K))
        (ENNReal.natCast_ne_top (K + 1)), one_mul]
    have hsub : (fun z : E ↦ (idx z, z)) ⁻¹' s ⊆ ⋃ i ∈ Finset.univ, Prod.mk i ⁻¹' s :=
      fun z hz ↦ Set.mem_biUnion (Finset.mem_univ (idx z)) hz
    rw [Measure.map_apply hpair hs, hsmul_s]
    exact (measure_mono hsub).trans (measure_biUnion_finset_le Finset.univ _)
  obtain ⟨hac, hrn_le⟩ := MeasureTheory.rnDeriv_le_const_of_le_smul hle_smul
  let B : ℝ := ((K + 1 : ℕ) : ℝ) * Real.log (max ((K + 1 : ℕ) : ℝ) 1) + 1
  have hkl_ae : ∀ᵐ p ∂(ν₀.prod μ),
      ENNReal.ofReal (InformationTheory.klFun (ρ.rnDeriv (ν₀.prod μ) p).toReal) ≤
        ENNReal.ofReal B := by
    filter_upwards [hrn_le] with p hp
    refine ENNReal.ofReal_le_ofReal (klFun_le_of_le (Nat.cast_nonneg (K + 1))
      ENNReal.toReal_nonneg ?_)
    rw [hc_enn] at hp
    have h1 := ENNReal.toReal_mono (ENNReal.natCast_ne_top (K + 1)) hp
    rwa [ENNReal.toReal_natCast] at h1
  calc InformationTheory.mutualInfo ρ
      ≤ InformationTheory.klDiv ρ (ν₀.prod ρ.snd) := by
        rw [InformationTheory.klDiv_prod_snd_eq_mutualInfo_add ρ ν₀]; exact le_self_add
    _ = InformationTheory.klDiv ρ (ν₀.prod μ) := by rw [hρ_snd]
    _ = ∫⁻ p, ENNReal.ofReal (InformationTheory.klFun (ρ.rnDeriv (ν₀.prod μ) p).toReal)
          ∂(ν₀.prod μ) := InformationTheory.klDiv_eq_lintegral_klFun_of_ac hac
    _ ≤ ∫⁻ _p, ENNReal.ofReal B ∂(ν₀.prod μ) := lintegral_mono_ae hkl_ae
    _ = ENNReal.ofReal B := by simp
    _ < ⊤ := ENNReal.ofReal_lt_top

/-- **Finiteness of `ennrealSelfRateDistortion` on `(0, ∞)`**: for any probability measure `μ` with
finite second moment on a finite-dimensional real normed space `E` and any `σ > 0`,
`ennrealSelfRateDistortion μ σ ≠ ⊤`. -/
theorem ennrealSelfRateDistortion_ne_top_of_pos [FiniteDimensional ℝ E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] (hμ : Integrable (fun z : E ↦ ‖z‖ ^ 2) μ)
    {σ : ℝ} (hσ : 0 < σ) :
    ennrealSelfRateDistortion μ σ ≠ ⊤ := by
  classical
  let δ : ℝ := σ / (2 * Real.sqrt 2)
  have hδ : 0 < δ := div_pos hσ (by positivity)
  have hδ_sq : δ ^ 2 = (σ / 2) ^ 2 / 2 := by
    dsimp only [δ]
    rw [div_pow, mul_pow, Real.sq_sqrt zero_le_two]
    ring
  obtain ⟨R, hR⟩ := exists_tail_norm_sq_lt hμ (show 0 < (σ / 2) ^ 2 / 2 by positivity)
  let Bset : Set E := Metric.closedBall (0 : E) (R : ℝ)
  obtain ⟨S, _, hS_cov⟩ := (isCompact_closedBall (0 : E) (R : ℝ)).elim_nhds_subcover
    (fun x ↦ Metric.ball x δ) (fun x _ ↦ Metric.ball_mem_nhds x hδ)
  let S' : Finset E := insert (0 : E) S
  have hS'_ne : S'.Nonempty := Finset.insert_nonempty 0 S
  obtain ⟨K, hK⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_pos.mpr hS'_ne).ne'
  let e : Fin (K + 1) ≃ S' := (S'.equivFinOfCardEq hK).symm
  let c : Fin (K + 1) → E := fun i ↦ (e i).1
  let i₀ : Fin (K + 1) := e.symm ⟨0, Finset.mem_insert_self 0 S⟩
  have hci₀ : c i₀ = 0 := by simp [c, i₀]
  let hit (i : Fin (K + 1)) : Set E := Bset ∩ Metric.ball (c i) δ
  have hhit_meas : ∀ i, MeasurableSet (hit i) := fun i ↦
    measurableSet_closedBall.inter measurableSet_ball
  let good (z : E) : Finset (Fin (K + 1)) := Finset.univ.filter fun i ↦ z ∈ hit i
  let idx (z : E) : Fin (K + 1) := if h : (good z).Nonempty then (good z).min' h else i₀
  have hidx_meas : Measurable idx := by
    refine measurable_to_countable' fun j ↦ ?_
    have hpre : idx ⁻¹' {j} =
        (hit j ∩ ⋂ k ∈ Finset.univ.filter (· < j), (hit k)ᶜ) ∪
          (if j = i₀ then ⋂ k ∈ (Finset.univ : Finset (Fin (K + 1))), (hit k)ᶜ else ∅) := by
      ext z
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_inter_iff,
        Set.mem_iInter, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_compl_iff]
      by_cases hgz : (good z).Nonempty
      · have hmin_mem : (good z).min' hgz ∈ good z := Finset.min'_mem (good z) hgz
        have hz_min : z ∈ hit ((good z).min' hgz) := (Finset.mem_filter.mp hmin_mem).2
        have hnot_all : ¬ ∀ k : Fin (K + 1), z ∉ hit k := fun hall ↦
          hall _ hz_min
        have hright_false : z ∉ (if j = i₀ then ⋂ k, ⋂ (_ : k ∈ Finset.univ), (hit k)ᶜ else ∅) := by
          split_ifs
          · simp only [Set.mem_iInter, Finset.mem_univ, Set.mem_compl_iff, forall_const]
            exact hnot_all
          · exact Set.notMem_empty z
        simp only [idx, hgz, ↓reduceDIte]
        constructor
        · rintro rfl
          exact Or.inl ⟨hz_min, fun k hk hzk ↦
            lt_irrefl _ (lt_of_lt_of_le hk (Finset.min'_le (good z) k
              (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hzk⟩)))⟩
        · rintro (⟨hzj, hlt⟩ | hr)
          · refine le_antisymm (Finset.min'_le (good z) j
              (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hzj⟩)) ?_
            by_contra hlt'
            exact hlt _ (not_le.mp hlt') hz_min
          · exact False.elim (hright_false (by simpa using hr))
      · have hall : ∀ k : Fin (K + 1), z ∉ hit k := fun k hzk ↦
          hgz ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hzk⟩⟩
        simp only [idx, hgz, ↓reduceDIte]
        constructor
        · rintro rfl
          exact Or.inr (by simp [hall])
        · rintro (⟨hzj, _⟩ | hr)
          · exact False.elim (hall j hzj)
          · split_ifs at hr with hji₀
            · exact hji₀.symm
            · exact False.elim hr
    rw [hpre]
    refine ((hhit_meas j).inter (Finset.measurableSet_biInter _
      fun k _ ↦ (hhit_meas k).compl)).union ?_
    split_ifs
    · exact Finset.measurableSet_biInter _ fun k _ ↦ (hhit_meas k).compl
    · exact MeasurableSet.empty
  have hc_meas : Measurable (fun z : E ↦ c (idx z)) :=
    (Measurable.of_discrete (f := c)).comp hidx_meas
  have hpoint : ∀ z : E, dist (c (idx z)) z ^ 2 ≤
      (σ / 2) ^ 2 / 2 + Bsetᶜ.indicator (fun x ↦ ‖x‖ ^ 2) z := fun z ↦ by
    by_cases hzB : z ∈ Bset
    · obtain ⟨x, hxS, hzx⟩ := Set.mem_iUnion₂.mp (hS_cov hzB)
      let ix : Fin (K + 1) := e.symm ⟨x, Finset.mem_insert_of_mem hxS⟩
      have hc_ix : c ix = x := by simp [c, ix]
      have hgz : (good z).Nonempty :=
        ⟨ix, Finset.mem_filter.mpr ⟨Finset.mem_univ ix, hzB, by simpa [hc_ix] using hzx⟩⟩
      have hz_min : z ∈ hit (idx z) := by
        simp only [idx, hgz, ↓reduceDIte]
        exact (Finset.mem_filter.mp (Finset.min'_mem (good z) hgz)).2
      have hdist_lt : dist (c (idx z)) z < δ := by
        rw [dist_comm]; exact Metric.mem_ball.mp hz_min.2
      rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hzB), add_zero, ← hδ_sq]
      exact pow_le_pow_left₀ dist_nonneg hdist_lt.le 2
    · have hgz : ¬ (good z).Nonempty := fun ⟨k, hk⟩ ↦ hzB (Finset.mem_filter.mp hk).2.1
      have hidx_eq : idx z = i₀ := by simp [idx, hgz]
      rw [hidx_eq, hci₀, dist_zero_left, Set.indicator_of_mem hzB]
      linarith [sq_nonneg (σ / 2)]
  let ρ : Measure (E × E) := μ.map fun z ↦ (c (idx z), z)
  have hmap_meas : Measurable (fun z : E ↦ (c (idx z), z)) := hc_meas.prodMk measurable_id
  have : IsProbabilityMeasure ρ :=
    ⟨by rw [Measure.map_apply hmap_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hρ_snd : ρ.snd = μ := by
    rw [Measure.snd, Measure.map_map measurable_snd hmap_meas]
    exact Measure.map_id
  have hf_meas : Measurable (fun p : E × E ↦ dist p.1 p.2 ^ 2) :=
    ((continuous_fst.dist continuous_snd).pow 2).measurable
  have hdom : Integrable (fun z : E ↦ (σ / 2) ^ 2 / 2 + Bsetᶜ.indicator (fun x ↦ ‖x‖ ^ 2) z) μ :=
    (integrable_const _).add (hμ.indicator measurableSet_closedBall.compl)
  have hint_z : Integrable (fun z : E ↦ dist (c (idx z)) z ^ 2) μ :=
    hdom.mono' ((hf_meas.comp hmap_meas).aestronglyMeasurable) (ae_of_all _ fun z ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hpoint z)
  have hint_ρ : Integrable (fun p : E × E ↦ dist p.1 p.2 ^ 2) ρ :=
    (integrable_map_measure hf_meas.aestronglyMeasurable hmap_meas.aemeasurable).mpr hint_z
  have hdist_le : ∫ p : E × E, dist p.1 p.2 ^ 2 ∂ρ ≤ (σ / 2) ^ 2 := by
    rw [integral_map hmap_meas.aemeasurable hf_meas.aestronglyMeasurable]
    calc ∫ z : E, dist (c (idx z)) z ^ 2 ∂μ
        ≤ ∫ z : E, ((σ / 2) ^ 2 / 2 + Bsetᶜ.indicator (fun x ↦ ‖x‖ ^ 2) z) ∂μ :=
          integral_mono hint_z hdom hpoint
      _ = (σ / 2) ^ 2 / 2 + ∫ z : E, Bsetᶜ.indicator (fun x ↦ ‖x‖ ^ 2) z ∂μ := by
          rw [integral_add (integrable_const _) (hμ.indicator measurableSet_closedBall.compl),
            integral_const, probReal_univ, one_smul]
      _ ≤ (σ / 2) ^ 2 := by linarith [hR]
  have hρ_mem : ρ ∈ distCouplings μ ((σ / 2) ^ 2) := ⟨inferInstance, hρ_snd, hint_ρ, hdist_le⟩
  have hpair_idx : Measurable (fun z : E ↦ (idx z, z)) := hidx_meas.prodMk measurable_id
  have hρ_eq : ρ = (μ.map fun z ↦ (idx z, z)).map (Prod.map c id) := by
    symm
    rw [Measure.map_map ((Measurable.of_discrete (f := c)).prodMap measurable_id) hpair_idx]
    rfl
  have _ : IsProbabilityMeasure (μ.map fun z ↦ (idx z, z)) :=
    ⟨by rw [Measure.map_apply hpair_idx MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hmi_lt_top : InformationTheory.mutualInfo ρ < ⊤ := by
    rw [hρ_eq]
    exact (InformationTheory.mutualInfo_map_prodMap_le _ Measurable.of_discrete measurable_id)
      |>.trans_lt (mutualInfo_map_fin_index_lt_top hidx_meas)
  exact ((ennrealSelfRateDistortion_le_of_mem_distCouplings
    (continuous_fst.dist continuous_snd).measurable hρ_mem).trans_lt hmi_lt_top).ne

/-- **Antitonicity of `selfRateDistortion μ` on `(0, ∞)`** for any probability measure `μ` with
finite second moment on a finite-dimensional real normed space `E`. -/
theorem selfRateDistortion_antitoneOn_Ioi [FiniteDimensional ℝ E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] (hμ : Integrable (fun z : E ↦ ‖z‖ ^ 2) μ) :
    AntitoneOn (selfRateDistortion μ) (Set.Ioi (0 : ℝ)) :=
  fun _ hσ₁ _ _ hσ ↦ selfRateDistortion_antitoneOn (le_of_lt hσ₁) hσ
    (ennrealSelfRateDistortion_ne_top_of_pos hμ hσ₁)

end NormedRateDistortion

end Papers.arxiv_2604_14061

end
