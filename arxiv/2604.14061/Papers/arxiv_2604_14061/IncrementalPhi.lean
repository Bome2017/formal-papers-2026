module

public import PaperLib.MeasureTheory.OptimalTransport.DiscreteCoupling
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Papers.arxiv_2604_14061.RateDistortion

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.InformationTheory.KullbackLeibler.Pinsker

/-!
# Incremental Rate-Distortion Functionals and Symmetric Two-Point Carriers

This module defines the incremental rate-distortion functionals appearing in Theorem 2
(`\label{thm2}`, lines 318–327) and its proof (Section IV-B, lines 633–667) of Jingbo Liu,
*Two-Sided Bounds for Entropic Optimal Transport via a Rate-Distortion Integral*
(`arXiv:2604.14061v1`, `CC0 1.0`), together with the Euclidean $\ell^2$-product measure carrier
`l2ProdMeasure` and two-sided rate-distortion estimates for symmetric two-point distributions
`symmTwoPointMeasure v`:

* `literalIncrementalPhi` ($\phi_{\mathrm{lit}}(\mu, \alpha) = \inf_{\sigma > 0}\{i_\mu(\sigma^2) +
  \sigma^2 / \alpha^2\}$, as printed on line 320) and `incrementalPhi`
  ($\phi(\mu, \alpha) = \inf_{\sigma > 0}\{i_\mu(\sigma) + \sigma^2 / \alpha^2\}$, matching the
  radius-indexed `selfRateDistortion` of Definition 2 and the proof on lines 634–666).
* `l2ProdMeasure μ₁ μ₂`: pushforward of `μ₁.prod μ₂` onto `WithLp 2 (X × Y)`, equipping Cartesian
  products of Euclidean spaces with the $\ell^2$ norm `‖z‖ ^ 2 = ‖z.fst‖ ^ 2 + ‖z.snd‖ ^ 2`.
* `symmTwoPointMeasure v` ($\frac{1}{2}\delta_v + \frac{1}{2}\delta_{-v}$) and sharp upper and
  lower bounds on `selfRateDistortion (symmTwoPointMeasure v)` and
  `literalIncrementalPhi (symmTwoPointMeasure v)`.

## Main declarations

* `Papers.«arxiv-2604.14061».literalIncrementalPhi`,
  `Papers.«arxiv-2604.14061».incrementalPhi`
* `Papers.«arxiv-2604.14061».l2ProdMeasure`
* `Papers.«arxiv-2604.14061».symmTwoPointMeasure`,
  `Papers.«arxiv-2604.14061».selfRateDistortion_symmTwoPointMeasure_eq_zero`,
  `Papers.«arxiv-2604.14061».literalIncrementalPhi_symmTwoPointMeasure_le`,
  `Papers.«arxiv-2604.14061».setIntegral_Ioi_literalIncrementalPhi_symmTwoPointMeasure_le`,
  `Papers.«arxiv-2604.14061».le_selfRateDistortion_symmTwoPointMeasure`,
  `Papers.«arxiv-2604.14061».le_literalIncrementalPhi_symmTwoPointMeasure`

## Source correspondence

* `ISIT2026.tex`:
  - Theorem 2 (`\label{thm2}`, line 320) and Section IV-B (lines 633–667):
    `literalIncrementalPhi`, `incrementalPhi`.
  - Tensorization product carrier (lines 332–337): `l2ProdMeasure`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2604_14061

/-! ### 1. Literal and Radius-Indexed Incremental Functionals and $\ell^2$-Product Measures -/

section IncrementalFunctionals

variable {T : Type*} [PseudoMetricSpace T] [MeasurableSpace T]

/-- The literal incremental functional printed in Theorem 2 (line 320):
`\phi_{\mathrm{lit}}(\mu, \alpha) = \inf_{\sigma > 0} \{i_\mu(\sigma^2) + \sigma^2 / \alpha^2\}`. -/
def literalIncrementalPhi (μ : Measure T) (α : ℝ) : ℝ :=
  ⨅ σ : Set.Ioi (0 : ℝ), (selfRateDistortion μ ((σ : ℝ) ^ 2) + (σ : ℝ) ^ 2 / α ^ 2)

/-- Definitional unfolding of `literalIncrementalPhi`. -/
theorem literalIncrementalPhi_def (μ : Measure T) (α : ℝ) :
    literalIncrementalPhi μ α =
      ⨅ σ : Set.Ioi (0 : ℝ), (selfRateDistortion μ ((σ : ℝ) ^ 2) + (σ : ℝ) ^ 2 / α ^ 2) := by
  rfl

private instance instNonemptyIoiZero : Nonempty (Set.Ioi (0 : ℝ)) :=
  ⟨⟨1, zero_lt_one⟩⟩

private lemma bddBelow_range_literalIncrementalPhi (μ : Measure T) (α : ℝ) :
    BddBelow (Set.range fun σ : Set.Ioi (0 : ℝ) ↦
      selfRateDistortion μ ((σ : ℝ) ^ 2) + (σ : ℝ) ^ 2 / α ^ 2) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨σ, rfl⟩
  exact add_nonneg (selfRateDistortion_nonneg μ _) (div_nonneg (sq_nonneg _) (sq_nonneg _))

/-- Nonnegativity of `literalIncrementalPhi μ α`. -/
theorem literalIncrementalPhi_nonneg (μ : Measure T) (α : ℝ) :
    0 ≤ literalIncrementalPhi μ α :=
  le_ciInf fun _ ↦
    add_nonneg (selfRateDistortion_nonneg μ _) (div_nonneg (sq_nonneg _) (sq_nonneg _))

/-- Any `σ > 0` yields an upper bound on `literalIncrementalPhi μ α`. -/
theorem literalIncrementalPhi_le_of_pos (μ : Measure T) (α : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    literalIncrementalPhi μ α ≤ selfRateDistortion μ (σ ^ 2) + σ ^ 2 / α ^ 2 :=
  ciInf_le (bddBelow_range_literalIncrementalPhi μ α) ⟨σ, hσ⟩

/-- Greatest-lower-bound criterion for `literalIncrementalPhi μ α`. -/
theorem le_literalIncrementalPhi {μ : Measure T} {α c : ℝ}
    (h : ∀ σ : ℝ, 0 < σ → c ≤ selfRateDistortion μ (σ ^ 2) + σ ^ 2 / α ^ 2) :
    c ≤ literalIncrementalPhi μ α :=
  le_ciInf fun σ ↦ h σ.1 σ.2

/-- Antitonicity of `literalIncrementalPhi μ` on `Set.Ioi 0` (line 320). -/
theorem literalIncrementalPhi_antitoneOn (μ : Measure T) :
    AntitoneOn (literalIncrementalPhi μ) (Set.Ioi (0 : ℝ)) := by
  intro α₁ hα₁ α₂ _ hα
  have hα₁_pos : 0 < α₁ := hα₁
  refine le_literalIncrementalPhi fun σ hσ ↦ (literalIncrementalPhi_le_of_pos μ α₂ hσ).trans ?_
  gcongr

/-- The radius-indexed incremental functional matching Theorem 1 (eq. (296)) and the proof of
Theorem 2 (lines 634–666):
`\phi(\mu, \alpha) = \inf_{\sigma > 0} \{i_\mu(\sigma) + \sigma^2 / \alpha^2\}`. -/
def incrementalPhi (μ : Measure T) (α : ℝ) : ℝ :=
  ⨅ σ : Set.Ioi (0 : ℝ), (selfRateDistortion μ (σ : ℝ) + (σ : ℝ) ^ 2 / α ^ 2)

/-- Definitional unfolding of `incrementalPhi`. -/
theorem incrementalPhi_def (μ : Measure T) (α : ℝ) :
    incrementalPhi μ α =
      ⨅ σ : Set.Ioi (0 : ℝ), (selfRateDistortion μ (σ : ℝ) + (σ : ℝ) ^ 2 / α ^ 2) := by
  rfl

private lemma bddBelow_range_incrementalPhi (μ : Measure T) (α : ℝ) :
    BddBelow (Set.range fun σ : Set.Ioi (0 : ℝ) ↦
      selfRateDistortion μ (σ : ℝ) + (σ : ℝ) ^ 2 / α ^ 2) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨σ, rfl⟩
  exact add_nonneg (selfRateDistortion_nonneg μ _) (div_nonneg (sq_nonneg _) (sq_nonneg _))

/-- Nonnegativity of `incrementalPhi μ α`. -/
theorem incrementalPhi_nonneg (μ : Measure T) (α : ℝ) :
    0 ≤ incrementalPhi μ α :=
  le_ciInf fun _ ↦
    add_nonneg (selfRateDistortion_nonneg μ _) (div_nonneg (sq_nonneg _) (sq_nonneg _))

/-- Any `σ > 0` yields an upper bound on `incrementalPhi μ α`. -/
theorem incrementalPhi_le_of_pos (μ : Measure T) (α : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    incrementalPhi μ α ≤ selfRateDistortion μ σ + σ ^ 2 / α ^ 2 :=
  ciInf_le (bddBelow_range_incrementalPhi μ α) ⟨σ, hσ⟩

/-- Greatest-lower-bound criterion for `incrementalPhi μ α`. -/
theorem le_incrementalPhi {μ : Measure T} {α c : ℝ}
    (h : ∀ σ : ℝ, 0 < σ → c ≤ selfRateDistortion μ σ + σ ^ 2 / α ^ 2) :
    c ≤ incrementalPhi μ α :=
  le_ciInf fun σ ↦ h σ.1 σ.2

/-- Antitonicity of `incrementalPhi μ` on `Set.Ioi 0`. -/
theorem incrementalPhi_antitoneOn (μ : Measure T) :
    AntitoneOn (incrementalPhi μ) (Set.Ioi (0 : ℝ)) := by
  intro α₁ hα₁ α₂ _ hα
  have hα₁_pos : 0 < α₁ := hα₁
  refine le_incrementalPhi fun σ hσ ↦ (incrementalPhi_le_of_pos μ α₂ hσ).trans ?_
  gcongr

end IncrementalFunctionals

section L2ProdMeasure

/-- The product probability measure `μ₁ × μ₂` pushed forward to the Euclidean $\ell^2$-product
`WithLp 2 (X × Y)` via `WithLp.toLp 2`, equipping Cartesian products of Euclidean spaces with the
$\ell^2$ norm `‖z‖ ^ 2 = ‖z.fst‖ ^ 2 + ‖z.snd‖ ^ 2`. -/
def l2ProdMeasure {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ₁ : Measure X) (μ₂ : Measure Y) : Measure (WithLp 2 (X × Y)) :=
  (μ₁.prod μ₂).map (WithLp.toLp 2)

/-- Definitional unfolding of `l2ProdMeasure`. -/
theorem l2ProdMeasure_def {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ₁ : Measure X) (μ₂ : Measure Y) :
    l2ProdMeasure μ₁ μ₂ = (μ₁.prod μ₂).map (WithLp.toLp 2) := by
  rfl

/-- `l2ProdMeasure μ₁ μ₂` is a probability measure whenever `μ₁` and `μ₂` are. -/
instance instIsProbabilityMeasureL2ProdMeasure {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] (μ₁ : Measure X) (μ₂ : Measure Y) [IsProbabilityMeasure μ₁]
    [IsProbabilityMeasure μ₂] : IsProbabilityMeasure (l2ProdMeasure μ₁ μ₂) :=
  ⟨by rw [l2ProdMeasure_def, Measure.map_apply (WithLp.measurable_toLp 2 (X × Y))
    MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

/-- Pushforward of `l2ProdMeasure μ₁ μ₂` along `WithLp.ofLp` recovers `μ₁.prod μ₂`. -/
@[simp, grind =]
theorem map_ofLp_l2ProdMeasure {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ₁ : Measure X) (μ₂ : Measure Y) :
    (l2ProdMeasure μ₁ μ₂).map WithLp.ofLp = μ₁.prod μ₂ := by
  rw [l2ProdMeasure_def,
    Measure.map_map (WithLp.measurable_ofLp 2 (X × Y)) (WithLp.measurable_toLp 2 (X × Y))]
  exact Measure.map_id

/-- Squared norm integrability for `l2ProdMeasure μ₁ μ₂` on `WithLp 2 (E₁ × E₂)`. -/
theorem integrable_norm_sq_l2ProdMeasure {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [MeasurableSpace E₁] [BorelSpace E₁]
    [NormedAddCommGroup E₂] [MeasurableSpace E₂] [BorelSpace E₂] [SecondCountableTopology E₂]
    {μ₁ : Measure E₁} {μ₂ : Measure E₂} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (h₁ : Integrable (fun x : E₁ ↦ ‖x‖ ^ 2) μ₁) (h₂ : Integrable (fun y : E₂ ↦ ‖y‖ ^ 2) μ₂) :
    Integrable (fun z : WithLp 2 (E₁ × E₂) ↦ ‖z‖ ^ 2) (l2ProdMeasure μ₁ μ₂) := by
  rw [l2ProdMeasure_def, integrable_map_measure
    (continuous_norm.measurable.pow_const 2).aestronglyMeasurable
    (WithLp.measurable_toLp 2 (E₁ × E₂)).aemeasurable]
  have hcoupl := TauCeti.isCoupling_prod μ₁ μ₂
  have heq : ((fun z : WithLp 2 (E₁ × E₂) ↦ ‖z‖ ^ 2) ∘ WithLp.toLp 2) =
      fun p : E₁ × E₂ ↦ ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 := by
    funext p
    exact WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 p)
  rw [heq]
  exact (hcoupl.integrable_comp_fst h₁).add (hcoupl.integrable_comp_snd h₂)

/-- Second moment additivity for `l2ProdMeasure μ₁ μ₂` on `WithLp 2 (E₁ × E₂)`. -/
theorem integral_norm_sq_l2ProdMeasure {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [MeasurableSpace E₁] [BorelSpace E₁]
    [NormedAddCommGroup E₂] [MeasurableSpace E₂] [BorelSpace E₂] [SecondCountableTopology E₂]
    {μ₁ : Measure E₁} {μ₂ : Measure E₂} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (h₁ : Integrable (fun x : E₁ ↦ ‖x‖ ^ 2) μ₁) (h₂ : Integrable (fun y : E₂ ↦ ‖y‖ ^ 2) μ₂) :
    ∫ z : WithLp 2 (E₁ × E₂), ‖z‖ ^ 2 ∂l2ProdMeasure μ₁ μ₂ =
      (∫ x : E₁, ‖x‖ ^ 2 ∂μ₁) + ∫ y : E₂, ‖y‖ ^ 2 ∂μ₂ := by
  rw [l2ProdMeasure_def, integral_map (WithLp.measurable_toLp 2 (E₁ × E₂)).aemeasurable
    (continuous_norm.measurable.pow_const 2).aestronglyMeasurable]
  have hcoupl := TauCeti.isCoupling_prod μ₁ μ₂
  have heq : (fun p : E₁ × E₂ ↦ ‖WithLp.toLp 2 p‖ ^ 2) =
      fun p : E₁ × E₂ ↦ ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 :=
    funext fun p ↦ WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 p)
  rw [heq, integral_add (hcoupl.integrable_comp_fst h₁) (hcoupl.integrable_comp_snd h₂),
    hcoupl.integral_comp_fst h₁.aestronglyMeasurable,
    hcoupl.integral_comp_snd h₂.aestronglyMeasurable]

end L2ProdMeasure

/-! ### 2. Symmetric Two-Point Probability Distribution Carrier and Rate-Distortion Bounds -/

section SymmTwoPointMeasure

/-- The uniform probability measure on `Bool`. -/
def uniformBoolMeasure : Measure Bool :=
  MeasureTheory.uniformProbMeasure (id : Bool → Bool)

/-- Definitional unfolding of `uniformBoolMeasure`. -/
theorem uniformBoolMeasure_def :
    uniformBoolMeasure = MeasureTheory.uniformProbMeasure (id : Bool → Bool) := by
  rfl

/-- `uniformBoolMeasure` is a probability measure. -/
instance instIsProbabilityMeasureUniformBoolMeasure :
    IsProbabilityMeasure uniformBoolMeasure :=
  MeasureTheory.isProbabilityMeasure_uniformProbMeasure id

/-- Singleton mass `1 / 2` under `uniformBoolMeasure`. -/
theorem uniformBoolMeasure_singleton (b : Bool) :
    uniformBoolMeasure {b} = ENNReal.ofReal (1 / 2) := by
  rw [uniformBoolMeasure_def, MeasureTheory.uniformProbMeasure_def,
    MeasureTheory.finiteProbMeasure_apply_of_measurableSingletonClass,
    Fintype.card_bool, Fintype.sum_bool]
  cases b <;> simp [one_div]

/-- KL divergence between `uniformBoolMeasure.diagonalCoupling` and the independent product
`uniformBoolMeasure.prod uniformBoolMeasure` equals `log 2`. -/
theorem klDiv_diagonalCoupling_uniformBool :
    InformationTheory.klDiv
      uniformBoolMeasure.diagonalCoupling
      (uniformBoolMeasure.prod uniformBoolMeasure) =
      ENNReal.ofReal (Real.log 2) := by
  have : IsProbabilityMeasure uniformBoolMeasure.diagonalCoupling :=
    uniformBoolMeasure.isCoupling_diagonalCoupling.isProbabilityMeasure
  have hprod_single : ∀ q : Bool × Bool,
      (uniformBoolMeasure.prod uniformBoolMeasure) {q} = ENNReal.ofReal (1 / 4) := fun q ↦ by
    rw [← Prod.eta q, ← Set.singleton_prod_singleton, Measure.prod_prod,
      uniformBoolMeasure_singleton, uniformBoolMeasure_singleton,
      ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  have hprod_ne : ∀ q : Bool × Bool,
      (uniformBoolMeasure.prod uniformBoolMeasure) {q} ≠ 0 := fun q ↦ by
    rw [hprod_single q]
    exact (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
  have hprod_real : ∀ q : Bool × Bool,
      (uniformBoolMeasure.prod uniformBoolMeasure).real {q} = 1 / 4 := fun q ↦ by
    rw [measureReal_def, hprod_single q, ENNReal.toReal_ofReal (by norm_num)]
  have hdiag_real : ∀ q : Bool × Bool,
      uniformBoolMeasure.diagonalCoupling.real {q} = if q.1 = q.2 then 1 / 2 else 0 := fun q ↦ by
    have hmap : uniformBoolMeasure.map (fun b : Bool ↦ (b, b)) =
        uniformBoolMeasure.diagonalCoupling :=
      uniformBoolMeasure.measurePreserving_diagonal.map_eq
    rw [measureReal_def, ← hmap,
      Measure.map_apply (Measurable.of_discrete (f := fun b : Bool ↦ (b, b)))
        (measurableSet_singleton q)]
    rcases q with ⟨b₁, b₂⟩
    cases b₁ <;> cases b₂
    · have : (fun b : Bool ↦ (b, b)) ⁻¹' {(false, false)} = {false} := by ext b; cases b <;> simp
      rw [this, uniformBoolMeasure_singleton false, ENNReal.toReal_ofReal (by norm_num)]; simp
    · have : (fun b : Bool ↦ (b, b)) ⁻¹' {(false, true)} = ∅ := by ext b; cases b <;> simp
      simp [this]
    · have : (fun b : Bool ↦ (b, b)) ⁻¹' {(true, false)} = ∅ := by ext b; cases b <;> simp
      simp [this]
    · have : (fun b : Bool ↦ (b, b)) ⁻¹' {(true, true)} = {true} := by ext b; cases b <;> simp
      rw [this, uniformBoolMeasure_singleton true, ENNReal.toReal_ofReal (by norm_num)]; simp
  rw [TauCeti.klDiv_eq_ofReal_sum_log_singleton hprod_ne, Fintype.sum_prod_type,
    Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
  simp only [hdiag_real, hprod_real, ↓reduceIte, Bool.true_eq_false, Bool.false_eq_true,
    zero_mul, zero_add, add_zero, probReal_univ, add_sub_cancel_right]
  congr 1
  norm_num; ring

/-- The two-point support map `Bool → E` sending `true ↦ v` and `false ↦ -v`. -/
def twoPointMap {E : Type*} [Neg E] (v : E) (b : Bool) : E :=
  if b then v else -v

/-- Definitional unfolding of `twoPointMap`. -/
theorem twoPointMap_def {E : Type*} [Neg E] (v : E) (b : Bool) :
    twoPointMap v b = if b then v else -v := by
  rfl

/-- Value of `twoPointMap v` at `true`. -/
@[simp, grind =]
theorem twoPointMap_true {E : Type*} [Neg E] (v : E) : twoPointMap v true = v := by
  rfl

/-- Value of `twoPointMap v` at `false`. -/
@[simp, grind =]
theorem twoPointMap_false {E : Type*} [Neg E] (v : E) : twoPointMap v false = -v := by
  rfl

/-- Norm of `twoPointMap v b`. -/
@[simp, grind =]
theorem norm_twoPointMap {E : Type*} [NormedAddCommGroup E] (v : E) (b : Bool) :
    ‖twoPointMap v b‖ = ‖v‖ := by
  cases b <;> simp [twoPointMap_def]

/-- The symmetric two-point probability distribution
`\mu_v = \frac{1}{2}\delta_v + \frac{1}{2}\delta_{-v}` on `E`. -/
def symmTwoPointMeasure {E : Type*} [Neg E] [MeasurableSpace E] (v : E) : Measure E :=
  MeasureTheory.uniformProbMeasure (twoPointMap v)

/-- Definitional unfolding of `symmTwoPointMeasure`. -/
theorem symmTwoPointMeasure_def {E : Type*} [Neg E] [MeasurableSpace E] (v : E) :
    symmTwoPointMeasure v = MeasureTheory.uniformProbMeasure (twoPointMap v) := by
  rfl

/-- `symmTwoPointMeasure v` is a probability measure. -/
instance instIsProbabilityMeasureSymmTwoPointMeasure {E : Type*} [Neg E] [MeasurableSpace E]
    (v : E) : IsProbabilityMeasure (symmTwoPointMeasure v) :=
  MeasureTheory.isProbabilityMeasure_uniformProbMeasure (twoPointMap v)

/-- `symmTwoPointMeasure v` is the pushforward of `uniformBoolMeasure` along `twoPointMap v`. -/
theorem symmTwoPointMeasure_eq_map {E : Type*} [Neg E] [MeasurableSpace E] (v : E) :
    symmTwoPointMeasure v = uniformBoolMeasure.map (twoPointMap v) := by
  rw [uniformBoolMeasure_def, symmTwoPointMeasure_def]
  exact (MeasureTheory.map_uniformProbMeasure (id : Bool → Bool)
    (f := twoPointMap v) (Measurable.of_discrete (f := twoPointMap v))).symm

/-- Bochner integration against `symmTwoPointMeasure v`. -/
theorem integral_symmTwoPointMeasure {E F : Type*} [Neg E] [MeasurableSpace E]
    [MeasurableSingletonClass E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (v : E) (f : E → F) :
    ∫ z, f z ∂symmTwoPointMeasure v = (2 : ℝ)⁻¹ • (f v + f (-v)) := by
  rw [symmTwoPointMeasure_def, MeasureTheory.integral_uniformProbMeasure, Fintype.card_bool,
    Fintype.sum_bool, twoPointMap_true, twoPointMap_false, Nat.cast_ofNat]

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]

/-- Every function into a seminormed group is integrable under `symmTwoPointMeasure v` when
singletons are measurable. -/
theorem integrable_symmTwoPointMeasure [MeasurableSingletonClass E] {F : Type*}
    [SeminormedAddCommGroup F] (v : E) (f : E → F) :
    Integrable f (symmTwoPointMeasure v) :=
  MeasureTheory.integrable_finiteProbMeasure _ _ _

/-- The squared norm `z ↦ ‖z‖ ^ 2` is integrable under `symmTwoPointMeasure v`. -/
theorem integrable_norm_sq_symmTwoPointMeasure [MeasurableSingletonClass E] (v : E) :
    Integrable (fun z : E ↦ ‖z‖ ^ 2) (symmTwoPointMeasure v) :=
  integrable_symmTwoPointMeasure v _

/-- The second moment of `symmTwoPointMeasure v` equals `‖v‖ ^ 2`. -/
@[simp, grind =]
theorem integral_norm_sq_symmTwoPointMeasure [MeasurableSingletonClass E] (v : E) :
    ∫ z : E, ‖z‖ ^ 2 ∂symmTwoPointMeasure v = ‖v‖ ^ 2 := by
  rw [integral_symmTwoPointMeasure]
  simp only [norm_neg, smul_eq_mul]
  ring

/-- The expected squared distance under the independent product coupling
`(symmTwoPointMeasure v).prod (symmTwoPointMeasure v)` equals `2 * ‖v‖ ^ 2`. -/
theorem integral_dist_sq_prod_symmTwoPointMeasure [NormedSpace ℝ E] [BorelSpace E]
    [SecondCountableTopology E] (v : E) :
    ∫ p : E × E, dist p.1 p.2 ^ 2 ∂((symmTwoPointMeasure v).prod (symmTwoPointMeasure v)) =
      2 * ‖v‖ ^ 2 := by
  have hint := integrable_dist_sq_of_isCoupling (TauCeti.isCoupling_prod _ _)
    (integrable_norm_sq_symmTwoPointMeasure v) (integrable_norm_sq_symmTwoPointMeasure v)
  rw [integral_prod _ hint]
  simp only [integral_symmTwoPointMeasure, smul_eq_mul, dist_self]
  have hd1 : dist v (-v) = 2 * ‖v‖ := by
    rw [dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ v, norm_smul, Real.norm_ofNat]
  have hd2 : dist (-v) v = 2 * ‖v‖ := by rw [dist_comm, hd1]
  rw [hd1, hd2]
  ring

/-- For `s ≥ √2 * ‖v‖`, the independent product coupling of `symmTwoPointMeasure v` with itself
belongs to `selfCouplingsWithin (symmTwoPointMeasure v) s`. -/
theorem prod_mem_selfCouplingsWithin_symmTwoPointMeasure [NormedSpace ℝ E] [BorelSpace E]
    [SecondCountableTopology E] (v : E) {s : ℝ} (hs : Real.sqrt 2 * ‖v‖ ≤ s) :
    (symmTwoPointMeasure v).prod (symmTwoPointMeasure v) ∈
      selfCouplingsWithin (symmTwoPointMeasure v) s := by
  refine mem_selfCouplingsWithin_iff.mpr ⟨TauCeti.isCoupling_prod _ _,
    integrable_dist_sq_of_isCoupling (TauCeti.isCoupling_prod _ _)
      (integrable_norm_sq_symmTwoPointMeasure v) (integrable_norm_sq_symmTwoPointMeasure v), ?_⟩
  rw [integral_dist_sq_prod_symmTwoPointMeasure]
  have hsq : 2 * ‖v‖ ^ 2 = (Real.sqrt 2 * ‖v‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt zero_le_two]
  rw [hsq]
  exact pow_le_pow_left₀ (by positivity) hs 2

/-- For all `s ≥ √2 * ‖v‖`, `ennrealSelfRateDistortion (symmTwoPointMeasure v) s = 0`. -/
theorem ennrealSelfRateDistortion_symmTwoPointMeasure_eq_zero [NormedSpace ℝ E] [BorelSpace E]
    [SecondCountableTopology E] (v : E) {s : ℝ} (hs : Real.sqrt 2 * ‖v‖ ≤ s) :
    ennrealSelfRateDistortion (symmTwoPointMeasure v) s = 0 := by
  refine le_antisymm ?_ bot_le
  refine (ennrealSelfRateDistortion_le_of_mem
    (prod_mem_selfCouplingsWithin_symmTwoPointMeasure v hs)).trans ?_
  simp [InformationTheory.mutualInfo_prod]

/-- For all `s ≥ √2 * ‖v‖`, `selfRateDistortion (symmTwoPointMeasure v) s = 0`. -/
theorem selfRateDistortion_symmTwoPointMeasure_eq_zero [NormedSpace ℝ E] [BorelSpace E]
    [SecondCountableTopology E] (v : E) {s : ℝ} (hs : Real.sqrt 2 * ‖v‖ ≤ s) :
    selfRateDistortion (symmTwoPointMeasure v) s = 0 := by
  rw [selfRateDistortion_def, ennrealSelfRateDistortion_symmTwoPointMeasure_eq_zero v hs,
    ENNReal.toReal_zero]

/-- Upper bound on the literal incremental functional of `symmTwoPointMeasure v`:
`\phi_{\mathrm{lit}}(\mu_v, \alpha) \le \sqrt{2}\|v\| / \alpha^2`. -/
theorem literalIncrementalPhi_symmTwoPointMeasure_le [NormedSpace ℝ E] [BorelSpace E]
    [SecondCountableTopology E] (v : E) (α : ℝ) :
    literalIncrementalPhi (symmTwoPointMeasure v) α ≤ Real.sqrt 2 * ‖v‖ / α ^ 2 := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  by_cases hα : α = 0
  · subst hα
    have h1 := literalIncrementalPhi_le_of_pos (symmTwoPointMeasure v) 0
      (Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (by positivity : 0 ≤ Real.sqrt 2 * ‖v‖) hε))
    rw [Real.sq_sqrt (by positivity), selfRateDistortion_symmTwoPointMeasure_eq_zero v
      (by linarith)] at h1
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, div_zero, add_zero]
      at h1 ⊢
    linarith
  · have hα2 : 0 < α ^ 2 := sq_pos_of_ne_zero hα
    let δ : ℝ := ε * α ^ 2
    have hδ : 0 < δ := mul_pos hε hα2
    let σ : ℝ := Real.sqrt (Real.sqrt 2 * ‖v‖ + δ)
    have hσ_pos : 0 < σ := Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (by positivity) hδ)
    have hσ_sq : σ ^ 2 = Real.sqrt 2 * ‖v‖ + δ := Real.sq_sqrt (by positivity)
    have h1 := literalIncrementalPhi_le_of_pos (symmTwoPointMeasure v) α hσ_pos
    rw [hσ_sq, selfRateDistortion_symmTwoPointMeasure_eq_zero v (by linarith), zero_add,
      add_div, show δ / α ^ 2 = ε from mul_div_cancel_right₀ ε hα2.ne'] at h1
    exact h1

/-- `literalIncrementalPhi (symmTwoPointMeasure v)` is integrable on `(c, ∞)` for every `c > 0`. -/
theorem integrableOn_Ioi_literalIncrementalPhi_symmTwoPointMeasure [NormedSpace ℝ E]
    [BorelSpace E] [SecondCountableTopology E] (v : E) {c : ℝ} (hc : 0 < c) :
    IntegrableOn (literalIncrementalPhi (symmTwoPointMeasure v)) (Set.Ioi c) := by
  have hanti : AntitoneOn (literalIncrementalPhi (symmTwoPointMeasure v)) (Set.Ioi c) :=
    (literalIncrementalPhi_antitoneOn (symmTwoPointMeasure v)).mono (Set.Ioi_subset_Ioi hc.le)
  have hae : AEStronglyMeasurable (literalIncrementalPhi (symmTwoPointMeasure v))
      (volume.restrict (Set.Ioi c)) :=
    (aemeasurable_restrict_of_antitoneOn measurableSet_Ioi hanti).aestronglyMeasurable
  have hdom : IntegrableOn (fun α : ℝ ↦ Real.sqrt 2 * ‖v‖ * α ^ (-2 : ℝ)) (Set.Ioi c) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hc).const_mul (Real.sqrt 2 * ‖v‖)
  refine hdom.mono' hae (ae_restrict_of_forall_mem measurableSet_Ioi fun α hα ↦ ?_)
  have hα_pos : 0 < α := hc.trans hα
  rw [Real.norm_of_nonneg (literalIncrementalPhi_nonneg _ _)]
  refine (literalIncrementalPhi_symmTwoPointMeasure_le v α).trans_eq ?_
  rw [div_eq_mul_inv, ← Real.rpow_natCast α 2, ← Real.rpow_neg hα_pos.le]
  norm_num

/-- For any `c > 0`, the tail integral of `literalIncrementalPhi (symmTwoPointMeasure v)` over
`(c, ∞)` is at most `√2 * ‖v‖ / c`. -/
theorem setIntegral_Ioi_literalIncrementalPhi_symmTwoPointMeasure_le [NormedSpace ℝ E]
    [BorelSpace E] [SecondCountableTopology E] (v : E) {c : ℝ} (hc : 0 < c) :
    ∫ α in Set.Ioi c, literalIncrementalPhi (symmTwoPointMeasure v) α ≤
      Real.sqrt 2 * ‖v‖ / c := by
  have hint := integrableOn_Ioi_literalIncrementalPhi_symmTwoPointMeasure v hc
  have hdom : IntegrableOn (fun α : ℝ ↦ Real.sqrt 2 * ‖v‖ * α ^ (-2 : ℝ)) (Set.Ioi c) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hc).const_mul (Real.sqrt 2 * ‖v‖)
  calc ∫ α in Set.Ioi c, literalIncrementalPhi (symmTwoPointMeasure v) α
      ≤ ∫ α in Set.Ioi c, Real.sqrt 2 * ‖v‖ * α ^ (-2 : ℝ) := by
        refine setIntegral_mono_on hint hdom measurableSet_Ioi fun α hα ↦ ?_
        have hα_pos : 0 < α := hc.trans hα
        refine (literalIncrementalPhi_symmTwoPointMeasure_le v α).trans_eq ?_
        rw [div_eq_mul_inv, ← Real.rpow_natCast α 2, ← Real.rpow_neg hα_pos.le]
        norm_num
    _ = Real.sqrt 2 * ‖v‖ * ∫ α in Set.Ioi c, α ^ (-2 : ℝ) := integral_const_mul _ _
    _ = Real.sqrt 2 * ‖v‖ / c := by
        rw [integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hc,
          show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]
        ring

/-- For every `v : E` and `s : ℝ`, `ennrealSelfRateDistortion (symmTwoPointMeasure v) s ≠ ⊤`. -/
theorem ennrealSelfRateDistortion_symmTwoPointMeasure_ne_top [BorelSpace E]
    [SecondCountableTopology E] (v : E) (s : ℝ) :
    ennrealSelfRateDistortion (symmTwoPointMeasure v) s ≠ ⊤ := by
  have hg : Measurable (twoPointMap v) := Measurable.of_discrete
  have hdiag_E : Measurable (fun x : E ↦ (x, x)) := measurable_id.prodMk measurable_id
  have hdiag_B : Measurable (fun b : Bool ↦ (b, b)) := Measurable.of_discrete
  have hdiag_map :
      (symmTwoPointMeasure v).diagonalCoupling =
        uniformBoolMeasure.diagonalCoupling.map (Prod.map (twoPointMap v) (twoPointMap v)) := by
    have h1 : uniformBoolMeasure.map (fun b : Bool ↦ (b, b)) =
        uniformBoolMeasure.diagonalCoupling :=
      uniformBoolMeasure.measurePreserving_diagonal.map_eq
    have h2 : (symmTwoPointMeasure v).map (fun x : E ↦ (x, x)) =
        (symmTwoPointMeasure v).diagonalCoupling :=
      (symmTwoPointMeasure v).measurePreserving_diagonal.map_eq
    rw [← h2, ← h1, symmTwoPointMeasure_eq_map,
      Measure.map_map hdiag_E hg,
      Measure.map_map (hg.prodMap hg) hdiag_B]
    rfl
  have hprod_map :
      (symmTwoPointMeasure v).prod (symmTwoPointMeasure v) =
        (uniformBoolMeasure.prod uniformBoolMeasure).map
          (Prod.map (twoPointMap v) (twoPointMap v)) := by
    rw [symmTwoPointMeasure_eq_map, ← Measure.map_prod_map _ _ hg hg]
  have hmi_le :
      InformationTheory.mutualInfo (symmTwoPointMeasure v).diagonalCoupling ≤
        ENNReal.ofReal (Real.log 2) := by
    rw [InformationTheory.mutualInfo_def,
      (symmTwoPointMeasure v).isCoupling_diagonalCoupling.fst_eq,
      (symmTwoPointMeasure v).isCoupling_diagonalCoupling.snd_eq,
      hdiag_map, hprod_map, ← klDiv_diagonalCoupling_uniformBool]
    exact InformationTheory.klDiv_map_le _ _ (hg.prodMap hg)
  exact ((ennrealSelfRateDistortion_le_of_mem
    (diagonalCoupling_mem_selfCouplingsWithin (continuous_fst.dist continuous_snd).measurable
      (symmTwoPointMeasure v) s)).trans_lt
    (hmi_le.trans_lt ENNReal.ofReal_lt_top)).ne

/-- **Uniform positive lower bound on `selfRateDistortion (symmTwoPointMeasure v) s` for small
radii**: when `v ≠ 0` and `0 ≤ s ≤ (6 / 5) * ‖v‖`, every self-coupling in
`selfCouplingsWithin (symmTwoPointMeasure v) s` puts at most `9 / 25` mass on the off-diagonal
event `{p | 4 * ‖v‖ ^ 2 ≤ dist p.1 p.2 ^ 2}`, so event Pinsker contraction yields
`49 / 1250 ≤ selfRateDistortion (symmTwoPointMeasure v) s`. -/
theorem le_selfRateDistortion_symmTwoPointMeasure [NormedSpace ℝ E] [BorelSpace E]
    [SecondCountableTopology E] {v : E} (hv : v ≠ 0) {s : ℝ}
    (hs0 : 0 ≤ s) (hs : s ≤ (6 / 5 : ℝ) * ‖v‖) :
    (49 / 1250 : ℝ) ≤ selfRateDistortion (symmTwoPointMeasure v) s := by
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hv_sq_pos : 0 < 4 * ‖v‖ ^ 2 := by positivity
  let O : Set (E × E) := {p : E × E | 4 * ‖v‖ ^ 2 ≤ dist p.1 p.2 ^ 2}
  have hO_meas : MeasurableSet O :=
    (isClosed_le continuous_const ((continuous_fst.dist continuous_snd).pow 2)).measurableSet
  have hprod_O : ((symmTwoPointMeasure v).prod (symmTwoPointMeasure v)).real O = 1 / 2 := by
    have hint_O : Integrable (O.indicator (1 : E × E → ℝ))
        ((symmTwoPointMeasure v).prod (symmTwoPointMeasure v)) :=
      (integrable_const (1 : ℝ)).indicator hO_meas
    rw [← integral_indicator_one hO_meas, integral_prod _ hint_O]
    simp only [integral_symmTwoPointMeasure, smul_eq_mul]
    have hvv : (v, v) ∉ O := by
      simp only [O, Set.mem_ofPred_eq, dist_self, zero_pow two_ne_zero, not_le]
      exact hv_sq_pos
    have hnn : (-v, -v) ∉ O := by
      simp only [O, Set.mem_ofPred_eq, dist_self, zero_pow two_ne_zero, not_le]
      exact hv_sq_pos
    have hvn : (v, -v) ∈ O := by
      simp only [O, Set.mem_ofPred_eq]
      have hd : dist v (-v) = 2 * ‖v‖ := by
        rw [dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ v, norm_smul, Real.norm_ofNat]
      rw [hd]; linarith
    have hnv : (-v, v) ∈ O := by
      simp only [O, Set.mem_ofPred_eq, dist_comm (-v) v]
      exact hvn
    simp only [Set.indicator_of_notMem hvv, Set.indicator_of_notMem hnn,
      Set.indicator_of_mem hvn, Set.indicator_of_mem hnv, Pi.one_apply]
    norm_num
  have h_ennreal :
      ENNReal.ofReal (49 / 1250) ≤ ennrealSelfRateDistortion (symmTwoPointMeasure v) s := by
    rw [ennrealSelfRateDistortion_def]
    refine le_iInf₂ fun ρ hρ ↦ ?_
    rcases mem_selfCouplingsWithin_iff.mp hρ with ⟨hcoupl, hint_dist, hdist_le⟩
    have : IsProbabilityMeasure ρ := hcoupl.isProbabilityMeasure
    have hmarkov : 4 * ‖v‖ ^ 2 * ρ.real O ≤ s ^ 2 := by
      calc 4 * ‖v‖ ^ 2 * ρ.real O
          = ∫ p : E × E, O.indicator (fun _ ↦ 4 * ‖v‖ ^ 2) p ∂ρ := by
            rw [integral_indicator_const _ hO_meas, smul_eq_mul, mul_comm]
        _ ≤ ∫ p : E × E, dist p.1 p.2 ^ 2 ∂ρ := by
            refine integral_mono ((integrable_const _).indicator hO_meas) hint_dist fun p ↦ ?_
            by_cases hp : p ∈ O
            · rw [Set.indicator_of_mem hp]; exact hp
            · rw [Set.indicator_of_notMem hp]; exact sq_nonneg _
        _ ≤ s ^ 2 := hdist_le
    have hρO : ρ.real O ≤ 9 / 25 := by
      have hs_sq : s ^ 2 ≤ (36 / 25 : ℝ) * ‖v‖ ^ 2 := by
        calc s ^ 2 ≤ ((6 / 5 : ℝ) * ‖v‖) ^ 2 := pow_le_pow_left₀ hs0 hs 2
          _ = (36 / 25 : ℝ) * ‖v‖ ^ 2 := by ring
      nlinarith [hmarkov, hs_sq]
    have hpinsker := TauCeti.two_mul_sq_measureReal_sub_le_klDiv
      (μ := ρ) (ν := (symmTwoPointMeasure v).prod (symmTwoPointMeasure v)) hO_meas
    rw [InformationTheory.mutualInfo_def, hcoupl.fst_eq, hcoupl.snd_eq]
    refine (ENNReal.ofReal_le_ofReal ?_).trans hpinsker
    rw [hprod_O]
    nlinarith [hρO]
  have htoReal := ENNReal.toReal_mono (ennrealSelfRateDistortion_symmTwoPointMeasure_ne_top v s)
    h_ennreal
  rwa [ENNReal.toReal_ofReal (by norm_num), ← selfRateDistortion_def] at htoReal

/-- Lower bound on `literalIncrementalPhi (symmTwoPointMeasure v) α` when `v ≠ 0`:
`\min(49 / 1250, \frac{6}{5}\|v\| / \alpha^2) \le \phi_{\mathrm{lit}}(\mu_v, \alpha)`. -/
theorem le_literalIncrementalPhi_symmTwoPointMeasure [NormedSpace ℝ E] [BorelSpace E]
    [SecondCountableTopology E] {v : E} (hv : v ≠ 0) (α : ℝ) :
    min (49 / 1250 : ℝ) ((6 / 5 : ℝ) * ‖v‖ / α ^ 2) ≤
      literalIncrementalPhi (symmTwoPointMeasure v) α := by
  refine le_literalIncrementalPhi fun σ _ ↦ ?_
  rcases le_or_gt (σ ^ 2) ((6 / 5 : ℝ) * ‖v‖) with hle | hgt
  · have h1 := le_selfRateDistortion_symmTwoPointMeasure hv (sq_nonneg σ) hle
    have h2 : 0 ≤ σ ^ 2 / α ^ 2 := div_nonneg (sq_nonneg _) (sq_nonneg _)
    exact (min_le_left _ _).trans (by linarith)
  · have h1 : 0 ≤ selfRateDistortion (symmTwoPointMeasure v) (σ ^ 2) :=
      selfRateDistortion_nonneg _ _
    have h2 : (6 / 5 : ℝ) * ‖v‖ / α ^ 2 ≤ σ ^ 2 / α ^ 2 :=
      div_le_div_of_nonneg_right hgt.le (sq_nonneg α)
    exact (min_le_right _ _).trans (by linarith)

end SymmTwoPointMeasure

end Papers.arxiv_2604_14061

end
