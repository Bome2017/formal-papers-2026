module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zetai Cen, Jin Zhu, Xinwei Shen, Chengchun
   Shi, "Perturbation is All You Need for Extrapolating Language Models", arXiv:2605.04344 (v2),
   https://arxiv.org/abs/2605.04344. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.DifferentialPrivacy.MetricPrivacy
public import PaperLib.Probability.Coupling.DoeblinMinorization
public import Mathlib.Probability.Kernel.Composition.Comp
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import PaperLib.Probability.Coupling.MaximalCoupling
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure

/-!
# Core Definitions for Extrapolability of Perturbed Language Models

Canonical formalization of the shared setup, metrics, extrapolation uncertainty, perturbed model
classes, structural assumptions, and perturbation cost quantities from Section 3 and Appendix S2
of Cen–Zhu–Shen–Shi (`arXiv:2605.04344v2`, `main_v3_arxiv.tex`).

1. **Normalized total-variation and signed-measure TV metrics**:
   `tvMetric` (`= MeasureTheory.normTvDist`), signed total-variation metric `signedTvDist`
   built on `MeasureTheory.VectorMeasure.etvDist`, support distance `supportDist` (`=
   Metric.infDist`), and extended support distance `eSupportDist`.
2. **Extrapolation uncertainty and extrapolability (`def: dist_extrap`, `remark: extension`)**:
   `genExtrapUncertaintyE`, `genExtrapUncertainty`, `IsGenExtrapolable`, `extrapUncertaintyE`,
   `extrapUncertainty`, `globalExtrapUncertainty`, and `IsExtrapolable` over arbitrary measurable
   pseudo-metric spaces `𝓧` and outcome spaces `𝓥`.
3. **Perturbed model classes, assumptions, and cost quantities**:
   `perturbedKernel` (`P θ ∘ₖ T`), `baseClass`, `perturbedClass`, `AssumpUI` (`ass: UI`),
   `AssumpSPPerturb` (`ass: SP_perturb`), `AssumpSPShared` & `AssumpSPLiteral` (`ass: SP`),
   `etaT`, `essSupRadius`, `rhoTE`, `rhoT`, `perturbationCostPoint`, `perturbationCost`
   (`eqn: def_SCE`), and `AssumpZeroSCE` (`ass: zero_SCE`), plus kernel TV integration bounds.

## Main declarations (`Papers.arxiv_2605_04344`)

- `tvMetric`, `signedTvDist`, `tvMetric_le_add_signedTvDist`, `supportDist`, `eSupportDist`.
- `genExtrapUncertaintyE`, `genExtrapUncertainty`, `IsGenExtrapolable`, `extrapUncertaintyE`,
  `extrapUncertainty`, `globalExtrapUncertainty`, `IsExtrapolable`, `isExtrapolable_iff`.
- `perturbedKernel`, `instIsMarkovKernelPerturbedKernel`, `baseClass`, `perturbedClass`.
- `AssumpUI`, `AssumpSPPerturb`, `AssumpSPShared`, `AssumpSPLiteral`, `etaT`, `essSupRadius`,
  `rhoTE`, `rhoT`, `perturbationCostPoint`, `perturbationCost`, `AssumpZeroSCE`.
- `tvMetric_bind_le_of_ae`, `tvMetric_comp_left_le_of_ae`, `tvMetric_comp_right_le`,
  `tvMetric_comp_right_le_mul`.

## Source correspondence

From `main_v3_arxiv.tex` (`arXiv:2605.04344v2`):
- `def: dist_extrap` (lines 719–750), `prop: basic_extrap` (iv) (lines 776–777),
  `remark: extension` (lines 935–947, 1896–1900): `tvMetric`, `supportDist`,
  `genExtrapUncertainty`, `IsGenExtrapolable`, `extrapUncertainty`, `globalExtrapUncertainty`,
  `IsExtrapolable`.
- `ass: UI` (lines 801–804): `AssumpUI`.
- `ass: SP_perturb` (lines 866–869): `AssumpSPPerturb`.
- `ass: SP` (lines 1639–1643): `AssumpSPShared`, `AssumpSPLiteral`.
- `ass: zero_SCE` (lines 1647–1653), `thm: extrap_perturb` (lines 1669–1781): `etaT`, `rhoTE`,
  `rhoT`, `perturbationCost`, `AssumpZeroSCE`.

## Formalization notes

See `Papers/arxiv_2605_04344/README.md` (`## Formalization Notes`): `AssumpSPShared` captures
the shared-witness interpretation of `ass: SP` used in the paper's proof, whereas the literal
per-model quantifier `AssumpSPLiteral` fails Theorem S8 (`thm: extrap_class_charac`).

All definitions and theorems hold under standard Lean axioms.
-/

public section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2605_04344

section MetricsAndDistance

variable {𝓧 : Type*}

/-- Normalized `[0, 1]` total-variation distance between two measures, defined as
`MeasureTheory.normTvDist μ ν = (1 / 2) * MeasureTheory.tvDist μ ν`. -/
noncomputable def tvMetric [MeasurableSpace 𝓧] (μ ν : Measure 𝓧) : ℝ :=
  MeasureTheory.normTvDist μ ν

/-- Definitional unfolding of `tvMetric`. -/
lemma tvMetric_def [MeasurableSpace 𝓧] (μ ν : Measure 𝓧) :
    tvMetric μ ν = MeasureTheory.normTvDist μ ν := by
  rfl

/-- Rewriting `tvMetric` to `MeasureTheory.normTvDist`. -/
lemma tvMetric_eq_normTvDist [MeasurableSpace 𝓧] (μ ν : Measure 𝓧) :
    tvMetric μ ν = MeasureTheory.normTvDist μ ν := by
  rfl

/-- `tvMetric μ μ = 0`. -/
@[simp, grind =]
lemma tvMetric_self [MeasurableSpace 𝓧] (μ : Measure 𝓧) : tvMetric μ μ = 0 :=
  MeasureTheory.normTvDist_self μ

/-- Symmetry of `tvMetric`. -/
lemma tvMetric_comm [MeasurableSpace 𝓧] (μ ν : Measure 𝓧) : tvMetric μ ν = tvMetric ν μ :=
  MeasureTheory.normTvDist_comm μ ν

/-- Nonnegativity of `tvMetric`. -/
lemma tvMetric_nonneg [MeasurableSpace 𝓧] (μ ν : Measure 𝓧) : 0 ≤ tvMetric μ ν :=
  MeasureTheory.normTvDist_nonneg

/-- Unit upper bound `tvMetric μ ν ≤ 1` for probability measures. -/
lemma tvMetric_le_one [MeasurableSpace 𝓧] (μ ν : Measure 𝓧)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    tvMetric μ ν ≤ 1 :=
  MeasureTheory.normTvDist_le_one

/-- Triangle inequality for `tvMetric` through any finite measure `ν`. -/
lemma tvMetric_triangle [MeasurableSpace 𝓧] (μ ν ρ : Measure 𝓧) [IsFiniteMeasure ν] :
    tvMetric μ ρ ≤ tvMetric μ ν + tvMetric ν ρ :=
  MeasureTheory.normTvDist_triangle μ ν ρ

/-- `tvMetric μ ν = 0` if and only if `μ = ν` for finite measures. -/
@[simp, grind =]
lemma tvMetric_eq_zero_iff [MeasurableSpace 𝓧] {μ ν : Measure 𝓧}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    tvMetric μ ν = 0 ↔ μ = ν :=
  MeasureTheory.normTvDist_eq_zero_iff

/-- Eventwise discrepancy bound `|μ.real B - ν.real B| ≤ tvMetric μ ν` for probability measures.
-/
lemma abs_measureReal_sub_le_tvMetric [MeasurableSpace 𝓧] (μ ν : Measure 𝓧)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {B : Set 𝓧} (hB : MeasurableSet B) :
    |μ.real B - ν.real B| ≤ tvMetric μ ν :=
  MeasureTheory.abs_measureReal_sub_le_normTvDist hB

/-- Event-supremum characterization of `tvMetric` for probability measures. -/
lemma tvMetric_eq_iSup_abs_measureReal_sub [MeasurableSpace 𝓧] (μ ν : Measure 𝓧)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    tvMetric μ ν = ⨆ (B : Set 𝓧) (_ : MeasurableSet B), |μ.real B - ν.real B| :=
  MeasureTheory.normTvDist_eq_iSup_abs_sub

/-- Signed total-variation distance `(1 / 2) * (VectorMeasure.etvDist s t).toReal` between two
signed measures. -/
noncomputable def signedTvDist [MeasurableSpace 𝓧] (s t : SignedMeasure 𝓧) : ℝ :=
  (1 / 2 : ℝ) * (VectorMeasure.etvDist s t).toReal

/-- Definitional unfolding of `signedTvDist`. -/
lemma signedTvDist_def [MeasurableSpace 𝓧] (s t : SignedMeasure 𝓧) :
    signedTvDist s t = (1 / 2 : ℝ) * (VectorMeasure.etvDist s t).toReal := by
  rfl

private lemma vectorMeasure_etvDist_signed_ne_top [MeasurableSpace 𝓧]
    (s t : SignedMeasure 𝓧) : VectorMeasure.etvDist s t ≠ ⊤ := by
  rw [VectorMeasure.etvDist, ← SignedMeasure.totalVariation_eq_variation]
  exact measure_ne_top (s - t).totalVariation Set.univ

/-- `signedTvDist s s = 0`. -/
@[simp, grind =]
lemma signedTvDist_self [MeasurableSpace 𝓧] (s : SignedMeasure 𝓧) :
    signedTvDist s s = 0 := by
  simp [signedTvDist_def]

/-- Symmetry of `signedTvDist`. -/
lemma signedTvDist_comm [MeasurableSpace 𝓧] (s t : SignedMeasure 𝓧) :
    signedTvDist s t = signedTvDist t s := by
  rw [signedTvDist_def, signedTvDist_def, VectorMeasure.etvDist_comm]

/-- Nonnegativity of `signedTvDist`. -/
lemma signedTvDist_nonneg [MeasurableSpace 𝓧] (s t : SignedMeasure 𝓧) :
    0 ≤ signedTvDist s t :=
  mul_nonneg (by norm_num) ENNReal.toReal_nonneg

/-- Triangle inequality for `signedTvDist` on arbitrary signed measures. -/
lemma signedTvDist_triangle [MeasurableSpace 𝓧] (s t u : SignedMeasure 𝓧) :
    signedTvDist s u ≤ signedTvDist s t + signedTvDist t u := by
  have hle :
      (VectorMeasure.etvDist s u).toReal ≤
        (VectorMeasure.etvDist s t).toReal + (VectorMeasure.etvDist t u).toReal := by
    rw [← ENNReal.toReal_add (vectorMeasure_etvDist_signed_ne_top s t)
      (vectorMeasure_etvDist_signed_ne_top t u)]
    exact ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr
        ⟨vectorMeasure_etvDist_signed_ne_top s t, vectorMeasure_etvDist_signed_ne_top t u⟩)
      (VectorMeasure.etvDist_triangle s t u)
  simp only [signedTvDist_def]
  linarith

/-- Identification of `signedTvDist` on finite positive measures with `tvMetric`. -/
lemma signedTvDist_toSignedMeasure [MeasurableSpace 𝓧] (μ ν : Measure 𝓧)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    signedTvDist μ.toSignedMeasure ν.toSignedMeasure = tvMetric μ ν := by
  rw [signedTvDist_def, tvMetric_def, MeasureTheory.normTvDist_apply, tvDist,
    etvDist_eq_etvDist_toSignedMeasure]

/-- Exact signed-difference TV bound used to establish Theorem S6(ii) (`thm: extrap_perturb`):
`tvMetric μ ν ≤ tvMetric μ₀ ν₀ + signedTvDist (μ - μ₀) (ν - ν₀)` for finite measures. -/
theorem tvMetric_le_add_signedTvDist [MeasurableSpace 𝓧] (μ ν μ₀ ν₀ : Measure 𝓧)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure μ₀] [IsFiniteMeasure ν₀] :
    tvMetric μ ν ≤
      tvMetric μ₀ ν₀ +
        signedTvDist (μ.toSignedMeasure - μ₀.toSignedMeasure)
          (ν.toSignedMeasure - ν₀.toSignedMeasure) := by
  let a : SignedMeasure 𝓧 := μ₀.toSignedMeasure - ν₀.toSignedMeasure
  let b : SignedMeasure 𝓧 :=
    (μ.toSignedMeasure - μ₀.toSignedMeasure) - (ν.toSignedMeasure - ν₀.toSignedMeasure)
  have hab : μ.toSignedMeasure - ν.toSignedMeasure = a + b := by
    dsimp [a, b]
    abel
  have he :
      VectorMeasure.etvDist μ.toSignedMeasure ν.toSignedMeasure ≤
        VectorMeasure.etvDist μ₀.toSignedMeasure ν₀.toSignedMeasure +
          VectorMeasure.etvDist (μ.toSignedMeasure - μ₀.toSignedMeasure)
            (ν.toSignedMeasure - ν₀.toSignedMeasure) := by
    rw [VectorMeasure.etvDist_eq_etvDist_sub_zero, hab]
    have htri := VectorMeasure.etvDist_triangle (a + b) b 0
    have hmid : VectorMeasure.etvDist (a + b) b =
        VectorMeasure.etvDist μ₀.toSignedMeasure ν₀.toSignedMeasure := by
      have hsub : VectorMeasure.etvDist (a + b) b = VectorMeasure.etvDist a 0 := by
        simp only [VectorMeasure.etvDist, add_sub_cancel_right, sub_zero]
      rw [hsub]
      exact (VectorMeasure.etvDist_eq_etvDist_sub_zero (μ := μ₀.toSignedMeasure)
        (ν := ν₀.toSignedMeasure)).symm
    have hright : VectorMeasure.etvDist b 0 =
        VectorMeasure.etvDist (μ.toSignedMeasure - μ₀.toSignedMeasure)
          (ν.toSignedMeasure - ν₀.toSignedMeasure) :=
      VectorMeasure.etvDist_eq_etvDist_sub_zero.symm
    rwa [hmid, hright] at htri
  have hreal :
      (VectorMeasure.etvDist μ.toSignedMeasure ν.toSignedMeasure).toReal ≤
        (VectorMeasure.etvDist μ₀.toSignedMeasure ν₀.toSignedMeasure).toReal +
          (VectorMeasure.etvDist (μ.toSignedMeasure - μ₀.toSignedMeasure)
            (ν.toSignedMeasure - ν₀.toSignedMeasure)).toReal := by
    rw [← ENNReal.toReal_add (vectorMeasure_etvDist_signed_ne_top _ _)
      (vectorMeasure_etvDist_signed_ne_top _ _)]
    exact ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr
        ⟨vectorMeasure_etvDist_signed_ne_top _ _, vectorMeasure_etvDist_signed_ne_top _ _⟩)
      he
  rw [← signedTvDist_toSignedMeasure μ ν, ← signedTvDist_toSignedMeasure μ₀ ν₀]
  simp only [signedTvDist_def]
  linarith

/-- Uniform bound `signedTvDist (μ - μ₀) (ν - ν₀) ≤ 2` for probability measures. -/
theorem signedTvDist_sub_le_two [MeasurableSpace 𝓧] (μ μ₀ ν ν₀ : Measure 𝓧)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μ₀]
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ν₀] :
    signedTvDist (μ.toSignedMeasure - μ₀.toSignedMeasure)
      (ν.toSignedMeasure - ν₀.toSignedMeasure) ≤ 2 := by
  have hle :
      signedTvDist (μ.toSignedMeasure - μ₀.toSignedMeasure)
          (ν.toSignedMeasure - ν₀.toSignedMeasure) ≤
        signedTvDist (μ.toSignedMeasure - μ₀.toSignedMeasure) 0 +
          signedTvDist 0 (ν.toSignedMeasure - ν₀.toSignedMeasure) :=
    signedTvDist_triangle _ 0 _
  have h1 : signedTvDist (μ.toSignedMeasure - μ₀.toSignedMeasure) 0 ≤ 1 := by
    have heq :
        VectorMeasure.etvDist (μ.toSignedMeasure - μ₀.toSignedMeasure) 0 =
          VectorMeasure.etvDist μ.toSignedMeasure μ₀.toSignedMeasure :=
      VectorMeasure.etvDist_eq_etvDist_sub_zero.symm
    rw [signedTvDist_def, heq, ← signedTvDist_def, signedTvDist_toSignedMeasure]
    exact tvMetric_le_one μ μ₀
  have h2 : signedTvDist 0 (ν.toSignedMeasure - ν₀.toSignedMeasure) ≤ 1 := by
    rw [signedTvDist_comm]
    have heq :
        VectorMeasure.etvDist (ν.toSignedMeasure - ν₀.toSignedMeasure) 0 =
          VectorMeasure.etvDist ν.toSignedMeasure ν₀.toSignedMeasure :=
      VectorMeasure.etvDist_eq_etvDist_sub_zero.symm
    rw [signedTvDist_def, heq, ← signedTvDist_def, signedTvDist_toSignedMeasure]
    exact tvMetric_le_one ν ν₀
  linarith

/-- Distance from a point `x : 𝓧` to a training support `𝒳 : Set 𝓧`, given by
`Metric.infDist x 𝒳`. -/
noncomputable def supportDist [PseudoMetricSpace 𝓧] (x : 𝓧) (𝒳 : Set 𝓧) : ℝ :=
  Metric.infDist x 𝒳

/-- Definitional unfolding of `supportDist`. -/
lemma supportDist_def [PseudoMetricSpace 𝓧] (x : 𝓧) (𝒳 : Set 𝓧) :
    supportDist x 𝒳 = Metric.infDist x 𝒳 := by
  rfl

/-- Nonnegativity of `supportDist`. -/
lemma supportDist_nonneg [PseudoMetricSpace 𝓧] (x : 𝓧) (𝒳 : Set 𝓧) :
    0 ≤ supportDist x 𝒳 :=
  Metric.infDist_nonneg

/-- Points in `𝒳` have zero `supportDist` to `𝒳`. -/
@[simp, grind =]
lemma supportDist_eq_zero_of_mem [PseudoMetricSpace 𝓧] {x : 𝓧} {𝒳 : Set 𝓧} (hx : x ∈ 𝒳) :
    supportDist x 𝒳 = 0 :=
  Metric.infDist_zero_of_mem hx

/-- `supportDist x 𝒳 ≤ dist x y` for any `y ∈ 𝒳`. -/
lemma supportDist_le_dist_of_mem [PseudoMetricSpace 𝓧] {x y : 𝓧} {𝒳 : Set 𝓧} (hy : y ∈ 𝒳) :
    supportDist x 𝒳 ≤ dist x y :=
  Metric.infDist_le_dist_of_mem hy

/-- Extended nonnegative support distance `ENNReal.ofReal (Metric.infDist x 𝒳)`, allowing
unbounded perturbation support radius `⊤`. -/
noncomputable def eSupportDist [PseudoMetricSpace 𝓧] (x : 𝓧) (𝒳 : Set 𝓧) : ℝ≥0∞ :=
  ENNReal.ofReal (supportDist x 𝒳)

/-- Definitional unfolding of `eSupportDist`. -/
lemma eSupportDist_def [PseudoMetricSpace 𝓧] (x : 𝓧) (𝒳 : Set 𝓧) :
    eSupportDist x 𝒳 = ENNReal.ofReal (supportDist x 𝒳) := by
  rfl

/-- Characterization of `eSupportDist x 𝒳 ≤ ENNReal.ofReal r` for `0 ≤ r`. -/
lemma eSupportDist_le_ofReal_iff [PseudoMetricSpace 𝓧] {x : 𝓧} {𝒳 : Set 𝓧} {r : ℝ}
    (hr : 0 ≤ r) :
    eSupportDist x 𝒳 ≤ ENNReal.ofReal r ↔ supportDist x 𝒳 ≤ r := by
  rw [eSupportDist_def, ENNReal.ofReal_le_ofReal_iff hr]

/-- Points in `𝒳` have zero `eSupportDist` to `𝒳`. -/
@[simp, grind =]
lemma eSupportDist_eq_zero_of_mem [PseudoMetricSpace 𝓧] {x : 𝓧} {𝒳 : Set 𝓧} (hx : x ∈ 𝒳) :
    eSupportDist x 𝒳 = 0 := by
  simp [eSupportDist_def, supportDist_eq_zero_of_mem hx]

end MetricsAndDistance

section ExtrapolationUncertainty

variable {𝓧 𝓥 : Type*} [MeasurableSpace 𝓧] [PseudoMetricSpace 𝓧] [MeasurableSpace 𝓥]

/-- Generalized extrapolation uncertainty at extended radius `δ : ℝ≥0∞` with respect to an
arbitrary discrepancy `D : Measure 𝓥 → Measure 𝓥 → ℝ` on a model class `cP : Set (Kernel 𝓧 𝓥)`
over training support `𝒳 : Set 𝓧`. -/
noncomputable def genExtrapUncertaintyE (D : Measure 𝓥 → Measure 𝓥 → ℝ)
    (cP : Set (Kernel 𝓧 𝓥)) (𝒳 : Set 𝓧) (δ : ℝ≥0∞) : ℝ :=
  ⨆ (x' : 𝓧) (_ : eSupportDist x' 𝒳 ≤ δ),
    ⨆ (P : Kernel 𝓧 𝓥) (_ : P ∈ cP) (P' : Kernel 𝓧 𝓥) (_ : P' ∈ cP)
      (_ : ∀ x ∈ 𝒳, D (P x) (P' x) = 0), D (P x') (P' x')

/-- Definitional unfolding of `genExtrapUncertaintyE`. -/
lemma genExtrapUncertaintyE_def (D : Measure 𝓥 → Measure 𝓥 → ℝ)
    (cP : Set (Kernel 𝓧 𝓥)) (𝒳 : Set 𝓧) (δ : ℝ≥0∞) :
    genExtrapUncertaintyE D cP 𝒳 δ =
      ⨆ (x' : 𝓧) (_ : eSupportDist x' 𝒳 ≤ δ),
        ⨆ (P : Kernel 𝓧 𝓥) (_ : P ∈ cP) (P' : Kernel 𝓧 𝓥) (_ : P' ∈ cP)
          (_ : ∀ x ∈ 𝒳, D (P x) (P' x) = 0), D (P x') (P' x') := by
  rfl

/-- Generalized extrapolation uncertainty at real radius `δ : ℝ` with respect to `D`. -/
noncomputable def genExtrapUncertainty (D : Measure 𝓥 → Measure 𝓥 → ℝ)
    (cP : Set (Kernel 𝓧 𝓥)) (𝒳 : Set 𝓧) (δ : ℝ) : ℝ :=
  genExtrapUncertaintyE D cP 𝒳 (ENNReal.ofReal δ)

/-- Definitional unfolding of `genExtrapUncertainty`. -/
lemma genExtrapUncertainty_def (D : Measure 𝓥 → Measure 𝓥 → ℝ)
    (cP : Set (Kernel 𝓧 𝓥)) (𝒳 : Set 𝓧) (δ : ℝ) :
    genExtrapUncertainty D cP 𝒳 δ = genExtrapUncertaintyE D cP 𝒳 (ENNReal.ofReal δ) := by
  rfl

/-- Generalized extrapolability with respect to `D`: `genExtrapUncertainty D cP 𝒳 δ = 0` for all
`δ > 0`. -/
def IsGenExtrapolable (D : Measure 𝓥 → Measure 𝓥 → ℝ) (cP : Set (Kernel 𝓧 𝓥))
    (𝒳 : Set 𝓧) : Prop :=
  ∀ δ > 0, genExtrapUncertainty D cP 𝒳 δ = 0

/-- Definitional unfolding of `IsGenExtrapolable`. -/
lemma isGenExtrapolable_def (D : Measure 𝓥 → Measure 𝓥 → ℝ) (cP : Set (Kernel 𝓧 𝓥))
    (𝒳 : Set 𝓧) :
    IsGenExtrapolable D cP 𝒳 = (∀ δ > 0, genExtrapUncertainty D cP 𝒳 δ = 0) := by
  rfl

/-- Characterization of `IsGenExtrapolable`. -/
@[simp, grind =]
lemma isGenExtrapolable_iff (D : Measure 𝓥 → Measure 𝓥 → ℝ) (cP : Set (Kernel 𝓧 𝓥))
    (𝒳 : Set 𝓧) :
    IsGenExtrapolable D cP 𝒳 ↔ ∀ δ > 0, genExtrapUncertainty D cP 𝒳 δ = 0 := by
  rfl

/-- Extrapolation uncertainty at extended radius `δ : ℝ≥0∞` under normalized total variation
`tvMetric`. -/
noncomputable def extrapUncertaintyE (cP : Set (Kernel 𝓧 𝓥)) (𝒳 : Set 𝓧) (δ : ℝ≥0∞) : ℝ :=
  genExtrapUncertaintyE tvMetric cP 𝒳 δ

/-- Definitional unfolding of `extrapUncertaintyE`. -/
lemma extrapUncertaintyE_def (cP : Set (Kernel 𝓧 𝓥)) (𝒳 : Set 𝓧) (δ : ℝ≥0∞) :
    extrapUncertaintyE cP 𝒳 δ = genExtrapUncertaintyE tvMetric cP 𝒳 δ := by
  rfl

/-- Extrapolation uncertainty $\mathcal{U}_{\mathcal{P}, \mathcal{X}}(\delta)$ at radius
`δ : ℝ` under normalized total variation `tvMetric`. -/
noncomputable def extrapUncertainty (cP : Set (Kernel 𝓧 𝓥)) (𝒳 : Set 𝓧) (δ : ℝ) : ℝ :=
  extrapUncertaintyE cP 𝒳 (ENNReal.ofReal δ)

/-- Definitional unfolding of `extrapUncertainty`. -/
lemma extrapUncertainty_def (cP : Set (Kernel 𝓧 𝓥)) (𝒳 : Set 𝓧) (δ : ℝ) :
    extrapUncertainty cP 𝒳 δ = extrapUncertaintyE cP 𝒳 (ENNReal.ofReal δ) := by
  rfl

/-- A class of conditional models `cP` is extrapolable over `𝒳` if
`extrapUncertainty cP 𝒳 δ = 0` for all `δ > 0`. -/
def IsExtrapolable (cP : Set (Kernel 𝓧 𝓥)) (𝒳 : Set 𝓧) : Prop :=
  ∀ δ > 0, extrapUncertainty cP 𝒳 δ = 0

/-- Definitional unfolding of `IsExtrapolable`. -/
lemma isExtrapolable_def (cP : Set (Kernel 𝓧 𝓥)) (𝒳 : Set 𝓧) :
    IsExtrapolable cP 𝒳 = (∀ δ > 0, extrapUncertainty cP 𝒳 δ = 0) := by
  rfl

/-- `IsExtrapolable cP 𝒳` coincides with `IsGenExtrapolable tvMetric cP 𝒳`. -/
lemma isExtrapolable_iff_isGenExtrapolable (cP : Set (Kernel 𝓧 𝓥)) (𝒳 : Set 𝓧) :
    IsExtrapolable cP 𝒳 ↔ IsGenExtrapolable tvMetric cP 𝒳 := by
  rfl

omit [PseudoMetricSpace 𝓧] in
private lemma bddAbove_gen_inner {D : Measure 𝓥 → Measure 𝓥 → ℝ}
    {cP : Set (Kernel 𝓧 𝓥)} {𝒳 : Set 𝓧} {B : ℝ}
    (hB : ∀ P ∈ cP, ∀ P' ∈ cP, ∀ x', D (P x') (P' x') ≤ B)
    (x' : 𝓧) :
    BddAbove (Set.range fun P : Kernel 𝓧 𝓥 ↦
      ⨆ (_ : P ∈ cP) (P' : Kernel 𝓧 𝓥) (_ : P' ∈ cP)
        (_ : ∀ x ∈ 𝒳, D (P x) (P' x) = 0), D (P x') (P' x')) := by
  refine ⟨max B 0, ?_⟩
  rintro _ ⟨P, rfl⟩
  dsimp only
  by_cases hP : P ∈ cP
  · rw [ciSup_pos hP]
    refine Real.iSup_le (fun P' ↦ ?_) (le_max_right _ _)
    by_cases hP' : P' ∈ cP
    · rw [ciSup_pos hP']
      by_cases hEq : ∀ x ∈ 𝒳, D (P x) (P' x) = 0
      · rw [ciSup_pos hEq]
        exact (hB P hP P' hP' x').trans (le_max_left _ _)
      · simp [hEq]
    · simp [hP']
  · simp [hP]

private lemma bddAbove_gen_outer {D : Measure 𝓥 → Measure 𝓥 → ℝ}
    {cP : Set (Kernel 𝓧 𝓥)} {𝒳 : Set 𝓧} {δ : ℝ≥0∞} {B : ℝ}
    (hB : ∀ P ∈ cP, ∀ P' ∈ cP, ∀ x', D (P x') (P' x') ≤ B) :
    BddAbove (Set.range fun x' : 𝓧 ↦
      ⨆ (_ : eSupportDist x' 𝒳 ≤ δ),
        ⨆ (P : Kernel 𝓧 𝓥) (_ : P ∈ cP) (P' : Kernel 𝓧 𝓥) (_ : P' ∈ cP)
          (_ : ∀ x ∈ 𝒳, D (P x) (P' x) = 0), D (P x') (P' x')) := by
  refine ⟨max B 0, ?_⟩
  rintro _ ⟨x', rfl⟩
  dsimp only
  by_cases hx' : eSupportDist x' 𝒳 ≤ δ
  · rw [ciSup_pos hx']
    refine Real.iSup_le (fun P ↦ ?_) (le_max_right _ _)
    by_cases hP : P ∈ cP
    · rw [ciSup_pos hP]
      refine Real.iSup_le (fun P' ↦ ?_) (le_max_right _ _)
      by_cases hP' : P' ∈ cP
      · rw [ciSup_pos hP']
        by_cases hEq : ∀ x ∈ 𝒳, D (P x) (P' x) = 0
        · rw [ciSup_pos hEq]
          exact (hB P hP P' hP' x').trans (le_max_left _ _)
        · simp [hEq]
      · simp [hP']
    · simp [hP]
  · simp [hx']

/-- Generalized upper bound for `genExtrapUncertaintyE`. -/
theorem genExtrapUncertaintyE_le_of_forall {D : Measure 𝓥 → Measure 𝓥 → ℝ}
    {cP : Set (Kernel 𝓧 𝓥)} {𝒳 : Set 𝓧} {δ : ℝ≥0∞} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x', eSupportDist x' 𝒳 ≤ δ →
      ∀ P ∈ cP, ∀ P' ∈ cP, (∀ x ∈ 𝒳, D (P x) (P' x) = 0) → D (P x') (P' x') ≤ C) :
    genExtrapUncertaintyE D cP 𝒳 δ ≤ C := by
  rw [genExtrapUncertaintyE_def]
  refine Real.iSup_le (fun x' ↦ ?_) hC
  by_cases hx' : eSupportDist x' 𝒳 ≤ δ
  · rw [ciSup_pos hx']
    refine Real.iSup_le (fun P ↦ ?_) hC
    by_cases hP : P ∈ cP
    · rw [ciSup_pos hP]
      refine Real.iSup_le (fun P' ↦ ?_) hC
      by_cases hP' : P' ∈ cP
      · rw [ciSup_pos hP']
        by_cases hEq : ∀ x ∈ 𝒳, D (P x) (P' x) = 0
        · rw [ciSup_pos hEq]
          exact h x' hx' P hP P' hP' hEq
        · simp [hEq, hC]
      · simp [hP', hC]
    · simp [hP, hC]
  · simp [hx', hC]

/-- Generalized nonnegativity of `genExtrapUncertaintyE` whenever `0 ≤ D`. -/
theorem genExtrapUncertaintyE_nonneg {D : Measure 𝓥 → Measure 𝓥 → ℝ}
    (hD : ∀ μ ν, 0 ≤ D μ ν) (cP : Set (Kernel 𝓧 𝓥)) (𝒳 : Set 𝓧) (δ : ℝ≥0∞) :
    0 ≤ genExtrapUncertaintyE D cP 𝒳 δ := by
  rw [genExtrapUncertaintyE_def]
  refine Real.iSup_nonneg fun x' ↦ Real.iSup_nonneg fun _ ↦
    Real.iSup_nonneg fun P ↦ Real.iSup_nonneg fun _ ↦
      Real.iSup_nonneg fun P' ↦ Real.iSup_nonneg fun _ ↦
        Real.iSup_nonneg fun _ ↦ hD (P x') (P' x')

/-- Generalized evaluation bound for `genExtrapUncertaintyE`. -/
theorem metric_le_genExtrapUncertaintyE {D : Measure 𝓥 → Measure 𝓥 → ℝ}
    {cP : Set (Kernel 𝓧 𝓥)} {𝒳 : Set 𝓧} {δ : ℝ≥0∞} {B : ℝ}
    (hB : ∀ P ∈ cP, ∀ P' ∈ cP, ∀ x', D (P x') (P' x') ≤ B)
    {x' : 𝓧} (hx' : eSupportDist x' 𝒳 ≤ δ) {P P' : Kernel 𝓧 𝓥}
    (hP : P ∈ cP) (hP' : P' ∈ cP) (hEq : ∀ x ∈ 𝒳, D (P x) (P' x) = 0) :
    D (P x') (P' x') ≤ genExtrapUncertaintyE D cP 𝒳 δ := by
  rw [genExtrapUncertaintyE_def]
  refine le_trans ?_ (le_ciSup (bddAbove_gen_outer hB) x')
  rw [ciSup_pos hx']
  refine le_trans ?_ (le_ciSup (bddAbove_gen_inner hB x') P)
  rw [ciSup_pos hP]
  have hP'_bdd :
      BddAbove (Set.range fun Q : Kernel 𝓧 𝓥 ↦
        ⨆ (_ : Q ∈ cP) (_ : ∀ x ∈ 𝒳, D (P x) (Q x) = 0), D (P x') (Q x')) := by
    refine ⟨max B 0, ?_⟩
    rintro _ ⟨Q, rfl⟩
    dsimp only
    by_cases hQ : Q ∈ cP
    · rw [ciSup_pos hQ]
      by_cases hEq' : ∀ x ∈ 𝒳, D (P x) (Q x) = 0
      · rw [ciSup_pos hEq']
        exact (hB P hP Q hQ x').trans (le_max_left _ _)
      · simp [hEq']
    · simp [hQ]
  refine le_trans ?_ (le_ciSup hP'_bdd P')
  rw [ciSup_pos hP', ciSup_pos hEq]

/-- Nonnegativity of `extrapUncertaintyE`. -/
lemma extrapUncertaintyE_nonneg (cP : Set (Kernel 𝓧 𝓥)) (𝒳 : Set 𝓧) (δ : ℝ≥0∞) :
    0 ≤ extrapUncertaintyE cP 𝒳 δ :=
  genExtrapUncertaintyE_nonneg tvMetric_nonneg cP 𝒳 δ

/-- Nonnegativity of `extrapUncertainty`. -/
lemma extrapUncertainty_nonneg (cP : Set (Kernel 𝓧 𝓥)) (𝒳 : Set 𝓧) (δ : ℝ) :
    0 ≤ extrapUncertainty cP 𝒳 δ :=
  extrapUncertaintyE_nonneg cP 𝒳 (ENNReal.ofReal δ)

/-- Unit upper bound `extrapUncertaintyE cP 𝒳 δ ≤ 1` for classes of Markov kernels. -/
theorem extrapUncertaintyE_le_one {cP : Set (Kernel 𝓧 𝓥)}
    (hM : ∀ P ∈ cP, IsMarkovKernel P) (𝒳 : Set 𝓧) (δ : ℝ≥0∞) :
    extrapUncertaintyE cP 𝒳 δ ≤ 1 := by
  refine genExtrapUncertaintyE_le_of_forall zero_le_one fun x' _ P hP P' hP' _ ↦ ?_
  have := hM P hP
  have := hM P' hP'
  exact tvMetric_le_one (P x') (P' x')

/-- Unit upper bound `extrapUncertainty cP 𝒳 δ ≤ 1` for classes of Markov kernels. -/
theorem extrapUncertainty_le_one {cP : Set (Kernel 𝓧 𝓥)}
    (hM : ∀ P ∈ cP, IsMarkovKernel P) (𝒳 : Set 𝓧) (δ : ℝ) :
    extrapUncertainty cP 𝒳 δ ≤ 1 :=
  extrapUncertaintyE_le_one hM 𝒳 (ENNReal.ofReal δ)

/-- Upper bound for `extrapUncertaintyE` from uniform TV control. -/
theorem extrapUncertaintyE_le_of_forall {cP : Set (Kernel 𝓧 𝓥)} {𝒳 : Set 𝓧} {δ : ℝ≥0∞}
    {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x', eSupportDist x' 𝒳 ≤ δ →
      ∀ P ∈ cP, ∀ P' ∈ cP, (∀ x ∈ 𝒳, tvMetric (P x) (P' x) = 0) →
        tvMetric (P x') (P' x') ≤ C) :
    extrapUncertaintyE cP 𝒳 δ ≤ C :=
  genExtrapUncertaintyE_le_of_forall hC h

/-- Upper bound for `extrapUncertainty` from uniform TV control. -/
theorem extrapUncertainty_le_of_forall {cP : Set (Kernel 𝓧 𝓥)} {𝒳 : Set 𝓧} {δ : ℝ}
    (hδ : 0 ≤ δ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x', supportDist x' 𝒳 ≤ δ →
      ∀ P ∈ cP, ∀ P' ∈ cP, (∀ x ∈ 𝒳, tvMetric (P x) (P' x) = 0) →
        tvMetric (P x') (P' x') ≤ C) :
    extrapUncertainty cP 𝒳 δ ≤ C := by
  rw [extrapUncertainty_def]
  refine extrapUncertaintyE_le_of_forall hC fun x' hx' P hP P' hP' hEq ↦ ?_
  exact h x' ((eSupportDist_le_ofReal_iff hδ).mp hx') P hP P' hP' hEq

/-- Pointwise evaluation bound `tvMetric (P x') (P' x') ≤ extrapUncertaintyE cP 𝒳 δ`. -/
theorem tvMetric_le_extrapUncertaintyE {cP : Set (Kernel 𝓧 𝓥)}
    (hM : ∀ P ∈ cP, IsMarkovKernel P) {𝒳 : Set 𝓧} {δ : ℝ≥0∞}
    {x' : 𝓧} (hx' : eSupportDist x' 𝒳 ≤ δ) {P P' : Kernel 𝓧 𝓥}
    (hP : P ∈ cP) (hP' : P' ∈ cP) (hEq : ∀ x ∈ 𝒳, tvMetric (P x) (P' x) = 0) :
    tvMetric (P x') (P' x') ≤ extrapUncertaintyE cP 𝒳 δ :=
  metric_le_genExtrapUncertaintyE (fun Q hQ Q' hQ' z ↦ by
    have := hM Q hQ; have := hM Q' hQ'; exact tvMetric_le_one (Q z) (Q' z))
    hx' hP hP' hEq

/-- Pointwise evaluation bound `tvMetric (P x') (P' x') ≤ extrapUncertainty cP 𝒳 δ`. -/
theorem tvMetric_le_extrapUncertainty {cP : Set (Kernel 𝓧 𝓥)}
    (hM : ∀ P ∈ cP, IsMarkovKernel P) {𝒳 : Set 𝓧} {δ : ℝ} (hδ : 0 ≤ δ)
    {x' : 𝓧} (hx' : supportDist x' 𝒳 ≤ δ) {P P' : Kernel 𝓧 𝓥}
    (hP : P ∈ cP) (hP' : P' ∈ cP) (hEq : ∀ x ∈ 𝒳, tvMetric (P x) (P' x) = 0) :
    tvMetric (P x') (P' x') ≤ extrapUncertainty cP 𝒳 δ :=
  tvMetric_le_extrapUncertaintyE hM ((eSupportDist_le_ofReal_iff hδ).mpr hx') hP hP' hEq

/-- Monotonicity of `extrapUncertaintyE` in the extended radius `δ : ℝ≥0∞`. -/
theorem extrapUncertaintyE_mono {cP : Set (Kernel 𝓧 𝓥)}
    (hM : ∀ P ∈ cP, IsMarkovKernel P) (𝒳 : Set 𝓧) {δ₁ δ₂ : ℝ≥0∞} (hδ : δ₁ ≤ δ₂) :
    extrapUncertaintyE cP 𝒳 δ₁ ≤ extrapUncertaintyE cP 𝒳 δ₂ := by
  refine extrapUncertaintyE_le_of_forall (extrapUncertaintyE_nonneg cP 𝒳 δ₂)
    fun x' hx' P hP P' hP' hEq ↦ ?_
  exact tvMetric_le_extrapUncertaintyE hM (hx'.trans hδ) hP hP' hEq

/-- Characterization of `IsExtrapolable cP 𝒳`: agreement on `𝒳` forces agreement everywhere on
`𝓧`. -/
theorem isExtrapolable_iff {cP : Set (Kernel 𝓧 𝓥)}
    (hM : ∀ P ∈ cP, IsMarkovKernel P) (𝒳 : Set 𝓧) :
    IsExtrapolable cP 𝒳 ↔
      ∀ P ∈ cP, ∀ P' ∈ cP, (∀ x ∈ 𝒳, tvMetric (P x) (P' x) = 0) →
        ∀ x', tvMetric (P x') (P' x') = 0 := by
  constructor
  · intro hextrap P hP P' hP' hEq x'
    let δ : ℝ := max 1 (supportDist x' 𝒳)
    have hδ_pos : 0 < δ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hx' : supportDist x' 𝒳 ≤ δ := le_max_right _ _
    have hle := tvMetric_le_extrapUncertainty hM hδ_pos.le hx' hP hP' hEq
    rw [hextrap δ hδ_pos] at hle
    exact le_antisymm hle (tvMetric_nonneg _ _)
  · intro hall δ _
    rw [extrapUncertainty_def]
    refine le_antisymm ?_ (extrapUncertaintyE_nonneg cP 𝒳 _)
    refine extrapUncertaintyE_le_of_forall le_rfl fun x' _ P hP P' hP' hEq ↦ ?_
    exact (hall P hP P' hP' hEq x').le

/-- If `IsExtrapolable cP 𝒳`, then `extrapUncertaintyE cP 𝒳 δ = 0` for all extended radii
`δ : ℝ≥0∞` (including `δ = ⊤`). -/
theorem IsExtrapolable.extrapUncertaintyE_eq_zero {cP : Set (Kernel 𝓧 𝓥)}
    (hM : ∀ P ∈ cP, IsMarkovKernel P) {𝒳 : Set 𝓧}
    (hextrap : IsExtrapolable cP 𝒳) (δ : ℝ≥0∞) :
    extrapUncertaintyE cP 𝒳 δ = 0 := by
  refine le_antisymm ?_ (extrapUncertaintyE_nonneg cP 𝒳 δ)
  refine extrapUncertaintyE_le_of_forall le_rfl fun x' _ P hP P' hP' hEq ↦ ?_
  exact ((isExtrapolable_iff hM 𝒳).mp hextrap P hP P' hP' hEq x').le

/-- Global extrapolation uncertainty $\mathcal{U}_{\mathcal{P}, \mathcal{X}}^{(\infty)} =
\sup_{\bm{X}' \in \mathcal{X}^*} \sup_{P, P'} \mathbb{TV}_{\bm{X}'}(P, P')$
(`prop: basic_extrap` (iv) and `thm: contraction_global_extrap`). -/
noncomputable def globalExtrapUncertainty (cP : Set (Kernel 𝓧 𝓥)) (𝒳 : Set 𝓧) : ℝ :=
  extrapUncertaintyE cP 𝒳 ⊤

/-- Definitional unfolding of `globalExtrapUncertainty`. -/
lemma globalExtrapUncertainty_def (cP : Set (Kernel 𝓧 𝓥)) (𝒳 : Set 𝓧) :
    globalExtrapUncertainty cP 𝒳 = extrapUncertaintyE cP 𝒳 ⊤ := by
  rfl

end ExtrapolationUncertainty

section PerturbedModelsAndAssumptions

variable {𝓧 𝓥 Θ : Type*} [MeasurableSpace 𝓧] [MeasurableSpace 𝓥]

/-- Perturbed predictive kernel `P θ ∘ₖ T` obtained by drawing a perturbed prefix from `T` and
predicting the next token via base model `P θ`. -/
noncomputable def perturbedKernel (P : Θ → Kernel 𝓧 𝓥) (T : Kernel 𝓧 𝓧) (θ : Θ) :
    Kernel 𝓧 𝓥 :=
  P θ ∘ₖ T

/-- Definitional unfolding of `perturbedKernel`. -/
lemma perturbedKernel_def (P : Θ → Kernel 𝓧 𝓥) (T : Kernel 𝓧 𝓧) (θ : Θ) :
    perturbedKernel P T θ = P θ ∘ₖ T := by
  rfl

/-- `perturbedKernel P T θ` is a Markov kernel whenever `P θ` and `T` are Markov kernels. -/
instance instIsMarkovKernelPerturbedKernel (P : Θ → Kernel 𝓧 𝓥) (T : Kernel 𝓧 𝓧)
    (θ : Θ) [IsMarkovKernel (P θ)] [IsMarkovKernel T] :
    IsMarkovKernel (perturbedKernel P T θ) := by
  rw [perturbedKernel_def]
  infer_instance

/-- Measure evaluation of `perturbedKernel P T θ x` via `Measure.bind`. -/
@[simp, grind =]
lemma perturbedKernel_apply (P : Θ → Kernel 𝓧 𝓥) (T : Kernel 𝓧 𝓧) (θ : Θ) (x : 𝓧) :
    perturbedKernel P T θ x = (T x).bind (P θ) := by
  rw [perturbedKernel_def, Kernel.comp_apply]

/-- Measurable-set evaluation of `perturbedKernel P T θ x`. -/
lemma perturbedKernel_apply_set (P : Θ → Kernel 𝓧 𝓥) (T : Kernel 𝓧 𝓧) (θ : Θ) (x : 𝓧)
    {B : Set 𝓥} (hB : MeasurableSet B) :
    perturbedKernel P T θ x B = ∫⁻ y, P θ y B ∂T x := by
  rw [perturbedKernel_def, Kernel.comp_apply' _ _ _ hB]

/-- Real-valued measurable-set evaluation of `perturbedKernel P T θ x` as a Bochner integral. -/
theorem perturbedKernel_real_apply_set (P : Θ → Kernel 𝓧 𝓥) (T : Kernel 𝓧 𝓧) (θ : Θ)
    [IsMarkovKernel (P θ)] (x : 𝓧) {B : Set 𝓥} (hB : MeasurableSet B) :
    (perturbedKernel P T θ x).real B = ∫ y, (P θ y).real B ∂T x := by
  have hmeas : Measurable (fun y ↦ P θ y B) := Kernel.measurable_coe (P θ) hB
  simp_rw [measureReal_def]
  rw [perturbedKernel_apply_set P T θ x hB,
    integral_toReal hmeas.aemeasurable (Filter.Eventually.of_forall fun _ ↦ measure_lt_top _ _)]

/-- Base model class `{ P θ | θ ∈ Θ }`. -/
def baseClass (P : Θ → Kernel 𝓧 𝓥) : Set (Kernel 𝓧 𝓥) :=
  Set.range P

/-- Definitional unfolding of `baseClass`. -/
lemma baseClass_def (P : Θ → Kernel 𝓧 𝓥) : baseClass P = Set.range P := by
  rfl

/-- Membership characterization for `baseClass`. -/
@[simp, grind =]
lemma mem_baseClass_iff (P : Θ → Kernel 𝓧 𝓥) (Q : Kernel 𝓧 𝓥) :
    Q ∈ baseClass P ↔ ∃ θ, P θ = Q := by
  rw [baseClass_def, Set.mem_range]

/-- Markov property for all elements of `baseClass P` when each `P θ` is Markov. -/
lemma isMarkovKernel_of_mem_baseClass {P : Θ → Kernel 𝓧 𝓥} [∀ θ, IsMarkovKernel (P θ)]
    {Q : Kernel 𝓧 𝓥} (hQ : Q ∈ baseClass P) : IsMarkovKernel Q := by
  obtain ⟨θ, rfl⟩ := (mem_baseClass_iff P Q).mp hQ
  infer_instance

/-- Perturbed model class `{ P θ ∘ₖ T | θ ∈ Θ }`. -/
noncomputable def perturbedClass (P : Θ → Kernel 𝓧 𝓥) (T : Kernel 𝓧 𝓧) :
    Set (Kernel 𝓧 𝓥) :=
  Set.range (perturbedKernel P T)

/-- Definitional unfolding of `perturbedClass`. -/
lemma perturbedClass_def (P : Θ → Kernel 𝓧 𝓥) (T : Kernel 𝓧 𝓧) :
    perturbedClass P T = Set.range (perturbedKernel P T) := by
  rfl

/-- Membership characterization for `perturbedClass`. -/
@[simp, grind =]
lemma mem_perturbedClass_iff (P : Θ → Kernel 𝓧 𝓥) (T : Kernel 𝓧 𝓧) (Q : Kernel 𝓧 𝓥) :
    Q ∈ perturbedClass P T ↔ ∃ θ, perturbedKernel P T θ = Q := by
  rw [perturbedClass_def, Set.mem_range]

/-- Markov property for all elements of `perturbedClass P T` when `P θ` and `T` are Markov. -/
lemma isMarkovKernel_of_mem_perturbedClass {P : Θ → Kernel 𝓧 𝓥} {T : Kernel 𝓧 𝓧}
    [∀ θ, IsMarkovKernel (P θ)] [IsMarkovKernel T]
    {Q : Kernel 𝓧 𝓥} (hQ : Q ∈ perturbedClass P T) : IsMarkovKernel Q := by
  obtain ⟨θ, rfl⟩ := (mem_perturbedClass_iff P T Q).mp hQ
  infer_instance

/-- Assumption 1 (Unique Identifiability, `ass: UI`): agreement on `𝒳` of perturbed models
`P θ ∘ₖ T` and `P θ' ∘ₖ T` implies agreement on `𝒳` of the underlying base models `P θ` and
`P θ'`. -/
def AssumpUI (P : Θ → Kernel 𝓧 𝓥) (T : Kernel 𝓧 𝓧) (𝒳 : Set 𝓧) : Prop :=
  ∀ θ θ', (∀ x ∈ 𝒳, tvMetric (perturbedKernel P T θ x) (perturbedKernel P T θ' x) = 0) →
    ∀ x ∈ 𝒳, tvMetric (P θ x) (P θ' x) = 0

/-- Definitional unfolding of `AssumpUI`. -/
lemma assumpUI_def (P : Θ → Kernel 𝓧 𝓥) (T : Kernel 𝓧 𝓧) (𝒳 : Set 𝓧) :
    AssumpUI P T 𝒳 =
      (∀ θ θ', (∀ x ∈ 𝒳, tvMetric (perturbedKernel P T θ x) (perturbedKernel P T θ' x) = 0) →
        ∀ x ∈ 𝒳, tvMetric (P θ x) (P θ' x) = 0) := by
  rfl

/-- Characterization of `AssumpUI`. -/
@[simp, grind =]
lemma assumpUI_iff (P : Θ → Kernel 𝓧 𝓥) (T : Kernel 𝓧 𝓧) (𝒳 : Set 𝓧) :
    AssumpUI P T 𝒳 ↔
      ∀ θ θ', (∀ x ∈ 𝒳, tvMetric (perturbedKernel P T θ x) (perturbedKernel P T θ' x) = 0) →
        ∀ x ∈ 𝒳, tvMetric (P θ x) (P θ' x) = 0 := by
  rfl

/-- Assumption 2 (Sufficient Perturbation for `T`, `ass: SP_perturb`) at radius `δ`. -/
def AssumpSPPerturb [PseudoMetricSpace 𝓧] (T : Kernel 𝓧 𝓧) (𝒳 : Set 𝓧) (δ : ℝ) : Prop :=
  ∀ x', supportDist x' 𝒳 ≤ δ → ∃ x₀ ∈ 𝒳, T x' = T x₀

/-- Definitional unfolding of `AssumpSPPerturb`. -/
lemma assumpSPPerturb_def [PseudoMetricSpace 𝓧] (T : Kernel 𝓧 𝓧) (𝒳 : Set 𝓧) (δ : ℝ) :
    AssumpSPPerturb T 𝒳 δ = (∀ x', supportDist x' 𝒳 ≤ δ → ∃ x₀ ∈ 𝒳, T x' = T x₀) := by
  rfl

/-- Characterization of `AssumpSPPerturb`. -/
@[simp, grind =]
lemma assumpSPPerturb_iff [PseudoMetricSpace 𝓧] (T : Kernel 𝓧 𝓧) (𝒳 : Set 𝓧) (δ : ℝ) :
    AssumpSPPerturb T 𝒳 δ ↔ ∀ x', supportDist x' 𝒳 ≤ δ → ∃ x₀ ∈ 𝒳, T x' = T x₀ := by
  rfl

/-- Assumption S3 (Shared-witness sufficient perturbation, `ass: SP`, proof interpretation):
for every `δ > 0` and `x'` within distance `δ` of `𝒳`, there is a single `x₀ ∈ 𝒳` such that
every perturbation kernel `T θ` satisfies `T θ x' = T θ x₀`. -/
def AssumpSPShared [PseudoMetricSpace 𝓧] (T : Θ → Kernel 𝓧 𝓧) (𝒳 : Set 𝓧) : Prop :=
  ∀ δ > 0, ∀ x', supportDist x' 𝒳 ≤ δ → ∃ x₀ ∈ 𝒳, ∀ θ, T θ x' = T θ x₀

/-- Definitional unfolding of `AssumpSPShared`. -/
lemma assumpSPShared_def [PseudoMetricSpace 𝓧] (T : Θ → Kernel 𝓧 𝓧) (𝒳 : Set 𝓧) :
    AssumpSPShared T 𝒳 =
      (∀ δ > 0, ∀ x', supportDist x' 𝒳 ≤ δ → ∃ x₀ ∈ 𝒳, ∀ θ, T θ x' = T θ x₀) := by
  rfl

/-- Characterization of `AssumpSPShared`. -/
@[simp, grind =]
lemma assumpSPShared_iff [PseudoMetricSpace 𝓧] (T : Θ → Kernel 𝓧 𝓧) (𝒳 : Set 𝓧) :
    AssumpSPShared T 𝒳 ↔
      ∀ δ > 0, ∀ x', supportDist x' 𝒳 ≤ δ → ∃ x₀ ∈ 𝒳, ∀ θ, T θ x' = T θ x₀ := by
  rfl

/-- Literal per-model quantifier reading of Assumption S3 (`ass: SP`), allowing `x₀ ∈ 𝒳` to
depend on `θ`. -/
def AssumpSPLiteral [PseudoMetricSpace 𝓧] (T : Θ → Kernel 𝓧 𝓧) (𝒳 : Set 𝓧) : Prop :=
  ∀ δ > 0, ∀ x', supportDist x' 𝒳 ≤ δ → ∀ θ, ∃ x₀ ∈ 𝒳, T θ x' = T θ x₀

/-- Definitional unfolding of `AssumpSPLiteral`. -/
lemma assumpSPLiteral_def [PseudoMetricSpace 𝓧] (T : Θ → Kernel 𝓧 𝓧) (𝒳 : Set 𝓧) :
    AssumpSPLiteral T 𝒳 =
      (∀ δ > 0, ∀ x', supportDist x' 𝒳 ≤ δ → ∀ θ, ∃ x₀ ∈ 𝒳, T θ x' = T θ x₀) := by
  rfl

/-- Characterization of `AssumpSPLiteral`. -/
@[simp, grind =]
lemma assumpSPLiteral_iff [PseudoMetricSpace 𝓧] (T : Θ → Kernel 𝓧 𝓧) (𝒳 : Set 𝓧) :
    AssumpSPLiteral T 𝒳 ↔
      ∀ δ > 0, ∀ x', supportDist x' 𝒳 ≤ δ → ∀ θ, ∃ x₀ ∈ 𝒳, T θ x' = T θ x₀ := by
  rfl

end PerturbedModelsAndAssumptions

section PerturbationCostPoint

variable {𝓧 𝓥 Θ : Type*} [MeasurableSpace 𝓧] [MeasurableSpace 𝓥]

/-- Pointwise inner structural crash cost at perturbed sequence `y : 𝓧` in `eqn: def_SCE`.
Uses subtype `iInf` over base pairs `(θ₀, θ₀')` agreeing on `𝒳` to guard against real `sInf`
totalization. -/
noncomputable def perturbationCostPoint (P : Θ → Kernel 𝓧 𝓥) (T : Kernel 𝓧 𝓧)
    [∀ θ, IsMarkovKernel (P θ)] (𝒳 : Set 𝓧) (y : 𝓧) : ℝ :=
  ⨆ (θ : Θ) (θ' : Θ)
    (_ : ∀ x ∈ 𝒳, tvMetric (perturbedKernel P T θ x) (perturbedKernel P T θ' x) = 0),
    ⨅ p : {p : Θ × Θ // ∀ x ∈ 𝒳, tvMetric (P p.1 x) (P p.2 x) = 0},
      signedTvDist ((P θ y).toSignedMeasure - (P p.1.1 y).toSignedMeasure)
        ((P θ' y).toSignedMeasure - (P p.1.2 y).toSignedMeasure)

/-- Definitional unfolding of `perturbationCostPoint`. -/
lemma perturbationCostPoint_def (P : Θ → Kernel 𝓧 𝓥) (T : Kernel 𝓧 𝓧)
    [∀ θ, IsMarkovKernel (P θ)] (𝒳 : Set 𝓧) (y : 𝓧) :
    perturbationCostPoint P T 𝒳 y =
      ⨆ (θ : Θ) (θ' : Θ)
        (_ : ∀ x ∈ 𝒳, tvMetric (perturbedKernel P T θ x) (perturbedKernel P T θ' x) = 0),
        ⨅ p : {p : Θ × Θ // ∀ x ∈ 𝒳, tvMetric (P p.1 x) (P p.2 x) = 0},
          signedTvDist ((P θ y).toSignedMeasure - (P p.1.1 y).toSignedMeasure)
            ((P θ' y).toSignedMeasure - (P p.1.2 y).toSignedMeasure) := by
  rfl

private lemma iInf_signedTvDist_nonneg (P : Θ → Kernel 𝓧 𝓥) [∀ θ, IsMarkovKernel (P θ)]
    (𝒳 : Set 𝓧) (θ θ' : Θ) (y : 𝓧) :
    0 ≤
      ⨅ p : {p : Θ × Θ // ∀ x ∈ 𝒳, tvMetric (P p.1 x) (P p.2 x) = 0},
        signedTvDist ((P θ y).toSignedMeasure - (P p.1.1 y).toSignedMeasure)
          ((P θ' y).toSignedMeasure - (P p.1.2 y).toSignedMeasure) :=
  Real.iInf_nonneg fun _ ↦ signedTvDist_nonneg _ _

private lemma iInf_signedTvDist_le_two (P : Θ → Kernel 𝓧 𝓥) [∀ θ, IsMarkovKernel (P θ)]
    (𝒳 : Set 𝓧) (θ θ' : Θ) (y : 𝓧) :
    (⨅ p : {p : Θ × Θ // ∀ x ∈ 𝒳, tvMetric (P p.1 x) (P p.2 x) = 0},
      signedTvDist ((P θ y).toSignedMeasure - (P p.1.1 y).toSignedMeasure)
        ((P θ' y).toSignedMeasure - (P p.1.2 y).toSignedMeasure)) ≤ 2 := by
  have hbdd :
      BddBelow (Set.range fun p : {p : Θ × Θ // ∀ x ∈ 𝒳, tvMetric (P p.1 x) (P p.2 x) = 0} ↦
        signedTvDist ((P θ y).toSignedMeasure - (P p.1.1 y).toSignedMeasure)
          ((P θ' y).toSignedMeasure - (P p.1.2 y).toSignedMeasure)) :=
    ⟨0, by rintro _ ⟨p, rfl⟩; exact signedTvDist_nonneg _ _⟩
  let p₀ : {p : Θ × Θ // ∀ x ∈ 𝒳, tvMetric (P p.1 x) (P p.2 x) = 0} :=
    ⟨(θ, θ), fun x _ ↦ tvMetric_self _⟩
  exact (ciInf_le hbdd p₀).trans (signedTvDist_sub_le_two _ _ _ _)

/-- Nonnegativity of `perturbationCostPoint`. -/
lemma perturbationCostPoint_nonneg (P : Θ → Kernel 𝓧 𝓥) (T : Kernel 𝓧 𝓧)
    [∀ θ, IsMarkovKernel (P θ)] (𝒳 : Set 𝓧) (y : 𝓧) :
    0 ≤ perturbationCostPoint P T 𝒳 y := by
  rw [perturbationCostPoint_def]
  exact Real.iSup_nonneg fun _ ↦ Real.iSup_nonneg fun _ ↦ Real.iSup_nonneg fun _ ↦
    iInf_signedTvDist_nonneg P 𝒳 _ _ y

/-- Uniform upper bound `perturbationCostPoint P T 𝒳 y ≤ 2` for Markov base models. -/
theorem perturbationCostPoint_le_two (P : Θ → Kernel 𝓧 𝓥) (T : Kernel 𝓧 𝓧)
    [∀ θ, IsMarkovKernel (P θ)] (𝒳 : Set 𝓧) (y : 𝓧) :
    perturbationCostPoint P T 𝒳 y ≤ 2 := by
  rw [perturbationCostPoint_def]
  refine Real.iSup_le (fun θ ↦ Real.iSup_le (fun θ' ↦ ?_) (by norm_num)) (by norm_num)
  by_cases h : ∀ x ∈ 𝒳, tvMetric (perturbedKernel P T θ x) (perturbedKernel P T θ' x) = 0
  · rw [ciSup_pos h]
    exact iInf_signedTvDist_le_two P 𝒳 θ θ' y
  · simp [-perturbedKernel_apply, h]

/-- Pointwise inner bound: for any pair `(θ, θ')` agreeing on `𝒳` under `T` and any `y`, the
infimum over agreeing base pairs `(θ₀, θ₀')` is bounded by `perturbationCostPoint P T 𝒳 y`. -/
theorem iInf_signedTvDist_le_perturbationCostPoint (P : Θ → Kernel 𝓧 𝓥)
    (T : Kernel 𝓧 𝓧) [∀ θ, IsMarkovKernel (P θ)] (𝒳 : Set 𝓧) (y : 𝓧)
    {θ θ' : Θ}
    (hEq : ∀ x ∈ 𝒳, tvMetric (perturbedKernel P T θ x) (perturbedKernel P T θ' x) = 0) :
    (⨅ p : {p : Θ × Θ // ∀ x ∈ 𝒳, tvMetric (P p.1 x) (P p.2 x) = 0},
      signedTvDist ((P θ y).toSignedMeasure - (P p.1.1 y).toSignedMeasure)
        ((P θ' y).toSignedMeasure - (P p.1.2 y).toSignedMeasure)) ≤
      perturbationCostPoint P T 𝒳 y := by
  have hbdd₁ :
      BddAbove (Set.range fun γ : Θ ↦
        ⨆ (γ' : Θ)
          (_ : ∀ x ∈ 𝒳, tvMetric (perturbedKernel P T γ x) (perturbedKernel P T γ' x) = 0),
          ⨅ p : {p : Θ × Θ // ∀ x ∈ 𝒳, tvMetric (P p.1 x) (P p.2 x) = 0},
            signedTvDist ((P γ y).toSignedMeasure - (P p.1.1 y).toSignedMeasure)
              ((P γ' y).toSignedMeasure - (P p.1.2 y).toSignedMeasure)) := by
    refine ⟨2, ?_⟩
    rintro _ ⟨γ, rfl⟩
    dsimp only
    refine Real.iSup_le (fun γ' ↦ ?_) (by norm_num)
    by_cases h : ∀ x ∈ 𝒳, tvMetric (perturbedKernel P T γ x) (perturbedKernel P T γ' x) = 0
    · rw [ciSup_pos h]; exact iInf_signedTvDist_le_two P 𝒳 γ γ' y
    · simp [-perturbedKernel_apply, h]
  have hbdd₂ :
      BddAbove (Set.range fun γ' : Θ ↦
        ⨆ (_ : ∀ x ∈ 𝒳, tvMetric (perturbedKernel P T θ x) (perturbedKernel P T γ' x) = 0),
          ⨅ p : {p : Θ × Θ // ∀ x ∈ 𝒳, tvMetric (P p.1 x) (P p.2 x) = 0},
            signedTvDist ((P θ y).toSignedMeasure - (P p.1.1 y).toSignedMeasure)
              ((P γ' y).toSignedMeasure - (P p.1.2 y).toSignedMeasure)) := by
    refine ⟨2, ?_⟩
    rintro _ ⟨γ', rfl⟩
    dsimp only
    by_cases h : ∀ x ∈ 𝒳, tvMetric (perturbedKernel P T θ x) (perturbedKernel P T γ' x) = 0
    · rw [ciSup_pos h]; exact iInf_signedTvDist_le_two P 𝒳 θ γ' y
    · simp [-perturbedKernel_apply, h]
  rw [perturbationCostPoint_def]
  refine le_trans ?_ (le_ciSup hbdd₁ θ)
  refine le_trans ?_ (le_ciSup hbdd₂ θ')
  rw [ciSup_pos hEq]

end PerturbationCostPoint

section PerturbationQuantities

variable {𝓧 𝓥 Θ : Type*} [MeasurableSpace 𝓧] [PseudoMetricSpace 𝓧] [MeasurableSpace 𝓥]

/-- Worst-case best-approximation TV modulus of perturbation `T` on the `δ`-neighborhood of `𝒳`:
$\eta_T(\delta) = \sup_{d(x', \mathcal{X}) \le \delta} \inf_{x \in \mathcal{X}}
\mathrm{TV}(T(\cdot|x), T(\cdot|x'))$. Uses a subtype infimum over `x : 𝒳` to prevent real `sInf`
totalization on `x ∉ 𝒳`. -/
noncomputable def etaT (T : Kernel 𝓧 𝓧) (𝒳 : Set 𝓧) (δ : ℝ) : ℝ :=
  ⨆ (x' : 𝓧) (_ : supportDist x' 𝒳 ≤ δ), ⨅ x : 𝒳, tvMetric (T x.1) (T x')

/-- Definitional unfolding of `etaT`. -/
lemma etaT_def (T : Kernel 𝓧 𝓧) (𝒳 : Set 𝓧) (δ : ℝ) :
    etaT T 𝒳 δ =
      ⨆ (x' : 𝓧) (_ : supportDist x' 𝒳 ≤ δ), ⨅ x : 𝒳, tvMetric (T x.1) (T x') := by
  rfl

omit [PseudoMetricSpace 𝓧] in
private lemma iInf_tvMetric_nonneg (T : Kernel 𝓧 𝓧) (𝒳 : Set 𝓧) (x' : 𝓧) :
    0 ≤ ⨅ x : 𝒳, tvMetric (T x.1) (T x') :=
  Real.iInf_nonneg fun x ↦ tvMetric_nonneg (T x.1) (T x')

omit [PseudoMetricSpace 𝓧] in
private lemma iInf_tvMetric_le_one (T : Kernel 𝓧 𝓧) [IsMarkovKernel T]
    {𝒳 : Set 𝓧} (h𝒳 : 𝒳.Nonempty) (x' : 𝓧) :
    (⨅ x : 𝒳, tvMetric (T x.1) (T x')) ≤ 1 := by
  obtain ⟨x₀, hx₀⟩ := h𝒳
  have hbdd : BddBelow (Set.range fun x : 𝒳 ↦ tvMetric (T x.1) (T x')) :=
    ⟨0, by rintro _ ⟨x, rfl⟩; exact tvMetric_nonneg _ _⟩
  exact (ciInf_le hbdd ⟨x₀, hx₀⟩).trans (tvMetric_le_one _ _)

/-- Nonnegativity of `etaT`. -/
lemma etaT_nonneg (T : Kernel 𝓧 𝓧) (𝒳 : Set 𝓧) (δ : ℝ) : 0 ≤ etaT T 𝒳 δ := by
  rw [etaT_def]
  exact Real.iSup_nonneg fun x' ↦ Real.iSup_nonneg fun _ ↦ iInf_tvMetric_nonneg T 𝒳 x'

/-- Unit upper bound `etaT T 𝒳 δ ≤ 1` when `𝒳.Nonempty` and `T` is Markov. -/
theorem etaT_le_one (T : Kernel 𝓧 𝓧) [IsMarkovKernel T] {𝒳 : Set 𝓧} (h𝒳 : 𝒳.Nonempty)
    (δ : ℝ) : etaT T 𝒳 δ ≤ 1 := by
  rw [etaT_def]
  refine Real.iSup_le (fun x' ↦ ?_) zero_le_one
  by_cases hx' : supportDist x' 𝒳 ≤ δ
  · rw [ciSup_pos hx']
    exact iInf_tvMetric_le_one T h𝒳 x'
  · simp [hx']

/-- Pointwise bound `⨅ x : 𝒳, tvMetric (T x.1) (T x') ≤ etaT T 𝒳 δ` when `supportDist x' 𝒳 ≤ δ`
and `𝒳.Nonempty`. -/
theorem iInf_tvMetric_le_etaT (T : Kernel 𝓧 𝓧) [IsMarkovKernel T] {𝒳 : Set 𝓧}
    (h𝒳 : 𝒳.Nonempty) {δ : ℝ} {x' : 𝓧} (hx' : supportDist x' 𝒳 ≤ δ) :
    (⨅ x : 𝒳, tvMetric (T x.1) (T x')) ≤ etaT T 𝒳 δ := by
  have hbdd : BddAbove (Set.range fun z : 𝓧 ↦
      ⨆ (_ : supportDist z 𝒳 ≤ δ), ⨅ x : 𝒳, tvMetric (T x.1) (T z)) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨z, rfl⟩
    dsimp only
    by_cases hz : supportDist z 𝒳 ≤ δ
    · rw [ciSup_pos hz]
      exact iInf_tvMetric_le_one T h𝒳 z
    · simp [hz]
  rw [etaT_def]
  refine le_trans ?_ (le_ciSup hbdd x')
  rw [ciSup_pos hx']

/-- Essential radius of a measure `μ : Measure 𝓧` around `𝒳 : Set 𝓧` in `ℝ≥0∞`, agreeing with
`⨆ y ∈ {y | 0 < μ {y}}, eSupportDist y 𝒳` on countable discrete spaces and avoiding real
unboundedness defaults. -/
noncomputable def essSupRadius (μ : Measure 𝓧) (𝒳 : Set 𝓧) : ℝ≥0∞ :=
  ⨅ S : {S : Set 𝓧 // μ Sᶜ = 0}, ⨆ (y : 𝓧) (_ : y ∈ S.1), eSupportDist y 𝒳

/-- Definitional unfolding of `essSupRadius`. -/
lemma essSupRadius_def (μ : Measure 𝓧) (𝒳 : Set 𝓧) :
    essSupRadius μ 𝒳 =
      ⨅ S : {S : Set 𝓧 // μ Sᶜ = 0}, ⨆ (y : 𝓧) (_ : y ∈ S.1), eSupportDist y 𝒳 := by
  rfl

/-- Upper bound on `essSupRadius` from a `μ`-full set `S` (`μ Sᶜ = 0`). -/
lemma essSupRadius_le_of_ae_full {μ : Measure 𝓧} {𝒳 : Set 𝓧} {S : Set 𝓧} (hS : μ Sᶜ = 0)
    {R : ℝ≥0∞} (hR : ∀ y ∈ S, eSupportDist y 𝒳 ≤ R) :
    essSupRadius μ 𝒳 ≤ R := by
  rw [essSupRadius_def]
  exact iInf_le_of_le ⟨S, hS⟩ (iSup₂_le hR)

/-- Attainment of `essSupRadius`: there exists a set `S` with `μ Sᶜ = 0` on which
`eSupportDist y 𝒳 ≤ essSupRadius μ 𝒳` pointwise. -/
theorem exists_ae_full_le_essSupRadius (μ : Measure 𝓧) (𝒳 : Set 𝓧) :
    ∃ S : Set 𝓧, μ Sᶜ = 0 ∧ ∀ y ∈ S, eSupportDist y 𝒳 ≤ essSupRadius μ 𝒳 := by
  set R := essSupRadius μ 𝒳 with hR_def
  by_cases htop : R = ⊤
  · exact ⟨Set.univ, by simp, fun _ _ ↦ htop ▸ le_top⟩
  · have hstep : ∀ n : ℕ, ∃ S : Set 𝓧, μ Sᶜ = 0 ∧
        ∀ y ∈ S, eSupportDist y 𝒳 ≤ R + (2⁻¹ : ℝ≥0∞) ^ n := by
      intro n
      have hpos : (0 : ℝ≥0∞) < (2⁻¹ : ℝ≥0∞) ^ n := ENNReal.pow_pos (by simp) _
      have hlt : R < R + (2⁻¹ : ℝ≥0∞) ^ n := ENNReal.lt_add_right htop hpos.ne'
      rw [hR_def, essSupRadius_def] at hlt
      obtain ⟨⟨S, hS⟩, hSup⟩ := iInf_lt_iff.mp hlt
      refine ⟨S, hS, fun y hy ↦ ?_⟩
      exact (le_iSup₂ (f := fun y (_ : y ∈ S) ↦ eSupportDist y 𝒳) y hy).trans hSup.le
    choose S hS_null hS_le using hstep
    refine ⟨⋂ n : ℕ, S n, ?_, fun y hy ↦ ?_⟩
    · have hcompl : (⋂ n : ℕ, S n)ᶜ = ⋃ n : ℕ, (S n)ᶜ := Set.compl_iInter S
      rw [hcompl]
      exact measure_iUnion_null hS_null
    · rw [Set.mem_iInter] at hy
      have hle : ∀ n : ℕ, eSupportDist y 𝒳 ≤ R + (2⁻¹ : ℝ≥0∞) ^ n := fun n ↦ hS_le n y (hy n)
      exact ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ by
        obtain ⟨n, hn⟩ : ∃ n : ℕ, (2⁻¹ : ℝ≥0∞) ^ n ≤ ε := by
          have htend : Filter.Tendsto (fun n : ℕ ↦ (2⁻¹ : ℝ≥0∞) ^ n) Filter.atTop (nhds 0) :=
            ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
          exact (htend.eventually (ge_mem_nhds (ENNReal.coe_pos.mpr hε))).exists
        exact (hle n).trans (add_le_add_right hn R)

/-- On a countable space, `essSupRadius μ 𝒳` equals the supremum over atoms `{y | 0 < μ {y}}`.
-/
theorem essSupRadius_eq_countable [Countable 𝓧] (μ : Measure 𝓧) (𝒳 : Set 𝓧) :
    essSupRadius μ 𝒳 = ⨆ (y : 𝓧) (_ : 0 < μ {y}), eSupportDist y 𝒳 := by
  apply le_antisymm
  · refine essSupRadius_le_of_ae_full (S := {y : 𝓧 | 0 < μ {y}}) ?_ fun y hy ↦ ?_
    · have hc : ({y : 𝓧 | 0 < μ {y}})ᶜ = ⋃ y ∈ {y : 𝓧 | μ {y} = 0}, ({y} : Set 𝓧) := by
        ext y
        simp [pos_iff_ne_zero]
      rw [hc]
      exact (MeasureTheory.measure_biUnion_null_iff (Set.to_countable _)).mpr fun y hy ↦ hy
    · exact (le_iSup (fun _ : 0 < μ {y} ↦ eSupportDist y 𝒳) hy).trans
        (le_iSup (fun z ↦ ⨆ (_ : 0 < μ {z}), eSupportDist z 𝒳) y)
  · refine iSup₂_le fun y hy ↦ ?_
    obtain ⟨S, hS_null, hS_le⟩ := exists_ae_full_le_essSupRadius μ 𝒳
    have hyS : y ∈ S := by
      by_contra hny
      have hle : μ {y} ≤ μ Sᶜ := measure_mono (Set.singleton_subset_iff.mpr hny)
      rw [hS_null] at hle
      exact hy.not_ge hle
    exact hS_le y hyS

/-- Extended support radius $\rho_T(\delta) \in [0, \infty]$ of perturbed sequences around `𝒳`. -/
noncomputable def rhoTE (T : Kernel 𝓧 𝓧) (𝒳 : Set 𝓧) (δ : ℝ) : ℝ≥0∞ :=
  ⨆ (x' : 𝓧) (_ : supportDist x' 𝒳 ≤ δ), essSupRadius (T x') 𝒳

/-- Definitional unfolding of `rhoTE`. -/
lemma rhoTE_def (T : Kernel 𝓧 𝓧) (𝒳 : Set 𝓧) (δ : ℝ) :
    rhoTE T 𝒳 δ = ⨆ (x' : 𝓧) (_ : supportDist x' 𝒳 ≤ δ), essSupRadius (T x') 𝒳 := by
  rfl

/-- Real-valued support radius `rhoT T 𝒳 δ = (rhoTE T 𝒳 δ).toReal`. -/
noncomputable def rhoT (T : Kernel 𝓧 𝓧) (𝒳 : Set 𝓧) (δ : ℝ) : ℝ :=
  (rhoTE T 𝒳 δ).toReal

/-- Definitional unfolding of `rhoT`. -/
lemma rhoT_def (T : Kernel 𝓧 𝓧) (𝒳 : Set 𝓧) (δ : ℝ) :
    rhoT T 𝒳 δ = (rhoTE T 𝒳 δ).toReal := by
  rfl

/-- For every `x'` with `supportDist x' 𝒳 ≤ δ`, there exists a `T x'`-full set `S` on which
`eSupportDist y 𝒳 ≤ rhoTE T 𝒳 δ`. -/
theorem exists_ae_full_le_rhoTE (T : Kernel 𝓧 𝓧) (𝒳 : Set 𝓧) {δ : ℝ} {x' : 𝓧}
    (hx' : supportDist x' 𝒳 ≤ δ) :
    ∃ S : Set 𝓧, T x' Sᶜ = 0 ∧ ∀ y ∈ S, eSupportDist y 𝒳 ≤ rhoTE T 𝒳 δ := by
  obtain ⟨S, hS_null, hS_le⟩ := exists_ae_full_le_essSupRadius (T x') 𝒳
  refine ⟨S, hS_null, fun y hy ↦ (hS_le y hy).trans ?_⟩
  rw [rhoTE_def]
  exact (le_iSup (fun _ : supportDist x' 𝒳 ≤ δ ↦ essSupRadius (T x') 𝒳) hx').trans
    (le_iSup (fun z ↦ ⨆ (_ : supportDist z 𝒳 ≤ δ), essSupRadius (T z) 𝒳) x')

/-- Countable-space specialization of `rhoTE` matching `⨆ x', ⨆ y (0 < T x' {y}), ...`. -/
theorem rhoTE_eq_countable [Countable 𝓧] (T : Kernel 𝓧 𝓧) (𝒳 : Set 𝓧) (δ : ℝ) :
    rhoTE T 𝒳 δ =
      ⨆ (x' : 𝓧) (_ : supportDist x' 𝒳 ≤ δ),
        ⨆ (y : 𝓧) (_ : 0 < T x' {y}), eSupportDist y 𝒳 := by
  simp only [rhoTE_def, essSupRadius_eq_countable]

/-- Structural crash error / perturbation cost $\mathcal{E}_{T, \mathcal{P}^{\text{base}}, \delta}$
(`eqn: def_SCE`), using a subtype `iInf` over `T x'`-full sets `S` (coinciding with
`{y | 0 < T x' {y}}` on countable discrete spaces and remaining non-vacuous on continuous
spaces). -/
noncomputable def perturbationCost (P : Θ → Kernel 𝓧 𝓥) (T : Kernel 𝓧 𝓧)
    [∀ θ, IsMarkovKernel (P θ)] (𝒳 : Set 𝓧) (δ : ℝ) : ℝ :=
  ⨆ (x' : 𝓧) (_ : supportDist x' 𝒳 ≤ δ),
    ⨅ S : {S : Set 𝓧 // T x' Sᶜ = 0}, ⨆ (y : 𝓧) (_ : y ∈ S.1), perturbationCostPoint P T 𝒳 y

/-- Definitional unfolding of `perturbationCost`. -/
lemma perturbationCost_def (P : Θ → Kernel 𝓧 𝓥) (T : Kernel 𝓧 𝓧)
    [∀ θ, IsMarkovKernel (P θ)] (𝒳 : Set 𝓧) (δ : ℝ) :
    perturbationCost P T 𝒳 δ =
      ⨆ (x' : 𝓧) (_ : supportDist x' 𝒳 ≤ δ),
        ⨅ S : {S : Set 𝓧 // T x' Sᶜ = 0},
          ⨆ (y : 𝓧) (_ : y ∈ S.1), perturbationCostPoint P T 𝒳 y := by
  rfl

omit [PseudoMetricSpace 𝓧] in
private lemma iSup_costPoint_nonneg (P : Θ → Kernel 𝓧 𝓥) (T : Kernel 𝓧 𝓧)
    [∀ θ, IsMarkovKernel (P θ)] (𝒳 : Set 𝓧) (S : Set 𝓧) :
    0 ≤ ⨆ (y : 𝓧) (_ : y ∈ S), perturbationCostPoint P T 𝒳 y := by
  refine Real.iSup_nonneg fun y ↦ ?_
  by_cases hy : y ∈ S
  · rw [ciSup_pos hy]; exact perturbationCostPoint_nonneg P T 𝒳 y
  · simp [hy]

omit [PseudoMetricSpace 𝓧] in
private lemma iSup_costPoint_le_two (P : Θ → Kernel 𝓧 𝓥) (T : Kernel 𝓧 𝓧)
    [∀ θ, IsMarkovKernel (P θ)] (𝒳 : Set 𝓧) (S : Set 𝓧) :
    (⨆ (y : 𝓧) (_ : y ∈ S), perturbationCostPoint P T 𝒳 y) ≤ 2 := by
  refine Real.iSup_le (fun y ↦ ?_) (by norm_num)
  by_cases hy : y ∈ S
  · rw [ciSup_pos hy]; exact perturbationCostPoint_le_two P T 𝒳 y
  · simp [hy]

omit [PseudoMetricSpace 𝓧] in
private lemma iInf_iSup_costPoint_nonneg (P : Θ → Kernel 𝓧 𝓥) (T : Kernel 𝓧 𝓧)
    [∀ θ, IsMarkovKernel (P θ)] (𝒳 : Set 𝓧) (x' : 𝓧) :
    0 ≤
      ⨅ S : {S : Set 𝓧 // T x' Sᶜ = 0},
        ⨆ (y : 𝓧) (_ : y ∈ S.1), perturbationCostPoint P T 𝒳 y :=
  Real.iInf_nonneg fun S ↦ iSup_costPoint_nonneg P T 𝒳 S.1

/-- Nonnegativity of `perturbationCost`. -/
lemma perturbationCost_nonneg (P : Θ → Kernel 𝓧 𝓥) (T : Kernel 𝓧 𝓧)
    [∀ θ, IsMarkovKernel (P θ)] (𝒳 : Set 𝓧) (δ : ℝ) :
    0 ≤ perturbationCost P T 𝒳 δ := by
  rw [perturbationCost_def]
  exact Real.iSup_nonneg fun x' ↦ Real.iSup_nonneg fun _ ↦ iInf_iSup_costPoint_nonneg P T 𝒳 x'

/-- Uniform upper bound `perturbationCost P T 𝒳 δ ≤ 2` for Markov base models. -/
theorem perturbationCost_le_two (P : Θ → Kernel 𝓧 𝓥) (T : Kernel 𝓧 𝓧)
    [∀ θ, IsMarkovKernel (P θ)] (𝒳 : Set 𝓧) (δ : ℝ) :
    perturbationCost P T 𝒳 δ ≤ 2 := by
  rw [perturbationCost_def]
  refine Real.iSup_le (fun x' ↦ ?_) (by norm_num)
  by_cases hx' : supportDist x' 𝒳 ≤ δ
  · rw [ciSup_pos hx']
    have hbdd :
        BddBelow (Set.range fun S : {S : Set 𝓧 // T x' Sᶜ = 0} ↦
          ⨆ (y : 𝓧) (_ : y ∈ S.1), perturbationCostPoint P T 𝒳 y) :=
      ⟨0, by rintro _ ⟨S, rfl⟩; exact iSup_costPoint_nonneg P T 𝒳 S.1⟩
    exact (ciInf_le hbdd ⟨Set.univ, by simp⟩).trans (iSup_costPoint_le_two P T 𝒳 Set.univ)
  · simp [hx']

/-- Attainment of `perturbationCost`: for `[∀ θ, IsMarkovKernel (P θ)]` and any `x'` with
`supportDist x' 𝒳 ≤ δ`, there exists a `T x'`-full set `S` on which `perturbationCostPoint` is
bounded above by `perturbationCost P T 𝒳 δ`. -/
theorem exists_ae_full_le_perturbationCost (P : Θ → Kernel 𝓧 𝓥) (T : Kernel 𝓧 𝓧)
    [∀ θ, IsMarkovKernel (P θ)] (𝒳 : Set 𝓧) {δ : ℝ} {x' : 𝓧}
    (hx' : supportDist x' 𝒳 ≤ δ) :
    ∃ S : Set 𝓧, T x' Sᶜ = 0 ∧
      ∀ y ∈ S, perturbationCostPoint P T 𝒳 y ≤ perturbationCost P T 𝒳 δ := by
  set L :=
    ⨅ S : {S : Set 𝓧 // T x' Sᶜ = 0},
      ⨆ (y : 𝓧) (_ : y ∈ S.1), perturbationCostPoint P T 𝒳 y with hL_def
  have hL_le : L ≤ perturbationCost P T 𝒳 δ := by
    have hbdd :
        BddAbove (Set.range fun z : 𝓧 ↦
          ⨆ (_ : supportDist z 𝒳 ≤ δ),
            ⨅ S : {S : Set 𝓧 // T z Sᶜ = 0},
              ⨆ (y : 𝓧) (_ : y ∈ S.1), perturbationCostPoint P T 𝒳 y) := by
      refine ⟨2, ?_⟩
      rintro _ ⟨z, rfl⟩
      dsimp only
      by_cases hz : supportDist z 𝒳 ≤ δ
      · rw [ciSup_pos hz]
        have hbddS :
            BddBelow (Set.range fun S : {S : Set 𝓧 // T z Sᶜ = 0} ↦
              ⨆ (y : 𝓧) (_ : y ∈ S.1), perturbationCostPoint P T 𝒳 y) :=
          ⟨0, by rintro _ ⟨S, rfl⟩; exact iSup_costPoint_nonneg P T 𝒳 S.1⟩
        exact (ciInf_le hbddS ⟨Set.univ, by simp⟩).trans (iSup_costPoint_le_two P T 𝒳 Set.univ)
      · simp [hz]
    rw [perturbationCost_def]
    refine le_trans ?_ (le_ciSup hbdd x')
    rw [ciSup_pos hx']
  have hbddL :
      BddBelow (Set.range fun S : {S : Set 𝓧 // T x' Sᶜ = 0} ↦
        ⨆ (y : 𝓧) (_ : y ∈ S.1), perturbationCostPoint P T 𝒳 y) :=
    ⟨0, by rintro _ ⟨S, rfl⟩; exact iSup_costPoint_nonneg P T 𝒳 S.1⟩
  have hneL :
      (Set.range fun S : {S : Set 𝓧 // T x' Sᶜ = 0} ↦
        ⨆ (y : 𝓧) (_ : y ∈ S.1), perturbationCostPoint P T 𝒳 y).Nonempty :=
    ⟨_, Set.mem_range_self ⟨Set.univ, by simp⟩⟩
  have hstep :
      ∀ n : ℕ, ∃ S : Set 𝓧, T x' Sᶜ = 0 ∧
        ∀ y ∈ S, perturbationCostPoint P T 𝒳 y ≤ L + 1 / (n + 1 : ℝ) := by
    intro n
    have hpos : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
    have hlt : L < L + 1 / (n + 1 : ℝ) := lt_add_of_pos_right L hpos
    rw [hL_def] at hlt
    obtain ⟨_, ⟨S, rfl⟩, hSlt⟩ := (csInf_lt_iff hbddL hneL).mp hlt
    refine ⟨S.1, S.2, fun y hy ↦ ?_⟩
    have hbddY :
        BddAbove (Set.range fun z : 𝓧 ↦ ⨆ (_ : z ∈ S.1), perturbationCostPoint P T 𝒳 z) := by
      refine ⟨2, ?_⟩
      rintro _ ⟨z, rfl⟩
      dsimp only
      by_cases hz : z ∈ S.1
      · rw [ciSup_pos hz]; exact perturbationCostPoint_le_two P T 𝒳 z
      · simp [hz]
    refine le_trans ?_ hSlt.le
    refine le_trans ?_ (le_ciSup hbddY y)
    rw [ciSup_pos hy]
  choose S hS_null hS_le using hstep
  refine ⟨⋂ n : ℕ, S n, ?_, fun y hy ↦ ?_⟩
  · rw [Set.compl_iInter]
    exact measure_iUnion_null hS_null
  · rw [Set.mem_iInter] at hy
    have hle_L : perturbationCostPoint P T 𝒳 y ≤ L := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      have hny := hS_le n y (hy n)
      linarith
    exact hle_L.trans hL_le

/-- Countable-space specialization of `perturbationCost` matching `⨆ x', ⨆ y (0 < T x' {y}), ...`.
-/
theorem perturbationCost_eq_countable [Countable 𝓧]
    (P : Θ → Kernel 𝓧 𝓥) (T : Kernel 𝓧 𝓧) [∀ θ, IsMarkovKernel (P θ)]
    (𝒳 : Set 𝓧) (δ : ℝ) :
    perturbationCost P T 𝒳 δ =
      ⨆ (x' : 𝓧) (_ : supportDist x' 𝒳 ≤ δ),
        ⨆ (y : 𝓧) (_ : 0 < T x' {y}), perturbationCostPoint P T 𝒳 y := by
  rw [perturbationCost_def]
  congr 1 with x'
  congr 1 with _
  have hnull : T x' ({y : 𝓧 | 0 < T x' {y}})ᶜ = 0 := by
    have hc :
        ({y : 𝓧 | 0 < T x' {y}})ᶜ = ⋃ y ∈ {y : 𝓧 | T x' {y} = 0}, ({y} : Set 𝓧) := by
      ext y
      simp [pos_iff_ne_zero]
    rw [hc]
    exact (MeasureTheory.measure_biUnion_null_iff (Set.to_countable _)).mpr fun y hy ↦ hy
  apply le_antisymm
  · have hbdd :
        BddBelow (Set.range fun S : {S : Set 𝓧 // T x' Sᶜ = 0} ↦
          ⨆ (y : 𝓧) (_ : y ∈ S.1), perturbationCostPoint P T 𝒳 y) :=
      ⟨0, by rintro _ ⟨S, rfl⟩; exact iSup_costPoint_nonneg P T 𝒳 S.1⟩
    exact ciInf_le hbdd ⟨{y : 𝓧 | 0 < T x' {y}}, hnull⟩
  · have : Nonempty {S : Set 𝓧 // T x' Sᶜ = 0} := ⟨⟨Set.univ, by simp⟩⟩
    refine le_ciInf fun S ↦ Real.iSup_le (fun y ↦ ?_) (iSup_costPoint_nonneg P T 𝒳 S.1)
    by_cases hy : 0 < T x' {y}
    · rw [ciSup_pos hy]
      have hyS : y ∈ S.1 := by
        by_contra hny
        have hle : T x' {y} ≤ T x' S.1ᶜ := measure_mono (Set.singleton_subset_iff.mpr hny)
        rw [S.2] at hle
        exact hy.not_ge hle
      have hbddY :
          BddAbove (Set.range fun z : 𝓧 ↦
            ⨆ (_ : z ∈ S.1), perturbationCostPoint P T 𝒳 z) := by
        refine ⟨2, ?_⟩
        rintro _ ⟨z, rfl⟩
        dsimp only
        by_cases hz : z ∈ S.1
        · rw [ciSup_pos hz]; exact perturbationCostPoint_le_two P T 𝒳 z
        · simp [hz]
      refine le_trans ?_ (le_ciSup hbddY y)
      rw [ciSup_pos hyS]
    · simp [hy, iSup_costPoint_nonneg]

/-- Vanishing of `perturbationCostPoint` everywhere implies `perturbationCost = 0`. -/
theorem perturbationCost_eq_zero_of_forall {P : Θ → Kernel 𝓧 𝓥} {T : Kernel 𝓧 𝓧}
    [∀ θ, IsMarkovKernel (P θ)] {𝒳 : Set 𝓧}
    (h : ∀ y, perturbationCostPoint P T 𝒳 y = 0) (δ : ℝ) :
    perturbationCost P T 𝒳 δ = 0 := by
  refine le_antisymm ?_ (perturbationCost_nonneg P T 𝒳 δ)
  rw [perturbationCost_def]
  refine Real.iSup_le (fun x' ↦ ?_) le_rfl
  by_cases hx' : supportDist x' 𝒳 ≤ δ
  · rw [ciSup_pos hx']
    have hbdd :
        BddBelow (Set.range fun S : {S : Set 𝓧 // T x' Sᶜ = 0} ↦
          ⨆ (y : 𝓧) (_ : y ∈ S.1), perturbationCostPoint P T 𝒳 y) :=
      ⟨0, by rintro _ ⟨S, rfl⟩; exact iSup_costPoint_nonneg P T 𝒳 S.1⟩
    refine le_trans (ciInf_le hbdd ⟨Set.univ, by simp⟩) ?_
    refine Real.iSup_le (fun y ↦ ?_) le_rfl
    rw [ciSup_pos (Set.mem_univ y), h y]
  · simp [hx']

/-- Assumption S4 (Zero Structural Crash Error, `ass: zero_SCE`): `perturbationCost P T 𝒳 δ = 0`
for all `δ > 0`. -/
def AssumpZeroSCE (P : Θ → Kernel 𝓧 𝓥) (T : Kernel 𝓧 𝓧)
    [∀ θ, IsMarkovKernel (P θ)] (𝒳 : Set 𝓧) : Prop :=
  ∀ δ > 0, perturbationCost P T 𝒳 δ = 0

/-- Definitional unfolding of `AssumpZeroSCE`. -/
lemma assumpZeroSCE_def (P : Θ → Kernel 𝓧 𝓥) (T : Kernel 𝓧 𝓧)
    [∀ θ, IsMarkovKernel (P θ)] (𝒳 : Set 𝓧) :
    AssumpZeroSCE P T 𝒳 = (∀ δ > 0, perturbationCost P T 𝒳 δ = 0) := by
  rfl

/-- Characterization of `AssumpZeroSCE`. -/
@[simp, grind =]
lemma assumpZeroSCE_iff (P : Θ → Kernel 𝓧 𝓥) (T : Kernel 𝓧 𝓧)
    [∀ θ, IsMarkovKernel (P θ)] (𝒳 : Set 𝓧) :
    AssumpZeroSCE P T 𝒳 ↔ ∀ δ > 0, perturbationCost P T 𝒳 δ = 0 := by
  rfl

end PerturbationQuantities

section KernelTVBounds

variable {𝓧 𝓥 : Type*} [MeasurableSpace 𝓧] [MeasurableSpace 𝓥]

/-- Measure-bind TV contractivity bound: if `μ Sᶜ = 0` and `tvMetric (P₁ y) (P₂ y) ≤ C` for all
`y ∈ S`, then `tvMetric (μ.bind P₁) (μ.bind P₂) ≤ C`. -/
theorem tvMetric_bind_le_of_ae {μ : Measure 𝓧} [IsProbabilityMeasure μ]
    {P₁ P₂ : Kernel 𝓧 𝓥} [IsMarkovKernel P₁] [IsMarkovKernel P₂]
    {S : Set 𝓧} (hS : μ Sᶜ = 0) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ y ∈ S, tvMetric (P₁ y) (P₂ y) ≤ C) :
    tvMetric (μ.bind P₁) (μ.bind P₂) ≤ C := by
  have hp₁ : IsProbabilityMeasure (μ.bind P₁) := ⟨by
    rw [Measure.bind_apply MeasurableSet.univ (Kernel.aemeasurable _)]
    simp⟩
  have hp₂ : IsProbabilityMeasure (μ.bind P₂) := ⟨by
    rw [Measure.bind_apply MeasurableSet.univ (Kernel.aemeasurable _)]
    simp⟩
  rw [tvMetric_eq_iSup_abs_measureReal_sub]
  refine Real.iSup_le (fun B ↦ ?_) hC
  by_cases hB : MeasurableSet B
  · rw [ciSup_pos hB]
    have hm₁ : Measurable (fun y ↦ P₁ y B) := Kernel.measurable_coe P₁ hB
    have hm₂ : Measurable (fun y ↦ P₂ y B) := Kernel.measurable_coe P₂ hB
    have hr₁ : (μ.bind P₁).real B = ∫ y, (P₁ y).real B ∂μ := by
      simp_rw [measureReal_def]
      rw [Measure.bind_apply hB P₁.measurable.aemeasurable,
        integral_toReal hm₁.aemeasurable (Filter.Eventually.of_forall fun _ ↦ measure_lt_top _ _)]
    have hr₂ : (μ.bind P₂).real B = ∫ y, (P₂ y).real B ∂μ := by
      simp_rw [measureReal_def]
      rw [Measure.bind_apply hB P₂.measurable.aemeasurable,
        integral_toReal hm₂.aemeasurable (Filter.Eventually.of_forall fun _ ↦ measure_lt_top _ _)]
    have hint₁ : Integrable (fun y ↦ (P₁ y).real B) μ :=
      Integrable.of_bound hm₁.ennreal_toReal.aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun y ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
    have hint₂ : Integrable (fun y ↦ (P₂ y).real B) μ :=
      Integrable.of_bound hm₂.ennreal_toReal.aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun y ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
    have hae : ∀ᵐ y ∂μ, ‖(P₁ y).real B - (P₂ y).real B‖ ≤ C := by
      filter_upwards [mem_ae_iff.mpr hS] with y hy
      rw [Real.norm_eq_abs]
      exact (abs_measureReal_sub_le_tvMetric (P₁ y) (P₂ y) hB).trans (hbound y hy)
    calc
      |(μ.bind P₁).real B - (μ.bind P₂).real B|
        = |∫ y, ((P₁ y).real B - (P₂ y).real B) ∂μ| := by
          rw [hr₁, hr₂, ← integral_sub hint₁ hint₂]
      _ ≤ C * μ.real Set.univ := by
          simpa [Real.norm_eq_abs] using norm_integral_le_of_norm_le_const hae
      _ = C := by simp
  · simp [hB, hC]

/-- Kernel-composition version of `tvMetric_bind_le_of_ae`. -/
theorem tvMetric_comp_left_le_of_ae {P₁ P₂ : Kernel 𝓧 𝓥} [IsMarkovKernel P₁]
    [IsMarkovKernel P₂] {T : Kernel 𝓧 𝓧} [IsMarkovKernel T] {x' : 𝓧}
    {S : Set 𝓧} (hS : T x' Sᶜ = 0) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ y ∈ S, tvMetric (P₁ y) (P₂ y) ≤ C) :
    tvMetric ((P₁ ∘ₖ T) x') ((P₂ ∘ₖ T) x') ≤ C := by
  rw [Kernel.comp_apply, Kernel.comp_apply]
  exact tvMetric_bind_le_of_ae hS hC hbound

/-- Scaled TV contractivity of kernel composition `(P ∘ₖ T) x'` in the mixture law `T x'`
whenever mixtures agree at `x₀` and `∀ y, tvMetric (P₁ y) (P₂ y) ≤ M`. -/
theorem tvMetric_comp_right_le_mul {P₁ P₂ : Kernel 𝓧 𝓥} [IsMarkovKernel P₁]
    [IsMarkovKernel P₂] {T : Kernel 𝓧 𝓧} [IsMarkovKernel T] {x' x₀ : 𝓧} {M : ℝ}
    (hM : 0 ≤ M) (hbound : ∀ y, tvMetric (P₁ y) (P₂ y) ≤ M)
    (hEq : tvMetric ((P₁ ∘ₖ T) x₀) ((P₂ ∘ₖ T) x₀) = 0) :
    tvMetric ((P₁ ∘ₖ T) x') ((P₂ ∘ₖ T) x') ≤ 2 * M * tvMetric (T x') (T x₀) := by
  have heq₀ : (P₁ ∘ₖ T) x₀ = (P₂ ∘ₖ T) x₀ := (tvMetric_eq_zero_iff).mp hEq
  rw [tvMetric_eq_iSup_abs_measureReal_sub]
  refine Real.iSup_le (fun B ↦ ?_)
    (mul_nonneg (mul_nonneg (by norm_num) hM) (tvMetric_nonneg _ _))
  by_cases hB : MeasurableSet B
  · rw [ciSup_pos hB]
    let h : 𝓧 → ℝ := fun y ↦ (P₁ y).real B - (P₂ y).real B
    have hh : Measurable h :=
      (Kernel.measurable_coe P₁ hB).ennreal_toReal.sub
        (Kernel.measurable_coe P₂ hB).ennreal_toReal
    have hint_diff (z : 𝓧) :
        ((P₁ ∘ₖ T) z).real B - ((P₂ ∘ₖ T) z).real B = ∫ y, h y ∂T z := by
      have hm₁ : AEStronglyMeasurable (fun y ↦ (P₁ y).real B) (T z) :=
        (Kernel.measurable_coe P₁ hB).ennreal_toReal.aestronglyMeasurable
      have hm₂ : AEStronglyMeasurable (fun y ↦ (P₂ y).real B) (T z) :=
        (Kernel.measurable_coe P₂ hB).ennreal_toReal.aestronglyMeasurable
      have hi₁ : Integrable (fun y ↦ (P₁ y).real B) (T z) :=
        Integrable.of_bound hm₁ 1 (Filter.Eventually.of_forall fun y ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
      have hi₂ : Integrable (fun y ↦ (P₂ y).real B) (T z) :=
        Integrable.of_bound hm₂ 1 (Filter.Eventually.of_forall fun y ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
      have hr₁ : ((P₁ ∘ₖ T) z).real B = ∫ y, (P₁ y).real B ∂T z := by
        simp_rw [measureReal_def]
        rw [Kernel.comp_apply' P₁ T z hB, integral_toReal (Kernel.measurable_coe P₁ hB).aemeasurable
          (Filter.Eventually.of_forall fun _ ↦ measure_lt_top _ _)]
      have hr₂ : ((P₂ ∘ₖ T) z).real B = ∫ y, (P₂ y).real B ∂T z := by
        simp_rw [measureReal_def]
        rw [Kernel.comp_apply' P₂ T z hB, integral_toReal (Kernel.measurable_coe P₂ hB).aemeasurable
          (Filter.Eventually.of_forall fun _ ↦ measure_lt_top _ _)]
      rw [hr₁, hr₂, ← integral_sub hi₁ hi₂]
    have hzero : ∫ y, h y ∂T x₀ = 0 := by
      rw [← hint_diff x₀, heq₀, sub_self]
    rw [hint_diff x']
    have hsub0 : ∫ y, h y ∂T x' = ∫ y, h y ∂T x' - ∫ y, h y ∂T x₀ := by rw [hzero, sub_zero]
    rw [hsub0]
    let ρ : Measure 𝓧 := T x' ⊓ T x₀
    let p : Measure 𝓧 :=
      ((T x').toSignedMeasure - (T x₀).toSignedMeasure).toJordanDecomposition.posPart
    let q : Measure 𝓧 :=
      ((T x').toSignedMeasure - (T x₀).toSignedMeasure).toJordanDecomposition.negPart
    have hx'_eq : ρ + p = T x' := inf_add_toJordanDecomposition_posPart
    have hx₀_eq : ρ + q = T x₀ := inf_add_toJordanDecomposition_negPart
    have hp_le : p ≤ T x' := hx'_eq ▸ Measure.le_add_left le_rfl
    have hq_le : q ≤ T x₀ := hx₀_eq ▸ Measure.le_add_left le_rfl
    have hρ_le : ρ ≤ T x' := hx'_eq ▸ Measure.le_add_right le_rfl
    have : IsFiniteMeasure ρ := isFiniteMeasure_of_le (T x') hρ_le
    have : IsFiniteMeasure p := isFiniteMeasure_of_le (T x') hp_le
    have : IsFiniteMeasure q := isFiniteMeasure_of_le (T x₀) hq_le
    have hbd (y : 𝓧) : ‖h y‖ ≤ M := by
      rw [Real.norm_eq_abs]
      exact (abs_measureReal_sub_le_tvMetric (P₁ y) (P₂ y) hB).trans (hbound y)
    have hρ_int : Integrable h ρ :=
      Integrable.of_bound hh.aestronglyMeasurable M (Filter.Eventually.of_forall hbd)
    have hp_int : Integrable h p :=
      Integrable.of_bound hh.aestronglyMeasurable M (Filter.Eventually.of_forall hbd)
    have hq_int : Integrable h q :=
      Integrable.of_bound hh.aestronglyMeasurable M (Filter.Eventually.of_forall hbd)
    have hdiff_eq :
        ∫ y, h y ∂T x' - ∫ y, h y ∂T x₀ = ∫ y, h y ∂p - ∫ y, h y ∂q := by
      rw [← hx'_eq, ← hx₀_eq, integral_add_measure hρ_int hp_int,
        integral_add_measure hρ_int hq_int]
      ring
    have hp_bnd : |∫ y, h y ∂p| ≤ M * p.real Set.univ := by
      simpa [Real.norm_eq_abs] using
        norm_integral_le_of_norm_le_const (μ := p) (Filter.Eventually.of_forall hbd)
    have hq_bnd : |∫ y, h y ∂q| ≤ M * q.real Set.univ := by
      simpa [Real.norm_eq_abs] using
        norm_integral_le_of_norm_le_const (μ := q) (Filter.Eventually.of_forall hbd)
    have htv_sum : p.real Set.univ + q.real Set.univ = 2 * tvMetric (T x') (T x₀) := by
      rw [tvMetric_def, MeasureTheory.normTvDist_apply, tvDist,
        etvDist_eq_posPart_univ_add_negPart_univ]
      change p.real Set.univ + q.real Set.univ =
        2 * ((1 / 2 : ℝ) * (p Set.univ + q Set.univ).toReal)
      rw [measureReal_def, measureReal_def,
        ENNReal.toReal_add (measure_ne_top p Set.univ) (measure_ne_top q Set.univ)]
      ring
    calc
      |∫ y, h y ∂T x' - ∫ y, h y ∂T x₀|
        = |∫ y, h y ∂p - ∫ y, h y ∂q| := by rw [hdiff_eq]
      _ ≤ |∫ y, h y ∂p| + |∫ y, h y ∂q| := abs_sub _ _
      _ ≤ M * p.real Set.univ + M * q.real Set.univ := add_le_add hp_bnd hq_bnd
      _ = M * (p.real Set.univ + q.real Set.univ) := by ring
      _ = 2 * M * tvMetric (T x') (T x₀) := by rw [htv_sum]; ring
  · simp only [hB, Real.iSup_of_isEmpty]
    exact mul_nonneg (mul_nonneg (by norm_num) hM) (tvMetric_nonneg _ _)

/-- Sharp TV continuity of kernel composition `(P ∘ₖ T) x'` in the mixture law `T x'` whenever
the mixtures agree at a reference point `x₀` (`(P₁ ∘ₖ T) x₀ = (P₂ ∘ₖ T) x₀`). -/
theorem tvMetric_comp_right_le {P₁ P₂ : Kernel 𝓧 𝓥} [IsMarkovKernel P₁]
    [IsMarkovKernel P₂] {T : Kernel 𝓧 𝓧} [IsMarkovKernel T] {x' x₀ : 𝓧}
    (hEq : tvMetric ((P₁ ∘ₖ T) x₀) ((P₂ ∘ₖ T) x₀) = 0) :
    tvMetric ((P₁ ∘ₖ T) x') ((P₂ ∘ₖ T) x') ≤ 2 * tvMetric (T x') (T x₀) := by
  simpa using tvMetric_comp_right_le_mul zero_le_one (fun y ↦ tvMetric_le_one (P₁ y) (P₂ y)) hEq

end KernelTVBounds

end Papers.arxiv_2605_04344
