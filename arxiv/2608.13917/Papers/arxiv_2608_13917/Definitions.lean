module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Lazarev, "A Structural
   Characterization of Entropy Functionals", arXiv:2608.13917 (v1),
   https://arxiv.org/abs/2608.13917v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.QuasiArithmeticMean.Measure
public import PaperLib.Analysis.QuasiArithmeticMean.Interval
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.SimpleFunc
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.Topology.ContinuousOn
public import Papers.arxiv_2608_13917.Postulates

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Postulates and Entropy Functional Definitions

This module formalizes the reference-measure entropy postulates and concrete entropy families from
Sections 2.1–2.2 and Section 3.2 of Daniel Lazarev, *"A Structural Characterization of Entropy
Functionals"* (`arXiv:2608.13917v1`).

## Main declarations

* Canonical 1-point and 2-point reference structures: `Papers.arxiv_2608_13917.atomicMeasure`,
  `Papers.arxiv_2608_13917.atomicScale`, `Papers.arxiv_2608_13917.countingTwoPoint`,
  `Papers.arxiv_2608_13917.uniformTwoPoint`,
  `Papers.arxiv_2608_13917.twoPointWeightedMeasure`.
* Natural domains and bounded-density closure: `Papers.arxiv_2608_13917.NaturalGHDomain`,
  `Papers.arxiv_2608_13917.naturalGHDomain_def`,
  `Papers.arxiv_2608_13917.naturalGHDomain_self`,
  `Papers.arxiv_2608_13917.BoundedRnDerivIn`,
  `Papers.arxiv_2608_13917.boundedRnDerivIn_def`,
  `Papers.arxiv_2608_13917.boundedRnDerivIn_true`,
  `Papers.arxiv_2608_13917.boundedRnDerivIn_self`.
* Postulates (domain-scoped `*Dom` and unrestricted forms):
  `Papers.arxiv_2608_13917.Postulate1Dom`, `Papers.arxiv_2608_13917.Postulate1`,
  `Papers.arxiv_2608_13917.Postulate2`, `Papers.arxiv_2608_13917.Postulate3`,
  `Papers.arxiv_2608_13917.PostulateADom`, `Papers.arxiv_2608_13917.PostulateA`,
  `Papers.arxiv_2608_13917.Postulate4Dom`, `Papers.arxiv_2608_13917.Postulate4`,
  `Papers.arxiv_2608_13917.Postulate4At`, `Papers.arxiv_2608_13917.Postulate4QDom`,
  `Papers.arxiv_2608_13917.Postulate4Q`, `Papers.arxiv_2608_13917.Postulate4Int`,
  `Papers.arxiv_2608_13917.Postulate5Dom`, `Papers.arxiv_2608_13917.Postulate5`,
  `Papers.arxiv_2608_13917.Postulate5PrimeOnDom`,
  `Papers.arxiv_2608_13917.Postulate5PrimeOn`,
  `Papers.arxiv_2608_13917.Postulate5PrimeDom`, `Papers.arxiv_2608_13917.Postulate5Prime`,
  `Papers.arxiv_2608_13917.PostulateBDom`, `Papers.arxiv_2608_13917.PostulateB`,
  `Papers.arxiv_2608_13917.PostulateCDom`, `Papers.arxiv_2608_13917.PostulateC`,
  `Papers.arxiv_2608_13917.EffectiveSupportInvariantDom`,
  `Papers.arxiv_2608_13917.EffectiveSupportInvariant`,
  `Papers.arxiv_2608_13917.invWeightedRef`,
  `Papers.arxiv_2608_13917.SimpleDensityContinuousDom`,
  `Papers.arxiv_2608_13917.SimpleDensityContinuous`.
* Concrete entropy functionals and divergence generator map:
  `Papers.arxiv_2608_13917.genGHEntropy`, `Papers.arxiv_2608_13917.genPhiHEntropy`,
  `Papers.arxiv_2608_13917.genGEntropy`, `Papers.arxiv_2608_13917.tildeGenGEntropy`,
  `Papers.arxiv_2608_13917.shannonEntropy`, `Papers.arxiv_2608_13917.renyiEntropy`,
  `Papers.arxiv_2608_13917.tsallisEntropy`, `Papers.arxiv_2608_13917.sharmaMittalEntropy`,
  `Papers.arxiv_2608_13917.generatorSign`, `Papers.arxiv_2608_13917.divGenOfEntropyGen`.
* Foundational bridges: `Papers.arxiv_2608_13917.invWeightedRef_isFinite`,
  `Papers.arxiv_2608_13917.invWeightedRef_neZero`,
  `Papers.arxiv_2608_13917.ac_invWeightedRef`, `Papers.arxiv_2608_13917.invWeightedRef_ac`,
  `Papers.arxiv_2608_13917.normRnDeriv_invWeightedRef`,
  `Papers.arxiv_2608_13917.invWeightedRef_normRnDeriv`,
  `Papers.arxiv_2608_13917.integrable_inv_normRnDeriv`,
  `Papers.arxiv_2608_13917.genGEntropy_eq_genGHEntropy`,
  `Papers.arxiv_2608_13917.postulate1_imp_dom`,
  `Papers.arxiv_2608_13917.effectiveSupportInvariant_imp_dom`,
  `Papers.arxiv_2608_13917.simpleDensityContinuous_imp_dom`,
  `Papers.arxiv_2608_13917.postulate5Dom_imp_postulate5PrimeOnDom`,
  `Papers.arxiv_2608_13917.postulate5_imp_postulate5PrimeOn`,
  `Papers.arxiv_2608_13917.postulate5Dom_imp_postulate5PrimeDom`,
  `Papers.arxiv_2608_13917.postulate5_imp_postulate5Prime`,
  `Papers.arxiv_2608_13917.postulate4Dom_imp_postulate4At`,
  `Papers.arxiv_2608_13917.postulate4_imp_postulate4At`,
  `Papers.arxiv_2608_13917.genPhiHEntropy_eq_genGHEntropy`.

## Source correspondence

Read against `stat-ent-char.tex` (`arXiv:2608.13917v1`,
Sections 2.1–2.2, 3.2, and 5):

* Section 2.1 (`Postulate 1`–`Postulate 5`): `Postulate1`, `Postulate2`, `Postulate3`,
  `Postulate4`, `Postulate5`.
* Section 2.2 (`Postulate 5'`, `Postulate A`, `eq:atomic-h`, `def:gh-ent`, `eq:M-h-inside`,
  `Postulate 4_at`, `def:g-ent`, `Postulate 4_int`, `def:shannon`, `def:renyi-ent`, `ex:tsallis`,
  `Postulate 4_q`, `def:simple-density-continuity`): `Postulate5Prime`, `PostulateA`,
  `atomicScale`, `genGHEntropy`, `genPhiHEntropy`, `Postulate4At`, `genGEntropy`, `Postulate4Int`,
  `shannonEntropy`, `renyiEntropy`, `tsallisEntropy`, `Postulate4Q`, `invWeightedRef`,
  `SimpleDensityContinuous`.
* Section 3.2 (`cor:differential-admissibility`, `prop:data-processing`, `Sharma-Mittal`):
  `generatorSign`, `divGenOfEntropyGen`, `sharmaMittalEntropy`.
* Section 5 (`thm:ent-char`, `Postulate B`, `Postulate C`): `EffectiveSupportInvariant`,
  `PostulateB`, `PostulateC`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2608_13917

universe u

/-! ### 1. Canonical One-Point and Two-Point Reference Measures -/

/-- One-point atomic measure `p • δ` on `PUnit.{u + 1}`. -/
noncomputable def atomicMeasure (p : ℝ) : Measure PUnit.{u + 1} :=
  ENNReal.ofReal p • Measure.dirac PUnit.unit

/-- Definitional expansion of `atomicMeasure`. -/
theorem atomicMeasure_def (p : ℝ) :
    atomicMeasure.{u} p = ENNReal.ofReal p • Measure.dirac PUnit.unit := by rfl

/-- `atomicMeasure p` is a finite measure. -/
scoped instance instIsFiniteMeasureAtomicMeasure (p : ℝ) :
    IsFiniteMeasure (atomicMeasure.{u} p) := by
  rw [atomicMeasure_def]
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

/-- `atomicMeasure p` is nonzero for `0 < p`. -/
theorem atomicMeasure_neZero {p : ℝ} (hp : 0 < p) : NeZero (atomicMeasure.{u} p) := by
  refine ⟨fun h ↦ ?_⟩
  have h0 : atomicMeasure.{u} p Set.univ = 0 := by rw [h]; rfl
  rw [atomicMeasure_def, smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_of_mem (Set.mem_univ _), Pi.one_apply, mul_one] at h0
  exact (ENNReal.ofReal_pos.mpr hp).ne' h0

/-- Total real mass of `atomicMeasure p` for `0 ≤ p`. -/
theorem atomicMeasure_real_univ {p : ℝ} (hp : 0 ≤ p) :
    (atomicMeasure.{u} p).real Set.univ = p := by
  rw [atomicMeasure_def, measureReal_def, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_of_mem (Set.mem_univ _), Pi.one_apply,
    mul_one, ENNReal.toReal_ofReal hp]

/-- Induced atomic entropy scale `h(r) := H (r⁻¹ • δ, ({*}, r⁻¹ • δ))` for `r > 0`. -/
noncomputable def atomicScale (H : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → ℝ)
    (r : ℝ) : ℝ :=
  H (atomicMeasure.{u} r⁻¹) (atomicMeasure.{u} r⁻¹)

/-- Definitional expansion of `atomicScale`. -/
theorem atomicScale_def (H : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → ℝ)
    (r : ℝ) :
    atomicScale H r = H (atomicMeasure.{u} r⁻¹) (atomicMeasure.{u} r⁻¹) := by rfl

/-- Counting measure `#₂` on the canonical two-point space `PUnit.{u + 1} ⊕ PUnit.{u + 1}`. -/
noncomputable def countingTwoPoint : Measure (PUnit.{u + 1} ⊕ PUnit.{u + 1}) :=
  Measure.dirac (Sum.inl PUnit.unit) + Measure.dirac (Sum.inr PUnit.unit)

/-- Definitional expansion of `countingTwoPoint`. -/
theorem countingTwoPoint_def :
    countingTwoPoint.{u} =
      Measure.dirac (Sum.inl PUnit.unit) + Measure.dirac (Sum.inr PUnit.unit) := by rfl

/-- Uniform probability measure `u₂ = (1/2) • #₂` on `PUnit.{u + 1} ⊕ PUnit.{u + 1}`. -/
noncomputable def uniformTwoPoint : Measure (PUnit.{u + 1} ⊕ PUnit.{u + 1}) :=
  (1 / 2 : ℝ≥0∞) • countingTwoPoint.{u}

/-- Definitional expansion of `uniformTwoPoint`. -/
theorem uniformTwoPoint_def :
    uniformTwoPoint.{u} = (1 / 2 : ℝ≥0∞) • countingTwoPoint.{u} := by rfl

/-- Weighted two-point measure `a • δ_{inl ()} + b • δ_{inr ()}` on
`PUnit.{u + 1} ⊕ PUnit.{u + 1}`. -/
noncomputable def twoPointWeightedMeasure (a b : ℝ) :
    Measure (PUnit.{u + 1} ⊕ PUnit.{u + 1}) :=
  ENNReal.ofReal a • Measure.dirac (Sum.inl PUnit.unit) +
    ENNReal.ofReal b • Measure.dirac (Sum.inr PUnit.unit)

/-- Definitional expansion of `twoPointWeightedMeasure`. -/
theorem twoPointWeightedMeasure_def (a b : ℝ) :
    twoPointWeightedMeasure.{u} a b =
      ENNReal.ofReal a • Measure.dirac (Sum.inl PUnit.unit) +
        ENNReal.ofReal b • Measure.dirac (Sum.inr PUnit.unit) := by rfl

/-- `countingTwoPoint` is a finite measure. -/
scoped instance instIsFiniteMeasureCountingTwoPoint : IsFiniteMeasure countingTwoPoint.{u} := by
  rw [countingTwoPoint_def]
  infer_instance

/-- `uniformTwoPoint` is a finite measure. -/
scoped instance instIsFiniteMeasureUniformTwoPoint : IsFiniteMeasure uniformTwoPoint.{u} := by
  rw [uniformTwoPoint_def]
  exact Measure.smul_finite _ (by simp)

/-- `twoPointWeightedMeasure a b` is a finite measure. -/
scoped instance instIsFiniteMeasureTwoPointWeightedMeasure (a b : ℝ) :
    IsFiniteMeasure (twoPointWeightedMeasure.{u} a b) := by
  rw [twoPointWeightedMeasure_def]
  have h1 : (ENNReal.ofReal a •
      Measure.dirac (Sum.inl (PUnit.unit : PUnit.{u + 1}) : PUnit.{u + 1} ⊕ PUnit.{u + 1}))
        Set.univ < ⊤ := by simp
  have h2 : (ENNReal.ofReal b •
      Measure.dirac (Sum.inr (PUnit.unit : PUnit.{u + 1}) : PUnit.{u + 1} ⊕ PUnit.{u + 1}))
        Set.univ < ⊤ := by simp
  exact ⟨by rw [add_apply]; exact ENNReal.add_lt_top.mpr ⟨h1, h2⟩⟩

/-- `countingTwoPoint` is nonzero. -/
scoped instance instNeZeroCountingTwoPoint : NeZero countingTwoPoint.{u} := by
  refine ⟨fun h ↦ ?_⟩
  have h0 : countingTwoPoint.{u} Set.univ = 0 := by rw [h]; rfl
  rw [countingTwoPoint_def, add_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    Measure.dirac_apply' _ MeasurableSet.univ] at h0
  simp at h0

/-- `uniformTwoPoint` is nonzero. -/
scoped instance instNeZeroUniformTwoPoint : NeZero uniformTwoPoint.{u} := by
  refine ⟨fun h ↦ ?_⟩
  have h0 : uniformTwoPoint.{u} Set.univ = 0 := by rw [h]; rfl
  rw [uniformTwoPoint_def, smul_apply, smul_eq_mul, countingTwoPoint_def, add_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Measure.dirac_apply' _ MeasurableSet.univ] at h0
  simp at h0

/-- `twoPointWeightedMeasure a b` is nonzero when `0 < a` or `0 < b`. -/
theorem twoPointWeightedMeasure_neZero {a b : ℝ} (h : 0 < a ∨ 0 < b) :
    NeZero (twoPointWeightedMeasure.{u} a b) := by
  refine ⟨fun hz ↦ ?_⟩
  have h0 : twoPointWeightedMeasure.{u} a b Set.univ = 0 := by rw [hz]; rfl
  rw [twoPointWeightedMeasure_def, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.univ, Measure.dirac_apply' _ MeasurableSet.univ] at h0
  simp only [Set.indicator_of_mem (Set.mem_univ _), Pi.one_apply, mul_one, add_eq_zero] at h0
  rcases h with ha | hb
  · exact (ENNReal.ofReal_pos.mpr ha).ne' h0.1
  · exact (ENNReal.ofReal_pos.mpr hb).ne' h0.2

/-- Total real mass of `countingTwoPoint` is `2`. -/
@[simp]
theorem countingTwoPoint_real_univ : countingTwoPoint.{u}.real Set.univ = 2 := by
  rw [countingTwoPoint_def, measureReal_def, add_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Measure.dirac_apply' _ MeasurableSet.univ]
  simp [ENNReal.toReal_add]
  norm_num

/-- Total real mass of `uniformTwoPoint` is `1`. -/
@[simp]
theorem uniformTwoPoint_real_univ : uniformTwoPoint.{u}.real Set.univ = 1 := by
  rw [uniformTwoPoint_def, measureReal_def, smul_apply, smul_eq_mul, countingTwoPoint_def,
    add_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    Measure.dirac_apply' _ MeasurableSet.univ]
  simp [ENNReal.toReal_mul]
  norm_num

/-- Total real mass of `twoPointWeightedMeasure a b` for `0 ≤ a` and `0 ≤ b`. -/
theorem twoPointWeightedMeasure_real_univ {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (twoPointWeightedMeasure.{u} a b).real Set.univ = a + b := by
  rw [twoPointWeightedMeasure_def, measureReal_def, add_apply, smul_apply, smul_apply, smul_eq_mul,
    smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
    Measure.dirac_apply' _ MeasurableSet.univ]
  simp [ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb]

/-- `uniformTwoPoint ≪ countingTwoPoint`. -/
theorem uniformTwoPoint_ac_countingTwoPoint : uniformTwoPoint.{u} ≪ countingTwoPoint.{u} := by
  rw [uniformTwoPoint_def]
  exact Measure.smul_absolutelyContinuous

/-- `countingTwoPoint` Radon–Nikodym density of `uniformTwoPoint` equals `1 / 2` a.e. -/
theorem rnDeriv_uniformTwoPoint_countingTwoPoint :
    uniformTwoPoint.{u}.rnDeriv countingTwoPoint.{u} =ᵐ[countingTwoPoint.{u}]
      fun _ ↦ (1 / 2 : ℝ≥0∞) := by
  rw [uniformTwoPoint_def]
  filter_upwards [Measure.rnDeriv_smul_left_of_ne_top countingTwoPoint.{u} countingTwoPoint.{u}
      (r := (1 / 2 : ℝ≥0∞)) (by norm_num), countingTwoPoint.{u}.rnDeriv_self] with x hx1 hx2
  rw [hx1, Pi.smul_apply, hx2, smul_eq_mul, mul_one]

/-- Normalized Radon–Nikodym derivative of `uniformTwoPoint` with respect to `countingTwoPoint`
equals `1 / 2` `uniformTwoPoint`-a.e. -/
theorem normRnDeriv_uniformTwoPoint_countingTwoPoint :
    ∀ᵐ x ∂uniformTwoPoint.{u},
      normRnDeriv uniformTwoPoint.{u} countingTwoPoint.{u} x = 1 / 2 := by
  filter_upwards [uniformTwoPoint_ac_countingTwoPoint rnDeriv_uniformTwoPoint_countingTwoPoint]
    with x hx
  rw [normRnDeriv_def, uniformTwoPoint_real_univ, inv_one, one_mul, hx]
  norm_num

/-! ### 2. Natural Integrability Domain, Bounded-Density Closure, and Postulates -/

/-- Natural integrability domain for generalized `(g, h)`-entropy: `g ∘ normRnDeriv μ ν` is
`μ`-integrable. -/
def NaturalGHDomain (g : ℝ → ℝ) :
    ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → Prop :=
  fun μ ν ↦ Integrable (fun x ↦ g (normRnDeriv μ ν x)) μ

/-- Definitional expansion of `NaturalGHDomain`. -/
theorem naturalGHDomain_def (g : ℝ → ℝ) {X : Type u} [MeasurableSpace X] (μ ν : Measure X) :
    NaturalGHDomain g μ ν ↔ Integrable (fun x ↦ g (normRnDeriv μ ν x)) μ := by rfl

/-- Self-reference pairs `(ν, ν)` always belong to `NaturalGHDomain g` for finite `ν`. -/
theorem naturalGHDomain_self (g : ℝ → ℝ) {X : Type u} [MeasurableSpace X]
    (ν : Measure X) [IsFiniteMeasure ν] : NaturalGHDomain g ν ν := by
  rw [naturalGHDomain_def]
  exact (integrable_const (g (ν.real Set.univ)⁻¹)).congr
    ((normRnDeriv_self ν).mono fun _ hx ↦ by dsimp only; rw [hx])

/-- Domain predicate condition asserting that `D` contains every reference-measure pair `μ ≪ ν`
whose normalized density `normRnDeriv μ ν` stays `μ`-a.e. in `[a, b]` (`0 < a ≤ b`). -/
def BoundedRnDerivIn
    (D : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → Prop) : Prop :=
  ∀ {a b : ℝ}, 0 < a → a ≤ b →
    ∀ {X : Type u} [MeasurableSpace X] (μ ν : Measure X)
      [NeZero μ] [IsFiniteMeasure μ] [NeZero ν] [IsFiniteMeasure ν],
      μ ≪ ν → (∀ᵐ x ∂μ, normRnDeriv μ ν x ∈ Set.Icc a b) → D μ ν

/-- Definitional expansion of `BoundedRnDerivIn`. -/
theorem boundedRnDerivIn_def
    (D : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → Prop) :
    BoundedRnDerivIn D ↔
      ∀ {a b : ℝ}, 0 < a → a ≤ b →
        ∀ {X : Type u} [MeasurableSpace X] (μ ν : Measure X)
          [NeZero μ] [IsFiniteMeasure μ] [NeZero ν] [IsFiniteMeasure ν],
          μ ≪ ν → (∀ᵐ x ∂μ, normRnDeriv μ ν x ∈ Set.Icc a b) → D μ ν := by rfl

/-- The unrestricted domain `fun _ _ ↦ True` satisfies `BoundedRnDerivIn`. -/
theorem boundedRnDerivIn_true : BoundedRnDerivIn.{u} (fun _ _ ↦ True) := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _; trivial

/-- Any `BoundedRnDerivIn` domain contains every nonzero finite self-reference pair `(ν, ν)`. -/
theorem boundedRnDerivIn_self
    {D : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → Prop}
    (hD : BoundedRnDerivIn.{u} D) {X : Type u} [MeasurableSpace X]
    (ν : Measure X) [NeZero ν] [IsFiniteMeasure ν] : D ν ν := by
  have hm : 0 < (ν.real Set.univ)⁻¹ :=
    inv_pos.mpr (ENNReal.toReal_pos (NeZero.ne (ν Set.univ)) (measure_ne_top ν _))
  exact hD hm le_rfl ν ν .rfl ((normRnDeriv_self ν).mono fun _ hx ↦ by
    rw [hx]; exact Set.mem_Icc.mpr ⟨le_rfl, le_rfl⟩)

/-- **Postulate 1 on a domain `D` (Relabeling Invariance)**: invariance under measurable
isomorphisms pushing forward pairs within `D`. -/
def Postulate1Dom (H : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → ℝ)
    (D : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → Prop) : Prop :=
  ∀ {X Y : Type u} [MeasurableSpace X] [MeasurableSpace Y] (T : X ≃ᵐ Y)
    (μ ν : Measure X) [NeZero μ] [IsFiniteMeasure μ] [NeZero ν] [IsFiniteMeasure ν],
    μ ≪ ν → D μ ν → D (μ.map T) (ν.map T) → H (μ.map T) (ν.map T) = H μ ν

/-- Definitional expansion of `Postulate1Dom`. -/
theorem postulate1Dom_def (H : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → ℝ)
    (D : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → Prop) :
    Postulate1Dom H D ↔
      ∀ {X Y : Type u} [MeasurableSpace X] [MeasurableSpace Y] (T : X ≃ᵐ Y)
        (μ ν : Measure X) [NeZero μ] [IsFiniteMeasure μ] [NeZero ν] [IsFiniteMeasure ν],
        μ ≪ ν → D μ ν → D (μ.map T) (ν.map T) → H (μ.map T) (ν.map T) = H μ ν := by rfl

/-- **Postulate 1 (Relabeling Invariance)**: invariance under measurable isomorphisms pushing
forward both the input measure and the reference measure. -/
def Postulate1 (H : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → ℝ) : Prop :=
  Postulate1Dom H (fun _ _ ↦ True)

/-- Definitional expansion of `Postulate1`. -/
theorem postulate1_def (H : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → ℝ) :
    Postulate1 H ↔
      ∀ {X Y : Type u} [MeasurableSpace X] [MeasurableSpace Y] (T : X ≃ᵐ Y)
        (μ ν : Measure X) [NeZero μ] [IsFiniteMeasure μ] [NeZero ν] [IsFiniteMeasure ν],
        μ ≪ ν → H (μ.map T) (ν.map T) = H μ ν := by simp [Postulate1, Postulate1Dom]

/-- Unrestricted `Postulate 1` restricts to `Postulate1Dom` on any domain `D`. -/
theorem postulate1_imp_dom {H : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → ℝ}
    (h1 : Postulate1.{u} H)
    (D : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → Prop) :
    Postulate1Dom.{u} H D :=
  fun T μ ν _ _ _ _ hμν _ _ ↦ h1 T μ ν hμν trivial trivial

/-- **Postulate 2 (Atomic Continuity)**: `p ↦ H (p • δ, ({*}, p • δ))` is continuous on
`(0, ∞)`. -/
def Postulate2 (H : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → ℝ) : Prop :=
  ContinuousOn (fun p : ℝ ↦ H (atomicMeasure.{u} p) (atomicMeasure.{u} p)) (Set.Ioi 0)

/-- Definitional expansion of `Postulate2`. -/
theorem postulate2_def (H : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → ℝ) :
    Postulate2 H ↔
      ContinuousOn (fun p : ℝ ↦ H (atomicMeasure.{u} p) (atomicMeasure.{u} p)) (Set.Ioi 0) := by
  rfl

/-- Under Postulate 2, the induced atomic entropy scale `atomicScale H` is continuous on
`(0, ∞)`. -/
theorem continuousOn_atomicScale_of_postulate2
    {H : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → ℝ} (h2 : Postulate2 H) :
    ContinuousOn (atomicScale H) (Set.Ioi 0) := by
  refine h2.comp (continuousOn_inv₀.mono fun r hr ↦ (ne_of_gt hr)) fun r hr ↦ ?_
  exact inv_pos.mpr hr

/-- **Postulate 3 (Normalization)**: `H (u₂, ({1, 2}, #₂)) = log 2`. -/
def Postulate3 (H : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → ℝ) : Prop :=
  H uniformTwoPoint.{u} countingTwoPoint.{u} = Real.log 2

/-- Definitional expansion of `Postulate3`. -/
theorem postulate3_def (H : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → ℝ) :
    Postulate3 H ↔ H uniformTwoPoint.{u} countingTwoPoint.{u} = Real.log 2 := by rfl

/-- **Postulate A on a domain `D` (Structural Monotonicity)**: `H μ ν ≤ H ν ν` with equality
iff `μ = c • ν` for some `c > 0`, and `H ν ν = H ξ ξ` whenever `ν(X) = ξ(Y) > 0`. -/
def PostulateADom (H : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → ℝ)
    (D : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → Prop) : Prop :=
  (∀ {X : Type u} [MeasurableSpace X] (μ ν : Measure X)
      [NeZero μ] [IsFiniteMeasure μ] [NeZero ν] [IsFiniteMeasure ν],
    μ ≪ ν → D μ ν →
      H μ ν ≤ H ν ν ∧ (H μ ν = H ν ν ↔ ∃ c : ℝ, 0 < c ∧ μ = ENNReal.ofReal c • ν)) ∧
  (∀ {X Y : Type u} [MeasurableSpace X] [MeasurableSpace Y]
      (ν : Measure X) (ξ : Measure Y)
      [NeZero ν] [IsFiniteMeasure ν] [NeZero ξ] [IsFiniteMeasure ξ],
    D ν ν → D ξ ξ → ν.real Set.univ = ξ.real Set.univ → H ν ν = H ξ ξ)

/-- Definitional expansion of `PostulateADom`. -/
theorem postulateADom_def (H : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → ℝ)
    (D : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → Prop) :
    PostulateADom H D ↔
      (∀ {X : Type u} [MeasurableSpace X] (μ ν : Measure X)
          [NeZero μ] [IsFiniteMeasure μ] [NeZero ν] [IsFiniteMeasure ν],
        μ ≪ ν → D μ ν →
          H μ ν ≤ H ν ν ∧ (H μ ν = H ν ν ↔ ∃ c : ℝ, 0 < c ∧ μ = ENNReal.ofReal c • ν)) ∧
      (∀ {X Y : Type u} [MeasurableSpace X] [MeasurableSpace Y]
          (ν : Measure X) (ξ : Measure Y)
          [NeZero ν] [IsFiniteMeasure ν] [NeZero ξ] [IsFiniteMeasure ξ],
        D ν ν → D ξ ξ → ν.real Set.univ = ξ.real Set.univ → H ν ν = H ξ ξ) := by rfl

/-- **Postulate A (Structural Monotonicity)** on all nonzero finite reference pairs `μ ≪ ν`. -/
def PostulateA (H : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → ℝ) : Prop :=
  PostulateADom H (fun _ _ ↦ True)

/-- Definitional expansion of `PostulateA`. -/
theorem postulateA_def (H : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → ℝ) :
    PostulateA H ↔
      (∀ {X : Type u} [MeasurableSpace X] (μ ν : Measure X)
          [NeZero μ] [IsFiniteMeasure μ] [NeZero ν] [IsFiniteMeasure ν],
        μ ≪ ν →
          H μ ν ≤ H ν ν ∧ (H μ ν = H ν ν ↔ ∃ c : ℝ, 0 < c ∧ μ = ENNReal.ofReal c • ν)) ∧
      (∀ {X Y : Type u} [MeasurableSpace X] [MeasurableSpace Y]
          (ν : Measure X) (ξ : Measure Y)
          [NeZero ν] [IsFiniteMeasure ν] [NeZero ξ] [IsFiniteMeasure ξ],
        ν.real Set.univ = ξ.real Set.univ → H ν ν = H ξ ξ) := by
  simp [PostulateA, PostulateADom]

/-- Upper bound `H μ ν ≤ H ν ν` from `PostulateA`. -/
theorem postulateA_le
    {H : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → ℝ} (hA : PostulateA H)
    {X : Type u} [MeasurableSpace X] (μ ν : Measure X)
    [NeZero μ] [IsFiniteMeasure μ] [NeZero ν] [IsFiniteMeasure ν] (hμν : μ ≪ ν) :
    H μ ν ≤ H ν ν :=
  (hA.1 μ ν hμν trivial).1

/-- Equality characterization `H μ ν = H ν ν ↔ ∃ c > 0, μ = ofReal c • ν` from `PostulateA`. -/
theorem postulateA_eq_iff
    {H : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → ℝ} (hA : PostulateA H)
    {X : Type u} [MeasurableSpace X] (μ ν : Measure X)
    [NeZero μ] [IsFiniteMeasure μ] [NeZero ν] [IsFiniteMeasure ν] (hμν : μ ≪ ν) :
    H μ ν = H ν ν ↔ ∃ c : ℝ, 0 < c ∧ μ = ENNReal.ofReal c • ν :=
  (hA.1 μ ν hμν trivial).2

/-- Equal-mass self-reference invariance `H ν ν = H ξ ξ` from `PostulateA`. -/
theorem postulateA_univ_eq
    {H : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → ℝ} (hA : PostulateA H)
    {X Y : Type u} [MeasurableSpace X] [MeasurableSpace Y] (ν : Measure X) (ξ : Measure Y)
    [NeZero ν] [IsFiniteMeasure ν] [NeZero ξ] [IsFiniteMeasure ξ]
    (h : ν.real Set.univ = ξ.real Set.univ) :
    H ν ν = H ξ ξ :=
  hA.2 ν ξ trivial trivial h

/-- **Postulate 4 on a domain `D` (External Additivity)**:
`H (μ₁ ⊗ μ₂, ν₁ ⊗ ν₂) = H (μ₁, ν₁) + H (μ₂, ν₂)`. -/
def Postulate4Dom (H : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → ℝ)
    (D : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → Prop) : Prop :=
  ∀ {X Y : Type u} [MeasurableSpace X] [MeasurableSpace Y]
    (μ₁ ν₁ : Measure X) (μ₂ ν₂ : Measure Y)
    [NeZero μ₁] [IsFiniteMeasure μ₁] [NeZero ν₁] [IsFiniteMeasure ν₁]
    [NeZero μ₂] [IsFiniteMeasure μ₂] [NeZero ν₂] [IsFiniteMeasure ν₂],
    μ₁ ≪ ν₁ → μ₂ ≪ ν₂ → D μ₁ ν₁ → D μ₂ ν₂ → D (μ₁.prod μ₂) (ν₁.prod ν₂) →
    H (μ₁.prod μ₂) (ν₁.prod ν₂) = H μ₁ ν₁ + H μ₂ ν₂

/-- Definitional expansion of `Postulate4Dom`. -/
theorem postulate4Dom_def (H : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → ℝ)
    (D : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → Prop) :
    Postulate4Dom H D ↔
      ∀ {X Y : Type u} [MeasurableSpace X] [MeasurableSpace Y]
        (μ₁ ν₁ : Measure X) (μ₂ ν₂ : Measure Y)
        [NeZero μ₁] [IsFiniteMeasure μ₁] [NeZero ν₁] [IsFiniteMeasure ν₁]
        [NeZero μ₂] [IsFiniteMeasure μ₂] [NeZero ν₂] [IsFiniteMeasure ν₂],
        μ₁ ≪ ν₁ → μ₂ ≪ ν₂ → D μ₁ ν₁ → D μ₂ ν₂ → D (μ₁.prod μ₂) (ν₁.prod ν₂) →
        H (μ₁.prod μ₂) (ν₁.prod ν₂) = H μ₁ ν₁ + H μ₂ ν₂ := by rfl

/-- **Postulate 4 (External Additivity)** on all nonzero finite reference pairs `μᵢ ≪ νᵢ`. -/
def Postulate4 (H : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → ℝ) : Prop :=
  Postulate4Dom H (fun _ _ ↦ True)

/-- Definitional expansion of `Postulate4`. -/
theorem postulate4_def (H : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → ℝ) :
    Postulate4 H ↔
      ∀ {X Y : Type u} [MeasurableSpace X] [MeasurableSpace Y]
        (μ₁ ν₁ : Measure X) (μ₂ ν₂ : Measure Y)
        [NeZero μ₁] [IsFiniteMeasure μ₁] [NeZero ν₁] [IsFiniteMeasure ν₁]
        [NeZero μ₂] [IsFiniteMeasure μ₂] [NeZero ν₂] [IsFiniteMeasure ν₂],
        μ₁ ≪ ν₁ → μ₂ ≪ ν₂ → H (μ₁.prod μ₂) (ν₁.prod ν₂) = H μ₁ ν₁ + H μ₂ ν₂ := by
  simp [Postulate4, Postulate4Dom]

/-- Apply `Postulate4` directly without `True` domain hypotheses. -/
theorem postulate4_apply
    {H : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → ℝ} (h4 : Postulate4 H)
    {X Y : Type u} [MeasurableSpace X] [MeasurableSpace Y]
    (μ₁ ν₁ : Measure X) (μ₂ ν₂ : Measure Y)
    [NeZero μ₁] [IsFiniteMeasure μ₁] [NeZero ν₁] [IsFiniteMeasure ν₁]
    [NeZero μ₂] [IsFiniteMeasure μ₂] [NeZero ν₂] [IsFiniteMeasure ν₂]
    (h1 : μ₁ ≪ ν₁) (h2 : μ₂ ≪ ν₂) :
    H (μ₁.prod μ₂) (ν₁.prod ν₂) = H μ₁ ν₁ + H μ₂ ν₂ :=
  h4 μ₁ ν₁ μ₂ ν₂ h1 h2 trivial trivial trivial

/-- **Postulate 4_at (Atomic Additivity)**: `h(rs) = h(r) + h(s)` for all `r, s > 0`. -/
def Postulate4At (H : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → ℝ) : Prop :=
  ∀ r s : ℝ, 0 < r → 0 < s → atomicScale H (r * s) = atomicScale H r + atomicScale H s

/-- Definitional expansion of `Postulate4At`. -/
theorem postulate4At_def (H : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → ℝ) :
    Postulate4At H ↔
      ∀ r s : ℝ, 0 < r → 0 < s → atomicScale H (r * s) = atomicScale H r + atomicScale H s := by
  rfl

/-- **Postulate 4_q on a domain `D` (q-Additivity)**:
`H (μ₁ ⊗ μ₂) = H μ₁ + H μ₂ + (1 - q) * H μ₁ * H μ₂`. -/
def Postulate4QDom (H : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → ℝ) (q : ℝ)
    (D : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → Prop) : Prop :=
  ∀ {X Y : Type u} [MeasurableSpace X] [MeasurableSpace Y]
    (μ₁ ν₁ : Measure X) (μ₂ ν₂ : Measure Y)
    [NeZero μ₁] [IsFiniteMeasure μ₁] [NeZero ν₁] [IsFiniteMeasure ν₁]
    [NeZero μ₂] [IsFiniteMeasure μ₂] [NeZero ν₂] [IsFiniteMeasure ν₂],
    μ₁ ≪ ν₁ → μ₂ ≪ ν₂ → D μ₁ ν₁ → D μ₂ ν₂ → D (μ₁.prod μ₂) (ν₁.prod ν₂) →
    H (μ₁.prod μ₂) (ν₁.prod ν₂) = H μ₁ ν₁ + H μ₂ ν₂ + (1 - q) * H μ₁ ν₁ * H μ₂ ν₂

/-- Definitional expansion of `Postulate4QDom`. -/
theorem postulate4QDom_def (H : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → ℝ)
    (q : ℝ) (D : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → Prop) :
    Postulate4QDom H q D ↔
      ∀ {X Y : Type u} [MeasurableSpace X] [MeasurableSpace Y]
        (μ₁ ν₁ : Measure X) (μ₂ ν₂ : Measure Y)
        [NeZero μ₁] [IsFiniteMeasure μ₁] [NeZero ν₁] [IsFiniteMeasure ν₁]
        [NeZero μ₂] [IsFiniteMeasure μ₂] [NeZero ν₂] [IsFiniteMeasure ν₂],
        μ₁ ≪ ν₁ → μ₂ ≪ ν₂ → D μ₁ ν₁ → D μ₂ ν₂ → D (μ₁.prod μ₂) (ν₁.prod ν₂) →
        H (μ₁.prod μ₂) (ν₁.prod ν₂) =
          H μ₁ ν₁ + H μ₂ ν₂ + (1 - q) * H μ₁ ν₁ * H μ₂ ν₂ := by rfl

/-- **Postulate 4_q (q-Additivity)** on all nonzero finite reference pairs `μᵢ ≪ νᵢ`. -/
def Postulate4Q (H : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → ℝ) (q : ℝ) :
    Prop :=
  Postulate4QDom H q (fun _ _ ↦ True)

/-- Definitional expansion of `Postulate4Q`. -/
theorem postulate4Q_def (H : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → ℝ)
    (q : ℝ) :
    Postulate4Q H q ↔
      ∀ {X Y : Type u} [MeasurableSpace X] [MeasurableSpace Y]
        (μ₁ ν₁ : Measure X) (μ₂ ν₂ : Measure Y)
        [NeZero μ₁] [IsFiniteMeasure μ₁] [NeZero ν₁] [IsFiniteMeasure ν₁]
        [NeZero μ₂] [IsFiniteMeasure μ₂] [NeZero ν₂] [IsFiniteMeasure ν₂],
        μ₁ ≪ ν₁ → μ₂ ≪ ν₂ →
        H (μ₁.prod μ₂) (ν₁.prod ν₂) = H μ₁ ν₁ + H μ₂ ν₂ + (1 - q) * H μ₁ ν₁ * H μ₂ ν₂ := by
  simp [Postulate4Q, Postulate4QDom]

/-- Apply `Postulate4Q` directly without `True` domain hypotheses. -/
theorem postulate4Q_apply
    {H : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → ℝ} {q : ℝ}
    (h4q : Postulate4Q H q) {X Y : Type u} [MeasurableSpace X] [MeasurableSpace Y]
    (μ₁ ν₁ : Measure X) (μ₂ ν₂ : Measure Y)
    [NeZero μ₁] [IsFiniteMeasure μ₁] [NeZero ν₁] [IsFiniteMeasure ν₁]
    [NeZero μ₂] [IsFiniteMeasure μ₂] [NeZero ν₂] [IsFiniteMeasure ν₂]
    (h1 : μ₁ ≪ ν₁) (h2 : μ₂ ≪ ν₂) :
    H (μ₁.prod μ₂) (ν₁.prod ν₂) = H μ₁ ν₁ + H μ₂ ν₂ + (1 - q) * H μ₁ ν₁ * H μ₂ ν₂ :=
  h4q μ₁ ν₁ μ₂ ν₂ h1 h2 trivial trivial trivial

/-- Auxiliary log-quasi-mean functional `tilde H_g(f, (X, μ)) = -log M_g(f, (X, μ))`. -/
noncomputable def tildeGenGEntropy (g : ℝ → ℝ) {X : Type*} [MeasurableSpace X]
    (f : X → ℝ) (μ : Measure X) : ℝ :=
  -Real.log (quasiArithmeticMean g f μ)

/-- Definitional expansion of `tildeGenGEntropy`. -/
theorem tildeGenGEntropy_def (g : ℝ → ℝ) {X : Type*} [MeasurableSpace X]
    (f : X → ℝ) (μ : Measure X) :
    tildeGenGEntropy g f μ = -Real.log (quasiArithmeticMean g f μ) := by rfl

/-- **Postulate 4_int (Internal Additivity)** for generalized `g`-means on positive measurable
functions: `tilde H_g(f * f', μ) = tilde H_g(f, μ) + tilde H_g(f', μ)`. -/
def Postulate4Int (g : ℝ → ℝ) : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] (μ : Measure X) [NeZero μ] [IsFiniteMeasure μ]
    (f f' : X → ℝ),
    Measurable f → Measurable f' → (∀ᵐ x ∂μ, 0 < f x) → (∀ᵐ x ∂μ, 0 < f' x) →
    Integrable (fun x ↦ g (f x)) μ → Integrable (fun x ↦ g (f' x)) μ →
    Integrable (fun x ↦ g (f x * f' x)) μ →
    tildeGenGEntropy g (fun x ↦ f x * f' x) μ = tildeGenGEntropy g f μ + tildeGenGEntropy g f' μ

/-- Definitional expansion of `Postulate4Int`. -/
theorem postulate4Int_def (g : ℝ → ℝ) :
    Postulate4Int.{u} g ↔
      ∀ {X : Type u} [MeasurableSpace X] (μ : Measure X) [NeZero μ] [IsFiniteMeasure μ]
        (f f' : X → ℝ),
        Measurable f → Measurable f' → (∀ᵐ x ∂μ, 0 < f x) → (∀ᵐ x ∂μ, 0 < f' x) →
        Integrable (fun x ↦ g (f x)) μ → Integrable (fun x ↦ g (f' x)) μ →
        Integrable (fun x ↦ g (f x * f' x)) μ →
        tildeGenGEntropy g (fun x ↦ f x * f' x) μ =
          tildeGenGEntropy g f μ + tildeGenGEntropy g f' μ := by rfl

/-- **Postulate 5 on a domain `D` (Arithmetic Mean Value)**: disjoint-sum composition via
arithmetic average on pairs inside `D`. -/
def Postulate5Dom (H : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → ℝ)
    (D : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → Prop) : Prop :=
  ∀ {X Y : Type u} [MeasurableSpace X] [MeasurableSpace Y]
    (μ₁ ν₁ : Measure X) (μ₂ ν₂ : Measure Y)
    [NeZero μ₁] [IsFiniteMeasure μ₁] [NeZero ν₁] [IsFiniteMeasure ν₁]
    [NeZero μ₂] [IsFiniteMeasure μ₂] [NeZero ν₂] [IsFiniteMeasure ν₂],
    μ₁ ≪ ν₁ → μ₂ ≪ ν₂ → D μ₁ ν₁ → D μ₂ ν₂ →
    D (disjointSum μ₁ μ₂) (disjointSumRef μ₁ ν₁ μ₂ ν₂) →
    H (disjointSum μ₁ μ₂) (disjointSumRef μ₁ ν₁ μ₂ ν₂) =
      (μ₁.real Set.univ * H μ₁ ν₁ + μ₂.real Set.univ * H μ₂ ν₂) /
        (μ₁.real Set.univ + μ₂.real Set.univ)

/-- Definitional expansion of `Postulate5Dom`. -/
theorem postulate5Dom_def (H : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → ℝ)
    (D : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → Prop) :
    Postulate5Dom H D ↔
      ∀ {X Y : Type u} [MeasurableSpace X] [MeasurableSpace Y]
        (μ₁ ν₁ : Measure X) (μ₂ ν₂ : Measure Y)
        [NeZero μ₁] [IsFiniteMeasure μ₁] [NeZero ν₁] [IsFiniteMeasure ν₁]
        [NeZero μ₂] [IsFiniteMeasure μ₂] [NeZero ν₂] [IsFiniteMeasure ν₂],
        μ₁ ≪ ν₁ → μ₂ ≪ ν₂ → D μ₁ ν₁ → D μ₂ ν₂ →
        D (disjointSum μ₁ μ₂) (disjointSumRef μ₁ ν₁ μ₂ ν₂) →
        H (disjointSum μ₁ μ₂) (disjointSumRef μ₁ ν₁ μ₂ ν₂) =
          (μ₁.real Set.univ * H μ₁ ν₁ + μ₂.real Set.univ * H μ₂ ν₂) /
            (μ₁.real Set.univ + μ₂.real Set.univ) := by rfl

/-- **Postulate 5 (Arithmetic Mean Value)**: disjoint-sum composition via arithmetic average. -/
def Postulate5 (H : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → ℝ) : Prop :=
  Postulate5Dom H (fun _ _ ↦ True)

/-- Definitional expansion of `Postulate5`. -/
theorem postulate5_def (H : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → ℝ) :
    Postulate5 H ↔
      ∀ {X Y : Type u} [MeasurableSpace X] [MeasurableSpace Y]
        (μ₁ ν₁ : Measure X) (μ₂ ν₂ : Measure Y)
        [NeZero μ₁] [IsFiniteMeasure μ₁] [NeZero ν₁] [IsFiniteMeasure ν₁]
        [NeZero μ₂] [IsFiniteMeasure μ₂] [NeZero ν₂] [IsFiniteMeasure ν₂],
        μ₁ ≪ ν₁ → μ₂ ≪ ν₂ →
        H (disjointSum μ₁ μ₂) (disjointSumRef μ₁ ν₁ μ₂ ν₂) =
          (μ₁.real Set.univ * H μ₁ ν₁ + μ₂.real Set.univ * H μ₂ ν₂) /
            (μ₁.real Set.univ + μ₂.real Set.univ) := by simp [Postulate5, Postulate5Dom]

/-- **Postulate 5' on a domain `D` (Generalized Mean Value)** with explicit interval `I` and
generator `φ`. -/
def Postulate5PrimeOnDom (H : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → ℝ)
    (D : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → Prop)
    (I : Set ℝ) (φ : ℝ → ℝ) : Prop :=
  Convex ℝ I ∧ ContinuousOn φ I ∧ (StrictMonoOn φ I ∨ StrictAntiOn φ I) ∧
    (∀ {X : Type u} [MeasurableSpace X] (μ ν : Measure X)
        [NeZero μ] [IsFiniteMeasure μ] [NeZero ν] [IsFiniteMeasure ν],
      μ ≪ ν → D μ ν → H μ ν ∈ I) ∧
    (∀ {X Y : Type u} [MeasurableSpace X] [MeasurableSpace Y]
        (μ₁ ν₁ : Measure X) (μ₂ ν₂ : Measure Y)
        [NeZero μ₁] [IsFiniteMeasure μ₁] [NeZero ν₁] [IsFiniteMeasure ν₁]
        [NeZero μ₂] [IsFiniteMeasure μ₂] [NeZero ν₂] [IsFiniteMeasure ν₂],
      μ₁ ≪ ν₁ → μ₂ ≪ ν₂ → D μ₁ ν₁ → D μ₂ ν₂ →
      D (disjointSum μ₁ μ₂) (disjointSumRef μ₁ ν₁ μ₂ ν₂) →
      H (disjointSum μ₁ μ₂) (disjointSumRef μ₁ ν₁ μ₂ ν₂) =
        Real.invOnSet φ I
          ((μ₁.real Set.univ * φ (H μ₁ ν₁) + μ₂.real Set.univ * φ (H μ₂ ν₂)) /
            (μ₁.real Set.univ + μ₂.real Set.univ)))

/-- Definitional expansion of `Postulate5PrimeOnDom`. -/
theorem postulate5PrimeOnDom_def
    (H : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → ℝ)
    (D : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → Prop)
    (I : Set ℝ) (φ : ℝ → ℝ) :
    Postulate5PrimeOnDom H D I φ ↔
      Convex ℝ I ∧ ContinuousOn φ I ∧ (StrictMonoOn φ I ∨ StrictAntiOn φ I) ∧
        (∀ {X : Type u} [MeasurableSpace X] (μ ν : Measure X)
            [NeZero μ] [IsFiniteMeasure μ] [NeZero ν] [IsFiniteMeasure ν],
          μ ≪ ν → D μ ν → H μ ν ∈ I) ∧
        (∀ {X Y : Type u} [MeasurableSpace X] [MeasurableSpace Y]
            (μ₁ ν₁ : Measure X) (μ₂ ν₂ : Measure Y)
            [NeZero μ₁] [IsFiniteMeasure μ₁] [NeZero ν₁] [IsFiniteMeasure ν₁]
            [NeZero μ₂] [IsFiniteMeasure μ₂] [NeZero ν₂] [IsFiniteMeasure ν₂],
          μ₁ ≪ ν₁ → μ₂ ≪ ν₂ → D μ₁ ν₁ → D μ₂ ν₂ →
          D (disjointSum μ₁ μ₂) (disjointSumRef μ₁ ν₁ μ₂ ν₂) →
          H (disjointSum μ₁ μ₂) (disjointSumRef μ₁ ν₁ μ₂ ν₂) =
            Real.invOnSet φ I
              ((μ₁.real Set.univ * φ (H μ₁ ν₁) + μ₂.real Set.univ * φ (H μ₂ ν₂)) /
                (μ₁.real Set.univ + μ₂.real Set.univ))) := by rfl

/-- **Postulate 5' (Generalized Mean Value) with explicit interval `I` and generator `φ`**. -/
def Postulate5PrimeOn (H : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → ℝ)
    (I : Set ℝ) (φ : ℝ → ℝ) : Prop :=
  Postulate5PrimeOnDom H (fun _ _ ↦ True) I φ

/-- Definitional expansion of `Postulate5PrimeOn`. -/
theorem postulate5PrimeOn_def
    (H : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → ℝ) (I : Set ℝ) (φ : ℝ → ℝ) :
    Postulate5PrimeOn H I φ ↔
      Convex ℝ I ∧ ContinuousOn φ I ∧ (StrictMonoOn φ I ∨ StrictAntiOn φ I) ∧
        (∀ {X : Type u} [MeasurableSpace X] (μ ν : Measure X)
            [NeZero μ] [IsFiniteMeasure μ] [NeZero ν] [IsFiniteMeasure ν],
          μ ≪ ν → H μ ν ∈ I) ∧
        (∀ {X Y : Type u} [MeasurableSpace X] [MeasurableSpace Y]
            (μ₁ ν₁ : Measure X) (μ₂ ν₂ : Measure Y)
            [NeZero μ₁] [IsFiniteMeasure μ₁] [NeZero ν₁] [IsFiniteMeasure ν₁]
            [NeZero μ₂] [IsFiniteMeasure μ₂] [NeZero ν₂] [IsFiniteMeasure ν₂],
          μ₁ ≪ ν₁ → μ₂ ≪ ν₂ →
          H (disjointSum μ₁ μ₂) (disjointSumRef μ₁ ν₁ μ₂ ν₂) =
            Real.invOnSet φ I
              ((μ₁.real Set.univ * φ (H μ₁ ν₁) + μ₂.real Set.univ * φ (H μ₂ ν₂)) /
                (μ₁.real Set.univ + μ₂.real Set.univ))) := by
  simp [Postulate5PrimeOn, Postulate5PrimeOnDom]

/-- **Postulate 5' on a domain `D`**: existence of `I` and `φ` satisfying
`Postulate5PrimeOnDom H D I φ`. -/
def Postulate5PrimeDom (H : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → ℝ)
    (D : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → Prop) : Prop :=
  ∃ I : Set ℝ, ∃ φ : ℝ → ℝ, Postulate5PrimeOnDom H D I φ

/-- Definitional expansion of `Postulate5PrimeDom`. -/
theorem postulate5PrimeDom_def (H : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → ℝ)
    (D : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → Prop) :
    Postulate5PrimeDom H D ↔ ∃ I : Set ℝ, ∃ φ : ℝ → ℝ, Postulate5PrimeOnDom H D I φ := by rfl

/-- **Postulate 5' (Generalized Mean Value)**: existence of a convex image interval `I` and a
continuous strictly monotone generator `φ` on `I`. -/
def Postulate5Prime (H : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → ℝ) : Prop :=
  Postulate5PrimeDom H (fun _ _ ↦ True)

/-- Definitional expansion of `Postulate5Prime`. -/
theorem postulate5Prime_def (H : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → ℝ) :
    Postulate5Prime H ↔ ∃ I : Set ℝ, ∃ φ : ℝ → ℝ, Postulate5PrimeOn H I φ := by rfl

/-- **Postulate B on a domain `D` (Intensivity)**: equal-entropy summands yield the same
disjoint-sum entropy on pairs in `D`. -/
def PostulateBDom (H : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → ℝ)
    (D : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → Prop) : Prop :=
  ∀ {X Y : Type u} [MeasurableSpace X] [MeasurableSpace Y]
    (μ₁ ν₁ : Measure X) (μ₂ ν₂ : Measure Y)
    [NeZero μ₁] [IsFiniteMeasure μ₁] [NeZero ν₁] [IsFiniteMeasure ν₁]
    [NeZero μ₂] [IsFiniteMeasure μ₂] [NeZero ν₂] [IsFiniteMeasure ν₂],
    μ₁ ≪ ν₁ → μ₂ ≪ ν₂ → D μ₁ ν₁ → D μ₂ ν₂ →
    D (disjointSum μ₁ μ₂) (disjointSumRef μ₁ ν₁ μ₂ ν₂) → H μ₁ ν₁ = H μ₂ ν₂ →
    H (disjointSum μ₁ μ₂) (disjointSumRef μ₁ ν₁ μ₂ ν₂) = H μ₁ ν₁

/-- Definitional expansion of `PostulateBDom`. -/
theorem postulateBDom_def (H : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → ℝ)
    (D : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → Prop) :
    PostulateBDom H D ↔
      ∀ {X Y : Type u} [MeasurableSpace X] [MeasurableSpace Y]
        (μ₁ ν₁ : Measure X) (μ₂ ν₂ : Measure Y)
        [NeZero μ₁] [IsFiniteMeasure μ₁] [NeZero ν₁] [IsFiniteMeasure ν₁]
        [NeZero μ₂] [IsFiniteMeasure μ₂] [NeZero ν₂] [IsFiniteMeasure ν₂],
        μ₁ ≪ ν₁ → μ₂ ≪ ν₂ → D μ₁ ν₁ → D μ₂ ν₂ →
        D (disjointSum μ₁ μ₂) (disjointSumRef μ₁ ν₁ μ₂ ν₂) → H μ₁ ν₁ = H μ₂ ν₂ →
        H (disjointSum μ₁ μ₂) (disjointSumRef μ₁ ν₁ μ₂ ν₂) = H μ₁ ν₁ := by rfl

/-- **Postulate B (Intensivity)**: equal-entropy summands yield the same disjoint-sum entropy. -/
def PostulateB (H : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → ℝ) : Prop :=
  PostulateBDom H (fun _ _ ↦ True)

/-- Definitional expansion of `PostulateB`. -/
theorem postulateB_def (H : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → ℝ) :
    PostulateB H ↔
      ∀ {X Y : Type u} [MeasurableSpace X] [MeasurableSpace Y]
        (μ₁ ν₁ : Measure X) (μ₂ ν₂ : Measure Y)
        [NeZero μ₁] [IsFiniteMeasure μ₁] [NeZero ν₁] [IsFiniteMeasure ν₁]
        [NeZero μ₂] [IsFiniteMeasure μ₂] [NeZero ν₂] [IsFiniteMeasure ν₂],
        μ₁ ≪ ν₁ → μ₂ ≪ ν₂ → H μ₁ ν₁ = H μ₂ ν₂ →
        H (disjointSum μ₁ μ₂) (disjointSumRef μ₁ ν₁ μ₂ ν₂) = H μ₁ ν₁ := by
  simp [PostulateB, PostulateBDom]

/-- **Postulate C on a domain `D` (Structural Compatibility)**: the disjoint-sum entropy depends
only on total masses and component entropies across pairs in `D`. -/
def PostulateCDom (H : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → ℝ)
    (D : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → Prop) : Prop :=
  ∀ {X₁ Y₁ X₂ Y₂ : Type u}
    [MeasurableSpace X₁] [MeasurableSpace Y₁] [MeasurableSpace X₂] [MeasurableSpace Y₂]
    (μ₁ ν₁ : Measure X₁) (μ₂ ν₂ : Measure Y₁) (μ₁' ν₁' : Measure X₂) (μ₂' ν₂' : Measure Y₂)
    [NeZero μ₁] [IsFiniteMeasure μ₁] [NeZero ν₁] [IsFiniteMeasure ν₁]
    [NeZero μ₂] [IsFiniteMeasure μ₂] [NeZero ν₂] [IsFiniteMeasure ν₂]
    [NeZero μ₁'] [IsFiniteMeasure μ₁'] [NeZero ν₁'] [IsFiniteMeasure ν₁']
    [NeZero μ₂'] [IsFiniteMeasure μ₂'] [NeZero ν₂'] [IsFiniteMeasure ν₂'],
    μ₁ ≪ ν₁ → μ₂ ≪ ν₂ → μ₁' ≪ ν₁' → μ₂' ≪ ν₂' →
    D μ₁ ν₁ → D μ₂ ν₂ → D μ₁' ν₁' → D μ₂' ν₂' →
    D (disjointSum μ₁ μ₂) (disjointSumRef μ₁ ν₁ μ₂ ν₂) →
    D (disjointSum μ₁' μ₂') (disjointSumRef μ₁' ν₁' μ₂' ν₂') →
    μ₁.real Set.univ = μ₁'.real Set.univ → μ₂.real Set.univ = μ₂'.real Set.univ →
    H μ₁ ν₁ = H μ₁' ν₁' → H μ₂ ν₂ = H μ₂' ν₂' →
    H (disjointSum μ₁ μ₂) (disjointSumRef μ₁ ν₁ μ₂ ν₂) =
      H (disjointSum μ₁' μ₂') (disjointSumRef μ₁' ν₁' μ₂' ν₂')

/-- Definitional expansion of `PostulateCDom`. -/
theorem postulateCDom_def (H : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → ℝ)
    (D : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → Prop) :
    PostulateCDom H D ↔
      ∀ {X₁ Y₁ X₂ Y₂ : Type u}
        [MeasurableSpace X₁] [MeasurableSpace Y₁] [MeasurableSpace X₂] [MeasurableSpace Y₂]
        (μ₁ ν₁ : Measure X₁) (μ₂ ν₂ : Measure Y₁)
        (μ₁' ν₁' : Measure X₂) (μ₂' ν₂' : Measure Y₂)
        [NeZero μ₁] [IsFiniteMeasure μ₁] [NeZero ν₁] [IsFiniteMeasure ν₁]
        [NeZero μ₂] [IsFiniteMeasure μ₂] [NeZero ν₂] [IsFiniteMeasure ν₂]
        [NeZero μ₁'] [IsFiniteMeasure μ₁'] [NeZero ν₁'] [IsFiniteMeasure ν₁']
        [NeZero μ₂'] [IsFiniteMeasure μ₂'] [NeZero ν₂'] [IsFiniteMeasure ν₂'],
        μ₁ ≪ ν₁ → μ₂ ≪ ν₂ → μ₁' ≪ ν₁' → μ₂' ≪ ν₂' →
        D μ₁ ν₁ → D μ₂ ν₂ → D μ₁' ν₁' → D μ₂' ν₂' →
        D (disjointSum μ₁ μ₂) (disjointSumRef μ₁ ν₁ μ₂ ν₂) →
        D (disjointSum μ₁' μ₂') (disjointSumRef μ₁' ν₁' μ₂' ν₂') →
        μ₁.real Set.univ = μ₁'.real Set.univ → μ₂.real Set.univ = μ₂'.real Set.univ →
        H μ₁ ν₁ = H μ₁' ν₁' → H μ₂ ν₂ = H μ₂' ν₂' →
        H (disjointSum μ₁ μ₂) (disjointSumRef μ₁ ν₁ μ₂ ν₂) =
          H (disjointSum μ₁' μ₂') (disjointSumRef μ₁' ν₁' μ₂' ν₂') := by rfl

/-- **Postulate C (Structural Compatibility)**: the disjoint-sum entropy depends only on the
total masses and component entropies. -/
def PostulateC (H : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → ℝ) : Prop :=
  PostulateCDom H (fun _ _ ↦ True)

/-- Definitional expansion of `PostulateC`. -/
theorem postulateC_def (H : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → ℝ) :
    PostulateC H ↔
      ∀ {X₁ Y₁ X₂ Y₂ : Type u}
        [MeasurableSpace X₁] [MeasurableSpace Y₁] [MeasurableSpace X₂] [MeasurableSpace Y₂]
        (μ₁ ν₁ : Measure X₁) (μ₂ ν₂ : Measure Y₁)
        (μ₁' ν₁' : Measure X₂) (μ₂' ν₂' : Measure Y₂)
        [NeZero μ₁] [IsFiniteMeasure μ₁] [NeZero ν₁] [IsFiniteMeasure ν₁]
        [NeZero μ₂] [IsFiniteMeasure μ₂] [NeZero ν₂] [IsFiniteMeasure ν₂]
        [NeZero μ₁'] [IsFiniteMeasure μ₁'] [NeZero ν₁'] [IsFiniteMeasure ν₁']
        [NeZero μ₂'] [IsFiniteMeasure μ₂'] [NeZero ν₂'] [IsFiniteMeasure ν₂'],
        μ₁ ≪ ν₁ → μ₂ ≪ ν₂ → μ₁' ≪ ν₁' → μ₂' ≪ ν₂' →
        μ₁.real Set.univ = μ₁'.real Set.univ → μ₂.real Set.univ = μ₂'.real Set.univ →
        H μ₁ ν₁ = H μ₁' ν₁' → H μ₂ ν₂ = H μ₂' ν₂' →
        H (disjointSum μ₁ μ₂) (disjointSumRef μ₁ ν₁ μ₂ ν₂) =
          H (disjointSum μ₁' μ₂') (disjointSumRef μ₁' ν₁' μ₂' ν₂') := by
  simp [PostulateC, PostulateCDom]

/-- **Effective-support invariance on a domain `D`** (Section 2.2 / Theorem `thm:ent-char`):
identifying `(μ, (X, ν))` with its restriction to `Y = {x | 0 < (dμ/dν)(x)}` on `D`. -/
def EffectiveSupportInvariantDom
    (H : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → ℝ)
    (D : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → Prop) : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] (μ ν : Measure X)
    [NeZero μ] [IsFiniteMeasure μ] [NeZero ν] [IsFiniteMeasure ν],
    μ ≪ ν → D μ ν → H μ ν = H (effectiveMeasure μ ν) (effectiveRefMeasure μ ν)

/-- Definitional expansion of `EffectiveSupportInvariantDom`. -/
theorem effectiveSupportInvariantDom_def
    (H : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → ℝ)
    (D : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → Prop) :
    EffectiveSupportInvariantDom H D ↔
      ∀ {X : Type u} [MeasurableSpace X] (μ ν : Measure X)
        [NeZero μ] [IsFiniteMeasure μ] [NeZero ν] [IsFiniteMeasure ν],
        μ ≪ ν → D μ ν → H μ ν = H (effectiveMeasure μ ν) (effectiveRefMeasure μ ν) := by rfl

/-- **Effective-support invariance** (Section 2.2 / Theorem `thm:ent-char`): identifying
`(μ, (X, ν))` with its restriction to `Y = {x | 0 < (dμ/dν)(x)}`. -/
def EffectiveSupportInvariant
    (H : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → ℝ) : Prop :=
  EffectiveSupportInvariantDom H (fun _ _ ↦ True)

/-- Definitional expansion of `EffectiveSupportInvariant`. -/
theorem effectiveSupportInvariant_def
    (H : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → ℝ) :
    EffectiveSupportInvariant H ↔
      ∀ {X : Type u} [MeasurableSpace X] (μ ν : Measure X)
        [NeZero μ] [IsFiniteMeasure μ] [NeZero ν] [IsFiniteMeasure ν],
        μ ≪ ν → H μ ν = H (effectiveMeasure μ ν) (effectiveRefMeasure μ ν) := by
  simp [EffectiveSupportInvariant, EffectiveSupportInvariantDom]

/-- Unrestricted `EffectiveSupportInvariant` restricts to `EffectiveSupportInvariantDom` on any
domain `D`. -/
theorem effectiveSupportInvariant_imp_dom
    {H : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → ℝ}
    (hEff : EffectiveSupportInvariant.{u} H)
    (D : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → Prop) :
    EffectiveSupportInvariantDom.{u} H D :=
  fun μ ν _ _ _ _ hμν _ ↦ hEff μ ν hμν trivial

/-- Reference measure `dν_f := (μ(X) * f)⁻¹ dμ` from `def:simple-density-continuity`. -/
noncomputable def invWeightedRef {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f : X → ℝ) : Measure X :=
  μ.withDensity (fun x ↦ ENNReal.ofReal (μ.real Set.univ * f x)⁻¹)

/-- Definitional expansion of `invWeightedRef`. -/
theorem invWeightedRef_def {X : Type*} [MeasurableSpace X] (μ : Measure X) (f : X → ℝ) :
    invWeightedRef μ f = μ.withDensity (fun x ↦ ENNReal.ofReal (μ.real Set.univ * f x)⁻¹) := by
  rfl

/-- `invWeightedRef μ f` is finite when `f > 0` and `f⁻¹` is `μ`-integrable. -/
theorem invWeightedRef_isFinite {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [NeZero μ] [IsFiniteMeasure μ] {f : X → ℝ} (hf_pos : ∀ x, 0 < f x)
    (hf_inv : Integrable (fun x ↦ (f x)⁻¹) μ) :
    IsFiniteMeasure (invWeightedRef μ f) := by
  have hm : 0 < μ.real Set.univ := ENNReal.toReal_pos (NeZero.ne (μ Set.univ))
    (measure_ne_top μ _)
  have hint : Integrable (fun x ↦ (μ.real Set.univ * f x)⁻¹) μ := by
    have heq : (fun x ↦ (μ.real Set.univ * f x)⁻¹) = fun x ↦ (μ.real Set.univ)⁻¹ * (f x)⁻¹ := by
      ext x; rw [mul_inv]
    rw [heq]
    exact hf_inv.const_mul _
  have hnn : 0 ≤ᵐ[μ] fun x ↦ (μ.real Set.univ * f x)⁻¹ :=
    Eventually.of_forall fun x ↦ (inv_pos.mpr (mul_pos hm (hf_pos x))).le
  have hlt : ∫⁻ x, ENNReal.ofReal (μ.real Set.univ * f x)⁻¹ ∂μ < ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn]
    exact ENNReal.ofReal_lt_top
  rw [invWeightedRef_def]
  exact ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]; exact hlt⟩

/-- `invWeightedRef μ f` is nonzero when `μ` is nonzero finite, measurable `f > 0`. -/
theorem invWeightedRef_neZero {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [NeZero μ] [IsFiniteMeasure μ] {f : X → ℝ} (hf_meas : Measurable f) (hf_pos : ∀ x, 0 < f x) :
    NeZero (invWeightedRef μ f) := by
  have hm : 0 < μ.real Set.univ := ENNReal.toReal_pos (NeZero.ne (μ Set.univ))
    (measure_ne_top μ _)
  have hmeas_w : Measurable (fun x ↦ ENNReal.ofReal (μ.real Set.univ * f x)⁻¹) :=
    ((measurable_const.mul hf_meas).inv).ennreal_ofReal
  refine ⟨fun h ↦ ?_⟩
  have h0 : invWeightedRef μ f Set.univ = 0 := by rw [h]; rfl
  rw [invWeightedRef_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_eq_zero_iff hmeas_w] at h0
  obtain ⟨x, hx⟩ := h0.exists
  exact (ENNReal.ofReal_pos.mpr (inv_pos.mpr (mul_pos hm (hf_pos x)))).ne' hx

/-- `μ ≪ invWeightedRef μ f` when `μ` is nonzero finite, measurable `f > 0`. -/
theorem ac_invWeightedRef {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [NeZero μ] [IsFiniteMeasure μ] {f : X → ℝ} (hf_meas : Measurable f) (hf_pos : ∀ x, 0 < f x) :
    μ ≪ invWeightedRef μ f := by
  have hm : 0 < μ.real Set.univ := ENNReal.toReal_pos (NeZero.ne (μ Set.univ))
    (measure_ne_top μ _)
  have hmeas_w : Measurable (fun x ↦ ENNReal.ofReal (μ.real Set.univ * f x)⁻¹) :=
    ((measurable_const.mul hf_meas).inv).ennreal_ofReal
  refine Measure.AbsolutelyContinuous.mk fun s hs hs0 ↦ ?_
  rw [invWeightedRef_def, withDensity_apply _ hs, setLIntegral_eq_zero_iff hs hmeas_w] at hs0
  have hnot : ∀ᵐ x ∂μ, x ∉ s := by
    filter_upwards [hs0] with x hxs hx_mem
    exact (ENNReal.ofReal_pos.mpr (inv_pos.mpr (mul_pos hm (hf_pos x)))).ne' (hxs hx_mem)
  simpa [ae_iff] using hnot

/-- `invWeightedRef μ f ≪ μ`. -/
theorem invWeightedRef_ac {X : Type*} [MeasurableSpace X] (μ : Measure X) (f : X → ℝ) :
    invWeightedRef μ f ≪ μ := by
  rw [invWeightedRef_def]
  exact withDensity_absolutelyContinuous _ _

/-- Normalized Radon–Nikodym derivative of `μ` with respect to `invWeightedRef μ f` equals `f`
`μ`-a.e. -/
theorem normRnDeriv_invWeightedRef {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [NeZero μ] [IsFiniteMeasure μ] {f : X → ℝ} (hf_meas : Measurable f) (hf_pos : ∀ x, 0 < f x)
    (hf_inv : Integrable (fun x ↦ (f x)⁻¹) μ) :
    ∀ᵐ x ∂μ, normRnDeriv μ (invWeightedRef μ f) x = f x := by
  have hm : 0 < μ.real Set.univ := ENNReal.toReal_pos (NeZero.ne (μ Set.univ))
    (measure_ne_top μ _)
  have hfin : IsFiniteMeasure (invWeightedRef μ f) := invWeightedRef_isFinite hf_pos hf_inv
  let w : X → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (μ.real Set.univ * f x)⁻¹
  let v : X → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (μ.real Set.univ * f x)
  have hw_meas : Measurable w := (hf_meas.const_mul _).inv.ennreal_ofReal
  have hv_meas : Measurable v := (hf_meas.const_mul _).ennreal_ofReal
  have hμ_eq : μ = (invWeightedRef μ f).withDensity v := by
    rw [invWeightedRef_def, ← withDensity_mul μ hw_meas hv_meas]
    have hmul : w * v = 1 := by
      ext x
      have hpos : 0 < μ.real Set.univ * f x := mul_pos hm (hf_pos x)
      rw [Pi.mul_apply, Pi.one_apply]
      dsimp [w, v]
      rw [← ENNReal.ofReal_mul (inv_pos.mpr hpos).le, inv_mul_cancel₀ hpos.ne', ENNReal.ofReal_one]
    rw [hmul, withDensity_one]
  let ν := invWeightedRef μ f
  have hμ_eq : μ = ν.withDensity v := by
    change μ = (invWeightedRef μ f).withDensity v
    rw [invWeightedRef_def, ← withDensity_mul μ hw_meas hv_meas]
    have hmul : w * v = 1 := by
      ext x
      have hpos : 0 < μ.real Set.univ * f x := mul_pos hm (hf_pos x)
      rw [Pi.mul_apply, Pi.one_apply]
      dsimp [w, v]
      rw [← ENNReal.ofReal_mul (inv_pos.mpr hpos).le, inv_mul_cancel₀ hpos.ne', ENNReal.ofReal_one]
    rw [hmul, withDensity_one]
  have hrn : μ.rnDeriv ν =ᵐ[ν] v := by
    rw [hμ_eq]
    exact Measure.rnDeriv_withDensity ν hv_meas
  filter_upwards [ac_invWeightedRef hf_meas hf_pos hrn] with x hx
  rw [normRnDeriv_def, hx]
  dsimp [v]
  rw [ENNReal.toReal_ofReal (mul_pos hm (hf_pos x)).le, inv_mul_cancel_left₀ hm.ne']

/-- Whenever `μ ≪ ν` and `0 < (dμ/dν).toReal` `ν`-a.e.,
`invWeightedRef μ (normRnDeriv μ ν) = ν`. -/
theorem invWeightedRef_normRnDeriv {X : Type*} [MeasurableSpace X] {μ ν : Measure X}
    [NeZero μ] [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμν : μ ≪ ν)
    (hpos : ∀ᵐ x ∂ν, 0 < (μ.rnDeriv ν x).toReal) :
    invWeightedRef μ (normRnDeriv μ ν) = ν := by
  have hm : 0 < μ.real Set.univ := ENNReal.toReal_pos (NeZero.ne (μ Set.univ))
    (measure_ne_top μ _)
  have hμ_eq : ν.withDensity (μ.rnDeriv ν) = μ := Measure.withDensity_rnDeriv_eq μ ν hμν
  have h_step : invWeightedRef μ (normRnDeriv μ ν) =
      (ν.withDensity (μ.rnDeriv ν)).withDensity
        (fun x ↦ ENNReal.ofReal (μ.real Set.univ * normRnDeriv μ ν x)⁻¹) := by
    rw [invWeightedRef_def, hμ_eq]
  rw [h_step, ← withDensity_mul ν (f := μ.rnDeriv ν)
    (g := fun x ↦ ENNReal.ofReal (μ.real Set.univ * normRnDeriv μ ν x)⁻¹)
    (Measure.measurable_rnDeriv μ ν)
    ((measurable_const.mul (measurable_normRnDeriv μ ν)).inv.ennreal_ofReal)]
  have hprod : (μ.rnDeriv ν * fun x ↦ ENNReal.ofReal (μ.real Set.univ * normRnDeriv μ ν x)⁻¹) =ᵐ[ν]
      fun _ ↦ 1 := by
    filter_upwards [hpos, Measure.rnDeriv_lt_top μ ν] with x hx0 hxtop
    rw [Pi.mul_apply, normRnDeriv_def, ← mul_assoc, mul_inv_cancel₀ hm.ne', one_mul]
    have hne0 : μ.rnDeriv ν x ≠ 0 := fun h ↦ by simp [h] at hx0
    have h_ofReal : ENNReal.ofReal (μ.rnDeriv ν x).toReal = μ.rnDeriv ν x :=
      ENNReal.ofReal_toReal hxtop.ne
    have h_inv : ENNReal.ofReal ((μ.rnDeriv ν x).toReal)⁻¹ = (μ.rnDeriv ν x)⁻¹ := by
      rw [ENNReal.ofReal_inv_of_pos hx0, h_ofReal]
    rw [h_inv, ENNReal.mul_inv_cancel hne0 hxtop.ne]
  rw [withDensity_congr_ae hprod]
  change ν.withDensity 1 = ν
  exact withDensity_one

/-- Positive simple functions have `μ`-integrable reciprocals on finite measure spaces. -/
theorem simpleFunc_pos_integrable_inv {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] (f : SimpleFunc X ℝ) (hf_pos : ∀ x, 0 < f x) :
    Integrable (fun x ↦ (f x)⁻¹) μ := by
  have hmeas : Measurable (fun x ↦ (f x)⁻¹) := f.measurable.inv
  have hbound : ∃ C : ℝ, ∀ x, ‖(f x)⁻¹‖ ≤ C := by
    rcases isEmpty_or_nonempty X with hE | hNE
    · exact ⟨0, fun x ↦ (hE.false x).elim⟩
    · have hne : f.range.Nonempty := ⟨f hNE.some, SimpleFunc.mem_range_self _ _⟩
      obtain ⟨m, hm_mem, hm_min⟩ := f.range.exists_min_image id hne
      have hm_pos : 0 < m := by
        rcases SimpleFunc.mem_range.mp hm_mem with ⟨x₀, rfl⟩
        exact hf_pos x₀
      refine ⟨m⁻¹, fun x ↦ ?_⟩
      rw [Real.norm_of_nonneg (inv_pos.mpr (hf_pos x)).le]
      exact inv_anti₀ hm_pos (hm_min (f x) (SimpleFunc.mem_range_self _ _))
  obtain ⟨C, hC⟩ := hbound
  exact Integrable.of_bound hmeas.aestronglyMeasurable C (Eventually.of_forall hC)

/-- Normalized reciprocal `(normRnDeriv μ ν)⁻¹` is always `μ`-integrable for finite `μ ≪ ν`. -/
theorem integrable_inv_normRnDeriv {X : Type*} [MeasurableSpace X] {μ ν : Measure X}
    [NeZero μ] [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμν : μ ≪ ν) :
    Integrable (fun x ↦ (normRnDeriv μ ν x)⁻¹) μ := by
  have hm : 0 < μ.real Set.univ := ENNReal.toReal_pos (NeZero.ne (μ Set.univ))
    (measure_ne_top μ _)
  have hmeas : Measurable (fun x ↦ (normRnDeriv μ ν x)⁻¹) := (measurable_normRnDeriv μ ν).inv
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have h_ae : (fun x ↦ (‖(normRnDeriv μ ν x)⁻¹‖ₑ : ℝ≥0∞)) =ᵐ[μ]
      fun x ↦ ENNReal.ofReal (μ.real Set.univ) * (μ.rnDeriv ν x)⁻¹ := by
    filter_upwards [Measure.rnDeriv_pos hμν, hμν (Measure.rnDeriv_lt_top μ ν)] with x hx0 hxtop
    have hxpos : 0 < (μ.rnDeriv ν x).toReal := ENNReal.toReal_pos hx0.ne' hxtop.ne
    have hpos_norm : 0 < normRnDeriv μ ν x := by
      rw [normRnDeriv_def]
      exact mul_pos (inv_pos.mpr hm) hxpos
    rw [Real.eNorm_eq_ofReal_abs, abs_of_pos (inv_pos.mpr hpos_norm), normRnDeriv_def, mul_inv,
      inv_inv, ENNReal.ofReal_mul hm.le, ENNReal.ofReal_inv_of_pos hxpos,
      ENNReal.ofReal_toReal hxtop.ne]
  rw [lintegral_congr_ae h_ae]
  have hμ_eq : ν.withDensity (μ.rnDeriv ν) = μ := Measure.withDensity_rnDeriv_eq μ ν hμν
  calc ∫⁻ x, ENNReal.ofReal (μ.real Set.univ) * (μ.rnDeriv ν x)⁻¹ ∂μ
      = ENNReal.ofReal (μ.real Set.univ) * ∫⁻ x, (μ.rnDeriv ν x)⁻¹ ∂μ :=
        lintegral_const_mul _ (Measure.measurable_rnDeriv μ ν).inv
    _ = ENNReal.ofReal (μ.real Set.univ) *
          ∫⁻ x, μ.rnDeriv ν x * (μ.rnDeriv ν x)⁻¹ ∂ν := by
        congr 1
        have h_int_eq : ∫⁻ x, (μ.rnDeriv ν x)⁻¹ ∂μ =
            ∫⁻ x, (μ.rnDeriv ν x)⁻¹ ∂(ν.withDensity (μ.rnDeriv ν)) := by rw [hμ_eq]
        rw [h_int_eq]
        exact lintegral_withDensity_eq_lintegral_mul_non_measurable ν
          (Measure.measurable_rnDeriv μ ν) (Measure.rnDeriv_lt_top μ ν)
          (fun x ↦ (μ.rnDeriv ν x)⁻¹)
    _ ≤ ENNReal.ofReal (μ.real Set.univ) * ∫⁻ _, (1 : ℝ≥0∞) ∂ν := by
        refine mul_le_mul_right (lintegral_mono fun x ↦ ?_) _
        by_cases hx0 : μ.rnDeriv ν x = 0
        · simp [hx0]
        · by_cases hxtop : μ.rnDeriv ν x = ⊤
          · simp [hxtop]
          · rw [ENNReal.mul_inv_cancel hx0 hxtop]
    _ = ENNReal.ofReal (μ.real Set.univ) * ν Set.univ := by simp
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top ν _)

/-- **Simple-density continuity on a domain `D`** (`def:simple-density-continuity`): for `H`
satisfying Postulate 5' with generator `φ`, atomic scale `h`, and `g = φ ∘ h`, convergence of
`g(fₙ)` to `g(f)` in `L^1(μ / μ(X))` implies `H(μ, ν_{fₙ}) → H(μ, ν_f)` on pairs inside `D`. -/
def SimpleDensityContinuousDom
    (H : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → ℝ)
    (D : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → Prop)
    (φ : ℝ → ℝ) : Prop :=
  let h : ℝ → ℝ := atomicScale H
  let g : ℝ → ℝ := φ ∘ h
  ∀ {X : Type u} [MeasurableSpace X] (μ : Measure X) [NeZero μ] [IsFiniteMeasure μ]
    (f : X → ℝ),
    Measurable f → (∀ x, 0 < f x) → Integrable (fun x ↦ (f x)⁻¹) μ →
    Integrable (fun x ↦ g (f x)) μ → D μ (invWeightedRef μ f) →
    ∀ fₙ : ℕ → SimpleFunc X ℝ,
      (∀ n x, 0 < fₙ n x) → (∀ n, D μ (invWeightedRef μ (fₙ n))) →
      Tendsto (fun n ↦ (μ.real Set.univ)⁻¹ * ∫ x, |g (fₙ n x) - g (f x)| ∂μ) atTop (𝓝 0) →
      Tendsto (fun n ↦ H μ (invWeightedRef μ (fₙ n))) atTop (𝓝 (H μ (invWeightedRef μ f)))

/-- Definitional expansion of `SimpleDensityContinuousDom`. -/
theorem simpleDensityContinuousDom_def
    (H : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → ℝ)
    (D : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → Prop) (φ : ℝ → ℝ) :
    SimpleDensityContinuousDom H D φ ↔
      ∀ {X : Type u} [MeasurableSpace X] (μ : Measure X) [NeZero μ] [IsFiniteMeasure μ]
        (f : X → ℝ),
        Measurable f → (∀ x, 0 < f x) → Integrable (fun x ↦ (f x)⁻¹) μ →
        Integrable (fun x ↦ (φ ∘ atomicScale H) (f x)) μ → D μ (invWeightedRef μ f) →
        ∀ fₙ : ℕ → SimpleFunc X ℝ,
          (∀ n x, 0 < fₙ n x) → (∀ n, D μ (invWeightedRef μ (fₙ n))) →
          Tendsto
            (fun n ↦ (μ.real Set.univ)⁻¹ *
              ∫ x, |(φ ∘ atomicScale H) (fₙ n x) - (φ ∘ atomicScale H) (f x)| ∂μ)
            atTop (𝓝 0) →
          Tendsto (fun n ↦ H μ (invWeightedRef μ (fₙ n))) atTop
            (𝓝 (H μ (invWeightedRef μ f))) := by rfl

/-- **Simple-density continuity** (`def:simple-density-continuity`): unrestricted version over all
positive measurable functions and simple sequences. -/
def SimpleDensityContinuous
    (H : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → ℝ)
    (φ : ℝ → ℝ) : Prop :=
  SimpleDensityContinuousDom H (fun _ _ ↦ True) φ

/-- Definitional expansion of `SimpleDensityContinuous`. -/
theorem simpleDensityContinuous_def
    (H : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → ℝ) (φ : ℝ → ℝ) :
    SimpleDensityContinuous H φ ↔
      ∀ {X : Type u} [MeasurableSpace X] (μ : Measure X) [NeZero μ] [IsFiniteMeasure μ]
        (f : X → ℝ),
        Measurable f → (∀ x, 0 < f x) → Integrable (fun x ↦ (f x)⁻¹) μ →
        Integrable (fun x ↦ (φ ∘ atomicScale H) (f x)) μ →
        ∀ fₙ : ℕ → SimpleFunc X ℝ,
          (∀ n x, 0 < fₙ n x) →
          Tendsto
            (fun n ↦ (μ.real Set.univ)⁻¹ *
              ∫ x, |(φ ∘ atomicScale H) (fₙ n x) - (φ ∘ atomicScale H) (f x)| ∂μ)
            atTop (𝓝 0) →
          Tendsto (fun n ↦ H μ (invWeightedRef μ (fₙ n))) atTop
            (𝓝 (H μ (invWeightedRef μ f))) := by
  simp [SimpleDensityContinuous, SimpleDensityContinuousDom]

/-- Unrestricted `SimpleDensityContinuous` restricts to `SimpleDensityContinuousDom` on any `D`. -/
theorem simpleDensityContinuous_imp_dom
    {H : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → ℝ} {φ : ℝ → ℝ}
    (hSdc : SimpleDensityContinuous.{u} H φ)
    (D : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → Prop) :
    SimpleDensityContinuousDom.{u} H D φ := by
  intro X _ μ _ _ f hm hpos hinv hgf _ fₙ hfₙ _ hlim
  exact hSdc μ f hm hpos hinv hgf trivial fₙ hfₙ (fun _ ↦ trivial) hlim

/-! ### 3. Concrete Entropy Functionals and Divergence Generator Map -/

/-- **Generalized `(g, h)`-entropy** (`def:gh-ent`): `h (M_g (normRnDeriv μ ν, (X, μ)))`. -/
noncomputable def genGHEntropy (g h : ℝ → ℝ) {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) : ℝ :=
  h (quasiArithmeticMean g (normRnDeriv μ ν) μ)

/-- Definitional expansion of `genGHEntropy`. -/
theorem genGHEntropy_def (g h : ℝ → ℝ) {X : Type*} [MeasurableSpace X] (μ ν : Measure X) :
    genGHEntropy g h μ ν = h (quasiArithmeticMean g (normRnDeriv μ ν) μ) := by rfl

/-- **Inner-scale `(φ, h)`-entropy** (`eq:M-h-inside`):
`M_φ (h (normRnDeriv μ ν), (X, μ))` on convex interval `I`. -/
noncomputable def genPhiHEntropy (φ h : ℝ → ℝ) (I : Set ℝ) {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) : ℝ :=
  quasiArithmeticMeanOn φ I (fun x ↦ h (normRnDeriv μ ν x)) μ

/-- Definitional expansion of `genPhiHEntropy`. -/
theorem genPhiHEntropy_def (φ h : ℝ → ℝ) (I : Set ℝ) {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) :
    genPhiHEntropy φ h I μ ν = quasiArithmeticMeanOn φ I (fun x ↦ h (normRnDeriv μ ν x)) μ := by
  rfl

/-- **Generalized `g`-entropy** (`def:g-ent`): `-log (M_g (normRnDeriv μ ν, (X, μ)))`. -/
noncomputable def genGEntropy (g : ℝ → ℝ) {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) : ℝ :=
  -Real.log (quasiArithmeticMean g (normRnDeriv μ ν) μ)

/-- Definitional expansion of `genGEntropy`. -/
theorem genGEntropy_def (g : ℝ → ℝ) {X : Type*} [MeasurableSpace X] (μ ν : Measure X) :
    genGEntropy g μ ν = -Real.log (quasiArithmeticMean g (normRnDeriv μ ν) μ) := by rfl

/-- `genGEntropy g = genGHEntropy g (fun u ↦ -Real.log u)`. -/
theorem genGEntropy_eq_genGHEntropy (g : ℝ → ℝ) {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) :
    genGEntropy g μ ν = genGHEntropy g (fun u ↦ -Real.log u) μ ν := by
  rw [genGEntropy_def, genGHEntropy_def]

/-- **Shannon entropy** (`def:shannon`):
`S_ν(μ, X) = log μ(X) - (μ(X))⁻¹ * ∫ (dμ/dν) * log (dμ/dν) dν`. -/
noncomputable def shannonEntropy {X : Type*} [MeasurableSpace X] (μ ν : Measure X) : ℝ :=
  Real.log (μ.real Set.univ) -
    (μ.real Set.univ)⁻¹ * ∫ x, (μ.rnDeriv ν x).toReal * Real.log (μ.rnDeriv ν x).toReal ∂ν

/-- Definitional expansion of `shannonEntropy`. -/
theorem shannonEntropy_def {X : Type*} [MeasurableSpace X] (μ ν : Measure X) :
    shannonEntropy μ ν =
      Real.log (μ.real Set.univ) -
        (μ.real Set.univ)⁻¹ *
          ∫ x, (μ.rnDeriv ν x).toReal * Real.log (μ.rnDeriv ν x).toReal ∂ν := by rfl

/-- **Rényi entropy** of order `p ≥ 0` (`def:renyi-ent`), equal to `shannonEntropy` at `p = 1`,
`log ν({dμ/dν > 0})` at `p = 0`, and `log μ(X) + (1 - p)⁻¹ * log ((μ(X))⁻¹ * ∫ (dμ/dν)^p dν)`
otherwise. -/
noncomputable def renyiEntropy (p : ℝ) {X : Type*} [MeasurableSpace X] (μ ν : Measure X) : ℝ :=
  if p = 1 then shannonEntropy μ ν
  else if p = 0 then Real.log (ν.real (effectiveSupport μ ν))
  else Real.log (μ.real Set.univ) +
    (1 - p)⁻¹ * Real.log ((μ.real Set.univ)⁻¹ * ∫ x, (μ.rnDeriv ν x).toReal ^ p ∂ν)

/-- Definitional expansion of `renyiEntropy`. -/
theorem renyiEntropy_def (p : ℝ) {X : Type*} [MeasurableSpace X] (μ ν : Measure X) :
    renyiEntropy p μ ν =
      if p = 1 then shannonEntropy μ ν
      else if p = 0 then Real.log (ν.real (effectiveSupport μ ν))
      else Real.log (μ.real Set.univ) +
        (1 - p)⁻¹ * Real.log ((μ.real Set.univ)⁻¹ * ∫ x, (μ.rnDeriv ν x).toReal ^ p ∂ν) := by
  rfl

/-- `renyiEntropy 1` is Shannon entropy. -/
@[simp]
theorem renyiEntropy_one {X : Type*} [MeasurableSpace X] (μ ν : Measure X) :
    renyiEntropy 1 μ ν = shannonEntropy μ ν := by
  rw [renyiEntropy_def]
  exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h

/-- `renyiEntropy 0` is `log ν({dμ/dν > 0})`. -/
@[simp]
theorem renyiEntropy_zero {X : Type*} [MeasurableSpace X] (μ ν : Measure X) :
    renyiEntropy 0 μ ν = Real.log (ν.real (effectiveSupport μ ν)) := by
  rw [renyiEntropy_def, ite_eq_right_iff.mpr (fun h ↦ absurd h zero_ne_one)]
  exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h

/-- Evaluation of `renyiEntropy p` for `p ≠ 0` and `p ≠ 1`. -/
theorem renyiEntropy_of_ne {p : ℝ} (hp0 : p ≠ 0) (hp1 : p ≠ 1) {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) :
    renyiEntropy p μ ν =
      Real.log (μ.real Set.univ) +
        (1 - p)⁻¹ * Real.log ((μ.real Set.univ)⁻¹ * ∫ x, (μ.rnDeriv ν x).toReal ^ p ∂ν) := by
  rw [renyiEntropy_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hp1),
    ite_eq_right_iff.mpr (fun h ↦ absurd h hp0)]

/-- **Tsallis entropy** of order `q ≠ 1` (`ex:tsallis`):
`S^q_ν(μ, X) = (q - 1)⁻¹ * (1 - (μ(X)^q)⁻¹ * ∫ (dμ/dν)^q dν)`. -/
noncomputable def tsallisEntropy (q : ℝ) {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) : ℝ :=
  (q - 1)⁻¹ * (1 - (μ.real Set.univ ^ q)⁻¹ * ∫ x, (μ.rnDeriv ν x).toReal ^ q ∂ν)

/-- Definitional expansion of `tsallisEntropy`. -/
theorem tsallisEntropy_def (q : ℝ) {X : Type*} [MeasurableSpace X] (μ ν : Measure X) :
    tsallisEntropy q μ ν =
      (q - 1)⁻¹ * (1 - (μ.real Set.univ ^ q)⁻¹ * ∫ x, (μ.rnDeriv ν x).toReal ^ q ∂ν) := by
  rfl

/-- **Sharma–Mittal entropy** (`q ≠ 1`, `r ≠ 1`) from Section 3.2. -/
noncomputable def sharmaMittalEntropy (q r : ℝ) {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) : ℝ :=
  (r - 1)⁻¹ *
    (1 - ((μ.real Set.univ ^ q)⁻¹ * ∫ x, (μ.rnDeriv ν x).toReal ^ q ∂ν) ^ ((r - 1) / (q - 1)))

/-- Definitional expansion of `sharmaMittalEntropy`. -/
theorem sharmaMittalEntropy_def (q r : ℝ) {X : Type*} [MeasurableSpace X] (μ ν : Measure X) :
    sharmaMittalEntropy q r μ ν =
      (r - 1)⁻¹ *
        (1 - ((μ.real Set.univ ^ q)⁻¹ * ∫ x, (μ.rnDeriv ν x).toReal ^ q ∂ν) ^
          ((r - 1) / (q - 1))) := by
  rfl

/-- Sign `ε_g ∈ {1, -1}` of a strictly monotone generator `g` on `(0, ∞)` (`+1` if strictly
increasing, `-1` if strictly decreasing). -/
noncomputable def generatorSign (g : ℝ → ℝ) : ℝ :=
  @ite ℝ (StrictMonoOn g (Set.Ioi 0)) (Classical.propDecidable _) 1 (-1)

/-- Definitional expansion of `generatorSign`. -/
theorem generatorSign_def (g : ℝ → ℝ) :
    generatorSign g = @ite ℝ (StrictMonoOn g (Set.Ioi 0)) (Classical.propDecidable _) 1 (-1) := by
  rfl

/-- `generatorSign g = 1` when `g` is strictly increasing on `(0, ∞)`. -/
@[simp]
theorem generatorSign_of_strictMonoOn {g : ℝ → ℝ} (hg : StrictMonoOn g (Set.Ioi 0)) :
    generatorSign g = 1 := by
  rw [generatorSign_def]
  exact (@ite_eq_left_iff ℝ (StrictMonoOn g (Set.Ioi 0))
    (Classical.propDecidable _) 1 (-1)).mpr fun h ↦ absurd hg h

/-- `generatorSign g = -1` when `g` is strictly decreasing on `(0, ∞)`. -/
@[simp]
theorem generatorSign_of_strictAntiOn {g : ℝ → ℝ} (hg : StrictAntiOn g (Set.Ioi 0)) :
    generatorSign g = -1 := by
  rw [generatorSign_def]
  have hnot : ¬ StrictMonoOn g (Set.Ioi 0) := by
    intro hmono
    have h1 : (1 : ℝ) ∈ Set.Ioi 0 := zero_lt_one
    have h2 : (2 : ℝ) ∈ Set.Ioi 0 := zero_lt_two
    exact absurd (hg h1 h2 one_lt_two) (not_lt.mpr (hmono h1 h2 one_lt_two).le)
  exact (@ite_eq_right_iff ℝ (StrictMonoOn g (Set.Ioi 0))
    (Classical.propDecidable _) 1 (-1)).mpr fun h ↦ absurd h hnot

/-- Associated $f$-divergence generator `F_g(t) := ε_g * (t * g t - g 1)` (Proposition
`prop:data-processing`). -/
noncomputable def divGenOfEntropyGen (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  generatorSign g * (t * g t - g 1)

/-- Definitional expansion of `divGenOfEntropyGen`. -/
theorem divGenOfEntropyGen_def (g : ℝ → ℝ) (t : ℝ) :
    divGenOfEntropyGen g t = generatorSign g * (t * g t - g 1) := by rfl

/-! ### 4. Immediate Postulate and Representation Bridges -/

/-- `Postulate5Dom H D` implies `Postulate5PrimeOnDom H D Set.univ id`. -/
theorem postulate5Dom_imp_postulate5PrimeOnDom
    {H : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → ℝ}
    {D : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → Prop}
    (h5 : Postulate5Dom H D) :
    Postulate5PrimeOnDom H D Set.univ id := by
  refine ⟨convex_univ, continuousOn_id, Or.inl (fun _ _ _ _ h ↦ h),
    fun _ _ _ _ _ _ _ _ ↦ trivial, ?_⟩
  intro X Y _ _ μ₁ ν₁ μ₂ ν₂ _ _ _ _ _ _ _ _ h1 h2 hd1 hd2 hd12
  rw [h5 μ₁ ν₁ μ₂ ν₂ h1 h2 hd1 hd2 hd12]
  simp only [id_eq]
  exact (Real.invOnSet_apply_of_injOn (Set.injOn_id Set.univ) (Set.mem_univ _)).symm

/-- `Postulate 5` implies `Postulate 5'` with `I = Set.univ` and `φ = id`. -/
theorem postulate5_imp_postulate5PrimeOn
    {H : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → ℝ} (h5 : Postulate5 H) :
    Postulate5PrimeOn H Set.univ id :=
  postulate5Dom_imp_postulate5PrimeOnDom h5

/-- `Postulate5Dom H D` implies `Postulate5PrimeDom H D`. -/
theorem postulate5Dom_imp_postulate5PrimeDom
    {H : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → ℝ}
    {D : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → Prop}
    (h5 : Postulate5Dom H D) :
    Postulate5PrimeDom H D :=
  ⟨Set.univ, id, postulate5Dom_imp_postulate5PrimeOnDom h5⟩

/-- `Postulate 5` implies `Postulate 5'`. -/
theorem postulate5_imp_postulate5Prime
    {H : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → ℝ} (h5 : Postulate5 H) :
    Postulate5Prime H :=
  ⟨Set.univ, id, postulate5_imp_postulate5PrimeOn h5⟩

/-- `Postulate4Dom H D` together with `Postulate1Dom H D` on a `BoundedRnDerivIn D` domain
implies `Postulate 4_at` on one-point atomic measures. -/
theorem postulate4Dom_imp_postulate4At
    {H : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → ℝ}
    {D : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → Prop}
    (hD : BoundedRnDerivIn.{u} D) (h1 : Postulate1Dom.{u} H D) (h4 : Postulate4Dom.{u} H D) :
    Postulate4At H := by
  intro r s hr hs
  have hr_inv : 0 < r⁻¹ := inv_pos.mpr hr
  have hs_inv : 0 < s⁻¹ := inv_pos.mpr hs
  have hrs_inv : 0 < (r * s)⁻¹ := inv_pos.mpr (mul_pos hr hs)
  have hne1 : NeZero (atomicMeasure.{u} r⁻¹) := atomicMeasure_neZero hr_inv
  have hne2 : NeZero (atomicMeasure.{u} s⁻¹) := atomicMeasure_neZero hs_inv
  have hne12 : NeZero (atomicMeasure.{u} (r * s)⁻¹) := atomicMeasure_neZero hrs_inv
  have hne_prod : NeZero ((atomicMeasure.{u} r⁻¹).prod (atomicMeasure.{u} s⁻¹)) := by
    refine ⟨fun h ↦ ?_⟩
    have h0 : ((atomicMeasure.{u} r⁻¹).prod (atomicMeasure.{u} s⁻¹)) Set.univ = 0 := by
      rw [h]; rfl
    rw [← Set.univ_prod_univ, Measure.prod_prod, mul_eq_zero] at h0
    rcases h0 with h0l | h0r
    · exact hne1.out (Measure.measure_univ_eq_zero.mp h0l)
    · exact hne2.out (Measure.measure_univ_eq_zero.mp h0r)
  let T : PUnit.{u + 1} × PUnit.{u + 1} ≃ᵐ PUnit.{u + 1} :=
    ⟨⟨fun _ ↦ PUnit.unit, fun _ ↦ (PUnit.unit, PUnit.unit), fun ⟨⟨⟩, ⟨⟩⟩ ↦ rfl, fun ⟨⟩ ↦ rfl⟩,
      measurable_const, measurable_const⟩
  have hprod_map : ((atomicMeasure.{u} r⁻¹).prod (atomicMeasure.{u} s⁻¹)).map T =
      atomicMeasure.{u} (r * s)⁻¹ := by
    rw [atomicMeasure_def, atomicMeasure_def, atomicMeasure_def, Measure.prod_smul_left,
      Measure.prod_smul_right, Measure.dirac_prod_dirac,
      Measure.map_smul _ T.measurable.aemeasurable,
      Measure.map_smul _ T.measurable.aemeasurable,
      Measure.map_dirac' T.measurable (PUnit.unit, PUnit.unit), ← smul_assoc, smul_eq_mul,
      ← ENNReal.ofReal_mul hr_inv.le, mul_inv_rev, mul_comm s⁻¹ r⁻¹]
  calc atomicScale H (r * s)
      = H (atomicMeasure.{u} (r * s)⁻¹) (atomicMeasure.{u} (r * s)⁻¹) := rfl
    _ = H (((atomicMeasure.{u} r⁻¹).prod (atomicMeasure.{u} s⁻¹)).map T)
          (((atomicMeasure.{u} r⁻¹).prod (atomicMeasure.{u} s⁻¹)).map T) := by rw [hprod_map]
    _ = H ((atomicMeasure.{u} r⁻¹).prod (atomicMeasure.{u} s⁻¹))
          ((atomicMeasure.{u} r⁻¹).prod (atomicMeasure.{u} s⁻¹)) :=
        h1 T _ _ .rfl (boundedRnDerivIn_self hD _)
          (by rw [hprod_map]; exact boundedRnDerivIn_self hD _)
    _ = H (atomicMeasure.{u} r⁻¹) (atomicMeasure.{u} r⁻¹) +
          H (atomicMeasure.{u} s⁻¹) (atomicMeasure.{u} s⁻¹) :=
        h4 _ _ _ _ .rfl .rfl (boundedRnDerivIn_self hD _) (boundedRnDerivIn_self hD _)
          (boundedRnDerivIn_self hD _)
    _ = atomicScale H r + atomicScale H s := rfl

/-- `Postulate 4` implies `Postulate 4_at` on one-point atomic measures. -/
theorem postulate4_imp_postulate4At
    {H : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → ℝ}
    (h1 : Postulate1 H) (h4 : Postulate4 H) :
    Postulate4At H :=
  postulate4Dom_imp_postulate4At boundedRnDerivIn_true h1 h4

/-- `genPhiHEntropy φ h I` equals `genGHEntropy (φ ∘ h) h` whenever `h` maps `(0, ∞)` into `I`,
`φ` is continuous strictly monotone on `I`, `h` is continuous strictly decreasing on `(0, ∞)`, and
`(φ ∘ h) (normRnDeriv μ ν)` is `μ`-integrable. -/
theorem genPhiHEntropy_eq_genGHEntropy {φ h : ℝ → ℝ} {I : Set ℝ}
    (hφ_cont : ContinuousOn φ I) (hφ_mono : StrictMonoOn φ I ∨ StrictAntiOn φ I)
    (hh_cont : ContinuousOn h (Set.Ioi 0)) (hh_anti : StrictAntiOn h (Set.Ioi 0))
    (hh_mem : Set.MapsTo h (Set.Ioi 0) I) {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} [NeZero μ] [IsFiniteMeasure μ] [SigmaFinite ν] (hμν : μ ≪ ν)
    (h_int : Integrable (fun x ↦ (φ ∘ h) (normRnDeriv μ ν x)) μ) :
    genPhiHEntropy φ h I μ ν = genGHEntropy (φ ∘ h) h μ ν := by
  have hg_cont : ContinuousOn (φ ∘ h) (Set.Ioi 0) := hφ_cont.comp hh_cont hh_mem
  have hg_mono : StrictMonoOn (φ ∘ h) (Set.Ioi 0) ∨ StrictAntiOn (φ ∘ h) (Set.Ioi 0) := by
    rcases hφ_mono with hφm | hφa
    · exact Or.inr fun a ha b hb hab ↦ hφm (hh_mem hb) (hh_mem ha) (hh_anti ha hb hab)
    · exact Or.inl fun a ha b hb hab ↦ hφa (hh_mem hb) (hh_mem ha) (hh_anti ha hb hab)
  have hpos : ∀ᵐ x ∂μ, 0 < normRnDeriv μ ν x := ae_normRnDeriv_pos hμν
  have hmem_img :
      (μ.real Set.univ)⁻¹ * ∫ x, (φ ∘ h) (normRnDeriv μ ν x) ∂μ ∈ (φ ∘ h) '' Set.Ioi 0 :=
    integral_div_measure_mem_image (convex_Ioi 0) hg_cont hpos h_int
  rcases hmem_img with ⟨t, ht, ht_eq⟩
  simp only [genPhiHEntropy_def, quasiArithmeticMeanOn_def, genGHEntropy_def,
    quasiArithmeticMean_def]
  have hr_eq : Real.invOnSet (φ ∘ h) (Set.Ioi 0)
      ((μ.real Set.univ)⁻¹ * ∫ x, (φ ∘ h) (normRnDeriv μ ν x) ∂μ) = t := by
    rw [← ht_eq]
    refine Real.invOnSet_apply_of_injOn ?_ ht
    rcases hg_mono with hm | ha
    · exact hm.injOn
    · exact ha.injOn
  have hl_eq : Real.invOnSet φ I
      ((μ.real Set.univ)⁻¹ * ∫ x, φ (h (normRnDeriv μ ν x)) ∂μ) = h t := by
    change Real.invOnSet φ I ((μ.real Set.univ)⁻¹ * ∫ x, (φ ∘ h) (normRnDeriv μ ν x) ∂μ) = h t
    rw [← ht_eq, Function.comp_apply]
    refine Real.invOnSet_apply_of_injOn ?_ (hh_mem ht)
    rcases hφ_mono with hm | ha
    · exact hm.injOn
    · exact ha.injOn
  rw [hl_eq]
  exact congrArg h hr_eq.symm

end Papers.arxiv_2608_13917
