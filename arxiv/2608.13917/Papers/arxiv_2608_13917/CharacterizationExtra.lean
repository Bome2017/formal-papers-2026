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
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.MeasureTheory.Function.SimpleFunc
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.Topology.ContinuousOn
public import Papers.arxiv_2608_13917.Definitions
public import Papers.arxiv_2608_13917.Postulates

import PaperLib.Analysis.QuasiArithmeticMean.Interval
import PaperLib.Analysis.QuasiArithmeticMean.Weighted
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Derivation of Postulate 5' and Structural Reductions for Entropy Characterization

Formalizes `prop:derive-5'` and the atomic-scale monotonicity, simple-function disjoint-sum
reduction, and effective-support invariance lemmas used in `thm:ent-char` Part (1) from Daniel
Lazarev, *"A Structural Characterization of Entropy Functionals"* (`arXiv:2608.13917v1`).

## Main declarations

* `Papers.arxiv_2608_13917.sumCommEquiv`, `Papers.arxiv_2608_13917.sumAssocEquiv`,
  `Papers.arxiv_2608_13917.disjointSum_map_sumComm`,
  `Papers.arxiv_2608_13917.disjointSumRef_map_sumComm`,
  `Papers.arxiv_2608_13917.disjointSum_map_sumAssoc`,
  `Papers.arxiv_2608_13917.disjointSumRef_map_sumAssoc`,
  `Papers.arxiv_2608_13917.disjointSumLawDom`,
  `Papers.arxiv_2608_13917.disjointSumLawDom_def`,
  `Papers.arxiv_2608_13917.disjointSumLaw`, `Papers.arxiv_2608_13917.disjointSumLaw_def`,
  `Papers.arxiv_2608_13917.disjointSumLawDom_eq_of_postulateCDom`,
  `Papers.arxiv_2608_13917.disjointSumLaw_eq_of_postulateC`,
  `Papers.arxiv_2608_13917.prop_derive_postulate5Prime`,
  `Papers.arxiv_2608_13917.strictAntiOn_atomicScale`,
  `Papers.arxiv_2608_13917.invWeightedRef_sumCompl`,
  `Papers.arxiv_2608_13917.simpleFunc_entropy_eq`,
  `Papers.arxiv_2608_13917.genGHEntropy_effective`.

## Source correspondence

Read against `stat-ent-char.tex` (`arXiv:2608.13917v1`, Section 5):
`prop:derive-5'` (`L2787-2902`) and `thm:ent-char` Part (1) (`L2096-2241`).

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2608_13917

universe u

/-! ### 1. Disjoint-Sum Symmetries and Derivation of Postulate 5' (`prop:derive-5'`) -/

/-- Canonical measurable commutativity equivalence `X ⊕ Y ≃ᵐ Y ⊕ X`. -/
def sumCommEquiv (X Y : Type*) [MeasurableSpace X] [MeasurableSpace Y] : X ⊕ Y ≃ᵐ Y ⊕ X where
  toEquiv := Equiv.sumComm X Y
  measurable_toFun := measurable_inr.sumElim measurable_inl
  measurable_invFun := measurable_inr.sumElim measurable_inl

/-- Canonical measurable associativity equivalence `(X ⊕ Y) ⊕ Z ≃ᵐ X ⊕ (Y ⊕ Z)`. -/
def sumAssocEquiv (X Y Z : Type*) [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] :
    (X ⊕ Y) ⊕ Z ≃ᵐ X ⊕ (Y ⊕ Z) where
  toEquiv := Equiv.sumAssoc X Y Z
  measurable_toFun :=
    (measurable_inl.sumElim (measurable_inr.comp measurable_inl)).sumElim
      (measurable_inr.comp measurable_inr)
  measurable_invFun :=
    (measurable_inl.comp measurable_inl).sumElim
      ((measurable_inl.comp measurable_inr).sumElim measurable_inr)

/-- Commutativity equivalence preserves `disjointSum`. -/
theorem disjointSum_map_sumComm {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ₁ : Measure X) (μ₂ : Measure Y) :
    (disjointSum μ₁ μ₂).map (sumCommEquiv X Y) = disjointSum μ₂ μ₁ := by
  let e := sumCommEquiv X Y
  rw [disjointSum_def, disjointSum_def, Measure.map_add _ _ e.measurable,
    Measure.map_map e.measurable measurable_inl, Measure.map_map e.measurable measurable_inr]
  exact add_comm _ _

/-- Commutativity equivalence preserves `disjointSumRef`. -/
theorem disjointSumRef_map_sumComm {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ₁ ν₁ : Measure X) (μ₂ ν₂ : Measure Y) :
    (disjointSumRef μ₁ ν₁ μ₂ ν₂).map (sumCommEquiv X Y) = disjointSumRef μ₂ ν₂ μ₁ ν₁ := by
  rw [disjointSumRef_def, disjointSumRef_def, disjointSum_map_sumComm,
    add_comm (μ₁.real Set.univ) (μ₂.real Set.univ)]

/-- Associativity equivalence preserves `disjointSum`. -/
theorem disjointSum_map_sumAssoc {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] (μ₁ : Measure X) (μ₂ : Measure Y) (μ₃ : Measure Z) :
    (disjointSum (disjointSum μ₁ μ₂) μ₃).map (sumAssocEquiv X Y Z) =
      disjointSum μ₁ (disjointSum μ₂ μ₃) := by
  let e := sumAssocEquiv X Y Z
  rw [disjointSum_def, disjointSum_def, disjointSum_def, disjointSum_def,
    Measure.map_add _ _ e.measurable, Measure.map_map e.measurable measurable_inl,
    Measure.map_map e.measurable measurable_inr,
    Measure.map_add _ _ (e.measurable.comp measurable_inl),
    Measure.map_map (e.measurable.comp measurable_inl) measurable_inl,
    Measure.map_map (e.measurable.comp measurable_inl) measurable_inr,
    Measure.map_add _ _ measurable_inr, Measure.map_map measurable_inr measurable_inl,
    Measure.map_map measurable_inr measurable_inr]
  exact add_assoc _ _ _

private lemma ofReal_div_mul_div {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    ENNReal.ofReal ((x + y) / z) * ENNReal.ofReal (x / (x + y)) = ENNReal.ofReal (x / z) := by
  rw [← ENNReal.ofReal_mul (div_nonneg (add_nonneg hx hy) hz)]
  congr 1; by_cases h0 : x + y = 0 <;> [simp [le_antisymm (by linarith) hx]; field_simp [h0]]

private lemma smul_disjointSum {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (d c₁ c₂ : ℝ≥0∞) (ν₁ : Measure X) (ν₂ : Measure Y) :
    d • disjointSum (c₁ • ν₁) (c₂ • ν₂) = disjointSum ((d * c₁) • ν₁) ((d * c₂) • ν₂) := by
  rw [disjointSum_def, disjointSum_def, smul_add,
    Measure.map_smul _ measurable_inl.aemeasurable, Measure.map_smul _ measurable_inr.aemeasurable,
    Measure.map_smul _ measurable_inl.aemeasurable, Measure.map_smul _ measurable_inr.aemeasurable,
    smul_smul, smul_smul]

/-- Associativity equivalence preserves `disjointSumRef`. -/
theorem disjointSumRef_map_sumAssoc {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] (μ₁ ν₁ : Measure X) (μ₂ ν₂ : Measure Y) (μ₃ ν₃ : Measure Z)
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] [IsFiniteMeasure μ₃] :
    (disjointSumRef (disjointSum μ₁ μ₂) (disjointSumRef μ₁ ν₁ μ₂ ν₂) μ₃ ν₃).map
        (sumAssocEquiv X Y Z) =
      disjointSumRef μ₁ ν₁ (disjointSum μ₂ μ₃) (disjointSumRef μ₂ ν₂ μ₃ ν₃) := by
  set m₁ := μ₁.real Set.univ; set m₂ := μ₂.real Set.univ; set m₃ := μ₃.real Set.univ
  have hm₁ : 0 ≤ m₁ := ENNReal.toReal_nonneg; have hm₂ : 0 ≤ m₂ := ENNReal.toReal_nonneg
  have hm₃ : 0 ≤ m₃ := ENNReal.toReal_nonneg
  have h1 := ofReal_div_mul_div hm₁ hm₂ (show 0 ≤ m₁ + m₂ + m₃ by linarith)
  have h2 := add_comm m₁ m₂ ▸ ofReal_div_mul_div hm₂ hm₁ (show 0 ≤ m₂ + m₁ + m₃ by linarith)
  have h3 := add_comm m₁ (m₂ + m₃) ▸ ofReal_div_mul_div hm₂ hm₃ (show 0 ≤ m₂ + m₃ + m₁ by linarith)
  have h4 : ENNReal.ofReal ((m₂ + m₃) / (m₁ + (m₂ + m₃))) * ENNReal.ofReal (m₃ / (m₂ + m₃)) =
      ENNReal.ofReal (m₃ / (m₁ + (m₂ + m₃))) := by
    rw [add_comm m₂ m₃, add_comm m₁ (m₃ + m₂)]; exact ofReal_div_mul_div hm₃ hm₂ (by linarith)
  rw [disjointSumRef_def, disjointSumRef_def, disjointSumRef_def, disjointSumRef_def,
    disjointSum_real_univ μ₁ μ₂, disjointSum_real_univ μ₂ μ₃, smul_disjointSum, smul_disjointSum,
    h1, h2, h3, h4, disjointSum_map_sumAssoc, add_assoc m₁ m₂ m₃]

/-- Induced disjoint-sum composition law `F_{a, b}(x, y)` on domain `D` determined via
`Postulate CDom`. -/
noncomputable def disjointSumLawDom
    (H : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → ℝ)
    (D : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → Prop)
    (a b x y : ℝ) : ℝ :=
  sInf { w : ℝ | ∃ (X Y : Type u) (_ : MeasurableSpace X) (_ : MeasurableSpace Y)
      (μ₁ ν₁ : Measure X) (μ₂ ν₂ : Measure Y) (_ : NeZero μ₁) (_ : IsFiniteMeasure μ₁)
      (_ : NeZero ν₁) (_ : IsFiniteMeasure ν₁) (_ : NeZero μ₂) (_ : IsFiniteMeasure μ₂)
      (_ : NeZero ν₂) (_ : IsFiniteMeasure ν₂), μ₁ ≪ ν₁ ∧ μ₂ ≪ ν₂ ∧
      D μ₁ ν₁ ∧ D μ₂ ν₂ ∧ D (disjointSum μ₁ μ₂) (disjointSumRef μ₁ ν₁ μ₂ ν₂) ∧
      μ₁.real Set.univ = a ∧ μ₂.real Set.univ = b ∧ H μ₁ ν₁ = x ∧ H μ₂ ν₂ = y ∧
      H (disjointSum μ₁ μ₂) (disjointSumRef μ₁ ν₁ μ₂ ν₂) = w }

/-- Definitional expansion of `disjointSumLawDom`. -/
theorem disjointSumLawDom_def
    (H : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → ℝ)
    (D : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → Prop)
    (a b x y : ℝ) :
    disjointSumLawDom H D a b x y = sInf { w : ℝ | ∃ (X Y : Type u) (_ : MeasurableSpace X)
      (_ : MeasurableSpace Y) (μ₁ ν₁ : Measure X) (μ₂ ν₂ : Measure Y) (_ : NeZero μ₁)
      (_ : IsFiniteMeasure μ₁) (_ : NeZero ν₁) (_ : IsFiniteMeasure ν₁) (_ : NeZero μ₂)
      (_ : IsFiniteMeasure μ₂) (_ : NeZero ν₂) (_ : IsFiniteMeasure ν₂), μ₁ ≪ ν₁ ∧ μ₂ ≪ ν₂ ∧
      D μ₁ ν₁ ∧ D μ₂ ν₂ ∧ D (disjointSum μ₁ μ₂) (disjointSumRef μ₁ ν₁ μ₂ ν₂) ∧
      μ₁.real Set.univ = a ∧ μ₂.real Set.univ = b ∧ H μ₁ ν₁ = x ∧ H μ₂ ν₂ = y ∧
      H (disjointSum μ₁ μ₂) (disjointSumRef μ₁ ν₁ μ₂ ν₂) = w } := by rfl

/-- Induced disjoint-sum composition law `F_{a, b}(x, y)` determined via `Postulate C`. -/
noncomputable def disjointSumLaw
    (H : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → ℝ) (a b x y : ℝ) : ℝ :=
  disjointSumLawDom H (fun _ _ ↦ True) a b x y

/-- Definitional expansion of `disjointSumLaw`. -/
theorem disjointSumLaw_def
    (H : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → ℝ) (a b x y : ℝ) :
    disjointSumLaw H a b x y = disjointSumLawDom H (fun _ _ ↦ True) a b x y := by rfl

/-- Under `Postulate CDom`, `H (μ₁ ⊕ μ₂)` equals
`disjointSumLawDom H D (μ₁ univ) (μ₂ univ) (H μ₁ ν₁) (H μ₂ ν₂)`. -/
theorem disjointSumLawDom_eq_of_postulateCDom
    {H : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → ℝ}
    {D : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → Prop}
    (hC : PostulateCDom.{u} H D) {X Y : Type u} [MeasurableSpace X] [MeasurableSpace Y]
    (μ₁ ν₁ : Measure X) (μ₂ ν₂ : Measure Y) [NeZero μ₁] [IsFiniteMeasure μ₁] [NeZero ν₁]
    [IsFiniteMeasure ν₁] [NeZero μ₂] [IsFiniteMeasure μ₂] [NeZero ν₂] [IsFiniteMeasure ν₂]
    (h₁ : μ₁ ≪ ν₁) (h₂ : μ₂ ≪ ν₂) (hd₁ : D μ₁ ν₁) (hd₂ : D μ₂ ν₂)
    (hd₁₂ : D (disjointSum μ₁ μ₂) (disjointSumRef μ₁ ν₁ μ₂ ν₂)) :
    H (disjointSum μ₁ μ₂) (disjointSumRef μ₁ ν₁ μ₂ ν₂) =
      disjointSumLawDom H D (μ₁.real Set.univ) (μ₂.real Set.univ) (H μ₁ ν₁) (H μ₂ ν₂) := by
  rw [postulateCDom_def] at hC
  have hS : { w : ℝ | ∃ (X' Y' : Type u) (_ : MeasurableSpace X') (_ : MeasurableSpace Y')
      (μ₁' ν₁' : Measure X') (μ₂' ν₂' : Measure Y') (_ : NeZero μ₁') (_ : IsFiniteMeasure μ₁')
      (_ : NeZero ν₁') (_ : IsFiniteMeasure ν₁') (_ : NeZero μ₂') (_ : IsFiniteMeasure μ₂')
      (_ : NeZero ν₂') (_ : IsFiniteMeasure ν₂'), μ₁' ≪ ν₁' ∧ μ₂' ≪ ν₂' ∧
      D μ₁' ν₁' ∧ D μ₂' ν₂' ∧ D (disjointSum μ₁' μ₂') (disjointSumRef μ₁' ν₁' μ₂' ν₂') ∧
      μ₁'.real Set.univ = μ₁.real Set.univ ∧ μ₂'.real Set.univ = μ₂.real Set.univ ∧
      H μ₁' ν₁' = H μ₁ ν₁ ∧ H μ₂' ν₂' = H μ₂ ν₂ ∧
      H (disjointSum μ₁' μ₂') (disjointSumRef μ₁' ν₁' μ₂' ν₂') = w } =
      {H (disjointSum μ₁ μ₂) (disjointSumRef μ₁ ν₁ μ₂ ν₂)} := by
    ext w; constructor
    · rintro ⟨_, _, _, _, μ₁', ν₁', μ₂', ν₂', _, _, _, _, _, _, _, _, h₁', h₂', hd₁', hd₂',
        hd₁₂', hm₁, hm₂, hx, hy, rfl⟩
      exact Set.mem_singleton_iff.mpr
        (hC μ₁' ν₁' μ₂' ν₂' μ₁ ν₁ μ₂ ν₂ h₁' h₂' h₁ h₂ hd₁' hd₂' hd₁ hd₂ hd₁₂' hd₁₂ hm₁ hm₂
          hx hy)
    · rintro rfl
      exact ⟨X, Y, ‹_›, ‹_›, μ₁, ν₁, μ₂, ν₂, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›,
        h₁, h₂, hd₁, hd₂, hd₁₂, rfl, rfl, rfl, rfl, rfl⟩
  rw [disjointSumLawDom_def, hS, csInf_singleton]

/-- Under `Postulate C`, `H (μ₁ ⊕ μ₂)` equals `disjointSumLaw H (μ₁ univ) (μ₂ univ) (H μ₁ ν₁)
(H μ₂ ν₂)`. -/
theorem disjointSumLaw_eq_of_postulateC
    {H : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → ℝ}
    (hC : PostulateC.{u} H) {X Y : Type u} [MeasurableSpace X] [MeasurableSpace Y]
    (μ₁ ν₁ : Measure X) (μ₂ ν₂ : Measure Y) [NeZero μ₁] [IsFiniteMeasure μ₁] [NeZero ν₁]
    [IsFiniteMeasure ν₁] [NeZero μ₂] [IsFiniteMeasure μ₂] [NeZero ν₂] [IsFiniteMeasure ν₂]
    (h₁ : μ₁ ≪ ν₁) (h₂ : μ₂ ≪ ν₂) :
    H (disjointSum μ₁ μ₂) (disjointSumRef μ₁ ν₁ μ₂ ν₂) =
      disjointSumLaw H (μ₁.real Set.univ) (μ₂.real Set.univ) (H μ₁ ν₁) (H μ₂ ν₂) := by
  rw [disjointSumLaw_def]
  have hC' : PostulateCDom.{u} H (fun _ _ ↦ True) := (postulateCDom_def H _).mpr
    (fun μ₁' ν₁' μ₂' ν₂' μ₁'' ν₁'' μ₂'' ν₂'' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      h₁' h₂' h₁'' h₂'' _ _ _ _ _ _ hm₁ hm₂ hx hy ↦
      (postulateC_def H).mp hC μ₁' ν₁' μ₂' ν₂' μ₁'' ν₁'' μ₂'' ν₂''
        h₁' h₂' h₁'' h₂'' hm₁ hm₂ hx hy)
  exact disjointSumLawDom_eq_of_postulateCDom hC' μ₁ ν₁ μ₂ ν₂ h₁ h₂ trivial trivial trivial

/-- **Proposition `prop:derive-5'`** (`L2787-2902`): Postulates 1, B, C on a `disjointSum`-closed
domain `D` together with mass-independent interval range and continuity/strict-monotonicity of the
induced disjoint-sum law imply `Postulate 5'` on `D` with a continuous strictly increasing generator
unique up to affine rescaling. -/
theorem prop_derive_postulate5Prime
    {H : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → ℝ}
    {D : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → Prop}
    (hD_sum : ∀ {X Y : Type u} [MeasurableSpace X] [MeasurableSpace Y]
      (μ₁ ν₁ : Measure X) (μ₂ ν₂ : Measure Y) [NeZero μ₁] [IsFiniteMeasure μ₁] [NeZero ν₁]
      [IsFiniteMeasure ν₁] [NeZero μ₂] [IsFiniteMeasure μ₂] [NeZero ν₂] [IsFiniteMeasure ν₂],
      μ₁ ≪ ν₁ → μ₂ ≪ ν₂ → D μ₁ ν₁ → D μ₂ ν₂ →
      D (disjointSum μ₁ μ₂) (disjointSumRef μ₁ ν₁ μ₂ ν₂))
    (h1 : Postulate1Dom.{u} H D) (hB : PostulateBDom.{u} H D) (hC : PostulateCDom.{u} H D)
    {I : Set ℝ} (hI_conv : Convex ℝ I) (hI_nontriv : I.Nontrivial)
    (h_range : ∀ {X : Type u} [MeasurableSpace X] (μ ν : Measure X)
      [NeZero μ] [IsFiniteMeasure μ] [NeZero ν] [IsFiniteMeasure ν],
      μ ≪ ν → D μ ν → H μ ν ∈ I)
    (h_realize : ∀ a > 0, ∀ x ∈ I, ∃ (X : Type u) (_ : MeasurableSpace X)
      (μ ν : Measure X) (_ : NeZero μ) (_ : IsFiniteMeasure μ)
      (_ : NeZero ν) (_ : IsFiniteMeasure ν), μ ≪ ν ∧ D μ ν ∧ μ.real Set.univ = a ∧ H μ ν = x)
    (hF_cont : ∀ a b : ℝ, 0 < a → 0 < b →
      ContinuousOn (fun p : ℝ × ℝ ↦ disjointSumLawDom H D a b p.1 p.2) (I ×ˢ I))
    (hF_mono : ∀ a b : ℝ, 0 < a → 0 < b → ∀ z ∈ I,
      StrictMonoOn (fun x ↦ disjointSumLawDom H D a b x z) I ∧
        StrictMonoOn (fun y ↦ disjointSumLawDom H D a b z y) I) :
    ∃ φ : ℝ → ℝ, ContinuousOn φ I ∧ StrictMonoOn φ I ∧ Postulate5PrimeOnDom H D I φ ∧
      (∀ ψ : ℝ → ℝ, ContinuousOn ψ I → (StrictMonoOn ψ I ∨ StrictAntiOn ψ I) →
        Postulate5PrimeOnDom H D I ψ → ∃ α β : ℝ, α ≠ 0 ∧ ∀ x ∈ I, ψ x = α * φ x + β) := by
  rw [postulate1Dom_def] at h1; rw [postulateBDom_def] at hB
  let F := disjointSumLawDom H D
  have h_join : ∀ {X Y : Type u} [MeasurableSpace X] [MeasurableSpace Y]
      (μ₁ ν₁ : Measure X) (μ₂ ν₂ : Measure Y) [NeZero μ₁] [IsFiniteMeasure μ₁] [NeZero ν₁]
      [IsFiniteMeasure ν₁] [NeZero μ₂] [IsFiniteMeasure μ₂] [NeZero ν₂] [IsFiniteMeasure ν₂]
      (a b x y : ℝ), μ₁ ≪ ν₁ → μ₂ ≪ ν₂ → D μ₁ ν₁ → D μ₂ ν₂ → μ₁.real Set.univ = a →
      μ₂.real Set.univ = b → H μ₁ ν₁ = x → H μ₂ ν₂ = y →
      F a b x y = H (disjointSum μ₁ μ₂) (disjointSumRef μ₁ ν₁ μ₂ ν₂) :=
    fun μ₁ ν₁ μ₂ ν₂ _ _ _ _ _ _ _ _ a b x y h₁ h₂ hd₁ hd₂ hm₁ hm₂ hx hy ↦ by
      dsimp only [F]
      rw [disjointSumLawDom_eq_of_postulateCDom hC μ₁ ν₁ μ₂ ν₂ h₁ h₂ hd₁ hd₂
        (hD_sum μ₁ ν₁ μ₂ ν₂ h₁ h₂ hd₁ hd₂), hm₁, hm₂, hx, hy]
  have hF_fam : IsWeightedQuasiMeanFamily I F := by
    refine ⟨?_, hF_cont, hF_mono, ?_, ?_, ?_⟩
    · intro a b ha hb x hx y hy
      obtain ⟨_, _, μ₁, ν₁, _, _, _, _, h₁, hd₁, hm₁, hx₁⟩ := h_realize a ha x hx
      obtain ⟨_, _, μ₂, ν₂, _, _, _, _, h₂, hd₂, hm₂, hy₂⟩ := h_realize b hb y hy
      have _ := disjointSum_neZero_left μ₁ μ₂; have _ := disjointSumRef_neZero μ₁ ν₁ μ₂ ν₂
      rw [h_join μ₁ ν₁ μ₂ ν₂ a b x y h₁ h₂ hd₁ hd₂ hm₁ hm₂ hx₁ hy₂]
      exact h_range _ _ (disjointSum_ac h₁ h₂) (hD_sum μ₁ ν₁ μ₂ ν₂ h₁ h₂ hd₁ hd₂)
    · intro a b ha hb x hx
      obtain ⟨_, _, μ₁, ν₁, _, _, _, _, h₁, hd₁, hm₁, hx₁⟩ := h_realize a ha x hx
      obtain ⟨_, _, μ₂, ν₂, _, _, _, _, h₂, hd₂, hm₂, hx₂⟩ := h_realize b hb x hx
      rw [h_join μ₁ ν₁ μ₂ ν₂ a b x x h₁ h₂ hd₁ hd₂ hm₁ hm₂ hx₁ hx₂,
        hB μ₁ ν₁ μ₂ ν₂ h₁ h₂ hd₁ hd₂ (hD_sum μ₁ ν₁ μ₂ ν₂ h₁ h₂ hd₁ hd₂) (hx₁.trans hx₂.symm),
        hx₁]
    · intro a b ha hb x hx y hy
      obtain ⟨X, _, μ₁, ν₁, _, _, _, _, h₁, hd₁, hm₁, hx₁⟩ := h_realize a ha x hx
      obtain ⟨Y, _, μ₂, ν₂, _, _, _, _, h₂, hd₂, hm₂, hy₂⟩ := h_realize b hb y hy
      have _ := disjointSum_neZero_left μ₁ μ₂; have _ := disjointSumRef_neZero μ₁ ν₁ μ₂ ν₂
      have hc := h1 (sumCommEquiv X Y) (disjointSum μ₁ μ₂) (disjointSumRef μ₁ ν₁ μ₂ ν₂)
        (disjointSum_ac h₁ h₂) (hD_sum μ₁ ν₁ μ₂ ν₂ h₁ h₂ hd₁ hd₂)
        (by rw [disjointSum_map_sumComm, disjointSumRef_map_sumComm]
            exact hD_sum μ₂ ν₂ μ₁ ν₁ h₂ h₁ hd₂ hd₁)
      rw [disjointSum_map_sumComm, disjointSumRef_map_sumComm] at hc
      rw [h_join μ₁ ν₁ μ₂ ν₂ a b x y h₁ h₂ hd₁ hd₂ hm₁ hm₂ hx₁ hy₂,
        h_join μ₂ ν₂ μ₁ ν₁ b a y x h₂ h₁ hd₂ hd₁ hm₂ hm₁ hy₂ hx₁, hc]
    · intro a b c ha hb hc x hx y hy z hz
      obtain ⟨X₁, _, μ₁, ν₁, _, _, _, _, h₁, hd₁, hm₁, hx₁⟩ := h_realize a ha x hx
      obtain ⟨X₂, _, μ₂, ν₂, _, _, _, _, h₂, hd₂, hm₂, hy₂⟩ := h_realize b hb y hy
      obtain ⟨X₃, _, μ₃, ν₃, _, _, _, _, h₃, hd₃, hm₃, hz₃⟩ := h_realize c hc z hz
      have _ := disjointSum_neZero_left μ₁ μ₂; have _ := disjointSumRef_neZero μ₁ ν₁ μ₂ ν₂
      have _ := disjointSum_neZero_left μ₂ μ₃; have _ := disjointSumRef_neZero μ₂ ν₂ μ₃ ν₃
      have h₁₂ := disjointSum_ac h₁ h₂; have h₂₃ := disjointSum_ac h₂ h₃
      have hd₁₂ := hD_sum μ₁ ν₁ μ₂ ν₂ h₁ h₂ hd₁ hd₂
      have hd₂₃ := hD_sum μ₂ ν₂ μ₃ ν₃ h₂ h₃ hd₂ hd₃
      have _ := disjointSum_neZero_left (disjointSum μ₁ μ₂) μ₃
      have _ := disjointSumRef_neZero (disjointSum μ₁ μ₂) (disjointSumRef μ₁ ν₁ μ₂ ν₂) μ₃ ν₃
      have hassoc := h1 (sumAssocEquiv X₁ X₂ X₃) (disjointSum (disjointSum μ₁ μ₂) μ₃)
        (disjointSumRef (disjointSum μ₁ μ₂) (disjointSumRef μ₁ ν₁ μ₂ ν₂) μ₃ ν₃)
        (disjointSum_ac h₁₂ h₃)
        (hD_sum (disjointSum μ₁ μ₂) (disjointSumRef μ₁ ν₁ μ₂ ν₂) μ₃ ν₃ h₁₂ h₃ hd₁₂ hd₃)
        (by rw [disjointSum_map_sumAssoc, disjointSumRef_map_sumAssoc]
            exact hD_sum μ₁ ν₁ (disjointSum μ₂ μ₃) (disjointSumRef μ₂ ν₂ μ₃ ν₃) h₁ h₂₃ hd₁
              hd₂₃)
      rw [disjointSum_map_sumAssoc, disjointSumRef_map_sumAssoc] at hassoc
      rw [h_join μ₁ ν₁ μ₂ ν₂ a b x y h₁ h₂ hd₁ hd₂ hm₁ hm₂ hx₁ hy₂,
        h_join μ₂ ν₂ μ₃ ν₃ b c y z h₂ h₃ hd₂ hd₃ hm₂ hm₃ hy₂ hz₃,
        h_join (disjointSum μ₁ μ₂) (disjointSumRef μ₁ ν₁ μ₂ ν₂) μ₃ ν₃ (a + b) c _ z h₁₂ h₃
          hd₁₂ hd₃ (by rw [disjointSum_real_univ, hm₁, hm₂]) hm₃ rfl hz₃,
        h_join μ₁ ν₁ (disjointSum μ₂ μ₃) (disjointSumRef μ₂ ν₂ μ₃ ν₃) a (b + c) x _ h₁ h₂₃ hd₁
          hd₂₃ hm₁ (by rw [disjointSum_real_univ, hm₂, hm₃]) hx₁ rfl, hassoc]
  obtain ⟨φ, hφ_cont, hφ_mono, _, hφ_inv⟩ :=
    exists_generator_of_isWeightedQuasiMeanFamily hI_conv hI_nontriv hF_fam
  have h5p : Postulate5PrimeOnDom H D I φ := by
    rw [postulate5PrimeOnDom_def]
    refine ⟨hI_conv, hφ_cont, Or.inl hφ_mono, h_range,
      fun μ₁ ν₁ μ₂ ν₂ _ _ _ _ _ _ _ _ h₁ h₂ hd₁ hd₂ hd₁₂ ↦ ?_⟩
    rw [disjointSumLawDom_eq_of_postulateCDom hC μ₁ ν₁ μ₂ ν₂ h₁ h₂ hd₁ hd₂ hd₁₂]
    exact hφ_inv _ _ (ENNReal.toReal_pos (NeZero.ne (μ₁ Set.univ)) (measure_ne_top μ₁ _))
      (ENNReal.toReal_pos (NeZero.ne (μ₂ Set.univ)) (measure_ne_top μ₂ _))
      _ (h_range μ₁ ν₁ h₁ hd₁) _ (h_range μ₂ ν₂ h₂ hd₂)
  refine ⟨φ, hφ_cont, hφ_mono, h5p, fun ψ hψ_cont hψ_mono hψ_5p ↦ ?_⟩
  rw [postulate5PrimeOnDom_def] at hψ_5p
  have hψ_rep : ∀ a b, 0 < a → 0 < b → ∀ x ∈ I, ∀ y ∈ I,
      F a b x y = Real.invOnSet ψ I ((a * ψ x + b * ψ y) / (a + b)) := by
    intro a b ha hb x hx y hy
    obtain ⟨_, _, μ₁, ν₁, _, _, _, _, h₁, hd₁, hm₁, hx₁⟩ := h_realize a ha x hx
    obtain ⟨_, _, μ₂, ν₂, _, _, _, _, h₂, hd₂, hm₂, hy₂⟩ := h_realize b hb y hy
    rw [h_join μ₁ ν₁ μ₂ ν₂ a b x y h₁ h₂ hd₁ hd₂ hm₁ hm₂ hx₁ hy₂,
      hψ_5p.2.2.2.2 μ₁ ν₁ μ₂ ν₂ h₁ h₂ hd₁ hd₂ (hD_sum μ₁ ν₁ μ₂ ν₂ h₁ h₂ hd₁ hd₂),
      hm₁, hm₂, hx₁, hy₂]
  obtain ⟨α, hα, β, h_aff, _⟩ := (isWeightedQuasiMeanFamily_generator_iff hI_conv hI_nontriv
    hφ_cont (Or.inl hφ_mono) hφ_inv ψ).mp ⟨hψ_cont, hψ_mono, hψ_rep⟩
  exact ⟨α, β, hα, h_aff⟩

/-! ### 2. Structural Reductions for `thm:ent-char` Part (1) (`L2096-2241`) -/

section Part1Helpers

private lemma char_measureReal_univ_pos {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [NeZero μ] [IsFiniteMeasure μ] : 0 < μ.real Set.univ :=
  ENNReal.toReal_pos (NeZero.ne (μ Set.univ)) (measure_ne_top μ Set.univ)

private lemma char_map_subtype_val_comap {Z : Type*} [MeasurableSpace Z] (μ : Measure Z)
    {A : Set Z} (hA : MeasurableSet A) :
    (μ.comap (Subtype.val : A → Z)).map Subtype.val = μ.restrict A := by
  ext B hB
  rw [Measure.map_apply measurable_subtype_coe hB, Measure.comap_apply Subtype.val
    Subtype.val_injective (fun _ hu ↦ hA.subtype_image hu) μ (measurable_subtype_coe hB),
    Subtype.image_preimage_coe, Measure.restrict_apply hB, Set.inter_comm]

private lemma char_twoPoint_inl_inr_measurable :
    MeasurableSet ({Sum.inl (PUnit.unit : PUnit.{u + 1})} :
        Set (PUnit.{u + 1} ⊕ PUnit.{u + 1})) ∧
      MeasurableSet ({Sum.inr (PUnit.unit : PUnit.{u + 1})} :
        Set (PUnit.{u + 1} ⊕ PUnit.{u + 1})) := by
  refine ⟨?_, ?_⟩
  · exact (show ({Sum.inl (PUnit.unit : PUnit.{u + 1})} : Set (PUnit.{u + 1} ⊕ PUnit.{u + 1})) =
      Sum.inl '' Set.univ from by ext x; rcases x with ⟨⟩ | ⟨⟩ <;> simp) ▸
      MeasurableSet.univ.inl_image
  · exact (show ({Sum.inr (PUnit.unit : PUnit.{u + 1})} : Set (PUnit.{u + 1} ⊕ PUnit.{u + 1})) =
      Sum.inr '' Set.univ from by ext x; rcases x with ⟨⟩ | ⟨⟩ <;> simp) ▸
      MeasurableSet.univ.inr_image

private lemma char_simpleFunc_comp_integrable {Z : Type*} [MeasurableSpace Z] {μ : Measure Z}
    [IsFiniteMeasure μ] (s : SimpleFunc Z ℝ) (g : ℝ → ℝ) :
    Integrable (fun z ↦ g (s z)) μ := by
  have hmeas : Measurable (fun z ↦ g (s z)) := (s.map g).measurable
  rcases isEmpty_or_nonempty Z with hE | ⟨⟨z₀⟩⟩
  · exact Integrable.of_bound hmeas.aestronglyMeasurable 0 (Eventually.of_forall fun z ↦
      (hE.false z).elim)
  · obtain ⟨M, _, hM⟩ := (s.map g).range.exists_max_image abs ⟨_, SimpleFunc.mem_range_self _ z₀⟩
    exact Integrable.of_bound hmeas.aestronglyMeasurable |M| (Eventually.of_forall fun z ↦
      Real.norm_eq_abs _ ▸ hM _ (SimpleFunc.mem_range_self (s.map g) z))

private lemma char_eq_atomicMeasure_of_punit (M : Measure PUnit.{u + 1}) [IsFiniteMeasure M] :
    M = atomicMeasure.{u} (M.real Set.univ) := by
  ext B _; rcases Set.eq_empty_or_nonempty B with rfl | ⟨⟨⟩, hm⟩
  · simp
  · rw [show B = Set.univ from Set.eq_univ_iff_forall.mpr fun ⟨⟩ ↦ hm, atomicMeasure_def,
      smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_of_mem (Set.mem_univ _), Pi.one_apply, mul_one, measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top M _)]

end Part1Helpers

/-- Under `PostulateADom`, `Postulate1Dom`, and `EffectiveSupportInvariantDom` on a
`BoundedRnDerivIn` domain `D`, the induced atomic entropy scale `atomicScale H` is strictly
decreasing on `(0, ∞)` (`L2098-2123`). -/
theorem strictAntiOn_atomicScale
    {H : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → ℝ}
    {D : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → Prop}
    (hD : BoundedRnDerivIn.{u} D) (hA : PostulateADom.{u} H D) (h1 : Postulate1Dom.{u} H D)
    (hEff : EffectiveSupportInvariantDom.{u} H D) :
    StrictAntiOn (atomicScale H) (Set.Ioi 0) := by
  rw [postulate1Dom_def] at h1; rw [effectiveSupportInvariantDom_def] at hEff
  intro r hr s hs hrs
  have hr_inv := inv_pos.mpr hr; have hs_inv := inv_pos.mpr hs
  have hrs_diff := sub_pos.mpr (inv_strictAnti₀ hr hrs)
  let X := PUnit.{u + 1} ⊕ PUnit.{u + 1}
  let ν : Measure X := twoPointWeightedMeasure.{u} s⁻¹ (r⁻¹ - s⁻¹)
  let μ : Measure X := twoPointWeightedMeasure.{u} s⁻¹ 0
  have _ : NeZero μ := twoPointWeightedMeasure_neZero (Or.inl hs_inv)
  have _ : NeZero ν := twoPointWeightedMeasure_neZero (Or.inl hs_inv)
  obtain ⟨hm_inl, hm_inr⟩ := char_twoPoint_inl_inr_measurable.{u}
  have hν_inl : ν {Sum.inl PUnit.unit} = ENNReal.ofReal s⁻¹ := by
    simp [ν, twoPointWeightedMeasure_def, hm_inl]
  have hν_inr : ν {Sum.inr PUnit.unit} = ENNReal.ofReal (r⁻¹ - s⁻¹) := by
    simp [ν, twoPointWeightedMeasure_def, hm_inr]
  have hμ_eq_rest : μ = ν.restrict {Sum.inl PUnit.unit} := by
    ext B hB; rw [Measure.restrict_apply hB]
    simp only [μ, ν, twoPointWeightedMeasure_def, ENNReal.ofReal_zero, zero_smul, add_zero,
      add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ hB,
      Measure.dirac_apply' _ (hB.inter hm_inl)]
    by_cases hinl : Sum.inl (PUnit.unit : PUnit.{u + 1}) ∈ B <;> simp [hinl]
  have hμν : μ ≪ ν := hμ_eq_rest ▸ Measure.restrict_le_self.absolutelyContinuous
  have h_rn : μ.rnDeriv ν =ᵐ[ν] ({Sum.inl PUnit.unit} : Set X).indicator 1 := by
    rw [hμ_eq_rest]
    filter_upwards [Measure.rnDeriv_restrict ν ν hm_inl, ν.rnDeriv_self] with x hx1 hx2
    by_cases hx : x ∈ ({Sum.inl PUnit.unit} : Set X)
    · rw [hx1, Set.indicator_of_mem hx, Set.indicator_of_mem hx, hx2]; rfl
    · rw [hx1, Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]
  have h_pt : ∀ z, ν {z} ≠ 0 → μ.rnDeriv ν z = ({Sum.inl PUnit.unit} : Set X).indicator 1 z := by
    intro z hz; by_contra hne
    have hle : ν {z} ≤ ν {x | μ.rnDeriv ν x ≠ ({Sum.inl PUnit.unit} : Set X).indicator 1 x} :=
      measure_mono (Set.singleton_subset_iff.mpr hne)
    rw [ae_iff.mp h_rn, nonpos_iff_eq_zero] at hle; exact hz hle
  have h_supp_inl : Sum.inl (PUnit.unit : PUnit.{u + 1}) ∈ effectiveSupport μ ν := by
    have h1' := h_pt (Sum.inl PUnit.unit) (hν_inl ▸ (ENNReal.ofReal_pos.mpr hs_inv).ne')
    rw [effectiveSupport_def, Set.mem_ofPred_eq, h1', Set.indicator_of_mem rfl, Pi.one_apply,
      ENNReal.toReal_one]; exact one_pos
  have h_supp_not_inr : Sum.inr (PUnit.unit : PUnit.{u + 1}) ∉ effectiveSupport μ ν := by
    have h0' := h_pt (Sum.inr PUnit.unit) (hν_inr ▸ (ENNReal.ofReal_pos.mpr hrs_diff).ne')
    rw [effectiveSupport_def, Set.mem_ofPred_eq, h0', Set.indicator_of_notMem (by simp),
      ENNReal.toReal_zero]; exact lt_irrefl 0
  have h_supp_eq : effectiveSupport μ ν = {Sum.inl PUnit.unit} := by
    ext x; rcases x with ⟨⟩ | ⟨⟩ <;> simp [h_supp_inl, h_supp_not_inr]
  have _ : Subsingleton (effectiveSupport μ ν) := ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦
    Subtype.ext (by rw [h_supp_eq] at ha hb; exact ha.trans hb.symm)⟩
  let T : effectiveSupport μ ν ≃ᵐ PUnit.{u + 1} :=
    ⟨⟨fun _ ↦ PUnit.unit, fun _ ↦ ⟨Sum.inl PUnit.unit, h_supp_inl⟩,
      fun _ ↦ Subsingleton.elim _ _, fun ⟨⟩ ↦ rfl⟩, measurable_const, measurable_const⟩
  have _ := effectiveMeasure_isFinite μ ν; have _ := effectiveRefMeasure_isFinite μ ν
  have _ := effectiveMeasure_neZero μ ν hμν; have _ := effectiveRefMeasure_neZero μ ν hμν
  have h_map_μ : (effectiveMeasure μ ν).map T = atomicMeasure.{u} s⁻¹ := by
    rw [char_eq_atomicMeasure_of_punit ((effectiveMeasure μ ν).map T),
      map_measureReal_apply T.measurable MeasurableSet.univ, Set.preimage_univ,
      effectiveMeasure_real_univ μ ν hμν, twoPointWeightedMeasure_real_univ hs_inv.le le_rfl,
      add_zero]
  have h_map_ν : (effectiveRefMeasure μ ν).map T = atomicMeasure.{u} s⁻¹ := by
    rw [char_eq_atomicMeasure_of_punit ((effectiveRefMeasure μ ν).map T),
      map_measureReal_apply T.measurable MeasurableSet.univ, Set.preimage_univ, measureReal_def,
      effectiveRefMeasure_def, Measure.comap_apply Subtype.val Subtype.val_injective
        (fun _ hu ↦ (measurableSet_effectiveSupport μ ν).subtype_image hu) ν MeasurableSet.univ,
      Subtype.coe_image_univ, h_supp_eq, hν_inl, ENNReal.toReal_ofReal hs_inv.le]
  have hD_μν : D μ ν := by
    refine ((boundedRnDerivIn_def D).mp hD) hs le_rfl μ ν hμν ?_
    have h_ae_inl : ∀ᵐ x ∂μ, x = Sum.inl PUnit.unit := by
      refine ae_iff.mpr ?_
      have hsub : {x : X | ¬ x = Sum.inl PUnit.unit} = {Sum.inr PUnit.unit} := by
        ext x; rcases x with ⟨⟩ | ⟨⟩ <;> simp
      rw [hsub]
      simp [μ, twoPointWeightedMeasure_def, hm_inr]
    filter_upwards [h_ae_inl] with x hx
    rw [hx, normRnDeriv_def, twoPointWeightedMeasure_real_univ hs_inv.le le_rfl, add_zero,
      h_pt (Sum.inl PUnit.unit) (hν_inl ▸ (ENNReal.ofReal_pos.mpr hs_inv).ne'),
      Set.indicator_of_mem rfl, Pi.one_apply, ENNReal.toReal_one, mul_one, inv_inv]
    exact Set.mem_Icc.mpr ⟨le_rfl, le_rfl⟩
  have hD_eff : D (effectiveMeasure μ ν) (effectiveRefMeasure μ ν) := by
    refine ((boundedRnDerivIn_def D).mp hD) hs le_rfl _ _ (effectiveMeasure_ac hμν) ?_
    filter_upwards [normRnDeriv_effective μ ν hμν] with y hy
    have hy_inl : y.1 = Sum.inl PUnit.unit :=
      Set.mem_singleton_iff.mp (Eq.mp (congrArg (fun S : Set X ↦ y.1 ∈ S) h_supp_eq) y.2)
    rw [hy, hy_inl, normRnDeriv_def, twoPointWeightedMeasure_real_univ hs_inv.le le_rfl, add_zero,
      h_pt (Sum.inl PUnit.unit) (hν_inl ▸ (ENNReal.ofReal_pos.mpr hs_inv).ne'),
      Set.indicator_of_mem rfl, Pi.one_apply, ENNReal.toReal_one, mul_one, inv_inv]
    exact Set.mem_Icc.mpr ⟨le_rfl, le_rfl⟩
  have hD_map : D ((effectiveMeasure μ ν).map T) ((effectiveRefMeasure μ ν).map T) := by
    rw [h_map_μ, h_map_ν]
    have _ := atomicMeasure_neZero hs_inv
    exact boundedRnDerivIn_self hD _
  have h_lhs : H μ ν = atomicScale H s := by
    rw [hEff μ ν hμν hD_μν, ← h1 T _ _ (effectiveMeasure_ac hμν) hD_eff hD_map, h_map_μ, h_map_ν,
      atomicScale_def]
  have hA' := (postulateADom_def H D).mp hA
  have h_rhs : H ν ν = atomicScale H r := by
    have _ := atomicMeasure_neZero hr_inv; rw [atomicScale_def]
    exact hA'.2 ν (atomicMeasure.{u} r⁻¹) (boundedRnDerivIn_self hD _)
      (boundedRnDerivIn_self hD _) (by
        rw [twoPointWeightedMeasure_real_univ hs_inv.le hrs_diff.le, add_sub_cancel,
          atomicMeasure_real_univ hr_inv.le])
  have h_not_prop : ¬ ∃ c : ℝ, 0 < c ∧ μ = ENNReal.ofReal c • ν := by
    rintro ⟨c, hc, hμc⟩
    have h0 : μ {Sum.inr PUnit.unit} = 0 := by simp [μ, twoPointWeightedMeasure_def, hm_inr]
    have hpos : (ENNReal.ofReal c • ν) {Sum.inr PUnit.unit} ≠ 0 := by
      rw [smul_apply, smul_eq_mul, hν_inr]
      exact mul_ne_zero (ENNReal.ofReal_pos.mpr hc).ne' (ENNReal.ofReal_pos.mpr hrs_diff).ne'
    exact hpos (hμc ▸ h0)
  have h_lt :=
    lt_of_le_of_ne (hA'.1 μ ν hμν hD_μν).1 (mt (hA'.1 μ ν hμν hD_μν).2.mp h_not_prop)
  rwa [h_lhs, h_rhs] at h_lt

/-- Splitting a nonzero finite measure `μ` and its inverse-weighted reference measure
`invWeightedRef μ s` along a measurable set `A` with `0 < μ A` and `0 < μ Aᶜ` via
`MeasurableEquiv.sumCompl` (`L2158-2214`). -/
theorem invWeightedRef_sumCompl {Z : Type*} [MeasurableSpace Z] (μ : Measure Z)
    [NeZero μ] [IsFiniteMeasure μ] (s : SimpleFunc Z ℝ) (hs_pos : ∀ z, 0 < s z)
    {A : Set Z} [DecidablePred (· ∈ A)] (hA : MeasurableSet A)
    (hμA : 0 < μ A) (hμAc : 0 < μ Aᶜ) :
    let μ₁ : Measure A := μ.comap Subtype.val
    let μ₂ : Measure (Aᶜ : Set Z) := μ.comap Subtype.val
    let s₁ : SimpleFunc A ℝ := s.comp Subtype.val measurable_subtype_coe
    let s₂ : SimpleFunc (Aᶜ : Set Z) ℝ := s.comp Subtype.val measurable_subtype_coe
    let e := MeasurableEquiv.sumCompl hA
    NeZero μ₁ ∧ IsFiniteMeasure μ₁ ∧ NeZero μ₂ ∧ IsFiniteMeasure μ₂ ∧
      (disjointSum μ₁ μ₂).map e = μ ∧
      (disjointSumRef μ₁ (invWeightedRef μ₁ s₁) μ₂ (invWeightedRef μ₂ s₂)).map e =
        invWeightedRef μ s := by
  intro μ₁ μ₂ s₁ s₂ e
  have h_ne : ∀ {S : Set Z}, MeasurableSet S → 0 < μ S →
      NeZero (μ.comap (Subtype.val : S → Z)) := fun {S} hS hμS ↦ ⟨fun h ↦ hμS.ne' <| by
    have h0 : (μ.comap (Subtype.val : S → Z)) Set.univ = 0 := by rw [h]; rfl
    rwa [Measure.comap_apply Subtype.val Subtype.val_injective
      (fun _ hu ↦ hS.subtype_image hu) μ MeasurableSet.univ, Subtype.coe_image_univ] at h0⟩
  have h_fin : ∀ {S : Set Z}, IsFiniteMeasure (μ.comap (Subtype.val : S → Z)) := fun {S} ↦
    ⟨lt_of_le_of_lt (Measure.comap_apply_le Subtype.val μ MeasurableSet.univ.nullMeasurableSet)
      (measure_lt_top μ _)⟩
  have hμ₁_ne := h_ne hA hμA; have hμ₂_ne := h_ne hA.compl hμAc
  have hμ₁_fin : IsFiniteMeasure μ₁ := h_fin; have hμ₂_fin : IsFiniteMeasure μ₂ := h_fin
  have hmap₁ := char_map_subtype_val_comap μ hA; have hmap₂ := char_map_subtype_val_comap μ hA.compl
  have h_sum_map : (disjointSum μ₁ μ₂).map e = μ := by
    rw [disjointSum_def, Measure.map_add _ _ e.measurable,
      Measure.map_map e.measurable measurable_inl, Measure.map_map e.measurable measurable_inr]
    change μ₁.map Subtype.val + μ₂.map Subtype.val = μ
    rw [hmap₁, hmap₂, Measure.restrict_add_restrict_compl hA]
  have hm_pos := char_measureReal_univ_pos μ
  have hm_sum : μ₁.real Set.univ + μ₂.real Set.univ = μ.real Set.univ := by
    have h1 := congrArg (fun m : Measure Z ↦ m.real Set.univ) h_sum_map
    rwa [map_measureReal_apply e.measurable MeasurableSet.univ, Set.preimage_univ,
      disjointSum_real_univ] at h1
  have h_sub_map : ∀ {S : Set Z} (hS : MeasurableSet S) (μS : Measure S) [NeZero μS]
      [IsFiniteMeasure μS] (hmapS : μS.map Subtype.val = μ.restrict S),
      let sS : SimpleFunc S ℝ := s.comp Subtype.val measurable_subtype_coe
      ENNReal.ofReal (μS.real Set.univ / μ.real Set.univ) •
          ((invWeightedRef μS sS).map Subtype.val) = (invWeightedRef μ s).restrict S := by
    intro S hS μS _ _ hmapS sS; have hmS_pos := char_measureReal_univ_pos μS
    ext B hB
    rw [smul_apply, smul_eq_mul, Measure.map_apply measurable_subtype_coe hB, invWeightedRef_def,
      withDensity_apply _ (measurable_subtype_coe hB), Measure.restrict_apply hB,
      invWeightedRef_def, withDensity_apply _ (hB.inter hS)]
    have h_ind : ∫⁻ a in Subtype.val ⁻¹' B, ENNReal.ofReal (μS.real Set.univ * sS a)⁻¹ ∂μS =
        ∫⁻ z in B ∩ S, ENNReal.ofReal (μS.real Set.univ * s z)⁻¹ ∂μ := by
      have h_eq1 : ∫⁻ a in Subtype.val ⁻¹' B, ENNReal.ofReal (μS.real Set.univ * sS a)⁻¹ ∂μS =
          ∫⁻ a, B.indicator (fun z ↦ ENNReal.ofReal (μS.real Set.univ * s z)⁻¹) a.1 ∂μS :=
        (lintegral_indicator (measurable_subtype_coe hB) _).symm
      have hmeas_ind : Measurable
          (B.indicator (fun z ↦ ENNReal.ofReal (μS.real Set.univ * s z)⁻¹)) :=
        ((measurable_const.mul s.measurable).inv.ennreal_ofReal).indicator hB
      rw [h_eq1, ← lintegral_map hmeas_ind measurable_subtype_coe, hmapS,
        lintegral_indicator hB, Measure.restrict_restrict hB]
    rw [h_ind, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    congr 1; ext z; rw [← ENNReal.ofReal_mul (div_pos hmS_pos hm_pos).le]
    congr 1; have hsz := hs_pos z; field_simp [hmS_pos.ne', hm_pos.ne', hsz.ne']
  have h_ref_map :
      (disjointSumRef μ₁ (invWeightedRef μ₁ s₁) μ₂ (invWeightedRef μ₂ s₂)).map e =
        invWeightedRef μ s := by
    rw [disjointSumRef_def, disjointSum_def, hm_sum, Measure.map_add _ _ e.measurable,
      Measure.map_map e.measurable measurable_inl, Measure.map_map e.measurable measurable_inr,
      Measure.map_smul _ (e.measurable.comp measurable_inl).aemeasurable,
      Measure.map_smul _ (e.measurable.comp measurable_inr).aemeasurable]
    change ENNReal.ofReal (μ₁.real Set.univ / μ.real Set.univ) •
        ((invWeightedRef μ₁ s₁).map Subtype.val) +
      ENNReal.ofReal (μ₂.real Set.univ / μ.real Set.univ) •
        ((invWeightedRef μ₂ s₂).map Subtype.val) = _
    rw [h_sub_map hA μ₁ hmap₁, h_sub_map hA.compl μ₂ hmap₂,
      Measure.restrict_add_restrict_compl hA]
  exact ⟨hμ₁_ne, hμ₁_fin, hμ₂_ne, hμ₂_fin, h_sum_map, h_ref_map⟩

private lemma char_invWeightedRef_D_of_simpleFunc
    {D : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → Prop}
    (hD : BoundedRnDerivIn.{u} D) {Z : Type u} [MeasurableSpace Z]
    (μ : Measure Z) [NeZero μ] [IsFiniteMeasure μ]
    (s : SimpleFunc Z ℝ) (hs_pos : ∀ z, 0 < s z) :
    D μ (invWeightedRef μ s) := by
  classical
  have hne : Nonempty Z := by
    by_contra hE; rw [not_nonempty_iff] at hE; exact NeZero.ne μ (Measure.eq_zero_of_isEmpty μ)
  have hr_ne : s.range.Nonempty := ⟨s hne.some, SimpleFunc.mem_range_self _ _⟩
  let a := s.range.min' hr_ne; let b := s.range.max' hr_ne
  obtain ⟨z₀, hz₀⟩ := SimpleFunc.mem_range.mp (s.range.min'_mem hr_ne)
  have ha : 0 < a := by dsimp only [a]; rw [← hz₀]; exact hs_pos z₀
  have hab : a ≤ b := Finset.min'_le _ _ (s.range.max'_mem hr_ne)
  have _ : IsFiniteMeasure (invWeightedRef μ s) :=
    invWeightedRef_isFinite hs_pos (simpleFunc_pos_integrable_inv s hs_pos)
  have _ : NeZero (invWeightedRef μ s) := invWeightedRef_neZero s.measurable hs_pos
  refine ((boundedRnDerivIn_def D).mp hD) ha hab μ (invWeightedRef μ s)
    (ac_invWeightedRef s.measurable hs_pos) ?_
  filter_upwards [normRnDeriv_invWeightedRef s.measurable hs_pos
    (simpleFunc_pos_integrable_inv s hs_pos)] with z hz
  rw [hz]
  exact ⟨Finset.min'_le _ _ (SimpleFunc.mem_range_self _ _),
    Finset.le_max' _ _ (SimpleFunc.mem_range_self _ _)⟩

private lemma simpleFunc_entropy_eq_pos_cells
    {H : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → ℝ}
    {D : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → Prop}
    (hD : BoundedRnDerivIn.{u} D) (hA : PostulateADom.{u} H D) (h1 : Postulate1Dom.{u} H D)
    {I : Set ℝ} {φ : ℝ → ℝ} (h5p : Postulate5PrimeOnDom.{u} H D I φ) :
    ∀ (n : ℕ) {Z : Type u} [MeasurableSpace Z] (μ : Measure Z) [NeZero μ] [IsFiniteMeasure μ]
      (s : SimpleFunc Z ℝ), s.range.card ≤ n → (∀ z, 0 < s z) →
      (∀ c ∈ s.range, 0 < μ (s ⁻¹' {c})) →
      H μ (invWeightedRef μ s) =
        Real.invOnSet φ I ((μ.real Set.univ)⁻¹ * ∫ z, (φ ∘ atomicScale H) (s z) ∂μ) := by
  rw [postulate5PrimeOnDom_def] at h5p; rw [postulate1Dom_def] at h1
  obtain ⟨hI_conv, hφ_cont, hφ_mono, h_range, h_sum⟩ := h5p
  intro n; induction n with
  | zero =>
    intro Z _ μ _ _ s hcard _ _
    have hne : Nonempty Z := by
      by_contra hE; rw [not_nonempty_iff] at hE; exact NeZero.ne μ (Measure.eq_zero_of_isEmpty μ)
    exact absurd hcard (Nat.not_le_of_gt (Finset.card_pos.mpr
      ⟨s hne.some, SimpleFunc.mem_range_self s hne.some⟩))
  | succ n ih =>
    intro Z _ μ _ _ s hcard hs_pos hs_cells
    classical
    rcases le_or_gt s.range.card 1 with h1_card | hgt_card
    · have hne : Nonempty Z := by
        by_contra hE; rw [not_nonempty_iff] at hE; exact NeZero.ne μ (Measure.eq_zero_of_isEmpty μ)
      obtain ⟨c, hc_range⟩ := Finset.card_eq_one.mp (le_antisymm h1_card
        (Finset.card_pos.mpr ⟨s hne.some, SimpleFunc.mem_range_self s hne.some⟩))
      have hs_eq : ∀ z, s z = c := fun z ↦
        Finset.mem_singleton.mp (hc_range ▸ SimpleFunc.mem_range_self s z)
      have hc_pos : 0 < c := hs_eq hne.some ▸ hs_pos hne.some
      have hm_pos := char_measureReal_univ_pos μ; let ν := invWeightedRef μ s
      have _ : IsFiniteMeasure ν :=
        invWeightedRef_isFinite hs_pos (simpleFunc_pos_integrable_inv s hs_pos)
      have _ : NeZero ν := invWeightedRef_neZero s.measurable hs_pos
      have hν_eq : ν = ENNReal.ofReal (μ.real Set.univ * c)⁻¹ • μ := by
        dsimp only [ν]; rw [invWeightedRef_def,
          (show (fun z ↦ ENNReal.ofReal (μ.real Set.univ * s z)⁻¹) =
            fun _ ↦ ENNReal.ofReal (μ.real Set.univ * c)⁻¹ from by ext z; rw [hs_eq z]),
          withDensity_const]
      have hμ_prop : μ = ENNReal.ofReal (μ.real Set.univ * c) • ν := by
        rw [hν_eq, smul_smul, ← ENNReal.ofReal_mul (mul_pos hm_pos hc_pos).le,
          mul_inv_cancel₀ (mul_pos hm_pos hc_pos).ne', ENNReal.ofReal_one, one_smul]
      have hν_univ : ν.real Set.univ = (atomicMeasure.{u} c⁻¹).real Set.univ := by
        rw [hν_eq, measureReal_def, smul_apply, smul_eq_mul, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (inv_pos.mpr (mul_pos hm_pos hc_pos)).le, ← measureReal_def,
          atomicMeasure_real_univ (inv_pos.mpr hc_pos).le, mul_inv]; field_simp [hm_pos.ne']
      have _ := atomicMeasure_neZero (inv_pos.mpr hc_pos)
      have hD_μν : D μ ν := char_invWeightedRef_D_of_simpleFunc hD μ s hs_pos
      have hA' := (postulateADom_def H D).mp hA
      have h_lhs : H μ ν = atomicScale H c := by
        rw [atomicScale_def]
        exact ((hA'.1 μ ν (ac_invWeightedRef (μ := μ) s.measurable hs_pos) hD_μν).2.mpr
          ⟨μ.real Set.univ * c, mul_pos hm_pos hc_pos, hμ_prop⟩).trans
          (hA'.2 ν (atomicMeasure.{u} c⁻¹) (boundedRnDerivIn_self hD _)
            (boundedRnDerivIn_self hD _) hν_univ)
      have h_int : (μ.real Set.univ)⁻¹ * ∫ z, (φ ∘ atomicScale H) (s z) ∂μ =
          φ (atomicScale H c) := by
        rw [show (fun z ↦ (φ ∘ atomicScale H) (s z)) = fun _ ↦ φ (atomicScale H c) from by
            ext z; simp [hs_eq z],
          integral_const, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hm_pos.ne', one_mul]
      rw [h_lhs, h_int]
      exact (Real.invOnSet_apply_of_injOn (hφ_mono.elim (fun h ↦ h.injOn) (fun h ↦ h.injOn))
        (by rw [atomicScale_def]; exact h_range _ _ .rfl (boundedRnDerivIn_self hD _))).symm
    · obtain ⟨c, hc_mem⟩ := Finset.card_pos.mp (lt_trans zero_lt_one hgt_card)
      let A : Set Z := s ⁻¹' {c}; have hA_meas : MeasurableSet A := s.measurableSet_preimage {c}
      have hμAc : 0 < μ Aᶜ := by
        obtain ⟨d, hd_mem, hdc⟩ : ∃ d ∈ s.range, d ≠ c := by
          by_contra h_all; push Not at h_all
          have hle := (Finset.card_le_card fun d hd ↦
            Finset.mem_singleton.mpr (h_all d hd)).trans_eq (Finset.card_singleton c)
          omega
        exact lt_of_lt_of_le (hs_cells d hd_mem) (measure_mono fun z hz hza ↦
          hdc ((Set.mem_singleton_iff.mp hz).symm.trans (Set.mem_singleton_iff.mp hza)))
      let μ₁ : Measure A := μ.comap Subtype.val
      let μ₂ : Measure (Aᶜ : Set Z) := μ.comap Subtype.val
      let s₁ : SimpleFunc A ℝ := s.comp Subtype.val measurable_subtype_coe
      let s₂ : SimpleFunc (Aᶜ : Set Z) ℝ := s.comp Subtype.val measurable_subtype_coe
      let e := MeasurableEquiv.sumCompl hA_meas
      obtain ⟨hμ₁_ne, hμ₁_fin, hμ₂_ne, hμ₂_fin, h_sum_map, h_ref_map⟩ :=
        invWeightedRef_sumCompl μ s hs_pos hA_meas (hs_cells c hc_mem) hμAc
      have hs₁_pos : ∀ a : A, 0 < s₁ a := fun a ↦ hs_pos a.1
      have hs₂_pos : ∀ b : (Aᶜ : Set Z), 0 < s₂ b := fun b ↦ hs_pos b.1
      have hs₁_card : s₁.range.card ≤ n := (Finset.card_le_card fun y hy ↦ by
        rcases SimpleFunc.mem_range.mp hy with ⟨a, rfl⟩; exact Finset.mem_singleton.mpr a.2).trans
        (by simp; omega)
      have hs₂_card : s₂.range.card ≤ n := (Finset.card_le_card fun y hy ↦ by
        rcases SimpleFunc.mem_range.mp hy with ⟨b, rfl⟩
        exact Finset.mem_erase.mpr ⟨b.2, SimpleFunc.mem_range_self s b.1⟩).trans
        (by have := Finset.card_erase_lt_of_mem hc_mem; omega)
      have hs₁_cells : ∀ d ∈ s₁.range, 0 < μ₁ (s₁ ⁻¹' {d}) := fun d hd ↦ by
        rcases SimpleFunc.mem_range.mp hd with ⟨a, rfl⟩
        have hpre : s₁ ⁻¹' {s₁ a} = Set.univ := by
          ext a'; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_univ, iff_true,
            s₁, SimpleFunc.coe_comp, Function.comp_apply]; exact a'.2.trans a.2.symm
        rw [hpre, Measure.comap_apply Subtype.val Subtype.val_injective
          (fun _ hu ↦ hA_meas.subtype_image hu) μ MeasurableSet.univ, Subtype.coe_image_univ]
        exact hs_cells c hc_mem
      have hs₂_cells : ∀ d ∈ s₂.range, 0 < μ₂ (s₂ ⁻¹' {d}) := fun d hd ↦ by
        rcases SimpleFunc.mem_range.mp hd with ⟨b, rfl⟩
        have him : Subtype.val '' (s₂ ⁻¹' {s₂ b}) = s ⁻¹' {s b.1} := by
          ext z; exact ⟨fun ⟨_, hz'd, hzz'⟩ ↦ hzz' ▸ hz'd, fun hz ↦ ⟨⟨z, fun hza ↦
            b.2 ((Set.mem_singleton_iff.mp hz).symm.trans hza)⟩, hz, rfl⟩⟩
        rw [Measure.comap_apply Subtype.val Subtype.val_injective
          (fun _ hu ↦ hA_meas.compl.subtype_image hu) μ (s₂.measurableSet_preimage _), him]
        exact hs_cells _ (SimpleFunc.mem_range_self s b.1)
      let ν₁ := invWeightedRef μ₁ s₁; let ν₂ := invWeightedRef μ₂ s₂
      have _ : IsFiniteMeasure ν₁ :=
        invWeightedRef_isFinite hs₁_pos (simpleFunc_pos_integrable_inv s₁ hs₁_pos)
      have _ : NeZero ν₁ := invWeightedRef_neZero s₁.measurable hs₁_pos
      have _ : IsFiniteMeasure ν₂ :=
        invWeightedRef_isFinite hs₂_pos (simpleFunc_pos_integrable_inv s₂ hs₂_pos)
      have _ : NeZero ν₂ := invWeightedRef_neZero s₂.measurable hs₂_pos
      have hμ₁ν₁ := ac_invWeightedRef (μ := μ₁) s₁.measurable hs₁_pos
      have hμ₂ν₂ := ac_invWeightedRef (μ := μ₂) s₂.measurable hs₂_pos
      have _ := disjointSum_neZero_left μ₁ μ₂; have _ := disjointSumRef_neZero μ₁ ν₁ μ₂ ν₂
      have hD_μ₁ν₁ : D μ₁ ν₁ := char_invWeightedRef_D_of_simpleFunc hD μ₁ s₁ hs₁_pos
      have hD_μ₂ν₂ : D μ₂ ν₂ := char_invWeightedRef_D_of_simpleFunc hD μ₂ s₂ hs₂_pos
      have hD_sum : D (disjointSum μ₁ μ₂) (disjointSumRef μ₁ ν₁ μ₂ ν₂) := by
        have hne_Z : Nonempty Z := by
          by_contra hE; rw [not_nonempty_iff] at hE
          exact NeZero.ne μ (Measure.eq_zero_of_isEmpty μ)
        have hr_ne : s.range.Nonempty := ⟨s hne_Z.some, SimpleFunc.mem_range_self _ _⟩
        let a := s.range.min' hr_ne; let b := s.range.max' hr_ne
        obtain ⟨z₀, hz₀⟩ := SimpleFunc.mem_range.mp (s.range.min'_mem hr_ne)
        have ha : 0 < a := by dsimp only [a]; rw [← hz₀]; exact hs_pos z₀
        have hab : a ≤ b := Finset.min'_le _ _ (s.range.max'_mem hr_ne)
        refine ((boundedRnDerivIn_def D).mp hD) ha hab _ _ (disjointSum_ac hμ₁ν₁ hμ₂ν₂) ?_
        have h_inl : ∀ᵐ x ∂μ₁, normRnDeriv (disjointSum μ₁ μ₂) (disjointSumRef μ₁ ν₁ μ₂ ν₂)
            (Sum.inl x) ∈ Set.Icc a b := by
          filter_upwards [ae_iff.mpr (hμ₁ν₁ (normRnDeriv_disjointSum_inl μ₁ ν₁ μ₂ ν₂)),
            normRnDeriv_invWeightedRef s₁.measurable hs₁_pos
              (simpleFunc_pos_integrable_inv s₁ hs₁_pos)] with x hx1 hx2
          rw [hx1, hx2]; change s x.1 ∈ Set.Icc a b
          exact ⟨Finset.min'_le _ _ (SimpleFunc.mem_range_self _ _),
            Finset.le_max' _ _ (SimpleFunc.mem_range_self _ _)⟩
        have h_inr : ∀ᵐ y ∂μ₂, normRnDeriv (disjointSum μ₁ μ₂) (disjointSumRef μ₁ ν₁ μ₂ ν₂)
            (Sum.inr y) ∈ Set.Icc a b := by
          filter_upwards [ae_iff.mpr (hμ₂ν₂ (normRnDeriv_disjointSum_inr μ₁ ν₁ μ₂ ν₂)),
            normRnDeriv_invWeightedRef s₂.measurable hs₂_pos
              (simpleFunc_pos_integrable_inv s₂ hs₂_pos)] with y hy1 hy2
          rw [hy1, hy2]; change s y.1 ∈ Set.Icc a b
          exact ⟨Finset.min'_le _ _ (SimpleFunc.mem_range_self _ _),
            Finset.le_max' _ _ (SimpleFunc.mem_range_self _ _)⟩
        have hmP : MeasurableSet {z | normRnDeriv (disjointSum μ₁ μ₂)
            (disjointSumRef μ₁ ν₁ μ₂ ν₂) z ∈ Set.Icc a b} :=
          measurableSet_Icc.preimage (measurable_normRnDeriv _ _)
        have h_add : ∀ᵐ z ∂(μ₁.map Sum.inl + μ₂.map Sum.inr),
            normRnDeriv (disjointSum μ₁ μ₂) (disjointSumRef μ₁ ν₁ μ₂ ν₂) z ∈ Set.Icc a b :=
          ae_add_measure_iff.mpr ⟨(ae_map_iff measurable_inl.aemeasurable hmP).mpr h_inl,
            (ae_map_iff measurable_inr.aemeasurable hmP).mpr h_inr⟩
        exact (congrArg (fun m ↦ ∀ᵐ z ∂m,
          normRnDeriv (disjointSum μ₁ μ₂) (disjointSumRef μ₁ ν₁ μ₂ ν₂) z ∈ Set.Icc a b)
          (disjointSum_def μ₁ μ₂).symm).mp h_add
      have _ : IsFiniteMeasure (invWeightedRef μ s) :=
        invWeightedRef_isFinite hs_pos (simpleFunc_pos_integrable_inv s hs_pos)
      have _ : NeZero (invWeightedRef μ s) := invWeightedRef_neZero s.measurable hs_pos
      have hD_map : D ((disjointSum μ₁ μ₂).map e) ((disjointSumRef μ₁ ν₁ μ₂ ν₂).map e) := by
        rw [h_sum_map, h_ref_map]; exact char_invWeightedRef_D_of_simpleFunc hD μ s hs_pos
      have h_rel := h1 e (disjointSum μ₁ μ₂) (disjointSumRef μ₁ ν₁ μ₂ ν₂)
        (disjointSum_ac hμ₁ν₁ hμ₂ν₂) hD_sum hD_map
      rw [h_sum_map, h_ref_map] at h_rel
      let g := φ ∘ atomicScale H
      have h_int_g : Integrable (fun z ↦ g (s z)) μ := char_simpleFunc_comp_integrable s g
      have h_side : ∀ {S : Set Z} (hS : MeasurableSet S) (μS : Measure S) [NeZero μS]
          [IsFiniteMeasure μS] (sS : SimpleFunc S ℝ) (hsS : ∀ w, 0 < sS w),
          μS = μ.comap Subtype.val → sS = s.comp Subtype.val measurable_subtype_coe →
          H μS (invWeightedRef μS sS) =
            Real.invOnSet φ I ((μS.real Set.univ)⁻¹ * ∫ w, g (sS w) ∂μS) →
          μS.real Set.univ * φ (H μS (invWeightedRef μS sS)) = ∫ z in S, g (s z) ∂μ := by
        intro S hS μS _ _ sS hsS hμ_eq hs_eq ihS
        have h_mem : ((μS.real Set.univ)⁻¹ * ∫ w, g (sS w) ∂μS) ∈ φ '' I :=
          integral_div_measure_mem_image hI_conv hφ_cont
            (Eventually.of_forall fun w ↦ by
              have _ := atomicMeasure_neZero (inv_pos.mpr (hsS w))
              rw [atomicScale_def]; exact h_range _ _ .rfl (boundedRnDerivIn_self hD _))
            (char_simpleFunc_comp_integrable sS g)
        rw [ihS, Real.apply_invOnSet_of_mem_image h_mem, ← mul_assoc,
          mul_inv_cancel₀ (char_measureReal_univ_pos μS).ne', one_mul, hμ_eq, hs_eq]
        have hmap := char_map_subtype_val_comap μ hS
        have haes : AEStronglyMeasurable (fun z ↦ g (s z))
            ((μ.comap (Subtype.val : S → Z)).map Subtype.val) := by
          rw [hmap]; exact h_int_g.restrict.aestronglyMeasurable
        rw [← hmap, integral_map measurable_subtype_coe.aemeasurable haes]; rfl
      have hm_sum : μ₁.real Set.univ + μ₂.real Set.univ = μ.real Set.univ := by
        have h1'' := congrArg (fun m : Measure Z ↦ m.real Set.univ) h_sum_map
        rwa [map_measureReal_apply e.measurable MeasurableSet.univ, Set.preimage_univ,
          disjointSum_real_univ] at h1''
      rw [h_rel, h_sum μ₁ ν₁ μ₂ ν₂ hμ₁ν₁ hμ₂ν₂ hD_μ₁ν₁ hD_μ₂ν₂ hD_sum,
        h_side hA_meas μ₁ s₁ hs₁_pos rfl rfl (ih μ₁ s₁ hs₁_card hs₁_pos hs₁_cells),
        h_side hA_meas.compl μ₂ s₂ hs₂_pos rfl rfl (ih μ₂ s₂ hs₂_card hs₂_pos hs₂_cells),
        integral_add_compl hA_meas h_int_g, hm_sum, div_eq_inv_mul]

/-- Simple-function entropy representation (`L2145-2241`): for any positive simple function
`s : SimpleFunc Z ℝ` on a `BoundedRnDerivIn` domain `D`, `H μ (invWeightedRef μ s)` equals the
`φ`-quasi-arithmetic mean of `(φ ∘ atomicScale H) ∘ s`. -/
theorem simpleFunc_entropy_eq
    {H : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → ℝ}
    {D : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → Prop}
    (hD : BoundedRnDerivIn.{u} D) (hA : PostulateADom.{u} H D) (h1 : Postulate1Dom.{u} H D)
    {I : Set ℝ} {φ : ℝ → ℝ} (h5p : Postulate5PrimeOnDom.{u} H D I φ)
    {Z : Type u} [MeasurableSpace Z] (μ : Measure Z) [NeZero μ] [IsFiniteMeasure μ]
    (s : SimpleFunc Z ℝ) (hs_pos : ∀ z, 0 < s z) :
    H μ (invWeightedRef μ s) =
      Real.invOnSet φ I ((μ.real Set.univ)⁻¹ * ∫ z, (φ ∘ atomicScale H) (s z) ∂μ) := by
  classical
  let P : Finset ℝ := s.range.filter (fun c ↦ 0 < μ (s ⁻¹' {c}))
  have hP_ne : P.Nonempty := by
    by_contra h_empty; rw [Finset.not_nonempty_iff_eq_empty] at h_empty
    have h_zero : ∀ c ∈ s.range, μ (s ⁻¹' {c}) = 0 := fun c hc ↦ by
      by_contra hne
      have hmem : c ∈ P := Finset.mem_filter.mpr ⟨hc, pos_iff_ne_zero.mpr hne⟩
      rw [h_empty] at hmem; exact Finset.notMem_empty c hmem
    have hμ0 : μ Set.univ = 0 := nonpos_iff_eq_zero.mp ((measure_mono fun z _ ↦
      Set.mem_iUnion₂.mpr ⟨s z, SimpleFunc.mem_range_self s z, rfl⟩).trans
      ((measure_biUnion_finset_le s.range (fun c ↦ s ⁻¹' {c})).trans
        (by simp [Finset.sum_eq_zero h_zero])))
    exact NeZero.ne μ (Measure.measure_univ_eq_zero.mp hμ0)
  obtain ⟨c₀, hc₀_mem⟩ := hP_ne
  have hc₀_pos : 0 < c₀ := by
    obtain ⟨z₀, hz₀⟩ := SimpleFunc.mem_range.mp (Finset.mem_filter.mp hc₀_mem).1
    exact hz₀ ▸ hs_pos z₀
  let U : Set Z := ⋃ c ∈ P, s ⁻¹' {c}
  let s' : SimpleFunc Z ℝ := SimpleFunc.piecewise U
    (Finset.measurableSet_biUnion P fun c _ ↦ s.measurableSet_preimage {c}) s
    (SimpleFunc.const Z c₀)
  have hs'_pos : ∀ z, 0 < s' z := fun z ↦ by
    rw [SimpleFunc.piecewise_apply]; split_ifs <;> [exact hs_pos z; exact hc₀_pos]
  have hU_compl : μ Uᶜ = 0 := by
    have hsub : Uᶜ ⊆ ⋃ c ∈ s.range \ P, s ⁻¹' {c} := fun z hz ↦
      Set.mem_iUnion₂.mpr ⟨s z, Finset.mem_sdiff.mpr ⟨SimpleFunc.mem_range_self s z,
        fun hzP ↦ hz (Set.mem_iUnion₂.mpr ⟨s z, hzP, rfl⟩)⟩, rfl⟩
    have h_zero : ∀ c ∈ s.range \ P, μ (s ⁻¹' {c}) = 0 := fun c hc ↦ by
      obtain ⟨hc_r, hc_not_P⟩ := Finset.mem_sdiff.mp hc
      rw [Finset.mem_filter, not_and, not_lt, nonpos_iff_eq_zero] at hc_not_P; exact hc_not_P hc_r
    exact nonpos_iff_eq_zero.mp ((measure_mono hsub).trans
      ((measure_biUnion_finset_le _ _).trans (by simp [Finset.sum_eq_zero h_zero])))
  have hs'_ae : s' =ᵐ[μ] s := by
    rw [EventuallyEq, ae_iff]
    have hsub : {z | ¬ s' z = s z} ⊆ Uᶜ := fun z hz hzu ↦ hz (by simp [s', hzu])
    exact nonpos_iff_eq_zero.mp ((measure_mono hsub).trans hU_compl.le)
  have hs'_cells : ∀ c ∈ s'.range, 0 < μ (s' ⁻¹' {c}) := fun c hc ↦ by
    have h_cell : ∀ d ∈ P, 0 < μ (s' ⁻¹' {d}) := fun d hd ↦
      lt_of_lt_of_le (Finset.mem_filter.mp hd).2 (measure_mono fun w hw ↦ by
        change s' w = d; rw [SimpleFunc.coe_piecewise,
          Set.piecewise_eq_of_mem _ _ _ (Set.mem_iUnion₂.mpr ⟨d, hd, hw⟩)]
        exact Set.mem_singleton_iff.mp hw)
    by_cases hcc₀ : c = c₀
    · exact hcc₀ ▸ h_cell c₀ hc₀_mem
    · obtain ⟨z, hz⟩ := SimpleFunc.mem_range.mp hc; rw [SimpleFunc.piecewise_apply] at hz
      have hzU : z ∈ U := by by_contra hnu; simp [hnu] at hz; exact hcc₀ hz.symm
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hzU h] at hz
      obtain ⟨d, hdP, hzd⟩ := Set.mem_iUnion₂.mp hzU
      exact ((Set.mem_singleton_iff.mp hzd).symm.trans hz) ▸ h_cell d hdP
  have href_eq : invWeightedRef μ s' = invWeightedRef μ s :=
    invWeightedRef_def μ s' ▸ invWeightedRef_def μ s ▸
      withDensity_congr_ae (hs'_ae.mono fun _ hz ↦ by dsimp only; rw [hz])
  have hint_eq : ∫ z, (φ ∘ atomicScale H) (s' z) ∂μ = ∫ z, (φ ∘ atomicScale H) (s z) ∂μ :=
    integral_congr_ae (hs'_ae.mono fun _ hz ↦ by dsimp only; rw [hz])
  rw [← href_eq, ← hint_eq]
  exact simpleFunc_entropy_eq_pos_cells hD hA h1 h5p s'.range.card μ s' le_rfl hs'_pos hs'_cells

/-- Generalized `(g, h)`-entropy is invariant under restriction to `effectiveSupport μ ν`
(`L2125-2128`). -/
theorem genGHEntropy_effective (g h : ℝ → ℝ) {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμν : μ ≪ ν)
    (h_aes : AEStronglyMeasurable (fun x ↦ g (normRnDeriv μ ν x)) μ) :
    genGHEntropy g h μ ν = genGHEntropy g h (effectiveMeasure μ ν) (effectiveRefMeasure μ ν) := by
  have hmap := map_subtype_val_effectiveMeasure μ ν hμν
  have h_aes' : AEStronglyMeasurable (fun x ↦ g (normRnDeriv μ ν x))
      ((effectiveMeasure μ ν).map Subtype.val) := by rw [hmap]; exact h_aes
  have h_int : ∫ y, g (normRnDeriv (effectiveMeasure μ ν) (effectiveRefMeasure μ ν) y)
      ∂(effectiveMeasure μ ν) = ∫ x, g (normRnDeriv μ ν x) ∂μ := by
    calc ∫ y, g (normRnDeriv (effectiveMeasure μ ν) (effectiveRefMeasure μ ν) y)
          ∂(effectiveMeasure μ ν)
        = ∫ y, g (normRnDeriv μ ν y.1) ∂(effectiveMeasure μ ν) :=
          integral_congr_ae ((normRnDeriv_effective μ ν hμν).mono fun y hy ↦ by dsimp only; rw [hy])
      _ = ∫ x, g (normRnDeriv μ ν x) ∂((effectiveMeasure μ ν).map Subtype.val) :=
          (integral_map measurable_subtype_coe.aemeasurable h_aes').symm
      _ = ∫ x, g (normRnDeriv μ ν x) ∂μ := by rw [hmap]
  rw [genGHEntropy_def, genGHEntropy_def, quasiArithmeticMean_def, quasiArithmeticMean_def,
    effectiveMeasure_real_univ μ ν hμν, h_int]

end Papers.arxiv_2608_13917
