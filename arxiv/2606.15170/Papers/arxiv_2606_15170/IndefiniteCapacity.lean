/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youcef Askoura, "The Dunford-Choquet
   integral", arXiv:2606.15170, https://arxiv.org/abs/2606.15170v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Hull
public import Papers.arxiv_2606_15170.Defs

import PaperLib.MeasureTheory.Integral.Choquet.Subadditivity
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# The Indefinite Dunford-Choquet Capacity

This module formalizes Subsection 2.1 of Askoura's preprint *The Dunford-Choquet integral*
(`arXiv:2606.15170v1`, lines 264–346) under standard Lean axioms, together with a finite-carrier
counterexample to Proposition 1(1) and sharp null-additivity/subadditivity repairs:

1. **`ℋ₀`-valued indefinite capacity, `I_f`-null sets, and `I_f`-null-additivity**:
   `indefiniteDunfordChoquet` views `E ↦ I_f(E)` as a map into `Convex.posHomSubmodule
   (StrongDual ℝ X)` (`ℋ₀`), and `IsIndefiniteNull` / `IsIndefiniteNullAdditive` formalize
   hereditary `I_f`-nullity and `I_f`-null-additivity.
2. **Proposition 1 (null sets and null-additivity)**:
   - Proposition 1(1) ("`ν`-null implies `I_f`-null") fails for general monotone capacities when
     `x^* ∘ f` takes negative values: on `Bool` with `SetCapacity.unanimityBoolCapacity`,
     `{true}` is `ν`-null and `f ≡ -1` is Dunford-Choquet integrable, yet
     `I_f({true}) id = -1 ≠ 0` (`not_isIndefiniteNull_singleton_true_unanimityBoolCapacity`).
     It holds cleanly whenever `ν` is null-additive (`isIndefiniteNull_of_isNull`), subadditive
     (`isIndefiniteNull_of_isNull_of_isSubadditive`), or when `0 ≤ x^* (f ω)` on `E`
     (`dunfordChoquetIntegral_inter_eq_zero_of_isNull_of_nonneg`).
   - Proposition 1(2) (`isNull_of_isIndefiniteNull`): if `E` is `I_f`-null and
     `0 ∉ closure (convexHull ℝ (f '' E))`, Hahn-Banach strict separation implies `E` is
     `ν`-null, and `f ≡ 0` shows `0 ∉ closure (convexHull ℝ (f '' E))` is sharp.
   - Proposition 1(3) (`isIndefiniteNullAdditive_of_isNullAdditive`): if `ν` is monotone and
     null-additive and `f` is Dunford-Choquet integrable, then `I_f` is null-additive with
     respect to all `I_f`-null sets (proved by testing upper and lower tail slices against
     `mul_le_choquetIntegral_of_nonneg`), alongside the `ν`-null union invariance
     `dunfordChoquetIntegral_union_of_isNull`.
3. **Definition 2 and Proposition 2**:
   `IsWeaklySubadditive` and `IsWeaklySuperadditive` formalize pointwise weak subadditivity and
   weak superadditivity on disjoint measurable sets; submodularity of `ν` implies weak
   subadditivity of `I_f` (`isWeaklySubadditive_dunfordChoquetIntegral`), and supermodularity of
   `ν` implies weak superadditivity of `I_f` (`isWeaklySuperadditive_dunfordChoquetIntegral`),
   verified jointly with strictly non-additive witnesses.

## Main declarations

- `Papers.arxiv_2606_15170.indefiniteDunfordChoquet`
- `Papers.arxiv_2606_15170.IsIndefiniteNull`
- `Papers.arxiv_2606_15170.IsIndefiniteNullAdditive`
- `Papers.arxiv_2606_15170.not_isIndefiniteNull_singleton_true_unanimityBoolCapacity`
- `Papers.arxiv_2606_15170.isIndefiniteNull_of_isNull`
- `Papers.arxiv_2606_15170.isIndefiniteNull_of_isNull_of_isSubadditive`
- `Papers.arxiv_2606_15170.isNull_of_isIndefiniteNull`
- `Papers.arxiv_2606_15170.dunfordChoquetIntegral_union_of_isNull`
- `Papers.arxiv_2606_15170.isIndefiniteNullAdditive_of_isNullAdditive`
- `Papers.arxiv_2606_15170.IsWeaklySubadditive`
- `Papers.arxiv_2606_15170.IsWeaklySuperadditive`
- `Papers.arxiv_2606_15170.isWeaklySubadditive_dunfordChoquetIntegral`
- `Papers.arxiv_2606_15170.isWeaklySuperadditive_dunfordChoquetIntegral`

## Source correspondence

Compiled source `Dunford-Choquet22122018_copie_ArXiv.tex`
(`arXiv:2606.15170v1`, Subsection 2.1, lines 264–346):
- `ℋ₀`-valued capacity `I_f` (lines 264–270) — `indefiniteDunfordChoquet`.
- `I_f`-null and `I_f` null-additivity (line 271) — `IsIndefiniteNull`,
  `IsIndefiniteNullAdditive`.
- Proposition 1(1) (lines 275, 284) — `prop1_part1_counterexample`,
  `isIndefiniteNull_of_isNull`, `isIndefiniteNull_of_isNull_of_isSubadditive`,
  `dunfordChoquetIntegral_inter_eq_zero_of_isNull_of_nonneg`.
- Proposition 1(2) and `f ≡ 0` sharpness remark (lines 276, 286–295, 321) —
  `isNull_of_isIndefiniteNull`, `isIndefiniteNull_zero_fun`,
  `exists_isIndefiniteNull_zero_not_isNull`.
- Proposition 1(3) (lines 277, 297–310) — `dunfordChoquetIntegral_union_of_isNull`,
  `isIndefiniteNullAdditive_of_isNullAdditive`.
- Definition 2 (lines 324–326) — `IsWeaklySubadditive`, `IsWeaklySuperadditive`.
- Proposition 2 `\label{PWA}` (lines 328–346) — `isWeaklySubadditive_dunfordChoquetIntegral`,
  `isWeaklySuperadditive_dunfordChoquetIntegral`.

## Formalization Notes

- Proposition 1(1) (lines 275, 284) asserts that under the standing assumptions (`ν` a finite
  monotone capacity), every `ν`-null set `E` is `I_f`-null. Because the asymmetric Choquet integral
  depends on `ν(Aᶜ) - ν(Ω)` on `{t < 0}`, `ν(Z ∩ E) = 0` only kills the upper integral and fails
  when `x^* ∘ f` is negative and `ν` is not null-additive (`prop1_part1_counterexample`). Null
  additivity (`isIndefiniteNull_of_isNull`), subadditivity
  (`isIndefiniteNull_of_isNull_of_isSubadditive`), or nonnegativity on `E`
  (`dunfordChoquetIntegral_inter_eq_zero_of_isNull_of_nonneg`) repairs the implication.
- In the proof of Proposition 1(3) (line 297), the text assumes `Z` is `ν`-null rather than
  `I_f`-null; the stated proposition (`isIndefiniteNullAdditive_of_isNullAdditive`) holds for all
  `I_f`-null sets `Z` by verifying `ν`-nullity of the tail slices `Z ∩ {t < x^* ∘ f}` (`t > 0`)
  and `(Z \ E) ∩ {x^* ∘ f ≤ t}` (`t < 0`).
-/

public section

namespace Papers.arxiv_2606_15170

open MeasureTheory Set

/-! ### `ℋ₀`-Valued Indefinite Capacity, `I_f`-Null Sets, and Null-Additivity -/

section IndefiniteCapacitySpace

variable {Ω X : Type*} [MeasurableSpace Ω] [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The indefinite Dunford-Choquet capacity `E ↦ I_f(E)` viewed as a set function into the real
vector space `ℋ₀ = Convex.posHomSubmodule (StrongDual ℝ X)` of positively homogeneous functions
on `X^*`. -/
noncomputable def indefiniteDunfordChoquet {ν : Set Ω → ℝ} (hν : SetCapacity.IsCapacity ν)
    (f : Ω → X) (E : Set Ω) : Convex.posHomSubmodule (StrongDual ℝ X) :=
  dunfordChoquetPosHom hν f E

theorem indefiniteDunfordChoquet_def {ν : Set Ω → ℝ} (hν : SetCapacity.IsCapacity ν)
    (f : Ω → X) (E : Set Ω) :
    indefiniteDunfordChoquet hν f E = dunfordChoquetPosHom hν f E := by
  unfold indefiniteDunfordChoquet; rfl

@[simp, grind =]
theorem coe_indefiniteDunfordChoquet {ν : Set Ω → ℝ} (hν : SetCapacity.IsCapacity ν)
    (f : Ω → X) (E : Set Ω) :
    (indefiniteDunfordChoquet hν f E : StrongDual ℝ X → ℝ) = dunfordChoquetIntegral ν f E := by
  unfold indefiniteDunfordChoquet; rfl

/-- On `∅`, `indefiniteDunfordChoquet` evaluates to `0 : Convex.posHomSubmodule (StrongDual ℝ X)`.
-/
theorem indefiniteDunfordChoquet_empty {ν : Set Ω → ℝ} (hν : SetCapacity.IsCapacity ν)
    (f : Ω → X) :
    indefiniteDunfordChoquet hν f ∅ = 0 := by
  ext xStar
  rw [coe_indefiniteDunfordChoquet, dunfordChoquetIntegral_empty hν]
  rfl

/-- For the zero function `0 : Ω → X`, `indefiniteDunfordChoquet` vanishes on every set. -/
theorem indefiniteDunfordChoquet_zero {ν : Set Ω → ℝ} (hν : SetCapacity.IsCapacity ν)
    (E : Set Ω) :
    indefiniteDunfordChoquet hν (0 : Ω → X) E = 0 := by
  ext xStar
  rw [coe_indefiniteDunfordChoquet, dunfordChoquetIntegral_zero hν]
  rfl

/-- A measurable set `E` is *`I_f`-null* (`IsIndefiniteNull ν f E`) if `E` is measurable and
`dunfordChoquetIntegral ν f (Z ∩ E) = 0` for every measurable set `Z`. -/
def IsIndefiniteNull (ν : Set Ω → ℝ) (f : Ω → X) (E : Set Ω) : Prop :=
  MeasurableSet E ∧ ∀ Z : Set Ω, MeasurableSet Z → dunfordChoquetIntegral ν f (Z ∩ E) = 0

theorem isIndefiniteNull_def (ν : Set Ω → ℝ) (f : Ω → X) (E : Set Ω) :
    IsIndefiniteNull ν f E ↔
      MeasurableSet E ∧ ∀ Z : Set Ω, MeasurableSet Z → dunfordChoquetIntegral ν f (Z ∩ E) = 0 := by
  unfold IsIndefiniteNull; exact Iff.rfl

@[simp, grind =]
theorem isIndefiniteNull_iff {ν : Set Ω → ℝ} {f : Ω → X} {E : Set Ω} :
    IsIndefiniteNull ν f E ↔
      MeasurableSet E ∧ ∀ Z : Set Ω, MeasurableSet Z → dunfordChoquetIntegral ν f (Z ∩ E) = 0 := by
  unfold IsIndefiniteNull; exact Iff.rfl

/-- Formulation of `IsIndefiniteNull` in `ℋ₀ = Convex.posHomSubmodule (StrongDual ℝ X)`. -/
theorem isIndefiniteNull_iff_posHom {ν : Set Ω → ℝ} (hν : SetCapacity.IsCapacity ν)
    {f : Ω → X} {E : Set Ω} :
    IsIndefiniteNull ν f E ↔
      MeasurableSet E ∧ ∀ Z : Set Ω, MeasurableSet Z → indefiniteDunfordChoquet hν f (Z ∩ E) = 0 :=
  and_congr_right fun _ ↦ forall₂_congr fun _ _ ↦
    ⟨fun h ↦ Subtype.ext (by
      simpa only [coe_indefiniteDunfordChoquet, ZeroMemClass.coe_zero] using h),
     fun h ↦ by
       simpa only [coe_indefiniteDunfordChoquet, ZeroMemClass.coe_zero] using
         congrArg Subtype.val h⟩

/-- Measurability extracted from `IsIndefiniteNull`. -/
theorem IsIndefiniteNull.measurableSet {ν : Set Ω → ℝ} {f : Ω → X} {E : Set Ω}
    (hE : IsIndefiniteNull ν f E) : MeasurableSet E :=
  (isIndefiniteNull_iff.mp hE).1

/-- Vanishing on measurable intersections extracted from `IsIndefiniteNull`. -/
theorem IsIndefiniteNull.inter_eq_zero {ν : Set Ω → ℝ} {f : Ω → X} {E : Set Ω}
    (hE : IsIndefiniteNull ν f E) {Z : Set Ω} (hZ : MeasurableSet Z) :
    dunfordChoquetIntegral ν f (Z ∩ E) = 0 :=
  (isIndefiniteNull_iff.mp hE).2 Z hZ

/-- Vanishing of `I_f(E)` extracted from `IsIndefiniteNull`. -/
theorem IsIndefiniteNull.apply_eq_zero {ν : Set Ω → ℝ} {f : Ω → X} {E : Set Ω}
    (hE : IsIndefiniteNull ν f E) : dunfordChoquetIntegral ν f E = 0 := by
  simpa only [Set.univ_inter] using hE.inter_eq_zero MeasurableSet.univ

/-- For any capacity `ν` and function `f`, `∅` is `I_f`-null. -/
theorem isIndefiniteNull_empty {ν : Set Ω → ℝ} (hν : SetCapacity.IsCapacity ν) (f : Ω → X) :
    IsIndefiniteNull ν f ∅ :=
  isIndefiniteNull_iff.mpr
    ⟨MeasurableSet.empty, fun Z _ ↦ by
      simpa only [inter_empty] using dunfordChoquetIntegral_empty hν f⟩

/-- The indefinite Dunford-Choquet capacity `I_f` is *null-additive* (`IsIndefiniteNullAdditive`)
if `dunfordChoquetIntegral ν f (E ∪ Z) = dunfordChoquetIntegral ν f E` for every measurable set `E`
and every `I_f`-null set `Z`. -/
def IsIndefiniteNullAdditive (ν : Set Ω → ℝ) (f : Ω → X) : Prop :=
  ∀ ⦃E Z : Set Ω⦄, MeasurableSet E → IsIndefiniteNull ν f Z →
    dunfordChoquetIntegral ν f (E ∪ Z) = dunfordChoquetIntegral ν f E

theorem isIndefiniteNullAdditive_def (ν : Set Ω → ℝ) (f : Ω → X) :
    IsIndefiniteNullAdditive ν f ↔
      ∀ ⦃E Z : Set Ω⦄, MeasurableSet E → IsIndefiniteNull ν f Z →
        dunfordChoquetIntegral ν f (E ∪ Z) = dunfordChoquetIntegral ν f E := by
  unfold IsIndefiniteNullAdditive; exact Iff.rfl

@[simp, grind =]
theorem isIndefiniteNullAdditive_iff {ν : Set Ω → ℝ} {f : Ω → X} :
    IsIndefiniteNullAdditive ν f ↔
      ∀ ⦃E Z : Set Ω⦄, MeasurableSet E → IsIndefiniteNull ν f Z →
        dunfordChoquetIntegral ν f (E ∪ Z) = dunfordChoquetIntegral ν f E := by
  unfold IsIndefiniteNullAdditive; exact Iff.rfl

/-- Formulation of `IsIndefiniteNullAdditive` in `ℋ₀ = Convex.posHomSubmodule (StrongDual ℝ X)`.
-/
theorem isIndefiniteNullAdditive_iff_posHom {ν : Set Ω → ℝ} (hν : SetCapacity.IsCapacity ν)
    {f : Ω → X} :
    IsIndefiniteNullAdditive ν f ↔
      ∀ ⦃E Z : Set Ω⦄, MeasurableSet E → IsIndefiniteNull ν f Z →
        indefiniteDunfordChoquet hν f (E ∪ Z) = indefiniteDunfordChoquet hν f E :=
  forall₄_congr fun _ _ _ _ ↦
    ⟨fun h ↦ Subtype.ext (by simpa only [coe_indefiniteDunfordChoquet] using h),
     fun h ↦ by simpa only [coe_indefiniteDunfordChoquet] using congrArg Subtype.val h⟩

/-- Apply `IsIndefiniteNullAdditive` to measurable `E` and `I_f`-null `Z`. -/
theorem IsIndefiniteNullAdditive.union_eq {ν : Set Ω → ℝ} {f : Ω → X}
    (h : IsIndefiniteNullAdditive ν f) {E Z : Set Ω} (hE : MeasurableSet E)
    (hZ : IsIndefiniteNull ν f Z) :
    dunfordChoquetIntegral ν f (E ∪ Z) = dunfordChoquetIntegral ν f E :=
  isIndefiniteNullAdditive_iff.mp h hE hZ

end IndefiniteCapacitySpace

/-! ### Proposition 1: Null Sets, Hahn-Banach Separation, and Null-Additivity -/

section PropositionOne

private lemma isDunfordChoquetIntegrable_const_of_countable {Ω X : Type*} [MeasurableSpace Ω]
    [Countable Ω] [MeasurableSingletonClass Ω] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {ν : Set Ω → ℝ} (hν : SetCapacity.IsMonotone ν) (c : X) :
    IsDunfordChoquetIntegrable ν (fun _ : Ω ↦ c) := by
  refine isDunfordChoquetIntegrable_iff.mpr (isWeaklyChoquetIntegrable_iff.mpr fun E _ ↦ ?_)
  refine isWeaklyChoquetIntegrableOn_iff.mpr
    ⟨isWeaklyMeasurable_iff.mpr fun _ ↦ measurable_of_countable _, fun xStar ↦ ?_⟩
  rw [isChoquetIntegrableOn_iff]
  exact isChoquetIntegrable_of_bdd hν (measurable_of_countable _) (M := |xStar c|) fun ω ↦ by
    by_cases hω : ω ∈ E <;> simp [hω]

/-- Counterexample witness for Proposition 1(1): `{true} ⊆ Bool` is `ν`-null for the monotone
supermodular capacity `SetCapacity.unanimityBoolCapacity`. -/
theorem isNull_singleton_true_unanimityBoolCapacity :
    SetCapacity.IsNull SetCapacity.unanimityBoolCapacity {true} := by
  refine SetCapacity.isNull_iff.mpr ⟨trivial, fun Z _ ↦ ?_⟩
  refine SetCapacity.unanimityBoolCapacity_of_ne_univ fun hZ ↦ ?_
  have hf : false ∈ Z ∩ {true} := hZ ▸ mem_univ false
  simp at hf

/-- The constant function `fun _ : Bool ↦ (-1 : ℝ)` is Dunford-Choquet integrable with respect to
`SetCapacity.unanimityBoolCapacity`. -/
theorem isDunfordChoquetIntegrable_const_neg_one_unanimityBoolCapacity :
    IsDunfordChoquetIntegrable SetCapacity.unanimityBoolCapacity (fun _ : Bool ↦ (-1 : ℝ)) :=
  isDunfordChoquetIntegrable_const_of_countable SetCapacity.isMonotone_unanimityBoolCapacity
    (-1 : ℝ)

/-- On `Bool` with `SetCapacity.unanimityBoolCapacity` and `f _ = -1`, `{true}` is `ν`-null yet
not `I_f`-null because `I_f({true}) id = -1 ≠ 0`. -/
theorem not_isIndefiniteNull_singleton_true_unanimityBoolCapacity :
    ¬ IsIndefiniteNull SetCapacity.unanimityBoolCapacity (fun _ : Bool ↦ (-1 : ℝ)) {true} := by
  intro hnull
  have h0 : dunfordChoquetIntegral SetCapacity.unanimityBoolCapacity (fun _ : Bool ↦ (-1 : ℝ))
      {true} (ContinuousLinearMap.id ℝ ℝ) = 0 :=
    congrFun hnull.apply_eq_zero (ContinuousLinearMap.id ℝ ℝ)
  have hneg : dunfordChoquetIntegral SetCapacity.unanimityBoolCapacity (fun _ : Bool ↦ (-1 : ℝ))
      {true} (ContinuousLinearMap.id ℝ ℝ) = -1 := by
    simpa [dunfordChoquetIntegral_apply] using
      choquetIntegral_indicator_neg_one_unanimityBoolCapacity
  linarith

/-- Joint counterexample to unguarded Proposition 1(1): there exist a measurable space (`Bool`), a
finite monotone supermodular continuous capacity `ν`, a Dunford-Choquet integrable function
`f : Bool → ℝ`, and a measurable set `E` that is `ν`-null yet not `I_f`-null. -/
theorem prop1_part1_counterexample :
    ∃ (ν : Set Bool → ℝ) (E : Set Bool) (f : Bool → ℝ),
      SetCapacity.IsMonotone ν ∧ SetCapacity.IsSupermodular ν ∧ SetCapacity.IsContinuous ν ∧
        IsDunfordChoquetIntegrable ν f ∧ SetCapacity.IsNull ν E ∧ ¬ IsIndefiniteNull ν f E :=
  ⟨SetCapacity.unanimityBoolCapacity, {true}, fun _ ↦ -1,
    SetCapacity.isMonotone_unanimityBoolCapacity, SetCapacity.isSupermodular_unanimityBoolCapacity,
    SetCapacity.isContinuous_unanimityBoolCapacity,
    isDunfordChoquetIntegrable_const_neg_one_unanimityBoolCapacity,
    isNull_singleton_true_unanimityBoolCapacity,
    not_isIndefiniteNull_singleton_true_unanimityBoolCapacity⟩

/-- Null-additive repair of Proposition 1(1): if `ν` is a null-additive capacity, `f : Ω → X` is
weakly measurable, and `E` is `ν`-null, then `E` is `I_f`-null. -/
theorem isIndefiniteNull_of_isNull {Ω X : Type*} [MeasurableSpace Ω] [NormedAddCommGroup X]
    [NormedSpace ℝ X] {ν : Set Ω → ℝ} (hν : SetCapacity.IsCapacity ν)
    (hna : SetCapacity.IsNullAdditive ν) {f : Ω → X} (hf : IsWeaklyMeasurable f) {E : Set Ω}
    (hE : SetCapacity.IsNull ν E) :
    IsIndefiniteNull ν f E := by
  refine isIndefiniteNull_iff.mpr ⟨hE.measurableSet, fun Z hZ ↦ ?_⟩
  have hZE : SetCapacity.IsNull ν (Z ∩ E) :=
    SetCapacity.isNull_iff.mpr ⟨hZ.inter hE.measurableSet, fun W hW ↦ by
      simpa only [Set.inter_assoc] using hE.inter_eq_zero (hW.inter hZ)⟩
  ext xStar
  rw [dunfordChoquetIntegral_apply]
  exact choquetIntegral_indicator_of_isNull hν hna hZE (isWeaklyMeasurable_iff.mp hf xStar)

/-- Subadditive repair of Proposition 1(1): every `ν`-null set is `I_f`-null whenever `ν` is a
monotone subadditive capacity and `f` is weakly measurable. -/
theorem isIndefiniteNull_of_isNull_of_isSubadditive {Ω X : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {ν : Set Ω → ℝ} (hν : SetCapacity.IsMonotone ν)
    (hsub : SetCapacity.IsSubadditive ν) {f : Ω → X} (hf : IsWeaklyMeasurable f) {E : Set Ω}
    (hE : SetCapacity.IsNull ν E) :
    IsIndefiniteNull ν f E :=
  isIndefiniteNull_of_isNull hν.isCapacity (hν.isNullAdditive_of_isSubadditive hsub) hf hE

/-- Nonnegative-pairing repair of Proposition 1(1) without null-additivity: for any monotone
capacity `ν`, if `E` is `ν`-null and `0 ≤ x^* (f ω)` for all `ω ∈ E`, then `I_f(Z ∩ E)(x^*) = 0`
for every measurable `Z`. -/
theorem dunfordChoquetIntegral_inter_eq_zero_of_isNull_of_nonneg {Ω X : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {ν : Set Ω → ℝ} (hν : SetCapacity.IsMonotone ν)
    {f : Ω → X} (hf : IsWeaklyMeasurable f) {E : Set Ω} (hE : SetCapacity.IsNull ν E)
    {xStar : StrongDual ℝ X} (hnonneg : ∀ ω ∈ E, 0 ≤ xStar (f ω)) {Z : Set Ω}
    (hZ : MeasurableSet Z) :
    dunfordChoquetIntegral ν f (Z ∩ E) xStar = 0 := by
  have hZE : MeasurableSet (Z ∩ E) := hZ.inter hE.measurableSet
  have hind_meas : Measurable ((Z ∩ E).indicator fun ω ↦ xStar (f ω)) :=
    (isWeaklyMeasurable_iff.mp hf xStar).indicator hZE
  have hind_nonneg : ∀ ω, 0 ≤ (Z ∩ E).indicator (fun ω ↦ xStar (f ω)) ω := fun ω ↦ by
    by_cases hω : ω ∈ Z ∩ E
    · rw [indicator_of_mem hω]; exact hnonneg ω hω.2
    · simp [hω]
  rw [dunfordChoquetIntegral_apply, choquetIntegral_of_nonneg hν hind_meas hind_nonneg]
  refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
  rw [choquetUpperProfile_apply]
  have hle : ν {ω | t < (Z ∩ E).indicator (fun ω ↦ xStar (f ω)) ω} ≤ ν (Z ∩ E) :=
    hν.mono (measurableSet_lt measurable_const hind_meas) hZE fun ω hω ↦ by
      by_contra hnot
      have hval : (Z ∩ E).indicator (fun ω ↦ xStar (f ω)) ω = 0 := indicator_of_notMem hnot _
      have hgt : t < 0 := hval ▸ Set.mem_ofPred_eq.mp hω
      exact (mem_Ioi.mp ht).not_gt hgt
  have hge : 0 ≤ ν {ω | t < (Z ∩ E).indicator (fun ω ↦ xStar (f ω)) ω} :=
    hν.nonneg (measurableSet_lt measurable_const hind_meas)
  rw [hE.inter_eq_zero hZ] at hle
  linarith

/-- **Proposition 1(2)** (`\label{DDC}` / Subsection 2.1): if `ν` is a monotone capacity, `f` is
Dunford-Choquet integrable, `E` is `I_f`-null, and `0 ∉ closure (convexHull ℝ (f '' E))`, then
`E` is `ν`-null. -/
theorem isNull_of_isIndefiniteNull {Ω X : Type*} [MeasurableSpace Ω] [NormedAddCommGroup X]
    [NormedSpace ℝ X] {ν : Set Ω → ℝ} (hν : SetCapacity.IsMonotone ν) {f : Ω → X}
    (hf : IsDunfordChoquetIntegrable ν f) {E : Set Ω} (hE : IsIndefiniteNull ν f E)
    (h0 : (0 : X) ∉ closure (convexHull ℝ (f '' E))) :
    SetCapacity.IsNull ν E := by
  let K : Set X := closure (convexHull ℝ (f '' E))
  have hK_conv : Convex ℝ K := (convex_convexHull ℝ (f '' E)).closure
  have hK_closed : IsClosed K := isClosed_closure
  obtain ⟨xStar, α, hx0, hKα⟩ := geometric_hahn_banach_point_closed hK_conv hK_closed h0
  have hα : 0 < α := by simpa only [map_zero] using hx0
  refine SetCapacity.isNull_iff.mpr ⟨hE.measurableSet, fun Z hZ ↦ ?_⟩
  have hZE : MeasurableSet (Z ∩ E) := hZ.inter hE.measurableSet
  have hg_int : IsChoquetIntegrable ν ((Z ∩ E).indicator fun ω ↦ xStar (f ω)) :=
    isChoquetIntegrableOn_iff.mp
      ((hf.isWeaklyChoquetIntegrableOn hZE).isChoquetIntegrableOn xStar)
  have hmem : ∀ ω ∈ Z ∩ E, α < xStar (f ω) := fun ω hω ↦
    hKα (f ω) (subset_closure (subset_convexHull ℝ (f '' E) ⟨ω, hω.2, rfl⟩))
  have hg_nonneg : ∀ ω, 0 ≤ (Z ∩ E).indicator (fun ω ↦ xStar (f ω)) ω := fun ω ↦ by
    by_cases hω : ω ∈ Z ∩ E
    · rw [indicator_of_mem hω]; exact (hα.trans (hmem ω hω)).le
    · simp [hω]
  have hmul := mul_le_choquetIntegral_of_nonneg hν hg_int hg_nonneg hZE hα.le fun ω hω ↦ by
    rw [indicator_of_mem hω]
    exact (hmem ω hω).le
  have hzero : choquetIntegral ν ((Z ∩ E).indicator fun ω ↦ xStar (f ω)) = 0 := by
    have h0' := congrFun (hE.inter_eq_zero hZ) xStar
    simpa only [dunfordChoquetIntegral_apply, Pi.zero_apply] using h0'
  rw [hzero] at hmul
  have hν_nonneg : 0 ≤ ν (Z ∩ E) := hν.nonneg hZE
  have hprod_eq : α * ν (Z ∩ E) = 0 := le_antisymm hmul (mul_nonneg hα.le hν_nonneg)
  exact (mul_eq_zero.mp hprod_eq).resolve_left hα.ne'

/-- Sharpness remark (line 321): for `f ≡ 0` and any monotone capacity `ν`, `f` is Dunford-Choquet
integrable and every measurable set `E` is `I_f`-null. -/
theorem isIndefiniteNull_zero_fun {Ω X : Type*} [MeasurableSpace Ω] [NormedAddCommGroup X]
    [NormedSpace ℝ X] {ν : Set Ω → ℝ} (hν : SetCapacity.IsMonotone ν) :
    IsDunfordChoquetIntegrable ν (0 : Ω → X) ∧
      ∀ E : Set Ω, MeasurableSet E → IsIndefiniteNull ν (0 : Ω → X) E := by
  refine ⟨isDunfordChoquetIntegrable_iff.mpr (isWeaklyChoquetIntegrable_iff.mpr fun E _ ↦ ?_),
    fun E hE ↦ isIndefiniteNull_iff.mpr ⟨hE, fun Z _ ↦ dunfordChoquetIntegral_zero hν.isCapacity _⟩⟩
  refine isWeaklyChoquetIntegrableOn_iff.mpr
    ⟨isWeaklyMeasurable_iff.mpr fun xStar ↦ by simp only [Pi.zero_apply, map_zero]; exact
      measurable_const, fun xStar ↦ ?_⟩
  have hz : (E.indicator fun ω ↦ xStar ((0 : Ω → X) ω)) = (0 : Ω → ℝ) := by
    ext ω; simp
  rw [isChoquetIntegrableOn_iff, hz]
  exact isChoquetIntegrable_zero hν.isCapacity

/-- Explicit witness for the sharpness remark (line 321): `Set.univ` is `I_0`-null with respect to
`SetCapacity.unanimityBoolCapacity` even though it has capacity `1` and is not `ν`-null. -/
theorem exists_isIndefiniteNull_zero_not_isNull :
    ∃ (ν : Set Bool → ℝ) (E : Set Bool),
      SetCapacity.IsMonotone ν ∧ IsDunfordChoquetIntegrable ν (0 : Bool → ℝ) ∧
        IsIndefiniteNull ν (0 : Bool → ℝ) E ∧ ¬ SetCapacity.IsNull ν E := by
  refine ⟨SetCapacity.unanimityBoolCapacity, Set.univ,
    SetCapacity.isMonotone_unanimityBoolCapacity,
    (isIndefiniteNull_zero_fun SetCapacity.isMonotone_unanimityBoolCapacity).1,
    (isIndefiniteNull_zero_fun SetCapacity.isMonotone_unanimityBoolCapacity).2 Set.univ
      MeasurableSet.univ, fun hnull ↦ ?_⟩
  have h1 := hnull.apply_eq_zero
  rw [SetCapacity.unanimityBoolCapacity_univ] at h1
  norm_num at h1

/-- Proof step in Proposition 1(3) (lines 297–310): when `ν` is null-additive and `f` is weakly
measurable, adjoining a `ν`-null set `Z` to a measurable set `E` leaves `dunfordChoquetIntegral ν f`
unchanged. -/
theorem dunfordChoquetIntegral_union_of_isNull {Ω X : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {ν : Set Ω → ℝ} (hna : SetCapacity.IsNullAdditive ν)
    {f : Ω → X} (hf : IsWeaklyMeasurable f) {E Z : Set Ω} (hE : MeasurableSet E)
    (hZ : SetCapacity.IsNull ν Z) :
    dunfordChoquetIntegral ν f (E ∪ Z) = dunfordChoquetIntegral ν f E := by
  ext xStar
  rw [dunfordChoquetIntegral_apply, dunfordChoquetIntegral_apply]
  exact choquetIntegral_indicator_union_of_isNull hna hE hZ (isWeaklyMeasurable_iff.mp hf xStar)

private lemma isNull_inter_gt_of_isIndefiniteNull {Ω X : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {ν : Set Ω → ℝ} (hν : SetCapacity.IsMonotone ν)
    {f : Ω → X} (hf : IsDunfordChoquetIntegrable ν f) {Z : Set Ω} (hZ : IsIndefiniteNull ν f Z)
    (xStar : StrongDual ℝ X) {t : ℝ} (ht : 0 < t) :
    SetCapacity.IsNull ν (Z ∩ {ω | t < xStar (f ω)}) := by
  have hx_meas : Measurable (fun ω ↦ xStar (f ω)) :=
    isWeaklyMeasurable_iff.mp hf.isWeaklyMeasurable xStar
  have hB_meas : MeasurableSet (Z ∩ {ω | t < xStar (f ω)}) :=
    hZ.measurableSet.inter (measurableSet_lt measurable_const hx_meas)
  refine SetCapacity.isNull_iff.mpr ⟨hB_meas, fun W hW ↦ ?_⟩
  let Y : Set Ω := W ∩ (Z ∩ {ω | t < xStar (f ω)})
  have hY_meas : MeasurableSet Y := hW.inter hB_meas
  have hY_sub : Y ⊆ Z := fun _ hω ↦ hω.2.1
  have hY_int : IsChoquetIntegrable ν (Y.indicator fun ω ↦ xStar (f ω)) :=
    isChoquetIntegrableOn_iff.mp
      ((hf.isWeaklyChoquetIntegrableOn hY_meas).isChoquetIntegrableOn xStar)
  have hY_nonneg : ∀ ω, 0 ≤ Y.indicator (fun ω ↦ xStar (f ω)) ω := fun ω ↦ by
    by_cases hω : ω ∈ Y
    · rw [indicator_of_mem hω]; exact (ht.trans (Set.mem_ofPred_eq.mp hω.2.2)).le
    · simp [hω]
  have hmul := mul_le_choquetIntegral_of_nonneg hν hY_int hY_nonneg hY_meas ht.le fun ω hω ↦ by
    rw [indicator_of_mem hω]
    exact (Set.mem_ofPred_eq.mp hω.2.2).le
  have hYZ : Y ∩ Z = Y := inter_eq_left.mpr hY_sub
  have hzero : choquetIntegral ν (Y.indicator fun ω ↦ xStar (f ω)) = 0 := by
    have h0 := congrFun (hZ.inter_eq_zero hY_meas) xStar
    simpa only [dunfordChoquetIntegral_apply, hYZ, Pi.zero_apply] using h0
  rw [hzero] at hmul
  have hν_nonneg : 0 ≤ ν Y := hν.nonneg hY_meas
  have hprod_eq : t * ν Y = 0 := le_antisymm hmul (mul_nonneg ht.le hν_nonneg)
  exact (mul_eq_zero.mp hprod_eq).resolve_left ht.ne'

private lemma isNull_sdiff_inter_le_of_isIndefiniteNull {Ω X : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {ν : Set Ω → ℝ} (hν : SetCapacity.IsMonotone ν)
    {f : Ω → X} (hf : IsDunfordChoquetIntegrable ν f) {E Z : Set Ω}
    (hE : MeasurableSet E) (hZ : IsIndefiniteNull ν f Z) (xStar : StrongDual ℝ X) {t : ℝ}
    (ht : t < 0) :
    SetCapacity.IsNull ν ((Z \ E) ∩ {ω | xStar (f ω) ≤ t}) := by
  have hx_meas : Measurable (fun ω ↦ xStar (f ω)) :=
    isWeaklyMeasurable_iff.mp hf.isWeaklyMeasurable xStar
  have hC_meas : MeasurableSet ((Z \ E) ∩ {ω | xStar (f ω) ≤ t}) :=
    (hZ.measurableSet.diff hE).inter (measurableSet_le hx_meas measurable_const)
  refine SetCapacity.isNull_iff.mpr ⟨hC_meas, fun W hW ↦ ?_⟩
  let Y : Set Ω := W ∩ ((Z \ E) ∩ {ω | xStar (f ω) ≤ t})
  have hY_meas : MeasurableSet Y := hW.inter hC_meas
  have hY_sub : Y ⊆ Z := fun _ hω ↦ hω.2.1.1
  have hY_int : IsChoquetIntegrable ν (Y.indicator fun ω ↦ (-xStar) (f ω)) :=
    isChoquetIntegrableOn_iff.mp
      ((hf.isWeaklyChoquetIntegrableOn hY_meas).isChoquetIntegrableOn (-xStar))
  have hnt : 0 < -t := neg_pos.mpr ht
  have hY_nonneg : ∀ ω, 0 ≤ Y.indicator (fun ω ↦ (-xStar) (f ω)) ω := fun ω ↦ by
    by_cases hω : ω ∈ Y
    · rw [indicator_of_mem hω]
      change 0 ≤ -(xStar (f ω))
      linarith [Set.mem_ofPred_eq.mp hω.2.2]
    · simp [hω]
  have hmul := mul_le_choquetIntegral_of_nonneg hν hY_int hY_nonneg hY_meas hnt.le fun ω hω ↦ by
    rw [indicator_of_mem hω]
    change -t ≤ -(xStar (f ω))
    linarith [Set.mem_ofPred_eq.mp hω.2.2]
  have hYZ : Y ∩ Z = Y := inter_eq_left.mpr hY_sub
  have hzero : choquetIntegral ν (Y.indicator fun ω ↦ (-xStar) (f ω)) = 0 := by
    have h0 := congrFun (hZ.inter_eq_zero hY_meas) (-xStar)
    simpa only [dunfordChoquetIntegral_apply, hYZ, Pi.zero_apply] using h0
  rw [hzero] at hmul
  have hν_nonneg : 0 ≤ ν Y := hν.nonneg hY_meas
  have hprod_eq : (-t) * ν Y = 0 := le_antisymm hmul (mul_nonneg hnt.le hν_nonneg)
  exact (mul_eq_zero.mp hprod_eq).resolve_left hnt.ne'

/-- **Proposition 1(3)** (line 277): if `ν` is a monotone null-additive capacity and `f : Ω → X`
is Dunford-Choquet integrable, then the indefinite capacity `I_f` is null-additive with respect to
every `I_f`-null set `Z`. -/
theorem isIndefiniteNullAdditive_of_isNullAdditive {Ω X : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {ν : Set Ω → ℝ} (hν : SetCapacity.IsMonotone ν)
    (hna : SetCapacity.IsNullAdditive ν) {f : Ω → X} (hf : IsDunfordChoquetIntegrable ν f) :
    IsIndefiniteNullAdditive ν f := by
  refine isIndefiniteNullAdditive_iff.mpr fun E Z hE hZ ↦ ?_
  ext xStar
  let h : Ω → ℝ := fun ω ↦ xStar (f ω)
  have hh_meas : Measurable h := isWeaklyMeasurable_iff.mp hf.isWeaklyMeasurable xStar
  have hE_meas : Measurable (E.indicator h) := hh_meas.indicator hE
  have hEZ_meas : Measurable ((E ∪ Z).indicator h) := hh_meas.indicator (hE.union hZ.measurableSet)
  rw [dunfordChoquetIntegral_apply, dunfordChoquetIntegral_apply,
    choquetIntegral_eq_add_profiles hν hEZ_meas, choquetIntegral_eq_add_profiles hν hE_meas]
  have hup_eq : ∀ t ∈ Set.Ioi (0 : ℝ),
      choquetUpperProfile ν ((E ∪ Z).indicator h) t =
        choquetUpperProfile ν (E.indicator h) t := by
    intro t ht
    have hB_null : SetCapacity.IsNull ν (Z ∩ {ω | t < h ω}) :=
      isNull_inter_gt_of_isIndefiniteNull hν hf hZ xStar (mem_Ioi.mp ht)
    have hset : {ω | t < (E ∪ Z).indicator h ω} =
        {ω | t < E.indicator h ω} ∪ (Z ∩ {ω | t < h ω}) := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff]
      by_cases hωE : ω ∈ E <;> by_cases hωZ : ω ∈ Z <;>
        simp [hωE, hωZ, (mem_Ioi.mp ht).not_gt]
    rw [choquetUpperProfile_apply, choquetUpperProfile_apply, hset]
    exact hna.union_eq (measurableSet_lt measurable_const hE_meas) hB_null
  have hlow_eq : ∀ t ∈ Set.Iio (0 : ℝ),
      choquetLowerProfile ν ((E ∪ Z).indicator h) t =
        choquetLowerProfile ν (E.indicator h) t := by
    intro t ht
    have hC_null : SetCapacity.IsNull ν ((Z \ E) ∩ {ω | h ω ≤ t}) :=
      isNull_sdiff_inter_le_of_isIndefiniteNull hν hf hE hZ xStar (mem_Iio.mp ht)
    have hset : {ω | t < E.indicator h ω} =
        {ω | t < (E ∪ Z).indicator h ω} ∪ ((Z \ E) ∩ {ω | h ω ≤ t}) := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff]
      by_cases hωE : ω ∈ E <;> by_cases hωZ : ω ∈ Z
      · simp [hωE, hωZ]
      · simp [hωE, hωZ]
      · simpa only [hωE, not_false_eq_true, indicator_of_notMem, hωZ, mem_union, or_true,
          indicator_of_mem, true_and, mem_Iio.mp ht, true_iff] using lt_or_ge t (h ω)
      · simp [hωE, hωZ, mem_Iio.mp ht]
    rw [choquetLowerProfile_apply, choquetLowerProfile_apply, hset,
      hna.union_eq (measurableSet_lt measurable_const hEZ_meas) hC_null]
  congr 1
  · exact setIntegral_congr_fun measurableSet_Ioi hup_eq
  · exact setIntegral_congr_fun measurableSet_Iio hlow_eq

/-- Joint non-additive witness for Proposition 1(2) and Proposition 1(3):
`SetCapacity.cofiniteIndicatorCapacity` on `ℕ` is monotone, null-additive, not additive, and
yields an explicit `I_f`-null-additive indefinite Dunford-Choquet integral on `ℕ`. -/
theorem exists_nonadditive_nullAdditive_witness :
    ∃ (ν : Set ℕ → ℝ) (f : ℕ → ℝ),
      SetCapacity.IsMonotone ν ∧ SetCapacity.IsNullAdditive ν ∧ ¬ SetCapacity.IsAdditive ν ∧
        IsDunfordChoquetIntegrable ν f ∧ IsIndefiniteNullAdditive ν f ∧
          SetCapacity.IsNull ν ({0} : Set ℕ) ∧ IsIndefiniteNull ν f ({0} : Set ℕ) := by
  let ν := SetCapacity.cofiniteIndicatorCapacity
  let f : ℕ → ℝ := fun _ ↦ 1
  have hν := SetCapacity.isMonotone_cofiniteIndicatorCapacity
  have hna := SetCapacity.isNullAdditive_cofiniteIndicatorCapacity
  have hnadd : ¬ SetCapacity.IsAdditive ν := by
    intro hadd
    let A : Set ℕ := {n | n % 3 = 0}
    let B : Set ℕ := {n | n % 3 = 1}
    have hAB : Disjoint A B := Set.disjoint_left.mpr fun n hnA hnB ↦ by
      change n % 3 = 0 at hnA; change n % 3 = 1 at hnB; omega
    have hA_inf : A.Infinite := Set.infinite_iff_exists_gt.mpr fun n ↦
      ⟨3 * (n + 1), by change (3 * (n + 1)) % 3 = 0; omega, by omega⟩
    have hB_inf : B.Infinite := Set.infinite_iff_exists_gt.mpr fun n ↦
      ⟨3 * (n + 1) + 1, by change (3 * (n + 1) + 1) % 3 = 1; omega, by omega⟩
    have hAc_inf : Aᶜ.Infinite := hB_inf.mono fun n hn hA ↦ hAB.notMem_of_mem_right hn hA
    have hBc_inf : Bᶜ.Infinite := hA_inf.mono fun n hn hB ↦ hAB.notMem_of_mem_left hn hB
    have hU_inf : (A ∪ B).Infinite := hA_inf.mono subset_union_left
    have hUc_inf : (A ∪ B)ᶜ.Infinite :=
      Set.infinite_iff_exists_gt.mpr fun n ↦
        ⟨3 * (n + 1) + 2, by
          change 3 * (n + 1) + 2 ∉ A ∪ B
          rintro (h | h) <;> [change _ % 3 = 0 at h; change _ % 3 = 1 at h] <;> omega,
          by omega⟩
    have heq := SetCapacity.isAdditive_iff.mp hadd trivial trivial hAB
    dsimp only [ν] at heq
    rw [SetCapacity.cofiniteIndicatorCapacity_of_infinite_of_compl_infinite hU_inf hUc_inf,
      SetCapacity.cofiniteIndicatorCapacity_of_infinite_of_compl_infinite hA_inf hAc_inf,
      SetCapacity.cofiniteIndicatorCapacity_of_infinite_of_compl_infinite hB_inf hBc_inf] at heq
    norm_num at heq
  have hf : IsDunfordChoquetIntegrable ν f :=
    isDunfordChoquetIntegrable_const_of_countable hν (1 : ℝ)
  have h0_null : SetCapacity.IsNull ν ({0} : Set ℕ) :=
    SetCapacity.isNull_cofiniteIndicatorCapacity_iff.mpr (Set.finite_singleton 0)
  exact ⟨ν, f, hν, hna, hnadd, hf, isIndefiniteNullAdditive_of_isNullAdditive hν hna hf,
    h0_null, isIndefiniteNull_of_isNull hν.isCapacity hna hf.isWeaklyMeasurable h0_null⟩

end PropositionOne

/-! ### Definition 2 and Proposition 2: Weak Subadditivity and Weak Superadditivity -/

section DefinitionTwoAndPropositionTwo

variable {Ω X : Type*} [MeasurableSpace Ω] [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- **Definition 2 (weak subadditivity)**: a map `I : Set Ω → StrongDual ℝ X → ℝ` is *weakly
subadditive* if `I (A ∪ B) x^* ≤ I A x^* + I B x^*` for all disjoint measurable `A, B` and all
`x^* ∈ X^*`. -/
def IsWeaklySubadditive (I : Set Ω → StrongDual ℝ X → ℝ) : Prop :=
  ∀ ⦃A B : Set Ω⦄, MeasurableSet A → MeasurableSet B → Disjoint A B →
    ∀ xStar : StrongDual ℝ X, I (A ∪ B) xStar ≤ I A xStar + I B xStar

theorem isWeaklySubadditive_def (I : Set Ω → StrongDual ℝ X → ℝ) :
    IsWeaklySubadditive I ↔
      ∀ ⦃A B : Set Ω⦄, MeasurableSet A → MeasurableSet B → Disjoint A B →
        ∀ xStar : StrongDual ℝ X, I (A ∪ B) xStar ≤ I A xStar + I B xStar := by
  unfold IsWeaklySubadditive; exact Iff.rfl

@[simp, grind =]
theorem isWeaklySubadditive_iff {I : Set Ω → StrongDual ℝ X → ℝ} :
    IsWeaklySubadditive I ↔
      ∀ ⦃A B : Set Ω⦄, MeasurableSet A → MeasurableSet B → Disjoint A B →
        ∀ xStar : StrongDual ℝ X, I (A ∪ B) xStar ≤ I A xStar + I B xStar := by
  unfold IsWeaklySubadditive; exact Iff.rfl

/-- Apply `IsWeaklySubadditive` on disjoint measurable sets `A, B`. -/
theorem IsWeaklySubadditive.union_le {I : Set Ω → StrongDual ℝ X → ℝ}
    (h : IsWeaklySubadditive I) {A B : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAB : Disjoint A B) (xStar : StrongDual ℝ X) :
    I (A ∪ B) xStar ≤ I A xStar + I B xStar :=
  isWeaklySubadditive_iff.mp h hA hB hAB xStar

/-- **Definition 2 (weak superadditivity)**: a map `I : Set Ω → StrongDual ℝ X → ℝ` is *weakly
superadditive* if `I A x^* + I B x^* ≤ I (A ∪ B) x^*` for all disjoint measurable `A, B` and all
`x^* ∈ X^*`. -/
def IsWeaklySuperadditive (I : Set Ω → StrongDual ℝ X → ℝ) : Prop :=
  ∀ ⦃A B : Set Ω⦄, MeasurableSet A → MeasurableSet B → Disjoint A B →
    ∀ xStar : StrongDual ℝ X, I A xStar + I B xStar ≤ I (A ∪ B) xStar

theorem isWeaklySuperadditive_def (I : Set Ω → StrongDual ℝ X → ℝ) :
    IsWeaklySuperadditive I ↔
      ∀ ⦃A B : Set Ω⦄, MeasurableSet A → MeasurableSet B → Disjoint A B →
        ∀ xStar : StrongDual ℝ X, I A xStar + I B xStar ≤ I (A ∪ B) xStar := by
  unfold IsWeaklySuperadditive; exact Iff.rfl

@[simp, grind =]
theorem isWeaklySuperadditive_iff {I : Set Ω → StrongDual ℝ X → ℝ} :
    IsWeaklySuperadditive I ↔
      ∀ ⦃A B : Set Ω⦄, MeasurableSet A → MeasurableSet B → Disjoint A B →
        ∀ xStar : StrongDual ℝ X, I A xStar + I B xStar ≤ I (A ∪ B) xStar := by
  unfold IsWeaklySuperadditive; exact Iff.rfl

/-- Apply `IsWeaklySuperadditive` on disjoint measurable sets `A, B`. -/
theorem IsWeaklySuperadditive.le_union {I : Set Ω → StrongDual ℝ X → ℝ}
    (h : IsWeaklySuperadditive I) {A B : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAB : Disjoint A B) (xStar : StrongDual ℝ X) :
    I A xStar + I B xStar ≤ I (A ∪ B) xStar :=
  isWeaklySuperadditive_iff.mp h hA hB hAB xStar

/-- Setwise subadditivity inequality for the Dunford-Choquet integral on a disjoint pair `(A, B)`
when `ν` is monotone and submodular. -/
theorem dunfordChoquetIntegral_union_le_of_isSubmodular {ν : Set Ω → ℝ}
    (hν : SetCapacity.IsMonotone ν) (hsm : SetCapacity.IsSubmodular ν) {f : Ω → X}
    {A B : Set Ω} (hAB : Disjoint A B) (hfA : IsWeaklyChoquetIntegrableOn ν f A)
    (hfB : IsWeaklyChoquetIntegrableOn ν f B) (hfU : IsWeaklyChoquetIntegrableOn ν f (A ∪ B))
    (xStar : StrongDual ℝ X) :
    dunfordChoquetIntegral ν f (A ∪ B) xStar ≤
      dunfordChoquetIntegral ν f A xStar + dunfordChoquetIntegral ν f B xStar := by
  have hind : (A ∪ B).indicator (fun ω ↦ xStar (f ω)) =
      (A.indicator fun ω ↦ xStar (f ω)) + B.indicator fun ω ↦ xStar (f ω) :=
    Set.indicator_union_of_disjoint hAB _
  have hg : IsChoquetIntegrable ν (A.indicator fun ω ↦ xStar (f ω)) :=
    isChoquetIntegrableOn_iff.mp (hfA.isChoquetIntegrableOn xStar)
  have hh : IsChoquetIntegrable ν (B.indicator fun ω ↦ xStar (f ω)) :=
    isChoquetIntegrableOn_iff.mp (hfB.isChoquetIntegrableOn xStar)
  have hgh : IsChoquetIntegrable ν
      ((A.indicator fun ω ↦ xStar (f ω)) + B.indicator fun ω ↦ xStar (f ω)) := by
    rw [← hind]
    exact isChoquetIntegrableOn_iff.mp (hfU.isChoquetIntegrableOn xStar)
  rw [dunfordChoquetIntegral_apply, dunfordChoquetIntegral_apply, dunfordChoquetIntegral_apply,
    hind]
  exact choquetIntegral_add_le_of_isSubmodular hν hsm hg hh hgh

/-- **Proposition 2(1)**: if `ν` is monotone and submodular and `f` is
Dunford-Choquet integrable, then `I_f` is weakly subadditive. -/
theorem isWeaklySubadditive_dunfordChoquetIntegral {ν : Set Ω → ℝ} (hν : SetCapacity.IsMonotone ν)
    (hsm : SetCapacity.IsSubmodular ν) {f : Ω → X} (hf : IsDunfordChoquetIntegrable ν f) :
    IsWeaklySubadditive (dunfordChoquetIntegral ν f) :=
  isWeaklySubadditive_iff.mpr fun _ _ hA hB hAB xStar ↦
    dunfordChoquetIntegral_union_le_of_isSubmodular hν hsm hAB
      (hf.isWeaklyChoquetIntegrableOn hA) (hf.isWeaklyChoquetIntegrableOn hB)
      (hf.isWeaklyChoquetIntegrableOn (hA.union hB)) xStar

/-- Setwise superadditivity inequality for the Dunford-Choquet integral on a disjoint pair `(A, B)`
when `ν` is monotone and supermodular. -/
theorem le_dunfordChoquetIntegral_union_of_isSupermodular {ν : Set Ω → ℝ}
    (hν : SetCapacity.IsMonotone ν) (hsup : SetCapacity.IsSupermodular ν) {f : Ω → X}
    {A B : Set Ω} (hAB : Disjoint A B) (hfA : IsWeaklyChoquetIntegrableOn ν f A)
    (hfB : IsWeaklyChoquetIntegrableOn ν f B) (hfU : IsWeaklyChoquetIntegrableOn ν f (A ∪ B))
    (xStar : StrongDual ℝ X) :
    dunfordChoquetIntegral ν f A xStar + dunfordChoquetIntegral ν f B xStar ≤
      dunfordChoquetIntegral ν f (A ∪ B) xStar := by
  have hind : (A ∪ B).indicator (fun ω ↦ xStar (f ω)) =
      (A.indicator fun ω ↦ xStar (f ω)) + B.indicator fun ω ↦ xStar (f ω) :=
    Set.indicator_union_of_disjoint hAB _
  have hg : IsChoquetIntegrable ν (A.indicator fun ω ↦ xStar (f ω)) :=
    isChoquetIntegrableOn_iff.mp (hfA.isChoquetIntegrableOn xStar)
  have hh : IsChoquetIntegrable ν (B.indicator fun ω ↦ xStar (f ω)) :=
    isChoquetIntegrableOn_iff.mp (hfB.isChoquetIntegrableOn xStar)
  have hgh : IsChoquetIntegrable ν
      ((A.indicator fun ω ↦ xStar (f ω)) + B.indicator fun ω ↦ xStar (f ω)) := by
    rw [← hind]
    exact isChoquetIntegrableOn_iff.mp (hfU.isChoquetIntegrableOn xStar)
  rw [dunfordChoquetIntegral_apply, dunfordChoquetIntegral_apply, dunfordChoquetIntegral_apply,
    hind]
  exact le_choquetIntegral_add_of_isSupermodular hν hsup hg hh hgh

/-- **Proposition 2(2)**: if `ν` is monotone and supermodular and `f` is
Dunford-Choquet integrable, then `I_f` is weakly superadditive. -/
theorem isWeaklySuperadditive_dunfordChoquetIntegral {ν : Set Ω → ℝ} (hν : SetCapacity.IsMonotone ν)
    (hsup : SetCapacity.IsSupermodular ν) {f : Ω → X} (hf : IsDunfordChoquetIntegrable ν f) :
    IsWeaklySuperadditive (dunfordChoquetIntegral ν f) :=
  isWeaklySuperadditive_iff.mpr fun _ _ hA hB hAB xStar ↦
    le_dunfordChoquetIntegral_union_of_isSupermodular hν hsup hAB
      (hf.isWeaklyChoquetIntegrableOn hA) (hf.isWeaklyChoquetIntegrableOn hB)
      (hf.isWeaklyChoquetIntegrableOn (hA.union hB)) xStar

/-- Joint non-additive witness for Proposition 2(1): the geometric sup-weight capacity on `ℕ` is
monotone, submodular, and non-additive, giving a weakly subadditive Dunford-Choquet integral that is
strictly subadditive on `{0} ∪ {1}`. -/
theorem exists_nonadditive_isWeaklySubadditive :
    ∃ (ν : Set ℕ → ℝ) (f : ℕ → ℝ),
      SetCapacity.IsMonotone ν ∧ SetCapacity.IsSubmodular ν ∧ ¬ SetCapacity.IsAdditive ν ∧
        IsDunfordChoquetIntegrable ν f ∧ IsWeaklySubadditive (dunfordChoquetIntegral ν f) ∧
          dunfordChoquetIntegral ν f ({0} ∪ {1}) (ContinuousLinearMap.id ℝ ℝ) <
            dunfordChoquetIntegral ν f {0} (ContinuousLinearMap.id ℝ ℝ) +
              dunfordChoquetIntegral ν f {1} (ContinuousLinearMap.id ℝ ℝ) := by
  let ν := SetCapacity.supWeightCapacity (fun k : ℕ ↦ ((2 : ℝ)⁻¹) ^ k)
  let f : ℕ → ℝ := fun _ ↦ 1
  have hν := SetCapacity.isMonotone_supWeightCapacity_half_pow
  have hsm := SetCapacity.isSubmodular_supWeightCapacity_half_pow
  have hf : IsDunfordChoquetIntegrable ν f :=
    isDunfordChoquetIntegrable_const_of_countable hν (1 : ℝ)
  have hlt : dunfordChoquetIntegral ν f ({0} ∪ {1}) (ContinuousLinearMap.id ℝ ℝ) <
      dunfordChoquetIntegral ν f {0} (ContinuousLinearMap.id ℝ ℝ) +
        dunfordChoquetIntegral ν f {1} (ContinuousLinearMap.id ℝ ℝ) := by
    have h1 : ∀ S : Set ℕ, (S.indicator fun ω ↦ (ContinuousLinearMap.id ℝ ℝ) (f ω)) =
        S.indicator fun _ ↦ (1 : ℝ) := fun S ↦ by ext ω; by_cases hω : ω ∈ S <;> simp [hω, f]
    rw [dunfordChoquetIntegral_apply, dunfordChoquetIntegral_apply, dunfordChoquetIntegral_apply,
      h1, h1, h1]
    dsimp only [ν]
    rw [choquetIntegral_indicator_const_of_nonneg hν (by norm_num : (0 : ℝ) ≤ 1),
      choquetIntegral_indicator_const_of_nonneg hν (by norm_num : (0 : ℝ) ≤ 1),
      choquetIntegral_indicator_const_of_nonneg hν (by norm_num : (0 : ℝ) ≤ 1)]
    have hbdd : BddAbove (Set.range fun k : ℕ ↦ ((2 : ℝ)⁻¹) ^ k) :=
      ⟨1, by rintro _ ⟨k, rfl⟩; exact pow_le_one₀ (by norm_num) (by norm_num)⟩
    have hu : SetCapacity.supWeightCapacity (fun k : ℕ ↦ ((2 : ℝ)⁻¹) ^ k) ({0} ∪ {1}) =
        max (SetCapacity.supWeightCapacity (fun k : ℕ ↦ ((2 : ℝ)⁻¹) ^ k) {0})
          (SetCapacity.supWeightCapacity (fun k : ℕ ↦ ((2 : ℝ)⁻¹) ^ k) {1}) :=
      SetCapacity.supWeightCapacity_union (fun _ ↦ by positivity) hbdd {0} {1}
    rw [hu, SetCapacity.supWeightCapacity_singleton, SetCapacity.supWeightCapacity_singleton]
    norm_num
  exact ⟨ν, f, hν, hsm, SetCapacity.not_isAdditive_supWeightCapacity_half_pow, hf,
    isWeaklySubadditive_dunfordChoquetIntegral hν hsm hf, hlt⟩

/-- Joint non-additive witness for Proposition 2(2): `remarkThreeCap` on `Bool` is monotone,
supermodular, and non-additive, giving a weakly superadditive Dunford-Choquet integral that is
strictly superadditive on `{true} ∪ {false}` at `-id`. -/
theorem exists_nonadditive_isWeaklySuperadditive :
    ∃ (ν : Set Bool → ℝ) (f : Bool → ℝ),
      SetCapacity.IsMonotone ν ∧ SetCapacity.IsSupermodular ν ∧ ¬ SetCapacity.IsAdditive ν ∧
        IsDunfordChoquetIntegrable ν f ∧ IsWeaklySuperadditive (dunfordChoquetIntegral ν f) ∧
          dunfordChoquetIntegral ν f {true} (-ContinuousLinearMap.id ℝ ℝ) +
            dunfordChoquetIntegral ν f {false} (-ContinuousLinearMap.id ℝ ℝ) <
            dunfordChoquetIntegral ν f ({true} ∪ {false}) (-ContinuousLinearMap.id ℝ ℝ) := by
  let f : Bool → ℝ := fun _ ↦ 1
  have hν := isMonotone_remarkThreeCap
  have hsup := isSupermodular_remarkThreeCap
  have hnadd : ¬ SetCapacity.IsAdditive remarkThreeCap := by
    intro hadd
    have heq := SetCapacity.isAdditive_iff.mp hadd (A := {true}) (B := {false})
      trivial trivial (by simp)
    have hunion : ({true} : Set Bool) ∪ {false} = Set.univ := by ext b; cases b <;> simp
    rw [hunion, remarkThreeCap_univ, remarkThreeCap_singleton_true,
      remarkThreeCap_singleton_false] at heq
    norm_num at heq
  have hf : IsDunfordChoquetIntegrable remarkThreeCap f :=
    isDunfordChoquetIntegrable_const_of_countable hν (1 : ℝ)
  have hlt : dunfordChoquetIntegral remarkThreeCap f {true} (-ContinuousLinearMap.id ℝ ℝ) +
      dunfordChoquetIntegral remarkThreeCap f {false} (-ContinuousLinearMap.id ℝ ℝ) <
      dunfordChoquetIntegral remarkThreeCap f ({true} ∪ {false}) (-ContinuousLinearMap.id ℝ ℝ) := by
    have htrue : ({true} : Set Bool).indicator (fun ω ↦ (-ContinuousLinearMap.id ℝ ℝ) (f ω)) =
        ({true} : Set Bool).indicator fun _ ↦ (-1 : ℝ) := by
      ext b; by_cases hb : b ∈ ({true} : Set Bool) <;> simp [hb, f]
    have hfalse : ({false} : Set Bool).indicator (fun ω ↦ (-ContinuousLinearMap.id ℝ ℝ) (f ω)) =
        ({false} : Set Bool).indicator fun _ ↦ (-1 : ℝ) := by
      ext b; by_cases hb : b ∈ ({false} : Set Bool) <;> simp [hb, f]
    have hunion : ({true} : Set Bool) ∪ {false} = Set.univ := by ext b; cases b <;> simp
    have huniv : (Set.univ : Set Bool).indicator (fun ω ↦ (-ContinuousLinearMap.id ℝ ℝ) (f ω)) =
        fun _ ↦ (-1 : ℝ) := by ext b; simp [f]
    have hc_true : ({true} : Set Bool)ᶜ = {false} := by ext b; cases b <;> simp
    have hc_false : ({false} : Set Bool)ᶜ = {true} := by ext b; cases b <;> simp
    rw [dunfordChoquetIntegral_apply, dunfordChoquetIntegral_apply, dunfordChoquetIntegral_apply]
    have hval_true : choquetIntegral remarkThreeCap
        (({true} : Set Bool).indicator fun ω ↦ (-ContinuousLinearMap.id ℝ ℝ) (f ω)) = -2 := by
      rw [htrue, choquetIntegral_indicator_const_of_nonpos hν (by norm_num),
        SetCapacity.conjugate_apply, remarkThreeCap_univ, hc_true, remarkThreeCap_singleton_false]
      norm_num
    have hval_false : choquetIntegral remarkThreeCap
        (({false} : Set Bool).indicator fun ω ↦ (-ContinuousLinearMap.id ℝ ℝ) (f ω)) = -1 := by
      rw [hfalse, choquetIntegral_indicator_const_of_nonpos hν (by norm_num),
        SetCapacity.conjugate_apply, remarkThreeCap_univ, hc_false, remarkThreeCap_singleton_true]
      norm_num
    have hval_union : choquetIntegral remarkThreeCap
        ((({true} : Set Bool) ∪ {false}).indicator fun ω ↦
          (-ContinuousLinearMap.id ℝ ℝ) (f ω)) = -2 := by
      rw [hunion, huniv, hν.choquetIntegral_const, remarkThreeCap_univ]
      norm_num
    rw [hval_true, hval_false, hval_union]
    norm_num
  exact ⟨remarkThreeCap, f, hν, hsup, hnadd, hf,
    isWeaklySuperadditive_dunfordChoquetIntegral hν hsup hf, hlt⟩

end DefinitionTwoAndPropositionTwo

end Papers.arxiv_2606_15170
