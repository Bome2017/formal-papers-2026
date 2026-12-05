module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marie-Pierre Béal, Vincent Jugé, Eugene
   Gilburg, Jean Mairesse, Dominique Perrin, "Sofic measures", arXiv:2604.11212 (v2),
   https://arxiv.org/abs/2604.11212v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.SymbolicDynamics.TopologicalMarkov
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Constructions.Projective
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Real
public import TauCeti.MeasureTheory.Measure.ProjectiveLimit.Countable

/-!
# Shift-Invariant Probability Measures, Word Measures, and Kolmogorov Reconstruction

This module formalizes the first half of Section 2 (*Preliminaries*, lines 206–268) of
Marie-Pierre Béal, Vincent Jugé, Eugene Gilburg, Jean Mairesse, and Dominique Perrin, *Sofic
measures* (`arXiv:2604.11212v2`):
- Two-sided cylinder sets `[w]_{A^ℤ}` and `[w]_X`, subshift languages `ℒ(X)`, and shift-invariant
  Borel probability measures (`IsShiftInvariantMeasure`, `IsShiftInvariantFullMeasure`).
- Word measures `μ̂(w) = μ([w]_X)` (`wordMeasure`) and consistency equations (2.1)–(2.3)
  (`wordMeasure_nil`, `wordMeasure_eq_sum_append`, `wordMeasure_eq_sum_prepend`).
- Pushforward measures under shift-equivariant continuous maps (`isShiftInvariantMeasure_map`,
  `wordMeasure_map_oneBlock`).
- Kolmogorov extension reconstruction of shift-invariant measures on `A^ℤ` and on subshifts `X`
  from consistent word functions (`exists_unique_shiftInvariantMeasure_full`,
  `exists_shiftInvariantMeasure_subshift`, `exists_unique_shiftInvariantMeasure_subshift`).

## Source correspondence
* `soficMeasures.tex`, Section 2 (`Preliminaries`, lines 206–268):
  - Language `ℒ(X)` and cylinder `[w]_X` (lines 217–220, 247): `fullCylinder`, `subshiftCylinder`,
    `subshiftLang`.
  - Equations (2.1)–(2.3) (`\label{eqepsilon}`, lines 253–263):
    `wordMeasure`, `wordMeasure_nil`, `wordMeasure_eq_sum_append`, `wordMeasure_eq_sum_prepend`.
  - Image of an invariant measure (lines 244–245): `isShiftInvariantMeasure_map`,
    `wordMeasure_map_oneBlock`.
  - Kolmogorov reconstruction from `(2.1)`–`(2.3)` (lines 264–267): `WordMeasureConditions`,
    `exists_unique_shiftInvariantMeasure_full`, `exists_shiftInvariantMeasure_subshift`,
    `exists_unique_shiftInvariantMeasure_subshift`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set SymbolicDynamics.FullShift

namespace Papers.arxiv_2604_11212

/-! ### 1. Two-Sided Cylinders and Subshift Languages -/

section Cylinders

variable {A : Type*}

/-- The two-sided cylinder `[w]_{A^ℤ} = {x ∈ A^ℤ | x_{[0, |w|)} = w}` in the full shift. -/
def fullCylinder (w : List A) : Set (ℤ → A) :=
  {x | ∀ (i : ℕ) (hi : i < w.length), x (i : ℤ) = w[i]}

/-- The two-sided cylinder `[w]_X = {x ∈ X | x_{[0, |w|)} = w}` inside a subshift `X`. -/
def subshiftCylinder [TopologicalSpace A] (X : Subshift A ℤ) (w : List A) : Set X :=
  Subtype.val ⁻¹' fullCylinder w

/-- The finite-word language `ℒ(X)` of words appearing in configurations of `X`. -/
def subshiftLang [TopologicalSpace A] (X : Subshift A ℤ) : Set (List A) :=
  {w | (subshiftCylinder X w).Nonempty}

theorem fullCylinder_def (w : List A) :
    fullCylinder w = {x | ∀ (i : ℕ) (hi : i < w.length), x (i : ℤ) = w[i]} := rfl

theorem subshiftCylinder_def [TopologicalSpace A] (X : Subshift A ℤ) (w : List A) :
    subshiftCylinder X w = Subtype.val ⁻¹' fullCylinder w := rfl

@[simp]
theorem mem_subshiftLang_iff [TopologicalSpace A] {X : Subshift A ℤ} {w : List A} :
    w ∈ subshiftLang X ↔ (subshiftCylinder X w).Nonempty := Iff.rfl

@[simp]
theorem mem_fullCylinder_iff {w : List A} {x : ℤ → A} :
    x ∈ fullCylinder w ↔ ∀ (i : ℕ) (hi : i < w.length), x (i : ℤ) = w[i] :=
  Iff.rfl

@[simp]
theorem mem_subshiftCylinder_iff [TopologicalSpace A] {X : Subshift A ℤ} {w : List A} {x : X} :
    x ∈ subshiftCylinder X w ↔ x.1 ∈ fullCylinder w :=
  Iff.rfl

@[simp]
theorem fullCylinder_nil : fullCylinder ([] : List A) = Set.univ := by
  ext x
  simp [fullCylinder]

@[simp]
theorem subshiftCylinder_nil [TopologicalSpace A] (X : Subshift A ℤ) :
    subshiftCylinder X ([] : List A) = Set.univ := by
  ext x
  simp [subshiftCylinder]

theorem fullCylinder_append_singleton (w : List A) (a : A) :
    fullCylinder (w ++ [a]) = fullCylinder w ∩ {x : ℤ → A | x (w.length : ℤ) = a} := by
  ext x
  simp only [fullCylinder, Set.mem_ofPred_eq, Set.mem_inter_iff, List.length_append,
    List.length_singleton]
  constructor
  · intro h
    refine ⟨fun i hi ↦ ?_, ?_⟩
    · simpa [List.getElem_append_left hi] using h i (by omega)
    · simpa using h w.length (by omega)
  · rintro ⟨hw, ha⟩ i hi
    by_cases hilt : i < w.length
    · simpa [List.getElem_append_left hilt] using hw i hilt
    · obtain rfl : i = w.length := by omega
      simpa using ha

theorem subshiftCylinder_append_singleton [TopologicalSpace A] (X : Subshift A ℤ)
    (w : List A) (a : A) :
    subshiftCylinder X (w ++ [a]) =
      subshiftCylinder X w ∩ {x : X | x.1 (w.length : ℤ) = a} := by
  ext x
  simp [subshiftCylinder, fullCylinder_append_singleton]

theorem fullCylinder_cons (a : A) (w : List A) :
    fullCylinder (a :: w) = {x : ℤ → A | x 0 = a} ∩ (shift (1 : ℤ)) ⁻¹' fullCylinder w := by
  ext x
  simp only [fullCylinder, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage,
    List.length_cons, shift_apply]
  constructor
  · intro h
    refine ⟨by simpa using h 0 (by omega), fun i hi ↦ ?_⟩
    have h' := h (i + 1) (by omega)
    simp only [Nat.cast_add, Nat.cast_one] at h'
    simpa [add_comm] using h'
  · rintro ⟨ha, hw⟩ i hi
    cases i with
    | zero => simpa using ha
    | succ i =>
      have h' := hw i (by omega)
      simp only [Nat.cast_add, Nat.cast_one, add_comm] at h' ⊢
      simpa using h'

theorem subshiftCylinder_cons [TopologicalSpace A] (X : Subshift A ℤ) (a : A) (w : List A) :
    subshiftCylinder X (a :: w) =
      {x : X | x.1 0 = a} ∩ (X.restrictShift 1) ⁻¹' subshiftCylinder X w := by
  ext x
  simp [subshiftCylinder, fullCylinder_cons]

theorem fullCylinder_pairwise_disjoint_append (w : List A) :
    Pairwise (fun a b : A ↦ Disjoint (fullCylinder (w ++ [a])) (fullCylinder (w ++ [b]))) := by
  intro a b hab
  rw [Set.disjoint_left]
  intro x hxa hxb
  rw [fullCylinder_append_singleton] at hxa hxb
  exact hab (hxa.2.symm.trans hxb.2)

theorem fullCylinder_iUnion_append (w : List A) :
    (⋃ a : A, fullCylinder (w ++ [a])) = fullCylinder w := by
  ext x
  simp only [Set.mem_iUnion, fullCylinder_append_singleton, Set.mem_inter_iff, Set.mem_ofPred_eq]
  exact ⟨fun ⟨a, hw, _⟩ ↦ hw, fun hw ↦ ⟨x (w.length : ℤ), hw, rfl⟩⟩

theorem fullCylinder_pairwise_disjoint_cons (w : List A) :
    Pairwise (fun a b : A ↦ Disjoint (fullCylinder (a :: w)) (fullCylinder (b :: w))) := by
  intro a b hab
  rw [Set.disjoint_left]
  intro x hxa hxb
  rw [fullCylinder_cons] at hxa hxb
  exact hab (hxa.1.symm.trans hxb.1)

theorem fullCylinder_iUnion_cons (w : List A) :
    (⋃ a : A, fullCylinder (a :: w)) = (shift (1 : ℤ)) ⁻¹' fullCylinder w := by
  ext x
  simp only [Set.mem_iUnion, fullCylinder_cons, Set.mem_inter_iff, Set.mem_ofPred_eq,
    Set.mem_preimage]
  exact ⟨fun ⟨a, _, hw⟩ ↦ hw, fun hw ↦ ⟨x 0, rfl, hw⟩⟩

theorem isClosed_fullCylinder [TopologicalSpace A] [DiscreteTopology A] (w : List A) :
    IsClosed (fullCylinder w) := by
  have heq : fullCylinder w = ⋂ i : Fin w.length, {x : ℤ → A | x (i.1 : ℤ) = w[i.1]} := by
    ext x
    simp only [fullCylinder, Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · intro h i
      exact h i.1 i.2
    · intro h i hi
      exact h ⟨i, hi⟩
  rw [heq]
  exact isClosed_iInter fun i ↦ isClosed_eq (continuous_apply (i.1 : ℤ)) continuous_const

theorem isOpen_fullCylinder [TopologicalSpace A] [DiscreteTopology A] (w : List A) :
    IsOpen (fullCylinder w) := by
  have heq : fullCylinder w =
      ⋂ i : Fin w.length, (fun x : ℤ → A ↦ x (i.1 : ℤ)) ⁻¹' {w[i.1]} := by
    ext x
    simp only [fullCylinder, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage,
      Set.mem_singleton_iff]
    constructor
    · intro h i
      exact h i.1 i.2
    · intro h i hi
      exact h ⟨i, hi⟩
  rw [heq]
  exact isOpen_iInter_of_finite fun i ↦
    (isOpen_discrete {w[i.1]}).preimage (continuous_apply (i.1 : ℤ))

theorem measurableSet_fullCylinder [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [SecondCountableTopology A] (w : List A) :
    MeasurableSet (fullCylinder w) :=
  (isClosed_fullCylinder w).measurableSet

theorem measurableSet_subshiftCylinder [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [SecondCountableTopology A]
    (X : Subshift A ℤ) (w : List A) : MeasurableSet (subshiftCylinder X w) :=
  (measurableSet_fullCylinder w).preimage measurable_subtype_coe

end Cylinders

/-! ### 2. Shift-Invariant Probability Measures and Word Measures (Eqs. 2.1–2.3) -/

section ShiftInvariantMeasure

variable {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
  [MeasurableSpace A] [BorelSpace A] [SecondCountableTopology A] [Fintype A]

omit [DiscreteTopology A] [BorelSpace A] [SecondCountableTopology A] [Fintype A] in
/-- A probability measure `μ` on a two-sided shift space `X : Subshift A ℤ` is
**shift-invariant** if `μ(S⁻¹ U) = μ(U)` for every measurable set `U ⊆ X`. -/
structure IsShiftInvariantMeasure (X : Subshift A ℤ) (μ : Measure X) : Prop where
  isProbability : IsProbabilityMeasure μ
  shift_invariant : ∀ U : Set X, MeasurableSet U → μ (X.restrictShift 1 ⁻¹' U) = μ U

omit [DiscreteTopology A] [BorelSpace A] [SecondCountableTopology A] [Fintype A] in
/-- A probability measure `μ` on the full shift `A^ℤ` is **shift-invariant** if
`μ(S⁻¹ U) = μ(U)` for every measurable set `U ⊆ A^ℤ`. -/
structure IsShiftInvariantFullMeasure (μ : Measure (ℤ → A)) : Prop where
  isProbability : IsProbabilityMeasure μ
  shift_invariant : ∀ U : Set (ℤ → A), MeasurableSet U → μ (shift (1 : ℤ) ⁻¹' U) = μ U

omit [DiscreteTopology A] [Fintype A] in
theorem IsShiftInvariantMeasure.shift_invariant_nat {X : Subshift A ℤ} {μ : Measure X}
    (hμ : IsShiftInvariantMeasure X μ) (n : ℕ) (U : Set X) (hU : MeasurableSet U) :
    μ (X.restrictShift (n : ℤ) ⁻¹' U) = μ U := by
  induction n generalizing U with
  | zero =>
    have hid : X.restrictShift ((0 : ℕ) : ℤ) = id := by
      ext x i
      simp
    rw [hid]
    rfl
  | succ n ih =>
    have hcomp : X.restrictShift ((n + 1 : ℕ) : ℤ) =
        X.restrictShift (n : ℤ) ∘ X.restrictShift (1 : ℤ) := by
      ext x i
      simp only [Subshift.coe_restrictShift, Function.comp_apply, shift_apply]
      exact congrArg x.1 (by push_cast; ring)
    rw [hcomp, Set.preimage_comp,
      hμ.shift_invariant _ ((X.continuous_restrictShift (n : ℤ)).measurable hU)]
    exact ih U hU

omit [DiscreteTopology A] [Fintype A] in
theorem IsShiftInvariantMeasure.shift_invariant_int {X : Subshift A ℤ} {μ : Measure X}
    (hμ : IsShiftInvariantMeasure X μ) (k : ℤ) (U : Set X) (hU : MeasurableSet U) :
    μ (X.restrictShift k ⁻¹' U) = μ U := by
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · exact hμ.shift_invariant_nat n U hU
  · have hcomp : X.restrictShift (n : ℤ) ⁻¹' (X.restrictShift (-(n : ℤ)) ⁻¹' U) = U := by
      ext x
      simp only [Set.mem_preimage]
      have hback : X.restrictShift (-(n : ℤ)) (X.restrictShift (n : ℤ) x) = x := by
        ext i
        simp only [Subshift.coe_restrictShift, shift_apply, add_neg_cancel_left]
      rw [hback]
    rw [← hμ.shift_invariant_nat n _ ((X.continuous_restrictShift (-(n : ℤ))).measurable hU),
      hcomp]

omit [DiscreteTopology A] [Fintype A] in
theorem IsShiftInvariantFullMeasure.shift_invariant_nat {μ : Measure (ℤ → A)}
    (hμ : IsShiftInvariantFullMeasure μ) (n : ℕ) (U : Set (ℤ → A)) (hU : MeasurableSet U) :
    μ (shift (n : ℤ) ⁻¹' U) = μ U := by
  induction n generalizing U with
  | zero =>
    have hid : shift ((0 : ℕ) : ℤ) = (id : (ℤ → A) → (ℤ → A)) := by
      ext x i
      simp
    rw [hid]
    rfl
  | succ n ih =>
    have hcomp : shift ((n + 1 : ℕ) : ℤ) =
        (shift (n : ℤ) : (ℤ → A) → (ℤ → A)) ∘ shift (1 : ℤ) := by
      ext x i
      simp only [Function.comp_apply, shift_apply]
      exact congrArg x (by push_cast; ring)
    rw [hcomp, Set.preimage_comp,
      hμ.shift_invariant _ ((continuous_shift (n : ℤ)).measurable hU)]
    exact ih U hU

omit [DiscreteTopology A] [Fintype A] in
theorem IsShiftInvariantFullMeasure.shift_invariant_int {μ : Measure (ℤ → A)}
    (hμ : IsShiftInvariantFullMeasure μ) (k : ℤ) (U : Set (ℤ → A)) (hU : MeasurableSet U) :
    μ (shift k ⁻¹' U) = μ U := by
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · exact hμ.shift_invariant_nat n U hU
  · have hcomp : shift (n : ℤ) ⁻¹' (shift (-(n : ℤ)) ⁻¹' U) = U := by
      ext x
      simp only [Set.mem_preimage]
      have hback : shift (-(n : ℤ)) (shift (n : ℤ) x) = x := by
        ext i
        simp only [shift_apply, add_neg_cancel_left]
      rw [hback]
    rw [← hμ.shift_invariant_nat n _ ((continuous_shift (-(n : ℤ))).measurable hU),
      hcomp]

omit [DiscreteTopology A] [BorelSpace A] [SecondCountableTopology A] [Fintype A] in
/-- The word measure `μ̂(w) = μ([w]_X)` associated to a measure `μ` on a subshift `X`. -/
def wordMeasure {X : Subshift A ℤ} (μ : Measure X) (w : List A) : ℝ :=
  μ.real (subshiftCylinder X w)

omit [DiscreteTopology A] [BorelSpace A] [SecondCountableTopology A] [Fintype A] in
theorem wordMeasure_def {X : Subshift A ℤ} (μ : Measure X) (w : List A) :
    wordMeasure μ w = μ.real (subshiftCylinder X w) := rfl

omit [DiscreteTopology A] [BorelSpace A] [SecondCountableTopology A] [Fintype A] in
theorem wordMeasure_nonneg {X : Subshift A ℤ} (μ : Measure X) (w : List A) :
    0 ≤ wordMeasure μ w :=
  measureReal_nonneg

omit [DiscreteTopology A] [BorelSpace A] [SecondCountableTopology A] [Fintype A] in
theorem wordMeasure_eq_zero_of_not_mem_subshiftLang {X : Subshift A ℤ} (μ : Measure X)
    {w : List A} (hw : w ∉ subshiftLang X) : wordMeasure μ w = 0 := by
  have hemp : subshiftCylinder X w = ∅ := Set.not_nonempty_iff_eq_empty.mp hw
  simp [wordMeasure, hemp]

omit [DiscreteTopology A] [BorelSpace A] [SecondCountableTopology A] [Fintype A] in
/-- Equation (2.1): `μ̂(ε) = 1`. -/
theorem wordMeasure_nil {X : Subshift A ℤ} {μ : Measure X}
    (hμ : IsShiftInvariantMeasure X μ) : wordMeasure μ [] = 1 := by
  have := hμ.isProbability
  simp [wordMeasure]

/-- Equation (2.2): `μ̂(w) = ∑_{a ∈ A} μ̂(wa)`. -/
theorem wordMeasure_eq_sum_append {X : Subshift A ℤ} {μ : Measure X}
    (hμ : IsShiftInvariantMeasure X μ) (w : List A) :
    wordMeasure μ w = ∑ a : A, wordMeasure μ (w ++ [a]) := by
  have := hμ.isProbability
  have hunion : subshiftCylinder X w = ⋃ a : A, subshiftCylinder X (w ++ [a]) := by
    ext x
    simp only [subshiftCylinder, Set.mem_preimage, Set.mem_iUnion]
    rw [← fullCylinder_iUnion_append]
    simp
  have hdisj : Pairwise (fun a b : A ↦
      Disjoint (subshiftCylinder X (w ++ [a])) (subshiftCylinder X (w ++ [b]))) := by
    intro a b hab
    exact (fullCylinder_pairwise_disjoint_append w hab).preimage Subtype.val
  rw [wordMeasure, hunion, measureReal_iUnion_fintype hdisj
    (fun a ↦ measurableSet_subshiftCylinder X (w ++ [a]))]
  rfl

/-- Equation (2.3): `μ̂(w) = ∑_{a ∈ A} μ̂(aw)`. -/
theorem wordMeasure_eq_sum_prepend {X : Subshift A ℤ} {μ : Measure X}
    (hμ : IsShiftInvariantMeasure X μ) (w : List A) :
    wordMeasure μ w = ∑ a : A, wordMeasure μ (a :: w) := by
  have := hμ.isProbability
  have hpre : X.restrictShift 1 ⁻¹' subshiftCylinder X w =
      ⋃ a : A, subshiftCylinder X (a :: w) := by
    ext x
    have h1 : x ∈ X.restrictShift 1 ⁻¹' subshiftCylinder X w ↔
        x.1 ∈ (shift (1 : ℤ)) ⁻¹' fullCylinder w := Iff.rfl
    rw [h1, ← fullCylinder_iUnion_cons, Set.mem_iUnion]
    simp [subshiftCylinder]
  have hdisj : Pairwise (fun a b : A ↦
      Disjoint (subshiftCylinder X (a :: w)) (subshiftCylinder X (b :: w))) := by
    intro a b hab
    exact (fullCylinder_pairwise_disjoint_cons w hab).preimage Subtype.val
  have hinv := congrArg ENNReal.toReal
    (hμ.shift_invariant (subshiftCylinder X w) (measurableSet_subshiftCylinder X w))
  rw [wordMeasure_def, measureReal_def, ← hinv, ← measureReal_def, hpre,
    measureReal_iUnion_fintype hdisj (fun a ↦ measurableSet_subshiftCylinder X (a :: w))]
  rfl

end ShiftInvariantMeasure

/-! ### 3. Image Measures and `1`-Block Factors -/

section ImageMeasure

variable {B A : Type*} [TopologicalSpace B] [DiscreteTopology B]
  [MeasurableSpace B] [BorelSpace B] [SecondCountableTopology B] [Fintype B]
  [TopologicalSpace A] [DiscreteTopology A]
  [MeasurableSpace A] [BorelSpace A] [SecondCountableTopology A] [Fintype A]

omit [DiscreteTopology B] [Fintype B] [DiscreteTopology A] [Fintype A] in
/-- The pushforward of a shift-invariant probability measure under a continuous
shift-equivariant map is a shift-invariant probability measure. -/
theorem isShiftInvariantMeasure_map {X : Subshift B ℤ} {Y : Subshift A ℤ}
    {μ : Measure X} (hμ : IsShiftInvariantMeasure X μ)
    {ϕ : X → Y} (hcont : Continuous ϕ)
    (hcomm : ∀ x : X, ϕ (X.restrictShift 1 x) = Y.restrictShift 1 (ϕ x)) :
    IsShiftInvariantMeasure Y (μ.map ϕ) := by
  have := hμ.isProbability
  refine ⟨⟨?_⟩, fun U hU ↦ ?_⟩
  · rw [Measure.map_apply hcont.measurable MeasurableSet.univ, Set.preimage_univ]
    exact measure_univ
  · rw [Measure.map_apply hcont.measurable ((Y.continuous_restrictShift 1).measurable hU),
      Measure.map_apply hcont.measurable hU]
    have hpre : ϕ ⁻¹' (Y.restrictShift 1 ⁻¹' U) = X.restrictShift 1 ⁻¹' (ϕ ⁻¹' U) := by
      ext x
      simp [hcomm x]
    rw [hpre, hμ.shift_invariant (ϕ ⁻¹' U) (hcont.measurable hU)]

omit [Fintype A] in
/-- Word measure formula under a `1`-block map `f : B → A`. -/
theorem wordMeasure_map_oneBlock [DecidableEq A] {X : Subshift B ℤ} {Y : Subshift A ℤ}
    {μ : Measure X} (hμ : IsShiftInvariantMeasure X μ)
    (f : B → A) {ϕ : X → Y} (hcont : Continuous ϕ)
    (hϕ : ∀ (x : X) (i : ℤ), (ϕ x).1 i = f (x.1 i)) (w : List A) :
    wordMeasure (μ.map ϕ) w =
      ∑ u : Fin w.length → B,
        if List.ofFn (fun i : Fin w.length ↦ f (u i)) = w
        then wordMeasure μ (List.ofFn u) else 0 := by
  have := hμ.isProbability
  let S : Finset (Fin w.length → B) :=
    Finset.univ.filter fun u ↦ List.ofFn (fun i : Fin w.length ↦ f (u i)) = w
  have hpre : ϕ ⁻¹' subshiftCylinder Y w =
      ⋃ u ∈ S, subshiftCylinder X (List.ofFn u) := by
    ext x
    simp only [Set.mem_preimage, subshiftCylinder, fullCylinder, Set.mem_ofPred_eq,
      Set.mem_iUnion, exists_prop, S, Finset.mem_filter, Finset.mem_univ, true_and,
      List.length_ofFn, List.getElem_ofFn]
    constructor
    · intro hx
      refine ⟨fun i : Fin w.length ↦ x.1 (i.1 : ℤ), ?_, fun i hi ↦ rfl⟩
      refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
      simp only [List.getElem_ofFn, ← hϕ x (i : ℤ)]
      exact hx i hi₂
    · rintro ⟨u, hu_eq, hxu⟩ i hi
      have hidx : (List.ofFn fun j : Fin w.length ↦ f (u j))[i]'(by simp [hi]) = w[i]'hi := by
        simp [hu_eq]
      simp only [List.getElem_ofFn] at hidx
      rw [hϕ x (i : ℤ), hxu i hi, hidx]
  have hdisj : (S : Set (Fin w.length → B)).PairwiseDisjoint
      (fun u ↦ subshiftCylinder X (List.ofFn u)) := by
    intro u _ v _ huv
    change Disjoint (subshiftCylinder X (List.ofFn u)) (subshiftCylinder X (List.ofFn v))
    rw [Set.disjoint_left]
    intro x hxu hxv
    apply huv
    funext i
    have h1 := hxu i.1 (by simp)
    have h2 := hxv i.1 (by simp)
    simp only [List.getElem_ofFn] at h1 h2
    exact h1.symm.trans h2
  rw [wordMeasure, measureReal_def,
    Measure.map_apply hcont.measurable (measurableSet_subshiftCylinder Y w), ← measureReal_def,
    hpre, measureReal_biUnion_finset hdisj
      (fun u _ ↦ measurableSet_subshiftCylinder X (List.ofFn u))]
  simp only [S, Finset.sum_filter, wordMeasure]

end ImageMeasure

/-! ### 4. Kolmogorov Extension Reconstruction from Eqs. (2.1)–(2.3) -/

section KolmogorovReconstruction

variable {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
  [MeasurableSpace A] [BorelSpace A] [SecondCountableTopology A] [Fintype A]

/-- Consistency conditions (2.1)–(2.3) on a real-valued function `π : A* → ℝ`. -/
structure WordMeasureConditions (π : List A → ℝ) : Prop where
  nonneg : ∀ w : List A, 0 ≤ π w
  nil : π [] = 1
  sum_append : ∀ w : List A, π w = ∑ a : A, π (w ++ [a])
  sum_prepend : ∀ w : List A, π w = ∑ a : A, π (a :: w)

private lemma finset_sum_measure_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (E : Set α) :
    (∑ i ∈ s, μ i) E = ∑ i ∈ s, μ i E := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma measure_coe_finset_eq_sum_singleton {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) (s : Finset α) :
    μ (s : Set α) = ∑ x ∈ s, μ {x} := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.coe_insert, Set.insert_eq,
      measure_union (by simp [ha]) s.measurableSet,
      Finset.sum_insert ha, ih]

omit [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A]
  [SecondCountableTopology A] in
private lemma wordMeasureConditions_sum_append_fin {π : List A → ℝ}
    (hπ : WordMeasureConditions π) (w : List A) (k : ℕ) :
    π w = ∑ v : Fin k → A, π (w ++ List.ofFn v) := by
  induction k generalizing w with
  | zero =>
    have : Unique (Fin 0 → A) := Pi.uniqueOfIsEmpty _
    rw [Fintype.sum_unique]
    simp
  | succ k ih =>
    rw [hπ.sum_append w]
    have hstep : (∑ a : A, π (w ++ [a])) =
        ∑ a : A, ∑ v : Fin k → A, π ((w ++ [a]) ++ List.ofFn v) :=
      Finset.sum_congr rfl fun a _ ↦ ih (w ++ [a])
    rw [hstep]
    let e : (A × (Fin k → A)) ≃ (Fin (k + 1) → A) :=
      { toFun := fun p ↦ Fin.cons p.1 p.2
        invFun := fun v ↦ (v 0, Fin.tail v)
        left_inv := fun ⟨a, v⟩ ↦ by ext <;> simp
        right_inv := fun v ↦ Fin.cons_self_tail v }
    calc (∑ a : A, ∑ v : Fin k → A, π ((w ++ [a]) ++ List.ofFn v))
      _ = ∑ p : A × (Fin k → A), π ((w ++ [p.1]) ++ List.ofFn p.2) :=
          (Fintype.sum_prod_type fun p : A × (Fin k → A) ↦ π ((w ++ [p.1]) ++ List.ofFn p.2)).symm
      _ = ∑ v : Fin (k + 1) → A, π (w ++ List.ofFn v) :=
          Fintype.sum_equiv e _ _ fun ⟨a, v⟩ ↦ by simp [e, List.ofFn_succ, List.append_assoc]

omit [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A]
  [SecondCountableTopology A] in
private lemma wordMeasureConditions_sum_prepend_fin {π : List A → ℝ}
    (hπ : WordMeasureConditions π) (w : List A) (k : ℕ) :
    π w = ∑ u : Fin k → A, π (List.ofFn u ++ w) := by
  induction k generalizing w with
  | zero =>
    have : Unique (Fin 0 → A) := Pi.uniqueOfIsEmpty _
    rw [Fintype.sum_unique]
    simp
  | succ k ih =>
    rw [ih w]
    have hstep : (∑ u : Fin k → A, π (List.ofFn u ++ w)) =
        ∑ u : Fin k → A, ∑ a : A, π (a :: (List.ofFn u ++ w)) :=
      Finset.sum_congr rfl fun u _ ↦ hπ.sum_prepend (List.ofFn u ++ w)
    rw [hstep, Finset.sum_comm]
    let e : (A × (Fin k → A)) ≃ (Fin (k + 1) → A) :=
      { toFun := fun p ↦ Fin.cons p.1 p.2
        invFun := fun v ↦ (v 0, Fin.tail v)
        left_inv := fun ⟨a, u⟩ ↦ by ext <;> simp
        right_inv := fun v ↦ Fin.cons_self_tail v }
    calc (∑ a : A, ∑ u : Fin k → A, π (a :: (List.ofFn u ++ w)))
      _ = ∑ p : A × (Fin k → A), π (p.1 :: (List.ofFn p.2 ++ w)) :=
          (Fintype.sum_prod_type fun p : A × (Fin k → A) ↦ π (p.1 :: (List.ofFn p.2 ++ w))).symm
      _ = ∑ u : Fin (k + 1) → A, π (List.ofFn u ++ w) :=
          Fintype.sum_equiv e _ _ fun ⟨a, u⟩ ↦ by simp [e, List.ofFn_succ]

private def intervalLaw (π : List A → ℝ) (a b : ℤ) :
    Measure (∀ _ : Finset.Icc a b, A) :=
  let L : ℕ := (b - a + 1).toNat
  ∑ w : Fin L → A,
    ENNReal.ofReal (π (List.ofFn w)) •
      Measure.dirac (fun i : Finset.Icc a b ↦
        if hi : (i.1 - a).toNat < L then w ⟨(i.1 - a).toNat, hi⟩
        else w ⟨0, by
          have hi_mem := Finset.mem_Icc.mp i.2
          omega⟩)

private lemma intervalLaw_apply_singleton {π : List A → ℝ} (_hπ : WordMeasureConditions π)
    {a b : ℤ} (_hab : a ≤ b) (f : ∀ _ : Finset.Icc a b, A) :
    intervalLaw π a b {f} =
      ENNReal.ofReal (π (List.ofFn fun j : Fin (b - a + 1).toNat ↦
        f ⟨a + (j.1 : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩)) := by
  classical
  let L : ℕ := (b - a + 1).toNat
  let w₀ : Fin L → A := fun j ↦
    f ⟨a + (j.1 : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  rw [intervalLaw, finset_sum_measure_apply]
  have hsingle : ∀ w : Fin L → A,
      (ENNReal.ofReal (π (List.ofFn w)) •
        Measure.dirac (fun i : Finset.Icc a b ↦
          if hi : (i.1 - a).toNat < L then w ⟨(i.1 - a).toNat, hi⟩
          else w ⟨0, by have hi_mem := Finset.mem_Icc.mp i.2; omega⟩)) {f} =
      if w = w₀ then ENNReal.ofReal (π (List.ofFn w₀)) else 0 := by
    intro w
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton f),
      Set.indicator_apply]
    split_ifs with h1 h2 h2
    · subst h2
      simp
    · exfalso
      apply h2
      funext j
      have hj := congrFun h1 ⟨a + (j.1 : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
      have hidx : (a + (j.1 : ℤ) - a).toNat = j.1 := by omega
      simp only [hidx, j.2, ↓reduceDIte] at hj
      exact hj
    · exfalso
      apply h1
      subst h2
      funext i
      have hi_mem := Finset.mem_Icc.mp i.2
      have hlt : (i.1 - a).toNat < L := by dsimp [L]; omega
      simp only [hlt, ↓reduceDIte, w₀]
      congr 1
      apply Subtype.ext
      dsimp
      omega
    · simp
  rw [Finset.sum_congr rfl fun w _ ↦ hsingle w]
  simp [Finset.sum_ite_eq']
  rfl

omit [TopologicalSpace A] [DiscreteTopology A] [BorelSpace A] [SecondCountableTopology A] in
private lemma intervalLaw_isProbability {π : List A → ℝ} (hπ : WordMeasureConditions π)
    {a b : ℤ} (_hab : a ≤ b) : IsProbabilityMeasure (intervalLaw π a b) := by
  refine ⟨?_⟩
  let L : ℕ := (b - a + 1).toNat
  rw [intervalLaw, finset_sum_measure_apply]
  simp only [smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun w _ ↦ hπ.nonneg _)]
  have hsum := wordMeasureConditions_sum_append_fin hπ [] L
  simp only [List.nil_append] at hsum
  rw [← hsum, hπ.nil, ENNReal.ofReal_one]

omit [TopologicalSpace A] [DiscreteTopology A] [BorelSpace A]
  [SecondCountableTopology A] [Fintype A] in
private def restrictFinset {I J : Finset ℤ} (h : I ⊆ J) (g : ∀ _ : J, A) : ∀ _ : I, A :=
  fun i ↦ g ⟨i.1, h i.2⟩

omit [TopologicalSpace A] [DiscreteTopology A] [BorelSpace A]
  [SecondCountableTopology A] [Fintype A] in
private lemma measurable_restrictFinset {I J : Finset ℤ} (h : I ⊆ J) :
    Measurable (restrictFinset (A := A) h) :=
  Measurable.of_eval fun _ ↦ measurable_pi_apply _

private lemma intervalLaw_restrictFinset {π : List A → ℝ} (hπ : WordMeasureConditions π)
    {a₁ b₁ a₀ b₀ : ℤ} (ha : a₁ ≤ a₀) (hb : b₀ ≤ b₁) (h₀ : a₀ ≤ b₀) :
    (intervalLaw π a₁ b₁).map
      (restrictFinset (Finset.Icc_subset_Icc ha hb)) = intervalLaw π a₀ b₀ := by
  classical
  have : IsProbabilityMeasure (intervalLaw π a₁ b₁) :=
    intervalLaw_isProbability hπ (ha.trans (h₀.trans hb))
  have : IsProbabilityMeasure (intervalLaw π a₀ b₀) :=
    intervalLaw_isProbability hπ h₀
  apply Measure.ext_of_singleton
  intro f
  let hsub := Finset.Icc_subset_Icc ha hb
  rw [Measure.map_apply (measurable_restrictFinset hsub) (measurableSet_singleton f)]
  have hpre_fin : (restrictFinset hsub ⁻¹' ({f} : Set (∀ _ : Finset.Icc a₀ b₀, A))) =
      (Finset.univ.filter fun g : ∀ _ : Finset.Icc a₁ b₁, A ↦
        restrictFinset hsub g = f : Finset (∀ _ : Finset.Icc a₁ b₁, A)) := by
    ext g
    simp
  rw [hpre_fin, measure_coe_finset_eq_sum_singleton, Finset.sum_filter]
  simp_rw [intervalLaw_apply_singleton hπ (ha.trans (h₀.trans hb))]
  rw [intervalLaw_apply_singleton hπ h₀]
  let lPad : ℕ := (a₀ - a₁).toNat
  let L₀ : ℕ := (b₀ - a₀ + 1).toNat
  let rPad : ℕ := (b₁ - b₀).toNat
  let L₁ : ℕ := (b₁ - a₁ + 1).toNat
  let w₀ : List A := List.ofFn fun j : Fin L₀ ↦
    f ⟨a₀ + (j.1 : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  let e : ((Fin lPad → A) × (Fin rPad → A)) ≃
      {g : ∀ _ : Finset.Icc a₁ b₁, A // restrictFinset hsub g = f} :=
    { toFun := fun ⟨u, v⟩ ↦
        ⟨fun i : Finset.Icc a₁ b₁ ↦
          if h1 : i.1 < a₀ then
            u ⟨(i.1 - a₁).toNat, by have hi := Finset.mem_Icc.mp i.2; omega⟩
          else if h2 : i.1 ≤ b₀ then
            f ⟨i.1, Finset.mem_Icc.mpr ⟨by omega, h2⟩⟩
          else
            v ⟨(i.1 - (b₀ + 1)).toNat, by have hi := Finset.mem_Icc.mp i.2; omega⟩,
         by
           funext i
           have hi := Finset.mem_Icc.mp i.2
           simp [restrictFinset, not_lt.mpr hi.1, hi.2]⟩
      invFun := fun ⟨g, _⟩ ↦
        (fun j : Fin lPad ↦
          g ⟨a₁ + (j.1 : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩,
         fun j : Fin rPad ↦
          g ⟨b₀ + 1 + (j.1 : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩)
      left_inv := fun ⟨u, v⟩ ↦ by
        ext j
        · have hj1 : a₁ + (j.1 : ℤ) < a₀ := by
            have := j.2
            dsimp [lPad] at this
            omega
          simp only [hj1, ↓reduceDIte]
          congr 1
          apply Fin.ext
          dsimp
          omega
        · have hj1 : ¬ b₀ + 1 + (j.1 : ℤ) < a₀ := by omega
          have hj2 : ¬ b₀ + 1 + (j.1 : ℤ) ≤ b₀ := by
            have := j.2
            dsimp [rPad] at this
            omega
          simp only [hj1, hj2, ↓reduceDIte]
          congr 1
          apply Fin.ext
          dsimp
          omega
      right_inv := fun ⟨g, hg⟩ ↦ Subtype.ext <| by
        funext i
        have hi := Finset.mem_Icc.mp i.2
        by_cases h1 : i.1 < a₀
        · simp only [h1, ↓reduceDIte]
          congr 1
          apply Subtype.ext
          dsimp
          omega
        · by_cases h2 : i.1 ≤ b₀
          · simp only [h1, h2, ↓reduceDIte]
            exact (congrFun hg ⟨i.1, Finset.mem_Icc.mpr ⟨by omega, h2⟩⟩).symm
          · simp only [h1, h2, ↓reduceDIte]
            congr 1
            apply Subtype.ext
            dsimp
            omega }
  have hsum_sub :
      (∑ g : ∀ _ : Finset.Icc a₁ b₁, A,
        if restrictFinset hsub g = f then
          ENNReal.ofReal (π (List.ofFn fun j : Fin L₁ ↦
            g ⟨a₁ + (j.1 : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩))
        else 0) =
      ∑ p : (Fin lPad → A) × (Fin rPad → A),
        ENNReal.ofReal (π (List.ofFn p.1 ++ w₀ ++ List.ofFn p.2)) := by
    rw [← Finset.sum_filter]
    refine (Finset.sum_bij
      (fun (p : (Fin lPad → A) × (Fin rPad → A)) _ ↦ (e p).1)
      (fun p _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (e p).2⟩)
      (fun p₁ _ p₂ _ h12 ↦ e.injective (Subtype.ext h12))
      (fun g hg ↦ ⟨e.symm ⟨g, (Finset.mem_filter.mp hg).2⟩, Finset.mem_univ _,
        congrArg Subtype.val (e.apply_symm_apply ⟨g, (Finset.mem_filter.mp hg).2⟩)⟩)
      (fun ⟨u, v⟩ _ ↦ ?_)).symm
    congr 2
    have hlen : (List.ofFn fun j : Fin L₁ ↦
        (e ⟨u, v⟩).1 ⟨a₁ + (j.1 : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩).length =
        (List.ofFn u ++ w₀ ++ List.ofFn v).length := by
      dsimp [L₁, lPad, L₀, rPad, w₀]
      simp
      omega
    refine List.ext_getElem (hl := hlen.symm) fun j hj₁ hj₂ ↦ ?_
    have hj₁' := hj₁
    simp only [List.length_append, List.length_ofFn] at hj₁'
    simp only [List.getElem_ofFn, List.append_assoc]
    change (List.ofFn u ++ (w₀ ++ List.ofFn v))[j]'(by rw [← List.append_assoc]; exact hj₁) =
      if h1 : a₁ + (j : ℤ) < a₀ then
        u ⟨(a₁ + (j : ℤ) - a₁).toNat, by dsimp [lPad]; omega⟩
      else if h2 : a₁ + (j : ℤ) ≤ b₀ then
        f ⟨a₁ + (j : ℤ), Finset.mem_Icc.mpr ⟨by omega, h2⟩⟩
      else
        v ⟨(a₁ + (j : ℤ) - (b₀ + 1)).toNat, by
          dsimp [lPad, L₀, rPad, w₀] at hj₁' ⊢
          simp only [List.length_ofFn] at hj₁'
          omega⟩
    split_ifs with h1 h2
    · have hlt1 : j < (List.ofFn u).length := by
        simp only [List.length_ofFn]
        dsimp [lPad]
        omega
      rw [List.getElem_append_left hlt1, List.getElem_ofFn]
      congr 1
      apply Fin.ext
      dsimp
      omega
    · have hge1 : (List.ofFn u).length ≤ j := by
        simp only [List.length_ofFn]
        dsimp [lPad]
        omega
      have hlt2 : j - (List.ofFn u).length < w₀.length := by
        simp only [List.length_ofFn, w₀]
        dsimp [lPad, L₀]
        omega
      rw [List.getElem_append_right hge1, List.getElem_append_left hlt2]
      simp only [List.length_ofFn, List.getElem_ofFn, w₀]
      congr 1
      apply Subtype.ext
      dsimp
      omega
    · have hge1 : (List.ofFn u).length ≤ j := by
        simp only [List.length_ofFn]
        dsimp [lPad]
        omega
      have hge2 : w₀.length ≤ j - (List.ofFn u).length := by
        simp only [List.length_ofFn, w₀]
        dsimp [lPad, L₀]
        omega
      rw [List.getElem_append_right hge1, List.getElem_append_right hge2]
      simp only [List.length_ofFn, List.getElem_ofFn, w₀]
      congr 1
      apply Fin.ext
      dsimp
      omega
  rw [hsum_sub, Fintype.sum_prod_type]
  simp_rw [← ENNReal.ofReal_sum_of_nonneg (fun (_ : Fin rPad → A) _ ↦ hπ.nonneg _)]
  rw [← ENNReal.ofReal_sum_of_nonneg
    (fun (_ : Fin lPad → A) _ ↦ Finset.sum_nonneg fun _ _ ↦ hπ.nonneg _)]
  congr 1
  have h1 := wordMeasureConditions_sum_prepend_fin hπ w₀ lPad
  have h2 : ∀ u : Fin lPad → A,
      π (List.ofFn u ++ w₀) =
        ∑ v : Fin rPad → A, π (List.ofFn u ++ w₀ ++ List.ofFn v) :=
    fun u ↦ wordMeasureConditions_sum_append_fin hπ (List.ofFn u ++ w₀) rPad
  simp_rw [← h2]
  exact h1.symm

/-- **Kolmogorov extension on `A^ℤ`**: every `π : A* → ℝ` satisfying equations (2.1)–(2.3)
and `π ≥ 0` is realized by a unique shift-invariant probability measure on `A^ℤ`. -/
theorem exists_unique_shiftInvariantMeasure_full {π : List A → ℝ}
    (hπ : WordMeasureConditions π) :
    ∃! μ : Measure (ℤ → A),
      IsShiftInvariantFullMeasure μ ∧
      ∀ w : List A, μ.real (fullCylinder w) = π w := by
  classical
  let P : ∀ I : Finset ℤ, Measure (∀ _ : I, A) := fun I ↦
    if hI : I.Nonempty then
      (intervalLaw π (I.min' hI) (I.max' hI)).map
        (restrictFinset fun i hi ↦ Finset.mem_Icc.mpr ⟨I.min'_le i hi, I.le_max' i hi⟩)
    else
      Measure.dirac fun i : I ↦ False.elim (hI ⟨i.1, i.2⟩)
  have hP_prob : ∀ I : Finset ℤ, IsProbabilityMeasure (P I) := by
    intro I
    dsimp only [P]
    split_ifs with hI
    · have := intervalLaw_isProbability hπ (I.min'_le (I.max' hI) (I.max'_mem hI))
      refine ⟨?_⟩
      rw [Measure.map_apply (measurable_restrictFinset _) MeasurableSet.univ, Set.preimage_univ]
      exact measure_univ
    · infer_instance
  have hP_proj : IsProjectiveMeasureFamily (ι := ℤ) (α := fun _ : ℤ ↦ A) P := by
    intro I J hJI
    by_cases hJ : J.Nonempty
    · have hI : I.Nonempty := hJ.mono hJI
      have ha : I.min' hI ≤ J.min' hJ := I.min'_le _ (hJI (J.min'_mem hJ))
      have hb : J.max' hJ ≤ I.max' hI := I.le_max' _ (hJI (J.max'_mem hJ))
      have hJ0 : J.min' hJ ≤ J.max' hJ := J.min'_le _ (J.max'_mem hJ)
      dsimp only [P]
      simp only [hI, hJ, ↓reduceDIte]
      change (intervalLaw π (J.min' hJ) (J.max' hJ)).map _ =
        ((intervalLaw π (I.min' hI) (I.max' hI)).map _).map (restrictFinset hJI)
      rw [Measure.map_map (measurable_restrictFinset hJI) (measurable_restrictFinset _)]
      have hcomp :
          (restrictFinset (A := A) hJI ∘
            restrictFinset fun i hi ↦ Finset.mem_Icc.mpr ⟨I.min'_le i hi, I.le_max' i hi⟩) =
          (restrictFinset (fun i hi ↦ Finset.mem_Icc.mpr ⟨J.min'_le i hi, J.le_max' i hi⟩) ∘
            restrictFinset (Finset.Icc_subset_Icc ha hb)) := rfl
      rw [hcomp,
        ← Measure.map_map (measurable_restrictFinset _)
          (measurable_restrictFinset (Finset.Icc_subset_Icc ha hb)),
        intervalLaw_restrictFinset hπ ha hb hJ0]
    · have hJ_emp : J = ∅ := Finset.not_nonempty_iff_eq_empty.mp hJ
      subst hJ_emp
      have := hP_prob I
      have := hP_prob ∅
      have : IsProbabilityMeasure ((P I).map (Finset.restrict₂ (π := fun _ : ℤ ↦ A) hJI)) := by
        refine ⟨?_⟩
        rw [Measure.map_apply (Finset.measurable_restrict₂ (X := fun _ : ℤ ↦ A) hJI)
          MeasurableSet.univ, Set.preimage_univ]
        exact measure_univ
      have hsub : Subsingleton (∀ _ : (∅ : Finset ℤ), A) :=
        ⟨fun f g ↦ funext fun i ↦ False.elim (Finset.notMem_empty i.1 i.2)⟩
      refine Measure.ext fun S _ ↦ ?_
      rcases Set.eq_empty_or_nonempty S with rfl | ⟨x₀, hx₀⟩
      · simp
      · have hSuniv : S = Set.univ :=
          Set.eq_univ_of_forall fun x ↦ Subsingleton.elim x x₀ ▸ hx₀
        rw [hSuniv, measure_univ, measure_univ]
  obtain ⟨μ, hμ_prob, hμ_lim⟩ :=
    TauCeti.Measure.exists_isProjectiveLimit_of_countable (X := fun _ : ℤ ↦ A) P hP_proj
  have hμ_cyl : ∀ w : List A, μ.real (fullCylinder w) = π w := by
    intro w
    cases w with
    | nil =>
      rw [fullCylinder_nil, measureReal_def, measure_univ, ENNReal.toReal_one, hπ.nil]
    | cons a w' =>
      let w := a :: w'
      let I : Finset ℤ := Finset.Icc 0 ((w.length - 1 : ℕ) : ℤ)
      have hI : I.Nonempty := ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
      let S : Finset (∀ _ : I, A) :=
        {fun i : I ↦ w[i.1.toNat]'(by
          have hi := Finset.mem_Icc.mp i.2
          simp only [w, List.length_cons] at hi ⊢
          omega)}
      have hpre : fullCylinder w = I.restrict ⁻¹' (S : Set (∀ _ : I, A)) := by
        ext x
        simp only [fullCylinder, Set.mem_ofPred_eq, Set.mem_preimage, Finset.mem_coe,
          Finset.mem_singleton, S, Finset.restrict_def]
        constructor
        · intro hx
          funext i
          have hi := Finset.mem_Icc.mp i.2
          have hcast : ((i.1.toNat : ℕ) : ℤ) = i.1 := Int.toNat_of_nonneg hi.1
          simpa [hcast] using hx i.1.toNat (by simp only [w, List.length_cons] at hi ⊢; omega)
        · intro hx i hi
          have himem : (i : ℤ) ∈ I := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          have hval := congrFun hx ⟨(i : ℤ), himem⟩
          simpa using hval
      rw [measureReal_def, hpre, ← Measure.map_apply (Finset.measurable_restrict I)
        (Finset.measurableSet S), hμ_lim I]
      dsimp only [P]
      simp only [hI, ↓reduceDIte]
      have hmin : I.min' hI = 0 := le_antisymm (I.min'_le 0 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩))
        (Finset.mem_Icc.mp (I.min'_mem hI)).1
      have hmax : I.max' hI = ((w.length - 1 : ℕ) : ℤ) :=
        le_antisymm (Finset.mem_Icc.mp (I.max'_mem hI)).2
          (I.le_max' _ (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩))
      rw [Finset.coe_singleton, Measure.map_apply (measurable_restrictFinset _)
        (measurableSet_singleton _)]
      have hbij :
          (restrictFinset (A := A)
            (fun i hi ↦ Finset.mem_Icc.mpr ⟨I.min'_le i hi, I.le_max' i hi⟩) ⁻¹'
            ({fun i : I ↦ w[i.1.toNat]'(by
              have hi := Finset.mem_Icc.mp i.2
              simp only [w, List.length_cons] at hi ⊢
              omega)} : Set (∀ _ : I, A))) =
          ({fun i : Finset.Icc (I.min' hI) (I.max' hI) ↦ w[i.1.toNat]'(by
            have hi := Finset.mem_Icc.mp i.2
            have hi0 : 0 ≤ i.1 ∧ i.1 ≤ ((w.length - 1 : ℕ) : ℤ) := ⟨hmin ▸ hi.1, hmax ▸ hi.2⟩
            simp only [w, List.length_cons] at hi0 ⊢
            omega)} : Set (∀ _ : Finset.Icc (I.min' hI) (I.max' hI), A)) := by
        ext g
        simp only [Set.mem_preimage, Set.mem_singleton_iff]
        constructor
        · intro hg
          funext i
          have hi := Finset.mem_Icc.mp i.2
          have hi0 : 0 ≤ i.1 ∧ i.1 ≤ ((w.length - 1 : ℕ) : ℤ) := ⟨hmin ▸ hi.1, hmax ▸ hi.2⟩
          exact congrFun hg ⟨i.1, Finset.mem_Icc.mpr hi0⟩
        · intro hg
          funext i
          have hi := Finset.mem_Icc.mp i.2
          have hi_rng : I.min' hI ≤ i.1 ∧ i.1 ≤ I.max' hI := ⟨hmin.symm ▸ hi.1, hmax.symm ▸ hi.2⟩
          exact congrFun hg ⟨i.1, Finset.mem_Icc.mpr hi_rng⟩
      rw [hbij, intervalLaw_apply_singleton hπ (I.min'_le _ (I.max'_mem hI)),
        ENNReal.toReal_ofReal (hπ.nonneg _)]
      congr 1
      refine List.ext_getElem (by simp [w, hmin, hmax]) fun j hj₁ hj₂ ↦ ?_
      simp only [List.getElem_ofFn]
      congr 1
      omega
  have hshift_eq : μ.map (shift (1 : ℤ)) = μ := by
    have : IsProbabilityMeasure (μ.map (shift (1 : ℤ))) := by
      refine ⟨?_⟩
      rw [Measure.map_apply (continuous_shift (1 : ℤ)).measurable MeasurableSet.univ,
        Set.preimage_univ]
      exact measure_univ
    refine IsProjectiveLimit.unique (P := P) ?_ hμ_lim
    intro I
    rw [Measure.map_map (Finset.measurable_restrict I) (continuous_shift (1 : ℤ)).measurable]
    let I' : Finset ℤ := I.map ⟨fun z ↦ z + 1, add_left_injective 1⟩
    let shiftIdx : I' ≃ I :=
      { toFun := fun i ↦ ⟨i.1 - 1, by
          rcases Finset.mem_map.mp i.2 with ⟨z, hz, hzeq⟩
          dsimp only [Function.Embedding.coeFn_mk] at hzeq
          have : i.1 - 1 = z := by omega
          rwa [this]⟩
        invFun := fun i ↦ ⟨i.1 + 1, Finset.mem_map.mpr ⟨i.1, i.2, rfl⟩⟩
        left_inv := fun i ↦ Subtype.ext (by dsimp; omega)
        right_inv := fun i ↦ Subtype.ext (by dsimp; omega) }
    have hcomp : (I.restrict ∘ shift (1 : ℤ)) =
        (fun f : ∀ _ : I', A ↦ fun i : I ↦ f (shiftIdx.symm i)) ∘ I'.restrict := by
      funext x i
      simp [Finset.restrict_def, shift_apply, shiftIdx, add_comm]
    have hmeas_shift : Measurable (fun f : ∀ _ : I', A ↦ fun i : I ↦ f (shiftIdx.symm i)) :=
      Measurable.of_eval fun i ↦ measurable_pi_apply _
    rw [hcomp, ← Measure.map_map hmeas_shift (Finset.measurable_restrict I'), hμ_lim I']
    by_cases hI : I.Nonempty
    · have hI' : I'.Nonempty := hI.map
      have hmin' : I'.min' hI' = I.min' hI + 1 := by
        apply le_antisymm
        · exact I'.min'_le _ (Finset.mem_map.mpr ⟨I.min' hI, I.min'_mem hI, rfl⟩)
        · rcases Finset.mem_map.mp (I'.min'_mem hI') with ⟨z, hz, hzeq⟩
          dsimp only [Function.Embedding.coeFn_mk] at hzeq
          have := I.min'_le z hz
          omega
      have hmax' : I'.max' hI' = I.max' hI + 1 := by
        apply le_antisymm
        · rcases Finset.mem_map.mp (I'.max'_mem hI') with ⟨z, hz, hzeq⟩
          dsimp only [Function.Embedding.coeFn_mk] at hzeq
          have := I.le_max' z hz
          omega
        · exact I'.le_max' _ (Finset.mem_map.mpr ⟨I.max' hI, I.max'_mem hI, rfl⟩)
      dsimp only [P]
      simp only [hI', hI, ↓reduceDIte]
      have := intervalLaw_isProbability hπ (I.min'_le _ (I.max'_mem hI))
      have := intervalLaw_isProbability hπ (I'.min'_le _ (I'.max'_mem hI'))
      apply Measure.ext_of_singleton
      intro f
      conv_lhs => rw [Measure.map_apply hmeas_shift (measurableSet_singleton f)]
      rw [Measure.map_apply (measurable_restrictFinset _)
          ((measurableSet_singleton f).preimage hmeas_shift),
        Measure.map_apply (measurable_restrictFinset _) (measurableSet_singleton f)]
      have hfin1 : ((fun g : ∀ _ : I', A ↦ fun i : I ↦ g (shiftIdx.symm i)) ∘
          restrictFinset (A := A)
            (fun i hi ↦ Finset.mem_Icc.mpr ⟨I'.min'_le i hi, I'.le_max' i hi⟩) ⁻¹'
          ({f} : Set (∀ _ : I, A))) =
          ((Finset.univ.filter fun g : ∀ _ : Finset.Icc (I'.min' hI') (I'.max' hI'), A ↦
            ∀ i : I, g ⟨i.1 + 1, Finset.mem_Icc.mpr
              ⟨by rw [hmin']; have := I.min'_le i.1 i.2; omega,
               by rw [hmax']; have := I.le_max' i.1 i.2; omega⟩⟩ = f i :
            Finset (∀ _ : Finset.Icc (I'.min' hI') (I'.max' hI'), A)) :
            Set (∀ _ : Finset.Icc (I'.min' hI') (I'.max' hI'), A)) := by
        ext g
        simp only [Set.mem_preimage, Function.comp_apply, Set.mem_singleton_iff,
          Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, restrictFinset,
          shiftIdx, Equiv.coe_fn_symm_mk]
        exact ⟨fun h i ↦ congrFun h i, fun h ↦ funext h⟩
      have hfin2 : (restrictFinset (A := A)
          (fun i hi ↦ Finset.mem_Icc.mpr ⟨I.min'_le i hi, I.le_max' i hi⟩) ⁻¹'
          ({f} : Set (∀ _ : I, A))) =
          ((Finset.univ.filter fun g : ∀ _ : Finset.Icc (I.min' hI) (I.max' hI), A ↦
            ∀ i : I, g ⟨i.1, Finset.mem_Icc.mpr ⟨I.min'_le i.1 i.2, I.le_max' i.1 i.2⟩⟩ = f i :
            Finset (∀ _ : Finset.Icc (I.min' hI) (I.max' hI), A)) :
            Set (∀ _ : Finset.Icc (I.min' hI) (I.max' hI), A)) := by
        ext g
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Finset.mem_coe, Finset.mem_filter,
          Finset.mem_univ, true_and]
        exact ⟨fun h i ↦ congrFun h i, fun h ↦ funext h⟩
      rw [← Set.preimage_comp, hfin1, hfin2, measure_coe_finset_eq_sum_singleton,
        measure_coe_finset_eq_sum_singleton, Finset.sum_filter, Finset.sum_filter]
      let eIcc : Finset.Icc (I'.min' hI') (I'.max' hI') ≃
          Finset.Icc (I.min' hI) (I.max' hI) :=
        { toFun := fun i ↦ ⟨i.1 - 1, Finset.mem_Icc.mpr
            ⟨by have := (Finset.mem_Icc.mp i.2).1; omega,
             by have := (Finset.mem_Icc.mp i.2).2; omega⟩⟩
          invFun := fun i ↦ ⟨i.1 + 1, Finset.mem_Icc.mpr
            ⟨by have := (Finset.mem_Icc.mp i.2).1; omega,
             by have := (Finset.mem_Icc.mp i.2).2; omega⟩⟩
          left_inv := fun i ↦ Subtype.ext (by dsimp; omega)
          right_inv := fun i ↦ Subtype.ext (by dsimp; omega) }
      let ePi : (∀ _ : Finset.Icc (I'.min' hI') (I'.max' hI'), A) ≃
          (∀ _ : Finset.Icc (I.min' hI) (I.max' hI), A) :=
        Equiv.arrowCongr eIcc (Equiv.refl A)
      refine Fintype.sum_equiv ePi _ _ fun g ↦ ?_
      have hcond :
          (∀ i : I, g ⟨i.1 + 1, Finset.mem_Icc.mpr
            ⟨by rw [hmin']; have := I.min'_le i.1 i.2; omega,
             by rw [hmax']; have := I.le_max' i.1 i.2; omega⟩⟩ = f i) ↔
          (∀ i : I, ePi g ⟨i.1,
            Finset.mem_Icc.mpr ⟨I.min'_le i.1 i.2, I.le_max' i.1 i.2⟩⟩ = f i) := by
        refine forall_congr' fun i ↦ ?_
        have hidx : eIcc.symm ⟨i.1, Finset.mem_Icc.mpr ⟨I.min'_le i.1 i.2, I.le_max' i.1 i.2⟩⟩ =
            ⟨i.1 + 1, Finset.mem_Icc.mpr
              ⟨by rw [hmin']; have := I.min'_le i.1 i.2; omega,
               by rw [hmax']; have := I.le_max' i.1 i.2; omega⟩⟩ := Subtype.ext rfl
        simp [ePi, Equiv.arrowCongr_apply, hidx]
      by_cases hc : ∀ i : I, g ⟨i.1 + 1, Finset.mem_Icc.mpr
        ⟨by rw [hmin']; have := I.min'_le i.1 i.2; omega,
         by rw [hmax']; have := I.le_max' i.1 i.2; omega⟩⟩ = f i
      · simp only [hc, hcond.mp hc]
        rw [intervalLaw_apply_singleton hπ (I'.min'_le _ (I'.max'_mem hI')),
          intervalLaw_apply_singleton hπ (I.min'_le _ (I.max'_mem hI))]
        congr 2
        congr 1
        have hlen_eq :
            (List.ofFn fun j : Fin (I'.max' hI' - I'.min' hI' + 1).toNat ↦
              g ⟨I'.min' hI' + (j.1 : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩).length =
            (List.ofFn fun j : Fin (I.max' hI - I.min' hI + 1).toNat ↦
              (ePi g) ⟨I.min' hI + (j.1 : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩).length := by
          rw [List.length_ofFn, List.length_ofFn, hmin', hmax']
          omega
        refine List.ext_getElem hlen_eq fun j hj₁ hj₂ ↦ ?_
        simp only [List.getElem_ofFn, ePi, Equiv.arrowCongr_apply]
        congr 1
        apply Subtype.ext
        dsimp [eIcc]
        omega
      · simp only [hc, mt hcond.mpr hc, ↓reduceIte]
    · have hI_emp : I = ∅ := Finset.not_nonempty_iff_eq_empty.mp hI
      subst hI_emp
      have := hP_prob ∅
      have : IsProbabilityMeasure
          ((P ∅).map (Finset.restrict₂ (π := fun _ : ℤ ↦ A) (subset_refl ∅))) := by
        refine ⟨?_⟩
        rw [Measure.map_apply
          (Finset.measurable_restrict₂ (X := fun _ : ℤ ↦ A) (subset_refl ∅)) MeasurableSet.univ,
          Set.preimage_univ]
        exact measure_univ
      have hsub : Subsingleton (∀ _ : (∅ : Finset ℤ), A) :=
        ⟨fun f g ↦ funext fun i ↦ False.elim (Finset.notMem_empty i.1 i.2)⟩
      refine Measure.ext fun S _ ↦ ?_
      rcases Set.eq_empty_or_nonempty S with rfl | ⟨x₀, hx₀⟩
      · simp
      · have hSuniv : S = Set.univ :=
          Set.eq_univ_of_forall fun x ↦ Subsingleton.elim x x₀ ▸ hx₀
        rw [hSuniv, measure_univ, measure_univ]
  have hinv : IsShiftInvariantFullMeasure μ := by
    refine ⟨hμ_prob, fun U hU ↦ ?_⟩
    have h1 : (μ.map (shift (1 : ℤ))) U = μ U :=
      congrArg (fun m : Measure (ℤ → A) ↦ m U) hshift_eq
    rw [Measure.map_apply (continuous_shift (1 : ℤ)).measurable hU] at h1
    exact h1
  refine ⟨μ, ⟨hinv, hμ_cyl⟩, fun ν ⟨hν_inv, hν_cyl⟩ ↦ ?_⟩
  have := hν_inv.isProbability
  refine IsProjectiveLimit.unique (P := P) (fun I ↦ ?_) hμ_lim
  by_cases hI : I.Nonempty
  · dsimp only [P]
    simp only [hI, ↓reduceDIte]
    have := intervalLaw_isProbability hπ (I.min'_le _ (I.max'_mem hI))
    have : IsProbabilityMeasure (ν.map I.restrict) := by
      refine ⟨?_⟩
      rw [Measure.map_apply (Finset.measurable_restrict I) MeasurableSet.univ, Set.preimage_univ]
      exact measure_univ
    apply Measure.ext_of_singleton
    intro f
    let a := I.min' hI
    let b := I.max' hI
    have hab : a ≤ b := I.min'_le _ (I.max'_mem hI)
    let L : ℕ := (b - a + 1).toNat
    rw [Measure.map_apply (Finset.measurable_restrict I) (measurableSet_singleton f),
      Measure.map_apply (measurable_restrictFinset _) (measurableSet_singleton f)]
    have hpre1 : I.restrict ⁻¹' ({f} : Set (∀ _ : I, A)) =
        ⋃ (w : Fin L → A) (_ : ∀ i : I,
          w ⟨(i.1 - a).toNat, by
            have hi1 : a ≤ i.1 := I.min'_le i.1 i.2
            have hi2 : i.1 ≤ b := I.le_max' i.1 i.2
            omega⟩ = f i),
          shift a ⁻¹' fullCylinder (List.ofFn w) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Finset.restrict_def, Set.mem_iUnion,
        exists_prop, shift_apply, fullCylinder, Set.mem_ofPred_eq, List.length_ofFn,
        List.getElem_ofFn]
      constructor
      · intro hx
        refine ⟨fun j : Fin L ↦ x (a + (j.1 : ℤ)), fun i ↦ ?_, fun j hj ↦ rfl⟩
        have hi1 : a ≤ i.1 := I.min'_le i.1 i.2
        have hi2 : i.1 ≤ b := I.le_max' i.1 i.2
        have hcast : a + (((i.1 - a).toNat : ℕ) : ℤ) = i.1 := by omega
        dsimp only
        rw [hcast]
        exact congrFun hx i
      · rintro ⟨w, hw, hxw⟩
        funext i
        have hi1 : a ≤ i.1 := I.min'_le i.1 i.2
        have hi2 : i.1 ≤ b := I.le_max' i.1 i.2
        have hlt : (i.1 - a).toNat < L := by omega
        have hcast : a + (((i.1 - a).toNat : ℕ) : ℤ) = i.1 := by omega
        rw [← hw i, ← hxw (i.1 - a).toNat hlt, hcast]
    have hpre2 : (restrictFinset (A := A)
        (fun i hi ↦ Finset.mem_Icc.mpr ⟨I.min'_le i hi, I.le_max' i hi⟩) ⁻¹'
        ({f} : Set (∀ _ : I, A))) =
        ((Finset.univ.filter fun g : ∀ _ : Finset.Icc a b, A ↦
          ∀ i : I, g ⟨i.1, Finset.mem_Icc.mpr ⟨I.min'_le i.1 i.2, I.le_max' i.1 i.2⟩⟩ = f i :
          Finset (∀ _ : Finset.Icc a b, A)) : Set (∀ _ : Finset.Icc a b, A)) := by
      ext g
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Finset.mem_coe, Finset.mem_filter,
        Finset.mem_univ, true_and]
      exact ⟨fun h i ↦ congrFun h i, fun h ↦ funext h⟩
    let S : Finset (Fin L → A) := Finset.univ.filter fun w ↦
      ∀ i : I, w ⟨(i.1 - a).toNat, by
        have hi1 : a ≤ i.1 := I.min'_le i.1 i.2
        have hi2 : i.1 ≤ b := I.le_max' i.1 i.2
        omega⟩ = f i
    have hdisj : (S : Set (Fin L → A)).PairwiseDisjoint
        (fun w ↦ shift a ⁻¹' fullCylinder (List.ofFn w)) := by
      intro w₁ _ w₂ _ hw12
      change Disjoint (shift a ⁻¹' fullCylinder (List.ofFn w₁))
        (shift a ⁻¹' fullCylinder (List.ofFn w₂))
      rw [Set.disjoint_left]
      intro x hx1 hx2
      apply hw12
      funext j
      have h1 := hx1 j.1 (by simp)
      have h2 := hx2 j.1 (by simp)
      simp only [shift_apply, List.getElem_ofFn] at h1 h2
      exact h1.symm.trans h2
    have hpre1' : I.restrict ⁻¹' ({f} : Set (∀ _ : I, A)) =
        ⋃ w ∈ S, shift a ⁻¹' fullCylinder (List.ofFn w) := by
      rw [hpre1]
      ext x
      simp [S]
    rw [hpre1', hpre2, measure_coe_finset_eq_sum_singleton, Finset.sum_filter,
      measure_biUnion_finset hdisj (fun w _ ↦
        (measurableSet_fullCylinder (List.ofFn w)).preimage (continuous_shift a).measurable)]
    simp only [S, Finset.sum_filter]
    let eW : (Fin L → A) ≃ (∀ _ : Finset.Icc a b, A) :=
      { toFun := fun w i ↦ w ⟨(i.1 - a).toNat, by have hi := Finset.mem_Icc.mp i.2; omega⟩
        invFun := fun g j ↦ g ⟨a + (j.1 : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
        left_inv := fun w ↦ by
          funext j
          dsimp only
          congr 1
          apply Fin.ext
          dsimp
          omega
        right_inv := fun g ↦ by
          funext i
          have hi := Finset.mem_Icc.mp i.2
          dsimp only
          congr 1
          apply Subtype.ext
          dsimp
          omega }
    refine Fintype.sum_equiv eW _ _ fun w ↦ ?_
    have hcond : (∀ i : I, w ⟨(i.1 - a).toNat, by
        have hi1 : a ≤ i.1 := I.min'_le i.1 i.2
        have hi2 : i.1 ≤ b := I.le_max' i.1 i.2
        omega⟩ = f i) ↔
        ∀ i : I, eW w ⟨i.1, Finset.mem_Icc.mpr ⟨I.min'_le i.1 i.2, I.le_max' i.1 i.2⟩⟩ = f i := by
      simp [eW]
    by_cases hw : ∀ i : I, w ⟨(i.1 - a).toNat, by
        have hi1 : a ≤ i.1 := I.min'_le i.1 i.2
        have hi2 : i.1 ≤ b := I.le_max' i.1 i.2
        omega⟩ = f i
    · simp only [hw, hcond.mp hw]
      rw [intervalLaw_apply_singleton hπ hab]
      have hsh := hν_inv.shift_invariant_int a
        (fullCylinder (List.ofFn w)) (measurableSet_fullCylinder _)
      have hν_val : ν (shift a ⁻¹' fullCylinder (List.ofFn w)) =
          ENNReal.ofReal (ν.real (fullCylinder (List.ofFn w))) := by
        rw [hsh, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top ν _)]
      rw [hν_val, hν_cyl (List.ofFn w)]
      congr 2
      congr 1
      have hlen_eq :
          (List.ofFn w).length =
          (List.ofFn fun j : Fin (b - a + 1).toNat ↦
            (eW w) ⟨a + (j.1 : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩).length := by
        rw [List.length_ofFn, List.length_ofFn]
      refine List.ext_getElem hlen_eq fun j hj₁ hj₂ ↦ ?_
      simp only [List.getElem_ofFn, eW]
      congr 1
      apply Fin.ext
      dsimp
      omega
    · simp only [hw, mt hcond.mpr hw, ↓reduceIte]
  · have hI_emp : I = ∅ := Finset.not_nonempty_iff_eq_empty.mp hI
    subst hI_emp
    have := hP_prob ∅
    have : IsProbabilityMeasure (ν.map (∅ : Finset ℤ).restrict) := by
      refine ⟨?_⟩
      rw [Measure.map_apply (Finset.measurable_restrict ∅) MeasurableSet.univ, Set.preimage_univ]
      exact measure_univ
    have hsub : Subsingleton (∀ _ : (∅ : Finset ℤ), A) :=
      ⟨fun f g ↦ funext fun i ↦ False.elim (Finset.notMem_empty i.1 i.2)⟩
    refine Measure.ext fun S _ ↦ ?_
    rcases Set.eq_empty_or_nonempty S with rfl | ⟨x₀, hx₀⟩
    · simp
    · have hSuniv : S = Set.univ :=
        Set.eq_univ_of_forall fun x ↦ Subsingleton.elim x x₀ ▸ hx₀
      rw [hSuniv, measure_univ, measure_univ]

omit [SecondCountableTopology A] in
/-- **Kolmogorov extension on a subshift `X`**: if `π : A* → ℝ` satisfies `(2.1)`–`(2.3)`,
`π ≥ 0`, and `π(w) = 0` for all `w ∉ ℒ(X)`, then there exists a shift-invariant probability
measure `μ` on `X` such that `μ̂ = π`. -/
theorem exists_shiftInvariantMeasure_subshift (X : Subshift A ℤ) {π : List A → ℝ}
    (hπ : WordMeasureConditions π) (hsupp : ∀ w : List A, w ∉ subshiftLang X → π w = 0) :
    ∃ μ : Measure X, IsShiftInvariantMeasure X μ ∧ ∀ w : List A, wordMeasure μ w = π w := by
  obtain ⟨μ₀, ⟨hμ₀_inv, hμ₀_cyl⟩, _⟩ := exists_unique_shiftInvariantMeasure_full hπ
  have := hμ₀_inv.isProbability
  have hnull : μ₀ (X : Set (ℤ → A))ᶜ = 0 := by
    have hcov : (X : Set (ℤ → A))ᶜ ⊆
        ⋃ (k : ℕ) (w : Fin (2 * k + 1) → A)
          (_ : List.ofFn w ∉ subshiftLang X),
          shift (-(k : ℤ)) ⁻¹' fullCylinder (List.ofFn w) := by
      intro x hx
      by_contra hnot
      simp only [Set.mem_iUnion, exists_prop, not_exists, not_and] at hnot
      have hcls : x ∈ closure (X : Set (ℤ → A)) := by
        rw [mem_closure_iff]
        intro U hU hxU
        rw [isOpen_pi_iff] at hU
        obtain ⟨I, u, hxu, hsub⟩ := hU x hxU
        let k : ℕ := I.sup Int.natAbs
        let w : Fin (2 * k + 1) → A := fun j ↦ x (-(k : ℤ) + (j.1 : ℤ))
        have hmem_lang : List.ofFn w ∈ subshiftLang X := by
          by_contra hnot_lang
          apply hnot k w hnot_lang
          intro j hj
          simp only [List.length_ofFn] at hj
          simp only [shift_apply, List.getElem_ofFn, w]
        obtain ⟨y, hy⟩ := hmem_lang
        refine ⟨(X.restrictShift (k : ℤ) y).1, hsub ?_, (X.restrictShift (k : ℤ) y).2⟩
        intro i hi
        have hle : i.natAbs ≤ k := Finset.le_sup (f := Int.natAbs) hi
        let j : Fin (2 * k + 1) := ⟨(i + (k : ℤ)).toNat, by omega⟩
        have hyj := hy j.1 (by simp; omega)
        simp only [List.getElem_ofFn, w] at hyj
        have hcast1 : ((j.1 : ℕ) : ℤ) = i + (k : ℤ) := by
          dsimp [j]
          omega
        have hcast2 : -(k : ℤ) + (j.1 : ℤ) = i := by omega
        have heq : (X.restrictShift (k : ℤ) y).1 i = x i := by
          simp only [Subshift.coe_restrictShift, shift_apply]
          have : (k : ℤ) + i = (j.1 : ℤ) := by omega
          rw [this, hyj, hcast2]
        rw [heq]
        exact (hxu i hi).2
      change x ∈ closure X.carrier at hcls
      rw [X.isClosed.closure_eq] at hcls
      exact hx hcls
    refine measure_mono_null hcov ?_
    refine measure_iUnion_null fun k ↦ ?_
    refine measure_iUnion_null fun w ↦ ?_
    refine measure_iUnion_null fun hw ↦ ?_
    have hsh := hμ₀_inv.shift_invariant_int (-(k : ℤ))
      (fullCylinder (List.ofFn w)) (measurableSet_fullCylinder _)
    have hzero : μ₀.real (fullCylinder (List.ofFn w)) = 0 := by
      rw [hμ₀_cyl, hsupp _ hw]
    have hμ₀_zero : μ₀ (fullCylinder (List.ofFn w)) = 0 := by
      rw [measureReal_def] at hzero
      exact (ENNReal.toReal_eq_zero_iff _).mp hzero |>.resolve_right (measure_ne_top μ₀ _)
    exact hsh.trans hμ₀_zero
  let emb : MeasurableEmbedding (Subtype.val : X → (ℤ → A)) :=
    MeasurableEmbedding.subtype_coe X.isClosed.measurableSet
  let μ : Measure X := μ₀.comap Subtype.val
  have hmap : μ.map Subtype.val = μ₀ := by
    ext U hU
    rw [Measure.map_apply emb.measurable hU, emb.comap_apply]
    have hinter : Subtype.val '' (Subtype.val ⁻¹' U : Set X) = U ∩ (X : Set (ℤ → A)) := by
      ext x
      simp [and_comm]
    rw [hinter]
    have hdiff : μ₀ (U \ X.carrier) = 0 :=
      measure_mono_null (fun _ hx ↦ hx.2) hnull
    have hsum := measure_inter_add_sdiff U X.isClosed.measurableSet (μ := μ₀)
    rw [hdiff, add_zero] at hsum
    exact hsum
  have hμ_prob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    have h1 : (μ.map Subtype.val) Set.univ = 1 := by
      rw [hmap, measure_univ]
    rw [Measure.map_apply emb.measurable MeasurableSet.univ, Set.preimage_univ] at h1
    exact h1
  have hμ_inv : IsShiftInvariantMeasure X μ := by
    refine ⟨hμ_prob, fun U hU ↦ ?_⟩
    have h1 := hμ₀_inv.shift_invariant (Subtype.val '' U) (emb.measurableSet_image.mpr hU)
    have hpre : shift (1 : ℤ) ⁻¹' (Subtype.val '' U) =
        Subtype.val '' (X.restrictShift 1 ⁻¹' U) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_image, Subtype.exists]
      constructor
      · rintro ⟨y, hyX, hyU, hxeq⟩
        have hx_in : x ∈ X := by
          have : shift (-1 : ℤ) (shift (1 : ℤ) x) = x := by
            ext i
            simp only [shift_apply]
            congr 1
            omega
          rw [← this]
          have hy_eq : shift 1 x = y := hxeq.symm
          exact hy_eq ▸ X.mapsTo (-1) hyX
        refine ⟨x, hx_in, ?_, rfl⟩
        have hsub : X.restrictShift 1 ⟨x, hx_in⟩ = ⟨shift 1 x, by
          have hy_eq : shift 1 x = y := hxeq.symm
          exact hy_eq ▸ hyX⟩ := rfl
        rw [hsub]
        convert hyU using 1
        exact Subtype.ext hxeq.symm
      · rintro ⟨y, hyX, hyU, rfl⟩
        exact ⟨(X.restrictShift 1 ⟨y, hyX⟩).1, (X.restrictShift 1 ⟨y, hyX⟩).2, hyU, rfl⟩
    rw [hpre] at h1
    rw [emb.comap_apply, emb.comap_apply]
    exact h1
  refine ⟨μ, hμ_inv, fun w ↦ ?_⟩
  rw [wordMeasure, measureReal_def, subshiftCylinder, emb.comap_apply]
  have hsub : Subtype.val '' (Subtype.val ⁻¹' fullCylinder w : Set X) =
      fullCylinder w ∩ (X : Set (ℤ → A)) := by
    ext x
    simp [and_comm]
  have hinter : μ₀ (fullCylinder w ∩ (X : Set (ℤ → A))) = μ₀ (fullCylinder w) := by
    have hdiff : μ₀ (fullCylinder w \ X.carrier) = 0 :=
      measure_mono_null (fun _ hx ↦ hx.2) hnull
    have hsum := measure_inter_add_sdiff (fullCylinder w) X.isClosed.measurableSet (μ := μ₀)
    rw [hdiff, add_zero] at hsum
    exact hsum
  rw [hsub, hinter, ← measureReal_def]
  exact hμ₀_cyl w

omit [SecondCountableTopology A] in
/-- **Kolmogorov extension on a subshift `X` (with uniqueness, Section 2)**: if `π : A* → ℝ`
satisfies `(2.1)`–`(2.3)`, `π ≥ 0`, and `π(w) = 0` for all `w ∉ ℒ(X)`, then there exists a
unique shift-invariant probability measure `μ` on `X` such that `μ̂ = π`. -/
theorem exists_unique_shiftInvariantMeasure_subshift (X : Subshift A ℤ) {π : List A → ℝ}
    (hπ : WordMeasureConditions π) (hsupp : ∀ w : List A, w ∉ subshiftLang X → π w = 0) :
    ∃! μ : Measure X, IsShiftInvariantMeasure X μ ∧ ∀ w : List A, wordMeasure μ w = π w := by
  obtain ⟨μ, hμ_inv, hμ_word⟩ := exists_shiftInvariantMeasure_subshift X hπ hsupp
  refine ⟨μ, ⟨hμ_inv, hμ_word⟩, fun ν ⟨hν_inv, hν_word⟩ ↦ ?_⟩
  obtain ⟨_, _, huniq⟩ := exists_unique_shiftInvariantMeasure_full hπ
  let emb : MeasurableEmbedding (Subtype.val : X → (ℤ → A)) :=
    MeasurableEmbedding.subtype_coe X.isClosed.measurableSet
  have hfull_eq : ∀ (ρ : Measure X), IsShiftInvariantMeasure X ρ →
      (∀ w : List A, wordMeasure ρ w = π w) → ρ.map Subtype.val = _ := fun ρ hρ hρ_w ↦ by
    refine huniq _ ⟨⟨?_, fun U hU ↦ ?_⟩, fun w ↦ ?_⟩
    · have := hρ.isProbability
      refine ⟨?_⟩
      rw [Measure.map_apply continuous_subtype_val.measurable MeasurableSet.univ, Set.preimage_univ]
      exact measure_univ
    · have hinv := hρ.shift_invariant (Subtype.val ⁻¹' U)
        (hU.preimage continuous_subtype_val.measurable)
      rw [Measure.map_apply continuous_subtype_val.measurable ((continuous_shift 1).measurable hU),
        Measure.map_apply continuous_subtype_val.measurable hU]
      exact hinv
    · rw [measureReal_def,
        Measure.map_apply continuous_subtype_val.measurable (measurableSet_fullCylinder w),
        ← measureReal_def]
      exact hρ_w w
  exact emb.map_injective ((hfull_eq ν hν_inv hν_word).trans (hfull_eq μ hμ_inv hμ_word).symm)

end KolmogorovReconstruction

end Papers.arxiv_2604_11212
