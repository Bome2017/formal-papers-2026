module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Ali Khan, Arthur Paul Pedersen, Maxwell
   B. Stinchcombe, "Almost-Uniform Bayesian Convergence to the Truth Is Not Characterized by
   Countable Additivity on Conditional Hitting Times", arXiv:2609.20683,
   https://arxiv.org/abs/2609.20683. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Constructions.CylinderDifferentiation
public import PaperLib.MeasureTheory.Measure.FinitelyAdditive.Charge
public import PaperLib.MeasureTheory.Measure.FinitelyAdditive.Integral
public import PaperLib.Order.Filter.BoundedUltralimit
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Probability.Process.Filtration
public import TauCeti.Topology.Instances.CantorSpace

import Mathlib.Data.Fintype.Pi

/-!
# Finitely Additive Posteriors on Cantor Space: Finite Information and Probability Charges

Formalizes the foundational objects on Cantor space `ℕ → Bool` equipped with its product topology
and Borel $\sigma$-algebra under standard Lean axioms: the finite-information $\sigma$-algebras
`MeasureTheory.cylinderMeasurableSpace Bool n` and filtration
`MeasureTheory.cylinderFiltration Bool`, finitely additive probability charges, the positivity
condition on nonempty cylinders, elementary time-$n$ posteriors, and free ultrafilters on `ℕ`
(`Ultrafilter.IsFree`).

## Main declarations

- `prefixWord`, `cylinderUnion`, `cylinderMeasurableSpace_eq_comap`,
  `measurableSet_cylinderMeasurableSpace_wordCylinder_iff`,
  `isClopen_of_measurableSet_cylinderMeasurableSpace`, `finite_cylinderMeasurableSpace`,
  `isClopen_lt_of_const_on_cylinder`, `isClopen_le_of_const_on_cylinder`: finite-information
  $\sigma$-algebras and clopenness on Cantor space.
- `IsProbabilityCharge`, `IsMerelyFinitelyAdditive`, `HasPositiveCylinders`, `posterior`,
  `posterior_const_on_cylinder`, `posterior_mem_Icc`, `posterior_compl`, `posterior_ofMeasure`:
  finitely additive probability functions and elementary posteriors.
- `isFree_iff_singleton_notMem`, `mem_of_cofinite_of_isFree`, `mem_Ici_of_isFree`:
  singleton and cofinite characterizations of `Ultrafilter.IsFree` on `ℕ`.

## Source correspondence

Corresponds to Subsections 2.1–2.2 and  of
`arXiv:2609.20683` (`main.tex`):
- : `measurableSet_cylinderMeasurableSpace_wordCylinder_iff`,
  `isClopen_of_measurableSet_cylinderMeasurableSpace`, `finite_cylinderMeasurableSpace`,
  `isClopen_lt_of_const_on_cylinder`, `isClopen_le_of_const_on_cylinder`.
- , : `HasPositiveCylinders`, `posterior`.
- : `Ultrafilter.IsFree` (upstream), `isFree_iff_singleton_notMem`,
  `mem_of_cofinite_of_isFree`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open PaperLib.MeasureTheory (BoundedCharge)
open scoped ENNReal Function symmDiff

namespace Papers.arxiv_2609_20683

/-! ### 1. Finite-information $\sigma$-algebras and clopenness on Cantor space -/

section FiniteInfo

/-- The prefix word of length `n` extracted from a path `ω : ℕ → Bool`. -/
def prefixWord (n : ℕ) (ω : ℕ → Bool) : List Bool :=
  List.ofFn fun i : Fin n ↦ ω i.1

/-- Length of `prefixWord n ω`. -/
@[simp]
theorem length_prefixWord (n : ℕ) (ω : ℕ → Bool) : (prefixWord n ω).length = n := by
  simp [prefixWord]

/-- Indexing into `prefixWord n ω`. -/
@[simp]
theorem getElem_prefixWord (n : ℕ) (ω : ℕ → Bool) (i : ℕ) (hi : i < (prefixWord n ω).length) :
    (prefixWord n ω)[i] = ω i := by
  simp [prefixWord]

/-- The word cylinder of `prefixWord n ω` coincides with `PiNat.cylinder ω n`. -/
@[simp]
theorem wordCylinder_prefixWord (n : ℕ) (ω : ℕ → Bool) :
    PiNat.wordCylinder (prefixWord n ω) = PiNat.cylinder ω n := by
  ext ω'
  simp only [PiNat.mem_wordCylinder_iff, length_prefixWord, getElem_prefixWord,
    PiNat.mem_cylinder_iff]

/-- Every `PiNat.cylinder ω n` is clopen in `ℕ → Bool`. -/
theorem isClopen_cylinder (ω : ℕ → Bool) (n : ℕ) : IsClopen (PiNat.cylinder ω n) := by
  rw [← wordCylinder_prefixWord]
  exact PiNat.isClopen_wordCylinder _

/-- Every `PiNat.cylinder ω n` is Borel measurable in `ℕ → Bool`. -/
theorem measurableSet_cylinder (ω : ℕ → Bool) (n : ℕ) : MeasurableSet (PiNat.cylinder ω n) :=
  (isClopen_cylinder ω n).isOpen.measurableSet

/-- The union of length-`n` cylinders determined by a set of `Fin n → Bool` prefixes. -/
def cylinderUnion (n : ℕ) (S : Set (Fin n → Bool)) : Set (ℕ → Bool) :=
  ⋃ s ∈ S, PiNat.wordCylinder (List.ofFn s)

/-- Membership in `cylinderUnion n S` depends only on the first `n` coordinates. -/
@[simp]
theorem mem_cylinderUnion_iff {n : ℕ} {S : Set (Fin n → Bool)} {ω : ℕ → Bool} :
    ω ∈ cylinderUnion n S ↔ (fun i : Fin n ↦ ω i.1) ∈ S := by
  simp only [cylinderUnion, mem_iUnion, PiNat.mem_wordCylinder_iff, List.length_ofFn,
    List.getElem_ofFn]
  constructor
  · rintro ⟨s, hs, hω⟩
    have hfun : (fun i : Fin n ↦ ω i.1) = s := funext fun i ↦ hω i.1 i.2
    rwa [hfun]
  · intro hω
    exact ⟨fun i : Fin n ↦ ω i.1, hω, fun _ _ ↦ rfl⟩

/-- `MeasureTheory.cylinderMeasurableSpace Bool n` coincides with the pullback of the discrete
$\sigma$-algebra along the length-`n` prefix projection `ω ↦ (fun i : Fin n ↦ ω i)`. -/
theorem cylinderMeasurableSpace_eq_comap (n : ℕ) :
    cylinderMeasurableSpace Bool n =
      MeasurableSpace.comap (fun ω : ℕ → Bool ↦ fun i : Fin n ↦ ω i.1) ⊤ := by
  apply le_antisymm
  · rw [cylinderMeasurableSpace_def]
    refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨f, rfl⟩
    refine ⟨{f}, trivial, ?_⟩
    ext ω
    simp only [mem_preimage, mem_singleton_iff, PiNat.mem_wordCylinder_iff, List.length_ofFn,
      List.getElem_ofFn, funext_iff, Fin.forall_iff]
  · rintro _ ⟨S, -, rfl⟩
    have hEq : (fun ω : ℕ → Bool ↦ fun i : Fin n ↦ ω i.1) ⁻¹' S = cylinderUnion n S := by
      ext ω; simp
    rw [hEq, cylinderUnion]
    exact (Set.toFinite S).measurableSet_biUnion fun s _ ↦
      measurableSet_wordCylinder_cylinderMeasurableSpace (List.length_ofFn (f := s))

/-- A subset of `ℕ → Bool` belongs to `cylinderMeasurableSpace Bool n` if and only if it is a
union of length-`n` cylinders. -/
theorem measurableSet_cylinderMeasurableSpace_wordCylinder_iff {n : ℕ} {A : Set (ℕ → Bool)} :
    MeasurableSet[cylinderMeasurableSpace Bool n] A ↔
      ∃ W : Set (List Bool), (∀ w ∈ W, w.length = n) ∧ A = ⋃ w ∈ W, PiNat.wordCylinder w := by
  constructor
  · intro hA
    rw [cylinderMeasurableSpace_eq_comap] at hA
    rcases hA with ⟨S, -, rfl⟩
    refine ⟨(List.ofFn : (Fin n → Bool) → List Bool) '' S, ?_, ?_⟩
    · rintro _ ⟨s, -, rfl⟩; simp
    · ext ω
      simp only [mem_preimage, mem_iUnion, mem_image, PiNat.mem_wordCylinder_iff]
      constructor
      · intro hω
        refine ⟨List.ofFn (fun i : Fin n ↦ ω i.1), ⟨fun i : Fin n ↦ ω i.1, hω, rfl⟩, ?_⟩
        intro i hi
        simp
      · rintro ⟨w, ⟨s, hs, rfl⟩, hω⟩
        have : (fun i : Fin n ↦ ω i.1) = s := funext fun i ↦ by
          simpa using hω i.1 (by simp)
        rwa [this]
  · rintro ⟨W, hW, rfl⟩
    have hWfin : W.Finite := by
      have hsub : W ⊆ Set.range (List.ofFn : (Fin n → Bool) → List Bool) := by
        intro w hw
        have hwn : w.length = n := hW w hw
        refine ⟨fun i : Fin n ↦ w[i.1]'(by omega), ?_⟩
        apply List.ext_getElem
        · simp [hwn]
        · intro i hi _; simp
      exact (Set.finite_range _).subset hsub
    exact hWfin.measurableSet_biUnion fun w hw ↦
      measurableSet_wordCylinder_cylinderMeasurableSpace (hW w hw)

/-- Every set in `cylinderMeasurableSpace Bool n` is clopen. -/
theorem isClopen_of_measurableSet_cylinderMeasurableSpace {n : ℕ} {A : Set (ℕ → Bool)}
    (hA : MeasurableSet[cylinderMeasurableSpace Bool n] A) : IsClopen A := by
  rw [cylinderMeasurableSpace_eq_comap] at hA
  rcases hA with ⟨S, -, rfl⟩
  have hEq : (fun ω : ℕ → Bool ↦ fun i : Fin n ↦ ω i.1) ⁻¹' S = cylinderUnion n S := by
    ext ω; simp
  rw [hEq, cylinderUnion]
  exact (Set.toFinite S).isClopen_biUnion fun s _ ↦ PiNat.isClopen_wordCylinder _

/-- The $\sigma$-algebra `cylinderMeasurableSpace Bool n` has only finitely many measurable
sets. -/
theorem finite_cylinderMeasurableSpace (n : ℕ) :
    {A : Set (ℕ → Bool) | MeasurableSet[cylinderMeasurableSpace Bool n] A}.Finite := by
  have hsub : {A : Set (ℕ → Bool) | MeasurableSet[cylinderMeasurableSpace Bool n] A} ⊆
      Set.range (cylinderUnion n) := by
    intro A hA
    rw [cylinderMeasurableSpace_eq_comap] at hA
    rcases hA with ⟨S, -, rfl⟩
    refine ⟨S, ?_⟩
    ext ω; simp
  exact (Set.finite_range _).subset hsub

/-- Any function constant on each length-`n` cylinder is measurable with respect to
`cylinderMeasurableSpace Bool n`. -/
theorem measurable_cylinderMeasurableSpace_of_const_on_cylinder {α : Type*} [MeasurableSpace α]
    {n : ℕ} {g : (ℕ → Bool) → α}
    (hg : ∀ x y : ℕ → Bool, (∀ i < n, x i = y i) → g x = g y) :
    Measurable[cylinderMeasurableSpace Bool n] g := by
  intro s _
  rw [cylinderMeasurableSpace_eq_comap]
  refine ⟨{t : Fin n → Bool | g (PiNat.prependWord (List.ofFn t) (fun _ ↦ false)) ∈ s},
    trivial, ?_⟩
  ext ω
  simp only [mem_preimage, mem_ofPred_eq]
  have hEq : g (PiNat.prependWord (List.ofFn fun i : Fin n ↦ ω i.1) (fun _ ↦ false)) = g ω := by
    refine hg _ _ fun i hi ↦ ?_
    rw [PiNat.prependWord_apply_of_lt (by simpa)]
    simp
  rw [hEq]

/-- If `g : (ℕ → Bool) → ℝ` is constant on each length-`n` cylinder, then `{ω | c < g ω}` is
`cylinderMeasurableSpace Bool n`-measurable and clopen. -/
theorem isClopen_lt_of_const_on_cylinder {n : ℕ} {g : (ℕ → Bool) → ℝ}
    (hg : ∀ x y : ℕ → Bool, (∀ i < n, x i = y i) → g x = g y) (c : ℝ) :
    IsClopen {ω : ℕ → Bool | c < g ω} :=
  isClopen_of_measurableSet_cylinderMeasurableSpace
    (measurable_cylinderMeasurableSpace_of_const_on_cylinder hg measurableSet_Ioi)

/-- If `g : (ℕ → Bool) → ℝ` is constant on each length-`n` cylinder, then `{ω | c ≤ g ω}` is
`cylinderMeasurableSpace Bool n`-measurable and clopen. -/
theorem isClopen_le_of_const_on_cylinder {n : ℕ} {g : (ℕ → Bool) → ℝ}
    (hg : ∀ x y : ℕ → Bool, (∀ i < n, x i = y i) → g x = g y) (c : ℝ) :
    IsClopen {ω : ℕ → Bool | c ≤ g ω} :=
  isClopen_of_measurableSet_cylinderMeasurableSpace
    (measurable_cylinderMeasurableSpace_of_const_on_cylinder hg measurableSet_Ici)

end FiniteInfo

/-! ### 2. Probability functions, positivity on cylinders, and posteriors -/

section ProbabilityCharges

/-- A finitely additive probability function on the Borel $\sigma$-algebra of Cantor space:
a nonnegative `BoundedCharge (ℕ → Bool)` with total mass `1`. -/
def IsProbabilityCharge (P : BoundedCharge (ℕ → Bool)) : Prop :=
  0 ≤ P ∧ P Set.univ = 1

/-- Unfolding lemma for `IsProbabilityCharge`. -/
theorem isProbabilityCharge_iff {P : BoundedCharge (ℕ → Bool)} :
    IsProbabilityCharge P ↔ 0 ≤ P ∧ P Set.univ = 1 := Iff.rfl

/-- A probability charge takes values in `[0, 1]` on every set. -/
theorem apply_mem_Icc_of_isProbabilityCharge {P : BoundedCharge (ℕ → Bool)}
    (hP : IsProbabilityCharge P) (A : Set (ℕ → Bool)) : P A ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨P.nonneg_apply hP.1 A, hP.2 ▸ P.apply_le_univ_of_nonneg hP.1 A⟩

/-- Monotonicity of a probability charge on measurable sets. -/
theorem mono_of_isProbabilityCharge {P : BoundedCharge (ℕ → Bool)} (hP : IsProbabilityCharge P)
    {A B : Set (ℕ → Bool)} (hA : MeasurableSet A) (hB : MeasurableSet B) (hAB : A ⊆ B) :
    P A ≤ P B :=
  P.mono_of_nonneg hP.1 hA hB hAB

/-- Finite subadditivity of a probability charge on two measurable sets. -/
theorem apply_union_le_of_isProbabilityCharge {P : BoundedCharge (ℕ → Bool)}
    (hP : IsProbabilityCharge P) {A B : Set (ℕ → Bool)}
    (hA : MeasurableSet A) (hB : MeasurableSet B) : P (A ∪ B) ≤ P A + P B := by
  have h := P.apply_union_add_inter hA hB
  have h0 := P.nonneg_apply hP.1 (A ∩ B)
  linarith

/-- Complement formula `P Aᶜ = 1 - P A` for a measurable set `A` and probability charge `P`. -/
theorem apply_compl_of_isProbabilityCharge {P : BoundedCharge (ℕ → Bool)}
    (hP : IsProbabilityCharge P) {A : Set (ℕ → Bool)} (hA : MeasurableSet A) :
    P Aᶜ = 1 - P A := by
  rw [P.apply_compl hA, hP.2]

/-- Triangle inequality for symmetric difference under a probability charge. -/
theorem apply_symmDiff_le_add {P : BoundedCharge (ℕ → Bool)} (hP : IsProbabilityCharge P)
    {A B C : Set (ℕ → Bool)} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hC : MeasurableSet C) : P (A ∆ C) ≤ P (A ∆ B) + P (B ∆ C) := by
  have hsub : A ∆ C ⊆ (A ∆ B) ∪ (B ∆ C) := by
    intro x hx
    rcases hx with ⟨hxA, hxC⟩ | ⟨hxC, hxA⟩
    · by_cases hxB : x ∈ B
      · exact Or.inr (Or.inl ⟨hxB, hxC⟩)
      · exact Or.inl (Or.inl ⟨hxA, hxB⟩)
    · by_cases hxB : x ∈ B
      · exact Or.inl (Or.inr ⟨hxB, hxA⟩)
      · exact Or.inr (Or.inr ⟨hxC, hxB⟩)
  exact (mono_of_isProbabilityCharge hP (hA.symmDiff hC)
      ((hA.symmDiff hB).union (hB.symmDiff hC)) hsub).trans
    (apply_union_le_of_isProbabilityCharge hP (hA.symmDiff hB) (hB.symmDiff hC))

/-- A convex combination of two probability charges is a probability charge. -/
theorem isProbabilityCharge_convex {P Q : BoundedCharge (ℕ → Bool)} {α : ℝ}
    (hP : IsProbabilityCharge P) (hQ : IsProbabilityCharge Q)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    IsProbabilityCharge (α • P + (1 - α) • Q) := by
  refine ⟨fun s hs ↦ ?_, ?_⟩
  · change 0 ≤ α * P s + (1 - α) * Q s
    exact add_nonneg (mul_nonneg hα0 (P.nonneg_apply hP.1 s))
      (mul_nonneg (sub_nonneg.2 hα1) (Q.nonneg_apply hQ.1 s))
  · change α * P Set.univ + (1 - α) * Q Set.univ = 1
    rw [hP.2, hQ.2]; ring

/-- `BoundedCharge.ofMeasure μ` is a probability charge whenever `μ` is a probability measure. -/
theorem isProbabilityCharge_ofMeasure (μ : Measure (ℕ → Bool)) [IsProbabilityMeasure μ] :
    IsProbabilityCharge (BoundedCharge.ofMeasure μ) := by
  refine ⟨BoundedCharge.ofMeasure_nonneg μ, ?_⟩
  rw [BoundedCharge.ofMeasure_apply μ MeasurableSet.univ, measureReal_def, measure_univ,
    ENNReal.toReal_one]

/-- A probability charge is merely finitely additive if it is a probability charge and not
countably additive. -/
def IsMerelyFinitelyAdditive (P : BoundedCharge (ℕ → Bool)) : Prop :=
  IsProbabilityCharge P ∧ ¬ P.IsCountablyAdditive

/-- Unfolding lemma for `IsMerelyFinitelyAdditive`. -/
theorem isMerelyFinitelyAdditive_iff {P : BoundedCharge (ℕ → Bool)} :
    IsMerelyFinitelyAdditive P ↔ IsProbabilityCharge P ∧ ¬ P.IsCountablyAdditive := Iff.rfl

/-- Positivity on all nonempty cylinders: `P ([ω ↾ n]) > 0` for all `ω` and `n`. -/
def HasPositiveCylinders (P : BoundedCharge (ℕ → Bool)) : Prop :=
  ∀ (ω : ℕ → Bool) (n : ℕ), 0 < P (PiNat.cylinder ω n)

/-- Unfolding lemma for `HasPositiveCylinders`. -/
theorem hasPositiveCylinders_iff {P : BoundedCharge (ℕ → Bool)} :
    HasPositiveCylinders P ↔ ∀ (ω : ℕ → Bool) (n : ℕ), 0 < P (PiNat.cylinder ω n) := Iff.rfl

/-- For a probability charge, positivity for all `n : ℕ` is equivalent to positivity for all
`n ≥ 1`. -/
theorem hasPositiveCylinders_iff_pos {P : BoundedCharge (ℕ → Bool)} (hP : IsProbabilityCharge P) :
    HasPositiveCylinders P ↔ ∀ (ω : ℕ → Bool) (n : ℕ), 1 ≤ n → 0 < P (PiNat.cylinder ω n) := by
  refine ⟨fun h ω n _ ↦ h ω n, fun h ω n ↦ ?_⟩
  cases n with
  | zero => rw [PiNat.cylinder_zero, hP.2]; norm_num
  | succ m => exact h ω (m + 1) (Nat.succ_pos m)

/-- Positivity on all cylinders `PiNat.cylinder ω n` is equivalent to positivity on all word
cylinders `PiNat.wordCylinder w`. -/
theorem hasPositiveCylinders_iff_wordCylinder {P : BoundedCharge (ℕ → Bool)} :
    HasPositiveCylinders P ↔ ∀ w : List Bool, 0 < P (PiNat.wordCylinder w) := by
  constructor
  · intro h w
    rw [← PiNat.cylinder_prependWord_length w (fun _ ↦ false)]
    exact h _ _
  · intro h ω n
    rw [← wordCylinder_prefixWord]
    exact h _

/-- The time-`n` elementary posterior probability `P_n(A)(ω) = P(A ∩ [ω ↾ n]) / P([ω ↾ n])`. -/
noncomputable def posterior (P : BoundedCharge (ℕ → Bool)) (A : Set (ℕ → Bool)) (n : ℕ)
    (ω : ℕ → Bool) : ℝ :=
  P (A ∩ PiNat.cylinder ω n) / P (PiNat.cylinder ω n)

/-- Definitional expansion of `posterior`. -/
theorem posterior_def (P : BoundedCharge (ℕ → Bool)) (A : Set (ℕ → Bool)) (n : ℕ)
    (ω : ℕ → Bool) :
    posterior P A n ω = P (A ∩ PiNat.cylinder ω n) / P (PiNat.cylinder ω n) := rfl

/-- The time-`n` posterior `posterior P A n` is constant on each length-`n` cylinder. -/
theorem posterior_const_on_cylinder (P : BoundedCharge (ℕ → Bool)) (A : Set (ℕ → Bool)) (n : ℕ)
    {x y : ℕ → Bool} (hxy : ∀ i < n, x i = y i) :
    posterior P A n x = posterior P A n y := by
  have hcyl : PiNat.cylinder x n = PiNat.cylinder y n := by
    apply (PiNat.mem_cylinder_iff_eq).1
    exact PiNat.mem_cylinder_iff.2 hxy
  simp only [posterior_def, hcyl]

/-- The time-`n` posterior is measurable with respect to `cylinderMeasurableSpace Bool n`. -/
theorem measurable_posterior_cylinderMeasurableSpace (P : BoundedCharge (ℕ → Bool))
    (A : Set (ℕ → Bool)) (n : ℕ) :
    Measurable[cylinderMeasurableSpace Bool n] (posterior P A n) :=
  measurable_cylinderMeasurableSpace_of_const_on_cylinder fun _ _ h ↦
    posterior_const_on_cylinder P A n h

/-- The time-`n` posterior is Borel measurable. -/
theorem measurable_posterior (P : BoundedCharge (ℕ → Bool)) (A : Set (ℕ → Bool)) (n : ℕ) :
    Measurable (posterior P A n) :=
  (measurable_posterior_cylinderMeasurableSpace P A n).mono (cylinderMeasurableSpace_le n) le_rfl

/-- Under a probability charge, `posterior P A n ω ∈ [0, 1]` for every measurable `A`. -/
theorem posterior_mem_Icc {P : BoundedCharge (ℕ → Bool)} (hP : IsProbabilityCharge P)
    {A : Set (ℕ → Bool)} (hA : MeasurableSet A) (n : ℕ) (ω : ℕ → Bool) :
    posterior P A n ω ∈ Set.Icc (0 : ℝ) 1 := by
  rw [posterior_def]
  have hnum0 : 0 ≤ P (A ∩ PiNat.cylinder ω n) := P.nonneg_apply hP.1 _
  have hden0 : 0 ≤ P (PiNat.cylinder ω n) := P.nonneg_apply hP.1 _
  refine ⟨div_nonneg hnum0 hden0, ?_⟩
  rcases hden0.eq_or_lt with h0 | hpos
  · rw [← h0, div_zero]; exact zero_le_one
  · rw [div_le_one hpos]
    exact mono_of_isProbabilityCharge hP (hA.inter (measurableSet_cylinder ω n))
      (measurableSet_cylinder ω n) inter_subset_right

/-- Complement identity `P_n(Aᶜ)(ω) = 1 - P_n(A)(ω)` when `P ([ω ↾ n]) > 0`. -/
theorem posterior_compl {P : BoundedCharge (ℕ → Bool)}
    (hpos : HasPositiveCylinders P) {A : Set (ℕ → Bool)} (hA : MeasurableSet A)
    (n : ℕ) (ω : ℕ → Bool) :
    posterior P Aᶜ n ω = 1 - posterior P A n ω := by
  have hcyl := measurableSet_cylinder ω n
  have hden : P (PiNat.cylinder ω n) ≠ 0 := (hpos ω n).ne'
  have hdisj : Disjoint (A ∩ PiNat.cylinder ω n) (Aᶜ ∩ PiNat.cylinder ω n) :=
    disjoint_compl_right.mono inter_subset_left inter_subset_left
  have hunion : (A ∩ PiNat.cylinder ω n) ∪ (Aᶜ ∩ PiNat.cylinder ω n) = PiNat.cylinder ω n := by
    rw [← union_inter_distrib_right, union_compl_self, univ_inter]
  have hsum :
      P (A ∩ PiNat.cylinder ω n) + P (Aᶜ ∩ PiNat.cylinder ω n) = P (PiNat.cylinder ω n) := by
    rw [← P.apply_union (hA.inter hcyl) (hA.compl.inter hcyl) hdisj, hunion]
  simp only [posterior_def]
  field_simp [hden]
  linarith

/-- For a probability measure `μ`, the posterior of `BoundedCharge.ofMeasure μ` equals the
elementary conditional ratio `μ.real (A ∩ [ω ↾ n]) / μ.real ([ω ↾ n])`. -/
theorem posterior_ofMeasure (μ : Measure (ℕ → Bool)) [IsProbabilityMeasure μ]
    {A : Set (ℕ → Bool)} (hA : MeasurableSet A) (n : ℕ) (ω : ℕ → Bool) :
    posterior (BoundedCharge.ofMeasure μ) A n ω =
      μ.real (A ∩ PiNat.cylinder ω n) / μ.real (PiNat.cylinder ω n) := by
  rw [posterior_def, BoundedCharge.ofMeasure_apply μ (hA.inter (measurableSet_cylinder ω n)),
    BoundedCharge.ofMeasure_apply μ (measurableSet_cylinder ω n)]

end ProbabilityCharges

/-! ### 3. Free ultrafilters on `ℕ` -/

section FreeUltrafilter

/-- An ultrafilter on `ℕ` is free (`Ultrafilter.IsFree`) if and only if it contains no singleton. -/
theorem isFree_iff_singleton_notMem {U : Ultrafilter ℕ} :
    U.IsFree ↔ ∀ n : ℕ, ({n} : Set ℕ) ∉ U := by
  rw [Ultrafilter.isFree_iff_notMem_of_finite]
  refine ⟨fun h n ↦ h {n} (Set.finite_singleton n), fun h S hS hmem ↦ ?_⟩
  induction S, hS using Set.Finite.induction_on with
  | empty => exact U.empty_notMem hmem
  | @insert a s _ _ ih =>
    have hdisj : insert a s = {a} ∪ s := rfl
    rw [hdisj, Ultrafilter.union_mem_iff] at hmem
    rcases hmem with ha | hs
    · exact h a ha
    · exact ih hs

/-- A free ultrafilter contains every cofinite subset of `ℕ`. -/
theorem mem_of_cofinite_of_isFree {U : Ultrafilter ℕ} (hU : U.IsFree)
    {X : Set ℕ} (hX : Xᶜ.Finite) : X ∈ U :=
  ((Ultrafilter.isFree_iff U).1 hU) (Filter.mem_cofinite.2 hX)

/-- A free ultrafilter contains every tail `{k | n ≤ k}`. -/
theorem mem_Ici_of_isFree {U : Ultrafilter ℕ} (hU : U.IsFree) (n : ℕ) :
    {k : ℕ | n ≤ k} ∈ U := by
  refine mem_of_cofinite_of_isFree hU ?_
  have hEq : ({k : ℕ | n ≤ k} : Set ℕ)ᶜ = {k : ℕ | k < n} := by ext k; simp
  rw [hEq]
  exact Set.finite_lt_nat n

end FreeUltrafilter

end Papers.arxiv_2609_20683
