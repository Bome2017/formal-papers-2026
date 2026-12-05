module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Su Gao, Steve Jackson, "On regulated
   partitions", arXiv:2603.04693 (arXiv:2603.04693v1), https://arxiv.org/abs/2603.04693v1. Original
   paper copyright (c) 2026 Su Gao, Steve Jackson, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of CC BY
   4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2603_04693.Defs
public import PaperLib.SetTheory.Descriptive.ClopenMarker
public import PaperLib.SetTheory.Descriptive.MarkerRegions
public import PaperLib.SetTheory.Descriptive.HyperfiniteEquivalence
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

import Mathlib.Tactic.Linarith

/-!
# Clopen and Borel Markers and Orthogonal Box Layering

This module formalizes the marker prerequisites of Section 6 of Su Gao and Steve Jackson,
*On regulated partitions* (`arXiv:2603.04693v1`), together with their Borel counterparts for
arbitrary free Borel $\mathbb{Z}^n$-actions on Polish spaces and the finitary orthogonal box
layering used to construct regulated partitions. All results hold under standard Lean axioms.

## Main declarations

- Shift-invariant Boolean algebras and region-map partition builders:
  `Papers.arxiv_2603_04693.IsShiftClosed`,
  `Papers.arxiv_2603_04693.rectShift`,
  `Papers.arxiv_2603_04693.isActionRegulatedPartition_of_regionMap`.
- Clopen and Borel markers:
  `Papers.arxiv_2603_04693.exists_clopen_regulated_partition_sideLen`,
  `Papers.arxiv_2603_04693.IsActionSeparated`,
  `Papers.arxiv_2603_04693.IsActionCovering`,
  `Papers.arxiv_2603_04693.exists_clopen_marker_real`,
  `Papers.arxiv_2603_04693.exists_clopen_submarker`,
  `Papers.arxiv_2603_04693.exists_borel_marker`,
  `Papers.arxiv_2603_04693.exists_borel_submarker`.
- Orthogonal adjusted box layering:
  `Papers.arxiv_2603_04693.adjMargin`,
  `Papers.arxiv_2603_04693.adjRadius`,
  `Papers.arxiv_2603_04693.IsFaceSeparated`,
  `Papers.arxiv_2603_04693.exists_orthogonal_box_layers`.

## Source correspondence

- `RegulatedPartitions20260304.tex` (`arXiv:2603.04693v1`),
  Section 6: `\label{crp}`, and the marker layering and orthogonal box adjustment.
-/

public section

namespace Papers.arxiv_2603_04693

open Set
open Combinatorics.Grid (GenIntRect gridBox stdBasisVec)
open Descriptive (addFreePart freeShift intVecSupNorm intVecSupDist supBallFinset)

/-! ### 1. Shift-Closed Set Families and Region-Map Partition Builders -/

section ShiftClosedAndRegions

/-- A family `ℱ` of subsets of `X` is shift-closed for a $\mathbb{Z}^n$-action if it is a Boolean
algebra closed under preimages by all group shifts `g +ᵥ ·`. -/
def IsShiftClosed (n : ℕ) {X : Type*} [AddAction (Fin n → ℤ) X] (ℱ : Set (Set X)) : Prop :=
  ∅ ∈ ℱ ∧ Set.univ ∈ ℱ ∧ (∀ ⦃s : Set X⦄, s ∈ ℱ → sᶜ ∈ ℱ) ∧
  (∀ ⦃s t : Set X⦄, s ∈ ℱ → t ∈ ℱ → s ∩ t ∈ ℱ) ∧
  (∀ (g : Fin n → ℤ) ⦃s : Set X⦄, s ∈ ℱ → (fun x : X ↦ g +ᵥ x) ⁻¹' s ∈ ℱ)

lemma isShiftClosed_def (n : ℕ) {X : Type*} [AddAction (Fin n → ℤ) X] (ℱ : Set (Set X)) :
    IsShiftClosed n ℱ =
      (∅ ∈ ℱ ∧ Set.univ ∈ ℱ ∧ (∀ ⦃s : Set X⦄, s ∈ ℱ → sᶜ ∈ ℱ) ∧
        (∀ ⦃s t : Set X⦄, s ∈ ℱ → t ∈ ℱ → s ∩ t ∈ ℱ) ∧
        (∀ (g : Fin n → ℤ) ⦃s : Set X⦄, s ∈ ℱ → (fun x : X ↦ g +ᵥ x) ⁻¹' s ∈ ℱ)) := by
  rfl

lemma isShiftClosed_isClopen {n : ℕ} {X : Type*} [TopologicalSpace X] [AddAction (Fin n → ℤ) X]
    (hcont : IsContinuousAddAction n X) :
    IsShiftClosed n {s : Set X | IsClopen s} := by
  rw [isContinuousAddAction_def] at hcont
  exact ⟨isClopen_empty, isClopen_univ, fun _ hs ↦ hs.compl, fun _ _ hs ht ↦ hs.inter ht,
    fun g _ hs ↦ hs.preimage (hcont g)⟩

lemma isShiftClosed_measurableSet {n : ℕ} {X : Type*} [MeasurableSpace X]
    [AddAction (Fin n → ℤ) X] (hborel : IsBorelAddAction n X) :
    IsShiftClosed n {s : Set X | MeasurableSet s} := by
  rw [isBorelAddAction_def] at hborel
  exact ⟨MeasurableSet.empty, MeasurableSet.univ, fun _ hs ↦ hs.compl, fun _ _ hs ht ↦ hs.inter ht,
    fun g _ hs ↦ hs.preimage (hborel g)⟩

lemma IsShiftClosed.union_mem {n : ℕ} {X : Type*} [AddAction (Fin n → ℤ) X] {ℱ : Set (Set X)}
    (hℱ : IsShiftClosed n ℱ) {s t : Set X} (hs : s ∈ ℱ) (ht : t ∈ ℱ) :
    s ∪ t ∈ ℱ := by
  have heq : s ∪ t = (sᶜ ∩ tᶜ)ᶜ := by rw [Set.compl_inter, compl_compl, compl_compl]
  rw [heq]
  exact hℱ.2.2.1 (hℱ.2.2.2.1 (hℱ.2.2.1 hs) (hℱ.2.2.1 ht))

lemma IsShiftClosed.diff_mem {n : ℕ} {X : Type*} [AddAction (Fin n → ℤ) X] {ℱ : Set (Set X)}
    (hℱ : IsShiftClosed n ℱ) {s t : Set X} (hs : s ∈ ℱ) (ht : t ∈ ℱ) :
    s \ t ∈ ℱ :=
  hℱ.2.2.2.1 hs (hℱ.2.2.1 ht)

lemma IsShiftClosed.biUnion_mem {n : ℕ} {X ι : Type*} [AddAction (Fin n → ℤ) X]
    {ℱ : Set (Set X)} (hℱ : IsShiftClosed n ℱ) (I : Finset ι) {f : ι → Set X}
    (hf : ∀ i ∈ I, f i ∈ ℱ) :
    (⋃ i ∈ I, f i) ∈ ℱ := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using hℱ.1
  | @insert a s ha ih =>
    rw [Finset.set_biUnion_insert]
    exact hℱ.union_mem (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

lemma IsShiftClosed.biInter_mem {n : ℕ} {X ι : Type*} [AddAction (Fin n → ℤ) X]
    {ℱ : Set (Set X)} (hℱ : IsShiftClosed n ℱ) (I : Finset ι) {f : ι → Set X}
    (hf : ∀ i ∈ I, f i ∈ ℱ) :
    (⋂ i ∈ I, f i) ∈ ℱ := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using hℱ.2.1
  | @insert a s ha ih =>
    rw [Finset.set_biInter_insert]
    exact hℱ.2.2.2.1 (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Any finitary local rule applied to a finite-valued `ℱ`-measurable map produces a map whose
fibers all lie in `ℱ`. -/
theorem IsShiftClosed.fiber_mem_of_local_rule {n : ℕ} {X α β : Type*} [AddAction (Fin n → ℤ) X]
    {ℱ : Set (Set X)} (hℱ : IsShiftClosed n ℱ) {F : X → α} {S : Finset α}
    (hF_mem : ∀ x : X, F x ∈ S) (hF_fib : ∀ a ∈ S, {x : X | F x = a} ∈ ℱ)
    (B : Finset (Fin n → ℤ)) (φ : (B → α) → β) (b : β) :
    {x : X | φ (fun g ↦ F (g.1 +ᵥ x)) = b} ∈ ℱ := by
  classical
  let cfgs : Finset (B → α) :=
    (Fintype.piFinset fun _ : B ↦ S).filter fun f ↦ φ f = b
  have heq : {x : X | φ (fun g ↦ F (g.1 +ᵥ x)) = b} =
      ⋃ f ∈ cfgs, ⋂ g ∈ (Finset.univ : Finset B),
        (fun x : X ↦ g.1 +ᵥ x) ⁻¹' {y : X | F y = f g} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter, Set.mem_preimage, cfgs,
      Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_univ, forall_true_left]
    constructor
    · intro h
      refine ⟨fun g ↦ F (g.1 +ᵥ x), ⟨fun g ↦ hF_mem _, h⟩, fun _ ↦ rfl⟩
    · rintro ⟨f, ⟨_, hφ⟩, hfx⟩
      have hfun : (fun g : B ↦ F (g.1 +ᵥ x)) = f := funext hfx
      rwa [hfun]
  rw [heq]
  refine hℱ.biUnion_mem cfgs fun f hf ↦ hℱ.biInter_mem Finset.univ fun g _ ↦ ?_
  have hfg : f g ∈ S := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hf).1 g
  exact hℱ.2.2.2.2 g.1 (hF_fib (f g) hfg)

/-- Translate a generalized integer rectangle `R` by a lattice vector `g : Fin n → ℤ`. -/
def rectShift {n : ℕ} (g : Fin n → ℤ) (R : GenIntRect n) : GenIntRect n where
  lower := fun i ↦ R.lower i + g i
  upper := fun i ↦ R.upper i + g i
  le := fun i ↦ by have := R.le i; omega

lemma rectShift_def {n : ℕ} (g : Fin n → ℤ) (R : GenIntRect n) :
    rectShift g R =
      ⟨fun i ↦ R.lower i + g i, fun i ↦ R.upper i + g i, fun i ↦ by have := R.le i; omega⟩ := by
  rfl

@[simp] lemma rectShift_lower {n : ℕ} (g : Fin n → ℤ) (R : GenIntRect n) (i : Fin n) :
    (rectShift g R).lower i = R.lower i + g i := by rfl

@[simp] lemma rectShift_upper {n : ℕ} (g : Fin n → ℤ) (R : GenIntRect n) (i : Fin n) :
    (rectShift g R).upper i = R.upper i + g i := by rfl

lemma mem_rectShift_toSet_iff {n : ℕ} {g x : Fin n → ℤ} {R : GenIntRect n} :
    x ∈ (rectShift g R).toSet ↔ x - g ∈ R.toSet := by
  simp only [GenIntRect.mem_toSet, rectShift_lower, rectShift_upper, Pi.sub_apply]
  exact forall_congr' fun i ↦ by omega

@[simp] lemma rectShift_sideLen {n : ℕ} (g : Fin n → ℤ) (R : GenIntRect n) (i : Fin n) :
    (rectShift g R).sideLen i = R.sideLen i := by
  simp [GenIntRect.sideLen_def]

@[simp] lemma rectShift_zero {n : ℕ} (R : GenIntRect n) : rectShift 0 R = R := by
  ext i <;> simp

lemma rectShift_add {n : ℕ} (g₁ g₂ : Fin n → ℤ) (R : GenIntRect n) :
    rectShift (g₁ + g₂) R = rectShift g₁ (rectShift g₂ R) := by
  ext i <;> simp [add_assoc, add_comm]

/-- A shift-coherent region map `reg : X → GenIntRect n` on a free $\mathbb{Z}^n$-action induces
a regulated partition `P` of `X` with explicit shift-relation fibers and orbit slices. -/
theorem isActionRegulatedPartition_of_regionMap {n : ℕ} {X : Type*} [AddAction (Fin n → ℤ) X]
    (hfree : IsFreeAddAction n X) (reg : X → GenIntRect n)
    (hzero : ∀ x : X, (0 : Fin n → ℤ) ∈ (reg x).toSet)
    (hshift : ∀ (x : X) (g : Fin n → ℤ), g ∈ (reg x).toSet →
      reg (g +ᵥ x) = rectShift (-g) (reg x)) :
    let P : Set (Set X) := {A : Set X | ∃ x : X, A = (fun g : Fin n → ℤ ↦ g +ᵥ x) '' (reg x).toSet}
    IsActionRegulatedPartition n P ∧
    (∀ g : Fin n → ℤ,
      {u : X | ∃ A ∈ P, u ∈ A ∧ g +ᵥ u ∈ A} = {u : X | g ∈ (reg u).toSet}) ∧
    (∀ x : X,
      orbitIntPartition n x P =
        {R : GenIntRect n | ∃ h : Fin n → ℤ, R = rectShift h (reg (h +ᵥ x))}) ∧
    ((∀ (x : X) (i : Fin n), 1 ≤ (reg x).sideLen i) → IsNondegenerateActionPartition n P) := by
  intro P
  rw [isFreeAddAction_def] at hfree
  have hinj : ∀ x : X, Function.Injective (fun g : Fin n → ℤ ↦ g +ᵥ x) := by
    intro x g₁ g₂ h
    have h0 : (-g₂ + g₁) +ᵥ x = x := by
      rw [add_vadd]
      exact neg_vadd_eq_iff.mpr h
    have heq := hfree (-g₂ + g₁) x h0
    have := congr_arg (g₂ + ·) heq
    simpa [add_assoc] using this
  have hpiece_eq : ∀ (x : X) (g : Fin n → ℤ), g ∈ (reg x).toSet →
      (fun k : Fin n → ℤ ↦ k +ᵥ (g +ᵥ x)) '' (reg (g +ᵥ x)).toSet =
        (fun k : Fin n → ℤ ↦ k +ᵥ x) '' (reg x).toSet := by
    intro x g hg
    rw [hshift x g hg]
    ext y
    simp only [Set.mem_image, mem_rectShift_toSet_iff, sub_neg_eq_add]
    constructor
    · rintro ⟨k, hk, rfl⟩
      exact ⟨k + g, hk, add_vadd k g x⟩
    · rintro ⟨k, hk, rfl⟩
      refine ⟨k - g, ?_, by rw [← add_vadd, sub_add_cancel]⟩
      simpa [sub_add_cancel] using hk
  have hP_act : IsActionRegulatedPartition n P := by
    rw [isActionRegulatedPartition_def]
    refine ⟨?_, ?_, ?_⟩
    · intro x
      exact ⟨_, ⟨x, rfl⟩, ⟨0, hzero x, zero_vadd _ x⟩⟩
    · rintro _ ⟨x₁, rfl⟩ _ ⟨x₂, rfl⟩ hne
      rw [Function.onFun, id_eq, Set.disjoint_left]
      rintro y ⟨g₁, hg₁, rfl⟩ ⟨g₂, hg₂, heq⟩
      dsimp only at heq
      apply hne
      rw [← hpiece_eq x₁ g₁ hg₁, ← hpiece_eq x₂ g₂ hg₂, heq]
    · rintro _ ⟨x, rfl⟩
      exact ⟨x, reg x, rfl⟩
  refine ⟨hP_act, ?_, ?_, ?_⟩
  · intro g
    ext u
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨A, ⟨x, rfl⟩, ⟨h₁, hh₁, hu⟩, ⟨h₂, hh₂, hgu⟩⟩
      dsimp only at hu hgu
      have hAx : (fun k : Fin n → ℤ ↦ k +ᵥ x) '' (reg x).toSet =
          (fun k : Fin n → ℤ ↦ k +ᵥ u) '' (reg u).toSet := by
        rw [← hu, hpiece_eq x h₁ hh₁]
      have hmem : g +ᵥ u ∈ (fun k : Fin n → ℤ ↦ k +ᵥ u) '' (reg u).toSet := by
        rw [← hAx]; exact ⟨h₂, hh₂, hgu⟩
      rcases hmem with ⟨k, hk, hku⟩
      rwa [hinj u hku] at hk
    · intro hg
      exact ⟨_, ⟨u, rfl⟩, ⟨0, hzero u, zero_vadd _ u⟩, ⟨g, hg, rfl⟩⟩
  · intro x
    ext R
    simp only [mem_orbitIntPartition_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨y, hy⟩
      have h0y : y ∈ (fun g : Fin n → ℤ ↦ g +ᵥ x) '' R.toSet := by
        rw [hy]; exact ⟨0, hzero y, zero_vadd _ y⟩
      rcases h0y with ⟨h, hhR, hhy⟩
      dsimp only at hhy
      refine ⟨h, ?_⟩
      have hshift_img : (fun k : Fin n → ℤ ↦ k +ᵥ x) '' (rectShift h (reg (h +ᵥ x))).toSet =
          (fun k : Fin n → ℤ ↦ k +ᵥ y) '' (reg y).toSet := by
        rw [← hhy]
        ext z
        simp only [Set.mem_image, mem_rectShift_toSet_iff]
        constructor
        · rintro ⟨k, hk, rfl⟩
          exact ⟨k - h, hk, by rw [← add_vadd, sub_add_cancel]⟩
        · rintro ⟨k, hk, rfl⟩
          exact ⟨k + h, by simpa using hk, add_vadd k h x⟩
      exact GenIntRect.toSet_injective n
        (Set.image_injective.mpr (hinj x) (hy.trans hshift_img.symm))
    · rintro ⟨h, rfl⟩
      refine ⟨h +ᵥ x, ?_⟩
      ext z
      simp only [Set.mem_image, mem_rectShift_toSet_iff]
      constructor
      · rintro ⟨k, hk, rfl⟩
        exact ⟨k - h, hk, by rw [← add_vadd, sub_add_cancel]⟩
      · rintro ⟨k, hk, rfl⟩
        exact ⟨k + h, by simpa using hk, add_vadd k h x⟩
  · intro hlen
    rw [isNondegenerateActionPartition_def]
    intro x i
    refine ⟨(reg x).lower, _, ⟨x, rfl⟩, ⟨(reg x).lower, (reg x).lower_mem_toSet, rfl⟩,
      ⟨stdBasisVec n i + (reg x).lower, ?_, rfl⟩⟩
    intro j
    have hj := hlen x j
    have hnat := (reg x).natCast_sideLen j
    by_cases hji : j = i
    · subst hji
      simp only [Pi.add_apply, Combinatorics.Grid.stdBasisVec_self]
      omega
    · simp only [Pi.add_apply, Combinatorics.Grid.stdBasisVec_ne hji, zero_add]
      exact ⟨le_rfl, (reg x).le j⟩

end ShiftClosedAndRegions

/-! ### 2. Clopen Rectangular Partitions (`crp`), Clopen Markers, and Borel Markers -/

section ClopenAndBorelMarkers

/-- Gao–Jackson clopen rectangular partition theorem (Section 6, Theorem `crp`, `[GJ2015]` Theorem
3.1): for all $n, \ell \ge 1$, $F(2^{\mathbb{Z}^n})$ admits a clopen nondegenerate regulated
partition into rectangles of integer side lengths $\ell$ or $\ell + 1$ in every coordinate. -/
theorem exists_clopen_regulated_partition_sideLen (n l : ℕ) (_hn : 1 ≤ n) (hl : 1 ≤ l) :
    ∃ P : Set (Set (addFreePart Bool (Fin n → ℤ))),
      IsClopenRegulatedPartition n P ∧
      IsNondegenerateActionPartition n P ∧
      ∀ A ∈ P, ∃ (x : addFreePart Bool (Fin n → ℤ)) (R : GenIntRect n),
        A = (fun g : Fin n → ℤ ↦ g +ᵥ x) '' R.toSet ∧
        ∀ i : Fin n, R.sideLen i = l ∨ R.sideLen i = l + 1 := by
  obtain ⟨reg, _, hside, hzero, hshift, _, _, hslice⟩ :=
    Descriptive.exists_clopen_rect_region_map_bool_intVec n (l + 1)
      (Nat.succ_le_succ (Nat.zero_le _))
  have hshift' : ∀ (x : addFreePart Bool (Fin n → ℤ)) (g : Fin n → ℤ), g ∈ (reg x).toSet →
      reg (g +ᵥ x) = rectShift (-g) (reg x) := by
    intro x g hg
    have hs := hshift x g hg
    rw [Descriptive.vadd_addFreePart_eq_freeShift]
    ext i
    · simpa [rectShift_lower, sub_eq_add_neg] using congr_fun hs.1 i
    · simpa [rectShift_upper, sub_eq_add_neg] using congr_fun hs.2 i
  have hlen : ∀ (x : addFreePart Bool (Fin n → ℤ)) (i : Fin n),
      (reg x).sideLen i = l ∨ (reg x).sideLen i = l + 1 := by
    intro x i
    have hcard := (reg x).sideCard_eq_sideLen_add_one i
    rcases hside x i with h1 | h2 <;> [left; right] <;> omega
  obtain ⟨hact, hfib, _, hnd⟩ := isActionRegulatedPartition_of_regionMap
    (isFreeAddAction_addFreePart n) reg hzero hshift'
  refine ⟨_, ?_, hnd fun x i ↦ ?_, ?_⟩
  · rw [isClopenRegulatedPartition_def]
    refine ⟨hact, fun g ↦ ?_⟩
    rw [hfib g]
    have heq : {u : addFreePart Bool (Fin n → ℤ) | g ∈ (reg u).toSet} =
        {u : addFreePart Bool (Fin n → ℤ) |
          ∃ g' ∈ (reg u).toSet, freeShift g' u = freeShift g u} := by
      ext u
      simp only [Set.mem_ofPred_eq, Descriptive.freeShift_eq_iff_eq]
      exact ⟨fun hg ↦ ⟨g, hg, rfl⟩, fun ⟨g', hg', h⟩ ↦ h ▸ hg'⟩
    rw [heq]
    exact hslice g
  · rcases hlen x i with h1 | h2 <;> omega
  · rintro A ⟨x, rfl⟩
    exact ⟨x, reg x, rfl, hlen x⟩

/-- Orbit $r$-separation for a subset `S` under a $\mathbb{Z}^n$-action: distinct elements of `S`
on the same orbit have $\ell_\infty$-distance strictly greater than `r`. -/
def IsActionSeparated (n : ℕ) {X : Type*} [AddAction (Fin n → ℤ) X] (r : ℝ) (S : Set X) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ∀ g : Fin n → ℤ, g +ᵥ u = v → r < (intVecSupNorm g : ℝ)

lemma isActionSeparated_def (n : ℕ) {X : Type*} [AddAction (Fin n → ℤ) X] (r : ℝ) (S : Set X) :
    IsActionSeparated n r S =
      (∀ u ∈ S, ∀ v ∈ S, u ≠ v → ∀ g : Fin n → ℤ, g +ᵥ u = v → r < (intVecSupNorm g : ℝ)) := by
  rfl

/-- Orbit $r$-covering for a subset `S` under a $\mathbb{Z}^n$-action: every point lies within
$\ell_\infty$-distance at most `r` of some element of `S` on its orbit. -/
def IsActionCovering (n : ℕ) {X : Type*} [AddAction (Fin n → ℤ) X] (r : ℝ) (S : Set X) : Prop :=
  ∀ u : X, ∃ v ∈ S, ∃ g : Fin n → ℤ, g +ᵥ u = v ∧ (intVecSupNorm g : ℝ) ≤ r

lemma isActionCovering_def (n : ℕ) {X : Type*} [AddAction (Fin n → ℤ) X] (r : ℝ) (S : Set X) :
    IsActionCovering n r S =
      (∀ u : X, ∃ v ∈ S, ∃ g : Fin n → ℤ, g +ᵥ u = v ∧ (intVecSupNorm g : ℝ) ≤ r) := by
  rfl

private lemma real_lt_natCast_iff_floor_add_one_le {r : ℝ} (hr : 0 ≤ r) (k : ℕ) :
    r < (k : ℝ) ↔ ⌊r⌋₊ + 1 ≤ k := by
  constructor
  · intro h
    by_contra hlt
    have hk : k ≤ ⌊r⌋₊ := by omega
    have hle : (k : ℝ) ≤ r := (Nat.le_floor_iff hr).mp hk
    linarith
  · intro h
    have h1 : r < (⌊r⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one r
    have h2 : ((⌊r⌋₊ + 1 : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr h
    push_cast at h2
    linarith

/-- Basic clopen marker lemma (Section 6, Lemma `lem:basicclopen`, `[GJ2015]` Lemma 2.1): for any
real $r > 0$, there exists a relatively clopen $r$-separated and $r$-covering subset of
$F(2^{\mathbb{Z}^n})$. -/
theorem exists_clopen_marker_real (n : ℕ) {r : ℝ} (hr : 0 < r) :
    ∃ S : Set (addFreePart Bool (Fin n → ℤ)),
      IsClopen S ∧ IsActionSeparated n r S ∧ IsActionCovering n r S := by
  obtain ⟨S, hcl, hsep, hcov⟩ :=
    Descriptive.exists_clopen_marker_bool_intVec n (⌊r⌋₊ + 1) (Nat.succ_le_succ (Nat.zero_le _))
  refine ⟨S, hcl, ?_, ?_⟩
  · intro u hu v hv huv g hgu
    rw [Descriptive.vadd_addFreePart_eq_freeShift] at hgu
    have hdist : ((⌊r⌋₊ + 1 : ℕ) : ℕ∞) ≤ Descriptive.orbitDist u v :=
      hsep u hu v hv huv ⟨g, hgu⟩
    rw [← hgu, Descriptive.orbitDist_freeShift_eq] at hdist
    have hnat : ⌊r⌋₊ + 1 ≤ intVecSupNorm g := by exact_mod_cast hdist
    exact (real_lt_natCast_iff_floor_add_one_le hr.le _).mpr hnat
  · intro u
    obtain ⟨v, hv, hdist⟩ := hcov u
    obtain ⟨g, hgu, hnorm⟩ :=
      Descriptive.exists_freeShift_eq_and_intVecSupNorm_lt_of_orbitDist_lt hdist
    have hnat : intVecSupNorm g ≤ ⌊r⌋₊ := by
      have : intVecSupNorm g < ⌊r⌋₊ + 1 := by exact_mod_cast hnorm
      omega
    exact ⟨v, hv, g, by rwa [Descriptive.vadd_addFreePart_eq_freeShift],
      (Nat.le_floor_iff hr.le).mp hnat⟩

/-- Abstract submarker snapping lemma: given a shift-closed family `ℱ`, an $r_1$-marker
`S₁ ∈ ℱ`, and an $r_2$-marker `S' ∈ ℱ` with $r_2 > 2 r_1 > 0$, snapping each point of `S'` to the
first point of `S₁` within $\ell_\infty$-distance $\le r_1$ yields a subset `S₂ ⊆ S₁` in `ℱ` that
is $(r_2 - 2 r_1)$-separated and $(r_1 + r_2)$-covering. -/
theorem exists_submarker_of_shiftClosed {n : ℕ} {X : Type*} [AddAction (Fin n → ℤ) X]
    {ℱ : Set (Set X)} (hℱ : IsShiftClosed n ℱ) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁)
    {S₁ S' : Set X} (hS₁_mem : S₁ ∈ ℱ) (hS₁_cov : IsActionCovering n r₁ S₁)
    (hS'_mem : S' ∈ ℱ) (hS'_sep : IsActionSeparated n r₂ S') (hS'_cov : IsActionCovering n r₂ S') :
    ∃ S₂ : Set X, S₂ ⊆ S₁ ∧ S₂ ∈ ℱ ∧
      IsActionSeparated n (r₂ - 2 * r₁) S₂ ∧ IsActionCovering n (r₁ + r₂) S₂ := by
  classical
  let B : Finset (Fin n → ℤ) := supBallFinset n ⌊r₁⌋₊
  let e : Fin B.card ≃ B := B.equivFin.symm
  let gs : Fin B.card → (Fin n → ℤ) := fun i ↦ (e i).1
  have hgs_norm : ∀ i : Fin B.card, intVecSupNorm (gs i) ≤ ⌊r₁⌋₊ := fun i ↦
    Descriptive.mem_supBallFinset_iff.mp (e i).2
  have hgs_surj : ∀ g : Fin n → ℤ, intVecSupNorm g ≤ ⌊r₁⌋₊ → ∃ i : Fin B.card, gs i = g := by
    intro g hg
    refine ⟨e.symm ⟨g, Descriptive.mem_supBallFinset_iff.mpr hg⟩, ?_⟩
    simp [gs]
  let snap : Fin B.card → Set X := fun i ↦
    (fun x : X ↦ (-gs i) +ᵥ x) ⁻¹'
      ((S' ∩ ((fun x : X ↦ gs i +ᵥ x) ⁻¹' S₁)) \
        (⋃ j ∈ Finset.univ.filter (fun j : Fin B.card ↦ j < i), (fun x : X ↦ gs j +ᵥ x) ⁻¹' S₁))
  let S₂ : Set X := ⋃ i ∈ (Finset.univ : Finset (Fin B.card)), snap i
  have hS₂_sub : S₂ ⊆ S₁ := by
    intro v hv
    rcases Set.mem_iUnion₂.mp hv with ⟨i, _, ⟨_, hv1⟩, _⟩
    simpa [← add_vadd] using hv1
  have hS₂_mem : S₂ ∈ ℱ := by
    refine hℱ.biUnion_mem Finset.univ fun i _ ↦ hℱ.2.2.2.2 (-gs i) ?_
    refine hℱ.diff_mem (hℱ.2.2.2.1 hS'_mem (hℱ.2.2.2.2 (gs i) hS₁_mem)) ?_
    exact hℱ.biUnion_mem _ fun j _ ↦ hℱ.2.2.2.2 (gs j) hS₁_mem
  have hS₂_sep : IsActionSeparated n (r₂ - 2 * r₁) S₂ := by
    intro u hu v hv huv g hgu
    rcases Set.mem_iUnion₂.mp hu with ⟨i, _, ⟨hu', hui⟩, humin⟩
    rcases Set.mem_iUnion₂.mp hv with ⟨j, _, ⟨hv', hvj⟩, hvmin⟩
    let w₁ : X := (-gs i) +ᵥ u
    let w₂ : X := (-gs j) +ᵥ v
    have hw_ne : w₁ ≠ w₂ := by
      intro heq
      have hij : i = j := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · apply hvmin
          exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
            (by simpa [w₁, w₂, ← heq] using hui)
        · apply humin
          exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩)
            (by simpa [w₁, w₂, heq] using hvj)
      subst hij
      have : u = v := by
        have := congr_arg (gs i +ᵥ ·) heq
        simpa [w₁, w₂, ← add_vadd] using this
      exact huv this
    have hshift_w : (-gs j + g + gs i) +ᵥ w₁ = w₂ := by
      dsimp only [w₁, w₂]
      rw [← hgu, ← add_vadd, ← add_vadd]
      congr 1; abel
    have hgt : r₂ < (intVecSupNorm (-gs j + g + gs i) : ℝ) :=
      hS'_sep w₁ hu' w₂ hv' hw_ne _ hshift_w
    have htri : intVecSupNorm (-gs j + g + gs i) ≤
        intVecSupNorm (gs j) + intVecSupNorm g + intVecSupNorm (gs i) := by
      calc intVecSupNorm (-gs j + g + gs i)
          ≤ intVecSupNorm (-gs j + g) + intVecSupNorm (gs i) :=
            Descriptive.intVecSupNorm_add_le _ _
        _ ≤ (intVecSupNorm (-gs j) + intVecSupNorm g) + intVecSupNorm (gs i) :=
            Nat.add_le_add_right (Descriptive.intVecSupNorm_add_le _ _) _
        _ = intVecSupNorm (gs j) + intVecSupNorm g + intVecSupNorm (gs i) := by
            rw [Descriptive.intVecSupNorm_neg]
    have htriR : (intVecSupNorm (-gs j + g + gs i) : ℝ) ≤
        (intVecSupNorm (gs j) : ℝ) + (intVecSupNorm g : ℝ) + (intVecSupNorm (gs i) : ℝ) := by
      exact_mod_cast htri
    have hri : (intVecSupNorm (gs i) : ℝ) ≤ r₁ := (Nat.le_floor_iff hr₁.le).mp (hgs_norm i)
    have hrj : (intVecSupNorm (gs j) : ℝ) ≤ r₁ := (Nat.le_floor_iff hr₁.le).mp (hgs_norm j)
    linarith
  have hS₂_cov : IsActionCovering n (r₁ + r₂) S₂ := by
    intro u
    obtain ⟨w, hw', h₁, hh₁_eq, hh₁_le⟩ := hS'_cov u
    obtain ⟨v', hv', h₂, hh₂_eq, hh₂_le⟩ := hS₁_cov w
    have h₂_nat : intVecSupNorm h₂ ≤ ⌊r₁⌋₊ := (Nat.le_floor_iff hr₁.le).mpr hh₂_le
    obtain ⟨i₀, hi₀⟩ := hgs_surj h₂ h₂_nat
    let cand : Finset (Fin B.card) := Finset.univ.filter fun i : Fin B.card ↦ gs i +ᵥ w ∈ S₁
    have hcand : cand.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rwa [hi₀, hh₂_eq]⟩⟩
    let i : Fin B.card := cand.min' hcand
    have hi_mem : gs i +ᵥ w ∈ S₁ := (Finset.mem_filter.mp (Finset.min'_mem cand hcand)).2
    have hi_min : ∀ j : Fin B.card, j < i → gs j +ᵥ w ∉ S₁ := by
      intro j hj hmem
      exact not_le_of_gt hj
        (Finset.min'_le cand j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩))
    refine ⟨gs i +ᵥ w, ?_, gs i + h₁, ?_, ?_⟩
    · refine Set.mem_biUnion (Finset.mem_univ i) ⟨⟨by simpa [← add_vadd] using hw',
        by simpa [← add_vadd] using hi_mem⟩, ?_⟩
      intro hmem
      rcases Set.mem_iUnion₂.mp hmem with ⟨j, hjf, hjmem⟩
      exact hi_min j (Finset.mem_filter.mp hjf).2 (by simpa [← add_vadd] using hjmem)
    · rw [add_vadd, hh₁_eq]
    · have htri : (intVecSupNorm (gs i + h₁) : ℝ) ≤
          (intVecSupNorm (gs i) : ℝ) + (intVecSupNorm h₁ : ℝ) := by
        exact_mod_cast Descriptive.intVecSupNorm_add_le (gs i) h₁
      have hri : (intVecSupNorm (gs i) : ℝ) ≤ r₁ := (Nat.le_floor_iff hr₁.le).mp (hgs_norm i)
      linarith
  exact ⟨S₂, hS₂_sub, hS₂_mem, hS₂_sep, hS₂_cov⟩

/-- Nested clopen submarker lemma (Section 6, Lemma `lem:basicclopen2`, `[GJ2015]` Lemma 2.2):
for $r_2 > 2 r_1 > 0$ and any relatively clopen $r_1$-marker $S_1 \subseteq F(2^{\mathbb{Z}^n})$,
there exists a clopen subset $S_2 \subseteq S_1$ that is $(r_2 - 2 r_1)$-separated and
$(r_1 + r_2)$-covering. -/
theorem exists_clopen_submarker (n : ℕ) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 2 * r₁ < r₂)
    {S₁ : Set (addFreePart Bool (Fin n → ℤ))} (hS₁_cl : IsClopen S₁)
    (_hS₁_sep : IsActionSeparated n r₁ S₁) (hS₁_cov : IsActionCovering n r₁ S₁) :
    ∃ S₂ : Set (addFreePart Bool (Fin n → ℤ)),
      S₂ ⊆ S₁ ∧ IsClopen S₂ ∧
      IsActionSeparated n (r₂ - 2 * r₁) S₂ ∧ IsActionCovering n (r₁ + r₂) S₂ := by
  obtain ⟨S', hS'_cl, hS'_sep, hS'_cov⟩ :=
    exists_clopen_marker_real n (by linarith : 0 < r₂)
  exact exists_submarker_of_shiftClosed
    (isShiftClosed_isClopen (isContinuousAddAction_addFreePart n))
    hr₁ hS₁_cl hS₁_cov hS'_cl hS'_sep hS'_cov

/-- Borel marker lemma for arbitrary free Borel $\mathbb{Z}^n$-actions on Polish spaces: for any
real $r > 0$, there exists a Borel $r$-separated and $r$-covering marker set `S`. -/
theorem exists_borel_marker {n : ℕ} {X : Type*} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] [AddAction (Fin n → ℤ) X]
    (hfree : IsFreeAddAction n X) (hborel : IsBorelAddAction n X) {r : ℝ} (hr : 0 < r) :
    ∃ S : Set X, MeasurableSet S ∧ IsActionSeparated n r S ∧ IsActionCovering n r S := by
  rw [isFreeAddAction_def] at hfree
  rw [isBorelAddAction_def] at hborel
  let B : Finset (Fin n → ℤ) := (supBallFinset n ⌊r⌋₊).erase 0
  have hB_neg : ∀ {g : Fin n → ℤ}, g ∈ B → -g ∈ B := by
    intro g hg
    rw [Finset.mem_erase, Descriptive.mem_supBallFinset_iff] at hg ⊢
    exact ⟨neg_ne_zero.mpr hg.1, by rw [Descriptive.intVecSupNorm_neg]; exact hg.2⟩
  let G : SimpleGraph X :=
    { Adj := fun x y ↦ ∃ g ∈ B, g +ᵥ x = y
      symm := ⟨fun x y ⟨g, hg, hgx⟩ ↦ ⟨-g, hB_neg hg, by rw [← hgx, ← add_vadd, neg_add_cancel,
        zero_vadd]⟩⟩
      loopless := ⟨fun x ⟨g, hg, hgx⟩ ↦ (Finset.mem_erase.mp hg).1 (hfree g x hgx)⟩ }
  have hG_borel : G.IsBorelGraph := by
    rw [SimpleGraph.isBorelGraph_iff]
    have heq : {p : X × X | G.Adj p.1 p.2} = ⋃ g ∈ B, {p : X × X | g +ᵥ p.1 = p.2} := by
      ext ⟨x, y⟩; simp [G]
    rw [heq]
    refine Finset.measurableSet_biUnion B fun g _ ↦ ?_
    exact measurableSet_eq_fun ((hborel g).comp measurable_fst) measurable_snd
  have hG_deg : G.HasBoundedDegree B.card := by
    rw [SimpleGraph.hasBoundedDegree_iff]
    intro x
    have hsub : G.neighborSet x ⊆ (fun g : Fin n → ℤ ↦ g +ᵥ x) '' (B : Set (Fin n → ℤ)) := by
      intro y hy
      rcases hy with ⟨g, hg, rfl⟩
      exact ⟨g, hg, rfl⟩
    calc (G.neighborSet x).encard
        ≤ ((fun g : Fin n → ℤ ↦ g +ᵥ x) '' (B : Set (Fin n → ℤ))).encard :=
          Set.encard_le_encard hsub
      _ ≤ (B : Set (Fin n → ℤ)).encard := Set.encard_image_le _ _
      _ = B.card := Set.encard_coe_eq_coe_finsetCard B
  obtain ⟨I, hI_meas, hI_ind, hI_cov⟩ :=
    SimpleGraph.exists_countable_measurable_independent_cover hG_borel hG_deg
  let stage : ℕ → Set X := Nat.rec ∅ fun k prev ↦
    prev ∪ (I k \ (⋃ g ∈ B, (fun x : X ↦ g +ᵥ x) ⁻¹' prev))
  have hstage_meas : ∀ k : ℕ, MeasurableSet (stage k) := by
    intro k
    induction k with
    | zero => exact MeasurableSet.empty
    | succ k ih =>
      exact ih.union
        ((hI_meas k).diff (Finset.measurableSet_biUnion B fun g _ ↦ ih.preimage (hborel g)))
  have hstage_mono : ∀ {k₁ k₂ : ℕ}, k₁ ≤ k₂ → stage k₁ ⊆ stage k₂ := by
    intro k₁ k₂ hle
    induction hle with
    | refl => exact Subset.rfl
    | step _ ih => exact ih.trans Set.subset_union_left
  have hstage_ind : ∀ (k : ℕ) ⦃x y : X⦄, x ∈ stage k → y ∈ stage k → ¬ G.Adj x y := by
    intro k
    induction k with
    | zero => intro _ _ hx; exact False.elim hx
    | succ k ih =>
      intro x y hx hy hadj
      rcases hx with hx | ⟨hxI, hxnot⟩ <;> rcases hy with hy | ⟨hyI, hynot⟩
      · exact ih hx hy hadj
      · rcases hadj.symm with ⟨g, hgB, hgyx⟩
        exact hynot (Set.mem_biUnion hgB (by simpa [hgyx] using hx))
      · rcases hadj with ⟨g, hgB, hgxy⟩
        exact hxnot (Set.mem_biUnion hgB (by simpa [hgxy] using hy))
      · exact hI_ind k hxI hyI hadj
  let S : Set X := ⋃ k : ℕ, stage k
  refine ⟨S, MeasurableSet.iUnion hstage_meas, ?_, ?_⟩
  · intro u hu v hv huv g hgu
    rcases Set.mem_iUnion.mp hu with ⟨k₁, hk₁⟩
    rcases Set.mem_iUnion.mp hv with ⟨k₂, hk₂⟩
    have hnot : ¬ G.Adj u v :=
      hstage_ind (max k₁ k₂) (hstage_mono (le_max_left _ _) hk₁)
        (hstage_mono (le_max_right _ _) hk₂)
    have hg0 : g ≠ 0 := by
      intro h0; subst h0; exact huv (by simpa using hgu)
    have hgt : ⌊r⌋₊ + 1 ≤ intVecSupNorm g := by
      by_contra hle
      have hgB : g ∈ B :=
        Finset.mem_erase.mpr ⟨hg0, Descriptive.mem_supBallFinset_iff.mpr (by omega)⟩
      exact hnot ⟨g, hgB, hgu⟩
    exact (real_lt_natCast_iff_floor_add_one_le hr.le _).mpr hgt
  · intro u
    obtain ⟨k, hk⟩ := hI_cov u
    by_cases hmem : u ∈ ⋃ g ∈ B, (fun x : X ↦ g +ᵥ x) ⁻¹' stage k
    · rcases Set.mem_iUnion₂.mp hmem with ⟨g, hgB, hgu⟩
      have hnorm : intVecSupNorm g ≤ ⌊r⌋₊ :=
        Descriptive.mem_supBallFinset_iff.mp (Finset.mem_erase.mp hgB).2
      exact ⟨g +ᵥ u, Set.mem_iUnion.mpr ⟨k, hgu⟩, g, rfl, (Nat.le_floor_iff hr.le).mp hnorm⟩
    · refine ⟨u, Set.mem_iUnion.mpr ⟨k + 1, Or.inr ⟨hk, hmem⟩⟩, 0, zero_vadd _ u, ?_⟩
      simpa [Descriptive.intVecSupNorm_zero] using hr.le

/-- Nested Borel submarker lemma for arbitrary free Borel $\mathbb{Z}^n$-actions on Polish
spaces. -/
theorem exists_borel_submarker {n : ℕ} {X : Type*} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] [AddAction (Fin n → ℤ) X]
    (hfree : IsFreeAddAction n X) (hborel : IsBorelAddAction n X)
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 2 * r₁ < r₂)
    {S₁ : Set X} (hS₁_meas : MeasurableSet S₁) (hS₁_cov : IsActionCovering n r₁ S₁) :
    ∃ S₂ : Set X, S₂ ⊆ S₁ ∧ MeasurableSet S₂ ∧
      IsActionSeparated n (r₂ - 2 * r₁) S₂ ∧ IsActionCovering n (r₁ + r₂) S₂ := by
  obtain ⟨S', hS'_meas, hS'_sep, hS'_cov⟩ :=
    exists_borel_marker hfree hborel (by linarith : 0 < r₂)
  exact exists_submarker_of_shiftClosed (isShiftClosed_measurableSet hborel)
    hr₁ hS₁_meas hS₁_cov hS'_meas hS'_sep hS'_cov

end ClopenAndBorelMarkers

/-! ### 3. Marker Layering and Orthogonal Adjusted Box System -/

section OrthogonalBoxSystem

/-- Outward face-adjustment budget $M = 4 \ell \cdot 16^n$. -/
def adjMargin (n ℓ : ℕ) : ℕ := 4 * ℓ * 16 ^ n

lemma adjMargin_def (n ℓ : ℕ) : adjMargin n ℓ = 4 * ℓ * 16 ^ n := by rfl

/-- Base box radius $m = 10 M + \ell$ so that $M \le m / 10$ and $m \ge \ell$. -/
def adjRadius (n ℓ : ℕ) : ℕ := 10 * adjMargin n ℓ + ℓ

lemma adjRadius_def (n ℓ : ℕ) : adjRadius n ℓ = 10 * adjMargin n ℓ + ℓ := by rfl

/-- A finite collection `S` of generalized integer rectangles is `ℓ`-face-separated if every box has
side cardinality at least `ℓ` in every coordinate and any two parallel faces of distinct boxes in
`S` are separated by at least `ℓ`. -/
def IsFaceSeparated {n : ℕ} (ℓ : ℕ) (S : Finset (GenIntRect n)) : Prop :=
  (∀ R ∈ S, ∀ c : Fin n, (ℓ : ℤ) ≤ (R.upper c + 1) - R.lower c) ∧
  (∀ R₁ ∈ S, ∀ R₂ ∈ S, R₁ ≠ R₂ → ∀ c : Fin n,
    ∀ a ∈ ({R₁.lower c, R₁.upper c + 1} : Set ℤ),
    ∀ b ∈ ({R₂.lower c, R₂.upper c + 1} : Set ℤ),
    (ℓ : ℤ) ≤ |a - b|)

lemma isFaceSeparated_def {n : ℕ} (ℓ : ℕ) (S : Finset (GenIntRect n)) :
    IsFaceSeparated ℓ S =
      ((∀ R ∈ S, ∀ c : Fin n, (ℓ : ℤ) ≤ (R.upper c + 1) - R.lower c) ∧
        (∀ R₁ ∈ S, ∀ R₂ ∈ S, R₁ ≠ R₂ → ∀ c : Fin n,
          ∀ a ∈ ({R₁.lower c, R₁.upper c + 1} : Set ℤ),
          ∀ b ∈ ({R₂.lower c, R₂.upper c + 1} : Set ℤ),
          (ℓ : ℤ) ≤ |a - b|)) := by
  rfl

/-- Finite set of all `GenIntRect n` contained in `[-R, R]^n`. -/
def boundedRects (n R : ℕ) : Finset (GenIntRect n) :=
  let B := supBallFinset n R
  (B ×ˢ B).biUnion fun p ↦
    if h : ∀ i : Fin n, p.1 i ≤ p.2 i then {⟨p.1, p.2, h⟩} else ∅

lemma boundedRects_def (n R : ℕ) :
    boundedRects n R =
      (supBallFinset n R ×ˢ supBallFinset n R).biUnion fun p ↦
        if h : ∀ i : Fin n, p.1 i ≤ p.2 i then {⟨p.1, p.2, h⟩} else ∅ := by
  rfl

private lemma int_natAbs_le_iff {a : ℤ} {R : ℕ} :
    a.natAbs ≤ R ↔ -(R : ℤ) ≤ a ∧ a ≤ (R : ℤ) := by
  constructor
  · intro h
    have hZ : |a| ≤ (R : ℤ) := by rw [← Int.natCast_natAbs]; exact_mod_cast h
    exact abs_le.mp hZ
  · intro h
    have hZ : (a.natAbs : ℤ) ≤ (R : ℤ) := by rw [Int.natCast_natAbs]; exact abs_le.mpr h
    exact_mod_cast hZ

lemma mem_boundedRects_iff {n R : ℕ} {Q : GenIntRect n} :
    Q ∈ boundedRects n R ↔
      (∀ i : Fin n, -(R : ℤ) ≤ Q.lower i ∧ Q.lower i ≤ (R : ℤ)) ∧
      (∀ i : Fin n, -(R : ℤ) ≤ Q.upper i ∧ Q.upper i ≤ (R : ℤ)) := by
  simp only [boundedRects, Finset.mem_biUnion, Finset.mem_product,
    Descriptive.mem_supBallFinset_iff, Descriptive.intVecSupNorm_le_iff]
  constructor
  · rintro ⟨⟨lo, hi⟩, ⟨hlo, hhi⟩, hmem⟩
    split_ifs at hmem with hle
    · rw [Finset.mem_singleton] at hmem
      subst hmem
      exact ⟨fun i ↦ int_natAbs_le_iff.mp (hlo i), fun i ↦ int_natAbs_le_iff.mp (hhi i)⟩
    · simp at hmem
  · rintro ⟨hlo, hhi⟩
    refine ⟨(Q.lower, Q.upper),
      ⟨fun i ↦ int_natAbs_le_iff.mpr (hlo i), fun i ↦ int_natAbs_le_iff.mpr (hhi i)⟩, ?_⟩
    simp [Q.le]

/-- Deterministic outward shift choice avoiding all forbidden coordinates within `< ℓ`. -/
private def pickShift (M ℓ : ℕ) (base sign : ℤ) (forb : Finset ℤ) : ℕ :=
  let good := (Finset.range (M + 1)).filter fun δ : ℕ ↦
    ∀ f ∈ forb, (ℓ : ℤ) ≤ |(base + sign * (δ : ℤ)) - f|
  if h : good.Nonempty then good.min' h else 0

private lemma pickShift_le (M ℓ : ℕ) (base sign : ℤ) (forb : Finset ℤ) :
    pickShift M ℓ base sign forb ≤ M := by
  dsimp only [pickShift]
  split_ifs with h
  · have hmem := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.min'_mem _ h)).1
    omega
  · exact Nat.zero_le M

private lemma pickShift_spec {M ℓ : ℕ} {base sign : ℤ} {forb : Finset ℤ}
    (hsign : sign = 1 ∨ sign = -1) (hcard : forb.card * (2 * ℓ) ≤ M) :
    ∀ f ∈ forb, (ℓ : ℤ) ≤ |(base + sign * (pickShift M ℓ base sign forb : ℤ)) - f| := by
  dsimp only [pickShift]
  set good := (Finset.range (M + 1)).filter fun δ : ℕ ↦
    ∀ f ∈ forb, (ℓ : ℤ) ≤ |(base + sign * (δ : ℤ)) - f|
  have hgood_ne : good.Nonempty := by
    let badOne : ℤ → Finset ℕ := fun f ↦
      (Finset.range (M + 1)).filter fun δ : ℕ ↦ |(base + sign * (δ : ℤ)) - f| < (ℓ : ℤ)
    have hbadOne_card : ∀ f : ℤ, (badOne f).card ≤ 2 * ℓ := by
      intro f
      let g : ℕ → ℕ := fun δ ↦ ((base + sign * (δ : ℤ)) - f + (ℓ : ℤ)).toNat
      have hg_inj : Set.InjOn g (badOne f : Set ℕ) := by
        intro δ₁ h₁ δ₂ h₂ heq
        have hb₁ := (Finset.mem_filter.mp h₁).2
        have hb₂ := (Finset.mem_filter.mp h₂).2
        have hn₁ : 0 ≤ (base + sign * (δ₁ : ℤ)) - f + (ℓ : ℤ) := by
          have := (abs_lt.mp hb₁).1; omega
        have hn₂ : 0 ≤ (base + sign * (δ₂ : ℤ)) - f + (ℓ : ℤ) := by
          have := (abs_lt.mp hb₂).1; omega
        have hcast : ((base + sign * (δ₁ : ℤ)) - f + (ℓ : ℤ)) =
            ((base + sign * (δ₂ : ℤ)) - f + (ℓ : ℤ)) := by
          have h1 : (g δ₁ : ℤ) = (base + sign * (δ₁ : ℤ)) - f + (ℓ : ℤ) := Int.toNat_of_nonneg hn₁
          have h2 : (g δ₂ : ℤ) = (base + sign * (δ₂ : ℤ)) - f + (ℓ : ℤ) := Int.toNat_of_nonneg hn₂
          have h3 : (g δ₁ : ℤ) = (g δ₂ : ℤ) := congr_arg (Nat.cast (R := ℤ)) heq
          linarith
        rcases hsign with rfl | rfl <;> omega
      have hg_maps : Set.MapsTo g (badOne f : Set ℕ) (Finset.range (2 * ℓ) : Set ℕ) := by
        intro δ hδ
        have hb := (Finset.mem_filter.mp hδ).2
        rw [Finset.mem_coe, Finset.mem_range]
        have hlt := abs_lt.mp hb
        have hnn : 0 ≤ (base + sign * (δ : ℤ)) - f + (ℓ : ℤ) := by omega
        have h1 : (g δ : ℤ) = (base + sign * (δ : ℤ)) - f + (ℓ : ℤ) := Int.toNat_of_nonneg hnn
        have hltZ : (g δ : ℤ) < ((2 * ℓ : ℕ) : ℤ) := by push_cast; linarith
        exact_mod_cast hltZ
      simpa [Finset.card_range] using Finset.card_le_card_of_injOn g hg_maps hg_inj
    have hbad_card : (forb.biUnion badOne).card ≤ M := by
      calc (forb.biUnion badOne).card
          ≤ ∑ f ∈ forb, (badOne f).card := Finset.card_biUnion_le
        _ ≤ ∑ _f ∈ forb, (2 * ℓ) := Finset.sum_le_sum fun f _ ↦ hbadOne_card f
        _ = forb.card * (2 * ℓ) := by simp
        _ ≤ M := hcard
    have hlt : (forb.biUnion badOne).card < (Finset.range (M + 1)).card := by
      rw [Finset.card_range]; omega
    obtain ⟨δ, hδ_mem, hδ_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    refine ⟨δ, Finset.mem_filter.mpr ⟨hδ_mem, fun f hf ↦ ?_⟩⟩
    by_contra hlt'
    apply hδ_not
    exact Finset.mem_biUnion.mpr ⟨f, hf, Finset.mem_filter.mpr ⟨hδ_mem, not_le.mp hlt'⟩⟩
  split_ifs
  exact (Finset.mem_filter.mp (Finset.min'_mem good hgood_ne)).2

/-- Packing bound: in a ball of radius `8 * m`, any `(m + 1)`-separated subset has at most `16 ^ n`
elements. -/
private lemma card_separated_ball_le {n m : ℕ} (S : Finset (Fin n → ℤ))
    (hball : ∀ g ∈ S, intVecSupNorm g ≤ 8 * m)
    (hsep : ∀ g₁ ∈ S, ∀ g₂ ∈ S, g₁ ≠ g₂ → m + 1 ≤ intVecSupDist g₁ g₂) :
    S.card ≤ 16 ^ n := by
  let box : Finset (Fin n → ℤ) := gridBox n (fun _ ↦ -8) (fun _ ↦ 7)
  let q : (Fin n → ℤ) → (Fin n → ℤ) := fun g i ↦ g i / ((m : ℤ) + 1)
  have hmaps : Set.MapsTo q (S : Set (Fin n → ℤ)) (box : Set (Fin n → ℤ)) := by
    intro g hg
    rw [Finset.mem_coe, Combinatorics.Grid.mem_gridBox]
    intro i
    have hgi := int_natAbs_le_iff.mp
      ((Descriptive.intVecSupNorm_le_iff g (8 * m)).mp (hball g hg) i)
    have hpos : (0 : ℤ) < (m : ℤ) + 1 := by omega
    constructor
    · exact (Int.le_ediv_iff_mul_le hpos).mpr (by push_cast at hgi; linarith)
    · have hlt : g i / ((m : ℤ) + 1) < 8 :=
        (Int.ediv_lt_iff_lt_mul hpos).mpr (by push_cast at hgi; linarith)
      dsimp only [q]; omega
  have hinj : Set.InjOn q (S : Set (Fin n → ℤ)) := by
    intro g₁ h₁ g₂ h₂ heq
    by_contra hne
    have hdist := hsep g₁ h₁ g₂ h₂ hne
    have hle : intVecSupDist g₁ g₂ ≤ m := by
      rw [Descriptive.intVecSupDist_def, Descriptive.intVecSupNorm_le_iff]
      intro i
      have hqi : g₁ i / ((m : ℤ) + 1) = g₂ i / ((m : ℤ) + 1) := congr_fun heq i
      have hpos : (0 : ℤ) < (m : ℤ) + 1 := by omega
      have h1 : ((m : ℤ) + 1) * (g₁ i / ((m : ℤ) + 1)) + g₁ i % ((m : ℤ) + 1) = g₁ i :=
        Int.mul_ediv_add_emod (g₁ i) ((m : ℤ) + 1)
      have h2 : ((m : ℤ) + 1) * (g₂ i / ((m : ℤ) + 1)) + g₂ i % ((m : ℤ) + 1) = g₂ i :=
        Int.mul_ediv_add_emod (g₂ i) ((m : ℤ) + 1)
      have hr1 := Int.emod_nonneg (g₁ i) hpos.ne'
      have hr2 := Int.emod_nonneg (g₂ i) hpos.ne'
      have hu1 := Int.emod_lt_of_pos (g₁ i) hpos
      have hu2 := Int.emod_lt_of_pos (g₂ i) hpos
      rw [hqi] at h1
      dsimp only [Pi.sub_apply]
      exact int_natAbs_le_iff.mpr ⟨by linarith, by linarith⟩
    omega
  have hcard_box : box.card = 16 ^ n := by
    dsimp only [box]
    rw [Combinatorics.Grid.gridBox_def, Fintype.card_piFinset]
    simp [Int.card_Icc]
  calc S.card ≤ box.card := Finset.card_le_card_of_injOn q hmaps hinj
    _ = 16 ^ n := hcard_box

/-- Local step rule updating the partial adjusted-box assignment at layer `k`. -/
private def layerStepRule {n K : ℕ} (ℓ m M : ℕ) (B8 : Finset (Fin n → ℤ))
    (h0 : (0 : Fin n → ℤ) ∈ B8) (k : ℕ)
    (cfg : B8 → Option (Fin K) × Option (Fin K × GenIntRect n)) :
    Option (Fin K × GenIntRect n) :=
  match (cfg ⟨0, h0⟩).2 with
  | some p => some p
  | none =>
    match (cfg ⟨0, h0⟩).1 with
    | some i =>
      if i.val = k then
        let forb : Fin n → Finset ℤ := fun c ↦
          Finset.univ.biUnion fun h : B8 ↦
            match (cfg h).2 with
            | some (_, R) => {R.lower c + h.1 c, R.upper c + 1 + h.1 c}
            | none => ∅
        let lo : Fin n → ℤ := fun c ↦ -(m : ℤ) - (pickShift M ℓ (-(m : ℤ)) (-1) (forb c) : ℤ)
        let hi : Fin n → ℤ := fun c ↦ (m : ℤ) + (pickShift M ℓ ((m : ℤ) + 1) 1 (forb c) : ℤ)
        some (i, ⟨lo, hi, fun c ↦ by dsimp only [lo, hi]; omega⟩)
      else none
    | none => none

/-- Recursive layer-by-layer adjusted box assignment. -/
private def layerBoxesAux {n K : ℕ} {X : Type*} [AddAction (Fin n → ℤ) X]
    (ℓ m M : ℕ) (B8 : Finset (Fin n → ℤ)) (h0 : (0 : Fin n → ℤ) ∈ B8)
    (layerIdx : X → Option (Fin K)) : ℕ → X → Option (Fin K × GenIntRect n)
  | 0, _ => none
  | k + 1, x =>
    layerStepRule ℓ m M B8 h0 k fun h : B8 ↦
      (layerIdx (h.1 +ᵥ x), layerBoxesAux ℓ m M B8 h0 layerIdx k (h.1 +ᵥ x))

/-- Finitary marker layering and orthogonal adjusted box system: for any free $\mathbb{Z}^n$-action
with a shift-closed family `ℱ` and markers `S₁, S₂` in `ℱ` at scales $r_1 = m + 1/2$ and
$r_2 = 12 m + 2$ (where $m = \mathrm{adjRadius}\,n\,\ell$), there exists a finite layer count `K`
and a finite-valued `ℱ`-measurable box assignment `boxAt : X → Option (Fin K × GenIntRect n)`
covering every orbit, separating same-layer markers by $> 8 m$, and separating all parallel faces
of distinct boxes within distance $\le 8 m$ by at least $\ell$. -/
theorem exists_orthogonal_box_layers (n ℓ : ℕ)
    {X : Type*} [AddAction (Fin n → ℤ) X] (hfree : IsFreeAddAction n X)
    {ℱ : Set (Set X)} (hℱ : IsShiftClosed n ℱ)
    {S₁ S₂ : Set X} (hS₁_mem : S₁ ∈ ℱ) (hS₂_mem : S₂ ∈ ℱ)
    (hS₁_sep : IsActionSeparated n ((adjRadius n ℓ : ℝ) + 1 / 2) S₁)
    (hS₁_cov : IsActionCovering n ((adjRadius n ℓ : ℝ) + 1 / 2) S₁)
    (hS₂_sep : IsActionSeparated n ((10 * adjRadius n ℓ : ℝ) + 1) S₂)
    (hS₂_cov : IsActionCovering n ((13 * adjRadius n ℓ : ℝ) + 5 / 2) S₂) :
    let m := adjRadius n ℓ
    let M := adjMargin n ℓ
    ∃ (K : ℕ) (boxAt : X → Option (Fin K × GenIntRect n)),
      (∀ v : Option (Fin K × GenIntRect n), {x : X | boxAt x = v} ∈ ℱ) ∧
      (∀ x : X, (boxAt x).isSome ↔ x ∈ S₁) ∧
      (∀ (x : X) (j : Fin K) (R : GenIntRect n), boxAt x = some (j, R) →
        ∀ c : Fin n, -((m + M : ℕ) : ℤ) ≤ R.lower c ∧ R.lower c ≤ -(m : ℤ) ∧
          (m : ℤ) ≤ R.upper c ∧ R.upper c ≤ ((m + M : ℕ) : ℤ)) ∧
      (∀ x : X, ∃ g ∈ supBallFinset n m, ∃ j R, boxAt (g +ᵥ x) = some (j, R)) ∧
      (∀ (x : X) (g : Fin n → ℤ) (j : Fin K) (R₁ R₂ : GenIntRect n),
        g ≠ 0 → boxAt x = some (j, R₁) → boxAt (g +ᵥ x) = some (j, R₂) →
        8 * m < intVecSupNorm g) ∧
      (∀ (x : X) (g₁ g₂ : Fin n → ℤ) (j₁ j₂ : Fin K) (R₁ R₂ : GenIntRect n),
        g₁ ≠ g₂ → intVecSupDist g₁ g₂ ≤ 8 * m →
        boxAt (g₁ +ᵥ x) = some (j₁, R₁) → boxAt (g₂ +ᵥ x) = some (j₂, R₂) →
        j₁ ≠ j₂ ∧ ∀ c : Fin n,
          ∀ a ∈ ({(rectShift g₁ R₁).lower c, (rectShift g₁ R₁).upper c + 1} : Set ℤ),
          ∀ b ∈ ({(rectShift g₂ R₂).lower c, (rectShift g₂ R₂).upper c + 1} : Set ℤ),
          (ℓ : ℤ) ≤ |a - b|) := by
  classical
  rw [isFreeAddAction_def] at hfree
  set m := adjRadius n ℓ
  set M := adjMargin n ℓ
  let B_cov : Finset (Fin n → ℤ) := supBallFinset n (13 * m + 2)
  let K : ℕ := B_cov.card
  let eK : Fin K ≃ B_cov := B_cov.equivFin.symm
  let gs : Fin K → (Fin n → ℤ) := fun i ↦ (eK i).1
  let T : Fin K → Set X := fun i ↦
    (S₁ ∩ ((fun x : X ↦ (-gs i) +ᵥ x) ⁻¹' S₂)) \
      (⋃ j ∈ Finset.univ.filter (fun j : Fin K ↦ j < i),
        S₁ ∩ ((fun x : X ↦ (-gs j) +ᵥ x) ⁻¹' S₂))
  have hT_mem : ∀ i : Fin K, T i ∈ ℱ := fun i ↦
    hℱ.diff_mem (hℱ.2.2.2.1 hS₁_mem (hℱ.2.2.2.2 (-gs i) hS₂_mem))
      (hℱ.biUnion_mem _ fun j _ ↦ hℱ.2.2.2.1 hS₁_mem (hℱ.2.2.2.2 (-gs j) hS₂_mem))
  have hT_sub : ∀ i : Fin K, T i ⊆ S₁ := fun i _ hx ↦ hx.1.1
  have hT_disj : ∀ {i j : Fin K} {x : X}, x ∈ T i → x ∈ T j → i = j := by
    intro i j x hi hj
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hj.2 (Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩) hi.1)
    · exact hi.2 (Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩) hj.1)
  have hT_cov : ∀ x ∈ S₁, ∃ i : Fin K, x ∈ T i := by
    intro x hx
    obtain ⟨v, hv, h, hh_eq, hh_le⟩ := hS₂_cov x
    have hnorm : intVecSupNorm (-h) ≤ 13 * m + 2 := by
      rw [Descriptive.intVecSupNorm_neg]
      have hcast : (intVecSupNorm h : ℝ) < ((13 * m + 3 : ℕ) : ℝ) := by push_cast; linarith
      have hlt : intVecSupNorm h < 13 * m + 3 := by exact_mod_cast hcast
      omega
    let cand : Finset (Fin K) := Finset.univ.filter fun i : Fin K ↦ (-gs i) +ᵥ x ∈ S₂
    have hcand : cand.Nonempty := by
      refine ⟨eK.symm ⟨-h, Descriptive.mem_supBallFinset_iff.mpr hnorm⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      simpa [gs, hh_eq] using hv
    let i := cand.min' hcand
    refine ⟨i, ⟨hx, (Finset.mem_filter.mp (Finset.min'_mem cand hcand)).2⟩, ?_⟩
    simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_inter_iff,
      Set.mem_preimage, not_exists, not_and]
    intro j hj _ hj2
    exact not_le_of_gt hj (Finset.min'_le cand j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj2⟩))
  have hT_sep : ∀ (i : Fin K) (x : X) (g : Fin n → ℤ), g ≠ 0 → x ∈ T i → g +ᵥ x ∈ T i →
      8 * m < intVecSupNorm g := by
    intro i x g hg0 hx hgx
    have hne : (-gs i) +ᵥ x ≠ (-gs i) +ᵥ (g +ᵥ x) := by
      intro heq
      have hxeq : g +ᵥ x = x := by
        have := congr_arg (gs i +ᵥ ·) heq.symm
        simpa [← add_vadd] using this
      exact hg0 (hfree g x hxeq)
    have hshift_eq : g +ᵥ ((-gs i) +ᵥ x) = (-gs i) +ᵥ (g +ᵥ x) := by
      rw [← add_vadd, ← add_vadd, add_comm]
    have hgt : (10 * m : ℝ) + 1 < (intVecSupNorm g : ℝ) :=
      hS₂_sep _ hx.1.2 _ hgx.1.2 hne g hshift_eq
    have hcast : ((8 * m : ℕ) : ℝ) < (intVecSupNorm g : ℝ) := by push_cast; linarith
    exact_mod_cast hcast
  let layerIdx : X → Option (Fin K) := fun x ↦
    if h : ∃ i : Fin K, x ∈ T i then some h.choose else none
  have hlayerIdx_some : ∀ (x : X) (i : Fin K), layerIdx x = some i ↔ x ∈ T i := by
    intro x i
    dsimp only [layerIdx]
    split_ifs with h
    · constructor
      · intro heq; cases heq; exact h.choose_spec
      · intro hx; exact congr_arg some (hT_disj h.choose_spec hx)
    · exact ⟨fun h' ↦ (by cases h'), fun hx ↦ absurd ⟨i, hx⟩ h⟩
  have hlayerIdx_none : ∀ x : X, layerIdx x = none ↔ x ∉ S₁ := by
    intro x
    dsimp only [layerIdx]
    split_ifs with h
    · exact ⟨fun h' ↦ (by cases h'), fun hnot ↦ absurd (hT_sub _ h.choose_spec) hnot⟩
    · exact ⟨fun _ hx ↦ h (hT_cov x hx), fun _ ↦ rfl⟩
  have hlayerIdx_fib : ∀ v : Option (Fin K), {x : X | layerIdx x = v} ∈ ℱ := by
    intro v
    cases v with
    | none =>
      have heq : {x : X | layerIdx x = none} = S₁ᶜ := by ext x; exact hlayerIdx_none x
      rw [heq]; exact hℱ.2.2.1 hS₁_mem
    | some i =>
      have heq : {x : X | layerIdx x = some i} = T i := by ext x; exact hlayerIdx_some x i
      rw [heq]; exact hT_mem i
  let B8 : Finset (Fin n → ℤ) := supBallFinset n (8 * m)
  have h0B8 : (0 : Fin n → ℤ) ∈ B8 :=
    Descriptive.mem_supBallFinset_iff.mpr (by simp [Descriptive.intVecSupNorm_zero])
  let LB := layerBoxesAux ℓ m M B8 h0B8 layerIdx
  let valSet : Finset (Option (Fin K × GenIntRect n)) :=
    insert none ((Finset.univ ×ˢ boundedRects n (m + M)).image some)
  have hbounds : ∀ (k : ℕ) (x : X) (j : Fin K) (R : GenIntRect n),
      LB k x = some (j, R) →
      ∀ c : Fin n, -((m + M : ℕ) : ℤ) ≤ R.lower c ∧ R.lower c ≤ -(m : ℤ) ∧
        (m : ℤ) ≤ R.upper c ∧ R.upper c ≤ ((m + M : ℕ) : ℤ) := by
    intro k
    induction k with
    | zero => intro _ _ _ h; cases h
    | succ k ih =>
      intro x j R h c
      change layerStepRule ℓ m M B8 h0B8 k (fun u : B8 ↦ (layerIdx (u.1 +ᵥ x), LB k (u.1 +ᵥ x))) =
        some (j, R) at h
      dsimp only [layerStepRule] at h
      rw [zero_vadd] at h
      cases hprev : LB k x with
      | some p =>
        rw [hprev] at h; cases h; exact ih x j R hprev c
      | none =>
        rw [hprev] at h
        cases hidx : layerIdx x with
        | none => rw [hidx] at h; cases h
        | some i =>
          rw [hidx] at h
          dsimp only at h
          split_ifs at h with hik
          cases h
          have h1 := pickShift_le M ℓ (-(m : ℤ)) (-1)
            (Finset.univ.biUnion fun u : B8 ↦ match LB k (u.1 +ᵥ x) with
              | some (_, Q) => {Q.lower c + u.1 c, Q.upper c + 1 + u.1 c} | none => ∅)
          have h2 := pickShift_le M ℓ ((m : ℤ) + 1) 1
            (Finset.univ.biUnion fun u : B8 ↦ match LB k (u.1 +ᵥ x) with
              | some (_, Q) => {Q.lower c + u.1 c, Q.upper c + 1 + u.1 c} | none => ∅)
          dsimp only
          omega
  have hval_mem : ∀ (k : ℕ) (x : X), LB k x ∈ valSet := by
    intro k x
    cases h : LB k x with
    | none => exact Finset.mem_insert_self _ _
    | some p =>
      refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨p, Finset.mem_product.mpr
        ⟨Finset.mem_univ _, mem_boundedRects_iff.mpr ?_⟩, rfl⟩)
      have hb := hbounds k x p.1 p.2 h
      exact ⟨fun c ↦ ⟨(hb c).1, by have := (hb c).2.1; omega⟩,
        fun c ↦ ⟨by have := (hb c).2.2.1; omega, (hb c).2.2.2⟩⟩
  have hfib : ∀ (k : ℕ) (v : Option (Fin K × GenIntRect n)), {x : X | LB k x = v} ∈ ℱ := by
    intro k
    induction k with
    | zero =>
      intro v
      cases v with
      | none => simpa [LB, layerBoxesAux] using hℱ.2.1
      | some _ => simpa [LB, layerBoxesAux] using hℱ.1
    | succ k ih =>
      intro v
      let S_pair : Finset (Option (Fin K) × Option (Fin K × GenIntRect n)) :=
        Finset.univ ×ˢ valSet
      have hpair_mem : ∀ x : X, (layerIdx x, LB k x) ∈ S_pair := fun x ↦
        Finset.mem_product.mpr ⟨Finset.mem_univ _, hval_mem k x⟩
      have hpair_fib : ∀ p ∈ S_pair, {x : X | (layerIdx x, LB k x) = p} ∈ ℱ := by
        rintro ⟨a, b⟩ _
        have heq : {x : X | (layerIdx x, LB k x) = (a, b)} =
            {x : X | layerIdx x = a} ∩ {x : X | LB k x = b} := by
          ext x; simp [Prod.ext_iff]
        rw [heq]
        exact hℱ.2.2.2.1 (hlayerIdx_fib a) (ih b)
      exact hℱ.fiber_mem_of_local_rule hpair_mem hpair_fib B8 (layerStepRule ℓ m M B8 h0B8 k) v
  have hinv : ∀ (k : ℕ) (x : X),
      (∀ j R, LB k x = some (j, R) → x ∈ T j ∧ j.val < k) ∧
      (∀ j : Fin K, x ∈ T j → j.val < k → ∃ R, LB k x = some (j, R)) := by
    intro k
    induction k with
    | zero => intro x; exact ⟨fun _ _ h ↦ (by cases h), fun _ _ hlt ↦ by omega⟩
    | succ k ih =>
      intro x
      constructor
      · intro j R h
        change layerStepRule ℓ m M B8 h0B8 k (fun u : B8 ↦ (layerIdx (u.1 +ᵥ x), LB k (u.1 +ᵥ x))) =
          some (j, R) at h
        dsimp only [layerStepRule] at h
        rw [zero_vadd] at h
        cases hprev : LB k x with
        | some p =>
          rw [hprev] at h; cases h
          have ⟨hT, hlt⟩ := (ih x).1 j R hprev
          exact ⟨hT, Nat.lt_succ_of_lt hlt⟩
        | none =>
          rw [hprev] at h
          cases hidx : layerIdx x with
          | none => rw [hidx] at h; cases h
          | some i =>
            rw [hidx] at h
            dsimp only at h
            split_ifs at h with hik
            cases h
            exact ⟨(hlayerIdx_some x j).mp hidx, by omega⟩
      · intro j hxj hjlt
        by_cases hlt : j.val < k
        · obtain ⟨R, hR⟩ := (ih x).2 j hxj hlt
          refine ⟨R, ?_⟩
          change layerStepRule ℓ m M B8 h0B8 k
            (fun u : B8 ↦ (layerIdx (u.1 +ᵥ x), LB k (u.1 +ᵥ x))) = _
          dsimp only [layerStepRule]
          rw [zero_vadd, hR]
        · have hjk : j.val = k := by omega
          have hprev_none : LB k x = none := by
            cases hp : LB k x with
            | none => rfl
            | some p =>
              have ⟨hpT, hplt⟩ := (ih x).1 p.1 p.2 hp
              have hjeq := hT_disj hpT hxj
              omega
          have hstep : LB (k + 1) x =
              layerStepRule ℓ m M B8 h0B8 k
                (fun u : B8 ↦ (layerIdx (u.1 +ᵥ x), LB k (u.1 +ᵥ x))) := rfl
          dsimp only [layerStepRule] at hstep
          rw [zero_vadd, hprev_none, (hlayerIdx_some x j).mpr hxj] at hstep
          simp only [hjk, ↓reduceIte] at hstep
          exact ⟨_, hstep⟩
  have hstep_pres : ∀ {k₁ k₂ : ℕ} (x : X) (p : Fin K × GenIntRect n),
      k₁ ≤ k₂ → LB k₁ x = some p → LB k₂ x = some p := by
    intro k₁ k₂ x p hle
    induction hle with
    | refl => exact id
    | @step k' _ ih =>
      intro h
      change layerStepRule ℓ m M B8 h0B8 k'
        (fun u : B8 ↦ (layerIdx (u.1 +ᵥ x), LB k' (u.1 +ᵥ x))) = _
      dsimp only [layerStepRule]
      rw [zero_vadd, ih h]
  refine ⟨K, LB K, hfib K, ?_, hbounds K, ?_, ?_, ?_⟩
  · intro x
    constructor
    · intro hs
      cases h : LB K x with
      | none => simp [h] at hs
      | some p => exact hT_sub p.1 ((hinv K x).1 p.1 p.2 h).1
    · intro hxS₁
      obtain ⟨j, hj⟩ := hT_cov x hxS₁
      obtain ⟨R, hR⟩ := (hinv K x).2 j hj j.isLt
      simp [hR]
  · intro x
    obtain ⟨v, hv, g, hgx, hgle⟩ := hS₁_cov x
    have hgn : intVecSupNorm g ≤ m := by
      have hcast : (intVecSupNorm g : ℝ) < ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
      have hlt : intVecSupNorm g < m + 1 := by exact_mod_cast hcast
      omega
    obtain ⟨j, hj⟩ := hT_cov v hv
    obtain ⟨R, hR⟩ := (hinv K v).2 j hj j.isLt
    exact ⟨g, Descriptive.mem_supBallFinset_iff.mpr hgn, j, R, by rwa [hgx]⟩
  · intro x g j R₁ R₂ hg0 h₁ h₂
    exact hT_sep j x g hg0 ((hinv K x).1 j R₁ h₁).1 ((hinv K (g +ᵥ x)).1 j R₂ h₂).1
  · intro x g₁ g₂ j₁ j₂ R₁ R₂ hne hdist h₁ h₂
    have hjne : j₁ ≠ j₂ := by
      intro heq; subst heq
      have h1 := ((hinv K (g₁ +ᵥ x)).1 j₁ R₁ h₁).1
      have h2 := ((hinv K (g₂ +ᵥ x)).1 j₁ R₂ h₂).1
      have hgt := hT_sep j₁ (g₁ +ᵥ x) (g₂ - g₁) (sub_ne_zero.mpr hne.symm) h1
        (by rwa [← add_vadd, sub_add_cancel])
      rw [← Descriptive.intVecSupDist_def, Descriptive.intVecSupDist_comm] at hgt
      omega
    refine ⟨hjne, ?_⟩
    suffices hdir : ∀ (g₁ g₂ : Fin n → ℤ) (j₁ j₂ : Fin K) (R₁ R₂ : GenIntRect n),
        g₁ ≠ g₂ → intVecSupDist g₁ g₂ ≤ 8 * m → j₁ < j₂ →
        LB K (g₁ +ᵥ x) = some (j₁, R₁) → LB K (g₂ +ᵥ x) = some (j₂, R₂) →
        ∀ c : Fin n,
          ∀ a ∈ ({(rectShift g₁ R₁).lower c, (rectShift g₁ R₁).upper c + 1} : Set ℤ),
          ∀ b ∈ ({(rectShift g₂ R₂).lower c, (rectShift g₂ R₂).upper c + 1} : Set ℤ),
          (ℓ : ℤ) ≤ |a - b| by
      rcases lt_or_gt_of_ne hjne with hlt | hgt
      · exact hdir g₁ g₂ j₁ j₂ R₁ R₂ hne hdist hlt h₁ h₂
      · intro c a ha b hb
        rw [abs_sub_comm]
        exact hdir g₂ g₁ j₂ j₁ R₂ R₁ hne.symm (by rwa [Descriptive.intVecSupDist_comm]) hgt h₂ h₁
          c b hb a ha
    intro g₁ g₂ j₁ j₂ R₁ R₂ _ hdist hjlt h₁ h₂ c a ha b hb
    let z : X := g₂ +ᵥ x
    let h : Fin n → ℤ := g₁ - g₂
    have hhz : h +ᵥ z = g₁ +ᵥ x := by dsimp only [h, z]; rw [← add_vadd, sub_add_cancel]
    have hhB8 : h ∈ B8 := Descriptive.mem_supBallFinset_iff.mpr (by
      rw [Descriptive.intVecSupDist_def] at hdist; exact hdist)
    have h1_prev : LB j₂.val (h +ᵥ z) = some (j₁, R₁) := by
      rw [hhz]
      obtain ⟨R', hR'⟩ := (hinv j₂.val (g₁ +ᵥ x)).2 j₁ ((hinv K (g₁ +ᵥ x)).1 j₁ R₁ h₁).1 hjlt
      have hK := hstep_pres (g₁ +ᵥ x) (j₁, R') (Nat.le_of_lt j₂.isLt) hR'
      rw [h₁] at hK; cases hK; exact hR'
    have h2_none : LB j₂.val z = none := by
      cases hp : LB j₂.val z with
      | none => rfl
      | some p =>
        have ⟨hpT, hplt⟩ := (hinv j₂.val z).1 p.1 p.2 hp
        have hzT := ((hinv K z).1 j₂ R₂ h₂).1
        have := hT_disj hpT hzT
        omega
    have h2_step : LB (j₂.val + 1) z = some (j₂, R₂) := by
      obtain ⟨R', hR'⟩ := (hinv (j₂.val + 1) z).2 j₂ ((hinv K z).1 j₂ R₂ h₂).1 (Nat.lt_succ_self _)
      have hK' := hstep_pres z (j₂, R') (Nat.succ_le_of_lt j₂.isLt) hR'
      rw [h₂] at hK'; cases hK'; exact hR'
    change layerStepRule ℓ m M B8 h0B8 j₂.val
      (fun u : B8 ↦ (layerIdx (u.1 +ᵥ z), LB j₂.val (u.1 +ᵥ z))) = some (j₂, R₂) at h2_step
    dsimp only [layerStepRule] at h2_step
    rw [zero_vadd, h2_none, (hlayerIdx_some z j₂).mpr ((hinv K z).1 j₂ R₂ h₂).1] at h2_step
    simp only [↓reduceIte] at h2_step
    set forb : Finset ℤ := Finset.univ.biUnion fun u : B8 ↦
      match LB j₂.val (u.1 +ᵥ z) with
      | some (_, R) => {R.lower c + u.1 c, R.upper c + 1 + u.1 c}
      | none => ∅
    let active : Finset (Fin n → ℤ) := B8.filter fun u ↦ (LB j₂.val (u +ᵥ z)).isSome
    have hactive_card : active.card ≤ 16 ^ n := by
      refine card_separated_ball_le active
        (fun u hu ↦ Descriptive.mem_supBallFinset_iff.mp (Finset.mem_filter.mp hu).1) ?_
      intro u₁ hu₁ u₂ hu₂ hune
      have hs₁ := (Finset.mem_filter.mp hu₁).2
      have hs₂ := (Finset.mem_filter.mp hu₂).2
      cases hp₁ : LB j₂.val (u₁ +ᵥ z) with
      | none => simp [hp₁] at hs₁
      | some p₁ =>
        cases hp₂ : LB j₂.val (u₂ +ᵥ z) with
        | none => simp [hp₂] at hs₂
        | some p₂ =>
          have hS₁_1 := hT_sub p₁.1 ((hinv j₂.val _).1 p₁.1 p₁.2 hp₁).1
          have hS₁_2 := hT_sub p₂.1 ((hinv j₂.val _).1 p₂.1 p₂.2 hp₂).1
          have hne_pt : u₁ +ᵥ z ≠ u₂ +ᵥ z := fun heq ↦ by
            have h0 : (-u₂ + u₁) +ᵥ z = z := by rw [add_vadd]; exact neg_vadd_eq_iff.mpr heq
            have := hfree (-u₂ + u₁) z h0
            exact hune (by have := congr_arg (u₂ + ·) this; simpa [add_assoc] using this)
          have hgt := hS₁_sep (u₁ +ᵥ z) hS₁_1 (u₂ +ᵥ z) hS₁_2 hne_pt (u₂ - u₁)
            (by rw [← add_vadd, sub_add_cancel])
          rw [← Descriptive.intVecSupDist_def, Descriptive.intVecSupDist_comm] at hgt
          have hcast : ((m : ℕ) : ℝ) < (intVecSupDist u₁ u₂ : ℝ) := by linarith
          have hlt : m < intVecSupDist u₁ u₂ := by exact_mod_cast hcast
          omega
    have hforb_card : forb.card * (2 * ℓ) ≤ M := by
      have hsub : forb ⊆ active.biUnion fun u ↦
          match LB j₂.val (u +ᵥ z) with
          | some (_, R) => {R.lower c + u c, R.upper c + 1 + u c}
          | none => ∅ := by
        intro f hf
        rcases Finset.mem_biUnion.mp hf with ⟨u, _, hfu⟩
        cases hp : LB j₂.val (u.1 +ᵥ z) with
        | none => simp [hp] at hfu
        | some p =>
          rw [hp] at hfu
          refine Finset.mem_biUnion.mpr ⟨u.1, Finset.mem_filter.mpr ⟨u.2, by simp [hp]⟩, ?_⟩
          simpa [hp] using hfu
      have hfc : forb.card ≤ 2 * 16 ^ n := by
        calc forb.card
            ≤ (active.biUnion fun u ↦
                match LB j₂.val (u +ᵥ z) with
                | some (_, R) => {R.lower c + u c, R.upper c + 1 + u c}
                | none => ∅).card := Finset.card_le_card hsub
          _ ≤ ∑ u ∈ active, (match LB j₂.val (u +ᵥ z) with
                | some (_, R) => ({R.lower c + u c, R.upper c + 1 + u c} : Finset ℤ)
                | none => ∅).card := Finset.card_biUnion_le
          _ ≤ ∑ _u ∈ active, 2 := by
              refine Finset.sum_le_sum fun u _ ↦ ?_
              cases LB j₂.val (u +ᵥ z) with
              | none => simp
              | some p => exact Finset.card_le_two
          _ = active.card * 2 := by simp
          _ ≤ 16 ^ n * 2 := Nat.mul_le_mul_right 2 hactive_card
          _ = 2 * 16 ^ n := Nat.mul_comm _ _
      calc forb.card * (2 * ℓ) ≤ (2 * 16 ^ n) * (2 * ℓ) := Nat.mul_le_mul_right _ hfc
        _ = M := by dsimp only [M, adjMargin]; ring
    have ha_forb : a - g₂ c ∈ forb := by
      refine Finset.mem_biUnion.mpr ⟨⟨h, hhB8⟩, Finset.mem_univ _, ?_⟩
      rw [h1_prev]
      rcases ha with rfl | rfl
      · simp only [rectShift_lower, Finset.mem_insert, Finset.mem_singleton, h, Pi.sub_apply]
        left; ring
      · simp only [rectShift_upper, Finset.mem_insert, Finset.mem_singleton, h, Pi.sub_apply]
        right; ring
    have hR2_eq : R₂ = ⟨fun d ↦ -(m : ℤ) - (pickShift M ℓ (-(m : ℤ)) (-1) (Finset.univ.biUnion
          fun u : B8 ↦ match LB j₂.val (u.1 +ᵥ z) with
            | some (_, R) => {R.lower d + u.1 d, R.upper d + 1 + u.1 d}
            | none => ∅) : ℤ),
        fun d ↦ (m : ℤ) + (pickShift M ℓ ((m : ℤ) + 1) 1 (Finset.univ.biUnion
          fun u : B8 ↦ match LB j₂.val (u.1 +ᵥ z) with
            | some (_, R) => {R.lower d + u.1 d, R.upper d + 1 + u.1 d}
            | none => ∅) : ℤ),
        fun d ↦ by omega⟩ := by
      cases h2_step; rfl
    rcases hb with rfl | rfl
    · have hspec := pickShift_spec (M := M) (ℓ := ℓ) (base := -(m : ℤ)) (sign := -1)
        (Or.inr rfl) hforb_card (a - g₂ c) ha_forb
      have hlo : R₂.lower c = -(m : ℤ) - (pickShift M ℓ (-(m : ℤ)) (-1) forb : ℤ) := by
        rw [hR2_eq]
      rw [rectShift_lower, hlo, abs_sub_comm]
      have hdiff : -(m : ℤ) + -1 * (pickShift M ℓ (-(m : ℤ)) (-1) forb : ℤ) - (a - g₂ c) =
          -(m : ℤ) - (pickShift M ℓ (-(m : ℤ)) (-1) forb : ℤ) + g₂ c - a := by ring
      rwa [← hdiff]
    · have hspec := pickShift_spec (M := M) (ℓ := ℓ) (base := (m : ℤ) + 1) (sign := 1)
        (Or.inl rfl) hforb_card (a - g₂ c) ha_forb
      have hhi : R₂.upper c = (m : ℤ) + (pickShift M ℓ ((m : ℤ) + 1) 1 forb : ℤ) := by
        rw [hR2_eq]
      rw [rectShift_upper, hhi, abs_sub_comm]
      have hdiff : (m : ℤ) + 1 + 1 * (pickShift M ℓ ((m : ℤ) + 1) 1 forb : ℤ) - (a - g₂ c) =
          (m : ℤ) + (pickShift M ℓ ((m : ℤ) + 1) 1 forb : ℤ) + g₂ c + 1 - a := by ring
      rwa [← hdiff]

end OrthogonalBoxSystem

end Papers.arxiv_2603_04693
