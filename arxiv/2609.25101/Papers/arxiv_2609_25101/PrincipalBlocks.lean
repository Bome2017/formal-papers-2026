module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yimeng Wang, "The weighted union-set
   conjecture is false", arXiv:2609.25101, https://arxiv.org/abs/2609.25101. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_25101.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum

import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit Grid Cloning, Principal Classes, and Auxiliary Blocks

This module formalizes the explicit coordinate-cloning construction and principal-class block
counting under standard Lean axioms for Sections 3 and 4 of Yimeng Wang, *The weighted union-set
conjecture is false* (`arXiv:2609.25101v1`):

1. **Grid cloning on `V × Fin r × Fin t`**: the inherited coordinate blocks `gridBlock`,
   single-coordinate clone blocks `gridCloneBlock`, set cloning map `gridCloneSet`,
   and family cloning map `gridCloneFamily`, identified with `blowupSet` and
   `blowupFamily` of a coordinate blow-up (`isCoordBlowup_gridCloneBlock`), together
   with injectivity, preservation of empty sets, binary unions, family inclusion, union-closure,
   chain monotonicity, family cardinality, normalized coordinate frequencies, and free-choice
   collapse under union with a nonempty cloned set.
2. **Disjoint ambient extension `ExtGround` and principal classes**: the auxiliary block size
   `principalAuxSize`, common principal-class cardinality `principalClassSize`,
   extended ground type `ExtGround` partitioning into `inheritedSet` and
   `auxSet`, block decompositions `inheritedBlock` and `auxBlock`, embedded
   cloning maps `extCloneBlock`, `extCloneSet`, and `extCloneFamily`,
   principal classes `principalClass`, their union `principalUnion`, and multi-class
   unions `classMultiUnion`, establishing exact interval characterizations, empty-freeness,
   union-closure, principal-class size, exact `L / 2` inherited-coordinate slice counts in
   `principalUnion`, and exact `L · 2 ^ (-(k - 1) t)` cardinality of `k`-class multi-unions.

## Main declarations

* `gridBlock`, `gridCloneBlock`, `gridCloneSet`, `gridCloneFamily`,
  `gridBlock_def`, `gridCloneBlock_def`, `gridCloneSet_def`,
  `gridCloneFamily_def`, `mem_gridBlock`, `mem_gridCloneBlock`,
  `mem_gridCloneSet`, `card_gridBlock`, `pairwise_disjoint_gridBlock`,
  `biUnion_gridBlock_eq_univ`, `gridCloneSet_eq_blowupSet`,
  `gridCloneFamily_eq_blowupFamily`, `isCoordBlowup_gridCloneBlock`.
* `gridCloneSet_injective`, `gridCloneSet_empty`, `gridCloneSet_union`,
  `gridCloneFamily_mono`, `supClosed_gridCloneFamily`,
  `empty_mem_gridCloneFamily_iff`, `monotone_comp_gridCloneFamily`.
* `card_gridCloneFamily`, `coordFreq_gridCloneFamily`,
  `card_and_coordFreq_gridCloneFamily`.
* `card_image_gridCloneSet_union_powerset_eq_and_le`,
  `card_image_gridCloneSet_union_powerset`,
  `card_image_gridCloneSet_union_powerset_le`.
* `principalAuxSize`, `principalAuxSize_def`, `principalClassSize`,
  `principalClassSize_def`, `principalClassSize_pos`, `ExtGround`,
  `inheritedSet`, `inheritedBlock`, `auxSet`, `auxBlock`,
  `extCloneBlock`, `extCloneSet`, `extCloneFamily`,
  `extCloneSet_eq_map_gridCloneSet`, `disjoint_inheritedSet_auxSet`,
  `inheritedSet_union_auxSet`, `isCoordBlowup_extCloneBlock`,
  `card_extGround`, `card_inheritedBlock`, `card_auxBlock`,
  `pairwise_disjoint_inheritedBlock`, `pairwise_disjoint_auxBlock`,
  `biUnion_inheritedBlock`, `biUnion_auxBlock`, `card_sdiff_auxBlock`,
  `card_image_extCloneSet_union_powerset_eq_and_le`,
  `card_image_extCloneSet_union_powerset`,
  `card_image_extCloneSet_union_powerset_le`.
* `principalClass`, `principalUnion`, `classMultiUnion`,
  `principalClass_def`, `principalUnion_def`, `classMultiUnion_def`,
  `mem_principalClass_iff`, `mem_principalUnion`, `mem_classMultiUnion_iff`.
* `empty_notMem_principalClass`, `principalClass_nonempty`,
  `supClosed_principalClass`, `card_principalClass`,
  `principalClass_emptyFree_supClosed_card`.
* `two_mul_card_coordSlice_principalUnion`, `card_coordSlice_principalUnion`,
  `card_coordSlice_principalUnion_real`.
* `card_classMultiUnion`, `card_classMultiUnion_mul_two_pow`,
  `card_classMultiUnion_real`.

## Source correspondence

`main.tex`:

* , : `gridBlock`, `gridCloneBlock`,
  `gridCloneSet`, `gridCloneFamily`, `card_gridBlock`,
  `pairwise_disjoint_gridBlock`, `biUnion_gridBlock_eq_univ`,
  `gridCloneSet_eq_blowupSet`, `gridCloneFamily_eq_blowupFamily`,
  `isCoordBlowup_gridCloneBlock`.
* : `gridCloneSet_injective`, `gridCloneSet_empty`,
  `gridCloneSet_union`, `gridCloneFamily_mono`, `supClosed_gridCloneFamily`,
  `empty_mem_gridCloneFamily_iff`, `monotone_comp_gridCloneFamily`.
* : `card_gridCloneFamily`,
  `coordFreq_gridCloneFamily`, `card_and_coordFreq_gridCloneFamily`.
* , :
  `card_image_gridCloneSet_union_powerset_eq_and_le`,
  `card_image_gridCloneSet_union_powerset`,
  `card_image_gridCloneSet_union_powerset_le`.
* , : `principalAuxSize`,
  `principalClassSize`, `ExtGround`, `inheritedSet`, `inheritedBlock`,
  `auxSet`, `auxBlock`, `extCloneBlock`, `extCloneSet`,
  `extCloneFamily`, `isCoordBlowup_extCloneBlock`, `card_extGround`,
  `card_sdiff_auxBlock`, `card_image_extCloneSet_union_powerset`,
  `principalClass`, `principalUnion`, `classMultiUnion`,
  `mem_principalClass_iff`, `mem_classMultiUnion_iff`.
* : `empty_notMem_principalClass`,
  `principalClass_nonempty`, `supClosed_principalClass`,
  `card_principalClass`, `principalClass_emptyFree_supClosed_card`.
* , :
  `two_mul_card_coordSlice_principalUnion`, `card_coordSlice_principalUnion`,
  `card_coordSlice_principalUnion_real`.
* , : `card_classMultiUnion`,
  `card_classMultiUnion_mul_two_pow`, `card_classMultiUnion_real`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Function

namespace Papers.arxiv_2609_25101

/-! ### Private interval-counting helper for finite Boolean lattices -/

section IntervalHelper

variable {α : Type*} [DecidableEq α]

private lemma card_eq_two_pow_card_sdiff_of_mem_iff {ℱ : Finset (Finset α)} {A B : Finset α}
    (hAB : A ⊆ B) (hmem : ∀ S, S ∈ ℱ ↔ A ⊆ S ∧ S ⊆ B) :
    #ℱ = 2 ^ #(B \ A) := by
  have hEq : ℱ = (B \ A).powerset.image (fun D ↦ A ∪ D) := by
    ext S
    rw [hmem, mem_image]
    refine ⟨fun ⟨hAS, hSB⟩ ↦ ⟨S \ A, mem_powerset.mpr (sdiff_subset_sdiff hSB Subset.rfl),
      union_sdiff_of_subset hAS⟩, ?_⟩
    rintro ⟨D, hD, rfl⟩
    have hDBA : D ⊆ B \ A := mem_powerset.mp hD
    exact ⟨subset_union_left, union_subset hAB (hDBA.trans sdiff_subset)⟩
  have hinj : Set.InjOn (fun D ↦ A ∪ D) ((B \ A).powerset : Set (Finset α)) := by
    intro D₁ hD₁ D₂ hD₂ hU
    have hd₁ : Disjoint A D₁ := disjoint_sdiff_self_right.mono_right (mem_powerset.mp hD₁)
    have hd₂ : Disjoint A D₂ := disjoint_sdiff_self_right.mono_right (mem_powerset.mp hD₂)
    have hs : (A ∪ D₁) \ A = (A ∪ D₂) \ A := congrArg (· \ A) hU
    rwa [union_sdiff_cancel_left hd₁, union_sdiff_cancel_left hd₂] at hs
  rw [hEq, card_image_of_injOn hinj, card_powerset]

end IntervalHelper

/-! ### 1. Explicit grid cloning map and free-choice collapse -/

section GridCloningDefs

/-- The `j`-th inherited coordinate block `Y_j = V × {j} × Fin t` inside `V × Fin r × Fin t`. -/
def gridBlock (V : Type*) [Fintype V] (r t : ℕ) (j : Fin r) : Finset (V × Fin r × Fin t) :=
  univ ×ˢ {j} ×ˢ univ

/-- Definitional unfolding of `gridBlock`. -/
theorem gridBlock_def (V : Type*) [Fintype V] (r t : ℕ) (j : Fin r) :
    gridBlock V r t j = univ ×ˢ {j} ×ˢ univ := rfl

/-- The block `{v} × Fin r × Fin t` of all `r * t` cloned copies of a coordinate `v : V`. -/
def gridCloneBlock {V : Type*} (r t : ℕ) (v : V) : Finset (V × Fin r × Fin t) :=
  {v} ×ˢ univ ×ˢ univ

/-- Definitional unfolding of `gridCloneBlock`. -/
theorem gridCloneBlock_def {V : Type*} (r t : ℕ) (v : V) :
    gridCloneBlock r t v = {v} ×ˢ univ ×ˢ univ := rfl

/-- The explicit grid cloning map `E(A) = A × Fin r × Fin t` sending a subset `A ⊆ V` to all copies
of its elements across `Fin r × Fin t`. -/
def gridCloneSet {V : Type*} (r t : ℕ) (A : Finset V) : Finset (V × Fin r × Fin t) :=
  A ×ˢ univ ×ˢ univ

/-- Definitional unfolding of `gridCloneSet`. -/
theorem gridCloneSet_def {V : Type*} (r t : ℕ) (A : Finset V) :
    gridCloneSet r t A = A ×ˢ univ ×ˢ univ := rfl

/-- The elementwise cloned set family `E(ℋ) = {E(A) | A ∈ ℋ}` on `V × Fin r × Fin t`. -/
def gridCloneFamily {V : Type*} [DecidableEq V] (r t : ℕ) (ℋ : Finset (Finset V)) :
    Finset (Finset (V × Fin r × Fin t)) :=
  ℋ.image (gridCloneSet r t)

/-- Definitional unfolding of `gridCloneFamily`. -/
theorem gridCloneFamily_def {V : Type*} [DecidableEq V] (r t : ℕ) (ℋ : Finset (Finset V)) :
    gridCloneFamily r t ℋ = ℋ.image (gridCloneSet r t) := rfl

/-- Membership in `gridBlock V r t j` depends only on the `Fin r`-block index. -/
@[simp, grind =]
theorem mem_gridBlock {V : Type*} [Fintype V] {r t : ℕ} {j : Fin r} {y : V × Fin r × Fin t} :
    y ∈ gridBlock V r t j ↔ y.2.1 = j := by
  rcases y with ⟨v, i, ℓ⟩
  simp [gridBlock_def, eq_comm]

/-- Membership in `gridCloneBlock r t v` holds iff the first coordinate equals `v`. -/
@[simp, grind =]
theorem mem_gridCloneBlock {V : Type*} {r t : ℕ} {v : V} {y : V × Fin r × Fin t} :
    y ∈ gridCloneBlock r t v ↔ y.1 = v := by
  rcases y with ⟨u, i, ℓ⟩
  simp [gridCloneBlock_def, eq_comm]

/-- Membership in `gridCloneSet r t A` holds iff the ancestor coordinate lies in `A`. -/
@[simp, grind =]
theorem mem_gridCloneSet {V : Type*} {r t : ℕ} {A : Finset V} {y : V × Fin r × Fin t} :
    y ∈ gridCloneSet r t A ↔ y.1 ∈ A := by
  simp [gridCloneSet_def]

/-- Each grid block `Y_j = V × {j} × Fin t` has cardinality `Fintype.card V * t`. -/
theorem card_gridBlock (V : Type*) [Fintype V] (r t : ℕ) (j : Fin r) :
    #(gridBlock V r t j) = Fintype.card V * t := by
  simp [gridBlock_def]

/-- Distinct block indices yield disjoint grid blocks `gridBlock V r t j`. -/
theorem pairwise_disjoint_gridBlock (V : Type*) [Fintype V] (r t : ℕ) :
    Pairwise (Disjoint on gridBlock V r t) := by
  intro j₁ j₂ hne
  rw [Function.onFun, disjoint_left]
  intro y hy₁ hy₂
  rw [mem_gridBlock] at hy₁ hy₂
  exact hne (hy₁.symm.trans hy₂)

/-- The grid blocks `gridBlock V r t j` cover the entire product ground set `V × Fin r × Fin t`. -/
theorem biUnion_gridBlock_eq_univ (V : Type*) [Fintype V] [DecidableEq V] (r t : ℕ) :
    univ.biUnion (gridBlock V r t) = univ := by ext y; simp

end GridCloningDefs

section GridCloningProperties

variable {V : Type*}

/-- `gridCloneSet r t` agrees with the general block blow-up `blowupSet (gridCloneBlock r t)`. -/
theorem gridCloneSet_eq_blowupSet [DecidableEq V] (r t : ℕ) (A : Finset V) :
    gridCloneSet r t A = blowupSet (gridCloneBlock r t) A := by ext y; simp [blowupSet_def]

/-- `gridCloneFamily r t` agrees with `blowupFamily (gridCloneBlock r t)`. -/
theorem gridCloneFamily_eq_blowupFamily [DecidableEq V] (r t : ℕ) (ℋ : Finset (Finset V)) :
    gridCloneFamily r t ℋ = blowupFamily (gridCloneBlock r t) ℋ := by
  rw [gridCloneFamily_def, blowupFamily_def, funext (gridCloneSet_eq_blowupSet r t)]

/-- When `1 ≤ r` and `1 ≤ t`, the single-coordinate clone blocks `gridCloneBlock r t` form a
coordinate blow-up partitioning `univ : Finset (V × Fin r × Fin t)`. -/
theorem isCoordBlowup_gridCloneBlock [Fintype V] [DecidableEq V] {r t : ℕ} (hr : 1 ≤ r)
    (ht : 1 ≤ t) : IsCoordBlowup (gridCloneBlock (V := V) r t) univ := by
  rw [isCoordBlowup_iff]
  refine ⟨fun v ↦ ⟨(v, ⟨0, hr⟩, ⟨0, ht⟩), by simp⟩, ?_, by ext y; simp⟩
  intro v₁ v₂ hne
  rw [Function.onFun, disjoint_left]
  intro y hy₁ hy₂
  rw [mem_gridCloneBlock] at hy₁ hy₂
  exact hne (hy₁.symm.trans hy₂)

/-- For `2 ≤ r` and `1 ≤ t`, the set cloning map `gridCloneSet r t` is injective. -/
theorem gridCloneSet_injective {r t : ℕ} (hr : 2 ≤ r) (ht : 1 ≤ t) :
    Injective (gridCloneSet (V := V) r t) := by
  intro A₁ A₂ hEq
  ext v
  simpa using congrArg ((v, (⟨0, by omega⟩ : Fin r), (⟨0, ht⟩ : Fin t)) ∈ ·) hEq

/-- The grid cloning map sends `∅` to `∅`. -/
@[simp]
theorem gridCloneSet_empty (r t : ℕ) : gridCloneSet (V := V) r t ∅ = ∅ := by ext y; simp

/-- The grid cloning map commutes with binary set union. -/
@[simp]
theorem gridCloneSet_union [DecidableEq V] (r t : ℕ) (A B : Finset V) :
    gridCloneSet r t (A ∪ B) = gridCloneSet r t A ∪ gridCloneSet r t B := by ext y; simp

/-- Applying `gridCloneFamily r t` preserves family inclusion. -/
theorem gridCloneFamily_mono [DecidableEq V] {r t : ℕ} {ℋ₁ ℋ₂ : Finset (Finset V)}
    (h : ℋ₁ ⊆ ℋ₂) : gridCloneFamily r t ℋ₁ ⊆ gridCloneFamily r t ℋ₂ := by
  rw [gridCloneFamily_def, gridCloneFamily_def]
  exact image_subset_image h

/-- Applying `gridCloneFamily r t` preserves binary union-closure. -/
theorem supClosed_gridCloneFamily [DecidableEq V] {r t : ℕ} {ℋ : Finset (Finset V)}
    (hℋ : SupClosed (ℋ : Set (Finset V))) :
    SupClosed (gridCloneFamily r t ℋ : Set (Finset (V × Fin r × Fin t))) := by
  rw [gridCloneFamily_eq_blowupFamily]
  exact supClosed_blowupFamily hℋ

/-- For `2 ≤ r` and `1 ≤ t`, `∅` lies in `gridCloneFamily r t ℋ` if and only if `∅ ∈ ℋ`. -/
theorem empty_mem_gridCloneFamily_iff [DecidableEq V] {r t : ℕ} (hr : 2 ≤ r) (ht : 1 ≤ t)
    {ℋ : Finset (Finset V)} : ∅ ∈ gridCloneFamily r t ℋ ↔ ∅ ∈ ℋ := by
  rw [gridCloneFamily_def, mem_image]
  refine ⟨fun ⟨A, hA, hEq⟩ ↦ ?_, fun h0 ↦ ⟨∅, h0, gridCloneSet_empty r t⟩⟩
  have hA0 : A = ∅ := gridCloneSet_injective hr ht (hEq.trans (gridCloneSet_empty r t).symm)
  exact hA0 ▸ hA

/-- Applying `gridCloneFamily r t` to every stage of a monotone family chain preserves
monotonicity. -/
theorem monotone_comp_gridCloneFamily {ι : Type*} [Preorder ι] [DecidableEq V] (r t : ℕ)
    {ℱ : ι → Finset (Finset V)} (hℱ : Monotone ℱ) :
    Monotone (fun i ↦ gridCloneFamily r t (ℱ i)) :=
  fun _ _ hij ↦ gridCloneFamily_mono (hℱ hij)

/-- For `2 ≤ r` and `1 ≤ t`, `gridCloneFamily r t` preserves family cardinality. -/
theorem card_gridCloneFamily [DecidableEq V] {r t : ℕ} (hr : 2 ≤ r) (ht : 1 ≤ t)
    (ℋ : Finset (Finset V)) : #(gridCloneFamily r t ℋ) = #ℋ := by
  rw [gridCloneFamily_def]
  exact card_image_of_injective ℋ (gridCloneSet_injective hr ht)

private lemma coordSlice_gridCloneFamily [DecidableEq V] (r t : ℕ) (ℋ : Finset (Finset V))
    (y : V × Fin r × Fin t) :
    coordSlice (gridCloneFamily r t ℋ) y = gridCloneFamily r t (coordSlice ℋ y.1) := by
  ext X
  simp only [mem_coordSlice, gridCloneFamily_def, mem_image]
  refine ⟨fun ⟨⟨A, hA, hAX⟩, hyX⟩ ↦ ?_, fun ⟨A, ⟨hA, hyA⟩, hAX⟩ ↦ ?_⟩
  · subst hAX
    exact ⟨A, ⟨hA, mem_gridCloneSet.mp hyX⟩, rfl⟩
  · subst hAX
    exact ⟨⟨A, hA, rfl⟩, mem_gridCloneSet.mpr hyA⟩

/-- For `2 ≤ r`, `1 ≤ t`, and a nonempty set family `ℋ`, every copy `y : V × Fin r × Fin t` has the
same normalized coordinate frequency in `gridCloneFamily r t ℋ` as `y.1` has in `ℋ`. -/
theorem coordFreq_gridCloneFamily [DecidableEq V] {r t : ℕ} (hr : 2 ≤ r) (ht : 1 ≤ t)
    {ℋ : Finset (Finset V)} (hℋ : ℋ.Nonempty) (y : V × Fin r × Fin t) :
    coordFreq (gridCloneFamily r t ℋ) y = coordFreq ℋ y.1 := by
  have hcard : #(gridCloneFamily r t ℋ) = #ℋ := card_gridCloneFamily hr ht ℋ
  have hslice : #(coordSlice (gridCloneFamily r t ℋ) y) = #(coordSlice ℋ y.1) := by
    rw [coordSlice_gridCloneFamily, card_gridCloneFamily hr ht]
  have hne : (#ℋ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hℋ.card_pos.ne'
  have hne' : (#(gridCloneFamily r t ℋ) : ℝ) ≠ 0 := by rwa [hcard]
  rw [coordFreq_def, coordFreq_def, div_eq_div_iff hne' hne, hslice, hcard]

/-- Combined cardinality and coordinate-frequency preservation for `gridCloneFamily r t` on a
nonempty set family `ℋ`. -/
theorem card_and_coordFreq_gridCloneFamily [DecidableEq V] {r t : ℕ} (hr : 2 ≤ r) (ht : 1 ≤ t)
    {ℋ : Finset (Finset V)} (hℋ : ℋ.Nonempty) (y : V × Fin r × Fin t) :
    #(gridCloneFamily r t ℋ) = #ℋ ∧
      coordFreq (gridCloneFamily r t ℋ) y = coordFreq ℋ y.1 :=
  ⟨card_gridCloneFamily hr ht ℋ, coordFreq_gridCloneFamily hr ht hℋ y⟩

end GridCloningProperties

section GridCloneCollapse

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Free-choice collapse under union with a nonempty cloned set: as `C` ranges over subsets of
`gridBlock V r t j`, the distinct unions `gridCloneSet r t A ∪ C` number exactly
`2 ^ ((Fintype.card V - #A) * t)`, which is at most `2 ^ (Fintype.card V * t - t)`. -/
theorem card_image_gridCloneSet_union_powerset_eq_and_le {r t : ℕ} {A : Finset V}
    (hA : A.Nonempty) (j : Fin r) :
    #((gridBlock V r t j).powerset.image (fun C ↦ gridCloneSet r t A ∪ C)) =
        2 ^ ((Fintype.card V - #A) * t) ∧
      #((gridBlock V r t j).powerset.image (fun C ↦ gridCloneSet r t A ∪ C)) ≤
        2 ^ (Fintype.card V * t - t) := by
  have hmem : ∀ S, S ∈ (gridBlock V r t j).powerset.image (fun C ↦ gridCloneSet r t A ∪ C) ↔
      gridCloneSet r t A ⊆ S ∧ S ⊆ gridCloneSet r t A ∪ gridBlock V r t j := by
    intro S
    rw [mem_image]
    refine ⟨?_, fun ⟨hAS, hSB⟩ ↦ ⟨S ∩ gridBlock V r t j, mem_powerset.mpr inter_subset_right, ?_⟩⟩
    · rintro ⟨C, hC, rfl⟩
      exact ⟨subset_union_left,
        union_subset subset_union_left ((mem_powerset.mp hC).trans subset_union_right)⟩
    · ext y
      simp only [mem_union, mem_inter]
      exact ⟨fun h ↦ h.elim (fun hyA ↦ hAS hyA) And.left,
        fun hyS ↦ (mem_union.mp (hSB hyS)).elim Or.inl (fun hyB ↦ Or.inr ⟨hyS, hyB⟩)⟩
  have hcard_eq : #((gridBlock V r t j).powerset.image (fun C ↦ gridCloneSet r t A ∪ C)) =
      2 ^ ((Fintype.card V - #A) * t) := by
    rw [card_eq_two_pow_card_sdiff_of_mem_iff subset_union_left hmem]
    have hsdiff : (gridCloneSet r t A ∪ gridBlock V r t j) \ gridCloneSet r t A =
        (univ \ A) ×ˢ {j} ×ˢ univ := by
      ext ⟨v, i, ℓ⟩
      simp [and_comm, eq_comm]
    rw [hsdiff, card_product, card_product, card_sdiff_of_subset (subset_univ A), card_univ,
      card_singleton, one_mul, card_univ, Fintype.card_fin]
  refine ⟨hcard_eq, ?_⟩
  rw [hcard_eq]
  have hexp : (Fintype.card V - #A) * t ≤ Fintype.card V * t - t := by
    rw [Nat.sub_mul]
    have ht_le : t ≤ #A * t := by simpa using Nat.mul_le_mul_right t hA.card_pos
    exact Nat.sub_le_sub_left ht_le (Fintype.card V * t)
  exact Nat.pow_le_pow_right (by omega) hexp

/-- For any nonempty `A ⊆ V` and `j : Fin r`, the family of unions `{E(A) ∪ C | C ⊆ Y_j}` has
cardinality `2 ^ ((Fintype.card V - #A) * t)`. -/
theorem card_image_gridCloneSet_union_powerset {r t : ℕ} {A : Finset V} (hA : A.Nonempty)
    (j : Fin r) :
    #((gridBlock V r t j).powerset.image (fun C ↦ gridCloneSet r t A ∪ C)) =
      2 ^ ((Fintype.card V - #A) * t) :=
  (card_image_gridCloneSet_union_powerset_eq_and_le hA j).1

/-- For any nonempty `A ⊆ V` and `j : Fin r`, the family of unions `{E(A) ∪ C | C ⊆ Y_j}` has
cardinality at most `2 ^ (Fintype.card V * t - t)`. -/
theorem card_image_gridCloneSet_union_powerset_le {r t : ℕ} {A : Finset V} (hA : A.Nonempty)
    (j : Fin r) :
    #((gridBlock V r t j).powerset.image (fun C ↦ gridCloneSet r t A ∪ C)) ≤
      2 ^ (Fintype.card V * t - t) :=
  (card_image_gridCloneSet_union_powerset_eq_and_le hA j).2

end GridCloneCollapse

/-! ### 2. Extended ground set, auxiliary blocks, and principal classes -/

section PrincipalParams

/-- Size `s = (n + 1) * t` of each newly introduced auxiliary coordinate block `X_j` over an old
ground set of cardinality `n`. -/
def principalAuxSize (n t : ℕ) : ℕ := (n + 1) * t

/-- Definitional unfolding of `principalAuxSize`. -/
theorem principalAuxSize_def (n t : ℕ) : principalAuxSize n t = (n + 1) * t := rfl

/-- Common cardinality `L = 2 ^ ((r - 1) * s + n * t)` of each principal class `𝒫_j`. -/
def principalClassSize (n r t : ℕ) : ℕ :=
  2 ^ ((r - 1) * principalAuxSize n t + n * t)

/-- Definitional unfolding of `principalClassSize`. -/
theorem principalClassSize_def (n r t : ℕ) :
    principalClassSize n r t = 2 ^ ((r - 1) * principalAuxSize n t + n * t) := rfl

/-- The principal-class cardinality parameter `principalClassSize n r t` is strictly positive. -/
theorem principalClassSize_pos (n r t : ℕ) : 0 < principalClassSize n r t := by
  rw [principalClassSize_def]
  positivity

end PrincipalParams

section ExtGroundDefs

/-- The disjoint-union ambient ground type `Y ⊕ X` for one rare-coordinate extension step over `V`
with `r` blocks and multiplicity `t`, combining inherited coordinates `V × Fin r × Fin t` and
auxiliary coordinates `Fin r × Fin (principalAuxSize (Fintype.card V) t)`. -/
abbrev ExtGround (V : Type*) [Fintype V] (r t : ℕ) : Type _ :=
  (V × Fin r × Fin t) ⊕ (Fin r × Fin (principalAuxSize (Fintype.card V) t))

/-- The full inherited coordinate subset `Y` inside `ExtGround V r t`. -/
def inheritedSet (V : Type*) [Fintype V] (r t : ℕ) : Finset (ExtGround V r t) :=
  univ.map Embedding.inl

/-- Definitional unfolding of `inheritedSet`. -/
theorem inheritedSet_def (V : Type*) [Fintype V] (r t : ℕ) :
    inheritedSet V r t = univ.map Embedding.inl := rfl

/-- The `j`-th inherited coordinate block `Y_j` embedded into `ExtGround V r t`. -/
def inheritedBlock (V : Type*) [Fintype V] (r t : ℕ) (j : Fin r) : Finset (ExtGround V r t) :=
  (gridBlock V r t j).map Embedding.inl

/-- Definitional unfolding of `inheritedBlock`. -/
theorem inheritedBlock_def (V : Type*) [Fintype V] (r t : ℕ) (j : Fin r) :
    inheritedBlock V r t j = (gridBlock V r t j).map Embedding.inl := rfl

/-- The full auxiliary coordinate subset `X` inside `ExtGround V r t`. -/
def auxSet (V : Type*) [Fintype V] (r t : ℕ) : Finset (ExtGround V r t) :=
  univ.map Embedding.inr

/-- Definitional unfolding of `auxSet`. -/
theorem auxSet_def (V : Type*) [Fintype V] (r t : ℕ) :
    auxSet V r t = univ.map Embedding.inr := rfl

/-- The `j`-th auxiliary coordinate block `X_j` of size `principalAuxSize (Fintype.card V) t`
embedded into `ExtGround V r t`. -/
def auxBlock (V : Type*) [Fintype V] (r t : ℕ) (j : Fin r) : Finset (ExtGround V r t) :=
  ({j} ×ˢ univ).map Embedding.inr

/-- Definitional unfolding of `auxBlock`. -/
theorem auxBlock_def (V : Type*) [Fintype V] (r t : ℕ) (j : Fin r) :
    auxBlock V r t j = ({j} ×ˢ univ).map Embedding.inr := rfl

/-- The block of all cloned copies of `v : V` embedded in the inherited part of
`ExtGround V r t`. -/
def extCloneBlock (V : Type*) [Fintype V] (r t : ℕ) (v : V) : Finset (ExtGround V r t) :=
  (gridCloneBlock r t v).map Embedding.inl

/-- Definitional unfolding of `extCloneBlock`. -/
theorem extCloneBlock_def (V : Type*) [Fintype V] (r t : ℕ) (v : V) :
    extCloneBlock V r t v = (gridCloneBlock r t v).map Embedding.inl := rfl

/-- The set cloning map `E(A)` into `ExtGround V r t`, defined as `blowupSet` along
`extCloneBlock V r t`. -/
def extCloneSet {V : Type*} [Fintype V] [DecidableEq V] (r t : ℕ) (A : Finset V) :
    Finset (ExtGround V r t) :=
  blowupSet (extCloneBlock V r t) A

/-- Definitional unfolding of `extCloneSet`. -/
theorem extCloneSet_def {V : Type*} [Fintype V] [DecidableEq V] (r t : ℕ) (A : Finset V) :
    extCloneSet r t A = blowupSet (extCloneBlock V r t) A := rfl

/-- The family cloning map `E(ℋ)` into `ExtGround V r t`, defined as `blowupFamily` along
`extCloneBlock V r t`. -/
def extCloneFamily {V : Type*} [Fintype V] [DecidableEq V] (r t : ℕ) (ℋ : Finset (Finset V)) :
    Finset (Finset (ExtGround V r t)) :=
  blowupFamily (extCloneBlock V r t) ℋ

/-- Definitional unfolding of `extCloneFamily`. -/
theorem extCloneFamily_def {V : Type*} [Fintype V] [DecidableEq V] (r t : ℕ)
    (ℋ : Finset (Finset V)) :
    extCloneFamily r t ℋ = blowupFamily (extCloneBlock V r t) ℋ := rfl

@[simp, grind =]
theorem mem_inheritedSet {V : Type*} [Fintype V] {r t : ℕ} {z : ExtGround V r t} :
    z ∈ inheritedSet V r t ↔ ∃ y, Sum.inl y = z := by
  rw [inheritedSet_def, mem_map]
  simp only [mem_univ, Embedding.inl_apply, true_and]

@[simp, grind =]
theorem mem_inheritedBlock {V : Type*} [Fintype V] {r t : ℕ} {j : Fin r} {z : ExtGround V r t} :
    z ∈ inheritedBlock V r t j ↔ ∃ y, y.2.1 = j ∧ Sum.inl y = z := by
  rw [inheritedBlock_def, mem_map]
  simp only [mem_gridBlock, Embedding.inl_apply]

@[simp, grind =]
theorem mem_auxSet {V : Type*} [Fintype V] {r t : ℕ} {z : ExtGround V r t} :
    z ∈ auxSet V r t ↔ ∃ x, Sum.inr x = z := by
  rw [auxSet_def, mem_map]
  simp only [mem_univ, Embedding.inr_apply, true_and]

@[simp, grind =]
theorem mem_auxBlock {V : Type*} [Fintype V] {r t : ℕ} {j : Fin r} {z : ExtGround V r t} :
    z ∈ auxBlock V r t j ↔ ∃ x, x.1 = j ∧ Sum.inr x = z := by
  rw [auxBlock_def, mem_map]
  simp only [mem_product, mem_singleton, mem_univ, and_true, Embedding.inr_apply]

@[simp, grind =]
theorem mem_extCloneBlock {V : Type*} [Fintype V] {r t : ℕ} {v : V} {z : ExtGround V r t} :
    z ∈ extCloneBlock V r t v ↔ ∃ y, y.1 = v ∧ Sum.inl y = z := by
  rw [extCloneBlock_def, mem_map]
  simp only [mem_gridCloneBlock, Embedding.inl_apply]

@[simp, grind =]
theorem mem_extCloneSet {V : Type*} [Fintype V] [DecidableEq V] {r t : ℕ} {A : Finset V}
    {z : ExtGround V r t} :
    z ∈ extCloneSet r t A ↔ ∃ y, y.1 ∈ A ∧ Sum.inl y = z := by
  rw [extCloneSet_def, blowupSet_def, mem_biUnion]
  refine ⟨fun ⟨v, hvA, hzv⟩ ↦ ?_,
    fun ⟨y, hyA, hyz⟩ ↦ ⟨y.1, hyA, mem_extCloneBlock.mpr ⟨y, rfl, hyz⟩⟩⟩
  obtain ⟨y, rfl, hyz⟩ := mem_extCloneBlock.mp hzv
  exact ⟨y, hvA, hyz⟩

/-- `extCloneSet r t A` is the `Sum.inl`-embedding of `gridCloneSet r t A`. -/
theorem extCloneSet_eq_map_gridCloneSet {V : Type*} [Fintype V] [DecidableEq V] (r t : ℕ)
    (A : Finset V) :
    extCloneSet r t A = (gridCloneSet r t A).map Embedding.inl := by ext z; simp

/-- The inherited set `Y` and auxiliary set `X` in `ExtGround V r t` are disjoint. -/
theorem disjoint_inheritedSet_auxSet (V : Type*) [Fintype V] (r t : ℕ) :
    Disjoint (inheritedSet V r t) (auxSet V r t) := by
  rw [disjoint_left]
  intro z hz₁ hz₂
  obtain ⟨y, rfl⟩ := mem_inheritedSet.mp hz₁
  obtain ⟨x, hx⟩ := mem_auxSet.mp hz₂
  cases hx

/-- The inherited set `Y` and auxiliary set `X` cover all of `ExtGround V r t`. -/
theorem inheritedSet_union_auxSet (V : Type*) [Fintype V] [DecidableEq V] (r t : ℕ) :
    inheritedSet V r t ∪ auxSet V r t = univ := by ext z; cases z <;> simp

/-- For `2 ≤ r` and `1 ≤ t`, `extCloneBlock V r t` forms a coordinate blow-up onto
`inheritedSet V r t`. -/
theorem isCoordBlowup_extCloneBlock {V : Type*} [Fintype V] [DecidableEq V] {r t : ℕ}
    (hr : 2 ≤ r) (ht : 1 ≤ t) :
    IsCoordBlowup (extCloneBlock V r t) (inheritedSet V r t) := by
  rw [isCoordBlowup_iff]
  refine ⟨fun v ↦ ⟨Sum.inl (v, ⟨0, by omega⟩, ⟨0, ht⟩), by simp⟩, ?_,
    by ext z; cases z <;> simp⟩
  intro v₁ v₂ hne
  rw [Function.onFun, disjoint_left]
  intro z hz₁ hz₂
  obtain ⟨y₁, rfl, rfl⟩ := mem_extCloneBlock.mp hz₁
  obtain ⟨y₂, hy₂, hEq⟩ := mem_extCloneBlock.mp hz₂
  cases hEq
  exact hne hy₂

/-- Cardinality of the ambient ground type `ExtGround V r t`. -/
theorem card_extGround (V : Type*) [Fintype V] (r t : ℕ) :
    Fintype.card (ExtGround V r t) =
      r * Fintype.card V * t + r * principalAuxSize (Fintype.card V) t := by
  dsimp [ExtGround]
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
  ring

/-- Each embedded inherited block `Y_j` has cardinality `Fintype.card V * t`. -/
theorem card_inheritedBlock (V : Type*) [Fintype V] (r t : ℕ) (j : Fin r) :
    #(inheritedBlock V r t j) = Fintype.card V * t := by
  rw [inheritedBlock_def, card_map, card_gridBlock]

/-- Each auxiliary block `X_j` has cardinality `principalAuxSize (Fintype.card V) t`. -/
theorem card_auxBlock (V : Type*) [Fintype V] (r t : ℕ) (j : Fin r) :
    #(auxBlock V r t j) = principalAuxSize (Fintype.card V) t := by
  simp [auxBlock_def]

/-- Distinct indices yield disjoint inherited blocks `inheritedBlock V r t j`. -/
theorem pairwise_disjoint_inheritedBlock (V : Type*) [Fintype V] (r t : ℕ) :
    Pairwise (Disjoint on inheritedBlock V r t) := by
  intro j₁ j₂ hne
  rw [Function.onFun, disjoint_left]
  intro z hz₁ hz₂
  obtain ⟨y₁, rfl, rfl⟩ := mem_inheritedBlock.mp hz₁
  obtain ⟨y₂, hy₂, hEq⟩ := mem_inheritedBlock.mp hz₂
  cases hEq
  exact hne hy₂

/-- Distinct indices yield disjoint auxiliary blocks `auxBlock V r t j`. -/
theorem pairwise_disjoint_auxBlock (V : Type*) [Fintype V] (r t : ℕ) :
    Pairwise (Disjoint on auxBlock V r t) := by
  intro j₁ j₂ hne
  rw [Function.onFun, disjoint_left]
  intro z hz₁ hz₂
  obtain ⟨x₁, rfl, rfl⟩ := mem_auxBlock.mp hz₁
  obtain ⟨x₂, hx₂, hEq⟩ := mem_auxBlock.mp hz₂
  cases hEq
  exact hne hx₂

/-- The union of all inherited blocks `inheritedBlock V r t j` equals `inheritedSet V r t`. -/
theorem biUnion_inheritedBlock (V : Type*) [Fintype V] [DecidableEq V] (r t : ℕ) :
    univ.biUnion (inheritedBlock V r t) = inheritedSet V r t := by
  ext z
  cases z <;> simp

/-- The union of all auxiliary blocks `auxBlock V r t j` equals `auxSet V r t`. -/
theorem biUnion_auxBlock (V : Type*) [Fintype V] [DecidableEq V] (r t : ℕ) :
    univ.biUnion (auxBlock V r t) = auxSet V r t := by
  ext z
  cases z <;> simp

private lemma auxBlock_subset_auxSet {V : Type*} [Fintype V] {r t : ℕ} (j : Fin r) :
    auxBlock V r t j ⊆ auxSet V r t := by
  intro z hz
  obtain ⟨x, -, rfl⟩ := mem_auxBlock.mp hz
  simp

private lemma inheritedBlock_subset_inheritedSet {V : Type*} [Fintype V] {r t : ℕ} (j : Fin r) :
    inheritedBlock V r t j ⊆ inheritedSet V r t := by
  intro z hz
  obtain ⟨y, -, rfl⟩ := mem_inheritedBlock.mp hz
  simp

/-- Removing one auxiliary block `X_j` from `X` leaves
`(r - 1) * principalAuxSize (Fintype.card V) t` auxiliary coordinates. -/
theorem card_sdiff_auxBlock (V : Type*) [Fintype V] [DecidableEq V] (r t : ℕ) (j : Fin r) :
    #(auxSet V r t \ auxBlock V r t j) =
      (r - 1) * principalAuxSize (Fintype.card V) t := by
  have hcard_aux : #(auxSet V r t) = r * principalAuxSize (Fintype.card V) t := by
    simp [auxSet_def]
  rw [card_sdiff_of_subset (auxBlock_subset_auxSet j), hcard_aux, card_auxBlock, Nat.sub_one_mul]

/-- Embedded free-choice collapse in `ExtGround V r t`: as `C` varies over subsets of
`inheritedBlock V r t j`, the distinct unions `extCloneSet r t A ∪ C` for a nonempty `A ⊆ V`
number `2 ^ ((Fintype.card V - #A) * t)`, which is at most `2 ^ (Fintype.card V * t - t)`. -/
theorem card_image_extCloneSet_union_powerset_eq_and_le {V : Type*} [Fintype V] [DecidableEq V]
    {r t : ℕ} {A : Finset V} (hA : A.Nonempty) (j : Fin r) :
    #((inheritedBlock V r t j).powerset.image (fun C ↦ extCloneSet r t A ∪ C)) =
        2 ^ ((Fintype.card V - #A) * t) ∧
      #((inheritedBlock V r t j).powerset.image (fun C ↦ extCloneSet r t A ∪ C)) ≤
        2 ^ (Fintype.card V * t - t) := by
  have himg : (inheritedBlock V r t j).powerset.image (fun C ↦ extCloneSet r t A ∪ C) =
      ((gridBlock V r t j).powerset.image (fun C ↦ gridCloneSet r t A ∪ C)).image
        (Finset.map Embedding.inl) := by
    ext S
    simp only [mem_image, mem_powerset]
    refine ⟨?_, ?_⟩
    · rintro ⟨C, hC, rfl⟩
      rw [inheritedBlock_def, subset_map_iff] at hC
      obtain ⟨C₀, hC₀, rfl⟩ := hC
      refine ⟨gridCloneSet r t A ∪ C₀, ⟨C₀, hC₀, rfl⟩, ?_⟩
      rw [extCloneSet_eq_map_gridCloneSet, map_union]
    · rintro ⟨_, ⟨C₀, hC₀, rfl⟩, rfl⟩
      refine ⟨C₀.map Embedding.inl, ?_, ?_⟩
      · rw [inheritedBlock_def]
        exact map_subset_map.mpr hC₀
      · rw [extCloneSet_eq_map_gridCloneSet, map_union]
  rw [himg, card_image_of_injective _ (map_injective Embedding.inl)]
  exact card_image_gridCloneSet_union_powerset_eq_and_le hA j

/-- For any nonempty `A ⊆ V` and `j : Fin r`, the embedded unions
`{extCloneSet r t A ∪ C | C ⊆ inheritedBlock V r t j}` have cardinality
`2 ^ ((Fintype.card V - #A) * t)`. -/
theorem card_image_extCloneSet_union_powerset {V : Type*} [Fintype V] [DecidableEq V]
    {r t : ℕ} {A : Finset V} (hA : A.Nonempty) (j : Fin r) :
    #((inheritedBlock V r t j).powerset.image (fun C ↦ extCloneSet r t A ∪ C)) =
      2 ^ ((Fintype.card V - #A) * t) :=
  (card_image_extCloneSet_union_powerset_eq_and_le hA j).1

/-- For any nonempty `A ⊆ V` and `j : Fin r`, the embedded unions
`{extCloneSet r t A ∪ C | C ⊆ inheritedBlock V r t j}` have cardinality at most
`2 ^ (Fintype.card V * t - t)`. -/
theorem card_image_extCloneSet_union_powerset_le {V : Type*} [Fintype V] [DecidableEq V]
    {r t : ℕ} {A : Finset V} (hA : A.Nonempty) (j : Fin r) :
    #((inheritedBlock V r t j).powerset.image (fun C ↦ extCloneSet r t A ∪ C)) ≤
      2 ^ (Fintype.card V * t - t) :=
  (card_image_extCloneSet_union_powerset_eq_and_le hA j).2

end ExtGroundDefs

/-! ### 3. Principal classes, old-coordinate incidences, and multi-class unions -/

section PrincipalClasses

/-- The `j`-th principal class
`𝒫_j = {X_j ∪ B ∪ C | B ⊆ X \ X_j, C ⊆ Y_j}` inside `ExtGround V r t`. -/
def principalClass (V : Type*) [Fintype V] [DecidableEq V] (r t : ℕ) (j : Fin r) :
    Finset (Finset (ExtGround V r t)) :=
  (((auxSet V r t \ auxBlock V r t j).powerset) ×ˢ (inheritedBlock V r t j).powerset).image
    (fun BC ↦ auxBlock V r t j ∪ BC.1 ∪ BC.2)

/-- Definitional unfolding of `principalClass`. -/
theorem principalClass_def (V : Type*) [Fintype V] [DecidableEq V] (r t : ℕ) (j : Fin r) :
    principalClass V r t j =
      (((auxSet V r t \ auxBlock V r t j).powerset) ×ˢ (inheritedBlock V r t j).powerset).image
        (fun BC ↦ auxBlock V r t j ∪ BC.1 ∪ BC.2) := rfl

/-- The union `𝒫 = ⋃_{j : Fin r} 𝒫_j` of all `r` principal classes. -/
def principalUnion (V : Type*) [Fintype V] [DecidableEq V] (r t : ℕ) :
    Finset (Finset (ExtGround V r t)) :=
  univ.biUnion (principalClass V r t)

/-- Definitional unfolding of `principalUnion`. -/
theorem principalUnion_def (V : Type*) [Fintype V] [DecidableEq V] (r t : ℕ) :
    principalUnion V r t = univ.biUnion (principalClass V r t) := rfl

/-- The family `𝒰_I = {⋃_{j ∈ I} P_j | ∀ j ∈ I, P_j ∈ 𝒫_j}` of unions formed by choosing one
member from each principal class indexed by `I ⊆ Fin r`. -/
def classMultiUnion (V : Type*) [Fintype V] [DecidableEq V] (r t : ℕ) (I : Finset (Fin r)) :
    Finset (Finset (ExtGround V r t)) :=
  (I.pi (fun j ↦ principalClass V r t j)).image (fun P ↦ I.attach.biUnion (fun j ↦ P j.1 j.2))

/-- Definitional unfolding of `classMultiUnion`. -/
theorem classMultiUnion_def (V : Type*) [Fintype V] [DecidableEq V] (r t : ℕ)
    (I : Finset (Fin r)) :
    classMultiUnion V r t I =
      (I.pi (fun j ↦ principalClass V r t j)).image
        (fun P ↦ I.attach.biUnion (fun j ↦ P j.1 j.2)) := rfl

/-- Interval characterization of `principalClass`: a set `P` belongs to `𝒫_j` if and only if
`X_j ⊆ P` and `P ⊆ X ∪ Y_j`. -/
@[grind =]
theorem mem_principalClass_iff {V : Type*} [Fintype V] [DecidableEq V] {r t : ℕ} {j : Fin r}
    {P : Finset (ExtGround V r t)} :
    P ∈ principalClass V r t j ↔
      auxBlock V r t j ⊆ P ∧ P ⊆ auxSet V r t ∪ inheritedBlock V r t j := by
  rw [principalClass_def, mem_image]
  refine ⟨?_, fun ⟨hsubP, hPsub⟩ ↦ ?_⟩
  · rintro ⟨⟨B, C⟩, hBC, rfl⟩
    rw [mem_product, mem_powerset, mem_powerset] at hBC
    refine ⟨subset_union_left.trans subset_union_left, ?_⟩
    exact union_subset
      (union_subset ((auxBlock_subset_auxSet j).trans subset_union_left)
        (hBC.1.trans (sdiff_subset.trans subset_union_left)))
      (hBC.2.trans subset_union_right)
  · refine ⟨(P ∩ (auxSet V r t \ auxBlock V r t j), P ∩ inheritedBlock V r t j),
      mem_product.mpr ⟨mem_powerset.mpr inter_subset_right,
        mem_powerset.mpr inter_subset_right⟩, ?_⟩
    ext z
    simp only [mem_union, mem_inter, mem_sdiff]
    refine ⟨fun h ↦ ?_, fun hzP ↦ ?_⟩
    · rcases h with (hzXj | ⟨hzP, -⟩) | ⟨hzP, -⟩
      · exact hsubP hzXj
      · exact hzP
      · exact hzP
    · rcases mem_union.mp (hPsub hzP) with hzX | hzYj
      · by_cases hzXj : z ∈ auxBlock V r t j
        · exact Or.inl (Or.inl hzXj)
        · exact Or.inl (Or.inr ⟨hzP, hzX, hzXj⟩)
      · exact Or.inr ⟨hzP, hzYj⟩

@[simp, grind =]
theorem mem_principalUnion {V : Type*} [Fintype V] [DecidableEq V] {r t : ℕ}
    {P : Finset (ExtGround V r t)} :
    P ∈ principalUnion V r t ↔ ∃ j : Fin r, P ∈ principalClass V r t j := by
  simp [principalUnion_def]

/-- Interval characterization of `classMultiUnion`: for nonempty `I ⊆ Fin r`, a set `U` belongs to
`𝒰_I` if and only if `⋃_{j ∈ I} X_j ⊆ U` and `U ⊆ X ∪ ⋃_{j ∈ I} Y_j`. -/
@[grind =]
theorem mem_classMultiUnion_iff {V : Type*} [Fintype V] [DecidableEq V] {r t : ℕ}
    {I : Finset (Fin r)} (hI : I.Nonempty) {U : Finset (ExtGround V r t)} :
    U ∈ classMultiUnion V r t I ↔
      I.biUnion (auxBlock V r t) ⊆ U ∧
        U ⊆ auxSet V r t ∪ I.biUnion (inheritedBlock V r t) := by
  rw [classMultiUnion_def, mem_image]
  refine ⟨?_, fun ⟨hlow, hhigh⟩ ↦ ?_⟩
  · rintro ⟨P, hP, rfl⟩
    rw [mem_pi] at hP
    refine ⟨?_, ?_⟩
    · intro z hz
      obtain ⟨j, hjI, hzj⟩ := mem_biUnion.mp hz
      have hjP := (mem_principalClass_iff.mp (hP j hjI)).1 hzj
      exact mem_biUnion.mpr ⟨⟨j, hjI⟩, mem_attach _ _, hjP⟩
    · intro z hz
      obtain ⟨⟨j, hjI⟩, -, hzj⟩ := mem_biUnion.mp hz
      rcases mem_union.mp ((mem_principalClass_iff.mp (hP j hjI)).2 hzj) with hzX | hzYj
      · exact mem_union_left _ hzX
      · exact mem_union_right _ (mem_biUnion.mpr ⟨j, hjI, hzYj⟩)
  · refine ⟨fun j _ ↦ auxBlock V r t j ∪ (U ∩ auxSet V r t) ∪ (U ∩ inheritedBlock V r t j),
      mem_pi.mpr fun j _ ↦ mem_principalClass_iff.mpr
        ⟨subset_union_left.trans subset_union_left,
          union_subset
            (union_subset ((auxBlock_subset_auxSet j).trans subset_union_left)
              (inter_subset_right.trans subset_union_left))
            (inter_subset_right.trans subset_union_right)⟩, ?_⟩
    ext z
    simp only [mem_biUnion, mem_attach, true_and, Subtype.exists, mem_union, mem_inter]
    refine ⟨?_, fun hzU ↦ ?_⟩
    · rintro ⟨j, hjI, (hzXj | ⟨hzU, -⟩) | ⟨hzU, -⟩⟩
      · exact hlow (mem_biUnion.mpr ⟨j, hjI, hzXj⟩)
      · exact hzU
      · exact hzU
    · rcases mem_union.mp (hhigh hzU) with hzX | hzY
      · obtain ⟨j₀, hj₀⟩ := hI
        exact ⟨j₀, hj₀, Or.inl (Or.inr ⟨hzU, hzX⟩)⟩
      · obtain ⟨j, hjI, hzj⟩ := mem_biUnion.mp hzY
        exact ⟨j, hjI, Or.inr ⟨hzU, hzj⟩⟩

/-- When `1 ≤ t`, no principal class `𝒫_j` contains the empty set `∅`. -/
theorem empty_notMem_principalClass {V : Type*} [Fintype V] [DecidableEq V] {r t : ℕ}
    (ht : 1 ≤ t) (j : Fin r) : ∅ ∉ principalClass V r t j := by
  intro h0
  have hsub := (mem_principalClass_iff.mp h0).1
  have hpos : 0 < #(auxBlock V r t j) := by
    rw [card_auxBlock, principalAuxSize_def]
    exact Nat.mul_pos (Nat.succ_pos _) ht
  obtain ⟨z, hz⟩ := card_pos.mp hpos
  exact notMem_empty z (hsub hz)

/-- Every principal class `𝒫_j` is nonempty (witnessed by `auxBlock V r t j`). -/
theorem principalClass_nonempty (V : Type*) [Fintype V] [DecidableEq V] (r t : ℕ) (j : Fin r) :
    (principalClass V r t j).Nonempty :=
  ⟨auxBlock V r t j, mem_principalClass_iff.mpr
    ⟨Subset.rfl, (auxBlock_subset_auxSet j).trans subset_union_left⟩⟩

/-- Every principal class `𝒫_j` is closed under binary unions. -/
theorem supClosed_principalClass (V : Type*) [Fintype V] [DecidableEq V] (r t : ℕ) (j : Fin r) :
    SupClosed (principalClass V r t j : Set (Finset (ExtGround V r t))) := by
  rw [supClosed_coe_iff]
  intro P₁ hP₁ P₂ hP₂
  rw [mem_principalClass_iff] at hP₁ hP₂ ⊢
  exact ⟨hP₁.1.trans subset_union_left, union_subset hP₁.2 hP₂.2⟩

private lemma sdiff_auxUnion_eq {V : Type*} [Fintype V] [DecidableEq V] {r t : ℕ}
    {A Y' : Finset (ExtGround V r t)} (hAY : Disjoint Y' A) :
    (auxSet V r t ∪ Y') \ A = (auxSet V r t \ A) ∪ Y' := by
  rw [union_sdiff_distrib, sdiff_eq_self_of_disjoint hAY]

/-- Every principal class `𝒫_j` has cardinality `principalClassSize (Fintype.card V) r t`. -/
theorem card_principalClass (V : Type*) [Fintype V] [DecidableEq V] (r t : ℕ) (j : Fin r) :
    #(principalClass V r t j) = principalClassSize (Fintype.card V) r t := by
  have hdisj_YA : Disjoint (inheritedBlock V r t j) (auxBlock V r t j) :=
    (disjoint_inheritedSet_auxSet V r t).mono
      (inheritedBlock_subset_inheritedSet j) (auxBlock_subset_auxSet j)
  have hdisj_XY : Disjoint (auxSet V r t \ auxBlock V r t j) (inheritedBlock V r t j) :=
    (disjoint_inheritedSet_auxSet V r t).symm.mono
      sdiff_subset (inheritedBlock_subset_inheritedSet j)
  rw [card_eq_two_pow_card_sdiff_of_mem_iff
    ((auxBlock_subset_auxSet j).trans subset_union_left) (fun _ ↦ mem_principalClass_iff),
    sdiff_auxUnion_eq hdisj_YA, card_union_of_disjoint hdisj_XY,
    card_sdiff_auxBlock, card_inheritedBlock, principalClassSize_def]

/-- Combined statement for each principal class `𝒫_j` (`1 ≤ t`): `𝒫_j` is empty-free,
union-closed, and of cardinality `principalClassSize (Fintype.card V) r t`. -/
theorem principalClass_emptyFree_supClosed_card {V : Type*} [Fintype V] [DecidableEq V] {r t : ℕ}
    (ht : 1 ≤ t) (j : Fin r) :
    ∅ ∉ principalClass V r t j ∧
      SupClosed (principalClass V r t j : Set (Finset (ExtGround V r t))) ∧
      #(principalClass V r t j) = principalClassSize (Fintype.card V) r t :=
  ⟨empty_notMem_principalClass ht j, supClosed_principalClass V r t j,
    card_principalClass V r t j⟩

/-- Twice the number of sets in `principalUnion V r t` containing any inherited coordinate
`y ∈ inheritedSet V r t` equals `principalClassSize (Fintype.card V) r t`. -/
theorem two_mul_card_coordSlice_principalUnion {V : Type*} [Fintype V] [DecidableEq V] {r t : ℕ}
    {y : ExtGround V r t} (hy : y ∈ inheritedSet V r t) :
    2 * #(coordSlice (principalUnion V r t) y) =
      principalClassSize (Fintype.card V) r t := by
  obtain ⟨y₀, rfl⟩ := mem_inheritedSet.mp hy
  let j : Fin r := y₀.2.1
  have hy_Yj : Sum.inl y₀ ∈ inheritedBlock V r t j := mem_inheritedBlock.mpr ⟨y₀, rfl, rfl⟩
  have hy_notX : Sum.inl y₀ ∉ auxSet V r t := by simp
  have hy_notXj : Sum.inl y₀ ∉ auxBlock V r t j := fun h ↦ hy_notX (auxBlock_subset_auxSet j h)
  have hmem : ∀ P, P ∈ coordSlice (principalUnion V r t) (Sum.inl y₀) ↔
      auxBlock V r t j ∪ {Sum.inl y₀} ⊆ P ∧ P ⊆ auxSet V r t ∪ inheritedBlock V r t j := by
    intro P
    rw [mem_coordSlice, mem_principalUnion]
    refine ⟨?_, fun ⟨hlow, hhigh⟩ ↦ ⟨⟨j, mem_principalClass_iff.mpr
      ⟨subset_union_left.trans hlow, hhigh⟩⟩, hlow (mem_union_right _ (mem_singleton_self _))⟩⟩
    rintro ⟨⟨i, hiP⟩, hyP⟩
    rw [mem_principalClass_iff] at hiP
    have hij : i = j := by
      rcases mem_union.mp (hiP.2 hyP) with hyX | hyYi
      · exact False.elim (hy_notX hyX)
      · obtain ⟨y₁, hy₁, hEq⟩ := mem_inheritedBlock.mp hyYi
        cases hEq
        exact hy₁.symm
    subst hij
    exact ⟨union_subset hiP.1 (singleton_subset_iff.mpr hyP), hiP.2⟩
  have hlow_high : auxBlock V r t j ∪ {Sum.inl y₀} ⊆ auxSet V r t ∪ inheritedBlock V r t j :=
    union_subset ((auxBlock_subset_auxSet j).trans subset_union_left)
      (singleton_subset_iff.mpr (mem_union_right _ hy_Yj))
  rw [card_eq_two_pow_card_sdiff_of_mem_iff hlow_high hmem]
  set B := auxSet V r t ∪ inheritedBlock V r t j
  have hy_in_sdiff : Sum.inl y₀ ∈ B \ auxBlock V r t j :=
    mem_sdiff.mpr ⟨mem_union_right _ hy_Yj, hy_notXj⟩
  have hsdiff_erase : B \ (auxBlock V r t j ∪ {Sum.inl y₀}) =
      (B \ auxBlock V r t j).erase (Sum.inl y₀) := by
    ext z
    simp [B, mem_erase, mem_sdiff, not_or, and_left_comm]
  have hdisj_YA : Disjoint (inheritedBlock V r t j) (auxBlock V r t j) :=
    (disjoint_inheritedSet_auxSet V r t).mono
      (inheritedBlock_subset_inheritedSet j) (auxBlock_subset_auxSet j)
  have hdisj_XY : Disjoint (auxSet V r t \ auxBlock V r t j) (inheritedBlock V r t j) :=
    (disjoint_inheritedSet_auxSet V r t).symm.mono
      sdiff_subset (inheritedBlock_subset_inheritedSet j)
  have hcard_BA : #(B \ auxBlock V r t j) =
      (r - 1) * principalAuxSize (Fintype.card V) t + Fintype.card V * t := by
    rw [sdiff_auxUnion_eq hdisj_YA, card_union_of_disjoint hdisj_XY,
      card_sdiff_auxBlock, card_inheritedBlock]
  have hpos_BA : 1 ≤ #(B \ auxBlock V r t j) := card_pos.mpr ⟨Sum.inl y₀, hy_in_sdiff⟩
  rw [hsdiff_erase, card_erase_of_mem hy_in_sdiff, ← pow_succ',
    Nat.sub_add_cancel hpos_BA, hcard_BA, ← principalClassSize_def]

/-- Every inherited coordinate `y ∈ inheritedSet V r t` belongs to exactly
`principalClassSize (Fintype.card V) r t / 2` members of `principalUnion V r t`. -/
theorem card_coordSlice_principalUnion {V : Type*} [Fintype V] [DecidableEq V] {r t : ℕ}
    {y : ExtGround V r t} (hy : y ∈ inheritedSet V r t) :
    #(coordSlice (principalUnion V r t) y) =
      principalClassSize (Fintype.card V) r t / 2 := by
  rw [← two_mul_card_coordSlice_principalUnion hy, Nat.mul_div_right _ (by omega)]

/-- Real-valued form of `card_coordSlice_principalUnion`: for every `y ∈ inheritedSet V r t`,
`(#(coordSlice (principalUnion V r t) y) : ℝ) = principalClassSize (Fintype.card V) r t / 2`. -/
theorem card_coordSlice_principalUnion_real {V : Type*} [Fintype V] [DecidableEq V] {r t : ℕ}
    {y : ExtGround V r t} (hy : y ∈ inheritedSet V r t) :
    (#(coordSlice (principalUnion V r t) y) : ℝ) =
      (principalClassSize (Fintype.card V) r t : ℝ) / 2 := by
  have htwo : (2 : ℝ) * (#(coordSlice (principalUnion V r t) y) : ℝ) =
      (principalClassSize (Fintype.card V) r t : ℝ) := by
    exact_mod_cast two_mul_card_coordSlice_principalUnion hy
  rw [← htwo, mul_div_cancel_left₀ _ two_ne_zero]

/-- For any nonempty index set `I ⊆ Fin r`, the multi-class union family `classMultiUnion V r t I`
has cardinality `2 ^ ((r - #I) * principalAuxSize (Fintype.card V) t + #I * Fintype.card V * t)`. -/
theorem card_classMultiUnion {V : Type*} [Fintype V] [DecidableEq V] {r t : ℕ}
    {I : Finset (Fin r)} (hI : I.Nonempty) :
    #(classMultiUnion V r t I) =
      2 ^ ((r - #I) * principalAuxSize (Fintype.card V) t + #I * Fintype.card V * t) := by
  set A := I.biUnion (auxBlock V r t)
  set YI := I.biUnion (inheritedBlock V r t)
  have hA_sub : A ⊆ auxSet V r t :=
    biUnion_subset.mpr fun j _ ↦ auxBlock_subset_auxSet j
  have hYI_sub : YI ⊆ inheritedSet V r t :=
    biUnion_subset.mpr fun j _ ↦ inheritedBlock_subset_inheritedSet j
  have hdisj_YIA : Disjoint YI A :=
    (disjoint_inheritedSet_auxSet V r t).mono hYI_sub hA_sub
  have hdisj_XYI : Disjoint (auxSet V r t \ A) YI :=
    (disjoint_inheritedSet_auxSet V r t).symm.mono sdiff_subset hYI_sub
  have hcard_A : #A = #I * principalAuxSize (Fintype.card V) t := by
    rw [card_biUnion (fun i _ j _ hne ↦ pairwise_disjoint_auxBlock V r t hne),
      sum_const_nat (fun j _ ↦ card_auxBlock V r t j)]
  have hcard_YI : #YI = #I * Fintype.card V * t := by
    rw [card_biUnion (fun i _ j _ hne ↦ pairwise_disjoint_inheritedBlock V r t hne),
      sum_const_nat (fun j _ ↦ card_inheritedBlock V r t j), mul_assoc]
  have hcard_X : #(auxSet V r t) = r * principalAuxSize (Fintype.card V) t := by
    simp [auxSet_def]
  rw [card_eq_two_pow_card_sdiff_of_mem_iff (hA_sub.trans subset_union_left)
      (fun _ ↦ mem_classMultiUnion_iff hI),
    sdiff_auxUnion_eq hdisj_YIA, card_union_of_disjoint hdisj_XYI,
    card_sdiff_of_subset hA_sub, hcard_X, hcard_A, ← Nat.sub_mul, hcard_YI]

/-- Natural-number identity relating `card_classMultiUnion` and `principalClassSize`:
`#(classMultiUnion V r t I) * 2 ^ ((#I - 1) * t) = principalClassSize (Fintype.card V) r t`. -/
theorem card_classMultiUnion_mul_two_pow {V : Type*} [Fintype V] [DecidableEq V] {r t : ℕ}
    {I : Finset (Fin r)} (hI : I.Nonempty) :
    #(classMultiUnion V r t I) * 2 ^ ((#I - 1) * t) =
      principalClassSize (Fintype.card V) r t := by
  have hI_pos : 1 ≤ #I := hI.card_pos
  have hI_le : #I ≤ r := by simpa using card_le_univ I
  rw [card_classMultiUnion hI, ← pow_add, principalClassSize_def, principalAuxSize_def]
  congr 1
  have hsub : (r - #I) + (#I - 1) = r - 1 := by omega
  have hI_split : #I = (#I - 1) + 1 := by omega
  calc
    (r - #I) * ((Fintype.card V + 1) * t) + #I * Fintype.card V * t + (#I - 1) * t
        = (r - #I) * ((Fintype.card V + 1) * t) +
            (((#I - 1) + 1) * Fintype.card V * t + (#I - 1) * t) := by
          nth_rw 2 [hI_split]; ring
    _ = ((r - #I) + (#I - 1)) * ((Fintype.card V + 1) * t) + Fintype.card V * t := by ring
    _ = (r - 1) * ((Fintype.card V + 1) * t) + Fintype.card V * t := by rw [hsub]

/-- Real-valued form of `card_classMultiUnion_mul_two_pow`: for nonempty `I ⊆ Fin r`,
`#(classMultiUnion V r t I) = L * 2 ^ (-((#I - 1) * t))`. -/
theorem card_classMultiUnion_real {V : Type*} [Fintype V] [DecidableEq V] {r t : ℕ}
    {I : Finset (Fin r)} (hI : I.Nonempty) :
    (#(classMultiUnion V r t I) : ℝ) =
      (principalClassSize (Fintype.card V) r t : ℝ) * (2 : ℝ) ^ (-(((#I - 1) * t : ℕ) : ℤ)) := by
  have hmul : (#(classMultiUnion V r t I) : ℝ) * (2 : ℝ) ^ ((#I - 1) * t) =
      (principalClassSize (Fintype.card V) r t : ℝ) := by
    exact_mod_cast card_classMultiUnion_mul_two_pow hI
  have hpow_ne : ((2 : ℝ) ^ ((#I - 1) * t)) ≠ 0 := by positivity
  rw [← hmul, zpow_neg, zpow_natCast, mul_assoc, mul_inv_cancel₀ hpow_ne, mul_one]

end PrincipalClasses

end Papers.arxiv_2609_25101
