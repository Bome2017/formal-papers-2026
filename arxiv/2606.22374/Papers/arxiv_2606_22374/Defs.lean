module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saeed Shaebani, "On The Number of
   Irreducible FAT Colorings", arXiv:2606.22374, https://arxiv.org/abs/2606.22374v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Data.Set.Card
public import TauCeti.Order.Partition.Finpartition
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fair and Tolerant Vertex Colorings and the FAT Chromatic Number

This module formalizes Section 1 (Introduction) of Saeed Shaebani, *On The Number of Irreducible
FAT Colorings* (`arXiv:2606.22374`), on canonical `SimpleGraph V` and
`Finpartition (Set.univ : Set V)` carriers.

## Main declarations

* `Papers.arxiv_2606_22374.partOf`: unique color class of a partition of `Set.univ` containing a
  given vertex.
* `Papers.arxiv_2606_22374.singletonPartition`: finest partition `{{v} : v ∈ V}` of a finite
  vertex set into singletons.
* `Papers.arxiv_2606_22374.edgeCount`: count `e(v, S) = |N_G(v) ∩ S|` of neighbors of `v` in `S`.
* `Papers.arxiv_2606_22374.IsFatColoringWith`, `IsFatKColoring`, `IsFatColoring`: Fair and
  Tolerant (FAT) vertex colorings with explicit or existential parameters `α, β ∈ [0, 1]`.
* `Papers.arxiv_2606_22374.add_sub_one_mul_eq_one_of_isFatColoringWith`: fundamental identity
  `β + (k - 1) α = 1` when `G` possesses a vertex of positive degree.
* `Papers.arxiv_2606_22374.card_parts_le_deg_add_one_of_connected_regular`: upper bound
  `k ≤ d + 1` on the number of color classes of a FAT `k`-coloring of a connected `d`-regular
  graph with `d > 0`.
* `Papers.arxiv_2606_22374.fatColoringNumbers`, `fatChromaticNumber`: admissible FAT color counts
  `𝒜(G)` and the FAT chromatic number `χ^FAT(G)`.

## Source correspondence

* `Irreducible.tex`, Lines 75–76: `edgeCount`.
* `Irreducible.tex`, Lines 87–104: `partOf`, `IsFatColoringWith`,
  `IsFatKColoring`, `IsFatColoring`.
* `Irreducible.tex`, Lines 113–121:
  `deg_eq_beta_add_card_sub_one_mul_alpha`, `add_sub_one_mul_eq_one_of_isFatColoringWith`.
* `Irreducible.tex`, Lines 125–133: `isFatColoringWith_top`,
  `isFatKColoring_one_top`, `fatColoringNumbers`, `fatChromaticNumber`.
* `Irreducible.tex`, Lines 220–232: `alpha_pos_of_connected`,
  `card_parts_le_deg_add_one_of_connected_regular`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2606_22374

open Finset SimpleGraph

/-! ### Vertex partitions, color classes, and singleton partitions -/

section Partitions

variable {V : Type*}

/-- The unique color class (block) of a partition `P` of `Set.univ : Set V` containing vertex
`v`. -/
noncomputable def partOf (P : Finpartition (Set.univ : Set V)) (v : V) : Set V :=
  (P.indexedPartition.index v : Set V)

theorem partOf_def (P : Finpartition (Set.univ : Set V)) (v : V) :
    partOf P v = (P.indexedPartition.index v : Set V) := by
  rfl

@[simp]
theorem partOf_mem (P : Finpartition (Set.univ : Set V)) (v : V) :
    partOf P v ∈ P.parts :=
  (P.indexedPartition.index v).property

@[simp]
theorem mem_partOf_self (P : Finpartition (Set.univ : Set V)) (v : V) :
    v ∈ partOf P v :=
  P.indexedPartition.mem_index v

theorem partOf_nonempty (P : Finpartition (Set.univ : Set V)) (v : V) :
    (partOf P v).Nonempty :=
  ⟨v, mem_partOf_self P v⟩

theorem eq_partOf_of_mem {P : Finpartition (Set.univ : Set V)} {U : Set V} {v : V}
    (hU : U ∈ P.parts) (hv : v ∈ U) : U = partOf P v := by
  by_contra hne
  exact Set.disjoint_left.mp (P.disjoint hU (partOf_mem P v) hne) hv (mem_partOf_self P v)

theorem partOf_eq_iff {P : Finpartition (Set.univ : Set V)} {U : Set V}
    (hU : U ∈ P.parts) {v : V} : partOf P v = U ↔ v ∈ U :=
  ⟨fun h ↦ h ▸ mem_partOf_self P v, fun hv ↦ (eq_partOf_of_mem hU hv).symm⟩

theorem mem_partOf_comm {P : Finpartition (Set.univ : Set V)} {u v : V} :
    u ∈ partOf P v ↔ v ∈ partOf P u := by
  refine ⟨fun hu ↦ ?_, fun hv ↦ ?_⟩
  · rw [← eq_partOf_of_mem (partOf_mem P v) hu]
    exact mem_partOf_self P v
  · rw [← eq_partOf_of_mem (partOf_mem P u) hv]
    exact mem_partOf_self P u

theorem partOf_eq_partOf_iff {P : Finpartition (Set.univ : Set V)} {u v : V} :
    partOf P u = partOf P v ↔ u ∈ partOf P v :=
  partOf_eq_iff (partOf_mem P v)

/-- Two finite partitions of `Set.univ` coincide iff every vertex has the same color class. -/
theorem ext_partOf {P Q : Finpartition (Set.univ : Set V)}
    (h : ∀ v : V, partOf P v = partOf Q v) : P = Q := by
  ext U
  refine ⟨fun hU ↦ ?_, fun hU ↦ ?_⟩
  · obtain ⟨v, hv⟩ := Set.nonempty_iff_ne_empty.mpr (P.ne_bot hU)
    rw [eq_partOf_of_mem hU hv, h v]
    exact partOf_mem Q v
  · obtain ⟨v, hv⟩ := Set.nonempty_iff_ne_empty.mpr (Q.ne_bot hU)
    rw [eq_partOf_of_mem hU hv, ← h v]
    exact partOf_mem P v

theorem le_iff_forall_partOf_subset {P Q : Finpartition (Set.univ : Set V)} :
    P ≤ Q ↔ ∀ v : V, partOf P v ⊆ partOf Q v := by
  refine ⟨fun h v u hu ↦ ?_, fun h U hU ↦ ?_⟩
  · obtain ⟨W, hW, hsub⟩ := h (partOf_mem P v)
    have hvW : v ∈ W := hsub (mem_partOf_self P v)
    rw [← eq_partOf_of_mem hW hvW]
    exact hsub hu
  · obtain ⟨v, hv⟩ := Set.nonempty_iff_ne_empty.mpr (P.ne_bot hU)
    refine ⟨partOf Q v, partOf_mem Q v, ?_⟩
    rw [eq_partOf_of_mem hU hv]
    exact h v

@[simp]
theorem partOf_ofFibers {κ : Type*} [Finite κ] (g : V → κ) (v : V) :
    partOf (Finpartition.ofFibers g) v = g ⁻¹' {g v} :=
  (eq_partOf_of_mem (Finpartition.mem_ofFibers_parts.mpr ⟨v, rfl⟩) rfl).symm

private theorem parts_top_univ [Nonempty V] :
    (⊤ : Finpartition (Set.univ : Set V)).parts = {Set.univ} := by
  classical
  exact Finpartition.parts_top Set.univ_nonempty.ne_empty

private theorem card_parts_top_univ [Nonempty V] :
    #(⊤ : Finpartition (Set.univ : Set V)).parts = 1 := by
  simp

private theorem card_parts_pos [Nonempty V] (P : Finpartition (Set.univ : Set V)) :
    0 < #P.parts :=
  Finset.card_pos.mpr (P.parts_nonempty Set.univ_nonempty.ne_empty)

private theorem card_parts_eq_one_iff_eq_top [Nonempty V]
    {P : Finpartition (Set.univ : Set V)} :
    #P.parts = 1 ↔ P = ⊤ := by
  classical
  exact Finpartition.card_parts_eq_one_iff Set.univ_nonempty.ne_empty

/-- The finest partition `{{v} : v ∈ V}` of a finite vertex type `V` into singletons. -/
noncomputable def singletonPartition (V : Type*) [Finite V] :
    Finpartition (Set.univ : Set V) :=
  Finpartition.ofFibers (id : V → V)

theorem singletonPartition_def (V : Type*) [Finite V] :
    singletonPartition V = Finpartition.ofFibers (id : V → V) := by
  rfl

@[simp]
theorem mem_parts_singletonPartition [Finite V] {U : Set V} :
    U ∈ (singletonPartition V).parts ↔ ∃ v : V, {v} = U := by
  simp [singletonPartition]

theorem singleton_mem_parts_singletonPartition [Finite V] (v : V) :
    ({v} : Set V) ∈ (singletonPartition V).parts :=
  mem_parts_singletonPartition.mpr ⟨v, rfl⟩

@[simp]
theorem partOf_singletonPartition [Finite V] (v : V) :
    partOf (singletonPartition V) v = {v} := by
  simp [singletonPartition]

/-- The singleton partition refines every partition of `Set.univ`. -/
theorem singletonPartition_le [Finite V] (P : Finpartition (Set.univ : Set V)) :
    singletonPartition V ≤ P := by
  rw [le_iff_forall_partOf_subset]
  intro v
  simp [Set.singleton_subset_iff]

@[simp]
theorem card_parts_singletonPartition [Finite V] :
    #(singletonPartition V).parts = Nat.card V := by
  classical
  cases nonempty_fintype V
  rw [Nat.card_eq_fintype_card]
  have hparts : (singletonPartition V).parts =
      Finset.univ.image (fun v : V ↦ ({v} : Set V)) := by
    ext U
    simp [eq_comm]
  rw [hparts, Finset.card_image_of_injective _ Set.singleton_injective, Finset.card_univ]

theorem sum_ncard_parts [Finite V] (P : Finpartition (Set.univ : Set V)) (S : Set V) :
    ∑ U ∈ P.parts, (S ∩ U).ncard = S.ncard := by
  classical
  cases nonempty_fintype V
  have hdisj : (P.parts : Set (Set V)).PairwiseDisjoint (fun U ↦ (S ∩ U).toFinset) := by
    intro U₁ hU₁ U₂ hU₂ hne
    refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
    rw [Set.mem_toFinset] at hx₁ hx₂
    exact Set.disjoint_left.mp (P.disjoint hU₁ hU₂ hne) hx₁.2 hx₂.2
  have hbi : P.parts.biUnion (fun U ↦ (S ∩ U).toFinset) = S.toFinset := by
    ext x
    simp only [Finset.mem_biUnion, Set.mem_toFinset, Set.mem_inter_iff]
    exact ⟨fun ⟨_, _, hx, _⟩ ↦ hx,
      fun hx ↦ ⟨partOf P x, partOf_mem P x, hx, mem_partOf_self P x⟩⟩
  calc
    ∑ U ∈ P.parts, (S ∩ U).ncard
      = ∑ U ∈ P.parts, #(S ∩ U).toFinset := by
          refine Finset.sum_congr rfl fun U _ ↦ ?_
          rw [Set.ncard_eq_toFinset_card']
    _ = #(P.parts.biUnion fun U ↦ (S ∩ U).toFinset) := (Finset.card_biUnion hdisj).symm
    _ = #S.toFinset := by rw [hbi]
    _ = S.ncard := (Set.ncard_eq_toFinset_card' S).symm

theorem card_parts_le_natCard [Finite V] (P : Finpartition (Set.univ : Set V)) :
    #P.parts ≤ Nat.card V := by
  have hsum := sum_ncard_parts P Set.univ
  simp only [Set.univ_inter, Set.ncard_univ] at hsum
  rw [← hsum]
  calc
    #P.parts = ∑ _U ∈ P.parts, 1 := by simp
    _ ≤ ∑ U ∈ P.parts, U.ncard := by
      refine Finset.sum_le_sum fun U hU ↦ ?_
      exact (Set.ncard_pos U.toFinite).mpr (Set.nonempty_iff_ne_empty.mpr (P.ne_bot hU))

/-- On a finite vertex set, the type of all partitions `Finpartition (Set.univ : Set V)` is
finite. -/
theorem finite_finpartition_univ [Finite V] : Finite (Finpartition (Set.univ : Set V)) := by
  classical
  cases nonempty_fintype V
  exact Finite.of_injective Finpartition.parts fun _ _ ↦ Finpartition.ext

end Partitions

/-! ### Neighbor counts, FAT colorings, and the FAT chromatic number -/

section FatColorings

variable {V : Type*}

/-- The count `e(v, S) = |N_G(v) ∩ S|` of neighbors of vertex `v` in `G` belonging to `S`. -/
noncomputable def edgeCount (G : SimpleGraph V) (v : V) (S : Set V) : ℕ :=
  (G.neighborSet v ∩ S).ncard

theorem edgeCount_def (G : SimpleGraph V) (v : V) (S : Set V) :
    edgeCount G v S = (G.neighborSet v ∩ S).ncard := by
  rfl

@[simp]
theorem edgeCount_empty (G : SimpleGraph V) (v : V) :
    edgeCount G v ∅ = 0 := by
  simp [edgeCount]

@[simp]
theorem edgeCount_univ (G : SimpleGraph V) (v : V) :
    edgeCount G v Set.univ = (G.neighborSet v).ncard := by
  simp [edgeCount]

theorem edgeCount_singleton_of_adj {G : SimpleGraph V} {v u : V} (h : G.Adj v u) :
    edgeCount G v {u} = 1 := by
  have heq : G.neighborSet v ∩ {u} = {u} := by
    ext x
    simp only [Set.mem_inter_iff, mem_neighborSet, Set.mem_singleton_iff, and_iff_right_iff_imp]
    rintro rfl
    exact h
  simp [edgeCount, heq]

theorem edgeCount_singleton_of_not_adj {G : SimpleGraph V} {v u : V} (h : ¬ G.Adj v u) :
    edgeCount G v {u} = 0 := by
  have heq : G.neighborSet v ∩ {u} = ∅ := by
    ext x
    simp only [Set.mem_inter_iff, mem_neighborSet, Set.mem_singleton_iff,
      Set.mem_empty_iff_false, iff_false, not_and]
    rintro hvx rfl
    exact h hvx
  simp [edgeCount, heq]

theorem edgeCount_eq_ncard_of_subset {G : SimpleGraph V} {v : V} {S : Set V}
    (hS : S ⊆ G.neighborSet v) : edgeCount G v S = S.ncard := by
  rw [edgeCount, Set.inter_eq_self_of_subset_right hS]

theorem edgeCount_le_ncard_neighborSet [Finite V] (G : SimpleGraph V) (v : V) (S : Set V) :
    edgeCount G v S ≤ (G.neighborSet v).ncard :=
  Set.ncard_le_ncard Set.inter_subset_left

theorem edgeCount_eq_zero_iff [Finite V] {G : SimpleGraph V} {v : V} {S : Set V} :
    edgeCount G v S = 0 ↔ Disjoint (G.neighborSet v) S := by
  rw [edgeCount, Set.ncard_eq_zero, Set.disjoint_iff_inter_eq_empty]

theorem sum_edgeCount_parts [Finite V] (G : SimpleGraph V)
    (P : Finpartition (Set.univ : Set V)) (v : V) :
    ∑ U ∈ P.parts, edgeCount G v U = (G.neighborSet v).ncard :=
  sum_ncard_parts P (G.neighborSet v)

theorem edgeCount_eq_card_neighborFinset_inter [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (S : Set V) [Fintype S] :
    edgeCount G v S = #(G.neighborFinset v ∩ S.toFinset) := by
  rw [edgeCount, ← Set.ncard_coe_finset]
  congr 1
  ext x
  simp

/-- A partition `P` of `V` is a Fair and Tolerant (FAT) coloring of `G` with parameters
`α, β ∈ [0, 1]` if every vertex `v` has `β · deg_G(v)` neighbors in its own color class and
`α · deg_G(v)` neighbors in every other color class. -/
def IsFatColoringWith (G : SimpleGraph V) (P : Finpartition (Set.univ : Set V))
    (α β : ℝ) : Prop :=
  0 ≤ α ∧ α ≤ 1 ∧ 0 ≤ β ∧ β ≤ 1 ∧
    ∀ v : V, ∀ U ∈ P.parts,
      (v ∈ U → (edgeCount G v U : ℝ) = β * ((G.neighborSet v).ncard : ℝ)) ∧
      (v ∉ U → (edgeCount G v U : ℝ) = α * ((G.neighborSet v).ncard : ℝ))

theorem isFatColoringWith_def (G : SimpleGraph V) (P : Finpartition (Set.univ : Set V))
    (α β : ℝ) :
    IsFatColoringWith G P α β =
      (0 ≤ α ∧ α ≤ 1 ∧ 0 ≤ β ∧ β ≤ 1 ∧
        ∀ v : V, ∀ U ∈ P.parts,
          (v ∈ U → (edgeCount G v U : ℝ) = β * ((G.neighborSet v).ncard : ℝ)) ∧
          (v ∉ U → (edgeCount G v U : ℝ) = α * ((G.neighborSet v).ncard : ℝ))) := by
  rfl

theorem isFatColoringWith_iff {G : SimpleGraph V} {P : Finpartition (Set.univ : Set V)}
    {α β : ℝ} :
    IsFatColoringWith G P α β ↔
      0 ≤ α ∧ α ≤ 1 ∧ 0 ≤ β ∧ β ≤ 1 ∧
        ∀ v : V, ∀ U ∈ P.parts,
          (v ∈ U → (edgeCount G v U : ℝ) = β * ((G.neighborSet v).ncard : ℝ)) ∧
          (v ∉ U → (edgeCount G v U : ℝ) = α * ((G.neighborSet v).ncard : ℝ)) := by
  rfl

theorem isFatColoringWith_iff_degree [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : Finpartition (Set.univ : Set V)) (α β : ℝ) :
    IsFatColoringWith G P α β ↔
      0 ≤ α ∧ α ≤ 1 ∧ 0 ≤ β ∧ β ≤ 1 ∧
        ∀ v : V, ∀ U ∈ P.parts,
          (v ∈ U → (edgeCount G v U : ℝ) = β * (G.degree v : ℝ)) ∧
          (v ∉ U → (edgeCount G v U : ℝ) = α * (G.degree v : ℝ)) := by
  simp [IsFatColoringWith, SimpleGraph.ncard_neighborSet]

theorem IsFatColoringWith.alpha_nonneg {G : SimpleGraph V} {P : Finpartition (Set.univ : Set V)}
    {α β : ℝ} (h : IsFatColoringWith G P α β) : 0 ≤ α :=
  h.1

theorem IsFatColoringWith.alpha_le_one {G : SimpleGraph V} {P : Finpartition (Set.univ : Set V)}
    {α β : ℝ} (h : IsFatColoringWith G P α β) : α ≤ 1 :=
  h.2.1

theorem IsFatColoringWith.beta_nonneg {G : SimpleGraph V} {P : Finpartition (Set.univ : Set V)}
    {α β : ℝ} (h : IsFatColoringWith G P α β) : 0 ≤ β :=
  h.2.2.1

theorem IsFatColoringWith.beta_le_one {G : SimpleGraph V} {P : Finpartition (Set.univ : Set V)}
    {α β : ℝ} (h : IsFatColoringWith G P α β) : β ≤ 1 :=
  h.2.2.2.1

theorem IsFatColoringWith.edgeCount_eq_of_mem {G : SimpleGraph V}
    {P : Finpartition (Set.univ : Set V)} {α β : ℝ} (h : IsFatColoringWith G P α β)
    {v : V} {U : Set V} (hU : U ∈ P.parts) (hv : v ∈ U) :
    (edgeCount G v U : ℝ) = β * ((G.neighborSet v).ncard : ℝ) :=
  (h.2.2.2.2 v U hU).1 hv

theorem IsFatColoringWith.edgeCount_eq_of_notMem {G : SimpleGraph V}
    {P : Finpartition (Set.univ : Set V)} {α β : ℝ} (h : IsFatColoringWith G P α β)
    {v : V} {U : Set V} (hU : U ∈ P.parts) (hv : v ∉ U) :
    (edgeCount G v U : ℝ) = α * ((G.neighborSet v).ncard : ℝ) :=
  (h.2.2.2.2 v U hU).2 hv

/-- A partition `P` of `V` is a FAT `k`-coloring of `G` if it has `k` nonempty color classes and
admits FAT parameters `α, β ∈ [0, 1]`. -/
def IsFatKColoring (G : SimpleGraph V) (k : ℕ) (P : Finpartition (Set.univ : Set V)) : Prop :=
  #P.parts = k ∧ ∃ α β : ℝ, IsFatColoringWith G P α β

theorem isFatKColoring_def (G : SimpleGraph V) (k : ℕ) (P : Finpartition (Set.univ : Set V)) :
    IsFatKColoring G k P = (#P.parts = k ∧ ∃ α β : ℝ, IsFatColoringWith G P α β) := by
  rfl

theorem isFatKColoring_iff {G : SimpleGraph V} {k : ℕ} {P : Finpartition (Set.univ : Set V)} :
    IsFatKColoring G k P ↔ #P.parts = k ∧ ∃ α β : ℝ, IsFatColoringWith G P α β := by
  rfl

/-- A partition `P` of `V` is a FAT coloring of `G` if it admits FAT parameters `α, β ∈ [0, 1]`. -/
def IsFatColoring (G : SimpleGraph V) (P : Finpartition (Set.univ : Set V)) : Prop :=
  ∃ α β : ℝ, IsFatColoringWith G P α β

theorem isFatColoring_def (G : SimpleGraph V) (P : Finpartition (Set.univ : Set V)) :
    IsFatColoring G P = ∃ α β : ℝ, IsFatColoringWith G P α β := by
  rfl

theorem isFatColoring_iff {G : SimpleGraph V} {P : Finpartition (Set.univ : Set V)} :
    IsFatColoring G P ↔ ∃ α β : ℝ, IsFatColoringWith G P α β := by
  rfl

theorem IsFatColoringWith.isFatColoring {G : SimpleGraph V} {P : Finpartition (Set.univ : Set V)}
    {α β : ℝ} (h : IsFatColoringWith G P α β) : IsFatColoring G P :=
  ⟨α, β, h⟩

theorem IsFatColoringWith.isFatKColoring {G : SimpleGraph V} {P : Finpartition (Set.univ : Set V)}
    {α β : ℝ} (h : IsFatColoringWith G P α β) : IsFatKColoring G #P.parts P :=
  ⟨rfl, α, β, h⟩

theorem IsFatKColoring.isFatColoring {G : SimpleGraph V} {k : ℕ}
    {P : Finpartition (Set.univ : Set V)} (h : IsFatKColoring G k P) : IsFatColoring G P :=
  h.2

theorem IsFatColoring.isFatKColoring_card_parts {G : SimpleGraph V}
    {P : Finpartition (Set.univ : Set V)} (h : IsFatColoring G P) :
    IsFatKColoring G #P.parts P :=
  ⟨rfl, h⟩

/-- Summing `e(v, V_i)` across all color classes of a FAT coloring yields
`deg_G(v) = β · deg_G(v) + (k - 1) · α · deg_G(v)`. -/
theorem deg_eq_beta_add_card_sub_one_mul_alpha [Finite V] {G : SimpleGraph V}
    {P : Finpartition (Set.univ : Set V)} {α β : ℝ} (h : IsFatColoringWith G P α β) (v : V) :
    ((G.neighborSet v).ncard : ℝ) =
      β * ((G.neighborSet v).ncard : ℝ) +
        ((#P.parts : ℝ) - 1) * α * ((G.neighborSet v).ncard : ℝ) := by
  classical
  have hsum : ∑ U ∈ P.parts, (edgeCount G v U : ℝ) = ((G.neighborSet v).ncard : ℝ) := by
    rw [← sum_edgeCount_parts G P v, Nat.cast_sum]
  have hsplit := (Finset.sum_erase_add P.parts (fun U ↦ (edgeCount G v U : ℝ))
    (partOf_mem P v)).symm
  have hmem : (edgeCount G v (partOf P v) : ℝ) = β * ((G.neighborSet v).ncard : ℝ) :=
    h.edgeCount_eq_of_mem (partOf_mem P v) (mem_partOf_self P v)
  have herase :
      ∑ U ∈ P.parts.erase (partOf P v), (edgeCount G v U : ℝ) =
        ((#P.parts : ℝ) - 1) * α * ((G.neighborSet v).ncard : ℝ) := by
    have hcongr : ∀ U ∈ P.parts.erase (partOf P v),
        (edgeCount G v U : ℝ) = α * ((G.neighborSet v).ncard : ℝ) := by
      intro U hU
      obtain ⟨hne, hUp⟩ := Finset.mem_erase.mp hU
      exact h.edgeCount_eq_of_notMem hUp fun hvU ↦ hne (eq_partOf_of_mem hUp hvU)
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul,
      Finset.card_erase_of_mem (partOf_mem P v)]
    have hpos : 1 ≤ #P.parts := Finset.card_pos.mpr ⟨partOf P v, partOf_mem P v⟩
    rw [Nat.cast_sub hpos, Nat.cast_one, mul_assoc]
  linarith

/-- Fundamental parameter identity: if `G` possesses a vertex `v` of positive degree and `P` is a
FAT coloring of `G` with parameters `α, β ∈ [0, 1]`, then `β + (#P.parts - 1) α = 1`. -/
theorem add_sub_one_mul_eq_one_of_isFatColoringWith [Finite V] {G : SimpleGraph V}
    {P : Finpartition (Set.univ : Set V)} {α β : ℝ} (h : IsFatColoringWith G P α β)
    {v : V} (hv : 0 < (G.neighborSet v).ncard) :
    β + ((#P.parts : ℝ) - 1) * α = 1 := by
  have hdeg : ((G.neighborSet v).ncard : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hv.ne'
  have hmul := deg_eq_beta_add_card_sub_one_mul_alpha h v
  apply mul_right_cancel₀ hdeg
  linarith

/-- In a connected finite graph, any FAT coloring with more than one color class has strictly
positive fairness parameter `α > 0`. -/
theorem alpha_pos_of_connected [Finite V] {G : SimpleGraph V} (hconn : G.Connected)
    {P : Finpartition (Set.univ : Set V)} {α β : ℝ} (h : IsFatColoringWith G P α β)
    (hk : 1 < #P.parts) : 0 < α := by
  by_contra hle
  have hα0 : α = 0 := le_antisymm (not_lt.mp hle) h.alpha_nonneg
  obtain ⟨U₁, hU₁, U₂, hU₂, hne⟩ := Finset.one_lt_card.mp hk
  obtain ⟨u, hu⟩ := Set.nonempty_iff_ne_empty.mpr (P.ne_bot hU₁)
  obtain ⟨w, hw⟩ := Set.nonempty_iff_ne_empty.mpr (P.ne_bot hU₂)
  obtain ⟨p⟩ := hconn u w
  have hall : ∀ {x y : V} (q : G.Walk x y), x ∈ U₁ → ∀ z ∈ q.support, z ∈ U₁ := by
    intro x y q hx z hz
    induction q with
    | nil =>
      simp only [Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hz
      exact hz ▸ hx
    | @cons a b c hadj rest ih =>
      simp only [Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hz'
      · exact hx
      · refine ih ?_ hz'
        by_contra hb
        have hcount : edgeCount G b U₁ = 0 := by
          have := h.edgeCount_eq_of_notMem hU₁ hb
          rw [hα0, zero_mul] at this
          exact_mod_cast this
        exact Set.disjoint_left.mp (edgeCount_eq_zero_iff.mp hcount) hadj.symm hx
  have hwU₁ : w ∈ U₁ := hall p hu w (Walk.end_mem_support p)
  exact Set.disjoint_left.mp (P.disjoint hU₁ hU₂ hne) hwU₁ hw

/-- In a connected `d`-regular finite graph with `d > 0`, every FAT `k`-coloring satisfies
`k ≤ d + 1`. -/
theorem card_parts_le_deg_add_one_of_connected_regular [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) {d : ℕ} (hd : 0 < d)
    (hreg : ∀ v : V, (G.neighborSet v).ncard = d)
    {P : Finpartition (Set.univ : Set V)} (h : IsFatColoring G P) :
    #P.parts ≤ d + 1 := by
  obtain ⟨α, β, hfat⟩ := h
  by_cases hk : #P.parts ≤ 1
  · omega
  · push Not at hk
    have hαpos : 0 < α := alpha_pos_of_connected hconn hfat hk
    obtain ⟨U₁, hU₁, U₂, hU₂, hne⟩ := Finset.one_lt_card.mp hk
    obtain ⟨v, hv⟩ := Set.nonempty_iff_ne_empty.mpr (P.ne_bot hU₁)
    have hvU₂ : v ∉ U₂ := Set.disjoint_left.mp (P.disjoint hU₁ hU₂ hne) hv
    have heq := hfat.edgeCount_eq_of_notMem hU₂ hvU₂
    rw [hreg v] at heq
    have hpos_edge : 1 ≤ edgeCount G v U₂ := by
      by_contra h0
      have h0' : edgeCount G v U₂ = 0 := by omega
      rw [h0', Nat.cast_zero] at heq
      have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
      nlinarith
    have h1 : (1 : ℝ) ≤ α * d := by
      rw [← heq]
      exact_mod_cast hpos_edge
    have hv_deg : 0 < (G.neighborSet v).ncard := by rw [hreg v]; exact hd
    have hid := add_sub_one_mul_eq_one_of_isFatColoringWith hfat hv_deg
    have hle1 : ((#P.parts : ℝ) - 1) * α ≤ 1 := by linarith [hfat.beta_nonneg]
    have hd_nonneg : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have h2 : ((#P.parts : ℝ) - 1) * (α * d) ≤ d := by nlinarith
    have hk_sub_nonneg : (0 : ℝ) ≤ (#P.parts : ℝ) - 1 := by
      have : (1 : ℝ) ≤ #P.parts := by exact_mod_cast hk.le
      linarith
    have h3 : (#P.parts : ℝ) - 1 ≤ d := by nlinarith
    have h4 : (#P.parts : ℝ) ≤ (d + 1 : ℕ) := by push_cast; linarith
    exact_mod_cast h4

/-- Every graph with a nonempty vertex set admits the trivial FAT `1`-coloring `⊤ = {Set.univ}`
with parameters `α = 0` and `β = 1`. -/
theorem isFatColoringWith_top [Nonempty V] (G : SimpleGraph V) :
    IsFatColoringWith G ⊤ 0 1 := by
  refine ⟨le_rfl, zero_le_one, zero_le_one, le_rfl, fun v U hU ↦ ?_⟩
  rw [parts_top_univ, Finset.mem_singleton] at hU
  subst hU
  simp

theorem isFatKColoring_one_top [Nonempty V] (G : SimpleGraph V) :
    IsFatKColoring G 1 ⊤ :=
  ⟨card_parts_top_univ, 0, 1, isFatColoringWith_top G⟩

theorem isFatColoring_top [Nonempty V] (G : SimpleGraph V) :
    IsFatColoring G ⊤ :=
  (isFatColoringWith_top G).isFatColoring

/-- The set `𝒜(G) = {k ∈ ℕ : G admits a FAT k-coloring}` of admissible FAT color counts. -/
def fatColoringNumbers (G : SimpleGraph V) : Set ℕ :=
  {k : ℕ | ∃ P : Finpartition (Set.univ : Set V), IsFatKColoring G k P}

theorem fatColoringNumbers_def (G : SimpleGraph V) :
    fatColoringNumbers G =
      {k : ℕ | ∃ P : Finpartition (Set.univ : Set V), IsFatKColoring G k P} := by
  rfl

theorem mem_fatColoringNumbers_iff {G : SimpleGraph V} {k : ℕ} :
    k ∈ fatColoringNumbers G ↔ ∃ P : Finpartition (Set.univ : Set V), IsFatKColoring G k P := by
  rfl

theorem one_mem_fatColoringNumbers [Nonempty V] (G : SimpleGraph V) :
    1 ∈ fatColoringNumbers G :=
  ⟨⊤, isFatKColoring_one_top G⟩

theorem fatColoringNumbers_nonempty [Nonempty V] (G : SimpleGraph V) :
    (fatColoringNumbers G).Nonempty :=
  ⟨1, one_mem_fatColoringNumbers G⟩

theorem le_natCard_of_mem_fatColoringNumbers [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hk : k ∈ fatColoringNumbers G) : k ≤ Nat.card V := by
  obtain ⟨P, rfl, -⟩ := hk
  exact card_parts_le_natCard P

theorem bddAbove_fatColoringNumbers [Finite V] (G : SimpleGraph V) :
    BddAbove (fatColoringNumbers G) :=
  ⟨Nat.card V, fun _ hk ↦ le_natCard_of_mem_fatColoringNumbers hk⟩

/-- The FAT chromatic number `χ^FAT(G) = max {k ∈ ℕ : G admits a FAT k-coloring}`. -/
noncomputable def fatChromaticNumber (G : SimpleGraph V) : ℕ :=
  sSup (fatColoringNumbers G)

theorem fatChromaticNumber_def (G : SimpleGraph V) :
    fatChromaticNumber G = sSup (fatColoringNumbers G) := by
  rfl

theorem fatChromaticNumber_mem [Finite V] [Nonempty V] (G : SimpleGraph V) :
    fatChromaticNumber G ∈ fatColoringNumbers G :=
  Nat.sSup_mem (fatColoringNumbers_nonempty G) (bddAbove_fatColoringNumbers G)

theorem le_fatChromaticNumber [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hk : k ∈ fatColoringNumbers G) : k ≤ fatChromaticNumber G :=
  le_csSup (bddAbove_fatColoringNumbers G) hk

theorem one_le_fatChromaticNumber [Finite V] [Nonempty V] (G : SimpleGraph V) :
    1 ≤ fatChromaticNumber G :=
  le_fatChromaticNumber (one_mem_fatColoringNumbers G)

theorem fatChromaticNumber_le_natCard [Finite V] [Nonempty V] (G : SimpleGraph V) :
    fatChromaticNumber G ≤ Nat.card V :=
  le_natCard_of_mem_fatColoringNumbers (fatChromaticNumber_mem G)

end FatColorings

end Papers.arxiv_2606_22374
