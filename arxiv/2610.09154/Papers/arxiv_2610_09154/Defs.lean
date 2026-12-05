module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Mauro Lucci, Graciela Nasini, Paola Tolomei,
and Luis Miguel Torres, "Double-Partition Coloring problem: a unified approach for conflict-free
coloring of hypergraphs and other coloring problems in graphs", arXiv:2610.09154 (v1),
https://arxiv.org/abs/2610.09154. Original paper copyright (c) 2026 Mauro Lucci, Graciela Nasini,
Paola Tolomei, Luis Miguel Torres, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

/-!
# Double-Partition Coloring Problem: Core Definitions, Specializations, and Invariance

This module formalizes the foundational definitions, partition lookup and restriction operators,
partial proper colorings, Double-Partition Coloring Problem (DPCP) chromatic numbers and
feasibility predicates, Vertex Coloring Problem (VCP) and Partition Coloring Problem (PCP)
specializations, and intra-part adjacency invariance from `arXiv:2610.09154v1` under standard Lean
axioms.

Given a simple graph `G : SimpleGraph V` and two partitions `P Q : Set (Set V)` of `V`, a partial
coloring `c : V → Option α` is a *double-partition coloring* (`IsDoublePartitionColoring G P Q c`)
if it is a partial proper coloring (`IsPartialProperColoring G c`), colors a unique vertex in every
part `p ∈ P`, and assigns a common color to all colored vertices within each part `q ∈ Q`. The
*double-partition chromatic number* (`doublePartitionChromaticNumber G P Q`) is the minimum `k : ℕ`
(valued in `ℕ∞`, equal to `⊤` when infeasible) for which `(G, P, Q)` admits a double-partition
coloring into `Fin k`.

## Main declarations

- **Partition helpers (`Papers.arxiv_2610_09154`)**:
  `partOf`, `partOf_mem`, `mem_partOf`, `partOf_eq_iff_mem`, `partOf_eq_partOf_iff`,
  `singletonPartition`, `isPartition_singletonPartition`, `ncard_singletonPartition`,
  `restrictPartition`, `isPartition_restrictPartition`.
- **Partial proper colorings & double-partition colorings (`Papers.arxiv_2610_09154`)**:
  `coloredSet`, `usedColors`, `IsPartialProperColoring`, `IsDoublePartitionColoring`,
  `IsDoublePartitionColorable`, `isDoublePartitionColorable_iff_exists_nat`,
  `IsDoublePartitionColoring.exists_fin_of_ncard_usedColors_eq`,
  `doublePartitionChromaticNumber`, `IsDPCPFeasible`, `doublePartitionChromaticNumber_le_iff`,
  `IsDPCPFeasible.isDoublePartitionColorable_toNat`, `isDPCPFeasible_iff_exists_self_coloring`,
  `doublePartitionChromaticNumber_map_iso`.
- **PCP and VCP specializations (`Papers.arxiv_2610_09154`)**:
  `IsPartitionColoring`, `IsPartitionColorable`, `partitionChromaticNumber`,
  `isPartitionColorable_singleton`, `partitionChromaticNumber_singleton`,
  `doublePartitionChromaticNumber_singleton_singleton`,
  `isDoublePartitionColoring_iff_isPartitionColoring_of_forall_subset`,
  `isDoublePartitionColorable_iff_isPartitionColorable_of_forall_subset`,
  `doublePartitionChromaticNumber_eq_partitionChromaticNumber_of_forall_subset`.
- **Intra-part edge invariance (`Papers.arxiv_2610_09154`)**:
  `cliquifyParts`, `isClique_cliquifyParts`, `stabilizeParts`, `isIndepSet_stabilizeParts`,
  `isDoublePartitionColoring_congr_of_adj_iff`, `isDPCPFeasible_congr_of_adj_iff`,
  `doublePartitionChromaticNumber_congr_of_adj_iff`,
  `doublePartitionChromaticNumber_cliquifyParts`,
  `doublePartitionChromaticNumber_stabilizeParts`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2610.09154v1`):
- `\label{sec.preliminaries}` (lines 372–406): partial colorings (`coloredSet`, `usedColors`,
  `IsPartialProperColoring`), Partition Coloring Problem (`IsPartitionColoring`,
  `IsPartitionColorable`, `partitionChromaticNumber`), and VCP = PCP on `singletonPartition`.
- `\label{sec:definition:dpcp}`, `\label{def:DPCP:C2}` (lines 414–451):
  double-partition colorings (`IsDoublePartitionColoring`, `IsDoublePartitionColorable`,
  `doublePartitionChromaticNumber`, `IsDPCPFeasible`), unique part lookup (`partOf`), and
  DPCP = PCP whenever every `q ∈ Q` is contained in some `p ∈ P`.
- `\label{clique-estable}` (lines 437–442): intra-part adjacency invariance (`cliquifyParts`,
  `stabilizeParts`, `isDoublePartitionColoring_congr_of_adj_iff`,
  `doublePartitionChromaticNumber_congr_of_adj_iff`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_09154

open SimpleGraph

/-! ### 1. Partition Lookup, Singleton Partition, and Subtype Restriction -/

section Partitions

variable {V : Type*} {P : Set (Set V)}

/-- Given a partition `P` of `V` and a vertex `v : V`, `partOf hP v` is the unique part in `P`
containing `v`. -/
def partOf (hP : Setoid.IsPartition P) (v : V) : Set V := {u : V | Setoid.mkClasses P hP.2 u v}

theorem partOf_def (hP : Setoid.IsPartition P) (v : V) :
    partOf hP v = {u : V | Setoid.mkClasses P hP.2 u v} := rfl

/-- For every `v : V`, the part `partOf hP v` belongs to the partition `P`. -/
@[simp, grind .]
theorem partOf_mem (hP : Setoid.IsPartition P) (v : V) : partOf hP v ∈ P :=
  Setoid.eqv_class_mem hP.2

/-- Every vertex `v : V` belongs to its own part `partOf hP v`. -/
@[simp, grind .]
theorem mem_partOf (hP : Setoid.IsPartition P) (v : V) : v ∈ partOf hP v :=
  (Setoid.mkClasses P hP.2).refl v

/-- Every part `partOf hP v` is nonempty. -/
theorem partOf_nonempty (hP : Setoid.IsPartition P) (v : V) : (partOf hP v).Nonempty :=
  ⟨v, mem_partOf hP v⟩

/-- If `p ∈ P` contains `v`, then `partOf hP v = p`. -/
theorem partOf_eq_of_mem (hP : Setoid.IsPartition P) {p : Set V} {v : V}
    (hp : p ∈ P) (hv : v ∈ p) : partOf hP v = p :=
  (Setoid.eq_eqv_class_of_mem hP.2 hp hv).symm

/-- For `p ∈ P`, `partOf hP v = p` holds if and only if `v ∈ p`. -/
theorem partOf_eq_iff_mem (hP : Setoid.IsPartition P) {p : Set V} {v : V} (hp : p ∈ P) :
    partOf hP v = p ↔ v ∈ p :=
  ⟨fun h ↦ h ▸ mem_partOf hP v, partOf_eq_of_mem hP hp⟩

/-- Two vertices have the same part in `P` if and only if one lies in the other's part. -/
theorem partOf_eq_partOf_iff (hP : Setoid.IsPartition P) {u v : V} :
    partOf hP u = partOf hP v ↔ u ∈ partOf hP v :=
  partOf_eq_iff_mem hP (partOf_mem hP v)

/-- Membership in `partOf hP v` holds if and only if `u` and `v` share some part `p ∈ P`. -/
theorem mem_partOf_iff_exists (hP : Setoid.IsPartition P) {u v : V} :
    u ∈ partOf hP v ↔ ∃ p ∈ P, u ∈ p ∧ v ∈ p :=
  ⟨fun hu ↦ ⟨partOf hP v, partOf_mem hP v, hu, mem_partOf hP v⟩,
    fun ⟨_, hp, hu, hv⟩ ↦ (partOf_eq_of_mem hP hp hv).symm ▸ hu⟩

/-- Symmetry of mutual part membership: `u ∈ partOf hP v ↔ v ∈ partOf hP u`. -/
theorem mem_partOf_comm (hP : Setoid.IsPartition P) {u v : V} :
    u ∈ partOf hP v ↔ v ∈ partOf hP u := by simp only [mem_partOf_iff_exists hP, and_comm]

/-- Distinct parts `partOf hP u ≠ partOf hP v` are disjoint. -/
theorem disjoint_partOf_of_ne (hP : Setoid.IsPartition P) {u v : V}
    (hne : partOf hP u ≠ partOf hP v) : Disjoint (partOf hP u) (partOf hP v) :=
  hP.pairwiseDisjoint (partOf_mem hP u) (partOf_mem hP v) hne

@[simp]
theorem range_partOf (hP : Setoid.IsPartition P) : Set.range (partOf hP) = P := by
  ext p
  refine ⟨fun ⟨v, hv⟩ ↦ hv ▸ partOf_mem hP v, fun hp ↦ ?_⟩
  obtain ⟨v, hv⟩ := Setoid.nonempty_of_mem_partition hP hp
  exact ⟨v, partOf_eq_of_mem hP hp hv⟩

/-- Any partition of a finite type has finitely many parts. -/
theorem finite_of_isPartition [Finite V] (hP : Setoid.IsPartition P) : P.Finite :=
  range_partOf hP ▸ Set.finite_range (partOf hP)

/-- On a finite type `V`, the number of parts in a partition `P` is at most `Nat.card V`. -/
theorem ncard_le_natCard_of_isPartition [Finite V] (hP : Setoid.IsPartition P) :
    P.ncard ≤ Nat.card V := by
  rw [← range_partOf hP, ← Set.image_univ]
  exact (Set.ncard_image_le Set.finite_univ).trans (by simp)

/-- On a nonempty type `V`, any partition `P` is nonempty. -/
theorem nonempty_of_isPartition [Nonempty V] (hP : Setoid.IsPartition P) : P.Nonempty :=
  let ⟨v⟩ := ‹Nonempty V›; ⟨partOf hP v, partOf_mem hP v⟩

/-- On a finite nonempty type `V`, any partition `P` has positive cardinality. -/
theorem ncard_pos_of_isPartition [Finite V] [Nonempty V] (hP : Setoid.IsPartition P) :
    0 < P.ncard :=
  (Set.ncard_pos (finite_of_isPartition hP)).mpr (nonempty_of_isPartition hP)

/-- Transporting a partition across an equivalence of ambient types yields a partition. -/
theorem isPartition_image_equiv {W : Type*} (e : V ≃ W) (hP : Setoid.IsPartition P) :
    Setoid.IsPartition ((Set.image e) '' P) := by
  refine ⟨fun ⟨p, hp, hpe⟩ ↦ hP.1 (Set.image_eq_empty.mp hpe ▸ hp), fun w ↦ ?_⟩
  refine ⟨e '' partOf hP (e.symm w), ⟨⟨partOf hP (e.symm w), partOf_mem hP _, rfl⟩,
    ⟨e.symm w, mem_partOf hP _, e.apply_symm_apply w⟩⟩, ?_⟩
  rintro q ⟨⟨p, hp, rfl⟩, v, hv, hvw⟩
  have hve : v = e.symm w := by simp [← hvw]
  rw [hve] at hv
  rw [partOf_eq_of_mem hP hp hv]

/-- The discrete partition of `V` into singletons `{{v} | v : V}`. -/
def singletonPartition (V : Type*) : Set (Set V) := Set.range fun v : V ↦ ({v} : Set V)

theorem singletonPartition_def (V : Type*) :
    singletonPartition V = Set.range fun v : V ↦ ({v} : Set V) := rfl

@[simp, grind =]
theorem mem_singletonPartition_iff {p : Set V} :
    p ∈ singletonPartition V ↔ ∃ v : V, p = {v} := by simp [singletonPartition, eq_comm]

/-- Every singleton `{v}` belongs to `singletonPartition V`. -/
theorem singleton_mem_singletonPartition (v : V) : ({v} : Set V) ∈ singletonPartition V :=
  ⟨v, rfl⟩

/-- The family `singletonPartition V` of singleton subsets forms a partition of `V`. -/
theorem isPartition_singletonPartition (V : Type*) :
    Setoid.IsPartition (singletonPartition V) := by
  refine ⟨fun ⟨v, hv⟩ ↦ Set.singleton_ne_empty v hv, fun v ↦ ⟨{v}, ⟨⟨v, rfl⟩, rfl⟩, ?_⟩⟩
  rintro p ⟨⟨u, rfl⟩, hvu⟩
  rw [Set.mem_singleton_iff.mp hvu]

@[simp, grind =]
theorem partOf_isPartition_singletonPartition (v : V) :
    partOf (isPartition_singletonPartition V) v = {v} :=
  (partOf_eq_iff_mem (isPartition_singletonPartition V) ⟨v, rfl⟩).mpr rfl

/-- On a finite type `V`, `singletonPartition V` is finite. -/
theorem finite_singletonPartition (V : Type*) [Finite V] : (singletonPartition V).Finite :=
  Set.finite_range _

/-- The cardinality of `singletonPartition V` equals `Nat.card V`. -/
@[simp, grind =]
theorem ncard_singletonPartition (V : Type*) : (singletonPartition V).ncard = Nat.card V :=
  Set.ncard_range_of_injective Set.singleton_injective

/-- For `[Fintype V]`, `(singletonPartition V).ncard` equals `Fintype.card V`. -/
theorem ncard_singletonPartition_eq_card (V : Type*) [Fintype V] :
    (singletonPartition V).ncard = Fintype.card V := by
  rw [ncard_singletonPartition, Nat.card_eq_fintype_card]

/-- Restriction of a family of subsets `P` of `V` to nonempty trace subsets on a subtype `U`. -/
def restrictPartition (P : Set (Set V)) (U : Set V) : Set (Set U) :=
  {q : Set U | q.Nonempty ∧ ∃ p ∈ P, q = Subtype.val ⁻¹' p}

theorem restrictPartition_def (P : Set (Set V)) (U : Set V) :
    restrictPartition P U = {q : Set U | q.Nonempty ∧ ∃ p ∈ P, q = Subtype.val ⁻¹' p} := rfl

@[simp, grind =]
theorem mem_restrictPartition_iff {U : Set V} {q : Set U} :
    q ∈ restrictPartition P U ↔ q.Nonempty ∧ ∃ p ∈ P, q = Subtype.val ⁻¹' p := Iff.rfl

/-- Restricting any partition `P` of `V` to a subset `U : Set V` yields a partition of `U`. -/
theorem isPartition_restrictPartition (hP : Setoid.IsPartition P) (U : Set V) :
    Setoid.IsPartition (restrictPartition P U) := by
  refine ⟨fun h ↦ h.1.ne_empty rfl, fun x ↦ ?_⟩
  refine ⟨Subtype.val ⁻¹' partOf hP x.1,
    ⟨⟨⟨x, mem_partOf hP x.1⟩, partOf hP x.1, partOf_mem hP x.1, rfl⟩, mem_partOf hP x.1⟩, ?_⟩
  rintro q ⟨⟨_, p, hp, rfl⟩, hxp⟩
  rw [partOf_eq_of_mem hP hp hxp]

@[simp]
theorem partOf_restrictPartition (hP : Setoid.IsPartition P) (U : Set V) (x : U) :
    partOf (isPartition_restrictPartition hP U) x = Subtype.val ⁻¹' partOf hP x.1 :=
  partOf_eq_of_mem (isPartition_restrictPartition hP U)
    ⟨⟨x, mem_partOf hP x.1⟩, partOf hP x.1, partOf_mem hP x.1, rfl⟩ (mem_partOf hP x.1)

end Partitions

/-! ### 2. Partial Proper Colorings and Palette Operations -/

section PartialColoring

variable {V α β : Type*}

/-- The subset of vertices assigned a color by a partial coloring `c : V → Option α`. -/
def coloredSet (c : V → Option α) : Set V := {v : V | (c v).isSome}

theorem coloredSet_def (c : V → Option α) : coloredSet c = {v : V | (c v).isSome} := rfl

@[simp, grind =]
theorem mem_coloredSet_iff {c : V → Option α} {v : V} : v ∈ coloredSet c ↔ (c v).isSome := Iff.rfl

theorem mem_coloredSet_iff_exists {c : V → Option α} {v : V} :
    v ∈ coloredSet c ↔ ∃ a : α, c v = some a := Option.isSome_iff_exists

theorem notMem_coloredSet_iff {c : V → Option α} {v : V} :
    v ∉ coloredSet c ↔ c v = none := by simp [mem_coloredSet_iff]

@[simp]
theorem coloredSet_const_none : coloredSet (fun _ : V ↦ (none : Option α)) = ∅ := by ext; simp

@[simp]
theorem coloredSet_some_comp (f : V → α) : coloredSet (fun v ↦ some (f v)) = Set.univ := by
  ext; simp

@[simp]
theorem coloredSet_map (f : α → β) (c : V → Option α) :
    coloredSet (fun v ↦ (c v).map f) = coloredSet c := by ext; simp

/-- The set of active colors assigned to at least one vertex by `c : V → Option α`. -/
def usedColors (c : V → Option α) : Set α := {a : α | ∃ v : V, c v = some a}

theorem usedColors_def (c : V → Option α) : usedColors c = {a : α | ∃ v : V, c v = some a} := rfl

@[simp, grind =]
theorem mem_usedColors_iff {c : V → Option α} {a : α} :
    a ∈ usedColors c ↔ ∃ v : V, c v = some a := Iff.rfl

@[simp]
theorem usedColors_const_none : usedColors (fun _ : V ↦ (none : Option α)) = ∅ := by ext; simp

@[simp]
theorem usedColors_some_comp (f : V → α) : usedColors (fun v ↦ some (f v)) = Set.range f := by
  ext; simp

@[simp]
theorem usedColors_map (f : α → β) (c : V → Option α) :
    usedColors (fun v ↦ (c v).map f) = f '' usedColors c := by
  ext b; simp only [mem_usedColors_iff, Option.map_eq_some_iff, Set.mem_image]
  exact ⟨fun ⟨v, a, hv, hfb⟩ ↦ ⟨a, ⟨v, hv⟩, hfb⟩, fun ⟨a, ⟨v, hv⟩, hfb⟩ ↦ ⟨v, a, hv, hfb⟩⟩

private def liftUsedColors (c : V → Option α) : V → Option (usedColors c) := fun v ↦
  match h : c v with
  | none => none
  | some a => some ⟨a, v, h⟩

private lemma map_val_liftUsedColors (c : V → Option α) :
    (fun v ↦ (liftUsedColors c v).map Subtype.val) = c := by
  ext v; dsimp only [liftUsedColors]; split <;> simp_all

private lemma usedColors_liftUsedColors (c : V → Option α) :
    usedColors (liftUsedColors c) = Set.univ := by
  ext ⟨a, v, hv⟩; simp only [mem_usedColors_iff, Set.mem_univ, iff_true]
  refine ⟨v, ?_⟩
  dsimp only [liftUsedColors]
  split
  · simp_all
  · next a' h => cases hv.symm.trans h; rfl

/-- On a finite vertex type `V`, the set of colors used by `c` is finite. -/
theorem finite_usedColors [Finite V] (c : V → Option α) : (usedColors c).Finite := by
  let g : coloredSet c → α := fun x ↦ (c x.1).get x.2
  have : Finite (coloredSet c) := Subtype.finite
  exact (Set.finite_range g).subset fun a ⟨v, hv⟩ ↦ ⟨⟨v, by simp [hv]⟩, by simp [g, hv]⟩

/-- On a finite vertex type `V`, at most `(coloredSet c).ncard` colors are used by `c`. -/
theorem ncard_usedColors_le_ncard_coloredSet [Finite V] (c : V → Option α) :
    (usedColors c).ncard ≤ (coloredSet c).ncard := by
  let g : coloredSet c → α := fun x ↦ (c x.1).get x.2
  have hrange : usedColors c = Set.range g := by
    ext a; simp only [mem_usedColors_iff, Set.mem_range, Subtype.exists, mem_coloredSet_iff, g]
    exact ⟨fun ⟨v, hv⟩ ↦ ⟨v, by simp [hv], by simp [hv]⟩,
      fun ⟨v, hv, hget⟩ ↦ ⟨v, hget ▸ (Option.some_get hv).symm⟩⟩
  have : Finite (coloredSet c) := Subtype.finite
  rw [hrange, ← Set.image_univ]
  exact (Set.ncard_image_le Set.finite_univ).trans (by simp [Nat.card_coe_set_eq])

/-- When the palette `α` is a `Fintype`, `(usedColors c).ncard ≤ Fintype.card α`. -/
theorem ncard_usedColors_le_card [Fintype α] (c : V → Option α) :
    (usedColors c).ncard ≤ Fintype.card α :=
  (Set.ncard_le_card (usedColors c)).trans_eq Nat.card_eq_fintype_card

end PartialColoring

section ProperPartialColoring

variable {V α β : Type*} {G G₁ G₂ : SimpleGraph V}

/-- A partial coloring `c : V → Option α` is proper on `G` if no two adjacent vertices of `G`
are assigned the same color. -/
def IsPartialProperColoring (G : SimpleGraph V) (c : V → Option α) : Prop :=
  ∀ ⦃u v : V⦄, G.Adj u v → ∀ a : α, c u = some a → c v ≠ some a

theorem isPartialProperColoring_def (G : SimpleGraph V) (c : V → Option α) :
    IsPartialProperColoring G c =
      (∀ ⦃u v : V⦄, G.Adj u v → ∀ a : α, c u = some a → c v ≠ some a) := rfl

@[grind =]
theorem isPartialProperColoring_iff {c : V → Option α} :
    IsPartialProperColoring G c ↔
      ∀ ⦃u v : V⦄, G.Adj u v → ∀ a : α, c u = some a → c v ≠ some a := Iff.rfl

@[simp]
theorem isPartialProperColoring_const_none :
    IsPartialProperColoring G (fun _ : V ↦ (none : Option α)) := fun _ _ _ _ h ↦ by simp at h

@[simp]
theorem isPartialProperColoring_bot (c : V → Option α) :
    IsPartialProperColoring (⊥ : SimpleGraph V) c := fun _ _ h ↦ False.elim h

/-- Adjacent colored vertices under a partial proper coloring receive distinct colors. -/
theorem IsPartialProperColoring.ne_of_adj {c : V → Option α} (hc : IsPartialProperColoring G c)
    {u v : V} (hadj : G.Adj u v) {a b : α} (hu : c u = some a) (hv : c v = some b) : a ≠ b := by
  rintro rfl; exact hc hadj a hu hv

/-- Two vertices assigned the same color under a partial proper coloring are non-adjacent. -/
theorem IsPartialProperColoring.not_adj_of_eq_some {c : V → Option α}
    (hc : IsPartialProperColoring G c) {u v : V} {a : α}
    (hu : c u = some a) (hv : c v = some a) : ¬ G.Adj u v := fun hadj ↦ hc hadj a hu hv

/-- Every color fiber `{v | c v = some a}` of a partial proper coloring is an independent set. -/
theorem IsPartialProperColoring.isIndepSet_fiber {c : V → Option α}
    (hc : IsPartialProperColoring G c) (a : α) : G.IsIndepSet {v : V | c v = some a} :=
  fun _ hu _ hv _ ↦ hc.not_adj_of_eq_some hu hv

/-- Partial proper colorings are antitone in the graph ordering `G₁ ≤ G₂`. -/
theorem IsPartialProperColoring.anti (hle : G₁ ≤ G₂) {c : V → Option α}
    (hc : IsPartialProperColoring G₂ c) : IsPartialProperColoring G₁ c :=
  fun _ _ hadj ↦ hc (hle hadj)

/-- Composing a partial proper coloring with an injective palette map preserves properness. -/
theorem IsPartialProperColoring.map_injective {f : α → β} (hf : Function.Injective f)
    {c : V → Option α} (hc : IsPartialProperColoring G c) :
    IsPartialProperColoring G (fun v ↦ (c v).map f) := by
  intro u v hadj b hu hv
  rw [Option.map_eq_some_iff] at hu hv
  rcases hu with ⟨a₁, hu, rfl⟩; rcases hv with ⟨a₂, hv, hfab⟩
  exact hc.ne_of_adj hadj hu hv (hf hfab.symm)

/-- Injective palette relabeling preserves and reflects partial properness. -/
theorem isPartialProperColoring_map_iff {f : α → β} (hf : Function.Injective f)
    {c : V → Option α} :
    IsPartialProperColoring G (fun v ↦ (c v).map f) ↔ IsPartialProperColoring G c :=
  ⟨fun hc _ _ hadj a hu hv ↦ hc hadj (f a) (by simp [hu]) (by simp [hv]),
    IsPartialProperColoring.map_injective hf⟩

@[simp]
theorem isPartialProperColoring_map_embedding (f : α ↪ β) {c : V → Option α} :
    IsPartialProperColoring G (fun v ↦ (c v).map f) ↔ IsPartialProperColoring G c :=
  isPartialProperColoring_map_iff f.injective

/-- Every total proper coloring `C : G.Coloring α` induces a partial proper coloring `some ∘ C`. -/
theorem isPartialProperColoring_of_coloring (C : G.Coloring α) :
    IsPartialProperColoring G (fun v ↦ some (C v)) := by
  intro u v hadj a hu hv
  rw [Option.some.injEq] at hu hv
  exact C.valid hadj (hu.trans hv.symm)

end ProperPartialColoring

/-! ### 3. Double-Partition Colorings, Feasibility, and Chromatic Number -/

section DoublePartitionColoring

variable {V α β : Type*} {G : SimpleGraph V} {P Q : Set (Set V)}

/-- A partial coloring `c : V → Option α` is a *double-partition coloring* of `(G, P, Q)` if:
1. `c` is a partial proper coloring of `G`,
2. `(C1)` every `p ∈ P` contains a unique colored vertex, and
3. `(C2)` within every `q ∈ Q`, all colored vertices receive the same color. -/
def IsDoublePartitionColoring (G : SimpleGraph V) (P Q : Set (Set V)) (c : V → Option α) : Prop :=
  IsPartialProperColoring G c ∧
    (∀ p ∈ P, ∃! v : V, v ∈ p ∧ (c v).isSome) ∧
    (∀ q ∈ Q, ∀ ⦃u v : V⦄, u ∈ q → v ∈ q → ∀ ⦃a b : α⦄, c u = some a → c v = some b → a = b)

theorem isDoublePartitionColoring_def (G : SimpleGraph V) (P Q : Set (Set V)) (c : V → Option α) :
    IsDoublePartitionColoring G P Q c =
      (IsPartialProperColoring G c ∧ (∀ p ∈ P, ∃! v : V, v ∈ p ∧ (c v).isSome) ∧
        (∀ q ∈ Q, ∀ ⦃u v : V⦄, u ∈ q → v ∈ q →
          ∀ ⦃a b : α⦄, c u = some a → c v = some b → a = b)) := rfl

@[grind =]
theorem isDoublePartitionColoring_iff {c : V → Option α} :
    IsDoublePartitionColoring G P Q c ↔
      IsPartialProperColoring G c ∧ (∀ p ∈ P, ∃! v : V, v ∈ p ∧ (c v).isSome) ∧
        (∀ q ∈ Q, ∀ ⦃u v : V⦄, u ∈ q → v ∈ q →
          ∀ ⦃a b : α⦄, c u = some a → c v = some b → a = b) := Iff.rfl

/-- A double-partition coloring is a partial proper coloring. -/
theorem IsDoublePartitionColoring.isPartialProperColoring {c : V → Option α}
    (hc : IsDoublePartitionColoring G P Q c) : IsPartialProperColoring G c := hc.1

/-- Constraint `(C1)`: every `p ∈ P` has a unique colored vertex under `c`. -/
theorem IsDoublePartitionColoring.existsUnique_part {c : V → Option α}
    (hc : IsDoublePartitionColoring G P Q c) {p : Set V} (hp : p ∈ P) :
    ∃! v : V, v ∈ p ∧ (c v).isSome := hc.2.1 p hp

/-- Constraint `(C2)`: colored vertices in the same `q ∈ Q` are assigned equal colors. -/
theorem IsDoublePartitionColoring.eq_of_mem_part {c : V → Option α}
    (hc : IsDoublePartitionColoring G P Q c) {q : Set V} (hq : q ∈ Q) {u v : V}
    (hu : u ∈ q) (hv : v ∈ q) {a b : α} (hcu : c u = some a) (hcv : c v = some b) : a = b :=
  hc.2.2 q hq hu hv hcu hcv

/-- Any two colored vertices belonging to a common `q ∈ Q` satisfy `c u = c v`. -/
theorem IsDoublePartitionColoring.color_eq_of_mem_part {c : V → Option α}
    (hc : IsDoublePartitionColoring G P Q c) {q : Set V} (hq : q ∈ Q) {u v : V}
    (hu : u ∈ q) (hv : v ∈ q) (hcu : (c u).isSome) (hcv : (c v).isSome) : c u = c v := by
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hcu
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hcv
  rw [ha, hb, hc.eq_of_mem_part hq hu hv ha hb]

/-- Any two colored vertices belonging to the same `p ∈ P` are equal. -/
theorem IsDoublePartitionColoring.eq_of_mem_same_part {c : V → Option α}
    (hc : IsDoublePartitionColoring G P Q c) {p : Set V} (hp : p ∈ P) {u v : V}
    (hu : u ∈ p) (hv : v ∈ p) (hcu : (c u).isSome) (hcv : (c v).isSome) : u = v :=
  (hc.existsUnique_part hp).unique ⟨hu, hcu⟩ ⟨hv, hcv⟩

/-- Every singleton part `{u} ∈ P` forces `u` to be colored in any double-partition coloring. -/
theorem IsDoublePartitionColoring.isSome_of_singleton_mem {c : V → Option α}
    (hc : IsDoublePartitionColoring G P Q c) {u : V} (hu : ({u} : Set V) ∈ P) : (c u).isSome := by
  obtain ⟨w, ⟨hw, hcw⟩, -⟩ := hc.existsUnique_part hu
  rwa [Set.mem_singleton_iff.mp hw] at hcw

/-- If `u` and `v` lie in a common `q ∈ Q` and `G.Adj u v`, they cannot both be colored. -/
theorem IsDoublePartitionColoring.not_isSome_of_adj_of_mem_part {c : V → Option α}
    (hc : IsDoublePartitionColoring G P Q c) {q : Set V} (hq : q ∈ Q) {u v : V}
    (hu : u ∈ q) (hv : v ∈ q) (hadj : G.Adj u v) (hcu : (c u).isSome) : ¬ (c v).isSome := by
  intro hcv
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hcu
  exact hc.isPartialProperColoring hadj a ha ((hc.color_eq_of_mem_part hq hu hv hcu hcv).symm ▸ ha)

/-- Composing a double-partition coloring with an injective palette map yields a double-partition
coloring. -/
theorem IsDoublePartitionColoring.map_injective {f : α → β} (hf : Function.Injective f)
    {c : V → Option α} (hc : IsDoublePartitionColoring G P Q c) :
    IsDoublePartitionColoring G P Q (fun v ↦ (c v).map f) := by
  refine ⟨hc.1.map_injective hf, fun p hp ↦ by simpa using hc.existsUnique_part hp, ?_⟩
  intro q hq u v hu hv b₁ b₂ hcu hcv
  rw [Option.map_eq_some_iff] at hcu hcv
  rcases hcu with ⟨a₁, hcu, rfl⟩; rcases hcv with ⟨a₂, hcv, rfl⟩
  exact congrArg f (hc.eq_of_mem_part hq hu hv hcu hcv)

/-- Injective palette relabeling preserves and reflects `IsDoublePartitionColoring`. -/
theorem isDoublePartitionColoring_map_iff {f : α → β} (hf : Function.Injective f)
    {c : V → Option α} :
    IsDoublePartitionColoring G P Q (fun v ↦ (c v).map f) ↔ IsDoublePartitionColoring G P Q c :=
  ⟨fun hc ↦ ⟨(isPartialProperColoring_map_iff hf).mp hc.1,
    fun p hp ↦ by simpa using hc.existsUnique_part hp, fun _ hq _ _ hu hv _ _ hcu hcv ↦
      hf (hc.eq_of_mem_part hq hu hv (by simp [hcu]) (by simp [hcv]))⟩,
    IsDoublePartitionColoring.map_injective hf⟩

@[simp]
theorem isDoublePartitionColoring_map_embedding (f : α ↪ β) {c : V → Option α} :
    IsDoublePartitionColoring G P Q (fun v ↦ (c v).map f) ↔ IsDoublePartitionColoring G P Q c :=
  isDoublePartitionColoring_map_iff f.injective

private lemma isDoublePartitionColoring_liftUsedColors {c : V → Option α}
    (hc : IsDoublePartitionColoring G P Q c) :
    IsDoublePartitionColoring G P Q (liftUsedColors c) := by
  rwa [← isDoublePartitionColoring_map_iff Subtype.val_injective, map_val_liftUsedColors]

/-- Any double-partition coloring `c` with finitely many active colors `(usedColors c).ncard = k`
can be compressed to `Fin k` while preserving `coloredSet` and using all `k` colors. -/
theorem IsDoublePartitionColoring.exists_fin_of_ncard_usedColors_eq {c : V → Option α}
    (hc : IsDoublePartitionColoring G P Q c) (hfin : (usedColors c).Finite) {k : ℕ}
    (hk : (usedColors c).ncard = k) :
    ∃ c' : V → Option (Fin k),
      IsDoublePartitionColoring G P Q c' ∧ coloredSet c' = coloredSet c ∧
        usedColors c' = Set.univ := by
  have : Finite (usedColors c) := hfin.to_subtype
  have := Fintype.ofFinite (usedColors c)
  have hcard : Fintype.card (usedColors c) = k := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hk]
  let e : usedColors c ≃ Fin k := Fintype.equivFinOfCardEq hcard
  refine ⟨fun v ↦ (liftUsedColors c v).map e,
    (isDoublePartitionColoring_liftUsedColors hc).map_injective e.injective, ?_, ?_⟩
  · rw [coloredSet_map, ← coloredSet_map Subtype.val, map_val_liftUsedColors]
  · rw [usedColors_map, usedColors_liftUsedColors, Set.image_univ, Equiv.range_eq_univ]

/-- Any double-partition coloring `c` with `(usedColors c).Finite` and `(usedColors c).ncard ≤ k`
can be relabeled into `Fin k` with the exact same `coloredSet`. -/
theorem IsDoublePartitionColoring.exists_fin_of_ncard_usedColors_le {c : V → Option α}
    (hc : IsDoublePartitionColoring G P Q c) (hfin : (usedColors c).Finite) {k : ℕ}
    (hk : (usedColors c).ncard ≤ k) :
    ∃ c' : V → Option (Fin k),
      IsDoublePartitionColoring G P Q c' ∧ coloredSet c' = coloredSet c := by
  obtain ⟨c₀, hc₀, hcol, -⟩ := hc.exists_fin_of_ncard_usedColors_eq hfin rfl
  exact ⟨fun v ↦ (c₀ v).map (Fin.castLE hk),
    hc₀.map_injective (Fin.castLE_injective hk), (coloredSet_map _ c₀).trans hcol⟩

/-- `(G, P, Q)` is *`k`-double-partition colorable* if it admits a double-partition coloring with
palette `Fin k`. -/
def IsDoublePartitionColorable (G : SimpleGraph V) (P Q : Set (Set V)) (k : ℕ) : Prop :=
  ∃ c : V → Option (Fin k), IsDoublePartitionColoring G P Q c

theorem isDoublePartitionColorable_def (G : SimpleGraph V) (P Q : Set (Set V)) (k : ℕ) :
    IsDoublePartitionColorable G P Q k =
      (∃ c : V → Option (Fin k), IsDoublePartitionColoring G P Q c) := rfl

@[grind =]
theorem isDoublePartitionColorable_iff {k : ℕ} :
    IsDoublePartitionColorable G P Q k ↔
      ∃ c : V → Option (Fin k), IsDoublePartitionColoring G P Q c := Iff.rfl

/-- Any double-partition coloring `c` using finitely many colors with `(usedColors c).ncard ≤ k`
witnesses `IsDoublePartitionColorable G P Q k`. -/
theorem IsDoublePartitionColoring.isDoublePartitionColorable_of_ncard_le {c : V → Option α}
    (hc : IsDoublePartitionColoring G P Q c) (hfin : (usedColors c).Finite) {k : ℕ}
    (hk : (usedColors c).ncard ≤ k) : IsDoublePartitionColorable G P Q k :=
  let ⟨c', hc', _⟩ := hc.exists_fin_of_ncard_usedColors_le hfin hk; ⟨c', hc'⟩

/-- Equivalence of `Fin k`-palette colorability with existence of a `ℕ`-valued double-partition
coloring having at most `k` active colors. -/
theorem isDoublePartitionColorable_iff_exists_nat {k : ℕ} :
    IsDoublePartitionColorable G P Q k ↔
      ∃ c : V → Option ℕ,
        IsDoublePartitionColoring G P Q c ∧ (usedColors c).Finite ∧ (usedColors c).ncard ≤ k := by
  refine ⟨?_, fun ⟨c, hc, hfin, hk⟩ ↦ hc.isDoublePartitionColorable_of_ncard_le hfin hk⟩
  rintro ⟨c, hc⟩
  refine ⟨fun v ↦ (c v).map Fin.val, hc.map_injective Fin.val_injective, ?_, ?_⟩
  · rw [usedColors_map]; exact (Set.toFinite (usedColors c)).image Fin.val
  · rw [usedColors_map, Set.ncard_image_of_injective _ Fin.val_injective]
    exact (ncard_usedColors_le_card c).trans_eq (Fintype.card_fin k)

@[simp, grind =]
theorem isDoublePartitionColorable_zero_iff :
    IsDoublePartitionColorable G P Q 0 ↔ P = ∅ := by
  refine ⟨?_, fun h ↦ h ▸ ⟨fun _ ↦ none, isPartialProperColoring_const_none,
    fun _ hp ↦ False.elim hp, fun _ _ _ _ _ _ a ↦ Fin.elim0 a⟩⟩
  rintro ⟨c, -, hc₁, -⟩
  rw [Set.eq_empty_iff_forall_notMem]
  intro p hp
  obtain ⟨v, ⟨-, hcv⟩, -⟩ := hc₁ p hp
  obtain ⟨a, -⟩ := Option.isSome_iff_exists.mp hcv
  exact Fin.elim0 a

/-- Monotonicity of `IsDoublePartitionColorable` in the number of available colors. -/
theorem IsDoublePartitionColorable.mono {k m : ℕ} (hkm : k ≤ m)
    (hc : IsDoublePartitionColorable G P Q k) : IsDoublePartitionColorable G P Q m :=
  let ⟨c, hc⟩ := hc
  ⟨fun v ↦ (c v).map (Fin.castLE hkm), hc.map_injective (Fin.castLE_injective hkm)⟩

/-- An instance `(G, P, Q)` of the Double-Partition Coloring Problem is *feasible* if it admits a
double-partition coloring with finitely many colors. -/
def IsDPCPFeasible (G : SimpleGraph V) (P Q : Set (Set V)) : Prop :=
  ∃ k : ℕ, IsDoublePartitionColorable G P Q k

theorem isDPCPFeasible_def (G : SimpleGraph V) (P Q : Set (Set V)) :
    IsDPCPFeasible G P Q = (∃ k : ℕ, IsDoublePartitionColorable G P Q k) := rfl

@[grind =]
theorem isDPCPFeasible_iff :
    IsDPCPFeasible G P Q ↔ ∃ k : ℕ, IsDoublePartitionColorable G P Q k := Iff.rfl

theorem IsDoublePartitionColorable.isDPCPFeasible {k : ℕ}
    (hc : IsDoublePartitionColorable G P Q k) : IsDPCPFeasible G P Q := ⟨k, hc⟩

/-- The *double-partition chromatic number* `doublePartitionChromaticNumber G P Q : ℕ∞` is the
minimum number of colors `k : ℕ` for which `IsDoublePartitionColorable G P Q k`, or `⊤` when
`(G, P, Q)` is infeasible. -/
noncomputable def doublePartitionChromaticNumber (G : SimpleGraph V) (P Q : Set (Set V)) : ℕ∞ :=
  ⨅ k ∈ Set.ofPred (IsDoublePartitionColorable G P Q), (k : ℕ∞)

theorem doublePartitionChromaticNumber_def (G : SimpleGraph V) (P Q : Set (Set V)) :
    doublePartitionChromaticNumber G P Q =
      ⨅ k ∈ Set.ofPred (IsDoublePartitionColorable G P Q), (k : ℕ∞) := rfl

/-- If `G` is `k`-double-partition colorable, then `doublePartitionChromaticNumber G P Q ≤ k`. -/
theorem IsDoublePartitionColorable.doublePartitionChromaticNumber_le {k : ℕ}
    (hc : IsDoublePartitionColorable G P Q k) : doublePartitionChromaticNumber G P Q ≤ k :=
  iInf₂_le k hc

/-- For a feasible instance, `doublePartitionChromaticNumber G P Q` equals the natural-number
infimum cast to `ℕ∞`. -/
theorem IsDPCPFeasible.doublePartitionChromaticNumber_eq_sInf (h : IsDPCPFeasible G P Q) :
    doublePartitionChromaticNumber G P Q =
      ↑(sInf {k : ℕ | IsDoublePartitionColorable G P Q k}) := by
  obtain ⟨k, hk⟩ := h; rw [ENat.natCast_sInf ⟨k, hk⟩, doublePartitionChromaticNumber]

@[simp, grind =]
theorem doublePartitionChromaticNumber_eq_top_iff :
    doublePartitionChromaticNumber G P Q = ⊤ ↔ ¬ IsDPCPFeasible G P Q := by
  simp [doublePartitionChromaticNumber, IsDPCPFeasible]

/-- `(G, P, Q)` is feasible if and only if `doublePartitionChromaticNumber G P Q ≠ ⊤`. -/
theorem isDPCPFeasible_iff_doublePartitionChromaticNumber_ne_top :
    IsDPCPFeasible G P Q ↔ doublePartitionChromaticNumber G P Q ≠ ⊤ := by simp

/-- `(G, P, Q)` is feasible if and only if `doublePartitionChromaticNumber G P Q < ⊤`. -/
theorem isDPCPFeasible_iff_doublePartitionChromaticNumber_lt_top :
    IsDPCPFeasible G P Q ↔ doublePartitionChromaticNumber G P Q < ⊤ := by
  rw [lt_top_iff_ne_top, isDPCPFeasible_iff_doublePartitionChromaticNumber_ne_top]

/-- `doublePartitionChromaticNumber G P Q ≤ k` holds if and only if `(G, P, Q)` is
`k`-double-partition colorable. -/
@[simp, grind =]
theorem doublePartitionChromaticNumber_le_iff {k : ℕ} :
    doublePartitionChromaticNumber G P Q ≤ k ↔ IsDoublePartitionColorable G P Q k := by
  refine ⟨fun h ↦ ?_, IsDoublePartitionColorable.doublePartitionChromaticNumber_le⟩
  have hfeas : IsDPCPFeasible G P Q :=
    isDPCPFeasible_iff_doublePartitionChromaticNumber_lt_top.mpr
      (h.trans_lt (ENat.natCast_lt_top k))
  rw [hfeas.doublePartitionChromaticNumber_eq_sInf, Nat.cast_le] at h
  obtain ⟨m, hm⟩ := hfeas
  have hmem := Nat.sInf_mem (s := {n : ℕ | IsDoublePartitionColorable G P Q n}) ⟨m, hm⟩
  rw [Set.mem_ofPred_eq] at hmem
  exact hmem.mono h

/-- Lower bound characterization of `doublePartitionChromaticNumber G P Q`. -/
theorem le_doublePartitionChromaticNumber_iff {n : ℕ∞} :
    n ≤ doublePartitionChromaticNumber G P Q ↔
      ∀ k : ℕ, IsDoublePartitionColorable G P Q k → n ≤ k := by
  simp [doublePartitionChromaticNumber]

/-- Every feasible DPCP instance attains its chromatic number at
`(doublePartitionChromaticNumber G P Q).toNat`. -/
theorem IsDPCPFeasible.isDoublePartitionColorable_toNat (h : IsDPCPFeasible G P Q) :
    IsDoublePartitionColorable G P Q (doublePartitionChromaticNumber G P Q).toNat := by
  rw [← doublePartitionChromaticNumber_le_iff,
    ENat.natCast_toNat (isDPCPFeasible_iff_doublePartitionChromaticNumber_ne_top.mp h)]

/-- Casting `(doublePartitionChromaticNumber G P Q).toNat` back to `ℕ∞` recovers
`doublePartitionChromaticNumber G P Q` whenever `(G, P, Q)` is feasible. -/
theorem IsDPCPFeasible.natCast_toNat_doublePartitionChromaticNumber (h : IsDPCPFeasible G P Q) :
    ((doublePartitionChromaticNumber G P Q).toNat : ℕ∞) =
      doublePartitionChromaticNumber G P Q :=
  ENat.natCast_toNat (isDPCPFeasible_iff_doublePartitionChromaticNumber_ne_top.mp h)

/-- Exact characterization of `doublePartitionChromaticNumber G P Q = k` for `k : ℕ`. -/
theorem doublePartitionChromaticNumber_eq_natCast_iff {k : ℕ} :
    doublePartitionChromaticNumber G P Q = k ↔
      IsDoublePartitionColorable G P Q k ∧ ∀ m < k, ¬ IsDoublePartitionColorable G P Q m := by
  rw [le_antisymm_iff, doublePartitionChromaticNumber_le_iff,
    le_doublePartitionChromaticNumber_iff]
  exact and_congr_right fun _ ↦ ⟨fun h m hm hmc ↦ hm.not_ge (Nat.cast_le.mp (h m hmc)),
    fun h m hmc ↦ Nat.cast_le.mpr (not_lt.mp fun hm ↦ h m hm hmc)⟩

/-- Whenever `P` is nonempty, at least one color is required:
`1 ≤ doublePartitionChromaticNumber G P Q`. -/
theorem one_le_doublePartitionChromaticNumber_of_nonempty (hP : P.Nonempty) :
    1 ≤ doublePartitionChromaticNumber G P Q := by
  rw [le_doublePartitionChromaticNumber_iff]
  rintro (_ | k) hk
  · exact False.elim (hP.ne_empty (isDoublePartitionColorable_zero_iff.mp hk))
  · exact Nat.cast_le.mpr (Nat.succ_pos k)

/-- On a finite vertex type `V`, `(G, P, Q)` is feasible if and only if it admits a
double-partition coloring using `V` itself as the color palette. -/
theorem isDPCPFeasible_iff_exists_self_coloring [Finite V] :
    IsDPCPFeasible G P Q ↔ ∃ c : V → Option V, IsDoublePartitionColoring G P Q c := by
  refine ⟨?_, fun ⟨c, hc⟩ ↦
    ⟨_, hc.isDoublePartitionColorable_of_ncard_le (finite_usedColors c) le_rfl⟩⟩
  rintro ⟨_, c, hc⟩
  let w : usedColors c → V := fun x ↦ x.2.choose
  have hw_inj : Function.Injective w := fun x y hxy ↦ Subtype.ext <| by
    have hx : c (w x) = some x.1 := x.2.choose_spec
    rw [hxy, y.2.choose_spec, Option.some.injEq] at hx; exact hx.symm
  exact ⟨fun v ↦ (liftUsedColors c v).map w,
    (isDoublePartitionColoring_liftUsedColors hc).map_injective hw_inj⟩

end DoublePartitionColoring

section GraphIso

variable {V₁ V₂ α : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {P Q : Set (Set V₁)}

/-- Graph isomorphism invariance of `IsDoublePartitionColoring`. -/
theorem isDoublePartitionColoring_map_iso_iff (e : G₁ ≃g G₂) {c : V₂ → Option α} :
    IsDoublePartitionColoring G₂ ((Set.image e) '' P) ((Set.image e) '' Q) c ↔
      IsDoublePartitionColoring G₁ P Q (c ∘ e) := by
  refine ⟨fun hc ↦ ⟨fun u v hadj a hcu hcv ↦ hc.1 (e.map_rel_iff.mpr hadj) a hcu hcv, ?_,
    fun q hq u v hu hv a b hcu hcv ↦
      hc.2.2 (e '' q) ⟨q, hq, rfl⟩ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩ hcu hcv⟩, fun hc ↦ ⟨?_, ?_, ?_⟩⟩
  · intro p hp
    obtain ⟨_, ⟨⟨u, hu, rfl⟩, hcw⟩, huniq⟩ := hc.2.1 (e '' p) ⟨p, hp, rfl⟩
    exact ⟨u, ⟨hu, hcw⟩, fun v ⟨hv, hcv⟩ ↦ e.injective (huniq (e v) ⟨⟨v, hv, rfl⟩, hcv⟩)⟩
  · intro u v hadj a hcu hcv
    exact hc.1 (e.symm.map_rel_iff.mpr hadj) a
      (by simpa [Function.comp] using hcu) (by simpa [Function.comp] using hcv)
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨u, ⟨hu, hcu⟩, huniq⟩ := hc.2.1 p hp
    refine ⟨e u, ⟨⟨u, hu, rfl⟩, hcu⟩, ?_⟩
    rintro _ ⟨⟨v, hv, rfl⟩, hcv⟩
    exact congrArg e (huniq v ⟨hv, hcv⟩)
  · rintro _ ⟨q, hq, rfl⟩ _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩ a b hcu hcv
    exact hc.eq_of_mem_part hq hu hv hcu hcv

/-- Graph isomorphism invariance of `IsDoublePartitionColorable`. -/
theorem isDoublePartitionColorable_map_iso_iff (e : G₁ ≃g G₂) {k : ℕ} :
    IsDoublePartitionColorable G₂ ((Set.image e) '' P) ((Set.image e) '' Q) k ↔
      IsDoublePartitionColorable G₁ P Q k := by
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨c ∘ e, (isDoublePartitionColoring_map_iso_iff e).mp hc⟩, fun ⟨c, hc⟩ ↦ ?_⟩
  refine ⟨c ∘ e.symm, (isDoublePartitionColoring_map_iso_iff e).mpr ?_⟩
  rwa [show (c ∘ e.symm) ∘ e = c by ext; simp]

/-- Graph isomorphism invariance of `IsDPCPFeasible`. -/
theorem isDPCPFeasible_map_iso_iff (e : G₁ ≃g G₂) :
    IsDPCPFeasible G₂ ((Set.image e) '' P) ((Set.image e) '' Q) ↔ IsDPCPFeasible G₁ P Q :=
  exists_congr fun _ ↦ isDoublePartitionColorable_map_iso_iff e

/-- Graph isomorphism invariance of `doublePartitionChromaticNumber`. -/
theorem doublePartitionChromaticNumber_map_iso (e : G₁ ≃g G₂) :
    doublePartitionChromaticNumber G₂ ((Set.image e) '' P) ((Set.image e) '' Q) =
      doublePartitionChromaticNumber G₁ P Q := by
  simp only [doublePartitionChromaticNumber, Set.mem_ofPred_eq,
    isDoublePartitionColorable_map_iso_iff e]

end GraphIso

/-! ### 4. Partition Coloring Problem (PCP) and VCP Specializations -/

section PartitionColoring

variable {V α : Type*} {G : SimpleGraph V} {P Q : Set (Set V)}

/-- A *partition coloring* of `(G, P)` is a partial proper coloring of `G` that colors a unique
vertex in every part `p ∈ P`. -/
def IsPartitionColoring (G : SimpleGraph V) (P : Set (Set V)) (c : V → Option α) : Prop :=
  IsPartialProperColoring G c ∧ ∀ p ∈ P, ∃! v : V, v ∈ p ∧ (c v).isSome

theorem isPartitionColoring_def (G : SimpleGraph V) (P : Set (Set V)) (c : V → Option α) :
    IsPartitionColoring G P c =
      (IsPartialProperColoring G c ∧ ∀ p ∈ P, ∃! v : V, v ∈ p ∧ (c v).isSome) := rfl

@[grind =]
theorem isPartitionColoring_iff {c : V → Option α} :
    IsPartitionColoring G P c ↔
      IsPartialProperColoring G c ∧ ∀ p ∈ P, ∃! v : V, v ∈ p ∧ (c v).isSome := Iff.rfl

/-- Every double-partition coloring of `(G, P, Q)` is in particular a partition coloring of
`(G, P)`. -/
theorem IsDoublePartitionColoring.isPartitionColoring {c : V → Option α}
    (hc : IsDoublePartitionColoring G P Q c) : IsPartitionColoring G P c := ⟨hc.1, hc.2.1⟩

/-- `(G, P)` is *`k`-partition colorable* if it admits a partition coloring into `Fin k`. -/
def IsPartitionColorable (G : SimpleGraph V) (P : Set (Set V)) (k : ℕ) : Prop :=
  ∃ c : V → Option (Fin k), IsPartitionColoring G P c

theorem isPartitionColorable_def (G : SimpleGraph V) (P : Set (Set V)) (k : ℕ) :
    IsPartitionColorable G P k = (∃ c : V → Option (Fin k), IsPartitionColoring G P c) := rfl

@[grind =]
theorem isPartitionColorable_iff {k : ℕ} :
    IsPartitionColorable G P k ↔ ∃ c : V → Option (Fin k), IsPartitionColoring G P c := Iff.rfl

/-- Monotonicity of `IsPartitionColorable` in `k`. -/
theorem IsPartitionColorable.mono {k m : ℕ} (hkm : k ≤ m)
    (hc : IsPartitionColorable G P k) : IsPartitionColorable G P m :=
  let ⟨c, hc₁, hc₂⟩ := hc
  ⟨fun v ↦ (c v).map (Fin.castLE hkm), hc₁.map_injective (Fin.castLE_injective hkm),
    fun p hp ↦ by simpa using hc₂ p hp⟩

/-- The *partition chromatic number* `partitionChromaticNumber G P : ℕ∞` is the minimum `k : ℕ`
for which `IsPartitionColorable G P k`, or `⊤` if none exists. -/
noncomputable def partitionChromaticNumber (G : SimpleGraph V) (P : Set (Set V)) : ℕ∞ :=
  ⨅ k ∈ Set.ofPred (IsPartitionColorable G P), (k : ℕ∞)

theorem partitionChromaticNumber_def (G : SimpleGraph V) (P : Set (Set V)) :
    partitionChromaticNumber G P = ⨅ k ∈ Set.ofPred (IsPartitionColorable G P), (k : ℕ∞) := rfl

/-- Whenever every `q ∈ Q` is contained in some `p ∈ P`, constraint `(C2)` is redundant and
double-partition colorings of `(G, P, Q)` coincide with partition colorings of `(G, P)`. -/
theorem isDoublePartitionColoring_iff_isPartitionColoring_of_forall_subset
    (hQP : ∀ q ∈ Q, ∃ p ∈ P, q ⊆ p) {c : V → Option α} :
    IsDoublePartitionColoring G P Q c ↔ IsPartitionColoring G P c := by
  refine ⟨IsDoublePartitionColoring.isPartitionColoring, fun ⟨hc₁, hc₂⟩ ↦ ⟨hc₁, hc₂, ?_⟩⟩
  intro q hq u v hu hv a b hcu hcv
  obtain ⟨p, hp, hqp⟩ := hQP q hq
  have huv : u = v := (hc₂ p hp).unique ⟨hqp hu, by simp [hcu]⟩ ⟨hqp hv, by simp [hcv]⟩
  rw [huv, hcv, Option.some.injEq] at hcu; exact hcu.symm

/-- Under `∀ q ∈ Q, ∃ p ∈ P, q ⊆ p`, `k`-double-partition colorability coincides with
`k`-partition colorability. -/
theorem isDoublePartitionColorable_iff_isPartitionColorable_of_forall_subset
    (hQP : ∀ q ∈ Q, ∃ p ∈ P, q ⊆ p) {k : ℕ} :
    IsDoublePartitionColorable G P Q k ↔ IsPartitionColorable G P k :=
  exists_congr fun _ ↦ isDoublePartitionColoring_iff_isPartitionColoring_of_forall_subset hQP

/-- Under `∀ q ∈ Q, ∃ p ∈ P, q ⊆ p`, the double-partition chromatic number equals the partition
chromatic number. -/
theorem doublePartitionChromaticNumber_eq_partitionChromaticNumber_of_forall_subset
    (hQP : ∀ q ∈ Q, ∃ p ∈ P, q ⊆ p) :
    doublePartitionChromaticNumber G P Q = partitionChromaticNumber G P := by
  simp only [doublePartitionChromaticNumber, partitionChromaticNumber, Set.mem_ofPred_eq,
    isDoublePartitionColorable_iff_isPartitionColorable_of_forall_subset hQP]

@[simp, grind =]
theorem isDoublePartitionColoring_singleton_right {c : V → Option α} :
    IsDoublePartitionColoring G P (singletonPartition V) c ↔ IsPartitionColoring G P c := by
  refine ⟨IsDoublePartitionColoring.isPartitionColoring, fun ⟨hc₁, hc₂⟩ ↦ ⟨hc₁, hc₂, ?_⟩⟩
  intro q hq u v hu hv a b hcu hcv
  obtain ⟨w, rfl⟩ := mem_singletonPartition_iff.mp hq
  rw [Set.mem_singleton_iff.mp hu, ← Set.mem_singleton_iff.mp hv, hcv, Option.some.injEq] at hcu
  exact hcu.symm

@[simp, grind =]
theorem isDoublePartitionColorable_singleton_right {k : ℕ} :
    IsDoublePartitionColorable G P (singletonPartition V) k ↔ IsPartitionColorable G P k :=
  exists_congr fun _ ↦ isDoublePartitionColoring_singleton_right

@[simp, grind =]
theorem doublePartitionChromaticNumber_singleton_right :
    doublePartitionChromaticNumber G P (singletonPartition V) = partitionChromaticNumber G P := by
  simp [doublePartitionChromaticNumber, partitionChromaticNumber]

@[simp, grind =]
theorem partitionChromaticNumber_le_iff {k : ℕ} :
    partitionChromaticNumber G P ≤ k ↔ IsPartitionColorable G P k := by
  rw [← doublePartitionChromaticNumber_singleton_right (G := G) (P := P),
    doublePartitionChromaticNumber_le_iff, isDoublePartitionColorable_singleton_right]

/-- The partition chromatic number never exceeds the double-partition chromatic number. -/
theorem partitionChromaticNumber_le_doublePartitionChromaticNumber :
    partitionChromaticNumber G P ≤ doublePartitionChromaticNumber G P Q :=
  le_doublePartitionChromaticNumber_iff.mpr fun _ ⟨c, hc⟩ ↦
    partitionChromaticNumber_le_iff.mpr ⟨c, hc.isPartitionColoring⟩

/-- Partition colorability with respect to `singletonPartition V` coincides with classical vertex
colorability `G.Colorable k`. -/
@[simp, grind =]
theorem isPartitionColorable_singleton {k : ℕ} :
    IsPartitionColorable G (singletonPartition V) k ↔ G.Colorable k := by
  refine ⟨?_, fun ⟨C⟩ ↦ ⟨fun v ↦ some (C v), isPartialProperColoring_of_coloring C, fun p hp ↦ ?_⟩⟩
  · rintro ⟨c, hc₁, hc₂⟩
    have hall : ∀ v : V, (c v).isSome := fun v ↦ by
      obtain ⟨w, ⟨hw, hcw⟩, -⟩ := hc₂ {v} ⟨v, rfl⟩; rwa [Set.mem_singleton_iff.mp hw] at hcw
    exact ⟨Coloring.mk (fun v ↦ (c v).get (hall v)) fun hadj hcol ↦
      hc₁ hadj _ (Option.some_get (hall _)).symm (hcol ▸ (Option.some_get (hall _)).symm)⟩
  · obtain ⟨v, rfl⟩ := mem_singletonPartition_iff.mp hp
    exact ⟨v, ⟨rfl, by simp⟩, fun u hu ↦ hu.1⟩

/-- The partition chromatic number on `singletonPartition V` equals `G.chromaticNumber`. -/
@[simp, grind =]
theorem partitionChromaticNumber_singleton :
    partitionChromaticNumber G (singletonPartition V) = G.chromaticNumber := by
  simp only [partitionChromaticNumber, chromaticNumber, Set.mem_ofPred_eq,
    isPartitionColorable_singleton]

/-- Double-partition colorability when both partitions are `singletonPartition V` coincides with
classical vertex colorability. -/
theorem isDoublePartitionColorable_singleton_singleton {k : ℕ} :
    IsDoublePartitionColorable G (singletonPartition V) (singletonPartition V) k ↔ G.Colorable k :=
  by simp

/-- When `P = singletonPartition V` and `Q = singletonPartition V`, the double-partition chromatic
number equals `G.chromaticNumber`. -/
theorem doublePartitionChromaticNumber_singleton_singleton :
    doublePartitionChromaticNumber G (singletonPartition V) (singletonPartition V) =
      G.chromaticNumber := by simp

end PartitionColoring

/-! ### 5. Intra-Part Adjacency Invariance -/

section IntraPartInvariance

variable {V α : Type*} {G G₁ G₂ : SimpleGraph V} {P Q : Set (Set V)}

/-- The graph obtained from `G` by turning every set `p ∈ P` into a clique, adding edges between
any two distinct vertices sharing some `p ∈ P`. -/
def cliquifyParts (G : SimpleGraph V) (P : Set (Set V)) : SimpleGraph V where
  Adj u v := G.Adj u v ∨ (u ≠ v ∧ ∃ p ∈ P, u ∈ p ∧ v ∈ p)
  symm := ⟨fun _ _ h ↦ h.elim (fun hadj ↦ Or.inl hadj.symm)
    fun ⟨hne, p, hp, hu, hv⟩ ↦ Or.inr ⟨hne.symm, p, hp, hv, hu⟩⟩
  loopless := ⟨fun v h ↦ h.elim (G.loopless.irrefl v) fun hp ↦ hp.1 rfl⟩

theorem cliquifyParts_def (G : SimpleGraph V) (P : Set (Set V)) :
    (cliquifyParts G P).Adj = fun u v ↦ G.Adj u v ∨ (u ≠ v ∧ ∃ p ∈ P, u ∈ p ∧ v ∈ p) := rfl

@[simp, grind =]
theorem cliquifyParts_adj {u v : V} :
    (cliquifyParts G P).Adj u v ↔ G.Adj u v ∨ (u ≠ v ∧ ∃ p ∈ P, u ∈ p ∧ v ∈ p) := Iff.rfl

/-- `G` is a spanning subgraph of `cliquifyParts G P`. -/
theorem le_cliquifyParts : G ≤ cliquifyParts G P := fun _ _ hadj ↦ Or.inl hadj

/-- Every `p ∈ P` induces a clique in `cliquifyParts G P`. -/
theorem isClique_cliquifyParts {p : Set V} (hp : p ∈ P) : (cliquifyParts G P).IsClique p :=
  fun _ hu _ hv hne ↦ Or.inr ⟨hne, p, hp, hu, hv⟩

/-- The graph obtained from `G` by deleting all edges whose endpoints share some `p ∈ P`, turning
every `p ∈ P` into an independent set. -/
def stabilizeParts (G : SimpleGraph V) (P : Set (Set V)) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ ∀ p ∈ P, ¬ (u ∈ p ∧ v ∈ p)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, fun p hp ⟨hv, hu⟩ ↦ h.2 p hp ⟨hu, hv⟩⟩⟩
  loopless := ⟨fun v h ↦ G.loopless.irrefl v h.1⟩

theorem stabilizeParts_def (G : SimpleGraph V) (P : Set (Set V)) :
    (stabilizeParts G P).Adj = fun u v ↦ G.Adj u v ∧ ∀ p ∈ P, ¬ (u ∈ p ∧ v ∈ p) := rfl

@[simp, grind =]
theorem stabilizeParts_adj {u v : V} :
    (stabilizeParts G P).Adj u v ↔ G.Adj u v ∧ ∀ p ∈ P, ¬ (u ∈ p ∧ v ∈ p) := Iff.rfl

/-- `stabilizeParts G P` is a spanning subgraph of `G`. -/
theorem stabilizeParts_le : stabilizeParts G P ≤ G := fun _ _ hadj ↦ hadj.1

/-- Every `p ∈ P` is an independent set in `stabilizeParts G P`. -/
theorem isIndepSet_stabilizeParts {p : Set V} (hp : p ∈ P) : (stabilizeParts G P).IsIndepSet p :=
  fun _ hu _ hv _ hadj ↦ hadj.2 p hp ⟨hu, hv⟩

private lemma isPartialProperColoring_of_adj_iff_of_unique
    (hcross : ∀ u v : V, (∀ p ∈ P, ¬ (u ∈ p ∧ v ∈ p)) → (G₁.Adj u v → G₂.Adj u v))
    {c : V → Option α} (hc : IsPartialProperColoring G₂ c)
    (huniq : ∀ p ∈ P, ∃! v : V, v ∈ p ∧ (c v).isSome) : IsPartialProperColoring G₁ c := by
  intro u v hadj a hcu hcv
  by_cases hsame : ∃ p ∈ P, u ∈ p ∧ v ∈ p
  · obtain ⟨p, hp, hu, hv⟩ := hsame
    exact G₁.ne_of_adj hadj ((huniq p hp).unique ⟨hu, by simp [hcu]⟩ ⟨hv, by simp [hcv]⟩)
  · exact hc (hcross u v (fun p hp hup ↦ hsame ⟨p, hp, hup⟩) hadj) a hcu hcv

/-- Two graphs agreeing on all cross-part adjacencies of `P` have identical partition colorings. -/
theorem isPartitionColoring_congr_of_adj_iff
    (hcross : ∀ u v : V, (∀ p ∈ P, ¬ (u ∈ p ∧ v ∈ p)) → (G₁.Adj u v ↔ G₂.Adj u v))
    {c : V → Option α} : IsPartitionColoring G₁ P c ↔ IsPartitionColoring G₂ P c :=
  ⟨fun ⟨hc₁, hc₂⟩ ↦ ⟨isPartialProperColoring_of_adj_iff_of_unique
      (fun u v h ↦ (hcross u v h).mpr) hc₁ hc₂, hc₂⟩,
    fun ⟨hc₁, hc₂⟩ ↦ ⟨isPartialProperColoring_of_adj_iff_of_unique
      (fun u v h ↦ (hcross u v h).mp) hc₁ hc₂, hc₂⟩⟩

/-- Two graphs agreeing on all cross-part adjacencies of `P` have identical double-partition
colorings, since at most one vertex per `p ∈ P` is colored. -/
theorem isDoublePartitionColoring_congr_of_adj_iff
    (hcross : ∀ u v : V, (∀ p ∈ P, ¬ (u ∈ p ∧ v ∈ p)) → (G₁.Adj u v ↔ G₂.Adj u v))
    {c : V → Option α} :
    IsDoublePartitionColoring G₁ P Q c ↔ IsDoublePartitionColoring G₂ P Q c :=
  ⟨fun ⟨hc₁, hc₂, hc₃⟩ ↦ ⟨isPartialProperColoring_of_adj_iff_of_unique
      (fun u v h ↦ (hcross u v h).mpr) hc₁ hc₂, hc₂, hc₃⟩,
    fun ⟨hc₁, hc₂, hc₃⟩ ↦ ⟨isPartialProperColoring_of_adj_iff_of_unique
      (fun u v h ↦ (hcross u v h).mp) hc₁ hc₂, hc₂, hc₃⟩⟩

/-- Cross-part adjacency invariance for `IsDoublePartitionColorable`. -/
theorem isDoublePartitionColorable_congr_of_adj_iff
    (hcross : ∀ u v : V, (∀ p ∈ P, ¬ (u ∈ p ∧ v ∈ p)) → (G₁.Adj u v ↔ G₂.Adj u v)) {k : ℕ} :
    IsDoublePartitionColorable G₁ P Q k ↔ IsDoublePartitionColorable G₂ P Q k :=
  exists_congr fun _ ↦ isDoublePartitionColoring_congr_of_adj_iff hcross

/-- Cross-part adjacency invariance for `IsDPCPFeasible`. -/
theorem isDPCPFeasible_congr_of_adj_iff
    (hcross : ∀ u v : V, (∀ p ∈ P, ¬ (u ∈ p ∧ v ∈ p)) → (G₁.Adj u v ↔ G₂.Adj u v)) :
    IsDPCPFeasible G₁ P Q ↔ IsDPCPFeasible G₂ P Q :=
  exists_congr fun _ ↦ isDoublePartitionColorable_congr_of_adj_iff hcross

/-- Cross-part adjacency invariance for `doublePartitionChromaticNumber`. -/
theorem doublePartitionChromaticNumber_congr_of_adj_iff
    (hcross : ∀ u v : V, (∀ p ∈ P, ¬ (u ∈ p ∧ v ∈ p)) → (G₁.Adj u v ↔ G₂.Adj u v)) :
    doublePartitionChromaticNumber G₁ P Q = doublePartitionChromaticNumber G₂ P Q := by
  simp only [doublePartitionChromaticNumber, Set.mem_ofPred_eq,
    isDoublePartitionColorable_congr_of_adj_iff hcross]

@[simp, grind =]
theorem isPartitionColoring_cliquifyParts {c : V → Option α} :
    IsPartitionColoring (cliquifyParts G P) P c ↔ IsPartitionColoring G P c :=
  isPartitionColoring_congr_of_adj_iff fun _ _ h ↦ or_iff_left fun ⟨_, p, hp, hup⟩ ↦ h p hp hup

@[simp, grind =]
theorem isPartitionColoring_stabilizeParts {c : V → Option α} :
    IsPartitionColoring (stabilizeParts G P) P c ↔ IsPartitionColoring G P c :=
  isPartitionColoring_congr_of_adj_iff fun _ _ h ↦ and_iff_left h

@[simp, grind =]
theorem isPartitionColorable_cliquifyParts {k : ℕ} :
    IsPartitionColorable (cliquifyParts G P) P k ↔ IsPartitionColorable G P k :=
  exists_congr fun _ ↦ isPartitionColoring_cliquifyParts

@[simp, grind =]
theorem isPartitionColorable_stabilizeParts {k : ℕ} :
    IsPartitionColorable (stabilizeParts G P) P k ↔ IsPartitionColorable G P k :=
  exists_congr fun _ ↦ isPartitionColoring_stabilizeParts

@[simp, grind =]
theorem partitionChromaticNumber_cliquifyParts :
    partitionChromaticNumber (cliquifyParts G P) P = partitionChromaticNumber G P := by
  simp [partitionChromaticNumber]

@[simp, grind =]
theorem partitionChromaticNumber_stabilizeParts :
    partitionChromaticNumber (stabilizeParts G P) P = partitionChromaticNumber G P := by
  simp [partitionChromaticNumber]

@[simp, grind =]
theorem isDoublePartitionColoring_cliquifyParts {c : V → Option α} :
    IsDoublePartitionColoring (cliquifyParts G P) P Q c ↔ IsDoublePartitionColoring G P Q c :=
  isDoublePartitionColoring_congr_of_adj_iff fun _ _ h ↦
    or_iff_left fun ⟨_, p, hp, hup⟩ ↦ h p hp hup

@[simp, grind =]
theorem isDoublePartitionColoring_stabilizeParts {c : V → Option α} :
    IsDoublePartitionColoring (stabilizeParts G P) P Q c ↔ IsDoublePartitionColoring G P Q c :=
  isDoublePartitionColoring_congr_of_adj_iff fun _ _ h ↦ and_iff_left h

@[simp, grind =]
theorem isDoublePartitionColorable_cliquifyParts {k : ℕ} :
    IsDoublePartitionColorable (cliquifyParts G P) P Q k ↔ IsDoublePartitionColorable G P Q k :=
  exists_congr fun _ ↦ isDoublePartitionColoring_cliquifyParts

@[simp, grind =]
theorem isDoublePartitionColorable_stabilizeParts {k : ℕ} :
    IsDoublePartitionColorable (stabilizeParts G P) P Q k ↔ IsDoublePartitionColorable G P Q k :=
  exists_congr fun _ ↦ isDoublePartitionColoring_stabilizeParts

@[simp, grind =]
theorem isDPCPFeasible_cliquifyParts :
    IsDPCPFeasible (cliquifyParts G P) P Q ↔ IsDPCPFeasible G P Q :=
  exists_congr fun _ ↦ isDoublePartitionColorable_cliquifyParts

@[simp, grind =]
theorem isDPCPFeasible_stabilizeParts :
    IsDPCPFeasible (stabilizeParts G P) P Q ↔ IsDPCPFeasible G P Q :=
  exists_congr fun _ ↦ isDoublePartitionColorable_stabilizeParts

@[simp, grind =]
theorem doublePartitionChromaticNumber_cliquifyParts :
    doublePartitionChromaticNumber (cliquifyParts G P) P Q =
      doublePartitionChromaticNumber G P Q := by
  simp [doublePartitionChromaticNumber]

@[simp, grind =]
theorem doublePartitionChromaticNumber_stabilizeParts :
    doublePartitionChromaticNumber (stabilizeParts G P) P Q =
      doublePartitionChromaticNumber G P Q := by
  simp [doublePartitionChromaticNumber]

end IntraPartInvariance

end Papers.arxiv_2610_09154
