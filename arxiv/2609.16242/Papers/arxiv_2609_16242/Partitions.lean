module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Souvik Dhara, Manish Pandey, Leonard J.
   Schulman, "Cascade Surviving Cores via Local Limits", arXiv:2609.16242,
   https://arxiv.org/abs/2609.16242. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_16242.Cascades
public import Mathlib.Data.Finset.Card
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.List.Sort
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core and Component Partitions and Partition Estimates

Formalization of the finite-graph surviving core finset `\mathcal{CS}_{P, n}`, decreasing-size
connected components `\mathcal{C}_{P, n, (i)}`, core and component block partitions, and Lemma 3.1
(`lem:partition-estimate`) of Souvik Dhara, Manish Pandey, and Leonard J. Schulman,
*Cascade Surviving Cores via Local Limits* (`arXiv:2609.16242`), under standard Lean axioms.

## Main declarations

- `cascadeFinset`, `survivingCoreFinset`: finite-round survival and surviving core vertex finsets.
- `survivingComponent`: 1-indexed connected components of `survivingCoreGraph P G m` ordered by
  non-increasing cardinality (padded by `∅`).
- `BlockPartition`, `corePartition`, `componentPartition`, `discrepancyCount`, `crossBlockPairs`,
  `blockCardSum`, `blockSqSum`, `corePartition_sum_sq_blocks_eq`,
  `componentPartition_sum_sq_blocks_eq`, `crossBlockPairs_corePartition_eq`,
  `crossBlockPairs_componentPartition_eq`: indexed block partitions, counts, and decompositions.
- `partition_estimate`, `corePartition_estimate`, `componentPartition_estimate`: Lemma 3.1.

## Source correspondence

- `cascades.tex` (lines 287–295): `survivingCoreFinset`,
  `survivingComponent`.
- `cascades.tex` (lines 426–440): `BlockPartition`, `corePartition`,
  `componentPartition`, `discrepancyCount`, `crossBlockPairs`.
- `cascades.tex` (lines 442–504), Lemma `lem:partition-estimate`:
  `partition_estimate`, `corePartition_estimate`, `componentPartition_estimate`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_16242

open SimpleGraph

universe u w

/-! ### Finite-round survival and surviving core finsets -/

section CoreFinset

variable {M : Type u} {V : Type w} [Fintype V]

/-- Finite-round surviving vertex set `V_R(G, m; P)` as a `Finset V`. -/
noncomputable def cascadeFinset (P : VertexProperty.{u, w} M) (G : SimpleGraph V) (m : V → M)
    (R : ℕ) : Finset V := by classical exact (cascadeSet P G m R).toFinset

/-- Final surviving core vertex set `\mathcal{CS}_{P, n}` as a `Finset V`. -/
noncomputable def survivingCoreFinset (P : VertexProperty.{u, w} M) (G : SimpleGraph V)
    (m : V → M) : Finset V := by classical exact (survivingCoreSet P G m).toFinset

@[simp] theorem mem_cascadeFinset (P : VertexProperty.{u, w} M) (G : SimpleGraph V) (m : V → M)
    (R : ℕ) (v : V) : v ∈ cascadeFinset P G m R ↔ v ∈ cascadeSet P G m R := by
  classical unfold cascadeFinset; exact Set.mem_toFinset

@[simp] theorem mem_survivingCoreFinset (P : VertexProperty.{u, w} M) (G : SimpleGraph V)
    (m : V → M) (v : V) : v ∈ survivingCoreFinset P G m ↔ v ∈ survivingCoreSet P G m := by
  classical unfold survivingCoreFinset; exact Set.mem_toFinset

/-- The surviving core finset is contained in `cascadeFinset P G m R` for every round `R`. -/
theorem survivingCoreFinset_subset_cascadeFinset (P : VertexProperty.{u, w} M)
    (G : SimpleGraph V) (m : V → M) (R : ℕ) :
    survivingCoreFinset P G m ⊆ cascadeFinset P G m R := fun v hv ↦
  (mem_cascadeFinset P G m R v).mpr
    (survivingCoreSet_subset_cascadeSet P G m R ((mem_survivingCoreFinset P G m v).mp hv))

/-- The cardinality of the surviving core is at most `Fintype.card V`. -/
theorem card_survivingCoreFinset_le_card (P : VertexProperty.{u, w} M) (G : SimpleGraph V)
    (m : V → M) : (survivingCoreFinset P G m).card ≤ Fintype.card V := Finset.card_le_univ _

end CoreFinset

/-! ### Connected components of the surviving core ordered by decreasing size -/

section Components

variable {M : Type u} {V : Type w} [Fintype V]

section Helpers
variable (P : VertexProperty.{u, w} M) (G : SimpleGraph V) (m : V → M)

private noncomputable def coreCompFinset
    (C : (survivingCoreGraph P G m).ConnectedComponent) : Finset V := by
  classical exact C.supp.toFinset.map ⟨Subtype.val, Subtype.val_injective⟩

private lemma mem_coreCompFinset_iff {C : (survivingCoreGraph P G m).ConnectedComponent} {v : V} :
    v ∈ coreCompFinset P G m C ↔
      ∃ hv : v ∈ survivingCoreSet P G m, (⟨v, hv⟩ : survivingCoreSet P G m) ∈ C.supp := by
  classical unfold coreCompFinset
  simp only [Finset.mem_map, Set.mem_toFinset, Function.Embedding.coeFn_mk]
  exact ⟨fun ⟨⟨u, hu⟩, h, hvu⟩ ↦ hvu ▸ ⟨hu, h⟩, fun ⟨hv, h⟩ ↦ ⟨⟨v, hv⟩, h, rfl⟩⟩

private lemma coreCompFinset_subset_core (C : (survivingCoreGraph P G m).ConnectedComponent) :
    coreCompFinset P G m C ⊆ survivingCoreFinset P G m := fun _ hv ↦
  (mem_survivingCoreFinset P G m _).mpr ((mem_coreCompFinset_iff P G m).mp hv).1

private lemma coreCompFinset_disjoint {C₁ C₂ : (survivingCoreGraph P G m).ConnectedComponent}
    (hne : C₁ ≠ C₂) : Disjoint (coreCompFinset P G m C₁) (coreCompFinset P G m C₂) := by
  rw [Finset.disjoint_left]; intro v hv₁ hv₂
  obtain ⟨hv, h₁⟩ := (mem_coreCompFinset_iff P G m).mp hv₁
  obtain ⟨_, h₂⟩ := (mem_coreCompFinset_iff P G m).mp hv₂
  exact hne ((show (survivingCoreGraph P G m).connectedComponentMk ⟨v, hv⟩ = C₁ from h₁).symm.trans
    (show (survivingCoreGraph P G m).connectedComponentMk ⟨v, hv⟩ = C₂ from h₂))

private noncomputable def rawCoreComponentList : List (Finset V) := by
  classical
  let _ : Fintype (survivingCoreGraph P G m).ConnectedComponent := Fintype.ofFinite _
  exact (Finset.univ : Finset (survivingCoreGraph P G m).ConnectedComponent).toList.map
    (coreCompFinset P G m)

private noncomputable def sortedCoreComponentList : List (Finset V) :=
  (rawCoreComponentList P G m).mergeSort (fun S T ↦ decide (T.card ≤ S.card))

private lemma sortedCoreComponentList_perm :
    (sortedCoreComponentList P G m).Perm (rawCoreComponentList P G m) := List.mergeSort_perm _ _

private lemma sortedCoreComponentList_length_le :
    (sortedCoreComponentList P G m).length ≤ Fintype.card V := by
  classical
  let _ : Fintype (survivingCoreGraph P G m).ConnectedComponent := Fintype.ofFinite _
  rw [(sortedCoreComponentList_perm P G m).length_eq, rawCoreComponentList, List.length_map,
    Finset.length_toList, Finset.card_univ]
  exact le_trans (Fintype.card_le_of_surjective _ fun C ↦ C.exists_rep) (Fintype.card_subtype_le _)

private lemma sortedCoreComponentList_pairwise_card :
    (sortedCoreComponentList P G m).Pairwise (fun S T ↦ T.card ≤ S.card) := by
  simpa [sortedCoreComponentList] using
    List.pairwise_mergeSort' (r := fun S T : Finset V ↦ T.card ≤ S.card)
      (rawCoreComponentList P G m)

private lemma sortedCoreComponentList_pairwise_disjoint :
    (sortedCoreComponentList P G m).Pairwise Disjoint := by
  classical
  have hraw : (rawCoreComponentList P G m).Pairwise Disjoint := by
    unfold rawCoreComponentList; rw [List.pairwise_map]
    exact (Finset.nodup_toList _).pairwise_of_forall_ne fun _ _ _ _ hne ↦
      coreCompFinset_disjoint P G m hne
  exact ((sortedCoreComponentList_perm P G m).pairwise_iff fun h ↦ h.symm).mpr hraw

end Helpers

/-- The `i`-th largest connected component `\mathcal{C}_{P, n, (i)}` of the surviving core
graph `G[\mathcal{CS}_{P, n}]` (1-indexed for `i ≥ 1`, returning `∅` for `i = 0` or when fewer
than `i` components exist). -/
noncomputable def survivingComponent (P : VertexProperty.{u, w} M) (G : SimpleGraph V)
    (m : V → M) (i : ℕ) : Finset V :=
  match i with | 0 => ∅ | k + 1 => (sortedCoreComponentList P G m).getD k ∅

@[simp] theorem survivingComponent_zero (P : VertexProperty.{u, w} M) (G : SimpleGraph V)
    (m : V → M) : survivingComponent P G m 0 = ∅ := by unfold survivingComponent; rfl

private lemma survivingComponent_getElem {P : VertexProperty.{u, w} M} {G : SimpleGraph V}
    {m : V → M} {k : ℕ} (hk : k < (sortedCoreComponentList P G m).length) :
    survivingComponent P G m (k + 1) = (sortedCoreComponentList P G m)[k] := by
  unfold survivingComponent; simp [List.getD, List.getElem?_eq_getElem hk]

private lemma survivingComponent_of_length_le {P : VertexProperty.{u, w} M} {G : SimpleGraph V}
    {m : V → M} {k : ℕ} (hk : (sortedCoreComponentList P G m).length ≤ k) :
    survivingComponent P G m (k + 1) = ∅ := by
  unfold survivingComponent; simp [List.getD, List.getElem?_eq_none hk]

/-- Every component `\mathcal{C}_{P, n, (i)}` is a subset of the surviving core. -/
theorem survivingComponent_subset_survivingCoreFinset (P : VertexProperty.{u, w} M)
    (G : SimpleGraph V) (m : V → M) (i : ℕ) :
    survivingComponent P G m i ⊆ survivingCoreFinset P G m := by
  cases i with
  | zero => rw [survivingComponent_zero]; exact Finset.empty_subset _
  | succ k =>
      by_cases hk : k < (sortedCoreComponentList P G m).length
      · rw [survivingComponent_getElem hk]
        have hmem := ((sortedCoreComponentList_perm P G m).mem_iff).mp (List.getElem_mem hk)
        unfold rawCoreComponentList at hmem; obtain ⟨C, _, hC⟩ := List.mem_map.mp hmem
        exact hC ▸ coreCompFinset_subset_core P G m C
      · rw [survivingComponent_of_length_le (Nat.le_of_not_lt hk)]; exact Finset.empty_subset _

/-- Every component `\mathcal{C}_{P, n, (i)}` is contained in `cascadeFinset P G m R`. -/
theorem survivingComponent_subset_cascadeFinset (P : VertexProperty.{u, w} M)
    (G : SimpleGraph V) (m : V → M) (i R : ℕ) :
    survivingComponent P G m i ⊆ cascadeFinset P G m R :=
  Finset.Subset.trans (survivingComponent_subset_survivingCoreFinset P G m i)
    (survivingCoreFinset_subset_cascadeFinset P G m R)

/-- Components with index exceeding `Fintype.card V` are empty. -/
theorem survivingComponent_eq_empty_of_gt_card (P : VertexProperty.{u, w} M) (G : SimpleGraph V)
    (m : V → M) {i : ℕ} (hi : Fintype.card V < i) : survivingComponent P G m i = ∅ := by
  cases i with
  | zero => exact survivingComponent_zero P G m
  | succ k => exact survivingComponent_of_length_le (le_trans
      (sortedCoreComponentList_length_le P G m) (Nat.lt_succ_iff.mp hi))

/-- Distinctly indexed surviving components are pairwise disjoint. -/
theorem survivingComponent_pairwiseDisjoint (P : VertexProperty.{u, w} M) (G : SimpleGraph V)
    (m : V → M) : Set.PairwiseDisjoint (Set.Icc 1 (Fintype.card V)) (survivingComponent P G m) := by
  intro i hi j hj hij
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hi.1)
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hj.1)
  have hab : a ≠ b := fun h ↦ hij (congrArg Nat.succ h)
  change Disjoint (survivingComponent P G m (a + 1)) (survivingComponent P G m (b + 1))
  by_cases ha : a < (sortedCoreComponentList P G m).length
  · by_cases hb : b < (sortedCoreComponentList P G m).length
    · rw [survivingComponent_getElem ha, survivingComponent_getElem hb]
      have hpw := List.pairwise_iff_getElem.mp (sortedCoreComponentList_pairwise_disjoint P G m)
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact hpw a b ha hb hlt
      · exact (hpw b a hb ha hgt).symm
    · rw [survivingComponent_of_length_le (Nat.le_of_not_lt hb)]; exact disjoint_bot_right
  · rw [survivingComponent_of_length_le (Nat.le_of_not_lt ha)]; exact disjoint_bot_left

/-- The surviving core is the disjoint union of its components indexed by `1, …, |V|`. -/
theorem biUnion_survivingComponent_eq [DecidableEq V] (P : VertexProperty.{u, w} M)
    (G : SimpleGraph V) (m : V → M) :
    (Finset.Icc 1 (Fintype.card V)).biUnion (survivingComponent P G m) =
      survivingCoreFinset P G m := by
  classical
  let _ : Fintype (survivingCoreGraph P G m).ConnectedComponent := Fintype.ofFinite _
  refine Finset.Subset.antisymm (fun v hv ↦ ?_) (fun v hv ↦ ?_)
  · obtain ⟨i, _, hvi⟩ := Finset.mem_biUnion.mp hv
    exact survivingComponent_subset_survivingCoreFinset P G m i hvi
  · have hv' : v ∈ survivingCoreSet P G m := (mem_survivingCoreFinset P G m v).mp hv
    let C := (survivingCoreGraph P G m).connectedComponentMk ⟨v, hv'⟩
    have hmem_raw : coreCompFinset P G m C ∈ rawCoreComponentList P G m := by
      unfold rawCoreComponentList
      exact List.mem_map.mpr ⟨C, Finset.mem_toList.mpr (Finset.mem_univ C), rfl⟩
    obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp
      (((sortedCoreComponentList_perm P G m).mem_iff).mpr hmem_raw)
    rw [Finset.mem_biUnion]
    refine ⟨k + 1, Finset.mem_Icc.mpr ⟨Nat.le_add_left 1 k,
      le_trans (Nat.succ_le_of_lt hk) (sortedCoreComponentList_length_le P G m)⟩, ?_⟩
    rw [survivingComponent_getElem hk, hget]; exact (mem_coreCompFinset_iff P G m).mpr ⟨hv', rfl⟩

/-- When the induced surviving core graph is connected, its first component equals the entire
surviving core. -/
theorem survivingComponent_one_eq_survivingCoreFinset_of_connected
    (P : VertexProperty.{u, w} M) (G : SimpleGraph V) (m : V → M)
    (hconn : (survivingCoreGraph P G m).Connected) :
    survivingComponent P G m 1 = survivingCoreFinset P G m := by
  classical
  let _ : Fintype (survivingCoreGraph P G m).ConnectedComponent := Fintype.ofFinite _
  have hsub : Subsingleton (survivingCoreGraph P G m).ConnectedComponent :=
    ⟨fun C₁ C₂ ↦ C₁.ind fun u ↦ C₂.ind fun v ↦ ConnectedComponent.eq.mpr (hconn u v)⟩
  have hlen : (sortedCoreComponentList P G m).length ≤ 1 := by
    rw [(sortedCoreComponentList_perm P G m).length_eq, rawCoreComponentList, List.length_map,
      Finset.length_toList, Finset.card_univ]
    exact Fintype.card_le_one_iff_subsingleton.mpr hsub
  refine Finset.Subset.antisymm (survivingComponent_subset_survivingCoreFinset P G m 1) ?_
  rw [← biUnion_survivingComponent_eq P G m]
  intro v hv
  obtain ⟨i, hi, hvi⟩ := Finset.mem_biUnion.mp hv
  rw [Finset.mem_Icc] at hi
  rcases eq_or_lt_of_le hi.1 with rfl | hgt
  · exact hvi
  · cases i with
    | zero => exact absurd hi.1 (by decide)
    | succ k =>
        have hk : 1 ≤ k := Nat.succ_lt_succ_iff.mp hgt
        rw [survivingComponent_of_length_le (le_trans hlen hk)] at hvi
        exact absurd hvi (Finset.notMem_empty _)

/-- Component cardinalities are non-increasing in the 1-based rank `i ≥ 1`. -/
theorem card_survivingComponent_antitone (P : VertexProperty.{u, w} M) (G : SimpleGraph V)
    (m : V → M) {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) :
    (survivingComponent P G m j).card ≤ (survivingComponent P G m i).card := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hi)
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp (le_trans hi hij))
  have hab : a ≤ b := Nat.succ_le_succ_iff.mp hij
  change (survivingComponent P G m (b + 1)).card ≤ (survivingComponent P G m (a + 1)).card
  by_cases hb : b < (sortedCoreComponentList P G m).length
  · have ha : a < (sortedCoreComponentList P G m).length := lt_of_le_of_lt hab hb
    rw [survivingComponent_getElem ha, survivingComponent_getElem hb]
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp (sortedCoreComponentList_pairwise_card P G m) a b ha hb hlt
  · rw [survivingComponent_of_length_le (Nat.le_of_not_lt hb), Finset.card_empty]
    exact Nat.zero_le _

/-- Every component of rank `i ≥ 2` has size at most
`|\mathcal{CS}_{P, n}| - |\mathcal{C}_{P, n, (1)}|`. -/
theorem card_survivingComponent_le_sub (P : VertexProperty.{u, w} M) (G : SimpleGraph V)
    (m : V → M) {i : ℕ} (hi : 2 ≤ i) :
    (survivingComponent P G m i).card ≤
      (survivingCoreFinset P G m).card - (survivingComponent P G m 1).card := by
  classical
  by_cases hicard : Fintype.card V < i
  · rw [survivingComponent_eq_empty_of_gt_card P G m hicard, Finset.card_empty]; exact Nat.zero_le _
  · have hleV : i ≤ Fintype.card V := Nat.le_of_not_lt hicard
    have hdisj := survivingComponent_pairwiseDisjoint P G m
      (Set.mem_Icc.mpr ⟨le_rfl, le_trans (by decide : 1 ≤ 2) (le_trans hi hleV)⟩)
      (Set.mem_Icc.mpr ⟨le_trans (by decide : 1 ≤ 2) hi, hleV⟩) (by omega)
    have hcard := Finset.card_le_card (Finset.union_subset
      (survivingComponent_subset_survivingCoreFinset P G m 1)
      (survivingComponent_subset_survivingCoreFinset P G m i))
    rw [Finset.card_union_of_disjoint hdisj] at hcard; omega

/-- The largest surviving component is empty if and only if the surviving core is empty. -/
theorem survivingComponent_one_eq_empty_iff (P : VertexProperty.{u, w} M) (G : SimpleGraph V)
    (m : V → M) : survivingComponent P G m 1 = ∅ ↔ survivingCoreFinset P G m = ∅ := by
  classical
  refine ⟨fun h1 ↦ ?_, fun hc ↦ Finset.subset_empty.mp
    (hc ▸ survivingComponent_subset_survivingCoreFinset P G m 1)⟩
  ext x; simp only [Finset.notMem_empty, iff_false]
  rw [← biUnion_survivingComponent_eq P G m, Finset.mem_biUnion]; rintro ⟨i, hi, hxi⟩
  have hcard := card_survivingComponent_antitone P G m le_rfl (Finset.mem_Icc.mp hi).1
  rw [h1, Finset.card_empty, Nat.le_zero, Finset.card_eq_zero] at hcard; simp [hcard] at hxi

/-- When the surviving core is nonempty, every singleton `{v}` outside the core has size at most
`|\mathcal{C}_{P, n, (1)}|`. -/
theorem card_survivingComponent_le_of_not_mem (P : VertexProperty.{u, w} M) (G : SimpleGraph V)
    (m : V → M) {i : ℕ} (hi : 2 ≤ i) {v : V} (hv : v ∉ survivingCoreFinset P G m) :
    ({v} : Finset V).card ≤ (survivingComponent P G m 1).card ∨
      survivingCoreFinset P G m = ∅ := by
  by_cases hcore : survivingCoreFinset P G m = ∅
  · exact Or.inr hcore
  · refine Or.inl ?_
    obtain ⟨u, hu⟩ := Finset.nonempty_iff_ne_empty.mpr
      (mt (survivingComponent_one_eq_empty_iff P G m).mp hcore)
    have hle_i := card_survivingComponent_antitone P G m le_rfl (le_trans (by decide : 1 ≤ 2) hi)
    have huv : u ≠ v := fun h ↦ hv (h ▸ survivingComponent_subset_survivingCoreFinset P G m 1 hu)
    simpa only [Finset.card_singleton] using Finset.one_le_card.mpr ⟨u, hu⟩

end Components

/-! ### Indexed block partitions, discrepancy count, and cross-block pair count -/

section Partitions

/-- An indexed block partition `\mathcal{B} = (B_i)_{i \ge 1}` of a finite vertex set `V` with
respect to a distinguished core subset `core : Finset V`. -/
@[ext]
structure BlockPartition (V : Type w) [Fintype V] where
  /-- The core vertex subset preserved inside `A_R`. -/
  core : Finset V
  /-- Upper index bound for nonempty blocks (`1 ≤ i ≤ bound`). -/
  bound : ℕ
  /-- The 1-indexed block sequence `(B_i)_{i ≥ 1}` (`B_0 = ∅` and `B_i = ∅` for `i > bound`). -/
  blocks : ℕ → Finset V
  /-- The 0-th block is empty by convention. -/
  blocks_zero : blocks 0 = ∅
  /-- All blocks beyond `bound` are empty. -/
  blocks_gt : ∀ i, bound < i → blocks i = ∅
  /-- Blocks indexed by `1, …, bound` are pairwise disjoint. -/
  pairwiseDisjoint : Set.PairwiseDisjoint (Set.Icc 1 bound : Set ℕ) blocks
  /-- Every vertex belongs to at least one block indexed in `1, …, bound`. -/
  covers_univ : ∀ v : V, ∃ i ∈ Finset.Icc 1 bound, v ∈ blocks i
  /-- Each block in `1, …, bound` lies inside `core`, is empty, or is a singleton off `core`. -/
  block_property :
    ∀ i ∈ Finset.Icc 1 bound, blocks i ⊆ core ∨ blocks i = ∅ ∨ ∃ v ∉ core, blocks i = {v}
  /-- When `core` is nonempty, every block `B_i` with `2 ≤ i ≤ bound` has size at most `|B_1|`. -/
  tail_card_le_first :
    core.Nonempty → ∀ i ∈ Finset.Icc 2 bound, (blocks i).card ≤ (blocks 1).card

theorem BlockPartition.biUnion_eq_univ {V : Type w} [Fintype V] [DecidableEq V]
    (B : BlockPartition V) : (Finset.Icc 1 B.bound).biUnion B.blocks = Finset.univ := by
  refine Finset.Subset.antisymm (Finset.subset_univ _) fun v _ ↦ ?_
  rw [Finset.mem_biUnion]; exact B.covers_univ v

variable {M : Type u} {V : Type w} [Fintype V]

section Singletons
variable (P : VertexProperty.{u, w} M) (G : SimpleGraph V) (m : V → M)

private noncomputable def outsideCoreList : List V := by
  classical exact (Finset.univ \ survivingCoreFinset P G m).toList

private lemma mem_outsideCoreList_iff {v : V} :
    v ∈ outsideCoreList P G m ↔ v ∉ survivingCoreFinset P G m := by
  classical unfold outsideCoreList; simp

private lemma length_outsideCoreList_le : (outsideCoreList P G m).length ≤ Fintype.card V := by
  classical unfold outsideCoreList; rw [Finset.length_toList]; exact Finset.card_le_univ _

private noncomputable def singletonAt (k : ℕ) : Finset V :=
  match (outsideCoreList P G m)[k]? with | some v => {v} | none => ∅

private lemma singletonAt_disjoint_core (k : ℕ) :
    Disjoint (singletonAt P G m k) (survivingCoreFinset P G m) := by
  unfold singletonAt; cases hget : (outsideCoreList P G m)[k]? with
  | none => exact disjoint_bot_left
  | some v =>
      rw [Finset.disjoint_singleton_left]
      exact (mem_outsideCoreList_iff P G m).mp (List.mem_of_getElem? hget)

private lemma singletonAt_pairwiseDisjoint {a b : ℕ} (hab : a ≠ b) :
    Disjoint (singletonAt P G m a) (singletonAt P G m b) := by
  classical unfold singletonAt; cases ha : (outsideCoreList P G m)[a]? with
  | none => exact disjoint_bot_left
  | some va => cases hb : (outsideCoreList P G m)[b]? with
      | none => exact disjoint_bot_right
      | some vb =>
          rw [Finset.disjoint_singleton]; rintro rfl
          obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.mp ha
          obtain ⟨_, hvb⟩ := List.getElem?_eq_some_iff.mp hb
          exact hab (((Finset.nodup_toList _).getElem_inj_iff).mp hvb.symm)

private lemma singletonAt_prop (k : ℕ) :
    singletonAt P G m k = ∅ ∨ ∃ v ∉ survivingCoreFinset P G m, singletonAt P G m k = {v} := by
  unfold singletonAt; cases hget : (outsideCoreList P G m)[k]? with
  | none => exact Or.inl rfl
  | some v => exact Or.inr ⟨v, (mem_outsideCoreList_iff P G m).mp (List.mem_of_getElem? hget), rfl⟩

end Singletons

/-- The core partition `\mathcal{B}_{\mathrm{core}}`: `B_1 = \mathcal{CS}_{P, n}` and the
remaining blocks enumerate `V \setminus \mathcal{CS}_{P, n}` as singletons. -/
noncomputable def corePartition (P : VertexProperty.{u, w} M) (G : SimpleGraph V)
    (m : V → M) : BlockPartition V where
  core := survivingCoreFinset P G m
  bound := 1 + Fintype.card V
  blocks i := match i with | 0 => ∅ | 1 => survivingCoreFinset P G m | k + 2 => singletonAt P G m k
  blocks_zero := rfl
  blocks_gt i hi := by
    rcases i with _ | _ | k
    · rfl
    · omega
    · have := length_outsideCoreList_le P G m; simp only [singletonAt]
      rw [List.getElem?_eq_none (by omega)]
  pairwiseDisjoint i hi j hj hij := by
    rw [Set.mem_Icc] at hi hj
    rcases i with _ | _ | a <;> rcases j with _ | _ | b <;> try omega
    · exact (singletonAt_disjoint_core P G m b).symm
    · exact singletonAt_disjoint_core P G m a
    · exact singletonAt_pairwiseDisjoint P G m (by omega)
  covers_univ v := by
    by_cases hv : v ∈ survivingCoreFinset P G m
    · exact ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_add_right 1 _⟩, hv⟩
    · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp ((mem_outsideCoreList_iff P G m).mpr hv)
      have := length_outsideCoreList_le P G m
      refine ⟨k + 2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      simp [singletonAt, List.getElem?_eq_getElem hk]
  block_property i hi := by
    rcases i with _ | _ | k
    · simp at hi
    · exact Or.inl Finset.Subset.rfl
    · exact Or.inr (singletonAt_prop P G m k)
  tail_card_le_first hcore i hi := by
    rcases i with _ | _ | k
    · simp at hi
    · simp at hi
    · rcases singletonAt_prop P G m k with h | ⟨v, _, h⟩ <;> simp [h, Finset.one_le_card.mpr hcore]

@[simp] theorem corePartition_core (P : VertexProperty.{u, w} M) (G : SimpleGraph V) (m : V → M) :
    (corePartition P G m).core = survivingCoreFinset P G m := by
  unfold corePartition; rfl

@[simp] theorem corePartition_blocks_one (P : VertexProperty.{u, w} M) (G : SimpleGraph V)
    (m : V → M) : (corePartition P G m).blocks 1 = survivingCoreFinset P G m := by
  unfold corePartition; rfl

/-- The component partition `\mathcal{B}_{\mathrm{comp}}`: the first `|V|` blocks are
`\mathcal{C}_{P, n, (1)}, \ldots, \mathcal{C}_{P, n, (|V|)}` and the remaining blocks enumerate
`V \setminus \mathcal{CS}_{P, n}` as singletons. -/
noncomputable def componentPartition (P : VertexProperty.{u, w} M) (G : SimpleGraph V)
    (m : V → M) : BlockPartition V where
  core := survivingCoreFinset P G m
  bound := Fintype.card V + Fintype.card V
  blocks i := if i = 0 then ∅ else if i ≤ Fintype.card V then survivingComponent P G m i
    else singletonAt P G m (i - (Fintype.card V + 1))
  blocks_zero := rfl
  blocks_gt i hi := by
    have hi0 : i ≠ 0 := by omega
    have hnotle : ¬ i ≤ Fintype.card V := by omega
    have := length_outsideCoreList_le P G m; simp only [hi0, hnotle, ↓reduceIte, singletonAt]
    rw [List.getElem?_eq_none (by omega)]
  pairwiseDisjoint i hi j hj hij := by
    rw [Set.mem_Icc] at hi hj
    have hi0 : i ≠ 0 := by omega
    have hj0 : j ≠ 0 := by omega
    change Disjoint (if i = 0 then ∅ else if i ≤ Fintype.card V then survivingComponent P G m i
      else singletonAt P G m (i - (Fintype.card V + 1)))
      (if j = 0 then ∅ else if j ≤ Fintype.card V then survivingComponent P G m j
      else singletonAt P G m (j - (Fintype.card V + 1)))
    by_cases hiV : i ≤ Fintype.card V <;> by_cases hjV : j ≤ Fintype.card V <;>
      simp only [hi0, hj0, hiV, hjV, ↓reduceIte]
    · exact survivingComponent_pairwiseDisjoint P G m
        (Set.mem_Icc.mpr ⟨hi.1, hiV⟩) (Set.mem_Icc.mpr ⟨hj.1, hjV⟩) hij
    · exact (singletonAt_disjoint_core P G m _).symm.mono_left
        (survivingComponent_subset_survivingCoreFinset P G m i)
    · exact (singletonAt_disjoint_core P G m _).mono_right
        (survivingComponent_subset_survivingCoreFinset P G m j)
    · exact singletonAt_pairwiseDisjoint P G m (by omega)
  covers_univ v := by
    classical
    by_cases hv : v ∈ survivingCoreFinset P G m
    · rw [← biUnion_survivingComponent_eq P G m, Finset.mem_biUnion] at hv
      obtain ⟨i, hi, hvi⟩ := hv; rw [Finset.mem_Icc] at hi; have hi0 : i ≠ 0 := by omega
      refine ⟨i, Finset.mem_Icc.mpr ⟨hi.1, le_trans hi.2 (Nat.le_add_right _ _)⟩, ?_⟩
      simp [hi0, hi.2, hvi]
    · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp ((mem_outsideCoreList_iff P G m).mpr hv)
      have := length_outsideCoreList_le P G m; let i := Fintype.card V + 1 + k
      have hi0 : i ≠ 0 := by omega
      have hnotle : ¬ i ≤ Fintype.card V := by omega
      have hsub : i - (Fintype.card V + 1) = k := by omega
      refine ⟨i, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      simp [hi0, hnotle, hsub, singletonAt, List.getElem?_eq_getElem hk]
  block_property i hi := by
    rw [Finset.mem_Icc] at hi; have hi0 : i ≠ 0 := by omega
    by_cases hiV : i ≤ Fintype.card V <;> simp only [hi0, hiV, ↓reduceIte]
    · exact Or.inl (survivingComponent_subset_survivingCoreFinset P G m i)
    · exact Or.inr (singletonAt_prop P G m _)
  tail_card_le_first hcore i hi := by
    rw [Finset.mem_Icc] at hi
    have hi0 : i ≠ 0 := by omega
    have h1V : 1 ≤ Fintype.card V := by omega
    have hpos1 : 1 ≤ (survivingComponent P G m 1).card := Finset.one_le_card.mpr
      (Finset.nonempty_iff_ne_empty.mpr (mt (survivingComponent_one_eq_empty_iff P G m).mp
        (Finset.nonempty_iff_ne_empty.mp hcore)))
    simp only [Nat.one_ne_zero, h1V, hi0, ↓reduceIte]
    by_cases hiV : i ≤ Fintype.card V <;> simp only [hiV, ↓reduceIte]
    · exact card_survivingComponent_antitone P G m le_rfl (le_trans (by decide : 1 ≤ 2) hi.1)
    · rcases singletonAt_prop P G m (i - (Fintype.card V + 1)) with h | ⟨v, _, h⟩ <;>
        simp [h, hpos1]

@[simp] theorem componentPartition_core (P : VertexProperty.{u, w} M) (G : SimpleGraph V)
    (m : V → M) : (componentPartition P G m).core = survivingCoreFinset P G m := by
  unfold componentPartition; rfl

@[simp] theorem componentPartition_blocks_one (P : VertexProperty.{u, w} M) (G : SimpleGraph V)
    (m : V → M) : (componentPartition P G m).blocks 1 = survivingComponent P G m 1 := by
  by_cases hV : 1 ≤ Fintype.card V
  · have h10 : (1 : ℕ) ≠ 0 := by decide
    unfold componentPartition; simp [h10, hV]
  · have hbound : (componentPartition P G m).bound < 1 := by
      unfold componentPartition; dsimp only; omega
    rw [(componentPartition P G m).blocks_gt 1 hbound,
      survivingComponent_eq_empty_of_gt_card P G m (Nat.lt_of_not_le hV)]

/-- Number `D_{\mathcal{B}}(R) = |A \setminus B_1|` of vertices in `A` outside the first block. -/
noncomputable def discrepancyCount (B : BlockPartition V) (A : Finset V) : ℕ := by
  classical exact (A \ B.blocks 1).card

/-- Number `M_{\mathcal{B}}(R)` of ordered pairs `(u, v) ∈ A × A` lying in distinct blocks of
`\mathcal{B}`. -/
noncomputable def crossBlockPairs (B : BlockPartition V) (A : Finset V) : ℕ := by
  classical
  exact ((A ×ˢ A).filter fun uv ↦
    ∃ i ∈ Finset.Icc 1 B.bound, ∃ j ∈ Finset.Icc 1 B.bound,
      i ≠ j ∧ uv.1 ∈ B.blocks i ∧ uv.2 ∈ B.blocks j).card

theorem discrepancyCount_le_card (B : BlockPartition V) (A : Finset V) :
    discrepancyCount B A ≤ Fintype.card V := by
  classical
  have hle : (A \ B.blocks 1).card ≤ Fintype.card V :=
    le_trans (Finset.card_le_card Finset.sdiff_subset) (Finset.card_le_univ _)
  exact hle

@[simp] theorem discrepancyCount_corePartition (P : VertexProperty.{u, w} M) (G : SimpleGraph V)
    (m : V → M) (R : ℕ) [DecidableEq V] :
    discrepancyCount (corePartition P G m) (cascadeFinset P G m R) =
      (cascadeFinset P G m R \ survivingCoreFinset P G m).card := by
  have hsub := survivingCoreFinset_subset_cascadeFinset P G m R
  rw [Finset.card_sdiff_of_subset hsub]
  classical
  unfold discrepancyCount
  rw [corePartition_blocks_one]
  convert Finset.card_sdiff_of_subset hsub

@[simp] theorem discrepancyCount_componentPartition (P : VertexProperty.{u, w} M)
    (G : SimpleGraph V) (m : V → M) (R : ℕ) [DecidableEq V] :
    discrepancyCount (componentPartition P G m) (cascadeFinset P G m R) =
      (cascadeFinset P G m R \ survivingComponent P G m 1).card := by
  have hsub := survivingComponent_subset_cascadeFinset P G m 1 R
  rw [Finset.card_sdiff_of_subset hsub]
  classical
  unfold discrepancyCount
  rw [componentPartition_blocks_one]
  convert Finset.card_sdiff_of_subset hsub

/-- Sum of block sizes `|B_i|` over blocks contained in `A`. -/
noncomputable def blockCardSum (B : BlockPartition V) (A : Finset V) : ℕ := by
  classical exact ∑ i ∈ Finset.Icc 1 B.bound, if B.blocks i ⊆ A then (B.blocks i).card else 0

/-- Sum of squared block sizes `|B_i|^2` over blocks contained in `A`. -/
noncomputable def blockSqSum (B : BlockPartition V) (A : Finset V) : ℕ := by
  classical exact ∑ i ∈ Finset.Icc 1 B.bound, if B.blocks i ⊆ A then (B.blocks i).card ^ 2 else 0

theorem blockCardSum_eq [DecidableEq V] (B : BlockPartition V) (A : Finset V) :
    blockCardSum B A =
      ∑ i ∈ Finset.Icc 1 B.bound, if B.blocks i ⊆ A then (B.blocks i).card else 0 := by
  classical
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : B.blocks i ⊆ A <;> simp [h]

theorem blockSqSum_eq [DecidableEq V] (B : BlockPartition V) (A : Finset V) :
    blockSqSum B A =
      ∑ i ∈ Finset.Icc 1 B.bound, if B.blocks i ⊆ A then (B.blocks i).card ^ 2 else 0 := by
  classical
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : B.blocks i ⊆ A <;> simp [h]

private lemma card_inter_block_eq_ite [DecidableEq V] {B : BlockPartition V} {A : Finset V}
    (hcore : B.core ⊆ A) {i : ℕ} (hi : i ∈ Finset.Icc 1 B.bound) :
    (A ∩ B.blocks i).card = if B.blocks i ⊆ A then (B.blocks i).card else 0 := by
  rcases B.block_property i hi with hsub | hemp | ⟨v, _, hv⟩
  · simp [Finset.Subset.trans hsub hcore]
  · simp [hemp]
  · rw [hv]; by_cases hvA : v ∈ A
    · simp [Finset.singleton_subset_iff.mpr hvA]
    · have hnot : ¬ ({v} : Finset V) ⊆ A := by rwa [Finset.singleton_subset_iff]
      simp [hnot, hvA]

/-- Linear block decomposition of `|A|` when `B.core ⊆ A`. -/
theorem card_eq_sum_blocks (B : BlockPartition V) {A : Finset V} (hcore : B.core ⊆ A) :
    A.card = blockCardSum B A := by
  classical
  rw [blockCardSum_eq]
  have hA : A = (Finset.Icc 1 B.bound).biUnion (fun i ↦ A ∩ B.blocks i) := by
    rw [← Finset.inter_biUnion, B.biUnion_eq_univ, Finset.inter_univ]
  have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 B.bound : Set ℕ) (fun i ↦ A ∩ B.blocks i) :=
    fun i hi j hj hij ↦ (B.pairwiseDisjoint (Set.mem_Icc.mpr (Finset.mem_Icc.mp hi))
      (Set.mem_Icc.mpr (Finset.mem_Icc.mp hj)) hij).mono
      Finset.inter_subset_right Finset.inter_subset_right
  rw [congrArg Finset.card hA, Finset.card_biUnion hdisj]
  exact Finset.sum_congr rfl fun i hi ↦ card_inter_block_eq_ite hcore hi

/-- Quadratic block decomposition of `|A|^2` into diagonal block squares and ordered cross-block
pairs `M_{\mathcal{B}}(R)`. -/
theorem sq_card_eq_sum_sq_blocks_add_crossBlockPairs (B : BlockPartition V) {A : Finset V}
    (hcore : B.core ⊆ A) :
    A.card ^ 2 = blockSqSum B A + crossBlockPairs B A := by
  classical
  rw [blockSqSum_eq]
  let idx := Finset.Icc 1 B.bound; let idx2 := idx ×ˢ idx
  let cell : ℕ × ℕ → Finset (V × V) := fun ij ↦ (A ∩ B.blocks ij.1) ×ˢ (A ∩ B.blocks ij.2)
  have huniv_prod : idx2.biUnion cell = A ×ˢ A := by
    ext ⟨u, v⟩
    simp only [idx2, cell, Finset.mem_biUnion, Finset.mem_product, Finset.mem_inter, Prod.exists]
    refine ⟨fun ⟨_, _, _, ⟨huA, _⟩, ⟨hvA, _⟩⟩ ↦ ⟨huA, hvA⟩, fun ⟨huA, hvA⟩ ↦ ?_⟩
    obtain ⟨i, hi, hui⟩ := Finset.mem_biUnion.mp (B.biUnion_eq_univ.symm ▸ Finset.mem_univ u)
    obtain ⟨j, hj, hvj⟩ := Finset.mem_biUnion.mp (B.biUnion_eq_univ.symm ▸ Finset.mem_univ v)
    exact ⟨i, j, ⟨hi, hj⟩, ⟨huA, hui⟩, ⟨hvA, hvj⟩⟩
  have hdisj_prod : Set.PairwiseDisjoint (idx2 : Set (ℕ × ℕ)) cell := by
    rintro ⟨i₁, j₁⟩ h₁ ⟨i₂, j₂⟩ h₂ hne
    rw [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_coe] at h₁ h₂
    change Disjoint (cell (i₁, j₁)) (cell (i₂, j₂)); rw [Finset.disjoint_left]
    rintro ⟨u, v⟩ hp₁ hp₂; simp only [cell, Finset.mem_product, Finset.mem_inter] at hp₁ hp₂
    apply hne; ext
    · by_contra hi_ne; exact Finset.disjoint_left.mp (B.pairwiseDisjoint
        (Set.mem_Icc.mpr (Finset.mem_Icc.mp h₁.1)) (Set.mem_Icc.mpr (Finset.mem_Icc.mp h₂.1))
        hi_ne) hp₁.1.2 hp₂.1.2
    · by_contra hj_ne; exact Finset.disjoint_left.mp (B.pairwiseDisjoint
        (Set.mem_Icc.mpr (Finset.mem_Icc.mp h₁.2)) (Set.mem_Icc.mpr (Finset.mem_Icc.mp h₂.2))
        hj_ne) hp₁.2.2 hp₂.2.2
  have hdiag : ∑ ij ∈ idx2.filter (fun ij ↦ ij.1 = ij.2), (cell ij).card =
      ∑ i ∈ idx, if B.blocks i ⊆ A then (B.blocks i).card ^ 2 else 0 := by
    refine Finset.sum_bij (fun ij _ ↦ ij.1)
      (fun _ h ↦ (Finset.mem_product.mp (Finset.mem_filter.mp h).1).1)
      (fun ⟨i₁, j₁⟩ h₁ ⟨i₂, j₂⟩ h₂ hEq ↦ by
        have he₁ := (Finset.mem_filter.mp h₁).2; have he₂ := (Finset.mem_filter.mp h₂).2
        ext <;> simp_all)
      (fun i hi ↦ ⟨(i, i), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi, hi⟩, rfl⟩, rfl⟩)
      fun ⟨i, j⟩ hij ↦ ?_
    have hi : i ∈ idx := (Finset.mem_product.mp (Finset.mem_filter.mp hij).1).1
    have heq : i = j := (Finset.mem_filter.mp hij).2; subst heq; dsimp only [cell]
    rw [Finset.card_product, card_inter_block_eq_ite hcore hi, ← sq]; split_ifs <;> simp
  have hoff : ∑ ij ∈ idx2.filter (fun ij : ℕ × ℕ ↦ ¬ ij.1 = ij.2), (cell ij).card =
      crossBlockPairs B A := by
    unfold crossBlockPairs
    rw [← Finset.card_biUnion fun x hx y hy hxy ↦
      hdisj_prod (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1 hxy]
    congr 1; ext ⟨u, v⟩; simp only [idx2, idx, cell, Finset.mem_biUnion, Finset.mem_filter,
      Finset.mem_product, Finset.mem_inter, Prod.exists]
    exact ⟨fun ⟨i, j, ⟨⟨hi, hj⟩, hij⟩, ⟨huA, hui⟩, ⟨hvA, hvj⟩⟩ ↦
        ⟨⟨huA, hvA⟩, i, hi, j, hj, hij, hui, hvj⟩,
      fun ⟨⟨huA, hvA⟩, i, hi, j, hj, hij, hui, hvj⟩ ↦
        ⟨i, j, ⟨⟨hi, hj⟩, hij⟩, ⟨huA, hui⟩, ⟨hvA, hvj⟩⟩⟩
  rw [sq, ← Finset.card_product, ← huniv_prod, Finset.card_biUnion hdisj_prod,
    ← Finset.sum_filter_add_sum_filter_not idx2 (fun ij : ℕ × ℕ ↦ ij.1 = ij.2), hdiag, hoff]

theorem crossBlockPairs_le_sq (B : BlockPartition V) {A : Finset V} (hcore : B.core ⊆ A) :
    crossBlockPairs B A ≤ A.card ^ 2 := by
  have hsq := sq_card_eq_sum_sq_blocks_add_crossBlockPairs B hcore; omega

theorem discrepancyCount_corePartition_eq_sub (P : VertexProperty.{u, w} M) (G : SimpleGraph V)
    (m : V → M) (R : ℕ) :
    discrepancyCount (corePartition P G m) (cascadeFinset P G m R) =
      (cascadeFinset P G m R).card - (survivingCoreFinset P G m).card := by
  classical
  rw [discrepancyCount_corePartition,
    Finset.card_sdiff_of_subset (survivingCoreFinset_subset_cascadeFinset P G m R)]

theorem discrepancyCount_componentPartition_eq_sub (P : VertexProperty.{u, w} M)
    (G : SimpleGraph V) (m : V → M) (R : ℕ) :
    discrepancyCount (componentPartition P G m) (cascadeFinset P G m R) =
      (cascadeFinset P G m R).card - (survivingComponent P G m 1).card := by
  classical
  rw [discrepancyCount_componentPartition,
    Finset.card_sdiff_of_subset (survivingComponent_subset_cascadeFinset P G m 1 R)]

/-- Closed-form sum of squared block sizes inside `A_R` for the core partition. -/
theorem corePartition_sum_sq_blocks_eq (P : VertexProperty.{u, w} M) (G : SimpleGraph V)
    (m : V → M) (R : ℕ) :
    blockSqSum (corePartition P G m) (cascadeFinset P G m R) =
      (survivingCoreFinset P G m).card ^ 2 +
        ((cascadeFinset P G m R).card - (survivingCoreFinset P G m).card) := by
  classical
  let B := corePartition P G m; let A := cascadeFinset P G m R
  have hsub : B.core ⊆ A := survivingCoreFinset_subset_cascadeFinset P G m R
  have hbound : B.bound = 1 + Fintype.card V := rfl
  have hdecomp : Finset.Icc 1 B.bound = insert 1 (Finset.Icc 2 B.bound) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have htail_sq : ∑ i ∈ Finset.Icc 2 B.bound,
      (if B.blocks i ⊆ A then (B.blocks i).card ^ 2 else 0) =
      ∑ i ∈ Finset.Icc 2 B.bound, (if B.blocks i ⊆ A then (B.blocks i).card else 0) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_; rw [Finset.mem_Icc] at hi
    rcases i with _ | _ | k
    · omega
    · omega
    · have hbi : B.blocks (k + 2) = singletonAt P G m k := rfl
      rw [hbi]
      rcases singletonAt_prop P G m k with h2 | ⟨v, _, hv⟩
      · simp [h2]
      · simp [hv]
  have hsub1 : (corePartition P G m).blocks 1 ⊆ A := by
    rw [corePartition_blocks_one]; exact survivingCoreFinset_subset_cascadeFinset P G m R
  have hlin := card_eq_sum_blocks B hsub
  rw [blockCardSum_eq, hdecomp, Finset.sum_insert (by simp),
    ite_eq_left_iff.mpr fun h ↦ absurd hsub1 h, corePartition_blocks_one] at hlin
  have hcard_le : (survivingCoreFinset P G m).card ≤ A.card := Finset.card_le_card hsub
  rw [blockSqSum_eq, hdecomp, Finset.sum_insert (by simp), htail_sq,
    ite_eq_left_iff.mpr fun h ↦ absurd hsub1 h, corePartition_blocks_one]
  dsimp only [A] at hlin hcard_le ⊢
  omega

/-- Closed-form sum of squared block sizes inside `A_R` for the component partition. -/
theorem componentPartition_sum_sq_blocks_eq (P : VertexProperty.{u, w} M) (G : SimpleGraph V)
    (m : V → M) (R : ℕ) :
    blockSqSum (componentPartition P G m) (cascadeFinset P G m R) =
      (∑ i ∈ Finset.Icc 1 (Fintype.card V), (survivingComponent P G m i).card ^ 2) +
        ((cascadeFinset P G m R).card - (survivingCoreFinset P G m).card) := by
  classical
  let B := componentPartition P G m; let A := cascadeFinset P G m R; let nV := Fintype.card V
  have hsub : B.core ⊆ A := survivingCoreFinset_subset_cascadeFinset P G m R
  have hbound : B.bound = nV + nV := rfl
  have hsplit : ∀ f : ℕ → ℕ, ∑ i ∈ Finset.Icc 1 B.bound, f i =
      (∑ i ∈ Finset.Icc 1 nV, f i) + ∑ i ∈ Finset.Icc (nV + 1) B.bound, f i := by
    intro f
    have hdisj : Disjoint (Finset.Icc 1 nV) (Finset.Icc (nV + 1) B.bound) := by
      rw [Finset.disjoint_left]; intro k hk1 hk2; rw [Finset.mem_Icc] at hk1 hk2; omega
    have hunion : Finset.Icc 1 nV ∪ Finset.Icc (nV + 1) B.bound = Finset.Icc 1 B.bound := by
      ext k; simp only [Finset.mem_union, Finset.mem_Icc]; omega
    rw [← hunion, Finset.sum_union hdisj]
  have hfront : ∀ {p : ℕ → ℕ}, p 0 = 0 →
      ∑ i ∈ Finset.Icc 1 nV, (if B.blocks i ⊆ A then p (B.blocks i).card else 0) =
      ∑ i ∈ Finset.Icc 1 nV, p (survivingComponent P G m i).card := by
    intro p _; refine Finset.sum_congr rfl fun i hi ↦ ?_; rw [Finset.mem_Icc] at hi
    have hbi : B.blocks i = survivingComponent P G m i := by
      change (if i = 0 then ∅ else if i ≤ nV then survivingComponent P G m i else _) = _
      simp [show i ≠ 0 by omega, hi.2]
    rw [hbi]
    exact ite_eq_left_iff.mpr fun h ↦ absurd (survivingComponent_subset_cascadeFinset P G m i R) h
  have htail_sq : ∑ i ∈ Finset.Icc (nV + 1) B.bound,
      (if B.blocks i ⊆ A then (B.blocks i).card ^ 2 else 0) =
      ∑ i ∈ Finset.Icc (nV + 1) B.bound, (if B.blocks i ⊆ A then (B.blocks i).card else 0) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_; rw [Finset.mem_Icc] at hi
    have hbi : B.blocks i = singletonAt P G m (i - nV - 1) := by
      change (if i = 0 then ∅ else if i ≤ nV then _ else singletonAt P G m (i - nV - 1)) = _
      simp [show i ≠ 0 by omega, show ¬i ≤ nV by omega]
    rw [hbi]; rcases singletonAt_prop P G m (i - nV - 1) with h2 | ⟨v, _, hv⟩
    · simp [h2]
    · simp [hv]
  have hcomp_sum : ∑ i ∈ Finset.Icc 1 nV, (survivingComponent P G m i).card =
      (survivingCoreFinset P G m).card := by
    rw [← biUnion_survivingComponent_eq P G m, Finset.card_biUnion]
    exact fun i hi j hj hij ↦ survivingComponent_pairwiseDisjoint P G m
      (Set.mem_Icc.mpr (Finset.mem_Icc.mp (Finset.mem_coe.mp hi)))
      (Set.mem_Icc.mpr (Finset.mem_Icc.mp (Finset.mem_coe.mp hj))) hij
  have hlin := card_eq_sum_blocks B hsub
  rw [blockCardSum_eq, hsplit, hfront (p := fun k ↦ k) rfl, hcomp_sum] at hlin
  have hcard_le : (survivingCoreFinset P G m).card ≤ A.card := Finset.card_le_card hsub
  rw [blockSqSum_eq, hsplit, hfront (p := fun k ↦ k ^ 2) rfl, htail_sq]
  dsimp only [A, nV] at hlin hcard_le ⊢
  omega

/-- Closed-form cross-block pair identity for the core partition. -/
theorem crossBlockPairs_corePartition_eq (P : VertexProperty.{u, w} M) (G : SimpleGraph V)
    (m : V → M) (R : ℕ) :
    crossBlockPairs (corePartition P G m) (cascadeFinset P G m R) +
        ((survivingCoreFinset P G m).card ^ 2 +
          ((cascadeFinset P G m R).card - (survivingCoreFinset P G m).card)) =
      (cascadeFinset P G m R).card ^ 2 := by
  have hsq := sq_card_eq_sum_sq_blocks_add_crossBlockPairs (corePartition P G m)
    (A := cascadeFinset P G m R)
    (survivingCoreFinset_subset_cascadeFinset P G m R)
  rw [corePartition_sum_sq_blocks_eq] at hsq; omega

/-- Closed-form cross-block pair identity for the component partition. -/
theorem crossBlockPairs_componentPartition_eq (P : VertexProperty.{u, w} M) (G : SimpleGraph V)
    (m : V → M) (R : ℕ) :
    crossBlockPairs (componentPartition P G m) (cascadeFinset P G m R) +
        ((∑ i ∈ Finset.Icc 1 (Fintype.card V), (survivingComponent P G m i).card ^ 2) +
          ((cascadeFinset P G m R).card - (survivingCoreFinset P G m).card)) =
      (cascadeFinset P G m R).card ^ 2 := by
  have hsq := sq_card_eq_sum_sq_blocks_add_crossBlockPairs (componentPartition P G m)
    (A := cascadeFinset P G m R)
    (survivingCoreFinset_subset_cascadeFinset P G m R)
  rw [componentPartition_sum_sq_blocks_eq] at hsq; omega

/-! ### Lemma 3.1: Partition estimate -/

/-- **Lemma 3.1 (`lem:partition-estimate`)**: For any indexed block partition `\mathcal{B}` with
`B.core ⊆ A`, the number `M_{\mathcal{B}}(R)` of ordered pairs in `A × A` lying in distinct
blocks satisfies
`|A| D_{\mathcal{B}}(R) - |V| ≤ M_{\mathcal{B}}(R) ≤ 2 |A| D_{\mathcal{B}}(R)`. -/
theorem partition_estimate (B : BlockPartition V) {A : Finset V} (hcore : B.core ⊆ A) :
    (A.card * discrepancyCount B A : ℤ) - (Fintype.card V : ℤ) ≤ (crossBlockPairs B A : ℤ) ∧
      (crossBlockPairs B A : ℤ) ≤ 2 * (A.card : ℤ) * (discrepancyCount B A : ℤ) := by
  classical
  let s : ℕ → ℕ := fun i ↦ if B.blocks i ⊆ A then (B.blocks i).card else 0
  let b := (A ∩ B.blocks 1).card; let D := discrepancyCount B A; let M := crossBlockPairs B A
  have ha_split : A.card = b + D := by
    have h := Finset.card_sdiff_add_card_inter A (B.blocks 1)
    have hD_eq : D = (A \ B.blocks 1).card := by
      dsimp only [D]; unfold discrepancyCount; convert rfl
    omega
  by_cases hbound : B.bound = 0
  · have huniv0 : (Finset.univ : Finset V) = ∅ := by rw [← B.biUnion_eq_univ, hbound]; simp
    have hA0 : A = ∅ := Finset.subset_empty.mp (huniv0 ▸ Finset.subset_univ A)
    have hD0 : D = 0 := by dsimp only [D, discrepancyCount]; simp [hA0]
    have hM0 : M = 0 := by dsimp only [M, crossBlockPairs]; simp [hA0]
    have hV0 : Fintype.card V = 0 := Finset.card_eq_zero.mpr huniv0
    rw [show discrepancyCount B A = D from rfl, show crossBlockPairs B A = M from rfl,
      hD0, hM0, hA0, hV0]; simp
  · have h1bound : 1 ≤ B.bound := Nat.pos_of_ne_zero hbound
    have hb_eq : b = s 1 := card_inter_block_eq_ite hcore (Finset.mem_Icc.mpr ⟨le_rfl, h1bound⟩)
    have hIcc_split :
        ∀ f : ℕ → ℕ, ∑ i ∈ Finset.Icc 1 B.bound, f i = f 1 + ∑ i ∈ Finset.Icc 2 B.bound, f i := by
      intro f
      have hdecomp : Finset.Icc 1 B.bound = insert 1 (Finset.Icc 2 B.bound) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hdecomp, Finset.sum_insert (by simp)]
    have hlin : A.card = ∑ i ∈ Finset.Icc 1 B.bound, s i :=
      (card_eq_sum_blocks B hcore).trans (blockCardSum_eq B A)
    rw [hIcc_split s, ← hb_eq] at hlin
    have hsum_s : ∑ i ∈ Finset.Icc 2 B.bound, s i = D := by omega
    let S2 := ∑ i ∈ Finset.Icc 2 B.bound, (s i) ^ 2
    have hquad : A.card ^ 2 = b ^ 2 + S2 + M := by
      have hq := sq_card_eq_sum_sq_blocks_add_crossBlockPairs B hcore
      rw [blockSqSum_eq,
        hIcc_split (fun i ↦ if B.blocks i ⊆ A then (B.blocks i).card ^ 2 else 0)] at hq
      have h1 : (if B.blocks 1 ⊆ A then (B.blocks 1).card ^ 2 else 0) = b ^ 2 := by
        rw [hb_eq]; dsimp only [s]; split_ifs <;> simp
      have h2 : ∑ i ∈ Finset.Icc 2 B.bound,
          (if B.blocks i ⊆ A then (B.blocks i).card ^ 2 else 0) = S2 :=
        Finset.sum_congr rfl fun i _ ↦ by dsimp only [s]; split_ifs <;> simp
      change A.card ^ 2 = _ + M at hq; rw [h1, h2] at hq; exact hq
    have hquad_id : 2 * (b * D) + D ^ 2 = S2 + M := by nlinarith [ha_split, hquad]
    have haD_eq : A.card * D = b * D + D ^ 2 := by rw [ha_split]; ring
    have hupper : (M : ℤ) ≤ 2 * (A.card : ℤ) * (D : ℤ) := by
      have h := Int.ofNat_le.mpr (by nlinarith [ha_split, hquad_id] : M ≤ 2 * (A.card * D))
      push_cast at h; linarith
    have hD_le_V : D ≤ Fintype.card V := discrepancyCount_le_card B A
    have hsmall_lower : (∀ i ∈ Finset.Icc 2 B.bound, (B.blocks i).card ≤ 1) →
        (A.card * D : ℤ) - (Fintype.card V : ℤ) ≤ (M : ℤ) := by
      intro hle1
      have hS2 : S2 ≤ D := hsum_s ▸ Finset.sum_le_sum fun i hi ↦ by
        have hsi : s i ≤ 1 := by have := hle1 i hi; dsimp only [s]; split_ifs <;> omega
        nlinarith
      have h := Int.ofNat_le.mpr (by omega : A.card * D ≤ Fintype.card V + M)
      push_cast at h; linarith
    refine ⟨?_, hupper⟩
    by_cases hcore_ne : B.core.Nonempty
    · rcases B.block_property 1 (Finset.mem_Icc.mpr ⟨le_rfl, h1bound⟩) with
        hsub1 | hemp1 | ⟨v, _, hv1⟩
      · have hb_card : b = (B.blocks 1).card := by
          rw [hb_eq]; exact ite_eq_left_iff.mpr fun h ↦ absurd (Finset.Subset.trans hsub1 hcore) h
        have hS2 : S2 ≤ b * D := calc
          S2 ≤ ∑ i ∈ Finset.Icc 2 B.bound, b * s i := Finset.sum_le_sum fun i hi ↦ by
            have hsi : s i ≤ b := by
              rw [hb_card]; dsimp only [s]; split_ifs
              · exact B.tail_card_le_first hcore_ne i hi
              · exact Nat.zero_le _
            nlinarith
          _ = b * ∑ i ∈ Finset.Icc 2 B.bound, s i := (Finset.mul_sum _ _ _).symm
          _ = b * D := by rw [hsum_s]
        have h := Int.ofNat_le.mpr (by omega : A.card * D ≤ M); push_cast at h
        have hV : (0 : ℤ) ≤ (Fintype.card V : ℤ) := Int.natCast_nonneg _; linarith
      · refine hsmall_lower fun i hi ↦ ?_
        have := B.tail_card_le_first hcore_ne i hi; rw [hemp1, Finset.card_empty] at this; omega
      · refine hsmall_lower fun i hi ↦ ?_
        have := B.tail_card_le_first hcore_ne i hi; rw [hv1, Finset.card_singleton] at this; omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hcore_ne
      refine hsmall_lower fun i hi ↦ ?_
      have hi1 : i ∈ Finset.Icc 1 B.bound := by rw [Finset.mem_Icc] at hi ⊢; omega
      rcases B.block_property i hi1 with hsub | hemp | ⟨v, _, hv⟩
      · rw [hcore_ne, Finset.subset_empty] at hsub; simp [hsub]
      · simp [hemp]
      · simp [hv]

/-- Specialization of Lemma 3.1 (`lem:partition-estimate`) to the core partition. -/
theorem corePartition_estimate (P : VertexProperty.{u, w} M) (G : SimpleGraph V) (m : V → M)
    (R : ℕ) :
    ((cascadeFinset P G m R).card *
        discrepancyCount (corePartition P G m) (cascadeFinset P G m R) : ℤ) -
      (Fintype.card V : ℤ) ≤
        (crossBlockPairs (corePartition P G m) (cascadeFinset P G m R) : ℤ) ∧
      (crossBlockPairs (corePartition P G m) (cascadeFinset P G m R) : ℤ) ≤
        2 * ((cascadeFinset P G m R).card : ℤ) *
          (discrepancyCount (corePartition P G m) (cascadeFinset P G m R) : ℤ) :=
  partition_estimate (corePartition P G m)
    (by rw [corePartition_core]; exact survivingCoreFinset_subset_cascadeFinset P G m R)

/-- Specialization of Lemma 3.1 (`lem:partition-estimate`) to the component partition. -/
theorem componentPartition_estimate (P : VertexProperty.{u, w} M) (G : SimpleGraph V)
    (m : V → M) (R : ℕ) :
    ((cascadeFinset P G m R).card *
        discrepancyCount (componentPartition P G m) (cascadeFinset P G m R) : ℤ) -
      (Fintype.card V : ℤ) ≤
        (crossBlockPairs (componentPartition P G m) (cascadeFinset P G m R) : ℤ) ∧
      (crossBlockPairs (componentPartition P G m) (cascadeFinset P G m R) : ℤ) ≤
        2 * ((cascadeFinset P G m R).card : ℤ) *
          (discrepancyCount (componentPartition P G m) (cascadeFinset P G m R) : ℤ) :=
  partition_estimate (componentPartition P G m)
    (by rw [componentPartition_core]; exact survivingCoreFinset_subset_cascadeFinset P G m R)

end Partitions

end Papers.arxiv_2609_16242
