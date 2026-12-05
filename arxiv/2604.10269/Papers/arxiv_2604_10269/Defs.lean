module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: My Hanh Pham, Thanh Vu, "Contractible
   independence complexes of trees", arXiv:2604.10269, https://arxiv.org/abs/2604.10269.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.RIndependenceComplex
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Data.Set.Card

/-!
# Core Definitions for Contractible Independence Complexes of Trees

This module defines the graph-theoretic notions from Section 1 of Pham and Vu,
*Contractible independence complexes of trees* (`arXiv:2604.10269`):
- the independence complex `indepComplex G` (via `SimpleGraph.rIndepAbstractComplex`);
- branching points (`IsBranchingPoint`), leaves (`IsLeaf`), and pure branches (`PureBranch`);
- reduction moves (`MoveStep`) and multi-step reducibility (`ReducibleIn`, `Reducible`),
  together with structural properties of pure branches and isomorphism invariance.
-/

universe u v w

namespace Papers.arxiv_2604_10269

open SimpleGraph

public section

/-! ### Independence complex -/

/-- The independence complex `Ind(G)` of a simple graph `G`, realized as the `1`-independence
abstract simplicial complex `G.rIndepAbstractComplex (le_refl 1)`. -/
@[expose] def indepComplex {V : Type u} (G : SimpleGraph V) : AbstractSimplicialComplex V :=
  G.rIndepAbstractComplex (le_refl 1)

theorem indepComplex_def {V : Type u} (G : SimpleGraph V) :
    indepComplex G = G.rIndepAbstractComplex (le_refl 1) :=
  rfl

@[simp]
theorem mem_indepComplex_iff {V : Type u} {G : SimpleGraph V} {σ : Finset V} :
    σ ∈ indepComplex G ↔ σ.Nonempty ∧ G.IsIndepSet (σ : Set V) := by
  rw [indepComplex_def, SimpleGraph.mem_rIndepAbstractComplex_iff,
    SimpleGraph.isRIndependent_one_iff_isIndepSet σ.finite_toSet]

/-! ### Branching points and leaves -/

/-- A vertex `u` of a simple graph `G` is a *branching point* if `deg_G(u) > 2`. -/
def IsBranchingPoint {V : Type u} (G : SimpleGraph V) (u : V) : Prop :=
  2 < (G.neighborSet u).encard

@[simp]
theorem isBranchingPoint_iff {V : Type u} (G : SimpleGraph V) (u : V) :
    IsBranchingPoint G u ↔ 2 < (G.neighborSet u).encard :=
  Iff.rfl

theorem isBranchingPoint_iff_ncard {V : Type u} [Finite V] (G : SimpleGraph V) (u : V) :
    IsBranchingPoint G u ↔ 2 < (G.neighborSet u).ncard := by
  rw [isBranchingPoint_iff, ← (Set.toFinite (G.neighborSet u)).cast_ncard_eq]
  exact_mod_cast Iff.rfl

theorem isBranchingPoint_iff_degree {V : Type u} (G : SimpleGraph V) [G.LocallyFinite] (u : V) :
    IsBranchingPoint G u ↔ 2 < G.degree u := by
  rw [isBranchingPoint_iff, Set.encard_eq_coe_toFinset_card]
  simp only [Set.toFinset_card, SimpleGraph.card_neighborSet_eq_degree]
  exact_mod_cast Iff.rfl

/-- A vertex `v` of a simple graph `G` is a *leaf* if `deg_G(v) = 1`. -/
def IsLeaf {V : Type u} (G : SimpleGraph V) (v : V) : Prop :=
  (G.neighborSet v).encard = 1

@[simp]
theorem isLeaf_iff {V : Type u} (G : SimpleGraph V) (v : V) :
    IsLeaf G v ↔ (G.neighborSet v).encard = 1 :=
  Iff.rfl

theorem isLeaf_iff_ncard {V : Type u} [Finite V] (G : SimpleGraph V) (v : V) :
    IsLeaf G v ↔ (G.neighborSet v).ncard = 1 := by
  rw [isLeaf_iff, ← (Set.toFinite (G.neighborSet v)).cast_ncard_eq]
  exact_mod_cast Iff.rfl

theorem isLeaf_iff_degree {V : Type u} (G : SimpleGraph V) [G.LocallyFinite] (v : V) :
    IsLeaf G v ↔ G.degree v = 1 := by
  rw [isLeaf_iff, Set.encard_eq_coe_toFinset_card]
  simp only [Set.toFinset_card, SimpleGraph.card_neighborSet_eq_degree]
  exact_mod_cast Iff.rfl

private theorem encard_neighborSet_mapIso {V : Type u} {W : Type v}
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (v : V) :
    (H.neighborSet (e v)).encard = (G.neighborSet v).encard := by
  have hEq : H.neighborSet (e v) = e '' G.neighborSet v := by
    ext w
    simp only [SimpleGraph.mem_neighborSet, Set.mem_image]
    constructor
    · intro hadj
      refine ⟨e.symm w, ?_, e.apply_symm_apply w⟩
      simpa only [e.map_rel_iff] using
        (by simpa only [e.apply_symm_apply] using hadj : H.Adj (e v) (e (e.symm w)))
    · rintro ⟨x, hx, rfl⟩
      exact e.map_rel_iff.mpr hx
  rw [hEq, e.injective.encard_image]

theorem isBranchingPoint_mapIso {V : Type u} {W : Type v}
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (u : V) :
    IsBranchingPoint H (e u) ↔ IsBranchingPoint G u := by
  simp only [isBranchingPoint_iff, encard_neighborSet_mapIso]

theorem isLeaf_mapIso {V : Type u} {W : Type v}
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (v : V) :
    IsLeaf H (e v) ↔ IsLeaf G v := by
  simp only [isLeaf_iff, encard_neighborSet_mapIso]

/-! ### Pure branches -/

/-- A *pure branch* of a simple graph `G` at a branching point `u` is a path starting at `u`
and ending at a leaf such that every vertex on the path other than `u` has degree at most `2`
in `G`. -/
structure PureBranch {V : Type u} (G : SimpleGraph V) (u : V) where
  /-- The leaf endpoint of the pure branch. -/
  leaf : V
  /-- The underlying path from `u` to `leaf`. -/
  walk : G.Walk u leaf
  /-- The starting vertex `u` is a branching point of `G`. -/
  isBranching : IsBranchingPoint G u
  /-- The endpoint `leaf` is a leaf of `G`. -/
  isLeaf : IsLeaf G leaf
  /-- The walk is a simple path. -/
  isPath : walk.IsPath
  /-- Every vertex on the path other than `u` has degree at most `2` in `G`. -/
  deg_le_two : ∀ w ∈ walk.support, w ≠ u → (G.neighborSet w).encard ≤ 2

namespace PureBranch

variable {V : Type u} {G : SimpleGraph V} {u : V}

/-- The length (number of edges) of a pure branch `P`. -/
@[expose] def length (P : PureBranch G u) : ℕ :=
  P.walk.length

theorem length_def (P : PureBranch G u) : P.length = P.walk.length :=
  rfl

/-- The *type* of a pure branch `P` is the residue of its length modulo `3`. -/
@[expose] def branchType (P : PureBranch G u) : ℕ :=
  P.length % 3

theorem branchType_def (P : PureBranch G u) : P.branchType = P.length % 3 :=
  rfl

/-- The set of vertices on `P` other than the branching point `u`. -/
def tailVerts (P : PureBranch G u) : Set V :=
  {w | w ∈ P.walk.support ∧ w ≠ u}

@[simp]
theorem mem_tailVerts_iff (P : PureBranch G u) {w : V} :
    w ∈ P.tailVerts ↔ w ∈ P.walk.support ∧ w ≠ u :=
  Iff.rfl

theorem degree_le_two [G.LocallyFinite] (P : PureBranch G u) {w : V}
    (hw : w ∈ P.walk.support) (hne : w ≠ u) : G.degree w ≤ 2 := by
  have h := P.deg_le_two w hw hne
  rw [Set.encard_eq_coe_toFinset_card] at h
  simp only [Set.toFinset_card, SimpleGraph.card_neighborSet_eq_degree] at h
  exact_mod_cast h

theorem ncard_neighborSet_le_two [Finite V] (P : PureBranch G u) {w : V}
    (hw : w ∈ P.walk.support) (hne : w ≠ u) : (G.neighborSet w).ncard ≤ 2 := by
  have h := P.deg_le_two w hw hne
  rw [← (Set.toFinite (G.neighborSet w)).cast_ncard_eq] at h
  exact_mod_cast h

theorem leaf_ne_root (P : PureBranch G u) : P.leaf ≠ u := by
  intro h
  have hb := P.isBranching
  have hl := P.isLeaf
  rw [isBranchingPoint_iff] at hb
  rw [isLeaf_iff, h] at hl
  rw [hl] at hb
  exact absurd hb (by decide)

theorem length_pos (P : PureBranch G u) : 0 < P.length := by
  rcases Nat.eq_zero_or_pos P.walk.length with h | h
  · exact absurd (Walk.eq_of_length_eq_zero h).symm P.leaf_ne_root
  · exact h

/-- The first vertex of `P` after the branching point `u`. -/
@[expose] def firstVertex (P : PureBranch G u) : V :=
  P.walk.getVert 1

theorem firstVertex_def (P : PureBranch G u) : P.firstVertex = P.walk.getVert 1 :=
  rfl

theorem adj_firstVertex (P : PureBranch G u) : G.Adj u P.firstVertex := by
  have h := P.walk.adj_getVert_succ P.length_pos
  simpa only [Walk.getVert_zero, firstVertex_def] using h

theorem firstVertex_ne_root (P : PureBranch G u) : P.firstVertex ≠ u :=
  P.adj_firstVertex.ne'

theorem firstVertex_mem_tailVerts (P : PureBranch G u) : P.firstVertex ∈ P.tailVerts :=
  ⟨Walk.getVert_mem_support P.walk 1, P.firstVertex_ne_root⟩

theorem getVert_injOn (P : PureBranch G u) {i j : ℕ}
    (hi : i ≤ P.length) (hj : j ≤ P.length)
    (h : P.walk.getVert i = P.walk.getVert j) : i = j := by
  have hlen : P.walk.support.length = P.length + 1 := Walk.length_support P.walk
  have hi' : i < P.walk.support.length := by omega
  have hj' : j < P.walk.support.length := by omega
  have hget : P.walk.support[i] = P.walk.support[j] := by
    rw [← Walk.getVert_eq_support_getElem P.walk hi,
        ← Walk.getVert_eq_support_getElem P.walk hj]
    exact h
  exact (List.Nodup.getElem_inj_iff P.isPath.support_nodup).mp hget

theorem getVert_ne_root (P : PureBranch G u) {i : ℕ}
    (hi1 : 1 ≤ i) (hi2 : i ≤ P.length) : P.walk.getVert i ≠ u := by
  intro h
  have h0 : P.walk.getVert i = P.walk.getVert 0 := by
    simpa only [Walk.getVert_zero] using h
  have := P.getVert_injOn hi2 (Nat.zero_le _) h0
  omega

theorem getVert_mem_tailVerts (P : PureBranch G u) {i : ℕ}
    (hi1 : 1 ≤ i) (hi2 : i ≤ P.length) : P.walk.getVert i ∈ P.tailVerts :=
  ⟨Walk.getVert_mem_support P.walk i, P.getVert_ne_root hi1 hi2⟩

theorem mem_tailVerts_iff_exists_getVert (P : PureBranch G u) {w : V} :
    w ∈ P.tailVerts ↔ ∃ i, 1 ≤ i ∧ i ≤ P.length ∧ P.walk.getVert i = w := by
  constructor
  · rintro ⟨hw, hne⟩
    rw [List.mem_iff_getElem] at hw
    rcases hw with ⟨i, hi, rfl⟩
    have hlen : P.walk.support.length = P.length + 1 := Walk.length_support P.walk
    have hi' : i ≤ P.length := by omega
    have hget : P.walk.getVert i = P.walk.support[i] := by
      rw [Walk.getVert_eq_support_getElem P.walk hi']
    have hi1 : 1 ≤ i := by
      by_contra h0
      have hi0 : i = 0 := by omega
      subst hi0
      rw [← hget, Walk.getVert_zero] at hne
      exact hne rfl
    exact ⟨i, hi1, hi', hget⟩
  · rintro ⟨i, hi1, hi2, rfl⟩
    exact P.getVert_mem_tailVerts hi1 hi2

theorem neighborSet_getVert_eq (P : PureBranch G u) {i : ℕ}
    (hi1 : 1 ≤ i) (hi2 : i < P.length) :
    G.neighborSet (P.walk.getVert i) =
      {P.walk.getVert (i - 1), P.walk.getVert (i + 1)} := by
  have hlen : P.length = P.walk.length := P.length_def
  have hsub : ({P.walk.getVert (i - 1), P.walk.getVert (i + 1)} : Set V) ⊆
      G.neighborSet (P.walk.getVert i) := by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · have hadj := P.walk.adj_getVert_succ (show i - 1 < P.walk.length by omega)
      have hsucc : i - 1 + 1 = i := by omega
      rw [hsucc] at hadj
      exact hadj.symm
    · exact P.walk.adj_getVert_succ (by omega)
  have hne : P.walk.getVert (i - 1) ≠ P.walk.getVert (i + 1) := by
    intro heq
    have := P.getVert_injOn (by omega) (by omega) heq
    omega
  have hcard_pair : ({P.walk.getVert (i - 1), P.walk.getVert (i + 1)} : Set V).encard = 2 :=
    Set.encard_pair hne
  have hdeg : (G.neighborSet (P.walk.getVert i)).encard ≤ 2 :=
    P.deg_le_two _ (Walk.getVert_mem_support P.walk i) (P.getVert_ne_root hi1 (le_of_lt hi2))
  have hfin : ({P.walk.getVert (i - 1), P.walk.getVert (i + 1)} : Set V).Finite :=
    (Set.finite_singleton _).insert _
  exact (hfin.eq_of_subset_of_encard_le hsub (by rw [hcard_pair]; exact hdeg)).symm

theorem neighborSet_getVert_length_eq (P : PureBranch G u) :
    G.neighborSet (P.walk.getVert P.length) = {P.walk.getVert (P.length - 1)} := by
  have hpos := P.length_pos
  have hlen : P.length = P.walk.length := P.length_def
  have hsub : ({P.walk.getVert (P.length - 1)} : Set V) ⊆
      G.neighborSet (P.walk.getVert P.length) := by
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    have hadj := P.walk.adj_getVert_succ (show P.length - 1 < P.walk.length by omega)
    have hsucc : P.length - 1 + 1 = P.length := by omega
    rw [hsucc] at hadj
    exact hadj.symm
  have hleaf : (G.neighborSet (P.walk.getVert P.length)).encard = 1 := by
    rw [length_def, Walk.getVert_length]
    exact P.isLeaf
  have hcard : ({P.walk.getVert (P.length - 1)} : Set V).encard = 1 := Set.encard_singleton _
  exact ((Set.finite_singleton _).eq_of_subset_of_encard_le hsub (by rw [hleaf, hcard])).symm

theorem neighborSet_leaf_eq (P : PureBranch G u) :
    G.neighborSet P.leaf = {P.walk.getVert (P.length - 1)} := by
  have h := P.neighborSet_getVert_length_eq
  simpa only [length_def, Walk.getVert_length] using h

theorem not_adj_tailVerts_outside (P : PureBranch G u) {x y : V}
    (hx : x ∈ P.tailVerts) (hy : y ∉ insert u P.tailVerts) : ¬ G.Adj x y := by
  rw [P.mem_tailVerts_iff_exists_getVert] at hx
  rcases hx with ⟨i, hi1, hi2, rfl⟩
  intro hadj
  have hmem : y ∈ G.neighborSet (P.walk.getVert i) := hadj
  have hy_in : y ∈ insert u P.tailVerts := by
    by_cases hlt : i < P.length
    · rw [P.neighborSet_getVert_eq hi1 hlt] at hmem
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
      rcases hmem with rfl | rfl
      · by_cases hi1' : i = 1
        · subst hi1'
          simp only [Nat.sub_self, Walk.getVert_zero, Set.mem_insert_iff, true_or]
        · exact Set.mem_insert_of_mem u (P.getVert_mem_tailVerts (by omega) (by omega))
      · exact Set.mem_insert_of_mem u (P.getVert_mem_tailVerts (by omega) (by omega))
    · have heq : i = P.length := by omega
      subst heq
      rw [P.neighborSet_getVert_length_eq, Set.mem_singleton_iff] at hmem
      subst hmem
      by_cases h1 : P.length = 1
      · rw [h1]
        simp only [Nat.sub_self, Walk.getVert_zero, Set.mem_insert_iff, true_or]
      · exact Set.mem_insert_of_mem u (P.getVert_mem_tailVerts (by omega) (by omega))
  exact hy hy_in

theorem not_adj_root_of_ne_firstVertex (P : PureBranch G u) {x : V}
    (hx : x ∈ P.tailVerts) (hne : x ≠ P.firstVertex) : ¬ G.Adj u x := by
  rw [P.mem_tailVerts_iff_exists_getVert] at hx
  rcases hx with ⟨i, hi1, hi2, rfl⟩
  have hi2' : 2 ≤ i := by
    by_contra h
    have hi1' : i = 1 := by omega
    subst hi1'
    exact hne rfl
  intro hadj
  have hmem : u ∈ G.neighborSet (P.walk.getVert i) := hadj.symm
  by_cases hlt : i < P.length
  · rw [P.neighborSet_getVert_eq hi1 hlt] at hmem
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with hu | hu
    · exact P.getVert_ne_root (by omega) (by omega) hu.symm
    · exact P.getVert_ne_root (by omega) (by omega) hu.symm
  · have heq : i = P.length := by omega
    subst heq
    rw [P.neighborSet_getVert_length_eq, Set.mem_singleton_iff] at hmem
    exact P.getVert_ne_root (by omega) (by omega) hmem.symm

theorem not_mem_closedNeighbor_of_ne_firstVertex (P : PureBranch G u) {x : V}
    (hx : x ∈ P.tailVerts) (hne : x ≠ P.firstVertex) :
    x ∉ G.setClosedNeighborhood {u} := by
  rw [SimpleGraph.mem_setClosedNeighborhood_singleton_iff]
  rintro (rfl | hadj)
  · exact hx.2 rfl
  · exact P.not_adj_root_of_ne_firstVertex hx hne hadj

theorem ext {P Q : PureBranch G u} (hleaf : P.leaf = Q.leaf)
    (hwalk : HEq P.walk Q.walk) : P = Q := by
  cases P
  cases Q
  simp only at hleaf hwalk
  subst hleaf
  cases eq_of_heq hwalk
  rfl

theorem ext_of_support {P Q : PureBranch G u}
    (hsupp : P.walk.support = Q.walk.support) : P = Q := by
  have hleaf : P.leaf = Q.leaf := by
    have hP := Walk.getLast_support P.walk
    have hQ := Walk.getLast_support Q.walk
    rw [← hP, ← hQ]
    simp only [hsupp]
  cases P with | mk lP wP hbP hlP hpP hdP =>
  cases Q with | mk lQ wQ hbQ hlQ hpQ hdQ =>
  simp only at hleaf hsupp
  subst hleaf
  have hw : wP = wQ := Walk.ext_support hsupp
  subst hw
  rfl

theorem eq_of_firstVertex_eq {P Q : PureBranch G u}
    (h : P.firstVertex = Q.firstVertex) : P = Q := by
  have hget : ∀ i, i ≤ min P.length Q.length → P.walk.getVert i = Q.walk.getVert i := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro hi
      match i with
      | 0 => simp only [Walk.getVert_zero]
      | 1 => exact h
      | k + 2 =>
        have hk1 : 1 ≤ k + 1 := by omega
        have hkP : k + 1 < P.length := by omega
        have hkQ : k + 1 < Q.length := by omega
        have h_prev : P.walk.getVert k = Q.walk.getVert k := ih k (by omega) (by omega)
        have h_cur : P.walk.getVert (k + 1) = Q.walk.getVert (k + 1) :=
          ih (k + 1) (by omega) (by omega)
        have hN : ({P.walk.getVert k, P.walk.getVert (k + 2)} : Set V) =
            {Q.walk.getVert k, Q.walk.getVert (k + 2)} := by
          have hP := P.neighborSet_getVert_eq hk1 hkP
          have hQ := Q.neighborSet_getVert_eq hk1 hkQ
          simp only [Nat.add_sub_cancel] at hP hQ
          rw [← hP, h_cur, hQ]
        have hmem : P.walk.getVert (k + 2) ∈
            ({Q.walk.getVert k, Q.walk.getVert (k + 2)} : Set V) := by
          rw [← hN]
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, or_true]
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
        rcases hmem with hbad | hok
        · rw [← h_prev] at hbad
          have := P.getVert_injOn (by omega) (by omega) hbad
          omega
        · exact hok
  have hlen : P.length = Q.length := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have heq : P.walk.getVert P.length = Q.walk.getVert P.length := hget P.length (by omega)
      have hcard1 : (G.neighborSet (P.walk.getVert P.length)).encard = 1 := by
        rw [length_def, Walk.getVert_length]; exact P.isLeaf
      rw [heq, Q.neighborSet_getVert_eq P.length_pos hlt] at hcard1
      have hne' : Q.walk.getVert (P.length - 1) ≠ Q.walk.getVert (P.length + 1) := by
        intro heq'
        have := Q.getVert_injOn (by omega) (by omega) heq'
        omega
      rw [Set.encard_pair hne'] at hcard1
      exact absurd hcard1 (by decide)
    · have heq : P.walk.getVert Q.length = Q.walk.getVert Q.length := hget Q.length (by omega)
      have hcard1 : (G.neighborSet (Q.walk.getVert Q.length)).encard = 1 := by
        rw [length_def, Walk.getVert_length]; exact Q.isLeaf
      rw [← heq, P.neighborSet_getVert_eq Q.length_pos hgt] at hcard1
      have hne' : P.walk.getVert (Q.length - 1) ≠ P.walk.getVert (Q.length + 1) := by
        intro heq'
        have := P.getVert_injOn (by omega) (by omega) heq'
        omega
      rw [Set.encard_pair hne'] at hcard1
      exact absurd hcard1 (by decide)
  apply ext_of_support
  apply List.ext_getElem
  · rw [Walk.length_support, Walk.length_support]
    exact congrArg (· + 1) hlen
  · intro i hi1 hi2
    have hP_len : P.length = P.walk.length := P.length_def
    have hQ_len : Q.length = Q.walk.length := Q.length_def
    have hiP : i ≤ P.walk.length := by
      have := Walk.length_support P.walk
      omega
    have hiQ : i ≤ Q.walk.length := by omega
    rw [← Walk.getVert_eq_support_getElem P.walk hiP,
        ← Walk.getVert_eq_support_getElem Q.walk hiQ]
    exact hget i (by omega)

theorem disjoint_tailVerts_of_ne {P Q : PureBranch G u} (hne : P ≠ Q) :
    Disjoint P.tailVerts Q.tailVerts := by
  rw [Set.disjoint_left]
  intro w hwP hwQ
  rw [Q.mem_tailVerts_iff_exists_getVert] at hwQ
  rcases hwQ with ⟨j, hj1, hj2, rfl⟩
  have hQ_len : Q.length = Q.walk.length := Q.length_def
  have hfirst : Q.firstVertex ∈ P.tailVerts := by
    have hstep : ∀ k, 1 ≤ k → k ≤ Q.length →
        Q.walk.getVert k ∈ P.tailVerts → Q.firstVertex ∈ P.tailVerts := by
      intro k
      induction k with
      | zero => intro h; omega
      | succ n ih =>
        intro _ hn2 hmem
        by_cases hn0 : n = 0
        · subst hn0; exact hmem
        · have hadj : G.Adj (Q.walk.getVert (n + 1)) (Q.walk.getVert n) :=
            (Q.walk.adj_getVert_succ (by omega)).symm
          have hin : Q.walk.getVert n ∈ insert u P.tailVerts := by
            by_contra hout
            exact P.not_adj_tailVerts_outside hmem hout hadj
          rcases Set.mem_insert_iff.mp hin with hu | hP
          · exact absurd hu (Q.getVert_ne_root (by omega) (by omega))
          · exact ih (by omega) (by omega) hP
    exact hstep j hj1 hj2 hwP
  have hfeq : Q.firstVertex = P.firstVertex := by
    by_contra hne'
    exact P.not_adj_root_of_ne_firstVertex hfirst hne' Q.adj_firstVertex
  exact hne (eq_of_firstVertex_eq hfeq.symm)

/-- The induced subgraph on `P.tailVerts` is isomorphic to `pathGraph P.length`. -/
theorem iso_pathGraph_tailVerts (P : PureBranch G u) :
    Nonempty (G.induce P.tailVerts ≃g pathGraph P.length) := by
  have hP_len : P.length = P.walk.length := P.length_def
  let f : Fin P.length → P.tailVerts :=
    fun i => ⟨P.walk.getVert (i.1 + 1), P.getVert_mem_tailVerts (by omega) (by omega)⟩
  have hbij : Function.Bijective f := by
    constructor
    · intro i j h
      have hval : P.walk.getVert (i.1 + 1) = P.walk.getVert (j.1 + 1) :=
        congrArg Subtype.val h
      have hij := P.getVert_injOn (by omega) (by omega) hval
      exact Fin.ext (by omega)
    · rintro ⟨w, hw⟩
      rw [P.mem_tailVerts_iff_exists_getVert] at hw
      rcases hw with ⟨i, hi1, hi2, rfl⟩
      refine ⟨⟨i - 1, by omega⟩, Subtype.ext ?_⟩
      dsimp only [f]
      congr 1
      omega
  refine ⟨(SimpleGraph.Iso.symm
    { toEquiv := Equiv.ofBijective f hbij
      map_rel_iff' := ?_ })⟩
  intro i j
  change G.Adj (P.walk.getVert (i.1 + 1)) (P.walk.getVert (j.1 + 1)) ↔
    (pathGraph P.length).Adj i j
  rw [SimpleGraph.pathGraph_adj]
  constructor
  · intro hadj
    have hmem : P.walk.getVert (j.1 + 1) ∈ G.neighborSet (P.walk.getVert (i.1 + 1)) := hadj
    by_cases hlt : i.1 + 1 < P.length
    · rw [P.neighborSet_getVert_eq (by omega) hlt] at hmem
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
      rcases hmem with h1 | h2
      · have := P.getVert_injOn (by omega) (by omega) h1
        right; omega
      · have := P.getVert_injOn (by omega) (by omega) h2
        left; omega
    · have heq : i.1 + 1 = P.length := by omega
      rw [heq, P.neighborSet_getVert_length_eq, Set.mem_singleton_iff] at hmem
      have := P.getVert_injOn (by omega) (by omega) hmem
      right; omega
  · rintro (h | h)
    · have hadj := P.walk.adj_getVert_succ (show i.1 + 1 < P.walk.length by omega)
      have hidx : i.1 + 1 + 1 = j.1 + 1 := by omega
      rwa [hidx] at hadj
    · have hadj := P.walk.adj_getVert_succ (show j.1 + 1 < P.walk.length by omega)
      have hidx : j.1 + 1 + 1 = i.1 + 1 := by omega
      rw [hidx] at hadj
      exact hadj.symm

/-- The induced subgraph on `P.tailVerts \ {P.firstVertex}` is isomorphic to
`pathGraph (P.length - 1)`. -/
theorem iso_pathGraph_tailVerts_erase_first (P : PureBranch G u) :
    Nonempty (G.induce (P.tailVerts \ {P.firstVertex}) ≃g pathGraph (P.length - 1)) := by
  have hP_len : P.length = P.walk.length := P.length_def
  let f : Fin (P.length - 1) → (P.tailVerts \ {P.firstVertex} : Set V) := fun i =>
    ⟨P.walk.getVert (i.1 + 2), P.getVert_mem_tailVerts (by omega) (by omega), by
      intro h
      rw [Set.mem_singleton_iff, firstVertex_def] at h
      have := P.getVert_injOn (by omega) P.length_pos h
      omega⟩
  have hbij : Function.Bijective f := by
    constructor
    · intro i j h
      have hval : P.walk.getVert (i.1 + 2) = P.walk.getVert (j.1 + 2) :=
        congrArg Subtype.val h
      have hij := P.getVert_injOn (by omega) (by omega) hval
      exact Fin.ext (by omega)
    · rintro ⟨w, hw, hne⟩
      rw [P.mem_tailVerts_iff_exists_getVert] at hw
      rcases hw with ⟨i, hi1, hi2, rfl⟩
      have hi2' : 2 ≤ i := by
        by_contra h
        have hi1' : i = 1 := by omega
        subst hi1'
        exact hne rfl
      refine ⟨⟨i - 2, by omega⟩, Subtype.ext ?_⟩
      dsimp only [f]
      congr 1
      omega
  refine ⟨(SimpleGraph.Iso.symm
    { toEquiv := Equiv.ofBijective f hbij
      map_rel_iff' := ?_ })⟩
  intro i j
  change G.Adj (P.walk.getVert (i.1 + 2)) (P.walk.getVert (j.1 + 2)) ↔
    (pathGraph (P.length - 1)).Adj i j
  rw [SimpleGraph.pathGraph_adj]
  constructor
  · intro hadj
    have hmem : P.walk.getVert (j.1 + 2) ∈ G.neighborSet (P.walk.getVert (i.1 + 2)) := hadj
    by_cases hlt : i.1 + 2 < P.length
    · rw [P.neighborSet_getVert_eq (by omega) hlt] at hmem
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
      rcases hmem with h1 | h2
      · have := P.getVert_injOn (by omega) (by omega) h1
        right; omega
      · have := P.getVert_injOn (by omega) (by omega) h2
        left; omega
    · have heq : i.1 + 2 = P.length := by omega
      rw [heq, P.neighborSet_getVert_length_eq, Set.mem_singleton_iff] at hmem
      have := P.getVert_injOn (by omega) (by omega) hmem
      right; omega
  · rintro (h | h)
    · have hadj := P.walk.adj_getVert_succ (show i.1 + 2 < P.walk.length by omega)
      have hidx : i.1 + 2 + 1 = j.1 + 2 := by omega
      rwa [hidx] at hadj
    · have hadj := P.walk.adj_getVert_succ (show j.1 + 2 < P.walk.length by omega)
      have hidx : j.1 + 2 + 1 = i.1 + 2 := by omega
      rw [hidx] at hadj
      exact hadj.symm

/-- The induced subgraph on the union of two distinct pure branches `P` and `Q` at `u`
is isomorphic to `pathGraph (P.length + Q.length + 1)`. -/
theorem iso_pathGraph_union {P Q : PureBranch G u} (hne : P ≠ Q) :
    Nonempty (G.induce (insert u (P.tailVerts ∪ Q.tailVerts)) ≃g
      pathGraph (P.length + Q.length + 1)) := by
  have hdisj := P.disjoint_tailVerts_of_ne hne
  let g : Fin (P.length + Q.length + 1) → V := fun i =>
    if i.1 ≤ P.length then P.walk.getVert (P.length - i.1)
    else Q.walk.getVert (i.1 - P.length)
  have hg_mem : ∀ i, g i ∈ insert u (P.tailVerts ∪ Q.tailVerts) := by
    intro i
    dsimp only [g]
    split_ifs with h
    · by_cases heq : i.1 = P.length
      · simp only [heq, Nat.sub_self, Walk.getVert_zero, Set.mem_insert_iff, true_or]
      · exact Set.mem_insert_of_mem u (Or.inl (P.getVert_mem_tailVerts (by omega) (by omega)))
    · exact Set.mem_insert_of_mem u (Or.inr (Q.getVert_mem_tailVerts (by omega) (by omega)))
  let f : Fin (P.length + Q.length + 1) → (insert u (P.tailVerts ∪ Q.tailVerts) : Set V) :=
    fun i => ⟨g i, hg_mem i⟩
  have hbij : Function.Bijective f := by
    constructor
    · intro i j hij
      have hval : g i = g j := congrArg Subtype.val hij
      dsimp only [g] at hval
      split_ifs at hval with hi hj hj
      · have := P.getVert_injOn (by omega) (by omega) hval
        exact Fin.ext (by omega)
      · have hQ : Q.walk.getVert (j.1 - P.length) ∈ Q.tailVerts :=
          Q.getVert_mem_tailVerts (by omega) (by omega)
        by_cases heq : i.1 = P.length
        · rw [heq, Nat.sub_self, Walk.getVert_zero] at hval
          exact absurd hval.symm hQ.2
        · have hP : P.walk.getVert (P.length - i.1) ∈ P.tailVerts :=
            P.getVert_mem_tailVerts (by omega) (by omega)
          rw [hval] at hP
          exact absurd hQ (Set.disjoint_left.mp hdisj hP)
      · have hQ : Q.walk.getVert (i.1 - P.length) ∈ Q.tailVerts :=
          Q.getVert_mem_tailVerts (by omega) (by omega)
        by_cases heq : j.1 = P.length
        · rw [heq, Nat.sub_self, Walk.getVert_zero] at hval
          exact absurd hval hQ.2
        · have hP : P.walk.getVert (P.length - j.1) ∈ P.tailVerts :=
            P.getVert_mem_tailVerts (by omega) (by omega)
          rw [← hval] at hP
          exact absurd hQ (Set.disjoint_left.mp hdisj hP)
      · have := Q.getVert_injOn (by omega) (by omega) hval
        exact Fin.ext (by omega)
    · rintro ⟨w, hw⟩
      rcases Set.mem_insert_iff.mp hw with rfl | hPQ
      · refine ⟨⟨P.length, by omega⟩, Subtype.ext ?_⟩
        simp only [f, g, le_refl, ↓reduceIte, Nat.sub_self, Walk.getVert_zero]
      · rcases hPQ with hP | hQ
        · rw [P.mem_tailVerts_iff_exists_getVert] at hP
          rcases hP with ⟨k, hk1, hk2, rfl⟩
          refine ⟨⟨P.length - k, by omega⟩, Subtype.ext ?_⟩
          have hle : P.length - k ≤ P.length := Nat.sub_le _ _
          simp only [f, g, hle, ↓reduceIte]
          congr 1
          omega
        · rw [Q.mem_tailVerts_iff_exists_getVert] at hQ
          rcases hQ with ⟨k, hk1, hk2, rfl⟩
          refine ⟨⟨P.length + k, by omega⟩, Subtype.ext ?_⟩
          have hgt : ¬ P.length + k ≤ P.length := by omega
          simp only [f, g, hgt, ↓reduceIte]
          congr 1
          omega
  refine ⟨(SimpleGraph.Iso.symm
    { toEquiv := Equiv.ofBijective f hbij
      map_rel_iff' := ?_ })⟩
  intro i j
  change G.Adj (g i) (g j) ↔ (pathGraph (P.length + Q.length + 1)).Adj i j
  rw [SimpleGraph.pathGraph_adj]
  constructor
  · intro hadj
    by_cases hi_lt : i.1 < P.length
    · have hi_le : i.1 ≤ P.length := le_of_lt hi_lt
      have hgi : g i = P.walk.getVert (P.length - i.1) := by simp only [g, hi_le, ↓reduceIte]
      have hgi_tail : g i ∈ P.tailVerts := by
        rw [hgi]; exact P.getVert_mem_tailVerts (by omega) (by omega)
      have hj_le : j.1 ≤ P.length := by
        by_contra hj_gt
        have hgj : g j = Q.walk.getVert (j.1 - P.length) := by simp only [g, hj_gt, ↓reduceIte]
        have hgj_Q : g j ∈ Q.tailVerts := by
          rw [hgj]; exact Q.getVert_mem_tailVerts (by omega) (by omega)
        have hgj_out : g j ∉ insert u P.tailVerts := by
          rintro (hu | hP)
          · exact hgj_Q.2 hu
          · exact Set.disjoint_left.mp hdisj hP hgj_Q
        exact P.not_adj_tailVerts_outside hgi_tail hgj_out hadj
      have hgj : g j = P.walk.getVert (P.length - j.1) := by simp only [g, hj_le, ↓reduceIte]
      rw [hgi, hgj] at hadj
      have hmem : P.walk.getVert (P.length - j.1) ∈
          G.neighborSet (P.walk.getVert (P.length - i.1)) := hadj
      by_cases hi0 : i.1 = 0
      · simp only [hi0, Nat.sub_zero] at hmem
        rw [P.neighborSet_getVert_length_eq, Set.mem_singleton_iff] at hmem
        have := P.getVert_injOn (by omega) (by omega) hmem
        left; omega
      · rw [P.neighborSet_getVert_eq (by omega) (by omega)] at hmem
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
        rcases hmem with h1 | h2
        · have := P.getVert_injOn (by omega) (by omega) h1
          left; omega
        · have := P.getVert_injOn (by omega) (by omega) h2
          right; omega
    · by_cases hi_eq : i.1 = P.length
      · have hgi : g i = u := by
          simp only [g, hi_eq, le_refl, ↓reduceIte, Nat.sub_self, Walk.getVert_zero]
        rw [hgi] at hadj
        by_cases hj_lt : j.1 < P.length
        · have hgj : g j = P.walk.getVert (P.length - j.1) := by
            simp only [g, le_of_lt hj_lt, ↓reduceIte]
          have hgj_tail : g j ∈ P.tailVerts := by
            rw [hgj]; exact P.getVert_mem_tailVerts (by omega) (by omega)
          have hfirst : g j = P.firstVertex := by
            by_contra hne'
            exact P.not_adj_root_of_ne_firstVertex hgj_tail hne' hadj
          rw [hgj, firstVertex_def] at hfirst
          have := P.getVert_injOn (by omega) P.length_pos hfirst
          right; omega
        · by_cases hj_eq : j.1 = P.length
          · have hgj : g j = u := by
              simp only [g, hj_eq, le_refl, ↓reduceIte, Nat.sub_self, Walk.getVert_zero]
            rw [hgj] at hadj
            exact absurd hadj (G.loopless.irrefl u)
          · have hj_gt : ¬ j.1 ≤ P.length := by omega
            have hgj : g j = Q.walk.getVert (j.1 - P.length) := by
              simp only [g, hj_gt, ↓reduceIte]
            have hgj_tail : g j ∈ Q.tailVerts := by
              rw [hgj]; exact Q.getVert_mem_tailVerts (by omega) (by omega)
            have hfirst : g j = Q.firstVertex := by
              by_contra hne'
              exact Q.not_adj_root_of_ne_firstVertex hgj_tail hne' hadj
            rw [hgj, firstVertex_def] at hfirst
            have := Q.getVert_injOn (by omega) Q.length_pos hfirst
            left; omega
      · have hi_gt : ¬ i.1 ≤ P.length := by omega
        have hgi : g i = Q.walk.getVert (i.1 - P.length) := by simp only [g, hi_gt, ↓reduceIte]
        have hgi_tail : g i ∈ Q.tailVerts := by
          rw [hgi]; exact Q.getVert_mem_tailVerts (by omega) (by omega)
        have hj_ge : P.length ≤ j.1 := by
          by_contra hj_lt
          have hgj : g j = P.walk.getVert (P.length - j.1) := by
            simp only [g, show j.1 ≤ P.length by omega, ↓reduceIte]
          have hgj_P : g j ∈ P.tailVerts := by
            rw [hgj]; exact P.getVert_mem_tailVerts (by omega) (by omega)
          have hgj_out : g j ∉ insert u Q.tailVerts := by
            rintro (hu | hQ)
            · exact hgj_P.2 hu
            · exact Set.disjoint_left.mp hdisj hgj_P hQ
          exact Q.not_adj_tailVerts_outside hgi_tail hgj_out hadj
        have hgj : g j = Q.walk.getVert (j.1 - P.length) := by
          by_cases hj_eq : j.1 = P.length
          · simp only [g, hj_eq, le_refl, ↓reduceIte, Nat.sub_self, Walk.getVert_zero]
          · have hj_gt : ¬ j.1 ≤ P.length := by omega
            simp only [g, hj_gt, ↓reduceIte]
        rw [hgi, hgj] at hadj
        have hmem : Q.walk.getVert (j.1 - P.length) ∈
            G.neighborSet (Q.walk.getVert (i.1 - P.length)) := hadj
        by_cases hlast : i.1 - P.length < Q.length
        · rw [Q.neighborSet_getVert_eq (by omega) hlast] at hmem
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
          rcases hmem with h1 | h2
          · have := Q.getVert_injOn (by omega) (by omega) h1
            right; omega
          · have := Q.getVert_injOn (by omega) (by omega) h2
            left; omega
        · have heq : i.1 - P.length = Q.length := by omega
          rw [heq, Q.neighborSet_getVert_length_eq, Set.mem_singleton_iff] at hmem
          have := Q.getVert_injOn (by omega) (by omega) hmem
          right; omega
  · have hP_len : P.length = P.walk.length := P.length_def
    have hQ_len : Q.length = Q.walk.length := Q.length_def
    have hsucc : ∀ a b : Fin (P.length + Q.length + 1), a.1 + 1 = b.1 → G.Adj (g a) (g b) := by
      intro a b hab
      by_cases ha : a.1 < P.length
      · have ha_le : a.1 ≤ P.length := le_of_lt ha
        have hb_le : b.1 ≤ P.length := by omega
        simp only [g, ha_le, hb_le, ↓reduceIte]
        have hadj := P.walk.adj_getVert_succ (show P.length - b.1 < P.walk.length by omega)
        have hidx : P.length - b.1 + 1 = P.length - a.1 := by omega
        rw [hidx] at hadj
        exact hadj.symm
      · by_cases ha_eq : a.1 = P.length
        · have hb_gt : ¬ b.1 ≤ P.length := by omega
          simp only [g, ha_eq, le_refl, ↓reduceIte, Nat.sub_self, Walk.getVert_zero, hb_gt]
          have hidx : b.1 - P.length = 1 := by omega
          rw [hidx]
          exact Q.adj_firstVertex
        · have ha_gt : ¬ a.1 ≤ P.length := by omega
          have hb_gt : ¬ b.1 ≤ P.length := by omega
          simp only [g, ha_gt, hb_gt, ↓reduceIte]
          have hadj := Q.walk.adj_getVert_succ (show a.1 - P.length < Q.walk.length by omega)
          have hidx : a.1 - P.length + 1 = b.1 - P.length := by omega
          rwa [hidx] at hadj
    rintro (h | h)
    · exact hsucc i j h
    · exact (hsucc j i h).symm

/-- Transport a pure branch `P` of `G` at `u` along a graph isomorphism `e : G ≃g H`. -/
def mapIso {W : Type v} {H : SimpleGraph W} (e : G ≃g H) (P : PureBranch G u) :
    PureBranch H (e u) where
  leaf := e P.leaf
  walk := P.walk.map e.toHom
  isBranching := (isBranchingPoint_mapIso e u).mpr P.isBranching
  isLeaf := (isLeaf_mapIso e P.leaf).mpr P.isLeaf
  isPath := P.isPath.map e.injective
  deg_le_two := by
    intro w hw hne
    rw [Walk.support_map, List.mem_map] at hw
    rcases hw with ⟨x, hx, rfl⟩
    have hxne : x ≠ u := fun h => hne (congrArg e h)
    change (H.neighborSet (e x)).encard ≤ 2
    rw [encard_neighborSet_mapIso e x]
    exact P.deg_le_two x hx hxne

@[simp]
theorem mapIso_leaf {W : Type v} {H : SimpleGraph W} (e : G ≃g H) (P : PureBranch G u) :
    (P.mapIso e).leaf = e P.leaf := by
  rw [mapIso]

@[simp]
theorem mapIso_length {W : Type v} {H : SimpleGraph W} (e : G ≃g H) (P : PureBranch G u) :
    (P.mapIso e).length = P.length :=
  Walk.length_map e.toHom P.walk

@[simp]
theorem mapIso_branchType {W : Type v} {H : SimpleGraph W} (e : G ≃g H) (P : PureBranch G u) :
    (P.mapIso e).branchType = P.branchType := by
  simp only [branchType_def, mapIso_length]

@[simp]
theorem mapIso_tailVerts {W : Type v} {H : SimpleGraph W} (e : G ≃g H) (P : PureBranch G u) :
    (P.mapIso e).tailVerts = e '' P.tailVerts := by
  ext w
  simp only [mem_tailVerts_iff, mapIso, Walk.support_map, List.mem_map, Set.mem_image]
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hne⟩
    exact ⟨x, ⟨hx, fun h => hne (congrArg e h)⟩, rfl⟩
  · rintro ⟨x, ⟨hx, hne⟩, rfl⟩
    exact ⟨⟨x, hx, rfl⟩, fun h => hne (e.injective h)⟩

theorem mapIso_injective {W : Type v} {H : SimpleGraph W} (e : G ≃g H) :
    Function.Injective (mapIso e (u := u)) := by
  intro P Q h
  apply ext_of_support
  have hsupp : (P.mapIso e).walk.support = (Q.mapIso e).walk.support := by rw [h]
  simp only [mapIso, Walk.support_map] at hsupp
  exact List.map_injective_iff.mpr e.injective hsupp

theorem mapIso_surjective {W : Type v} {H : SimpleGraph W} (e : G ≃g H) :
    Function.Surjective (mapIso e (u := u)) := by
  intro Q
  let P : PureBranch G u :=
    { leaf := e.symm Q.leaf
      walk := (Q.walk.map e.symm.toHom).copy (e.symm_apply_apply u) rfl
      isBranching := (isBranchingPoint_mapIso e u).mp Q.isBranching
      isLeaf := (isLeaf_mapIso e.symm Q.leaf).mpr Q.isLeaf
      isPath := Walk.IsPath.mk' (by
        rw [Walk.support_copy]
        exact (Q.isPath.map (f := e.symm.toHom) e.symm.injective).support_nodup)
      deg_le_two := by
        intro w hw hne
        rw [Walk.support_copy, Walk.support_map, List.mem_map] at hw
        rcases hw with ⟨x, hx, rfl⟩
        have hxne : x ≠ e u := fun h => hne (by simp [h])
        change (G.neighborSet (e.symm x)).encard ≤ 2
        rw [encard_neighborSet_mapIso e.symm x]
        exact Q.deg_le_two x hx hxne }
  refine ⟨P, ext_of_support ?_⟩
  simp only [mapIso, P, Walk.support_map, Walk.support_copy, List.map_map]
  conv_rhs => rw [← List.map_id Q.walk.support]
  refine List.map_congr_left fun x _ => ?_
  exact e.apply_symm_apply x

end PureBranch

/-! ### Reduction moves and reducibility -/

/-- One reduction move at a branching point of `G` (Definitions 1.1 and 1.3),
yielding the induced subgraph on `S ⊆ V` with move parity `isOdd`. -/
inductive MoveStep {V : Type u} (G : SimpleGraph V) : Set V → Bool → Prop where
  /-- Move 1: given a pure branch `P` of type `1` and a pure branch `Q` of type `2`
  at a branching point `u`, remove all vertices outside `P ∪ Q`. -/
  | mix12 (u : V) (P Q : PureBranch G u)
      (hP : P.branchType = 1) (hQ : Q.branchType = 2) :
      MoveStep G (insert u (P.tailVerts ∪ Q.tailVerts)) false
  /-- Move 2: given `P₀` and a nonempty finite set `R` (with `P₀ ∉ R`) of all other pure
  branches of the same type `c ∈ {1, 2}` at a branching point `u`, remove all branches in `R`.
  The move is odd iff an odd number of removed branches have length `≡ 4 (mod 6)`
  (when `c = 1`) or `≡ 2 (mod 6)` (when `c = 2`). -/
  | sameType (u : V) (c : ℕ) (hc : c = 1 ∨ c = 2)
      (P₀ : PureBranch G u) (R : Finset (PureBranch G u))
      (hR : R.Nonempty) (hP₀ : P₀ ∉ R)
      (hP₀_type : P₀.branchType = c)
      (htype : ∀ P ∈ R, P.branchType = c)
      (hmax : ∀ P : PureBranch G u, P.branchType = c → P = P₀ ∨ P ∈ R) :
      MoveStep G (⋃ P ∈ R, P.tailVerts)ᶜ
        (decide (Odd (R.filter fun P =>
          if c = 1 then P.length % 6 = 4 else P.length % 6 = 2).card))
  /-- Move 3: given a nonempty finite set `R` of pure branches of type `0` at a branching
  point `u`, remove all vertices of these branches except `u`.
  The move is odd iff an odd number of these branches have length `≡ 3 (mod 6)`. -/
  | type0 (u : V) (R : Finset (PureBranch G u)) (hR : R.Nonempty)
      (htype : ∀ P ∈ R, P.branchType = 0) :
      MoveStep G (⋃ P ∈ R, P.tailVerts)ᶜ
        (decide (Odd (R.filter fun P => P.length % 6 = 3).card))

theorem MoveStep.mapIso {V : Type u} {W : Type v}
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {S : Set V} {isOdd : Bool} (hm : MoveStep G S isOdd) :
    MoveStep H (e '' S) isOdd := by
  classical
  cases hm with
  | mix12 u P Q hP hQ =>
    have hset : e '' insert u (P.tailVerts ∪ Q.tailVerts) =
        insert (e u) ((P.mapIso e).tailVerts ∪ (Q.mapIso e).tailVerts) := by
      simp only [Set.image_insert_eq, Set.image_union, PureBranch.mapIso_tailVerts]
    rw [hset]
    exact MoveStep.mix12 (e u) (P.mapIso e) (Q.mapIso e)
      (by simpa only [PureBranch.mapIso_branchType] using hP)
      (by simpa only [PureBranch.mapIso_branchType] using hQ)
  | sameType u c hc P₀ R hR hP₀ hP₀_type htype hmax =>
    let R' : Finset (PureBranch H (e u)) := R.image (PureBranch.mapIso e)
    have hR' : R'.Nonempty := hR.image _
    have hP₀' : P₀.mapIso e ∉ R' := by
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨P, hP, heq⟩
      exact hP₀ ((PureBranch.mapIso_injective e heq) ▸ hP)
    have htype' : ∀ Q ∈ R', Q.branchType = c := by
      intro Q hQ
      rcases Finset.mem_image.mp hQ with ⟨P, hP, rfl⟩
      simpa only [PureBranch.mapIso_branchType] using htype P hP
    have hmax' : ∀ Q : PureBranch H (e u), Q.branchType = c → Q = P₀.mapIso e ∨ Q ∈ R' := by
      intro Q hQc
      obtain ⟨P, rfl⟩ := PureBranch.mapIso_surjective e Q
      rw [PureBranch.mapIso_branchType] at hQc
      rcases hmax P hQc with rfl | hPR
      · exact Or.inl rfl
      · exact Or.inr (Finset.mem_image_of_mem _ hPR)
    have hset : e '' (⋃ P ∈ R, P.tailVerts)ᶜ = (⋃ Q ∈ R', Q.tailVerts)ᶜ := by
      ext w
      simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_iUnion, not_exists, R',
        Finset.mem_image]
      constructor
      · rintro ⟨x, hx, rfl⟩ Q ⟨P, hP, rfl⟩ hw
        rw [PureBranch.mapIso_tailVerts] at hw
        rcases hw with ⟨y, hy, hyx⟩
        exact hx P hP (e.injective hyx ▸ hy)
      · intro hw
        refine ⟨e.symm w, ?_, e.apply_symm_apply w⟩
        intro P hP hx
        apply hw (P.mapIso e) ⟨P, hP, rfl⟩
        rw [PureBranch.mapIso_tailVerts]
        exact ⟨e.symm w, hx, e.apply_symm_apply w⟩
    have hcard :
        (R'.filter fun Q => if c = 1 then Q.length % 6 = 4 else Q.length % 6 = 2).card =
        (R.filter fun P => if c = 1 then P.length % 6 = 4 else P.length % 6 = 2).card := by
      have hfilt :
          R'.filter (fun Q => if c = 1 then Q.length % 6 = 4 else Q.length % 6 = 2) =
          (R.filter (fun P => if c = 1 then P.length % 6 = 4 else P.length % 6 = 2)).image
            (PureBranch.mapIso e) := by
        ext Q
        simp only [R', Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨⟨P, hP, rfl⟩, hcond⟩
          exact ⟨P, ⟨hP, by simpa only [PureBranch.mapIso_length] using hcond⟩, rfl⟩
        · rintro ⟨P, ⟨hP, hcond⟩, rfl⟩
          exact ⟨⟨P, hP, rfl⟩, by simpa only [PureBranch.mapIso_length] using hcond⟩
      rw [hfilt, Finset.card_image_of_injective _ (PureBranch.mapIso_injective e)]
    rw [hset]
    have hstep := MoveStep.sameType (e u) c hc (P₀.mapIso e) R' hR' hP₀'
      (by simpa only [PureBranch.mapIso_branchType] using hP₀_type) htype' hmax'
    simpa only [hcard] using hstep
  | type0 u R hR htype =>
    let R' : Finset (PureBranch H (e u)) := R.image (PureBranch.mapIso e)
    have hR' : R'.Nonempty := hR.image _
    have htype' : ∀ Q ∈ R', Q.branchType = 0 := by
      intro Q hQ
      rcases Finset.mem_image.mp hQ with ⟨P, hP, rfl⟩
      simpa only [PureBranch.mapIso_branchType] using htype P hP
    have hset : e '' (⋃ P ∈ R, P.tailVerts)ᶜ = (⋃ Q ∈ R', Q.tailVerts)ᶜ := by
      ext w
      simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_iUnion, not_exists, R',
        Finset.mem_image]
      constructor
      · rintro ⟨x, hx, rfl⟩ Q ⟨P, hP, rfl⟩ hw
        rw [PureBranch.mapIso_tailVerts] at hw
        rcases hw with ⟨y, hy, hyx⟩
        exact hx P hP (e.injective hyx ▸ hy)
      · intro hw
        refine ⟨e.symm w, ?_, e.apply_symm_apply w⟩
        intro P hP hx
        apply hw (P.mapIso e) ⟨P, hP, rfl⟩
        rw [PureBranch.mapIso_tailVerts]
        exact ⟨e.symm w, hx, e.apply_symm_apply w⟩
    have hcard :
        (R'.filter fun Q => Q.length % 6 = 3).card =
        (R.filter fun P => P.length % 6 = 3).card := by
      have hfilt :
          R'.filter (fun Q => Q.length % 6 = 3) =
          (R.filter (fun P => P.length % 6 = 3)).image (PureBranch.mapIso e) := by
        ext Q
        simp only [R', Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨⟨P, hP, rfl⟩, hcond⟩
          exact ⟨P, ⟨hP, by simpa only [PureBranch.mapIso_length] using hcond⟩, rfl⟩
        · rintro ⟨P, ⟨hP, hcond⟩, rfl⟩
          exact ⟨⟨P, hP, rfl⟩, by simpa only [PureBranch.mapIso_length] using hcond⟩
      rw [hfilt, Finset.card_image_of_injective _ (PureBranch.mapIso_injective e)]
    rw [hset]
    have hstep := MoveStep.type0 (e u) R' hR' htype'
    simpa only [hcard] using hstep

/-- `ReducibleIn G H k` asserts that `G` can be reduced to a graph isomorphic to `H`
via a finite sequence of reduction moves containing exactly `k` odd moves
(Definitions 1.1 and 1.3). -/
inductive ReducibleIn :
    ∀ {V : Type u} {W : Type v}, SimpleGraph V → SimpleGraph W → ℕ → Prop
  | of_iso {V : Type u} {W : Type v} {G : SimpleGraph V} {H : SimpleGraph W} :
      Nonempty (G ≃g H) → ReducibleIn G H 0
  | step {V : Type u} {W : Type v} {G : SimpleGraph V} {H : SimpleGraph W}
      {S : Set V} {isOdd : Bool} {k : ℕ} :
      MoveStep G S isOdd →
      ReducibleIn (G.induce S) H k →
      ReducibleIn G H (k + if isOdd then 1 else 0)

/-- `Reducible G H` asserts that `G` can be reduced to a graph isomorphic to `H`
by some finite sequence of reduction moves. -/
def Reducible {V : Type u} {W : Type v} (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  ∃ k, ReducibleIn G H k

@[simp]
theorem reducible_iff {V : Type u} {W : Type v} (G : SimpleGraph V) (H : SimpleGraph W) :
    Reducible G H ↔ ∃ k, ReducibleIn G H k :=
  Iff.rfl

private def induceImageIso {V : Type u} {W : Type v}
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (S : Set V) :
    G.induce S ≃g H.induce (e '' S) where
  toEquiv :=
    { toFun := fun x => ⟨e x.1, x.1, x.2, rfl⟩
      invFun := fun y => ⟨e.symm y.1, by
        rcases y.2 with ⟨x, hx, hxy⟩
        have : e.symm y.1 = x := by rw [← hxy, e.symm_apply_apply]
        rwa [this]⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (e.apply_symm_apply y.1) }
  map_rel_iff' := by
    intro a b
    exact e.map_rel_iff

theorem ReducibleIn.refl {V : Type u} (G : SimpleGraph V) : ReducibleIn G G 0 :=
  ReducibleIn.of_iso ⟨SimpleGraph.Iso.refl⟩

theorem ReducibleIn.of_iso_left {V₁ : Type w} {V₂ : Type u} {W : Type v}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {H : SimpleGraph W} {k : ℕ}
    (e : G₁ ≃g G₂) (h : ReducibleIn G₂ H k) : ReducibleIn G₁ H k := by
  induction h generalizing V₁ with
  | of_iso hIso =>
    rcases hIso with ⟨e'⟩
    exact ReducibleIn.of_iso ⟨e.trans e'⟩
  | @step _ _ _ _ S isOdd _ hm _ ih =>
    have hm' : MoveStep G₁ (e.symm '' S) isOdd := hm.mapIso e.symm
    have heS : G₁.induce (e.symm '' S) ≃g _ := (induceImageIso e.symm S).symm
    exact ReducibleIn.step hm' (ih heS)

theorem ReducibleIn.of_iso_right {V : Type u} {W₁ : Type v} {W₂ : Type w}
    {G : SimpleGraph V} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} {k : ℕ}
    (h : ReducibleIn G H₁ k) (e : H₁ ≃g H₂) : ReducibleIn G H₂ k := by
  induction h with
  | of_iso hIso =>
    rcases hIso with ⟨e'⟩
    exact ReducibleIn.of_iso ⟨e'.trans e⟩
  | step hm _ ih =>
    exact ReducibleIn.step hm (ih e)

theorem ReducibleIn.trans {V₁ : Type u} {V₂ : Type v} {V₃ : Type w}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {G₃ : SimpleGraph V₃} {k₁ k₂ : ℕ}
    (h₁ : ReducibleIn G₁ G₂ k₁) (h₂ : ReducibleIn G₂ G₃ k₂) :
    ReducibleIn G₁ G₃ (k₁ + k₂) := by
  induction h₁ with
  | of_iso hIso =>
    rcases hIso with ⟨e⟩
    simpa only [Nat.zero_add] using h₂.of_iso_left e
  | @step _ _ _ _ _ isOdd k hm _ ih =>
    have hstep := ReducibleIn.step hm (ih h₂)
    have hadd : (k + if isOdd then 1 else 0) + k₂ = (k + k₂) + if isOdd then 1 else 0 := by omega
    rwa [hadd]

theorem Reducible.refl {V : Type u} (G : SimpleGraph V) : Reducible G G :=
  ⟨0, ReducibleIn.refl G⟩

theorem Reducible.of_iso {V : Type u} {W : Type v}
    {G : SimpleGraph V} {H : SimpleGraph W} (h : Nonempty (G ≃g H)) : Reducible G H :=
  ⟨0, ReducibleIn.of_iso h⟩

theorem Reducible.step {V : Type u} {W : Type v}
    {G : SimpleGraph V} {H : SimpleGraph W} {S : Set V} {isOdd : Bool}
    (hm : MoveStep G S isOdd) (h : Reducible (G.induce S) H) : Reducible G H := by
  rcases h with ⟨k, hk⟩
  exact ⟨k + if isOdd then 1 else 0, ReducibleIn.step hm hk⟩

theorem Reducible.of_iso_left {V₁ : Type w} {V₂ : Type u} {W : Type v}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {H : SimpleGraph W}
    (e : G₁ ≃g G₂) (h : Reducible G₂ H) : Reducible G₁ H := by
  rcases h with ⟨k, hk⟩
  exact ⟨k, hk.of_iso_left e⟩

theorem Reducible.of_iso_right {V : Type u} {W₁ : Type v} {W₂ : Type w}
    {G : SimpleGraph V} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    (h : Reducible G H₁) (e : H₁ ≃g H₂) : Reducible G H₂ := by
  rcases h with ⟨k, hk⟩
  exact ⟨k, hk.of_iso_right e⟩

theorem Reducible.trans {V₁ : Type u} {V₂ : Type v} {V₃ : Type w}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {G₃ : SimpleGraph V₃}
    (h₁ : Reducible G₁ G₂) (h₂ : Reducible G₂ G₃) : Reducible G₁ G₃ := by
  rcases h₁ with ⟨k₁, hk₁⟩
  rcases h₂ with ⟨k₂, hk₂⟩
  exact ⟨k₁ + k₂, hk₁.trans hk₂⟩

end

end Papers.arxiv_2604_10269
