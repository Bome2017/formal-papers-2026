module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Júlia Baligács, Václav Blažej, Jadwiga
   Czyżewska, Michał Pilipczuk, Evangelos Protopapas, "A coarse block-cut tree theorem",
   arXiv:2607.07111v1, https://arxiv.org/abs/2607.07111. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_07111.Prelim

import TauCeti.Combinatorics.SimpleGraph.Acyclic
import TauCeti.Combinatorics.SimpleGraph.Paths

/-!
# $\mathsf{BFS}$-Layering Trees and Layering Blocks

This module formalizes the construction of the $\mathsf{BFS}$-layering blocks and the
$\mathsf{BFS}$-layering tree from Section 3 of *A coarse block-cut tree theorem*
(`arXiv:2607.07111v1`), under standard Lean axioms:

1. **Rooted $\mathsf{BFS}$-layering**: `Papers.arxiv_2607_07111.vertexLayer`, connecting layer
   indices to `Papers.arxiv_2607_07111.bfsLayer` and establishing predecessor and edge-step
   properties.
2. **Blocks of the layering**: `Papers.arxiv_2607_07111.layerEquiv`,
   `Papers.arxiv_2607_07111.blockRel`, `Papers.arxiv_2607_07111.Block`,
   `Papers.arxiv_2607_07111.blockOf`, `Papers.arxiv_2607_07111.blockSupport`,
   `Papers.arxiv_2607_07111.blockLayer`, and `Papers.arxiv_2607_07111.rootBlock`.
3. **The $\mathsf{BFS}$-layering tree**: `Papers.arxiv_2607_07111.blockTree`,
   `Papers.arxiv_2607_07111.obs_parent_block`, `Papers.arxiv_2607_07111.parentBlock`,
   and `Papers.arxiv_2607_07111.blockTree_isTree`.
4. **Ancestors, descendants, and deep paths**:
   `Papers.arxiv_2607_07111.IsDescendantBlock`,
   `Papers.arxiv_2607_07111.obs_path_to_descendants`.
5. **Compact and wide blocks**: `Papers.arxiv_2607_07111.IsCompactBlock`,
   `Papers.arxiv_2607_07111.IsWideBlock`,
   `Papers.arxiv_2607_07111.isCompactBlock_rootBlock`.

## Source correspondence

Corresponds to `notes.tex` (Section 3, lines 10–52).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_07111

open SimpleGraph

/-! ### 1. Rooted $\mathsf{BFS}$-Layering -/

section RootedBfsLayering

variable {V : Type*}

/-- The $\mathsf{BFS}$ layer index `G.dist r v` of vertex `v` from root `r` in `G`. -/
noncomputable def vertexLayer (G : SimpleGraph V) (r v : V) : ℕ :=
  G.dist r v

/-- Definitional expansion of `vertexLayer`. -/
lemma vertexLayer_def (G : SimpleGraph V) (r v : V) :
    vertexLayer G r v = G.dist r v := rfl

/-- The root vertex `r` lies in layer `0`. -/
@[simp]
lemma vertexLayer_self (G : SimpleGraph V) (r : V) :
    vertexLayer G r r = 0 :=
  G.dist_self

/-- In a connected graph `G`, `v ∈ bfsLayer G {r} i` if and only if `vertexLayer G r v = i`. -/
theorem mem_bfsLayer_singleton_iff {G : SimpleGraph V} (hconn : G.Connected) {r v : V} {i : ℕ} :
    v ∈ bfsLayer G {r} i ↔ vertexLayer G r v = i := by
  rw [mem_bfsLayer_iff, edistToSet_def]
  simp only [Set.mem_singleton_iff, iInf_iInf_eq_left]
  rw [edist_comm, ← (hconn r v).coe_dist_eq_edist, Nat.cast_inj, vertexLayer_def]

private lemma vertexLayer_eq_of_mem_bfsLayer {G : SimpleGraph V} {r v : V} {i : ℕ}
    (hv : v ∈ bfsLayer G {r} i) : vertexLayer G r v = i := by
  rw [mem_bfsLayer_iff, edistToSet_def] at hv
  simp only [Set.mem_singleton_iff, iInf_iInf_eq_left] at hv
  have hreach : G.Reachable r v :=
    reachable_of_edist_ne_top (by rw [edist_comm, hv]; exact ENat.natCast_ne_top i)
  rw [edist_comm, ← hreach.coe_dist_eq_edist, Nat.cast_inj] at hv
  exact hv

private lemma mem_bfsLayer_of_vertexLayer_succ {G : SimpleGraph V} {r v : V} {i : ℕ}
    (hv : vertexLayer G r v = i + 1) : v ∈ bfsLayer G {r} (i + 1) := by
  rw [mem_bfsLayer_iff, edistToSet_def]
  simp only [Set.mem_singleton_iff, iInf_iInf_eq_left]
  have hne : G.dist r v ≠ 0 := by rw [vertexLayer_def] at hv; omega
  have hreach : G.Reachable r v := Reachable.of_dist_ne_zero hne
  rw [edist_comm, ← hreach.coe_dist_eq_edist, ← vertexLayer_def, hv]

/-- Every vertex `v` in layer `i + 1` has at least one neighbor `u` in layer `i`. -/
theorem exists_adj_pred_vertexLayer {G : SimpleGraph V} {r v : V} {i : ℕ}
    (hv : vertexLayer G r v = i + 1) : ∃ u, vertexLayer G r u = i ∧ G.Adj u v := by
  obtain ⟨u, hu, hvu⟩ := exists_adj_prev_bfsLayer (mem_bfsLayer_of_vertexLayer_succ hv)
  exact ⟨u, vertexLayer_eq_of_mem_bfsLayer hu, hvu.symm⟩

/-- Adjacent vertices in `G` lie in layers differing by at most `1`. -/
theorem vertexLayer_adj_abs_diff_le_one {G : SimpleGraph V} {r u v : V} (hadj : G.Adj u v) :
    vertexLayer G r u ≤ vertexLayer G r v + 1 ∧ vertexLayer G r v ≤ vertexLayer G r u + 1 := by
  simp only [vertexLayer_def]
  rcases hadj.diff_dist_adj (u := r) with h | h | h <;> omega

end RootedBfsLayering

/-! ### 2. Blocks of the $\mathsf{BFS}$-Layering -/

section Blocks

variable {V : Type*}

/-- Two vertices `u` and `v` are layer-`i` equivalent (`layerEquiv G r i u v`) if both lie in
layer `i` and are joined by a walk in `G` whose vertices all lie in layers `≥ i`. -/
def layerEquiv (G : SimpleGraph V) (r : V) (i : ℕ) (u v : V) : Prop :=
  vertexLayer G r u = i ∧ vertexLayer G r v = i ∧
    ∃ p : G.Walk u v, ∀ w ∈ p.support, i ≤ vertexLayer G r w

/-- Definitional expansion of `layerEquiv`. -/
lemma layerEquiv_def (G : SimpleGraph V) (r : V) (i : ℕ) (u v : V) :
    layerEquiv G r i u v = (vertexLayer G r u = i ∧ vertexLayer G r v = i ∧
      ∃ p : G.Walk u v, ∀ w ∈ p.support, i ≤ vertexLayer G r w) := rfl

/-- Characterization of `layerEquiv`. -/
@[simp, grind =]
lemma layerEquiv_iff {G : SimpleGraph V} {r : V} {i : ℕ} {u v : V} :
    layerEquiv G r i u v ↔ vertexLayer G r u = i ∧ vertexLayer G r v = i ∧
      ∃ p : G.Walk u v, ∀ w ∈ p.support, i ≤ vertexLayer G r w := Iff.rfl

private lemma layerEquiv_symm {G : SimpleGraph V} {r : V} {i : ℕ} {u v : V}
    (h : layerEquiv G r i u v) : layerEquiv G r i v u :=
  ⟨h.2.1, h.1, h.2.2.choose.reverse, fun w hw ↦
    h.2.2.choose_spec w (by rwa [Walk.support_reverse, List.mem_reverse] at hw)⟩

private lemma layerEquiv_trans {G : SimpleGraph V} {r : V} {i : ℕ} {u v w : V}
    (huv : layerEquiv G r i u v) (hvw : layerEquiv G r i v w) : layerEquiv G r i u w :=
  ⟨huv.1, hvw.2.1, huv.2.2.choose.append hvw.2.2.choose, fun z hz ↦
    ((Walk.mem_support_append_iff _ _).mp hz).elim
      (huv.2.2.choose_spec z) (hvw.2.2.choose_spec z)⟩

/-- Two vertices `u` and `v` belong to the same block (`blockRel G r u v`) if `layerEquiv G r i u v`
holds for some layer `i`. -/
def blockRel (G : SimpleGraph V) (r u v : V) : Prop :=
  ∃ i : ℕ, layerEquiv G r i u v

/-- Definitional expansion of `blockRel`. -/
lemma blockRel_def (G : SimpleGraph V) (r u v : V) :
    blockRel G r u v = (∃ i : ℕ, layerEquiv G r i u v) := rfl

/-- Characterization of `blockRel`. -/
@[simp, grind =]
lemma blockRel_iff {G : SimpleGraph V} {r u v : V} :
    blockRel G r u v ↔ ∃ i : ℕ, layerEquiv G r i u v := Iff.rfl

/-- `blockRel G r` is an equivalence relation on `V`. -/
theorem blockRel_equivalence (G : SimpleGraph V) (r : V) : Equivalence (blockRel G r) where
  refl v := ⟨vertexLayer G r v, rfl, rfl, Walk.nil, fun w hw ↦ by
    rw [Walk.support_nil, List.mem_singleton] at hw; rw [hw]⟩
  symm := fun ⟨i, hi⟩ ↦ ⟨i, layerEquiv_symm hi⟩
  trans := fun ⟨i, hi⟩ ⟨j, hj⟩ ↦ ⟨i, layerEquiv_trans hi ((hi.2.1.symm.trans hj.1) ▸ hj)⟩

/-- The setoid on `V` induced by `blockRel G r`. -/
def blockSetoid (G : SimpleGraph V) (r : V) : Setoid V :=
  ⟨blockRel G r, blockRel_equivalence G r⟩

/-- The type of blocks of the $\mathsf{BFS}$-layering of `G` from `r`. -/
def Block (G : SimpleGraph V) (r : V) : Type _ :=
  Quotient (blockSetoid G r)

/-- The block containing vertex `v`. -/
def blockOf (G : SimpleGraph V) (r : V) (v : V) : Block G r :=
  Quotient.mk (blockSetoid G r) v

/-- Definitional expansion of `blockOf`. -/
lemma blockOf_def (G : SimpleGraph V) (r : V) (v : V) :
    blockOf G r v = Quotient.mk (blockSetoid G r) v := rfl

/-- Equality of `blockOf G r u` and `blockOf G r v` is equivalent to `blockRel G r u v`. -/
@[simp, grind =]
lemma blockOf_eq_iff {G : SimpleGraph V} {r u v : V} :
    blockOf G r u = blockOf G r v ↔ blockRel G r u v :=
  Quotient.eq (r := blockSetoid G r)

/-- The set of vertices belonging to block `B`. -/
def blockSupport (G : SimpleGraph V) (r : V) (B : Block G r) : Set V :=
  {v : V | blockOf G r v = B}

/-- Definitional expansion of `blockSupport`. -/
lemma blockSupport_def (G : SimpleGraph V) (r : V) (B : Block G r) :
    blockSupport G r B = {v : V | blockOf G r v = B} := rfl

/-- Membership characterization of `blockSupport`. -/
@[simp, grind =]
lemma mem_blockSupport_iff {G : SimpleGraph V} {r : V} {B : Block G r} {v : V} :
    v ∈ blockSupport G r B ↔ blockOf G r v = B := Iff.rfl

/-- Every block `B` has nonempty vertex support. -/
theorem blockSupport_nonempty (G : SimpleGraph V) (r : V) (B : Block G r) :
    (blockSupport G r B).Nonempty :=
  Quotient.exists_rep B

/-- Distinct blocks have pairwise disjoint vertex supports. -/
theorem blockSupport_disjoint (G : SimpleGraph V) (r : V) :
    Pairwise fun B₁ B₂ ↦ Disjoint (blockSupport G r B₁) (blockSupport G r B₂) :=
  fun _ _ hne ↦ Set.disjoint_left.mpr fun _ hv₁ hv₂ ↦ hne (hv₁.symm.trans hv₂)

/-- The vertex supports of all blocks partition `Set.univ`. -/
theorem iUnion_blockSupport_eq_univ (G : SimpleGraph V) (r : V) :
    (⋃ B : Block G r, blockSupport G r B) = Set.univ :=
  Set.eq_univ_iff_forall.mpr fun v ↦ Set.mem_iUnion.mpr ⟨blockOf G r v, rfl⟩

/-- The $\mathsf{BFS}$ layer index shared by all vertices in block `B`. -/
noncomputable def blockLayer (G : SimpleGraph V) (r : V) : Block G r → ℕ :=
  Quotient.lift (s := blockSetoid G r) (vertexLayer G r)
    fun _ _ ⟨_, hu, hv, _⟩ ↦ hu.trans hv.symm

/-- Definitional expansion of `blockLayer`. -/
lemma blockLayer_def (G : SimpleGraph V) (r : V) (B : Block G r) :
    blockLayer G r B = Quotient.lift (s := blockSetoid G r) (vertexLayer G r)
      (fun _ _ ⟨_, hu, hv, _⟩ ↦ hu.trans hv.symm) B := rfl

private lemma blockOf_out {G : SimpleGraph V} {r : V} (B : Block G r) :
    blockOf G r B.out = B := Quotient.out_eq B

/-- The layer of `blockOf G r v` equals `vertexLayer G r v`. -/
@[simp, grind =]
lemma blockLayer_blockOf (G : SimpleGraph V) (r v : V) :
    blockLayer G r (blockOf G r v) = vertexLayer G r v := rfl

/-- Any vertex `v ∈ blockSupport G r B` lies in layer `blockLayer G r B`. -/
lemma vertexLayer_eq_of_mem_blockSupport {G : SimpleGraph V} {r : V} {B : Block G r} {v : V}
    (hv : v ∈ blockSupport G r B) : vertexLayer G r v = blockLayer G r B := by
  rw [← hv, blockLayer_blockOf]

/-- The root block `rootBlock G r = blockOf G r r` containing `r`. -/
def rootBlock (G : SimpleGraph V) (r : V) : Block G r :=
  blockOf G r r

/-- Definitional expansion of `rootBlock`. -/
lemma rootBlock_def (G : SimpleGraph V) (r : V) :
    rootBlock G r = blockOf G r r := rfl

/-- The root block lies in layer `0`. -/
@[simp, grind =]
lemma blockLayer_rootBlock (G : SimpleGraph V) (r : V) :
    blockLayer G r (rootBlock G r) = 0 :=
  vertexLayer_self G r

/-- In a connected graph `G`, any block in layer `0` equals `rootBlock G r`. -/
theorem eq_rootBlock_of_blockLayer_eq_zero {G : SimpleGraph V} (hconn : G.Connected) {r : V}
    {B : Block G r} (hB : blockLayer G r B = 0) : B = rootBlock G r := by
  obtain ⟨v, hv⟩ := Quotient.exists_rep B
  change blockOf G r v = B at hv
  rw [← hv, blockLayer_blockOf, vertexLayer_def, hconn.dist_eq_zero_iff] at hB
  subst hB
  exact hv.symm

end Blocks

/-! ### 3. The $\mathsf{BFS}$-Layering Tree -/

section BlockTree

variable {V : Type*}

/-- The $\mathsf{BFS}$-layering graph `blockTree G r` on `Block G r`, where two distinct blocks
are adjacent if some vertex of one is adjacent in `G` to some vertex of the other. -/
def blockTree (G : SimpleGraph V) (r : V) : SimpleGraph (Block G r) where
  Adj B₁ B₂ := B₁ ≠ B₂ ∧ ∃ u ∈ blockSupport G r B₁, ∃ v ∈ blockSupport G r B₂, G.Adj u v
  symm := { symm := fun _ _ ⟨hne, u, hu, v, hv, hadj⟩ ↦ ⟨hne.symm, v, hv, u, hu, hadj.symm⟩ }
  loopless := { irrefl := fun _ ⟨hne, _⟩ ↦ hne rfl }

/-- Definitional expansion of adjacency in `blockTree G r`. -/
lemma blockTree_adj_def (G : SimpleGraph V) (r : V) (B₁ B₂ : Block G r) :
    (blockTree G r).Adj B₁ B₂ =
      (B₁ ≠ B₂ ∧ ∃ u ∈ blockSupport G r B₁, ∃ v ∈ blockSupport G r B₂, G.Adj u v) := rfl

/-- Adjacency characterization in `blockTree G r`. -/
@[simp, grind =]
lemma blockTree_adj_iff {G : SimpleGraph V} {r : V} {B₁ B₂ : Block G r} :
    (blockTree G r).Adj B₁ B₂ ↔
      B₁ ≠ B₂ ∧ ∃ u ∈ blockSupport G r B₁, ∃ v ∈ blockSupport G r B₂, G.Adj u v := Iff.rfl

/-- Adjacent blocks in `blockTree G r` lie in consecutive layers. -/
lemma blockLayer_diff_eq_one_of_blockTree_adj {G : SimpleGraph V} {r : V}
    {B₁ B₂ : Block G r} (hadj : (blockTree G r).Adj B₁ B₂) :
    blockLayer G r B₁ + 1 = blockLayer G r B₂ ∨ blockLayer G r B₂ + 1 = blockLayer G r B₁ := by
  rcases hadj with ⟨hne, u, hu, v, hv, huv⟩
  have hdiff := vertexLayer_adj_abs_diff_le_one (r := r) huv
  rw [vertexLayer_eq_of_mem_blockSupport hu, vertexLayer_eq_of_mem_blockSupport hv] at hdiff
  by_cases heq : blockLayer G r B₁ = blockLayer G r B₂
  · exfalso
    apply hne
    rw [← hu, ← hv, blockOf_eq_iff]
    refine ⟨blockLayer G r B₁, vertexLayer_eq_of_mem_blockSupport hu,
      (vertexLayer_eq_of_mem_blockSupport hv).trans heq.symm, huv.toWalk, fun w hw ↦ ?_⟩
    simp only [Adj.toWalk, Walk.support_cons, Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact le_of_eq (vertexLayer_eq_of_mem_blockSupport hu).symm
    · exact le_of_eq ((vertexLayer_eq_of_mem_blockSupport hv).trans heq.symm).symm
  · omega

/-- Edges from a block of layer `i` (`0 < i`) to layer `i - 1` all lead to the same block of
layer `i - 1`. -/
theorem obs_parent_block {G : SimpleGraph V} {r u' v' u v : V} {i : ℕ}
    (hi : 0 < i) (hu' : u' ∈ bfsLayer G {r} (i - 1)) (hv' : v' ∈ bfsLayer G {r} (i - 1))
    (hu : u ∈ bfsLayer G {r} i) (hv : v ∈ bfsLayer G {r} i)
    (huu' : G.Adj u u') (hvv' : G.Adj v v') (hblk : blockOf G r u = blockOf G r v) :
    blockOf G r u' = blockOf G r v' := by
  have hlu : vertexLayer G r u = i := vertexLayer_eq_of_mem_bfsLayer hu
  have hlv : vertexLayer G r v = i := vertexLayer_eq_of_mem_bfsLayer hv
  have hlu' : vertexLayer G r u' = i - 1 := vertexLayer_eq_of_mem_bfsLayer hu'
  have hlv' : vertexLayer G r v' = i - 1 := vertexLayer_eq_of_mem_bfsLayer hv'
  obtain ⟨j, hj_u, _, p, hp⟩ := blockOf_eq_iff.mp hblk
  have hij : j = i := hj_u.symm.trans hlu
  subst hij
  rw [blockOf_eq_iff]
  refine ⟨j - 1, hlu', hlv', Walk.cons huu'.symm (p.concat hvv'), fun w hw ↦ ?_⟩
  rw [Walk.support_cons, List.mem_cons, Walk.support_concat, List.mem_append,
    List.mem_singleton] at hw
  rcases hw with rfl | hw | rfl
  · exact le_of_eq hlu'.symm
  · exact (Nat.sub_le j 1).trans (hp w hw)
  · exact le_of_eq hlv'.symm

/-- The parent block `parentBlock G hconn r B` of a block `B` in `blockTree G r` (sending
`rootBlock G r` to itself and every non-root block of layer `i + 1` to its unique neighbor in
layer `i`). -/
noncomputable def parentBlock (G : SimpleGraph V) (hconn : G.Connected) (r : V)
    (B : Block G r) : Block G r :=
  if h : blockLayer G r B = 0 then rootBlock G r
  else
    let i := blockLayer G r B - 1
    have hlayer : B.out ∈ bfsLayer G {r} (i + 1) := by
      rw [mem_bfsLayer_singleton_iff hconn, ← blockLayer_blockOf, blockOf_out]
      omega
    blockOf G r (Classical.choose (exists_adj_prev_bfsLayer hlayer))

private lemma parentBlock_spec {G : SimpleGraph V} (hconn : G.Connected) (r : V)
    {B : Block G r} (hpos : 0 < blockLayer G r B) :
    blockLayer G r (parentBlock G hconn r B) = blockLayer G r B - 1 ∧
      (blockTree G r).Adj B (parentBlock G hconn r B) := by
  have hne : blockLayer G r B ≠ 0 := Nat.ne_of_gt hpos
  have hout : blockOf G r B.out = B := blockOf_out B
  have hlayer : B.out ∈ bfsLayer G {r} ((blockLayer G r B - 1) + 1) := by
    rw [mem_bfsLayer_singleton_iff hconn, ← blockLayer_blockOf, hout]
    omega
  set u := Classical.choose (exists_adj_prev_bfsLayer hlayer)
  obtain ⟨hu_bfs, hu_adj⟩ := Classical.choose_spec (exists_adj_prev_bfsLayer hlayer)
  have hu_layer : vertexLayer G r u = blockLayer G r B - 1 :=
    (mem_bfsLayer_singleton_iff hconn).mp hu_bfs
  have hpar : parentBlock G hconn r B = blockOf G r u := by
    simp only [parentBlock, hne, ↓reduceDIte]
    rfl
  rw [hpar]
  refine ⟨by rw [blockLayer_blockOf, hu_layer], ?_, B.out, hout, u, rfl, hu_adj⟩
  intro heq
  have hl1 : blockLayer G r B = blockLayer G r (blockOf G r u) := congrArg (blockLayer G r) heq
  rw [blockLayer_blockOf, hu_layer] at hl1
  omega

/-- The parent block of `rootBlock G r` is `rootBlock G r`. -/
@[simp]
lemma parentBlock_rootBlock (G : SimpleGraph V) (hconn : G.Connected) (r : V) :
    parentBlock G hconn r (rootBlock G r) = rootBlock G r := by
  simp [parentBlock]

/-- For a non-root block `B`, `blockLayer G r (parentBlock G hconn r B) = blockLayer G r B - 1`. -/
lemma blockLayer_parentBlock {G : SimpleGraph V} (hconn : G.Connected) {r : V} {B : Block G r}
    (hB : B ≠ rootBlock G r) :
    blockLayer G r (parentBlock G hconn r B) = blockLayer G r B - 1 := by
  have hpos : 0 < blockLayer G r B :=
    Nat.pos_of_ne_zero fun h0 ↦ hB (eq_rootBlock_of_blockLayer_eq_zero hconn h0)
  exact (parentBlock_spec hconn r hpos).1

/-- Every non-root block `B` is adjacent in `blockTree G r` to `parentBlock G hconn r B`. -/
lemma adj_parentBlock {G : SimpleGraph V} (hconn : G.Connected) {r : V} {B : Block G r}
    (hB : B ≠ rootBlock G r) :
    (blockTree G r).Adj B (parentBlock G hconn r B) := by
  have hpos : 0 < blockLayer G r B :=
    Nat.pos_of_ne_zero fun h0 ↦ hB (eq_rootBlock_of_blockLayer_eq_zero hconn h0)
  exact (parentBlock_spec hconn r hpos).2

/-- Uniqueness of `parentBlock`: any neighbor `B'` of `B` in the preceding layer equals
`parentBlock G hconn r B`. -/
lemma parentBlock_eq_of_adj {G : SimpleGraph V} (hconn : G.Connected) {r : V}
    {B B' : Block G r} (hadj : (blockTree G r).Adj B B')
    (hlayer : blockLayer G r B' + 1 = blockLayer G r B) :
    parentBlock G hconn r B = B' := by
  have hpos : 0 < blockLayer G r B := by omega
  obtain ⟨hpar_layer, hpar_adj⟩ := parentBlock_spec hconn r hpos
  rcases hpar_adj with ⟨_, u, hu, u', hu', huu'⟩
  rcases hadj with ⟨_, v, hv, v', hv', hvv'⟩
  have hi : 0 < blockLayer G r B := hpos
  have hu_bfs : u ∈ bfsLayer G {r} (blockLayer G r B) :=
    (mem_bfsLayer_singleton_iff hconn).mpr (vertexLayer_eq_of_mem_blockSupport hu)
  have hv_bfs : v ∈ bfsLayer G {r} (blockLayer G r B) :=
    (mem_bfsLayer_singleton_iff hconn).mpr (vertexLayer_eq_of_mem_blockSupport hv)
  have hu'_bfs : u' ∈ bfsLayer G {r} (blockLayer G r B - 1) :=
    (mem_bfsLayer_singleton_iff hconn).mpr
      ((vertexLayer_eq_of_mem_blockSupport hu').trans hpar_layer)
  have hv'_bfs : v' ∈ bfsLayer G {r} (blockLayer G r B - 1) :=
    (mem_bfsLayer_singleton_iff hconn).mpr
      ((vertexLayer_eq_of_mem_blockSupport hv').trans (by omega))
  have hblk : blockOf G r u = blockOf G r v := hu.trans hv.symm
  have heq : blockOf G r u' = blockOf G r v' :=
    obs_parent_block hi hu'_bfs hv'_bfs hu_bfs hv_bfs huu' hvv' hblk
  exact hu'.symm.trans (heq.trans hv')

/-- Adjacency in `blockTree G r` holds between `B₁` and `B₂` if and only if one is the
`parentBlock` of the other (with the child distinct from `rootBlock G r`). -/
theorem blockTree_adj_iff_parent {G : SimpleGraph V} (hconn : G.Connected) {r : V}
    {B₁ B₂ : Block G r} :
    (blockTree G r).Adj B₁ B₂ ↔
      (B₁ ≠ rootBlock G r ∧ parentBlock G hconn r B₁ = B₂) ∨
        (B₂ ≠ rootBlock G r ∧ parentBlock G hconn r B₂ = B₁) := by
  constructor
  · intro hadj
    rcases blockLayer_diff_eq_one_of_blockTree_adj hadj with h12 | h21
    · right
      refine ⟨fun hroot ↦ ?_, parentBlock_eq_of_adj hconn hadj.symm h12⟩
      rw [hroot, blockLayer_rootBlock] at h12
      omega
    · left
      refine ⟨fun hroot ↦ ?_, parentBlock_eq_of_adj hconn hadj h21⟩
      rw [hroot, blockLayer_rootBlock] at h21
      omega
  · rintro (⟨hne, rfl⟩ | ⟨hne, rfl⟩)
    · have hpos : 0 < blockLayer G r B₁ :=
        Nat.pos_of_ne_zero fun h0 ↦ hne (eq_rootBlock_of_blockLayer_eq_zero hconn h0)
      exact (parentBlock_spec hconn r hpos).2
    · have hpos : 0 < blockLayer G r B₂ :=
        Nat.pos_of_ne_zero fun h0 ↦ hne (eq_rootBlock_of_blockLayer_eq_zero hconn h0)
      exact (parentBlock_spec hconn r hpos).2.symm

/-- For any connected graph `G`, `blockTree G r` is a tree. -/
theorem blockTree_isTree (G : SimpleGraph V) (hconn : G.Connected) (r : V) :
    (blockTree G r).IsTree := by
  refine ⟨?_, ?_⟩
  · have hreach_root : ∀ n : ℕ, ∀ B : Block G r, blockLayer G r B = n →
        (blockTree G r).Reachable B (rootBlock G r) := by
      intro n
      induction n with
      | zero =>
        intro B hB
        rw [eq_rootBlock_of_blockLayer_eq_zero hconn hB]
      | succ k ih =>
        intro B hB
        have hpos : 0 < blockLayer G r B := by omega
        obtain ⟨hpar_layer, hpar_adj⟩ := parentBlock_spec hconn r hpos
        exact hpar_adj.reachable.trans (ih (parentBlock G hconn r B) (by omega))
    refine (connected_iff _).mpr ⟨fun B₁ B₂ ↦ ?_, ⟨rootBlock G r⟩⟩
    exact (hreach_root _ B₁ rfl).trans (hreach_root _ B₂ rfl).symm
  · refine SimpleGraph.isAcyclic_of_forall_adj_le_eq (blockLayer G r) fun B B₁ B₂ h₁ h₂ hl₁ hl₂ ↦ ?_
    rcases (blockTree_adj_iff_parent hconn).mp h₁ with ⟨_, rfl⟩ | ⟨hne₁, rfl⟩
    · rcases (blockTree_adj_iff_parent hconn).mp h₂ with ⟨_, rfl⟩ | ⟨hne₂, rfl⟩
      · rfl
      · have := blockLayer_parentBlock hconn hne₂
        have hpos : 0 < blockLayer G r B₂ :=
          Nat.pos_of_ne_zero fun h0 ↦ hne₂ (eq_rootBlock_of_blockLayer_eq_zero hconn h0)
        omega
    · have := blockLayer_parentBlock hconn hne₁
      have hpos : 0 < blockLayer G r B₁ :=
        Nat.pos_of_ne_zero fun h0 ↦ hne₁ (eq_rootBlock_of_blockLayer_eq_zero hconn h0)
      omega

end BlockTree

/-! ### 4. Ancestors, Descendants, and Deep Paths -/

section Descendants

variable {V : Type*}

/-- `B` is an ancestor of `B'` in `blockTree G r` (`IsDescendantBlock G hconn r B B'`) if `B`
lies on the unique `B'`-`rootBlock G r` path in `blockTree G r`. -/
def IsDescendantBlock (G : SimpleGraph V) (hconn : G.Connected) (r : V)
    (B B' : Block G r) : Prop :=
  B ∈ ((blockTree_isTree G hconn r).existsUnique_path B' (rootBlock G r)).choose.support

/-- Definitional expansion of `IsDescendantBlock`. -/
lemma isDescendantBlock_def (G : SimpleGraph V) (hconn : G.Connected) (r : V)
    (B B' : Block G r) :
    IsDescendantBlock G hconn r B B' =
      (B ∈ ((blockTree_isTree G hconn r).existsUnique_path B' (rootBlock G r)).choose.support) :=
  rfl

/-- Characterization of `IsDescendantBlock` via existence of a path to `rootBlock G r`. -/
@[simp, grind =]
lemma isDescendantBlock_iff {G : SimpleGraph V} (hconn : G.Connected) {r : V}
    {B B' : Block G r} :
    IsDescendantBlock G hconn r B B' ↔
      ∃ p : (blockTree G r).Walk B' (rootBlock G r), p.IsPath ∧ B ∈ p.support := by
  have hspec := ((blockTree_isTree G hconn r).existsUnique_path B' (rootBlock G r)).choose_spec
  refine ⟨fun h ↦ ⟨_, hspec.1, h⟩, fun ⟨q, hq, hmem⟩ ↦ ?_⟩
  rw [isDescendantBlock_def, ← hspec.2 q hq]
  exact hmem

private noncomputable def rootWalk (G : SimpleGraph V) (hconn : G.Connected) (r : V) :
    ∀ n : ℕ, ∀ B' : Block G r, blockLayer G r B' = n →
      (blockTree G r).Walk B' (rootBlock G r)
  | 0, B', hn =>
    Walk.nil.copy rfl (eq_rootBlock_of_blockLayer_eq_zero hconn hn)
  | k + 1, B', hn =>
    have hpos : 0 < blockLayer G r B' := by omega
    have hpar := parentBlock_spec hconn r hpos
    Walk.cons hpar.2 (rootWalk G hconn r k (parentBlock G hconn r B') (by omega))

private lemma blockLayer_le_of_mem_rootWalk {G : SimpleGraph V} (hconn : G.Connected) (r : V) :
    ∀ (n : ℕ) (B' : Block G r) (hn : blockLayer G r B' = n) {w : Block G r},
      w ∈ (rootWalk G hconn r n B' hn).support → blockLayer G r w ≤ n
  | 0, B', hn, w, hw => by
    simp only [rootWalk, Walk.support_copy, Walk.support_nil, List.mem_singleton] at hw
    rw [hw, hn]
  | k + 1, B', hn, w, hw => by
    simp only [rootWalk, Walk.support_cons, List.mem_cons] at hw
    rcases hw with rfl | hw
    · exact le_of_eq hn
    · exact (blockLayer_le_of_mem_rootWalk hconn r k _ _ hw).trans (Nat.le_succ k)

private lemma rootWalk_isPath {G : SimpleGraph V} (hconn : G.Connected) (r : V) :
    ∀ (n : ℕ) (B' : Block G r) (hn : blockLayer G r B' = n),
      (rootWalk G hconn r n B' hn).IsPath
  | 0, B', hn => by
    simp only [rootWalk, Walk.isPath_copy]
    exact Walk.IsPath.nil
  | k + 1, B', hn => by
    simp only [rootWalk, Walk.cons_isPath_iff]
    refine ⟨rootWalk_isPath hconn r k _ _, fun hmem ↦ ?_⟩
    have hle := blockLayer_le_of_mem_rootWalk hconn r k _ _ hmem
    omega

private lemma mem_rootWalk_iff_iterate {G : SimpleGraph V} (hconn : G.Connected) (r : V) :
    ∀ (n : ℕ) (B' B : Block G r) (hn : blockLayer G r B' = n),
      B ∈ (rootWalk G hconn r n B' hn).support ↔
        ∃ k ≤ n, (parentBlock G hconn r)^[k] B' = B
  | 0, B', B, hn => by
    simp only [rootWalk, Walk.support_copy, Walk.support_nil, List.mem_singleton,
      Nat.le_zero, exists_eq_left, Function.iterate_zero, id_eq, eq_comm]
  | k + 1, B', B, hn => by
    simp only [rootWalk, Walk.support_cons, List.mem_cons]
    rw [mem_rootWalk_iff_iterate hconn r k (parentBlock G hconn r B') B _]
    constructor
    · rintro (rfl | ⟨m, hm, hiter⟩)
      · exact ⟨0, Nat.zero_le _, rfl⟩
      · exact ⟨m + 1, Nat.succ_le_succ hm, by rw [Function.iterate_succ_apply, hiter]⟩
    · rintro ⟨_ | m, hm, hiter⟩
      · exact Or.inl hiter.symm
      · rw [Function.iterate_succ_apply] at hiter
        exact Or.inr ⟨m, Nat.succ_le_succ_iff.mp hm, hiter⟩

private lemma iterate_parentBlock_eq_rootBlock {G : SimpleGraph V} (hconn : G.Connected) (r : V) :
    ∀ (n : ℕ) (B' : Block G r), blockLayer G r B' = n →
      (parentBlock G hconn r)^[n] B' = rootBlock G r
  | 0, B', hn => eq_rootBlock_of_blockLayer_eq_zero hconn hn
  | k + 1, B', hn => by
    rw [Function.iterate_succ_apply]
    have hpos : 0 < blockLayer G r B' := by omega
    exact iterate_parentBlock_eq_rootBlock hconn r k _
      (by rw [(parentBlock_spec hconn r hpos).1, hn]; rfl)

/-- `IsDescendantBlock G hconn r B B'` holds if and only if `B` is an iterated `parentBlock`
of `B'`. -/
theorem isDescendantBlock_iff_iterate_parentBlock {G : SimpleGraph V} (hconn : G.Connected)
    {r : V} {B B' : Block G r} :
    IsDescendantBlock G hconn r B B' ↔ ∃ k : ℕ, (parentBlock G hconn r)^[k] B' = B := by
  rw [isDescendantBlock_iff]
  have hp := rootWalk_isPath hconn r (blockLayer G r B') B' rfl
  constructor
  · rintro ⟨q, hq, hmem⟩
    obtain ⟨_, _, huniq⟩ := (blockTree_isTree G hconn r).existsUnique_path B' (rootBlock G r)
    have heq : q = rootWalk G hconn r (blockLayer G r B') B' rfl :=
      (huniq q hq).trans (huniq _ hp).symm
    rw [heq, mem_rootWalk_iff_iterate] at hmem
    obtain ⟨k, _, hk⟩ := hmem
    exact ⟨k, hk⟩
  · rintro ⟨k, rfl⟩
    refine ⟨rootWalk G hconn r (blockLayer G r B') B' rfl, hp,
      (mem_rootWalk_iff_iterate hconn r _ _ _ rfl).mpr ?_⟩
    by_cases hk : k ≤ blockLayer G r B'
    · exact ⟨k, hk, rfl⟩
    · refine ⟨blockLayer G r B', le_rfl, ?_⟩
      obtain ⟨m, rfl⟩ : ∃ m, k = m + blockLayer G r B' := ⟨k - blockLayer G r B', by omega⟩
      rw [Function.iterate_add_apply, iterate_parentBlock_eq_rootBlock hconn r _ B' rfl]
      clear hp hk
      induction m with
      | zero => rfl
      | succ m ih => rw [Function.iterate_succ_apply', ← ih, parentBlock_rootBlock]

/-- Reflexivity of `IsDescendantBlock`. -/
lemma IsDescendantBlock.refl {G : SimpleGraph V} (hconn : G.Connected) (r : V) (B : Block G r) :
    IsDescendantBlock G hconn r B B :=
  (isDescendantBlock_iff_iterate_parentBlock hconn).mpr ⟨0, rfl⟩

/-- Transitivity of `IsDescendantBlock`. -/
lemma IsDescendantBlock.trans {G : SimpleGraph V} (hconn : G.Connected) {r : V}
    {B₁ B₂ B₃ : Block G r} (h₁₂ : IsDescendantBlock G hconn r B₁ B₂)
    (h₂₃ : IsDescendantBlock G hconn r B₂ B₃) :
    IsDescendantBlock G hconn r B₁ B₃ := by
  obtain ⟨k₁, rfl⟩ := (isDescendantBlock_iff_iterate_parentBlock hconn).mp h₁₂
  obtain ⟨k₂, rfl⟩ := (isDescendantBlock_iff_iterate_parentBlock hconn).mp h₂₃
  exact (isDescendantBlock_iff_iterate_parentBlock hconn).mpr
    ⟨k₁ + k₂, Function.iterate_add_apply _ k₁ k₂ B₃⟩

/-- If `B` is an ancestor of `B'`, then `blockLayer G r B ≤ blockLayer G r B'`. -/
lemma IsDescendantBlock.blockLayer_le {G : SimpleGraph V} (hconn : G.Connected) {r : V}
    {B B' : Block G r} (h : IsDescendantBlock G hconn r B B') :
    blockLayer G r B ≤ blockLayer G r B' := by
  obtain ⟨k, rfl⟩ := (isDescendantBlock_iff_iterate_parentBlock hconn).mp h
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    have ih' := ih ((isDescendantBlock_iff_iterate_parentBlock hconn).mpr ⟨k, rfl⟩)
    rw [Function.iterate_succ_apply']
    by_cases hroot : (parentBlock G hconn r)^[k] B' = rootBlock G r
    · rw [hroot, parentBlock_rootBlock, blockLayer_rootBlock]
      exact Nat.zero_le _
    · rw [blockLayer_parentBlock hconn hroot]
      exact (Nat.sub_le _ 1).trans ih'

/-- If `B` is an ancestor of `B'` in `blockTree G r` with `i = blockLayer G r B`, then any
`u ∈ blockSupport G r B` and `v ∈ blockSupport G r B'` are joined by a path in `G` whose
vertices all lie in layers `≥ i`. -/
theorem obs_path_to_descendants {G : SimpleGraph V} (hconn : G.Connected) {r : V}
    {B B' : Block G r} (hdesc : IsDescendantBlock G hconn r B B')
    {u v : V} (hu : u ∈ blockSupport G r B) (hv : v ∈ blockSupport G r B') :
    ∃ p : G.Walk u v, p.IsPath ∧ ∀ w ∈ p.support, blockLayer G r B ≤ vertexLayer G r w := by
  classical
  obtain ⟨k, hk⟩ := (isDescendantBlock_iff_iterate_parentBlock hconn).mp hdesc
  suffices hwalk : ∀ (m : ℕ) (B'' : Block G r) (v : V),
      (parentBlock G hconn r)^[m] B'' = B → v ∈ blockSupport G r B'' →
      ∃ p : G.Walk u v, ∀ w ∈ p.support, blockLayer G r B ≤ vertexLayer G r w by
    obtain ⟨p, hp⟩ := hwalk k B' v hk hv
    exact ⟨p.bypass, p.bypass_isPath, fun w hw ↦ hp w (p.support_bypass_subset_support hw)⟩
  intro m
  induction m with
  | zero =>
    intro B'' v hm hv'
    change B'' = B at hm
    rcases hm with rfl
    have hblk : blockOf G r u = blockOf G r v := hu.trans hv'.symm
    obtain ⟨j, hj_u, _, p, hp⟩ := blockOf_eq_iff.mp hblk
    have hij : j = blockLayer G r B'' := hj_u.symm.trans (vertexLayer_eq_of_mem_blockSupport hu)
    exact ⟨p, hij ▸ hp⟩
  | succ m ih =>
    intro B'' v hm hv'
    rw [Function.iterate_succ_apply] at hm
    by_cases hroot : B'' = rootBlock G r
    · rcases hroot with rfl
      rw [parentBlock_rootBlock] at hm
      exact ih (rootBlock G r) v hm hv'
    · have hpos : 0 < blockLayer G r B'' :=
        Nat.pos_of_ne_zero fun h0 ↦ hroot (eq_rootBlock_of_blockLayer_eq_zero hconn h0)
      have hlv : vertexLayer G r v = (blockLayer G r B'' - 1) + 1 := by
        rw [vertexLayer_eq_of_mem_blockSupport hv']
        omega
      obtain ⟨v', hlv', hadj⟩ := exists_adj_pred_vertexLayer hlv
      have hadj_blk : (blockTree G r).Adj B'' (blockOf G r v') := by
        refine ⟨fun heq ↦ ?_, v, hv', v', rfl, hadj.symm⟩
        have hl_eq : blockLayer G r B'' = blockLayer G r (blockOf G r v') :=
          congrArg (blockLayer G r) heq
        rw [blockLayer_blockOf, hlv'] at hl_eq
        omega
      have hpar_eq : parentBlock G hconn r B'' = blockOf G r v' :=
        parentBlock_eq_of_adj hconn hadj_blk (by rw [blockLayer_blockOf, hlv']; omega)
      have hv'_mem : v' ∈ blockSupport G r (parentBlock G hconn r B'') := hpar_eq.symm
      obtain ⟨p, hp⟩ := ih (parentBlock G hconn r B'') v' hm hv'_mem
      have hdesc_par : IsDescendantBlock G hconn r B (parentBlock G hconn r B'') :=
        (isDescendantBlock_iff_iterate_parentBlock hconn).mpr ⟨m, hm⟩
      have hle_par : blockLayer G r B ≤ blockLayer G r (parentBlock G hconn r B'') :=
        hdesc_par.blockLayer_le hconn
      refine ⟨p.concat hadj, fun w hw ↦ ?_⟩
      rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hw
      rcases hw with hw | rfl
      · exact hp w hw
      · rw [hlv, blockLayer_parentBlock hconn hroot] at *
        omega

end Descendants

/-! ### 5. Compact and Wide Blocks -/

section CompactAndWide

variable {V : Type*}

/-- A block `B` is `d`-compact (`IsCompactBlock G r d B`) if its vertex support has extended
weak diameter at most `d` in `G`. -/
def IsCompactBlock (G : SimpleGraph V) (r : V) (d : ℕ) (B : Block G r) : Prop :=
  weakEdiam G (blockSupport G r B) ≤ d

/-- Definitional expansion of `IsCompactBlock`. -/
lemma isCompactBlock_def (G : SimpleGraph V) (r : V) (d : ℕ) (B : Block G r) :
    IsCompactBlock G r d B = (weakEdiam G (blockSupport G r B) ≤ d) := rfl

/-- Characterization of `IsCompactBlock`. -/
@[simp, grind =]
lemma isCompactBlock_iff {G : SimpleGraph V} {r : V} {d : ℕ} {B : Block G r} :
    IsCompactBlock G r d B ↔ weakEdiam G (blockSupport G r B) ≤ d := Iff.rfl

/-- A block `B` is `d`-wide (`IsWideBlock G r d B`) if it is not `d`-compact. -/
def IsWideBlock (G : SimpleGraph V) (r : V) (d : ℕ) (B : Block G r) : Prop :=
  ¬ IsCompactBlock G r d B

/-- Definitional expansion of `IsWideBlock`. -/
lemma isWideBlock_def (G : SimpleGraph V) (r : V) (d : ℕ) (B : Block G r) :
    IsWideBlock G r d B = ¬ IsCompactBlock G r d B := rfl

/-- Characterization of `IsWideBlock`. -/
@[simp, grind =]
lemma isWideBlock_iff {G : SimpleGraph V} {r : V} {d : ℕ} {B : Block G r} :
    IsWideBlock G r d B ↔ ¬ IsCompactBlock G r d B := Iff.rfl

/-- A block `B` is `d`-wide if and only if some two vertices in `blockSupport G r B` have
extended distance strictly greater than `d`. -/
theorem isWideBlock_iff_exists_edist_gt {G : SimpleGraph V} {r : V} {d : ℕ}
    {B : Block G r} :
    IsWideBlock G r d B ↔
      ∃ u ∈ blockSupport G r B, ∃ v ∈ blockSupport G r B, (d : ℕ∞) < G.edist u v := by
  simp only [isWideBlock_iff, isCompactBlock_iff, weakEdiam_le_iff]
  push Not
  rfl

/-- In a connected graph `G`, a block `B` is `d`-wide if and only if some two vertices in
`blockSupport G r B` have distance strictly greater than `d`. -/
theorem isWideBlock_iff_exists_dist_gt {G : SimpleGraph V} (hconn : G.Connected) {r : V}
    {d : ℕ} {B : Block G r} :
    IsWideBlock G r d B ↔
      ∃ u ∈ blockSupport G r B, ∃ v ∈ blockSupport G r B, d < G.dist u v := by
  rw [isWideBlock_iff_exists_edist_gt]
  refine exists_congr fun u ↦ and_congr_right fun _ ↦ exists_congr fun v ↦
    and_congr_right fun _ ↦ ?_
  rw [← (hconn u v).coe_dist_eq_edist, Nat.cast_lt]

/-- In a connected graph `G`, `blockSupport G r (rootBlock G r) = {r}`. -/
@[simp]
lemma blockSupport_rootBlock (G : SimpleGraph V) (hconn : G.Connected) (r : V) :
    blockSupport G r (rootBlock G r) = {r} := by
  ext v
  simp only [mem_blockSupport_iff, Set.mem_singleton_iff]
  constructor
  · intro hv
    have hl : vertexLayer G r v = 0 := by
      rw [← blockLayer_blockOf, hv, blockLayer_rootBlock]
    exact (hconn.dist_eq_zero_iff.mp hl).symm
  · rintro rfl
    rfl

/-- In a connected graph `G`, `rootBlock G r` is `d`-compact for every `d : ℕ`. -/
theorem isCompactBlock_rootBlock (G : SimpleGraph V) (hconn : G.Connected) (r : V) (d : ℕ) :
    IsCompactBlock G r d (rootBlock G r) := by
  rw [isCompactBlock_iff, blockSupport_rootBlock G hconn r, weakEdiam_singleton]
  exact Nat.cast_le.mpr (Nat.zero_le d)

end CompactAndWide

end Papers.arxiv_2607_07111
