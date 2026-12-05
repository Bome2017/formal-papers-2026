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

public import Papers.arxiv_2607_07111.CoarseDecomp
public import Papers.arxiv_2607_07111.Dual

import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Tactic.FinCases

/-!
# Coarse Block-Cut Tree Theorem and Dual Formulation

This module completes the formalization of *A coarse block-cut tree theorem*
(`arXiv:2607.07111v1`), proving `thm_block_cut_tree`, `cor_block_cut_tree_dual`, and finite
graph variants under standard Lean axioms:

1. **Extremal layer functions**: `maxLayer`, `minLayer`, boundedness, attainment, and
   `maxLayer_le_minLayer_add_of_weakEdiam_le`.
2. **Root-avoidance lemmas**: `lem_S_close` and `lem_path_to_root`.
3. **LCA and coarse block-cut tree theorem**: `exists_ancestor_of_layer_le`,
   `exists_lca_and_wide_internal`, `coarseBlockCutTree_not_separates`,
   `instFiniteCoarseBlockCutNode`, `thm_block_cut_tree`, and `thm_block_cut_tree_finite`.
4. **Dual formulation**: `not_isCutCondition_of_not_separates`, `cor_block_cut_tree_dual`, and
   `cor_block_cut_tree_dual_finite`.
5. **Concrete witnesses**: a 14-vertex chorded cycle `G₁₄` inhabiting a `5`-wide block (`d = 1`,
   `3 * d + 2 = 5`) and instantiating `thm_block_cut_tree` and `cor_block_cut_tree_dual`.

## Source correspondence

Corresponds to `intro.tex`,
`notes.tex`,
and `dual.tex`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_07111

open SimpleGraph

universe u

/-! ### 1. Extremal Layer Functions -/

section ExtremalLayers

variable {V : Type*}

/-- The maximum $\mathsf{BFS}$ layer index from root `r` attained by vertices in `S`. -/
noncomputable def maxLayer (G : SimpleGraph V) (r : V) (S : Set V) : ℕ :=
  sSup (vertexLayer G r '' S)

/-- Definitional expansion of `maxLayer`. -/
lemma maxLayer_def (G : SimpleGraph V) (r : V) (S : Set V) :
    maxLayer G r S = sSup (vertexLayer G r '' S) := rfl

/-- The minimum $\mathsf{BFS}$ layer index from root `r` attained by vertices in `S`. -/
noncomputable def minLayer (G : SimpleGraph V) (r : V) (S : Set V) : ℕ :=
  sInf (vertexLayer G r '' S)

/-- Definitional expansion of `minLayer`. -/
lemma minLayer_def (G : SimpleGraph V) (r : V) (S : Set V) :
    minLayer G r S = sInf (vertexLayer G r '' S) := rfl

private lemma vertexLayer_le_add_of_edist_le {G : SimpleGraph V} (hconn : G.Connected)
    {r x y : V} {d : ℕ} (hxy : G.edist x y ≤ d) :
    vertexLayer G r y ≤ vertexLayer G r x + d := by
  have hcast : ((vertexLayer G r y : ℕ) : ℕ∞) ≤ ((vertexLayer G r x + d : ℕ) : ℕ∞) := by
    rw [vertexLayer_def, vertexLayer_def, (hconn r y).coe_dist_eq_edist,
      Nat.cast_add, (hconn r x).coe_dist_eq_edist]
    exact G.edist_triangle.trans (add_le_add le_rfl hxy)
  exact Nat.cast_le.mp hcast

/-- In a connected graph `G`, any nonempty set `S` of finite weak diameter has bounded-above
$\mathsf{BFS}$ layer indices from `r`. -/
lemma bddAbove_vertexLayer_image_of_weakEdiam_le {G : SimpleGraph V} (hconn : G.Connected)
    (r : V) {S : Set V} (hS : S.Nonempty) {d : ℕ} (hdiam : weakEdiam G S ≤ d) :
    BddAbove (vertexLayer G r '' S) := by
  obtain ⟨s₀, hs₀⟩ := hS
  refine ⟨vertexLayer G r s₀ + d, ?_⟩
  rintro k ⟨y, hy, rfl⟩
  exact vertexLayer_le_add_of_edist_le hconn (weakEdiam_le_iff.mp hdiam s₀ hs₀ y hy)

/-- Every vertex `x ∈ S` has layer at most `maxLayer G r S` when `vertexLayer G r '' S` is bounded
above. -/
lemma vertexLayer_le_maxLayer {G : SimpleGraph V} {r : V} {S : Set V}
    (hbdd : BddAbove (vertexLayer G r '' S)) {x : V} (hx : x ∈ S) :
    vertexLayer G r x ≤ maxLayer G r S :=
  le_csSup hbdd (Set.mem_image_of_mem (vertexLayer G r) hx)

/-- Every vertex `x ∈ S` has layer at least `minLayer G r S`. -/
lemma minLayer_le_vertexLayer {G : SimpleGraph V} {r : V} {S : Set V} {x : V} (hx : x ∈ S) :
    minLayer G r S ≤ vertexLayer G r x :=
  Nat.sInf_le (Set.mem_image_of_mem (vertexLayer G r) hx)

/-- When `S` is nonempty and its layer image is bounded above, `maxLayer G r S` is attained by
some vertex in `S`. -/
lemma exists_vertexLayer_eq_maxLayer {G : SimpleGraph V} {r : V} {S : Set V}
    (hS : S.Nonempty) (hbdd : BddAbove (vertexLayer G r '' S)) :
    ∃ x ∈ S, vertexLayer G r x = maxLayer G r S := by
  obtain ⟨x, hx, hxeq⟩ := Nat.sSup_mem (hS.image (vertexLayer G r)) hbdd
  exact ⟨x, hx, hxeq⟩

/-- When `S` is nonempty, `minLayer G r S` is attained by some vertex in `S`. -/
lemma exists_vertexLayer_eq_minLayer {G : SimpleGraph V} {r : V} {S : Set V}
    (hS : S.Nonempty) : ∃ x ∈ S, vertexLayer G r x = minLayer G r S := by
  obtain ⟨x, hx, hxeq⟩ := Nat.sInf_mem (hS.image (vertexLayer G r))
  exact ⟨x, hx, hxeq⟩

/-- In a connected graph `G`, if `S` is nonempty with `weakEdiam G S ≤ d`, then
`maxLayer G r S ≤ minLayer G r S + d`. -/
theorem maxLayer_le_minLayer_add_of_weakEdiam_le {G : SimpleGraph V} (hconn : G.Connected)
    (r : V) {S : Set V} (hS : S.Nonempty) {d : ℕ} (hdiam : weakEdiam G S ≤ d) :
    maxLayer G r S ≤ minLayer G r S + d := by
  have hbdd := bddAbove_vertexLayer_image_of_weakEdiam_le hconn r hS hdiam
  obtain ⟨x, hx, hxmax⟩ := exists_vertexLayer_eq_maxLayer hS hbdd
  obtain ⟨y, hy, hymin⟩ := exists_vertexLayer_eq_minLayer hS
  rw [← hxmax, ← hymin]
  exact vertexLayer_le_add_of_edist_le hconn (weakEdiam_le_iff.mp hdiam y hy x hx)

end ExtremalLayers

/-! ### 2. Root-Avoidance Lemmas -/

section RootAvoidance

private lemma not_mem_of_lt_edistToSet {V : Type*} {G : SimpleGraph V} {x : V} {S : Set V}
    {k : ℕ∞} (h : k < G.edistToSet x S) : x ∉ S := fun hxS ↦ by
  have hle : G.edistToSet x S ≤ 0 := (edistToSet_le_of_mem hxS).trans_eq G.edist_self
  exact not_lt_of_ge hle (lt_of_le_of_lt bot_le h)

private lemma exists_mem_edist_le_of_edistToSet_le {V : Type*} {G : SimpleGraph V} {x : V}
    {S : Set V} {m : ℕ} (h : G.edistToSet x S ≤ m) : ∃ s ∈ S, G.edist x s ≤ m := by
  by_contra hno
  push Not at hno
  have hle : ((m + 1 : ℕ) : ℕ∞) ≤ G.edistToSet x S := le_edistToSet_iff.mpr fun s hs ↦ by
    rw [Nat.cast_add, Nat.cast_one]
    exact Order.add_one_le_of_lt (hno s hs)
  exact absurd (Nat.cast_le.mp (hle.trans h)) (Nat.not_succ_le_self m)

private lemma dist_le_walk_length {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    {a b : V} (p : G.Walk a b) : G.dist a b ≤ p.length :=
  Nat.cast_le.mp ((hconn a b).coe_dist_eq_edist.symm ▸ p.edist_le)

/-- If `weakEdiam G S ≤ d`, `(d + 1 : ℕ∞) < G.edistToSet v S`, and
`vertexLayer G r v - 1 ≤ maxLayer G r S`, then `v` and `r` are joined by a walk in `G - S`. -/
theorem lem_S_close {V : Type*} (G : SimpleGraph V) (hconn : G.Connected) (r v : V)
    (d : ℕ) (S : Set V) (hdiam : weakEdiam G S ≤ d)
    (hdist : (d + 1 : ℕ∞) < G.edistToSet v S)
    (hlayer : vertexLayer G r v - 1 ≤ maxLayer G r S) :
    ∃ hv : v ∉ S, ∃ hr : r ∉ S, (G.induce Sᶜ).Reachable ⟨v, hv⟩ ⟨r, hr⟩ := by
  classical
  have hv : v ∉ S := not_mem_of_lt_edistToSet hdist
  rcases S.eq_empty_or_nonempty with rfl | hS
  · exact ⟨hv, Set.notMem_empty r,
      let ⟨p⟩ := hconn v r; ⟨p.induce (∅ : Set V)ᶜ fun _ _ ↦ Set.notMem_empty _⟩⟩
  · obtain ⟨P, hPlen⟩ := hconn.exists_walk_length_eq_edist v r
    have hP_layer : P.length = vertexLayer G r v := Nat.cast_injective <| by
      rw [hPlen, G.edist_comm, vertexLayer_def, (hconn r v).coe_dist_eq_edist]
    have hnotS : ∀ w ∈ P.support, w ∉ S := fun w hw hwS ↦ by
      have hsplit : (P.takeUntil w hw).length + (P.dropUntil w hw).length = P.length := by
        rw [← Walk.length_append, Walk.take_spec]
      have hvw_le : G.dist v w ≤ (P.takeUntil w hw).length :=
        dist_le_walk_length hconn (P.takeUntil w hw)
      have hwr_le : vertexLayer G r w ≤ (P.dropUntil w hw).length := by
        rw [vertexLayer_def, G.dist_comm]
        exact dist_le_walk_length hconn (P.dropUntil w hw)
      have htri : vertexLayer G r v ≤ vertexLayer G r w + G.dist v w := Nat.cast_le.mp <| by
        rw [vertexLayer_def, vertexLayer_def, (hconn r v).coe_dist_eq_edist,
          Nat.cast_add, (hconn r w).coe_dist_eq_edist, (hconn v w).coe_dist_eq_edist,
          G.edist_comm (u := v) (v := w)]
        exact G.edist_triangle
      have hvw_gt : d + 1 < G.dist v w := by
        have hcast : ((d + 1 : ℕ) : ℕ∞) < ((G.dist v w : ℕ) : ℕ∞) := by
          rw [Nat.cast_add, Nat.cast_one, (hconn v w).coe_dist_eq_edist]
          exact lt_edistToSet_iff_forall.mp hdist w hwS
        exact Nat.cast_lt.mp hcast
      have hmax_le : maxLayer G r S ≤ vertexLayer G r w + d :=
        (maxLayer_le_minLayer_add_of_weakEdiam_le hconn r hS hdiam).trans
          (Nat.add_le_add_right (minLayer_le_vertexLayer hwS) d)
      omega
    exact ⟨hv, hnotS r P.end_mem_support, ⟨P.induce Sᶜ hnotS⟩⟩

/-- If `weakEdiam G S ≤ d`, `(d + 1 : ℕ∞) < G.edistToSet v S`, and the ancestor block `B'` of
`blockOf G r v` at layer `maxLayer G r S + 1` is `(3 * d + 2)`-wide, then `v` and `r` are joined
by a walk in `G - S`. -/
theorem lem_path_to_root {V : Type*} (G : SimpleGraph V) (hconn : G.Connected) (r v : V)
    (d : ℕ) (S : Set V) (hdiam : weakEdiam G S ≤ d)
    (hdist : (d + 1 : ℕ∞) < G.edistToSet v S)
    (hlayer : maxLayer G r S < blockLayer G r (blockOf G r v) - 1)
    (B' : Block G r) (hdesc : IsDescendantBlock G hconn r B' (blockOf G r v))
    (hlayerB' : blockLayer G r B' = maxLayer G r S + 1)
    (hwide : IsWideBlock G r (3 * d + 2) B') :
    ∃ hv : v ∉ S, ∃ hr : r ∉ S, (G.induce Sᶜ).Reachable ⟨v, hv⟩ ⟨r, hr⟩ := by
  have hv : v ∉ S := not_mem_of_lt_edistToSet hdist
  rcases S.eq_empty_or_nonempty with rfl | hS
  · exact ⟨hv, Set.notMem_empty r,
      let ⟨p⟩ := hconn v r; ⟨p.induce (∅ : Set V)ᶜ fun _ _ ↦ Set.notMem_empty _⟩⟩
  · obtain ⟨x, hx, y, hy, hxy⟩ := isWideBlock_iff_exists_edist_gt.mp hwide
    have hex_star : ∃ vStar ∈ blockSupport G r B', (d + 1 : ℕ∞) < G.edistToSet vStar S := by
      by_contra hno; push Not at hno
      obtain ⟨s₁, hs₁, hxs₁⟩ :=
        exists_mem_edist_le_of_edistToSet_le (m := d + 1) (by simpa [Nat.cast_add] using hno x hx)
      obtain ⟨s₂, hs₂, hys₂⟩ :=
        exists_mem_edist_le_of_edistToSet_le (m := d + 1) (by simpa [Nat.cast_add] using hno y hy)
      have hle : G.edist x y ≤ ((3 * d + 2 : ℕ) : ℕ∞) := calc
        G.edist x y ≤ G.edist x s₁ + (G.edist s₁ s₂ + G.edist s₂ y) :=
          G.edist_triangle.trans (add_le_add le_rfl G.edist_triangle)
        _ ≤ ((d + 1 : ℕ) : ℕ∞) + ((d : ℕ∞) + ((d + 1 : ℕ) : ℕ∞)) := by
          rw [G.edist_comm (u := s₂) (v := y)]
          exact add_le_add hxs₁ (add_le_add (weakEdiam_le_iff.mp hdiam s₁ hs₁ s₂ hs₂) hys₂)
        _ = ((3 * d + 2 : ℕ) : ℕ∞) := by push_cast; ring
      exact not_lt_of_ge hle hxy
    obtain ⟨vStar, hvStar, hvStar_dist⟩ := hex_star
    have hvStar_layer : vertexLayer G r vStar = maxLayer G r S + 1 :=
      (vertexLayer_eq_of_mem_blockSupport hvStar).trans hlayerB'
    obtain ⟨_, hr, hreach_star⟩ := lem_S_close G hconn r vStar d S hdiam hvStar_dist (by omega)
    obtain ⟨p, _, hp⟩ := obs_path_to_descendants hconn hdesc hvStar (mem_blockSupport_iff.mpr rfl)
    have hbdd := bddAbove_vertexLayer_image_of_weakEdiam_le hconn r hS hdiam
    have hnotS : ∀ w ∈ p.reverse.support, w ∉ S := fun w hw hwS ↦ by
      rw [Walk.support_reverse, List.mem_reverse] at hw
      have h1 := hp w hw; have h2 := vertexLayer_le_maxLayer hbdd hwS; omega
    exact ⟨hv, hr, Reachable.trans ⟨p.reverse.induce Sᶜ hnotS⟩ hreach_star⟩

end RootAvoidance

/-! ### 3. LCA, Non-Separation in Bags, and Coarse Block-Cut Tree Theorem -/

section CoarseBlockCutTheorem

private lemma blockLayer_iterate_parentBlock {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) {r : V} (B : Block G r) :
    ∀ m : ℕ, m ≤ blockLayer G r B →
      blockLayer G r ((parentBlock G hconn r)^[m] B) = blockLayer G r B - m
  | 0, _ => by simp
  | m + 1, hm => by
    have ih := blockLayer_iterate_parentBlock hconn B m (Nat.le_of_succ_le hm)
    have hne : (parentBlock G hconn r)^[m] B ≠ rootBlock G r := fun hroot ↦ by
      rw [hroot, blockLayer_rootBlock] at ih; omega
    rw [Function.iterate_succ_apply', blockLayer_parentBlock hconn hne, ih]
    omega

/-- Every block `B` has an ancestor in `blockTree G r` at any prescribed layer
`k ≤ blockLayer G r B`. -/
lemma exists_ancestor_of_layer_le {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    {r : V} (B : Block G r) {k : ℕ} (hk : k ≤ blockLayer G r B) :
    ∃ B' : Block G r, IsDescendantBlock G hconn r B' B ∧ blockLayer G r B' = k := by
  refine ⟨(parentBlock G hconn r)^[blockLayer G r B - k] B,
    (isDescendantBlock_iff_iterate_parentBlock hconn).mpr ⟨blockLayer G r B - k, rfl⟩, ?_⟩
  rw [blockLayer_iterate_parentBlock hconn B (blockLayer G r B - k) (Nat.sub_le _ _)]
  omega

private lemma isDescendantBlock_rootBlock {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) (r : V) (B : Block G r) :
    IsDescendantBlock G hconn r (rootBlock G r) B :=
  let hspec := ((blockTree_isTree G hconn r).existsUnique_path B (rootBlock G r)).choose_spec
  (isDescendantBlock_iff hconn).mpr ⟨_, hspec.1, Walk.end_mem_support _⟩

private lemma isWideBlock_of_strict_between_lca {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) {r : V} {d' : ℕ} {x : CoarseBlockCutNode G r d'} {u v : V}
    (hu : u ∈ coarseBlockCutBag G r d' x) (hv : v ∈ coarseBlockCutBag G r d' x)
    {B_lca B' : Block G r}
    (hlca_max : ∀ Z : Block G r, IsDescendantBlock G hconn r Z (blockOf G r u) →
      IsDescendantBlock G hconn r Z (blockOf G r v) → blockLayer G r Z ≤ blockLayer G r B_lca)
    (hdesc_u : IsDescendantBlock G hconn r B' (blockOf G r u))
    (hgt : blockLayer G r B_lca < blockLayer G r B')
    (hlt : blockLayer G r B' < blockLayer G r (blockOf G r u)) :
    IsWideBlock G r d' B' := by
  classical
  obtain ⟨p_uv, hp_uv, _⟩ :=
    (blockTree_isTree G hconn r).existsUnique_path (blockOf G r u) (blockOf G r v)
  obtain ⟨p_v, hp_v, _⟩ :=
    (blockTree_isTree G hconn r).existsUnique_path (blockOf G r v) (rootBlock G r)
  let q : (blockTree G r).Walk (blockOf G r u) (rootBlock G r) := (p_uv.append p_v).bypass
  obtain ⟨p_u, hp_u, hmem_u⟩ := (isDescendantBlock_iff hconn).mp hdesc_u
  obtain ⟨_, _, huniq_u⟩ :=
    (blockTree_isTree G hconn r).existsUnique_path (blockOf G r u) (rootBlock G r)
  have hmem_q : B' ∈ q.support := by
    rwa [(huniq_u p_u hp_u).trans (huniq_u q (p_uv.append p_v).bypass_isPath).symm] at hmem_u
  have hnot_v : B' ∉ p_v.support := fun hmem_v ↦ by
    have hle := hlca_max B' hdesc_u ((isDescendantBlock_iff hconn).mpr ⟨p_v, hp_v, hmem_v⟩)
    omega
  have hmem_uv : B' ∈ p_uv.support := by
    have hmem_app := (p_uv.append p_v).support_bypass_subset_support hmem_q
    rw [Walk.mem_support_append_iff] at hmem_app
    exact hmem_app.resolve_right hnot_v
  exact isWideBlock_of_mem_internal_path hconn hu hv hp_uv hmem_uv
    (fun h ↦ by rw [h] at hlt; exact lt_irrefl _ hlt)
    (fun h ↦ hnot_v (h ▸ p_v.start_mem_support))

/-- For any two vertices `u, v` in a common bag of `coarseBlockCutTree G r d'`, there exists a
least common ancestor `B_lca` of `blockOf G r u` and `blockOf G r v` in `blockTree G r` such that
every block strictly between `B_lca` and `blockOf G r u` or `blockOf G r v` is `d'`-wide. -/
lemma exists_lca_and_wide_internal {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    {r : V} {d' : ℕ} {x : CoarseBlockCutNode G r d'} {u v : V}
    (hu : u ∈ coarseBlockCutBag G r d' x) (hv : v ∈ coarseBlockCutBag G r d' x) :
    ∃ B_lca : Block G r,
      IsDescendantBlock G hconn r B_lca (blockOf G r u) ∧
      IsDescendantBlock G hconn r B_lca (blockOf G r v) ∧
      (∀ B' : Block G r, IsDescendantBlock G hconn r B' (blockOf G r u) →
        blockLayer G r B_lca < blockLayer G r B' →
        blockLayer G r B' < blockLayer G r (blockOf G r u) → IsWideBlock G r d' B') ∧
      (∀ B' : Block G r, IsDescendantBlock G hconn r B' (blockOf G r v) →
        blockLayer G r B_lca < blockLayer G r B' →
        blockLayer G r B' < blockLayer G r (blockOf G r v) → IsWideBlock G r d' B') := by
  let L : Set ℕ := {k : ℕ | ∃ Z : Block G r,
    IsDescendantBlock G hconn r Z (blockOf G r u) ∧
    IsDescendantBlock G hconn r Z (blockOf G r v) ∧ blockLayer G r Z = k}
  have hL_ne : L.Nonempty := ⟨0, rootBlock G r, isDescendantBlock_rootBlock hconn r _,
    isDescendantBlock_rootBlock hconn r _, blockLayer_rootBlock G r⟩
  have hL_bdd : BddAbove L := ⟨blockLayer G r (blockOf G r u), by
    rintro k ⟨Z, hZu, _, rfl⟩; exact hZu.blockLayer_le hconn⟩
  obtain ⟨B_lca, hZu, hZv, hZk⟩ := Nat.sSup_mem hL_ne hL_bdd
  have hlca_max : ∀ Z : Block G r, IsDescendantBlock G hconn r Z (blockOf G r u) →
      IsDescendantBlock G hconn r Z (blockOf G r v) →
      blockLayer G r Z ≤ blockLayer G r B_lca := fun Z hZ1 hZ2 ↦
    hZk ▸ le_csSup hL_bdd ⟨Z, hZ1, hZ2, rfl⟩
  exact ⟨B_lca, hZu, hZv,
    fun _ ↦ isWideBlock_of_strict_between_lca hconn hu hv hlca_max,
    fun _ ↦ isWideBlock_of_strict_between_lca hconn hv hu (fun Z h1 h2 ↦ hlca_max Z h2 h1)⟩

/-- No two vertices `u, v` sharing a bag of `coarseBlockCutTree G r (3 * d + 2)` can be separated
in `G` by a subset `S` with `weakEdiam G S ≤ d` and `(d + 1 : ℕ∞) < G.edistSets S {u, v}`. -/
theorem coarseBlockCutTree_not_separates {V : Type*} (G : SimpleGraph V)
    (hconn : G.Connected) (r : V) (d : ℕ) {x : CoarseBlockCutNode G r (3 * d + 2)}
    {u v : V} (hu : u ∈ coarseBlockCutBag G r (3 * d + 2) x)
    (hv : v ∈ coarseBlockCutBag G r (3 * d + 2) x) :
    ¬ ∃ S : Set V, weakEdiam G S ≤ d ∧ (d + 1 : ℕ∞) < G.edistSets S {u, v} ∧
      G.Separates S u v := by
  classical
  rintro ⟨S, hdiam, hdist, hsep⟩
  have hS : S.Nonempty := separates_nonempty_of_connected hconn hsep
  have hbdd := bddAbove_vertexLayer_image_of_weakEdiam_le hconn r hS hdiam
  obtain ⟨hdist_u, hdist_v⟩ := lt_edistSets_pair_iff.mp hdist
  obtain ⟨B_lca, hdesc_u, hdesc_v, hwide_u, hwide_v⟩ :=
    exists_lca_and_wide_internal hconn hu hv
  by_cases hlca : maxLayer G r S < blockLayer G r B_lca
  · obtain ⟨w, hw⟩ := blockSupport_nonempty G r B_lca
    obtain ⟨pu, _, hpu⟩ :=
      obs_path_to_descendants hconn hdesc_u hw (mem_blockSupport_iff.mpr rfl)
    obtain ⟨pv, _, hpv⟩ :=
      obs_path_to_descendants hconn hdesc_v hw (mem_blockSupport_iff.mpr rfl)
    have hnotS : ∀ z ∈ (pu.reverse.append pv).support, z ∉ S := fun z hz hzS ↦ by
      have hz_le : vertexLayer G r z ≤ maxLayer G r S := vertexLayer_le_maxLayer hbdd hzS
      rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hz
      rcases hz with hzu | hzv
      · have := hpu z hzu; omega
      · have := hpv z hzv; omega
    exact hsep.2.2 ⟨(pu.reverse.append pv).induce Sᶜ hnotS⟩
  · have reach_root : ∀ {y : V},
        (d + 1 : ℕ∞) < G.edistToSet y S →
        IsDescendantBlock G hconn r B_lca (blockOf G r y) →
        (∀ B' : Block G r, IsDescendantBlock G hconn r B' (blockOf G r y) →
          blockLayer G r B_lca < blockLayer G r B' →
          blockLayer G r B' < blockLayer G r (blockOf G r y) →
          IsWideBlock G r (3 * d + 2) B') →
        ∃ hy : y ∉ S, ∃ hr : r ∉ S, (G.induce Sᶜ).Reachable ⟨y, hy⟩ ⟨r, hr⟩ := by
      intro y hdist_y hdesc_y hwide_y
      by_cases hsub : vertexLayer G r y - 1 ≤ maxLayer G r S
      · exact lem_S_close G hconn r y d S hdiam hdist_y hsub
      · have hlt_y : maxLayer G r S < blockLayer G r (blockOf G r y) - 1 := by
          rw [blockLayer_blockOf]; omega
        obtain ⟨B', hdesc_B', hlayerB'⟩ :=
          exists_ancestor_of_layer_le hconn (blockOf G r y) (k := maxLayer G r S + 1) (by omega)
        exact lem_path_to_root G hconn r y d S hdiam hdist_y hlt_y B' hdesc_B' hlayerB'
          (hwide_y B' hdesc_B' (by rw [hlayerB']; omega) (by rw [hlayerB']; omega))
    obtain ⟨_, _, hru⟩ := reach_root hdist_u hdesc_u hwide_u
    obtain ⟨_, _, hrv⟩ := reach_root hdist_v hdesc_v hwide_v
    exact hsep.2.2 (hru.trans hrv.symm)

/-- When `V` is finite, `CoarseBlockCutNode G r d` is finite. -/
instance instFiniteCoarseBlockCutNode {V : Type*} [Finite V] (G : SimpleGraph V) (r : V)
    (d : ℕ) : Finite (CoarseBlockCutNode G r d) := by
  classical
  have : Finite (Block G r) := Quotient.finite (blockSetoid G r)
  let f : CoarseBlockCutNode G r d →
      {B : Block G r // IsCompactBlock G r d B} ⊕
        {e : Sym2 (Block G r) // e ∈ (blockTree G r).edgeSet ∧
          ∀ B ∈ e, IsCompactBlock G r d B} ⊕
        ((blockTree G r).induce {B : Block G r | IsWideBlock G r d B}).ConnectedComponent
    | .compact B hB => Sum.inl ⟨B, hB⟩
    | .edge e he hc => Sum.inr (Sum.inl ⟨e, he, hc⟩)
    | .wideComp C => Sum.inr (Sum.inr C)
  refine Finite.of_injective f ?_
  rintro (⟨B₁, hB₁⟩ | ⟨e₁, he₁, hc₁⟩ | C₁) (⟨B₂, hB₂⟩ | ⟨e₂, he₂, hc₂⟩ | C₂) h <;>
    cases h <;> rfl

/-- **Coarse block-cut tree theorem**: every connected graph `G` and positive integer `d` admit
a tree decomposition `(T, β)` whose adhesion sets have extended weak diameter at most `3 * d + 2`
and in which no two vertices sharing a bag can be separated by a set `S` of extended weak
diameter at most `d` at distance strictly greater than `d + 1` from `{u, v}`. -/
theorem thm_block_cut_tree {V : Type u} (G : SimpleGraph V) (hconn : G.Connected)
    {d : ℕ} (hd : 0 < d) :
    ∃ (I : Type u) (T : SimpleGraph I) (β : I → Set V),
      G.IsTreeDecomposition T β ∧
      (∀ ⦃x y : I⦄, T.Adj x y → weakEdiam G (adhesionSet β s(x, y)) ≤ 3 * d + 2) ∧
      ∀ ⦃x : I⦄ ⦃u v : V⦄, u ∈ β x → v ∈ β x →
        ¬ ∃ S : Set V, weakEdiam G S ≤ d ∧ (d + 1 : ℕ∞) < G.edistSets S {u, v} ∧
          G.Separates S u v := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  obtain ⟨r⟩ := hconn.nonempty
  exact ⟨CoarseBlockCutNode G r (3 * (k + 1) + 2), coarseBlockCutTree G r (3 * (k + 1) + 2),
    coarseBlockCutBag G r (3 * (k + 1) + 2),
    (obs_valid_decomposition G hconn r (3 * (k + 1) + 2)).1,
    (obs_valid_decomposition G hconn r (3 * (k + 1) + 2)).2,
    fun _ _ _ hu hv ↦ coarseBlockCutTree_not_separates G hconn r (k + 1) hu hv⟩

/-- Finite-graph formulation of `thm_block_cut_tree` with a finite decomposition tree and
`ℕ`-valued `weakDiam` and `distSets`. -/
theorem thm_block_cut_tree_finite {V : Type u} [Finite V] (G : SimpleGraph V)
    (hconn : G.Connected) {d : ℕ} (hd : 0 < d) :
    ∃ (I : Type u) (T : SimpleGraph I) (β : I → Set V),
      Finite I ∧
      G.IsTreeDecomposition T β ∧
      (∀ ⦃x y : I⦄, T.Adj x y → weakDiam G (adhesionSet β s(x, y)) ≤ 3 * d + 2) ∧
      ∀ ⦃x : I⦄ ⦃u v : V⦄, u ∈ β x → v ∈ β x →
        ¬ ∃ S : Set V, S.Nonempty ∧ weakDiam G S ≤ d ∧ d + 1 < distSets G S {u, v} ∧
          G.Separates S u v := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  obtain ⟨r⟩ := hconn.nonempty
  refine ⟨CoarseBlockCutNode G r (3 * (k + 1) + 2), coarseBlockCutTree G r (3 * (k + 1) + 2),
    coarseBlockCutBag G r (3 * (k + 1) + 2), instFiniteCoarseBlockCutNode G r (3 * (k + 1) + 2),
    (obs_valid_decomposition G hconn r (3 * (k + 1) + 2)).1,
    fun x y hadj ↦ weakDiam_adhesionSet_le G hconn r (3 * (k + 1) + 2) hadj, ?_⟩
  rintro x u v hu hv ⟨S, hSne, hdiam, hdist, hsep⟩
  exact coarseBlockCutTree_not_separates G hconn r (k + 1) hu hv
    ⟨S, (weakDiam_le_iff_weakEdiam hconn (Set.toFinite S)).mp hdiam,
      (lt_distSets_iff_edistSets hconn hSne ⟨u, Or.inl rfl⟩).mp hdist, hsep⟩

end CoarseBlockCutTheorem

/-! ### 4. Dual Cut–Flow Formulation -/

section DualFormulation

/-- Failure of vertex separation by small-diameter sets at distance strictly greater than `ℓ`
implies failure of the `(d, ℓ)`-cut condition. -/
theorem not_isCutCondition_of_not_separates {V : Type*} {G : SimpleGraph V} {u v : V}
    {d ℓ : ℕ}
    (h : ¬ ∃ S : Set V, weakEdiam G S ≤ d ∧ (ℓ : ℕ∞) < G.edistSets S {u, v} ∧
      G.Separates S u v) :
    ¬ IsCutCondition G u v d ℓ := by
  classical
  rintro ⟨F, hdiam, hdist, hcut⟩
  obtain ⟨hFu, hFv⟩ := lt_edistSets_pair_iff.mp hdist
  exact h ⟨F, hdiam, hdist, separates_iff_forall_walk.mpr
    ⟨not_mem_of_lt_edistToSet hFu, not_mem_of_lt_edistToSet hFv, fun p ↦
      let ⟨z, hzp, hzF⟩ := hcut p.toPath p.toPath.isPath
      ⟨z, p.support_toPath_subset_support hzp, hzF⟩⟩⟩

private lemma isFlowCondition_of_not_separates {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) {u v : V} {d : ℕ}
    (h : ¬ ∃ S : Set V, weakEdiam G S ≤ d ∧ (d + 1 : ℕ∞) < G.edistSets S {u, v} ∧
      G.Separates S u v) :
    IsFlowCondition G u v (d / 258) (2 * (d + 1)) := by
  have hnotcut : ¬ IsCutCondition G u v d (d + 1) := not_isCutCondition_of_not_separates h
  by_contra hnflow
  have hle_mul : 2 * 129 * (d / 258) ≤ d := by
    calc 2 * 129 * (d / 258) = 258 * (d / 258) := by ring
      _ ≤ d := Nat.mul_div_le d 258
  obtain ⟨F, hdiam, hdist, hcut⟩ :=
    cut_flow_duality_backward G hconn u v (d / 258) (2 * (d + 1)) (by omega) hnflow
  have hdist' : ((d + 1 : ℕ) : ℕ∞) < G.edistSets F {u, v} :=
    lt_of_le_of_lt (Nat.cast_le.mpr (by omega)) hdist
  exact hnotcut ⟨F, hdiam.trans (Nat.cast_le.mpr hle_mul), (by push_cast; exact hdist'), hcut⟩

/-- **Dual coarse block-cut tree corollary**: every connected graph `G` and positive integer `d`
admit a tree decomposition `(T, β)` whose adhesion sets have extended weak diameter at most
`3 * d + 2` and in which any two vertices sharing a bag satisfy the
`(d / 258, 2 * (d + 1))`-flow condition. -/
theorem cor_block_cut_tree_dual {V : Type u} (G : SimpleGraph V) (hconn : G.Connected)
    {d : ℕ} (hd : 0 < d) :
    ∃ (I : Type u) (T : SimpleGraph I) (β : I → Set V),
      G.IsTreeDecomposition T β ∧
      (∀ ⦃x y : I⦄, T.Adj x y → weakEdiam G (adhesionSet β s(x, y)) ≤ 3 * d + 2) ∧
      ∀ ⦃x : I⦄ ⦃u v : V⦄, u ∈ β x → v ∈ β x →
        IsFlowCondition G u v (d / 258) (2 * (d + 1)) := by
  obtain ⟨I, T, β, htd, hadh, hnotsep⟩ := thm_block_cut_tree G hconn hd
  exact ⟨I, T, β, htd, hadh, fun x u v hu hv ↦
    isFlowCondition_of_not_separates hconn (hnotsep hu hv)⟩

/-- Finite-graph formulation of `cor_block_cut_tree_dual` with a finite decomposition tree and
`ℕ`-valued `weakDiam`, `G.dist`, and `distSets`. -/
theorem cor_block_cut_tree_dual_finite {V : Type u} [Finite V] (G : SimpleGraph V)
    (hconn : G.Connected) {d : ℕ} (hd : 0 < d) :
    ∃ (I : Type u) (T : SimpleGraph I) (β : I → Set V),
      Finite I ∧
      G.IsTreeDecomposition T β ∧
      (∀ ⦃x y : I⦄, T.Adj x y → weakDiam G (adhesionSet β s(x, y)) ≤ 3 * d + 2) ∧
      ∀ ⦃x : I⦄ ⦃u v : V⦄, u ∈ β x → v ∈ β x →
        G.dist u v ≤ 4 * (d + 1) ∨
          ∃ (u₁ v₁ u₂ v₂ : V) (P₁ : G.Walk u₁ v₁) (P₂ : G.Walk u₂ v₂),
            P₁.IsPath ∧ P₂.IsPath ∧
            d / 258 < distSets G {x | x ∈ P₁.support} {x | x ∈ P₂.support} ∧
            G.dist u₁ u ≤ 2 * (d + 1) ∧ G.dist v₁ v ≤ 2 * (d + 1) ∧
            G.dist u₂ u ≤ 2 * (d + 1) ∧ G.dist v₂ v ≤ 2 * (d + 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  obtain ⟨r⟩ := hconn.nonempty
  refine ⟨CoarseBlockCutNode G r (3 * (k + 1) + 2), coarseBlockCutTree G r (3 * (k + 1) + 2),
    coarseBlockCutBag G r (3 * (k + 1) + 2), instFiniteCoarseBlockCutNode G r (3 * (k + 1) + 2),
    (obs_valid_decomposition G hconn r (3 * (k + 1) + 2)).1,
    fun x y hadj ↦ weakDiam_adhesionSet_le G hconn r (3 * (k + 1) + 2) hadj, fun x u v hu hv ↦ ?_⟩
  have hflow_nat := (isFlowCondition_connected_iff hconn).mp
    (isFlowCondition_of_not_separates hconn
      (coarseBlockCutTree_not_separates G hconn r (k + 1) hu hv))
  have h4 : 2 * (2 * ((k + 1) + 1)) = 4 * ((k + 1) + 1) := by ring
  rwa [h4] at hflow_nat

end DualFormulation

/-! ### 5. Concrete Non-Degenerate Witnesses -/

section Witnesses

/-- A concrete 14-vertex chorded cycle `G₁₄` obtained from `cycleGraph 14` by adding the chord
`6 ~ 8`. -/
def G₁₄ : SimpleGraph (Fin 14) where
  Adj u v := (cycleGraph 14).Adj u v ∨ (u = 6 ∧ v = 8) ∨ (u = 8 ∧ v = 6)
  symm := ⟨fun _ _ h ↦ by
    rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      [exact Or.inl h.symm; exact Or.inr (Or.inr ⟨rfl, rfl⟩); exact Or.inr (Or.inl ⟨rfl, rfl⟩)]⟩
  loopless := ⟨fun u h ↦ by
    rcases h with h | ⟨rfl, h⟩ | ⟨rfl, h⟩
    · exact (cycleGraph 14).loopless.irrefl u h
    · exact absurd h (by decide)
    · exact absurd h (by decide)⟩

private instance instDecidableRelG₁₄Adj : DecidableRel G₁₄.Adj := fun u v ↦
  decidable_of_iff ((cycleGraph 14).Adj u v ∨ (u = 6 ∧ v = 8) ∨ (u = 8 ∧ v = 6)) Iff.rfl

private lemma g14_edist_zero_le (i : Fin 14) :
    G₁₄.edist 0 i ≤ min i.1 (14 - i.1) := by
  have hstep : ∀ x : Fin 14, x ≠ 0 →
      ∃ y : Fin 14, G₁₄.Adj y x ∧ min y.1 (14 - y.1) + 1 = min x.1 (14 - x.1) := by decide
  suffices h : ∀ n : ℕ, ∀ x : Fin 14, min x.1 (14 - x.1) = n → G₁₄.edist 0 x ≤ n from h _ i rfl
  intro n
  induction n with
  | zero => intro x hx; have hx0 : x = 0 := by fin_cases x <;> simp_all
            subst hx0; simp
  | succ m ih =>
    intro x hx; have hxne : x ≠ 0 := by rintro rfl; simp at hx
    obtain ⟨y, hadj, hy⟩ := hstep x hxne
    calc G₁₄.edist 0 x ≤ G₁₄.edist 0 y + G₁₄.edist y x := G₁₄.edist_triangle
      _ ≤ m + 1 := add_le_add (ih y (by omega)) (le_of_eq (edist_eq_one_iff_adj.mpr hadj))
      _ = ((m + 1 : ℕ) : ℕ∞) := by push_cast; ring

/-- `G₁₄` is connected. -/
theorem g14_connected : G₁₄.Connected :=
  (connected_iff_exists_forall_reachable _).mpr ⟨0, fun i ↦
    reachable_of_edist_ne_top (ne_top_of_le_ne_top (ENat.natCast_ne_top _) (g14_edist_zero_le i))⟩

private lemma g14_lipschitz_dist (φ : Fin 14 → ℤ)
    (hφ : ∀ a b : Fin 14, G₁₄.Adj a b → Int.natAbs (φ a - φ b) ≤ 1) (u v : Fin 14) :
    Int.natAbs (φ u - φ v) ≤ G₁₄.dist u v := by
  have hwalk : ∀ {a b : Fin 14} (p : G₁₄.Walk a b), Int.natAbs (φ a - φ b) ≤ p.length := by
    intro a b p
    induction p with
    | nil => simp
    | @cons a y b hadj q ih =>
      rw [Walk.length_cons, show φ a - φ b = (φ a - φ y) + (φ y - φ b) by ring]
      have h1 : Int.natAbs (φ a - φ y) ≤ 1 := hφ a y hadj
      exact (Int.natAbs_add_le _ _).trans (by omega)
  obtain ⟨p, hp⟩ := g14_connected.exists_walk_length_eq_edist u v
  exact Nat.cast_le.mp <| by
    rw [(g14_connected u v).coe_dist_eq_edist, ← hp]; exact Nat.cast_le.mpr (hwalk p)

private lemma g14_vertexLayer (i : Fin 14) :
    vertexLayer G₁₄ 0 i = min i.1 (14 - i.1) := by
  have hge : min i.1 (14 - i.1) ≤ G₁₄.dist 0 i := by
    let φ₁ : Fin 14 → ℤ := fun x ↦ (min x.1 (14 - x.1) : ℤ)
    have hlip := g14_lipschitz_dist φ₁ (by decide) 0 i
    rw [show φ₁ 0 = 0 from rfl, zero_sub, Int.natAbs_neg] at hlip
    dsimp only [φ₁] at hlip
    omega
  have hle : G₁₄.dist 0 i ≤ min i.1 (14 - i.1) :=
    Nat.cast_le.mp ((g14_connected 0 i).coe_dist_eq_edist.symm ▸ g14_edist_zero_le i)
  exact le_antisymm hle hge

/-- Vertices `3` and `11` belong to the same layer-`3` block of `G₁₄` rooted at `0`. -/
theorem g14_blockOf_eq : blockOf G₁₄ 0 3 = blockOf G₁₄ 0 11 := by
  rw [blockOf_eq_iff, blockRel_iff]
  let p : G₁₄.Walk 3 11 :=
    Walk.cons (by decide : G₁₄.Adj 3 4) <| Walk.cons (by decide : G₁₄.Adj 4 5) <|
      Walk.cons (by decide : G₁₄.Adj 5 6) <| Walk.cons (by decide : G₁₄.Adj 6 8) <|
        Walk.cons (by decide : G₁₄.Adj 8 9) <| Walk.cons (by decide : G₁₄.Adj 9 10) <|
          Walk.cons (by decide : G₁₄.Adj 10 11) Walk.nil
  refine ⟨3, g14_vertexLayer 3, g14_vertexLayer 11, p, fun w hw ↦ ?_⟩
  rw [g14_vertexLayer w]
  fin_cases w <;> simp_all [p]

/-- The block `blockOf G₁₄ 0 3` is `5`-wide (`3 * 1 + 2 = 5`), since `3` and `11` lie at distance
`6 > 5` in `G₁₄`. -/
theorem g14_isWideBlock : IsWideBlock G₁₄ 0 5 (blockOf G₁₄ 0 3) := by
  rw [isWideBlock_iff_exists_edist_gt]
  refine ⟨3, rfl, 11, g14_blockOf_eq.symm, ?_⟩
  let φ₂ : Fin 14 → ℤ := ![3, 2, 1, 0, 1, 2, 3, 4, 4, 5, 5, 6, 5, 4]
  have hlip : 6 ≤ G₁₄.dist 3 11 := g14_lipschitz_dist φ₂ (by decide) 3 11
  rw [← (g14_connected 3 11).coe_dist_eq_edist]
  exact Nat.cast_lt.mpr (by omega)

/-- The `5`-coarse block-cut tree of `G₁₄` rooted at `0` contains a wide-component node whose
bag contains both `3` and `11`. -/
theorem g14_exists_wideComp_node :
    ∃ x : CoarseBlockCutNode G₁₄ 0 5,
      (∃ C, x = .wideComp C) ∧
      3 ∈ coarseBlockCutBag G₁₄ 0 5 x ∧ 11 ∈ coarseBlockCutBag G₁₄ 0 5 x := by
  let S_w : Set (Block G₁₄ 0) := {B : Block G₁₄ 0 | IsWideBlock G₁₄ 0 5 B}
  let C :=
    ((blockTree G₁₄ 0).induce S_w).connectedComponentMk ⟨blockOf G₁₄ 0 3, g14_isWideBlock⟩
  exact ⟨.wideComp C, ⟨C, rfl⟩,
    Set.mem_union_left _ (Set.mem_iUnion₂.mpr ⟨blockOf G₁₄ 0 3, ⟨g14_isWideBlock, rfl⟩, rfl⟩),
    Set.mem_union_left _
      (Set.mem_iUnion₂.mpr ⟨blockOf G₁₄ 0 3, ⟨g14_isWideBlock, rfl⟩, g14_blockOf_eq.symm⟩)⟩

/-- Concrete instantiation of `thm_block_cut_tree` on `G₁₄` at scale `d = 1`. -/
theorem g14_thm_block_cut_tree_witness :
    ∃ (I : Type) (T : SimpleGraph I) (β : I → Set (Fin 14)),
      G₁₄.IsTreeDecomposition T β ∧
      (∀ ⦃x y : I⦄, T.Adj x y → weakEdiam G₁₄ (adhesionSet β s(x, y)) ≤ 5) ∧
      ∀ ⦃x : I⦄ ⦃u v : Fin 14⦄, u ∈ β x → v ∈ β x →
        ¬ ∃ S : Set (Fin 14), weakEdiam G₁₄ S ≤ 1 ∧ (2 : ℕ∞) < G₁₄.edistSets S {u, v} ∧
          G₁₄.Separates S u v :=
  thm_block_cut_tree G₁₄ g14_connected (d := 1) (by decide)

/-- Concrete instantiation of `cor_block_cut_tree_dual` on `G₁₄` at scale `d = 1`. -/
theorem g14_cor_block_cut_tree_dual_witness :
    ∃ (I : Type) (T : SimpleGraph I) (β : I → Set (Fin 14)),
      G₁₄.IsTreeDecomposition T β ∧
      (∀ ⦃x y : I⦄, T.Adj x y → weakEdiam G₁₄ (adhesionSet β s(x, y)) ≤ 5) ∧
      ∀ ⦃x : I⦄ ⦃u v : Fin 14⦄, u ∈ β x → v ∈ β x →
        IsFlowCondition G₁₄ u v 0 4 :=
  cor_block_cut_tree_dual G₁₄ g14_connected (d := 1) (by decide)

end Witnesses

end Papers.arxiv_2607_07111
