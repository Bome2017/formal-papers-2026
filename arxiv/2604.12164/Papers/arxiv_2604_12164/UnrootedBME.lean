module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. Skums, "Phylogenetic Inference under the
   Balanced Minimum Evolution Criterion via Semidefinite Programming", arXiv:2604.12164 (v1),
   https://arxiv.org/abs/2604.12164v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GraphMinor.Subdivision.Basic
public import PaperLib.Combinatorics.SimpleGraph.TreeGluing
public import Papers.arxiv_2604_12164.TreeMatrix

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unrooted Balanced Minimum Evolution via Edge Subdivision and Adjusted Weights

This module formalizes the unrooted Balanced Minimum Evolution (BME) formulation in Section 2.1
of Skums (2026, `arXiv:2604.12164v1`):

1. Full binary unrooted phylogenetic trees `IsFullBinaryTree` on finite vertex sets `V`
   (`T.IsTree` with every vertex having degree `1` or `3`) and the unrooted BME objective
   $F(T, D) = \sum_{i,j} D_{ij} 2^{-\delta_{ij}}$.
2. Edge-subdivision rooting `T.subdivideEdge s(u, v)` along any edge `u ~ v`, proving that it
   remains a tree (`isTree_subdivideEdge`) and establishing the exact path-distance relation
   (`subdivideEdge_dist_same_side_left`, `subdivideEdge_dist_same_side_right`,
   `subdivideEdge_dist_opp_side`): $\delta'_{ij} = \delta_{ij}$ when $i$ and $j$ lie on the
   same side of the root edge, and $\delta'_{ij} = \delta_{ij} + 1$ (hence
   $2^{-\delta_{ij}} = 2 \cdot 2^{-\delta'_{ij}}$) when they lie on opposite sides.
3. Construction of the induced rooted `BinaryTreeShape V` (`rootShape`) of a full binary tree
   rooted at an edge, preserving leaf labels, depths, and pairwise distances.
4. The unrooted BME matrix formulation `bmeObjUnrooted_eq_sum_cluster` with adjusted coefficients
   `unrootedBeta` ($\tilde{\beta}_0 = \tilde{\beta}_1 = 2$, $\tilde{\beta}_k = 3 \cdot 4^{k-1}$
   for $k \ge 2$) and the PSD unrooted LCA matrix `sigmaUnrootedMatrix`, instantiated on the
   4-taxon `SimpleGraph.quartetTree` witness.

## Main declarations

- `Papers.arxiv_2604_12164.IsFullBinaryTree`,
  `Papers.arxiv_2604_12164.exists_edge_of_isFullBinaryTree`,
  `Papers.arxiv_2604_12164.bmeObjUnrooted`.
- `Papers.arxiv_2604_12164.isTree_subdivideEdge`,
  `Papers.arxiv_2604_12164.subdivideEdge_dist_same_side_left`,
  `Papers.arxiv_2604_12164.subdivideEdge_dist_same_side_right`,
  `Papers.arxiv_2604_12164.subdivideEdge_dist_opp_side`.
- `Papers.arxiv_2604_12164.rootShape`, `Papers.arxiv_2604_12164.nodup_leafLabels_rootShape`,
  `Papers.arxiv_2604_12164.mem_leafLabels_rootShape_iff`,
  `Papers.arxiv_2604_12164.leafDepth_rootShape`,
  `Papers.arxiv_2604_12164.leafDist_rootShape`,
  `Papers.arxiv_2604_12164.mem_cherries_rootShape_iff`.
- `Papers.arxiv_2604_12164.unrootedBeta`,
  `Papers.arxiv_2604_12164.sigmaUnrootedMatrix`,
  `Papers.arxiv_2604_12164.sigmaUnrootedMatrix_posSemidef`,
  `Papers.arxiv_2604_12164.bmeObjUnrooted_eq_sum_cluster`,
  `Papers.arxiv_2604_12164.quartetTree_isFullBinaryTree`,
  `Papers.arxiv_2604_12164.quartetTree_bmeObjUnrooted_eq_sum_cluster`.

## Source correspondence

- `main.tex` (`arXiv:2604.12164v1`):
  - Section 2.1 (L77–88), `\label{eq:BMEobj}`: `IsFullBinaryTree`, `bmeObjUnrooted`.
  - Section 2.1 (L187–192): `isTree_subdivideEdge`, `subdivideEdge_dist_same_side_left`,
    `subdivideEdge_dist_opp_side`, `rootShape`, `unrootedBeta`, `sigmaUnrootedMatrix`,
    `bmeObjUnrooted_eq_sum_cluster`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_12164

open SimpleGraph
open scoped Matrix

/-! ### 1. Full Binary Trees and Unrooted BME Objective -/

section UnrootedDefs

/-- A finite simple graph `T` is a full binary unrooted phylogenetic tree if it is a tree in which
every vertex has degree `1` (a leaf) or `3` (an internal branching node). -/
@[expose] def IsFullBinaryTree {V : Type*} [Fintype V] (T : SimpleGraph V)
    [DecidableRel T.Adj] : Prop :=
  T.IsTree ∧ ∀ v : V, T.degree v = 1 ∨ T.degree v = 3

lemma IsFullBinaryTree.isTree {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (h : IsFullBinaryTree T) : T.IsTree := h.1

lemma IsFullBinaryTree.degree_eq {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (h : IsFullBinaryTree T) (v : V) :
    T.degree v = 1 ∨ T.degree v = 3 := h.2 v

lemma isFullBinaryTree_def {V : Type*} [Fintype V] (T : SimpleGraph V) [DecidableRel T.Adj] :
    IsFullBinaryTree T = (T.IsTree ∧ ∀ v : V, T.degree v = 1 ∨ T.degree v = 3) := rfl

@[simp]
lemma isFullBinaryTree_iff {V : Type*} [Fintype V] (T : SimpleGraph V) [DecidableRel T.Adj] :
    IsFullBinaryTree T ↔ T.IsTree ∧ ∀ v : V, T.degree v = 1 ∨ T.degree v = 3 := Iff.rfl

/-- Unrooted BME objective $F(T, D) = \sum_{i, j} D_{ij} 2^{-\delta_{ij}}$, where $\delta_{ij}$
is the graph distance between leaves `leaf i` and `leaf j` in `T`. -/
@[expose] noncomputable def bmeObjUnrooted {V : Type*} {n : ℕ} (T : SimpleGraph V)
    (leaf : Fin n → V) (D : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, D i j * (2 : ℝ) ^ (-(T.dist (leaf i) (leaf j) : ℤ))

lemma bmeObjUnrooted_def {V : Type*} {n : ℕ} (T : SimpleGraph V) (leaf : Fin n → V)
    (D : Matrix (Fin n) (Fin n) ℝ) :
    bmeObjUnrooted T leaf D =
      ∑ i : Fin n, ∑ j : Fin n, D i j * (2 : ℝ) ^ (-(T.dist (leaf i) (leaf j) : ℤ)) := rfl

/-- Every nonempty full binary unrooted phylogenetic tree has at least one edge. -/
theorem exists_edge_of_isFullBinaryTree {V : Type*} [Fintype V] [Nonempty V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hfull : IsFullBinaryTree T) :
    ∃ u v : V, T.Adj u v := by
  obtain ⟨u⟩ := ‹Nonempty V›
  have hdeg : 0 < T.degree u := by
    rcases hfull.degree_eq u with h1 | h3 <;> omega
  rw [← T.card_neighborFinset_eq_degree, Finset.card_pos] at hdeg
  obtain ⟨v, hv⟩ := hdeg
  exact ⟨u, v, (mem_neighborFinset T u v).mp hv⟩

end UnrootedDefs

/-! ### 2. Edge-Subdivision Rooting and Distance Relations -/

section SubdivideDistance

variable {V : Type*} {T : SimpleGraph V}

private lemma mem_dropLast_support_of_isPath {G : SimpleGraph V} {x y z : V} {q : G.Walk x y}
    (hq : q.IsPath) (hz : z ∈ q.support.dropLast) : z ∈ q.support ∧ z ≠ y := by
  refine ⟨List.mem_of_mem_dropLast hz, fun hzy ↦ ?_⟩
  have hnodup : q.support.Nodup := hq.support_nodup
  have hconcat : q.support.dropLast ++ [y] = q.support := by
    have hlast := Walk.getLast_support q
    have happ := List.dropLast_append_getLast (Walk.support_ne_nil q)
    rwa [hlast] at happ
  rw [← hconcat, List.nodup_append'] at hnodup
  exact hnodup.2.2 hz (hzy ▸ List.mem_singleton.mpr rfl)

private theorem exists_crossing_of_walk {u v a b : V} (hT : T.IsTree) (hadj : T.Adj u v)
    (ha : a ∈ hT.splitSide u v) (hb : b ∉ hT.splitSide u v) (q : T.Walk a b) :
    u ∈ q.support ∧ v ∈ q.support := by
  induction q with
  | nil => exact absurd ha hb
  | @cons a c b hac q' ih =>
    by_cases hc : c ∈ hT.splitSide u v
    · obtain ⟨hu, hv⟩ := ih hc hb
      exact ⟨(Walk.support_cons hac q').symm ▸ List.mem_cons_of_mem _ hu,
        (Walk.support_cons hac q').symm ▸ List.mem_cons_of_mem _ hv⟩
    · have hcv : c ∈ hT.splitSide v u := by rwa [← hT.compl_splitSide hadj]
      obtain ⟨rfl, rfl⟩ := hT.eq_endpoints_of_adj_of_mem_splitSide hadj hac ha hcv
      exact ⟨Walk.start_mem_support _,
        (Walk.support_cons hac q').symm ▸ List.mem_cons_of_mem _ (Walk.start_mem_support _)⟩

private theorem mem_splitSide_of_mem_uniquePath {u v x y z : V} (hT : T.IsTree)
    (hadj : T.Adj u v) (hx : x ∈ hT.splitSide u v) (hy : y ∈ hT.splitSide u v)
    (hz : z ∈ (hT.uniquePath x y).support) : z ∈ hT.splitSide u v := by
  classical
  by_contra hz_not
  let p := hT.uniquePath x y
  let p₁ := p.takeUntil z hz
  let p₂ := p.dropUntil z hz
  have hp_path : p.IsPath := hT.uniquePath_isPath x y
  have h1 := exists_crossing_of_walk hT hadj hx hz_not p₁
  have h2 := exists_crossing_of_walk hT hadj hy hz_not p₂.reverse
  have hu2 : u ∈ p₂.support := by simpa [Walk.support_reverse] using h2.1
  have hv2 : v ∈ p₂.support := by simpa [Walk.support_reverse] using h2.2
  have htake_drop : p₁.append p₂ = p := p.take_spec hz
  have hdisj : p₁.support.dropLast.Disjoint p₂.support := by
    rw [← htake_drop] at hp_path
    exact (Walk.isPath_append' p₁ p₂).mp hp_path |>.2.2
  have hconc : p₁.support.dropLast ++ [z] = p₁.support := by
    have hlast : p₁.support.getLast (Walk.support_ne_nil p₁) = z := Walk.getLast_support p₁
    have happ := List.dropLast_append_getLast (Walk.support_ne_nil p₁)
    rwa [hlast] at happ
  have hu_eq : u = z := by
    have h1' := h1.1
    rw [← hconc, List.mem_append, List.mem_singleton] at h1'
    rcases h1' with hu_dl | rfl
    · exact absurd hu2 (List.disjoint_left.mp hdisj hu_dl)
    · rfl
  have hv_eq : v = z := by
    have h1' := h1.2
    rw [← hconc, List.mem_append, List.mem_singleton] at h1'
    rcases h1' with hv_dl | rfl
    · exact absurd hv2 (List.disjoint_left.mp hdisj hv_dl)
    · rfl
  exact hadj.ne (hu_eq.trans hv_eq.symm)

private theorem dist_eq_add_one_add_of_opp_sides (hT : T.IsTree) {u v x y : V}
    (hadj : T.Adj u v) (hx : x ∈ hT.splitSide u v) (hy : y ∈ hT.splitSide v u) :
    T.dist x y = T.dist x u + 1 + T.dist v y := by
  have hdisj := hT.disjoint_splitSide hadj
  have hmem1 : ∀ z ∈ (hT.uniquePath x u).support, z ∈ hT.splitSide u v :=
    fun z hz ↦ mem_splitSide_of_mem_uniquePath hT hadj hx (hT.self_mem_splitSide u v) hz
  have hmem2 : ∀ z ∈ (hT.uniquePath v y).support, z ∈ hT.splitSide v u :=
    fun z hz ↦ mem_splitSide_of_mem_uniquePath hT hadj.symm (hT.self_mem_splitSide v u) hy hz
  have hpT : ((hT.uniquePath x u).append (Walk.cons hadj (hT.uniquePath v y))).IsPath := by
    rw [Walk.isPath_append']
    refine ⟨(hT.uniquePath_isPath x u).dropLast, ?_, ?_⟩
    · rw [Walk.cons_isPath_iff]
      refine ⟨hT.uniquePath_isPath v y, fun hu_mem ↦ ?_⟩
      exact Set.disjoint_left.mp hdisj (hT.self_mem_splitSide u v) (hmem2 u hu_mem)
    · intro z hz1 hz2
      have hdl := mem_dropLast_support_of_isPath (hT.uniquePath_isPath x u) hz1
      simp only [Walk.support_cons, List.mem_cons] at hz2
      rcases hz2 with rfl | hz2'
      · exact hdl.2 rfl
      · exact Set.disjoint_left.mp hdisj (hmem1 z hdl.1) (hmem2 z hz2')
  rw [← hT.uniquePath_length_eq_dist x y, ← hT.uniquePath_eq_of_isPath hpT,
    Walk.length_append, Walk.length_cons, hT.uniquePath_length_eq_dist,
    hT.uniquePath_length_eq_dist]
  omega

private def liftWalkSubdivide {u v : V} (hT : T.IsTree) (hadj : T.Adj u v) :
    ∀ {a b : V} (q : T.Walk a b),
      (∀ z ∈ q.support, z ∈ hT.splitSide u v) →
      (T.subdivideEdge s(u, v)).Walk (Sum.inl a) (Sum.inl b)
  | _, _, .nil, _ => .nil
  | _, _, .cons (u := a) (v := c) (w := b) hac q', hsupp =>
    have hac' : (T.subdivideEdge s(u, v)).Adj (Sum.inl a) (Sum.inl c) := by
      rw [subdivideEdge_adj_inl_inl]
      refine ⟨hac, fun heq ↦ ?_⟩
      have ha : a ∈ hT.splitSide u v := hsupp a (Walk.start_mem_support _)
      have hc : c ∈ hT.splitSide u v := hsupp c
        ((Walk.support_cons hac q').symm ▸ List.mem_cons_of_mem _ (Walk.start_mem_support _))
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hT.notMem_splitSide_of_adj hadj hc
      · exact hT.notMem_splitSide_of_adj hadj ha
    Walk.cons hac' (liftWalkSubdivide hT hadj q' fun z hz ↦
      hsupp z ((Walk.support_cons hac q').symm ▸ List.mem_cons_of_mem _ hz))

private lemma liftWalkSubdivide_length {u v : V} (hT : T.IsTree) (hadj : T.Adj u v) :
    ∀ {a b : V} (q : T.Walk a b) (hq : ∀ z ∈ q.support, z ∈ hT.splitSide u v),
      (liftWalkSubdivide hT hadj q hq).length = q.length
  | _, _, .nil, _ => rfl
  | _, _, .cons _ q', hq => by
    rw [liftWalkSubdivide, Walk.length_cons, Walk.length_cons, liftWalkSubdivide_length hT hadj q']

private lemma liftWalkSubdivide_support {u v : V} (hT : T.IsTree) (hadj : T.Adj u v) :
    ∀ {a b : V} (q : T.Walk a b) (hq : ∀ z ∈ q.support, z ∈ hT.splitSide u v),
      (liftWalkSubdivide hT hadj q hq).support = q.support.map Sum.inl
  | _, _, .nil, _ => rfl
  | _, _, .cons _ q', hq => by
    rw [liftWalkSubdivide, Walk.support_cons, Walk.support_cons, List.map_cons,
      liftWalkSubdivide_support hT hadj q']

private lemma liftWalkSubdivide_isPath {u v : V} (hT : T.IsTree) (hadj : T.Adj u v)
    {a b : V} {q : T.Walk a b} (hp : q.IsPath)
    (hq : ∀ z ∈ q.support, z ∈ hT.splitSide u v) :
    (liftWalkSubdivide hT hadj q hq).IsPath := by
  rw [Walk.isPath_def, liftWalkSubdivide_support]
  exact hp.support_nodup.map Sum.inl_injective

private theorem isBridge_subdivideEdge_endpoint (hT : T.IsTree) {u v : V} (hadj : T.Adj u v) :
    (T.subdivideEdge s(u, v)).IsBridge s(Sum.inl u, Sum.inr ()) := by
  classical
  let T' := T.subdivideEdge s(u, v)
  rw [isBridge_iff]; rintro ⟨p⟩
  let f : V ⊕ Unit → Bool
    | Sum.inl w => decide (w ∈ hT.splitSide u v)
    | Sum.inr () => false
  have hf : ∀ {c d} (q : (T'.deleteEdges {s(Sum.inl u, Sum.inr ())}).Walk c d), f c = f d := by
    intro c d q
    induction q with
    | nil => rfl
    | @cons c d _ hcd _ ih =>
      refine Eq.trans ?_ ih
      rw [deleteEdges_adj] at hcd
      rcases c with x' | ⟨⟩ <;> rcases d with y' | ⟨⟩
      · have h1 := (subdivideEdge_adj_inl_inl T s(u, v) x' y').mp hcd.1
        simp only [f]
        by_cases hx' : x' ∈ hT.splitSide u v <;> by_cases hy' : y' ∈ hT.splitSide u v
        · simp [hx', hy']
        · have hy'' : y' ∈ hT.splitSide v u := by rwa [← hT.compl_splitSide hadj]
          obtain ⟨rfl, rfl⟩ := hT.eq_endpoints_of_adj_of_mem_splitSide hadj h1.1 hx' hy''
          exact absurd rfl h1.2
        · have hx'' : x' ∈ hT.splitSide v u := by rwa [← hT.compl_splitSide hadj]
          obtain ⟨rfl, rfl⟩ := hT.eq_endpoints_of_adj_of_mem_splitSide hadj.symm h1.1 hx'' hy'
          exact absurd Sym2.eq_swap h1.2
        · simp [hx', hy']
      · have hmem := (subdivideEdge_adj_inl_inr T s(u, v) x' ()).mp hcd.1
        rcases Sym2.mem_iff.mp hmem with rfl | rfl
        · exact absurd rfl hcd.2
        · simp [f, hT.notMem_splitSide_of_adj hadj]
      · have hmem := (subdivideEdge_adj_inr_inl T s(u, v) () y').mp hcd.1
        rcases Sym2.mem_iff.mp hmem with rfl | rfl
        · exact absurd Sym2.eq_swap hcd.2
        · simp [f, hT.notMem_splitSide_of_adj hadj]
      · exact (subdivideEdge_adj_inr_inr T s(u, v) () () hcd.1).elim
  have heq := hf p
  simp [f, hT.self_mem_splitSide u v] at heq

/-- Elementary subdivision along an edge `u ~ v` of a tree `T` produces a tree. -/
theorem isTree_subdivideEdge (hT : T.IsTree) {u v : V} (hadj : T.Adj u v) :
    (T.subdivideEdge s(u, v)).IsTree := by
  let T' := T.subdivideEdge s(u, v)
  have hconn : T'.Connected := by
    refine (connected_iff _).mpr ⟨?_, ⟨Sum.inl u⟩⟩
    have hreach_inl : ∀ x y : V, T.Adj x y → T'.Reachable (Sum.inl x) (Sum.inl y) := by
      intro x y hxy
      by_cases he : s(x, y) = s(u, v)
      · have hxr : T'.Adj (Sum.inl x) (Sum.inr ()) :=
          (subdivideEdge_adj_inl_inr T s(u, v) x ()).mpr (he ▸ Sym2.mem_mk_left x y)
        have hry : T'.Adj (Sum.inr ()) (Sum.inl y) :=
          (subdivideEdge_adj_inr_inl T s(u, v) () y).mpr (he ▸ Sym2.mem_mk_right x y)
        exact hxr.reachable.trans hry.reachable
      · exact ((subdivideEdge_adj_inl_inl T s(u, v) x y).mpr ⟨hxy, he⟩).reachable
    have hwalk : ∀ x y : V, T'.Reachable (Sum.inl x) (Sum.inl y) := by
      intro x y
      obtain ⟨p⟩ := hT.connected x y
      induction p with
      | nil => exact Reachable.rfl
      | cons hac _ ih => exact (hreach_inl _ _ hac).trans ih
    have hu_r : T'.Adj (Sum.inl u) (Sum.inr ()) := by simp [T']
    intro a b
    rcases a with x | ⟨⟩ <;> rcases b with y | ⟨⟩
    · exact hwalk x y
    · exact (hwalk x u).trans hu_r.reachable
    · exact hu_r.symm.reachable.trans (hwalk u y)
    · exact Reachable.rfl
  refine ⟨hconn, isAcyclic_iff_forall_adj_isBridge.mpr fun a b hab ↦ ?_⟩
  rcases a with x | ⟨⟩ <;> rcases b with y | ⟨⟩
  · rw [subdivideEdge_adj_inl_inl] at hab
    rw [isBridge_iff]; rintro ⟨p⟩
    let r : V ⊕ Unit → V := Sum.elim id fun _ ↦ u
    have hproj : ∀ {c d} (q : (T'.deleteEdges {s(Sum.inl x, Sum.inl y)}).Walk c d),
        (T.deleteEdges {s(x, y)}).Reachable (r c) (r d) := by
      intro c d q
      induction q with
      | nil => exact Reachable.rfl
      | @cons c d _ hcd _ ih =>
        refine Reachable.trans ?_ ih
        rw [deleteEdges_adj] at hcd
        rcases c with x' | ⟨⟩ <;> rcases d with y' | ⟨⟩
        · have h1 := (subdivideEdge_adj_inl_inl T s(u, v) x' y').mp hcd.1
          exact Adj.reachable (deleteEdges_adj.mpr ⟨h1.1, fun h ↦
            hcd.2 (by simpa [r, Sym2.eq_iff] using h)⟩)
        · have hmem := (subdivideEdge_adj_inl_inr T s(u, v) x' ()).mp hcd.1
          rcases Sym2.mem_iff.mp hmem with rfl | rfl
          · exact Reachable.rfl
          · refine Adj.reachable (deleteEdges_adj.mpr ⟨hadj.symm, fun h ↦ ?_⟩)
            rw [Set.mem_singleton_iff, Sym2.eq_swap] at h
            exact hab.2 h.symm
        · have hmem := (subdivideEdge_adj_inr_inl T s(u, v) () y').mp hcd.1
          rcases Sym2.mem_iff.mp hmem with rfl | rfl
          · exact Reachable.rfl
          · refine Adj.reachable (deleteEdges_adj.mpr ⟨hadj, fun h ↦ ?_⟩)
            rw [Set.mem_singleton_iff] at h
            exact hab.2 h.symm
        · exact (subdivideEdge_adj_inr_inr T s(u, v) () () hcd.1).elim
    exact isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hab.1) (hproj p)
  · rw [subdivideEdge_adj_inl_inr] at hab
    rcases Sym2.mem_iff.mp hab with rfl | rfl
    · exact isBridge_subdivideEdge_endpoint hT hadj
    · simpa [Sym2.eq_swap] using isBridge_subdivideEdge_endpoint hT hadj.symm
  · rw [subdivideEdge_adj_inr_inl] at hab
    rw [Sym2.eq_swap (a := Sum.inr ())]
    rcases Sym2.mem_iff.mp hab with rfl | rfl
    · exact isBridge_subdivideEdge_endpoint hT hadj
    · simpa [Sym2.eq_swap] using isBridge_subdivideEdge_endpoint hT hadj.symm
  · exact (subdivideEdge_adj_inr_inr T s(u, v) () () hab).elim

/-- Distances in `T` and its edge-subdivision `T.subdivideEdge s(u, v)` agree whenever `x` and
`y` lie on the `u`-side of `u ~ v`. -/
theorem subdivideEdge_dist_same_side_left (hT : T.IsTree) {u v : V} (hadj : T.Adj u v)
    {x y : V} (hx : x ∈ hT.splitSide u v) (hy : y ∈ hT.splitSide u v) :
    (T.subdivideEdge s(u, v)).dist (Sum.inl x) (Sum.inl y) = T.dist x y := by
  have hT' := isTree_subdivideEdge hT hadj
  have hmem : ∀ z ∈ (hT.uniquePath x y).support, z ∈ hT.splitSide u v :=
    fun z hz ↦ mem_splitSide_of_mem_uniquePath hT hadj hx hy hz
  have hpath := liftWalkSubdivide_isPath hT hadj (hT.uniquePath_isPath x y) hmem
  rw [← hT'.uniquePath_length_eq_dist,
    ← hT'.uniquePath_eq_of_isPath hpath, liftWalkSubdivide_length,
    hT.uniquePath_length_eq_dist]

/-- Distances in `T` and its edge-subdivision `T.subdivideEdge s(u, v)` agree whenever `x` and
`y` lie on the `v`-side of `u ~ v`. -/
theorem subdivideEdge_dist_same_side_right (hT : T.IsTree) {u v : V} (hadj : T.Adj u v)
    {x y : V} (hx : x ∈ hT.splitSide v u) (hy : y ∈ hT.splitSide v u) :
    (T.subdivideEdge s(u, v)).dist (Sum.inl x) (Sum.inl y) = T.dist x y := by
  have hT' := isTree_subdivideEdge hT hadj.symm
  have hmem : ∀ z ∈ (hT.uniquePath x y).support, z ∈ hT.splitSide v u :=
    fun z hz ↦ mem_splitSide_of_mem_uniquePath hT hadj.symm hx hy hz
  have hpath := liftWalkSubdivide_isPath hT hadj.symm (hT.uniquePath_isPath x y) hmem
  have hsub : T.subdivideEdge s(v, u) = T.subdivideEdge s(u, v) := by rw [Sym2.eq_swap]
  rw [← hsub, ← hT'.uniquePath_length_eq_dist,
    ← hT'.uniquePath_eq_of_isPath hpath, liftWalkSubdivide_length,
    hT.uniquePath_length_eq_dist]

/-- When `x` and `y` lie on opposite sides of the root edge `u ~ v`, subdividing `u ~ v` increases
their path distance by `1`: $\delta'_{xy} = \delta_{xy} + 1$. -/
theorem subdivideEdge_dist_opp_side (hT : T.IsTree) {u v : V} (hadj : T.Adj u v)
    {x y : V} (hx : x ∈ hT.splitSide u v) (hy : y ∈ hT.splitSide v u) :
    (T.subdivideEdge s(u, v)).dist (Sum.inl x) (Sum.inl y) = T.dist x y + 1 := by
  have hT' := isTree_subdivideEdge hT hadj
  have hdisj := hT.disjoint_splitSide hadj
  have hdistT := dist_eq_add_one_add_of_opp_sides hT hadj hx hy
  have hmem1 : ∀ z ∈ (hT.uniquePath x u).support, z ∈ hT.splitSide u v :=
    fun z hz ↦ mem_splitSide_of_mem_uniquePath hT hadj hx (hT.self_mem_splitSide u v) hz
  have hmem2 : ∀ z ∈ (hT.uniquePath v y).support, z ∈ hT.splitSide v u :=
    fun z hz ↦ mem_splitSide_of_mem_uniquePath hT hadj.symm (hT.self_mem_splitSide v u) hy hz
  let q1 := liftWalkSubdivide hT hadj (hT.uniquePath x u) hmem1
  have hsub : T.subdivideEdge s(v, u) = T.subdivideEdge s(u, v) := by rw [Sym2.eq_swap]
  let q2_0 := liftWalkSubdivide hT hadj.symm (hT.uniquePath v y) hmem2
  let fhom : T.subdivideEdge s(v, u) →g T.subdivideEdge s(u, v) :=
    ⟨id, fun hab ↦ hsub ▸ hab⟩
  let q2 : (T.subdivideEdge s(u, v)).Walk (Sum.inl v) (Sum.inl y) := q2_0.map fhom
  have hq2_supp : q2.support = (hT.uniquePath v y).support.map Sum.inl := by
    simp [q2, fhom, q2_0, Walk.support_map, liftWalkSubdivide_support]
  have hq2_path : q2.IsPath := by
    rw [Walk.isPath_def, hq2_supp]
    exact (hT.uniquePath_isPath v y).support_nodup.map Sum.inl_injective
  have hur : (T.subdivideEdge s(u, v)).Adj (Sum.inl u) (Sum.inr ()) := by simp
  have hrv : (T.subdivideEdge s(u, v)).Adj (Sum.inr ()) (Sum.inl v) := by simp
  let mid : (T.subdivideEdge s(u, v)).Walk (Sum.inl u) (Sum.inl y) :=
    Walk.cons hur (Walk.cons hrv q2)
  have hmid_path : mid.IsPath := by
    rw [Walk.cons_isPath_iff, Walk.cons_isPath_iff]
    refine ⟨⟨hq2_path, fun hmem ↦ ?_⟩, fun hmem ↦ ?_⟩
    · rw [hq2_supp] at hmem
      rcases List.mem_map.mp hmem with ⟨_, _, hc⟩
      cases hc
    · simp only [Walk.support_cons, List.mem_cons] at hmem
      rcases hmem with h_eq | hmem'
      · cases h_eq
      · rw [hq2_supp] at hmem'
        rcases List.mem_map.mp hmem' with ⟨w, hw, hw_eq⟩
        have hwu : w = u := Sum.inl.inj hw_eq
        exact Set.disjoint_left.mp hdisj (hT.self_mem_splitSide u v) (hmem2 u (hwu ▸ hw))
  have hpT' : (q1.append mid).IsPath := by
    rw [Walk.isPath_append']
    refine ⟨(liftWalkSubdivide_isPath hT hadj (hT.uniquePath_isPath x u) hmem1).dropLast,
      hmid_path, ?_⟩
    intro z hz1 hz2
    have hdl := mem_dropLast_support_of_isPath
      (liftWalkSubdivide_isPath hT hadj (hT.uniquePath_isPath x u) hmem1) hz1
    have hz1_map : z ∈ (hT.uniquePath x u).support.map Sum.inl := by
      rw [← liftWalkSubdivide_support hT hadj (hT.uniquePath x u) hmem1]
      exact hdl.1
    rcases List.mem_map.mp hz1_map with ⟨w, hw, rfl⟩
    simp only [mid, Walk.support_cons, List.mem_cons] at hz2
    rcases hz2 with hwu | hwr | hzq2
    · exact hdl.2 hwu
    · cases hwr
    · rw [hq2_supp] at hzq2
      rcases List.mem_map.mp hzq2 with ⟨w', hw', hw'_eq⟩
      have hww' : w' = w := Sum.inl.inj hw'_eq
      subst hww'
      exact Set.disjoint_left.mp hdisj (hmem1 w' hw) (hmem2 w' hw')
  rw [← hT'.uniquePath_length_eq_dist, ← hT'.uniquePath_eq_of_isPath hpT',
    Walk.length_append, liftWalkSubdivide_length, hT.uniquePath_length_eq_dist]
  have hlen_mid : mid.length = 2 + q2_0.length := by
    simp only [mid, q2, Walk.length_cons, Walk.length_map]
    omega
  have hq2_len : q2_0.length = T.dist v y := by
    simp only [q2_0, liftWalkSubdivide_length, hT.uniquePath_length_eq_dist]
  omega

/-- Root-to-leaf distance in `T.subdivideEdge s(u, v)` from `Sum.inr ()` to `Sum.inl x` when
`x ∈ hT.splitSide u v` equals `T.dist u x + 1`. -/
theorem subdivideEdge_dist_root_left (hT : T.IsTree) {u v : V} (hadj : T.Adj u v)
    {x : V} (hx : x ∈ hT.splitSide u v) :
    (T.subdivideEdge s(u, v)).dist (Sum.inr ()) (Sum.inl x) = T.dist u x + 1 := by
  have hT' := isTree_subdivideEdge hT hadj
  have hmem : ∀ z ∈ (hT.uniquePath u x).support, z ∈ hT.splitSide u v :=
    fun z hz ↦ mem_splitSide_of_mem_uniquePath hT hadj (hT.self_mem_splitSide u v) hx hz
  let q := liftWalkSubdivide hT hadj (hT.uniquePath u x) hmem
  have hq_path : q.IsPath :=
    liftWalkSubdivide_isPath hT hadj (hT.uniquePath_isPath u x) hmem
  have hru : (T.subdivideEdge s(u, v)).Adj (Sum.inr ()) (Sum.inl u) := by simp
  have hpath : (Walk.cons hru q).IsPath := by
    rw [Walk.cons_isPath_iff]
    refine ⟨hq_path, fun hm ↦ ?_⟩
    rw [liftWalkSubdivide_support] at hm
    rcases List.mem_map.mp hm with ⟨_, _, hc⟩
    cases hc
  rw [← hT'.uniquePath_length_eq_dist, ← hT'.uniquePath_eq_of_isPath hpath,
    Walk.length_cons, liftWalkSubdivide_length, hT.uniquePath_length_eq_dist]

end SubdivideDistance

/-! ### 3. Induced Rooted `BinaryTreeShape` of an Unrooted Full Binary Tree -/

section RootShape

variable {V : Type*}

private theorem splitSide_subset_of_adj_ne {T : SimpleGraph V} (hT : T.IsTree)
    {p w c : V} (hpw : T.Adj p w) (hwc : T.Adj w c) (hcp : c ≠ p) :
    hT.splitSide c w ⊆ hT.splitSide w p := by
  intro z hz
  by_contra hz_not
  have hzp : z ∈ hT.splitSide p w := by
    rwa [← hT.compl_splitSide hpw.symm]
  rw [hT.mem_splitSide_iff_dist_lt hwc.symm, T.dist_comm (u := z) (v := c),
    T.dist_comm (u := z) (v := w)] at hz
  rw [hT.mem_splitSide_iff_dist_lt hpw, T.dist_comm (u := z) (v := p),
    T.dist_comm (u := z) (v := w)] at hzp
  have hdist_c : T.dist z w = T.dist z c + 1 := by
    have h1 := hT.dist_eq_dist_add_one_of_adj z hwc
    rw [T.dist_comm (u := z) (v := c), T.dist_comm (u := z) (v := w)] at h1 ⊢
    rcases h1 with h | h <;> omega
  have hdist_p : T.dist z w = T.dist z p + 1 := by
    have h1 := hT.dist_eq_dist_add_one_of_adj z hpw.symm
    rw [T.dist_comm (u := z) (v := p), T.dist_comm (u := z) (v := w)] at h1 ⊢
    rcases h1 with h | h <;> omega
  have hc_child : hT.IsChild z c w := (hT.isChild_iff_adj_and_dist_eq).mpr ⟨hwc.symm, hdist_c⟩
  have hp_child : hT.IsChild z p w := (hT.isChild_iff_adj_and_dist_eq).mpr ⟨hpw, hdist_p⟩
  exact hcp (hc_child.unique_parent hp_child)

private theorem dist_eq_add_one_of_mem_splitSide {T : SimpleGraph V} (hT : T.IsTree)
    {w c z : V} (hwc : T.Adj w c) (hz : z ∈ hT.splitSide c w) :
    T.dist w z = T.dist c z + 1 := by
  rw [hT.mem_splitSide_iff_dist_lt hwc.symm, T.dist_comm (u := z) (v := c),
    T.dist_comm (u := z) (v := w)] at hz
  rcases hT.dist_eq_dist_add_one_of_adj z hwc with h | h <;>
    rw [T.dist_comm (u := z) (v := w), T.dist_comm (u := z) (v := c)] at h <;> omega

private theorem dist_eq_add_two_of_disjoint_children {T : SimpleGraph V} (hT : T.IsTree)
    {w c₁ c₂ x y : V} (hc₁ : T.Adj w c₁) (hc₂ : T.Adj w c₂) (hne : c₁ ≠ c₂)
    (hx : x ∈ hT.splitSide c₁ w) (hy : y ∈ hT.splitSide c₂ w) :
    T.dist x y = T.dist c₁ x + T.dist c₂ y + 2 := by
  have hdisj : Disjoint (hT.splitSide c₁ w) (hT.splitSide c₂ w) := by
    rw [Set.disjoint_left]
    intro z hz1 hz2
    have h1 := dist_eq_add_one_of_mem_splitSide hT hc₁ hz1
    have h2 := dist_eq_add_one_of_mem_splitSide hT hc₂ hz2
    have hc1_child : hT.IsChild z c₁ w := (hT.isChild_iff_adj_and_dist_eq).mpr
      ⟨hc₁.symm, by rw [T.dist_comm (u := z) (v := w), T.dist_comm (u := z) (v := c₁)]; exact h1⟩
    have hc2_child : hT.IsChild z c₂ w := (hT.isChild_iff_adj_and_dist_eq).mpr
      ⟨hc₂.symm, by rw [T.dist_comm (u := z) (v := w), T.dist_comm (u := z) (v := c₂)]; exact h2⟩
    exact hne (hc1_child.unique_parent hc2_child)
  have hmem1 : ∀ z ∈ (hT.uniquePath x c₁).support, z ∈ hT.splitSide c₁ w :=
    fun z hz ↦ mem_splitSide_of_mem_uniquePath hT hc₁.symm hx (hT.self_mem_splitSide c₁ w) hz
  have hmem2 : ∀ z ∈ (hT.uniquePath c₂ y).support, z ∈ hT.splitSide c₂ w :=
    fun z hz ↦ mem_splitSide_of_mem_uniquePath hT hc₂.symm (hT.self_mem_splitSide c₂ w) hy hz
  have hp : ((hT.uniquePath x c₁).append (Walk.cons hc₁.symm (Walk.cons hc₂
      (hT.uniquePath c₂ y)))).IsPath := by
    rw [Walk.isPath_append']
    refine ⟨(hT.uniquePath_isPath x c₁).dropLast, ?_, ?_⟩
    · rw [Walk.cons_isPath_iff, Walk.cons_isPath_iff]
      refine ⟨⟨hT.uniquePath_isPath c₂ y,
        fun hw ↦ hT.notMem_splitSide_of_adj hc₂.symm (hmem2 w hw)⟩, fun hm ↦ ?_⟩
      simp only [Walk.support_cons, List.mem_cons] at hm
      rcases hm with h | hm'
      · exact hc₁.ne h.symm
      · exact Set.disjoint_left.mp hdisj (hT.self_mem_splitSide c₁ w) (hmem2 c₁ hm')
    · intro z hz1 hz2
      have hdl := mem_dropLast_support_of_isPath (hT.uniquePath_isPath x c₁) hz1
      simp only [Walk.support_cons, List.mem_cons] at hz2
      rcases hz2 with rfl | rfl | hz2'
      · exact hdl.2 rfl
      · exact hT.notMem_splitSide_of_adj hc₁.symm (hmem1 z hdl.1)
      · exact Set.disjoint_left.mp hdisj (hmem1 z hdl.1) (hmem2 z hz2')
  rw [← hT.uniquePath_length_eq_dist x y, ← hT.uniquePath_eq_of_isPath hp,
    Walk.length_append, Walk.length_cons, Walk.length_cons, hT.uniquePath_length_eq_dist,
    hT.uniquePath_length_eq_dist, T.dist_comm (u := x) (v := c₁)]
  omega

private theorem card_splitSide_lt_of_adj_ne [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    {p w c : V} (hpw : T.Adj p w) (hwc : T.Adj w c) (hcp : c ≠ p) :
    Nat.card {z : V // z ∈ hT.splitSide c w} < Nat.card {z : V // z ∈ hT.splitSide w p} := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hsub := splitSide_subset_of_adj_ne hT hpw hwc hcp
  have hle : (Finset.univ.filter fun z : V ↦ z ∈ hT.splitSide c w) ⊂
      (Finset.univ.filter fun z : V ↦ z ∈ hT.splitSide w p) := by
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT.self_mem_splitSide w p⟩, ?_⟩
      simp [hT.notMem_splitSide_of_adj hwc.symm]
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      exact hsub hz
  simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype] using Finset.card_lt_card hle

variable [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
private theorem mem_splitSide_of_degree_one {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) {p w : V} (hpw : T.Adj p w) (hdeg : T.degree w = 1) {z : V} :
    z ∈ hT.splitSide w p ↔ z = w := by
  constructor
  · intro hz
    by_contra hne
    let q := hT.uniquePath w z
    have hq_ne : ¬q.Nil := Walk.not_nil_of_ne (Ne.symm hne)
    let c := q.snd
    have hwc : T.Adj w c := q.adj_snd hq_ne
    have hcp : c = p := by
      have hp_mem : p ∈ T.neighborFinset w := (mem_neighborFinset T w p).mpr hpw.symm
      have hc_mem : c ∈ T.neighborFinset w := (mem_neighborFinset T w c).mpr hwc
      rw [← T.card_neighborFinset_eq_degree] at hdeg
      exact Finset.card_le_one.mp (by omega) c hc_mem p hp_mem
    have hp_supp : p ∈ q.support := by
      rw [← hcp]
      exact q.getVert_mem_support 1
    have hadd := hT.dist_add_dist_eq_of_mem_uniquePath_support hp_supp
    rw [dist_eq_one_iff_adj.mpr hpw.symm] at hadd
    rw [hT.mem_splitSide_iff_dist_lt hpw.symm, T.dist_comm (u := z) (v := w),
      T.dist_comm (u := z) (v := p)] at hz
    omega
  · intro hzw
    rw [hzw]
    exact hT.self_mem_splitSide w p

private theorem splitSide_partition_of_degree_three {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) {p w c₁ c₂ : V} (hpw : T.Adj p w)
    (herase : (T.neighborFinset w).erase p = {c₁, c₂}) (hne : c₁ ≠ c₂) :
    hT.splitSide w p = insert w (hT.splitSide c₁ w ∪ hT.splitSide c₂ w) ∧
      Disjoint (hT.splitSide c₁ w) (hT.splitSide c₂ w) ∧
      T.Adj w c₁ ∧ c₁ ≠ p ∧ T.Adj w c₂ ∧ c₂ ≠ p := by
  have hc1_mem : c₁ ∈ (T.neighborFinset w).erase p := herase ▸ Finset.mem_insert_self _ _
  have hc2_mem : c₂ ∈ (T.neighborFinset w).erase p :=
    herase ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hc1_adj : T.Adj w c₁ := (mem_neighborFinset T w c₁).mp (Finset.mem_of_mem_erase hc1_mem)
  have hc2_adj : T.Adj w c₂ := (mem_neighborFinset T w c₂).mp (Finset.mem_of_mem_erase hc2_mem)
  have hc1_ne : c₁ ≠ p := Finset.ne_of_mem_erase hc1_mem
  have hc2_ne : c₂ ≠ p := Finset.ne_of_mem_erase hc2_mem
  have hdisj : Disjoint (hT.splitSide c₁ w) (hT.splitSide c₂ w) := by
    rw [Set.disjoint_left]
    intro z hz1 hz2
    rw [hT.mem_splitSide_iff_dist_lt hc1_adj.symm] at hz1
    rw [hT.mem_splitSide_iff_dist_lt hc2_adj.symm] at hz2
    have h1 : T.dist z w = T.dist z c₁ + 1 := by
      rcases hT.dist_eq_dist_add_one_of_adj z hc1_adj with h | h <;> omega
    have h2 : T.dist z w = T.dist z c₂ + 1 := by
      rcases hT.dist_eq_dist_add_one_of_adj z hc2_adj with h | h <;> omega
    have hc1_child : hT.IsChild z c₁ w := (hT.isChild_iff_adj_and_dist_eq).mpr ⟨hc1_adj.symm, h1⟩
    have hc2_child : hT.IsChild z c₂ w := (hT.isChild_iff_adj_and_dist_eq).mpr ⟨hc2_adj.symm, h2⟩
    exact hne (hc1_child.unique_parent hc2_child)
  refine ⟨?_, hdisj, hc1_adj, hc1_ne, hc2_adj, hc2_ne⟩
  ext z
  simp only [Set.mem_insert_iff, Set.mem_union]
  constructor
  · intro hz
    by_cases hzw : z = w
    · exact Or.inl hzw
    · right
      let q := hT.uniquePath w z
      have hq_ne : ¬q.Nil := Walk.not_nil_of_ne (Ne.symm hzw)
      let c := q.snd
      have hwc : T.Adj w c := q.adj_snd hq_ne
      have hc_supp : c ∈ q.support := q.getVert_mem_support 1
      have hadd := hT.dist_add_dist_eq_of_mem_uniquePath_support hc_supp
      rw [dist_eq_one_iff_adj.mpr hwc] at hadd
      have hcp : c ≠ p := by
        intro hcp_eq
        rw [← hcp_eq] at hpw hz
        rw [hT.mem_splitSide_iff_dist_lt hpw.symm, T.dist_comm (u := z) (v := w),
          T.dist_comm (u := z) (v := c)] at hz
        omega
      have hc_erase : c ∈ (T.neighborFinset w).erase p :=
        Finset.mem_erase.mpr ⟨hcp, (mem_neighborFinset T w c).mpr hwc⟩
      rw [herase, Finset.mem_insert, Finset.mem_singleton] at hc_erase
      rcases hc_erase with rfl | rfl
      · left
        rw [hT.mem_splitSide_iff_dist_lt hc1_adj.symm, T.dist_comm (u := z) (v := c),
          T.dist_comm (u := z) (v := w)]
        omega
      · right
        rw [hT.mem_splitSide_iff_dist_lt hc2_adj.symm, T.dist_comm (u := z) (v := c),
          T.dist_comm (u := z) (v := w)]
        omega
  · intro h
    rcases h with hzw | hz1 | hz2
    · rw [hzw]
      exact hT.self_mem_splitSide w p
    · exact splitSide_subset_of_adj_ne hT hpw hc1_adj hc1_ne hz1
    · exact splitSide_subset_of_adj_ne hT hpw hc2_adj hc2_ne hz2

private noncomputable def sideShapeAux (T : SimpleGraph V) [DecidableRel T.Adj]
    (hT : T.IsTree) (hfull : ∀ x : V, T.degree x = 1 ∨ T.degree x = 3)
    (w p : V) (hpw : T.Adj p w) :
    {t : BinaryTreeShape V //
      t.leafLabels.Nodup ∧
      (∀ x, x ∈ t.leafLabels ↔ x ∈ hT.splitSide w p ∧ T.degree x = 1) ∧
      (∀ x ∈ t.leafLabels, t.leafDepth x = T.dist w x) ∧
      (∀ x ∈ t.leafLabels, ∀ y ∈ t.leafLabels, t.leafDist x y = T.dist x y)} := by
  classical
  by_cases h1 : T.degree w = 1
  · refine ⟨.leaf w, by simp, fun x ↦ ?_, fun x hx ↦ ?_, fun x hx y hy ↦ ?_⟩
    · rw [BinaryTreeShape.leafLabels_leaf, List.mem_singleton,
        mem_splitSide_of_degree_one hT hpw h1]
      exact ⟨fun h ↦ ⟨h, h ▸ h1⟩, fun h ↦ h.1⟩
    · rw [BinaryTreeShape.leafLabels_leaf, List.mem_singleton] at hx
      subst hx; simp
    · rw [BinaryTreeShape.leafLabels_leaf, List.mem_singleton] at hx hy
      subst hx; subst hy; simp
  · have h3 : T.degree w = 3 := (hfull w).resolve_left h1
    have hp_mem : p ∈ T.neighborFinset w := (mem_neighborFinset T w p).mpr hpw.symm
    have herase_card : ((T.neighborFinset w).erase p).card = 2 := by
      rw [Finset.card_erase_of_mem hp_mem, T.card_neighborFinset_eq_degree, h3]
    have hex := Finset.card_eq_two.mp herase_card
    let c₁ := Classical.choose hex
    have hex₁ := Classical.choose_spec hex
    let c₂ := Classical.choose hex₁
    have hpair : c₁ ≠ c₂ ∧ (T.neighborFinset w).erase p = {c₁, c₂} :=
      Classical.choose_spec hex₁
    obtain ⟨hpart, hdisj, hc1_adj, hc1_ne, hc2_adj, hc2_ne⟩ :=
      splitSide_partition_of_degree_three hT hpw hpair.2 hpair.1
    have _hlt1 := card_splitSide_lt_of_adj_ne hT hpw hc1_adj hc1_ne
    have _hlt2 := card_splitSide_lt_of_adj_ne hT hpw hc2_adj hc2_ne
    obtain ⟨l, hl_nodup, hl_mem, hl_depth, hl_dist⟩ := sideShapeAux T hT hfull c₁ w hc1_adj
    obtain ⟨r, hr_nodup, hr_mem, hr_depth, hr_dist⟩ := sideShapeAux T hT hfull c₂ w hc2_adj
    have hnodup : (.branch l r : BinaryTreeShape V).leafLabels.Nodup := by
      rw [BinaryTreeShape.leafLabels_branch, List.nodup_append]
      refine ⟨hl_nodup, hr_nodup, fun a hal b hbr hab ↦ ?_⟩
      subst hab
      exact Set.disjoint_left.mp hdisj ((hl_mem a).mp hal).1 ((hr_mem a).mp hbr).1
    refine ⟨.branch l r, hnodup, fun x ↦ ?_, fun x hx ↦ ?_, fun x hx y hy ↦ ?_⟩
    · rw [BinaryTreeShape.leafLabels_branch, List.mem_append, hl_mem x, hr_mem x, hpart,
        Set.mem_insert_iff, Set.mem_union]
      constructor
      · rintro (⟨hx1, hdx⟩ | ⟨hx2, hdx⟩)
        · exact ⟨Or.inr (Or.inl hx1), hdx⟩
        · exact ⟨Or.inr (Or.inr hx2), hdx⟩
      · rintro ⟨rfl | hx1 | hx2, hdx⟩
        · omega
        · exact Or.inl ⟨hx1, hdx⟩
        · exact Or.inr ⟨hx2, hdx⟩
    · rw [BinaryTreeShape.leafLabels_branch, List.mem_append] at hx
      rcases hx with hxl | hxr
      · rw [BinaryTreeShape.leafDepth_branch_of_mem_left hxl, hl_depth x hxl,
          dist_eq_add_one_of_mem_splitSide hT hc1_adj ((hl_mem x).mp hxl).1]
      · rw [BinaryTreeShape.leafDepth_branch_of_mem_right hnodup hxr, hr_depth x hxr,
          dist_eq_add_one_of_mem_splitSide hT hc2_adj ((hr_mem x).mp hxr).1]
    · rw [BinaryTreeShape.leafLabels_branch, List.mem_append] at hx hy
      rcases hx with hxl | hxr <;> rcases hy with hyl | hyr
      · rw [BinaryTreeShape.leafDist_branch_left_left hxl hyl, hl_dist x hxl y hyl]
      · rw [BinaryTreeShape.leafDist_branch_left_right hnodup hxl hyr, hl_depth x hxl,
          hr_depth y hyr]
        exact (dist_eq_add_two_of_disjoint_children hT hc1_adj hc2_adj hpair.1
          ((hl_mem x).mp hxl).1 ((hr_mem y).mp hyr).1).symm
      · rw [BinaryTreeShape.leafDist_branch_right_left hnodup hxr hyl, hr_depth x hxr,
          hl_depth y hyl]
        exact (dist_eq_add_two_of_disjoint_children hT hc2_adj hc1_adj hpair.1.symm
          ((hr_mem x).mp hxr).1 ((hl_mem y).mp hyl).1).symm
      · rw [BinaryTreeShape.leafDist_branch_right_right hnodup hxr hyr, hr_dist x hxr y hyr]
termination_by Nat.card {z : V // z ∈ hT.splitSide w p}

/-- Rooted `BinaryTreeShape V` obtained by rooting a full binary unrooted tree `T` at the
midpoint of an edge `u ~ v`. -/
noncomputable def rootShape {T : SimpleGraph V} [DecidableRel T.Adj]
    (hfull : IsFullBinaryTree T) {u v : V} (hadj : T.Adj u v) : BinaryTreeShape V :=
  .branch
    (sideShapeAux T hfull.isTree hfull.degree_eq u v hadj.symm).1
    (sideShapeAux T hfull.isTree hfull.degree_eq v u hadj).1

/-- The leaf labels of `rootShape hfull hadj` are duplicate-free. -/
theorem nodup_leafLabels_rootShape {T : SimpleGraph V} [DecidableRel T.Adj]
    (hfull : IsFullBinaryTree T) {u v : V} (hadj : T.Adj u v) :
    (rootShape hfull hadj).leafLabels.Nodup := by
  let sl := sideShapeAux T hfull.isTree hfull.degree_eq u v hadj.symm
  let sr := sideShapeAux T hfull.isTree hfull.degree_eq v u hadj
  change (.branch sl.1 sr.1 : BinaryTreeShape V).leafLabels.Nodup
  rw [BinaryTreeShape.leafLabels_branch, List.nodup_append]
  refine ⟨sl.2.1, sr.2.1, fun a hal b hbr hab ↦ ?_⟩
  subst hab
  exact Set.disjoint_left.mp (hfull.isTree.disjoint_splitSide hadj)
    ((sl.2.2.1 a).mp hal).1 ((sr.2.2.1 a).mp hbr).1

/-- The leaves of `rootShape hfull hadj` are precisely `T.leaves`. -/
theorem mem_leafLabels_rootShape_iff {T : SimpleGraph V} [DecidableRel T.Adj]
    (hfull : IsFullBinaryTree T) {u v : V} (hadj : T.Adj u v) {x : V} :
    x ∈ (rootShape hfull hadj).leafLabels ↔ x ∈ T.leaves := by
  let sl := sideShapeAux T hfull.isTree hfull.degree_eq u v hadj.symm
  let sr := sideShapeAux T hfull.isTree hfull.degree_eq v u hadj
  change x ∈ (.branch sl.1 sr.1 : BinaryTreeShape V).leafLabels ↔ x ∈ T.leaves
  rw [BinaryTreeShape.leafLabels_branch, List.mem_append, sl.2.2.1 x, sr.2.2.1 x, mem_leaves_iff]
  constructor
  · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
  · intro h
    by_cases hxu : x ∈ hfull.isTree.splitSide u v
    · exact Or.inl ⟨hxu, h⟩
    · have hxv : x ∈ hfull.isTree.splitSide v u := by rwa [← hfull.isTree.compl_splitSide hadj]
      exact Or.inr ⟨hxv, h⟩

/-- Depth of any leaf `x` in `rootShape hfull hadj` equals its distance from the subdivision root
`Sum.inr ()` in `T.subdivideEdge s(u, v)`. -/
theorem leafDepth_rootShape {T : SimpleGraph V} [DecidableRel T.Adj]
    (hfull : IsFullBinaryTree T) {u v : V} (hadj : T.Adj u v) {x : V}
    (hx : x ∈ (rootShape hfull hadj).leafLabels) :
    (rootShape hfull hadj).leafDepth x =
      (T.subdivideEdge s(u, v)).dist (Sum.inr ()) (Sum.inl x) := by
  let sl := sideShapeAux T hfull.isTree hfull.degree_eq u v hadj.symm
  let sr := sideShapeAux T hfull.isTree hfull.degree_eq v u hadj
  have hnodup := nodup_leafLabels_rootShape hfull hadj
  change (.branch sl.1 sr.1 : BinaryTreeShape V).leafDepth x = _
  change x ∈ (.branch sl.1 sr.1 : BinaryTreeShape V).leafLabels at hx
  rw [BinaryTreeShape.leafLabels_branch, List.mem_append] at hx
  rcases hx with hxl | hxr
  · rw [BinaryTreeShape.leafDepth_branch_of_mem_left hxl, sl.2.2.2.1 x hxl,
      subdivideEdge_dist_root_left hfull.isTree hadj ((sl.2.2.1 x).mp hxl).1]
  · have hsub : T.subdivideEdge s(u, v) = T.subdivideEdge s(v, u) := by rw [Sym2.eq_swap]
    rw [BinaryTreeShape.leafDepth_branch_of_mem_right hnodup hxr, sr.2.2.2.1 x hxr, hsub,
      subdivideEdge_dist_root_left hfull.isTree hadj.symm ((sr.2.2.1 x).mp hxr).1]

/-- Path distance between two leaves `x, y` in `rootShape hfull hadj` equals their distance in the
edge-subdivision tree `T.subdivideEdge s(u, v)`. -/
theorem leafDist_rootShape {T : SimpleGraph V} [DecidableRel T.Adj]
    (hfull : IsFullBinaryTree T) {u v : V} (hadj : T.Adj u v) {x y : V}
    (hx : x ∈ (rootShape hfull hadj).leafLabels) (hy : y ∈ (rootShape hfull hadj).leafLabels) :
    (rootShape hfull hadj).leafDist x y =
      (T.subdivideEdge s(u, v)).dist (Sum.inl x) (Sum.inl y) := by
  let sl := sideShapeAux T hfull.isTree hfull.degree_eq u v hadj.symm
  let sr := sideShapeAux T hfull.isTree hfull.degree_eq v u hadj
  have hnodup := nodup_leafLabels_rootShape hfull hadj
  change (.branch sl.1 sr.1 : BinaryTreeShape V).leafDist x y = _
  change x ∈ (.branch sl.1 sr.1 : BinaryTreeShape V).leafLabels at hx
  change y ∈ (.branch sl.1 sr.1 : BinaryTreeShape V).leafLabels at hy
  rw [BinaryTreeShape.leafLabels_branch, List.mem_append] at hx hy
  rcases hx with hxl | hxr <;> rcases hy with hyl | hyr
  · rw [BinaryTreeShape.leafDist_branch_left_left hxl hyl, sl.2.2.2.2 x hxl y hyl,
      subdivideEdge_dist_same_side_left hfull.isTree hadj ((sl.2.2.1 x).mp hxl).1
        ((sl.2.2.1 y).mp hyl).1]
  · rw [BinaryTreeShape.leafDist_branch_left_right hnodup hxl hyr, sl.2.2.2.1 x hxl,
      sr.2.2.2.1 y hyr,
      subdivideEdge_dist_opp_side hfull.isTree hadj ((sl.2.2.1 x).mp hxl).1
        ((sr.2.2.1 y).mp hyr).1,
      dist_eq_add_one_add_of_opp_sides hfull.isTree hadj ((sl.2.2.1 x).mp hxl).1
        ((sr.2.2.1 y).mp hyr).1,
      T.dist_comm (u := u) (v := x)]
    omega
  · have hsub : T.subdivideEdge s(u, v) = T.subdivideEdge s(v, u) := by rw [Sym2.eq_swap]
    rw [BinaryTreeShape.leafDist_branch_right_left hnodup hxr hyl, sr.2.2.2.1 x hxr,
      sl.2.2.2.1 y hyl, hsub,
      subdivideEdge_dist_opp_side hfull.isTree hadj.symm ((sr.2.2.1 x).mp hxr).1
        ((sl.2.2.1 y).mp hyl).1,
      dist_eq_add_one_add_of_opp_sides hfull.isTree hadj.symm ((sr.2.2.1 x).mp hxr).1
        ((sl.2.2.1 y).mp hyl).1,
      T.dist_comm (u := v) (v := x)]
    omega
  · rw [BinaryTreeShape.leafDist_branch_right_right hnodup hxr hyr, sr.2.2.2.2 x hxr y hyr,
      subdivideEdge_dist_same_side_right hfull.isTree hadj ((sr.2.2.1 x).mp hxr).1
        ((sr.2.2.1 y).mp hyr).1]

/-- For leaves `x, y` of `rootShape hfull hadj`, `lcaDepth = 0` iff `x` and `y` lie on opposite
sides of the root edge `u ~ v`. -/
theorem lcaDepth_rootShape_eq_zero_iff {T : SimpleGraph V} [DecidableRel T.Adj]
    (hfull : IsFullBinaryTree T) {u v : V} (hadj : T.Adj u v) {x y : V}
    (hx : x ∈ (rootShape hfull hadj).leafLabels) (hy : y ∈ (rootShape hfull hadj).leafLabels) :
    lcaDepth (rootShape hfull hadj) x y = 0 ↔
      (x ∈ hfull.isTree.splitSide u v ∧ y ∈ hfull.isTree.splitSide v u) ∨
        (x ∈ hfull.isTree.splitSide v u ∧ y ∈ hfull.isTree.splitSide u v) := by
  let sl := sideShapeAux T hfull.isTree hfull.degree_eq u v hadj.symm
  let sr := sideShapeAux T hfull.isTree hfull.degree_eq v u hadj
  have hnodup := nodup_leafLabels_rootShape hfull hadj
  have hdisj := hfull.isTree.disjoint_splitSide hadj
  change lcaDepth (.branch sl.1 sr.1) x y = 0 ↔ _
  change x ∈ (.branch sl.1 sr.1 : BinaryTreeShape V).leafLabels at hx
  change y ∈ (.branch sl.1 sr.1 : BinaryTreeShape V).leafLabels at hy
  rw [BinaryTreeShape.leafLabels_branch, List.mem_append] at hx hy
  rcases hx with hxl | hxr <;> rcases hy with hyl | hyr
  · have hx1 := ((sl.2.2.1 x).mp hxl).1
    have hy1 := ((sl.2.2.1 y).mp hyl).1
    rw [lcaDepth_branch_left hxl hyl]
    constructor
    · intro h; omega
    · rintro (⟨_, hy2⟩ | ⟨hx2, _⟩)
      · exact absurd hy2 (Set.disjoint_left.mp hdisj hy1)
      · exact absurd hx2 (Set.disjoint_left.mp hdisj hx1)
  · have hx1 := ((sl.2.2.1 x).mp hxl).1
    have hy2 := ((sr.2.2.1 y).mp hyr).1
    rw [lcaDepth_branch_left_right hnodup hxl hyr]
    exact ⟨fun _ ↦ Or.inl ⟨hx1, hy2⟩, fun _ ↦ rfl⟩
  · have hx2 := ((sr.2.2.1 x).mp hxr).1
    have hy1 := ((sl.2.2.1 y).mp hyl).1
    rw [lcaDepth_branch_right_left hnodup hxr hyl]
    exact ⟨fun _ ↦ Or.inr ⟨hx2, hy1⟩, fun _ ↦ rfl⟩
  · have hx2 := ((sr.2.2.1 x).mp hxr).1
    have hy2 := ((sr.2.2.1 y).mp hyr).1
    rw [lcaDepth_branch_right hnodup hxr hyr]
    constructor
    · intro h; omega
    · rintro (⟨hx1, _⟩ | ⟨_, hy1⟩)
      · exact absurd hx1 (Set.disjoint_left.mp hdisj.symm hx2)
      · exact absurd hy1 (Set.disjoint_left.mp hdisj.symm hy2)

/-- `rootShape` always has at least one internal branch. -/
theorem one_le_numBranches_rootShape {T : SimpleGraph V} [DecidableRel T.Adj]
    (hfull : IsFullBinaryTree T) {u v : V} (hadj : T.Adj u v) :
    1 ≤ (rootShape hfull hadj).numBranches := by
  simp [rootShape, BinaryTreeShape.numBranches_branch]

private lemma mem_cherries_imp_leafDist_eq_two {α : Type*} [DecidableEq α] :
    ∀ {s : BinaryTreeShape α}, s.leafLabels.Nodup → ∀ {a b : α},
      ({a, b} : Finset α) ∈ s.cherries →
      a ∈ s.leafLabels ∧ b ∈ s.leafLabels ∧ a ≠ b ∧ s.leafDist a b = 2
  | .leaf _, _, _, _, hc => by simp at hc
  | .branch l r, hd, a, b, hc => by
    by_cases hch : ∃ x y, l = .leaf x ∧ r = .leaf y
    · rcases hch with ⟨x, y, rfl, rfl⟩
      simp only [BinaryTreeShape.cherries_cherry, Finset.mem_singleton] at hc
      rw [BinaryTreeShape.leafLabels_branch, BinaryTreeShape.leafLabels_leaf,
        BinaryTreeShape.leafLabels_leaf, List.singleton_append] at hd ⊢
      have hxy : x ≠ y := fun h ↦
        (List.nodup_cons.mp hd).1 (List.mem_singleton.mpr h)
      have hmem_a : a ∈ ({x, y} : Finset α) := hc ▸ Finset.mem_insert_self a {b}
      have hmem_b : b ∈ ({x, y} : Finset α) :=
        hc ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem_a hmem_b
      have hab : a ≠ b := by
        intro h
        subst h
        have hcard : ({a} : Finset α).card = ({x, y} : Finset α).card := by
          simpa using congrArg Finset.card hc
        rw [Finset.card_singleton, Finset.card_pair hxy] at hcard
        omega
      rcases hmem_a with rfl | rfl <;> rcases hmem_b with rfl | rfl
      · exact absurd rfl hab
      · refine ⟨by simp, by simp, hab, ?_⟩
        rw [BinaryTreeShape.leafDist_branch_left_right (by simpa using hd) (by simp) (by simp)]
        simp
      · refine ⟨by simp, by simp, hab, ?_⟩
        rw [BinaryTreeShape.leafDist_branch_right_left (by simpa using hd) (by simp) (by simp)]
        simp
      · exact absurd rfl hab
    · rw [BinaryTreeShape.cherries_branch_of_not_leaves hch, Finset.mem_union] at hc
      rw [BinaryTreeShape.leafLabels_branch, List.nodup_append] at hd
      rcases hc with hcl | hcr
      · obtain ⟨ha, hb, hab, hdist⟩ := mem_cherries_imp_leafDist_eq_two hd.1 hcl
        refine ⟨?_, ?_, hab, ?_⟩
        · rw [BinaryTreeShape.leafLabels_branch, List.mem_append]; exact Or.inl ha
        · rw [BinaryTreeShape.leafLabels_branch, List.mem_append]; exact Or.inl hb
        · rw [BinaryTreeShape.leafDist_branch_left_left ha hb, hdist]
      · obtain ⟨ha, hb, hab, hdist⟩ := mem_cherries_imp_leafDist_eq_two hd.2.1 hcr
        have hd' : (.branch l r : BinaryTreeShape α).leafLabels.Nodup := by
          rw [BinaryTreeShape.leafLabels_branch, List.nodup_append]; exact hd
        refine ⟨?_, ?_, hab, ?_⟩
        · rw [BinaryTreeShape.leafLabels_branch, List.mem_append]; exact Or.inr ha
        · rw [BinaryTreeShape.leafLabels_branch, List.mem_append]; exact Or.inr hb
        · rw [BinaryTreeShape.leafDist_branch_right_right hd' ha hb, hdist]

private lemma eq_leaf_of_leafDepth_eq_zero {α : Type*} [DecidableEq α] :
    ∀ {s : BinaryTreeShape α} {a : α},
      a ∈ s.leafLabels → s.leafDepth a = 0 → s = .leaf a
  | .leaf x, a, ha, _ => by
    rw [BinaryTreeShape.leafLabels_leaf, List.mem_singleton] at ha
    rw [ha]
  | .branch l r, a, _, hdep => by
    rw [BinaryTreeShape.leafDepth_branch] at hdep
    split_ifs at hdep

private lemma leafDist_eq_two_imp_mem_cherries {α : Type*} [DecidableEq α] :
    ∀ {s : BinaryTreeShape α}, s.leafLabels.Nodup → ∀ {a b : α},
      a ∈ s.leafLabels → b ∈ s.leafLabels → a ≠ b → s.leafDist a b = 2 →
      ({a, b} : Finset α) ∈ s.cherries
  | .leaf x, _, a, b, ha, hb, hab, _ => by
    rw [BinaryTreeShape.leafLabels_leaf, List.mem_singleton] at ha hb
    exact absurd (ha.trans hb.symm) hab
  | .branch l r, hd, a, b, ha, hb, hab, hdist => by
    have hd_app := hd
    rw [BinaryTreeShape.leafLabels_branch, List.nodup_append] at hd_app
    rw [BinaryTreeShape.leafLabels_branch, List.mem_append] at ha hb
    rcases ha with hal | har <;> rcases hb with hbl | hbr
    · rw [BinaryTreeShape.leafDist_branch_left_left hal hbl] at hdist
      exact BinaryTreeShape.cherries_left_subset l r
        (leafDist_eq_two_imp_mem_cherries hd_app.1 hal hbl hab hdist)
    · rw [BinaryTreeShape.leafDist_branch_left_right hd hal hbr] at hdist
      have hl : l = .leaf a := eq_leaf_of_leafDepth_eq_zero hal (by omega)
      have hr : r = .leaf b := eq_leaf_of_leafDepth_eq_zero hbr (by omega)
      subst hl; subst hr
      simp
    · rw [BinaryTreeShape.leafDist_branch_right_left hd har hbl] at hdist
      have hr : r = .leaf a := eq_leaf_of_leafDepth_eq_zero har (by omega)
      have hl : l = .leaf b := eq_leaf_of_leafDepth_eq_zero hbl (by omega)
      subst hl; subst hr
      simp [Finset.pair_comm]
    · rw [BinaryTreeShape.leafDist_branch_right_right hd har hbr] at hdist
      exact BinaryTreeShape.cherries_right_subset l r
        (leafDist_eq_two_imp_mem_cherries hd_app.2.1 har hbr hab hdist)

omit [DecidableEq V] in
private lemma not_adj_of_mem_leaves_of_three_le_card {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) (hcard : 3 ≤ Fintype.card V) {a b : V}
    (ha : a ∈ T.leaves) (hb : b ∈ T.leaves) : ¬ T.Adj a b := by
  classical
  intro hab
  rw [mem_leaves_iff] at ha hb
  have huniv : (Finset.univ : Finset V) ⊆ {a, b} := by
    intro z _
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_cases hza : z ∈ hT.splitSide a b
    · exact Or.inl ((mem_splitSide_of_degree_one hT hab.symm ha).mp hza)
    · have hzb : z ∈ hT.splitSide b a := by rwa [← hT.compl_splitSide hab]
      exact Or.inr ((mem_splitSide_of_degree_one hT hab hb).mp hzb)
  have hle : Fintype.card V ≤ 2 :=
    (Finset.card_le_card huniv).trans (Finset.card_insert_le a {b})
  omega

omit [DecidableEq V] in
private lemma same_side_of_dist_eq_two_of_mem_leaves {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) {u v a b : V} (hadj : T.Adj u v)
    (hu3 : T.degree u = 3) (hv3 : T.degree v = 3)
    (ha : a ∈ T.leaves) (hb : b ∈ T.leaves) (hdist : T.dist a b = 2) :
    (a ∈ hT.splitSide u v ∧ b ∈ hT.splitSide u v) ∨
      (a ∈ hT.splitSide v u ∧ b ∈ hT.splitSide v u) := by
  rw [mem_leaves_iff] at ha hb
  have hq_len : (hT.uniquePath a b).length = 2 := by
    rw [hT.uniquePath_length_eq_dist, hdist]
  have hsupp_mid : ∃ p : V, (hT.uniquePath a b).support = [a, p, b] := by
    generalize hq : hT.uniquePath a b = q at hq_len
    rcases q with _ | ⟨hac, _ | ⟨hcb, _ | _⟩⟩ <;> simp at hq_len
    exact ⟨_, rfl⟩
  obtain ⟨p, hp⟩ := hsupp_mid
  have not_opp : ∀ {x y : V}, T.Adj x y → T.degree x = 3 → T.degree y = 3 →
      a ∈ hT.splitSide x y → b ∉ hT.splitSide x y → False := by
    intro x y hxy hx3 hy3 hax hbx
    obtain ⟨hx_mem, hy_mem⟩ := exists_crossing_of_walk hT hxy hax hbx (hT.uniquePath a b)
    rw [hp, List.mem_cons, List.mem_cons, List.mem_singleton] at hx_mem hy_mem
    have hxp : x = p := by
      rcases hx_mem with rfl | rfl | rfl <;> [omega; rfl; omega]
    have hyp : y = p := by
      rcases hy_mem with rfl | rfl | rfl <;> [omega; rfl; omega]
    exact hxy.ne (hxp.trans hyp.symm)
  by_cases hau : a ∈ hT.splitSide u v <;> by_cases hbu : b ∈ hT.splitSide u v
  · exact Or.inl ⟨hau, hbu⟩
  · exact False.elim (not_opp hadj hu3 hv3 hau hbu)
  · have hav : a ∈ hT.splitSide v u := by rwa [← hT.compl_splitSide hadj]
    have hbv : b ∉ hT.splitSide v u :=
      Set.disjoint_left.mp (hT.disjoint_splitSide hadj) hbu
    exact False.elim (not_opp hadj.symm hv3 hu3 hav hbv)
  · have hav : a ∈ hT.splitSide v u := by rwa [← hT.compl_splitSide hadj]
    have hbv : b ∈ hT.splitSide v u := by rwa [← hT.compl_splitSide hadj]
    exact Or.inr ⟨hav, hbv⟩

/-- Under rooting along an internal edge `u ~ v` (both `u` and `v` of degree `3`) of a full
binary tree `T` with at least `3` vertices, `{a, b}` is a cherry of `rootShape hfull hadj` if
and only if `a` and `b` are distinct leaves of `T` at graph distance `2`. -/
theorem mem_cherries_rootShape_iff {T : SimpleGraph V} [DecidableRel T.Adj]
    (hfull : IsFullBinaryTree T) (hcard : 3 ≤ Fintype.card V) {u v : V} (hadj : T.Adj u v)
    (hu3 : T.degree u = 3) (hv3 : T.degree v = 3) {a b : V} :
    ({a, b} : Finset V) ∈ (rootShape hfull hadj).cherries ↔
      a ∈ T.leaves ∧ b ∈ T.leaves ∧ a ≠ b ∧ T.dist a b = 2 := by
  let t := rootShape hfull hadj
  have hd : t.leafLabels.Nodup := nodup_leafLabels_rootShape hfull hadj
  constructor
  · intro hc
    obtain ⟨ha_t, hb_t, hab, hdist_t⟩ := mem_cherries_imp_leafDist_eq_two hd hc
    have ha : a ∈ T.leaves := (mem_leafLabels_rootShape_iff hfull hadj).mp ha_t
    have hb : b ∈ T.leaves := (mem_leafLabels_rootShape_iff hfull hadj).mp hb_t
    refine ⟨ha, hb, hab, ?_⟩
    rw [leafDist_rootShape hfull hadj ha_t hb_t] at hdist_t
    by_cases hau : a ∈ hfull.isTree.splitSide u v <;> by_cases hbu : b ∈ hfull.isTree.splitSide u v
    · rwa [subdivideEdge_dist_same_side_left hfull.isTree hadj hau hbu] at hdist_t
    · have hbv : b ∈ hfull.isTree.splitSide v u := by
        rwa [← hfull.isTree.compl_splitSide hadj]
      rw [subdivideEdge_dist_opp_side hfull.isTree hadj hau hbv] at hdist_t
      have h1 : T.dist a b = 1 := by omega
      exact absurd (dist_eq_one_iff_adj.mp h1)
        (not_adj_of_mem_leaves_of_three_le_card hfull.isTree hcard ha hb)
    · have hav : a ∈ hfull.isTree.splitSide v u := by
        rwa [← hfull.isTree.compl_splitSide hadj]
      rw [SimpleGraph.dist_comm (u := Sum.inl a),
        subdivideEdge_dist_opp_side hfull.isTree hadj hbu hav, T.dist_comm] at hdist_t
      have h1 : T.dist a b = 1 := by omega
      exact absurd (dist_eq_one_iff_adj.mp h1)
        (not_adj_of_mem_leaves_of_three_le_card hfull.isTree hcard ha hb)
    · have hav : a ∈ hfull.isTree.splitSide v u := by
        rwa [← hfull.isTree.compl_splitSide hadj]
      have hbv : b ∈ hfull.isTree.splitSide v u := by
        rwa [← hfull.isTree.compl_splitSide hadj]
      rwa [subdivideEdge_dist_same_side_right hfull.isTree hadj hav hbv] at hdist_t
  · rintro ⟨ha, hb, hab, hdist⟩
    have ha_t : a ∈ t.leafLabels := (mem_leafLabels_rootShape_iff hfull hadj).mpr ha
    have hb_t : b ∈ t.leafLabels := (mem_leafLabels_rootShape_iff hfull hadj).mpr hb
    have hsame := same_side_of_dist_eq_two_of_mem_leaves hfull.isTree hadj hu3 hv3 ha hb hdist
    have hdist_t : t.leafDist a b = 2 := by
      rw [leafDist_rootShape hfull hadj ha_t hb_t]
      rcases hsame with ⟨hau, hbu⟩ | ⟨hav, hbv⟩
      · rw [subdivideEdge_dist_same_side_left hfull.isTree hadj hau hbu, hdist]
      · rw [subdivideEdge_dist_same_side_right hfull.isTree hadj hav hbv, hdist]
    exact leafDist_eq_two_imp_mem_cherries hd ha_t hb_t hab hdist_t

end RootShape

/-! ### 4. Unrooted Matrix Formulation (`main.tex:187-192`) and Quartet Witness -/

section UnrootedMatrixForm

/-- Unrooted BME telescoping coefficients (`main.tex:190-191`):
$\tilde{\beta}_0 = \tilde{\beta}_1 = 2$ and $\tilde{\beta}_k = 3 \cdot 4^{k-1}$ for $k \ge 2$. -/
@[expose] def unrootedBeta (k : ℕ) : ℝ :=
  if k ≤ 1 then 2 else 3 * (4 : ℝ) ^ (k - 1)

@[simp]
lemma unrootedBeta_zero : unrootedBeta 0 = 2 := by simp [unrootedBeta]

@[simp]
lemma unrootedBeta_one : unrootedBeta 1 = 2 := by simp [unrootedBeta]

lemma unrootedBeta_of_two_le {k : ℕ} (hk : 2 ≤ k) :
    unrootedBeta k = 3 * (4 : ℝ) ^ (k - 1) := by
  have hnot : ¬ (k ≤ 1) := by omega
  simp [unrootedBeta, hnot]

lemma unrootedBeta_of_two_le_eq_rootedBeta {k : ℕ} (hk : 2 ≤ k) :
    unrootedBeta k = rootedBeta k := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  simp [unrootedBeta_of_two_le hk, rootedBeta_succ]

theorem unrootedBeta_pos (k : ℕ) : 0 < unrootedBeta k := by
  by_cases hk : k ≤ 1
  · simp [unrootedBeta, hk]
  · rw [unrootedBeta_of_two_le (by omega)]; positivity

/-- Unrooted LCA weighting matrix $\tilde{\Sigma} = \sum_{k=0}^K \tilde{\beta}_k B^{(k)}$ for a
height bound `K ≥ treeHeight t`. -/
@[expose] noncomputable def sigmaUnrootedMatrix {α : Type*} [DecidableEq α] {n : ℕ}
    (t : BinaryTreeShape α) (leaf : Fin n → α) (K : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  ∑ k : Fin (K + 1), unrootedBeta k.1 • clusterMatrix t k.1 leaf

lemma sigmaUnrootedMatrix_def {α : Type*} [DecidableEq α] {n : ℕ}
    (t : BinaryTreeShape α) (leaf : Fin n → α) (K : ℕ) :
    sigmaUnrootedMatrix t leaf K =
      ∑ k : Fin (K + 1), unrootedBeta k.1 • clusterMatrix t k.1 leaf := rfl

/-- The unrooted LCA weighting matrix $\tilde{\Sigma}$ is positive semidefinite. -/
theorem sigmaUnrootedMatrix_posSemidef {α : Type*} [DecidableEq α] {n : ℕ}
    {t : BinaryTreeShape α} (hd : t.leafLabels.Nodup) {leaf : Fin n → α}
    (hleaf : ∀ i, leaf i ∈ t.leafLabels) (K : ℕ) :
    (sigmaUnrootedMatrix t leaf K).PosSemidef := by
  rw [sigmaUnrootedMatrix_def]
  refine Matrix.posSemidef_sum Finset.univ fun k _ ↦ ?_
  exact (clusterMatrix_posSemidef hd k.1 hleaf).smul (unrootedBeta_pos k.1).le

/-- Entrywise comparison between `sigmaUnrootedMatrix` and `sigmaMatrix`:
- when `lcaDepth t (leaf i) (leaf j) = 0`, `sigmaUnrootedMatrix` equals `2`;
- when `1 ≤ lcaDepth t (leaf i) (leaf j)`, `sigmaUnrootedMatrix` equals `sigmaMatrix`. -/
theorem sigmaUnrootedMatrix_apply_eq {α : Type*} [DecidableEq α] {n : ℕ}
    {t : BinaryTreeShape α} (hd : t.leafLabels.Nodup) {leaf : Fin n → α}
    (hleaf : ∀ i, leaf i ∈ t.leafLabels) {K : ℕ} (hK : treeHeight t ≤ K)
    (hH : 1 ≤ treeHeight t) (i j : Fin n) :
    sigmaUnrootedMatrix t leaf K i j =
      if lcaDepth t (leaf i) (leaf j) = 0 then 2 else sigmaMatrix t leaf i j := by
  have h1K : 1 ≤ K := hH.trans hK
  by_cases hm0 : lcaDepth t (leaf i) (leaf j) = 0
  · simp only [hm0, ↓reduceIte, sigmaUnrootedMatrix_def, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul]
    rw [Finset.sum_eq_single (0 : Fin (K + 1))]
    · rw [Fin.val_zero, unrootedBeta_zero, clusterMatrix_apply_eq_ite_lcaDepth hd 0 hleaf, hm0]
      simp
    · intro k _ hk0
      rw [clusterMatrix_apply_eq_ite_lcaDepth hd k.1 hleaf, hm0]
      have hk_ne : k.1 ≠ 0 := fun h ↦ hk0 (Fin.ext h)
      have hkpos : ¬ (k.1 ≤ 0) := by omega
      simp [hkpos]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  · simp only [hm0, ↓reduceIte]
    have hm1 : 1 ≤ lcaDepth t (leaf i) (leaf j) := Nat.pos_of_ne_zero hm0
    have hdiff :
        sigmaUnrootedMatrix t leaf K i j =
          ∑ k : Fin (K + 1), rootedBeta k.1 * clusterMatrix t k.1 leaf i j := by
      rw [sigmaUnrootedMatrix_def, Matrix.sum_apply]
      simp only [Matrix.smul_apply, smul_eq_mul]
      obtain ⟨K', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : K ≠ 0)
      have hc0 : clusterMatrix t 0 leaf i j = 1 := by
        rw [clusterMatrix_apply_eq_ite_lcaDepth hd 0 hleaf]; simp
      have hc1 : clusterMatrix t 1 leaf i j = 1 := by
        rw [clusterMatrix_apply_eq_ite_lcaDepth hd 1 hleaf, ite_eq_left hm1]
      have hrest :
          ∑ k : Fin K', unrootedBeta (k.1 + 2) * clusterMatrix t (k.1 + 2) leaf i j =
            ∑ k : Fin K', rootedBeta (k.1 + 2) * clusterMatrix t (k.1 + 2) leaf i j := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [unrootedBeta_of_two_le_eq_rootedBeta (by omega)]
      have hLHS : ∑ k : Fin (K' + 2), unrootedBeta k.1 * clusterMatrix t k.1 leaf i j =
          2 + 2 + ∑ k : Fin K', unrootedBeta (k.1 + 2) * clusterMatrix t (k.1 + 2) leaf i j := by
        rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
        simp only [Fin.val_zero, Fin.val_succ, zero_add]
        rw [unrootedBeta_zero, unrootedBeta_one, hc0, hc1]
        ring
      have hRHS : ∑ k : Fin (K' + 2), rootedBeta k.1 * clusterMatrix t k.1 leaf i j =
          1 + 3 + ∑ k : Fin K', rootedBeta (k.1 + 2) * clusterMatrix t (k.1 + 2) leaf i j := by
        rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
        simp only [Fin.val_zero, Fin.val_succ, zero_add]
        rw [rootedBeta_zero, rootedBeta_succ 0, pow_zero, mul_one, hc0, hc1]
        ring
      rw [hLHS, hRHS, hrest]
      ring
    rw [hdiff]
    have hsig := congrFun (congrFun (sigmaMatrix_eq_sum_clusterMatrix hd hleaf hK) i) j
    simpa [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using hsig.symm

/-- Unrooted BME matrix formulation (`main.tex:187-191`): for any unrooted full binary tree `T`
and any edge `u ~ v`, rooting `T` along `u ~ v` (`t = rootShape hfull hadj`) gives
$F_{\mathrm{unrooted}}(T, D) = \sum_{k=0}^K \tilde{\beta}_k \langle D, \zeta \zeta^\top \odot
B^{(k)} \rangle$ for every height bound `K ≥ treeHeight t`. -/
theorem bmeObjUnrooted_eq_sum_cluster {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hfull : IsFullBinaryTree T)
    {u v : V} (hadj : T.Adj u v) {n : ℕ} {leaf : Fin n → V}
    (hleaf : ∀ i, leaf i ∈ T.leaves) (D : Matrix (Fin n) (Fin n) ℝ)
    {K : ℕ} (hK : treeHeight (rootShape hfull hadj) ≤ K) :
    bmeObjUnrooted T leaf D =
      ∑ k : Fin (K + 1), unrootedBeta k.1 *
        Optimization.sdpObj D
          ((Matrix.vecMulVec (dyadicWeight (rootShape hfull hadj) leaf)
              (dyadicWeight (rootShape hfull hadj) leaf)) ⊙
            clusterMatrix (rootShape hfull hadj) k.1 leaf) := by
  let t := rootShape hfull hadj
  have hd : t.leafLabels.Nodup := nodup_leafLabels_rootShape hfull hadj
  have hleaf_t : ∀ i, leaf i ∈ t.leafLabels :=
    fun i ↦ (mem_leafLabels_rootShape_iff hfull hadj).mpr (hleaf i)
  have hH : 1 ≤ treeHeight t := by
    simp [t, rootShape, treeHeight_branch]
  have hrhs :
      ∑ k : Fin (K + 1), unrootedBeta k.1 *
          Optimization.sdpObj D
            ((Matrix.vecMulVec (dyadicWeight t leaf) (dyadicWeight t leaf)) ⊙
              clusterMatrix t k.1 leaf) =
        Optimization.sdpObj D
          ((Matrix.vecMulVec (dyadicWeight t leaf) (dyadicWeight t leaf)) ⊙
            sigmaUnrootedMatrix t leaf K) := by
    rw [sdpObj_eq_sum]
    calc
      ∑ k : Fin (K + 1), unrootedBeta k.1 *
          Optimization.sdpObj D
            ((Matrix.vecMulVec (dyadicWeight t leaf) (dyadicWeight t leaf)) ⊙
              clusterMatrix t k.1 leaf)
        = ∑ k : Fin (K + 1), ∑ i : Fin n, ∑ j : Fin n,
            unrootedBeta k.1 * (D i j * (dyadicWeight t leaf i * dyadicWeight t leaf j *
              clusterMatrix t k.1 leaf i j)) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [sdpObj_eq_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [Matrix.hadamard_apply, Matrix.vecMulVec_apply]
      _ = ∑ i : Fin n, ∑ k : Fin (K + 1), ∑ j : Fin n,
            unrootedBeta k.1 * (D i j * (dyadicWeight t leaf i * dyadicWeight t leaf j *
              clusterMatrix t k.1 leaf i j)) := Finset.sum_comm
      _ = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin (K + 1),
            unrootedBeta k.1 * (D i j * (dyadicWeight t leaf i * dyadicWeight t leaf j *
              clusterMatrix t k.1 leaf i j)) :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
      _ = ∑ i : Fin n, ∑ j : Fin n,
            D i j * ((Matrix.vecMulVec (dyadicWeight t leaf) (dyadicWeight t leaf)) ⊙
              sigmaUnrootedMatrix t leaf K) i j := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [Matrix.hadamard_apply, Matrix.vecMulVec_apply, sigmaUnrootedMatrix_def,
            Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          ring
  rw [hrhs, bmeObjUnrooted_def, sdpObj_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.hadamard_apply, Matrix.vecMulVec_apply]
  congr 1
  rw [sigmaUnrootedMatrix_apply_eq hd hleaf_t hK hH i j]
  by_cases hm0 : lcaDepth t (leaf i) (leaf j) = 0
  · rw [ite_eq_left hm0]
    have hopp := (lcaDepth_rootShape_eq_zero_iff hfull hadj (hleaf_t i) (hleaf_t j)).mp hm0
    have hdist' : t.leafDist (leaf i) (leaf j) = T.dist (leaf i) (leaf j) + 1 := by
      rw [leafDist_rootShape hfull hadj (hleaf_t i) (hleaf_t j)]
      rcases hopp with ⟨hi, hj⟩ | ⟨hi, hj⟩
      · exact subdivideEdge_dist_opp_side hfull.isTree hadj hi hj
      · rw [SimpleGraph.dist_comm (u := Sum.inl (leaf i)), T.dist_comm (u := leaf i)]
        exact subdivideEdge_dist_opp_side hfull.isTree hadj hj hi
    have hrel := leafDist_add_two_mul_lcaDepth hd (hleaf_t i) (hleaf_t j)
    rw [hm0, mul_zero, add_zero, hdist'] at hrel
    rw [dyadicWeight_def, dyadicWeight_def]
    have h2ne : (2 : ℝ) ≠ 0 := by norm_num
    symm
    calc
      (2 : ℝ) ^ (-(t.leafDepth (leaf i) : ℤ)) * (2 : ℝ) ^ (-(t.leafDepth (leaf j) : ℤ)) * 2
        = (2 : ℝ) ^ (-(t.leafDepth (leaf i) : ℤ)) * (2 : ℝ) ^ (-(t.leafDepth (leaf j) : ℤ)) *
            (2 : ℝ) ^ (1 : ℤ) := by norm_num
      _ = (2 : ℝ) ^ (-(t.leafDepth (leaf i) : ℤ) + -(t.leafDepth (leaf j) : ℤ) + (1 : ℤ)) := by
          rw [zpow_add₀ h2ne, zpow_add₀ h2ne]
      _ = (2 : ℝ) ^ (-(T.dist (leaf i) (leaf j) : ℤ)) := by
          congr 1; omega
  · rw [ite_eq_right hm0]
    have hnot_opp :
        ¬ ((leaf i ∈ hfull.isTree.splitSide u v ∧ leaf j ∈ hfull.isTree.splitSide v u) ∨
          (leaf i ∈ hfull.isTree.splitSide v u ∧ leaf j ∈ hfull.isTree.splitSide u v)) := by
      rwa [← lcaDepth_rootShape_eq_zero_iff hfull hadj (hleaf_t i) (hleaf_t j)]
    have hsame :
        (leaf i ∈ hfull.isTree.splitSide u v ∧ leaf j ∈ hfull.isTree.splitSide u v) ∨
          (leaf i ∈ hfull.isTree.splitSide v u ∧ leaf j ∈ hfull.isTree.splitSide v u) := by
      by_cases hi : leaf i ∈ hfull.isTree.splitSide u v <;>
          by_cases hj : leaf j ∈ hfull.isTree.splitSide u v
      · exact Or.inl ⟨hi, hj⟩
      · have hj' : leaf j ∈ hfull.isTree.splitSide v u := by
          rwa [← hfull.isTree.compl_splitSide hadj]
        exact absurd (Or.inl ⟨hi, hj'⟩) hnot_opp
      · have hi' : leaf i ∈ hfull.isTree.splitSide v u := by
          rwa [← hfull.isTree.compl_splitSide hadj]
        exact absurd (Or.inr ⟨hi', hj⟩) hnot_opp
      · have hi' : leaf i ∈ hfull.isTree.splitSide v u := by
          rwa [← hfull.isTree.compl_splitSide hadj]
        have hj' : leaf j ∈ hfull.isTree.splitSide v u := by
          rwa [← hfull.isTree.compl_splitSide hadj]
        exact Or.inr ⟨hi', hj'⟩
    have hdist_eq : t.leafDist (leaf i) (leaf j) = T.dist (leaf i) (leaf j) := by
      rw [leafDist_rootShape hfull hadj (hleaf_t i) (hleaf_t j)]
      rcases hsame with ⟨hi, hj⟩ | ⟨hi, hj⟩
      · exact subdivideEdge_dist_same_side_left hfull.isTree hadj hi hj
      · exact subdivideEdge_dist_same_side_right hfull.isTree hadj hi hj
    rw [dyadicWeight_mul_sigmaMatrix_eq hd hleaf_t i j, hdist_eq]

/-- Non-vacuity witness: the 4-taxon unrooted `SimpleGraph.quartetTree` is a full binary tree. -/
theorem quartetTree_isFullBinaryTree : IsFullBinaryTree quartetTree :=
  ⟨isTree_quartetTree, fun v ↦ by fin_cases v <;> decide⟩

/-- Canonical 4-leaf indexing of `SimpleGraph.quartetTree` (`2, 3, 4, 5`). -/
@[expose] def quartetLeaf (i : Fin 4) : Fin 6 :=
  ⟨i.1 + 2, by omega⟩

@[simp]
lemma quartetLeaf_val (i : Fin 4) : (quartetLeaf i).1 = i.1 + 2 := rfl

theorem quartetLeaf_mem_leaves (i : Fin 4) : quartetLeaf i ∈ quartetTree.leaves := by
  rw [mem_leaves_iff]
  fin_cases i <;> decide

/-- Unrooted BME matrix formulation instantiated on `SimpleGraph.quartetTree` with `K = 3`. -/
theorem quartetTree_bmeObjUnrooted_eq_sum_cluster (D : Matrix (Fin 4) (Fin 4) ℝ) :
    bmeObjUnrooted quartetTree quartetLeaf D =
      ∑ k : Fin 4, unrootedBeta k.1 *
        Optimization.sdpObj D
          ((Matrix.vecMulVec
              (dyadicWeight (rootShape quartetTree_isFullBinaryTree
                isInternalEdge_quartetTree.1) quartetLeaf)
              (dyadicWeight (rootShape quartetTree_isFullBinaryTree
                isInternalEdge_quartetTree.1) quartetLeaf)) ⊙
            clusterMatrix (rootShape quartetTree_isFullBinaryTree
              isInternalEdge_quartetTree.1) k.1 quartetLeaf) := by
  let t := rootShape quartetTree_isFullBinaryTree isInternalEdge_quartetTree.1
  have hd : t.leafLabels.Nodup :=
    nodup_leafLabels_rootShape quartetTree_isFullBinaryTree isInternalEdge_quartetTree.1
  have hlen : t.leafLabels.length ≤ 4 := by
    have hsub : t.leafLabels.toFinset ⊆ quartetTree.leaves := by
      intro x hx
      exact (mem_leafLabels_rootShape_iff quartetTree_isFullBinaryTree
        isInternalEdge_quartetTree.1).mp (List.mem_toFinset.mp hx)
    have hcard := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hd] at hcard
    have hqcard : quartetTree.leaves.card = 4 := by decide
    omega
  have hbr : t.numBranches ≤ 3 := by
    have h := t.length_leafLabels_eq_numBranches_add_one
    omega
  have hK : treeHeight t ≤ 3 := (treeHeight_le_numBranches t).trans hbr
  exact bmeObjUnrooted_eq_sum_cluster quartetTree_isFullBinaryTree isInternalEdge_quartetTree.1
    quartetLeaf_mem_leaves D hK

end UnrootedMatrixForm

end Papers.arxiv_2604_12164
