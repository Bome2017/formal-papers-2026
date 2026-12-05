/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angshuman R. Goswami, "On Weighted
   Star--Convex Graphs", arXiv:2604.20900 (v1), https://arxiv.org/abs/2604.20900v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_20900.Defs
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

/-!
# Tree Extraction for Weighted Star-Convex Graphs

Formalization of Theorem 2.6 (`\Thm{201}`) of Angshuman R. Goswami,
*On Weighted Star--Convex Graphs* (`arXiv:2604.20900v1`): a finite weighted simple graph
$(G, w)$ with at least two leaves ($|V_\ell(G)| \ge 2$, the standing scope from the
Introduction) is star-convex if and only if $G$ contains a star-convex tree subgraph $T$
with the exact same leaf set ($V_\ell(T) = V_\ell(G)$).

## Main declarations

- `isStarConvex_of_subgraph`: if $T \subseteq G$ is a star-convex subgraph with
  $V_\ell(T) = V_\ell(G)$, then $G$ is star-convex.
- `exists_tree_subgraph_of_isStarConvex`: if $G$ is finite, $|V_\ell(G)| \ge 2$, and $(G, w)$
  is star-convex, then there exists a tree subgraph $T \subseteq G$ with $V_\ell(T) = V_\ell(G)$
  such that $(T, w|_{V(T)})$ is star-convex.
- `isStarConvex_iff_exists_tree_subgraph`: full characterization of star-convexity via
  leaf-preserving star-convex tree subgraphs.
- `c4TwoLeavesGraph`, `c4TwoLeavesWeight`, `exists_nonTree_isStarConvex_iff_witness`:
  concrete non-tree witness ($C_4$ with two pendant leaves) verifying joint satisfiability.

## Source correspondence

`Star_Convex_Graph.tex` (`arXiv:2604.20900v1`):
- Introduction (line 138): standing restriction $|V_\ell(G)| \ge 2$ for star-convexity analysis.
- Section 2, Theorem 2.6 (`\Thm{201}`, lines 248–258): `isStarConvex_of_subgraph`,
  `exists_tree_subgraph_of_isStarConvex`, and `isStarConvex_iff_exists_tree_subgraph`.
-/

public section

namespace Papers.arxiv_2604_20900

open SimpleGraph

section ReverseDirection

variable {V α : Type*} [LinearOrder α] {G : SimpleGraph V} {w : V → α}

/-- If `T` is a star-convex subgraph of `G` with the same leaf set as `G`, then `G` is
star-convex. -/
theorem isStarConvex_of_subgraph {T : G.Subgraph}
    (hleaf : Subtype.val '' T.coe.leafSet = G.leafSet)
    (hsc : IsStarConvex T.coe (w ∘ Subtype.val)) :
    IsStarConvex G w := by
  rcases hsc with ⟨⟨y₀, hy₀⟩, u, hu⟩
  refine ⟨⟨y₀.1, hleaf ▸ ⟨y₀, hy₀, rfl⟩⟩, u.1, fun v hv ↦ ?_⟩
  rw [← hleaf] at hv
  rcases hv with ⟨y, hy, rfl⟩
  obtain ⟨p, hp, hmono⟩ := hu y hy
  refine ⟨p.map T.hom, hp.map T.hom_injective, ?_⟩
  exact (isWeightedMonotoneWalk_map_iff w T.hom p).mpr hmono

end ReverseDirection

section MonotoneWalkGlue

variable {V α : Type*} [LinearOrder α] {G : SimpleGraph V} {w : V → α}

private lemma isWeightedNondecreasing_of_sublist {u v u' v' : V} {p : G.Walk u v}
    {q : G.Walk u' v'} (hsub : q.support.Sublist p.support)
    (hp : IsWeightedNondecreasing w p) :
    IsWeightedNondecreasing w q :=
  hp.sublist (hsub.map w)

private lemma isWeightedNonincreasing_of_sublist {u v u' v' : V} {p : G.Walk u v}
    {q : G.Walk u' v'} (hsub : q.support.Sublist p.support)
    (hp : IsWeightedNonincreasing w p) :
    IsWeightedNonincreasing w q :=
  hp.sublist (hsub.map w)

private lemma isWeightedMonotoneWalk_of_sublist {u v u' v' : V} {p : G.Walk u v}
    {q : G.Walk u' v'} (hsub : q.support.Sublist p.support)
    (hp : IsWeightedMonotoneWalk w p) :
    IsWeightedMonotoneWalk w q :=
  hp.imp (isWeightedNondecreasing_of_sublist hsub) (isWeightedNonincreasing_of_sublist hsub)

private lemma isWeightedNondecreasing_append {u z v : V} {p : G.Walk u z} {q : G.Walk z v}
    (hp : IsWeightedNondecreasing w p) (hq : IsWeightedNondecreasing w q) :
    IsWeightedNondecreasing w (p.append q) := by
  induction p with
  | nil => simpa using hq
  | @cons a b c hab p' ih =>
    rw [Walk.cons_append, isWeightedNondecreasing_cons_iff]
    rw [isWeightedNondecreasing_cons_iff] at hp
    exact ⟨hp.1, ih hp.2 hq⟩

private lemma isWeightedNonincreasing_append {u z v : V} {p : G.Walk u z} {q : G.Walk z v}
    (hp : IsWeightedNonincreasing w p) (hq : IsWeightedNonincreasing w q) :
    IsWeightedNonincreasing w (p.append q) := by
  induction p with
  | nil => simpa using hq
  | @cons a b c hab p' ih =>
    rw [Walk.cons_append, isWeightedNonincreasing_cons_iff]
    rw [isWeightedNonincreasing_cons_iff] at hp
    exact ⟨hp.1, ih hp.2 hq⟩

private lemma isWeightedNonincreasing_of_const {u z : V} (q : G.Walk u z)
    (hconst : ∀ x ∈ q.support, w x = w u) :
    IsWeightedNonincreasing w q := by
  induction q with
  | nil => exact isWeightedNonincreasing_nil w _
  | @cons a b c hab q' ih =>
    rw [isWeightedNonincreasing_cons_iff]
    have hb : w b = w a := hconst b (by simp)
    refine ⟨hb.le, ih fun x hx ↦ ?_⟩
    exact (hconst x (List.mem_cons_of_mem a hx)).trans hb.symm

private lemma isWeightedNondecreasing_of_const {u z : V} (q : G.Walk u z)
    (hconst : ∀ x ∈ q.support, w x = w u) :
    IsWeightedNondecreasing w q := by
  induction q with
  | nil => exact isWeightedNondecreasing_nil w _
  | @cons a b c hab q' ih =>
    rw [isWeightedNondecreasing_cons_iff]
    have hb : w b = w a := hconst b (by simp)
    refine ⟨hb.symm.le, ih fun x hx ↦ ?_⟩
    exact (hconst x (List.mem_cons_of_mem a hx)).trans hb.symm

private lemma isWeightedNondecreasing_and_nonincreasing_of_eq {u z : V} {q : G.Walk u z}
    (hq : IsWeightedMonotoneWalk w q) (heq : w u = w z) :
    IsWeightedNondecreasing w q ∧ IsWeightedNonincreasing w q := by
  rcases hq with hinc | hdec
  · refine ⟨hinc, isWeightedNonincreasing_of_const q fun x hx ↦ ?_⟩
    exact le_antisymm ((hinc.mem_support_bounds hx).2.trans heq.symm.le)
      (hinc.mem_support_bounds hx).1
  · refine ⟨isWeightedNondecreasing_of_const q fun x hx ↦ ?_, hdec⟩
    exact le_antisymm (hdec.mem_support_bounds hx).2
      (heq.le.trans (hdec.mem_support_bounds hx).1)

/-- Gluing a monotone walk `q` from `u` to `z` with the suffix `p.dropUntil z hz` of a monotone
walk `p` from `u` to `v` yields a monotone walk from `u` to `v`. -/
private lemma isWeightedMonotoneWalk_append_dropUntil {u z v : V} [DecidableEq V]
    {q : G.Walk u z} {p : G.Walk u v} (hz : z ∈ p.support)
    (hq : IsWeightedMonotoneWalk w q) (hp : IsWeightedMonotoneWalk w p) :
    IsWeightedMonotoneWalk w (q.append (p.dropUntil z hz)) := by
  have hr : IsWeightedMonotoneWalk w (p.dropUntil z hz) :=
    isWeightedMonotoneWalk_of_sublist (p.support_dropUntil_suffix_support hz).sublist hp
  rcases lt_trichotomy (w u) (w z) with hlt | heq | hgt
  · have hq_inc : IsWeightedNondecreasing w q := by
      rcases hq with hinc | hdec
      · exact hinc
      · exact absurd (hdec.mem_support_bounds q.start_mem_support).1 (not_le_of_gt hlt)
    have hp_inc : IsWeightedNondecreasing w p := by
      rcases hp with hinc | hdec
      · exact hinc
      · exact absurd (hdec.mem_support_bounds hz).2 (not_le_of_gt hlt)
    exact Or.inl (isWeightedNondecreasing_append hq_inc
      (isWeightedNondecreasing_of_sublist (p.support_dropUntil_suffix_support hz).sublist hp_inc))
  · obtain ⟨hq_inc, hq_dec⟩ := isWeightedNondecreasing_and_nonincreasing_of_eq hq heq
    rcases hr with hr_inc | hr_dec
    · exact Or.inl (isWeightedNondecreasing_append hq_inc hr_inc)
    · exact Or.inr (isWeightedNonincreasing_append hq_dec hr_dec)
  · have hq_dec : IsWeightedNonincreasing w q := by
      rcases hq with hinc | hdec
      · exact absurd (hinc.mem_support_bounds q.start_mem_support).2 (not_le_of_gt hgt)
      · exact hdec
    have hp_dec : IsWeightedNonincreasing w p := by
      rcases hp with hinc | hdec
      · exact absurd (hinc.mem_support_bounds hz).1 (not_le_of_gt hgt)
      · exact hdec
    exact Or.inr (isWeightedNonincreasing_append hq_dec
      (isWeightedNonincreasing_of_sublist (p.support_dropUntil_suffix_support hz).sublist hp_dec))

end MonotoneWalkGlue

section SubgraphWalkTransport

variable {V : Type*} {G : SimpleGraph V}

private def mapWalkSubgraph {H K : G.Subgraph} (hle : H ≤ K) :
    ∀ {a b : H.verts} (haK : a.1 ∈ K.verts) (hbK : b.1 ∈ K.verts),
      H.coe.Walk a b → K.coe.Walk ⟨a.1, haK⟩ ⟨b.1, hbK⟩
  | _, _, _, _, Walk.nil => Walk.nil
  | _, _, haK, hbK, Walk.cons hab q =>
    @Walk.cons _ K.coe ⟨_, haK⟩ ⟨_, hle.1 (H.edge_vert hab.symm)⟩ ⟨_, hbK⟩
      (hle.2 hab) (mapWalkSubgraph hle (hle.1 (H.edge_vert hab.symm)) hbK q)

private lemma mapWalkSubgraph_support_map_val {H K : G.Subgraph} (hle : H ≤ K) :
    ∀ {a b : H.verts} (haK : a.1 ∈ K.verts) (hbK : b.1 ∈ K.verts)
      (p : H.coe.Walk a b),
      (mapWalkSubgraph hle haK hbK p).support.map Subtype.val = p.support.map Subtype.val
  | _, _, _, _, Walk.nil => rfl
  | x, _, haK, hbK, Walk.cons hab q => by
    simp only [mapWalkSubgraph, Walk.support_cons, List.map_cons]
    exact congrArg (x.1 :: ·)
      (mapWalkSubgraph_support_map_val hle (hle.1 (H.edge_vert hab.symm)) hbK q)

private lemma mapWalkSubgraph_edges_map_val {H K : G.Subgraph} (hle : H ≤ K) :
    ∀ {a b : H.verts} (haK : a.1 ∈ K.verts) (hbK : b.1 ∈ K.verts)
      (p : H.coe.Walk a b),
      (mapWalkSubgraph hle haK hbK p).edges.map (Sym2.map Subtype.val) =
        p.edges.map (Sym2.map Subtype.val)
  | _, _, _, _, Walk.nil => rfl
  | x, _, haK, hbK, Walk.cons (v := y) hab q => by
    simp only [mapWalkSubgraph, Walk.edges_cons, List.map_cons]
    exact congrArg (s(x.1, y.1) :: ·)
      (mapWalkSubgraph_edges_map_val hle (hle.1 (H.edge_vert hab.symm)) hbK q)

private lemma mapWalkSubgraph_isPath_iff {H K : G.Subgraph} (hle : H ≤ K)
    {a b : H.verts} {haK : a.1 ∈ K.verts} {hbK : b.1 ∈ K.verts}
    {p : H.coe.Walk a b} :
    (mapWalkSubgraph hle haK hbK p).IsPath ↔ p.IsPath := by
  rw [Walk.isPath_def, Walk.isPath_def]
  have h1 : ((mapWalkSubgraph hle haK hbK p).support.map Subtype.val).Nodup ↔
      (mapWalkSubgraph hle haK hbK p).support.Nodup :=
    List.nodup_map_iff Subtype.val_injective
  have h2 : (p.support.map Subtype.val).Nodup ↔ p.support.Nodup :=
    List.nodup_map_iff Subtype.val_injective
  rw [← h1, ← h2, mapWalkSubgraph_support_map_val]

private lemma mapWalkSubgraph_isPath {H K : G.Subgraph} (hle : H ≤ K)
    {a b : H.verts} (haK : a.1 ∈ K.verts) (hbK : b.1 ∈ K.verts)
    {p : H.coe.Walk a b} (hp : p.IsPath) :
    (mapWalkSubgraph hle haK hbK p).IsPath :=
  (mapWalkSubgraph_isPath_iff hle).mpr hp

private lemma mapWalkSubgraph_isCycle_iff {H K : G.Subgraph} (hle : H ≤ K)
    {a : H.verts} {haK : a.1 ∈ K.verts} {p : H.coe.Walk a a} :
    (mapWalkSubgraph hle haK haK p).IsCycle ↔ p.IsCycle := by
  have hedges := mapWalkSubgraph_edges_map_val hle haK haK p
  have htail : (mapWalkSubgraph hle haK haK p).support.tail.map Subtype.val =
      p.support.tail.map Subtype.val := by
    have h := congrArg List.tail (mapWalkSubgraph_support_map_val hle haK haK p)
    simpa [List.map_tail] using h
  have hnil : mapWalkSubgraph hle haK haK p = Walk.nil ↔ p = Walk.nil := by
    cases p with
    | nil => simp only [mapWalkSubgraph]
    | cons _ _ =>
      simp only [mapWalkSubgraph]
      constructor <;> intro h <;> cases h
  have he1 : ((mapWalkSubgraph hle haK haK p).edges.map (Sym2.map Subtype.val)).Nodup ↔
      (mapWalkSubgraph hle haK haK p).edges.Nodup :=
    List.nodup_map_iff (Sym2.map.injective Subtype.val_injective)
  have he2 : (p.edges.map (Sym2.map Subtype.val)).Nodup ↔ p.edges.Nodup :=
    List.nodup_map_iff (Sym2.map.injective Subtype.val_injective)
  have ht1 : ((mapWalkSubgraph hle haK haK p).support.tail.map Subtype.val).Nodup ↔
      (mapWalkSubgraph hle haK haK p).support.tail.Nodup :=
    List.nodup_map_iff Subtype.val_injective
  have ht2 : (p.support.tail.map Subtype.val).Nodup ↔ p.support.tail.Nodup :=
    List.nodup_map_iff Subtype.val_injective
  simp only [Walk.isCycle_def, Walk.isTrail_def, ne_eq,
    ← he1, ← he2, hedges, ← ht1, ← ht2, htail, hnil]

private lemma mem_support_mapWalkSubgraph_iff {H K : G.Subgraph} (hle : H ≤ K)
    {a b : H.verts} (haK : a.1 ∈ K.verts) (hbK : b.1 ∈ K.verts)
    (p : H.coe.Walk a b) (y : K.verts) :
    y ∈ (mapWalkSubgraph hle haK hbK p).support ↔
      ∃ x ∈ p.support, x.1 = y.1 := by
  have h := mapWalkSubgraph_support_map_val hle haK hbK p
  constructor
  · intro hy
    have hy' : y.1 ∈ (mapWalkSubgraph hle haK hbK p).support.map Subtype.val :=
      List.mem_map_of_mem hy
    rw [h, List.mem_map] at hy'
    exact hy'
  · rintro ⟨x, hx, hxy⟩
    have hx' : y.1 ∈ (mapWalkSubgraph hle haK hbK p).support.map Subtype.val := by
      rw [h, List.mem_map]
      exact ⟨x, hx, hxy⟩
    rcases List.mem_map.mp hx' with ⟨z, hz, hzy⟩
    exact (Subtype.ext hzy : z = y) ▸ hz

private lemma isWeightedMonotoneWalk_mapWalkSubgraph {α : Type*} [LinearOrder α] {w : V → α}
    {H K : G.Subgraph} (hle : H ≤ K) {a b : H.verts} (haK : a.1 ∈ K.verts) (hbK : b.1 ∈ K.verts)
    (p : H.coe.Walk a b) :
    IsWeightedMonotoneWalk (w ∘ Subtype.val) (mapWalkSubgraph hle haK hbK p) ↔
      IsWeightedMonotoneWalk (w ∘ Subtype.val) p := by
  have hsupp : (mapWalkSubgraph hle haK hbK p).support.map (w ∘ Subtype.val) =
      p.support.map (w ∘ Subtype.val) := by
    rw [← List.map_map, mapWalkSubgraph_support_map_val, List.map_map]
  simp only [isWeightedMonotoneWalk_iff, isWeightedNondecreasing_iff,
    isWeightedNonincreasing_iff, hsupp]

private lemma isWeightedMonotoneWalk_mapToSubgraph {α : Type*} [LinearOrder α] {w : V → α}
    {u v : V} (p : G.Walk u v) :
    IsWeightedMonotoneWalk (w ∘ Subtype.val) p.mapToSubgraph ↔
      IsWeightedMonotoneWalk w p := by
  have h := isWeightedMonotoneWalk_map_iff w p.toSubgraph.hom p.mapToSubgraph
  rw [Walk.map_mapToSubgraph_hom] at h
  exact h.symm

end SubgraphWalkTransport

section TreeGluing

variable {V : Type*} {G : SimpleGraph V}

private lemma takeUntil_map_of_injective {V' : Type*} {G' : SimpleGraph V'} (f : G →g G')
    (hf : Function.Injective f) [DecidableEq V] [DecidableEq V']
    {v w u : V} (p : G.Walk v w) (hu : u ∈ p.support)
    (hu' : f u ∈ (p.map f).support := Walk.support_map f p ▸ List.mem_map_of_mem hu) :
    (p.map f).takeUntil (f u) hu' = (p.takeUntil u hu).map f := by
  induction p with
  | nil =>
    rw [Walk.mem_support_nil_iff] at hu
    subst hu
    rfl
  | @cons a b c hab q ih =>
    simp only [Walk.map_cons, Walk.takeUntil]
    by_cases hau : a = u
    · subst hau
      simp
    · have hfau : f a ≠ f u := fun h ↦ hau (hf h)
      simp only [hau, hfau, ↓reduceDIte, Walk.map_cons]
      rw [Walk.support_cons, List.mem_cons] at hu
      rcases hu with rfl | hu
      · exact absurd rfl hau
      · congr 1
        exact ih hu _

private lemma dropUntil_map_of_injective {V' : Type*} {G' : SimpleGraph V'} (f : G →g G')
    (hf : Function.Injective f) [DecidableEq V] [DecidableEq V']
    {v w u : V} (p : G.Walk v w) (hu : u ∈ p.support)
    (hu' : f u ∈ (p.map f).support := Walk.support_map f p ▸ List.mem_map_of_mem hu) :
    (p.map f).dropUntil (f u) hu' = (p.dropUntil u hu).map f := by
  induction p with
  | nil =>
    rw [Walk.mem_support_nil_iff] at hu
    subst hu
    rfl
  | @cons a b c hab q ih =>
    simp only [Walk.map_cons, Walk.dropUntil]
    by_cases hau : a = u
    · subst hau
      simp
    · have hfau : f a ≠ f u := fun h ↦ hau (hf h)
      simp only [hau, hfau, ↓reduceDIte]
      rw [Walk.support_cons, List.mem_cons] at hu
      rcases hu with rfl | hu
      · exact absurd rfl hau
      · exact ih hu _

private lemma rotate_map_of_injective {V' : Type*} {G' : SimpleGraph V'} (f : G →g G')
    (hf : Function.Injective f) [DecidableEq V] [DecidableEq V']
    {v u : V} (c : G.Walk v v) (hu : u ∈ c.support)
    (hu' : f u ∈ (c.map f).support := Walk.support_map f c ▸ List.mem_map_of_mem hu) :
    (c.map f).rotate (f u) hu' = (c.rotate u hu).map f := by
  simp only [Walk.rotate, Walk.map_append]
  rw [dropUntil_map_of_injective f hf c hu hu', takeUntil_map_of_injective f hf c hu hu']

private lemma isCycle_rotate [DecidableEq V] {v u : V} {c : G.Walk v v} (hc : c.IsCycle)
    (hu : u ∈ c.support) :
    (c.rotate u hu).IsCycle := by
  rw [Walk.isCycle_def] at hc ⊢
  refine ⟨?_, ?_, ?_⟩
  · rw [Walk.isTrail_def] at hc ⊢
    exact (c.rotate_edges u hu).perm.nodup_iff.mpr hc.1
  · intro hnil
    have hnil' : (c.rotate u hu).Nil := by
      rw [hnil]
      exact Walk.Nil.nil
    have hcnil : c.Nil := (Walk.nil_rotate hu).mp hnil'
    cases c with
    | nil => exact hc.2.1 rfl
    | cons _ _ => nomatch hcnil
  · exact (c.support_rotate u hu).perm.nodup_iff.mpr hc.2.2

/-- A walk in `(H ⊔ K).coe` avoiding the unique intersection vertex `z` and starting in `H`
lies entirely in `H`. -/
private lemma walk_sup_avoid_mem_left {H K : G.Subgraph} {z : V}
    (hinter : H.verts ∩ K.verts = {z}) (hzH : z ∈ H.verts)
    {a b : (H ⊔ K).verts} (q : (H ⊔ K).coe.Walk a b)
    (hz_not : (⟨z, Or.inl hzH⟩ : (H ⊔ K).verts) ∉ q.support) (ha : a.1 ∈ H.verts) :
    (∀ y ∈ q.support, y.1 ∈ H.verts) ∧
      ∃ (hb : b.1 ∈ H.verts) (qH : H.coe.Walk ⟨a.1, ha⟩ ⟨b.1, hb⟩),
        mapWalkSubgraph (le_sup_left : H ≤ H ⊔ K) a.2 b.2 qH = q := by
  classical
  induction q with
  | nil =>
    refine ⟨fun y hy ↦ ?_, ha, Walk.nil, rfl⟩
    simp only [Walk.support_nil, List.mem_singleton] at hy
    subst hy
    exact ha
  | @cons u v w' huv q' ih =>
    simp only [Walk.support_cons, List.mem_cons, not_or] at hz_not
    have huvH : H.Adj u.1 v.1 := by
      rcases huv with hH | hK
      · exact hH
      · have hmem : u.1 ∈ H.verts ∩ K.verts := ⟨ha, K.edge_vert hK⟩
        rw [hinter, Set.mem_singleton_iff] at hmem
        exact absurd (Subtype.ext hmem.symm) hz_not.1
    have hvH : v.1 ∈ H.verts := H.edge_vert huvH.symm
    obtain ⟨hsupp, hwH, qH', hmap⟩ := ih hz_not.2 hvH
    refine ⟨fun y hy ↦ ?_, hwH,
      @Walk.cons _ H.coe ⟨u.1, ha⟩ ⟨v.1, hvH⟩ ⟨w'.1, hwH⟩ huvH qH', ?_⟩
    · simp only [Walk.support_cons, List.mem_cons] at hy
      rcases hy with rfl | hy
      · exact ha
      · exact hsupp y hy
    · simp only [mapWalkSubgraph, hmap]

private def subgraphEqIso {H K : G.Subgraph} (h : H = K) : H.coe ≃g K.coe where
  toFun x := ⟨x.1, h ▸ x.2⟩
  invFun x := ⟨x.1, h.symm ▸ x.2⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl
  map_rel_iff' := by subst h; intro _ _; rfl

private lemma not_isCycle_sup_of_left_acyclic {H K : G.Subgraph} [DecidableEq (H ⊔ K).verts]
    (hH_acyc : H.coe.IsAcyclic) {z : V} (hinter : H.verts ∩ K.verts = {z})
    (hzH : z ∈ H.verts) {x₀ : (H ⊔ K).verts} (c : (H ⊔ K).coe.Walk x₀ x₀)
    (hc : c.IsCycle)
    (hside : ∀ (hzc : (⟨z, Or.inl hzH⟩ : (H ⊔ K).verts) ∈ c.support),
      H.Adj z (c.rotate ⟨z, Or.inl hzH⟩ hzc).snd.1)
    (hout : (⟨z, Or.inl hzH⟩ : (H ⊔ K).verts) ∉ c.support → x₀.1 ∈ H.verts) :
    False := by
  let z' : (H ⊔ K).verts := ⟨z, Or.inl hzH⟩
  by_cases hzc : z' ∈ c.support
  · have hc' : (c.rotate z' hzc).IsCycle := isCycle_rotate hc hzc
    have hsnd : H.Adj z (c.rotate z' hzc).snd.1 := hside hzc
    let rot := c.rotate z' hzc
    change rot.IsCycle at hc'
    change H.Adj z rot.snd.1 at hsnd
    cases hrot : rot with
    | nil =>
      rw [hrot] at hc'
      exact Walk.not_isCycle_nil hc'
    | @cons _ y _ hadj q =>
      rw [hrot] at hsnd hc'
      simp [Walk.snd] at hsnd
      rw [Walk.cons_isCycle_iff] at hc'
      rcases hc' with ⟨hq_path, hedge_not⟩
      have hq_rev_path : q.reverse.IsPath := (Walk.isPath_reverse_iff q).mpr hq_path
      generalize hqrev_eq : q.reverse = qrev at hq_rev_path
      cases qrev with
      | nil => exact hadj.ne rfl
      | @cons _ y₂ _ hadj₂ q_mid =>
        rw [Walk.cons_isPath_iff] at hq_rev_path
        rcases hq_rev_path with ⟨hq_mid_path, hz_not_mid⟩
        have hz_not_mid_rev : z' ∉ q_mid.reverse.support := by
          rwa [Walk.support_reverse, List.mem_reverse]
        have hedge_not_mid_rev : s(z', y) ∉ q_mid.reverse.edges := by
          intro hmem
          apply hedge_not
          have hq_eq : q = q_mid.reverse.append (Walk.cons hadj₂.symm Walk.nil) := by
            have := congrArg Walk.reverse hqrev_eq
            simpa using this
          rw [hq_eq, Walk.edges_append, List.mem_append]
          exact Or.inl hmem
        have hyH : y.1 ∈ H.verts := H.edge_vert hsnd.symm
        obtain ⟨_, hy₂H, qH, hqH_map⟩ :=
          walk_sup_avoid_mem_left hinter hzH q_mid.reverse hz_not_mid_rev hyH
        have hzy₂H : H.Adj z y₂.1 := by
          rcases hadj₂ with hH₂ | hK₂
          · exact hH₂
          · have hmem : y₂.1 ∈ H.verts ∩ K.verts := ⟨hy₂H, K.edge_vert hK₂.symm⟩
            rw [hinter, Set.mem_singleton_iff] at hmem
            have hK₂' : K.Adj z y₂.1 := hK₂
            rw [hmem] at hK₂'
            exact False.elim (K.loopless.irrefl z hK₂')
        have hqH_path : qH.IsPath := by
          rw [← mapWalkSubgraph_isPath_iff (le_sup_left : H ≤ H ⊔ K) (haK := y.2) (hbK := y₂.2),
            hqH_map]
          exact (Walk.isPath_reverse_iff q_mid).mpr hq_mid_path
        have hz_not_qH : (⟨z, hzH⟩ : H.verts) ∉ qH.support := by
          intro hmem
          apply hz_not_mid_rev
          have hmem_map : z ∈ qH.support.map Subtype.val :=
            List.mem_map.mpr ⟨⟨z, hzH⟩, hmem, rfl⟩
          rw [← mapWalkSubgraph_support_map_val (le_sup_left : H ≤ H ⊔ K) y.2 y₂.2 qH,
            hqH_map, List.mem_map] at hmem_map
          rcases hmem_map with ⟨a, ha, haz⟩
          exact (Subtype.ext haz : a = z') ▸ ha
        have hy_ne_y₂ : (⟨y.1, hyH⟩ : H.verts) ≠ ⟨y₂.1, hy₂H⟩ := by
          intro heq
          have hy_eq : y = y₂ := Subtype.ext (Subtype.mk.inj heq)
          subst hy_eq
          cases q_mid with
          | nil =>
            apply hedge_not
            have hq_eq : q = Walk.cons hadj₂.symm Walk.nil := by
              have := congrArg Walk.reverse hqrev_eq
              simpa using this
            rw [hq_eq, Walk.edges_cons, List.mem_cons]
            exact Or.inl Sym2.eq_swap
          | cons _ q' =>
            rw [Walk.cons_isPath_iff] at hq_mid_path
            exact hq_mid_path.2 (Walk.end_mem_support q')
        let tailH : H.coe.Walk ⟨y₂.1, hy₂H⟩ ⟨z, hzH⟩ :=
          qH.reverse.append
            (Walk.cons ((Subgraph.coe_adj H ⟨y.1, hyH⟩ ⟨z, hzH⟩).mpr hsnd.symm) Walk.nil)
        have htailH_path : tailH.IsPath := by
          rw [Walk.isPath_append]
          refine ⟨(Walk.isPath_reverse_iff qH).mpr hqH_path, Walk.IsPath.nil, ?_⟩
          simp only [Walk.support_cons, Walk.support_nil, Walk.support_reverse,
            List.tail_cons, List.disjoint_singleton, List.mem_reverse]
          exact hz_not_qH
        have hedge_tailH : s(⟨z, hzH⟩, ⟨y₂.1, hy₂H⟩) ∉ tailH.edges := by
          simp only [tailH, Walk.edges_append, Walk.edges_cons, Walk.edges_nil,
            Walk.edges_reverse, List.mem_append, List.mem_reverse, List.mem_singleton, not_or]
          refine ⟨fun hmem ↦ hz_not_qH (Walk.fst_mem_support_of_mem_edges qH hmem), ?_⟩
          rw [Sym2.eq_iff]
          rintro (⟨h1, _⟩ | ⟨_, h2⟩)
          · exact hsnd.ne (Subtype.mk.inj h1)
          · exact hy_ne_y₂ h2.symm
        have hcycH :
            (Walk.cons ((Subgraph.coe_adj H ⟨z, hzH⟩ ⟨y₂.1, hy₂H⟩).mpr hzy₂H) tailH).IsCycle := by
          rw [Walk.cons_isCycle_iff]
          exact ⟨htailH_path, hedge_tailH⟩
        exact hH_acyc _ hcycH
  · obtain ⟨_, _, qH, hqH_map⟩ := walk_sup_avoid_mem_left hinter hzH c hzc (hout hzc)
    have hqH_cyc : qH.IsCycle := by
      rw [← mapWalkSubgraph_isCycle_iff (le_sup_left : H ≤ H ⊔ K) (haK := x₀.2), hqH_map]
      exact hc
    exact hH_acyc _ hqH_cyc

/-- Gluing two tree subgraphs `H` and `K` along a single shared vertex `z` produces a tree
subgraph `H ⊔ K`. -/
private lemma isTree_sup_of_inter_verts_eq_singleton {H K : G.Subgraph}
    (hH : H.coe.IsTree) (hK : K.coe.IsTree) {z : V} (hinter : H.verts ∩ K.verts = {z}) :
    (H ⊔ K).coe.IsTree := by
  classical
  have hzH : z ∈ H.verts := (hinter ▸ Set.mem_singleton z).1
  have hzK : z ∈ K.verts := (hinter ▸ Set.mem_singleton z).2
  refine ⟨?_, ?_⟩
  · exact Subgraph.connected_iff'.mp (Subgraph.connected_sup
      (Subgraph.connected_iff'.mpr hH.connected).preconnected
      (Subgraph.connected_iff'.mpr hK.connected).preconnected
      ⟨z, hzH, hzK⟩)
  · intro x₀ c hc
    let z' : (H ⊔ K).verts := ⟨z, Or.inl hzH⟩
    by_cases hzc : z' ∈ c.support
    · have hadj : (H ⊔ K).Adj z (c.rotate z' hzc).snd.1 :=
        (c.rotate z' hzc).adj_snd (isCycle_rotate hc hzc).not_nil
      rcases hadj with hH_adj | hK_adj
      · exact not_isCycle_sup_of_left_acyclic hH.isAcyclic hinter hzH c hc
          (fun _ ↦ hH_adj) (fun hnot ↦ absurd hzc hnot)
      · have hinter' : K.verts ∩ H.verts = {z} := by rwa [Set.inter_comm]
        let e := subgraphEqIso (sup_comm H K)
        let cK := Walk.IsCycle.map (f := e.toHom) e.injective hc
        have hzcK : (⟨z, Or.inl hzK⟩ : (K ⊔ H).verts) ∈ (c.map e.toHom).support := by
          rw [Walk.support_map, List.mem_map]
          exact ⟨z', hzc, Subtype.ext rfl⟩
        exact not_isCycle_sup_of_left_acyclic hK.isAcyclic hinter' hzK (c.map e.toHom) cK
          (fun hzc' ↦ by
            have hrot_eq : ((c.map e.toHom).rotate (e.toHom z') hzc').snd.1 =
                (c.rotate z' hzc).snd.1 := by
              rw [rotate_map_of_injective e.toHom e.injective c hzc hzc']
              cases c.rotate z' hzc with
              | nil => rfl
              | cons _ _ => simp [Walk.map_cons, e, subgraphEqIso]
            exact hrot_eq ▸ hK_adj)
          (fun hnot ↦ absurd hzcK hnot)
    · rcases x₀.2 with hxH | hxK
      · exact not_isCycle_sup_of_left_acyclic hH.isAcyclic hinter hzH c hc
          (fun hzc' ↦ absurd hzc' hzc) (fun _ ↦ hxH)
      · have hinter' : K.verts ∩ H.verts = {z} := by rwa [Set.inter_comm]
        let e := subgraphEqIso (sup_comm H K)
        let cK := Walk.IsCycle.map (f := e.toHom) e.injective hc
        have hzcK : (⟨z, Or.inl hzK⟩ : (K ⊔ H).verts) ∉ (c.map e.toHom).support := by
          rw [Walk.support_map, List.mem_map]
          rintro ⟨y, hy, hyz⟩
          have hy_val : y.1 = z := congrArg Subtype.val hyz
          exact hzc ((Subtype.ext hy_val : y = z') ▸ hy)
        exact not_isCycle_sup_of_left_acyclic hK.isAcyclic hinter' hzK (c.map e.toHom) cK
          (fun hzc' ↦ absurd hzc' hzcK) (fun _ ↦ hxK)

private lemma isTree_toSubgraph_of_isPath {u v : V} {p : G.Walk u v} (hp : p.IsPath) :
    p.toSubgraph.coe.IsTree := by
  induction p with
  | @nil u₀ =>
    have heq : (Walk.nil : G.Walk u₀ u₀).toSubgraph = G.singletonSubgraph u₀ := by
      ext x y <;> simp [Walk.toSubgraph]
    rw [heq]
    exact SimpleGraph.IsTree.coe_singletonSubgraph G u₀
  | @cons a b c hadj q ih =>
    rw [Walk.cons_isPath_iff] at hp
    have heq : (Walk.cons hadj q).toSubgraph = G.subgraphOfAdj hadj ⊔ q.toSubgraph := by
      have h1 : Walk.cons hadj q = (Walk.cons hadj Walk.nil).append q := rfl
      rw [h1, Walk.toSubgraph_append, Walk.toSubgraph_cons_nil_eq_subgraphOfAdj]
    rw [heq]
    refine isTree_sup_of_inter_verts_eq_singleton
      (SimpleGraph.IsTree.coe_subgraphOfAdj hadj) (ih hp.1) (z := b) ?_
    ext x
    simp only [Set.mem_inter_iff, Walk.mem_verts_toSubgraph, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hxab, hx⟩
      rcases hxab with rfl | rfl
      · exact absurd hx hp.2
      · rfl
    · rintro rfl
      exact ⟨Or.inr rfl, q.start_mem_support⟩

end TreeGluing

section InitialTree

variable {V α : Type*} [LinearOrder α] {G : SimpleGraph V} {w : V → α}

private lemma dropUntil_eq_of_getLast?_filter {u v z : V} [DecidableEq V]
    {p : G.Walk u v} (hp : p.IsPath) (P : V → Prop) [DecidablePred P]
    (hz : z ∈ p.support) (hlast : (p.support.filter P).getLast? = some z) :
    ∀ y ∈ (p.dropUntil z hz).support, P y → y = z := by
  intro y hyr hyP
  cases hr_supp : (p.dropUntil z hz).support with
  | nil => simp [hr_supp] at hyr
  | cons hd tl =>
    have hhd : hd = z := by
      have := Walk.head_support (p.dropUntil z hz)
      simp only [hr_supp, List.head_cons] at this
      exact this
    rw [hhd] at hr_supp
    rw [hr_supp, List.mem_cons] at hyr
    rcases hyr with rfl | hy_tl
    · rfl
    · exfalso
      have hspec : p.support = (p.takeUntil z hz).support ++ tl := by
        have h1 := congrArg Walk.support (p.take_spec hz)
        rw [Walk.support_append, hr_supp, List.tail_cons] at h1
        exact h1.symm
      have hS_eq : p.support.filter P =
          ((p.takeUntil z hz).support.filter P) ++ (tl.filter P) := by
        simp only [hspec, List.filter_append]
      have htl_mem : y ∈ tl.filter P := List.mem_filter.mpr ⟨hy_tl, decide_eq_true hyP⟩
      have htl_ne : tl.filter P ≠ [] := List.ne_nil_of_mem htl_mem
      have hlast_tl : (p.support.filter P).getLast? = (tl.filter P).getLast? := by
        rw [hS_eq, List.getLast?_append_of_ne_nil _ htl_ne]
      rw [hlast_tl, List.getLast?_eq_some_getLast htl_ne, Option.some.injEq] at hlast
      have hz_in_tl : z ∈ tl := by
        rw [← hlast]
        exact (List.mem_filter.mp (List.getLast_mem htl_ne)).1
      have hz_in_take : z ∈ (p.takeUntil z hz).support := Walk.end_mem_support _
      have hnodup := hp.support_nodup
      rw [hspec, List.nodup_append] at hnodup
      exact hnodup.2.2 z hz_in_take z hz_in_tl rfl

private lemma exists_tree_for_leaf_list {u : V} (hu_core : u ∈ core G w) :
    ∀ (L : List V), (∀ v ∈ L, v ∈ G.leafSet) →
      ∃ (T : G.Subgraph) (hu : u ∈ T.verts),
        T.coe.IsTree ∧
        (∀ v ∈ L, ∃ (hv : v ∈ T.verts) (p : T.coe.Walk ⟨u, hu⟩ ⟨v, hv⟩),
          p.IsPath ∧ IsWeightedMonotoneWalk (w ∘ Subtype.val) p) ∧
        (∀ (x : V) (hx : x ∈ T.verts), x = u ∨ ∃ v ∈ L, ∃ (hv : v ∈ T.verts)
          (p : T.coe.Walk ⟨u, hu⟩ ⟨v, hv⟩),
          p.IsPath ∧ IsWeightedMonotoneWalk (w ∘ Subtype.val) p ∧
            (⟨x, hx⟩ : T.verts) ∈ p.support)
  | [], _ => by
    refine ⟨G.singletonSubgraph u, rfl, SimpleGraph.IsTree.coe_singletonSubgraph G u, ?_, ?_⟩
    · intro v hv
      simp at hv
    · intro x hx
      exact Or.inl hx
  | v :: L', hL => by
    classical
    obtain ⟨T, hu, hTree, hL', hCov⟩ :=
      exists_tree_for_leaf_list hu_core L' (fun x hx ↦ hL x (List.mem_cons_of_mem v hx))
    obtain ⟨p, hp, hm⟩ := hu_core v (hL v List.mem_cons_self)
    let S := p.support.filter (fun x ↦ x ∈ T.verts)
    have huS : u ∈ S := List.mem_filter.mpr ⟨p.start_mem_support, decide_eq_true hu⟩
    have hS_ne : S ≠ [] := List.ne_nil_of_mem huS
    let z := S.getLast hS_ne
    have hz_mem_S : z ∈ S := List.getLast_mem hS_ne
    have hz_supp : z ∈ p.support := (List.mem_filter.mp hz_mem_S).1
    have hz_T : z ∈ T.verts := decide_eq_true_eq.mp (List.mem_filter.mp hz_mem_S).2
    have hz_last : ∀ y ∈ (p.dropUntil z hz_supp).support, y ∈ T.verts → y = z :=
      dropUntil_eq_of_getLast?_filter hp (fun x ↦ x ∈ T.verts) hz_supp
        (List.getLast?_eq_some_getLast hS_ne)
    have hinter : T.verts ∩ (p.dropUntil z hz_supp).toSubgraph.verts = {z} := by
      ext x
      simp only [Set.mem_inter_iff, Walk.mem_verts_toSubgraph, Set.mem_singleton_iff]
      exact ⟨fun ⟨hxT, hxr⟩ ↦ hz_last x hxr hxT,
        fun h ↦ h.symm ▸ ⟨hz_T, (p.dropUntil z hz_supp).start_mem_support⟩⟩
    let T' := T ⊔ (p.dropUntil z hz_supp).toSubgraph
    have hTree' : T'.coe.IsTree :=
      isTree_sup_of_inter_verts_eq_singleton hTree
        (isTree_toSubgraph_of_isPath (hp.dropUntil hz_supp)) hinter
    have hu' : u ∈ T'.verts := Set.mem_union_left _ hu
    have hv' : v ∈ T'.verts :=
      Set.mem_union_right _ (Walk.end_mem_verts_toSubgraph (p.dropUntil z hz_supp))
    have hz' : z ∈ T'.verts := Set.mem_union_left _ hz_T
    have hq₀_exists : ∃ q₀ : T.coe.Walk ⟨u, hu⟩ ⟨z, hz_T⟩,
        q₀.IsPath ∧ IsWeightedMonotoneWalk (w ∘ Subtype.val) q₀ := by
      rcases hCov z hz_T with hzu | ⟨w₀, hw₀L, hw₀T, pw₀, hpw₀_path, hpw₀_mono, hz_pw₀⟩
      · have hnil_path : ∀ {a b : T.verts} (_ : a = b),
            ∃ q₀ : T.coe.Walk a b, q₀.IsPath ∧ IsWeightedMonotoneWalk (w ∘ Subtype.val) q₀ := by
          rintro a b rfl
          exact ⟨Walk.nil, Walk.IsPath.nil, isWeightedMonotoneWalk_nil _ _⟩
        exact hnil_path (Subtype.ext hzu.symm)
      · refine ⟨pw₀.takeUntil ⟨z, hz_T⟩ hz_pw₀, hpw₀_path.takeUntil hz_pw₀, ?_⟩
        exact isWeightedMonotoneWalk_of_sublist
          (pw₀.support_takeUntil_prefix_support hz_pw₀).sublist hpw₀_mono
    obtain ⟨q₀, hq₀_path, hq₀_mono⟩ := hq₀_exists
    let q₁ : T'.coe.Walk ⟨u, hu'⟩ ⟨z, hz'⟩ :=
      mapWalkSubgraph (le_sup_left : T ≤ T') hu' hz' q₀
    let r₁ : T'.coe.Walk ⟨z, hz'⟩ ⟨v, hv'⟩ :=
      mapWalkSubgraph (le_sup_right : (p.dropUntil z hz_supp).toSubgraph ≤ T')
        hz' hv' (p.dropUntil z hz_supp).mapToSubgraph
    let q_new : T'.coe.Walk ⟨u, hu'⟩ ⟨v, hv'⟩ := q₁.append r₁
    have hq₁_path : q₁.IsPath := mapWalkSubgraph_isPath (le_sup_left : T ≤ T') hu' hz' hq₀_path
    have hr₁_path : r₁.IsPath := by
      have hmap_r : ((p.dropUntil z hz_supp).mapToSubgraph.map
          (p.dropUntil z hz_supp).toSubgraph.hom).IsPath := by
        rw [Walk.map_mapToSubgraph_hom]
        exact hp.dropUntil hz_supp
      exact mapWalkSubgraph_isPath
        (le_sup_right : (p.dropUntil z hz_supp).toSubgraph ≤ T') hz' hv' hmap_r.of_map
    have hq_new_path : q_new.IsPath := by
      rw [Walk.isPath_append]
      refine ⟨hq₁_path, hr₁_path.tail, List.disjoint_left.mpr fun a ha_q₁ ha_r₁ ↦ ?_⟩
      obtain ⟨b₁, _, hb₁⟩ :=
        (mem_support_mapWalkSubgraph_iff (le_sup_left : T ≤ T') hu' hz' q₀ a).mp ha_q₁
      obtain ⟨b₂, _, hb₂⟩ :=
        (mem_support_mapWalkSubgraph_iff
          (le_sup_right : (p.dropUntil z hz_supp).toSubgraph ≤ T') hz' hv'
          (p.dropUntil z hz_supp).mapToSubgraph a).mp (List.mem_of_mem_tail ha_r₁)
      have haT : a.1 ∈ T.verts := hb₁ ▸ b₁.2
      have har : a.1 ∈ (p.dropUntil z hz_supp).support :=
        hb₂ ▸ (p.dropUntil z hz_supp).mem_verts_toSubgraph.mp b₂.2
      have haz : a = ⟨z, hz'⟩ := Subtype.ext (hz_last a.1 har haT)
      rw [haz] at ha_r₁
      have hnodup_r₁ := hr₁_path.support_nodup
      obtain ⟨hd, tl, hsupp_r₁⟩ := List.exists_cons_of_ne_nil (Walk.support_ne_nil r₁)
      have hhd : hd = ⟨z, hz'⟩ := by
        have := Walk.head_support r₁
        simp only [hsupp_r₁, List.head_cons] at this
        exact this
      rw [hsupp_r₁, List.tail_cons] at ha_r₁
      rw [hsupp_r₁, hhd, List.nodup_cons] at hnodup_r₁
      exact hnodup_r₁.1 ha_r₁
    have hq_new_mono : IsWeightedMonotoneWalk (w ∘ Subtype.val) q_new := by
      have hwalk := isWeightedMonotoneWalk_append_dropUntil hz_supp
        ((isWeightedMonotoneWalk_map_iff w T.hom q₀).mpr hq₀_mono) hm
      have hsupp_eq : q_new.support.map (w ∘ Subtype.val) =
          ((q₀.map T.hom).append (p.dropUntil z hz_supp)).support.map w := by
        have hq₁_supp : q₁.support.map Subtype.val = q₀.support.map Subtype.val :=
          mapWalkSubgraph_support_map_val (le_sup_left : T ≤ T') hu' hz' q₀
        have hr₁_supp : r₁.support.map Subtype.val =
            (p.dropUntil z hz_supp).mapToSubgraph.support.map Subtype.val :=
          mapWalkSubgraph_support_map_val
            (le_sup_right : (p.dropUntil z hz_supp).toSubgraph ≤ T')
            hz' hv' (p.dropUntil z hz_supp).mapToSubgraph
        have hq₀_supp : (q₀.map T.hom).support = q₀.support.map Subtype.val := by
          rw [Walk.support_map]
          rfl
        have hr_supp : (p.dropUntil z hz_supp).support.tail =
            ((p.dropUntil z hz_supp).mapToSubgraph.support.map Subtype.val).tail := by
          have hmap_hom := congrArg Walk.support (p.dropUntil z hz_supp).map_mapToSubgraph_hom
          rw [Walk.support_map] at hmap_hom
          exact congrArg List.tail hmap_hom.symm
        dsimp only [q_new]
        rw [Walk.support_append q₁ r₁, List.map_append, ← List.map_map, hq₁_supp,
          ← List.map_map, List.map_tail, hr₁_supp, ← hr_supp,
          Walk.support_append (q₀.map T.hom) (p.dropUntil z hz_supp),
          List.map_append, hq₀_supp]
        rfl
      simp only [isWeightedMonotoneWalk_iff, isWeightedNondecreasing_iff,
        isWeightedNonincreasing_iff, hsupp_eq]
      exact hwalk
    refine ⟨T', hu', hTree', ?_, ?_⟩
    · intro w_leaf hw_mem
      rw [List.mem_cons] at hw_mem
      rcases hw_mem with rfl | hwL'
      · exact ⟨hv', q_new, hq_new_path, hq_new_mono⟩
      · obtain ⟨hwT, pw, hpw_path, hpw_mono⟩ := hL' w_leaf hwL'
        have hwT' : w_leaf ∈ T'.verts := Set.mem_union_left _ hwT
        refine ⟨hwT', mapWalkSubgraph (le_sup_left : T ≤ T') hu' hwT' pw,
          mapWalkSubgraph_isPath (le_sup_left : T ≤ T') hu' hwT' hpw_path, ?_⟩
        exact (isWeightedMonotoneWalk_mapWalkSubgraph (le_sup_left : T ≤ T') hu' hwT' pw).mpr
          hpw_mono
    · intro x hxT'
      rcases hxT' with hxT | hxr
      · rcases hCov x hxT with rfl | ⟨w₀, hw₀L', hw₀T, pw₀, hpw₀_path, hpw₀_mono, hx_pw₀⟩
        · exact Or.inl rfl
        · have hw₀T' : w₀ ∈ T'.verts := Set.mem_union_left _ hw₀T
          let pw₀' := mapWalkSubgraph (le_sup_left : T ≤ T') hu' hw₀T' pw₀
          refine Or.inr ⟨w₀, List.mem_cons_of_mem v hw₀L', hw₀T', pw₀',
            mapWalkSubgraph_isPath (le_sup_left : T ≤ T') hu' hw₀T' hpw₀_path, ?_, ?_⟩
          · exact (isWeightedMonotoneWalk_mapWalkSubgraph (le_sup_left : T ≤ T') hu' hw₀T' pw₀).mpr
              hpw₀_mono
          · exact (mem_support_mapWalkSubgraph_iff (le_sup_left : T ≤ T') hu' hw₀T' pw₀ _).mpr
              ⟨⟨x, hxT⟩, hx_pw₀, rfl⟩
      · refine Or.inr ⟨v, List.mem_cons_self, hv', q_new,
          hq_new_path, hq_new_mono, ?_⟩
        rw [Walk.mem_support_append_iff]
        right
        have hx_supp : x ∈ (p.dropUntil z hz_supp).support :=
          (p.dropUntil z hz_supp).mem_verts_toSubgraph.mp hxr
        have hmem_map : x ∈ ((p.dropUntil z hz_supp).mapToSubgraph.map
            (p.dropUntil z hz_supp).toSubgraph.hom).support := by
          rw [Walk.map_mapToSubgraph_hom]
          exact hx_supp
        rw [Walk.support_map, List.mem_map] at hmem_map
        rcases hmem_map with ⟨b, hb, hbx⟩
        exact (mem_support_mapWalkSubgraph_iff
          (le_sup_right : (p.dropUntil z hz_supp).toSubgraph ≤ T') hz' hv'
          (p.dropUntil z hz_supp).mapToSubgraph _).mpr ⟨b, hb, hbx⟩

private lemma exists_initial_tree_subgraph [Finite V] {u : V} (hu_core : u ∈ core G w) :
    ∃ (T : G.Subgraph) (hu : u ∈ T.verts),
      T.coe.IsTree ∧
      G.leafSet ⊆ T.verts ∧
      (∀ v ∈ G.leafSet, ∃ (hv : v ∈ T.verts) (p : T.coe.Walk ⟨u, hu⟩ ⟨v, hv⟩),
        p.IsPath ∧ IsWeightedMonotoneWalk (w ∘ Subtype.val) p) := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨T, hu, hTree, hL, _⟩ := exists_tree_for_leaf_list hu_core G.leafFinset.toList
    (fun v hv ↦ G.mem_leafFinset.mp (Finset.mem_toList.mp hv))
  refine ⟨T, hu, hTree, ?_, ?_⟩
  · intro v hv
    obtain ⟨hvT, _⟩ := hL v (Finset.mem_toList.mpr (G.mem_leafFinset.mpr hv))
    exact hvT
  · intro v hv
    exact hL v (Finset.mem_toList.mpr (G.mem_leafFinset.mpr hv))

end InitialTree

section LeafPruningAndMain

variable {V α : Type*} [LinearOrder α] {G : SimpleGraph V} {w : V → α}

private lemma mem_leafSet_coe_of_mem_leafSet (hleaf : 2 ≤ G.leafSet.ncard)
    {T : G.Subgraph} (hConn : T.coe.Connected) (hSub : G.leafSet ⊆ T.verts)
    {v : V} (hv : v ∈ G.leafSet) :
    (⟨v, hSub hv⟩ : T.verts) ∈ T.coe.leafSet := by
  rw [SimpleGraph.mem_leafSet_iff, SimpleGraph.isLeaf_iff]
  have hdiff_ne : (G.leafSet \ {v}).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hsub_sing : G.leafSet ⊆ {v} := Set.sdiff_eq_empty.mp hempty
    have hle1 : G.leafSet.ncard ≤ 1 := by
      simpa using Set.ncard_le_ncard hsub_sing
    omega
  obtain ⟨w₀, hw₀_leaf, hw₀_ne⟩ := hdiff_ne
  have hne_T : (⟨v, hSub hv⟩ : T.verts) ≠ ⟨w₀, hSub hw₀_leaf⟩ :=
    fun h ↦ hw₀_ne (congrArg Subtype.val h).symm
  obtain ⟨p⟩ := hConn ⟨v, hSub hv⟩ ⟨w₀, hSub hw₀_leaf⟩
  cases p with
  | nil => exact absurd rfl hne_T
  | @cons _ y _ hy _ =>
    refine ⟨y, hy, fun z hz ↦ ?_⟩
    have hvG : G.IsLeaf v := G.mem_leafSet_iff.mp hv
    exact Subtype.ext (hvG.eq_of_adj (T.adj_sub hz) (T.adj_sub hy))

private lemma walk_lift_deleteVerts {T : G.Subgraph} {x : T.verts}
    {a b : T.verts} (p : T.coe.Walk a b) (hx_not : x ∉ p.support) :
    ∃ (ha : a.1 ∈ (T.deleteVerts {x.1}).verts) (hb : b.1 ∈ (T.deleteVerts {x.1}).verts)
      (p' : (T.deleteVerts {x.1}).coe.Walk ⟨a.1, ha⟩ ⟨b.1, hb⟩),
      mapWalkSubgraph Subgraph.deleteVerts_le a.2 b.2 p' = p := by
  induction p with
  | nil =>
    rename_i u₀
    have ha : u₀.1 ∈ (T.deleteVerts {x.1}).verts :=
      ⟨u₀.2, fun h ↦ hx_not (by
        rw [Set.mem_singleton_iff] at h
        rw [Subtype.ext h]
        exact Walk.start_mem_support _)⟩
    exact ⟨ha, ha, Walk.nil, rfl⟩
  | @cons u v w' huv q ih =>
    simp only [Walk.support_cons, List.mem_cons, not_or] at hx_not
    have hu : u.1 ∈ (T.deleteVerts {x.1}).verts :=
      ⟨u.2, fun h ↦ hx_not.1 (Subtype.ext h.symm)⟩
    obtain ⟨hv, hw', q', hmap⟩ := ih hx_not.2
    have huv' : (T.deleteVerts {x.1}).coe.Adj ⟨u.1, hu⟩ ⟨v.1, hv⟩ := by
      rw [Subgraph.coe_adj, Subgraph.deleteVerts_adj]
      exact ⟨hu.1, hu.2, hv.1, hv.2, huv⟩
    refine ⟨hu, hw',
      @Walk.cons _ (T.deleteVerts {x.1}).coe ⟨u.1, hu⟩ ⟨v.1, hv⟩ ⟨w'.1, hw'⟩ huv' q', ?_⟩
    simp only [mapWalkSubgraph, hmap]

private lemma prune_step_subgraph [Finite V] {T : G.Subgraph} (hTree : T.coe.IsTree)
    (_hSub : G.leafSet ⊆ T.verts) {c : T.verts}
    (hCore : ∀ v ∈ G.leafSet, ∃ (hv : v ∈ T.verts) (p : T.coe.Walk c ⟨v, hv⟩),
      p.IsPath ∧ IsWeightedMonotoneWalk (w ∘ Subtype.val) p)
    {x : T.verts} (hxLeaf : T.coe.IsLeaf x) (hxNotG : x.1 ∉ G.leafSet) :
    ∃ (T' : G.Subgraph) (c' : T'.verts),
      T'.verts.ncard < T.verts.ncard ∧
      T'.coe.IsTree ∧
      G.leafSet ⊆ T'.verts ∧
      (∀ v ∈ G.leafSet, ∃ (hv : v ∈ T'.verts) (p : T'.coe.Walk c' ⟨v, hv⟩),
        p.IsPath ∧ IsWeightedMonotoneWalk (w ∘ Subtype.val) p) := by
  have := Fintype.ofFinite V
  classical
  let T₁ := T.deleteVerts {x.1}
  have hT₁_acyc : T₁.coe.IsAcyclic :=
    hTree.isAcyclic.comap (Subgraph.inclusion Subgraph.deleteVerts_le)
      (fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
  have hstep₁ : ∃ (c₁ : T₁.verts),
      ∀ v ∈ G.leafSet, ∃ (hv₁ : v ∈ T₁.verts) (q : T₁.coe.Walk c₁ ⟨v, hv₁⟩),
        q.IsPath ∧ IsWeightedMonotoneWalk (w ∘ Subtype.val) q := by
    by_cases hxc : x = c
    · have hcLeaf : T.coe.IsLeaf c := hxc ▸ hxLeaf
      obtain ⟨u₁, hadj_cu₁, huniq⟩ := SimpleGraph.isLeaf_iff.mp hcLeaf
      have hu₁_T₁ : u₁.1 ∈ T₁.verts :=
        ⟨u₁.2, fun h ↦ hadj_cu₁.ne'
          (Subtype.ext ((Set.mem_singleton_iff.mp h).trans (congrArg Subtype.val hxc)))⟩
      refine ⟨⟨u₁.1, hu₁_T₁⟩, fun v hv ↦ ?_⟩
      obtain ⟨hvT, p, hp, hm⟩ := hCore v hv
      have hcv : c ≠ ⟨v, hvT⟩ := fun h ↦ hxNotG (hxc ▸ (congrArg Subtype.val h ▸ hv))
      cases p with
      | nil => exact absurd rfl hcv
      | @cons _ y _ hadj q =>
        rw [Walk.cons_isPath_iff] at hp
        have hyu₁ : y = u₁ := huniq y hadj
        subst y
        obtain ⟨_, hv₁, q', hmap⟩ := walk_lift_deleteVerts q (hxc ▸ hp.2)
        refine ⟨hv₁, q', ?_, ?_⟩
        · rw [← mapWalkSubgraph_isPath_iff Subgraph.deleteVerts_le (haK := u₁.2) (hbK := hvT),
            hmap]
          exact hp.1
        · have hm_q : IsWeightedMonotoneWalk (w ∘ Subtype.val) q :=
            isWeightedMonotoneWalk_of_sublist (List.sublist_cons_self _ _) hm
          rw [← hmap, isWeightedMonotoneWalk_mapWalkSubgraph] at hm_q
          exact hm_q
    · have hc_T₁ : c.1 ∈ T₁.verts :=
        ⟨c.2, fun h ↦ hxc (Subtype.ext (Set.mem_singleton_iff.mp h).symm)⟩
      refine ⟨⟨c.1, hc_T₁⟩, fun v hv ↦ ?_⟩
      obtain ⟨hvT, p, hp, hm⟩ := hCore v hv
      have hx_not_p : x ∉ p.support := by
        intro hx_supp
        have hcx : c ≠ x := Ne.symm hxc
        have hxv : x ≠ ⟨v, hvT⟩ := fun h ↦ hxNotG (congrArg Subtype.val h ▸ hv)
        generalize hrev_eq : (p.takeUntil x hx_supp).reverse = rev
        cases rev with
        | nil => exact hcx rfl
        | @cons _ a _ hadj₁ q₁ =>
          generalize hdrop_eq : p.dropUntil x hx_supp = drop
          cases drop with
          | nil => exact hxv rfl
          | @cons _ b _ hadj₂ q₂ =>
            have hab : a = b := hxLeaf.eq_of_adj hadj₁ hadj₂
            subst hab
            have hspec : p.support = (p.takeUntil x hx_supp).support ++ q₂.support := by
              have h1 := congrArg Walk.support (p.take_spec hx_supp)
              rw [Walk.support_append, hdrop_eq, Walk.support_cons, List.tail_cons] at h1
              exact h1.symm
            have ha_take : a ∈ (p.takeUntil x hx_supp).support := by
              have : a ∈ (p.takeUntil x hx_supp).reverse.support := by simp [hrev_eq]
              rwa [Walk.support_reverse, List.mem_reverse] at this
            have ha_q₂ : a ∈ q₂.support := Walk.start_mem_support q₂
            have hnodup := hp.support_nodup
            rw [hspec, List.nodup_append] at hnodup
            exact hnodup.2.2 a ha_take a ha_q₂ rfl
      obtain ⟨_, hv₁, p', hmap⟩ := walk_lift_deleteVerts p hx_not_p
      refine ⟨hv₁, p', ?_, ?_⟩
      · rw [← mapWalkSubgraph_isPath_iff Subgraph.deleteVerts_le (haK := c.2) (hbK := hvT),
          hmap]
        exact hp
      · rw [← hmap, isWeightedMonotoneWalk_mapWalkSubgraph] at hm
        exact hm
  obtain ⟨c₁, hCore₁⟩ := hstep₁
  let branchSub : V → G.Subgraph := fun v ↦
    if hv : v ∈ G.leafSet then
      ((hCore₁ v hv).choose_spec.choose.map T₁.hom).toSubgraph
    else
      G.singletonSubgraph c₁.1
  let T' := G.singletonSubgraph c₁.1 ⊔ G.leafFinset.sup branchSub
  have hT'_le_T₁ : T' ≤ T₁ := by
    refine sup_le ?_ (Finset.sup_le fun v _ ↦ ?_)
    · refine ⟨fun a ha ↦ ?_, fun {a b} hab ↦ False.elim hab⟩
      change a ∈ ({c₁.1} : Set V) at ha
      rw [Set.mem_singleton_iff] at ha
      exact ha ▸ c₁.2
    · dsimp only [branchSub]
      split_ifs with hv
      · refine ⟨fun a ha ↦ ?_, fun {a b} hab ↦ ?_⟩
        · rw [Walk.mem_verts_toSubgraph, Walk.support_map, List.mem_map] at ha
          rcases ha with ⟨b, _, rfl⟩
          exact b.2
        · rw [Walk.adj_toSubgraph_iff_mem_edges, Walk.edges_map, List.mem_map] at hab
          rcases hab with ⟨e, he, h_eq⟩
          induction e using Sym2.ind with
          | _ u' v' =>
            change s(u'.1, v'.1) = s(a, b) at h_eq
            rw [Sym2.eq_iff] at h_eq
            rcases h_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rw [← Subgraph.coe_adj]
              exact Walk.edges_subset_edgeSet _ he
            · rw [← Subgraph.coe_adj]
              exact (Walk.edges_subset_edgeSet _ he).symm
      · refine ⟨fun a ha ↦ ?_, fun {a b} hab ↦ False.elim hab⟩
        change a ∈ ({c₁.1} : Set V) at ha
        rw [Set.mem_singleton_iff] at ha
        exact ha ▸ c₁.2
  have hT'_verts_le : T'.verts ⊆ T₁.verts := Subgraph.verts_mono hT'_le_T₁
  have hT'_acyc : T'.coe.IsAcyclic :=
    hT₁_acyc.comap (Subgraph.inclusion hT'_le_T₁) (fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
  have hc₁_mem_branch : ∀ v : V, c₁.1 ∈ (branchSub v).verts := by
    intro v
    dsimp only [branchSub]
    split_ifs with hv
    · exact Walk.start_mem_verts_toSubgraph _
    · rfl
  have hbranch_conn : ∀ v : V, (branchSub v).Connected := by
    intro v
    dsimp only [branchSub]
    split_ifs with hv
    · exact Walk.toSubgraph_connected _
    · exact Subgraph.singletonSubgraph_connected
  have hsup_conn : ∀ s : Finset V, (G.singletonSubgraph c₁.1 ⊔ s.sup branchSub).Connected := by
    intro s
    induction s using Finset.induction with
    | empty =>
      simpa using Subgraph.singletonSubgraph_connected
    | @insert a s ha ih =>
      have heq : G.singletonSubgraph c₁.1 ⊔ (insert a s).sup branchSub =
          (G.singletonSubgraph c₁.1 ⊔ s.sup branchSub) ⊔ branchSub a := by
        rw [Finset.sup_insert, sup_comm (branchSub a), sup_assoc]
      rw [heq]
      refine Subgraph.connected_sup ih.preconnected (hbranch_conn a).preconnected ?_
      exact ⟨c₁.1, Set.mem_union_left _ rfl, hc₁_mem_branch a⟩
  have hT'_conn : T'.coe.Connected := Subgraph.connected_iff'.mp (hsup_conn G.leafFinset)
  have hT'_ncard : T'.verts.ncard < T.verts.ncard := by
    refine lt_of_le_of_lt (Set.ncard_le_ncard hT'_verts_le) ?_
    have hx_mem : x.1 ∈ T.verts := x.2
    have hT₁_eq : T₁.verts = T.verts \ {x.1} := rfl
    rw [hT₁_eq, Set.ncard_sdiff_singleton_of_mem hx_mem]
    have hpos : 0 < T.verts.ncard := Nat.pos_of_ne_zero fun h0 ↦ by
      rw [Set.ncard_eq_zero] at h0
      exact Set.notMem_empty x.1 (h0 ▸ hx_mem)
    omega
  have hc₁_T' : c₁.1 ∈ T'.verts := Set.mem_union_left _ rfl
  refine ⟨T', ⟨c₁.1, hc₁_T'⟩, hT'_ncard, ⟨hT'_conn, hT'_acyc⟩, ?_, ?_⟩
  · intro v hv
    have hv_fin : v ∈ G.leafFinset := G.mem_leafFinset.mpr hv
    have hle : branchSub v ≤ T' := le_sup_of_le_right (Finset.le_sup hv_fin)
    apply Subgraph.verts_mono hle
    simp only [branchSub, hv, ↓reduceDIte]
    exact Walk.end_mem_verts_toSubgraph _
  · intro v hv
    have hv_fin : v ∈ G.leafFinset := G.mem_leafFinset.mpr hv
    have hle : branchSub v ≤ T' := le_sup_of_le_right (Finset.le_sup hv_fin)
    have hbranch_eq : branchSub v = ((hCore₁ v hv).choose_spec.choose.map T₁.hom).toSubgraph := by
      simp only [branchSub, hv, ↓reduceDIte]
    have hle' : ((hCore₁ v hv).choose_spec.choose.map T₁.hom).toSubgraph ≤ T' := hbranch_eq ▸ hle
    have hv_T' : v ∈ T'.verts :=
      Subgraph.verts_mono hle' (Walk.end_mem_verts_toSubgraph _)
    let q_T' : T'.coe.Walk ⟨c₁.1, hc₁_T'⟩ ⟨v, hv_T'⟩ :=
      mapWalkSubgraph hle' hc₁_T' hv_T'
        ((hCore₁ v hv).choose_spec.choose.map T₁.hom).mapToSubgraph
    refine ⟨hv_T', q_T', ?_, ?_⟩
    · have hmap_sub : (((hCore₁ v hv).choose_spec.choose.map T₁.hom).mapToSubgraph.map
          ((hCore₁ v hv).choose_spec.choose.map T₁.hom).toSubgraph.hom).IsPath := by
        rw [Walk.map_mapToSubgraph_hom]
        exact (hCore₁ v hv).choose_spec.choose_spec.1.map (fun _ _ h ↦ Subtype.ext h)
      exact mapWalkSubgraph_isPath hle' hc₁_T' hv_T' hmap_sub.of_map
    · have hmono_map : IsWeightedMonotoneWalk (w ∘ Subtype.val)
          ((hCore₁ v hv).choose_spec.choose.map T₁.hom).mapToSubgraph := by
        rw [isWeightedMonotoneWalk_mapToSubgraph, isWeightedMonotoneWalk_map_iff]
        exact (hCore₁ v hv).choose_spec.choose_spec.2
      exact (isWeightedMonotoneWalk_mapWalkSubgraph hle' hc₁_T' hv_T' _).mpr hmono_map

private lemma exists_pruned_tree_subgraph [Finite V] (hleaf : 2 ≤ G.leafSet.ncard) :
    ∀ (n : ℕ) (T : G.Subgraph) (c : T.verts),
      T.verts.ncard ≤ n →
      T.coe.IsTree →
      G.leafSet ⊆ T.verts →
      (∀ v ∈ G.leafSet, ∃ (hv : v ∈ T.verts) (p : T.coe.Walk c ⟨v, hv⟩),
        p.IsPath ∧ IsWeightedMonotoneWalk (w ∘ Subtype.val) p) →
      ∃ T' : G.Subgraph, T'.coe.IsTree ∧ Subtype.val '' T'.coe.leafSet = G.leafSet ∧
        IsStarConvex T'.coe (w ∘ Subtype.val)
  | n, T, c, hcard, hTree, hSub, hCore => by
    classical
    by_cases hAll : ∀ x : T.verts, T.coe.IsLeaf x → x.1 ∈ G.leafSet
    · have hleaf_eq : Subtype.val '' T.coe.leafSet = G.leafSet := by
        ext v
        simp only [Set.mem_image, SimpleGraph.mem_leafSet_iff]
        constructor
        · rintro ⟨x, hx, rfl⟩
          exact hAll x hx
        · intro hv
          exact ⟨⟨v, hSub hv⟩, mem_leafSet_coe_of_mem_leafSet hleaf hTree.connected hSub hv, rfl⟩
      refine ⟨T, hTree, hleaf_eq, ?_, c, fun y hy ↦ ?_⟩
      · have hne : G.leafSet.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
        rw [← hleaf_eq] at hne
        exact hne.of_image
      · have hyG : y.1 ∈ G.leafSet := hAll y (T.coe.mem_leafSet_iff.mp hy)
        obtain ⟨hv, p, hp, hm⟩ := hCore y.1 hyG
        exact ⟨p, hp, hm⟩
    · push Not at hAll
      obtain ⟨x, hxLeaf, hxNotG⟩ := hAll
      obtain ⟨T', c', hlt, hTree', hSub', hCore'⟩ :=
        prune_step_subgraph hTree hSub hCore hxLeaf hxNotG
      cases n with
      | zero => omega
      | succ m =>
        exact exists_pruned_tree_subgraph hleaf m T' c' (by omega) hTree' hSub' hCore'

/-- **Theorem 2.6 (forward direction)**: if `G` is a finite star-convex weighted graph with at
least two leaves (`2 ≤ G.leafSet.ncard`, Introduction line 138), then `G` contains a star-convex
tree subgraph `T` having the exact same leaf set as `G`. -/
theorem exists_tree_subgraph_of_isStarConvex [Finite V] (hleaf : 2 ≤ G.leafSet.ncard)
    (hsc : IsStarConvex G w) :
    ∃ T : G.Subgraph, T.coe.IsTree ∧ Subtype.val '' T.coe.leafSet = G.leafSet ∧
      IsStarConvex T.coe (w ∘ Subtype.val) := by
  obtain ⟨_, u, hu_core⟩ := hsc
  obtain ⟨T₀, hu₀, hTree₀, hSub₀, hCore₀⟩ := exists_initial_tree_subgraph hu_core
  exact exists_pruned_tree_subgraph hleaf T₀.verts.ncard T₀ ⟨u, hu₀⟩ le_rfl
    hTree₀ hSub₀ hCore₀

/-- **Theorem 2.6 (`\Thm{201}`)**: a finite weighted simple graph `(G, w)` with at least two
leaves is star-convex if and only if there exists a star-convex tree subgraph `T ⊆ G` with
`V_ℓ(T) = V_ℓ(G)`. -/
theorem isStarConvex_iff_exists_tree_subgraph [Finite V] (hleaf : 2 ≤ G.leafSet.ncard) :
    IsStarConvex G w ↔
      ∃ T : G.Subgraph, T.coe.IsTree ∧ Subtype.val '' T.coe.leafSet = G.leafSet ∧
        IsStarConvex T.coe (w ∘ Subtype.val) :=
  ⟨exists_tree_subgraph_of_isStarConvex hleaf,
    fun ⟨_, _, hl, hsc⟩ ↦ isStarConvex_of_subgraph hl hsc⟩

end LeafPruningAndMain

section ConcreteWitness

/-- A 6-vertex graph consisting of a 4-cycle `0 - 1 - 2 - 3 - 0` with two pendant leaves `4`
(adjacent to `0`) and `5` (adjacent to `2`). -/
def c4TwoLeavesGraph : SimpleGraph (Fin 6) where
  Adj u v :=
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
    (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
    (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨
    (u = 3 ∧ v = 0) ∨ (u = 0 ∧ v = 3) ∨
    (u = 0 ∧ v = 4) ∨ (u = 4 ∧ v = 0) ∨
    (u = 2 ∧ v = 5) ∨ (u = 5 ∧ v = 2)
  symm := ⟨fun _ _ ↦ by grind⟩
  loopless := ⟨fun u ↦ by revert u; decide⟩

private instance : DecidableRel c4TwoLeavesGraph.Adj := fun _ _ ↦
  inferInstanceAs (Decidable (_ ∨ _))

/-- Vertex weights on `c4TwoLeavesGraph` making vertex `0` a core vertex via the monotone paths
`0 - 4` (`1 ≥ 0`) and `0 - 1 - 2 - 5` (`1 ≤ 2 ≤ 3 ≤ 4`). -/
def c4TwoLeavesWeight : Fin 6 → ℝ
  | 0 => 1
  | 1 => 2
  | 2 => 3
  | 3 => 2
  | 4 => 0
  | 5 => 4

/-- Non-vacuity witness for Theorem 2.6 (`isStarConvex_iff_exists_tree_subgraph`):
`c4TwoLeavesGraph` is not a tree, has `2` leaves, is star-convex under `c4TwoLeavesWeight`,
and admits an extracted star-convex tree subgraph with the same leaf set. -/
theorem exists_nonTree_isStarConvex_iff_witness :
    ¬ c4TwoLeavesGraph.IsTree ∧
      2 ≤ c4TwoLeavesGraph.leafSet.ncard ∧
      IsStarConvex c4TwoLeavesGraph c4TwoLeavesWeight ∧
      (∃ T : c4TwoLeavesGraph.Subgraph,
        T.coe.IsTree ∧
        Subtype.val '' T.coe.leafSet = c4TwoLeavesGraph.leafSet ∧
        IsStarConvex T.coe (c4TwoLeavesWeight ∘ Subtype.val)) := by
  have hnot_tree : ¬ c4TwoLeavesGraph.IsTree := by
    intro hTree
    have hcyc : (Walk.cons (by decide : c4TwoLeavesGraph.Adj 0 1)
        (Walk.cons (by decide : c4TwoLeavesGraph.Adj 1 2)
          (Walk.cons (by decide : c4TwoLeavesGraph.Adj 2 3)
            (Walk.cons (by decide : c4TwoLeavesGraph.Adj 3 0) Walk.nil)))).IsCycle := by
      rw [Walk.isCycle_def, Walk.isTrail_def]
      decide
    exact hTree.isAcyclic _ hcyc
  have hleaf_eq : c4TwoLeavesGraph.leafSet = {4, 5} := by
    ext v
    simp only [SimpleGraph.mem_leafSet_iff, SimpleGraph.isLeaf_iff, ExistsUnique,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    fin_cases v <;> decide
  have hncard : 2 ≤ c4TwoLeavesGraph.leafSet.ncard := by
    rw [hleaf_eq, Set.ncard_pair (by decide : (4 : Fin 6) ≠ 5)]
  have hsc : IsStarConvex c4TwoLeavesGraph c4TwoLeavesWeight := by
    refine ⟨⟨4, hleaf_eq ▸ Set.mem_insert 4 _⟩, 0, fun v hv ↦ ?_⟩
    rw [hleaf_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl
    · refine ⟨Walk.cons (by decide : c4TwoLeavesGraph.Adj 0 4) Walk.nil, ?_, Or.inr ?_⟩
      · rw [Walk.isPath_def]
        decide
      · simp [isWeightedNonincreasing_iff, c4TwoLeavesWeight]
    · refine ⟨Walk.cons (by decide : c4TwoLeavesGraph.Adj 0 1)
          (Walk.cons (by decide : c4TwoLeavesGraph.Adj 1 2)
            (Walk.cons (by decide : c4TwoLeavesGraph.Adj 2 5) Walk.nil)), ?_, Or.inl ?_⟩
      · rw [Walk.isPath_def]
        decide
      · simp only [isWeightedNondecreasing_iff, Walk.support_cons, Walk.support_nil,
          List.map_cons, List.map_nil, c4TwoLeavesWeight]
        norm_num
  exact ⟨hnot_tree, hncard, hsc, exists_tree_subgraph_of_isStarConvex hncard hsc⟩

end ConcreteWitness

end Papers.arxiv_2604_20900
