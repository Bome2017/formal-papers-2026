module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Schmidt, Juha Harviainen,
   Corentin Moumard, Aleksandr Politov, Francisco Sena, Alexandru I. Tomescu, "Computing
   Ultrabubbles in Linear Time by Reduction to Weak Superbubbles in the Double Covering Graph",
   arXiv:2605.13074, https://arxiv.org/abs/2605.13074. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_13074.LinearSuperbubbles.DAGSpec
public import CslibFrontier.Algorithms.Lean.DFS.SCC
import Mathlib.Tactic.Linarith

/-!
# Strongly Connected Component Reduction for Weak Superbubbles

Pure mathematical specification and correctness proofs for Engine 2 of the linear-time weak
superbubble algorithm (`lem:linear-superbubbles`, `main.tex:704-707`):

1. **Cross-SCC / intra-SCC dichotomy (`weakSuperbubble_scc_dichotomy`)**: Every weak superbubble
   `(s, t)` of a finite directed graph `G` is either *cross-SCC* (`¬StronglyConnected G.adj s t`,
   in which case every vertex in its component `V(B)` is trivial: singleton SCC with no self-loop)
   or *intra-SCC* (`StronglyConnected G.adj s t`, in which case `V(B)` lies entirely inside the
   SCC of `s`, which has size `≥ 2`).
2. **Cross-SCC DAG (`IsCrossSCCGraph`)**: Collapsing all non-trivial vertices of `G` into a fresh
   source `G.n` and sink `G.n + 1` yields a DAG `D₀` on `G.n + 2` vertices whose weak superbubbles
   inside `{0, …, G.n - 1}` coincide 1:1 with the cross-SCC weak superbubbles of `G`.
3. **Compact Sung DAG for non-isolated SCCs (`IsSungDAG`)**: For any SCC `C` of size `k ≥ 2`
   possessing a boundary vertex `r ∈ C` (with an incoming or outgoing external arc outside `C`),
   running DFS on `G[C]` from `r` yields a reverse-finishing position map `posC` with `posC r = 0`.
   Rewiring back-arcs (`posC b ≤ posC a`) and external arcs into three auxiliary vertices
   `r₂ = k`, `ext_s = k + 1`, `ext_t = k + 2` yields a DAG `D` on `k + 3` vertices whose filtered
   weak superbubbles coincide 1:1 with the intra-`C` weak superbubbles of `G`.

## Main definitions

* `Papers.«arxiv-2605.13074».isTrivialVertex`: singleton SCC with no self-loop.
* `Papers.«arxiv-2605.13074».IsCrossSCCGraph`: specification of the `(G.n + 2)`-vertex cross-SCC
  DAG `D₀`.
* `Papers.«arxiv-2605.13074».hasExtIn`, `Papers.«arxiv-2605.13074».hasExtOut`: boundary-arc
  predicates for an SCC `C`.
* `Papers.«arxiv-2605.13074».IsInducedSubgraph`: adjacency equivalence between `adjC` and `G[C]`.
* `Papers.«arxiv-2605.13074».IsSungDAG`: specification of the `(k + 3)`-vertex Sung DAG for a
  non-isolated SCC `C` rooted at a boundary vertex `rLoc`.

## Main results

* `Papers.«arxiv-2605.13074».weakSuperbubble_scc_dichotomy`: exact cross-SCC vs. intra-SCC split.
* `Papers.«arxiv-2605.13074».isDigraphAcyclic_of_isCrossSCCGraph`,
  `Papers.«arxiv-2605.13074».isWeakSuperbubble_crossSCC_iff`: acyclicity and exact 1:1
  correspondence for `IsCrossSCCGraph`.
* `Papers.«arxiv-2605.13074».exists_dfs_dipath_of_pos_le`: DFS ancestor-path lemma for back-arcs
  in reverse-finishing order.
* `Papers.«arxiv-2605.13074».isDigraphAcyclic_of_isSungDAG`,
  `Papers.«arxiv-2605.13074».isWeakSuperbubble_sungDAG_iff`: acyclicity and exact 1:1
  correspondence for `IsSungDAG`.
-/

public section

namespace Papers.arxiv_2605_13074

open Cslib.Algorithms.Lean.DFS
open Cslib.Algorithms.WordRAM.DFS
open scoped List

/-! ### Self-loops, trivial vertices, and the SCC dichotomy -/

/-- A vertex `v` is *trivial* if its strongly connected component is `{v}` and it has no
self-loop. Equivalently, `v` lies on no directed cycle (of length `≥ 1` arc). -/
@[expose] def isTrivialVertex (G : Graph) (v : Fin G.n) : Prop :=
  (∀ w : Fin G.n, StronglyConnected G.adj v w → w = v) ∧ ¬Edge G.adj v v

theorem isTrivialVertex_iff_not_transGen (G : Graph) (v : Fin G.n) :
    isTrivialVertex G v ↔ ¬Relation.TransGen (Edge G.adj) v v := by
  have h_to_rt : ∀ {x y : Fin G.n},
      Relation.TransGen (Edge G.adj) x y → Relation.ReflTransGen (Edge G.adj) x y := fun h => by
    induction h with
    | single e => exact .single e
    | tail _ e ih => exact ih.tail e
  constructor
  · rintro ⟨hscc, hloop⟩ htr
    cases htr with
    | single h => exact hloop h
    | tail hvb hbv =>
      have hbw : StronglyConnected G.adj v _ := ⟨h_to_rt hvb, .single hbv⟩
      have heq := hscc _ hbw
      subst heq
      exact hloop hbv
  · intro hnot
    refine ⟨fun w hw => ?_, fun hloop => hnot (.single hloop)⟩
    by_contra hne
    have htr_vw : Relation.TransGen (Edge G.adj) v w :=
      (Relation.reflTransGen_iff_eq_or_transGen.mp hw.1).resolve_left hne
    have htr_wv : Relation.TransGen (Edge G.adj) w v :=
      (Relation.reflTransGen_iff_eq_or_transGen.mp hw.2).resolve_left (fun h => hne h.symm)
    exact hnot (htr_vw.trans htr_wv)

theorem isTrivialVertex_iff_comp_length_one {G : Graph} {comps : List (List (Fin G.n))}
    (hcond : IsSCCCondensation G.adj comps) (v : Fin G.n) :
    isTrivialVertex G v ↔
      (comps[indexComponents comps v]'(hcond.indexComponents_lt v)).length = 1 ∧
        ¬Edge G.adj v v := by
  have hc_mem : v ∈ comps[indexComponents comps v]'(hcond.indexComponents_lt v) :=
    hcond.mem_getElem_indexComponents v
  have hc_nd : (comps[indexComponents comps v]'(hcond.indexComponents_lt v)).Nodup := by
    have hflat := hcond.nodup_flatten
    have hmem_c : comps[indexComponents comps v]'(hcond.indexComponents_lt v) ∈ comps :=
      List.getElem_mem _
    exact (List.nodup_flatten.mp hflat).1 _ hmem_c
  refine and_congr ?_ Iff.rfl
  constructor
  · intro hall
    have hsub : ∀ w ∈ comps[indexComponents comps v]'(hcond.indexComponents_lt v), w = v := by
      intro w hw
      have hsc : StronglyConnected G.adj v w :=
        (hcond.same_comp_iff v w).mp ⟨_, List.getElem_mem _, hc_mem, hw⟩
      exact hall w hsc
    cases hce : comps[indexComponents comps v]'(hcond.indexComponents_lt v) with
    | nil => rw [hce] at hc_mem; simp at hc_mem
    | cons x xs =>
      have hx : x = v := hsub x (by rw [hce]; exact List.mem_cons_self)
      subst x
      cases xs with
      | nil => rfl
      | cons y ys =>
        have hy : y = v := hsub y (by rw [hce]; exact List.mem_cons_of_mem _ List.mem_cons_self)
        rw [hce, hy, List.nodup_cons] at hc_nd
        exact absurd List.mem_cons_self hc_nd.1
  · intro hlen w hsc
    obtain ⟨c, hc, hv, hw⟩ := (hcond.same_comp_iff v w).mpr hsc
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
    have hi_eq : i = indexComponents comps v :=
      (indexComponents_eq_of_mem hcond.nodup_flatten hi hv).symm
    subst hi_eq
    cases hce : comps[indexComponents comps v]'(hcond.indexComponents_lt v) with
    | nil => simp [hce] at hlen
    | cons x xs =>
      rw [hce] at hlen hv hw
      cases xs with
      | nil =>
        simp only [List.mem_singleton] at hv hw
        exact hw.trans hv.symm
      | cons _ _ => simp at hlen

/-- No vertex with a self-loop can belong to any weak superbubble component. -/
theorem not_mem_weakSuperbubbleComponent_of_selfLoop {V : Type*} {D : Digraph V} {s t x : V}
    (hab : IsWeakSuperbubbleSimplifiedAB D s t) (hx : x ∈ (weakSuperbubbleComponent D s t).verts)
    (hloop : D.Adj x x) : False := by
  have hnotB : ¬(weakSuperbubbleComponent D s t).Adj x x := fun hB =>
    hab.2.2.2 x [x, x] ⟨isDiwalk_pair hB, by simp⟩
  obtain ⟨hxt, hxs⟩ := hab.2.2.1 x x hloop hnotB
  exact hab.1 ((hxs hx).symm.trans (hxt hx))

/-- Helper: extracting a directed walk from a subpath slice `[i, j]` of a directed walk. -/
private theorem reflTransGen_of_isDiwalk_getElem {G : Graph} {u v : Fin G.n} {p : List (Fin G.n)}
    (hp : IsDiwalk (toDigraph G) u v p) {i j : ℕ} (hij : i ≤ j) (hj : j < p.length) :
    Relation.ReflTransGen (Edge G.adj) (p[i]'(by omega)) (p[j]'hj) := by
  induction j with
  | zero =>
    have hi0 : i = 0 := by omega
    subst hi0; exact .refl
  | succ j ih =>
    by_cases hij' : i ≤ j
    · exact (ih hij' (by omega)).tail (List.isChain_iff_getElem.mp hp.2.2 j hj)
    · have heq : i = j + 1 := by omega
      subst heq; exact .refl

/-- Helper: if a directed walk `p` of length `≥ 2` starts and ends in `B.verts` (where `B` is an
AB weak superbubble component) and is not wholly contained in `B.Adj`, then `t` reaches `s` along
`p` (and `t` precedes `s` on `p`). -/
theorem exists_t_before_s_of_nonB_arc {V : Type*} {D : Digraph V} {s t a b : V}
    (hab : IsWeakSuperbubbleSimplifiedAB D s t) {p : List V} (hp : IsDiwalk D a b p)
    (ha : a ∈ (weakSuperbubbleComponent D s t).verts)
    (hb : b ∈ (weakSuperbubbleComponent D s t).verts)
    (hex : ∃ i, ∃ hi : i + 1 < p.length,
      ¬(weakSuperbubbleComponent D s t).Adj (p[i]'(by omega)) (p[i + 1]'hi)) :
    ∃ i₁ i₂, ∃ hle : i₁ ≤ i₂, ∃ hi₂ : i₂ + 1 < p.length,
      p[i₁]'(by omega) = t ∧ p[i₂ + 1]'hi₂ = s := by
  classical
  let B := weakSuperbubbleComponent D s t
  have hp0 : p[0]'(by obtain ⟨i, hi, _⟩ := hex; omega) = a := by
    cases p with
    | nil => simp [isDiwalk_iff] at hp
    | cons x _ => exact Option.some.inj hp.1
  have hplast : p[p.length - 1]'(by obtain ⟨i, hi, _⟩ := hex; omega) = b := by
    have hne : p ≠ [] := by intro h; simp [h, isDiwalk_iff] at hp
    have hl := hp.2.1
    rw [List.getLast?_eq_some_getLast hne, List.getLast_eq_getElem] at hl
    exact Option.some.inj hl
  let S : Finset ℕ := (Finset.range (p.length - 1)).filter fun i =>
    ∃ hi : i + 1 < p.length, ¬B.Adj (p[i]'(by omega)) (p[i + 1]'hi)
  have hS_ne : S.Nonempty := by
    obtain ⟨i, hi, hnot⟩ := hex
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hi, hnot⟩⟩
  let i₁ := S.min' hS_ne
  let i₂ := S.max' hS_ne
  have hi₁_mem : i₁ ∈ S := Finset.min'_mem S hS_ne
  have hi₂_mem : i₂ ∈ S := Finset.max'_mem S hS_ne
  have hi₁_le_i₂ : i₁ ≤ i₂ := Finset.min'_le S i₂ hi₂_mem
  obtain ⟨_, hi₁_lt, hnot₁⟩ := Finset.mem_filter.mp hi₁_mem
  obtain ⟨_, hi₂_lt, hnot₂⟩ := Finset.mem_filter.mp hi₂_mem
  have hmem_i₁ : p[i₁]'(by omega) ∈ B.verts := by
    suffices ∀ k (hk : k ≤ i₁), p[k]'(by omega) ∈ B.verts from this i₁ le_rfl
    intro k
    induction k with
    | zero => intro _; rw [hp0]; exact ha
    | succ k ih =>
      intro hk
      have hk_not : k ∉ S := fun hmem => absurd (Finset.min'_le S k hmem) (by omega)
      have hB_k : B.Adj (p[k]'(by omega)) (p[k + 1]'(by omega)) := by
        by_contra hnot
        exact hk_not (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, hnot⟩)
      exact B.right_mem hB_k
  have hmem_i₂ : p[i₂ + 1]'hi₂_lt ∈ B.verts := by
    suffices ∀ d (hd : i₂ + 1 + d ≤ p.length - 1),
        p[p.length - 1 - d]'(by omega) ∈ B.verts by
      have h := this (p.length - 1 - (i₂ + 1)) (by omega)
      have hidx : p.length - 1 - (p.length - 1 - (i₂ + 1)) = i₂ + 1 := by omega
      simpa [hidx] using h
    intro d
    induction d with
    | zero => intro _; simpa [hplast] using hb
    | succ d ih =>
      intro hd
      set idx := p.length - 1 - (d + 1)
      have hidx_not : idx ∉ S := fun hmem => absurd (Finset.le_max' S idx hmem) (by omega)
      have hB_idx : B.Adj (p[idx]'(by omega)) (p[idx + 1]'(by omega)) := by
        by_contra hnot
        exact hidx_not (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, hnot⟩)
      exact B.left_mem hB_idx
  have hadj₁ : D.Adj (p[i₁]'(by omega)) (p[i₁ + 1]'hi₁_lt) :=
    List.isChain_iff_getElem.mp hp.2.2 i₁ hi₁_lt
  have hadj₂ : D.Adj (p[i₂]'(by omega)) (p[i₂ + 1]'hi₂_lt) :=
    List.isChain_iff_getElem.mp hp.2.2 i₂ hi₂_lt
  exact ⟨i₁, i₂, hi₁_le_i₂, hi₂_lt, (hab.2.2.1 _ _ hadj₁ hnot₁).1 hmem_i₁,
    (hab.2.2.1 _ _ hadj₂ hnot₂).2 hmem_i₂⟩

/-- If any vertex `x` of an AB weak superbubble `(s, t)` lies on a directed cycle in `G`, then
`t` reaches `s` (hence `s` and `t` are strongly connected). -/
theorem weakSuperbubble_cycle_implies_reach_back {G : Graph} {s t x : Fin G.n}
    (hab : IsWeakSuperbubbleSimplifiedAB (toDigraph G) s t)
    (hx : x ∈ (weakSuperbubbleComponent (toDigraph G) s t).verts)
    (hcyc : Relation.TransGen (Edge G.adj) x x) :
    Relation.ReflTransGen (Edge G.adj) t s := by
  obtain ⟨p, hp, hlen⟩ := exists_isDiwalk_len_ge_two_of_transGen hcyc
  have hex : ∃ i, ∃ hi : i + 1 < p.length,
      ¬(weakSuperbubbleComponent (toDigraph G) s t).Adj (p[i]'(by omega)) (p[i + 1]'hi) := by
    by_contra hall
    push Not at hall
    have hchainB : p.IsChain (weakSuperbubbleComponent (toDigraph G) s t).Adj :=
      List.isChain_iff_getElem.mpr fun i hi => hall i hi
    exact hab.2.2.2 x p ⟨⟨hp.1, hp.2.1, hchainB⟩, hlen⟩
  obtain ⟨i₁, i₂, hle, hi₂, ht, hs⟩ := exists_t_before_s_of_nonB_arc hab hp hx hx hex
  simpa [ht, hs] using reflTransGen_of_isDiwalk_getElem hp (by omega : i₁ ≤ i₂ + 1) hi₂

/-- **Cross-SCC / Intra-SCC Dichotomy:** For any AB weak superbubble `(s, t)` of `G`:
- If `¬StronglyConnected G.adj s t`, then every vertex in `V(B)` is a trivial vertex.
- If `StronglyConnected G.adj s t`, then every vertex in `V(B)` is strongly connected to `s`. -/
theorem weakSuperbubble_scc_dichotomy {G : Graph} {s t : Fin G.n}
    (hab : IsWeakSuperbubbleSimplifiedAB (toDigraph G) s t) :
    (¬StronglyConnected G.adj s t →
      ∀ x ∈ (weakSuperbubbleComponent (toDigraph G) s t).verts, isTrivialVertex G x) ∧
    (StronglyConnected G.adj s t →
      ∀ x ∈ (weakSuperbubbleComponent (toDigraph G) s t).verts, StronglyConnected G.adj s x) := by
  have hst : Relation.ReflTransGen (Edge G.adj) s t :=
    exists_isDipath_iff_reflTransGen.mp hab.2.1
  constructor
  · intro hnscc x hx
    rw [isTrivialVertex_iff_not_transGen]
    intro hcyc
    exact hnscc ⟨hst, weakSuperbubble_cycle_implies_reach_back hab hx hcyc⟩
  · intro hscc x hx
    rcases hx with rfl | rfl | ⟨p, hp, hxp⟩
    · exact .refl _
    · exact hscc
    · obtain ⟨p1, p2, hp1, hp2, _⟩ := split_isDiwalk_at_mem hp.2 hxp
      exact ⟨reflTransGen_of_isDiwalk hp1, (reflTransGen_of_isDiwalk hp2).trans hscc.2⟩

/-! ### Cross-SCC DAG `D₀` -/

/-- Specification of the `(G.n + 2)`-vertex cross-SCC DAG `D₀` whose vertices `0, …, G.n - 1`
represent vertices of `G`, `G.n` is a fresh source collapsing incoming arcs from non-trivial
vertices, and `G.n + 1` is a fresh sink collapsing outgoing arcs to non-trivial vertices. -/
structure IsCrossSCCGraph (G D₀ : Graph) : Prop where
  /-- `D₀` has `G.n + 2` vertices. -/
  n_eq : D₀.n = G.n + 2
  /-- Arc relation of `D₀`. -/
  adj_iff : ∀ u v : Fin D₀.n,
    Edge D₀.adj u v ↔
      ∃ a b : Fin G.n, Edge G.adj a b ∧
        ((isTrivialVertex G a ∧ isTrivialVertex G b ∧ u.val = a.val ∧ v.val = b.val) ∨
         (isTrivialVertex G a ∧ ¬isTrivialVertex G b ∧ u.val = a.val ∧ v.val = G.n + 1) ∨
         (¬isTrivialVertex G a ∧ isTrivialVertex G b ∧ u.val = G.n ∧ v.val = b.val))

/-- Every cross-SCC graph `D₀` is acyclic. -/
theorem isDigraphAcyclic_of_isCrossSCCGraph {G D₀ : Graph} (hD : IsCrossSCCGraph G D₀) :
    IsDigraphAcyclic (toDigraph D₀) := by
  let comps := sccs G.adj (List.finRange G.n)
  have hcond : IsSCCCondensation G.adj comps :=
    isSCCCondensation_sccs (fun v => List.mem_finRange v)
  let phi : Fin D₀.n → ℕ := fun u =>
    if h : u.val < G.n then indexComponents comps ⟨u.val, h⟩ + 1
    else if u.val = G.n then 0 else comps.length + 1
  have hstep : ∀ u v : Fin D₀.n, Edge D₀.adj u v → phi u < phi v := by
    intro u v huv
    obtain ⟨a, b, hab, hcases⟩ := (hD.adj_iff u v).mp huv
    rcases hcases with ⟨ha, hb, hu, hv⟩ | ⟨ha, _, hu, hv⟩ | ⟨_, hb, hu, hv⟩
    · have hua : (⟨u.val, by omega⟩ : Fin G.n) = a := Fin.ext hu
      have hvb : (⟨v.val, by omega⟩ : Fin G.n) = b := Fin.ext hv
      have hnscc : ¬StronglyConnected G.adj a b := fun hsc => by
        have hba : b = a := ha.1 b hsc
        subst hba
        exact ha.2 hab
      have hlt : indexComponents comps a < indexComponents comps b :=
        hcond.indexComponents_lt_of_edge hab hnscc
      simp only [phi, show u.val < G.n by omega, show v.val < G.n by omega, ↓reduceDIte, hua, hvb]
      omega
    · have hua : (⟨u.val, by omega⟩ : Fin G.n) = a := Fin.ext hu
      have hlt := hcond.indexComponents_lt a
      simp only [phi, show u.val < G.n by omega, show ¬(v.val < G.n) by omega,
        show v.val ≠ G.n by omega, ↓reduceDIte, ↓reduceIte, hua]
      omega
    · have hvb : (⟨v.val, by omega⟩ : Fin G.n) = b := Fin.ext hv
      simp only [phi, hu, Nat.lt_irrefl, show v.val < G.n by omega,
        ↓reduceDIte, ↓reduceIte, hvb]
      omega
  rw [isDigraphAcyclic_toDigraph_iff]
  refine ⟨fun v hv => ?_⟩
  have hlt : ∀ {x y : Fin D₀.n}, Relation.TransGen (Edge D₀.adj) x y → phi x < phi y := by
    intro x y h
    induction h with
    | single hxy => exact hstep _ _ hxy
    | tail _ hbc ih => exact lt_trans ih (hstep _ _ hbc)
  exact Nat.lt_irrefl (phi v) (hlt hv)

/-- Embed a vertex of `G` into the first `G.n` vertices of a cross-SCC graph `D₀`. -/
@[expose] def embedCross {G D₀ : Graph} (hD : IsCrossSCCGraph G D₀) (x : Fin G.n) : Fin D₀.n :=
  ⟨x.val, by have := hD.n_eq; omega⟩

theorem embedCross_val {G D₀ : Graph} (hD : IsCrossSCCGraph G D₀) (x : Fin G.n) :
    (embedCross hD x).val = x.val := rfl

private theorem embedCross_inj {G D₀ : Graph} (hD : IsCrossSCCGraph G D₀) :
    Function.Injective (embedCross hD) := fun _ _ h =>
  Fin.ext (congrArg (Fin.val (n := D₀.n)) h)

/-- Helper: lift a `G`-dipath of trivial vertices into `D₀`. -/
private theorem lift_dipath_crossSCC {G D₀ : Graph} (hD : IsCrossSCCGraph G D₀)
    {u v : Fin G.n} {p : List (Fin G.n)} (hp : (toDigraph G).IsDipath u v p)
    (htriv : ∀ x ∈ p, isTrivialVertex G x) :
    (toDigraph D₀).IsDipath (embedCross hD u) (embedCross hD v)
      (p.map (embedCross hD)) := by
  refine ⟨hp.1.map (embedCross_inj hD), ?_, ?_, ?_⟩
  · rw [List.head?_map, hp.2.1]; rfl
  · rw [List.getLast?_map, hp.2.2.1]; rfl
  · rw [List.isChain_iff_getElem]
    intro i hi
    simp only [List.length_map] at hi
    simp only [List.getElem_map]
    have hadj : Edge G.adj (p[i]'(by omega)) (p[i + 1]'hi) :=
      List.isChain_iff_getElem.mp hp.2.2.2 i hi
    exact (hD.adj_iff _ _).mpr ⟨p[i]'(by omega), p[i + 1]'hi, hadj,
      Or.inl ⟨htriv _ (List.getElem_mem _), htriv _ (List.getElem_mem _), rfl, rfl⟩⟩

/-- Helper: any `D₀`-dipath between two distinct vertices `< G.n` stays strictly in trivial
vertices `< G.n` and projects to a `G`-dipath. -/
private theorem project_dipath_crossSCC {G D₀ : Graph} (hD : IsCrossSCCGraph G D₀)
    {u v : Fin G.n} (hne : u ≠ v) {p : List (Fin D₀.n)}
    (hp : (toDigraph D₀).IsDipath (embedCross hD u) (embedCross hD v) p) :
    (∀ x ∈ p, ∃ hx : x.val < G.n, isTrivialVertex G ⟨x.val, hx⟩) ∧
    ∃ q : List (Fin G.n), (toDigraph G).IsDipath u v q ∧
      p = q.map (embedCross hD) := by
  have hn := hD.n_eq
  have hlen2 : 2 ≤ p.length := by
    cases p with
    | nil => simp [Digraph.IsDipath] at hp
    | cons a r =>
      cases r with
      | nil =>
        have h1 : a = embedCross hD u := Option.some.inj hp.2.1
        have h2 : a = embedCross hD v := Option.some.inj (by simpa using hp.2.2.1)
        exact absurd (embedCross_inj hD (h1.symm.trans h2)) hne
      | cons _ _ => simp
  have hno_in_src : ∀ x y : Fin D₀.n, Edge D₀.adj x y → y.val ≠ G.n := by
    intro x y hxy
    obtain ⟨a, b, _, hcases⟩ := (hD.adj_iff x y).mp hxy
    rcases hcases with ⟨_, _, _, hv⟩ | ⟨_, _, _, hv⟩ | ⟨_, _, _, hv⟩ <;> omega
  have hno_out_snk : ∀ x y : Fin D₀.n, Edge D₀.adj x y → x.val ≠ G.n + 1 := by
    intro x y hxy
    obtain ⟨a, b, _, hcases⟩ := (hD.adj_iff x y).mp hxy
    rcases hcases with ⟨_, _, hu, _⟩ | ⟨_, _, hu, _⟩ | ⟨_, _, hu, _⟩ <;> omega
  have hidx_triv : ∀ i (hi : i < p.length),
      ∃ hx : (p[i]'hi).val < G.n, isTrivialVertex G ⟨(p[i]'hi).val, hx⟩ := by
    intro i hi
    by_cases h0 : i = 0
    · subst h0
      have hstep : Edge D₀.adj (p[0]'hi) (p[1]'(by omega)) :=
        List.isChain_iff_getElem.mp hp.2.2.2 0 (by omega)
      have hp0 : (p[0]'hi).val = u.val := by
        cases p with
        | nil => simp at hi
        | cons a _ => exact congrArg (Fin.val (n := D₀.n)) (Option.some.inj hp.2.1)
      obtain ⟨a, b, _, hcases⟩ := (hD.adj_iff _ _).mp hstep
      rcases hcases with ⟨ha, _, hu, _⟩ | ⟨ha, _, hu, _⟩ | ⟨_, _, hu, _⟩
      · exact ⟨by omega, by convert ha using 1; exact Fin.ext hu⟩
      · exact ⟨by omega, by convert ha using 1; exact Fin.ext hu⟩
      · omega
    · have hstep : Edge D₀.adj (p[i - 1]'(by omega)) (p[i]'hi) := by
        have h := List.isChain_iff_getElem.mp hp.2.2.2 (i - 1) (by omega)
        have hidx : i - 1 + 1 = i := by omega
        have h' : (toDigraph D₀).Adj (p[i - 1]'(by omega)) (p[i]'hi) := by
          simpa only [hidx] using h
        exact h'
      obtain ⟨a, b, _, hcases⟩ := (hD.adj_iff _ _).mp hstep
      rcases hcases with ⟨_, hb, _, hv⟩ | ⟨_, _, _, hv⟩ | ⟨_, hb, _, hv⟩
      · exact ⟨by omega, by convert hb using 1; exact Fin.ext hv⟩
      · by_cases hlast : i + 1 < p.length
        · have hnext := List.isChain_iff_getElem.mp hp.2.2.2 i hlast
          exact absurd hv (hno_out_snk _ _ hnext)
        · have hlast_eq : i = p.length - 1 := by omega
          have hne_p : p ≠ [] := by intro h; simp [h] at hi
          have hgl := hp.2.2.1
          rw [List.getLast?_eq_some_getLast hne_p, List.getLast_eq_getElem] at hgl
          have hpv : (p[i]'hi).val = v.val := by
            simpa [hlast_eq, embedCross] using congrArg (Fin.val (n := D₀.n)) (Option.some.inj hgl)
          omega
      · exact ⟨by omega, by convert hb using 1; exact Fin.ext hv⟩
  have hmem_triv : ∀ x ∈ p, ∃ hx : x.val < G.n, isTrivialVertex G ⟨x.val, hx⟩ := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    exact hidx_triv i hi
  let q : List (Fin G.n) := (List.finRange p.length).map fun i =>
    ⟨(p[i.val]'i.isLt).val, (hidx_triv i.val i.isLt).1⟩
  have hq_len : q.length = p.length := by simp [q]
  have hp_eq : p = q.map (embedCross hD) := by
    apply List.ext_getElem (by simp [hq_len])
    intro i hi1 hi2
    simp only [q, List.getElem_map, List.getElem_finRange, embedCross]
    exact Fin.ext rfl
  refine ⟨hmem_triv, q, ?_, hp_eq⟩
  have hnd_q : q.Nodup := by
    rw [hp_eq] at hp
    exact List.Nodup.of_map _ hp.1
  have hhead_q : q.head? = some u := by
    have h := hp.2.1
    rw [hp_eq, List.head?_map] at h
    cases hq : q.head? with
    | none => simp [hq] at h
    | some x =>
      simp only [hq, Option.map_some, Option.some.injEq] at h
      exact congrArg some (embedCross_inj hD h)
  have hlast_q : q.getLast? = some v := by
    have h := hp.2.2.1
    rw [hp_eq, List.getLast?_map] at h
    cases hq : q.getLast? with
    | none => simp [hq] at h
    | some x =>
      simp only [hq, Option.map_some, Option.some.injEq] at h
      exact congrArg some (embedCross_inj hD h)
  have hchain_q : q.IsChain (toDigraph G).Adj := by
    rw [List.isChain_iff_getElem]
    intro i hi
    have hi_p : i + 1 < p.length := by omega
    have hstep := List.isChain_iff_getElem.mp hp.2.2.2 i hi_p
    obtain ⟨a, b, hab, hcases⟩ := (hD.adj_iff _ _).mp hstep
    have hqi : (q[i]'(by omega)).val = (p[i]'(by omega)).val := by simp [q]
    have hqi1 : (q[i + 1]'hi).val = (p[i + 1]'hi_p).val := by simp [q]
    rcases hcases with ⟨_, _, hu, hv⟩ | ⟨_, _, _, hv⟩ | ⟨_, _, hu, _⟩
    · have ha : q[i]'(by omega) = a := Fin.ext (hqi.trans hu)
      have hb : q[i + 1]'hi = b := Fin.ext (hqi1.trans hv)
      rw [ha, hb]; exact hab
    · have := (hidx_triv (i + 1) hi_p).1; omega
    · have := (hidx_triv i (by omega)).1; omega
  exact ⟨hnd_q, hhead_q, hlast_q, hchain_q⟩

/-- Exact AB weak superbubble equivalence for `IsCrossSCCGraph`. -/
theorem isWeakSuperbubbleAB_crossSCC_iff {G D₀ : Graph} (hD : IsCrossSCCGraph G D₀)
    (s t : Fin G.n) :
    IsWeakSuperbubbleSimplifiedAB (toDigraph D₀) (embedCross hD s) (embedCross hD t) ↔
    IsWeakSuperbubbleSimplifiedAB (toDigraph G) s t ∧ ¬StronglyConnected G.adj s t := by
  have hn := hD.n_eq
  let s' : Fin D₀.n := embedCross hD s
  let t' : Fin D₀.n := embedCross hD t
  let B₀ := weakSuperbubbleComponent (toDigraph D₀) s' t'
  let B := weakSuperbubbleComponent (toDigraph G) s t
  constructor
  · intro hab₀
    have hne : s ≠ t := fun h => hab₀.1 (congrArg (embedCross hD) h)
    obtain ⟨p₀, hp₀⟩ := hab₀.2.1
    obtain ⟨hp₀_triv, q₀, hq₀, _⟩ := project_dipath_crossSCC hD hne hp₀
    have hs'_mem : s' ∈ p₀ := by
      cases p₀ with
      | nil => simp [Digraph.IsDipath] at hp₀
      | cons a _ => rw [Option.some.inj hp₀.2.1]; exact List.mem_cons_self
    have hs_triv : isTrivialVertex G s := by
      obtain ⟨hx, ht⟩ := hp₀_triv s' hs'_mem
      exact (Fin.ext rfl : (⟨s'.val, hx⟩ : Fin G.n) = s) ▸ ht
    have hnscc : ¬StronglyConnected G.adj s t := fun hsc => hne (hs_triv.1 t hsc).symm
    have hB₀_lt : ∀ x ∈ B₀.verts, ∃ hx : x.val < G.n, isTrivialVertex G ⟨x.val, hx⟩ := by
      intro x hx
      rcases hx with h | h | ⟨p, hp, hxp⟩
      · rw [h]; exact ⟨s.isLt, hs_triv⟩
      · rw [h]
        obtain ⟨hxl, ht⟩ := hp₀_triv t' (last_mem_of_isDiwalk hp₀.2)
        exact ⟨hxl, ht⟩
      · exact (project_dipath_crossSCC hD hne hp).1 x hxp
    have htriv_of_mem : ∀ x : Fin G.n, embedCross hD x ∈ B₀.verts → isTrivialVertex G x := by
      intro x hx
      obtain ⟨hxl, ht⟩ := hB₀_lt _ hx
      exact (Fin.ext rfl : (⟨(embedCross hD x).val, hxl⟩ : Fin G.n) = x) ▸ ht
    -- Every simple `s`–`t` dipath in `G` lifts to `D₀` and stays inside `B₀`.
    have hGpath_in_B₀ : ∀ q, (toDigraph G).IsDipath s t q →
        (∀ x ∈ q, isTrivialVertex G x) ∧
        ∀ e ∈ q.zip q.tail, B₀.Adj (embedCross hD e.1) (embedCross hD e.2) := by
      intro q hq
      have hall : ∀ k (hk : k < q.length),
          embedCross hD (q[k]'hk) ∈ B₀.verts ∧
          ∀ hk1 : k + 1 < q.length,
            B₀.Adj (embedCross hD (q[k]'hk)) (embedCross hD (q[k + 1]'hk1)) := by
        intro k
        induction k with
        | zero =>
          intro hk
          have hq0 : q[0]'hk = s := by
            cases q with
            | nil => simp at hk
            | cons a _ => exact Option.some.inj hq.2.1
          have hm0 : embedCross hD (q[0]'hk) ∈ B₀.verts := by
            rw [hq0]; exact Or.inl rfl
          refine ⟨hm0, fun hk1 => ?_⟩
          have hadj : Edge G.adj (q[0]'hk) (q[1]'hk1) :=
            List.isChain_iff_getElem.mp hq.2.2.2 0 hk1
          have ht0 : isTrivialVertex G (q[0]'hk) := by rw [hq0]; exact hs_triv
          by_cases ht1 : isTrivialVertex G (q[1]'hk1)
          · have hadj0 : Edge D₀.adj (embedCross hD (q[0]'hk)) (embedCross hD (q[1]'hk1)) :=
              (hD.adj_iff _ _).mpr ⟨_, _, hadj, Or.inl ⟨ht0, ht1, rfl, rfl⟩⟩
            by_contra hnot
            exact hne (hq0.symm.trans (embedCross_inj hD ((hab₀.2.2.1 _ _ hadj0 hnot).1 hm0)))
          · have hadj0 : Edge D₀.adj (embedCross hD (q[0]'hk)) ⟨G.n + 1, by omega⟩ :=
              (hD.adj_iff _ _).mpr ⟨_, _, hadj, Or.inr (Or.inl ⟨ht0, ht1, rfl, rfl⟩)⟩
            have hnot : ¬B₀.Adj (embedCross hD (q[0]'hk)) ⟨G.n + 1, by omega⟩ := fun hB => by
              have ⟨hlt, _⟩ := hB₀_lt _ (B₀.right_mem hB); dsimp only at hlt; omega
            exact absurd
              (hq0.symm.trans (embedCross_inj hD ((hab₀.2.2.1 _ _ hadj0 hnot).1 hm0))) hne
        | succ k ih =>
          intro hk
          have hprev := (ih (by omega)).2 hk
          have hmk : embedCross hD (q[k + 1]'hk) ∈ B₀.verts := B₀.right_mem hprev
          refine ⟨hmk, fun hk1 => ?_⟩
          have hadj : Edge G.adj (q[k + 1]'hk) (q[k + 2]'hk1) :=
            List.isChain_iff_getElem.mp hq.2.2.2 (k + 1) hk1
          have htk : isTrivialVertex G (q[k + 1]'hk) := htriv_of_mem _ hmk
          have hne_t : q[k + 1]'hk ≠ t := by
            intro heq
            have hne_q : q ≠ [] := by intro h; simp [h] at hk
            have hgl := hq.2.2.1
            rw [List.getLast?_eq_some_getLast hne_q, List.getLast_eq_getElem] at hgl
            have hinj := List.nodup_iff_injective_getElem.mp hq.1
            have heqi := congrArg Fin.val (hinj (a₁ := ⟨k + 1, hk⟩) (a₂ := ⟨q.length - 1, by omega⟩)
              (heq.trans (Option.some.inj hgl).symm))
            dsimp only at heqi
            omega
          by_cases ht1 : isTrivialVertex G (q[k + 2]'hk1)
          · have hadj0 : Edge D₀.adj (embedCross hD (q[k + 1]'hk)) (embedCross hD (q[k + 2]'hk1)) :=
              (hD.adj_iff _ _).mpr ⟨_, _, hadj, Or.inl ⟨htk, ht1, rfl, rfl⟩⟩
            by_contra hnot
            exact hne_t (embedCross_inj hD ((hab₀.2.2.1 _ _ hadj0 hnot).1 hmk))
          · have hadj0 : Edge D₀.adj (embedCross hD (q[k + 1]'hk)) ⟨G.n + 1, by omega⟩ :=
              (hD.adj_iff _ _).mpr ⟨_, _, hadj, Or.inr (Or.inl ⟨htk, ht1, rfl, rfl⟩)⟩
            have hnot : ¬B₀.Adj (embedCross hD (q[k + 1]'hk)) ⟨G.n + 1, by omega⟩ := fun hB => by
              have ⟨hlt, _⟩ := hB₀_lt _ (B₀.right_mem hB); dsimp only at hlt; omega
            exact absurd (embedCross_inj hD ((hab₀.2.2.1 _ _ hadj0 hnot).1 hmk)) hne_t
      refine ⟨fun x hx => ?_, fun e he => ?_⟩
      · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
        exact htriv_of_mem _ (hall k hk).1
      · obtain ⟨i, hi, h1, h2⟩ := mem_zip_tail_iff_exists_getElem.mp he
        rw [← h1, ← h2]
        exact (hall i (by omega)).2 hi
    have hverts_iff : ∀ x : Fin G.n, x ∈ B.verts ↔ embedCross hD x ∈ B₀.verts := by
      intro x
      constructor
      · rintro (rfl | rfl | ⟨q, hq, hxq⟩)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr ⟨q.map (embedCross hD),
            lift_dipath_crossSCC hD hq (hGpath_in_B₀ q hq).1,
            List.mem_map.mpr ⟨x, hxq, rfl⟩⟩)
      · rintro (h | h | ⟨p, hp, hxp⟩)
        · exact Or.inl (embedCross_inj hD h)
        · exact Or.inr (Or.inl (embedCross_inj hD h))
        · obtain ⟨_, q, hq, rfl⟩ := project_dipath_crossSCC hD hne hp
          obtain ⟨y, hyq, hyx⟩ := List.mem_map.mp hxp
          have heq : y = x := embedCross_inj hD hyx
          exact Or.inr (Or.inr ⟨q, hq, heq ▸ hyq⟩)
    have hadj_iff : ∀ x y : Fin G.n,
        B.Adj x y ↔ B₀.Adj (embedCross hD x) (embedCross hD y) := by
      intro x y
      constructor
      · rintro ⟨_, q, hq, hmem⟩
        exact (hGpath_in_B₀ q hq).2 (x, y) hmem
      · rintro ⟨_, p, hp, hmem⟩
        obtain ⟨_, q, hq, rfl⟩ := project_dipath_crossSCC hD hne hp
        obtain ⟨i, hi, h1, h2⟩ := mem_zip_tail_iff_exists_getElem.mp hmem
        simp only [List.length_map, List.getElem_map] at hi h1 h2
        have hx : q[i]'(by omega) = x := embedCross_inj hD h1
        have hy : q[i + 1]'hi = y := embedCross_inj hD h2
        have hmem_q : (x, y) ∈ q.zip q.tail :=
          mem_zip_tail_iff_exists_getElem.mpr ⟨i, hi, hx, hy⟩
        exact ⟨(Digraph.isChain_iff_forall_mem_zip_tail.mp hq.2.2.2) (x, y) hmem_q, q, hq, hmem_q⟩
    refine ⟨⟨hne, ⟨q₀, hq₀⟩, ?_, ?_⟩, hnscc⟩
    · intro x y hxy hnotB
      have hnotB₀ : ¬B₀.Adj (embedCross hD x) (embedCross hD y) :=
        fun h => hnotB ((hadj_iff x y).mpr h)
      constructor
      · intro hxB
        have hx₀ := (hverts_iff x).mp hxB
        have htx : isTrivialVertex G x := htriv_of_mem x hx₀
        by_cases hty : isTrivialVertex G y
        · have hxy₀ : Edge D₀.adj (embedCross hD x) (embedCross hD y) :=
            (hD.adj_iff _ _).mpr ⟨x, y, hxy, Or.inl ⟨htx, hty, rfl, rfl⟩⟩
          exact embedCross_inj hD ((hab₀.2.2.1 _ _ hxy₀ hnotB₀).1 hx₀)
        · have hxy₀ : Edge D₀.adj (embedCross hD x) ⟨G.n + 1, by omega⟩ :=
            (hD.adj_iff _ _).mpr ⟨x, y, hxy, Or.inr (Or.inl ⟨htx, hty, rfl, rfl⟩)⟩
          have hnotS : ¬B₀.Adj (embedCross hD x) ⟨G.n + 1, by omega⟩ := fun hB => by
            have ⟨hlt, _⟩ := hB₀_lt _ (B₀.right_mem hB); dsimp only at hlt; omega
          exact embedCross_inj hD ((hab₀.2.2.1 _ _ hxy₀ hnotS).1 hx₀)
      · intro hyB
        have hy₀ := (hverts_iff y).mp hyB
        have hty : isTrivialVertex G y := htriv_of_mem y hy₀
        by_cases htx : isTrivialVertex G x
        · have hxy₀ : Edge D₀.adj (embedCross hD x) (embedCross hD y) :=
            (hD.adj_iff _ _).mpr ⟨x, y, hxy, Or.inl ⟨htx, hty, rfl, rfl⟩⟩
          exact embedCross_inj hD ((hab₀.2.2.1 _ _ hxy₀ hnotB₀).2 hy₀)
        · have hxy₀ : Edge D₀.adj ⟨G.n, by omega⟩ (embedCross hD y) :=
            (hD.adj_iff _ _).mpr ⟨x, y, hxy, Or.inr (Or.inr ⟨htx, hty, rfl, rfl⟩)⟩
          have hnotS : ¬B₀.Adj ⟨G.n, by omega⟩ (embedCross hD y) := fun hB => by
            have ⟨hlt, _⟩ := hB₀_lt _ (B₀.left_mem hB); dsimp only at hlt; omega
          exact embedCross_inj hD ((hab₀.2.2.1 _ _ hxy₀ hnotS).2 hy₀)
    · intro v c ⟨hc_w, hc_len⟩
      have hchain0 : (c.map (embedCross hD)).IsChain B₀.Adj := by
        rw [List.isChain_iff_getElem]
        intro i hi
        simp only [List.length_map] at hi
        simp only [List.getElem_map]
        exact (hadj_iff _ _).mp (List.isChain_iff_getElem.mp hc_w.2.2 i hi)
      exact hab₀.2.2.2 (embedCross hD v) (c.map (embedCross hD))
        ⟨⟨by rw [List.head?_map, hc_w.1]; rfl, by rw [List.getLast?_map, hc_w.2.1]; rfl,
          hchain0⟩, by simp only [List.length_map]; exact hc_len⟩
  · rintro ⟨hab, hnscc⟩
    have htriv_B : ∀ x ∈ B.verts, isTrivialVertex G x :=
      (weakSuperbubble_scc_dichotomy hab).1 hnscc
    have hne' : s' ≠ t' := fun h => hab.1 (embedCross_inj hD h)
    obtain ⟨q₀, hq₀⟩ := hab.2.1
    have hq₀_triv : ∀ x ∈ q₀, isTrivialVertex G x := fun x hx =>
      htriv_B x (Or.inr (Or.inr ⟨q₀, hq₀, hx⟩))
    have hverts_iff : ∀ u : Fin D₀.n,
        u ∈ B₀.verts ↔ ∃ hu : u.val < G.n, ⟨u.val, hu⟩ ∈ B.verts := by
      intro u
      constructor
      · rintro (rfl | rfl | ⟨p, hp, hup⟩)
        · exact ⟨s.isLt, Or.inl rfl⟩
        · exact ⟨t.isLt, Or.inr (Or.inl rfl)⟩
        · obtain ⟨_, q, hq, rfl⟩ := project_dipath_crossSCC hD hab.1 hp
          obtain ⟨y, hyq, rfl⟩ := List.mem_map.mp hup
          exact ⟨y.isLt, Or.inr (Or.inr ⟨q, hq, hyq⟩)⟩
      · rintro ⟨hu, hmem⟩
        rcases hmem with hs | ht | ⟨q, hq, hxq⟩
        · exact Or.inl (Fin.ext (congrArg (Fin.val (n := G.n)) hs))
        · exact Or.inr (Or.inl (Fin.ext (congrArg (Fin.val (n := G.n)) ht)))
        · exact Or.inr (Or.inr ⟨q.map (embedCross hD), lift_dipath_crossSCC hD hq
            (fun y hy => htriv_B y (Or.inr (Or.inr ⟨q, hq, hy⟩))),
            List.mem_map.mpr ⟨⟨u.val, hu⟩, hxq, Fin.ext rfl⟩⟩)
    have hadj_iff : ∀ a b : Fin G.n,
        B₀.Adj (embedCross hD a) (embedCross hD b) ↔ B.Adj a b := by
      intro a b
      constructor
      · rintro ⟨_, p, hp, hmem⟩
        obtain ⟨_, q, hq, rfl⟩ := project_dipath_crossSCC hD hab.1 hp
        obtain ⟨i, hi, h1, h2⟩ := mem_zip_tail_iff_exists_getElem.mp hmem
        simp only [List.length_map, List.getElem_map] at hi h1 h2
        have ha : q[i]'(by omega) = a := embedCross_inj hD h1
        have hb : q[i + 1]'hi = b := embedCross_inj hD h2
        have hm := mem_zip_tail_iff_exists_getElem.mpr ⟨i, hi, ha, hb⟩
        exact ⟨(Digraph.isChain_iff_forall_mem_zip_tail.mp hq.2.2.2) (a, b) hm, q, hq, hm⟩
      · rintro ⟨_, q, hq, hmem⟩
        have hq_triv : ∀ y ∈ q, isTrivialVertex G y := fun y hy =>
          htriv_B y (Or.inr (Or.inr ⟨q, hq, hy⟩))
        have hp := lift_dipath_crossSCC hD hq hq_triv
        obtain ⟨i, hi, h1, h2⟩ := mem_zip_tail_iff_exists_getElem.mp hmem
        have hm' : (embedCross hD a, embedCross hD b) ∈
            (q.map (embedCross hD)).zip (q.map (embedCross hD)).tail := by
          refine mem_zip_tail_iff_exists_getElem.mpr ⟨i, by simp [hi], ?_, ?_⟩
          · simp only [List.getElem_map, h1]
          · simp only [List.getElem_map, h2]
        exact ⟨(Digraph.isChain_iff_forall_mem_zip_tail.mp hp.2.2.2) _ hm', _, hp, hm'⟩
    refine ⟨hne', ⟨_, lift_dipath_crossSCC hD hq₀ hq₀_triv⟩, ?_, ?_⟩
    · intro u v huv hnot₀
      obtain ⟨a, b, hab_e, hcases⟩ := (hD.adj_iff u v).mp huv
      rcases hcases with ⟨_, _, hu, hv⟩ | ⟨_, hnb, hu, hv⟩ | ⟨hna, _, hu, hv⟩
      · have hu_eq : u = embedCross hD a := Fin.ext hu
        have hv_eq : v = embedCross hD b := Fin.ext hv
        have hnotB : ¬B.Adj a b := fun h => hnot₀ (hu_eq.symm ▸ hv_eq.symm ▸ (hadj_iff a b).mpr h)
        have hsep := hab.2.2.1 a b hab_e hnotB
        refine ⟨fun huB => ?_, fun hvB => ?_⟩
        · obtain ⟨_, haB⟩ := (hverts_iff _).mp (hu_eq ▸ huB)
          exact hu_eq.trans (congrArg (embedCross hD) (hsep.1 haB))
        · obtain ⟨_, hbB⟩ := (hverts_iff _).mp (hv_eq ▸ hvB)
          exact hv_eq.trans (congrArg (embedCross hD) (hsep.2 hbB))
      · have hnotB : ¬B.Adj a b := fun hB => hnb (htriv_B b (B.right_mem hB))
        have hsep := hab.2.2.1 a b hab_e hnotB
        refine ⟨fun huB => ?_, fun hvB => ?_⟩
        · obtain ⟨hult, haB⟩ := (hverts_iff u).mp huB
          have ha_eq : (⟨u.val, hult⟩ : Fin G.n) = a := Fin.ext hu
          exact Fin.ext (hu.trans (congrArg Fin.val (hsep.1 (ha_eq ▸ haB))))
        · obtain ⟨hvlt, _⟩ := (hverts_iff v).mp hvB; omega
      · have hnotB : ¬B.Adj a b := fun hB => hna (htriv_B a (B.left_mem hB))
        have hsep := hab.2.2.1 a b hab_e hnotB
        refine ⟨fun huB => ?_, fun hvB => ?_⟩
        · obtain ⟨hult, _⟩ := (hverts_iff u).mp huB; omega
        · obtain ⟨hvlt, hbB⟩ := (hverts_iff v).mp hvB
          have hb_eq : (⟨v.val, hvlt⟩ : Fin G.n) = b := Fin.ext hv
          exact Fin.ext (hv.trans (congrArg Fin.val (hsep.2 (hb_eq ▸ hbB))))
    · intro v c ⟨hc_w, hc_len⟩
      exact isDigraphAcyclic_of_isCrossSCCGraph hD v c
        ⟨⟨hc_w.1, hc_w.2.1, hc_w.2.2.imp fun _ _ h => B₀.adj_sub h⟩, hc_len⟩

/-- **Exact cross-SCC weak superbubble correspondence:** for `s, t < G.n`, `(s, t)` is a weak
superbubble in `D₀` if and only if `(s, t)` is a cross-SCC weak superbubble in `G`. -/
theorem isWeakSuperbubble_crossSCC_iff {G D₀ : Graph} (hD : IsCrossSCCGraph G D₀)
    (s t : Fin G.n) :
    IsWeakSuperbubbleSimplified (toDigraph D₀) (embedCross hD s) (embedCross hD t) ↔
    IsWeakSuperbubbleSimplified (toDigraph G) s t ∧ ¬StronglyConnected G.adj s t := by
  let s' : Fin D₀.n := embedCross hD s
  let t' : Fin D₀.n := embedCross hD t
  have hB_verts : ∀ (hab : IsWeakSuperbubbleSimplifiedAB (toDigraph G) s t)
      (_ : ¬StronglyConnected G.adj s t) (w : Fin D₀.n),
      w ∈ (weakSuperbubbleComponent (toDigraph D₀) s' t').verts ↔
      ∃ hw : w.val < G.n, ⟨w.val, hw⟩ ∈ (weakSuperbubbleComponent (toDigraph G) s t).verts := by
    intro hab hnscc w
    have htriv := (weakSuperbubble_scc_dichotomy hab).1 hnscc
    constructor
    · rintro (rfl | rfl | ⟨p, hp, hwp⟩)
      · exact ⟨s.isLt, Or.inl rfl⟩
      · exact ⟨t.isLt, Or.inr (Or.inl rfl)⟩
      · obtain ⟨_, q, hq, rfl⟩ := project_dipath_crossSCC hD hab.1 hp
        obtain ⟨y, hyq, rfl⟩ := List.mem_map.mp hwp
        exact ⟨y.isLt, Or.inr (Or.inr ⟨q, hq, hyq⟩)⟩
    · rintro ⟨hw, hmem⟩
      rcases hmem with hs | ht | ⟨q, hq, hxq⟩
      · exact Or.inl (Fin.ext (congrArg (Fin.val (n := G.n)) hs))
      · exact Or.inr (Or.inl (Fin.ext (congrArg (Fin.val (n := G.n)) ht)))
      · exact Or.inr (Or.inr ⟨q.map (embedCross hD), lift_dipath_crossSCC hD hq
          (fun y hy => htriv y (Or.inr (Or.inr ⟨q, hq, hy⟩))),
          List.mem_map.mpr ⟨⟨w.val, hw⟩, hxq, Fin.ext rfl⟩⟩)
  constructor
  · rintro ⟨hab₀, hmin₀⟩
    obtain ⟨hab, hnscc⟩ := (isWeakSuperbubbleAB_crossSCC_iff hD s t).mp hab₀
    have htriv := (weakSuperbubble_scc_dichotomy hab).1 hnscc
    refine ⟨⟨hab, fun w hw hws hwt ⟨h1, h2⟩ => ?_⟩, hnscc⟩
    have hw₀ : embedCross hD w ∈ (weakSuperbubbleComponent (toDigraph D₀) s' t').verts :=
      (hB_verts hab hnscc (embedCross hD w)).mpr ⟨w.isLt, hw⟩
    have hns1 : ¬StronglyConnected G.adj s w := fun hsc => hws ((htriv s (Or.inl rfl)).1 w hsc)
    have hns2 : ¬StronglyConnected G.adj w t := fun hsc => hwt ((htriv w hw).1 t hsc).symm
    exact hmin₀ (embedCross hD w) hw₀ (fun h => hws (embedCross_inj hD h))
      (fun h => hwt (embedCross_inj hD h))
      ⟨(isWeakSuperbubbleAB_crossSCC_iff hD s w).mpr ⟨h1, hns1⟩,
       (isWeakSuperbubbleAB_crossSCC_iff hD w t).mpr ⟨h2, hns2⟩⟩
  · rintro ⟨⟨hab, hmin⟩, hnscc⟩
    have hab₀ := (isWeakSuperbubbleAB_crossSCC_iff hD s t).mpr ⟨hab, hnscc⟩
    refine ⟨hab₀, fun w hw₀ hws hwt ⟨h1₀, h2₀⟩ => ?_⟩
    obtain ⟨hwlt, hwB⟩ := (hB_verts hab hnscc w).mp hw₀
    let w' : Fin G.n := ⟨w.val, hwlt⟩
    have hw_eq : w = embedCross hD w' := Fin.ext rfl
    rw [hw_eq] at h1₀ h2₀ hws hwt
    exact hmin w' hwB (fun h => hws (congrArg (embedCross hD) h))
      (fun h => hwt (congrArg (embedCross hD) h))
      ⟨((isWeakSuperbubbleAB_crossSCC_iff hD s w').mp h1₀).1,
       ((isWeakSuperbubbleAB_crossSCC_iff hD w' t).mp h2₀).1⟩

/-! ### DFS back-arc ancestor-path lemma -/

private structure GrayInv {V : Type*} (adj : V → List V) (r : V) (s : State V)
    (anc : List V) : Prop where
  nodup_fin : s.finished.Nodup
  fin_sub : ∀ x ∈ s.finished, x ∈ s.visited
  closed : ∀ x ∈ s.finished, ∀ y ∈ adj x, y ∈ s.visited
  nodup_anc : anc.Nodup
  anc_iff : ∀ x, x ∈ anc ↔ x ∈ s.visited ∧ x ∉ s.finished
  anc_chain : anc = [] ∨ (anc.getLast? = some r ∧ anc.reverse.IsChain (Edge adj))
  back_arc : ∀ x ∈ s.finished, ∀ y ∈ adj x,
    [x, y] <+ s.finished ∨
    ∃ p : List V, p.Nodup ∧ p.head? = some r ∧ p.getLast? = some x ∧
      p.IsChain (Edge adj) ∧ y ∈ p

private def GrayExt {V : Type*} (s s' : State V) : Prop :=
  ∃ nw : List V, s'.finished = nw ++ s.finished ∧ (∀ x ∈ nw, x ∉ s.visited) ∧
    ∀ x, x ∈ s'.visited ↔ x ∈ s.visited ∨ x ∈ nw

private theorem grayExt_refl {V : Type*} (s : State V) : GrayExt s s :=
  ⟨[], rfl, by simp, by simp⟩

private theorem grayExt_trans {V : Type*} {s₁ s₂ s₃ : State V}
    (h₁ : GrayExt s₁ s₂) (h₂ : GrayExt s₂ s₃) : GrayExt s₁ s₃ := by
  obtain ⟨n₁, hf₁, hd₁, hv₁⟩ := h₁
  obtain ⟨n₂, hf₂, hd₂, hv₂⟩ := h₂
  refine ⟨n₂ ++ n₁, by rw [hf₂, hf₁, List.append_assoc], ?_, ?_⟩
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact fun h => hd₂ x hx ((hv₁ x).mpr (.inl h))
    · exact hd₁ x hx
  · intro x; rw [hv₂, hv₁, List.mem_append]; tauto

private theorem grayExt_visited_sub {V : Type*} {s s' : State V} (h : GrayExt s s') :
    s.visited ⊆ s'.visited := by
  obtain ⟨_, _, _, hv⟩ := h
  exact fun x hx => (hv x).mpr (.inl hx)

private theorem visit_grayInv {V : Type*} [DecidableEq V] [Fintype V] (adj : V → List V) (r : V) :
    ∀ (k : ℕ) (u : V) (s : State V) (anc : List V),
      GrayInv adj r s anc →
      Fintype.card V - s.visited.card ≤ k →
      (match anc with | [] => u = r | p :: _ => Edge adj p u) →
      GrayInv adj r (visit adj k u s) anc ∧ GrayExt s (visit adj k u s) ∧
        u ∈ (visit adj k u s).visited
  | 0, u, s, anc, hI, hk, _ => by
    have huniv : s.visited = Finset.univ :=
      Finset.eq_univ_of_card _ (le_antisymm (Finset.card_le_univ _) (by omega))
    exact ⟨hI, grayExt_refl s, huniv ▸ Finset.mem_univ u⟩
  | k + 1, u, s, anc, hI, hk, hlink => by
    by_cases hu : u ∈ s.visited
    · rw [visit_of_mem hu]; exact ⟨hI, grayExt_refl s, hu⟩
    have hfold : ∀ (l : List V), (∀ v ∈ l, Edge adj u v) → ∀ (t : State V),
        GrayInv adj r t (u :: anc) → Fintype.card V - t.visited.card ≤ k →
        GrayInv adj r (l.foldl (fun t v => visit adj k v t) t) (u :: anc) ∧
          GrayExt t (l.foldl (fun t v => visit adj k v t) t) ∧
          ∀ v ∈ l, v ∈ (l.foldl (fun t v => visit adj k v t) t).visited := by
      intro l
      induction l with
      | nil => intro _ t hIt _; exact ⟨hIt, grayExt_refl t, by simp⟩
      | cons v l ih =>
        intro hl t hIt hkt
        have hv : Edge adj u v := hl v List.mem_cons_self
        obtain ⟨hI₁, hE₁, hv₁⟩ := visit_grayInv adj r k v t (u :: anc) hIt hkt hv
        have hk₁ : Fintype.card V - (visit adj k v t).visited.card ≤ k := by
          have := Finset.card_le_card (grayExt_visited_sub hE₁); omega
        obtain ⟨hI₂, hE₂, hv₂⟩ := ih (fun w hw => hl w (List.mem_cons_of_mem _ hw)) _ hI₁ hk₁
        rw [List.foldl_cons]
        exact ⟨hI₂, grayExt_trans hE₁ hE₂,
          List.forall_mem_cons.mpr ⟨grayExt_visited_sub hE₂ hv₁, hv₂⟩⟩
    rw [visit_of_notMem hu]
    let s₀ : State V := ⟨insert u s.visited, s.finished⟩
    have hu_not_anc : u ∉ anc := fun h => hu ((hI.anc_iff u).mp h).1
    have hchain' : (u :: anc).getLast? = some r ∧ (u :: anc).reverse.IsChain (Edge adj) := by
      cases hanc : anc with
      | nil =>
        rw [hanc] at hlink; subst hlink
        simp
      | cons p ps =>
        rw [hanc] at hlink
        rcases hI.anc_chain with hnil | ⟨hlast, hch⟩
        · rw [hanc] at hnil; simp at hnil
        · rw [hanc] at hlast hch
          have hne_p : p :: ps ≠ [] := List.cons_ne_nil _ _
          have hlast' : (u :: p :: ps).getLast? = some r := by
            rw [List.getLast?_cons_cons]; exact hlast
          have hrev_last : (p :: ps).reverse.getLast? = some p := by
            simp [List.reverse_cons]
          have hch' : ((p :: ps).reverse ++ [u]).IsChain (Edge adj) := by
            rw [List.isChain_append]
            refine ⟨hch, List.isChain_singleton _, fun x hx y hy => ?_⟩
            rw [hrev_last] at hx; rw [List.head?_cons] at hy
            have := Option.some.inj hx; have := Option.some.inj hy; subst_vars; exact hlink
          exact ⟨hlast', by simpa [List.reverse_cons] using hch'⟩
    have hI₀ : GrayInv adj r s₀ (u :: anc) :=
      { nodup_fin := hI.nodup_fin
        fin_sub := fun x hx => Finset.mem_insert_of_mem (hI.fin_sub x hx)
        closed := fun x hx y hy => Finset.mem_insert_of_mem (hI.closed x hx y hy)
        nodup_anc := List.nodup_cons.mpr ⟨hu_not_anc, hI.nodup_anc⟩
        anc_iff := fun x => by
          simp only [List.mem_cons, s₀, Finset.mem_insert, hI.anc_iff]
          constructor
          · rintro (rfl | ⟨h1, h2⟩)
            · exact ⟨.inl rfl, fun h => hu (hI.fin_sub x h)⟩
            · exact ⟨.inr h1, h2⟩
          · rintro ⟨rfl | h1, h2⟩
            · exact .inl rfl
            · exact .inr ⟨h1, h2⟩
        anc_chain := Or.inr hchain'
        back_arc := hI.back_arc }
    have hk₀ : Fintype.card V - s₀.visited.card ≤ k := by
      have := Finset.card_insert_of_notMem hu; dsimp only [s₀]; omega
    obtain ⟨hIt, hEt, hvt⟩ := hfold (adj u) (fun v hv => hv) s₀ hI₀ hk₀
    set t := (adj u).foldl (fun t v => visit adj k v t) s₀
    obtain ⟨nw, hnw, hdis, hvis⟩ := hEt
    have hut : u ∉ t.finished := by
      rw [hnw, List.mem_append, not_or]
      exact ⟨fun h => hdis u h (Finset.mem_insert_self _ _), fun h => hu (hI.fin_sub u h)⟩
    have hut_vis : u ∈ t.visited := (hvis u).mpr (.inl (Finset.mem_insert_self _ _))
    refine ⟨?_, ?_, hut_vis⟩
    · refine ⟨List.nodup_cons.mpr ⟨hut, hIt.nodup_fin⟩,
        List.forall_mem_cons.mpr ⟨hut_vis, hIt.fin_sub⟩,
        List.forall_mem_cons.mpr ⟨hvt, hIt.closed⟩, hI.nodup_anc, ?_, hI.anc_chain, ?_⟩
      · intro x
        have hgt := hIt.anc_iff x
        simp only [List.mem_cons, not_or] at hgt ⊢
        constructor
        · intro hx
          have hne : x ≠ u := fun h => hu_not_anc (h ▸ hx)
          exact ⟨(hgt.mp (.inr hx)).1, hne, (hgt.mp (.inr hx)).2⟩
        · rintro ⟨hv, hne, hf⟩
          exact (hgt.mpr ⟨hv, hf⟩).resolve_left hne
      · intro x hx y hy
        rcases List.mem_cons.mp hx with rfl | hxt
        · by_cases hyf : y ∈ t.finished
          · exact .inl ((List.singleton_sublist.mpr hyf).cons_cons x)
          · have hy_anc : y ∈ x :: anc := (hIt.anc_iff y).mpr ⟨hvt y hy, hyf⟩
            refine .inr ⟨(x :: anc).reverse, List.nodup_reverse.mpr hI₀.nodup_anc, ?_, ?_,
              hchain'.2, List.mem_reverse.mpr hy_anc⟩
            · rw [List.head?_reverse]; exact hchain'.1
            · simp [List.reverse_cons]
        · exact (hIt.back_arc x hxt y hy).imp (·.cons u) id
    · refine ⟨u :: nw, by simp [hnw, s₀], ?_, ?_⟩
      · exact List.forall_mem_cons.mpr ⟨hu, fun x hx h => hdis x hx (Finset.mem_insert_of_mem h)⟩
      · intro x; simp only [hvis, s₀, Finset.mem_insert, List.mem_cons]; tauto

/-- **DFS back-arc ancestor-path lemma:** If every vertex is reachable from `r` and
`ord = (dfs adj k [r]).finished`, then for any arc `a → b` with `ord.idxOf b ≤ ord.idxOf a`
(a DFS back-arc in reverse-finishing order), there exists a simple directed path from `r` to `a`
passing through `b`. -/
theorem exists_dfs_dipath_of_pos_le {V : Type*} [DecidableEq V] [Fintype V]
    {adj : V → List V} {k : ℕ} (hk : Fintype.card V ≤ k) (r : V)
    (hreach : ∀ v : V, Relation.ReflTransGen (Edge adj) r v)
    {a b : V} (hab : Edge adj a b)
    (hle : (dfs adj k [r]).finished.idxOf b ≤ (dfs adj k [r]).finished.idxOf a) :
    ∃ p : List V, p.Nodup ∧ p.head? = some r ∧ p.getLast? = some a ∧
      p.IsChain (Edge adj) ∧ b ∈ p := by
  have hI0 : GrayInv adj r ⟨∅, []⟩ [] :=
    ⟨List.nodup_nil, by simp, by simp, List.nodup_nil, by simp, Or.inl rfl, by simp⟩
  have hspec := (visit_grayInv adj r k r ⟨∅, []⟩ [] hI0 (by simp [hk]) rfl).1
  have hord_eq : (dfs adj k [r]).finished = (visit adj k r ⟨∅, []⟩).finished := rfl
  have ha_mem : a ∈ (visit adj k r ⟨∅, []⟩).finished := by
    rw [← hord_eq, mem_dfs_finished_iff hk]
    exact ⟨r, List.mem_singleton_self r, hreach a⟩
  rcases hspec.back_arc a ha_mem b hab with hsub | hp
  · exfalso
    rw [← hord_eq] at hsub
    have hnd : (dfs adj k [r]).finished.Nodup := nodup_dfs_finished hk [r]
    have hlt : (dfs adj k [r]).finished.idxOf a < (dfs adj k [r]).finished.idxOf b := by
      have hidx : ∀ (l : List V), l.Nodup → [a, b] <+ l → l.idxOf a < l.idxOf b := by
        intro l
        induction l with
        | nil => intro _ hs; simp at hs
        | cons x xs ih =>
          intro hndl hs
          obtain ⟨hx_not, hxs_nd⟩ := List.nodup_cons.mp hndl
          rcases List.sublist_cons_iff.mp hs with h | ⟨l', hl', hl'_sub⟩
          · have hxa : x ≠ a := fun heq => hx_not (heq ▸ h.subset (by simp))
            have hxb : x ≠ b := fun heq => hx_not (heq ▸ h.subset (by simp))
            rw [List.idxOf_cons_ne _ hxa, List.idxOf_cons_ne _ hxb]
            exact Nat.succ_lt_succ (ih hxs_nd h)
          · injection hl' with hxa hrest
            subst hxa; subst hrest
            have hxb : a ≠ b := fun heq => hx_not (heq ▸ List.singleton_sublist.mp hl'_sub)
            rw [List.idxOf_cons_self, List.idxOf_cons_ne _ hxb]
            exact Nat.zero_lt_succ _
      exact hidx _ hnd hsub
    omega
  · exact hp

/-- The root `r` of a single-root DFS `(dfs adj k [r]).finished` (with `1 ≤ k`) sits at index `0`.
-/
theorem idxOf_root_dfs_singleton {V : Type*} [DecidableEq V] {adj : V → List V}
    {k : ℕ} (hk : 1 ≤ k) (r : V) :
    (dfs adj k [r]).finished.idxOf r = 0 := by
  cases k with
  | zero => omega
  | succ k' =>
    simp [dfs, visit]


end Papers.arxiv_2605_13074
