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

public import Papers.arxiv_2605_13074.LinearSuperbubbles.SCCSpec
import Mathlib.Tactic.Linarith

/-!
# Compact Sung DAG Specification, Acyclicity, and Dipath Lifting

For any strongly connected component `C` of size `k ≥ 2` and any root `r ∈ C`, running DFS on
`G[C]` from `r` yields a reverse-finishing position map `posC` with `posC r = 0`. Rewiring
back-arcs (`posC b ≤ posC a`) and external arcs into three auxiliary vertices `r₂ = k`,
`ext_s = k + 1`, `ext_t = k + 2` yields a DAG `D` on `k + 3` vertices (`IsSungDAG`). This module
defines `IsSungDAG`, proves its strict acyclicity (`isDigraphAcyclic_of_isSungDAG`), and proves
the dipath lifting/projection and back-arc characterization lemmas used by `SungCorrectness.lean`.

## Main definitions

* `Papers.«arxiv-2605.13074».hasExtIn`, `Papers.«arxiv-2605.13074».hasExtOut`: boundary-arc
  predicates for an SCC `C`.
* `Papers.«arxiv-2605.13074».IsInducedSubgraph`: adjacency equivalence between `adjC` and `G[C]`.
* `Papers.«arxiv-2605.13074».IsSungDAG`: specification of the `(k + 3)`-vertex Sung DAG.
* `Papers.«arxiv-2605.13074».sungExit`, `Papers.«arxiv-2605.13074».sungDecode`,
  `Papers.«arxiv-2605.13074».sungPhi`: exit mapping, decoding, and DAG potential function.

## Main results

* `Papers.«arxiv-2605.13074».induced_reach_of_scc`: internal reachability inside an SCC.
* `Papers.«arxiv-2605.13074».isDigraphAcyclic_of_isSungDAG`: every Sung DAG is acyclic.
* `Papers.«arxiv-2605.13074».boundary_not_interior_of_ext`: boundary vertices avoid AB interiors.
* `Papers.«arxiv-2605.13074».sung_internal_backArc_eq_root`,
  `Papers.«arxiv-2605.13074».lift_dipath_sung`,
  `Papers.«arxiv-2605.13074».project_dipath_sung`: back-arc characterization and dipath bijection.
-/

public section

namespace Papers.arxiv_2605_13074

open Cslib.Algorithms.Lean.DFS
open Cslib.Algorithms.WordRAM.DFS
open scoped List

private theorem nodup_getElem_inj {α : Type*} {l : List α} (h : l.Nodup) {i j : ℕ}
    (hi : i < l.length) (hj : j < l.length) (heq : l[i]'hi = l[j]'hj) : i = j :=
  congrArg Fin.val ((List.nodup_iff_injective_getElem.mp h) (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) heq)

/-! ### Compact `(k + 3)`-vertex Sung DAG for an SCC `C` -/

/-- Vertex `v` has an incoming arc from outside `C`. -/
@[expose] def hasExtIn (G : Graph) (C : List (Fin G.n)) (v : Fin G.n) : Prop :=
  ∃ a : Fin G.n, a ∉ C ∧ Edge G.adj a v

theorem hasExtIn_iff (G : Graph) (C : List (Fin G.n)) (v : Fin G.n) :
    hasExtIn G C v ↔ ∃ a : Fin G.n, a ∉ C ∧ Edge G.adj a v := Iff.rfl

/-- Vertex `v` has an outgoing arc to outside `C`. -/
@[expose] def hasExtOut (G : Graph) (C : List (Fin G.n)) (v : Fin G.n) : Prop :=
  ∃ b : Fin G.n, b ∉ C ∧ Edge G.adj v b

theorem hasExtOut_iff (G : Graph) (C : List (Fin G.n)) (v : Fin G.n) :
    hasExtOut G C v ↔ ∃ b : Fin G.n, b ∉ C ∧ Edge G.adj v b := Iff.rfl

/-- `adjC` is an adjacency-list representation of the induced subgraph `G[C]`. -/
@[expose] def IsInducedSubgraph (G : Graph) (C : List (Fin G.n))
    (adjC : Fin C.length → List (Fin C.length)) : Prop :=
  ∀ a b : Fin C.length, Edge adjC a b ↔ Edge G.adj C[a] C[b]

/-- Specification of the compact `(C.length + 3)`-vertex Sung DAG `D` for an SCC `C`
rooted at `rLoc`:
- `0, …, k - 1` represent vertices `C[0], …, C[k - 1]`,
- `k` (`r₂`) is the exit-copy of `rLoc`,
- `k + 1` (`ext_s`) is the external source,
- `k + 2` (`ext_t`) is the external sink. -/
structure IsSungDAG (G : Graph) (C : List (Fin G.n)) (rLoc : Fin C.length)
    (adjC : Fin C.length → List (Fin C.length)) (D : Graph) : Prop where
  /-- `D` has `C.length + 3` vertices. -/
  n_eq : D.n = C.length + 3
  /-- Exact arc relation of `D` in terms of `posC x = (dfs adjC C.length [rLoc]).finished.idxOf x`.
  -/
  adj_iff :
    let posC := fun x : Fin C.length => (dfs adjC C.length [rLoc]).finished.idxOf x
    ∀ u v : Fin D.n,
      Edge D.adj u v ↔
        (∃ a b : Fin C.length, Edge adjC a b ∧ posC a < posC b ∧
          u.val = a.val ∧ v.val = b.val) ∨
        (∃ a : Fin C.length, Edge adjC a rLoc ∧
          u.val = a.val ∧ v.val = C.length) ∨
        (∃ a b : Fin C.length, Edge adjC a b ∧ posC b ≤ posC a ∧ b ≠ rLoc ∧
          ((u.val = a.val ∧ v.val = C.length + 2) ∨
           (u.val = C.length + 1 ∧ v.val = b.val))) ∨
        (∃ a : Fin C.length, hasExtIn G C C[a] ∧
          u.val = C.length + 1 ∧ (v.val = a.val ∨ (a = rLoc ∧ v.val = C.length))) ∨
        (∃ a : Fin C.length, hasExtOut G C C[a] ∧
          v.val = C.length + 2 ∧ (u.val = a.val ∨ (a = rLoc ∧ u.val = C.length)))

/-- Every vertex in an SCC `C` is reachable from `rLoc` inside the induced subgraph `adjC`. -/
theorem induced_reach_of_scc {G : Graph} {C : List (Fin G.n)} (hC_nd : C.Nodup)
    (hC_scc : ∀ u ∈ C, ∀ v, v ∈ C ↔ StronglyConnected G.adj u v)
    {adjC : Fin C.length → List (Fin C.length)} (hind : IsInducedSubgraph G C adjC)
    (a b : Fin C.length) :
    Relation.ReflTransGen (Edge adjC) a b := by
  have hsc : StronglyConnected G.adj C[a] C[b] :=
    (hC_scc C[a] (List.getElem_mem a.isLt) C[b]).mp (List.getElem_mem b.isLt)
  obtain ⟨p, hp⟩ := isDiwalk_of_reflTransGen hsc.1
  have hall_in : ∀ x ∈ p, x ∈ C := by
    intro x hx
    obtain ⟨p1, p2, hp1, hp2, _⟩ := split_isDiwalk_at_mem hp hx
    have hsc_ax : StronglyConnected G.adj C[a] x :=
      ⟨reflTransGen_of_isDiwalk hp1, (reflTransGen_of_isDiwalk hp2).trans hsc.2⟩
    exact (hC_scc C[a] (List.getElem_mem a.isLt) x).mpr hsc_ax
  have hgo : ∀ (q : List (Fin G.n)) (u : Fin C.length),
      IsDiwalk (toDigraph G) C[u] C[b] q → (∀ x ∈ q, x ∈ C) →
      Relation.ReflTransGen (Edge adjC) u b := by
    intro q
    induction q with
    | nil => intro _ hq _; simp [isDiwalk_iff] at hq
    | cons x r ih =>
      intro u hq hqC
      have hx : x = C[u] := Option.some.inj hq.1
      subst hx
      cases r with
      | nil =>
        have hub : C[u] = C[b] := Option.some.inj (by simpa using hq.2.1)
        have heq : u = b := List.nodup_iff_injective_getElem.mp hC_nd hub
        subst heq; exact .refl
      | cons y r' =>
        have hch := List.isChain_cons_cons.mp hq.2.2
        have hyC : y ∈ C := hqC y (List.mem_cons_of_mem _ List.mem_cons_self)
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hyC
        exact .head ((hind u ⟨j, hj⟩).mpr hch.1)
          (ih ⟨j, hj⟩ ⟨rfl, by simpa using hq.2.1, hch.2⟩
            fun z hz => hqC z (List.mem_cons_of_mem _ hz))
  exact hgo p a hp hall_in

/-- Bijection and root-position properties of the DFS reverse-finishing order on `G[C]` from
`rLoc`. -/
theorem posC_props {G : Graph} {C : List (Fin G.n)} (hC_nd : C.Nodup)
    (hC_scc : ∀ u ∈ C, ∀ v, v ∈ C ↔ StronglyConnected G.adj u v)
    (rLoc : Fin C.length) {adjC : Fin C.length → List (Fin C.length)}
    (hind : IsInducedSubgraph G C adjC) :
    let ordC := (dfs adjC C.length [rLoc]).finished
    ordC.Nodup ∧ ordC.length = C.length ∧ (∀ x : Fin C.length, x ∈ ordC) ∧
    (∀ x : Fin C.length, ordC.idxOf x < C.length) ∧
    (∀ x y : Fin C.length, ordC.idxOf x = ordC.idxOf y → x = y) ∧
    ordC.idxOf rLoc = 0 := by
  have hcard : Fintype.card (Fin C.length) ≤ C.length := by simp
  have hnd : (dfs adjC C.length [rLoc]).finished.Nodup := nodup_dfs_finished hcard [rLoc]
  have hmem : ∀ x : Fin C.length, x ∈ (dfs adjC C.length [rLoc]).finished := fun x => by
    rw [mem_dfs_finished_iff hcard]
    exact ⟨rLoc, List.mem_singleton_self _, induced_reach_of_scc hC_nd hC_scc hind rLoc x⟩
  have hlen : (dfs adjC C.length [rLoc]).finished.length = C.length := by
    have h1 := List.toFinset_card_of_nodup hnd
    have huniv : (dfs adjC C.length [rLoc]).finished.toFinset = Finset.univ := by
      ext x; simp [hmem x]
    rw [huniv, Finset.card_univ, Fintype.card_fin] at h1
    exact h1.symm
  have hlt : ∀ x : Fin C.length, (dfs adjC C.length [rLoc]).finished.idxOf x < C.length := fun x =>
    lt_of_lt_of_le (List.idxOf_lt_length_of_mem (hmem x)) (le_of_eq hlen)
  have hinj : ∀ x y : Fin C.length,
      (dfs adjC C.length [rLoc]).finished.idxOf x = (dfs adjC C.length [rLoc]).finished.idxOf y →
      x = y := fun x y heq => by
    have hx := List.getElem_idxOf (List.idxOf_lt_length_of_mem (hmem x))
    have hy := List.getElem_idxOf (List.idxOf_lt_length_of_mem (hmem y))
    rw [← hx, ← hy]; congr 1
  have hroot : (dfs adjC C.length [rLoc]).finished.idxOf rLoc = 0 :=
    idxOf_root_dfs_singleton (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) rLoc.isLt)) rLoc
  exact ⟨hnd, hlen, hmem, hlt, hinj, hroot⟩

/-- Potential function certifying acyclicity of any Sung DAG `D`. -/
@[expose] def sungPhi {G : Graph} {C : List (Fin G.n)} (rLoc : Fin C.length)
    (adjC : Fin C.length → List (Fin C.length)) {D : Graph} (u : Fin D.n) : ℕ :=
  if h : u.val < C.length then (dfs adjC C.length [rLoc]).finished.idxOf ⟨u.val, h⟩ + 1
  else if u.val = C.length then C.length + 1
  else if u.val = C.length + 1 then 0
  else C.length + 2

theorem sungPhi_eq {G : Graph} {C : List (Fin G.n)} (rLoc : Fin C.length)
    (adjC : Fin C.length → List (Fin C.length)) {D : Graph} (u : Fin D.n) :
    sungPhi rLoc adjC u =
      if h : u.val < C.length then (dfs adjC C.length [rLoc]).finished.idxOf ⟨u.val, h⟩ + 1
      else if u.val = C.length then C.length + 1
      else if u.val = C.length + 1 then 0
      else C.length + 2 := rfl

/-- Every arc of a Sung DAG strictly increases `sungPhi`. -/
theorem sungPhi_step {G : Graph} {C : List (Fin G.n)} (hC_nd : C.Nodup)
    (hC_scc : ∀ u ∈ C, ∀ v, v ∈ C ↔ StronglyConnected G.adj u v)
    (rLoc : Fin C.length) {adjC : Fin C.length → List (Fin C.length)}
    (hind : IsInducedSubgraph G C adjC) {D : Graph} (hD : IsSungDAG G C rLoc adjC D)
    {u v : Fin D.n} (huv : Edge D.adj u v) :
    sungPhi rLoc adjC u < sungPhi rLoc adjC v := by
  have hpos_lt := (posC_props hC_nd hC_scc rLoc hind).2.2.2.1
  have hn := hD.n_eq
  have hphi_lt : ∀ (x : Fin D.n) (a : Fin C.length), x.val = a.val →
      sungPhi rLoc adjC x = (dfs adjC C.length [rLoc]).finished.idxOf a + 1 := by
    intro x a hx
    have hlt : x.val < C.length := hx ▸ a.isLt
    have ha : (⟨x.val, hlt⟩ : Fin C.length) = a := Fin.ext hx
    simp only [sungPhi, hlt, ↓reduceDIte, ha]
  have hphi_r2 : ∀ x : Fin D.n, x.val = C.length → sungPhi rLoc adjC x = C.length + 1 := by
    intro x hx
    simp only [sungPhi, show ¬x.val < C.length by omega, ↓reduceDIte, eq_true hx, ↓reduceIte]
  have hphi_es : ∀ x : Fin D.n, x.val = C.length + 1 → sungPhi rLoc adjC x = 0 := by
    intro x hx
    simp only [sungPhi, show ¬x.val < C.length by omega, show ¬x.val = C.length by omega,
      ↓reduceDIte, eq_true hx, ↓reduceIte]
  have hphi_et : ∀ x : Fin D.n, x.val = C.length + 2 → sungPhi rLoc adjC x = C.length + 2 := by
    intro x hx
    simp only [sungPhi, show ¬x.val < C.length by omega, show ¬x.val = C.length by omega,
      show ¬x.val = C.length + 1 by omega, ↓reduceDIte, ↓reduceIte]
  rcases (hD.adj_iff u v).mp huv with
    ⟨a, b, _, hlt, hu, hv⟩ | ⟨a, _, hu, hv⟩ | ⟨a, b, _, _, _, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩ |
    ⟨a, _, hu, hv | ⟨_, hv⟩⟩ | ⟨a, _, hv, hu | ⟨_, hu⟩⟩
  · dsimp only at hlt; rw [hphi_lt u a hu, hphi_lt v b hv]; omega
  · have := hpos_lt a; rw [hphi_lt u a hu, hphi_r2 v hv]; omega
  · have := hpos_lt a; rw [hphi_lt u a hu, hphi_et v hv]; omega
  · rw [hphi_es u hu, hphi_lt v b hv]; omega
  · rw [hphi_es u hu, hphi_lt v a hv]; omega
  · rw [hphi_es u hu, hphi_r2 v hv]; omega
  · have := hpos_lt a; rw [hphi_lt u a hu, hphi_et v hv]; omega
  · rw [hphi_r2 u hu, hphi_et v hv]; omega

/-- Reachability in a Sung DAG is monotone with respect to `sungPhi`. -/
theorem sungPhi_mono {G : Graph} {C : List (Fin G.n)} (hC_nd : C.Nodup)
    (hC_scc : ∀ u ∈ C, ∀ v, v ∈ C ↔ StronglyConnected G.adj u v)
    (rLoc : Fin C.length) {adjC : Fin C.length → List (Fin C.length)}
    (hind : IsInducedSubgraph G C adjC) {D : Graph} (hD : IsSungDAG G C rLoc adjC D)
    {x y : Fin D.n} (h : Relation.ReflTransGen (Edge D.adj) x y) :
    sungPhi rLoc adjC x ≤ sungPhi rLoc adjC y := by
  induction h with
  | refl => exact le_rfl
  | tail _ hbc ih => exact le_trans ih (Nat.le_of_lt (sungPhi_step hC_nd hC_scc rLoc hind hD hbc))

/-- Every Sung DAG `D` is strictly acyclic. -/
theorem isDigraphAcyclic_of_isSungDAG {G : Graph} {C : List (Fin G.n)} (hC_nd : C.Nodup)
    (hC_scc : ∀ u ∈ C, ∀ v, v ∈ C ↔ StronglyConnected G.adj u v)
    (rLoc : Fin C.length) {adjC : Fin C.length → List (Fin C.length)}
    (hind : IsInducedSubgraph G C adjC) {D : Graph} (hD : IsSungDAG G C rLoc adjC D) :
    IsDigraphAcyclic (toDigraph D) := by
  rw [isDigraphAcyclic_toDigraph_iff]
  refine ⟨fun v hv => ?_⟩
  have hlt : ∀ {x y : Fin D.n}, Relation.TransGen (Edge D.adj) x y →
      sungPhi rLoc adjC x < sungPhi rLoc adjC y := by
    intro x y h
    induction h with
    | single hxy => exact sungPhi_step hC_nd hC_scc rLoc hind hD hxy
    | tail _ hbc ih => exact lt_trans ih (sungPhi_step hC_nd hC_scc rLoc hind hD hbc)
  exact Nat.lt_irrefl _ (hlt hv)

/-- Any boundary vertex `C[rLoc]` (having an incoming or outgoing arc outside `C`) cannot be a
strict interior vertex of any intra-`C` AB weak superbubble. -/
theorem boundary_not_interior_of_ext {G : Graph} {C : List (Fin G.n)} (hC_nd : C.Nodup)
    (hC_scc : ∀ u ∈ C, ∀ v, v ∈ C ↔ StronglyConnected G.adj u v)
    (rLoc : Fin C.length) (hbd : hasExtIn G C C[rLoc] ∨ hasExtOut G C C[rLoc])
    {s t : Fin C.length} (hab : IsWeakSuperbubbleSimplifiedAB (toDigraph G) C[s] C[t]) :
    C[rLoc] ∈ (weakSuperbubbleComponent (toDigraph G) C[s] C[t]).verts →
      rLoc = s ∨ rLoc = t := by
  let B := weakSuperbubbleComponent (toDigraph G) C[s] C[t]
  have hst_scc : StronglyConnected G.adj C[s] C[t] :=
    (hC_scc C[s] (List.getElem_mem s.isLt) C[t]).mp (List.getElem_mem t.isLt)
  have hB_in_C : ∀ x ∈ B.verts, x ∈ C := fun x hx =>
    (hC_scc C[s] (List.getElem_mem s.isLt) x).mpr
      ((weakSuperbubble_scc_dichotomy hab).2 hst_scc x hx)
  intro hr
  rcases hbd with ⟨a, ha_not, har⟩ | ⟨b, hb_not, hrb⟩
  · have hnotB : ¬B.Adj a C[rLoc] := fun hB => ha_not (hB_in_C a (B.left_mem hB))
    exact Or.inl
      (List.nodup_iff_injective_getElem.mp hC_nd ((hab.2.2.1 a C[rLoc] har hnotB).2 hr))
  · have hnotB : ¬B.Adj C[rLoc] b := fun hB => hb_not (hB_in_C b (B.right_mem hB))
    exact Or.inr
      (List.nodup_iff_injective_getElem.mp hC_nd ((hab.2.2.1 C[rLoc] b hrb hnotB).1 hr))

/-- In any intra-`C` AB weak superbubble `(C[s], C[t])` where `C[rLoc]` is not a strict interior
vertex, every internal arc `(C[a], C[b])` that is a DFS back-arc (`posC b ≤ posC a`) must satisfy
`b = rLoc ∧ t = rLoc`. -/
theorem sung_internal_backArc_eq_root {G : Graph} {C : List (Fin G.n)} (hC_nd : C.Nodup)
    (hC_scc : ∀ u ∈ C, ∀ v, v ∈ C ↔ StronglyConnected G.adj u v)
    (rLoc : Fin C.length) {adjC : Fin C.length → List (Fin C.length)}
    (hind : IsInducedSubgraph G C adjC)
    {s t : Fin C.length} (hab : IsWeakSuperbubbleSimplifiedAB (toDigraph G) C[s] C[t])
    (hr_bd : C[rLoc] ∈ (weakSuperbubbleComponent (toDigraph G) C[s] C[t]).verts →
      rLoc = s ∨ rLoc = t) :
    (∀ x ∈ (weakSuperbubbleComponent (toDigraph G) C[s] C[t]).verts, x ∈ C) ∧
    (∀ a b : Fin C.length,
      (weakSuperbubbleComponent (toDigraph G) C[s] C[t]).Adj C[a] C[b] →
      (dfs adjC C.length [rLoc]).finished.idxOf b ≤ (dfs adjC C.length [rLoc]).finished.idxOf a →
      b = rLoc ∧ t = rLoc) := by
  let B := weakSuperbubbleComponent (toDigraph G) C[s] C[t]
  have hst_scc : StronglyConnected G.adj C[s] C[t] :=
    (hC_scc C[s] (List.getElem_mem s.isLt) C[t]).mp (List.getElem_mem t.isLt)
  have hB_in_C : ∀ x ∈ B.verts, x ∈ C := fun x hx =>
    (hC_scc C[s] (List.getElem_mem s.isLt) x).mpr
      ((weakSuperbubble_scc_dichotomy hab).2 hst_scc x hx)
  refine ⟨hB_in_C, fun a b hBab hle => ?_⟩
  have hab_adj : Edge adjC a b := (hind a b).mpr hBab.1
  have hcard : Fintype.card (Fin C.length) ≤ C.length := by simp
  obtain ⟨p, hp_nd, hp_head, hp_last, hp_chain, hb_mem⟩ :=
    exists_dfs_dipath_of_pos_le hcard rLoc (induced_reach_of_scc hC_nd hC_scc hind rLoc) hab_adj hle
  let f : Fin C.length → Fin G.n := fun i => C[i]
  have hf_inj : Function.Injective f := fun i j hij => List.nodup_iff_injective_getElem.mp hC_nd hij
  let pG : List (Fin G.n) := p.map f
  have hpG_nd : pG.Nodup := hp_nd.map hf_inj
  have hpG_walk : IsDiwalk (toDigraph G) C[rLoc] C[a] pG := by
    refine ⟨by rw [List.head?_map, hp_head]; rfl, by rw [List.getLast?_map, hp_last]; rfl, ?_⟩
    rw [List.isChain_iff_getElem]
    intro i hi
    simp only [pG, List.length_map] at hi
    simp only [pG, List.getElem_map]
    exact (hind _ _).mp (List.isChain_iff_getElem.mp hp_chain i hi)
  have hCb_mem : C[b] ∈ pG := List.mem_map.mpr ⟨b, hb_mem, rfl⟩
  obtain ⟨ib, hib, hpG_ib⟩ := List.getElem_of_mem hCb_mem
  let p2 : List (Fin G.n) := pG.drop ib
  have hp2_len : p2.length = pG.length - ib := List.length_drop
  have hp2_get : ∀ k (hk : k < p2.length), p2[k]'hk = pG[ib + k]'(by omega) := fun k _ =>
    List.getElem_drop
  have hp2_walk : IsDiwalk (toDigraph G) C[b] C[a] p2 := by
    refine ⟨?_, ?_, ?_⟩
    · rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
      congr 1
      simpa [Nat.add_zero, hpG_ib] using hp2_get 0 (by omega)
    · have hne2 : p2 ≠ [] := by intro h; simp [h] at hp2_len; omega
      have hneG : pG ≠ [] := by intro h; simp [h] at hib
      rw [List.getLast?_eq_some_getLast hne2, List.getLast_eq_getElem, hp2_get _ (by omega)]
      have hlG := hpG_walk.2.1
      rw [List.getLast?_eq_some_getLast hneG, List.getLast_eq_getElem] at hlG
      rw [← hlG]; congr 2; omega
    · rw [List.isChain_iff_getElem]
      intro k hk
      rw [hp2_get k (by omega), hp2_get (k + 1) hk]
      simpa [Nat.add_assoc] using List.isChain_iff_getElem.mp hpG_walk.2.2 (ib + k) (by omega)
  have hex_nonB : ∃ i, ∃ hi : i + 1 < p2.length,
      ¬B.Adj (p2[i]'(by omega)) (p2[i + 1]'hi) := by
    by_contra hall
    push Not at hall
    have hch2 : p2.IsChain B.Adj := List.isChain_iff_getElem.mpr fun i hi => hall i hi
    have hcyc_w : IsDiwalk B.toDigraph C[b] C[b] (p2 ++ [C[b]]) := by
      simpa [List.tail_cons] using isDiwalk_append_tail ⟨hp2_walk.1, hp2_walk.2.1, hch2⟩
        (isDiwalk_pair hBab)
    exact hab.2.2.2 C[b] (p2 ++ [C[b]]) ⟨hcyc_w, by simp; omega⟩
  obtain ⟨j₁, j₂, hj_le, hj₂, ht_j1, hs_j2⟩ :=
    exists_t_before_s_of_nonB_arc hab hp2_walk (B.right_mem hBab) (B.left_mem hBab) hex_nonB
  have hG_t : pG[ib + j₁]'(by omega) = C[t] := by simpa [hp2_get] using ht_j1
  have hG_s : pG[ib + (j₂ + 1)]'(by omega) = C[s] := by simpa [hp2_get] using hs_j2
  have hpG0 : pG[0]'(by omega) = C[rLoc] := Option.some.inj (by
    rw [← hpG_walk.1, List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)])
  have hrt : rLoc = t := by
    by_contra hne_rt
    have hrs : rLoc ≠ s := fun heq => by
      have h0 : pG[0]'(by omega) = pG[ib + (j₂ + 1)]'(by omega) :=
        hpG0.trans ((congrArg (fun i => C[i]) heq).trans hG_s.symm)
      have := nodup_getElem_inj hpG_nd (by omega) (by omega) h0
      omega
    have hr_notB : C[rLoc] ∉ B.verts := fun hr => (hr_bd hr).elim hrs hne_rt
    let q : List (Fin G.n) := pG.take (ib + j₁ + 1)
    have hq_len : q.length = ib + j₁ + 1 := by simp [q]; omega
    have hq_walk : IsDiwalk (toDigraph G) C[rLoc] C[t] q := by
      refine ⟨?_, ?_, ?_⟩
      · rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
        simp [q, hpG0]
      · have hneq : q ≠ [] := by intro h; simp [h] at hq_len
        rw [List.getLast?_eq_some_getLast hneq, List.getLast_eq_getElem]
        simp only [q, List.getElem_take]
        have hq_idx : (pG.take (ib + j₁ + 1)).length - 1 = ib + j₁ := by
          simp only [List.length_take]; omega
        congr 1; simp only [hq_idx]; exact hG_t
      · rw [List.isChain_iff_getElem]
        intro k hk
        simp only [q, List.getElem_take]
        exact List.isChain_iff_getElem.mp hpG_walk.2.2 k (by omega)
    classical
    let T : Finset ℕ := (Finset.range q.length).filter fun m =>
      ∃ hm : m < q.length, q[m]'hm ∈ B.verts
    have hT_ne : T.Nonempty := ⟨ib + j₁, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), by omega, by
        simp only [q, List.getElem_take]; rw [hG_t]; exact Or.inr (Or.inl rfl)⟩⟩
    let m := T.min' hT_ne
    obtain ⟨_, hm_lt, hm_in⟩ := Finset.mem_filter.mp (Finset.min'_mem T hT_ne)
    have hm_pos : 0 < m := by
      by_contra h0
      have hm0 : m = 0 := by omega
      have hqm0 : q[m]'hm_lt = pG[0]'(by omega) := by
        simp only [q, List.getElem_take]; congr 1
      rw [hqm0, hpG0] at hm_in
      exact hr_notB hm_in
    have hm1_not : q[m - 1]'(by omega) ∉ B.verts := fun hmem => by
      have : m - 1 ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, hmem⟩
      have := Finset.min'_le T (m - 1) this; omega
    have hstep_m : (toDigraph G).Adj (q[m - 1]'(by omega)) (q[m]'hm_lt) := by
      have h := List.isChain_iff_getElem.mp hq_walk.2.2 (m - 1) (by omega)
      simpa [show m - 1 + 1 = m by omega] using h
    have hnotB_m : ¬B.Adj (q[m - 1]'(by omega)) (q[m]'hm_lt) := fun hB => hm1_not (B.left_mem hB)
    have hqm_s : q[m]'hm_lt = C[s] := (hab.2.2.1 _ _ hstep_m hnotB_m).2 hm_in
    simp only [q, List.getElem_take] at hqm_s
    have := nodup_getElem_inj hpG_nd (by omega) (by omega) (hqm_s.trans hG_s.symm)
    omega
  have h0_eq : pG[0]'(by omega) = pG[ib + j₁]'(by omega) :=
    hpG0.trans ((congrArg (fun i => C[i]) hrt).trans hG_t.symm)
  have hib0 : ib = 0 := by
    have := nodup_getElem_inj hpG_nd (by omega) (by omega) h0_eq; omega
  have hb_eq : C[b] = C[rLoc] := by
    rw [← hpG_ib]; simpa [hib0] using hpG0
  exact ⟨List.nodup_iff_injective_getElem.mp hC_nd hb_eq, hrt.symm⟩

/-- Target vertex in the Sung DAG `D` corresponding to `t : Fin C.length`
(`C.length` if `t = rLoc`, else `t.val`). -/
@[expose] def sungExit {k n : ℕ} (hn : n = k + 3) (rLoc t : Fin k) : Fin n :=
  if t = rLoc then ⟨k, by omega⟩ else ⟨t.val, by omega⟩

theorem sungExit_eq {k n : ℕ} (hn : n = k + 3) (rLoc t : Fin k) :
    sungExit hn rLoc t = if t = rLoc then ⟨k, by omega⟩ else ⟨t.val, by omega⟩ := rfl

/-- Lift a simple `C[s]`–`C[t]` dipath in `G` whose arcs lie in `B` (with no non-`rLoc` back-arcs)
to a simple dipath in `D` from `s` to `sungExit t`. -/
theorem lift_dipath_sung {G : Graph} {C : List (Fin G.n)} (hC_nd : C.Nodup)
    (rLoc : Fin C.length) {adjC : Fin C.length → List (Fin C.length)}
    (hind : IsInducedSubgraph G C adjC) {D : Graph} (hD : IsSungDAG G C rLoc adjC D)
    {s t : Fin C.length} (hne : s ≠ t) {q : List (Fin G.n)}
    (hq : (toDigraph G).IsDipath C[s] C[t] q)
    (hqC : ∀ x ∈ q, x ∈ C)
    (hno_back : ∀ a b : Fin C.length, (C[a], C[b]) ∈ q.zip q.tail →
      (dfs adjC C.length [rLoc]).finished.idxOf b ≤ (dfs adjC C.length [rLoc]).finished.idxOf a →
      b = rLoc ∧ t = rLoc) :
    ∃ p : List (Fin D.n),
      (toDigraph D).IsDipath ⟨s.val, by have := hD.n_eq; omega⟩ (sungExit hD.n_eq rLoc t) p ∧
      ∃ hlen : p.length = q.length,
        ∀ i (hi : i < q.length),
          (i + 1 < q.length → ∃ hx : (p[i]'(by omega)).val < C.length,
            C[(p[i]'(by omega)).val]'hx = q[i]'hi) ∧
          (p[i]'(by omega) =
            if t = rLoc ∧ q[i]'hi = C[rLoc] then ⟨C.length, by have := hD.n_eq; omega⟩
            else ⟨C.idxOf (q[i]'hi), by
              have := List.idxOf_lt_length_of_mem (hqC _ (List.getElem_mem hi))
              have := hD.n_eq; omega⟩) := by
  have hn := hD.n_eq
  let mapV : Fin G.n → Fin D.n := fun x =>
    if t = rLoc ∧ x = C[rLoc] then ⟨C.length, by omega⟩
    else if h : C.idxOf x < C.length then ⟨C.idxOf x, by omega⟩
    else ⟨C.length, by omega⟩
  let p : List (Fin D.n) := q.map mapV
  have hmap_in : ∀ x (hx : x ∈ C), mapV x =
      if t = rLoc ∧ x = C[rLoc] then ⟨C.length, by omega⟩
      else ⟨C.idxOf x, by have := List.idxOf_lt_length_of_mem hx; omega⟩ := by
    intro x hx
    have hlt : C.idxOf x < C.length := List.idxOf_lt_length_of_mem hx
    simp only [mapV, hlt, ↓reduceDIte]
  have hmap_inj : ∀ x ∈ C, ∀ y ∈ C, mapV x = mapV y → x = y := by
    intro x hx y hy hxy
    rw [hmap_in x hx, hmap_in y hy] at hxy
    split_ifs at hxy with h1 h2 h2
    · exact h1.2.trans h2.2.symm
    · have hv := congrArg Fin.val hxy
      dsimp only at hv; have := List.idxOf_lt_length_of_mem hy; omega
    · have hv := congrArg Fin.val hxy
      dsimp only at hv; have := List.idxOf_lt_length_of_mem hx; omega
    · have hidx : C.idxOf x = C.idxOf y := congrArg Fin.val hxy
      have hgx := List.getElem_idxOf (List.idxOf_lt_length_of_mem hx)
      have hgy := List.getElem_idxOf (List.idxOf_lt_length_of_mem hy)
      rw [← hgx, ← hgy]; congr 1
  have hp_nd : p.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro ⟨i, hi⟩ ⟨j, hj⟩ heq
    simp only [p, List.length_map] at hi hj
    simp only [p, List.getElem_map] at heq
    have hqeq := hmap_inj _ (hqC _ (List.getElem_mem hi)) _ (hqC _ (List.getElem_mem hj)) heq
    exact Fin.ext (nodup_getElem_inj hq.1 hi hj hqeq)
  have hidx_get : ∀ a : Fin C.length, C.idxOf C[a] = a.val := fun a =>
    List.Nodup.idxOf_getElem hC_nd a.val a.isLt
  have hmap_s : mapV C[s] = ⟨s.val, by omega⟩ := by
    rw [hmap_in C[s] (List.getElem_mem s.isLt)]
    have hns : ¬(t = rLoc ∧ C[s] = C[rLoc]) := by
      rintro ⟨rfl, hs⟩
      exact hne (List.nodup_iff_injective_getElem.mp hC_nd hs)
    simp only [hns, ↓reduceIte, hidx_get s]
  have hmap_t : mapV C[t] = sungExit hD.n_eq rLoc t := by
    rw [hmap_in C[t] (List.getElem_mem t.isLt)]
    unfold sungExit
    by_cases htr : t = rLoc
    · subst htr; simp
    · simp only [htr, false_and, ↓reduceIte]; exact Fin.ext (hidx_get t)
  have hp_head : p.head? = some ⟨s.val, by omega⟩ := by
    simp only [p, List.head?_map, hq.2.1, Option.map_some, hmap_s]
  have hp_last : p.getLast? = some (sungExit hD.n_eq rLoc t) := by
    simp only [p, List.getLast?_map, hq.2.2.1, Option.map_some, hmap_t]
  have hnot_last : ∀ i (hi : i + 1 < q.length), q[i]'(by omega) ≠ C[t] := by
    intro i hi heq
    have hneq : q ≠ [] := by intro h; simp [h] at hi
    have hgl := hq.2.2.1
    rw [List.getLast?_eq_some_getLast hneq, List.getLast_eq_getElem] at hgl
    have := nodup_getElem_inj hq.1 (by omega) (by omega)
      (heq.trans (Option.some.inj hgl).symm)
    omega
  have hp_chain : p.IsChain (toDigraph D).Adj := by
    rw [List.isChain_iff_getElem]
    intro i hi
    simp only [p, List.length_map] at hi
    simp only [p, List.getElem_map]
    have haC := hqC _ (List.getElem_mem (by omega : i < q.length))
    have hbC := hqC _ (List.getElem_mem hi)
    let a : Fin C.length := ⟨C.idxOf (q[i]'(by omega)), List.idxOf_lt_length_of_mem haC⟩
    let b : Fin C.length := ⟨C.idxOf (q[i + 1]'hi), List.idxOf_lt_length_of_mem hbC⟩
    have ha_eq : C[a] = q[i]'(by omega) := List.getElem_idxOf a.isLt
    have hb_eq : C[b] = q[i + 1]'hi := List.getElem_idxOf b.isLt
    have hstep : Edge adjC a b :=
      (hind a b).mpr (by rw [ha_eq, hb_eq]; exact List.isChain_iff_getElem.mp hq.2.2.2 i hi)
    have ha_map : mapV (q[i]'(by omega)) = ⟨a.val, by omega⟩ := by
      rw [hmap_in _ haC]
      have hna : ¬(t = rLoc ∧ q[i]'(by omega) = C[rLoc]) := by
        rintro ⟨htr, h⟩; exact hnot_last i hi (htr ▸ h)
      simp only [hna, ↓reduceIte]; rfl
    have hmem_zip : (C[a], C[b]) ∈ q.zip q.tail :=
      mem_zip_tail_iff_exists_getElem.mpr ⟨i, hi, ha_eq.symm, hb_eq.symm⟩
    rw [ha_map, hmap_in _ hbC]
    by_cases hlt : (dfs adjC C.length [rLoc]).finished.idxOf a <
        (dfs adjC C.length [rLoc]).finished.idxOf b
    · have hbr : b ≠ rLoc := by
        intro hbr
        have hroot0 := idxOf_root_dfs_singleton
          (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) rLoc.isLt)) (adj := adjC) rLoc
        rw [hbr, hroot0] at hlt; omega
      have hnb : ¬(t = rLoc ∧ q[i + 1]'hi = C[rLoc]) := by
        rintro ⟨_, h⟩
        exact hbr (List.nodup_iff_injective_getElem.mp hC_nd (hb_eq.trans h))
      simp only [hnb, ↓reduceIte]
      exact (hD.adj_iff _ _).mpr (Or.inl ⟨a, b, hstep, hlt, rfl, rfl⟩)
    · obtain ⟨hbr, htr⟩ := hno_back a b hmem_zip (by omega)
      have hcond : t = rLoc ∧ q[i + 1]'hi = C[rLoc] := ⟨htr, hb_eq.symm.trans (congrArg _ hbr)⟩
      simp only [eq_true hcond, ↓reduceIte]
      exact (hD.adj_iff _ _).mpr (Or.inr (Or.inl ⟨a, hbr ▸ hstep, rfl, rfl⟩))
  refine ⟨p, ⟨hp_nd, hp_head, hp_last, hp_chain⟩, List.length_map (f := mapV), fun i hi => ?_⟩
  have hiC := hqC _ (List.getElem_mem hi)
  refine ⟨fun hi1 => ?_, ?_⟩
  · have hna : ¬(t = rLoc ∧ q[i]'hi = C[rLoc]) := by
      rintro ⟨htr, h⟩; exact hnot_last i hi1 (htr ▸ h)
    have hpi : p[i]'(by simp only [p, List.length_map]; exact hi) = ⟨C.idxOf (q[i]'hi), by
        have := List.idxOf_lt_length_of_mem hiC; omega⟩ := by
      simp only [p, List.getElem_map, hmap_in _ hiC, hna, ↓reduceIte]
    refine ⟨by rw [hpi]; exact List.idxOf_lt_length_of_mem hiC, ?_⟩
    simp only [hpi, List.getElem_idxOf (List.idxOf_lt_length_of_mem hiC)]
  · simp only [p, List.getElem_map, hmap_in _ hiC]

/-- Map a vertex of `D` with value `≤ C.length` back to `Fin C.length` (`C.length ↦ rLoc`). -/
@[expose] def sungDecode {k n : ℕ} (rLoc : Fin k) (u : Fin n) : Fin k :=
  if h : u.val < k then ⟨u.val, h⟩ else rLoc

theorem sungDecode_eq {k n : ℕ} (rLoc : Fin k) (u : Fin n) :
    sungDecode rLoc u = if h : u.val < k then ⟨u.val, h⟩ else rLoc := rfl

/-- Every `D`-dipath `p` from `s < k` to `sungExit rLoc t` (`s ≠ t`) stays inside
`{0, …, k - 1} ∪ (if t = rLoc then {k} else ∅)` and projects 1:1 to a simple `G`-dipath from
`C[s]` to `C[t]`. -/
theorem project_dipath_sung {G : Graph} {C : List (Fin G.n)} (hC_nd : C.Nodup)
    (hC_scc : ∀ u ∈ C, ∀ v, v ∈ C ↔ StronglyConnected G.adj u v)
    (rLoc : Fin C.length) {adjC : Fin C.length → List (Fin C.length)}
    (hind : IsInducedSubgraph G C adjC) {D : Graph} (hD : IsSungDAG G C rLoc adjC D)
    {s t : Fin C.length} (hne : s ≠ t) {p : List (Fin D.n)}
    (hp : (toDigraph D).IsDipath ⟨s.val, by have := hD.n_eq; omega⟩ (sungExit hD.n_eq rLoc t) p) :
    (∀ u ∈ p, u.val < C.length ∨ (t = rLoc ∧ u.val = C.length)) ∧
    (t = rLoc → (⟨rLoc.val, by have := hD.n_eq; omega⟩ : Fin D.n) ∉ p) ∧
    (toDigraph G).IsDipath C[s] C[t] (p.map fun u => C[sungDecode rLoc u]) := by
  have hn := hD.n_eq
  have hpos := posC_props hC_nd hC_scc rLoc hind
  have hno_in_exts : ∀ x y : Fin D.n, Edge D.adj x y → y.val ≠ C.length + 1 := by
    intro x y hxy
    rcases (hD.adj_iff x y).mp hxy with
      ⟨_, b, _, _, _, hv⟩ | ⟨_, _, _, hv⟩ | ⟨_, b, _, _, _, ⟨_, hv⟩ | ⟨_, hv⟩⟩ |
      ⟨a, _, _, hv | ⟨_, hv⟩⟩ | ⟨_, _, hv, _⟩ <;> omega
  have hno_out_extt : ∀ x y : Fin D.n, Edge D.adj x y → x.val ≠ C.length + 2 := by
    intro x y hxy
    rcases (hD.adj_iff x y).mp hxy with
      ⟨a, _, _, _, hu, _⟩ | ⟨a, _, hu, _⟩ | ⟨a, _, _, _, _, ⟨hu, _⟩ | ⟨hu, _⟩⟩ |
      ⟨_, _, hu, _⟩ | ⟨a, _, _, hu | ⟨_, hu⟩⟩ <;> omega
  have hr2_out : ∀ x y : Fin D.n, Edge D.adj x y → x.val = C.length → y.val = C.length + 2 := by
    intro x y hxy hx
    rcases (hD.adj_iff x y).mp hxy with
      ⟨a, _, _, _, hu, _⟩ | ⟨a, _, hu, _⟩ | ⟨a, _, _, _, _, ⟨hu, _⟩ | ⟨hu, _⟩⟩ |
      ⟨_, _, hu, _⟩ | ⟨_, _, hv, _⟩ <;> omega
  have hlt_all : ∀ i (hi : i < p.length),
      (p[i]'hi).val < C.length ∨ (t = rLoc ∧ (p[i]'hi).val = C.length ∧ i = p.length - 1) := by
    intro i hi
    have hnot_exts : (p[i]'hi).val ≠ C.length + 1 := by
      by_cases hi0 : i = 0
      · subst hi0
        have hp0 : (p[0]'hi).val = s.val := by
          cases p with
          | nil => simp at hi
          | cons a _ => exact congrArg Fin.val (Option.some.inj hp.2.1)
        omega
      · rcases Nat.exists_eq_succ_of_ne_zero hi0 with ⟨j, rfl⟩
        exact hno_in_exts _ _ (List.isChain_iff_getElem.mp hp.2.2.2 j hi)
    have hnot_extt : (p[i]'hi).val ≠ C.length + 2 := by
      by_cases hlast : i + 1 < p.length
      · exact hno_out_extt _ _ (List.isChain_iff_getElem.mp hp.2.2.2 i hlast)
      · have hlast_eq : i = p.length - 1 := by omega
        have hnep : p ≠ [] := by intro h; simp [h] at hi
        have hgl := hp.2.2.1
        rw [List.getLast?_eq_some_getLast hnep, List.getLast_eq_getElem] at hgl
        have hpv : (p[i]'hi).val = (sungExit hD.n_eq rLoc t).val := by
          simpa [hlast_eq] using congrArg Fin.val (Option.some.inj hgl)
        unfold sungExit at hpv; split_ifs at hpv <;> (dsimp only at hpv; omega)
    by_cases hlt : (p[i]'hi).val < C.length
    · exact Or.inl hlt
    · have heqk : (p[i]'hi).val = C.length := by have := (p[i]'hi).isLt; omega
      by_cases hlast : i + 1 < p.length
      · exfalso
        have hnext := List.isChain_iff_getElem.mp hp.2.2.2 i hlast
        have hne2 := hr2_out _ _ hnext heqk
        by_cases hlast2 : i + 2 < p.length
        · exact hno_out_extt _ _ (List.isChain_iff_getElem.mp hp.2.2.2 (i + 1) hlast2) hne2
        · have hlast2_eq : i + 1 = p.length - 1 := by omega
          have hnep : p ≠ [] := by intro h; simp [h] at hi
          have hgl := hp.2.2.1
          rw [List.getLast?_eq_some_getLast hnep, List.getLast_eq_getElem] at hgl
          have hpv : (p[i + 1]'hlast).val = (sungExit hD.n_eq rLoc t).val := by
            simpa [hlast2_eq] using congrArg Fin.val (Option.some.inj hgl)
          unfold sungExit at hpv; split_ifs at hpv <;> (dsimp only at hpv; omega)
      · have hlast_eq : i = p.length - 1 := by omega
        have hnep : p ≠ [] := by intro h; simp [h] at hi
        have hgl := hp.2.2.1
        rw [List.getLast?_eq_some_getLast hnep, List.getLast_eq_getElem] at hgl
        have hpv : (p[i]'hi).val = (sungExit hD.n_eq rLoc t).val := by
          simpa [hlast_eq] using congrArg Fin.val (Option.some.inj hgl)
        unfold sungExit at hpv
        by_cases htr : t = rLoc
        · exact Or.inr ⟨htr, heqk, hlast_eq⟩
        · simp only [htr, ↓reduceIte] at hpv; omega
  have hmem_dom : ∀ u ∈ p, u.val < C.length ∨ (t = rLoc ∧ u.val = C.length) := by
    intro u hu
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
    rcases hlt_all i hi with h | ⟨h1, h2, _⟩
    · exact Or.inl h
    · exact Or.inr ⟨h1, h2⟩
  have hr_not_mem : t = rLoc → (⟨rLoc.val, by omega⟩ : Fin D.n) ∉ p := by
    intro htr hmem
    obtain ⟨p1, _, hp1, _, _⟩ := split_isDiwalk_at_mem hp.2 hmem
    have hle := sungPhi_mono hC_nd hC_scc rLoc hind hD (reflTransGen_of_isDiwalk hp1)
    have hps : sungPhi rLoc adjC (⟨s.val, by omega⟩ : Fin D.n) =
        (dfs adjC C.length [rLoc]).finished.idxOf s + 1 := by
      simp [sungPhi, s.isLt]
    have hpr : sungPhi rLoc adjC (⟨rLoc.val, by omega⟩ : Fin D.n) = 1 := by
      simp [sungPhi, rLoc.isLt, hpos.2.2.2.2.2]
    rw [hps, hpr] at hle
    have hpos_s0 : (dfs adjC C.length [rLoc]).finished.idxOf s = 0 := by omega
    have hsr : s = rLoc := hpos.2.2.2.2.1 s rLoc (hpos_s0.trans hpos.2.2.2.2.2.symm)
    exact hne (hsr.trans htr.symm)
  refine ⟨hmem_dom, hr_not_mem, ?_, ?_, ?_, ?_⟩
  · rw [List.nodup_iff_injective_getElem]
    intro ⟨i, hi⟩ ⟨j, hj⟩ heq
    simp only [List.length_map] at hi hj
    simp only [List.getElem_map] at heq
    have hdec : sungDecode rLoc (p[i]'hi) = sungDecode rLoc (p[j]'hj) :=
      List.nodup_iff_injective_getElem.mp hC_nd heq
    have hpi_eq : p[i]'hi = p[j]'hj := by
      rcases hmem_dom _ (List.getElem_mem hi) with hi1 | ⟨htr, hi2⟩ <;>
      rcases hmem_dom _ (List.getElem_mem hj) with hj1 | ⟨htr', hj2⟩
      · simp only [sungDecode, hi1, hj1, ↓reduceDIte] at hdec
        exact Fin.ext (congrArg (Fin.val (n := C.length)) hdec)
      · simp only [sungDecode, hi1, show ¬((p[j]'hj).val < C.length) by omega, ↓reduceDIte] at hdec
        have hpi_r : p[i]'hi = ⟨rLoc.val, by omega⟩ :=
          Fin.ext (congrArg (Fin.val (n := C.length)) hdec)
        exact absurd (hpi_r ▸ List.getElem_mem hi) (hr_not_mem htr')
      · simp only [sungDecode, show ¬((p[i]'hi).val < C.length) by omega, hj1, ↓reduceDIte] at hdec
        have hpj_r : p[j]'hj = ⟨rLoc.val, by omega⟩ :=
          Fin.ext (congrArg (Fin.val (n := C.length)) hdec.symm)
        exact absurd (hpj_r ▸ List.getElem_mem hj) (hr_not_mem htr)
      · exact Fin.ext (hi2.trans hj2.symm)
    exact Fin.ext (nodup_getElem_inj hp.1 hi hj hpi_eq)
  · rw [List.head?_map, hp.2.1]
    simp [sungDecode, s.isLt]
  · rw [List.getLast?_map, hp.2.2.1]
    simp only [Option.map_some, Option.some.injEq]
    unfold sungExit sungDecode
    split_ifs with htr h1 h2
    · dsimp only at h1; omega
    · simp only [htr]
    · rfl
    · dsimp only at h2; omega
  · rw [List.isChain_iff_getElem]
    intro i hi
    simp only [List.length_map] at hi
    simp only [List.getElem_map]
    have hstep := List.isChain_iff_getElem.mp hp.2.2.2 i hi
    have hi_lt : (p[i]'(by omega)).val < C.length := by
      rcases hlt_all i (by omega) with h | ⟨_, _, hlast⟩
      · exact h
      · omega
    have hj_dom := hmem_dom _ (List.getElem_mem hi)
    rcases (hD.adj_iff _ _).mp hstep with
      ⟨a, b, hab, _, hu, hv⟩ | ⟨a, har, hu, hv⟩ | ⟨_, _, _, _, _, ⟨_, hv⟩ | ⟨hu, _⟩⟩ |
      ⟨_, _, hu, _⟩ | ⟨_, _, hv, _⟩
    · have ha : sungDecode rLoc (p[i]'(by omega)) = a := by
        simp only [sungDecode, hi_lt, ↓reduceDIte]; exact Fin.ext hu
      have hb : sungDecode rLoc (p[i + 1]'hi) = b := by
        simp only [sungDecode, show (p[i + 1]'hi).val < C.length by omega, ↓reduceDIte]
        exact Fin.ext hv
      simp only [ha, hb]; exact (hind a b).mp hab
    · have ha : sungDecode rLoc (p[i]'(by omega)) = a := by
        simp only [sungDecode, hi_lt, ↓reduceDIte]; exact Fin.ext hu
      have hb : sungDecode rLoc (p[i + 1]'hi) = rLoc := by
        simp only [sungDecode, show ¬((p[i + 1]'hi).val < C.length) by omega, ↓reduceDIte]
      simp only [ha, hb]; exact (hind a rLoc).mp har
    · rcases hj_dom with h | ⟨_, h⟩ <;> omega
    · omega
    · omega
    · rcases hj_dom with h | ⟨_, h⟩ <;> omega

end Papers.arxiv_2605_13074
