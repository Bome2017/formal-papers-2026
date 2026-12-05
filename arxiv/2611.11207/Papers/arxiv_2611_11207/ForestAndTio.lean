module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pingshan Li, "On the K\H{o}nig-Egerv\'{a}ry
   theorem for $k$-trees", arXiv:2611.11207 (v1), https://arxiv.org/abs/2611.11207. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2611_11207.Defs
public import PaperLib.Combinatorics.Graph.Tree

import Mathlib.Combinatorics.Graph.Subgraph
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
import Mathlib.Combinatorics.SimpleGraph.Walk.Maps
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Combinatorics.SimpleGraph.Walk.Traversal
import Mathlib.Data.Finset.Max

/-!
# The König-Egerváry Theorem for Forests and the $k$-Tree Insertion Lemma

This file formalizes Theorem 1.1 (that every forest belongs to $\mathcal{J}_k$ for
$k \ge 2$, and more generally $\nu_k(F) = \tau_k(F)$ for every finite forest $F$ and $k \ge 1$)
and Lemma 2.1 (the matching and vertex-cover shift formulas for a graph containing
an induced $\mathrm{Tio}_k(H)$ of a connected cyclic multigraph $H$) from
`K-E-theorem_for_trees.tex`.

## Main declarations

- `Papers.«arxiv-2611.11207».isTree_genKMatchingNum_eq`: $\nu_k(T) = \tau_k(T)$ for any finite
  tree $T$ and $k \ge 1$.
- `Papers.«arxiv-2611.11207».isAcyclic_genKMatchingNum_eq`: $\nu_k(F) = \tau_k(F)$ for any finite
  forest $F$ and $k \ge 1$.
- `Papers.«arxiv-2611.11207».isAcyclic_inClassJ`: every finite forest belongs to $\mathcal{J}_k$
  for $k \ge 2$ (Theorem 1.1).
- `Papers.«arxiv-2611.11207».tio_genKMatchingNum_eq`:
  $\nu_k(G) = \nu_k(G - V(H)) + |V(H)|$ (Lemma 2.1(i)).
- `Papers.«arxiv-2611.11207».tio_genKVertexCoverNum_eq`:
  $\tau_k(G) = \tau_k(G - V(H)) + |V(H)|$ (Lemma 2.1(ii)).

## Source correspondence

- `K-E-theorem_for_trees.tex`, Theorem 1.1 (lines 130–131)
  and Lemma 2.1 (lines 157–191), `arXiv:2611.11207v1`.
-/

namespace Papers.arxiv_2611_11207

open SimpleGraph
open scoped Graph

public section

/-! ### Forests and Trees in $\mathcal{J}_k$ -/

private def pullSubgraph {V : Type*} {G : SimpleGraph V} (U : Set V) (S : G.Subgraph) :
    (G.induce U).Subgraph where
  verts := {w : U | w.1 ∈ S.verts}
  Adj := fun a b ↦ S.Adj a.1 b.1
  adj_sub := fun h ↦ S.adj_sub h
  edge_vert := fun h ↦ S.edge_vert h
  symm := ⟨fun _ _ h ↦ S.adj_symm h⟩

private lemma isKTreeSubgraph_pullSubgraph {V : Type*} {G : SimpleGraph V} {U : Set V} {k : ℕ}
    {S : G.Subgraph} (hS : IsKTreeSubgraph G k S) (hsub : S.verts ⊆ U) :
    IsKTreeSubgraph (G.induce U) k (pullSubgraph U S) := by
  have hIso : S.coe ≃g (pullSubgraph U S).coe :=
    { toFun := fun w ↦ ⟨⟨w.1, hsub w.2⟩, w.2⟩
      invFun := fun w ↦ ⟨w.1.1, w.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  have hcard : (pullSubgraph U S).verts.ncard = k := by
    have himg : Subtype.val '' (pullSubgraph U S).verts = S.verts := by
      ext x
      simp only [Set.mem_image, Subtype.exists, Set.mem_ofPred_eq, exists_and_right,
        exists_eq_right, pullSubgraph]
      exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hsub h, h⟩⟩
    have hScard := hS.ncard_eq
    rw [← himg, Set.ncard_image_of_injective _ Subtype.coe_injective] at hScard
    exact hScard
  exact (isKTreeSubgraph_def _ k _).mpr
    ⟨hS.finite.preimage Subtype.coe_injective.injOn, hcard, hIso.symm.isTree_iff.mpr hS.isTree⟩

private lemma isTree_length_eq_dist_of_isPath {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {u w : V} {p : T.Walk u w} (hp : p.IsPath) : p.length = T.dist u w := by
  obtain ⟨q, hq, hqlen⟩ := hT.connected.exists_path_of_dist u w
  have hpq : p = q := (hT.existsUnique_path u w).unique hp hq
  rw [hpq, hqlen]

private def subtree {V : Type*} (T : SimpleGraph V) (r v : V) : Set V :=
  {w : V | ∃ p : T.Walk r w, p.IsPath ∧ v ∈ p.support}

private lemma mem_subtree_self {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) (r v : V) :
    v ∈ subtree T r v := by
  obtain ⟨p, hp, _⟩ := hT.existsUnique_path r v
  exact ⟨p, hp, p.end_mem_support⟩

private lemma subtree_root_eq_univ {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) (r : V) :
    subtree T r r = Set.univ := by
  ext w
  simp only [Set.mem_univ, iff_true]
  obtain ⟨p, hp, _⟩ := hT.existsUnique_path r w
  exact ⟨p, hp, p.start_mem_support⟩

private lemma connected_induce_subtree {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    (r v : V) : (T.induce (subtree T r v)).Connected := by
  classical
  have hv_mem : v ∈ subtree T r v := mem_subtree_self hT r v
  have hreach : ∀ w (hw : w ∈ subtree T r v),
      (T.induce (subtree T r v)).Reachable ⟨v, hv_mem⟩ ⟨w, hw⟩ := by
    intro w hw
    obtain ⟨p, hp, hv⟩ := hw
    let p₁ := p.takeUntil v hv
    let q := p.dropUntil v hv
    have hq_sub : ∀ z ∈ q.support, z ∈ subtree T r v := by
      intro z hz
      let q₁ := q.takeUntil z hz
      let q₂ := q.dropUntil z hz
      have hspec : (p₁.append q₁).append q₂ = p := by
        rw [← Walk.append_assoc, q.take_spec hz, p.take_spec hv]
      have hpath : (p₁.append q₁).IsPath := Walk.IsPath.of_append_left (hspec ▸ hp)
      have hv_supp : v ∈ (p₁.append q₁).support := by
        rw [Walk.support_append, List.mem_append]
        exact Or.inl p₁.end_mem_support
      exact ⟨p₁.append q₁, hpath, hv_supp⟩
    exact ⟨q.induce (subtree T r v) hq_sub⟩
  exact
    { preconnected := fun x y ↦ (hreach x.1 x.2).symm.trans (hreach y.1 y.2)
      nonempty := ⟨⟨v, hv_mem⟩⟩ }

private lemma mem_subtree_of_adj_of_ne {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {r v c : V} {pc : T.Walk r c} (hpc : pc.IsPath) (hpen : pc.penultimate = v)
    {x y : V} (hx : x ∈ subtree T r c) (hxy : T.Adj x y) (hyv : y ≠ v) :
    y ∈ subtree T r c := by
  obtain ⟨px, hpx, hcx⟩ := hx
  obtain ⟨py, hpy, _⟩ := hT.existsUnique_path r y
  by_cases hx_py : x ∈ py.support
  · have heq : py = px.concat hxy := hT.isAcyclic.path_concat hpx hpy hxy hx_py
    refine ⟨py, hpy, heq ▸ ?_⟩
    rw [Walk.support_concat, List.mem_append, List.mem_singleton]
    exact Or.inl hcx
  · have hy_px : y ∈ px.support :=
      hT.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath hpx hpy hxy hx_py
    have heq : px = py.concat hxy.symm := hT.isAcyclic.path_concat hpy hpx hxy.symm hy_px
    have hmem : c ∈ (py.concat hxy.symm).support := heq ▸ hcx
    rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hmem
    rcases hmem with hcy | rfl
    · exact ⟨py, hpy, hcy⟩
    · exfalso
      have hpx_pc : px = pc := (hT.existsUnique_path r c).unique hpx hpc
      have hpen1 : px.penultimate = y := by rw [heq, Walk.penultimate_concat]
      exact hyv (hpen1.symm.trans (hpx_pc ▸ hpen))

private lemma notMem_subtree_of_adj_of_ne {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {r v : V} {x y : V} (hx : x ∉ subtree T r v) (hxy : T.Adj x y) (hyv : y ≠ v) :
    y ∉ subtree T r v := by
  intro hy
  obtain ⟨py, hpy, hvy⟩ := hy
  obtain ⟨px, hpx, _⟩ := hT.existsUnique_path r x
  by_cases hy_px : y ∈ px.support
  · have heq : px = py.concat hxy.symm := hT.isAcyclic.path_concat hpy hpx hxy.symm hy_px
    refine hx ⟨px, hpx, heq ▸ ?_⟩
    rw [Walk.support_concat, List.mem_append, List.mem_singleton]
    exact Or.inl hvy
  · have hx_py : x ∈ py.support :=
      hT.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath hpy hpx hxy.symm hy_px
    have heq : py = px.concat hxy := hT.isAcyclic.path_concat hpx hpy hxy hx_py
    have hmem : v ∈ (px.concat hxy).support := heq ▸ hvy
    rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hmem
    rcases hmem with hvx | rfl
    · exact hx ⟨px, hpx, hvx⟩
    · exact hyv rfl

private lemma child_of_mem_subtree_ne {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {r v w : V} (hw : w ∈ subtree T r v) (hwv : w ≠ v) :
    ∃ (c : V) (pc : T.Walk r c),
      pc.IsPath ∧ pc.penultimate = v ∧ w ∈ subtree T r c ∧ T.dist r c = T.dist r v + 1 := by
  classical
  obtain ⟨p, hp, hv⟩ := hw
  let p₁ := p.takeUntil v hv
  let q := p.dropUntil v hv
  have hspec : p₁.append q = p := p.take_spec hv
  cases hq : q with
  | nil =>
    exfalso
    exact hwv rfl
  | @cons _ c _ hvc q' =>
    have hspec' : (p₁.concat hvc).append q' = p := by
      rw [Walk.concat_eq_append, ← Walk.append_assoc, Walk.cons_append, Walk.nil_append, ← hq]
      exact hspec
    have hpc : (p₁.concat hvc).IsPath := Walk.IsPath.of_append_left (hspec' ▸ hp)
    have hpen : (p₁.concat hvc).penultimate = v := Walk.penultimate_concat p₁ hvc
    have hc_supp : c ∈ p.support := by
      have hc_q : c ∈ q.support := by
        rw [hq, Walk.support_cons]
        exact List.mem_cons_of_mem _ q'.start_mem_support
      exact p.support_dropUntil_subset_support hv hc_q
    have hdist_c : T.dist r c = (p₁.concat hvc).length :=
      (isTree_length_eq_dist_of_isPath hT hpc).symm
    have hdist_v : T.dist r v = p₁.length :=
      (isTree_length_eq_dist_of_isPath hT (hp.takeUntil hv)).symm
    refine ⟨c, p₁.concat hvc, hpc, hpen, ⟨p, hp, hc_supp⟩, ?_⟩
    rw [hdist_c, hdist_v, Walk.length_concat]

private lemma subgraph_verts_subset_subtree_child {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {r v c : V} {pc : T.Walk r c} (hpc : pc.IsPath) (hpen : pc.penultimate = v)
    {S : T.Subgraph} (hconn : S.coe.Connected) (hvS : v ∉ S.verts)
    {w₀ : V} (hw₀S : w₀ ∈ S.verts) (hw₀c : w₀ ∈ subtree T r c) :
    S.verts ⊆ subtree T r c := by
  intro z hzS
  obtain ⟨w⟩ := hconn ⟨w₀, hw₀S⟩ ⟨z, hzS⟩
  suffices h :
      ∀ {a b : S.verts}, S.coe.Walk a b → a.1 ∈ subtree T r c → b.1 ∈ subtree T r c from
    h w hw₀c
  intro a b walk ha
  induction walk with
  | nil => exact ha
  | @cons u v' _ hadj walk' ih =>
    have hv'ne : v'.1 ≠ v := fun heq ↦ hvS (heq ▸ v'.2)
    exact ih (mem_subtree_of_adj_of_ne hT hpc hpen ha (S.adj_sub hadj) hv'ne)

private lemma subgraph_verts_disjoint_subtree {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {r v : V} {S : T.Subgraph} (hconn : S.coe.Connected) (hvS : v ∉ S.verts)
    {w₀ : V} (hw₀S : w₀ ∈ S.verts) (hw₀not : w₀ ∉ subtree T r v) :
    S.verts ⊆ (subtree T r v)ᶜ := by
  intro z hzS
  obtain ⟨w⟩ := hconn ⟨w₀, hw₀S⟩ ⟨z, hzS⟩
  suffices h : ∀ {a b : S.verts}, S.coe.Walk a b →
      a.1 ∉ subtree T r v → b.1 ∉ subtree T r v from
    h w hw₀not
  intro a b walk ha
  induction walk with
  | nil => exact ha
  | @cons u v' _ hadj walk' ih =>
    have hv'ne : v'.1 ≠ v := fun heq ↦ hvS (heq ▸ v'.2)
    exact ih (notMem_subtree_of_adj_of_ne hT ha (S.adj_sub hadj) hv'ne)

/-- For any finite tree `T` and `k ≥ 1`, $\nu_k(T) = \tau_k(T)$. -/
theorem isTree_genKMatchingNum_eq {V : Type*} [Finite V] (T : SimpleGraph V) (hT : T.IsTree)
    {k : ℕ} (hk : 1 ≤ k) : genKMatchingNum T k = genKVertexCoverNum T k := by
  suffices h : ∀ (n : ℕ) (W : Type _) [Finite W] (T₀ : SimpleGraph W),
      Nat.card W = n → T₀.IsTree → genKMatchingNum T₀ k = genKVertexCoverNum T₀ k from
    h (Nat.card V) V T rfl hT
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W _ T₀ hcard hT₀
    by_cases hlt : Nat.card W < k
    · have hm : genKMatchingNum T₀ k = 0 := genKMatchingNum_eq_zero_of_card_lt T₀ hk hlt
      have hcov : IsGenKVertexCover T₀ k ∅ := by
        rw [isGenKVertexCover_def]
        intro S hS
        exfalso
        have hle := Set.ncard_le_ncard (Set.subset_univ S.verts) Set.finite_univ
        rw [hS.ncard_eq, Set.ncard_univ] at hle
        omega
      have hc : genKVertexCoverNum T₀ k ≤ 0 := by
        simpa [Set.ncard_empty] using genKVertexCoverNum_le_ncard Set.finite_empty hcov
      omega
    · have hkW : k ≤ Nat.card W := Nat.le_of_not_lt hlt
      obtain ⟨r⟩ := hT₀.connected.nonempty
      classical
      let := Fintype.ofFinite W
      let cand : Finset W := Finset.univ.filter fun u ↦ k ≤ (subtree T₀ r u).ncard
      have hr_mem : r ∈ cand := by
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ r, ?_⟩
        rw [subtree_root_eq_univ hT₀ r, Set.ncard_univ]
        exact hkW
      obtain ⟨v, hv_mem, hv_max⟩ :=
        cand.exists_max_image (fun u ↦ T₀.dist r u) ⟨r, hr_mem⟩
      have hv_ge : k ≤ (subtree T₀ r v).ncard := (Finset.mem_filter.mp hv_mem).2
      have hv_max' :
          ∀ u : W, k ≤ (subtree T₀ r u).ncard → T₀.dist r u ≤ T₀.dist r v :=
        fun u hu ↦ hv_max u (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩)
      let Sv : Set W := subtree T₀ r v
      let T' : SimpleGraph ↥Svᶜ := T₀.induce Svᶜ
      have hT'acyc : T'.IsAcyclic := hT₀.isAcyclic.induce Svᶜ
      have hcard_lt : Nat.card ↥Svᶜ < n := by
        have hv_in : v ∈ Sv := mem_subtree_self hT₀ r v
        have hSv_pos : 0 < Sv.ncard := (Set.nonempty_of_mem hv_in).ncard_pos (Set.toFinite Sv)
        have hsum : Sv.ncard + Svᶜ.ncard = Nat.card W := Set.ncard_add_ncard_compl Sv
        rw [Nat.card_coe_set_eq]
        omega
      have hT'_eq : genKMatchingNum T' k = genKVertexCoverNum T' k := by
        rw [genKMatchingNum_eq_sum_connectedComponent T' hk,
          genKVertexCoverNum_eq_sum_connectedComponent T' k]
        refine finsum_congr fun C ↦ ?_
        have hCconn : (T'.induce C.supp).Connected := C.connected_toSimpleGraph
        have hCacyc : (T'.induce C.supp).IsAcyclic := hT'acyc.induce C.supp
        have hCcard : Nat.card ↥C.supp < n := by
          have hle : C.supp.ncard ≤ Nat.card ↥Svᶜ := by
            rw [← Set.ncard_univ (α := ↥Svᶜ)]
            exact Set.ncard_le_ncard (Set.subset_univ C.supp) Set.finite_univ
          rw [Nat.card_coe_set_eq]
          omega
        exact ih (Nat.card ↥C.supp) hCcard (↥C.supp) (T'.induce C.supp) rfl ⟨hCconn, hCacyc⟩
      have hlow : genKMatchingNum T' k + 1 ≤ genKMatchingNum T₀ k := by
        have hkSv : k ≤ Nat.card ↥Sv := by
          rw [Nat.card_coe_set_eq]
          exact hv_ge
        obtain ⟨S₀, hS₀⟩ :=
          exists_isKTreeSubgraph_of_connected (T₀.induce Sv)
            (connected_induce_subtree hT₀ r v) hk hkSv
        let inclSv : T₀.induce Sv →g T₀ := (Embedding.induce Sv).toHom
        let S₀' : T₀.Subgraph := S₀.map inclSv
        have hS₀' : IsKTreeSubgraph T₀ k S₀' := hS₀.map inclSv Subtype.coe_injective
        obtain ⟨M', hM'fin, hM', hM'card⟩ := exists_isGenKMatching_ncard_eq T' hk
        let inclC : T' →g T₀ := (Embedding.induce Svᶜ).toHom
        let M_lift : Set T₀.Subgraph := Subgraph.map inclC '' M'
        let M : Set T₀.Subgraph := insert S₀' M_lift
        have hS₀'_sub : S₀'.verts ⊆ Sv := by
          rintro x ⟨y, _, rfl⟩
          exact y.2
        have hM_sub : ∀ S ∈ M_lift, S.verts ⊆ Svᶜ := by
          rintro _ ⟨S, _, rfl⟩ x ⟨y, _, rfl⟩
          exact y.2
        have hS₀'_not_mem : S₀' ∉ M_lift := by
          intro hmem
          obtain ⟨x, hx⟩ := hS₀'.nonempty
          exact (hM_sub S₀' hmem hx) (hS₀'_sub hx)
        have hinj : Set.InjOn (Subgraph.map inclC) M' := by
          intro S₁ h₁ S₂ h₂ heq
          by_contra hne
          have hv : (S₁.map inclC).verts = (S₂.map inclC).verts := congrArg Subgraph.verts heq
          obtain ⟨x, hx1⟩ := ((isGenKMatching_def T' k M').mp hM').1 S₁ h₁ |>.nonempty
          have hx1' : x.1 ∈ (S₁.map inclC).verts := ⟨x, hx1, rfl⟩
          rw [hv] at hx1'
          obtain ⟨y, hy2, hyx⟩ := hx1'
          have hxy : x = y := Subtype.ext hyx.symm
          exact (((isGenKMatching_def T' k M').mp hM').2 h₁ h₂ hne).le_bot
            ⟨hx1, hxy ▸ hy2⟩
        have hMfin : M.Finite := (hM'fin.image _).insert S₀'
        have hM : IsGenKMatching T₀ k M := by
          rw [isGenKMatching_def]
          refine ⟨?_, ?_⟩
          · intro S hS
            rcases Set.mem_insert_iff.mp hS with rfl | ⟨S', hS', rfl⟩
            · exact hS₀'
            · exact (((isGenKMatching_def T' k M').mp hM').1 S' hS').map inclC
                Subtype.coe_injective
          · intro S₁ h₁ S₂ h₂ hne
            rcases Set.mem_insert_iff.mp h₁ with rfl | ⟨S₁', h₁', rfl⟩ <;>
              rcases Set.mem_insert_iff.mp h₂ with rfl | ⟨S₂', h₂', rfl⟩
            · exact (hne rfl).elim
            · exact Set.disjoint_left.mpr fun x hx1 hx2 ↦
                hM_sub (S₂'.map inclC) ⟨S₂', h₂', rfl⟩ hx2 (hS₀'_sub hx1)
            · exact Set.disjoint_left.mpr fun x hx1 hx2 ↦
                hM_sub (S₁'.map inclC) ⟨S₁', h₁', rfl⟩ hx1 (hS₀'_sub hx2)
            · have hne' : S₁' ≠ S₂' := fun h ↦ hne (congrArg (Subgraph.map inclC) h)
              rw [Set.disjoint_left]
              rintro x ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, heqy⟩
              have heqy' : y₁ = y₂ := Subtype.ext heqy.symm
              exact (((isGenKMatching_def T' k M').mp hM').2 h₁' h₂' hne').le_bot
                ⟨hy₁, heqy' ▸ hy₂⟩
        have hMcard : M.ncard = M'.ncard + 1 := by
          rw [Set.ncard_insert_of_notMem hS₀'_not_mem (hM'fin.image _), hinj.ncard_image]
        calc
          genKMatchingNum T' k + 1 = M'.ncard + 1 := by rw [hM'card]
          _ = M.ncard := hMcard.symm
          _ ≤ genKMatchingNum T₀ k := hM.ncard_le_genKMatchingNum hk hMfin
      have hhigh : genKVertexCoverNum T₀ k ≤ genKVertexCoverNum T' k + 1 := by
        obtain ⟨X', hX'fin, hX', hX'card⟩ := exists_isGenKVertexCover_ncard_eq T' k
        let X : Set W := insert v (Subtype.val '' X')
        have hXfin : X.Finite := (hX'fin.image _).insert v
        have hXcov : IsGenKVertexCover T₀ k X := by
          rw [isGenKVertexCover_def]
          intro S hS
          by_contra hdisj
          rw [Set.not_nonempty_iff_eq_empty] at hdisj
          have hvS : v ∉ S.verts := fun hv_in ↦
            Set.eq_empty_iff_forall_notMem.mp hdisj v ⟨Set.mem_insert v _, hv_in⟩
          have hX'S : ∀ x ∈ X', x.1 ∉ S.verts := fun x hx hx_in ↦
            Set.eq_empty_iff_forall_notMem.mp hdisj x.1
              ⟨Set.mem_insert_of_mem v ⟨x, hx, rfl⟩, hx_in⟩
          obtain ⟨w₀, hw₀S⟩ := hS.nonempty
          by_cases hw₀_Sv : w₀ ∈ Sv
          · have hw₀v : w₀ ≠ v := fun heq ↦ hvS (heq ▸ hw₀S)
            obtain ⟨c, pc, hpc, hpen, hw₀c, hdist⟩ :=
              child_of_mem_subtree_ne hT₀ hw₀_Sv hw₀v
            have hc_lt : (subtree T₀ r c).ncard < k := by
              by_contra hge
              push Not at hge
              have hle := hv_max' c hge
              omega
            have hSsub : S.verts ⊆ subtree T₀ r c :=
              subgraph_verts_subset_subtree_child hT₀ hpc hpen hS.isTree.connected
                hvS hw₀S hw₀c
            have hle := Set.ncard_le_ncard hSsub (Set.toFinite _)
            rw [hS.ncard_eq] at hle
            omega
          · have hSsub : S.verts ⊆ Svᶜ :=
              subgraph_verts_disjoint_subtree hT₀ hS.isTree.connected hvS hw₀S hw₀_Sv
            have hS' := isKTreeSubgraph_pullSubgraph hS hSsub
            obtain ⟨x, hxX', hxS'⟩ :=
              (isGenKVertexCover_def T' k X').mp hX' (pullSubgraph Svᶜ S) hS'
            exact hX'S x hxX' hxS'
        have hXcard : X.ncard ≤ X'.ncard + 1 := by
          have h1 : X.ncard ≤ (Subtype.val '' X').ncard + 1 :=
            Set.ncard_insert_le v (Subtype.val '' X')
          rwa [Set.ncard_image_of_injective X' Subtype.coe_injective] at h1
        calc
          genKVertexCoverNum T₀ k ≤ X.ncard := genKVertexCoverNum_le_ncard hXfin hXcov
          _ ≤ X'.ncard + 1 := hXcard
          _ = genKVertexCoverNum T' k + 1 := by rw [hX'card]
      have hweak := genKMatchingNum_le_genKVertexCoverNum T₀ hk
      omega

/-- For any finite forest `F` and `k ≥ 1`, $\nu_k(F) = \tau_k(F)$. -/
theorem isAcyclic_genKMatchingNum_eq {V : Type*} [Finite V] (F : SimpleGraph V)
    (hF : F.IsAcyclic) {k : ℕ} (hk : 1 ≤ k) :
    genKMatchingNum F k = genKVertexCoverNum F k := by
  rw [genKMatchingNum_eq_sum_connectedComponent F hk,
    genKVertexCoverNum_eq_sum_connectedComponent F k]
  refine finsum_congr fun C ↦ ?_
  have hCconn : (F.induce C.supp).Connected := C.connected_toSimpleGraph
  exact isTree_genKMatchingNum_eq (F.induce C.supp) ⟨hCconn, hF.induce C.supp⟩ hk

/-- **Theorem 1.1**: Every finite forest belongs to $\mathcal{J}_k$ for every
integer $k \ge 2$. -/
theorem isAcyclic_inClassJ {V : Type*} [Finite V] {F : SimpleGraph V} (hF : F.IsAcyclic)
    {k : ℕ} (hk : 2 ≤ k) : InClassJ F k := by
  rw [inClassJ_def]
  intro S
  exact isAcyclic_genKMatchingNum_eq (F.induce S) (hF.induce S) (by omega)

/-! ### The $k$-Tree Insertion Lemma for Multigraphs (Lemma 2.1) -/

private lemma exists_last_step_of_isPath {V β : Type*} {T : Graph V β}
    {r v : V} (p : T.Walk r v) (hp : p.IsPath) (hvr : v ≠ r) :
    ∃ (u : V) (e : β) (q : T.Walk u r),
      T.IsLink e v u ∧ q.IsPath ∧ q.length + 1 = p.length := by
  have hrev : p.reverse.IsPath := (Graph.Walk.isPath_reverse _).mpr hp
  cases h : p.reverse with
  | nil => exact (hvr rfl).elim
  | @cons _ u _ e he q =>
    have hq : q.IsPath := ((Graph.Walk.isPath_cons e he q).mp (h ▸ hrev)).1
    have hlen : q.length + 1 = p.length := by
      have h1 : p.reverse.length = q.length + 1 := by rw [h, Graph.Walk.length_cons]
      simpa using h1.symm
    exact ⟨u, e, q, he, hq, hlen⟩

private lemma walk_reverse_length_eq_of_isTree {V β : Type*} {T : Graph V β} (hT : T.IsTree)
    {r u v : V} (hr : r ∈ V(T)) (hv : v ∈ V(T)) {p : T.Walk r v} (hp : p.IsPath)
    {q : T.Walk u r} (hq : q.IsPath) (huv : u = v) : q.length = p.length := by
  subst huv
  have hq' : q.reverse.IsPath := (Graph.Walk.isPath_reverse _).mpr hq
  have heq : q.reverse = p := (hT.existsUnique_isPath hr hv).unique hq' hp
  simpa using congrArg Graph.Walk.length heq

private lemma exists_inj_edge_of_connected_not_isForest {V β : Type*}
    {H : Graph V β} (hHconn : H.Connected) (hHcyc : ¬ H.IsForest) :
    ∃ f : V(H) → E(H), Function.Injective f ∧ ∀ v : V(H), H.Inc (f v).1 v.1 := by
  classical
  obtain ⟨T, hT⟩ := hHconn.exists_isSpanningTree
  have hne : T ≠ H := fun heq ↦ hHcyc (heq ▸ hT.isTree.isForest)
  have hneE : E(T) ≠ E(H) := fun hE ↦ hne (hT.isSpanningSubgraph.ext_of_edgeSet hE)
  have hex : ∃ e₀ ∈ E(H), e₀ ∉ E(T) := by
    by_contra hnot
    push Not at hnot
    exact hneE (Set.Subset.antisymm hT.le.edgeSet_mono hnot)
  obtain ⟨e₀, he₀H, he₀T⟩ := hex
  obtain ⟨r, y₀, hr_link⟩ := H.exists_isLink_of_mem_edgeSet he₀H
  have hrV : r ∈ V(H) := hr_link.left_mem
  have hrT : r ∈ V(T) := hT.vertexSet_eq.symm ▸ hrV
  have hpath : ∀ v : V(H), v.1 ≠ r → ∃ p : T.Walk r v.1, p.IsPath := fun v _ ↦
    (hT.isTree.connected.reachable hrT (hT.vertexSet_eq.symm ▸ v.2)).exists_isPath
  let p_of : ∀ v : V(H), v.1 ≠ r → T.Walk r v.1 := fun v hv ↦ (hpath v hv).choose
  have hp_of : ∀ v (hv : v.1 ≠ r), (p_of v hv).IsPath := fun v hv ↦ (hpath v hv).choose_spec
  have hstep : ∀ (v : V(H)) (hv : v.1 ≠ r), ∃ (u : V) (e : β) (q : T.Walk u r),
      T.IsLink e v.1 u ∧ q.IsPath ∧ q.length + 1 = (p_of v hv).length :=
    fun v hv ↦ exists_last_step_of_isPath (p_of v hv) (hp_of v hv) hv
  let u_of : ∀ (v : V(H)), v.1 ≠ r → V := fun v hv ↦ (hstep v hv).choose
  let e_of : ∀ (v : V(H)), v.1 ≠ r → β := fun v hv ↦ (hstep v hv).choose_spec.choose
  let q_of : ∀ (v : V(H)) (hv : v.1 ≠ r), T.Walk (u_of v hv) r :=
    fun v hv ↦ (hstep v hv).choose_spec.choose_spec.choose
  have hspec_of : ∀ (v : V(H)) (hv : v.1 ≠ r),
      T.IsLink (e_of v hv) v.1 (u_of v hv) ∧ (q_of v hv).IsPath ∧
        (q_of v hv).length + 1 = (p_of v hv).length :=
    fun v hv ↦ (hstep v hv).choose_spec.choose_spec.choose_spec
  let f : V(H) → E(H) := fun v ↦
    if hv : v.1 = r then ⟨e₀, he₀H⟩
    else ⟨e_of v hv, hT.le.edgeSet_mono (hspec_of v hv).1.edge_mem⟩
  refine ⟨f, ?_, ?_⟩
  · intro v₁ v₂ heq
    have heq' : (f v₁).1 = (f v₂).1 := congrArg Subtype.val heq
    dsimp only [f] at heq'
    split_ifs at heq' with h1 h2 h2
    · exact Subtype.ext (h1.trans h2.symm)
    · exfalso
      dsimp only at heq'
      exact he₀T (heq' ▸ (hspec_of v₂ h2).1.edge_mem)
    · exfalso
      dsimp only at heq'
      exact he₀T (heq'.symm ▸ (hspec_of v₁ h1).1.edge_mem)
    · dsimp only at heq'
      have he₁ : T.IsLink (e_of v₁ h1) v₁.1 (u_of v₁ h1) := (hspec_of v₁ h1).1
      have he₂ : T.IsLink (e_of v₁ h1) v₂.1 (u_of v₂ h2) := heq' ▸ (hspec_of v₂ h2).1
      rcases he₁.eq_and_eq_or_eq_and_eq he₂ with ⟨hv12, _⟩ | ⟨hvu1, hvu2⟩
      · exact Subtype.ext hv12
      · exfalso
        have hl1 : (q_of v₁ h1).length = (p_of v₂ h2).length :=
          walk_reverse_length_eq_of_isTree hT.isTree hrT (hT.vertexSet_eq.symm ▸ v₂.2)
            (hp_of v₂ h2) (hspec_of v₁ h1).2.1 hvu2
        have hl2 : (q_of v₂ h2).length = (p_of v₁ h1).length :=
          walk_reverse_length_eq_of_isTree hT.isTree hrT (hT.vertexSet_eq.symm ▸ v₁.2)
            (hp_of v₁ h1) (hspec_of v₂ h2).2.1 hvu1.symm
        have hlen1 := (hspec_of v₁ h1).2.2
        have hlen2 := (hspec_of v₂ h2).2.2
        omega
  · intro v
    dsimp only [f]
    split_ifs with hv
    · exact hv ▸ hr_link.inc_left
    · have he : T.IsLink (e_of v hv) v.1 (u_of v hv) := (hspec_of v hv).1
      exact Graph.IsLink.inc_left (Graph.IsLink.mono hT.le he)

private lemma disjoint_B_of_disjoint_VH {V β : Type*} [Finite V] {G : SimpleGraph V}
    {B : Set V} {k : ℕ} {H : Graph V β} (hk : 1 ≤ k)
    (hcomp : ∀ C : (G.induce (V(H))ᶜ).ConnectedComponent,
      (Subtype.val '' C.supp ∩ (B \ V(H))).Nonempty →
      genKMatchingNum ((G.induce (V(H))ᶜ).induce C.supp) k = 0)
    {S : G.Subgraph} (hS : IsKTreeSubgraph G k S) (hdisj : Disjoint S.verts V(H)) :
    Disjoint S.verts B := by
  rw [Set.disjoint_left]
  intro z hzS hzB
  have hz_not_VH : z ∉ V(H) := Set.disjoint_left.mp hdisj hzS
  have hSsub : S.verts ⊆ (V(H))ᶜ := fun x hx hxV ↦ hdisj.le_bot ⟨hx, hxV⟩
  let Gc : SimpleGraph ↥(V(H))ᶜ := G.induce (V(H))ᶜ
  let S' : Gc.Subgraph := pullSubgraph (V(H))ᶜ S
  have hS' : IsKTreeSubgraph Gc k S' := isKTreeSubgraph_pullSubgraph hS hSsub
  have hS'tree : S'.coe.IsTree := hS'.isTree
  let z' : ↥(V(H))ᶜ := ⟨z, hz_not_VH⟩
  let C : Gc.ConnectedComponent := Gc.connectedComponentMk z'
  have hS'subC : S'.verts ⊆ C.supp := by
    intro w hw
    have hreach : S'.coe.Reachable ⟨z', hzS⟩ ⟨w, hw⟩ :=
      hS'tree.connected ⟨z', hzS⟩ ⟨w, hw⟩
    have hreach' : Gc.Reachable z' w := hreach.map S'.hom
    rw [ConnectedComponent.mem_supp_iff]
    exact (ConnectedComponent.eq.mpr hreach').symm
  have hCne : (Subtype.val '' C.supp ∩ (B \ V(H))).Nonempty := by
    refine ⟨z, ⟨z', ?_, rfl⟩, hzB, hz_not_VH⟩
    exact hS'subC hzS
  let S'' : (Gc.induce C.supp).Subgraph := pullSubgraph C.supp S'
  have hS'' : IsKTreeSubgraph (Gc.induce C.supp) k S'' :=
    isKTreeSubgraph_pullSubgraph hS' hS'subC
  have hM : IsGenKMatching (Gc.induce C.supp) k {S''} := by
    rw [isGenKMatching_def]
    exact ⟨fun T hT ↦ hT ▸ hS'', Set.pairwise_singleton _ _⟩
  have h1 : 1 ≤ genKMatchingNum ((G.induce (V(H))ᶜ).induce C.supp) k := by
    rw [← Set.ncard_singleton S'']
    exact hM.ncard_le_genKMatchingNum hk (Set.finite_singleton S'')
  have h0 : genKMatchingNum ((G.induce (V(H))ᶜ).induce C.supp) k = 0 := hcomp C hCne
  omega

private lemma exists_tio_family {V β : Type*} [Finite V] {G : SimpleGraph V} {B : Set V}
    {k : ℕ} {H : Graph V β} (hk : 3 ≤ k) (hTio : IsTio G B k H)
    (hHconn : H.Connected) (hHcyc : ¬ H.IsForest) :
    ∃ A₀ : Set G.Subgraph,
      A₀.Finite ∧ IsGenKMatching G k A₀ ∧ A₀.ncard = V(H).ncard ∧
        ∀ S ∈ A₀, S.verts ⊆ B := by
  rcases (isTio_def G B k H).mp hTio with
    ⟨hVB, pieces, ep, att, hpieces_sub, hpieces_card, hpieces_conn, hpieces_disj,
      _, hlink, hatt_mem, _, hadj_VH, _, _⟩
  obtain ⟨f, hf_inj, hf_inc⟩ := exists_inj_edge_of_connected_not_isForest hHconn hHcyc
  have hex_tree : ∀ v : V(H), ∃ S : G.Subgraph,
      IsKTreeSubgraph G k S ∧ S.verts ⊆ insert v.1 (pieces (f v)) := by
    intro v
    let e := f v
    have hve : v.1 = (ep e).1 ∨ v.1 = (ep e).2 := by
      obtain ⟨w, hvw⟩ := hf_inc v
      rcases (hlink e).eq_and_eq_or_eq_and_eq hvw with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact Or.inl h1.symm
      · exact Or.inr h2.symm
    obtain ⟨a, ha_mem, hva⟩ : ∃ a ∈ pieces e, G.Adj v.1 a := by
      rcases hve with h1 | h2
      · refine ⟨(att e).1, (hatt_mem e).1, ?_⟩
        exact (hadj_VH e v.1 v.2 (att e).1 (hatt_mem e).1).mpr (Or.inl ⟨h1, rfl⟩)
      · refine ⟨(att e).2, (hatt_mem e).2, ?_⟩
        exact (hadj_VH e v.1 v.2 (att e).2 (hatt_mem e).2).mpr (Or.inr ⟨h2, rfl⟩)
    let Av : Set V := insert v.1 (pieces e)
    have hv_not : v.1 ∉ pieces e := fun h ↦ (hpieces_sub e h).2 v.2
    have hAv_card : Av.ncard = k := by
      rw [Set.ncard_insert_of_notMem hv_not (hpieces_card e).1, (hpieces_card e).2]
      omega
    have hAv_conn : (G.induce Av).Connected := by
      have hv_Av : v.1 ∈ Av := Set.mem_insert v.1 _
      have ha_Av : a ∈ Av := Set.mem_insert_of_mem v.1 ha_mem
      have hreach_v :
          ∀ w (hw : w ∈ Av), (G.induce Av).Reachable ⟨v.1, hv_Av⟩ ⟨w, hw⟩ := by
        intro w hw
        rcases Set.mem_insert_iff.mp hw with rfl | hw_p
        · exact Reachable.refl _
        · have hreach_p : (G.induce (pieces e)).Reachable ⟨a, ha_mem⟩ ⟨w, hw_p⟩ :=
            (hpieces_conn e) ⟨a, ha_mem⟩ ⟨w, hw_p⟩
          let incl_p : G.induce (pieces e) →g G.induce Av :=
            { toFun := fun x ↦ ⟨x.1, Set.mem_insert_of_mem v.1 x.2⟩
              map_rel' := fun h ↦ h }
          have hadj_va : (G.induce Av).Adj ⟨v.1, hv_Av⟩ ⟨a, ha_Av⟩ := hva
          exact hadj_va.reachable.trans (hreach_p.map incl_p)
      exact
        { preconnected := fun x y ↦ (hreach_v x.1 x.2).symm.trans (hreach_v y.1 y.2)
          nonempty := ⟨⟨v.1, hv_Av⟩⟩ }
    have hkAv : k ≤ Nat.card ↥Av := by
      rw [Nat.card_coe_set_eq, hAv_card]
    obtain ⟨Sv', hSv'⟩ :=
      exists_isKTreeSubgraph_of_connected (G.induce Av) hAv_conn (by omega) hkAv
    let incl : G.induce Av →g G := (Embedding.induce Av).toHom
    refine ⟨Sv'.map incl, hSv'.map incl Subtype.coe_injective, ?_⟩
    rintro x ⟨y, _, rfl⟩
    exact y.2
  choose S_of hS_of hS_sub using hex_tree
  let A₀ : Set G.Subgraph := Set.range S_of
  have hS_disj :
      Pairwise fun v₁ v₂ : V(H) ↦ Disjoint (S_of v₁).verts (S_of v₂).verts := by
    intro v₁ v₂ hne
    have hne1 : v₁.1 ≠ v₂.1 := fun h ↦ hne (Subtype.ext h)
    have hfe : f v₁ ≠ f v₂ := fun h ↦ hne (hf_inj h)
    have hp_disj := hpieces_disj hfe
    refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
    have h1 := hS_sub v₁ hx₁
    have h2 := hS_sub v₂ hx₂
    rcases Set.mem_insert_iff.mp h1 with rfl | hx_p1 <;>
      rcases Set.mem_insert_iff.mp h2 with h2eq | hx_p2
    · exact hne1 h2eq
    · exact (hpieces_sub (f v₂) hx_p2).2 v₁.2
    · exact (hpieces_sub (f v₁) (h2eq ▸ hx_p1)).2 v₂.2
    · exact hp_disj.le_bot ⟨hx_p1, hx_p2⟩
  have hS_inj : Function.Injective S_of := by
    intro v₁ v₂ heq
    by_contra hne
    obtain ⟨x, hx⟩ := (hS_of v₁).nonempty
    exact (hS_disj hne).le_bot ⟨hx, heq ▸ hx⟩
  refine ⟨A₀, Set.finite_range _, ?_, ?_, ?_⟩
  · rw [isGenKMatching_def]
    refine ⟨?_, ?_⟩
    · rintro _ ⟨v, rfl⟩
      exact hS_of v
    · rintro _ ⟨v₁, rfl⟩ _ ⟨v₂, rfl⟩ hne
      have hne' : v₁ ≠ v₂ := fun h ↦ hne (congrArg S_of h)
      exact hS_disj hne'
  · rw [Set.ncard_range_of_injective hS_inj, Nat.card_coe_set_eq]
  · rintro _ ⟨v, rfl⟩ x hx
    rcases Set.mem_insert_iff.mp (hS_sub v hx) with rfl | hxp
    · exact hVB v.2
    · exact (hpieces_sub (f v) hxp).1

/-- **Lemma 2.1(i)**: Under the hypotheses of $\mathrm{Tio}_k(H)$,
$\nu_k(G) = \nu_k(G - V(H)) + |V(H)|$. -/
theorem tio_genKMatchingNum_eq {V β : Type*} [Finite V] {G : SimpleGraph V} {B : Set V}
    {k : ℕ} {H : Graph V β} (hk : 3 ≤ k) (hTio : IsTio G B k H)
    (hHconn : H.Connected) (hHcyc : ¬ H.IsForest)
    (hcomp : ∀ C : (G.induce (V(H))ᶜ).ConnectedComponent,
      (Subtype.val '' C.supp ∩ (B \ V(H))).Nonempty →
      genKMatchingNum ((G.induce (V(H))ᶜ).induce C.supp) k = 0) :
    genKMatchingNum G k = genKMatchingNum (G.induce (V(H))ᶜ) k + V(H).ncard := by
  have hk1 : 1 ≤ k := by omega
  apply le_antisymm
  · obtain ⟨M, hMfin, hM, hMcard⟩ := exists_isGenKMatching_ncard_eq G hk1
    let M₁ : Set G.Subgraph := {S ∈ M | (S.verts ∩ V(H)).Nonempty}
    let M₂ : Set G.Subgraph := {S ∈ M | Disjoint S.verts V(H)}
    have hM1fin : M₁.Finite := hMfin.subset fun _ h ↦ h.1
    have hM2fin : M₂.Finite := hMfin.subset fun _ h ↦ h.1
    have hunion : M₁ ∪ M₂ = M := by
      ext S
      simp only [Set.mem_union, Set.mem_sep_iff, M₁, M₂]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        by_cases hne : (S.verts ∩ V(H)).Nonempty
        · exact Or.inl ⟨h, hne⟩
        · rw [Set.not_nonempty_iff_eq_empty, ← Set.disjoint_iff_inter_eq_empty] at hne
          exact Or.inr ⟨h, hne⟩
    have hdisjM : Disjoint M₁ M₂ := Set.disjoint_left.mpr fun S h₁ h₂ ↦ by
      obtain ⟨x, hxS, hxV⟩ := h₁.2
      exact h₂.2.le_bot ⟨hxS, hxV⟩
    have hM1_le : M₁.ncard ≤ V(H).ncard := by
      classical
      let := hM1fin.fintype
      let := (Set.toFinite V(H)).fintype
      have hhit : ∀ S : M₁, ∃ v : V(H), v.1 ∈ S.1.verts := fun S ↦ by
        obtain ⟨v, hvS, hvV⟩ := S.2.2
        exact ⟨⟨v, hvV⟩, hvS⟩
      choose g hg using hhit
      have hinj : Function.Injective g := by
        intro S₁ S₂ heq
        by_contra hne
        have hne' : S₁.1 ≠ S₂.1 := fun h ↦ hne (Subtype.ext h)
        have hd := ((isGenKMatching_def G k M).mp hM).2 S₁.2.1 S₂.2.1 hne'
        exact hd.le_bot ⟨hg S₁, heq ▸ hg S₂⟩
      calc
        M₁.ncard = Fintype.card M₁ := by
          rw [Set.ncard_eq_toFinset_card M₁ hM1fin, Set.Finite.card_toFinset]
        _ ≤ Fintype.card V(H) := Fintype.card_le_of_injective g hinj
        _ = V(H).ncard := by
          rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    have hM2_le : M₂.ncard ≤ genKMatchingNum (G.induce (V(H))ᶜ) k := by
      let toC : G.Subgraph → (G.induce (V(H))ᶜ).Subgraph := pullSubgraph (V(H))ᶜ
      let M₂' : Set (G.induce (V(H))ᶜ).Subgraph := toC '' M₂
      have hM2'fin : M₂'.Finite := hM2fin.image _
      have hinj : Set.InjOn toC M₂ := by
        intro S₁ h₁ S₂ h₂ heq
        by_contra hne
        have hv : (toC S₁).verts = (toC S₂).verts := congrArg Subgraph.verts heq
        have hS₁ := ((isGenKMatching_def G k M).mp hM).1 S₁ h₁.1
        obtain ⟨x, hx1⟩ := hS₁.nonempty
        have hxV : x ∉ V(H) := Set.disjoint_left.mp h₁.2 hx1
        have hx2 : (⟨x, hxV⟩ : ↥(V(H))ᶜ) ∈ (toC S₂).verts := hv ▸ hx1
        exact (((isGenKMatching_def G k M).mp hM).2 h₁.1 h₂.1 hne).le_bot ⟨hx1, hx2⟩
      have hM₂' : IsGenKMatching (G.induce (V(H))ᶜ) k M₂' := by
        rw [isGenKMatching_def]
        refine ⟨?_, ?_⟩
        · rintro _ ⟨S, hS, rfl⟩
          have hS_kt := ((isGenKMatching_def G k M).mp hM).1 S hS.1
          have hsub : S.verts ⊆ (V(H))ᶜ := fun x hx hxV ↦ hS.2.le_bot ⟨hx, hxV⟩
          exact isKTreeSubgraph_pullSubgraph hS_kt hsub
        · rintro _ ⟨S₁, h₁, rfl⟩ _ ⟨S₂, h₂, rfl⟩ hne
          have hne' : S₁ ≠ S₂ := fun h ↦ hne (congrArg toC h)
          rw [Set.disjoint_left]
          intro x hx₁ hx₂
          exact (((isGenKMatching_def G k M).mp hM).2 h₁.1 h₂.1 hne').le_bot ⟨hx₁, hx₂⟩
      calc
        M₂.ncard = M₂'.ncard := (hinj.ncard_image).symm
        _ ≤ genKMatchingNum (G.induce (V(H))ᶜ) k := hM₂'.ncard_le_genKMatchingNum hk1 hM2'fin
    calc
      genKMatchingNum G k = M.ncard := hMcard.symm
      _ = (M₁ ∪ M₂).ncard := by rw [hunion]
      _ = M₁.ncard + M₂.ncard := Set.ncard_union_eq hdisjM hM1fin hM2fin
      _ ≤ V(H).ncard + genKMatchingNum (G.induce (V(H))ᶜ) k := Nat.add_le_add hM1_le hM2_le
      _ = genKMatchingNum (G.induce (V(H))ᶜ) k + V(H).ncard := Nat.add_comm _ _
  · obtain ⟨A₀, hA₀fin, hA₀, hA₀card, hA₀sub⟩ :=
      exists_tio_family hk hTio hHconn hHcyc
    obtain ⟨M', hM'fin, hM', hM'card⟩ :=
      exists_isGenKMatching_ncard_eq (G.induce (V(H))ᶜ) hk1
    let incl : G.induce (V(H))ᶜ →g G := (Embedding.induce (V(H))ᶜ).toHom
    let M_lift : Set G.Subgraph := Subgraph.map incl '' M'
    have hMlift_fin : M_lift.Finite := hM'fin.image _
    have hinj : Set.InjOn (Subgraph.map incl) M' := by
      intro S₁ h₁ S₂ h₂ heq
      by_contra hne
      have hv : (S₁.map incl).verts = (S₂.map incl).verts := congrArg Subgraph.verts heq
      obtain ⟨x, hx1⟩ := (((isGenKMatching_def _ k M').mp hM').1 S₁ h₁).nonempty
      have hx1' : x.1 ∈ (S₁.map incl).verts := ⟨x, hx1, rfl⟩
      rw [hv] at hx1'
      obtain ⟨y, hy2, hyx⟩ := hx1'
      exact (((isGenKMatching_def _ k M').mp hM').2 h₁ h₂ hne).le_bot
        ⟨hx1, Subtype.ext hyx.symm ▸ hy2⟩
    have hMlift_disj_B : ∀ S ∈ M_lift, Disjoint S.verts B := by
      rintro _ ⟨S', hS', rfl⟩
      have hS_kt : IsKTreeSubgraph G k (S'.map incl) :=
        (((isGenKMatching_def _ k M').mp hM').1 S' hS').map incl Subtype.coe_injective
      have hdisj_VH : Disjoint (S'.map incl).verts V(H) := by
        rw [Set.disjoint_left]
        rintro x ⟨y, _, rfl⟩
        exact y.2
      exact disjoint_B_of_disjoint_VH hk1 hcomp hS_kt hdisj_VH
    have hdisj_sets : Disjoint M_lift A₀ := by
      rw [Set.disjoint_left]
      intro S hSM hSA
      obtain ⟨x, hx⟩ := (((isGenKMatching_def G k A₀).mp hA₀).1 S hSA).nonempty
      exact (hMlift_disj_B S hSM).le_bot ⟨hx, hA₀sub S hSA hx⟩
    let M : Set G.Subgraph := M_lift ∪ A₀
    have hMfin : M.Finite := hMlift_fin.union hA₀fin
    have hM : IsGenKMatching G k M := by
      rw [isGenKMatching_def]
      refine ⟨?_, ?_⟩
      · rintro S (⟨S', hS', rfl⟩ | hSA)
        · exact (((isGenKMatching_def _ k M').mp hM').1 S' hS').map incl Subtype.coe_injective
        · exact ((isGenKMatching_def G k A₀).mp hA₀).1 S hSA
      · intro S₁ h₁ S₂ h₂ hne
        rcases h₁ with ⟨S₁', h₁', rfl⟩ | h₁ <;>
          rcases h₂ with ⟨S₂', h₂', rfl⟩ | h₂
        · have hne' : S₁' ≠ S₂' := fun h ↦ hne (congrArg (Subgraph.map incl) h)
          rw [Set.disjoint_left]
          rintro x ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, heqy⟩
          exact (((isGenKMatching_def _ k M').mp hM').2 h₁' h₂' hne').le_bot
            ⟨hy₁, Subtype.ext heqy.symm ▸ hy₂⟩
        · exact (hMlift_disj_B _ ⟨S₁', h₁', rfl⟩).mono_right (hA₀sub S₂ h₂)
        · exact ((hMlift_disj_B _ ⟨S₂', h₂', rfl⟩).mono_right (hA₀sub S₁ h₁)).symm
        · exact ((isGenKMatching_def G k A₀).mp hA₀).2 h₁ h₂ hne
    calc
      genKMatchingNum (G.induce (V(H))ᶜ) k + V(H).ncard = M'.ncard + A₀.ncard := by
        rw [hM'card, hA₀card]
      _ = M_lift.ncard + A₀.ncard := by rw [hinj.ncard_image]
      _ = M.ncard := (Set.ncard_union_eq hdisj_sets hMlift_fin hA₀fin).symm
      _ ≤ genKMatchingNum G k := hM.ncard_le_genKMatchingNum hk1 hMfin

/-- **Lemma 2.1(ii)**: Under the hypotheses of $\mathrm{Tio}_k(H)$,
$\tau_k(G) = \tau_k(G - V(H)) + |V(H)|$. -/
theorem tio_genKVertexCoverNum_eq {V β : Type*} [Finite V] {G : SimpleGraph V} {B : Set V}
    {k : ℕ} {H : Graph V β} (hk : 3 ≤ k) (hTio : IsTio G B k H)
    (hHconn : H.Connected) (hHcyc : ¬ H.IsForest)
    (hcomp : ∀ C : (G.induce (V(H))ᶜ).ConnectedComponent,
      (Subtype.val '' C.supp ∩ (B \ V(H))).Nonempty →
      genKMatchingNum ((G.induce (V(H))ᶜ).induce C.supp) k = 0) :
    genKVertexCoverNum G k = genKVertexCoverNum (G.induce (V(H))ᶜ) k + V(H).ncard := by
  have hk1 : 1 ≤ k := by omega
  apply le_antisymm
  · obtain ⟨X', hX'fin, hX', hX'card⟩ :=
      exists_isGenKVertexCover_ncard_eq (G.induce (V(H))ᶜ) k
    let X : Set V := Subtype.val '' X' ∪ V(H)
    have hXfin : X.Finite := (hX'fin.image _).union (Set.toFinite _)
    have hX : IsGenKVertexCover G k X := by
      rw [isGenKVertexCover_def]
      intro S hS
      by_cases hhit : (S.verts ∩ V(H)).Nonempty
      · obtain ⟨v, hvS, hvV⟩ := hhit
        exact ⟨v, Set.mem_union_right _ hvV, hvS⟩
      · rw [Set.not_nonempty_iff_eq_empty, ← Set.disjoint_iff_inter_eq_empty] at hhit
        have hsub : S.verts ⊆ (V(H))ᶜ := fun x hx hxV ↦ hhit.le_bot ⟨hx, hxV⟩
        have hS' := isKTreeSubgraph_pullSubgraph hS hsub
        obtain ⟨w, hwX', hwS'⟩ :=
          (isGenKVertexCover_def _ k X').mp hX' (pullSubgraph (V(H))ᶜ S) hS'
        exact ⟨w.1, Set.mem_union_left _ ⟨w, hwX', rfl⟩, hwS'⟩
    have hXcard : X.ncard ≤ X'.ncard + V(H).ncard := by
      have h1 := Set.ncard_union_le (Subtype.val '' X') V(H)
      rwa [Set.ncard_image_of_injective X' Subtype.coe_injective] at h1
    calc
      genKVertexCoverNum G k ≤ X.ncard := genKVertexCoverNum_le_ncard hXfin hX
      _ ≤ X'.ncard + V(H).ncard := hXcard
      _ = genKVertexCoverNum (G.induce (V(H))ᶜ) k + V(H).ncard := by rw [hX'card]
  · obtain ⟨A₀, hA₀fin, hA₀, hA₀card, hA₀sub⟩ :=
      exists_tio_family hk hTio hHconn hHcyc
    obtain ⟨X, hXfin, hX, hXcard⟩ := exists_isGenKVertexCover_ncard_eq G k
    let XB : Set V := X ∩ B
    let Xout : Set V := X \ B
    have hXBfin : XB.Finite := hXfin.inter_of_left B
    have hXoutfin : Xout.Finite := hXfin.subset Set.sdiff_subset
    have hXB_ge : V(H).ncard ≤ XB.ncard := by
      classical
      let := hA₀fin.fintype
      let := hXBfin.fintype
      have hhit : ∀ S : A₀, ∃ x : XB, x.1 ∈ S.1.verts := fun S ↦ by
        have hS := ((isGenKMatching_def G k A₀).mp hA₀).1 S.1 S.2
        obtain ⟨x, hxX, hxS⟩ := (isGenKVertexCover_def G k X).mp hX S.1 hS
        exact ⟨⟨x, hxX, hA₀sub S.1 S.2 hxS⟩, hxS⟩
      choose g hg using hhit
      have hinj : Function.Injective g := by
        intro S₁ S₂ heq
        by_contra hne
        have hne' : S₁.1 ≠ S₂.1 := fun h ↦ hne (Subtype.ext h)
        have hd := ((isGenKMatching_def G k A₀).mp hA₀).2 S₁.2 S₂.2 hne'
        exact hd.le_bot ⟨hg S₁, heq ▸ hg S₂⟩
      calc
        V(H).ncard = A₀.ncard := hA₀card.symm
        _ = Fintype.card A₀ := by
          rw [Set.ncard_eq_toFinset_card A₀ hA₀fin, Set.Finite.card_toFinset]
        _ ≤ Fintype.card XB := Fintype.card_le_of_injective g hinj
        _ = XB.ncard := by rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    let X' : Set ↥(V(H))ᶜ := {w : ↥(V(H))ᶜ | w.1 ∈ Xout}
    have hX'fin : X'.Finite := Set.toFinite _
    have hX'cov : IsGenKVertexCover (G.induce (V(H))ᶜ) k X' := by
      rw [isGenKVertexCover_def]
      intro S' hS'
      let incl : G.induce (V(H))ᶜ →g G := (Embedding.induce (V(H))ᶜ).toHom
      let S : G.Subgraph := S'.map incl
      have hS : IsKTreeSubgraph G k S := hS'.map incl Subtype.coe_injective
      have hdisj_VH : Disjoint S.verts V(H) := by
        rw [Set.disjoint_left]
        rintro x ⟨y, _, rfl⟩
        exact y.2
      have hdisj_B : Disjoint S.verts B := disjoint_B_of_disjoint_VH hk1 hcomp hS hdisj_VH
      obtain ⟨z, hzX, hzS⟩ := (isGenKVertexCover_def G k X).mp hX S hS
      have hz_not_B : z ∉ B := fun hzB ↦ hdisj_B.le_bot ⟨hzS, hzB⟩
      obtain ⟨w, hwS', rfl⟩ := hzS
      exact ⟨w, ⟨hzX, hz_not_B⟩, hwS'⟩
    have hX'_le : genKVertexCoverNum (G.induce (V(H))ᶜ) k ≤ Xout.ncard := by
      have himg : Subtype.val '' X' ⊆ Xout := by
        rintro x ⟨w, hw, rfl⟩
        exact hw
      have hle := Set.ncard_le_ncard himg hXoutfin
      rw [Set.ncard_image_of_injective X' Subtype.coe_injective] at hle
      exact (genKVertexCoverNum_le_ncard hX'fin hX'cov).trans hle
    have hpart : XB ∪ Xout = X := Set.inter_union_sdiff X B
    have hdisjX : Disjoint XB Xout := Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2
    have hX_eq : XB.ncard + Xout.ncard = X.ncard := by
      rw [← Set.ncard_union_eq hdisjX hXBfin hXoutfin, hpart]
    calc
      genKVertexCoverNum (G.induce (V(H))ᶜ) k + V(H).ncard ≤ Xout.ncard + XB.ncard :=
        Nat.add_le_add hX'_le hXB_ge
      _ = X.ncard := by omega
      _ = genKVertexCoverNum G k := hXcard

end

end Papers.arxiv_2611_11207
