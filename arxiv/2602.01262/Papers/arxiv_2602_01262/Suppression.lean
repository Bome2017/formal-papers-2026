module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milan Bašić, "Trees with maximum
   $\sigma$-irregularity under a prescribed maximum degree 6", arXiv:2602.01262,
   https://arxiv.org/abs/2602.01262. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Caterpillar.Basic
public import Papers.arxiv_2602_01262.CoreTrees

import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith

/-!
# Leaf Neighbors and Vertex Suppression Operations

Structural graph-reduction, leaf-neighbor, and vertex-suppression (`suppressDegTwo`,
`suppressFourLeaves`) machinery for Subsection 4.2 of Milan Bašić,
*Trees with maximum $\sigma$-irregularity under a prescribed maximum degree 6*
(`arXiv:2602.01262`), proved under standard Lean axioms.

## Main declarations

* `ncard_leafNeighbors_eq_card_filter`, `Iso.ncard_leafNeighbors_eq`,
  `HasAtLeastFourLeafNeighbors`, `hasAtLeastFourLeafNeighbors_tt1Opt`,
  `hasAtLeastFourLeafNeighbors_of_degSix_le_three`: leaf-neighbor API over canonical
  `SimpleGraph.leafNeighbors` and automatic four-leaf bound when $n_6(T) \le 3$.
* `suppressDegTwo`, `suppressFourLeaves`: inverse suppression operations to
  `SimpleGraph.subdivideEdge` and `subdivideAndAttachFour`, preserving tree-ness and shifting
  `penalty`.
-/

public section

open scoped Finset Papers.arxiv_2602_01262
open SimpleGraph

namespace Papers.arxiv_2602_01262

/-! ### 1. Leaf Neighbors and `HasAtLeastFourLeafNeighbors` -/

section LeafNeighbors
variable {V W : Type*}

/-- On a finite decidable graph, `(G.leafNeighbors v).ncard` equals the cardinality of the
filtered finset of degree-`1` neighbors of `v`. -/
theorem ncard_leafNeighbors_eq_card_filter [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) :
    (G.leafNeighbors v).ncard = #((G.neighborFinset v).filter fun w ↦ G.degree w = 1) := by
  classical
  have hset : G.leafNeighbors v =
      ↑((G.neighborFinset v).filter fun w ↦ G.degree w = 1) := by
    ext w
    simp only [SimpleGraph.mem_leafNeighbors_iff, Finset.mem_coe, Finset.mem_filter,
      mem_neighborFinset, SimpleGraph.isLeaf_iff_degree_eq_one]
  rw [hset, Set.ncard_coe_finset]

/-- Graph isomorphisms preserve the number of leaf neighbors of each vertex. -/
theorem Iso.ncard_leafNeighbors_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (v : V) : (G.leafNeighbors v).ncard = (H.leafNeighbors (e v)).ncard := by
  rw [← e.image_leafNeighbors v, Set.ncard_image_of_injective _ e.injective]

/-- Every degree-$6$ vertex of `G` has at least $4$ leaf neighbors. -/
def HasAtLeastFourLeafNeighbors (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] : Prop :=
  ∀ v : V, G.degree v = 6 → 4 ≤ (G.leafNeighbors v).ncard

theorem hasAtLeastFourLeafNeighbors_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    HasAtLeastFourLeafNeighbors G =
      (∀ v : V, G.degree v = 6 → 4 ≤ (G.leafNeighbors v).ncard) := by rfl

@[simp]
theorem hasAtLeastFourLeafNeighbors_iff {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] :
    HasAtLeastFourLeafNeighbors G ↔ ∀ v : V, G.degree v = 6 → 4 ≤ (G.leafNeighbors v).ncard :=
  Iff.rfl

theorem Iso.hasAtLeastFourLeafNeighbors_iff [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    HasAtLeastFourLeafNeighbors G ↔ HasAtLeastFourLeafNeighbors H := by
  simp only [Papers.arxiv_2602_01262.hasAtLeastFourLeafNeighbors_iff]
  refine ⟨fun hG u hu ↦ ?_, fun hH v hv ↦ ?_⟩
  · have h := hG (e.symm u) (by rw [e.symm.degree_eq]; exact hu)
    rwa [Iso.ncard_leafNeighbors_eq e, e.apply_symm_apply] at h
  · have h := hH (e v) (by rw [e.degree_eq]; exact hv)
    rwa [← Iso.ncard_leafNeighbors_eq e] at h

/-- Every degree-$6$ vertex in $TT^1_{\mathrm{opt}}(k)$ has at least $4$ pendant neighbors. -/
theorem hasAtLeastFourLeafNeighbors_tt1Opt {k : ℕ} (hk : 1 ≤ k) :
    HasAtLeastFourLeafNeighbors (tt1Opt k) := by
  classical
  rintro (v | p) hz
  · have hv : v.1 % 2 = 1 := by rw [degree_tt1Opt_inl hk v] at hz; split_ifs at hz <;> omega
    have hc : tt1PendantCount k v = 4 := by
      rw [tt1PendantCount_apply, ite_eq_left_iff.mpr fun h ↦ absurd hv h]
    rw [ncard_leafNeighbors_eq_card_filter]
    let f : Fin (tt1PendantCount k v) →
        ((tt1Opt k).neighborFinset (Sum.inl v)).filter fun w ↦ (tt1Opt k).degree w = 1 :=
      fun i ↦ ⟨Sum.inr ⟨v, i⟩, Finset.mem_filter.mpr
        ⟨((tt1Opt k).mem_neighborFinset _ _).mpr
          (by rw [tt1Opt_def, attachPendants_adj_inl_inr]), degree_tt1Opt_inr k ⟨v, i⟩⟩⟩
    have hinj : Function.Injective f := fun _ _ h ↦ by
      injection congrArg Subtype.val h with h'; exact eq_of_heq (Sigma.ext_iff.mp h').2
    simpa only [Fintype.card_fin, hc, Fintype.card_coe] using Fintype.card_le_of_injective f hinj
  · rw [degree_tt1Opt_inr] at hz; omega

private lemma nonLeaf_branch_degSix {T : SimpleGraph V} [Fintype V] [DecidableRel T.Adj]
    (hT : IsMaxDegSixTree T) (hleaf : ∀ x y : V, T.Adj x y → T.degree x = 1 → T.degree y = 6)
    {v w : V} (hv : T.degree v = 6) (hvw : T.Adj v w) (hw : T.degree w ≠ 1) :
    ∃ u : V, u ≠ v ∧ T.degree u = 6 ∧ (T.deleteEdges {s(v, w)}).Reachable w u := by
  classical
  let G := T.deleteEdges {s(v, w)}
  have hbridge : ¬G.Reachable w v := fun hr ↦
    (isAcyclic_iff_forall_adj_isBridge.mp hT.isTree.isAcyclic hvw) hr.symm
  have h2le : 2 ≤ T.degree w := by have := (hT.degree_mem_Icc w).1; omega
  obtain ⟨y₀, hy₀⟩ := Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem ((T.mem_neighborFinset w v).mpr hvw.symm),
      card_neighborFinset_eq_degree]; omega)
  obtain ⟨hy₀_ne, hy₀_mem⟩ := Finset.mem_erase.mp hy₀
  have hwy₀ : G.Adj w y₀ := deleteEdges_adj.mpr
    ⟨(T.mem_neighborFinset w y₀).mp hy₀_mem, fun hs ↦ by
    rw [Set.mem_singleton_iff, Sym2.eq_iff] at hs
    rcases hs with ⟨h1, _⟩ | ⟨_, rfl⟩ <;> [exact hvw.ne h1.symm; exact hy₀_ne rfl]⟩
  let C : G.ConnectedComponent := G.connectedComponentMk w
  have hwC : w ∈ C := rfl
  have hnt : Nontrivial C := ⟨⟨w, hwC⟩, ⟨y₀, C.mem_supp_of_adj_mem_supp hwC hwy₀⟩,
    fun h ↦ hwy₀.ne (congrArg Subtype.val h)⟩
  have hCtree := (hT.isTree.isAcyclic.anti (deleteEdges_le _)).isTree_connectedComponent C
  obtain ⟨a, b, hab, ha, hb⟩ := hCtree.exists_ne_and_degree_eq_one
  obtain ⟨ℓ, hℓC, hℓw, hℓdegC⟩ :
      ∃ ℓ : V, ∃ hℓ : ℓ ∈ C, ℓ ≠ w ∧ C.toSimpleGraph.degree ⟨ℓ, hℓ⟩ = 1 :=
    if haw : a.1 = w then ⟨b.1, b.2, fun hbw ↦ hab (Subtype.ext (haw.trans hbw.symm)), hb⟩
    else ⟨a.1, a.2, haw, ha⟩
  have hℓv : ℓ ≠ v := fun h ↦ hbridge (C.reachable_of_mem_supp hwC (h ▸ hℓC))
  have hadj_G : ∀ y, T.Adj ℓ y → G.Adj ℓ y := fun y hadj ↦ deleteEdges_adj.mpr ⟨hadj, fun hs ↦ by
    rw [Set.mem_singleton_iff, Sym2.eq_iff] at hs
    rcases hs with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact hℓv h1; exact hℓw h1]⟩
  have hℓdeg : T.degree ℓ = 1 := by
    rw [← hℓdegC, ← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun y hy ↦ ⟨y, C.mem_supp_of_adj_mem_supp hℓC
        (hadj_G y ((T.mem_neighborFinset ℓ y).mp hy))⟩)
      (fun y hy ↦ (C.toSimpleGraph.mem_neighborFinset ⟨ℓ, hℓC⟩ _).mpr
        (hadj_G y ((T.mem_neighborFinset ℓ y).mp hy)))
      (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun ⟨y, hyC⟩ hy ↦ ⟨y, (T.mem_neighborFinset ℓ y).mpr
        ((C.toSimpleGraph.mem_neighborFinset ⟨ℓ, hℓC⟩ ⟨y, hyC⟩).mp hy).1, rfl⟩)
  obtain ⟨u, hℓu, _⟩ := degree_eq_one_iff_existsUnique_adj.mp hℓdeg
  have hwu : G.Reachable w u := (C.reachable_of_mem_supp hwC hℓC).trans (hadj_G u hℓu).reachable
  exact ⟨u, fun huv ↦ hbridge (huv ▸ hwu), hleaf ℓ u hℓu hℓdeg, hwu⟩

/-- If $T \in \mathcal{T}_n^{(6)}$ satisfies $n_6(T) \le 3$ and every leaf is adjacent to a
degree-$6$ vertex, then every degree-$6$ vertex of $T$ has at least $4$ leaf neighbors. -/
theorem hasAtLeastFourLeafNeighbors_of_degSix_le_three {T : SimpleGraph V} [Fintype V]
    [DecidableRel T.Adj] (hT : IsMaxDegSixTree T) (hn6 : T.degreeCount 6 ≤ 3)
    (hleaf : ∀ x y : V, T.Adj x y → T.degree x = 1 → T.degree y = 6) :
    HasAtLeastFourLeafNeighbors T := by
  classical
  intro v hv
  let nonLeaf : Finset V := (T.neighborFinset v).filter fun w ↦ T.degree w ≠ 1
  have hpart : (T.leafNeighbors v).ncard + #nonLeaf = 6 := by
    rw [ncard_leafNeighbors_eq_card_filter, Finset.card_filter_add_card_filter_not,
      card_neighborFinset_eq_degree, hv]
  suffices hle : #nonLeaf ≤ 2 by omega
  let hubs : Finset V := (Finset.univ.filter fun u : V ↦ T.degree u = 6).erase v
  have hhubs_card : #hubs ≤ 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩),
      ← SimpleGraph.degreeCount_def]; omega
  have hex : ∀ w : nonLeaf, ∃ u : hubs, (T.deleteEdges {s(v, w.1)}).Reachable w.1 u.1 := by
    rintro ⟨w, hw⟩; rw [Finset.mem_filter, mem_neighborFinset] at hw
    obtain ⟨u, huv, hu6, hwu⟩ := nonLeaf_branch_degSix hT hleaf hv hw.1 hw.2
    exact ⟨⟨u, Finset.mem_erase.mpr ⟨huv, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu6⟩⟩⟩, hwu⟩
  choose f hf using hex
  have path_from_v : ∀ {w u : V}, T.Adj v w →
      (T.deleteEdges {s(v, w)}).Reachable w u → ∃ p : T.Path v u, p.1.snd = w := by
    intro w u hvw hr
    have hnv : ¬(T.deleteEdges {s(v, w)}).Reachable w v := fun hr' ↦
      (isAcyclic_iff_forall_adj_isBridge.mp hT.isTree.isAcyclic hvw) hr'.symm
    obtain ⟨q, hq⟩ := hr.exists_isPath
    have hvs : v ∉ q.support := fun hvq ↦ hnv ⟨q.takeUntil v hvq⟩
    let q' := q.map (Hom.ofLE (deleteEdges_le _))
    exact ⟨⟨Walk.cons hvw q', (Walk.cons_isPath_iff _ _).mpr
      ⟨hq.map (fun _ _ h ↦ h), by simpa [q', Walk.support_map] using hvs⟩⟩, by simp⟩
  have hinj : Function.Injective f := fun w₁ w₂ heq ↦ by
    obtain ⟨p₁, hp₁⟩ := path_from_v
      ((T.mem_neighborFinset v w₁.1).mp (Finset.mem_filter.mp w₁.2).1) (hf w₁)
    obtain ⟨p₂, hp₂⟩ := path_from_v
      ((T.mem_neighborFinset v w₂.1).mp (Finset.mem_filter.mp w₂.2).1)
      (congrArg Subtype.val heq ▸ hf w₂)
    exact Subtype.ext (by
      rw [← hp₁, ← hp₂, (hT.isTree.existsUnique_path v (f w₁).1).unique p₁.2 p₂.2])
  have hle_coe := Fintype.card_le_of_injective f hinj
  simp only [Fintype.card_coe] at hle_coe; exact hle_coe.trans hhubs_card

end LeafNeighbors

/-! ### 2. Vertex Suppression Operations (`suppressDegTwo` and `suppressFourLeaves`) -/

section Suppression
variable {V : Type*}

private theorem not_adj_neighbors_of_isTree {G : SimpleGraph V} (hG : G.IsTree) {s u v : V}
    (hsu : G.Adj s u) (hsv : G.Adj s v) (huv : u ≠ v) : ¬G.Adj u v := fun hadj ↦ by
  have hp₁ : (Walk.cons hsu Walk.nil).IsPath := by simp [hsu.ne]
  have hp₂ : (Walk.cons hsv (Walk.cons hadj.symm Walk.nil)).IsPath := by
    simp [hsv.ne, huv.symm, hsu.ne]
  simpa using congrArg Walk.length ((hG.existsUnique_path s u).unique hp₁ hp₂)

private theorem connected_of_connected_subdivideEdge {B : SimpleGraph V} {u v : V}
    (hadj : B.Adj u v) (hc : (B.subdivideEdge s(u, v)).Connected) : B.Connected := by
  have : Nonempty V := ⟨u⟩
  refine Connected.mk fun a b ↦
    reach_map (Sum.elim id fun _ ↦ u) ?_ (hc (Sum.inl a) (Sum.inl b)).some
  rintro (x | ⟨⟩) (y | ⟨⟩) h
  · exact ((SimpleGraph.subdivideEdge_adj_inl_inl B s(u, v) x y).mp h).1.reachable
  · rw [SimpleGraph.subdivideEdge_adj_inl_inr, Sym2.mem_iff] at h
    rcases h with rfl | rfl <;> [rfl; exact hadj.symm.reachable]
  · rw [SimpleGraph.subdivideEdge_adj_inr_inl, Sym2.mem_iff] at h
    rcases h with rfl | rfl <;> [rfl; exact hadj.reachable]
  · exact ((SimpleGraph.subdivideEdge_adj_inr_inr B s(u, v) () ()) h).elim

private theorem connected_subdivideEdge_of_subdivideAndAttachFour {B : SimpleGraph V} {u v : V}
    (hc : (subdivideAndAttachFour B u v).Connected) : (B.subdivideEdge s(u, v)).Connected := by
  have : Nonempty (V ⊕ Unit) := ⟨Sum.inr ()⟩
  refine Connected.mk fun a b ↦
    reach_map (Sum.elim id fun _ ↦ Sum.inr ()) ?_ (hc (Sum.inl a) (Sum.inl b)).some
  rintro (x | p) (y | q) h
  · exact ((subdivideAndAttachFour_adj_inl_inl B u v x y).mp h).reachable
  · simp [(subdivideAndAttachFour_adj_inl_inr B u v x q).mp h]
  · simp [(subdivideAndAttachFour_adj_inr_inl B u v p y).mp h]
  · exact ((subdivideAndAttachFour_adj_inr_inr B u v p q).mp h).elim

private lemma suppress_inl_inl_iff {G : SimpleGraph V} {u v x y : V}
    (hnuv : ¬G.Adj u v) :
    ((G.Adj x y ∨ (u ≠ v ∧ ((x = u ∧ y = v) ∨ (x = v ∧ y = u)))) ∧
      ¬((x = u ∧ y = v) ∨ (x = v ∧ y = u))) ↔ G.Adj x y :=
  ⟨fun ⟨h, hne⟩ ↦ h.elim id fun ⟨_, h'⟩ ↦ False.elim (hne h'),
   fun hadj ↦ ⟨Or.inl hadj, fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ hnuv (h1 ▸ h2 ▸ hadj))
     (fun ⟨h1, h2⟩ ↦ hnuv (h2 ▸ h1 ▸ hadj.symm))⟩⟩

private lemma isTree_suppress [Fintype V] {P : V → Prop} [DecidablePred P]
    {G : SimpleGraph V} [DecidableRel G.Adj] {H : SimpleGraph {x : V // P x}} [DecidableRel H.Adj]
    (hG : G.IsTree) (hconn : H.Connected) (hdeg : ∀ x : {x : V // P x}, H.degree x = G.degree x.1)
    (hcomp : ∑ x : {x : V // ¬P x}, G.degree x.1 = 2 * Fintype.card {x : V // ¬P x}) :
    H.IsTree := by
  refine isTree_of_conn_deg hconn ?_
  have hsum : ∑ x : {x : V // P x}, H.degree x + ∑ x : {x : V // ¬P x}, G.degree x.1 =
      ∑ x : V, G.degree x := by
    simp_rw [hdeg]; exact Fintype.sum_subtype_add_sum_subtype P (fun x : V ↦ G.degree x)
  have hcardV : Fintype.card V = Fintype.card {x : V // P x} + Fintype.card {x : V // ¬P x} := by
    simp only [Fintype.card_subtype]
    rw [Finset.card_filter_add_card_filter_not, Finset.card_univ]
  have hGdeg := G.sum_degrees_eq_twice_card_edges; have hGcard := hG.card_edgeFinset
  have hne : Nonempty V := hG.connected.nonempty; have hpos := Fintype.card_pos (α := V)
  omega

private lemma isMaxDegSixTree_suppress [Fintype V] {P : V → Prop} [DecidablePred P]
    {G : SimpleGraph V} [DecidableRel G.Adj] {H : SimpleGraph {x : V // P x}} [DecidableRel H.Adj]
    (hG : IsMaxDegSixTree G) (hH : H.IsTree)
    (hdeg : ∀ x : {x : V // P x}, H.degree x = G.degree x.1)
    (hex : ∃ z : V, P z ∧ G.degree z = 6) : IsMaxDegSixTree H :=
  let ⟨z, hzP, hz6⟩ := hex
  isMaxDegSixTree_mk hH (fun x ↦ by rw [hdeg]; exact (hG.degree_mem_Icc x.1).2)
    ⟨⟨z, hzP⟩, by rw [hdeg, hz6]⟩

private lemma hasAtLeastFourLeafNeighbors_suppress [Fintype V] {P : V → Prop} [DecidablePred P]
    {G : SimpleGraph V} [DecidableRel G.Adj] {H : SimpleGraph {x : V // P x}} [DecidableRel H.Adj]
    (hH_adj : ∀ a b : {x : V // P x}, G.Adj a.1 b.1 → H.Adj a b)
    (hdeg : ∀ x : {x : V // P x}, H.degree x = G.degree x.1)
    (hmem : ∀ x : {x : V // P x}, G.degree x.1 = 6 → ∀ y ∈ G.leafNeighbors x.1, P y)
    (hL : HasAtLeastFourLeafNeighbors G) : HasAtLeastFourLeafNeighbors H := by
  classical
  intro x hx
  rw [hdeg] at hx
  rw [ncard_leafNeighbors_eq_card_filter]
  let Gf := (G.neighborFinset x.1).filter fun w ↦ G.degree w = 1
  have hGcard : #Gf = (G.leafNeighbors x.1).ncard := (ncard_leafNeighbors_eq_card_filter G x.1).symm
  let f : Gf → (H.neighborFinset x).filter fun w ↦ H.degree w = 1 := fun ⟨y, hy⟩ ↦ by
    have hy' := Finset.mem_filter.mp hy
    have hxy := (G.mem_neighborFinset x.1 y).mp hy'.1
    have hPy := hmem x hx y (SimpleGraph.mem_leafNeighbors_iff.mpr
      ⟨hxy, SimpleGraph.isLeaf_iff_degree_eq_one.mpr hy'.2⟩)
    exact ⟨⟨y, hPy⟩, Finset.mem_filter.mpr
      ⟨(H.mem_neighborFinset x ⟨y, hPy⟩).mpr (hH_adj x _ hxy), by rw [hdeg]; exact hy'.2⟩⟩
  have hinj : Function.Injective f := fun _ _ h ↦
    Subtype.ext (congrArg (Subtype.val ∘ Subtype.val) h)
  have hle := Fintype.card_le_of_injective f hinj
  simp only [Fintype.card_coe] at hle
  have h4 : 4 ≤ (G.leafNeighbors x.1).ncard := hL x.1 hx
  omega

/-- Suppress a degree-$2$ vertex `s` with neighbors `u` and `v`, removing `s` and adding `{u, v}`
when `u ≠ v`. -/
def suppressDegTwo (G : SimpleGraph V) (s u v : V) : SimpleGraph {x : V // x ≠ s} where
  Adj a b := G.Adj a.1 b.1 ∨ (u ≠ v ∧ ((a.1 = u ∧ b.1 = v) ∨ (a.1 = v ∧ b.1 = u)))
  symm := ⟨fun _ _ h ↦ h.elim (fun h ↦ Or.inl h.symm) fun ⟨hn, h'⟩ ↦
    Or.inr ⟨hn, h'.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩)⟩⟩
  loopless := ⟨fun _ h ↦ h.elim (G.loopless.irrefl _) fun ⟨hn, h'⟩ ↦
    h'.elim (fun ⟨rfl, h2⟩ ↦ hn h2) (fun ⟨rfl, h2⟩ ↦ hn h2.symm)⟩

theorem suppressDegTwo_def (G : SimpleGraph V) (s u v : V) :
    (suppressDegTwo G s u v).Adj = fun a b ↦
      G.Adj a.1 b.1 ∨ (u ≠ v ∧ ((a.1 = u ∧ b.1 = v) ∨ (a.1 = v ∧ b.1 = u))) := by rfl

@[simp]
theorem suppressDegTwo_adj (G : SimpleGraph V) (s u v : V) (a b : {x : V // x ≠ s}) :
    (suppressDegTwo G s u v).Adj a b ↔
      G.Adj a.1 b.1 ∨ (u ≠ v ∧ ((a.1 = u ∧ b.1 = v) ∨ (a.1 = v ∧ b.1 = u))) := by rfl

theorem suppressDegTwo_adj_iff (G : SimpleGraph V) (s : V) {u v : V} (huv : u ≠ v)
    (a b : {x : V // x ≠ s}) :
    (suppressDegTwo G s u v).Adj a b ↔
      G.Adj a.1 b.1 ∨ (a.1 = u ∧ b.1 = v) ∨ (a.1 = v ∧ b.1 = u) := by simp [huv]

theorem suppressDegTwo_adj_endpoints (G : SimpleGraph V) (s : V) {u v : V} (huv : u ≠ v)
    (hu : u ≠ s) (hv : v ≠ s) :
    (suppressDegTwo G s u v).Adj ⟨u, hu⟩ ⟨v, hv⟩ :=
  (suppressDegTwo_adj G s u v _ _).mpr (Or.inr ⟨huv, Or.inl ⟨rfl, rfl⟩⟩)

instance instDecidableRelSuppressDegTwo [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (s u v : V) : DecidableRel (suppressDegTwo G s u v).Adj := fun a b ↦
  decidable_of_iff' _ (suppressDegTwo_adj G s u v a b)

private lemma degTwo_hus [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {s u v : V} (hs : G.neighborFinset s = {u, v}) : u ≠ s :=
  (G.ne_of_adj ((G.mem_neighborFinset s u).mp (hs ▸ Finset.mem_insert_self u {v}))).symm

private lemma degTwo_hvs [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {s u v : V} (hs : G.neighborFinset s = {u, v}) : v ≠ s :=
  (G.ne_of_adj ((G.mem_neighborFinset s v).mp
    (hs ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v)))).symm

private def isoSubdivideEdgeSuppressDegTwo [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsTree) {s u v : V}
    (hs : G.neighborFinset s = {u, v}) (huv : u ≠ v) :
    G ≃g (suppressDegTwo G s u v).subdivideEdge
      s(⟨u, degTwo_hus hs⟩, ⟨v, degTwo_hvs hs⟩) :=
  have hsu : G.Adj s u := (G.mem_neighborFinset s u).mp (hs ▸ Finset.mem_insert_self u {v})
  have hsv : G.Adj s v :=
    (G.mem_neighborFinset s v).mp (hs ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
  have hnuv : ¬G.Adj u v := not_adj_neighbors_of_isTree hG hsu hsv huv
  { toFun := fun x ↦ if hx : x = s then Sum.inr () else Sum.inl ⟨x, hx⟩
    invFun := fun | Sum.inr () => s | Sum.inl a => a.1
    left_inv := fun x ↦ by by_cases hx : x = s <;> simp [hx]
    right_inv := by rintro (⟨a, ha⟩ | ⟨⟩) <;> simp [*]
    map_rel_iff' := fun {x y} ↦ by
      have hsn : ∀ w, G.Adj s w ↔ w = u ∨ w = v := fun w ↦ by
        rw [← G.mem_neighborFinset, hs]; simp
      have hns : ∀ w, G.Adj w s ↔ w = u ∨ w = v := fun w ↦ by rw [G.adj_comm, hsn]
      by_cases hx : x = s <;> by_cases hy : y = s
      · subst hx hy; simp
      · subst hx; simp [hy, hsn, Subtype.ext_iff, SimpleGraph.subdivideEdge_adj_inr_inl]
      · subst hy; simp [hx, hns, Subtype.ext_iff, SimpleGraph.subdivideEdge_adj_inl_inr]
      · simp only [Equiv.coe_fn_mk, hx, ↓reduceDIte, hy, SimpleGraph.subdivideEdge_adj_inl_inl,
          suppressDegTwo_adj, ne_eq, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk,
          Subtype.ext_iff]
        exact suppress_inl_inl_iff hnuv }

theorem iso_subdivideEdge_suppressDegTwo [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsTree) {s u v : V}
    (hs : G.neighborFinset s = {u, v}) (huv : u ≠ v) :
    Nonempty (G ≃g (suppressDegTwo G s u v).subdivideEdge
      s(⟨u, (G.ne_of_adj ((G.mem_neighborFinset s u).mp
          (hs ▸ Finset.mem_insert_self u {v}))).symm⟩,
        ⟨v, (G.ne_of_adj ((G.mem_neighborFinset s v).mp
          (hs ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v)))).symm⟩)) :=
  ⟨isoSubdivideEdgeSuppressDegTwo hG hs huv⟩

theorem degree_suppressDegTwo [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsTree) {s u v : V}
    (hs : G.neighborFinset s = {u, v}) (huv : u ≠ v) (x : {x : V // x ≠ s}) :
    (suppressDegTwo G s u v).degree x = G.degree x.1 := by
  classical
  let e := isoSubdivideEdgeSuppressDegTwo hG hs huv
  have hadj := suppressDegTwo_adj_endpoints G s huv (degTwo_hus hs) (degTwo_hvs hs)
  have he : e x.1 = Sum.inl x := by simp [e, isoSubdivideEdgeSuppressDegTwo, x.2]
  have hdeg := e.degree_eq x.1
  rw [← degree_subdivideEdge_inl hadj x, ← hdeg, he]

theorem isTree_suppressDegTwo [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsTree) {s u v : V}
    (hs : G.neighborFinset s = {u, v}) (huv : u ≠ v) :
    (suppressDegTwo G s u v).IsTree := by
  let e := isoSubdivideEdgeSuppressDegTwo hG hs huv
  have hadj := suppressDegTwo_adj_endpoints G s huv (degTwo_hus hs) (degTwo_hvs hs)
  have hconn := connected_of_connected_subdivideEdge hadj (e.connected_iff.mp hG.connected)
  have hds : G.degree s = 2 := by rw [← card_neighborFinset_eq_degree, hs, Finset.card_pair huv]
  refine isTree_suppress hG hconn (degree_suppressDegTwo hG hs huv) ?_
  have hc1 : Fintype.card {x : V // ¬x ≠ s} = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨⟨s, not_not.mpr rfl⟩, fun y ↦ Subtype.ext (not_not.mp y.2)⟩
  have hs1 : ∑ x : {x : V // ¬x ≠ s}, G.degree x.1 = G.degree s :=
    Fintype.sum_eq_single ⟨s, not_not.mpr rfl⟩ fun y hy ↦ (hy (Subtype.ext (not_not.mp y.2))).elim
  rw [hc1, hs1, hds]

theorem isMaxDegSixTree_suppressDegTwo [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsMaxDegSixTree G) {s u v : V}
    (hs : G.neighborFinset s = {u, v}) (huv : u ≠ v) :
    IsMaxDegSixTree (suppressDegTwo G s u v) := by
  have hne : Nonempty V := ⟨s⟩
  obtain ⟨w, hw⟩ := G.exists_maximal_degree_vertex; rw [hG.maxDegree_eq] at hw
  have hds : G.degree s = 2 := by rw [← card_neighborFinset_eq_degree, hs, Finset.card_pair huv]
  exact isMaxDegSixTree_suppress hG (isTree_suppressDegTwo hG.isTree hs huv)
    (degree_suppressDegTwo hG.isTree hs huv) ⟨w, fun h ↦ by rw [h, hds] at hw; omega, hw.symm⟩

theorem hasAtLeastFourLeafNeighbors_suppressDegTwo [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsTree) {s u v : V}
    (hs : G.neighborFinset s = {u, v}) (huv : u ≠ v) (hL : HasAtLeastFourLeafNeighbors G) :
    HasAtLeastFourLeafNeighbors (suppressDegTwo G s u v) := by
  have hds : G.degree s = 2 := by rw [← card_neighborFinset_eq_degree, hs, Finset.card_pair huv]
  exact hasAtLeastFourLeafNeighbors_suppress (fun _ _ h ↦ Or.inl h)
    (degree_suppressDegTwo hG hs huv)
    (fun _ _ y hy hys ↦ by
      rw [SimpleGraph.mem_leafNeighbors_iff, SimpleGraph.isLeaf_iff_degree_eq_one, hys, hds] at hy
      omega) hL

theorem penalty_suppressDegTwo [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsMaxDegSixTree G) {s u v : V}
    (hs : G.neighborFinset s = {u, v}) (huv : u ≠ v)
    (hdeg : (G.degree u = 2 ∧ G.degree v = 6) ∨ (G.degree u = 6 ∧ G.degree v = 2)) :
    penalty (suppressDegTwo G s u v) = penalty G - 22 := by
  let e := isoSubdivideEdgeSuppressDegTwo hG.isTree hs huv
  have hadj := suppressDegTwo_adj_endpoints G s huv (degTwo_hus hs) (degTwo_hvs hs)
  have hpen := penalty_subdivideEdge_of_deg_two_six (isMaxDegSixTree_suppressDegTwo hG hs huv)
    hadj (by simpa only [degree_suppressDegTwo hG.isTree hs huv] using hdeg)
  rw [← Iso.penalty_eq e] at hpen; linarith

/-- Suppress a degree-$6$ vertex `s` together with four pendant neighbors `L`, joining its two
remaining neighbors `u` and `v` when `u ≠ v`. -/
def suppressFourLeaves (G : SimpleGraph V) (s : V) (L : Finset V) (u v : V) :
    SimpleGraph {x : V // x ≠ s ∧ x ∉ L} where
  Adj a b := G.Adj a.1 b.1 ∨ (u ≠ v ∧ ((a.1 = u ∧ b.1 = v) ∨ (a.1 = v ∧ b.1 = u)))
  symm := ⟨fun _ _ h ↦ h.elim (fun h ↦ Or.inl h.symm) fun ⟨hn, h'⟩ ↦
    Or.inr ⟨hn, h'.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩)⟩⟩
  loopless := ⟨fun _ h ↦ h.elim (G.loopless.irrefl _) fun ⟨hn, h'⟩ ↦
    h'.elim (fun ⟨rfl, h2⟩ ↦ hn h2) (fun ⟨rfl, h2⟩ ↦ hn h2.symm)⟩

theorem suppressFourLeaves_def (G : SimpleGraph V) (s : V) (L : Finset V) (u v : V) :
    (suppressFourLeaves G s L u v).Adj = fun a b ↦
      G.Adj a.1 b.1 ∨ (u ≠ v ∧ ((a.1 = u ∧ b.1 = v) ∨ (a.1 = v ∧ b.1 = u))) := by rfl

@[simp]
theorem suppressFourLeaves_adj (G : SimpleGraph V) (s : V) (L : Finset V) (u v : V)
    (a b : {x : V // x ≠ s ∧ x ∉ L}) :
    (suppressFourLeaves G s L u v).Adj a b ↔
      G.Adj a.1 b.1 ∨ (u ≠ v ∧ ((a.1 = u ∧ b.1 = v) ∨ (a.1 = v ∧ b.1 = u))) := by rfl

theorem suppressFourLeaves_adj_iff (G : SimpleGraph V) (s : V) (L : Finset V) {u v : V}
    (huv : u ≠ v) (a b : {x : V // x ≠ s ∧ x ∉ L}) :
    (suppressFourLeaves G s L u v).Adj a b ↔
      G.Adj a.1 b.1 ∨ (a.1 = u ∧ b.1 = v) ∨ (a.1 = v ∧ b.1 = u) := by simp [huv]

theorem suppressFourLeaves_adj_endpoints (G : SimpleGraph V) (s : V) (L : Finset V) {u v : V}
    (huv : u ≠ v) (hu : u ≠ s ∧ u ∉ L) (hv : v ≠ s ∧ v ∉ L) :
    (suppressFourLeaves G s L u v).Adj ⟨u, hu⟩ ⟨v, hv⟩ :=
  (suppressFourLeaves_adj G s L u v _ _).mpr (Or.inr ⟨huv, Or.inl ⟨rfl, rfl⟩⟩)

instance instDecidableRelSuppressFourLeaves [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : V) (L : Finset V) (u v : V) : DecidableRel (suppressFourLeaves G s L u v).Adj :=
  fun a b ↦ decidable_of_iff' _ (suppressFourLeaves_adj G s L u v a b)

private lemma fourLeaves_hus [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {s u v : V} {L : Finset V} (hnb : G.neighborFinset s = insert u (insert v L)) : u ≠ s :=
  (G.ne_of_adj ((G.mem_neighborFinset s u).mp (hnb ▸ Finset.mem_insert_self u (insert v L)))).symm

private lemma fourLeaves_hvs [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {s u v : V} {L : Finset V} (hnb : G.neighborFinset s = insert u (insert v L)) : v ≠ s :=
  (G.ne_of_adj ((G.mem_neighborFinset s v).mp
    (hnb ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self v L)))).symm

private noncomputable def isoSubdivideAndAttachFourSuppressFourLeaves [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsTree) {s : V} {L : Finset V} {u v : V}
    (hL_card : #L = 4) (hL_deg : ∀ ℓ ∈ L, G.degree ℓ = 1) (huL : u ∉ L) (hvL : v ∉ L)
    (huv : u ≠ v) (hnb : G.neighborFinset s = insert u (insert v L)) :
    G ≃g subdivideAndAttachFour (suppressFourLeaves G s L u v)
      ⟨u, fourLeaves_hus hnb, huL⟩ ⟨v, fourLeaves_hvs hnb, hvL⟩ := by
  classical
  have hsu : G.Adj s u :=
    (G.mem_neighborFinset s u).mp (hnb ▸ Finset.mem_insert_self u (insert v L))
  have hsv : G.Adj s v :=
    (G.mem_neighborFinset s v).mp (hnb ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self v L))
  have hnuv : ¬G.Adj u v := not_adj_neighbors_of_isTree hG hsu hsv huv
  have hLs : ∀ ℓ ∈ L, G.Adj s ℓ := fun ℓ hℓ ↦
    (G.mem_neighborFinset s ℓ).mp (hnb ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hℓ))
  have hsL : s ∉ L := fun h ↦ G.loopless.irrefl s (hLs s h)
  have hLnbr : ∀ ℓ ∈ L, ∀ y, G.Adj ℓ y ↔ y = s := fun ℓ hℓ y ↦ by
    obtain ⟨w, _, hwuniq⟩ := degree_eq_one_iff_existsUnique_adj.mp (hL_deg ℓ hℓ)
    have hws : w = s := (hwuniq s (hLs ℓ hℓ).symm).symm; subst hws
    exact ⟨fun hy ↦ hwuniq y hy, fun hy ↦ hy ▸ (hLs ℓ hℓ).symm⟩
  let eL : L ≃ Fin 4 := Fintype.equivFinOfCardEq (by simp [hL_card])
  let f : V → SubdivideAttachFourVert {x : V // x ≠ s ∧ x ∉ L} := fun x ↦
    if hx : x = s then Sum.inl (Sum.inr ())
    else if hxL : x ∈ L then Sum.inr ⟨Sum.inr (), eL ⟨x, hxL⟩⟩
    else Sum.inl (Sum.inl ⟨x, hx, hxL⟩)
  have hf_s : f s = Sum.inl (Sum.inr ()) := by
    dsimp only [f]; split_ifs with h <;> [rfl; exact (h rfl).elim]
  have hf_L : ∀ {z : V} (hz : z ≠ s) (hzL : z ∈ L),
      f z = Sum.inr ⟨Sum.inr (), eL ⟨z, hzL⟩⟩ := fun hz hzL ↦ by
    dsimp only [f]; split_ifs <;> first | rfl | contradiction
  have hf_out : ∀ {z : V} (hz : z ≠ s) (hzL : z ∉ L),
      f z = Sum.inl (Sum.inl ⟨z, hz, hzL⟩) := fun hz hzL ↦ by
    dsimp only [f]; split_ifs <;> first | rfl | contradiction
  refine
    { toFun := f
      invFun := (fun
        | Sum.inl (Sum.inr ()) => s
        | Sum.inl (Sum.inl a) => a.1
        | Sum.inr ⟨Sum.inl _, i⟩ => i.elim0
        | Sum.inr ⟨Sum.inr (), i⟩ => (eL.symm i).1)
      left_inv := fun x ↦ by dsimp only [f]; split_ifs <;> simp [*]
      right_inv := by
        rintro ((⟨a, has, haL⟩ | ⟨⟩) | ⟨w | val, i⟩)
        · simp [f, has, haL]
        · simp [f]
        · exact i.elim0
        · cases val
          have hℓs : (eL.symm i).1 ≠ s := fun h ↦ hsL (h ▸ (eL.symm i).2)
          rw [hf_L hℓs (eL.symm i).2]
          exact congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (eL.apply_symm_apply i)))
      map_rel_iff' := fun {x y} ↦ by
        have hsn : ∀ w, w ∉ L → (G.Adj s w ↔ w = u ∨ w = v) := fun w hwL ↦ by
          rw [← G.mem_neighborFinset, hnb]; simp [hwL]
        have hns : ∀ w, w ∉ L → (G.Adj w s ↔ w = u ∨ w = v) := fun w hwL ↦ by
          rw [G.adj_comm]; exact hsn w hwL
        simp only [Equiv.coe_fn_mk]
        by_cases hx : x = s <;> by_cases hy : y = s
        · rw [hx, hy, hf_s]; simp
        · rw [hx, hf_s]; by_cases hyL : y ∈ L
          · rw [hf_L hy hyL]; simp [hLs y hyL]
          · rw [hf_out hy hyL]
            simp [hsn y hyL, Subtype.ext_iff, SimpleGraph.subdivideEdge_adj_inr_inl, Sym2.mem_iff]
        · rw [hy, hf_s]; by_cases hxL : x ∈ L
          · rw [hf_L hx hxL]; simp [(hLs x hxL).symm]
          · rw [hf_out hx hxL]
            simp [hns x hxL, Subtype.ext_iff, SimpleGraph.subdivideEdge_adj_inl_inr, Sym2.mem_iff]
        · by_cases hxL : x ∈ L <;> by_cases hyL : y ∈ L
          · rw [hf_L hx hxL, hf_L hy hyL, subdivideAndAttachFour_adj_inr_inr]
            exact iff_of_false id fun hadj ↦ hsL (((hLnbr x hxL y).mp hadj) ▸ hyL)
          · rw [hf_L hx hxL, hf_out hy hyL, subdivideAndAttachFour_adj_inr_inl]
            exact iff_of_false (by simp) fun hadj ↦ hy ((hLnbr x hxL y).mp hadj)
          · rw [hf_out hx hxL, hf_L hy hyL, subdivideAndAttachFour_adj_inl_inr]
            exact iff_of_false (by simp) fun hadj ↦ hx ((hLnbr y hyL x).mp hadj.symm)
          · rw [hf_out hx hxL, hf_out hy hyL, subdivideAndAttachFour_adj_inl_inl,
              SimpleGraph.subdivideEdge_adj_inl_inl, suppressFourLeaves_adj]
            simp only [ne_eq, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk,
              Subtype.ext_iff]
            exact suppress_inl_inl_iff hnuv }

theorem iso_subdivideAndAttachFour_suppressFourLeaves [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsTree) {s : V} {L : Finset V} {u v : V}
    (hL_card : #L = 4) (hL_deg : ∀ ℓ ∈ L, G.degree ℓ = 1) (huL : u ∉ L) (hvL : v ∉ L)
    (huv : u ≠ v) (hnb : G.neighborFinset s = insert u (insert v L)) :
    Nonempty (G ≃g subdivideAndAttachFour (suppressFourLeaves G s L u v)
      ⟨u, (G.ne_of_adj ((G.mem_neighborFinset s u).mp
        (hnb ▸ Finset.mem_insert_self u (insert v L)))).symm, huL⟩
      ⟨v, (G.ne_of_adj ((G.mem_neighborFinset s v).mp
        (hnb ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self v L)))).symm, hvL⟩) :=
  ⟨isoSubdivideAndAttachFourSuppressFourLeaves hG hL_card hL_deg huL hvL huv hnb⟩

theorem degree_suppressFourLeaves [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsTree) {s : V} {L : Finset V} {u v : V}
    (hL_card : #L = 4) (hL_deg : ∀ ℓ ∈ L, G.degree ℓ = 1) (huL : u ∉ L) (hvL : v ∉ L)
    (huv : u ≠ v) (hnb : G.neighborFinset s = insert u (insert v L))
    (x : {x : V // x ≠ s ∧ x ∉ L}) :
    (suppressFourLeaves G s L u v).degree x = G.degree x.1 := by
  classical
  let e := isoSubdivideAndAttachFourSuppressFourLeaves hG hL_card hL_deg huL hvL huv hnb
  have hadj := suppressFourLeaves_adj_endpoints G s L huv
    ⟨fourLeaves_hus hnb, huL⟩ ⟨fourLeaves_hvs hnb, hvL⟩
  have he : e x.1 = Sum.inl (Sum.inl x) := by
    simp [e, isoSubdivideAndAttachFourSuppressFourLeaves, x.2.1, x.2.2]
  have hdeg := e.degree_eq x.1
  rw [← degree_subdivideAndAttachFour_inl_inl hadj x, ← hdeg, he]

theorem isTree_suppressFourLeaves [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsTree) {s : V} {L : Finset V} {u v : V}
    (hL_card : #L = 4) (hL_deg : ∀ ℓ ∈ L, G.degree ℓ = 1) (huL : u ∉ L) (hvL : v ∉ L)
    (huv : u ≠ v) (hnb : G.neighborFinset s = insert u (insert v L)) :
    (suppressFourLeaves G s L u v).IsTree := by
  classical
  let e := isoSubdivideAndAttachFourSuppressFourLeaves hG hL_card hL_deg huL hvL huv hnb
  have hadj := suppressFourLeaves_adj_endpoints G s L huv
    ⟨fourLeaves_hus hnb, huL⟩ ⟨fourLeaves_hvs hnb, hvL⟩
  have hconn := connected_of_connected_subdivideEdge hadj
    (connected_subdivideEdge_of_subdivideAndAttachFour (e.connected_iff.mp hG.connected))
  refine isTree_suppress hG hconn (degree_suppressFourLeaves hG hL_card hL_deg huL hvL huv hnb) ?_
  have hsL : s ∉ L := fun h ↦ G.loopless.irrefl s ((G.mem_neighborFinset s s).mp
    (hnb ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)))
  have hdeg_s : G.degree s = 6 := by
    rw [← card_neighborFinset_eq_degree, hnb, Finset.card_insert_of_notMem (by simp [huv, huL]),
      Finset.card_insert_of_notMem hvL, hL_card]
  have hcomp_eq : Finset.univ.filter (fun x : V ↦ ¬(x ≠ s ∧ x ∉ L)) = insert s L := by
    ext x; simp; tauto
  rw [Fintype.card_subtype, hcomp_eq, Finset.card_insert_of_notMem hsL, hL_card]
  have hsum_deg : ∑ x : {x : V // ¬(x ≠ s ∧ x ∉ L)}, G.degree x.1 =
      ∑ x ∈ insert s L, G.degree x := by
    refine Finset.sum_bij (fun x _ ↦ x.1) (fun x _ ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h) ?_
      (fun _ _ ↦ rfl)
    · have := x.2; simp only [Finset.mem_insert]; tauto
    · intro b hb; simp only [Finset.mem_insert] at hb
      exact ⟨⟨b, by tauto⟩, Finset.mem_univ _, rfl⟩
  rw [hsum_deg, Finset.sum_insert hsL, hdeg_s,
    Finset.sum_congr rfl fun ℓ hℓ ↦ hL_deg ℓ hℓ, Finset.sum_const, smul_eq_mul, mul_one, hL_card]

theorem isMaxDegSixTree_suppressFourLeaves [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsMaxDegSixTree G) {s : V} {L : Finset V} {u v : V}
    (hL_card : #L = 4) (hL_deg : ∀ ℓ ∈ L, G.degree ℓ = 1) (huL : u ∉ L) (hvL : v ∉ L)
    (huv : u ≠ v) (hnb : G.neighborFinset s = insert u (insert v L))
    (hz : ∃ z : V, z ≠ s ∧ G.degree z = 6) :
    IsMaxDegSixTree (suppressFourLeaves G s L u v) :=
  let ⟨z, hzs, hz6⟩ := hz
  isMaxDegSixTree_suppress hG
    (isTree_suppressFourLeaves hG.isTree hL_card hL_deg huL hvL huv hnb)
    (degree_suppressFourLeaves hG.isTree hL_card hL_deg huL hvL huv hnb)
    ⟨z, ⟨hzs, fun h ↦ by have := hL_deg z h; omega⟩, hz6⟩

theorem isMaxDegSixTree_suppressFourLeaves_of_two_le_degSix [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsMaxDegSixTree G) {s : V} {L : Finset V}
    {u v : V} (hL_card : #L = 4) (hL_deg : ∀ ℓ ∈ L, G.degree ℓ = 1) (huL : u ∉ L) (hvL : v ∉ L)
    (huv : u ≠ v) (hnb : G.neighborFinset s = insert u (insert v L))
    (hn6 : 2 ≤ G.degreeCount 6) :
    IsMaxDegSixTree (suppressFourLeaves G s L u v) := by
  refine isMaxDegSixTree_suppressFourLeaves hG hL_card hL_deg huL hvL huv hnb ?_
  rw [SimpleGraph.degreeCount_def] at hn6
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < #{v : V | G.degree v = 6})
  rw [Finset.mem_filter] at ha hb
  exact if has : a = s then ⟨b, fun hbs ↦ hab (has.trans hbs.symm), hb.2⟩ else ⟨a, has, ha.2⟩

theorem isMaxDegSixTree_suppressFourLeaves_of_deg_six [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsMaxDegSixTree G) {s : V} {L : Finset V}
    {u v : V} (hL_card : #L = 4) (hL_deg : ∀ ℓ ∈ L, G.degree ℓ = 1) (huL : u ∉ L) (hvL : v ∉ L)
    (huv : u ≠ v) (hnb : G.neighborFinset s = insert u (insert v L))
    (hdeg : G.degree u = 6 ∨ G.degree v = 6) :
    IsMaxDegSixTree (suppressFourLeaves G s L u v) :=
  isMaxDegSixTree_suppressFourLeaves hG hL_card hL_deg huL hvL huv hnb
    (hdeg.elim (fun hu6 ↦ ⟨u, fourLeaves_hus hnb, hu6⟩) (fun hv6 ↦ ⟨v, fourLeaves_hvs hnb, hv6⟩))

theorem hasAtLeastFourLeafNeighbors_suppressFourLeaves [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsTree) {s : V} {L : Finset V} {u v : V}
    (hL_card : #L = 4) (hL_deg : ∀ ℓ ∈ L, G.degree ℓ = 1) (huL : u ∉ L) (hvL : v ∉ L)
    (huv : u ≠ v) (hnb : G.neighborFinset s = insert u (insert v L))
    (hL : HasAtLeastFourLeafNeighbors G) :
    HasAtLeastFourLeafNeighbors (suppressFourLeaves G s L u v) := by
  have hdeg_s : G.degree s = 6 := by
    rw [← card_neighborFinset_eq_degree, hnb, Finset.card_insert_of_notMem (by simp [huv, huL]),
      Finset.card_insert_of_notMem hvL, hL_card]
  have hLs : ∀ ℓ ∈ L, G.Adj s ℓ := fun ℓ hℓ ↦
    (G.mem_neighborFinset s ℓ).mp (hnb ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hℓ))
  refine hasAtLeastFourLeafNeighbors_suppress (fun _ _ h ↦ Or.inl h)
    (degree_suppressFourLeaves hG hL_card hL_deg huL hvL huv hnb) ?_ hL
  intro x _ y hy
  have hy' := SimpleGraph.mem_leafNeighbors_iff.mp hy
  rw [SimpleGraph.isLeaf_iff_degree_eq_one] at hy'
  refine ⟨fun h ↦ by rw [h, hdeg_s] at hy'; omega, fun h ↦ ?_⟩
  obtain ⟨_, _, hwuniq⟩ := degree_eq_one_iff_existsUnique_adj.mp (hL_deg y h)
  exact x.2.1 ((hwuniq x.1 hy'.1.symm).trans (hwuniq s (hLs y h).symm).symm)

theorem penalty_suppressFourLeaves_of_deg_six [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsMaxDegSixTree G) {s : V} {L : Finset V} {u v : V}
    (hL_card : #L = 4) (hL_deg : ∀ ℓ ∈ L, G.degree ℓ = 1) (huL : u ∉ L) (hvL : v ∉ L)
    (huv : u ≠ v) (hnb : G.neighborFinset s = insert u (insert v L))
    (hdeg : G.degree u = 6 ∨ G.degree v = 6) :
    penalty (suppressFourLeaves G s L u v) = penalty G - 10 := by
  let e := isoSubdivideAndAttachFourSuppressFourLeaves hG.isTree hL_card hL_deg huL hvL huv hnb
  have hadj := suppressFourLeaves_adj_endpoints G s L huv
    ⟨fourLeaves_hus hnb, huL⟩ ⟨fourLeaves_hvs hnb, hvL⟩
  have hB := isMaxDegSixTree_suppressFourLeaves_of_deg_six
    hG hL_card hL_deg huL hvL huv hnb hdeg
  have hpen := penalty_subdivideAndAttachFour_of_deg_six hB hadj (by
    simpa only [degree_suppressFourLeaves hG.isTree hL_card hL_deg huL hvL huv hnb] using hdeg)
  rw [← Iso.penalty_eq e] at hpen; linarith

end Suppression

end Papers.arxiv_2602_01262
