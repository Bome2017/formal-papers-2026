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

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Papers.arxiv_2611_11207.Necessity

import Mathlib.Combinatorics.SimpleGraph.Maps

/-!
# Path and Cycle Isomorphisms for Low-Degree Graphs

This module proves structural graph-isomorphism helpers used in the subdivision step of the
necessity proof (`NecessitySubdivision.lean`):
- `cycleGraphShiftEquiv`: cyclic shift automorphism of `cycleGraph n` (`3 ≤ n`);
- `isTree_maxDegree_le_two_iso_pathGraph`: a finite tree of maximum degree at most `2` is
  isomorphic to `pathGraph (Nat.card W)`;
- `isVertexConnected_two_reg_two_iso_cycleGraph`: a finite `2`-vertex-connected `2`-regular
  graph is isomorphic to `cycleGraph (Nat.card W)`;
- `exists_cycle_mem_edges_of_isVertexConnected_two`: every edge of a finite
  `2`-vertex-connected graph lies on a cycle;
- `exists_ne_three_le_degree_of_not_two_reg`: a finite `2`-vertex-connected graph with one
  vertex of degree at least `3` has at least two vertices of degree at least `3`.

## Source correspondence

- `K-E-theorem_for_trees.tex`, Section 3 (lines 341–345,
  auxiliary path/cycle structure in $2$-connected blocks), `arXiv:2611.11207v1`.

-/

namespace Papers.arxiv_2611_11207

open SimpleGraph

public section

private def pathGraphRevEquiv (n : ℕ) : pathGraph n ≃g pathGraph n where
  toFun i := ⟨n - 1 - i.1, by have := i.isLt; omega⟩
  invFun i := ⟨n - 1 - i.1, by have := i.isLt; omega⟩
  left_inv i := Fin.ext (by have := i.isLt; dsimp; omega)
  right_inv i := Fin.ext (by have := i.isLt; dsimp; omega)
  map_rel_iff' {a b} := by
    have ha := a.isLt
    have hb := b.isLt
    simp only [Equiv.coe_fn_mk, pathGraph_adj]
    omega

/-- Cyclic shift isomorphism on `cycleGraph n` (`3 ≤ n`). -/
def cycleGraphShiftEquiv {n : ℕ} (hn : 3 ≤ n) (s : Fin n) :
    cycleGraph n ≃g cycleGraph n :=
  have : NeZero n := ⟨by omega⟩
  { toFun := fun i ↦ i - s
    invFun := fun i ↦ i + s
    left_inv := fun i ↦ sub_add_cancel i s
    right_inv := fun i ↦ add_sub_cancel_right i s
    map_rel_iff' := fun {a b} ↦ by
      have h1 : b - s - (a - s) = b - a := sub_sub_sub_cancel_right b a s
      have h2 : a - s - (b - s) = a - b := sub_sub_sub_cancel_right a b s
      simp only [cycleGraph_adj', Equiv.coe_fn_mk, h1, h2] }

@[simp] theorem cycleGraphShiftEquiv_apply {n : ℕ} (hn : 3 ≤ n) (s i : Fin n) :
    cycleGraphShiftEquiv hn s i = i - s := by
  unfold cycleGraphShiftEquiv; rfl

private lemma isTree_maxDegree_le_two_iso_pathGraph_aux :
    ∀ (n : ℕ) {W : Type*} [Finite W] (T : SimpleGraph W),
      T.IsTree → (∀ v : W, [Fintype (T.neighborSet v)] → T.degree v ≤ 2) →
      Nat.card W = n → Nonempty (T ≃g pathGraph n)
  | n, W, _, T, hT, hdeg, hn => by
    classical
    rcases le_or_gt n 1 with hle1 | hge2
    · have h1 : n = 1 := by
        have hpos : 0 < Nat.card W := Nat.card_pos_iff.mpr ⟨hT.connected.nonempty, inferInstance⟩
        omega
      subst h1
      let := Fintype.ofFinite W
      have hcard1 : Fintype.card W = 1 := by rw [← Nat.card_eq_fintype_card]; omega
      obtain ⟨w₀⟩ := hT.connected.nonempty
      have hsub : Subsingleton W := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      refine ⟨{
        toFun := fun _ ↦ 0
        invFun := fun _ ↦ w₀
        left_inv := fun _ ↦ Subsingleton.elim _ _
        right_inv := fun i ↦ Fin.ext (by omega)
        map_rel_iff' := fun {a b} ↦ by
          rw [Subsingleton.elim a b]
          simp }⟩
    · let := Fintype.ofFinite W
      have hnt : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp
        (by rw [← Nat.card_eq_fintype_card]; omega)
      obtain ⟨a, hda⟩ := hT.exists_vert_degree_one_of_nontrivial
      have hcard_a : (T.neighborFinset a).card = 1 := by
        rwa [T.card_neighborFinset_eq_degree]
      obtain ⟨a', ha'⟩ := Finset.card_eq_one.mp hcard_a
      have haa' : T.Adj a a' := by
        rw [← mem_neighborFinset, ha']
        exact Finset.mem_singleton_self a'
      have ha_adj_iff : ∀ w : W, T.Adj a w ↔ w = a' := fun w ↦ by
        rw [← mem_neighborFinset, ha', Finset.mem_singleton]
      have hT' : (T.induce ({a}ᶜ : Set W)).IsTree :=
        ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hda, hT.isAcyclic.induce _⟩
      have hdeg' : ∀ w : ↥({a}ᶜ : Set W),
          [Fintype ((T.induce ({a}ᶜ : Set W)).neighborSet w)] →
          (T.induce ({a}ᶜ : Set W)).degree w ≤ 2 := by
        intro w _
        let _ : Fintype ((T.induce ({a}ᶜ : Set W)).neighborSet w) := Fintype.ofFinite _
        have hsub : ((T.induce ({a}ᶜ : Set W)).neighborFinset w).image Subtype.val ⊆
            T.neighborFinset w.1 := by
          intro z hz
          rw [Finset.mem_image] at hz
          obtain ⟨u, hu, rfl⟩ := hz
          rw [mem_neighborFinset]
          exact ((T.induce ({a}ᶜ : Set W)).mem_neighborFinset w u).mp hu
        have hc := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ Subtype.coe_injective,
          (T.induce ({a}ᶜ : Set W)).card_neighborFinset_eq_degree,
          T.card_neighborFinset_eq_degree] at hc
        convert hc.trans (hdeg w.1)
      have hcard' : Nat.card ↥({a}ᶜ : Set W) = n - 1 := by
        rw [Nat.card_coe_set_eq, Set.compl_eq_univ_sdiff]
        have := Set.ncard_sdiff_singleton_add_one (Set.mem_univ a) Set.finite_univ
        rw [Set.ncard_univ] at this
        omega
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (show 1 ≤ n by omega)
      have hcard_m : Nat.card ↥({a}ᶜ : Set W) = m := by omega
      obtain ⟨φ₀⟩ := isTree_maxDegree_le_two_iso_pathGraph_aux m (T.induce ({a}ᶜ : Set W))
        hT' hdeg' hcard_m
      have ha'_mem : a' ∈ ({a}ᶜ : Set W) := fun h ↦ haa'.ne (Set.mem_singleton_iff.mp h).symm
      have hda'_le1 : (T.induce ({a}ᶜ : Set W)).degree ⟨a', ha'_mem⟩ ≤ 1 := by
        have hmem_a : a ∈ T.neighborFinset a' := (mem_neighborFinset _ _ _).mpr haa'.symm
        have hsub2 : ((T.induce ({a}ᶜ : Set W)).neighborFinset ⟨a', ha'_mem⟩).image Subtype.val ⊆
            (T.neighborFinset a').erase a := by
          intro x hx
          rw [Finset.mem_image] at hx
          obtain ⟨u, hu, rfl⟩ := hx
          rw [Finset.mem_erase, mem_neighborFinset]
          exact ⟨u.2, ((T.induce ({a}ᶜ : Set W)).mem_neighborFinset _ _).mp hu⟩
        have hcard_im := Finset.card_le_card hsub2
        rw [Finset.card_image_of_injective _ Subtype.coe_injective,
          (T.induce ({a}ᶜ : Set W)).card_neighborFinset_eq_degree,
          Finset.card_erase_of_mem hmem_a] at hcard_im
        have hdeg_a' := hdeg a'
        rw [← T.card_neighborFinset_eq_degree] at hdeg_a'
        omega
      have hdeg_φ : (pathGraph m).degree (φ₀ ⟨a', ha'_mem⟩) ≤ 1 := by
        have heq := φ₀.degree_eq ⟨a', ha'_mem⟩
        omega
      have h_end : (φ₀ ⟨a', ha'_mem⟩).1 = 0 ∨ (φ₀ ⟨a', ha'_mem⟩).1 = m - 1 := by
        let idx := φ₀ ⟨a', ha'_mem⟩
        by_cases hm2 : m ≤ 2
        · have := idx.isLt; omega
        · by_contra hnot
          push Not at hnot
          have hi0 : 1 ≤ idx.1 := by omega
          have hi1 : idx.1 + 1 < m := by have := idx.isLt; omega
          have h1 : (⟨idx.1 - 1, by omega⟩ : Fin m) ∈ (pathGraph m).neighborFinset idx := by
            rw [mem_neighborFinset, pathGraph_adj]; dsimp; omega
          have h2 : (⟨idx.1 + 1, by omega⟩ : Fin m) ∈ (pathGraph m).neighborFinset idx := by
            rw [mem_neighborFinset, pathGraph_adj]; dsimp; omega
          have hne : (⟨idx.1 - 1, by omega⟩ : Fin m) ≠ ⟨idx.1 + 1, by omega⟩ := by
            intro h; have := congrArg Fin.val h; dsimp at this; omega
          have hpair : ({⟨idx.1 - 1, by omega⟩, ⟨idx.1 + 1, by omega⟩} : Finset (Fin m)) ⊆
              (pathGraph m).neighborFinset idx := by
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx
            · exact h1
            · rw [Finset.mem_singleton.mp hx]; exact h2
          have hc := Finset.card_le_card hpair
          rw [Finset.card_pair hne, (pathGraph m).card_neighborFinset_eq_degree] at hc
          have hdeg_φ' : (pathGraph m).degree idx ≤ 1 := by convert hdeg_φ
          omega
      obtain ⟨φ, hφ_zero⟩ : ∃ φ : T.induce ({a}ᶜ : Set W) ≃g pathGraph m,
          (φ ⟨a', ha'_mem⟩).1 = 0 := by
        rcases h_end with h0 | hlast
        · exact ⟨φ₀, h0⟩
        · refine ⟨φ₀.trans (pathGraphRevEquiv m), ?_⟩
          simp [pathGraphRevEquiv, hlast]
      let f : W → Fin n := fun w ↦
        if hw : w = a then ⟨0, by omega⟩ else ⟨(φ ⟨w, hw⟩).1 + 1, by omega⟩
      let g : Fin n → W := fun i ↦
        if hi : i.1 = 0 then a else (φ.symm ⟨i.1 - 1, by omega⟩).1
      refine ⟨{
        toFun := f
        invFun := g
        left_inv := fun w ↦ by
          dsimp only [f, g]
          by_cases hw : w = a
          · subst hw; simp
          · simp only [hw, ↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
              Nat.add_sub_cancel]
            exact congrArg Subtype.val (φ.symm_apply_apply ⟨w, hw⟩)
        right_inv := fun i ↦ by
          dsimp only [f, g]
          by_cases hi : i.1 = 0
          · simp only [hi, ↓reduceDIte]; exact Fin.ext hi.symm
          · have hne : (φ.symm ⟨i.1 - 1, by omega⟩).1 ≠ a := (φ.symm _).2
            simp only [hi, ↓reduceDIte, hne]
            have happ := φ.apply_symm_apply ⟨i.1 - 1, by omega⟩
            have hval : (φ ⟨(φ.symm ⟨i.1 - 1, by omega⟩).1, hne⟩).1 = i.1 - 1 :=
              congrArg Fin.val happ
            exact Fin.ext (by dsimp; omega)
        map_rel_iff' := fun {u v} ↦ by
          change (pathGraph n).Adj (f u) (f v) ↔ T.Adj u v
          dsimp only [f]
          by_cases hu : u = a <;> by_cases hv : v = a
          · simp only [hu, hv, ↓reduceDIte, pathGraph_adj]
            constructor
            · intro h; omega
            · intro hadj; exact absurd rfl hadj.ne
          · simp only [hu, hv, ↓reduceDIte, pathGraph_adj]
            rw [ha_adj_iff v]
            constructor
            · rintro (h | h)
              · have hval : (φ ⟨v, hv⟩).1 = 0 := by omega
                have heq : φ ⟨v, hv⟩ = φ ⟨a', ha'_mem⟩ := Fin.ext (by rw [hφ_zero, hval])
                exact congrArg Subtype.val (φ.injective heq)
              · omega
            · rintro rfl
              rw [hφ_zero]
              omega
          · simp only [hu, hv, ↓reduceDIte, pathGraph_adj]
            rw [adj_comm, ha_adj_iff u]
            constructor
            · rintro (h | h)
              · omega
              · have hval : (φ ⟨u, hu⟩).1 = 0 := by omega
                have heq : φ ⟨u, hu⟩ = φ ⟨a', ha'_mem⟩ := Fin.ext (by rw [hφ_zero, hval])
                exact congrArg Subtype.val (φ.injective heq)
            · rintro rfl
              rw [hφ_zero]
              omega
          · simp only [hu, hv, ↓reduceDIte, pathGraph_adj]
            have h1 : T.Adj u v ↔ (T.induce ({a}ᶜ : Set W)).Adj ⟨u, hu⟩ ⟨v, hv⟩ := Iff.rfl
            rw [h1, ← φ.map_rel_iff, pathGraph_adj]
            omega }⟩

/-- A finite tree of maximum degree at most `2` is isomorphic to `pathGraph (Nat.card W)`. -/
theorem isTree_maxDegree_le_two_iso_pathGraph {W : Type*} [Finite W] (T : SimpleGraph W)
    (hT : T.IsTree) (hdeg : ∀ v : W, [Fintype (T.neighborSet v)] → T.degree v ≤ 2) :
    Nonempty (T ≃g pathGraph (Nat.card W)) :=
  isTree_maxDegree_le_two_iso_pathGraph_aux (Nat.card W) T hT hdeg rfl

/-- A finite `2`-vertex-connected `2`-regular graph is isomorphic to `cycleGraph (Nat.card W)`. -/
theorem isVertexConnected_two_reg_two_iso_cycleGraph {W : Type*} [Finite W] (H : SimpleGraph W)
    (hH : H.IsVertexConnected 2)
    (hdeg : ∀ v : W, [Fintype (H.neighborSet v)] → H.degree v = 2) :
    Nonempty (H ≃g cycleGraph (Nat.card W)) := by
  classical
  let := Fintype.ofFinite W
  have hcard3 : 3 ≤ Nat.card W := hH.add_one_le_natCard
  obtain ⟨v₀⟩ := (hH.connected (by decide)).nonempty
  have hv₀_deg : (H.neighborFinset v₀).card = 2 := by
    rw [H.card_neighborFinset_eq_degree]; exact hdeg v₀
  have hv₀_ne : (H.neighborFinset v₀).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨v₁, hv₁⟩ := hv₀_ne
  have hv₀₁ : H.Adj v₀ v₁ := (H.mem_neighborFinset v₀ v₁).mp hv₁
  let e : Sym2 W := s(v₀, v₁)
  let H' : SimpleGraph W := H.deleteEdges {e}
  have hH'_pre : H'.Preconnected :=
    (isEdgeConnected_two_iff_forall_preconnected.mp hH.isEdgeConnected) e
  have hH'_conn : H'.Connected := @Connected.mk _ _ hH'_pre ⟨v₀⟩
  have hdeg'_v₀ : H'.degree v₀ = 1 := by
    have hsub : H'.neighborFinset v₀ = (H.neighborFinset v₀).erase v₁ := by
      ext w
      simp only [mem_neighborFinset, Finset.mem_erase, H', deleteEdges_adj,
        Set.mem_singleton_iff]
      constructor
      · rintro ⟨hadj, hne⟩
        refine ⟨fun h ↦ hne (by dsimp [e]; rw [h]), hadj⟩
      · rintro ⟨hne, hadj⟩
        refine ⟨hadj, fun h ↦ ?_⟩
        dsimp [e] at h
        rw [Sym2.eq_iff] at h
        rcases h with ⟨_, rfl⟩ | ⟨h0, _⟩
        · exact hne rfl
        · exact hv₀₁.ne h0
    rw [← H'.card_neighborFinset_eq_degree, hsub, Finset.card_erase_of_mem hv₁, hv₀_deg]
  have hdeg'_v₁ : H'.degree v₁ = 1 := by
    have hsub : H'.neighborFinset v₁ = (H.neighborFinset v₁).erase v₀ := by
      ext w
      simp only [mem_neighborFinset, Finset.mem_erase, H', deleteEdges_adj,
        Set.mem_singleton_iff]
      constructor
      · rintro ⟨hadj, hne⟩
        refine ⟨fun h ↦ hne (by dsimp [e]; rw [h, Sym2.eq_swap]), hadj⟩
      · rintro ⟨hne, hadj⟩
        refine ⟨hadj, fun h ↦ ?_⟩
        dsimp [e] at h
        rw [Sym2.eq_iff] at h
        rcases h with ⟨h0, _⟩ | ⟨_, rfl⟩
        · exact hv₀₁.ne h0.symm
        · exact hne rfl
    have hv₀_mem : v₀ ∈ H.neighborFinset v₁ := (H.mem_neighborFinset v₁ v₀).mpr hv₀₁.symm
    have hv₁_deg : (H.neighborFinset v₁).card = 2 := by
      rw [H.card_neighborFinset_eq_degree]; exact hdeg v₁
    rw [← H'.card_neighborFinset_eq_degree, hsub, Finset.card_erase_of_mem hv₀_mem, hv₁_deg]
  have hdeg'_other : ∀ w : W, w ≠ v₀ → w ≠ v₁ → H'.degree w = 2 := by
    intro w hw₀ hw₁
    have hsub : H'.neighborFinset w = H.neighborFinset w := by
      ext z
      simp only [mem_neighborFinset, H', deleteEdges_adj, Set.mem_singleton_iff]
      refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun h0 ↦ ?_⟩⟩
      dsimp [e] at h0
      rw [Sym2.eq_iff] at h0
      rcases h0 with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hw₀ h1
      · exact hw₁ h1
    rw [← H'.card_neighborFinset_eq_degree, hsub, H.card_neighborFinset_eq_degree]
    exact hdeg w
  have hdeg'_le2 : ∀ w : W, [Fintype (H'.neighborSet w)] → H'.degree w ≤ 2 := by
    intro w _
    let _ : Fintype (H'.neighborSet w) := Fintype.ofFinite _
    have hsub : H'.neighborFinset w ⊆ H.neighborFinset w := by
      intro z hz
      rw [mem_neighborFinset] at hz ⊢
      exact hz.1
    have hc := Finset.card_le_card hsub
    rw [H'.card_neighborFinset_eq_degree, H.card_neighborFinset_eq_degree, hdeg w] at hc
    convert hc
  have hsum : ∑ w : W, H'.degree w = 2 * (Fintype.card W - 1) := by
    have hsplit := Finset.add_sum_erase (Finset.univ : Finset W)
      (fun w ↦ H'.degree w) (Finset.mem_univ v₀)
    have hv₁_mem : v₁ ∈ (Finset.univ : Finset W).erase v₀ :=
      Finset.mem_erase.mpr ⟨hv₀₁.ne.symm, Finset.mem_univ v₁⟩
    have hsplit2 := Finset.add_sum_erase ((Finset.univ : Finset W).erase v₀)
      (fun w ↦ H'.degree w) hv₁_mem
    have hrest : ∑ w ∈ ((Finset.univ : Finset W).erase v₀).erase v₁, H'.degree w =
        (((Finset.univ : Finset W).erase v₀).erase v₁).card * 2 := by
      calc
        ∑ w ∈ ((Finset.univ : Finset W).erase v₀).erase v₁, H'.degree w =
            ∑ _ ∈ ((Finset.univ : Finset W).erase v₀).erase v₁, 2 := by
          refine Finset.sum_congr rfl fun w hw ↦ ?_
          rw [Finset.mem_erase, Finset.mem_erase] at hw
          exact hdeg'_other w hw.2.1 hw.1
        _ = (((Finset.univ : Finset W).erase v₀).erase v₁).card * 2 := by
          rw [Finset.sum_const, smul_eq_mul]
    rw [hrest, Finset.card_erase_of_mem hv₁_mem, Finset.card_erase_of_mem (Finset.mem_univ v₀),
      Finset.card_univ] at hsplit2
    have hfc : 3 ≤ Fintype.card W := by rw [← Nat.card_eq_fintype_card]; exact hcard3
    omega
  have hedges : H'.edgeFinset.card + 1 = Fintype.card W := by
    have hs := H'.sum_degrees_eq_twice_card_edges
    rw [hsum] at hs
    have hfc : 3 ≤ Fintype.card W := by rw [← Nat.card_eq_fintype_card]; exact hcard3
    omega
  have hH'_tree : H'.IsTree := by
    rw [isTree_iff_connected_and_card]
    refine ⟨hH'_conn, ?_⟩
    have hedges' : Nat.card H'.edgeSet = H'.edgeFinset.card := by
      rw [Nat.card_coe_set_eq, ← Set.ncard_coe_finset H'.edgeFinset]
      congr 1
      ext x
      simp
    rw [hedges', Nat.card_eq_fintype_card]
    exact hedges
  obtain ⟨φ₀⟩ := isTree_maxDegree_le_two_iso_pathGraph H' hH'_tree hdeg'_le2
  have h_end_iff : ∀ w : W, H'.degree w = 1 →
      (φ₀ w).1 = 0 ∨ (φ₀ w).1 = Nat.card W - 1 := by
    intro w hdw
    have hdφ : (pathGraph (Nat.card W)).degree (φ₀ w) = 1 := by
      have := φ₀.degree_eq w
      omega
    let idx := φ₀ w
    by_contra hnot
    push Not at hnot
    have hi0 : 1 ≤ idx.1 := by omega
    have hi1 : idx.1 + 1 < Nat.card W := by have := idx.isLt; omega
    have h1 : (⟨idx.1 - 1, by omega⟩ : Fin (Nat.card W)) ∈
        (pathGraph (Nat.card W)).neighborFinset idx := by
      rw [mem_neighborFinset, pathGraph_adj]; dsimp; omega
    have h2 : (⟨idx.1 + 1, by omega⟩ : Fin (Nat.card W)) ∈
        (pathGraph (Nat.card W)).neighborFinset idx := by
      rw [mem_neighborFinset, pathGraph_adj]; dsimp; omega
    have hne : (⟨idx.1 - 1, by omega⟩ : Fin (Nat.card W)) ≠ ⟨idx.1 + 1, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    have hpair : ({⟨idx.1 - 1, by omega⟩, ⟨idx.1 + 1, by omega⟩} : Finset (Fin (Nat.card W))) ⊆
        (pathGraph (Nat.card W)).neighborFinset idx := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact h1
      · rw [Finset.mem_singleton.mp hx]; exact h2
    have hc := Finset.card_le_card hpair
    rw [Finset.card_pair hne, (pathGraph (Nat.card W)).card_neighborFinset_eq_degree] at hc
    have hdφ' : (pathGraph (Nat.card W)).degree idx = 1 := by convert hdφ
    omega
  obtain ⟨φ, hφ₀, hφ₁⟩ : ∃ φ : H' ≃g pathGraph (Nat.card W),
      (φ v₀).1 = 0 ∧ (φ v₁).1 = Nat.card W - 1 := by
    rcases h_end_iff v₀ hdeg'_v₀ with h0 | hlast
    · refine ⟨φ₀, h0, ?_⟩
      rcases h_end_iff v₁ hdeg'_v₁ with h1 | hlast1
      · exfalso
        exact hv₀₁.ne (φ₀.injective (Fin.ext (h0.trans h1.symm)))
      · exact hlast1
    · let φ := φ₀.trans (pathGraphRevEquiv (Nat.card W))
      have hφ0 : (φ v₀).1 = 0 := by simp [φ, pathGraphRevEquiv, hlast]
      refine ⟨φ, hφ0, ?_⟩
      rcases h_end_iff v₁ hdeg'_v₁ with h1 | hlast1
      · simp [φ, pathGraphRevEquiv, h1]
      · exfalso
        exact hv₀₁.ne (φ₀.injective (Fin.ext (hlast.trans hlast1.symm)))
  refine ⟨{
    toEquiv := φ.toEquiv
    map_rel_iff' := fun {a b} ↦ by
      have hH_iff : H.Adj a b ↔ H'.Adj a b ∨ s(a, b) = e := by
        simp only [H', deleteEdges_adj, Set.mem_singleton_iff]
        constructor
        · intro h
          by_cases he : s(a, b) = e
          · exact Or.inr he
          · exact Or.inl ⟨h, he⟩
        · rintro (⟨h, _⟩ | he)
          · exact h
          · dsimp [e] at he
            rw [Sym2.eq_iff] at he
            rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hv₀₁
            · exact hv₀₁.symm
      have hC_iff : (cycleGraph (Nat.card W)).Adj (φ a) (φ b) ↔
          (pathGraph (Nat.card W)).Adj (φ a) (φ b) ∨ s(φ a, φ b) = s(φ v₀, φ v₁) := by
        have hv0 : φ v₀ = ⟨0, by omega⟩ := Fin.ext hφ₀
        have hv1 : φ v₁ = ⟨Nat.card W - 1, by omega⟩ := Fin.ext hφ₁
        rw [hv0, hv1, cycleGraph_adj', pathGraph_adj]
        have hva := (φ a).isLt
        have hvb := (φ b).isLt
        rcases lt_trichotomy (φ a) (φ b) with hlt | heq | hgt
        · have hle : φ a ≤ φ b := hlt.le
          have hab : (φ a).1 < (φ b).1 := hlt
          rw [Fin.coe_sub_iff_le.mpr hle, Fin.coe_sub_iff_lt.mpr hlt]
          simp only [Sym2.eq_iff, Fin.ext_iff]
          omega
        · rw [heq, Fin.coe_sub_iff_le.mpr le_rfl, Nat.sub_self]
          have h0_ne : (⟨0, by omega⟩ : Fin (Nat.card W)) ≠ ⟨Nat.card W - 1, by omega⟩ := by
            intro h; have := congrArg Fin.val h; dsimp at this; omega
          simp only [Sym2.eq_iff]
          constructor
          · rintro (h | h) <;> omega
          · rintro ((h | h) | (⟨h1, h2⟩ | ⟨h1, h2⟩))
            · omega
            · omega
            · exact (h0_ne (h1.symm.trans h2)).elim
            · exact (h0_ne (h2.symm.trans h1)).elim
        · have hle : φ b ≤ φ a := hgt.le
          have hba : (φ b).1 < (φ a).1 := hgt
          rw [Fin.coe_sub_iff_le.mpr hle, Fin.coe_sub_iff_lt.mpr hgt]
          simp only [Sym2.eq_iff, Fin.ext_iff]
          omega
      change (cycleGraph (Nat.card W)).Adj (φ a) (φ b) ↔ H.Adj a b
      rw [hH_iff, hC_iff]
      have h1 : H'.Adj a b ↔ (pathGraph (Nat.card W)).Adj (φ a) (φ b) := φ.map_rel_iff.symm
      have h2 : s(a, b) = e ↔ s(φ a, φ b) = s(φ v₀, φ v₁) := by
        simp only [e, Sym2.eq_iff, EmbeddingLike.apply_eq_iff_eq]
      rw [h1, h2] }⟩

/-- In a finite `2`-vertex-connected graph, every edge lies on a cycle. -/
theorem exists_cycle_mem_edges_of_isVertexConnected_two {W : Type*}
    {H : SimpleGraph W} (hH : H.IsVertexConnected 2) {u v : W} (huv : H.Adj u v) :
    ∃ c : H.Walk u u, c.IsCycle ∧ s(u, v) ∈ c.edges := by
  have hpre : (H.deleteEdges {s(u, v)}).Preconnected :=
    (isEdgeConnected_two_iff_forall_preconnected.mp hH.isEdgeConnected) s(u, v)
  have hreach : (H.deleteEdges {s(u, v)}).Reachable v u := hpre v u
  obtain ⟨q, hq⟩ := hreach.exists_isPath
  let qH : H.Walk v u := q.map (Hom.ofLE (deleteEdges_le _))
  have hqH : qH.IsPath := hq.map (fun _ _ h ↦ h)
  have hs_not : s(u, v) ∉ qH.edges := by
    intro hmem
    rw [Walk.edges_map, List.mem_map] at hmem
    obtain ⟨e, he, hee⟩ := hmem
    have hee' : e = s(u, v) := by simpa using hee
    have hadj := q.adj_of_mem_edges (hee' ▸ he)
    rw [deleteEdges_adj] at hadj
    exact hadj.2 (Set.mem_singleton _)
  refine ⟨Walk.cons huv qH, (Walk.cons_isCycle_iff qH huv).mpr ⟨hqH, hs_not⟩,
    Walk.edges_cons _ _ ▸ List.mem_cons_self⟩

/-- In a finite `2`-vertex-connected graph, if one vertex has degree at least `3`, then another
distinct vertex also has degree at least `3`. -/
theorem exists_ne_three_le_degree_of_not_two_reg {W : Type*} [Finite W]
    {H : SimpleGraph W} (hH : H.IsVertexConnected 2) {v₀ : W}
    (hv₀ : ∀ [Fintype (H.neighborSet v₀)], 3 ≤ H.degree v₀) :
    ∃ v₁ : W, v₁ ≠ v₀ ∧ ∀ [Fintype (H.neighborSet v₁)], 3 ≤ H.degree v₁ := by
  classical
  let := Fintype.ofFinite W
  by_contra hno
  push Not at hno
  have hdeg2 : ∀ w : W, w ≠ v₀ → H.degree w = 2 := by
    intro w hw
    have hle : H.degree w ≤ 2 := by
      obtain ⟨_, hlt⟩ := hno w hw
      have hlt' : H.degree w < 3 := by convert hlt
      have : H.degree w ≤ 2 := Nat.lt_succ_iff.mp hlt'
      convert this
    have hge : 2 ≤ H.degree w := by
      rw [← SimpleGraph.ncard_neighborSet]
      exact two_le_degree_of_isVertexConnected_two hH w
    omega
  have hcard3 : 3 ≤ Nat.card W := hH.add_one_le_natCard
  have hconn' : (H.induce ({v₀}ᶜ : Set W)).Connected := by
    have hpre : (H.induce ({v₀}ᶜ : Set W)).Preconnected := by
      apply (isVertexConnected_iff.mp hH).2
      rw [Set.encard_singleton]
      exact (by decide : (1 : ℕ∞) < 2)
    have hne : ({v₀}ᶜ : Set W).Nonempty := by
      rw [← Set.ncard_pos (Set.toFinite _)]
      have h1 : ({v₀}ᶜ : Set W).ncard + 1 = Nat.card W := by
        rw [Set.compl_eq_univ_sdiff,
          Set.ncard_sdiff_singleton_add_one (Set.mem_univ v₀) Set.finite_univ, Set.ncard_univ]
      omega
    exact @Connected.mk _ _ hpre hne.to_subtype
  obtain ⟨T, hTle, hT⟩ := hconn'.exists_isTree_le
  let S₁ : Finset ↥({v₀}ᶜ : Set W) :=
    Finset.univ.filter fun w ↦ H.Adj v₀ w.1
  have hS₁_card : S₁.card = H.degree v₀ := by
    rw [← H.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun w _ ↦ w.1) (fun w hw ↦ ?_) (fun w₁ _ w₂ _ h ↦ Subtype.ext h)
      (fun u hu ↦ ?_)
    · rw [Finset.mem_filter] at hw
      exact (H.mem_neighborFinset v₀ w.1).mpr hw.2
    · rw [H.mem_neighborFinset] at hu
      exact ⟨⟨u, fun h ↦ hu.ne (Set.mem_singleton_iff.mp h).symm⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩, rfl⟩
  have hcard2' : 2 ≤ Fintype.card ↥({v₀}ᶜ : Set W) := by
    have := Nat.card_coe_set_eq ({v₀}ᶜ : Set W)
    have h1 : ({v₀}ᶜ : Set W).ncard + 1 = Nat.card W := by
      rw [Set.compl_eq_univ_sdiff,
        Set.ncard_sdiff_singleton_add_one (Set.mem_univ v₀) Set.finite_univ, Set.ncard_univ]
    rw [← Nat.card_eq_fintype_card]
    omega
  have hnt' : Nontrivial ↥({v₀}ᶜ : Set W) := Fintype.one_lt_card_iff_nontrivial.mp hcard2'
  have hT_deg_le : ∀ w : ↥({v₀}ᶜ : Set W),
      T.degree w ≤ if w ∈ S₁ then 1 else 2 := by
    intro w
    have hw_ne : w.1 ≠ v₀ := w.2
    have hw2 := hdeg2 w.1 hw_ne
    rw [← H.card_neighborFinset_eq_degree] at hw2
    split_ifs with hwS
    · rw [Finset.mem_filter] at hwS
      have hv₀_mem : v₀ ∈ H.neighborFinset w.1 := (H.mem_neighborFinset w.1 v₀).mpr hwS.2.symm
      have hsub2 : (T.neighborFinset w).image Subtype.val ⊆ (H.neighborFinset w.1).erase v₀ := by
        intro z hz
        rw [Finset.mem_image] at hz
        obtain ⟨u, hu, rfl⟩ := hz
        rw [Finset.mem_erase, mem_neighborFinset]
        exact ⟨u.2, hTle ((T.mem_neighborFinset w u).mp hu)⟩
      have hc := Finset.card_le_card hsub2
      rw [Finset.card_image_of_injective _ Subtype.coe_injective,
        T.card_neighborFinset_eq_degree, Finset.card_erase_of_mem hv₀_mem] at hc
      omega
    · have hsub2 : (T.neighborFinset w).image Subtype.val ⊆ H.neighborFinset w.1 := by
        intro z hz
        rw [Finset.mem_image] at hz
        obtain ⟨u, hu, rfl⟩ := hz
        exact (H.mem_neighborFinset w.1 u.1).mpr (hTle ((T.mem_neighborFinset w u).mp hu))
      have hc := Finset.card_le_card hsub2
      rw [Finset.card_image_of_injective _ Subtype.coe_injective,
        T.card_neighborFinset_eq_degree] at hc
      omega
  have hsum_le : ∑ w : ↥({v₀}ᶜ : Set W), T.degree w ≤
      S₁.card * 1 + (Fintype.card ↥({v₀}ᶜ : Set W) - S₁.card) * 2 := by
    calc
      ∑ w : ↥({v₀}ᶜ : Set W), T.degree w ≤
          ∑ w : ↥({v₀}ᶜ : Set W), (if w ∈ S₁ then 1 else 2) :=
        Finset.sum_le_sum fun w _ ↦ hT_deg_le w
      _ = ∑ w ∈ S₁, 1 + ∑ w ∈ Finset.univ \ S₁, 2 := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ S₁)]
        congr 1
        · refine Finset.sum_congr (by ext w; simp) fun w hw ↦ ?_
          exact ite_eq_left_iff.mpr fun hnot ↦ (hnot hw).elim
        · refine Finset.sum_congr (by ext w; simp) fun w hw ↦ ?_
          exact ite_eq_right_iff.mpr fun hmem ↦ ((Finset.mem_sdiff.mp hw).2 hmem).elim
      _ = S₁.card * 1 + (Fintype.card ↥({v₀}ᶜ : Set W) - S₁.card) * 2 := by
        rw [Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul,
          Finset.card_sdiff_of_subset (Finset.subset_univ S₁), Finset.card_univ]
  have hsum_eq : ∑ w : ↥({v₀}ᶜ : Set W), T.degree w =
      2 * (Fintype.card ↥({v₀}ᶜ : Set W) - 1) := by
    rw [T.sum_degrees_eq_twice_card_edges]
    have ht := hT.card_edgeFinset
    omega
  have hle_univ : S₁.card ≤ Fintype.card ↥({v₀}ᶜ : Set W) := Finset.card_le_univ S₁
  have hv₀3 : 3 ≤ H.degree v₀ := hv₀
  omega

end

end Papers.arxiv_2611_11207
