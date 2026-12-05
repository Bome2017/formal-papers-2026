module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aryan Sanghi, Anubhav Dhar, Sudeshna Kolay,
   "On Euler Paths and the Maximum Degree Growth of Iterated Higher Order Line Graphs",
   arXiv:2602.09585 (v1), https://arxiv.org/abs/2602.09585v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_09585.Defs
public import Papers.arxiv_2602_09585.Preliminaries

/-!
# Tools for Eventual Hamiltonicity of Iterated Line Graphs

This module provides the Harary–Nash-Williams dominating closed trail criterion, monotonicity of
Hamiltonicity under iterated line graphs, and the trail-complement reduction lemma used to prove
`proposition_eventually_hamiltonian` (`arXiv:2602.09585v1`), under standard Lean axioms.

## Main declarations

- **Harary–Nash-Williams criterion & monotonicity**: `isHamiltonian_of_iso`,
  `isHamiltonian_of_cyclic_list`, `isHamiltonian_lineGraph_of_dominating_closed_trail`,
  `isHamiltonian_lineGraph_of_isHamiltonian`, `isPathGraph_of_card_le_two`,
  `isHamiltonian_iterLineGraph_mono`.
- **Trail-complement reduction**: `trailSet`, `isEmpty_iterVerts_of_acyclic_deg_le_two`,
  `isHamiltonian_iterLineGraph_of_trail_compl`.
- **Branch vertices, cycle supports, and small cases**: `branchSet`,
  `exists_mem_adj_outside_of_connected`, `three_le_ncard_trailSet_of_isCycle`,
  `cycle_mem_branchSet_of_nonempty`, `isAcyclic_induce_branchSetCompl`, `isTree_component`,
  `card_edges_to_branchSet_bounds`, `three_le_degree_add_degree_of_two_edges`,
  `not_isClawGraph_lineGraph`, `isHamiltonian_of_card_three_four`.
-/

public section

namespace Papers.arxiv_2602_09585

open SimpleGraph

universe u v

/-! ### 1. Harary–Nash-Williams Dominating Closed Trail Criterion and Monotonicity -/

private lemma one_le_degree_of_adj {W : Type u} [Fintype W] (H : SimpleGraph W)
    [DecidableRel H.Adj] {u v : W} (hadj : H.Adj u v) : 1 ≤ H.degree u := by
  classical
  rw [← H.card_neighborFinset_eq_degree]
  exact Finset.card_pos.mpr ⟨v, (H.mem_neighborFinset u v).mpr hadj⟩

private lemma isHamiltonian_congr_inst {W : Type u} {d₁ d₂ : DecidableEq W}
    {f₁ f₂ : Fintype W} {H : SimpleGraph W} :
    @SimpleGraph.IsHamiltonian W d₁ f₁ H ↔ @SimpleGraph.IsHamiltonian W d₂ f₂ H := by
  cases Subsingleton.elim d₁ d₂
  cases Subsingleton.elim f₁ f₂
  rfl

/-- `SimpleGraph.IsHamiltonian` is invariant under graph isomorphism. -/
theorem isHamiltonian_of_iso {V₁ : Type u} {V₂ : Type v} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (φ : G₁ ≃g G₂) :
    G₁.IsHamiltonian ↔ G₂.IsHamiltonian := by
  have hcard : Fintype.card V₁ = Fintype.card V₂ := Fintype.card_congr φ.toEquiv
  rcases (by omega : Fintype.card V₁ = 0 ∨ Fintype.card V₁ = 1 ∨
      Fintype.card V₁ = 2 ∨ 3 ≤ Fintype.card V₁) with h0 | h1 | h2 | h3
  · have : IsEmpty V₁ := Fintype.card_eq_zero_iff.mp h0
    have : IsEmpty V₂ := Fintype.card_eq_zero_iff.mp (hcard ▸ h0)
    exact ⟨fun h ↦ (not_isHamiltonian_of_isEmpty h).elim,
      fun h ↦ (not_isHamiltonian_of_isEmpty h).elim⟩
  · exact ⟨fun _ ↦ .of_card_eq_one (hcard ▸ h1), fun _ ↦ .of_card_eq_one h1⟩
  · exact ⟨fun h ↦ (not_isHamiltonian_of_card_eq_two h2 h).elim,
      fun h ↦ (not_isHamiltonian_of_card_eq_two (hcard ▸ h2) h).elim⟩
  · rw [isHamiltonian_iff_cycleGraph_isContained h3,
      isHamiltonian_iff_cycleGraph_isContained (hcard ▸ h3), hcard]
    exact isContained_congr_right φ

/-- A finite graph `H` admitting a cyclic vertex listing of length `≥ 3` covering all vertices
is Hamiltonian. -/
theorem isHamiltonian_of_cyclic_list {W : Type u} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} (L : List W) (hN : 3 ≤ L.length) (hnodup : L.Nodup)
    (hall : ∀ w : W, w ∈ L)
    (hchain : ∀ k : ℕ, (hk : k + 1 < L.length) → H.Adj L[k] L[k + 1])
    (hwrap : H.Adj L[L.length - 1] L[0]) :
    H.IsHamiltonian := by
  set N := L.length
  let fn : Fin N → W := fun i ↦ L[i.1]
  have hinj : Function.Injective fn := fun i j hij ↦ by
    have h := (List.nodup_iff_injective_get.mp hnodup) hij
    exact Fin.ext (by simpa using congrArg Fin.val h)
  have hsurj : Function.Surjective fn := fun w ↦ by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (hall w)
    exact ⟨⟨i, hi⟩, rfl⟩
  let eqv : Fin N ≃ W := Equiv.ofBijective fn ⟨hinj, hsurj⟩
  have hcard : Fintype.card W = N := by simpa using (Fintype.card_congr eqv).symm
  have : NeZero N := ⟨by omega⟩
  have h1lt : 1 < N := by omega
  have h1val : (1 : Fin N).val = 1 := Nat.mod_eq_of_lt h1lt
  have hstep : ∀ i : Fin N, H.Adj (eqv i) (eqv (i + 1)) := fun i ↦ by
    change H.Adj L[i.1] L[(i + 1).1]
    have hval : (i + 1).1 = (i.1 + 1) % N := by rw [Fin.val_add, h1val]
    by_cases hlt : i.1 + 1 < N
    · have hmod : (i + 1).1 = i.1 + 1 := hval.trans (Nat.mod_eq_of_lt hlt)
      simp only [hmod]; exact hchain i.1 hlt
    · have heq : i.1 + 1 = N := by omega
      have hi : i.1 = N - 1 := by omega
      have hmod : (i + 1).1 = 0 := by rw [hval, heq, Nat.mod_self]
      simp only [hi, hmod]; exact hwrap
  rw [isHamiltonian_iff_cycleGraph_isContained (by omega), hcard, isContained_iff_exists_le_comap]
  refine ⟨eqv.toEmbedding, fun a b hab ↦ ?_⟩
  change H.Adj (eqv a) (eqv b)
  rw [cycleGraph_adj'] at hab
  rcases hab with h | h
  · have ha : a = b + 1 := by
      calc a = (a - b) + b := (sub_add_cancel a b).symm
        _ = 1 + b := by rw [Fin.ext (h.trans h1val.symm)]
        _ = b + 1 := add_comm 1 b
    rw [ha]; exact (hstep b).symm
  · have hb : b = a + 1 := by
      calc b = (b - a) + a := (sub_add_cancel b a).symm
        _ = 1 + a := by rw [Fin.ext (h.trans h1val.symm)]
        _ = a + 1 := add_comm 1 a
    rw [hb]; exact hstep a

private lemma walk_edges_getElem {W : Type u} {H : SimpleGraph W} {a b : W}
    (p : H.Walk a b) (i : ℕ) (hi : i < p.edges.length) :
    p.edges[i] = s(p.getVert i, p.getVert (i + 1)) := by
  induction p generalizing i with
  | nil => simp at hi
  | @cons x y z hxy q ih =>
    cases i with
    | zero => simp [Walk.edges_cons, Walk.getVert_zero, Walk.getVert_cons_succ]
    | succ k =>
      simp only [Walk.edges_cons, List.length_cons] at hi
      simpa [Walk.edges_cons, Walk.getVert_cons_succ] using ih k (by omega)

private lemma list_isChain_append_singleton {α : Type*} {R : α → α → Prop}
    {l₁ l₂ : List α} {z : α} (h₂ : l₂ ≠ [])
    (h1 : (l₁ ++ [l₂.head h₂]).IsChain R) (h2 : (l₂ ++ [z]).IsChain R) :
    (l₁ ++ l₂ ++ [z]).IsChain R := by
  induction l₁ with
  | nil => simpa using h2
  | cons a t ih =>
    cases t with
    | nil =>
      cases l₂ with
      | nil => exact (h₂ rfl).elim
      | cons b s =>
        have h1' : R a b := by
          simpa [List.singleton_append, List.head_cons, List.isChain_cons_cons] using h1
        change List.IsChain R (a :: (b :: s ++ [z]))
        exact List.isChain_cons_cons.mpr ⟨h1', h2⟩
    | cons a' t' =>
      simp only [List.cons_append, List.isChain_cons_cons] at h1 ⊢
      exact ⟨h1.1, ih h1.2⟩

private lemma finRange_drop_eq {m k : ℕ} (hk : k < m) :
    (List.finRange m).drop k = ⟨k, hk⟩ :: (List.finRange m).drop (k + 1) := by
  have hlen : k < (List.finRange m).length := by simp [hk]
  rw [List.drop_eq_getElem_cons hlen]
  simp

/-- **Harary–Nash-Williams theorem**: if `H` has at least `3` edges and admits a dominating closed
trail `T` (every edge of `H` meets `T.support`), then `H.lineGraph` is Hamiltonian. -/
theorem isHamiltonian_lineGraph_of_dominating_closed_trail {W : Type u} [Fintype W]
    [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (hcard : 3 ≤ Fintype.card H.edgeSet) {u₀ : W}
    (T : H.Walk u₀ u₀) (hT : T.IsTrail)
    (hdom : ∀ e : H.edgeSet, ∃ v ∈ T.support, v ∈ (e : Sym2 W)) :
    H.lineGraph.IsHamiltonian := by
  rcases Nat.eq_zero_or_pos T.length with hlen0 | hm_pos
  · have hnil : T.Nil := Walk.length_eq_zero_iff.mp hlen0
    have hsupp : T.support = [u₀] := Walk.nil_iff_support_eq.mp hnil
    have hu₀ : ∀ e : H.edgeSet, u₀ ∈ (e : Sym2 W) := fun e ↦ by
      obtain ⟨v, hv, hve⟩ := hdom e
      rw [hsupp, List.mem_singleton] at hv
      rwa [← hv]
    have htop : H.lineGraph = ⊤ := by
      ext e₁ e₂
      simp only [top_adj, lineGraph_adj_iff_exists]
      exact ⟨fun h ↦ h.1, fun hne ↦ ⟨hne, u₀, hu₀ e₁, hu₀ e₂⟩⟩
    rw [htop]
    exact isHamiltonian_top hcard
  · set m := T.length
    let eT : Fin m → H.edgeSet := fun i ↦
      ⟨s(T.getVert i.1, T.getVert (i.1 + 1)), T.adj_getVert_succ i.isLt⟩
    have heT_inj : Function.Injective eT := fun i j hij ↦ by
      have hlen_e : T.edges.length = m := T.length_edges
      have hi : i.1 < T.edges.length := by omega
      have hj : j.1 < T.edges.length := by omega
      have heq : T.edges[i.1] = T.edges[j.1] := by
        rw [walk_edges_getElem T i.1 hi, walk_edges_getElem T j.1 hj]
        exact congrArg Subtype.val hij
      have hidx := (List.nodup_iff_injective_get.mp hT.edges_nodup) heq
      exact Fin.ext (by simpa using congrArg Fin.val hidx)
    have hex_idx : ∀ e : H.edgeSet, ∃ i : Fin m, T.getVert (i.1 + 1) ∈ (e : Sym2 W) := fun e ↦ by
      obtain ⟨v, hv, hve⟩ := hdom e
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hv
      rw [Walk.support_getElem_eq_getVert] at hve
      rw [Walk.length_support] at hk
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · refine ⟨⟨m - 1, by omega⟩, ?_⟩
        have hm1 : m - 1 + 1 = m := by omega
        rw [hm1, Walk.getVert_length]
        simpa [Walk.getVert_zero] using hve
      · refine ⟨⟨k - 1, by omega⟩, ?_⟩
        have hk1 : k - 1 + 1 = k := by omega
        rwa [hk1]
    let owner : H.edgeSet → Fin m := fun e ↦ Classical.choose (hex_idx e)
    have howner : ∀ e : H.edgeSet, T.getVert ((owner e).1 + 1) ∈ (e : Sym2 W) :=
      fun e ↦ Classical.choose_spec (hex_idx e)
    let ET : Finset H.edgeSet := Finset.univ.image eT
    let R : Finset H.edgeSet := Finset.univ \ ET
    let extra : Fin m → List H.edgeSet := fun i ↦ (R.filter fun e ↦ owner e = i).toList
    let block : Fin m → List H.edgeSet := fun i ↦ eT i :: extra i
    let L : List H.edgeSet := (List.finRange m).flatMap block
    have hmem_extra : ∀ {i : Fin m} {e : H.edgeSet},
        e ∈ extra i ↔ e ∈ R ∧ owner e = i := fun {i e} ↦ by
      simp [extra]
    have hblock_nodup : ∀ i : Fin m, (block i).Nodup := fun i ↦ by
      rw [List.nodup_cons]
      refine ⟨fun hm ↦ ?_, Finset.nodup_toList _⟩
      have hR := (hmem_extra.mp hm).1
      exact (Finset.mem_sdiff.mp hR).2 (Finset.mem_image_of_mem eT (Finset.mem_univ i))
    have hblock_disj : ∀ {i j : Fin m}, i ≠ j → List.Disjoint (block i) (block j) := by
      intro i j hij x hxi hxj
      simp only [block, List.mem_cons, hmem_extra] at hxi hxj
      rcases hxi with rfl | ⟨hxR, hown_i⟩ <;> rcases hxj with heq | ⟨hyR, hown_j⟩
      · exact hij (heT_inj heq)
      · exact (Finset.mem_sdiff.mp hyR).2 (Finset.mem_image_of_mem eT (Finset.mem_univ i))
      · subst heq
        exact (Finset.mem_sdiff.mp hxR).2 (Finset.mem_image_of_mem eT (Finset.mem_univ j))
      · exact hij (hown_i.symm.trans hown_j)
    have hL_nodup : L.Nodup := by
      rw [List.nodup_flatMap]
      exact ⟨fun i _ ↦ hblock_nodup i,
        (List.nodup_finRange m).imp fun {i j} hij ↦ hblock_disj hij⟩
    have hL_all : ∀ e : H.edgeSet, e ∈ L := fun e ↦ by
      rw [List.mem_flatMap]
      by_cases he : e ∈ ET
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp he
        exact ⟨i, List.mem_finRange i, List.mem_cons_self⟩
      · have heR : e ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ e, he⟩
        exact ⟨owner e, List.mem_finRange _,
          List.mem_cons_of_mem _ (hmem_extra.mpr ⟨heR, rfl⟩)⟩
    have hL_len : 3 ≤ L.length := by
      have hcard_le : Fintype.card H.edgeSet ≤ L.length := by
        have hsub : (Finset.univ : Finset H.edgeSet) ⊆ L.toFinset :=
          fun e _ ↦ List.mem_toFinset.mpr (hL_all e)
        have hle := Finset.card_le_card hsub
        rw [Finset.card_univ, List.toFinset_card_of_nodup hL_nodup] at hle
        exact hle
      omega
    let Rshare : H.edgeSet → H.edgeSet → Prop :=
      fun a b ↦ ∃ w : W, w ∈ (a : Sym2 W) ∧ w ∈ (b : Sym2 W)
    have hblock_w : ∀ (i : Fin m) (e : H.edgeSet),
        e ∈ block i → T.getVert (i.1 + 1) ∈ (e : Sym2 W) := by
      intro i e he
      rcases List.mem_cons.mp he with rfl | hextra
      · exact Sym2.mem_mk_right _ _
      · have h := howner e
        rwa [(hmem_extra.mp hextra).2] at h
    have hnext_w : ∀ i : Fin m,
        T.getVert (i.1 + 1) ∈ (eT ⟨(i.1 + 1) % m, Nat.mod_lt _ hm_pos⟩ : Sym2 W) := by
      intro i
      by_cases hlt : i.1 + 1 < m
      · simp only [Nat.mod_eq_of_lt hlt, eT]
        exact Sym2.mem_mk_left _ _
      · have heq : i.1 + 1 = m := by omega
        change T.getVert (i.1 + 1) ∈ (eT ⟨(i.1 + 1) % m, Nat.mod_lt _ hm_pos⟩).1
        simp only [heq, Nat.mod_self, eT]
        rw [show m = T.length from rfl, Walk.getVert_length]
        exact Sym2.mem_iff.mpr (.inl (Walk.getVert_zero T).symm)
    have hsingle_chain : ∀ (l : List H.edgeSet) (w : W) (z : H.edgeSet),
        (∀ x ∈ l, w ∈ (x : Sym2 W)) → w ∈ (z : Sym2 W) → (l ++ [z]).IsChain Rshare := by
      intro l w z hl hz
      induction l with
      | nil => exact List.isChain_singleton z
      | cons a t ih =>
        cases t with
        | nil =>
          simp only [List.singleton_append, List.isChain_cons_cons, List.isChain_singleton,
            and_true]
          exact ⟨w, hl a List.mem_cons_self, hz⟩
        | cons b s =>
          rw [List.cons_append, List.cons_append, List.isChain_cons_cons]
          exact ⟨⟨w, hl a List.mem_cons_self,
              hl b (List.mem_cons_of_mem _ List.mem_cons_self)⟩,
            ih fun x hx ↦ hl x (List.mem_cons_of_mem _ hx)⟩
    have htail_chain : ∀ k : ℕ, k ≤ m →
        (((List.finRange m).drop k).flatMap block ++ [eT ⟨0, hm_pos⟩]).IsChain Rshare := by
      intro k hk
      obtain ⟨d, hd⟩ : ∃ d, k + d = m := ⟨m - k, by omega⟩
      induction d generalizing k with
      | zero =>
        have hk_eq : k = m := by omega
        subst hk_eq
        have hdrop_m : (List.finRange m).drop m = [] := by simp
        rw [hdrop_m, List.flatMap_nil, List.nil_append]
        exact List.isChain_singleton _
      | succ d ih =>
        have hk_lt : k < m := by omega
        rw [finRange_drop_eq hk_lt, List.flatMap_cons]
        rcases Nat.eq_zero_or_pos d with rfl | hd_pos
        · have hk1 : k + 1 = m := by omega
          have hdrop_end : (List.finRange m).drop (k + 1) = [] := by simp [hk1]
          rw [hdrop_end, List.flatMap_nil, List.append_nil]
          have hmod0 : (k + 1) % m = 0 := by rw [hk1, Nat.mod_self]
          have hz := hnext_w ⟨k, hk_lt⟩
          simp only [hmod0] at hz
          exact hsingle_chain _ _ _ (hblock_w ⟨k, hk_lt⟩) hz
        · have hk1_lt : k + 1 < m := by omega
          let tailL := ((List.finRange m).drop (k + 1)).flatMap block
          have htail_eq : tailL =
              eT ⟨k + 1, hk1_lt⟩ :: extra ⟨k + 1, hk1_lt⟩ ++
                ((List.finRange m).drop (k + 2)).flatMap block := by
            simp only [tailL, finRange_drop_eq hk1_lt, List.flatMap_cons, block, List.cons_append]
          have htail_ne : tailL ≠ [] := by simp [htail_eq]
          have hhead : tailL.head htail_ne = eT ⟨k + 1, hk1_lt⟩ := by simp [htail_eq]
          refine list_isChain_append_singleton htail_ne ?_ (ih (k + 1) (by omega) (by omega))
          rw [hhead]
          have hz := hnext_w ⟨k, hk_lt⟩
          simp only [Nat.mod_eq_of_lt hk1_lt] at hz
          exact hsingle_chain _ _ _ (hblock_w ⟨k, hk_lt⟩) hz
    have hL_chain : (L ++ [eT ⟨0, hm_pos⟩]).IsChain Rshare := by
      simpa [L] using htail_chain 0 (Nat.zero_le m)
    have hL_eq : L = eT ⟨0, hm_pos⟩ :: (extra ⟨0, hm_pos⟩ ++
        ((List.finRange m).drop 1).flatMap block) := by
      have h0 : (List.finRange m) = ⟨0, hm_pos⟩ :: (List.finRange m).drop 1 := by
        simpa using finRange_drop_eq hm_pos
      change (List.finRange m).flatMap block = _
      rw [h0, List.flatMap_cons]
      rfl
    have hL0 : L[0]'(by omega) = eT ⟨0, hm_pos⟩ := by
      have hget : ∀ {l : List H.edgeSet} {x : H.edgeSet} {xs : List H.edgeSet}
          (h : l = x :: xs) (hl : 0 < l.length), l[0]'hl = x := by
        rintro _ _ _ rfl _; rfl
      exact hget hL_eq (by omega)
    refine isHamiltonian_of_cyclic_list L hL_len hL_nodup hL_all (fun k hk ↦ ?_) ?_
    · have hget_inj := List.nodup_iff_injective_get.mp hL_nodup
      have hne : L[k] ≠ L[k + 1] := fun heq ↦ by
        have h := @hget_inj ⟨k, by omega⟩ ⟨k + 1, hk⟩ heq
        have hv := congrArg Fin.val h
        simp only at hv
        omega
      have hk_app : k + 1 < (L ++ [eT ⟨0, hm_pos⟩]).length := by simp; omega
      have hR : Rshare ((L ++ [eT ⟨0, hm_pos⟩])[k]'(by omega))
          ((L ++ [eT ⟨0, hm_pos⟩])[k + 1]'hk_app) :=
        List.IsChain.getElem hL_chain k hk_app
      rw [List.getElem_append_left (by omega), List.getElem_append_left hk] at hR
      exact lineGraph_adj_iff_exists.mpr ⟨hne, hR⟩
    · have hget_inj := List.nodup_iff_injective_get.mp hL_nodup
      have hne : L[L.length - 1] ≠ L[0] := fun heq ↦ by
        have h := @hget_inj ⟨L.length - 1, by omega⟩ ⟨0, by omega⟩ heq
        have hv := congrArg Fin.val h
        simp only at hv
        omega
      have hk_app : L.length - 1 + 1 < (L ++ [eT ⟨0, hm_pos⟩]).length := by simp; omega
      have hR : Rshare ((L ++ [eT ⟨0, hm_pos⟩])[L.length - 1]'(by omega))
          ((L ++ [eT ⟨0, hm_pos⟩])[L.length - 1 + 1]'hk_app) :=
        List.IsChain.getElem hL_chain (L.length - 1) hk_app
      have h1 : L.length - 1 + 1 = L.length := by omega
      rw [List.getElem_append_left (by omega)] at hR
      have hlast : (L ++ [eT ⟨0, hm_pos⟩])[L.length - 1 + 1]'hk_app = eT ⟨0, hm_pos⟩ := by
        simp [h1]
      rw [hlast, ← hL0] at hR
      exact lineGraph_adj_iff_exists.mpr ⟨hne, hR⟩

/-- If a finite graph `H` on at least `3` vertices is Hamiltonian, then `H.lineGraph` is also
Hamiltonian and `H` has at least `3` edges. -/
theorem isHamiltonian_lineGraph_of_isHamiltonian {W : Type u} [Fintype W]
    [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (hcard : 3 ≤ Fintype.card W) (hH : H.IsHamiltonian) :
    H.lineGraph.IsHamiltonian ∧ 3 ≤ Fintype.card H.edgeSet := by
  obtain ⟨u₀, C, hC⟩ := hH (by omega)
  have hlen : C.length = Fintype.card W := hC.length_eq
  have hle_e : C.length ≤ Fintype.card H.edgeSet := by
    have := hC.isCycle.isTrail.length_le_card_edgeFinset
    rwa [SimpleGraph.edgeFinset_card] at this
  have hcard_e : 3 ≤ Fintype.card H.edgeSet := by omega
  refine ⟨isHamiltonian_lineGraph_of_dominating_closed_trail hcard_e C hC.isCycle.isTrail
    fun e ↦ ?_, hcard_e⟩
  rcases e with ⟨e, _⟩
  induction e using Sym2.ind with | _ a b =>
    exact ⟨a, hC.mem_support a, Sym2.mem_mk_left a b⟩

/-- Every connected finite graph on at most `2` vertices is a path graph. -/
theorem isPathGraph_of_card_le_two {W : Type u} [Fintype W] (H : SimpleGraph W)
    (hconn : H.Connected) (hcard : Fintype.card W ≤ 2) : IsPathGraph H := by
  classical
  have hpos : 1 ≤ Fintype.card W := Fintype.card_pos_iff.mpr hconn.nonempty
  have hacyc : H.IsAcyclic := fun v c hc ↦ by
    have h3 := hc.three_le_length
    have hle : c.support.tail.length ≤ Fintype.card W := hc.support_nodup.length_le_card
    rw [List.length_tail, Walk.length_support] at hle
    omega
  refine isPathGraph_iff_isTree_and_degree_le_two.mpr ⟨⟨hconn, hacyc⟩, fun v ↦ ?_⟩
  have hlt := H.degree_lt_card_verts v
  omega

/-- Every iterated vertex type `iterVerts G t` is finite when `V` is finite. -/
theorem finite_iterVerts_aux {V : Type u} [Finite V] (G : SimpleGraph V) :
    ∀ t : ℕ, Finite (iterVerts G t)
  | 0 => ‹Finite V›
  | t + 1 => by
    rw [iterVerts_succ]
    have := finite_iterVerts_aux G t
    exact Subtype.finite

/-- For any connected finite graph `G` that is not a path graph, no iterated line graph
`iterLineGraph G t` is a path graph. -/
theorem not_isPathGraph_iterLineGraph_aux {V : Type u} [Finite V] (G : SimpleGraph V)
    (hconn : G.Connected) (hnpath : ¬ IsPathGraph G) :
    ∀ t : ℕ, ¬ IsPathGraph (iterLineGraph G t)
  | 0 => hnpath
  | t + 1 => fun hp ↦ by
    classical
    have hne_succ : Nonempty (iterVerts G (t + 1)) := by
      obtain ⟨n, hn, ⟨e⟩⟩ := hp
      exact ⟨e.symm ⟨0, by omega⟩⟩
    have hne_t : Nonempty (iterVerts G t) := by
      obtain ⟨⟨⟨u, _⟩, _⟩⟩ := hne_succ
      exact ⟨u⟩
    have : Finite (iterVerts G t) := finite_iterVerts_aux G t
    have : Finite (iterVerts G (t + 1)) := finite_iterVerts_aux G (t + 1)
    have : Fintype (iterVerts G t) := Fintype.ofFinite _
    have : Fintype (iterVerts G (t + 1)) := Fintype.ofFinite _
    have hconn_t : (iterLineGraph G t).Connected := connected_iterLineGraph hconn t
    have ih := not_isPathGraph_iterLineGraph_aux G hconn hnpath t
    have hacycL := (isPathGraph_iff_isTree_and_degree_le_two.mp hp).1.isAcyclic
    have hdeg2 : ∀ v : iterVerts G t, (iterLineGraph G t).degree v ≤ 2 := fun v ↦ by
      by_contra hgt
      have h3 : 2 < ((iterLineGraph G t).incidentEdgeSetFinset v).card := by
        rw [(iterLineGraph G t).card_incidentEdgeSetFinset_eq_degree v]; omega
      obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp h3
      have ha1 := (iterLineGraph G t).isClique_incidentEdgeSet v (by simpa using ha)
        (by simpa using hb) hab
      have ha2 := (iterLineGraph G t).isClique_incidentEdgeSet v (by simpa using hb)
        (by simpa using hc) hbc
      have ha3 := (iterLineGraph G t).isClique_incidentEdgeSet v (by simpa using hc)
        (by simpa using ha) hac.symm
      let cyc : (iterLineGraph G t).lineGraph.Walk a a := .cons ha1 (.cons ha2 (.cons ha3 .nil))
      exact hacycL cyc ((Walk.cons_isCycle_iff (.cons ha2 (.cons ha3 .nil)) ha1).mpr
        ⟨by simp [hab, hac, hbc, Ne.symm], by simp [hab, hac, hbc, Ne.symm]⟩)
    rcases isPathGraph_or_isCycleGraph_of_degree_le_two hconn_t hdeg2 with hp_t | ⟨m, hm, ⟨isoC⟩⟩
    · exact ih hp_t
    · obtain ⟨n, hn, ⟨e⟩⟩ :=
        (iso_isPathGraph_iff (isoC.lineGraph.trans (lineGraph_cycleGraph_iso hm))).mp hp
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
      have hdeg0 : (SimpleGraph.pathGraph n).degree ⟨0, by omega⟩ ≤ 1 := by
        rw [← card_neighborFinset_eq_degree]
        have hsub : (SimpleGraph.pathGraph n).neighborFinset ⟨0, by omega⟩ ⊆
            ({⟨min 1 (n - 1), by omega⟩} : Finset (Fin n)) := fun w hw ↦ by
          simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj] at hw
          simp only [Finset.mem_singleton, Fin.ext_iff]; have := w.isLt; omega
        exact (Finset.card_le_card hsub).trans (by simp)
      have h2 := SimpleGraph.cycleGraph_degree_three_le (n := k) (v := e.symm ⟨0, by omega⟩)
      rw [e.symm.degree_eq ⟨0, by omega⟩] at h2
      omega

/-- Monotonicity of Hamiltonicity along iterated line graphs for connected non-path finite
graphs. -/
theorem isHamiltonian_iterLineGraph_mono {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hnpath : ¬ IsPathGraph G) {k₀ : ℕ}
    (hk₀ : (iterLineGraph G k₀).IsHamiltonian) {k : ℕ} (hle : k₀ ≤ k) :
    (iterLineGraph G k).IsHamiltonian := by
  have hcard₀ : 3 ≤ Fintype.card (iterVerts G k₀) := by
    have : Nonempty (iterVerts G k₀) := hk₀.nonempty
    have hconn₀ : (iterLineGraph G k₀).Connected := connected_iterLineGraph hconn k₀
    have hnpath₀ := not_isPathGraph_iterLineGraph_aux G hconn hnpath k₀
    by_contra hlt
    exact hnpath₀ (isPathGraph_of_card_le_two _ hconn₀ (by omega))
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  clear hle
  suffices (iterLineGraph G (k₀ + d)).IsHamiltonian ∧ 3 ≤ Fintype.card (iterVerts G (k₀ + d)) from
    this.1
  induction d with
  | zero => exact ⟨hk₀, hcard₀⟩
  | succ d ih =>
    rw [← Nat.add_assoc]
    obtain ⟨hH, hc⟩ := isHamiltonian_lineGraph_of_isHamiltonian ih.2 ih.1
    exact ⟨(isHamiltonian_congr_inst (H := (iterLineGraph G (k₀ + d)).lineGraph)).mp hH, hc⟩

/-! ### 2. Trail-Complement Reduction Lemma -/

/-- Set of vertices in `iterVerts H k` inductively touched by `D` (`k = 0`) or incident to an
element of `trailSet H D (k - 1)` (`k ≥ 1`). -/
def trailSet {W : Type u} (H : SimpleGraph W) (D : Set W) :
    (k : ℕ) → Set (iterVerts H k)
  | 0 => D
  | k + 1 => {e : (iterLineGraph H k).edgeSet |
      ∃ x ∈ trailSet H D k, x ∈ (e : Sym2 (iterVerts H k))}

/-- Definitional expansion of `trailSet` at `0`. -/
theorem trailSet_zero {W : Type u} (H : SimpleGraph W) (D : Set W) :
    trailSet H D 0 = D := by
  rw [trailSet]

/-- Definitional expansion of `trailSet` at `k + 1`. -/
theorem trailSet_succ {W : Type u} (H : SimpleGraph W) (D : Set W) (k : ℕ) :
    trailSet H D (k + 1) = {e : (iterLineGraph H k).edgeSet |
      ∃ x ∈ trailSet H D k, x ∈ (e : Sym2 (iterVerts H k))} := by
  rw [trailSet]
  rfl

/-- Membership characterization for `trailSet` at `0`. -/
@[simp, grind =]
theorem mem_trailSet_zero_iff {W : Type u} (H : SimpleGraph W) (D : Set W) (x : W) :
    x ∈ trailSet H D 0 ↔ x ∈ D := by
  rw [trailSet_zero]
  rfl

/-- Membership characterization for `trailSet` at `k + 1`. -/
@[simp, grind =]
theorem mem_trailSet_succ_iff {W : Type u} (H : SimpleGraph W) (D : Set W) (k : ℕ)
    (e : (iterLineGraph H k).edgeSet) :
    e ∈ trailSet H D (k + 1) ↔
      ∃ x ∈ trailSet H D k, x ∈ (e : Sym2 (iterVerts H k)) := by
  rw [trailSet_succ]
  rfl

private noncomputable def lineGraphInduceComplIso {X : Type u} (M : SimpleGraph X) (S : Set X) :
    M.lineGraph.induce (({e : M.edgeSet | ∃ x ∈ S, x ∈ (e : Sym2 X)} : Set M.edgeSet)ᶜ) ≃g
      (M.induce Sᶜ).lineGraph := by
  let U : Set M.edgeSet := ({e : M.edgeSet | ∃ x ∈ S, x ∈ (e : Sym2 X)} : Set M.edgeSet)ᶜ
  let toE : (M.induce Sᶜ).edgeSet → U :=
    fun ⟨e', he'⟩ ↦ by
      refine ⟨⟨Sym2.map Subtype.val e', ?_⟩, ?_⟩
      · induction e' using Sym2.ind with | _ a b =>
          exact M.mem_edgeSet.mpr ((M.induce Sᶜ).mem_edgeSet.mp he')
      · rintro ⟨x, hxS, hxe⟩
        induction e' using Sym2.ind with | _ a b =>
          rcases Sym2.mem_iff.mp hxe with rfl | rfl
          · exact a.2 hxS
          · exact b.2 hxS
  have hinj : Function.Injective toE := fun a b hab ↦ by
    have h := congrArg (fun z ↦ z.1.1) hab
    exact Subtype.ext (Sym2.map.injective Subtype.val_injective h)
  have hsurj : Function.Surjective toE := by
    rintro ⟨⟨e, he⟩, hcompl⟩
    induction e using Sym2.ind with | _ x y =>
      have hx : x ∈ Sᶜ := fun hxS ↦ hcompl ⟨x, hxS, Sym2.mem_mk_left x y⟩
      have hy : y ∈ Sᶜ := fun hyS ↦ hcompl ⟨y, hyS, Sym2.mem_mk_right x y⟩
      exact ⟨⟨s(⟨x, hx⟩, ⟨y, hy⟩), M.mem_edgeSet.mp he⟩, Subtype.ext (Subtype.ext rfl)⟩
  refine Iso.symm ⟨Equiv.ofBijective toE ⟨hinj, hsurj⟩, fun {a b} ↦ ?_⟩
  change M.lineGraph.Adj (toE a).1 (toE b).1 ↔ (M.induce Sᶜ).lineGraph.Adj a b
  rw [lineGraph_adj_iff_exists, lineGraph_adj_iff_exists]
  constructor
  · rintro ⟨hne, w, hw1, hw2⟩
    have hab : a ≠ b := fun h ↦ hne (congrArg Subtype.val (congrArg toE h))
    rcases a with ⟨ea, hea⟩
    rcases b with ⟨eb, heb⟩
    induction ea using Sym2.ind with | _ a₁ a₂ =>
    induction eb using Sym2.ind with | _ b₁ b₂ =>
      change w ∈ s(a₁.1, a₂.1) at hw1
      change w ∈ s(b₁.1, b₂.1) at hw2
      rcases Sym2.mem_iff.mp hw1 with rfl | rfl <;> rcases Sym2.mem_iff.mp hw2 with h | h
      · exact ⟨hab, a₁, Sym2.mem_mk_left _ _, Subtype.ext h ▸ Sym2.mem_mk_left _ _⟩
      · exact ⟨hab, a₁, Sym2.mem_mk_left _ _, Subtype.ext h ▸ Sym2.mem_mk_right _ _⟩
      · exact ⟨hab, a₂, Sym2.mem_mk_right _ _, Subtype.ext h ▸ Sym2.mem_mk_left _ _⟩
      · exact ⟨hab, a₂, Sym2.mem_mk_right _ _, Subtype.ext h ▸ Sym2.mem_mk_right _ _⟩
  · rintro ⟨hab, z, hz1, hz2⟩
    have hne : (toE a).1 ≠ (toE b).1 := fun h ↦ hab (hinj (Subtype.ext h))
    exact ⟨hne, z.1, Sym2.mem_map.mpr ⟨z, hz1, rfl⟩, Sym2.mem_map.mpr ⟨z, hz2, rfl⟩⟩

private noncomputable def iterInduceComplIso {W : Type u} (H : SimpleGraph W) (D : Set W) :
    (k : ℕ) → (iterLineGraph H k).induce ((trailSet H D k)ᶜ) ≃g iterLineGraph (H.induce Dᶜ) k
  | 0 => Iso.refl
  | k + 1 =>
    (lineGraphInduceComplIso (iterLineGraph H k) (trailSet H D k)).trans
      (iterInduceComplIso H D k).lineGraph

private def spanTouchSubgraph {X : Type u} (M : SimpleGraph X) (S : Set X) : SimpleGraph X where
  Adj x y := M.Adj x y ∧ (x ∈ S ∨ y ∈ S)
  symm := ⟨fun _ _ ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩⟩
  loopless := ⟨fun x ⟨h, _⟩ ↦ M.loopless.irrefl x h⟩

private noncomputable def spanTouchLineGraphIso {X : Type u} (M : SimpleGraph X) (S : Set X) :
    (spanTouchSubgraph M S).lineGraph ≃g
      M.lineGraph.induce {e : M.edgeSet | ∃ x ∈ S, x ∈ (e : Sym2 X)} := by
  let toE : (spanTouchSubgraph M S).edgeSet →
      {e : M.edgeSet | ∃ x ∈ S, x ∈ (e : Sym2 X)} := fun ⟨e, he⟩ ↦ by
    refine ⟨⟨e, ?_⟩, ?_⟩
    · induction e using Sym2.ind with | _ a b =>
        exact M.mem_edgeSet.mpr (((spanTouchSubgraph M S).mem_edgeSet.mp he).1)
    · induction e using Sym2.ind with | _ a b =>
        rcases ((spanTouchSubgraph M S).mem_edgeSet.mp he).2 with ha | hb
        · exact ⟨a, ha, Sym2.mem_mk_left a b⟩
        · exact ⟨b, hb, Sym2.mem_mk_right a b⟩
  have hinj : Function.Injective toE := fun a b hab ↦
    Subtype.ext (congrArg (fun z ↦ z.1.1) hab)
  have hsurj : Function.Surjective toE := by
    rintro ⟨⟨e, he⟩, hex⟩
    refine ⟨⟨e, ?_⟩, Subtype.ext (Subtype.ext rfl)⟩
    induction e using Sym2.ind with | _ a b =>
      obtain ⟨x, hxS, hxe⟩ := hex
      refine (spanTouchSubgraph M S).mem_edgeSet.mpr ⟨M.mem_edgeSet.mp he, ?_⟩
      rcases Sym2.mem_iff.mp hxe with rfl | rfl
      · exact .inl hxS
      · exact .inr hxS
  refine ⟨Equiv.ofBijective toE ⟨hinj, hsurj⟩, fun {a b} ↦ ?_⟩
  change M.lineGraph.Adj (toE a).1 (toE b).1 ↔ (spanTouchSubgraph M S).lineGraph.Adj a b
  rw [lineGraph_adj_iff_exists, lineGraph_adj_iff_exists]
  exact ⟨fun ⟨hne, w, hw1, hw2⟩ ↦ ⟨fun h ↦ hne (congrArg (fun z ↦ (toE z).1) h), w, hw1, hw2⟩,
    fun ⟨hab, w, hw1, hw2⟩ ↦ ⟨fun h ↦ hab (hinj (Subtype.ext h)), w, hw1, hw2⟩⟩

/-- For every `k : ℕ`, the induced subgraph of `L^{k+1}(H)` on `trailSet H D (k + 1)` is
Hamiltonian and has at least `3` vertices whenever `D` is either a vertex of degree `≥ 3` or the
support of a closed trail with `3 ≤ (trailSet H D 1).ncard`. -/
theorem isHamiltonian_induce_trailSet_succ {W : Type u} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj] (D : Set W)
    (hD : (∃ b : W, D = {b} ∧ 3 ≤ H.degree b) ∨
      (∃ (u₀ : W) (T : H.Walk u₀ u₀), T.IsTrail ∧ D = {v | v ∈ T.support} ∧
        3 ≤ (trailSet H D 1).ncard)) :
    ∀ k : ℕ,
      (by classical exact
        ((iterLineGraph H (k + 1)).induce (trailSet H D (k + 1))).IsHamiltonian) ∧
        3 ≤ (trailSet H D (k + 1)).ncard := by
  intro k
  classical
  induction k with
  | zero =>
    let M₀ := spanTouchSubgraph H D
    let iso₀ := spanTouchLineGraphIso H D
    have hcard_eq : Fintype.card M₀.edgeSet = Fintype.card (trailSet H D 1) :=
      (Fintype.card_congr iso₀.toEquiv).trans (Fintype.card_congr (Equiv.refl _))
    rcases hD with ⟨b, rfl, hb3⟩ | ⟨u₀, T, hT, rfl, hcard3⟩
    · have hcard_s1 : 3 ≤ Fintype.card (trailSet H {b} 1) := by
        let S1 : Set H.edgeSet := {e : H.edgeSet | ∃ x ∈ ({b} : Set W), x ∈ (e : Sym2 W)}
        have hinc : H.incidentEdgeSetFinset b ⊆ S1.toFinset := fun e he ↦ by
          rw [Set.mem_toFinset]
          exact ⟨b, rfl, SimpleGraph.mem_incidentEdgeSetFinset_iff.mp he⟩
        have hle := Finset.card_le_card hinc
        rw [H.card_incidentEdgeSetFinset_eq_degree b, Set.toFinset_card] at hle
        exact hb3.trans (hle.trans_eq (Fintype.card_congr (Equiv.refl _)))
      have hcard_m0 : 3 ≤ Fintype.card M₀.edgeSet := by omega
      have hham_m0 : M₀.lineGraph.IsHamiltonian :=
        isHamiltonian_lineGraph_of_dominating_closed_trail hcard_m0 (Walk.nil : M₀.Walk b b)
          Walk.IsTrail.nil fun ⟨e, he⟩ ↦ by
            induction e using Sym2.ind with | _ x y =>
              rcases (M₀.mem_edgeSet.mp he).2 with rfl | rfl
              · exact ⟨x, List.mem_singleton.mpr rfl, Sym2.mem_mk_left x y⟩
              · exact ⟨y, List.mem_singleton.mpr rfl, Sym2.mem_mk_right x y⟩
      refine ⟨?_, ?_⟩
      · have hham_ind := (isHamiltonian_of_iso iso₀).mp hham_m0
        exact (isHamiltonian_congr_inst (H := (iterLineGraph H 1).induce (trailSet H {b} 1))).mp
          hham_ind
      · rwa [Set.ncard_eq_toFinset_card', Set.toFinset_card]
    · have hcard_s1 : 3 ≤ Fintype.card (trailSet H {v | v ∈ T.support} 1) := by
        rwa [Set.ncard_eq_toFinset_card', Set.toFinset_card] at hcard3
      have hcard_m0 : 3 ≤ Fintype.card M₀.edgeSet := by omega
      have hT_edges : ∀ e ∈ T.edges, e ∈ M₀.edgeSet := fun e he ↦ by
        induction e using Sym2.ind with | _ x y =>
          exact M₀.mem_edgeSet.mpr ⟨T.edges_subset_edgeSet he,
            .inl (T.fst_mem_support_of_mem_edges he)⟩
      let T₀ : M₀.Walk u₀ u₀ := T.transfer M₀ hT_edges
      have hT₀_trail : T₀.IsTrail := by simpa [T₀] using hT
      have hham_m0 : M₀.lineGraph.IsHamiltonian :=
        isHamiltonian_lineGraph_of_dominating_closed_trail hcard_m0 T₀ hT₀_trail
          fun ⟨e, he⟩ ↦ by
            induction e using Sym2.ind with | _ x y =>
              rcases (M₀.mem_edgeSet.mp he).2 with hx | hy
              · exact ⟨x, by simpa [T₀] using hx, Sym2.mem_mk_left x y⟩
              · exact ⟨y, by simpa [T₀] using hy, Sym2.mem_mk_right x y⟩
      refine ⟨?_, ?_⟩
      · have hham_ind := (isHamiltonian_of_iso iso₀).mp hham_m0
        exact (isHamiltonian_congr_inst
          (H := (iterLineGraph H 1).induce (trailSet H {v | v ∈ T.support} 1))).mp hham_ind
      · exact hcard3
  | succ k ih =>
    let Gk := iterLineGraph H (k + 1)
    let Sk := trailSet H D (k + 1)
    let Mk := spanTouchSubgraph Gk Sk
    let isok := spanTouchLineGraphIso Gk Sk
    have hcard_sk : 3 ≤ Fintype.card Sk := by
      simpa [Set.ncard_eq_toFinset_card', Set.toFinset_card] using ih.2
    have hham_sk : (Gk.induce Sk).IsHamiltonian :=
      (isHamiltonian_congr_inst (H := Gk.induce Sk)).mp ih.1
    obtain ⟨a₀, C, hC⟩ := hham_sk (by omega)
    let hom : Gk.induce Sk →g Mk := ⟨Subtype.val, fun {x y} hxy ↦ ⟨hxy, .inl x.2⟩⟩
    let C' : Mk.Walk a₀.1 a₀.1 := C.map hom
    have hC'_cyc : C'.IsCycle := hC.isCycle.map Subtype.val_injective
    have hlen : C'.length = Fintype.card Sk := by simp [C', hC.length_eq]
    have hcard_mk : 3 ≤ Fintype.card Mk.edgeSet := by
      have hle := hC'_cyc.isTrail.length_le_card_edgeFinset
      rw [SimpleGraph.edgeFinset_card] at hle
      omega
    have hcard_next : 3 ≤ Fintype.card (trailSet H D (k + 2)) := by
      have h1 : Fintype.card Mk.edgeSet =
          Fintype.card {e : Gk.edgeSet | ∃ x ∈ Sk, x ∈ (e : Sym2 (iterVerts H (k + 1)))} :=
        Fintype.card_congr isok.toEquiv
      have h2 : Fintype.card {e : Gk.edgeSet | ∃ x ∈ Sk, x ∈ (e : Sym2 (iterVerts H (k + 1)))} =
          Fintype.card (trailSet H D (k + 2)) := Fintype.card_congr (Equiv.refl _)
      omega
    have hham_mk : Mk.lineGraph.IsHamiltonian :=
      isHamiltonian_lineGraph_of_dominating_closed_trail hcard_mk C' hC'_cyc.isTrail
        fun ⟨e, he⟩ ↦ by
          induction e using Sym2.ind with | _ x y =>
            rcases (Mk.mem_edgeSet.mp he).2 with hx | hy
            · refine ⟨x, ?_, Sym2.mem_mk_left x y⟩
              rw [Walk.support_map, List.mem_map]
              exact ⟨⟨x, hx⟩, hC.mem_support ⟨x, hx⟩, rfl⟩
            · refine ⟨y, ?_, Sym2.mem_mk_right x y⟩
              rw [Walk.support_map, List.mem_map]
              exact ⟨⟨y, hy⟩, hC.mem_support ⟨y, hy⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · have hham_ind := (isHamiltonian_of_iso isok).mp hham_mk
      exact (isHamiltonian_congr_inst
        (H := (iterLineGraph H (k + 2)).induce (trailSet H D (k + 2)))).mp hham_ind
    · rwa [Set.ncard_eq_toFinset_card', Set.toFinset_card]

private def compPack {X : Type u} (F : SimpleGraph X) (K : F.ConnectedComponent) :
    (m : ℕ) → Σ' f : iterVerts (F.induce K.supp) m → iterVerts F m,
      Function.Injective f ∧
      ∀ a b : iterVerts (F.induce K.supp) m,
        (iterLineGraph (F.induce K.supp) m).Adj a b ↔ (iterLineGraph F m).Adj (f a) (f b)
  | 0 => ⟨Subtype.val, Subtype.val_injective, fun _ _ ↦ Iff.rfl⟩
  | m + 1 =>
    let p := compPack F K m
    let fm : (iterLineGraph (F.induce K.supp) m).edgeSet → (iterLineGraph F m).edgeSet :=
      fun ⟨e, he⟩ ↦ ⟨Sym2.map p.1 e, by
        induction e using Sym2.ind with | _ a b =>
          exact (iterLineGraph F m).mem_edgeSet.mpr
            ((p.2.2 a b).mp ((iterLineGraph (F.induce K.supp) m).mem_edgeSet.mp he))⟩
    have hfm_inj : Function.Injective fm := fun x y hxy ↦
      Subtype.ext (Sym2.map.injective p.2.1 (congrArg Subtype.val hxy))
    ⟨fm, hfm_inj, fun (a b : (iterLineGraph (F.induce K.supp) m).edgeSet) ↦ by
      change (iterLineGraph (F.induce K.supp) m).lineGraph.Adj a b ↔
        (iterLineGraph F m).lineGraph.Adj (fm a) (fm b)
      rw [lineGraph_adj_iff_exists, lineGraph_adj_iff_exists]
      refine ⟨fun ⟨hne, z, hz1, hz2⟩ ↦
        ⟨hfm_inj.ne hne, p.1 z, Sym2.mem_map.mpr ⟨z, hz1, rfl⟩,
          Sym2.mem_map.mpr ⟨z, hz2, rfl⟩⟩,
        fun ⟨hne, w, hw1, hw2⟩ ↦ ?_⟩
      have hab : a ≠ b := fun h ↦ hne (congrArg fm h)
      obtain ⟨z₁, hz₁, rfl⟩ := Sym2.mem_map.mp hw1
      obtain ⟨z₂, hz₂, heq⟩ := Sym2.mem_map.mp hw2
      cases p.2.1 heq
      exact ⟨hab, z₁, hz₁, hz₂⟩⟩

private lemma exists_compPack_surj {X : Type u} (F : SimpleGraph X) (m : ℕ) :
    (∀ (K₁ K₂ : F.ConnectedComponent) (a : iterVerts (F.induce K₁.supp) m)
        (b : iterVerts (F.induce K₂.supp) m),
      (compPack F K₁ m).1 a = (compPack F K₂ m).1 b → K₁ = K₂) ∧
    (∀ z : iterVerts F m, ∃ (K : F.ConnectedComponent) (a : iterVerts (F.induce K.supp) m),
      (compPack F K m).1 a = z) := by
  induction m using Nat.strong_induction_on with | ind m ih =>
    cases m with
    | zero =>
      refine ⟨fun K₁ K₂ a b h ↦ ?_, fun z ↦ ⟨F.connectedComponentMk z, ⟨z, rfl⟩, rfl⟩⟩
      change a.1 = b.1 at h
      have ha : F.connectedComponentMk a.1 = K₁ := a.2
      have hb : F.connectedComponentMk b.1 = K₂ := b.2
      exact ha.symm.trans (h ▸ hb)
    | succ k =>
      obtain ⟨hdisj, hsurj⟩ := ih k (Nat.lt_succ_self k)
      refine ⟨fun K₁ K₂ a b heq ↦ ?_, fun ⟨e, he⟩ ↦ ?_⟩
      · rcases a with ⟨ea, _⟩
        induction ea using Sym2.ind with | _ x₁ x₂ =>
          have hmem : (compPack F K₁ k).1 x₁ ∈ Sym2.map (compPack F K₂ k).1 b.1 := by
            have hval : Sym2.map (compPack F K₁ k).1 s(x₁, x₂) =
                Sym2.map (compPack F K₂ k).1 b.1 := congrArg Subtype.val heq
            rw [← hval]
            exact Sym2.mem_map.mpr ⟨x₁, Sym2.mem_mk_left x₁ x₂, rfl⟩
          obtain ⟨y₁, -, hy₁⟩ := Sym2.mem_map.mp hmem
          exact hdisj K₁ K₂ x₁ y₁ hy₁.symm
      · induction e using Sym2.ind with | _ u v =>
          have hadj : (iterLineGraph F k).Adj u v := (iterLineGraph F k).mem_edgeSet.mp he
          obtain ⟨K₁, a, rfl⟩ := hsurj u
          obtain ⟨K₂, b, rfl⟩ := hsurj v
          have hK : K₁ = K₂ := by
            cases k with
            | zero =>
              change F.Adj a.1 b.1 at hadj
              have ha : F.connectedComponentMk a.1 = K₁ := a.2
              have hb : F.connectedComponentMk b.1 = K₂ := b.2
              exact ha.symm.trans ((ConnectedComponent.eq.mpr hadj.reachable).trans hb)
            | succ r =>
              obtain ⟨_, z, hz1, hz2⟩ := lineGraph_adj_iff_exists.mp hadj
              obtain ⟨z₁, -, rfl⟩ := Sym2.mem_map.mp hz1
              obtain ⟨z₂, -, heqz⟩ := Sym2.mem_map.mp hz2
              exact (ih r (by omega)).1 K₁ K₂ z₁ z₂ heqz.symm
          subst hK
          have hadj' : (iterLineGraph (F.induce K₁.supp) k).Adj a b :=
            ((compPack F K₁ k).2.2 a b).mpr hadj
          exact ⟨K₁, ⟨s(a, b), hadj'⟩, Subtype.ext rfl⟩

private lemma isEmpty_iterVerts_pathGraph {r t : ℕ} (hle : r ≤ t) :
    IsEmpty (iterVerts (SimpleGraph.pathGraph r) t) := by
  induction r generalizing t with
  | zero =>
    induction t with
    | zero => exact Fin.isEmpty
    | succ s ihs =>
      refine ⟨fun ⟨e, _⟩ ↦ ?_⟩
      induction e using Sym2.ind with | _ a _ => exact (ihs (Nat.zero_le s)).false a
  | succ r ihr =>
    cases t with
    | zero => omega
    | succ t =>
      have hiso : iterLineGraph (SimpleGraph.pathGraph (r + 1)) (t + 1) ≃g
          iterLineGraph (SimpleGraph.pathGraph r) t :=
        (iterLineGraphLineGraphIso (SimpleGraph.pathGraph (r + 1)) t).trans
          (isoIterLineGraph (lineGraph_pathGraph_iso r) t)
      have hemp := ihr (by omega : r ≤ t)
      exact ⟨fun z ↦ hemp.false (hiso z)⟩

/-- The induced subgraph of `F` on any connected component `K.supp` is connected. -/
theorem connected_induce_connectedComponent {X : Type u} (F : SimpleGraph X)
    (K : F.ConnectedComponent) : (F.induce K.supp).Connected := by
  have : Nonempty K.supp := K.nonempty_supp.to_subtype
  refine ⟨fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ ?_⟩
  have hreach : F.Reachable u v := ConnectedComponent.exact (hu.trans hv.symm)
  obtain ⟨p⟩ := hreach
  have hsupp : ∀ w ∈ p.support, w ∈ K.supp := fun w hw ↦ by
    have hrw : F.Reachable u w := p.reachable_of_mem_support p.start_mem_support hw
    exact (ConnectedComponent.eq.mpr hrw).symm.trans hu
  exact ⟨p.induce K.supp hsupp⟩

/-- Vertex degree in an induced subgraph `F.induce S` is bounded above by the degree in `F`. -/
theorem degree_induce_le {X : Type u} [Fintype X] {F : SimpleGraph X}
    [DecidableRel F.Adj] (S : Set X) [Fintype S] [DecidableRel (F.induce S).Adj] (u : S) :
    (F.induce S).degree u ≤ F.degree u.1 := by
  classical
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  refine Finset.card_le_card_of_injOn Subtype.val (fun z hz ↦ ?_)
    fun _ _ _ _ h ↦ Subtype.ext h
  exact (F.mem_neighborFinset u.1 z.1).mpr (((F.induce S).mem_neighborFinset u z).mp hz)

/-- If `F` is acyclic with maximum degree at most `2` and every connected component of `F` has
at most `k + 1` vertices, then `iterVerts F (k + 1)` is empty. -/
theorem isEmpty_iterVerts_of_acyclic_deg_le_two {X : Type u} [Fintype X]
    {F : SimpleGraph X} [DecidableRel F.Adj] (hacyc : F.IsAcyclic)
    (hdeg : ∀ x : X, F.degree x ≤ 2) (k : ℕ)
    (hcomp : ∀ K : F.ConnectedComponent, K.supp.ncard ≤ k + 1) :
    IsEmpty (iterVerts F (k + 1)) := by
  classical
  refine ⟨fun z ↦ ?_⟩
  obtain ⟨K, a, -⟩ := (exists_compPack_surj F (k + 1)).2 z
  have hconnK : (F.induce K.supp).Connected := connected_induce_connectedComponent F K
  have hacycK : (F.induce K.supp).IsAcyclic := fun u c hc ↦
    hacyc (c.map (Embedding.induce K.supp).toHom) (hc.map Subtype.val_injective)
  have hdegK : ∀ u : K.supp, (F.induce K.supp).degree u ≤ 2 := fun u ↦
    (degree_induce_le K.supp u).trans (hdeg u.1)
  have hpK : IsPathGraph (F.induce K.supp) :=
    isPathGraph_iff_isTree_and_degree_le_two.mpr ⟨⟨hconnK, hacycK⟩, hdegK⟩
  obtain ⟨r, _, ⟨isoP⟩⟩ := hpK
  have hr_le : r ≤ k + 1 := by
    have hcard : Fintype.card K.supp = r := by
      simpa using Fintype.card_congr isoP.toEquiv
    have hnc : K.supp.ncard = Fintype.card K.supp := by
      rw [Set.ncard_eq_toFinset_card', Set.toFinset_card]
    have := hcomp K
    omega
  exact (isEmpty_iterVerts_pathGraph hr_le).false ((isoIterLineGraph isoP (k + 1)) a)

private noncomputable def induceUnivIso {X : Type u} (M : SimpleGraph X) :
    M.induce (Set.univ : Set X) ≃g M where
  toFun x := x.1
  invFun x := ⟨x, trivial⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- **Trail-complement reduction lemma**: if `D` is either a single vertex of degree `≥ 3` or the
support of a closed trail covering at least `3` vertices of `L(H)`, and
`iterVerts (H.induce Dᶜ) (k + 1)` is empty, then `iterLineGraph H (k + 1)` is Hamiltonian. -/
theorem isHamiltonian_iterLineGraph_of_trail_compl {W : Type u} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj] (D : Set W)
    (hD : (∃ b : W, D = {b} ∧ 3 ≤ H.degree b) ∨
      (∃ (u₀ : W) (T : H.Walk u₀ u₀), T.IsTrail ∧ D = {v | v ∈ T.support} ∧
        3 ≤ (trailSet H D 1).ncard))
    (k : ℕ) (hemp : IsEmpty (iterVerts (H.induce Dᶜ) (k + 1))) :
    (iterLineGraph H (k + 1)).IsHamiltonian := by
  classical
  have hS_univ : trailSet H D (k + 1) = Set.univ := by
    ext e
    simp only [Set.mem_univ, iff_true]
    by_contra hnot
    rcases e with ⟨s, hs⟩
    induction s using Sym2.ind with | _ a b =>
      have ha : a ∈ (trailSet H D k)ᶜ := fun haS ↦ hnot ⟨a, haS, Sym2.mem_mk_left a b⟩
      have hb : b ∈ (trailSet H D k)ᶜ := fun hbS ↦ hnot ⟨b, hbS, Sym2.mem_mk_right a b⟩
      have hadj_ind : ((iterLineGraph H k).induce (trailSet H D k)ᶜ).Adj ⟨a, ha⟩ ⟨b, hb⟩ :=
        (iterLineGraph H k).mem_edgeSet.mp hs
      have hadj_r := (iterInduceComplIso H D k).map_adj_iff.mpr hadj_ind
      exact hemp.false ⟨s((iterInduceComplIso H D k) ⟨a, ha⟩,
        (iterInduceComplIso H D k) ⟨b, hb⟩), hadj_r⟩
  obtain ⟨hham_ind, -⟩ := isHamiltonian_induce_trailSet_succ D hD k
  rw [hS_univ] at hham_ind
  have hham := (isHamiltonian_of_iso (induceUnivIso (iterLineGraph H (k + 1)))).mp
    (isHamiltonian_congr_inst.mp hham_ind)
  exact (isHamiltonian_congr_inst (H := iterLineGraph H (k + 1))).mp hham

/-! ### 3. Branch Vertices, Cycle Supports, and Small Graphs (`n ≤ 4`) -/

/-- The set `B(H)` of branch vertices of `H`, i.e., vertices of degree at least `3`. -/
noncomputable def branchSet {W : Type u} [Fintype W] (H : SimpleGraph W)
    [DecidableRel H.Adj] : Set W :=
  {v : W | 3 ≤ H.degree v}

/-- Definitional expansion of `branchSet`. -/
theorem branchSet_def {W : Type u} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj] :
    branchSet H = {v : W | 3 ≤ H.degree v} := by
  rw [branchSet]

/-- Membership characterization for `branchSet`. -/
theorem mem_branchSet_iff {W : Type u} [Fintype W] {H : SimpleGraph W}
    [DecidableRel H.Adj] {v : W} : v ∈ branchSet H ↔ 3 ≤ H.degree v := by
  rw [branchSet_def]
  rfl

/-- Membership characterization for the complement `(branchSet H)ᶜ`. -/
theorem mem_branchSetCompl_iff {W : Type u} [Fintype W] {H : SimpleGraph W}
    [DecidableRel H.Adj] {v : W} : v ∈ (branchSet H)ᶜ ↔ H.degree v ≤ 2 := by
  rw [Set.mem_compl_iff, mem_branchSet_iff]
  omega

/-- Every proper nonempty vertex subset `S` of a connected graph has an edge leaving `S`. -/
theorem exists_mem_adj_outside_of_connected {W : Type u} {H : SimpleGraph W}
    (hconn : H.Connected) {S : Set W} (hS : S.Nonempty) (hSc : Sᶜ.Nonempty) :
    ∃ u ∈ S, ∃ v ∈ Sᶜ, H.Adj u v := by
  obtain ⟨u₀, hu₀⟩ := hS
  obtain ⟨v₀, hv₀⟩ := hSc
  obtain ⟨p⟩ := hconn u₀ v₀
  suffices ∀ {a b : W} (q : H.Walk a b), a ∈ S → b ∈ Sᶜ → ∃ u ∈ S, ∃ v ∈ Sᶜ, H.Adj u v from
    this p hu₀ hv₀
  intro a b q
  induction q with
  | nil => intro ha hb; exact (hb ha).elim
  | @cons x y z hxy _ ih =>
    intro hx hz
    by_cases hy : y ∈ S
    · exact ih hy hz
    · exact ⟨x, hx, y, hy, hxy⟩

/-- The `1`-step trail set generated by a cycle's vertex support has cardinality at least `3`. -/
theorem three_le_ncard_trailSet_of_isCycle {W : Type u} [Finite W]
    {H : SimpleGraph W} {u₀ : W} {c : H.Walk u₀ u₀} (hc : c.IsCycle) :
    3 ≤ (trailSet H {v : W | v ∈ c.support} 1).ncard := by
  classical
  let _inst : Fintype W := Fintype.ofFinite W
  let D : Set W := {v : W | v ∈ c.support}
  let toE : {e : Sym2 W // e ∈ c.edges.toFinset} → iterVerts H 1 := fun ⟨e, he⟩ ↦
    (⟨e, c.edges_subset_edgeSet (List.mem_toFinset.mp he)⟩ : (iterLineGraph H 0).edgeSet)
  have hinj : Function.Injective toE := fun ⟨_, _⟩ ⟨_, _⟩ h ↦
    Subtype.ext (congrArg (fun z : iterVerts H 1 ↦ (z.1 : Sym2 W)) h)
  have hsub : c.edges.toFinset.attach.image toE ⊆ (trailSet H D 1).toFinset := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨⟨e, he⟩, -, rfl⟩ := hx
    rw [Set.mem_toFinset]
    change (⟨e, c.edges_subset_edgeSet (List.mem_toFinset.mp he)⟩ :
      (iterLineGraph H 0).edgeSet) ∈ trailSet H D 1
    rw [mem_trailSet_succ_iff]
    rw [List.mem_toFinset] at he
    induction e using Sym2.ind with | _ a b =>
      exact ⟨a, (mem_trailSet_zero_iff H D a).mpr (c.fst_mem_support_of_mem_edges he),
        Sym2.mem_mk_left a b⟩
  have hcard3 : 3 ≤ c.edges.toFinset.card := by
    rw [List.toFinset_card_of_nodup hc.isTrail.edges_nodup, Walk.length_edges]
    exact hc.three_le_length
  have hle : c.edges.toFinset.card ≤ (trailSet H D 1).ncard := by
    rw [Set.ncard_eq_toFinset_card', ← Finset.card_attach, ← Finset.card_image_of_injective _ hinj]
    exact Finset.card_le_card hsub
  dsimp only [D] at hle
  omega

private lemma cycle_two_nbrs_in_support {W : Type u} {H : SimpleGraph W}
    {u₀ : W} {c : H.Walk u₀ u₀} (hc : c.IsCycle) {v : W} (hv : v ∈ c.support) :
    ∃ a b : W, a ≠ b ∧ a ∈ c.support ∧ b ∈ c.support ∧ H.Adj v a ∧ H.Adj v b := by
  let k := c.length
  have hk3 : 3 ≤ k := hc.three_le_length
  have hnod : c.support.tail.Nodup := hc.support_nodup
  have hget_tail : ∀ j (hj : j < k),
      c.support.tail[j]'(by simp; omega) = c.getVert (j + 1) :=
    fun j hj ↦ by rw [List.getElem_tail, Walk.support_getElem_eq_getVert]
  have hinj : ∀ a b, a < k → b < k → c.getVert (a + 1) = c.getVert (b + 1) → a = b := by
    intro a b ha hb heq
    rw [← hget_tail a ha, ← hget_tail b hb] at heq
    have h := (List.nodup_iff_injective_get.mp hnod) heq
    exact congrArg Fin.val h
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
  rw [Walk.support_getElem_eq_getVert]
  rw [Walk.length_support] at hi
  have hi' : ∃ j < k, c.getVert i = c.getVert j := by
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | heq
    · exact ⟨i, hlt, rfl⟩
    · refine ⟨0, by omega, ?_⟩
      rw [heq]
      rw [Walk.getVert_length, Walk.getVert_zero]
  obtain ⟨j, hj, hj_eq⟩ := hi'
  rw [hj_eq]
  rcases (by omega : j = 0 ∨ j = 1 ∨ (2 ≤ j ∧ j < k)) with rfl | rfl | ⟨hj2, hjk⟩
  · refine ⟨c.getVert 1, c.getVert (k - 1), ?_,
      Walk.getVert_mem_support c 1, Walk.getVert_mem_support c (k - 1), ?_, ?_⟩
    · intro h
      have := hinj 0 (k - 2) (by omega) (by omega)
        (by simpa [show k - 2 + 1 = k - 1 by omega] using h)
      omega
    · simpa [Walk.getVert_zero] using c.adj_getVert_succ (by omega : 0 < c.length)
    · have hadj := (c.adj_getVert_succ (by omega : k - 1 < c.length)).symm
      rw [show k - 1 + 1 = c.length by omega, Walk.getVert_length] at hadj
      rw [Walk.getVert_zero]
      exact hadj
  · refine ⟨c.getVert 0, c.getVert 2, ?_,
      Walk.getVert_mem_support c 0, Walk.getVert_mem_support c 2, ?_, ?_⟩
    · intro h
      have h0k : c.getVert 0 = c.getVert k := by
        change c.getVert 0 = c.getVert c.length
        rw [Walk.getVert_zero, Walk.getVert_length]
      rw [h0k] at h
      have := hinj (k - 1) 1 (by omega) (by omega)
        (by simpa [show k - 1 + 1 = k by omega] using h)
      omega
    · exact (c.adj_getVert_succ (by omega : 0 < c.length)).symm
    · exact c.adj_getVert_succ (by omega : 1 < c.length)
  · refine ⟨c.getVert (j - 1), c.getVert (j + 1), ?_,
      Walk.getVert_mem_support c (j - 1), Walk.getVert_mem_support c (j + 1), ?_, ?_⟩
    · intro h
      have := hinj (j - 2) j (by omega) hjk
        (by simpa [show j - 2 + 1 = j - 1 by omega] using h)
      omega
    · have hadj := c.adj_getVert_succ (by omega : j - 1 < c.length)
      rw [show j - 1 + 1 = j by omega] at hadj
      exact hadj.symm
    · exact c.adj_getVert_succ (by omega : j < c.length)

/-- In a connected graph with at least one branch vertex, every cycle contains a branch vertex. -/
theorem cycle_mem_branchSet_of_nonempty {W : Type u} [Fintype W]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hconn : H.Connected)
    (hB : (branchSet H).Nonempty) {u₀ : W} {c : H.Walk u₀ u₀} (hc : c.IsCycle) :
    ∃ v ∈ c.support, v ∈ branchSet H := by
  classical
  by_contra hno
  push Not at hno
  obtain ⟨b₀, hb₀⟩ := hB
  let S : Set W := {v : W | v ∈ c.support}
  have hb₀_not : b₀ ∈ Sᶜ := fun hm ↦ hno b₀ hm hb₀
  obtain ⟨u, huS, v, hvSc, huv⟩ :=
    exists_mem_adj_outside_of_connected hconn ⟨u₀, c.start_mem_support⟩ ⟨b₀, hb₀_not⟩
  obtain ⟨a, b, hab, haS, hbS, hua, hub⟩ := cycle_two_nbrs_in_support hc huS
  have hdeg2 : H.degree u ≤ 2 := (mem_branchSetCompl_iff).mp (hno u huS)
  have hpair_sub : ({a, b} : Finset W) ⊆ H.neighborFinset u := by
    intro x hx
    rw [SimpleGraph.mem_neighborFinset]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hpair_eq : H.neighborFinset u = {a, b} :=
    (Finset.eq_of_subset_of_card_le hpair_sub (by
      rw [H.card_neighborFinset_eq_degree, Finset.card_pair hab]
      exact hdeg2)).symm
  have hv_mem : v ∈ H.neighborFinset u := (H.mem_neighborFinset u v).mpr huv
  rw [hpair_eq, Finset.mem_insert, Finset.mem_singleton] at hv_mem
  rcases hv_mem with rfl | rfl
  · exact hvSc haS
  · exact hvSc hbS

/-- Deleting all branch vertices of a connected graph with `B(H)` nonempty yields an acyclic
graph. -/
theorem isAcyclic_induce_branchSetCompl {W : Type u} [Fintype W]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hconn : H.Connected)
    (hB : (branchSet H).Nonempty) : (H.induce (branchSet H)ᶜ).IsAcyclic := by
  intro u c hc
  have hc' : (c.map (Embedding.induce (branchSet H)ᶜ).toHom).IsCycle :=
    hc.map Subtype.val_injective
  obtain ⟨v, hv, hvB⟩ := cycle_mem_branchSet_of_nonempty hconn hB hc'
  rw [Walk.support_map, List.mem_map] at hv
  obtain ⟨x, _, rfl⟩ := hv
  exact x.2 hvB

/-- Each connected component of `H[B(H)ᶜ]` induces a tree. -/
theorem isTree_component {W : Type u} [Fintype W]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hconn : H.Connected)
    (hB : (branchSet H).Nonempty) (K : (H.induce (branchSet H)ᶜ).ConnectedComponent) :
    ((H.induce (branchSet H)ᶜ).induce K.supp).IsTree := by
  refine ⟨connected_induce_connectedComponent (H.induce (branchSet H)ᶜ) K, fun u c hc ↦ ?_⟩
  have hc1 : (c.map (Embedding.induce K.supp).toHom).IsCycle := hc.map Subtype.val_injective
  exact isAcyclic_induce_branchSetCompl hconn hB _ hc1

/-- Any component `K` of `H[B(H)ᶜ]` sends at least `1` and at most `2` edges to `B(H)`. -/
theorem card_edges_to_branchSet_bounds {W : Type u} [Fintype W]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hconn : H.Connected)
    (hB : (branchSet H).Nonempty) (K : (H.induce (branchSet H)ᶜ).ConnectedComponent) :
    1 ≤ Nat.card {p : ↥(branchSet H) × K.supp // H.Adj p.1.1 p.2.1.1} ∧
    Nat.card {p : ↥(branchSet H) × K.supp // H.Adj p.1.1 p.2.1.1} ≤ 2 := by
  classical
  rw [Nat.card_eq_fintype_card]
  let S : Set W := {w : W | ∃ x : K.supp, x.1.1 = w}
  obtain ⟨x₀, hx₀⟩ := K.nonempty_supp
  have ⟨b₀, hb₀⟩ := hB
  have hb₀_not : b₀ ∈ Sᶜ := by
    rintro ⟨x, hx⟩
    exact x.1.2 (hx ▸ hb₀)
  obtain ⟨u, huS, v, hvSc, huv⟩ :=
    exists_mem_adj_outside_of_connected hconn ⟨x₀.1, by exact ⟨⟨x₀, hx₀⟩, rfl⟩⟩ ⟨b₀, hb₀_not⟩
  obtain ⟨x₁, hx₁⟩ := huS
  have hvB : v ∈ branchSet H := by
    by_contra hvBc
    have hadj_ind : (H.induce (branchSet H)ᶜ).Adj x₁.1 ⟨v, hvBc⟩ := by
      change H.Adj x₁.1.1 v
      exact hx₁ ▸ huv
    have hvK : (⟨v, hvBc⟩ : ↥((branchSet H)ᶜ)) ∈ K.supp :=
      (ConnectedComponent.mem_supp_iff _ _).mpr
        ((ConnectedComponent.eq.mpr hadj_ind.reachable).symm.trans x₁.2)
    exact hvSc ⟨⟨⟨v, hvBc⟩, hvK⟩, rfl⟩
  have h1 : 1 ≤ Fintype.card {p : ↥(branchSet H) × K.supp // H.Adj p.1.1 p.2.1.1} :=
    Fintype.card_pos_iff.mpr ⟨⟨⟨⟨v, hvB⟩, x₁⟩, (hx₁ ▸ huv).symm⟩⟩
  let K_G := (H.induce (branchSet H)ᶜ).induce K.supp
  have hTreeK : K_G.IsTree := isTree_component hconn hB K
  let degB : K.supp → ℕ :=
    fun x ↦ (Finset.univ.filter fun b : branchSet H ↦ H.Adj b.1 x.1.1).card
  have hsum_degB : Fintype.card {p : ↥(branchSet H) × K.supp // H.Adj p.1.1 p.2.1.1} =
      ∑ x : K.supp, degB x := by
    let eqv : {p : ↥(branchSet H) × K.supp // H.Adj p.1.1 p.2.1.1} ≃
        Σ x : K.supp, {b : branchSet H // H.Adj b.1 x.1.1} :=
      { toFun := fun ⟨⟨b, x⟩, h⟩ ↦ ⟨x, ⟨b, h⟩⟩
        invFun := fun ⟨x, ⟨b, h⟩⟩ ↦ ⟨⟨b, x⟩, h⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
    rw [Fintype.card_congr eqv, Fintype.card_sigma]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp [degB, Fintype.card_subtype]
  have hlocal : ∀ x : K.supp, degB x + K_G.degree x ≤ 2 := fun x ↦ by
    let s₁ : Finset W :=
      (Finset.univ.filter fun b : branchSet H ↦ H.Adj b.1 x.1.1).image Subtype.val
    let s₂ : Finset W := (K_G.neighborFinset x).image (fun z ↦ z.1.1)
    have hs₁_card : s₁.card = degB x :=
      Finset.card_image_of_injective _ Subtype.val_injective
    have hs₂_card : s₂.card = K_G.degree x := by
      rw [← K_G.card_neighborFinset_eq_degree]
      exact Finset.card_image_of_injective _ fun a b h ↦ Subtype.ext (Subtype.ext h)
    have hdisj : Disjoint s₁ s₂ := by
      rw [Finset.disjoint_left]
      rintro w hw₁ hw₂
      rw [Finset.mem_image] at hw₁ hw₂
      obtain ⟨b, -, rfl⟩ := hw₁
      obtain ⟨z, -, hzw⟩ := hw₂
      exact z.1.2 (hzw ▸ b.2)
    have hsub : s₁ ∪ s₂ ⊆ H.neighborFinset x.1.1 := by
      intro w hw
      rw [SimpleGraph.mem_neighborFinset]
      rcases Finset.mem_union.mp hw with hw₁ | hw₂
      · rw [Finset.mem_image] at hw₁
        obtain ⟨b, hb, rfl⟩ := hw₁
        rw [Finset.mem_filter] at hb
        exact hb.2.symm
      · rw [Finset.mem_image] at hw₂
        obtain ⟨z, hz, rfl⟩ := hw₂
        exact (K_G.mem_neighborFinset x z).mp hz
    have hle_nbr : (s₁ ∪ s₂).card ≤ H.degree x.1.1 := by
      rw [← H.card_neighborFinset_eq_degree]
      exact Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, hs₁_card, hs₂_card] at hle_nbr
    have hdeg2 : H.degree x.1.1 ≤ 2 := (mem_branchSetCompl_iff).mp x.1.2
    omega
  have hsum_le : ∑ x : K.supp, (degB x + K_G.degree x) ≤ 2 * Fintype.card K.supp := by
    calc ∑ x : K.supp, (degB x + K_G.degree x)
        ≤ ∑ _x : K.supp, 2 := Finset.sum_le_sum fun x _ ↦ hlocal x
      _ = 2 * Fintype.card K.supp := by simp [mul_comm]
  rw [Finset.sum_add_distrib, ← hsum_degB, K_G.sum_degrees_eq_twice_card_edges] at hsum_le
  have htree_card := hTreeK.card_edgeFinset
  exact ⟨h1, by omega⟩

/-- In a connected graph with at least `2` edges, every edge satisfies `3 ≤ deg(u) + deg(v)`. -/
theorem three_le_degree_add_degree_of_two_edges {W : Type u} [Fintype W]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hconn : H.Connected)
    (h2 : 2 ≤ H.edgeFinset.card) {u v : W} (huv : H.Adj u v) :
    3 ≤ H.degree u + H.degree v := by
  classical
  have hu1 := one_le_degree_of_adj H huv
  have hv1 := one_le_degree_of_adj H huv.symm
  by_contra hlt
  have hu_eq : H.degree u = 1 := by omega
  have hv_eq : H.degree v = 1 := by omega
  have hsub : H.edgeFinset ⊆ {s(u, v)} := fun e he ↦ by
    induction e using Sym2.ind with | _ x y =>
      rw [SimpleGraph.mem_edgeFinset] at he
      have hx : x = u ∨ x = v := by
        obtain ⟨p⟩ := hconn u x
        suffices ∀ {a b : W} (q : H.Walk a b), (a = u ∨ a = v) → (b = u ∨ b = v) from
          this p (Or.inl rfl)
        intro a b q
        induction q with
        | nil => exact id
        | @cons a₁ a₂ _ ha₁₂ _ ih =>
          rintro (rfl | rfl)
          · obtain ⟨_, -, huniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hu_eq
            exact ih (Or.inr ((huniq a₂ ha₁₂).trans (huniq v huv).symm))
          · obtain ⟨_, -, huniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hv_eq
            exact ih (Or.inl ((huniq a₂ ha₁₂).trans (huniq u huv.symm).symm))
      rcases hx with rfl | rfl
      · obtain ⟨_, -, huniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hu_eq
        simp [(huniq y he).trans (huniq v huv).symm]
      · obtain ⟨_, -, huniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hv_eq
        simp [(huniq y he).trans (huniq u huv.symm).symm, Sym2.eq_swap]
  have hcard1 := (Finset.card_le_card hsub).trans (by simp : ({s(u, v)} : Finset _).card ≤ 1)
  omega

/-- No line graph is isomorphic to `clawGraph 3`. -/
theorem not_isClawGraph_lineGraph {W : Type u} (H : SimpleGraph W) :
    ¬ IsClawGraph H.lineGraph := by
  rintro ⟨φ⟩
  let e : H.edgeSet := φ.symm none
  let f : Fin 3 → H.edgeSet := fun i ↦ φ.symm (some i)
  have hadj : ∀ i : Fin 3, H.lineGraph.Adj e (f i) := fun i ↦
    φ.symm.map_adj_iff.mpr (by simp)
  have hnadj : ∀ i j : Fin 3, ¬ H.lineGraph.Adj (f i) (f j) := fun i j h ↦ by
    have h' := φ.symm.map_adj_iff.mp h
    simp at h'
  rcases he_eq : e.1 with ⟨u, v⟩
  have hmem : ∀ i : Fin 3, u ∈ (f i).1 ∨ v ∈ (f i).1 := fun i ↦ by
    obtain ⟨-, z, hze, hzf⟩ := lineGraph_adj_iff_exists.mp (hadj i)
    rw [he_eq, Sym2.mem_iff] at hze
    rcases hze with rfl | rfl
    · exact .inl hzf
    · exact .inr hzf
  have hpair_adj : ∀ {i j : Fin 3}, i ≠ j → ∀ w : W, w ∈ (f i).1 → w ∈ (f j).1 → False := by
    intro i j hij w hi hj
    have hne : f i ≠ f j := fun h ↦ hij (Option.some.inj (φ.symm.injective h))
    exact hnadj i j (lineGraph_adj_iff_exists.mpr ⟨hne, w, hi, hj⟩)
  rcases hmem 0 with h0 | h0 <;> rcases hmem 1 with h1 | h1 <;> rcases hmem 2 with h2 | h2
  · exact hpair_adj (by decide) u h0 h1
  · exact hpair_adj (by decide) u h0 h1
  · exact hpair_adj (by decide) u h0 h2
  · exact hpair_adj (by decide) v h1 h2
  · exact hpair_adj (by decide) u h1 h2
  · exact hpair_adj (by decide) v h0 h2
  · exact hpair_adj (by decide) v h0 h1
  · exact hpair_adj (by decide) v h0 h1

/-- Base case `3 ≤ |V| ≤ 4` for `proposition_eventually_hamiltonian`. -/
theorem isHamiltonian_of_card_three_four {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected) (hnpath : ¬ IsPathGraph G)
    (h3 : 3 ≤ Fintype.card V) (hle4 : Fintype.card V ≤ 4) :
    (iterLineGraph G (Fintype.card V - 3)).IsHamiltonian := by
  classical
  rcases (by omega : Fintype.card V = 3 ∨ Fintype.card V = 4) with hcard3 | hcard4
  · have hdeg : ∀ v : V, G.degree v ≤ 2 := fun v ↦ by
      have := G.degree_lt_card_verts v; omega
    rcases isPathGraph_or_isCycleGraph_of_degree_le_two hconn hdeg with hp | ⟨m, hm, ⟨isoC⟩⟩
    · exact (hnpath hp).elim
    · have hham := (isHamiltonian_of_iso isoC).mpr (SimpleGraph.isHamiltonian_cycleGraph hm)
      rw [hcard3]
      exact (isHamiltonian_congr_inst (H := iterLineGraph G 0)).mp hham
  · have hk_eq : Fintype.card V - 3 = 1 := by omega
    rw [hk_eq]
    by_cases hcyc : IsCycleGraph G
    · obtain ⟨m, hm, ⟨isoC⟩⟩ := hcyc
      have hham0 := (isHamiltonian_of_iso isoC).mpr (SimpleGraph.isHamiltonian_cycleGraph hm)
      exact isHamiltonian_iterLineGraph_mono hconn hnpath
        ((isHamiltonian_congr_inst (H := iterLineGraph G 0)).mp hham0) (by omega)
    · by_cases hclaw : IsClawGraph G
      · obtain ⟨isoCl⟩ := hclaw
        have hiso : iterLineGraph G 1 ≃g SimpleGraph.cycleGraph 3 :=
          (iterLineGraphSuccIso G 0).trans
            ((iterLineGraphZeroIso G).lineGraph.trans
              (isoCl.lineGraph.trans lineGraph_clawGraph_three_iso))
        exact (isHamiltonian_congr_inst (H := iterLineGraph G 1)).mp
          ((isHamiltonian_of_iso hiso).mpr (SimpleGraph.isHamiltonian_cycleGraph (by omega)))
      · have hprol : IsProlific G :=
          isProlific_iff_connected_and_not_path_cycle_claw.mpr ⟨hconn, hnpath, hcyc, hclaw⟩
        have hnacyc : ¬ G.IsAcyclic := fun ha ↦ by
          have htree : G.IsTree := ⟨hconn, ha⟩
          have hc := htree.card_edgeFinset
          have h4 := hprol.2.2
          omega
        obtain ⟨u₀, c, hc⟩ := SimpleGraph.not_isAcyclic_iff_exists_isCycle.mp hnacyc
        have hlen3 : 3 ≤ c.length := hc.three_le_length
        have hlen4 : c.length ≤ 4 := by
          have hle := hc.support_nodup.length_le_card
          rw [List.length_tail, Walk.length_support] at hle
          omega
        rcases (by omega : c.length = 4 ∨ c.length = 3) with hlen_eq4 | hlen_eq3
        · have hham0 : G.IsHamiltonian := by
            rw [SimpleGraph.isHamiltonian_iff_cycleGraph_isContained (by omega), hcard4,
              SimpleGraph.cycleGraph_isContained_iff (by omega)]
            exact ⟨u₀, c, hc, hlen_eq4⟩
          exact isHamiltonian_iterLineGraph_mono hconn hnpath
            ((isHamiltonian_congr_inst (H := iterLineGraph G 0)).mp hham0) (by omega)
        · let D : Set V := {v : V | v ∈ c.support}
          have hD_card : 3 ≤ D.ncard := by
            have hsub : c.support.tail.toFinset ⊆ D.toFinset := fun x hx ↦ by
              rw [Set.mem_toFinset]
              exact List.mem_of_mem_tail (List.mem_toFinset.mp hx)
            have hlen_t : c.support.tail.toFinset.card = 3 := by
              rw [List.toFinset_card_of_nodup hc.support_nodup, List.length_tail,
                Walk.length_support]
              omega
            have hle := Finset.card_le_card hsub
            rw [Set.ncard_eq_toFinset_card']
            omega
          have hDc_card : Fintype.card ↥(Dᶜ) ≤ 1 := by
            have hcmp := Set.ncard_compl D
            rw [Nat.card_eq_fintype_card, hcard4] at hcmp
            rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
            omega
          have hemp : IsEmpty (iterVerts (G.induce Dᶜ) 1) := by
            refine ⟨fun ⟨e, he⟩ ↦ ?_⟩
            induction e using Sym2.ind with | _ a b =>
              have hne : a ≠ b := ((G.induce Dᶜ).mem_edgeSet.mp he).ne
              have : Subsingleton ↥(Dᶜ) := Fintype.card_le_one_iff_subsingleton.mp hDc_card
              exact hne (Subsingleton.elim (α := ↥(Dᶜ)) a b)
          have h3trail : 3 ≤ (trailSet G D 1).ncard := three_le_ncard_trailSet_of_isCycle hc
          have hham := isHamiltonian_iterLineGraph_of_trail_compl D
            (.inr ⟨u₀, c, hc.isTrail, rfl, h3trail⟩) 0 hemp
          exact (isHamiltonian_congr_inst (H := iterLineGraph G 1)).mp hham

end Papers.arxiv_2602_09585
