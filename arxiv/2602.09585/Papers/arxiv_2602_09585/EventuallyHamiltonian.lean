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

import Papers.arxiv_2602_09585.Preliminaries
import Papers.arxiv_2602_09585.EventuallyHamiltonianTools
import Papers.arxiv_2602_09585.EventuallyHamiltonianCliqueCycle

/-!
# Eventual Hamiltonicity of Iterated Line Graphs

This module proves Proposition `prop:eventually-hamiltonian` (Chartrand 1968) from Section 1 of
Aryan Sanghi, Anubhav Dhar, and Sudeshna Kolay,
*"On Euler Paths and the Maximum Degree Growth of Iterated Higher Order Line Graphs"*
(`arXiv:2602.09585v1`), under standard Lean axioms: for every connected finite graph `G` on `n`
vertices that is not a path graph, the `k`-th iterated line graph `L^k(G)` is Hamiltonian for all
`k ≥ n - 3`.

## Main declarations

- `proposition_eventually_hamiltonian`: for every connected finite graph `G` on `n` vertices with
  `¬ IsPathGraph G` and every `k ≥ n - 3`, `(iterLineGraph G k).IsHamiltonian`.

## Source correspondence

- `Source_Files/Introduction.tex:27-30`:
  `proposition_eventually_hamiltonian`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_09585

open SimpleGraph

universe u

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

/-! ### 1. Single Branch Vertex Case (`|B| = 1`) -/

private lemma isHamiltonian_of_ncard_branchSet_eq_one {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected) (h5 : 5 ≤ Fintype.card V)
    (hB1 : (branchSet G).ncard = 1) :
    (iterLineGraph G (Fintype.card V - 3)).IsHamiltonian := by
  classical
  obtain ⟨b, hb_eq⟩ := Set.ncard_eq_one.mp hB1
  have hbB : b ∈ branchSet G := by rw [hb_eq]; exact Set.mem_singleton b
  have hb3 : 3 ≤ G.degree b := (mem_branchSet_iff).mp hbB
  have hdeg_compl : ∀ x ∈ ({b} : Set V)ᶜ, G.degree x ≤ 2 := fun x hx ↦ by
    have hxc : x ∈ (branchSet G)ᶜ := by rw [hb_eq]; exact hx
    exact (mem_branchSetCompl_iff).mp hxc
  have hn_eq : Fintype.card V - 3 = (Fintype.card V - 4) + 1 := by omega
  rw [hn_eq]
  by_cases hacyc : G.IsAcyclic
  · have hacyc_compl : (G.induce ({b} : Set V)ᶜ).IsAcyclic := fun u c hc ↦
      hacyc (c.map (Embedding.induce _).toHom) (hc.map Subtype.val_injective)
    have hdeg_ind : ∀ x : ↥(({b} : Set V)ᶜ), (G.induce ({b} : Set V)ᶜ).degree x ≤ 2 := fun x ↦
      (degree_induce_le _ x).trans (hdeg_compl x.1 x.2)
    have hcomp_bound : ∀ K : (G.induce ({b} : Set V)ᶜ).ConnectedComponent,
        K.supp.ncard ≤ (Fintype.card V - 4) + 1 := fun K ↦ by
      let S : Set V := {v : V | ∃ x : K.supp, x.1.1 = v}
      obtain ⟨x₀, hx₀⟩ := K.nonempty_supp
      have hb_not : b ∈ Sᶜ := fun ⟨x, hx⟩ ↦ x.1.2 hx
      obtain ⟨u, huS, v, hvSc, huv⟩ :=
        exists_mem_adj_outside_of_connected hconn ⟨x₀.1, by exact ⟨⟨x₀, hx₀⟩, rfl⟩⟩ ⟨b, hb_not⟩
      obtain ⟨w₀, hw₀⟩ := huS
      have hv_eq : v = b := by
        by_contra hvb
        have hadj_ind : (G.induce ({b} : Set V)ᶜ).Adj w₀.1 ⟨v, hvb⟩ := by
          change G.Adj w₀.1.1 v
          exact hw₀ ▸ huv
        have hvK : (⟨v, hvb⟩ : ↥(({b} : Set V)ᶜ)) ∈ K.supp :=
          (ConnectedComponent.mem_supp_iff _ _).mpr
            ((ConnectedComponent.eq.mpr hadj_ind.reachable).symm.trans w₀.2)
        exact hvSc ⟨⟨⟨v, hvb⟩, hvK⟩, rfl⟩
      subst v
      have hw₀_adj : G.Adj b u := hw₀ ▸ huv.symm
      have hu_mem : u ∈ G.neighborFinset b := (G.mem_neighborFinset b u).mpr hw₀_adj
      have h2le : 2 ≤ (G.neighborFinset b \ {u}).card := by
        rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hu_mem,
          G.card_neighborFinset_eq_degree b]
        omega
      obtain ⟨w₁, hw₁, w₂, hw₂, hw₁₂⟩ :=
        Finset.one_lt_card.mp (Nat.lt_of_lt_of_le (by decide) h2le)
      rw [Finset.mem_sdiff, Finset.mem_singleton, G.mem_neighborFinset] at hw₁ hw₂
      have hw_not_S : ∀ w : V, G.Adj b w → w ≠ u → w ∉ S := by
        intro w hbw hwu ⟨x, hxw⟩
        have hconnK := connected_induce_connectedComponent (G.induce ({b} : Set V)ᶜ) K
        obtain ⟨q0⟩ := hconnK w₀ x
        let p0 := q0.toPath
        let e1 : (G.induce ({b} : Set V)ᶜ).induce K.supp ↪g G.induce ({b} : Set V)ᶜ :=
          Embedding.induce K.supp
        let e2 : G.induce ({b} : Set V)ᶜ ↪g G := Embedding.induce ({b} : Set V)ᶜ
        let q0_map := (p0.1.map e1.toHom).map e2.toHom
        let hw₀' : e2.toHom (e1.toHom w₀) = u := hw₀
        let hxw' : e2.toHom (e1.toHom x) = w := hxw
        let q : G.Walk u w := q0_map.copy hw₀' hxw'
        have hq_path : q.IsPath := by
          have h1 : q0_map.IsPath :=
            (p0.2.map (f := e1.toHom) Subtype.val_injective).map
              (f := e2.toHom) Subtype.val_injective
          rw [Walk.isPath_def]
          dsimp only [q]
          rw [Walk.support_copy]
          exact h1.support_nodup
        have hb_not_q : b ∉ q.support := by
          intro hbm
          dsimp only [q] at hbm
          rw [Walk.support_copy, Walk.support_map, List.mem_map] at hbm
          obtain ⟨y, _, hyb⟩ := hbm
          exact y.2 hyb
        let p' : G.Walk u b := q.concat hbw.symm
        have hp'_path : p'.IsPath := by
          rw [Walk.isPath_def, Walk.support_concat, List.nodup_append]
          refine ⟨hq_path.support_nodup, List.nodup_singleton b, fun a ha c hc ↦ ?_⟩
          rw [List.mem_singleton] at hc
          subst hc
          exact fun h ↦ hb_not_q (h ▸ ha)
        have h_not_edge : s(b, u) ∉ p'.edges := by
          rw [Walk.edges_concat, List.concat_eq_append, List.mem_append, List.mem_singleton]
          rintro (hqe | heq)
          · exact hb_not_q (Walk.fst_mem_support_of_mem_edges _ hqe)
          · rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact hbw.ne h1
            · exact hwu h2.symm
        exact hacyc (Walk.cons hw₀_adj p')
          ((Walk.cons_isCycle_iff p' hw₀_adj).mpr ⟨hp'_path, h_not_edge⟩)
      have hsub_compl : ({b, w₁, w₂} : Finset V) ⊆ S.toFinsetᶜ := by
        intro z hz
        rw [Finset.mem_compl, Set.mem_toFinset]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | hz_eq | hz_eq
        · exact hb_not
        · rw [hz_eq]; exact hw_not_S w₁ hw₁.1 hw₁.2
        · rw [hz_eq]; exact hw_not_S w₂ hw₂.1 hw₂.2
      have hcard3 : 3 ≤ ({b, w₁, w₂} : Finset V).card := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair hw₁₂]
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hw₁.1.ne, hw₂.1.ne⟩
      have hSeq : S = (fun x : ↥(({b} : Set V)ᶜ) ↦ x.1) '' K.supp := by
        dsimp only [S]
        ext v
        simp
      have hS_nc : S.ncard = K.supp.ncard := by
        rw [hSeq, Set.ncard_image_of_injective K.supp Subtype.val_injective]
      have hcompl_card : S.toFinsetᶜ.card = Fintype.card V - K.supp.ncard := by
        rw [Finset.card_compl, ← Set.ncard_eq_toFinset_card', hS_nc]
      have := hcard3.trans (Finset.card_le_card hsub_compl)
      omega
    have hemp := isEmpty_iterVerts_of_acyclic_deg_le_two hacyc_compl hdeg_ind
      (Fintype.card V - 4) hcomp_bound
    exact isHamiltonian_iterLineGraph_of_trail_compl {b} (.inl ⟨b, rfl, hb3⟩)
      (Fintype.card V - 4) hemp
  · obtain ⟨u₀, c, hc⟩ := SimpleGraph.not_isAcyclic_iff_exists_isCycle.mp hacyc
    obtain ⟨v, hv_supp, hvB⟩ := cycle_mem_branchSet_of_nonempty hconn ⟨b, hbB⟩ hc
    have hvb : v = b := by rw [hb_eq] at hvB; exact hvB
    subst v
    let D : Set V := {x : V | x ∈ c.support}
    have hDc_sub : Dᶜ ⊆ (branchSet G)ᶜ := fun x hx hxB ↦ by
      rw [hb_eq, Set.mem_singleton_iff] at hxB
      exact hx (hxB ▸ hv_supp)
    have hacyc_compl : (G.induce Dᶜ).IsAcyclic := fun u c' hc' ↦ by
      have hc'_map : (c'.map (Embedding.induce Dᶜ).toHom).IsCycle :=
        hc'.map Subtype.val_injective
      obtain ⟨w, hw, hwB⟩ := cycle_mem_branchSet_of_nonempty hconn ⟨b, hbB⟩ hc'_map
      rw [Walk.support_map, List.mem_map] at hw
      obtain ⟨y, _, rfl⟩ := hw
      exact hDc_sub y.2 hwB
    have hdeg_ind : ∀ x : ↥(Dᶜ), (G.induce Dᶜ).degree x ≤ 2 := fun x ↦
      (degree_induce_le Dᶜ x).trans ((mem_branchSetCompl_iff).mp (hDc_sub x.2))
    have hD_card : 3 ≤ D.ncard := by
      have hsub : c.support.tail.toFinset ⊆ D.toFinset := fun x hx ↦ by
        rw [Set.mem_toFinset]
        exact List.mem_of_mem_tail (List.mem_toFinset.mp hx)
      have hlen_t : c.support.tail.toFinset.card = c.length := by
        rw [List.toFinset_card_of_nodup hc.support_nodup, List.length_tail, Walk.length_support]
        omega
      have h3 := hc.three_le_length
      have hle := Finset.card_le_card hsub
      rw [Set.ncard_eq_toFinset_card']
      omega
    have hDc_card : Dᶜ.ncard ≤ Fintype.card V - 3 := by
      have hcmp := Set.ncard_compl D
      rw [Nat.card_eq_fintype_card] at hcmp
      omega
    have hcomp_bound : ∀ K : (G.induce Dᶜ).ConnectedComponent,
        K.supp.ncard ≤ (Fintype.card V - 4) + 1 := fun K ↦ by
      have hle_ft : K.supp.ncard ≤ Fintype.card ↥(Dᶜ) := by
        rw [Set.ncard_eq_toFinset_card']
        exact Finset.card_le_univ _
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] at hle_ft
      omega
    have hemp := isEmpty_iterVerts_of_acyclic_deg_le_two hacyc_compl hdeg_ind
      (Fintype.card V - 4) hcomp_bound
    have h3trail : 3 ≤ (trailSet G D 1).ncard := three_le_ncard_trailSet_of_isCycle hc
    exact isHamiltonian_iterLineGraph_of_trail_compl D
      (.inr ⟨u₀, c, hc.isTrail, rfl, h3trail⟩) (Fintype.card V - 4) hemp

/-! ### 2. Component Potential, Base Reduction, and Line-Graph Potential Drop -/

private def attachesToTwoComps {W : Type u} (H : SimpleGraph W)
    (B : Set W) (K : (H.induce Bᶜ).ConnectedComponent) : Prop :=
  ∃ (b₁ b₂ : B) (x₁ x₂ : ↥(Bᶜ)),
    x₁ ∈ K.supp ∧ x₂ ∈ K.supp ∧ H.Adj b₁.1 x₁.1 ∧ H.Adj b₂.1 x₂.1 ∧
      ¬ (H.induce B).Reachable b₁ b₂

private noncomputable def compPot {W : Type u} (H : SimpleGraph W)
    (B : Set W) (K : (H.induce Bᶜ).ConnectedComponent) : ℕ := by
  classical
  exact if attachesToTwoComps H B K then K.supp.ncard
  else if K.supp.ncard ≤ 1 ∨ (IsLoopBridgePair H Bᶜ K ∧ K.supp.ncard = 2) then 0
  else K.supp.ncard - 1

private noncomputable def compPotSup {W : Type u} [Fintype W] (H : SimpleGraph W)
    [DecidableRel H.Adj] : ℕ := by
  classical
  exact (Set.finite_range (compPot H (branchSet H))).toFinset.sup id

private lemma le_compPotSup {W : Type u} [Fintype W] {H : SimpleGraph W}
    [DecidableRel H.Adj] (K : (H.induce (branchSet H)ᶜ).ConnectedComponent) :
    compPot H (branchSet H) K ≤ compPotSup H := by
  classical
  dsimp only [compPotSup]
  exact Finset.le_sup (f := id) ((Set.Finite.mem_toFinset _).mpr ⟨K, rfl⟩)

private lemma compPotSup_le_iff {W : Type u} [Fintype W] {H : SimpleGraph W}
    [DecidableRel H.Adj] {m : ℕ} :
    compPotSup H ≤ m ↔
      ∀ K : (H.induce (branchSet H)ᶜ).ConnectedComponent, compPot H (branchSet H) K ≤ m := by
  classical
  dsimp only [compPotSup]
  rw [Finset.sup_le_iff]
  simp

private lemma compPotSup_eq_zero_iff {W : Type u} [Fintype W] {H : SimpleGraph W}
    [DecidableRel H.Adj] :
    compPotSup H = 0 ↔
      ∀ K : (H.induce (branchSet H)ᶜ).ConnectedComponent, compPot H (branchSet H) K = 0 := by
  rw [← Nat.le_zero, compPotSup_le_iff]
  simp only [Nat.le_zero]

private lemma exists_exit_branchSet_of_walk {W : Type u} (H : SimpleGraph W)
    {B : Set W} {v : W} (hv : v ∈ B) {y : W} (q : H.Walk y v) (hy : y ∈ Bᶜ) :
    ∃ (y_last : ↥(Bᶜ)) (b_next : B) (q_rem : H.Walk b_next.1 v),
      H.Adj y_last.1 b_next.1 ∧ (H.induce Bᶜ).Reachable ⟨y, hy⟩ y_last ∧
      q_rem.length ≤ q.length := by
  revert hv hy
  induction q with
  | nil => intro hv hy; exact (hy hv).elim
  | @cons y₁ y₂ z hy₁₂ q_rest ih =>
    intro hv hy₁
    by_cases hy₂ : y₂ ∈ B
    · exact ⟨⟨y₁, hy₁⟩, ⟨y₂, hy₂⟩, q_rest, hy₁₂, .rfl, Nat.le_succ _⟩
    · obtain ⟨yl, bn, qr, hadj, hr, hqr⟩ := ih hv (Set.mem_compl hy₂)
      have hstep : (H.induce Bᶜ).Adj ⟨y₁, hy₁⟩ ⟨y₂, Set.mem_compl hy₂⟩ := hy₁₂
      exact ⟨yl, bn, qr, hadj, hstep.reachable.trans hr, hqr.trans (Nat.le_succ _)⟩

private lemma connected_induce_branchSet_of_not_attaches {W : Type u} [Fintype W]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hconn : H.Connected)
    (hBne : (branchSet H).Nonempty)
    (hno : ∀ K : (H.induce (branchSet H)ᶜ).ConnectedComponent,
      ¬ attachesToTwoComps H (branchSet H) K) :
    (H.induce (branchSet H)).Connected := by
  classical
  let B := branchSet H
  have : Nonempty B := hBne.to_subtype
  refine ⟨fun b₁ b₂ ↦ ?_⟩
  suffices ∀ (m : ℕ) {u v : W} (q : H.Walk u v) (_hlen : q.length ≤ m)
      (hu : u ∈ B) (hv : v ∈ B), (H.induce B).Reachable ⟨u, hu⟩ ⟨v, hv⟩ by
    obtain ⟨p⟩ := hconn b₁.1 b₂.1
    exact this p.length p le_rfl b₁.2 b₂.2
  intro m
  induction m with
  | zero =>
    intro u v q hlen hu hv
    cases q with
    | nil => exact .rfl
    | cons _ _ => simp at hlen
  | succ m ih =>
    intro u v q hlen hu hv
    cases q with
    | nil => exact .rfl
    | @cons _ b _ hab q' =>
      by_cases hb : b ∈ B
      · have hstep : (H.induce B).Adj ⟨u, hu⟩ ⟨b, hb⟩ := hab
        exact hstep.reachable.trans (ih q' (by simp at hlen; omega) hb hv)
      · obtain ⟨y_last, b_next, q_rem, hadj_end, hreach_Bc, hlen_rem⟩ :=
          exists_exit_branchSet_of_walk H hv q' (Set.mem_compl hb)
        have hlen_rem' : q_rem.length ≤ m := hlen_rem.trans (by simp at hlen; omega)
        let K := (H.induce Bᶜ).connectedComponentMk ⟨b, Set.mem_compl hb⟩
        have hb_supp : (⟨b, Set.mem_compl hb⟩ : ↥(Bᶜ)) ∈ K.supp := rfl
        have hy_supp : y_last ∈ K.supp :=
          (ConnectedComponent.mem_supp_iff _ _).mpr (ConnectedComponent.eq.mpr hreach_Bc).symm
        have hreach_B : (H.induce B).Reachable ⟨u, hu⟩ b_next := by
          by_contra hnot
          exact hno K ⟨⟨u, hu⟩, b_next, ⟨b, Set.mem_compl hb⟩, y_last, hb_supp, hy_supp,
            hab, hadj_end.symm, hnot⟩
        exact hreach_B.trans (ih q_rem hlen_rem' b_next.2 hv)

private lemma isHamiltonian_of_large_compPot {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected) (h5 : 5 ≤ Fintype.card V)
    (hB2 : 2 ≤ (branchSet G).ncard)
    (K : (G.induce (branchSet G)ᶜ).ConnectedComponent)
    (hlarge : Fintype.card V - 4 ≤ compPot G (branchSet G) K) :
    (iterLineGraph G (Fintype.card V - 3)).IsHamiltonian := by
  classical
  let B := branchSet G
  change Fintype.card V - 4 ≤ compPot G B K at hlarge
  have hBne : B.Nonempty := Set.nonempty_of_ncard_ne_zero (by dsimp only [B]; omega)
  let R : Set V := {v : V | ∃ x : K.supp, x.1.1 = v}
  have hR_sub : R ⊆ Bᶜ := fun v ⟨x, hx⟩ ↦ hx ▸ x.1.2
  have hReq : R = (fun x : ↥(Bᶜ) ↦ x.1) '' K.supp := by
    dsimp only [R, B]
    ext v
    simp
  have hR_card : R.ncard = K.supp.ncard := by
    rw [hReq, Set.ncard_image_of_injective K.supp Subtype.val_injective]
  have hR_compl_card : Rᶜ.ncard = Fintype.card V - R.ncard := by
    rw [Set.ncard_compl, Nat.card_eq_fintype_card]
  have hE_le2 : Nat.card {p : ↥B × K.supp // G.Adj p.1.1 p.2.1.1} ≤ 2 :=
    (card_edges_to_branchSet_bounds hconn hBne K).2
  rw [Nat.card_eq_fintype_card] at hE_le2
  let degK : B → ℕ := fun b ↦ (Finset.univ.filter fun x : K.supp ↦ G.Adj b.1 x.1.1).card
  have hdegK_sum_le : ∀ {b₁ b₂ : B}, b₁ ≠ b₂ → degK b₁ + degK b₂ ≤ 2 := by
    intro b₁ b₂ hne
    let s₁ := (Finset.univ.filter fun x : K.supp ↦ G.Adj b₁.1 x.1.1).map
      ⟨fun x ↦ (b₁, x), fun _ _ h ↦ (Prod.ext_iff.mp h).2⟩
    let s₂ := (Finset.univ.filter fun x : K.supp ↦ G.Adj b₂.1 x.1.1).map
      ⟨fun x ↦ (b₂, x), fun _ _ h ↦ (Prod.ext_iff.mp h).2⟩
    have hdisj : Disjoint s₁ s₂ := by
      rw [Finset.disjoint_left]
      rintro ⟨a, x⟩ ha₁ ha₂
      rw [Finset.mem_map] at ha₁ ha₂
      obtain ⟨y₁, _, hy₁⟩ := ha₁
      obtain ⟨y₂, _, hy₂⟩ := ha₂
      exact hne ((Prod.ext_iff.mp (hy₁.trans hy₂.symm)).1)
    have hsub : s₁ ∪ s₂ ⊆
        Finset.univ.filter fun p : ↥B × K.supp ↦ G.Adj p.1.1 p.2.1.1 := by
      rintro ⟨a, x⟩ ha
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases Finset.mem_union.mp ha with ha₁ | ha₂
      · rw [Finset.mem_map] at ha₁
        obtain ⟨y, hy, hy_eq⟩ := ha₁
        rw [Finset.mem_filter] at hy
        have h1 : b₁ = a := (Prod.ext_iff.mp hy_eq).1
        have h2 : y = x := (Prod.ext_iff.mp hy_eq).2
        rw [← h1, ← h2]
        exact hy.2
      · rw [Finset.mem_map] at ha₂
        obtain ⟨y, hy, hy_eq⟩ := ha₂
        rw [Finset.mem_filter] at hy
        have h1 : b₂ = a := (Prod.ext_iff.mp hy_eq).1
        have h2 : y = x := (Prod.ext_iff.mp hy_eq).2
        rw [← h1, ← h2]
        exact hy.2
    have hcard_sum := (Finset.card_le_card hsub).trans_eq (by
      rw [← Fintype.card_subtype])
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map] at hcard_sum
    exact hcard_sum.trans hE_le2
  have hdeg_le_degK_add : ∀ (b : B) (T : Finset V),
      (∀ w, G.Adj b.1 w → w ∈ R ∨ w ∈ T) → G.degree b.1 ≤ degK b + T.card := by
    intro b T hcov
    let sR := (Finset.univ.filter fun x : K.supp ↦ G.Adj b.1 x.1.1).image (fun x ↦ x.1.1)
    have hsub : G.neighborFinset b.1 ⊆ sR ∪ T := by
      intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw
      rcases hcov w hw with ⟨x, rfl⟩ | hwT
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr
          ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩, rfl⟩)
      · exact Finset.mem_union_right _ hwT
    have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [G.card_neighborFinset_eq_degree] at hle
    exact hle.trans (Nat.add_le_add_right Finset.card_image_le _)
  have hemp_of_Rc : R.ncard ≤ Fintype.card V - 3 →
      IsEmpty (iterVerts (G.induce Rᶜᶜ) ((Fintype.card V - 4) + 1)) := by
    intro hR_le
    rw [compl_compl]
    have hacycR : (G.induce R).IsAcyclic := fun u c hc ↦ by
      have hc' : (c.map (Embedding.induce R).toHom).IsCycle := hc.map Subtype.val_injective
      obtain ⟨w, hw, hwB⟩ := cycle_mem_branchSet_of_nonempty hconn hBne hc'
      rw [Walk.support_map, List.mem_map] at hw
      obtain ⟨y, _, rfl⟩ := hw
      exact hR_sub y.2 hwB
    have hdegR : ∀ x : R, (G.induce R).degree x ≤ 2 := fun x ↦
      (degree_induce_le R x).trans ((mem_branchSetCompl_iff).mp (hR_sub x.2))
    have hcompR : ∀ K₀ : (G.induce R).ConnectedComponent,
        K₀.supp.ncard ≤ (Fintype.card V - 4) + 1 := fun K₀ ↦ by
      have hle_ft : K₀.supp.ncard ≤ Fintype.card R := by
        rw [Set.ncard_eq_toFinset_card']
        exact Finset.card_le_univ _
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] at hle_ft
      omega
    exact isEmpty_iterVerts_of_acyclic_deg_le_two hacycR hdegR (Fintype.card V - 4) hcompR
  have hnbr_all_in_T : ∀ (b : B) (T : Finset V), (∀ x : V, x ∈ T → x ∉ R) →
      (∀ w, G.Adj b.1 w → w ∈ R ∨ w ∈ T) →
      degK b ≤ 1 → T.card ≤ 2 → ∀ w ∈ T, G.Adj b.1 w := by
    intro b T _hdisj hcov hk1 hT2
    let sR := (Finset.univ.filter fun x : K.supp ↦ G.Adj b.1 x.1.1).image (fun x ↦ x.1.1)
    have hsub : G.neighborFinset b.1 ⊆ sR ∪ T := by
      intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw
      rcases hcov w hw with ⟨x, rfl⟩ | hwT
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr
          ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩, rfl⟩)
      · exact Finset.mem_union_right _ hwT
    have hcard_u : (sR ∪ T).card ≤ G.degree b.1 := by
      have hb3 : 3 ≤ G.degree b.1 := (mem_branchSet_iff).mp b.2
      have hsr : sR.card ≤ degK b := Finset.card_image_le
      exact (Finset.card_union_le _ _).trans (by omega)
    rw [← G.card_neighborFinset_eq_degree] at hcard_u
    have heq := Finset.eq_of_subset_of_card_le hsub hcard_u
    intro w hw
    exact (G.mem_neighborFinset b.1 w).mp (heq ▸ Finset.mem_union_right sR hw)
  by_cases hatt : attachesToTwoComps G B K
  · have hpot_eq : compPot G B K = K.supp.ncard := by
      dsimp only [compPot]
      rw [ite_eq_left_iff.mpr (fun h ↦ (h hatt).elim)]
    have hR_ge : Fintype.card V - 4 ≤ R.ncard := by omega
    have hRc_le : Rᶜ.ncard ≤ 4 := by omega
    obtain ⟨b₁, b₂, x₁, x₂, hx₁, hx₂, hb₁x, hb₂x, hnot⟩ := hatt
    have hne_b : b₁ ≠ b₂ := fun h ↦ hnot (h ▸ .rfl)
    have hne_val : b₁.1 ≠ b₂.1 := fun h ↦ hne_b (Subtype.ext h)
    have hnadj_b : ¬ G.Adj b₁.1 b₂.1 := fun hadj ↦
      hnot (SimpleGraph.Adj.reachable (G := G.induce B) hadj)
    have hk1_ge : 1 ≤ degK b₁ :=
      Finset.card_pos.mpr ⟨⟨x₁, hx₁⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb₁x⟩⟩
    have hk2_ge : 1 ≤ degK b₂ :=
      Finset.card_pos.mpr ⟨⟨x₂, hx₂⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb₂x⟩⟩
    have hk_sum := hdegK_sum_le hne_b
    have hk1_eq : degK b₁ = 1 := by omega
    have hk2_eq : degK b₂ = 1 := by omega
    let T : Finset V := (Rᶜ.toFinset.erase b₁.1).erase b₂.1
    have hb₁Rc : b₁.1 ∈ Rᶜ.toFinset := Set.mem_toFinset.mpr fun h ↦ hR_sub h b₁.2
    have hb₂Rc : b₂.1 ∈ Rᶜ.toFinset := Set.mem_toFinset.mpr fun h ↦ hR_sub h b₂.2
    have hb₂_er : b₂.1 ∈ Rᶜ.toFinset.erase b₁.1 := Finset.mem_erase.mpr ⟨hne_val.symm, hb₂Rc⟩
    have hT_card_le : T.card ≤ 2 := by
      rw [Finset.card_erase_of_mem hb₂_er, Finset.card_erase_of_mem hb₁Rc]
      rw [← Set.ncard_eq_toFinset_card']
      omega
    have hcov₁ : ∀ w, G.Adj b₁.1 w → w ∈ R ∨ w ∈ T := fun w hw ↦ by
      by_cases hwR : w ∈ R
      · exact .inl hwR
      · refine .inr (Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨hw.ne.symm, ?_⟩⟩)
        · intro heq; rw [heq] at hw; exact hnadj_b hw
        · exact Set.mem_toFinset.mpr hwR
    have hcov₂ : ∀ w, G.Adj b₂.1 w → w ∈ R ∨ w ∈ T := fun w hw ↦ by
      by_cases hwR : w ∈ R
      · exact .inl hwR
      · refine .inr (Finset.mem_erase.mpr ⟨hw.ne.symm, Finset.mem_erase.mpr ⟨?_, ?_⟩⟩)
        · intro heq; rw [heq] at hw; exact hnadj_b hw.symm
        · exact Set.mem_toFinset.mpr hwR
    have h3_1 : 3 ≤ G.degree b₁.1 := (mem_branchSet_iff).mp b₁.2
    have hT_card_ge : 2 ≤ T.card := by
      have := hdeg_le_degK_add b₁ T hcov₁
      omega
    have hT_card_eq : T.card = 2 := by omega
    obtain ⟨x, y, hxy, hT_eq⟩ := Finset.card_eq_two.mp hT_card_eq
    have hRc_eq : Rᶜ.toFinset = {b₁.1, b₂.1, x, y} := by
      have h1 : insert b₂.1 T = Rᶜ.toFinset.erase b₁.1 := Finset.insert_erase hb₂_er
      have h2 : insert b₁.1 (insert b₂.1 T) = Rᶜ.toFinset := by
        rw [h1, Finset.insert_erase hb₁Rc]
      rw [← h2, hT_eq]
    have hx_mem : x ∈ T := by rw [hT_eq]; simp
    have hy_mem : y ∈ T := by rw [hT_eq]; simp
    have hdisjT : ∀ z : V, z ∈ T → z ∉ R := fun z hz ↦ by
      have := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz)
      exact Set.mem_toFinset.mp this
    have h1x : G.Adj b₁.1 x := hnbr_all_in_T b₁ T hdisjT hcov₁ (by omega) hT_card_le x hx_mem
    have h1y : G.Adj b₁.1 y := hnbr_all_in_T b₁ T hdisjT hcov₁ (by omega) hT_card_le y hy_mem
    have h2x : G.Adj b₂.1 x := hnbr_all_in_T b₂ T hdisjT hcov₂ (by omega) hT_card_le x hx_mem
    have h2y : G.Adj b₂.1 y := hnbr_all_in_T b₂ T hdisjT hcov₂ (by omega) hT_card_le y hy_mem
    let c : G.Walk b₁.1 b₁.1 :=
      Walk.cons h1x (Walk.cons h2x.symm (Walk.cons h2y (Walk.cons h1y.symm .nil)))
    have hc_cyc : c.IsCycle := by
      rw [Walk.cons_isCycle_iff]
      refine ⟨?_, ?_⟩
      · rw [Walk.isPath_def]
        change [x, b₂.1, y, b₁.1].Nodup
        simp [hxy, hne_val.symm, h1x.ne.symm, h1y.ne.symm, h2x.ne.symm, h2y.ne]
      · simp [hxy, hne_val, h1x.ne, h1y.ne, h2x.ne.symm]
    have hD_eq : {v : V | v ∈ c.support} = Rᶜ := by
      ext z
      change z ∈ [b₁.1, x, b₂.1, y, b₁.1] ↔ z ∈ Rᶜ
      rw [← Set.mem_toFinset, hRc_eq]
      simp [or_comm, or_left_comm]
    have hRc_card_4 : Rᶜ.ncard = 4 := by
      have hT_c : ((Rᶜ.toFinset.erase b₁.1).erase b₂.1).card = 2 := hT_card_eq
      rw [Finset.card_erase_of_mem hb₂_er, Finset.card_erase_of_mem hb₁Rc] at hT_c
      rw [Set.ncard_eq_toFinset_card']
      omega
    have hR_le3 : R.ncard ≤ Fintype.card V - 3 := by omega
    have hemp := hemp_of_Rc hR_le3
    have h3trail : 3 ≤ (trailSet G Rᶜ 1).ncard := by
      simpa [hD_eq] using three_le_ncard_trailSet_of_isCycle hc_cyc
    rw [show Fintype.card V - 3 = (Fintype.card V - 4) + 1 by omega]
    exact isHamiltonian_iterLineGraph_of_trail_compl Rᶜ
      (.inr ⟨b₁.1, c, hc_cyc.isTrail, hD_eq.symm, h3trail⟩) (Fintype.card V - 4) hemp
  · have hpos_pot : 1 ≤ compPot G B K := by omega
    have hcomp_eq : compPot G B K = K.supp.ncard - 1 := by
      dsimp only [compPot]
      rw [ite_eq_right_iff.mpr (fun h ↦ (hatt h).elim)]
      split_ifs with h0
      · exfalso
        dsimp only [compPot] at hlarge
        rw [ite_eq_right_iff.mpr (fun h ↦ (hatt h).elim),
          ite_eq_left_iff.mpr (fun h ↦ (h h0).elim)] at hlarge
        omega
      · rfl
    have hR_ge3 : Fintype.card V - 3 ≤ R.ncard := by omega
    have hRc_le3 : Rᶜ.ncard ≤ 3 := by omega
    have hB_card_ft : 2 ≤ Fintype.card B := by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]; exact hB2
    have : Nontrivial B := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨b₁⟩ := hBne.to_subtype
    obtain ⟨b₂, hne_b⟩ := exists_ne b₁
    have hne_b' : b₁ ≠ b₂ := hne_b.symm
    have hne_val : b₁.1 ≠ b₂.1 := fun h ↦ hne_b' (Subtype.ext h)
    have hb₁Rc : b₁.1 ∈ Rᶜ.toFinset := Set.mem_toFinset.mpr fun h ↦ hR_sub h b₁.2
    have hb₂Rc : b₂.1 ∈ Rᶜ.toFinset := Set.mem_toFinset.mpr fun h ↦ hR_sub h b₂.2
    let T1 : Finset V := Rᶜ.toFinset.erase b₁.1
    let T2 : Finset V := Rᶜ.toFinset.erase b₂.1
    have hcov1 : ∀ w, G.Adj b₁.1 w → w ∈ R ∨ w ∈ T1 := fun w hw ↦ by
      by_cases hwR : w ∈ R
      · exact .inl hwR
      · exact .inr (Finset.mem_erase.mpr ⟨hw.ne.symm, Set.mem_toFinset.mpr hwR⟩)
    have hcov2 : ∀ w, G.Adj b₂.1 w → w ∈ R ∨ w ∈ T2 := fun w hw ↦ by
      by_cases hwR : w ∈ R
      · exact .inl hwR
      · exact .inr (Finset.mem_erase.mpr ⟨hw.ne.symm, Set.mem_toFinset.mpr hwR⟩)
    have hT1_card : T1.card = Rᶜ.ncard - 1 := by
      rw [Finset.card_erase_of_mem hb₁Rc, ← Set.ncard_eq_toFinset_card']
    have hT2_card : T2.card = Rᶜ.ncard - 1 := by
      rw [Finset.card_erase_of_mem hb₂Rc, ← Set.ncard_eq_toFinset_card']
    have h3_1 : 3 ≤ G.degree b₁.1 := (mem_branchSet_iff).mp b₁.2
    have h3_2 : 3 ≤ G.degree b₂.1 := (mem_branchSet_iff).mp b₂.2
    have hd1 := hdeg_le_degK_add b₁ T1 hcov1
    have hd2 := hdeg_le_degK_add b₂ T2 hcov2
    have hk_sum := hdegK_sum_le hne_b'
    have hRc_eq3 : Rᶜ.ncard = 3 := by omega
    have hk1_eq : degK b₁ = 1 := by omega
    have hk2_eq : degK b₂ = 1 := by omega
    have hT1_le2 : T1.card ≤ 2 := by omega
    have hT2_le2 : T2.card ≤ 2 := by omega
    have hT1_eq2 : T1.card = 2 := by omega
    have hb₂_T1 : b₂.1 ∈ T1 := Finset.mem_erase.mpr ⟨hne_val.symm, hb₂Rc⟩
    have hT1_sub : (T1.erase b₂.1).card = 1 := by
      rw [Finset.card_erase_of_mem hb₂_T1, hT1_eq2]
    obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hT1_sub
    have hT1_eq : T1 = {b₂.1, x} := by
      have := Finset.insert_erase hb₂_T1
      rw [hx_eq] at this
      exact this.symm
    have hRc_eq : Rᶜ.toFinset = {b₁.1, b₂.1, x} := by
      have := Finset.insert_erase hb₁Rc
      change insert b₁.1 T1 = Rᶜ.toFinset at this
      rw [hT1_eq] at this
      exact this.symm
    have hxb₁ : x ≠ b₁.1 := fun h ↦ by
      have hxT1 : x ∈ T1 := by rw [hT1_eq]; simp
      exact (Finset.mem_erase.mp hxT1).1 h
    have hxb₂ : x ≠ b₂.1 := fun h ↦ by
      have hx_er : x ∈ T1.erase b₂.1 := by rw [hx_eq]; simp
      exact (Finset.mem_erase.mp hx_er).1 h
    have hT2_eq : T2 = {b₁.1, x} := by
      dsimp only [T2]
      rw [hRc_eq]
      ext z
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hz2, rfl | rfl | rfl⟩
        · exact .inl rfl
        · exact (hz2 rfl).elim
        · exact .inr rfl
      · rintro (rfl | rfl)
        · exact ⟨hne_val, .inl rfl⟩
        · exact ⟨hxb₂, .inr (.inr rfl)⟩
    have hdisj1 : ∀ z : V, z ∈ T1 → z ∉ R := fun z hz ↦
      Set.mem_toFinset.mp (Finset.mem_of_mem_erase hz)
    have hdisj2 : ∀ z : V, z ∈ T2 → z ∉ R := fun z hz ↦
      Set.mem_toFinset.mp (Finset.mem_of_mem_erase hz)
    have h12 : G.Adj b₁.1 b₂.1 :=
      hnbr_all_in_T b₁ T1 hdisj1 hcov1 (by omega) hT1_le2 b₂.1 hb₂_T1
    have h1x : G.Adj b₁.1 x :=
      hnbr_all_in_T b₁ T1 hdisj1 hcov1 (by omega) hT1_le2 x (by rw [hT1_eq]; simp)
    have h2x : G.Adj b₂.1 x :=
      hnbr_all_in_T b₂ T2 hdisj2 hcov2 (by omega) hT2_le2 x (by rw [hT2_eq]; simp)
    let c : G.Walk b₁.1 b₁.1 := Walk.cons h12 (Walk.cons h2x (Walk.cons h1x.symm .nil))
    have hc_cyc : c.IsCycle := by
      rw [Walk.cons_isCycle_iff]
      refine ⟨?_, ?_⟩
      · rw [Walk.isPath_def]
        change [b₂.1, x, b₁.1].Nodup
        simp [hne_val.symm, hxb₁, hxb₂.symm]
      · simp [hne_val, hxb₁.symm, hxb₂.symm]
    have hD_eq : {v : V | v ∈ c.support} = Rᶜ := by
      ext z
      change z ∈ [b₁.1, b₂.1, x, b₁.1] ↔ z ∈ Rᶜ
      rw [← Set.mem_toFinset, hRc_eq]
      simp [or_comm, or_left_comm]
    have hR_le3 : R.ncard ≤ Fintype.card V - 3 := by omega
    have hemp := hemp_of_Rc hR_le3
    have h3trail : 3 ≤ (trailSet G Rᶜ 1).ncard := by
      simpa [hD_eq] using three_le_ncard_trailSet_of_isCycle hc_cyc
    rw [show Fintype.card V - 3 = (Fintype.card V - 4) + 1 by omega]
    exact isHamiltonian_iterLineGraph_of_trail_compl Rᶜ
      (.inr ⟨b₁.1, c, hc_cyc.isTrail, hD_eq.symm, h3trail⟩) (Fintype.card V - 4) hemp

private lemma two_le_ncard_branchSet_lineGraph {W : Type u} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hconn : H.Connected)
    (hB2 : 2 ≤ (branchSet H).ncard) (hpos : 0 < compPotSup H) :
    2 ≤ (branchSet H.lineGraph).ncard := by
  classical
  let B := branchSet H
  have hBne : B.Nonempty := Set.nonempty_of_ncard_ne_zero (by dsimp only [B]; omega)
  have hexK : ∃ K : (H.induce Bᶜ).ConnectedComponent, 0 < compPot H B K := by
    by_contra hno
    push Not at hno
    have hz : compPotSup H = 0 := compPotSup_eq_zero_iff.mpr fun K ↦ by
      have := hno K
      dsimp only [B] at this
      omega
    omega
  obtain ⟨K, hKpos⟩ := hexK
  have mem_B' : ∀ {a b : W} (hab : H.Adj a b),
      5 ≤ H.degree a + H.degree b → (⟨s(a, b), hab⟩ : H.edgeSet) ∈ branchSet H.lineGraph := by
    intro a b hab h5
    rw [mem_branchSet_iff, proposition_degree_lineGraph_edge H hab]
    omega
  by_cases hatt : attachesToTwoComps H B K
  · obtain ⟨b₁, b₂, x₁, x₂, hx₁, hx₂, hb₁x, hb₂x, hnot⟩ := hatt
    have hne_b : b₁.1 ≠ b₂.1 := fun h ↦ hnot (Subtype.ext h ▸ .rfl)
    have hdeg_x₁ : 2 ≤ H.degree x₁.1 := by
      by_cases hx_eq : x₁ = x₂
      · subst hx_eq
        rw [← H.card_neighborFinset_eq_degree]
        have hsub : ({b₁.1, b₂.1} : Finset W) ⊆ H.neighborFinset x₁.1 := by
          intro z hz
          rw [SimpleGraph.mem_neighborFinset]
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          exacts [hb₁x.symm, hb₂x.symm]
        exact (Finset.card_pair hne_b).symm.trans_le (Finset.card_le_card hsub)
      · have hconnK := connected_induce_connectedComponent (H.induce Bᶜ) K
        obtain ⟨q⟩ := hconnK ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩
        have hne_q : (⟨x₁, hx₁⟩ : K.supp) ≠ ⟨x₂, hx₂⟩ := fun h ↦ hx_eq (congrArg Subtype.val h)
        cases q with
        | nil => exact (hne_q rfl).elim
        | @cons _ y _ hxy _ =>
          have hy_adj : H.Adj x₁.1 y.1.1 := hxy
          have hne_by : b₁.1 ≠ y.1.1 := fun h ↦ y.1.2 (h ▸ b₁.2)
          rw [← H.card_neighborFinset_eq_degree]
          have hsub : ({b₁.1, y.1.1} : Finset W) ⊆ H.neighborFinset x₁.1 := by
            intro z hz
            rw [SimpleGraph.mem_neighborFinset]
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            exacts [hb₁x.symm, hy_adj]
          exact (Finset.card_pair hne_by).symm.trans_le (Finset.card_le_card hsub)
    have hdeg_x₂ : 2 ≤ H.degree x₂.1 := by
      by_cases hx_eq : x₁ = x₂
      · subst hx_eq
        rw [← H.card_neighborFinset_eq_degree]
        have hsub : ({b₁.1, b₂.1} : Finset W) ⊆ H.neighborFinset x₁.1 := by
          intro z hz
          rw [SimpleGraph.mem_neighborFinset]
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          exacts [hb₁x.symm, hb₂x.symm]
        exact (Finset.card_pair hne_b).symm.trans_le (Finset.card_le_card hsub)
      · have hconnK := connected_induce_connectedComponent (H.induce Bᶜ) K
        obtain ⟨q⟩ := hconnK ⟨x₂, hx₂⟩ ⟨x₁, hx₁⟩
        have hne_q : (⟨x₂, hx₂⟩ : K.supp) ≠ ⟨x₁, hx₁⟩ := fun h ↦ hx_eq (congrArg Subtype.val h).symm
        cases q with
        | nil => exact (hne_q rfl).elim
        | @cons _ y _ hxy _ =>
          have hy_adj : H.Adj x₂.1 y.1.1 := hxy
          have hne_by : b₂.1 ≠ y.1.1 := fun h ↦ y.1.2 (h ▸ b₂.2)
          rw [← H.card_neighborFinset_eq_degree]
          have hsub : ({b₂.1, y.1.1} : Finset W) ⊆ H.neighborFinset x₂.1 := by
            intro z hz
            rw [SimpleGraph.mem_neighborFinset]
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            exacts [hb₂x.symm, hy_adj]
          exact (Finset.card_pair hne_by).symm.trans_le (Finset.card_le_card hsub)
    let e₁ : H.edgeSet := ⟨s(b₁.1, x₁.1), hb₁x⟩
    let e₂ : H.edgeSet := ⟨s(b₂.1, x₂.1), hb₂x⟩
    have he₁B : e₁ ∈ branchSet H.lineGraph :=
      mem_B' hb₁x (by have := (mem_branchSet_iff).mp b₁.2; omega)
    have he₂B : e₂ ∈ branchSet H.lineGraph :=
      mem_B' hb₂x (by have := (mem_branchSet_iff).mp b₂.2; omega)
    have hne_e : e₁ ≠ e₂ := fun h ↦ by
      have h' := Sym2.eq_iff.mp (congrArg Subtype.val h)
      rcases h' with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hne_b h1
      · exact x₂.2 (h1 ▸ b₁.2)
    rw [← Set.ncard_pair hne_e]
    exact Set.ncard_le_ncard (Set.insert_subset_iff.mpr ⟨he₁B, Set.singleton_subset_iff.mpr he₂B⟩)
  · have h2K : 2 ≤ K.supp.ncard := by
      by_contra hle1
      have h0 : compPot H B K = 0 := by
        dsimp only [compPot]
        rw [ite_eq_right_iff.mpr (fun h ↦ (hatt h).elim),
          ite_eq_left_iff.mpr (fun h ↦ (h (.inl (by omega))).elim)]
      omega
    have hpos_c : 0 < Nat.card {p : ↥B × K.supp // H.Adj p.1.1 p.2.1.1} :=
      Nat.lt_of_lt_of_le (by decide) (card_edges_to_branchSet_bounds hconn hBne K).1
    obtain ⟨⟨⟨b₁, x⟩, hb₁x⟩⟩ := (Nat.card_pos_iff.mp hpos_c).1
    have hb₁x' : H.Adj b₁.1 x.1.1 := hb₁x
    have hx_deg2 : 2 ≤ H.degree x.1.1 := by
      have hK_nt : Nontrivial K.supp := by
        rw [← Fintype.one_lt_card_iff_nontrivial, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
        exact h2K
      obtain ⟨y, hy⟩ := exists_ne x
      have hconnK := connected_induce_connectedComponent (H.induce Bᶜ) K
      obtain ⟨q⟩ := hconnK x y
      cases q with
      | nil => exact (hy rfl).elim
      | @cons _ z _ hxz _ =>
        have hne_bz : b₁.1 ≠ z.1.1 := fun h ↦ z.1.2 (h ▸ b₁.2)
        have hadj_xz : H.Adj x.1.1 z.1.1 := hxz
        rw [← H.card_neighborFinset_eq_degree]
        have hsub : ({b₁.1, z.1.1} : Finset W) ⊆ H.neighborFinset x.1.1 := by
          intro w hw
          rw [SimpleGraph.mem_neighborFinset]
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl
          exacts [hb₁x'.symm, hadj_xz]
        exact (Finset.card_pair hne_bz).symm.trans_le (Finset.card_le_card hsub)
    let e₁ : H.edgeSet := ⟨s(b₁.1, x.1.1), hb₁x'⟩
    have he₁B : e₁ ∈ branchSet H.lineGraph :=
      mem_B' hb₁x' (by have := (mem_branchSet_iff).mp b₁.2; omega)
    have hB_ft : 2 ≤ Fintype.card B := by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]; exact hB2
    have : Nontrivial B := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨b₂, hne_b⟩ := exists_ne b₁
    have hne_val : b₂.1 ≠ b₁.1 := fun h ↦ hne_b (Subtype.ext h)
    have hstep : ∀ {a : W} (q : H.Walk a b₁.1), q.IsPath → a ≠ b₁.1 →
        ∃ z : W, H.Adj a z ∧ 2 ≤ H.degree z := by
      intro a q hq ha
      cases q with
      | nil => exact (ha rfl).elim
      | @cons _ z _ haz q' =>
        refine ⟨z, haz, ?_⟩
        by_cases hzb : z = b₁.1
        · have := (mem_branchSet_iff).mp b₁.2; rw [hzb]; omega
        · cases q' with
          | nil => exact (hzb rfl).elim
          | @cons _ w _ hzw q'' =>
            have hnod := hq.support_nodup
            rw [Walk.support_cons, List.nodup_cons] at hnod
            have hne_aw : a ≠ w := fun h ↦ by
              apply hnod.1
              rw [h, Walk.support_cons]
              simp
            rw [← H.card_neighborFinset_eq_degree]
            have hsub : ({a, w} : Finset W) ⊆ H.neighborFinset z := by
              intro v hv
              rw [SimpleGraph.mem_neighborFinset]
              simp only [Finset.mem_insert, Finset.mem_singleton] at hv
              rcases hv with rfl | rfl
              exacts [haz.symm, hzw]
            exact (Finset.card_pair hne_aw).symm.trans_le (Finset.card_le_card hsub)
    obtain ⟨q0⟩ := hconn b₂.1 b₁.1
    let p := q0.toPath
    obtain ⟨z, hb₂z, hdeg_z⟩ := hstep p.1 p.2 hne_val
    let e₂ : H.edgeSet := ⟨s(b₂.1, z), hb₂z⟩
    have he₂B : e₂ ∈ branchSet H.lineGraph :=
      mem_B' hb₂z (by have := (mem_branchSet_iff).mp b₂.2; omega)
    have hne_e : e₁ ≠ e₂ := fun h ↦ by
      have h' := Sym2.eq_iff.mp (congrArg Subtype.val h)
      rcases h' with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact hne_val h1.symm
      · exact x.1.2 (h2.symm ▸ b₂.2)
    rw [← Set.ncard_pair hne_e]
    exact Set.ncard_le_ncard
      (Set.insert_subset_iff.mpr ⟨he₁B, Set.singleton_subset_iff.mpr he₂B⟩)

private lemma isProlific_lineGraph_of_pos_pot {W : Type u} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hprol : IsProlific H) (hnpath : ¬ IsPathGraph H)
    (hB2 : 2 ≤ (branchSet H).ncard) (hpos : 0 < compPotSup H) :
    IsProlific H.lineGraph := by
  have hB'2 := two_le_ncard_branchSet_lineGraph hprol.1 hB2 hpos
  have hB'ne : (branchSet H.lineGraph).Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
  have hntW : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by
    have hle := Set.ncard_le_ncard (Set.subset_univ (branchSet H))
    rw [Set.ncard_univ, Nat.card_eq_fintype_card] at hle
    omega)
  have : Nonempty H.edgeSet := nonempty_edgeSet_of_connected_nontrivial hprol.1
  have hconnL : H.lineGraph.Connected := connected_lineGraph hprol.1
  have hnpathL : ¬ IsPathGraph H.lineGraph :=
    not_isPathGraph_iterLineGraph_aux H hprol.1 hnpath 1
  have hnclawL : ¬ IsClawGraph H.lineGraph := not_isClawGraph_lineGraph H
  have hncycleL : ¬ IsCycleGraph H.lineGraph := by
    rintro ⟨m, hm, ⟨isoC⟩⟩
    obtain ⟨e, he⟩ := hB'ne
    have h3 : 3 ≤ H.lineGraph.degree e := (mem_branchSet_iff).mp he
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
    have h2 := SimpleGraph.cycleGraph_degree_three_le (n := k) (v := isoC e)
    rw [isoC.degree_eq e] at h2
    omega
  exact isProlific_iff_connected_and_not_path_cycle_claw.mpr
    ⟨hconnL, hnpathL, hncycleL, hnclawL⟩

private lemma lineGraph_induce_branchSet_reachable_of_adj {W : Type u} [Fintype W]
    [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj] :
    let B := branchSet H
    let B' := branchSet H.lineGraph
    ∀ {a b : B}, (H.induce B).Reachable a b →
      ∀ (f₁ f₂ : B'), a.1 ∈ f₁.1.1 → b.1 ∈ f₂.1.1 →
        (H.lineGraph.induce B').Reachable f₁ f₂ := by
  intro B B' a b ⟨q⟩
  induction q with
  | @nil u =>
    intro f₁ f₂ hf₁ hf₂
    by_cases heq : f₁ = f₂
    · subst heq; exact .rfl
    · have hadj : (H.lineGraph.induce B').Adj f₁ f₂ :=
        lineGraph_adj_iff_exists.mpr ⟨fun h ↦ heq (Subtype.ext h), u.1, hf₁, hf₂⟩
      exact hadj.reachable
  | @cons x y _ hxy _ ih =>
    intro f₁ f₂ hf₁ hf₂
    have hadj_xy : H.Adj x.1 y.1 := hxy
    let e_xy : H.edgeSet := ⟨s(x.1, y.1), hadj_xy⟩
    have he_B' : e_xy ∈ B' := by
      rw [mem_branchSet_iff, proposition_degree_lineGraph_edge H hadj_xy]
      have hx3 : 3 ≤ H.degree x.1 := (mem_branchSet_iff).mp x.2
      have hy3 : 3 ≤ H.degree y.1 := (mem_branchSet_iff).mp y.2
      omega
    let f_mid : B' := ⟨e_xy, he_B'⟩
    have hr1 : (H.lineGraph.induce B').Reachable f₁ f_mid := by
      by_cases heq : f₁ = f_mid
      · subst heq; exact .rfl
      · have hadj1 : (H.lineGraph.induce B').Adj f₁ f_mid :=
          lineGraph_adj_iff_exists.mpr
            ⟨fun h ↦ heq (Subtype.ext h), x.1, hf₁, Sym2.mem_mk_left _ _⟩
        exact hadj1.reachable
    exact hr1.trans (ih f_mid f₂ (Sym2.mem_mk_right _ _) hf₂)

private lemma compPot_lineGraph_le_sub_one {W : Type u} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hprol : IsProlific H)
    (hpos : 0 < compPotSup H)
    (K' : (H.lineGraph.induce (branchSet H.lineGraph)ᶜ).ConnectedComponent) :
    compPot H.lineGraph (branchSet H.lineGraph) K' ≤ compPotSup H - 1 := by
  classical
  let B := branchSet H
  let B' := branchSet H.lineGraph
  obtain ⟨e₀, he₀⟩ := K'.nonempty_supp
  obtain ⟨u, v, he₀_val⟩ : ∃ u v : W, e₀.1.1 = s(u, v) :=
    Sym2.ind (fun x y ↦ ⟨x, y, rfl⟩) e₀.1.1
  have huv : H.Adj u v := by rw [← H.mem_edgeSet, ← he₀_val]; exact e₀.1.2
  have hdegL_le : H.lineGraph.degree e₀.1 ≤ 2 := (mem_branchSetCompl_iff).mp e₀.2
  have hdeg_add_le : H.degree u + H.degree v ≤ 4 := by
    have hdeg_eq := degree_lineGraph_edge_add_two H huv
    rw [show (⟨s(u, v), huv⟩ : H.edgeSet) = e₀.1 from Subtype.ext he₀_val.symm] at hdeg_eq
    omega
  have hdeg_add_ge : 3 ≤ H.degree u + H.degree v :=
    three_le_degree_add_degree_of_two_edges hprol.1 (by have := hprol.2.2; omega) huv
  have hB'_iff : ∀ {a b : W} (hab : H.Adj a b),
      (⟨s(a, b), hab⟩ : H.edgeSet) ∈ B' ↔ 5 ≤ H.degree a + H.degree b := fun hab ↦ by
    rw [mem_branchSet_iff, proposition_degree_lineGraph_edge H hab]
    omega
  by_cases hu_or_v : u ∈ B ∨ v ∈ B
  · have hdeg13 : ∀ {a b : W} (hab : H.Adj a b), a ∈ B → H.degree a + H.degree b ≤ 4 →
        (H.degree a = 3 ∧ H.degree b = 1) := fun {a b} hab ha h4 ↦ by
      have ha3 : 3 ≤ H.degree a := (mem_branchSet_iff).mp ha
      have hb1 := one_le_degree_of_adj H hab.symm
      omega
    have htypeI : ∀ {a b : W} (hab : H.Adj a b) (ha : H.degree a = 3) (hb : H.degree b = 1)
        (he_ab : (⟨s(a, b), hab⟩ : H.edgeSet) = e₀.1),
        compPot H.lineGraph B' K' = 0 := by
      intro a b hab ha hb he_ab
      have hb_mem : b ∈ H.neighborFinset a := (H.mem_neighborFinset a b).mpr hab
      have hcard_er : (H.neighborFinset a \ {b}).card = 2 := by
        rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hb_mem),
          H.card_neighborFinset_eq_degree a, ha, Finset.card_singleton]
      obtain ⟨x₁, x₂, hx₁₂, hx_eq⟩ := Finset.card_eq_two.mp hcard_er
      have hx₁_mem : x₁ ∈ H.neighborFinset a \ {b} := by rw [hx_eq]; simp
      have hx₂_mem : x₂ ∈ H.neighborFinset a \ {b} := by rw [hx_eq]; simp
      rw [Finset.mem_sdiff, Finset.mem_singleton, H.mem_neighborFinset] at hx₁_mem hx₂_mem
      have hax₁ : H.Adj a x₁ := hx₁_mem.1
      have hax₂ : H.Adj a x₂ := hx₂_mem.1
      have hxb₁ : x₁ ≠ b := hx₁_mem.2
      have hxb₂ : x₂ ≠ b := hx₂_mem.2
      let e₁ : H.edgeSet := ⟨s(a, x₁), hax₁⟩
      let e₂ : H.edgeSet := ⟨s(a, x₂), hax₂⟩
      have he01 : e₀.1 ≠ e₁ := fun h ↦ by
        have := congrArg Subtype.val h
        rw [← he_ab] at this
        rcases Sym2.eq_iff.mp this with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact hxb₁ h2.symm
        · exact hax₁.ne h1
      have he02 : e₀.1 ≠ e₂ := fun h ↦ by
        have := congrArg Subtype.val h
        rw [← he_ab] at this
        rcases Sym2.eq_iff.mp this with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact hxb₂ h2.symm
        · exact hax₂.ne h1
      have he12 : e₁ ≠ e₂ := fun h ↦ by
        have := congrArg Subtype.val h
        rcases Sym2.eq_iff.mp this with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact hx₁₂ h2
        · exact hax₂.ne h1
      have hnbr_e₀ : H.lineGraph.neighborFinset e₀.1 = {e₁, e₂} := by
        ext f
        simp only [SimpleGraph.mem_neighborFinset, lineGraph_adj_iff_exists,
          Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hne, z, hz0, hzf⟩
          rw [← he_ab, Sym2.mem_iff] at hz0
          rcases hz0 with rfl | rfl
          · let w := Sym2.Mem.other hzf
            have hfw : f.1 = s(z, w) := (Sym2.other_spec hzf).symm
            have hzw : H.Adj z w := by rw [← H.mem_edgeSet, ← hfw]; exact f.2
            have hw_mem : w ∈ H.neighborFinset z \ {b} := by
              rw [Finset.mem_sdiff, Finset.mem_singleton, H.mem_neighborFinset]
              refine ⟨hzw, fun hwb ↦ hne ?_⟩
              apply Subtype.ext
              rw [hfw, hwb, ← he_ab]
            rw [hx_eq, Finset.mem_insert, Finset.mem_singleton] at hw_mem
            rcases hw_mem with rfl | rfl
            · left; exact Subtype.ext hfw
            · right; exact Subtype.ext hfw
          · exfalso
            obtain ⟨_, -, huniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hb
            let w := Sym2.Mem.other hzf
            have hfw : f.1 = s(z, w) := (Sym2.other_spec hzf).symm
            have hzw : H.Adj z w := by rw [← H.mem_edgeSet, ← hfw]; exact f.2
            have hwa : w = a := (huniq w hzw).trans (huniq a hab.symm).symm
            exact hne (Subtype.ext (hfw.trans (by
              rw [hwa, Sym2.eq_swap]; exact congrArg Subtype.val he_ab))).symm
        · rintro (rfl | rfl)
          · exact ⟨he01, a, (congrArg Subtype.val he_ab) ▸ Sym2.mem_mk_left a b,
              Sym2.mem_mk_left a x₁⟩
          · exact ⟨he02, a, (congrArg Subtype.val he_ab) ▸ Sym2.mem_mk_left a b,
              Sym2.mem_mk_left a x₂⟩
      have hnot_both_one : ¬ (H.degree x₁ = 1 ∧ H.degree x₂ = 1) := by
        rintro ⟨hx1_deg, hx2_deg⟩
        have hnbr_a_of_leaf : ∀ y : W, (y = b ∨ y = x₁ ∨ y = x₂) → ∀ w : W, H.Adj y w → w = a := by
          rintro y (rfl | rfl | rfl) w hyw
          · obtain ⟨_, -, huniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hb
            exact (huniq w hyw).trans (huniq a hab.symm).symm
          · obtain ⟨_, -, huniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hx1_deg
            exact (huniq w hyw).trans (huniq a hax₁.symm).symm
          · obtain ⟨_, -, huniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hx2_deg
            exact (huniq w hyw).trans (huniq a hax₂.symm).symm
        have hS_closed : ∀ y₁ y₂ : W, (y₁ = a ∨ y₁ = b ∨ y₁ = x₁ ∨ y₁ = x₂) → H.Adj y₁ y₂ →
            y₂ = a ∨ y₂ = b ∨ y₂ = x₁ ∨ y₂ = x₂ := by
          intro y₁ y₂ hy₁ hy₁₂
          rcases hy₁ with hy₁ | hy₁ | hy₁ | hy₁
          · rw [hy₁] at hy₁₂
            have hmem : y₂ ∈ H.neighborFinset a := (H.mem_neighborFinset a y₂).mpr hy₁₂
            by_cases hyb : y₂ = b
            · exact .inr (.inl hyb)
            · have : y₂ ∈ H.neighborFinset a \ {b} :=
                Finset.mem_sdiff.mpr ⟨hmem, Finset.notMem_singleton.mpr hyb⟩
              rw [hx_eq, Finset.mem_insert, Finset.mem_singleton] at this
              rcases this with rfl | rfl <;> simp
          · exact .inl (hnbr_a_of_leaf y₁ (.inl hy₁) y₂ hy₁₂)
          · exact .inl (hnbr_a_of_leaf y₁ (.inr (.inl hy₁)) y₂ hy₁₂)
          · exact .inl (hnbr_a_of_leaf y₁ (.inr (.inr hy₁)) y₂ hy₁₂)
        have hVall : ∀ y : W, y = a ∨ y = b ∨ y = x₁ ∨ y = x₂ := fun y ↦ by
          obtain ⟨p⟩ := hprol.1 a y
          suffices ∀ {z₁ z₂ : W} (q : H.Walk z₁ z₂),
              (z₁ = a ∨ z₁ = b ∨ z₁ = x₁ ∨ z₁ = x₂) → (z₂ = a ∨ z₂ = b ∨ z₂ = x₁ ∨ z₂ = x₂) from
            this p (.inl rfl)
          intro z₁ z₂ q
          induction q with
          | nil => exact id
          | @cons _ _ _ h12 _ ih => exact fun hz ↦ ih (hS_closed _ _ hz h12)
        have hEsub : H.edgeFinset ⊆ {s(a, b), s(a, x₁), s(a, x₂)} := fun f hf ↦ by
          induction f using Sym2.ind with | _ z₁ z₂ =>
            rw [SimpleGraph.mem_edgeFinset] at hf
            have hpair_eq : ∀ w : W, H.Adj a w →
                s(a, w) ∈ ({s(a, b), s(a, x₁), s(a, x₂)} : Finset (Sym2 W)) := by
              intro w haw
              rcases hS_closed a w (.inl rfl) haw with rfl | rfl | rfl | rfl
              · exact (haw.ne rfl).elim
              · simp
              · simp
              · simp
            rcases hVall z₁ with rfl | h1
            · exact hpair_eq z₂ hf
            · have h2 := hnbr_a_of_leaf z₁ h1 z₂ hf
              have hz₂₁ : H.Adj z₂ z₁ := hf.symm
              rw [h2] at hz₂₁
              rw [h2]
              rw [show s(z₁, a) = s(a, z₁) from Sym2.eq_swap]
              exact hpair_eq z₁ hz₂₁
        have hcard3 : ({s(a, b), s(a, x₁), s(a, x₂)} : Finset (Sym2 W)).card ≤ 3 :=
          (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
            ((Finset.card_insert_le _ _).trans (by simp)) 1)
        have hle3 : H.edgeFinset.card ≤ 3 := (Finset.card_le_card hEsub).trans hcard3
        have h4 := hprol.2.2
        omega
      have hdeg_ge1_1 := one_le_degree_of_adj H hax₁.symm
      have hdeg_ge1_2 := one_le_degree_of_adj H hax₂.symm
      have hcases_pair : ∀ (y₁ y₂ : W) (hay₁ : H.Adj a y₁) (hay₂ : H.Adj a y₂)
          (ey₁ ey₂ : H.edgeSet) (hey₁ : ey₁ = ⟨s(a, y₁), hay₁⟩) (hey₂ : ey₂ = ⟨s(a, y₂), hay₂⟩)
          (hne01 : e₀.1 ≠ ey₁) (hne02 : e₀.1 ≠ ey₂) (hne12 : ey₁ ≠ ey₂)
          (hnbr0 : H.lineGraph.neighborFinset e₀.1 = {ey₁, ey₂})
          (hy₁ : H.degree y₁ = 1) (hy₂ : 2 ≤ H.degree y₂),
          compPot H.lineGraph B' K' = 0 := by
        intro y₁ y₂ hay₁ hay₂ ey₁ ey₂ hey₁ hey₂ hne01 hne02 hne12 hnbr0 hy₁ hy₂
        have hey₁_c : ey₁ ∈ B'ᶜ := by
          rw [mem_branchSetCompl_iff, hey₁, proposition_degree_lineGraph_edge H hay₁]
          omega
        have hey₂_B' : ey₂ ∈ B' := by
          rw [hey₂]; exact (hB'_iff hay₂).mpr (by omega)
        have hadj01 : H.lineGraph.Adj e₀.1 ey₁ := by
          rw [← H.lineGraph.mem_neighborFinset, hnbr0]; simp
        have hadj02 : H.lineGraph.Adj e₀.1 ey₂ := by
          rw [← H.lineGraph.mem_neighborFinset, hnbr0]; simp
        have hadj12 : H.lineGraph.Adj ey₁ ey₂ :=
          lineGraph_adj_iff_exists.mpr ⟨hne12, a, hey₁ ▸ Sym2.mem_mk_left _ _,
            hey₂ ▸ Sym2.mem_mk_left _ _⟩
        have hnbr1 : H.lineGraph.neighborFinset ey₁ = {e₀.1, ey₂} := by
          have hdeg1 : H.lineGraph.degree ey₁ = 2 := by
            rw [hey₁, proposition_degree_lineGraph_edge H hay₁]; omega
          have hsub : ({e₀.1, ey₂} : Finset H.edgeSet) ⊆ H.lineGraph.neighborFinset ey₁ := by
            intro z hz
            rw [SimpleGraph.mem_neighborFinset]
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            exacts [hadj01.symm, hadj12]
          exact (Finset.eq_of_subset_of_card_le hsub (by
            rw [H.lineGraph.card_neighborFinset_eq_degree, hdeg1, Finset.card_pair hne02])).symm
        have hK'_supp : K'.supp = {e₀, ⟨ey₁, hey₁_c⟩} := by
          ext z
          constructor
          · intro hz
            have hconnK' := connected_induce_connectedComponent (H.lineGraph.induce B'ᶜ) K'
            obtain ⟨q⟩ := hconnK' ⟨e₀, he₀⟩ ⟨z, hz⟩
            suffices ∀ {p₁ p₂ : ↥K'.supp}
                (w : ((H.lineGraph.induce B'ᶜ).induce K'.supp).Walk p₁ p₂),
                (p₁.1 = e₀ ∨ p₁.1 = ⟨ey₁, hey₁_c⟩) →
                (p₂.1 = e₀ ∨ p₂.1 = ⟨ey₁, hey₁_c⟩) by
              rcases this q (.inl rfl) with h | h
              · left; exact h
              · right; exact h
            intro p₁ p₂ w
            induction w with
            | nil => exact id
            | @cons q₁ q₂ _ hq₁₂ _ ih =>
              intro hq₁
              apply ih
              have hadjL : H.lineGraph.Adj q₁.1.1 q₂.1.1 := hq₁₂
              rcases hq₁ with h | h
              · have hq1_val : q₁.1.1 = e₀.1 := congrArg Subtype.val h
                have hmem : q₂.1.1 ∈ H.lineGraph.neighborFinset e₀.1 := by
                  rw [H.lineGraph.mem_neighborFinset, ← hq1_val]; exact hadjL
                rw [hnbr0, Finset.mem_insert, Finset.mem_singleton] at hmem
                rcases hmem with h1 | h2
                · right; exact Subtype.ext h1
                · exfalso; exact q₂.1.2 (h2 ▸ hey₂_B')
              · have hq1_val : q₁.1.1 = ey₁ := congrArg Subtype.val h
                have hmem : q₂.1.1 ∈ H.lineGraph.neighborFinset ey₁ := by
                  rw [H.lineGraph.mem_neighborFinset, ← hq1_val]; exact hadjL
                rw [hnbr1, Finset.mem_insert, Finset.mem_singleton] at hmem
                rcases hmem with h0 | h2
                · left; exact Subtype.ext h0
                · exfalso; exact q₂.1.2 (h2 ▸ hey₂_B')
          · rintro (rfl | rfl)
            · exact he₀
            · have hadj_ind : (H.lineGraph.induce B'ᶜ).Adj e₀ ⟨ey₁, hey₁_c⟩ := hadj01
              exact (ConnectedComponent.mem_supp_iff _ _).mpr
                ((ConnectedComponent.eq.mpr hadj_ind.reachable).symm.trans he₀)
        have hnot_att : ¬ attachesToTwoComps H.lineGraph B' K' := by
          rintro ⟨f₁, f₂, z₁, z₂, hz₁, hz₂, hf₁, hf₂, hnot⟩
          have h_eq_ey₂ : ∀ (f : B') (z : ↥(B'ᶜ)), z ∈ K'.supp →
              H.lineGraph.Adj f.1 z.1 → f.1 = ey₂ := by
            intro f z hz hfz
            rw [hK'_supp, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
            rcases hz with hz_eq | hz_eq
            · rw [hz_eq] at hfz
              have hmem : f.1 ∈ H.lineGraph.neighborFinset e₀.1 :=
                (H.lineGraph.mem_neighborFinset _ _).mpr hfz.symm
              rw [hnbr0, Finset.mem_insert, Finset.mem_singleton] at hmem
              rcases hmem with h1 | h2
              · exfalso; exact hey₁_c (h1 ▸ f.2)
              · exact h2
            · rw [hz_eq] at hfz
              have hmem : f.1 ∈ H.lineGraph.neighborFinset ey₁ :=
                (H.lineGraph.mem_neighborFinset _ _).mpr hfz.symm
              rw [hnbr1, Finset.mem_insert, Finset.mem_singleton] at hmem
              rcases hmem with h0 | h2
              · exfalso; exact e₀.2 (h0 ▸ f.2)
              · exact h2
          have h1 := h_eq_ey₂ f₁ z₁ hz₁ hf₁
          have h2 := h_eq_ey₂ f₂ z₂ hz₂ hf₂
          exact hnot ((Subtype.ext (h1.trans h2.symm) : f₁ = f₂) ▸ .rfl)
        have hlb : IsLoopBridgePair H.lineGraph B'ᶜ K' := by
          rw [isLoopBridgePair_iff]
          let w : Fin 2 → H.edgeSet := ![e₀.1, ey₁]
          refine ⟨2, le_rfl, w, ey₂, not_not.mpr hey₂_B', ?_, ?_, ?_, ?_, hadj02.symm, hadj12.symm⟩
          · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [w, hne01.symm]
          · intro j
            fin_cases j
            · exact e₀.2
            · exact hey₁_c
          · ext z; rw [hK'_supp]; simp [w, Fin.exists_fin_two, Subtype.ext_iff]
          · intro i hi
            have hi0 : i = 0 := by omega
            subst hi0
            exact hadj01
        have hcard2 : K'.supp.ncard = 2 := by
          rw [hK'_supp, Set.ncard_pair (fun h ↦ hne01 (congrArg Subtype.val h))]
        dsimp only [compPot]
        rw [ite_eq_right_iff.mpr (fun h ↦ (hnot_att h).elim),
          ite_eq_left_iff.mpr (fun h ↦ (h (.inr ⟨hlb, hcard2⟩)).elim)]
      have hboth_ge2 : 2 ≤ H.degree x₁ → 2 ≤ H.degree x₂ → compPot H.lineGraph B' K' = 0 := by
        intro hx1 hx2
        have he₁_B' : e₁ ∈ B' := (hB'_iff hax₁).mpr (by omega)
        have he₂_B' : e₂ ∈ B' := (hB'_iff hax₂).mpr (by omega)
        have hK'_supp : K'.supp = {e₀} := by
          ext z
          constructor
          · intro hz
            have hconnK' := connected_induce_connectedComponent (H.lineGraph.induce B'ᶜ) K'
            obtain ⟨q⟩ := hconnK' ⟨e₀, he₀⟩ ⟨z, hz⟩
            cases q with
            | nil => exact Set.mem_singleton_iff.mpr rfl
            | @cons _ q₁ _ h01 _ =>
              exfalso
              have hmem : q₁.1.1 ∈ H.lineGraph.neighborFinset e₀.1 :=
                (H.lineGraph.mem_neighborFinset _ _).mpr h01
              rw [hnbr_e₀, Finset.mem_insert, Finset.mem_singleton] at hmem
              rcases hmem with h1 | h2
              · exact q₁.1.2 (h1 ▸ he₁_B')
              · exact q₁.1.2 (h2 ▸ he₂_B')
          · rintro rfl; exact he₀
        have hnot_att : ¬ attachesToTwoComps H.lineGraph B' K' := by
          rintro ⟨f₁, f₂, z₁, z₂, hz₁, hz₂, hf₁, hf₂, hnot⟩
          rw [hK'_supp, Set.mem_singleton_iff] at hz₁ hz₂
          rw [hz₁] at hf₁
          rw [hz₂] at hf₂
          have hf1_mem : f₁.1 ∈ H.lineGraph.neighborFinset e₀.1 :=
            (H.lineGraph.mem_neighborFinset _ _).mpr hf₁.symm
          have hf2_mem : f₂.1 ∈ H.lineGraph.neighborFinset e₀.1 :=
            (H.lineGraph.mem_neighborFinset _ _).mpr hf₂.symm
          rw [hnbr_e₀, Finset.mem_insert, Finset.mem_singleton] at hf1_mem hf2_mem
          have hadj12 : H.lineGraph.Adj e₁ e₂ :=
            lineGraph_adj_iff_exists.mpr ⟨he12, a, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩
          rcases hf1_mem with h1 | h1 <;> rcases hf2_mem with h2 | h2
          · exact hnot ((Subtype.ext (h1.trans h2.symm) : f₁ = f₂) ▸ .rfl)
          · have hadjB' : (H.lineGraph.induce B').Adj f₁ f₂ := by
              change H.lineGraph.Adj f₁.1 f₂.1
              rw [h1, h2]
              exact hadj12
            exact hnot hadjB'.reachable
          · have hadjB' : (H.lineGraph.induce B').Adj f₁ f₂ := by
              change H.lineGraph.Adj f₁.1 f₂.1
              rw [h1, h2]
              exact hadj12.symm
            exact hnot hadjB'.reachable
          · exact hnot ((Subtype.ext (h1.trans h2.symm) : f₁ = f₂) ▸ .rfl)
        have hcard1 : K'.supp.ncard ≤ 1 := by rw [hK'_supp, Set.ncard_singleton]
        dsimp only [compPot]
        rw [ite_eq_right_iff.mpr (fun h ↦ (hnot_att h).elim),
          ite_eq_left_iff.mpr (fun h ↦ (h (.inl hcard1)).elim)]
      by_cases hx1 : H.degree x₁ = 1
      · by_cases hx2 : H.degree x₂ = 1
        · exact (hnot_both_one ⟨hx1, hx2⟩).elim
        · exact hcases_pair x₁ x₂ hax₁ hax₂ e₁ e₂ rfl rfl he01 he02 he12 hnbr_e₀ hx1 (by omega)
      · by_cases hx2 : H.degree x₂ = 1
        · have hnbr' : H.lineGraph.neighborFinset e₀.1 = {e₂, e₁} := by
            rw [hnbr_e₀, Finset.pair_comm]
          exact hcases_pair x₂ x₁ hax₂ hax₁ e₂ e₁ rfl rfl he02 he01 he12.symm hnbr' hx2 (by omega)
        · exact hboth_ge2 (by omega) (by omega)
    have hpot0 : compPot H.lineGraph B' K' = 0 := by
      rcases hu_or_v with hu | hv
      · obtain ⟨ha3, hb1⟩ := hdeg13 huv hu hdeg_add_le
        exact htypeI huv ha3 hb1 (Subtype.ext he₀_val.symm)
      · obtain ⟨hb3, ha1⟩ := hdeg13 huv.symm hv (by omega)
        exact htypeI huv.symm hb3 ha1
          (Subtype.ext (by change s(v, u) = e₀.1.1; rw [he₀_val, Sym2.eq_swap]))
    change compPot H.lineGraph B' K' ≤ compPotSup H - 1
    omega
  · push Not at hu_or_v
    have hu_c : u ∈ Bᶜ := hu_or_v.1
    have hv_c : v ∈ Bᶜ := hu_or_v.2
    let K := (H.induce Bᶜ).connectedComponentMk ⟨u, hu_c⟩
    have huK : (⟨u, hu_c⟩ : ↥(Bᶜ)) ∈ K.supp := rfl
    have hadj_uv : (H.induce Bᶜ).Adj ⟨u, hu_c⟩ ⟨v, hv_c⟩ := huv
    have hvK : (⟨v, hv_c⟩ : ↥(Bᶜ)) ∈ K.supp :=
      (ConnectedComponent.mem_supp_iff _ _).mpr ((ConnectedComponent.eq.mpr hadj_uv.reachable).symm)
    have hne_uv : (⟨u, hu_c⟩ : ↥(Bᶜ)) ≠ ⟨v, hv_c⟩ := fun h ↦ huv.ne (congrArg Subtype.val h)
    have h2K : 2 ≤ K.supp.ncard := by
      rw [← Set.ncard_pair hne_uv]
      exact Set.ncard_le_ncard (Set.insert_subset_iff.mpr ⟨huK, Set.singleton_subset_iff.mpr hvK⟩)
    let Kset : Set W := {w : W | ∃ x : K.supp, x.1.1 = w}
    have hK'_sub : ∀ e' : K'.supp, ∀ z : W, z ∈ e'.1.1.1 → z ∈ Kset := by
      intro e'
      have hconnK' := connected_induce_connectedComponent (H.lineGraph.induce B'ᶜ) K'
      obtain ⟨q⟩ := hconnK' ⟨e₀, he₀⟩ e'
      suffices ∀ {p₁ p₂ : ↥K'.supp}
          (w : ((H.lineGraph.induce B'ᶜ).induce K'.supp).Walk p₁ p₂),
          (∀ z : W, z ∈ p₁.1.1.1 → z ∈ Kset) → ∀ z : W, z ∈ p₂.1.1.1 → z ∈ Kset by
        apply this q
        intro z hz
        rw [he₀_val, Sym2.mem_iff] at hz
        rcases hz with hzu | hzv
        · exact ⟨⟨⟨u, hu_c⟩, huK⟩, hzu.symm⟩
        · exact ⟨⟨⟨v, hv_c⟩, hvK⟩, hzv.symm⟩
      intro p₁ p₂ w
      induction w with
      | nil => exact id
      | @cons q₁ q₂ _ hq₁₂ _ ih =>
        intro hq₁
        apply ih
        have hadjL : H.lineGraph.Adj q₁.1.1 q₂.1.1 := hq₁₂
        obtain ⟨hne_q, z, hz1, hz2⟩ := lineGraph_adj_iff_exists.mp hadjL
        obtain ⟨x, hxz⟩ := hq₁ z hz1
        have hdeg_z2 : 2 ≤ H.degree z := by
          let z' := Sym2.Mem.other hz1
          let z'' := Sym2.Mem.other hz2
          have hq1_eq : q₁.1.1.1 = s(z, z') := (Sym2.other_spec hz1).symm
          have hq2_eq : q₂.1.1.1 = s(z, z'') := (Sym2.other_spec hz2).symm
          have hne_zz : z' ≠ z'' :=
            fun heq ↦ hne_q (Subtype.ext (hq1_eq.trans (by rw [heq, ← hq2_eq])))
          have hadj1 : H.Adj z z' := by rw [← H.mem_edgeSet, ← hq1_eq]; exact q₁.1.1.2
          have hadj2 : H.Adj z z'' := by rw [← H.mem_edgeSet, ← hq2_eq]; exact q₂.1.1.2
          rw [← H.card_neighborFinset_eq_degree]
          have hsub : ({z', z''} : Finset W) ⊆ H.neighborFinset z := by
            intro t ht
            rw [SimpleGraph.mem_neighborFinset]
            simp only [Finset.mem_insert, Finset.mem_singleton] at ht
            rcases ht with rfl | rfl
            exacts [hadj1, hadj2]
          exact (Finset.card_pair hne_zz).symm.trans_le (Finset.card_le_card hsub)
        let z'' := Sym2.Mem.other hz2
        have hq2_eq : q₂.1.1.1 = s(z, z'') := (Sym2.other_spec hz2).symm
        have hadj2 : H.Adj z z'' := by rw [← H.mem_edgeSet, ← hq2_eq]; exact q₂.1.1.2
        have hz''_Bc : z'' ∈ Bᶜ := by
          intro hz''B
          have hdeg_z''3 : 3 ≤ H.degree z'' := (mem_branchSet_iff).mp hz''B
          have hdeg_q2 : 3 ≤ H.lineGraph.degree q₂.1.1 := by
            have := proposition_degree_lineGraph_edge H hadj2
            rw [show (⟨s(z, z''), hadj2⟩ : H.edgeSet) = q₂.1.1 from
              Subtype.ext hq2_eq.symm] at this
            omega
          exact q₂.1.2 ((mem_branchSet_iff).mpr hdeg_q2)
        have hz''_K : (⟨z'', hz''_Bc⟩ : ↥(Bᶜ)) ∈ K.supp := by
          have hadj_ind : (H.induce Bᶜ).Adj x.1 ⟨z'', hz''_Bc⟩ := by
            change H.Adj x.1.1 z''
            exact hxz ▸ hadj2
          exact (ConnectedComponent.mem_supp_iff _ _).mpr
            ((ConnectedComponent.eq.mpr hadj_ind.reachable).symm.trans x.2)
        intro t ht
        rw [hq2_eq, Sym2.mem_iff] at ht
        rcases ht with rfl | rfl
        · exact ⟨x, hxz⟩
        · exact ⟨⟨⟨z'', hz''_Bc⟩, hz''_K⟩, rfl⟩
    let K_G := (H.induce Bᶜ).induce K.supp
    have hBne : B.Nonempty := by
      have : Nonempty W := hprol.1.nonempty
      obtain ⟨w₀, hw₀⟩ := H.exists_maximal_degree_vertex
      exact ⟨w₀, (mem_branchSet_iff).mpr (hw₀ ▸ hprol.2.1)⟩
    have hTreeK : K_G.IsTree := isTree_component hprol.1 hBne K
    have hK'_card_le : K'.supp.ncard ≤ K.supp.ncard - 1 := by
      let toEdge : K_G.edgeSet → H.edgeSet := fun ⟨e, he⟩ ↦
        ⟨Sym2.map (fun x : K.supp ↦ x.1.1) e, by
          induction e using Sym2.ind with | _ a b =>
            exact H.mem_edgeSet.mpr (K_G.mem_edgeSet.mp he)⟩
      have hinj : Function.Injective toEdge := fun a b hab ↦
        Subtype.ext (Sym2.map.injective (fun _ _ h ↦ Subtype.ext (Subtype.ext h))
          (congrArg Subtype.val hab))
      have hsub : (K'.supp.toFinset.image (fun x : ↥(B'ᶜ) ↦ x.1)) ⊆
          (Finset.univ : Finset K_G.edgeSet).image toEdge := by
        intro e he
        rw [Finset.mem_image] at he ⊢
        obtain ⟨x, hx, rfl⟩ := he
        have hx' : x ∈ K'.supp := Set.mem_toFinset.mp hx
        obtain ⟨a, b, he_val⟩ : ∃ a b : W, x.1.1 = s(a, b) :=
          Sym2.ind (fun y₁ y₂ ↦ ⟨y₁, y₂, rfl⟩) x.1.1
        obtain ⟨xa, hxa⟩ := hK'_sub ⟨x, hx'⟩ a (he_val ▸ Sym2.mem_mk_left a b)
        obtain ⟨xb, hxb⟩ := hK'_sub ⟨x, hx'⟩ b (he_val ▸ Sym2.mem_mk_right a b)
        have hadj_ab : K_G.Adj xa xb := by
          change H.Adj xa.1.1 xb.1.1
          rw [hxa, hxb, ← H.mem_edgeSet, ← he_val]
          exact x.1.2
        refine ⟨⟨s(xa, xb), hadj_ab⟩, Finset.mem_univ _, Subtype.ext ?_⟩
        change s(xa.1.1, xb.1.1) = x.1.1
        rw [hxa, hxb, ← he_val]
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ Subtype.val_injective,
        Finset.card_image_of_injective _ hinj, Finset.card_univ, ← SimpleGraph.edgeFinset_card,
        ← Set.ncard_eq_toFinset_card'] at h1
      have htree_c := hTreeK.card_edgeFinset
      have hK_ft : K.supp.ncard = Fintype.card K.supp := by
        rw [Set.ncard_eq_toFinset_card', Set.toFinset_card]
      omega
    have hpotK_le : compPot H B K ≤ compPotSup H := le_compPotSup K
    change compPot H.lineGraph B' K' ≤ compPotSup H - 1
    by_cases hatt : attachesToTwoComps H B K
    · have hpotK : compPot H B K = K.supp.ncard := by
        dsimp only [compPot]; rw [ite_eq_left_iff.mpr (fun h ↦ (h hatt).elim)]
      have hpotK' : compPot H.lineGraph B' K' ≤ K'.supp.ncard := by
        dsimp only [compPot]; split_ifs <;> omega
      omega
    · have hnot_att' : ¬ attachesToTwoComps H.lineGraph B' K' := by
        rintro ⟨f₁, f₂, y₁, y₂, hy₁, hy₂, hf₁, hf₂, hnot⟩
        have extract_B : ∀ (f : B') (y : ↥(B'ᶜ)), y ∈ K'.supp → H.lineGraph.Adj f.1 y.1 →
            ∃ (b : B) (x : K.supp), H.Adj b.1 x.1.1 ∧ b.1 ∈ f.1.1 := by
          intro f y hy hfy
          obtain ⟨-, z, hzf, hzy⟩ := lineGraph_adj_iff_exists.mp hfy
          obtain ⟨x, hxz⟩ := hK'_sub ⟨y, hy⟩ z hzy
          let b := Sym2.Mem.other hzf
          have hf_eq : f.1.1 = s(z, b) := (Sym2.other_spec hzf).symm
          have hzb : H.Adj z b := by rw [← H.mem_edgeSet, ← hf_eq]; exact f.1.2
          have hb_B : b ∈ B := by
            by_contra hb_c
            have hdeg_z : H.degree z ≤ 2 := (mem_branchSetCompl_iff).mp (hxz ▸ x.1.2)
            have hdeg_b : H.degree b ≤ 2 := (mem_branchSetCompl_iff).mp hb_c
            have hdeg_f : 3 ≤ H.lineGraph.degree f.1 := (mem_branchSet_iff).mp f.2
            have := proposition_degree_lineGraph_edge H hzb
            rw [show (⟨s(z, b), hzb⟩ : H.edgeSet) = f.1 from Subtype.ext hf_eq.symm] at this
            omega
          exact ⟨⟨b, hb_B⟩, x, hxz ▸ hzb.symm, hf_eq ▸ Sym2.mem_mk_right z b⟩
        obtain ⟨b₁, x₁, hb₁x, hb₁f⟩ := extract_B f₁ y₁ hy₁ hf₁
        obtain ⟨b₂, x₂, hb₂x, hb₂f⟩ := extract_B f₂ y₂ hy₂ hf₂
        have hreach_B : (H.induce B).Reachable b₁ b₂ := by
          by_contra hno_B
          exact hatt ⟨b₁, b₂, x₁.1, x₂.1, x₁.2, x₂.2, hb₁x, hb₂x, hno_B⟩
        exact hnot (lineGraph_induce_branchSet_reachable_of_adj hreach_B f₁ f₂ hb₁f hb₂f)
      by_cases hlb2 : IsLoopBridgePair H Bᶜ K ∧ K.supp.ncard = 2
      · have hK'_le1 : K'.supp.ncard ≤ 1 := by omega
        have hpotK' : compPot H.lineGraph B' K' = 0 := by
          dsimp only [compPot]
          rw [ite_eq_right_iff.mpr (fun h ↦ (hnot_att' h).elim),
            ite_eq_left_iff.mpr (fun h ↦ (h (.inl hK'_le1)).elim)]
        omega
      · have hpotK : compPot H B K = K.supp.ncard - 1 := by
          dsimp only [compPot]
          rw [ite_eq_right_iff.mpr (fun h ↦ (hatt h).elim),
            ite_eq_right_iff.mpr
              (fun h ↦ (h.elim (fun h1 ↦ absurd h1 (by omega)) hlb2).elim)]
        have hpotK' : compPot H.lineGraph B' K' ≤ K'.supp.ncard - 1 := by
          dsimp only [compPot]
          rw [ite_eq_right_iff.mpr (fun h ↦ (hnot_att' h).elim)]
          split_ifs <;> omega
        omega

private lemma isHamiltonian_iterLineGraph_two_of_pot_zero {W : Type u} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hconn : H.Connected) (hB2 : 2 ≤ (branchSet H).ncard)
    (hpot0 : compPotSup H = 0) :
    (iterLineGraph H 2).IsHamiltonian := by
  classical
  have hcomp_zero := compPotSup_eq_zero_iff.mp hpot0
  have hBne : (branchSet H).Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
  have hno_att : ∀ K : (H.induce (branchSet H)ᶜ).ConnectedComponent,
      ¬ attachesToTwoComps H (branchSet H) K := fun K hatt ↦ by
    have hk0 := hcomp_zero K
    dsimp only [compPot] at hk0
    rw [ite_eq_left_iff.mpr (fun h ↦ (h hatt).elim)] at hk0
    have hpos : 0 < K.supp.ncard := (Set.ncard_pos).mpr K.nonempty_supp
    omega
  have hB_conn := connected_induce_branchSet_of_not_attaches hconn hBne hno_att
  have hcomp : ∀ K : (H.induce (branchSet H)ᶜ).ConnectedComponent,
      K.supp.ncard ≤ 1 ∨ IsLoopBridgePair H (branchSet H)ᶜ K := fun K ↦ by
    have hk0 := hcomp_zero K
    dsimp only [compPot] at hk0
    rw [ite_eq_right_iff.mpr (fun h ↦ (hno_att K h).elim)] at hk0
    by_cases h0 : K.supp.ncard ≤ 1 ∨ (IsLoopBridgePair H (branchSet H)ᶜ K ∧ K.supp.ncard = 2)
    · rcases h0 with hle1 | ⟨hlb, _⟩
      · exact .inl hle1
      · exact .inr hlb
    · rw [ite_eq_right_iff.mpr (fun h ↦ (h0 h).elim)] at hk0
      exact .inl (by omega)
  exact isHamiltonian_iterLineGraph_two_of_clique_cycle hconn (branchSet H) (branchSet_def H)
    hB2 hB_conn hcomp

private lemma isHamiltonian_iterLineGraph_pot_add_two (m : ℕ) :
    ∀ {W : Type u} [Fintype W] [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj],
      IsProlific H → ¬ IsPathGraph H → 2 ≤ (branchSet H).ncard → compPotSup H ≤ m →
      (iterLineGraph H (m + 2)).IsHamiltonian := by
  induction m with
  | zero =>
    intro W _ _ H _ hprol _ hB2 hpot0
    exact isHamiltonian_iterLineGraph_two_of_pot_zero hprol.1 hB2 (by omega)
  | succ m ih =>
    intro W _ _ H _ hprol hnpath hB2 hpot_le
    by_cases hpot0 : compPotSup H = 0
    · have hham2 := isHamiltonian_iterLineGraph_two_of_pot_zero hprol.1 hB2 hpot0
      exact isHamiltonian_iterLineGraph_mono hprol.1 hnpath hham2 (by omega)
    · have hpos : 0 < compPotSup H := by omega
      have hprolL := isProlific_lineGraph_of_pos_pot hprol hnpath hB2 hpos
      have hnpathL := not_isPathGraph_iterLineGraph_aux H hprol.1 hnpath 1
      have hB2L := two_le_ncard_branchSet_lineGraph hprol.1 hB2 hpos
      have hpotL : compPotSup H.lineGraph ≤ m := by
        rw [compPotSup_le_iff]
        intro K'
        have := compPot_lineGraph_le_sub_one hprol hpos K'
        omega
      have hhamL := ih hprolL hnpathL hB2L hpotL
      have hiso := iterLineGraphLineGraphIso H (m + 2)
      exact (isHamiltonian_congr_inst (H := iterLineGraph H (m + 1 + 2))).mp
        ((isHamiltonian_of_iso hiso).mpr hhamL)

/-! ### 3. Main Eventual Hamiltonicity Theorem -/

/-- **Proposition (`prop:eventually-hamiltonian`, Chartrand 1968)**: for every connected finite
graph `G` on `n` vertices that is not a path graph, `L^k(G)` is Hamiltonian for all `k ≥ n - 3`. -/
theorem proposition_eventually_hamiltonian {V : Type u} [Fintype V] (G : SimpleGraph V)
    (hconn : G.Connected) (hnpath : ¬ IsPathGraph G) {k : ℕ}
    (hk : Fintype.card V - 3 ≤ k) :
    by classical exact (iterLineGraph G k).IsHamiltonian := by
  classical
  have h3 : 3 ≤ Fintype.card V := by
    by_contra hlt
    exact hnpath (isPathGraph_of_card_le_two G hconn (by omega))
  suffices hbase : (iterLineGraph G (Fintype.card V - 3)).IsHamiltonian by
    have hres := isHamiltonian_iterLineGraph_mono hconn hnpath hbase hk
    exact (isHamiltonian_congr_inst (H := iterLineGraph G k)).mp hres
  by_cases hle4 : Fintype.card V ≤ 4
  · exact isHamiltonian_of_card_three_four G hconn hnpath h3 hle4
  · have h5 : 5 ≤ Fintype.card V := by omega
    by_cases hcyc : IsCycleGraph G
    · obtain ⟨m, hm, ⟨isoC⟩⟩ := hcyc
      have hham0 := (isHamiltonian_of_iso isoC).mpr (SimpleGraph.isHamiltonian_cycleGraph hm)
      exact isHamiltonian_iterLineGraph_mono hconn hnpath
        ((isHamiltonian_congr_inst (H := iterLineGraph G 0)).mp hham0) (by omega)
    · have hnclaw : ¬ IsClawGraph G := by
        rintro ⟨isoCl⟩
        have hcard := Fintype.card_congr isoCl.toEquiv
        simp at hcard
        omega
      have hprol : IsProlific G :=
        isProlific_iff_connected_and_not_path_cycle_claw.mpr ⟨hconn, hnpath, hcyc, hnclaw⟩
      have hB_pos : 1 ≤ (branchSet G).ncard := by
        have : Nonempty V := hconn.nonempty
        obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
        have hvB : v ∈ branchSet G := (mem_branchSet_iff).mpr (hv ▸ hprol.2.1)
        exact (Set.ncard_pos).mpr ⟨v, hvB⟩
      rcases (by omega : (branchSet G).ncard = 1 ∨ 2 ≤ (branchSet G).ncard) with hB1 | hB2
      · exact isHamiltonian_of_ncard_branchSet_eq_one G hconn h5 hB1
      · by_cases hlarge : ∃ K : (G.induce (branchSet G)ᶜ).ConnectedComponent,
            Fintype.card V - 4 ≤ compPot G (branchSet G) K
        · obtain ⟨K, hK⟩ := hlarge
          exact isHamiltonian_of_large_compPot G hconn h5 hB2 K hK
        · push Not at hlarge
          have hpot_le : compPotSup G ≤ Fintype.card V - 5 := by
            rw [compPotSup_le_iff]
            intro K
            have := hlarge K
            omega
          have hham := isHamiltonian_iterLineGraph_pot_add_two (Fintype.card V - 5)
            hprol hnpath hB2 hpot_le
          rw [show Fintype.card V - 5 + 2 = Fintype.card V - 3 by omega] at hham
          exact (isHamiltonian_congr_inst (H := iterLineGraph G (Fintype.card V - 3))).mp hham

end Papers.arxiv_2602_09585
