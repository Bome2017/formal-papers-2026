module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorik Jooken, Carol T. Zamfirescu,
   "Counting Hamiltonian paths between prescribed vertices in traceable graphs with a forbidden
   induced subgraph", arXiv:2606.02279, https://arxiv.org/abs/2606.02279. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_02279.TwoSwitch
public import PaperLib.Combinatorics.SimpleGraph.UniquelyHamiltonian.Thomassen
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.Combinatorics.TrianglePacking.CliqueDecomposition
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Independence Bound and Optimal Exponential Growth for $P_3 + sP_1$-Free Graphs (Section 4)

This module formalizes the second half of Section 4 of Jooken and Zamfirescu (*Counting
Hamiltonian paths between prescribed vertices in traceable graphs with a forbidden induced
subgraph*): the linear independence bound $\alpha(G) \le 5s + 6$ for $P_3 + s P_1$-free graphs
with a unique Hamiltonian path between two prescribed endpoints, its $2$-switch and exponential
path-counting corollaries, and the $2^{\Theta(s)}$ asymptotic bounds on $R(5s+7, 5s+10)$.

## Main declarations

* `Papers.arxiv_2606_02279.th_mainTheorem`: any $P_3 + s P_1$-free finite graph with
  `G.hamPathCount v₁ vₙ = 1` satisfies `G.indepNum ≤ 5 * s + 6`.
* `Papers.arxiv_2606_02279.cor_P3PlussP12Switch`: any $P_3 + s P_1$-free graph on
  `SimpleGraph.cliqueRamsey (5 * s + 7) (5 * s + 10)` vertices with a Hamiltonian `a`-`b` path `p`
  has a second Hamiltonian `a`-`b` path `p' ≠ p`.
* `Papers.arxiv_2606_02279.cor_countingsP3PlussP1`: every traceable $P_3 + s P_1$-free graph has
  at least `2 ^ (Fintype.card V / SimpleGraph.cliqueRamsey (5 * s + 7) (5 * s + 10))` Hamiltonian
  `a`-`b` paths.
* `Papers.arxiv_2606_02279.two_pow_le_ramsey_5s7`,
  `Papers.arxiv_2606_02279.ramsey_5s7_le_two_pow`, and
  `Papers.arxiv_2606_02279.obs_Ramsey2ThetaS`: explicit non-asymptotic bounds and
  $R(5s+7, 5s+10) = 2^{\Theta(s)}$.

## Source correspondence

Corresponds to `main__3_.tex`, Section 4:
* `\label{lem:CycleRedGreen}`, `\label{lem:PathRedGreen}`: proved in
  `PaperLib.Combinatorics.SimpleGraph.UniquelyHamiltonian.Thomassen`
  (`SimpleGraph.two_le_hamCycleCount_of_redGreen`,
  `SimpleGraph.two_le_hamPathCount_of_redGreen`).
* `\label{th:mainTheorem}`: `th_mainTheorem`.
* `\label{cor:P3PlussP12Switch}`: `cor_P3PlussP12Switch`.
* `\label{cor:countingsP3PlussP1}`: `cor_countingsP3PlussP1`.
* `\label{obs:Ramsey2ThetaS}`: `two_pow_le_ramsey_5s7`, `ramsey_5s7_le_two_pow`,
  `obs_Ramsey2ThetaS`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_02279

open SimpleGraph Finset
open scoped List

/-! ### 1. Connected $P_3$-Free Graphs and Walk-Index Helpers -/

section WalkHelpers

private lemma complete_of_connected_p3Free_aux {V : Type*} {G : SimpleGraph V}
    (hfree : G.IsInducedSubgraphFree (p3PlusSP1 0)) :
    ∀ (m : ℕ) {u v : V} (q : G.Walk u v), q.length = m → u ≠ v → G.Adj u v := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro u v q hlen huv
    by_contra hnot
    cases q with
    | nil => exact huv rfl
    | @cons _ w _ hadj_uw r =>
      by_cases hwv : w = v
      · subst hwv; exact hnot hadj_uw
      · cases r with
        | nil => exact hwv rfl
        | @cons _ z _ hadj_wz r' =>
          by_cases hzu : z = u
          · subst hzu
            have hlt : r'.length < m := by simp [← hlen]
            exact hnot (ih r'.length hlt r' rfl huv)
          · by_cases hadj_uz : G.Adj u z
            · have hlt : (Walk.cons hadj_uz r').length < m := by simp [← hlen]
              exact hnot (ih _ hlt (Walk.cons hadj_uz r') rfl huv)
            · have hne_uz : u ≠ z := fun h ↦ hzu h.symm
              exact not_isInducedSubgraphFree_p3PlusSP1_of hadj_uw hadj_wz hadj_uz hne_uz
                Fin.elim0 (fun i ↦ Fin.elim0 i) (fun i ↦ Fin.elim0 i)
                (fun i ↦ Fin.elim0 i) (fun i ↦ Fin.elim0 i) hfree

private lemma indepNum_le_one_of_connected_p3Free {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) (hfree : G.IsInducedSubgraphFree (p3PlusSP1 0)) :
    G.indepNum ≤ 1 := by
  have hadj : ∀ u v : V, u ≠ v → G.Adj u v := fun u v huv ↦ by
    obtain ⟨q⟩ := hconn u v
    exact complete_of_connected_p3Free_aux hfree q.length q rfl huv
  obtain ⟨I, hI_ind, hI_card⟩ := G.exists_isNIndepSet_indepNum
  rw [← hI_card]
  exact Finset.card_le_one.mpr fun u hu v hv ↦ by_contra fun huv ↦
    hI_ind hu hv huv (hadj u v huv)

private lemma idxOf_lt_card {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {a b : V} {p : G.Walk a b} (hp : p.IsHamiltonian) (v : V) :
    p.support.idxOf v < Fintype.card V := by
  rw [← hp.length_support]
  exact List.idxOf_lt_length_of_mem (hp.mem_support v)

private lemma idxOf_getVert_eq {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {a b : V} {p : G.Walk a b} (hp : p.IsHamiltonian) {i : ℕ} (hi : i < Fintype.card V) :
    p.support.idxOf (p.getVert i) = i := by
  have h1 : p.support.idxOf (p.getVert i) ≤ p.length := by
    have hlt := idxOf_lt_card hp (p.getVert i)
    rw [hp.length_eq]
    omega
  have h2 : i ≤ p.length := by rw [hp.length_eq]; omega
  exact hp.isPath.getVert_injOn h1 h2 (p.getVert_support_idxOf (p.getVert_mem_support i))

private lemma idxOf_inj {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {a b : V} {p : G.Walk a b} (hp : p.IsHamiltonian) :
    Function.Injective (fun v ↦ p.support.idxOf v) := fun u v h ↦ by
  dsimp only at h
  rw [← p.getVert_support_idxOf (hp.mem_support u),
    ← p.getVert_support_idxOf (hp.mem_support v), h]

private lemma idxOf_start {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {a b : V} {p : G.Walk a b} (hp : p.IsHamiltonian) : p.support.idxOf a = 0 := by
  let _ : Fintype V := hp.fintype
  have h0 : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨a⟩
  simpa using idxOf_getVert_eq hp h0

private lemma idxOf_end {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {a b : V} {p : G.Walk a b} (hp : p.IsHamiltonian) :
    p.support.idxOf b = Fintype.card V - 1 := by
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨b⟩
  have h := idxOf_getVert_eq hp (Nat.sub_lt hpos Nat.zero_lt_one)
  conv_lhs at h => rw [← hp.length_eq, p.getVert_length]
  exact h

private lemma mem_edges_iff_idxOf {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {a b : V} {p : G.Walk a b} (hp : p.IsHamiltonian) (u v : V) :
    s(u, v) ∈ p.edges ↔
      p.support.idxOf u + 1 = p.support.idxOf v ∨ p.support.idxOf v + 1 = p.support.idxOf u := by
  let _ : Fintype V := hp.fintype
  constructor
  · intro hmem
    obtain ⟨i, hi, heq⟩ := (Walk.mk_mem_edges_iff_exists p).mp hmem
    have hi1 : i < Fintype.card V := by rw [hp.length_eq] at hi; omega
    have hi2 : i + 1 < Fintype.card V := by rw [hp.length_eq] at hi; omega
    have hidx1 := idxOf_getVert_eq hp hi1
    have hidx2 := idxOf_getVert_eq hp hi2
    rcases Sym2.eq_iff.mp heq with ⟨hu, hv⟩ | ⟨hv, hu⟩
    · left; rw [← hu, ← hv, hidx1, hidx2]
    · right; rw [← hu, ← hv, hidx1, hidx2]
  · intro h
    rcases h with h | h
    · have hv_lt := idxOf_lt_card hp v
      have hu_lt : p.support.idxOf u < p.edges.length := by
        rw [Walk.length_edges, hp.length_eq]; omega
      have hed := p.getElem_edges hu_lt
      rw [p.getVert_support_idxOf (hp.mem_support u), h,
        p.getVert_support_idxOf (hp.mem_support v)] at hed
      exact hed ▸ List.getElem_mem hu_lt
    · have hu_lt := idxOf_lt_card hp u
      have hv_lt : p.support.idxOf v < p.edges.length := by
        rw [Walk.length_edges, hp.length_eq]; omega
      have hed := p.getElem_edges hv_lt
      rw [p.getVert_support_idxOf (hp.mem_support v), h,
        p.getVert_support_idxOf (hp.mem_support u), Sym2.eq_swap] at hed
      exact hed ▸ List.getElem_mem hv_lt

private lemma red_neighbor_mem_pair {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {a b : V} {p : G.Walk a b} (hp : p.IsHamiltonian) {x u : V}
    (hxu : s(x, u) ∈ p.edges) :
    u ∈ ({p.getVert (p.support.idxOf x + 1), p.getVert (p.support.idxOf x - 1)} : Finset V) := by
  rw [Finset.mem_insert, Finset.mem_singleton]
  rcases (mem_edges_iff_idxOf hp x u).mp hxu with h | h
  · left
    rw [h, p.getVert_support_idxOf (hp.mem_support u)]
  · right
    have hsub : p.support.idxOf x - 1 = p.support.idxOf u := by omega
    rw [hsub, p.getVert_support_idxOf (hp.mem_support u)]

end WalkHelpers

/-! ### 2. Rerouting Walk Helper for Claim 7 -/

section ReroutingWalk

private def rerouteAux {V : Type*} {G : SimpleGraph V} {v₁ vₙ : V}
    (p : G.Walk v₁ vₙ) {a b c : ℕ} (ha : 0 < a) (hab : a + 1 < b) (hbc : b + 1 < c)
    (h1 : G.Adj (p.getVert (a - 1)) (p.getVert b))
    (h2 : G.Adj (p.getVert (c - 1)) (p.getVert a))
    (h3 : G.Adj (p.getVert (b - 1)) (p.getVert c)) : G.Walk v₁ vₙ :=
  let w₁ : G.Walk v₁ (p.getVert (a - 1)) := p.take (a - 1)
  let w₃ : G.Walk (p.getVert b) (p.getVert (c - 1)) :=
    ((p.take (c - 1)).drop b).copy (by simp [show b ≤ c - 1 by omega]) rfl
  let w₂ : G.Walk (p.getVert a) (p.getVert (b - 1)) :=
    ((p.take (b - 1)).drop a).copy (by simp [show a ≤ b - 1 by omega]) rfl
  let w₄ : G.Walk (p.getVert c) vₙ := p.drop c
  w₁.append (Walk.cons h1 (w₃.append (Walk.cons h2 (w₂.append (Walk.cons h3 w₄)))))

private lemma rerouteAux_support {V : Type*} {G : SimpleGraph V} {v₁ vₙ : V}
    (p : G.Walk v₁ vₙ) {a b c : ℕ} (ha : 0 < a) (hab : a + 1 < b) (hbc : b + 1 < c)
    (hc : c ≤ p.length)
    (h1 : G.Adj (p.getVert (a - 1)) (p.getVert b))
    (h2 : G.Adj (p.getVert (c - 1)) (p.getVert a))
    (h3 : G.Adj (p.getVert (b - 1)) (p.getVert c)) :
    (rerouteAux p ha hab hbc h1 h2 h3).support =
      p.support.take a ++ (p.support.take c).drop b ++
        (p.support.take b).drop a ++ p.support.drop c := by
  dsimp only [rerouteAux]
  rw [Walk.support_append, Walk.support_cons, List.tail_cons,
    Walk.support_append, Walk.support_cons, List.tail_cons,
    Walk.support_append, Walk.support_cons, List.tail_cons,
    Walk.support_copy, Walk.support_copy,
    Walk.drop_support_eq_support_drop_min, Walk.drop_support_eq_support_drop_min,
    Walk.drop_support_eq_support_drop_min,
    Walk.support_take, Walk.support_take, Walk.support_take,
    Walk.take_length, Walk.take_length]
  have hc1_le : c - 1 ≤ p.length := by omega
  have hb1_le : b - 1 ≤ p.length := by omega
  have hc_sub_add : c - 1 + 1 = c := by omega
  have hb_sub_add : b - 1 + 1 = b := by omega
  have ha_sub_add : a - 1 + 1 = a := by omega
  rw [Nat.min_eq_left hc1_le, Nat.min_eq_left hb1_le,
    Nat.min_eq_left (by omega : b ≤ c - 1),
    Nat.min_eq_left (by omega : a ≤ b - 1),
    Nat.min_eq_left hc,
    ha_sub_add, hb_sub_add, hc_sub_add,
    List.append_assoc, List.append_assoc]

private lemma rerouteList_perm {α : Type*} (L : List α) {a b c : ℕ}
    (hab : a ≤ b) (hbc : b ≤ c) :
    L.take a ++ (L.take c).drop b ++ (L.take b).drop a ++ L.drop c ~ L := by
  have hsplit1 : L.take a ++ (L.take b).drop a = L.take b := by
    have h := List.take_append_drop a (L.take b)
    rwa [List.take_take, Nat.min_eq_left hab] at h
  have hsplit2 : L.take b ++ (L.take c).drop b = L.take c := by
    have h := List.take_append_drop b (L.take c)
    rwa [List.take_take, Nat.min_eq_left hbc] at h
  have hswap : L.take a ++ ((L.take c).drop b ++ (L.take b).drop a) ++ L.drop c ~
      L.take a ++ ((L.take b).drop a ++ (L.take c).drop b) ++ L.drop c := by
    refine List.Perm.append_right _ (List.Perm.append_left _ List.perm_append_comm)
  have hassoc1 : L.take a ++ (L.take c).drop b ++ (L.take b).drop a ++ L.drop c =
      L.take a ++ ((L.take c).drop b ++ (L.take b).drop a) ++ L.drop c := by
    simp [List.append_assoc]
  have hassoc2 : L.take a ++ ((L.take b).drop a ++ (L.take c).drop b) ++ L.drop c =
      ((L.take a ++ (L.take b).drop a) ++ (L.take c).drop b) ++ L.drop c := by
    simp [List.append_assoc]
  rw [hassoc1]
  refine hswap.trans ?_
  rw [hassoc2, hsplit1, hsplit2, List.take_append_drop]

private lemma rerouteWalk_contradicts_hamPathCount_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {v₁ vₙ : V} {p : G.Walk v₁ vₙ} (hp : p.IsHamiltonian)
    (huniq : G.hamPathCount v₁ vₙ = 1)
    {a b c : ℕ} (ha : 0 < a) (hab : a + 1 < b) (hbc : b + 1 < c) (hc : c ≤ p.length)
    (h1 : G.Adj (p.getVert (a - 1)) (p.getVert b))
    (h2 : G.Adj (p.getVert (c - 1)) (p.getVert a))
    (h3 : G.Adj (p.getVert (b - 1)) (p.getVert c)) : False := by
  let w := rerouteAux p ha hab hbc h1 h2 h3
  let l := p.support.take a ++ (p.support.take c).drop b ++
    (p.support.take b).drop a ++ p.support.drop c
  have hsupp : w.support = l := rerouteAux_support p ha hab hbc hc h1 h2 h3
  have hchain : l.IsChain G.Adj := hsupp ▸ w.isChain_adj_support
  have hhead : l.head? = some v₁ := by
    rw [← hsupp, List.head?_eq_getElem?, List.getElem?_eq_getElem (by simp),
      Walk.support_getElem_zero]
  have hlast : l.getLast? = some vₙ := by
    rw [← hsupp, List.getLast?_eq_some_getLast (Walk.support_ne_nil _), Walk.getLast_support]
  let p' := walkOfHamList l hchain hhead hlast
  have hperm : l ~ p.support := rerouteList_perm p.support (by omega) (by omega)
  have hp'_ham : p'.IsHamiltonian := walkOfHamList_isHamiltonian l
    (hperm.nodup_iff.mpr hp.isPath.support_nodup)
    (hperm.length_eq.trans hp.length_support) hchain hhead hlast
  have hp'_eq_w : p' = w := Walk.ext_support ((walkOfHamList_support l hchain hhead hlast).trans
    hsupp.symm)
  have hedge_in : s(p.getVert (a - 1), p.getVert b) ∈ p'.edges := by
    rw [hp'_eq_w]
    dsimp only [w, rerouteAux]
    simp [Walk.edges_append, Walk.edges_cons]
  have hedge_notin : s(p.getVert (a - 1), p.getVert b) ∉ p.edges := by
    intro hmem
    have hb_lt : b < Fintype.card V := by rw [hp.length_eq] at hc; omega
    have ha_lt : a - 1 < Fintype.card V := by omega
    rcases (mem_edges_iff_idxOf hp _ _).mp hmem with hpos | hpos <;>
      rw [idxOf_getVert_eq hp ha_lt, idxOf_getVert_eq hp hb_lt] at hpos <;> omega
  have hne : p'.edges.toFinset ≠ p.edges.toFinset := by
    intro heq
    have := Finset.ext_iff.mp heq s(p.getVert (a - 1), p.getVert b)
    rw [List.mem_toFinset, List.mem_toFinset] at this
    exact hedge_notin (this.mp hedge_in)
  have hm1 : p.edges.toFinset ∈ G.hamPathEdgeSets v₁ vₙ :=
    mem_hamPathEdgeSets_iff_isHamiltonian.mpr ⟨p, hp, fun _ ↦ List.mem_toFinset⟩
  have hm2 : p'.edges.toFinset ∈ G.hamPathEdgeSets v₁ vₙ :=
    mem_hamPathEdgeSets_iff_isHamiltonian.mpr ⟨p', hp'_ham, fun _ ↦ List.mem_toFinset⟩
  have htwo : 2 ≤ G.hamPathCount v₁ vₙ := by
    rw [hamPathCount_def]
    exact Finset.one_lt_card.mpr ⟨p'.edges.toFinset, hm2, p.edges.toFinset, hm1, hne⟩
  omega

end ReroutingWalk

/-! ### 3. Main Independence Bound (`th_mainTheorem`) -/

section MainTheorem

private def isBad {V : Type*} (G : SimpleGraph V) {a b : V} (p : G.Walk a b)
    (I : Finset V) (x : V) : Prop :=
  x ∉ I ∧ ∀ u ∈ I, G.Adj x u → s(x, u) ∈ p.edges

private def onlyNeighbor {V : Type*} (G : SimpleGraph V) (I : Finset V) (w u : V) : Prop :=
  w ∉ I ∧ ∀ z ∈ I, G.Adj w z → z = u

private lemma onlyNeighbor_adj {V : Type*} [Finite V] {G : SimpleGraph V} {I : Finset V}
    (hI_ind : G.IsIndepSet (I : Set V)) (hI_max : I.card = G.indepNum) {w u : V}
    (hw : onlyNeighbor G I w u) : G.Adj w u ∧ u ∈ I := by
  classical
  have hex : ∃ z ∈ I, G.Adj w z := by
    by_contra! hno
    have hIns_ind : G.IsIndepSet ((insert w I : Finset V) : Set V) := by
      intro x hx y hy hxy hadj
      rw [Finset.mem_coe, Finset.mem_insert] at hx hy
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · exact hxy rfl
      · exact hno y hy hadj
      · exact hno x hx hadj.symm
      · exact hI_ind hx hy hxy hadj
    have hle := hIns_ind.card_le_indepNum
    rw [Finset.card_insert_of_notMem hw.1, hI_max] at hle
    omega
  obtain ⟨z, hz, hadj⟩ := hex
  obtain rfl := hw.2 z hz hadj
  exact ⟨hadj, hz⟩

private lemma claim1 {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {s : ℕ} (hs : 1 ≤ s) (hfree : G.IsInducedSubgraphFree (p3PlusSP1 s))
    {a b : V} {p : G.Walk a b} (hp : p.IsHamiltonian)
    {I : Finset V} (hI_ind : G.IsIndepSet (I : Set V))
    {x : V} (hxI : x ∉ I) (hx_not_bad : ¬ isBad G p I x)
    (hx_red : ∃ uᵢ ∈ I, s(x, uᵢ) ∈ p.edges) :
    I.card - s - 1 ≤ (I.filter fun u ↦ G.Adj x u ∧ s(x, u) ∉ p.edges).card := by
  obtain ⟨uᵢ, huᵢI, huᵢ_red⟩ := hx_red
  have hadj_xi : G.Adj x uᵢ := G.mem_edgeSet.mp (p.edges_subset_edgeSet huᵢ_red)
  have hx_green : ∃ uₜ ∈ I, G.Adj x uₜ ∧ s(x, uₜ) ∉ p.edges := by
    by_contra! hno
    exact hx_not_bad ⟨hxI, hno⟩
  obtain ⟨uₜ, huₜI, hadj_xt, huₜ_not_red⟩ := hx_green
  have hne_it : uᵢ ≠ uₜ := fun h ↦ huₜ_not_red (h ▸ huᵢ_red)
  have hno_it : ¬ G.Adj uᵢ uₜ := fun h ↦ hI_ind huᵢI huₜI hne_it h
  let N := I.filter fun u ↦ ¬ G.Adj x u
  have hN_card : N.card ≤ s - 1 := by
    by_contra! hgt
    have hs_le : s ≤ N.card := by omega
    obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le
      (α := Fin s) (β := N) (by simpa using hs_le)
    let f : Fin s → V := fun i ↦ (g i).1
    have hf_inj : Function.Injective f := fun i j hij ↦ g.injective (Subtype.ext hij)
    have hf_ind : ∀ i j, ¬ G.Adj (f i) (f j) := fun i j hadj ↦ by
      have hi := (Finset.mem_filter.mp (g i).2).1
      have hj := (Finset.mem_filter.mp (g j).2).1
      exact hI_ind hi hj (G.ne_of_adj hadj) hadj
    have hf_disj : ∀ i, f i ≠ uᵢ ∧ f i ≠ x ∧ f i ≠ uₜ := fun i ↦ by
      have hi := Finset.mem_filter.mp (g i).2
      refine ⟨fun h ↦ hi.2 (by dsimp [f] at h; rw [h]; exact hadj_xi),
        fun h ↦ hxI (by dsimp [f] at h; rw [← h]; exact hi.1),
        fun h ↦ hi.2 (by dsimp [f] at h; rw [h]; exact hadj_xt)⟩
    have hf_noedge : ∀ i, ¬ G.Adj uᵢ (f i) ∧ ¬ G.Adj x (f i) ∧ ¬ G.Adj uₜ (f i) := fun i ↦ by
      have hi := Finset.mem_filter.mp (g i).2
      refine ⟨fun h ↦ hI_ind huᵢI hi.1 (G.ne_of_adj h) h, hi.2,
        fun h ↦ hI_ind huₜI hi.1 (G.ne_of_adj h) h⟩
    exact not_isInducedSubgraphFree_p3PlusSP1_of hadj_xi.symm hadj_xt hno_it hne_it f hf_inj
      hf_ind hf_disj hf_noedge hfree
  let M := I.filter fun u ↦ G.Adj x u
  have hMN : M.card + N.card = I.card := Finset.card_filter_add_card_filter_not (fun u ↦ G.Adj x u)
  let Mred := I.filter fun u ↦ G.Adj x u ∧ s(x, u) ∈ p.edges
  let Mgreen := I.filter fun u ↦ G.Adj x u ∧ s(x, u) ∉ p.edges
  have hM_split : Mred.card + Mgreen.card = M.card := by
    have h1 : Mred = M.filter fun u ↦ s(x, u) ∈ p.edges := by
      ext u; simp [Mred, M, and_assoc]
    have h2 : Mgreen = M.filter fun u ↦ ¬ s(x, u) ∈ p.edges := by
      ext u; simp [Mgreen, M, and_assoc]
    rw [h1, h2]
    exact Finset.card_filter_add_card_filter_not (fun u ↦ s(x, u) ∈ p.edges)
  have hMred_le : Mred.card ≤ 2 := by
    have hsub : Mred ⊆ {p.getVert (p.support.idxOf x + 1), p.getVert (p.support.idxOf x - 1)} :=
      fun u hu ↦ red_neighbor_mem_pair hp (Finset.mem_filter.mp hu).2.2
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  change I.card - s - 1 ≤ Mgreen.card
  omega

private lemma claim2 {V : Type*} [Finite V] [DecidableEq V] {G : SimpleGraph V} {s : ℕ}
    (hfree : G.IsInducedSubgraphFree (p3PlusSP1 s))
    {a b : V} {p : G.Walk a b} (hp : p.IsHamiltonian)
    {I : Finset V} (hI_ind : G.IsIndepSet (I : Set V)) (hI_max : I.card = G.indepNum)
    (hk : s + 2 ≤ I.card) {y : V} (hy : isBad G p I y) :
    ∃ u ∈ I, G.Adj y u ∧ ∀ z ∈ I, G.Adj y z → z = u := by
  classical
  have hex : ∃ u ∈ I, G.Adj y u := by
    by_contra! hno
    have hIns : G.IsIndepSet ((insert y I : Finset V) : Set V) := by
      intro x hx z hz hxz hadj
      rw [Finset.mem_coe, Finset.mem_insert] at hx hz
      rcases hx with rfl | hx <;> rcases hz with rfl | hz
      · exact hxz rfl
      · exact hno z hz hadj
      · exact hno x hx hadj.symm
      · exact hI_ind hx hz hxz hadj
    have hle := hIns.card_le_indepNum
    rw [Finset.card_insert_of_notMem hy.1, hI_max] at hle
    omega
  obtain ⟨u, huI, hadj_yu⟩ := hex
  refine ⟨u, huI, hadj_yu, fun z hzI hadj_yz ↦ by_contra fun hzu ↦ ?_⟩
  have hred_u : s(y, u) ∈ p.edges := hy.2 u huI hadj_yu
  have hred_z : s(y, z) ∈ p.edges := hy.2 z hzI hadj_yz
  let J := (I.erase u).erase z
  have hJ_card : s ≤ J.card := by
    have hcard1 : (I.erase u).card = I.card - 1 := Finset.card_erase_of_mem huI
    have hz_in : z ∈ I.erase u := Finset.mem_erase.mpr ⟨hzu, hzI⟩
    have hcard2 : J.card = (I.erase u).card - 1 := Finset.card_erase_of_mem hz_in
    omega
  have hJ_no_y : ∀ w ∈ J, ¬ G.Adj y w := by
    intro w hw hadj_yw
    have hmem_J : w ∈ I ∧ w ≠ u ∧ w ≠ z := by
      simp only [J, Finset.mem_erase] at hw
      exact ⟨hw.2.2, hw.2.1, hw.1⟩
    have hred_w : s(y, w) ∈ p.edges := hy.2 w hmem_J.1 hadj_yw
    let P2 : Finset V := {p.getVert (p.support.idxOf y + 1), p.getVert (p.support.idxOf y - 1)}
    have hsub3 : ({u, z, w} : Finset V) ⊆ P2 := by
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · exact red_neighbor_mem_pair hp hred_u
      · exact red_neighbor_mem_pair hp hred_z
      · exact red_neighbor_mem_pair hp hred_w
    have h3 : ({u, z, w} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair (Ne.symm hmem_J.2.2)]
      simp [Ne.symm hzu, Ne.symm hmem_J.2.1]
    have hP2_le : P2.card ≤ 2 := Finset.card_le_two
    have := Finset.card_le_card hsub3
    omega
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le
    (α := Fin s) (β := J) (by simpa using hJ_card)
  let f : Fin s → V := fun i ↦ (g i).1
  have hf_inj : Function.Injective f := fun i j hij ↦ g.injective (Subtype.ext hij)
  have hf_J : ∀ i, f i ∈ I ∧ f i ≠ u ∧ f i ≠ z := fun i ↦ by
    have hi := (g i).2
    simp only [J, Finset.mem_erase] at hi
    exact ⟨hi.2.2, hi.2.1, hi.1⟩
  have hf_ind : ∀ i j, ¬ G.Adj (f i) (f j) := fun i j hadj ↦
    hI_ind (hf_J i).1 (hf_J j).1 (G.ne_of_adj hadj) hadj
  have hf_disj : ∀ i, f i ≠ u ∧ f i ≠ y ∧ f i ≠ z := fun i ↦
    ⟨(hf_J i).2.1, fun h ↦ hy.1 (h ▸ (hf_J i).1), (hf_J i).2.2⟩
  have hf_noedge : ∀ i, ¬ G.Adj u (f i) ∧ ¬ G.Adj y (f i) ∧ ¬ G.Adj z (f i) := fun i ↦
    ⟨fun h ↦ hI_ind huI (hf_J i).1 (Ne.symm (hf_J i).2.1) h, hJ_no_y (f i) (g i).2,
      fun h ↦ hI_ind hzI (hf_J i).1 (Ne.symm (hf_J i).2.2) h⟩
  have hno_uz : ¬ G.Adj u z := fun h ↦ hI_ind huI hzI (Ne.symm hzu) h
  exact not_isInducedSubgraphFree_p3PlusSP1_of hadj_yu.symm hadj_yz hno_uz (Ne.symm hzu) f hf_inj
    hf_ind hf_disj hf_noedge hfree

private lemma claim3 {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {s : ℕ}
    (hfree : G.IsInducedSubgraphFree (p3PlusSP1 s))
    {a b : V} {p : G.Walk a b} (hp : p.IsHamiltonian)
    {I : Finset V} (hI_ind : G.IsIndepSet (I : Set V)) (hI_max : I.card = G.indepNum)
    (hk : s + 2 ≤ I.card)
    (hI_sum : ∀ S : Finset V, G.IsIndepSet (S : Set V) → S.card = I.card →
      ∑ w ∈ S, p.support.idxOf w ≤ ∑ w ∈ I, p.support.idxOf w)
    {u : V} (hu : u ∈ I) (hsucc : p.support.idxOf u + 1 < Fintype.card V) :
    ¬ isBad G p I (p.getVert (p.support.idxOf u + 1)) := by
  classical
  let x := p.getVert (p.support.idxOf u + 1)
  intro hx_bad
  have hlt_len : p.support.idxOf u < p.length := by rw [hp.length_eq]; omega
  have hadj_ux : G.Adj u x := by
    simpa [x, p.getVert_support_idxOf (hp.mem_support u)] using p.adj_getVert_succ hlt_len
  obtain ⟨u', hu'I, _, hu'_uniq⟩ := claim2 hfree hp hI_ind hI_max hk hx_bad
  obtain rfl := hu'_uniq u hu hadj_ux.symm
  let I' := insert x (I.erase u)
  have hx_not_erase : x ∉ I.erase u := fun h ↦ hx_bad.1 (Finset.mem_of_mem_erase h)
  have hI'_card : I'.card = I.card := by
    rw [Finset.card_insert_of_notMem hx_not_erase, Finset.card_erase_of_mem hu]
    omega
  have hI'_ind : G.IsIndepSet (I' : Set V) := by
    intro v₁ hv₁ v₂ hv₂ hne hadj
    rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_erase] at hv₁ hv₂
    rcases hv₁ with rfl | ⟨h1u, h1I⟩ <;> rcases hv₂ with rfl | ⟨h2u, h2I⟩
    · exact hne rfl
    · exact h2u (hu'_uniq v₂ h2I hadj)
    · exact h1u (hu'_uniq v₁ h1I hadj.symm)
    · exact hI_ind h1I h2I hne hadj
  have hsum_le := hI_sum I' hI'_ind hI'_card
  have hidx_x : p.support.idxOf x = p.support.idxOf u + 1 := idxOf_getVert_eq hp hsucc
  have hsum_I' : ∑ w ∈ I', p.support.idxOf w =
      p.support.idxOf x + ∑ w ∈ I.erase u, p.support.idxOf w :=
    Finset.sum_insert hx_not_erase
  have hsum_I : ∑ w ∈ I, p.support.idxOf w =
      p.support.idxOf u + ∑ w ∈ I.erase u, p.support.idxOf w :=
    (Finset.add_sum_erase I (fun w ↦ p.support.idxOf w) hu).symm
  omega

private lemma claim4 {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {s : ℕ}
    (hs : 1 ≤ s) (hfree : G.IsInducedSubgraphFree (p3PlusSP1 s))
    {v₁ vₙ : V} {p : G.Walk v₁ vₙ} (hp : p.IsHamiltonian)
    (huniq : G.hamPathCount v₁ vₙ = 1)
    {I : Finset V} (hI_ind : G.IsIndepSet (I : Set V)) (hI_max : I.card = G.indepNum)
    (hk : s + 2 ≤ I.card)
    (hI_sum : ∀ S : Finset V, G.IsIndepSet (S : Set V) → S.card = I.card →
      ∑ w ∈ S, p.support.idxOf w ≤ ∑ w ∈ I, p.support.idxOf w)
    {B : Finset V}
    (hB : ∀ u, u ∈ B ↔ u ∈ I ∧ 0 < p.support.idxOf u ∧
      isBad G p I (p.getVert (p.support.idxOf u - 1))) :
    I.card ≤ B.card + s + 3 := by
  classical
  let X := ((I \ B).erase v₁).erase vₙ
  by_contra! hgt
  have hB_sub : B ⊆ I := fun u hu ↦ ((hB u).mp hu).1
  have hX_sub : X ⊆ I := (Finset.erase_subset _ _).trans
    ((Finset.erase_subset _ _).trans Finset.sdiff_subset)
  have hX_card : I.card - B.card - 2 ≤ X.card := by
    have h1 : (I \ B).card = I.card - B.card := Finset.card_sdiff_of_subset hB_sub
    have h2 : (I \ B).card - 1 ≤ ((I \ B).erase v₁).card := Finset.pred_card_le_card_erase
    have h3 : ((I \ B).erase v₁).card - 1 ≤ X.card := Finset.pred_card_le_card_erase
    omega
  have hX_ne : (X : Set V).Nonempty := by
    rw [Finset.coe_nonempty, ← Finset.card_pos]
    omega
  have hv1_not : v₁ ∉ (X : Set V) := by
    rw [Finset.mem_coe]
    exact fun h ↦ Finset.notMem_erase v₁ _ (Finset.mem_of_mem_erase h)
  have hvn_not : vₙ ∉ (X : Set V) := Finset.notMem_erase vₙ _
  have hred : G.IsRedIndependent {e | e ∈ p.edges} (X : Set V) := fun x y hx hy hadj _ ↦
    hI_ind (hX_sub hx) (hX_sub hy) (G.ne_of_adj hadj) hadj
  have hgreen : G.IsWeaklyGreenDominating {e | e ∈ p.edges} (X : Set V) := by
    intro u y huX hadj_uy hred_uy
    have huI : u ∈ I := hX_sub huX
    have hu_not_B : u ∉ B := fun huB ↦
      (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase huX))).2 huB
    have hu_ne1 : u ≠ v₁ := fun h ↦ hv1_not (h ▸ huX)
    have hu_nen : u ≠ vₙ := fun h ↦ hvn_not (h ▸ huX)
    have hpos_pos : 0 < p.support.idxOf u := by
      by_contra! h0
      have hz : p.support.idxOf u = 0 := by omega
      exact hu_ne1 (idxOf_inj hp (hz.trans (idxOf_start hp).symm))
    have hpos_lt : p.support.idxOf u + 1 < Fintype.card V := by
      have hlt := idxOf_lt_card hp u
      have hne_last : p.support.idxOf u ≠ Fintype.card V - 1 := fun h ↦
        hu_nen (idxOf_inj hp (h.trans (idxOf_end hp).symm))
      omega
    have hy_not_I : y ∉ I := fun hyI ↦ hI_ind huI hyI hadj_uy.ne hadj_uy
    have hy_not_bad : ¬ isBad G p I y := by
      rcases (mem_edges_iff_idxOf hp u y).mp hred_uy with hsucc | hpred
      · have hy_eq : y = p.getVert (p.support.idxOf u + 1) := by
          rw [hsucc, p.getVert_support_idxOf (hp.mem_support y)]
        rw [hy_eq]
        exact claim3 hfree hp hI_ind hI_max hk hI_sum huI hpos_lt
      · have hsub : p.support.idxOf u - 1 = p.support.idxOf y := by omega
        have hy_eq : y = p.getVert (p.support.idxOf u - 1) := by
          rw [hsub, p.getVert_support_idxOf (hp.mem_support y)]
        intro hy_bad
        exact hu_not_B ((hB u).mpr ⟨huI, hpos_pos, hy_eq ▸ hy_bad⟩)
    have hy_red : ∃ uᵢ ∈ I, s(y, uᵢ) ∈ p.edges :=
      ⟨u, huI, Sym2.eq_swap (a := u) (b := y) ▸ hred_uy⟩
    have hc1 := claim1 hs hfree hp hI_ind hy_not_I hy_not_bad hy_red
    let Gy := I.filter fun w ↦ G.Adj y w ∧ s(y, w) ∉ p.edges
    have hIX_card : (I \ X).card ≤ B.card + 2 := by
      have hsum := Finset.card_sdiff_add_card_eq_card hX_sub
      omega
    have hex_w : ∃ w ∈ Gy, w ∈ X := by
      by_contra! hdisj
      have hsub_sdiff : Gy ⊆ I \ X := fun w hw ↦
        Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hw).1, hdisj w hw⟩
      have := Finset.card_le_card hsub_sdiff
      change I.card - s - 1 ≤ Gy.card at hc1
      omega
    obtain ⟨w, hwGy, hwX⟩ := hex_w
    have hw_prop := (Finset.mem_filter.mp hwGy).2
    exact ⟨w, hwX, hw_prop.1, hw_prop.2⟩
  have htwo := SimpleGraph.two_le_hamPathCount_of_redGreen hp.isPath hp.mem_support
    hX_ne hv1_not hvn_not hred hgreen
  omega

private noncomputable def badStartSet {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {a b : V} (p : G.Walk a b) (I : Finset V) (u : V) : Finset ℕ := by
  classical
  exact (Finset.range (p.support.idxOf u)).filter
    fun m ↦ ∀ t, m ≤ t → t ≤ p.support.idxOf u - 1 → onlyNeighbor G I (p.getVert t) u

private lemma mem_badStartSet_iff {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {a b : V} {p : G.Walk a b} {I : Finset V} {u : V} {m : ℕ} :
    m ∈ badStartSet p I u ↔ m < p.support.idxOf u ∧
      ∀ t, m ≤ t → t ≤ p.support.idxOf u - 1 → onlyNeighbor G I (p.getVert t) u := by
  classical
  rw [badStartSet, Finset.mem_filter, Finset.mem_range]

private noncomputable def badStart {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {a b : V} (p : G.Walk a b) (I : Finset V) (u : V) : ℕ :=
  if h : (badStartSet p I u).Nonempty then (badStartSet p I u).min' h else 0

private lemma badStart_spec {V : Type*} [Finite V] [DecidableEq V] {G : SimpleGraph V}
    {s : ℕ} (hfree : G.IsInducedSubgraphFree (p3PlusSP1 s))
    {a b : V} {p : G.Walk a b} (hp : p.IsHamiltonian)
    {I : Finset V} (hI_ind : G.IsIndepSet (I : Set V)) (hI_max : I.card = G.indepNum)
    (hk : s + 2 ≤ I.card) {u : V} (huI : u ∈ I) (hpos : 0 < p.support.idxOf u)
    (hbad : isBad G p I (p.getVert (p.support.idxOf u - 1))) :
    badStart p I u ≤ p.support.idxOf u - 1 ∧
      ∀ t, badStart p I u ≤ t → t ≤ p.support.idxOf u - 1 →
        onlyNeighbor G I (p.getVert t) u := by
  classical
  let _ : Fintype V := hp.fintype
  have hlast_only : onlyNeighbor G I (p.getVert (p.support.idxOf u - 1)) u := by
    have hlt_len : p.support.idxOf u - 1 < p.length := by
      have hlt := idxOf_lt_card hp u
      rw [hp.length_eq]
      omega
    have hadj : G.Adj (p.getVert (p.support.idxOf u - 1)) u := by
      have h1 := p.adj_getVert_succ hlt_len
      rwa [Nat.sub_add_cancel hpos, p.getVert_support_idxOf (hp.mem_support u)] at h1
    obtain ⟨u', hu'I, _, hu'_uniq⟩ := claim2 hfree hp hI_ind hI_max hk hbad
    have hu'_eq : u' = u := (hu'_uniq u huI hadj).symm
    subst hu'_eq
    exact ⟨hbad.1, hu'_uniq⟩
  have hmem_last : p.support.idxOf u - 1 ∈ badStartSet p I u := by
    rw [mem_badStartSet_iff]
    refine ⟨by omega, fun t ht1 ht2 ↦ ?_⟩
    obtain rfl : t = p.support.idxOf u - 1 := by omega
    exact hlast_only
  have hne : (badStartSet p I u).Nonempty := ⟨p.support.idxOf u - 1, hmem_last⟩
  have hm_eq : badStart p I u = (badStartSet p I u).min' hne := by
    rw [badStart]
    split_ifs; rfl
  rw [hm_eq]
  have hm_mem := Finset.min'_mem (badStartSet p I u) hne
  have hm_le := Finset.min'_le (badStartSet p I u) _ hmem_last
  exact ⟨hm_le, (mem_badStartSet_iff.mp hm_mem).2⟩

private lemma badStart_pred_witness {V : Type*} [Finite V] [DecidableEq V] {G : SimpleGraph V}
    {s : ℕ} (hfree : G.IsInducedSubgraphFree (p3PlusSP1 s))
    {a b : V} {p : G.Walk a b} (hp : p.IsHamiltonian)
    {I : Finset V} (hI_ind : G.IsIndepSet (I : Set V)) (hI_max : I.card = G.indepNum)
    (hk : s + 2 ≤ I.card) {u : V} (huI : u ∈ I) (hpos : 0 < p.support.idxOf u)
    (hbad : isBad G p I (p.getVert (p.support.idxOf u - 1)))
    (hm_pos : 0 < badStart p I u) :
    let m := badStart p I u
    let q := p.getVert (m - 1)
    let y := p.getVert m
    q ∉ I ∧ G.Adj q y ∧ ∃ t ∈ I, G.Adj q t ∧ t ≠ u := by
  classical
  let _ : Fintype V := hp.fintype
  let m := badStart p I u
  let q := p.getVert (m - 1)
  let y := p.getVert m
  obtain ⟨hm_le, hcov⟩ := badStart_spec hfree hp hI_ind hI_max hk huI hpos hbad
  have hy_only : onlyNeighbor G I y u := hcov m le_rfl hm_le
  have hy_adj_u : G.Adj y u := (onlyNeighbor_adj hI_ind hI_max hy_only).1
  have hm1_lt_len : m - 1 < p.length := by
    have hlt := idxOf_lt_card hp u
    rw [hp.length_eq]
    omega
  have hqy : G.Adj q y := by
    have h1 := p.adj_getVert_succ hm1_lt_len
    rwa [Nat.sub_add_cancel hm_pos] at h1
  have hq_not_I : q ∉ I := by
    intro hqI
    have hq_ne_u : q ≠ u := by
      intro heq
      have hlt_card : m - 1 < Fintype.card V := by rw [hp.length_eq] at hm1_lt_len; omega
      have hidx := idxOf_getVert_eq hp hlt_card
      dsimp only [q] at heq
      rw [heq] at hidx
      omega
    exact hq_ne_u (hy_only.2 q hqI hqy.symm)
  have hne : (badStartSet p I u).Nonempty := ⟨p.support.idxOf u - 1, mem_badStartSet_iff.mpr
    ⟨by omega, fun t ht1 ht2 ↦ by
      obtain rfl : t = p.support.idxOf u - 1 := by omega
      exact hcov (p.support.idxOf u - 1) hm_le le_rfl⟩⟩
  have hm_min : m = (badStartSet p I u).min' hne := by
    dsimp only [m, badStart]
    split_ifs; rfl
  have hm1_not_valid : m - 1 ∉ badStartSet p I u := fun hmem ↦ by
    have := Finset.min'_le (badStartSet p I u) (m - 1) hmem
    omega
  have hnot_only : ¬ onlyNeighbor G I q u := by
    intro hq_only
    apply hm1_not_valid
    rw [mem_badStartSet_iff]
    refine ⟨by omega, fun t ht1 ht2 ↦ ?_⟩
    rcases eq_or_lt_of_le ht1 with rfl | hlt
    · exact hq_only
    · exact hcov t (by omega) ht2
  have hex_t : ∃ t ∈ I, G.Adj q t ∧ t ≠ u := by
    by_contra! hno
    exact hnot_only ⟨hq_not_I, fun z hz hadj ↦ hno z hz hadj⟩
  exact ⟨hq_not_I, hqy, hex_t⟩

private lemma badStart_disjoint_intervals {V : Type*} [Finite V] [DecidableEq V]
    {G : SimpleGraph V} {s : ℕ} (hfree : G.IsInducedSubgraphFree (p3PlusSP1 s))
    {a b : V} {p : G.Walk a b} (hp : p.IsHamiltonian)
    {I : Finset V} (hI_ind : G.IsIndepSet (I : Set V)) (hI_max : I.card = G.indepNum)
    (hk : s + 2 ≤ I.card) {B : Finset V}
    (hB : ∀ u, u ∈ B ↔ u ∈ I ∧ 0 < p.support.idxOf u ∧
      isBad G p I (p.getVert (p.support.idxOf u - 1)))
    {u₁ u₂ : V} (hu₁ : u₁ ∈ B) (hu₂ : u₂ ∈ B) (hne : u₁ ≠ u₂)
    (hlt : badStart p I u₁ ≤ badStart p I u₂) :
    badStart p I u₁ + 1 < badStart p I u₂ := by
  have h1 := (hB u₁).mp hu₁
  have h2 := (hB u₂).mp hu₂
  obtain ⟨hm₁_le, hcov₁⟩ := badStart_spec hfree hp hI_ind hI_max hk h1.1 h1.2.1 h1.2.2
  obtain ⟨hm₂_le, hcov₂⟩ := badStart_spec hfree hp hI_ind hI_max hk h2.1 h2.2.1 h2.2.2
  have hy₂_only : onlyNeighbor G I (p.getVert (badStart p I u₂)) u₂ := hcov₂ _ le_rfl hm₂_le
  have hnot_in₁ : p.support.idxOf u₁ - 1 < badStart p I u₂ := by
    by_contra! hle
    have hy₂_only₁ : onlyNeighbor G I (p.getVert (badStart p I u₂)) u₁ := hcov₁ _ hlt hle
    have hadj₁ := (onlyNeighbor_adj hI_ind hI_max hy₂_only₁).1
    exact hne (hy₂_only.2 u₁ h1.1 hadj₁)
  have hne_pos : badStart p I u₂ ≠ p.support.idxOf u₁ := fun heq ↦ by
    have hmem : p.getVert (badStart p I u₂) ∈ I := by
      rw [heq, p.getVert_support_idxOf (hp.mem_support u₁)]
      exact h1.1
    exact hy₂_only.1 hmem
  omega

private lemma claim5 {V : Type*} [Finite V] [DecidableEq V] {G : SimpleGraph V} {s : ℕ}
    (hfree : G.IsInducedSubgraphFree (p3PlusSP1 s))
    {a b : V} {p : G.Walk a b} (hp : p.IsHamiltonian)
    {I : Finset V} (hI_ind : G.IsIndepSet (I : Set V)) (hI_max : I.card = G.indepNum)
    (hk : s + 2 ≤ I.card) {B : Finset V}
    (hB : ∀ u, u ∈ B ↔ u ∈ I ∧ 0 < p.support.idxOf u ∧
      isBad G p I (p.getVert (p.support.idxOf u - 1)))
    {u₁ u₂ : V} (hu₁ : u₁ ∈ B) (hu₂ : u₂ ∈ B) (hne : u₁ ≠ u₂) :
    ¬ G.Adj (p.getVert (badStart p I u₁)) (p.getVert (badStart p I u₂)) := by
  classical
  have h1 := (hB u₁).mp hu₁
  have h2 := (hB u₂).mp hu₂
  obtain ⟨hm₁_le, hcov₁⟩ := badStart_spec hfree hp hI_ind hI_max hk h1.1 h1.2.1 h1.2.2
  obtain ⟨hm₂_le, hcov₂⟩ := badStart_spec hfree hp hI_ind hI_max hk h2.1 h2.2.1 h2.2.2
  let y₁ := p.getVert (badStart p I u₁)
  let y₂ := p.getVert (badStart p I u₂)
  have hy₁_only : onlyNeighbor G I y₁ u₁ := hcov₁ _ le_rfl hm₁_le
  have hy₂_only : onlyNeighbor G I y₂ u₂ := hcov₂ _ le_rfl hm₂_le
  intro hadj_12
  have hadj_u1_y1 : G.Adj u₁ y₁ := (onlyNeighbor_adj hI_ind hI_max hy₁_only).1.symm
  have hno_u1_y2 : ¬ G.Adj u₁ y₂ := fun h ↦ hne (hy₂_only.2 u₁ h1.1 h.symm)
  have hne_u1_y2 : u₁ ≠ y₂ := fun h ↦ hy₂_only.1 (h ▸ h1.1)
  let J := (I.erase u₁).erase u₂
  have hJ_card : s ≤ J.card := by
    have hcard1 : (I.erase u₁).card = I.card - 1 := Finset.card_erase_of_mem h1.1
    have hcard2 : J.card = (I.erase u₁).card - 1 :=
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hne, h2.1⟩)
    omega
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le
    (α := Fin s) (β := J) (by simpa using hJ_card)
  let f : Fin s → V := fun i ↦ (g i).1
  have hf_inj : Function.Injective f := fun i j hij ↦ g.injective (Subtype.ext hij)
  have hf_J : ∀ i, f i ∈ I ∧ f i ≠ u₁ ∧ f i ≠ u₂ := fun i ↦ by
    have hi := (g i).2
    simp only [J, Finset.mem_erase] at hi
    exact ⟨hi.2.2, hi.2.1, hi.1⟩
  have hf_ind : ∀ i j, ¬ G.Adj (f i) (f j) := fun i j hadj ↦
    hI_ind (hf_J i).1 (hf_J j).1 (G.ne_of_adj hadj) hadj
  have hf_disj : ∀ i, f i ≠ u₁ ∧ f i ≠ y₁ ∧ f i ≠ y₂ := fun i ↦
    ⟨(hf_J i).2.1, fun h ↦ hy₁_only.1 (h ▸ (hf_J i).1), fun h ↦ hy₂_only.1 (h ▸ (hf_J i).1)⟩
  have hf_noedge : ∀ i, ¬ G.Adj u₁ (f i) ∧ ¬ G.Adj y₁ (f i) ∧ ¬ G.Adj y₂ (f i) := fun i ↦
    ⟨fun h ↦ hI_ind h1.1 (hf_J i).1 (Ne.symm (hf_J i).2.1) h,
      fun h ↦ (hf_J i).2.1 (hy₁_only.2 (f i) (hf_J i).1 h),
      fun h ↦ (hf_J i).2.2 (hy₂_only.2 (f i) (hf_J i).1 h)⟩
  exact not_isInducedSubgraphFree_p3PlusSP1_of hadj_u1_y1 hadj_12 hno_u1_y2 hne_u1_y2
    f hf_inj hf_ind hf_disj hf_noedge hfree

private lemma claim6 {V : Type*} [Finite V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {s : ℕ}
    (hs : 1 ≤ s) (hfree : G.IsInducedSubgraphFree (p3PlusSP1 s))
    {a b : V} {p : G.Walk a b} (hp : p.IsHamiltonian)
    {I : Finset V} (hI_ind : G.IsIndepSet (I : Set V)) (hI_max : I.card = G.indepNum)
    (hk : s + 2 ≤ I.card) {B B' : Finset V}
    (hB : ∀ u, u ∈ B ↔ u ∈ I ∧ 0 < p.support.idxOf u ∧
      isBad G p I (p.getVert (p.support.idxOf u - 1)))
    (hB' : ∀ u, u ∈ B' ↔ u ∈ B ∧ 0 < badStart p I u)
    {u : V} (hu : u ∈ B') :
    ((B'.erase u).filter fun u' ↦
      ¬ G.Adj (p.getVert (badStart p I u - 1)) (p.getVert (badStart p I u'))).card ≤ s := by
  have huB := ((hB' u).mp hu).1
  have hm_pos := ((hB' u).mp hu).2
  have h1 := (hB u).mp huB
  obtain ⟨hm_le, hcov⟩ := badStart_spec hfree hp hI_ind hI_max hk h1.1 h1.2.1 h1.2.2
  obtain ⟨hq_not_I, hqy, t, htI, hqt, htu⟩ :=
    badStart_pred_witness hfree hp hI_ind hI_max hk h1.1 h1.2.1 h1.2.2 hm_pos
  let q := p.getVert (badStart p I u - 1)
  let y := p.getVert (badStart p I u)
  have hy_only : onlyNeighbor G I y u := hcov _ le_rfl hm_le
  have hno_ty : ¬ G.Adj t y := fun h ↦ htu (hy_only.2 t htI h.symm)
  have hne_ty : t ≠ y := fun h ↦ hy_only.1 (h ▸ htI)
  let F := ((B'.erase u).erase t).filter fun u' ↦ ¬ G.Adj q (p.getVert (badStart p I u'))
  have hF_card : F.card ≤ s - 1 := by
    by_contra! hgt
    have hs_le : s ≤ F.card := by omega
    obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le
      (α := Fin s) (β := F) (by simpa using hs_le)
    let f : Fin s → V := fun i ↦ p.getVert (badStart p I (g i).1)
    have hy_inj : ∀ u₁ ∈ B, ∀ u₂ ∈ B, p.getVert (badStart p I u₁) = p.getVert (badStart p I u₂) →
        u₁ = u₂ := fun u₁ hu₁ u₂ hu₂ heq ↦ by
      have hf₁ := (hB u₁).mp hu₁
      have hf₂ := (hB u₂).mp hu₂
      obtain ⟨hm₁, hc₁⟩ := badStart_spec hfree hp hI_ind hI_max hk hf₁.1 hf₁.2.1 hf₁.2.2
      obtain ⟨hm₂, hc₂⟩ := badStart_spec hfree hp hI_ind hI_max hk hf₂.1 hf₂.2.1 hf₂.2.2
      have ho₁ := hc₁ _ le_rfl hm₁
      have ho₂ := hc₂ _ le_rfl hm₂
      have hadj₁ := (onlyNeighbor_adj hI_ind hI_max ho₁).1
      rw [heq] at hadj₁
      exact ho₂.2 u₁ hf₁.1 hadj₁
    have hF_sub_B : ∀ u' ∈ F, u' ∈ B := fun u' hu' ↦
      ((hB' u').mp (Finset.mem_of_mem_erase
        (Finset.mem_of_mem_erase (Finset.mem_filter.mp hu').1))).1
    have hf_inj : Function.Injective f := fun i j hij ↦ by
      apply g.injective
      exact Subtype.ext (hy_inj _ (hF_sub_B _ (g i).2) _ (hF_sub_B _ (g j).2) hij)
    have hf_ind : ∀ i j, ¬ G.Adj (f i) (f j) := fun i j hadj ↦ by
      have hne : (g i).1 ≠ (g j).1 := fun heq ↦ G.ne_of_adj hadj (by simp [f, heq])
      exact claim5 hfree hp hI_ind hI_max hk hB (hF_sub_B _ (g i).2) (hF_sub_B _ (g j).2) hne hadj
    have hf_only : ∀ i, onlyNeighbor G I (f i) (g i).1 := fun i ↦ by
      have hmem := (hB (g i).1).mp (hF_sub_B _ (g i).2)
      obtain ⟨hm', hc'⟩ := badStart_spec hfree hp hI_ind hI_max hk hmem.1 hmem.2.1 hmem.2.2
      exact hc' _ le_rfl hm'
    have hf_disj : ∀ i, f i ≠ t ∧ f i ≠ q ∧ f i ≠ y := fun i ↦ by
      have hi := Finset.mem_filter.mp (g i).2
      have hne_t : (g i).1 ≠ t := (Finset.mem_erase.mp hi.1).1
      have hne_u : (g i).1 ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hi.1).2).1
      refine ⟨fun h ↦ (hf_only i).1 (h ▸ htI), ?_, ?_⟩
      · intro hfq
        have hadj_qt : G.Adj (f i) t := hfq ▸ hqt
        exact hne_t ((hf_only i).2 t htI hadj_qt).symm
      · intro hfy
        exact hne_u (hy_inj _ (hF_sub_B _ (g i).2) _ huB hfy)
    have hf_noedge : ∀ i, ¬ G.Adj t (f i) ∧ ¬ G.Adj q (f i) ∧ ¬ G.Adj y (f i) := fun i ↦ by
      have hi := Finset.mem_filter.mp (g i).2
      have hne_t : (g i).1 ≠ t := (Finset.mem_erase.mp hi.1).1
      have hne_u : (g i).1 ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hi.1).2).1
      refine ⟨fun h ↦ hne_t ((hf_only i).2 t htI h.symm).symm, hi.2, ?_⟩
      exact claim5 hfree hp hI_ind hI_max hk hB huB (hF_sub_B _ (g i).2) (Ne.symm hne_u)
    exact not_isInducedSubgraphFree_p3PlusSP1_of hqt.symm hqy hno_ty hne_ty f hf_inj hf_ind
      hf_disj hf_noedge hfree
  have hsub : (B'.erase u).filter (fun u' ↦ ¬ G.Adj q (p.getVert (badStart p I u'))) ⊆
      insert t F := by
    intro u' hu'
    rw [Finset.mem_insert]
    rw [Finset.mem_filter] at hu'
    by_cases hut : u' = t
    · exact Or.inl hut
    · right
      exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hut, hu'.1⟩, hu'.2⟩
  have hle := (Finset.card_le_card hsub).trans (Finset.card_insert_le t F)
  change ((B'.erase u).filter fun u' ↦ ¬ G.Adj q (p.getVert (badStart p I u'))).card ≤ s
  omega

private lemma triangle_ordered_of_three {V : Type*} (m : V → ℕ) (hm_inj : Function.Injective m)
    (A : SimpleGraph V) {α β γ : V}
    (hab : A.Adj α β) (hac : A.Adj α γ) (hbc : A.Adj β γ) :
    ∃ i j k : V, m i < m j ∧ m j < m k ∧ A.Adj i j ∧ A.Adj i k ∧ A.Adj j k := by
  have hne1 : m α ≠ m β := fun h ↦ hab.ne (hm_inj h)
  have hne2 : m α ≠ m γ := fun h ↦ hac.ne (hm_inj h)
  have hne3 : m β ≠ m γ := fun h ↦ hbc.ne (hm_inj h)
  rcases lt_or_gt_of_ne hne1 with h12 | h21 <;>
    rcases lt_or_gt_of_ne hne2 with h13 | h31 <;>
    rcases lt_or_gt_of_ne hne3 with h23 | h32
  · exact ⟨α, β, γ, h12, h23, hab, hac, hbc⟩
  · exact ⟨α, γ, β, h13, h32, hac, hab, hbc.symm⟩
  · omega
  · exact ⟨γ, α, β, h31, h12, hac.symm, hbc.symm, hab⟩
  · exact ⟨β, α, γ, h21, h13, hab.symm, hbc, hac⟩
  · omega
  · exact ⟨β, γ, α, h23, h31, hbc, hab.symm, hac.symm⟩
  · exact ⟨γ, β, α, h32, h21, hbc.symm, hac.symm, hab.symm⟩

private def compatGraph {V : Type*} (G : SimpleGraph V) (B' : Finset V) (q y : V → V) :
    SimpleGraph ↥B' where
  Adj a b := a ≠ b ∧ G.Adj (q a.1) (y b.1) ∧ G.Adj (q b.1) (y a.1)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private lemma exists_three_clique_compatGraph {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (B' : Finset V) (q y : V → V) (s : ℕ)
    (hB' : 4 * s + 3 ≤ B'.card)
    (hdeg : ∀ u ∈ B', ((B'.erase u).filter fun u' ↦ ¬ G.Adj (q u) (y u')).card ≤ s) :
    ¬ (compatGraph G B' q y).CliqueFree 3 := by
  classical
  let A := compatGraph G B' q y
  let N := Fintype.card ↥B'
  have hN_eq : N = B'.card := Fintype.card_coe B'
  have hN_ge : 4 * s + 3 ≤ N := hN_eq ▸ hB'
  let Off : Finset (↥B' × ↥B') := (Finset.univ : Finset (↥B' × ↥B')).filter fun e ↦ e.1 ≠ e.2
  have hOff_card : Off.card = N * (N - 1) := by
    have heq : Off = (Finset.univ : Finset ↥B').offDiag := by
      ext e; simp [Off, Finset.mem_offDiag]
    rw [heq, Finset.offDiag_card, Finset.card_univ]
    exact (Nat.mul_sub_one N N).symm
  let AdjP := Off.filter fun e ↦ A.Adj e.1 e.2
  let NonAdjP := Off.filter fun e ↦ ¬ A.Adj e.1 e.2
  have hOff_split : AdjP.card + NonAdjP.card = Off.card :=
    Finset.card_filter_add_card_filter_not (fun e : ↥B' × ↥B' ↦ A.Adj e.1 e.2)
  have hAdjP_card : AdjP.card = 2 * A.edgeFinset.card := by
    rw [← A.sum_degrees_eq_twice_card_edges]
    have hbij : AdjP.card = ∑ a : ↥B', (A.neighborFinset a).card := by
      have hfib : AdjP.card =
          ∑ a : ↥B', (AdjP.filter fun e ↦ e.1 = a).card := by
        rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ)
          fun _ _ ↦ Finset.mem_univ _]
      rw [hfib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      refine Finset.card_bij (fun e _ ↦ e.2) ?_ ?_ ?_
      · intro e he
        rw [Finset.mem_filter] at he
        rw [SimpleGraph.mem_neighborFinset, ← he.2]
        exact (Finset.mem_filter.mp he.1).2
      · intro e₁ he₁ e₂ he₂ heq
        rw [Finset.mem_filter] at he₁ he₂
        exact Prod.ext (he₁.2.trans he₂.2.symm) heq
      · intro b hb
        rw [SimpleGraph.mem_neighborFinset] at hb
        refine ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, A.ne_of_adj hb⟩, hb⟩, rfl⟩, rfl⟩
    rw [hbij]
    refine Finset.sum_congr rfl fun a _ ↦ A.card_neighborFinset_eq_degree a
  let BadFwd := Off.filter fun e ↦ ¬ G.Adj (q e.1.1) (y e.2.1)
  let BadBwd := Off.filter fun e ↦ ¬ G.Adj (q e.2.1) (y e.1.1)
  have hNonAdj_sub : NonAdjP ⊆ BadFwd ∪ BadBwd := by
    intro e he
    have he' := Finset.mem_filter.mp he
    have hne := (Finset.mem_filter.mp he'.1).2
    by_cases h1 : G.Adj (q e.1.1) (y e.2.1)
    · by_cases h2 : G.Adj (q e.2.1) (y e.1.1)
      · exact (he'.2 ⟨hne, h1, h2⟩).elim
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he'.1, h2⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he'.1, h1⟩)
  have hBadBwd_eq : BadBwd.card = BadFwd.card := by
    refine Finset.card_bij (fun e _ ↦ (e.2, e.1)) ?_ ?_ ?_
    · intro e he
      have he' := Finset.mem_filter.mp he
      have hne := (Finset.mem_filter.mp he'.1).2
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne.symm⟩, he'.2⟩
    · intro e₁ _ e₂ _ heq
      exact Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)
    · intro e he
      have he' := Finset.mem_filter.mp he
      have hne := (Finset.mem_filter.mp he'.1).2
      exact ⟨(e.2, e.1), Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne.symm⟩, he'.2⟩, rfl⟩
  have hBadFwd_le : BadFwd.card ≤ N * s := by
    have hfib : BadFwd.card =
        ∑ a : ↥B', (BadFwd.filter fun e ↦ e.1 = a).card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ)
        fun _ _ ↦ Finset.mem_univ _]
    have hterm : ∀ a : ↥B', (BadFwd.filter fun e ↦ e.1 = a).card ≤ s := by
      intro a
      let T := (B'.erase a.1).filter fun u' ↦ ¬ G.Adj (q a.1) (y u')
      have hle_T : (BadFwd.filter fun e ↦ e.1 = a).card ≤ T.card := by
        refine Finset.card_le_card_of_injOn (fun e ↦ e.2.1) ?_ ?_
        · intro e he
          have he' := Finset.mem_filter.mp he
          have heB := Finset.mem_filter.mp he'.1
          have hne : e.2.1 ≠ a.1 := fun h ↦
            (Finset.mem_filter.mp heB.1).2 (he'.2 ▸ Subtype.ext h.symm)
          refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne, e.2.2⟩, ?_⟩
          simpa [he'.2] using heB.2
        · intro e₁ he₁ e₂ he₂ heq
          have he₁' := Finset.mem_filter.mp he₁
          have he₂' := Finset.mem_filter.mp he₂
          exact Prod.ext (he₁'.2.trans he₂'.2.symm) (Subtype.ext heq)
      exact hle_T.trans (hdeg a.1 a.2)
    calc BadFwd.card
        = ∑ a : ↥B', (BadFwd.filter fun e ↦ e.1 = a).card := hfib
      _ ≤ ∑ _a : ↥B', s := Finset.sum_le_sum fun a _ ↦ hterm a
      _ = N * s := by simp [N]
  have hNonAdj_le : NonAdjP.card ≤ 2 * (N * s) :=
    (Finset.card_le_card hNonAdj_sub).trans ((Finset.card_union_le BadFwd BadBwd).trans
      (by omega))
  have hlin : N * (N - 1) ≤ 2 * A.edgeFinset.card + 2 * (N * s) := by omega
  have hN1 : 1 ≤ N := by omega
  have hmul_sub : N * (N - 1) + N = N * N := by
    calc N * (N - 1) + N = N * ((N - 1) + 1) := by ring
      _ = N * N := by rw [Nat.sub_add_cancel hN1]
  have hmul_ge : N * (4 * s + 3) ≤ N * N := Nat.mul_le_mul_left N hN_ge
  have hmul_expand : N * (4 * s + 3) = 4 * (N * s) + 3 * N := by ring
  have hsq : N ^ 2 = N * N := sq N
  have hEdge_gt : N ^ 2 < 4 * A.edgeFinset.card := by linarith
  intro hcf
  have hle := four_mul_card_edgeFinset_le_sq_of_cliqueFree_three hcf
  change 4 * A.edgeFinset.card ≤ N ^ 2 at hle
  omega

private lemma claim7 {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {s : ℕ}
    (hs : 1 ≤ s) (hfree : G.IsInducedSubgraphFree (p3PlusSP1 s))
    {v₁ vₙ : V} {p : G.Walk v₁ vₙ} (hp : p.IsHamiltonian)
    (huniq : G.hamPathCount v₁ vₙ = 1)
    {I : Finset V} (hI_ind : G.IsIndepSet (I : Set V)) (hI_max : I.card = G.indepNum)
    (hk : s + 2 ≤ I.card) {B : Finset V}
    (hB : ∀ u, u ∈ B ↔ u ∈ I ∧ 0 < p.support.idxOf u ∧
      isBad G p I (p.getVert (p.support.idxOf u - 1))) :
    B.card ≤ 4 * s + 3 := by
  classical
  by_contra! hgt
  let B' := B.filter fun u ↦ 0 < badStart p I u
  have hB' : ∀ u, u ∈ B' ↔ u ∈ B ∧ 0 < badStart p I u := fun _ ↦ Finset.mem_filter
  have hB'_card : 4 * s + 3 ≤ B'.card := by
    let B0 := B.filter fun u ↦ ¬ 0 < badStart p I u
    have hB0_le : B0.card ≤ 1 := by
      refine Finset.card_le_one.mpr fun u₁ hu₁ u₂ hu₂ ↦ ?_
      have hu₁' := Finset.mem_filter.mp hu₁
      have hu₂' := Finset.mem_filter.mp hu₂
      have hf₁ := (hB u₁).mp hu₁'.1
      have hf₂ := (hB u₂).mp hu₂'.1
      obtain ⟨_, hc₁⟩ := badStart_spec hfree hp hI_ind hI_max hk hf₁.1 hf₁.2.1 hf₁.2.2
      obtain ⟨_, hc₂⟩ := badStart_spec hfree hp hI_ind hI_max hk hf₂.1 hf₂.2.1 hf₂.2.2
      have hz₁ : badStart p I u₁ = 0 := by omega
      have hz₂ : badStart p I u₂ = 0 := by omega
      have ho₁ := hc₁ 0 (by omega) (by omega)
      have ho₂ := hc₂ 0 (by omega) (by omega)
      have hadj₁ := (onlyNeighbor_adj hI_ind hI_max ho₁).1
      exact ho₂.2 u₁ hf₁.1 hadj₁
    have hsplit : B'.card + B0.card = B.card :=
      Finset.card_filter_add_card_filter_not (fun u ↦ 0 < badStart p I u)
    omega
  let q : V → V := fun u ↦ p.getVert (badStart p I u - 1)
  let y : V → V := fun u ↦ p.getVert (badStart p I u)
  have hnot_cf := exists_three_clique_compatGraph G B' q y s hB'_card
    fun u hu ↦ claim6 hs hfree hp hI_ind hI_max hk hB hB' hu
  rw [SimpleGraph.CliqueFree] at hnot_cf
  push Not at hnot_cf
  obtain ⟨T, hT⟩ := hnot_cf
  obtain ⟨α, β, γ, hαβ, hαγ, hβγ, rfl⟩ := Finset.card_eq_three.mp hT.card_eq
  have hcl := hT.isClique
  have hadj_αβ : (compatGraph G B' q y).Adj α β := hcl (by simp) (by simp) hαβ
  have hadj_αγ : (compatGraph G B' q y).Adj α γ := hcl (by simp) (by simp) hαγ
  have hadj_βγ : (compatGraph G B' q y).Adj β γ := hcl (by simp) (by simp) hβγ
  have hm_inj : Function.Injective (fun u : ↥B' ↦ badStart p I u.1) := by
    intro u₁ u₂ heq
    by_contra hne
    have hne1 : u₁.1 ≠ u₂.1 := fun h ↦ hne (Subtype.ext h)
    have h1B := ((hB' u₁.1).mp u₁.2).1
    have h2B := ((hB' u₂.1).mp u₂.2).1
    have hlt := badStart_disjoint_intervals hfree hp hI_ind hI_max hk hB h1B h2B hne1 heq.le
    dsimp only at heq
    omega
  obtain ⟨i, j, k, hij, hjk, hadj_ij, hadj_ik, hadj_jk⟩ :=
    triangle_ordered_of_three (fun u : ↥B' ↦ badStart p I u.1) hm_inj
      (compatGraph G B' q y) hadj_αβ hadj_αγ hadj_βγ
  have hiB := ((hB' i.1).mp i.2).1
  have hjB := ((hB' j.1).mp j.2).1
  have hkB := ((hB' k.1).mp k.2).1
  have hne_ij : i.1 ≠ j.1 := fun h ↦ hadj_ij.ne (Subtype.ext h)
  have hne_jk : j.1 ≠ k.1 := fun h ↦ hadj_jk.ne (Subtype.ext h)
  have hij_gap : badStart p I i.1 + 1 < badStart p I j.1 :=
    badStart_disjoint_intervals hfree hp hI_ind hI_max hk hB hiB hjB hne_ij hij.le
  have hjk_gap : badStart p I j.1 + 1 < badStart p I k.1 :=
    badStart_disjoint_intervals hfree hp hI_ind hI_max hk hB hjB hkB hne_jk hjk.le
  have hi_pos : 0 < badStart p I i.1 := ((hB' i.1).mp i.2).2
  have hk_le : badStart p I k.1 ≤ p.length := by
    have hf := (hB k.1).mp hkB
    obtain ⟨hm_le, _⟩ := badStart_spec hfree hp hI_ind hI_max hk hf.1 hf.2.1 hf.2.2
    have hlt := idxOf_lt_card hp k.1
    rw [hp.length_eq]
    omega
  exact rerouteWalk_contradicts_hamPathCount_one hp huniq hi_pos hij_gap hjk_gap hk_le
    hadj_ij.2.1 hadj_ik.symm.2.1 hadj_jk.2.1

/-- If `G` is a $P_3 + s P_1$-free finite graph having a unique Hamiltonian path between two
prescribed vertices `v₁` and `vₙ`, then `G.indepNum ≤ 5 * s + 6`. -/
theorem th_mainTheorem {V : Type*} [Fintype V] {G : SimpleGraph V} {s : ℕ}
    (hfree : G.IsInducedSubgraphFree (p3PlusSP1 s))
    {v₁ vₙ : V} (huniq : G.hamPathCount v₁ vₙ = 1) :
    G.indepNum ≤ 5 * s + 6 := by
  classical
  have hp_ex : ∃ p : G.Walk v₁ vₙ, p.IsHamiltonian := by
    have hne : (G.hamPathEdgeSets v₁ vₙ).Nonempty :=
      Finset.card_pos.mp (by rw [← hamPathCount_def, huniq]; decide)
    obtain ⟨S, hS⟩ := hne
    obtain ⟨p, hp, _⟩ := mem_hamPathEdgeSets_iff_isHamiltonian.mp hS
    exact ⟨p, hp⟩
  obtain ⟨p, hp⟩ := hp_ex
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · have hle := indepNum_le_one_of_connected_p3Free hp.connected hfree
    omega
  · by_cases hk_le : G.indepNum ≤ s + 1
    · omega
    · have hk : s + 2 ≤ G.indepNum := by omega
      let IndepK : Finset (Finset V) :=
        Finset.univ.filter fun S : Finset V ↦ G.IsIndepSet (S : Set V) ∧ S.card = G.indepNum
      have hne_IndepK : IndepK.Nonempty := by
        obtain ⟨I₀, hI₀_ind, hI₀_card⟩ := G.exists_isNIndepSet_indepNum
        exact ⟨I₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hI₀_ind, hI₀_card⟩⟩
      obtain ⟨I, hI_mem, hI_max_sum⟩ :=
        IndepK.exists_max_image (fun S ↦ ∑ w ∈ S, p.support.idxOf w) hne_IndepK
      have hI_ind : G.IsIndepSet (I : Set V) := (Finset.mem_filter.mp hI_mem).2.1
      have hI_card : I.card = G.indepNum := (Finset.mem_filter.mp hI_mem).2.2
      have hI_sum : ∀ S : Finset V, G.IsIndepSet (S : Set V) → S.card = I.card →
          ∑ w ∈ S, p.support.idxOf w ≤ ∑ w ∈ I, p.support.idxOf w := by
        intro S hS_ind hS_card
        exact hI_max_sum S
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS_ind, hS_card.trans hI_card⟩)
      let B := I.filter fun u ↦
        0 < p.support.idxOf u ∧ isBad G p I (p.getVert (p.support.idxOf u - 1))
      have hB : ∀ u, u ∈ B ↔
          u ∈ I ∧ 0 < p.support.idxOf u ∧ isBad G p I (p.getVert (p.support.idxOf u - 1)) :=
        fun _ ↦ Finset.mem_filter
      have hc4 := claim4 hs hfree hp huniq hI_ind hI_card (hI_card.symm ▸ hk) hI_sum hB
      have hc7 := claim7 hs hfree hp huniq hI_ind hI_card (hI_card.symm ▸ hk) hB
      omega

end MainTheorem

/-! ### 4. Two-Switch, Exponential Counting, and Ramsey Growth Corollaries -/

section Corollaries

/-- Any $P_3 + s P_1$-free graph on `SimpleGraph.cliqueRamsey (5 * s + 7) (5 * s + 10)` vertices
having a Hamiltonian `a`-`b` path `p` admits a second Hamiltonian `a`-`b` path `p' ≠ p`. -/
theorem cor_P3PlussP12Switch {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {s : ℕ} (hfree : G.IsInducedSubgraphFree (p3PlusSP1 s))
    (hcard : Fintype.card V = SimpleGraph.cliqueRamsey (5 * s + 7) (5 * s + 10))
    {a b : V} (p : G.Walk a b) (hp : p.IsHamiltonian) :
    ∃ p' : G.Walk a b, p'.IsHamiltonian ∧ p' ≠ p := by
  classical
  by_contra hno
  have huniq : G.hamPathCount a b = 1 := by
    rw [hamPathCount_def, Finset.card_eq_one]
    refine ⟨p.edges.toFinset, Finset.eq_singleton_iff_unique_mem.mpr
      ⟨mem_hamPathEdgeSets_iff_isHamiltonian.mpr ⟨p, hp, fun _ ↦ List.mem_toFinset⟩,
        fun S hS ↦ ?_⟩⟩
    obtain ⟨q, hq, hSq⟩ := mem_hamPathEdgeSets_iff_isHamiltonian.mp hS
    have hqp : q = p := by_contra fun hne ↦ hno ⟨q, hq, hne⟩
    subst hqp
    ext e
    simpa [List.mem_toFinset] using hSq e
  have hind : G.indepNum ≤ 5 * s + 6 := th_mainTheorem hfree huniq
  have hbot : G.IsInducedSubgraphFree (⊥ : SimpleGraph (Fin (5 * s + 7))) :=
    (indepNum_le_iff_isInducedSubgraphFree_bot G (5 * s + 6)).mp hind
  obtain ⟨p', hp', hne, _⟩ := th_sP1 (by omega : 1 ≤ 5 * s + 7) hcard hbot p hp
  exact hno ⟨p', hp', hne⟩

/-- Every traceable $P_3 + s P_1$-free graph has at least
`2 ^ (Fintype.card V / SimpleGraph.cliqueRamsey (5 * s + 7) (5 * s + 10))` Hamiltonian
`a`-`b` paths. -/
theorem cor_countingsP3PlussP1 {V : Type*} [Fintype V] {G : SimpleGraph V} {s : ℕ}
    (hfree : G.IsInducedSubgraphFree (p3PlusSP1 s)) {a b : V}
    (hp : 1 ≤ G.hamPathCount a b) :
    2 ^ (Fintype.card V / SimpleGraph.cliqueRamsey (5 * s + 7) (5 * s + 10)) ≤
      G.hamPathCount a b := by
  classical
  let n' := SimpleGraph.cliqueRamsey (5 * s + 7) (5 * s + 10)
  have hn' : 2 ≤ n' := by
    calc 2 = SimpleGraph.cliqueRamsey 2 2 :=
          (SimpleGraph.cliqueRamsey_two_left (by decide : 1 ≤ 2)).symm
      _ ≤ SimpleGraph.cliqueRamsey (5 * s + 7) (5 * s + 10) :=
          SimpleGraph.cliqueRamsey_mono (by omega) (by omega)
  rw [hamPathCount_def, Finset.one_le_card] at hp
  obtain ⟨S, hS⟩ := hp
  obtain ⟨p, hp_ham, -⟩ := mem_hamPathEdgeSets_iff_isHamiltonian.mp hS
  let m := Fintype.card V / n'
  have hpair : ∀ k : Fin m, ∃ q' :
      (G.induce (blockSet p n' k : Set V)).Walk
        (blockStart p n' hn' k) (blockEnd p n' hn' k),
      q'.IsHamiltonian ∧ q' ≠ blockWalk p hp_ham hn' k := fun k ↦
    cor_P3PlussP12Switch (hfree.induce _) (card_coe_blockSet hp_ham hn' k)
      (blockWalk p hp_ham hn' k) (blockWalk_isHamiltonian p hp_ham hn' k)
  let q0 : ∀ k : Fin m,
      { w : (G.induce (blockSet p n' k : Set V)).Walk
          (blockStart p n' hn' k) (blockEnd p n' hn' k) // w.IsHamiltonian } :=
    fun k ↦ ⟨blockWalk p hp_ham hn' k, blockWalk_isHamiltonian p hp_ham hn' k⟩
  let q1 : ∀ k : Fin m,
      { w : (G.induce (blockSet p n' k : Set V)).Walk
          (blockStart p n' hn' k) (blockEnd p n' hn' k) // w.IsHamiltonian } :=
    fun k ↦ ⟨(hpair k).choose, (hpair k).choose_spec.1⟩
  have hq_ne : ∀ k : Fin m, q1 k ≠ q0 k := fun k h ↦
    (hpair k).choose_spec.2 (congrArg Subtype.val h)
  let pick : (Fin m → Bool) → ∀ k : Fin m,
      { w : (G.induce (blockSet p n' k : Set V)).Walk
          (blockStart p n' hn' k) (blockEnd p n' hn' k) // w.IsHamiltonian } :=
    fun f k ↦ if f k then q1 k else q0 k
  have hpick_inj : Function.Injective pick := by
    intro f g hfg
    funext k
    have hk := congrFun hfg k
    cases hf : f k <;> cases hg : g k
    · rfl
    · simp only [pick, hf, hg, Bool.false_eq_true, ↓reduceIte] at hk
      exact absurd hk.symm (hq_ne k)
    · simp only [pick, hf, hg, Bool.false_eq_true, ↓reduceIte] at hk
      exact absurd hk (hq_ne k)
    · rfl
  let φ : (Fin m → Bool) → G.hamPathEdgeSets a b := fun f ↦
    ⟨(spliceBlocks p hp_ham hn' (pick f)).edges.toFinset,
      mem_hamPathEdgeSets_iff_isHamiltonian.mpr
        ⟨spliceBlocks p hp_ham hn' (pick f),
          spliceBlocks_isHamiltonian p hp_ham hn' (pick f),
          fun _ ↦ List.mem_toFinset⟩⟩
  have hφ_inj : Function.Injective φ := fun f g hfg ↦
    hpick_inj (edges_toFinset_spliceBlocks_injective p hp_ham hn' (congrArg Subtype.val hfg))
  have hcard_le := Fintype.card_le_of_injective φ hφ_inj
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Fintype.card_coe,
    ← hamPathCount_def] at hcard_le
  exact hcard_le

/-- Explicit exponential lower bound on `SimpleGraph.cliqueRamsey (5 * s + 7) (5 * s + 10)`. -/
theorem two_pow_le_ramsey_5s7 (s : ℕ) :
    2 ^ (2 * s + 3) ≤ SimpleGraph.cliqueRamsey (5 * s + 7) (5 * s + 10) := by
  calc 2 ^ (2 * s + 3)
      ≤ 2 ^ ((5 * s + 7) / 2) := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
    _ ≤ SimpleGraph.cliqueRamsey (5 * s + 7) (5 * s + 7) :=
        SimpleGraph.two_pow_div_two_le_cliqueRamsey (by omega)
    _ ≤ SimpleGraph.cliqueRamsey (5 * s + 7) (5 * s + 10) :=
        SimpleGraph.cliqueRamsey_mono le_rfl (by omega)

/-- Explicit exponential upper bound on `SimpleGraph.cliqueRamsey (5 * s + 7) (5 * s + 10)`. -/
theorem ramsey_5s7_le_two_pow (s : ℕ) :
    SimpleGraph.cliqueRamsey (5 * s + 7) (5 * s + 10) ≤ 2 ^ (10 * s + 15) := by
  calc SimpleGraph.cliqueRamsey (5 * s + 7) (5 * s + 10)
      ≤ (5 * s + 7 + (5 * s + 10) - 2).choose (5 * s + 7 - 1) :=
        SimpleGraph.cliqueRamsey_le_choose (by omega) (by omega)
    _ = (10 * s + 15).choose (5 * s + 6) := by
        rw [show 5 * s + 7 + (5 * s + 10) - 2 = 10 * s + 15 by omega,
          show 5 * s + 7 - 1 = 5 * s + 6 by omega]
    _ ≤ 2 ^ (10 * s + 15) := Nat.choose_le_two_pow (10 * s + 15) (5 * s + 6)

/-- Asymptotic exponential growth `R(5s + 7, 5s + 10) = 2^{Θ(s)}`. -/
theorem obs_Ramsey2ThetaS :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ s : ℕ, 1 ≤ s →
      (2 : ℝ) ^ (c₁ * s) ≤ (SimpleGraph.cliqueRamsey (5 * s + 7) (5 * s + 10) : ℝ) ∧
      (SimpleGraph.cliqueRamsey (5 * s + 7) (5 * s + 10) : ℝ) ≤ (2 : ℝ) ^ (c₂ * s) := by
  refine ⟨2, 25, by norm_num, by norm_num, fun s hs ↦ ?_⟩
  have hlo : 2 ^ (2 * s) ≤ SimpleGraph.cliqueRamsey (5 * s + 7) (5 * s + 10) :=
    (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)).trans (two_pow_le_ramsey_5s7 s)
  have hhi : SimpleGraph.cliqueRamsey (5 * s + 7) (5 * s + 10) ≤ 2 ^ (25 * s) :=
    (ramsey_5s7_le_two_pow s).trans (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega))
  have hloR : ((2 ^ (2 * s) : ℕ) : ℝ) ≤ (SimpleGraph.cliqueRamsey (5 * s + 7) (5 * s + 10) : ℝ) :=
    by exact_mod_cast hlo
  have hhiR : (SimpleGraph.cliqueRamsey (5 * s + 7) (5 * s + 10) : ℝ) ≤ ((2 ^ (25 * s) : ℕ) : ℝ) :=
    by exact_mod_cast hhi
  have hpow1 : (2 : ℝ) ^ ((2 : ℝ) * (s : ℝ)) = ((2 ^ (2 * s) : ℕ) : ℝ) := by
    rw [show (2 : ℝ) * (s : ℝ) = ((2 * s : ℕ) : ℝ) by push_cast; rfl, Real.rpow_natCast]
    norm_cast
  have hpow2 : (2 : ℝ) ^ ((25 : ℝ) * (s : ℝ)) = ((2 ^ (25 * s) : ℕ) : ℝ) := by
    rw [show (25 : ℝ) * (s : ℝ) = ((25 * s : ℕ) : ℝ) by push_cast; rfl, Real.rpow_natCast]
    norm_cast
  rw [hpow1, hpow2]
  exact ⟨hloR, hhiR⟩

end Corollaries

end Papers.arxiv_2606_02279
