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

public import Papers.arxiv_2606_02279.Defs
public import PaperLib.Combinatorics.Ramsey.DiagonalBounds

/-!
# Two-Switches and Hamiltonian Paths in $sP_1$-Free and $[s,t]$-Graphs (Section 4)

This module formalizes the $2$-switch operation on Hamiltonian paths and the first exponential
counting bound of Section 4 of Jooken and Zamfirescu (*Counting Hamiltonian paths between
prescribed vertices in traceable graphs with a forbidden induced subgraph*).

## Main declarations

* `Papers.arxiv_2606_02279.twoSwitchWalk`: explicit construction of the $2$-switched Hamiltonian
  walk from a Hamiltonian path `p` and crossing chords `s(p.getVert i, p.getVert j)` and
  `s(p.getVert (i + 1), p.getVert (j + 1))`, built via `walkOfHamList`.
* `Papers.arxiv_2606_02279.twoSwitchWalk_isHamiltonian`,
  `Papers.arxiv_2606_02279.twoSwitchWalk_ne`,
  `Papers.arxiv_2606_02279.twoSwitchWalk_edges_iff`: Hamiltonicity, distinctness, and exact
  edge-replacement characterization of `twoSwitchWalk`.
* `Papers.arxiv_2606_02279.IsTwoSwitch`: predicate asserting that a Hamiltonian `a`-`b` path
  `p'` is obtained from a Hamiltonian `a`-`b` path `p` by a $2$-switch, with
  `Papers.arxiv_2606_02279.isTwoSwitch_def`,
  `Papers.arxiv_2606_02279.IsTwoSwitch.twoSwitchWalk`,
  `Papers.arxiv_2606_02279.IsTwoSwitch.ne`,
  `Papers.arxiv_2606_02279.IsTwoSwitch.isHamiltonian`, and
  `Papers.arxiv_2606_02279.two_le_hamPathCount_of_isTwoSwitch`.
* `Papers.arxiv_2606_02279.th_sP1`: every $sP_1$-free graph on `cliqueRamsey s (s + 3)`
  vertices (`1 ≤ s`) having a Hamiltonian `a`-`b` path `p` admits a second Hamiltonian `a`-`b`
  path obtained from `p` by a $2$-switch.
* `Papers.arxiv_2606_02279.cor_countingsP1`, `Papers.arxiv_2606_02279.cor_stGraphs`:
  exponential lower bounds `2 ^ (Fintype.card V / SimpleGraph.cliqueRamsey s (s + 3)) ≤
  G.hamPathCount a b` for traceable $sP_1$-free graphs (`1 ≤ s`) and $[s, t]$-graphs
  (`2 ≤ s`, `1 ≤ t`).

## Source correspondence

Corresponds to `main__3_.tex`, Section 4:
* Section 4 (`2`-switch definition): `twoSwitchWalk`, `twoSwitchWalk_isHamiltonian`,
  `twoSwitchWalk_ne`, `twoSwitchWalk_edges_iff`, `IsTwoSwitch`.
* `\label{th:sP1}`: `th_sP1`.
* `\label{cor:countingsP1}`: `cor_countingsP1`.
* `\label{cor:stGraphs}`: `cor_stGraphs`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_02279

open SimpleGraph Finset
open scoped List

/-! ### 1. The 2-Switch Operation on Hamiltonian Paths -/

section TwoSwitch

private def twoSwitchAux {V : Type*} {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) {i j : ℕ} (hij : i + 1 < j) (_hj : j + 1 ≤ p.length)
    (h1 : G.Adj (p.getVert i) (p.getVert j))
    (h2 : G.Adj (p.getVert (i + 1)) (p.getVert (j + 1))) : G.Walk a b :=
  let mid : G.Walk (p.getVert j) (p.getVert (i + 1)) :=
    ((p.take j).drop (i + 1)).reverse.copy rfl (by simp [hij.le])
  (p.take i).append (Walk.cons h1 (mid.append (Walk.cons h2 (p.drop (j + 1)))))

private lemma twoSwitchAux_support {V : Type*} {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) {i j : ℕ} (hij : i + 1 < j) (hj : j + 1 ≤ p.length)
    (h1 : G.Adj (p.getVert i) (p.getVert j))
    (h2 : G.Adj (p.getVert (i + 1)) (p.getVert (j + 1))) :
    (twoSwitchAux p hij hj h1 h2).support =
      p.support.take (i + 1) ++ ((p.support.drop (i + 1)).take (j - i)).reverse ++
        p.support.drop (j + 1) := by
  dsimp only [twoSwitchAux]
  rw [Walk.support_append, Walk.support_cons, List.tail_cons, Walk.support_append,
    Walk.support_cons, List.tail_cons, Walk.support_copy, Walk.support_reverse,
    Walk.support_take, Walk.drop_support_eq_support_drop_min,
    Walk.drop_support_eq_support_drop_min, Walk.support_take]
  have hj_le : j ≤ p.length := by omega
  have hj1_le : j + 1 ≤ p.length := hj
  have htake_len : (p.take j).length = j := by rw [Walk.take_length, Nat.min_eq_left hj_le]
  have hij_le : i + 1 ≤ j := hij.le
  rw [htake_len, Nat.min_eq_left hij_le, Nat.min_eq_left hj1_le, List.drop_take,
    show j + 1 - (i + 1) = j - i by omega, List.append_assoc]

lemma twoSwitchList_isChain {V : Type*} {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) {i j : ℕ} (hij : i + 1 < j) (hj : j + 1 ≤ p.length)
    (h1 : G.Adj (p.getVert i) (p.getVert j))
    (h2 : G.Adj (p.getVert (i + 1)) (p.getVert (j + 1))) :
    (p.support.take (i + 1) ++ ((p.support.drop (i + 1)).take (j - i)).reverse ++
      p.support.drop (j + 1)).IsChain G.Adj := by
  rw [← twoSwitchAux_support p hij hj h1 h2]
  exact (twoSwitchAux p hij hj h1 h2).isChain_adj_support

lemma twoSwitchList_head? {V : Type*} {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) {i j : ℕ} (hij : i + 1 < j) (hj : j + 1 ≤ p.length)
    (h1 : G.Adj (p.getVert i) (p.getVert j))
    (h2 : G.Adj (p.getVert (i + 1)) (p.getVert (j + 1))) :
    (p.support.take (i + 1) ++ ((p.support.drop (i + 1)).take (j - i)).reverse ++
      p.support.drop (j + 1)).head? = some a := by
  rw [← twoSwitchAux_support p hij hj h1 h2, List.head?_eq_getElem?,
    List.getElem?_eq_getElem (by simp), Walk.support_getElem_zero]

lemma twoSwitchList_getLast? {V : Type*} {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) {i j : ℕ} (hij : i + 1 < j) (hj : j + 1 ≤ p.length)
    (h1 : G.Adj (p.getVert i) (p.getVert j))
    (h2 : G.Adj (p.getVert (i + 1)) (p.getVert (j + 1))) :
    (p.support.take (i + 1) ++ ((p.support.drop (i + 1)).take (j - i)).reverse ++
      p.support.drop (j + 1)).getLast? = some b := by
  rw [← twoSwitchAux_support p hij hj h1 h2,
    List.getLast?_eq_some_getLast (Walk.support_ne_nil _), Walk.getLast_support]

/-- Construct the $2$-switched walk obtained from a Hamiltonian `a`-`b` walk `p` by replacing
the path edges at positions `i` and `j` (`i + 1 < j`, `j + 1 ≤ p.length`) with the crossing
edges `s(p.getVert i, p.getVert j)` and `s(p.getVert (i + 1), p.getVert (j + 1))`. -/
def twoSwitchWalk {V : Type*} [DecidableEq V] {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) (_hp : p.IsHamiltonian) {i j : ℕ}
    (hij : i + 1 < j) (hj : j + 1 ≤ p.length)
    (h1 : G.Adj (p.getVert i) (p.getVert j))
    (h2 : G.Adj (p.getVert (i + 1)) (p.getVert (j + 1))) : G.Walk a b :=
  walkOfHamList
    (p.support.take (i + 1) ++ ((p.support.drop (i + 1)).take (j - i)).reverse ++
      p.support.drop (j + 1))
    (twoSwitchList_isChain p hij hj h1 h2)
    (twoSwitchList_head? p hij hj h1 h2)
    (twoSwitchList_getLast? p hij hj h1 h2)

theorem twoSwitchWalk_support {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {a b : V} (p : G.Walk a b) (hp : p.IsHamiltonian) {i j : ℕ}
    (hij : i + 1 < j) (hj : j + 1 ≤ p.length)
    (h1 : G.Adj (p.getVert i) (p.getVert j))
    (h2 : G.Adj (p.getVert (i + 1)) (p.getVert (j + 1))) :
    (twoSwitchWalk p hp hij hj h1 h2).support =
      p.support.take (i + 1) ++ ((p.support.drop (i + 1)).take (j - i)).reverse ++
        p.support.drop (j + 1) :=
  walkOfHamList_support _ _ _ _

private lemma twoSwitchWalk_eq_aux {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {a b : V} (p : G.Walk a b) (hp : p.IsHamiltonian) {i j : ℕ}
    (hij : i + 1 < j) (hj : j + 1 ≤ p.length)
    (h1 : G.Adj (p.getVert i) (p.getVert j))
    (h2 : G.Adj (p.getVert (i + 1)) (p.getVert (j + 1))) :
    twoSwitchWalk p hp hij hj h1 h2 = twoSwitchAux p hij hj h1 h2 := by
  apply Walk.ext_support
  rw [twoSwitchWalk_support, twoSwitchAux_support]

/-- The support of `twoSwitchWalk` is a permutation of `p.support`. -/
theorem twoSwitchWalk_support_perm {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {a b : V} (p : G.Walk a b) (hp : p.IsHamiltonian) {i j : ℕ}
    (hij : i + 1 < j) (hj : j + 1 ≤ p.length)
    (h1 : G.Adj (p.getVert i) (p.getVert j))
    (h2 : G.Adj (p.getVert (i + 1)) (p.getVert (j + 1))) :
    (twoSwitchWalk p hp hij hj h1 h2).support ~ p.support := by
  rw [twoSwitchWalk_support]
  have hrev :
      p.support.take (i + 1) ++ ((p.support.drop (i + 1)).take (j - i)).reverse ++
          p.support.drop (j + 1) ~
        p.support.take (i + 1) ++ (p.support.drop (i + 1)).take (j - i) ++
          p.support.drop (j + 1) :=
    ((List.Perm.refl _).append (List.reverse_perm _)).append (List.Perm.refl _)
  refine hrev.trans ?_
  have hmid : (p.support.drop (i + 1)).take (j - i) = (p.support.take (j + 1)).drop (i + 1) := by
    rw [List.drop_take]
    congr 1
    omega
  have htake : p.support.take (i + 1) = (p.support.take (j + 1)).take (i + 1) := by
    rw [List.take_take, Nat.min_eq_left (by omega)]
  have hpre : p.support.take (i + 1) ++ (p.support.drop (i + 1)).take (j - i) =
      p.support.take (j + 1) := by
    rw [hmid]
    conv_lhs => lhs; rw [htake]
    exact List.take_append_drop (i + 1) (p.support.take (j + 1))
  rw [hpre, List.take_append_drop]

/-- Every walk produced by `twoSwitchWalk` is Hamiltonian. -/
theorem twoSwitchWalk_isHamiltonian {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {a b : V} {p : G.Walk a b} (hp : p.IsHamiltonian) {i j : ℕ}
    (hij : i + 1 < j) (hj : j + 1 ≤ p.length)
    (h1 : G.Adj (p.getVert i) (p.getVert j))
    (h2 : G.Adj (p.getVert (i + 1)) (p.getVert (j + 1))) :
    (twoSwitchWalk p hp hij hj h1 h2).IsHamiltonian := by
  intro v
  rw [(twoSwitchWalk_support_perm p hp hij hj h1 h2).count_eq, hp v]

private lemma list_split_edges {α : Type*} (L : List α) {i j : ℕ}
    (hij : i + 1 < j) (hj : j < L.length) :
    L = L.take i ++ [L[i]'(by omega)] ++ (L.take j).drop (i + 1) ++
      [L[j]'hj] ++ L.drop (j + 1) := by
  have hi1 : i + 1 ≤ j := hij.le
  have htake_j : L.take (j + 1) = L.take j ++ [L[j]'hj] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some]
  have htake_i : L.take (i + 1) = L.take i ++ [L[i]'(by omega)] := by
    rw [List.take_add_one, List.getElem?_eq_getElem (by omega : i < L.length), Option.toList_some]
  have hsplit_j : L.take j = L.take (i + 1) ++ (L.take j).drop (i + 1) := by
    conv_lhs => rw [← List.take_append_drop (i + 1) (L.take j)]
    rw [List.take_take, Nat.min_eq_left hi1]
  conv_lhs =>
    rw [← List.take_append_drop (j + 1) L, htake_j]
    lhs; lhs
    rw [hsplit_j]
    lhs
    rw [htake_i]

private lemma mem_five_split_iff {α : Type*} {L A B C : List α} {x y : α}
    (hL : L = A ++ [x] ++ B ++ [y] ++ C) (hnd : L.Nodup) (e : α) :
    (e ∈ A ∨ e ∈ B ∨ e ∈ C) ↔ (e ∈ L ∧ e ≠ x ∧ e ≠ y) := by
  classical
  subst hL
  have hcnt := List.nodup_iff_count_le_one.mp hnd
  constructor
  · intro h
    refine ⟨by simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]; tauto,
      ?_, ?_⟩
    · rintro rfl
      have hx := hcnt e
      simp only [List.count_append, List.count_cons, beq_self_eq_true, ↓reduceIte,
        List.count_nil, zero_add] at hx
      rcases h with hA | hB | hC
      · have := List.count_pos_iff.mpr hA; omega
      · have := List.count_pos_iff.mpr hB; omega
      · have := List.count_pos_iff.mpr hC; omega
    · rintro rfl
      have hy := hcnt e
      simp only [List.count_append, List.count_cons, beq_self_eq_true, ↓reduceIte,
        List.count_nil, zero_add] at hy
      rcases h with hA | hB | hC
      · have := List.count_pos_iff.mpr hA; omega
      · have := List.count_pos_iff.mpr hB; omega
      · have := List.count_pos_iff.mpr hC; omega
  · rintro ⟨hmem, hnx, hny⟩
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
    tauto

/-- Exact edge-set characterization of `twoSwitchWalk`: its edges are those of `p` with
`s(p.getVert i, p.getVert (i + 1))` and `s(p.getVert j, p.getVert (j + 1))` removed and
`s(p.getVert i, p.getVert j)` and `s(p.getVert (i + 1), p.getVert (j + 1))` added. -/
theorem twoSwitchWalk_edges_iff {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {a b : V} {p : G.Walk a b} (hp : p.IsHamiltonian) {i j : ℕ}
    (hij : i + 1 < j) (hj : j + 1 ≤ p.length)
    (h1 : G.Adj (p.getVert i) (p.getVert j))
    (h2 : G.Adj (p.getVert (i + 1)) (p.getVert (j + 1))) (e : Sym2 V) :
    e ∈ (twoSwitchWalk p hp hij hj h1 h2).edges ↔
      (e ∈ p.edges ∧ e ≠ s(p.getVert i, p.getVert (i + 1)) ∧
        e ≠ s(p.getVert j, p.getVert (j + 1))) ∨
        e = s(p.getVert i, p.getVert j) ∨
        e = s(p.getVert (i + 1), p.getVert (j + 1)) := by
  rw [twoSwitchWalk_eq_aux]
  dsimp only [twoSwitchAux]
  rw [Walk.edges_append, Walk.edges_cons, Walk.edges_append, Walk.edges_cons,
    Walk.edges_copy, Walk.edges_reverse, Walk.edges_drop, Walk.edges_take,
    Walk.edges_drop, Walk.edges_take]
  have hlen : p.edges.length = p.length := Walk.length_edges p
  have hi_lt : i < p.edges.length := by omega
  have hj_lt : j < p.edges.length := by omega
  have hsplit := list_split_edges p.edges hij hj_lt
  have hei : p.edges[i]'hi_lt = s(p.getVert i, p.getVert (i + 1)) := Walk.getElem_edges hi_lt
  have hej : p.edges[j]'hj_lt = s(p.getVert j, p.getVert (j + 1)) := Walk.getElem_edges hj_lt
  rw [hei, hej] at hsplit
  have hmem := mem_five_split_iff hsplit hp.isPath.edges_nodup e
  simp only [List.mem_append, List.mem_cons, List.mem_reverse]
  rw [← hmem]
  tauto

private lemma notMem_edges_of_isPath_of_add_one_lt {V : Type*} {G : SimpleGraph V}
    {a b : V} {p : G.Walk a b} (hp : p.IsPath) {i j : ℕ}
    (hij : i + 1 < j) (hj : j ≤ p.length) :
    s(p.getVert i, p.getVert j) ∉ p.edges := by
  intro hmem
  obtain ⟨k, hk_lt, hk_eq⟩ := (Walk.mk_mem_edges_iff_exists p).mp hmem
  have hinj := hp.getVert_injOn
  have hi_le : i ≤ p.length := by omega
  have hk_le : k ≤ p.length := by omega
  have hk1_le : k + 1 ≤ p.length := by omega
  rcases Sym2.eq_iff.mp hk_eq with ⟨hki, hkj⟩ | ⟨hkj, hki⟩
  · have := hinj hk_le hi_le hki
    have := hinj hk1_le hj hkj
    omega
  · have := hinj hk_le hj hkj
    have := hinj hk1_le hi_le hki
    omega

/-- A `twoSwitchWalk` is always distinct from the original Hamiltonian path `p`. -/
theorem twoSwitchWalk_ne {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {a b : V} {p : G.Walk a b} (hp : p.IsHamiltonian) {i j : ℕ}
    (hij : i + 1 < j) (hj : j + 1 ≤ p.length)
    (h1 : G.Adj (p.getVert i) (p.getVert j))
    (h2 : G.Adj (p.getVert (i + 1)) (p.getVert (j + 1))) :
    twoSwitchWalk p hp hij hj h1 h2 ≠ p := by
  intro heq
  have hmem : s(p.getVert i, p.getVert j) ∈ (twoSwitchWalk p hp hij hj h1 h2).edges :=
    (twoSwitchWalk_edges_iff hp hij hj h1 h2 _).mpr (Or.inr (Or.inl rfl))
  rw [heq] at hmem
  exact notMem_edges_of_isPath_of_add_one_lt hp.isPath hij (by omega) hmem

/-- A Hamiltonian `a`-`b` path `p'` is obtained from a Hamiltonian `a`-`b` path `p` by a
**2-switch** if there exist indices `i + 1 < j` with `j + 1 ≤ p.length` such that
`p.getVert i` is adjacent to `p.getVert j`, `p.getVert (i + 1)` is adjacent to
`p.getVert (j + 1)`, and `p'` is obtained from `p` by replacing the edges
`s(p.getVert i, p.getVert (i + 1))` and `s(p.getVert j, p.getVert (j + 1))` with
`s(p.getVert i, p.getVert j)` and `s(p.getVert (i + 1), p.getVert (j + 1))`. -/
def IsTwoSwitch {V : Type*} {G : SimpleGraph V} {a b : V} (p p' : G.Walk a b) : Prop :=
  p.IsPath ∧ (∀ v, v ∈ p.support) ∧ p'.IsPath ∧ (∀ v, v ∈ p'.support) ∧
    ∃ (i j : ℕ), i + 1 < j ∧ j + 1 ≤ p.length ∧
      G.Adj (p.getVert i) (p.getVert j) ∧
      G.Adj (p.getVert (i + 1)) (p.getVert (j + 1)) ∧
      ∀ e : Sym2 V, e ∈ p'.edges ↔
        (e ∈ p.edges ∧ e ≠ s(p.getVert i, p.getVert (i + 1)) ∧
          e ≠ s(p.getVert j, p.getVert (j + 1))) ∨
          e = s(p.getVert i, p.getVert j) ∨
          e = s(p.getVert (i + 1), p.getVert (j + 1))

lemma isTwoSwitch_def {V : Type*} {G : SimpleGraph V} {a b : V} (p p' : G.Walk a b) :
    IsTwoSwitch p p' =
      (p.IsPath ∧ (∀ v, v ∈ p.support) ∧ p'.IsPath ∧ (∀ v, v ∈ p'.support) ∧
        ∃ (i j : ℕ), i + 1 < j ∧ j + 1 ≤ p.length ∧
          G.Adj (p.getVert i) (p.getVert j) ∧
          G.Adj (p.getVert (i + 1)) (p.getVert (j + 1)) ∧
          ∀ e : Sym2 V, e ∈ p'.edges ↔
            (e ∈ p.edges ∧ e ≠ s(p.getVert i, p.getVert (i + 1)) ∧
              e ≠ s(p.getVert j, p.getVert (j + 1))) ∨
              e = s(p.getVert i, p.getVert j) ∨
              e = s(p.getVert (i + 1), p.getVert (j + 1))) := rfl

theorem IsTwoSwitch.isPath_left {V : Type*} {G : SimpleGraph V} {a b : V}
    {p p' : G.Walk a b} (h : IsTwoSwitch p p') : p.IsPath := h.1

theorem IsTwoSwitch.isPath_right {V : Type*} {G : SimpleGraph V} {a b : V}
    {p p' : G.Walk a b} (h : IsTwoSwitch p p') : p'.IsPath := h.2.2.1

theorem IsTwoSwitch.isHamiltonian_left {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {a b : V} {p p' : G.Walk a b} (h : IsTwoSwitch p p') : p.IsHamiltonian :=
  Walk.isHamiltonian_iff_isPath_and_forall_mem_support.mpr ⟨h.1, h.2.1⟩

/-- The target walk `p'` of a $2$-switch `IsTwoSwitch p p'` is Hamiltonian. -/
theorem IsTwoSwitch.isHamiltonian {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {a b : V} {p p' : G.Walk a b} (h : IsTwoSwitch p p') : p'.IsHamiltonian :=
  Walk.isHamiltonian_iff_isPath_and_forall_mem_support.mpr ⟨h.2.2.1, h.2.2.2.1⟩

/-- The target walk `p'` of a $2$-switch `IsTwoSwitch p p'` is distinct from `p`. -/
theorem IsTwoSwitch.ne {V : Type*} {G : SimpleGraph V} {a b : V}
    {p p' : G.Walk a b} (h : IsTwoSwitch p p') : p' ≠ p := by
  intro heq
  rcases h with ⟨hp_path, _, _, _, i, j, hij, hj, _, _, hedges⟩
  have hmem : s(p.getVert i, p.getVert j) ∈ p'.edges :=
    (hedges _).mpr (Or.inr (Or.inl rfl))
  rw [heq] at hmem
  exact notMem_edges_of_isPath_of_add_one_lt hp_path hij (by omega) hmem

/-- Every `twoSwitchWalk` satisfies `IsTwoSwitch`. -/
theorem IsTwoSwitch.twoSwitchWalk {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {a b : V} {p : G.Walk a b} (hp : p.IsHamiltonian) {i j : ℕ}
    (hij : i + 1 < j) (hj : j + 1 ≤ p.length)
    (h1 : G.Adj (p.getVert i) (p.getVert j))
    (h2 : G.Adj (p.getVert (i + 1)) (p.getVert (j + 1))) :
    IsTwoSwitch p (twoSwitchWalk p hp hij hj h1 h2) := by
  have hp' := twoSwitchWalk_isHamiltonian hp hij hj h1 h2
  refine ⟨hp.isPath, hp.mem_support, hp'.isPath, hp'.mem_support,
    i, j, hij, hj, h1, h2, twoSwitchWalk_edges_iff hp hij hj h1 h2⟩

/-- Any walk `p'` satisfying `IsTwoSwitch p p'` equals `twoSwitchWalk` for suitable indices. -/
theorem IsTwoSwitch.exists_eq_twoSwitchWalk {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {a b : V} {p p' : G.Walk a b} (h : IsTwoSwitch p p') :
    ∃ (i j : ℕ) (hij : i + 1 < j) (hj : j + 1 ≤ p.length)
      (h1 : G.Adj (p.getVert i) (p.getVert j))
      (h2 : G.Adj (p.getVert (i + 1)) (p.getVert (j + 1))),
      p' = Papers.arxiv_2606_02279.twoSwitchWalk p h.isHamiltonian_left hij hj h1 h2 := by
  have hp := h.isHamiltonian_left
  rcases h with ⟨_, _, hp'_path, _, i, j, hij, hj, h1, h2, hedges⟩
  refine ⟨i, j, hij, hj, h1, h2, ?_⟩
  refine hp'_path.eq_of_mem_edges_iff
    (twoSwitchWalk_isHamiltonian hp hij hj h1 h2).isPath fun e ↦ ?_
  rw [hedges e, twoSwitchWalk_edges_iff hp hij hj h1 h2 e]

/-- Equivalence between `IsTwoSwitch p p'` and equality with `twoSwitchWalk`. -/
theorem isTwoSwitch_iff_exists_twoSwitchWalk {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {a b : V} {p p' : G.Walk a b} :
    IsTwoSwitch p p' ↔
      ∃ (hp : p.IsHamiltonian) (i j : ℕ) (hij : i + 1 < j) (hj : j + 1 ≤ p.length)
        (h1 : G.Adj (p.getVert i) (p.getVert j))
        (h2 : G.Adj (p.getVert (i + 1)) (p.getVert (j + 1))),
        p' = twoSwitchWalk p hp hij hj h1 h2 := by
  constructor
  · intro h
    obtain ⟨i, j, hij, hj, h1, h2, heq⟩ := h.exists_eq_twoSwitchWalk
    exact ⟨h.isHamiltonian_left, i, j, hij, hj, h1, h2, heq⟩
  · rintro ⟨hp, i, j, hij, hj, h1, h2, rfl⟩
    exact IsTwoSwitch.twoSwitchWalk hp hij hj h1 h2

/-- Existence of a $2$-switch from `p` implies `2 ≤ G.hamPathCount a b`. -/
theorem two_le_hamPathCount_of_isTwoSwitch {V : Type*} [Fintype V] {G : SimpleGraph V}
    {a b : V} {p p' : G.Walk a b} (h : IsTwoSwitch p p') :
    2 ≤ G.hamPathCount a b := by
  classical
  have hp := h.isHamiltonian_left
  have hp' := h.isHamiltonian
  have hne : p'.edges.toFinset ≠ p.edges.toFinset := by
    intro heq
    apply h.ne
    refine hp'.isPath.eq_of_mem_edges_iff hp.isPath fun e ↦ ?_
    simpa [List.mem_toFinset] using Finset.ext_iff.mp heq e
  have hm1 : p.edges.toFinset ∈ G.hamPathEdgeSets a b :=
    mem_hamPathEdgeSets_iff_isHamiltonian.mpr ⟨p, hp, fun _ ↦ List.mem_toFinset⟩
  have hm2 : p'.edges.toFinset ∈ G.hamPathEdgeSets a b :=
    mem_hamPathEdgeSets_iff_isHamiltonian.mpr ⟨p', hp', fun _ ↦ List.mem_toFinset⟩
  have hpair : ({p.edges.toFinset, p'.edges.toFinset} : Finset (Finset (Sym2 V))) ⊆
      G.hamPathEdgeSets a b := by
    intro S hS
    rw [Finset.mem_insert, Finset.mem_singleton] at hS
    rcases hS with rfl | rfl <;> assumption
  rw [hamPathCount_def]
  simpa [Finset.card_pair hne.symm] using Finset.card_le_card hpair

end TwoSwitch

/-! ### 2. $sP_1$-Free Graphs and $[s, t]$-Graphs -/

section SP1Free

private lemma not_isInducedSubgraphFree_bot_of_isIndepSet {V : Type*} {G : SimpleGraph V}
    {s : ℕ} {I : Finset V} (hI_ind : G.IsIndepSet (I : Set V)) (hI_card : s ≤ I.card) :
    ¬ G.IsInducedSubgraphFree (⊥ : SimpleGraph (Fin s)) := by
  intro hfree
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (α := Fin s) (β := I) (by simpa using hI_card)
  let g : (⊥ : SimpleGraph (Fin s)) ↪g G :=
    { toEmbedding := f.trans (Function.Embedding.subtype _)
      map_rel_iff' := fun {x y} ↦ by
        simp only [bot_adj, Function.Embedding.trans_apply, Function.Embedding.coe_subtype,
          iff_false]
        intro hadj
        exact hI_ind (f x).2 (f y).2 (G.ne_of_adj hadj) hadj }
  exact hfree g.isIndContained

private lemma exists_isNClique_of_card_eq_cliqueRamsey_of_isInducedSubgraphFree
    {V : Type*} [Fintype V] {G : SimpleGraph V} {s t : ℕ}
    (hcard : Fintype.card V = SimpleGraph.cliqueRamsey s t)
    (hfree : G.IsInducedSubgraphFree (⊥ : SimpleGraph (Fin s))) :
    ∃ K : Finset V, G.IsNClique t K := by
  classical
  have hR : (⊤ : SimpleGraph (Fin (Fintype.card V))).IsEdgeRamsey₂
      (⊤ : SimpleGraph (Fin s)) (⊤ : SimpleGraph (Fin t)) :=
    SimpleGraph.cliqueRamsey_le_iff.mp hcard.ge
  have hRV : (⊤ : SimpleGraph V).IsEdgeRamsey₂
      (⊤ : SimpleGraph (Fin s)) (⊤ : SimpleGraph (Fin t)) :=
    (Iso.completeGraph (Fintype.equivFin V).symm).isContained.isEdgeRamsey₂ hR
  rcases SimpleGraph.isEdgeRamsey₂_iff.mp hRV G.toTopEdgeLabeling with h0 | h1
  · rw [G.toTopEdgeLabeling_labelGraph_compl, ← not_cliqueFree_iff_top_isContained,
      CliqueFree] at h0
    push Not at h0
    obtain ⟨I, hI⟩ := h0
    exact False.elim (not_isInducedSubgraphFree_bot_of_isIndepSet
      (G.isNClique_compl.mp hI).isIndepSet hI.card_eq.ge hfree)
  · rw [G.toTopEdgeLabeling_labelGraph, ← not_cliqueFree_iff_top_isContained,
      CliqueFree] at h1
    push Not at h1
    exact h1

/-- Every $sP_1$-free graph on `cliqueRamsey s (s + 3)` vertices (`1 ≤ s`) having a Hamiltonian
`a`-`b` path `p` admits a second Hamiltonian `a`-`b` path obtained from `p` by a $2$-switch. -/
theorem th_sP1 {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {s : ℕ}
    (hs : 1 ≤ s) (hcard : Fintype.card V = SimpleGraph.cliqueRamsey s (s + 3))
    (hfree : G.IsInducedSubgraphFree (⊥ : SimpleGraph (Fin s)))
    {a b : V} (p : G.Walk a b) (hp : p.IsHamiltonian) :
    ∃ p' : G.Walk a b, p'.IsHamiltonian ∧ p' ≠ p ∧ IsTwoSwitch p p' := by
  rcases eq_or_lt_of_le hs with rfl | hs2
  · have hsing : G.IsIndepSet (({a} : Finset V) : Set V) := fun x hx y hy hxy _ ↦ by
      simp_all
    exact False.elim (not_isInducedSubgraphFree_bot_of_isIndepSet hsing (by simp) hfree)
  · obtain ⟨K, hK⟩ :=
      exists_isNClique_of_card_eq_cliqueRamsey_of_isInducedSubgraphFree hcard hfree
    have hK_clique : G.IsClique (K : Set V) := hK.isClique
    have hK_card : K.card = s + 3 := hK.card_eq
    have hcard_pos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨a⟩
    have hlen : p.length = Fintype.card V - 1 := hp.length_eq
    by_contra hno
    let T : Finset ℕ := (Finset.range (Fintype.card V - 1)).filter
      (fun i ↦ p.getVert i ∉ K ∧ p.getVert (i + 1) ∈ K)
    let EK : Finset ℕ := (Finset.range (Fintype.card V)).filter
      (fun i ↦ 0 < i ∧ p.getVert (i - 1) ∈ K ∧ p.getVert i ∈ K)
    have hno_switch : ∀ {i j : ℕ}, i + 1 < j → j + 1 ≤ p.length →
        G.Adj (p.getVert i) (p.getVert j) →
        G.Adj (p.getVert (i + 1)) (p.getVert (j + 1)) → False := by
      intro i j hij hj h1 h2
      exact hno ⟨twoSwitchWalk p hp hij hj h1 h2,
        twoSwitchWalk_isHamiltonian hp hij hj h1 h2,
        twoSwitchWalk_ne hp hij hj h1 h2,
        IsTwoSwitch.twoSwitchWalk hp hij hj h1 h2⟩
    have hEK_gap : ∀ i₁ ∈ EK, ∀ i₂ ∈ EK, i₂ < i₁ + 2 := by
      intro i₁ hi₁ i₂ hi₂
      by_contra! hle
      simp only [EK, Finset.mem_filter, Finset.mem_range] at hi₁ hi₂
      have hij : (i₁ - 1) + 1 < i₂ - 1 := by omega
      have hj : (i₂ - 1) + 1 ≤ p.length := by omega
      have hne1 : p.getVert (i₁ - 1) ≠ p.getVert (i₂ - 1) := by
        intro heq
        have := hp.isPath.getVert_injOn (by omega : i₁ - 1 ≤ p.length)
          (by omega : i₂ - 1 ≤ p.length) heq
        omega
      have hne2 : p.getVert (i₁ - 1 + 1) ≠ p.getVert (i₂ - 1 + 1) := by
        intro heq
        have := hp.isPath.getVert_injOn (by omega : i₁ - 1 + 1 ≤ p.length)
          (by omega : i₂ - 1 + 1 ≤ p.length) heq
        omega
      have hadj1 : G.Adj (p.getVert (i₁ - 1)) (p.getVert (i₂ - 1)) :=
        hK_clique hi₁.2.2.1 hi₂.2.2.1 hne1
      have hadj2 : G.Adj (p.getVert (i₁ - 1 + 1)) (p.getVert (i₂ - 1 + 1)) := by
        rw [Nat.sub_add_cancel hi₁.2.1, Nat.sub_add_cancel hi₂.2.1]
        exact hK_clique hi₁.2.2.2 hi₂.2.2.2 (by
          rw [← Nat.sub_add_cancel hi₁.2.1, ← Nat.sub_add_cancel hi₂.2.1]
          exact hne2)
      exact hno_switch hij hj hadj1 hadj2
    have hEK_card : EK.card ≤ 2 := by
      by_cases hne : EK.Nonempty
      · let m := EK.min' hne
        have hm_mem : m ∈ EK := EK.min'_mem hne
        have hsub : EK ⊆ ({m, m + 1} : Finset ℕ) := by
          intro x hx
          have hle_m : m ≤ x := EK.min'_le x hx
          have hlt_m : x < m + 2 := hEK_gap m hm_mem x hx
          rw [Finset.mem_insert, Finset.mem_singleton]
          omega
        exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
        decide
    let Kidx : Finset ℕ := (Finset.range (Fintype.card V)).filter (fun i ↦ p.getVert i ∈ K)
    have hKidx_card : Kidx.card = K.card := by
      symm
      refine Finset.card_bij (fun v _ ↦ p.support.idxOf v) ?_ ?_ ?_
      · intro v hv
        have hv_supp : v ∈ p.support := hp.mem_support v
        have hidx_lt : p.support.idxOf v < Fintype.card V := by
          rw [← hp.length_support]
          exact List.idxOf_lt_length_of_mem hv_supp
        dsimp only [Kidx]
        rw [Finset.mem_filter, Finset.mem_range]
        exact ⟨hidx_lt, by simpa [Walk.getVert_support_idxOf p hv_supp] using hv⟩
      · intro u hu v hv heq
        have hu_supp : u ∈ p.support := hp.mem_support u
        have hv_supp : v ∈ p.support := hp.mem_support v
        have h1 := Walk.getVert_support_idxOf p hu_supp
        have h2 := Walk.getVert_support_idxOf p hv_supp
        rw [← h1, ← h2, heq]
      · intro i hi
        dsimp only [Kidx] at hi
        rw [Finset.mem_filter, Finset.mem_range] at hi
        refine ⟨p.getVert i, hi.2, ?_⟩
        have hi_le : i ≤ p.length := by omega
        exact (hp.isPath.getVert_injOn
          (by
            have hidx_lt : p.support.idxOf (p.getVert i) < p.support.length :=
              List.idxOf_lt_length_of_mem (p.getVert_mem_support i)
            rw [Walk.length_support] at hidx_lt
            exact (by omega : p.support.idxOf (p.getVert i) ≤ p.length))
          hi_le (Walk.getVert_support_idxOf p (p.getVert_mem_support i)))
    have hKidx_sub : Kidx ⊆ insert 0 (T.image (· + 1) ∪ EK) := by
      intro i hi
      dsimp only [Kidx] at hi
      rw [Finset.mem_filter, Finset.mem_range] at hi
      rw [Finset.mem_insert, Finset.mem_union, Finset.mem_image]
      rcases Nat.eq_zero_or_pos i with rfl | hi_pos
      · exact Or.inl rfl
      · right
        by_cases hprev : p.getVert (i - 1) ∈ K
        · right
          dsimp only [EK]
          rw [Finset.mem_filter, Finset.mem_range]
          exact ⟨hi.1, hi_pos, hprev, hi.2⟩
        · left
          refine ⟨i - 1, ?_, Nat.sub_add_cancel hi_pos⟩
          dsimp only [T]
          rw [Finset.mem_filter, Finset.mem_range]
          exact ⟨by omega, hprev, by simpa [Nat.sub_add_cancel hi_pos] using hi.2⟩
    have hT_ge : s ≤ T.card := by
      have h1 := Finset.card_le_card hKidx_sub
      have h2 : (insert 0 (T.image (· + 1) ∪ EK)).card ≤ 1 + (T.card + EK.card) := by
        calc (insert 0 (T.image (· + 1) ∪ EK)).card
            ≤ (T.image (· + 1) ∪ EK).card + 1 := Finset.card_insert_le _ _
          _ ≤ (T.image (· + 1)).card + EK.card + 1 :=
              Nat.add_le_add_right (Finset.card_union_le _ _) 1
          _ ≤ T.card + EK.card + 1 :=
              Nat.add_le_add_right (Nat.add_le_add_right Finset.card_image_le _) 1
          _ = 1 + (T.card + EK.card) := by omega
      omega
    let I : Finset V := T.image p.getVert
    have hI_card : s ≤ I.card := by
      have hinj : Set.InjOn p.getVert (T : Set ℕ) := fun i₁ hi₁ i₂ hi₂ heq ↦ by
        simp only [T, Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hi₁ hi₂
        exact hp.isPath.getVert_injOn (by rw [Set.mem_ofPred_eq, hlen]; omega)
          (by rw [Set.mem_ofPred_eq, hlen]; omega) heq
      rw [Finset.card_image_of_injOn hinj]
      exact hT_ge
    have hI_ind : G.IsIndepSet (I : Set V) := by
      intro x hx y hy hxy hadj
      rw [Finset.mem_coe, Finset.mem_image] at hx hy
      obtain ⟨i₁, hi₁, rfl⟩ := hx
      obtain ⟨i₂, hi₂, rfl⟩ := hy
      have hne_idx : i₁ ≠ i₂ := fun heq ↦ hxy (heq ▸ rfl)
      wlog hlt : i₁ < i₂ generalizing i₁ i₂
      · exact this i₂ hi₂ i₁ hi₁ hxy.symm hadj.symm hne_idx.symm (by omega)
      have hi₁' := hi₁
      have hi₂' := hi₂
      simp only [T, Finset.mem_filter, Finset.mem_range] at hi₁' hi₂'
      have hne_succ : i₁ + 1 ≠ i₂ := by
        intro heq
        rw [← heq] at hi₂'
        exact hi₂'.2.1 hi₁'.2.2
      have hij : i₁ + 1 < i₂ := by omega
      have hj : i₂ + 1 ≤ p.length := by omega
      have hne_K : p.getVert (i₁ + 1) ≠ p.getVert (i₂ + 1) := by
        intro heq
        have := hp.isPath.getVert_injOn (by omega : i₁ + 1 ≤ p.length)
          (by omega : i₂ + 1 ≤ p.length) heq
        omega
      have hadj2 : G.Adj (p.getVert (i₁ + 1)) (p.getVert (i₂ + 1)) :=
        hK_clique hi₁'.2.2 hi₂'.2.2 hne_K
      exact hno_switch hij hj hadj hadj2
    exact not_isInducedSubgraphFree_bot_of_isIndepSet hI_ind hI_card hfree

/-- Every traceable $sP_1$-free graph (`1 ≤ s`) has at least
`2 ^ (Fintype.card V / SimpleGraph.cliqueRamsey s (s + 3))` Hamiltonian `a`-`b` paths. -/
theorem cor_countingsP1 {V : Type*} [Fintype V] {G : SimpleGraph V} {s : ℕ}
    (hs : 1 ≤ s) (hfree : G.IsInducedSubgraphFree (⊥ : SimpleGraph (Fin s)))
    {a b : V} (hp : 1 ≤ G.hamPathCount a b) :
    2 ^ (Fintype.card V / SimpleGraph.cliqueRamsey s (s + 3)) ≤ G.hamPathCount a b := by
  classical
  rcases eq_or_lt_of_le hs with rfl | hs2
  · have hsing : G.IsIndepSet (({a} : Finset V) : Set V) := fun x hx y hy hxy _ ↦ by
      simp_all
    exact False.elim (not_isInducedSubgraphFree_bot_of_isIndepSet hsing (by simp) hfree)
  · let n' := SimpleGraph.cliqueRamsey s (s + 3)
    have hn' : 2 ≤ n' := by
      calc 2 = SimpleGraph.cliqueRamsey 2 2 :=
            (SimpleGraph.cliqueRamsey_two_left (by decide : 1 ≤ 2)).symm
        _ ≤ SimpleGraph.cliqueRamsey s (s + 3) :=
            SimpleGraph.cliqueRamsey_mono hs2 (by omega)
    rw [hamPathCount_def, Finset.one_le_card] at hp
    obtain ⟨S, hS⟩ := hp
    obtain ⟨p, hp_ham, -⟩ := mem_hamPathEdgeSets_iff_isHamiltonian.mp hS
    let m := Fintype.card V / n'
    have hpair : ∀ k : Fin m, ∃ q' :
        (G.induce (blockSet p n' k : Set V)).Walk
          (blockStart p n' hn' k) (blockEnd p n' hn' k),
        q'.IsHamiltonian ∧ q' ≠ blockWalk p hp_ham hn' k := by
      intro k
      obtain ⟨q', hq', hne, _⟩ := th_sP1 (by omega : 1 ≤ s)
        (card_coe_blockSet hp_ham hn' k) (hfree.induce _)
        (blockWalk p hp_ham hn' k) (blockWalk_isHamiltonian p hp_ham hn' k)
      exact ⟨q', hq', hne⟩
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

/-- Every traceable $[s, t]$-graph (`2 ≤ s`, `1 ≤ t`) has at least
`2 ^ (Fintype.card V / SimpleGraph.cliqueRamsey s (s + 3))` Hamiltonian `a`-`b` paths. -/
theorem cor_stGraphs {V : Type*} [Fintype V] {G : SimpleGraph V} {s t : ℕ}
    (hs : 2 ≤ s) (ht : 1 ≤ t) (hst : IsSTGraph G s t)
    {a b : V} (hp : 1 ≤ G.hamPathCount a b) :
    2 ^ (Fintype.card V / SimpleGraph.cliqueRamsey s (s + 3)) ≤ G.hamPathCount a b :=
  cor_countingsP1 (Nat.le_trans (by decide : 1 ≤ 2) hs)
    (hst.isInducedSubgraphFree_bot ht) hp

end SP1Free

end Papers.arxiv_2606_02279
