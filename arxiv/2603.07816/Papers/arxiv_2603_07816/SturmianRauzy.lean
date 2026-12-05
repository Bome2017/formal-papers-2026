module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mélodie Andrieu, "Infinite Words with very
   Low Factor Complexity: an introduction to Combinatorics on Words", arXiv:2603.07816,
   https://arxiv.org/abs/2603.07816. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Connectivity
public import PaperLib.Combinatorics.Words.InfiniteWord
public import Papers.arxiv_2603_07816.Defs
public import Papers.arxiv_2603_07816.SturmianFrequencies

import PaperLib.Combinatorics.Words.FibonacciWord
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases
import Papers.arxiv_2603_07816.MorseHedlund
import Papers.arxiv_2603_07816.RauzyFlowMatrix
import Papers.arxiv_2603_07816.SturmianStandard

/-!
# Rauzy Graphs of the Fibonacci Word and Arbitrary Sturmian Words

Formalizes Ch. 3 §1.1 Exercise (L1566–1570) of Mélodie Andrieu's lecture notes (`arXiv:2603.07816`)
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* Neighbor & edge API: `rauzyOutNeighbors`, `rauzyInNeighbors`, `rauzyOutEdgesEquiv`,
  `rauzyInEdgesEquiv`, `rauzyOutNeighborsEquiv`, `rauzyInNeighborsEquiv`, `ncard_rauzySrc_fiber_eq`,
  `ncard_rauzyTgt_fiber_eq`, `ncard_outNeighborSet_rauzyDigraph_eq`,
  `ncard_inNeighborSet_rauzyDigraph_eq`, `ncard_outNeighborSet_rauzyDigraph_of_isDAry`,
  `ncard_inNeighborSet_rauzyDigraph_of_isDAry`, `outDegree_rauzyDigraph_of_isDAry`,
  `inDegree_rauzyDigraph_of_isDAry`.
* Sturmian shape: `sturmian_existsUnique_rightSpecial_vertex`,
  `sturmian_existsUnique_leftSpecial_vertex`, `sturmian_rauzyDigraph_shape`,
  `sturmian_rauzyMultigraph_shape`, `sturmian_rauzyDigraph_zero`.
* Fibonacci length-`4` graph: `oneSidedLanguageOfLength_fiboWord_four`,
  `oneSidedLanguageOfLength_fiboWord_five`, `rauzyDigraph_fiboWord_four_adj`,
  `fiboWordFourVertEquiv`, `fiboWordFourEdgeEquiv`, `isRightSpecial_fiboWord_four_iff`,
  `isLeftSpecial_fiboWord_four_iff`, `ncard_outNeighborSet_fiboWord_four_eq`,
  `ncard_inNeighborSet_fiboWord_four_eq`, `ncard_outNeighborSet_fiboWord_four_eq_two_iff`,
  `ncard_inNeighborSet_fiboWord_four_eq_two_iff`, `isStronglyConnected_rauzyDigraph_fiboWord_four`.

## Source correspondence & errata
`Valpo_Lecture.tex` (`arXiv:2603.07816`), Ch. 3 §1.1 Exercise
(L1566–1570). Source discrepancies: None.
-/

public section

open InfiniteWord Set

namespace Papers.arxiv_2603_07816

/-! ### 1. General Rauzy Neighbor Bijections and Out- and In-Degree Formulas -/

section RauzyNeighbors

variable {α : Type*}

private lemma take_append_getElem_self {l : List α} {n : ℕ} (hl : l.length = n + 1) :
    l.take n ++ [l[n]'(by omega)] = l := by
  refine List.ext_getElem (by simp [hl]) fun j hj _ ↦ ?_
  rw [List.getElem_append]; split_ifs
  · simp
  · have : j = n := by simp [hl] at *; omega
    subst this; simp [hl]

private lemma getElem_zero_cons_drop_one {l : List α} (hl : 0 < l.length) :
    l[0] :: l.drop 1 = l := by
  cases l with | nil => simp at hl | cons _ _ => rfl

private lemma outNeighbor_edge_eq {w : ℕ → α} {n : ℕ} (hn : 1 ≤ n)
    {u v : InfiniteWord.oneSidedLanguageOfLength w n} (hv : (rauzyDigraph w n).Adj u v) :
    have hv_len : v.1.length = n := InfiniteWord.length_eq_of_mem_oneSidedLanguageOfLength v.2
    u.1 ++ [v.1[n - 1]'(by omega)] ∈ InfiniteWord.oneSidedLanguageOfLength w (n + 1) ∧
      (u.1 ++ [v.1[n - 1]'(by omega)]).drop 1 = v.1 := by
  have hv_len := InfiniteWord.length_eq_of_mem_oneSidedLanguageOfLength v.2
  rw [rauzyDigraph_adj] at hv; obtain ⟨e, he, htake, hdrop⟩ := hv
  have he_len := InfiniteWord.length_eq_of_mem_oneSidedLanguageOfLength he
  have hlast : v.1[n - 1]'(by omega) = e[n]'(by omega) := by
    simp_rw [← hdrop, List.getElem_drop]; congr 1; omega
  have happ : u.1 ++ [v.1[n - 1]'(by omega)] = e := by
    rw [hlast, ← htake, take_append_getElem_self he_len]
  exact ⟨happ ▸ he, (congrArg (List.drop 1) happ).trans hdrop⟩

private lemma inNeighbor_edge_eq {w : ℕ → α} {n : ℕ} (hn : 1 ≤ n)
    {u v : InfiniteWord.oneSidedLanguageOfLength w n} (hu : (rauzyDigraph w n).Adj u v) :
    have hu_len : u.1.length = n := InfiniteWord.length_eq_of_mem_oneSidedLanguageOfLength u.2
    u.1[0]'(by omega) :: v.1 ∈ InfiniteWord.oneSidedLanguageOfLength w (n + 1) ∧
      (u.1[0]'(by omega) :: v.1).take n = u.1 := by
  have hu_len := InfiniteWord.length_eq_of_mem_oneSidedLanguageOfLength u.2
  rw [rauzyDigraph_adj] at hu; obtain ⟨e, he, htake, hdrop⟩ := hu
  have he_len := InfiniteWord.length_eq_of_mem_oneSidedLanguageOfLength he
  have hfirst : u.1[0]'(by omega) = e[0]'(by omega) := by simp_rw [← htake, List.getElem_take]
  have hcons : u.1[0]'(by omega) :: v.1 = e := by
    rw [hfirst, ← hdrop, getElem_zero_cons_drop_one (by omega)]
  exact ⟨hcons ▸ he, (congrArg (List.take n) hcons).trans htake⟩

/-- Set of out-neighbors of vertex `u` in `rauzyDigraph w n`. -/
def rauzyOutNeighbors (w : ℕ → α) (n : ℕ) (u : InfiniteWord.oneSidedLanguageOfLength w n) :
    Set (InfiniteWord.oneSidedLanguageOfLength w n) := (rauzyDigraph w n).outNeighborSet u

/-- Definitional expansion of `rauzyOutNeighbors`. -/
theorem rauzyOutNeighbors_def (w : ℕ → α) (n : ℕ)
    (u : InfiniteWord.oneSidedLanguageOfLength w n) :
    rauzyOutNeighbors w n u = (rauzyDigraph w n).outNeighborSet u := by rfl

/-- Membership in `rauzyOutNeighbors w n u` is `(rauzyDigraph w n).Adj u v`. -/
@[simp] theorem mem_rauzyOutNeighbors_iff {w : ℕ → α} {n : ℕ}
    {u v : InfiniteWord.oneSidedLanguageOfLength w n} :
    v ∈ rauzyOutNeighbors w n u ↔ (rauzyDigraph w n).Adj u v := Iff.rfl

/-- Set of in-neighbors of vertex `v` in `rauzyDigraph w n`. -/
def rauzyInNeighbors (w : ℕ → α) (n : ℕ) (v : InfiniteWord.oneSidedLanguageOfLength w n) :
    Set (InfiniteWord.oneSidedLanguageOfLength w n) := (rauzyDigraph w n).inNeighborSet v

/-- Definitional expansion of `rauzyInNeighbors`. -/
theorem rauzyInNeighbors_def (w : ℕ → α) (n : ℕ)
    (v : InfiniteWord.oneSidedLanguageOfLength w n) :
    rauzyInNeighbors w n v = (rauzyDigraph w n).inNeighborSet v := by rfl

/-- Membership in `rauzyInNeighbors w n v` is `(rauzyDigraph w n).Adj u v`. -/
@[simp] theorem mem_rauzyInNeighbors_iff {w : ℕ → α} {n : ℕ}
    {u v : InfiniteWord.oneSidedLanguageOfLength w n} :
    u ∈ rauzyInNeighbors w n v ↔ (rauzyDigraph w n).Adj u v := Iff.rfl

/-- Edges in `L_{n+1}(w)` with source `u` correspond bijectively to `rightExtensions w u.1`. -/
def rauzyOutEdgesEquiv (w : ℕ → α) (n : ℕ) (u : InfiniteWord.oneSidedLanguageOfLength w n) :
    {e : InfiniteWord.oneSidedLanguageOfLength w (n + 1) // rauzySrc w n e = u} ≃
      rightExtensions w u.1 where
  toFun e :=
    have hlen := InfiniteWord.length_eq_of_mem_oneSidedLanguageOfLength e.1.2
    ⟨e.1.1[n]'(by omega), by
      have happ : u.1 ++ [e.1.1[n]'(by omega)] = e.1.1 := by
        rw [← (by rw [← val_rauzySrc w n e.1, e.2] : e.1.1.take n = u.1),
          take_append_getElem_self hlen]
      rw [mem_rightExtensions_iff, happ, InfiniteWord.mem_oneSidedWordFactors_iff, hlen]
      exact e.1.2⟩
  invFun b :=
    have hu_len := InfiniteWord.length_eq_of_mem_oneSidedLanguageOfLength u.2
    ⟨⟨u.1 ++ [b.1], mem_oneSidedLanguageOfLength_iff_factors.mpr
        ⟨mem_rightExtensions_iff.mp b.2, by simp [hu_len]⟩⟩,
      Subtype.ext (by simp [val_rauzySrc, hu_len])⟩
  left_inv e := Subtype.ext <| Subtype.ext <| by
    dsimp only; have hlen := InfiniteWord.length_eq_of_mem_oneSidedLanguageOfLength e.1.2
    rw [← (by rw [← val_rauzySrc w n e.1, e.2] : e.1.1.take n = u.1),
      take_append_getElem_self hlen]
  right_inv b := Subtype.ext <| by
    have hu_len := InfiniteWord.length_eq_of_mem_oneSidedLanguageOfLength u.2; simp [hu_len]

/-- Edges in `L_{n+1}(w)` with target `v` correspond bijectively to `leftExtensions w v.1`. -/
def rauzyInEdgesEquiv (w : ℕ → α) (n : ℕ) (v : InfiniteWord.oneSidedLanguageOfLength w n) :
    {e : InfiniteWord.oneSidedLanguageOfLength w (n + 1) // rauzyTgt w n e = v} ≃
      leftExtensions w v.1 where
  toFun e :=
    have hlen := InfiniteWord.length_eq_of_mem_oneSidedLanguageOfLength e.1.2
    ⟨e.1.1[0]'(by omega), by
      have hcons : e.1.1[0]'(by omega) :: v.1 = e.1.1 := by
        rw [← (by rw [← val_rauzyTgt w n e.1, e.2] : e.1.1.drop 1 = v.1),
          getElem_zero_cons_drop_one (by omega)]
      rw [mem_leftExtensions_iff, hcons, InfiniteWord.mem_oneSidedWordFactors_iff, hlen]
      exact e.1.2⟩
  invFun a :=
    have hv_len := InfiniteWord.length_eq_of_mem_oneSidedLanguageOfLength v.2
    ⟨⟨a.1 :: v.1, mem_oneSidedLanguageOfLength_iff_factors.mpr
        ⟨mem_leftExtensions_iff.mp a.2, by simp [hv_len]⟩⟩,
      Subtype.ext (by rw [val_rauzyTgt]; rfl)⟩
  left_inv e := Subtype.ext <| Subtype.ext <| by
    dsimp only; have hlen := InfiniteWord.length_eq_of_mem_oneSidedLanguageOfLength e.1.2
    rw [← (by rw [← val_rauzyTgt w n e.1, e.2] : e.1.1.drop 1 = v.1),
      getElem_zero_cons_drop_one (by omega)]
  right_inv _ := Subtype.ext rfl

/-- For `1 ≤ n`, out-neighbors of `u` in `rauzyDigraph w n` correspond bijectively to
`rightExtensions w u.1`. -/
def rauzyOutNeighborsEquiv (w : ℕ → α) {n : ℕ} (hn : 1 ≤ n)
    (u : InfiniteWord.oneSidedLanguageOfLength w n) :
    rauzyOutNeighbors w n u ≃ rightExtensions w u.1 where
  toFun v :=
    have hv_len := InfiniteWord.length_eq_of_mem_oneSidedLanguageOfLength v.1.2
    ⟨v.1.1[n - 1]'(by omega), mem_rightExtensions_iff.mpr
      (mem_oneSidedLanguageOfLength_iff_factors.mp
        (outNeighbor_edge_eq hn (mem_rauzyOutNeighbors_iff.mp v.2)).1).1⟩
  invFun b :=
    have hu_len := InfiniteWord.length_eq_of_mem_oneSidedLanguageOfLength u.2
    have hb_mem : u.1 ++ [b.1] ∈ InfiniteWord.oneSidedLanguageOfLength w (n + 1) :=
      mem_oneSidedLanguageOfLength_iff_factors.mpr
        ⟨mem_rightExtensions_iff.mp b.2, by simp [hu_len]⟩
    ⟨rauzyTgt w n ⟨u.1 ++ [b.1], hb_mem⟩, by
      rw [mem_rauzyOutNeighbors_iff, rauzyDigraph_adj]
      exact ⟨u.1 ++ [b.1], hb_mem, by simp [hu_len], (val_rauzyTgt w n ⟨_, hb_mem⟩).symm⟩⟩
  left_inv v := Subtype.ext <| Subtype.ext <|
    (val_rauzyTgt w n _).trans (outNeighbor_edge_eq hn (mem_rauzyOutNeighbors_iff.mp v.2)).2
  right_inv b := Subtype.ext <| by
    have hu_len := InfiniteWord.length_eq_of_mem_oneSidedLanguageOfLength u.2
    simp only [val_rauzyTgt, List.getElem_drop]
    rw [List.getElem_append_right (by omega : u.1.length ≤ 1 + (n - 1))]
    simp [hu_len, show 1 + (n - 1) - n = 0 by omega]

/-- For `1 ≤ n`, in-neighbors of `v` in `rauzyDigraph w n` correspond bijectively to
`leftExtensions w v.1`. -/
def rauzyInNeighborsEquiv (w : ℕ → α) {n : ℕ} (hn : 1 ≤ n)
    (v : InfiniteWord.oneSidedLanguageOfLength w n) :
    rauzyInNeighbors w n v ≃ leftExtensions w v.1 where
  toFun u :=
    have hu_len := InfiniteWord.length_eq_of_mem_oneSidedLanguageOfLength u.1.2
    ⟨u.1.1[0]'(by omega), mem_leftExtensions_iff.mpr (mem_oneSidedLanguageOfLength_iff_factors.mp
      (inNeighbor_edge_eq hn (mem_rauzyInNeighbors_iff.mp u.2)).1).1⟩
  invFun a :=
    have hv_len := InfiniteWord.length_eq_of_mem_oneSidedLanguageOfLength v.2
    have ha_mem : a.1 :: v.1 ∈ InfiniteWord.oneSidedLanguageOfLength w (n + 1) :=
      mem_oneSidedLanguageOfLength_iff_factors.mpr ⟨mem_leftExtensions_iff.mp a.2, by simp [hv_len]⟩
    ⟨rauzySrc w n ⟨a.1 :: v.1, ha_mem⟩, by
      rw [mem_rauzyInNeighbors_iff, rauzyDigraph_adj]
      exact ⟨a.1 :: v.1, ha_mem, (val_rauzySrc w n ⟨_, ha_mem⟩).symm, rfl⟩⟩
  left_inv u := Subtype.ext <| Subtype.ext <|
    (val_rauzySrc w n _).trans (inNeighbor_edge_eq hn (mem_rauzyInNeighbors_iff.mp u.2)).2
  right_inv _ := Subtype.ext <| by simp [val_rauzySrc]

/-- Number of edges in `L_{n+1}(w)` leaving `u` equals `|R_w(u.1)|` (for all `w`, `n`). -/
theorem ncard_rauzySrc_fiber_eq (w : ℕ → α) (n : ℕ)
    (u : InfiniteWord.oneSidedLanguageOfLength w n) :
    {e : InfiniteWord.oneSidedLanguageOfLength w (n + 1) | rauzySrc w n e = u}.ncard =
      (rightExtensions w u.1).ncard :=
  by rw [Set.ncard_def, Set.ncard_def]; exact Nat.card_congr (rauzyOutEdgesEquiv w n u)

/-- Number of edges in `L_{n+1}(w)` entering `v` equals `|L_w(v.1)|` (for all `w`, `n`). -/
theorem ncard_rauzyTgt_fiber_eq (w : ℕ → α) (n : ℕ)
    (v : InfiniteWord.oneSidedLanguageOfLength w n) :
    {e : InfiniteWord.oneSidedLanguageOfLength w (n + 1) | rauzyTgt w n e = v}.ncard =
      (leftExtensions w v.1).ncard :=
  by rw [Set.ncard_def, Set.ncard_def]; exact Nat.card_congr (rauzyInEdgesEquiv w n v)

/-- For `1 ≤ n`, the out-neighbor count of `u` in `rauzyDigraph w n` equals `|R_w(u.1)|`. -/
theorem ncard_outNeighborSet_rauzyDigraph_eq (w : ℕ → α) {n : ℕ} (hn : 1 ≤ n)
    (u : InfiniteWord.oneSidedLanguageOfLength w n) :
    {v | (rauzyDigraph w n).Adj u v}.ncard = (rightExtensions w u.1).ncard :=
  by rw [Set.ncard_def, Set.ncard_def]; exact Nat.card_congr (rauzyOutNeighborsEquiv w hn u)

/-- For `1 ≤ n`, the in-neighbor count of `v` in `rauzyDigraph w n` equals `|L_w(v.1)|`. -/
theorem ncard_inNeighborSet_rauzyDigraph_eq (w : ℕ → α) {n : ℕ} (hn : 1 ≤ n)
    (v : InfiniteWord.oneSidedLanguageOfLength w n) :
    {u | (rauzyDigraph w n).Adj u v}.ncard = (leftExtensions w v.1).ncard :=
  by rw [Set.ncard_def, Set.ncard_def]; exact Nat.card_congr (rauzyInNeighborsEquiv w hn v)

private lemma ncard_ext_eq_ite {P : Prop} {E : Set α} (hne : E.Nonempty) [Finite α]
    (hle : E.ncard ≤ 2) (hiff : P ↔ 2 ≤ E.ncard) :
    E.ncard = (by classical exact if P then 2 else 1) := by
  classical
  have hpos : 1 ≤ E.ncard := Nat.succ_le_of_lt ((Set.ncard_pos (Set.toFinite _)).mpr hne)
  split_ifs with hp
  · have := hiff.mp hp; omega
  · have : ¬ 2 ≤ E.ncard := fun h ↦ hp (hiff.mpr h); omega

private lemma ncard_rightExtensions_eq_ite [Finite α] {w : ℕ → α} (hw : IsDAry 2 w) {n : ℕ}
    (u : InfiniteWord.oneSidedLanguageOfLength w n) :
    (rightExtensions w u.1).ncard =
      (by classical exact if IsRightSpecial w u.1 then 2 else 1) :=
  have hu := (mem_oneSidedLanguageOfLength_iff_factors.mp u.2).1
  ncard_ext_eq_ite (rightExtensions_nonempty w hu)
    ((Set.ncard_le_ncard (rightExtensions_subset_usedLetters w u.1) (Set.toFinite _)).trans
      ((ncard_usedLetters_eq_complexity_one w).trans_le (isDAry_iff.mp hw).le))
    (isRightSpecial_iff_two_le_ncard.trans (and_iff_right hu))

private lemma ncard_leftExtensions_eq_ite [Finite α] {w : ℕ → α}
    (hr : InfiniteWord.IsRecurrentOneSided w) (hw : IsDAry 2 w) {n : ℕ}
    (v : InfiniteWord.oneSidedLanguageOfLength w n) :
    (leftExtensions w v.1).ncard =
      (by classical exact if IsLeftSpecial w v.1 then 2 else 1) :=
  have hv := (mem_oneSidedLanguageOfLength_iff_factors.mp v.2).1
  ncard_ext_eq_ite (leftExtensions_nonempty_of_recurrent hr hv)
    ((Set.ncard_le_ncard (leftExtensions_subset_usedLetters w v.1) (Set.toFinite _)).trans
      ((ncard_usedLetters_eq_complexity_one w).trans_le (isDAry_iff.mp hw).le))
    (isLeftSpecial_iff_two_le_ncard.trans (and_iff_right hv))

/-- Out-degree of `u` in `rauzyDigraph w n` (`1 ≤ n`, binary `w`) is `2` iff right-special. -/
theorem ncard_outNeighborSet_rauzyDigraph_of_isDAry [Finite α] {w : ℕ → α} (hw : IsDAry 2 w)
    {n : ℕ} (hn : 1 ≤ n) (u : InfiniteWord.oneSidedLanguageOfLength w n) :
    {v | (rauzyDigraph w n).Adj u v}.ncard =
      (by classical exact if IsRightSpecial w u.1 then 2 else 1) :=
  (ncard_outNeighborSet_rauzyDigraph_eq w hn u).trans (ncard_rightExtensions_eq_ite hw u)

/-- In-degree of `v` in `rauzyDigraph w n` (`1 ≤ n`, recurrent binary `w`) is `2` iff
left-special. -/
theorem ncard_inNeighborSet_rauzyDigraph_of_isDAry [Finite α] {w : ℕ → α}
    (hr : InfiniteWord.IsRecurrentOneSided w) (hw : IsDAry 2 w) {n : ℕ} (hn : 1 ≤ n)
    (v : InfiniteWord.oneSidedLanguageOfLength w n) :
    {u | (rauzyDigraph w n).Adj u v}.ncard =
      (by classical exact if IsLeftSpecial w v.1 then 2 else 1) :=
  (ncard_inNeighborSet_rauzyDigraph_eq w hn v).trans (ncard_leftExtensions_eq_ite hr hw v)

/-- `Digraph.outDegree` version of `ncard_outNeighborSet_rauzyDigraph_of_isDAry`. -/
theorem outDegree_rauzyDigraph_of_isDAry [Finite α] {w : ℕ → α} (hw : IsDAry 2 w)
    {n : ℕ} (hn : 1 ≤ n) [Fintype (InfiniteWord.oneSidedLanguageOfLength w n)]
    (u : InfiniteWord.oneSidedLanguageOfLength w n) :
    (rauzyDigraph w n).outDegree u =
      (by classical exact if IsRightSpecial w u.1 then 2 else 1) := by
  rw [Digraph.outDegree_eq_ncard, Digraph.outNeighborSet_def]
  exact ncard_outNeighborSet_rauzyDigraph_of_isDAry hw hn u

/-- `Digraph.inDegree` version of `ncard_inNeighborSet_rauzyDigraph_of_isDAry`. -/
theorem inDegree_rauzyDigraph_of_isDAry [Finite α] {w : ℕ → α}
    (hr : InfiniteWord.IsRecurrentOneSided w) (hw : IsDAry 2 w) {n : ℕ} (hn : 1 ≤ n)
    [Fintype (InfiniteWord.oneSidedLanguageOfLength w n)]
    (v : InfiniteWord.oneSidedLanguageOfLength w n) :
    (rauzyDigraph w n).inDegree v =
      (by classical exact if IsLeftSpecial w v.1 then 2 else 1) := by
  rw [Digraph.inDegree_eq_ncard, Digraph.inNeighborSet_def]
  exact ncard_inNeighborSet_rauzyDigraph_of_isDAry hr hw hn v

end RauzyNeighbors

/-! ### 2. General Sturmian Rauzy Graph Shape (Exercise L1566–1570 Part 3) -/

section SturmianShape

variable {α : Type*}

/-- Every Sturmian word has a unique right-special vertex in `L_n(w)`. -/
theorem sturmian_existsUnique_rightSpecial_vertex [Finite α] {w : ℕ → α} (hw : IsSturmian w)
    (n : ℕ) : ∃! u : InfiniteWord.oneSidedLanguageOfLength w n, IsRightSpecial w u.1 :=
  let ⟨u₀, hu₀, huniq⟩ := hw.existsUnique_rightSpecial n
  ⟨⟨u₀, hu₀.1⟩, hu₀.2, fun u hu ↦ Subtype.ext (huniq u.1 ⟨u.2, hu⟩)⟩

/-- Every Sturmian word has a unique left-special vertex in `L_n(w)`. -/
theorem sturmian_existsUnique_leftSpecial_vertex [Finite α] {w : ℕ → α} (hw : IsSturmian w)
    (n : ℕ) : ∃! v : InfiniteWord.oneSidedLanguageOfLength w n, IsLeftSpecial w v.1 :=
  let ⟨v₀, hv₀, huniq⟩ := hw.existsUnique_leftSpecial n
  ⟨⟨v₀, hv₀.1⟩, hv₀.2, fun v hv ↦ Subtype.ext (huniq v.1 ⟨v.2, hv⟩)⟩

private lemma existsUnique_eq_two_of_eq_ite {ι : Type*} {P : ι → Prop} {d : ι → ℕ}
    (hP : ∃! x, P x) (hd : ∀ x, d x = (by classical exact if P x then 2 else 1)) :
    ∃! x, d x = 2 := by
  classical
  obtain ⟨x₀, hx₀, hx₀_uniq⟩ := hP
  refine ⟨x₀, by simp [hd x₀, hx₀], fun x hx ↦ hx₀_uniq x ?_⟩
  by_contra hnot; have hdx := hd x; simp only [hnot, ↓reduceIte] at hdx; omega

private lemma ncard_univ_sturmian {w : ℕ → α} (hw : IsSturmian w) (k : ℕ) :
    (Set.univ : Set (InfiniteWord.oneSidedLanguageOfLength w k)).ncard = k + 1 := by
  rw [Set.ncard_univ, Nat.card_coe_set_eq, ← InfiniteWord.oneSidedComplexity_def,
    isSturmian_iff.mp hw k]

/-- Exercise (Ch. 3 §1.1, part 3, `n ≥ 1` simple-digraph form): `rauzyDigraph w n` has `n + 1`
vertices, `n + 2` edges, is strongly connected, has a unique out-degree-`2` vertex (others `1`),
and has a unique in-degree-`2` vertex (others `1`). -/
theorem sturmian_rauzyDigraph_shape [Finite α] {w : ℕ → α} (hw : IsSturmian w) {n : ℕ}
    (hn : 1 ≤ n) :
    (Set.univ : Set (InfiniteWord.oneSidedLanguageOfLength w n)).ncard = n + 1 ∧
      (Set.univ : Set (InfiniteWord.oneSidedLanguageOfLength w (n + 1))).ncard = n + 2 ∧
      (rauzyDigraph w n).IsStronglyConnected ∧
      ((∃! u, {v | (rauzyDigraph w n).Adj u v}.ncard = 2) ∧
        ∀ u', {v | (rauzyDigraph w n).Adj u' v}.ncard =
          (by classical exact if IsRightSpecial w u'.1 then 2 else 1)) ∧
      ((∃! v, {u | (rauzyDigraph w n).Adj u v}.ncard = 2) ∧
        ∀ v', {u | (rauzyDigraph w n).Adj u v'}.ncard =
          (by classical exact if IsLeftSpecial w v'.1 then 2 else 1)) :=
  have hout := ncard_outNeighborSet_rauzyDigraph_of_isDAry hw.isDAry_two hn
  have hin := ncard_inNeighborSet_rauzyDigraph_of_isDAry hw.isRecurrent hw.isDAry_two hn
  ⟨ncard_univ_sturmian hw n, ncard_univ_sturmian hw (n + 1),
    (forall_isStronglyConnected_rauzyDigraph_iff_isRecurrent w).mpr hw.isRecurrent n,
    ⟨existsUnique_eq_two_of_eq_ite (sturmian_existsUnique_rightSpecial_vertex hw n) hout, hout⟩,
    ⟨existsUnique_eq_two_of_eq_ite (sturmian_existsUnique_leftSpecial_vertex hw n) hin, hin⟩⟩

/-- Exercise (Ch. 3 §1.1, part 3, all `n : ℕ` edge-multigraph form): edge counting via
`rauzySrc` and `rauzyTgt` holds for every `n : ℕ` (including `n = 0`). -/
theorem sturmian_rauzyMultigraph_shape [Finite α] {w : ℕ → α} (hw : IsSturmian w) (n : ℕ) :
    (Set.univ : Set (InfiniteWord.oneSidedLanguageOfLength w n)).ncard = n + 1 ∧
      (Set.univ : Set (InfiniteWord.oneSidedLanguageOfLength w (n + 1))).ncard = n + 2 ∧
      (rauzyDigraph w n).IsStronglyConnected ∧
      ((∃! u, {e | rauzySrc w n e = u}.ncard = 2) ∧ ∀ u', {e | rauzySrc w n e = u'}.ncard =
        (by classical exact if IsRightSpecial w u'.1 then 2 else 1)) ∧
      ((∃! v, {e | rauzyTgt w n e = v}.ncard = 2) ∧ ∀ v', {e | rauzyTgt w n e = v'}.ncard =
        (by classical exact if IsLeftSpecial w v'.1 then 2 else 1)) :=
  have hout u' :=
    (ncard_rauzySrc_fiber_eq w n u').trans (ncard_rightExtensions_eq_ite hw.isDAry_two u')
  have hin v' := (ncard_rauzyTgt_fiber_eq w n v').trans
    (ncard_leftExtensions_eq_ite hw.isRecurrent hw.isDAry_two v')
  ⟨ncard_univ_sturmian hw n, ncard_univ_sturmian hw (n + 1),
    (forall_isStronglyConnected_rauzyDigraph_iff_isRecurrent w).mpr hw.isRecurrent n,
    ⟨existsUnique_eq_two_of_eq_ite (sturmian_existsUnique_rightSpecial_vertex hw n) hout, hout⟩,
    ⟨existsUnique_eq_two_of_eq_ite (sturmian_existsUnique_leftSpecial_vertex hw n) hin, hin⟩⟩

/-- Boundary case `n = 0`: `rauzyDigraph w 0 = ⊤` on `{[]}` (1 simple self-loop), whereas `L_1(w)`
has `2` parallel edges starting and ending at `[]`. -/
theorem sturmian_rauzyDigraph_zero {w : ℕ → α} (hw : IsSturmian w) :
    rauzyDigraph w 0 = ⊤ ∧
      ∀ u : InfiniteWord.oneSidedLanguageOfLength w 0,
        {v | (rauzyDigraph w 0).Adj u v}.ncard = 1 ∧
        {e : InfiniteWord.oneSidedLanguageOfLength w 1 | rauzySrc w 0 e = u}.ncard = 2 ∧
        {e : InfiniteWord.oneSidedLanguageOfLength w 1 | rauzyTgt w 0 e = u}.ncard = 2 := by
  have eq_nil (u : InfiniteWord.oneSidedLanguageOfLength w 0) : u.1 = [] := by
    have hu : u.1 ∈ ({[]} : Set (List α)) := InfiniteWord.oneSidedLanguageOfLength_zero w ▸ u.2
    exact Set.mem_singleton_iff.mp hu
  have huniv (u v : InfiniteWord.oneSidedLanguageOfLength w 0) : u = v :=
    Subtype.ext ((eq_nil u).trans (eq_nil v).symm)
  have htop : rauzyDigraph w 0 = ⊤ := by
    ext u v; simp only [rauzyDigraph_adj, Digraph.top_adj, iff_true]
    exact ⟨InfiniteWord.infSlice w 0 1, ⟨0, rfl⟩, by simp [eq_nil u], by simp [eq_nil v]⟩
  refine ⟨htop, fun u ↦ ⟨?_, ?_, ?_⟩⟩
  · have : {v | (rauzyDigraph w 0).Adj u v} = {u} := by ext v; simp [htop, huniv u v]
    rw [this, Set.ncard_singleton]
  · have : {e | rauzySrc w 0 e = u} = Set.univ := by ext e; simp [huniv (rauzySrc w 0 e) u]
    rw [this, ncard_univ_sturmian hw 1]
  · have : {e | rauzyTgt w 0 e = u} = Set.univ := by ext e; simp [huniv (rauzyTgt w 0 e) u]
    rw [this, ncard_univ_sturmian hw 1]

end SturmianShape

/-! ### 3. Fibonacci Word Length-4 Rauzy Graph (Exercise L1566–1570 Parts 1–2) -/

section FibonacciRauzyFour

private def fiboPrefix13 : List (Fin 2) := [0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 1]

private lemma fiboWord_eq_fiboPrefix13 {k : ℕ} (hk : k < 13) :
    fiboWord k = fiboPrefix13[k]'(by simpa [fiboPrefix13] using hk) := by
  have hlen : k < (List.fibonacciWordIter 5).length := by
    rw [List.length_fibonacciWordIter]; exact hk.trans_eq (by decide)
  rw [fiboWord_apply, List.fibonacciWord_eq_getElem hlen]
  have hget := congrArg (·[k]?) (by decide :
    (List.fibonacciWordIter 5).map (fun b : Bool ↦ if b then (1 : Fin 2) else 0) = fiboPrefix13)
  rw [List.getElem?_eq_getElem (by simpa using hlen), List.getElem?_eq_getElem
    (by simpa [fiboPrefix13] using hk), List.getElem_map, Option.some.injEq] at hget
  exact hget

private lemma fiboMem (i : ℕ) {n : ℕ} {l : List (Fin 2)}
    (hl : i + n ≤ 13 ∧ (fiboPrefix13.drop i).take n = l) :
    l ∈ InfiniteWord.oneSidedLanguageOfLength fiboWord n := by
  refine ⟨i, (List.ext_getElem (by simp [fiboPrefix13]; omega) fun j hj _ ↦ ?_).trans hl.2⟩
  rw [InfiniteWord.length_infSlice] at hj
  rw [InfiniteWord.getElem_infSlice, fiboWord_eq_fiboPrefix13 (by omega),
    List.getElem_take, List.getElem_drop]

private lemma fiboWord_lang_eq_of_subset {n : ℕ} {S : Set (List (Fin 2))}
    (hsub : S ⊆ InfiniteWord.oneSidedLanguageOfLength fiboWord n) (hcard : S.ncard = n + 1) :
    InfiniteWord.oneSidedLanguageOfLength fiboWord n = S :=
  (Set.eq_of_subset_of_ncard_le hsub (by
    rw [← InfiniteWord.oneSidedComplexity_def, isSturmian_iff.mp fiboWord_isSturmian n, hcard])
    (InfiniteWord.oneSidedLanguageOfLength_finite fiboWord n)).symm

/-- Length-4 factors of `fiboWord`: `{0010, 0100, 0101, 1001, 1010}`. -/
theorem oneSidedLanguageOfLength_fiboWord_four :
    InfiniteWord.oneSidedLanguageOfLength fiboWord 4 =
      {[0, 0, 1, 0], [0, 1, 0, 0], [0, 1, 0, 1], [1, 0, 0, 1], [1, 0, 1, 0]} := by
  refine fiboWord_lang_eq_of_subset (fun u hu ↦ ?_)
    (by repeat rw [Set.ncard_insert_of_notMem (by decide)]; simp [Set.ncard_singleton])
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl
  exacts [fiboMem 2 (by decide), fiboMem 0 (by decide), fiboMem 3 (by decide),
    fiboMem 1 (by decide), fiboMem 4 (by decide)]

/-- Length-5 factors of `fiboWord`: `{00100, 00101, 01001, 01010, 10010, 10100}`. -/
theorem oneSidedLanguageOfLength_fiboWord_five :
    InfiniteWord.oneSidedLanguageOfLength fiboWord 5 =
      {[0, 0, 1, 0, 0], [0, 0, 1, 0, 1], [0, 1, 0, 0, 1],
        [0, 1, 0, 1, 0], [1, 0, 0, 1, 0], [1, 0, 1, 0, 0]} := by
  refine fiboWord_lang_eq_of_subset (fun u hu ↦ ?_)
    (by repeat rw [Set.ncard_insert_of_notMem (by decide)]; simp [Set.ncard_singleton])
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [fiboMem 7 (by decide), fiboMem 2 (by decide), fiboMem 0 (by decide),
    fiboMem 3 (by decide), fiboMem 1 (by decide), fiboMem 4 (by decide)]

private lemma mem_fibo4 {u : List (Fin 2)} :
    u ∈ InfiniteWord.oneSidedLanguageOfLength fiboWord 4 ↔
      u = [0, 0, 1, 0] ∨ u = [0, 1, 0, 0] ∨ u = [0, 1, 0, 1] ∨
        u = [1, 0, 0, 1] ∨ u = [1, 0, 1, 0] := by rw [oneSidedLanguageOfLength_fiboWord_four]; simp

private lemma mem_fibo5 {e : List (Fin 2)} :
    e ∈ InfiniteWord.oneSidedLanguageOfLength fiboWord 5 ↔
      e = [0, 0, 1, 0, 0] ∨ e = [0, 0, 1, 0, 1] ∨ e = [0, 1, 0, 0, 1] ∨
        e = [0, 1, 0, 1, 0] ∨ e = [1, 0, 0, 1, 0] ∨
          e = [1, 0, 1, 0, 0] := by rw [oneSidedLanguageOfLength_fiboWord_five]; simp

private lemma factor_fibo5 {e : List (Fin 2)} (he : e ∈ InfiniteWord.oneSidedWordFactors fiboWord)
    (hlen : e.length = 5) :
    e = [0, 0, 1, 0, 0] ∨ e = [0, 0, 1, 0, 1] ∨ e = [0, 1, 0, 0, 1] ∨
      e = [0, 1, 0, 1, 0] ∨ e = [1, 0, 0, 1, 0] ∨ e = [1, 0, 1, 0, 0] :=
  mem_fibo5.mp (mem_oneSidedLanguageOfLength_iff_factors.mpr ⟨he, hlen⟩)

/-- Directed edges of the length-4 Rauzy graph of `fiboWord`. -/
theorem rauzyDigraph_fiboWord_four_adj
    (u v : InfiniteWord.oneSidedLanguageOfLength fiboWord 4) :
    (rauzyDigraph fiboWord 4).Adj u v ↔
      (u.1 = [0, 0, 1, 0] ∧ v.1 = [0, 1, 0, 0]) ∨ (u.1 = [0, 0, 1, 0] ∧ v.1 = [0, 1, 0, 1]) ∨
      (u.1 = [0, 1, 0, 0] ∧ v.1 = [1, 0, 0, 1]) ∨ (u.1 = [0, 1, 0, 1] ∧ v.1 = [1, 0, 1, 0]) ∨
      (u.1 = [1, 0, 0, 1] ∧ v.1 = [0, 0, 1, 0]) ∨ (u.1 = [1, 0, 1, 0] ∧ v.1 = [0, 1, 0, 0]) := by
  rw [rauzyDigraph_adj, show (4 : ℕ) + 1 = 5 from rfl, oneSidedLanguageOfLength_fiboWord_five]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨e, rfl | rfl | rfl | rfl | rfl | rfl, h1, h2⟩ <;> simp_all
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) <;>
      exact ⟨u.1 ++ [v.1.getLast!], by simp [h1, h2], by simp [h1, h2], by simp [h1, h2]⟩

/-- Lexicographic enumeration `0 ↦ 0010, ..., 4 ↦ 1010` of `L_4(fiboWord)`. -/
def fiboWordFourVertEquiv : Fin 5 ≃ InfiniteWord.oneSidedLanguageOfLength fiboWord 4 where
  toFun
    | 0 => ⟨[0, 0, 1, 0], mem_fibo4.mpr (by decide)⟩
    | 1 => ⟨[0, 1, 0, 0], mem_fibo4.mpr (by decide)⟩
    | 2 => ⟨[0, 1, 0, 1], mem_fibo4.mpr (by decide)⟩
    | 3 => ⟨[1, 0, 0, 1], mem_fibo4.mpr (by decide)⟩
    | 4 => ⟨[1, 0, 1, 0], mem_fibo4.mpr (by decide)⟩
  invFun u := match u.1 with
    | [0, 0, 1, 0] => 0 | [0, 1, 0, 0] => 1 | [0, 1, 0, 1] => 2 | [1, 0, 0, 1] => 3 | _ => 4
  left_inv i := by fin_cases i <;> rfl
  right_inv u := by
    rcases mem_fibo4.mp u.2 with h | h | h | h | h <;> exact Subtype.ext (by simp [h])

/-- Lexicographic enumeration `0 ↦ 00100, ..., 5 ↦ 10100` of `L_5(fiboWord)`. -/
def fiboWordFourEdgeEquiv : Fin 6 ≃ InfiniteWord.oneSidedLanguageOfLength fiboWord 5 where
  toFun
    | 0 => ⟨[0, 0, 1, 0, 0], mem_fibo5.mpr (by decide)⟩
    | 1 => ⟨[0, 0, 1, 0, 1], mem_fibo5.mpr (by decide)⟩
    | 2 => ⟨[0, 1, 0, 0, 1], mem_fibo5.mpr (by decide)⟩
    | 3 => ⟨[0, 1, 0, 1, 0], mem_fibo5.mpr (by decide)⟩
    | 4 => ⟨[1, 0, 0, 1, 0], mem_fibo5.mpr (by decide)⟩
    | 5 => ⟨[1, 0, 1, 0, 0], mem_fibo5.mpr (by decide)⟩
  invFun e := match e.1 with
    | [0, 0, 1, 0, 0] => 0 | [0, 0, 1, 0, 1] => 1 | [0, 1, 0, 0, 1] => 2
    | [0, 1, 0, 1, 0] => 3 | [1, 0, 0, 1, 0] => 4 | _ => 5
  left_inv j := by fin_cases j <;> rfl
  right_inv e := by
    rcases mem_fibo5.mp e.2 with h | h | h | h | h | h <;> exact Subtype.ext (by simp [h])

/-- Unique right-special factor of length `4` in `fiboWord`: `u = [0, 0, 1, 0]`. -/
theorem isRightSpecial_fiboWord_four_iff {u : List (Fin 2)} :
    (u.length = 4 ∧ IsRightSpecial fiboWord u) ↔ u = [0, 0, 1, 0] := by
  constructor
  · rintro ⟨hlen, hrs⟩; obtain ⟨h0, h1⟩ := isRightSpecial_fin2_iff.mp hrs
    have huL := mem_fibo4.mp
      (mem_oneSidedLanguageOfLength_iff_factors.mpr ⟨(isRightSpecial_iff.mp hrs).1, hlen⟩)
    have h0L := factor_fibo5 h0 (by simp [hlen]); have h1L := factor_fibo5 h1 (by simp [hlen])
    rcases huL with rfl | rfl | rfl | rfl | rfl <;>
      first | rfl | exact absurd h0L (by decide) | exact absurd h1L (by decide)
  · rintro rfl; refine ⟨rfl, isRightSpecial_fin2_iff.mpr ⟨?_, ?_⟩⟩ <;>
      exact (mem_oneSidedLanguageOfLength_iff_factors (n := 5).mp (mem_fibo5.mpr (by decide))).1

/-- Unique left-special factor of length `4` in `fiboWord`: `v = [0, 1, 0, 0]`. -/
theorem isLeftSpecial_fiboWord_four_iff {v : List (Fin 2)} :
    (v.length = 4 ∧ IsLeftSpecial fiboWord v) ↔ v = [0, 1, 0, 0] := by
  constructor
  · rintro ⟨hlen, hls⟩; obtain ⟨h0, h1⟩ := isLeftSpecial_fin2_iff.mp hls
    have hvL := mem_fibo4.mp
      (mem_oneSidedLanguageOfLength_iff_factors.mpr ⟨(isLeftSpecial_iff.mp hls).1, hlen⟩)
    have h0L := factor_fibo5 h0 (by simp [hlen]); have h1L := factor_fibo5 h1 (by simp [hlen])
    rcases hvL with rfl | rfl | rfl | rfl | rfl <;>
      first | rfl | exact absurd h0L (by decide) | exact absurd h1L (by decide)
  · rintro rfl; refine ⟨rfl, isLeftSpecial_fin2_iff.mpr ⟨?_, ?_⟩⟩ <;>
      exact (mem_oneSidedLanguageOfLength_iff_factors (n := 5).mp (mem_fibo5.mpr (by decide))).1

/-- Exact out-degree formula for vertices of the length-`4` Fibonacci Rauzy graph. -/
theorem ncard_outNeighborSet_fiboWord_four_eq
    (u : InfiniteWord.oneSidedLanguageOfLength fiboWord 4) :
    {v | (rauzyDigraph fiboWord 4).Adj u v}.ncard = if u.1 = [0, 0, 1, 0] then 2 else 1 := by
  rw [ncard_outNeighborSet_rauzyDigraph_of_isDAry fiboWord_isSturmian.isDAry_two (by decide)]
  have hu_len := InfiniteWord.length_eq_of_mem_oneSidedLanguageOfLength u.2
  split_ifs with hrs heq heq
  exacts [rfl, absurd (isRightSpecial_fiboWord_four_iff.mp ⟨hu_len, hrs⟩) heq,
    absurd (isRightSpecial_fiboWord_four_iff.mpr heq).2 hrs, rfl]

/-- Exact in-degree formula for vertices of the length-`4` Fibonacci Rauzy graph. -/
theorem ncard_inNeighborSet_fiboWord_four_eq
    (v : InfiniteWord.oneSidedLanguageOfLength fiboWord 4) :
    {u | (rauzyDigraph fiboWord 4).Adj u v}.ncard = if v.1 = [0, 1, 0, 0] then 2 else 1 := by
  rw [ncard_inNeighborSet_rauzyDigraph_of_isDAry fiboWord_isSturmian.isRecurrent
    fiboWord_isSturmian.isDAry_two (by decide)]
  have hv_len := InfiniteWord.length_eq_of_mem_oneSidedLanguageOfLength v.2
  split_ifs with hls heq heq
  exacts [rfl, absurd (isLeftSpecial_fiboWord_four_iff.mp ⟨hv_len, hls⟩) heq,
    absurd (isLeftSpecial_fiboWord_four_iff.mpr heq).2 hls, rfl]

/-- Exercise (Ch. 3 §1.1, part 2): out-degree is `2` in `G_fibo(4)` iff `u.1 = [0, 0, 1, 0]`. -/
theorem ncard_outNeighborSet_fiboWord_four_eq_two_iff
    (u : InfiniteWord.oneSidedLanguageOfLength fiboWord 4) :
    {v | (rauzyDigraph fiboWord 4).Adj u v}.ncard = 2 ↔ u.1 = [0, 0, 1, 0] := by
  rw [ncard_outNeighborSet_fiboWord_four_eq u]; split_ifs with heq <;> simp [heq]

/-- Exercise (Ch. 3 §1.1, part 2): in-degree is `2` in `G_fibo(4)` iff `v.1 = [0, 1, 0, 0]`. -/
theorem ncard_inNeighborSet_fiboWord_four_eq_two_iff
    (v : InfiniteWord.oneSidedLanguageOfLength fiboWord 4) :
    {u | (rauzyDigraph fiboWord 4).Adj u v}.ncard = 2 ↔ v.1 = [0, 1, 0, 0] := by
  rw [ncard_inNeighborSet_fiboWord_four_eq v]; split_ifs with heq <;> simp [heq]

/-- The length-`4` Rauzy graph of `fiboWord` is strongly connected. -/
theorem isStronglyConnected_rauzyDigraph_fiboWord_four :
    (rauzyDigraph fiboWord 4).IsStronglyConnected :=
  (sturmian_rauzyDigraph_shape fiboWord_isSturmian (by decide)).2.2.1

end FibonacciRauzyFour

end Papers.arxiv_2603_07816
