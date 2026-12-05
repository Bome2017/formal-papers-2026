module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gregory Morse, Tamás Kozsik, "Fully Dynamic
   Breadth First Search and Spanning Trees in Directed Graphs", arXiv:2604.12370,
   https://arxiv.org/abs/2604.12370. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_12370.Defs

import Mathlib.Data.List.Nodup

/-!
# Dynamic BFS State and Invariants I1–I3

Formalizes the maintained five-component dynamic BFS data structure and invariants **I1**, **I2**,
and **I3** from Section 1.2 (`subsec:bfs-incremental`, lines 301–329) of Gregory Morse and
Tamás Kozsik, *Fully Dynamic Breadth First Search and Spanning Trees in Directed Graphs*
(`arXiv:2604.12370`).

## Main definitions

* `Papers.arxiv_2604_12370.BFSState`: the maintained state `(pred, level, succ, bfsInt,
  bfsRevInt, bfsLevel)` (0-indexed version of the paper's 1-indexed arrays).
* `Papers.arxiv_2604_12370.InvI1`, `InvI2`, `InvI3`, `ValidBFSState`: the depth-parent rule
  (**I1**), contiguous level blocks (**I2**), parent-index tie-breaking order (**I3**), and full
  consistency invariant.

## Main results

* `Papers.arxiv_2604_12370.ValidBFSState.level_eq_some_iff_dist`: `S.level` matches exact
  shortest-path distances in `G`.
* `Papers.arxiv_2604_12370.ValidBFSState.isBFSTree`: `S.treeDigraph` is a valid BFST of `G`.
* `Papers.arxiv_2604_12370.ValidBFSState.isBFSOrdering`: `S.bfsRevInt` is a valid
  Corneil--Krueger BFS ordering of `G`.
* `Papers.arxiv_2604_12370.ValidBFSState.succ_contiguous`: every vertex's tree children occupy a
  contiguous block in `S.bfsRevInt` (the basis of Algorithm 1's fast path).
* `Papers.arxiv_2604_12370.ValidBFSState.addEdge_noop` and `delEdge_noop`: correctness of the
  constant-time early-return guards of Algorithms 1 and 2.
-/

public section

namespace Papers.arxiv_2604_12370

universe u

section StateStructure

variable {V : Type u}

/-- The five-component maintained dynamic BFS state (`main.tex` §1.2, lines 303–311):
1. `pred`: BFST parent (`none` for root and unreachable vertices),
2. `level`: vertex depth (`some 0` at root, `none` if unreachable),
3. `succ`: ordered list of BFST tree children (`succ r` is `root_succ`),
4. `bfsInt` / `bfsRevInt`: global 0-based BFS numbering and its inverse array,
5. `bfsLevel`: inclusive end index of each level `ℓ` in `bfsRevInt`. -/
@[ext]
structure BFSState (V : Type u) where
  /-- BFST parent map (`none` at root and unreachable vertices). -/
  pred : V → Option V
  /-- Depth map (`some 0` at root, `none` for unreachable vertices). -/
  level : V → Option ℕ
  /-- Ordered list of BFST tree children for each vertex. -/
  succ : V → List V
  /-- Global 0-based BFS index of each reachable vertex. -/
  bfsInt : V → Option ℕ
  /-- Inverse BFS numbering array listing reachable vertices in BFS order. -/
  bfsRevInt : List V
  /-- `bfsLevel[ℓ]` is the inclusive last 0-based index of level `ℓ` in `bfsRevInt`. -/
  bfsLevel : List ℕ

/-- The underlying directed tree `T = (V_T, P)` encoded by `S.pred`. -/
def BFSState.treeDigraph (S : BFSState V) : Digraph V where
  Adj u v := S.pred v = some u

/-- Adjacency characterization of `S.treeDigraph`. -/
@[simp]
theorem BFSState.treeDigraph_adj (S : BFSState V) (u v : V) :
    S.treeDigraph.Adj u v ↔ S.pred v = some u :=
  Iff.rfl

/-- Start index (0-based, inclusive) of level `ℓ` in `S.bfsRevInt`. -/
def BFSState.levelStart (S : BFSState V) (ℓ : ℕ) : ℕ :=
  match ℓ with
  | 0 => 0
  | l + 1 => S.bfsLevel.getD l 0 + 1

/-- `levelStart 0 = 0`. -/
@[simp]
theorem BFSState.levelStart_zero (S : BFSState V) : S.levelStart 0 = 0 := by rfl

/-- `levelStart (l + 1) = S.bfsLevel.getD l 0 + 1`. -/
@[simp]
theorem BFSState.levelStart_succ (S : BFSState V) (l : ℕ) :
    S.levelStart (l + 1) = S.bfsLevel.getD l 0 + 1 := by rfl

/-- End index (0-based, inclusive) of level `ℓ` in `S.bfsRevInt`. -/
def BFSState.levelEnd (S : BFSState V) (ℓ : ℕ) : ℕ :=
  S.bfsLevel.getD ℓ 0

/-- `levelEnd ℓ = S.bfsLevel.getD ℓ 0`. -/
@[simp]
theorem BFSState.levelEnd_eq (S : BFSState V) (ℓ : ℕ) :
    S.levelEnd ℓ = S.bfsLevel.getD ℓ 0 := by rfl

/-- **Invariant I1** (*Depth-parent rule*, `main.tex` §1.2, lines 319–320):
the root has depth `0` and no parent, every other reachable vertex has a tree parent in `G` at
depth one less, and unreachable vertices have no parent. -/
structure InvI1 (G : Digraph V) (r : V) (S : BFSState V) : Prop where
  /-- The root sits at level `0`. -/
  level_root : S.level r = some 0
  /-- The root has no parent. -/
  pred_root : S.pred r = none
  /-- Every parent link is a graph edge increasing depth by `1`. -/
  pred_spec : ∀ ⦃v p : V⦄, S.pred v = some p →
    G.Adj p v ∧ ∃ d : ℕ, S.level p = some d ∧ S.level v = some (d + 1)
  /-- Every reachable non-root vertex has a parent. -/
  pred_isSome_of_ne_root : ∀ ⦃v : V⦄, (S.level v).isSome → v ≠ r → (S.pred v).isSome

/-- **Invariant I2** (*Contiguous levels*, `main.tex` §1.2, lines 321–324):
`bfsLevel` records strictly increasing inclusive end-indices partitioning `bfsRevInt` into
nonempty contiguous level blocks `[levelStart ℓ .. levelEnd ℓ]`, ending at `bfsRevInt.length - 1`.
-/
structure InvI2 (S : BFSState V) : Prop where
  /-- `bfsLevel` has at least level `0`. -/
  bfsLevel_nonempty : 0 < S.bfsLevel.length
  /-- Level `0` ends at index `0`. -/
  bfsLevel_zero : S.bfsLevel[0]? = some 0
  /-- Level end-indices are strictly increasing (every level block is nonempty). -/
  bfsLevel_strictMono : ∀ ⦃l₁ l₂ : ℕ⦄ (h₁ : l₁ < S.bfsLevel.length) (h₂ : l₂ < S.bfsLevel.length),
    l₁ < l₂ → S.bfsLevel[l₁] < S.bfsLevel[l₂]
  /-- The last level ends at `bfsRevInt.length - 1`. -/
  bfsLevel_last : S.bfsLevel.getLast? = some (S.bfsRevInt.length - 1)
  /-- Vertex `bfsRevInt[i]` has level `ℓ` iff `i` lies in block `[levelStart ℓ .. bfsLevel[ℓ]]`. -/
  level_block_iff : ∀ (ℓ : ℕ) (hℓ : ℓ < S.bfsLevel.length)
      (i : ℕ) (hi : i < S.bfsRevInt.length),
      S.level S.bfsRevInt[i] = some ℓ ↔ S.levelStart ℓ ≤ i ∧ i ≤ S.bfsLevel[ℓ]
  /-- Every assigned level is within the bounds of `bfsLevel`. -/
  level_lt_length : ∀ ⦃v : V⦄ ⦃ℓ : ℕ⦄, S.level v = some ℓ → ℓ < S.bfsLevel.length

/-- **Invariant I3** (*Parent-index BFS tie-breaking and per-level order*, `main.tex` §1.2,
lines 325–328):
every reachable non-root vertex picks an in-neighbor in `G` of minimum `bfsInt`, and the
`bfsRevInt` order is nondecreasing in the parent's `bfsInt`. -/
structure InvI3 (G : Digraph V) (S : BFSState V) : Prop where
  /-- Every tree parent achieves minimum `bfsInt` among reachable graph in-neighbors. -/
  parent_min_bfsInt : ∀ ⦃v p : V⦄, S.pred v = some p → ∀ ⦃u : V⦄,
    (S.level u).isSome → G.Adj u v →
    ∃ ip iu : ℕ, S.bfsInt p = some ip ∧ S.bfsInt u = some iu ∧ ip ≤ iu
  /-- Parents' `bfsInt` indices are nondecreasing along `bfsRevInt`. -/
  parent_bfsInt_mono : ∀ ⦃i j : ℕ⦄ ⦃u v pu pv : V⦄ ⦃iu iv : ℕ⦄,
    i < j → S.bfsRevInt[i]? = some u → S.bfsRevInt[j]? = some v →
    S.pred u = some pu → S.pred v = some pv →
    S.bfsInt pu = some iu → S.bfsInt pv = some iv → iu ≤ iv

/-- Complete validity invariant for a dynamic BFS state `S` on directed graph `G` with root `r`. -/
structure ValidBFSState (G : Digraph V) (r : V) (S : BFSState V) : Prop where
  /-- `level` is defined precisely on vertices reachable from `r`. -/
  reach_iff : ∀ v : V, (S.level v).isSome ↔ Relation.ReflTransGen G.Adj r v
  /-- Invariant **I1** (depth-parent rule). -/
  invI1 : InvI1 G r S
  /-- Invariant **I2** (contiguous level blocks). -/
  invI2 : InvI2 S
  /-- Invariant **I3** (parent-index tie-breaker and per-level order). -/
  invI3 : InvI3 G S
  /-- `bfsRevInt` contains no duplicate vertices. -/
  bfsRevInt_nodup : S.bfsRevInt.Nodup
  /-- The root sits at index `0` of `bfsRevInt`. -/
  bfsRevInt_zero : S.bfsRevInt[0]? = some r
  /-- `bfsInt` and `bfsRevInt` are exact inverses. -/
  bfsInt_iff_revInt : ∀ (v : V) (i : ℕ), S.bfsInt v = some i ↔ S.bfsRevInt[i]? = some v
  /-- `bfsInt` and `level` share the same domain. -/
  bfsInt_isSome_iff : ∀ v : V, (S.bfsInt v).isSome ↔ (S.level v).isSome
  /-- Each tree-child list `succ u` has no duplicates. -/
  succ_nodup : ∀ u : V, (S.succ u).Nodup
  /-- `succ` is the exact inverse adjacency of `pred`. -/
  mem_succ_iff : ∀ (u v : V), v ∈ S.succ u ↔ S.pred v = some u
  /-- Tree children of each vertex are ordered by strictly increasing `bfsInt`. -/
  succ_sorted : ∀ u : V, (S.succ u).IsChain
    (fun a b ↦ ∃ ia ib : ℕ, S.bfsInt a = some ia ∧ S.bfsInt b = some ib ∧ ia < ib)

end StateStructure

section ValidBFSStateProperties

variable {V : Type u} {G : Digraph V} {r : V} {S : BFSState V}

/-- `S.bfsInt r = some 0` in any valid state. -/
theorem ValidBFSState.bfsInt_root (hS : ValidBFSState G r S) : S.bfsInt r = some 0 :=
  (hS.bfsInt_iff_revInt r 0).mpr hS.bfsRevInt_zero

/-- `S.bfsRevInt` is nonempty (it always contains `r` at index `0`). -/
theorem ValidBFSState.bfsRevInt_pos (hS : ValidBFSState G r S) : 0 < S.bfsRevInt.length := by
  cases h : S.bfsRevInt with
  | nil =>
    have := hS.bfsRevInt_zero
    simp [h] at this
  | cons _ _ => simp

/-- Every element of `S.bfsRevInt` is reachable and has its `bfsInt` equal to its position. -/
theorem ValidBFSState.bfsInt_getElem (hS : ValidBFSState G r S)
    {i : ℕ} (hi : i < S.bfsRevInt.length) :
    S.bfsInt S.bfsRevInt[i] = some i :=
  (hS.bfsInt_iff_revInt S.bfsRevInt[i] i).mpr (by simp [hi])

/-- Any valid `bfsInt` value is strictly smaller than `S.bfsRevInt.length`. -/
theorem ValidBFSState.bfsInt_lt_length (hS : ValidBFSState G r S)
    {v : V} {i : ℕ} (hv : S.bfsInt v = some i) : i < S.bfsRevInt.length := by
  have hrev := (hS.bfsInt_iff_revInt v i).mp hv
  by_contra hge
  have hle : S.bfsRevInt.length ≤ i := Nat.le_of_not_lt hge
  rw [List.getElem?_eq_none hle] at hrev
  cases hrev

/-- `v ∈ S.bfsRevInt` if and only if `v` is reachable from `r` in `G`. -/
theorem ValidBFSState.mem_bfsRevInt_iff (hS : ValidBFSState G r S) (v : V) :
    v ∈ S.bfsRevInt ↔ Relation.ReflTransGen G.Adj r v := by
  rw [← hS.reach_iff v, ← hS.bfsInt_isSome_iff v, Option.isSome_iff_exists]
  constructor
  · intro hv
    rcases List.mem_iff_getElem.mp hv with ⟨i, hi, rfl⟩
    exact ⟨i, hS.bfsInt_getElem hi⟩
  · rintro ⟨i, hi⟩
    have hlt := hS.bfsInt_lt_length hi
    have hrev := (hS.bfsInt_iff_revInt v i).mp hi
    rw [List.getElem?_eq_getElem hlt] at hrev
    have heq : S.bfsRevInt[i] = v := Option.some.inj hrev
    exact heq ▸ List.getElem_mem hlt

/-- If `S.level u = some l₁`, `S.level v = some l₂`, and `l₁ < l₂`, then `S.bfsInt u < S.bfsInt v`
(strict level separation from Invariant **I2**). -/
theorem ValidBFSState.bfsInt_lt_of_level_lt (hS : ValidBFSState G r S)
    {u v : V} {l₁ l₂ iu iv : ℕ}
    (hlu : S.level u = some l₁) (hlv : S.level v = some l₂)
    (hiu : S.bfsInt u = some iu) (hiv : S.bfsInt v = some iv)
    (hlt : l₁ < l₂) : iu < iv := by
  have hiu_lt := hS.bfsInt_lt_length hiu
  have hiv_lt := hS.bfsInt_lt_length hiv
  have hu_eq : S.bfsRevInt[iu] = u := Option.some.inj
    ((List.getElem?_eq_getElem hiu_lt).symm.trans ((hS.bfsInt_iff_revInt u iu).mp hiu))
  have hv_eq : S.bfsRevInt[iv] = v := Option.some.inj
    ((List.getElem?_eq_getElem hiv_lt).symm.trans ((hS.bfsInt_iff_revInt v iv).mp hiv))
  have hl₁_lt := hS.invI2.level_lt_length hlu
  have hl₂_lt := hS.invI2.level_lt_length hlv
  have hbu := (hS.invI2.level_block_iff l₁ hl₁_lt iu hiu_lt).mp (hu_eq.symm ▸ hlu)
  have hbv := (hS.invI2.level_block_iff l₂ hl₂_lt iv hiv_lt).mp (hv_eq.symm ▸ hlv)
  cases l₂ with
  | zero => omega
  | succ m =>
    have hstart : S.levelStart (m + 1) = S.bfsLevel[m]'(by omega) + 1 := by
      simp [BFSState.levelStart_succ, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (show m < S.bfsLevel.length by omega)]
    rw [hstart] at hbv
    have hmono : S.bfsLevel[l₁] ≤ S.bfsLevel[m]'(by omega) := by
      by_cases heq : l₁ = m
      · subst heq
        exact le_rfl
      · exact le_of_lt (hS.invI2.bfsLevel_strictMono hl₁_lt (by omega) (by omega))
    omega

/-- Contrapositive of strict level separation: `iu ≤ iv` implies `l₁ ≤ l₂`. -/
theorem ValidBFSState.level_le_of_bfsInt_le (hS : ValidBFSState G r S)
    {u v : V} {l₁ l₂ iu iv : ℕ}
    (hlu : S.level u = some l₁) (hlv : S.level v = some l₂)
    (hiu : S.bfsInt u = some iu) (hiv : S.bfsInt v = some iv)
    (hle : iu ≤ iv) : l₁ ≤ l₂ := by
  by_contra hgt
  have hlt : l₂ < l₁ := Nat.lt_of_not_le hgt
  have := hS.bfsInt_lt_of_level_lt hlv hlu hiv hiu hlt
  omega

/-- Every vertex at level `d` has a directed tree walk of length `d` from `r`. -/
theorem ValidBFSState.hasWalkLen_tree_of_level (hS : ValidBFSState G r S)
    {d : ℕ} {v : V} (hv : S.level v = some d) :
    HasWalkLen S.treeDigraph r d v := by
  induction d generalizing v with
  | zero =>
    by_cases hvr : v = r
    · subst hvr
      exact .zero
    · exfalso
      have hps : (S.pred v).isSome := hS.invI1.pred_isSome_of_ne_root (by simp [hv]) hvr
      rcases Option.isSome_iff_exists.mp hps with ⟨p, hp⟩
      rcases (hS.invI1.pred_spec hp).2 with ⟨d', _, hvd⟩
      rw [hv] at hvd
      have h0 : 0 = d' + 1 := Option.some.inj hvd
      omega
  | succ m ih =>
    have hne : v ≠ r := by
      rintro rfl
      rw [hS.invI1.level_root] at hv
      exact absurd (Option.some.inj hv) (by omega)
    have hps : (S.pred v).isSome := hS.invI1.pred_isSome_of_ne_root (by simp [hv]) hne
    rcases Option.isSome_iff_exists.mp hps with ⟨p, hp⟩
    rcases (hS.invI1.pred_spec hp).2 with ⟨d', hlp, hlv⟩
    rw [hv] at hlv
    have hdm : d' = m := by
      have := Option.some.inj hlv
      omega
    subst hdm
    exact .succ (ih hlp) hp

/-- In a valid state, tree distance equals `S.level`. -/
theorem ValidBFSState.dist_tree_eq_of_level (hS : ValidBFSState G r S)
    {v : V} {d : ℕ} (hv : S.level v = some d) :
    dist S.treeDigraph r v = d := by
  apply le_antisymm (dist_le_of_hasWalkLen (hS.hasWalkLen_tree_of_level hv))
  apply le_dist_of_forall_hasWalkLen
  intro m hm
  suffices ∀ {k : ℕ} {w : V}, HasWalkLen S.treeDigraph r k w → S.level w = some k by
    have heq := this hm
    rw [hv] at heq
    exact Nat.cast_le.mpr (le_of_eq (Option.some.inj heq))
  intro k w hwalk
  induction hwalk with
  | zero => exact hS.invI1.level_root
  | succ _ hadj ih =>
    rcases (hS.invI1.pred_spec hadj).2 with ⟨d', hlp, hlw⟩
    rw [ih] at hlp
    have := Option.some.inj hlp
    subst this
    exact hlw

/-- Along any graph edge `(u, v)` from a reachable vertex `u`, `level v ≤ level u + 1`. -/
theorem ValidBFSState.level_le_add_one_of_adj (hS : ValidBFSState G r S)
    {u v : V} {du : ℕ} (hu : S.level u = some du) (hadj : G.Adj u v) :
    ∃ dv : ℕ, S.level v = some dv ∧ dv ≤ du + 1 := by
  have hu_reach : Relation.ReflTransGen G.Adj r u := (hS.reach_iff u).mp (by simp [hu])
  have hv_reach : Relation.ReflTransGen G.Adj r v := .tail hu_reach hadj
  rcases Option.isSome_iff_exists.mp ((hS.reach_iff v).mpr hv_reach) with ⟨dv, hdv⟩
  refine ⟨dv, hdv, ?_⟩
  by_cases hvr : v = r
  · subst hvr
    rw [hS.invI1.level_root] at hdv
    have := Option.some.inj hdv
    omega
  · rcases Option.isSome_iff_exists.mp
      (hS.invI1.pred_isSome_of_ne_root (by simp [hdv]) hvr) with ⟨p, hp⟩
    rcases (hS.invI1.pred_spec hp).2 with ⟨dp, hdp, hdv'⟩
    rw [hdv] at hdv'
    have hdv_eq : dv = dp + 1 := Option.some.inj hdv'
    rcases hS.invI3.parent_min_bfsInt hp (by simp [hu]) hadj with ⟨ip, iu, hip, hiu, hle⟩
    have hdp_le : dp ≤ du := hS.level_le_of_bfsInt_le hdp hu hip hiu hle
    omega

/-- Auxiliary: every graph walk of length `k` from `r` to `w` bounds `S.level w ≤ k`. -/
private theorem ValidBFSState.level_le_of_hasWalkLen (hS : ValidBFSState G r S)
    {k : ℕ} {w : V} (hwalk : HasWalkLen G r k w) :
    ∃ dw : ℕ, S.level w = some dw ∧ dw ≤ k := by
  induction hwalk with
  | zero => exact ⟨0, hS.invI1.level_root, le_rfl⟩
  | succ _ hadj ih =>
    rcases ih with ⟨du, hdu, hle⟩
    rcases hS.level_le_add_one_of_adj hdu hadj with ⟨dw, hdw, hle'⟩
    exact ⟨dw, hdw, by omega⟩

/-- `S.level v = some d` if and only if exact shortest-path distance `dist G r v = d`
(`main.tex` §1.2). -/
theorem ValidBFSState.level_eq_some_iff_dist (hS : ValidBFSState G r S) (v : V) (d : ℕ) :
    S.level v = some d ↔ dist G r v = d := by
  have hle_G : S.treeDigraph ≤ G := fun _ _ h ↦ (hS.invI1.pred_spec h).1
  have hdist_of_lvl : ∀ {w : V} {dw : ℕ}, S.level w = some dw → dist G r w = dw := by
    intro w dw hdw
    apply le_antisymm
    · calc dist G r w ≤ dist S.treeDigraph r w := dist_anti hle_G r w
        _ = dw := hS.dist_tree_eq_of_level hdw
    · apply le_dist_of_forall_hasWalkLen
      intro m hm
      rcases hS.level_le_of_hasWalkLen hm with ⟨d', hd', hle⟩
      rw [hdw] at hd'
      have := Option.some.inj hd'
      subst this
      exact Nat.cast_le.mpr hle
  constructor
  · exact hdist_of_lvl
  · intro hdist
    have hv_reach : Relation.ReflTransGen G.Adj r v := dist_ne_top_iff.mp (by simp [hdist])
    rcases Option.isSome_iff_exists.mp ((hS.reach_iff v).mpr hv_reach) with ⟨dv, hdv⟩
    have hdist' : dist G r v = dv := hdist_of_lvl hdv
    have heq : dv = d := Nat.cast_injective (hdist'.symm.trans hdist)
    exact heq ▸ hdv

/-- `S.level v = none` if and only if `dist G r v = ⊤`. -/
theorem ValidBFSState.level_eq_none_iff_dist (hS : ValidBFSState G r S) (v : V) :
    S.level v = none ↔ dist G r v = ⊤ := by
  rw [dist_eq_top_iff, ← hS.reach_iff v]
  cases S.level v <;> simp

/-- Every valid dynamic BFS state encodes a genuine BFST `S.treeDigraph` of `G` rooted at `r`. -/
theorem ValidBFSState.isBFSTree (hS : ValidBFSState G r S) :
    IsBFSTree G S.treeDigraph r := by
  have hle_G : S.treeDigraph ≤ G := fun _ _ h ↦ (hS.invI1.pred_spec h).1
  have hreach_u : ∀ ⦃u v : V⦄, S.treeDigraph.Adj u v → Relation.ReflTransGen G.Adj r u := by
    intro u v huv
    rcases (hS.invI1.pred_spec huv).2 with ⟨d, hdu, _⟩
    exact (hS.reach_iff u).mp (by simp [hdu])
  have hdist : ∀ v, dist S.treeDigraph r v = dist G r v := by
    intro v
    cases hv : S.level v with
    | none =>
      have hG : dist G r v = ⊤ := (hS.level_eq_none_iff_dist v).mp hv
      rw [hG, dist_eq_top_iff]
      intro hT
      have hGreach : Relation.ReflTransGen G.Adj r v := by
        suffices ∀ w, Relation.ReflTransGen S.treeDigraph.Adj r w →
            Relation.ReflTransGen G.Adj r w from this v hT
        intro w hw
        induction hw with
        | refl => exact .refl
        | tail _ hs ih => exact .tail ih (hle_G hs)
      exact (dist_eq_top_iff.mp hG) hGreach
    | some d =>
      rw [hS.dist_tree_eq_of_level hv, (hS.level_eq_some_iff_dist v d).mp hv]
  have harb :
      (S.treeDigraph.induce (reachableSet G r)).IsOutArborescence
        ⟨r, self_mem_reachableSet G r⟩ := by
    rw [Digraph.isOutArborescence_iff]
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨u, _⟩ hadj
      have hpr : S.pred r = some u := Digraph.induce_adj.mp hadj
      rw [hS.invI1.pred_root] at hpr
      cases hpr
    · rintro ⟨v, hv⟩ hne
      have hv_reach : Relation.ReflTransGen G.Adj r v := mem_reachableSet.mp hv
      have hvne : v ≠ r := fun h ↦ hne (Subtype.ext h)
      have hv_some : (S.level v).isSome := (hS.reach_iff v).mpr hv_reach
      rcases Option.isSome_iff_exists.mp (hS.invI1.pred_isSome_of_ne_root hv_some hvne) with
        ⟨p, hp⟩
      refine ⟨⟨p, mem_reachableSet.mpr (hreach_u hp)⟩, Digraph.induce_adj.mpr hp, ?_⟩
      rintro ⟨u, _⟩ hu
      have hpu : S.pred v = some u := Digraph.induce_adj.mp hu
      exact Subtype.ext (Option.some.inj (hpu.symm.trans hp))
    · rintro ⟨v, hv⟩
      have hv_reach : Relation.ReflTransGen G.Adj r v := mem_reachableSet.mp hv
      rcases Option.isSome_iff_exists.mp ((hS.reach_iff v).mpr hv_reach) with ⟨d, hd⟩
      have hwalk := hS.hasWalkLen_tree_of_level hd
      suffices ∀ {m : ℕ} {w : V} (hw : HasWalkLen S.treeDigraph r m w),
          Relation.ReflTransGen (S.treeDigraph.induce (reachableSet G r)).Adj
            ⟨r, self_mem_reachableSet G r⟩
            ⟨w, mem_reachableSet.mpr
              (reflTransGen_iff_exists_hasWalkLen.mpr ⟨m, hw.mono hle_G⟩)⟩ from
        this hwalk
      intro m w hw
      induction hw with
      | zero => exact .refl
      | succ _ hadj ih => exact .tail ih (Digraph.induce_adj.mpr hadj)
  exact IsBFSTree.of_dist_eq hle_G hreach_u harb hdist

/-- Every valid dynamic BFS state's `bfsRevInt` is a valid Corneil--Krueger BFS ordering of `G`
(`main.tex` §1, lines 125–133, and §1.2). -/
theorem ValidBFSState.isBFSOrdering (hS : ValidBFSState G r S) :
    IsBFSOrdering G S.bfsRevInt := by
  refine ⟨hS.bfsRevInt_nodup, ?_⟩
  intro i j k hi hj hk hij hjk hik hnotij
  have h0 := hS.bfsRevInt_zero
  rw [List.getElem?_eq_getElem hS.bfsRevInt_pos] at h0
  have hr0 : S.bfsRevInt[0] = r := Option.some.inj h0
  have hne_of_pos : ∀ {m : ℕ} (hm : m < S.bfsRevInt.length), 0 < m → S.bfsRevInt[m] ≠ r := by
    intro m hm hmpos heq
    have hinj := List.nodup_iff_injective_getElem.mp hS.bfsRevInt_nodup
    have hfin : (⟨m, hm⟩ : Fin S.bfsRevInt.length) = ⟨0, hS.bfsRevInt_pos⟩ :=
      hinj (heq.trans hr0.symm)
    have : m = 0 := congrArg Fin.val hfin
    omega
  have hvj_ne : S.bfsRevInt[j] ≠ r := hne_of_pos hj (by omega)
  have hvk_ne : S.bfsRevInt[k] ≠ r := hne_of_pos hk (by omega)
  have hvi_some : (S.level S.bfsRevInt[i]).isSome :=
    (hS.bfsInt_isSome_iff _).mp (by simp [hS.bfsInt_getElem hi])
  have hvj_some : (S.level S.bfsRevInt[j]).isSome :=
    (hS.bfsInt_isSome_iff _).mp (by simp [hS.bfsInt_getElem hj])
  have hvk_some : (S.level S.bfsRevInt[k]).isSome :=
    (hS.bfsInt_isSome_iff _).mp (by simp [hS.bfsInt_getElem hk])
  rcases Option.isSome_iff_exists.mp (hS.invI1.pred_isSome_of_ne_root hvj_some hvj_ne) with
    ⟨pj, hpj⟩
  rcases Option.isSome_iff_exists.mp (hS.invI1.pred_isSome_of_ne_root hvk_some hvk_ne) with
    ⟨pk, hpk⟩
  rcases hS.invI3.parent_min_bfsInt hpk hvi_some hik with ⟨iqk, ii, hiqk, hii, hqk_le_i⟩
  rw [hS.bfsInt_getElem hi] at hii
  have hii_eq : ii = i := Option.some.inj hii.symm
  subst ii
  rcases (hS.invI1.pred_spec hpj).2 with ⟨_, hlpj, _⟩
  rcases Option.isSome_iff_exists.mp ((hS.bfsInt_isSome_iff pj).mpr (by simp [hlpj])) with
    ⟨iqj, hiqj⟩
  have hqj_le_qk : iqj ≤ iqk :=
    hS.invI3.parent_bfsInt_mono hjk (by simp [hj]) (by simp [hk]) hpj hpk hiqj hiqk
  have hqj_lt : iqj < i := by
    by_contra hge
    have heq_idx : iqj = i := by omega
    have hrev_pj := (hS.bfsInt_iff_revInt pj i).mp (heq_idx ▸ hiqj)
    rw [List.getElem?_eq_getElem hi] at hrev_pj
    have hpj_eq : S.bfsRevInt[i] = pj := Option.some.inj hrev_pj
    exact hnotij (hpj_eq.symm ▸ (hS.invI1.pred_spec hpj).1)
  have hrev_pj := (hS.bfsInt_iff_revInt pj iqj).mp hiqj
  have hqj_lt_len : iqj < S.bfsRevInt.length := by omega
  rw [List.getElem?_eq_getElem hqj_lt_len] at hrev_pj
  have hpj_eq : S.bfsRevInt[iqj] = pj := Option.some.inj hrev_pj
  exact ⟨iqj, hqj_lt, hpj_eq.symm ▸ (hS.invI1.pred_spec hpj).1⟩

/-- Every vertex's tree children `S.succ u` occupy a contiguous block `[i₀ .. i₀ + |S.succ u| - 1]`
in `S.bfsRevInt`, matching their list order (the structural invariant justifying Algorithm 1's
fast path). -/
theorem ValidBFSState.succ_contiguous (hS : ValidBFSState G r S) (u : V)
    {c₀ : V} {i₀ : ℕ} (hne : S.succ u ≠ [])
    (hhead : (S.succ u).head hne = c₀) (hi₀ : S.bfsInt c₀ = some i₀) :
    ∀ (k : ℕ) (hk : k < (S.succ u).length),
      S.bfsInt ((S.succ u)[k]) = some (i₀ + k) ∧
      S.bfsRevInt[i₀ + k]? = some ((S.succ u)[k]) := by
  have hchain := hS.succ_sorted u
  have hstrict : ∀ (a b : ℕ) (ha : a < (S.succ u).length) (hb : b < (S.succ u).length),
      a < b → ∃ ia ib, S.bfsInt ((S.succ u)[a]) = some ia ∧
        S.bfsInt ((S.succ u)[b]) = some ib ∧ ia < ib := by
    intro a b ha hb hab
    have hrel := List.isChain_iff_getElem.mp hchain
    have htrans : ∀ (d : ℕ) (hd : a + d + 1 < (S.succ u).length),
        ∃ ia ib, S.bfsInt ((S.succ u)[a]) = some ia ∧
          S.bfsInt ((S.succ u)[a + d + 1]) = some ib ∧ ia < ib := by
      intro d
      induction d with
      | zero => intro hd; simpa using hrel a hd
      | succ d ih =>
        intro hd
        rcases ih (by omega) with ⟨ia, im, hia, him, hlt1⟩
        rcases hrel (a + d + 1) hd with ⟨im', ib, him', hib, hlt2⟩
        rw [him] at him'
        have := Option.some.inj him'
        exact ⟨ia, ib, hia, hib, by omega⟩
    have hbd : a + (b - a - 1) + 1 = b := by omega
    have hres := htrans (b - a - 1) (by omega)
    rcases hres with ⟨ia, ib, hia, hib, hlt⟩
    refine ⟨ia, ib, hia, ?_, hlt⟩
    simpa [hbd] using hib
  have h0_eq : (S.succ u)[0]'(List.length_pos_of_ne_nil hne) = c₀ := by
    rw [← List.head_eq_getElem_zero hne]
    exact hhead
  have hge_base : ∀ (k : ℕ) (hk : k < (S.succ u).length),
      ∃ ik, S.bfsInt ((S.succ u)[k]) = some ik ∧ i₀ + k ≤ ik := by
    intro k
    induction k with
    | zero => intro _; exact ⟨i₀, h0_eq.symm ▸ hi₀, le_rfl⟩
    | succ m ih =>
      intro hm
      rcases ih (by omega) with ⟨im, him, hle⟩
      rcases (List.isChain_iff_getElem.mp hchain) m hm with ⟨im', ik, him', hik, hlt⟩
      rw [him] at him'
      have := Option.some.inj him'
      exact ⟨ik, hik, by omega⟩
  have hparent_u : ∀ v ∈ S.succ u, S.pred v = some u := fun v hv ↦ (hS.mem_succ_iff u v).mp hv
  rcases (hS.invI1.pred_spec (hparent_u c₀ (hhead ▸ List.head_mem hne))).2 with ⟨_, hlu, _⟩
  rcases Option.isSome_iff_exists.mp ((hS.bfsInt_isSome_iff u).mpr (by simp [hlu])) with ⟨iu, hiu⟩
  have hbetween : ∀ (k : ℕ) (hk : k < (S.succ u).length) (ik : ℕ),
      S.bfsInt ((S.succ u)[k]) = some ik →
      ∀ j, i₀ ≤ j → j ≤ ik → ∃ v ∈ S.succ u, S.bfsInt v = some j := by
    intro k hk ik hik j hj₁ hj₂
    have hik_lt := hS.bfsInt_lt_length hik
    have hj_lt : j < S.bfsRevInt.length := by omega
    let v := S.bfsRevInt[j]
    have hv_bi : S.bfsInt v = some j := hS.bfsInt_getElem hj_lt
    by_cases hj0 : j = i₀
    · subst hj0
      exact ⟨c₀, hhead ▸ List.head_mem hne, hi₀⟩
    · by_cases hjk : j = ik
      · subst hjk
        exact ⟨(S.succ u)[k], List.getElem_mem hk, hik⟩
      · have hj_gt : i₀ < j := by omega
        have hj_lt_ik : j < ik := by omega
        have hv_ne : v ≠ r := by
          intro heq
          have h0 := hS.bfsRevInt_zero
          rw [List.getElem?_eq_getElem hS.bfsRevInt_pos] at h0
          have hr0 : S.bfsRevInt[0] = r := Option.some.inj h0
          have hinj := List.nodup_iff_injective_getElem.mp hS.bfsRevInt_nodup
          have hfin : (⟨j, hj_lt⟩ : Fin S.bfsRevInt.length) = ⟨0, hS.bfsRevInt_pos⟩ :=
            hinj (heq.trans hr0.symm)
          have : j = 0 := congrArg Fin.val hfin
          omega
        have hv_some : (S.level v).isSome := (hS.bfsInt_isSome_iff v).mp (by simp [hv_bi])
        rcases Option.isSome_iff_exists.mp (hS.invI1.pred_isSome_of_ne_root hv_some hv_ne) with
          ⟨pv, hpv⟩
        rcases (hS.invI1.pred_spec hpv).2 with ⟨_, hlpv, _⟩
        rcases Option.isSome_iff_exists.mp ((hS.bfsInt_isSome_iff pv).mpr (by simp [hlpv])) with
          ⟨ipv, hipv⟩
        have hle1 : iu ≤ ipv := hS.invI3.parent_bfsInt_mono hj_gt
          ((hS.bfsInt_iff_revInt c₀ i₀).mp hi₀) (by simp [hj_lt, v])
          (hparent_u c₀ (hhead ▸ List.head_mem hne)) hpv hiu hipv
        have hle2 : ipv ≤ iu := hS.invI3.parent_bfsInt_mono hj_lt_ik
          (by simp [hj_lt, v]) ((hS.bfsInt_iff_revInt _ ik).mp hik)
          hpv (hparent_u _ (List.getElem_mem hk)) hipv hiu
        have hipv_eq : ipv = iu := by omega
        have hpv_eq : pv = u := by
          have h1 := (hS.bfsInt_iff_revInt pv iu).mp (hipv_eq ▸ hipv)
          have h2 := (hS.bfsInt_iff_revInt u iu).mp hiu
          exact Option.some.inj (h1.symm.trans h2)
        subst hpv_eq
        exact ⟨v, (hS.mem_succ_iff pv v).mpr hpv, hv_bi⟩
  intro k hk
  have hmain : S.bfsInt ((S.succ u)[k]) = some (i₀ + k) := by
    induction k with
    | zero => simpa [h0_eq] using hi₀
    | succ m ih =>
      have him := ih (by omega)
      rcases hge_base (m + 1) hk with ⟨ik, hik, _⟩
      have hm_lt : i₀ + m < ik := by
        rcases (List.isChain_iff_getElem.mp hchain) m hk with ⟨ia, ib, hia, hib, hlt⟩
        rw [him] at hia
        rw [hik] at hib
        have h1 := Option.some.inj hia
        have h2 := Option.some.inj hib
        omega
      by_cases heq : ik = i₀ + m + 1
      · exact heq ▸ hik
      · exfalso
        have hmid_le : i₀ + m + 1 ≤ ik := by omega
        rcases hbetween (m + 1) hk ik hik (i₀ + m + 1) (by omega) hmid_le with ⟨v, hv_mem, hv_bi⟩
        rcases List.mem_iff_getElem.mp hv_mem with ⟨t, ht, rfl⟩
        by_cases htm : t ≤ m
        · by_cases hteq : t = m
          · subst hteq
            rw [him] at hv_bi
            have := Option.some.inj hv_bi
            omega
          · rcases hstrict t m ht (by omega) (by omega) with ⟨it, im', hit, him', hlt⟩
            rw [hv_bi] at hit
            rw [him] at him'
            have h1 := Option.some.inj hit
            have h2 := Option.some.inj him'
            omega
        · by_cases hteq : t = m + 1
          · subst hteq
            rw [hik] at hv_bi
            have := Option.some.inj hv_bi
            omega
          · rcases hstrict (m + 1) t hk ht (by omega) with ⟨ik', it', hik', hit', hlt⟩
            rw [hik] at hik'
            rw [hv_bi] at hit'
            have h1 := Option.some.inj hik'
            have h2 := Option.some.inj hit'
            omega
  exact ⟨hmain, (hS.bfsInt_iff_revInt _ (i₀ + k)).mp hmain⟩

/-- Early-return correctness for Algorithm 1 (`main.tex` Alg. 1, lines 1–3): if `x` is unreachable,
or if `y` is already reachable with `level y ≤ level x + 1` and (when equal)
`bfsInt (pred y) ≤ bfsInt x`, then `S` remains a valid dynamic BFS state for `addEdge G x y`. -/
theorem ValidBFSState.addEdge_noop (hS : ValidBFSState G r S) {x y : V}
    (hguard : S.level x = none ∨
      ∃ lx ly : ℕ, S.level x = some lx ∧ S.level y = some ly ∧
        (ly < lx + 1 ∨
          (ly = lx + 1 ∧ ∃ (p : V) (ip ix : ℕ),
            S.pred y = some p ∧ S.bfsInt p = some ip ∧
            S.bfsInt x = some ix ∧ ip ≤ ix))) :
    ValidBFSState (addEdge G x y) r S := by
  have hdist_eq : ∀ v, dist (addEdge G x y) r v = dist G r v := by
    rcases hguard with hx | ⟨lx, ly, hlx, hly, hcmp⟩
    · exact dist_addEdge_eq_of_unreachable
        (by rw [← hS.reach_iff x]; simp [hx])
    · apply dist_addEdge_eq_of_le
      rw [(hS.level_eq_some_iff_dist y ly).mp hly,
        (hS.level_eq_some_iff_dist x lx).mp hlx]
      have hly_le : ly ≤ lx + 1 := by
        rcases hcmp with hlt | ⟨heq, _⟩ <;> omega
      exact_mod_cast hly_le
  have hreach_eq : ∀ v, Relation.ReflTransGen (addEdge G x y).Adj r v ↔
      Relation.ReflTransGen G.Adj r v := by
    intro v
    rw [← dist_ne_top_iff, ← dist_ne_top_iff, hdist_eq v]
  refine
    { reach_iff := fun v ↦ (hS.reach_iff v).trans (hreach_eq v).symm
      invI1 :=
        { level_root := hS.invI1.level_root
          pred_root := hS.invI1.pred_root
          pred_spec := fun v p hp ↦
            ⟨addEdge_adj.mpr (Or.inl (hS.invI1.pred_spec hp).1), (hS.invI1.pred_spec hp).2⟩
          pred_isSome_of_ne_root := hS.invI1.pred_isSome_of_ne_root }
      invI2 := hS.invI2
      invI3 :=
        { parent_min_bfsInt := fun v p hp u hu hadj ↦ by
            rcases addEdge_adj.mp hadj with hG | ⟨rfl, rfl⟩
            · exact hS.invI3.parent_min_bfsInt hp hu hG
            · rcases hguard with hx | ⟨lx, ly, hlx, hly, hcmp⟩
              · simp [hx] at hu
              · rcases hcmp with hlt | ⟨_, p0, ip0, ix, hp0, hip0, hix, hle⟩
                · rcases (hS.invI1.pred_spec hp).2 with ⟨dp, hdp, hly'⟩
                  rw [hly] at hly'
                  have hdp_eq : dp + 1 = ly := Option.some.inj hly'.symm
                  rcases Option.isSome_iff_exists.mp
                    ((hS.bfsInt_isSome_iff p).mpr (by simp [hdp])) with ⟨ip, hip⟩
                  rcases Option.isSome_iff_exists.mp
                    ((hS.bfsInt_isSome_iff u).mpr (by simp [hlx])) with ⟨iu, hiu⟩
                  exact ⟨ip, iu, hip, hiu,
                    le_of_lt (hS.bfsInt_lt_of_level_lt hdp hlx hip hiu (by omega))⟩
                · rw [hp] at hp0
                  have hp_eq : p = p0 := Option.some.inj hp0
                  subst hp_eq
                  exact ⟨ip0, ix, hip0, hix, hle⟩
          parent_bfsInt_mono := hS.invI3.parent_bfsInt_mono }
      bfsRevInt_nodup := hS.bfsRevInt_nodup
      bfsRevInt_zero := hS.bfsRevInt_zero
      bfsInt_iff_revInt := hS.bfsInt_iff_revInt
      bfsInt_isSome_iff := hS.bfsInt_isSome_iff
      succ_nodup := hS.succ_nodup
      mem_succ_iff := hS.mem_succ_iff
      succ_sorted := hS.succ_sorted }

/-- Early-return correctness for Algorithm 2 (`main.tex` Alg. 2, lines 1–2): deleting a non-tree
edge (`S.pred y ≠ some x`) leaves `S` a valid dynamic BFS state for `delEdge G x y`. -/
theorem ValidBFSState.delEdge_noop (hS : ValidBFSState G r S) {x y : V}
    (hnot : S.pred y ≠ some x) :
    ValidBFSState (delEdge G x y) r S := by
  have hT := hS.isBFSTree
  have hT' : IsBFSTree (delEdge G x y) S.treeDigraph r := hT.delEdge_of_not_adj hnot
  have hreach_eq : ∀ v, Relation.ReflTransGen (delEdge G x y).Adj r v ↔
      Relation.ReflTransGen G.Adj r v := by
    intro v
    rw [← hT'.reachable_iff v, hT.reachable_iff v]
  refine
    { reach_iff := fun v ↦ (hS.reach_iff v).trans (hreach_eq v).symm
      invI1 :=
        { level_root := hS.invI1.level_root
          pred_root := hS.invI1.pred_root
          pred_spec := fun v p hp ↦ by
            refine ⟨delEdge_adj.mpr ⟨(hS.invI1.pred_spec hp).1, ?_⟩, (hS.invI1.pred_spec hp).2⟩
            rintro ⟨rfl, rfl⟩
            exact hnot hp
          pred_isSome_of_ne_root := hS.invI1.pred_isSome_of_ne_root }
      invI2 := hS.invI2
      invI3 :=
        { parent_min_bfsInt := fun v p hp u hu hadj ↦
            hS.invI3.parent_min_bfsInt hp hu (delEdge_adj.mp hadj).1
          parent_bfsInt_mono := hS.invI3.parent_bfsInt_mono }
      bfsRevInt_nodup := hS.bfsRevInt_nodup
      bfsRevInt_zero := hS.bfsRevInt_zero
      bfsInt_iff_revInt := hS.bfsInt_iff_revInt
      bfsInt_isSome_iff := hS.bfsInt_isSome_iff
      succ_nodup := hS.succ_nodup
      mem_succ_iff := hS.mem_succ_iff
      succ_sorted := hS.succ_sorted }

end ValidBFSStateProperties

end Papers.arxiv_2604_12370
