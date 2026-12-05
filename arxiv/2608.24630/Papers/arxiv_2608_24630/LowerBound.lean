module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Júlia Baligács, Bartłomiej Bosek, Yann
   Disser, Andreas Emil Feldmann, Grzegorz Gutowski, Katarzyna Kępińska, Paweł Putra, Anna
   Zych-Pawlewicz, "Online and Incremental Fractional Vertex Cover on Trees", arXiv:2608.24630,
   https://arxiv.org/abs/2608.24630, DOI: https://doi.org/10.4230/LIPIcs.ESA.2026.158. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_24630.Defs

import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3.2: Lower Bound of `3/2` for Fractional Incremental Vertex Cover (`thm:lower-bound`)

This module formalizes Section 3.2 (lines 679–779) of `arXiv:2608.24630`
("Online and Incremental Fractional Vertex Cover on Trees"):

- `binaryTree`, `binaryTreeOrder`: the complete rooted binary tree of depth `d` on
  `Fin (2 ^ (d + 1) - 1)` revealed layer by layer.
- `binaryTree_isTree`: `binaryTree d` is a tree.
- `binaryTreeOrder_prefix_connected`: Remark (line 778) — at every step `t`, the revealed edges
  induce a connected graph on `{0, ..., t}` (a tree at every step).
- `binaryTree_opt_le`: Equation `eq:opt` (lines 695–707) — `optFrac G_{phase i} ≤ 2^(i+1) / 3`.
- `PrimalFeasible`, `DualFeasible`, `lp_weak_duality`: the primal LP `(LP)` (lines 735–741),
  dual LP `(D)` (lines 745–752), weak LP duality, and the explicit dual solution (line 754)
  yielding competitive ratio `≥ 3d / (2(d + 1))` (`fractional_incremental_lower_bound_depth`).
- `fractional_incremental_lower_bound`: Theorem `thm:lower-bound` (lines 683–774) — every
  algorithm for fractional incremental vertex cover on trees has competitive ratio at least `3/2`.
- `VertexArrivalGraph`, `fractional_incremental_lower_bound_vertex_arrival`: Remark (lines
  776–779) — the same `3/2` lower bound holds in the vertex arrival model on trees.
-/

public section

namespace Papers.arxiv_2608_24630

open SimpleGraph

/-! ### Complete Binary Tree of Depth `d` in Heap Indexing -/

section BinaryTree

/-- Number of edges `2^(d + 1) - 2` in a complete binary tree of depth `d`. -/
def binTreeEdgeCount (d : ℕ) : ℕ :=
  2 ^ (d + 1) - 2

/-- Number of vertices `2^(d + 1) - 1` in a complete binary tree of depth `d`. -/
abbrev binTreeVertCount (d : ℕ) : ℕ :=
  binTreeEdgeCount d + 1

private lemma two_le_two_pow_succ (d : ℕ) : 2 ≤ 2 ^ (d + 1) := by
  have h : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  have h2 : 2 ^ (d + 1) = 2 ^ d * 2 := Nat.pow_succ 2 d
  omega

private lemma binTreeVertCount_eq (d : ℕ) : binTreeVertCount d = 2 ^ (d + 1) - 1 := by
  unfold binTreeVertCount binTreeEdgeCount
  have := two_le_two_pow_succ d
  omega

/-- Heap parent function on `Fin (binTreeVertCount d)`: `0 ↦ 0` and `k ↦ (k - 1) / 2` for
`k > 0`. -/
def binParent (d : ℕ) (k : Fin (binTreeVertCount d)) : Fin (binTreeVertCount d) :=
  ⟨(k.val - 1) / 2, by omega⟩

private lemma binParent_lt (d : ℕ) :
    ∀ k : Fin (binTreeVertCount d), k ≠ 0 → binParent d k < k := by
  intro k hk
  have hpos : 0 < k.val := Nat.pos_of_ne_zero fun h ↦ hk (Fin.ext h)
  change (k.val - 1) / 2 < k.val
  omega

/-- The complete rooted binary tree of depth `d` on `Fin (binTreeVertCount d)`. -/
def binaryTree (d : ℕ) : SimpleGraph (Fin (binTreeVertCount d)) :=
  SimpleGraph.parentTree (binParent d)

/-- `binaryTree d` is a tree. -/
theorem binaryTree_isTree (d : ℕ) : (binaryTree d).IsTree :=
  SimpleGraph.parentTree_isTree (binParent_lt d)

/-- Layer-by-layer edge arrival order for `binaryTree d`: edge `t` (`0 ≤ t < 2^(d+1) - 2`) joins
`binParent d (t + 1)` to `t + 1`. -/
def binaryTreeOrder (d : ℕ) : EdgeOrder (binaryTree d) (binTreeEdgeCount d) where
  edge t := s(binParent d ⟨t.val + 1, by unfold binTreeVertCount; omega⟩,
    ⟨t.val + 1, by unfold binTreeVertCount; omega⟩)
  injective := by
    intro i j h
    have hlt_i : (binParent d ⟨i.val + 1, by unfold binTreeVertCount; omega⟩).val < i.val + 1 := by
      change (i.val + 1 - 1) / 2 < i.val + 1; omega
    have hlt_j : (binParent d ⟨j.val + 1, by unfold binTreeVertCount; omega⟩).val < j.val + 1 := by
      change (j.val + 1 - 1) / 2 < j.val + 1; omega
    rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, h2⟩
    · have hv : i.val + 1 = j.val + 1 := congrArg Fin.val h2
      exact Fin.ext (by omega)
    · have hv1 : (binParent d ⟨i.val + 1, by unfold binTreeVertCount; omega⟩).val = j.val + 1 :=
        congrArg Fin.val h1
      have hv2 : i.val + 1 = (binParent d ⟨j.val + 1, by unfold binTreeVertCount; omega⟩).val :=
        congrArg Fin.val h2
      omega
  mem_edgeSet := by
    intro t
    have hne : (⟨t.val + 1, by dsimp only [binTreeVertCount]; omega⟩ :
        Fin (binTreeVertCount d)) ≠ 0 :=
      fun h ↦ Nat.succ_ne_zero _ (congrArg Fin.val h)
    exact (SimpleGraph.parentTree_adj_self (binParent_lt d) hne).symm
  surj_edgeSet := by
    intro e he
    rcases e with ⟨u, v⟩
    have hadj : (binaryTree d).Adj u v := he
    rw [binaryTree, SimpleGraph.parentTree_adj (binParent_lt d)] at hadj
    rcases hadj with ⟨hu0, hpu⟩ | ⟨hv0, hpv⟩
    · have hu_pos : 0 < u.val := Nat.pos_of_ne_zero fun h ↦ hu0 (Fin.ext h)
      have hu_lt : u.val - 1 < binTreeEdgeCount d := by
        have := u.isLt; dsimp only [binTreeVertCount] at this; omega
      refine ⟨⟨u.val - 1, hu_lt⟩, ?_⟩
      have heq : (⟨(⟨u.val - 1, hu_lt⟩ : Fin (binTreeEdgeCount d)).val + 1,
          by dsimp only [binTreeVertCount]; omega⟩ : Fin (binTreeVertCount d)) = u :=
        Fin.ext (by dsimp only; omega)
      simp only [heq, hpu, Sym2.eq_swap]
    · have hv_pos : 0 < v.val := Nat.pos_of_ne_zero fun h ↦ hv0 (Fin.ext h)
      have hv_lt : v.val - 1 < binTreeEdgeCount d := by
        have := v.isLt; dsimp only [binTreeVertCount] at this; omega
      refine ⟨⟨v.val - 1, hv_lt⟩, ?_⟩
      have heq : (⟨(⟨v.val - 1, hv_lt⟩ : Fin (binTreeEdgeCount d)).val + 1,
          by dsimp only [binTreeVertCount]; omega⟩ : Fin (binTreeVertCount d)) = v :=
        Fin.ext (by dsimp only; omega)
      simp only [heq, hpv]

/-- **Section 3.2, Remark (line 778)**: At every step `t`, the revealed edges `{e_1, ..., e_t}`
induce a connected graph (indeed a tree) on the revealed vertices `{v | v ≤ t}`. -/
theorem binaryTreeOrder_prefix_connected (d t : ℕ) :
    (((binaryTreeOrder d).prefixGraph t).induce
      {v : Fin (binTreeVertCount d) | v.val ≤ t}).IsTree := by
  set S : Set (Fin (binTreeVertCount d)) := {v | v.val ≤ t}
  set H := ((binaryTreeOrder d).prefixGraph t).induce S
  have hacyc : H.IsAcyclic := by
    intro v p hp
    have hpre : ((binaryTreeOrder d).prefixGraph t).IsAcyclic :=
      (binaryTreeOrder d).isAcyclic_prefixGraph (binaryTree_isTree d).isAcyclic t
    exact hpre (p.map (SimpleGraph.Embedding.induce S).toHom)
      (hp.map Subtype.val_injective)
  have hroot_mem : (0 : Fin (binTreeVertCount d)) ∈ S := Nat.zero_le t
  have hreach0 : ∀ v : S, H.Reachable ⟨0, hroot_mem⟩ v := by
    intro ⟨v, hv⟩
    induction hk : v.val using Nat.strong_induction_on generalizing v with
    | _ k ih =>
      by_cases hk0 : k = 0
      · have hv0 : v = 0 := Fin.ext (hk.trans hk0)
        subst hv0
        exact SimpleGraph.Reachable.refl _
      · have hpos : 0 < v.val := by omega
        have hlt_p : (binParent d v).val < k := by
          have := binParent_lt d v (fun h ↦ hk0 (hk.symm.trans (congrArg Fin.val h)))
          exact hk ▸ this
        have hpS : binParent d v ∈ S := le_trans (Nat.le_of_lt (hk ▸ hlt_p)) hv
        have hrp : H.Reachable ⟨0, hroot_mem⟩ ⟨binParent d v, hpS⟩ :=
          ih _ hlt_p (binParent d v) hpS rfl
        have hadj : H.Adj ⟨binParent d v, hpS⟩ ⟨v, hv⟩ := by
          change ((binaryTreeOrder d).prefixGraph t).Adj (binParent d v) v
          rw [(binaryTreeOrder d).prefixGraph_adj_iff]
          have hv_m : v.val - 1 < binTreeEdgeCount d := by
            have := v.isLt; dsimp only [binTreeVertCount] at this; omega
          have hv_lt_t : v.val - 1 < t := by
            have : v.val ≤ t := hv; omega
          refine ⟨⟨v.val - 1, hv_m⟩, hv_lt_t, ?_⟩
          have heq : (⟨(⟨v.val - 1, hv_m⟩ : Fin (binTreeEdgeCount d)).val + 1,
              by dsimp only [binTreeVertCount]; omega⟩ : Fin (binTreeVertCount d)) = v :=
            Fin.ext (by dsimp only; omega)
          simp only [binaryTreeOrder, heq]
        exact hrp.trans hadj.reachable
  have hconn : H.Connected :=
    @SimpleGraph.Connected.mk _ H (fun u v ↦ (hreach0 u).symm.trans (hreach0 v)) ⟨⟨0, hroot_mem⟩⟩
  exact ⟨hconn, hacyc⟩

/-! ### Layers and Phases -/

/-- The time step `2^(i + 1) - 2` at the end of phase `i` (`0 ≤ i ≤ d`). -/
def phaseTime (i : ℕ) : ℕ :=
  2 ^ (i + 1) - 2

private lemma phaseTime_le (d i : ℕ) (hi : i ≤ d) : phaseTime i ≤ binTreeEdgeCount d := by
  unfold phaseTime binTreeEdgeCount
  have hpow : 2 ^ (i + 1) ≤ 2 ^ (d + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.succ_le_succ hi)
  omega

/-- Time index `Fin (binTreeEdgeCount d + 1)` at the end of phase `i` (`0 ≤ i ≤ d`). -/
def phaseFin (d : ℕ) (i : Fin (d + 1)) : Fin (binTreeEdgeCount d + 1) :=
  ⟨phaseTime i.val, Nat.lt_succ_of_le (phaseTime_le d i.val (Nat.lt_succ_iff.mp i.isLt))⟩

/-- The `j`-th vertex in layer `i` (`0 ≤ i ≤ d`, `j < 2^i`): heap index `2^i - 1 + j`. -/
def layerVert (d i : ℕ) (hi : i ≤ d) (j : Fin (2 ^ i)) : Fin (binTreeVertCount d) :=
  ⟨2 ^ i - 1 + j.val, by
    rw [binTreeVertCount_eq]
    have hpow1 : 1 ≤ 2 ^ i := Nat.one_le_two_pow
    have hpow2 : 2 ^ (i + 1) ≤ 2 ^ (d + 1) :=
      Nat.pow_le_pow_right (by norm_num) (Nat.succ_le_succ hi)
    have h2 : 2 ^ (i + 1) = 2 ^ i * 2 := Nat.pow_succ 2 i
    omega⟩

private lemma layerVert_injective (d : ℕ) {i₁ i₂ : ℕ} (hi₁ : i₁ ≤ d) (hi₂ : i₂ ≤ d)
    {j₁ : Fin (2 ^ i₁)} {j₂ : Fin (2 ^ i₂)}
    (heq : layerVert d i₁ hi₁ j₁ = layerVert d i₂ hi₂ j₂) :
    i₁ = i₂ ∧ j₁.val = j₂.val := by
  have hval : 2 ^ i₁ - 1 + j₁.val = 2 ^ i₂ - 1 + j₂.val := congrArg Fin.val heq
  have h1 : 1 ≤ 2 ^ i₁ := Nat.one_le_two_pow
  have h2 : 1 ≤ 2 ^ i₂ := Nat.one_le_two_pow
  have hi : i₁ = i₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hp : 2 ^ (i₁ + 1) ≤ 2 ^ i₂ := Nat.pow_le_pow_right (by norm_num) hlt
      have h2' : 2 ^ (i₁ + 1) = 2 ^ i₁ * 2 := Nat.pow_succ 2 i₁
      omega
    · have hp : 2 ^ (i₂ + 1) ≤ 2 ^ i₁ := Nat.pow_le_pow_right (by norm_num) hgt
      have h2' : 2 ^ (i₂ + 1) = 2 ^ i₂ * 2 := Nat.pow_succ 2 i₂
      omega
  subst hi
  exact ⟨rfl, by omega⟩

private lemma binParent_layerVert_succ (d i : ℕ) (hi : i + 1 ≤ d) (j : Fin (2 ^ (i + 1))) :
    binParent d (layerVert d (i + 1) hi j) =
      layerVert d i (Nat.le_of_succ_le hi) ⟨j.val / 2, by
        have hj := j.isLt
        have : 2 ^ (i + 1) = 2 ^ i * 2 := Nat.pow_succ 2 i
        omega⟩ := by
  apply Fin.ext
  simp only [binParent, layerVert]
  have h1 : 1 ≤ 2 ^ i := Nat.one_le_two_pow
  have h2 : 2 ^ (i + 1) = 2 ^ i * 2 := Nat.pow_succ 2 i
  omega

private lemma layerVert_adj_in_phase (d i : ℕ) (hi : i + 1 ≤ d) (j : Fin (2 ^ (i + 1))) :
    ((binaryTreeOrder d).prefixGraph (phaseTime (i + 1))).Adj
      (layerVert d i (Nat.le_of_succ_le hi) ⟨j.val / 2, by
        have hj := j.isLt; have : 2 ^ (i + 1) = 2 ^ i * 2 := Nat.pow_succ 2 i; omega⟩)
      (layerVert d (i + 1) hi j) := by
  rw [(binaryTreeOrder d).prefixGraph_adj_iff]
  have h1 : 1 ≤ 2 ^ (i + 1) := Nat.one_le_two_pow
  have h2 : 2 ^ (i + 2) = 2 ^ (i + 1) * 2 := Nat.pow_succ 2 (i + 1)
  have hpow : 2 ^ (i + 2) ≤ 2 ^ (d + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.succ_le_succ hi)
  have hidx_lt : 2 ^ (i + 1) - 2 + j.val < binTreeEdgeCount d := by
    unfold binTreeEdgeCount
    have h2' : 2 ≤ 2 ^ (i + 1) := two_le_two_pow_succ i
    omega
  refine ⟨⟨2 ^ (i + 1) - 2 + j.val, hidx_lt⟩, ?_, ?_⟩
  · unfold phaseTime
    have h2' : 2 ≤ 2 ^ (i + 1) := two_le_two_pow_succ i
    change 2 ^ (i + 1) - 2 + j.val < 2 ^ (i + 1 + 1) - 2
    have h2'' : 2 ^ (i + 1 + 1) = 2 ^ (i + 1) * 2 := Nat.pow_succ 2 (i + 1)
    omega
  · simp only [binaryTreeOrder]
    have h2' : 2 ≤ 2 ^ (i + 1) := two_le_two_pow_succ i
    have hv_eq : (⟨(⟨2 ^ (i + 1) - 2 + j.val, hidx_lt⟩ : Fin (binTreeEdgeCount d)).val + 1,
        by dsimp only [binTreeVertCount]; omega⟩ : Fin (binTreeVertCount d)) =
        layerVert d (i + 1) hi j := by
      apply Fin.ext
      change 2 ^ (i + 1) - 2 + j.val + 1 = 2 ^ (i + 1) - 1 + j.val
      omega
    rw [hv_eq, binParent_layerVert_succ]

/-! ### Optimal Offline Cover Bound `eq:opt` (Lines 695–707) -/

private lemma geom_even_odd_bound (i : ℕ) :
    3 * ∑ j ∈ (Finset.range i).filter (fun j ↦ j % 2 = (i - 1) % 2), 2 ^ j ≤ 2 ^ (i + 1) := by
  induction i using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp
    | 1 => decide
    | 2 =>
      have hset : (Finset.range 2).filter (fun j ↦ j % 2 = 1 % 2) = {1} := by decide
      rw [hset]; norm_num
    | k + 3 =>
      have hih := ih (k + 1) (by omega)
      have hsplit : (Finset.range (k + 3)).filter (fun j ↦ j % 2 = (k + 2) % 2) =
          insert (k + 2) ((Finset.range (k + 1)).filter (fun j ↦ j % 2 = k % 2)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
        constructor
        · rintro ⟨hjl, hmod⟩
          by_cases hjk : j = k + 2
          · exact Or.inl hjk
          · right
            have hne : j ≠ k + 1 := by omega
            exact ⟨by omega, by omega⟩
        · rintro (rfl | ⟨hjl, hmod⟩)
          · exact ⟨by omega, rfl⟩
          · exact ⟨by omega, by omega⟩
      have hnotin : k + 2 ∉ (Finset.range (k + 1)).filter (fun j ↦ j % 2 = k % 2) := by
        simp only [Finset.mem_filter, Finset.mem_range]
        omega
      rw [show k + 1 - 1 = k by omega] at hih
      rw [show k + 3 - 1 = k + 2 by omega]
      rw [hsplit, Finset.sum_insert hnotin, mul_add]
      have hpow1 : 2 ^ (k + 1 + 1) = 2 ^ (k + 2) := rfl
      rw [hpow1] at hih
      have hpow2 : 2 ^ (k + 3 + 1) = 4 * 2 ^ (k + 2) := by ring
      omega

/-- **Section 3.2, Equation `eq:opt` (lines 695–707)**:
After phase `i` (`1 ≤ i ≤ d`), the optimal fractional vertex cover weight satisfies
`optFrac G_{phase i} ≤ 2^(i+1) / 3`. -/
theorem binaryTree_opt_le (d i : ℕ) (hi1 : 1 ≤ i) (hid : i ≤ d) :
    optFrac ((binaryTreeOrder d).prefixGraph (phaseTime i)) ≤ (2 ^ (i + 1) : ℝ) / 3 := by
  -- Cover consists of all vertices in layers j < i with j % 2 = (i - 1) % 2
  let layers : Finset ℕ := (Finset.range i).filter fun j ↦ j % 2 = (i - 1) % 2
  let C : Finset (Fin (binTreeVertCount d)) :=
    layers.biUnion fun j ↦
      if hj : j ≤ d then Finset.univ.image (layerVert d j hj) else ∅
  have hcov : ((binaryTreeOrder d).prefixGraph (phaseTime i)).IsVertexCover (C : Set _) := by
    intro u v hadj
    rw [(binaryTreeOrder d).prefixGraph_adj_iff] at hadj
    obtain ⟨t, ht, het⟩ := hadj
    -- Vertex w := t + 1 satisfies 1 ≤ w < 2^(i+1) - 1, so w lies in some layer ℓ with 1 ≤ ℓ ≤ i
    set w : Fin (binTreeVertCount d) := ⟨t.val + 1, by unfold binTreeVertCount; omega⟩
    have hw_pos : 1 ≤ w.val := Nat.succ_le_succ (Nat.zero_le _)
    have hw_lt : w.val < 2 ^ (i + 1) - 1 := by
      have : phaseTime i = 2 ^ (i + 1) - 2 := rfl
      have h2 := two_le_two_pow_succ i
      simp only [w]
      omega
    -- Find the layer ℓ of w: ℓ = Nat.log 2 (w.val + 1)
    set ℓ := Nat.log 2 (w.val + 1)
    have hℓ_lo : 2 ^ ℓ ≤ w.val + 1 := Nat.pow_log_le_self 2 (by omega)
    have hℓ_hi : w.val + 1 < 2 ^ (ℓ + 1) := Nat.lt_pow_succ_log_self (by norm_num) (w.val + 1)
    have hℓ_pos : 1 ≤ ℓ := by
      have : 2 ≤ w.val + 1 := by omega
      exact (Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr (by simpa using this)
    have hℓ_le : ℓ ≤ i := by
      by_contra hgt
      have hge : i + 1 ≤ ℓ := by omega
      have hpow : 2 ^ (i + 1) ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by norm_num) hge
      omega
    have hw_eq : w = layerVert d ℓ (le_trans hℓ_le hid)
        ⟨w.val + 1 - 2 ^ ℓ, by
          have h2 : 2 ^ (ℓ + 1) = 2 ^ ℓ * 2 := Nat.pow_succ 2 ℓ
          omega⟩ := by
      apply Fin.ext
      simp only [layerVert]
      have h1 : 1 ≤ 2 ^ ℓ := Nat.one_le_two_pow
      omega
    have hpw_eq : binParent d w = layerVert d (ℓ - 1) (by omega)
        ⟨(w.val + 1 - 2 ^ ℓ) / 2, by
          have h2 : 2 ^ ℓ = 2 ^ (ℓ - 1) * 2 := by
            have : ℓ = (ℓ - 1) + 1 := by omega
            conv_lhs => rw [this, Nat.pow_succ]
          have h2' : 2 ^ (ℓ + 1) = 2 ^ ℓ * 2 := Nat.pow_succ 2 ℓ
          omega⟩ := by
      have hstep : ℓ = (ℓ - 1) + 1 := by omega
      have h1 : 1 ≤ 2 ^ (ℓ - 1) := Nat.one_le_two_pow
      have h2 : 2 ^ ℓ = 2 ^ (ℓ - 1) * 2 := by conv_lhs => rw [hstep, Nat.pow_succ]
      apply Fin.ext
      simp only [binParent, layerVert]
      omega
    -- Either ℓ - 1 ∈ layers (so binParent d w ∈ C) or ℓ ∈ layers (so w ∈ C)
    have hmem_one : binParent d w ∈ C ∨ w ∈ C := by
      by_cases hpar : (ℓ - 1) % 2 = (i - 1) % 2
      · left
        have hlay : ℓ - 1 ∈ layers := by
          simp only [layers, Finset.mem_filter, Finset.mem_range]
          exact ⟨by omega, hpar⟩
        simp only [C, Finset.mem_biUnion]
        refine ⟨ℓ - 1, hlay, ?_⟩
        have hle' : ℓ - 1 ≤ d := by omega
        simp only [hle', ↓reduceDIte, Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨_, hpw_eq.symm⟩
      · right
        have hℓ_lt : ℓ < i := by
          by_contra hge
          have : ℓ = i := by omega
          exact hpar (by rw [this])
        have hlay : ℓ ∈ layers := by
          simp only [layers, Finset.mem_filter, Finset.mem_range]
          exact ⟨hℓ_lt, by omega⟩
        simp only [C, Finset.mem_biUnion]
        refine ⟨ℓ, hlay, ?_⟩
        have hle' : ℓ ≤ d := le_trans hℓ_le hid
        simp only [hle', ↓reduceDIte, Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨_, hw_eq.symm⟩
    have het' : s(binParent d w, w) = s(u, v) := het
    rcases Sym2.eq_iff.mp het' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← h1, ← h2]; exact hmem_one
    · rw [← h1, ← h2]; exact hmem_one.symm
  have hcard_le : C.card ≤ ∑ j ∈ layers, 2 ^ j := by
    calc
      C.card ≤
          ∑ j ∈ layers, (if hj : j ≤ d then Finset.univ.image (layerVert d j hj) else ∅).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ j ∈ layers, 2 ^ j := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        split_ifs with hjd
        · exact (Finset.card_image_le).trans (by simp)
        · exact Nat.zero_le _
  have hnat : 3 * C.card ≤ 2 ^ (i + 1) :=
    (Nat.mul_le_mul_left 3 hcard_le).trans (geom_even_odd_bound i)
  have hopt_le : optFrac ((binaryTreeOrder d).prefixGraph (phaseTime i)) ≤ (C.card : ℝ) :=
    optFrac_le_card_of_isVertexCover hcov
  have hreal : (3 : ℝ) * (C.card : ℝ) ≤ (2 ^ (i + 1) : ℝ) := by exact_mod_cast hnat
  linarith

/-! ### Primal LP `(LP)`, Dual LP `(D)`, and Weak Duality (Lines 734–774) -/

/-- Feasibility of `(ρ, α, β)` in the primal linear program `(LP)` (lines 735–741). -/
def PrimalFeasible (d : ℕ) (ρ : ℝ) (α : Fin (d + 1) → ℝ) (β : Fin d → ℝ) : Prop :=
  0 ≤ ρ ∧ (∀ i, 0 ≤ α i) ∧ (∀ i, 0 ≤ β i) ∧
  (∀ i : Fin d, α ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ≤ β i) ∧
  (∀ i : Fin d, 1 ≤ α ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ + β i) ∧
  (∀ i : Fin d,
    (3 / 2 : ℝ) * α ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ +
      ∑ j : Fin d, (if j.val ≤ i.val then (3 / (2 ^ (i.val + 2 - j.val) : ℝ)) * β j else 0) ≤ ρ)

/-- Feasibility of `(a, b, c)` in the dual linear program `(D)` (lines 745–752). -/
def DualFeasible (d : ℕ) (a b c : Fin d → ℝ) : Prop :=
  (∀ i, 0 ≤ a i) ∧ (∀ i, 0 ≤ b i) ∧ (∀ i, 0 ≤ c i) ∧
  (∑ j : Fin d, c j ≤ 1) ∧
  (∀ i : Fin d,
    b i - (3 / 2 : ℝ) * c i ≤ if h : i.val + 1 < d then a ⟨i.val + 1, h⟩ else 0) ∧
  (∀ i : Fin d,
    a i + b i ≤
      ∑ j : Fin d, if i.val ≤ j.val then (3 / (2 ^ (j.val + 2 - i.val) : ℝ)) * c j else 0)

/-- **Weak LP duality** between `(LP)` and `(D)` (lines 743–752):
for any primal-feasible `(ρ, α, β)` and dual-feasible `(a, b, c)`, `∑ i, b i ≤ ρ`. -/
theorem lp_weak_duality {d : ℕ} {ρ : ℝ} {α : Fin (d + 1) → ℝ} {β a b c : Fin d → ℝ}
    (hp : PrimalFeasible d ρ α β) (hd : DualFeasible d a b c) :
    ∑ i : Fin d, b i ≤ ρ := by
  obtain ⟨hρ, hα_nn, hβ_nn, hinc, hcov, hcomp⟩ := hp
  obtain ⟨ha_nn, hb_nn, hc_nn, hcsum, hda, hdb⟩ := hd
  -- Step 1: ∑ b_i ≤ ∑ b_i (α_{i+1} + β_i) + ∑ a_i (β_i - α_i)
  have h1 : ∑ i : Fin d, b i ≤
      (∑ i : Fin d, b i * α ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) +
      (∑ i : Fin d, b i * β i) +
      (∑ i : Fin d, a i * (β i - α ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) := by
    have hcov_sum : ∑ i : Fin d, b i ≤
        ∑ i : Fin d, (b i * α ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ + b i * β i) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have := mul_le_mul_of_nonneg_left (hcov i) (hb_nn i)
      linarith
    have hinc_sum : 0 ≤ ∑ i : Fin d, a i * (β i - α ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (ha_nn i) (sub_nonneg.mpr (hinc i))
    rw [Finset.sum_add_distrib] at hcov_sum
    linarith
  -- Step 2: Re-index a_i * α_i to align with α_{i+1} (dropping a_0 * α_0 ≥ 0)
  have hshift :
      ∑ i : Fin d,
        (if h : i.val + 1 < d then a ⟨i.val + 1, h⟩ else 0) *
          α ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ ≤
      ∑ i : Fin d, a i * α ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ := by
    cases d with
    | zero => simp
    | succ d' =>
      have hsplit : ∑ i : Fin (d' + 1), a i * α ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ =
          a 0 * α 0 + ∑ i : Fin d', a i.succ * α ⟨i.val + 1, by omega⟩ :=
        Fin.sum_univ_succ _
      have hlhs : ∑ i : Fin (d' + 1),
          (if h : i.val + 1 < d' + 1 then a ⟨i.val + 1, h⟩ else 0) *
            α ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ =
          ∑ i : Fin d', a i.succ * α ⟨i.val + 1, by omega⟩ := by
        rw [Fin.sum_univ_castSucc]
        have hlast : ¬ ((Fin.last d').val + 1 < d' + 1) := by simp
        simp only [hlast, ↓reduceDIte, zero_mul, add_zero]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hlt : (Fin.castSucc i).val + 1 < d' + 1 := by simp [i.isLt]
        simp only [hlt, ↓reduceDIte]
        rfl
      rw [hsplit, hlhs]
      have h0 : 0 ≤ a 0 * α 0 := mul_nonneg (ha_nn 0) (hα_nn 0)
      linarith
  -- Step 3: Apply dual constraints for α_{i+1} and β_i
  have hα_term :
      ∑ i : Fin d, b i * α ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ -
      ∑ i : Fin d, a i * α ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ≤
      ∑ i : Fin d, c i * ((3 / 2 : ℝ) * α ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) := by
    have hstep : ∑ i : Fin d,
        (b i - (if h : i.val + 1 < d then a ⟨i.val + 1, h⟩ else 0)) *
          α ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ ≤
        ∑ i : Fin d, c i * ((3 / 2 : ℝ) * α ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hdi : b i - (if h : i.val + 1 < d then a ⟨i.val + 1, h⟩ else 0) ≤ (3 / 2 : ℝ) * c i := by
        linarith [hda i]
      have hmul := mul_le_mul_of_nonneg_right hdi (hα_nn ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
      linarith
    have hsub_sum :
        ∑ i : Fin d,
          (b i - (if h : i.val + 1 < d then a ⟨i.val + 1, h⟩ else 0)) *
            α ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ =
        (∑ i : Fin d, b i * α ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) -
        ∑ i : Fin d,
          (if h : i.val + 1 < d then a ⟨i.val + 1, h⟩ else 0) *
            α ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    linarith
  have hβ_term :
      ∑ i : Fin d, (a i + b i) * β i ≤
      ∑ j : Fin d, c j *
        (∑ i : Fin d, if i.val ≤ j.val then (3 / (2 ^ (j.val + 2 - i.val) : ℝ)) * β i else 0) := by
    calc
      ∑ i : Fin d, (a i + b i) * β i
          ≤ ∑ i : Fin d,
              (∑ j : Fin d, if i.val ≤ j.val then
                (3 / (2 ^ (j.val + 2 - i.val) : ℝ)) * c j else 0) * β i :=
            Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hdb i) (hβ_nn i)
      _ = ∑ i : Fin d, ∑ j : Fin d,
            if i.val ≤ j.val then (3 / (2 ^ (j.val + 2 - i.val) : ℝ)) * c j * β i else 0 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
      _ = ∑ j : Fin d, ∑ i : Fin d,
            if i.val ≤ j.val then (3 / (2 ^ (j.val + 2 - i.val) : ℝ)) * c j * β i else 0 :=
          Finset.sum_comm
      _ = ∑ j : Fin d, c j *
            (∑ i : Fin d, if i.val ≤ j.val then
              (3 / (2 ^ (j.val + 2 - i.val) : ℝ)) * β i else 0) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring
  -- Step 4: Combine with primal constraint (3) and ∑ c_j ≤ 1
  have hβ_rearr :
      (∑ i : Fin d, b i * β i) +
      (∑ i : Fin d, a i * (β i - α ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) =
      (∑ i : Fin d, (a i + b i) * β i) -
      ∑ i : Fin d, a i * α ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ := by
    have : ∑ i : Fin d, a i * (β i - α ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) =
        (∑ i : Fin d, a i * β i) - ∑ i : Fin d, a i * α ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    have hadd : (∑ i : Fin d, b i * β i) + (∑ i : Fin d, a i * β i) =
        ∑ i : Fin d, (a i + b i) * β i := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    linarith
  have hcomp_sum :
      (∑ i : Fin d, c i * ((3 / 2 : ℝ) * α ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)) +
      (∑ j : Fin d, c j *
        (∑ i : Fin d, if i.val ≤ j.val then
          (3 / (2 ^ (j.val + 2 - i.val) : ℝ)) * β i else 0)) ≤
      (∑ j : Fin d, c j) * ρ := by
    rw [← Finset.sum_add_distrib, Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hmul := mul_le_mul_of_nonneg_left (hcomp j) (hc_nn j)
    linarith
  have hfinal : (∑ j : Fin d, c j) * ρ ≤ ρ := by
    have := mul_le_mul_of_nonneg_right hcsum hρ
    linarith
  linarith

private lemma geom_half_telescope (m : ℕ) :
    (∑ k ∈ Finset.range m, (1 / (2 ^ (k + 1) : ℝ))) + (1 / (2 ^ m : ℝ)) = 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hstep : (1 / (2 ^ (m + 1) : ℝ)) + (1 / (2 ^ (m + 1) : ℝ)) = 1 / (2 ^ m : ℝ) := by
      rw [pow_succ]
      have hpos : (2 ^ m : ℝ) ≠ 0 := by positivity
      field_simp
      ring
    linarith

/-- Explicit dual solution from Section 3.2 (line 754) achieving objective `3d / (2(d + 1))`. -/
theorem dual_explicit_lower_bound {d : ℕ} (hd : 1 ≤ d) {ρ : ℝ}
    {α : Fin (d + 1) → ℝ} {β : Fin d → ℝ} (hp : PrimalFeasible d ρ α β) :
    (3 * d : ℝ) / (2 * (d + 1)) ≤ ρ := by
  let a : Fin d → ℝ := fun _ ↦ 0
  let b : Fin d → ℝ := fun _ ↦ (3 : ℝ) / (2 * ((d : ℝ) + 1))
  let c : Fin d → ℝ := fun i ↦
    if i.val + 1 = d then (2 : ℝ) / ((d : ℝ) + 1) else (1 : ℝ) / ((d : ℝ) + 1)
  have hd_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hfeas : DualFeasible d a b c := by
    refine ⟨fun _ ↦ le_rfl, fun _ ↦ by dsimp only [b]; positivity, fun i ↦ ?_, ?_, ?_, ?_⟩
    · dsimp only [c]; split_ifs <;> positivity
    · -- ∑ c_j = 1
      have hcsum : ∑ j : Fin d, c j = 1 := by
        have hlast : (⟨d - 1, by omega⟩ : Fin d) ∈ Finset.univ := Finset.mem_univ _
        have hsplit : ∑ j : Fin d, c j =
            c ⟨d - 1, by omega⟩ +
            ∑ j ∈ Finset.univ.erase ⟨d - 1, by omega⟩, c j :=
          (Finset.add_sum_erase Finset.univ c hlast).symm
        rw [hsplit]
        have hlast_val : c ⟨d - 1, by omega⟩ = 2 / ((d : ℝ) + 1) := by
          dsimp only [c]; simp [show d - 1 + 1 = d by omega]
        have herase_val : ∑ j ∈ Finset.univ.erase ⟨d - 1, by omega⟩, c j =
            ((d - 1 : ℕ) : ℝ) * (1 / ((d : ℝ) + 1)) := by
          have hconst : ∀ j ∈ Finset.univ.erase (⟨d - 1, by omega⟩ : Fin d),
              c j = 1 / ((d : ℝ) + 1) := by
            intro j hj
            have hne : j ≠ ⟨d - 1, by omega⟩ := (Finset.mem_erase.mp hj).1
            have hne' : j.val + 1 ≠ d := fun h ↦ hne (Fin.ext (by dsimp only; omega))
            dsimp only [c]; simp [hne']
          rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_erase_of_mem hlast,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [hlast_val, herase_val]
        have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
          rw [Nat.cast_sub hd, Nat.cast_one]
        rw [hcast]
        field_simp
        ring
      exact hcsum.le
    · -- b_i - (3/2) c_i ≤ a_{i+1} = 0
      intro i
      have ha0 : (if h : i.val + 1 < d then a ⟨i.val + 1, h⟩ else 0) = 0 := by
        split_ifs <;> rfl
      rw [ha0]
      dsimp only [b, c]
      split_ifs
      · have hval : (3 : ℝ) / (2 * ((d : ℝ) + 1)) - 3 / 2 * (2 / ((d : ℝ) + 1)) =
            -((3 : ℝ) / (2 * ((d : ℝ) + 1))) := by field_simp; ring
        rw [hval]
        have hpos : (0 : ℝ) ≤ (3 : ℝ) / (2 * ((d : ℝ) + 1)) := by positivity
        linarith
      · have hval : (3 : ℝ) / (2 * ((d : ℝ) + 1)) - 3 / 2 * (1 / ((d : ℝ) + 1)) = 0 := by
          field_simp; ring
        linarith
    · -- a_i + b_i ≤ ∑_{j ≥ i} (3 / 2^(j+2-i)) c_j (lines 755–765)
      intro i
      dsimp only [a, b]
      rw [zero_add]
      -- Compute the RHS explicitly as equality = 3 / (2 * (d + 1))!
      set m := d - 1 - i.val
      have hm_eq : i.val + m = d - 1 := by omega
      have hlast_mem : (⟨d - 1, by omega⟩ : Fin d) ∈ Finset.univ := Finset.mem_univ _
      have hrhs_eq :
          (∑ j : Fin d, if i.val ≤ j.val then (3 / (2 ^ (j.val + 2 - i.val) : ℝ)) * c j else 0) =
          (3 : ℝ) / (2 * ((d : ℝ) + 1)) *
            ((∑ k ∈ Finset.range m, (1 / (2 ^ (k + 1) : ℝ))) + (1 / (2 ^ m : ℝ))) := by
        -- Peel off j = d - 1
        rw [← Finset.add_sum_erase Finset.univ _ hlast_mem]
        have hlast_cond : i.val ≤ (⟨d - 1, by omega⟩ : Fin d).val := by simp; omega
        have hlast_c : c ⟨d - 1, by omega⟩ = 2 / ((d : ℝ) + 1) := by
          dsimp only [c]; simp [show d - 1 + 1 = d by omega]
        have hlast_term :
            (if i.val ≤ (⟨d - 1, by omega⟩ : Fin d).val then
              (3 / (2 ^ ((⟨d - 1, by omega⟩ : Fin d).val + 2 - i.val) : ℝ)) *
                c ⟨d - 1, by omega⟩
            else 0) =
            (3 : ℝ) / (2 * ((d : ℝ) + 1)) * (1 / (2 ^ m : ℝ)) := by
          simp only [hlast_cond, ↓reduceIte, hlast_c]
          have hexp : d - 1 + 2 - i.val = m + 2 := by omega
          rw [hexp, pow_succ, pow_succ]
          have hpow0 : (2 ^ m : ℝ) ≠ 0 := by positivity
          field_simp
        -- Match the remaining sum over j ∈ [i, d - 2] with k ∈ range m via k = j - i
        have hrest_eq :
            (∑ j ∈ Finset.univ.erase (⟨d - 1, by omega⟩ : Fin d),
              if i.val ≤ j.val then (3 / (2 ^ (j.val + 2 - i.val) : ℝ)) * c j else 0) =
            (3 : ℝ) / (2 * ((d : ℝ) + 1)) *
              (∑ k ∈ Finset.range m, (1 / (2 ^ (k + 1) : ℝ))) := by
          rw [Finset.mul_sum]
          rw [← Finset.sum_filter]
          refine Finset.sum_bij (fun j _ ↦ j.val - i.val) ?_ ?_ ?_ ?_
          · intro j hj
            simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at hj
            have hne : j.val ≠ d - 1 := fun h ↦ hj.1 (Fin.ext h)
            simp only [Finset.mem_range]
            omega
          · intro j₁ hj₁ j₂ hj₂ hEq
            simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at hj₁ hj₂
            exact Fin.ext (by omega)
          · intro k hk
            simp only [Finset.mem_range] at hk
            refine ⟨⟨i.val + k, by omega⟩, ?_, by simp⟩
            simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
            exact ⟨fun h ↦ by have := congrArg Fin.val h; simp at this; omega, by omega⟩
          · intro j hj
            simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at hj
            have hne : j.val + 1 ≠ d := fun h ↦ hj.1 (Fin.ext (by dsimp only; omega))
            have hcj : c j = 1 / ((d : ℝ) + 1) := by dsimp only [c]; simp [hne]
            rw [hcj]
            have hexp : j.val + 2 - i.val = (j.val - i.val + 1) + 1 := by omega
            rw [hexp, pow_succ]
            have hpow0 : (2 ^ (j.val - i.val + 1) : ℝ) ≠ 0 := by positivity
            field_simp
        rw [hlast_term, hrest_eq]
        ring
      rw [hrhs_eq, geom_half_telescope m, mul_one]
  have hweak := lp_weak_duality hp hfeas
  have hobj : ∑ i : Fin d, b i = (3 * d : ℝ) / (2 * (d + 1)) := by
    simp only [b, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  linarith

/-! ### Finite-Depth Lower Bound and Theorem `thm:lower-bound` (Lines 683–774) -/

/-- **Section 3.2, Finite-Depth Lower Bound (line 773)**:
For every depth `d ≥ 1`, any `ρ`-competitive valid incremental fractional vertex cover of the
depth-`d` complete binary tree revealed layer-by-layer satisfies `3d / (2(d + 1)) ≤ ρ`. -/
theorem fractional_incremental_lower_bound_depth {d : ℕ} (hd : 1 ≤ d)
    {f : Fin (binTreeEdgeCount d + 1) → Fin (binTreeVertCount d) → ℝ} {ρ : ℝ}
    (hinc : IsIncrementalFracVertexCover (binaryTreeOrder d) f)
    (hcomp : IsCompetitive (binaryTreeOrder d) f ρ) :
    (3 * d : ℝ) / (2 * (d + 1)) ≤ ρ := by
  obtain ⟨hcov, hmono⟩ := isIncrementalFracVertexCover_iff.mp hinc
  have hcomp' := isCompetitive_iff.mp hcomp
  let layerSum (t : Fin (binTreeEdgeCount d + 1)) (i : ℕ) (hi : i ≤ d) : ℝ :=
    ∑ j : Fin (2 ^ i), f t (layerVert d i hi j)
  let α : Fin (d + 1) → ℝ := fun i ↦
    layerSum (phaseFin d i) i.val (Nat.lt_succ_iff.mp i.isLt) / (2 ^ i.val : ℝ)
  let β : Fin d → ℝ := fun i ↦
    layerSum (phaseFin d ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) i.val (le_of_lt i.isLt) /
      (2 ^ i.val : ℝ)
  have hf_nn : ∀ t v, 0 ≤ f t v := fun t v ↦ (hcov t).nonneg v
  have hρ_nn : 0 ≤ ρ := by
    have ht1 : 1 ≤ (phaseFin d ⟨1, by omega⟩).val := by
      simp [phaseFin, phaseTime]
    have h1 := hcomp' (phaseFin d ⟨1, by omega⟩) ht1
    have hopt_pos := (binaryTreeOrder d).optFrac_prefixGraph_pos ht1
    have hwt_nn : 0 ≤ fracVertexCoverWeight (f (phaseFin d ⟨1, by omega⟩)) :=
      fracVertexCoverWeight_nonneg (hcov _)
    nlinarith
  have hprimal : PrimalFeasible d ρ α β := by
    refine ⟨hρ_nn, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
    · dsimp only [α, layerSum]
      exact div_nonneg (Finset.sum_nonneg fun j _ ↦ hf_nn _ _) (by positivity)
    · dsimp only [β, layerSum]
      exact div_nonneg (Finset.sum_nonneg fun j _ ↦ hf_nn _ _) (by positivity)
    · -- α_i ≤ β_i (eq:incremental, line 713)
      dsimp only [α, β, layerSum]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hle : phaseFin d ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ≤
          phaseFin d ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ := by
        change phaseTime i.val ≤ phaseTime (i.val + 1)
        unfold phaseTime
        have : 2 ^ (i.val + 1) ≤ 2 ^ (i.val + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      exact hmono hle _
    · -- 1 ≤ α_{i+1} + β_i (eq:covering, line 717)
      dsimp only [α, β, layerSum]
      set t := phaseFin d ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
      have hsum_cov : (2 ^ (i.val + 1) : ℝ) ≤
          (∑ j : Fin (2 ^ (i.val + 1)), f t (layerVert d (i.val + 1) i.isLt j)) +
          2 * ∑ k : Fin (2 ^ i.val), f t (layerVert d i.val (le_of_lt i.isLt) k) := by
        -- Sum 1 ≤ f t (parent v) + f t v over all j : Fin (2^(i+1))
        have hstep : (2 ^ (i.val + 1) : ℝ) ≤
            ∑ j : Fin (2 ^ (i.val + 1)),
              (f t (layerVert d i.val (le_of_lt i.isLt) ⟨j.val / 2, by
                have hj := j.isLt; have h2 : 2 ^ (i.val + 1) = 2 ^ i.val * 2 := Nat.pow_succ 2 i.val
                omega⟩) +
              f t (layerVert d (i.val + 1) i.isLt j)) := by
          have hcard : (2 ^ (i.val + 1) : ℝ) = ∑ _j : Fin (2 ^ (i.val + 1)), (1 : ℝ) := by
            simp
          rw [hcard]
          refine Finset.sum_le_sum fun j _ ↦ ?_
          exact (hcov t).cover (layerVert_adj_in_phase d i.val i.isLt j)
        rw [Finset.sum_add_distrib] at hstep
        -- Show ∑ j : Fin (2^(i+1)), g (j/2) = 2 * ∑ k : Fin (2^i), g k
        have hdouble :
            (∑ j : Fin (2 ^ (i.val + 1)),
              f t (layerVert d i.val (le_of_lt i.isLt) ⟨j.val / 2, by
                have hj := j.isLt; have h2 : 2 ^ (i.val + 1) = 2 ^ i.val * 2 := Nat.pow_succ 2 i.val
                omega⟩)) =
            2 * ∑ k : Fin (2 ^ i.val), f t (layerVert d i.val (le_of_lt i.isLt) k) := by
          let g : Fin (2 ^ i.val) → ℝ := fun k ↦ f t (layerVert d i.val (le_of_lt i.isLt) k)
          have heq : (∑ j : Fin (2 ^ (i.val + 1)),
              g ⟨j.val / 2, by
                have hj := j.isLt; have h2 : 2 ^ (i.val + 1) = 2 ^ i.val * 2 := Nat.pow_succ 2 i.val
                omega⟩) =
              ∑ p : Fin (2 ^ i.val) × Fin 2, g p.1 := by
            let e : Fin (2 ^ (i.val + 1)) ≃ Fin (2 ^ i.val) × Fin 2 :=
              { toFun := fun j ↦ (⟨j.val / 2, by
                  have hj := j.isLt
                  have h2 : 2 ^ (i.val + 1) = 2 ^ i.val * 2 := Nat.pow_succ 2 i.val
                  omega⟩, ⟨j.val % 2, Nat.mod_lt _ (by norm_num)⟩)
                invFun := fun p ↦ ⟨2 * p.1.val + p.2.val, by
                  have h2 : 2 ^ (i.val + 1) = 2 ^ i.val * 2 := Nat.pow_succ 2 i.val
                  have hp1 := p.1.isLt
                  have hp2 := p.2.isLt
                  omega⟩
                left_inv := fun j ↦ Fin.ext (by change 2 * (j.val / 2) + j.val % 2 = j.val; omega)
                right_inv := fun p ↦ Prod.ext
                  (Fin.ext (by
                    have hp2 := p.2.isLt
                    change (2 * p.1.val + p.2.val) / 2 = p.1.val; omega))
                  (Fin.ext (by
                    have hp2 := p.2.isLt
                    change (2 * p.1.val + p.2.val) % 2 = p.2.val; omega)) }
            exact Fintype.sum_equiv e _ _ fun j ↦ rfl
          rw [heq, Fintype.sum_prod_type]
          simp [g, Finset.mul_sum, two_mul]
        linarith
      have hpos : (0 : ℝ) < (2 ^ (i.val + 1) : ℝ) := by positivity
      have hpow_eq : (2 ^ (i.val + 1) : ℝ) = 2 * (2 ^ i.val : ℝ) := by rw [pow_succ]; ring
      rw [hpow_eq] at hsum_cov ⊢
      have hpos0 : (0 : ℝ) < (2 ^ i.val : ℝ) := by positivity
      have hdiv :=
        (div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < 2 * (2 ^ i.val : ℝ))).mpr hsum_cov
      have hsimp1 : (2 * (2 ^ i.val : ℝ)) / (2 * (2 ^ i.val : ℝ)) = 1 := by field_simp
      have hsimp2 :
          ((∑ j : Fin (2 ^ (i.val + 1)), f t (layerVert d (i.val + 1) i.isLt j)) +
            2 * ∑ k : Fin (2 ^ i.val), f t (layerVert d i.val (le_of_lt i.isLt) k)) /
            (2 * (2 ^ i.val : ℝ)) =
          (∑ j : Fin (2 ^ (i.val + 1)), f t (layerVert d (i.val + 1) i.isLt j)) /
            (2 * (2 ^ i.val : ℝ)) +
          (∑ k : Fin (2 ^ i.val), f t (layerVert d i.val (le_of_lt i.isLt) k)) /
            (2 ^ i.val : ℝ) := by
        field_simp
      linarith
    · -- Competitive ratio inequality at phase i + 1 (eq:comp, lines 722–732)
      set t := phaseFin d ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
      have ht_ge1 : 1 ≤ t.val := by
        change 1 ≤ phaseTime (i.val + 1)
        unfold phaseTime
        have h2 : 4 ≤ 2 ^ (i.val + 1 + 1) := by
          have : 2 ^ 2 ≤ 2 ^ (i.val + 1 + 1) :=
            Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        omega
      have halg_ge :
          (2 ^ (i.val + 1) : ℝ) * α ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ +
          ∑ j : Fin d, (if j.val ≤ i.val then (2 ^ j.val : ℝ) * β j else 0) ≤
          fracVertexCoverWeight (f t) := by
        -- Lower-bound total weight ∑ v, f t v by disjoint sum over layers 0, ..., i + 1
        rw [fracVertexCoverWeight_eq_sum]
        let laySet (ℓ : ℕ) (hℓ : ℓ ≤ d) : Finset (Fin (binTreeVertCount d)) :=
          Finset.univ.image (layerVert d ℓ hℓ)
        have hlay_sum : ∀ (ℓ : ℕ) (hℓ : ℓ ≤ d),
            ∑ v ∈ laySet ℓ hℓ, f t v = layerSum t ℓ hℓ := by
          intro ℓ hℓ
          dsimp only [laySet, layerSum]
          rw [Finset.sum_image]
          intro a _ b _ hab
          exact Fin.ext (layerVert_injective d hℓ hℓ hab).2
        have hdisj : Set.PairwiseDisjoint (Finset.range (i.val + 2) : Set ℕ)
            (fun ℓ ↦ if hℓ : ℓ ≤ d then laySet ℓ hℓ else ∅) := by
          intro ℓ₁ hℓ₁ ℓ₂ hℓ₂ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro v hv1 hv2
          dsimp only at hv1 hv2
          split_ifs at hv1 with h1
          · split_ifs at hv2 with h2
            · simp only [laySet, Finset.mem_image, Finset.mem_univ, true_and] at hv1 hv2
              obtain ⟨j₁, hj₁⟩ := hv1
              obtain ⟨j₂, hj₂⟩ := hv2
              exact hne (layerVert_injective d h1 h2 (hj₁.trans hj₂.symm)).1
            · exact (Finset.notMem_empty v hv2).elim
          · exact (Finset.notMem_empty v hv1).elim
        let U : Finset (Fin (binTreeVertCount d)) :=
          (Finset.range (i.val + 2)).biUnion fun ℓ ↦ if hℓ : ℓ ≤ d then laySet ℓ hℓ else ∅
        have hsub : ∑ v ∈ U, f t v ≤ ∑ v : Fin (binTreeVertCount d), f t v :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun v _ _ ↦ hf_nn t v
        rw [Finset.sum_biUnion hdisj, Finset.sum_range_succ] at hsub
        have hi1 : i.val + 1 ≤ d := i.isLt
        have htop : (if hℓ : i.val + 1 ≤ d then laySet (i.val + 1) hℓ else ∅) =
            laySet (i.val + 1) hi1 := by simp only [hi1, ↓reduceDIte]
        rw [htop, hlay_sum (i.val + 1) hi1] at hsub
        have htop_eq : (2 ^ (i.val + 1) : ℝ) * α ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ =
            layerSum t (i.val + 1) i.isLt := by
          dsimp only [α, t]
          have hpos : (2 ^ (i.val + 1) : ℝ) ≠ 0 := by positivity
          field_simp
        have hlower_le :
            (∑ j : Fin d, if j.val ≤ i.val then (2 ^ j.val : ℝ) * β j else 0) ≤
            ∑ ℓ ∈ Finset.range (i.val + 1),
              ∑ v ∈ (if hℓ : ℓ ≤ d then laySet ℓ hℓ else ∅), f t v := by
          rw [← Finset.sum_filter]
          have hbij :
              (∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ j.val ≤ i.val),
                ∑ v ∈ (if hℓ : j.val ≤ d then laySet j.val hℓ else ∅), f t v) =
              ∑ ℓ ∈ Finset.range (i.val + 1),
                ∑ v ∈ (if hℓ : ℓ ≤ d then laySet ℓ hℓ else ∅), f t v := by
            refine Finset.sum_bij (fun (j : Fin d) _ ↦ j.val) ?_ ?_ ?_ ?_
            · intro j hj
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
              exact Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
            · intro j₁ _ j₂ _ hEq; exact Fin.ext hEq
            · intro ℓ hℓ
              rw [Finset.mem_range] at hℓ
              have hi_lt : i.val < d := i.isLt
              exact ⟨⟨ℓ, by omega⟩, by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                omega, rfl⟩
            · intro j _; rfl
          rw [← hbij]
          refine Finset.sum_le_sum fun j hj ↦ ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          have hle_d : j.val ≤ d := le_of_lt j.isLt
          simp only [hle_d, ↓reduceDIte, hlay_sum j.val hle_d]
          have hβ_eq : (2 ^ j.val : ℝ) * β j =
              layerSum (phaseFin d ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) j.val hle_d := by
            dsimp only [β]
            have hpos : (2 ^ j.val : ℝ) ≠ 0 := by positivity
            field_simp
          rw [hβ_eq]
          refine Finset.sum_le_sum fun k _ ↦ ?_
          have hstep : phaseFin d ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ ≤ t := by
            change phaseTime (j.val + 1) ≤ phaseTime (i.val + 1)
            unfold phaseTime
            have : 2 ^ (j.val + 1 + 1) ≤ 2 ^ (i.val + 1 + 1) :=
              Nat.pow_le_pow_right (by norm_num) (by omega)
            omega
          exact hmono hstep _
        linarith
      -- Combine with alg_t ≤ ρ * opt_t ≤ ρ * 2^(i+2) / 3
      have halg_le : fracVertexCoverWeight (f t) ≤ ρ * ((2 ^ (i.val + 2) : ℝ) / 3) := by
        have hc := hcomp' t ht_ge1
        have ho := binaryTree_opt_le d (i.val + 1) (by omega) i.isLt
        have := mul_le_mul_of_nonneg_left ho hρ_nn
        exact hc.trans this
      have hcomb :
          (2 ^ (i.val + 1) : ℝ) * α ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ +
          ∑ j : Fin d, (if j.val ≤ i.val then (2 ^ j.val : ℝ) * β j else 0) ≤
          ρ * ((2 ^ (i.val + 2) : ℝ) / 3) :=
        halg_ge.trans halg_le
      -- Divide both sides by 2^(i+2) / 3 > 0
      have hpos : (0 : ℝ) < (2 ^ (i.val + 2) : ℝ) / 3 := by positivity
      have hdiv := (div_le_iff₀ hpos).mpr hcomb
      have hlhs_eq :
          ((2 ^ (i.val + 1) : ℝ) * α ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ +
            ∑ j : Fin d, (if j.val ≤ i.val then (2 ^ j.val : ℝ) * β j else 0)) /
            ((2 ^ (i.val + 2) : ℝ) / 3) =
          (3 / 2 : ℝ) * α ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ +
          ∑ j : Fin d, (if j.val ≤ i.val then
            (3 / (2 ^ (i.val + 2 - j.val) : ℝ)) * β j else 0) := by
        rw [add_div]
        congr 1
        · rw [show i.val + 2 = (i.val + 1) + 1 by omega, pow_succ]
          have h0 : (2 ^ (i.val + 1) : ℝ) ≠ 0 := by positivity
          field_simp
          ring
        · rw [div_eq_mul_inv, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          split_ifs with hji
          · have hexp : i.val + 2 = j.val + (i.val + 2 - j.val) := by omega
            have hpow_split : (2 ^ (i.val + 2) : ℝ) =
                (2 ^ j.val : ℝ) * (2 ^ (i.val + 2 - j.val) : ℝ) := by
              rw [← pow_add, ← hexp]
            rw [hpow_split]
            have h0 : (2 ^ j.val : ℝ) ≠ 0 := by positivity
            have h1 : (2 ^ (i.val + 2 - j.val) : ℝ) ≠ 0 := by positivity
            field_simp
          · simp
      linarith
  exact dual_explicit_lower_bound hd hprimal

/-- **Section 3.2, Theorem `thm:lower-bound` (lines 683–774)**:
Every algorithm for fractional incremental vertex cover on trees has a competitive ratio of at
least `3/2`. Stated universally: if `ρ` is achievable by some valid fractional incremental vertex
cover on every finite tree and edge presentation order (even restricting to orders whose revealed
edges stay connected at every step), then `3/2 ≤ ρ`. -/
theorem fractional_incremental_lower_bound (ρ : ℝ)
    (hach : ∀ (n : ℕ) (T : SimpleGraph (Fin n)) (m : ℕ),
      T.IsTree → ∀ (ord : EdgeOrder T m),
        ∃ f : Fin (m + 1) → Fin n → ℝ,
          IsIncrementalFracVertexCover ord f ∧ IsCompetitive ord f ρ) :
    3 / 2 ≤ ρ := by
  by_contra hlt
  push Not at hlt
  have hgap : 0 < 3 - 2 * ρ := by linarith
  obtain ⟨d, hd_gt⟩ := exists_nat_gt ((3 : ℝ) / (3 - 2 * ρ))
  have hd1 : 1 ≤ d := by
    by_contra h0
    have hd0 : d = 0 := by omega
    rw [hd0, Nat.cast_zero] at hd_gt
    have : (0 : ℝ) < 3 / (3 - 2 * ρ) := div_pos (by norm_num) hgap
    linarith
  obtain ⟨f, hinc, hcomp⟩ :=
    hach (binTreeVertCount d) (binaryTree d) (binTreeEdgeCount d)
      (binaryTree_isTree d) (binaryTreeOrder d)
  have hlb := fractional_incremental_lower_bound_depth hd1 hinc hcomp
  have hd_pos : (0 : ℝ) < 2 * ((d : ℝ) + 1) := by positivity
  have hmul : (3 * (d : ℝ)) ≤ ρ * (2 * ((d : ℝ) + 1)) :=
    (div_le_iff₀ hd_pos).mp hlb
  have hgt_mul : (3 : ℝ) < (d : ℝ) * (3 - 2 * ρ) :=
    (div_lt_iff₀ hgap).mp hd_gt
  linarith

/-! ### Vertex Arrival Model Remark (Section 3.2, Remark @ lines 776–779) -/

/-- The graph revealed after the first `t` vertices arrive in the vertex arrival model on
`(G, vOrder)` (Remark, line 777): at step `t` (`0 ≤ t ≤ n`), all edges of `G` with both endpoints
among the first `t` vertices `{vOrder 0, ..., vOrder (t - 1)}` are present. -/
def vertexArrivalGraph {n : ℕ} (G : SimpleGraph (Fin n)) (vOrder : Fin n ≃ Fin n)
    (t : ℕ) : SimpleGraph (Fin n) :=
  SimpleGraph.fromEdgeSet
    {e ∈ G.edgeSet | ∀ u ∈ e, (vOrder.symm u).val < t}

/-- For `binaryTree d` with the layer-by-layer vertex order `Equiv.refl`, the vertex arrival graph
at step `t + 1` (after vertices `0, ..., t` arrive) is identically equal to the edge-arrival
prefix graph `(binaryTreeOrder d).prefixGraph t`. -/
theorem vertexArrivalGraph_binaryTree_eq (d t : ℕ) :
    vertexArrivalGraph (binaryTree d) (Equiv.refl _) (t + 1) =
      (binaryTreeOrder d).prefixGraph t := by
  ext u v
  rw [vertexArrivalGraph, SimpleGraph.fromEdgeSet_adj, (binaryTreeOrder d).prefixGraph_adj_iff]
  simp only [Set.mem_ofPred_eq, Equiv.refl_symm, Equiv.refl_apply, Sym2.mem_iff]
  constructor
  · rintro ⟨⟨hadj, hlt⟩, _⟩
    change (binaryTree d).Adj u v at hadj
    rw [binaryTree, SimpleGraph.parentTree_adj (binParent_lt d)] at hadj
    rcases hadj with ⟨hu0, hpu⟩ | ⟨hv0, hpv⟩
    · have hu_pos : 0 < u.val := Nat.pos_of_ne_zero fun h ↦ hu0 (Fin.ext h)
      have hu_lt : u.val < t + 1 := hlt u (Or.inl rfl)
      have hu_m : u.val - 1 < binTreeEdgeCount d := by
        have := u.isLt; dsimp only [binTreeVertCount] at this; omega
      refine ⟨⟨u.val - 1, hu_m⟩, by dsimp only; omega, ?_⟩
      have heq : (⟨(⟨u.val - 1, hu_m⟩ : Fin (binTreeEdgeCount d)).val + 1,
          by dsimp only [binTreeVertCount]; omega⟩ : Fin (binTreeVertCount d)) = u :=
        Fin.ext (by dsimp only; omega)
      simp only [binaryTreeOrder, heq, hpu, Sym2.eq_swap]
    · have hv_pos : 0 < v.val := Nat.pos_of_ne_zero fun h ↦ hv0 (Fin.ext h)
      have hv_lt : v.val < t + 1 := hlt v (Or.inr rfl)
      have hv_m : v.val - 1 < binTreeEdgeCount d := by
        have := v.isLt; dsimp only [binTreeVertCount] at this; omega
      refine ⟨⟨v.val - 1, hv_m⟩, by dsimp only; omega, ?_⟩
      have heq : (⟨(⟨v.val - 1, hv_m⟩ : Fin (binTreeEdgeCount d)).val + 1,
          by dsimp only [binTreeVertCount]; omega⟩ : Fin (binTreeVertCount d)) = v :=
        Fin.ext (by dsimp only; omega)
      simp only [binaryTreeOrder, heq, hpv]
  · rintro ⟨i, hit, hei⟩
    have hadj : (binaryTree d).Adj u v := by
      have : s(u, v) ∈ (binaryTree d).edgeSet := hei ▸ (binaryTreeOrder d).mem_edgeSet i
      exact this
    refine ⟨⟨hadj, ?_⟩, hadj.ne⟩
    intro w hw
    have hw_mem : w ∈ (binaryTreeOrder d).edge i := hei.symm ▸ (by
      rcases hw with rfl | rfl
      · exact Sym2.mem_mk_left _ _
      · exact Sym2.mem_mk_right _ _)
    simp only [binaryTreeOrder, Sym2.mem_iff] at hw_mem
    rcases hw_mem with rfl | rfl
    · change (i.val + 1 - 1) / 2 < t + 1; omega
    · change i.val + 1 < t + 1; omega

/-- **Section 3.2, Remark (lines 776–779)**: The `3/2` lower bound also holds in the vertex arrival
model on trees, where vertices arrive one by one in an ordering `vOrder` and each arriving vertex
reveals all edges to previously arrived vertices. -/
theorem fractional_incremental_lower_bound_vertex_arrival (ρ : ℝ)
    (hach : ∀ (n : ℕ) (T : SimpleGraph (Fin n)) (vOrder : Fin n ≃ Fin n),
      T.IsTree →
        ∃ f : Fin (n + 1) → Fin n → ℝ,
          (∀ t : Fin (n + 1), IsFracVertexCover (vertexArrivalGraph T vOrder t.val) (f t)) ∧
          (∀ ⦃s t : Fin (n + 1)⦄, s ≤ t → ∀ v, f s v ≤ f t v) ∧
          (∀ t : Fin (n + 1), 2 ≤ t.val →
            fracVertexCoverWeight (f t) ≤ ρ * optFrac (vertexArrivalGraph T vOrder t.val))) :
    3 / 2 ≤ ρ := by
  by_contra hlt
  push Not at hlt
  have hgap : 0 < 3 - 2 * ρ := by linarith
  obtain ⟨d, hd_gt⟩ := exists_nat_gt ((3 : ℝ) / (3 - 2 * ρ))
  have hd1 : 1 ≤ d := by
    by_contra h0
    have hd0 : d = 0 := by omega
    rw [hd0, Nat.cast_zero] at hd_gt
    have : (0 : ℝ) < 3 / (3 - 2 * ρ) := div_pos (by norm_num) hgap
    linarith
  obtain ⟨fV, hfV_cov, hfV_mono, hfV_comp⟩ :=
    hach (binTreeVertCount d) (binaryTree d) (Equiv.refl _) (binaryTree_isTree d)
  -- Shift fV by 1 step: fE t := fV (t + 1)
  let fE : Fin (binTreeEdgeCount d + 1) → Fin (binTreeVertCount d) → ℝ :=
    fun t ↦ fV ⟨t.val + 1, by unfold binTreeVertCount; omega⟩
  have hinc : IsIncrementalFracVertexCover (binaryTreeOrder d) fE := by
    rw [isIncrementalFracVertexCover_iff]
    refine ⟨fun t ↦ ?_, fun s t hst v ↦ ?_⟩
    · rw [← vertexArrivalGraph_binaryTree_eq d t.val]
      exact hfV_cov ⟨t.val + 1, by unfold binTreeVertCount; omega⟩
    · exact hfV_mono (show (⟨s.val + 1, _⟩ : Fin (binTreeVertCount d + 1)) ≤ ⟨t.val + 1, _⟩ by
        change s.val + 1 ≤ t.val + 1; omega) v
  have hcomp : IsCompetitive (binaryTreeOrder d) fE ρ := by
    rw [isCompetitive_iff]
    intro t ht
    rw [← vertexArrivalGraph_binaryTree_eq d t.val]
    exact hfV_comp ⟨t.val + 1, by unfold binTreeVertCount; omega⟩ (by change 2 ≤ t.val + 1; omega)
  have hlb := fractional_incremental_lower_bound_depth hd1 hinc hcomp
  have hd_pos : (0 : ℝ) < 2 * ((d : ℝ) + 1) := by positivity
  have hmul : (3 * (d : ℝ)) ≤ ρ * (2 * ((d : ℝ) + 1)) := (div_le_iff₀ hd_pos).mp hlb
  have hgt_mul : (3 : ℝ) < (d : ℝ) * (3 - 2 * ρ) := (div_lt_iff₀ hgap).mp hd_gt
  linarith

end BinaryTree

end Papers.arxiv_2608_24630
