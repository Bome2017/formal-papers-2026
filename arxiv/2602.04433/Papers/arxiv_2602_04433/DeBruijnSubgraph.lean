module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris J Mitchell, Peter R Wild, "New upper
   bounds for the period of a negative orientable sequence", arXiv:2602.04433 (v3),
   https://arxiv.org/abs/2602.04433. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_04433.Symmetries
public import PaperLib.Combinatorics.Digraph.Subgraph

import Mathlib.Tactic

/-!
# De Bruijn Digraph Subgraphs for Negative Orientable Sequences

Formalization of Section 2.3 of Mitchell and Wild (*New upper bounds for the period of a
negative orientable sequence*, `arXiv:2602.04433v3`): the $n$-tuple-to-edge bridge on
`deBruijnDigraph (ZMod k) (n - 1)` (Def. 2.8), the subgraphs $B_k^-(n - 1)$ (`negDeBruijnSubgraph`,
Def. 2.9) and $B^-(S, n)$ (`negaSeqSubgraph`, Def. 2.10), Lemma 2.4 (`lemma:B-Sn_basic_properties`:
`negaSeqSubgraph_arcCount`, `negaSeqSubgraph_inDegree_eq_outDegree`,
`negaSeqSubgraph_le_negDeBruijnSubgraph`), and degree-counting formulas for `negDeBruijnSubgraph`
and `negaSeqSubgraph`.

## Source correspondence

* `Better_new_NOS_bounds_final_corrected_arXiv_w_bbl.tex`:
  Section 2.3 (Defs. 2.8–2.10, `B_k^-(n-1)`, `B^-(S, n)`, and Lemma 2.4
  `\label{lemma:B-Sn_basic_properties}`).

## Formalization notes

None for the definitions and Lemma 2.4 in this module.
-/

public section

namespace Papers.arxiv_2602_04433

open Finset

section EdgeToTupleBridge

/-- Prepend a symbol `y` to an `(n - 1)`-tuple to form an `n`-tuple (for `1 ≤ n`). -/
def prependVertex {α : Type*} {n : ℕ} (hn : 1 ≤ n) (y : α)
    (v : DeBruijnVertex α (n - 1)) : DeBruijnVertex α n :=
  DeBruijnVertex.mk (y :: v.val) (by simp [v.length_val]; omega)

/-- Definitional unfolding of `prependVertex`. -/
theorem prependVertex_def {α : Type*} {n : ℕ} (hn : 1 ≤ n) (y : α)
    (v : DeBruijnVertex α (n - 1)) :
    prependVertex hn y v =
      DeBruijnVertex.mk (y :: v.val) (by simp [v.length_val]; omega) := by rfl

/-- Underlying list of `prependVertex hn y v`. -/
@[simp] theorem prependVertex_val {α : Type*} {n : ℕ} (hn : 1 ≤ n) (y : α)
    (v : DeBruijnVertex α (n - 1)) : (prependVertex hn y v).val = y :: v.val := by rfl

/-- Taking the suffix of `prependVertex hn y v` recovers `v`. -/
@[simp] theorem suffixVertex_prependVertex {α : Type*} {n : ℕ} (hn : 1 ≤ n) (y : α)
    (v : DeBruijnVertex α (n - 1)) : suffixVertex (prependVertex hn y v) = v := by
  ext1; simp [suffixVertex_val]

/-- Entry `0` of `prependVertex hn y v` is `y`. -/
theorem prependVertex_getElem_zero {α : Type*} {n : ℕ} (hn : 1 ≤ n) (y : α)
    (v : DeBruijnVertex α (n - 1)) :
    (prependVertex hn y v).val[0]'(by rw [DeBruijnVertex.length_val]; omega) = y := by simp

/-- Entry `i + 1` of `prependVertex hn y v` is `v.val[i]`. -/
theorem prependVertex_getElem_succ {α : Type*} {n : ℕ} (hn : 1 ≤ n) (y : α)
    (v : DeBruijnVertex α (n - 1)) {i : ℕ} (hi : i + 1 < n) :
    (prependVertex hn y v).val[i + 1]'(by rw [DeBruijnVertex.length_val]; exact hi) =
      v.val[i]'(by rw [v.length_val]; omega) := by simp

/-- `prependVertex` is injective in its prepended symbol. -/
theorem prependVertex_injective {α : Type*} {n : ℕ} (hn : 1 ≤ n)
    (v : DeBruijnVertex α (n - 1)) : Function.Injective (fun y ↦ prependVertex hn y v) := by
  intro y₁ y₂ h; simpa using congrArg DeBruijnVertex.val h

/-- Any `n`-tuple (`1 ≤ n`) with `suffixVertex u = v` is `prependVertex` of `u.val[0]` and `v`. -/
theorem eq_prependVertex_of_suffixVertex_eq {α : Type*} {n : ℕ} (hn : 1 ≤ n)
    {u : DeBruijnVertex α n} {v : DeBruijnVertex α (n - 1)} (hs : suffixVertex u = v) :
    prependVertex hn (u.val[0]'(by rw [u.length_val]; omega)) v = u := by
  ext1
  refine List.ext_getElem (by simp [v.length_val, u.length_val]; omega) fun i hi _ ↦ ?_
  rw [DeBruijnVertex.length_val] at hi
  cases i with
  | zero => exact prependVertex_getElem_zero hn _ v
  | succ i => rw [prependVertex_getElem_succ hn _ v hi, ← hs, suffixVertex_getElem u (by omega)]

/-- Append a symbol `x` to an `(n - 1)`-tuple to form an `n`-tuple (for `1 ≤ n`). -/
def appendVertex {α : Type*} {n : ℕ} (hn : 1 ≤ n) (v : DeBruijnVertex α (n - 1))
    (x : α) : DeBruijnVertex α n :=
  DeBruijnVertex.mk (v.val ++ [x]) (by simp [v.length_val]; omega)

/-- Definitional unfolding of `appendVertex`. -/
theorem appendVertex_def {α : Type*} {n : ℕ} (hn : 1 ≤ n) (v : DeBruijnVertex α (n - 1))
    (x : α) :
    appendVertex hn v x =
      DeBruijnVertex.mk (v.val ++ [x]) (by simp [v.length_val]; omega) := by rfl

/-- Underlying list of `appendVertex hn v x`. -/
@[simp] theorem appendVertex_val {α : Type*} {n : ℕ} (hn : 1 ≤ n)
    (v : DeBruijnVertex α (n - 1)) (x : α) : (appendVertex hn v x).val = v.val ++ [x] := by rfl

/-- Taking the prefix of `appendVertex hn v x` recovers `v`. -/
@[simp] theorem prefixVertex_appendVertex {α : Type*} {n : ℕ} (hn : 1 ≤ n)
    (v : DeBruijnVertex α (n - 1)) (x : α) : prefixVertex (appendVertex hn v x) = v := by
  ext1; simp [prefixVertex_val, v.length_val]

/-- Entry `i < n - 1` of `appendVertex hn v x` is `v.val[i]`. -/
theorem appendVertex_getElem_lt {α : Type*} {n : ℕ} (hn : 1 ≤ n)
    (v : DeBruijnVertex α (n - 1)) (x : α) {i : ℕ} (hi : i < n - 1) :
    (appendVertex hn v x).val[i]'(by rw [DeBruijnVertex.length_val]; omega) =
      v.val[i]'(by rw [v.length_val]; exact hi) := by
  simp [appendVertex_val, List.getElem_append_left, v.length_val, hi]

/-- Last entry `n - 1` of `appendVertex hn v x` is `x`. -/
theorem appendVertex_getElem_last {α : Type*} {n : ℕ} (hn : 1 ≤ n)
    (v : DeBruijnVertex α (n - 1)) (x : α) :
    (appendVertex hn v x).val[n - 1]'(by rw [DeBruijnVertex.length_val]; omega) = x := by
  simp [appendVertex_val, List.getElem_append_right, v.length_val]

/-- `appendVertex` is injective in its appended symbol. -/
theorem appendVertex_injective {α : Type*} {n : ℕ} (hn : 1 ≤ n)
    (v : DeBruijnVertex α (n - 1)) : Function.Injective (fun x ↦ appendVertex hn v x) := by
  intro x₁ x₂ h; simpa using congrArg DeBruijnVertex.val h

/-- Any `n`-tuple (`1 ≤ n`) with `prefixVertex u = v` is `appendVertex` of `v` and
`u.val[n - 1]`. -/
theorem eq_appendVertex_of_prefixVertex_eq {α : Type*} {n : ℕ} (hn : 1 ≤ n)
    {u : DeBruijnVertex α n} {v : DeBruijnVertex α (n - 1)} (hp : prefixVertex u = v) :
    appendVertex hn v (u.val[n - 1]'(by rw [u.length_val]; omega)) = u := by
  ext1
  refine List.ext_getElem (by simp [v.length_val, u.length_val]; omega) fun i hi _ ↦ ?_
  rw [DeBruijnVertex.length_val] at hi
  by_cases hi' : i < n - 1
  · rw [appendVertex_getElem_lt hn v _ hi', ← hp, prefixVertex_getElem u hi']
  · obtain rfl : i = n - 1 := by omega
    exact appendVertex_getElem_last hn v _

/-- For `2 ≤ n`, `DeBruijnAdj a b` holds iff `mkOfPrefixSuffix hn a b` has prefix `a` and
suffix `b`. -/
theorem mkOfPrefixSuffix_adj_iff {α : Type*} {n : ℕ} (hn : 2 ≤ n)
    (a b : DeBruijnVertex α (n - 1)) :
    DeBruijnAdj a b ↔
      prefixVertex (mkOfPrefixSuffix hn a b) = a ∧
        suffixVertex (mkOfPrefixSuffix hn a b) = b := by
  refine ⟨fun h ↦ ⟨prefixVertex_mkOfPrefixSuffix hn h, suffixVertex_mkOfPrefixSuffix hn a b⟩,
    fun ⟨hp, hs⟩ ↦ ?_⟩
  have hadj := deBruijnAdj_prefixVertex_suffixVertex hn (mkOfPrefixSuffix hn a b)
  rwa [hp, hs] at hadj

/-- Canonical bijection between directed arcs of `deBruijnDigraph α (n - 1)` and $n$-tuples
`DeBruijnVertex α n` for `2 ≤ n`. -/
def edgeEquivVertex (α : Type*) {n : ℕ} (hn : 2 ≤ n) :
    { p : DeBruijnVertex α (n - 1) × DeBruijnVertex α (n - 1) //
      (deBruijnDigraph α (n - 1)).Adj p.1 p.2 } ≃ DeBruijnVertex α n where
  toFun p := mkOfPrefixSuffix hn p.1.1 p.1.2
  invFun u := ⟨(prefixVertex u, suffixVertex u), deBruijnAdj_prefixVertex_suffixVertex hn u⟩
  left_inv := fun ⟨⟨a, b⟩, h⟩ ↦ by
    simp only [deBruijnDigraph_adj] at h
    exact Subtype.ext (Prod.ext (prefixVertex_mkOfPrefixSuffix hn h)
      (suffixVertex_mkOfPrefixSuffix hn a b))
  right_inv u := mkOfPrefixSuffix_prefixVertex_suffixVertex hn u

/-- Definitional unfolding of `edgeEquivVertex`. -/
theorem edgeEquivVertex_def (α : Type*) {n : ℕ} (hn : 2 ≤ n) :
    edgeEquivVertex α hn =
      { toFun := fun p ↦ mkOfPrefixSuffix hn p.1.1 p.1.2
        invFun := fun u ↦
          ⟨(prefixVertex u, suffixVertex u), deBruijnAdj_prefixVertex_suffixVertex hn u⟩
        left_inv := fun ⟨⟨a, b⟩, h⟩ ↦ by
          simp only [deBruijnDigraph_adj] at h
          exact Subtype.ext (Prod.ext (prefixVertex_mkOfPrefixSuffix hn h)
            (suffixVertex_mkOfPrefixSuffix hn a b))
        right_inv := fun u ↦ mkOfPrefixSuffix_prefixVertex_suffixVertex hn u } := by rfl

/-- Evaluation of `edgeEquivVertex`. -/
@[simp] theorem edgeEquivVertex_apply (α : Type*) {n : ℕ} (hn : 2 ≤ n)
    (p : { p : DeBruijnVertex α (n - 1) × DeBruijnVertex α (n - 1) //
      (deBruijnDigraph α (n - 1)).Adj p.1 p.2 }) :
    edgeEquivVertex α hn p = mkOfPrefixSuffix hn p.1.1 p.1.2 := by rfl

/-- Inverse evaluation of `edgeEquivVertex`. -/
@[simp] theorem edgeEquivVertex_symm_apply (α : Type*) {n : ℕ} (hn : 2 ≤ n)
    (u : DeBruijnVertex α n) :
    (edgeEquivVertex α hn).symm u =
      ⟨(prefixVertex u, suffixVertex u), deBruijnAdj_prefixVertex_suffixVertex hn u⟩ := by rfl

private lemma prefixVertex_prependVertex_injective {α : Type*} {n : ℕ} (hn : 2 ≤ n)
    (v : DeBruijnVertex α (n - 1)) :
    Function.Injective (fun y ↦ prefixVertex (prependVertex (by omega) y v)) := by
  intro y₁ y₂ h
  have h0 := congrArg
    (fun w : DeBruijnVertex α (n - 1) ↦ w.val[0]'(by rw [w.length_val]; omega)) h
  rw [prefixVertex_getElem _ (by omega), prefixVertex_getElem _ (by omega)] at h0
  simpa [prependVertex_getElem_zero] using h0

private lemma suffixVertex_appendVertex_injective {α : Type*} {n : ℕ} (hn : 2 ≤ n)
    (v : DeBruijnVertex α (n - 1)) :
    Function.Injective (fun x ↦ suffixVertex (appendVertex (by omega) v x)) := by
  intro x₁ x₂ h
  have h0 := congrArg
    (fun w : DeBruijnVertex α (n - 1) ↦ w.val[n - 2]'(by rw [w.length_val]; omega)) h
  rw [suffixVertex_getElem _ (by omega), suffixVertex_getElem _ (by omega)] at h0
  simpa [show n - 2 + 1 = n - 1 by omega, appendVertex_getElem_last] using h0

/-- Every vertex in `deBruijnDigraph (ZMod k) (n - 1)` (`2 ≤ n`, `[NeZero k]`) has in-degree `k`.
-/
theorem deBruijnDigraph_inDegree {k n : ℕ} [NeZero k] (hn : 2 ≤ n)
    (v : DeBruijnVertex (ZMod k) (n - 1)) :
    (deBruijnDigraph (ZMod k) (n - 1)).inDegree v = k := by
  classical
  rw [Digraph.inDegree_eq_card_filter]; refine Eq.trans ?_ (ZMod.card k); rw [← Finset.card_univ]
  refine (Finset.card_bij (fun y _ ↦ prefixVertex (prependVertex (by omega) y v)) ?_ ?_ ?_).symm
  · intro y _; simp only [mem_filter, mem_univ, true_and, deBruijnDigraph_adj]
    have hadj := deBruijnAdj_prefixVertex_suffixVertex hn (prependVertex (by omega) y v)
    rwa [suffixVertex_prependVertex] at hadj
  · intro _ _ _ _ h; exact prefixVertex_prependVertex_injective hn v h
  · intro a ha; simp only [mem_filter, mem_univ, true_and, deBruijnDigraph_adj] at ha
    let u := mkOfPrefixSuffix hn a v
    refine ⟨u.val[0]'(by rw [u.length_val]; omega), mem_univ _, ?_⟩
    rw [eq_prependVertex_of_suffixVertex_eq (by omega) (suffixVertex_mkOfPrefixSuffix hn a v),
      prefixVertex_mkOfPrefixSuffix hn ha]

/-- Every vertex in `deBruijnDigraph (ZMod k) (n - 1)` (`2 ≤ n`, `[NeZero k]`) has out-degree
`k`. -/
theorem deBruijnDigraph_outDegree {k n : ℕ} [NeZero k] (hn : 2 ≤ n)
    (v : DeBruijnVertex (ZMod k) (n - 1)) :
    (deBruijnDigraph (ZMod k) (n - 1)).outDegree v = k := by
  classical
  rw [Digraph.outDegree_eq_card_filter]; refine Eq.trans ?_ (ZMod.card k); rw [← Finset.card_univ]
  refine (Finset.card_bij (fun x _ ↦ suffixVertex (appendVertex (by omega) v x)) ?_ ?_ ?_).symm
  · intro x _; simp only [mem_filter, mem_univ, true_and, deBruijnDigraph_adj]
    have hadj := deBruijnAdj_prefixVertex_suffixVertex hn (appendVertex (by omega) v x)
    rwa [prefixVertex_appendVertex] at hadj
  · intro _ _ _ _ h; exact suffixVertex_appendVertex_injective hn v h
  · intro b hb; simp only [mem_filter, mem_univ, true_and, deBruijnDigraph_adj] at hb
    let u := mkOfPrefixSuffix hn v b
    refine ⟨u.val[n - 1]'(by rw [u.length_val]; omega), mem_univ _, ?_⟩
    rw [eq_appendVertex_of_prefixVertex_eq (by omega) (prefixVertex_mkOfPrefixSuffix hn hb),
      suffixVertex_mkOfPrefixSuffix hn v b]

/-- The arc count of any subdigraph `H` of `deBruijnDigraph α (n - 1)` (`2 ≤ n`) equals the
number of $n$-tuples `u` whose `(prefixVertex u, suffixVertex u)` is an arc of `H`. -/
theorem card_arcs_subgraph_eq {α : Type*} [Fintype α] {n : ℕ} (hn : 2 ≤ n)
    (H : (deBruijnDigraph α (n - 1)).Subgraph) [DecidableRel H.Adj] :
    H.spanningCoe.arcCount =
      #{u : DeBruijnVertex α n | H.Adj (prefixVertex u) (suffixVertex u)} := by
  rw [Digraph.arcCount_def, show H.spanningCoe.arcSet = ((Finset.univ.filter fun
    p : DeBruijnVertex α (n - 1) × DeBruijnVertex α (n - 1) ↦ H.Adj p.1 p.2 : Finset _) :
      Set _) from by ext p; simp, Set.ncard_coe_finset]
  refine Finset.card_bij (fun p _ ↦ mkOfPrefixSuffix hn p.1 p.2) ?_ ?_ ?_
  · intro p hp; simp only [mem_filter, mem_univ, true_and] at hp ⊢
    rwa [prefixVertex_mkOfPrefixSuffix hn (H.adj_sub hp),
      suffixVertex_mkOfPrefixSuffix hn p.1 p.2]
  · intro p₁ hp₁ p₂ hp₂ h; simp only [mem_filter, mem_univ, true_and] at hp₁ hp₂
    exact Prod.ext
      (by have := congrArg prefixVertex h; rwa [prefixVertex_mkOfPrefixSuffix hn (H.adj_sub hp₁),
        prefixVertex_mkOfPrefixSuffix hn (H.adj_sub hp₂)] at this)
      (by have := congrArg suffixVertex h; rwa [suffixVertex_mkOfPrefixSuffix hn p₁.1 p₁.2,
        suffixVertex_mkOfPrefixSuffix hn p₂.1 p₂.2] at this)
  · intro u hu; simp only [mem_filter, mem_univ, true_and] at hu
    exact ⟨(prefixVertex u, suffixVertex u), by simpa using hu,
      mkOfPrefixSuffix_prefixVertex_suffixVertex hn u⟩

end EdgeToTupleBridge

section NegDeBruijnSubgraph

/-- The subgraph $B_k^-(n - 1)$ of `deBruijnDigraph (ZMod k) (n - 1)` obtained by removing all
edges corresponding to negasymmetric $n$-tuples. -/
def negDeBruijnSubgraph (k n : ℕ) (hn : 2 ≤ n) :
    (deBruijnDigraph (ZMod k) (n - 1)).Subgraph where
  verts := Set.univ
  Adj a b := DeBruijnAdj a b ∧ ¬ IsNegasymmetric (mkOfPrefixSuffix hn a b)
  adj_sub h := h.1
  head_vert _ := Set.mem_univ _
  tail_vert _ := Set.mem_univ _

/-- Definitional unfolding of `negDeBruijnSubgraph`. -/
theorem negDeBruijnSubgraph_def (k n : ℕ) (hn : 2 ≤ n) :
    negDeBruijnSubgraph k n hn =
      ⟨Set.univ, fun a b ↦ DeBruijnAdj a b ∧ ¬ IsNegasymmetric (mkOfPrefixSuffix hn a b),
        fun h ↦ h.1, fun _ ↦ Set.mem_univ _, fun _ ↦ Set.mem_univ _⟩ := by rfl

/-- The vertex set of `negDeBruijnSubgraph k n hn` is `Set.univ`. -/
@[simp] theorem negDeBruijnSubgraph_verts (k n : ℕ) (hn : 2 ≤ n) :
    (negDeBruijnSubgraph k n hn).verts = Set.univ := by rfl

/-- Adjacency characterization in `negDeBruijnSubgraph k n hn`. -/
@[simp, grind =] theorem negDeBruijnSubgraph_adj (k n : ℕ) (hn : 2 ≤ n)
    (a b : DeBruijnVertex (ZMod k) (n - 1)) :
    (negDeBruijnSubgraph k n hn).Adj a b ↔
      DeBruijnAdj a b ∧ ¬ IsNegasymmetric (mkOfPrefixSuffix hn a b) := by rfl

/-- Adjacency in `negDeBruijnSubgraph k n hn` between `prefixVertex u` and `suffixVertex u` holds
if and only if `u` is not negasymmetric. -/
theorem negDeBruijnSubgraph_adj_prefix_suffix (k n : ℕ) (hn : 2 ≤ n)
    (u : DeBruijnVertex (ZMod k) n) :
    (negDeBruijnSubgraph k n hn).Adj (prefixVertex u) (suffixVertex u) ↔ ¬ IsNegasymmetric u := by
  rw [negDeBruijnSubgraph_adj, mkOfPrefixSuffix_prefixVertex_suffixVertex hn u]
  exact and_iff_right (deBruijnAdj_prefixVertex_suffixVertex hn u)

/-- `negDeBruijnSubgraph k n hn` is a spanning subgraph of `deBruijnDigraph (ZMod k) (n - 1)`. -/
theorem negDeBruijnSubgraph_isSpanning (k n : ℕ) (hn : 2 ≤ n) :
    (negDeBruijnSubgraph k n hn).IsSpanning := by
  intro v; rw [negDeBruijnSubgraph_verts]; exact Set.mem_univ v

/-- The number of edges in `negDeBruijnSubgraph k n hn` equals the number of non-negasymmetric
$k$-ary $n$-tuples. -/
theorem negDeBruijnSubgraph_arcCount (k n : ℕ) [NeZero k] (hn : 2 ≤ n) :
    (negDeBruijnSubgraph k n hn).spanningCoe.arcCount =
      #{u : DeBruijnVertex (ZMod k) n | ¬ IsNegasymmetric u} := by
  classical
  rw [card_arcs_subgraph_eq hn (negDeBruijnSubgraph k n hn)]
  congr 1; ext u
  simp only [mem_filter, mem_univ, true_and, negDeBruijnSubgraph_adj_prefix_suffix]

/-- In-neighborhood set of a vertex `v` in `negDeBruijnSubgraph k n hn`. -/
theorem negDeBruijnSubgraph_inNeighborSet (k n : ℕ) (hn : 2 ≤ n)
    (v : DeBruijnVertex (ZMod k) (n - 1)) :
    (negDeBruijnSubgraph k n hn).inNeighborSet v =
      {a | DeBruijnAdj a v ∧ ¬ IsNegasymmetric (mkOfPrefixSuffix hn a v)} := by ext a; rfl

/-- Out-neighborhood set of a vertex `v` in `negDeBruijnSubgraph k n hn`. -/
theorem negDeBruijnSubgraph_outNeighborSet (k n : ℕ) (hn : 2 ≤ n)
    (v : DeBruijnVertex (ZMod k) (n - 1)) :
    (negDeBruijnSubgraph k n hn).outNeighborSet v =
      {b | DeBruijnAdj v b ∧ ¬ IsNegasymmetric (mkOfPrefixSuffix hn v b)} := by ext b; rfl

/-- In-degree of `v` in `negDeBruijnSubgraph k n hn` as a `Finset.filter` over predecessor
vertices. -/
theorem negDeBruijnSubgraph_inDegree_eq_card_filter {k n : ℕ} [NeZero k] (hn : 2 ≤ n)
    (v : DeBruijnVertex (ZMod k) (n - 1)) :
    (negDeBruijnSubgraph k n hn).inDegree v =
      #{a : DeBruijnVertex (ZMod k) (n - 1) |
        DeBruijnAdj a v ∧ ¬ IsNegasymmetric (mkOfPrefixSuffix hn a v)} := by
  rw [Digraph.Subgraph.inDegree_def, negDeBruijnSubgraph_inNeighborSet, ← Set.ncard_coe_finset]
  congr 1; ext a; simp

/-- Out-degree of `v` in `negDeBruijnSubgraph k n hn` as a `Finset.filter` over successor
vertices. -/
theorem negDeBruijnSubgraph_outDegree_eq_card_filter {k n : ℕ} [NeZero k] (hn : 2 ≤ n)
    (v : DeBruijnVertex (ZMod k) (n - 1)) :
    (negDeBruijnSubgraph k n hn).outDegree v =
      #{b : DeBruijnVertex (ZMod k) (n - 1) |
        DeBruijnAdj v b ∧ ¬ IsNegasymmetric (mkOfPrefixSuffix hn v b)} := by
  rw [Digraph.Subgraph.outDegree_def, negDeBruijnSubgraph_outNeighborSet, ← Set.ncard_coe_finset]
  congr 1; ext b; simp

/-- In-degree of `v` in `negDeBruijnSubgraph k n hn` as a `Finset.filter` over leading symbols
`y : ZMod k`. -/
theorem negDeBruijnSubgraph_inDegree_eq_card_filter_zmod {k n : ℕ} [NeZero k] (hn : 2 ≤ n)
    (v : DeBruijnVertex (ZMod k) (n - 1)) :
    (negDeBruijnSubgraph k n hn).inDegree v =
      #{y : ZMod k | ¬ IsNegasymmetric (prependVertex (by omega) y v)} := by
  rw [negDeBruijnSubgraph_inDegree_eq_card_filter hn v]
  refine (Finset.card_bij (fun y _ ↦ prefixVertex (prependVertex (by omega) y v)) ?_ ?_ ?_).symm
  · intro y hy; simp only [mem_filter, mem_univ, true_and] at hy ⊢
    have hadj := deBruijnAdj_prefixVertex_suffixVertex hn (prependVertex (by omega) y v)
    have hmk := mkOfPrefixSuffix_prefixVertex_suffixVertex hn (prependVertex (by omega) y v)
    rw [suffixVertex_prependVertex] at hadj hmk; exact ⟨hadj, by rwa [hmk]⟩
  · intro _ _ _ _ h; exact prefixVertex_prependVertex_injective hn v h
  · intro a ha; simp only [mem_filter, mem_univ, true_and] at ha
    let u := mkOfPrefixSuffix hn a v
    have heq :=
      eq_prependVertex_of_suffixVertex_eq (by omega) (suffixVertex_mkOfPrefixSuffix hn a v)
    refine ⟨u.val[0]'(by rw [u.length_val]; omega), ?_,
      by rw [heq, prefixVertex_mkOfPrefixSuffix hn ha.1]⟩
    simp only [mem_filter, mem_univ, true_and]; rw [heq]; exact ha.2

/-- Out-degree of `v` in `negDeBruijnSubgraph k n hn` as a `Finset.filter` over trailing symbols
`x : ZMod k`. -/
theorem negDeBruijnSubgraph_outDegree_eq_card_filter_zmod {k n : ℕ} [NeZero k] (hn : 2 ≤ n)
    (v : DeBruijnVertex (ZMod k) (n - 1)) :
    (negDeBruijnSubgraph k n hn).outDegree v =
      #{x : ZMod k | ¬ IsNegasymmetric (appendVertex (by omega) v x)} := by
  rw [negDeBruijnSubgraph_outDegree_eq_card_filter hn v]
  refine (Finset.card_bij (fun x _ ↦ suffixVertex (appendVertex (by omega) v x)) ?_ ?_ ?_).symm
  · intro x hx; simp only [mem_filter, mem_univ, true_and] at hx ⊢
    have hadj := deBruijnAdj_prefixVertex_suffixVertex hn (appendVertex (by omega) v x)
    have hmk := mkOfPrefixSuffix_prefixVertex_suffixVertex hn (appendVertex (by omega) v x)
    rw [prefixVertex_appendVertex] at hadj hmk; exact ⟨hadj, by rwa [hmk]⟩
  · intro _ _ _ _ h; exact suffixVertex_appendVertex_injective hn v h
  · intro b hb; simp only [mem_filter, mem_univ, true_and] at hb
    let u := mkOfPrefixSuffix hn v b
    have heq :=
      eq_appendVertex_of_prefixVertex_eq (by omega) (prefixVertex_mkOfPrefixSuffix hn hb.1)
    refine ⟨u.val[n - 1]'(by rw [u.length_val]; omega), ?_,
      by rw [heq, suffixVertex_mkOfPrefixSuffix hn v b]⟩
    simp only [mem_filter, mem_univ, true_and]; rw [heq]; exact hb.2

end NegDeBruijnSubgraph

section NegaSeqSubgraph

/-- The nega-sequence-subgraph $B^-(S, n)$ of `deBruijnDigraph (ZMod k) (n - 1)` associated to
a negative orientable sequence `s` of order `n` and period `m`. -/
def negaSeqSubgraph {k : ℕ} (n m : ℕ) (s : ℤ → ZMod k) (hs : IsNegOrientableSeq n m s) :
    (deBruijnDigraph (ZMod k) (n - 1)).Subgraph where
  verts := Set.univ
  Adj a b :=
    (∃ i : ℤ, a = biSliceVertex s i (n - 1) ∧ b = biSliceVertex s (i + 1) (n - 1)) ∨
    (∃ i : ℤ, a = biSliceVertex (negRevSeq s) i (n - 1) ∧
      b = biSliceVertex (negRevSeq s) (i + 1) (n - 1))
  adj_sub := by
    rintro a b (⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩) <;>
      simpa only [deBruijnDigraph_adj, prefixVertex_biSliceVertex,
        suffixVertex_biSliceVertex _ _ hs.isNWindowSeq.one_lt_n.le] using
        deBruijnAdj_prefixVertex_suffixVertex hs.isNWindowSeq.one_lt_n (biSliceVertex _ i n)
  head_vert _ := Set.mem_univ _
  tail_vert _ := Set.mem_univ _

/-- Definitional unfolding of `negaSeqSubgraph`. -/
theorem negaSeqSubgraph_def {k : ℕ} (n m : ℕ) (s : ℤ → ZMod k) (hs : IsNegOrientableSeq n m s) :
    negaSeqSubgraph n m s hs =
      ⟨Set.univ,
        fun a b ↦
          (∃ i : ℤ, a = biSliceVertex s i (n - 1) ∧ b = biSliceVertex s (i + 1) (n - 1)) ∨
          (∃ i : ℤ, a = biSliceVertex (negRevSeq s) i (n - 1) ∧
            b = biSliceVertex (negRevSeq s) (i + 1) (n - 1)),
        fun h ↦ by
          rcases h with ⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩ <;>
            simpa only [deBruijnDigraph_adj, prefixVertex_biSliceVertex,
              suffixVertex_biSliceVertex _ _ hs.isNWindowSeq.one_lt_n.le] using
              deBruijnAdj_prefixVertex_suffixVertex hs.isNWindowSeq.one_lt_n
                (biSliceVertex _ i n),
        fun _ ↦ Set.mem_univ _, fun _ ↦ Set.mem_univ _⟩ := by rfl

/-- The vertex set of `negaSeqSubgraph n m s hs` is `Set.univ`. -/
@[simp] theorem negaSeqSubgraph_verts {k : ℕ} (n m : ℕ) (s : ℤ → ZMod k)
    (hs : IsNegOrientableSeq n m s) : (negaSeqSubgraph n m s hs).verts = Set.univ := by rfl

/-- Adjacency characterization in `negaSeqSubgraph n m s hs`. -/
@[simp, grind =] theorem negaSeqSubgraph_adj {k : ℕ} (n m : ℕ) (s : ℤ → ZMod k)
    (hs : IsNegOrientableSeq n m s) (a b : DeBruijnVertex (ZMod k) (n - 1)) :
    (negaSeqSubgraph n m s hs).Adj a b ↔
      (∃ i : ℤ, a = biSliceVertex s i (n - 1) ∧ b = biSliceVertex s (i + 1) (n - 1)) ∨
      (∃ i : ℤ, a = biSliceVertex (negRevSeq s) i (n - 1) ∧
        b = biSliceVertex (negRevSeq s) (i + 1) (n - 1)) := by rfl

/-- `negaSeqSubgraph n m s hs` is a spanning subgraph of `deBruijnDigraph (ZMod k) (n - 1)`. -/
theorem negaSeqSubgraph_isSpanning {k : ℕ} (n m : ℕ) (s : ℤ → ZMod k)
    (hs : IsNegOrientableSeq n m s) : (negaSeqSubgraph n m s hs).IsSpanning := by
  intro v; rw [negaSeqSubgraph_verts]; exact Set.mem_univ v

/-- Adjacency in `negaSeqSubgraph n m s hs` between `prefixVertex u` and `suffixVertex u` holds
if and only if `u` is an $n$-window of `s` or `-S^R`. -/
theorem negaSeqSubgraph_adj_prefix_suffix {k : ℕ} (n m : ℕ) (s : ℤ → ZMod k)
    (hs : IsNegOrientableSeq n m s) (u : DeBruijnVertex (ZMod k) n) :
    (negaSeqSubgraph n m s hs).Adj (prefixVertex u) (suffixVertex u) ↔
      (∃ i : ℤ, biSliceVertex s i n = u) ∨ (∃ i : ℤ, biSliceVertex (negRevSeq s) i n = u) := by
  have hn := hs.isNWindowSeq.one_lt_n
  constructor
  · rintro (⟨i, hp, hsuf⟩ | ⟨i, hp, hsuf⟩)
    · exact Or.inl ⟨i, eq_of_prefixVertex_eq_of_suffixVertex_eq hn
        (by rw [prefixVertex_biSliceVertex, hp])
        (by rw [suffixVertex_biSliceVertex _ _ (by omega), hsuf])⟩
    · exact Or.inr ⟨i, eq_of_prefixVertex_eq_of_suffixVertex_eq hn
        (by rw [prefixVertex_biSliceVertex, hp])
        (by rw [suffixVertex_biSliceVertex _ _ (by omega), hsuf])⟩
  · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact Or.inl
        ⟨i, prefixVertex_biSliceVertex s i n, suffixVertex_biSliceVertex s i (by omega)⟩
    · exact Or.inr
        ⟨i, prefixVertex_biSliceVertex (negRevSeq s) i n,
          suffixVertex_biSliceVertex (negRevSeq s) i (by omega)⟩

private lemma fin_eq_of_int_modEq {m : ℕ} {i j : Fin m}
    (h : (i.1 : ℤ) ≡ (j.1 : ℤ) [ZMOD (m : ℤ)]) : i = j :=
  Fin.ext ((Int.natCast_modEq_iff.mp h).eq_of_lt_of_lt i.2 j.2)

private lemma exists_fin_modEq {m : ℕ} (hm : 0 < m) (i : ℤ) :
    ∃ j : Fin m, (j.1 : ℤ) ≡ i [ZMOD (m : ℤ)] :=
  ⟨⟨(i % (m : ℤ)).toNat, by have := Int.emod_lt_of_pos i (by omega : (0 : ℤ) < m); omega⟩, by
    rw [Int.toNat_of_nonneg (Int.emod_nonneg i (by omega))]; exact Int.mod_modEq i m⟩

private lemma exists_fin_modEq_pred {m : ℕ} (hm : 0 < m) (i : ℤ) :
    ∃ j : Fin m, (j.1 : ℤ) ≡ i + 1 [ZMOD (m : ℤ)] ∧ (j.1 : ℤ) + (-1) ≡ i [ZMOD (m : ℤ)] := by
  obtain ⟨j, hj⟩ := exists_fin_modEq hm (i + 1)
  exact ⟨j, hj, by simpa [sub_eq_add_neg] using hj.sub_right 1⟩

private lemma exists_biSliceVertex_iff_fin {k n m : ℕ} {s : ℤ → ZMod k}
    (hs : IsNWindowSeq n m s) {d : ℕ} (u : DeBruijnVertex (ZMod k) d) :
    (∃ i : ℤ, biSliceVertex s i d = u) ↔ ∃ i : Fin m, biSliceVertex s i.1 d = u := by
  refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun ⟨i, hi⟩ ↦ ⟨i.1, hi⟩⟩
  obtain ⟨j, hj⟩ := exists_fin_modEq hs.period_pos i
  exact ⟨j, (hs.biSliceVertex_eq_of_modEq hj d).trans hi⟩

private lemma card_filter_sum_elim {α β : Type*} [Fintype α] [Fintype β]
    (p : α → Prop) (q : β → Prop) [DecidablePred p] [DecidablePred q]
    [DecidablePred (Sum.elim p q)] :
    #{x : α ⊕ β | Sum.elim p q x} = #{a : α | p a} + #{b : β | q b} := by
  simp_rw [Finset.card_filter]; rw [Fintype.sum_sum_type]
  exact congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun _ _ ↦ ite_congr (by simp) (fun _ ↦ rfl) (fun _ ↦ rfl))
    (Finset.sum_congr rfl fun _ _ ↦ ite_congr (by simp) (fun _ ↦ rfl) (fun _ ↦ rfl))

private lemma sum_biSlice_shift_inj {k n m : ℕ} {s : ℤ → ZMod k}
    (hs : IsNegOrientableSeq n m s) (d : ℤ) {p₁ p₂ : Fin m ⊕ Fin m}
    (h : Sum.elim (fun i ↦ biSliceVertex s ((i.1 : ℤ) + d) n)
        (fun i ↦ biSliceVertex (negRevSeq s) ((i.1 : ℤ) + d) n) p₁ =
      Sum.elim (fun i ↦ biSliceVertex s ((i.1 : ℤ) + d) n)
        (fun i ↦ biSliceVertex (negRevSeq s) ((i.1 : ℤ) + d) n) p₂) : p₁ = p₂ := by
  rcases p₁ with i₁ | i₁ <;> rcases p₂ with i₂ | i₂
  all_goals simp only [Sum.elim_inl, Sum.elim_inr] at h
  · exact congrArg Sum.inl (fin_eq_of_int_modEq
      (by simpa using (hs.isNWindowSeq.biSliceVertex_eq_iff_modEq.mp h).sub_right d))
  · exact absurd h (hs.biSliceVertex_ne_negRevSeq _ _)
  · exact absurd h.symm (hs.biSliceVertex_ne_negRevSeq _ _)
  · exact congrArg Sum.inr (fin_eq_of_int_modEq
      (by simpa using (hs.negRevSeq.isNWindowSeq.biSliceVertex_eq_iff_modEq.mp h).sub_right d))

/-- Lemma 2.4 (i): $B^-(S, n)$ contains $2m$ edges. -/
theorem negaSeqSubgraph_arcCount {k : ℕ} [NeZero k] (n m : ℕ) (s : ℤ → ZMod k)
    (hs : IsNegOrientableSeq n m s) :
    (negaSeqSubgraph n m s hs).spanningCoe.arcCount = 2 * m := by
  classical
  rw [card_arcs_subgraph_eq hs.isNWindowSeq.one_lt_n (negaSeqSubgraph n m s hs)]
  let φ : Fin m ⊕ Fin m → DeBruijnVertex (ZMod k) n :=
    Sum.elim (fun i ↦ biSliceVertex s ((i.1 : ℤ) + 0) n)
      (fun i ↦ biSliceVertex (negRevSeq s) ((i.1 : ℤ) + 0) n)
  rw [show 2 * m = #(Finset.univ : Finset (Fin m ⊕ Fin m)) by
    rw [Finset.card_univ, Fintype.card_sum, Fintype.card_fin, two_mul]]
  refine (Finset.card_bij (fun p _ ↦ φ p) ?_
    (fun _ _ _ _ ↦ sum_biSlice_shift_inj hs 0) ?_).symm
  · rintro (i | i) _ <;> simp only [mem_filter, mem_univ, true_and, φ, Sum.elim_inl, Sum.elim_inr]
    · exact (negaSeqSubgraph_adj_prefix_suffix n m s hs _).mpr (Or.inl ⟨_, rfl⟩)
    · exact (negaSeqSubgraph_adj_prefix_suffix n m s hs _).mpr (Or.inr ⟨_, rfl⟩)
  · intro u hu; simp only [mem_filter, mem_univ, true_and] at hu
    rcases (negaSeqSubgraph_adj_prefix_suffix n m s hs u).mp hu with h | h
    · obtain ⟨i, hi⟩ := (exists_biSliceVertex_iff_fin hs.isNWindowSeq u).mp h
      exact ⟨Sum.inl i, mem_univ _, by simpa [φ] using hi⟩
    · obtain ⟨i, hi⟩ := (exists_biSliceVertex_iff_fin hs.negRevSeq.isNWindowSeq u).mp h
      exact ⟨Sum.inr i, mem_univ _, by simpa [φ] using hi⟩

/-- Exact formula for the out-degree of `v` in `negaSeqSubgraph n m s hs`, counting positions
`i : Fin m` in `s` and `negRevSeq s` whose `(n - 1)`-window equals `v`. -/
theorem negaSeqSubgraph_outDegree_eq_count {k : ℕ} (n m : ℕ) (s : ℤ → ZMod k)
    (hs : IsNegOrientableSeq n m s) (v : DeBruijnVertex (ZMod k) (n - 1)) :
    (negaSeqSubgraph n m s hs).outDegree v =
      #{i : Fin m | biSliceVertex s i.1 (n - 1) = v} +
        #{i : Fin m | biSliceVertex (negRevSeq s) i.1 (n - 1) = v} := by
  have : NeZero k := ⟨by have := hs.isNWindowSeq.one_lt_k; omega⟩; classical
  have hn := hs.isNWindowSeq.one_lt_n
  rw [Digraph.Subgraph.outDegree_def, show (negaSeqSubgraph n m s hs).outNeighborSet v =
    ((Finset.univ.filter fun b ↦ (negaSeqSubgraph n m s hs).Adj v b : Finset _) : Set _)
    from by ext b; simp, Set.ncard_coe_finset]
  refine Eq.trans ?_ (card_filter_sum_elim (fun i : Fin m ↦ biSliceVertex s i.1 (n - 1) = v)
    (fun i : Fin m ↦ biSliceVertex (negRevSeq s) i.1 (n - 1) = v))
  let ψ : Fin m ⊕ Fin m → DeBruijnVertex (ZMod k) n :=
    Sum.elim (fun i ↦ biSliceVertex s ((i.1 : ℤ) + 0) n)
      (fun i ↦ biSliceVertex (negRevSeq s) ((i.1 : ℤ) + 0) n)
  refine (Finset.card_bij (fun p _ ↦ suffixVertex (ψ p)) ?_ ?_ ?_).symm
  · rintro (i | i) hp <;> simp only [mem_filter, mem_univ, true_and, Sum.elim_inl,
      Sum.elim_inr] at hp <;> simp only [mem_filter, mem_univ, true_and, ψ, Sum.elim_inl,
      Sum.elim_inr, add_zero, suffixVertex_biSliceVertex _ _ hn.le, negaSeqSubgraph_adj]
    · exact Or.inl ⟨i.1, hp.symm, rfl⟩
    · exact Or.inr ⟨i.1, hp.symm, rfl⟩
  · intro p₁ hp₁ p₂ hp₂ heq; simp only [mem_filter, mem_univ, true_and] at hp₁ hp₂
    have hpre : ∀ p, Sum.elim (fun i : Fin m ↦ biSliceVertex s i.1 (n - 1) = v)
        (fun i : Fin m ↦ biSliceVertex (negRevSeq s) i.1 (n - 1) = v) p ↔
        prefixVertex (ψ p) = v := by rintro (i | i) <;> simp [ψ, prefixVertex_biSliceVertex]
    exact sum_biSlice_shift_inj hs 0 (eq_of_prefixVertex_eq_of_suffixVertex_eq hn
      (((hpre p₁).mp hp₁).trans ((hpre p₂).mp hp₂).symm) heq)
  · intro b hb; simp only [mem_filter, mem_univ, true_and, negaSeqSubgraph_adj] at hb
    rcases hb with ⟨i, hv, hb⟩ | ⟨i, hv, hb⟩
    · obtain ⟨j, hj⟩ := exists_fin_modEq hs.isNWindowSeq.period_pos i
      refine ⟨Sum.inl j, by simpa using
        (hs.isNWindowSeq.biSliceVertex_eq_of_modEq hj (n - 1)).trans hv.symm, ?_⟩
      simp only [ψ, Sum.elim_inl, add_zero, suffixVertex_biSliceVertex _ _ hn.le]
      exact (hs.isNWindowSeq.biSliceVertex_eq_of_modEq (hj.add_right 1) (n - 1)).trans hb.symm
    · obtain ⟨j, hj⟩ := exists_fin_modEq hs.negRevSeq.isNWindowSeq.period_pos i
      refine ⟨Sum.inr j, by simpa using
        (hs.negRevSeq.isNWindowSeq.biSliceVertex_eq_of_modEq hj (n - 1)).trans hv.symm, ?_⟩
      simp only [ψ, Sum.elim_inr, add_zero, suffixVertex_biSliceVertex _ _ hn.le]
      exact (hs.negRevSeq.isNWindowSeq.biSliceVertex_eq_of_modEq (hj.add_right 1) (n - 1)).trans
        hb.symm

/-- Exact formula for the in-degree of `v` in `negaSeqSubgraph n m s hs`, counting positions
`i : Fin m` in `s` and `negRevSeq s` whose `(n - 1)`-window equals `v`. -/
theorem negaSeqSubgraph_inDegree_eq_count {k : ℕ} (n m : ℕ) (s : ℤ → ZMod k)
    (hs : IsNegOrientableSeq n m s) (v : DeBruijnVertex (ZMod k) (n - 1)) :
    (negaSeqSubgraph n m s hs).inDegree v =
      #{i : Fin m | biSliceVertex s i.1 (n - 1) = v} +
        #{i : Fin m | biSliceVertex (negRevSeq s) i.1 (n - 1) = v} := by
  have : NeZero k := ⟨by have := hs.isNWindowSeq.one_lt_k; omega⟩; classical
  have hn := hs.isNWindowSeq.one_lt_n
  rw [Digraph.Subgraph.inDegree_def, show (negaSeqSubgraph n m s hs).inNeighborSet v =
    ((Finset.univ.filter fun a ↦ (negaSeqSubgraph n m s hs).Adj a v : Finset _) : Set _)
    from by ext a; simp, Set.ncard_coe_finset]
  refine Eq.trans ?_ (card_filter_sum_elim (fun i : Fin m ↦ biSliceVertex s i.1 (n - 1) = v)
    (fun i : Fin m ↦ biSliceVertex (negRevSeq s) i.1 (n - 1) = v))
  let ψ : Fin m ⊕ Fin m → DeBruijnVertex (ZMod k) n :=
    Sum.elim (fun i ↦ biSliceVertex s ((i.1 : ℤ) + (-1)) n)
      (fun i ↦ biSliceVertex (negRevSeq s) ((i.1 : ℤ) + (-1)) n)
  refine (Finset.card_bij (fun p _ ↦ prefixVertex (ψ p)) ?_ ?_ ?_).symm
  · rintro (i | i) hp <;> simp only [mem_filter, mem_univ, true_and, Sum.elim_inl,
      Sum.elim_inr] at hp <;> simp only [mem_filter, mem_univ, true_and, ψ, Sum.elim_inl,
      Sum.elim_inr, prefixVertex_biSliceVertex, negaSeqSubgraph_adj]
    · exact Or.inl ⟨(i.1 : ℤ) + (-1), rfl, by simpa using hp.symm⟩
    · exact Or.inr ⟨(i.1 : ℤ) + (-1), rfl, by simpa using hp.symm⟩
  · intro p₁ hp₁ p₂ hp₂ heq; simp only [mem_filter, mem_univ, true_and] at hp₁ hp₂
    have hsuf : ∀ p, Sum.elim (fun i : Fin m ↦ biSliceVertex s i.1 (n - 1) = v)
        (fun i : Fin m ↦ biSliceVertex (negRevSeq s) i.1 (n - 1) = v) p ↔
        suffixVertex (ψ p) = v := by
      rintro (i | i) <;> simp [ψ, suffixVertex_biSliceVertex _ _ hn.le]
    exact sum_biSlice_shift_inj hs (-1) (eq_of_prefixVertex_eq_of_suffixVertex_eq hn heq
      (((hsuf p₁).mp hp₁).trans ((hsuf p₂).mp hp₂).symm))
  · intro a ha; simp only [mem_filter, mem_univ, true_and, negaSeqSubgraph_adj] at ha
    rcases ha with ⟨i, ha, hv⟩ | ⟨i, ha, hv⟩
    · obtain ⟨j, hj, hj'⟩ := exists_fin_modEq_pred hs.isNWindowSeq.period_pos i
      refine ⟨Sum.inl j, by simpa using
        (hs.isNWindowSeq.biSliceVertex_eq_of_modEq hj (n - 1)).trans hv.symm, ?_⟩
      simp only [ψ, Sum.elim_inl, prefixVertex_biSliceVertex]
      exact (hs.isNWindowSeq.biSliceVertex_eq_of_modEq hj' (n - 1)).trans ha.symm
    · obtain ⟨j, hj, hj'⟩ := exists_fin_modEq_pred hs.negRevSeq.isNWindowSeq.period_pos i
      refine ⟨Sum.inr j, by simpa using
        (hs.negRevSeq.isNWindowSeq.biSliceVertex_eq_of_modEq hj (n - 1)).trans hv.symm, ?_⟩
      simp only [ψ, Sum.elim_inr, prefixVertex_biSliceVertex]
      exact (hs.negRevSeq.isNWindowSeq.biSliceVertex_eq_of_modEq hj' (n - 1)).trans ha.symm

/-- Lemma 2.4 (ii): every vertex in $B^-(S, n)$ has in-degree equal to its out-degree. -/
theorem negaSeqSubgraph_inDegree_eq_outDegree {k : ℕ} (n m : ℕ) (s : ℤ → ZMod k)
    (hs : IsNegOrientableSeq n m s) (v : DeBruijnVertex (ZMod k) (n - 1)) :
    (negaSeqSubgraph n m s hs).inDegree v = (negaSeqSubgraph n m s hs).outDegree v :=
  (negaSeqSubgraph_inDegree_eq_count n m s hs v).trans
    (negaSeqSubgraph_outDegree_eq_count n m s hs v).symm

/-- Lemma 2.4 (iii): $B^-(S, n)$ is a subgraph of $B_k^-(n - 1)$. -/
theorem negaSeqSubgraph_le_negDeBruijnSubgraph {k : ℕ} (n m : ℕ) (s : ℤ → ZMod k)
    (hs : IsNegOrientableSeq n m s) :
    negaSeqSubgraph n m s hs ≤ negDeBruijnSubgraph k n hs.isNWindowSeq.one_lt_n := by
  have hn := hs.isNWindowSeq.one_lt_n
  refine Digraph.Subgraph.le_iff.mpr ⟨fun _ _ ↦ Set.mem_univ _, fun a b hadj ↦
    (negDeBruijnSubgraph_adj k n hn a b).mpr ⟨(negaSeqSubgraph n m s hs).adj_sub hadj, ?_⟩⟩
  rcases (negaSeqSubgraph_adj n m s hs a b).mp hadj with ⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩ <;>
    rw [← prefixVertex_biSliceVertex _ i n, ← suffixVertex_biSliceVertex _ i hn.le,
      mkOfPrefixSuffix_prefixVertex_suffixVertex hn]
  · exact hs.not_isNegasymmetric_biSliceVertex i
  · exact hs.negRevSeq.not_isNegasymmetric_biSliceVertex i

end NegaSeqSubgraph

end Papers.arxiv_2602_04433
