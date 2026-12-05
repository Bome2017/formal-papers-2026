/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vishesh Jain, "The size of the
   spanning-tree spectrum of simple graphs", arXiv:2605.25088 (v1),
   https://arxiv.org/abs/2605.25088v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_25088.Continuants
public import Papers.arxiv_2605_25088.MatrixTreePrelims

/-!
# Warm-Up Multigraph Construction (`arXiv:2605.25088`, Section 3)

This module formalizes Section 3 (lines 572–703) of Vishesh Jain's
*The Size of the Spanning-Tree Spectrum of Simple Graphs* (`arXiv:2605.25088`,
`main.tex`). Given an integer word `w : Fin m → ℤ` with entries
`2 ≤ w i`, the multigraph `H_{\boldsymbol w}` consists of a distinguished root `ρ`, two vertex-
disjoint paths `u_0 - ⋯ - u_{m-1}` and `u'_0 - ⋯ - u'_{m-2}` of lengths `m` and `m - 1`, and
`w_i - δ_i^{(m)}` (resp. `w_i - δ_i^{(m-1)}`) parallel edges joining `u_i` (resp. `u'_i`) to `ρ`,
where `δ_i^{(r)}` is the degree of vertex `i` in the `r`-vertex path `P_r`. Deleting the row and
column of `ρ` from the unweighted Laplacian yields the decoupled block-diagonal matrix
`diag(T_m(w_1, …, w_m), T_{m-1}(w_1, …, w_{m-1}))`, so Kirchhoff's Matrix-Tree Theorem gives
`τ(H_{\boldsymbol w}) = K_m(w_1, …, w_m) K_{m-1}(w_1, …, w_{m-1})`.

## Main declarations

- `Papers.arxiv_2605_25088.warmupPathDeg`, `Papers.arxiv_2605_25088.warmupPathDeg_def`,
  `Papers.arxiv_2605_25088.warmupPathDeg_zero`, `Papers.arxiv_2605_25088.warmupPathDeg_last`,
  `Papers.arxiv_2605_25088.warmupPathDeg_internal`,
  `Papers.arxiv_2605_25088.warmupPathDeg_le_two`,
  `Papers.arxiv_2605_25088.one_le_warmupPathDeg`,
  `Papers.arxiv_2605_25088.degree_pathGraph_eq_warmupPathDeg`: 0-indexed path-vertex degree
  `δ_i^{(r)}` and its agreement with `(SimpleGraph.pathGraph r).degree i`.
- `Papers.arxiv_2605_25088.WarmupVertex`, `Papers.arxiv_2605_25088.warmupVertexEquiv`,
  `Papers.arxiv_2605_25088.card_warmupVertex`, `Papers.arxiv_2605_25088.WarmupEdge`,
  `Papers.arxiv_2605_25088.warmupEdgeActive`, `Papers.arxiv_2605_25088.warmupEdgeFst`,
  `Papers.arxiv_2605_25088.warmupEdgeSnd`, `Papers.arxiv_2605_25088.warmupMultigraph`: genuine
  multigraph carrier `H_{\boldsymbol w} : Graph (WarmupVertex m) (WarmupEdge m)` with `Fintype`
  vertex set, `Finite` edge set, `Loopless` instance, and parallel-edge multiplicity theorems
  `Papers.arxiv_2605_25088.ncard_isLink_root_pathU` and
  `Papers.arxiv_2605_25088.ncard_isLink_root_pathU'`.
- `Papers.arxiv_2605_25088.connected_warmupMultigraph`,
  `Papers.arxiv_2605_25088.warmupNonRootEquiv`,
  `Papers.arxiv_2605_25088.reducedLaplacian_warmupMultigraph_submatrix`: connectedness of
  `H_{\boldsymbol w}` and block-diagonal evaluation of its root-deleted reduced Laplacian.
- `Papers.arxiv_2605_25088.spanningTreeCount_warmupMultigraph`: Proposition 3.1, proving
  `(warmupMultigraph w).spanningTreeCount = continuantVec w * continuantPrefix w (m - 1)`.
- `Papers.arxiv_2605_25088.warmupMultigraph_witness_m3`: concrete witness at `m = 3`,
  `w = ![2, 3, 2]` verifying connectedness, `6` vertices, and `40` spanning trees.

## Source correspondence

Section 3 of `main.tex`:

- Path degrees `\delta_i^{(r)}` (lines 624–632): `warmupPathDeg`,
  `warmupPathDeg_le_two`, `one_le_warmupPathDeg`,
  `degree_pathGraph_eq_warmupPathDeg`.
- Multigraph `H_{\boldsymbol w}` and connectedness (lines 633–648):
  `warmupMultigraph`, `ncard_isLink_root_pathU`, `ncard_isLink_root_pathU'`,
  `connected_warmupMultigraph` (generalized from `m ≥ 3` and
  `w_i ∈ {2, …, q + 1}` to all `m : ℕ` and `∀ i, 2 ≤ w i`).
- Block reduced Laplacian (lines 660–696): `warmupNonRootEquiv`,
  `reducedLaplacian_warmupMultigraph_submatrix`.
- Proposition 3.1 (lines 651–702):
  `spanningTreeCount_warmupMultigraph` (generalized to all `m : ℕ` and all
  `w : Fin m → ℤ` with `∀ i, 2 ≤ w i`, omitting the unused upper bound `w_i ≤ q + 1`).
-/

@[expose] public section

open Set Matrix
open scoped BigOperators Graph

namespace Papers.arxiv_2605_25088

/-! ### 1. Path-vertex degree helper -/

section PathDegree

/-- The 0-indexed degree `δ_i^{(r)} = 𝟏_{i > 0} + 𝟏_{i + 1 < r}` of vertex `i` along the `r`-vertex
path `0 - 1 - ⋯ - (r - 1)`. -/
def warmupPathDeg (r i : ℕ) : ℕ :=
  (if 0 < i then 1 else 0) + (if i + 1 < r then 1 else 0)

/-- Definitional expansion of `warmupPathDeg`. -/
theorem warmupPathDeg_def (r i : ℕ) :
    warmupPathDeg r i = (if 0 < i then 1 else 0) + (if i + 1 < r then 1 else 0) := rfl

/-- The left endpoint `0` of a path on `r ≥ 2` vertices has path degree `1`. -/
@[simp, grind =]
theorem warmupPathDeg_zero {r : ℕ} (hr : 2 ≤ r) : warmupPathDeg r 0 = 1 := by
  rw [warmupPathDeg_def]
  split_ifs <;> omega

/-- The right endpoint `r - 1` of a path on `r ≥ 2` vertices has path degree `1`. -/
@[simp, grind =]
theorem warmupPathDeg_last {r : ℕ} (hr : 2 ≤ r) : warmupPathDeg r (r - 1) = 1 := by
  rw [warmupPathDeg_def]
  split_ifs <;> omega

/-- Every internal vertex `0 < i` with `i + 1 < r` has path degree `2`. -/
@[simp, grind =]
theorem warmupPathDeg_internal {r i : ℕ} (hi0 : 0 < i) (hir : i + 1 < r) :
    warmupPathDeg r i = 2 := by
  rw [warmupPathDeg_def, ite_eq_left hi0, ite_eq_left hir]

/-- Every vertex index has path degree at most `2`. -/
theorem warmupPathDeg_le_two (r i : ℕ) : warmupPathDeg r i ≤ 2 := by
  rw [warmupPathDeg_def]
  split_ifs <;> omega

/-- Every vertex `i < r` of a path on `r ≥ 2` vertices has path degree at least `1`. -/
theorem one_le_warmupPathDeg {r i : ℕ} (hr : 2 ≤ r) (hi : i < r) :
    1 ≤ warmupPathDeg r i := by
  rw [warmupPathDeg_def]
  split_ifs <;> omega

/-- `warmupPathDeg r i` agrees with the degree of `i : Fin r` in `SimpleGraph.pathGraph r`. -/
theorem degree_pathGraph_eq_warmupPathDeg {r : ℕ} (i : Fin r) :
    (SimpleGraph.pathGraph r).degree i = warmupPathDeg r i := by
  rw [SimpleGraph.degree, warmupPathDeg_def]
  by_cases hi0 : 0 < (i : ℕ) <;> by_cases hir : (i : ℕ) + 1 < r
  · let u : Fin r := ⟨(i : ℕ) - 1, by omega⟩
    let v : Fin r := ⟨(i : ℕ) + 1, hir⟩
    have hne : u ≠ v := fun h ↦ by
      have hv := congrArg Fin.val h
      dsimp [u, v] at hv
      omega
    have hset : (SimpleGraph.pathGraph r).neighborFinset i = {u, v} := by
      ext j
      simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj, Finset.mem_insert,
        Finset.mem_singleton, Fin.ext_iff, u, v]
      omega
    rw [hset, Finset.card_pair hne, ite_eq_left hi0, ite_eq_left hir]
  · let u : Fin r := ⟨(i : ℕ) - 1, by omega⟩
    have hset : (SimpleGraph.pathGraph r).neighborFinset i = {u} := by
      ext j
      simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj, Finset.mem_singleton,
        Fin.ext_iff, u]
      have hj := j.isLt
      omega
    rw [hset, Finset.card_singleton, ite_eq_left hi0, ite_eq_right hir]
  · let v : Fin r := ⟨(i : ℕ) + 1, hir⟩
    have hset : (SimpleGraph.pathGraph r).neighborFinset i = {v} := by
      ext j
      simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj, Finset.mem_singleton,
        Fin.ext_iff, v]
      omega
    rw [hset, Finset.card_singleton, ite_eq_right hi0, ite_eq_left hir]
  · have hset : (SimpleGraph.pathGraph r).neighborFinset i = ∅ := by
      ext j
      simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj, Finset.notMem_empty,
        iff_false]
      have hj := j.isLt
      omega
    rw [hset, Finset.card_empty, ite_eq_right hi0, ite_eq_right hir]

end PathDegree

/-! ### 2. Genuine multigraph carrier `warmupMultigraph` -/

section WarmupMultigraph

/-- Vertex type of the warm-up multigraph `H_{\boldsymbol w}`: a distinguished root `ρ`, an
`m`-vertex path `u_0, …, u_{m-1}`, and an `(m - 1)`-vertex path `u'_0, …, u'_{m-2}`. -/
inductive WarmupVertex (m : ℕ) : Type
  /-- The distinguished root vertex `ρ`. -/
  | root : WarmupVertex m
  /-- Vertex `u_i` on the `m`-vertex path. -/
  | pathU (i : Fin m) : WarmupVertex m
  /-- Vertex `u'_i` on the `(m - 1)`-vertex path. -/
  | pathU' (i : Fin (m - 1)) : WarmupVertex m
  deriving DecidableEq

/-- Canonical equivalence between `Unit ⊕ (Fin m ⊕ Fin (m - 1))` and `WarmupVertex m`. -/
def warmupVertexEquiv (m : ℕ) : Unit ⊕ (Fin m ⊕ Fin (m - 1)) ≃ WarmupVertex m where
  toFun
    | Sum.inl () => .root
    | Sum.inr (Sum.inl i) => .pathU i
    | Sum.inr (Sum.inr i) => .pathU' i
  invFun
    | .root => Sum.inl ()
    | .pathU i => Sum.inr (Sum.inl i)
    | .pathU' i => Sum.inr (Sum.inr i)
  left_inv x := by rcases x with ⟨⟩ | (i | i) <;> rfl
  right_inv v := by cases v <;> rfl

/-- Definitional characterization of `warmupVertexEquiv` on `Sum.inl ()`. -/
@[simp, grind =]
theorem warmupVertexEquiv_inl (m : ℕ) :
    warmupVertexEquiv m (Sum.inl ()) = WarmupVertex.root := rfl

/-- Definitional characterization of `warmupVertexEquiv` on `Sum.inr (Sum.inl i)`. -/
@[simp, grind =]
theorem warmupVertexEquiv_inr_inl {m : ℕ} (i : Fin m) :
    warmupVertexEquiv m (Sum.inr (Sum.inl i)) = WarmupVertex.pathU i := rfl

/-- Definitional characterization of `warmupVertexEquiv` on `Sum.inr (Sum.inr i)`. -/
@[simp, grind =]
theorem warmupVertexEquiv_inr_inr {m : ℕ} (i : Fin (m - 1)) :
    warmupVertexEquiv m (Sum.inr (Sum.inr i)) = WarmupVertex.pathU' i := rfl

/-- Definitional characterization of `(warmupVertexEquiv m).symm` on `root`. -/
@[simp, grind =]
theorem warmupVertexEquiv_symm_root (m : ℕ) :
    (warmupVertexEquiv m).symm WarmupVertex.root = Sum.inl () := rfl

/-- Definitional characterization of `(warmupVertexEquiv m).symm` on `pathU i`. -/
@[simp, grind =]
theorem warmupVertexEquiv_symm_pathU {m : ℕ} (i : Fin m) :
    (warmupVertexEquiv m).symm (WarmupVertex.pathU i) = Sum.inr (Sum.inl i) := rfl

/-- Definitional characterization of `(warmupVertexEquiv m).symm` on `pathU' i`. -/
@[simp, grind =]
theorem warmupVertexEquiv_symm_pathU' {m : ℕ} (i : Fin (m - 1)) :
    (warmupVertexEquiv m).symm (WarmupVertex.pathU' i) = Sum.inr (Sum.inr i) := rfl

/-- Definitional expansion of `warmupVertexEquiv` on arbitrary inputs. -/
theorem warmupVertexEquiv_def (m : ℕ) (x : Unit ⊕ (Fin m ⊕ Fin (m - 1))) :
    warmupVertexEquiv m x =
      match x with
      | Sum.inl () => .root
      | Sum.inr (Sum.inl i) => .pathU i
      | Sum.inr (Sum.inr i) => .pathU' i := by
  rcases x with ⟨⟩ | (i | i) <;> rfl

/-- Finite vertex type instance for `WarmupVertex m`. -/
instance instFintypeWarmupVertex (m : ℕ) : Fintype (WarmupVertex m) :=
  Fintype.ofEquiv (Unit ⊕ (Fin m ⊕ Fin (m - 1))) (warmupVertexEquiv m)

/-- For `1 ≤ m`, `WarmupVertex m` has `1 + m + (m - 1) = 2 * m` vertices. -/
theorem card_warmupVertex {m : ℕ} (hm : 1 ≤ m) :
    Fintype.card (WarmupVertex m) = 2 * m := by
  rw [Fintype.card_congr (warmupVertexEquiv m).symm]
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin]
  omega

/-- Edge label type for the warm-up multigraph `H_{\boldsymbol w}`: path edges `edgeU` and `edgeU'`,
together with indexed root-to-path edges `rootU i k` and `rootU' i k`. -/
inductive WarmupEdge (m : ℕ) : Type
  /-- Path edge joining `pathU i` and `pathU (i + 1)`. -/
  | edgeU (i : Fin (m - 1)) : WarmupEdge m
  /-- Path edge joining `pathU' i` and `pathU' (i + 1)`. -/
  | edgeU' (i : Fin (m - 2)) : WarmupEdge m
  /-- The `k`-th candidate parallel edge joining `root` and `pathU i`. -/
  | rootU (i : Fin m) (k : ℕ) : WarmupEdge m
  /-- The `k`-th candidate parallel edge joining `root` and `pathU' i`. -/
  | rootU' (i : Fin (m - 1)) (k : ℕ) : WarmupEdge m
  deriving DecidableEq

/-- Predicate selecting the active edges of `warmupMultigraph w`: all path edges are active, while
`rootU i k` (resp. `rootU' i k`) is active when `k < w i - warmupPathDeg m i`
(resp. `k < w i - warmupPathDeg (m - 1) i`). -/
def warmupEdgeActive {m : ℕ} (w : Fin m → ℤ) : WarmupEdge m → Prop
  | .edgeU _ => True
  | .edgeU' _ => True
  | .rootU i k => (k : ℤ) < w i - (warmupPathDeg m i.1 : ℤ)
  | .rootU' i k =>
      (k : ℤ) < w (Fin.castLE (Nat.sub_le m 1) i) - (warmupPathDeg (m - 1) i.1 : ℤ)

/-- Definitional expansion of `warmupEdgeActive`. -/
theorem warmupEdgeActive_def {m : ℕ} (w : Fin m → ℤ) (e : WarmupEdge m) :
    warmupEdgeActive w e =
      match e with
      | .edgeU _ => True
      | .edgeU' _ => True
      | .rootU i k => (k : ℤ) < w i - (warmupPathDeg m i.1 : ℤ)
      | .rootU' i k =>
          (k : ℤ) < w (Fin.castLE (Nat.sub_le m 1) i) - (warmupPathDeg (m - 1) i.1 : ℤ) := by
  cases e <;> rfl

/-- Path edges `edgeU i` are unconditionally active. -/
@[simp, grind =]
theorem warmupEdgeActive_edgeU {m : ℕ} (w : Fin m → ℤ) (i : Fin (m - 1)) :
    warmupEdgeActive w (.edgeU i) ↔ True := Iff.rfl

/-- Path edges `edgeU' i` are unconditionally active. -/
@[simp, grind =]
theorem warmupEdgeActive_edgeU' {m : ℕ} (w : Fin m → ℤ) (i : Fin (m - 2)) :
    warmupEdgeActive w (.edgeU' i) ↔ True := Iff.rfl

/-- Root-to-`pathU i` edge `rootU i k` is active iff `k < w i - warmupPathDeg m i`. -/
@[simp, grind =]
theorem warmupEdgeActive_rootU {m : ℕ} (w : Fin m → ℤ) (i : Fin m) (k : ℕ) :
    warmupEdgeActive w (.rootU i k) ↔ (k : ℤ) < w i - (warmupPathDeg m i.1 : ℤ) := Iff.rfl

/-- Root-to-`pathU' i` edge `rootU' i k` is active iff `k < w i - warmupPathDeg (m - 1) i`. -/
@[simp, grind =]
theorem warmupEdgeActive_rootU' {m : ℕ} (w : Fin m → ℤ) (i : Fin (m - 1)) (k : ℕ) :
    warmupEdgeActive w (.rootU' i k) ↔
      (k : ℤ) < w (Fin.castLE (Nat.sub_le m 1) i) - (warmupPathDeg (m - 1) i.1 : ℤ) := Iff.rfl

/-- Canonical first endpoint of a candidate edge label in `WarmupEdge m`. -/
def warmupEdgeFst {m : ℕ} : WarmupEdge m → WarmupVertex m
  | .edgeU i => .pathU (Fin.castLE (Nat.sub_le m 1) i)
  | .edgeU' i => .pathU' (Fin.castLE (Nat.sub_le_sub_left (by decide : 1 ≤ 2) m) i)
  | .rootU _ _ => .root
  | .rootU' _ _ => .root

/-- Definitional expansion of `warmupEdgeFst`. -/
theorem warmupEdgeFst_def {m : ℕ} (e : WarmupEdge m) :
    warmupEdgeFst e =
      match e with
      | .edgeU i => .pathU (Fin.castLE (Nat.sub_le m 1) i)
      | .edgeU' i => .pathU' (Fin.castLE (Nat.sub_le_sub_left (by decide : 1 ≤ 2) m) i)
      | .rootU _ _ => .root
      | .rootU' _ _ => .root := by
  cases e <;> rfl

/-- First endpoint of `edgeU i` is `pathU i`. -/
@[simp, grind =]
theorem warmupEdgeFst_edgeU {m : ℕ} (i : Fin (m - 1)) :
    warmupEdgeFst (.edgeU i) = WarmupVertex.pathU (Fin.castLE (Nat.sub_le m 1) i) := rfl

/-- First endpoint of `edgeU' i` is `pathU' i`. -/
@[simp, grind =]
theorem warmupEdgeFst_edgeU' {m : ℕ} (i : Fin (m - 2)) :
    warmupEdgeFst (.edgeU' i) =
      WarmupVertex.pathU' (Fin.castLE (Nat.sub_le_sub_left (by decide : 1 ≤ 2) m) i) := rfl

/-- First endpoint of `rootU i k` is `root`. -/
@[simp, grind =]
theorem warmupEdgeFst_rootU {m : ℕ} (i : Fin m) (k : ℕ) :
    warmupEdgeFst (.rootU i k) = WarmupVertex.root := rfl

/-- First endpoint of `rootU' i k` is `root`. -/
@[simp, grind =]
theorem warmupEdgeFst_rootU' {m : ℕ} (i : Fin (m - 1)) (k : ℕ) :
    warmupEdgeFst (.rootU' i k) = WarmupVertex.root := rfl

/-- Canonical second endpoint of a candidate edge label in `WarmupEdge m`. -/
def warmupEdgeSnd {m : ℕ} : WarmupEdge m → WarmupVertex m
  | .edgeU i => .pathU ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.isLt⟩
  | .edgeU' i =>
      .pathU' ⟨i.1 + 1, Nat.add_lt_of_lt_sub (Nat.lt_of_lt_of_eq i.isLt (Nat.sub_sub m 1 1).symm)⟩
  | .rootU i _ => .pathU i
  | .rootU' i _ => .pathU' i

/-- Definitional expansion of `warmupEdgeSnd`. -/
theorem warmupEdgeSnd_def {m : ℕ} (e : WarmupEdge m) :
    warmupEdgeSnd e =
      match e with
      | .edgeU i => .pathU ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.isLt⟩
      | .edgeU' i =>
          .pathU' ⟨i.1 + 1,
            Nat.add_lt_of_lt_sub (Nat.lt_of_lt_of_eq i.isLt (Nat.sub_sub m 1 1).symm)⟩
      | .rootU i _ => .pathU i
      | .rootU' i _ => .pathU' i := by
  cases e <;> rfl

/-- Second endpoint of `edgeU i` is `pathU (i + 1)`. -/
@[simp, grind =]
theorem warmupEdgeSnd_edgeU {m : ℕ} (i : Fin (m - 1)) :
    warmupEdgeSnd (.edgeU i) = WarmupVertex.pathU ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.isLt⟩ := rfl

/-- Second endpoint of `edgeU' i` is `pathU' (i + 1)`. -/
@[simp, grind =]
theorem warmupEdgeSnd_edgeU' {m : ℕ} (i : Fin (m - 2)) :
    warmupEdgeSnd (.edgeU' i) =
      WarmupVertex.pathU' ⟨i.1 + 1,
        Nat.add_lt_of_lt_sub (Nat.lt_of_lt_of_eq i.isLt (Nat.sub_sub m 1 1).symm)⟩ := rfl

/-- Second endpoint of `rootU i k` is `pathU i`. -/
@[simp, grind =]
theorem warmupEdgeSnd_rootU {m : ℕ} (i : Fin m) (k : ℕ) :
    warmupEdgeSnd (.rootU i k) = WarmupVertex.pathU i := rfl

/-- Second endpoint of `rootU' i k` is `pathU' i`. -/
@[simp, grind =]
theorem warmupEdgeSnd_rootU' {m : ℕ} (i : Fin (m - 1)) (k : ℕ) :
    warmupEdgeSnd (.rootU' i k) = WarmupVertex.pathU' i := rfl

/-- The warm-up multigraph `H_{\boldsymbol w}` on vertex set `WarmupVertex m`, consisting of a
distinguished root vertex joined by parallel edges to two disjoint paths of lengths `m` and
`m - 1`. -/
def warmupMultigraph {m : ℕ} (w : Fin m → ℤ) : Graph (WarmupVertex m) (WarmupEdge m) where
  vertexSet := Set.univ
  edgeSet := {e | warmupEdgeActive w e}
  IsLink e x y :=
    warmupEdgeActive w e ∧
      ((x = warmupEdgeFst e ∧ y = warmupEdgeSnd e) ∨
        (x = warmupEdgeSnd e ∧ y = warmupEdgeFst e))
  isLink_symm _ _ := ⟨fun _ _ h ↦
    ⟨h.1, h.2.elim (fun ⟨hx, hy⟩ ↦ Or.inr ⟨hy, hx⟩) (fun ⟨hx, hy⟩ ↦ Or.inl ⟨hy, hx⟩)⟩⟩
  eq_or_eq_of_isLink_of_isLink := by
    rintro e x y v u ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> simp
  edge_mem_iff_exists_isLink e :=
    ⟨fun he ↦ ⟨warmupEdgeFst e, warmupEdgeSnd e, he, Or.inl ⟨rfl, rfl⟩⟩, fun ⟨_, _, h⟩ ↦ h.1⟩
  left_mem_of_isLink _ _ _ _ := Set.mem_univ _

/-- Definitional characterization of `warmupMultigraph` via vertex set and `IsLink`. -/
theorem warmupMultigraph_def {m : ℕ} (w : Fin m → ℤ) :
    V(warmupMultigraph w) = Set.univ ∧
      E(warmupMultigraph w) = {e | warmupEdgeActive w e} ∧
      ∀ e x y, (warmupMultigraph w).IsLink e x y ↔
        warmupEdgeActive w e ∧
          ((x = warmupEdgeFst e ∧ y = warmupEdgeSnd e) ∨
            (x = warmupEdgeSnd e ∧ y = warmupEdgeFst e)) :=
  ⟨rfl, rfl, fun _ _ _ ↦ Iff.rfl⟩

/-- The vertex set of `warmupMultigraph w` is `Set.univ`. -/
@[simp, grind =]
theorem vertexSet_warmupMultigraph {m : ℕ} (w : Fin m → ℤ) :
    V(warmupMultigraph w) = Set.univ := rfl

/-- The edge set of `warmupMultigraph w` is `{e | warmupEdgeActive w e}`. -/
@[simp, grind =]
theorem edgeSet_warmupMultigraph {m : ℕ} (w : Fin m → ℤ) :
    E(warmupMultigraph w) = {e | warmupEdgeActive w e} := rfl

/-- Incidence characterization for `warmupMultigraph w`. -/
@[simp, grind =]
theorem warmupMultigraph_isLink {m : ℕ} (w : Fin m → ℤ) (e : WarmupEdge m)
    (x y : WarmupVertex m) :
    (warmupMultigraph w).IsLink e x y ↔
      warmupEdgeActive w e ∧
        ((x = warmupEdgeFst e ∧ y = warmupEdgeSnd e) ∨
          (x = warmupEdgeSnd e ∧ y = warmupEdgeFst e)) := Iff.rfl

/-- Finite vertex-set instance for `warmupMultigraph w`. -/
instance instFintypeVertexSetWarmupMultigraph {m : ℕ} (w : Fin m → ℤ) :
    Fintype V(warmupMultigraph w) :=
  Set.fintypeUniv

private lemma warmupEdgeFst_ne_snd {m : ℕ} (e : WarmupEdge m) :
    warmupEdgeFst e ≠ warmupEdgeSnd e := by
  cases e with
  | edgeU i =>
    intro h
    have hv := congrArg Fin.val (WarmupVertex.pathU.inj h)
    dsimp at hv
    omega
  | edgeU' i =>
    intro h
    have hv := congrArg Fin.val (WarmupVertex.pathU'.inj h)
    dsimp at hv
    omega
  | rootU i k => intro h; cases h
  | rootU' i k => intro h; cases h

/-- `warmupMultigraph w` has no self-loops. -/
instance instLooplessWarmupMultigraph {m : ℕ} (w : Fin m → ℤ) :
    (warmupMultigraph w).Loopless where
  not_isLoopAt e x hloop := by
    rw [← Graph.isLink_self_iff, warmupMultigraph_isLink] at hloop
    rcases hloop.2 with ⟨rfl, h⟩ | ⟨rfl, h⟩
    · exact warmupEdgeFst_ne_snd e h
    · exact warmupEdgeFst_ne_snd e h.symm

private lemma finite_nat_cast_lt (B : ℤ) : {k : ℕ | (k : ℤ) < B}.Finite := by
  refine (Finset.range B.natAbs).finite_toSet.subset fun k hk ↦ ?_
  simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_range] at hk ⊢
  have hle := Int.le_natAbs (a := B)
  omega

private lemma finite_edgeSet_warmupMultigraph {m : ℕ} (w : Fin m → ℤ) :
    E(warmupMultigraph w).Finite := by
  let S₁ : Set (WarmupEdge m) := Set.range WarmupEdge.edgeU
  let S₂ : Set (WarmupEdge m) := Set.range WarmupEdge.edgeU'
  let S₃ : Set (WarmupEdge m) :=
    ⋃ i : Fin m, (WarmupEdge.rootU i) '' {k : ℕ | (k : ℤ) < w i - (warmupPathDeg m i.1 : ℤ)}
  let S₄ : Set (WarmupEdge m) :=
    ⋃ i : Fin (m - 1), (WarmupEdge.rootU' i) ''
      {k : ℕ | (k : ℤ) < w (Fin.castLE (Nat.sub_le m 1) i) - (warmupPathDeg (m - 1) i.1 : ℤ)}
  have hfin : (S₁ ∪ S₂ ∪ S₃ ∪ S₄).Finite :=
    (((Set.finite_range _).union (Set.finite_range _)).union
      (Set.finite_iUnion fun i ↦ (finite_nat_cast_lt _).image _)).union
      (Set.finite_iUnion fun i ↦ (finite_nat_cast_lt _).image _)
  refine hfin.subset fun e he ↦ ?_
  cases e with
  | edgeU i => exact Or.inl (Or.inl (Or.inl ⟨i, rfl⟩))
  | edgeU' i => exact Or.inl (Or.inl (Or.inr ⟨i, rfl⟩))
  | rootU i k => exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨i, k, he, rfl⟩))
  | rootU' i k => exact Or.inr (Set.mem_iUnion.mpr ⟨i, k, he, rfl⟩)

/-- Finite edge-set instance for `warmupMultigraph w`. -/
instance instFiniteEdgeSetWarmupMultigraph {m : ℕ} (w : Fin m → ℤ) :
    Finite E(warmupMultigraph w) :=
  (finite_edgeSet_warmupMultigraph w).to_subtype

private lemma ncard_nat_cast_lt_of_nonneg {N : ℤ} (hN : 0 ≤ N) :
    ({k : ℕ | (k : ℤ) < N}.ncard : ℤ) = N := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hN
  have hset : {k : ℕ | (k : ℤ) < (n : ℤ)} = (Finset.range n : Set ℕ) := by
    ext k
    simp
  rw [hset, Set.ncard_coe_finset, Finset.card_range]

/-- Under `2 ≤ w i`, the number of parallel edges in `warmupMultigraph w` between `root` and
`pathU i` equals `w i - warmupPathDeg m i`. -/
theorem ncard_isLink_root_pathU {m : ℕ} {w : Fin m → ℤ} (i : Fin m) (hwi : 2 ≤ w i) :
    ({e | (warmupMultigraph w).IsLink e WarmupVertex.root (WarmupVertex.pathU i)}.ncard : ℤ) =
      w i - (warmupPathDeg m i.1 : ℤ) := by
  have hset : {e | (warmupMultigraph w).IsLink e WarmupVertex.root (WarmupVertex.pathU i)} =
      (WarmupEdge.rootU i) '' {k : ℕ | (k : ℤ) < w i - (warmupPathDeg m i.1 : ℤ)} := by
    ext e
    cases e <;> simp +contextual [eq_comm]
  have hinj : Function.Injective (WarmupEdge.rootU i) := fun _ _ h ↦ (WarmupEdge.rootU.inj h).2
  have hdeg : (warmupPathDeg m i.1 : ℤ) ≤ 2 := by exact_mod_cast warmupPathDeg_le_two m i.1
  rw [hset, Set.ncard_image_of_injective _ hinj, ncard_nat_cast_lt_of_nonneg (by omega)]

/-- Under `2 ≤ w (Fin.castLE (Nat.sub_le m 1) i)`, the number of parallel edges in
`warmupMultigraph w` between `root` and `pathU' i` equals
`w (Fin.castLE (Nat.sub_le m 1) i) - warmupPathDeg (m - 1) i`. -/
theorem ncard_isLink_root_pathU' {m : ℕ} {w : Fin m → ℤ} (i : Fin (m - 1))
    (hwi : 2 ≤ w (Fin.castLE (Nat.sub_le m 1) i)) :
    ({e | (warmupMultigraph w).IsLink e WarmupVertex.root (WarmupVertex.pathU' i)}.ncard : ℤ) =
      w (Fin.castLE (Nat.sub_le m 1) i) - (warmupPathDeg (m - 1) i.1 : ℤ) := by
  have hset : {e | (warmupMultigraph w).IsLink e WarmupVertex.root (WarmupVertex.pathU' i)} =
      (WarmupEdge.rootU' i) ''
        {k : ℕ |
          (k : ℤ) < w (Fin.castLE (Nat.sub_le m 1) i) - (warmupPathDeg (m - 1) i.1 : ℤ)} := by
    ext e
    cases e <;> simp +contextual [eq_comm]
  have hinj : Function.Injective (WarmupEdge.rootU' i) := fun _ _ h ↦ (WarmupEdge.rootU'.inj h).2
  have hdeg : (warmupPathDeg (m - 1) i.1 : ℤ) ≤ 2 := by
    exact_mod_cast warmupPathDeg_le_two (m - 1) i.1
  rw [hset, Set.ncard_image_of_injective _ hinj, ncard_nat_cast_lt_of_nonneg (by omega)]

end WarmupMultigraph

/-! ### 3. Connectedness and block reduced Laplacian -/

section ConnectedAndLaplacian

private lemma warmupPathDeg_zero_le_one (r : ℕ) : warmupPathDeg r 0 ≤ 1 := by
  rw [warmupPathDeg_def]
  split_ifs <;> omega

private lemma reachable_pathU_of_zero {m : ℕ} (w : Fin m → ℤ) :
    ∀ (n : ℕ) (hn : n < m),
      (warmupMultigraph w).Reachable
        (WarmupVertex.pathU ⟨0, Nat.zero_lt_of_lt hn⟩)
        (WarmupVertex.pathU ⟨n, hn⟩)
  | 0, hn => Graph.Reachable.refl (Set.mem_univ _)
  | k + 1, hn => by
      have hk : k < m := Nat.lt_of_succ_lt hn
      have hkm1 : k < m - 1 := by omega
      have hlink : (warmupMultigraph w).IsLink (.edgeU ⟨k, hkm1⟩)
          (.pathU ⟨k, hk⟩) (.pathU ⟨k + 1, hn⟩) :=
        ⟨trivial, Or.inl ⟨rfl, rfl⟩⟩
      exact (reachable_pathU_of_zero w k hk).trans hlink.reachable

private lemma reachable_pathU'_of_zero {m : ℕ} (w : Fin m → ℤ) :
    ∀ (n : ℕ) (hn : n < m - 1),
      (warmupMultigraph w).Reachable
        (WarmupVertex.pathU' ⟨0, Nat.zero_lt_of_lt hn⟩)
        (WarmupVertex.pathU' ⟨n, hn⟩)
  | 0, hn => Graph.Reachable.refl (Set.mem_univ _)
  | k + 1, hn => by
      have hk : k < m - 1 := Nat.lt_of_succ_lt hn
      have hkm2 : k < m - 2 := by omega
      have hlink : (warmupMultigraph w).IsLink (.edgeU' ⟨k, hkm2⟩)
          (.pathU' ⟨k, hk⟩) (.pathU' ⟨k + 1, hn⟩) :=
        ⟨trivial, Or.inl ⟨rfl, rfl⟩⟩
      exact (reachable_pathU'_of_zero w k hk).trans hlink.reachable

/-- For every `m : ℕ` and every integer vector `w : Fin m → ℤ` satisfying `∀ i, 2 ≤ w i`, the
warm-up multigraph `warmupMultigraph w` is connected. -/
theorem connected_warmupMultigraph {m : ℕ} {w : Fin m → ℤ} (hw : ∀ i, 2 ≤ w i) :
    (warmupMultigraph w).Connected := by
  have hroot : ∀ z : WarmupVertex m, (warmupMultigraph w).Reachable WarmupVertex.root z := by
    intro z
    cases z with
    | root => exact Graph.Reachable.refl (Set.mem_univ _)
    | pathU i =>
      let i₀ : Fin m := ⟨0, Nat.zero_lt_of_lt i.isLt⟩
      have hdeg : (warmupPathDeg m i₀.1 : ℤ) ≤ 1 := by exact_mod_cast warmupPathDeg_zero_le_one m
      have hw0 : 2 ≤ w i₀ := hw i₀
      have hact : warmupEdgeActive w (.rootU i₀ 0) := by
        rw [warmupEdgeActive_rootU]
        omega
      have hlink0 : (warmupMultigraph w).IsLink (.rootU i₀ 0) .root (.pathU i₀) :=
        ⟨hact, Or.inl ⟨rfl, rfl⟩⟩
      exact hlink0.reachable.trans (reachable_pathU_of_zero w i.1 i.isLt)
    | pathU' i =>
      let i'₀ : Fin (m - 1) := ⟨0, Nat.zero_lt_of_lt i.isLt⟩
      have hdeg : (warmupPathDeg (m - 1) i'₀.1 : ℤ) ≤ 1 := by
        exact_mod_cast warmupPathDeg_zero_le_one (m - 1)
      have hw0 : 2 ≤ w (Fin.castLE (Nat.sub_le m 1) i'₀) := hw _
      have hact : warmupEdgeActive w (.rootU' i'₀ 0) := by
        rw [warmupEdgeActive_rootU']
        omega
      have hlink0 : (warmupMultigraph w).IsLink (.rootU' i'₀ 0) .root (.pathU' i'₀) :=
        ⟨hact, Or.inl ⟨rfl, rfl⟩⟩
      exact hlink0.reachable.trans (reachable_pathU'_of_zero w i.1 i.isLt)
  exact Graph.connected_iff_forall_reachable.mpr
    ⟨⟨WarmupVertex.root, Set.mem_univ _⟩, fun x y _ _ ↦ (hroot x).symm.trans (hroot y)⟩

/-- Canonical equivalence indexing the non-root vertices of `warmupMultigraph w` in block order
`Fin m ⊕ Fin (m - 1)` corresponding to the `m`-vertex path followed by the `(m - 1)`-vertex
path. -/
def warmupNonRootEquiv {m : ℕ} (w : Fin m → ℤ) :
    Fin m ⊕ Fin (m - 1) ≃ {x : V(warmupMultigraph w) // x ≠ ⟨WarmupVertex.root, trivial⟩} where
  toFun
    | Sum.inl i => ⟨⟨.pathU i, trivial⟩, fun h ↦ by cases Subtype.mk.inj h⟩
    | Sum.inr i => ⟨⟨.pathU' i, trivial⟩, fun h ↦ by cases Subtype.mk.inj h⟩
  invFun
    | ⟨⟨.root, _⟩, hne⟩ => False.elim (hne rfl)
    | ⟨⟨.pathU i, _⟩, _⟩ => Sum.inl i
    | ⟨⟨.pathU' i, _⟩, _⟩ => Sum.inr i
  left_inv x := by rcases x with i | i <;> rfl
  right_inv := by
    rintro ⟨⟨v, _⟩, hne⟩
    cases v with
    | root => exact False.elim (hne rfl)
    | pathU i => rfl
    | pathU' i => rfl

/-- Definitional action of `warmupNonRootEquiv` on `Sum.inl i` in `V(warmupMultigraph w)`. -/
@[grind =]
theorem warmupNonRootEquiv_coe_inl {m : ℕ} (w : Fin m → ℤ) (i : Fin m) :
    (warmupNonRootEquiv w (Sum.inl i)).1 = ⟨WarmupVertex.pathU i, trivial⟩ := rfl

/-- Underlying vertex of `warmupNonRootEquiv w (Sum.inl i)` is `WarmupVertex.pathU i`. -/
@[grind =]
theorem warmupNonRootEquiv_val_inl {m : ℕ} (w : Fin m → ℤ) (i : Fin m) :
    (warmupNonRootEquiv w (Sum.inl i)).1.1 = WarmupVertex.pathU i := rfl

/-- Definitional action of `warmupNonRootEquiv` on `Sum.inr i` in `V(warmupMultigraph w)`. -/
@[grind =]
theorem warmupNonRootEquiv_coe_inr {m : ℕ} (w : Fin m → ℤ) (i : Fin (m - 1)) :
    (warmupNonRootEquiv w (Sum.inr i)).1 = ⟨WarmupVertex.pathU' i, trivial⟩ := rfl

/-- Underlying vertex of `warmupNonRootEquiv w (Sum.inr i)` is `WarmupVertex.pathU' i`. -/
@[grind =]
theorem warmupNonRootEquiv_val_inr {m : ℕ} (w : Fin m → ℤ) (i : Fin (m - 1)) :
    (warmupNonRootEquiv w (Sum.inr i)).1.1 = WarmupVertex.pathU' i := rfl

/-- Definitional characterization of `warmupNonRootEquiv` on `Fin m ⊕ Fin (m - 1)`. -/
theorem warmupNonRootEquiv_def {m : ℕ} (w : Fin m → ℤ) (s : Fin m ⊕ Fin (m - 1)) :
    (warmupNonRootEquiv w s).1 =
      match s with
      | Sum.inl i => ⟨WarmupVertex.pathU i, trivial⟩
      | Sum.inr i => ⟨WarmupVertex.pathU' i, trivial⟩ := by
  rcases s with i | i <;> rfl

private lemma finsum_mem_ite_one_int {β : Type*} {s : Set β} (hs : s.Finite) (P : β → Prop) :
    (∑ᶠ e ∈ s, @ite ℤ (P e) (Classical.propDecidable _) 1 0) =
      ({e ∈ s | P e}.ncard : ℤ) := by
  classical
  rw [finsum_mem_eq_finite_toFinset_sum _ hs]
  have hcongr : (∑ e ∈ hs.toFinset, @ite ℤ (P e) (Classical.propDecidable _) 1 0) =
      ∑ e ∈ hs.toFinset, if P e then (1 : ℤ) else 0 :=
    Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> rfl
  rw [hcongr, Finset.sum_boole]
  congr 1
  rw [← Set.ncard_coe_finset]
  congr 1
  ext e
  simp [hs.mem_toFinset]

private lemma ncard_fin_pred_incident {r i : ℕ} (hi : i < r) :
    {j : Fin (r - 1) | (j : ℕ) = i ∨ (j : ℕ) + 1 = i}.ncard = warmupPathDeg r i := by
  rw [warmupPathDeg_def]
  by_cases hi0 : 0 < i <;> by_cases hir : i + 1 < r
  · let j₁ : Fin (r - 1) := ⟨i - 1, by omega⟩
    let j₂ : Fin (r - 1) := ⟨i, by omega⟩
    have hne : j₂ ≠ j₁ := fun h ↦ by
      have hv := congrArg Fin.val h
      dsimp [j₁, j₂] at hv
      omega
    have hset : {j : Fin (r - 1) | (j : ℕ) = i ∨ (j : ℕ) + 1 = i} = {j₂, j₁} := by
      ext j
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Fin.ext_iff, j₁, j₂]
      omega
    rw [hset, Set.ncard_pair hne, ite_eq_left hi0, ite_eq_left hir]
  · let j₁ : Fin (r - 1) := ⟨i - 1, by omega⟩
    have hset : {j : Fin (r - 1) | (j : ℕ) = i ∨ (j : ℕ) + 1 = i} = {j₁} := by
      ext j
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Fin.ext_iff, j₁]
      have hj := j.isLt
      omega
    rw [hset, Set.ncard_singleton, ite_eq_left hi0, ite_eq_right hir]
  · let j₂ : Fin (r - 1) := ⟨i, by omega⟩
    have hset : {j : Fin (r - 1) | (j : ℕ) = i ∨ (j : ℕ) + 1 = i} = {j₂} := by
      ext j
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Fin.ext_iff, j₂]
      omega
    rw [hset, Set.ncard_singleton, ite_eq_right hi0, ite_eq_left hir]
  · have hset : {j : Fin (r - 1) | (j : ℕ) = i ∨ (j : ℕ) + 1 = i} = ∅ := by
      ext j
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      have hj := j.isLt
      omega
    rw [hset, Set.ncard_empty, ite_eq_right hi0, ite_eq_right hir]

private lemma ncard_fin_pred_link {r : ℕ} {i j : Fin r} (hij : i ≠ j) :
    ({p : Fin (r - 1) |
        ((p : ℕ) = i ∧ (p : ℕ) + 1 = j) ∨ ((p : ℕ) = j ∧ (p : ℕ) + 1 = i)}.ncard : ℤ) =
      if (i : ℕ) + 1 = j then 1 else if (i : ℕ) = (j : ℕ) + 1 then 1 else 0 := by
  by_cases h1 : (i : ℕ) + 1 = j
  · let p₀ : Fin (r - 1) := ⟨i, by have := j.isLt; omega⟩
    have hset : {p : Fin (r - 1) |
        ((p : ℕ) = i ∧ (p : ℕ) + 1 = j) ∨ ((p : ℕ) = j ∧ (p : ℕ) + 1 = i)} = {p₀} := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Fin.ext_iff, p₀]
      omega
    rw [hset, Set.ncard_singleton, ite_eq_left h1]
    rfl
  · by_cases h2 : (i : ℕ) = (j : ℕ) + 1
    · let p₀ : Fin (r - 1) := ⟨j, by have := i.isLt; omega⟩
      have hset : {p : Fin (r - 1) |
          ((p : ℕ) = i ∧ (p : ℕ) + 1 = j) ∨ ((p : ℕ) = j ∧ (p : ℕ) + 1 = i)} = {p₀} := by
        ext p
        simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Fin.ext_iff, p₀]
        omega
      rw [hset, Set.ncard_singleton, ite_eq_right h1, ite_eq_left h2]
      rfl
    · have hset : {p : Fin (r - 1) |
          ((p : ℕ) = i ∧ (p : ℕ) + 1 = j) ∨ ((p : ℕ) = j ∧ (p : ℕ) + 1 = i)} = ∅ := by
        ext p
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        have hne : (i : ℕ) ≠ j := Fin.val_ne_of_ne hij
        omega
      rw [hset, Set.ncard_empty, ite_eq_right h1, ite_eq_right h2]
      rfl

private lemma weightedLaplacian_warmup_pathU_self {m : ℕ} {w : Fin m → ℤ}
    (hw : ∀ i, 2 ≤ w i) (i : Fin m) :
    (warmupMultigraph w).weightedLaplacian (fun _ ↦ (1 : ℤ))
        ⟨.pathU i, trivial⟩ ⟨.pathU i, trivial⟩ = w i := by
  let G := warmupMultigraph w
  rw [Graph.weightedLaplacian_apply_self,
    finsum_mem_ite_one_int (finite_edgeSet_warmupMultigraph w)]
  let A : Set (WarmupEdge m) := {e | G.IsLink e .root (.pathU i)}
  let B : Set (WarmupEdge m) :=
    WarmupEdge.edgeU '' {j : Fin (m - 1) | (j : ℕ) = i ∨ (j : ℕ) + 1 = i}
  have hinjU : Function.Injective (WarmupEdge.edgeU (m := m)) :=
    fun _ _ h ↦ WarmupEdge.edgeU.inj h
  have hEq : {e ∈ E(G) | G.IsNonloopAt e (.pathU i)} = A ∪ B := by
    ext e
    have hnl_iff : (e ∈ E(G) ∧ G.IsNonloopAt e (.pathU i)) ↔ G.Inc e (.pathU i) :=
      ⟨fun ⟨_, h⟩ ↦ h.inc, fun h ↦ ⟨h.edge_mem, h.isNonloopAt⟩⟩
    rw [Set.mem_ofPred_eq, hnl_iff, Set.mem_union]
    cases e with
    | edgeU j =>
      have hA : WarmupEdge.edgeU j ∉ A := by simp [A, G]
      have hB : WarmupEdge.edgeU j ∈ B ↔ (j : ℕ) = i ∨ (j : ℕ) + 1 = i :=
        hinjU.mem_set_image
      rw [eq_false hA, false_or, hB]
      constructor
      · rintro ⟨y, ⟨_, ⟨h, -⟩ | ⟨h, -⟩⟩⟩
        · exact Or.inl (congrArg Fin.val (WarmupVertex.pathU.inj h)).symm
        · exact Or.inr (congrArg Fin.val (WarmupVertex.pathU.inj h)).symm
      · rintro (h | h)
        · exact ⟨warmupEdgeSnd (.edgeU j), trivial,
            Or.inl ⟨congrArg WarmupVertex.pathU (Fin.ext h.symm), rfl⟩⟩
        · exact ⟨warmupEdgeFst (.edgeU j), trivial,
            Or.inr ⟨congrArg WarmupVertex.pathU (Fin.ext h.symm), rfl⟩⟩
    | edgeU' j =>
      simp [Graph.Inc, G, A, B]
    | rootU j k =>
      have hB : WarmupEdge.rootU j k ∉ B := by simp [B]
      rw [eq_false hB, or_false]
      constructor
      · rintro ⟨y, hact, ⟨h, -⟩ | ⟨h, rfl⟩⟩
        · cases h
        · exact ⟨hact, Or.inl ⟨rfl, h⟩⟩
      · exact fun h ↦ ⟨.root, h.symm⟩
    | rootU' j k =>
      simp [Graph.Inc, G, A, B]
  have hAfin : A.Finite := (finite_edgeSet_warmupMultigraph w).subset fun _ h ↦ h.edge_mem
  have hBfin : B.Finite := Set.toFinite B
  have hdisj : Disjoint A B := Set.disjoint_left.mpr fun e heA heB ↦ by
    obtain ⟨j, _, rfl⟩ := heB
    simp [A, G] at heA
  have hBcard : (B.ncard : ℤ) = warmupPathDeg m i.1 := by
    rw [Set.ncard_image_of_injective _ hinjU, ncard_fin_pred_incident i.isLt]
  rw [hEq, Set.ncard_union_eq hdisj hAfin hBfin, Nat.cast_add, ncard_isLink_root_pathU i (hw i),
    hBcard]
  ring

private lemma weightedLaplacian_warmup_pathU'_self {m : ℕ} {w : Fin m → ℤ}
    (hw : ∀ i, 2 ≤ w i) (i : Fin (m - 1)) :
    (warmupMultigraph w).weightedLaplacian (fun _ ↦ (1 : ℤ))
        ⟨.pathU' i, trivial⟩ ⟨.pathU' i, trivial⟩ =
      w (Fin.castLE (Nat.sub_le m 1) i) := by
  let G := warmupMultigraph w
  rw [Graph.weightedLaplacian_apply_self,
    finsum_mem_ite_one_int (finite_edgeSet_warmupMultigraph w)]
  let A : Set (WarmupEdge m) := {e | G.IsLink e .root (.pathU' i)}
  let B : Set (WarmupEdge m) :=
    WarmupEdge.edgeU' '' {j : Fin (m - 2) | (j : ℕ) = i ∨ (j : ℕ) + 1 = i}
  have hinjU' : Function.Injective (WarmupEdge.edgeU' (m := m)) :=
    fun _ _ h ↦ WarmupEdge.edgeU'.inj h
  have hEq : {e ∈ E(G) | G.IsNonloopAt e (.pathU' i)} = A ∪ B := by
    ext e
    have hnl_iff : (e ∈ E(G) ∧ G.IsNonloopAt e (.pathU' i)) ↔ G.Inc e (.pathU' i) :=
      ⟨fun ⟨_, h⟩ ↦ h.inc, fun h ↦ ⟨h.edge_mem, h.isNonloopAt⟩⟩
    rw [Set.mem_ofPred_eq, hnl_iff, Set.mem_union]
    cases e with
    | edgeU j =>
      simp [Graph.Inc, G, A, B]
    | edgeU' j =>
      have hA : WarmupEdge.edgeU' j ∉ A := by simp [A, G]
      have hB : WarmupEdge.edgeU' j ∈ B ↔ (j : ℕ) = i ∨ (j : ℕ) + 1 = i :=
        hinjU'.mem_set_image
      rw [eq_false hA, false_or, hB]
      constructor
      · rintro ⟨y, ⟨_, ⟨h, -⟩ | ⟨h, -⟩⟩⟩
        · exact Or.inl (congrArg Fin.val (WarmupVertex.pathU'.inj h)).symm
        · exact Or.inr (congrArg Fin.val (WarmupVertex.pathU'.inj h)).symm
      · rintro (h | h)
        · exact ⟨warmupEdgeSnd (.edgeU' j), trivial,
            Or.inl ⟨congrArg WarmupVertex.pathU' (Fin.ext h.symm), rfl⟩⟩
        · exact ⟨warmupEdgeFst (.edgeU' j), trivial,
            Or.inr ⟨congrArg WarmupVertex.pathU' (Fin.ext h.symm), rfl⟩⟩
    | rootU j k =>
      simp [Graph.Inc, G, A, B]
    | rootU' j k =>
      have hB : WarmupEdge.rootU' j k ∉ B := by simp [B]
      rw [eq_false hB, or_false]
      constructor
      · rintro ⟨y, hact, ⟨h, -⟩ | ⟨h, rfl⟩⟩
        · cases h
        · exact ⟨hact, Or.inl ⟨rfl, h⟩⟩
      · exact fun h ↦ ⟨.root, h.symm⟩
  have hAfin : A.Finite := (finite_edgeSet_warmupMultigraph w).subset fun _ h ↦ h.edge_mem
  have hBfin : B.Finite := Set.toFinite B
  have hdisj : Disjoint A B := Set.disjoint_left.mpr fun e heA heB ↦ by
    obtain ⟨j, _, rfl⟩ := heB
    simp [A, G] at heA
  let eqv := finCongr (Nat.sub_sub m 1 1)
  have hB_eq : {j : Fin (m - 2) | (j : ℕ) = i ∨ (j : ℕ) + 1 = i} =
      eqv '' {j : Fin ((m - 1) - 1) | (j : ℕ) = i ∨ (j : ℕ) + 1 = i} := by
    ext j
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    refine ⟨fun hj ↦ ⟨eqv.symm j, hj, eqv.apply_symm_apply j⟩, ?_⟩
    rintro ⟨p, hp, rfl⟩
    exact hp
  have hBcard : (B.ncard : ℤ) = warmupPathDeg (m - 1) i.1 := by
    rw [Set.ncard_image_of_injective _ hinjU', hB_eq,
      Set.ncard_image_of_injective _ eqv.injective, ncard_fin_pred_incident i.isLt]
  rw [hEq, Set.ncard_union_eq hdisj hAfin hBfin, Nat.cast_add,
    ncard_isLink_root_pathU' i (hw _), hBcard]
  ring

private lemma weightedLaplacian_warmup_pathU_ne {m : ℕ} (w : Fin m → ℤ)
    {i j : Fin m} (hij : i ≠ j) :
    (warmupMultigraph w).weightedLaplacian (fun _ ↦ (1 : ℤ))
        ⟨.pathU i, trivial⟩ ⟨.pathU j, trivial⟩ =
      if (i : ℕ) + 1 = j then -1 else if (i : ℕ) = (j : ℕ) + 1 then -1 else 0 := by
  have hne : (⟨.pathU i, trivial⟩ : V(warmupMultigraph w)) ≠ ⟨.pathU j, trivial⟩ :=
    fun h ↦ hij (WarmupVertex.pathU.inj (Subtype.mk.inj h))
  have hinjU : Function.Injective (WarmupEdge.edgeU (m := m)) :=
    fun _ _ h ↦ WarmupEdge.edgeU.inj h
  rw [Graph.weightedLaplacian_apply_of_ne _ _ hne,
    finsum_mem_ite_one_int (finite_edgeSet_warmupMultigraph w)]
  have hset : {e ∈ E(warmupMultigraph w) |
      (warmupMultigraph w).IsLink e (.pathU i) (.pathU j)} =
      WarmupEdge.edgeU '' {p : Fin (m - 1) |
        ((p : ℕ) = i ∧ (p : ℕ) + 1 = j) ∨ ((p : ℕ) = j ∧ (p : ℕ) + 1 = i)} := by
    ext e
    cases e with
    | edgeU p =>
      rw [hinjU.mem_set_image]
      simp only [Set.mem_ofPred_eq, edgeSet_warmupMultigraph, warmupEdgeActive_edgeU,
        warmupMultigraph_isLink, warmupEdgeFst_edgeU, warmupEdgeSnd_edgeU,
        WarmupVertex.pathU.injEq, Fin.ext_iff, Fin.val_castLE, true_and]
      omega
    | _ => simp
  rw [hset, Set.ncard_image_of_injective _ hinjU, ncard_fin_pred_link hij]
  split_ifs <;> rfl

private lemma weightedLaplacian_warmup_pathU'_ne {m : ℕ} (w : Fin m → ℤ)
    {i j : Fin (m - 1)} (hij : i ≠ j) :
    (warmupMultigraph w).weightedLaplacian (fun _ ↦ (1 : ℤ))
        ⟨.pathU' i, trivial⟩ ⟨.pathU' j, trivial⟩ =
      if (i : ℕ) + 1 = j then -1 else if (i : ℕ) = (j : ℕ) + 1 then -1 else 0 := by
  have hne : (⟨.pathU' i, trivial⟩ : V(warmupMultigraph w)) ≠ ⟨.pathU' j, trivial⟩ :=
    fun h ↦ hij (WarmupVertex.pathU'.inj (Subtype.mk.inj h))
  let eqv := finCongr (Nat.sub_sub m 1 1)
  have hinjU' : Function.Injective (WarmupEdge.edgeU' (m := m)) :=
    fun _ _ h ↦ WarmupEdge.edgeU'.inj h
  have hinj : Function.Injective (WarmupEdge.edgeU' ∘ eqv) := hinjU'.comp eqv.injective
  rw [Graph.weightedLaplacian_apply_of_ne _ _ hne,
    finsum_mem_ite_one_int (finite_edgeSet_warmupMultigraph w)]
  have hset : {e ∈ E(warmupMultigraph w) |
      (warmupMultigraph w).IsLink e (.pathU' i) (.pathU' j)} =
      (WarmupEdge.edgeU' ∘ eqv) '' {p : Fin ((m - 1) - 1) |
        ((p : ℕ) = i ∧ (p : ℕ) + 1 = j) ∨ ((p : ℕ) = j ∧ (p : ℕ) + 1 = i)} := by
    ext e
    cases e with
    | edgeU' p =>
      have himg : WarmupEdge.edgeU' p ∈
          (WarmupEdge.edgeU' ∘ eqv) '' {q : Fin ((m - 1) - 1) |
            ((q : ℕ) = i ∧ (q : ℕ) + 1 = j) ∨ ((q : ℕ) = j ∧ (q : ℕ) + 1 = i)} ↔
          ((p : ℕ) = i ∧ (p : ℕ) + 1 = j) ∨ ((p : ℕ) = j ∧ (p : ℕ) + 1 = i) := by
        constructor
        · rintro ⟨q, hq, heq⟩
          have hqp : eqv q = p := hinjU' heq
          subst hqp
          exact hq
        · intro hp
          exact ⟨eqv.symm p, hp, congrArg WarmupEdge.edgeU' (eqv.apply_symm_apply p)⟩
      rw [himg]
      simp only [Set.mem_ofPred_eq, edgeSet_warmupMultigraph, warmupEdgeActive_edgeU',
        warmupMultigraph_isLink, warmupEdgeFst_edgeU', warmupEdgeSnd_edgeU',
        WarmupVertex.pathU'.injEq, Fin.ext_iff, Fin.val_castLE, true_and]
      omega
    | _ => simp
  rw [hset, Set.ncard_image_of_injective _ hinj, ncard_fin_pred_link hij]
  split_ifs <;> rfl

private lemma weightedLaplacian_warmup_pathU_pathU' {m : ℕ} (w : Fin m → ℤ)
    (i : Fin m) (j : Fin (m - 1)) :
    (warmupMultigraph w).weightedLaplacian (fun _ ↦ (1 : ℤ))
        ⟨.pathU i, trivial⟩ ⟨.pathU' j, trivial⟩ = 0 := by
  have hne : (⟨.pathU i, trivial⟩ : V(warmupMultigraph w)) ≠ ⟨.pathU' j, trivial⟩ :=
    fun h ↦ by cases Subtype.mk.inj h
  rw [Graph.weightedLaplacian_apply_of_ne _ _ hne,
    finsum_mem_ite_one_int (finite_edgeSet_warmupMultigraph w)]
  have hset : {e ∈ E(warmupMultigraph w) |
      (warmupMultigraph w).IsLink e (.pathU i) (.pathU' j)} = ∅ := by
    ext e
    cases e <;> simp
  rw [hset, Set.ncard_empty]
  rfl

/-- Under `∀ i, 2 ≤ w i`, deleting the row and column of `root` from the unweighted Laplacian of
`warmupMultigraph w` and indexing the remaining vertices via `warmupNonRootEquiv w` produces the
block-diagonal tridiagonal continuant matrix `diag(T_m(w), T_{m-1}(w))`. -/
theorem reducedLaplacian_warmupMultigraph_submatrix {m : ℕ} {w : Fin m → ℤ}
    (hw : ∀ i, 2 ≤ w i) :
    ((warmupMultigraph w).reducedLaplacian (fun _ ↦ (1 : ℤ)) ⟨WarmupVertex.root, trivial⟩).submatrix
        (warmupNonRootEquiv w) (warmupNonRootEquiv w) =
      Matrix.fromBlocks
        (tridiagContinuant (fun k ↦ if h : k < m then w ⟨k, h⟩ else 0) m) 0 0
        (tridiagContinuant (fun k ↦ if h : k < m then w ⟨k, h⟩ else 0) (m - 1)) := by
  ext x y
  rcases x with i | i <;> rcases y with j | j
  · simp only [Matrix.submatrix_apply, Graph.reducedLaplacian_apply, warmupNonRootEquiv_coe_inl,
      Matrix.fromBlocks_apply₁₁, tridiagContinuant_apply]
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl, dite_eq_left i.isLt]
      exact weightedLaplacian_warmup_pathU_self hw i
    · rw [ite_eq_right (Fin.val_ne_of_ne hij)]
      exact weightedLaplacian_warmup_pathU_ne w hij
  · simp only [Matrix.submatrix_apply, Graph.reducedLaplacian_apply, warmupNonRootEquiv_coe_inl,
      warmupNonRootEquiv_coe_inr, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
    exact weightedLaplacian_warmup_pathU_pathU' w i j
  · simp only [Matrix.submatrix_apply, Graph.reducedLaplacian_apply, warmupNonRootEquiv_coe_inl,
      warmupNonRootEquiv_coe_inr, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
    rw [Graph.weightedLaplacian_symm]
    exact weightedLaplacian_warmup_pathU_pathU' w j i
  · simp only [Matrix.submatrix_apply, Graph.reducedLaplacian_apply, warmupNonRootEquiv_coe_inr,
      Matrix.fromBlocks_apply₂₂, tridiagContinuant_apply]
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl, dite_eq_left (Nat.lt_of_lt_of_le i.isLt (Nat.sub_le m 1))]
      exact weightedLaplacian_warmup_pathU'_self hw i
    · rw [ite_eq_right (Fin.val_ne_of_ne hij)]
      exact weightedLaplacian_warmup_pathU'_ne w hij

end ConnectedAndLaplacian

/-! ### 4. Spanning-tree count and concrete witness -/

section MainPropositionAndWitness

/-- For every `m : ℕ` and every integer vector `w : Fin m → ℤ` satisfying `∀ i, 2 ≤ w i`, the
spanning-tree count of `warmupMultigraph w` equals the product
`continuantVec w * continuantPrefix w (m - 1)`. -/
theorem spanningTreeCount_warmupMultigraph {m : ℕ} {w : Fin m → ℤ} (hw : ∀ i, 2 ≤ w i) :
    ((warmupMultigraph w).spanningTreeCount : ℤ) =
      continuantVec w * continuantPrefix w (m - 1) := by
  rw [← det_reducedLaplacian_one_int (warmupMultigraph w) ⟨WarmupVertex.root, trivial⟩,
    ← Matrix.det_submatrix_equiv_self (warmupNonRootEquiv w),
    reducedLaplacian_warmupMultigraph_submatrix hw,
    Matrix.det_fromBlocks_zero₁₂, det_tridiagContinuant, det_tridiagContinuant,
    ← continuantVec_def, ← continuantPrefix_def]

/-- Concrete witness for `warmupMultigraph` at `m = 3` and `w = ![2, 3, 2]`: the multigraph is
connected on `6` vertices and has `K_3(2, 3, 2) * K_2(2, 3) = 8 * 5 = 40` spanning trees. -/
theorem warmupMultigraph_witness_m3 :
    let w : Fin 3 → ℤ := ![2, 3, 2]
    (warmupMultigraph w).Connected ∧
      V(warmupMultigraph w).ncard = 6 ∧
      (warmupMultigraph w).spanningTreeCount = 40 := by
  intro w
  have hw : ∀ i : Fin 3, 2 ≤ w i := fun i ↦ by fin_cases i <;> decide
  have hcard : V(warmupMultigraph w).ncard = 6 := by
    rw [vertexSet_warmupMultigraph, Set.ncard_univ, Nat.card_eq_fintype_card,
      card_warmupVertex (by decide : 1 ≤ 3)]
  have hst : ((warmupMultigraph w).spanningTreeCount : ℤ) = 40 := by
    rw [spanningTreeCount_warmupMultigraph hw, continuantPrefix_sub_one_eq]
    simp [w]
  exact ⟨connected_warmupMultigraph hw, hcard, by exact_mod_cast hst⟩

end MainPropositionAndWitness

end Papers.arxiv_2605_25088
