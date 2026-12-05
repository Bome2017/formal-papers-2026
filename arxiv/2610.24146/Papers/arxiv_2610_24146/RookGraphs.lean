module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aniruddha Samanta, Deepshikha, Kinkar
   Chandra Das, "Energy of signed graphs and the vertex cover number", arXiv:2610.24146,
   https://arxiv.org/abs/2610.24146. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SignedGraph.NepsProduct
public import PaperLib.Combinatorics.SignedGraph.Simple
public import PaperLib.Combinatorics.Domination.SuperDominationGallai
public import PaperLib.Combinatorics.WeightedSpectrum.Graphs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
public import Mathlib.Data.Fintype.CardEmbedding

import Papers.arxiv_2610_24146.Basic

/-!
# Signed Grid Graphs, Additive Rook Graphs, and Rook Placements

This module formalizes the graph families from Section 1 (`H_r(x, y)` alongside Mathlib's
`completeEquipartiteGraph`) and Section 2 of Samanta, Deepshikha, and Das (`arXiv:2610.24146`):
signed grid graphs (`def-grid`), incidence matrices and the cell graph (`def-incidence`),
additive rook graphs (`def-rook`), membership examples (`ex-members`), grid graph properties
(`lem-grid`), rook placements and characterizations of constant rook weight (`lem-rook` and
`rem-nonneg`), and invariants of additive rook graphs (`cor-rookinv`).
-/

public section

namespace Papers.arxiv_2610_24146

open SimpleGraph Matrix

/-! ### 1. Graph Families `K_{x,...,x}` and `H_r(x, y)` -/

section GraphFamilies

/-- The graph `H_r(x, y)` built from two `r`-partite complete equipartite graphs of part sizes
`x` and `y` by joining the `i`-th part of size `x` completely to the `i`-th part of size `y`
for each `i`. -/
def graphH (r x y : ℕ) : SimpleGraph ((Fin r × Fin x) ⊕ (Fin r × Fin y)) where
  Adj
    | .inl u, .inl v => u.1 ≠ v.1
    | .inr u, .inr v => u.1 ≠ v.1
    | .inl u, .inr v => u.1 = v.1
    | .inr u, .inl v => u.1 = v.1
  symm := ⟨by rintro (u | u) (v | v) h <;> simpa only [ne_comm, eq_comm] using h⟩
  loopless := ⟨by rintro (u | u) h <;> exact h rfl⟩

theorem graphH_def (r x y : ℕ) :
    graphH r x y =
      { Adj := fun
          | .inl u, .inl v => u.1 ≠ v.1
          | .inr u, .inr v => u.1 ≠ v.1
          | .inl u, .inr v => u.1 = v.1
          | .inr u, .inl v => u.1 = v.1
        symm := ⟨by rintro (u | u) (v | v) h <;> simpa only [ne_comm, eq_comm] using h⟩
        loopless := ⟨by rintro (u | u) h <;> exact h rfl⟩ } := by
  unfold graphH; rfl

@[simp]
theorem graphH_adj_inl_inl (r x y : ℕ) (u v : Fin r × Fin x) :
    (graphH r x y).Adj (.inl u) (.inl v) ↔ u.1 ≠ v.1 := by
  unfold graphH; rfl

@[simp]
theorem graphH_adj_inr_inr (r x y : ℕ) (u v : Fin r × Fin y) :
    (graphH r x y).Adj (.inr u) (.inr v) ↔ u.1 ≠ v.1 := by
  unfold graphH; rfl

@[simp]
theorem graphH_adj_inl_inr (r x y : ℕ) (u : Fin r × Fin x) (v : Fin r × Fin y) :
    (graphH r x y).Adj (.inl u) (.inr v) ↔ u.1 = v.1 := by
  unfold graphH; rfl

@[simp]
theorem graphH_adj_inr_inl (r x y : ℕ) (u : Fin r × Fin y) (v : Fin r × Fin x) :
    (graphH r x y).Adj (.inr u) (.inl v) ↔ u.1 = v.1 := by
  unfold graphH; rfl

/-- On two parts, `H_2(x, y)` is isomorphic to `K_{x + y, x + y}`. -/
def graphH_two_iso (x y : ℕ) :
    graphH 2 x y ≃g SimpleGraph.completeEquipartiteGraph 2 (x + y) where
  toFun
    | .inl (i, a) => (i, finSumFinEquiv (.inl a))
    | .inr (i, b) => (i + 1, finSumFinEquiv (.inr b))
  invFun p :=
    match finSumFinEquiv.symm p.2 with
    | .inl a => .inl (p.1, a)
    | .inr b => .inr (p.1 + 1, b)
  left_inv v := by
    rcases v with ⟨i, a⟩ | ⟨i, b⟩
    · simp
    · simp [show i + 1 + 1 = i from by fin_cases i <;> rfl]
  right_inv p := by
    rcases p with ⟨i, k⟩
    cases h : finSumFinEquiv.symm k with
    | inl a =>
      have hk : k = finSumFinEquiv (.inl a) := by
        simpa [h] using (finSumFinEquiv.apply_symm_apply k).symm
      simp [hk]
    | inr b =>
      have hk : k = finSumFinEquiv (.inr b) := by
        simpa [h] using (finSumFinEquiv.apply_symm_apply k).symm
      simp [hk, show i + 1 + 1 = i from by fin_cases i <;> rfl]
  map_rel_iff' {u v} := by
    rcases u with ⟨i, a⟩ | ⟨i, a⟩ <;> rcases v with ⟨j, b⟩ | ⟨j, b⟩ <;>
      fin_cases i <;> fin_cases j <;> simp

/-- A complete equipartite graph with at least two nonempty parts is connected. -/
theorem completeEquipartiteGraph_connected {r x : ℕ} (hr : 2 ≤ r) (hx : 1 ≤ x) :
    (SimpleGraph.completeEquipartiteGraph r x).Connected := by
  refine { nonempty := ⟨(⟨0, by omega⟩, ⟨0, hx⟩)⟩, preconnected := fun u v ↦ ?_ }
  by_cases huv : u.1 = v.1
  · let k : Fin r := if u.1 = ⟨0, by omega⟩ then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hku : u.1 ≠ k := by
      dsimp only [k]; split_ifs with h <;> intro h'
      · have : (0 : ℕ) = 1 := congrArg Fin.val (h.symm.trans h'); omega
      · exact h h'
    let m : Fin r × Fin x := (k, ⟨0, hx⟩)
    exact (Adj.reachable (by simp [m, hku] :
      (SimpleGraph.completeEquipartiteGraph r x).Adj u m)).trans
      (Adj.reachable (by simp [m, ← huv, hku.symm]))
  · exact Adj.reachable (by simp [huv])

/-- For `r ≥ 2` and `x + y ≥ 1`, the graph `H_r(x, y)` is connected. -/
theorem graphH_connected {r x y : ℕ} (hr : 2 ≤ r) (hxy : 1 ≤ x + y) :
    (graphH r x y).Connected := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · have hy : 1 ≤ y := by omega
    refine { nonempty := ⟨.inr (⟨0, by omega⟩, ⟨0, hy⟩)⟩, preconnected := fun u v ↦ ?_ }
    rcases u with ⟨_, kx⟩ | a; · exact Fin.elim0 kx
    rcases v with ⟨_, ky⟩ | b; · exact Fin.elim0 ky
    by_cases hab : a.1 = b.1
    · let k : Fin r := if a.1 = ⟨0, by omega⟩ then ⟨1, by omega⟩ else ⟨0, by omega⟩
      have hka : a.1 ≠ k := by
        dsimp only [k]; split_ifs with h <;> intro h'
        · have : (0 : ℕ) = 1 := congrArg Fin.val (h.symm.trans h'); omega
        · exact h h'
      let m : (Fin r × Fin 0) ⊕ (Fin r × Fin y) := .inr (k, ⟨0, hy⟩)
      exact (Adj.reachable ((graphH_adj_inr_inr r 0 y a (k, ⟨0, hy⟩)).mpr hka)).trans
        (Adj.reachable ((graphH_adj_inr_inr r 0 y (k, ⟨0, hy⟩) b).mpr
          (by rw [← hab]; exact hka.symm)))
    · exact Adj.reachable ((graphH_adj_inr_inr r 0 y a b).mpr hab)
  · refine { nonempty := ⟨.inl (⟨0, by omega⟩, ⟨0, hx⟩)⟩, preconnected := fun u v ↦ ?_ }
    have hreach_inl : ∀ a b : Fin r × Fin x, (graphH r x y).Reachable (.inl a) (.inl b) := by
      intro a b
      by_cases hab : a.1 = b.1
      · let k : Fin r := if a.1 = ⟨0, by omega⟩ then ⟨1, by omega⟩ else ⟨0, by omega⟩
        have hka : a.1 ≠ k := by
          dsimp only [k]; split_ifs with h <;> intro h'
          · have : (0 : ℕ) = 1 := congrArg Fin.val (h.symm.trans h'); omega
          · exact h h'
        exact (Adj.reachable ((graphH_adj_inl_inl r x y a (k, ⟨0, hx⟩)).mpr hka)).trans
          (Adj.reachable ((graphH_adj_inl_inl r x y (k, ⟨0, hx⟩) b).mpr
            (by rw [← hab]; exact hka.symm)))
      · exact Adj.reachable ((graphH_adj_inl_inl r x y a b).mpr hab)
    have hreach_inr : ∀ c : Fin r × Fin y,
        (graphH r x y).Reachable (.inl (c.1, ⟨0, hx⟩)) (.inr c) :=
      fun c ↦ Adj.reachable ((graphH_adj_inl_inr r x y _ c).mpr rfl)
    rcases u with a | c <;> rcases v with b | d
    · exact hreach_inl a b
    · exact (hreach_inl a (d.1, ⟨0, hx⟩)).trans (hreach_inr d)
    · exact (hreach_inr c).symm.trans (hreach_inl (c.1, ⟨0, hx⟩) b)
    · exact (hreach_inr c).symm.trans
        ((hreach_inl (c.1, ⟨0, hx⟩) (d.1, ⟨0, hx⟩)).trans (hreach_inr d))

end GraphFamilies

/-! ### 2. Signed Grid Graphs, Incidence Matrices, and the Cell Graph -/

section SignedGridAndIncidence

/-- Vertex type `⨆ (i, j), Fin (W i j)` of the signed grid graph of `W`. -/
abbrev GridVertex {s t : ℕ} (W : Matrix (Fin s) (Fin t) ℕ) :=
  Σ p : Fin s × Fin t, Fin (W p.1 p.2)

/-- The total number of vertices of `GridVertex W` equals `∑ i, ∑ j, W i j`. -/
theorem card_gridVertex {s t : ℕ} (W : Matrix (Fin s) (Fin t) ℕ) :
    Fintype.card (GridVertex W) = ∑ i : Fin s, ∑ j : Fin t, W i j := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  exact Fintype.sum_prod_type fun p : Fin s × Fin t ↦ W p.1 p.2

/-- The **signed grid graph** `Γ[W]` of an `s × t` nonnegative integer matrix `W`: vertices
sharing only a row are joined by `+1`, and vertices sharing only a column by `-1`. -/
def signedGridGraph {s t : ℕ} (W : Matrix (Fin s) (Fin t) ℕ) : SignedGraph (GridVertex W) where
  ground :=
    { Adj := fun u v ↦ Xor (u.1.1 = v.1.1) (u.1.2 = v.1.2)
      symm := ⟨fun _ _ h ↦ h.imp (fun ⟨h1, h2⟩ ↦ ⟨h1.symm, fun h' ↦ h2 h'.symm⟩)
        (fun ⟨h1, h2⟩ ↦ ⟨h1.symm, fun h' ↦ h2 h'.symm⟩)⟩
      loopless := ⟨fun _ h ↦ by rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> exact h rfl⟩ }
  sign e :=
    Sym2.lift ⟨fun u v ↦ if u.1.1 = v.1.1 then (1 : ℤˣ) else -1,
      fun u v ↦ by simp [eq_comm]⟩ e.1

theorem signedGridGraph_def {s t : ℕ} (W : Matrix (Fin s) (Fin t) ℕ) :
    signedGridGraph W =
      { ground :=
          { Adj := fun u v ↦ Xor (u.1.1 = v.1.1) (u.1.2 = v.1.2)
            symm := ⟨fun _ _ h ↦ h.imp (fun ⟨h1, h2⟩ ↦ ⟨h1.symm, fun h' ↦ h2 h'.symm⟩)
              (fun ⟨h1, h2⟩ ↦ ⟨h1.symm, fun h' ↦ h2 h'.symm⟩)⟩
            loopless := ⟨fun _ h ↦ by rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> exact h rfl⟩ }
        sign := fun e ↦ Sym2.lift ⟨fun u v ↦ if u.1.1 = v.1.1 then (1 : ℤˣ) else -1,
          fun u v ↦ by simp [eq_comm]⟩ e.1 } := by
  unfold signedGridGraph; rfl

@[simp]
theorem signedGridGraph_ground_adj_iff {s t : ℕ} (W : Matrix (Fin s) (Fin t) ℕ)
    {u v : GridVertex W} :
    (signedGridGraph W).ground.Adj u v ↔ Xor (u.1.1 = v.1.1) (u.1.2 = v.1.2) := by
  unfold signedGridGraph; rfl

theorem signedGridGraph_ground_adj_iff_or {s t : ℕ} (W : Matrix (Fin s) (Fin t) ℕ)
    {u v : GridVertex W} :
    (signedGridGraph W).ground.Adj u v ↔
      (u.1.1 = v.1.1 ∧ u.1.2 ≠ v.1.2) ∨ (u.1.2 = v.1.2 ∧ u.1.1 ≠ v.1.1) := by
  unfold signedGridGraph; rfl

/-- Edge-sign formula for `signedGridGraph W`: `+1` on same-row edges and `-1` on same-column
edges. -/
theorem signedGridGraph_edgeSign {s t : ℕ} (W : Matrix (Fin s) (Fin t) ℕ)
    {u v : GridVertex W} (h : (signedGridGraph W).ground.Adj u v) :
    (signedGridGraph W).edgeSign h = if u.1.1 = v.1.1 then 1 else -1 := by
  unfold signedGridGraph; rfl

/-- An edge between vertices in the same row of `signedGridGraph W` has sign `+1`. -/
theorem signedGridGraph_edgeSign_of_row {s t : ℕ} (W : Matrix (Fin s) (Fin t) ℕ)
    {u v : GridVertex W} (h : (signedGridGraph W).ground.Adj u v) (hr : u.1.1 = v.1.1) :
    (signedGridGraph W).edgeSign h = 1 := by
  rw [signedGridGraph_edgeSign, ite_eq_left_iff.mpr fun hne ↦ False.elim (hne hr)]

/-- An edge between vertices in the same column of `signedGridGraph W` has sign `-1`. -/
theorem signedGridGraph_edgeSign_of_col {s t : ℕ} (W : Matrix (Fin s) (Fin t) ℕ)
    {u v : GridVertex W} (h : (signedGridGraph W).ground.Adj u v) (hc : u.1.2 = v.1.2) :
    (signedGridGraph W).edgeSign h = -1 := by
  have hne : u.1.1 ≠ v.1.1 := by
    rcases (signedGridGraph_ground_adj_iff W).mp h with ⟨_, h2⟩ | ⟨_, h2⟩
    · exact False.elim (h2 hc)
    · exact h2
  rw [signedGridGraph_edgeSign, ite_eq_right_iff.mpr fun h1 ↦ False.elim (hne h1)]

/-- The row-incidence matrix `R` of `signedGridGraph W`. -/
def rowIncMatrix {s t : ℕ} (W : Matrix (Fin s) (Fin t) ℕ) :
    Matrix (GridVertex W) (Fin s) ℝ :=
  Matrix.of fun v i ↦ if v.1.1 = i then 1 else 0

theorem rowIncMatrix_def {s t : ℕ} (W : Matrix (Fin s) (Fin t) ℕ) :
    rowIncMatrix W = Matrix.of fun v i ↦ if v.1.1 = i then 1 else 0 := by
  unfold rowIncMatrix; rfl

@[simp]
theorem rowIncMatrix_apply {s t : ℕ} (W : Matrix (Fin s) (Fin t) ℕ)
    (v : GridVertex W) (i : Fin s) :
    rowIncMatrix W v i = if v.1.1 = i then 1 else 0 := by
  unfold rowIncMatrix; rfl

/-- The column-incidence matrix `C` of `signedGridGraph W`. -/
def colIncMatrix {s t : ℕ} (W : Matrix (Fin s) (Fin t) ℕ) :
    Matrix (GridVertex W) (Fin t) ℝ :=
  Matrix.of fun v j ↦ if v.1.2 = j then 1 else 0

theorem colIncMatrix_def {s t : ℕ} (W : Matrix (Fin s) (Fin t) ℕ) :
    colIncMatrix W = Matrix.of fun v j ↦ if v.1.2 = j then 1 else 0 := by
  unfold colIncMatrix; rfl

@[simp]
theorem colIncMatrix_apply {s t : ℕ} (W : Matrix (Fin s) (Fin t) ℕ)
    (v : GridVertex W) (j : Fin t) :
    colIncMatrix W v j = if v.1.2 = j then 1 else 0 := by
  unfold colIncMatrix; rfl

/-- The bipartite **cell graph** of `W` on nonempty rows and nonempty columns. -/
def cellGraph {s t : ℕ} (W : Matrix (Fin s) (Fin t) ℕ) :
    SimpleGraph ({i : Fin s // ∃ j, 0 < W i j} ⊕ {j : Fin t // ∃ i, 0 < W i j}) where
  Adj
    | .inl i, .inr j => 0 < W i.1 j.1
    | .inr j, .inl i => 0 < W i.1 j.1
    | _, _ => False
  symm := ⟨by rintro (i | j) (i' | j') h <;> exact h⟩
  loopless := ⟨by rintro (i | j) h <;> exact h⟩

theorem cellGraph_def {s t : ℕ} (W : Matrix (Fin s) (Fin t) ℕ) :
    cellGraph W =
      { Adj := fun
          | .inl i, .inr j => 0 < W i.1 j.1
          | .inr j, .inl i => 0 < W i.1 j.1
          | _, _ => False
        symm := ⟨by rintro (i | j) (i' | j') h <;> exact h⟩
        loopless := ⟨by rintro (i | j) h <;> exact h⟩ } := by
  unfold cellGraph; rfl

@[simp]
theorem cellGraph_adj_inl_inr {s t : ℕ} (W : Matrix (Fin s) (Fin t) ℕ)
    (i : {i : Fin s // ∃ j, 0 < W i j}) (j : {j : Fin t // ∃ i, 0 < W i j}) :
    (cellGraph W).Adj (.inl i) (.inr j) ↔ 0 < W i.1 j.1 := by
  unfold cellGraph; rfl

@[simp]
theorem cellGraph_adj_inr_inl {s t : ℕ} (W : Matrix (Fin s) (Fin t) ℕ)
    (j : {j : Fin t // ∃ i, 0 < W i j}) (i : {i : Fin s // ∃ j, 0 < W i j}) :
    (cellGraph W).Adj (.inr j) (.inl i) ↔ 0 < W i.1 j.1 := by
  unfold cellGraph; rfl

@[simp]
theorem cellGraph_adj_inl_inl {s t : ℕ} (W : Matrix (Fin s) (Fin t) ℕ)
    (i i' : {i : Fin s // ∃ j, 0 < W i j}) :
    ¬ (cellGraph W).Adj (.inl i) (.inl i') := by
  unfold cellGraph; exact id

@[simp]
theorem cellGraph_adj_inr_inr {s t : ℕ} (W : Matrix (Fin s) (Fin t) ℕ)
    (j j' : {j : Fin t // ∃ i, 0 < W i j}) :
    ¬ (cellGraph W).Adj (.inr j) (.inr j') := by
  unfold cellGraph; exact id

/-- Explicit bipartition of `cellGraph W` into nonempty rows and nonempty columns. -/
theorem cellGraph_isBipartiteWith {s t : ℕ} (W : Matrix (Fin s) (Fin t) ℕ) :
    (cellGraph W).IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) := by
  refine ⟨?_, ?_⟩
  · rw [Set.disjoint_left]; rintro _ ⟨i, rfl⟩ ⟨j, h⟩; cases h
  · rintro (i | j) (i' | j') h
    · exact False.elim (cellGraph_adj_inl_inl W i i' h)
    · exact Or.inl ⟨⟨i, rfl⟩, ⟨j', rfl⟩⟩
    · exact Or.inr ⟨⟨j, rfl⟩, ⟨i', rfl⟩⟩
    · exact False.elim (cellGraph_adj_inr_inr W j j' h)

/-- The cell graph of any matrix `W` is bipartite. -/
theorem cellGraph_isBipartite {s t : ℕ} (W : Matrix (Fin s) (Fin t) ℕ) :
    (cellGraph W).IsBipartite :=
  (cellGraph_isBipartiteWith W).isBipartite

end SignedGridAndIncidence

/-! ### 3. Additive Rook Graphs -/

section AdditiveRookGraph

/-- The `N × N` matrix with `(i, j)`-entry `a i + b j`. -/
def additiveMatrix {N : ℕ} (a b : Fin N → ℕ) : Matrix (Fin N) (Fin N) ℕ :=
  Matrix.of fun i j ↦ a i + b j

theorem additiveMatrix_def {N : ℕ} (a b : Fin N → ℕ) :
    additiveMatrix a b = Matrix.of fun i j ↦ a i + b j := by
  unfold additiveMatrix; rfl

@[simp]
theorem additiveMatrix_apply {N : ℕ} (a b : Fin N → ℕ) (i j : Fin N) :
    additiveMatrix a b i j = a i + b j := by
  unfold additiveMatrix; rfl

/-- Transposing `additiveMatrix a b` swaps `a` and `b`. -/
theorem transpose_additiveMatrix {N : ℕ} (a b : Fin N → ℕ) :
    (additiveMatrix a b)ᵀ = additiveMatrix b a := by
  ext i j; simp [add_comm]

/-- The **additive rook graph** `Rook_N(a, b)`, defined as
`signedGridGraph (additiveMatrix a b)`. -/
def additiveRookGraph {N : ℕ} (a b : Fin N → ℕ) :
    SignedGraph (GridVertex (additiveMatrix a b)) :=
  signedGridGraph (additiveMatrix a b)

theorem additiveRookGraph_def {N : ℕ} (a b : Fin N → ℕ) :
    additiveRookGraph a b = signedGridGraph (additiveMatrix a b) := by
  unfold additiveRookGraph; rfl

/-- The parameter `ℓ = ∑ i, a i + ∑ j, b j` of an additive rook graph. -/
def rookOrder {N : ℕ} (a b : Fin N → ℕ) : ℕ :=
  (∑ i, a i) + (∑ j, b j)

theorem rookOrder_def {N : ℕ} (a b : Fin N → ℕ) :
    rookOrder a b = (∑ i, a i) + (∑ j, b j) := by
  unfold rookOrder; rfl

/-- `1 ≤ rookOrder a b` holds if and only if `a` and `b` are not both zero. -/
theorem one_le_rookOrder_iff {N : ℕ} (a b : Fin N → ℕ) :
    1 ≤ rookOrder a b ↔ a ≠ 0 ∨ b ≠ 0 := by
  rw [rookOrder_def, ← not_iff_not]
  push Not
  simp only [Nat.lt_one_iff, Nat.add_eq_zero_iff, Finset.sum_eq_zero_iff, Finset.mem_univ,
    forall_const, funext_iff, Pi.zero_apply]

/-- The vertex count of `additiveRookGraph a b` equals `N * rookOrder a b`. -/
theorem card_gridVertex_additiveMatrix {N : ℕ} (a b : Fin N → ℕ) :
    Fintype.card (GridVertex (additiveMatrix a b)) = N * rookOrder a b := by
  rw [card_gridVertex, rookOrder_def]
  simp only [additiveMatrix_apply, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, ← Finset.mul_sum]
  ring

end AdditiveRookGraph

/-! ### 4. Examples of Additive Rook Graphs -/

section Examples

/-- `K₁` is signed-isomorphic to `Rook₁((1), (0))`. -/
theorem ex_members_k1_signedIso :
    (⊤ : SimpleGraph (Fin 1)).toAllPos.IsSignedIso (additiveRookGraph ![1] ![0]) := by
  let e : Fin 1 ≃ GridVertex (additiveMatrix ![1] ![0]) :=
    { toFun := fun i ↦ ⟨(i, i), ⟨0, by simp⟩⟩
      invFun := fun v ↦ v.1.1
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨i, j⟩, k⟩ ↦ by fin_cases i; fin_cases j; fin_cases k; rfl }
  refine ⟨⟨{ toEquiv := e, map_rel_iff' := ?_ }, ?_⟩⟩
  · intro u v; fin_cases u; fin_cases v; simp [additiveRookGraph_def, e]
  · intro u v h; fin_cases u; fin_cases v; exact False.elim (h rfl)

/-- `K₁` is switching-isomorphic to `Rook₁((1), (0))`. -/
theorem ex_members_k1_switchingIso :
    (⊤ : SimpleGraph (Fin 1)).toAllPos.IsSwitchingIso (additiveRookGraph ![1] ![0]) :=
  ex_members_k1_signedIso.isSwitchingIso

/-- For `r ≥ 1`, the all-positive `K_{x,...,x}` (`r` parts) is signed-isomorphic to
`Rook_r((x, 0, ..., 0), 0)`. -/
theorem ex_members_completeEquipartite_pos_signedIso {r : ℕ} (hr : 1 ≤ r) (x : ℕ) :
    (SimpleGraph.completeEquipartiteGraph r x).toAllPos.IsSignedIso
      (additiveRookGraph (fun i : Fin r ↦ if i.1 = 0 then x else 0) 0) := by
  let a : Fin r → ℕ := fun i ↦ if i.1 = 0 then x else 0
  let e : Fin r × Fin x ≃ GridVertex (additiveMatrix a 0) :=
    { toFun := fun (j, k) ↦ ⟨(⟨0, hr⟩, j), Fin.cast (by simp [a]) k⟩
      invFun := fun v ↦
        have hv0 : v.1.1.1 = 0 := by
          by_contra hne; have hlt := v.2.isLt; simp [a, hne] at hlt
        (v.1.2, Fin.cast (by simp [a, hv0]) v.2)
      left_inv := fun (_, _) ↦ by ext <;> rfl
      right_inv := fun ⟨⟨i, j⟩, k⟩ ↦ by
        have hi : i.1 = 0 := by
          by_contra hne; have hlt := k.isLt; simp [a, hne] at hlt
        have hi' : i = ⟨0, hr⟩ := Fin.ext hi
        subst hi'; rfl }
  refine ⟨⟨{ toEquiv := e, map_rel_iff' := ?_ }, ?_⟩⟩
  · intro u v; dsimp only [additiveRookGraph]; simp [e, Xor]
  · intro u v h
    refine Eq.trans ?_ (SignedGraph.edgeSign_toAllPos _ h).symm
    dsimp only [additiveRookGraph]
    exact signedGridGraph_edgeSign_of_row _ _ rfl

/-- For `r ≥ 1`, the all-positive `K_{x,...,x}` is switching-isomorphic to
`Rook_r((x, 0, ..., 0), 0)`. -/
theorem ex_members_completeEquipartite_pos_switchingIso {r : ℕ} (hr : 1 ≤ r) (x : ℕ) :
    (SimpleGraph.completeEquipartiteGraph r x).toAllPos.IsSwitchingIso
      (additiveRookGraph (fun i : Fin r ↦ if i.1 = 0 then x else 0) 0) :=
  (ex_members_completeEquipartite_pos_signedIso hr x).isSwitchingIso

/-- For `r ≥ 2`, the all-positive graph `H_r(x, y)` is switching-isomorphic to
`Rook_r((x, y, 0, ..., 0), 0)`. -/
theorem ex_members_graphH_pos_switchingIso {r : ℕ} (hr : 2 ≤ r) (x y : ℕ) :
    (graphH r x y).toAllPos.IsSwitchingIso
      (additiveRookGraph
        (fun i : Fin r ↦ if i.1 = 0 then x else if i.1 = 1 then y else 0) 0) := by
  let r0 : Fin r := ⟨0, by omega⟩
  let r1 : Fin r := ⟨1, hr⟩
  have hr01 : r0 ≠ r1 := fun h ↦ by have := congrArg Fin.val h; simp [r0, r1] at this
  let a : Fin r → ℕ := fun i ↦ if i.1 = 0 then x else if i.1 = 1 then y else 0
  let S := signedGridGraph (additiveMatrix a 0)
  let η : GridVertex (additiveMatrix a 0) → ℤˣ := fun v ↦ if v.1.1 = r1 then -1 else 1
  let toFun : (Fin r × Fin x) ⊕ (Fin r × Fin y) → GridVertex (additiveMatrix a 0)
    | .inl (j, k) => ⟨(r0, j), Fin.cast (by simp [a, r0]) k⟩
    | .inr (j, k) => ⟨(r1, j), Fin.cast (by simp [a, r1]) k⟩
  have hbij : Function.Bijective toFun := by
    refine ⟨fun u v huv ↦ ?_, fun ⟨⟨i, j⟩, k⟩ ↦ ?_⟩
    · rcases u with ⟨i, a'⟩ | ⟨i, a'⟩ <;> rcases v with ⟨j, b'⟩ | ⟨j, b'⟩
      · have hj : i = j := congrArg (fun p ↦ p.1.2) huv
        have hk : a' = b' := Fin.ext (congrArg (fun p ↦ p.2.1) huv)
        subst hj; subst hk; rfl
      · exact False.elim (hr01 (congrArg (fun p ↦ p.1.1) huv))
      · exact False.elim (hr01.symm (congrArg (fun p ↦ p.1.1) huv))
      · have hj : i = j := congrArg (fun p ↦ p.1.2) huv
        have hk : a' = b' := Fin.ext (congrArg (fun p ↦ p.2.1) huv)
        subst hj; subst hk; rfl
    · by_cases hi0 : i = r0
      · subst hi0
        exact ⟨.inl (j, Fin.cast (by simp [a, r0]) k),
          Sigma.ext rfl (heq_of_eq (Fin.ext rfl))⟩
      · by_cases hi1 : i = r1
        · subst hi1
          exact ⟨.inr (j, Fin.cast (by simp [a, r1]) k),
            Sigma.ext rfl (heq_of_eq (Fin.ext rfl))⟩
        · have hi0' : i.1 ≠ 0 := fun h ↦ hi0 (Fin.ext h)
          have hi1' : i.1 ≠ 1 := fun h ↦ hi1 (Fin.ext h)
          have hlt := k.isLt
          simp [a, hi0', hi1'] at hlt
  let e := Equiv.ofBijective toFun hbij
  let iso : (graphH r x y).toAllPos.ground ≃g (S.switchBy η).ground :=
    { toEquiv := e
      map_rel_iff' := by
        intro u v
        dsimp only [S, e, Equiv.ofBijective_apply]
        rcases u with ⟨i, a'⟩ | ⟨i, a'⟩ <;> rcases v with ⟨j, b'⟩ | ⟨j, b'⟩ <;>
          simp [toFun, Xor, hr01, hr01.symm] }
  have hη_inl : ∀ i a', η (iso (.inl (i, a'))) = 1 := fun i a' ↦ by
    change (if r0 = r1 then (-1 : ℤˣ) else 1) = 1; simp [hr01]
  have hη_inr : ∀ i a', η (iso (.inr (i, a'))) = -1 := fun i a' ↦ by
    change (if r1 = r1 then (-1 : ℤˣ) else 1) = -1; simp
  have hiso : (graphH r x y).toAllPos.IsSignedIso (S.switchBy η) := by
    refine ⟨iso, fun {u v} h ↦ ?_⟩
    refine (SignedGraph.edgeSign_switchBy S η _).trans
      (Eq.trans ?_ (SignedGraph.edgeSign_toAllPos _ h).symm)
    rcases u with ⟨i, a'⟩ | ⟨i, a'⟩ <;> rcases v with ⟨j, b'⟩ | ⟨j, b'⟩
    · have hs : S.edgeSign ((iso.map_rel_iff).mpr h) = 1 :=
        signedGridGraph_edgeSign_of_row _ _ rfl
      rw [hη_inl, hs, hη_inl]; rfl
    · have hij : i = j := (graphH_adj_inl_inr r x y _ _).mp h
      have hs : S.edgeSign ((iso.map_rel_iff).mpr h) = -1 :=
        signedGridGraph_edgeSign_of_col _ _
          (show (iso (.inl (i, a'))).1.2 = (iso (.inr (j, b'))).1.2 from hij)
      rw [hη_inl, hs, hη_inr]; rfl
    · have hij : i = j := (graphH_adj_inr_inl r x y _ _).mp h
      have hs : S.edgeSign ((iso.map_rel_iff).mpr h) = -1 :=
        signedGridGraph_edgeSign_of_col _ _
          (show (iso (.inr (i, a'))).1.2 = (iso (.inl (j, b'))).1.2 from hij)
      rw [hη_inr, hs, hη_inl]; rfl
    · have hs : S.edgeSign ((iso.map_rel_iff).mpr h) = 1 :=
        signedGridGraph_edgeSign_of_row _ _ rfl
      rw [hη_inr, hs, hη_inr]; rfl
  exact ⟨S.switchBy η, hiso, (S.isSwitchingEquiv_of_switchBy η).symm⟩

/-- Signed-grid transpose isomorphism: `Γ[Wᵀ]` is signed-isomorphic to `-Γ[W]`. -/
def signedGridGraphTransposeIso {s t : ℕ} (W : Matrix (Fin s) (Fin t) ℕ) :
    (signedGridGraph Wᵀ).SignedIso (-(signedGridGraph W)) where
  toIso :=
    { toFun := fun v ↦ ⟨(v.1.2, v.1.1), v.2⟩
      invFun := fun v ↦ ⟨(v.1.2, v.1.1), v.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := fun {u v} ↦ by
        change (-(signedGridGraph W)).ground.Adj
          ⟨(u.1.2, u.1.1), u.2⟩ ⟨(v.1.2, v.1.1), v.2⟩ ↔ (signedGridGraph Wᵀ).ground.Adj u v
        simp only [SignedGraph.ground_neg, signedGridGraph_ground_adj_iff, Xor]
        tauto }
  map_edgeSign' {u v} h := by
    rw [SignedGraph.edgeSign_neg, signedGridGraph_edgeSign, signedGridGraph_edgeSign]
    change -(if u.1.2 = v.1.2 then (1 : ℤˣ) else -1) = if u.1.1 = v.1.1 then 1 else -1
    by_cases h1 : u.1.1 = v.1.1
    · have h2 : u.1.2 ≠ v.1.2 := by
        rcases (signedGridGraph_ground_adj_iff Wᵀ).mp h with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact h2
        · exact False.elim (h2 h1)
      simp [h1, h2]
    · have h2 : u.1.2 = v.1.2 := by
        rcases (signedGridGraph_ground_adj_iff Wᵀ).mp h with ⟨h2, _⟩ | ⟨h2, _⟩
        · exact False.elim (h1 h2)
        · exact h2
      simp [h1, h2]

/-- `-(Rook_N(a, b))` is signed-isomorphic to `Rook_N(b, a)`. -/
theorem neg_additiveRookGraph_isSignedIso {N : ℕ} (a b : Fin N → ℕ) :
    (-(additiveRookGraph a b)).IsSignedIso (additiveRookGraph b a) := by
  rw [additiveRookGraph_def, additiveRookGraph_def]
  have h1 : (signedGridGraph (additiveMatrix a b)ᵀ).IsSignedIso
      (-(signedGridGraph (additiveMatrix a b))) :=
    ⟨signedGridGraphTransposeIso (additiveMatrix a b)⟩
  rw [transpose_additiveMatrix] at h1
  exact h1.symm

/-- For `r ≥ 1`, `-K_{x,...,x}` is switching-isomorphic to `Rook_r(0, (x, 0, ..., 0))`. -/
theorem ex_members_completeEquipartite_neg_switchingIso {r : ℕ} (hr : 1 ≤ r) (x : ℕ) :
    (SimpleGraph.completeEquipartiteGraph r x).toAllNeg.IsSwitchingIso
      (additiveRookGraph 0 (fun i : Fin r ↦ if i.1 = 0 then x else 0)) := by
  rw [← SignedGraph.neg_toAllPos]
  exact (ex_members_completeEquipartite_pos_switchingIso hr x).neg.trans
    (neg_additiveRookGraph_isSignedIso _ 0).isSwitchingIso

/-- For `r ≥ 2`, `-H_r(x, y)` is switching-isomorphic to `Rook_r(0, (x, y, 0, ..., 0))`. -/
theorem ex_members_graphH_neg_switchingIso {r : ℕ} (hr : 2 ≤ r) (x y : ℕ) :
    (graphH r x y).toAllNeg.IsSwitchingIso
      (additiveRookGraph 0
        (fun i : Fin r ↦ if i.1 = 0 then x else if i.1 = 1 then y else 0)) := by
  rw [← SignedGraph.neg_toAllPos]
  exact (ex_members_graphH_pos_switchingIso hr x y).neg.trans
    (neg_additiveRookGraph_isSignedIso _ 0).isSwitchingIso

/-- `K_N □ (-K_N)` (positive rows, negative columns) is signed-isomorphic to
`Rook_N((1, ..., 1), 0)`. -/
theorem ex_members_boxProd_signedIso (N : ℕ) :
    ((⊤ : SimpleGraph (Fin N)).toAllPos.boxProd (⊤ : SimpleGraph (Fin N)).toAllNeg).IsSignedIso
      (additiveRookGraph (fun _ : Fin N ↦ 1) 0) := by
  let S := (⊤ : SimpleGraph (Fin N)).toAllPos.boxProd (⊤ : SimpleGraph (Fin N)).toAllNeg
  let e : Fin N × Fin N ≃ GridVertex (additiveMatrix (fun _ : Fin N ↦ 1) 0) :=
    { toFun := fun (a, b) ↦ ⟨(b, a), ⟨0, by simp⟩⟩
      invFun := fun v ↦ (v.1.2, v.1.1)
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨b, a⟩, k⟩ ↦ by
        have hk : k.1 = 0 := by have hlt := k.isLt; simp at hlt; omega
        exact Sigma.ext rfl (heq_of_eq (Fin.ext hk.symm)) }
  refine ⟨⟨{ toEquiv := e, map_rel_iff' := ?_ }, ?_⟩⟩
  · intro u v
    dsimp only [S, additiveRookGraph]
    simp only [SignedGraph.ground_boxProd, SimpleGraph.boxProd_adj,
      SignedGraph.ground_toAllPos, SignedGraph.ground_toAllNeg, SimpleGraph.top_adj,
      signedGridGraph_ground_adj_iff, Xor, e, Equiv.coe_fn_mk]
    tauto
  · intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
    have h' := h
    simp only [SignedGraph.ground_boxProd, SimpleGraph.boxProd_adj,
      SignedGraph.ground_toAllPos, SignedGraph.ground_toAllNeg, SimpleGraph.top_adj] at h'
    rcases h' with ⟨ha, rfl⟩ | ⟨hb, rfl⟩
    · have hbox := SignedGraph.edgeSign_boxProd_left (⊤ : SimpleGraph (Fin N)).toAllPos
        (⊤ : SimpleGraph (Fin N)).toAllNeg b₁ ha
      rw [SignedGraph.edgeSign_toAllPos] at hbox
      rw [(S.edgeSign_congr rfl rfl h _).trans hbox]
      dsimp only [additiveRookGraph]
      exact signedGridGraph_edgeSign_of_row _ _ rfl
    · have hbox := SignedGraph.edgeSign_boxProd_right (⊤ : SimpleGraph (Fin N)).toAllPos
        (⊤ : SimpleGraph (Fin N)).toAllNeg a₁ hb
      rw [SignedGraph.edgeSign_toAllNeg] at hbox
      rw [(S.edgeSign_congr rfl rfl h _).trans hbox]
      dsimp only [additiveRookGraph]
      exact signedGridGraph_edgeSign_of_col _ _ rfl

/-- `K_N □ (-K_N)` is switching-isomorphic to `Rook_N((1, ..., 1), 0)`. -/
theorem ex_members_boxProd_switchingIso (N : ℕ) :
    ((⊤ : SimpleGraph (Fin N)).toAllPos.boxProd
        (⊤ : SimpleGraph (Fin N)).toAllNeg).IsSwitchingIso
      (additiveRookGraph (fun _ : Fin N ↦ 1) 0) :=
  (ex_members_boxProd_signedIso N).isSwitchingIso

/-- Structural decomposition of `Rook_3((1, 0, 0), (0, 1, 0))`: every vertex lies in row `0`
or column `1`, every edge lies wholly in row `0` (positive) or wholly in column `1` (negative),
and the shared square `(0, 1)` has size `2`. -/
theorem ex_members_glued_structure :
    let S := additiveRookGraph ![1, 0, 0] ![0, 1, 0]
    (∀ v : GridVertex (additiveMatrix ![1, 0, 0] ![0, 1, 0]), v.1.1 = 0 ∨ v.1.2 = 1) ∧
      (∀ ⦃u v : GridVertex (additiveMatrix ![1, 0, 0] ![0, 1, 0])⦄ (h : S.ground.Adj u v),
        (u.1.1 = 0 ∧ v.1.1 = 0 ∧ S.edgeSign h = 1) ∨
          (u.1.2 = 1 ∧ v.1.2 = 1 ∧ S.edgeSign h = -1)) ∧
      Fintype.card {v : GridVertex (additiveMatrix ![1, 0, 0] ![0, 1, 0]) //
        v.1.1 = 0 ∧ v.1.2 = 1} = 2 := by
  intro S
  have hmem : ∀ v : GridVertex (additiveMatrix ![1, 0, 0] ![0, 1, 0]),
      v.1.1 = 0 ∨ v.1.2 = 1 := by
    intro ⟨⟨i, j⟩, k⟩
    have hpos : 0 < additiveMatrix ![1, 0, 0] ![0, 1, 0] i j := k.pos
    fin_cases i <;> fin_cases j <;> simp_all
  refine ⟨hmem, ?_, ?_⟩
  · intro u v h
    have h' : Xor (u.1.1 = v.1.1) (u.1.2 = v.1.2) := by
      dsimp only [S, additiveRookGraph] at h
      exact (signedGridGraph_ground_adj_iff (additiveMatrix ![1, 0, 0] ![0, 1, 0])).mp h
    rcases h' with ⟨hr, hc⟩ | ⟨hc, hr⟩
    · have hu0 : u.1.1 = 0 := by
        by_contra hu
        have hc1 : u.1.2 = 1 := (hmem u).resolve_left hu
        have hc2 : v.1.2 = 1 := (hmem v).resolve_left (fun hv ↦ hu (hr.trans hv))
        exact hc (hc1.trans hc2.symm)
      refine Or.inl ⟨hu0, hr.symm.trans hu0, ?_⟩
      exact signedGridGraph_edgeSign_of_row _ h hr
    · have hu1 : u.1.2 = 1 := by
        by_contra hu
        have hr1 : u.1.1 = 0 := (hmem u).resolve_right hu
        have hr2 : v.1.1 = 0 := (hmem v).resolve_right (fun hv ↦ hu (hc.trans hv))
        exact hr (hr1.trans hr2.symm)
      refine Or.inr ⟨hu1, hc.symm.trans hu1, ?_⟩
      exact signedGridGraph_edgeSign_of_col _ h hc
  · let e : {v : GridVertex (additiveMatrix ![1, 0, 0] ![0, 1, 0]) //
        v.1.1 = 0 ∧ v.1.2 = 1} ≃ Fin 2 :=
      { toFun := fun ⟨v, hv⟩ ↦ Fin.cast (by rw [hv.1, hv.2]; rfl) v.2
        invFun := fun k ↦ ⟨⟨(0, 1), k⟩, rfl, rfl⟩
        left_inv := fun ⟨⟨⟨i, j⟩, k⟩, hi, hj⟩ ↦ by
          dsimp only at hi hj; subst hi; subst hj; rfl
        right_inv := fun _ ↦ rfl }
    rw [Fintype.card_congr e, Fintype.card_fin]

/-- Row `0` of `Rook_3((1, 0, 0), (0, 1, 0))` induces an all-positive `K_{1,2,1}`. -/
theorem ex_members_glued_row_signedIso :
    ((additiveRookGraph ![1, 0, 0] ![0, 1, 0]).induce {v | v.1.1 = 0}).IsSignedIso
      (SimpleGraph.completeMultipartiteGraphFin ![1, 2, 1]).toAllPos := by
  have hrow : ∀ j : Fin 3, additiveMatrix ![1, 0, 0] ![0, 1, 0] 0 j = ![1, 2, 1] j := by
    intro j; fin_cases j <;> rfl
  let e : {v : GridVertex (additiveMatrix ![1, 0, 0] ![0, 1, 0]) // v.1.1 = 0} ≃
      Σ j : Fin 3, Fin (![1, 2, 1] j) :=
    { toFun := fun ⟨v, hv⟩ ↦ ⟨v.1.2, Fin.cast (by rw [hv, hrow]) v.2⟩
      invFun := fun ⟨j, k⟩ ↦ ⟨⟨(0, j), Fin.cast (hrow j).symm k⟩, rfl⟩
      left_inv := fun ⟨⟨⟨i, j⟩, k⟩, hv⟩ ↦ by dsimp only at hv; subst hv; rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  refine ⟨⟨{ toEquiv := e, map_rel_iff' := ?_ }, ?_⟩⟩
  · intro ⟨u, hu⟩ ⟨v, hv⟩
    change u.1.1 = 0 at hu; change v.1.1 = 0 at hv
    dsimp only [additiveRookGraph]
    simp [e, Xor, hu, hv]
  · intro ⟨u, hu⟩ ⟨v, hv⟩ h
    refine (SignedGraph.edgeSign_toAllPos _ _).trans ?_
    refine Eq.trans ?_ (SignedGraph.edgeSign_induce _ _ h).symm
    dsimp only [additiveRookGraph]
    exact (signedGridGraph_edgeSign_of_row _ h (hu.trans hv.symm)).symm

/-- Column `1` of `Rook_3((1, 0, 0), (0, 1, 0))` induces an all-negative `K_{2,1,1}`. -/
theorem ex_members_glued_col_signedIso :
    ((additiveRookGraph ![1, 0, 0] ![0, 1, 0]).induce {v | v.1.2 = 1}).IsSignedIso
      (SimpleGraph.completeMultipartiteGraphFin ![2, 1, 1]).toAllNeg := by
  have hcol : ∀ i : Fin 3, additiveMatrix ![1, 0, 0] ![0, 1, 0] i 1 = ![2, 1, 1] i := by
    intro i; fin_cases i <;> rfl
  let e : {v : GridVertex (additiveMatrix ![1, 0, 0] ![0, 1, 0]) // v.1.2 = 1} ≃
      Σ i : Fin 3, Fin (![2, 1, 1] i) :=
    { toFun := fun ⟨v, hv⟩ ↦ ⟨v.1.1, Fin.cast (by rw [hv, hcol]) v.2⟩
      invFun := fun ⟨i, k⟩ ↦ ⟨⟨(i, 1), Fin.cast (hcol i).symm k⟩, rfl⟩
      left_inv := fun ⟨⟨⟨i, j⟩, k⟩, hv⟩ ↦ by dsimp only at hv; subst hv; rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  refine ⟨⟨{ toEquiv := e, map_rel_iff' := ?_ }, ?_⟩⟩
  · intro ⟨u, hu⟩ ⟨v, hv⟩
    change u.1.2 = 1 at hu; change v.1.2 = 1 at hv
    dsimp only [additiveRookGraph]
    simp [e, Xor, hu, hv]
  · intro ⟨u, hu⟩ ⟨v, hv⟩ h
    refine (SignedGraph.edgeSign_toAllNeg _ _).trans ?_
    refine Eq.trans ?_ (SignedGraph.edgeSign_induce _ _ h).symm
    dsimp only [additiveRookGraph]
    exact (signedGridGraph_edgeSign_of_col _ h (hu.trans hv.symm)).symm

end Examples

/-! ### 5. Basic Properties of Signed Grid Graphs -/

section GridProperties

/-- Entrywise formula for `R * Rᵀ`: `1` if `u` and `v` lie in the same row, `0` otherwise. -/
theorem rowIncMatrix_mul_transpose_apply {s t : ℕ} (W : Matrix (Fin s) (Fin t) ℕ)
    (u v : GridVertex W) :
    (rowIncMatrix W * (rowIncMatrix W)ᵀ) u v = if u.1.1 = v.1.1 then 1 else 0 := by
  rw [Matrix.mul_apply]
  trans ∑ i : Fin s, (if u.1.1 = i then (1 : ℝ) else 0) * (if v.1.1 = i then 1 else 0)
  · refine Finset.sum_congr rfl fun i _ ↦ ?_; simp [Matrix.transpose_apply]
  rw [Finset.sum_eq_single u.1.1]
  · simp [eq_comm]
  · intro i _ hi; simp [hi.symm]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

/-- Entrywise formula for `C * Cᵀ`: `1` if `u` and `v` lie in the same column, `0` otherwise. -/
theorem colIncMatrix_mul_transpose_apply {s t : ℕ} (W : Matrix (Fin s) (Fin t) ℕ)
    (u v : GridVertex W) :
    (colIncMatrix W * (colIncMatrix W)ᵀ) u v = if u.1.2 = v.1.2 then 1 else 0 := by
  rw [Matrix.mul_apply]
  trans ∑ j : Fin t, (if u.1.2 = j then (1 : ℝ) else 0) * (if v.1.2 = j then 1 else 0)
  · refine Finset.sum_congr rfl fun j _ ↦ ?_; simp [Matrix.transpose_apply]
  rw [Finset.sum_eq_single u.1.2]
  · simp [eq_comm]
  · intro j _ hj; simp [hj.symm]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

/-- Adjacency matrix identity `A(Γ[W]) = R * Rᵀ - C * Cᵀ`. -/
theorem signedGridGraph_adjMatrix_eq {s t : ℕ} (W : Matrix (Fin s) (Fin t) ℕ) :
    (signedGridGraph W).adjMatrix ℝ =
      rowIncMatrix W * (rowIncMatrix W)ᵀ - colIncMatrix W * (colIncMatrix W)ᵀ := by
  classical
  ext u v
  rw [Matrix.sub_apply, rowIncMatrix_mul_transpose_apply, colIncMatrix_mul_transpose_apply]
  by_cases hadj : (signedGridGraph W).ground.Adj u v
  · rw [(signedGridGraph W).adjMatrix_apply_of_adj ℝ hadj, signedGridGraph_edgeSign]
    rcases (signedGridGraph_ground_adj_iff W).mp hadj with ⟨hr, hc⟩ | ⟨hc, hr⟩ <;> simp [hr, hc]
  · rw [(signedGridGraph W).adjMatrix_apply_of_not_adj ℝ hadj]
    have hnot : ¬ Xor (u.1.1 = v.1.1) (u.1.2 = v.1.2) := by
      simpa [signedGridGraph_ground_adj_iff] using hadj
    by_cases hr : u.1.1 = v.1.1 <;> by_cases hc : u.1.2 = v.1.2 <;>
      simp_all [Xor]

/-- `R *ᵥ 1 = 1`. -/
theorem rowIncMatrix_mulVec_one {s t : ℕ} (W : Matrix (Fin s) (Fin t) ℕ) :
    rowIncMatrix W *ᵥ 1 = 1 := by
  ext v; simp [Matrix.mulVec, dotProduct]

/-- `C *ᵥ 1 = 1`. -/
theorem colIncMatrix_mulVec_one {s t : ℕ} (W : Matrix (Fin s) (Fin t) ℕ) :
    colIncMatrix W *ᵥ 1 = 1 := by
  ext v; simp [Matrix.mulVec, dotProduct]

/-- Every diagonal entry of `R * Rᵀ` is `1`. -/
theorem rowIncMatrix_mul_transpose_diag {s t : ℕ} (W : Matrix (Fin s) (Fin t) ℕ)
    (v : GridVertex W) :
    (rowIncMatrix W * (rowIncMatrix W)ᵀ) v v = 1 := by
  simp [rowIncMatrix_mul_transpose_apply]

/-- Every diagonal entry of `C * Cᵀ` is `1`. -/
theorem colIncMatrix_mul_transpose_diag {s t : ℕ} (W : Matrix (Fin s) (Fin t) ℕ)
    (v : GridVertex W) :
    (colIncMatrix W * (colIncMatrix W)ᵀ) v v = 1 := by
  simp [colIncMatrix_mul_transpose_apply]

/-- A subset `U` of `GridVertex W` is independent in `Γ[W]` iff distinct squares meeting `U`
lie in distinct rows and distinct columns. -/
theorem signedGridGraph_isIndepSet_iff {s t : ℕ} (W : Matrix (Fin s) (Fin t) ℕ)
    (U : Set (GridVertex W)) :
    (signedGridGraph W).ground.IsIndepSet U ↔
      ∀ u ∈ U, ∀ v ∈ U, u.1 ≠ v.1 → u.1.1 ≠ v.1.1 ∧ u.1.2 ≠ v.1.2 := by
  constructor
  · intro hU u hu v hv hsq
    have hnadj := hU hu hv (fun h ↦ hsq (congrArg Sigma.fst h))
    simp only [signedGridGraph_ground_adj_iff, Xor] at hnadj
    exact ⟨fun hr ↦ hsq (Prod.ext hr (by_contra fun hc ↦ hnadj (Or.inl ⟨hr, hc⟩))),
      fun hc ↦ hsq (Prod.ext (by_contra fun hr ↦ hnadj (Or.inr ⟨hc, hr⟩)) hc)⟩
  · intro hU u hu v hv _ hadj
    rcases (signedGridGraph_ground_adj_iff W).mp hadj with ⟨hr, hc⟩ | ⟨hc, hr⟩
    · exact (hU u hu v hv (fun h ↦ hc (congrArg Prod.snd h))).1 hr
    · exact (hU u hu v hv (fun h ↦ hr (congrArg Prod.fst h))).2 hc

/-- `Γ[Wᵀ]` is signed-isomorphic to `-Γ[W]`. -/
theorem signedGridGraph_transpose_isSignedIso {s t : ℕ} (W : Matrix (Fin s) (Fin t) ℕ) :
    (signedGridGraph Wᵀ).IsSignedIso (-(signedGridGraph W)) :=
  ⟨signedGridGraphTransposeIso W⟩

/-- `Γ[Wᵀ]` and `Γ[W]` have isomorphic underlying simple graphs. -/
theorem signedGridGraph_transpose_ground_iso {s t : ℕ} (W : Matrix (Fin s) (Fin t) ℕ) :
    Nonempty ((signedGridGraph Wᵀ).ground ≃g (signedGridGraph W).ground) :=
  ⟨(signedGridGraphTransposeIso W).toIso⟩

/-- Reindexing rows and columns by embeddings that preserve `W` and cover all nonzero entries
produces a signed isomorphism on `signedGridGraph` and an isomorphism on `cellGraph`. -/
theorem signedGridGraph_iso_of_embeddings {s t s' t' : ℕ}
    {W : Matrix (Fin s) (Fin t) ℕ} {W' : Matrix (Fin s') (Fin t') ℕ}
    (φ : Fin s ↪ Fin s') (ψ : Fin t ↪ Fin t')
    (h_eq : ∀ i j, W' (φ i) (ψ j) = W i j)
    (h_supp : ∀ i' j', 0 < W' i' j' → (∃ i, φ i = i') ∧ (∃ j, ψ j = j')) :
    (signedGridGraph W).IsSignedIso (signedGridGraph W') ∧
      Nonempty (cellGraph W ≃g cellGraph W') := by
  classical
  let f : GridVertex W → GridVertex W' := fun v ↦
    ⟨(φ v.1.1, ψ v.1.2), Fin.cast (h_eq _ _).symm v.2⟩
  have hf_bij : Function.Bijective f := by
    refine ⟨fun ⟨⟨i₁, j₁⟩, k₁⟩ ⟨⟨i₂, j₂⟩, k₂⟩ huv ↦ ?_, fun ⟨⟨i', j'⟩, k'⟩ ↦ ?_⟩
    · have hi : i₁ = i₂ := φ.injective (congrArg (Prod.fst ∘ Sigma.fst) huv)
      have hj : j₁ = j₂ := ψ.injective (congrArg (Prod.snd ∘ Sigma.fst) huv)
      subst hi; subst hj
      have hk : k₁ = k₂ := Fin.ext (congrArg (fun p : GridVertex W' ↦ p.2.1) huv)
      subst hk; rfl
    · obtain ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩ := h_supp i' j' k'.pos
      exact ⟨⟨(i, j), Fin.cast (h_eq i j) k'⟩, by simp [f]⟩
  let eV := Equiv.ofBijective f hf_bij
  have hiso_S : (signedGridGraph W).IsSignedIso (signedGridGraph W') := by
    refine ⟨⟨{ toEquiv := eV, map_rel_iff' := ?_ }, ?_⟩⟩
    · intro u v; simp [eV, f, φ.injective.eq_iff, ψ.injective.eq_iff]
    · intro u v h
      rw [signedGridGraph_edgeSign, signedGridGraph_edgeSign]
      change (if (eV u).1.1 = (eV v).1.1 then (1 : ℤˣ) else -1) = _
      simp [eV, f, φ.injective.eq_iff]
  let g : ({i : Fin s // ∃ j, 0 < W i j} ⊕ {j : Fin t // ∃ i, 0 < W i j}) →
      ({i' : Fin s' // ∃ j', 0 < W' i' j'} ⊕ {j' : Fin t' // ∃ i', 0 < W' i' j'}) := fun
    | .inl i => .inl ⟨φ i.1, let ⟨j, hj⟩ := i.2; ⟨ψ j, (h_eq i.1 j).symm ▸ hj⟩⟩
    | .inr j => .inr ⟨ψ j.1, let ⟨i, hi⟩ := j.2; ⟨φ i, (h_eq i j.1).symm ▸ hi⟩⟩
  have hg_bij : Function.Bijective g := by
    refine ⟨fun x y hxy ↦ ?_, fun y ↦ ?_⟩
    · rcases x with i | j <;> rcases y with i' | j'
      · simp only [g, Sum.inl.injEq, Subtype.ext_iff] at hxy
        exact congrArg Sum.inl (Subtype.ext (φ.injective hxy))
      · simp [g] at hxy
      · simp [g] at hxy
      · simp only [g, Sum.inr.injEq, Subtype.ext_iff] at hxy
        exact congrArg Sum.inr (Subtype.ext (ψ.injective hxy))
    · rcases y with ⟨i', j', hij⟩ | ⟨j', i', hij⟩
      · obtain ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩ := h_supp i' j' hij
        exact ⟨.inl ⟨i, j, (h_eq i j) ▸ hij⟩, rfl⟩
      · obtain ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩ := h_supp i' j' hij
        exact ⟨.inr ⟨j, i, (h_eq i j) ▸ hij⟩, rfl⟩
  let eB := Equiv.ofBijective g hg_bij
  refine ⟨hiso_S, ⟨{ toEquiv := eB, map_rel_iff' := fun {x y} ↦ ?_ }⟩⟩
  rcases x with i | j <;> rcases y with i' | j' <;> simp [eB, g, h_eq]

/-- Pad an `s × t` matrix with zero rows up to a `t × t` square matrix. -/
def padRows {s t : ℕ} (W : Matrix (Fin s) (Fin t) ℕ) : Matrix (Fin t) (Fin t) ℕ :=
  Matrix.of fun i j ↦ if h : i.1 < s then W ⟨i.1, h⟩ j else 0

theorem padRows_def {s t : ℕ} (W : Matrix (Fin s) (Fin t) ℕ) :
    padRows W = Matrix.of fun i j ↦ if h : i.1 < s then W ⟨i.1, h⟩ j else 0 := by
  unfold padRows; rfl

@[simp]
theorem padRows_apply {s t : ℕ} (W : Matrix (Fin s) (Fin t) ℕ) (i j : Fin t) :
    padRows W i j = if h : i.1 < s then W ⟨i.1, h⟩ j else 0 := by
  unfold padRows; rfl

/-- Pad an `s × t` matrix with zero columns up to an `s × s` square matrix. -/
def padCols {s t : ℕ} (W : Matrix (Fin s) (Fin t) ℕ) : Matrix (Fin s) (Fin s) ℕ :=
  Matrix.of fun i j ↦ if h : j.1 < t then W i ⟨j.1, h⟩ else 0

theorem padCols_def {s t : ℕ} (W : Matrix (Fin s) (Fin t) ℕ) :
    padCols W = Matrix.of fun i j ↦ if h : j.1 < t then W i ⟨j.1, h⟩ else 0 := by
  unfold padCols; rfl

@[simp]
theorem padCols_apply {s t : ℕ} (W : Matrix (Fin s) (Fin t) ℕ) (i j : Fin s) :
    padCols W i j = if h : j.1 < t then W i ⟨j.1, h⟩ else 0 := by
  unfold padCols; rfl

/-- Adding zero rows preserves `signedGridGraph` up to signed isomorphism and `cellGraph` up to
graph isomorphism. -/
theorem signedGridGraph_padRows_iso {s t : ℕ} (W : Matrix (Fin s) (Fin t) ℕ) (hst : s ≤ t) :
    (signedGridGraph W).IsSignedIso (signedGridGraph (padRows W)) ∧
      Nonempty (cellGraph W ≃g cellGraph (padRows W)) := by
  refine signedGridGraph_iso_of_embeddings (Fin.castLEEmb hst) (Function.Embedding.refl _) ?_ ?_
  · intro i j; simp [i.isLt]
  · intro i' j' hpos
    have hi' : i'.1 < s := by by_contra h; simp [h] at hpos
    exact ⟨⟨⟨i'.1, hi'⟩, rfl⟩, ⟨j', rfl⟩⟩

/-- Adding zero columns preserves `signedGridGraph` up to signed isomorphism and `cellGraph` up
to graph isomorphism. -/
theorem signedGridGraph_padCols_iso {s t : ℕ} (W : Matrix (Fin s) (Fin t) ℕ) (hts : t ≤ s) :
    (signedGridGraph W).IsSignedIso (signedGridGraph (padCols W)) ∧
      Nonempty (cellGraph W ≃g cellGraph (padCols W)) := by
  refine signedGridGraph_iso_of_embeddings (Function.Embedding.refl _) (Fin.castLEEmb hts) ?_ ?_
  · intro i j; simp [j.isLt]
  · intro i' j' hpos
    have hj' : j'.1 < t := by by_contra h; simp [h] at hpos
    exact ⟨⟨i', rfl⟩, ⟨⟨j'.1, hj'⟩, rfl⟩⟩

/-- If `Γ[W]` is connected, then its cell graph is connected. -/
theorem cellGraph_connected_of_signedGridGraph_connected {s t : ℕ} (W : Matrix (Fin s) (Fin t) ℕ)
    (hconn : (signedGridGraph W).ground.Connected) :
    (cellGraph W).Connected := by
  let rowMk : GridVertex W →
      ({i : Fin s // ∃ j, 0 < W i j} ⊕ {j : Fin t // ∃ i, 0 < W i j}) :=
    fun v ↦ .inl ⟨v.1.1, v.1.2, v.2.pos⟩
  obtain ⟨v₀⟩ := hconn.nonempty
  have hwalk : ∀ {u v : GridVertex W}, (signedGridGraph W).ground.Walk u v →
      (cellGraph W).Reachable (rowMk u) (rowMk v) := by
    intro u v w
    induction w with
    | nil => exact .rfl
    | @cons u x v hux _ ih =>
      refine .trans ?_ ih
      rcases (signedGridGraph_ground_adj_iff W).mp hux with ⟨hr, _⟩ | ⟨hc, _⟩
      · have heq : rowMk u = rowMk x := by
          simp only [rowMk, Sum.inl.injEq, Subtype.ext_iff]; exact hr
        rw [heq]
      · let c : {j : Fin t // ∃ i, 0 < W i j} := ⟨u.1.2, u.1.1, u.2.pos⟩
        have h1 : (cellGraph W).Adj (rowMk u) (.inr c) :=
          (cellGraph_adj_inl_inr W _ _).mpr u.2.pos
        have h2 : (cellGraph W).Adj (.inr c) (rowMk x) :=
          (cellGraph_adj_inr_inl W _ _).mpr (by simpa [c, hc] using x.2.pos)
        exact h1.reachable.trans h2.reachable
  refine { nonempty := ⟨rowMk v₀⟩, preconnected := fun a b ↦ ?_ }
  have hex : ∀ x : {i : Fin s // ∃ j, 0 < W i j} ⊕ {j : Fin t // ∃ i, 0 < W i j},
      ∃ v : GridVertex W, (cellGraph W).Reachable x (rowMk v) := by
    rintro (⟨i, j, hij⟩ | ⟨j, i, hij⟩)
    · exact ⟨⟨(i, j), ⟨0, hij⟩⟩, .rfl⟩
    · exact ⟨⟨(i, j), ⟨0, hij⟩⟩, Adj.reachable ((cellGraph_adj_inr_inl W _ _).mpr hij)⟩
  obtain ⟨u, hu⟩ := hex a
  obtain ⟨v, hv⟩ := hex b
  obtain ⟨w⟩ := (hconn u v).some |> Nonempty.intro
  exact hu.trans ((hwalk w).trans hv.symm)

end GridProperties

/-! ### 6. Rook Placements and Invariants -/

section RookPlacementsAndInvariants

/-- Total number of vertices on the squares `(i, φ i)` occupied by `φ : Fin s ↪ Fin t`. -/
def rookWeight {s t : ℕ} (W : Matrix (Fin s) (Fin t) ℕ) (φ : Fin s ↪ Fin t) : ℕ :=
  ∑ i : Fin s, W i (φ i)

theorem rookWeight_def {s t : ℕ} (W : Matrix (Fin s) (Fin t) ℕ) (φ : Fin s ↪ Fin t) :
    rookWeight W φ = ∑ i : Fin s, W i (φ i) := by
  unfold rookWeight; rfl

private theorem card_filter_eq_rookWeight {s t : ℕ} (W : Matrix (Fin s) (Fin t) ℕ)
    (φ : Fin s ↪ Fin t) :
    (Finset.univ.filter fun v : GridVertex W ↦ φ v.1.1 = v.1.2).card = rookWeight W φ := by
  classical
  let U : Finset (GridVertex W) := Finset.univ.filter fun v ↦ φ v.1.1 = v.1.2
  let e : U ≃ Σ i : Fin s, Fin (W i (φ i)) :=
    { toFun := fun ⟨v, hv⟩ ↦ ⟨v.1.1, Fin.cast (by
        simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hv; rw [hv]) v.2⟩
      invFun := fun ⟨i, k⟩ ↦ ⟨⟨(i, φ i), k⟩, by simp [U]⟩
      left_inv := fun ⟨⟨⟨i, j⟩, k⟩, hv⟩ ↦ by
        simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hv
        subst hv; rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [← Fintype.card_coe U, Fintype.card_congr e, Fintype.card_sigma]
  simp [rookWeight_def]

/-- Every rook placement gives an independent set of cardinality `rookWeight W φ`, so
`rookWeight W φ ≤ α(Γ[W])`. -/
theorem rookWeight_le_indepNum {s t : ℕ} (W : Matrix (Fin s) (Fin t) ℕ) (φ : Fin s ↪ Fin t) :
    rookWeight W φ ≤ (signedGridGraph W).ground.indepNum := by
  classical
  let U : Finset (GridVertex W) := Finset.univ.filter fun v ↦ φ v.1.1 = v.1.2
  have hU : (signedGridGraph W).ground.IsIndepSet (U : Set (GridVertex W)) := by
    rw [signedGridGraph_isIndepSet_iff]
    intro u hu v hv hsq
    simp only [U, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
    have hr : u.1.1 ≠ v.1.1 := fun heq ↦ hsq (Prod.ext heq (by rw [← hu, ← hv, heq]))
    exact ⟨hr, fun hc ↦ hr (φ.injective (hu.trans (hc.trans hv.symm)))⟩
  rw [← card_filter_eq_rookWeight W φ]
  exact hU.card_le_indepNum

/-- When `s ≤ t`, some rook placement achieves the independence number `α(Γ[W])`. -/
theorem exists_rookWeight_eq_indepNum {s t : ℕ} (W : Matrix (Fin s) (Fin t) ℕ) (hst : s ≤ t) :
    ∃ φ : Fin s ↪ Fin t, rookWeight W φ = (signedGridGraph W).ground.indepNum := by
  classical
  obtain ⟨U, hU⟩ := (signedGridGraph W).ground.exists_isNIndepSet_indepNum
  have hU_ind := (signedGridGraph_isIndepSet_iff W (U : Set (GridVertex W))).mp hU.isIndepSet
  let R : Finset (Fin s × Fin t) := U.image Sigma.fst
  have hR : ∀ p ∈ R, ∀ q ∈ R, p ≠ q → p.1 ≠ q.1 ∧ p.2 ≠ q.2 := by
    intro p hp q hq hpq
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hq
    exact hU_ind u hu v hv hpq
  let rows : Finset (Fin s) := R.image Prod.fst
  let cols : Finset (Fin t) := R.image Prod.snd
  have hcard_rows : rows.card = R.card :=
    Finset.card_image_of_injOn fun p hp q hq hpq ↦ by
      by_contra hne; exact (hR p hp q hq hne).1 hpq
  have hcard_cols : cols.card = R.card :=
    Finset.card_image_of_injOn fun p hp q hq hpq ↦ by
      by_contra hne; exact (hR p hp q hq hne).2 hpq
  have hle_rem : Fintype.card {i : Fin s // i ∉ rows} ≤
      Fintype.card {j : Fin t // j ∉ cols} := by
    have hs1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ rows)
    have ht1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ cols)
    simp only [Finset.card_univ, Fintype.card_fin] at hs1 ht1
    simp only [Fintype.card_subtype, Finset.filter_notMem_eq_sdiff]
    omega
  obtain ⟨ψ⟩ := Function.Embedding.nonempty_iff_card_le.mpr hle_rem
  have hex_col : ∀ i ∈ rows, ∃ j : Fin t, (i, j) ∈ R := fun i hi ↦
    let ⟨p, hp, hpi⟩ := Finset.mem_image.mp hi; ⟨p.2, hpi ▸ hp⟩
  let toCol : Fin s → Fin t := fun i ↦
    if hi : i ∈ rows then (hex_col i hi).choose else (ψ ⟨i, hi⟩).1
  have htoCol_mem : ∀ i (hi : i ∈ rows), (i, toCol i) ∈ R := fun i hi ↦ by
    dsimp only [toCol]; split_ifs; exact (hex_col i hi).choose_spec
  have htoCol_not : ∀ i (hi : i ∉ rows), toCol i ∉ cols := fun i hi ↦ by
    dsimp only [toCol]; split_ifs; exact (ψ ⟨i, hi⟩).2
  have hinj : Function.Injective toCol := by
    intro i₁ i₂ heq
    by_cases h₁ : i₁ ∈ rows <;> by_cases h₂ : i₂ ∈ rows
    · by_contra hne
      exact (hR _ (htoCol_mem i₁ h₁) _ (htoCol_mem i₂ h₂)
        (fun h ↦ hne (congrArg Prod.fst h))).2 heq
    · have hc : toCol i₁ ∈ cols := Finset.mem_image.mpr ⟨_, htoCol_mem i₁ h₁, rfl⟩
      exact False.elim (htoCol_not i₂ h₂ (heq ▸ hc))
    · have hc : toCol i₂ ∈ cols := Finset.mem_image.mpr ⟨_, htoCol_mem i₂ h₂, rfl⟩
      exact False.elim (htoCol_not i₁ h₁ (heq.symm ▸ hc))
    · dsimp only [toCol] at heq; split_ifs at heq
      exact congrArg Subtype.val (ψ.injective (Subtype.ext heq))
  let φ : Fin s ↪ Fin t := ⟨toCol, hinj⟩
  refine ⟨φ, le_antisymm (rookWeight_le_indepNum W φ) ?_⟩
  rw [← hU.card_eq, ← card_filter_eq_rookWeight W φ]
  refine Finset.card_le_card fun v hv ↦ ?_
  have hp : v.1 ∈ R := Finset.mem_image.mpr ⟨v, hv, rfl⟩
  have hi : v.1.1 ∈ rows := Finset.mem_image.mpr ⟨v.1, hp, rfl⟩
  have hc : φ v.1.1 = v.1.2 := by
    by_contra hne
    exact (hR _ (htoCol_mem v.1.1 hi) _ hp (fun h ↦ hne (congrArg Prod.snd h))).1 rfl
  simp [hc]

/-- For `s ≤ t`, `α(Γ[W])` is the maximum of `rookWeight W φ` over all `φ : Fin s ↪ Fin t`. -/
theorem indepNum_signedGridGraph_eq_sup {s t : ℕ} (W : Matrix (Fin s) (Fin t) ℕ) (hst : s ≤ t) :
    (signedGridGraph W).ground.indepNum = Finset.univ.sup (rookWeight W) := by
  apply le_antisymm
  · obtain ⟨φ, hφ⟩ := exists_rookWeight_eq_indepNum W hst
    exact hφ ▸ Finset.le_sup (Finset.mem_univ φ)
  · exact Finset.sup_le fun φ _ ↦ rookWeight_le_indepNum W φ

/-- Double counting of rook weights across all injections `φ : Fin s ↪ Fin t`. -/
theorem sum_rookWeight_mul {s t : ℕ} (W : Matrix (Fin s) (Fin t) ℕ) :
    (∑ φ : Fin s ↪ Fin t, rookWeight W φ) * t =
      Fintype.card (Fin s ↪ Fin t) * ∑ i : Fin s, ∑ j : Fin t, W i j := by
  classical
  by_cases ht : t = 0
  · subst ht
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · simp
    · have : IsEmpty (Fin s ↪ Fin 0) := ⟨fun φ ↦ Fin.elim0 (φ ⟨0, hs⟩)⟩
      simp [Fintype.card_eq_zero]
  simp only [rookWeight_def]
  rw [Finset.sum_comm, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let c : Fin t → ℕ := fun j ↦ (Finset.univ.filter fun φ : Fin s ↪ Fin t ↦ φ i = j).card
  have hc_eq : ∀ j₁ j₂ : Fin t, c j₁ = c j₂ := fun j₁ j₂ ↦
    Finset.card_bij (fun φ _ ↦ φ.trans (Equiv.swap j₁ j₂).toEmbedding)
      (fun φ hφ ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hφ ⊢; simp [hφ])
      (fun φ₁ _ φ₂ _ h ↦ DFunLike.ext φ₁ φ₂ fun x ↦
        (Equiv.swap j₁ j₂).injective (DFunLike.congr_fun h x))
      (fun ψ hψ ↦ ⟨ψ.trans (Equiv.swap j₁ j₂).toEmbedding, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hψ ⊢; simp [hψ],
        DFunLike.ext _ _ fun x ↦ by simp⟩)
  have hc_mul : ∀ j : Fin t, c j * t = Fintype.card (Fin s ↪ Fin t) := fun j ↦ by
    have hsum : ∑ j' : Fin t, c j' = Fintype.card (Fin s ↪ Fin t) := by
      simp only [c]; rw [← Finset.card_biUnion]
      · congr 1; ext φ; simp
      · intro j₁ _ j₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro φ h₁ h₂
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
        exact hne (h₁.symm.trans h₂)
    calc c j * t = ∑ _j' : Fin t, c j := by simp [mul_comm]
      _ = ∑ j' : Fin t, c j' := Finset.sum_congr rfl fun j' _ ↦ hc_eq j j'
      _ = Fintype.card (Fin s ↪ Fin t) := hsum
  have hpart : (∑ φ : Fin s ↪ Fin t, W i (φ i)) = ∑ j : Fin t, c j * W i j := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := fun φ : Fin s ↪ Fin t ↦ φ i) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_congr rfl fun φ hφ ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hφ; rw [hφ]]
    simp [c]
  rw [hpart, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  calc (c j * W i j) * t = (c j * t) * W i j := by ring
    _ = Fintype.card (Fin s ↪ Fin t) * W i j := by rw [hc_mul j]

/-- Average rook weight over all injections `Fin s ↪ Fin t` equals `(∑ i, ∑ j, W i j) / t`. -/
theorem avg_rookWeight_eq {s t : ℕ} (W : Matrix (Fin s) (Fin t) ℕ) (hst : s ≤ t) (ht : 1 ≤ t) :
    (∑ φ : Fin s ↪ Fin t, (rookWeight W φ : ℝ)) / Fintype.card (Fin s ↪ Fin t) =
      (∑ i : Fin s, ∑ j : Fin t, (W i j : ℝ)) / t := by
  have hne : Nonempty (Fin s ↪ Fin t) := ⟨Fin.castLEEmb hst⟩
  have hcard_pos : (0 : ℝ) < Fintype.card (Fin s ↪ Fin t) := Nat.cast_pos.mpr Fintype.card_pos
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
  have hid : (∑ φ : Fin s ↪ Fin t, (rookWeight W φ : ℝ)) * t =
      (∑ i : Fin s, ∑ j : Fin t, (W i j : ℝ)) * Fintype.card (Fin s ↪ Fin t) := by
    rw [mul_comm _ (Fintype.card _ : ℝ)]
    exact_mod_cast sum_rookWeight_mul W
  exact (div_eq_div_iff hcard_pos.ne' ht_pos.ne').mpr hid

/-- Average bound `(∑ i, ∑ j, W i j) / t ≤ α(Γ[W])` when `s ≤ t` and `1 ≤ t`. -/
theorem div_le_indepNum_signedGridGraph {s t : ℕ} (W : Matrix (Fin s) (Fin t) ℕ)
    (hst : s ≤ t) (ht : 1 ≤ t) :
    (∑ i : Fin s, ∑ j : Fin t, (W i j : ℝ)) / t ≤
      ((signedGridGraph W).ground.indepNum : ℝ) := by
  rw [← avg_rookWeight_eq W hst ht]
  have hne : Nonempty (Fin s ↪ Fin t) := ⟨Fin.castLEEmb hst⟩
  have hcard_pos : (0 : ℝ) < Fintype.card (Fin s ↪ Fin t) := Nat.cast_pos.mpr Fintype.card_pos
  rw [div_le_iff₀ hcard_pos]
  calc ∑ φ : Fin s ↪ Fin t, (rookWeight W φ : ℝ)
    _ ≤ ∑ _φ : Fin s ↪ Fin t, ((signedGridGraph W).ground.indepNum : ℝ) :=
        Finset.sum_le_sum fun φ _ ↦ Nat.cast_le.mpr (rookWeight_le_indepNum W φ)
    _ = ((signedGridGraph W).ground.indepNum : ℝ) * Fintype.card (Fin s ↪ Fin t) := by
        simp [mul_comm]

/-- Equality `α(Γ[W]) = (∑ i, ∑ j, W i j) / t` holds iff `rookWeight W` is constant. -/
theorem indepNum_signedGridGraph_eq_div_iff {s t : ℕ} (W : Matrix (Fin s) (Fin t) ℕ)
    (hst : s ≤ t) (ht : 1 ≤ t) :
    ((signedGridGraph W).ground.indepNum : ℝ) =
      (∑ i : Fin s, ∑ j : Fin t, (W i j : ℝ)) / t ↔
      ∀ φ₁ φ₂ : Fin s ↪ Fin t, rookWeight W φ₁ = rookWeight W φ₂ := by
  rw [← avg_rookWeight_eq W hst ht]
  have hne : Nonempty (Fin s ↪ Fin t) := ⟨Fin.castLEEmb hst⟩
  have hcard_pos : (0 : ℝ) < Fintype.card (Fin s ↪ Fin t) := Nat.cast_pos.mpr Fintype.card_pos
  constructor
  · intro heq φ₁ φ₂
    have hsum : ∑ φ : Fin s ↪ Fin t,
        (((signedGridGraph W).ground.indepNum : ℝ) - rookWeight W φ) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, sub_eq_zero]
      linarith [(eq_div_iff hcard_pos.ne').mp heq]
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun φ _ ↦ by
      have := Nat.cast_le (α := ℝ).mpr (rookWeight_le_indepNum W φ); linarith).mp hsum
    have h1 := hall φ₁ (Finset.mem_univ φ₁)
    have h2 := hall φ₂ (Finset.mem_univ φ₂)
    exact Nat.cast_injective (R := ℝ) (by linarith)
  · intro hconst
    obtain ⟨φ₀, hφ₀⟩ := exists_rookWeight_eq_indepNum W hst
    have hsum : ∑ φ : Fin s ↪ Fin t, (rookWeight W φ : ℝ) =
        ((signedGridGraph W).ground.indepNum : ℝ) * Fintype.card (Fin s ↪ Fin t) := by
      trans ∑ _φ : Fin s ↪ Fin t, (rookWeight W φ₀ : ℝ)
      · exact Finset.sum_congr rfl fun φ _ ↦ by rw [hconst φ φ₀]
      · simp [hφ₀, mul_comm]
    rw [hsum, mul_div_cancel_right₀ _ hcard_pos.ne']

/-- When `s < t`, `rookWeight W` is constant iff every row of `W` is constant. -/
theorem forall_rookWeight_eq_iff_row_const {s t : ℕ} (W : Matrix (Fin s) (Fin t) ℕ)
    (hst : s < t) :
    (∀ φ₁ φ₂ : Fin s ↪ Fin t, rookWeight W φ₁ = rookWeight W φ₂) ↔
      ∃ a : Fin s → ℕ, ∀ i j, W i j = a i := by
  classical
  constructor
  · intro hconst
    let j₀ : Fin t := ⟨0, by omega⟩
    refine ⟨fun i ↦ W i j₀, fun i j ↦ ?_⟩
    dsimp only
    by_cases hj : j = j₀
    · rw [hj]
    let u : Fin t := ⟨s, hst⟩
    have hu : u ∉ Set.range (Fin.castLEEmb hst.le) := by
      rintro ⟨k, hk⟩
      have := congrArg Fin.val hk
      simp [u] at this
      omega
    let φa : Fin s ↪ Fin t := (Fin.castLEEmb hst.le).trans (Equiv.swap u j).toEmbedding
    have hj_not_a : j ∉ Set.range φa := by
      rintro ⟨k, hk⟩
      apply hu
      refine ⟨k, (Equiv.swap u j).injective ?_⟩
      simpa [φa] using hk.trans (Equiv.swap_apply_left u j).symm
    let σ := Equiv.swap (φa i) j₀
    let φ₁ : Fin s ↪ Fin t := φa.trans σ.toEmbedding
    have hφ₁_i : φ₁ i = j₀ := by simp [φ₁, σ]
    have hj_not_1 : j ∉ Set.range φ₁ := by
      rintro ⟨k, hk⟩
      have hj_ne_ai : j ≠ φa i := fun h ↦ hj_not_a ⟨i, h.symm⟩
      have hσj : σ j = j := Equiv.swap_apply_of_ne_of_ne hj_ne_ai hj
      apply hj_not_a
      refine ⟨k, σ.injective ?_⟩
      exact hk.trans hσj.symm
    let φ₂ : Fin s ↪ Fin t :=
      { toFun := fun k ↦ if k = i then j else φ₁ k
        inj' := fun k₁ k₂ h ↦ by
          by_cases h1 : k₁ = i <;> by_cases h2 : k₂ = i
          · exact h1.trans h2.symm
          · simp only [ite_eq_left_iff.mpr fun hc ↦ False.elim (hc h1),
              ite_eq_right_iff.mpr fun hc ↦ False.elim (h2 hc)] at h
            exact False.elim (hj_not_1 ⟨k₂, h.symm⟩)
          · simp only [ite_eq_right_iff.mpr fun hc ↦ False.elim (h1 hc),
              ite_eq_left_iff.mpr fun hc ↦ False.elim (hc h2)] at h
            exact False.elim (hj_not_1 ⟨k₁, h⟩)
          · simp only [ite_eq_right_iff.mpr fun hc ↦ False.elim (h1 hc),
              ite_eq_right_iff.mpr fun hc ↦ False.elim (h2 hc)] at h
            exact φ₁.injective h }
    have hwt := hconst φ₁ φ₂
    simp only [rookWeight_def] at hwt
    have hs₁ := Finset.add_sum_erase Finset.univ (fun k ↦ W k (φ₁ k)) (Finset.mem_univ i)
    have hs₂ := Finset.add_sum_erase Finset.univ (fun k ↦ W k (φ₂ k)) (Finset.mem_univ i)
    have hφ₂_apply : ∀ k, φ₂ k = if k = i then j else φ₁ k := fun _ ↦ rfl
    have hrest : ∑ k ∈ Finset.univ.erase i, W k (φ₁ k) =
        ∑ k ∈ Finset.univ.erase i, W k (φ₂ k) :=
      Finset.sum_congr rfl fun k hk ↦ by
        rw [hφ₂_apply k, ite_eq_right_iff.mpr fun h ↦ False.elim ((Finset.mem_erase.mp hk).1 h)]
    have hφ₂_i : φ₂ i = j := by
      rw [hφ₂_apply i, ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl)]
    rw [hφ₁_i] at hs₁; rw [hφ₂_i] at hs₂
    omega
  · rintro ⟨a, ha⟩ φ₁ φ₂; simp [rookWeight_def, ha]

/-- For a square matrix `W`, `rookWeight W` is constant iff `W i j = a i + b j` for integer
vectors `a, b`. -/
theorem forall_rookWeight_eq_iff_add_int {s : ℕ} (W : Matrix (Fin s) (Fin s) ℕ) :
    (∀ φ₁ φ₂ : Fin s ↪ Fin s, rookWeight W φ₁ = rookWeight W φ₂) ↔
      ∃ a b : Fin s → ℤ, ∀ i j, (W i j : ℤ) = a i + b j := by
  classical
  constructor
  · intro hconst
    rcases s.eq_zero_or_pos with rfl | hs_pos
    · exact ⟨Fin.elim0, Fin.elim0, fun i ↦ Fin.elim0 i⟩
    have hrect : ∀ i k j l : Fin s, W i j + W k l = W i l + W k j := by
      intro i k j l
      by_cases hik : i = k
      · subst hik; ring
      by_cases hjl : j = l
      · subst hjl; ring
      let σ₁ := Equiv.swap i j
      let m := σ₁ k
      have hmj : m ≠ j :=
        fun h ↦ (Ne.symm hik) (σ₁.injective (h.trans (Equiv.swap_apply_left i j).symm))
      let π : Equiv.Perm (Fin s) := σ₁.trans (Equiv.swap m l)
      have hπi : π i = j := by
        simp only [π, Equiv.trans_apply, σ₁, Equiv.swap_apply_left]
        exact Equiv.swap_apply_of_ne_of_ne hmj.symm hjl
      have hπk : π k = l := by simp [π, m]
      let π' : Equiv.Perm (Fin s) := π.trans (Equiv.swap j l)
      have hπ'i : π' i = l := by simp [π', hπi]
      have hπ'k : π' k = j := by simp [π', hπk]
      have hwt := hconst π.toEmbedding π'.toEmbedding
      simp only [rookWeight_def, Equiv.coe_toEmbedding] at hwt
      have h1 : (∑ x : Fin s, W x (π x)) =
          W i j + W k l + ∑ x ∈ (Finset.univ.erase i).erase k, W x (π x) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hik, Finset.mem_univ k⟩),
          hπi, hπk, add_assoc]
      have h2 : (∑ x : Fin s, W x (π' x)) =
          W i l + W k j + ∑ x ∈ (Finset.univ.erase i).erase k, W x (π' x) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hik, Finset.mem_univ k⟩),
          hπ'i, hπ'k, add_assoc]
      have hrest : ∑ x ∈ (Finset.univ.erase i).erase k, W x (π x) =
          ∑ x ∈ (Finset.univ.erase i).erase k, W x (π' x) := by
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hxk : x ≠ k := (Finset.mem_erase.mp hx).1
        have hxi : x ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
        have hxj : π x ≠ j := fun h ↦ hxi (π.injective (h.trans hπi.symm))
        have hxl : π x ≠ l := fun h ↦ hxk (π.injective (h.trans hπk.symm))
        simp [π', Equiv.swap_apply_of_ne_of_ne hxj hxl]
      omega
    let z : Fin s := ⟨0, hs_pos⟩
    refine ⟨fun i ↦ (W i z : ℤ), fun j ↦ (W z j : ℤ) - (W z z : ℤ), fun i j ↦ ?_⟩
    have h0 := hrect i z j z
    dsimp only; omega
  · rintro ⟨a, b, hab⟩ φ₁ φ₂
    have hval : ∀ φ : Fin s ↪ Fin s, (rookWeight W φ : ℤ) = ∑ i, a i + ∑ j, b j := fun φ ↦ by
      let e : Fin s ≃ Fin s := Equiv.embeddingEquivOfFinite (Fin s) φ
      have he : (e : Fin s → Fin s) = φ := rfl
      calc (rookWeight W φ : ℤ)
        _ = ∑ i, (W i (φ i) : ℤ) := by simp [rookWeight_def]
        _ = ∑ i, (a i + b (e i)) := Finset.sum_congr rfl fun i _ ↦ by rw [hab, he]
        _ = ∑ i, a i + ∑ i, b (e i) := Finset.sum_add_distrib
        _ = ∑ i, a i + ∑ j, b j := by rw [e.sum_comp b]
    exact Nat.cast_injective (R := ℤ) ((hval φ₁).trans (hval φ₂).symm)

/-- Nonnegative adjustment: if `W i j = a i + b j` for integer vectors `a, b`, then `a, b` may
be chosen nonnegative. -/
theorem exists_nat_add_of_exists_int_add {s : ℕ} (W : Matrix (Fin s) (Fin s) ℕ)
    (h : ∃ a b : Fin s → ℤ, ∀ i j, (W i j : ℤ) = a i + b j) :
    ∃ a b : Fin s → ℕ, ∀ i j, W i j = a i + b j := by
  rcases s.eq_zero_or_pos with rfl | hs_pos
  · exact ⟨Fin.elim0, Fin.elim0, fun i ↦ Fin.elim0 i⟩
  have hne : Nonempty (Fin s) := ⟨⟨0, hs_pos⟩⟩
  obtain ⟨a, b, hab⟩ := h
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_min_image Finset.univ b Finset.univ_nonempty
  refine ⟨fun i ↦ (a i + b j₀).toNat, fun j ↦ (b j - b j₀).toNat, fun i j ↦ ?_⟩
  have ha : 0 ≤ a i + b j₀ := by rw [← hab i j₀]; exact Int.natCast_nonneg _
  have hb : 0 ≤ b j - b j₀ := sub_nonneg.mpr (hj₀ j (Finset.mem_univ j))
  have hcast : ((a i + b j₀).toNat : ℤ) + ((b j - b j₀).toNat : ℤ) = (W i j : ℤ) := by
    rw [Int.toNat_of_nonneg ha, Int.toNat_of_nonneg hb, hab i j]; ring
  exact Nat.cast_injective (by dsimp only; exact_mod_cast hcast.symm)

/-- For a square matrix `W`, `rookWeight W` is constant iff `W = additiveMatrix a b` for
nonnegative integer vectors `a, b`. -/
theorem forall_rookWeight_eq_iff_add_nat {s : ℕ} (W : Matrix (Fin s) (Fin s) ℕ) :
    (∀ φ₁ φ₂ : Fin s ↪ Fin s, rookWeight W φ₁ = rookWeight W φ₂) ↔
      ∃ a b : Fin s → ℕ, ∀ i j, W i j = a i + b j := by
  rw [forall_rookWeight_eq_iff_add_int W]
  exact ⟨exists_nat_add_of_exists_int_add W,
    fun ⟨a, b, hab⟩ ↦ ⟨fun i ↦ a i, fun j ↦ b j, fun i j ↦ by dsimp only; exact_mod_cast hab i j⟩⟩

/-- The independence number of `additiveRookGraph a b` equals `rookOrder a b`. -/
theorem indepNum_additiveRookGraph {N : ℕ} (a b : Fin N → ℕ) :
    (additiveRookGraph a b).ground.indepNum = rookOrder a b := by
  rw [additiveRookGraph_def]
  obtain ⟨φ, hφ⟩ := exists_rookWeight_eq_indepNum (additiveMatrix a b) le_rfl
  rw [← hφ, rookWeight_def, rookOrder_def]
  let e : Fin N ≃ Fin N := Equiv.embeddingEquivOfFinite (Fin N) φ
  have he : (e : Fin N → Fin N) = φ := rfl
  calc ∑ i : Fin N, additiveMatrix a b i (φ i)
    _ = ∑ i : Fin N, (a i + b (e i)) := Finset.sum_congr rfl fun i _ ↦ by rw [← he]; rfl
    _ = ∑ i : Fin N, a i + ∑ i : Fin N, b (e i) := Finset.sum_add_distrib
    _ = ∑ i : Fin N, a i + ∑ j : Fin N, b j := by rw [e.sum_comp b]

/-- The vertex cover number of `additiveRookGraph a b` equals `(N - 1) * rookOrder a b`. -/
theorem vertexCoverNum_toNat_additiveRookGraph {N : ℕ} (a b : Fin N → ℕ) :
    (additiveRookGraph a b).ground.vertexCoverNum.toNat = (N - 1) * rookOrder a b := by
  rw [vertexCoverNum_toNat_eq_card_sub_indepNum, card_gridVertex_additiveMatrix,
    indepNum_additiveRookGraph, ← Nat.sub_one_mul]

/-- Combined parameter summary for `additiveRookGraph a b`: vertex count `N * ℓ`,
independence number `ℓ`, and vertex cover number `(N - 1) * ℓ`. -/
theorem additiveRookGraph_invariants {N : ℕ} (a b : Fin N → ℕ) :
    Fintype.card (GridVertex (additiveMatrix a b)) = N * rookOrder a b ∧
      (additiveRookGraph a b).ground.indepNum = rookOrder a b ∧
      (additiveRookGraph a b).ground.vertexCoverNum.toNat = (N - 1) * rookOrder a b :=
  ⟨card_gridVertex_additiveMatrix a b, indepNum_additiveRookGraph a b,
    vertexCoverNum_toNat_additiveRookGraph a b⟩

end RookPlacementsAndInvariants

end Papers.arxiv_2610_24146
