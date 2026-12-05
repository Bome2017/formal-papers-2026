module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aidan Dunkelberg, "One and Seven-Eighths
   Divisibility Problems of Propp", arXiv:2609.38493, https://arxiv.org/abs/2609.38493. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Graph Families for Propp's Divisibility Problems

This module defines the four graph families studied in Dunkelberg's *One and Seven-Eighths
Divisibility Problems of Propp* (`arXiv:2609.38493`) and establishes their foundational structural,
enumerative, symmetry, and geometric properties:

1. **Isosceles right triangle graph with extra edges $T_n$**:
   - `IsoscelesVertex`, `isoscelesTriangleGraph`, `isoscelesTriangleGraph_adj`,
     `card_isoscelesVertex`: triangular grid vertices `{(x, y) ∈ Fin n × Fin n | x ≤ y}` of
     cardinality `n * (n + 1) / 2` with horizontal, vertical, and even-sum diagonal edges.
   - `isoscelesReflect`, `isoscelesReflect_involutive`, `isoscelesReflect_adj`,
     `isoscelesReflect_eq_self_iff`: anti-diagonal reflection automorphism
     `(x, y) ↦ (n - 1 - y, n - 1 - x)` and its fixed-point characterization `x + y + 1 = n`.
2. **Top-three-rows graphs $V_n$ and $H_n$**:
   - `TopThreeRowsVertex`, `topThreeRowsGraph`, `card_topThreeRowsVertex`, `topThreeBottom`,
     `topThreeBottom_injective`, `TopThreeRowsDeleteVertex`, `topThreeRowsGraphDelete`: the
     `3n + 3`-vertex induced subgraph `V_n` of `T_{n+2}` (`y - x ≤ 2`), its bottom-row vertices
     `x_1, ..., x_n`, and vertex-deleted subgraphs `V_n \ S`.
   - `HVertex`, `hGraph`, `card_hVertex`, `hGraphBottom`, `hGraphBottom_injective`: the
     `3n + 3`-vertex end-modified subgraph `H_n` (`2 ≤ y` in `V_{n+1}`) and its bottom vertices.
3. **Equilateral triangle graph with midpoints $E_n$**:
   - `EquilateralExtVertex`, `EquilateralIntVertex`, `EquilateralVertex`, `triTop`, `triLeft`,
     `triRight`, `triMid`, `triCell`, `card_triCell`, `equilateralTriangleGraph`: the `n^2`-vertex
     tetracellular graph partitioned into `n * (n - 1) / 2` edge-disjoint $K_4$ cells.
   - `card_equilateralVertex`, `card_equilateralIntVertex`,
     `equilateralTriangleGraph_cell_unique`: vertex and cell counts and edge-cell uniqueness.
4. **Three-dimensional regular tetrahedral lattice $L$**:
   - `TetrahedralLatticeVertex`, `tetrahedralLatticeToR3`, `LatticeCellId`, `latticeCellVerts`,
     `latticeCellFinset`, `tetrahedralLatticeGraph`: the 3D regular tetrahedral lattice in `ℤ^3`.
   - `latticeCellFinset_card`, `dist_tetrahedralLatticeToR3_cell`,
     `exists_unique_up_and_down_cell`, `collinear_at_vertex`,
     `tetrahedralLatticeGraph_cell_unique`: 4-vertex cells of Euclidean side length `√2`, unique
     upward and downward cell incidence at every vertex, collinearity of incident edges at every
     vertex, and edge-cell uniqueness.

## Source correspondence

- `arXiv:2609.38493`:
  - Section 1 & Section 2 (Theorem 2.1, Lemma 2.3, Theorem 2.4): `IsoscelesVertex`,
    `isoscelesTriangleGraph`, `card_isoscelesVertex`, `isoscelesReflect`,
    `isoscelesReflect_involutive`, `isoscelesReflect_adj`, `isoscelesReflect_eq_self_iff`,
    `TopThreeRowsVertex`, `topThreeRowsGraph`, `card_topThreeRowsVertex`, `topThreeBottom`,
    `TopThreeRowsDeleteVertex`, `topThreeRowsGraphDelete`, `HVertex`, `hGraph`, `hGraphBottom`.
  - Section 3 (Theorem 3.2): `EquilateralExtVertex`, `EquilateralIntVertex`,
    `EquilateralVertex`, `triTop`, `triLeft`, `triRight`, `triMid`, `triCell`,
    `equilateralTriangleGraph`, `card_equilateralVertex`, `card_equilateralIntVertex`,
    `equilateralTriangleGraph_cell_unique`.
  - Section 4: `TetrahedralLatticeVertex`, `tetrahedralLatticeToR3`, `LatticeCellId`,
    `latticeCellVerts`, `latticeCellFinset`, `tetrahedralLatticeGraph`,
    `latticeCellFinset_card`, `dist_tetrahedralLatticeToR3_cell`,
    `exists_unique_up_and_down_cell`, `collinear_at_vertex`,
    `tetrahedralLatticeGraph_cell_unique`.
-/

public section

open Finset

namespace Papers.arxiv_2609_38493

/-! ### 1. Isosceles right triangle with extra edges $T_n$ -/

/-- Vertex type of the isosceles right triangle graph $T_n$: pairs `(x, y) : Fin n × Fin n` with
`x ≤ y`. -/
abbrev IsoscelesVertex (n : ℕ) : Type := {p : Fin n × Fin n // p.1 ≤ p.2}

private lemma isosceles_adj_symm {n : ℕ} {u v : IsoscelesVertex n}
    (h : u ≠ v ∧ (u.1.1 : ℤ) - v.1.1 ∈ ({-1, 0, 1} : Set ℤ) ∧
      (u.1.2 : ℤ) - v.1.2 ∈ ({-1, 0, 1} : Set ℤ) ∧
      (u.1.1 = v.1.1 ∨ u.1.2 = v.1.2 ∨ Even (u.1.1.1 + u.1.2.1))) :
    v ≠ u ∧ (v.1.1 : ℤ) - u.1.1 ∈ ({-1, 0, 1} : Set ℤ) ∧
      (v.1.2 : ℤ) - u.1.2 ∈ ({-1, 0, 1} : Set ℤ) ∧
      (v.1.1 = u.1.1 ∨ v.1.2 = u.1.2 ∨ Even (v.1.1.1 + v.1.2.1)) := by
  rcases h with ⟨hne, hx, hy, hdiag⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy ⊢
  refine ⟨hne.symm, by omega, by omega, ?_⟩
  by_cases h1 : u.1.1 = v.1.1
  · exact Or.inl h1.symm
  · by_cases h2 : u.1.2 = v.1.2
    · exact Or.inr (Or.inl h2.symm)
    · refine Or.inr (Or.inr ?_)
      rcases hdiag with hx_eq | hy_eq | heven
      · exact absurd hx_eq h1
      · exact absurd hy_eq h2
      · rw [Nat.even_iff] at heven ⊢
        have h1' : (u.1.1 : ℤ) ≠ v.1.1 := fun h ↦ h1 (Fin.ext (Int.ofNat.inj h))
        have h2' : (u.1.2 : ℤ) ≠ v.1.2 := fun h ↦ h2 (Fin.ext (Int.ofNat.inj h))
        have heven' : ((u.1.1 : ℤ) + (u.1.2 : ℤ)) % 2 = 0 := by exact_mod_cast heven
        suffices h : ((v.1.1 : ℤ) + (v.1.2 : ℤ)) % 2 = 0 from by exact_mod_cast h
        omega

/-- The isosceles right triangle graph with extra diagonal edges $T_n$ on `IsoscelesVertex n`.
Two distinct vertices `(x₁, y₁)` and `(x₂, y₂)` are adjacent iff `|x₁ - x₂| ≤ 1`, `|y₁ - y₂| ≤ 1`,
and either `x₁ = x₂`, `y₁ = y₂`, or `x₁ + y₁` is even. -/
@[expose] def isoscelesTriangleGraph (n : ℕ) : SimpleGraph (IsoscelesVertex n) where
  Adj u v := u ≠ v ∧ (u.1.1 : ℤ) - v.1.1 ∈ ({-1, 0, 1} : Set ℤ) ∧
    (u.1.2 : ℤ) - v.1.2 ∈ ({-1, 0, 1} : Set ℤ) ∧
    (u.1.1 = v.1.1 ∨ u.1.2 = v.1.2 ∨ Even (u.1.1.1 + u.1.2.1))
  symm := ⟨fun _ _ h ↦ by exact isosceles_adj_symm h⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization for `isoscelesTriangleGraph`. -/
@[simp, grind =]
theorem isoscelesTriangleGraph_adj (n : ℕ) (u v : IsoscelesVertex n) :
    (isoscelesTriangleGraph n).Adj u v ↔
      u ≠ v ∧ (u.1.1 : ℤ) - v.1.1 ∈ ({-1, 0, 1} : Set ℤ) ∧
      (u.1.2 : ℤ) - v.1.2 ∈ ({-1, 0, 1} : Set ℤ) ∧
      (u.1.1 = v.1.1 ∨ u.1.2 = v.1.2 ∨ Even (u.1.1.1 + u.1.2.1)) :=
  Iff.rfl

/-- Decidable adjacency instance for `isoscelesTriangleGraph`. -/
instance instDecidableRelIsoscelesTriangleGraphAdj (n : ℕ) :
    DecidableRel (isoscelesTriangleGraph n).Adj :=
  fun u v ↦ decidable_of_iff
    (u ≠ v ∧
      ((u.1.1 : ℤ) - v.1.1 = -1 ∨ (u.1.1 : ℤ) - v.1.1 = 0 ∨ (u.1.1 : ℤ) - v.1.1 = 1) ∧
      ((u.1.2 : ℤ) - v.1.2 = -1 ∨ (u.1.2 : ℤ) - v.1.2 = 0 ∨ (u.1.2 : ℤ) - v.1.2 = 1) ∧
      (u.1.1 = v.1.1 ∨ u.1.2 = v.1.2 ∨ (u.1.1.1 + u.1.2.1) % 2 = 0))
    (by
      simp only [isoscelesTriangleGraph_adj, Set.mem_insert_iff, Set.mem_singleton_iff,
        Nat.even_iff])

private def isoscelesSigmaEquiv (n : ℕ) :
    IsoscelesVertex n ≃ Σ y : Fin n, Fin (y.1 + 1) where
  toFun u := ⟨u.1.2, ⟨u.1.1.1, Nat.lt_succ_of_le u.2⟩⟩
  invFun p := ⟨(⟨p.2.1, Nat.lt_of_lt_of_le p.2.2 p.1.isLt⟩, p.1), Nat.le_of_lt_succ p.2.2⟩
  left_inv _ := Subtype.ext (Prod.ext (Fin.ext rfl) (Fin.ext rfl))
  right_inv _ := Sigma.ext rfl (heq_of_eq (Fin.ext rfl))

private lemma sum_range_add_one (n : ℕ) :
    ∑ i ∈ Finset.range n, (i + 1) = n * (n + 1) / 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have h1 : (m + m) * (m + m + 1) = 2 * (m * (2 * m + 1)) := by ring
      have h2 : (m + m + 1) * (m + m + 1 + 1) = 2 * ((2 * m + 1) * (m + 1)) := by ring
      rw [h1, h2, Nat.mul_div_cancel_left _ (by decide), Nat.mul_div_cancel_left _ (by decide)]
      ring
    · have h1 : (2 * m + 1) * (2 * m + 1 + 1) = 2 * ((2 * m + 1) * (m + 1)) := by ring
      have h2 : (2 * m + 1 + 1) * (2 * m + 1 + 2) = 2 * ((m + 1) * (2 * m + 3)) := by ring
      rw [h1, h2, Nat.mul_div_cancel_left _ (by decide), Nat.mul_div_cancel_left _ (by decide)]
      ring

/-- The number of vertices of $T_n$ is `n * (n + 1) / 2`. -/
theorem card_isoscelesVertex (n : ℕ) : Fintype.card (IsoscelesVertex n) = n * (n + 1) / 2 := by
  rw [Fintype.card_congr (isoscelesSigmaEquiv n), Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ i + 1), sum_range_add_one]

/-- Anti-diagonal symmetry reflection `(x, y) ↦ (n - 1 - y, n - 1 - x)` on `IsoscelesVertex n`. -/
@[expose] def isoscelesReflect (n : ℕ) : IsoscelesVertex n ≃ IsoscelesVertex n where
  toFun u :=
    ⟨(⟨n - 1 - u.1.2.1, by have h := u.1.2.isLt; omega⟩,
      ⟨n - 1 - u.1.1.1, by have h := u.1.1.isLt; omega⟩),
      Fin.mk_le_mk.mpr (by
        have h1 : u.1.1.1 ≤ u.1.2.1 := u.2
        have h2 : u.1.2.1 < n := u.1.2.isLt
        omega)⟩
  invFun u :=
    ⟨(⟨n - 1 - u.1.2.1, by have h := u.1.2.isLt; omega⟩,
      ⟨n - 1 - u.1.1.1, by have h := u.1.1.isLt; omega⟩),
      Fin.mk_le_mk.mpr (by
        have h1 : u.1.1.1 ≤ u.1.2.1 := u.2
        have h2 : u.1.2.1 < n := u.1.2.isLt
        omega)⟩
  left_inv u := by
    have h1 : u.1.1.1 < n := u.1.1.isLt
    have h2 : u.1.2.1 < n := u.1.2.isLt
    ext
    · change n - 1 - (n - 1 - u.1.1.1) = u.1.1.1
      omega
    · change n - 1 - (n - 1 - u.1.2.1) = u.1.2.1
      omega
  right_inv u := by
    have h1 : u.1.1.1 < n := u.1.1.isLt
    have h2 : u.1.2.1 < n := u.1.2.isLt
    ext
    · change n - 1 - (n - 1 - u.1.1.1) = u.1.1.1
      omega
    · change n - 1 - (n - 1 - u.1.2.1) = u.1.2.1
      omega

/-- First coordinate of `isoscelesReflect n u`. -/
@[simp, grind =]
theorem isoscelesReflect_apply_fst (n : ℕ) (u : IsoscelesVertex n) :
    (isoscelesReflect n u).1.1.1 = n - 1 - u.1.2.1 :=
  rfl

/-- Second coordinate of `isoscelesReflect n u`. -/
@[simp, grind =]
theorem isoscelesReflect_apply_snd (n : ℕ) (u : IsoscelesVertex n) :
    (isoscelesReflect n u).1.2.1 = n - 1 - u.1.1.1 :=
  rfl

/-- The symmetry reflection `isoscelesReflect n` is an involution. -/
theorem isoscelesReflect_involutive (n : ℕ) : Function.Involutive (isoscelesReflect n) :=
  fun u ↦ (isoscelesReflect n).left_inv u

/-- The inverse of `isoscelesReflect n` is `isoscelesReflect n`. -/
@[simp, grind =]
theorem isoscelesReflect_symm (n : ℕ) : (isoscelesReflect n).symm = isoscelesReflect n :=
  rfl

private lemma isoscelesReflect_adj_mp {n : ℕ} {u v : IsoscelesVertex n}
    (h : (isoscelesTriangleGraph n).Adj u v) :
    (isoscelesTriangleGraph n).Adj (isoscelesReflect n u) (isoscelesReflect n v) := by
  rw [isoscelesTriangleGraph_adj] at h ⊢
  rcases h with ⟨hne, hx, hy, hdiag⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy ⊢
  have hu1 : u.1.1.1 < n := u.1.1.isLt
  have hu2 : u.1.2.1 < n := u.1.2.isLt
  have hv1 : v.1.1.1 < n := v.1.1.isLt
  have hv2 : v.1.2.1 < n := v.1.2.isLt
  refine ⟨fun heq ↦ hne ((isoscelesReflect n).injective heq), ?_, ?_, ?_⟩
  · simp only [isoscelesReflect_apply_fst]
    omega
  · simp only [isoscelesReflect_apply_snd]
    omega
  · rcases hdiag with hx_eq | hy_eq | heven
    · refine Or.inr (Or.inl (Fin.ext ?_))
      have hval : u.1.1.1 = v.1.1.1 := congrArg Fin.val hx_eq
      rw [isoscelesReflect_apply_snd, isoscelesReflect_apply_snd]
      omega
    · refine Or.inl (Fin.ext ?_)
      have hval : u.1.2.1 = v.1.2.1 := congrArg Fin.val hy_eq
      rw [isoscelesReflect_apply_fst, isoscelesReflect_apply_fst]
      omega
    · refine Or.inr (Or.inr ?_)
      rw [Nat.even_iff] at heven ⊢
      rw [isoscelesReflect_apply_fst, isoscelesReflect_apply_snd]
      omega

/-- The symmetry reflection `isoscelesReflect n` preserves adjacency in
`isoscelesTriangleGraph n`. -/
theorem isoscelesReflect_adj (n : ℕ) (u v : IsoscelesVertex n) :
    (isoscelesTriangleGraph n).Adj (isoscelesReflect n u) (isoscelesReflect n v) ↔
      (isoscelesTriangleGraph n).Adj u v := by
  refine ⟨fun h ↦ ?_, isoscelesReflect_adj_mp⟩
  have h' := isoscelesReflect_adj_mp h
  rwa [isoscelesReflect_involutive n u, isoscelesReflect_involutive n v] at h'

/-- Fixed-point characterization of `isoscelesReflect n`: `(x, y)` is fixed iff
`x + y + 1 = n`. -/
theorem isoscelesReflect_eq_self_iff (n : ℕ) (u : IsoscelesVertex n) :
    isoscelesReflect n u = u ↔ u.1.1.1 + u.1.2.1 + 1 = n := by
  have hle : u.1.1.1 ≤ u.1.2.1 := u.2
  have hu1 : u.1.1.1 < n := u.1.1.isLt
  have hu2 : u.1.2.1 < n := u.1.2.isLt
  rw [Subtype.ext_iff, Prod.ext_iff, Fin.ext_iff, Fin.ext_iff,
    isoscelesReflect_apply_fst, isoscelesReflect_apply_snd]
  omega

/-! ### 2. Top-three-rows graphs $V_n$ and $H_n$ -/

/-- Vertex type of the top-three-rows graph $V_n$: vertices `(x, y)` of $T_{n+2}$ satisfying
`y - x ≤ 2`. -/
abbrev TopThreeRowsVertex (n : ℕ) : Type :=
  {p : Fin (n + 2) × Fin (n + 2) // p.1 ≤ p.2 ∧ p.2.1 - p.1.1 ≤ 2}

/-- The top-three-rows graph $V_n$, induced from `isoscelesTriangleGraph (n + 2)` via
`v ↦ ⟨v.1, v.2.1⟩`. -/
@[expose] def topThreeRowsGraph (n : ℕ) : SimpleGraph (TopThreeRowsVertex n) where
  Adj u v := (isoscelesTriangleGraph (n + 2)).Adj ⟨u.1, u.2.1⟩ ⟨v.1, v.2.1⟩
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ (isoscelesTriangleGraph (n + 2)).loopless.irrefl _ h⟩

/-- Adjacency characterization for `topThreeRowsGraph`. -/
@[simp, grind =]
theorem topThreeRowsGraph_adj (n : ℕ) (u v : TopThreeRowsVertex n) :
    (topThreeRowsGraph n).Adj u v ↔
      (isoscelesTriangleGraph (n + 2)).Adj ⟨u.1, u.2.1⟩ ⟨v.1, v.2.1⟩ :=
  Iff.rfl

/-- Decidable adjacency instance for `topThreeRowsGraph`. -/
instance instDecidableRelTopThreeRowsGraphAdj (n : ℕ) :
    DecidableRel (topThreeRowsGraph n).Adj :=
  fun u v ↦ decidable_of_iff
    ((isoscelesTriangleGraph (n + 2)).Adj ⟨u.1, u.2.1⟩ ⟨v.1, v.2.1⟩)
    (topThreeRowsGraph_adj n u v).symm

private def topThreeRowsEquiv (n : ℕ) :
    TopThreeRowsVertex n ≃ Fin (n + 2) ⊕ Fin (n + 1) ⊕ Fin n where
  toFun v :=
    if h0 : v.1.2.1 = v.1.1.1 then Sum.inl v.1.1
    else if h1 : v.1.2.1 = v.1.1.1 + 1 then
      Sum.inr (Sum.inl ⟨v.1.1.1, by have h := v.1.2.isLt; omega⟩)
    else
      Sum.inr (Sum.inr ⟨v.1.1.1, by
        have hle : v.1.1.1 ≤ v.1.2.1 := v.2.1
        have hdiff : v.1.2.1 - v.1.1.1 ≤ 2 := v.2.2
        have hlt : v.1.2.1 < n + 2 := v.1.2.isLt
        omega⟩)
  invFun
    | Sum.inl x => ⟨(x, x), le_rfl, by dsimp; omega⟩
    | Sum.inr (Sum.inl x) =>
      ⟨(⟨x.1, by omega⟩, ⟨x.1 + 1, by omega⟩), Fin.mk_le_mk.mpr (by omega), by dsimp; omega⟩
    | Sum.inr (Sum.inr x) =>
      ⟨(⟨x.1, by omega⟩, ⟨x.1 + 2, by omega⟩), Fin.mk_le_mk.mpr (by omega), by dsimp; omega⟩
  left_inv v := by
    have hle : v.1.1.1 ≤ v.1.2.1 := v.2.1
    have hdiff : v.1.2.1 - v.1.1.1 ≤ 2 := v.2.2
    dsimp only
    split_ifs with h0 h1' <;> ext <;> dsimp only <;> omega
  right_inv z := by
    rcases z with x | x | x <;> dsimp only
    · simp only [↓reduceDIte]
    · have h : x.1 + 1 ≠ x.1 := by omega
      simp only [h, ↓reduceDIte]
    · have h1 : x.1 + 2 ≠ x.1 := by omega
      have h2 : x.1 + 2 ≠ x.1 + 1 := by omega
      simp only [h1, ↓reduceDIte, h2]

/-- The number of vertices of $V_n$ is `3 * n + 3`. -/
theorem card_topThreeRowsVertex (n : ℕ) : Fintype.card (TopThreeRowsVertex n) = 3 * n + 3 := by
  rw [Fintype.card_congr (topThreeRowsEquiv n)]
  simp only [Fintype.card_sum, Fintype.card_fin]
  omega

/-- The `i`-th bottom-row vertex `x_{i+1} = (i, i + 2)` of $V_n$ for `i : Fin n`. -/
@[expose] def topThreeBottom (n : ℕ) (i : Fin n) : TopThreeRowsVertex n :=
  ⟨(⟨i.1, by omega⟩, ⟨i.1 + 2, by omega⟩), Fin.mk_le_mk.mpr (by omega), by dsimp; omega⟩

/-- First coordinate of `topThreeBottom n i`. -/
@[simp, grind =]
theorem topThreeBottom_apply_fst (n : ℕ) (i : Fin n) : (topThreeBottom n i).1.1.1 = i.1 :=
  rfl

/-- Second coordinate of `topThreeBottom n i`. -/
@[simp, grind =]
theorem topThreeBottom_apply_snd (n : ℕ) (i : Fin n) : (topThreeBottom n i).1.2.1 = i.1 + 2 :=
  rfl

/-- The bottom-row indexing map `topThreeBottom n : Fin n → TopThreeRowsVertex n` is injective. -/
theorem topThreeBottom_injective (n : ℕ) : Function.Injective (topThreeBottom n) := by
  intro i j hij
  exact Fin.ext (congrArg (fun v : TopThreeRowsVertex n ↦ v.1.1.1) hij)

/-- Vertex type of $V_n \setminus S$, where `S : Finset (Fin n)` indexes deleted bottom-row
vertices. -/
abbrev TopThreeRowsDeleteVertex (n : ℕ) (S : Finset (Fin n)) : Type :=
  {v : TopThreeRowsVertex n // ∀ i ∈ S, v ≠ topThreeBottom n i}

/-- The vertex-deleted graph $V_n \setminus S$, induced from `topThreeRowsGraph n`. -/
@[expose] def topThreeRowsGraphDelete (n : ℕ) (S : Finset (Fin n)) :
    SimpleGraph (TopThreeRowsDeleteVertex n S) where
  Adj u v := (topThreeRowsGraph n).Adj u.1 v.1
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ (topThreeRowsGraph n).loopless.irrefl _ h⟩

/-- Adjacency characterization for `topThreeRowsGraphDelete`. -/
@[simp, grind =]
theorem topThreeRowsGraphDelete_adj (n : ℕ) (S : Finset (Fin n))
    (u v : TopThreeRowsDeleteVertex n S) :
    (topThreeRowsGraphDelete n S).Adj u v ↔ (topThreeRowsGraph n).Adj u.1 v.1 :=
  Iff.rfl

/-- Decidable adjacency instance for `topThreeRowsGraphDelete`. -/
instance instDecidableRelTopThreeRowsGraphDeleteAdj (n : ℕ) (S : Finset (Fin n)) :
    DecidableRel (topThreeRowsGraphDelete n S).Adj :=
  fun u v ↦ decidable_of_iff
    ((topThreeRowsGraph n).Adj u.1 v.1)
    (topThreeRowsGraphDelete_adj n S u v).symm

/-- Vertex type of the end-modified graph $H_n$: vertices `(x, y)` of $V_{n+1}$ with `2 ≤ y`. -/
abbrev HVertex (n : ℕ) : Type := {v : TopThreeRowsVertex (n + 1) // 2 ≤ v.1.2.1}

/-- The end-modified top-three-rows graph $H_n$, induced from `topThreeRowsGraph (n + 1)`. -/
@[expose] def hGraph (n : ℕ) : SimpleGraph (HVertex n) where
  Adj u v := (topThreeRowsGraph (n + 1)).Adj u.1 v.1
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ (topThreeRowsGraph (n + 1)).loopless.irrefl _ h⟩

/-- Adjacency characterization for `hGraph`. -/
@[simp, grind =]
theorem hGraph_adj (n : ℕ) (u v : HVertex n) :
    (hGraph n).Adj u v ↔ (topThreeRowsGraph (n + 1)).Adj u.1 v.1 :=
  Iff.rfl

/-- Decidable adjacency instance for `hGraph`. -/
instance instDecidableRelHGraphAdj (n : ℕ) : DecidableRel (hGraph n).Adj :=
  fun u v ↦ decidable_of_iff
    ((topThreeRowsGraph (n + 1)).Adj u.1 v.1)
    (hGraph_adj n u v).symm

private def hVertexEquiv (n : ℕ) :
    HVertex n ≃ Fin (n + 1) ⊕ Fin (n + 1) ⊕ Fin (n + 1) where
  toFun v :=
    if h0 : v.1.1.2.1 = v.1.1.1.1 then
      Sum.inl ⟨v.1.1.2.1 - 2, by have h := v.1.1.2.isLt; omega⟩
    else if h1 : v.1.1.2.1 = v.1.1.1.1 + 1 then
      Sum.inr (Sum.inl ⟨v.1.1.2.1 - 2, by have h := v.1.1.2.isLt; omega⟩)
    else
      Sum.inr (Sum.inr ⟨v.1.1.2.1 - 2, by have h := v.1.1.2.isLt; omega⟩)
  invFun
    | Sum.inl k =>
      ⟨⟨(⟨k.1 + 2, by omega⟩, ⟨k.1 + 2, by omega⟩), le_rfl, by dsimp; omega⟩, by dsimp; omega⟩
    | Sum.inr (Sum.inl k) =>
      ⟨⟨(⟨k.1 + 1, by omega⟩, ⟨k.1 + 2, by omega⟩), Fin.mk_le_mk.mpr (by omega),
        by dsimp; omega⟩, by dsimp; omega⟩
    | Sum.inr (Sum.inr k) =>
      ⟨⟨(⟨k.1, by omega⟩, ⟨k.1 + 2, by omega⟩), Fin.mk_le_mk.mpr (by omega),
        by dsimp; omega⟩, by dsimp; omega⟩
  left_inv v := by
    have hle : v.1.1.1.1 ≤ v.1.1.2.1 := v.1.2.1
    have hdiff : v.1.1.2.1 - v.1.1.1.1 ≤ 2 := v.1.2.2
    have hy2 : 2 ≤ v.1.1.2.1 := v.2
    dsimp only
    split_ifs with h0 h1' <;> ext <;> dsimp only <;> omega
  right_inv z := by
    rcases z with k | k | k <;> dsimp only
    · simp only [↓reduceDIte]
      exact congrArg Sum.inl (Fin.ext (by dsimp; omega))
    · have h : k.1 + 2 ≠ k.1 + 1 := by omega
      simp only [h, ↓reduceDIte]
      exact congrArg (fun x ↦ Sum.inr (Sum.inl x)) (Fin.ext (by dsimp; omega))
    · have h1 : k.1 + 2 ≠ k.1 := by omega
      have h2 : k.1 + 2 ≠ k.1 + 1 := by omega
      simp only [h1, ↓reduceDIte, h2]
      exact congrArg (fun x ↦ Sum.inr (Sum.inr x)) (Fin.ext (by dsimp; omega))

/-- The number of vertices of $H_n$ is `3 * n + 3`. -/
theorem card_hVertex (n : ℕ) : Fintype.card (HVertex n) = 3 * n + 3 := by
  rw [Fintype.card_congr (hVertexEquiv n)]
  simp only [Fintype.card_sum, Fintype.card_fin]
  omega

/-- The `i`-th bottom vertex `(i, i + 2)` of $H_n$ corresponding to `x_1, ..., x_n` of $V_n$. -/
@[expose] def hGraphBottom (n : ℕ) (i : Fin n) : HVertex n :=
  ⟨⟨(⟨i.1, by omega⟩, ⟨i.1 + 2, by omega⟩), Fin.mk_le_mk.mpr (by omega), by dsimp; omega⟩,
    by dsimp; omega⟩

/-- First coordinate of `hGraphBottom n i`. -/
@[simp, grind =]
theorem hGraphBottom_apply_fst (n : ℕ) (i : Fin n) : (hGraphBottom n i).1.1.1.1 = i.1 :=
  rfl

/-- Second coordinate of `hGraphBottom n i`. -/
@[simp, grind =]
theorem hGraphBottom_apply_snd (n : ℕ) (i : Fin n) : (hGraphBottom n i).1.1.2.1 = i.1 + 2 :=
  rfl

/-- The bottom-vertex indexing map `hGraphBottom n : Fin n → HVertex n` is injective. -/
theorem hGraphBottom_injective (n : ℕ) : Function.Injective (hGraphBottom n) := by
  intro i j hij
  exact Fin.ext (congrArg (fun v : HVertex n ↦ v.1.1.1.1) hij)

/-! ### 3. Equilateral triangle with midpoints $E_n$ -/

/-- Exterior vertex type of the equilateral triangle graph with midpoints $E_n$. -/
abbrev EquilateralExtVertex (n : ℕ) : Type := {p : Fin n × Fin n // p.1 ≤ p.2}

/-- Interior (midpoint) vertex type of $E_n$, indexing the `n * (n - 1) / 2` upward unit
triangles. -/
abbrev EquilateralIntVertex (n : ℕ) : Type := {p : Fin (n - 1) × Fin (n - 1) // p.1 ≤ p.2}

/-- Vertex type of the equilateral triangle graph with midpoints $E_n$, formed as the disjoint union
of exterior and interior vertices. -/
abbrev EquilateralVertex (n : ℕ) : Type := EquilateralExtVertex n ⊕ EquilateralIntVertex n

/-- Top exterior vertex `(i, j)` of the triangular cell indexed by `c = (i, j)`. -/
@[expose] def triTop (n : ℕ) (c : EquilateralIntVertex n) : EquilateralVertex n :=
  Sum.inl ⟨(⟨c.1.1.1, by have h1 : c.1.1.1 ≤ c.1.2.1 := c.2; have h2 := c.1.2.isLt; omega⟩,
    ⟨c.1.2.1, by have h := c.1.2.isLt; omega⟩),
    Fin.mk_le_mk.mpr (by have h : c.1.1.1 ≤ c.1.2.1 := c.2; omega)⟩

/-- Bottom-left exterior vertex `(i, j + 1)` of the triangular cell indexed by `c = (i, j)`. -/
@[expose] def triLeft (n : ℕ) (c : EquilateralIntVertex n) : EquilateralVertex n :=
  Sum.inl ⟨(⟨c.1.1.1, by have h1 : c.1.1.1 ≤ c.1.2.1 := c.2; have h2 := c.1.2.isLt; omega⟩,
    ⟨c.1.2.1 + 1, by have h := c.1.2.isLt; omega⟩),
    Fin.mk_le_mk.mpr (by have h : c.1.1.1 ≤ c.1.2.1 := c.2; omega)⟩

/-- Bottom-right exterior vertex `(i + 1, j + 1)` of the triangular cell indexed by
`c = (i, j)`. -/
@[expose] def triRight (n : ℕ) (c : EquilateralIntVertex n) : EquilateralVertex n :=
  Sum.inl ⟨(⟨c.1.1.1 + 1, by have h1 : c.1.1.1 ≤ c.1.2.1 := c.2; have h2 := c.1.2.isLt; omega⟩,
    ⟨c.1.2.1 + 1, by have h := c.1.2.isLt; omega⟩),
    Fin.mk_le_mk.mpr (by have h : c.1.1.1 ≤ c.1.2.1 := c.2; omega)⟩

/-- Interior midpoint vertex of the triangular cell indexed by `c`. -/
@[expose] def triMid (n : ℕ) (c : EquilateralIntVertex n) : EquilateralVertex n :=
  Sum.inr c

/-- The 4-vertex `Finset` forming the $K_4$ cell of $E_n$ indexed by `c`. -/
@[expose] def triCell (n : ℕ) (c : EquilateralIntVertex n) : Finset (EquilateralVertex n) :=
  {triTop n c, triLeft n c, triRight n c, triMid n c}

/-- Membership characterization for `triCell`. -/
@[simp, grind =]
theorem mem_triCell (n : ℕ) (c : EquilateralIntVertex n) (v : EquilateralVertex n) :
    v ∈ triCell n c ↔ v = triTop n c ∨ v = triLeft n c ∨ v = triRight n c ∨ v = triMid n c := by
  simp only [triCell, Finset.mem_insert, Finset.mem_singleton]

/-- `triTop n c` is an exterior vertex with coordinates `(c.1.1.1, c.1.2.1)`. -/
theorem triTop_eq_inl (n : ℕ) (c : EquilateralIntVertex n) :
    ∃ p : EquilateralExtVertex n,
      triTop n c = Sum.inl p ∧ p.1.1.1 = c.1.1.1 ∧ p.1.2.1 = c.1.2.1 :=
  ⟨_, rfl, rfl, rfl⟩

/-- `triLeft n c` is an exterior vertex with coordinates `(c.1.1.1, c.1.2.1 + 1)`. -/
theorem triLeft_eq_inl (n : ℕ) (c : EquilateralIntVertex n) :
    ∃ p : EquilateralExtVertex n,
      triLeft n c = Sum.inl p ∧ p.1.1.1 = c.1.1.1 ∧ p.1.2.1 = c.1.2.1 + 1 :=
  ⟨_, rfl, rfl, rfl⟩

/-- `triRight n c` is an exterior vertex with coordinates `(c.1.1.1 + 1, c.1.2.1 + 1)`. -/
theorem triRight_eq_inl (n : ℕ) (c : EquilateralIntVertex n) :
    ∃ p : EquilateralExtVertex n,
      triRight n c = Sum.inl p ∧ p.1.1.1 = c.1.1.1 + 1 ∧ p.1.2.1 = c.1.2.1 + 1 :=
  ⟨_, rfl, rfl, rfl⟩

/-- Unfolding equation for `triMid`. -/
@[simp, grind =]
theorem triMid_def (n : ℕ) (c : EquilateralIntVertex n) : triMid n c = Sum.inr c :=
  rfl

/-- `triTop n c` and `triLeft n c` are distinct vertices. -/
theorem triTop_ne_triLeft (n : ℕ) (c : EquilateralIntVertex n) :
    triTop n c ≠ triLeft n c := by
  intro h
  have h2 := congrArg (fun v : EquilateralVertex n ↦ match v with
    | Sum.inl p => p.1.2.1
    | Sum.inr _ => 0) h
  dsimp [triTop, triLeft] at h2
  omega

/-- `triTop n c` and `triRight n c` are distinct vertices. -/
theorem triTop_ne_triRight (n : ℕ) (c : EquilateralIntVertex n) :
    triTop n c ≠ triRight n c := by
  intro h
  have h1 := congrArg (fun v : EquilateralVertex n ↦ match v with
    | Sum.inl p => p.1.1.1
    | Sum.inr _ => 0) h
  dsimp [triTop, triRight] at h1
  omega

/-- `triTop n c` and `triMid n c` are distinct vertices. -/
theorem triTop_ne_triMid (n : ℕ) (c : EquilateralIntVertex n) :
    triTop n c ≠ triMid n c :=
  Sum.inl_ne_inr

/-- `triLeft n c` and `triRight n c` are distinct vertices. -/
theorem triLeft_ne_triRight (n : ℕ) (c : EquilateralIntVertex n) :
    triLeft n c ≠ triRight n c := by
  intro h
  have h1 := congrArg (fun v : EquilateralVertex n ↦ match v with
    | Sum.inl p => p.1.1.1
    | Sum.inr _ => 0) h
  dsimp [triLeft, triRight] at h1
  omega

/-- `triLeft n c` and `triMid n c` are distinct vertices. -/
theorem triLeft_ne_triMid (n : ℕ) (c : EquilateralIntVertex n) :
    triLeft n c ≠ triMid n c :=
  Sum.inl_ne_inr

/-- `triRight n c` and `triMid n c` are distinct vertices. -/
theorem triRight_ne_triMid (n : ℕ) (c : EquilateralIntVertex n) :
    triRight n c ≠ triMid n c :=
  Sum.inl_ne_inr

/-- Every triangular cell `triCell n c` has cardinality `4`. -/
theorem card_triCell (n : ℕ) (c : EquilateralIntVertex n) : (triCell n c).card = 4 := by
  rw [triCell, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp only [Finset.mem_singleton]
    exact triRight_ne_triMid n c
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨triLeft_ne_triRight n c, triLeft_ne_triMid n c⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨triTop_ne_triLeft n c, triTop_ne_triRight n c, triTop_ne_triMid n c⟩

/-- The equilateral triangle graph with midpoints $E_n$: two distinct vertices are adjacent iff
they lie in a common 4-vertex cell `triCell n c`. -/
@[expose] def equilateralTriangleGraph (n : ℕ) : SimpleGraph (EquilateralVertex n) where
  Adj u v := u ≠ v ∧ ∃ c : EquilateralIntVertex n, u ∈ triCell n c ∧ v ∈ triCell n c
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.imp fun _ hc ↦ ⟨hc.2, hc.1⟩⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization for `equilateralTriangleGraph`. -/
@[simp, grind =]
theorem equilateralTriangleGraph_adj (n : ℕ) (u v : EquilateralVertex n) :
    (equilateralTriangleGraph n).Adj u v ↔
      u ≠ v ∧ ∃ c : EquilateralIntVertex n, u ∈ triCell n c ∧ v ∈ triCell n c :=
  Iff.rfl

/-- Decidable adjacency instance for `equilateralTriangleGraph`. -/
instance instDecidableRelEquilateralTriangleGraphAdj (n : ℕ) :
    DecidableRel (equilateralTriangleGraph n).Adj :=
  fun u v ↦ decidable_of_iff
    (u ≠ v ∧ ∃ c : EquilateralIntVertex n, u ∈ triCell n c ∧ v ∈ triCell n c)
    (equilateralTriangleGraph_adj n u v).symm

/-- The number of interior (midpoint) vertices of $E_n$ is `n * (n - 1) / 2`. -/
theorem card_equilateralIntVertex (n : ℕ) :
    Fintype.card (EquilateralIntVertex n) = n * (n - 1) / 2 := by
  have h := card_isoscelesVertex (n - 1)
  change Fintype.card (EquilateralIntVertex n) = (n - 1) * ((n - 1) + 1) / 2 at h
  rcases n with _ | k
  · simpa using h
  · simpa [Nat.mul_comm] using h

/-- The total number of vertices of $E_n$ is `n * n`. -/
theorem card_equilateralVertex (n : ℕ) : Fintype.card (EquilateralVertex n) = n * n := by
  rw [Fintype.card_sum, card_isoscelesVertex n, card_equilateralIntVertex n]
  rcases n with _ | k
  · simp
  · rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have h1 : (m + m + 1) * (m + m + 1 + 1) = 2 * ((2 * m + 1) * (m + 1)) := by ring
      have h2 : (m + m + 1) * (m + m + 1 - 1) = 2 * ((2 * m + 1) * m) := by
        rw [show m + m + 1 - 1 = 2 * m by omega]
        ring
      rw [h1, h2, Nat.mul_div_cancel_left _ (by decide), Nat.mul_div_cancel_left _ (by decide)]
      ring
    · have h1 : (2 * m + 1 + 1) * (2 * m + 1 + 1 + 1) = 2 * ((m + 1) * (2 * m + 3)) := by ring
      have h2 : (2 * m + 1 + 1) * (2 * m + 1 + 1 - 1) = 2 * ((m + 1) * (2 * m + 1)) := by
        rw [show 2 * m + 1 + 1 - 1 = 2 * m + 1 by omega]
        ring
      rw [h1, h2, Nat.mul_div_cancel_left _ (by decide), Nat.mul_div_cancel_left _ (by decide)]
      ring

private lemma triCell_ext_pair {n : ℕ} (c : EquilateralIntVertex n)
    {p q : EquilateralExtVertex n} (hp : Sum.inl p ∈ triCell n c)
    (hq : Sum.inl q ∈ triCell n c) (hpq : p ≠ q) :
    ((q.1.1.1 : ℤ) - p.1.1.1 = 0 ∧ (q.1.2.1 : ℤ) - p.1.2.1 = 1 ∧
      c.1.1.1 = p.1.1.1 ∧ c.1.2.1 = p.1.2.1) ∨
    ((q.1.1.1 : ℤ) - p.1.1.1 = 1 ∧ (q.1.2.1 : ℤ) - p.1.2.1 = 0 ∧
      c.1.1.1 = p.1.1.1 ∧ c.1.2.1 + 1 = p.1.2.1) ∨
    ((q.1.1.1 : ℤ) - p.1.1.1 = 1 ∧ (q.1.2.1 : ℤ) - p.1.2.1 = 1 ∧
      c.1.1.1 = p.1.1.1 ∧ c.1.2.1 = p.1.2.1) ∨
    ((q.1.1.1 : ℤ) - p.1.1.1 = 0 ∧ (q.1.2.1 : ℤ) - p.1.2.1 = -1 ∧
      c.1.1.1 = q.1.1.1 ∧ c.1.2.1 = q.1.2.1) ∨
    ((q.1.1.1 : ℤ) - p.1.1.1 = -1 ∧ (q.1.2.1 : ℤ) - p.1.2.1 = 0 ∧
      c.1.1.1 = q.1.1.1 ∧ c.1.2.1 + 1 = q.1.2.1) ∨
    ((q.1.1.1 : ℤ) - p.1.1.1 = -1 ∧ (q.1.2.1 : ℤ) - p.1.2.1 = -1 ∧
      c.1.1.1 = q.1.1.1 ∧ c.1.2.1 = q.1.2.1) := by
  have hc : c.1.1.1 ≤ c.1.2.1 := c.2
  have hp_le : p.1.1.1 ≤ p.1.2.1 := p.2
  have hq_le : q.1.1.1 ≤ q.1.2.1 := q.2
  simp only [mem_triCell, triTop, triLeft, triRight, triMid, Sum.inl.injEq,
    reduceCtorEq, or_false] at hp hq
  have hpne : p.1.1.1 ≠ q.1.1.1 ∨ p.1.2.1 ≠ q.1.2.1 := by
    by_contra hcon
    push Not at hcon
    exact hpq (Subtype.ext (Prod.ext (Fin.ext hcon.1) (Fin.ext hcon.2)))
  rcases hp with hp | hp | hp <;> rcases hq with hq | hq | hq <;>
    have hp1 := congrArg (fun v : EquilateralExtVertex n ↦ v.1.1.1) hp <;>
    have hp2 := congrArg (fun v : EquilateralExtVertex n ↦ v.1.2.1) hp <;>
    have hq1 := congrArg (fun v : EquilateralExtVertex n ↦ v.1.1.1) hq <;>
    have hq2 := congrArg (fun v : EquilateralExtVertex n ↦ v.1.2.1) hq <;>
    dsimp at hp1 hp2 hq1 hq2 <;>
    omega

/-- Every edge of `equilateralTriangleGraph n` belongs to a unique 4-vertex cell `triCell n c`. -/
theorem equilateralTriangleGraph_cell_unique {n : ℕ} {u v : EquilateralVertex n}
    (h : (equilateralTriangleGraph n).Adj u v) :
    ∃! c : EquilateralIntVertex n, u ∈ triCell n c ∧ v ∈ triCell n c := by
  rcases h with ⟨hne, c, hu, hv⟩
  refine ⟨c, ⟨hu, hv⟩, fun c' ⟨hu', hv'⟩ ↦ ?_⟩
  rcases u with p | m
  · rcases v with q | m
    · have hpq : p ≠ q := fun h ↦ hne (congrArg Sum.inl h)
      have h1 := triCell_ext_pair c hu hv hpq
      have h2 := triCell_ext_pair c' hu' hv' hpq
      ext <;> omega
    · simp only [mem_triCell, triTop, triLeft, triRight, triMid, reduceCtorEq, Sum.inr.injEq,
        false_or] at hv hv'
      exact hv'.symm.trans hv
  · simp only [mem_triCell, triTop, triLeft, triRight, triMid, reduceCtorEq, Sum.inr.injEq,
      false_or] at hu hu'
    exact hu'.symm.trans hu

/-! ### 4. Three-dimensional regular tetrahedral lattice $L$ -/

/-- Vertex type of the 3D regular tetrahedral lattice $L$: integer triples `x : Fin 3 → ℤ` with
even coordinate sum and `x 0 + x 1 + x 2 - (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2)` divisible by `4`. -/
abbrev TetrahedralLatticeVertex : Type :=
  {x : Fin 3 → ℤ //
    Even (x 0 + x 1 + x 2) ∧ (x 0 + x 1 + x 2 - (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2)) % 4 = 0}

/-- Canonical embedding of `TetrahedralLatticeVertex` into 3-dimensional Euclidean space
`EuclideanSpace ℝ (Fin 3)`. -/
@[expose] noncomputable def tetrahedralLatticeToR3 (v : TetrahedralLatticeVertex) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (fun i : Fin 3 ↦ (v.1 i : ℝ))

/-- Coordinate evaluation of `tetrahedralLatticeToR3`. -/
@[simp, grind =]
theorem tetrahedralLatticeToR3_apply (v : TetrahedralLatticeVertex) (i : Fin 3) :
    tetrahedralLatticeToR3 v i = (v.1 i : ℝ) :=
  rfl

/-- The Euclidean embedding `tetrahedralLatticeToR3` is injective. -/
theorem tetrahedralLatticeToR3_injective : Function.Injective tetrahedralLatticeToR3 := by
  intro u v huv
  ext i
  exact Int.cast_injective (congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x i) huv)

/-- Identifier for regular tetrahedral cells in $L$: `Sum.inl (a, b, c)` indexes upward cells and
`Sum.inr (a, b, c)` indexes downward cells. -/
abbrev LatticeCellId : Type := (ℤ × ℤ × ℤ) ⊕ (ℤ × ℤ × ℤ)

private def latticeBase (a b c : ℤ) : Fin 3 → ℤ
  | 0 => 2 * (a + b)
  | 1 => 2 * (b + c)
  | 2 => 2 * (c + a)

private def tetOffset : Fin 4 → Fin 3 → ℤ
  | 0, _ => 0
  | 1, 0 => 0
  | 1, 1 => 1
  | 1, 2 => 1
  | 2, 0 => 1
  | 2, 1 => 0
  | 2, 2 => 1
  | 3, 0 => 1
  | 3, 1 => 1
  | 3, 2 => 0

private def latticeCellCoord : LatticeCellId → Fin 4 → Fin 3 → ℤ
  | Sum.inl (a, b, c), i, r => latticeBase a b c r + tetOffset i r
  | Sum.inr (a, b, c), i, r => latticeBase a b c r - tetOffset i r

private lemma latticeCellCoord_mem (c : LatticeCellId) (i : Fin 4) :
    Even (latticeCellCoord c i 0 + latticeCellCoord c i 1 + latticeCellCoord c i 2) ∧
      (latticeCellCoord c i 0 + latticeCellCoord c i 1 + latticeCellCoord c i 2 -
        (latticeCellCoord c i 0 ^ 2 + latticeCellCoord c i 1 ^ 2 +
          latticeCellCoord c i 2 ^ 2)) % 4 = 0 := by
  rcases c with ⟨a, b, c⟩ | ⟨a, b, c⟩ <;> fin_cases i <;>
    dsimp [latticeCellCoord, latticeBase, tetOffset]
  · refine ⟨⟨2 * (a + b + c), by ring⟩, Int.emod_eq_zero_of_dvd
      ⟨a + b + c - ((a + b) ^ 2 + (b + c) ^ 2 + (c + a) ^ 2), by ring⟩⟩
  · refine ⟨⟨2 * (a + b + c) + 1, by ring⟩, Int.emod_eq_zero_of_dvd
      ⟨a + b + c - ((a + b) ^ 2 + (b + c) ^ 2 + (c + a) ^ 2 + (b + c) + (c + a)), by ring⟩⟩
  · refine ⟨⟨2 * (a + b + c) + 1, by ring⟩, Int.emod_eq_zero_of_dvd
      ⟨a + b + c - ((a + b) ^ 2 + (b + c) ^ 2 + (c + a) ^ 2 + (a + b) + (c + a)), by ring⟩⟩
  · refine ⟨⟨2 * (a + b + c) + 1, by ring⟩, Int.emod_eq_zero_of_dvd
      ⟨a + b + c - ((a + b) ^ 2 + (b + c) ^ 2 + (c + a) ^ 2 + (a + b) + (b + c)), by ring⟩⟩
  · refine ⟨⟨2 * (a + b + c), by ring⟩, Int.emod_eq_zero_of_dvd
      ⟨a + b + c - ((a + b) ^ 2 + (b + c) ^ 2 + (c + a) ^ 2), by ring⟩⟩
  · refine ⟨⟨2 * (a + b + c) - 1, by ring⟩, Int.emod_eq_zero_of_dvd
      ⟨a + b + c - 1 - ((a + b) ^ 2 + (b + c) ^ 2 + (c + a) ^ 2 - (b + c) - (c + a)), by ring⟩⟩
  · refine ⟨⟨2 * (a + b + c) - 1, by ring⟩, Int.emod_eq_zero_of_dvd
      ⟨a + b + c - 1 - ((a + b) ^ 2 + (b + c) ^ 2 + (c + a) ^ 2 - (a + b) - (c + a)), by ring⟩⟩
  · refine ⟨⟨2 * (a + b + c) - 1, by ring⟩, Int.emod_eq_zero_of_dvd
      ⟨a + b + c - 1 - ((a + b) ^ 2 + (b + c) ^ 2 + (c + a) ^ 2 - (a + b) - (b + c)), by ring⟩⟩

/-- The four vertices of a regular tetrahedral cell `c : LatticeCellId` indexed by `Fin 4`. -/
def latticeCellVerts (c : LatticeCellId) (i : Fin 4) : TetrahedralLatticeVertex :=
  ⟨latticeCellCoord c i, latticeCellCoord_mem c i⟩

/-- Explicit coordinate evaluation of `latticeCellVerts` on upward cells `Sum.inl (a, b, c)`. -/
theorem latticeCellVerts_inl_coord (a b c : ℤ) (i : Fin 4) (r : Fin 3) :
    (latticeCellVerts (Sum.inl (a, b, c)) i).1 r =
      (match r with
        | 0 => 2 * (a + b)
        | 1 => 2 * (b + c)
        | 2 => 2 * (c + a)) +
      (match i, r with
        | 0, _ => 0
        | 1, 0 => 0
        | 1, 1 => 1
        | 1, 2 => 1
        | 2, 0 => 1
        | 2, 1 => 0
        | 2, 2 => 1
        | 3, 0 => 1
        | 3, 1 => 1
        | 3, 2 => 0) := by
  fin_cases i <;> fin_cases r <;> rfl

/-- Explicit coordinate evaluation of `latticeCellVerts` on downward cells `Sum.inr (a, b, c)`. -/
theorem latticeCellVerts_inr_coord (a b c : ℤ) (i : Fin 4) (r : Fin 3) :
    (latticeCellVerts (Sum.inr (a, b, c)) i).1 r =
      (match r with
        | 0 => 2 * (a + b)
        | 1 => 2 * (b + c)
        | 2 => 2 * (c + a)) -
      (match i, r with
        | 0, _ => 0
        | 1, 0 => 0
        | 1, 1 => 1
        | 1, 2 => 1
        | 2, 0 => 1
        | 2, 1 => 0
        | 2, 2 => 1
        | 3, 0 => 1
        | 3, 1 => 1
        | 3, 2 => 0) := by
  fin_cases i <;> fin_cases r <;> rfl

private lemma latticeCellVerts_inl_apply (a b c : ℤ) (i : Fin 4) (r : Fin 3) :
    (latticeCellVerts (Sum.inl (a, b, c)) i).1 r = latticeBase a b c r + tetOffset i r :=
  rfl

private lemma latticeCellVerts_inr_apply (a b c : ℤ) (i : Fin 4) (r : Fin 3) :
    (latticeCellVerts (Sum.inr (a, b, c)) i).1 r = latticeBase a b c r - tetOffset i r :=
  rfl

private lemma tetOffset_injective : Function.Injective tetOffset := by
  intro i j hij
  have h0 := congrArg (fun f : Fin 3 → ℤ ↦ f 0) hij
  have h1 := congrArg (fun f : Fin 3 → ℤ ↦ f 1) hij
  have h2 := congrArg (fun f : Fin 3 → ℤ ↦ f 2) hij
  fin_cases i <;> fin_cases j <;> simp_all [tetOffset]

/-- For each cell `c : LatticeCellId`, the four vertex map `latticeCellVerts c` is injective. -/
theorem latticeCellVerts_injective (c : LatticeCellId) :
    Function.Injective (latticeCellVerts c) := by
  intro i j hij
  refine tetOffset_injective (funext fun r ↦ ?_)
  have hr := congrArg (fun v : TetrahedralLatticeVertex ↦ v.1 r) hij
  rcases c with ⟨a, b, c⟩ | ⟨a, b, c⟩
  · rw [latticeCellVerts_inl_apply, latticeCellVerts_inl_apply] at hr
    omega
  · rw [latticeCellVerts_inr_apply, latticeCellVerts_inr_apply] at hr
    omega

/-- The 4-element `Finset` of vertices of the tetrahedral cell `c : LatticeCellId`. -/
def latticeCellFinset (c : LatticeCellId) : Finset TetrahedralLatticeVertex :=
  Finset.univ.image (latticeCellVerts c)

/-- Membership characterization for `latticeCellFinset`. -/
@[simp, grind =]
theorem mem_latticeCellFinset (c : LatticeCellId) (v : TetrahedralLatticeVertex) :
    v ∈ latticeCellFinset c ↔ ∃ i : Fin 4, latticeCellVerts c i = v := by
  simp only [latticeCellFinset, Finset.mem_image, Finset.mem_univ, true_and]

/-- Every cell `latticeCellFinset c` has cardinality `4`. -/
theorem latticeCellFinset_card (c : LatticeCellId) : #(latticeCellFinset c) = 4 := by
  rw [latticeCellFinset, Finset.card_image_of_injective Finset.univ (latticeCellVerts_injective c),
    Finset.card_univ, Fintype.card_fin]

/-- Every pair of distinct vertices in a cell `c : LatticeCellId` has Euclidean distance `√2` in
`ℝ^3`. -/
theorem dist_tetrahedralLatticeToR3_cell (c : LatticeCellId) {i j : Fin 4} (hij : i ≠ j) :
    dist (tetrahedralLatticeToR3 (latticeCellVerts c i))
      (tetrahedralLatticeToR3 (latticeCellVerts c j)) = Real.sqrt 2 := by
  rw [EuclideanSpace.dist_eq]
  congr 1
  rw [Fin.sum_univ_three]
  rcases c with ⟨a, b, c⟩ | ⟨a, b, c⟩ <;> fin_cases i <;> fin_cases j <;>
    first
    | exact absurd rfl hij
    | (simp only [tetrahedralLatticeToR3_apply, latticeCellVerts_inl_apply,
        latticeCellVerts_inr_apply, latticeBase, tetOffset, Real.dist_eq, sq_abs]
       push_cast
       ring)

private lemma int_sub_sq_emod_four (z : ℤ) : (z - z ^ 2) % 4 = (2 * (z / 2)) % 4 := by
  have hdiv : z = 2 * (z / 2) + z % 2 := (Int.mul_ediv_add_emod z 2).symm
  have hmod : z % 2 = 0 ∨ z % 2 = 1 := by omega
  generalize z / 2 = q at hdiv ⊢
  rcases hmod with h0 | h1
  · rw [h0, add_zero] at hdiv
    subst hdiv
    have hid : 2 * q - (2 * q) ^ 2 = 2 * q + 4 * (-q ^ 2) := by ring
    rw [hid, Int.add_mul_emod_self_left]
  · rw [h1] at hdiv
    subst hdiv
    have hid : 2 * q + 1 - (2 * q + 1) ^ 2 = 2 * q + 4 * (-q ^ 2 - q) := by ring
    rw [hid, Int.add_mul_emod_self_left]

private lemma vertex_half_sum_even (v : TetrahedralLatticeVertex) :
    (v.1 0 / 2 + v.1 1 / 2 + v.1 2 / 2) % 2 = 0 := by
  have h4 := v.2.2
  have hid : v.1 0 + v.1 1 + v.1 2 - (v.1 0 ^ 2 + v.1 1 ^ 2 + v.1 2 ^ 2) =
      (v.1 0 - v.1 0 ^ 2) + ((v.1 1 - v.1 1 ^ 2) + (v.1 2 - v.1 2 ^ 2)) := by ring
  rw [hid, Int.add_emod, Int.add_emod (v.1 1 - v.1 1 ^ 2),
    int_sub_sq_emod_four (v.1 0), int_sub_sq_emod_four (v.1 1), int_sub_sq_emod_four (v.1 2)] at h4
  omega

private lemma latticeCellVerts_emod_two (c : LatticeCellId) (i : Fin 4) (r : Fin 3) :
    (latticeCellVerts c i).1 r % 2 = tetOffset i r := by
  rcases c with ⟨a, b, c⟩ | ⟨a, b, c⟩ <;> fin_cases i <;> fin_cases r <;>
    dsimp [latticeCellVerts, latticeCellCoord, latticeBase, tetOffset] <;> omega

private lemma vertex_index_unique_of_eq {c₁ c₂ : LatticeCellId} {i j : Fin 4}
    (h : latticeCellVerts c₁ i = latticeCellVerts c₂ j) : i = j := by
  refine tetOffset_injective (funext fun r ↦ ?_)
  rw [← latticeCellVerts_emod_two c₁ i r, ← latticeCellVerts_emod_two c₂ j r, h]

/-- Unique upward tetrahedral cell index `(a, b, c) : ℤ × ℤ × ℤ` containing `v`. -/
def upCellOfVertex (v : TetrahedralLatticeVertex) : ℤ × ℤ × ℤ :=
  let q0 := v.1 0 / 2
  let q1 := v.1 1 / 2
  let q2 := v.1 2 / 2
  ((q0 + q2 - q1) / 2, (q0 + q1 - q2) / 2, (q1 + q2 - q0) / 2)

/-- Unique downward tetrahedral cell index `(a, b, c) : ℤ × ℤ × ℤ` containing `v`. -/
def downCellOfVertex (v : TetrahedralLatticeVertex) : ℤ × ℤ × ℤ :=
  let k0 := v.1 0 / 2 + v.1 0 % 2
  let k1 := v.1 1 / 2 + v.1 1 % 2
  let k2 := v.1 2 / 2 + v.1 2 % 2
  ((k0 + k2 - k1) / 2, (k0 + k1 - k2) / 2, (k1 + k2 - k0) / 2)

private lemma mem_upCellOfVertex (v : TetrahedralLatticeVertex) :
    v ∈ latticeCellFinset (Sum.inl (upCellOfVertex v)) := by
  rw [mem_latticeCellFinset]
  have hev : (v.1 0 + v.1 1 + v.1 2) % 2 = 0 := Int.even_iff.mp v.2.1
  have hq : (v.1 0 / 2 + v.1 1 / 2 + v.1 2 / 2) % 2 = 0 := vertex_half_sum_even v
  by_cases r0 : v.1 0 % 2 = 0 <;> by_cases r1 : v.1 1 % 2 = 0
  · refine ⟨0, Subtype.ext (funext fun r ↦ ?_)⟩
    fin_cases r <;> dsimp [latticeCellVerts, latticeCellCoord, latticeBase, tetOffset,
      upCellOfVertex] <;> omega
  · refine ⟨1, Subtype.ext (funext fun r ↦ ?_)⟩
    fin_cases r <;> dsimp [latticeCellVerts, latticeCellCoord, latticeBase, tetOffset,
      upCellOfVertex] <;> omega
  · refine ⟨2, Subtype.ext (funext fun r ↦ ?_)⟩
    fin_cases r <;> dsimp [latticeCellVerts, latticeCellCoord, latticeBase, tetOffset,
      upCellOfVertex] <;> omega
  · refine ⟨3, Subtype.ext (funext fun r ↦ ?_)⟩
    fin_cases r <;> dsimp [latticeCellVerts, latticeCellCoord, latticeBase, tetOffset,
      upCellOfVertex] <;> omega

private lemma mem_downCellOfVertex (v : TetrahedralLatticeVertex) :
    v ∈ latticeCellFinset (Sum.inr (downCellOfVertex v)) := by
  rw [mem_latticeCellFinset]
  have hev : (v.1 0 + v.1 1 + v.1 2) % 2 = 0 := Int.even_iff.mp v.2.1
  have hq : (v.1 0 / 2 + v.1 1 / 2 + v.1 2 / 2) % 2 = 0 := vertex_half_sum_even v
  by_cases r0 : v.1 0 % 2 = 0 <;> by_cases r1 : v.1 1 % 2 = 0
  · refine ⟨0, Subtype.ext (funext fun r ↦ ?_)⟩
    fin_cases r <;> dsimp [latticeCellVerts, latticeCellCoord, latticeBase, tetOffset,
      downCellOfVertex] <;> omega
  · refine ⟨1, Subtype.ext (funext fun r ↦ ?_)⟩
    fin_cases r <;> dsimp [latticeCellVerts, latticeCellCoord, latticeBase, tetOffset,
      downCellOfVertex] <;> omega
  · refine ⟨2, Subtype.ext (funext fun r ↦ ?_)⟩
    fin_cases r <;> dsimp [latticeCellVerts, latticeCellCoord, latticeBase, tetOffset,
      downCellOfVertex] <;> omega
  · refine ⟨3, Subtype.ext (funext fun r ↦ ?_)⟩
    fin_cases r <;> dsimp [latticeCellVerts, latticeCellCoord, latticeBase, tetOffset,
      downCellOfVertex] <;> omega

private lemma inl_cell_eq_of_vert_eq {a₁ a₂ : ℤ × ℤ × ℤ} {i j : Fin 4}
    (h : latticeCellVerts (Sum.inl a₁) i = latticeCellVerts (Sum.inl a₂) j) : a₁ = a₂ := by
  obtain rfl : i = j := vertex_index_unique_of_eq h
  have h0 := congrArg (fun v : TetrahedralLatticeVertex ↦ v.1 0) h
  have h1 := congrArg (fun v : TetrahedralLatticeVertex ↦ v.1 1) h
  have h2 := congrArg (fun v : TetrahedralLatticeVertex ↦ v.1 2) h
  change latticeBase a₁.1 a₁.2.1 a₁.2.2 0 + tetOffset i 0 =
    latticeBase a₂.1 a₂.2.1 a₂.2.2 0 + tetOffset i 0 at h0
  change latticeBase a₁.1 a₁.2.1 a₁.2.2 1 + tetOffset i 1 =
    latticeBase a₂.1 a₂.2.1 a₂.2.2 1 + tetOffset i 1 at h1
  change latticeBase a₁.1 a₁.2.1 a₁.2.2 2 + tetOffset i 2 =
    latticeBase a₂.1 a₂.2.1 a₂.2.2 2 + tetOffset i 2 at h2
  dsimp [latticeBase] at h0 h1 h2
  exact Prod.ext (by omega) (Prod.ext (by omega) (by omega))

private lemma inr_cell_eq_of_vert_eq {a₁ a₂ : ℤ × ℤ × ℤ} {i j : Fin 4}
    (h : latticeCellVerts (Sum.inr a₁) i = latticeCellVerts (Sum.inr a₂) j) : a₁ = a₂ := by
  obtain rfl : i = j := vertex_index_unique_of_eq h
  have h0 := congrArg (fun v : TetrahedralLatticeVertex ↦ v.1 0) h
  have h1 := congrArg (fun v : TetrahedralLatticeVertex ↦ v.1 1) h
  have h2 := congrArg (fun v : TetrahedralLatticeVertex ↦ v.1 2) h
  change latticeBase a₁.1 a₁.2.1 a₁.2.2 0 - tetOffset i 0 =
    latticeBase a₂.1 a₂.2.1 a₂.2.2 0 - tetOffset i 0 at h0
  change latticeBase a₁.1 a₁.2.1 a₁.2.2 1 - tetOffset i 1 =
    latticeBase a₂.1 a₂.2.1 a₂.2.2 1 - tetOffset i 1 at h1
  change latticeBase a₁.1 a₁.2.1 a₁.2.2 2 - tetOffset i 2 =
    latticeBase a₂.1 a₂.2.1 a₂.2.2 2 - tetOffset i 2 at h2
  dsimp [latticeBase] at h0 h1 h2
  exact Prod.ext (by omega) (Prod.ext (by omega) (by omega))

/-- Every vertex `v : TetrahedralLatticeVertex` lies in a unique upward cell `Sum.inl c₁` and a
unique downward cell `Sum.inr c₂`. -/
theorem exists_unique_up_and_down_cell (v : TetrahedralLatticeVertex) :
    (∃! c₁ : ℤ × ℤ × ℤ, v ∈ latticeCellFinset (Sum.inl c₁)) ∧
      (∃! c₂ : ℤ × ℤ × ℤ, v ∈ latticeCellFinset (Sum.inr c₂)) := by
  refine ⟨⟨upCellOfVertex v, mem_upCellOfVertex v, fun c₁ hc₁ ↦ ?_⟩,
    ⟨downCellOfVertex v, mem_downCellOfVertex v, fun c₂ hc₂ ↦ ?_⟩⟩
  · obtain ⟨i, hi⟩ := (mem_latticeCellFinset (Sum.inl c₁) v).mp hc₁
    obtain ⟨j, hj⟩ := (mem_latticeCellFinset (Sum.inl (upCellOfVertex v)) v).mp
      (mem_upCellOfVertex v)
    exact inl_cell_eq_of_vert_eq (hi.trans hj.symm)
  · obtain ⟨i, hi⟩ := (mem_latticeCellFinset (Sum.inr c₂) v).mp hc₂
    obtain ⟨j, hj⟩ := (mem_latticeCellFinset (Sum.inr (downCellOfVertex v)) v).mp
      (mem_downCellOfVertex v)
    exact inr_cell_eq_of_vert_eq (hi.trans hj.symm)

/-- At every vertex `v` where upward cell `Sum.inl c₁` and downward cell `Sum.inr c₂` meet,
corresponding vertices satisfy `v_down + v_up = 2 • v`. -/
theorem collinear_at_vertex (v : TetrahedralLatticeVertex) (c₁ c₂ : ℤ × ℤ × ℤ)
    (h₁ : v ∈ latticeCellFinset (Sum.inl c₁)) (h₂ : v ∈ latticeCellFinset (Sum.inr c₂))
    (i : Fin 4) :
    (latticeCellVerts (Sum.inr c₂) i).1 + (latticeCellVerts (Sum.inl c₁) i).1 = 2 • v.1 := by
  obtain ⟨j₁, hj₁⟩ := (mem_latticeCellFinset (Sum.inl c₁) v).mp h₁
  obtain ⟨j₂, hj₂⟩ := (mem_latticeCellFinset (Sum.inr c₂) v).mp h₂
  obtain rfl : j₁ = j₂ := vertex_index_unique_of_eq (hj₁.trans hj₂.symm)
  rcases c₁ with ⟨a1, b1, d1⟩
  rcases c₂ with ⟨a2, b2, d2⟩
  funext r
  have h1r := congrArg (fun w : TetrahedralLatticeVertex ↦ w.1 r) hj₁
  have h2r := congrArg (fun w : TetrahedralLatticeVertex ↦ w.1 r) hj₂
  rw [latticeCellVerts_inl_apply] at h1r
  rw [latticeCellVerts_inr_apply] at h2r
  change (latticeCellVerts (Sum.inr (a2, b2, d2)) i).1 r +
    (latticeCellVerts (Sum.inl (a1, b1, d1)) i).1 r = 2 * v.1 r
  rw [latticeCellVerts_inr_apply, latticeCellVerts_inl_apply]
  omega

/-- The 3D regular tetrahedral lattice graph $L$: two distinct vertices are adjacent iff they
belong to a common tetrahedral cell `c : LatticeCellId`. -/
def tetrahedralLatticeGraph : SimpleGraph TetrahedralLatticeVertex where
  Adj u v := u ≠ v ∧ ∃ c : LatticeCellId, u ∈ latticeCellFinset c ∧ v ∈ latticeCellFinset c
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.imp fun _ hc ↦ ⟨hc.2, hc.1⟩⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization for `tetrahedralLatticeGraph`. -/
@[simp, grind =]
theorem tetrahedralLatticeGraph_adj (u v : TetrahedralLatticeVertex) :
    tetrahedralLatticeGraph.Adj u v ↔
      u ≠ v ∧ ∃ c : LatticeCellId, u ∈ latticeCellFinset c ∧ v ∈ latticeCellFinset c :=
  Iff.rfl

private lemma vertex_eq_iff_coords (u v : TetrahedralLatticeVertex) :
    u = v ↔ u.1 0 = v.1 0 ∧ u.1 1 = v.1 1 ∧ u.1 2 = v.1 2 := by
  refine ⟨fun h ↦ by subst h; exact ⟨rfl, rfl, rfl⟩, fun ⟨h0, h1, h2⟩ ↦ ?_⟩
  ext r
  fin_cases r <;> assumption

/-- Decidable adjacency instance for `tetrahedralLatticeGraph`. -/
instance instDecidableRelTetrahedralLatticeGraphAdj :
    DecidableRel tetrahedralLatticeGraph.Adj :=
  fun u v ↦ decidable_of_iff
    (¬ (u.1 0 = v.1 0 ∧ u.1 1 = v.1 1 ∧ u.1 2 = v.1 2) ∧
      ∃ i : Fin 4,
        ((latticeCellVerts (Sum.inl (upCellOfVertex u)) i).1 0 = v.1 0 ∧
          (latticeCellVerts (Sum.inl (upCellOfVertex u)) i).1 1 = v.1 1 ∧
          (latticeCellVerts (Sum.inl (upCellOfVertex u)) i).1 2 = v.1 2) ∨
        ((latticeCellVerts (Sum.inr (downCellOfVertex u)) i).1 0 = v.1 0 ∧
          (latticeCellVerts (Sum.inr (downCellOfVertex u)) i).1 1 = v.1 1 ∧
          (latticeCellVerts (Sum.inr (downCellOfVertex u)) i).1 2 = v.1 2))
    (by
      rw [tetrahedralLatticeGraph_adj, ← vertex_eq_iff_coords]
      simp only [← vertex_eq_iff_coords, exists_or, ← mem_latticeCellFinset]
      refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
      · rintro (hv | hv)
        · exact ⟨Sum.inl (upCellOfVertex u), mem_upCellOfVertex u, hv⟩
        · exact ⟨Sum.inr (downCellOfVertex u), mem_downCellOfVertex u, hv⟩
      · rintro ⟨c, hu, hv⟩
        rcases c with c₁ | c₂
        · obtain rfl := (exists_unique_up_and_down_cell u).1.unique hu (mem_upCellOfVertex u)
          exact Or.inl hv
        · obtain rfl := (exists_unique_up_and_down_cell u).2.unique hu (mem_downCellOfVertex u)
          exact Or.inr hv)

private lemma inl_inr_two_verts_absurd {a₁ a₂ : ℤ × ℤ × ℤ} {u v : TetrahedralLatticeVertex}
    (hne : u ≠ v) (hu1 : u ∈ latticeCellFinset (Sum.inl a₁))
    (hv1 : v ∈ latticeCellFinset (Sum.inl a₁)) (hu2 : u ∈ latticeCellFinset (Sum.inr a₂))
    (hv2 : v ∈ latticeCellFinset (Sum.inr a₂)) : False := by
  obtain ⟨i₁, hi₁⟩ := (mem_latticeCellFinset (Sum.inl a₁) u).mp hu1
  obtain ⟨i₂, hi₂⟩ := (mem_latticeCellFinset (Sum.inl a₁) v).mp hv1
  obtain ⟨j₁, hj₁⟩ := (mem_latticeCellFinset (Sum.inr a₂) u).mp hu2
  obtain ⟨j₂, hj₂⟩ := (mem_latticeCellFinset (Sum.inr a₂) v).mp hv2
  obtain rfl : i₁ = j₁ := vertex_index_unique_of_eq (hi₁.trans hj₁.symm)
  obtain rfl : i₂ = j₂ := vertex_index_unique_of_eq (hi₂.trans hj₂.symm)
  rcases a₁ with ⟨a1, b1, c1⟩
  rcases a₂ with ⟨a2, b2, c2⟩
  have hij : i₁ = i₂ := by
    refine tetOffset_injective (funext fun r ↦ ?_)
    have hur := congrArg (fun w : TetrahedralLatticeVertex ↦ w.1 r) (hi₁.trans hj₁.symm)
    have hvr := congrArg (fun w : TetrahedralLatticeVertex ↦ w.1 r) (hi₂.trans hj₂.symm)
    rw [latticeCellVerts_inl_apply, latticeCellVerts_inr_apply] at hur hvr
    omega
  subst hij
  exact hne (hi₁.symm.trans hi₂)

/-- Every edge of `tetrahedralLatticeGraph` lies in a unique tetrahedral cell `c : LatticeCellId`.
-/
theorem tetrahedralLatticeGraph_cell_unique {u v : TetrahedralLatticeVertex}
    (h : tetrahedralLatticeGraph.Adj u v) :
    ∃! c : LatticeCellId, u ∈ latticeCellFinset c ∧ v ∈ latticeCellFinset c := by
  rcases h with ⟨hne, c, hu, hv⟩
  refine ⟨c, ⟨hu, hv⟩, fun c' ⟨hu', hv'⟩ ↦ ?_⟩
  rcases c with a₁ | a₁ <;> rcases c' with a₂ | a₂
  · obtain ⟨i, hi⟩ := (mem_latticeCellFinset (Sum.inl a₁) u).mp hu
    obtain ⟨j, hj⟩ := (mem_latticeCellFinset (Sum.inl a₂) u).mp hu'
    exact congrArg Sum.inl (inl_cell_eq_of_vert_eq (hi.trans hj.symm)).symm
  · exact absurd (inl_inr_two_verts_absurd hne hu hv hu' hv') False.elim
  · exact absurd (inl_inr_two_verts_absurd hne hu' hv' hu hv) False.elim
  · obtain ⟨i, hi⟩ := (mem_latticeCellFinset (Sum.inr a₁) u).mp hu
    obtain ⟨j, hj⟩ := (mem_latticeCellFinset (Sum.inr a₂) u).mp hu'
    exact congrArg Sum.inr (inr_cell_eq_of_vert_eq (hi.trans hj.symm)).symm

end Papers.arxiv_2609_38493
