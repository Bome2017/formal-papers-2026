module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiamiao Zhao, Yichen Wang, Mei Lu, "A
   generalization of Erdős-Hajnal problem on paths with equal-degree endpoints",
   arXiv:2605.03825, https://arxiv.org/abs/2605.03825. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_03825.Defs

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3 (`β > n`): Partition API and Missing-Edge Helpers

This module defines the vertex partitions around two equal-degree vertices `u₁, u₂` of degree
`β > n` (`B12`, `B1`, `B2`, `B`, `D`, `Y12`, `Y1`, `Y2`, `Y`, `B'`, `D'`, `D1`, `D2`), proves
the cardinality identities (`eq: using c`), Erdős–Gallai cross-edge bounds on `B`, the
missing-edge estimates (`eq: M[B]`, `eq: M[Y]`), and the algebraic helper `eq_missing_B12_D_alg`
used by `BetaGtNDegreeD.lean` for `eq: M[B12,D]` and `eq: original extra linear term`.

## Main declarations

* `Papers.arxiv_2605_03825.adjInd`, `Papers.arxiv_2605_03825.degOn`,
  `Papers.arxiv_2605_03825.betaGtNConst`: adjacency indicator, neighborhood degree in a set,
  and explicit constant `C(ℓ) = 300 * ℓ`.
* `Papers.arxiv_2605_03825.B12`, `Papers.arxiv_2605_03825.B1`,
  `Papers.arxiv_2605_03825.B2`, `Papers.arxiv_2605_03825.B`,
  `Papers.arxiv_2605_03825.D`, `Papers.arxiv_2605_03825.Y12`,
  `Papers.arxiv_2605_03825.Y1`, `Papers.arxiv_2605_03825.Y2`,
  `Papers.arxiv_2605_03825.Y`, `Papers.arxiv_2605_03825.B'`,
  `Papers.arxiv_2605_03825.D'`, `Papers.arxiv_2605_03825.D1`,
  `Papers.arxiv_2605_03825.D2`: Section 3 vertex partition sets.
* `Papers.arxiv_2605_03825.maxDupDegD`: maximum repeated `D`-degree `γ` in `B12`.
* `Papers.arxiv_2605_03825.eq_using_c`: cardinality identities relating `b₁, b₂, b₁₂, b, d, c`.
* `Papers.arxiv_2605_03825.card_B_cross_edges_le`,
  `Papers.arxiv_2605_03825.card_edgeFinset_le_partition`: Erdős–Gallai cross-edge bound and
  partition edge upper bound.
* `Papers.arxiv_2605_03825.eq_missing_B`, `Papers.arxiv_2605_03825.eq_missing_B12_D_alg`,
  `Papers.arxiv_2605_03825.eq_missing_Y`: missing-edge lower bounds and algebraic helper.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2605.03825`), Section 3:
* L218–243: partition definitions, `eq: using c`, Erdős–Gallai bounds on `B`.
* L328–366 (`eq: M[B]`, `eq: M[Y]`, algebraic core of `eq: M[B12,D]`).
* L492–559: definitions of `B'`, `D'`, `D1`, `D2`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2605_03825

open Finset
open SimpleGraph (IsEqualDegreePathFree isEqualDegreePathFree_def)

/-! ### 1. Partition Definitions and Basic API -/

section PartitionDefs

variable {V : Type*}

/-- Indicator `α = 1_{u₁u₂ ∈ E(G)}` as a natural number (`1` if adjacent, `0` otherwise). -/
def adjInd (G : SimpleGraph V) [DecidableRel G.Adj] (u₁ u₂ : V) : ℕ :=
  if G.Adj u₁ u₂ then 1 else 0

/-- Definitional expansion of `adjInd`. -/
theorem adjInd_def (G : SimpleGraph V) [DecidableRel G.Adj] (u₁ u₂ : V) :
    adjInd G u₁ u₂ = if G.Adj u₁ u₂ then 1 else 0 := by
  dsimp [adjInd]

/-- `adjInd` is symmetric. -/
theorem adjInd_symm (G : SimpleGraph V) [DecidableRel G.Adj] (u₁ u₂ : V) :
    adjInd G u₁ u₂ = adjInd G u₂ u₁ := by
  simp only [adjInd_def, G.adj_comm]

/-- `adjInd` is at most `1`. -/
theorem adjInd_le_one (G : SimpleGraph V) [DecidableRel G.Adj] (u₁ u₂ : V) :
    adjInd G u₁ u₂ ≤ 1 := by
  rw [adjInd_def]
  split_ifs <;> omega

/-- Explicit constant `C(ℓ) = 300 * ℓ` used in Claims 3.4–3.6. -/
def betaGtNConst (ℓ : ℕ) : ℝ :=
  300 * (ℓ : ℝ)

/-- Evaluation formula for `betaGtNConst`. -/
@[simp]
theorem betaGtNConst_eq (ℓ : ℕ) : betaGtNConst ℓ = 300 * (ℓ : ℝ) := by
  dsimp [betaGtNConst]

variable [Fintype V] [DecidableEq V]

/-- Number of neighbors of `v` in `S`, denoted `d_S(v)` in the paper. -/
def degOn (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (v : V) : ℕ :=
  #(G.neighborFinset v ∩ S)

/-- Definitional expansion of `degOn`. -/
theorem degOn_def (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (v : V) :
    degOn G S v = #(G.neighborFinset v ∩ S) := by
  dsimp [degOn]

/-- `degOn G S v ≤ #S`. -/
theorem degOn_le_card (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (v : V) :
    degOn G S v ≤ #S := by
  rw [degOn_def]
  exact Finset.card_le_card Finset.inter_subset_right

/-- `degOn G S v ≤ G.degree v`. -/
theorem degOn_le_degree (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (v : V) :
    degOn G S v ≤ G.degree v := by
  rw [degOn_def, ← SimpleGraph.card_neighborFinset_eq_degree]
  exact Finset.card_le_card Finset.inter_subset_left

/-- Common neighborhood `B₁₂ = N(u₁) ∩ N(u₂)`. -/
def B12 (G : SimpleGraph V) [DecidableRel G.Adj] (u₁ u₂ : V) : Finset V :=
  G.neighborFinset u₁ ∩ G.neighborFinset u₂

/-- Exclusive neighborhood `B₁ = N(u₁) \ N[u₂]`. -/
def B1 (G : SimpleGraph V) [DecidableRel G.Adj] (u₁ u₂ : V) : Finset V :=
  (G.neighborFinset u₁ \ G.neighborFinset u₂).erase u₂

/-- Exclusive neighborhood `B₂ = N(u₂) \ N[u₁]`. -/
def B2 (G : SimpleGraph V) [DecidableRel G.Adj] (u₁ u₂ : V) : Finset V :=
  (G.neighborFinset u₂ \ G.neighborFinset u₁).erase u₁

/-- Combined neighborhood `B = B₁ ∪ B₂ ∪ B₁₂`. -/
def B (G : SimpleGraph V) [DecidableRel G.Adj] (u₁ u₂ : V) : Finset V :=
  B1 G u₁ u₂ ∪ B2 G u₁ u₂ ∪ B12 G u₁ u₂

/-- Complement outside `B ∪ {u₁, u₂}`: `D = V \ (B ∪ {u₁, u₂})`. -/
def D (G : SimpleGraph V) [DecidableRel G.Adj] (u₁ u₂ : V) : Finset V :=
  Finset.univ \ (B G u₁ u₂ ∪ {u₁, u₂})

/-- Common neighborhood of `v₁, v₂` inside `D`: `Y₁₂ = N(v₁) ∩ N(v₂) ∩ D`. -/
def Y12 (G : SimpleGraph V) [DecidableRel G.Adj] (u₁ u₂ v₁ v₂ : V) : Finset V :=
  G.neighborFinset v₁ ∩ G.neighborFinset v₂ ∩ D G u₁ u₂

/-- Exclusive neighborhood of `v₁` in `D`: `Y₁ = (N(v₁) ∩ D) \ N(v₂)`. -/
def Y1 (G : SimpleGraph V) [DecidableRel G.Adj] (u₁ u₂ v₁ v₂ : V) : Finset V :=
  (G.neighborFinset v₁ ∩ D G u₁ u₂) \ G.neighborFinset v₂

/-- Exclusive neighborhood of `v₂` in `D`: `Y₂ = (N(v₂) ∩ D) \ N(v₁)`. -/
def Y2 (G : SimpleGraph V) [DecidableRel G.Adj] (u₁ u₂ v₁ v₂ : V) : Finset V :=
  (G.neighborFinset v₂ ∩ D G u₁ u₂) \ G.neighborFinset v₁

/-- Union `Y = Y₁ ∪ Y₂ ∪ Y₁₂`. -/
def Y (G : SimpleGraph V) [DecidableRel G.Adj] (u₁ u₂ v₁ v₂ : V) : Finset V :=
  Y1 G u₁ u₂ v₁ v₂ ∪ Y2 G u₁ u₂ v₁ v₂ ∪ Y12 G u₁ u₂ v₁ v₂

/-- High `D`-degree subset `B' = {w ∈ B | d_D(w) ≥ d / 2 + 2ℓ}`. -/
def B' (G : SimpleGraph V) [DecidableRel G.Adj] (u₁ u₂ : V) (ℓ : ℕ) : Finset V :=
  (B G u₁ u₂).filter fun w ↦ #(D G u₁ u₂) + 4 * ℓ ≤ 2 * degOn G (D G u₁ u₂) w

/-- High `B`-degree subset `D' = {w ∈ D | d_B(w) ≥ b / 2 + 2ℓ}`. -/
def D' (G : SimpleGraph V) [DecidableRel G.Adj] (u₁ u₂ : V) (ℓ : ℕ) : Finset V :=
  (D G u₁ u₂).filter fun w ↦ #(B G u₁ u₂) + 4 * ℓ ≤ 2 * degOn G (B G u₁ u₂) w

/-- Subset `D₁ = {w ∈ D \ D' | |N(w) ∩ D'| ≥ 2}`. -/
def D1 (G : SimpleGraph V) [DecidableRel G.Adj] (u₁ u₂ : V) (ℓ : ℕ) : Finset V :=
  (D G u₁ u₂ \ D' G u₁ u₂ ℓ).filter fun w ↦ 2 ≤ degOn G (D' G u₁ u₂ ℓ) w

/-- Remainder `D₂ = D \ (D' ∪ D₁)`. -/
def D2 (G : SimpleGraph V) [DecidableRel G.Adj] (u₁ u₂ : V) (ℓ : ℕ) : Finset V :=
  (D G u₁ u₂ \ D' G u₁ u₂ ℓ) \ D1 G u₁ u₂ ℓ

/-- Set of `D`-degrees occurring at least twice in `B12`. -/
def dupDegsD (G : SimpleGraph V) [DecidableRel G.Adj] (u₁ u₂ : V) : Finset ℕ :=
  (Finset.range (#(D G u₁ u₂) + 1)).filter fun k ↦
    2 ≤ ((B12 G u₁ u₂).filter fun v ↦ degOn G (D G u₁ u₂) v = k).card

/-- Maximum repeated `D`-degree `γ` among vertices in `B12`. -/
def maxDupDegD (G : SimpleGraph V) [DecidableRel G.Adj] (u₁ u₂ : V) : ℕ :=
  if h : (dupDegsD G u₁ u₂).Nonempty then (dupDegsD G u₁ u₂).max' h else 0

/-- Membership in `B12`. -/
@[simp]
theorem mem_B12_iff {G : SimpleGraph V} [DecidableRel G.Adj] {u₁ u₂ x : V} :
    x ∈ B12 G u₁ u₂ ↔ G.Adj u₁ x ∧ G.Adj u₂ x := by
  simp [B12, SimpleGraph.mem_neighborFinset]

/-- Membership in `B1`. -/
@[simp]
theorem mem_B1_iff {G : SimpleGraph V} [DecidableRel G.Adj] {u₁ u₂ x : V} :
    x ∈ B1 G u₁ u₂ ↔ x ≠ u₂ ∧ G.Adj u₁ x ∧ ¬ G.Adj u₂ x := by
  simp [B1, SimpleGraph.mem_neighborFinset]

/-- Membership in `B2`. -/
@[simp]
theorem mem_B2_iff {G : SimpleGraph V} [DecidableRel G.Adj] {u₁ u₂ x : V} :
    x ∈ B2 G u₁ u₂ ↔ x ≠ u₁ ∧ G.Adj u₂ x ∧ ¬ G.Adj u₁ x := by
  simp [B2, SimpleGraph.mem_neighborFinset]

/-- Membership in `B`. -/
@[simp]
theorem mem_B_iff {G : SimpleGraph V} [DecidableRel G.Adj] {u₁ u₂ x : V} :
    x ∈ B G u₁ u₂ ↔ x ≠ u₁ ∧ x ≠ u₂ ∧ (G.Adj u₁ x ∨ G.Adj u₂ x) := by
  simp only [B, Finset.mem_union, mem_B1_iff, mem_B2_iff, mem_B12_iff]
  constructor
  · rintro ((⟨h2, h1, _⟩ | ⟨h1, h2, _⟩) | ⟨h1, h2⟩)
    · exact ⟨h1.ne', h2, Or.inl h1⟩
    · exact ⟨h1, h2.ne', Or.inr h2⟩
    · exact ⟨h1.ne', h2.ne', Or.inl h1⟩
  · rintro ⟨h1, h2, hadj | hadj⟩
    · by_cases h : G.Adj u₂ x
      · exact Or.inr ⟨hadj, h⟩
      · exact Or.inl (Or.inl ⟨h2, hadj, h⟩)
    · by_cases h : G.Adj u₁ x
      · exact Or.inr ⟨h, hadj⟩
      · exact Or.inl (Or.inr ⟨h1, hadj, h⟩)

/-- Membership in `D`. -/
@[simp]
theorem mem_D_iff {G : SimpleGraph V} [DecidableRel G.Adj] {u₁ u₂ x : V} :
    x ∈ D G u₁ u₂ ↔ x ≠ u₁ ∧ x ≠ u₂ ∧ ¬ G.Adj u₁ x ∧ ¬ G.Adj u₂ x := by
  simp only [D, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union, mem_B_iff,
    Finset.mem_insert, Finset.mem_singleton]
  tauto

/-- Membership in `Y12`. -/
@[simp]
theorem mem_Y12_iff {G : SimpleGraph V} [DecidableRel G.Adj] {u₁ u₂ v₁ v₂ x : V} :
    x ∈ Y12 G u₁ u₂ v₁ v₂ ↔ G.Adj v₁ x ∧ G.Adj v₂ x ∧ x ∈ D G u₁ u₂ := by
  simp [Y12, SimpleGraph.mem_neighborFinset]

/-- Membership in `Y1`. -/
@[simp]
theorem mem_Y1_iff {G : SimpleGraph V} [DecidableRel G.Adj] {u₁ u₂ v₁ v₂ x : V} :
    x ∈ Y1 G u₁ u₂ v₁ v₂ ↔ G.Adj v₁ x ∧ x ∈ D G u₁ u₂ ∧ ¬ G.Adj v₂ x := by
  simp [Y1, SimpleGraph.mem_neighborFinset, and_assoc]

/-- Membership in `Y2`. -/
@[simp]
theorem mem_Y2_iff {G : SimpleGraph V} [DecidableRel G.Adj] {u₁ u₂ v₁ v₂ x : V} :
    x ∈ Y2 G u₁ u₂ v₁ v₂ ↔ G.Adj v₂ x ∧ x ∈ D G u₁ u₂ ∧ ¬ G.Adj v₁ x := by
  simp [Y2, SimpleGraph.mem_neighborFinset, and_assoc]

/-- Membership in `Y`. -/
@[simp]
theorem mem_Y_iff {G : SimpleGraph V} [DecidableRel G.Adj] {u₁ u₂ v₁ v₂ x : V} :
    x ∈ Y G u₁ u₂ v₁ v₂ ↔ x ∈ D G u₁ u₂ ∧ (G.Adj v₁ x ∨ G.Adj v₂ x) := by
  simp only [Y, Finset.mem_union, mem_Y1_iff, mem_Y2_iff, mem_Y12_iff]
  tauto

/-- Membership in `B'`. -/
@[simp]
theorem mem_B'_iff {G : SimpleGraph V} [DecidableRel G.Adj] {u₁ u₂ : V} {ℓ : ℕ} {x : V} :
    x ∈ B' G u₁ u₂ ℓ ↔ x ∈ B G u₁ u₂ ∧ #(D G u₁ u₂) + 4 * ℓ ≤ 2 * degOn G (D G u₁ u₂) x := by
  simp [B']

/-- Membership in `D'`. -/
@[simp]
theorem mem_D'_iff {G : SimpleGraph V} [DecidableRel G.Adj] {u₁ u₂ : V} {ℓ : ℕ} {x : V} :
    x ∈ D' G u₁ u₂ ℓ ↔ x ∈ D G u₁ u₂ ∧ #(B G u₁ u₂) + 4 * ℓ ≤ 2 * degOn G (B G u₁ u₂) x := by
  simp [D']

/-- Membership in `D1`. -/
@[simp]
theorem mem_D1_iff {G : SimpleGraph V} [DecidableRel G.Adj] {u₁ u₂ : V} {ℓ : ℕ} {x : V} :
    x ∈ D1 G u₁ u₂ ℓ ↔
      x ∈ D G u₁ u₂ ∧ x ∉ D' G u₁ u₂ ℓ ∧ 2 ≤ degOn G (D' G u₁ u₂ ℓ) x := by
  simp [D1, and_assoc]

/-- Membership in `D2`. -/
@[simp]
theorem mem_D2_iff {G : SimpleGraph V} [DecidableRel G.Adj] {u₁ u₂ : V} {ℓ : ℕ} {x : V} :
    x ∈ D2 G u₁ u₂ ℓ ↔
      x ∈ D G u₁ u₂ ∧ x ∉ D' G u₁ u₂ ℓ ∧ degOn G (D' G u₁ u₂ ℓ) x < 2 := by
  simp only [D2, Finset.mem_sdiff, mem_D1_iff]
  constructor
  · rintro ⟨⟨hD, hD'⟩, hnot⟩
    refine ⟨hD, hD', ?_⟩
    by_contra h
    exact hnot ⟨hD, hD', by omega⟩
  · rintro ⟨hD, hD', hlt⟩
    exact ⟨⟨hD, hD'⟩, fun h ↦ by omega⟩

/-- Membership in `dupDegsD`. -/
@[simp]
theorem mem_dupDegsD_iff {G : SimpleGraph V} [DecidableRel G.Adj] {u₁ u₂ : V} {k : ℕ} :
    k ∈ dupDegsD G u₁ u₂ ↔
      k ≤ #(D G u₁ u₂) ∧ 2 ≤ ((B12 G u₁ u₂).filter fun v ↦ degOn G (D G u₁ u₂) v = k).card := by
  simp [dupDegsD]

/-- Definitional expansion of `maxDupDegD`. -/
theorem maxDupDegD_def (G : SimpleGraph V) [DecidableRel G.Adj] (u₁ u₂ : V) :
    maxDupDegD G u₁ u₂ =
      if h : (dupDegsD G u₁ u₂).Nonempty then (dupDegsD G u₁ u₂).max' h else 0 := by
  dsimp [maxDupDegD]

/-- Symmetry under swapping `u₁` and `u₂`. -/
theorem B12_swap (G : SimpleGraph V) [DecidableRel G.Adj] (u₁ u₂ : V) :
    B12 G u₂ u₁ = B12 G u₁ u₂ := by
  ext x; simp [and_comm]

/-- Swapping `u₁` and `u₂` exchanges `B1` and `B2`. -/
theorem B1_swap (G : SimpleGraph V) [DecidableRel G.Adj] (u₁ u₂ : V) :
    B1 G u₂ u₁ = B2 G u₁ u₂ := by
  ext x; simp

/-- Swapping `u₁` and `u₂` exchanges `B2` and `B1`. -/
theorem B2_swap (G : SimpleGraph V) [DecidableRel G.Adj] (u₁ u₂ : V) :
    B2 G u₂ u₁ = B1 G u₁ u₂ := by
  ext x; simp

/-- `B` is symmetric in `u₁, u₂`. -/
theorem B_swap (G : SimpleGraph V) [DecidableRel G.Adj] (u₁ u₂ : V) :
    B G u₂ u₁ = B G u₁ u₂ := by
  ext x; simp [and_left_comm, or_comm]

/-- `D` is symmetric in `u₁, u₂`. -/
theorem D_swap (G : SimpleGraph V) [DecidableRel G.Adj] (u₁ u₂ : V) :
    D G u₂ u₁ = D G u₁ u₂ := by
  ext x; simp [and_left_comm, and_comm]

/-- `B'` is symmetric in `u₁, u₂`. -/
theorem B'_swap (G : SimpleGraph V) [DecidableRel G.Adj] (u₁ u₂ : V) (ℓ : ℕ) :
    B' G u₂ u₁ ℓ = B' G u₁ u₂ ℓ := by
  ext x; simp [B_swap, D_swap]

/-- `D'` is symmetric in `u₁, u₂`. -/
theorem D'_swap (G : SimpleGraph V) [DecidableRel G.Adj] (u₁ u₂ : V) (ℓ : ℕ) :
    D' G u₂ u₁ ℓ = D' G u₁ u₂ ℓ := by
  ext x; simp [B_swap, D_swap]

/-- `D1` is symmetric in `u₁, u₂`. -/
theorem D1_swap (G : SimpleGraph V) [DecidableRel G.Adj] (u₁ u₂ : V) (ℓ : ℕ) :
    D1 G u₂ u₁ ℓ = D1 G u₁ u₂ ℓ := by
  ext x; simp [D_swap, D'_swap]

/-- `D2` is symmetric in `u₁, u₂`. -/
theorem D2_swap (G : SimpleGraph V) [DecidableRel G.Adj] (u₁ u₂ : V) (ℓ : ℕ) :
    D2 G u₂ u₁ ℓ = D2 G u₁ u₂ ℓ := by
  ext x; simp [D_swap, D'_swap]

/-- `B1` and `B12` are disjoint. -/
theorem B1_disjoint_B12 (G : SimpleGraph V) [DecidableRel G.Adj] (u₁ u₂ : V) :
    Disjoint (B1 G u₁ u₂) (B12 G u₁ u₂) := by
  rw [Finset.disjoint_left]
  intro x h1 h12
  exact (mem_B1_iff.mp h1).2.2 (mem_B12_iff.mp h12).2

/-- `B2` and `B12` are disjoint. -/
theorem B2_disjoint_B12 (G : SimpleGraph V) [DecidableRel G.Adj] (u₁ u₂ : V) :
    Disjoint (B2 G u₁ u₂) (B12 G u₁ u₂) := by
  rw [Finset.disjoint_left]
  intro x h2 h12
  exact (mem_B2_iff.mp h2).2.2 (mem_B12_iff.mp h12).1

/-- `B1` and `B2` are disjoint. -/
theorem B1_disjoint_B2 (G : SimpleGraph V) [DecidableRel G.Adj] (u₁ u₂ : V) :
    Disjoint (B1 G u₁ u₂) (B2 G u₁ u₂) := by
  rw [Finset.disjoint_left]
  intro x h1 h2
  exact (mem_B1_iff.mp h1).2.2 (mem_B2_iff.mp h2).2.1

/-- `B` and `D` are disjoint. -/
theorem B_disjoint_D (G : SimpleGraph V) [DecidableRel G.Adj] (u₁ u₂ : V) :
    Disjoint (B G u₁ u₂) (D G u₁ u₂) := by
  rw [Finset.disjoint_left]
  intro x hB hD
  rcases (mem_B_iff.mp hB).2.2 with h | h
  · exact (mem_D_iff.mp hD).2.2.1 h
  · exact (mem_D_iff.mp hD).2.2.2 h

/-- `B ∪ {u₁, u₂}` and `D` are disjoint and cover `Finset.univ`. -/
theorem B_pair_disjoint_D (G : SimpleGraph V) [DecidableRel G.Adj] (u₁ u₂ : V) :
    Disjoint (B G u₁ u₂ ∪ {u₁, u₂}) (D G u₁ u₂) := by
  rw [Finset.disjoint_left]
  intro x h1 hD
  simp only [D, Finset.mem_sdiff] at hD
  exact hD.2 h1

/-- `B ∪ {u₁, u₂} ∪ D = Finset.univ`. -/
theorem B_pair_union_D (G : SimpleGraph V) [DecidableRel G.Adj] (u₁ u₂ : V) :
    B G u₁ u₂ ∪ {u₁, u₂} ∪ D G u₁ u₂ = Finset.univ := by
  ext x
  simp only [Finset.mem_union, D, Finset.mem_sdiff, Finset.mem_univ, true_and, iff_true]
  tauto

/-- `B1 ∪ B12 = (G.neighborFinset u₁).erase u₂`. -/
theorem B1_union_B12_eq (G : SimpleGraph V) [DecidableRel G.Adj] (u₁ u₂ : V) :
    B1 G u₁ u₂ ∪ B12 G u₁ u₂ = (G.neighborFinset u₁).erase u₂ := by
  ext x
  simp only [Finset.mem_union, mem_B1_iff, mem_B12_iff, Finset.mem_erase,
    SimpleGraph.mem_neighborFinset]
  constructor
  · rintro (⟨h2, h1, _⟩ | ⟨h1, h2⟩)
    · exact ⟨h2, h1⟩
    · exact ⟨h2.ne', h1⟩
  · rintro ⟨h2, h1⟩
    by_cases h : G.Adj u₂ x
    · exact Or.inr ⟨h1, h⟩
    · exact Or.inl ⟨h2, h1, h⟩

/-- `B2 ∪ B12 = (G.neighborFinset u₂).erase u₁`. -/
theorem B2_union_B12_eq (G : SimpleGraph V) [DecidableRel G.Adj] (u₁ u₂ : V) :
    B2 G u₁ u₂ ∪ B12 G u₁ u₂ = (G.neighborFinset u₂).erase u₁ := by
  rw [← B1_swap, ← B12_swap]
  exact B1_union_B12_eq G u₂ u₁

/-- `B' ⊆ B`. -/
theorem B'_subset_B (G : SimpleGraph V) [DecidableRel G.Adj] (u₁ u₂ : V) (ℓ : ℕ) :
    B' G u₁ u₂ ℓ ⊆ B G u₁ u₂ :=
  Finset.filter_subset _ _

/-- `D' ⊆ D`. -/
theorem D'_subset_D (G : SimpleGraph V) [DecidableRel G.Adj] (u₁ u₂ : V) (ℓ : ℕ) :
    D' G u₁ u₂ ℓ ⊆ D G u₁ u₂ :=
  Finset.filter_subset _ _

/-- `D1 ⊆ D`. -/
theorem D1_subset_D (G : SimpleGraph V) [DecidableRel G.Adj] (u₁ u₂ : V) (ℓ : ℕ) :
    D1 G u₁ u₂ ℓ ⊆ D G u₁ u₂ := by
  intro x hx
  exact (mem_D1_iff.mp hx).1

/-- `D2 ⊆ D`. -/
theorem D2_subset_D (G : SimpleGraph V) [DecidableRel G.Adj] (u₁ u₂ : V) (ℓ : ℕ) :
    D2 G u₁ u₂ ℓ ⊆ D G u₁ u₂ := by
  intro x hx
  exact (mem_D2_iff.mp hx).1

/-- `D'`, `D1`, `D2` partition `D`. -/
theorem D_partition (G : SimpleGraph V) [DecidableRel G.Adj] (u₁ u₂ : V) (ℓ : ℕ) :
    Disjoint (D' G u₁ u₂ ℓ) (D1 G u₁ u₂ ℓ) ∧
      Disjoint (D' G u₁ u₂ ℓ) (D2 G u₁ u₂ ℓ) ∧
      Disjoint (D1 G u₁ u₂ ℓ) (D2 G u₁ u₂ ℓ) ∧
      D' G u₁ u₂ ℓ ∪ D1 G u₁ u₂ ℓ ∪ D2 G u₁ u₂ ℓ = D G u₁ u₂ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]; intro x h1 h2; exact (mem_D1_iff.mp h2).2.1 h1
  · rw [Finset.disjoint_left]; intro x h1 h2; exact (mem_D2_iff.mp h2).2.1 h1
  · rw [Finset.disjoint_left]; intro x h1 h2
    have h := (mem_D1_iff.mp h1).2.2
    have h' := (mem_D2_iff.mp h2).2.2
    omega
  · ext x
    simp only [Finset.mem_union, mem_D1_iff, mem_D2_iff]
    constructor
    · rintro ((h | ⟨h, _, _⟩) | ⟨h, _, _⟩)
      · exact (mem_D'_iff.mp h).1
      · exact h
      · exact h
    · intro hD
      by_cases hD' : x ∈ D' G u₁ u₂ ℓ
      · exact Or.inl (Or.inl hD')
      · by_cases h2 : 2 ≤ degOn G (D' G u₁ u₂ ℓ) x
        · exact Or.inl (Or.inr ⟨hD, hD', h2⟩)
        · exact Or.inr ⟨hD, hD', by omega⟩

/-- Equation `(eq: using c)` (L234–241): exact cardinality identities for `B1, B2, B12, B, D`. -/
theorem eq_using_c {G : SimpleGraph V} [DecidableRel G.Adj] {u₁ u₂ : V} {n : ℕ}
    (hV : Fintype.card V = 2 * n + 1) (hu_ne : u₁ ≠ u₂)
    (hdeg : G.degree u₁ = G.degree u₂) (hβ : n < G.degree u₁) :
    let α := adjInd G u₁ u₂
    let c := G.degree u₁ - n - α
    #(B1 G u₁ u₂) = #(B2 G u₁ u₂) ∧
      #(B1 G u₁ u₂) + #(B12 G u₁ u₂) = n + c ∧
      #(B G u₁ u₂) = #(B1 G u₁ u₂) + #(B2 G u₁ u₂) + #(B12 G u₁ u₂) ∧
      #(B G u₁ u₂) + #(D G u₁ u₂) + 2 = 2 * n + 1 ∧
      #(B12 G u₁ u₂) = #(D G u₁ u₂) + 2 * c + 1 ∧
      #(B1 G u₁ u₂) + #(D G u₁ u₂) + c + 1 = n ∧
      G.degree u₁ = n + c + α := by
  intro α c
  have hα : α ≤ 1 := adjInd_le_one G u₁ u₂
  have hβeq : G.degree u₁ = n + c + α := by omega
  have herase1 : #((G.neighborFinset u₁).erase u₂) = n + c := by
    by_cases hadj : G.Adj u₁ u₂
    · have hmem : u₂ ∈ G.neighborFinset u₁ := (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj
      rw [Finset.card_erase_of_mem hmem, SimpleGraph.card_neighborFinset_eq_degree]
      have hα1 : α = 1 := by simp [α, adjInd_def, hadj]
      omega
    · have hnmem : u₂ ∉ G.neighborFinset u₁ := by
        simpa [SimpleGraph.mem_neighborFinset] using hadj
      rw [Finset.erase_eq_of_notMem hnmem, SimpleGraph.card_neighborFinset_eq_degree]
      have hα0 : α = 0 := by simp [α, adjInd_def, hadj]
      omega
  have herase2 : #((G.neighborFinset u₂).erase u₁) = n + c := by
    by_cases hadj : G.Adj u₁ u₂
    · have hmem : u₁ ∈ G.neighborFinset u₂ := (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj.symm
      rw [Finset.card_erase_of_mem hmem, SimpleGraph.card_neighborFinset_eq_degree]
      have hα1 : α = 1 := by simp [α, adjInd_def, hadj]
      omega
    · have hnmem : u₁ ∉ G.neighborFinset u₂ := by
        simpa [SimpleGraph.mem_neighborFinset, G.adj_comm] using hadj
      rw [Finset.erase_eq_of_notMem hnmem, SimpleGraph.card_neighborFinset_eq_degree]
      have hα0 : α = 0 := by simp [α, adjInd_def, hadj]
      omega
  have h1 : #(B1 G u₁ u₂) + #(B12 G u₁ u₂) = n + c := by
    rw [← Finset.card_union_of_disjoint (B1_disjoint_B12 G u₁ u₂), B1_union_B12_eq, herase1]
  have h2 : #(B2 G u₁ u₂) + #(B12 G u₁ u₂) = n + c := by
    rw [← Finset.card_union_of_disjoint (B2_disjoint_B12 G u₁ u₂), B2_union_B12_eq, herase2]
  have hb12 : #(B1 G u₁ u₂) = #(B2 G u₁ u₂) := by omega
  have hB : #(B G u₁ u₂) = #(B1 G u₁ u₂) + #(B2 G u₁ u₂) + #(B12 G u₁ u₂) := by
    have hdisj12 : Disjoint (B1 G u₁ u₂ ∪ B2 G u₁ u₂) (B12 G u₁ u₂) :=
      Finset.disjoint_union_left.mpr ⟨B1_disjoint_B12 G u₁ u₂, B2_disjoint_B12 G u₁ u₂⟩
    dsimp only [B]
    rw [Finset.card_union_of_disjoint hdisj12,
      Finset.card_union_of_disjoint (B1_disjoint_B2 G u₁ u₂)]
  have hBD : #(B G u₁ u₂) + #(D G u₁ u₂) + 2 = 2 * n + 1 := by
    have hdisj_pair : Disjoint (B G u₁ u₂) ({u₁, u₂} : Finset V) := by
      rw [Finset.disjoint_right]
      intro x hx hB'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact (mem_B_iff.mp hB').1 rfl
      · exact (mem_B_iff.mp hB').2.1 rfl
    have huniv := B_pair_union_D G u₁ u₂
    have hcard := congrArg Finset.card huniv
    rw [Finset.card_union_of_disjoint (B_pair_disjoint_D G u₁ u₂),
      Finset.card_union_of_disjoint hdisj_pair, Finset.card_pair hu_ne,
      Finset.card_univ, hV] at hcard
    omega
  refine ⟨hb12, h1, hB, hBD, ?_, ?_, hβeq⟩ <;> omega

/-- Basic cardinality relations for `Y1, Y2, Y12, Y`. -/
theorem Y_card_eq {G : SimpleGraph V} [DecidableRel G.Adj] {u₁ u₂ v₁ v₂ : V} {γ : ℕ}
    (hv₁ : degOn G (D G u₁ u₂) v₁ = γ) (hv₂ : degOn G (D G u₁ u₂) v₂ = γ) :
    Disjoint (Y1 G u₁ u₂ v₁ v₂) (Y12 G u₁ u₂ v₁ v₂) ∧
      Disjoint (Y2 G u₁ u₂ v₁ v₂) (Y12 G u₁ u₂ v₁ v₂) ∧
      Disjoint (Y1 G u₁ u₂ v₁ v₂) (Y2 G u₁ u₂ v₁ v₂) ∧
      #(Y1 G u₁ u₂ v₁ v₂) + #(Y12 G u₁ u₂ v₁ v₂) = γ ∧
      #(Y2 G u₁ u₂ v₁ v₂) + #(Y12 G u₁ u₂ v₁ v₂) = γ ∧
      #(Y G u₁ u₂ v₁ v₂) + #(Y12 G u₁ u₂ v₁ v₂) = 2 * γ ∧
      Y G u₁ u₂ v₁ v₂ ⊆ D G u₁ u₂ := by
  have hd1 : Disjoint (Y1 G u₁ u₂ v₁ v₂) (Y12 G u₁ u₂ v₁ v₂) := by
    rw [Finset.disjoint_left]; intro x h1 h12; exact (mem_Y1_iff.mp h1).2.2 (mem_Y12_iff.mp h12).2.1
  have hd2 : Disjoint (Y2 G u₁ u₂ v₁ v₂) (Y12 G u₁ u₂ v₁ v₂) := by
    rw [Finset.disjoint_left]; intro x h2 h12; exact (mem_Y2_iff.mp h2).2.2 (mem_Y12_iff.mp h12).1
  have hd12 : Disjoint (Y1 G u₁ u₂ v₁ v₂) (Y2 G u₁ u₂ v₁ v₂) := by
    rw [Finset.disjoint_left]; intro x h1 h2; exact (mem_Y1_iff.mp h1).2.2 (mem_Y2_iff.mp h2).1
  have hu1 : Y1 G u₁ u₂ v₁ v₂ ∪ Y12 G u₁ u₂ v₁ v₂ = G.neighborFinset v₁ ∩ D G u₁ u₂ := by
    ext x
    simp only [Finset.mem_union, mem_Y1_iff, mem_Y12_iff, Finset.mem_inter,
      SimpleGraph.mem_neighborFinset]
    tauto
  have hu2 : Y2 G u₁ u₂ v₁ v₂ ∪ Y12 G u₁ u₂ v₁ v₂ = G.neighborFinset v₂ ∩ D G u₁ u₂ := by
    ext x
    simp only [Finset.mem_union, mem_Y2_iff, mem_Y12_iff, Finset.mem_inter,
      SimpleGraph.mem_neighborFinset]
    tauto
  have hc1 : #(Y1 G u₁ u₂ v₁ v₂) + #(Y12 G u₁ u₂ v₁ v₂) = γ := by
    rw [← Finset.card_union_of_disjoint hd1, hu1, ← degOn_def, hv₁]
  have hc2 : #(Y2 G u₁ u₂ v₁ v₂) + #(Y12 G u₁ u₂ v₁ v₂) = γ := by
    rw [← Finset.card_union_of_disjoint hd2, hu2, ← degOn_def, hv₂]
  have hcY : #(Y G u₁ u₂ v₁ v₂) =
      #(Y1 G u₁ u₂ v₁ v₂) + #(Y2 G u₁ u₂ v₁ v₂) + #(Y12 G u₁ u₂ v₁ v₂) := by
    dsimp only [Y]
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd1, hd2⟩),
      Finset.card_union_of_disjoint hd12]
  have hsub : Y G u₁ u₂ v₁ v₂ ⊆ D G u₁ u₂ := fun x hx ↦ (mem_Y_iff.mp hx).1
  exact ⟨hd1, hd2, hd12, hc1, hc2, by omega, hsub⟩

end PartitionDefs

/-! ### 2. Bipartite Degree-Sum and Path-Extension Helpers -/

section BipartiteAndPathHelpers

variable {V : Type*} [Fintype V]

/-- Exact sum formula for `bipartiteEdgeFinset G S T` over `S`. -/
theorem card_bipartiteEdgeFinset_eq_sum_degOn [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {S T : Finset V} (hdisj : Disjoint S T) :
    #(bipartiteEdgeFinset G S T) = ∑ s ∈ S, degOn G T s := by
  classical
  let P : Finset (Σ _ : V, V) := S.sigma fun s ↦ G.neighborFinset s ∩ T
  let f : (Σ _ : V, V) → Sym2 V := fun p ↦ s(p.1, p.2)
  have him : P.image f = bipartiteEdgeFinset G S T := by
    ext e
    simp only [Finset.mem_image, P, Finset.mem_sigma, Finset.mem_inter,
      SimpleGraph.mem_neighborFinset, mem_bipartiteEdgeFinset_iff, SimpleGraph.mem_edgeFinset, f]
    constructor
    · rintro ⟨⟨s, t⟩, ⟨hs, hadj, ht⟩, rfl⟩
      exact ⟨hadj, s, hs, t, ht, rfl⟩
    · rintro ⟨he, s, hs, t, ht, rfl⟩
      exact ⟨⟨s, t⟩, ⟨hs, he, ht⟩, rfl⟩
  have hinj : Set.InjOn f (P : Set (Σ _ : V, V)) := by
    rintro ⟨s₁, t₁⟩ h1 ⟨s₂, t₂⟩ h2 heq
    simp only [Finset.mem_coe, P, Finset.mem_sigma, Finset.mem_inter,
      SimpleGraph.mem_neighborFinset] at h1 h2
    simp only [f, Sym2.eq_iff] at heq
    rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact absurd h1.2.2 (Finset.disjoint_left.mp hdisj h2.1)
  rw [← him, Finset.card_image_of_injOn hinj, Finset.card_sigma]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [degOn_def]

/-- Exact sum formula for `missingBetween G S T` over `S`. -/
theorem card_missingBetween_eq_sum [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {S T : Finset V} (hdisj : Disjoint S T) :
    #(missingBetween G S T) = ∑ s ∈ S, (#T - degOn G T s) := by
  have hsum := card_bipartiteEdgeFinset_add_card_missingBetween G hdisj
  rw [card_bipartiteEdgeFinset_eq_sum_degOn G hdisj] at hsum
  have hadd : (∑ s ∈ S, degOn G T s) + ∑ s ∈ S, (#T - degOn G T s) = #S * #T := by
    rw [← Finset.sum_add_distrib]
    calc ∑ s ∈ S, (degOn G T s + (#T - degOn G T s))
        = ∑ _ ∈ S, #T := Finset.sum_congr rfl fun s _ ↦ by
            have := degOn_le_card G T s; omega
      _ = #S * #T := by rw [Finset.sum_const, smul_eq_mul]
  omega

/-- Symmetry of `missingBetween`. -/
theorem missingBetween_comm (G : SimpleGraph V) [DecidableRel G.Adj] (S T : Finset V) :
    missingBetween G S T = missingBetween G T S := by
  ext e
  simp only [mem_missingBetween_iff]
  constructor
  · rintro ⟨he, s, hs, t, ht, rfl⟩
    exact ⟨he, t, ht, s, hs, Sym2.eq_swap⟩
  · rintro ⟨he, t, ht, s, hs, rfl⟩
    exact ⟨he, s, hs, t, ht, Sym2.eq_swap⟩

/-- Symmetry of `bipartiteEdgeFinset`. -/
theorem bipartiteEdgeFinset_comm [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S T : Finset V) :
    bipartiteEdgeFinset G S T = bipartiteEdgeFinset G T S := by
  ext e
  simp only [mem_bipartiteEdgeFinset_iff]
  constructor
  · rintro ⟨he, s, hs, t, ht, rfl⟩
    exact ⟨he, t, ht, s, hs, Sym2.eq_swap⟩
  · rintro ⟨he, t, ht, s, hs, rfl⟩
    exact ⟨he, s, hs, t, ht, Sym2.eq_swap⟩

/-- Monotonicity of `missingOn`. -/
theorem missingOn_subset_missingOn (G : SimpleGraph V) [DecidableRel G.Adj]
    {S T : Finset V} (h : S ⊆ T) :
    missingOn G S ⊆ missingOn G T := by
  intro e he
  rw [mem_missingOn_iff] at he ⊢
  exact ⟨he.1, fun v hv ↦ h (he.2 v hv)⟩

/-- Monotonicity of `missingBetween`. -/
theorem missingBetween_subset_missingBetween (G : SimpleGraph V) [DecidableRel G.Adj]
    {S₁ S₂ T₁ T₂ : Finset V} (hS : S₁ ⊆ S₂) (hT : T₁ ⊆ T₂) :
    missingBetween G S₁ T₁ ⊆ missingBetween G S₂ T₂ := by
  intro e he
  rw [mem_missingBetween_iff] at he ⊢
  rcases he with ⟨he, s, hs, t, ht, rfl⟩
  exact ⟨he, s, hS hs, t, hT ht, rfl⟩

/-- `missingBetween G S T ⊆ missingOn G U` when `S ⊆ U` and `T ⊆ U`. -/
theorem missingBetween_subset_missingOn (G : SimpleGraph V) [DecidableRel G.Adj]
    {S T U : Finset V} (hS : S ⊆ U) (hT : T ⊆ U) :
    missingBetween G S T ⊆ missingOn G U := by
  intro e he
  rw [mem_missingBetween_iff] at he
  rw [mem_missingOn_iff]
  rcases he with ⟨he, s, hs, t, ht, rfl⟩
  refine ⟨he, fun v hv ↦ ?_⟩
  rcases Sym2.mem_iff.mp hv with rfl | rfl
  · exact hS hs
  · exact hT ht

end BipartiteAndPathHelpers

section WalkExtensionHelpers

/-- Extending a simple path `p` by one vertex at each end produces a path of length `p.length + 2`.
-/
theorem extend_path_both_ends {V : Type*} {G : SimpleGraph V} {u x y v : V}
    (p : G.Walk x y) (hp : p.IsPath) (hux : G.Adj u x) (hyv : G.Adj y v)
    (huv : u ≠ v) (hu : u ∉ p.support) (hv : v ∉ p.support) :
    ∃ q : G.Walk u v, q.IsPath ∧ q.length = p.length + 2 ∧
      ∀ z ∈ q.support, z = u ∨ z = v ∨ z ∈ p.support := by
  let p1 : G.Walk u y := SimpleGraph.Walk.cons hux p
  have hp1 : p1.IsPath := SimpleGraph.Walk.IsPath.cons hp hu
  have hv1 : v ∉ p1.support := by
    simp only [p1, SimpleGraph.Walk.support_cons, List.mem_cons, not_or]
    exact ⟨huv.symm, hv⟩
  let p2 : G.Walk v u := SimpleGraph.Walk.cons hyv.symm p1.reverse
  have hp2 : p2.IsPath := SimpleGraph.Walk.IsPath.cons hp1.reverse (by
    simpa [SimpleGraph.Walk.support_reverse] using hv1)
  refine ⟨p2.reverse, hp2.reverse, ?_, fun z hz ↦ ?_⟩
  · simp [p2, p1]
  · simp only [SimpleGraph.Walk.support_reverse, List.mem_reverse, p2,
      SimpleGraph.Walk.support_cons, List.mem_cons, p1] at hz
    rcases hz with rfl | rfl | hz
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr hz)

end WalkExtensionHelpers

section BipartiteAndPathHelpers

variable {V : Type*} [Fintype V]

/-- Extending a simple path inside `S` to a path between two equal-degree vertices `x, y`
contradicts `IsEqualDegreePathFree G (k + 2)`. -/
theorem isPathGraphFree_induce_of_common_nbrs {G : SimpleGraph V} [DecidableRel G.Adj]
    {x y : V} {S : Finset V} {k : ℕ}
    (hfree : IsEqualDegreePathFree G (k + 2))
    (hxy : x ≠ y) (hdeg : G.degree x = G.degree y)
    (hx : x ∉ S) (hy : y ∉ S)
    (hadj : ∀ s ∈ S, G.Adj x s ∧ G.Adj y s) :
    (G.induce (S : Set V)).IsPathGraphFree k := by
  rw [isEqualDegreePathFree_def] at hfree
  rw [SimpleGraph.isPathGraphFree_iff_not_exists_isPath_length_eq]
  rintro ⟨a, b, p, hp, hlen⟩
  obtain ⟨q, hq, hqlen, hqsupp⟩ := exists_walk_in_graph_of_induce_walk p hp
  have hx_not : x ∉ q.support := fun h ↦ hx (hqsupp x h)
  have hy_not : y ∉ q.support := fun h ↦ hy (hqsupp y h)
  obtain ⟨w, hw, hwlen, _⟩ := extend_path_both_ends q hq (hadj a.1 a.2).1
    (hadj b.1 b.2).2.symm hxy hx_not hy_not
  exact hfree hxy hdeg w hw (by omega)

/-- Odd-length bipartite path-freeness between disjoint `S, T` with `S ⊆ N(x)` and `T ⊆ N(y)`. -/
theorem isPathGraphFree_bipartite_of_nbrs [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {x y : V} {S T : Finset V} {k : ℕ}
    (hfree : IsEqualDegreePathFree G (k + 2))
    (hxy : x ≠ y) (hdeg : G.degree x = G.degree y)
    (hdisj : Disjoint S T) (hodd : Odd k)
    (hxS : x ∉ S) (hxT : x ∉ T) (hyS : y ∉ S) (hyT : y ∉ T)
    (hS : ∀ s ∈ S, G.Adj x s) (hT : ∀ t ∈ T, G.Adj y t) :
    (bipartiteGraph G S T).IsPathGraphFree k := by
  rw [isEqualDegreePathFree_def] at hfree
  rw [SimpleGraph.isPathGraphFree_iff_not_exists_isPath_length_eq]
  rintro ⟨a, b, p, hp, hlen⟩
  obtain ⟨q, hq, hqlen, hqsupp, hpar⟩ :=
    exists_walk_in_graph_of_bipartite_walk p hp hdisj (hlen ▸ hodd)
  have hx_not : x ∉ q.support := fun h ↦ by
    rcases Finset.mem_union.mp (hqsupp x h) with h1 | h2
    · exact hxS h1
    · exact hxT h2
  have hy_not : y ∉ q.support := fun h ↦ by
    rcases Finset.mem_union.mp (hqsupp y h) with h1 | h2
    · exact hyS h1
    · exact hyT h2
  rcases hpar with ⟨haS, hbT⟩ | ⟨haT, hbS⟩
  · obtain ⟨w, hw, hwlen, _⟩ := extend_path_both_ends q hq (hS a.1 haS)
      (hT b.1 hbT).symm hxy hx_not hy_not
    exact hfree hxy hdeg w hw (by omega)
  · have hx_not' : x ∉ q.reverse.support := by
      simpa [SimpleGraph.Walk.support_reverse] using hx_not
    have hy_not' : y ∉ q.reverse.support := by
      simpa [SimpleGraph.Walk.support_reverse] using hy_not
    obtain ⟨w, hw, hwlen, _⟩ := extend_path_both_ends q.reverse hq.reverse (hS b.1 hbS)
      (hT a.1 haT).symm hxy hx_not' hy_not'
    exact hfree hxy hdeg w hw (by simp [SimpleGraph.Walk.length_reverse] at hwlen; omega)

/-- Erdős–Gallai bound for the four cross/internal edge sets in `B` (L242–243). -/
theorem card_B_cross_edges_le [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {u₁ u₂ : V} {n ℓ : ℕ}
    (hV : Fintype.card V = 2 * n + 1) (hℓ : 1 ≤ ℓ) (hu_ne : u₁ ≠ u₂)
    (hdeg : G.degree u₁ = G.degree u₂) (hβ : n < G.degree u₁)
    (hfree : IsEqualDegreePathFree G (2 * ℓ + 1)) :
    #(inducedEdgeFinset G (B12 G u₁ u₂)) +
      #(bipartiteEdgeFinset G (B1 G u₁ u₂) (B12 G u₁ u₂)) +
      #(bipartiteEdgeFinset G (B2 G u₁ u₂) (B12 G u₁ u₂)) +
      #(bipartiteEdgeFinset G (B1 G u₁ u₂) (B2 G u₁ u₂)) ≤ 8 * ℓ * n := by
  have hfree' : IsEqualDegreePathFree G ((2 * ℓ - 1) + 2) := by
    convert hfree using 1; omega
  have hodd : Odd (2 * ℓ - 1) := ⟨ℓ - 1, by omega⟩
  have hk1 : 1 ≤ 2 * ℓ - 1 := by omega
  have hu₁_B1 : u₁ ∉ B1 G u₁ u₂ := fun h ↦ (mem_B1_iff.mp h).2.1.ne rfl
  have hu₂_B1 : u₂ ∉ B1 G u₁ u₂ := fun h ↦ (mem_B1_iff.mp h).1 rfl
  have hu₁_B2 : u₁ ∉ B2 G u₁ u₂ := fun h ↦ (mem_B2_iff.mp h).1 rfl
  have hu₂_B2 : u₂ ∉ B2 G u₁ u₂ := fun h ↦ (mem_B2_iff.mp h).2.1.ne rfl
  have hu₁_B12 : u₁ ∉ B12 G u₁ u₂ := fun h ↦ (mem_B12_iff.mp h).1.ne rfl
  have hu₂_B12 : u₂ ∉ B12 G u₁ u₂ := fun h ↦ (mem_B12_iff.mp h).2.ne rfl
  have hB12_free : (G.induce (B12 G u₁ u₂ : Set V)).IsPathGraphFree (2 * ℓ - 1) :=
    isPathGraphFree_induce_of_common_nbrs hfree' hu_ne hdeg hu₁_B12 hu₂_B12
      fun s hs ↦ mem_B12_iff.mp hs
  have hB1_B12_free : (bipartiteGraph G (B1 G u₁ u₂) (B12 G u₁ u₂)).IsPathGraphFree (2 * ℓ - 1) :=
    isPathGraphFree_bipartite_of_nbrs hfree' hu_ne hdeg (B1_disjoint_B12 G u₁ u₂) hodd
      hu₁_B1 hu₁_B12 hu₂_B1 hu₂_B12 (fun s hs ↦ (mem_B1_iff.mp hs).2.1)
      (fun t ht ↦ (mem_B12_iff.mp ht).2)
  have hB2_B12_free : (bipartiteGraph G (B2 G u₁ u₂) (B12 G u₁ u₂)).IsPathGraphFree (2 * ℓ - 1) :=
    isPathGraphFree_bipartite_of_nbrs hfree' hu_ne.symm hdeg.symm (B2_disjoint_B12 G u₁ u₂) hodd
      hu₂_B2 hu₂_B12 hu₁_B2 hu₁_B12 (fun s hs ↦ (mem_B2_iff.mp hs).2.1)
      (fun t ht ↦ (mem_B12_iff.mp ht).1)
  have hB1_B2_free : (bipartiteGraph G (B1 G u₁ u₂) (B2 G u₁ u₂)).IsPathGraphFree (2 * ℓ - 1) :=
    isPathGraphFree_bipartite_of_nbrs hfree' hu_ne hdeg (B1_disjoint_B2 G u₁ u₂) hodd
      hu₁_B1 hu₁_B2 hu₂_B1 hu₂_B2 (fun s hs ↦ (mem_B1_iff.mp hs).2.1)
      (fun t ht ↦ (mem_B2_iff.mp ht).2.1)
  have e1 := two_mul_card_inducedEdgeFinset_le_of_isPathGraphFree G hk1 hB12_free
  have e2 := two_mul_card_bipartiteEdgeFinset_le_of_isPathGraphFree G
    (B1_disjoint_B12 G u₁ u₂) hk1 hB1_B12_free
  have e3 := two_mul_card_bipartiteEdgeFinset_le_of_isPathGraphFree G
    (B2_disjoint_B12 G u₁ u₂) hk1 hB2_B12_free
  have e4 := two_mul_card_bipartiteEdgeFinset_le_of_isPathGraphFree G
    (B1_disjoint_B2 G u₁ u₂) hk1 hB1_B2_free
  obtain ⟨_, _, hB, hBD, _, _, _⟩ := eq_using_c hV hu_ne hdeg hβ
  have h2l : 2 * ℓ - 1 - 1 ≤ 2 * ℓ := by omega
  have hsum : 2 * (#(inducedEdgeFinset G (B12 G u₁ u₂)) +
      #(bipartiteEdgeFinset G (B1 G u₁ u₂) (B12 G u₁ u₂)) +
      #(bipartiteEdgeFinset G (B2 G u₁ u₂) (B12 G u₁ u₂)) +
      #(bipartiteEdgeFinset G (B1 G u₁ u₂) (B2 G u₁ u₂))) ≤
      (2 * ℓ - 1 - 1) * (2 * #(B1 G u₁ u₂) + 2 * #(B2 G u₁ u₂) + 3 * #(B12 G u₁ u₂)) := by
    have hmul : (2 * ℓ - 1 - 1) * #(B12 G u₁ u₂) +
        (2 * ℓ - 1 - 1) * (#(B1 G u₁ u₂) + #(B12 G u₁ u₂)) +
        (2 * ℓ - 1 - 1) * (#(B2 G u₁ u₂) + #(B12 G u₁ u₂)) +
        (2 * ℓ - 1 - 1) * (#(B1 G u₁ u₂) + #(B2 G u₁ u₂)) =
        (2 * ℓ - 1 - 1) * (2 * #(B1 G u₁ u₂) + 2 * #(B2 G u₁ u₂) + 3 * #(B12 G u₁ u₂)) := by ring
    omega
  have hverts : 2 * #(B1 G u₁ u₂) + 2 * #(B2 G u₁ u₂) + 3 * #(B12 G u₁ u₂) ≤ 8 * n := by omega
  have hbound : (2 * ℓ - 1 - 1) * (2 * #(B1 G u₁ u₂) + 2 * #(B2 G u₁ u₂) + 3 * #(B12 G u₁ u₂)) ≤
      (2 * ℓ) * (8 * n) := Nat.mul_le_mul h2l hverts
  nlinarith

/-- Decomposition of `#G.edgeFinset` across `{u₁, u₂}`, `B1`, `B2`, `B12`, and `D`. -/
theorem card_edgeFinset_le_partition [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u₁ u₂ : V) :
    #G.edgeFinset ≤ G.degree u₁ + G.degree u₂ +
      #(inducedEdgeFinset G (B1 G u₁ u₂)) +
      #(inducedEdgeFinset G (B2 G u₁ u₂)) +
      #(inducedEdgeFinset G (B12 G u₁ u₂)) +
      #(bipartiteEdgeFinset G (B1 G u₁ u₂) (B12 G u₁ u₂)) +
      #(bipartiteEdgeFinset G (B2 G u₁ u₂) (B12 G u₁ u₂)) +
      #(bipartiteEdgeFinset G (B1 G u₁ u₂) (B2 G u₁ u₂)) +
      #(inducedEdgeFinset G (D G u₁ u₂)) +
      #(bipartiteEdgeFinset G (B G u₁ u₂) (D G u₁ u₂)) := by
  classical
  let E_u1 := G.edgeFinset.filter fun e ↦ u₁ ∈ e
  let E_u2 := G.edgeFinset.filter fun e ↦ u₂ ∈ e
  have hEu : ∀ u : V, #(G.edgeFinset.filter fun e ↦ u ∈ e) = G.degree u := fun u ↦ by
    have hmap : G.edgeFinset.filter (fun e ↦ u ∈ e) =
        (G.neighborFinset u).image (fun w ↦ s(u, w)) := by
      ext e
      simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, Finset.mem_image,
        SimpleGraph.mem_neighborFinset]
      induction e using Sym2.ind with
      | _ a b =>
        constructor
        · rintro ⟨hab, hmem⟩
          rcases Sym2.mem_iff.mp hmem with rfl | rfl
          · exact ⟨b, hab, rfl⟩
          · exact ⟨a, hab.symm, Sym2.eq_swap⟩
        · rintro ⟨w, huw, heq⟩
          rw [← heq]
          exact ⟨huw, Sym2.mem_mk_left u w⟩
    rw [hmap, Finset.card_image_of_injective _ (fun a b h ↦ by
      simp only [Sym2.eq_iff] at h
      rcases h with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl), SimpleGraph.card_neighborFinset_eq_degree]
  have hcov : G.edgeFinset ⊆
      E_u1 ∪ E_u2 ∪
      inducedEdgeFinset G (B1 G u₁ u₂) ∪ inducedEdgeFinset G (B2 G u₁ u₂) ∪
      inducedEdgeFinset G (B12 G u₁ u₂) ∪
      bipartiteEdgeFinset G (B1 G u₁ u₂) (B12 G u₁ u₂) ∪
      bipartiteEdgeFinset G (B2 G u₁ u₂) (B12 G u₁ u₂) ∪
      bipartiteEdgeFinset G (B1 G u₁ u₂) (B2 G u₁ u₂) ∪
      inducedEdgeFinset G (D G u₁ u₂) ∪
      bipartiteEdgeFinset G (B G u₁ u₂) (D G u₁ u₂) := by
    intro e he
    induction e using Sym2.ind with
    | _ a b =>
      by_cases ha1 : a = u₁
      · subst ha1
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨he, Sym2.mem_mk_left _ _⟩)))))))))
      by_cases hb1 : b = u₁
      · subst hb1
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨he, Sym2.mem_mk_right _ _⟩)))))))))
      by_cases ha2 : a = u₂
      · subst ha2
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨he, Sym2.mem_mk_left _ _⟩)))))))))
      by_cases hb2 : b = u₂
      · subst hb2
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨he, Sym2.mem_mk_right _ _⟩)))))))))
      have hpart : ∀ x : V, x ≠ u₁ → x ≠ u₂ →
          x ∈ B1 G u₁ u₂ ∨ x ∈ B2 G u₁ u₂ ∨ x ∈ B12 G u₁ u₂ ∨ x ∈ D G u₁ u₂ := by
        intro x h1 h2
        by_cases h1x : G.Adj u₁ x <;> by_cases h2x : G.Adj u₂ x
        · exact Or.inr (Or.inr (Or.inl (mem_B12_iff.mpr ⟨h1x, h2x⟩)))
        · exact Or.inl (mem_B1_iff.mpr ⟨h2, h1x, h2x⟩)
        · exact Or.inr (Or.inl (mem_B2_iff.mpr ⟨h1, h2x, h1x⟩))
        · exact Or.inr (Or.inr (Or.inr (mem_D_iff.mpr ⟨h1, h2, h1x, h2x⟩)))
      have hB_of : ∀ x : V, x ∈ B1 G u₁ u₂ ∨ x ∈ B2 G u₁ u₂ ∨ x ∈ B12 G u₁ u₂ →
          x ∈ B G u₁ u₂ := by
        intro x hx; dsimp only [B]
        rcases hx with h | h | h
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ h)
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ h)
        · exact Finset.mem_union_right _ h
      have hpair : ∀ {S : Finset V}, a ∈ S → b ∈ S → s(a, b) ∈ inducedEdgeFinset G S := by
        intro S ha hb
        rw [mem_inducedEdgeFinset_iff]
        refine ⟨he, fun v hv ↦ ?_⟩
        rcases Sym2.mem_iff.mp hv with rfl | rfl <;> assumption
      have hbip : ∀ {S T : Finset V}, a ∈ S → b ∈ T → s(a, b) ∈ bipartiteEdgeFinset G S T := by
        intro S T ha hb
        exact mem_bipartiteEdgeFinset_iff.mpr ⟨he, a, ha, b, hb, rfl⟩
      have hbip' : ∀ {S T : Finset V}, a ∈ T → b ∈ S → s(a, b) ∈ bipartiteEdgeFinset G S T := by
        intro S T ha hb
        exact mem_bipartiteEdgeFinset_iff.mpr ⟨he, b, hb, a, ha, Sym2.eq_swap⟩
      rcases hpart a ha1 ha2 with ha | ha | ha | ha <;>
        rcases hpart b hb1 hb2 with hb | hb | hb | hb <;>
        simp only [Finset.mem_union]
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hpair ha hb))))))))
      · exact Or.inl (Or.inl (Or.inr (hbip ha hb)))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hbip ha hb)))))
      · exact Or.inr (hbip (hB_of a (Or.inl ha)) hb)
      · exact Or.inl (Or.inl (Or.inr (hbip' ha hb)))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hpair ha hb)))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inr (hbip ha hb))))
      · exact Or.inr (hbip (hB_of a (Or.inr (Or.inl ha))) hb)
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hbip' ha hb)))))
      · exact Or.inl (Or.inl (Or.inl (Or.inr (hbip' ha hb))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hpair ha hb))))))
      · exact Or.inr (hbip (hB_of a (Or.inr (Or.inr ha))) hb)
      · exact Or.inr (hbip' ha (hB_of b (Or.inl hb)))
      · exact Or.inr (hbip' ha (hB_of b (Or.inr (Or.inl hb))))
      · exact Or.inr (hbip' ha (hB_of b (Or.inr (Or.inr hb))))
      · exact Or.inl (Or.inr (hpair ha hb))
  calc #G.edgeFinset
      ≤ #(E_u1 ∪ E_u2 ∪
          inducedEdgeFinset G (B1 G u₁ u₂) ∪ inducedEdgeFinset G (B2 G u₁ u₂) ∪
          inducedEdgeFinset G (B12 G u₁ u₂) ∪
          bipartiteEdgeFinset G (B1 G u₁ u₂) (B12 G u₁ u₂) ∪
          bipartiteEdgeFinset G (B2 G u₁ u₂) (B12 G u₁ u₂) ∪
          bipartiteEdgeFinset G (B1 G u₁ u₂) (B2 G u₁ u₂) ∪
          inducedEdgeFinset G (D G u₁ u₂) ∪
          bipartiteEdgeFinset G (B G u₁ u₂) (D G u₁ u₂)) := Finset.card_le_card hcov
    _ ≤ #E_u1 + #E_u2 +
        #(inducedEdgeFinset G (B1 G u₁ u₂)) + #(inducedEdgeFinset G (B2 G u₁ u₂)) +
        #(inducedEdgeFinset G (B12 G u₁ u₂)) +
        #(bipartiteEdgeFinset G (B1 G u₁ u₂) (B12 G u₁ u₂)) +
        #(bipartiteEdgeFinset G (B2 G u₁ u₂) (B12 G u₁ u₂)) +
        #(bipartiteEdgeFinset G (B1 G u₁ u₂) (B2 G u₁ u₂)) +
        #(inducedEdgeFinset G (D G u₁ u₂)) +
        #(bipartiteEdgeFinset G (B G u₁ u₂) (D G u₁ u₂)) := by
          have c1 := @Finset.card_union_le (Sym2 V) _
          have := c1 (E_u1 ∪ E_u2 ∪ inducedEdgeFinset G (B1 G u₁ u₂) ∪
            inducedEdgeFinset G (B2 G u₁ u₂) ∪ inducedEdgeFinset G (B12 G u₁ u₂) ∪
            bipartiteEdgeFinset G (B1 G u₁ u₂) (B12 G u₁ u₂) ∪
            bipartiteEdgeFinset G (B2 G u₁ u₂) (B12 G u₁ u₂) ∪
            bipartiteEdgeFinset G (B1 G u₁ u₂) (B2 G u₁ u₂) ∪
            inducedEdgeFinset G (D G u₁ u₂)) (bipartiteEdgeFinset G (B G u₁ u₂) (D G u₁ u₂))
          have := c1 (E_u1 ∪ E_u2 ∪ inducedEdgeFinset G (B1 G u₁ u₂) ∪
            inducedEdgeFinset G (B2 G u₁ u₂) ∪ inducedEdgeFinset G (B12 G u₁ u₂) ∪
            bipartiteEdgeFinset G (B1 G u₁ u₂) (B12 G u₁ u₂) ∪
            bipartiteEdgeFinset G (B2 G u₁ u₂) (B12 G u₁ u₂) ∪
            bipartiteEdgeFinset G (B1 G u₁ u₂) (B2 G u₁ u₂)) (inducedEdgeFinset G (D G u₁ u₂))
          have := c1 (E_u1 ∪ E_u2 ∪ inducedEdgeFinset G (B1 G u₁ u₂) ∪
            inducedEdgeFinset G (B2 G u₁ u₂) ∪ inducedEdgeFinset G (B12 G u₁ u₂) ∪
            bipartiteEdgeFinset G (B1 G u₁ u₂) (B12 G u₁ u₂) ∪
            bipartiteEdgeFinset G (B2 G u₁ u₂) (B12 G u₁ u₂))
            (bipartiteEdgeFinset G (B1 G u₁ u₂) (B2 G u₁ u₂))
          have := c1 (E_u1 ∪ E_u2 ∪ inducedEdgeFinset G (B1 G u₁ u₂) ∪
            inducedEdgeFinset G (B2 G u₁ u₂) ∪ inducedEdgeFinset G (B12 G u₁ u₂) ∪
            bipartiteEdgeFinset G (B1 G u₁ u₂) (B12 G u₁ u₂))
            (bipartiteEdgeFinset G (B2 G u₁ u₂) (B12 G u₁ u₂))
          have := c1 (E_u1 ∪ E_u2 ∪ inducedEdgeFinset G (B1 G u₁ u₂) ∪
            inducedEdgeFinset G (B2 G u₁ u₂) ∪ inducedEdgeFinset G (B12 G u₁ u₂))
            (bipartiteEdgeFinset G (B1 G u₁ u₂) (B12 G u₁ u₂))
          have := c1 (E_u1 ∪ E_u2 ∪ inducedEdgeFinset G (B1 G u₁ u₂) ∪
            inducedEdgeFinset G (B2 G u₁ u₂)) (inducedEdgeFinset G (B12 G u₁ u₂))
          have := c1 (E_u1 ∪ E_u2 ∪ inducedEdgeFinset G (B1 G u₁ u₂))
            (inducedEdgeFinset G (B2 G u₁ u₂))
          have := c1 (E_u1 ∪ E_u2) (inducedEdgeFinset G (B1 G u₁ u₂))
          have := c1 E_u1 E_u2
          omega
    _ = _ := by rw [hEu u₁, hEu u₂]

end BipartiteAndPathHelpers

/-! ### 3. Missing-Edge Bounds (`eq: M[B]`, `eq: M[B12,D]`, `eq: M[Y]`) -/

section MissingEdgeBounds

variable {V : Type*} [Fintype V]

/-- Helper: disjointness of missing-edge sets between distinct part pairs of a partition. -/
theorem disjoint_missingBetween_of_disjoint {G : SimpleGraph V} [DecidableRel G.Adj]
    {A B C D : Finset V} (h : (Disjoint A C ∧ Disjoint A D) ∨ (Disjoint B C ∧ Disjoint B D) ∨
      (Disjoint A C ∧ Disjoint B C) ∨ (Disjoint A D ∧ Disjoint B D)) :
    Disjoint (missingBetween G A B) (missingBetween G C D) := by
  rw [Finset.disjoint_left]
  intro e he1 he2
  rcases mem_missingBetween_iff.mp he1 with ⟨_, a, ha, b, hb, rfl⟩
  rcases mem_missingBetween_iff.mp he2 with ⟨_, c, hc, d, hd, heq⟩
  rw [Sym2.eq_iff] at heq
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Finset.disjoint_left.mp h1 ha hc
    · exact Finset.disjoint_left.mp h2 ha hd
  · rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Finset.disjoint_left.mp h2 hb hd
    · exact Finset.disjoint_left.mp h1 hb hc
  · rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Finset.disjoint_left.mp h1 ha hc
    · exact Finset.disjoint_left.mp h2 hb hc
  · rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Finset.disjoint_left.mp h2 hb hd
    · exact Finset.disjoint_left.mp h1 ha hd

/-- Helper: disjointness of `missingOn G A` and `missingBetween G C D` when `A` is disjoint from
`C` or `D`. -/
theorem disjoint_missingOn_missingBetween {G : SimpleGraph V} [DecidableRel G.Adj]
    {A C D : Finset V} (h : Disjoint A C ∨ Disjoint A D) :
    Disjoint (missingOn G A) (missingBetween G C D) := by
  rw [Finset.disjoint_left]
  intro e he1 he2
  rcases mem_missingOn_iff.mp he1 with ⟨_, hA⟩
  rcases mem_missingBetween_iff.mp he2 with ⟨_, c, hc, d, hd, rfl⟩
  rcases h with hAC | hAD
  · exact Finset.disjoint_left.mp hAC (hA c (Sym2.mem_mk_left c d)) hc
  · exact Finset.disjoint_left.mp hAD (hA d (Sym2.mem_mk_right c d)) hd

/-- Tight version of `eq: M[B]` (L340–346) with `- 8 * ℓ * n`. -/
theorem eq_missing_B_tight [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {u₁ u₂ : V} {n ℓ : ℕ}
    (hV : Fintype.card V = 2 * n + 1) (hℓ : 1 ≤ ℓ) (hu_ne : u₁ ≠ u₂)
    (hdeg : G.degree u₁ = G.degree u₂) (hβ : n < G.degree u₁)
    (hfree : IsEqualDegreePathFree G (2 * ℓ + 1)) :
    let c := G.degree u₁ - n - adjInd G u₁ u₂
    ((c + n : ℕ) : ℝ) ^ 2 - (((#(B12 G u₁ u₂) + 1).choose 2 : ℕ) : ℝ) -
        8 * (ℓ : ℝ) * (n : ℝ) ≤
      (#(missingOn G (B G u₁ u₂ ∪ {u₁, u₂})) : ℝ) := by
  intro c
  obtain ⟨hb12, hb1_sum, _, _, _, _, _⟩ := eq_using_c hV hu_ne hdeg hβ
  have hcross := card_B_cross_edges_le hV hℓ hu_ne hdeg hβ hfree
  set M1 := missingBetween G (B1 G u₁ u₂) (B12 G u₁ u₂)
  set M2 := missingBetween G (B2 G u₁ u₂) (B12 G u₁ u₂)
  set M3 := missingOn G (B12 G u₁ u₂)
  set M4 := missingBetween G (B1 G u₁ u₂) (B2 G u₁ u₂)
  have hB1_sub : B1 G u₁ u₂ ⊆ B G u₁ u₂ ∪ {u₁, u₂} := fun x hx ↦
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hx))
  have hB2_sub : B2 G u₁ u₂ ⊆ B G u₁ u₂ ∪ {u₁, u₂} := fun x hx ↦
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hx))
  have hB12_sub : B12 G u₁ u₂ ⊆ B G u₁ u₂ ∪ {u₁, u₂} := fun x hx ↦
    Finset.mem_union_left _ (Finset.mem_union_right _ hx)
  have hd12 : Disjoint M1 M2 :=
    disjoint_missingBetween_of_disjoint (Or.inl ⟨B1_disjoint_B2 G u₁ u₂, B1_disjoint_B12 G u₁ u₂⟩)
  have hd13 : Disjoint M1 M3 :=
    (disjoint_missingOn_missingBetween (Or.inl (B1_disjoint_B12 G u₁ u₂).symm)).symm
  have hd23 : Disjoint M2 M3 :=
    (disjoint_missingOn_missingBetween (Or.inl (B2_disjoint_B12 G u₁ u₂).symm)).symm
  have hd14 : Disjoint M1 M4 :=
    disjoint_missingBetween_of_disjoint
      (Or.inr (Or.inl ⟨(B1_disjoint_B12 G u₁ u₂).symm, (B2_disjoint_B12 G u₁ u₂).symm⟩))
  have hd24 : Disjoint M2 M4 :=
    disjoint_missingBetween_of_disjoint
      (Or.inr (Or.inl ⟨(B1_disjoint_B12 G u₁ u₂).symm, (B2_disjoint_B12 G u₁ u₂).symm⟩))
  have hd34 : Disjoint M3 M4 :=
    disjoint_missingOn_missingBetween (Or.inl (B1_disjoint_B12 G u₁ u₂).symm)
  have hsub : M1 ∪ M2 ∪ M3 ∪ M4 ⊆ missingOn G (B G u₁ u₂ ∪ {u₁, u₂}) := by
    refine Finset.union_subset (Finset.union_subset (Finset.union_subset ?_ ?_) ?_) ?_
    · exact missingBetween_subset_missingOn G hB1_sub hB12_sub
    · exact missingBetween_subset_missingOn G hB2_sub hB12_sub
    · exact missingOn_subset_missingOn G hB12_sub
    · exact missingBetween_subset_missingOn G hB1_sub hB2_sub
  have hcard_union : #M1 + #M2 + #M3 + #M4 ≤ #(missingOn G (B G u₁ u₂ ∪ {u₁, u₂})) := by
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr ⟨hd14, hd24⟩, hd34⟩),
      Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩),
      Finset.card_union_of_disjoint hd12] at hle
    exact hle
  have e1 := card_bipartiteEdgeFinset_add_card_missingBetween G (B1_disjoint_B12 G u₁ u₂)
  have e2 := card_bipartiteEdgeFinset_add_card_missingBetween G (B2_disjoint_B12 G u₁ u₂)
  have e3 := card_inducedEdgeFinset_add_card_missingOn G (B12 G u₁ u₂)
  have e4 := card_bipartiteEdgeFinset_add_card_missingBetween G (B1_disjoint_B2 G u₁ u₂)
  dsimp only [M1, M2, M3, M4] at hcard_union
  have htot_nat : #(B1 G u₁ u₂) * #(B12 G u₁ u₂) + #(B2 G u₁ u₂) * #(B12 G u₁ u₂) +
      (#(B12 G u₁ u₂)).choose 2 + #(B1 G u₁ u₂) * #(B2 G u₁ u₂) ≤
      #(missingOn G (B G u₁ u₂ ∪ {u₁, u₂})) + 8 * ℓ * n := by omega
  have hch_id : 2 * (#(B12 G u₁ u₂)).choose 2 + 2 * (#(B12 G u₁ u₂) + 1).choose 2 =
      2 * (#(B12 G u₁ u₂) * #(B12 G u₁ u₂)) := by
    have h1 : 2 * (#(B12 G u₁ u₂)).choose 2 = #(B12 G u₁ u₂) * (#(B12 G u₁ u₂) - 1) := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd]
    have h2 : 2 * (#(B12 G u₁ u₂) + 1).choose 2 = (#(B12 G u₁ u₂) + 1) * #(B12 G u₁ u₂) := by
      rw [Nat.choose_two_right, Nat.add_sub_cancel, Nat.mul_comm (#(B12 G u₁ u₂) + 1),
        Nat.mul_div_cancel' (Nat.even_mul_succ_self _).two_dvd, mul_comm]
    rw [h1, h2]
    set k := #(B12 G u₁ u₂)
    cases k with
    | zero => simp
    | succ m =>
      rw [Nat.succ_sub_one]
      ring
  have hnat_final : (c + n) ^ 2 ≤ #(missingOn G (B G u₁ u₂ ∪ {u₁, u₂})) +
      (#(B12 G u₁ u₂) + 1).choose 2 + 8 * ℓ * n := by
    have hmul : 2 * (c + n) ^ 2 =
        2 * (#(B1 G u₁ u₂) * #(B12 G u₁ u₂) + #(B2 G u₁ u₂) * #(B12 G u₁ u₂) +
          (#(B12 G u₁ u₂)).choose 2 + #(B1 G u₁ u₂) * #(B2 G u₁ u₂)) +
        2 * (#(B12 G u₁ u₂) + 1).choose 2 := by
      have hcn : c + n = #(B1 G u₁ u₂) + #(B12 G u₁ u₂) := by omega
      rw [hcn, ← hb12]
      have hring : 2 * (#(B1 G u₁ u₂) + #(B12 G u₁ u₂)) ^ 2 =
          2 * (#(B1 G u₁ u₂) * #(B12 G u₁ u₂) + #(B1 G u₁ u₂) * #(B12 G u₁ u₂) +
            #(B1 G u₁ u₂) * #(B1 G u₁ u₂)) + 2 * (#(B12 G u₁ u₂) * #(B12 G u₁ u₂)) := by ring
      linarith
    linarith
  have hcast : (((c + n) ^ 2 : ℕ) : ℝ) ≤
      ((#(missingOn G (B G u₁ u₂ ∪ {u₁, u₂})) + (#(B12 G u₁ u₂) + 1).choose 2 +
        8 * ℓ * n : ℕ) : ℝ) := by exact_mod_cast hnat_final
  push_cast at hcast
  have hcn_cast : ((c + n : ℕ) : ℝ) ^ 2 = ((c : ℝ) + (n : ℝ)) ^ 2 := by push_cast; rfl
  rw [hcn_cast]
  linarith

/-- Equation `eq: M[B]` (L340–346):
`|\mathcal{M}[B \cup \{u_1, u_2\}]| \ge (c + n)^2 - \binom{b_{12}+1}{2} - 24\ell n`. -/
theorem eq_missing_B [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {u₁ u₂ : V} {n ℓ : ℕ}
    (hV : Fintype.card V = 2 * n + 1) (hℓ : 1 ≤ ℓ) (hu_ne : u₁ ≠ u₂)
    (hdeg : G.degree u₁ = G.degree u₂) (hβ : n < G.degree u₁)
    (hfree : IsEqualDegreePathFree G (2 * ℓ + 1)) :
    let c := G.degree u₁ - n - adjInd G u₁ u₂
    ((c + n : ℕ) : ℝ) ^ 2 - (((#(B12 G u₁ u₂) + 1).choose 2 : ℕ) : ℝ) -
        24 * (ℓ : ℝ) * (n : ℝ) ≤
      (#(missingOn G (B G u₁ u₂ ∪ {u₁, u₂})) : ℝ) := by
  have h := eq_missing_B_tight hV hℓ hu_ne hdeg hβ hfree
  have hnn : (0 : ℝ) ≤ (ℓ : ℝ) * (n : ℝ) := by positivity
  linarith

/-- Algebraic inequality comparing `(d - γ) * b₁₂` and the RHS of `eq: M[B12,D]`, used both for
`eq: M[B12,D]` and for Claims 3.5–3.6 (`L511–524`). -/
theorem eq_missing_B12_D_alg {b12 d c γ n : ℕ}
    (hb12 : b12 = d + 2 * c + 1) (hb12_le : b12 ≤ n + c) (hγ : γ ≤ d) :
    (((b12 + 1).choose 2 : ℕ) : ℝ) - ((γ.choose 2 : ℕ) : ℝ) -
        2 * (n : ℝ) * (c : ℝ) - 2 * (n : ℝ) ≤
      (b12 : ℝ) * ((d : ℝ) - (γ : ℝ)) -
        ((d : ℝ) - (γ : ℝ)) * ((d : ℝ) - (γ : ℝ) + 1) / 2 := by
  have hch1 : (2 * ((b12 + 1).choose 2 : ℕ) : ℝ) = (b12 : ℝ) * ((b12 : ℝ) + 1) := by
    have hnat : 2 * (b12 + 1).choose 2 = (b12 + 1) * b12 := by
      rw [Nat.choose_two_right, Nat.add_sub_cancel, Nat.mul_comm (b12 + 1),
        Nat.mul_div_cancel' (Nat.even_mul_succ_self _).two_dvd, mul_comm]
    have hcast : ((2 * (b12 + 1).choose 2 : ℕ) : ℝ) = (((b12 + 1) * b12 : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast at hcast; linarith
  have hch2 : (2 * (γ.choose 2 : ℕ) : ℝ) = (γ : ℝ) * ((γ : ℝ) - 1) := by
    have hnat : 2 * γ.choose 2 = γ * (γ - 1) := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd]
    by_cases h0 : γ = 0
    · simp [h0]
    · have h1 : 1 ≤ γ := Nat.pos_of_ne_zero h0
      have hcast : ((2 * γ.choose 2 : ℕ) : ℝ) = ((γ * (γ - 1) : ℕ) : ℝ) := by
        exact_mod_cast hnat
      push_cast [Nat.cast_sub h1] at hcast
      exact hcast
  have hb12' : (b12 : ℝ) = (d : ℝ) + 2 * (c : ℝ) + 1 := by exact_mod_cast hb12
  have hb12_le' : (b12 : ℝ) ≤ (n : ℝ) + (c : ℝ) := by exact_mod_cast hb12_le
  have hγ' : (γ : ℝ) ≤ (d : ℝ) := by exact_mod_cast hγ
  have hc0 : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
  nlinarith

/-- Refined intermediate version of `eq: M[Y]` (L359–365) retaining `y₁₂`:
`γ ^ 2 - y₁₂ ^ 2 / 2 - y₁₂ / 2 - 8 ℓ n ≤ |M[Y]|`. -/
theorem eq_missing_Y_refined [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {u₁ u₂ v₁ v₂ : V} {n ℓ γ : ℕ}
    (hV : Fintype.card V = 2 * n + 1) (hℓ : 3 ≤ ℓ)
    (hu_ne : u₁ ≠ u₂) (hdeg : G.degree u₁ = G.degree u₂) (hβ : n < G.degree u₁)
    (hfree : IsEqualDegreePathFree G (2 * ℓ + 1))
    (hv₁ : v₁ ∈ B12 G u₁ u₂) (hv₂ : v₂ ∈ B12 G u₁ u₂) (hv12 : v₁ ≠ v₂)
    (hd₁ : degOn G (D G u₁ u₂) v₁ = γ) (hd₂ : degOn G (D G u₁ u₂) v₂ = γ) :
    (γ : ℝ) ^ 2 - (#(Y12 G u₁ u₂ v₁ v₂) : ℝ) ^ 2 / 2 - (#(Y12 G u₁ u₂ v₁ v₂) : ℝ) / 2 -
        8 * (ℓ : ℝ) * (n : ℝ) ≤
      (#(missingOn G (Y G u₁ u₂ v₁ v₂)) : ℝ) := by
  rw [isEqualDegreePathFree_def] at hfree
  obtain ⟨_, _, _, _, _, hb1D, _⟩ := eq_using_c hV hu_ne hdeg hβ
  obtain ⟨hdY1, hdY2, hdY12, hcY1, hcY2, hcY, hYsub⟩ := Y_card_eq hd₁ hd₂
  have hno_path : ∀ {a b : V} (q : G.Walk a b), q.IsPath → q.length = 2 * ℓ - 3 →
      (∀ z ∈ q.support, z ∈ D G u₁ u₂) → G.Adj v₁ a → G.Adj b v₂ → False := by
    intro a b q hq hqlen hqD hva hbv
    have hv_not : ∀ v ∈ B12 G u₁ u₂, v ∉ q.support := fun v hv hm ↦
      Finset.disjoint_left.mp (B_disjoint_D G u₁ u₂)
        (by dsimp only [B]; exact Finset.mem_union_right _ hv) (hqD v hm)
    obtain ⟨q1, hq1, hq1len, hq1s⟩ :=
      extend_path_both_ends q hq hva hbv hv12 (hv_not v₁ hv₁) (hv_not v₂ hv₂)
    have hu1_not : u₁ ∉ q1.support := fun h ↦ by
      rcases hq1s u₁ h with rfl | rfl | hm
      · exact (mem_B12_iff.mp hv₁).1.ne rfl
      · exact (mem_B12_iff.mp hv₂).1.ne rfl
      · exact (mem_D_iff.mp (hqD u₁ hm)).1 rfl
    have hu2_not : u₂ ∉ q1.support := fun h ↦ by
      rcases hq1s u₂ h with rfl | rfl | hm
      · exact (mem_B12_iff.mp hv₁).2.ne rfl
      · exact (mem_B12_iff.mp hv₂).2.ne rfl
      · exact (mem_D_iff.mp (hqD u₂ hm)).2.1 rfl
    obtain ⟨q2, hq2, hq2len, _⟩ := extend_path_both_ends q1 hq1 (mem_B12_iff.mp hv₁).1
      (mem_B12_iff.mp hv₂).2.symm hu_ne hu1_not hu2_not
    exact hfree hu_ne hdeg q2 hq2 (by omega)
  have hodd : Odd (2 * ℓ - 3) := ⟨ℓ - 2, by omega⟩
  have hk1 : 1 ≤ 2 * ℓ - 3 := by omega
  have hf12 : (G.induce (Y12 G u₁ u₂ v₁ v₂ : Set V)).IsPathGraphFree (2 * ℓ - 3) := by
    rw [SimpleGraph.isPathGraphFree_iff_not_exists_isPath_length_eq]
    rintro ⟨a, b, p, hp, hlen⟩
    obtain ⟨q, hq, hqlen, hqsupp⟩ := exists_walk_in_graph_of_induce_walk p hp
    exact hno_path q hq (hqlen.trans hlen)
      (fun z hz ↦ (mem_Y12_iff.mp (hqsupp z hz)).2.2)
      (mem_Y12_iff.mp a.2).1 (mem_Y12_iff.mp b.2).2.1.symm
  have hbip_free : ∀ {S T : Finset V}, Disjoint S T →
      (∀ s ∈ S, s ∈ D G u₁ u₂ ∧ G.Adj v₁ s) → (∀ t ∈ T, t ∈ D G u₁ u₂ ∧ G.Adj v₂ t) →
      (bipartiteGraph G S T).IsPathGraphFree (2 * ℓ - 3) := by
    intro S T hdisj hS hT
    rw [SimpleGraph.isPathGraphFree_iff_not_exists_isPath_length_eq]
    rintro ⟨a, b, p, hp, hlen⟩
    obtain ⟨q, hq, hqlen, hqsupp, hpar⟩ :=
      exists_walk_in_graph_of_bipartite_walk p hp hdisj (hlen ▸ hodd)
    have hqD : ∀ z ∈ q.support, z ∈ D G u₁ u₂ := fun z hz ↦ by
      rcases Finset.mem_union.mp (hqsupp z hz) with hs | ht
      · exact (hS z hs).1
      · exact (hT z ht).1
    rcases hpar with ⟨haS, hbT⟩ | ⟨haT, hbS⟩
    · exact hno_path q hq (hqlen.trans hlen) hqD (hS a.1 haS).2 (hT b.1 hbT).2.symm
    · exact hno_path q.reverse hq.reverse (by simp [hqlen, hlen])
        (fun z hz ↦ hqD z (by simpa [SimpleGraph.Walk.support_reverse] using hz))
        (hS b.1 hbS).2 (hT a.1 haT).2.symm
  have hf1_12 := hbip_free hdY1 (fun s hs ↦ ⟨(mem_Y1_iff.mp hs).2.1, (mem_Y1_iff.mp hs).1⟩)
    (fun t ht ↦ ⟨(mem_Y12_iff.mp ht).2.2, (mem_Y12_iff.mp ht).2.1⟩)
  have hf2_12 : (bipartiteGraph G (Y2 G u₁ u₂ v₁ v₂) (Y12 G u₁ u₂ v₁ v₂)).IsPathGraphFree
      (2 * ℓ - 3) := by
    rw [SimpleGraph.isPathGraphFree_iff_not_exists_isPath_length_eq]
    rintro ⟨a, b, p, hp, hlen⟩
    obtain ⟨q, hq, hqlen, hqsupp, hpar⟩ :=
      exists_walk_in_graph_of_bipartite_walk p hp hdY2 (hlen ▸ hodd)
    have hqD : ∀ z ∈ q.support, z ∈ D G u₁ u₂ := fun z hz ↦ by
      rcases Finset.mem_union.mp (hqsupp z hz) with h2 | h12
      · exact (mem_Y2_iff.mp h2).2.1
      · exact (mem_Y12_iff.mp h12).2.2
    rcases hpar with ⟨ha2, hb12⟩ | ⟨ha12, hb2⟩
    · exact hno_path q.reverse hq.reverse (by simp [hqlen, hlen])
        (fun z hz ↦ hqD z (by simpa [SimpleGraph.Walk.support_reverse] using hz))
        (mem_Y12_iff.mp hb12).1 (mem_Y2_iff.mp ha2).1.symm
    · exact hno_path q hq (hqlen.trans hlen) hqD
        (mem_Y12_iff.mp ha12).1 (mem_Y2_iff.mp hb2).1.symm
  have hf1_2 := hbip_free hdY12 (fun s hs ↦ ⟨(mem_Y1_iff.mp hs).2.1, (mem_Y1_iff.mp hs).1⟩)
    (fun t ht ↦ ⟨(mem_Y2_iff.mp ht).2.1, (mem_Y2_iff.mp ht).1⟩)
  have e1 := two_mul_card_inducedEdgeFinset_le_of_isPathGraphFree G hk1 hf12
  have e2 := two_mul_card_bipartiteEdgeFinset_le_of_isPathGraphFree G hdY1 hk1 hf1_12
  have e3 := two_mul_card_bipartiteEdgeFinset_le_of_isPathGraphFree G hdY2 hk1 hf2_12
  have e4 := two_mul_card_bipartiteEdgeFinset_le_of_isPathGraphFree G hdY12 hk1 hf1_2
  have hY_le_n : #(Y G u₁ u₂ v₁ v₂) ≤ n := le_trans (Finset.card_le_card hYsub) (by omega)
  have hedges : #(inducedEdgeFinset G (Y12 G u₁ u₂ v₁ v₂)) +
      #(bipartiteEdgeFinset G (Y1 G u₁ u₂ v₁ v₂) (Y12 G u₁ u₂ v₁ v₂)) +
      #(bipartiteEdgeFinset G (Y2 G u₁ u₂ v₁ v₂) (Y12 G u₁ u₂ v₁ v₂)) +
      #(bipartiteEdgeFinset G (Y1 G u₁ u₂ v₁ v₂) (Y2 G u₁ u₂ v₁ v₂)) ≤ 8 * ℓ * n := by
    have hsum_v : #(Y12 G u₁ u₂ v₁ v₂) + (#(Y1 G u₁ u₂ v₁ v₂) + #(Y12 G u₁ u₂ v₁ v₂)) +
        (#(Y2 G u₁ u₂ v₁ v₂) + #(Y12 G u₁ u₂ v₁ v₂)) +
        (#(Y1 G u₁ u₂ v₁ v₂) + #(Y2 G u₁ u₂ v₁ v₂)) ≤ 4 * n := by omega
    have hmul1 : (2 * ℓ - 3 - 1) * (#(Y12 G u₁ u₂ v₁ v₂) +
        (#(Y1 G u₁ u₂ v₁ v₂) + #(Y12 G u₁ u₂ v₁ v₂)) +
        (#(Y2 G u₁ u₂ v₁ v₂) + #(Y12 G u₁ u₂ v₁ v₂)) +
        (#(Y1 G u₁ u₂ v₁ v₂) + #(Y2 G u₁ u₂ v₁ v₂))) ≤ (2 * ℓ) * (4 * n) :=
      Nat.mul_le_mul (by omega) hsum_v
    have hdist : (2 * ℓ - 3 - 1) * #(Y12 G u₁ u₂ v₁ v₂) +
        (2 * ℓ - 3 - 1) * (#(Y1 G u₁ u₂ v₁ v₂) + #(Y12 G u₁ u₂ v₁ v₂)) +
        (2 * ℓ - 3 - 1) * (#(Y2 G u₁ u₂ v₁ v₂) + #(Y12 G u₁ u₂ v₁ v₂)) +
        (2 * ℓ - 3 - 1) * (#(Y1 G u₁ u₂ v₁ v₂) + #(Y2 G u₁ u₂ v₁ v₂)) =
        (2 * ℓ - 3 - 1) * (#(Y12 G u₁ u₂ v₁ v₂) +
          (#(Y1 G u₁ u₂ v₁ v₂) + #(Y12 G u₁ u₂ v₁ v₂)) +
          (#(Y2 G u₁ u₂ v₁ v₂) + #(Y12 G u₁ u₂ v₁ v₂)) +
          (#(Y1 G u₁ u₂ v₁ v₂) + #(Y2 G u₁ u₂ v₁ v₂))) := by ring
    have h2 : 2 * (#(inducedEdgeFinset G (Y12 G u₁ u₂ v₁ v₂)) +
        #(bipartiteEdgeFinset G (Y1 G u₁ u₂ v₁ v₂) (Y12 G u₁ u₂ v₁ v₂)) +
        #(bipartiteEdgeFinset G (Y2 G u₁ u₂ v₁ v₂) (Y12 G u₁ u₂ v₁ v₂)) +
        #(bipartiteEdgeFinset G (Y1 G u₁ u₂ v₁ v₂) (Y2 G u₁ u₂ v₁ v₂))) ≤ 2 * (8 * ℓ * n) := by
      have hr : (2 * ℓ) * (4 * n) = 8 * ℓ * n := by ring
      omega
    omega
  set M1 := missingBetween G (Y1 G u₁ u₂ v₁ v₂) (Y12 G u₁ u₂ v₁ v₂)
  set M2 := missingBetween G (Y2 G u₁ u₂ v₁ v₂) (Y12 G u₁ u₂ v₁ v₂)
  set M3 := missingOn G (Y12 G u₁ u₂ v₁ v₂)
  set M4 := missingBetween G (Y1 G u₁ u₂ v₁ v₂) (Y2 G u₁ u₂ v₁ v₂)
  have hY1_sub : Y1 G u₁ u₂ v₁ v₂ ⊆ Y G u₁ u₂ v₁ v₂ :=
    Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left
  have hY2_sub : Y2 G u₁ u₂ v₁ v₂ ⊆ Y G u₁ u₂ v₁ v₂ :=
    Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left
  have hY12_sub : Y12 G u₁ u₂ v₁ v₂ ⊆ Y G u₁ u₂ v₁ v₂ := Finset.subset_union_right
  have hd12 : Disjoint M1 M2 :=
    disjoint_missingBetween_of_disjoint (Or.inl ⟨hdY12, hdY1⟩)
  have hd13 : Disjoint M1 M3 := (disjoint_missingOn_missingBetween (Or.inl hdY1.symm)).symm
  have hd23 : Disjoint M2 M3 := (disjoint_missingOn_missingBetween (Or.inl hdY2.symm)).symm
  have hd14 : Disjoint M1 M4 :=
    disjoint_missingBetween_of_disjoint (Or.inr (Or.inl ⟨hdY1.symm, hdY2.symm⟩))
  have hd24 : Disjoint M2 M4 :=
    disjoint_missingBetween_of_disjoint (Or.inr (Or.inl ⟨hdY1.symm, hdY2.symm⟩))
  have hd34 : Disjoint M3 M4 := disjoint_missingOn_missingBetween (Or.inl hdY1.symm)
  have hsub : M1 ∪ M2 ∪ M3 ∪ M4 ⊆ missingOn G (Y G u₁ u₂ v₁ v₂) :=
    Finset.union_subset (Finset.union_subset (Finset.union_subset
      (missingBetween_subset_missingOn G hY1_sub hY12_sub)
      (missingBetween_subset_missingOn G hY2_sub hY12_sub))
      (missingOn_subset_missingOn G hY12_sub))
      (missingBetween_subset_missingOn G hY1_sub hY2_sub)
  have hcard_u : #M1 + #M2 + #M3 + #M4 ≤ #(missingOn G (Y G u₁ u₂ v₁ v₂)) := by
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr ⟨hd14, hd24⟩, hd34⟩),
      Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩),
      Finset.card_union_of_disjoint hd12] at hle
    exact hle
  have c1 := card_bipartiteEdgeFinset_add_card_missingBetween G hdY1
  have c2 := card_bipartiteEdgeFinset_add_card_missingBetween G hdY2
  have c3 := card_inducedEdgeFinset_add_card_missingOn G (Y12 G u₁ u₂ v₁ v₂)
  have c4 := card_bipartiteEdgeFinset_add_card_missingBetween G hdY12
  dsimp only [M1, M2, M3, M4] at hcard_u
  have htot_nat : #(Y1 G u₁ u₂ v₁ v₂) * #(Y12 G u₁ u₂ v₁ v₂) +
      #(Y2 G u₁ u₂ v₁ v₂) * #(Y12 G u₁ u₂ v₁ v₂) + (#(Y12 G u₁ u₂ v₁ v₂)).choose 2 +
      #(Y1 G u₁ u₂ v₁ v₂) * #(Y2 G u₁ u₂ v₁ v₂) ≤
      #(missingOn G (Y G u₁ u₂ v₁ v₂)) + 8 * ℓ * n := by omega
  have hch_id : 2 * (#(Y12 G u₁ u₂ v₁ v₂)).choose 2 + (#(Y12 G u₁ u₂ v₁ v₂)) ^ 2 +
      #(Y12 G u₁ u₂ v₁ v₂) = 2 * (#(Y12 G u₁ u₂ v₁ v₂) * #(Y12 G u₁ u₂ v₁ v₂)) := by
    have hnat : 2 * (#(Y12 G u₁ u₂ v₁ v₂)).choose 2 =
        #(Y12 G u₁ u₂ v₁ v₂) * (#(Y12 G u₁ u₂ v₁ v₂) - 1) := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd]
    rw [hnat]
    cases #(Y12 G u₁ u₂ v₁ v₂) with
    | zero => simp
    | succ m =>
      rw [Nat.succ_sub_one]
      ring
  have hnat_sq : 2 * γ ^ 2 ≤ 2 * #(missingOn G (Y G u₁ u₂ v₁ v₂)) +
      #(Y12 G u₁ u₂ v₁ v₂) ^ 2 + #(Y12 G u₁ u₂ v₁ v₂) + 16 * ℓ * n := by
    have h2γ : 2 * γ ^ 2 =
        2 * (#(Y1 G u₁ u₂ v₁ v₂) * #(Y12 G u₁ u₂ v₁ v₂) +
          #(Y2 G u₁ u₂ v₁ v₂) * #(Y12 G u₁ u₂ v₁ v₂) +
          #(Y1 G u₁ u₂ v₁ v₂) * #(Y2 G u₁ u₂ v₁ v₂)) +
        2 * (#(Y12 G u₁ u₂ v₁ v₂) * #(Y12 G u₁ u₂ v₁ v₂)) := by
      have hsub1 : γ = #(Y1 G u₁ u₂ v₁ v₂) + #(Y12 G u₁ u₂ v₁ v₂) := by omega
      have hsub2 : #(Y1 G u₁ u₂ v₁ v₂) = #(Y2 G u₁ u₂ v₁ v₂) := by omega
      rw [hsub1, ← hsub2]
      ring
    have hmul : 2 * (8 * ℓ * n) = 16 * ℓ * n := by ring
    linarith
  have hcast : ((2 * γ ^ 2 : ℕ) : ℝ) ≤
      ((2 * #(missingOn G (Y G u₁ u₂ v₁ v₂)) + #(Y12 G u₁ u₂ v₁ v₂) ^ 2 +
        #(Y12 G u₁ u₂ v₁ v₂) + 16 * ℓ * n : ℕ) : ℝ) := by exact_mod_cast hnat_sq
  push_cast at hcast
  linarith

/-- Equation `eq: M[Y]` (L359–365):
`|\mathcal{M}[D]| \ge |\mathcal{M}[Y]| \ge \binom{\gamma}{2} - 8\ell n`. -/
theorem eq_missing_Y [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {u₁ u₂ v₁ v₂ : V} {n ℓ γ : ℕ}
    (hV : Fintype.card V = 2 * n + 1) (hℓ : 3 ≤ ℓ)
    (hu_ne : u₁ ≠ u₂) (hdeg : G.degree u₁ = G.degree u₂) (hβ : n < G.degree u₁)
    (hfree : IsEqualDegreePathFree G (2 * ℓ + 1))
    (hv₁ : v₁ ∈ B12 G u₁ u₂) (hv₂ : v₂ ∈ B12 G u₁ u₂) (hv12 : v₁ ≠ v₂)
    (hd₁ : degOn G (D G u₁ u₂) v₁ = γ) (hd₂ : degOn G (D G u₁ u₂) v₂ = γ) :
    ((γ.choose 2 : ℕ) : ℝ) - 8 * (ℓ : ℝ) * (n : ℝ) ≤ (#(missingOn G (Y G u₁ u₂ v₁ v₂)) : ℝ) ∧
      (#(missingOn G (Y G u₁ u₂ v₁ v₂)) : ℝ) ≤ (#(missingOn G (D G u₁ u₂)) : ℝ) := by
  have href := eq_missing_Y_refined hV hℓ hu_ne hdeg hβ hfree hv₁ hv₂ hv12 hd₁ hd₂
  obtain ⟨_, _, _, hcY1, _, _, hYsub⟩ := Y_card_eq hd₁ hd₂
  have hy12_le : (#(Y12 G u₁ u₂ v₁ v₂) : ℝ) ≤ (γ : ℝ) := by
    exact_mod_cast (show #(Y12 G u₁ u₂ v₁ v₂) ≤ γ by omega)
  have hch : (2 * (γ.choose 2 : ℕ) : ℝ) = (γ : ℝ) * ((γ : ℝ) - 1) := by
    have hnat : 2 * γ.choose 2 = γ * (γ - 1) := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd]
    by_cases h0 : γ = 0
    · simp [h0]
    · have h1 : 1 ≤ γ := Nat.pos_of_ne_zero h0
      have hc : ((2 * γ.choose 2 : ℕ) : ℝ) = ((γ * (γ - 1) : ℕ) : ℝ) := by exact_mod_cast hnat
      push_cast [Nat.cast_sub h1] at hc
      exact hc
  refine ⟨by nlinarith [Nat.cast_nonneg (α := ℝ) #(Y12 G u₁ u₂ v₁ v₂)], ?_⟩
  exact_mod_cast Finset.card_le_card (missingOn_subset_missingOn G hYsub)

end MissingEdgeBounds

end Papers.arxiv_2605_03825
