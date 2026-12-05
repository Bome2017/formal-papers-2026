module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milan Bašić, "Trees with maximum
   $\sigma$-irregularity under a prescribed maximum degree 6", arXiv:2602.01262,
   https://arxiv.org/abs/2602.01262. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.MPolynomial.EdgeDegree
public import PaperLib.Combinatorics.TopologicalIndex.DegreePair
public import PaperLib.Combinatorics.TopologicalIndex.Irregularity
public import PaperLib.Combinatorics.TopologicalIndex.VertexFunction
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# Preliminaries, Penalty Table, and Handshake System for $\Delta = 6$ Trees

This module formalizes the preliminary definitions and handshake identities of Section 2 of
Milan Bašić, *Trees with maximum $\sigma$-irregularity under a prescribed
maximum degree 6* (`arXiv:2602.01262`).

On the canonical `Mathlib` carrier `SimpleGraph V` and `PaperLib` invariants
`SimpleGraph.sigmaIrregularity`, `SimpleGraph.degreeCount`, and `SimpleGraph.edgeDegreeCount`, we
define the $\Delta = 6$ penalty set $S$, the elimination coefficients $\alpha_{i,j}$ and
$\beta_{i,j}$, the penalty weights $F(i, j)$ (Table 1), the penalty functional $P(T)$, and the
class $\mathcal{T}_n^{(6)}$ of $n$-vertex trees of maximum degree $6$ (`IsMaxDegSixTree`), and we
establish the vertex-sum, degree-sum, and per-degree handshake identities (2)–(9).

## Main declarations

* `Papers.arxiv_2602_01262.sigmaCoeff`, `Papers.arxiv_2602_01262.penaltyPairs`,
  `Papers.arxiv_2602_01262.alphaCoeff`, `Papers.arxiv_2602_01262.betaCoeff`,
  `Papers.arxiv_2602_01262.penaltyCoeff`, `Papers.arxiv_2602_01262.penalty`: the edge-type set
  $S$, elimination weights, penalty table $F(i, j)$ (Table 1), and penalty functional $P(G)$.
* `Papers.arxiv_2602_01262.IsMaxDegSixTree`: predicate characterizing trees with maximum degree
  $\Delta(T) = 6$, together with order bound $n \ge 7$, vanished $(1, 1)$-multiplicity, and
  handshake equations (`sum_degreeCount_eq`, `sum_mul_degreeCount_eq`, `handshake_deg_one` through
  `handshake_deg_six`).

## Source correspondence

* Definition 2.1: `SimpleGraph.sigmaIrregularity`,
  `sigmaIrregularity_eq_natCast`, `sigmaIrregularity_eq_ratCast_sum_edgeDegreeCount`.
* Equations `\label{eq:tree-sum-ni}`–`\label{eq:tree-ni-6}`: `IsMaxDegSixTree.sum_degreeCount_eq`,
  `IsMaxDegSixTree.sum_mul_degreeCount_eq`, `IsMaxDegSixTree.handshake_deg_one` through
  `IsMaxDegSixTree.handshake_deg_six`.
* Table 1: `penaltyCoeff`, `penaltyCoeff_values`,
  `four_le_penaltyCoeff_of_mem_penaltyPairs`.

## Formalization Notes

None in Section 2 preliminaries.
-/

public section

open scoped Finset
open SimpleGraph

namespace Papers.arxiv_2602_01262

/-! ### 1. Penalty Set $S$, Elimination Weights, and Table 1 ($F(i, j)$) -/

/-- Squared degree difference $\sigma_{i,j} = (i - j)^2$ in $\mathbb{Q}$. -/
def sigmaCoeff (i j : ℕ) : ℚ := ((i : ℚ) - (j : ℚ)) ^ 2

theorem sigmaCoeff_def (i j : ℕ) : sigmaCoeff i j = ((i : ℚ) - (j : ℚ)) ^ 2 := by rfl

@[simp]
theorem sigmaCoeff_apply (i j : ℕ) : sigmaCoeff i j = ((i : ℚ) - (j : ℚ)) ^ 2 := by rfl

/-- The set $S = \{(i, j) : 1 \le i \le j \le 6,\ (i, j) \notin \{(1, 6), (2, 6)\}\}$ of non-zero
penalty edge types for $\Delta = 6$. -/
def penaltyPairs : Finset (ℕ × ℕ) :=
  (((Finset.Icc 1 6 ×ˢ Finset.Icc 1 6).filter fun p ↦ p.1 ≤ p.2).erase (1, 6)).erase (2, 6)

theorem penaltyPairs_def :
    penaltyPairs =
      (((Finset.Icc 1 6 ×ˢ Finset.Icc 1 6).filter fun p ↦ p.1 ≤ p.2).erase (1, 6)).erase (2, 6) :=
  by rfl

@[simp]
theorem mem_penaltyPairs {p : ℕ × ℕ} :
    p ∈ penaltyPairs ↔
      1 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 6 ∧ p ≠ (1, 6) ∧ p ≠ (2, 6) := by
  rcases p with ⟨i, j⟩
  simp only [penaltyPairs, Finset.mem_erase, ne_eq, Finset.mem_filter, Finset.mem_product,
    Finset.mem_Icc, Prod.mk.injEq]
  omega

/-- Explicit enumeration of all $19$ pairs in $S$ (`penaltyPairs`). -/
theorem penaltyPairs_eq_insert :
    penaltyPairs =
      {(1, 1), (1, 2), (1, 3), (1, 4), (1, 5),
       (2, 2), (2, 3), (2, 4), (2, 5),
       (3, 3), (3, 4), (3, 5), (3, 6),
       (4, 4), (4, 5), (4, 6),
       (5, 5), (5, 6),
       (6, 6)} := by
  decide

/-- Coefficient $\alpha_{i,j}$ of $m_{i,j}$ in the elimination formula for $m_{1,6}$. -/
def alphaCoeff (i j : ℕ) : ℚ :=
  4 / 3 - 2 * (1 / (i : ℚ) + 1 / (j : ℚ))

theorem alphaCoeff_def (i j : ℕ) :
    alphaCoeff i j = 4 / 3 - 2 * (1 / (i : ℚ) + 1 / (j : ℚ)) := by rfl

/-- Coefficient $\beta_{i,j}$ of $m_{i,j}$ in the elimination formula for $m_{2,6}$. -/
def betaCoeff (i j : ℕ) : ℚ :=
  2 * (1 / (i : ℚ) + 1 / (j : ℚ)) - 7 / 3

theorem betaCoeff_def (i j : ℕ) :
    betaCoeff i j = 2 * (1 / (i : ℚ) + 1 / (j : ℚ)) - 7 / 3 := by rfl

/-- Penalty weight $F(i, j) = -\alpha_{i,j}\sigma_{1,6} - \beta_{i,j}\sigma_{2,6} - \sigma_{i,j}$
for edge type $(i, j)$ in $\Delta = 6$ trees (lines 308–327 and Table 1). -/
def penaltyCoeff (i j : ℕ) : ℚ :=
  -alphaCoeff i j * sigmaCoeff 1 6 - betaCoeff i j * sigmaCoeff 2 6 - sigmaCoeff i j

theorem penaltyCoeff_def (i j : ℕ) :
    penaltyCoeff i j =
      -alphaCoeff i j * sigmaCoeff 1 6 - betaCoeff i j * sigmaCoeff 2 6 - sigmaCoeff i j := by
  rfl

/-- Exact values of $F(i, j)$ for all $19$ pairs $(i, j) \in S$ matching Table 1 and vanishing
at $(1, 6)$ and $(2, 6)$. -/
theorem penaltyCoeff_values :
    penaltyCoeff 1 1 = 40 ∧
    penaltyCoeff 1 2 = 30 ∧
    penaltyCoeff 1 3 = 24 ∧
    penaltyCoeff 1 4 = 35 / 2 ∧
    penaltyCoeff 1 5 = 48 / 5 ∧
    penaltyCoeff 1 6 = 0 ∧
    penaltyCoeff 2 2 = 22 ∧
    penaltyCoeff 2 3 = 18 ∧
    penaltyCoeff 2 4 = 27 / 2 ∧
    penaltyCoeff 2 5 = 38 / 5 ∧
    penaltyCoeff 2 6 = 0 ∧
    penaltyCoeff 3 3 = 16 ∧
    penaltyCoeff 3 4 = 27 / 2 ∧
    penaltyCoeff 3 5 = 48 / 5 ∧
    penaltyCoeff 3 6 = 4 ∧
    penaltyCoeff 4 4 = 13 ∧
    penaltyCoeff 4 5 = 111 / 10 ∧
    penaltyCoeff 4 6 = 15 / 2 ∧
    penaltyCoeff 5 5 = 56 / 5 ∧
    penaltyCoeff 5 6 = 48 / 5 ∧
    penaltyCoeff 6 6 = 10 := by
  norm_num [penaltyCoeff, alphaCoeff, betaCoeff, sigmaCoeff]

@[simp] theorem penaltyCoeff_1_1 : penaltyCoeff 1 1 = 40 := penaltyCoeff_values.1
@[simp] theorem penaltyCoeff_1_2 : penaltyCoeff 1 2 = 30 := penaltyCoeff_values.2.1
@[simp] theorem penaltyCoeff_1_3 : penaltyCoeff 1 3 = 24 := penaltyCoeff_values.2.2.1
@[simp] theorem penaltyCoeff_1_4 : penaltyCoeff 1 4 = 35 / 2 := penaltyCoeff_values.2.2.2.1
@[simp] theorem penaltyCoeff_1_5 : penaltyCoeff 1 5 = 48 / 5 := penaltyCoeff_values.2.2.2.2.1
@[simp] theorem penaltyCoeff_1_6 : penaltyCoeff 1 6 = 0 := penaltyCoeff_values.2.2.2.2.2.1
@[simp] theorem penaltyCoeff_2_2 : penaltyCoeff 2 2 = 22 := penaltyCoeff_values.2.2.2.2.2.2.1
@[simp] theorem penaltyCoeff_2_3 : penaltyCoeff 2 3 = 18 := penaltyCoeff_values.2.2.2.2.2.2.2.1
@[simp] theorem penaltyCoeff_2_4 : penaltyCoeff 2 4 = 27 / 2 :=
  penaltyCoeff_values.2.2.2.2.2.2.2.2.1
@[simp] theorem penaltyCoeff_2_5 : penaltyCoeff 2 5 = 38 / 5 :=
  penaltyCoeff_values.2.2.2.2.2.2.2.2.2.1
@[simp] theorem penaltyCoeff_2_6 : penaltyCoeff 2 6 = 0 :=
  penaltyCoeff_values.2.2.2.2.2.2.2.2.2.2.1
@[simp] theorem penaltyCoeff_3_3 : penaltyCoeff 3 3 = 16 :=
  penaltyCoeff_values.2.2.2.2.2.2.2.2.2.2.2.1
@[simp] theorem penaltyCoeff_3_4 : penaltyCoeff 3 4 = 27 / 2 :=
  penaltyCoeff_values.2.2.2.2.2.2.2.2.2.2.2.2.1
@[simp] theorem penaltyCoeff_3_5 : penaltyCoeff 3 5 = 48 / 5 :=
  penaltyCoeff_values.2.2.2.2.2.2.2.2.2.2.2.2.2.1
@[simp] theorem penaltyCoeff_3_6 : penaltyCoeff 3 6 = 4 :=
  penaltyCoeff_values.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
@[simp] theorem penaltyCoeff_4_4 : penaltyCoeff 4 4 = 13 :=
  penaltyCoeff_values.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
@[simp] theorem penaltyCoeff_4_5 : penaltyCoeff 4 5 = 111 / 10 :=
  penaltyCoeff_values.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
@[simp] theorem penaltyCoeff_4_6 : penaltyCoeff 4 6 = 15 / 2 :=
  penaltyCoeff_values.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
@[simp] theorem penaltyCoeff_5_5 : penaltyCoeff 5 5 = 56 / 5 :=
  penaltyCoeff_values.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
@[simp] theorem penaltyCoeff_5_6 : penaltyCoeff 5 6 = 48 / 5 :=
  penaltyCoeff_values.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
@[simp] theorem penaltyCoeff_6_6 : penaltyCoeff 6 6 = 10 :=
  penaltyCoeff_values.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

/-- Every pair $(i, j) \in S$ has penalty $F(i, j) \ge 4$ (with minimum $F(3, 6) = 4$). -/
theorem four_le_penaltyCoeff_of_mem_penaltyPairs {p : ℕ × ℕ} (hp : p ∈ penaltyPairs) :
    4 ≤ penaltyCoeff p.1 p.2 := by
  rcases p with ⟨i, j⟩
  rw [mem_penaltyPairs] at hp
  obtain ⟨hi1, hij, hj6, h16, h26⟩ := hp
  have hi6 : i ≤ 6 := le_trans hij hj6
  interval_cases i <;> interval_cases j <;> simp_all <;> norm_num

/-- Every pair $(i, j) \in S$ has strictly positive penalty $F(i, j) > 0$. -/
theorem penaltyCoeff_pos_of_mem_penaltyPairs {p : ℕ × ℕ} (hp : p ∈ penaltyPairs) :
    0 < penaltyCoeff p.1 p.2 :=
  lt_of_lt_of_le (by norm_num) (four_le_penaltyCoeff_of_mem_penaltyPairs hp)

/-! ### 2. Penalty Functional $P(G)$ and $\Delta = 6$ Trees ($\mathcal{T}_n^{(6)}$) -/

section GraphInvariants

abbrev _root_.SimpleGraph.edgeDegreeCount {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (i j : ℕ) : ℕ :=
  G.edgeDegreePairCount i j

theorem _root_.SimpleGraph.edgeDegreeCount_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (i j : ℕ) :
    G.edgeDegreeCount i j =
      (G.edgeFinset.filter fun e ↦ Sym2.map (fun v ↦ G.degree v) e = s(i, j)).card :=
  G.edgeDegreePairCount_def i j

theorem _root_.SimpleGraph.edgeDegreeCount_comm {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (i j : ℕ) :
    G.edgeDegreeCount i j = G.edgeDegreeCount j i :=
  G.edgeDegreePairCount_comm i j

theorem _root_.SimpleGraph.Iso.edgeDegreeCount_eq {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (i j : ℕ) :
    G.edgeDegreeCount i j = H.edgeDegreeCount i j :=
  e.edgeDegreePairCount_eq i j

variable {V W : Type*}

/-- The penalty functional $P(G) = \sum_{(i, j) \in S} F(i, j)\,m_{i,j}(G)$ on a finite simple
graph `G`. -/
def penalty (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] : ℚ :=
  ∑ p ∈ penaltyPairs, penaltyCoeff p.1 p.2 * (G.edgeDegreeCount p.1 p.2 : ℚ)

theorem penalty_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    penalty G = ∑ p ∈ penaltyPairs, penaltyCoeff p.1 p.2 * (G.edgeDegreeCount p.1 p.2 : ℚ) := by
  rfl

/-- Graph isomorphisms preserve `penalty`. -/
theorem Iso.penalty_eq [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    penalty G = penalty H := by
  rw [penalty_def, penalty_def]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [e.edgeDegreeCount_eq]

/-- The penalty functional $P(G)$ is always nonnegative. -/
theorem penalty_nonneg (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    0 ≤ penalty G := by
  rw [penalty_def]
  refine Finset.sum_nonneg fun p hp ↦ ?_
  exact mul_nonneg (penaltyCoeff_pos_of_mem_penaltyPairs hp).le (Nat.cast_nonneg _)

/-- Every subset $A \subseteq S$ satisfies $\sum_{p \in A} F(p)\,m_p(G) \le P(G)$. -/
theorem sum_subset_le_penalty {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {A : Finset (ℕ × ℕ)} (hA : A ⊆ penaltyPairs) :
    ∑ p ∈ A, penaltyCoeff p.1 p.2 * (G.edgeDegreeCount p.1 p.2 : ℚ) ≤ penalty G := by
  rw [penalty_def]
  refine Finset.sum_le_sum_of_subset_of_nonneg hA fun p hp _ ↦ ?_
  exact mul_nonneg (penaltyCoeff_pos_of_mem_penaltyPairs hp).le (Nat.cast_nonneg _)

/-- Decomposition of `penalty G` into a subset $A \subseteq S$ and its complement $S \setminus A$.
-/
theorem penalty_eq_sum_add_sdiff (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    {A : Finset (ℕ × ℕ)} (hA : A ⊆ penaltyPairs) :
    penalty G =
      (∑ p ∈ A, penaltyCoeff p.1 p.2 * (G.edgeDegreeCount p.1 p.2 : ℚ)) +
      (∑ p ∈ penaltyPairs \ A, penaltyCoeff p.1 p.2 * (G.edgeDegreeCount p.1 p.2 : ℚ)) := by
  rw [penalty_def, ← Finset.sum_sdiff hA, add_comm]

/-- $P(G) = 0$ if and only if $m_{i,j}(G) = 0$ for every $(i, j) \in S$. -/
theorem penalty_eq_zero_iff {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] :
    penalty G = 0 ↔ ∀ p ∈ penaltyPairs, G.edgeDegreeCount p.1 p.2 = 0 := by
  rw [penalty_def, Finset.sum_eq_zero_iff_of_nonneg (fun p hp ↦
    mul_nonneg (penaltyCoeff_pos_of_mem_penaltyPairs hp).le (Nat.cast_nonneg _))]
  refine forall₂_congr fun p hp ↦ ?_
  have hpos : penaltyCoeff p.1 p.2 ≠ 0 := (penaltyCoeff_pos_of_mem_penaltyPairs hp).ne'
  simp [hpos]

/-- No two adjacent vertices can have the same degree `i` when at most one vertex has degree `i`.
-/
theorem edgeDegreeCount_self_eq_zero_of_degreeCount_le_one {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] {i : ℕ} (h : G.degreeCount i ≤ 1) : G.edgeDegreeCount i i = 0 := by
  classical
  rw [SimpleGraph.degreeCount_def] at h
  rw [SimpleGraph.edgeDegreeCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro e he hmap
  rw [mem_edgeFinset] at he
  induction e using Sym2.ind with
  | _ u v =>
    change s(G.degree u, G.degree v) = s(i, i) at hmap
    simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk, or_self] at hmap
    have hsub : ({u, v} : Finset V) ⊆ Finset.univ.filter fun x : V ↦ G.degree x = i := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_pair (G.ne_of_adj he)] at hcard
    omega

/-- Upper bound `G.edgeDegreeCount i j ≤ i * G.degreeCount i`. -/
theorem edgeDegreeCount_le_mul_degreeCount {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] (i j : ℕ) :
    G.edgeDegreeCount i j ≤ i * G.degreeCount i := by
  dsimp only [SimpleGraph.edgeDegreeCount]
  by_cases hi0 : i = 0
  · subst hi0; rw [G.edgeDegreePairCount_zero_left]; exact Nat.zero_le _
  · by_cases hj0 : j = 0
    · subst hj0; rw [G.edgeDegreePairCount_zero_right]; exact Nat.zero_le _
    · by_cases hiB : G.maxDegree < i
      · rw [G.edgeDegreePairCount_eq_zero_of_maxDegree_lt_left hiB]; exact Nat.zero_le _
      · by_cases hjB : G.maxDegree < j
        · rw [G.edgeDegreePairCount_eq_zero_of_maxDegree_lt_right hjB]; exact Nat.zero_le _
        · have h := G.sum_edgeDegreePairCount_split_eq_mul_degreeCount (le_refl G.maxDegree)
            (i := i) (by omega) (by omega)
          rcases lt_trichotomy j i with hji | rfl | hij
          · have hmem : j ∈ Finset.Ico 1 i := Finset.mem_Ico.mpr ⟨by omega, hji⟩
            have hle :=
              Finset.single_le_sum (fun x _ ↦ Nat.zero_le (G.edgeDegreePairCount x i)) hmem
            rw [G.edgeDegreePairCount_comm]
            omega
          · omega
          · have hmem : j ∈ Finset.Ioc i G.maxDegree :=
              Finset.mem_Ioc.mpr ⟨hij, Nat.le_of_not_lt hjB⟩
            have hle :=
              Finset.single_le_sum (fun x _ ↦ Nat.zero_le (G.edgeDegreePairCount i x)) hmem
            omega

/-- Integral `ℕ`-cast form of `G.sigmaIrregularity`. -/
theorem sigmaIrregularity_eq_natCast {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] :
    G.sigmaIrregularity =
      ((∑ e ∈ G.edgeFinset,
        Sym2.lift ⟨fun u v ↦ ((G.degree u : ℤ) - (G.degree v : ℤ)).natAbs ^ 2,
          fun u v ↦ by dsimp only; rw [← Int.natAbs_neg, neg_sub]⟩ e : ℕ) : ℝ) := by
  rw [SimpleGraph.sigmaIrregularity_eq_sum_edgeFinset, Nat.cast_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  induction e using Sym2.ind with
  | _ u v =>
    simp only [Sym2.lift_mk, Nat.cast_pow]
    rcases le_total (G.degree v) (G.degree u) with huv | hvu
    · have hsub : ((G.degree u : ℤ) - (G.degree v : ℤ)) =
          ((G.degree u - G.degree v : ℕ) : ℤ) := by omega
      rw [hsub, Int.natAbs_natCast, Nat.cast_sub huv]
    · have hsub : ((G.degree u : ℤ) - (G.degree v : ℤ)) =
          -((G.degree v - G.degree u : ℕ) : ℤ) := by omega
      rw [hsub, Int.natAbs_neg, Int.natAbs_natCast, Nat.cast_sub hvu]
      ring

/-- `ℚ`-cast form of `SimpleGraph.sigmaIrregularity` in terms of `edgeDegreeCount` for graphs with
maximum degree at most `B`. -/
theorem sigmaIrregularity_eq_ratCast_sum_edgeDegreeCount {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] {B : ℕ} (hB : G.maxDegree ≤ B) :
    G.sigmaIrregularity =
      ((∑ i ∈ Finset.Icc 1 B, ∑ j ∈ Finset.Icc i B,
        ((i : ℚ) - (j : ℚ)) ^ 2 * (G.edgeDegreeCount i j : ℚ) : ℚ) : ℝ) := by
  rw [SimpleGraph.sigmaIrregularity_def,
    G.edgeDegreeSum_eq_sum_edgeDegreePairCount hB (fun x y ↦ ((x : ℝ) - (y : ℝ)) ^ 2)
      (fun _ _ ↦ by ring)]
  push_cast
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_comm]

/-- Membership in the family $\mathcal{T}_n^{(6)}$ (for $n = |V|$): `T` is a tree on `V` with
maximum degree $\Delta(T) = 6$. -/
def IsMaxDegSixTree (T : SimpleGraph V) [Fintype V] [DecidableRel T.Adj] : Prop :=
  T.IsTree ∧ T.maxDegree = 6

theorem isMaxDegSixTree_def (T : SimpleGraph V) [Fintype V] [DecidableRel T.Adj] :
    IsMaxDegSixTree T = (T.IsTree ∧ T.maxDegree = 6) := by rfl

@[simp]
theorem isMaxDegSixTree_iff {T : SimpleGraph V} [Fintype V] [DecidableRel T.Adj] :
    IsMaxDegSixTree T ↔ T.IsTree ∧ T.maxDegree = 6 := by rfl

/-- Graph isomorphisms preserve `IsMaxDegSixTree`. -/
theorem Iso.isMaxDegSixTree_iff [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    IsMaxDegSixTree G ↔ IsMaxDegSixTree H := by
  rw [Papers.arxiv_2602_01262.isMaxDegSixTree_iff, Papers.arxiv_2602_01262.isMaxDegSixTree_iff]
  refine and_congr e.isTree_iff ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← h]
    symm
    exact e.maxDegree_eq
  · rw [← h]
    exact e.maxDegree_eq

namespace IsMaxDegSixTree

variable {T : SimpleGraph V} [Fintype V] [DecidableRel T.Adj]

theorem isTree (hT : IsMaxDegSixTree T) : T.IsTree := by
  rw [isMaxDegSixTree_iff] at hT
  exact hT.1

theorem maxDegree_eq (hT : IsMaxDegSixTree T) : T.maxDegree = 6 := by
  rw [isMaxDegSixTree_iff] at hT
  exact hT.2

/-- Every tree with maximum degree $6$ has at least $7$ vertices. -/
theorem seven_le_card (hT : IsMaxDegSixTree T) : 7 ≤ Fintype.card V := by
  classical
  have hne : Nonempty V := hT.isTree.1.nonempty
  obtain ⟨u, hu⟩ := T.exists_maximal_degree_vertex
  rw [hT.maxDegree_eq] at hu
  have hsub : insert u (T.neighborFinset u) ⊆ Finset.univ := Finset.subset_univ _
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem (T.notMem_neighborFinset_self u),
    card_neighborFinset_eq_degree, ← hu, Finset.card_univ] at hcard
  exact hcard

/-- Every vertex in $T \in \mathcal{T}_n^{(6)}$ has degree between $1$ and $6$. -/
theorem degree_mem_Icc (hT : IsMaxDegSixTree T) (v : V) :
    1 ≤ T.degree v ∧ T.degree v ≤ 6 := by
  refine ⟨?_, ?_⟩
  · have h7 := hT.seven_le_card
    have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨u, huv⟩ := exists_ne v
    obtain ⟨p⟩ := hT.isTree.1 v u
    cases p with
    | nil => exact (huv rfl).elim
    | @cons _ b _ hadj _ =>
      exact Finset.card_pos.mpr ⟨b, (T.mem_neighborFinset v b).mpr hadj⟩
  · calc T.degree v ≤ T.maxDegree := T.degree_le_maxDegree v
      _ = 6 := hT.maxDegree_eq

/-- A tree $T \in \mathcal{T}_n^{(6)}$ has $|E(T)| = |V(T)| - 1$ edges. -/
theorem card_edgeFinset_eq (hT : IsMaxDegSixTree T) :
    #T.edgeFinset = Fintype.card V - 1 := by
  have h7 := hT.seven_le_card
  have _ : Nonempty V := hT.isTree.1.nonempty
  have h := hT.isTree.card_edgeFinset
  omega

/-- No tree $T \in \mathcal{T}_n^{(6)}$ contains a $(1, 1)$-edge ($m_{1,1}(T) = 0$). -/
theorem edgeDegreeCount_one_one (hT : IsMaxDegSixTree T) :
    T.edgeDegreeCount 1 1 = 0 := by
  classical
  have h7 := hT.seven_le_card
  rw [SimpleGraph.edgeDegreeCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro e he hmap
  rw [mem_edgeFinset] at he
  induction e using Sym2.ind with
  | _ u v =>
    change s(T.degree u, T.degree v) = s(1, 1) at hmap
    simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk, or_self] at hmap
    obtain ⟨hu1, hv1⟩ := hmap
    have hvu : v ∈ T.neighborFinset u := (T.mem_neighborFinset u v).mpr he
    have huv : u ∈ T.neighborFinset v := (T.mem_neighborFinset v u).mpr he.symm
    have hnu : T.neighborFinset u = {v} := by
      refine Finset.eq_singleton_iff_unique_mem.mpr ⟨hvu, fun x hx ↦ ?_⟩
      have hcard : #(T.neighborFinset u) ≤ 1 := by
        rw [card_neighborFinset_eq_degree, hu1]
      exact Finset.card_le_one.mp hcard x hx v hvu
    have hnv : T.neighborFinset v = {u} := by
      refine Finset.eq_singleton_iff_unique_mem.mpr ⟨huv, fun x hx ↦ ?_⟩
      have hcard : #(T.neighborFinset v) ≤ 1 := by
        rw [card_neighborFinset_eq_degree, hv1]
      exact Finset.card_le_one.mp hcard x hx u huv
    have hex : ∃ w : V, w ∉ ({u, v} : Finset V) := by
      by_contra! hsub
      have hle : Fintype.card V ≤ #({u, v} : Finset V) := by
        rw [← Finset.card_univ]
        exact Finset.card_le_card fun x _ ↦ hsub x
      have h2 : #({u, v} : Finset V) ≤ 2 := Finset.card_le_two
      omega
    obtain ⟨w, hw⟩ := hex
    obtain ⟨p⟩ := hT.isTree.1 u w
    have hclosed : ∀ {x y : V}, T.Walk x y → x ∈ ({u, v} : Finset V) →
        y ∈ ({u, v} : Finset V) := by
      intro x y q hx
      induction q with
      | nil => exact hx
      | @cons a b _ hadj _ ih =>
        apply ih
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx with rfl | rfl
        · right
          exact Finset.mem_singleton.mp (hnu ▸ (T.mem_neighborFinset a b).mpr hadj)
        · left
          exact Finset.mem_singleton.mp (hnv ▸ (T.mem_neighborFinset a b).mpr hadj)
    exact hw (hclosed p (by simp))

/-- Equation `\label{eq:tree-sum-ni}`: $n_1 + n_2 + n_3 + n_4 + n_5 + n_6 = n$. -/
theorem sum_degreeCount_eq (hT : IsMaxDegSixTree T) :
    T.degreeCount 1 + T.degreeCount 2 + T.degreeCount 3 +
      T.degreeCount 4 + T.degreeCount 5 + T.degreeCount 6 = Fintype.card V := by
  have _ : Nontrivial V :=
    Fintype.one_lt_card_iff_nontrivial.mp (by have := hT.seven_le_card; omega)
  have h := T.sum_Icc_degreeCount_eq_card hT.isTree.1 hT.maxDegree_eq.le
  have hIcc : (Finset.Icc 1 6 : Finset ℕ) = {1, 2, 3, 4, 5, 6} := by decide
  rw [hIcc] at h
  simpa [add_assoc] using h

/-- Equation `\label{eq:tree-sum-deg}`:
$n_1 + 2n_2 + 3n_3 + 4n_4 + 5n_5 + 6n_6 = 2n - 2$. -/
theorem sum_mul_degreeCount_eq (hT : IsMaxDegSixTree T) :
    T.degreeCount 1 + 2 * T.degreeCount 2 + 3 * T.degreeCount 3 +
      4 * T.degreeCount 4 + 5 * T.degreeCount 5 + 6 * T.degreeCount 6 =
      2 * Fintype.card V - 2 := by
  have h7 := hT.seven_le_card
  have h := T.sum_Icc_mul_degreeCount_eq_twice_card_edges hT.maxDegree_eq.le
  rw [hT.card_edgeFinset_eq] at h
  have hIcc : (Finset.Icc 1 6 : Finset ℕ) = {1, 2, 3, 4, 5, 6} := by decide
  rw [hIcc] at h
  simp only [Finset.mem_insert, Finset.mem_singleton, Nat.reduceEqDiff, or_self,
    not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, one_mul] at h
  omega

/-- Equation `\label{eq:tree-ni-1}`:
$m_{1,2} + m_{1,3} + m_{1,4} + m_{1,5} + m_{1,6} = n_1$. -/
theorem handshake_deg_one (hT : IsMaxDegSixTree T) :
    T.edgeDegreeCount 1 2 + T.edgeDegreeCount 1 3 + T.edgeDegreeCount 1 4 +
      T.edgeDegreeCount 1 5 + T.edgeDegreeCount 1 6 = T.degreeCount 1 := by
  have h := T.sum_edgeDegreePairCount_split_eq_mul_degreeCount
    hT.maxDegree_eq.le (i := 1) (by omega) (by omega)
  change (∑ j ∈ Finset.Ico 1 1, T.edgeDegreeCount j 1) + 2 * T.edgeDegreeCount 1 1 +
    (∑ j ∈ Finset.Ioc 1 6, T.edgeDegreeCount 1 j) = 1 * T.degreeCount 1 at h
  have h1 : (Finset.Ico 1 1 : Finset ℕ) = ∅ := by decide
  have h2 : (Finset.Ioc 1 6 : Finset ℕ) = {2, 3, 4, 5, 6} := by decide
  rw [h1, h2, hT.edgeDegreeCount_one_one] at h
  simp only [Finset.sum_empty, mul_zero, add_zero, Finset.mem_insert, Finset.mem_singleton,
    Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton,
    one_mul] at h
  omega

/-- Equation `\label{eq:tree-ni-2}`:
$m_{1,2} + 2m_{2,2} + m_{2,3} + m_{2,4} + m_{2,5} + m_{2,6} = 2n_2$. -/
theorem handshake_deg_two (hT : IsMaxDegSixTree T) :
    T.edgeDegreeCount 1 2 + 2 * T.edgeDegreeCount 2 2 + T.edgeDegreeCount 2 3 +
      T.edgeDegreeCount 2 4 + T.edgeDegreeCount 2 5 + T.edgeDegreeCount 2 6 =
      2 * T.degreeCount 2 := by
  have h := T.sum_edgeDegreePairCount_split_eq_mul_degreeCount
    hT.maxDegree_eq.le (i := 2) (by omega) (by omega)
  change (∑ j ∈ Finset.Ico 1 2, T.edgeDegreeCount j 2) + 2 * T.edgeDegreeCount 2 2 +
    (∑ j ∈ Finset.Ioc 2 6, T.edgeDegreeCount 2 j) = 2 * T.degreeCount 2 at h
  have h1 : (Finset.Ico 1 2 : Finset ℕ) = {1} := by decide
  have h2 : (Finset.Ioc 2 6 : Finset ℕ) = {3, 4, 5, 6} := by decide
  rw [h1, h2] at h
  simp only [Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton, Nat.reduceEqDiff,
    or_self, not_false_eq_true, Finset.sum_insert] at h
  omega

/-- Equation `\label{eq:tree-ni-3}`:
$m_{1,3} + m_{2,3} + 2m_{3,3} + m_{3,4} + m_{3,5} + m_{3,6} = 3n_3$. -/
theorem handshake_deg_three (hT : IsMaxDegSixTree T) :
    T.edgeDegreeCount 1 3 + T.edgeDegreeCount 2 3 + 2 * T.edgeDegreeCount 3 3 +
      T.edgeDegreeCount 3 4 + T.edgeDegreeCount 3 5 + T.edgeDegreeCount 3 6 =
      3 * T.degreeCount 3 := by
  have h := T.sum_edgeDegreePairCount_split_eq_mul_degreeCount
    hT.maxDegree_eq.le (i := 3) (by omega) (by omega)
  change (∑ j ∈ Finset.Ico 1 3, T.edgeDegreeCount j 3) + 2 * T.edgeDegreeCount 3 3 +
    (∑ j ∈ Finset.Ioc 3 6, T.edgeDegreeCount 3 j) = 3 * T.degreeCount 3 at h
  have h1 : (Finset.Ico 1 3 : Finset ℕ) = {1, 2} := by decide
  have h2 : (Finset.Ioc 3 6 : Finset ℕ) = {4, 5, 6} := by decide
  rw [h1, h2] at h
  simp only [Finset.mem_insert, Finset.mem_singleton, Nat.reduceEqDiff, or_self,
    not_false_eq_true, Finset.sum_insert, Finset.sum_singleton] at h
  omega

/-- Equation `\label{eq:tree-ni-4}`:
$m_{1,4} + m_{2,4} + m_{3,4} + 2m_{4,4} + m_{4,5} + m_{4,6} = 4n_4$. -/
theorem handshake_deg_four (hT : IsMaxDegSixTree T) :
    T.edgeDegreeCount 1 4 + T.edgeDegreeCount 2 4 + T.edgeDegreeCount 3 4 +
      2 * T.edgeDegreeCount 4 4 + T.edgeDegreeCount 4 5 + T.edgeDegreeCount 4 6 =
      4 * T.degreeCount 4 := by
  have h := T.sum_edgeDegreePairCount_split_eq_mul_degreeCount
    hT.maxDegree_eq.le (i := 4) (by omega) (by omega)
  change (∑ j ∈ Finset.Ico 1 4, T.edgeDegreeCount j 4) + 2 * T.edgeDegreeCount 4 4 +
    (∑ j ∈ Finset.Ioc 4 6, T.edgeDegreeCount 4 j) = 4 * T.degreeCount 4 at h
  have h1 : (Finset.Ico 1 4 : Finset ℕ) = {1, 2, 3} := by decide
  have h2 : (Finset.Ioc 4 6 : Finset ℕ) = {5, 6} := by decide
  rw [h1, h2] at h
  simp only [Finset.mem_insert, Finset.mem_singleton, Nat.reduceEqDiff, or_self,
    not_false_eq_true, Finset.sum_insert, Finset.sum_singleton] at h
  omega

/-- Equation `\label{eq:tree-ni-5}`:
$m_{1,5} + m_{2,5} + m_{3,5} + m_{4,5} + 2m_{5,5} + m_{5,6} = 5n_5$. -/
theorem handshake_deg_five (hT : IsMaxDegSixTree T) :
    T.edgeDegreeCount 1 5 + T.edgeDegreeCount 2 5 + T.edgeDegreeCount 3 5 +
      T.edgeDegreeCount 4 5 + 2 * T.edgeDegreeCount 5 5 + T.edgeDegreeCount 5 6 =
      5 * T.degreeCount 5 := by
  have h := T.sum_edgeDegreePairCount_split_eq_mul_degreeCount
    hT.maxDegree_eq.le (i := 5) (by omega) (by omega)
  change (∑ j ∈ Finset.Ico 1 5, T.edgeDegreeCount j 5) + 2 * T.edgeDegreeCount 5 5 +
    (∑ j ∈ Finset.Ioc 5 6, T.edgeDegreeCount 5 j) = 5 * T.degreeCount 5 at h
  have h1 : (Finset.Ico 1 5 : Finset ℕ) = {1, 2, 3, 4} := by decide
  have h2 : (Finset.Ioc 5 6 : Finset ℕ) = {6} := by decide
  rw [h1, h2] at h
  simp only [Finset.mem_insert, Finset.mem_singleton, Nat.reduceEqDiff, or_self,
    not_false_eq_true, Finset.sum_insert, Finset.sum_singleton] at h
  omega

/-- Equation `\label{eq:tree-ni-6}`:
$m_{1,6} + m_{2,6} + m_{3,6} + m_{4,6} + m_{5,6} + 2m_{6,6} = 6n_6$. -/
theorem handshake_deg_six (hT : IsMaxDegSixTree T) :
    T.edgeDegreeCount 1 6 + T.edgeDegreeCount 2 6 + T.edgeDegreeCount 3 6 +
      T.edgeDegreeCount 4 6 + T.edgeDegreeCount 5 6 + 2 * T.edgeDegreeCount 6 6 =
      6 * T.degreeCount 6 := by
  have h := T.sum_edgeDegreePairCount_split_eq_mul_degreeCount
    hT.maxDegree_eq.le (i := 6) (by omega) (by omega)
  change (∑ j ∈ Finset.Ico 1 6, T.edgeDegreeCount j 6) + 2 * T.edgeDegreeCount 6 6 +
    (∑ j ∈ Finset.Ioc 6 6, T.edgeDegreeCount 6 j) = 6 * T.degreeCount 6 at h
  have h1 : (Finset.Ico 1 6 : Finset ℕ) = {1, 2, 3, 4, 5} := by decide
  have h2 : (Finset.Ioc 6 6 : Finset ℕ) = ∅ := by decide
  rw [h1, h2] at h
  simp only [Finset.mem_insert, Finset.mem_singleton, Nat.reduceEqDiff, or_self,
    not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty, add_zero] at h
  omega

/-- Total edge partition for $T \in \mathcal{T}_n^{(6)}$:
$m_{1,6} + m_{2,6} + \sum_{(i, j) \in S} m_{i,j} = n - 1$. -/
theorem sum_edgeDegreeCount_penaltyPairs (hT : IsMaxDegSixTree T) :
    T.edgeDegreeCount 1 6 + T.edgeDegreeCount 2 6 +
      ∑ p ∈ penaltyPairs, T.edgeDegreeCount p.1 p.2 = Fintype.card V - 1 := by
  have htot := T.sum_edgeDegreePairCount_eq_card_edgeFinset hT.maxDegree_eq.le
  rw [hT.card_edgeFinset_eq] at htot
  change ∑ i ∈ Finset.Icc 1 6, ∑ j ∈ Finset.Icc i 6, T.edgeDegreeCount i j =
    Fintype.card V - 1 at htot
  let U := (Finset.Icc 1 6 ×ˢ Finset.Icc 1 6).filter fun p ↦ p.1 ≤ p.2
  have hU_sum : ∑ p ∈ U, T.edgeDegreeCount p.1 p.2 =
      ∑ i ∈ Finset.Icc 1 6, ∑ j ∈ Finset.Icc i 6, T.edgeDegreeCount i j := by
    rw [Finset.sum_sigma (Finset.Icc 1 6) (fun i ↦ Finset.Icc i 6)
      (fun p ↦ T.edgeDegreeCount p.1 p.2) |>.symm]
    refine Finset.sum_bij (fun p _ ↦ ⟨p.1, p.2⟩) (fun p hp ↦ ?_) (fun p₁ _ p₂ _ h ↦ ?_)
      (fun q hq ↦ ?_) (fun _ _ ↦ rfl)
    · simp only [U, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
        Finset.mem_sigma] at hp ⊢
      exact ⟨hp.1.1, hp.2, hp.1.2.2⟩
    · rw [Sigma.mk.inj_iff, heq_eq_eq] at h
      exact Prod.ext h.1 h.2
    · simp only [Finset.mem_sigma, Finset.mem_Icc] at hq
      exact ⟨(q.1, q.2), by simp [U, hq.1.1, hq.1.2, hq.2.1, hq.2.2]; omega, rfl⟩
  have h16 : (1, 6) ∈ U := by decide
  have h26 : (2, 6) ∈ U.erase (1, 6) := by decide
  have herase1 := Finset.add_sum_erase U (fun p ↦ T.edgeDegreeCount p.1 p.2) h16
  have herase2 := Finset.add_sum_erase (U.erase (1, 6)) (fun p ↦ T.edgeDegreeCount p.1 p.2) h26
  dsimp only at herase1 herase2
  rw [penaltyPairs_def]
  change T.edgeDegreeCount 1 6 + T.edgeDegreeCount 2 6 +
    ∑ p ∈ (U.erase (1, 6)).erase (2, 6), T.edgeDegreeCount p.1 p.2 = Fintype.card V - 1
  omega

end IsMaxDegSixTree

end GraphInvariants

end Papers.arxiv_2602_01262
