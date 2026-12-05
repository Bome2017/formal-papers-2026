module

/- Source paper attribution (adapted work):
Title: On the maximum sigma-irregularity of trees with given order and maximum degree
Authors: Milan Bašić
Source: arXiv:2602.14241 (v1), https://arxiv.org/abs/2602.14241
Copyright: Copyright (c) 2026 Milan Bašić
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original author does not endorse this adapted work.
See README.md. -/

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Linear Programming Relaxation for Maximum Sigma-Irregularity of Trees

Formalization of Section 3 of Milan Bašić, *On the maximum $\sigma$-irregularity of trees with
given order and maximum degree* (`main.tex`, `arXiv:2602.14241v1`).

We formalize the degree-pair linear programming relaxation for maximizing the $\sigma$-irregularity
index over $n$-vertex trees of maximum degree $\Delta \ge 4$:

1. **Primal and dual formulations**: the objective `sigmaPairObjective`, degree-reciprocal weight
   constraint `sigmaPairWeightSum`, edge-count constraint `sigmaPairEdgeSum`, feasibility
   predicate `IsTreeEdgePairFeasible`, dual multipliers `sigmaDualLambda` ($\lambda = 4\Delta - 6$)
   and `sigmaDualMu` ($\mu = \Delta^2 - 6\Delta + 3 + 6/\Delta$), and dual slack
   `sigmaDualSlack` ($F(i, j)$).
2. **Dual feasibility and tight pairs**: algebraic factorizations of $\Delta j F(1, j)$ and
   $\Delta j F(2, j)$, strict positivity of $F(i, j)$ away from $(1, \Delta)$ and $(2, \Delta)$
   for $\Delta \ge 4$, dual nonnegativity, and characterization of tight pairs.
3. **Strong duality and unique optimality**: penalty-function decomposition of the primal objective,
   weak duality (`sigmaPairObjective_le_dual`), primal feasibility and optimality of
   `optimalEdgePairLP` for $n \ge \Delta + 2$ (and feasibility for $n \ge \Delta + 1$), and unique
   optimality (`optimalEdgePairLP_maximizes`, `optimalEdgePairLP_unique`).
4. **Integrality analysis and concrete benchmark**: exact divisibility characterization for
   integrality of `optimalOneDeltaCount` and `optimalTwoDeltaCount`, the $\Delta = 4, n = 7$
   counterexample showing integral optimal edge-pair counts need not satisfy
   $n \equiv 1 \pmod{\Delta}$, the vertex-count integrality equivalence $n \equiv 1 \pmod{\Delta}$,
   and exact evaluation at $\Delta = 4, n = 9$.

## Main declarations

- **Definitions**: `Papers.«arxiv-2602.14241».sigmaDualLambda`,
  `Papers.«arxiv-2602.14241».sigmaDualMu`,
  `Papers.«arxiv-2602.14241».sigmaDualSlack`,
  `Papers.«arxiv-2602.14241».sigmaPairObjective`,
  `Papers.«arxiv-2602.14241».sigmaPairWeightSum`,
  `Papers.«arxiv-2602.14241».sigmaPairEdgeSum`,
  `Papers.«arxiv-2602.14241».IsTreeEdgePairFeasible`,
  `Papers.«arxiv-2602.14241».optimalOneDeltaCount`,
  `Papers.«arxiv-2602.14241».optimalTwoDeltaCount`,
  `Papers.«arxiv-2602.14241».optimalEdgePairLP`.
- **Dual slack and weak duality**: `Papers.«arxiv-2602.14241».sigmaDualSlack_one_delta`,
  `Papers.«arxiv-2602.14241».sigmaDualSlack_two_delta`,
  `Papers.«arxiv-2602.14241».mul_sigmaDualSlack_one`,
  `Papers.«arxiv-2602.14241».mul_sigmaDualSlack_two`,
  `Papers.«arxiv-2602.14241».sigmaDualSlack_pos`,
  `Papers.«arxiv-2602.14241».sigmaDualSlack_nonneg`,
  `Papers.«arxiv-2602.14241».sigmaDualSlack_eq_zero_iff`,
  `Papers.«arxiv-2602.14241».sigmaPairObjective_eq_dual_sub_penalty`,
  `Papers.«arxiv-2602.14241».sigmaPairObjective_le_dual`,
  `Papers.«arxiv-2602.14241».sigmaPairObjective_eq_dual_iff`.
- **Strong duality and unique optimality**:
  `Papers.«arxiv-2602.14241».optimalOneDeltaCount_pos`,
  `Papers.«arxiv-2602.14241».optimalOneDeltaCount_nonneg`,
  `Papers.«arxiv-2602.14241».optimalTwoDeltaCount_pos`,
  `Papers.«arxiv-2602.14241».optimalTwoDeltaCount_nonneg`,
  `Papers.«arxiv-2602.14241».sigmaPairWeightSum_optimalEdgePairLP`,
  `Papers.«arxiv-2602.14241».sigmaPairEdgeSum_optimalEdgePairLP`,
  `Papers.«arxiv-2602.14241».isTreeEdgePairFeasible_optimalEdgePairLP`,
  `Papers.«arxiv-2602.14241».sigmaPairObjective_optimalEdgePairLP`,
  `Papers.«arxiv-2602.14241».optimalEdgePairLP_maximizes`,
  `Papers.«arxiv-2602.14241».optimalEdgePairLP_unique`,
  `Papers.«arxiv-2602.14241».existsUnique_optimal_isTreeEdgePairFeasible`.
- **Integrality and benchmark**:
  `Papers.«arxiv-2602.14241».optimalCounts_int_iff`,
  `Papers.«arxiv-2602.14241».exists_integral_optimalLP_not_mod_one`,
  `Papers.«arxiv-2602.14241».optimalVertexCounts_int_iff`,
  `Papers.«arxiv-2602.14241».optimalOneDeltaCount_four_nine`,
  `Papers.«arxiv-2602.14241».optimalTwoDeltaCount_four_nine`,
  `Papers.«arxiv-2602.14241».sigmaPairObjective_optimalEdgePairLP_four_nine`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2602.14241v1`), Section 3:
- `\label{thm:SO-LP-1-Delta}` (`\label{eq:primal-objective}`–`\label{eq:primal-nonneg}`):
  `sigmaPairObjective`, `sigmaPairWeightSum`, `sigmaPairEdgeSum`, `IsTreeEdgePairFeasible`,
  `optimalOneDeltaCount`, `optimalTwoDeltaCount`, `optimalEdgePairLP`,
  `isTreeEdgePairFeasible_optimalEdgePairLP`, `sigmaPairObjective_optimalEdgePairLP`,
  `optimalEdgePairLP_maximizes`, `optimalEdgePairLP_unique`,
  `existsUnique_optimal_isTreeEdgePairFeasible`.
- `\label{eq:dual-problem}`, `\label{eq:Fij-def}`, `\label{eq:dual-equalities-1-2}`,
  `\label{eq:lambda}`, `\label{eq:mu}`, `\label{eq:Fij-explicit}`: `sigmaDualLambda`,
  `sigmaDualMu`, `sigmaDualSlack`, `sigmaDualSlack_one_delta`, `sigmaDualSlack_two_delta`.
- `\label{eq:F1j-factor}`, `\label{eq:F2j-factor}`: `mul_sigmaDualSlack_one`,
  `mul_sigmaDualSlack_two`, `sigmaDualSlack_pos`, `sigmaDualSlack_nonneg`,
  `sigmaDualSlack_eq_zero_iff`.
- `\label{eq: reduced system}` and `\label{def:P(T)}`:
  `sigmaPairObjective_eq_dual_sub_penalty`, `sigmaPairObjective_le_dual`,
  `sigmaPairObjective_eq_dual_iff`.
- Integrality discussion (lines 742–743): `optimalCounts_int_iff`,
  `exists_integral_optimalLP_not_mod_one`, `optimalVertexCounts_int_iff`.

## Mathematical notes

In `arXiv:2602.14241v1` (Section 3, lines 742–743), the source states that the optimal LP
edge-pair counts $m_{1,\Delta}$ and $m_{2,\Delta}$ are integral if and only if
$n \equiv 1 \pmod{\Delta}$. In fact, `optimalOneDeltaCount Δ n` and `optimalTwoDeltaCount Δ n`
are both integers if and only if $\Delta \mid 2(n - 1)$ (`optimalCounts_int_iff`), which holds
for even $\Delta$ whenever $n \equiv 1 \pmod{\Delta/2}$; at $\Delta = 4, n = 7$ one obtains
$(m_{1,4}, m_{2,4}) = (5, 1) \in \mathbb{Z}^2$ even though $7 \not\equiv 1 \pmod{4}$
(`exists_integral_optimalLP_not_mod_one`). The congruence $n \equiv 1 \pmod{\Delta}$ is instead
equivalent to integrality of the induced degree-$2$ vertex count $n_2 = m_{2,\Delta}/2$ (and hence
the degree-$\Delta$ vertex count $n_\Delta = (n - 1)/\Delta$), as proved in
`optimalVertexCounts_int_iff`.
-/

@[expose] public section

namespace Papers.arxiv_2602_14241

/-! ### 1. Linear Program and Dual Definitions -/

/-- Dual multiplier `λ = 4Δ - 6` associated with the degree-reciprocal tree constraint. -/
noncomputable def sigmaDualLambda (Δ : ℕ) : ℝ := 4 * (Δ : ℝ) - 6

theorem sigmaDualLambda_def (Δ : ℕ) :
    sigmaDualLambda Δ = 4 * (Δ : ℝ) - 6 := rfl

/-- Dual multiplier `μ = Δ^2 - 6Δ + 3 + 6 / Δ` associated with the edge-count constraint. -/
noncomputable def sigmaDualMu (Δ : ℕ) : ℝ :=
  (Δ : ℝ) ^ 2 - 6 * (Δ : ℝ) + 3 + 6 / (Δ : ℝ)

theorem sigmaDualMu_def (Δ : ℕ) :
    sigmaDualMu Δ = (Δ : ℝ) ^ 2 - 6 * (Δ : ℝ) + 3 + 6 / (Δ : ℝ) := rfl

/-- Dual slack `F(i, j) = λ(1/i + 1/j) + μ - (i - j)^2` for degree pair `(i, j)`. -/
noncomputable def sigmaDualSlack (Δ i j : ℕ) : ℝ :=
  sigmaDualLambda Δ * ((1 : ℝ) / (i : ℝ) + (1 : ℝ) / (j : ℝ)) + sigmaDualMu Δ -
    ((i : ℝ) - (j : ℝ)) ^ 2

theorem sigmaDualSlack_def (Δ i j : ℕ) :
    sigmaDualSlack Δ i j =
      sigmaDualLambda Δ * ((1 : ℝ) / (i : ℝ) + (1 : ℝ) / (j : ℝ)) + sigmaDualMu Δ -
        ((i : ℝ) - (j : ℝ)) ^ 2 := rfl

/-- Objective function `∑_{1 ≤ i ≤ j ≤ Δ} (i - j)^2 m_{i, j}` of the degree-pair LP. -/
noncomputable def sigmaPairObjective (Δ : ℕ) (m : ℕ → ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 Δ, ∑ j ∈ Finset.Icc i Δ, ((i : ℝ) - (j : ℝ)) ^ 2 * m i j

theorem sigmaPairObjective_def (Δ : ℕ) (m : ℕ → ℕ → ℝ) :
    sigmaPairObjective Δ m =
      ∑ i ∈ Finset.Icc 1 Δ, ∑ j ∈ Finset.Icc i Δ, ((i : ℝ) - (j : ℝ)) ^ 2 * m i j := rfl

/-- Weighted degree-reciprocal sum `∑_{1 ≤ i ≤ j ≤ Δ} (1/i + 1/j) m_{i, j}`. -/
noncomputable def sigmaPairWeightSum (Δ : ℕ) (m : ℕ → ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 Δ, ∑ j ∈ Finset.Icc i Δ,
    ((1 : ℝ) / (i : ℝ) + (1 : ℝ) / (j : ℝ)) * m i j

theorem sigmaPairWeightSum_def (Δ : ℕ) (m : ℕ → ℕ → ℝ) :
    sigmaPairWeightSum Δ m =
      ∑ i ∈ Finset.Icc 1 Δ, ∑ j ∈ Finset.Icc i Δ,
        ((1 : ℝ) / (i : ℝ) + (1 : ℝ) / (j : ℝ)) * m i j := rfl

/-- Total edge count `∑_{1 ≤ i ≤ j ≤ Δ} m_{i, j}` of a degree-pair multiplicity table. -/
noncomputable def sigmaPairEdgeSum (Δ : ℕ) (m : ℕ → ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 Δ, ∑ j ∈ Finset.Icc i Δ, m i j

theorem sigmaPairEdgeSum_def (Δ : ℕ) (m : ℕ → ℕ → ℝ) :
    sigmaPairEdgeSum Δ m = ∑ i ∈ Finset.Icc 1 Δ, ∑ j ∈ Finset.Icc i Δ, m i j := rfl

/-- Primal feasibility of a degree-pair multiplicity table `m` for order `n` and max degree `Δ`. -/
def IsTreeEdgePairFeasible (Δ n : ℕ) (m : ℕ → ℕ → ℝ) : Prop :=
  (∀ i ∈ Finset.Icc 1 Δ, ∀ j ∈ Finset.Icc i Δ, 0 ≤ m i j) ∧
    sigmaPairWeightSum Δ m = (n : ℝ) ∧ sigmaPairEdgeSum Δ m = (n : ℝ) - 1

theorem isTreeEdgePairFeasible_def (Δ n : ℕ) (m : ℕ → ℕ → ℝ) :
    IsTreeEdgePairFeasible Δ n m ↔
      (∀ i ∈ Finset.Icc 1 Δ, ∀ j ∈ Finset.Icc i Δ, 0 ≤ m i j) ∧
        sigmaPairWeightSum Δ m = (n : ℝ) ∧ sigmaPairEdgeSum Δ m = (n : ℝ) - 1 :=
  Iff.rfl

@[simp]
theorem isTreeEdgePairFeasible_iff (Δ n : ℕ) (m : ℕ → ℕ → ℝ) :
    IsTreeEdgePairFeasible Δ n m ↔
      (∀ i ∈ Finset.Icc 1 Δ, ∀ j ∈ Finset.Icc i Δ, 0 ≤ m i j) ∧
        sigmaPairWeightSum Δ m = (n : ℝ) ∧ sigmaPairEdgeSum Δ m = (n : ℝ) - 1 :=
  Iff.rfl

/-- Optimal LP multiplicity `((Δ - 2)n + (Δ + 2)) / Δ` of `(1, Δ)` edges. -/
noncomputable def optimalOneDeltaCount (Δ n : ℕ) : ℝ :=
  (((Δ : ℝ) - 2) * (n : ℝ) + ((Δ : ℝ) + 2)) / (Δ : ℝ)

theorem optimalOneDeltaCount_def (Δ n : ℕ) :
    optimalOneDeltaCount Δ n = (((Δ : ℝ) - 2) * (n : ℝ) + ((Δ : ℝ) + 2)) / (Δ : ℝ) := rfl

/-- Optimal LP multiplicity `2(n - Δ - 1) / Δ` of `(2, Δ)` edges. -/
noncomputable def optimalTwoDeltaCount (Δ n : ℕ) : ℝ :=
  2 * ((n : ℝ) - (Δ : ℝ) - 1) / (Δ : ℝ)

theorem optimalTwoDeltaCount_def (Δ n : ℕ) :
    optimalTwoDeltaCount Δ n = 2 * ((n : ℝ) - (Δ : ℝ) - 1) / (Δ : ℝ) := rfl

/-- Optimal primal solution `m*` supported on `(1, Δ)` and `(2, Δ)`. -/
noncomputable def optimalEdgePairLP (Δ n : ℕ) (i j : ℕ) : ℝ :=
  if i = 1 ∧ j = Δ then optimalOneDeltaCount Δ n
  else if i = 2 ∧ j = Δ then optimalTwoDeltaCount Δ n
  else 0

theorem optimalEdgePairLP_def (Δ n i j : ℕ) :
    optimalEdgePairLP Δ n i j =
      if i = 1 ∧ j = Δ then optimalOneDeltaCount Δ n
      else if i = 2 ∧ j = Δ then optimalTwoDeltaCount Δ n
      else 0 := rfl

@[simp]
theorem optimalEdgePairLP_one_delta (Δ n : ℕ) :
    optimalEdgePairLP Δ n 1 Δ = optimalOneDeltaCount Δ n := by
  simp [optimalEdgePairLP]

@[simp]
theorem optimalEdgePairLP_two_delta (Δ n : ℕ) :
    optimalEdgePairLP Δ n 2 Δ = optimalTwoDeltaCount Δ n := by
  simp [optimalEdgePairLP]

@[simp]
theorem optimalEdgePairLP_of_ne {Δ n i j : ℕ}
    (hne1 : ¬ (i = 1 ∧ j = Δ)) (hne2 : ¬ (i = 2 ∧ j = Δ)) :
    optimalEdgePairLP Δ n i j = 0 := by
  simp [optimalEdgePairLP, hne1, hne2]

/-! ### 2. Dual Slack Factorizations and Feasibility -/

/-- The dual constraint at `(1, Δ)` is tight whenever `1 ≤ Δ`. -/
@[simp]
theorem sigmaDualSlack_one_delta {Δ : ℕ} (hΔ : 1 ≤ Δ) :
    sigmaDualSlack Δ 1 Δ = 0 := by
  have hΔ0 : (Δ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold sigmaDualSlack sigmaDualLambda sigmaDualMu
  field_simp
  ring

/-- The dual constraint at `(2, Δ)` is tight whenever `1 ≤ Δ`. -/
@[simp]
theorem sigmaDualSlack_two_delta {Δ : ℕ} (hΔ : 1 ≤ Δ) :
    sigmaDualSlack Δ 2 Δ = 0 := by
  have hΔ0 : (Δ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold sigmaDualSlack sigmaDualLambda sigmaDualMu
  field_simp
  ring

/-- Algebraic factorization of `Δ * j * F(1, j)` for `4 ≤ Δ` and `1 ≤ j`. -/
theorem mul_sigmaDualSlack_one {Δ : ℕ} (hΔ : 4 ≤ Δ) {j : ℕ} (hj : 1 ≤ j) :
    (Δ : ℝ) * (j : ℝ) * sigmaDualSlack Δ 1 j =
      ((Δ : ℝ) - (j : ℝ)) *
        ((Δ : ℝ) * (j : ℝ) ^ 2 + ((Δ : ℝ) ^ 2 - 2 * (Δ : ℝ)) * (j : ℝ) +
          (4 * (Δ : ℝ) - 6)) := by
  have hΔ0 : (Δ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hj0 : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold sigmaDualSlack sigmaDualLambda sigmaDualMu
  field_simp
  ring

/-- Algebraic factorization of `Δ * j * F(2, j)` for `4 ≤ Δ` and `1 ≤ j`. -/
theorem mul_sigmaDualSlack_two {Δ : ℕ} (hΔ : 4 ≤ Δ) {j : ℕ} (hj : 1 ≤ j) :
    (Δ : ℝ) * (j : ℝ) * sigmaDualSlack Δ 2 j =
      ((Δ : ℝ) - (j : ℝ)) *
        ((Δ : ℝ) * (j : ℝ) ^ 2 + ((Δ : ℝ) ^ 2 - 4 * (Δ : ℝ)) * (j : ℝ) +
          (4 * (Δ : ℝ) - 6)) := by
  have hΔ0 : (Δ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hj0 : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold sigmaDualSlack sigmaDualLambda sigmaDualMu
  field_simp
  ring

private lemma sigmaDualSlack_pos_three_le {Δ i j : ℕ} (hΔ : 4 ≤ Δ) (hi : 3 ≤ i)
    (hij : i ≤ j) (hj : j ≤ Δ) : 0 < sigmaDualSlack Δ i j := by
  have hΔr : (4 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
  have hir : (3 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
  have hijr : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
  have hjr : (j : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hj
  have hΔ0 : (Δ : ℝ) ≠ 0 := by linarith
  have hi0 : (0 : ℝ) < (i : ℝ) := by linarith
  have hj0 : (0 : ℝ) < (j : ℝ) := by linarith
  have hwi : 1 / (Δ : ℝ) ≤ 1 / (i : ℝ) :=
    one_div_le_one_div_of_le hi0 (hijr.trans hjr)
  have hwj : 1 / (Δ : ℝ) ≤ 1 / (j : ℝ) :=
    one_div_le_one_div_of_le hj0 hjr
  have hlam : 0 ≤ sigmaDualLambda Δ := by
    unfold sigmaDualLambda
    linarith
  have hdiff : ((i : ℝ) - (j : ℝ)) ^ 2 ≤ ((Δ : ℝ) - 3) ^ 2 := by
    nlinarith
  have hbound : 2 - 6 / (Δ : ℝ) ≤
      sigmaDualLambda Δ * (1 / (Δ : ℝ) + 1 / (Δ : ℝ)) + sigmaDualMu Δ -
        ((Δ : ℝ) - 3) ^ 2 := by
    unfold sigmaDualLambda sigmaDualMu
    field_simp
    linarith
  have hmain : sigmaDualLambda Δ * (1 / (Δ : ℝ) + 1 / (Δ : ℝ)) + sigmaDualMu Δ -
      ((Δ : ℝ) - 3) ^ 2 ≤ sigmaDualSlack Δ i j := by
    unfold sigmaDualSlack
    have hmul : sigmaDualLambda Δ * (1 / (Δ : ℝ) + 1 / (Δ : ℝ)) ≤
        sigmaDualLambda Δ * (1 / (i : ℝ) + 1 / (j : ℝ)) :=
      mul_le_mul_of_nonneg_left (add_le_add hwi hwj) hlam
    linarith
  have hpos : 0 < 2 - 6 / (Δ : ℝ) := by
    rw [sub_pos, div_lt_iff₀ (by linarith)]
    linarith
  linarith

/-- Strict positivity of the dual slack `F(i, j)` for `4 ≤ Δ` and `(i, j) ∉ {(1, Δ), (2, Δ)}`. -/
theorem sigmaDualSlack_pos {Δ : ℕ} (hΔ : 4 ≤ Δ) {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j)
    (hj : j ≤ Δ) (hne1 : ¬ (i = 1 ∧ j = Δ)) (hne2 : ¬ (i = 2 ∧ j = Δ)) :
    0 < sigmaDualSlack Δ i j := by
  have hΔr : (4 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
  have hj1 : 1 ≤ j := hi.trans hij
  have hjr : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
  rcases eq_or_lt_of_le hi with rfl | hi2
  · have hjlt : (j : ℝ) < (Δ : ℝ) := by
      exact_mod_cast Nat.lt_of_le_of_ne hj (fun h ↦ hne1 ⟨rfl, h⟩)
    have hmul : 0 < (Δ : ℝ) * (j : ℝ) * sigmaDualSlack Δ 1 j := by
      rw [mul_sigmaDualSlack_one hΔ hj1]
      have hfac1 : 0 < (Δ : ℝ) - (j : ℝ) := by linarith
      have hfac2 : 0 < (Δ : ℝ) * (j : ℝ) ^ 2 + ((Δ : ℝ) ^ 2 - 2 * (Δ : ℝ)) * (j : ℝ) +
          (4 * (Δ : ℝ) - 6) := by
        nlinarith
      exact mul_pos hfac1 hfac2
    exact pos_of_mul_pos_right hmul (by positivity)
  · rcases eq_or_lt_of_le (by omega : 2 ≤ i) with rfl | hi3
    · have hjlt : (j : ℝ) < (Δ : ℝ) := by
        exact_mod_cast Nat.lt_of_le_of_ne hj (fun h ↦ hne2 ⟨rfl, h⟩)
      have hmul : 0 < (Δ : ℝ) * (j : ℝ) * sigmaDualSlack Δ 2 j := by
        rw [mul_sigmaDualSlack_two hΔ hj1]
        have hfac1 : 0 < (Δ : ℝ) - (j : ℝ) := by linarith
        have hfac2 : 0 < (Δ : ℝ) * (j : ℝ) ^ 2 + ((Δ : ℝ) ^ 2 - 4 * (Δ : ℝ)) * (j : ℝ) +
            (4 * (Δ : ℝ) - 6) := by
          have hmid : 0 ≤ ((Δ : ℝ) ^ 2 - 4 * (Δ : ℝ)) * (j : ℝ) :=
            mul_nonneg (by nlinarith) (by positivity)
          nlinarith
        exact mul_pos hfac1 hfac2
      exact pos_of_mul_pos_right hmul (by positivity)
    · exact sigmaDualSlack_pos_three_le hΔ (by omega) hij hj

/-- Dual feasibility: `F(i, j) ≥ 0` for all `1 ≤ i ≤ j ≤ Δ` when `4 ≤ Δ`. -/
theorem sigmaDualSlack_nonneg {Δ : ℕ} (hΔ : 4 ≤ Δ) {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j)
    (hj : j ≤ Δ) : 0 ≤ sigmaDualSlack Δ i j := by
  by_cases h1 : i = 1 ∧ j = Δ
  · rcases h1 with ⟨rfl, rfl⟩
    exact (sigmaDualSlack_one_delta (by omega)).ge
  · by_cases h2 : i = 2 ∧ j = Δ
    · rcases h2 with ⟨rfl, rfl⟩
      exact (sigmaDualSlack_two_delta (by omega)).ge
    · exact (sigmaDualSlack_pos hΔ hi hij hj h1 h2).le

/-- Characterization of tight dual constraints for `4 ≤ Δ` and `1 ≤ i ≤ j ≤ Δ`. -/
theorem sigmaDualSlack_eq_zero_iff {Δ : ℕ} (hΔ : 4 ≤ Δ) {i j : ℕ} (hi : 1 ≤ i)
    (hij : i ≤ j) (hj : j ≤ Δ) :
    sigmaDualSlack Δ i j = 0 ↔ (i = 1 ∧ j = Δ) ∨ (i = 2 ∧ j = Δ) := by
  constructor
  · intro hzero
    by_contra hneither
    rw [not_or] at hneither
    exact (sigmaDualSlack_pos hΔ hi hij hj hneither.1 hneither.2).ne' hzero
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact sigmaDualSlack_one_delta (by omega)
    · exact sigmaDualSlack_two_delta (by omega)

/-! ### 3. Dual Penalty Identity and Weak Duality -/

/-- Dual penalty identity expressing `sigmaPairObjective Δ m` in terms of the dual bound minus
the dual-slack penalty sum whenever `m` satisfies the two LP equality constraints. -/
theorem sigmaPairObjective_eq_dual_sub_penalty {Δ n : ℕ} {m : ℕ → ℕ → ℝ}
    (hw : sigmaPairWeightSum Δ m = (n : ℝ))
    (he : sigmaPairEdgeSum Δ m = (n : ℝ) - 1) :
    sigmaPairObjective Δ m =
      (n : ℝ) * sigmaDualLambda Δ + ((n : ℝ) - 1) * sigmaDualMu Δ -
        ∑ i ∈ Finset.Icc 1 Δ, ∑ j ∈ Finset.Icc i Δ, sigmaDualSlack Δ i j * m i j := by
  have hpen :
      ∑ i ∈ Finset.Icc 1 Δ, ∑ j ∈ Finset.Icc i Δ, sigmaDualSlack Δ i j * m i j =
        sigmaDualLambda Δ * sigmaPairWeightSum Δ m + sigmaDualMu Δ * sigmaPairEdgeSum Δ m -
          sigmaPairObjective Δ m := by
    have hterm :
        (∑ i ∈ Finset.Icc 1 Δ, ∑ j ∈ Finset.Icc i Δ, sigmaDualSlack Δ i j * m i j) =
          ∑ i ∈ Finset.Icc 1 Δ, ∑ j ∈ Finset.Icc i Δ,
            (sigmaDualLambda Δ * (((1 : ℝ) / (i : ℝ) + (1 : ℝ) / (j : ℝ)) * m i j) +
              sigmaDualMu Δ * m i j - ((i : ℝ) - (j : ℝ)) ^ 2 * m i j) := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      unfold sigmaDualSlack
      ring
    rw [hterm]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rfl
  rw [hpen, hw, he]
  ring

/-- Weak duality upper bound for every primal-feasible degree-pair table when `4 ≤ Δ`. -/
theorem sigmaPairObjective_le_dual {Δ n : ℕ} {m : ℕ → ℕ → ℝ} (hΔ : 4 ≤ Δ)
    (hm : IsTreeEdgePairFeasible Δ n m) :
    sigmaPairObjective Δ m ≤ (n : ℝ) * sigmaDualLambda Δ + ((n : ℝ) - 1) * sigmaDualMu Δ := by
  rcases hm with ⟨hm0, hw, he⟩
  rw [sigmaPairObjective_eq_dual_sub_penalty hw he]
  have hpen_nonneg :
      0 ≤ ∑ i ∈ Finset.Icc 1 Δ, ∑ j ∈ Finset.Icc i Δ, sigmaDualSlack Δ i j * m i j := by
    refine Finset.sum_nonneg fun i hi ↦ Finset.sum_nonneg fun j hj ↦ ?_
    have hi' := Finset.mem_Icc.mp hi
    have hj' := Finset.mem_Icc.mp hj
    exact mul_nonneg (sigmaDualSlack_nonneg hΔ hi'.1 hj'.1 hj'.2) (hm0 i hi j hj)
  linarith

/-- Complementary slackness characterization of primal-feasible tables attaining the dual bound. -/
theorem sigmaPairObjective_eq_dual_iff {Δ n : ℕ} {m : ℕ → ℕ → ℝ} (hΔ : 4 ≤ Δ)
    (hm : IsTreeEdgePairFeasible Δ n m) :
    sigmaPairObjective Δ m = (n : ℝ) * sigmaDualLambda Δ + ((n : ℝ) - 1) * sigmaDualMu Δ ↔
      ∀ i ∈ Finset.Icc 1 Δ, ∀ j ∈ Finset.Icc i Δ,
        ¬ (i = 1 ∧ j = Δ) → ¬ (i = 2 ∧ j = Δ) → m i j = 0 := by
  rcases hm with ⟨hm0, hw, he⟩
  rw [sigmaPairObjective_eq_dual_sub_penalty hw he]
  have hinner_nonneg : ∀ i ∈ Finset.Icc 1 Δ,
      0 ≤ ∑ j ∈ Finset.Icc i Δ, sigmaDualSlack Δ i j * m i j := by
    intro i hi
    refine Finset.sum_nonneg fun j hj ↦ ?_
    have hi' := Finset.mem_Icc.mp hi
    have hj' := Finset.mem_Icc.mp hj
    exact mul_nonneg (sigmaDualSlack_nonneg hΔ hi'.1 hj'.1 hj'.2) (hm0 i hi j hj)
  have hsub :
      (n : ℝ) * sigmaDualLambda Δ + ((n : ℝ) - 1) * sigmaDualMu Δ -
          ∑ i ∈ Finset.Icc 1 Δ, ∑ j ∈ Finset.Icc i Δ, sigmaDualSlack Δ i j * m i j =
        (n : ℝ) * sigmaDualLambda Δ + ((n : ℝ) - 1) * sigmaDualMu Δ ↔
      ∑ i ∈ Finset.Icc 1 Δ, ∑ j ∈ Finset.Icc i Δ, sigmaDualSlack Δ i j * m i j = 0 := by
    constructor <;> intro h <;> linarith
  rw [hsub, Finset.sum_eq_zero_iff_of_nonneg hinner_nonneg]
  have hterm_zero_iff :
      (∀ i ∈ Finset.Icc 1 Δ, ∑ j ∈ Finset.Icc i Δ, sigmaDualSlack Δ i j * m i j = 0) ↔
        ∀ i ∈ Finset.Icc 1 Δ, ∀ j ∈ Finset.Icc i Δ, sigmaDualSlack Δ i j * m i j = 0 := by
    refine forall₂_congr fun i hi ↦ Finset.sum_eq_zero_iff_of_nonneg fun j hj ↦ ?_
    have hi' := Finset.mem_Icc.mp hi
    have hj' := Finset.mem_Icc.mp hj
    exact mul_nonneg (sigmaDualSlack_nonneg hΔ hi'.1 hj'.1 hj'.2) (hm0 i hi j hj)
  rw [hterm_zero_iff]
  constructor
  · intro hzero i hi j hj hne1 hne2
    have hi' := Finset.mem_Icc.mp hi
    have hj' := Finset.mem_Icc.mp hj
    have hpos : 0 < sigmaDualSlack Δ i j := sigmaDualSlack_pos hΔ hi'.1 hj'.1 hj'.2 hne1 hne2
    exact (mul_eq_zero.mp (hzero i hi j hj)).resolve_left hpos.ne'
  · intro hsupp i hi j hj
    have hΔ1 : 1 ≤ Δ := by omega
    by_cases h1 : i = 1 ∧ j = Δ
    · rcases h1 with ⟨rfl, rfl⟩
      rw [sigmaDualSlack_one_delta hΔ1, zero_mul]
    · by_cases h2 : i = 2 ∧ j = Δ
      · rcases h2 with ⟨rfl, rfl⟩
        rw [sigmaDualSlack_two_delta hΔ1, zero_mul]
      · rw [hsupp i hi j hj h1 h2, mul_zero]

/-! ### 4. Primal Feasibility, Strong Duality, and Unique Optimality -/

private lemma sum_Icc_eq_add_of_support {Δ : ℕ} (hΔ : 2 ≤ Δ) {f : ℕ → ℕ → ℝ}
    (hf : ∀ i ∈ Finset.Icc 1 Δ, ∀ j ∈ Finset.Icc i Δ,
      ¬ (i = 1 ∧ j = Δ) → ¬ (i = 2 ∧ j = Δ) → f i j = 0) :
    ∑ i ∈ Finset.Icc 1 Δ, ∑ j ∈ Finset.Icc i Δ, f i j = f 1 Δ + f 2 Δ := by
  have hsub : ({1, 2} : Finset ℕ) ⊆ Finset.Icc 1 Δ := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hout : ∀ i ∈ Finset.Icc 1 Δ, i ∉ ({1, 2} : Finset ℕ) →
      ∑ j ∈ Finset.Icc i Δ, f i j = 0 := by
    intro i hi hni
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hni
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    exact hf i hi j hj (fun h ↦ hni.1 h.1) (fun h ↦ hni.2 h.1)
  rw [← Finset.sum_subset hsub hout, Finset.sum_pair (by omega : (1 : ℕ) ≠ 2)]
  have hsum1 : ∑ j ∈ Finset.Icc 1 Δ, f 1 j = f 1 Δ := by
    refine Finset.sum_eq_single_of_mem Δ (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) ?_
    intro j hj hne
    exact hf 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) j hj
      (fun h ↦ hne h.2) (fun h ↦ by omega)
  have hsum2 : ∑ j ∈ Finset.Icc 2 Δ, f 2 j = f 2 Δ := by
    refine Finset.sum_eq_single_of_mem Δ (Finset.mem_Icc.mpr ⟨hΔ, le_rfl⟩) ?_
    intro j hj hne
    exact hf 2 (Finset.mem_Icc.mpr ⟨by omega, hΔ⟩) j hj
      (fun h ↦ by omega) (fun h ↦ hne h.2)
  rw [hsum1, hsum2]

/-- Positivity of `optimalOneDeltaCount` for `4 ≤ Δ` and `Δ + 2 ≤ n`. -/
theorem optimalOneDeltaCount_pos {Δ n : ℕ} (hΔ : 4 ≤ Δ) (hn : Δ + 2 ≤ n) :
    0 < optimalOneDeltaCount Δ n := by
  have hΔr : (4 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
  have hnr : (Δ : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast hn
  unfold optimalOneDeltaCount
  refine div_pos ?_ (by linarith)
  have hmul : ((Δ : ℝ) - 2) * ((Δ : ℝ) + 2) ≤ ((Δ : ℝ) - 2) * (n : ℝ) :=
    mul_le_mul_of_nonneg_left hnr (by linarith)
  have hbase : 0 < ((Δ : ℝ) - 2) * ((Δ : ℝ) + 2) + ((Δ : ℝ) + 2) := by nlinarith
  linarith

/-- Nonnegativity of `optimalOneDeltaCount` for `4 ≤ Δ` and any `n`. -/
theorem optimalOneDeltaCount_nonneg {Δ : ℕ} (hΔ : 4 ≤ Δ) (n : ℕ) :
    0 ≤ optimalOneDeltaCount Δ n := by
  have hΔr : (4 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
  unfold optimalOneDeltaCount
  refine div_nonneg ?_ (by linarith)
  have hmul : 0 ≤ ((Δ : ℝ) - 2) * (n : ℝ) :=
    mul_nonneg (by linarith) (Nat.cast_nonneg n)
  linarith

/-- Positivity of `optimalTwoDeltaCount` for `4 ≤ Δ` and `Δ + 2 ≤ n`. -/
theorem optimalTwoDeltaCount_pos {Δ n : ℕ} (hΔ : 4 ≤ Δ) (hn : Δ + 2 ≤ n) :
    0 < optimalTwoDeltaCount Δ n := by
  have hΔr : (4 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
  have hnr : (Δ : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast hn
  unfold optimalTwoDeltaCount
  refine div_pos ?_ (by linarith)
  linarith

/-- Nonnegativity of `optimalTwoDeltaCount` for `4 ≤ Δ` and `Δ + 1 ≤ n`. -/
theorem optimalTwoDeltaCount_nonneg {Δ n : ℕ} (hΔ : 4 ≤ Δ) (hn : Δ + 1 ≤ n) :
    0 ≤ optimalTwoDeltaCount Δ n := by
  have hΔr : (4 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
  have hnr : (Δ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn
  unfold optimalTwoDeltaCount
  refine div_nonneg ?_ (by linarith)
  linarith

/-- Degree-reciprocal sum of `optimalEdgePairLP` equals `n` for `4 ≤ Δ`. -/
theorem sigmaPairWeightSum_optimalEdgePairLP {Δ : ℕ} (hΔ : 4 ≤ Δ) (n : ℕ) :
    sigmaPairWeightSum Δ (optimalEdgePairLP Δ n) = (n : ℝ) := by
  unfold sigmaPairWeightSum
  rw [sum_Icc_eq_add_of_support (by omega : 2 ≤ Δ) (fun i _ j _ h1 h2 ↦ by
    simp [optimalEdgePairLP_of_ne h1 h2])]
  simp only [optimalEdgePairLP_one_delta, optimalEdgePairLP_two_delta]
  have hΔ0 : (Δ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold optimalOneDeltaCount optimalTwoDeltaCount
  field_simp
  ring

/-- Edge-count sum of `optimalEdgePairLP` equals `n - 1` for `4 ≤ Δ`. -/
theorem sigmaPairEdgeSum_optimalEdgePairLP {Δ : ℕ} (hΔ : 4 ≤ Δ) (n : ℕ) :
    sigmaPairEdgeSum Δ (optimalEdgePairLP Δ n) = (n : ℝ) - 1 := by
  unfold sigmaPairEdgeSum
  rw [sum_Icc_eq_add_of_support (by omega : 2 ≤ Δ) (fun i _ j _ h1 h2 ↦ by
    simp [optimalEdgePairLP_of_ne h1 h2])]
  simp only [optimalEdgePairLP_one_delta, optimalEdgePairLP_two_delta]
  have hΔ0 : (Δ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold optimalOneDeltaCount optimalTwoDeltaCount
  field_simp
  ring

/-- Primal feasibility of `optimalEdgePairLP Δ n` for `4 ≤ Δ` and `Δ + 1 ≤ n`. -/
theorem isTreeEdgePairFeasible_optimalEdgePairLP {Δ n : ℕ} (hΔ : 4 ≤ Δ)
    (hn : Δ + 1 ≤ n) : IsTreeEdgePairFeasible Δ n (optimalEdgePairLP Δ n) := by
  refine ⟨?_, sigmaPairWeightSum_optimalEdgePairLP hΔ n,
    sigmaPairEdgeSum_optimalEdgePairLP hΔ n⟩
  intro i _ j _
  by_cases h1 : i = 1 ∧ j = Δ
  · rcases h1 with ⟨rfl, rfl⟩
    rw [optimalEdgePairLP_one_delta]
    exact optimalOneDeltaCount_nonneg hΔ n
  · by_cases h2 : i = 2 ∧ j = Δ
    · rcases h2 with ⟨rfl, rfl⟩
      rw [optimalEdgePairLP_two_delta]
      exact optimalTwoDeltaCount_nonneg hΔ hn
    · rw [optimalEdgePairLP_of_ne h1 h2]

/-- Strong duality: the objective value of `optimalEdgePairLP Δ n` equals the dual objective. -/
theorem sigmaPairObjective_optimalEdgePairLP {Δ : ℕ} (hΔ : 4 ≤ Δ) (n : ℕ) :
    sigmaPairObjective Δ (optimalEdgePairLP Δ n) =
      (n : ℝ) * sigmaDualLambda Δ + ((n : ℝ) - 1) * sigmaDualMu Δ := by
  rw [sigmaPairObjective_eq_dual_sub_penalty (sigmaPairWeightSum_optimalEdgePairLP hΔ n)
    (sigmaPairEdgeSum_optimalEdgePairLP hΔ n)]
  rw [sum_Icc_eq_add_of_support (by omega : 2 ≤ Δ) (fun i _ j _ h1 h2 ↦ by
    simp [optimalEdgePairLP_of_ne h1 h2])]
  simp [sigmaDualSlack_one_delta (by omega : 1 ≤ Δ),
    sigmaDualSlack_two_delta (by omega : 1 ≤ Δ)]

/-- Optimality of `optimalEdgePairLP Δ n` over all primal-feasible tables when `4 ≤ Δ`. -/
theorem optimalEdgePairLP_maximizes {Δ n : ℕ} {m : ℕ → ℕ → ℝ} (hΔ : 4 ≤ Δ)
    (hm : IsTreeEdgePairFeasible Δ n m) :
    sigmaPairObjective Δ m ≤ sigmaPairObjective Δ (optimalEdgePairLP Δ n) := by
  rw [sigmaPairObjective_optimalEdgePairLP hΔ n]
  exact sigmaPairObjective_le_dual hΔ hm

/-- Uniqueness of `optimalEdgePairLP Δ n` among optimal primal-feasible tables when `4 ≤ Δ`. -/
theorem optimalEdgePairLP_unique {Δ n : ℕ} {m : ℕ → ℕ → ℝ} (hΔ : 4 ≤ Δ)
    (hm : IsTreeEdgePairFeasible Δ n m) :
    sigmaPairObjective Δ m = sigmaPairObjective Δ (optimalEdgePairLP Δ n) ↔
      ∀ i ∈ Finset.Icc 1 Δ, ∀ j ∈ Finset.Icc i Δ, m i j = optimalEdgePairLP Δ n i j := by
  constructor
  · intro hopt
    rw [sigmaPairObjective_optimalEdgePairLP hΔ n] at hopt
    have hsupp : ∀ i ∈ Finset.Icc 1 Δ, ∀ j ∈ Finset.Icc i Δ,
        ¬ (i = 1 ∧ j = Δ) → ¬ (i = 2 ∧ j = Δ) → m i j = 0 :=
      (sigmaPairObjective_eq_dual_iff hΔ hm).mp hopt
    rcases hm with ⟨_, hw, he⟩
    have he_pair : m 1 Δ + m 2 Δ = (n : ℝ) - 1 := by
      rw [← sum_Icc_eq_add_of_support (by omega : 2 ≤ Δ) hsupp]
      exact he
    have hw_pair : ((1 : ℝ) / 1 + 1 / (Δ : ℝ)) * m 1 Δ +
        ((1 : ℝ) / 2 + 1 / (Δ : ℝ)) * m 2 Δ = (n : ℝ) := by
      have hw_supp : ∀ i ∈ Finset.Icc 1 Δ, ∀ j ∈ Finset.Icc i Δ,
          ¬ (i = 1 ∧ j = Δ) → ¬ (i = 2 ∧ j = Δ) →
            ((1 : ℝ) / (i : ℝ) + (1 : ℝ) / (j : ℝ)) * m i j = 0 := by
        intro i hi j hj h1 h2
        rw [hsupp i hi j hj h1 h2, mul_zero]
      have hw_sum := sum_Icc_eq_add_of_support (by omega : 2 ≤ Δ) hw_supp
      unfold sigmaPairWeightSum at hw
      rw [hw_sum] at hw
      simpa using hw
    have hΔ0 : (Δ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hm1 : m 1 Δ = optimalOneDeltaCount Δ n := by
      calc m 1 Δ
          = 2 * ((((1 : ℝ) / 1 + 1 / (Δ : ℝ)) * m 1 Δ +
              ((1 : ℝ) / 2 + 1 / (Δ : ℝ)) * m 2 Δ) -
              ((1 : ℝ) / 2 + 1 / (Δ : ℝ)) * (m 1 Δ + m 2 Δ)) := by ring
        _ = 2 * ((n : ℝ) - ((1 : ℝ) / 2 + 1 / (Δ : ℝ)) * ((n : ℝ) - 1)) := by
              rw [hw_pair, he_pair]
        _ = optimalOneDeltaCount Δ n := by
              unfold optimalOneDeltaCount
              field_simp
              ring
    have hm2 : m 2 Δ = optimalTwoDeltaCount Δ n := by
      calc m 2 Δ
          = (m 1 Δ + m 2 Δ) - m 1 Δ := by ring
        _ = ((n : ℝ) - 1) - optimalOneDeltaCount Δ n := by rw [he_pair, hm1]
        _ = optimalTwoDeltaCount Δ n := by
              unfold optimalOneDeltaCount optimalTwoDeltaCount
              field_simp
              ring
    intro i hi j hj
    by_cases h1 : i = 1 ∧ j = Δ
    · rcases h1 with ⟨rfl, rfl⟩
      simpa using hm1
    · by_cases h2 : i = 2 ∧ j = Δ
      · rcases h2 with ⟨rfl, rfl⟩
        simpa using hm2
      · rw [hsupp i hi j hj h1 h2, optimalEdgePairLP_of_ne h1 h2]
  · intro heq
    unfold sigmaPairObjective
    refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ ?_
    rw [heq i hi j hj]

/-- For `4 ≤ Δ` and `Δ + 2 ≤ n`, `optimalEdgePairLP Δ n` is a strictly positive primal-feasible
maximizer of `sigmaPairObjective Δ`, and it is the unique optimal feasible table on
`1 ≤ i ≤ j ≤ Δ`. -/
theorem existsUnique_optimal_isTreeEdgePairFeasible {Δ n : ℕ} (hΔ : 4 ≤ Δ)
    (hn : Δ + 2 ≤ n) :
    IsTreeEdgePairFeasible Δ n (optimalEdgePairLP Δ n) ∧
      0 < optimalOneDeltaCount Δ n ∧
      0 < optimalTwoDeltaCount Δ n ∧
      (∀ m : ℕ → ℕ → ℝ, IsTreeEdgePairFeasible Δ n m →
        sigmaPairObjective Δ m ≤ sigmaPairObjective Δ (optimalEdgePairLP Δ n) ∧
        (sigmaPairObjective Δ m = sigmaPairObjective Δ (optimalEdgePairLP Δ n) ↔
          ∀ i ∈ Finset.Icc 1 Δ, ∀ j ∈ Finset.Icc i Δ,
            m i j = optimalEdgePairLP Δ n i j)) :=
  ⟨isTreeEdgePairFeasible_optimalEdgePairLP hΔ (by omega),
    optimalOneDeltaCount_pos hΔ hn,
    optimalTwoDeltaCount_pos hΔ hn,
    fun m hm ↦ ⟨optimalEdgePairLP_maximizes hΔ hm, optimalEdgePairLP_unique hΔ hm⟩⟩

/-! ### 5. Integrality Analysis and Counterexample -/

/-- Exact divisibility criterion for integrality of both optimal LP edge-pair counts. -/
theorem optimalCounts_int_iff {Δ n : ℕ} (hΔ : 4 ≤ Δ) (hn : Δ + 2 ≤ n) :
    (∃ a b : ℤ, (a : ℝ) = optimalOneDeltaCount Δ n ∧ (b : ℝ) = optimalTwoDeltaCount Δ n) ↔
      Δ ∣ 2 * (n - 1) := by
  have hΔ0 : (Δ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1n : 1 ≤ n := by omega
  have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub h1n, Nat.cast_one]
  have htwo : optimalTwoDeltaCount Δ n = ((2 * (n - 1) : ℕ) : ℝ) / (Δ : ℝ) - 2 := by
    unfold optimalTwoDeltaCount
    push_cast
    rw [hn1]
    field_simp
    ring
  have hone : optimalOneDeltaCount Δ n = ((n : ℝ) + 1) - ((2 * (n - 1) : ℕ) : ℝ) / (Δ : ℝ) := by
    unfold optimalOneDeltaCount
    push_cast
    rw [hn1]
    field_simp
    ring
  constructor
  · rintro ⟨a, b, _, hb⟩
    have hmul : (((b + 2 : ℤ) * (Δ : ℤ) : ℤ) : ℝ) = ((2 * (n - 1) : ℕ) : ℝ) := by
      have hsub : (b : ℝ) + 2 = ((2 * (n - 1) : ℕ) : ℝ) / (Δ : ℝ) := by linarith
      push_cast
      rw [hsub]
      push_cast
      field_simp
    have hz : (b + 2) * (Δ : ℤ) = ((2 * (n - 1) : ℕ) : ℤ) := Int.cast_injective hmul
    exact Int.ofNat_dvd.mp ⟨b + 2, by linarith⟩
  · rintro ⟨q, hq⟩
    refine ⟨(n : ℤ) + 1 - (q : ℤ), (q : ℤ) - 2, ?_, ?_⟩
    · rw [hone, hq]
      push_cast
      field_simp
    · rw [htwo, hq]
      push_cast
      field_simp

/-- Counterexample `(Δ = 4, n = 7)` showing integral optimal LP edge-pair counts need not satisfy
`n ≡ 1 [MOD Δ]`. -/
theorem exists_integral_optimalLP_not_mod_one :
    4 ≤ 4 ∧ 4 + 2 ≤ 7 ∧
      (∃ a b : ℤ, (a : ℝ) = optimalOneDeltaCount 4 7 ∧ (b : ℝ) = optimalTwoDeltaCount 4 7) ∧
      ¬ (7 ≡ 1 [MOD 4]) := by
  refine ⟨le_rfl, by decide, ⟨5, 1, ?_, ?_⟩, by decide⟩
  · norm_num [optimalOneDeltaCount]
  · norm_num [optimalTwoDeltaCount]

/-- Equivalence between `n ≡ 1 [MOD Δ]` and integrality of the induced degree-2 vertex count
`m_{2, Δ} / 2`. -/
theorem optimalVertexCounts_int_iff {Δ n : ℕ} (hΔ : 4 ≤ Δ) (hn : Δ + 2 ≤ n) :
    (∃ k : ℤ, (k : ℝ) = optimalTwoDeltaCount Δ n / 2) ↔ n ≡ 1 [MOD Δ] := by
  have hΔ0 : (Δ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1n : 1 ≤ n := by omega
  have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub h1n, Nat.cast_one]
  have hhalf : optimalTwoDeltaCount Δ n / 2 = ((n - 1 : ℕ) : ℝ) / (Δ : ℝ) - 1 := by
    unfold optimalTwoDeltaCount
    rw [hn1]
    field_simp
    ring
  have hdvd_iff : Δ ∣ n - 1 ↔ n ≡ 1 [MOD Δ] := by
    rw [Nat.ModEq, Nat.mod_eq_of_lt (by omega : 1 < Δ)]
    constructor
    · rintro ⟨q, hq⟩
      have hnq : n = Δ * q + 1 := by omega
      rw [hnq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : 1 < Δ)]
    · intro hmod
      refine ⟨n / Δ, ?_⟩
      have hdiv := Nat.div_add_mod n Δ
      omega
  rw [← hdvd_iff]
  constructor
  · rintro ⟨k, hk⟩
    have hmul : (((k + 1 : ℤ) * (Δ : ℤ) : ℤ) : ℝ) = ((n - 1 : ℕ) : ℝ) := by
      push_cast
      have hsub : (k : ℝ) + 1 = ((n - 1 : ℕ) : ℝ) / (Δ : ℝ) := by linarith
      rw [hsub]
      field_simp
    have hz : (k + 1) * (Δ : ℤ) = ((n - 1 : ℕ) : ℤ) := Int.cast_injective hmul
    exact Int.ofNat_dvd.mp ⟨k + 1, by linarith⟩
  · rintro ⟨q, hq⟩
    refine ⟨(q : ℤ) - 1, ?_⟩
    rw [hhalf, hq]
    push_cast
    field_simp

/-! ### 6. Concrete Benchmark Evaluation (`Δ = 4, n = 9`) -/

/-- At `Δ = 4, n = 9`, the optimal `(1, 4)` multiplicity equals `6`. -/
theorem optimalOneDeltaCount_four_nine : optimalOneDeltaCount 4 9 = 6 := by
  norm_num [optimalOneDeltaCount]

/-- At `Δ = 4, n = 9`, the optimal `(2, 4)` multiplicity equals `2`. -/
theorem optimalTwoDeltaCount_four_nine : optimalTwoDeltaCount 4 9 = 2 := by
  norm_num [optimalTwoDeltaCount]

/-- At `Δ = 4, n = 9`, the optimal LP objective equals `62`. -/
theorem sigmaPairObjective_optimalEdgePairLP_four_nine :
    sigmaPairObjective 4 (optimalEdgePairLP 4 9) = 62 := by
  rw [sigmaPairObjective_optimalEdgePairLP (by omega) 9]
  norm_num [sigmaDualLambda, sigmaDualMu]

end Papers.arxiv_2602_14241
