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

public import Mathlib.Data.Rat.Cast.Order
public import Papers.arxiv_2602_01262.Defs

import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.Acyclic

/-!
# Decomposition of $\sigma(T)$ and the Reduced Optimization Problem ($P_{\min}(n)$)

This module formalizes Subsection 2.1 of Milan Bašić, *Trees with
maximum $\sigma$-irregularity under a prescribed maximum degree 6* (`arXiv:2602.01262`).

We eliminate $m_{1,6}(T)$ and $m_{2,6}(T)$ via the handshake system to prove Equations (10)–(11)
(`\label{eq:m16-general}` and `\label{eq:m26-general}`), establish the exact linear decomposition
$\sigma(T) = (22n - 4) - P(T)$, prove that $\mathcal{T}_n^{(6)}$ is nonempty for every $n \ge 7$,
define the minimum penalty $P_{\min}(n)$ (`minPenalty`), and prove that maximizing $\sigma(T)$ over
$\mathcal{T}_n^{(6)}$ is equivalent to attaining $P(T) = P_{\min}(n)$.

## Main declarations

* `Papers.arxiv_2602_01262.baseConst`: constant term $C(n) = 22n - 4$ in
  $\sigma(T) = C(n) - P(T)$.
* `Papers.arxiv_2602_01262.IsMaxDegSixTree.edgeDegreeCount_one_six_eq`,
  `Papers.arxiv_2602_01262.IsMaxDegSixTree.edgeDegreeCount_two_six_eq`,
  `Papers.arxiv_2602_01262.IsMaxDegSixTree.cast_sigmaIrregularity_eq_baseConst_sub_penalty`:
  elimination formulas and penalty
  decomposition $\sigma(T) = C(n) - P(T)$.
* `Papers.arxiv_2602_01262.exists_isMaxDegSixTree_fin`,
  `Papers.arxiv_2602_01262.minPenalty`,
  `Papers.arxiv_2602_01262.minPenalty_eq_iff`,
  `Papers.arxiv_2602_01262.IsMaxDegSixTree.maximizes_sigmaIrregularity_iff_penalty_eq_minPenalty`:
  nonemptiness of $\mathcal{T}_n^{(6)}$ for $n \ge 7$, minimum penalty $P_{\min}(n)$, and
  equivalence between maximizing $\sigma(T)$ and minimizing $P(T)$.

## Source correspondence

* Equations `\label{eq:m16-general}`, `\label{eq:m26-general}`:
  `IsMaxDegSixTree.edgeDegreeCount_one_six_eq`, `IsMaxDegSixTree.edgeDegreeCount_two_six_eq`.
* Subsection 2.1:
  `IsMaxDegSixTree.cast_sigmaIrregularity_eq_baseConst_sub_penalty`, `minPenalty`,
  `IsMaxDegSixTree.maximizes_sigmaIrregularity_iff_penalty_eq_minPenalty`.

## Formalization Notes

None in Subsection 2.1. (For $1 \le n \le 6$, $\mathcal{T}_n^{(6)}$ is empty because maximum degree
$6$ requires at least $7$ vertices; `exists_isMaxDegSixTree_fin` proves $\mathcal{T}_n^{(6)} \ne
\emptyset$ for all $n \ge 7$.)
-/

public section

open scoped Finset
open SimpleGraph

namespace Papers.arxiv_2602_01262

/-! ### 1. Elimination of $m_{1,6}$ and $m_{2,6}$ and Decomposition $\sigma(T) = C(n) - P(T)$ -/

/-- Base linear term $C(n) = 22n - 4$ in the decomposition $\sigma(T) = C(n) - P(T)$. -/
def baseConst (n : ℕ) : ℚ := 22 * (n : ℚ) - 4

theorem baseConst_def (n : ℕ) : baseConst n = 22 * (n : ℚ) - 4 := by rfl

@[simp]
theorem baseConst_apply (n : ℕ) : baseConst n = 22 * (n : ℚ) - 4 := by rfl

section Decomposition

variable {V : Type*}

namespace IsMaxDegSixTree

variable {T : SimpleGraph V} [Fintype V] [DecidableRel T.Adj]

/-- Equation `\label{eq:m16-general}`: explicit elimination of $m_{1,6}(T)$ in terms of $n$ and
$\{m_{i,j}(T) : (i, j) \in S\}$. -/
theorem edgeDegreeCount_one_six_eq (hT : IsMaxDegSixTree T) :
    (T.edgeDegreeCount 1 6 : ℚ) =
      2 * (Fintype.card V : ℚ) / 3 + 4 / 3 +
        ∑ p ∈ penaltyPairs, alphaCoeff p.1 p.2 * (T.edgeDegreeCount p.1 p.2 : ℚ) := by
  have h7 := hT.seven_le_card
  have hni : (T.degreeCount 1 : ℚ) + T.degreeCount 2 + T.degreeCount 3 +
      T.degreeCount 4 + T.degreeCount 5 + T.degreeCount 6 = Fintype.card V := by
    exact_mod_cast hT.sum_degreeCount_eq
  have hdeg : (T.degreeCount 1 : ℚ) + 2 * T.degreeCount 2 + 3 * T.degreeCount 3 +
      4 * T.degreeCount 4 + 5 * T.degreeCount 5 + 6 * T.degreeCount 6 =
      2 * (Fintype.card V : ℚ) - 2 := by
    have h := hT.sum_mul_degreeCount_eq
    have hq : ((2 * Fintype.card V - 2 : ℕ) : ℚ) = 2 * (Fintype.card V : ℚ) - 2 := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [← hq]
    exact_mod_cast h
  have h1 : (T.edgeDegreeCount 1 2 : ℚ) + T.edgeDegreeCount 1 3 + T.edgeDegreeCount 1 4 +
      T.edgeDegreeCount 1 5 + T.edgeDegreeCount 1 6 = T.degreeCount 1 := by
    exact_mod_cast hT.handshake_deg_one
  have h2 : (T.edgeDegreeCount 1 2 : ℚ) + 2 * T.edgeDegreeCount 2 2 + T.edgeDegreeCount 2 3 +
      T.edgeDegreeCount 2 4 + T.edgeDegreeCount 2 5 + T.edgeDegreeCount 2 6 =
      2 * T.degreeCount 2 := by
    exact_mod_cast hT.handshake_deg_two
  have h3 : (T.edgeDegreeCount 1 3 : ℚ) + T.edgeDegreeCount 2 3 + 2 * T.edgeDegreeCount 3 3 +
      T.edgeDegreeCount 3 4 + T.edgeDegreeCount 3 5 + T.edgeDegreeCount 3 6 =
      3 * T.degreeCount 3 := by
    exact_mod_cast hT.handshake_deg_three
  have h4 : (T.edgeDegreeCount 1 4 : ℚ) + T.edgeDegreeCount 2 4 + T.edgeDegreeCount 3 4 +
      2 * T.edgeDegreeCount 4 4 + T.edgeDegreeCount 4 5 + T.edgeDegreeCount 4 6 =
      4 * T.degreeCount 4 := by
    exact_mod_cast hT.handshake_deg_four
  have h5 : (T.edgeDegreeCount 1 5 : ℚ) + T.edgeDegreeCount 2 5 + T.edgeDegreeCount 3 5 +
      T.edgeDegreeCount 4 5 + 2 * T.edgeDegreeCount 5 5 + T.edgeDegreeCount 5 6 =
      5 * T.degreeCount 5 := by
    exact_mod_cast hT.handshake_deg_five
  have h6 : (T.edgeDegreeCount 1 6 : ℚ) + T.edgeDegreeCount 2 6 + T.edgeDegreeCount 3 6 +
      T.edgeDegreeCount 4 6 + T.edgeDegreeCount 5 6 + 2 * T.edgeDegreeCount 6 6 =
      6 * T.degreeCount 6 := by
    exact_mod_cast hT.handshake_deg_six
  have h11 : (T.edgeDegreeCount 1 1 : ℚ) = 0 := by exact_mod_cast hT.edgeDegreeCount_one_one
  rw [penaltyPairs_eq_insert]
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Nat.reduceEqDiff,
    and_self, and_false, false_and, or_self, not_false_eq_true, Finset.sum_insert,
    Finset.sum_singleton, alphaCoeff_def]
  norm_num [h11]
  linarith

/-- Equation `\label{eq:m26-general}`: explicit elimination of $m_{2,6}(T)$ in terms of $n$ and
$\{m_{i,j}(T) : (i, j) \in S\}$. -/
theorem edgeDegreeCount_two_six_eq (hT : IsMaxDegSixTree T) :
    (T.edgeDegreeCount 2 6 : ℚ) =
      (Fintype.card V : ℚ) / 3 - 7 / 3 +
        ∑ p ∈ penaltyPairs, betaCoeff p.1 p.2 * (T.edgeDegreeCount p.1 p.2 : ℚ) := by
  have h7 := hT.seven_le_card
  have hsum : (T.edgeDegreeCount 1 6 : ℚ) + T.edgeDegreeCount 2 6 +
      ∑ p ∈ penaltyPairs, (T.edgeDegreeCount p.1 p.2 : ℚ) = (Fintype.card V : ℚ) - 1 := by
    have h := hT.sum_edgeDegreeCount_penaltyPairs
    have hq : ((Fintype.card V - 1 : ℕ) : ℚ) = (Fintype.card V : ℚ) - 1 := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [← hq]
    exact_mod_cast h
  have hm16 := hT.edgeDegreeCount_one_six_eq
  have hab : ∑ p ∈ penaltyPairs,
      (alphaCoeff p.1 p.2 + betaCoeff p.1 p.2 + 1) * (T.edgeDegreeCount p.1 p.2 : ℚ) = 0 := by
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    rw [alphaCoeff_def, betaCoeff_def]
    ring
  have hsplit : ∑ p ∈ penaltyPairs,
      (alphaCoeff p.1 p.2 + betaCoeff p.1 p.2 + 1) * (T.edgeDegreeCount p.1 p.2 : ℚ) =
      (∑ p ∈ penaltyPairs, alphaCoeff p.1 p.2 * (T.edgeDegreeCount p.1 p.2 : ℚ)) +
      (∑ p ∈ penaltyPairs, betaCoeff p.1 p.2 * (T.edgeDegreeCount p.1 p.2 : ℚ)) +
      (∑ p ∈ penaltyPairs, (T.edgeDegreeCount p.1 p.2 : ℚ)) := by
    simp only [add_mul, one_mul, Finset.sum_add_distrib]
  linarith

/-- Fundamental penalty decomposition: for every tree
$T \in \mathcal{T}_n^{(6)}$, $\sigma(T) = (22n - 4) - P(T)$. -/
theorem cast_sigmaIrregularity_eq_baseConst_sub_penalty (hT : IsMaxDegSixTree T) :
    T.sigmaIrregularity = ((baseConst (Fintype.card V) - penalty T : ℚ) : ℝ) := by
  rw [sigmaIrregularity_eq_ratCast_sum_edgeDegreeCount (G := T) hT.maxDegree_eq.le]
  congr 1
  let U : Finset (ℕ × ℕ) :=
    (Finset.Icc (1 : ℕ) 6 ×ˢ Finset.Icc (1 : ℕ) 6).filter fun p ↦ p.1 ≤ p.2
  have hU_sum : ∑ i ∈ Finset.Icc (1 : ℕ) 6, ∑ j ∈ Finset.Icc i 6,
      ((i : ℚ) - (j : ℚ)) ^ 2 * (T.edgeDegreeCount i j : ℚ) =
      ∑ p ∈ U, sigmaCoeff p.1 p.2 * (T.edgeDegreeCount p.1 p.2 : ℚ) := by
    rw [Finset.sum_sigma (Finset.Icc (1 : ℕ) 6) (fun i ↦ Finset.Icc i 6)
      (fun p ↦ ((p.1 : ℚ) - (p.2 : ℚ)) ^ 2 * (T.edgeDegreeCount p.1 p.2 : ℚ)) |>.symm]
    refine Finset.sum_bij (fun q _ ↦ (q.1, q.2)) (fun q hq ↦ ?_) (fun q₁ _ q₂ _ h ↦ ?_)
      (fun p hp ↦ ?_) (fun _ _ ↦ by simp)
    · simp only [Finset.mem_sigma, Finset.mem_Icc] at hq
      simp only [U, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      exact ⟨⟨hq.1, by omega, hq.2.2⟩, hq.2.1⟩
    · injection h with h₁ h₂
      exact Sigma.ext h₁ (heq_of_eq h₂)
    · simp only [U, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
      exact ⟨⟨p.1, p.2⟩, by simp [hp.1.1, hp.1.2.2, hp.2], rfl⟩
  have h16 : (1, 6) ∈ U := by decide
  have h26 : (2, 6) ∈ U.erase (1, 6) := by decide
  have herase1 := Finset.add_sum_erase U
    (fun p ↦ sigmaCoeff p.1 p.2 * (T.edgeDegreeCount p.1 p.2 : ℚ)) h16
  have herase2 := Finset.add_sum_erase (U.erase (1, 6))
    (fun p ↦ sigmaCoeff p.1 p.2 * (T.edgeDegreeCount p.1 p.2 : ℚ)) h26
  have hdecomp : (∑ i ∈ Finset.Icc (1 : ℕ) 6, ∑ j ∈ Finset.Icc i 6,
      ((i : ℚ) - (j : ℚ)) ^ 2 * (T.edgeDegreeCount i j : ℚ)) =
      sigmaCoeff 1 6 * (T.edgeDegreeCount 1 6 : ℚ) +
      sigmaCoeff 2 6 * (T.edgeDegreeCount 2 6 : ℚ) +
      ∑ p ∈ penaltyPairs, sigmaCoeff p.1 p.2 * (T.edgeDegreeCount p.1 p.2 : ℚ) := by
    rw [hU_sum, ← herase1, ← herase2, penaltyPairs_def]
    ring
  rw [hdecomp, hT.edgeDegreeCount_one_six_eq, hT.edgeDegreeCount_two_six_eq, baseConst_def,
    penalty_def]
  have hlin : sigmaCoeff 1 6 * (∑ p ∈ penaltyPairs, alphaCoeff p.1 p.2 *
        (T.edgeDegreeCount p.1 p.2 : ℚ)) +
      sigmaCoeff 2 6 * (∑ p ∈ penaltyPairs, betaCoeff p.1 p.2 *
        (T.edgeDegreeCount p.1 p.2 : ℚ)) +
      (∑ p ∈ penaltyPairs, sigmaCoeff p.1 p.2 * (T.edgeDegreeCount p.1 p.2 : ℚ)) =
      -∑ p ∈ penaltyPairs, penaltyCoeff p.1 p.2 * (T.edgeDegreeCount p.1 p.2 : ℚ) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [penaltyCoeff_def]
    ring
  have hc : sigmaCoeff 1 6 * (2 * (Fintype.card V : ℚ) / 3 + 4 / 3) +
      sigmaCoeff 2 6 * ((Fintype.card V : ℚ) / 3 - 7 / 3) =
      22 * (Fintype.card V : ℚ) - 4 := by
    rw [sigmaCoeff_def, sigmaCoeff_def]
    ring
  linarith

/-- Every tree $T \in \mathcal{T}_n^{(6)}$ has penalty $P(T) = (22n - 4) - \sigma(T)$,
and satisfies $\sigma(T) \le 22n - 4$. -/
theorem cast_sigmaIrregularity_le_baseConst (hT : IsMaxDegSixTree T) :
    T.sigmaIrregularity ≤ ((baseConst (Fintype.card V) : ℚ) : ℝ) := by
  rw [hT.cast_sigmaIrregularity_eq_baseConst_sub_penalty]
  exact_mod_cast (show baseConst (Fintype.card V) - penalty T ≤ baseConst (Fintype.card V) by
    linarith [penalty_nonneg T])

end IsMaxDegSixTree

/-! ### 2. Minimum Penalty $P_{\min}(n)$ (`minPenalty`) and Nonemptiness of $\mathcal{T}_n^{(6)}$ -/

private def witnessMaxDegSixGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj u v :=
    (u.1 = 0 ∧ 1 ≤ v.1 ∧ v.1 ≤ 6) ∨
    (v.1 = 0 ∧ 1 ≤ u.1 ∧ u.1 ≤ 6) ∨
    (6 ≤ u.1 ∧ v.1 = u.1 + 1) ∨
    (6 ≤ v.1 ∧ u.1 = v.1 + 1)
  symm := ⟨fun _ _ h ↦ by
    rcases h with h | h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inr (Or.inr (Or.inl h))⟩
  loopless := ⟨fun v h ↦ by
    rcases h with ⟨h0, h1, _⟩ | ⟨h0, h1, _⟩ | ⟨_, h1⟩ | ⟨_, h1⟩ <;> omega⟩

private instance instDecidableRelWitnessMaxDegSixGraph (n : ℕ) :
    DecidableRel (witnessMaxDegSixGraph n).Adj := fun u v ↦ by
  unfold witnessMaxDegSixGraph
  dsimp only
  infer_instance

/-- For every $n \ge 7$, $\mathcal{T}_n^{(6)}$ is nonempty (realized on `Fin n` by a $6$-star with
a path tail of length $n - 7$). -/
theorem exists_isMaxDegSixTree_fin {n : ℕ} (hn : 7 ≤ n) :
    ∃ (T : SimpleGraph (Fin n)) (_ : DecidableRel T.Adj), IsMaxDegSixTree T := by
  let G := witnessMaxDegSixGraph n
  have hconn : G.Connected := by
    have _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    refine Connected.mk fun u v ↦ ?_
    suffices h0 : ∀ w : Fin n, G.Reachable ⟨0, by omega⟩ w by
      exact (h0 u).symm.trans (h0 v)
    intro ⟨k, hk⟩
    induction k with
    | zero => exact Reachable.refl _
    | succ m ih =>
      by_cases hm6 : m + 1 ≤ 6
      · refine Adj.reachable ?_
        exact Or.inl ⟨rfl, by dsimp only; omega, hm6⟩
      · refine (ih (by omega)).trans (Adj.reachable ?_)
        exact Or.inr (Or.inr (Or.inl ⟨by dsimp only; omega, rfl⟩))
  have hacyc : G.IsAcyclic := by
    refine SimpleGraph.isAcyclic_of_forall_adj_le_eq (fun x : Fin n ↦ x.1) ?_
    intro v u w huv hvw huv_le hvw_le
    have hparent : ∀ x y : Fin n, G.Adj x y → y.1 ≤ x.1 →
        y.1 = if x.1 ≤ 6 then 0 else x.1 - 1 := by
      intro x y hxy hyx
      split_ifs with hx6
      · rcases hxy with ⟨_, _, _⟩ | ⟨hy0, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      · rcases hxy with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    exact Fin.ext ((hparent v u huv huv_le).trans (hparent v w hvw hvw_le).symm)
  have hdeg0 : G.degree ⟨0, by omega⟩ = 6 := by
    rw [← card_neighborFinset_eq_degree]
    let S6 : Finset (Fin n) :=
      {⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩}
    have hset : G.neighborFinset ⟨0, by omega⟩ = S6 := by
      ext ⟨x, hx⟩
      rw [SimpleGraph.mem_neighborFinset]
      dsimp only [G, witnessMaxDegSixGraph, S6]
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
      constructor <;> intro h
      · rcases h with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      · rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact Or.inl ⟨trivial, by omega, by omega⟩
    rw [hset]
    repeat (rw [Finset.card_insert_of_notMem (by simp [Fin.ext_iff])])
    simp
  have hdeg_le : ∀ v : Fin n, G.degree v ≤ 6 := by
    intro v
    by_cases hv0 : v = ⟨0, by omega⟩
    · rw [hv0, hdeg0]
    · have hv_pos : 1 ≤ v.1 := by
        have : v.1 ≠ 0 := fun h ↦ hv0 (Fin.ext h)
        omega
      by_cases hv5 : v.1 ≤ 5
      · have hsub : G.neighborFinset v ⊆ {⟨0, by omega⟩} := by
          intro y hy
          rw [SimpleGraph.mem_neighborFinset] at hy
          rw [Finset.mem_singleton, Fin.ext_iff]
          dsimp only
          rcases hy with ⟨_, _, _⟩ | ⟨hy0, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
        exact (card_neighborFinset_eq_degree G v).symm.trans_le
          ((Finset.card_le_card hsub).trans (by simp))
      · by_cases hv6 : v.1 = 6
        · by_cases hn7 : n = 7
          · have hsub : G.neighborFinset v ⊆ {⟨0, by omega⟩} := by
              intro y hy
              rw [SimpleGraph.mem_neighborFinset] at hy
              rw [Finset.mem_singleton, Fin.ext_iff]
              dsimp only
              have hy_lt := y.2
              rcases hy with ⟨_, _, _⟩ | ⟨hy0, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
            exact (card_neighborFinset_eq_degree G v).symm.trans_le
              ((Finset.card_le_card hsub).trans (by simp))
          · have hsub : G.neighborFinset v ⊆ {⟨0, by omega⟩, ⟨7, by omega⟩} := by
              intro y hy
              rw [SimpleGraph.mem_neighborFinset] at hy
              simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
              rcases hy with ⟨_, _, _⟩ | ⟨hy0, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
            exact (card_neighborFinset_eq_degree G v).symm.trans_le
              ((Finset.card_le_card hsub).trans (Finset.card_le_two.trans (by omega)))
        · have hv7 : 7 ≤ v.1 := by omega
          by_cases hlast : v.1 + 1 < n
          · have hsub : G.neighborFinset v ⊆
                {⟨v.1 - 1, by omega⟩, ⟨v.1 + 1, hlast⟩} := by
              intro y hy
              rw [SimpleGraph.mem_neighborFinset] at hy
              simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
              rcases hy with ⟨_, _, _⟩ | ⟨hy0, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
            exact (card_neighborFinset_eq_degree G v).symm.trans_le
              ((Finset.card_le_card hsub).trans (Finset.card_le_two.trans (by omega)))
          · have hsub : G.neighborFinset v ⊆ {⟨v.1 - 1, by omega⟩} := by
              intro y hy
              rw [SimpleGraph.mem_neighborFinset] at hy
              rw [Finset.mem_singleton, Fin.ext_iff]
              dsimp only
              have hy_lt := y.2
              rcases hy with ⟨_, _, _⟩ | ⟨hy0, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
            exact (card_neighborFinset_eq_degree G v).symm.trans_le
              ((Finset.card_le_card hsub).trans (by simp))
  refine ⟨G, inferInstance, ?_⟩
  rw [isMaxDegSixTree_iff]
  refine ⟨⟨hconn, hacyc⟩, le_antisymm ?_ ?_⟩
  · have _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    obtain ⟨u, hu⟩ := G.exists_maximal_degree_vertex
    rw [hu]
    exact hdeg_le u
  · rw [← hdeg0]
    exact G.degree_le_maxDegree ⟨0, by omega⟩

/-- The finite set of penalty values attained by trees in $\mathcal{T}_n^{(6)}$ on `Fin n`. -/
noncomputable def penaltyFinset (n : ℕ) : Finset ℚ :=
  let _ := Classical.propDecidable
  ((Finset.range (22 * n + 1)).image fun s : ℕ ↦ baseConst n - (s : ℚ)).filter fun q ↦
    ∃ (T : SimpleGraph (Fin n)) (_ : DecidableRel T.Adj), IsMaxDegSixTree T ∧ penalty T = q

@[simp]
theorem mem_penaltyFinset_iff {n : ℕ} {q : ℚ} :
    q ∈ penaltyFinset n ↔
      ∃ (T : SimpleGraph (Fin n)) (_ : DecidableRel T.Adj),
        IsMaxDegSixTree T ∧ penalty T = q := by
  classical
  unfold penaltyFinset
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range]
  refine ⟨fun h ↦ h.2, ?_⟩
  rintro ⟨T, inst, hT, rfl⟩
  let s : ℕ := ∑ e ∈ T.edgeFinset,
    Sym2.lift ⟨fun u v ↦ ((T.degree u : ℤ) - (T.degree v : ℤ)).natAbs ^ 2,
      fun u v ↦ by dsimp only; rw [← Int.natAbs_neg, neg_sub]⟩ e
  have hs_real : T.sigmaIrregularity = (s : ℝ) := sigmaIrregularity_eq_natCast (G := T)
  have hdec := hT.cast_sigmaIrregularity_eq_baseConst_sub_penalty
  rw [Fintype.card_fin, hs_real] at hdec
  have hsq : (s : ℚ) = baseConst n - penalty T := by
    exact_mod_cast hdec
  have hle : (s : ℚ) ≤ baseConst n := by
    linarith [penalty_nonneg T]
  have hlt : (s : ℚ) < (22 * n + 1 : ℕ) := by
    rw [baseConst_def] at hle
    push_cast
    linarith
  refine ⟨⟨s, ?_, ?_⟩, ⟨T, inst, hT, rfl⟩⟩
  · exact_mod_cast hlt
  · linarith

theorem penaltyFinset_nonempty {n : ℕ} (hn : 7 ≤ n) : (penaltyFinset n).Nonempty := by
  obtain ⟨T, inst, hT⟩ := exists_isMaxDegSixTree_fin hn
  exact ⟨@penalty (Fin n) T _ inst, mem_penaltyFinset_iff.mpr ⟨T, inst, hT, rfl⟩⟩

/-- The minimum penalty $P_{\min}(n) = \min\{P(T) : T \in \mathcal{T}_n^{(6)}\}$ for $n \ge 7$
(defined as `0` when $\mathcal{T}_n^{(6)}$ is empty, i.e., $n < 7$). -/
noncomputable def minPenalty (n : ℕ) : ℚ :=
  if h : (penaltyFinset n).Nonempty then (penaltyFinset n).min' h else 0

theorem minPenalty_def (n : ℕ) :
    minPenalty n = if h : (penaltyFinset n).Nonempty then (penaltyFinset n).min' h else 0 := by
  rfl

/-- For every $n \ge 7$, $P_{\min}(n)$ is attained by a tree $T \in \mathcal{T}_n^{(6)}$ on
`Fin n`. -/
theorem exists_isMaxDegSixTree_penalty_eq_minPenalty {n : ℕ} (hn : 7 ≤ n) :
    ∃ (T : SimpleGraph (Fin n)) (_ : DecidableRel T.Adj),
      IsMaxDegSixTree T ∧ penalty T = minPenalty n := by
  have hne := penaltyFinset_nonempty hn
  have hmem : minPenalty n ∈ penaltyFinset n := by
    simp only [minPenalty_def, hne, ↓reduceDIte]
    exact Finset.min'_mem _ hne
  exact mem_penaltyFinset_iff.mp hmem

/-- Every tree $T \in \mathcal{T}_n^{(6)}$ on any finite vertex type `V` satisfies
$P_{\min}(|V|) \le P(T)$. -/
theorem IsMaxDegSixTree.minPenalty_le {T : SimpleGraph V} [Fintype V] [DecidableRel T.Adj]
    (hT : IsMaxDegSixTree T) :
    minPenalty (Fintype.card V) ≤ penalty T := by
  classical
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let T' : SimpleGraph (Fin (Fintype.card V)) := T.map e.toEmbedding
  have iso : T ≃g T' := SimpleGraph.Iso.map e T
  have hT' : IsMaxDegSixTree T' := (Iso.isMaxDegSixTree_iff iso).mp hT
  have hp : penalty T' = penalty T := Iso.penalty_eq iso.symm
  have hmem : penalty T ∈ penaltyFinset (Fintype.card V) :=
    mem_penaltyFinset_iff.mpr ⟨T', inferInstance, hT', hp⟩
  have hne : (penaltyFinset (Fintype.card V)).Nonempty := ⟨penalty T, hmem⟩
  simp only [minPenalty_def, hne, ↓reduceDIte]
  exact Finset.min'_le _ _ hmem

/-- Characterization of $P_{\min}(n) = c$ for $n \ge 7$: $c$ is attained by a tree in
$\mathcal{T}_n^{(6)}$ and is a lower bound on $P(T)$ across all $n$-vertex trees of maximum degree
$6$ in arbitrary universes `u, w`. -/
theorem minPenalty_eq_iff.{u, w} {n : ℕ} (hn : 7 ≤ n) {c : ℚ} :
    minPenalty n = c ↔
      (∃ (V' : Type u) (_ : Fintype V') (T : SimpleGraph V') (_ : DecidableRel T.Adj),
        Fintype.card V' = n ∧ IsMaxDegSixTree T ∧ penalty T = c) ∧
      (∀ (W' : Type w) [Fintype W'] (T' : SimpleGraph W') [DecidableRel T'.Adj],
        Fintype.card W' = n → IsMaxDegSixTree T' → c ≤ penalty T') := by
  constructor
  · rintro rfl
    obtain ⟨T, _, hT, hp⟩ := exists_isMaxDegSixTree_penalty_eq_minPenalty hn
    classical
    let T' : SimpleGraph (ULift.{u} (Fin n)) := T.map Equiv.ulift.symm.toEmbedding
    have iso : T ≃g T' := SimpleGraph.Iso.map Equiv.ulift.symm T
    refine ⟨⟨ULift.{u} (Fin n), inferInstance, T', inferInstance, by simp,
      (Iso.isMaxDegSixTree_iff iso).mp hT, (Iso.penalty_eq iso.symm).trans hp⟩, ?_⟩
    intro W' _ T' _ hcard hT'
    rw [← hcard]
    exact hT'.minPenalty_le
  · rintro ⟨⟨V', _, T, _, hcard, hT, rfl⟩, hlow⟩
    apply le_antisymm
    · rw [← hcard]
      exact hT.minPenalty_le
    · classical
      obtain ⟨T₀, _, hT₀, hp₀⟩ := exists_isMaxDegSixTree_penalty_eq_minPenalty hn
      let T₀' : SimpleGraph (ULift.{w} (Fin n)) := T₀.map Equiv.ulift.symm.toEmbedding
      have iso : T₀ ≃g T₀' := SimpleGraph.Iso.map Equiv.ulift.symm T₀
      have hT₀' : IsMaxDegSixTree T₀' := (Iso.isMaxDegSixTree_iff iso).mp hT₀
      have hp₀' : penalty T₀' = minPenalty n := (Iso.penalty_eq iso.symm).trans hp₀
      rw [← hp₀']
      exact hlow (ULift.{w} (Fin n)) T₀' (by simp) hT₀'

/-- Maximizing $\sigma(T)$ over $\mathcal{T}_n^{(6)}$ is equivalent to attaining
$P(T) = P_{\min}(n)$. -/
theorem IsMaxDegSixTree.maximizes_sigmaIrregularity_iff_penalty_eq_minPenalty.{w}
    {T : SimpleGraph V} [Fintype V] [DecidableRel T.Adj] (hT : IsMaxDegSixTree T) :
    (∀ (W' : Type w) [Fintype W'] (T' : SimpleGraph W') [DecidableRel T'.Adj],
      Fintype.card W' = Fintype.card V → IsMaxDegSixTree T' →
        T'.sigmaIrregularity ≤ T.sigmaIrregularity) ↔
      penalty T = minPenalty (Fintype.card V) := by
  have hn := hT.seven_le_card
  constructor
  · intro hmax
    apply le_antisymm _ hT.minPenalty_le
    classical
    obtain ⟨T₀, _, hT₀, hp₀⟩ := exists_isMaxDegSixTree_penalty_eq_minPenalty hn
    let T₀' : SimpleGraph (ULift.{w} (Fin (Fintype.card V))) :=
      T₀.map Equiv.ulift.symm.toEmbedding
    have iso : T₀ ≃g T₀' := SimpleGraph.Iso.map Equiv.ulift.symm T₀
    have hT₀' : IsMaxDegSixTree T₀' := (Iso.isMaxDegSixTree_iff iso).mp hT₀
    have hle : T₀.sigmaIrregularity ≤ T.sigmaIrregularity := by
      rw [iso.sigmaIrregularity_eq]
      exact hmax (ULift.{w} (Fin (Fintype.card V))) T₀' (by simp) hT₀'
    rw [hT₀.cast_sigmaIrregularity_eq_baseConst_sub_penalty,
      hT.cast_sigmaIrregularity_eq_baseConst_sub_penalty, Fintype.card_fin, hp₀] at hle
    have hq : baseConst (Fintype.card V) - minPenalty (Fintype.card V) ≤
        baseConst (Fintype.card V) - penalty T := by
      exact_mod_cast hle
    linarith
  · intro hmin W' _ T' _ hcard hT'
    have hle : penalty T ≤ penalty T' := by
      rw [hmin, ← hcard]
      exact hT'.minPenalty_le
    rw [hT'.cast_sigmaIrregularity_eq_baseConst_sub_penalty,
      hT.cast_sigmaIrregularity_eq_baseConst_sub_penalty, hcard]
    exact_mod_cast (show baseConst (Fintype.card V) - penalty T' ≤
      baseConst (Fintype.card V) - penalty T by linarith)

end Decomposition

end Papers.arxiv_2602_01262
