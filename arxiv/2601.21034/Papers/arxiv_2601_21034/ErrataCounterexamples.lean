module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steven Brown, "A proof of Spence's formula
   using the reciprocity law for Dedekind sums", arXiv:2601.21034 (Spence_proof_Arxiv.tex,
   2026-01-28), https://arxiv.org/abs/2601.21034. Original paper copyright (c) 2026 Steven Brown,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author or copyright holder is implied.
   See README.md. -/

public import Papers.arxiv_2601_21034.BasicProperties
public import Papers.arxiv_2601_21034.RadicalAndCounting

/-!
# Counterexample and Non-Vacuity Witnesses for `arXiv:2601.21034`

This module provides a concrete Lean counterexample to the literal printed form of Equation (16)
(`\label{eq:main}`, line 344 of `Spence_proof_Arxiv.tex`, `arXiv:2601.21034`, 2026-01-28), which
writes
$$\sum_{a \in \mathbb{U}(n)} \theta_n(a) = \frac{\varphi(n)}{n} \sum_{a \in \mathbb{U}(n)} a^2 -
\sum_{a \in \mathbb{U}(n)} \nu_n(a) a,$$
omitting the factor $a$ on the left-hand side.

At $n = 3$, $\mathbb{U}(3) = \{1, 2\}$, $\theta_3(1) = 1$, $\theta_3(2) = 2$, so the printed
left-hand side equals $1 + 2 = 3$, whereas the right-hand side equals
$\frac{2}{3}(1^2 + 2^2) - \bigl(-\frac{1}{3} \cdot 1 - \frac{2}{3} \cdot 2\bigr) = 5$.

All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2601_21034

open Finset

private lemma coprimeResidues_three : coprimeResidues 3 = {1, 2} := by decide

private lemma totient_three : (3 : ℕ).totient = 2 := by decide

private lemma thetaSum_three_one : thetaSum 3 ((1 : ℕ) : ℝ) = 1 := by
  rw [thetaSum_natCast_eq_card (by omega : 1 ≤ 3) 1,
    show ((Finset.Icc 1 1).filter (fun a ↦ a.Coprime 3)).card = 1 by decide]
  norm_num

private lemma thetaSum_three_two : thetaSum 3 ((2 : ℕ) : ℝ) = 2 := by
  rw [thetaSum_natCast_eq_card (by omega : 1 ≤ 3) 2,
    show ((Finset.Icc 1 2).filter (fun a ↦ a.Coprime 3)).card = 2 by decide]
  norm_num

private lemma nuSum_three_one : nuSum 3 ((1 : ℕ) : ℝ) = -(1 / 3) := by
  have h := thetaSum_add_nuSum (by omega : 1 ≤ 3) ((1 : ℕ) : ℝ)
  rw [thetaSum_three_one, totient_three] at h
  push_cast at h
  linarith

private lemma nuSum_three_two : nuSum 3 ((2 : ℕ) : ℝ) = -(2 / 3) := by
  have h := thetaSum_add_nuSum (by omega : 1 ≤ 3) ((2 : ℕ) : ℝ)
  rw [thetaSum_three_two, totient_three] at h
  push_cast at h
  linarith

private lemma lhs_literal_three :
    ∑ a ∈ coprimeResidues 3, thetaSum 3 (a : ℝ) = 3 := by
  rw [coprimeResidues_three, Finset.sum_pair (by decide), thetaSum_three_one, thetaSum_three_two]
  norm_num

private lemma lhs_repaired_three :
    ∑ a ∈ coprimeResidues 3, thetaSum 3 (a : ℝ) * (a : ℝ) = 5 := by
  rw [coprimeResidues_three, Finset.sum_pair (by decide), thetaSum_three_one, thetaSum_three_two]
  push_cast
  norm_num

private lemma rhs_three :
    ((3 : ℕ).totient : ℝ) / (3 : ℝ) * (∑ a ∈ coprimeResidues 3, (a : ℝ) ^ 2) -
      ∑ a ∈ coprimeResidues 3, nuSum 3 (a : ℝ) * (a : ℝ) = 5 := by
  rw [coprimeResidues_three, totient_three, Finset.sum_pair (by decide),
    Finset.sum_pair (by decide), nuSum_three_one, nuSum_three_two]
  push_cast
  norm_num

/-- Counterexample at `n = 3` (which satisfies `1 < n`) showing that omitting the factor `a`
from the LHS sum $\sum_{a \in \mathbb{U}(n)} \theta_n(a) a$ makes the linear identity fail: at
`n = 3`, the unweighted sum evaluates to `3` while the RHS evaluates to `5`. -/
theorem not_literal_eq_main_at_three :
    ∑ a ∈ coprimeResidues 3, thetaSum 3 (a : ℝ) ≠
      ((3 : ℕ).totient : ℝ) / (3 : ℝ) * (∑ a ∈ coprimeResidues 3, (a : ℝ) ^ 2) -
        ∑ a ∈ coprimeResidues 3, nuSum 3 (a : ℝ) * (a : ℝ) := by
  rw [lhs_literal_three, rhs_three]
  norm_num

/-- Universal negation showing that the literal printed form of Equation (16) (`\label{eq:main}`)
fails to hold for all integers `n > 1`. -/
theorem not_forall_literal_eq_main :
    ¬ ∀ n : ℕ, 1 < n →
      ∑ a ∈ coprimeResidues n, thetaSum n (a : ℝ) =
        ((n.totient : ℝ) / (n : ℝ)) * (∑ a ∈ coprimeResidues n, (a : ℝ) ^ 2) -
          ∑ a ∈ coprimeResidues n, nuSum n (a : ℝ) * (a : ℝ) :=
  fun h ↦ not_literal_eq_main_at_three (h 3 (by omega))

/-- Verification that the repaired weighted identity holds at `n = 3` with both sides equal to
`5`. -/
theorem repaired_eq_main_at_three :
    ∑ a ∈ coprimeResidues 3, thetaSum 3 (a : ℝ) * (a : ℝ) = 5 ∧
      ((3 : ℕ).totient : ℝ) / (3 : ℝ) * (∑ a ∈ coprimeResidues 3, (a : ℝ) ^ 2) -
        ∑ a ∈ coprimeResidues 3, nuSum 3 (a : ℝ) * (a : ℝ) = 5 :=
  ⟨lhs_repaired_three, rhs_three⟩

/-- Unconditional non-degenerate witness showing that the standing hypotheses `1 < n` and
`(coprimeResidues n).Nonempty` are jointly satisfiable (at `n = 3`, with
`1 ∈ coprimeResidues 3`). -/
theorem spence_standing_hypotheses_nonvacuous :
    ∃ n : ℕ, 1 < n ∧ (coprimeResidues n).Nonempty :=
  ⟨3, by omega, ⟨1, by decide⟩⟩

/-- Unconditional non-degenerate joint witness showing that all hypotheses of
`spence_formula_general` (and its specializations) are jointly satisfiable on a non-singleton
reduced residue system (`n = 3`, `φ(3) = 2 > 1`, `m = 3`, `a = coprimeSeq 3`). -/
theorem spence_general_hypotheses_nonvacuous :
    ∃ (n m : ℕ) (a : Fin n.totient → ℕ),
      1 < n ∧ 1 < n.totient ∧ Squarefree m ∧ m.primeFactors = n.primeFactors ∧
        StrictMono a ∧ (∀ j, 0 < a j) ∧ (∀ j, a j < n) ∧ (∀ j, (a j).Coprime n) :=
  ⟨3, 3, coprimeSeq 3, by omega, by decide,
    (fun x hx ↦ by
      have hle : x * x ≤ 3 := Nat.le_of_dvd (by decide) hx
      have hx0 : x ≠ 0 := fun h ↦ by simp [h] at hx
      have hx1 : x = 1 := by nlinarith [show 1 ≤ x by omega]
      subst hx1; simp),
    rfl, coprimeSeq_strictMono 3, coprimeSeq_pos 3,
    fun j ↦ coprimeSeq_lt (by omega) j, coprimeSeq_coprime 3⟩

end Papers.arxiv_2601_21034
