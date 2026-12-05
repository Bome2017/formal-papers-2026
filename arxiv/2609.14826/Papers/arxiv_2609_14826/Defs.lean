module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mubin Shaikh, "Variance of random greedy
   independent sets in triangle-free graphs", arXiv:2609.14826,
   https://arxiv.org/abs/2609.14826. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.GreedyIndepSet.Basic
public import PaperLib.Combinatorics.SimpleGraph.GreedyIndepSet.LowerBound

import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Definitions, Deletion Stability, and First-Choice Biases

Section 2 setup and foundational estimates from Mubin Shaikh,
*"Variance of random greedy independent sets in triangle-free graphs"* (`arXiv:2609.14826v1`),
under standard Lean axioms: conditional first-choice means $a_u(G) = 1 + \mu(R_u)$, centered
first-choice biases $b_u(G) = \mu(G) - a_u(G)$, the finite-order coefficient sequence $c_n$,
first-choice averaging and zero-sum identities, expected vertex-deletion stability and
induced-subgraph Lipschitz continuity, the elementary degree bound on $\lvert b_x(G) \rvert$,
and the law of total variance decomposition.

## Main declarations

- `Papers.arxiv_2609_14826.firstChoiceMean`, `Papers.arxiv_2609_14826.firstChoiceBias`,
  `Papers.arxiv_2609_14826.coeffSeq`: conditional first-choice mean $a_u(G)$, centered bias
  $b_u(G)$, and finite-order coefficient sequence $c_n$.
- `Papers.arxiv_2609_14826.coeffSeq_nonneg`, `Papers.arxiv_2609_14826.coeffSeq_le_one`,
  `Papers.arxiv_2609_14826.coeffSeq_strictMonoOn`, `Papers.arxiv_2609_14826.coeffSeq_mono`:
  nonnegativity, unit bound, and monotonicity of $c_n$.
- `Papers.arxiv_2609_14826.greedyIndepMean_eq_avg_firstChoiceMean`,
  `Papers.arxiv_2609_14826.sum_firstChoiceBias_eq_zero`: first-choice mean and zero-sum bias
  identities.
- `Papers.arxiv_2609_14826.expected_symmDiff_erase_le_one`,
  `Papers.arxiv_2609_14826.integral_card_symmDiff_erase_le_one`,
  `Papers.arxiv_2609_14826.abs_greedyIndepMean_sub_erase_le_one`,
  `Papers.arxiv_2609_14826.abs_greedyIndepMean_induce_sub_le`: expected deletion stability and
  induced-subgraph Lipschitz bound.
- `Papers.arxiv_2609_14826.greedyIndepMean_sub_neighborSet_eq_firstChoiceMean`,
  `Papers.arxiv_2609_14826.abs_firstChoiceBias_eq_abs_sub_neighborSet`,
  `Papers.arxiv_2609_14826.abs_firstChoiceBias_le_degree`: neighborhood-deletion mean identity
  and crude degree bound on $\lvert b_x(G) \rvert$.
- `Papers.arxiv_2609_14826.greedyIndepVar_eq_avg_add_bias_sq`: law of total variance under
  first-choice conditioning.

## Source correspondence

Source file: `variance-triangle-free-graphs.tex`
(`arXiv:2609.14826v1`):
- Lines 71--79 (`R_u`, `a_u(G)`, `b_u(G)`, `c_n`): `SimpleGraph.residualGraph`, `firstChoiceMean`,
  `firstChoiceBias`, `coeffSeq`, `coeffSeq_nonneg`, `coeffSeq_le_one`, `coeffSeq_strictMonoOn`.
-  (lines 76--78): `greedyIndepMean_eq_avg_firstChoiceMean`,
  `sum_firstChoiceBias_eq_zero`.
- , ,  (lines 81--103):
  `expected_symmDiff_erase_le_one`, `integral_card_symmDiff_erase_le_one`,
  `abs_greedyIndepMean_sub_erase_le_one`, `abs_greedyIndepMean_induce_sub_le`.
-  (lines 106--109): `greedyIndepMean_sub_neighborSet_eq_firstChoiceMean`,
  `abs_firstChoiceBias_eq_abs_sub_neighborSet`, `abs_firstChoiceBias_le_degree`.
-  (lines 195--197): `greedyIndepVar_eq_avg_add_bias_sq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_14826

open Finset SimpleGraph
open scoped symmDiff

/-! ### First-Choice Conditional Means, Biases, and Finite-Order Coefficients -/

/-- Conditional expected greedy independent set size given that vertex `u` arrives first:
`1 + (G.residualGraph u).greedyIndepMean`. -/
noncomputable def firstChoiceMean {V : Type*} [Fintype V] (G : SimpleGraph V) (u : V) : ℝ :=
  1 + (G.residualGraph u).greedyIndepMean

private lemma firstChoiceMean_def_aux :
    @firstChoiceMean = fun {V : Type*} [Fintype V] (G : SimpleGraph V) (u : V) ↦
      1 + (G.residualGraph u).greedyIndepMean := rfl

/-- Definitional expansion of `firstChoiceMean`. -/
theorem firstChoiceMean_def :
    @firstChoiceMean = fun {V : Type*} [Fintype V] (G : SimpleGraph V) (u : V) ↦
      1 + (G.residualGraph u).greedyIndepMean :=
  firstChoiceMean_def_aux

private lemma firstChoiceMean_eq_aux {V : Type*} [Fintype V] (G : SimpleGraph V) (u : V) :
    firstChoiceMean G u = 1 + (G.residualGraph u).greedyIndepMean := rfl

@[simp, grind =]
theorem firstChoiceMean_eq {V : Type*} [Fintype V] (G : SimpleGraph V) (u : V) :
    firstChoiceMean G u = 1 + (G.residualGraph u).greedyIndepMean :=
  firstChoiceMean_eq_aux G u

/-- Centered first-choice deviation `G.greedyIndepMean - firstChoiceMean G u`. -/
noncomputable def firstChoiceBias {V : Type*} [Fintype V] (G : SimpleGraph V) (u : V) : ℝ :=
  G.greedyIndepMean - firstChoiceMean G u

private lemma firstChoiceBias_def_aux :
    @firstChoiceBias = fun {V : Type*} [Fintype V] (G : SimpleGraph V) (u : V) ↦
      G.greedyIndepMean - firstChoiceMean G u := rfl

/-- Definitional expansion of `firstChoiceBias`. -/
theorem firstChoiceBias_def :
    @firstChoiceBias = fun {V : Type*} [Fintype V] (G : SimpleGraph V) (u : V) ↦
      G.greedyIndepMean - firstChoiceMean G u :=
  firstChoiceBias_def_aux

private lemma firstChoiceBias_eq_aux {V : Type*} [Fintype V] (G : SimpleGraph V) (u : V) :
    firstChoiceBias G u = G.greedyIndepMean - firstChoiceMean G u := rfl

@[simp, grind =]
theorem firstChoiceBias_eq {V : Type*} [Fintype V] (G : SimpleGraph V) (u : V) :
    firstChoiceBias G u = G.greedyIndepMean - firstChoiceMean G u :=
  firstChoiceBias_eq_aux G u

/-- Finite-order variance coefficient sequence: `0` for `n ≤ 1`, and `(n - 2) / n` for `n ≥ 2`. -/
noncomputable def coeffSeq (n : ℕ) : ℝ :=
  if n ≤ 1 then 0 else ((n : ℝ) - 2) / (n : ℝ)

private lemma coeffSeq_def_aux :
    coeffSeq = fun n : ℕ ↦ if n ≤ 1 then (0 : ℝ) else ((n : ℝ) - 2) / (n : ℝ) := rfl

/-- Definitional expansion of `coeffSeq`. -/
theorem coeffSeq_def :
    coeffSeq = fun n : ℕ ↦ if n ≤ 1 then (0 : ℝ) else ((n : ℝ) - 2) / (n : ℝ) :=
  coeffSeq_def_aux

private lemma coeffSeq_apply_aux (n : ℕ) :
    coeffSeq n = if n ≤ 1 then (0 : ℝ) else ((n : ℝ) - 2) / (n : ℝ) := rfl

@[simp, grind =]
theorem coeffSeq_zero : coeffSeq 0 = 0 := by
  rw [coeffSeq_apply_aux]
  norm_num

@[simp, grind =]
theorem coeffSeq_one : coeffSeq 1 = 0 := by
  rw [coeffSeq_apply_aux]
  norm_num

@[simp, grind =]
theorem coeffSeq_two : coeffSeq 2 = 0 := by
  rw [coeffSeq_apply_aux]
  norm_num

/-- Closed form `coeffSeq n = (n - 2) / n` for all `2 ≤ n`. -/
theorem coeffSeq_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    coeffSeq n = ((n : ℝ) - 2) / (n : ℝ) := by
  have hnot : ¬ (n ≤ 1) := by omega
  rw [coeffSeq_apply_aux, ite_eq_right hnot]

/-- Nonnegativity `0 ≤ coeffSeq n` for every `n : ℕ`. -/
theorem coeffSeq_nonneg (n : ℕ) : 0 ≤ coeffSeq n := by
  by_cases hn : n ≤ 1
  · rw [coeffSeq_apply_aux, ite_eq_left hn]
  · have hn2 : 2 ≤ n := by omega
    rw [coeffSeq_of_two_le hn2]
    have hnum : (0 : ℝ) ≤ (n : ℝ) - 2 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      linarith
    exact div_nonneg hnum (Nat.cast_nonneg n)

/-- Upper bound `coeffSeq n ≤ 1` for every `n : ℕ`. -/
theorem coeffSeq_le_one (n : ℕ) : coeffSeq n ≤ 1 := by
  by_cases hn : n ≤ 1
  · rw [coeffSeq_apply_aux, ite_eq_left hn]
    norm_num
  · have hn2 : 2 ≤ n := by omega
    rw [coeffSeq_of_two_le hn2]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    rw [div_le_one hn_pos]
    linarith

/-- Strict monotonicity of `coeffSeq` on `{n : ℕ | 2 ≤ n}`. -/
theorem coeffSeq_strictMonoOn : StrictMonoOn coeffSeq {n : ℕ | 2 ≤ n} := by
  intro m hm n hn hmn
  have hm2 : 2 ≤ m := hm
  have hn2 : 2 ≤ n := hn
  rw [coeffSeq_of_two_le hm2, coeffSeq_of_two_le hn2]
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hmnR : (m : ℝ) < (n : ℝ) := by exact_mod_cast hmn
  rw [div_lt_div_iff₀ hm_pos hn_pos]
  nlinarith

/-- Strict inequality `coeffSeq m < coeffSeq n` whenever `2 ≤ m` and `m < n`. -/
theorem coeffSeq_lt_of_lt {m n : ℕ} (hm : 2 ≤ m) (hmn : m < n) :
    coeffSeq m < coeffSeq n := by
  have hn : 2 ≤ n := by omega
  exact coeffSeq_strictMonoOn hm hn hmn

/-- Monotonicity `coeffSeq m ≤ coeffSeq n` for all `m ≤ n` in `ℕ`. -/
theorem coeffSeq_mono : Monotone coeffSeq := by
  intro m n hmn
  rcases eq_or_lt_of_le hmn with rfl | hlt
  · exact le_rfl
  · by_cases hm : m ≤ 1
    · have h0 : coeffSeq m = 0 := by rw [coeffSeq_apply_aux, ite_eq_left hm]
      rw [h0]
      exact coeffSeq_nonneg n
    · have hm2 : 2 ≤ m := by omega
      exact (coeffSeq_lt_of_lt hm2 hlt).le

/-! ### First-Choice Averaging, Deletion Stability, and Law of Total Variance -/

/-- For a nonempty finite simple graph `G`, `G.greedyIndepMean` is the uniform average of
`firstChoiceMean G u` over `u : V`. -/
theorem greedyIndepMean_eq_avg_firstChoiceMean {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) :
    G.greedyIndepMean = (Fintype.card V : ℝ)⁻¹ * ∑ u : V, firstChoiceMean G u := by
  simpa [firstChoiceMean_eq] using G.greedyIndepMean_eq_average

/-- For every finite simple graph `G`, the centered first-choice biases `firstChoiceBias G u` sum
to zero over `V`. -/
theorem sum_firstChoiceBias_eq_zero {V : Type*} [Fintype V] (G : SimpleGraph V) :
    ∑ u : V, firstChoiceBias G u = 0 := by
  simpa [firstChoiceBias_eq, firstChoiceMean_eq] using G.sum_greedyIndepMean_sub_eq_zero

/-- For any finite simple graph `G` and vertex `x : V`, the uniform average symmetric-difference
cardinality between the greedy independent sets of `G` and `G - x` is at most `1`. -/
theorem expected_symmDiff_erase_le_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (x : V) :
    ((Fintype.card V).factorial : ℝ)⁻¹ *
        ∑ σ : V ≃ Fin (Fintype.card V),
          ((G.randomGreedyIndepSet σ ∆
            ((G.induce {v : V | v ≠ x}).randomGreedyIndepSet
              (SimpleGraph.restrictOrdering (· ≠ x) σ)).map
              ⟨Subtype.val, Subtype.val_injective⟩).card : ℝ) ≤ 1 :=
  G.sum_card_symmDiff_randomGreedyIndepSet_le x

/-- Integral form of expected vertex-deletion stability under `ProbabilityTheory.uniformOn` over
all linear orderings of `V`. -/
theorem integral_card_symmDiff_erase_le_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (x : V) :
    let _ : MeasurableSpace (V ≃ Fin (Fintype.card V)) := ⊤
    ∫ σ, ((G.randomGreedyIndepSet σ ∆
        ((G.induce {v : V | v ≠ x}).randomGreedyIndepSet
          (SimpleGraph.restrictOrdering (· ≠ x) σ)).map
          ⟨Subtype.val, Subtype.val_injective⟩).card : ℝ) ∂
      ProbabilityTheory.uniformOn (Set.univ : Set (V ≃ Fin (Fintype.card V))) ≤ 1 := by
  dsimp only
  let _ : MeasurableSpace (V ≃ Fin (Fintype.card V)) := ⊤
  rw [TauCeti.Probability.integral_uniformOn_univ, smul_eq_mul,
    Fintype.card_equiv (Fintype.equivFin V)]
  exact expected_symmDiff_erase_le_one G x

/-- Deleting a single vertex `x` changes `greedyIndepMean` by at most `1`. -/
theorem abs_greedyIndepMean_sub_erase_le_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (x : V) :
    |G.greedyIndepMean - (G.induce {v : V | v ≠ x}).greedyIndepMean| ≤ 1 :=
  G.abs_greedyIndepMean_sub_erase_le_one x

/-- Induced-subgraph `1`-Lipschitz property: for finite vertex subsets `A` and `B`, the difference
of greedy independent set means on `G[A]` and `G[B]` is at most `(A ∆ B).card`. -/
theorem abs_greedyIndepMean_induce_sub_le {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (A B : Finset V) :
    |(G.induce (A : Set V)).greedyIndepMean - (G.induce (B : Set V)).greedyIndepMean| ≤
      ((A ∆ B).card : ℝ) :=
  G.abs_greedyIndepMean_induce_sub_le_card_symmDiff A B

/-- Deleting the open neighborhood of `x` leaves `x` isolated, so the greedy independent set mean
on `{v : V | ¬G.Adj x v}` equals `firstChoiceMean G x`. -/
theorem greedyIndepMean_sub_neighborSet_eq_firstChoiceMean {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :
    (G.induce {v : V | ¬G.Adj x v}).greedyIndepMean = firstChoiceMean G x := by
  rw [firstChoiceMean_eq]
  exact G.greedyIndepMean_sub_neighborSet_eq x

/-- Expresses `|firstChoiceBias G x|` as the absolute mean shift upon deleting the open
neighborhood of `x`. -/
theorem abs_firstChoiceBias_eq_abs_sub_neighborSet {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :
    |firstChoiceBias G x| =
      |G.greedyIndepMean - (G.induce {v : V | ¬G.Adj x v}).greedyIndepMean| := by
  rw [firstChoiceBias_eq, greedyIndepMean_sub_neighborSet_eq_firstChoiceMean]

/-- Elementary degree bound `|firstChoiceBias G x| ≤ G.degree x` for any finite simple graph `G`
and vertex `x`. -/
theorem abs_firstChoiceBias_le_degree {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :
    |firstChoiceBias G x| ≤ (G.degree x : ℝ) := by
  rw [firstChoiceBias_eq, firstChoiceMean_eq]
  exact G.abs_greedyIndepMean_sub_one_sub_residual_le_degree x

/-- Law of total variance under first-choice conditioning for any nonempty finite simple graph `G`:
`G.greedyIndepVar` equals the average residual variance plus the average squared first-choice
bias. -/
theorem greedyIndepVar_eq_avg_add_bias_sq {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) :
    G.greedyIndepVar =
      (Fintype.card V : ℝ)⁻¹ * ∑ u : V, (G.residualGraph u).greedyIndepVar +
        (Fintype.card V : ℝ)⁻¹ * ∑ u : V, firstChoiceBias G u ^ 2 := by
  simpa [firstChoiceBias_eq, firstChoiceMean_eq] using G.greedyIndepVar_eq_average_add

end Papers.arxiv_2609_14826

end
