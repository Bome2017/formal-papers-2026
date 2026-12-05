module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arjun Ramachandra, Karthik Natarajan,
   "Counterexample to a conjecture on the pairwise independent correlation gap using AI",
   arXiv:2606.19663, https://arxiv.org/abs/2606.19663v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
* Title: Counterexample to a conjecture on the pairwise independent correlation gap using AI
* Creators: Arjun Ramachandra, Karthik Natarajan
* Source: arXiv:2606.19663v1 (https://arxiv.org/abs/2606.19663v1)
* Copyright: Copyright (c) 2026 Arjun Ramachandra, Karthik Natarajan (retained)
* License: Creative Commons Attribution 4.0 International (CC BY 4.0,
  https://creativecommons.org/licenses/by/4.0/,
  legalcode https://creativecommons.org/licenses/by/4.0/legalcode)
* Disclaimer: Provided without warranties under Section 5 disclaimer of warranties of CC BY 4.0.
* Modifications: This file is an AI-generated Lean 4 formalization adapted from the source
  preprint; no endorsement by the original creators is implied.
-/

public import PaperLib.Optimization.Submodular.CorrelationGap.Duality
public import PaperLib.Optimization.Submodular.CorrelationGap.LowDim
public import Papers.arxiv_2606_19663.CoverageInstance

/-!
# Quadratic Dual Certificate, Exact Pairwise-Independent Optimum, and Disproof of Conjecture 1

This module formalizes the quadratic upper-envelope dual certificate, complete 32-subset upper-bound
verification, primal-dual exact evaluation $f^{++}(x) = 479 / 160$, pairwise independent correlation
gap identity $f^+(x) / f^{++}(x) = 640 / 479 > 4 / 3$, refutation of the Ramachandra–Natarajan
$4/3$ pairwise independent correlation gap conjecture for all dimensions $n \ge 5$, and the
dimension-by-dimension validity summary across $n \in \{2, 3\}$ versus $n \ge 5$.

* **Quadratic dual certificate**: constant weight `dualLam0` ($1/2$), unary weights `dualLam1`
  ($(3/2, 7/2, 3/2, 3/2, 3/2)$), strictly ordered pair weights `dualLam2`, and the induced
  quadratic set function `dualEnvelope = Optimization.quadEnvelope dualLam0 dualLam1 dualLam2`.
* **Complete 32-subset verification and dual feasibility**: exact values of `dualEnvelope` across
  every subset $S \subseteq \mathrm{Fin}\,5$ and pointwise majorization
  `isPairwiseIndepDualFeasible_dualLam`.
* **Dual objective, primal tightness, and exact pairwise-independent extension**: symbolic
  expansion `pairwiseIndepDualObj_dualLam_eq` on `Fin 5 → ℝ`, numerical evaluation
  `pairwiseIndepDualObj_counterexample_eq` ($= 479 / 160$), weak-duality upper bound
  `pairwiseIndepExt_coverageCounterexampleFn_le`, explicit 17-set optimal pairwise-independent
  distribution `optimalPairwiseDist`, and exact equality
  `pairwiseIndepExt_coverageCounterexampleFn_eq` ($= 479 / 160$).
* **Disproof of the $4/3$ conjecture and dimension status**: ratio lower bound and exact identity
  $f^+(x) / f^{++}(x) = 640 / 479 > 4 / 3$, existential counterexample witness, refutation of
  `Optimization.PairwiseIndepCorrelationGapConjectureAt n` for all $n \ge 5$ (and hence of
  `Optimization.PairwiseIndepCorrelationGapConjecture`), sharpness bound $c \ge 640 / 479$ at
  $n = 5$, and combined low/high-dimensional summary `pairwiseIndepCorrelationGap_dimension_status`.

## Main declarations

In `namespace Papers.arxiv_2606_19663`:

* `dualLam0`, `dualLam1`, `dualLam2`, `dualEnvelope`, `isPairwiseIndepDualFeasible_dualLam`
* `pairwiseIndepDualObj_dualLam_eq`, `pairwiseIndepDualObj_counterexample_eq`,
  `pairwiseIndepExt_coverageCounterexampleFn_le`
* `optimalPairwiseDistRat`, `optimalPairwiseDist`,
  `optimalPairwiseDist_mem_pairwiseIndepDistSet`, `setExpectation_optimalPairwiseDist`,
  `pairwiseIndepExt_coverageCounterexampleFn_eq`
* `le_pairwiseIndepCorrelationGap_counterexample`,
  `pairwiseIndepCorrelationGap_counterexample_eq`,
  `four_thirds_lt_pairwiseIndepCorrelationGap_counterexample`,
  `four_thirds_mul_pairwiseIndepExt_lt_concaveClosure_counterexample`
* `exists_counterexample_pairwise_indep_correlation_gap`,
  `not_pairwiseIndepCorrelationGapConjectureAt_five`,
  `not_pairwiseIndepCorrelationGapConjecture`,
  `not_pairwiseIndepCorrelationGapBoundAt_five_of_lt`,
  `not_pairwiseIndepCorrelationGapConjectureAt_of_five_le`,
  `pairwiseIndepCorrelationGap_dimension_status`

## Source correspondence

Source paper: Arjun Ramachandra and Karthik Natarajan, *Counterexample to a conjecture on the
pairwise independent correlation gap using AI*, `arXiv:2606.19663v1` (`submitted.tex`):

* Section 1, Conjecture 1 (`submitted.tex`, lines 88–91):
  `Optimization.PairwiseIndepCorrelationGapConjectureAt`,
  `Optimization.PairwiseIndepCorrelationGapConjecture`,
  `exists_counterexample_pairwise_indep_correlation_gap`,
  `not_pairwiseIndepCorrelationGapConjectureAt_five`,
  `not_pairwiseIndepCorrelationGapConjecture`.
* Section 2, pairwise-independent dual linear program and quadratic certificate
  (`\label{eq:univdual}`, `submitted.tex`, lines 123–130): `dualLam0Rat`, `dualLam0`,
  `dualLam1Rat`, `dualLam1`, `dualLam2Rat`, `dualLam2`, `dualEnvelopeRat`, `dualEnvelope`,
  `dualEnvelope_eq_ratCast`.
* Section 2, Table 2 dual-feasibility verification across all $32$ subsets (`\label{tab:feas1}`,
  `submitted.tex`, lines 141–181): `dualEnvelope_empty`, `dualEnvelope_singleton_zero`..`_four`,
  `dualEnvelope_pair_zero_one`..`dualEnvelope_pair_three_four`,
  `dualEnvelope_triple_zero_one_two`..`dualEnvelope_triple_two_three_four`,
  `dualEnvelope_quad_zero_one_two_three`..`dualEnvelope_quad_one_two_three_four`,
  `dualEnvelope_fin_five`, `coverageCounterexampleFn_le_dualEnvelope`,
  `isPairwiseIndepDualFeasible_dualLam`.
* Section 2, expanded dual objective, $479 / 160$ bound, primal tightness, and ratio $640 / 479 >
  4 / 3$ (`submitted.tex`, lines 182–207): `pairwiseIndepDualObj_dualLam_eq`,
  `pairwiseIndepDualObj_counterexample_eq`, `pairwiseIndepExt_coverageCounterexampleFn_le`,
  `optimalPairwiseDistRat`, `optimalPairwiseDist`, `optimalPairwiseDist_mem_pairwiseIndepDistSet`,
  `setExpectation_optimalPairwiseDist`, `pairwiseIndepExt_coverageCounterexampleFn_eq`,
  `le_pairwiseIndepCorrelationGap_counterexample`,
  `pairwiseIndepCorrelationGap_counterexample_eq`,
  `four_thirds_lt_pairwiseIndepCorrelationGap_counterexample`,
  `four_thirds_mul_pairwiseIndepExt_lt_concaveClosure_counterexample`,
  `not_pairwiseIndepCorrelationGapBoundAt_five_of_lt`.
* Section 3, Table 3 dimension-by-dimension validity status of the $4 / 3$ upper bound
  (`\label{tab:status}`, `submitted.tex`, lines 220–233):
  `not_pairwiseIndepCorrelationGapConjectureAt_of_five_le`,
  `pairwiseIndepCorrelationGap_dimension_status` (note: $n = 4$ remains open and is represented by
  the unresolved proposition `Optimization.PairwiseIndepCorrelationGapConjectureAt 4`).

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators

open PaperLib

namespace Papers.arxiv_2606_19663

/-! ### Quadratic dual variables and upper envelope -/

/-- Exact rational constant dual variable $\lambda_0 = 1 / 2$. -/
def dualLam0Rat : ℚ := 1 / 2

/-- Definitional formula for `dualLam0Rat`. -/
theorem dualLam0Rat_def : dualLam0Rat = 1 / 2 := rfl

/-- Real-valued constant dual variable $\lambda_0 = 1 / 2$. -/
noncomputable def dualLam0 : ℝ := 1 / 2

/-- Definitional formula for `dualLam0`. -/
theorem dualLam0_def : dualLam0 = 1 / 2 := rfl

/-- Exact rational unary dual variable vector
$\lambda = (3/2, 7/2, 3/2, 3/2, 3/2)$ on `Fin 5`. -/
def dualLam1Rat : Fin 5 → ℚ :=
  ![3 / 2, 7 / 2, 3 / 2, 3 / 2, 3 / 2]

/-- Definitional vector formula for `dualLam1Rat`. -/
theorem dualLam1Rat_def : dualLam1Rat = ![3 / 2, 7 / 2, 3 / 2, 3 / 2, 3 / 2] := rfl

/-- Coordinate $0$ of `dualLam1Rat` equals $3 / 2$. -/
@[simp, grind =] theorem dualLam1Rat_zero : dualLam1Rat 0 = 3 / 2 := rfl

/-- Coordinate $1$ of `dualLam1Rat` equals $7 / 2$. -/
@[simp, grind =] theorem dualLam1Rat_one : dualLam1Rat 1 = 7 / 2 := rfl

/-- Coordinate $2$ of `dualLam1Rat` equals $3 / 2$. -/
@[simp, grind =] theorem dualLam1Rat_two : dualLam1Rat 2 = 3 / 2 := rfl

/-- Coordinate $3$ of `dualLam1Rat` equals $3 / 2$. -/
@[simp, grind =] theorem dualLam1Rat_three : dualLam1Rat 3 = 3 / 2 := rfl

/-- Coordinate $4$ of `dualLam1Rat` equals $3 / 2$. -/
@[simp, grind =] theorem dualLam1Rat_four : dualLam1Rat 4 = 3 / 2 := rfl

/-- Real-valued unary dual variable vector $\lambda = (3/2, 7/2, 3/2, 3/2, 3/2)$ on `Fin 5`. -/
def dualLam1 (i : Fin 5) : ℝ :=
  (dualLam1Rat i : ℝ)

/-- Definitional coercion formula for `dualLam1`. -/
theorem dualLam1_def (i : Fin 5) : dualLam1 i = (dualLam1Rat i : ℝ) := rfl

/-- Unary dual weight at index $0$ equals $3 / 2$. -/
@[simp, grind =] theorem dualLam1_zero : dualLam1 0 = 3 / 2 := by
  rw [dualLam1_def, dualLam1Rat_zero]; norm_num

/-- Unary dual weight at index $1$ equals $7 / 2$. -/
@[simp, grind =] theorem dualLam1_one : dualLam1 1 = 7 / 2 := by
  rw [dualLam1_def, dualLam1Rat_one]; norm_num

/-- Unary dual weight at index $2$ equals $3 / 2$. -/
@[simp, grind =] theorem dualLam1_two : dualLam1 2 = 3 / 2 := by
  rw [dualLam1_def, dualLam1Rat_two]; norm_num

/-- Unary dual weight at index $3$ equals $3 / 2$. -/
@[simp, grind =] theorem dualLam1_three : dualLam1 3 = 3 / 2 := by
  rw [dualLam1_def, dualLam1Rat_three]; norm_num

/-- Unary dual weight at index $4$ equals $3 / 2$. -/
@[simp, grind =] theorem dualLam1_four : dualLam1 4 = 3 / 2 := by
  rw [dualLam1_def, dualLam1Rat_four]; norm_num

/-- Exact rational upper-triangular quadratic dual weights on `Fin 5` (`0..4` indexing $\{1..5\}$):
$(0, 1), (1, 2) \mapsto -1$; $(1, 3), (1, 4) \mapsto -3 / 2$; $(0, 2), (3, 4) \mapsto 1 / 2$;
$(0, 3), (0, 4), (2, 3), (2, 4) \mapsto -1 / 2$; and $0$ for all non-strictly-ordered pairs. -/
def dualLam2Rat (i j : Fin 5) : ℚ :=
  match i.1, j.1 with
  | 0, 1 | 1, 2 => -1
  | 1, 3 | 1, 4 => -3 / 2
  | 0, 2 | 3, 4 => 1 / 2
  | 0, 3 | 0, 4 | 2, 3 | 2, 4 => -1 / 2
  | _, _ => 0

/-- Definitional pattern formula for `dualLam2Rat`. -/
theorem dualLam2Rat_def (i j : Fin 5) :
    dualLam2Rat i j =
      match i.1, j.1 with
      | 0, 1 | 1, 2 => -1
      | 1, 3 | 1, 4 => -3 / 2
      | 0, 2 | 3, 4 => 1 / 2
      | 0, 3 | 0, 4 | 2, 3 | 2, 4 => -1 / 2
      | _, _ => 0 := rfl

/-- Real-valued quadratic dual weights `dualLam2 i j = (dualLam2Rat i j : ℝ)` on `Fin 5`. -/
def dualLam2 (i j : Fin 5) : ℝ :=
  (dualLam2Rat i j : ℝ)

/-- Definitional coercion formula for `dualLam2`. -/
theorem dualLam2_def (i j : Fin 5) : dualLam2 i j = (dualLam2Rat i j : ℝ) := rfl

/-- Exact rational quadratic upper-envelope function
$\lambda(S) = \lambda_0 + \sum_{i \in S} \lambda_i + \sum_{i < j,\, i, j \in S} \lambda_{ij}$
on `Finset (Fin 5)`. -/
def dualEnvelopeRat (S : Finset (Fin 5)) : ℚ :=
  dualLam0Rat + (∑ i ∈ S, dualLam1Rat i) +
    ∑ p ∈ S.offDiag.filter (fun p ↦ p.1 < p.2), dualLam2Rat p.1 p.2

/-- Definitional formula for `dualEnvelopeRat`. -/
theorem dualEnvelopeRat_def (S : Finset (Fin 5)) :
    dualEnvelopeRat S =
      dualLam0Rat + (∑ i ∈ S, dualLam1Rat i) +
        ∑ p ∈ S.offDiag.filter (fun p ↦ p.1 < p.2), dualLam2Rat p.1 p.2 := rfl

/-- Real-valued quadratic upper-envelope set function
`Optimization.quadEnvelope dualLam0 dualLam1 dualLam2` on `Finset (Fin 5)`. -/
noncomputable def dualEnvelope : Finset (Fin 5) → ℝ :=
  Optimization.quadEnvelope dualLam0 dualLam1 dualLam2

/-- Definitional formula expressing `dualEnvelope` via `Optimization.quadEnvelope`. -/
theorem dualEnvelope_def :
    dualEnvelope = Optimization.quadEnvelope dualLam0 dualLam1 dualLam2 := rfl

/-- Pointwise coercion identity `dualEnvelope S = (dualEnvelopeRat S : ℝ)`. -/
theorem dualEnvelope_eq_ratCast (S : Finset (Fin 5)) :
    dualEnvelope S = (dualEnvelopeRat S : ℝ) := by
  have h0 : dualLam0 = (dualLam0Rat : ℝ) := by norm_num [dualLam0_def, dualLam0Rat_def]
  rw [dualEnvelope_def, Optimization.quadEnvelope_def, dualEnvelopeRat_def]
  push_cast
  rw [h0]
  simp only [dualLam1_def, dualLam2_def]

/-! ### Complete 32-subset verification of the quadratic dual envelope and dual feasibility -/

private lemma dualEnvelope_of_rat_eq {S : Finset (Fin 5)} (q : ℚ) (hq : dualEnvelopeRat S = q)
    {r : ℝ} (hr : (q : ℝ) = r) : dualEnvelope S = r := by
  rw [dualEnvelope_eq_ratCast, hq, hr]

/-- At the empty set $\emptyset$, `dualEnvelope` evaluates to $1 / 2$. -/
theorem dualEnvelope_empty : dualEnvelope ∅ = 1 / 2 :=
  dualEnvelope_of_rat_eq (1 / 2) (by decide +kernel) (by norm_num)

/-- At singleton $\{0\}$, `dualEnvelope` evaluates to $2$. -/
theorem dualEnvelope_singleton_zero : dualEnvelope {0} = 2 :=
  dualEnvelope_of_rat_eq 2 (by decide +kernel) (by norm_num)

/-- At singleton $\{1\}$, `dualEnvelope` evaluates to $4$. -/
theorem dualEnvelope_singleton_one : dualEnvelope {1} = 4 :=
  dualEnvelope_of_rat_eq 4 (by decide +kernel) (by norm_num)

/-- At singleton $\{2\}$, `dualEnvelope` evaluates to $2$. -/
theorem dualEnvelope_singleton_two : dualEnvelope {2} = 2 :=
  dualEnvelope_of_rat_eq 2 (by decide +kernel) (by norm_num)

/-- At singleton $\{3\}$, `dualEnvelope` evaluates to $2$. -/
theorem dualEnvelope_singleton_three : dualEnvelope {3} = 2 :=
  dualEnvelope_of_rat_eq 2 (by decide +kernel) (by norm_num)

/-- At singleton $\{4\}$, `dualEnvelope` evaluates to $2$. -/
theorem dualEnvelope_singleton_four : dualEnvelope {4} = 2 :=
  dualEnvelope_of_rat_eq 2 (by decide +kernel) (by norm_num)

/-- At pair $\{0, 1\}$, `dualEnvelope` evaluates to $9 / 2$. -/
theorem dualEnvelope_pair_zero_one : dualEnvelope {0, 1} = 9 / 2 :=
  dualEnvelope_of_rat_eq (9 / 2) (by decide +kernel) (by norm_num)

/-- At pair $\{0, 2\}$, `dualEnvelope` evaluates to $4$. -/
theorem dualEnvelope_pair_zero_two : dualEnvelope {0, 2} = 4 :=
  dualEnvelope_of_rat_eq 4 (by decide +kernel) (by norm_num)

/-- At pair $\{0, 3\}$, `dualEnvelope` evaluates to $3$. -/
theorem dualEnvelope_pair_zero_three : dualEnvelope {0, 3} = 3 :=
  dualEnvelope_of_rat_eq 3 (by decide +kernel) (by norm_num)

/-- At pair $\{0, 4\}$, `dualEnvelope` evaluates to $3$. -/
theorem dualEnvelope_pair_zero_four : dualEnvelope {0, 4} = 3 :=
  dualEnvelope_of_rat_eq 3 (by decide +kernel) (by norm_num)

/-- At pair $\{1, 2\}$, `dualEnvelope` evaluates to $9 / 2$. -/
theorem dualEnvelope_pair_one_two : dualEnvelope {1, 2} = 9 / 2 :=
  dualEnvelope_of_rat_eq (9 / 2) (by decide +kernel) (by norm_num)

/-- At pair $\{1, 3\}$, `dualEnvelope` evaluates to $4$. -/
theorem dualEnvelope_pair_one_three : dualEnvelope {1, 3} = 4 :=
  dualEnvelope_of_rat_eq 4 (by decide +kernel) (by norm_num)

/-- At pair $\{1, 4\}$, `dualEnvelope` evaluates to $4$. -/
theorem dualEnvelope_pair_one_four : dualEnvelope {1, 4} = 4 :=
  dualEnvelope_of_rat_eq 4 (by decide +kernel) (by norm_num)

/-- At pair $\{2, 3\}$, `dualEnvelope` evaluates to $3$. -/
theorem dualEnvelope_pair_two_three : dualEnvelope {2, 3} = 3 :=
  dualEnvelope_of_rat_eq 3 (by decide +kernel) (by norm_num)

/-- At pair $\{2, 4\}$, `dualEnvelope` evaluates to $3$. -/
theorem dualEnvelope_pair_two_four : dualEnvelope {2, 4} = 3 :=
  dualEnvelope_of_rat_eq 3 (by decide +kernel) (by norm_num)

/-- At pair $\{3, 4\}$, `dualEnvelope` evaluates to $4$. -/
theorem dualEnvelope_pair_three_four : dualEnvelope {3, 4} = 4 :=
  dualEnvelope_of_rat_eq 4 (by decide +kernel) (by norm_num)

/-- At triple $\{0, 1, 2\}$, `dualEnvelope` evaluates to $11 / 2$. -/
theorem dualEnvelope_triple_zero_one_two : dualEnvelope {0, 1, 2} = 11 / 2 :=
  dualEnvelope_of_rat_eq (11 / 2) (by decide +kernel) (by norm_num)

/-- At triple $\{0, 1, 3\}$, `dualEnvelope` evaluates to $4$. -/
theorem dualEnvelope_triple_zero_one_three : dualEnvelope {0, 1, 3} = 4 :=
  dualEnvelope_of_rat_eq 4 (by decide +kernel) (by norm_num)

/-- At triple $\{0, 1, 4\}$, `dualEnvelope` evaluates to $4$. -/
theorem dualEnvelope_triple_zero_one_four : dualEnvelope {0, 1, 4} = 4 :=
  dualEnvelope_of_rat_eq 4 (by decide +kernel) (by norm_num)

/-- At triple $\{0, 2, 3\}$, `dualEnvelope` evaluates to $9 / 2$. -/
theorem dualEnvelope_triple_zero_two_three : dualEnvelope {0, 2, 3} = 9 / 2 :=
  dualEnvelope_of_rat_eq (9 / 2) (by decide +kernel) (by norm_num)

/-- At triple $\{0, 2, 4\}$, `dualEnvelope` evaluates to $9 / 2$. -/
theorem dualEnvelope_triple_zero_two_four : dualEnvelope {0, 2, 4} = 9 / 2 :=
  dualEnvelope_of_rat_eq (9 / 2) (by decide +kernel) (by norm_num)

/-- At triple $\{0, 3, 4\}$, `dualEnvelope` evaluates to $9 / 2$. -/
theorem dualEnvelope_triple_zero_three_four : dualEnvelope {0, 3, 4} = 9 / 2 :=
  dualEnvelope_of_rat_eq (9 / 2) (by decide +kernel) (by norm_num)

/-- At triple $\{1, 2, 3\}$, `dualEnvelope` evaluates to $4$. -/
theorem dualEnvelope_triple_one_two_three : dualEnvelope {1, 2, 3} = 4 :=
  dualEnvelope_of_rat_eq 4 (by decide +kernel) (by norm_num)

/-- At triple $\{1, 2, 4\}$, `dualEnvelope` evaluates to $4$. -/
theorem dualEnvelope_triple_one_two_four : dualEnvelope {1, 2, 4} = 4 :=
  dualEnvelope_of_rat_eq 4 (by decide +kernel) (by norm_num)

/-- At triple $\{1, 3, 4\}$, `dualEnvelope` evaluates to $9 / 2$. -/
theorem dualEnvelope_triple_one_three_four : dualEnvelope {1, 3, 4} = 9 / 2 :=
  dualEnvelope_of_rat_eq (9 / 2) (by decide +kernel) (by norm_num)

/-- At triple $\{2, 3, 4\}$, `dualEnvelope` evaluates to $9 / 2$. -/
theorem dualEnvelope_triple_two_three_four : dualEnvelope {2, 3, 4} = 9 / 2 :=
  dualEnvelope_of_rat_eq (9 / 2) (by decide +kernel) (by norm_num)

/-- At quadruple $\{0, 1, 2, 3\}$, `dualEnvelope` evaluates to $9 / 2$. -/
theorem dualEnvelope_quad_zero_one_two_three : dualEnvelope {0, 1, 2, 3} = 9 / 2 :=
  dualEnvelope_of_rat_eq (9 / 2) (by decide +kernel) (by norm_num)

/-- At quadruple $\{0, 1, 2, 4\}$, `dualEnvelope` evaluates to $9 / 2$. -/
theorem dualEnvelope_quad_zero_one_two_four : dualEnvelope {0, 1, 2, 4} = 9 / 2 :=
  dualEnvelope_of_rat_eq (9 / 2) (by decide +kernel) (by norm_num)

/-- At quadruple $\{0, 1, 3, 4\}$, `dualEnvelope` evaluates to $4$. -/
theorem dualEnvelope_quad_zero_one_three_four : dualEnvelope {0, 1, 3, 4} = 4 :=
  dualEnvelope_of_rat_eq 4 (by decide +kernel) (by norm_num)

/-- At quadruple $\{0, 2, 3, 4\}$, `dualEnvelope` evaluates to $11 / 2$. -/
theorem dualEnvelope_quad_zero_two_three_four : dualEnvelope {0, 2, 3, 4} = 11 / 2 :=
  dualEnvelope_of_rat_eq (11 / 2) (by decide +kernel) (by norm_num)

/-- At quadruple $\{1, 2, 3, 4\}$, `dualEnvelope` evaluates to $4$. -/
theorem dualEnvelope_quad_one_two_three_four : dualEnvelope {1, 2, 3, 4} = 4 :=
  dualEnvelope_of_rat_eq 4 (by decide +kernel) (by norm_num)

/-- At the five-element ground set $\{0, 1, 2, 3, 4\}$, `dualEnvelope` evaluates to $4$. -/
theorem dualEnvelope_fin_five : dualEnvelope {0, 1, 2, 3, 4} = 4 :=
  dualEnvelope_of_rat_eq 4 (by decide +kernel) (by norm_num)

private lemma count_le_dualEnvelopeRat (S : Finset (Fin 5)) :
    (coverageCounterexampleCount S : ℚ) ≤ dualEnvelopeRat S := by
  revert S; decide +kernel

/-- Pointwise upper-envelope inequality `coverageCounterexampleFn S ≤ dualEnvelope S` for all
$S \subseteq \mathrm{Fin}\,5$. -/
theorem coverageCounterexampleFn_le_dualEnvelope (S : Finset (Fin 5)) :
    coverageCounterexampleFn S ≤ dualEnvelope S := by
  rw [coverageCounterexampleFn_eq_ratCast, dualEnvelope_eq_ratCast]
  exact_mod_cast count_le_dualEnvelopeRat S

/-- The quadratic dual variables `(dualLam0, dualLam1, dualLam2)` form a feasible dual certificate
for `coverageCounterexampleFn` in the pairwise-independent extension linear program. -/
theorem isPairwiseIndepDualFeasible_dualLam :
    Optimization.IsPairwiseIndepDualFeasible coverageCounterexampleFn
      dualLam0 dualLam1 dualLam2 := by
  rw [Optimization.isPairwiseIndepDualFeasible_def, ← dualEnvelope_def]
  exact coverageCounterexampleFn_le_dualEnvelope

/-! ### Expanded dual objective, exact `479 / 160` evaluation, and primal tightness -/

private lemma filter_lt_fin_five :
    ((Finset.univ : Finset (Fin 5 × Fin 5)).filter (fun p ↦ p.1 < p.2)) =
      {(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)} := by
  decide

/-- Explicit polynomial expansion of the quadratic dual objective
`Optimization.pairwiseIndepDualObj x dualLam0 dualLam1 dualLam2` for an arbitrary vector
$x : \mathrm{Fin}\,5 \to \mathbb{R}$. -/
theorem pairwiseIndepDualObj_dualLam_eq (x : Fin 5 → ℝ) :
    Optimization.pairwiseIndepDualObj x dualLam0 dualLam1 dualLam2 =
      -(x 0 * x 1 + x 1 * x 2) - (3 / 2) * (x 1 * x 3 + x 1 * x 4) +
        (1 / 2) * (x 0 * x 2 + x 3 * x 4) -
        (1 / 2) * (x 0 * x 3 + x 0 * x 4 + x 2 * x 3 + x 2 * x 4) +
        (3 / 2) * (x 0 + x 2 + x 3 + x 4) + (7 / 2) * x 1 + 1 / 2 := by
  rw [Optimization.pairwiseIndepDualObj_def, dualLam0_def, Fin.sum_univ_five, filter_lt_fin_five]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [dualLam1_zero, dualLam1_one, dualLam1_two, dualLam1_three, dualLam1_four,
    dualLam2_def, dualLam2Rat_def]
  norm_num
  ring

/-- Evaluating the quadratic dual objective at `counterexampleMarginals` yields $479 / 160$. -/
theorem pairwiseIndepDualObj_counterexample_eq :
    Optimization.pairwiseIndepDualObj counterexampleMarginals
      dualLam0 dualLam1 dualLam2 = 479 / 160 := by
  rw [pairwiseIndepDualObj_dualLam_eq, counterexampleMarginals_zero, counterexampleMarginals_one,
    counterexampleMarginals_two, counterexampleMarginals_three, counterexampleMarginals_four]
  norm_num

/-- Weak-duality upper bound $f^{++}(x) \le 479 / 160$ on the pairwise independent extension of
`coverageCounterexampleFn` at `counterexampleMarginals`. -/
theorem pairwiseIndepExt_coverageCounterexampleFn_le :
    Optimization.pairwiseIndepExt coverageCounterexampleFn counterexampleMarginals ≤ 479 / 160 := by
  rw [← pairwiseIndepDualObj_counterexample_eq]
  exact Optimization.pairwiseIndepExt_le_of_isPairwiseIndepDualFeasible
    counterexampleMarginals_mem_Icc isPairwiseIndepDualFeasible_dualLam

/-- Exact rational primal optimal pairwise-independent set distribution supported on $17$ tight
subsets where `dualEnvelope S = coverageCounterexampleFn S`. -/
def optimalPairwiseDistRat (S : Finset (Fin 5)) : ℚ :=
  if S = {0} ∨ S = {2} then 77 / 800
  else if S = {1} then 287 / 1600
  else if S = {3} ∨ S = {4} then 21 / 160
  else if S = {0, 2} then 81 / 1600
  else if S = {0, 3} ∨ S = {0, 4} ∨ S = {2, 3} ∨ S = {2, 4} then 77 / 3200
  else if S = {3, 4} then 77 / 1600
  else if S = {0, 1, 3} ∨ S = {0, 1, 4} ∨ S = {1, 2, 3} ∨ S = {1, 2, 4} then 77 / 3200
  else if S = {0, 1, 3, 4} ∨ S = {1, 2, 3, 4} then 7 / 400
  else if S = {0, 1, 2, 3, 4} then 63 / 1600
  else 0

/-- Definitional formula for `optimalPairwiseDistRat`. -/
theorem optimalPairwiseDistRat_def (S : Finset (Fin 5)) :
    optimalPairwiseDistRat S =
      if S = {0} ∨ S = {2} then 77 / 800
      else if S = {1} then 287 / 1600
      else if S = {3} ∨ S = {4} then 21 / 160
      else if S = {0, 2} then 81 / 1600
      else if S = {0, 3} ∨ S = {0, 4} ∨ S = {2, 3} ∨ S = {2, 4} then 77 / 3200
      else if S = {3, 4} then 77 / 1600
      else if S = {0, 1, 3} ∨ S = {0, 1, 4} ∨ S = {1, 2, 3} ∨ S = {1, 2, 4} then 77 / 3200
      else if S = {0, 1, 3, 4} ∨ S = {1, 2, 3, 4} then 7 / 400
      else if S = {0, 1, 2, 3, 4} then 63 / 1600
      else 0 := rfl

/-- Real-valued primal optimal pairwise-independent distribution on `Finset (Fin 5)` attaining
expected value $479 / 160$. -/
def optimalPairwiseDist (S : Finset (Fin 5)) : ℝ :=
  (optimalPairwiseDistRat S : ℝ)

/-- Definitional coercion formula for `optimalPairwiseDist`. -/
theorem optimalPairwiseDist_def (S : Finset (Fin 5)) :
    optimalPairwiseDist S = (optimalPairwiseDistRat S : ℝ) := rfl

private lemma optimalPairwiseDistRat_nonneg (S : Finset (Fin 5)) :
    0 ≤ optimalPairwiseDistRat S := by
  revert S; decide +kernel

private lemma sum_optimalPairwiseDistRat :
    (∑ S : Finset (Fin 5), optimalPairwiseDistRat S) = 1 := by
  decide +kernel

private lemma sum_filter_mem_optimalPairwiseDistRat (i : Fin 5) :
    (∑ S ∈ Finset.univ.filter (i ∈ ·), optimalPairwiseDistRat S) =
      counterexampleMarginalsRat i := by
  revert i; decide +kernel

private lemma sum_filter_pair_optimalPairwiseDistRat {i j : Fin 5} (hij : i < j) :
    (∑ S ∈ Finset.univ.filter (fun S ↦ i ∈ S ∧ j ∈ S), optimalPairwiseDistRat S) =
      counterexampleMarginalsRat i * counterexampleMarginalsRat j := by
  revert i j; decide +kernel

private lemma sum_optimalPairwiseDistRat_mul_count :
    (∑ S : Finset (Fin 5), optimalPairwiseDistRat S * (coverageCounterexampleCount S : ℚ)) =
      479 / 160 := by
  decide +kernel

/-- `optimalPairwiseDist` is a valid probability distribution on `Finset (Fin 5)`. -/
theorem isProbDist_optimalPairwiseDist : ProbabilityTheory.IsProbDist optimalPairwiseDist := by
  rw [ProbabilityTheory.isProbDist_iff]
  refine ⟨fun S ↦ ?_, ?_⟩
  · rw [optimalPairwiseDist_def]
    exact Rat.cast_nonneg.mpr (optimalPairwiseDistRat_nonneg S)
  · simp only [optimalPairwiseDist_def]
    exact_mod_cast sum_optimalPairwiseDistRat

/-- Every unary marginal of `optimalPairwiseDist` equals `counterexampleMarginals`. -/
theorem marginalProb_optimalPairwiseDist (i : Fin 5) :
    Optimization.marginalProb optimalPairwiseDist i = counterexampleMarginals i := by
  rw [Optimization.marginalProb_eq_sum_filter, counterexampleMarginals_def]
  simp only [optimalPairwiseDist_def]
  exact_mod_cast sum_filter_mem_optimalPairwiseDistRat i

/-- `optimalPairwiseDist` belongs to `Optimization.pairwiseIndepDistSet counterexampleMarginals`. -/
theorem optimalPairwiseDist_mem_pairwiseIndepDistSet :
    optimalPairwiseDist ∈ Optimization.pairwiseIndepDistSet counterexampleMarginals := by
  rw [Optimization.mem_pairwiseIndepDistSet_iff_lt, Optimization.mem_marginalDistSet_iff]
  refine ⟨⟨isProbDist_optimalPairwiseDist, marginalProb_optimalPairwiseDist⟩, fun i j hij ↦ ?_⟩
  rw [Optimization.pairProb_eq_sum_filter, counterexampleMarginals_def,
    counterexampleMarginals_def]
  simp only [optimalPairwiseDist_def]
  have hcast := congrArg (Rat.cast (K := ℝ)) (sum_filter_pair_optimalPairwiseDistRat hij)
  push_cast at hcast
  exact hcast

/-- Expected value of `coverageCounterexampleFn` under `optimalPairwiseDist` equals $479 / 160$. -/
theorem setExpectation_optimalPairwiseDist :
    Optimization.setExpectation coverageCounterexampleFn optimalPairwiseDist = 479 / 160 := by
  rw [Optimization.setExpectation_def]
  simp only [optimalPairwiseDist_def, coverageCounterexampleFn_eq_natCast]
  have hcast := congrArg (Rat.cast (K := ℝ)) sum_optimalPairwiseDistRat_mul_count
  push_cast at hcast
  exact hcast

/-- Exact primal-dual evaluation $f^{++}(x) = 479 / 160$ of the pairwise independent extension of
`coverageCounterexampleFn` at `counterexampleMarginals`. -/
theorem pairwiseIndepExt_coverageCounterexampleFn_eq :
    Optimization.pairwiseIndepExt coverageCounterexampleFn counterexampleMarginals = 479 / 160 :=
  le_antisymm pairwiseIndepExt_coverageCounterexampleFn_le
    (setExpectation_optimalPairwiseDist ▸
      Optimization.le_pairwiseIndepExt_of_mem_pairwiseIndepDistSet coverageCounterexampleFn
        optimalPairwiseDist_mem_pairwiseIndepDistSet)

/-! ### Pairwise independent correlation gap bound, exact value `640 / 479`, and `4 / 3` violation
-/

/-- Combining $f^+(x) = 4$ with the dual bound $0 < f^{++}(x) \le 479 / 160$ certifies that the
pairwise independent correlation gap is at least $640 / 479$. -/
theorem le_pairwiseIndepCorrelationGap_counterexample :
    (640 / 479 : ℝ) ≤
      Optimization.pairwiseIndepCorrelationGap coverageCounterexampleFn
        counterexampleMarginals := by
  rw [Optimization.pairwiseIndepCorrelationGap_def, concaveClosure_coverageCounterexampleFn_eq,
    show (640 / 479 : ℝ) = 4 / (479 / 160) by norm_num]
  exact div_le_div_of_nonneg_left (by norm_num) pairwiseIndepExt_coverageCounterexampleFn_pos
    pairwiseIndepExt_coverageCounterexampleFn_le

/-- Exact pairwise independent correlation gap $f^+(x) / f^{++}(x) = 640 / 479$ on the five-element
coverage instance. -/
theorem pairwiseIndepCorrelationGap_counterexample_eq :
    Optimization.pairwiseIndepCorrelationGap coverageCounterexampleFn counterexampleMarginals =
      640 / 479 := by
  rw [Optimization.pairwiseIndepCorrelationGap_def, concaveClosure_coverageCounterexampleFn_eq,
    pairwiseIndepExt_coverageCounterexampleFn_eq]
  norm_num

/-- Strict violation $4 / 3 < f^+(x) / f^{++}(x)$ of the $4 / 3$ upper bound on the five-element
coverage instance. -/
theorem four_thirds_lt_pairwiseIndepCorrelationGap_counterexample :
    (4 / 3 : ℝ) <
      Optimization.pairwiseIndepCorrelationGap coverageCounterexampleFn counterexampleMarginals :=
  (by norm_num : (4 / 3 : ℝ) < 640 / 479).trans_le le_pairwiseIndepCorrelationGap_counterexample

/-- Division-free form $(4 / 3) f^{++}(x) < f^+(x)$ of the $4 / 3$ correlation-gap violation on the
five-element coverage instance. -/
theorem four_thirds_mul_pairwiseIndepExt_lt_concaveClosure_counterexample :
    (4 / 3 : ℝ) * Optimization.pairwiseIndepExt coverageCounterexampleFn counterexampleMarginals <
      Optimization.concaveClosure coverageCounterexampleFn counterexampleMarginals := by
  have hlt := four_thirds_lt_pairwiseIndepCorrelationGap_counterexample
  rwa [Optimization.pairwiseIndepCorrelationGap_def,
    lt_div_iff₀ pairwiseIndepExt_coverageCounterexampleFn_pos] at hlt

/-! ### Refutation of the $4 / 3$ conjecture and dimension-by-dimension validity status -/

/-- Existential witness on `Fin 5`: there exist a nonnegative monotone submodular set function $f$
and a marginal vector $x \in [0, 1]^5$ with $f^{++}(x) > 0$ and $f^+(x) / f^{++}(x) > 4 / 3$. -/
theorem exists_counterexample_pairwise_indep_correlation_gap :
    ∃ (f : Finset (Fin 5) → ℝ) (x : Fin 5 → ℝ),
      (∀ S, 0 ≤ f S) ∧ Monotone f ∧ TauCeti.IsSubmodular f ∧
        (∀ i, x i ∈ Set.Icc 0 1) ∧ 0 < Optimization.pairwiseIndepExt f x ∧
        (4 / 3 : ℝ) < Optimization.concaveClosure f x / Optimization.pairwiseIndepExt f x := by
  refine ⟨coverageCounterexampleFn, counterexampleMarginals, coverageCounterexampleFn_nonneg,
    monotone_coverageCounterexampleFn, isSubmodular_coverageCounterexampleFn,
    counterexampleMarginals_mem_Icc, pairwiseIndepExt_coverageCounterexampleFn_pos, ?_⟩
  rw [← Optimization.pairwiseIndepCorrelationGap_def]
  exact four_thirds_lt_pairwiseIndepCorrelationGap_counterexample

/-- No constant $c < 640 / 479$ is a valid pairwise independent correlation gap upper bound in
dimension $5$. -/
theorem not_pairwiseIndepCorrelationGapBoundAt_five_of_lt {c : ℝ} (hc : c < 640 / 479) :
    ¬ Optimization.PairwiseIndepCorrelationGapBoundAt 5 c := by
  intro hbound
  rw [Optimization.pairwiseIndepCorrelationGapBoundAt_iff] at hbound
  have hle := hbound coverageCounterexampleFn coverageCounterexampleFn_nonneg
    monotone_coverageCounterexampleFn isSubmodular_coverageCounterexampleFn
    counterexampleMarginals counterexampleMarginals_mem_Icc
    pairwiseIndepExt_coverageCounterexampleFn_pos
  linarith [le_pairwiseIndepCorrelationGap_counterexample]

/-- Refutation of the $4 / 3$ pairwise independent correlation gap bound in dimension $5$. -/
theorem not_pairwiseIndepCorrelationGapConjectureAt_five :
    ¬ Optimization.PairwiseIndepCorrelationGapConjectureAt 5 := by
  rw [Optimization.pairwiseIndepCorrelationGapConjectureAt_iff]
  exact not_pairwiseIndepCorrelationGapBoundAt_five_of_lt (by norm_num)

/-- Refutation of the global across-dimension $4 / 3$ pairwise independent correlation gap
conjecture. -/
theorem not_pairwiseIndepCorrelationGapConjecture :
    ¬ Optimization.PairwiseIndepCorrelationGapConjecture := by
  rw [Optimization.pairwiseIndepCorrelationGapConjecture_iff]
  intro hall
  exact not_pairwiseIndepCorrelationGapConjectureAt_five (hall 5)

/-- For every dimension $n \ge 5$, the $4 / 3$ pairwise independent correlation gap bound fails. -/
theorem not_pairwiseIndepCorrelationGapConjectureAt_of_five_le {n : ℕ} (hn : 5 ≤ n) :
    ¬ Optimization.PairwiseIndepCorrelationGapConjectureAt n := by
  intro hn_conj
  exact not_pairwiseIndepCorrelationGapConjectureAt_five (hn_conj.mono hn)

/-- Dimension-by-dimension validity summary for the $4 / 3$ pairwise independent correlation gap
bound: true for $n = 2$ and $n = 3$, and false for every $n \ge 5$ (leaving $n = 4$ open). -/
theorem pairwiseIndepCorrelationGap_dimension_status :
    Optimization.PairwiseIndepCorrelationGapConjectureAt 2 ∧
      Optimization.PairwiseIndepCorrelationGapConjectureAt 3 ∧
      ∀ n : ℕ, 5 ≤ n → ¬ Optimization.PairwiseIndepCorrelationGapConjectureAt n :=
  ⟨Optimization.pairwiseIndepCorrelationGapConjectureAt_two,
    Optimization.pairwiseIndepCorrelationGapConjectureAt_three,
    fun _ hn ↦ not_pairwiseIndepCorrelationGapConjectureAt_of_five_le hn⟩

end Papers.arxiv_2606_19663

end
