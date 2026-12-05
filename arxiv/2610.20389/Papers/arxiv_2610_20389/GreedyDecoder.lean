module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Kazemi, Mert Ozates, "Exact Joint
   MAP Decoding for Unknown Load and Message Counts in Orthogonal Unsourced Random Access",
   arXiv:2610.20389 (v1), https://arxiv.org/abs/2610.20389v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.Order.Prod.Lex.Basic
public import PaperLib.Optimization.Combinatorial.SeparableAllocation
public import Papers.arxiv_2610_20389.BraunMinHeap
public import Papers.arxiv_2610_20389.Model
public import TauCeti.Probability.Distributions.Categorical.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Nested Greedy Prefix Chain Optimality (Theorem 1) and Exact Joint MAP Decoder (Algorithm 1)

This module formalizes Section III (*One Greedy Chain Solves Every Load*, Theorem 1 and
Algorithm 1) of Mohammad Kazemi and Mert Ozates, *Exact Joint MAP Decoding for Unknown Load and
Message Counts in Orthogonal Unsourced Random Access*, `arXiv:2610.20389v1`, under standard Lean
axioms.

## Mathematical overview

1. **Theorem 1 — Downward Closure, Nested Fixed-Load Optima, and Joint MAP Optimality**:
   - **Smallest-increment downward closure and fixed-load optimality
     (`smallestIncrements_downwardClosed_and_fixedLoad_optimal`)**: because
     `r ↦ binIncrement a σ p y m r` is strictly increasing for `σ ≠ 0` (`eq:convex`), any
     size-`q` subset `S ⊆ Fin M × Fin q` of globally smallest increments among the first `q`
     increments of each bin is automatically downward closed in each coordinate, equals
     `Optimization.allocationSubgraph n` for a count vector `n : Fin M → ℕ` with `totalLoad n = q`,
     and under `∀ m, 0 < p_m` minimizes `Optimization.separableCost (binCost a σ p y)` and
     `negLogPosterior a σ π p y` while maximizing the fixed-load multinomial-Gaussian likelihood
     over all `n'` with `totalLoad n' = q`.
   - **Nested greedy prefix chain (`uraGreedyChain`, `IsGreedyPrefixChain`)**: repeatedly
     incrementing a bin with minimum current marginal increment produces a coordinatewise nested
     sequence `g : ℕ → Fin M → ℕ` (`Monotone g`, `totalLoad (g q) = q`) that simultaneously
     minimizes `Optimization.separableCost (binCost a σ p y)` and `negLogPosterior a σ π p y`
     and maximizes the fixed-load likelihood at every candidate load `q` (`∀ m, 0 < p_m`,
     `σ ≠ 0`).
   - **Joint MAP and Bayes posterior optimality (`theorem1_joint_map_optimal`,
     `theorem1_joint_posterior_max`, `theorem1_ae_bayes_posterior_max`)**: selecting a prefix index
     `q̂ : Fin (Kmax + 1)` with `0 < π_q̂` minimizing `negLogPosterior a σ π p y (g q)` yields a
     joint estimate `(q̂, g q̂)` that (under `∀ m, 0 < p_m` and `σ ≠ 0`) minimizes `negLogPosterior`
     and maximizes `jointUnnormPosterior` over all supported allocations `totalLoad n ≤ Kmax`,
     maximizes `jointUnnormPosterior` over all `(q, n)` (including unsupported loads `π_q = 0` and
     mismatched loads `totalLoad n ≠ q`), and maximizes the exact Bayes posterior singleton
     probability `Pr[(K, N) = (q, n) | Y = y]` almost everywhere (`0 < σ`).

2. **Algorithm 1 — Braun Min-Heap Exact Joint MAP Decoder and Complexity**:
   - `algorithm1Decode` initializes a `BraunHeap (HeapEntry M)` with `(Δ_m(0), m)` for
     `m : Fin M` via `buildBraunHeap`, executes `Kmax` pop-and-insert steps via `replaceRoot`
     while recording cumulative scores `C_q` and chosen coordinates `m_q`, selects `K̂` minimizing
     `C_q - log π_q - log(q!)` over `{q | 0 < π_q}`, and replays `m_1, ..., m_{K̂}` from `0` via
     `replayTrace`.
   - `algorithm1Decode_negLogPosterior_le` (`0 < M`, `σ ≠ 0`, `∀ m, 0 < p_m`),
     `algorithm1Decode_jointUnnormPosterior_max`, and `algorithm1Decode_ae_bayes_posterior_max`
     (`0 < σ`, `∀ m, 0 < p_m`) prove exact MAP/posterior soundness, while
     `algorithm1_comparison_bound` and `algorithm1_buffer_lengths` establish the
     `≤ 4 * M + 2 * Kmax * Nat.log 2 M` (`O(M + Kmax log M)`) comparison bound and `O(M + Kmax)`
     buffer sizes.

3. **Intended-Domain Joint Non-Vacuity Witness**:
   - `witness_joint_nonvacuity` constructs a concrete two-bin instance (`M = 2`, `Kmax = 2`,
     `a = 2`, `σ = 1`, nonuniform positive message prior `(3/4, 1/4)`, positive load prior
     `(1/4, 1/2, 1/4)`, and observation `y = (4, 0)`) and verifies that all hypotheses of
     Theorem 1 and Algorithm 1 hold jointly and decode the collided count vector `![2, 0]`.

## Main declarations

* `Papers.arxiv_2610_20389.exists_pos_priorWeight`: nonemptiness of `{q | 0 < π.weights q}` for
  any `π : StdSimplex ℝ≥0 (Fin (Kmax + 1))`.
* `Papers.arxiv_2610_20389.smallestIncrements_downwardClosed_and_fixedLoad_optimal`: downward
  closure, fixed-load objective optimality, and fixed-load likelihood optimality of the `q`
  smallest marginal increments (Theorem 1, part 1).
* `Papers.arxiv_2610_20389.uraGreedyChain`,
  `Papers.arxiv_2610_20389.separableCost_le_of_isGreedyPrefixChain_binCost`,
  `Papers.arxiv_2610_20389.negLogPosterior_le_of_isGreedyPrefixChain`: nested greedy prefix chain
  and fixed-load objective/likelihood optimality for every `q` (Theorem 1, part 2).
* `Papers.arxiv_2610_20389.theorem1_joint_map_optimal`,
  `Papers.arxiv_2610_20389.theorem1_joint_posterior_max`,
  `Papers.arxiv_2610_20389.theorem1_ae_bayes_posterior_max`: global joint MAP and Bayes posterior
  optimality over all candidate loads (Theorem 1, part 3).
* `Papers.arxiv_2610_20389.HeapEntry`, `Papers.arxiv_2610_20389.replayTrace`,
  `Papers.arxiv_2610_20389.algorithm1Decode`,
  `Papers.arxiv_2610_20389.algorithm1Decode_negLogPosterior_le`,
  `Papers.arxiv_2610_20389.algorithm1Decode_jointUnnormPosterior_max`,
  `Papers.arxiv_2610_20389.algorithm1Decode_ae_bayes_posterior_max`,
  `Papers.arxiv_2610_20389.algorithm1_comparison_bound`: Algorithm 1 implementation, exact
  soundness, and `O(M + Kmax log M)` complexity theorem.
* `Papers.arxiv_2610_20389.witness_joint_nonvacuity`: concrete joint non-vacuity witness.

## Source correspondence

* `main.tex` lines 80–103: Section III (*One Greedy Chain Solves
  Every Load*, Theorem 1 and Algorithm 1).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_20389

open Convexity MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped BigOperators ENNReal NNReal

/-! ### 1. Simplex support positivity and Theorem 1 (nested greedy chain optimality) -/

/-- Every probability simplex `π : StdSimplex ℝ≥0 (Fin (Kmax + 1))` has at least one load `q` with
strictly positive prior weight `0 < π.weights q`. -/
theorem exists_pos_priorWeight {Kmax : ℕ} (π : StdSimplex ℝ≥0 (Fin (Kmax + 1))) :
    ∃ q : Fin (Kmax + 1), 0 < π.weights q := by
  by_contra h_all
  push Not at h_all
  have h0 : ∑ q : Fin (Kmax + 1), π.weights q = 0 :=
    Finset.sum_eq_zero fun q _ ↦ le_antisymm (h_all q) bot_le
  have h1 := π.total_of_fintype
  rw [h0] at h1
  exact zero_ne_one h1

/-- Every probability simplex `π : StdSimplex ℝ≥0 (Fin (Kmax + 1))` has at least one `q ≤ Kmax`
with `0 < priorWeight π q`. -/
theorem exists_le_pos_priorWeight {Kmax : ℕ} (π : StdSimplex ℝ≥0 (Fin (Kmax + 1))) :
    ∃ q ≤ Kmax, 0 < priorWeight π q := by
  rcases exists_pos_priorWeight π with ⟨q, hq⟩
  refine ⟨(q : ℕ), Nat.le_of_lt_succ q.isLt, ?_⟩
  rw [priorWeight_coe]
  exact NNReal.coe_pos.mpr hq

/-- **Theorem 1 (Part 1 — Smallest-Increments Downward Closure and Fixed-Load Optimality)**:
restricting to the first `q` increments of each bin (`v.2 < q`), for `σ ≠ 0` and
`∀ m, 0 < p.weights m`, any size-`q` subset `S` of globally smallest increments is automatically
downward closed in every coordinate, equals `Optimization.allocationSubgraph n` for a count vector
`n : Fin M → ℕ` with `totalLoad n = q`, minimizes `Optimization.separableCost (binCost a σ p y)`
and `negLogPosterior a σ π p y`, and maximizes the fixed-load multinomial-Gaussian likelihood over
all allocations `n'` of total load `q`. -/
theorem smallestIncrements_downwardClosed_and_fixedLoad_optimal {Kmax M : ℕ} {a σ : ℝ}
    (hσ : σ ≠ 0) (π : StdSimplex ℝ≥0 (Fin (Kmax + 1)))
    {p : StdSimplex ℝ≥0 (Fin M)} (hp : ∀ m, 0 < p.weights m)
    (y : EuclideanSpace ℝ (Fin M))
    {q : ℕ} {S : Finset (Fin M × ℕ)}
    (hS_sub : ∀ u ∈ S, u.2 < q)
    (hS_card : S.card = q)
    (hS_min : ∀ u ∈ S, ∀ v : Fin M × ℕ, v.2 < q → v ∉ S →
      binIncrement a σ p y u.1 u.2 ≤ binIncrement a σ p y v.1 v.2) :
    (∀ m r s, s < r → (m, r) ∈ S → (m, s) ∈ S) ∧
      ∃ n : Fin M → ℕ,
        S = Optimization.allocationSubgraph n ∧
        totalLoad n = q ∧
        ∀ n' : Fin M → ℕ, totalLoad n' = q →
          Optimization.separableCost (binCost a σ p y) n ≤
            Optimization.separableCost (binCost a σ p y) n' ∧
          negLogPosterior a σ π p y n ≤ negLogPosterior a σ π p y n' ∧
          multinomialWeightReal p.weights n' *
              multivariateGaussianPDFReal (a • multinomialToEuclidean n')
                ((σ ^ 2) • (1 : Matrix (Fin M) (Fin M) ℝ)) y ≤
            multinomialWeightReal p.weights n *
              multivariateGaussianPDFReal (a • multinomialToEuclidean n)
                ((σ ^ 2) • (1 : Matrix (Fin M) (Fin M) ℝ)) y := by
  have hdown : ∀ m r s, s < r → (m, r) ∈ S → (m, s) ∈ S := by
    intro m r s hsr hr
    have hsq : s < q := lt_trans hsr (hS_sub (m, r) hr)
    by_contra hns
    have hle := hS_min (m, r) hr (m, s) hsq hns
    exact not_lt_of_ge hle (strictMono_binIncrement a hσ p y m hsr)
  refine ⟨hdown, ?_⟩
  let n : Fin M → ℕ := fun m ↦ (S.filter (fun u ↦ u.1 = m)).card
  have hS_eq : S = Optimization.allocationSubgraph n :=
    Optimization.eq_allocationSubgraph_of_downwardClosed hdown
  have hload_n : totalLoad n = q := by
    rw [totalLoad_apply, ← Optimization.card_allocationSubgraph, ← hS_eq, hS_card]
  refine ⟨n, hS_eq, hload_n, ?_⟩
  intro n' hload_n'
  have hsep :
      Optimization.separableCost (binCost a σ p y) n ≤
        Optimization.separableCost (binCost a σ p y) n' := by
    refine Optimization.separableCost_le_of_forall_mem_sdiff_le (binCost a σ p y) ?_ ?_
    · rw [← totalLoad_apply, ← totalLoad_apply, hload_n, hload_n']
    · intro u hu v hv
      rw [Finset.mem_sdiff, ← hS_eq] at hu hv
      rw [marginalIncrement_binCost_eq_binIncrement, marginalIncrement_binCost_eq_binIncrement]
      have hv_lt_n' : v.2 < n' v.1 := (Optimization.mem_allocationSubgraph).mp hv.1
      have hn'_le_q : n' v.1 ≤ q := by
        rw [← hload_n', totalLoad_apply]
        exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ v.1)
      exact hS_min u hu.1 v (lt_of_lt_of_le hv_lt_n' hn'_le_q) hv.2
  have hneg : negLogPosterior a σ π p y n ≤ negLogPosterior a σ π p y n' := by
    rw [negLogPosterior_eq_separableCost_add_loadPenalty,
      negLogPosterior_eq_separableCost_add_loadPenalty]
    have hsum_eq : ∑ m, n m = ∑ m, n' m := by
      rw [← totalLoad_apply, ← totalLoad_apply, hload_n, hload_n']
    rw [hsum_eq]
    exact add_le_add_left hsep _
  exact ⟨hsep, hneg,
    (fixedLoadLikelihood_le_iff_separableCost_le hσ hp y hload_n' hload_n).mpr hsep⟩

/-- Canonical greedy prefix chain `g : ℕ → Fin M → ℕ` for the orthogonal URA separable cost
`binCost a σ p y` on nonempty bin set `Fin M`. -/
noncomputable def uraGreedyChain {M : ℕ} [NeZero M] (a σ : ℝ)
    (p : StdSimplex ℝ≥0 (Fin M)) (y : EuclideanSpace ℝ (Fin M)) : ℕ → Fin M → ℕ :=
  Optimization.greedyPrefixChain (binCost a σ p y)

theorem uraGreedyChain_def {M : ℕ} [NeZero M] (a σ : ℝ)
    (p : StdSimplex ℝ≥0 (Fin M)) (y : EuclideanSpace ℝ (Fin M)) :
    uraGreedyChain a σ p y = Optimization.greedyPrefixChain (binCost a σ p y) := by
  rfl

@[simp, grind =]
theorem uraGreedyChain_apply {M : ℕ} [NeZero M] (a σ : ℝ)
    (p : StdSimplex ℝ≥0 (Fin M)) (y : EuclideanSpace ℝ (Fin M)) (q : ℕ) :
    uraGreedyChain a σ p y q = Optimization.greedyPrefixChain (binCost a σ p y) q := by
  rfl

/-- Characterization of `Optimization.IsGreedyStep (binCost a σ p y)` in terms of `binIncrement`. -/
theorem isGreedyStep_binCost_iff {M : ℕ} (a σ : ℝ)
    (p : StdSimplex ℝ≥0 (Fin M)) (y : EuclideanSpace ℝ (Fin M)) (n : Fin M → ℕ) (m : Fin M) :
    Optimization.IsGreedyStep (binCost a σ p y) n m ↔
      ∀ j : Fin M, binIncrement a σ p y m (n m) ≤ binIncrement a σ p y j (n j) := by
  simp only [Optimization.isGreedyStep_iff, marginalIncrement_binCost_eq_binIncrement]

theorem isGreedyPrefixChain_uraGreedyChain {M : ℕ} [NeZero M] (a σ : ℝ)
    (p : StdSimplex ℝ≥0 (Fin M)) (y : EuclideanSpace ℝ (Fin M)) :
    Optimization.IsGreedyPrefixChain (binCost a σ p y) (uraGreedyChain a σ p y) :=
  Optimization.isGreedyPrefixChain_greedyPrefixChain (binCost a σ p y)

theorem monotone_uraGreedyChain {M : ℕ} [NeZero M] (a σ : ℝ)
    (p : StdSimplex ℝ≥0 (Fin M)) (y : EuclideanSpace ℝ (Fin M)) :
    Monotone (uraGreedyChain a σ p y) :=
  (isGreedyPrefixChain_uraGreedyChain a σ p y).monotone

theorem totalLoad_uraGreedyChain {M : ℕ} [NeZero M] (a σ : ℝ)
    (p : StdSimplex ℝ≥0 (Fin M)) (y : EuclideanSpace ℝ (Fin M)) (q : ℕ) :
    totalLoad (uraGreedyChain a σ p y q) = q := by
  rw [totalLoad_apply]
  exact (isGreedyPrefixChain_uraGreedyChain a σ p y).sum_eq q

/-- **Theorem 1 (Part 2a — Fixed-Load Separable Cost and Likelihood Optimality of Any Greedy Prefix
Chain)**: for `σ ≠ 0`, `∀ m, 0 < p.weights m`, and any greedy prefix chain `g` of `binCost a σ p y`,
`g q` minimizes `Optimization.separableCost (binCost a σ p y)` and maximizes the fixed-load
multinomial-Gaussian likelihood over all `n` with `totalLoad n = q`. -/
theorem separableCost_le_of_isGreedyPrefixChain_binCost {M : ℕ} {a σ : ℝ} (hσ : σ ≠ 0)
    {p : StdSimplex ℝ≥0 (Fin M)} (hp : ∀ m, 0 < p.weights m) (y : EuclideanSpace ℝ (Fin M))
    {g : ℕ → Fin M → ℕ} (hg : Optimization.IsGreedyPrefixChain (binCost a σ p y) g)
    {q : ℕ} {n : Fin M → ℕ} (hn : totalLoad n = q) :
    Optimization.separableCost (binCost a σ p y) (g q) ≤
      Optimization.separableCost (binCost a σ p y) n ∧
      multinomialWeightReal p.weights n *
          multivariateGaussianPDFReal (a • multinomialToEuclidean n)
            ((σ ^ 2) • (1 : Matrix (Fin M) (Fin M) ℝ)) y ≤
        multinomialWeightReal p.weights (g q) *
          multivariateGaussianPDFReal (a • multinomialToEuclidean (g q))
            ((σ ^ 2) • (1 : Matrix (Fin M) (Fin M) ℝ)) y := by
  have hsep :
      Optimization.separableCost (binCost a σ p y) (g q) ≤
        Optimization.separableCost (binCost a σ p y) n :=
    Optimization.separableCost_le_of_isGreedyPrefixChain
      (fun m ↦ (strictMono_marginalIncrement_binCost a hσ p y m).monotone) hg
      (by rwa [← totalLoad_apply])
  have hload_g : totalLoad (g q) = q := by
    rw [totalLoad_apply]
    exact hg.sum_eq q
  exact ⟨hsep, (fixedLoadLikelihood_le_iff_separableCost_le hσ hp y hn hload_g).mpr hsep⟩

/-- **Theorem 1 (Part 2b — Fixed-Load Objective and Likelihood Optimality of Any Greedy Prefix
Chain)**: for `σ ≠ 0`, `∀ m, 0 < p.weights m`, and any greedy prefix chain `g`, `g q` minimizes
`negLogPosterior a σ π p y` and maximizes fixed-load likelihood over all `n` with `totalLoad n = q`
simultaneously for every load `q`. -/
theorem negLogPosterior_le_of_isGreedyPrefixChain {Kmax M : ℕ} {a σ : ℝ} (hσ : σ ≠ 0)
    (π : StdSimplex ℝ≥0 (Fin (Kmax + 1))) {p : StdSimplex ℝ≥0 (Fin M)}
    (hp : ∀ m, 0 < p.weights m) (y : EuclideanSpace ℝ (Fin M))
    {g : ℕ → Fin M → ℕ} (hg : Optimization.IsGreedyPrefixChain (binCost a σ p y) g)
    {q : ℕ} {n : Fin M → ℕ} (hn : totalLoad n = q) :
    negLogPosterior a σ π p y (g q) ≤ negLogPosterior a σ π p y n ∧
      multinomialWeightReal p.weights n *
          multivariateGaussianPDFReal (a • multinomialToEuclidean n)
            ((σ ^ 2) • (1 : Matrix (Fin M) (Fin M) ℝ)) y ≤
        multinomialWeightReal p.weights (g q) *
          multivariateGaussianPDFReal (a • multinomialToEuclidean (g q))
            ((σ ^ 2) • (1 : Matrix (Fin M) (Fin M) ℝ)) y := by
  have hsep := separableCost_le_of_isGreedyPrefixChain_binCost hσ hp y hg hn
  refine ⟨?_, hsep.2⟩
  rw [negLogPosterior_eq_separableCost_add_loadPenalty,
    negLogPosterior_eq_separableCost_add_loadPenalty]
  have hgq : ∑ m, g q m = q := hg.sum_eq q
  have hnq : ∑ m, n m = q := by
    rw [← totalLoad_apply]
    exact hn
  rw [hgq, hnq]
  exact add_le_add_left hsep.1 _

theorem separableCost_uraGreedyChain_le {M : ℕ} [NeZero M] {a σ : ℝ} (hσ : σ ≠ 0)
    {p : StdSimplex ℝ≥0 (Fin M)} (hp : ∀ m, 0 < p.weights m) (y : EuclideanSpace ℝ (Fin M))
    {q : ℕ} {n : Fin M → ℕ} (hn : totalLoad n = q) :
    Optimization.separableCost (binCost a σ p y) (uraGreedyChain a σ p y q) ≤
      Optimization.separableCost (binCost a σ p y) n ∧
      multinomialWeightReal p.weights n *
          multivariateGaussianPDFReal (a • multinomialToEuclidean n)
            ((σ ^ 2) • (1 : Matrix (Fin M) (Fin M) ℝ)) y ≤
        multinomialWeightReal p.weights (uraGreedyChain a σ p y q) *
          multivariateGaussianPDFReal (a • multinomialToEuclidean (uraGreedyChain a σ p y q))
            ((σ ^ 2) • (1 : Matrix (Fin M) (Fin M) ℝ)) y :=
  separableCost_le_of_isGreedyPrefixChain_binCost hσ hp y
    (isGreedyPrefixChain_uraGreedyChain a σ p y) hn

theorem negLogPosterior_uraGreedyChain_le {Kmax M : ℕ} [NeZero M] {a σ : ℝ} (hσ : σ ≠ 0)
    (π : StdSimplex ℝ≥0 (Fin (Kmax + 1))) {p : StdSimplex ℝ≥0 (Fin M)}
    (hp : ∀ m, 0 < p.weights m) (y : EuclideanSpace ℝ (Fin M))
    {q : ℕ} {n : Fin M → ℕ} (hn : totalLoad n = q) :
    negLogPosterior a σ π p y (uraGreedyChain a σ p y q) ≤ negLogPosterior a σ π p y n ∧
      multinomialWeightReal p.weights n *
          multivariateGaussianPDFReal (a • multinomialToEuclidean n)
            ((σ ^ 2) • (1 : Matrix (Fin M) (Fin M) ℝ)) y ≤
        multinomialWeightReal p.weights (uraGreedyChain a σ p y q) *
          multivariateGaussianPDFReal (a • multinomialToEuclidean (uraGreedyChain a σ p y q))
            ((σ ^ 2) • (1 : Matrix (Fin M) (Fin M) ℝ)) y :=
  negLogPosterior_le_of_isGreedyPrefixChain hσ π hp y
    (isGreedyPrefixChain_uraGreedyChain a σ p y) hn

/-- Existence of a supported prefix index `qhat : Fin (Kmax + 1)` with `0 < π.weights qhat`
minimizing `negLogPosterior a σ π p y (g q)` along any prefix sequence `g`. -/
theorem exists_joint_map_prefix {Kmax M : ℕ} (a σ : ℝ)
    (π : StdSimplex ℝ≥0 (Fin (Kmax + 1))) (p : StdSimplex ℝ≥0 (Fin M))
    (y : EuclideanSpace ℝ (Fin M)) (g : ℕ → Fin M → ℕ) :
    ∃ qhat : Fin (Kmax + 1), 0 < π.weights qhat ∧
      ∀ q : Fin (Kmax + 1), 0 < π.weights q →
        negLogPosterior a σ π p y (g qhat) ≤ negLogPosterior a σ π p y (g q) := by
  classical
  let S := Finset.univ.filter fun q : Fin (Kmax + 1) ↦ 0 < π.weights q
  have hS : S.Nonempty := by
    rcases exists_pos_priorWeight π with ⟨q₀, hq₀⟩
    exact ⟨q₀, Finset.mem_filter.mpr ⟨Finset.mem_univ q₀, hq₀⟩⟩
  obtain ⟨qhat, hqhat_mem, hqhat_min⟩ :=
    S.exists_min_image (fun q : Fin (Kmax + 1) ↦ negLogPosterior a σ π p y (g q)) hS
  refine ⟨qhat, (Finset.mem_filter.mp hqhat_mem).2, fun q hq ↦ ?_⟩
  exact hqhat_min q (Finset.mem_filter.mpr ⟨Finset.mem_univ q, hq⟩)

/-- **Theorem 1 (Part 3a — Joint MAP Objective and Posterior Optimality)**: for `σ ≠ 0` and
`∀ m, 0 < p.weights m`, if `g` is any greedy prefix chain for `binCost a σ p y` and
`qhat : Fin (Kmax + 1)` with `0 < π.weights qhat` minimizes `negLogPosterior a σ π p y (g q)` over
`{q | 0 < π.weights q}`, then `(qhat, g qhat)` minimizes `negLogPosterior a σ π p y n` and maximizes
`jointUnnormPosterior` over ALL `n : Fin M → ℕ` with `totalLoad n ≤ Kmax` and
`0 < priorWeight π (totalLoad n)`. -/
theorem theorem1_joint_map_optimal {Kmax M : ℕ} {a σ : ℝ} (hσ : σ ≠ 0)
    (π : StdSimplex ℝ≥0 (Fin (Kmax + 1))) {p : StdSimplex ℝ≥0 (Fin M)}
    (hp : ∀ m, 0 < p.weights m) (y : EuclideanSpace ℝ (Fin M))
    {g : ℕ → Fin M → ℕ} (hg : Optimization.IsGreedyPrefixChain (binCost a σ p y) g)
    {qhat : Fin (Kmax + 1)} (hqhat : 0 < π.weights qhat)
    (hmin : ∀ q : Fin (Kmax + 1), 0 < π.weights q →
      negLogPosterior a σ π p y (g qhat) ≤ negLogPosterior a σ π p y (g q))
    {n : Fin M → ℕ} (hn_le : totalLoad n ≤ Kmax)
    (hsupp : 0 < priorWeight π (totalLoad n)) :
    totalLoad (g qhat) = (qhat : ℕ) ∧
      0 < priorWeight π (totalLoad (g qhat)) ∧
      negLogPosterior a σ π p y (g qhat) ≤ negLogPosterior a σ π p y n ∧
      jointUnnormPosterior a σ π p y ⟨totalLoad n, Nat.lt_succ_of_le hn_le⟩ n ≤
        jointUnnormPosterior a σ π p y qhat (g qhat) := by
  have hload_qhat : totalLoad (g qhat) = (qhat : ℕ) := by
    rw [totalLoad_apply]
    exact hg.sum_eq qhat
  have hsupp_qhat : 0 < priorWeight π (totalLoad (g qhat)) := by
    rw [hload_qhat, priorWeight_coe]
    exact NNReal.coe_pos.mpr hqhat
  let q : Fin (Kmax + 1) := ⟨totalLoad n, Nat.lt_succ_of_le hn_le⟩
  have hq_pos : 0 < π.weights q := by
    have hcoe : (priorWeight π (q : ℕ)) = (π.weights q : ℝ) := priorWeight_coe π q
    rw [← NNReal.coe_pos, ← hcoe]
    exact hsupp
  have hneg : negLogPosterior a σ π p y (g qhat) ≤ negLogPosterior a σ π p y n :=
    le_trans (hmin q hq_pos) (negLogPosterior_le_of_isGreedyPrefixChain hσ π hp y hg rfl).1
  refine ⟨hload_qhat, hsupp_qhat, hneg, ?_⟩
  exact (jointUnnormPosterior_le_iff_negLogPosterior_le_of_ne_zero hσ hp y hq_pos hqhat rfl
    hload_qhat).mpr hneg

/-- **Theorem 1 (Part 3b — Global Unnormalized Joint Posterior Maximization)**: under `0 < σ` and
`∀ m, 0 < p.weights m`, `(qhat, g qhat)` maximizes `jointUnnormPosterior a σ π p y q n` over ALL
`(q, n) : Fin (Kmax + 1) × (Fin M → ℕ)`, including unsupported loads (`π_q = 0`) and mismatched
loads (`totalLoad n ≠ q`). -/
theorem theorem1_joint_posterior_max {Kmax M : ℕ} {a σ : ℝ} (hσ : 0 < σ)
    (π : StdSimplex ℝ≥0 (Fin (Kmax + 1)))
    {p : StdSimplex ℝ≥0 (Fin M)} (hp : ∀ m, 0 < p.weights m)
    (y : EuclideanSpace ℝ (Fin M))
    {g : ℕ → Fin M → ℕ} (hg : Optimization.IsGreedyPrefixChain (binCost a σ p y) g)
    {qhat : Fin (Kmax + 1)} (hqhat : 0 < π.weights qhat)
    (hmin : ∀ q : Fin (Kmax + 1), 0 < π.weights q →
      negLogPosterior a σ π p y (g qhat) ≤ negLogPosterior a σ π p y (g q))
    (q : Fin (Kmax + 1)) (n : Fin M → ℕ) :
    jointUnnormPosterior a σ π p y q n ≤ jointUnnormPosterior a σ π p y qhat (g qhat) := by
  have hload_qhat : totalLoad (g qhat) = (qhat : ℕ) := by
    rw [totalLoad_apply]
    exact hg.sum_eq qhat
  have hnonneg_opt : 0 ≤ jointUnnormPosterior a σ π p y qhat (g qhat) := by
    rw [jointUnnormPosterior_eq_const_mul_exp_neg_negLogPosterior hσ hp y hqhat hload_qhat]
    positivity
  by_cases hload_q : totalLoad n = (q : ℕ)
  · by_cases hπq : π.weights q = 0
    · rw [jointUnnormPosterior_eq_zero_of_prior_eq_zero a σ π p y hπq n]
      exact hnonneg_opt
    · have hπq_pos : 0 < π.weights q := pos_iff_ne_zero.mpr hπq
      rw [jointUnnormPosterior_le_iff_negLogPosterior_le hσ hp y hπq_pos hqhat hload_q hload_qhat]
      exact le_trans (hmin q hπq_pos)
        (negLogPosterior_le_of_isGreedyPrefixChain hσ.ne' π hp y hg hload_q).1
  · rw [jointUnnormPosterior_def, loadCountPrior_real_singleton,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hload_q), zero_mul]
    exact hnonneg_opt

/-- **Theorem 1 (Part 3c — Almost-Everywhere Exact Bayes Posterior Maximization)**: under
`0 < M`, `0 < σ`, and `∀ m, 0 < p.weights m`, for any family of greedy prefix chains `g y` and any
selector `qhatOf y` minimizing `negLogPosterior` over supported loads, `(qhatOf y, g y (qhatOf y))`
maximizes the exact conditional Bayes posterior mass
`(((uraObservationKernel Kmax M a σ)†(loadCountPrior π p)) y).real {(q, n)}` over all `(q, n)`
almost everywhere under the marginal observation law. -/
theorem theorem1_ae_bayes_posterior_max {Kmax M : ℕ} (hM : 0 < M) {a σ : ℝ} (hσ : 0 < σ)
    (π : StdSimplex ℝ≥0 (Fin (Kmax + 1)))
    {p : StdSimplex ℝ≥0 (Fin M)} (hp : ∀ m, 0 < p.weights m)
    {g : EuclideanSpace ℝ (Fin M) → ℕ → Fin M → ℕ}
    (hg : ∀ y, Optimization.IsGreedyPrefixChain (binCost a σ p y) (g y))
    (qhatOf : EuclideanSpace ℝ (Fin M) → Fin (Kmax + 1))
    (hqhat : ∀ y, 0 < π.weights (qhatOf y))
    (hmin : ∀ y (q : Fin (Kmax + 1)), 0 < π.weights q →
      negLogPosterior a σ π p y (g y (qhatOf y)) ≤ negLogPosterior a σ π p y (g y q)) :
    ∀ᵐ y ∂(uraObservationKernel Kmax M a σ ∘ₘ loadCountPrior π p),
      ∀ (q : Fin (Kmax + 1)) (n : Fin M → ℕ),
        (((uraObservationKernel Kmax M a σ)†(loadCountPrior π p)) y).real {(q, n)} ≤
          (((uraObservationKernel Kmax M a σ)†(loadCountPrior π p)) y).real
            {(qhatOf y, g y (qhatOf y))} := by
  filter_upwards [ae_posterior_singleton_eq_jointUnnormPosterior_div hσ π p] with y hy q n
  set Z := ∑ q' : Fin (Kmax + 1), ∑ n' ∈ Finset.piAntidiag Finset.univ (q' : ℕ),
    jointUnnormPosterior a σ π p y q' n'
  have hZ_pos : 0 < Z := by
    let m₀ : Fin M := ⟨0, hM⟩
    let q₀ := qhatOf y
    let n₀ : Fin M → ℕ := Function.update (0 : Fin M → ℕ) m₀ (q₀ : ℕ)
    have hsum_n₀ : ∑ m : Fin M, n₀ m = (q₀ : ℕ) := by
      rw [Finset.sum_eq_single m₀]
      · simp [n₀]
      · intro m _ hm
        simp [n₀, hm]
      · intro hm
        exact absurd (Finset.mem_univ m₀) hm
    have hload_n₀ : totalLoad n₀ = (q₀ : ℕ) := by
      rw [totalLoad_apply]
      exact hsum_n₀
    have hn₀_mem : n₀ ∈ Finset.piAntidiag Finset.univ (q₀ : ℕ) :=
      Finset.mem_piAntidiag.mpr ⟨hsum_n₀, fun m _ ↦ Finset.mem_univ m⟩
    have hterm_pos : 0 < jointUnnormPosterior a σ π p y q₀ n₀ := by
      rw [jointUnnormPosterior_eq_const_mul_exp_neg_negLogPosterior hσ hp y (hqhat y) hload_n₀]
      positivity
    have hnonneg : ∀ q' : Fin (Kmax + 1), ∀ n' ∈ Finset.piAntidiag Finset.univ (q' : ℕ),
        0 ≤ jointUnnormPosterior a σ π p y q' n' := by
      intro q' n' _
      rw [jointUnnormPosterior_def]
      exact mul_nonneg ENNReal.toReal_nonneg (multivariateGaussianPDFReal_nonneg _ _ _)
    have hle1 :
        jointUnnormPosterior a σ π p y q₀ n₀ ≤
          ∑ n' ∈ Finset.piAntidiag Finset.univ (q₀ : ℕ),
            jointUnnormPosterior a σ π p y q₀ n' :=
      Finset.single_le_sum (hnonneg q₀) hn₀_mem
    have hle2 :
        (∑ n' ∈ Finset.piAntidiag Finset.univ (q₀ : ℕ),
          jointUnnormPosterior a σ π p y q₀ n') ≤ Z :=
      Finset.single_le_sum
        (fun q' _ ↦ Finset.sum_nonneg fun n' hn' ↦ hnonneg q' n' hn') (Finset.mem_univ q₀)
    exact lt_of_lt_of_le hterm_pos (le_trans hle1 hle2)
  have hmul_le :
      (((uraObservationKernel Kmax M a σ)†(loadCountPrior π p)) y).real {(q, n)} * Z ≤
        (((uraObservationKernel Kmax M a σ)†(loadCountPrior π p)) y).real
          {(qhatOf y, g y (qhatOf y))} * Z := by
    rw [hy q n, hy (qhatOf y) (g y (qhatOf y))]
    exact theorem1_joint_posterior_max hσ π hp y (hg y) (hqhat y) (hmin y) q n
  exact le_of_mul_le_mul_right hmul_le hZ_pos

/-! ### 2. Algorithm 1: Braun min-heap exact joint MAP decoder and complexity -/

/-- Min-heap entry `(δ, m)` storing marginal cost increment `δ : ℝ` and bin index `m : Fin M`. -/
@[ext]
structure HeapEntry (M : ℕ) where
  /-- Current forward marginal cost increment `Δ_m(n_m)`. -/
  cost : ℝ
  /-- Bin index `m : Fin M`. -/
  bin : Fin M

/-- Lexicographic comparison key `(e.cost, e.bin) : ℝ ×ₗ Fin M` breaking cost ties deterministically
by bin index. -/
def heapEntryKey {M : ℕ} (e : HeapEntry M) : ℝ ×ₗ Fin M :=
  toLex (e.cost, e.bin)

theorem heapEntryKey_def {M : ℕ} :
    heapEntryKey (M := M) = fun e ↦ toLex (e.cost, e.bin) := by
  rfl

@[simp, grind =]
theorem heapEntryKey_apply {M : ℕ} (e : HeapEntry M) :
    heapEntryKey e = toLex (e.cost, e.bin) := by
  rfl

theorem heapEntryKey_le_cost {M : ℕ} {e₁ e₂ : HeapEntry M}
    (h : heapEntryKey e₁ ≤ heapEntryKey e₂) :
    e₁.cost ≤ e₂.cost := by
  rw [heapEntryKey_apply, heapEntryKey_apply, Prod.Lex.toLex_le_toLex] at h
  rcases h with hlt | ⟨heq, _⟩
  · exact hlt.le
  · exact heq.le

/-- **Algorithm 1, Step 1 (entries)**: initial list `[(Δ_m(0), m) | m ∈ Fin M]`. -/
noncomputable def algorithm1InitEntries {M : ℕ} (a σ : ℝ)
    (p : StdSimplex ℝ≥0 (Fin M)) (y : EuclideanSpace ℝ (Fin M)) : List (HeapEntry M) :=
  (List.finRange M).map fun m ↦ ⟨binIncrement a σ p y m 0, m⟩

/-- **Algorithm 1, Step 1 (heap)**: initial Braun min-heap built in `O(M)` comparisons via
`buildBraunHeap`. -/
noncomputable def algorithm1InitHeap {M : ℕ} (a σ : ℝ)
    (p : StdSimplex ℝ≥0 (Fin M)) (y : EuclideanSpace ℝ (Fin M)) : BraunHeap (HeapEntry M) :=
  buildBraunHeap heapEntryKey (algorithm1InitEntries a σ p y)

/-- **Algorithm 1, Step 1 (base score)**: `C_0 = ∑ m, y_m^2 / (2 σ^2)`. -/
noncomputable def algorithm1InitScore {M : ℕ} (σ : ℝ) (y : EuclideanSpace ℝ (Fin M)) : ℝ :=
  ∑ m : Fin M, y m ^ 2 / (2 * σ ^ 2)

/-- Number of key comparisons performed during Step 1 heap initialization. -/
noncomputable def algorithm1InitComparisons {M : ℕ} (a σ : ℝ)
    (p : StdSimplex ℝ≥0 (Fin M)) (y : EuclideanSpace ℝ (Fin M)) : ℕ :=
  buildBraunHeapCmp heapEntryKey (algorithm1InitEntries a σ p y)

/-- **Algorithm 1, Step 2 (single iteration)**: pop minimum `(δ, m)` from the root of `heap`,
increment `n_m ← n_m + 1`, update `C ← C + δ`, and replace the root with `(Δ_m(n_m + 1), m)` via
`replaceRoot`. -/
noncomputable def algorithm1Step {M : ℕ} (a σ : ℝ)
    (p : StdSimplex ℝ≥0 (Fin M)) (y : EuclideanSpace ℝ (Fin M))
    (n : Fin M → ℕ) (C : ℝ) (heap : BraunHeap (HeapEntry M)) :
    (Fin M → ℕ) × ℝ × BraunHeap (HeapEntry M) × Option (Fin M) × ℕ :=
  match heap with
  | .nil => (n, C, .nil, none, 0)
  | .node top l r =>
    let m := top.bin
    let n' := Function.update n m (n m + 1)
    let C' := C + top.cost
    let e' : HeapEntry M := ⟨binIncrement a σ p y m (n' m), m⟩
    (n', C', (replaceRoot heapEntryKey e' (.node top l r)).2, some m,
      replaceRootCmp heapEntryKey e' (.node top l r))

/-- **Algorithm 1, Steps 1–2 (`q`-step prefix execution)**: runs `q` iterations of `algorithm1Step`
from `(0, C_0, initHeap)` and returns `(counts, score, heap, trace, scores, comparisons)`. -/
noncomputable def algorithm1Prefix {M : ℕ} (a σ : ℝ)
    (p : StdSimplex ℝ≥0 (Fin M)) (y : EuclideanSpace ℝ (Fin M)) :
    ℕ → (Fin M → ℕ) × ℝ × BraunHeap (HeapEntry M) × List (Fin M) × List ℝ × ℕ
  | 0 =>
    (0, algorithm1InitScore σ y, algorithm1InitHeap a σ p y,
      [], [algorithm1InitScore σ y], algorithm1InitComparisons a σ p y)
  | q + 1 =>
    let st := algorithm1Prefix a σ p y q
    let res := algorithm1Step a σ p y st.1 st.2.1 st.2.2.1
    (res.1, res.2.1, res.2.2.1,
      st.2.2.2.1 ++ res.2.2.2.1.toList,
      st.2.2.2.2.1 ++ [res.2.1],
      st.2.2.2.2.2 + res.2.2.2.2)

/-- Count vector maintained by Algorithm 1 after `q` steps. -/
noncomputable def algorithm1Counts {M : ℕ} (a σ : ℝ)
    (p : StdSimplex ℝ≥0 (Fin M)) (y : EuclideanSpace ℝ (Fin M)) (q : ℕ) : Fin M → ℕ :=
  (algorithm1Prefix a σ p y q).1

/-- Cumulative separable cost `C_q` maintained by Algorithm 1 after `q` steps. -/
noncomputable def algorithm1Score {M : ℕ} (a σ : ℝ)
    (p : StdSimplex ℝ≥0 (Fin M)) (y : EuclideanSpace ℝ (Fin M)) (q : ℕ) : ℝ :=
  (algorithm1Prefix a σ p y q).2.1

/-- Braun min-heap maintained by Algorithm 1 after `q` steps. -/
noncomputable def algorithm1Heap {M : ℕ} (a σ : ℝ)
    (p : StdSimplex ℝ≥0 (Fin M)) (y : EuclideanSpace ℝ (Fin M)) (q : ℕ) :
    BraunHeap (HeapEntry M) :=
  (algorithm1Prefix a σ p y q).2.2.1

/-- Recorded coordinate trace `[m_1, ..., m_q]` produced by Algorithm 1 after `q` steps. -/
noncomputable def algorithm1Trace {M : ℕ} (a σ : ℝ)
    (p : StdSimplex ℝ≥0 (Fin M)) (y : EuclideanSpace ℝ (Fin M)) (q : ℕ) : List (Fin M) :=
  (algorithm1Prefix a σ p y q).2.2.2.1

/-- Recorded cumulative score buffer `[C_0, ..., C_q]` produced by Algorithm 1 after `q` steps. -/
noncomputable def algorithm1Scores {M : ℕ} (a σ : ℝ)
    (p : StdSimplex ℝ≥0 (Fin M)) (y : EuclideanSpace ℝ (Fin M)) (q : ℕ) : List ℝ :=
  (algorithm1Prefix a σ p y q).2.2.2.2.1

/-- Total number of heap key comparisons performed by Algorithm 1 through step `q`. -/
noncomputable def algorithm1Comparisons {M : ℕ} (a σ : ℝ)
    (p : StdSimplex ℝ≥0 (Fin M)) (y : EuclideanSpace ℝ (Fin M)) (q : ℕ) : ℕ :=
  (algorithm1Prefix a σ p y q).2.2.2.2.2

@[simp]
theorem algorithm1Counts_zero {M : ℕ} (a σ : ℝ)
    (p : StdSimplex ℝ≥0 (Fin M)) (y : EuclideanSpace ℝ (Fin M)) :
    algorithm1Counts a σ p y 0 = 0 := by
  rfl

@[simp]
theorem algorithm1Score_zero {M : ℕ} (a σ : ℝ)
    (p : StdSimplex ℝ≥0 (Fin M)) (y : EuclideanSpace ℝ (Fin M)) :
    algorithm1Score a σ p y 0 = algorithm1InitScore σ y := by
  rfl

@[simp]
theorem algorithm1Heap_zero {M : ℕ} (a σ : ℝ)
    (p : StdSimplex ℝ≥0 (Fin M)) (y : EuclideanSpace ℝ (Fin M)) :
    algorithm1Heap a σ p y 0 = algorithm1InitHeap a σ p y := by
  rfl

@[simp]
theorem algorithm1Trace_zero {M : ℕ} (a σ : ℝ)
    (p : StdSimplex ℝ≥0 (Fin M)) (y : EuclideanSpace ℝ (Fin M)) :
    algorithm1Trace a σ p y 0 = [] := by
  rfl

@[simp]
theorem algorithm1Scores_zero {M : ℕ} (a σ : ℝ)
    (p : StdSimplex ℝ≥0 (Fin M)) (y : EuclideanSpace ℝ (Fin M)) :
    algorithm1Scores a σ p y 0 = [algorithm1InitScore σ y] := by
  rfl

@[simp]
theorem algorithm1Comparisons_zero {M : ℕ} (a σ : ℝ)
    (p : StdSimplex ℝ≥0 (Fin M)) (y : EuclideanSpace ℝ (Fin M)) :
    algorithm1Comparisons a σ p y 0 = algorithm1InitComparisons a σ p y := by
  rfl

/-- **Algorithm 1, Step 4 (`replayTrace`)**: reconstruct a message-count vector by replaying a
sequence of selected coordinates `ms : List (Fin M)` starting from zero counts `0`. -/
def replayTrace (M : ℕ) (ms : List (Fin M)) : Fin M → ℕ :=
  ms.foldl (fun n m ↦ Function.update n m (n m + 1)) 0

@[simp]
theorem replayTrace_nil (M : ℕ) : replayTrace M [] = 0 := by
  rfl

@[simp]
theorem replayTrace_append_singleton (M : ℕ) (ms : List (Fin M)) (m : Fin M) :
    replayTrace M (ms ++ [m]) = Function.update (replayTrace M ms) m (replayTrace M ms m + 1) := by
  simp [replayTrace]

theorem totalLoad_replayTrace (M : ℕ) (ms : List (Fin M)) :
    totalLoad (replayTrace M ms) = ms.length := by
  induction ms using List.reverseRecOn with
  | nil => simp
  | append_singleton ms m ih =>
    rw [replayTrace_append_singleton, totalLoad_apply,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m)]
    simp only [Function.update_self]
    have herase :
        ∑ j ∈ Finset.univ.erase m,
          Function.update (replayTrace M ms) m (replayTrace M ms m + 1) j =
        ∑ j ∈ Finset.univ.erase m, replayTrace M ms j :=
      Finset.sum_congr rfl fun j hj ↦ Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _
    have hsum_ms :
        replayTrace M ms m + ∑ j ∈ Finset.univ.erase m, replayTrace M ms j = ms.length := by
      rw [Finset.add_sum_erase Finset.univ (fun j ↦ replayTrace M ms j) (Finset.mem_univ m),
        ← totalLoad_apply]
      exact ih
    rw [herase, List.length_append, List.length_singleton]
    omega

private def Algorithm1Inv {M : ℕ} (a σ : ℝ)
    (p : StdSimplex ℝ≥0 (Fin M)) (y : EuclideanSpace ℝ (Fin M)) (q : ℕ) : Prop :=
  (algorithm1Heap a σ p y q).size = M ∧
  (algorithm1Heap a σ p y q).IsBraun ∧
  (algorithm1Heap a σ p y q).IsMinHeap heapEntryKey ∧
  (∀ j : Fin M, (algorithm1Heap a σ p y q).countP (fun e ↦ decide (e.bin = j)) = 1) ∧
  (∀ e : HeapEntry M, (algorithm1Heap a σ p y q).Mem e →
    e.cost = binIncrement a σ p y e.bin (algorithm1Counts a σ p y q e.bin)) ∧
  algorithm1Score a σ p y q =
    Optimization.separableCost (binCost a σ p y) (algorithm1Counts a σ p y q) ∧
  (algorithm1Trace a σ p y q).length = q ∧
  (algorithm1Scores a σ p y q).length = q + 1 ∧
  algorithm1Comparisons a σ p y q ≤ 4 * M + 2 * q * Nat.log 2 M ∧
  ∀ k ≤ q, replayTrace M ((algorithm1Trace a σ p y q).take k) = algorithm1Counts a σ p y k

private lemma countP_finRange_decide_eq {M : ℕ} (j : Fin M) :
    (List.finRange M).countP (fun m ↦ decide (m = j)) = 1 := by
  have hnodup : (List.finRange M).Nodup := List.nodup_finRange M
  have hmem : j ∈ List.finRange M := List.mem_finRange j
  generalize List.finRange M = l at hnodup hmem ⊢
  induction l with
  | nil => simp at hmem
  | cons a l ih =>
    rw [List.nodup_cons] at hnodup
    rw [List.mem_cons] at hmem
    simp only [List.countP_cons, decide_eq_true_eq]
    rcases hmem with rfl | hmem_l
    · have h0 : l.countP (fun m ↦ decide (m = j)) = 0 := by
        rw [List.countP_eq_zero]
        intro x hx hxj
        simp only [decide_eq_true_eq] at hxj
        subst hxj
        exact hnodup.1 hx
      simp [h0]
    · have hne : a ≠ j := fun h ↦ hnodup.1 (h ▸ hmem_l)
      simp [hne, ih hnodup.2 hmem_l]

private lemma algorithm1Inv_zero {M : ℕ} (a σ : ℝ)
    (p : StdSimplex ℝ≥0 (Fin M)) (y : EuclideanSpace ℝ (Fin M)) :
    Algorithm1Inv a σ p y 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [algorithm1InitHeap, algorithm1InitEntries]
  · exact isBraun_buildBraunHeap heapEntryKey _
  · exact isMinHeap_buildBraunHeap heapEntryKey _
  · intro j
    simp only [algorithm1Heap_zero, algorithm1InitHeap, countP_buildBraunHeap,
      algorithm1InitEntries, List.countP_map]
    have hcomp :
        ((fun e : HeapEntry M ↦ decide (e.bin = j)) ∘
          fun m : Fin M ↦ (⟨binIncrement a σ p y m 0, m⟩ : HeapEntry M)) =
          fun m ↦ decide (m = j) := by
      ext m; rfl
    rw [hcomp]
    exact countP_finRange_decide_eq j
  · intro e he
    simp only [algorithm1Heap_zero, algorithm1InitHeap, mem_buildBraunHeap_iff,
      algorithm1InitEntries, List.mem_map, List.mem_finRange, true_and] at he
    rcases he with ⟨m, rfl⟩
    simp
  · simp [algorithm1InitScore, Optimization.separableCost_apply]
  · simp
  · simp
  · have h := buildBraunHeapCmp_le heapEntryKey (algorithm1InitEntries a σ p y)
    have hlen : (algorithm1InitEntries a σ p y).length = M := by
      simp [algorithm1InitEntries]
    rw [hlen] at h
    change buildBraunHeapCmp heapEntryKey (algorithm1InitEntries a σ p y) ≤
      4 * M + 2 * 0 * Nat.log 2 M
    omega
  · intro k hk
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
    subst hk0
    simp

private lemma algorithm1Inv_step {M : ℕ} (hM : 0 < M) (a σ : ℝ)
    (p : StdSimplex ℝ≥0 (Fin M)) (y : EuclideanSpace ℝ (Fin M)) (q : ℕ)
    (ih : Algorithm1Inv a σ p y q) :
    Algorithm1Inv a σ p y (q + 1) ∧
      ∃ m : Fin M,
        Optimization.IsGreedyStep (binCost a σ p y) (algorithm1Counts a σ p y q) m ∧
        algorithm1Counts a σ p y (q + 1) =
          Function.update (algorithm1Counts a σ p y q) m (algorithm1Counts a σ p y q m + 1) := by
  rcases ih with ⟨hsize, hbraun, hminheap, hcnt, hcost, hscore, htr_len, hsc_len, hcmps, hrep⟩
  have hne : algorithm1Heap a σ p y q ≠ .nil := by
    intro hnil
    rw [hnil, BraunHeap.size_nil] at hsize
    omega
  cases hheap : algorithm1Heap a σ p y q with
  | nil => exact absurd hheap hne
  | node top l r =>
    rw [hheap] at hsize hbraun hminheap hcnt hcost
    set m := top.bin
    set n := algorithm1Counts a σ p y q
    set C := algorithm1Score a σ p y q
    set n' := Function.update n m (n m + 1)
    set C' := C + top.cost
    set e' : HeapEntry M := ⟨binIncrement a σ p y m (n' m), m⟩
    have hstep_eq :
        algorithm1Prefix a σ p y (q + 1) =
          (n', C', (replaceRoot heapEntryKey e' (.node top l r)).2,
            algorithm1Trace a σ p y q ++ [m],
            algorithm1Scores a σ p y q ++ [C'],
            algorithm1Comparisons a σ p y q + replaceRootCmp heapEntryKey e' (.node top l r)) := by
      change (let res := algorithm1Step a σ p y n C (algorithm1Heap a σ p y q)
        (res.1, res.2.1, res.2.2.1,
          algorithm1Trace a σ p y q ++ res.2.2.2.1.toList,
          algorithm1Scores a σ p y q ++ [res.2.1],
          algorithm1Comparisons a σ p y q + res.2.2.2.2)) = _
      rw [hheap]
      rfl
    have hcounts_succ : algorithm1Counts a σ p y (q + 1) = n' := by
      simp [algorithm1Counts, hstep_eq]
    have hscore_succ : algorithm1Score a σ p y (q + 1) = C' := by
      simp [algorithm1Score, hstep_eq]
    have hheap_succ :
        algorithm1Heap a σ p y (q + 1) = (replaceRoot heapEntryKey e' (.node top l r)).2 := by
      simp [algorithm1Heap, hstep_eq]
    have htrace_succ : algorithm1Trace a σ p y (q + 1) = algorithm1Trace a σ p y q ++ [m] := by
      simp [algorithm1Trace, hstep_eq]
    have hscores_succ : algorithm1Scores a σ p y (q + 1) = algorithm1Scores a σ p y q ++ [C'] := by
      simp [algorithm1Scores, hstep_eq]
    have hcmps_succ :
        algorithm1Comparisons a σ p y (q + 1) =
          algorithm1Comparisons a σ p y q + replaceRootCmp heapEntryKey e' (.node top l r) := by
      simp [algorithm1Comparisons, hstep_eq]
    have htop_mem : (BraunHeap.node top l r).Mem top := BraunHeap.mem_node_iff.mpr (Or.inl rfl)
    have htop_cost : top.cost = binIncrement a σ p y m (n m) := hcost top htop_mem
    have hgreedy : Optimization.IsGreedyStep (binCost a σ p y) n m := by
      rw [isGreedyStep_binCost_iff]
      intro j
      have hj_pos : 0 < (BraunHeap.node top l r).countP (fun e ↦ decide (e.bin = j)) := by
        rw [hcnt j]; omega
      rcases BraunHeap.exists_mem_of_countP_pos hj_pos with ⟨ej, hej_mem, hej_bin⟩
      simp only [decide_eq_true_eq] at hej_bin
      have hej_cost : ej.cost = binIncrement a σ p y j (n j) := by
        rw [← hej_bin]
        exact hcost ej hej_mem
      have hkey_le : heapEntryKey top ≤ heapEntryKey ej := hminheap.root_le hej_mem
      have hcost_le : top.cost ≤ ej.cost := heapEntryKey_le_cost hkey_le
      linarith
    have hcnt_succ :
        ∀ j : Fin M,
          (algorithm1Heap a σ p y (q + 1)).countP (fun e ↦ decide (e.bin = j)) = 1 := by
      intro j
      rw [hheap_succ]
      have hrep_cnt := countP_snd_replaceRoot heapEntryKey (fun e ↦ decide (e.bin = j)) e'
        (by rw [hsize]; exact hM : 0 < (BraunHeap.node top l r).size)
      simp only [fst_replaceRoot_node] at hrep_cnt
      have htop_e' : (decide (top.bin = j)) = decide (e'.bin = j) := rfl
      rw [hcnt j, htop_e'] at hrep_cnt
      omega
    have hcost_succ :
        ∀ e : HeapEntry M, (algorithm1Heap a σ p y (q + 1)).Mem e →
          e.cost = binIncrement a σ p y e.bin (algorithm1Counts a σ p y (q + 1) e.bin) := by
      intro e he
      rw [hheap_succ, snd_replaceRoot_node, mem_siftDown_iff] at he
      rw [hcounts_succ]
      rcases he with rfl | hel | her
      · rfl
      · have he_mem : (BraunHeap.node top l r).Mem e :=
          BraunHeap.mem_node_iff.mpr (Or.inr (Or.inl hel))
        have hne_m : e.bin ≠ m := by
          intro hbin_eq
          have hm1 := hcnt m
          simp only [BraunHeap.countP_node, m, decide_true, ↓reduceIte] at hm1
          have hl0 : l.countP (fun u ↦ decide (u.bin = top.bin)) = 0 := by omega
          have hfalse := (BraunHeap.countP_eq_zero_iff_forall_mem.mp hl0) e hel
          simp [hbin_eq, m] at hfalse
        simp only [n', Function.update_of_ne hne_m]
        exact hcost e he_mem
      · have he_mem : (BraunHeap.node top l r).Mem e :=
          BraunHeap.mem_node_iff.mpr (Or.inr (Or.inr her))
        have hne_m : e.bin ≠ m := by
          intro hbin_eq
          have hm1 := hcnt m
          simp only [BraunHeap.countP_node, m, decide_true, ↓reduceIte] at hm1
          have hr0 : r.countP (fun u ↦ decide (u.bin = top.bin)) = 0 := by omega
          have hfalse := (BraunHeap.countP_eq_zero_iff_forall_mem.mp hr0) e her
          simp [hbin_eq, m] at hfalse
        simp only [n', Function.update_of_ne hne_m]
        exact hcost e he_mem
    have hscore_eq :
        algorithm1Score a σ p y (q + 1) =
          Optimization.separableCost (binCost a σ p y) (algorithm1Counts a σ p y (q + 1)) := by
      rw [hscore_succ, hcounts_succ]
      dsimp only [C', n']
      rw [Optimization.separableCost_update_succ, marginalIncrement_binCost_eq_binIncrement,
        hscore, htop_cost]
    have hcmp_step_le : replaceRootCmp heapEntryKey e' (.node top l r) ≤ 2 * Nat.log 2 M := by
      have h := replaceRootCmp_le heapEntryKey e' hbraun
      rwa [hsize] at h
    refine ⟨⟨?_, ?_, ?_, hcnt_succ, hcost_succ, hscore_eq, ?_, ?_, ?_, ?_⟩,
      m, hgreedy, hcounts_succ⟩
    · rw [hheap_succ, size_snd_replaceRoot heapEntryKey e' (by rw [hsize]; exact hM), hsize]
    · rw [hheap_succ]
      exact isBraun_snd_replaceRoot heapEntryKey e' hbraun
    · rw [hheap_succ]
      exact isMinHeap_snd_replaceRoot heapEntryKey e' hbraun hminheap
    · simp [htrace_succ, htr_len]
    · simp [hscores_succ, hsc_len]
    · rw [hcmps_succ]
      have hmul : 2 * (q + 1) * Nat.log 2 M = 2 * q * Nat.log 2 M + 2 * Nat.log 2 M := by ring
      omega
    · intro k hk
      rw [htrace_succ]
      rcases Nat.eq_or_lt_of_le hk with rfl | hlt
      · have htake_all :
            (algorithm1Trace a σ p y q ++ [m]).take (q + 1) = algorithm1Trace a σ p y q ++ [m] := by
          rw [List.take_of_length_le (by simp [htr_len])]
        have htake_q : (algorithm1Trace a σ p y q).take q = algorithm1Trace a σ p y q :=
          List.take_of_length_le (by omega)
        rw [htake_all, replayTrace_append_singleton, ← htake_q, hrep q le_rfl, hcounts_succ]
      · have hk_le : k ≤ q := Nat.lt_succ_iff.mp hlt
        have htake :
            (algorithm1Trace a σ p y q ++ [m]).take k = (algorithm1Trace a σ p y q).take k :=
          List.take_append_of_le_length (by omega)
        rw [htake]
        exact hrep k hk_le

private lemma algorithm1Inv_all {M : ℕ} (hM : 0 < M) (a σ : ℝ)
    (p : StdSimplex ℝ≥0 (Fin M)) (y : EuclideanSpace ℝ (Fin M)) (q : ℕ) :
    Algorithm1Inv a σ p y q := by
  induction q with
  | zero => exact algorithm1Inv_zero a σ p y
  | succ q ih => exact (algorithm1Inv_step hM a σ p y q ih).1

/-- For any positive bin count `0 < M`, the sequence of count vectors `algorithm1Counts a σ p y`
generated by Algorithm 1 is a valid `Optimization.IsGreedyPrefixChain (binCost a σ p y)`. -/
theorem isGreedyPrefixChain_algorithm1Counts {M : ℕ} (hM : 0 < M) (a σ : ℝ)
    (p : StdSimplex ℝ≥0 (Fin M)) (y : EuclideanSpace ℝ (Fin M)) :
    Optimization.IsGreedyPrefixChain (binCost a σ p y) (algorithm1Counts a σ p y) := by
  rw [Optimization.isGreedyPrefixChain_iff]
  refine ⟨algorithm1Counts_zero a σ p y, fun q ↦ ?_⟩
  rcases (algorithm1Inv_step hM a σ p y q (algorithm1Inv_all hM a σ p y q)).2 with ⟨m, hg, hstep⟩
  exact ⟨m, hg, hstep⟩

/-- At every step `q`, Algorithm 1's cumulative score `algorithm1Score a σ p y q` equals the exact
separable cost `Optimization.separableCost (binCost a σ p y) (algorithm1Counts a σ p y q)`. -/
theorem algorithm1Score_eq_separableCost {M : ℕ} (hM : 0 < M) (a σ : ℝ)
    (p : StdSimplex ℝ≥0 (Fin M)) (y : EuclideanSpace ℝ (Fin M)) (q : ℕ) :
    algorithm1Score a σ p y q =
      Optimization.separableCost (binCost a σ p y) (algorithm1Counts a σ p y q) :=
  (algorithm1Inv_all hM a σ p y q).2.2.2.2.2.1

/-- **Trace Replay Invariant (Algorithm 1, Step 4)**: for every `k ≤ q`, replaying the first `k`
recorded coordinates of `algorithm1Trace a σ p y q` from `0` reconstructs
`algorithm1Counts a σ p y k`. -/
theorem replayTrace_take_algorithm1Trace_eq_counts {M : ℕ} (hM : 0 < M) (a σ : ℝ)
    (p : StdSimplex ℝ≥0 (Fin M)) (y : EuclideanSpace ℝ (Fin M)) {k q : ℕ} (hk : k ≤ q) :
    replayTrace M ((algorithm1Trace a σ p y q).take k) = algorithm1Counts a σ p y k :=
  (algorithm1Inv_all hM a σ p y q).2.2.2.2.2.2.2.2.2 k hk

/-- List of prior-supported candidate loads `{q : Fin (Kmax + 1) | 0 < π.weights q}` inspected in
Step 3 of Algorithm 1. -/
noncomputable def algorithm1SupportedLoads {Kmax : ℕ}
    (π : StdSimplex ℝ≥0 (Fin (Kmax + 1))) : List (Fin (Kmax + 1)) :=
  (List.finRange (Kmax + 1)).filter fun q ↦ decide (0 < π.weights q)

/-- Full joint score `C_q - log π_q - log(q!)` evaluated at candidate load `q` in Step 3 of
Algorithm 1. -/
noncomputable def algorithm1CandidateScore {Kmax M : ℕ} (a σ : ℝ)
    (π : StdSimplex ℝ≥0 (Fin (Kmax + 1))) (p : StdSimplex ℝ≥0 (Fin M))
    (y : EuclideanSpace ℝ (Fin M)) (q : Fin (Kmax + 1)) : ℝ :=
  algorithm1Score a σ p y (q : ℕ) -
    Real.log (π.weights q : ℝ) - Real.log ((q : ℕ).factorial : ℝ)

theorem algorithm1CandidateScore_eq_negLogPosterior {Kmax M : ℕ} (hM : 0 < M) (a σ : ℝ)
    (π : StdSimplex ℝ≥0 (Fin (Kmax + 1))) (p : StdSimplex ℝ≥0 (Fin M))
    (y : EuclideanSpace ℝ (Fin M)) (q : Fin (Kmax + 1)) :
    algorithm1CandidateScore a σ π p y q =
      negLogPosterior a σ π p y (algorithm1Counts a σ p y (q : ℕ)) := by
  have hload : totalLoad (algorithm1Counts a σ p y (q : ℕ)) = (q : ℕ) := by
    rw [totalLoad_apply]
    exact (isGreedyPrefixChain_algorithm1Counts hM a σ p y).sum_eq (q : ℕ)
  rw [algorithm1CandidateScore, algorithm1Score_eq_separableCost hM,
    negLogPosterior_eq_separableCost_add_loadPenalty, loadPenalty_apply, ← totalLoad_apply,
    hload, priorWeight_coe]
  ring

/-- **Algorithm 1, Step 3 (`K̂` selection)**: scans `{q : Fin (Kmax + 1) | 0 < π.weights q}`
(skipping `π_q = 0`) and returns a load minimizing `C_q - log π_q - log(q!)`. -/
noncomputable def algorithm1SelectLoad {Kmax M : ℕ} (a σ : ℝ)
    (π : StdSimplex ℝ≥0 (Fin (Kmax + 1))) (p : StdSimplex ℝ≥0 (Fin M))
    (y : EuclideanSpace ℝ (Fin M)) : Fin (Kmax + 1) :=
  match algorithm1SupportedLoads π with
  | [] => ⟨0, Nat.zero_lt_succ Kmax⟩
  | q₀ :: qs =>
    qs.foldl
      (fun best q ↦
        if algorithm1CandidateScore a σ π p y q < algorithm1CandidateScore a σ π p y best
        then q else best)
      q₀

private lemma foldl_argmin_spec {α : Type*} (f : α → ℝ) (init : α) (xs : List α) :
    (xs.foldl (fun best y ↦ if f y < f best then y else best) init ∈ init :: xs) ∧
      ∀ y ∈ init :: xs,
        f (xs.foldl (fun best y ↦ if f y < f best then y else best) init) ≤ f y := by
  induction xs generalizing init with
  | nil =>
    simp
  | cons x xs ih =>
    simp only [List.foldl_cons]
    split_ifs with hlt
    · obtain ⟨hmem, hmin⟩ := ih x
      refine ⟨?_, ?_⟩
      · simp only [List.mem_cons] at hmem ⊢
        rcases hmem with hfold | hmem
        · exact Or.inr (Or.inl hfold)
        · exact Or.inr (Or.inr hmem)
      · intro y hy
        simp only [List.mem_cons] at hy
        rcases hy with rfl | rfl | hy
        · exact le_trans (hmin x List.mem_cons_self) hlt.le
        · exact hmin y List.mem_cons_self
        · exact hmin y (List.mem_cons_of_mem _ hy)
    · obtain ⟨hmem, hmin⟩ := ih init
      refine ⟨?_, ?_⟩
      · simp only [List.mem_cons] at hmem ⊢
        rcases hmem with hfold | hmem
        · exact Or.inl hfold
        · exact Or.inr (Or.inr hmem)
      · intro y hy
        simp only [List.mem_cons] at hy
        rcases hy with rfl | rfl | hy
        · exact hmin y List.mem_cons_self
        · exact le_trans (hmin init List.mem_cons_self) (le_of_not_gt hlt)
        · exact hmin y (List.mem_cons_of_mem _ hy)

/-- Step 3 of Algorithm 1 always selects a load `K̂` with `0 < π.weights K̂` minimizing
`algorithm1CandidateScore` over all supported loads. -/
theorem algorithm1SelectLoad_spec {Kmax M : ℕ} (a σ : ℝ)
    (π : StdSimplex ℝ≥0 (Fin (Kmax + 1))) (p : StdSimplex ℝ≥0 (Fin M))
    (y : EuclideanSpace ℝ (Fin M)) :
    0 < π.weights (algorithm1SelectLoad a σ π p y) ∧
      ∀ q : Fin (Kmax + 1), 0 < π.weights q →
        algorithm1CandidateScore a σ π p y (algorithm1SelectLoad a σ π p y) ≤
          algorithm1CandidateScore a σ π p y q := by
  have hsupp_ne : algorithm1SupportedLoads π ≠ [] := by
    rcases exists_pos_priorWeight π with ⟨q₀, hq₀⟩
    intro hemp
    have hmem : q₀ ∈ algorithm1SupportedLoads π := by
      simp [algorithm1SupportedLoads, hq₀]
    rw [hemp] at hmem
    simp at hmem
  cases hlist : algorithm1SupportedLoads π with
  | nil => exact absurd hlist hsupp_ne
  | cons q₀ qs =>
    simp only [algorithm1SelectLoad, hlist]
    obtain ⟨hmem, hmin⟩ := foldl_argmin_spec (algorithm1CandidateScore a σ π p y) q₀ qs
    rw [← hlist] at hmem hmin
    have hmem_filt :
        (qs.foldl
          (fun best q ↦
            if algorithm1CandidateScore a σ π p y q < algorithm1CandidateScore a σ π p y best
            then q else best) q₀) ∈ algorithm1SupportedLoads π := hmem
    simp only [algorithm1SupportedLoads, List.mem_filter, List.mem_finRange, true_and,
      decide_eq_true_eq] at hmem_filt
    refine ⟨hmem_filt, fun q hq ↦ hmin q ?_⟩
    simp [algorithm1SupportedLoads, hq]

/-- **Algorithm 1 (`algorithm1Decode`, complete joint MAP decoder)**: executes Steps 1–4 and
returns `(K̂, N̂)` where `K̂` minimizes `C_q - log π_q - log(q!)` over `{q | 0 < π.weights q}` and
`N̂ = replayTrace M ((algorithm1Trace a σ p y Kmax).take K̂)`. -/
noncomputable def algorithm1Decode (Kmax : ℕ) {M : ℕ} (a σ : ℝ)
    (π : StdSimplex ℝ≥0 (Fin (Kmax + 1))) (p : StdSimplex ℝ≥0 (Fin M))
    (y : EuclideanSpace ℝ (Fin M)) : Fin (Kmax + 1) × (Fin M → ℕ) :=
  let khat := algorithm1SelectLoad a σ π p y
  (khat, replayTrace M ((algorithm1Trace a σ p y Kmax).take (khat : ℕ)))

theorem algorithm1Decode_snd_eq_counts {Kmax M : ℕ} (hM : 0 < M) (a σ : ℝ)
    (π : StdSimplex ℝ≥0 (Fin (Kmax + 1))) (p : StdSimplex ℝ≥0 (Fin M))
    (y : EuclideanSpace ℝ (Fin M)) :
    (algorithm1Decode Kmax a σ π p y).2 =
      algorithm1Counts a σ p y ((algorithm1Decode Kmax a σ π p y).1 : ℕ) :=
  replayTrace_take_algorithm1Trace_eq_counts hM a σ p y
    (Nat.le_of_lt_succ (algorithm1SelectLoad a σ π p y).isLt)

theorem algorithm1Decode_fst_mem_support {Kmax M : ℕ} (a σ : ℝ)
    (π : StdSimplex ℝ≥0 (Fin (Kmax + 1))) (p : StdSimplex ℝ≥0 (Fin M))
    (y : EuclideanSpace ℝ (Fin M)) :
    0 < π.weights (algorithm1Decode Kmax a σ π p y).1 :=
  (algorithm1SelectLoad_spec a σ π p y).1

theorem totalLoad_algorithm1Decode_snd {Kmax M : ℕ} (hM : 0 < M) (a σ : ℝ)
    (π : StdSimplex ℝ≥0 (Fin (Kmax + 1))) (p : StdSimplex ℝ≥0 (Fin M))
    (y : EuclideanSpace ℝ (Fin M)) :
    totalLoad (algorithm1Decode Kmax a σ π p y).2 =
      ((algorithm1Decode Kmax a σ π p y).1 : ℕ) := by
  rw [algorithm1Decode_snd_eq_counts hM, totalLoad_apply]
  exact (isGreedyPrefixChain_algorithm1Counts hM a σ p y).sum_eq _

/-- **Exact Joint MAP Objective Soundness of Algorithm 1**: for `0 < M`, `σ ≠ 0`, and
`∀ m, 0 < p.weights m`, `algorithm1Decode` returns `(K̂, N̂)` minimizing `negLogPosterior` and
maximizing `jointUnnormPosterior` over ALL count vectors `n : Fin M → ℕ` with `totalLoad n ≤ Kmax`
and `0 < priorWeight π (totalLoad n)`. -/
theorem algorithm1Decode_negLogPosterior_le {Kmax M : ℕ} (hM : 0 < M) {a σ : ℝ} (hσ : σ ≠ 0)
    (π : StdSimplex ℝ≥0 (Fin (Kmax + 1))) {p : StdSimplex ℝ≥0 (Fin M)}
    (hp : ∀ m, 0 < p.weights m) (y : EuclideanSpace ℝ (Fin M))
    {n : Fin M → ℕ} (hn_le : totalLoad n ≤ Kmax)
    (hsupp : 0 < priorWeight π (totalLoad n)) :
    negLogPosterior a σ π p y (algorithm1Decode Kmax a σ π p y).2 ≤
        negLogPosterior a σ π p y n ∧
      jointUnnormPosterior a σ π p y ⟨totalLoad n, Nat.lt_succ_of_le hn_le⟩ n ≤
        jointUnnormPosterior a σ π p y
          (algorithm1Decode Kmax a σ π p y).1 (algorithm1Decode Kmax a σ π p y).2 := by
  have hsnd := algorithm1Decode_snd_eq_counts hM a σ π p y
  dsimp only [algorithm1Decode] at hsnd ⊢
  rw [hsnd]
  obtain ⟨hqhat, hmin_cand⟩ := algorithm1SelectLoad_spec a σ π p y
  have hmin_obj :
      ∀ q : Fin (Kmax + 1), 0 < π.weights q →
        negLogPosterior a σ π p y (algorithm1Counts a σ p y (algorithm1SelectLoad a σ π p y : ℕ)) ≤
          negLogPosterior a σ π p y (algorithm1Counts a σ p y (q : ℕ)) := by
    intro q hq
    rw [← algorithm1CandidateScore_eq_negLogPosterior hM,
      ← algorithm1CandidateScore_eq_negLogPosterior hM]
    exact hmin_cand q hq
  have hthm := theorem1_joint_map_optimal hσ π hp y
    (isGreedyPrefixChain_algorithm1Counts hM a σ p y) hqhat hmin_obj hn_le hsupp
  exact ⟨hthm.2.2.1, hthm.2.2.2⟩

/-- **Exact Joint Posterior Density Soundness of Algorithm 1**: for `0 < M`, `0 < σ`, and
`∀ m, 0 < p.weights m`, `algorithm1Decode` maximizes `jointUnnormPosterior a σ π p y q n` over
ALL `(q, n) : Fin (Kmax + 1) × (Fin M → ℕ)`. -/
theorem algorithm1Decode_jointUnnormPosterior_max {Kmax M : ℕ} (hM : 0 < M)
    {a σ : ℝ} (hσ : 0 < σ)
    (π : StdSimplex ℝ≥0 (Fin (Kmax + 1)))
    {p : StdSimplex ℝ≥0 (Fin M)} (hp : ∀ m, 0 < p.weights m)
    (y : EuclideanSpace ℝ (Fin M)) (q : Fin (Kmax + 1)) (n : Fin M → ℕ) :
    jointUnnormPosterior a σ π p y q n ≤
      jointUnnormPosterior a σ π p y
        (algorithm1Decode Kmax a σ π p y).1 (algorithm1Decode Kmax a σ π p y).2 := by
  have hsnd := algorithm1Decode_snd_eq_counts hM a σ π p y
  dsimp only [algorithm1Decode] at hsnd ⊢
  rw [hsnd]
  obtain ⟨hqhat, hmin_cand⟩ := algorithm1SelectLoad_spec a σ π p y
  have hmin_obj :
      ∀ q' : Fin (Kmax + 1), 0 < π.weights q' →
        negLogPosterior a σ π p y (algorithm1Counts a σ p y (algorithm1SelectLoad a σ π p y : ℕ)) ≤
          negLogPosterior a σ π p y (algorithm1Counts a σ p y (q' : ℕ)) := by
    intro q' hq'
    rw [← algorithm1CandidateScore_eq_negLogPosterior hM,
      ← algorithm1CandidateScore_eq_negLogPosterior hM]
    exact hmin_cand q' hq'
  exact theorem1_joint_posterior_max hσ π hp y
    (isGreedyPrefixChain_algorithm1Counts hM a σ p y) hqhat hmin_obj q n

/-- **Almost-Everywhere Bayes Posterior Optimality of Algorithm 1**: for `0 < M`, `0 < σ`, and
`∀ m, 0 < p.weights m`, `algorithm1Decode Kmax a σ π p y` maximizes the exact Bayes posterior
singleton mass `(((uraObservationKernel Kmax M a σ)†(loadCountPrior π p)) y).real {(q, n)}` over
all `(q, n)` almost everywhere under `uraObservationKernel Kmax M a σ ∘ₘ loadCountPrior π p`. -/
theorem algorithm1Decode_ae_bayes_posterior_max {Kmax M : ℕ} (hM : 0 < M)
    {a σ : ℝ} (hσ : 0 < σ)
    (π : StdSimplex ℝ≥0 (Fin (Kmax + 1)))
    {p : StdSimplex ℝ≥0 (Fin M)} (hp : ∀ m, 0 < p.weights m) :
    ∀ᵐ y ∂(uraObservationKernel Kmax M a σ ∘ₘ loadCountPrior π p),
      ∀ (q : Fin (Kmax + 1)) (n : Fin M → ℕ),
        (((uraObservationKernel Kmax M a σ)†(loadCountPrior π p)) y).real {(q, n)} ≤
          (((uraObservationKernel Kmax M a σ)†(loadCountPrior π p)) y).real
            {algorithm1Decode Kmax a σ π p y} := by
  filter_upwards [theorem1_ae_bayes_posterior_max hM hσ π hp
    (g := algorithm1Counts a σ p)
    (hg := fun y ↦ isGreedyPrefixChain_algorithm1Counts hM a σ p y)
    (qhatOf := fun y ↦ algorithm1SelectLoad a σ π p y)
    (hqhat := fun y ↦ (algorithm1SelectLoad_spec a σ π p y).1)
    (hmin := fun y q hq ↦ by
      rw [← algorithm1CandidateScore_eq_negLogPosterior hM,
        ← algorithm1CandidateScore_eq_negLogPosterior hM]
      exact (algorithm1SelectLoad_spec a σ π p y).2 q hq)] with y hy q n
  have hdec :
      algorithm1Decode Kmax a σ π p y =
        (algorithm1SelectLoad a σ π p y,
          algorithm1Counts a σ p y (algorithm1SelectLoad a σ π p y : ℕ)) :=
    Prod.ext rfl (algorithm1Decode_snd_eq_counts hM a σ π p y)
  rw [hdec]
  exact hy q n

/-- **Algorithm 1 Time Complexity Theorem (`O(M + Kmax log M)` key comparisons)**: the total
number of heap key comparisons performed across Step 1 (`buildBraunHeap`) and all `Kmax`
iterations of Step 2 (`replaceRoot`) is at most `4 * M + 2 * Kmax * Nat.log 2 M`. -/
theorem algorithm1_comparison_bound {M : ℕ} (hM : 0 < M) (Kmax : ℕ) (a σ : ℝ)
    (p : StdSimplex ℝ≥0 (Fin M)) (y : EuclideanSpace ℝ (Fin M)) :
    algorithm1Comparisons a σ p y Kmax ≤ 4 * M + 2 * Kmax * Nat.log 2 M :=
  (algorithm1Inv_all hM a σ p y Kmax).2.2.2.2.2.2.2.2.1

/-- **Algorithm 1 Space Complexity Theorem (`O(M + Kmax)` buffer sizes)**: after `Kmax` steps, the
Braun min-heap has size `M`, the recorded coordinate trace has length `Kmax`, and the cumulative
score buffer has length `Kmax + 1`. -/
theorem algorithm1_buffer_lengths {M : ℕ} (hM : 0 < M) (Kmax : ℕ) (a σ : ℝ)
    (p : StdSimplex ℝ≥0 (Fin M)) (y : EuclideanSpace ℝ (Fin M)) :
    (algorithm1Heap a σ p y Kmax).size = M ∧
      (algorithm1Trace a σ p y Kmax).length = Kmax ∧
      (algorithm1Scores a σ p y Kmax).length = Kmax + 1 :=
  ⟨(algorithm1Inv_all hM a σ p y Kmax).1,
   (algorithm1Inv_all hM a σ p y Kmax).2.2.2.2.2.2.1,
   (algorithm1Inv_all hM a σ p y Kmax).2.2.2.2.2.2.2.1⟩

/-! ### 3. Concrete intended-domain joint non-vacuity witness -/

/-- Nonuniform positive load prior `(1/4, 1/2, 1/4)` on `Fin 3` (`Kmax = 2`). -/
noncomputable def witnessLoadPrior : StdSimplex ℝ≥0 (Fin 3) where
  weights := Finsupp.equivFunOnFinite.symm (![1 / 4, 1 / 2, 1 / 4] : Fin 3 → ℝ≥0)
  nonneg := fun _ ↦ zero_le
  total := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    simp [Fin.sum_univ_three]
    norm_num

/-- Nonuniform positive message prior `(3/4, 1/4)` on `Fin 2` (`M = 2`). -/
noncomputable def witnessMsgPrior : StdSimplex ℝ≥0 (Fin 2) where
  weights := Finsupp.equivFunOnFinite.symm (![3 / 4, 1 / 4] : Fin 2 → ℝ≥0)
  nonneg := fun _ ↦ zero_le
  total := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    simp [Fin.sum_univ_two]
    norm_num

/-- Two-bin received signal `y = (4, 0) : EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def witnessObs : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![4, 0]

private lemma log_eight_thirds_lt_two : Real.log (8 / 3) < 2 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hexp2 : (4 : ℝ) ≤ Real.exp 2 := by
    have hsq : (4 : ℝ) ≤ (Real.exp 1) ^ 2 := by nlinarith
    rwa [← Real.exp_nat_mul, Nat.cast_ofNat, mul_one] at hsq
  linarith

/-- **Intended-Domain Joint Non-Vacuity Witness**: on the two-bin system (`M = 2`, `Kmax = 2`,
`a = 2`, `σ = 1`) with nonuniform positive message prior `p = (3/4, 1/4)`, positive load prior
`π = (1/4, 1/2, 1/4)`, and observation `y = (4, 0)`, all hypotheses of Theorem 1 and Algorithm 1
hold jointly, `algorithm1Decode` decodes the nontrivial collided count vector `(2, ![2, 0])`, and
`![2, 0]` achieves strict global joint MAP optimality over all `n` with `totalLoad n ≤ 2`. -/
theorem witness_joint_nonvacuity :
    (0 : ℕ) < 2 ∧
      (0 : ℝ) < 1 ∧
      (∀ m : Fin 2, 0 < witnessMsgPrior.weights m) ∧
      (∀ q : Fin 3, 0 < witnessLoadPrior.weights q) ∧
      algorithm1Decode 2 2 1 witnessLoadPrior witnessMsgPrior witnessObs = (2, ![2, 0]) ∧
      (∀ n : Fin 2 → ℕ, totalLoad n ≤ 2 →
        negLogPosterior 2 1 witnessLoadPrior witnessMsgPrior witnessObs ![2, 0] ≤
          negLogPosterior 2 1 witnessLoadPrior witnessMsgPrior witnessObs n) ∧
      (∀ (q : Fin 3) (n : Fin 2 → ℕ),
        jointUnnormPosterior 2 1 witnessLoadPrior witnessMsgPrior witnessObs q n ≤
          jointUnnormPosterior 2 1 witnessLoadPrior witnessMsgPrior witnessObs 2 ![2, 0]) := by
  have hp0_nn : witnessMsgPrior.weights 0 = 3 / 4 := by
    simp [witnessMsgPrior]
  have hp1_nn : witnessMsgPrior.weights 1 = 1 / 4 := by
    simp [witnessMsgPrior]
  have hπ0_nn : witnessLoadPrior.weights 0 = 1 / 4 := by
    simp [witnessLoadPrior]
  have hπ1_nn : witnessLoadPrior.weights 1 = 1 / 2 := by
    simp [witnessLoadPrior]
  have hπ2_nn : witnessLoadPrior.weights 2 = 1 / 4 := by
    simp [witnessLoadPrior]
  have hp : ∀ m : Fin 2, 0 < witnessMsgPrior.weights m := by
    intro m
    fin_cases m
    · change 0 < witnessMsgPrior.weights 0
      rw [hp0_nn]; norm_num
    · change 0 < witnessMsgPrior.weights 1
      rw [hp1_nn]; norm_num
  have hπ : ∀ q : Fin 3, 0 < witnessLoadPrior.weights q := by
    intro q
    fin_cases q
    · change 0 < witnessLoadPrior.weights 0
      rw [hπ0_nn]; norm_num
    · change 0 < witnessLoadPrior.weights 1
      rw [hπ1_nn]; norm_num
    · change 0 < witnessLoadPrior.weights 2
      rw [hπ2_nn]; norm_num
  have hy0 : witnessObs 0 = 4 := rfl
  have hy1 : witnessObs 1 = 0 := rfl
  have hp0 : (witnessMsgPrior.weights 0 : ℝ) = 3 / 4 := by rw [hp0_nn]; norm_num
  have hp1 : (witnessMsgPrior.weights 1 : ℝ) = 1 / 4 := by rw [hp1_nn]; norm_num
  have hπ0 : (witnessLoadPrior.weights 0 : ℝ) = 1 / 4 := by rw [hπ0_nn]; norm_num
  have hπ1 : (witnessLoadPrior.weights 1 : ℝ) = 1 / 2 := by rw [hπ1_nn]; norm_num
  have hπ2 : (witnessLoadPrior.weights 2 : ℝ) = 1 / 4 := by rw [hπ2_nn]; norm_num
  have hlog_div2 : Real.log (8 / 3) = Real.log 8 - Real.log 3 :=
    Real.log_div (by norm_num) (by norm_num)
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    have h : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
    rw [h, Real.log_pow]; norm_num
  have hlog8 : Real.log 8 = 3 * Real.log 2 := by
    have h : (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
    rw [h, Real.log_pow]; norm_num
  have hlog_34 : Real.log (3 / 4) = Real.log 3 - 2 * Real.log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num), hlog4]
  have hlog_14 : Real.log (1 / 4) = -(2 * Real.log 2) := by
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_one, hlog4]; ring
  have hlog_12 : Real.log (1 / 2) = -Real.log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_one, zero_sub]
  have hlog2_nonneg : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hinc00 :
      binIncrement 2 1 witnessMsgPrior witnessObs 0 0 = -6 - Real.log 3 + 2 * Real.log 2 := by
    rw [binIncrement_apply, hy0, hp0, hlog_34]
    norm_num
    ring
  have hinc01 :
      binIncrement 2 1 witnessMsgPrior witnessObs 0 1 = -2 - Real.log 3 + 3 * Real.log 2 := by
    rw [binIncrement_apply, hy0, hp0, hlog_34]
    norm_num
    ring
  have hinc10 : binIncrement 2 1 witnessMsgPrior witnessObs 1 0 = 2 + 2 * Real.log 2 := by
    rw [binIncrement_apply, hy1, hp1, hlog_14]
    norm_num
  have hstep1_lt : binIncrement 2 1 witnessMsgPrior witnessObs 0 0 <
      binIncrement 2 1 witnessMsgPrior witnessObs 1 0 := by
    linarith
  have hstep2_lt : binIncrement 2 1 witnessMsgPrior witnessObs 0 1 <
      binIncrement 2 1 witnessMsgPrior witnessObs 1 0 := by
    have h83 := log_eight_thirds_lt_two
    rw [hlog_div2, hlog8] at h83
    linarith
  have hchain := (Optimization.isGreedyPrefixChain_iff _ _).mp
    (isGreedyPrefixChain_algorithm1Counts (by decide : 0 < 2) 2 1 witnessMsgPrior witnessObs)
  have hcounts1 : algorithm1Counts 2 1 witnessMsgPrior witnessObs 1 = ![1, 0] := by
    rcases hchain.2 0 with ⟨m₁, hm₁_greedy, hm₁_step⟩
    rw [algorithm1Counts_zero] at hm₁_greedy hm₁_step
    rw [isGreedyStep_binCost_iff] at hm₁_greedy
    fin_cases m₁
    · rw [hm₁_step]
      ext i; fin_cases i <;> simp
    · have hle := hm₁_greedy 0
      change binIncrement 2 1 witnessMsgPrior witnessObs 1 0 ≤
        binIncrement 2 1 witnessMsgPrior witnessObs 0 0 at hle
      linarith
  have hcounts2 : algorithm1Counts 2 1 witnessMsgPrior witnessObs 2 = ![2, 0] := by
    rcases hchain.2 1 with ⟨m₂, hm₂_greedy, hm₂_step⟩
    rw [hcounts1] at hm₂_greedy hm₂_step
    rw [isGreedyStep_binCost_iff] at hm₂_greedy
    fin_cases m₂
    · rw [hm₂_step]
      ext i; fin_cases i <;> simp
    · have hle := hm₂_greedy 0
      change binIncrement 2 1 witnessMsgPrior witnessObs 1 0 ≤
        binIncrement 2 1 witnessMsgPrior witnessObs 0 1 at hle
      linarith
  have hpw0 : priorWeight witnessLoadPrior 0 = 1 / 4 :=
    (priorWeight_coe witnessLoadPrior (0 : Fin 3)).trans hπ0
  have hpw1 : priorWeight witnessLoadPrior 1 = 1 / 2 :=
    (priorWeight_coe witnessLoadPrior (1 : Fin 3)).trans hπ1
  have hpw2 : priorWeight witnessLoadPrior 2 = 1 / 4 :=
    (priorWeight_coe witnessLoadPrior (2 : Fin 3)).trans hπ2
  have hJ0 :
      negLogPosterior 2 1 witnessLoadPrior witnessMsgPrior witnessObs
        (algorithm1Counts 2 1 witnessMsgPrior witnessObs 0) = 8 + 2 * Real.log 2 := by
    rw [algorithm1Counts_zero, negLogPosterior_def]
    dsimp only
    rw [totalLoad_zero, hpw0]
    simp [Fin.sum_univ_two, hy0, hy1, hlog4]
    ring
  have hJ1 :
      negLogPosterior 2 1 witnessLoadPrior witnessMsgPrior witnessObs
        (algorithm1Counts 2 1 witnessMsgPrior witnessObs 1) = 2 - Real.log 3 + 3 * Real.log 2 := by
    rw [hcounts1, negLogPosterior_def]
    dsimp only
    have hload : totalLoad (![1, 0] : Fin 2 → ℕ) = 1 := by
      simp [totalLoad_apply, Fin.sum_univ_two]
    rw [hload, hpw1]
    simp [Fin.sum_univ_two, hy0, hy1, hp0, hp1, hlog_34]
    ring
  have hJ2 :
      negLogPosterior 2 1 witnessLoadPrior witnessMsgPrior witnessObs
        (algorithm1Counts 2 1 witnessMsgPrior witnessObs 2) = 6 * Real.log 2 - 2 * Real.log 3 := by
    rw [hcounts2, negLogPosterior_def]
    dsimp only
    have hload : totalLoad (![2, 0] : Fin 2 → ℕ) = 2 := by
      simp [totalLoad_apply, Fin.sum_univ_two]
    rw [hload, hpw2]
    simp [Fin.sum_univ_two, hy0, hy1, hp0, hp1, hlog_34, hlog4]
    ring
  have hJ1_lt_J0 :
      negLogPosterior 2 1 witnessLoadPrior witnessMsgPrior witnessObs
        (algorithm1Counts 2 1 witnessMsgPrior witnessObs 1) <
      negLogPosterior 2 1 witnessLoadPrior witnessMsgPrior witnessObs
        (algorithm1Counts 2 1 witnessMsgPrior witnessObs 0) := by
    have hlog2_lt : Real.log 2 < 2 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hexp2 : (4 : ℝ) ≤ Real.exp 2 := by
        have hsq : (4 : ℝ) ≤ (Real.exp 1) ^ 2 := by nlinarith
        rwa [← Real.exp_nat_mul, Nat.cast_ofNat, mul_one] at hsq
      linarith
    linarith
  have hJ2_lt_J1 :
      negLogPosterior 2 1 witnessLoadPrior witnessMsgPrior witnessObs
        (algorithm1Counts 2 1 witnessMsgPrior witnessObs 2) <
      negLogPosterior 2 1 witnessLoadPrior witnessMsgPrior witnessObs
        (algorithm1Counts 2 1 witnessMsgPrior witnessObs 1) := by
    have h83 := log_eight_thirds_lt_two
    rw [hlog_div2, hlog8] at h83
    linarith
  have hsel : algorithm1SelectLoad 2 1 witnessLoadPrior witnessMsgPrior witnessObs = 2 := by
    have hsupp_eq : algorithm1SupportedLoads witnessLoadPrior = [0, 1, 2] := by
      simp [algorithm1SupportedLoads, List.finRange_succ, hπ0_nn, hπ1_nn, hπ2_nn]
    have hc0 : algorithm1CandidateScore 2 1 witnessLoadPrior witnessMsgPrior witnessObs 0 =
        negLogPosterior 2 1 witnessLoadPrior witnessMsgPrior witnessObs
          (algorithm1Counts 2 1 witnessMsgPrior witnessObs 0) :=
      algorithm1CandidateScore_eq_negLogPosterior (by decide) 2 1 _ _ _ 0
    have hc1 : algorithm1CandidateScore 2 1 witnessLoadPrior witnessMsgPrior witnessObs 1 =
        negLogPosterior 2 1 witnessLoadPrior witnessMsgPrior witnessObs
          (algorithm1Counts 2 1 witnessMsgPrior witnessObs 1) :=
      algorithm1CandidateScore_eq_negLogPosterior (by decide) 2 1 _ _ _ 1
    have hc2 : algorithm1CandidateScore 2 1 witnessLoadPrior witnessMsgPrior witnessObs 2 =
        negLogPosterior 2 1 witnessLoadPrior witnessMsgPrior witnessObs
          (algorithm1Counts 2 1 witnessMsgPrior witnessObs 2) :=
      algorithm1CandidateScore_eq_negLogPosterior (by decide) 2 1 _ _ _ 2
    simp only [algorithm1SelectLoad, hsupp_eq, List.foldl_cons, List.foldl_nil]
    rw [hc0, hc1, ite_eq_left_iff.mpr (fun h ↦ absurd hJ1_lt_J0 h)]
    rw [hc1, hc2, ite_eq_left_iff.mpr (fun h ↦ absurd hJ2_lt_J1 h)]
  have hdec :
      algorithm1Decode 2 2 1 witnessLoadPrior witnessMsgPrior witnessObs = (2, ![2, 0]) :=
    Prod.ext hsel ((algorithm1Decode_snd_eq_counts (by decide : 0 < 2) 2 1
      witnessLoadPrior witnessMsgPrior witnessObs).trans (by
        dsimp only [algorithm1Decode]
        rw [hsel]
        exact hcounts2))
  refine ⟨by decide, by norm_num, hp, hπ, hdec, ?_, ?_⟩
  · intro n hn
    have hopt := (algorithm1Decode_negLogPosterior_le (a := 2) (by decide : 0 < 2)
      (by norm_num : (1 : ℝ) ≠ 0) witnessLoadPrior hp witnessObs hn (by
        let q : Fin 3 := ⟨totalLoad n, Nat.lt_succ_of_le hn⟩
        have hq :
            priorWeight witnessLoadPrior (totalLoad n) = (witnessLoadPrior.weights q : ℝ) :=
          priorWeight_coe witnessLoadPrior q
        rw [hq]
        exact NNReal.coe_pos.mpr (hπ q))).1
    rw [hdec] at hopt
    exact hopt
  · intro q n
    have hopt := algorithm1Decode_jointUnnormPosterior_max (a := 2) (by decide : 0 < 2)
      (by norm_num : (0 : ℝ) < 1) witnessLoadPrior hp witnessObs q n
    rw [hdec] at hopt
    exact hopt

end Papers.arxiv_2610_20389
