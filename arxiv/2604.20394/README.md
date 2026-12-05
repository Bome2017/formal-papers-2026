# Nearly Optimal Bounds for Computing Decision Tree Splits in Data Streams

Complete, unconditional Lean 4 (`v4.36.0`) formalization of:

> Hoang Ta and Hoa T. Vu, *Nearly Optimal Bounds for Computing Decision Tree Splits in Data Streams*, `arXiv:2604.20394` (2026).

All 20 compiled claims (6 theorems, 9 lemmas, and 5 intermediate claims) from `main.tex` are formalized and proved completely without `sorry`, `admit`, or custom axioms, strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Nearly Optimal Bounds for Computing Decision Tree Splits in Data Streams*
- **Author(s)**: Hoang Ta, Hoa T. Vu
- **Copyright**: Copyright © 2026 Hoang Ta, Hoa T. Vu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.20394 (`arXiv:2604.20394`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All paper declarations live inside `namespace Papers.arxiv_2604_20394` and are re-exported from [Papers/arxiv_2604_20394.lean](Papers/arxiv_2604_20394/):

- `Papers.arxiv_2604_20394.Defs` ([Defs.lean](Papers/arxiv_2604_20394/Defs.lean)): Canonical representations (`Fin N` for `[N]`, `Fin (N + 1)` for splits `{0, …, N}`, `Fin (M + 1)` and `Set.Icc (0 : ℝ) M` for regression labels, `ℤˣ` for binary labels `{-1, +1}`), regression MSE / misclassification / Gini objectives, Lemmas `lem:mean-min`, `lem:add-block`, `lem:split-shift`, `lem:gini-shift`, and the `L_Gini = 2 L_MSE` re-encoding identity.
- `Papers.arxiv_2604_20394.DyadicCountMin` ([DyadicCountMin.lean](Papers/arxiv_2604_20394/DyadicCountMin.lean)): Dyadic-interval Count-Min range sketch (`thm:cms-range`, Cormode–Muthukrishnan 2005) and three-moment simultaneous range estimator (`lem:cms-moments-independent`), built directly on `CslibFrontier.DataStructure.CountMin`.
- `Papers.arxiv_2604_20394.Reservoir` ([Reservoir.lean](Papers/arxiv_2604_20394/Reservoir.lean)): One-pass Vitter Algorithm R reservoir sampling with exact uniformity over all `C(m, K)` `K`-element subsets, heavy-interval hitting (`lem:heavy-hit`), candidate split quality (`lem:candidate-quality`), and `SpaceLE` memory bound.
- `Papers.arxiv_2604_20394.Algorithms` ([Algorithms.lean](Papers/arxiv_2604_20394/Algorithms.lean)): Regularized Count-Min SSE/loss estimation (`lem:loss-approximation`), tuned one-pass `Õ(M² / ε)`-space regression split algorithm (`thm:one-pass-regression`), and one-pass `Õ(1 / ε)`-space Gini impurity split algorithm (`thm:one-pass-gini`).
- `Papers.arxiv_2604_20394.IndexLowerBound` ([IndexLowerBound.lean](Papers/arxiv_2604_20394/IndexLowerBound.lean)): Ablayev's one-way randomized communication lower bound for `INDEX` (`lem:index`: `(1 - h₂(δ)) n ≤ s`, giving `n ≤ 15 s` at `δ = 1 / 3`) via Yao's minimax averaging and Fano's inequality (`CslibFrontier.Probability.Entropy.Fano`), together with the streaming-to-`INDEX` space reduction.
- `Papers.arxiv_2604_20394.LowerBounds` ([LowerBounds.lean](Papers/arxiv_2604_20394/LowerBounds.lean)): One-pass randomized streaming space lower bounds for regression (`Ω(M² / ε)`, `thm:lb-regression` and Claims 1–2), misclassification (`Ω(1 / ε)`, `thm:lb-misclassification` and Claims 3–5), and Gini impurity (`Ω(1 / ε)`, `thm:lb-gini`).
- `Papers.arxiv_2604_20394.Witnesses` ([Witnesses.lean](Papers/arxiv_2604_20394/Witnesses.lean)): Unconditional non-degenerate joint-hypothesis witnesses (`nonvacuity_lb_regression`, `nonvacuity_lb_misclassification`, `nonvacuity_gini_upper_and_lower`, `nonvacuity_regression_upper_and_lower`) inhabiting all upper- and lower-bound hypotheses on concrete finite-space streaming algorithms.

## Statement Correspondence

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2604_20394` | Module |
| :--- | :--- | :--- |
| Theorem `thm:one-pass-regression` (L305–308) | `one_pass_regression_algorithm`, `tunedRegressionRandom_solves_and_space`, `regressionSplitBits_tuned_le` | `Algorithms.lean` |
| Theorem `thm:cms-range` (L354–368) | `dyadicCountMin_errorProb_le`, `dyadicCountMin_spaceLE`, `dyadicCountMinUpdateOps` | `DyadicCountMin.lean` |
| Lemma `lem:cms-moments-independent` (L406–420) | `threeMomentSketch_errorProb_le`, `threeMomentSketch_spaceLE` | `DyadicCountMin.lean` |
| Lemma `lem:loss-approximation` (L433–439) | `abs_estSSE_sub_le`, `abs_estRegressionLoss_sub_le` | `Algorithms.lean` |
| Lemma `lem:split-shift` (L491–497) | `abs_regressionLoss_sub_le` | `Defs.lean` |
| Lemma `lem:heavy-hit` (L505–509) | `reservoir_heavyHit_errorProb_le`, `reservoir_heavyHit_errorProb_le_inv_sq` | `Reservoir.lean` |
| Lemma `lem:candidate-quality` (L512–518) | `exists_candidate_loss_le_of_heavyHit`, `reservoir_candidateQuality_errorProb_le` | `Reservoir.lean` |
| Lemma `lem:gini-shift` (L589–594) | `abs_giniLoss_sub_le` | `Defs.lean` |
| Theorem `thm:one-pass-gini` (L602–604) | `one_pass_gini_algorithm`, `regressionSplitBits_gini_le` | `Algorithms.lean` |
| Lemma `lem:index` (L631–636) | `index_oneWay_lower_bound`, `index_oneWay_lower_bound_two_thirds` | `IndexLowerBound.lean` |
| Lemma `lem:mean-min` (L653–663) | `sum_sq_sub_eq_add_mul_sq`, `sum_sq_sub_mean_le` | `Defs.lean` |
| Lemma `lem:add-block` (L668–676) | `sse_add_uniform_block` | `Defs.lean` |
| Theorem `thm:lb-regression` (L698–708) | `lb_regression`, `lb_regression_nat` | `LowerBounds.lean` |
| Claim 1, Section 3.1 (L804–809) | `reg_far_splits_ge` | `LowerBounds.lean` |
| Claim 2, Section 3.1 (L836–838) | `reg_middle_splits_le`, `reg_opt_eq_min_middle`, `reg_gap_and_reveal` | `LowerBounds.lean` |
| Theorem `thm:lb-misclassification` (L991–999) | `lb_misclassification` | `LowerBounds.lean` |
| Claim `claim:far-splits-classification` (L1063–1065) | `cls_far_splits_ge` | `LowerBounds.lean` |
| Claim `claim:middle-splits-classification` (L1081–1088) | `cls_middle_splits_le`, `cls_opt_eq_min_middle` | `LowerBounds.lean` |
| Claim `claim:gap-classification` (L1113–1115) | `cls_gap_and_reveal` | `LowerBounds.lean` |
| Theorem `thm:lb-gini` (L1153–1161) | `lb_gini` | `LowerBounds.lean` |

## Upstream Libraries Reused

- **`CslibFrontier.Computability.Streaming.Basic`**: `Cslib.Streaming.Algorithm`, `Randomized`, `SpaceLE`, `Solves`, `errorProb`, `Algorithm.reduce`, `Randomized.errorProb_map_uniformOfFintype`, `Randomized.errorProb_map_reduce_le`, `Randomized.SpaceLE.map_reduce`.
- **`CslibFrontier.Computability.Streaming.Communication`**: `Cslib.Communication.Protocol` embedding (`OneWayProtocol.toProtocol`).
- **`CslibFrontier.DataStructure.CountMin.{Basic, LinearHash, Probability}`**: `CountMin.Table`, `update`, `run`, `estimate`, `frequency`, `mass`, `indexedHash`, `isTwoUniversal_indexedHash`, `dens_estimate_error_le_inv_two_pow`.
- **`CslibFrontier.Probability.{Entropy, Entropy.Fano, PMF.Event, PMF.Uniform}`**: `entropy`, `conditionalEntropy`, `entropy_uniform`, `entropy_le_log_card`, `conditionalEntropy_map_fst_ge`, `conditionalEntropy_map_le_binEntropy_add_mul_logb` (Fano's inequality).
- **`Mathlib`**: `Real.binEntropy`, `Real.strictConcave_binEntropy`, `ℤˣ` (`Int.units_eq_one_or`), `Nat.clog`, `Nat.floor`, `Nat.choose`.
