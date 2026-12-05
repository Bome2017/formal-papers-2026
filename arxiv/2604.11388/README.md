# Min-Sum Set Cover on Parallel Machines (`arXiv:2604.11388`)

This directory contains a complete Lean 4 formalization of Michał Szyfelbein,
*Min-Sum Set Cover on Parallel Machines* (`arXiv:2604.11388`). Every compiled claim in
`main.tex` (all 19 theorems, propositions, lemmas, and corollaries,
including Appendix A) is formalized and proved unconditionally under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero megatheorem axioms.

## Source & Attribution

- **Title**: *Min-Sum Set Cover on Parallel Machines*
- **Author(s)**: Michał Szyfelbein
- **Copyright**: Copyright © 2026 Michał Szyfelbein (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.11388 (`arXiv:2604.11388`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Architecture

All declarations live in `namespace Papers.arxiv_2604_11388` and are re-exported by the umbrella
module [`Papers/arxiv_2604_11388.lean`](Papers/arxiv_2604_11388/).

| Module | Contents |
| :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2604_11388/Defs.lean) | Core structures and definitions (`PMSSCInstance`, `Assignment`, `Schedule`, `PMCInstance`, `PMCLPSol`, covering times, densities, costs, and semantic API). |
| [`Chernoff.lean`](Papers/arxiv_2604_11388/Chernoff.lean) | Weighted Chernoff bounds (Theorem 2.1 / Appendix A) and `(1, 0)`-self-bounding concentration via entropy tensorization. |
| [`PMSSCScheme.lean`](Papers/arxiv_2604_11388/PMSSCScheme.lean) | General `4/α`-approximation scheme for `PMSSC` from an `α`-approximate `PDS` oracle (Theorem 3.1 and Lemma 3.2). |
| [`PMC.lean`](Papers/arxiv_2604_11388/PMC.lean) | `PMC` LP relaxation, independent rounding, Lemmas 5.1–5.5, and polynomial-time bicriteria rounding. |
| [`PMCRepair.lean`](Papers/arxiv_2604_11388/PMCRepair.lean) | Decoupled heavy-light hybrid LP and truncated rounding proving both FPT and polynomial-time regimes of Proposition 4.2. |
| [`PMCCounterexamples.lean`](Papers/arxiv_2604_11388/PMCCounterexamples.lean) | Compiling counterexamples documenting three intermediate proof subtleties in Section 5. |
| [`PDS.lean`](Papers/arxiv_2604_11388/PDS.lean) | Budgeted max coverage (Khuller–Moss–Naor), Graham list-scheduling load balancing, unit-cost `PDS`, and identical-machine `PDS` (Theorem 4.1). |
| [`PDSRelated.lean`](Papers/arxiv_2604_11388/PDSRelated.lean) | Related-machine `PDS` (Lemmas 4.3–4.5), unrelated-machine `PDS` (Theorem 4.6), Proposition 3.3, and Corollary 3.4. |
| [`Precedence.lean`](Papers/arxiv_2604_11388/Precedence.lean) | Precedence-constrained `PCDST` `1 / k^(2/3)`-approximation (Theorem 6.1) and two Section 6 counterexamples. |
| [`PrecedencePMSSC.lean`](Papers/arxiv_2604_11388/PrecedencePMSSC.lean) | Precedence-constrained unit-cost `PMSSC` `4 k^(2/3)`-approximation (Corollary 6.2). |
| [`Witnesses.lean`](Papers/arxiv_2604_11388/Witnesses.lean) | Unconditional non-degenerate joint-hypothesis witnesses across all four `PMSSC` regimes, `PMC`, and precedence-constrained scheduling. |

## Main Results

Every compiled theorem, proposition, lemma, and corollary in `main.tex`
maps 1-to-1 to declarations in `Papers.arxiv_2604_11388`:

| Source Item (`main.tex`) | Lean Declaration(s) | Module |
| :--- | :--- | :--- |
| Theorem 2.1 (`main.tex:169-176`) & Appendix A (`main.tex:434-494`) — Weighted Chernoff bound | `weighted_chernoff_bound`, `weighted_chernoff_upper`, `weighted_chernoff_lower`, `pmf_weighted_chernoff_upper_of_le` | `Chernoff.lean` |
| Theorem 3.1 (`main.tex:185-187`) — `4/α`-approximation for `PMSSC` from `α`-approx `PDS` | `theorem_pmssc_approx` | `PMSSCScheme.lean` |
| Lemma 3.2 (`main.tex:200-202`) — Prefix coverage at height `h_i` is `≤ |R_i|/2` | `pds_prefix_floor_coverage_le_half`, `pds_prefix_lt_coverage_le_half` | `PMSSCScheme.lean` |
| Proposition 3.3 (`main.tex:216-224`) — `PDS` approximation across all four regimes | `proposition_pds_approx`, `pdsOracle_{unit_cost,identical,related,unrelated}` | `PDSRelated.lean` |
| Corollary 3.4 (`main.tex:227-235`) — `PMSSC` approximation across all four regimes | `corollary_pmssc_approx`, `corollary_pmssc_{unit_cost,identical,related,unrelated}`, `four_mul_exp_div_lt`, `eight_mul_exp_div_lt`, `pmssc_unrelated_ratio_bigO` | `PDSRelated.lean` |
| Theorem 4.1 (`main.tex:244-246`) & unit-cost remark (`main.tex:250-252`) — Identical & unit-cost `PDS` | `theorem_pds_identical_approx`, `pds_unit_cost_approx` | `PDS.lean` |
| Proposition 4.2 (`main.tex:256-258`) — Bicriteria `PMC` (polynomial-time & FPT) | `proposition_pmc_approx_poly`, `proposition_pmc_approx_fpt` | `PMCRepair.lean` |
| Lemma 4.3 (`main.tex:265-267`) — Related-machine `PDS` | `lemma_pds_related_approx` | `PDSRelated.lean` |
| Lemma 4.4 (`main.tex:270-272`) — Discarding slow machines | `lemma_discard_slow_machines` | `PDSRelated.lean` |
| Lemma 4.5 (`main.tex:278-280`) — Rounding machine speeds to powers of `1 + κ` | `lemma_round_speeds` | `PDSRelated.lean` |
| Theorem 4.6 (`main.tex:296-298`) — Unrelated-machine `PDS` | `theorem_pds_unrelated_approx`, `pdsUnrelatedRatio_omega` | `PDSRelated.lean` |
| Lemma 5.1 (`main.tex:332-334`) — `PMC` budget violation under `δ = 4 ln m / ln ln m` | `lemma_pmc_budget_log` | `PMC.lean` |
| Lemma 5.2 (`main.tex:345-347`) — `PMC` budget violation under `δ = μ` | `lemma_pmc_budget_mu` | `PMC.lean` |
| Lemma 5.3 (`main.tex:351-353`) — FPT repetition count `R` | `lemma_pmc_fpt_rounds` | `PMC.lean` |
| Lemma 5.4 (`main.tex:357-359`) — Expected coverage `≥ (1 - 1/e) · OPT` | `lemma_pmc_expected_coverage` | `PMC.lean` |
| Lemma 5.5 (`main.tex:371-373`) — Coverage concentration | `lemma_pmc_coverage_concentration` | `PMC.lean` |
| Theorem 6.1 (`main.tex:395-397`) — `1 / k^(2/3)`-approximation for `PCDST` | `theorem_pcdst_approx` | `Precedence.lean` |
| Corollary 6.2 (`main.tex:418-420`) — `4 k^(2/3)`-approximation for precedence-constrained `PMSSC` | `corollary_prec_pmssc_approx` | `PrecedencePMSSC.lean` |

Non-degenerate joint-hypothesis witnesses inhabiting all headline theorems on `m = 2` machines,
`|U| = 3` elements, and `|S| = 3` overlapping sets are provided in `Witnesses.lean`
(`nonvacuity_pmssc_all_regimes`, `nonvacuity_pmc_approx`, `nonvacuity_precedence_approx`).

## Upstream Libraries

This formalization builds on `Mathlib` and reuses the following `CslibFrontier` modules directly:

- `CslibFrontier.Probability.Chernoff`, `CslibFrontier.Probability.Product`, and
  `CslibFrontier.Probability.PMF.{Event,ToReal}` (independent product `PMF`s, event probabilities,
  and base Chernoff tail inequalities).
- `CslibFrontier.Algorithms.Lean.Submodular.{Basic,Greedy}` (monotone submodular weighted coverage
  and greedy `(1 - 1/e)` approximation).
- `CslibFrontier.Algorithms.Lean.Scheduling.IdenticalMachines` (`listSchedule`,
  `isListSchedule_listSchedule`, `IsListSchedule.completion_le`, `load_le_of_forall_completion_le`).
- `CslibFrontier.Algorithms.Lean.Scheduling.Precedence` (`IsFeasible`, `IsGreedy`, `makespan`,
  `exists_isGreedy`, `IsGreedy.exists_chain`, `IsFeasible.sum_le_mul_makespan`,
  `IsFeasible.sum_chain_le_makespan`).

## Formalization Notes

Every headline statement of `arXiv:2604.11388` holds as formalized above. During formalization we
identified five intermediate steps in the paper's proofs that do not hold literally as written; for
each we include a compiling counterexample theorem proved under standard Lean axioms together with
a sharp repair establishing the corresponding theorem in full generality.

1. **LP preprocessing before weighted Chernoff (`main.tex:308, 338`, `arXiv:2604.11388`)**:
   Before the LP (`main.tex:308`), the paper only normalizes total machine cost to
   `∑_S c(S, j) ≤ 1` (with `B_j ≤ 1`) and omits preprocessing `c(S, j) > B_j` (setting
   `x_{S, j} = 0` whenever `c(S, j) > B_j`) altogether, while the proof of Lemma 5.1
   (`main.tex:338`) normalizes weights to `[0, 1]` without dividing by `B_j` and asserts
   `f(δ)^{B_j} ≤ f(δ)` from `B_j ≤ 1`.
   Theorem `Papers.arxiv_2604_11388.counterexample_unpreprocessed_chernoff` (`PMCCounterexamples.lean`)
   constructs a 1-machine unpreprocessed LP solution with `∑_S c(S, 0) ≤ 1` and `B_0 = 1/4 < c(S, 0) = 1`
   where both `f(δ)^{B_0} ≤ f(δ)` and `Pr[C_0 ≥ (1 + δ) B_0] ≤ f(δ)` fail. In `PMC.lean`,
   `PMCLPSol.IsPreprocessed` enforces `c(S, j) > B_j → x_{S, j} = 0` explicitly (preserved by every
   integral feasible assignment in `pmcLP_of_feasible_isPreprocessed`), normalizing weights by `B_j`
   and validating Lemmas 5.1–5.5.

2. **Correlated element-coverage concentration (`main.tex:378`, `arXiv:2604.11388`)**:
   The proof of Lemma 5.5 (`main.tex:374-383`) applies the independent Chernoff bound to the
   indicator variables `Z_e` of element coverage, which are positively correlated when elements
   co-occur in the same set. Theorem `Papers.arxiv_2604_11388.counterexample_lemma55_intermediate`
   (`PMCCounterexamples.lean`) exhibits a valid preprocessed `PMC` instance where the claimed
   independent-indicator lower tail bound fails (`P[|cov(C)| < (1 - ε) E[|cov(C)|]] > exp(-ε² E/2)`).
   In `Chernoff.lean` and `PMC.lean`, we prove `lemma_pmc_coverage_concentration` via Boucheron–Lugosi–Massart
   `(1, 0)`-self-bounding concentration (`IsSelfBounding.pi_le_one_sub_mul`), obtaining the sharp
   bound `exp(-ε² μ / 2)` for the coverage function directly without independence of `Z_e`.

3. **Naive independent LP rounding in the FPT `PMC` regime (`main.tex:256-258, 323-350`, `arXiv:2604.11388`)**:
   Section 5's algorithm takes an arbitrary optimal solution of the `PMC` LP relaxation and rounds
   each `(S, j)` independently, repeating `R` times to obtain both `C_j ≤ (1 + μ) B_j` and coverage
   `≥ (1 - ε)(1 - 1/e) OPT`. Theorem `Papers.arxiv_2604_11388.counterexample_naive_lp_rounding_fpt`
   (`PMCCounterexamples.lean`) constructs a 1-machine (`m = 1`, `|U| = 24`, `|S| = 3`, `B_0 = 20`,
   `pmcOpt = 20`) instance with `ε = 1/100` and `μ = 1/20` (`c(S_0) = 20, |S_0| = 20`;
   `c(S_1) = c(S_2) = 11, |S_1| = |S_2| = 12` disjoint) on which, for *every* optimal `PMCLPSol`,
   the event `IsFeasiblePMC inst (1 + 1/20) F ∧ |cov(F)| ≥ (1 - 1/100)(1 - 1/e) · 20` has
   probability `0` under independent rounding (every optimal LP solution assigns `x_{S_0, 0} = 0`,
   picking both `S_1, S_2` has cost `22 > 21 = (1 + 1/20) B_0`, and picking at most one covers at
   most `12 < 0.99 (1 - 1/e) · 20`). In `PMCRepair.lean`, we repair the proof of
   Proposition 4.2(b) (`proposition_pmc_approx_fpt`) using a decoupled heavy-light hybrid LP
   (`HeavyLightLPSol`, enumerating `O(1 / (ε μ))`-sized heavy bundles per machine and rounding light
   sets of cost `≤ θ B_j` with truncation), establishing the exact claimed `((1 - ε)(1 - 1/e), 1 + μ)`
   bicriteria guarantee for all `m ≥ 1`, `ε ∈ (0, 1)`, and `μ > 0`.

4. **Greedy DAG list scheduling of `P(S)` need not minimize makespan (`main.tex:399`, `arXiv:2604.11388`)**:
   The proof of Theorem 6.1 (`main.tex:399`) asserts that greedily scheduling the predecessor closure
   `P(S)` on `m` machines minimizes its makespan. Theorem
   `Papers.arxiv_2604_11388.counterexample_greedy_dag_not_optimal` (`Precedence.lean`) exhibits a
   6-job DAG (`m = 2`) where a valid greedy list schedule achieves makespan `5` while an optimal
   schedule achieves makespan `4`.

5. **Layer-by-layer makespan bound `h* · k / m` (`main.tex:407`, `arXiv:2604.11388`)**:
   The proof of Theorem 6.1 (`main.tex:407`) bounds the greedy makespan of the heavy-predecessor
   sub-DAG by `h* · k / m`. Theorem `Papers.arxiv_2604_11388.counterexample_layer_bound`
   (`Precedence.lean`) exhibits an instance with `m = 2`, `k = 3`, and `h* = 1` where every feasible
   schedule has makespan `≥ 2 > 3/2 = h* · k / m`. In `Precedence.lean` (`theorem_pcdst_approx`),
   we repair both Section 6 steps using Graham's chain decomposition (`IsGreedy.exists_chain`) and the
   exact layer inequality `m' · makespan ≤ k + h* · (m' - 1)` (with `m' = min m k`), recovering the
   exact `1 / k^(2/3)` approximation ratio of Theorem 6.1 and Corollary 6.2 (`PrecedencePMSSC.lean`)
   for all `m ≥ 1` and `k ≥ 1`.

**Minor constant and notation adjustments in the informal text**:
In a few places the informal text contains small algebraic slips that do not affect the theorem
statements once aligned with the paper's own main bounds: the abstract (`main.tex:110`) writes
`8e / (e + 1)` where `main.tex:131, 231-232` give the intended `8e / (e - 1) < 12.66`; the
preliminaries (`main.tex:158`) write `c(S, j) = f(j) · c(S)` while Section 4.2 (`main.tex:270-283`)
treats `f(j)` as machine speed (`c(S, j) = c(S) / speed(j)`); Lemma 4.4 (`main.tex:270-275`) uses
`κ < m` (satisfied automatically in Lemma 4.3 since `κ < 1 ≤ m`); `main.tex:248, 261` invert the
rescaling constant `δ = ε (e - 1) / (2e)`; `main.tex:251` states `⌊B / m⌋` instead of `B` per
machine for unit costs; `main.tex:285` guesses `B* ≤ B ≤ 2 B*` where `B* ≤ B ≤ (1 + κ) B*` is needed;
`main.tex:323, 352, 384` write `2 - 2/e` instead of `2 / (1 - 1/e)` in the repetition count `R`;
and `main.tex:341` reverses the direction of an intermediate logarithm bound while the final bound
`f(δ) ≤ 1 / m²` holds directly for all `m ≥ 3` (`chernoffF_log_bound`).
