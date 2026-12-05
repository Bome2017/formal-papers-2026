# Strongly Polynomial Time Complexity of Policy Iteration for $L_\infty$ Robust MDPs

Lean 4 (`v4.36.0`) formalization of `arXiv:2601.23229` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Strongly Polynomial Time Complexity of Policy Iteration for $L_\infty$ Robust MDPs*
- **Author(s)**: Ali Asadi, Krishnendu Chatterjee, Ehsan Goharshady, Mehrdad Karrabi, Alipasha Montaseri, Carlo Pagano
- **Copyright**: Copyright © 2026 Ali Asadi, Krishnendu Chatterjee, Ehsan Goharshady, Mehrdad Karrabi, Alipasha Montaseri, Carlo Pagano (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.23229 (`arXiv:2601.23229`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Code License**: Apache License 2.0 (`Apache-2.0`).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This formalization proves under standard Lean axioms every main definition, algorithm, lemma, proposition, theorem, and corollary of `arXiv:2601.23229`:

1. **Siegel's Lemma and Dyadic Scale Bounds** (`PaperLib.NumberTheory.DiophantineApproximation.DyadicCombinations`):
   - Classical pigeonhole proof of Siegel's lemma (`siegel_lemma`), the polynomial-degree function field analogue (`card_degree_boundedPolyComb_le`), the degree-gap criterion for $C_1$-linear independence (`exists_degreeGap_boundedLinearIndependent`), the repaired left-kernel bound (`exists_leftKernel_bound_of_log_rows`), the Gap Principle (`card_ratioSeparated_le`), the dyadic interval covering lemma (`card_dyadic_intersect_Ico_le`), the effective dyadic scale bound (`card_dyadicIntervalsOf_boundedIntComb_le`), and the asymptotic $O(|X| \log |X|)$ bounds (`card_dyadicIntervalsOf_boundedIntComb_asymp`, `card_dyadicDegreeSet_unitaryComb_asymp`).
2. **Discounted Markov Chains and Neumann Series** (`Papers.arxiv_2601_23229.MarkovChain`):
   - Invertibility of $I - \gamma P$, Neumann series expansion $(I - \gamma P)^{-1} w = \sum_{k=0}^\infty \gamma^k P^k w$, entrywise nonnegativity, $\ell_\infty$ operator-norm bound $(1 - \gamma)^{-1}$, resolvent difference identity, and Cramer's rule representation (`mcValue_eq_cramer`).
3. **$L_\infty$ Uncertainty Sets and Homotopy Policy Improvement** (`Papers.arxiv_2601_23229.Homotopy`):
   - Formalization of $(s, a)$-rectangular $L_\infty$ uncertainty sets and the two-pointer Homotopy Algorithm (Algorithm 2), proving feasibility (`homotopy_mem`), exact optimality over the $L_\infty$ ball (`homotopy_maximizes`), the 4-set partition structure with at most one incomplete pivot state (`homotopy_structure`), and bounded integer-combination membership of all homotopic probability discrepancies (`homotopy_sub_mem_boundedIntComb`).
4. **Robust Markov Chains (`RMC-PI`) and Counterexamples** (`Papers.arxiv_2601_23229.RMC`, `Papers.arxiv_2601_23229.Counterexamples`):
   - Contraction, monotonicity, and unique fixed point of the robust Bellman operator (Lemma 1), monotonic exponential convergence of `RMC-PI` (Lemma 2), repaired potential lower and upper bounds and their combination (Lemmas 3–5), geometric slack contraction (Lemma 6), the strongly polynomial iteration bound $O\bigl(n^4 \log n \cdot \frac{\log((1 - \gamma)/n^2)}{\log \gamma}\bigr)$ (Theorem 1), and total arithmetic-operation strong polynomiality (Corollary 1).
5. **Robust Markov Decision Processes (`RMDP-PI`) and Stochastic Game Reduction** (`Papers.arxiv_2601_23229.RMDP`, `Papers.arxiv_2601_23229.StochasticGameReduction`):
   - Contraction, monotonicity, and unique fixed point of the RMDP Bellman optimality operator (Lemma 8), antitone exponential convergence of `RMDP-PI` (Lemma 9), potential lower and upper bounds and their combination (Lemmas 10–11), action elimination (Lemma 12), the strongly polynomial iteration bound $O\bigl(n m \frac{\log(1 - \gamma)}{\log \gamma}\bigr)$ (Theorem 2), total arithmetic-operation strong polynomiality (Corollary 2), and the Appendix A transition-preserving reduction from turn-based stochastic games to $L_\infty$ RMDPs.

## Formalization Notes

- **Feasible mass-transfer condition in Lemma 3 (`lemma:lowerbound_potential`, `rmc.tex:72-77`) and Lemma 5 (`lemma:lower_upper_combination`, `rmc.tex:112-119`)**:
  In Definition 1 (`rmc.tex:56-67`), the raw potential
  $f_\rho(s, s', s'') = \min(P^*_{s, s'} - P^\rho_{s, s'}, P^\rho_{s, s''} - P^*_{s, s''}) (v^*_{s'} - v^*_{s''})$
  is intended for triples where $s'$ receives mass ($P^*_{s,s'} \ge P^\rho_{s,s'}$) and $s''$ donates mass ($P^\rho_{s,s''} \ge P^*_{s,s''}$). Without this feasibility constraint (equivalently clipping the minimum at $0$), a negative minimum paired with $v^*_{s'} < v^*_{s''}$ produces a positive value that can exceed $(v^*_s - v^\rho_s)/\gamma$, and an unfeasible triple can attain the global maximum of raw $f_\rho$.
  - Compiling counterexamples on a 3-state $L_\infty$ RMC with $\gamma = 1/2$:
    - `Papers.arxiv_2601_23229.rmc_lowerbound_potential_raw_counterexample` (proves $v^*_0 - v^\rho_0 = 95/68 < 2 = \gamma f_\rho(0, 1, 2)$),
    - `Papers.arxiv_2601_23229.rmc_lower_upper_combination_raw_counterexample` (proves the raw maximizer is $(0, 1, 2)$ so $\rho' = \rho^*$ satisfies the literal slack inequality while violating the lower bound).
  - Sharp repairs: `rmcPotential` clips the transfer mass at $0$ (and `rmc_lowerbound_potential_raw_of_feasible` states the equivalent condition $P^\rho_{s,s'} \le P^*_{s,s'} \land P^*_{s,s''} \le P^\rho_{s,s''}$ on the literal `rmcPotentialRaw`). All downstream results (`rmc_upperbound_potential`, `rmc_lower_upper_combination`, `rmc_subaction_not_repeat`, `rmcPI_iterations_bound`, `rmcPI_strongly_polynomial`) hold unconditionally on `rmcPotential`.
- **Small-$n$ boundary in Appendix F Proposition (`prop: Siegel`, `appendix.tex:365-375`)**:
  For $n = 2$, the integer $N = 1$ satisfies $2 \ln 2 - 1 \le N \le 2 \ln 2$, yet the $1 \times 2$ integer matrix $A = \begin{pmatrix}1 & 0\end{pmatrix}$ has trivial left kernel $\{0\}$ (verified by `Papers.arxiv_2601_23229.rmc_prop_siegel_small_n_counterexample`). The statement also writes $n \log N \ge N$ in line 366 where the proof (line 371) uses $n \log n \ge N$. Restricting to $n \ge 9$ (so $N \ge 2n$) yields the repaired theorem `PaperLib.NumberTheory.DiophantineApproximation.exists_leftKernel_bound_of_log_rows` (recalled as `rmc_prop_siegel_repaired`).
- **Arithmetic operation-count model in `rmcPI_strongly_polynomial` and `rmdpPI_strongly_polynomial`**:
  `rmcPI_strongly_polynomial` and `rmdpPI_strongly_polynomial` formalize strongly polynomial arithmetic operation counts over $\mathbb{R}$ via explicit per-iteration cost formulas (`rmcPIIterOpCount`, `homotopyOpCount`, and outer `RMDP-PI` homotopy/argmin counts), together with Cramer's rule representation `mcValue_eq_cramer` over $\mathbb{R}$, without a separate rational bit-length bound over $\mathbb{Q}$.
- **Explicit non-degeneracy and suboptimality hypotheses**:
  - `rmcPI_iterations_asymp`, `rmcPI_strongly_polynomial`, and `rmdpPI_strongly_polynomial` assume $n \ge 2$ (and `[NeZero m]`, i.e. $m \ge 1$, for `RMDP-PI` action spaces).
  - The effective Aletheia bound (`card_dyadicDegreeSet_boundedIntComb_le` / Theorem 4, invoked in `RMC.lean`) assumes $1 \le |X|$ and $1 \le C$, excluding the degenerate $X = \emptyset$ case where $2|X| - 1 = -1$.
  - `rmc_subaction_not_repeat` (Lemma 6) and `rmdp_action_elimination` (Lemma 12) include explicit suboptimality hypotheses (`hsub : rmcPIVal ... ≠ rmcOptimalValue ...` and `hsub : rmdpPIVal ... ≠ rmdpOptimalValue ...`) matching the contradiction steps in the source proofs.
- **Proof-level clarifications preserving all theorem statements**:
  - In `prelims.tex:6`, the prose display mentions $(1-\gamma)$ before the sum, while the matrix RHS $v_M = (I - \gamma P)^{-1} c$ and every equation in the paper use the unnormalized discounted sum $v = c + \gamma P v$; the formalization follows $(I - \gamma P)^{-1} c$ throughout.
  - In Algorithm 2 (`algo-homotopy.tex:20-22`), the formalization tracks remaining box capacities $u_{hi} - p_{s_{hi}}$ and $p_{s_{lo}} - \ell_{lo}$ as described in the accompanying prose (`algorithm.tex:22, 26-32`).
  - In `appendix.tex:489`, homotopic discrepancies $P^*_{s, s'} - P^\rho_{s, s'}$ can carry an integer coefficient up to $2|S|$ on $\delta_s$ (and on repeated nominal probabilities), so `homotopy_sub_mem_boundedIntComb` places them in $A(X_s, 2|S|)$, which still yields the exact $O(n \log n)$ dyadic scale bound via `card_dyadicDegreeSet_boundedIntComb_le`.

## Module and Theorem Map

| Source Item (`arXiv:2601.23229`) | Lean Declaration |
| :--- | :--- |
| Equation (1) (`prelims.tex:6`) | `Papers.arxiv_2601_23229.mcValue` |
| Algorithm 1 (`algo-PIRMC.tex`) | `Papers.arxiv_2601_23229.rmcPISeq` |
| Algorithm 2 (`algo-homotopy.tex`) | `Papers.arxiv_2601_23229.homotopy`, `homotopy_mem`, `homotopy_maximizes`, `homotopy_structure` |
| Algorithm 3 (`algo-PIRMDP.tex`) | `Papers.arxiv_2601_23229.rmdpPISeq` |
| Lemma 1 (`rmc.tex:13-20`) | `rmcBellman_contractive`, `rmcBellman_ge_value`, `rmcBellman_existsUnique_fixedPoint` |
| Lemma 2 (`rmc.tex:24-31`) | `rmcPI_value_mono`, `rmcPI_value_exp_conv` |
| Definition 1 (`rmc.tex:56-67`) | `rmcPotentialRaw`, `rmcPotential` |
| Lemma 3 (`rmc.tex:72-77`) | `rmc_lowerbound_potential`, `rmc_lowerbound_potential_raw_of_feasible` (+ counterexample) |
| Lemma 4 (`rmc.tex:96-101`) | `rmc_upperbound_potential` |
| Lemma 5 (`rmc.tex:112-119`) | `rmc_lower_upper_combination` (+ counterexample) |
| Lemma 6 (`rmc.tex:159-170`) | `rmc_subaction_not_repeat` |
| Lemma 7 (`rmc.tex:175-183`) | `rmc_combinatorial_lemma` (`PaperLib.NumberTheory.DiophantineApproximation.card_dyadicDegreeSet_unitaryComb_asymp`) |
| Theorem 1 (`rmc.tex:193-199`) | `rmcPI_iterations_bound`, `rmcPI_iterations_asymp` |
| Corollary 1 & Main Thm (`rmc.tex:216-218`, `algorithm.tex:39-42`) | `rmcPI_strongly_polynomial` |
| Lemma 8 (`rmdp.tex:13-20`) | `rmdpBellman_contractive`, `rmdpBellman_le_value`, `rmdpBellman_existsUnique_fixedPoint` |
| Lemma 9 (`rmdp.tex:24-31`) | `rmdpPI_value_antitone`, `rmdpPI_value_exp_conv` |
| Definition 2 (`rmdp.tex:35-40`) | `rmdpPotential` |
| Lemma 10 (`rmdp.tex:44-50`) | `rmdp_lowerbound_potential`, `rmdp_upperbound_potential` |
| Lemma 11 (`rmdp.tex:61-66`) | `rmdp_lower_upper_combination` |
| Lemma 12 (`rmdp.tex:89-91`) | `rmdp_action_elimination` |
| Theorem 2 (`rmdp.tex:96-98`) | `rmdpPI_iterations_bound`, `rmdpPI_iterations_asymp` |
| Corollary 2 & Main Thm (`rmdp.tex:102-104`, `algorithm.tex:53-56`) | `rmdpPI_strongly_polynomial` |
| Appendix A (`appendix.tex:1-32`) | `TurnBasedStochasticGame.toLInfRMDP`, `game_to_rmdp_profile`, `rmdp_to_game_profile` |
| Appendix F (`appendix.tex:255-468`) | `PaperLib.NumberTheory.DiophantineApproximation.{siegel_lemma, card_degree_boundedPolyComb_le, exists_degreeGap_boundedLinearIndependent, exists_leftKernel_bound_of_log_rows, card_ratioSeparated_le, card_dyadic_intersect_Ico_le, card_dyadicIntervalsOf_boundedIntComb_le, card_dyadicIntervalsOf_boundedIntComb_asymp}` |
