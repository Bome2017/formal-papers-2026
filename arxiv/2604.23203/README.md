# Formalization of `arXiv:2604.23203`

Lean 4 formalization of Haotian Xu, Bohui Wang, Shuai Liu, Chao Shen, Xiangyu Meng, and Guanghui
Wen, *A Network Transformation Mapping Approach to Synchronization of Multi-Agent Systems With
Disconnected Switching Topologies* (`arXiv:2604.23203v1`, source `IEEE_TAC2022-V2.tex`).

> **Important Notice (Refuted Key Results):** Every definition, assumption, upstream lemma,
> algorithm, and numerical model in `arXiv:2604.23203` is formalized, while all five main
> convergence claims (**Theorem 1**, **Theorem 2**, **Theorem 3**, **Corollary 1**, and
> **Corollary 2**) do not hold as stated and are formally **refuted** under standard Lean axioms
> (`propext`, `Classical.choice`, `Quot.sound`) with explicit non-vacuous counterexamples in
> `Papers.arxiv_2604_23203`. See [Formalization Notes](#formalization-notes) and
> [Refuted Key Results](#refuted-key-results) below.

## Source & Attribution

- **Title**: *A Network Transformation Mapping Approach to Synchronization of Multi-Agent Systems With Disconnected Switching Topologies*
- **Author(s)**: Haotian Xu, Bohui Wang, Shuai Liu, Chao Shen, Xiangyu Meng, Guanghui Wen
- **Copyright**: Copyright © 2026 Haotian Xu, Bohui Wang, Shuai Liu, Chao Shen, Xiangyu Meng, Guanghui Wen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.23203 (`arXiv:2604.23203v1`); arXiv math.DS
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

1. **Root obstruction in the main convergence claims (Equations (4)–(5), `IEEE_TAC2022-V2.tex:355-363`):**
   Under the network transformation mapping (Equations (4)–(5)), whenever follower $i$ has
   no directed path from any pinning node in the active mode $\sigma(t)$, both $\delta_{ij}^\sigma$
   and $\iota_i^\sigma$ vanish identically (`Papers.arxiv_2604_23203.neighborSyncSignal_eq_zero_of_not_isLeaderReachable`),
   leaving agent $i$ in open-loop dynamics $\dot{x}_i = A x_i + f(x_i)$. When $A + D_f$ has an
   unstable mode, error components grow exponentially across disconnected intervals (and in
   Theorem 1 and Corollary 2 even under rank-deficient or misaligned feedback), refuting
   **Theorem 1** (`Papers.arxiv_2604_23203.refute_thm2_fixed_gain_rate`, non-vacuity witness
   `Papers.arxiv_2604_23203.thm1_counterexample_nonvacuous`),
   **Theorem 2** (`Papers.arxiv_2604_23203.refute_thm3_switching_fixed_gain`, Assumption 1
   witness `Papers.arxiv_2604_23203.satisfiesAssumption1_nets2`),
   **Theorem 3** (`Papers.arxiv_2604_23203.refute_thm1_adaptive`, non-vacuity witness
   `Papers.arxiv_2604_23203.exists_nonvacuous_adaptive_witness`),
   **Corollary 1** (`Papers.arxiv_2604_23203.refute_cor1_jointly_connected_adaptive`), and
   **Corollary 2** (`Papers.arxiv_2604_23203.refute_cor2_fixed_observer`,
   `Papers.arxiv_2604_23203.refute_cor2_adaptive_observer`) under all standing hypotheses
   (`IEEE_TAC2022-V2.tex:432-483,563-569,711-713,754-756`, `arXiv:2604.23203`).
2. **Lemma 1 converse (Lemma 1, `IEEE_TAC2022-V2.tex:289-291`):**
   The literal converse omits the $Z$-matrix condition ($A_{ij} \le 0$ for $i \ne j$);
   `Papers.arxiv_2604_23203.qu_lemma1_literal_converse_counterexample` gives a $2 \times 2$
   non-$Z$-matrix counterexample, while `Papers.arxiv_2604_23203.qu_lemma1_nonsingularMMatrix_iff`
   proves the sharp equivalence with `A.IsZMatrix`.
3. **Algorithm 1 initialization (Algorithm 1, `IEEE_TAC2022-V2.tex:400-418`) and Fig. 1 (`IEEE_TAC2022-V2.tex:366`):**
   Literal Step 1 initializes at $\alpha_{ij}^\sigma[1] = \alpha_{ij}^\sigma$ with no $0$-hop
   self-reachability base, stalling on pinned nodes with no incoming pinning arc
   (`Papers.arxiv_2604_23203.calExampleNet_literalAlg1_step1_fails`); initializing at $A^0 = I$
   recovers `transformDelta` in `Fintype.card V - 1` steps
   (`Papers.arxiv_2604_23203.algDelta_card_sub_one_eq_transformDelta`). Also, `IEEE_TAC2022-V2.tex:366`
   mentions $\beta_{23}$ and $\beta_{43}$ in prose whereas Fig. 1 (`calexample.png`) has directed
   arcs $1 \to 2$, $4 \to 2$, and $4 \to 3$.
4. **Theorem 1 diagonal symmetrization (`IEEE_TAC2022-V2.tex:438`) and Theorem 2 Step 1 (`IEEE_TAC2022-V2.tex:480-482,503-518`):**
   `Papers.arxiv_2604_23203.not_diagonal_symMat_of_offDiag_ne_zero` records that
   $\mathrm{sym}\{\Theta_\star^\sigma \mathcal{H}_\star^\sigma\}$ cannot be diagonal whenever an
   off-diagonal entry is nonzero; in Theorem 2, Step 1 omits a dimension factor $\sqrt{n}$ in the
   Lipschitz estimate (`Papers.arxiv_2604_23203.unreachable_quad_growth_bound`) and writes
   $\underline{\kappa}_\diamond^\sigma = \min\{\kappa_i^{-1},\, i \in \mathcal{V}_\diamond^\sigma\}$ at
   `IEEE_TAC2022-V2.tex:482` (the disproof
   `Papers.arxiv_2604_23203.refute_thm3_switching_fixed_gain` refutes both variants).
5. **Distributed observer matrix dimensions (`IEEE_TAC2022-V2.tex:744,750`), `(N3)` norm notation (`IEEE_TAC2022-V2.tex:217`), and Section 6.2 nonlinearity (`IEEE_TAC2022-V2.tex:860-883`):**
   The observer gain formula $\mathcal{K} = P^{-1} C^T K^T P^2 K C$ at `IEEE_TAC2022-V2.tex:744`
   multiplies $\zeta_i \in \mathbb{R}^p$ and is dimensionalized in `Defs.lean` for square output
   $p = n$ (`observerGainMatrix`, `IsSwitchingAdaptiveObserverTrajectory`, where `IEEE_TAC2022-V2.tex:750`
   also pairs $P \in \mathbb{R}^{n \times n}$ with $\|\zeta_i\|_P^2$). Notation `(N3)` defines
   $\|x\|_P = x^T P x$ directly as the quadratic form (`weightedQuadNorm`), whereas the adaptive
   control gain update (`IEEE_TAC2022-V2.tex:559`) and adaptive observer gain update
   (`IEEE_TAC2022-V2.tex:750`) write $\|\xi_i\|_P^2$ and $\|\zeta_i\|_P^2$ for the same quadratic
   form. In Section 6.2, the multi-motor nonlinearity `sim2F` contains $-\frac{\eta_1}{M} x_3 \sin(x_1)$
   and is not globally elementwise Lipschitz (`Papers.arxiv_2604_23203.not_isElementwiseLipschitz_sim2F`).
6. **Per-link renewal schedules in `SatisfiesAssumption1` (Assumption 1, `IEEE_TAC2022-V2.tex:268-273`):**
   `Papers.arxiv_2604_23203.SatisfiesAssumption1` models per-link alternating exponential up/down
   renewal schedules (`HasAlternatingRenewalSchedule`, with independent phase durations across
   cycles for each link `e`) without enforcing joint statistical independence across distinct
   links $e_1 \ne e_2$ (so `nets2` and `adaptiveNets2` use anti-correlated pinning links).
   Nevertheless, the universal exponential divergence lower bounds in
   `Papers.arxiv_2604_23203.refute_thm3_switching_fixed_gain`,
   `Papers.arxiv_2604_23203.refute_thm1_adaptive`,
   `Papers.arxiv_2604_23203.refute_cor2_fixed_observer`, and
   `Papers.arxiv_2604_23203.refute_cor2_adaptive_observer` hold deterministically for *arbitrary*
   piecewise-constant switching schedules $(t, \sigma)$, including any jointly independent
   link-failure process.

## Refuted Key Results

- **Theorem 1** (Equation (6), `IEEE_TAC2022-V2.tex:432-443`, `arXiv:2604.23203`): refuted by `Papers.arxiv_2604_23203.refute_thm2_fixed_gain_rate` (with standing-hypothesis non-vacuity witness `Papers.arxiv_2604_23203.thm1_counterexample_nonvacuous`) in `Papers/arxiv_2604_23203/FixedGainDisproofs.lean`.
- **Theorem 2** (`IEEE_TAC2022-V2.tex:473-483`, `arXiv:2604.23203`): refuted by `Papers.arxiv_2604_23203.refute_thm3_switching_fixed_gain` (with Assumption 1 witness `Papers.arxiv_2604_23203.satisfiesAssumption1_nets2` and sound Step 1 bound `Papers.arxiv_2604_23203.unreachable_quad_growth_bound`) in `Papers/arxiv_2604_23203/FixedGainDisproofs.lean`.
- **Theorem 3** (`IEEE_TAC2022-V2.tex:563-569`, `arXiv:2604.23203`): refuted by `Papers.arxiv_2604_23203.refute_thm1_adaptive` (with standing-hypothesis non-vacuity witness `Papers.arxiv_2604_23203.exists_nonvacuous_adaptive_witness`) in `Papers/arxiv_2604_23203/AdaptiveAndObserverDisproofs.lean`.
- **Corollary 1** (`IEEE_TAC2022-V2.tex:711-713`, `arXiv:2604.23203`): refuted by `Papers.arxiv_2604_23203.refute_cor1_jointly_connected_adaptive` in `Papers/arxiv_2604_23203/AdaptiveAndObserverDisproofs.lean`.
- **Corollary 2** (`IEEE_TAC2022-V2.tex:754-756`, `arXiv:2604.23203`): fixed-gain distributed observer (`IEEE_TAC2022-V2.tex:734-735`) refuted under both Assumption 1 and jointly connected switching topologies by `Papers.arxiv_2604_23203.refute_cor2_fixed_observer`, and adaptive distributed observer (`IEEE_TAC2022-V2.tex:748-750`) refuted under both settings (with non-vacuous trajectory existence) by `Papers.arxiv_2604_23203.refute_cor2_adaptive_observer`, in `Papers/arxiv_2604_23203/ObserverDisproofs.lean`.

Every compiled definition, assumption, upstream lemma, algorithm, and simulation model in `IEEE_TAC2022-V2.tex` is formalized in `Papers.arxiv_2604_23203`, and no further downstream theorems depend strictly on the refuted results above.

## Module Structure

- [`Papers/arxiv_2604_23203.lean`](Papers/arxiv_2604_23203/): Root umbrella module re-exporting all sub-modules.
- [`Papers/arxiv_2604_23203/Defs.lean`](Papers/arxiv_2604_23203/Defs.lean): Communication networks (`DirectedCommNetwork`, `SwitchingNetwork`), network transformation mapping (`transformDelta`, `transformNetwork`), reachable/unreachable subnetworks (`reachableSubnetwork`, `unreachableSubnetwork`), augmented Laplacians (`augmentedLaplacian`, `augmentedReachableLaplacian`), fixed and adaptive control protocols (`IsSwitchingFixedGainTrajectory`, `IsSwitchingAdaptiveTrajectory`), distributed observers (`IsSwitchingObserverTrajectory`, `IsSwitchingAdaptiveObserverTrajectory`), Assumption 1 (`SatisfiesAssumption1`), Assumptions 2–3 (`IsElementwiseLipschitz`, `Matrix.IsControllable`), and spectral constants (`wpStar`, `wpDiamond`).
- [`Papers/arxiv_2604_23203/NetworkTransformation.lean`](Papers/arxiv_2604_23203/NetworkTransformation.lean): Qu's M-matrix Lyapunov theorems (`qu_lemma1_nonsingularMMatrix_iff`, `qu_lemma1_literal_converse_counterexample`, `qu_lemma2_mMatrix_lyapunov`), Remark 2 (`remark_probability_pos`), Lemma 3 (`isNonsingularMMatrix_augmentedReachableLaplacian`, `transformNetwork_unique`), Algorithm 1 (`algDelta_card_sub_one_eq_transformDelta`, `calExampleNet_literalAlg1_step1_fails`), and the Fig. 1 and Fig. 2 analyses.
- [`Papers/arxiv_2604_23203/FixedGainDisproofs.lean`](Papers/arxiv_2604_23203/FixedGainDisproofs.lean): Disproofs of Theorem 1 (`refute_thm2_fixed_gain_rate`) and Theorem 2 (`refute_thm3_switching_fixed_gain`), Assumption 1 non-vacuity witness (`satisfiesAssumption1_nets2`), and the sound Theorem 2 Step 1 divergence bound (`unreachable_quad_growth_bound`).
- [`Papers/arxiv_2604_23203/AdaptiveAndObserverDisproofs.lean`](Papers/arxiv_2604_23203/AdaptiveAndObserverDisproofs.lean): Coupled piecewise barrier inequality (`coupled_barrier_lower_bound`), Picard–Lindelöf ODE gluing (`exists_Icc_ode_of_fin3_apriori`, `gluedTraj`), and disproofs of Theorem 3 (`refute_thm1_adaptive`) and Corollary 1 (`refute_cor1_jointly_connected_adaptive`).
- [`Papers/arxiv_2604_23203/ObserverDisproofs.lean`](Papers/arxiv_2604_23203/ObserverDisproofs.lean): Observable counterexample system (`isObservable_obsC_obsA`, `isObserverHurwitzRiccatiPair_obs`), barrier lower bound (`observer_barrier_exp_lower_bound`), global fixed-gain and adaptive trajectory constructions (`exists_switchingObserverTrajectory_obs`, `exists_switchingAdaptiveObserverTrajectory_obs`), and disproofs of Corollary 2 (`refute_cor2_fixed_observer`, `refute_cor2_adaptive_observer`).
- [`Papers/arxiv_2604_23203/SimulationModels.lean`](Papers/arxiv_2604_23203/SimulationModels.lean): Section 6.1 30-agent one-link manipulator model and Section 6.2 4-agent multi-motor model and 6-mode jointly connected switching topology proofs.
- [`PaperLib/LinearAlgebra/Matrix/MMatrixLyapunov.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/LinearAlgebra/Matrix/MMatrixLyapunov.lean): Reusable paper-independent diagonal Lyapunov characterizations of M-matrices and nonsingular M-matrices and reachable row-diagonally-dominant $Z$-matrix criterion.
