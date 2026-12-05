# Cooperative Bandit Learning in Directed Networks with Arm-Access Constraints (`arXiv:2603.22881v1`)

- **Authors**: Evagoras Makridis, Themistoklis Charalambous
- **Title**: *Cooperative Bandit Learning in Directed Networks with Arm-Access Constraints*
- **Source version**: `arXiv:2603.22881v1` (<https://arxiv.org/abs/2603.22881>)
- **Root module**: `Papers/arxiv_2603_22881.lean` (`namespace Papers.arxiv_2603_22881`)

> **Notice on Refuted Key Result**: Key **Lemma 3** (Section 4.3, Eq. (28)) does not hold under
> the standing and local hypotheses of the paper and is formally refuted under standard Lean axioms
> in `Papers.arxiv_2603_22881.disproof_lemma3_ucb_bound` and
> `Papers.arxiv_2603_22881.disproof_lemma3_ucb_bound_literal` (with standing-hypothesis
> non-vacuity verified in `Papers.arxiv_2603_22881.standing_hypotheses_nonvacuous`).
> Downstream **Lemma 4** (Section 4.4, Eq. (36)) and **Theorem 1** (Section 4.4) depend strictly
> on refuted Lemma 3 and are therefore omitted as positive theorems (no conditional wrapper
> theorems are emitted — see `## Refuted Key Results` and `## Formalization Notes` below). All
> sound definitions, equations, remarks, Lemma 1, the repaired Lemma 2 (plus its
> unbalanced-network literal disproof), Hoeffding concentration ingredients, supporting
> counterexamples to broken steps in Lemma 4 and Theorem 1, and the Section 5 network setup are
> formally proved.

---

## Source & Attribution

- **Title**: *Cooperative Bandit Learning in Directed Networks with Arm-Access Constraints*
- **Author(s)**: Evagoras Makridis, Themistoklis Charalambous
- **Copyright**: Copyright © 2026 Evagoras Makridis, Themistoklis Charalambous (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.22881 (`arXiv:2603.22881v1`); arXiv eess.SY (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope & Canonical Carriers

This directory formalizes the sound mathematical definitions, equations, remarks, Lemma 1, repaired
Lemma 2 (together with a literal disproof of the paper's unbalanced-network formula), Hoeffding
concentration ingredients, formal refutation of Lemma 3, supporting counterexamples to additional
broken steps in Lemma 4 and Theorem 1, and the concrete 6-agent, 7-arm directed network setup of
Section 5 (`arXiv:2603.22881v1`) in Lean 4 under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero `sorry`s. The Monte Carlo simulation plots in Section
5 (Figures 3 and 4) are empirical figures rather than mathematical theorems (no theorem claims to
formalize), while the mathematical graph, arm-access matrix, and mean vector of Figure 2 and
Eq. (44) are formalized.

All definitions and theorems are stated on canonical shared carriers:
- Directed graphs `Digraph V`, loopless projection `Digraph.loopless`, and strong connectivity
  `Digraph.IsStronglyConnected` from `PaperLib.Combinatorics.Digraph.Basic` and
  `PaperLib.Combinatorics.Digraph.Connectivity`.
- Column-stochastic matrices `Matrix.colStochastic`, irreducibility `Matrix.IsIrreducible`,
  primitivity `Matrix.IsPrimitive`, spectral radius `Matrix.perronRoot`, and Perron–Frobenius
  rank-1 geometric convergence from `Mathlib.LinearAlgebra.Matrix.Stochastic`,
  `Mathlib.LinearAlgebra.Matrix.Irreducible.Defs`,
  `PaperLib.LinearAlgebra.Matrix.Substochastic`, and
  `PaperLib.LinearAlgebra.Matrix.PerronFrobeniusLimit`.
- Probability measures `MeasureTheory.Measure`, infinite product measures `Measure.infinitePi`,
  independence `ProbabilityTheory.iIndepFun`, and sub-Gaussian concentration
  `ProbabilityTheory.HasSubgaussianMGF` from `Mathlib.Probability.Moments.SubGaussian`,
  `Mathlib.Probability.ProductMeasure`, and `TauCeti.Probability.Independence.InfinitePi`.

---

## Refuted Key Results

- **Lemma 3 (Section 4.3, Eq. (28))**:
  Formally refuted under standard Lean axioms by
  `Papers.arxiv_2603_22881.disproof_lemma3_ucb_bound` (arbitrary burn-in `t₀ : ℕ`, refuting both
  the $\bar{n}^k(t) - c_P$ / $\phi_i n^k(t) - c_P$ denominator and the $\hat{\nu}_i^k(t) - c_P$
  denominator) and `Papers.arxiv_2603_22881.disproof_lemma3_ucb_bound_literal` (literal range
  `0 ≤ t ≤ T`), together with the joint standing-hypothesis non-vacuity theorem
  `Papers.arxiv_2603_22881.standing_hypotheses_nonvacuous` (all witness steps `t₁ ≥ 1` have
  strictly positive denominators and logarithm arguments).
- **Downstream results depending on refuted Lemma 3 (no conditional wrappers emitted)**:
  **Lemma 4** (Section 4.4, Eq. (36)) and **Theorem 1** (Section 4.4) depend strictly on refuted
  Lemma 3 and therefore have no conditional wrapper theorems in Lean. Supporting counterexamples to
  additional broken proof steps in Lemma 4 and Theorem 1 are proved in
  `Papers.arxiv_2603_22881.counterexample_lemma4_optimal_pull_dominance`,
  `Papers.arxiv_2603_22881.counterexample_lemma4_unshifted_threshold`, and
  `Papers.arxiv_2603_22881.counterexample_theorem1_tail_exponent`.
- **Repairable discrepancy in Lemma 2 (Section 4.2, Eq. (25))**:
  The literal unbalanced-network statement using $\bar{\mu}^k(t) = \bar{s}^k(t)/\bar{n}^k(t)$ is
  refuted by `Papers.arxiv_2603_22881.disproof_lemma2_tracking_error` and
  `Papers.arxiv_2603_22881.counterexample_lemma2_unbalanced`, while the sharp repaired bound
  against the unweighted network empirical mean $\mu_{\mathrm{emp}}^k(t)$ (with denominator
  $\phi_i n^k(t) - c_P$) and the balanced-network specialization are proved in
  `Papers.arxiv_2603_22881.consensus_tracking_error_repaired`,
  `Papers.arxiv_2603_22881.consensus_tracking_error_of_isStronglyConnected`, and
  `Papers.arxiv_2603_22881.consensus_tracking_error_balanced`.

---

## Formalization Notes

### 1. Lemma 2 (Section 4.2, Eq. (25)): Perron Weight $\phi_i$ vs. Local Generation Weight $\phi_j$ (Repairable)

- **Discrepancy**:
  Lemma 1 (Section 4.1) proves that for any input stream $r(\tau)$ pushed through the
  column-stochastic recursion $\hat{s}(t+1) = P \hat{s}(t) + r(t)$, node $i$'s state tracks its
  own Perron component $\phi_i \sum_{\tau=0}^{t-1} \mathbf{1}^\top r(\tau)$:
  $$\left|\hat{s}_i(t) - \phi_i \sum_{\tau=0}^{t-1} \mathbf{1}^\top r(\tau)\right| \le c_P.$$
  In Section 4.2 (Eq. (24)), the paper defines the Perron-weighted cumulative reward and pull count
  by weighting each generation event by the *generating* agent's Perron entry $\phi_j$:
  $$\bar{s}^k(t) = \sum_{j \in \mathcal{V}} \phi_j s_j^k(t), \qquad
    \bar{n}^k(t) = \sum_{j \in \mathcal{V}} \phi_j n_j^k(t),$$
  and then writes in the proof of Lemma 2 that Lemma 1 implies
  $|\hat{s}_i^k(t) - \bar{s}^k(t)| \le c_P$ and $|\hat{n}_i^k(t) - \bar{n}^k(t)| \le c_P$.
  Because $\mathbf{1}^\top s^k(t) = \sum_{j \in \mathcal{V}} s_j^k(t)$ and
  $\mathbf{1}^\top n^k(t) = \sum_{j \in \mathcal{V}} n_j^k(t)$, Lemma 1 actually centers
  $\hat{s}_i^k(t)$ and $\hat{n}_i^k(t)$ around node $i$'s Perron weight times the *unweighted*
  network totals:
  $$\tilde{s}_i^k(t) = \phi_i \sum_{j \in \mathcal{V}} s_j^k(t), \qquad
    \tilde{n}_i^k(t) = \phi_i \sum_{j \in \mathcal{V}} n_j^k(t).$$
  Consequently, the ratio $\hat{\mu}_i^k(t) = \hat{s}_i^k(t) / \hat{n}_i^k(t)$ tracks the unweighted
  network-wide empirical mean
  $$\mu_{\mathrm{emp}}^k(t) = \frac{\sum_{j \in \mathcal{V}} s_j^k(t)}{\sum_{j \in \mathcal{V}} n_j^k(t)}
    = \frac{\phi_i \sum_{j \in \mathcal{V}} s_j^k(t)}{\phi_i \sum_{j \in \mathcal{V}} n_j^k(t)}$$
  (in which the common factor $\phi_i > 0$ cancels between numerator and denominator), rather than
  $\bar{\mu}^k(t) = \bar{s}^k(t) / \bar{n}^k(t)$, whenever the right Perron vector $\phi$ is
  non-uniform (i.e., on unbalanced directed graphs). When $\phi_j = 1/N$ for all $j \in \mathcal{V}$,
  both quantities coincide (`Papers.arxiv_2603_22881.perronScaled_eq_weighted_of_uniform`).
- **Compiling Lean disproof and counterexample**:
  `Papers.arxiv_2603_22881.disproof_lemma2_tracking_error` (building on
  `Papers.arxiv_2603_22881.counterexample_lemma2_unbalanced`) in
  `Papers/arxiv_2603_22881/TrackingAnalysis.lean` constructs a 3-node strongly connected directed
  graph `unbalancedThreeDigraph` on `Fin 3` with directed edges $0 \leftrightarrow 1$ and
  $1 \leftrightarrow 2$ (strict out-degrees $d_0^{\mathrm{out}} = 1$, $d_1^{\mathrm{out}} = 2$,
  $d_2^{\mathrm{out}} = 1$), column-stochastic out-degree weight matrix
  $P = \text{outDegreeWeightMatrix}(\text{unbalancedThreeDigraph})$, and unique positive right
  Perron vector $\phi = (2/7, 3/7, 2/7)^\top$ (`unbalancedThreePerronVec`). Under the action and
  $[0, 1]$-reward schedule $a_0(t) = 0$, $a_1(t) = 0$, $a_2(t) = 1$ and $r_0(t) = 1$, $r_1(t) = 0$,
  $r_2(t) = 0$, for every constant $c_P > 0$ and every agent $i \in \mathrm{Fin}\,3$, there exists
  $t \ge 1$ with $\bar{n}^0(t) > c_P$ and $\hat{n}_i^0(t) \ge 1$ such that
  $$\frac{2 c_P}{\bar{n}^0(t) - c_P} < \left|\hat{\mu}_i^0(t) - \bar{\mu}^0(t)\right|,$$
  directly refuting the literal inequality of Lemma 2 on unbalanced networks (since
  $\hat{\mu}_i^0(t) \to \mu_{\mathrm{emp}}^0(t) = 1/2$ while $\bar{\mu}^0(t) = 2/5$).
- **Repaired Lean theorems**:
  `Papers.arxiv_2603_22881.consensus_tracking_error_repaired` and
  `Papers.arxiv_2603_22881.consensus_tracking_error_of_isStronglyConnected` prove
  $$|\hat{\mu}_i^k(t) - \mu_{\mathrm{emp}}^k(t)| \le \frac{2 c_P}{\phi_i n^k(t) - c_P}$$
  for every general primitive column-stochastic matrix $P$ (and every strongly connected digraph on
  $N \ge 2$ agents) whenever $\phi_i n^k(t) \ge c_P + 1$, and
  `Papers.arxiv_2603_22881.consensus_tracking_error_balanced` proves the original formula on
  balanced networks where $\phi_j = 1/N$ for all $j \in \mathcal{V}$.

### 2. Lemma 3 (Section 4.3, Eq. (28)): Uniform-Probability Counterexample

Lemma 3 claims that for any $\alpha > 1$ and horizon $T$, with probability at least $1 - 2 T^{1-\alpha}$ uniformly over all $0 \le t \le T$,
$$|\hat{\mu}_i^k(t) - \mu^k| \le B_i^k(t) + \frac{2 c_P}{\bar{n}^k(t) - c_P}, \qquad B_i^k(t) = \sqrt{\frac{\alpha \log(t \hat{g}_i^k(t))}{\hat{\nu}_i^k(t)}}.$$
This claim is false under all standing and local hypotheses of the paper (even on a balanced network where Lemma 2 holds verbatim, even after replacing $\bar{n}^k(t) - c_P$ with $\phi_i n^k(t) - c_P$ or $\hat{\nu}_i^k(t) - c_P$, and even when restricting to an arbitrary burn-in window $t \in [t_0, T]$):
1. **Union-bound issue**: In the proof of Lemma 3 (Eqs. (31)–(35)), each individual step-$t$ failure probability is bounded by $2 (t \hat{g}_i^k(t))^{-\alpha}$ and a union bound over $t = 1, \dots, T$ is claimed to yield a uniform failure probability of at most $2 T^{1-\alpha}$. However, $B_i^k(t)$ depends on the current step $t$ rather than the horizon $T$. For any fixed sufficiently large witness step $t_1 \ge \max(t_0, 1)$ (chosen independent of $T$), the confidence radius $B_i^k(t_1) + 2 c_P / (\bar{n}^k(t_1) - c_P)$ is strictly smaller than the tail deviation achievable on a finite-horizon event of strictly positive probability $2^{-t_1} > 0$ (namely, $t_1$ consecutive rewards equal to $1$ for a fair Bernoulli$(1/2)$ arm). Thus the probability of the uniform confidence event over $t \in [t_0, T]$ is at most $1 - 2^{-t_1}$ for every $T \ge t_1$, whereas $1 - 2 T^{1-\alpha} \to 1$ as $T \to \infty$ for every $\alpha > 1$.
2. **Ill-posedness at $t = 0$**: At $t = 0$, the consensus states are initialized to zero ($\hat{s}_i^k(0) = 0$, $\hat{n}_i^k(0) = 0$, $\bar{n}^k(0) = 0$), so Eq. (28) is undefined/ill-posed at $t = 0$ ($\hat{\nu}_i^k(0) = 0$, $\log 0$, and $\bar{n}^k(0) - c_P = -c_P < 0$). The formal refutation is anchored strictly on the positive-step witness $t_1 \ge \max(t_0, 1)$ in `disproof_lemma3_ucb_bound` and `disproof_lemma3_ucb_bound_literal`, where all denominators and logarithm arguments are strictly positive.

### 3. Additional Broken Steps in Lemma 4 (Section 4.4, Eq. (36)) and Theorem 1 (Section 4.4)

1. **Lemma 4, Eq. (39) — Optimal-arm pull-count dominance under heterogeneous arm access**:
   The proof asserts $\hat{\nu}_i^{k_i^\star}(t) \ge \hat{\nu}_i^k(t)$ to absorb the optimal arm's
   consensus error term into the suboptimal arm's error term. Under heterogeneous arm-access
   constraints, a suboptimal arm $k$ for agent $i$ may be the only accessible arm of several other
   agents, causing the network pull-count estimate $\hat{\nu}_i^k(t)$ to grow strictly faster than
   $\hat{\nu}_i^{k_i^\star}(t)$ even when agent $i$ pulls $k_i^\star$ at every step.
   `Papers.arxiv_2603_22881.counterexample_lemma4_optimal_pull_dominance` constructs a 3-agent
   complete digraph $K_3$ with binary access matrix $C = [[1, 1], [0, 1], [0, 1]]$ and arm means
   $\mu = [0.9, 0.5]$ where agent $0$ always pulls its locally optimal arm $0$ while agents $1, 2$
   pull arm $1$, proving $\hat{\nu}_0^0(t) = t + 2 < 2(t - 1) = \hat{\nu}_0^1(t)$ for all
   $t \ge 5$.
2. **Lemma 4, Eqs. (36) and (40) — Unshifted consensus threshold $4 c_P / \Delta_i^k$ vs. $8 c_P / \Delta_i^k + c_P$**:
   In splitting $\Delta_i^k \le 2 B_i^k(t) + \frac{4 c_P}{\hat{\nu}_i^k(t) - c_P}$ into two
   $\Delta_i^k / 2$ budgets, solving $\frac{4 c_P}{\hat{\nu}_i^k(t) - c_P} \le \frac{\Delta_i^k}{2}$
   for $\hat{\nu}_i^k(t) > c_P$ yields $\hat{\nu}_i^k(t) \ge \frac{8 c_P}{\Delta_i^k} + c_P$, rather
   than the $4 c_P / \Delta_i^k$ written in the proof and Eq. (36).
   `Papers.arxiv_2603_22881.counterexample_lemma4_unshifted_threshold` proves that for every
   $c_P > 0$ and $\Delta > 0$, at $\hat{\nu} = 4 c_P / \Delta + c_P$ one has
   $\frac{4 c_P}{\hat{\nu} - c_P} = \Delta > \frac{\Delta}{2}$ and
   $\frac{4 c_P}{\hat{\nu} - c_P} \le \frac{\Delta}{2} \iff \frac{8 c_P}{\Delta} + c_P \le \hat{\nu}$.
3. **Theorem 1, Eq. (41) and final expectation bound — Failure-event tail exponent $2 T^{2-\alpha}$ vs. $2 T^{1-\alpha}$**:
   Eq. (41) writes $\mathbb{P}(\mathcal{S}_T^c) \le 2 T^{1-\alpha}$, and the final step of the
   proof bounds the complement-event regret contribution by $T \mathbb{P}(\mathcal{S}_T^c)$, which
   multiplies to $2 T^{2-\alpha}$ rather than the $2 T^{1-\alpha}$ stated in Theorem 1.
   `Papers.arxiv_2603_22881.counterexample_theorem1_tail_exponent` verifies
   $T \cdot (2 T^{1-\alpha}) = 2 T^{2-\alpha} > 2 T^{1-\alpha}$ for all $T \ge 2$ and
   $\alpha \in \mathbb{R}$.

---

## Section-to-Module Mapping

| Source Section | Lean 4 Module | Contents |
| :--- | :--- | :--- |
| Sections 2.2–2.4, Section 3.1 & Section 5 | `Papers/arxiv_2603_22881/NetworkAndFormulation.lean` | Directed network topology and strict degree conventions ($d_j^{\texttt{in}}, d_j^{\texttt{out}}$); binary arm-access matrix $C \in \{0,1\}^{N \times K}$, accessible arm sets $\mathcal{K}_i$, arm-agent sets $\mathcal{V}^k$, generation mass $g^k = \lvert\mathcal{V}^k\rvert$, and Assumption 1 collective arm access $\bigcup_{i \in \mathcal{V}} \mathcal{K}_i = \mathcal{K}$; global and local optimal means $\mu^\star, \mu_i^\star$ (Eqs. (1)–(2)) and suboptimality gaps $\Delta_i^k = \mu_i^\star - \mu^k$; pull indicators $\gamma_i^k(t)$, pull counts $n_i^k(t), n^k(t)$ (Eq. (7)), cumulative rewards $s_i^k(t), s^k(t)$ (Eq. (8)), and regret notions $R_i(T), R(T)$ (Eqs. (3)–(4)); Remark 1 global regret decomposition and local gap sum identity; concrete 6-agent (`Fin 6`) strongly connected directed graph and 7-arm (`Fin 7`) partial access matrix from Section 5 (Figure 2, Eq. (44)). |
| Sections 3.2–3.4 & Section 4.1 | `Papers/arxiv_2603_22881/RatioConsensus.lean` | Out-degree column-stochastic weight matrix $P$ (Eq. (9)); proofs that $P \in \text{colStochastic ℝ V}$, $P$ is irreducible and primitive on any strongly connected directed graph (Assumption 3), $\rho(P) = 1$, existence and uniqueness of the positive right Perron eigenvector $\phi$, and rank-1 convergence $P^t \to \phi \mathbf{1}^\top$; running consensus recursion Eqs. (10a)–(10b), (18a)–(18b) and Remark 3 network sum preservation Eqs. (12a)–(12b); ratio-consensus auxiliary states $\hat{y}_i(t), \hat{u}_i^k(t)$ (Eqs. (13)–(14)), estimators $\hat{\mu}_i^k(t), \hat{\nu}_i^k(t), \hat{g}_i^k(t)$ (Eq. (11), Section 3.3), asymptotic ratio recovery $\hat{u}_i^k(t)/\hat{y}_i(t) \to g^k/N$ and $\hat{g}_i^k(t) \to g^k$, and A2C-UCB bonus $B_i^k(t)$, index $Q_i^k(t)$ (Eq. (16)), and Algorithm 1 arm-selection predicate `IsA2CUCBActionSeq`. |
| Sections 4.1–4.2 | `Papers/arxiv_2603_22881/TrackingAnalysis.lean` | Disagreement vector $e(t) = \hat{s}(t) - \phi \mathbf{1}^\top s(t)$ (Lemma 1, recursion Eq. (19)), zero-sum invariance $\mathbf{1}^\top e(t) = 0$, contraction on the zero-sum subspace, and Lemma 1 uniform tracking bound, quiet-input exponential decay, and direct Assumption 3 statement `dynamic_tracking_of_isStronglyConnected`; Perron-weighted vs. Perron-scaled cumulative rewards and pull counts (Eq. (24)), Lemma 2 repaired general tracking bound (`consensus_tracking_error_repaired`, `consensus_tracking_error_of_isStronglyConnected`), balanced-network specialization (`consensus_tracking_error_balanced`), and 3-node unbalanced strongly connected counterexample and literal disproof (`unbalancedThreeDigraph`, `counterexample_lemma2_unbalanced`, `disproof_lemma2_tracking_error`). |
| Sections 4.3–4.4 | `Papers/arxiv_2603_22881/RegretAnalysis.lean` | Two-sided Hoeffding inequality for the network-wide empirical mean (`hoeffding_networkEmpiricalMean`) and exact radius calibration (`two_mul_exp_neg_two_mul_sq`); concrete 2-agent stochastic bandit model (`twoAgentDigraph`, `twoAgentAccessMatrix`, `twoAgentProbMeasure`) and joint standing-hypothesis non-vacuity (`standing_hypotheses_nonvacuous`); formal refutation of Lemma 3 (`disproof_lemma3_ucb_bound`, `disproof_lemma3_ucb_bound_literal`); supporting counterexamples to broken steps in Lemma 4 and Theorem 1 (`counterexample_lemma4_optimal_pull_dominance`, `counterexample_lemma4_unshifted_threshold`, `counterexample_theorem1_tail_exponent`). |

---

## Statement-by-Statement Fidelity Table

| Source reference | Lean declaration(s) | Hypotheses: source vs Lean | Conclusion: source vs Lean | Definitions used | Fidelity rules checked | Verdict |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| Section 2.2 (network model) | `Papers.arxiv_2603_22881.inNeighbors`, `Papers.arxiv_2603_22881.outNeighbors`, `Papers.arxiv_2603_22881.closedInNeighbors`, `Papers.arxiv_2603_22881.closedOutNeighbors`, `Papers.arxiv_2603_22881.strictInDegree`, `Papers.arxiv_2603_22881.strictOutDegree`, `Papers.arxiv_2603_22881.ncard_closedOutNeighbors` | Source considers a directed graph $\mathcal{G} = (\mathcal{V}, \mathcal{E})$ on a finite agent set $\mathcal{V}$ with self-loops excluded from the strict neighborhoods $\mathcal{N}_j^{\texttt{in}}$, $\mathcal{N}_j^{\texttt{out}}$ and strict degrees $d_j^{\texttt{in}} = \lvert\mathcal{N}_j^{\texttt{in}}\rvert$, $d_j^{\texttt{out}} = \lvert\mathcal{N}_j^{\texttt{out}}\rvert$. Lean takes universe-polymorphic `{V : Type*}` (`[Fintype V]` for degree declarations) and `(G : Digraph V)` using `G.loopless`. | Source defines $\mathcal{N}_j^{\texttt{in}}$, $\mathcal{N}_j^{\texttt{out}}$, $d_j^{\texttt{in}}$, $d_j^{\texttt{out}}$, and closed neighborhoods $\mathcal{N}_i^{\texttt{out}} \cup \{i\}$ of size $1 + d_i^{\texttt{out}}$. Lean defines matching sets and degrees and proves `(closedOutNeighbors G i).ncard = 1 + strictOutDegree G i` and neighborhood reciprocity. | Canonical `Digraph V`, `Digraph.loopless`, `Digraph.inNeighborSet`, `Digraph.outNeighborSet`, `Digraph.inDegree`, and `Digraph.outDegree` from `PaperLib.Combinatorics.Digraph.Basic`. | Checked 1-to-1 binders, universe polymorphism on `V`, and non-vacuous instantiation on `edgeComputingDigraph` (`Fin 6`), `unbalancedThreeDigraph` (`Fin 3`), and `twoAgentDigraph` (`Fin 2`). | `FAITHFUL` |
| Section 2.3, Eqs. (1)–(2) (optimal means) | `Papers.arxiv_2603_22881.globalOptimalMean`, `Papers.arxiv_2603_22881.le_globalOptimalMean`, `Papers.arxiv_2603_22881.exists_globalOptimalArm`, `Papers.arxiv_2603_22881.localOptimalMean`, `Papers.arxiv_2603_22881.le_localOptimalMean_of_mem_accessibleArms`, `Papers.arxiv_2603_22881.exists_localOptimalArm`, `Papers.arxiv_2603_22881.localOptimalMean_le_globalOptimalMean`, `Papers.arxiv_2603_22881.suboptimalityGap`, `Papers.arxiv_2603_22881.suboptimalityGap_nonneg_of_mem_accessibleArms` | Source assumes finite arm set $\mathcal{K}$, nonempty accessible arm subsets $\mathcal{K}_i \subseteq \mathcal{K}$, and reward means $\mu^k \in \mathbb{R}$. Lean takes `[Fintype K]`, `(C : Matrix V K ℝ)`, `(μ : K → ℝ)`, and nonemptiness `(hi : (accessibleArms C i).Nonempty)` (or `[Nonempty K]`) for argmax existence and $\mu_i^\star \le \mu^\star$. | Source defines $\mu^\star := \max_{k \in \mathcal{K}} \mu^k$, $k^\star \in \arg\max_{k \in \mathcal{K}} \mu^k$, $\mu_i^\star := \max_{k \in \mathcal{K}_i} \mu^k$, and $\Delta_i^k := \mu_i^\star - \mu^k \ge 0$ for $k \in \mathcal{K}_i$. Lean defines all three quantities and proves upper-bound, attainment, and $\mu_i^\star \le \mu^\star$ lemmas. | `Finset.sup'` guarded by explicit `Finset.Nonempty` checks, `accessibleArms C i`, and `Matrix V K ℝ`. | Totalized supremum on empty finsets guarded by `if h : ...Nonempty`; evaluated concretely on `edgeComputingArmMeans` (`Fin 7`). | `FAITHFUL` |
| Section 2.3, Eqs. (3)–(4) & Remark 1 (regret decomposition) | `Papers.arxiv_2603_22881.localRegret`, `Papers.arxiv_2603_22881.networkRegret`, `Papers.arxiv_2603_22881.globalRegret`, `Papers.arxiv_2603_22881.constraintInducedLoss`, `Papers.arxiv_2603_22881.globalRegret_eq_constraintInducedLoss_add_networkRegret`, `Papers.arxiv_2603_22881.constraintInducedLoss_nonneg`, `Papers.arxiv_2603_22881.localRegret_eq_sum_suboptimalityGap_mul_localPullCount`, `Papers.arxiv_2603_22881.localRegret_eq_sum_sdiff_optimalArm`, `Papers.arxiv_2603_22881.localRegret_bounds` | Source defines $R_i(T)$, $R(T)$, and Remark 1's decomposition for any action profile $a_i(t) \in \mathcal{K}_i$ over horizon $T$. Lean takes `[Fintype K]`, `[Fintype V]`, `(C : Matrix V K ℝ)`, `(μ : K → ℝ)`, `(a : ℕ → V → K)`, `(T : ℕ)`, and `(ha : ∀ t < T, a t i ∈ accessibleArms C i)` for pull-count and $[0, T]$ bounds. | Source states $\sum_{i=1}^N \sum_{t=1}^T (\mu^\star - \mu^{a_i(t)}) = \sum_{i=1}^N T(\mu^\star - \mu_i^\star) + R(T)$ and $R_i(T) = \sum_{k \in \mathcal{K}_i \setminus \{k_i^\star\}} \Delta_i^k n_i^k(T) \in [0, T]$. Lean proves the exact algebraic decomposition, nonnegativity of constraint-induced loss, the pull-count gap identity, and $0 \le R_i(T) \le T$. | `localOptimalMean`, `globalOptimalMean`, `suboptimalityGap`, `localPullCount`, and `Finset.sum` over `Finset.range T`. | Verified 1-to-1 binders and concrete evaluation `constraintInducedLoss edgeComputingAccessMatrix edgeComputingArmMeans 1 = 2`. | `FAITHFUL` |
| Section 2.4, Eqs. (5)–(6), Assumptions 1 & 4 | `Papers.arxiv_2603_22881.IsBinaryAccessMatrix`, `Papers.arxiv_2603_22881.accessibleArms`, `Papers.arxiv_2603_22881.armAgents`, `Papers.arxiv_2603_22881.generationMass`, `Papers.arxiv_2603_22881.IsBinaryAccessMatrix.generationMass_eq_card_armAgents`, `Papers.arxiv_2603_22881.HasCollectiveArmAccess`, `Papers.arxiv_2603_22881.IsBinaryAccessMatrix.hasCollectiveArmAccess_iff_biUnion_accessibleArms`, `Papers.arxiv_2603_22881.pullIndicator`, `Papers.arxiv_2603_22881.sum_pullIndicator_eq_one` | Source defines binary matrix $C \in \{0,1\}^{N \times K}$, support $\mathcal{V}^k = \{i \in \mathcal{V} : C_{ik} = 1\}$, generation mass $g^k := \lvert\mathcal{V}^k\rvert \equiv \sum_{i \in \mathcal{V}} C_{ik}$, Assumption 1 ($\sum_{i \in \mathcal{V}} C_{ik} \ge 1 \iff \bigcup_{i=1}^N \mathcal{K}_i = \mathcal{K}$), and pull indicator $\gamma_i^k(t) = \mathbf{1}\{a_i(t) = k\}$. Lean takes `(C : Matrix V K ℝ)` with `(hC : IsBinaryAccessMatrix C)` where binary entries are used. | Lean proves $g^k = (\text{armAgents } C\ k).\text{card}$ for binary $C$, equivalence between $\forall k, 1 \le g^k$ and $\bigcup_i \mathcal{K}_i = \mathcal{K}$, and $\sum_{k \in \mathcal{K}} \gamma_i^k(t) = 1$. | Canonical `Matrix V K ℝ`, `Finset.filter`, and `Finset.biUnion`. | Verified on `edgeComputingAccessMatrix` and `twoAgentAccessMatrix`. | `FAITHFUL` |
| Section 3.1, Eqs. (7)–(8) (local and network pull counters and cumulative rewards) | `Papers.arxiv_2603_22881.localPullCount`, `Papers.arxiv_2603_22881.localPullCount_eq_sum`, `Papers.arxiv_2603_22881.networkPullCount`, `Papers.arxiv_2603_22881.localCumReward`, `Papers.arxiv_2603_22881.localCumReward_eq_sum`, `Papers.arxiv_2603_22881.localCumReward_bounds`, `Papers.arxiv_2603_22881.networkCumReward` | Source defines recursions $n_i^k(t) = n_i^k(t-1) + \gamma_i^k(t)$ with $n_i^k(0) = 0$ and $s_i^k(t) = s_i^k(t-1) + \gamma_i^k(t) r_i(t)$ with $s_i^k(0) = 0$, and network sums $n^k(t) = \sum_{i \in \mathcal{V}} n_i^k(t)$, $s^k(t) = \sum_{i \in \mathcal{V}} s_i^k(t)$. Lean takes `(a : ℕ → V → K)`, `(r : ℕ → V → ℝ)`, and `(hr : ∀ τ < t, 0 ≤ r τ i ∧ r τ i ≤ 1)` for `localCumReward_bounds`. | Lean defines the recursions and network aggregates and proves closed-form sum representations and $0 \le s_i^k(t) \le n_i^k(t)$ for $[0,1]$-bounded rewards. | `pullIndicator` and `Finset.sum` over `Finset.range t`. | Checked 0-indexed recursion alignment ($t$ steps in `Finset.range t`) and bounds. | `FAITHFUL` |
| Section 3.2, Eq. (9) & Assumption 3 (out-degree column-stochastic matrix & Perron eigenvector) | `Papers.arxiv_2603_22881.outDegreeWeightMatrix`, `Papers.arxiv_2603_22881.outDegreeWeightMatrix_mem_colStochastic`, `Papers.arxiv_2603_22881.isIrreducible_outDegreeWeightMatrix`, `Papers.arxiv_2603_22881.isPrimitive_outDegreeWeightMatrix`, `Papers.arxiv_2603_22881.perronRoot_eq_one_of_mem_colStochastic`, `Papers.arxiv_2603_22881.existsUnique_perronVec`, `Papers.arxiv_2603_22881.perronVec`, `Papers.arxiv_2603_22881.tendsto_pow_colStochastic_isPrimitive` | Source defines $p_{ji} = 1/(1 + d_i^{\texttt{out}})$ for $j \in \mathcal{N}_i^{\texttt{out}} \cup \{i\}$ and $0$ otherwise on a strongly connected digraph $\mathcal{G}$ (Assumption 3), yielding a column-stochastic primitive matrix $P$ with unique right Perron–Frobenius eigenvector $\phi \in \mathbb{R}_{>0}^N$ satisfying $P \phi = \phi$, $\mathbf{1}^\top \phi = 1$, and $P^t \to \phi \mathbf{1}^\top$. Lean takes `[Fintype V]`, `[DecidableEq V]`, `[Nonempty V]`, and `(hG : G.IsStronglyConnected)`. | Lean proves `outDegreeWeightMatrix G ∈ colStochastic ℝ V`, `(outDegreeWeightMatrix G).IsIrreducible`, `(outDegreeWeightMatrix G).IsPrimitive`, `P.perronRoot = 1`, unique $\phi > 0$ with $\sum_i \phi_i = 1$ and $P *ᵥ \phi = \phi$, and `Tendsto (fun t ↦ P ^ t) atTop (𝓝 (vecMulVec φ 1))`. | Canonical `Matrix.colStochastic`, `Matrix.rowStochastic`, `Matrix.IsIrreducible`, `Matrix.IsPrimitive`, `Matrix.perronRoot`, and `Matrix.vecMulVec` from `Mathlib` and `PaperLib`. | Division by $1 + d_i^{\texttt{out}} > 0$ is always nonzero; verified on `edgeComputingDigraph`, `unbalancedThreeDigraph`, and `twoAgentDigraph`. | `FAITHFUL` |
| Section 3.2, Eqs. (10a)–(12b), Section 4, Eqs. (18a)–(18b) & Remark 3 (running consensus and sum preservation) | `Papers.arxiv_2603_22881.runningConsensusFrom`, `Papers.arxiv_2603_22881.runningConsensus`, `Papers.arxiv_2603_22881.runningConsensusFrom_eq_pow_add_sum`, `Papers.arxiv_2603_22881.sum_runningConsensusFrom_eq`, `Papers.arxiv_2603_22881.sum_runningConsensus_eq`, `Papers.arxiv_2603_22881.rewardEstimate`, `Papers.arxiv_2603_22881.pullEstimate`, `Papers.arxiv_2603_22881.sum_rewardEstimate_eq_networkCumReward`, `Papers.arxiv_2603_22881.sum_pullEstimate_eq_networkPullCount`, `Papers.arxiv_2603_22881.empiricalMeanEstimate`, `Papers.arxiv_2603_22881.empiricalMeanEstimate_of_one_le` | Source defines $\hat{s}^k(t+1) = P \hat{s}^k(t) + r^k(t)$, $\hat{n}^k(t+1) = P \hat{n}^k(t) + \gamma^k(t)$ with zero initialization, $\hat{\mu}_i^k(t) = \hat{s}_i^k(t)/\max(\hat{n}_i^k(t), 1)$, and states conservation $\sum_{i \in \mathcal{V}} \hat{s}_i^k(t) = \sum_{\tau=1}^t \sum_{i \in \mathcal{V}} \gamma_i^k(\tau) r_i(\tau)$ and $\sum_{i \in \mathcal{V}} \hat{n}_i^k(t) = \sum_{\tau=1}^t \sum_{i \in \mathcal{V}} \gamma_i^k(\tau)$ for column-stochastic $P$. Lean takes `(hP : P ∈ colStochastic ℝ V)`. | Lean proves the convolution formula and exact global sum preservation for general running consensus and for `rewardEstimate` and `pullEstimate`. | `Matrix.colStochastic`, `networkCumReward`, `networkPullCount`, and `max (pullEstimate P a k t i) 1`. | Denominator in `empiricalMeanEstimate` is guarded by `max _ 1` matching Eq. (11) verbatim. | `FAITHFUL` |
| Section 3.3, Eqs. (13)–(14) & Section 3.4, Eq. (16) / Algorithm 1 (auxiliary ratio consensus, generation-mass recovery, and A2C-UCB index) | `Papers.arxiv_2603_22881.auxWeight`, `Papers.arxiv_2603_22881.sum_auxWeight_eq_card`, `Papers.arxiv_2603_22881.auxWeight_pos`, `Papers.arxiv_2603_22881.accessEstimate`, `Papers.arxiv_2603_22881.sum_accessEstimate_eq_generationMass`, `Papers.arxiv_2603_22881.globalPullEstimate`, `Papers.arxiv_2603_22881.generationMassEstimate`, `Papers.arxiv_2603_22881.tendsto_auxWeight`, `Papers.arxiv_2603_22881.tendsto_accessEstimate`, `Papers.arxiv_2603_22881.tendsto_accessEstimate_div_auxWeight`, `Papers.arxiv_2603_22881.tendsto_generationMassEstimate`, `Papers.arxiv_2603_22881.ucbBonus`, `Papers.arxiv_2603_22881.ucbIndex`, `Papers.arxiv_2603_22881.IsA2CUCBActionSeq` | Source defines $\hat{y}(t+1) = P \hat{y}(t)$ with $\hat{y}(0) = \mathbf{1}$, $\hat{u}^k(t+1) = P \hat{u}^k(t)$ with $\hat{u}_i^k(0) = C_{ik}$, $\hat{\nu}_i^k(t) = N \hat{n}_i^k(t)/\hat{y}_i(t)$, $\hat{g}_i^k(t) = N \hat{u}_i^k(t)/\hat{y}_i(t)$, states $\hat{u}_i^k(t)/\hat{y}_i(t) \to g^k/N$ and $\hat{g}_i^k(t) \to g^k$ for primitive column-stochastic $P$, and defines $B_i^k(t) = \sqrt{\alpha \log(t \hat{g}_i^k(t))/\hat{\nu}_i^k(t)}$, $Q_i^k(t) = \hat{\mu}_i^k(t) + B_i^k(t)$, and Algorithm 1 arm selection $a_i(t) \in \arg\max_{k \in \mathcal{K}_i} Q_i^k(t)$. Lean takes `(hP : P ∈ colStochastic ℝ V)` and `(hprim : P.IsPrimitive)`. | Lean proves $\hat{y}_i(t) > 0$, $\sum_i \hat{y}_i(t) = N$, $\sum_i \hat{u}_i^k(t) = g^k$, $\hat{y}_i(t) \to N \phi_i$, $\hat{u}_i^k(t) \to g^k \phi_i$, $\hat{u}_i^k(t)/\hat{y}_i(t) \to g^k/N$, and $\hat{g}_i^k(t) \to g^k$ as $t \to \infty$, and defines `ucbBonus`, `ucbIndex`, and `IsA2CUCBActionSeq`. | `perronVec`, `Filter.Tendsto`, `Real.sqrt`, `Real.log`, and `accessibleArms`. | Limit division justified via `perronVec_pos` ($\phi_i > 0$) and `Fintype.card_ne_zero`; `IsA2CUCBActionSeq` verified non-vacuously in `standing_hypotheses_nonvacuous`. | `FAITHFUL` |
| Section 4.1, Lemma 1 & Eq. (19) (dynamic tracking of running ratio consensus) | `Papers.arxiv_2603_22881.cumInput`, `Papers.arxiv_2603_22881.disagreementVec`, `Papers.arxiv_2603_22881.disagreementVec_succ`, `Papers.arxiv_2603_22881.sum_disagreementVec_zero_eq_zero`, `Papers.arxiv_2603_22881.disagreementVec_eq_pow_add_sum`, `Papers.arxiv_2603_22881.exists_disagreement_contraction_of_isPrimitive`, `Papers.arxiv_2603_22881.trackingConstant`, `Papers.arxiv_2603_22881.trackingConstant_pos_of_nontrivial`, `Papers.arxiv_2603_22881.norm_disagreementVec_le_geom_sum`, `Papers.arxiv_2603_22881.dynamic_tracking_uniform_bound`, `Papers.arxiv_2603_22881.dynamic_tracking_exponential_decay`, `Papers.arxiv_2603_22881.dynamic_tracking_of_isStronglyConnected` | Source assumes strongly connected digraph $\mathcal{G}$ on $N \ge 2$ agents (Assumption 3) with out-degree matrix $P$, right Perron vector $\phi$ ($P \phi = \phi$, $\mathbf{1}^\top \phi = 1$), $\hat{s}(0) = 0$, and $[0,1]$-bounded innovations (or $r(t) = 0$ for $t \ge t_0$). Lean proves existence of contraction constants $\sigma > 0, \rho \in (0,1)$ and $c_P > 0$ directly from `[Nontrivial V]` and `hG : G.IsStronglyConnected` (`dynamic_tracking_of_isStronglyConnected`) as well as general zero-sum initial conditions. | Source proves $e(t+1) = P e(t) + (I - \phi \mathbf{1}^\top) r(t)$ (Eq. (19)), $\mathbf{1}^\top e(t) = 0$, $\lVert e(t)\rVert_\infty \le \sigma \rho^t \lVert e(0)\rVert_\infty + \sigma \lVert I - \phi \mathbf{1}^\top\rVert_\infty \frac{1-\rho^t}{1-\rho} \le c_P$ (Eqs. (22)–(23)), and exponential decay to $0$ when $r(t) = 0$ for $t \ge t_0$. Lean proves all four statements in full. | `Matrix.Norms.Operator` ($\ell_\infty$ operator norm), `vecMulVec`, `runningConsensusFrom`, and `Filter.Tendsto`. | Contraction constants $(\sigma, \rho)$ and strict positivity $c_P > 0$ are derived unconditionally from `G.IsStronglyConnected` and `[Nontrivial V]`. | `FAITHFUL` |
| Section 4.2, Lemma 2 (consensus tracking error, Eqs. (24)–(25)) | `Papers.arxiv_2603_22881.weightedCumReward`, `Papers.arxiv_2603_22881.weightedPullCount`, `Papers.arxiv_2603_22881.weightedEmpiricalMean`, `Papers.arxiv_2603_22881.perronScaledReward`, `Papers.arxiv_2603_22881.perronScaledPull`, `Papers.arxiv_2603_22881.networkEmpiricalMean`, `Papers.arxiv_2603_22881.perronScaled_eq_weighted_of_uniform`, `Papers.arxiv_2603_22881.rewardEstimate_tracking_bound`, `Papers.arxiv_2603_22881.pullEstimate_tracking_bound`, `Papers.arxiv_2603_22881.consensus_tracking_error_repaired`, `Papers.arxiv_2603_22881.consensus_tracking_error_balanced`, `Papers.arxiv_2603_22881.consensus_tracking_error_of_isStronglyConnected`, `Papers.arxiv_2603_22881.unbalancedThreeDigraph`, `Papers.arxiv_2603_22881.counterexample_lemma2_unbalanced`, `Papers.arxiv_2603_22881.disproof_lemma2_tracking_error` | Source states $\lvert\hat{\mu}_i^k(t) - \bar{\mu}^k(t)\rvert \le 2 c_P / (\bar{n}^k(t) - c_P)$ where $\bar{s}^k(t) = \sum_{j \in \mathcal{V}} \phi_j s_j^k(t)$ and $\bar{n}^k(t) = \sum_{j \in \mathcal{V}} \phi_j n_j^k(t)$ (Eq. (24)), conflating agent $i$'s Perron entry $\phi_i$ in Lemma 1 ($\phi_i \sum_j s_j^k(t)$) with the generating agent's entry $\phi_j$. Lean requires `c_P + 1 ≤ perronScaledPull φ a k t i` (or `weightedPullCount φ a k t` when $\phi_j = 1/N$). | Lean refutes the literal bound on unbalanced strongly connected networks (`disproof_lemma2_tracking_error`, `counterexample_lemma2_unbalanced`), proves the sharp repaired bound $\lvert\hat{\mu}_i^k(t) - \mu_{\mathrm{emp}}^k(t)\rvert \le 2 c_P / (\phi_i n^k(t) - c_P)$ for any strongly connected digraph (`consensus_tracking_error_of_isStronglyConnected`, `consensus_tracking_error_repaired`), and proves the paper's exact formula on balanced networks (`consensus_tracking_error_balanced`). | `empiricalMeanEstimate`, `networkEmpiricalMean`, `weightedEmpiricalMean`, `perronScaledPull`, `weightedPullCount`, `trackingConstant`, `unbalancedThreeDigraph`. | Discrepancy documented in `## Formalization Notes` with literal disproof `disproof_lemma2_tracking_error` on a 3-node strongly connected digraph satisfying all paper assumptions. | `REPAIRED (with literal disproof)` |
| Section 3.4, Eq. (15) & Section 4.3, Lemma 3 (Hoeffding concentration & A2C-UCB confidence bound, Eq. (28)) | `Papers.arxiv_2603_22881.hoeffding_networkEmpiricalMean`, `Papers.arxiv_2603_22881.two_mul_exp_neg_two_mul_sq`, `Papers.arxiv_2603_22881.standing_hypotheses_nonvacuous`, `Papers.arxiv_2603_22881.disproof_lemma3_ucb_bound`, `Papers.arxiv_2603_22881.disproof_lemma3_ucb_bound_literal` | Source claims that for any $\alpha > 1$ and horizon $T$, Eq. (28) holds uniformly for all $0 \le t \le T$ with probability at least $1 - 2 T^{1-\alpha}$. Lean constructs a concrete 2-agent balanced strongly connected stochastic bandit model (`twoAgentDigraph`, `twoAgentAccessMatrix`, `twoAgentProbMeasure`) satisfying all standing hypotheses (`standing_hypotheses_nonvacuous`). | Lean proves the sound Hoeffding inequality (`hoeffding_networkEmpiricalMean`) and radius calibration (`two_mul_exp_neg_two_mul_sq`), and formally refutes Lemma 3 under standard Lean axioms for every $\alpha > 1$, every $c_P > 0$, and every burn-in $t_0 \in \mathbb{N}$ (`disproof_lemma3_ucb_bound`, `disproof_lemma3_ucb_bound_literal`). | Canonical `MeasureTheory.Measure`, `Measure.infinitePi`, `ProbabilityTheory.iIndepFun`, `ProbabilityTheory.HasSubgaussianMGF`, `ucbBonus`, `empiricalMeanEstimate`, `weightedPullCount`, `globalPullEstimate`. | All standing hypotheses jointly verified in `standing_hypotheses_nonvacuous`; witness time $t_1 \ge \max(t_0, 1)$ has strictly positive denominators and logarithm arguments, avoiding all totalization artifacts. Documented in `## Formalization Notes`. | `REFUTED` |
| Section 4.4, Lemma 4 (upper bound on suboptimal pulls, Eq. (36)) | No conditional wrapper (depends on refuted Lemma 3); supporting broken-step counterexamples: `Papers.arxiv_2603_22881.counterexample_lemma4_optimal_pull_dominance`, `Papers.arxiv_2603_22881.counterexample_lemma4_unshifted_threshold` | Lemma 4 conditions directly on the uniform confidence event of refuted Lemma 3 and invokes the false dominance step $\hat{\nu}_i^{k_i^\star}(t) \ge \hat{\nu}_i^k(t)$ (Eq. (39)) and unshifted threshold $4 c_P / \Delta_i^k$ (Eq. (36)). | Omitted as a positive theorem (no conditional wrapper emitted); independent counterexamples refute both additional broken proof steps under standard Lean axioms (`## Formalization Notes` §3). | `globalPullEstimate`, `suboptimalityGap`, `localOptimalMean`, `accessibleArms`. | Omitted because it depends strictly on refuted Lemma 3; supporting counterexamples verified on a 3-agent strongly connected heterogeneous network. | `DOWNSTREAM_OF_REFUTED (depends on refuted Lemma 3)` |
| Section 4.4, Theorem 1 (expected sublinear regret) | No conditional wrapper (depends on refuted Lemma 3 & Lemma 4); supporting broken-step counterexample: `Papers.arxiv_2603_22881.counterexample_theorem1_tail_exponent` | Theorem 1's proof invokes refuted Lemma 3 ($\mathbb{P}(\mathcal{S}_T^c) \le 2 T^{1-\alpha}$, Eq. (41)) and Lemma 4, and also drops a factor of $T$ when passing from $T \mathbb{P}(\mathcal{S}_T^c)$ to $2 T^{1-\alpha}$. | Omitted as a positive theorem (no conditional wrapper emitted); `counterexample_theorem1_tail_exponent` verifies $T \cdot 2 T^{1-\alpha} = 2 T^{2-\alpha} > 2 T^{1-\alpha}$ for all $T \ge 2$ (`## Formalization Notes` §3). | `Real.rpow`. | Omitted because it depends strictly on refuted Lemma 3 and Lemma 4. | `DOWNSTREAM_OF_REFUTED (depends on refuted Lemma 3)` |
| Section 5, Eq. (44) & Figure 2 (edge-computing simulation setup) | `Papers.arxiv_2603_22881.edgeComputingDigraph`, `Papers.arxiv_2603_22881.isStronglyConnected_edgeComputingDigraph`, `Papers.arxiv_2603_22881.edgeComputingAccessMatrix`, `Papers.arxiv_2603_22881.isBinaryAccessMatrix_edgeComputingAccessMatrix`, `Papers.arxiv_2603_22881.hasCollectiveArmAccess_edgeComputingAccessMatrix`, `Papers.arxiv_2603_22881.edgeComputingArmMeans`, `Papers.arxiv_2603_22881.edgeComputingArmMeans_properties` | Source defines a 6-agent directed network $\mathcal{G}$ (Figure 2), a $6 \times 7$ binary arm-access matrix $C$, and a 7-arm mean vector $\bm{\mu} = [0.9, 0.8, 0.6, 0.5, 0.3, 0.2, 0.1]$ (Eq. (44)). Lean defines `edgeComputingDigraph : Digraph (Fin 6)`, `edgeComputingAccessMatrix : Matrix (Fin 6) (Fin 7) ℝ`, and `edgeComputingArmMeans : Fin 7 → ℝ`. | Lean proves `edgeComputingDigraph.IsStronglyConnected`, `IsBinaryAccessMatrix edgeComputingAccessMatrix`, `HasCollectiveArmAccess edgeComputingAccessMatrix`, $0 \le \mu^k \le 1$, $\mu^\star = 9/10$, and per-step constraint-induced loss `constraintInducedLoss edgeComputingAccessMatrix edgeComputingArmMeans 1 = 2`. | `Digraph (Fin 6)`, `Digraph.IsStronglyConnected`, `Matrix (Fin 6) (Fin 7) ℝ`, `globalOptimalMean`, `localOptimalMean`, `constraintInducedLoss`. | Checked directly against Figure 2 and Eq. (44); concrete intended-domain witness verifying joint satisfiability of all network, access-matrix, and reward-mean hypotheses. | `FAITHFUL` |
