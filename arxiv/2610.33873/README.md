# Formalization of `arXiv:2610.33873v1`

## Formalization Notes

The notes below record four discrepancies identified during formalization of Carlos Daniel Tamayo-Castro, Aldo Ramirez-Arellano, and Juan Bory-Reyes, *Exploring topological features of a complex network of prime factors and composite numbers*, `arXiv:2610.33873v1` (`apssamp.tex`). Each item is accompanied by compiling Lean counterexamples on genuine carriers and sharp amended statements.

### 1. Cross-Part vs. Within-Part Edge Condition in the Bipartite Network Definition (Section II.A, line 155)

- **Source location**: `apssamp.tex`, Section II.A ("Complex Networks", Definition 2, line 155), `arXiv:2610.33873v1`.
- **Note**: The prose states that a bipartite network has node set $\mathcal{N} = \mathcal{N}_1 \sqcup \mathcal{N}_2$ with no edges $\{i, j\} \in \mathcal{E}$ where $i \in \mathcal{N}_1$ and $j \in \mathcal{N}_2$. Taken literally, forbidding edges between $\mathcal{N}_1$ and $\mathcal{N}_2$ rather than edges with both endpoints in $\mathcal{N}_1$ or both endpoints in $\mathcal{N}_2$ disconnects any two nonempty parts covering a connected graph.
- **Formal counterexample**: In [`Network.lean`](Papers/arxiv_2610_33873/Network.lean), `Papers.arxiv_2610_33873.not_exists_nonempty_disjoint_cover_no_cross_edges` and `Papers.arxiv_2610_33873.not_exists_nonempty_cover_no_cross_edges` prove that no connected graph with at least two vertices admits two nonempty vertex subsets covering all vertices with zero cross-part edges; `Papers.arxiv_2610_33873.not_exists_nonempty_cover_no_cross_edges_primeFactorGraph` specializes this to $R(N)$ for every $N \ge 4$.
- **Amended statement and proof**: In [`Network.lean`](Papers/arxiv_2610_33873/Network.lean), `Papers.arxiv_2610_33873.isBipartiteWith_primeFactorGraph` and `Papers.arxiv_2610_33873.isBipartite_primeFactorGraph` establish the intended bipartition of $R(N)$ into prime vertices (`primePart N`) and composite vertices (`compositePart N`) via Mathlib's `SimpleGraph.IsBipartiteWith` and `SimpleGraph.IsBipartite`.

### 2. Unconditional Diameter $\mathrm{diam}(R(N)) = 5$ at $N \le 9$ and $N = 21$ (Section III.A, Theorem 5, lines 282–284)

- **Source location**: `apssamp.tex`, Section III.A, Theorem 5 (`\label{TheoDiam5}`, lines 282–284), `arXiv:2610.33873v1`.
- **Note**: Theorem 5 states that $\mathrm{diam}(R(N)) = 5$ for every $N \in \mathbb{N}$. For $N \le 9$, $R(N)$ is either empty ($N \le 3$, diameter $0$) or has diameter at most $4$ ($\mathrm{diam}(R(N)) \le 3$ for $4 \le N \le 8$ and $\mathrm{diam}(R(9)) = 4$). Moreover, even for $N = 21 \ge 10$, there is no prime in $(21/3, 21/2] = (7, 10.5]$ (matching the excluded case $N \ne 21$ in Lemma 1), and every composite $m \le 21$ is divisible by $2$ or $3$ with $3 \cdot 7 = 21$, giving $\mathrm{diam}(R(21)) = 4 < 5$.
- **Formal counterexample**: In [`ConnectivityAndDiameter.lean`](Papers/arxiv_2610_33873/ConnectivityAndDiameter.lean), `Papers.arxiv_2610_33873.diam_primeFactorGraph_lt_five_of_le_nine`, `Papers.arxiv_2610_33873.diam_primeFactorGraph_nine` ($\mathrm{diam}(R(9)) = 4$), and `Papers.arxiv_2610_33873.diam_primeFactorGraph_twenty_one` ($\mathrm{diam}(R(21)) = 4$) prove that $\mathrm{diam}(R(N)) < 5$ in every excluded case.
- **Amended statement and proof**: In [`ConnectivityAndDiameter.lean`](Papers/arxiv_2610_33873/ConnectivityAndDiameter.lean), `Papers.arxiv_2610_33873.diam_primeFactorGraph_eq_five` and `Papers.arxiv_2610_33873.diam_primeFactorGraph_eq_five_iff` prove the exact characterization $\mathrm{diam}(R(N)) = 5 \iff N \ge 10 \land N \ne 21$.

### 3. Unconditional Minimal Diameter $\mathrm{diam}(R'(N)) = 4$ at $N \le 8$ (Section III.A, Theorem 8, lines 342–344)

- **Source location**: `apssamp.tex`, Section III.A, Theorem 8 (lines 342–344), `arXiv:2610.33873v1`.
- **Note**: Theorem 8 states that $\mathrm{diam}(R'(N)) = 4$ without a lower bound on $N$ (whereas the abstract qualifies "as long as the network is large enough"). For $N \le 8$, $9 \notin V(R'(N))$ and every composite integer $m \le 8$ is even, so every vertex is adjacent or equal to $2$ and $\mathrm{diam}(R'(N)) \le 2 < 4$.
- **Formal counterexample**: In [`ConnectivityAndDiameter.lean`](Papers/arxiv_2610_33873/ConnectivityAndDiameter.lean), `Papers.arxiv_2610_33873.diam_reducedGraph_lt_four_of_le_eight` and `Papers.arxiv_2610_33873.diam_reducedGraph_eight` ($\mathrm{diam}(R'(8)) = 2$) verify $\mathrm{diam}(R'(N)) < 4$ for all $N \le 8$.
- **Amended statement and proof**: In [`ConnectivityAndDiameter.lean`](Papers/arxiv_2610_33873/ConnectivityAndDiameter.lean), `Papers.arxiv_2610_33873.diam_reducedGraph_eq_four` and `Papers.arxiv_2610_33873.diam_reducedGraph_eq_four_iff` prove the exact characterization $\mathrm{diam}(R'(N)) = 4 \iff N \ge 9$.

### 4. $q$-Logarithmic Representation in the Tsallis Entropy Formula (Section III.B, Equation 3, line 411)

- **Source location**: `apssamp.tex`, Section III.B, Equation (3) (`\label{tsallisentropy}`, line 411), `arXiv:2610.33873v1`.
- **Note**: Equation (3) writes
  $$T_q = \lim_{t \to -1} D^t_q \sum_{i=1}^N p_i^{-t} = -\sum_{i=1}^N p_i \ln_q p_i,$$
  where $\ln_q(x) = (x^{1-q} - 1)/(1 - q)$. While the Jackson $q$-derivative limit at $t \to -1$ evaluates to $T_q = (1 - \sum_{i=1}^N p_i^q)/(q - 1)$, expanding $-\sum_{i=1}^N p_i \ln_q p_i = -\sum_{i=1}^N p_i (p_i^{1-q} - 1)/(1 - q) = (1 - \sum_{i=1}^N p_i^{2-q})/(1 - q)$ yields the dual-order Tsallis entropy $T_{2-q}$ rather than $T_q$ whenever $q \ne 1$ on non-degenerate distributions.
- **Formal counterexample**: In [`EntropyAndBoxCovering.lean`](Papers/arxiv_2610_33873/EntropyAndBoxCovering.lean), `Papers.arxiv_2610_33873.not_neg_sum_mul_qLogReal_eq_tsallisEntropy` exhibits the uniform probability distribution on `Fin 2` at $q = 2$, where $-\sum_i p_i \ln_2 p_i = 1 \ne 1/2 = T_2(p)$.
- **Amended statement and proof**: In [`EntropyAndBoxCovering.lean`](Papers/arxiv_2610_33873/EntropyAndBoxCovering.lean), `Papers.arxiv_2610_33873.tendsto_jacksonDeriv_sum_rpow_neg_at_neg_one` proves the Jackson $q$-derivative limit equals `InformationTheory.tsallisEntropy q p`, `Papers.arxiv_2610_33873.tsallisEntropy_eq_neg_sum_rpow_qLogReal` proves the exact representation $T_q(p) = -\sum_{i=1}^N p_i^q \ln_q p_i$, and `Papers.arxiv_2610_33873.neg_sum_mul_qLogReal_eq_tsallisEntropy_two_sub` proves $-\sum_{i=1}^N p_i \ln_q p_i = T_{2-q}(p)$.

## Source & Attribution

- **Title**: *Exploring topological features of a complex network of prime factors and composite numbers*
- **Author(s)**: Carlos Daniel Tamayo-Castro, Aldo Ramirez-Arellano, Juan Bory-Reyes
- **Copyright**: Copyright © 2026 Carlos Daniel Tamayo-Castro, Aldo Ramirez-Arellano, Juan Bory-Reyes (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.33873 (`arXiv:2610.33873v1`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, algorithms, lemmas, and theorems of `arXiv:2610.33873v1` (`apssamp.tex`) in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms or external theorem pillars.

- **Graph, number-theoretic, and information-theoretic carriers**:
  - The bipartite prime-factor network $R(N)$ and its reduced sub-network $R'(N)$ are defined on subtypes of `Finset ℕ` (`Node N` and `ReducedNode N`) as `SimpleGraph` structures (`primeFactorGraph N` and `reducedGraph N`), using Mathlib's `SimpleGraph.IsBipartiteWith`, `SimpleGraph.Connected`, `SimpleGraph.edist`, and `SimpleGraph.diam`.
  - Prime counting (`Nat.primeCounting`, `Nat.primesLE`), prime powers (`IsPrimePow`), the Fundamental Theorem of Arithmetic, the Sieve of Eratosthenes, and explicit Rosser–Schoenfeld bounds are formalized directly on `ℕ` and `ℝ`.
  - Discrete Shannon entropy (`InformationTheory.finiteShannonEntropy`), Tsallis $q$-entropy (`InformationTheory.tsallisEntropy`), and $q$-logarithms (`InformationTheory.qLog`) are bridged to `ProbabilityTheory.IsProbDist` on graph box coverings (`IsBoxCovering`).
- **Sharp thresholds and formalization notes repairs**:
  - Exact boundary conditions are established for the diameter theorems: $\mathrm{diam}(R'(N)) = 4 \iff N \ge 9$ (`diam_reducedGraph_eq_four_iff`), $\mathrm{diam}(R(N)) = 5 \iff N \ge 10 \land N \ne 21$ (`diam_primeFactorGraph_eq_five_iff`), and Algorithm 3 isolating primes $\le \sqrt{N}$ on $R(N)$ for all $N \ge 6$ (`noDisconnectionAlgo_primeFactorGraph`). Four minor discrepancies in the preprint are documented with compiling counterexamples and amended statements in `## Formalization Notes`.
- **Computational experiments**:
  - Empirical simulation plots for $N \in [250, 64000]$ (Figures 2–3 and numerical ratios reported for Algorithm 2) are outside deductive theorem scope; the worked $R(10)$ example (Figure 1 and Table 1) is verified directly in [`EntropyAndBoxCovering.lean`](Papers/arxiv_2610_33873/EntropyAndBoxCovering.lean).

## Module Structure

| Module | Contents |
|:--- |:--- |
| [`Papers.arxiv_2610_33873.Network`](Papers/arxiv_2610_33873/Network.lean) | Vertex carrier `primeFactorNodes N` / `Node N`, adjacency `primeFactorGraph N`, bipartition into primes and composites, and normalized multiplicity edge weights summing to `1` |
| [`Papers.arxiv_2610_33873.BoundaryAndReduced`](Papers/arxiv_2610_33873/BoundaryAndReduced.lean) | Exact prime and composite vertex degrees, degree-one boundary node characterization and cardinality (`card_boundaryNodes_primeFactorGraph`), and reduced sub-network $R'(N)$ |
| [`Papers.arxiv_2610_33873.PrimePrelims`](Papers/arxiv_2610_33873/PrimePrelims.lean) | Divisor characterization of primes, strictly-increasing prime-power list Fundamental Theorem of Arithmetic, Sieve of Eratosthenes, strict Rosser–Schoenfeld bounds, and prime-in-$(N/3, N/2]$ lemma |
| [`Papers.arxiv_2610_33873.ConnectivityAndDiameter`](Papers/arxiv_2610_33873/ConnectivityAndDiameter.lean) | Connectivity of $R'(N)$ and $R(N)$ for $N \ge 4$, exact diameter $4$ of $R'(N)$ for $N \ge 9$, exact diameter $5$ of $R(N)$ for $N \ge 10$ with $N \ne 21$, and small-$N$ / $N = 21$ counterexamples |
| [`Papers.arxiv_2610_33873.RelevantNodes`](Papers/arxiv_2610_33873/RelevantNodes.lean) | Classical disconnection algorithm (Algorithm 1) and proof that on $R(N)$ it returns all primes $\le N/2$ in increasing order (Theorem 7) |
| [`Papers.arxiv_2610_33873.RelevantNodesRefined`](Papers/arxiv_2610_33873/RelevantNodesRefined.lean) | Weighted Degree Difference algorithm (Algorithm 2), No Disconnection algorithm (Algorithm 3), simultaneous removal connectivity, and exact primes-$\le \sqrt{N}$ characterization on $R(N)$ for $N \ge 6$ |
| [`Papers.arxiv_2610_33873.EntropyAndBoxCovering`](Papers/arxiv_2610_33873/EntropyAndBoxCovering.lean) | Derivative limits for Shannon and Tsallis entropies (Equations 1–3), $q$-logarithm identities and Equation 3 counterexample/repair, graph box coverings, entropic index $q_\varepsilon$ (Equation 4), information dimension (Equations 5–6), and worked $R(10)$ verification (Figure 1 and Table 1) |
| [`Papers.arxiv_2610_33873`](Papers/arxiv_2610_33873/) | Umbrella module re-exporting all seven submodules |

## Source Correspondence

| Source item (`apssamp.tex`, `arXiv:2610.33873v1`) | Lean declaration(s) | File |
|:--- |:--- |:--- |
| Section II.A, Definition 2 (Bipartite Network) | `isBipartiteWith_primeFactorGraph`, `isBipartite_primeFactorGraph` | `Network.lean` |
| Section II.A, Definitions 3–4, 6 (Diameter, Degree, Boundary Nodes) | `SimpleGraph.diam`, `SimpleGraph.degree`, `IsBoundaryNode` | `BoundaryAndReduced.lean` |
| Section II.A, Algorithm 1 | `disconnectionSortedList`, `disconnectionRelevantNodes`, `disconnectionAlgoPrunedAux_eq` | `RelevantNodes.lean` |
| Section II.B, Definition 7 & Theorem 1 (Fundamental Theorem of Arithmetic) | `prime_iff_divisors`, `fundamentalTheoremOfArithmetic` | `PrimePrelims.lean` |
| Section II.B, Theorem 2 (Sieve of Eratosthenes) | `eratosthenesStep`, `eratosthenesSieve`, `mem_eratosthenesSieve_iff` | `PrimePrelims.lean` |
| Section II.B, Theorem 3 (`\label{TheoEstPrim}`, Rosser–Schoenfeld bounds) | `div_log_lt_primeCounting`, `primeCounting_lt_125506_mul_div_log` | `PrimePrelims.lean` |
| Section III, opening ($R(N)$ and normalized edge weights) | `primeFactorNodes`, `Node`, `primeFactorGraph`, `edgeWeight`, `sum_neighborFinset_edgeWeight_eq_one` | `Network.lean` |
| Section III.A, Theorem 4 (`\label{TheoConectNet}`, connectivity of $R(N)$ and $R'(N)$) | `connected_reducedGraph`, `connected_primeFactorGraph` | `ConnectivityAndDiameter.lean` |
| Section III.A, Lemma 1 (`\label{LemPriN3N2}`, prime in $(N/3, N/2]$) | `exists_prime_in_interval`, `primeCounting_div_three_lt_div_two` | `PrimePrelims.lean` |
| Section III.A, Theorem 5 (`\label{TheoDiam5}`, $\mathrm{diam}(R(N)) = 5$) | `diam_primeFactorGraph_eq_five`, `diam_primeFactorGraph_eq_five_iff` | `ConnectivityAndDiameter.lean` |
| Section III.A, Theorem 6 (Network Boundary Nodes) | `isBoundaryNode_primeFactorGraph_iff`, `card_boundaryNodes_primeFactorGraph` | `BoundaryAndReduced.lean` |
| Section III.A, Theorem 7 | `disconnectionRelevantNodes_primeFactorGraph`, `mem_disconnectionRelevantNodes_primeFactorGraph_iff` | `RelevantNodes.lean` |
| Section III.A, Theorem 8 (Minimal Diameter $\mathrm{diam}(R'(N)) = 4$) | `diam_reducedGraph_eq_four`, `diam_reducedGraph_eq_four_iff` | `ConnectivityAndDiameter.lean` |
| Section III.B, Algorithm 2 (`\label{AlgoWeighDeg}`, Weighted Degree Difference) | `averageDegree`, `weightedDegree`, `weightedDegreeDifferenceAlgo` | `RelevantNodesRefined.lean` |
| Section III.B, Algorithm 3 (No Disconnection Algorithm) | `noDisconnectionAlgo`, `connected_induce_compl_of_subset_diff_reducedNodes`, `noDisconnectionAlgo_primeFactorGraph` | `RelevantNodesRefined.lean` |
| Section III.B, Equations (1)–(3) | `tendsto_deriv_sum_rpow_neg_at_neg_one`, `qLogReal`, `jacksonDeriv`, `tendsto_jacksonDeriv_sum_rpow_neg_at_neg_one`, `tsallisEntropy_eq_neg_sum_rpow_qLogReal` | `EntropyAndBoxCovering.lean` |
| Section III.B, Equations (4)–(6), Figure 1, and Table 1 | `IsBoxCovering`, `boxProbability`, `tsallisEntropicIndex`, `HasInformationDimension`, `isBoxCovering_ten_four`, `isBoxCovering_ten_five`, `tsallisEntropicIndex_ten_values` | `EntropyAndBoxCovering.lean` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2610_33873'
```
