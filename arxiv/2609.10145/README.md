# Formalization of *A Robust Binary Nonlinear Solver for Multi-stage Decisions* (`arXiv:2609.10145`)

Lean 4 formalization of the multi-stage decision graph framework, unconstrained binary quadratic-penalty reformulation, stochastic solver operators and deterministic invariants, 0–1 knapsack benchmark (Test Case 1), and $n$-dimensional Rosenbrock benchmark (Test Case 2) from Kashif Rashid, *A Robust Binary Nonlinear Solver for Multi-stage Decisions* (`arXiv:2609.10145`, compiled source `Multistage_framework_v2.tex`).

All theorems and lemmas in this formalization are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *A Robust Binary Nonlinear Solver for Multi-stage Decisions*
- **Author(s)**: Kashif Rashid
- **Copyright**: Copyright © 2026 Kashif Rashid (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.10145 (`arXiv:2609.10145`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

All declarations live inside `namespace Papers.arxiv_2609_10145` and are re-exported by `Papers/arxiv_2609_10145.lean`:

| Module | Paper Section | Mathematical Content |
|:--- |:--- |:--- |
| [`DecisionGraph.lean`](Papers/arxiv_2609_10145/DecisionGraph.lean) | *Multi-stage Decision Framework*, *Define MyProb*, *Process MyProb*, Figs. 1–2 | Uniform $M^N$ and binary $2^N$ path counts; `MultiStageGraph` with stage choice counts and link activation (`full`, `empty`, `setLink`); bijection between feasible paths and `start`–`terminal` walks in `Optimization.Bilevel.LayeredDAG`; minimal bit-width sizing $m_k^b = \lceil \log_2 m_k \rceil$, block slicing $[k_{\mathrm{st}}, k_{\mathrm{ed}}]$, choice slack, `encodeStageChoices`/`decodeStageChoice`, bridge to `Optimization.Qubo`; 6-stage `[4, 3, 3, 4, 2, 3]` witness ($864 \le 2^{11} = 2048$). |
| [`PenaltyFormulation.lean`](Papers/arxiv_2609_10145/PenaltyFormulation.lean) | *Multi-stage Decision Framework*, *Binary Nonlinear Solver*, *Evaluate Sample* | Active component indicators $y_{jk}(Z) \in \{0, 1\}$; component penalty $P_1(Z)$ and path penalty $P_2(Z)$ (vanishing identically on fully connected graphs); local and global quadratic penalties $P_L(Z)$ and $P_G(Z)$; composite penalty objective $V(Z)$; conditional `Evaluate Sample` evaluator; existence of global minimizers, exact penalty equivalence, exact threshold theorem, and non-degenerate 6-stage program witness. |
| [`StochasticSolver.lean`](Papers/arxiv_2609_10145/StochasticSolver.lean) | *Binary Nonlinear Solver*, *Set Paras*, *Sample Set*, *Iteration Evaluation*, *Evaluate Set*, *Evaluate Path*, *Run Cycle*, *Run RSS* | Admissible solver parameter record `RssParams` and `RssParams.default`; `Sample Set` bit sampling with first-sample anchoring and Lebesgue measure laws on $[0, 1]$; `Iteration Evaluation` sample mean, relaxed target, unit-box preservation, strict interior contraction into $(0, 1)^n$, and $m = 1000$ sharpness witness; `Evaluate Set` best-candidate selection and monotone `incumbentTrace` bounds. |
| [`Knapsack.lean`](Papers/arxiv_2609_10145/Knapsack.lean) | *Test Case 1* (Figs. 3–6), *Evaluate MyFunc* | $N$-stage binary decision graph ($M = 2$, $2^N$ combinations); `Evaluate MyFunc` quadratic capacity penalty $f = u - \gamma \max(0, w - C)^2$; equivalence with `MultiStageProgram` under $f_{\max} = \mathrm{true}$; exact penalty theorem for integer-valued knapsack instances; 50-item, capacity-850 witness achieving utility $7534$ (minimization objective $-7534$) and search-space bounds $1.1258 \times 10^{15} < 2^{50} < 1.1259 \times 10^{15}$. |
| [`Rosenbrock.lean`](Papers/arxiv_2609_10145/Rosenbrock.lean) | *Test Case 2*, Table 1 | Continuous $n$-dimensional Rosenbrock function on $[-2, 2]^n$, nonnegativity, global minimum $0$ at $(1, \ldots, 1)$ (unique for $2 \le n$, with $n = 1$ sharpness witness); 10-bit uniform grid with step $4/1024 = 1/256 \approx 0.0039$ containing $1$ at index $768$; induced $N$-stage graph ($M = 1024$) and Table 1 exact graph sizes $N \times 1024$, search-space cardinalities $2^{10N}$, and 5-significant-figure decimal bounds for $N \in \{2, 5, 10, 25, 50\}$. |

## Scope & Formalization Notes

- **Deterministic guarantees vs. empirical solver behavior**: As stated in the paper (*Binary Nonlinear Solver* and *Summary*), the stochastic Monte Carlo / incremental probabilistic learning search procedure is sample- and parameter-dependent and carries no deterministic global optimality guarantee. Accordingly, `StochasticSolver.lean` formalizes the solver's exact operator semantics, Lebesgue sampling laws, probability-box invariants, and monotone incumbent-objective bounds, while `Knapsack.lean` and `Rosenbrock.lean` formalize the exact problem formulations, discrete encodings, and search-space complexities (excluding experimental solver run times `Time` and empirical best sample values `F_best` in Table 1, as well as sample-trajectory plots in Figures 3–6).
- **Bit-probability polarity convention**: In Section *Binary Nonlinear Solver*, prose describes `Xd` as the probability of a bit taking value `1`, whereas the pseudocode in *Sample Set* (`if (β < x): S(j, k) = 0`) and *Iteration Evaluation* (`Xnew(k) = 1 - s_k`) implements `Xd` as the `0`-bit threshold probability. `StochasticSolver.lean` follows the exact Section *Algorithm Details* pseudocode (`0`-bit threshold convention).
