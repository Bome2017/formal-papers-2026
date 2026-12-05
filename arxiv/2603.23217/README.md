# Joint Task Orchestration and Resource Optimization for $\mathbf{SC}^3$ Closed Loop in 6G Networks (`arXiv:2603.23217v1`)

## Source & Attribution

- **Title**: *Joint Task Orchestration and Resource Optimization for SC3 Closed Loop in 6G Networks*
- **Author(s)**: Xinran Fang, Wei Feng, Yanmin Wang, Yunfei Chen, Baoquan Ren, Ning Ge, Shi Jin
- **Copyright**: Copyright © 2026 Xinran Fang, Wei Feng, Yanmin Wang, Yunfei Chen, Baoquan Ren, Ning Ge, Shi Jin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.23217 (`arXiv:2603.23217v1`); arXiv cs.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers the mathematical definitions, optimization formulations, convexity theorem, actor-critic pairing and candidate-selection algorithms, complexity counts, and simulation network instantiation of `arXiv:2603.23217v1` in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Closed-loop system, channel, and control-cost model (`Section II` & `Section IV`)**: discrete-time LTI state dynamics, long-term average LQR control cost, intrinsic entropy $\log_2 |\det \mathbf{A}_k|$, differential entropy power $N(\mathbf{v}_k)$ and its isotropic Gaussian evaluation, the discrete-time algebraic Riccati equations (DARE) and the zero-input-cost simplification $\mathbf{S}_k = \mathbf{M}_k = \mathbf{Q}_k$ when $\mathbf{R}_k = \mathbf{0}$, effective sensor sets $\mathcal{S}_k$, composite air-to-ground Rayleigh/elevated path-loss channels, closed-loop negentropy rate (CNER) $D_k^{\mathbf{SC}^3}$, and the information-theoretic LQR cost lower bound in the stability region $D_k^{\mathbf{SC}^3} > \log_2 |\det \mathbf{A}_k|$.
- **Joint pairing and continuous resource optimization (`Section III` & `Appendix`)**: equivalence between bipartite pairing matrices and injective effective-sensor assignments, MINLP formulation `(P1)`, fixed-pairing subproblem `(P2)`, optimal maximum uplink transmit power $(p^u_{s_k})^* = p^u_{s_k,\max}$, computing latency linearization, CNER equality tightness at optimality, reformulated problem `(P3)`, and **Theorem 1** (convexity of `(P3)` via both closed-quadrant perspective concavity / exponential rate-barrier convexity and explicit second-derivative / $2 \times 2$ Hessian negative-semidefiniteness certificates).
- **LOAC framework, complexity, and benchmarks (`Section III-B` & `Section IV`)**: masked sequential pairing probability normalization and one-to-one matching soundness for **Algorithm 1**, Hall-condition matching existence, sensor/actuator encoder and pairing neural network architecture with LeakyReLU and masked column softmax, cross-entropy loss nonnegativity, **Algorithm 2** critic candidate selection optimality, variable/constraint counts comparing LOAC against exhaustive search and SCA relaxation, and Section IV baseline utility matrices and rate-oriented benchmark objectives.
- **Concrete simulation network witness (`Section IV`, `Table 1` & `Fig. 6`)**: instantiation on $S = 20$ sensors (partitioned into $15$ effective sensors and $5$ excluded sensors), $K = 4$ actuators with $n_k = m_k = 100$ and intrinsic entropies $[10, 100, 60, 40]$, and joint feasibility of `(P1)`, `(P2)`, and `(P3)`.

Empirical training curves and numerical simulation plots (`Figs. 8–13`) are outside the scope of formal mathematical proof.

## Module Map

- `Papers/arxiv_2603_23217.lean`: root umbrella importing all four paper modules inside `namespace Papers.arxiv_2603_23217`.
- `Papers/arxiv_2603_23217/ClosedLoopModel.lean`: LTI plant dynamics, LQR cost, differential entropy power, DARE and $\mathbf{R}_k = \mathbf{0}$ simplification, sensor/actuator attributes, effective sensor sets, air-to-ground channel model, CNER, and LQR cost lower bound (`Section II` & `Section IV`).
- `Papers/arxiv_2603_23217/OptimizationFormulation.lean`: pairing matrix equivalence, `(P1)`–`(P3)` formulations, optimal UL power and CNER tightness reductions, and **Theorem 1** convexity of `(P3)` (`Section III` & `Appendix`).
- `Papers/arxiv_2603_23217/LoacFramework.lean`: **Algorithm 1** masked sequential pairing, DNN actor architecture with LeakyReLU and masked column softmax, cross-entropy loss, **Algorithm 2** critic selection, complexity counts, and Section IV baselines (`Section III-B` & `Section IV`).
- `Papers/arxiv_2603_23217/SimulationWitnesses.lean`: concrete $S = 20, K = 4, n_k = 100$ simulation topology (`15` effective vs `5` excluded sensors) and joint feasibility witnesses (`Section IV`, `Table 1` & `Fig. 6`).
- `PaperLib/Analysis/Convex/PerspectiveConcave.lean`: reusable closed-quadrant concave perspective extension, Shannon–Hartley rate–power perspective concavity and $2 \times 2$ Hessian, and exponential rate–cost barrier convexity.
