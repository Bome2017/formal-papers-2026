module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qifeng Li, "A Data-embedded Solution
   Paradigm for Nonconvex Probable Event Constrained Optimization", arXiv:2604.18997,
   https://arxiv.org/abs/2604.18997. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2604.18997/README.md.
-/

public import Papers.arxiv_2604_18997.PECO
public import Papers.arxiv_2604_18997.DEP
public import Papers.arxiv_2604_18997.Accuracy
public import Papers.arxiv_2604_18997.Examples

/-!
# Probable Event Constrained Optimization and Data-Embedded Programming

Lean 4 formalization of Qifeng Li, *A Data-embedded Solution Paradigm for Nonconvex Probable
Event Constrained Optimization* (`arXiv:2604.18997`).

## Modules

- `Papers.«arxiv-2604.18997».PECO`: Probable events (Definition 1), general and realization-based
  Probable Event Constrained Optimization (PECO) models, threshold antitonicity (Proposition 1),
  and comparison with classic Robust Optimization (RO) and Chance-Constrained Optimization (CCO,
  Proposition 2).
- `Papers.«arxiv-2604.18997».DEP`: Dataset multisets and underlying sets, Data-Embedded
  Programming (DEP) feasible sets and global optimality, basic reduction properties (Proposition 3),
  deterministic equivalence (Definition 2), Boundary-Forming Data Sets (BFDS, Definition 3 and
  Proposition 4), Solution-Determining Data Sets (SDDS, Definition 4), and solver sandwich
  consistency (Condition 1).
- `Papers.«arxiv-2604.18997».Accuracy`: Finite DEP optimality characterization (Proposition 5),
  inclusion-exclusion reliability metric `ϱ(z)` and uniform subsampling accuracy guarantee
  (Theorem 6), and neighborhood empirical probability with Algorithm 1 for constructing `𝒟_α`.
- `Papers.«arxiv-2604.18997».Examples`: Nonconvexity of `Ξ_α` under a bimodal Gaussian mixture
  and joint instantiation of Propositions 1–5 and Theorem 6 on a 4-scenario benchmark.
===
-/

@[expose] public section

namespace Papers.arxiv_2604_18997

end Papers.arxiv_2604_18997
