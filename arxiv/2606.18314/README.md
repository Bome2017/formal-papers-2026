# Formalization of *Repair Entropy in Dynamic Geometric Nearest-Neighbour Structures*

Lean 4 (`v4.36.0`) formalization of Faruk Alpay and Buğra Kılıçtaş, *Repair Entropy in Dynamic
Geometric Nearest-Neighbour Structures* (`arXiv:2606.18314`), verified strictly under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`, `admit`, or custom axioms.

## Source & Attribution

- **Title**: *Repair Entropy in Dynamic Geometric Nearest-Neighbour Structures*
- **Author(s)**: Faruk Alpay, Bugra Kilictas
- **Copyright**: Copyright © 2026 Faruk Alpay, Bugra Kilictas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.18314 (`arXiv:2606.18314`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Formalized Claims

All formal mathematical definitions, algorithms, lemmas, propositions, theorems, and corollaries
in `main.tex` are formalized under standard Lean axioms inside
`namespace Papers.arxiv_2606_18314`, reusing `Mathlib`, `Cslib`, and `CslibFrontier`
(`Cslib.Probability.PMF.entropy`, `Cslib.Probability.PMF.entropy_le_logb_card_of_support_subset`,
and `Cslib.DataStructure.PriorityQueue.BinaryHeap.Memory`). Empirical GPU/CPU benchmark sections
(Sections 3–7, Tables 1–2, and Figures 1–2) report experimental measurements and dataset artifacts
rather than mathematical theorems and are not formalized.

| Source item (`main.tex`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Definition 1 (`main.tex:141-144`) — Certificate, clearance, validity radius | `NNCertificate`, `NNCertificate.clearance`, `NNCertificate.validityRadius`, `IsValidNNCertificate`, `canonicalNNCert` | `Defs.lean` |
| Lemma 1 (`lem:safe`, `main.tex:146-158`) — Safety | `lemma_safe_strict_uniqueness`, `lemma_safe`, `lemma_safe_valid`, `lemma_safe_canonical` | `Safety.lean` |
| Definition 2 (`main.tex:160-170`) — Repair frontier, pressure, entropy | `repairFrontier`, `clearancePressure`, `occupiedCells`, `frontierCells`, `cellFraction`, `frontierCellPMF`, `repairFrontierEntropy` | `Defs.lean`, `EntropyBound.lean` |
| Algorithm 1 (`alg:repair`, `main.tex:180-194`) — Repair-frontier maintenance | `maxStepDisp`, `candidateFrontier`, `repairStep`, `repairStepFixedBlock` | `RepairAlgorithm.lean` |
| Proposition 1 (`prop:cross`, `main.tex:233-239`) — Repair–rebuild crossover | `crossoverThreshold`, `proposition_crossover`, `crossoverThresholdNat`, `proposition_crossover_nat` | `CostAnalysis.lean` |
| Theorem 1 (`thm:safe`, `main.tex:444-460`) — Safety and tightness | `theorem_safe_tightness`, `theorem_safe` | `Safety.lean` |
| Corollary 1 (`cor:nomiss`, `main.tex:462-473`) — No missed failure; exactness | `repairFrontier_subset_candidateFrontier`, `mem_gridBlockPoints_of_dist_le`, `isValidNNCertificate_of_ball_enclosed`, `corollary_nomiss`, `repairStepFixedBlock_exact` | `RepairAlgorithm.lean` |
| Cumulative expiry clock (`main.tex:476-480`) | `cumClock`, `dist_le_cumClock_sub`, `cumulative_clock_safety`, `repairFrontier_subset_expired` | `CostAnalysis.lean` |
| Theorem 2 (`thm:cost`, `main.tex:482-493`) — Per-step cost | `card_gridBlockPoints_le_mul`, `binaryHeap_batch_cost`, `expiryMaintenanceStepCost`, `theorem_cost_step_isBigO`, `isLittleO_mul_log_iff_isLittleO_div_log`, `theorem_cost_cheaper_of_isLittleO`, `theorem_cost_cheaper_iff` | `CostAnalysis.lean` |
| Theorem 3 (`thm:entropy`, `main.tex:498-510`) — Entropy and touched cells | `repairFrontierEntropy_eq_sum_negMulLog_div`, `repairFrontierEntropy_nonneg`, `repairFrontierEntropy_le_one`, `theorem_entropy`, `theorem_entropy_event_driven_visits`, `theorem_entropy_event_driven_asymptotic` | `EntropyBound.lean` |

## Module Overview

- [`Papers/arxiv_2606_18314/Defs.lean`](Papers/arxiv_2606_18314/Defs.lean): $k=2$ nearest-neighbour certificates,
  tie-breaking invariance of `d₁`, `d₂`, and clearance, canonical deterministic certificates,
  uniform spatial grid cells and $(2r+1)^d$ blocks (`3^d` at `r = 1`), repair frontiers,
  clearance pressure, and cell-distribution normalized entropy.
- [`Papers/arxiv_2606_18314/Safety.lean`](Papers/arxiv_2606_18314/Safety.lean): Triangle-inequality separation (`lem:safe`)
  and constructive sharpness of the constant `4` in every dimension `d ≥ 1` with `N ≥ 3` pairwise
  distinct points (`thm:safe`).
- [`Papers/arxiv_2606_18314/RepairAlgorithm.lean`](Papers/arxiv_2606_18314/RepairAlgorithm.lean): Uniform-grid ball
  enclosure, global exactness of block-recomputed $k=2$ certificates, Algorithm 1 (`alg:repair`),
  and Corollary 1 (`cor:nomiss`).
- [`Papers/arxiv_2606_18314/EntropyBound.lean`](Papers/arxiv_2606_18314/EntropyBound.lean): Equivalence between natural-log
  and base-2 normalized Shannon entropy, `[0, 1]` bounds, localized (`H = 0`) and diffuse (`H = 1`)
  extremes, and Theorem 3 (`thm:entropy`) via `Cslib.Probability.PMF.entropy_le_logb_card_of_support_subset`.
- [`Papers/arxiv_2606_18314/CostAnalysis.lean`](Papers/arxiv_2606_18314/CostAnalysis.lean): Monotone repair–rebuild
  crossover threshold (`prop:cross`), cumulative displacement clock safety, Word-RAM binary-heap
  batch execution (`Cslib.DataStructure.PriorityQueue.BinaryHeap.Memory`), bounded-occupancy block
  size bounds, and Theorem 2 (`thm:cost`).
- [`Papers/arxiv_2606_18314/Witnesses.lean`](Papers/arxiv_2606_18314/Witnesses.lean): Concrete non-degenerate `d = 2` and
  `d = 3` Euclidean point-cloud, grid-entropy, crossover-shift, and Word-RAM binary-heap witnesses.
- [`Papers/arxiv_2606_18314.lean`](Papers/arxiv_2606_18314/): Package re-export umbrella.

## Formalization Notes

- **Standing domain conventions**: A $k=2$ nearest-neighbour certificate requires at least two
  other points (`N ≥ 3`). In the tightness half of Theorem 1 (`thm:safe`, `main.tex:447`), the
  formalization makes explicit the natural nonnegativity/positivity hypotheses `0 ≤ η`, `η < 4`,
  `0 < ε`, and `1 ≤ d` (since clearance satisfies `c_i = d_2^i - d_1^i ≥ 0` and strict post-step
  reordering requires a nonzero step).
- **Normalized entropy edge cases**: In Definition 2 (`main.tex:163-166`) and Theorem 3
  (`thm:entropy`, `main.tex:498-504`), the cell fractions $q_\kappa = |F_t \cap \kappa| / |F_t|$
  form a probability distribution whenever the frontier is nonempty (`F.Nonempty`), which ensures
  `1 ≤ m ≤ C`. When `C = 1` (all points occupy a single cell), `log C = 0` and Lean's real
  division assigns `H(F_t) = 0`, for which `0 ≤ H ≤ 1` and `C ^ H = 1 ≤ m` remain valid. For
  `F = ∅`, `repairFrontierEntropy` defaults to `0`.
- **Fixed-$3^d$ vs. adaptive blocks**: Consistent with Algorithm 1 (`main.tex:189`), Section 6
  (`main.tex:414-416`), and Corollary 1 (`main.tex:465, 470`), `repairStep` uses minimal adaptively
  widened Chebyshev blocks (`adaptiveBlockRadius`) to guarantee global exactness unconditionally,
  while `repairStepFixedBlock_exact` certifies the fixed-$3^d$ unit-block pass whenever two
  post-step neighbours lie within Euclidean distance `h`.
- **Expiry-heap Word-RAM connection**: Theorem 2 (`thm:cost`, `main.tex:482-493`) is formalized
  both operationally—by combining `Cslib.DataStructure.PriorityQueue.BinaryHeap.Memory.methods_run`
  and `opCost_le` with the bounded-occupancy block bound `card_gridBlockPoints_one_le_mul`—and
  asymptotically via Mathlib's `Asymptotics.IsBigO`, `IsTheta`, and `IsLittleO`.
