# Robust Sparse Identification of Nonlinear Dynamics via Least Trimmed Squares

Lean 4 formalization of the mathematical formulations, algorithms, dynamical benchmark models,
finite-difference stencil contamination bounds, and sparse-recovery guarantees from
**Fábio Amaral, Geovani N. Grapiglia, and Cassio M. Oishi**, *Robust Sparse Identification of
Nonlinear Dynamics via Least Trimmed Squares* (`arXiv:2606.28584` / `arXiv:2606.28584v1`, June
2026).

## Formalization Notes

Source inspected: Fábio Amaral, Geovani N. Grapiglia, and Cassio M. Oishi, *Robust Sparse
Identification of Nonlinear Dynamics via Least Trimmed Squares*, `arXiv:2606.28584` (version
`arXiv:2606.28584v1`, dated June 23, 2026; `arxiv_version.tex`).

### 1. Algorithm 2 (`ILTS`), Steps 0–2 (`arxiv_version.tex`, Section 2.4, lines 334, 351, and 370)

- **Compiled source notation:**
  1. In Step 1 of Algorithm 2 (line 351), after ordering the squared residuals as
     $r_{\ell_0}(\alpha_i^{(k)})^2 \le r_{\ell_1}(\alpha_i^{(k)})^2 \le \cdots \le
     r_{\ell_m}(\alpha_i^{(k)})^2$ and setting $\mathcal{S}^{(k)} = \{\ell_0, \ldots, \ell_{p-1}\}$,
     the residual sum is written with a fixed subscript $\ell_1$ in the summand:
     $$r^{(k)} = \sum_{\ell = 0}^{p-1} r_{\ell_1}(\alpha_i^{(k)})^2.$$
  2. In Step 0 (line 334), initialization sets $\mathcal{S}^{(-1)} = \emptyset$ and $k := 0$ without
     specifying an initial scalar $r^{(-1)}$, whereas Step 2 (line 370) tests the stopping condition
     $r^{(k)} \ge r^{(k-1)}$ already at $k = 0$.

- **Mathematical analysis and Lean verification:**
  In both the LOVO formulation (Eq. (5), line 325) and the least-squares update of Step 3
  (lines 378–381), the trimmed objective sums over the $p$ smallest sorted indices
  $j = 0, \ldots, p - 1$, namely $\sum_{j=0}^{p-1} r_{\ell_j}(\alpha_i^{(k)})^2$. Taken literally,
  $\sum_{\ell=0}^{p-1} r_{\ell_1}(\alpha_i^{(k)})^2 = p \cdot r_{\ell_1}(\alpha_i^{(k)})^2$
  evaluates $p$ copies of the single second-smallest squared residual and need not be non-increasing
  across a valid least-squares concentration step (C-step).

  In `Papers/arxiv_2606_28584/LeastTrimmedSquares.lean`,
  `Papers.arxiv_2606_28584.sindy_cstep_literal_sum_strict_increase_counterexample` constructs a
  five-sample SINDy regression problem (`m = 4`, $0 < p = 3 < m$, $\Delta t = 1 > 0$,
  $A = \mathrm{libraryMatrix}\ \theta\ \hat{x}$, $b = \mathrm{centralFiniteDiff}\ 1\ \hat{x}\ 0$,
  and full-data least-squares initializer $\alpha_0 = \mathrm{olsMinSolution}\ A\ b$ as in
  Algorithm 3 Step 0) on which the first C-step strictly decreases the intended $p$-smallest
  residual sum from $1$ to $2 / 3$ (`iltsResidualSeq`), while the fixed-subscript sum
  `iltsLiteralStep1Sum` strictly increases from $0$ to $1 / 3$.

- **Formalization alignment:**
  `Papers.arxiv_2606_28584.trimmedResidualSum` and `Papers.arxiv_2606_28584.iltsResidualSeq`
  sum over the sorted indices $j \in \{0, \ldots, p - 1\}$ matching Eq. (5) and Step 3, and
  `Papers.arxiv_2606_28584.IsIltsStoppingStep` / `Papers.arxiv_2606_28584.iltsStopStep`
  evaluate the stopping test $r^{(k)} \ge r^{(k-1)}$ for $k \ge 1$ so iteration $k = 0$ always
  executes at least one C-step update. Under this alignment, `iltsResidualSeq_succ_le` and
  `exists_ilts_stopping_step` establish unconditional monotonic descent and termination within at
  most $2\binom{m+1}{p} + 1$ iterations.

## Source & Attribution

- **Title**: *Robust Sparse Identification of Nonlinear Dynamics via Least Trimmed Squares*
- **Author(s)**: Fábio Amaral, Geovani N. Grapiglia, Cassio M. Oishi
- **Copyright**: Copyright © 2026 Fábio Amaral, Geovani N. Grapiglia, Cassio M. Oishi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.28584 (`arXiv:2606.28584`, version `arXiv:2606.28584v1`); arXiv `math.OC` (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

All declarations in this formalization are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with no custom axioms, `sorry`s, or external megatheorem
assumptions. Every paper-specific definition, lemma, and theorem is placed under
`namespace Papers.arxiv_2606_28584` and exported via `Papers/arxiv_2606_28584.lean` (reusing
multivariate ordinary least-squares theory from `PaperLib.Statistics.LinearModel.MultipleOLS`).

**Scope boundary on numerical experiments:** All mathematical formulations, algorithms (`STLS`,
`ILTS`, `ILTS-SINDy`, soft-trimmed SINDy, `E-SINDy`), ODE benchmark models (`SIR`, `Lorenz`,
`Lotka–Volterra`), candidate polynomial libraries, central/boundary finite-difference operators,
RMS-scaled corruption rules, 3-point stencil budgets (`ρ = 3`), and evaluation metrics across
Sections 1–4 and Appendix A are formalized analytically, alongside finite-termination, descent,
robust recovery, and baseline-separation theorems. The empirical Monte Carlo tables and heatmaps in
Section 3.2 and Appendix A (6,400 Runge–Kutta / pseudo-random Gaussian simulation trials per
benchmark system in Figures 3–5 and Table 2) are floating-point numerical experiments rather than
analytical theorems and are not re-executed inside Lean.

## Section-to-Module Mapping

| Paper Section | Lean Module | Highlights |
|:--- |:--- |:--- |
| Section 1, Section 2.1 (Eqs. (1)–(2), Algorithm 1 `STLS`), Section 2.2 (Eq. (3)), Section 2.3 (`E-SINDy`) | `Papers/arxiv_2606_28584/SindyFoundations.lean` | `sindyRhs`, `IsSindySolution`, `libraryMatrix`, `centralFiniteDiff` (affine and interior quadratic exactness), unconditional `olsMinSolution` via orthogonal projection and full-rank `MultipleOLS` bridge, `stls` active-set contraction, termination in `≤ d` iterations, support-restricted optimality, exact noiseless recovery (`stls_exact_recovery_of_injective`), `trimmedSindyConstraint`/`trimmedSindyObjective`, `sampleMedian` affine/permutation invariance, and `ensembleBragging` majority-consensus recovery |
| Section 2.4 (Eqs. (4)–(5), Algorithm 2 `ILTS`, Algorithm 3 `ILTS-SINDy`) | `Papers/arxiv_2606_28584/LeastTrimmedSquares.lean` | `ltsSubsetObjective`, binary indicator equivalence (`binary_trimmedSindyConstraint_iff`), `lovoObjective` discrete and continuous soft-inlier optimality (`lovoObjective_le_trimmedSindyObjective_zero`), unconditional global LTS/LOVO minimizer existence (`exists_isMinOn_lovoObjective`), `ilts` C-step descent (`iltsResidualSeq_succ_le`), unconditional finite termination in `≤ 2 * Nat.choose (m + 1) p + 1` steps (`exists_ilts_stopping_step`), and decoupled `iltsSindy` / `iltsSindySystem` |
| Section 3.1–3.2 (Eq. (6)) and Appendix A (Eqs. (7)–(8)) | `Papers/arxiv_2606_28584/EvaluationMetrics.lean` | Confusion counts and partition identities, `supportAccuracy`, `meanSupportAccuracy`, `exactRecoveryRate`, 48-feature Lorenz separation witness (`exists_high_meanAccuracy_zero_exactRecoveryRate`), `outlierRecall` false-positive invariance vs. accuracy suppression, `outlierCount`, `targetInlierCount`, and 3-point `stencilNeighborhood` factor-3 upper bound (`card_stencilNeighborhood_le_three_mul`) and separated-interior tightness (`card_stencilNeighborhood_eq_three_mul_of_separated`) |
| Section 3.1 (Table 1: SIR, Lorenz, and Lotka–Volterra systems, polynomial libraries, noisy trajectory generation) | `Papers/arxiv_2606_28584/BenchmarkModels.lean` | `sirVectorField` (`sirLibrary`, population conservation `sir_total_population_conserved`), `lorenzVectorField` (`lorenzLibrary`, $\mathbb{Z}_2$ equivariance `IsSindySolution.lorenzSymmetry`, constant negative divergence `lorenz_divergence_eq`), `lotkaVolterraVectorField` (`lvLibrary`, logarithmic Hamiltonian conservation `lvHamiltonian_conserved`), benchmark threshold-gap proofs, `rmsNoiseScale`, `corruptTrajectory`, and 3-point stencil row isolation |
| Sections 2.4, 3.1–3.2, and Appendix A end-to-end synthesis | `Papers/arxiv_2606_28584/PipelineRecovery.lean` | Uncorrupted-row pigeonhole overlap, global `LTS`/`LOVO` exact recovery under arbitrary unbounded outliers (`isMinOn_lovoObjective_corruptTrajectory_iff_eq`), two-step `ILTS` and `ILTS-SINDy` exact recovery with unit `outlierRecall` and unit `supportAccuracy` (`iltsSindySystem_corruptTrajectory_exact_recovery`), and the 10-snapshot (`q = 10%`, `η = 10%`) multi-step separation witness (`iltsSindy_vs_standard_sindy_separation_witness`) |

## Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2606_28584
lake exe axioms --module Papers.arxiv_2606_28584
```
