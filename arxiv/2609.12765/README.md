# High-Probability Convergence of SGD via Batched Updates (`arXiv:2609.12765v4`)

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of:

> Feng Zhu, Robert W. Heath Jr., and Aritra Mitra, *High-Probability Convergence of SGD via Batched Updates*, `arXiv:2609.12765v4` (`main_v4.tex`, dated `2026-09-11`).

## Formalization Notes

Paper: Feng Zhu, Robert W. Heath Jr., and Aritra Mitra, *High-Probability Convergence of SGD via Batched Updates* (`arXiv:2609.12765v4`, `main_v4.tex`, dated `2026-09-11`).

### 1. Non-convex `Batched SGD` step-size condition (Theorem 2)

* **Source location (`arXiv:2609.12765v4`)**: Section 4, Theorem 2 (lines 552–568 of `main_v4.tex`).
* **Note**: The statement of Theorem 2 asserts the high-probability convergence bound for $K = \sqrt{T}$ under the inequality hypothesis $\alpha \le 1/(2L)$, whereas line 563 of its proof explicitly selects $\alpha = 1/(2L)$ to rewrite the optimization error term $\frac{4(r^{(0)} - r^{(K)})}{\alpha K}$ as $\frac{8 L r^{(0)}}{K}$. Whenever $0 < \alpha < 1/(2L)$ is chosen small enough relative to $L$, the true descent rate scales like $1 / (\alpha K)$ and exceeds $\frac{8 L r^{(0)}}{\sqrt{T}} + \frac{8 c^2 \sigma^2}{\sqrt{T}} \log\frac{2 d T}{\delta}$ even in the noiseless setting.
* **Lean counterexample**: `Papers.arxiv_2609_12765.Optimization.batchedSgd_nonconvex_small_stepsize_counterexample` and `Papers.arxiv_2609_12765.Optimization.not_batchedSgd_nonconvex_le_stepsize` in [Errata.lean](Papers/arxiv_2609_12765/Errata.lean) verify this discrepancy on $d = 1$ with $f(x) = \frac{1}{2}\lVert x\rVert_2^2$, $\nabla f = \mathrm{id}$, exact gradient oracle $g(x, \xi) = x$ on the countable product Rademacher probability space (`rademacherStreamMeasure`), $L = \sigma = 1$, $T = 100$, $K = H = 10$, $\delta = 1/2$, $\alpha = 1/1000$, and $x^{(0)} = 10(\lvert c\rvert + 1)$: every standing and local assumption holds, yet for every real constant $c$ the stated bound fails with probability $1$ (event probability $0 < 1 - \delta$).
* **Formalized statement**: `Papers.arxiv_2609_12765.Optimization.batchedSgd_nonconvex_convergence` in [BatchedSgd.lean](Papers/arxiv_2609_12765/BatchedSgd.lean) proves Theorem 2 under the proof's equality hypothesis $\alpha = 1/(2L)$.

## Source & Attribution

- **Title**: *High-Probability Convergence of SGD via Batched Updates*
- **Author(s)**: Feng Zhu, Robert W. Heath Jr., Aritra Mitra
- **Copyright**: Copyright © 2026 Feng Zhu, Robert W. Heath Jr., Aritra Mitra (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.12765 (`arXiv:2609.12765`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Formalization Notes

All formalizable definitions, assumptions, lemmas, and main convergence theorems from `arXiv:2609.12765v4` are formalized under standard Lean axioms, using Euclidean Hilbert spaces `EuclideanSpace ℝ (Fin d)`, coordinate-free smoothness (`TauCeti.HasLipschitzGrad`), strong convexity (`StrongConvexOn`), Bochner expectations, and `ProbabilityTheory.HasNormSubgaussian` (reusable norm-sub-Gaussian vector concentration in `PaperLib.Probability.NormSubgaussianVector`):

* **Theorem 2**: Formalized in `Papers.arxiv_2609_12765.Optimization.batchedSgd_nonconvex_convergence` under the equality step-size $\alpha = 1/(2L)$ used on line 563 of the proof rather than the inequality $\alpha \le 1/(2L)$ printed in the theorem statement. A concrete counterexample showing failure when $0 < \alpha < 1/(2L)$ is proved in [Errata.lean](Papers/arxiv_2609_12765/Errata.lean) and documented in `## Formalization Notes`.
* **Lemma 2**: Formalized over the finite online SGD horizon $t < T$ ($1 \le T$) matching Eq. (2) and the $T$-step union bound in the proof.
* **Mutual independence across agents (Assumption 7)**: Formalized via mutual independence across agent processes (`iIndepFun (fun i ω t ↦ ξ i t ω) P`) together with per-agent i.i.d. sample sequences (`∀ i, iIndepFun (ξ i) P`), as invoked in the proof of Theorem 3.

## Section-to-Module Map

| Source section / items | Lean module | Main declarations |
|:--- |:--- |:--- |
| Sec. 2–5 (Eq. (2), Lemma 1, Algorithm 1, Algorithm 2) | [Descent.lean](Papers/arxiv_2609_12765/Descent.lean) | `Papers.arxiv_2609_12765.Optimization.sgdIter`, `Papers.arxiv_2609_12765.Optimization.batchedRefinedGrad`, `Papers.arxiv_2609_12765.Optimization.batchedSgdIter`, `Papers.arxiv_2609_12765.Optimization.flGlobalObj`, `Papers.arxiv_2609_12765.Optimization.flGlobalGrad`, `Papers.arxiv_2609_12765.Optimization.batchedFlGlobalIter`, `Papers.arxiv_2609_12765.Optimization.isPolyakLojasiewicz_of_strongConvexOn`, `Papers.arxiv_2609_12765.Optimization.sgd_one_step_descent`, `Papers.arxiv_2609_12765.Optimization.batchedSgd_one_step_descent`, `Papers.arxiv_2609_12765.Optimization.batchedFl_one_step_descent`, `Papers.arxiv_2609_12765.Optimization.strongly_convex_inexact_recursion_bound`, `Papers.arxiv_2609_12765.Optimization.nonconvex_inexact_telescoping_bound` |
| Sec. 2 (Lemma 2) | [SgdNoise.lean](Papers/arxiv_2609_12765/SgdNoise.lean) | `Papers.arxiv_2609_12765.Optimization.sgdNoise`, `Papers.arxiv_2609_12765.Optimization.sgdTraj`, `Papers.arxiv_2609_12765.Optimization.indepFun_sgdIter_coord`, `Papers.arxiv_2609_12765.Optimization.hasNormSubgaussian_sgdNoise`, `Papers.arxiv_2609_12765.Optimization.sgd_noise_sq_norm_high_prob` |
| Sec. 4 (Lemma 4, Lemma 5, Lemma 3, Theorem 1, Theorem 2) | [BatchedSgd.lean](Papers/arxiv_2609_12765/BatchedSgd.lean) | `Papers.arxiv_2609_12765.Optimization.variance_reduced_normSubgaussian`, `Papers.arxiv_2609_12765.Optimization.batchedSgdNoise`, `Papers.arxiv_2609_12765.Optimization.batchedSgd_noise_sq_norm_high_prob`, `Papers.arxiv_2609_12765.Optimization.batchedSgd_stronglyConvex_horizon_bound`, `Papers.arxiv_2609_12765.Optimization.batchedSgd_stronglyConvex_convergence`, `Papers.arxiv_2609_12765.Optimization.batchedSgd_nonconvex_convergence` |
| Sec. 5 (Theorem 3, Theorem 4) | [Federated.lean](Papers/arxiv_2609_12765/Federated.lean) | `Papers.arxiv_2609_12765.Optimization.batchedFlAvgNoise`, `Papers.arxiv_2609_12765.Optimization.iIndepFun_uncurry_of_indep_process`, `Papers.arxiv_2609_12765.Optimization.measurable_of_forall_hasFDerivAt_euclidean`, `Papers.arxiv_2609_12765.Optimization.batchedFl_noise_sq_norm_high_prob`, `Papers.arxiv_2609_12765.Optimization.batchedFl_stronglyConvex_convergence`, `Papers.arxiv_2609_12765.Optimization.batchedFl_nonconvex_convergence` |
| Sec. 4 (Theorem 2 counterexample) | [Errata.lean](Papers/arxiv_2609_12765/Errata.lean) | `Papers.arxiv_2609_12765.Optimization.rademacherStreamMeasure`, `Papers.arxiv_2609_12765.Optimization.batchedSgd_nonconvex_small_stepsize_counterexample`, `Papers.arxiv_2609_12765.Optimization.not_batchedSgd_nonconvex_le_stepsize` |
| Non-vacuity witnesses (`d = 2`, `M = 2`) | [Witnesses.lean](Papers/arxiv_2609_12765/Witnesses.lean) | `Papers.arxiv_2609_12765.Optimization.exists_stronglyConvex_batchedSgd_witness`, `Papers.arxiv_2609_12765.Optimization.exists_nonconvex_batchedSgd_witness`, `Papers.arxiv_2609_12765.Optimization.exists_stronglyConvex_batchedFl_witness`, `Papers.arxiv_2609_12765.Optimization.exists_nonconvex_batchedFl_witness` |
| Umbrella export | [../arxiv-2609.12765.lean](Papers/arxiv_2609_12765/) | Re-exports all six modules above |
