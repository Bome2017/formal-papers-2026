# Formalization of `arXiv:2605.17934v1` (Shen and Yu)

Lean 4 formalization of Yichen Shen and Mengxin Yu, *Conditional Predictive Inference for General
Structured Data with Group Symmetries* (`arXiv:2605.17934v1`), compiled under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms and zero `sorry`s.

## Source & Attribution

- **Title**: *Conditional Predictive Inference for General Structured Data with Group Symmetries*
- **Author(s)**: Yichen Shen, Mengxin Yu
- **Copyright**: Copyright © 2026 Yichen Shen, Mengxin Yu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.17934 (`arXiv:2605.17934v1`); arXiv stat.ME (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

All declarations live in `namespace Papers.arxiv_2605_17934` and are re-exported by
[`Papers/arxiv_2605_17934.lean`](Papers/arxiv_2605_17934/):

- [`Preliminaries.lean`](Papers/arxiv_2605_17934/Preliminaries.lean): Appendix A (permutation action `permAction`, induced
  function action, orbits, stabilizers, orbit-stabilizer theorem, fiber cardinalities) and
  Section 2 (`IsDistInvariant`, `IsDetEquivariant`, SymmPI orbit-quantile marginal coverage, split
  conformal specialization, and Proposition 2.1 multi-accuracy equivalence).
- [`PinballOptimality.lean`](Papers/arxiv_2605_17934/PinballOptimality.lean): Section 3.1 & Appendix G.2 (pinball loss,
  Fenchel subgradient characterization, Koenker–Bassett empirical quantiles, convex directional
  differentiability `IsConvexDirDiff`, first-order optimality equivalence and subgradient bound).
- [`Dual.lean`](Papers/arxiv_2605_17934/Dual.lean): Appendix F & Sections G.8–G.10 (weighted quantile regression dual,
  Lagrangian feasibility/infeasibility trichotomy, Proposition F.1–F.3, Remark F.1 RKHS quadratic
  conjugate, Algorithm F.1 threshold recovery, Remark F.2 interval formula, and `n = 2` strong
  duality witness).
- [`Coverage.lean`](Papers/arxiv_2605_17934/Coverage.lean): Sections 3.1, 3.2.1, 3.4 & Appendix G.2 (finite-group and
  general-Haar C-SymmPI objectives `cSymmpiObj`/`haarCSymmpiObj`, Theorem 3.1
  `cSymmpi_near_conditional_coverage`, Corollary 3.1 `projCSymmpi_near_conditional_coverage`, and
  `S_3` joint non-vacuity witness).
- [`DistributionShift.lean`](Papers/arxiv_2605_17934/DistributionShift.lean): Section 3.2.2 & Appendix G.3 (probability-scale
  total variation `probTVDist`, Theorem 3.2 `cSymmpi_distribution_shift_coverage`, invariant
  reduction back to Theorem 3.1, and `S_2` non-invariant witness).
- [`SampledCoverage.lean`](Papers/arxiv_2605_17934/SampledCoverage.lean): Appendix E (Theorem E.1 tilted-TV and Hoeffding
  concentration bounds, `S_2` out-of-sample counterexample to Corollary E.1, identity-augmented
  sharp repair `sampledCSymmpi_identityAugmented_coverage`, in-sample and `IdentDistrib` versions,
  and `S_2` joint witness).
- [`LinearClass.lean`](Papers/arxiv_2605_17934/LinearClass.lean): Section 3.3.1 & Appendix G.4 (Assumption 3.2, coset loss
  reduction, Lebesgue nullity of low-rank linear subspaces, almost-sure $|A| \le d$ interpolation
  bound via `ProbabilityTheory.condDistrib`, Theorem 3.3 `linearCSymmpi_near_conditional_coverage`,
  ball-constraint and marginal-density counterexamples, and continuous `C_3` witness).
- [`RKHSClass.lean`](Papers/arxiv_2605_17934/RKHSClass.lean): Appendix D & Appendix G.5 (RKHS interface via
  `PaperLib.NumericalAnalysis.Approximation.Kernel`, Assumption D.1, Gram-matrix representer
  theorem, minimizer existence/uniqueness, Bousquet–Elisseeff leave-one-out stability, $1/(m-1)$
  counterexample, conditional-density slab bound, and Theorem D.1
  `rkhsCSymmpi_near_conditional_coverage`).
- [`RKHSExamples.lean`](Papers/arxiv_2605_17934/RKHSExamples.lean): ball-constraint and marginal-density counterexamples for
  Appendix D (RKHS estimator and Theorem D.1), plus continuous joint non-vacuity witness.
- [`Exchangeable.lean`](Papers/arxiv_2605_17934/Exchangeable.lean): Section 4.1 (split conformal projection reduction,
  Remark 4.1 arbitrary score generalization, Corollary 4.1–4.3 recovering
  Gibbs–Cherian–Candès Theorems 2–3 and RKHS rate, and continuous `S_3` witness).
- [`Hierarchical.lean`](Papers/arxiv_2605_17934/Hierarchical.lean): Appendix A Example A.1 & Sections 4.2.1–4.2.2 (nested
  symmetric group $(S_n)^K \rtimes S_K$ via `TauCeti.WreathProduct`, reversed-composition
  counterexample, variable-length two-layer exchangeability, random cluster size invariance
  `hasIndependentClusterSizes_distInvariant`, exact combinatorial fiber identity (4.3), equal- and
  heterogeneous-size near-conditional coverage, fixed-size counterexample, and `{1, 2}` witness).
- [`CRT.lean`](Papers/arxiv_2605_17934/CRT.lean): Section 4.2.3 (individual- and cluster-level cluster randomized trial
  treatment-effect sets, subset projection invariance, sharp symmetric full-cluster and size-1
  individual coverage repairs, and cluster-level coverage relaxing within-cluster exchangeability via
  `projCSymmpi_near_conditional_coverage`).
- [`CRTExamples.lean`](Papers/arxiv_2605_17934/CRTExamples.lean): finite i.i.d. size-2 cluster counterexample to the
  singleton-extracted individual CRT objective (`69/200 > 43/125`) and joint non-vacuity witnesses
  for both individual- and cluster-level CRTs.
- [`Network.lean`](Papers/arxiv_2605_17934/Network.lean): Section 4.3 & Appendices B, C.1, C.3 (matrix automorphism
  subgroup `matrixAutSubgroup`, Figure B.1 $C_4$ and $K_{1,3}$ graphs, message-passing GNN
  equivariance `isDetEquivariant_mpgnn`, Lunde–Levina–Zhu Theorem 1 and Proposition 2 network
  symmetries with degree and neighbor-average statistics, and near-conditional coverage for jointly
  exchangeable and automorphism-invariant networks).

## Scope & Empirical Sections

- **Empirical and discussion sections**: Section 5 (`experiments.tex`, numerical simulations and real
  PPACT/Cora data experiments, plus Appendix C.2 `real_data_network`) and Section 6
  (`discussion.tex`, concluding remarks) contain empirical evaluations and prose discussion with no
  mathematical theorem/lemma/proposition statements; all mathematical definitions, assumptions,
  algorithms, propositions, theorems, corollaries, examples, and Figure B.1 (`appendix.tex:85-90`)
  from the compiled source are formalized.
- **Source discrepancies & sharp repairs**: Nine source-statement discrepancies (nested action order,
  linear/RKHS ball constraints and marginal vs. conditional densities, `1/(m-1)` LOO weight,
  out-of-sample `Sampled C-SymmPI`, fixed heterogeneous cluster sizes, and singleton CRT extraction)
  are verified by explicit Lean counterexamples and repaired cleanly; see [Formalization Notes](#formalization-notes) for
  details.

## Formalization Notes

Formalized in `Papers.arxiv_2605_17934` against `arXiv:2605.17934v1` (*Conditional Predictive
Inference for General Structured Data with Group Symmetries*, Yichen Shen and Mengxin Yu, 2026). All
section-level theorems remain proved via sharp repairs; none are omitted as incomplete.

1. **Nested symmetric group composition order** — Appendix A, Example A.1, Eq. (A.2)
   (`appendix.tex:55`): The displayed action $\rho((\sigma,\pi)) Z = \pi \cdot (\sigma_1 \cdot Z_1,
   \dots, \sigma_K \cdot Z_K)$ combined with the semidirect multiplication law in item (ii)
   (`appendix.tex:48`) fails the left action associativity axiom $\rho(g_1 g_2) = \rho(g_1) \circ
   \rho(g_2)$ on $K = 2, n = 2$.
   - *Counterexample*: `Papers.arxiv_2605_17934.nestedPermAction_reversed_not_mulAction`
     (`Hierarchical.lean`).
   - *Sharp repair*: Applying the between-cluster permutation before the within-cluster permutations,
     `nestedPermAction g z i j = z (g.right⁻¹ i) ((g.left i)⁻¹ j)`, satisfies all `MulAction` axioms
     (`nestedPermMulAction`) and yields the exact $|O_F| = K n$ formula
     (`ncard_funcOrbit_lastClusterLastProj`).

2. **Ball constraint vs. unconstrained first-order optimality (linear class)** — Section 3.3.1,
   Eq. (3.3) (`method.tex:170`) & Theorem 3.3 (`method.tex:191`): The displayed estimator constrains
   $\|\theta\|_2 \le b_\theta$, whereas Appendix G.4 (`appendix.tex:676`) invokes unconstrained
   first-order pinball stationarity. When the optimal slope lies outside the ball, the stated rate
   $b_\varphi b_\theta d / m$ can fail ($9/100 > 1/100$ for $d=1, m=100, b_\varphi=1, b_\theta=1/10,
   \alpha=1/10$).
   - *Counterexample*: `Papers.arxiv_2605_17934.exists_linearCSymmpi_ballConstrained_counterexample`
     (`LinearClass.lean`).
   - *Sharp repair*: Unconstrained empirical pinball optimality over $\theta \in \mathbb{R}^d$
     combined with norm-bounded test functions $\|\theta_{\mathrm{test}}\|_2 \le b_\theta$ in
     `linearCSymmpi_near_conditional_coverage`.

3. **Marginal vs. conditional score density (linear class)** — Section 3.3.1, Theorem 3.3
   (`method.tex:191`) & Appendix G.4: Assuming only a marginal joint density for the coset scores
   $\Psi$ is insufficient when $\Psi$ is a deterministic function of the coset features $\Phi$; for
   $d=1, m=9, b_\varphi=1, b_\theta=2, \alpha=1/2$, the coverage residual reaches $1/2 > 2/9$ even
   though $\Psi$ has a bounded product Lebesgue density on $[1,2]^9$.
   - *Counterexample*: `Papers.arxiv_2605_17934.exists_linearCSymmpi_marginalDensity_counterexample`
     (`LinearClass.lean`).
   - *Sharp repair*: Conditioning Lebesgue absolute continuity of $\Psi$ on $\Phi$ via
     `ProbabilityTheory.condDistrib` in `linearCSymmpi_near_conditional_coverage`.

4. **Ball constraint vs. unconstrained first-order optimality (RKHS class)** — Appendix D, Eq. (D.1)
   (`appendix.tex:254-260`) & Theorem D.1 (`appendix.tex:273`): Restricting the estimator
   $\hat{t}_z^K$ to the ball $B_M(\mathcal{F}_K)$ while using unconstrained first-order directional
   stationarity in Appendix G.5 (`appendix.tex:719`) allows residual $9/100 > 12/1000$ at
   $\kappa=1, M=1/10, b_\psi=1, m=100, \alpha=1/10$.
   - *Counterexample*: `Papers.arxiv_2605_17934.exists_rkhsCSymmpi_ballConstrained_counterexample`
     (`RKHSExamples.lean`).
   - *Sharp repair*: Unconstrained regularized optimization over the whole RKHS $H$ with test
     functions $f \in B_M(H)$ and the additional hypothesis $\hat{t}_z^K \in B_M(H)$ in
     `rkhsCSymmpi_near_conditional_coverage`.

5. **Marginal vs. conditional score density (RKHS class)** — Appendix D, Theorem D.1
   (`appendix.tex:273`) & Appendix G.5 (`appendix.tex:771-780`): Assuming only a bounded marginal
   density $p_\psi \le b_\psi$ is insufficient when $\psi(V(Z))$ coincides deterministically with
   the leave-one-out threshold $\hat{t}_Z^{-e}(Z_{\mathrm{obs}})$; for $m=100, \kappa=1, M=1,
   b_\psi=1, \alpha=1/2$, the coverage residual reaches $1/2 > 3/10$.
   - *Counterexample*: `Papers.arxiv_2605_17934.exists_rkhsCSymmpi_marginalDensity_counterexample`
     (`RKHSExamples.lean`).
   - *Sharp repair*: Bounding the conditional distribution `condDistrib (fun z ↦ ψ (V z))
     (fun z ↦ rkhsLooThreshold ... z (obs z)) P x` relative to Lebesgue measure in
     `rkhsCSymmpi_near_conditional_coverage`.

6. **Leave-one-out objective weight in Bousquet–Elisseeff stability** — Appendix G.5
   (`appendix.tex:741`): The displayed leave-one-out estimator weights the remaining $m-1$ terms by
   $1/(m-1)$, which for $m=2, \lambda=1, \kappa=1, \alpha=1/10$ yields norm difference $9/20 > 1/4 =
   \kappa/(2\lambda m)$, whereas the $1/m$-weighted leave-one-out objective of Bousquet–Elisseeff
   (with the omitted $(i = e)$ term dropped while keeping the $1/m$ factor) gives $\le \kappa /
   (2\lambda m)$.
   - *Counterexample*: `Papers.arxiv_2605_17934.exists_rkhsLooInv_stability_counterexample`
     (`RKHSClass.lean`).
   - *Sharp repair*: `rkhsLooEstimator` and `bousquet_elisseeff_rkhs_loo_stability` (`RKHSClass.lean`).

7. **Unaugmented out-of-sample Sampled C-SymmPI** — Appendix E, Corollary E.1
   (`appendix.tex:348-359`): Evaluating $\hat{t}_{\mathrm{samp}}$ learned only on $N$ sampled
   group elements $G_1, \dots, G_N$ at the unshifted datum $Z$ fails symmetry invariance and violates
   the Corollary E.1 inequality on $G = S_2$, $N = 1$, $\alpha = 9/10$ ($13/20 > 1/2$).
   - *Counterexample*: `Papers.arxiv_2605_17934.exists_sampledCSymmpi_outOfSample_counterexample`
     (`SampledCoverage.lean`).
   - *Sharp repairs*: Identity-augmented objective `augSampledCSymmpiObj`
     (`sampledCSymmpi_identityAugmented_coverage`), in-sample expectation over sampled transforms
     (`sampledCSymmpi_inSample_coverage`), and `IdentDistrib` invariance
     (`sampledCSymmpi_coverage_of_identDistrib`).

8. **Fixed heterogeneous cluster sizes** — Section 4.2.1–4.2.2 (`examples.tex:112-179`):
   Conditioning on a fixed vector of heterogeneous cluster sizes $(n_1, \dots, n_K)$ (e.g.
   $(1, 2)$) breaks between-cluster exchangeability (`IsBetweenClusterExchangeable`) and violates the
   weighted hierarchical near-conditional coverage inequality even when within-cluster exchangeability
   holds.
   - *Counterexample*: `Papers.arxiv_2605_17934.exists_heterogeneous_fixedSize_counterexample`
     (`Hierarchical.lean`).
   - *Sharp repair*: Random cluster sizes independent of within-cluster data (`HasIndependentClusterSizes`
     and `hierarchical_heterogeneous_near_conditional_coverage`).

9. **Singleton target extraction in individual CRT** — Section 4.2.3 (`examples.tex:206`):
   Extracting a single target individual $(m, n)$ as a singleton cluster while averaging over
   multi-individual calibration clusters breaks symmetry across clusters and violates Corollary 3.1
   even for $K_1 + 1 = 2$ i.i.d. size-2 clusters ($69/200 = 0.345 > 43/125 = 0.344$).
   - *Counterexample*: `Papers.arxiv_2605_17934.exists_crtIndiv_singleton_counterexample`
     (`CRTExamples.lean`).
   - *Sharp repairs*: Symmetric full-cluster weighting `crtFullIndivObj`
     (`crtIndiv_near_conditional_coverage`, `crtIndiv_near_conditional_coverage_of_indep`) and the
     size-1 cluster specialization (`crtIndiv_singleton_near_conditional_coverage`).
