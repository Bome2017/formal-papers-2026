# Worst-Case Probability Bounds for Finite-Horizon Safety under Moment Uncertainty

Lean 4 (`v4.36.0`) formalization (under standard Lean axioms: `propext`, `Classical.choice`,
`Quot.sound`) of `sn-article.tex` (`arXiv:2608.20121v1`), strictly
inside `namespace Papers.arxiv_2608_20121` with zero `sorry`s and zero external `megatheorem`
axioms.

## Source & Attribution

- **Title**: *Worst-Case Probability Bounds for Finite-Horizon Safety under Moment Uncertainty*
- **Author(s)**: Renato Loureiro, Torbjørn Cunis
- **Copyright**: Copyright © 2026 Renato Loureiro, Torbjørn Cunis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.20121 (`arXiv:2608.20121v1`, arXiv math.OC, 2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all mathematical definitions, occupation-measure and weak-Liouville
formulations, infinite-dimensional measure and functional programs, weak and strong duality,
zero-gap tightness (repaired for trajectory hitting probabilities), finite-dimensional Moment–SOS
hierarchies and Putinar convergence, box moment ambiguity extensions (measure, functional, moment,
and SOS hierarchies with Putinar convergence), time-varying unsafe sets (zero-gap tightness,
strong duality, and Moment–SOS hierarchies with Putinar convergence), rational-system algebraic
lifting (repaired for marginalization order), Monte Carlo estimator convergence and finite-sample
limitations, and the dynamical systems, semialgebraic sets, Taylor approximations, moment
witnesses, and convergence/monotonicity theorems for both numerical case studies in Section 6.
Empirical MATLAB/MOSEK solver runtime measurements and plot figures (`Figs. 1–10`) in Section 6
are benchmark measurements rather than formal mathematical theorems.

## Module Map

- [`Papers/arxiv_2608_20121.lean`](Papers/arxiv_2608_20121/): Umbrella module importing and
  re-exporting all 17 modules below.
- [`Setup.lean`](Papers/arxiv_2608_20121/Setup.lean): Euclidean state space `StateSpace`, spatial monomials
  `spaceMonomial`, measure support `SupportedOn`, smooth vector fields `IsSmoothOn`, ODE
  trajectories `trajectory`, feasible initial distributions `IsFeasibleInitMeasure`, fixed-time
  Problem 1 (`worstCaseFixedTimeProb`), and trajectory hitting probability (`worstCaseHittingProb`).
- [`PolyApproxC1.lean`](Papers/arxiv_2608_20121/PolyApproxC1.lean): Spatial and space-time polynomial evaluation
  (`evalSpace`, `evalXT`), algebraic lift/evaluation homomorphisms (`liftSpacePoly`,
  `liftTimePoly`, `evalTimeZeroPoly`), `polyLieDeriv`, and compact $C^1$ polynomial
  approximation (`exists_poly_approx_c1`, `exists_poly_approx_c1_lieDeriv`).
- [`OccupationLiouville.lean`](Papers/arxiv_2608_20121/OccupationLiouville.lean): Lie derivative `lieDeriv`, trajectory
  chain rule (`hasDerivAt_comp_trajectory`), conditional and averaged occupation measures
  (`condOccupationMeasure`, `occupationMeasureStop`, `occupationMeasureUpTo`), terminal measures
  (`terminalMeasureStop`, `terminalMeasureAt`), and weak Liouville equations.
- [`MeasureProgram.lean`](Papers/arxiv_2608_20121/MeasureProgram.lean): Spatial marginalization `projX`, chance-upper LP
  `chanceUpperOpt`, weak Liouville predicate `IsWeakLiouville`, infinite-dimensional measure program
  `measureProgramOpt`, TV norm bounds (`measureProgram_tv_bounds`), fixed-time upper bound
  (`worstCaseFixedTimeProb_le_measureProgramOpt`), and attainment (`measureProgramOpt_attained`).
- [`FunctionalProgram.lean`](Papers/arxiv_2608_20121/FunctionalProgram.lean): Dual barrier-certificate functional program
  (`IsFunctionalProgramFeasible`, `functionalProgramOpt`) and weak duality
  (`measureProgramOpt_le_functionalProgramOpt`).
- [`Duality.lean`](Papers/arxiv_2608_20121/Duality.lean): Predual space `DualPredual`, weak-star primal embedding
  `primalEmbed`, Prokhorov weak-star closedness (`isClosed_primalImageSet`,
  `isClosed_primalImageCone`), and Hahn–Banach strong duality
  (`measureProgramOptEReal_eq_functionalProgramOptEReal`,
  `measureProgramOpt_eq_functionalProgramOpt`).
- [`NoGap.lean`](Papers/arxiv_2608_20121/NoGap.lean): First-hitting stopping time `firstHittingTime`, stopping-time
  feasibility (`worstCaseHittingProb_le_measureProgramOpt`), barrier upper bound
  (`hittingProb_le_functionalProgram`), backward-flow transport (`measureProgram_le_hittingProb`),
  and zero-gap tightness (`measureProgramOpt_eq_worstCaseHittingProb`,
  `functionalProgramOpt_eq_worstCaseHittingProb`).
- [`MomentSOS.lean`](Papers/arxiv_2608_20121/MomentSOS.lean): Semialgebraic sets (`semialgebraicSetSpace`,
  `semialgebraicSetXT`), SDP matrix bridges, generalized $\mathcal{S}$-procedure, finite-order
  moment (`momentProgramOpt`) and SOS (`sosProgramOpt`, `spatialSOSProgramOpt`) programs, weak
  Moment–SOS duality, and Putinar asymptotic convergence (`tendsto_sosProgramOpt`,
  `tendsto_momentProgramOpt`).
- [`Ambiguity.lean`](Papers/arxiv_2608_20121/Ambiguity.lean): Box moment ambiguity (`IsAmbiguityInitMeasure`,
  `ambiguityMeasureOpt`, `ambiguityFunctionalOpt`, `ambiguityEpigraphObj`), exact vs. literal
  display `(18a)` comparison (`ambiguityEpigraphObj_lt_paper`,
  `ambiguityEpigraphPaperOpt_gt_ambiguityWorstCaseHittingProb`), ambiguity strong duality, box
  monotonicity, and time-varying unsafe sets (`timeVaryingMeasureOpt`, `timeVaryingFunctionalOpt`).
- [`AmbiguityMomentSOS.lean`](Papers/arxiv_2608_20121/AmbiguityMomentSOS.lean): Finite-dimensional Moment–SOS programs under
  box moment ambiguity (`ambiguityMomentOpt`, `ambiguitySOSOpt`, `ambiguitySOSEpigraphOpt`,
  `ambiguitySpatialSOSOpt`), box and hierarchy-order monotonicity, weak duality, and Putinar
  asymptotic convergence (`tendsto_ambiguitySOSOpt`, `tendsto_ambiguityMomentOpt`).
- [`TimeVaryingDuality.lean`](Papers/arxiv_2608_20121/TimeVaryingDuality.lean): Predual Banach space `TVDualPredual`,
  weak-star primal embedding `tvPrimalEmbed`, Prokhorov weak-star closedness
  (`isClosed_tvPrimalImageSet`, `isClosed_tvPrimalImageCone`), and unconditional Hahn–Banach
  strong duality for time-varying unsafe sets (`timeVaryingMeasureOpt_eq_timeVaryingFunctionalOpt`).
- [`TimeVaryingMomentSOS.lean`](Papers/arxiv_2608_20121/TimeVaryingMomentSOS.lean): Joint space-time semialgebraic sets
  (`semialgebraicSetJoint`), finite-order Moment–SOS programs (`timeVaryingMomentOpt`,
  `timeVaryingSOSOpt`), weak duality, and Putinar asymptotic convergence
  (`tendsto_timeVaryingSOSOpt`, `tendsto_timeVaryingMomentOpt`).
- [`TimeVaryingNoGap.lean`](Papers/arxiv_2608_20121/TimeVaryingNoGap.lean): First-hitting stopping time
  (`timeVaryingFirstHittingTime`), backward-flow transport (`timeVaryingMeasure_le_hittingProb`),
  and zero-gap tightness for time-varying unsafe sets
  (`timeVaryingMeasureOpt_eq_timeVaryingWorstCaseHittingProb`,
  `timeVaryingFunctionalOpt_eq_timeVaryingWorstCaseHittingProb`).
- [`RationalSystems.lean`](Papers/arxiv_2608_20121/RationalSystems.lean): Augmented `(t, x, u)` polynomial evaluation
  `evalXUT`, Assumption 5 smoothness (`HasConstantStrictSignOn`, `isSmoothOn_inv_smul`), algebraic
  lifting (`IsRationalLift`, `exists_rationalLift_of_quotient`), and repaired lifted rational
  measure program (`IsRationalWeakLiouville`, `rationalMeasureOpt`,
  `worstCaseFixedTimeProb_le_rationalMeasureOpt`).
- [`RationalMoments.lean`](Papers/arxiv_2608_20121/RationalMoments.lean): Measure-induced Riesz functionals
  (`spaceRieszMap`, `xtRieszMap`, `xutRieszMap`), lifted rational moment program
  (`rationalMomentOpt`, `worstCaseFixedTimeProb_le_rationalMomentOpt`), planar two-body lifting
  (`rationalLift_twoBody`), and feasible 1D witness (`rationalSystem_nonvacuity_witness`).
- [`Examples.lean`](Papers/arxiv_2608_20121/Examples.lean): Section 6.1 cubic academic example (`academicField`,
  `academicPolyMeasure`, `academic_tendsto_hierarchies`, `academic_ambiguity_mono`) and Section
  6.2 planar two-body orbital example (`twoBodyField`, `twoBodyTaylorPoly`,
  `twoBodyTaylor_deriv_match`, `orbitScaledPoly`, `orbit_moments_feasible`,
  `orbit_tendsto_hierarchies`, `orbit_ambiguity_mono`, `orbit_movingK_bounds`,
  `orbit_movingK_tendsto_hierarchies`).
- [`MonteCarlo.lean`](Papers/arxiv_2608_20121/MonteCarlo.lean): Appendix B empirical Monte Carlo estimator (`mcHitEstimator`),
  strong law convergence (`mcHitEstimator_tendsto_ae`), central limit theorem (`mcHitEstimator_clt`),
  non-certification (`mcHitEstimator_pos_prob_deviation`), Section 6.2 Case 3 time-pseudomoment
  convergence (`tendsto_timePseudomoment_dirac_prod`), and structural counterexamples
  (`noGap_fixedTime_counterexample`, `momentLiouv_degree_counterexample`,
  `rationalMarginal_liouv_counterexample`).

## Formalization Notes

The following notes record five statement discrepancies identified while formalizing
`sn-article.tex` (*Worst-Case Probability Bounds for Finite-Horizon Safety under Moment
Uncertainty*, Renato Loureiro and Torbjørn Cunis, `arXiv:2608.20121v1`), together with the
corresponding Lean 4 counterexamples and repaired formulations under standard Lean axioms
(`namespace Papers.arxiv_2608_20121`):

1. Fixed-time `worstCaseFixedTimeProb` vs. free-terminal-time `worstCaseHittingProb` in Theorem 3 (`noGap_fixedTime_counterexample`, repaired in `measureProgramOpt_eq_worstCaseHittingProb`).
2. Weak Liouville degree bound $2d - d^\circ f$ in constraint `(15b)` of the moment program `(15)` (`momentLiouv_degree_counterexample`, repaired in `IsMomentProgramFeasible`).
3. Missing $1/2$ factor on $(\overline{b}_{\bm{\alpha}} - \underline{b}_{\bm{\alpha}}) t_{\bm{\alpha}}$ in display `(18a)` (`ambiguityEpigraphObj_lt_paper`, `ambiguityEpigraphPaperOpt_gt_ambiguityWorstCaseHittingProb`, repaired in `ambiguityEpigraphObj`).
4. Marginalization order $\mathcal{L}^\dagger_\zeta \pi_\#^{\mathbf{x},t} \mu$ in Appendix C (`rationalMarginal_liouv_counterexample`, repaired in `IsRationalWeakLiouville`).
5. Section 6.2 index typo $\tilde{r}_1^2$ (`orbitScaledPoly`) and ambient intersection in `orbitK` and `orbitMovingK` (`Examples.lean`).

---

### 1. Theorem 3 vs. Problem 1: Fixed-Time vs. Trajectory Hitting Probability

- **Source reference**: `arXiv:2608.20121v1` (`sn-article.tex`):
  - Problem 1 (eq. `(2)`, lines 277–289): defines $\mathfrak{P}^\star$ over a single deterministic time $\tau \in \bm{T}$ (`worstCaseFixedTimeProb`).
  - Measure program `(10)` and Theorem 1 (lines 436–438; proof at line 489): introduces the free-terminal-time measure program and establishes $P^\star \ge \mathfrak{P}^\star$, with line 489 clarifying that the intended target integral is $\int_{\bm{X}_0} \mathbf{1}_{\bm{K}}(\psi(\tau \mid \mathbf{x}_0))\,\mathrm{d}\mu_0(\mathbf{x}_0)$.
  - Theorem 3 (lines 540–543): asserts zero-gap equality $P^\star = \mathfrak{P}^\star$ between the measure program `(10)` and Problem 1.
- **Discrepancy**: Problem 1 defines $\mathfrak{P}^\star$ using a supremum over a single deterministic time $\tau \in \bm{T}$ shared across all initial states $\mathbf{x}_0 \sim \mu_0$ (`worstCaseFixedTimeProb`), and lines 283 and 489 write the target integral as $\int_{\bm{K}} \psi(\tau \mid \mathbf{x}_0)\,\mathrm{d}\mu_0(\mathbf{x}_0)$ where the proof of Theorem 1 (line 489) shows the intended expression is $\int_{\bm{X}_0} \mathbf{1}_{\bm{K}}(\psi(\tau \mid \mathbf{x}_0))\,\mathrm{d}\mu_0(\mathbf{x}_0)$. Theorem 3 states $P^\star = \mathfrak{P}^\star$ for the free-terminal-time measure program `(10)`, where $\mu_{\mathrm{T}} \in \mathcal{M}_+(\bm{T} \times \bm{X})$ allows each trajectory to stop at its own state-dependent time. In general, `worstCaseFixedTimeProb` can be strictly smaller than both the measure-program optimum $P^\star$ and the trajectory hitting probability $\sup_{\mu_0} \mu_0(\{\mathbf{x}_0 \mid \exists t \in \bm{T},\, \psi(t \mid \mathbf{x}_0) \in \bm{K}\})$ (`worstCaseHittingProb`).
- **Formal counterexample**: `Papers.arxiv_2608_20121.noGap_fixedTime_counterexample` (`Papers/arxiv_2608_20121/MonteCarlo.lean`), on $\dot{x} = 1$, $T = 1$, $X = [-1, 2]$, $X_0 = [-1, 0]$, $K = [0, 1/4]$, $b_1 = -1/2$, $b_2 = 1/2$, proves that all standing assumptions hold and yet
  $$\text{worstCaseFixedTimeProb} = \tfrac{1}{2} < 1 = \text{worstCaseHittingProb} = \text{measureProgramOpt} = \text{functionalProgramOpt}.$$
- **Repaired formulation**: `Papers.arxiv_2608_20121.worstCaseFixedTimeProb_le_measureProgramOpt` (`MeasureProgram.lean`) retains the upper bound for fixed-time safety (Theorem 1), while `Papers.arxiv_2608_20121.measureProgramOpt_eq_worstCaseHittingProb` and `Papers.arxiv_2608_20121.functionalProgramOpt_eq_worstCaseHittingProb` (`NoGap.lean`) prove exact zero-gap tightness for the trajectory hitting probability `worstCaseHittingProb`.

---

### 2. Moment-Program Liouville Degree Bound in Constraint `(15b)`

- **Source reference**: `sn-article.tex:770` (`arXiv:2608.20121v1`, Section 5.1, Moment Program `(15)`, weak Liouville constraint `(15b)`).
- **Discrepancy**: Display `(15b)` indexes the finite-dimensional weak Liouville constraints by $(\bm{\alpha}, \beta) \in \mathbb{N}^{n+1}_{\le 2d - d^\circ f}$, where $d^\circ f$ denotes the half-degree $\lceil \deg f / 2 \rceil$ (or degree bound on $f$). Because $\deg f$ contributes $\deg f - 1$ to $\deg(\mathcal{L}_f v)$ and $\lceil \deg f / 2 \rceil < \deg f$ for $\deg f \ge 3$ (while at $d = 1$ with linear $f$, $2d - d^\circ f = 1$ excludes quadratic test monomials $v$ whose Lie derivative still has degree $\le 2d = 2$), indexing solely by $\deg v \le 2d - d^\circ f$ can omit valid moment constraints of order $\le 2d$, creating a strict duality gap against the order-$d$ SOS program.
- **Formal counterexample**: `Papers.arxiv_2608_20121.momentLiouv_degree_counterexample` (`Papers/arxiv_2608_20121/MonteCarlo.lean`), on $\dot{x} = -x$, $T = 1$, $X = [-1, 1]$, $X_0 = \{0\}$, $K = \{-1, 1\}$ at order $d = 1$, proves `sosProgramOpt 1 ≤ 0` while exhibiting degree-$1$ PSD Riesz functionals satisfying the Liouville constraint for all $v$ with $\deg v \le 2(1) - 1 = 1$ and attaining $L_{\mathrm{a}}(1) = 1 > 0$.
- **Repaired formulation**: `Papers.arxiv_2608_20121.IsMomentProgramFeasible` (`MomentSOS.lean`) enforces the weak Liouville identity for all test polynomials $v$ satisfying both $v.\mathrm{totalDegree} \le 2d$ and $(\mathcal{L}_f v).\mathrm{totalDegree} \le 2d$, restoring weak Moment–SOS duality (`momentProgram_le_spatialSOSProgram`) and asymptotic convergence (`tendsto_momentProgramOpt`).

---

### 3. Epigraph Objective Factor in Display `(18a)`

- **Source reference**: `sn-article.tex:876, 883` (`arXiv:2608.20121v1`, Section 5.3, epigraph reformulation `(18)`, objective display `(18a)`; note that the additional epigraph constraints appear on the subsequent constraint line of `(18)`).
- **Discrepancy**: In deriving the convex epigraph reformulation `(18a)` (line 883) from the $|\gamma_{\bm{\alpha}}|$ minimax objective on line 876, factoring $-\tfrac{1}{2}$ in front of the first sum omits the factor $\tfrac{1}{2}$ on the second term $(\overline{b}_{\bm{\alpha}} - \underline{b}_{\bm{\alpha}}) t_{\bm{\alpha}}$.
- **Formal counterexample**: `Papers.arxiv_2608_20121.ambiguityEpigraphObjPaper_sub_ambiguityEpigraphObj`, `Papers.arxiv_2608_20121.ambiguityEpigraphObj_lt_paper`, and `Papers.arxiv_2608_20121.ambiguityEpigraphPaperOpt_gt_ambiguityWorstCaseHittingProb` (`Papers/arxiv_2608_20121/Ambiguity.lean`) formalize the literal display expression as `ambiguityEpigraphObjPaper`, proving that it strictly exceeds `ambiguityEpigraphObj` whenever $\underline{b}_{\bm{\alpha}} < \overline{b}_{\bm{\alpha}}$ and $\gamma_{\bm{\alpha}} \neq 0$, and that on $X = X_0 = [-1, 1]$, $K = [1/2, 1]$, $T = 0$, $b_1 \in [-1/2, 0]$, `ambiguityWorstCaseHittingProb ≤ 2/3` while every feasible epigraph tuple gives `ambiguityEpigraphObjPaper ≥ 5/6`.
- **Repaired formulation**: `Papers.arxiv_2608_20121.ambiguityEpigraphObj` (`Ambiguity.lean`) retains the $\tfrac{1}{2}$ factor on $(\overline{b}_{\bm{\alpha}} - \underline{b}_{\bm{\alpha}}) t_{\bm{\alpha}}$, giving `ambiguityFunctionalOpt_eq_ambiguityEpigraphOpt` and zero-gap duality `ambiguityMeasureOpt_eq_ambiguityFunctionalOpt`.

---

### 4. Rational Systems Weak Liouville Operator Order in Appendix C

- **Source reference**: `sn-article.tex:1384, 1394, 1424, 1432` (`arXiv:2608.20121v1`, Appendix C: rational weak Liouville equation, lifted measure program, and lifted moment program).
- **Discrepancy**: The rational weak Liouville equation, lifted measure program, and lifted moment program in Appendix C (lines 1384, 1394, 1424, and 1432) write $\mu_{\mathrm{T}} = \delta_0 \otimes \mu_0 + \mathcal{L}^\dagger_\zeta \pi_\#^{\mathbf{x}, t}\mu$ (and $\langle \mathcal{L}_\zeta(\mathbf{x}^{\bm{\alpha}} t^\beta), \pi_\#^{\mathbf{x}, t}\mu \rangle$), applying the $(\mathbf{x}, t)$-marginalization $\pi_\#^{\mathbf{x}, t}$ before $\mathcal{L}^\dagger_\zeta$. Because the lifted polynomial vector field $\zeta(\mathbf{x}, u, t)$ depends on the auxiliary variable $u$, marginalizing out $u$ beforehand loses the $u$-dependence of $\zeta$.
- **Formal counterexample**: `Papers.arxiv_2608_20121.rationalMarginal_liouv_counterexample` (`Papers/arxiv_2608_20121/MonteCarlo.lean`), for $\dot{x} = x / (1 + x^2)$ with $\phi(x, u, t) = (1 + x^2) u - 1$ and $\zeta(t, x, u) = u x$, proves that the canonical lifted occupation measure satisfies `IsRationalWeakLiouville` while marginalizing out $u$ (`projXT μ`) and evaluating $\zeta$ at $u = 0$ violates `IsWeakLiouville`.
- **Repaired formulation**: `Papers.arxiv_2608_20121.IsRationalWeakLiouville` (`RationalSystems.lean`) tests `lieDerivLifted ζ v` directly against the lifted measure $\mu$ on $\mathbb{R} \times \text{StateSpace } n \times \mathbb{R}$, yielding `worstCaseFixedTimeProb_le_rationalMeasureOpt` (`RationalSystems.lean`) and `worstCaseFixedTimeProb_le_rationalMomentOpt` (`RationalMoments.lean`).

---

### 5. Section 6.2 Index Typo and Unsafe-Set Ambient Intersection

- **Source reference**: `sn-article.tex:1055, 1110, 1212` (`arXiv:2608.20121v1`, Section 6.2: second-order polynomial approximation and Cases 1 & 3).
- **Notes**:
  - Line 1055 prints $\tilde{r}_1^2$ for the square of the first scaled position coordinate $\tilde{r}_x$; `orbitScaledPoly` (`Examples.lean`) uses `X (Fin.castSucc 0) ^ 2` corresponding to $\tilde{r}_x^2$.
  - Line 1110 omits $\tilde{\mathbf{x}} \in \tilde{\bm{X}}$ when writing $\bm{K} = \{\tilde{\mathbf{x}} \in \mathbb{R}^4 : 0.01 - \|\tilde{\mathbf{r}} - \tilde{\mathbf{r}}_{\bm{K}}\|_2^2 \ge 0\}$, even though Assumption 4 requires $\bm{K} \subset \bm{X}$ for compactness (velocities $\tilde{v}_x, \tilde{v}_y$ are otherwise unbounded); `orbitK` (`Examples.lean`) intersects the position disk with `orbitX` so compactness and Archimedean certificates hold.
  - Similarly, line 1212 writes $\bm{K} := \{(\tilde{\mathbf{x}}, \tilde{t}) \in \mathbb{R}^4 \times \mathbb{R}_{\ge 0} : 0.005 - \|\tilde{\mathbf{r}} - \tilde{\mathbf{r}}_0 - \mathfrak{v}\tilde{t}\|_2^2 \ge 0\}$ without intersecting with $\tilde{\bm{X}} \times [0, 1]$ (despite line 1223 requiring $\bm{K} \subset \bm{X} \times \bm{T}$); `orbitMovingK` and `orbitMovingKGens` (`Examples.lean`) intersect with `[0, 1] × orbitX` so compactness and Archimedean certificates hold.
