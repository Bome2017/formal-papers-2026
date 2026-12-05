# Inference Under Nonignorable Missingness with a Weak Shadow Variable (`arXiv:2610.14695v1`)

Lean 4 (`v4.36.0`) formalization of Michael Bücker, *"The price of a weak shadow variable: inference under nonignorable missingness as relevance vanishes"*, `arXiv:2610.14695v1` (`manuscript.tex`), built on `Mathlib`, `TauCeti`, and `PaperLib` under standard Lean axioms.

## Source & Attribution

- **Title:** The price of a weak shadow variable: inference under nonignorable missingness as relevance vanishes
- **Author:** Michael Bücker
- **Copyright:** Original paper copyright © 2026 the author(s)
- **Source:** https://arxiv.org/abs/2610.14695 (`arXiv:2610.14695v1`, `manuscript.tex`)
- **License:** Creative Commons Attribution 4.0 International (`CC BY 4.0`, https://creativecommons.org/licenses/by/4.0/; legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Warranty (§5):** The work is provided as-is without warranties of any kind.
- **Modifications / Adaptation Notice:** These Lean 4 modules and this `README.md` are an AI-generated mathematical formalization adapted from the source preprint.
- **Non-Endorsement:** No endorsement by or affiliation with the original author(s) or copyright holders is implied.

## Formalization Notes

Every numbered condition, definition, lemma, proposition, theorem, and corollary in `arXiv:2610.14695v1` (`manuscript.tex`) is formalized on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers, together with genuine-carrier counterexamples and sharp repaired statements for four source discrepancies:

1. **Global continuation along the identified curve (Proposition B.1, `manuscript.tex:396-419`):** Local existence and uniqueness (`existsUnique_local_identifiedCurve`) hold unconditionally under the implicit-function hypothesis, whereas global continuation across an interval $\mathcal{S}$ requires precompactness of zeros over compact subintervals $[a,b] \subseteq \mathcal{S}$ so that solutions cannot escape to the boundary or infinity in finite parameter distance (witnessed by $\Phi(s,x) = \arctan x - s$ escaping at $s = \pi/2 \in (-2,2)$ in `Papers.arxiv_2610_14695.erratum_prpCurve_counterexample`; repaired in `Papers.arxiv_2610_14695.existsUnique_global_identifiedCurve`).
2. **Ridge resolvent operator norm and difference bounds (Lemma E.2, `manuscript.tex:1495-1508`, `manuscript.tex:2905-2928`):** The uniform bound $\|E_\lambda\| = O\{(s_2 - \lambda)^{-1}\}$ fails when $\cos\theta < 0$ approaches $-1$ (`Papers.arxiv_2610_14695.erratum_lemResolvent_negCos_unbounded`), whereas at exact $\cos\theta = -1$ the off-diagonal coupling vanishes so $\|E_\lambda\| \le (s_2 - \lambda)^{-1}$ holds (`Papers.arxiv_2610_14695.resolvent_cosTheta_eq_neg_one`) while $s + \lambda\cos\theta = s - \lambda \to 0$ as $\lambda \to s^-$; moreover, the difference bound $\|E_\lambda - E_0\| = O\{\lambda / (s(s_2 - \lambda))\}$ requires the $s^{-1}$ factor in the denominator (witnessed in `Papers.arxiv_2610_14695.erratum_lemResolvent_diff_not_unif_s2`; repaired in `Papers.arxiv_2610_14695.resolvent_fixed_matrix_bound`, `Papers.arxiv_2610_14695.resolvent_schur_bound_uniform`, and `Papers.arxiv_2610_14695.resolvent_schur_bound_of_le_third`).
3. **Ridge representer influence scaling (Proposition E.2, `manuscript.tex:1530-1543`, `manuscript.tex:2930-2957`):** Non-vanishing of the leading $O\{(s + \lambda\cos\theta)^{-1}\}$ influence component requires $u_1^{\mathrm{T}} r \neq 0$ (witnessed in `Papers.arxiv_2610_14695.erratum_prpSdlambda_orth_r`), while uniform-in-$\rho$ relative standard-deviation control requires $\cos\theta > -1$ (e.g. $\cos\theta \ge 0$ with $2\lambda^2 \le s(s_2 - \lambda)$) and carries an additional $O(\lambda / \rho)$ remainder when $\lambda \asymp \rho$ (witnessed in `Papers.arxiv_2610_14695.erratum_prpSdlambda_cross_term_rho`; repaired in `Papers.arxiv_2610_14695.ridgeRepresenterIF_scaling_fixed` and `Papers.arxiv_2610_14695.ridgeRepresenterIF_scaling_uniform`).
4. **Optimizing selector invariance and converse (Proposition I.1 and Proposition I.2, `manuscript.tex:2228-2263`, `manuscript.tex:2302-2317`):** For a binary threshold selector $\eta(t,u) = \mathbf{1}\{u \le t\}$, strict monotonicity holds for the marginal response probability $g(t) = \mathbb{E}_U[\eta(t,U)]$ rather than pointwise in $u$ (`Papers.arxiv_2610_14695.erratum_prpSelection_threshold_not_pointwise_strictMono`), and recovering shadow exclusion from conditional invariance of optimal prediction requires conditional non-determinism `NonDeterministicOutcome P Y Vj Vrest` (`Papers.arxiv_2610_14695.erratum_prpConverse_deterministic_outcome`; repaired in `Papers.arxiv_2610_14695.optimizingSelector_exclusion_implies_invariant`, `Papers.arxiv_2610_14695.exclusion_iff_invisibility`, `Papers.arxiv_2610_14695.coordDrop_exclusion_implies_invariant`, `Papers.arxiv_2610_14695.coordDrop_exclusion_iff_invisibility`, and `Papers.arxiv_2610_14695.binaryThresholdGaussian_witness`).

*(Note: `figures/frontier.pdf` and `figures/profile.pdf` are empirical illustrations of dataset $R^2$ frontiers and profile likelihood curves and do not enter theorem statements.)*

## Module Structure

All declarations live in `namespace Papers.arxiv_2610_14695` and are re-exported by `Papers/arxiv_2610_14695.lean`:

- `Model.lean` — Working propensity (eq. (1)), shadow exclusion (eq. (2)), moment coordinates (eq. (3)), identified curve continuation (Proposition B.1), and relevance factorization (Lemma B.1).
- `TiltDecomposition.lean` — Overlap (Condition C.1), exponential moments (Condition C.2), intercept identification (Lemma C.1), and tilt / $\chi^2$-divergence decomposition (Theorem C.1).
- `EffectiveSampleSize.lean` — Empirical and population effective sample size convergence and upper bounds (Corollary C.1, Corollary C.2).
- `IntegralRepresentation.lean` — Cumulant/tilted-variance integral representation (Theorem C.2), Gaussian exact form (Corollary C.3), variance sandwich (Corollary C.4), atom, power-law, Bernoulli, and uniform tail asymptotics (Corollary C.5).
- `VariancePropagation.lean` — Brascamp–Lieb and Location Fisher information variance propagation bounds (Lemma C.2, Appendix Lemma C.1).
- `DichotomyAndReach.lean` — Bounded vs. unbounded tilt dichotomy (Proposition C.1), relevance-free tilt functional (Proposition D.1), quadratic tail behavior (Proposition D.2), and maximum tilt reach / overflow ceiling (Theorem D.1).
- `RepresenterSetup.lean` — Sieve design matrices, representer coefficients/weights, population estimating equations, and regularity conditions.
- `RepresenterFactorization.lean` — Relevance-parametrized sieve factorization (Lemma E.1, Appendix Lemma C.2) and spectral norm / condition-number scaling (Theorem E.1).
- `RepresenterVarianceOrder.lean` — Exact $L^2$ variance decomposition of the representer influence function into $\rho$-free base and $O(\rho^{-2})$ noise components.
- `DriftingInvertibility.lean` & `DriftingRelevance.lean` — Block cancellation and drifting-relevance ($\rho_n = c / \sqrt{n}$) non-consistency limits (Theorem E.3).
- `SieveGram.lean` & `SieveMisspecification.lean` — Sieve Gram matrix uniform invertibility and $O(\rho^{-2})$ misspecification bias (Proposition E.1, Appendix Proposition C.1, Appendix Corollary C.1).
- `NeumannRemainder.lean` — Matrix resolvent / Neumann expansion (Appendix Lemma C.3) and $O_p(n^{-1})$ stochastic remainder bounds.
- `RepresenterInfluence.lean` — Asymptotic normality of the regularized sieve estimating function (Theorem E.2).
- `ZEstimatorAsymptotics.lean` — Asymptotic normality and influence-function expansion of the sieve Z-estimator $\hat{\beta}_\lambda$ (Theorem E.2).
- `RidgeResolvent.lean`, `RidgeInfluenceScaling.lean`, & `RidgeVarianceScaling.lean` — Singular-subspace Schur complement resolvent bounds (Lemma E.2), ridge influence scaling (Proposition E.2), and MSE surrogate quartic optimal ridge tuning.
- `OptimizingSelector.lean` & `OptimizingSelectorCoord.lean` — Optimizing selector risk-minimization invariance (Proposition I.1), converse (Proposition I.2), coordinate-drop specializations, and Gaussian binary-threshold witness.
- `ErrataCounterexamples.lean` — Genuine-carrier counterexamples for all four source discrepancies plus joint intended-domain non-vacuity witnesses (`representerIF_joint_witness`, `zEstimator_regularity_joint_witness`).
