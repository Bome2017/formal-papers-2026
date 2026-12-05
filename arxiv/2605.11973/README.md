# Stochastic Ordering under Weaker Likelihood-Ratio Shape Conditions (`arXiv:2605.11973`)

Complete, `sorry`-free Lean 4 (`v4.36.0`, `module` system) formalization of Zakaria Derbazi,
*"Stochastic Ordering under Weaker Likelihood-Ratio Shape Conditions"* (`arXiv:2605.11973v1`),
verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All line references below refer to the compiled LaTeX source
`stoch_order_lr_shape.tex` (`arXiv:2605.11973v1`, `2026-05-12`).
Every discrepancy listed here is accompanied by a formally proved counterexample theorem in
[`ErrataWitnesses.lean`](Papers/arxiv_2605_11973/ErrataWitnesses.lean).

### 1. Corollary 2.2 (lines 229–238): Unimodal Mode Attainment on Open Intervals

- **Source statement (`stoch_order_lr_shape.tex`, lines 229–238)**:
  > Let $P$ and $Q$ be probability measures on $E$ with common support interval $J \subseteq E$ and
  > finite left endpoint $x_0 := \inf J$. If $P \le_{\mathrm{lc}} Q$, then $\ell$ is unimodal on
  > $J$ and $P \le_{\mathrm{st}} Q \iff P \le_{\mathrm{hr}} Q \iff \ell(x_0+) \ge 1$.
  > *Proof.* Since $P \le_{\mathrm{lc}} Q$, $\ell$ is log-concave on $J$, hence unimodal
  > [Karlin, 1968]. Applying Theorem 2.1 with $S = J$ and $x_* = x_0$
  > gives the equivalence.
- **Note**: Under Definition 1.1 (lines 113–116), unimodality on
  $J$ requires the existence of a **mode $m \in J$** such that $\ell$ is nondecreasing on
  $J \cap (-\infty, m]$ and nonincreasing on $J \cap [m, \infty)$. When $J$ is left-open (for
  example $J = (0, \infty)$ as in Example 2.4 for Gamma distributions) and $\ell$ is strictly
  decreasing on $J$, $\ell$ is log-concave on $J$ and the superlevel sets $\{x \in J : \ell(x) \ge c\}$
  are still intervals, so the equivalence $P \le_{\mathrm{st}} Q \iff P \le_{\mathrm{hr}} Q \iff \ell(x_0+) \ge 1$
  remains valid, **but $\ell$ attains no mode $m \in J$** (so `IsUnimodalOn ℓ J` fails unless
  either $x_0 \in J$ or $\ell$ attains a maximum on $J$).
- **Formalization & Counterexample**:
  - `cor_lc_endpoints_real` and `cor_lc_endpoints_real_exists_limit` in
    [`UnimodalCriteria.lean`](Papers/arxiv_2605_11973/UnimodalCriteria.lean) prove the endpoint equivalence
    $P \le_{\mathrm{st}} Q \iff P \le_{\mathrm{hr}} Q \iff \ell(x_0+) \ge 1$ directly from relative
    log-concavity (via convexity of superlevel sets), without requiring $x_0 \in J$ or mode
    attainment; when $x_0 \in J$, `IsLogConcaveRealOn.isUnimodalOn_of_exists_max` also yields
    `IsUnimodalOn ℓ J` with mode $x_0$.
  - `cor_lc_endpoints_no_mode_witness` in [`ErrataWitnesses.lean`](Papers/arxiv_2605_11973/ErrataWitnesses.lean) proves for
    $P = \mathrm{Exp}(2)$ and $Q = \mathrm{Exp}(1)$ on $J = (0, \infty)$ that
    `RelativeLogConcaveRealLe` holds (`log ℓ(x) = log 2 - x`), `StochLe` and `HazardRateOrderLe`
    hold, yet `¬ IsUnimodalOn (densityRatio fP fQ) (Set.Ioi 0)`.

### 2. Lemma 2.6 (lines 311–318) & Proposition 2.8 (lines 337–345): Strict Positivity Near $x_0$ When $\phi(x_0) = 0$

- **Source statement (`stoch_order_lr_shape.tex`, lines 317 & 340)**:
  > ... where the forward implication additionally requires that, in the case $\phi(x_0) = 0$,
  > $\phi$ is nonnegative on a right-neighbourhood of $x_0$ [Proposition 2.8: $\ell \ge 1$ on a
  > right-neighbourhood of $x_0$].
- **Note**: Non-strict inequality $\phi \ge 0$ (i.e. $\ell \ge 1$) on a right-neighbourhood
  of $x_0$ allows $\phi \equiv 0$ on $(x_0, x_0 + \delta)$ followed by a sign change to $\phi < 0$,
  then $\phi > 0$, then $\phi \le 0$ — which still has at most two sign changes ($0$, $-$, $+$, $-$)
  and a nonpositive right tail, while making $I(x) = \int_{[x_0, x)} \phi \, d\mu < 0$ and hence
  $\mathbb{E}[\phi(X) \mid X \ge x] > 0$. The forward direction requires **strict** positivity
  $\phi(z) > 0$ (i.e. $\ell(z) > 1$) on $(x_0, x_0 + \delta) \cap J$ when $\phi(x_0) = 0$.
- **Formalization & Counterexample**:
  - `lem_tail_mean_sign_forward_real`, `lem_tail_mean_sign_forward_int`, `prop_ylp_kernel_real`,
    and `prop_ylp_kernel_int` in [`SignPatternCriteria.lean`](Papers/arxiv_2605_11973/SignPatternCriteria.lean) state the
    strengthened boundary condition `φ x₀ = 0 → ∃ δ > 0, ∀ z ∈ J, x₀ < z → z < x₀ + δ → 0 < φ z`.
  - `lem_tail_mean_sign_zero_flat_witness` in [`ErrataWitnesses.lean`](Papers/arxiv_2605_11973/ErrataWitnesses.lean)
    constructs `flatZeroStepScore` ($0$ on $[0, 1]$, $-1$ on $(1, 2]$, $+2$ on $(2, 3]$, $-1$ on
    $(3, 4]$) under $\mu = U[0, 4]$ on $J = [0, 4]$, proving that $\mathbb{E}_\mu[\phi(X)] = 0$,
    `HasTwoSignChangesNonposTail` holds, $\phi(0) = 0$, and $\phi \ge 0$ (identically $0$) on
    $(0, 1)$, yet $\mathbb{E}_\mu[\phi(X) \mid X \ge 2] = 1/2 > 0$.

### 3. Lemma 2.6 (line 330): Converse Direction on $\mathbb{R}$ When $\mu(\{x_0\}) = 0$

- **Source statement (`stoch_order_lr_shape.tex`, lines 315 & 330)**:
  > $\mathbb{E}[\phi(X) \mid X \ge x] \le 0$ for every $x \in J$ with $\bar F_\mu(x) > 0 \iff \phi(x_0) \ge 0$.
  > *Proof (line 330).* Conversely, if $\phi(x_0) < 0$, then $I(x) < 0$ on some
  > right-neighbourhood of $x_0$ where $\bar F_\mu(x) > 0$, and therefore $D(x) > 0$ there.
- **Note**: On $E = \mathbb{R}$, when $\mu$ has no atom at $x_0$ ($\mu(\{x_0\}) = 0$),
  modifying $\phi$ at the single point $x_0$ does not change $I(x) = \int_{[x_0, x)} \phi \, d\mu$
  or $D(x) = \mathbb{E}_\mu[\phi(X) \mid X \ge x]$ for any $x \in J$, even when $\phi$ has at most
  two sign changes on $J$. (On $\mathbb{Z}$ with counting measure, every point has mass $1$ in the
  reference measure and the converse holds unconditionally for positive-support densities, or
  whenever $\mu(\{x_0\}) > 0$; on $\mathbb{R}$, right-continuity of $\phi$ at $x_0$ is needed.)
- **Formalization & Counterexample**:
  - `lem_tail_mean_sign_backward_real` in [`SignPatternCriteria.lean`](Papers/arxiv_2605_11973/SignPatternCriteria.lean)
    explicitly includes `ContinuousWithinAt φ J x₀` for the converse implication on $\mathbb{R}$,
    while `lem_tail_mean_sign_backward_int` proves the converse unconditionally on $\mathbb{Z}$
    when `0 < μ.real {x₀}`.
  - `lem_tail_mean_sign_converse_atom_witness` in [`ErrataWitnesses.lean`](Papers/arxiv_2605_11973/ErrataWitnesses.lean)
    constructs `atomJumpLinearScore` ($\phi(0) = -1$ and $\phi(x) = 1 - 2x$ for $x \in (0, 1]$)
    under $\mu = U[0, 1]$ on $J = [0, 1]$, proving that $\mathbb{E}_\mu[\phi(X)] = 0$,
    `HasTwoSignChangesNonposTail` holds, and $\mathbb{E}_\mu[\phi(X) \mid X \ge x] \le 0$ for all
    $x \in [0, 1)$, yet $\phi(0) = -1 < 0$.

## Source & Attribution

- **Title**: *Stochastic Ordering under Weaker Likelihood-Ratio Shape Conditions*
- **Author(s)**: Z. Derbazi
- **Copyright**: Copyright © 2026 Z. Derbazi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.11973 (`arXiv:2605.11973`); arXiv math.ST (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  files are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Reusable `PaperLib` Modules Added

- [`PaperLib/Order/Monotone/UnimodalOn.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Order/Monotone/UnimodalOn.lean):
  universe-polymorphic quasiconcave/unimodal predicate `IsUnimodalOn` on preordered sets, mode
  selection (`IsUnimodalOn.mode`), order-connected superlevel sets
  (`IsUnimodalOn.ordConnected_preimage_Ici`), right-hand limits
  (`IsUnimodalOn.exists_tendsto_nhdsGT_ennreal`, `IsUnimodalOn.exists_tendsto_nhdsGT_real`), and
  log-concave unimodality (`ConcaveOn.isUnimodalOn_of_exists_max`).
- [`PaperLib/Analysis/SpecialFunctions/DigammaInequalities.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/SpecialFunctions/DigammaInequalities.lean):
  Gauss/Euler harmonic-sum series for `Real.digamma`, strict concavity
  (`Real.concaveOn_digamma_Ioi`), strict monotonicity (`Real.strictMonoOn_digamma_Ioi`), the
  half-step inequality `Real.digamma_add_half_sub_digamma_gt`, and strict monotonicity of the
  half-Student normalizing constant (`Real.strictMonoOn_halfStudentNormConst`).

## Paper Modules (`namespace Papers.arxiv_2605_11973`)

- [`Papers/arxiv_2605_11973.lean`](Papers/arxiv_2605_11973/): public root barrel re-exporting all
  submodules below.
- [`Prelims.lean`](Papers/arxiv_2605_11973/Prelims.lean): Section 1 (Preliminaries) likelihood ratios
  (`densityRatio`, `rnDerivRatio`, `supportUnion`), forward differences (`fwdDiff`, `fwdDiff2`),
  unimodality and log-concavity (`IsUnimodalOn`, `IsLogConcaveRealOn`, `IsLogConcaveIntOn`),
  stochastic orders (`upperTail`, `StochLe`, `HazardRateOrderLe`, `LikelihoodRatioOrderLe`,
  `RelativeLogConcaveRealLe`, `RelativeLogConcaveIntLe`) bridged to
  `PaperLib.Probability.Coupling.StochasticOrder` and `PaperLib.Statistics.Survival.Orderings`,
  derivative/difference tests `(140)`–`(144)`, and Figure 1 shape
  implications (`HasTwoRootsNegTail`, `HasTwoSignChangesNonposTail`,
  `shapeChain_lc_imp_twoSignChanges`, `shapeChain_twoRoots_imp_twoSignChanges`,
  `shapeChain_twoRoots_imp_superlevel_interval`, `shapeChain_unimodal_imp_superlevel_interval`,
  `shapeChain_unimodal_not_imp_twoRoots`).
- [`UnimodalCriteria.lean`](Papers/arxiv_2605_11973/UnimodalCriteria.lean): Section 2.1 unimodal and log-concave endpoint
  criteria:
  - Theorem 2.1: `thm_unimodal_criterion_real`,
    `thm_unimodal_criterion_real_exists_limit`, and `thm_unimodal_criterion_int`.
  - Corollary 2.2: `cor_lc_endpoints_real`,
    `cor_lc_endpoints_real_exists_limit`, and `cor_lc_endpoints_int`.
  - Corollary 2.3: `cor_lc_lr_real` and `cor_lc_lr_int`.
- [`UnimodalExamples.lean`](Papers/arxiv_2605_11973/UnimodalExamples.lean): Section 2.1 worked examples on canonical
  `TauCeti` probability measures:
  - Example 2.4: `ex_gamma_relativeLogConcave_iff`,
    `ex_gamma_stoch_and_hr_iff`.
  - Example 2.5: `ex_halfStudent_unimodal_and_not_lc`,
    `ex_halfStudent_stoch_and_hr`.
- [`SignPatternCriteria.lean`](Papers/arxiv_2605_11973/SignPatternCriteria.lean): Section 2.2 conditional tail-mean and
  sign-pattern criteria:
  - Lemma 2.6: `conditionalTailMean`, `lem_tail_mean_sign_real`,
    `lem_tail_mean_sign_int`.
  - Proposition 2.8: `prop_ylp_kernel_real` and `prop_ylp_kernel_int`.
  - Proposition 2.9: `prop_ylp_one_sided_score_real` and `prop_ylp_one_sided_score_int`.
- [`SignPatternExamples1.lean`](Papers/arxiv_2605_11973/SignPatternExamples1.lean): Example 2.10
  Cases `(A)`–`(C)`:
  - Case `(A)` (`HN(1)` vs `Exp(1/2)`): `ex_ylp_caseA_halfNormal_vs_exp`.
  - Case `(B)` (folded-normal `|Z₁|` vs `|Z₂|` general endpoint criterion & concrete non-log-concave
    witness `N(1/2, (1/2)²)` vs `N(0, 1)`): `ex_ylp_caseB_foldedNormal_general`,
    `ex_ylp_caseB_foldedNormal_witness`.
  - Case `(C)` (flat middle + light right tail vs `Exp(1)`): `ex_ylp_caseC_flat_middle_exp`.
- [`SignPatternExamples2.lean`](Papers/arxiv_2605_11973/SignPatternExamples2.lean): Example 2.10
  Cases `(D)`–`(F)`:
  - Case `(D)` (three zeros of `log ℓ` on `[0, 1]` vs `U[0, 1]`): `ex_ylp_caseD_three_zeros_uniform`.
  - Case `(E)` (discrete zero-inflated Poisson vs `Poi(r)`): `ex_ylp_caseE_zero_inflated_poisson`.
  - Case `(F)` (nonincreasing likelihood ratio with flat plateau `[1/4, 3/4]` vs `U[0, 1]`):
    `ex_ylp_caseF_flat_plateau_uniform`.
- [`ErrataWitnesses.lean`](Papers/arxiv_2605_11973/ErrataWitnesses.lean): Formal counterexample theorems documenting three
  boundary-hypothesis discrepancies in `stoch_order_lr_shape.tex` (detailed in
  [Formalization Notes](#formalization-notes)).
