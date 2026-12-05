# Efficient Convexification of Kolmogorov–Arnold Networks with Polynomial Functional Forms Via a Continuous Graham Scan Approach

## Formalization Notes

The notes below record mathematical discrepancies and formalization-scope notes identified in `arXiv:2604.03871v1` (*Efficient Convexification of Kolmogorov-Arnold Networks with Polynomial Functional Forms Via a Continuous Graham Scan Approach*) during Lean 4 formalization, together with formalized counterexamples and amended statements in `Papers/arxiv_2604_03871/`.

### 1. Global Minimizer Set Equality in Theorem 15(b)

- **Compiled Location**: Section 4.1 (`sections/gam.tex`), Theorem 15(b) and its proof.
- **Original Statement**: For a Monotone Polynomial GAM $M(x) = \Phi\bigl(\sum_{i=1}^d p_i(x_i)\bigr)$ over a box $B = \prod_{i=1}^d [x_i^L, x_i^U]$ with differentiable monotone link $\Phi : \mathbb{R} \to \mathbb{R}$ and convex relaxation $M'(x) = e_I \Phi(P^-(x))$ (increasing $\Phi$) or $M'(x) = e_I \Phi(P^+(x))$ (decreasing $\Phi$), the paper claims
  $$\arg\min_{x \in B} M'(x) = \arg\min_{x \in B} M(x).$$
- **Mathematical Explanation**: While the forward inclusion $\arg\min_{x \in B} M(x) \subseteq \arg\min_{x \in B} M'(x)$ and optimal value equality $\min_{x \in B} M'(x) = \min_{x \in B} M(x)$ hold unconditionally under the paper's standing hypotheses, the reverse inclusion $\arg\min_{x \in B} M'(x) \subseteq \arg\min_{x \in B} M(x)$ can fail in two ways:
  1. Even when $\Phi(z) = z$ is strictly increasing, step 3 of the proof asserts $\arg\min_{z \in [x_i^L, x_i^U]} (e_{[x_i^L, x_i^U]} p_i)(z) = \arg\min_{z \in [x_i^L, x_i^U]} p_i(z)$, which fails whenever $p_i$ attains its minimum at both endpoints $x_i^L$ and $x_i^U$ with interior values strictly larger (since $e_{[x_i^L, x_i^U]} p_i$ is constant on $[x_i^L, x_i^U]$).
  2. Even when every $p_i$ is affine (so $P^- = P = P^+$), the convex envelope $e_I \Phi$ can be flat near $\min_{x \in B} P^-(x)$ (or $\max_{x \in B} P^+(x)$ in the decreasing case) when $\Phi$ is merely monotone (`Monotone Φ` rather than `StrictMono Φ`, or `Antitone Φ` rather than `StrictAnti Φ`), for example when $\Phi$ is constant on a subinterval containing the extremal link value.
- **Counterexample (`mpgam_argmin_counterexample` in [`PKANAndGAM.lean`](Papers/arxiv_2604_03871/PKANAndGAM.lean))**: Take $d = 1$, $B = [0, 2]$, $p_0(x) = -(x - 1)^2$, and $\Phi(z) = z^3 / (1 + z^2)$, which is everywhere differentiable, strictly increasing, and bijective on $\mathbb{R}$. Then $e_{[0,2]} p_0(x) = -1$ for all $x \in [0, 2]$, so $M'(x) = -1/2$ is constant on $[0, 2]$ and $1 \in \arg\min_{x \in [0,2]} M'(x)$, whereas $M(1) = 0 > -1/2 = M(0)$, so $1 \notin \arg\min_{x \in [0,2]} M(x)$.
- **Amended Statements**:
  - Unconditional forward inclusion: `mpgam_argmin_subset` in [`PKANAndGAM.lean`](Papers/arxiv_2604_03871/PKANAndGAM.lean).
  - Exact equality under a strict supporting slope of $\Phi$ at the extremal link input ($\min_{x \in B} P^-(x)$ when $\Phi$ is increasing; $\max_{x \in B} P^+(x)$ when $\Phi$ is decreasing) together with component-wise envelope minimizer/maximizer exactness: `mpgam_argmin_eq_of_supporting_slope` and its derivative corollary `mpgam_argmin_eq_of_deriv_ne_zero` in [`PKANAndGAM.lean`](Papers/arxiv_2604_03871/PKANAndGAM.lean).

### 2. Typographical Misprint in the Displayed Bitangent Formula in Corollary 5

- **Compiled Location**: Section 3.2 (`sections/bitan_no_mark.tex`), Corollary 5.
- **Original Statement**: Given disjoint compact intervals $I_1 \le I_2$ and the unique slope $s_0$ satisfying $p_{I_1}^*(s_0) = p_{I_2}^*(s_0)$, the displayed formula writes
  $$\operatorname{bitan}_p(I_1, I_2)(x) := p(x) + p_{I_1}^*(s_0) = p(x) + p_{I_2}^*(s_0).$$
- **Mathematical Explanation**: As shown in the preceding proof of Lemma 4, the supporting line of slope $s_0$ with intercept $-p_{I_1}^*(s_0) = -p_{I_2}^*(s_0)$ is the affine function
  $$\operatorname{bitan}_p(I_1, I_2)(x) := s_0 x - p_{I_1}^*(s_0) = s_0 x - p_{I_2}^*(s_0).$$
  Writing $p(x) + p_{I_1}^*(s_0)$ instead of $s_0 x - p_{I_1}^*(s_0)$ is a typographical misprint (and is not affine whenever $\deg p \ge 2$).
- **Formalization**: Defined with the exact affine formula `s_0 * x - restrictedConj p I₁.lo I₁.hi s_0` in `bitanFn` and `bitanFn_apply` in [`Bitangent.lean`](Papers/arxiv_2604_03871/Bitangent.lean).

### 3. Exact-Real Scope of Theorem 7 (Algorithm 4)

- **Compiled Location**: Section 3.2, Algorithm 4 and Theorem 7.
- **Formalization Scope**: In [`Bitangent.lean`](Papers/arxiv_2604_03871/Bitangent.lean), Theorem 7 is formalized as an exact-real outer slope-bisection query bound (`doublingBracket_spec`, `bisectBitangentSlope_error`, `bisectBitangentSlope_approx`): given $1 \le L$, $\varepsilon > 0$, and $|p'(x)| \le L$ on $[a_1, b_2]$, `doublingBracket` finds a valid sign bracket $[m, M] \subseteq [-2L, 2L]$ in $\lceil \log_2 \lceil 2L \rceil \rceil$ doubling steps, and `bisectBitangentSlope` approximates the unique bitangent slope `bitanSlope` within $\varepsilon$ in $\lceil \log_2 \lceil (M - m) / \varepsilon \rceil \rceil$ outer bisection steps. Each outer step evaluates the exact restricted conjugate `restrictedConj` (`sSup`) over $\mathbb{R}$ rather than invoking the inner derivative bisection `derivBisect` (formalized separately in `derivBisect_spec` for Lemma 6), and does not model finite-precision $\varepsilon$-error propagation into the affine bitangent $\operatorname{bitan}_p(I_1, I_2)$ or the combined $O(n \log(1/\varepsilon)\log(L/\varepsilon))$ arithmetic runtime.

## Source & Attribution

- **Title**: *Efficient Convexification of Kolmogorov-Arnold Networks with Polynomial Functional Forms Via a Continuous Graham Scan Approach*
- **Author(s)**: Tianwei Li, Daniel Ovalle, Barnabas Poczos, Carl Laird, Ignacio Grossmann, Javier Pena
- **Copyright**: Copyright © 2026 Tianwei Li, Daniel Ovalle, Barnabas Poczos, Carl Laird, Ignacio Grossmann, Javier Pena (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.03871 (`arXiv:2604.03871v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory formalizes the mathematical definitions, algorithms, complexity bounds, and convex relaxation theorems of `arXiv:2604.03871v1` inside `namespace Papers.arxiv_2604_03871` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Section 5 consists solely of empirical solver benchmark comparisons without mathematical definitions, lemmas, propositions, theorems, or corollaries.

## Module Map

- [`Papers/arxiv_2604_03871.lean`](Papers/arxiv_2604_03871/): Top-level umbrella re-exporting all submodules below.
- [`Papers/arxiv_2604_03871/Basic.lean`](Papers/arxiv_2604_03871/Basic.lean): Section 2 — interval ordering `IntervalLe`, convex and concave envelopes (`convexEnv`, `concaveEnv`) over `Convex.convexEnvelopeOf`, restricted Legendre–Fenchel conjugate `restrictedConj` with attainment, continuity, and convexity, and discrete planar Graham scan (`discreteGrahamScan`, Algorithm 1).
- [`Papers/arxiv_2604_03871/ConvexIntervals.lean`](Papers/arxiv_2604_03871/ConvexIntervals.lean): Section 3.1 — closed interval carrier `ClosedInterval`, second-derivative root isolation `rootsInOpen` (Lemma 2), exact partition into maximal convexity intervals `computeConvexIntervals` / `convexIntervals` (Definition 1, Algorithm 3), and $O(n)$ second-derivative evaluation bound `computeConvexIntervals_evalCount_le` (Theorem 3).
- [`Papers/arxiv_2604_03871/Bitangent.lean`](Papers/arxiv_2604_03871/Bitangent.lean): Section 3.2 — bitangent predicate `IsBitangent` (Definition 2), binary slope sign characterization (Lemma 4), existence/uniqueness of bitangents `existsUnique_bitangent` and minorization across concave gaps `bitanFn_le_of_concave_gap` (Corollary 5), derivative bisection `derivBisect` (Lemma 6), and doubling-bracketed exact-real outer slope bisection `bisectBitangentSlope` with explicit doubling and bisection iteration bounds (Algorithm 4, Theorem 7).
- [`Papers/arxiv_2604_03871/GrahamScan.lean`](Papers/arxiv_2604_03871/GrahamScan.lean): Section 3.3 — triple-interval bitangent slope ordering and minorization gluing (Lemma 8), contact-point ordering and one-sided derivative bounds (Lemma 9), Continuous Graham Scan `continuousGrahamScan` (Algorithm 5), and stack invariants with embedded potential claim (Lemma 10).
- [`Papers/arxiv_2604_03871/GrahamEnvelope.lean`](Papers/arxiv_2604_03871/GrahamEnvelope.lean): Section 3.3 — piecewise Graham envelope `grahamEnvelope`, convexity, exactness `grahamEnvelope_eq_convexEnv`, $O(n)$ bitangent query bound `continuousGrahamQueries_le` (Theorem 11), and piecewise-affine/convex breakpoint structure `piecewise_bitan_structure` (Remark 1).
- [`Papers/arxiv_2604_03871/PKANAndGAM.lean`](Papers/arxiv_2604_03871/PKANAndGAM.lean): Section 4 and Section 4.1 — Polynomial Kolmogorov–Arnold Networks `PKAN` (Definition 12), epigraph formulation, recursive interval bounds, valid convex relaxation, Monotone Polynomial GAMs `MPGAM` (Definition 13), component-wise envelopes (Definition 14), envelope monotonicity (`monotoneOn_convexEnv_Icc`, `antitoneOn_convexEnv_Icc`), Theorem 15(a), (c), forward inclusion (b), counterexample `mpgam_argmin_counterexample`, and sharp equality repairs `mpgam_argmin_eq_of_supporting_slope` and `mpgam_argmin_eq_of_deriv_ne_zero`.

## Correspondence with Paper Statements

| Paper Reference | Lean Declaration(s) |
| --- | --- |
| Section 2.2 (Notation) | `IntervalLe`, `IsConvexRelaxation`, `IsConvexEnvelope`, `restrictedConj` |
| Algorithm 1 | `discreteGrahamPop`, `discreteGrahamScan` |
| Lemma 2 & Definition 1 | `rootsInOpen_length_le_deriv2`, `convexIntervals_union_eq`, `convexOn_of_mem_convexIntervals` |
| Algorithm 3 & Theorem 3 | `computeConvexIntervals`, `computeConvexIntervals_evalCount_le` |
| Definition 2 & Lemma 4 | `IsBitangent`, `binary_endpoint_signs`, `exists_bitangent_slope`, `restrictedConj_lt_of_gt`, `restrictedConj_gt_of_lt` |
| Corollary 5 | `existsUnique_bitangent`, `bitanFn`, `bitanFn_le_of_concave_gap` |
| Lemma 6 | `derivBisect`, `derivBisect_spec` |
| Algorithm 4 & Theorem 7 | `doublingBracket`, `bisectBitangentSlope`, `bisectBitangentSlope_error`, `bisectBitangentSlope_approx` |
| Lemma 8 | `bitan_triple_slopes_strict`, `bitan_triple_slopes_le`, `bitan_triple_minorizes` |
| Lemma 9 | `bitan_contact_order_and_deriv` |
| Algorithm 5 & Lemma 10 | `continuousGrahamPop`, `continuousGrahamScan`, `continuousGrahamPop_claim`, `continuousGrahamScan_step_inv`, `continuousGrahamScan_inv` |
| Section 3.3 Graham Envelope & Theorem 11 | `grahamEnvelope`, `grahamEnvelope_le`, `convexOn_grahamEnvelope`, `isConvexEnvelope_grahamEnvelope`, `grahamEnvelope_eq_convexEnv`, `continuousGrahamQueries_le` |
| Remark 1 | `piecewise_bitan_structure` |
| Definition 12 & Section 4 PKAN Formulations | `PKAN`, `PKAN.eval`, `PKAN.IsEpigraphFeasible`, `PKAN.lowerBound`, `PKAN.upperBound`, `PKAN.IsRelaxationFeasible`, `PKAN.isRelaxationFeasible_of_isEpigraphFeasible`, `PKAN.convex_relaxationFeasibleSet` |
| Definitions 13 & 14 | `MPGAM`, `MPGAM.toPKAN`, `MPGAM.polySumLower`, `MPGAM.polySumUpper` |
| Theorem 15 & Claim | `monotoneOn_convexEnv_Icc`, `antitoneOn_convexEnv_Icc`, `MPGAM.relaxation`, `mpgam_relaxation_isConvexRelaxation`, `mpgam_relaxation_min_eq`, `mpgam_argmin_subset`, `mpgam_argmin_counterexample`, `mpgam_argmin_eq_of_supporting_slope`, `mpgam_argmin_eq_of_deriv_ne_zero` |
