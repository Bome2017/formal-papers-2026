# Mean Dimension of General Iterated Function Systems (`arXiv:2604.11980`)

## Formalization Notes

Reference source: Welington Cordeiro, Maria José Pacifico, and Xuan Zhang, *Mean dimension of general iterated function systems*, `arXiv:2604.11980` (compiled LaTeX source `MeanIFS_Submeter.tex`, dated `2026-04-13`).

Theorems A and B are formally proved in full generality in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), and Theorem C is proved unconditionally for stationary (constant) paths `constPath hv` as well as for general paths satisfying an explicit uniform return-separation hypothesis. Four intermediate claims in `MeanIFS_Submeter.tex` require sharpened hypotheses or bounds, and several minor definition/lemma conventions are made explicit; each discrepancy is documented below together with any compiling Lean counterexample and the sharp statement proved in the formalization.

---

### 1. Section 2 (`MeanIFS_Submeter.tex`, line 199): Cover-join degree inequality

- **Compiled statement**: For finite open covers $\alpha, \beta$ of $X$, line 199 states
  $$\mathcal{D}(\alpha \vee \beta) \le \mathcal{D}(\alpha) \vee \mathcal{D}(\beta)$$
  (where $\vee$ on integers denotes $\max$).
- **Issue**: Even for a single identity map ($X = [0, 1]^2$), taking $\alpha$ to be a refinement of two open intervals in the first coordinate with $\mathcal{D}(\alpha) = 1$ and $\beta$ to be a refinement of two open intervals in the second coordinate with $\mathcal{D}(\beta) = 1$ gives a product cover $\alpha \vee \beta$ with $\mathcal{D}(\alpha \vee \beta) = 2 > 1 = \max(\mathcal{D}(\alpha), \mathcal{D}(\beta))$. The standard subadditivity inequality is $\mathcal{D}(\alpha \vee \beta) \le \mathcal{D}(\alpha) + \mathcal{D}(\beta)$ (with an additional $+1$ if $\mathrm{ord}$ rather than $\mathcal{D} = \mathrm{ord} - 1$ were used without subtracting $1$).
- **Counterexample and formalization**:
  - Counterexample: `Papers.arxiv_2604_11980.exists_coverDeg_coverJoin_gt_max` in [`MeanDimension.lean`](Papers/arxiv_2604_11980/MeanDimension.lean) constructs explicit finite open covers on $[0, 1]^2$ with $\mathcal{D}(\alpha) = 1$, $\mathcal{D}(\beta) = 1$, and $\mathcal{D}(\alpha \vee \beta) = 2$.
  - Sharp bound: `Papers.arxiv_2604_11980.coverDeg_coverJoin_le` proves $\mathcal{D}(\alpha \vee \beta) \le \mathcal{D}(\alpha) + \mathcal{D}(\beta)$ in general pseudometric spaces, from which Fekete subadditivity along stationary paths (`tendsto_coverDeg_iteratedCover_div`) follows unchanged.

---

### 2. Section 4 (`MeanIFS_Submeter.tex`, Lemma 4.1, lines 445–472): Uniform orbit-capacity bound for infinite function systems

- **Compiled statement**: Lemma 4.1 asserts that if $(X, \mathfrak{V})$ has the Small-Boundary Property, $\sigma \in \Sigma$, $\alpha$ is a finite open cover of $\Sigma_\sigma$, and $\epsilon > 0$, then there exists a subordinate partition of unity $\{\phi_j\}_{j=1}^{|\alpha|}$ such that
  $$\mathrm{ocap}\!\left(\bigcup_{j=1}^{|\alpha|} \phi_j^{-1}(0, 1)\right) < \epsilon.$$
- **Issue**: The proof (lines 457–461) fixes $N > 0$ such that $\frac{1}{N} \sum_{i=0}^{N-1} 1_{\partial V_j}(v^{\sigma(i)}(x)) < \epsilon / |\alpha|$ and then chooses $\delta > 0$ so that $\frac{1}{N} \sum_{i=0}^{N-1} 1_{B_{\delta, j}}(v^{\sigma(i)}(x)) < \epsilon / |\alpha|$ for the *fixed* path $\sigma$. When $\mathfrak{V}$ is infinite and not equicontinuous, $\delta$ cannot be chosen uniformly over all paths $\tau \in \Sigma_y$ and all horizons $M \ge 1$ as required in the definition of $\mathrm{ocap}(\cdot) = \lim_{M \to \infty} \sup_{y \in X} \sup_{\tau \in \Sigma_y} \frac{1}{M} \sum_{i=0}^{M-1} 1_{(\cdot)}(v^{\tau(i)}(y))$.
- **Counterexample and formalization**:
  - Counterexample: `Papers.arxiv_2604_11980.not_exists_uniform_open_capacity_bound_infinite_ifs` in [`SmallBoundary.lean`](Papers/arxiv_2604_11980/SmallBoundary.lean) equips $X = [0, 1]$ with the countable family of strictly increasing homeomorphisms $f_k(x) = x + \frac{1}{k+3}x(1-x)$ ($k \in \mathbb{N}$). Every forward orbit in $(0, 1)$ is strictly increasing, so every point has orbit capacity $0$ and $(X, \mathfrak{V})$ has the Small-Boundary Property. However, for the open cover $\{[0, 2/3), (1/3, 1]\}$, every subordinate continuous partition of unity has non-empty open boundary locus $A = \bigcup_j \phi_j^{-1}(0, 1)$ with $\mathrm{ocap}(A) = 1$.
  - Sharp bound & Theorem B: `Papers.arxiv_2604_11980.exists_subordinate_pou_pathFrequency_lt` proves that for any fixed $\sigma$ and $\epsilon > 0$, there exist $N \ge 1$ and a subordinate continuous partition of unity $\{\phi_j\}$ whose transition locus $A$ satisfies $\frac{1}{N} \sum_{i=0}^{N-1} 1_A(v^{\sigma(i)}(x)) < \epsilon$ uniformly for all $x \in \Sigma_\sigma$. Because the proof of Theorem B (lines 480–505) only evaluates frequencies along the single fixed path $\sigma$ at horizon $N$, **Theorem B holds unconditionally** (`Papers.arxiv_2604_11980.meanDim_eq_zero_of_hasSmallBoundaryProperty`).

---

### 3. Section 5 (`MeanIFS_Submeter.tex`, Lemma 5.9, lines 599–604): Openness of domains for dense total forward orbit

- **Compiled statement**: Lemma 5.9 states that if $(X, \mathfrak{V})$ has the Gluing Orbit Property, then there exists a point $p \in X$ whose total forward orbit $\bigcup_{\sigma \in \Sigma_p} \{v^{\sigma(n)}(p) : n \ge 0\}$ is dense in $X$.
- **Issue**: Under the paper's standing assumption that each $v \in \mathfrak{V}$ has a *closed* domain $D(v) \subset X$ (line 128), the sets $A_k = \{x \in X : \exists \sigma \in \Sigma_x,\, \exists n \ge 0,\, v^{\sigma(n)}(x) \in U_k\}$ used in the Baire-category proof need not be open, and no point with dense total forward orbit need exist.
- **Counterexample and formalization**:
  - Counterexample: `Papers.arxiv_2604_11980.not_exists_dense_totalOrbit_unitIntervalSingleZeroSystem` in [`GluingOrbit.lean`](Papers/arxiv_2604_11980/GluingOrbit.lean) takes $X = [0, 1]$ and $\mathfrak{V} = \{v\}$ where $D(v) = \{0\}$ and $v(0) = 0$. The system is an IFS with the Gluing Orbit Property, yet $\Sigma_x = \emptyset$ for every $x \neq 0$ and the total forward orbit of $0$ is $\{0\}$, which is not dense in $[0, 1]$.
  - Sharp result: `Papers.arxiv_2604_11980.exists_dense_totalOrbit` (and `exists_dense_totalOrbit_of_nonempty_admissiblePaths`) proves the existence of a point with dense total forward orbit when every $v \in \mathfrak{V}$ has open domain $D(v)$ and the admissible starting set $\{x \in X : \Sigma_x \neq \emptyset\}$ is open and dense in $X$.

---

### 4. Section 5 (`MeanIFS_Submeter.tex`, Lemmas 5.10 and 5.11, lines 610–629): Stationarity of $\sigma$ in recurrence transfer and uniform rigidity

- **Compiled statement**: For an arbitrary path $\sigma \in \Sigma$, Lemma 5.10 asserts that if $x \in \mathrm{Tran}(X, \mathfrak{V}, \sigma)$ satisfies $\lim_{k \to \infty} v^{\sigma(n_k)}(x) = x$, then $\lim_{k \to \infty} v^{\sigma(n_k)}(y) = y$ for all $y \in \Sigma_\sigma$, and Lemma 5.11 deduces that $\sigma$ is uniformly rigid whenever $\mathrm{Tran}(X, \mathfrak{V}, \sigma) \neq \emptyset$.
- **Issue**: In the proof (line 617), the identity $v^{\sigma(m + n_k)}(x) = v^{\sigma(m)}(v^{\sigma(n_k)}(x))$ relies on $\sigma(m + n_k + j) = \sigma(j)$, which holds when $\sigma = \sigma_v$ is a stationary (constant) path but can fail for non-constant paths $\sigma \in \Sigma$.
- **Counterexample and formalization**:
  - Counterexample: `Papers.arxiv_2604_11980.refute_nonconstant_lemma_5_10_5_11_fin3` in [`GluingOrbit.lean`](Papers/arxiv_2604_11980/GluingOrbit.lean) constructs an IFS on $\mathrm{Fin}\,3$ and a non-constant path $\sigma$ for which $0 \in \mathrm{Tran}(X, \mathfrak{V}, \sigma)$ returns to $0$ every $3$ steps ($v^{\sigma(n+3)}(0) = v^{\sigma(n)}(0)$ for all $n$), yet $v^{\sigma(3)}(2) = 1 \neq 2$ and $\sigma$ is not uniformly rigid.
  - Sharp results & Theorem C: `Papers.arxiv_2604_11980.dist_pathComp_constPath_le_of_transPathPoints` and `Papers.arxiv_2604_11980.exists_dist_pathComp_constPath_gt_of_not_isUniformlyRigidPath` prove Lemmas 5.10 and 5.11 sharply for stationary paths $\sigma = \sigma_v$. Because Lemma 5.11 fails for general non-constant paths, **Theorem C** is formalized unconditionally for stationary (constant) paths `constPath hv` (`Papers.arxiv_2604_11980.topEntropy_pos_of_hasGluingOrbitProperty_constPath`) and for general paths assuming explicit uniform return separation (`∃ γ > 0, ∀ k ≥ 1, ∃ τ, γ < dist (pathComp σ τ p) (pathComp σ (τ + k) p)`, `Papers.arxiv_2604_11980.topEntropy_pos_of_hasGluingOrbitProperty_of_nonperiodic`), rather than for arbitrary non-uniformly-rigid paths $\sigma \in \Sigma$.

---

### 5. Additional Formalization Clarifications and Minor Source Adjustments

- **Section 2 (Definitions and Example 2.1, `Defs.lean`)**: $(n, \varepsilon)$-separation is required for distinct pairs in $S$, and compact metric spaces in Example 2.1 are assumed nonempty.
- **Section 2 (Definition 2.4, lines 219/223, `MeanDimensionDynamics.lean`)**: `pathMeanDim` is defined using `limsup` over $n \to \infty$ for arbitrary paths $\sigma$ (while `tendsto_coverDeg_iteratedCover_div` proves convergence of the Fekete limit along constant paths `constPath hv`).
- **Section 3 (Lemma 3.3, lines 361–383, `MetricBound.lean`)**: `exists_avoiding_center_orbitCubeMap` explicitly assumes $D = \mathrm{omdim}(X, \mathfrak{V}, \sigma) < \infty$ (`orbitPathMetricMeanDim 𝔙 σ < ⊤`) and replaces the preprint's $(2C)^{2D}\delta^{\epsilon/2}$ volume estimate on line 379 by $(2C)^{D+\epsilon}\delta^{\epsilon/2}$ with $\delta < (2C)^{-1}$ (which is needed when $D = 0$ and $\epsilon > 0$). Also, line 427 omits $\sup_{\sigma \in \Sigma}$ on the right-hand side of the display for $\mathrm{omdim}(X, \mathfrak{V})$; the formalization uses the definition on line 315.
- **Section 3 (Lemma 3.4, lines 386–398, `MetricBound.lean`)**: `isMapCoverCompatible_comp_orbitCubeMap` explicitly assumes `ContinuousOn π` on `orbitCubeMap σ r N U V '' admissibleDomain 𝔙 σ` (implicit in the preprint for applying Lemma 2.3) and fixes the $N$ vs $N - 1$ indexing typo in `orbitCubeMap`.
- **Section 4 (Orbit capacity, lines 437–440, `SmallBoundary.lean`)**: Line 437 restricts $\mathrm{cap}(n, x, A)$ to $x \in A$, whereas line 440 takes $\sup_{x \in X} \mathrm{cap}(n, x, A)$; `nCapacity` is defined for all $x \in X$.
- **Section 5 (Lemma 5.8, lines 585–597, `GluingOrbit.lean`)**: `exists_not_isRecurrentPoint` explicitly adds the admissibility hypothesis `(admissiblePaths 𝔙 y).Nonempty` ($\Sigma_y \neq \emptyset$), which is required to form the two-block orbit sequence `{(y, σ_y, 1), (x, σ, +∞)}` when maps in $\mathfrak{V}$ have proper domains (in the preprint, the proof writes `(y, Id, 1)` without assuming $\mathrm{Id} \in \mathfrak{V}$ or $\Sigma_y \neq \emptyset$).

## Source & Attribution

- **Title**: *Mean dimension of general iterated function systems*
- **Author(s)**: Welington Cordeiro, Maria José Pacifico, Xuan Zhang
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2604.11980 (`arXiv:2604.11980`); arXiv math.DS (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a Lean 4 formalization of Welington Cordeiro, Maria José Pacifico, and Xuan Zhang, *Mean dimension of general iterated function systems* (`arXiv:2604.11980`, compiled source `MeanIFS_Submeter.tex`, 2026-04-13). All definitions, lemmas, propositions, theorems, corollaries, and examples are formalized inside `namespace Papers.arxiv_2604_11980` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

## Module Map

| Module | Paper Section | Key Definitions & Results |
|:--- |:--- |:--- |
| [`Papers/arxiv-2604.11980.lean`](Papers/arxiv_2604_11980/) | Root Umbrella | Publicly re-exports all seven modules of the formalization. |
| [`Defs.lean`](Papers/arxiv_2604_11980/Defs.lean) | §1–§2 | `FunctionSystem`, `IsIteratedFunctionSystem`, Gromov–Hausdorff `Realization` and `optimalRealizationFunctionSystem` (Example 2.1), `IFSPath`, `pathComp`, `admissibleDomain`, `orbitSpace`, `orbitDynDist`, `topEntropy`, `upperMetricMeanDim`, `lowerMetricMeanDim`, Remark 2.2 vanishing, singleton homeomorphism bridges. |
| [`MeanDimension.lean`](Papers/arxiv_2604_11980/MeanDimension.lean) | §2 (cover combinatorics) | `coverOrd`, `coverDeg`, `IsMapCoverCompatible`, `IsSystemCoverCompatible`, Lemma 2.3 (`isSystemCoverCompatible_iff_compatibleMaps_eq`), Lindenstrauss–Weiss Proposition 2.4 (`coverDeg_le_of_isMapCoverCompatible`), additive cover-join bound (`coverDeg_coverJoin_le`), and `[0, 1]^2` `max`-bound counterexample (`exists_coverDeg_coverJoin_gt_max`). |
| [`MeanDimensionDynamics.lean`](Papers/arxiv_2604_11980/MeanDimensionDynamics.lean) | §2 (`pathMeanDim`, `meanDim`) | `pullbackCover`, `iteratedCover`, Fekete subadditivity along stationary paths (`tendsto_coverDeg_iteratedCover_div`, Lemma 2.5), `pathMeanDim`, `meanDim`, finite-covering-dimension vanishing (`meanDim_eq_zero_of_hasFiniteCoveringDim`, Remark 2.4), countable sequence realization (Remark 2.6), Lemma 2.7 (`meanDim_eq_top_of_iter_mem`), Proposition 2.9 (`pathMeanDim_constPath_iter`), singleton bridge (`pathMeanDim_singleton_eq_meanDim`), and Examples 2.8(1)–(2). |
| [`MetricBound.lean`](Papers/arxiv_2604_11980/MetricBound.lean) | §3 (Theorem A) | `pathDynDist`, `orbitPathMetricMeanDim`, `orbitMetricMeanDim`, Lemma 3.1 (`orbitMetricMeanDim_le_lowerMetricMeanDim`), Lemma 3.4 (`isMapCoverCompatible_comp_orbitCubeMap`), Lemma 3.3 (`exists_avoiding_center_orbitCubeMap`), cubical skeleton retraction (`cubeSkeleton`, `skeletonRetract`), Lemma 3.2 (`pathMeanDim_le_orbitPathMetricMeanDim`), Lemma 3.5 (`meanDim_le_orbitMetricMeanDim`), **Theorem A** (`meanDim_le_lowerMetricMeanDim_le_upperMetricMeanDim`), and non-vacuity realization (`exists_nonvacuous_theoremA_witness`). |
| [`SmallBoundary.lean`](Papers/arxiv_2604_11980/SmallBoundary.lean) | §4 (Theorem B) | `pathFreq`, `nCapacity`, `supNCapacity`, Fekete convergence (`tendsto_supNCapacity_orbitCapacity`), `orbitCapacity`, `IsSmallSet`, `HasSmallBoundaryProperty`, sharp path-fixed Lemma 4.1 (`exists_subordinate_pou_pathFrequency_lt`), `[0, 1]` infinite-IFS counterexample (`not_exists_uniform_open_capacity_bound_infinite_ifs`), **Theorem B** (`meanDim_eq_zero_of_hasSmallBoundaryProperty`), and non-vacuity realization (`exists_nonvacuous_theoremB_witness`). |
| [`GluingOrbit.lean`](Papers/arxiv_2604_11980/GluingOrbit.lean) | §5 | `OrbitSequence`, `GapSequence`, `IsEpsTraced`, `HasGluingOrbitProperty`, `IsSyndetic`, `IsAlmostPeriodicPoint`, `IsUniformlyAlmostPeriodic`, `IsEquicontinuousPath`, `IsUniformlyRigidPath`, Theorem 5.5, Example 5.7, Lemma 5.8 (`exists_not_isRecurrentPoint`), sharp Lemma 5.9 (`exists_dense_totalOrbit`) + closed-domain counterexample, `transPoints`, `transPathPoints`, and sharp Lemmas 5.10–5.11 for constant paths + `Fin 3` non-constant counterexample. |
| [`PositiveEntropy.lean`](Papers/arxiv_2604_11980/PositiveEntropy.lean) | §6 (Theorem C) | `binaryOrbitSeq`, `binaryGlued_separated_of_ne_prefix`, `scaleEntropySep_ge_of_binaryGlued`, **Theorem C** (`topEntropy_pos_of_hasGluingOrbitProperty_constPath` and `topEntropy_pos_of_hasGluingOrbitProperty_of_nonperiodic`), and non-vacuity realization (`exists_nonvacuous_theoremC_witness`). |

## Main Results

- **Theorem A**: For every generalized iterated function system `(X, 𝔙)` on a compact metric space `X`,
  `meanDim 𝔙 ≤ lowerMetricMeanDim 𝔙 ∧ lowerMetricMeanDim 𝔙 ≤ upperMetricMeanDim 𝔙`
  (`Papers.arxiv_2604_11980.meanDim_le_lowerMetricMeanDim_le_upperMetricMeanDim`).
- **Theorem B**: If `(X, 𝔙)` is a generalized iterated function system on a compact metric space `X` satisfying the Small-Boundary Property, then `meanDim 𝔙 = 0` (`Papers.arxiv_2604_11980.meanDim_eq_zero_of_hasSmallBoundaryProperty`).
- **Theorem C**: If `(X, 𝔙)` has the Gluing Orbit Property, admits a transitive path point along a stationary path `constPath hv`, and `constPath hv` is not uniformly rigid, then `0 < topEntropy 𝔙` (`Papers.arxiv_2604_11980.topEntropy_pos_of_hasGluingOrbitProperty_constPath`; also proved for general paths satisfying uniform return separation in `topEntropy_pos_of_hasGluingOrbitProperty_of_nonperiodic`).

## Scope & Assumptions

- All theorems are proven under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.
- Four minor technical statements in the compiled preprint (`MeanIFS_Submeter.tex`) require sharper formulations (an additive rather than maximum cover-join bound; path-fixed finite-horizon frequency bounds in Lemma 4.1 for infinite `𝔙`; open domains in Lemma 5.9; and constant paths in Lemmas 5.10–5.11). In each case, both a counterexample to the literal formulation and a proof of the sharp formulation (preserving Theorems A, B, and C) are formalized and documented in `## Formalization Notes`.
