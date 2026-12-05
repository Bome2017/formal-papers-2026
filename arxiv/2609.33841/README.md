# Càdlàguity and Compactness in Submetric Spaces (`arXiv:2609.33841v1`)

## Formalization Notes

### 1. Endpoint value $x(1) = 1$ in Example `\ref{Ex:Jans}` (`Cadlaguity_ArXiv.tex`, lines 404–411)

- **Compiled location**: Section 4, Example `\ref{Ex:Jans}` (`Cadlaguity_ArXiv.tex`, lines 404–411 of `arXiv:2609.33841v1`).
- **Source statement**: With $Z = \{1/n \mid n \in \mathbb{N}\}$ (`smirnovZ`), the example defines $x : [0, 1] \to \mathcal{X}$ by $x(0) = 0$, $x(t) = \tfrac{1}{2}(t + \tfrac{1}{n})$ for $t \in [\tfrac{1}{n+1}, \tfrac{1}{n})$ ($n \in \mathbb{N}$), and $x(1) = 1$ (written with a minor variable typo `if $x=0$` / `if $x=1$`), and states: *"Note that $V_x \cap Z = \emptyset$, while $K_x = [0,1] \supset Z$."*
- **Issue**: For $n = 1 \in \mathbb{N}$, $1/1 = 1 \in Z$, so setting $x(1) = 1$ places $x(1) = 1 \in V_x \cap Z$, making $V_x \cap Z$ nonempty.
- **Counterexample and formalization**:
  - Counterexample: [`Papers.arxiv_2609_33841.jansonLiteralEndpoint_mem_inter`](Papers/arxiv_2609_33841/RegularSubmetric.lean) proves $(1 : \mathrm{SmirnovReal}) \in V_{\tilde{x}} \cap Z$ for the literal endpoint value $\tilde{x}(1) = 1$.
  - Adjusted formulation: Setting $x(1) = 0$ in [`Papers.arxiv_2609_33841.jansonTrajectory`](Papers/arxiv_2609_33841/RegularSubmetric.lean) preserves càdlàguity on $[0, 1]$ (`isCadlagOn_jansonTrajectory`) and the left limit $x(1-) = 1 \in K_x$, so both $V_x \cap Z = \emptyset$ (`disjoint_cadlagValues_jansonTrajectory_smirnovZ`) and $Z \subseteq K_x$ (`smirnovZ_subset_extendedCadlagValues_jansonTrajectory`) hold, and $K_x$ remains non-compact in Smirnov's space (`not_isCompact_extendedCadlagValues_jansonTrajectory`).

## Source & Attribution

- **Title**: *Càdlàguity and compactness in submetric spaces*
- **Author(s)**: Adam Jakubowski
- **Copyright**: Copyright © 2026 Adam Jakubowski (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.33841 (`arXiv:2609.33841v1`, submitted September 27, 2026); arXiv `math.PR`
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a Lean 4 formalization of all definitions, examples, lemmas, propositions, theorems, and corollaries in Adam Jakubowski's *Càdlàguity and compactness in submetric spaces* (`arXiv:2609.33841v1`). All declarations reside in `namespace Papers.arxiv_2609_33841` and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Map

- [`Papers/arxiv_2609_33841.lean`](Papers/arxiv_2609_33841/) — root umbrella re-exporting all modules below.
- [`SubmetricHierarchy.lean`](Papers/arxiv_2609_33841/SubmetricHierarchy.lean) — Section 2: compatible metrics (`IsCompatibleMetric`), countable separating families (`separatingFamilyMetric`), inclusions among metrizable, submetric (`TopologicalSpace.IsSubmetrizableSpace`), completely regular, and Hausdorff spaces, and the three strictness counterexamples: separable infinite-dimensional Hilbert space with the weak topology, Smirnov's deleted-sequence topology, and the uncountable Tychonoff cube `[0, 1]^ℝ`.
- [`CompactnessProperties.lean`](Papers/arxiv_2609_33841/CompactnessProperties.lean) — Section 3: relative sequential compactness (`IsRelativelySeqCompact`) and conditional compactness (`IsConditionallyCompact`), $G_\delta$ and metrizability of compact subsets in submetric spaces, coincidence of compactness and sequential compactness, comparable topologies, the sequential topology $\tau_s$ (`seqTopology`), von Neumann's strictness example in weak Hilbert space, and càdlàg trajectory definitions (`IsCadlagOn`, `cadlagValues`, `leftLimitVal`, `extendedCadlagValues`).
- [`RegularSubmetric.lean`](Papers/arxiv_2609_33841/RegularSubmetric.lean) — Section 4: relative sequential compactness of $V_x$, metric and sequential limit characterizations of closures, $\overline{V_x} = K_x$ in submetric spaces, Janson's Smirnov-space counterexample, regular submetric spaces (`IsRegularSubmetricSpace`), compactness of $K_x$ in regular submetric spaces, the sequential lower semicontinuity criterion, weak Hilbert space, Skorokhod $S$-topology functionals and regularity criterion, and regular topological submetric spaces that are sequential or first-countable.
- [`ReversiblyCadlag.lean`](Papers/arxiv_2609_33841/ReversiblyCadlag.lean) — Section 5: reversibly càdlàg functions (`leftLimitFun`, `IsCagladOn`, `IsReversiblyCadlagOn`), finiteness of the bad point set, compactness of $K_x$ for reversibly càdlàg functions in arbitrary Hausdorff spaces, non-reversibility of Janson's example, and automatic reversible càdlàguity and compactness of $K_x$ in completely regular Hausdorff spaces.
- `## Formalization Notes` — formalization note note for Example `\ref{Ex:Jans}` at `t = 1`.

## Scope & External Citations

- All theorems in Sections 2–5 are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms.
- In Example `\ref{Ex:Stop}` (Skorokhod's $S$-topology on $D([0, T])$), the external characterization of relative $S$-compactness and sequential lower semicontinuity of the supremum norm, upcrossings $N^{a,b}$, and $\eta$-oscillations $N_\eta$ from Jakubowski (*Stochastic Process. Appl.* 69, 1997, Corollary 2.10) is passed as explicit hypotheses to `isRegularSubmetricSpace_of_sTopology_criteria` to deduce `IsRegularSubmetricSpace` via Theorem `\ref{Th:lowersemi}`.
