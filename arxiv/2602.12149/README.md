# On Some Convergence Approach Structures on Hyperspaces (`arXiv:2602.12149v1`)

Lean 4 formalization of M. Ateş, F. Mynard, and S. Sağıroğlu, *On some convergence approach
structures on hyperspaces* (`arXiv:2602.12149v1`).

## Formalization Notes

This document records mathematical statement discrepancies identified in the compiled LaTeX source
(`CapHyperforsubmissionArXiV.tex`, `arXiv:2602.12149v1`, M. Ateş,
F. Mynard, and S. Sağıroğlu, *On some convergence approach structures on hyperspaces*) together
with compiling Lean 4 counterexamples in `Papers/arxiv-2602.12149/Errata.lean` and
`Papers/arxiv-2602.12149/CocompactFell.lean` and amended formulations proved under standard Lean
axioms.

### 1. Empty Closed Set in Saturated Grill Equivalence (Lemma `lem:grillrdc`, `CapHyperforsubmissionArXiV.tex:378–382`)

- **Source statement**: For a topological space $X$, a saturated filter $\mathfrak{F}$ on
  $\mathcal{C}_X$, and a saturated subset $\mathcal{H} \subseteq \mathcal{C}_X$,
  $\mathcal{H} \in \mathfrak{F}^\# \iff \mathrm{rdc}\,\mathcal{H} \in (\mathrm{rdc}\,\mathfrak{F})^\#$.
- **Note**: In `CapHyperforsubmissionArXiV.tex`, $\mathcal{C}_X$ includes $\emptyset$
  (cf. line 309, $\mathfrak{F} \neq \{\emptyset\}^\uparrow$, and line 337,
  $e(F) = \{C \in \mathcal{C}_X : C \subseteq F\}$). Since $\emptyset \in \mathcal{C}_X$ satisfies
  $\emptyset \subseteq \bigcup \mathcal{A}$ for every $\mathcal{A} \subseteq \mathcal{C}_X$, every
  saturated subset contains $\emptyset$. Consequently, any proper saturated filter $\mathfrak{F}$
  and saturated subset $\mathcal{H}$ satisfy $\emptyset \in \mathcal{S} \cap \mathcal{H}$ for all
  $\mathcal{S} \in \mathfrak{F}$, forcing $\mathcal{H} \in \mathfrak{F}^\#$ even when
  $\mathrm{rdc}\,\mathcal{H}$ and $\mathrm{rdc}\,\mathcal{S}$ are disjoint.
- **Counterexample**: `Papers.arxiv_2602_12149.lem_grillrdc_saturated_counterexample` in
  `Papers/arxiv-2602.12149/Errata.lean` equips $\mathbb{N}$ with the discrete topology, taking
  $\mathfrak{F} = e^\natural(\{0\}^\uparrow)$ and $\mathcal{H} = e(\{1\})$, for which
  $\mathcal{H} \in \mathfrak{F}^\#$ while $\mathrm{rdc}\,\mathcal{H} = \{1\} \notin
  (\mathrm{rdc}\,\mathfrak{F})^\#$.
- **Formalization**: `Papers.arxiv_2602_12149.mem_grill_iff_closedReduction_mem_grill` in
  `Papers/arxiv-2602.12149/ClassicalHyperspace.lean` proves
  $(\mathcal{H} \setminus \{\emptyset\}) \in \mathfrak{F}^\# \iff
  \mathrm{rdc}\,\mathcal{H} \in (\mathrm{rdc}\,\mathfrak{F})^\#$ for all saturated $\mathfrak{F}$
  and $\mathcal{H}$.

### 2. $\mathbf{Conv}$-Reflection of $\lambda_{lK}$ on Infinite Limit Sets (Theorem `thm:convreflcorefl`, "Moreover..." Part 1, `CapHyperforsubmissionArXiV.tex:1216–1219`)

- **Source statement**: For a convergence approach space $(X, \lambda)$, the $\mathbf{Conv}$-reflection
  $r(\lambda_{lK})$ on $\mathcal{C}_{c(\lambda)}$ is stated to coincide with the lower-Kuratowski
  convergence $\lim_{lK}$ associated with $r(\lambda)$, i.e.,
  $\lambda_{lK}(\mathfrak{F})(A) < \infty \iff A \subseteq
  \mathrm{adh}_{r(\lambda)}(\mathrm{rdc}(\mathfrak{F}^\#))$.
- **Note**: By definition,
  $\lambda_{lK}(\mathfrak{F})(A) = \bigvee_{x \in A}
  \mathrm{adh}_\lambda(\mathrm{rdc}(\mathfrak{F}^\#))(x)$, whereas
  $A \subseteq \mathrm{adh}_{r(\lambda)}(\mathrm{rdc}(\mathfrak{F}^\#))$ asserts only that
  $\mathrm{adh}_\lambda(\mathrm{rdc}(\mathfrak{F}^\#))(x) < \infty$ pointwise for each $x \in A$.
  When $A$ is infinite, a pointwise finite family can have infinite supremum.
- **Counterexample**: `Papers.arxiv_2602_12149.thm_convreflcorefl_reflection_lambdaLK_counterexample`
  in `Papers/arxiv-2602.12149/Errata.lean` equips $\mathbb{N}$ with the metric approach structure
  $d(m, n) = m + n + 1$ ($m \neq n$), $A = \mathbb{N} \in \mathcal{C}_{c(\lambda)}$, and
  $\mathfrak{F} = \{\{0\}\}^\uparrow$. Every $n \in A$ has
  $\mathrm{adh}_\lambda(\mathrm{rdc}(\mathfrak{F}^\#))(n) = n + 1 < \infty$ (for $n \ge 1$, and
  $0$ for $n = 0$), so $A \subseteq \mathrm{adh}_{r(\lambda)}(\mathrm{rdc}(\mathfrak{F}^\#))$,
  yet $\lambda_{lK}(\mathfrak{F})(A) = \bigvee_{n \in \mathbb{N}} (n + 1) = \infty$.
- **Formalization**: `Papers.arxiv_2602_12149.reflection_lambdaLK_subset` establishes the forward
  implication for arbitrary $A \in \mathcal{C}_{c(\lambda)}$, and
  `Papers.arxiv_2602_12149.reflection_lambdaLK_eq` in
  `Papers/arxiv-2602.12149/KuratowskiHyperspace.lean` proves the equivalence when $A$ is finite.

### 3. $\mathbf{Conv}$-Reflection of $\lambda_{uK}$ on Co-Infinite Limit Sets (Theorem `thm:convreflcorefl`, "Moreover..." Part 2, `CapHyperforsubmissionArXiV.tex:1220–1222`)

- **Source statement**: For a pre-approach space $(X, \lambda)$, the $\mathbf{Conv}$-reflection
  $r(\lambda_{uK})$ on $\mathcal{C}_{c(\lambda)}$ is stated to coincide with the upper-Kuratowski
  convergence $\lim_{uK}$ associated with $c(\lambda)$, i.e.,
  $\lambda_{uK}(\mathfrak{F})(A) < \infty \iff
  \mathrm{adh}_{c(\lambda)}(\mathrm{rdc}\,\mathfrak{F}) \subseteq A$.
- **Note**: By definition,
  $\lambda_{uK}(\mathfrak{F})(A) = \bigvee_{x \in A^c}
  1 \oslash \mathrm{adh}_\lambda(\mathrm{rdc}\,\mathfrak{F})(x)$, whereas
  $\mathrm{adh}_{c(\lambda)}(\mathrm{rdc}\,\mathfrak{F}) \subseteq A$ asserts only that
  $\mathrm{adh}_\lambda(\mathrm{rdc}\,\mathfrak{F})(x) > 0$ pointwise for each $x \in A^c$.
  When $A^c$ is infinite, $\mathrm{adh}_\lambda(\mathrm{rdc}\,\mathfrak{F})(x)$ can approach $0$
  on $A^c$, forcing $\lambda_{uK}(\mathfrak{F})(A) = \infty$.
- **Counterexample**: `Papers.arxiv_2602_12149.thm_convreflcorefl_reflection_lambdaUK_counterexample`
  in `Papers/arxiv-2602.12149/Errata.lean` equips $\mathbb{N}$ with the metric approach structure
  $d(0, n) = \frac{1}{n+1}$ ($n \ge 1$) and $d(m, n) = \frac{1}{m+1} + \frac{1}{n+1}$
  ($m \neq n$, $m, n \ge 1$), $A = \{0\} \in \mathcal{C}_{c(\lambda)}$, and
  $\mathfrak{F} = \{A\}^\uparrow$. Here
  $\mathrm{adh}_{c(\lambda)}(\mathrm{rdc}\,\mathfrak{F}) = \{0\} \subseteq A$, while
  $\mathrm{adh}_\lambda(\mathrm{rdc}\,\mathfrak{F})(n + 1) = \frac{1}{n+2}$ for all $n \ge 0$, so
  $\lambda_{uK}(\mathfrak{F})(A) = \bigvee_{n \ge 0} (n + 2) = \infty$.
- **Formalization**: `Papers.arxiv_2602_12149.reflection_lambdaUK_subset` establishes the forward
  implication for arbitrary $A \in \mathcal{C}_{c(\lambda)}$ in a pre-approach space, and
  `Papers.arxiv_2602_12149.reflection_lambdaUK_eq` in
  `Papers/arxiv-2602.12149/KuratowskiHyperspace.lean` proves the equivalence when $A^c$ is finite.

### 4. Non-Closedness of $\mathrm{adh}_{r(\lambda)}(\mathrm{rdc}\,\mathfrak{F})$ in Weak Diagonality (Theorem `thm:weakdiagwhenuKpreapp`, `CapHyperforsubmissionArXiV.tex:1265–1297`)

- **Source statement**: Let $(X, \lambda)$ be an approach space. If $\lambda_{uK}$ is a
  pre-approach structure on $\mathcal{C}_{r(\lambda)}$, then for every filter $\mathfrak{F}$ on
  $\mathcal{C}_{r(\lambda)}$, $\mathrm{adh}_{r(\lambda)}(\mathrm{rdc}\,\mathfrak{F})$ is stated
  to be a point of $\mathfrak{F}$-diagonality of $\lambda_{uK}$ on $\mathcal{C}_{r(\lambda)}$.
- **Note**: In lines 1288–1293 of the proof, the intersection
  $B_0 = \bigcap_{\mathcal{A} \in \mathfrak{F}} \mathrm{cl}_{r(\lambda)}(\bigcup_{C \in \mathcal{A}} C)$
  is equated with $\mathrm{adh}_{r(\lambda)}(\mathrm{rdc}\,\mathfrak{F})$. While $B_0$ is an
  intersection of $r(\lambda)$-closed sets and hence belongs to $\mathcal{C}_{r(\lambda)}$, the
  adherence set $\mathrm{adh}_{r(\lambda)}(\mathrm{rdc}\,\mathfrak{F})$ need not be
  $r(\lambda)$-closed in a general approach space (even when $\lambda_{uK}$ on
  $\mathcal{C}_{r(\lambda)}$ is pre-approach), so it need not lie in the domain
  $\mathcal{C}_{r(\lambda)}$ of $\lambda_{uK}$.
- **Counterexample**: `Papers.arxiv_2602_12149.thm_weakdiagwhenuKpreapp_counterexample` in
  `Papers/arxiv-2602.12149/Errata.lean` constructs an approach space $(X, \lambda)$ on
  $X = \{\top\} \oplus \mathbb{N} \oplus (\mathbb{N} \times \mathbb{N})$ where row $k$ converges at
  distance $k + 1$ to the middle point $m_k$ and the middle sequence $(m_k)_{k \in \mathbb{N}}$
  converges at distance $1$ to $\top$. On $\mathcal{C}_{r(\lambda)}$, $\lambda_{uK}$ is a
  pre-approach structure, yet for the tail filter $\mathfrak{F}$ of vertical columns
  $C_m = \{(k, m) : k \in \mathbb{N}\} \in \mathcal{C}_{r(\lambda)}$,
  $\mathrm{adh}_{r(\lambda)}(\mathrm{rdc}\,\mathfrak{F}) = \{m_k : k \in \mathbb{N}\}$, which is
  not $r(\lambda)$-closed because $\top$ lies in its $r(\lambda)$-closure.
- **Formalization**: `Papers.arxiv_2602_12149.weak_diagonality_lambdaUK_of_isPreApproach` in
  `Papers/arxiv-2602.12149/WeakDiagonality.lean` proves $\mathfrak{F}$-diagonality of
  $\lambda_{uK}$ on $\mathcal{C}_{r(\lambda)}$ at the $r(\lambda)$-closed hull
  $B_0 = \bigcap_{\mathcal{A} \in \mathfrak{F}} \mathrm{cl}_{r(\lambda)}(\bigcup_{C \in \mathcal{A}} C) \in \mathcal{C}_{r(\lambda)}$,
  and deduces $\mathfrak{F}$-diagonality at
  $\mathrm{adh}_{r(\lambda)}(\mathrm{rdc}\,\mathfrak{F})$ whenever that adherence set equals
  $B_0$ (in particular in the Day–Kelly–Kovár topological corollary
  `isTopologicalSpace_upperKuratowskiLimit_of_isPretopologicalSpace`).

### 5. Closed-Hereditariness of Compactness Measure Zero in Upper-Fell Frame Comparison (`CapHyperforsubmissionArXiV.tex:1559–1591`)

- **Source statement**: For any convergence approach space $(X, \lambda)$, the proof of the
  comparison $\lambda_{\mathcal{L}_{uF}} \le \lambda_{uF}$ asserts on lines 1582–1583 that for
  $B \in \mathcal{C}_{c(\lambda)}$ with $m(B) = 0$ and $H \subseteq B$, the $c(\lambda)$-closure
  $K = \mathrm{cl}_{c(\lambda)} H \subseteq B$ satisfies $m(K) = 0$.
- **Note**: Because $m(B) = \bigvee_{\mathcal{U} \in \beta B} \bigwedge_{x \in B}
  \lambda(\mathcal{U})(x) = 0$ requires only that the infimum over $B$ vanish for each ultrafilter
  $\mathcal{U}$ on $B$ rather than attaining $0$ at a limit point in $K$, a $c(\lambda)$-closed
  subset $K \subseteq B$ can fail to satisfy $m(K) = 0$ in general convergence approach (and even
  pre-approach) spaces.
- **Counterexample**: `Papers.arxiv_2602_12149.not_closed_hereditary_measureOfCompactness_counterexample`
  in `Papers/arxiv-2602.12149/CocompactFell.lean` constructs a pre-approach space on $\mathbb{N}$
  whose $c(\lambda)$-coreflection is discrete, with $m(\mathbb{N}) = 0$ via $\lambda(\mathcal{U})(2k)
  = \frac{1}{k+1}$ for free ultrafilters $\mathcal{U}$, while the $c(\lambda)$-closed odd subset
  $K = \{2m + 1 : m \in \mathbb{N}\} \subseteq \mathbb{N}$ satisfies $m(K) = \infty$.
- **Formalization**: `Papers.arxiv_2602_12149.lambdaUFFrame_le_lambdaUF` in
  `Papers/arxiv-2602.12149/CocompactFell.lean` states the hereditary $m(K) = 0$ hypothesis on
  $c(\lambda)$-closed subsets explicitly, and
  `Papers.arxiv_2602_12149.closed_hereditary_measureOfCompactness_ofTopologicalSpace` proves it
  unconditionally for all topological approach spaces.

## Source & Attribution

- **Title**: *On some convergence approach structures on hyperspaces*
- **Author(s)**: M. Ateş, F. Mynard, S. Sağıroğlu
- **Copyright**: Copyright © 2026 M. Ateş, F. Mynard, S. Sağıroğlu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.12149 (`arXiv:2602.12149v1`); arXiv math.GN (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, propositions, lemmas, theorems, corollaries, remarks, examples, and
counterexamples in the compiled source
(`CapHyperforsubmissionArXiV.tex`, `arXiv:2602.12149v1`) are
formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Where the source paper omits side conditions or edge guards needed for truth in general
convergence approach spaces, the corresponding theorems formalize the sharp amended statements
alongside compiling counterexamples in `Papers/arxiv-2602.12149/Errata.lean` and
`Papers/arxiv-2602.12149/CocompactFell.lean` (see `## Formalization Notes` for details):

- In Lemma `lem:grillrdc`, because $\emptyset \in \mathcal{C}_X$ belongs to every saturated subset
  of $\mathcal{C}_X$, the grill-reduction equivalence for saturated $\mathfrak{F}$ and
  $\mathcal{H}$ holds after puncturing $\emptyset$ (`(H \ {⊥}) ∈ FF.grill ↔ ...`,
  `mem_grill_iff_closedReduction_mem_grill`, with counterexample
  `lem_grillrdc_saturated_counterexample`).
- In Theorem `thm:convreflcorefl`, the $\mathbf{Conv}$-reflection equivalences for $\lambda_{lK}$
  and $\lambda_{uK}$ hold in full generality in the forward direction
  (`reflection_lambdaLK_subset`, `reflection_lambdaUK_subset`) and as equivalences when $A$ is
  finite (`reflection_lambdaLK_eq`) or cofinite (`reflection_lambdaUK_eq`), with counterexamples
  `thm_convreflcorefl_reflection_lambdaLK_counterexample` and
  `thm_convreflcorefl_reflection_lambdaUK_counterexample`.
- In Theorem `thm:weakdiagwhenuKpreapp`, $\mathfrak{F}$-diagonality of $\lambda_{uK}$ on
  $\mathcal{C}_{r(\lambda)}$ holds at the $r(\lambda)$-closed hull
  $B_0 = \bigcap_{\mathcal{A} \in \mathfrak{F}} \mathrm{cl}_{r(\lambda)}(\bigcup_{C \in \mathcal{A}} C)$
  (`weak_diagonality_lambdaUK_of_isPreApproach`), and hence at
  $\mathrm{adh}_{r(\lambda)}(\mathrm{rdc}\,\mathfrak{F})$ whenever that adherence set equals
  $B_0$ (with counterexample `thm_weakdiagwhenuKpreapp_counterexample`).
- In the Section 4 comparison between $\lambda_{uF}$ and $\lambda_{\mathcal{L}_{uF}}$
  (`lambdaUFFrame_le_lambdaUF`), the hereditary compactness-measure hypothesis on
  $c(\lambda)$-closed subsets of sets of compactness measure zero used on line 1583 is stated
  explicitly (verified for topological approach spaces in
  `closed_hereditary_measureOfCompactness_ofTopologicalSpace`, with counterexample
  `not_closed_hereditary_measureOfCompactness_counterexample`).

## Module Map

### Supporting Foundation Modules (`PaperLib/Topology/ApproachSpace/`)

- `PaperLib/Topology/ApproachSpace/Preconvergence.lean`:
  set-family grills, meshing, and reductions; the hierarchy of preconvergence approach,
  precentered, centered, finite-depth, pseudo-approach, pre-approach, approach, and
  non-Archimedean approach spaces; contractions and initial structures; the
  $\mathbf{Conv}$-coreflection and $\mathbf{Conv}$-reflection; embeddings of filter convergence
  and topological spaces; and the canonical extended-real approach space `ℝ≥0∞`.
- `PaperLib/Topology/ApproachSpace/Adherence.lean`:
  quantitative adherence, principal adherence, extended-real indicators, $\varepsilon$-thickenings,
  adherence-diagonality equivalence for pre-approach spaces, contraction characterization of
  indicators, ultrafilter attainment of filter adherence, $\varepsilon$-towers, and adherence/closedness
  in $r(\lambda)$ and $c(\lambda)$.

### Paper Formalization Modules (`Papers/arxiv-2602.12149/`)

- `Papers/arxiv-2602.12149.lean`: umbrella module importing all paper modules.
- `Papers/arxiv-2602.12149/ClassicalHyperspace.lean`: Subsection 1.1 (`ClosedSubsets`, hit/miss
  sets, erected and saturated filters, classical Kuratowski/upper-Fell/lower-Vietoris/Fell
  limits, grill-reduction duality, pretopologicity of $\lim_{lK}$, and Kuratowski–Painlevé net
  convergence).
- `Papers/arxiv-2602.12149/ApproachExamples.lean`: Section 2 counterexamples (non-topologicity of
  $\mathbf{Cap}_c$, adherence-diagonality without contour-diagonality via Dolecki–Mynard
  Example VI.2.14, $A^{(0)} \not\subseteq \mathrm{adh}_{c(\lambda)} A$,
  $\{\mathrm{adh}\,A < 1\}^{(0)} \subsetneq \{\mathrm{adh}\,A \le 1\}$, and net convergence in
  preconvergence approach spaces).
- `Papers/arxiv-2602.12149/KuratowskiHyperspace.lean`: Section 3 quantitative Kuratowski structures
  $\lambda_{uK}, \lambda_{lK}, \lambda_K$, $\varepsilon$-towers, approach preservation by
  $\lambda_{lK}$, $\mathbf{Conv}$-coreflections and reflections, and the filter-join intersection
  bound for $\lambda_{uK}$.
- `Papers/arxiv-2602.12149/WeakDiagonality.lean`: Section 2 pointwise diagonality equivalences
  (`rem:pointofdiag`), Section 3 weak diagonality of $\lambda_{uK}$ on $\mathcal{C}_{r(\lambda)}$
  (`weak_diagonality_lambdaUK_of_isPreApproach`), and the Day–Kelly–Kovár topological corollary
  (`isTopologicalSpace_upperKuratowskiLimit_of_isPretopologicalSpace`).
- `Papers/arxiv-2602.12149/CocompactFell.lean`: Section 4 measure of compactness $m(H)$,
  non-Archimedean upper-Fell approach structure $\lambda_{uF}$, comparison
  $\lambda_{uK} \ge \lambda_{uF}$, comparison with the upper-Fell frame structure
  $\lambda_{\mathcal{L}_{uF}}$, and compactness-measure counterexample on pre-approach spaces.
- `Papers/arxiv-2602.12149/VietorisFell.lean`: Section 4 Vietoris $\wedge$- and $\vee$-approach
  structures $\lambda_{uV}, \lambda_{lV}$, contraction characterization of principal adherence,
  coincidence $\lambda_{lK} = \lambda_{lV}$ over approach spaces, separating counterexamples
  ($\lim_{lK} \neq \lim_{lV}$ on a 3-point pretopology and
  $\lambda_{uF} \neq \lambda_{\mathcal{L}_{uF}}$ on $\mathbb{N}$), Fell structures
  $\lambda_{\bar{F}}, \lambda_F$, and hyperspace net convergence.
- `Papers/arxiv-2602.12149/Errata.lean`: compiling counterexamples for the Sections 1 and 3
  statement discrepancies documented in `## Formalization Notes`.
