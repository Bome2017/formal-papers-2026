# A Parameterized Algorithm for Testing whether the Limit of a Diagram is Empty

Lean 4 formalization of the results and algorithms in `arXiv:2605.24240v1`, proved under standard
Lean axioms inside `namespace Papers.arxiv_2605_24240`.

## Formalization Notes

The notes below record mathematical adjustments and inaccuracies identified in Ernst Althaus,
Benjamin Merlin Bumpus, James Fairbanks, Emilio Minichiello, and Daniel Rosiak, *"A Parameterized
Algorithm for Testing whether the Limit of a Diagram is Empty"*, `arXiv:2605.24240v1` (`main.tex`),
together with the corresponding machine-checked counterexamples and amended statements in
`namespace Papers.arxiv_2605_24240`.

---

### 1. Nonempty Index Category or Non-Initial Terminal Object in the Commuting Rectangle (Section 2, Theorem 2.7, `main.tex:494–514`)

- **Compiled claim (`arXiv:2605.24240v1`, Theorem 2.7, `main.tex:494–514`)**: For any regular
  category $\mathscr{E}$ with $\mathscr{J}$-shaped limits and a strict initial object, the image
  diagram functor $\mathrm{Im} : \mathscr{E}^{\mathscr{J}} \to \mathscr{E}^{\mathscr{J}}$ makes the
  commuting rectangle $\lim \gg (- \cong \varnothing) = \mathrm{Im} \gg \mathscr{E}^{(- \cong \varnothing)} \gg \lim$
  commute (equivalently, $\lim d \cong \varnothing \iff \exists j \in \mathscr{J},\, (\mathrm{Im}(d))(j) \cong \varnothing$).
- **Edge case**: When $\mathscr{J}$ is the empty category and $\mathscr{E}$ is the trivial
  one-object category (which is regular and has a strict initial object
  $\varnothing \cong \top_{\mathscr{E}}$), the unique empty diagram $d : \varnothing \to \mathscr{E}$
  has initial limit $\lim d \cong \top_{\mathscr{E}} \cong \varnothing$ (so the upper-left path
  evaluates to $0 \in \mathbf{2}$), whereas the lower-right path evaluates the empty meet in
  $\mathbf{2}$ to $1 \in \mathbf{2}$ (and no $j \in \mathscr{J}$ exists).
- **Formalization**: `ImageDiagram.lean` proves the commuting rectangle and its equivalence under
  either `[Nonempty J]` (`commuting_rectangle_imageDiagram`,
  `inLim_iff_exists_isInitial_imageDiagram`) or the hypothesis `IsEmpty (IsInitial (⊤_ E))` that
  the terminal object of `E` is not initial
  (`commuting_rectangle_imageDiagram_of_not_isInitial_terminal`,
  `inLim_iff_exists_isInitial_imageDiagram_of_not_isInitial_terminal`). Since `⊤_ FintypeCat.{u}`
  is a singleton and therefore not initial, the finite-set characterization
  `inLim_fintypeCat_iff_exists_isEmpty_imageDiagram` holds unconditionally for all finite-object
  categories `J` (including empty `J`).

---

### 2. Edge-Bag Values of the Image Diagram (Section 3, `main.tex:604`)

- **Compiled claim (`arXiv:2605.24240v1`, `main.tex:604`)**: For a structured co-decomposition
  $d : \smallint G^{\mathrm{op}} \to \mathbf{FinSet}$ and an edge $e = xy$ of $G$, the prose states
  $(\mathrm{Im}(d))(e) = \mathrm{im}(d(e_x)) = \mathrm{im}(d(e_y))$.
- **Counterexample**: The limit projection $\pi_e : \lim d \to d(e)$ factors as
  $d(e_x) \circ \pi_x$, so its image is the image of the restricted bag
  $(\mathrm{Im}(d))(x) = \mathrm{im}(\pi_x)$ under $d(e_x)$ rather than the full image
  $\mathrm{im}(d(e_x))$ on $d(x)$. In the paper's own path-graph Example 3.6 (`example36Diagram`,
  `main.tex:606–635`) on $P_3$ (`SimpleGraph.pathGraph 3`), $(\mathrm{Im}(d))(e_{01}) = \{y\}$ has
  cardinality $1$, whereas $\mathrm{im}(d((e_{01})_0)) = \mathrm{im}(d((e_{01})_1)) = \{x, y\}$ has
  cardinality $2$, proved as `range_imageDiagram_example36Diagram_edge01_ne_range_map` in
  `GraphAlgorithm.lean`.
- **Formalization**: For every edge $e \in E(G)$ and incident vertex $v \in e$,
  $(\mathrm{Im}(d))(e) = d(e_v)((\mathrm{Im}(d))(v))$, proved as
  `range_imageDiagram_edge_eq_image_vert` in `GraphAlgorithm.lean`.

---

### 3. Glue-Then-Filter Across Arbitrary Cut-Edges (Section 3, Proposition 3.10, `main.tex:691–723`)

- **Compiled claim (`arXiv:2605.24240v1`, Proposition 3.10, `main.tex:691–717`)**: Given a tree
  $T$, a cut-edge $e = xy$ with $T \setminus \{e\} = T_1 \sqcup T_2$ ($x \in T_1$, $y \in T_2$),
  and a structured co-decomposition $d : \smallint T^{\mathrm{op}} \to \mathbf{FinSet}$, if
  $(\mathrm{Im}(d_1))(x) \subseteq \mathrm{im}(\pi_x)$ and
  $(\mathrm{Im}(d_2))(y) \subseteq \mathrm{im}(\pi_y)$ (for the pullback projections $\pi_x, \pi_y$
  of $d(x) \times_{d(e)} d(y)$), then
  $\mathrm{Im}(d) = \mathrm{Filter}(\mathrm{Glue}(\mathrm{Im}(d_1), \mathrm{Im}(d_2)), e)$
  as sub-objects of $d$.
- **Counterexample**: Even when both $(\mathrm{Im}(d_1))(x) \subseteq \mathrm{im}(\pi_x)$ and
  $(\mathrm{Im}(d_2))(y) \subseteq \mathrm{im}(\pi_y)$ hold, filtering at $e$ only shrinks the
  cut-edge $e$ and its endpoints $x, y$, leaving other vertices of $T_1 \setminus \{x\}$
  unrestricted when $(\mathrm{Im}(d_2))(y) \subsetneq \mathrm{im}(\pi_y)$. On $P_4$
  (`SimpleGraph.pathGraph 4`, vertices $\{0, 1, 2, 3\}$) at internal cut-edge $e = \{1, 2\}$
  ($V(T_1) = \{0, 1\}$, $V(T_2) = \{2, 3\}$), `prop311CounterexampleDiagram` (`TreeGlueProofs.lean`)
  has nonempty limit and satisfies both $(\mathrm{Im}(d_1))(1) \subseteq \mathrm{im}(\pi_x)$
  (`prop311Counterexample_left_image_subset_pullback`) and
  $(\mathrm{Im}(d_2))(2) \subseteq \mathrm{im}(\pi_y)$
  (`prop311Counterexample_right_image_subset_pullback`), yet at vertex $0 \in V(T_1) \setminus \{1\}$
  $(\mathrm{Im}(d))(0) = \{\mathrm{true}\}$ has cardinality $1$ while the glued-and-filtered
  subdiagram has all of $\mathrm{Bool}$ (`subobject_imageDiagram_ne_filterGlueImageDiagram_prop311`).
- **Formalization**: Subobject equality holds whenever either
  $\delta_1((\mathrm{Im}(d_1))(x)) = \delta_2((\mathrm{Im}(d_2))(y))$
  (`subobject_imageDiagram_eq_filterGlueImageDiagram_of_image_eq`) or $x$ is a leaf of $T$ so that
  $V(T_1) = \{x\}$ (`subobject_imageDiagram_eq_filterGlueImageDiagram_of_leaf` in
  `TreeGlueProofs.lean`).

---

### 4. Recursive Tree Image on Internal Tree Edges (Section 3, Proposition 3.11 & Algorithm 1, `main.tex:727–785`)

- **Compiled claim (`arXiv:2605.24240v1`, Proposition 3.11 & Algorithm 1, `main.tex:727–785`)**:
  Given a tree-shaped structured co-decomposition $d : \smallint T^{\mathrm{op}} \to \mathbf{FinSet}$
  and an arbitrary edge $e = xy$ of $T$ splitting $T \setminus \{e\} = T_1 \sqcup T_2$, setting
  $d' = \mathrm{Filter}(d, e)$ with restrictions $d'_1 = d'|_{T_1}$ and $d'_2 = d'|_{T_2}$ yields
  $\mathrm{Im}(d) = \mathrm{Filter}(\mathrm{Glue}(\mathrm{Im}(d'_1), \mathrm{Im}(d'_2)), e)$,
  and Algorithm 1 ($\textsc{Image}$) recurses by choosing an arbitrary edge $e = xy \in E(T)$.
- **Counterexample**: Setting $d' = \mathrm{Filter}(d, e)$ filters $d(x)$ against the raw vertex bag
  $d(y)$ across $e$ rather than against $(\mathrm{Im}(d_2))(y)$. When $e = xy$ is an internal edge
  of $T$, constraints from $T_2$ on $y$ fail to propagate into $V(T_1) \setminus \{x\}$. On $P_4$
  (`SimpleGraph.pathGraph 4`) at the internal edge $e = \{1, 2\}$, both `prop311CounterexampleDiagram`
  (nonempty limit; `subobject_imageDiagram_ne_filterGlue_filtered_prop311`) and the empty-limit
  co-decomposition `algo1InternalEdgeCounterexampleDiagram` (`inLim_algo1InternalEdgeCounterexampleDiagram`,
  `nonempty_filterGlue_filtered_algo1InternalEdge_vert0` in `TreeGlueProofs.lean`) refute subobject
  equality at vertex $0$.
- **Formalization**: Every tree $T$ with $E(T) \neq \varnothing$ admits a leaf $x$ with unique
  incident edge $e = xy$ (`exists_isLeaf_adj_of_isTree`). Restricting the cut-edge choice to a leaf
  edge makes $V(T_1) = \{x\}$ a singleton, giving exact subobject equality
  (`subobject_imageDiagram_eq_filterGlueImageDiagram_of_filtered_leaf` in `TreeGlueProofs.lean`) and
  the $\mathcal{O}(w^2 \cdot |V(T)|)$ leaf-peeling algorithms `treeImage` / `treeImageAlg` and
  `forestInitial` / `forestInLimAlg` (`TreeAlgorithm.lean`).

---

### 5. Edge-Order Dependence and Internal Feedback-Set Edges in Section Tests (Section 4, Remark 4.3, `main.tex:891–893`, & Lemma 4.5, `main.tex:962–978`)

- **Compiled claims (`arXiv:2605.24240v1`, Remark 4.3, `main.tex:891–893`, & Lemma 4.5, `main.tex:962–978`)**:
  Given a feedback vertex set $S \subseteq V(G)$ and any tuple $\sigma \in \prod_{s \in S} d(s)$,
  iteratively applying $\mathrm{Filter}$ along edges incident to $S$ produces a section test diagram
  $\tau_\sigma : \smallint(G \setminus S)^{\mathrm{op}} \to \mathbf{FinSet}$ whose limit isomorphism
  class is independent of the edge-filtering order (Remark 4.3, `main.tex:891–893`), and
  $\lim d \cong \varnothing \iff \forall \sigma \in \prod_{s \in S} d(s),\, \lim \tau_\sigma \cong \varnothing$
  (Lemma 4.5).
- **Counterexamples**:
  1. *Order dependence*: When $s_1, s_2 \in S$ are adjacent via an internal edge $b \in E(G[S])$ and
     $\sigma \in \prod_{s \in S} d(s)$ violates compatibility on $b$, filtering along $b$ before vs.
     after cross-edges incident to $s_1, s_2$ changes whether bags on $V(G) \setminus S$ become
     empty. On the connected $6$-vertex two-triangle graph `twoTrianglesBridgeGraph`
     (triangles $\{0, 1, 2\}$ and $\{3, 4, 5\}$ joined by bridge $\{0, 3\}$, with feedback vertex set
     $S = \{0, 3\}$), `truthTableCounterexampleDiagram` (`SectionTest.lean`) has empty limit
     (`inLim_truthTableCounterexampleDiagram`), yet filtering cross-edges `{0,1}, {0,2}, {3,4}, {3,5}`
     before `{0, 3}` produces a nonempty limit on $G \setminus S$
     (`not_inLim_sectionTestDiagram_truthTable_crossFirst`,
     `truthTable_unconstrained_equivalence_counterexample`), whereas filtering `{0, 3}` first
     produces an empty limit (`inLim_sectionTestDiagram_truthTable_bridgeFirst`).
  2. *Unchecked internal edges of $G[S]$*: Because $\tau_\sigma$ is restricted to
     $\smallint(G \setminus S)^{\mathrm{op}}$, edges with both endpoints in $S$ are discarded rather
     than tested. In particular, on $G = K_3$ with feedback vertex set $S = V(K_3)$, $G \setminus S$
     is empty so $\lim \tau_\sigma$ is a singleton for every $\sigma$ and every incident-edge order,
     even when $\lim d$ is empty (`k3CounterexampleDiagram`, `inLim_k3CounterexampleDiagram`, and
     `not_inLim_sectionTestDiagram_k3_univ` in `SectionTest.lean`).
- **Formalization**: Defining the cross-filtered forest diagram directly on $G \setminus S$
  (`canonicalSectionTestDiagram`) makes it canonically order-independent for every internally
  compatible $\sigma$ (`inLim_sectionTestDiagram_iff_canonicalSectionTestDiagram`,
  `inLim_sectionTestDiagram_iff_sectionSubdiagram`), and restricting $\sigma$ to
  $\sigma \in \mathrm{MatchingFamily}(d|_{G[S]})$ yields the exact characterization
  $\mathrm{InLim}(d) \iff \forall \sigma \in \mathrm{MatchingFamily}(d|_{G[S]}),\, \mathrm{InLim}(\tau_\sigma)$
  (`inLim_iff_forall_matchingFamily_sectionTestDiagram`), which holds over all
  $\sigma \in \prod_{s \in S} d(s)$ whenever $S$ is an independent set
  (`inLim_iff_forall_sectionTestDiagram_of_isIndepSet` in `SectionTest.lean`).

---

### 6. Cross-Edge Factor in the Graph and Copresheaf FPT Time Bounds (Sections 1 & 4, Theorem 4.6, `main.tex:249–254`, `980–993`, & Corollary 4.7, `main.tex:1003–1012`)

- **Compiled claims (`arXiv:2605.24240v1`, Theorem 4.6 & Corollary 4.7, `main.tex:980–993`, `1003–1012`)**:
  For a feedback vertex set $S$ of size $k$ and $w = \max_{x \in V(G)} |d(x)|$,
  $\textsc{InLim}(\smallint G^{\mathrm{op}}, \mathbf{FinSet})$ and
  $\textsc{InLim}(\smallint G^{\mathrm{op}}, \mathbf{FinSet}^{\mathcal{C}})$ are decidable in
  time $\mathcal{O}(w^k \cdot w^2 \cdot |V(G)|)$, bounding $\sum_{s \in S} \deg_G(s)$ by
  $\mathcal{O}(|V(G)|)$ in `main.tex:988`.
- **Counterexample**: While $|E(G \setminus S)| \le |V(G)|$, a feedback vertex set $S$ of size $k$
  can have $\Theta(k \cdot |V(G)|) = \Theta(|E(G)|)$ cross-edges to $V(G) \setminus S$. On the
  connected complete bipartite graph $G = K_{m,m}$ ($|V(G)| = 2m$, $|E(G)| = m^2$, minimum feedback
  vertex set size $k = m - 1$) with singleton vertex bags ($w = 1$, so
  $w^k \cdot w^2 \cdot |V(G)| = 2m$) and $2$-element edge bags, an adversary argument shows that
  every deterministic oracle algorithm correctly deciding $\mathrm{InLim}$ must make at least $m^2$
  incidence queries (`queries_ge_sq_of_decides_inLim_bipartite` and
  `steps_ge_sq_of_decides_inLim_bipartite`), giving a counterexample to the existence of any universal
  constant $K$ achieving $K \cdot w^k \cdot w^2 \cdot |V(G)|$ steps in both $\mathbf{FinSet}$
  (`not_exists_const_steps_le_fvs_bound`, `not_exists_const_steps_le_general_fvs_bound` in
  `SectionTest.lean`) and $\mathbf{FinSet}^{\mathcal{C}}$
  (`not_exists_const_steps_le_cset_fvs_bound`, `not_exists_const_steps_le_general_cset_fvs_bound` in
  `CSets.lean`).
- **Formalization**: Because $|E(G)| \le (k + 1) \cdot |V(G)|$ for every feedback vertex set $S$ of
  size $k$ (`nat_card_edgeSet_le_of_isFeedbackVertexSet`), the sharp FPT step bounds are
  $\mathcal{O}(w^k \cdot w^2 \cdot (|E(G)| + |V(G)|))$ and
  $\mathcal{O}((k + 1) \cdot w^k \cdot w^2 \cdot |V(G)|)$ — recovering
  $\mathcal{O}(w^k \cdot w^2 \cdot |V(G)|)$ on any graph family with $|E(G)| \le D \cdot |V(G)|$
  (including bounded feedback vertex number $k$ with $D = k + 1$). These bounds are established for
  `graphInLimAlg` (`graphInLimAlg_steps_le_edges`, `graphInLimAlg_steps_le`,
  `graphInLimAlg_steps_le_of_edge_linear` in `GraphAlgorithm.lean`) and, with constants independent
  of $|\mathrm{Obj}(\mathcal{C})|$ and $|\mathrm{Mor}(\mathcal{C})|$, for `csetGraphInLimAlg`
  (`csetGraphInLimAlg_steps_le_edges`, `csetGraphInLimAlg_steps_le`,
  `csetGraphInLimAlg_steps_le_of_edge_linear` in `CSets.lean`).

---

### 7. Missing Negation in the Graph Coloring Limit Equivalence (Section 5 Discussion, `main.tex:1019`)

- **Compiled claim (`arXiv:2605.24240v1`, `main.tex:1019`)**: For a structured decomposition
  $d : \smallint G \to \mathbf{Gr}$ with colimit $X$,
  $\lim(\mathbf{Gr}(-, K_3) \circ d) \cong \varnothing \iff X \text{ is } 3\text{-colorable}$.
- **Counterexample**: Since $\mathbf{Gr}(-, K_n)$ sends colimits to limits,
  $\lim(\mathbf{Gr}(-, K_n) \circ d) \cong \mathbf{Gr}(X, K_n)$ (`colimitHomEquivLimitHomColoring`),
  which is empty if and only if $X$ is **not** $n$-colorable. At $n = 3$, $X = K_3$ is $3$-colorable
  with non-empty limit (`not_inLim_homColoringCoDecomp_complete_three`), whereas $X = K_4$ has empty
  limit and is not $3$-colorable (`inLim_homColoringCoDecomp_complete_four_three` in `CSets.lean`).
- **Formalization**: Restoring the negation yields
  $\mathrm{InLim}(\mathbf{Gr}(-, K_n) \circ d) \iff \neg\,\mathrm{Nonempty}(X \to_g K_n)$
  (`inLim_homColoringCoDecomp_iff_not_nonempty_hom`), and negating `graphInLimAlg` produces the
  verified FPT $n$-coloring decision algorithm `homColoringDecideAlg` (`homColoringDecideAlg_run_iff`,
  `homColoringDecideAlg_steps_le`, `homColoringDecideAlg_steps_le_of_edge_linear` in `CSets.lean`).

## Source & Attribution

- **Title**: *A Parameterized Algorithm for Testing whether the Limit of a Diagram is Empty*
- **Author(s)**: Ernst Althaus, Benjamin Merlin Bumpus, James Fairbanks, Emilio Minichiello, Daniel Rosiak
- **Copyright**: Copyright © 2026 Ernst Althaus, Benjamin Merlin Bumpus, James Fairbanks, Emilio Minichiello, Daniel Rosiak (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.24240 (`arXiv:2605.24240v1`); arXiv math.CT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, constructions, lemmas, propositions, theorems, corollaries, and algorithms in
`main.tex` (`arXiv:2605.24240v1`) are formalized under **standard
Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems or
unproved conjecture hypotheses. Seven formalization notes identified in `arXiv:2605.24240v1` are
documented in `## Formalization Notes` alongside machine-checked counterexamples on canonical
category, graph, and step-counted oracle carriers and sharp amended theorems.

## Module Architecture

| Module | Contents |
|:--- |:--- |
| [`Papers/arxiv_2605_24240/ImageDiagram.lean`](Papers/arxiv_2605_24240/ImageDiagram.lean) | Section 2: `InLim`, discrete finite-set algorithm (`discreteInLimAlg`), strict initial objects, regular functor categories, `imageDiagram`, commuting rectangle theorem (`commuting_rectangle_imageDiagram`), and initiality propagation (`isInitial_imageDiagram_forall_of_exists`). |
| [`Papers/arxiv_2605_24240/StructuredCoDecomp.lean`](Papers/arxiv_2605_24240/StructuredCoDecomp.lean) | Section 3 foundations: `MultiDigraph`, `FinSimpleGraphCat`, `simpleGraphToMultiDigraph`, `BarycentricSubdivision`, `StructuredCoDecomp`, `MatchingFamily` limit equivalence (`limitEquivMatchingFamily`), `example36Diagram`, and step-counted `DiagramQuery` / `diagramOracle` models. |
| [`Papers/arxiv_2605_24240/TreeGlue.lean`](Papers/arxiv_2605_24240/TreeGlue.lean) | Section 3 filtering and gluing: `filterDiagram`, `limitFilterDiagramIso`, image-filter invariance (`subobject_imageFilterDiagram_eq`), bridge decomposition, `glueDiagram`, `matchingFamilyGlueEquiv`, and `filterGlueImageDiagram`. |
| [`Papers/arxiv_2605_24240/TreeGlueProofs.lean`](Papers/arxiv_2605_24240/TreeGlueProofs.lean) | Section 3 glue-then-filter proofs and counterexamples: `prop311CounterexampleDiagram`, `algo1InternalEdgeCounterexampleDiagram`, and sharp leaf-bridge repairs (`subobject_imageDiagram_eq_filterGlueImageDiagram_of_image_eq`, `subobject_imageDiagram_eq_filterGlueImageDiagram_of_leaf`, `subobject_imageDiagram_eq_filterGlueImageDiagram_of_filtered_leaf`). |
| [`Papers/arxiv_2605_24240/TreeAlgorithm.lean`](Papers/arxiv_2605_24240/TreeAlgorithm.lean) | Section 3 tree and forest FPT algorithms: `treeImage`, `treeImageAlg` (`treeImageAlg_run`, `treeImageAlg_queries_le`, `treeImageAlg_steps_le`), `forestInitial`, and `forestInLimAlg` (`forestInLimAlg_run_iff_inLim`, `forestInLimAlg_queries_le`, `forestInLimAlg_steps_le`). |
| [`Papers/arxiv_2605_24240/SectionTest.lean`](Papers/arxiv_2605_24240/SectionTest.lean) | Section 4 section tests and lower bounds: `cycle4CoDecomp`, `iterFilterDiagram`, `sectionTestDiagram`, order-dependence and internal-edge counterexamples (`truthTableCounterexampleDiagram`, `k3CounterexampleDiagram`), repaired `canonicalSectionTestDiagram` truth-table equivalences, and $K_{m,m}$ adversary lower bounds (`steps_ge_sq_of_decides_inLim_bipartite`, `not_exists_const_steps_le_general_fvs_bound`). |
| [`Papers/arxiv_2605_24240/GraphAlgorithm.lean`](Papers/arxiv_2605_24240/GraphAlgorithm.lean) | Remark 3.3 functor `multiDigraphBarycentricFunctor` (and non-conservativity witness), Section 3 edge-image counterexample and repair (`range_imageDiagram_edge_eq_image_vert`), and Theorem 4.6 step-counted FPT algorithm `graphInLimAlg` (`graphInLimAlg_run_iff_inLim`, `graphInLimAlg_queries_le`, `graphInLimAlg_steps_le`, `graphInLimAlg_steps_le_edges`, `graphInLimAlg_steps_le_of_edge_linear`). |
| [`Papers/arxiv_2605_24240/CSets.lean`](Papers/arxiv_2605_24240/CSets.lean) | Corollary 4.7 & Section 5: finite copresheaf category `C ⥤ FintypeCat` (`inLim_cset_iff_forall_eval`), $K_{m,m}$ copresheaf lower bound (`not_exists_const_steps_le_general_cset_fvs_bound`), repaired FPT copresheaf algorithm `csetGraphInLimAlg`, and $n$-coloring presheaf co-decompositions (`homColoringCoDecomp`, `inLim_homColoringCoDecomp_iff_not_nonempty_hom`, `homColoringDecideAlg`). |
| [`Papers/arxiv_2605_24240.lean`](Papers/arxiv_2605_24240/) | Top-level umbrella re-exporting all eight modules. |

## Paper-to-Lean Correspondence Summary

| Paper Item (`arXiv:2605.24240v1`) | Principal Lean Declarations |
|:--- |:--- |
| Lemma 2.1 (`main.tex:278`) | `discreteInLimAlg`, `discreteInLimAlg_run_iff_inLim`, `discreteInLimAlg_steps_le` |
| Lemma 2.2 (`main.tex:314`) | `mono_from_isInitial_of_hasStrictInitialObjects`, `cospanCounterexampleDiagram` |
| Lemma 2.4 (`main.tex:427`) | `isRegularEpi_iff_strongEpi`, `isRegularEpi_comp`, `isRegularEpi_of_comp`, `isIso_of_isRegularEpi_of_mono`, `isIso_image_ι_of_isRegularEpi`, `existsUnique_image_comp_to_image`, `isRegularEpi_natTrans_iff`, `instRegularFunctorCategory` |
| Lemma 2.5 (`main.tex:470`) & Theorem 2.7 (`main.tex:494`) | `limitImageDiagramIso`, `commuting_rectangle_imageDiagram`, `commuting_rectangle_imageDiagram_of_not_isInitial_terminal`, `inLim_fintypeCat_iff_exists_isEmpty_imageDiagram` |
| Corollary 2.8 (`main.tex:516`) | `isInitial_imageDiagram_forall_of_exists` |
| Definitions 3.1, 3.2 & Remark 3.3 (`main.tex:531–584`) | `MultiDigraph`, `simpleGraphToMultiDigraphFullyFaithful`, `MultiDigraphBarycentric`, `BarycentricSubdivision`, `multiDigraphBarycentricFunctor`, `nonempty_iso_barycentric_cospan_span` |
| Definition 3.4 & Lemma 3.5 (`main.tex:586–600`) | `StructuredCoDecomp`, `IsTreeShaped`, `IsForestShaped`, `MatchingFamily`, `limitEquivMatchingFamily` |
| Example 3.6, Definition 3.7 & Lemma 3.8 (`main.tex:606–669`) | `example36Diagram`, `filterDiagram`, `limitFilterDiagramIso`, `subobject_imageFilterDiagram_eq` |
| Definition 3.9, Propositions 3.10 & 3.11 (`main.tex:673–753`) | `glueDiagram`, `prop311CounterexampleDiagram`, `algo1InternalEdgeCounterexampleDiagram`, `subobject_imageDiagram_eq_filterGlueImageDiagram_of_leaf`, `subobject_imageDiagram_eq_filterGlueImageDiagram_of_filtered_leaf` |
| Algorithm 1 & Theorem 3.12 (`main.tex:759–800`) | `treeImage`, `treeImageAlg`, `treeImageAlg_run`, `treeImageAlg_queries_le`, `treeImageAlg_steps_le` |
| Corollary 3.13 & Algorithm 2 (`main.tex:802–830`) | `forestInitial`, `forestInLimAlg`, `forestInLimAlg_run_iff_inLim`, `forestInLimAlg_queries_le`, `forestInLimAlg_steps_le` |
| Definitions 4.1–4.2, Remark 4.3, Example 4.4 & Lemma 4.5 (`main.tex:870–978`) | `cycle4CoDecomp`, `sectionTestDiagram`, `canonicalSectionTestDiagram`, `truthTableCounterexampleDiagram`, `k3CounterexampleDiagram`, `inLim_iff_forall_matchingFamily_sectionTestDiagram`, `inLim_iff_forall_sectionTestDiagram_of_isIndepSet` |
| Theorem 4.6 (`main.tex:980`) | `graphInLimAlg`, `graphInLimAlg_run_iff_inLim`, `graphInLimAlg_queries_le`, `graphInLimAlg_steps_le_edges`, `graphInLimAlg_steps_le`, `graphInLimAlg_steps_le_of_edge_linear`, `not_exists_const_steps_le_general_fvs_bound` |
| Corollary 4.7 (`main.tex:1003`) | `inLim_cset_iff_forall_eval`, `csetGraphInLimAlg`, `csetGraphInLimAlg_run_iff_inLim`, `csetGraphInLimAlg_queries_le`, `csetGraphInLimAlg_steps_le`, `not_exists_const_steps_le_general_cset_fvs_bound` |
| Section 5 Discussion — Graph Coloring (`main.tex:1018–1020`) | `homColoringCoDecomp`, `colimitHomEquivLimitHomColoring`, `inLim_homColoringCoDecomp_iff_not_nonempty_hom`, `not_inLim_homColoringCoDecomp_complete_three`, `inLim_homColoringCoDecomp_complete_four_three`, `homColoringDecideAlg`, `homColoringDecideAlg_run_iff`, `homColoringDecideAlg_steps_le` |
