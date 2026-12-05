# On Three Problems About Well-Filteredness of $T_0$-Spaces (`arXiv:2607.06308v1`)

A complete Lean 4 formalization of Xiaoquan Xu and Xinpeng Wen's paper *"On three problems about well-filteredness of $T_0$-spaces"* (`arXiv:2607.06308v1`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record minor statement and proof discrepancies encountered while formalizing Xiaoquan Xu and Xinpeng Wen, *"On three problems about well-filteredness of $T_0$-spaces"* (`arXiv:2607.06308v1`), together with the corresponding Lean 4 resolutions and counterexample theorems.

### 1. Domain of Definition 1.4 (`\label{rudinset}`, lines 260–268)

- **Source text (`arXiv:2607.06308v1`, Section 1, lines 260–268)**: Definition 1.4 opens with *"Let $X$ be a $T_0$-space and $A$ a nonempty closed set of $X$."* Immediately afterward, parts (1) and (2) define Rudin sets and $\mathsf{WD}$ sets using the closure $\overline{A}$ and distinguish $\mathsf{RD}(X)$ and $\mathsf{WD}(X)$ from $\mathsf{RD}_c(X) = \{\overline{A} : A \in \mathsf{RD}(X)\}$ and $\mathsf{WD}_c(X) = \{\overline{A} : A \in \mathsf{WD}(X)\}$. Moreover, Definition 1.9(1),(4),(5) states that $\mathcal{S}(X) \subseteq \mathsf{RD}(X)$ and $\mathcal{S}(X) \subseteq \mathsf{WD}(X)$ for all singletons $\{x\}$, which need not be closed in a $T_0$-space.
- **Formalization resolution**: Following `[Shen-Xi-Xu-Zhao-2019, Definition 2.1]` and `[Xu-Shen-Xi-Zhao-2020-2, Definitions 4.6 and 6.1]`, `IsRudinSet` and `IsWDSet` in [`Preliminaries.lean`](Papers/arxiv_2607_06308/Preliminaries.lean) are defined for arbitrary nonempty subsets $A \subseteq X$, while `closedRudinSets` ($\mathsf{RD}_c(X)$) and `closedWDSets` ($\mathsf{WD}_c(X)$) isolate the closed members, satisfying `closedRudinSets X = closure '' rudinSets X` (`closedRudinSets_eq_image_closure`) and `closedWDSets X = closure '' wdSets X` (`closedWDSets_eq_image_closure`).

### 2. Omitted Closedness Subscript $c$ in Lemma 1.5 (`\label{DRWIsetrelation}`, lines 270–272)

- **Source text (`arXiv:2607.06308v1`, Section 1, lines 270–272)**: Lemma 1.5 states
  $$\mathcal{S}_c(X) \subseteq \mathcal{D}_c(X) \subseteq \mathsf{RD}(X) \subseteq \mathsf{WD}(X) \subseteq \mathsf{Irr}_c(X),$$
  omitting the subscript $c$ on $\mathsf{RD}_c(X)$ and $\mathsf{WD}_c(X)$ (cf. `[Xu-Shen-Xi-Zhao-2020-2, Proposition 6.2]`).
- **Counterexample & resolution**: On the $T_0$ Sierpiński space $X = \Sigma 2$ (`Topology.WithUpperSet Bool`), the singleton $\{\top\}$ (`{Topology.WithUpperSet.toUpperSet true}`) is a Rudin set and a $\mathsf{WD}$ set (`singleton_true_mem_rudinSets_withUpperSet_bool`, `singleton_true_mem_wdSets_withUpperSet_bool`), yet its closure is all of $X$, so $\{\top\}$ is not closed (`not_isClosed_singleton_true_withUpperSet_bool`) and therefore does not belong to $\mathsf{Irr}_c(X)$ (`singleton_true_notMem_irreducibleCloseds_withUpperSet_bool`, `not_wdSets_subset_irreducibleCloseds_withUpperSet_bool`). In [`Preliminaries.lean`](Papers/arxiv_2607_06308/Preliminaries.lean), we formalize both the closed chain
  $$\mathcal{S}_c(X) \subseteq \mathcal{D}_c(X) \subseteq \mathsf{RD}_c(X) \subseteq \mathsf{WD}_c(X) \subseteq \mathsf{Irr}_c(X)$$
  (`singletonClosures_subset_directedClosures`, `directedClosures_subset_closedRudinSets`, `closedRudinSets_subset_closedWDSets`, `closedWDSets_subset_irreducibleCloseds`) and the unclosed chain
  $$\mathcal{S}(X) \subseteq \mathcal{D}(X) \subseteq \mathsf{RD}(X) \subseteq \mathsf{WD}(X) \subseteq \mathsf{Irr}(X)$$
  (`singletons_subset_isDirectedSet`, `isDirectedSet_subset_rudinSets`, `rudinSets_subset_wdSets`, `wdSets_subset_isIrreducible`).

### 3. Domain Space in Lemma 3.1(2) (`\label{lem-function-space-basic-1}`, line 409)

- **Source text (`arXiv:2607.06308v1`, Section 3, line 409)**: For $g : X \to Y$ and $\mathcal{F} \subseteq \mathbb{C}(X, Y)$, condition (2) is printed as *"For each $V \in \mathcal{O}(X)$, $g^{-1}(V) = \bigcup_{f \in \mathcal{F}} f^{-1}(V)$"*, a typographic slip for $V \in \mathcal{O}(Y)$ (cf. `[Xu-Bao-Zhang-2022, Lemma 23]` and Definition 3.2 on line 416).
- **Formalization resolution**: In `closure_eval_image_eq_iff_preimage_eq_biUnion` ([`FunctionSpaces.lean`](Papers/arxiv_2607_06308/FunctionSpaces.lean)), the quantifier ranges over open subsets `V : Set Y` (`IsOpen V`).

### 4. Omitted Order-Compatibility Hypothesis in Theorem 3.4 (`\label{theor-H-sober-property-S-1}`, lines 423–430)

- **Source text (`arXiv:2607.06308v1`, Section 3, lines 423–430)**: Theorem 3.4 assumes only that $\mathcal{T}$ is a topology on $\mathbb{C}(X, Y)$ finer than the pointwise convergence topology, omitting the standing requirement from Definition 3.2 (line 414) and `[Xu-Bao-Zhang-2022, Theorem 36]` that $\mathcal{T}$ is order-compatible on $\mathbb{C}(X, Y)$ (so that $(\mathbb{C}(X, Y), \mathcal{T})$ is in particular a $T_0$-space whose specialization order agrees with the pointwise order on $\mathbb{C}(X, Y)$).
- **Counterexamples & resolution**:
  1. *(Failure of `(1) → (2)` without order-compatibility)*: Take $X = 1$ (`PUnit`), $Y = \Sigma 2$ (`Topology.WithUpperSet Bool`), and $\mathcal{T} = \bot$ (the discrete topology on $\mathbb{C}(1, \Sigma 2)$). Then $\mathcal{T}$ is finer than the pointwise convergence topology and $(\mathbb{C}(1, \Sigma 2), \mathcal{T})$ is $H$-sober for every $R$-subset system $H$ (`isHSober_bot_specContinuousMap_punit_withUpperSet_bool`), yet $\mathcal{T}$ is not order-compatible (`not_isOrderCompatible_bot_specContinuousMap_punit_withUpperSet_bool`) and therefore fails property $S$ (`not_hasPropertyS_bot_specContinuousMap_punit_withUpperSet_bool`, `exists_finer_pointwise_isHSober_not_hasPropertyS`). Without order-compatibility, `(1) → (2)` yields only condition `(S)` (`hasConditionS_of_isHSober`).
  2. *(Failure of `(2) → (1)` even for condition `(S)`)*: Take $X = 1$ (`PUnit`), $Y = \Sigma(\mathbb{N} \cup \{\top\})$ (`Topology.WithScott (WithTop ℕ)`, which is sober by `quasiSober_withScott_withTop_nat`), and let $\mathcal{T}$ (`scottFiniteComplementTopology`) be generated by the Scott/pointwise topology on $\mathbb{C}(1, Y)$ together with $\{f : f(*) \neq \top\}$. Then $\mathcal{T}$ is a $T_0$-topology strictly finer than the pointwise convergence topology (`t0Space_scottFiniteComplementTopology`, `scottFiniteComplementTopology_lt_pointwiseTopology`) and satisfies condition `(S)` for every subset system $H$ (`hasConditionS_scottFiniteComplementTopology`), yet $(\mathbb{C}(1, Y), \mathcal{T})$ is not a $d$-space (`not_isDSpace_scottFiniteComplementTopology`) and hence not $H$-sober for any subset system $H$ containing $\mathcal{D}$ (`not_isHSober_scottFiniteComplementTopology`, `exists_quasiSober_finer_pointwise_hasConditionS_not_isHSober`).
  3. *(Repaired equivalence)*: Adding the hypothesis `IsOrderCompatible (SpecContinuousMap X Y) 𝒯` restores the full equivalence in `isHSober_iff_hasPropertyS` ([`FunctionSpaces.lean`](Papers/arxiv_2607_06308/FunctionSpaces.lean)).

### 5. Non-Scott-Closed Set in the Proof of Example 3.10(c) (`\label{exam-order-compatible-d-topology-on-complete-lattice-is-not-WF}`, line 512)

- **Source text (`arXiv:2607.06308v1`, Section 3, line 512)**: To show $\upsilon(\mathbb{J}_\top) \neq \tau$, the proof text takes $A = \{(1, n) : n \in \mathbb{N}^+\}$ and states that $A$ is a Scott-closed subset of $\mathbb{J}_\top$. Because the directed chain $\{(1, n) : n \in \mathbb{N}^+\}$ has supremum $(1, \infty) \notin A$ in $\mathbb{J}_\top$, $A$ is not Scott-closed in $\mathbb{J}_\top$ (`not_isClosed_columnOne_withScott` in [`JohnstoneTop.lean`](Papers/arxiv_2607_06308/JohnstoneTop.lean)).
- **Formalization resolution**: Statement (c), $\upsilon(\mathbb{J}_\top) \subsetneqq \tau \subsetneqq \sigma(\mathbb{J}_\top)$, holds unchanged. In `johnstoneTopTopology_lt_upper` ([`JohnstoneTop.lean`](Papers/arxiv_2607_06308/JohnstoneTop.lean)), we instead use the Scott-closed lower diagonal $C = \{(n, k) \in \mathbb{J} : k \in \mathbb{N}^+,\, k \le n\}$, which is Scott-closed in $\mathbb{J}_\top$ (and hence $\tau$-closed) but not $\upsilon(\mathbb{J}_\top)$-closed.

## Source & Attribution

- **Title**: *On three problems about well-filteredness of $T_0$-spaces*
- **Author(s)**: Xiaoquan Xu, Xinpeng Wen
- **Copyright**: Copyright © 2026 Xiaoquan Xu, Xinpeng Wen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.06308 (`arXiv:2607.06308v1`); arXiv math.GN (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Scope

The paper resolves three open problems in domain theory and non-Hausdorff topology concerning well-filtered $T_0$-spaces, $d$-spaces, sober spaces, and Scott topologies on function spaces:

1. **Question A (Negative)**: On a complete lattice $L$, although both the upper topology $\upsilon(L)$ and the Scott topology $\sigma(L)$ are well-filtered, there exists a countable Noetherian complete lattice $L = \mathbb{N}^+ \cup \{\bot, \top\}$ admitting an order-compatible $d$-topology $\tau$ with $\upsilon(L) \subsetneqq \tau \subsetneqq \sigma(L)$ such that $(L, \tau)$ is not well-filtered.
2. **Question C (Affirmative)**: Adding a top element $\top$ to Johnstone's directed-complete poset $\mathbb{J}$ and equipping $\mathbb{J}_\top$ with $\tau = \sigma(\mathbb{J}_\top) \setminus \{\{\top\}\}$ produces an order-compatible sober (hence well-filtered) $T_0$-space $Y = (\mathbb{J}_\top, \tau)$ whose specialization Scott space $\Sigma \Omega Y \cong \Sigma \mathbb{J}_\top$ is not well-filtered.
3. **Question B (Negative)**: Combining $[1 \to Y]_\Sigma \cong \Sigma \Omega Y$ with $Y = (\mathbb{J}_\top, \tau)$ and $X = 1$ yields two sober $T_0$-spaces $X, Y$ for which the Scott function space $[X \to Y]_\Sigma$ is not well-filtered, and the Scott topology on $\mathbb{C}(X, Y)$ fails property $S$ with respect to both $\mathsf{WD}$ and $\mathsf{RD}$.

Every compiled definition, lemma, proposition, theorem, and main problem resolution (Questions A, B, and C, together with Examples 2.3 and 3.10 and all formalization notes counterexamples) in `arXiv:2607.06308v1` is formalized and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`); Example 3.8 is formalized via `completeLattice_withUpper_scottFunctionSpace_not_quasiSober`, taking Isbell's 1982 external property (`¬ QuasiSober (Topology.WithScott L)`) as an explicit hypothesis binder.

## Module Organization

All declarations are isolated inside `namespace Papers.arxiv_2607_06308`:

- [`Papers/arxiv_2607_06308.lean`](Papers/arxiv_2607_06308/): Root umbrella importing all five modules below.
- [`Preliminaries.lean`](Papers/arxiv_2607_06308/Preliminaries.lean): Section 1 — specialization order, order-compatible topologies and $d$-topologies, $d$-space characterization, well-filtered spaces, filtered topological Rudin lemma, Rudin sets and $\mathsf{WD}$ sets (with both closed and unclosed inclusion chains), well-filteredness characterizations, Noetherian posets, and $R$-subset systems / $H$-sobriety.
- [`CompleteLatticeDTopology.lean`](Papers/arxiv_2607_06308/CompleteLatticeDTopology.lean): Section 2 — sobriety and well-filteredness of the upper topology and Scott topology (Xi–Lawson theorem) on complete lattices, and the countable Noetherian complete lattice `QuestionALattice` resolving Question A.
- [`JohnstoneTop.lean`](Papers/arxiv_2607_06308/JohnstoneTop.lean): Section 3 (Example 3.10 & Question C) — Johnstone's dcpo `JohnstoneDcpo`, the topped dcpo `WithTop JohnstoneDcpo`, classifications of $\mathrm{Irr}_c$ and $Q$ for $\Sigma \mathbb{J}$ and $\Sigma \mathbb{J}_\top$, sobriety of $(\mathbb{J}_\top, \tau)$, non-well-filteredness of $\Sigma \mathbb{J}_\top$, and the affirmative answer to Question C.
- [`FunctionSpaces.lean`](Papers/arxiv_2607_06308/FunctionSpaces.lean): Section 3 (Lemma 3.1–Theorem 3.4) — order-compatibility bridges, `SpecContinuousMap X Y` under the pointwise order and pointwise convergence topology, `ScottFunctionSpace X Y`, supremum/open-preimage equivalence, property $S$, and the $H$-sobriety characterization (with counterexamples when order-compatibility of $\mathcal{T}$ is omitted).
- [`ScottFunctionSpaces.lean`](Papers/arxiv_2607_06308/ScottFunctionSpaces.lean): Section 3 (Theorem 3.5–Remark 3.9 & Question B) — $H$-sobriety of $[X \to Y]_\Sigma$ when $Y$ is a $d$-space, unconditional $\mathcal{D}$-property $S$, $[X \to \Sigma 2]_\Sigma \cong \Sigma \mathcal{O}(X)$, the parametric complete-lattice upper-topology scheme, and the unconditional negative answer to Question B.

## Key Theorems

- `isDSpace_iff_directedClosures_eq_singletonClosures` (Proposition 1.1)
- `exists_minimalHitCloseds_isIrreducible_subset` (Lemma 1.3, filtered topological Rudin lemma)
- `isWellFilteredSpace_tfae` (Proposition 1.6)
- `isNoetherianPoset_tfae` (Proposition 1.8)
- `quasiSober_of_isUpper_of_completeLattice`, `isWellFilteredSpace_of_isScott_of_completeLattice` (Propositions 2.1 and 2.2)
- `exists_countable_noetherian_completeLattice_dTopology_not_wellFiltered`, `exists_countable_noetherian_completeLattice_isOrderCompatibleDTopology_not_wellFiltered` (Example 2.3 / Question A)
- `isHSober_iff_hasPropertyS` (Theorem 3.4, with order-compatibility hypothesis; see `## Formalization Notes`)
- `isHSober_scottFunctionSpace_iff_hasPropertyS_scott` (Theorem 3.5)
- `hasPropertyS_directed_scott`, `isDSpace_scottFunctionSpace` (Proposition 3.6)
- `scottFunctionSpaceWithUpperSetBoolHomeomorphOpens`, `not_hasPropertyS_irreducible_scott_withUpperSet_bool` (Proposition 3.7)
- `completeLattice_withUpper_scottFunctionSpace_not_quasiSober` (Example 3.8, parameterized by Isbell's 1982 property `¬ QuasiSober (Topology.WithScott L)`)
- `exists_wellFiltered_not_wellFiltered_scott`, `exists_dcpo_topology_wellFiltered_scott_not_wellFiltered` (Example 3.10 / Question C)
- `exists_quasiSober_and_wellFiltered_not_wellFiltered_scottFunctionSpace` (Remark 3.9 & Example 3.10 / Question B)

See `## Formalization Notes` for minor statement discrepancies identified in the source preprint and formally verified in Lean.
