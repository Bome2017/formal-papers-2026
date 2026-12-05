# Formalization of `arXiv:2608.24943v2`

## Source & Attribution

- **Title**: *A Note on the Measure of Vector and Pythagorean Theorem*
- **Author(s)**: Yu. V. Brezhnev
- **Copyright**: Copyright © 2026 Yu. V. Brezhnev (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.24943 (`arXiv:2608.24943v2`); arXiv math.GM (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a complete, `sorry`-free Lean 4 formalization of Yu. V. Brezhnev's paper *A Note on the Measure of Vector and Pythagorean Theorem* (`arXiv:2608.24943v2`, `QMP-arXiv.tex`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

The paper derives the Euclidean quadratic norm, the Pythagorean theorem, inner-product geometry (parallelogram law, polarization, induced orthogonality, and angle), gauge equivalence under $\mathrm{GL}_2(\mathbb{R}) \times \mathbb{R}_{>0}$, higher-dimensional orthogonal symmetry $\mathrm{O}(n)$, and complex unitary symmetry $\mathrm{U}(n)$ together with the quantum Born rule $p_i = |z_i|^2$ from four primitive principles on a nonnegative nonconstant scalar measure $Q : V \to \mathbb{R}_{\ge 0}$:

1. **Semigroup compatibility and non-global additivity** on an additive pair $(u_0, v_0)$ (Lemma 1, Remark 2).
2. **Scalar-multiplication action / fibre preservation** $Q(u) = Q(v) \implies Q(cu) = Q(cv)$ (Lemma 2).
3. **Coordinate additivity** $Q(au + bv) = Q(au) + Q(bv)$ along an $\aleph$-pair $(u, v)$.
4. **Basis-swap ($\mathfrak{B}$) invariance** $Q(au + bv) = Q(av + bu)$ (and its derivation via unit rescaling).

## Module Map

- [`Papers/arxiv_2608_24943.lean`](Papers/arxiv_2608_24943/): Root barrel module exporting all declarations in `namespace Papers.arxiv_2608_24943`.
- [`Papers/arxiv_2608_24943/Defs.lean`](Papers/arxiv_2608_24943/Defs.lean): Definition 1 (`QuantitativeMeasure`), Remark 1 (`alephMap`), parallelism (`AreParallel`), Lemma 1 (`lemma1_semigroup_compatibility`), Remark 2 (`remark2_non_global_additivity`), fibre preservation (`PreservesFibres`, `HasScalarAction`), Lemma 2 (`lemma2_fibre_factorization`), Definition 2 (`IsAdmissibleAlephPair`), basis normalization (`map_fst_eq_snd_of_isAdmissibleAlephPair`, Remark 4), additivity defect (`additivityDefect`), and `Q`-orthogonality (`IsQOrthogonal`).
- [`Papers/arxiv_2608_24943/FunctionalEq.lean`](Papers/arxiv_2608_24943/FunctionalEq.lean): Cauchy additive equation on bounded intervals $[0, M]$ for nonnegative functions (`additive_on_Icc_nonneg_eq_mul`), continuous multiplicative power-law scaling $k(c) = |c|^\alpha$ (`continuous_mul_nonneg_eq_abs_rpow`), smooth even power laws $c^{2p}$ (`even_pow_of_contDiff_abs_rpow`, Remark 3), linear independence of admissible pairs (`linearIndependent_of_isAdmissibleAlephPair`), and coordinate representation $Q(au + bv) = Q(u)(a^{2p} + b^{2p})$ (`coord_representation_even_pow`).
- [`Papers/arxiv_2608_24943/OrthogonalSymmetry.lean`](Papers/arxiv_2608_24943/OrthogonalSymmetry.lean): Classification of $\mathfrak{B}$-symmetries of $a^{2p} + b^{2p}$ (signed permutations for $p > 1$ via `l2p_invariant_forces_signed_perm` vs. $\mathrm{O}(2)$ and continuous $\mathrm{SO}(2)$ rotations for $p = 1$ via `l2_invariant_iff_mem_orthogonalGroup` and `rotationMatrix2_mem_specialOrthogonalGroup`), and **Theorem 1** (`theorem1_pythagorean_representation`, `right_triangle_pythagorean_identity`).
- [`Papers/arxiv_2608_24943/MainTheorem.lean`](Papers/arxiv_2608_24943/MainTheorem.lean): Remark 5 (`remark4_nonlinearity_of_Q`), Corollary 1 (`corollary1_induced_perpendicular`), Corollary 2 / Definition 3 (`corollary2_uniqueness_of_interpretable`), deduction of swap invariance from scalar action and coordinate additivity (`bInvariance_of_rescaled_pair`), parallelogram law (`parallelogram_law_of_Q`), polarization identity (`polarization_identity_of_Q`), canonical `InnerProductSpace.Core ℝ V` (`inducedInnerProductCore`), emergent angle (`qAngle`, `isQOrthogonal_iff_qAngle_eq_pi_div_two`), **Theorem 2** (`theorem2_canonical_classification`), opening **Proposition** (`proposition_pythagorean_from_Q`), and non-vacuous instantiation on `EuclideanSpace ℝ (Fin 2)` (`nonvacuity_witness_euclidean2`).
- [`Papers/arxiv_2608_24943/ComplexAndHigherDim.lean`](Papers/arxiv_2608_24943/ComplexAndHigherDim.lean): **Corollary 3** in higher finite real dimensions (`corollary3_higher_dim_real`) and complex vector spaces (`corollary3_complex_quadratic_form`), unitary $\mathrm{U}(n)$ invariance, and the quantum Born rule (`quantum_born_rule`).

## Source-to-Lean Correspondence

| Paper Location (`QMP-arXiv.tex`, v2) | Result / Concept | Lean Declaration (`Papers.arxiv_2608_24943`) |
|:--- |:--- |:--- |
| Proposition (Introduction) | Pythagoras' identity from a $\mathfrak{B}$-invariant measure | `proposition_pythagorean_from_Q` |
| Definition 1 (Quantification of vector) | Quantitative measure $Q : V \to \mathbb{R}_{\ge 0}$, $Q \not\equiv \mathrm{const}$ | `QuantitativeMeasure` |
| Remark 1 (Quantification of vector) | Coordinate map $\aleph(a, b; u, v) = Q(au + bv)$ (eq. (3)) | `alephMap` |
| Lemma 1 (Extending the $V$-space algebra) | Semigroup compatibility $\mathscr{A}_+(Q_a, Q_b) = Q_a + Q_b$ yielding $L(u_0 + v_0) = L(u_0) + L(v_0)$ | `lemma1_semigroup_compatibility` |
| Remark 2 (Extending the $V$-space algebra) | Failure of global additivity $Q(u+v) = Q(u) + Q(v)$ | `remark2_non_global_additivity` |
| Lemma 2 (Extending the $V$-space algebra) | Fibre preservation $\iff Q(c \cdot w) = C(c, Q(w))$ (eqs. (6)–(7)) | `PreservesFibres`, `HasScalarAction`, `lemma2_fibre_factorization` |
| Definition 2 (Definition $\to$ Theorem) | Admissible $\aleph$-pair: axioms (8), (9), (10) | `IsCoordinateAdditive`, `IsBInvariantPair`, `IsAdmissibleAlephPair` |
| Remark 3 (Definition $\to$ Theorem) | Ray regularity forcing even integer powers $c^{2p}$ | `even_pow_of_contDiff_abs_rpow`, `coord_representation_even_pow` |
| Proof of Theorem 1, Part (I) | Bounded Cauchy equation & multiplicative scaling $k(c) = |c|^\alpha$, $c^{2p}$ | `additive_on_Icc_nonneg_eq_mul`, `continuous_mul_nonneg_eq_abs_rpow`, `coord_representation_even_pow` |
| Proof of Theorem 1, Part (II) | $\mathfrak{B}$-invariance of $a^{2p} + b^{2p}$ forces $p = 1$ under $\mathrm{SO}(2)$ rotations | `l2p_invariant_forces_signed_perm`, `no_nontrivial_rotation_isSignedPermMatrix2`, `l2_invariant_iff_mem_orthogonalGroup`, `rotationMatrix2_mem_specialOrthogonalGroup` |
| Theorem 1 (Definition $\to$ Theorem) | $Q(a u + b v) = Q(u)(a^2 + b^2)$ and $a^2 + b^2 = c^2$ (eq. (12)) | `IsBInvariantAlephPair`, `theorem1_pythagorean_representation`, `right_triangle_pythagorean_identity` |
| Remark 4 (Proof of Theorem 1, Part (II)) | Normalization of admissible bases $Q[a] = Q[a'] = Q[b]$ (eq. (16)) | `map_fst_eq_snd_of_isAdmissibleAlephPair`, `corollary3_higher_dim_real` |
| Remark 5 (Proof of Theorem 1, Part (III)) | Nonlinearity $Q(2u) = 4 Q(u) \ne 2 Q(u)$ | `remark4_nonlinearity_of_Q` |
| Corollary 1 (Theorem $\to$ Definitions) | Coordinate additivity along $(x, y) \iff x \perp y$ | `corollary1_induced_perpendicular` |
| Corollary 2 / Definition 3 (Theorem $\to$ Definitions) | Uniqueness of $Q$ up to overall positive gauge $\gamma = Q(u)$ | `corollary2_uniqueness_of_interpretable` |
| Theorem 2 (The main theorem: canonicity) | Canonical model existence & uniqueness up to $\mathrm{GL}(V) \times \mathbb{R}_{>0}$ | `theorem2_canonical_classification`, `standardQMeasure` |
| Proof of Theorem 2 (Canonicity) | Deduction of swap symmetry (10) from (8)–(9) by unit rescaling | `bInvariance_of_rescaled_pair` |
| Proof of Theorem 2 (Canonicity) | Defect $\Delta(x, y)$, inner product, parallelogram law, polarization, and angle | `additivityDefect`, `inducedInnerProductCore`, `parallelogram_law_of_Q`, `polarization_identity_of_Q`, `qAngle`, `isQOrthogonal_iff_qAngle_eq_pi_div_two` |
| Corollary 3 (The main theorem: canonicity) | Higher dimensions over $\mathbb{R}$ ($\mathrm{O}(n)$) and $\mathbb{C}$ ($\mathrm{U}(n)$) | `IsCoordinateAdditiveTuple`, `IsBInvariantTuple`, `corollary3_higher_dim_real`, `IsComplexQuantMeasure`, `complex_ray_action_eq_normSq`, `corollary3_complex_quadratic_form` |
| Abstract, Introduction, Corollary 3 | Quantum Born rule $p_i = |z_i|^2$ | `quantum_born_rule` |

## Formalization Notes

- **Ray smoothness hypothesis (Remark 3)**: In Remark 3, the paper adopts standard topological and analyticity conventions along rays to deduce that the continuous multiplicative scaling factor takes the even-power form $c^{2p}$. In Lean (`FunctionalEq.lean`, `OrthogonalSymmetry.lean`, `MainTheorem.lean`, `ComplexAndHigherDim.lean`), this regularity condition is formalized as smooth ray profiles `∀ w : V, ContDiff ℝ ⊤ (fun t : ℝ ↦ Q (t • w))`. This $C^\infty$ assumption is weaker than real-analyticity and suffices to force even integer exponents (`even_pow_of_contDiff_abs_rpow`, `coord_representation_even_pow`).
- **Explicit hypotheses in Theorem 2 and the opening Proposition**: In `QMP-arXiv.tex`, Theorem 2 and the opening Proposition lift an existential additive pair $(u_0, v_0)$ to a global structure via an informal categorical-canonicity argument. In `MainTheorem.lean`, `theorem2_canonical_classification` and `proposition_pythagorean_from_Q` state the existence, uniqueness up to $\mathrm{GL}(V) \times \mathbb{R}_{>0}$, and Pythagorean conclusions under explicit `IsAdmissibleAlephPair`, `IsBInvariantAlephPair`, and ray-smoothness hypotheses, while `bInvariance_of_rescaled_pair` separately formalizes the derivation of swap symmetry (eq. (10)) from scalar action (eq. (8)) and coordinate additivity (eq. (9)) via unit rescaling.
- **Manuscript version and statement numbering (`v1` vs. `v2`)**: This formalization corresponds to `arXiv:2608.24943v2` (`QMP-arXiv.tex`). In `v2`, Remark 4 discusses the equal-gauge normalization of admissible bases ($Q[a] = Q[a'] = Q[b]$, eq. (16)), which is captured by `map_fst_eq_snd_of_isAdmissibleAlephPair` and `corollary3_higher_dim_real`, whereas Remark 5 states the nonlinearity of $Q$. The Lean theorem `remark4_nonlinearity_of_Q` formalizes Remark 5 of `v2`, retaining its `v1`-derived declaration name. Similarly, Lean docstrings refer to Definition 2's axioms (8), (9), and (10) using the source TeX labels `(3)`, `(4)`, and `(4*)`.
- **Lemma 1 (`lemma1_semigroup_compatibility`)**: In the paper, Lemma 1 argues from operational minimalism of the additive semigroup $(\mathbb{R}_{\ge 0}, +)$ that a binary combination operation $\mathscr{A}_+(Q_a, Q_b)$ compatible with vector addition at a pair $(u_0, v_0)$ must be semigroup addition $Q_a + Q_b$, giving $L(u_0 + v_0) = L(u_0) + L(v_0)$. Because operational minimalism is a meta-level principle rather than an internal algebraic axiom, `lemma1_semigroup_compatibility` in `Defs.lean` records this compatibility step by taking `∀ x y : ℝ, A_plus x y = x + y` as an explicit hypothesis alongside `L (u₀ + v₀) = A_plus (L u₀) (L v₀)`.
- **Complex conjugation field in `IsComplexQuantMeasure`**: In `ComplexAndHigherDim.lean`, `IsComplexQuantMeasure` includes the field `conj_invariant` alongside `phase_invariant` to reflect Corollary 3's discussion of complex conjugation $\mathbb{C} \mapsto \mathbb{C}^*$. In the proofs of `complex_ray_action_eq_normSq`, `corollary3_complex_quadratic_form`, and `quantum_born_rule`, `U(1)` phase invariance together with real quadratic scaling already yields $Q(z \cdot w) = |z|^2 Q(w)$, from which conjugation invariance follows as an immediate corollary.

## Scope & Verification

All definitions, lemmas, propositions, theorems, remarks, and corollaries of `arXiv:2608.24943v2` are formalized and verified in Lean 4 (`v4.36.0`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.
