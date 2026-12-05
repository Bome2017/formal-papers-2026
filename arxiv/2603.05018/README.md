# Causal Fermion Systems, Non-Commutative Geometry and Generalized Trace Dynamics (`arXiv:2603.05018v2`)

## Formalization Notes

Four repairable statement discrepancies and sign/normalization conventions in `arXiv:2603.05018v2`
are documented and formalized below:
1. Section 3.5, immediately following Definition 3.2: `RepresentsScalarProduct S Hf c` fixes only
   the orthogonal compression `π_{Hf} * S * π_{Hf}` unless `Hf` is `S`-invariant.
2. Section 3.7, Lemma 3.3 and the space $\mathcal{D}_f$: exact `n + n` positive/negative eigenvalue
   counts and full rank require non-degeneracy (`ker D_F = ⊥`).
3. Section 2.3.5, self-quadratic `k`-term and `ε`-regulator: `± (k/2) Re Tr(Q₁² + Q₂²)` yields
   cross-coupled equations (`Q̈₁ ∓ k Q₂ = 0`), and `Re Tr(V₁ V₂ + ε(V₁² + V₂²))` remains indefinite
   for `0 ≤ ε < 1/2`, becoming positive definite on Hermitian pairs for `ε > 1/2`.
4. Two-point correlator sign conventions (Section 2.2, Eq. (2.27) vs. Section 3.7) and STM action
   normalization / `+i` vs. conjugate `-i` coupling (Section 2.3).

All items below concern compiled statements in `tracedynamics.tex` (`arXiv:2603.05018v2`,
PoS(Corfu2025)253, 2026). Every discrepancy below is repairable by adding missing regularity,
invariance, or sign/normalization hypotheses: no central theorem of the paper is affected beyond
these local adjustments, and every counterexample, comparison, and adjusted formulation is
formalized in `namespace Papers.arxiv_2603_05018` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

---

### 1. Operator Restriction in Representing the Scalar Product (Section 3.5, following Definition 3.2)

- **Source statement**: After Definition 3.2 (characterizing when the commutator inner product
  represents the scalar product on a subspace $\mathcal{H}^{\mathrm{f}} \subset \mathcal{H}$,
  $\langle \psi^u \mid \psi^v \rangle^\Omega = c \langle u \mid v \rangle_{\mathcal{H}}$ for all
  $u, v \in \mathcal{H}^{\mathrm{f}}$ with $c > 0$), Section 3.5 states that via the
  Riesz-representing operator $\mathscr{S}$ ($\langle u \mid \mathscr{S} v \rangle_{\mathcal{H}} = \langle \psi^u \mid \psi^v \rangle^\Omega$), this property is equivalent to
  $$\mathscr{S}|_{\mathcal{H}^{\mathrm{f}}} = c\,\mathbf{1}|_{\mathcal{H}^{\mathrm{f}}}.$$
- **Note**: While $\mathscr{S} v = c v$ on $\mathcal{H}^{\mathrm{f}}$ implies
  `RepresentsScalarProduct S Hf c` (`Papers.arxiv_2603_05018.representsScalarProduct_of_eqOn`),
  the converse fails whenever $\mathcal{H}^{\mathrm{f}}$ is not $\mathscr{S}$-invariant: the
  quadratic form fixes only the orthogonal compression $\pi_{\mathcal{H}^{\mathrm{f}}} \mathscr{S} \pi_{\mathcal{H}^{\mathrm{f}}}$, not the off-diagonal components mapping $\mathcal{H}^{\mathrm{f}}$ into
  $(\mathcal{H}^{\mathrm{f}})^\perp$.
- **Counterexample (`Papers.arxiv_2603_05018.not_eqOn_of_representsScalarProduct_counterexample`)**:
  In `Papers/arxiv_2603_05018/ConservationAndNoether.lean`, on `EuclideanSpace ℂ (Fin 2)` with
  `Hf = ℂ ∙ e₀` and the self-adjoint rank-one matrix $S = \begin{pmatrix} 1 & 1 \\ 1 & 1 \end{pmatrix}$,
  `RepresentsScalarProduct S Hf 1` holds, yet $S e_0 = e_0 + e_1 \neq e_0$.
- **Adjusted formulations**:
  - `Papers.arxiv_2603_05018.representsScalarProduct_iff_starProjection`: in full generality
    (whenever $\mathcal{H}^{\mathrm{f}}$ admits orthogonal projection $\pi_{\mathcal{H}^{\mathrm{f}}}$),
    `RepresentsScalarProduct S Hf c ↔ 0 < c ∧ π_{Hf} * S * π_{Hf} = c • π_{Hf}`.
  - `Papers.arxiv_2603_05018.representsScalarProduct_iff_eqOn_of_invariant`: when
    $\mathcal{H}^{\mathrm{f}}$ is $\mathscr{S}$-invariant (`Submodule.map S Hf ≤ Hf`), literal
    equivalence with `0 < c ∧ ∀ v ∈ Hf, S v = (c : ℂ) • v` holds.

---

### 2. Missing Non-Degeneracy Hypothesis in Lemma 3.3 and $\mathcal{D}_f$ (Section 3.7)

- **Source statement**: Lemma 3.3 states:
  > *Let $\dim \mathcal{H}_F = 2n$. If $D_F$ is self-adjoint and anti-commutes with a grading
  > operator, then it has exactly $n$ positive and $n$ negative eigenvalues. The spectrum is
  > symmetric with respect to zero. Moreover, $D_F$ is traceless.*

  Likewise, the subsequent definition of $\mathcal{D}_f := \{ D_F \mid D_F = D_F^* \text{ and } \{\sigma, D_F\} = 0 \}$ in Section 3.7 asserts that all operators in $\mathcal{D}_f$ have full rank.
- **Note**: Without requiring $\ker D_F = \{0\}$ (equivalently invertibility of the
  off-diagonal block $X$ when the grading has balanced $n + n$ eigenspaces), $D_F$ can have
  zero eigenvalues, reducing the counts of strictly positive and strictly negative eigenvalues
  below $n$ and preventing full rank. (Note also that without $\ker D_F = \{0\}$, a general
  grading involution $\gamma$ with $\gamma^2 = 1$ need not even split $\mathcal{H}_F$ into
  equal $n + n$ eigenspaces, as seen when $D_F = 0$ and $\gamma = \mathbf{1}$; even for the
  balanced grading $\sigma = \mathrm{diag}(\mathbf{1}_n, -\mathbf{1}_n)$, any singular $X$ fails.)
- **Counterexamples (`Papers/arxiv_2603_05018/SpectralTripleEmbedding.lean`)**:
  - `Papers.arxiv_2603_05018.lem_nn_counterexample_zero`: on `EuclideanSpace ℂ (Fin 2)` ($n = 1$)
    with $\gamma = \mathrm{diag}(1, -1)$ and $D_F = 0$, $D_F$ is self-adjoint and anticommutes with
    $\gamma$, yet has `0` positive and `0` negative eigenvalues (`0 ≠ 1`) and is non-invertible.
  - `Papers.arxiv_2603_05018.lem_nn_counterexample_nonzero_singular`: on
    `EuclideanSpace ℂ (Fin 4)` ($n = 2$) with $\gamma = \mathrm{diag}(1, 1, -1, -1)$ and nonzero
    self-adjoint off-diagonal block $D_F = \begin{pmatrix} 0 & X \\ X^* & 0 \end{pmatrix}$ for
    $X = \mathrm{diag}(1, 0)$, $D_F \neq 0$ anticommutes with $\gamma$, yet has `1` positive and
    `1` negative eigenvalue (`1 ≠ 2`) and nontrivial kernel (`ker D_F ≠ ⊥`).
- **Unconditional results and adjusted formulation (`Papers/arxiv_2603_05018/SpectralTripleEmbedding.lean`)**:
  - Unconditionally on any finite-dimensional `TauCeti.EvenSpectralTriple`: `D_F` has symmetric
    eigenvalues (`eigenvalues_rev_of_evenSpectralTriple`), zero trace
    (`trace_dirac_eq_zero_of_evenSpectralTriple`), equal positive and negative eigenspace
    dimensions (`finrank_posEigenSubspace_eq_negEigenSubspace_of_evenSpectralTriple`), and
    `finrank ≤ n` for both (`finrank_posEigenSubspace_le_half_of_evenSpectralTriple`).
  - Adjusted formulation (`Papers.arxiv_2603_05018.lem_nn_of_ker_eq_bot`, and
    `Papers.arxiv_2603_05018.lem_nn_clm_of_ker_eq_bot`): assuming `ker D_F = ⊥` (on a
    `2 * n`-dimensional space), `D_F` has exact eigenvalue counts `n` and `n`, and the grading
    eigenspaces `ker (γ ∓ 1)` each necessarily have dimension `n`.

---

### 3. Section 2.3.5 Self-Quadratic Potential and Kinetic Regulator

- **Source statement**: Under *"On alternative $k$-terms"*, Section 2.3.5 asserts that adding
  $\frac{k}{2} \mathrm{Tr}(Q_1^2 + Q_2^2)$ to $\mathrm{Tr}(\dot{Q}_1 \dot{Q}_2)$ also yields
  $\ddot{Q}_i + k Q_i = 0$, and states that a small regulator
  $\epsilon\,\mathrm{Tr}(\dot{Q}_1^2 + \dot{Q}_2^2)$ (with $\epsilon \to 0^+$ at the end)
  yields a positive-definite kinetic metric.
- **Discrepancies**:
  1. Because the kinetic term $\mathrm{Tr}(\dot{Q}_1 \dot{Q}_2)$ cross-couples $Q_1$ and $Q_2$,
     adding either sign $\frac{s k}{2}\,\mathrm{Re}\,\mathrm{Tr}(Q_1^2 + Q_2^2)$ ($s \in \{1, -1\}$)
     to $\mathrm{Re}\,\mathrm{Tr}(\dot{Q}_1 \dot{Q}_2)$ produces the **cross-coupled** Euler–Lagrange
     equations $\ddot{Q}_1 - s k Q_2 = 0$ and $\ddot{Q}_2 - s k Q_1 = 0$, rather than
     $\ddot{Q}_i + k Q_i = 0$ (which instead arises from the cross-term $-k\,\mathrm{Re}\,\mathrm{Tr}(Q_1 Q_2)$
     in the matrix Bateman Lagrangian of Section 2.3.5). In normal modes $Q_\pm = (Q_1 \pm Q_2)/\sqrt{2}$,
     the signs split as $\ddot{Q}_+ - s k Q_+ = 0$ and $\ddot{Q}_- + s k Q_- = 0$.
  2. In normal modes $(V_+, V_-)$, the regulated kinetic quadratic form
     $K_\epsilon(V_1, V_2) = \mathrm{Re}\,\mathrm{Tr}(V_1 V_2 + \epsilon(V_1^2 + V_2^2))$ equals
     $(\tfrac{1}{2} + \epsilon)\,\mathrm{Re}\,\mathrm{Tr}(V_+^2) + (\epsilon - \tfrac{1}{2})\,\mathrm{Re}\,\mathrm{Tr}(V_-^2)$.
     Thus $K_\epsilon$ remains **indefinite** for all $0 \le \epsilon < \tfrac{1}{2}$ (so the regime
     $\epsilon \to 0^+$ stays strictly indefinite), and becomes positive definite on nonzero pairs of
     Hermitian matrices only once $\epsilon > \tfrac{1}{2}$.
- **Verified results (`Papers/arxiv_2603_05018/MatrixBatemanOscillator.lean`)**:
  - `Papers.arxiv_2603_05018.stmSelfQuad_isActionStationary_iff` and
    `Papers.arxiv_2603_05018.stmSelfQuad_normalModes_eom`: exact Euler–Lagrange and normal-mode
    equations for `stmSelfQuadL s k`.
  - `Papers.arxiv_2603_05018.stmSelfQuad_counterexample_add` ($s = 1$) and
    `Papers.arxiv_2603_05018.stmSelfQuad_counterexample_sub` ($s = -1$): for any $d > 0$ and
    $k > 0$, explicit stationary exponential matrix trajectories satisfying the action principle for
    `stmSelfQuadL` while violating $\ddot{Q}_1(t) + k Q_1(t) = 0$ at every $t$.
  - `Papers.arxiv_2603_05018.stmRegulatedKinetic_normalModes`,
    `Papers.arxiv_2603_05018.stmRegulatedKinetic_indefinite_below_half` (negative value on
    $(I, -I)$ for any $\epsilon < \tfrac{1}{2}$), and adjusted formulation
    `Papers.arxiv_2603_05018.stmRegulatedKinetic_posDef_of_gt_half` (strict positivity on all
    nonzero Hermitian matrix pairs when $\epsilon > \tfrac{1}{2}$).

---

### 4. Sign and Normalization Conventions Across Equations

1. **CFS two-point correlator sign (Section 2.2, Eq. (2.27) vs. Section 3.7)**:
   - Eq. (2.27) in Section 2.2 defines $P(x, y)\,\phi = -\sum_i \psi^{e_i}(x)\,\prec \psi^{e_i}(y) \mid \phi \succ_y$
     using the spin inner product $\prec u \mid v \succ_x = -\langle u \mid x v \rangle_{\mathcal{H}}$
     (Eq. (2.25)), which yields $\pi_x (y \phi)$ (`Papers.arxiv_2603_05018.cfsTwoPointCorrelatorOfBasis_eq`).
   - Section 3.7 omits the leading minus sign under the same $\prec u \mid v \succ_x = -\langle u \mid x v \rangle_{\mathcal{H}}$
     convention, yielding $-\pi_x (y \phi)$ (`Papers.arxiv_2603_05018.cfsTwoPointCorrelatorOfBasis_posSign_eq`).
     For the NCG zero-extension $D_F[\xi_a]$ in Section 3.7, the paper defines $\prec u \mid v \succ_{D_F[\xi_a]}$
     without the leading minus sign, restoring $+\pi_a (D_F[\xi_a]\,\phi)$
     (`Papers.arxiv_2603_05018.ncgTwoPointCorrelatorOfBasis_eq`).
2. **STM unified Lagrangian normalization and complex conjugation (Section 2.3)**:
   - The unified STM action in Section 2.3 introduces an overall factor of $\tfrac{1}{2}$ relative
     to the component action integrand (`Papers.arxiv_2603_05018.stm_action_reduction_eq`).
   - Recovering the uncoupled harmonic equations $\ddot{Q}_i + (\alpha/L)^2 Q_i = 0$
     (`Papers.arxiv_2603_05018.stmHarmonic_isActionStationary_iff`) requires keeping the same sign
     $+i (\alpha/L)$ in both factors of the product Lagrangian (`stmHarmonicL`) rather than literal
     complex conjugation $-i (\alpha/L)$ in the first factor (`\dot{Q}_1^\dagger`), which flips the
     total derivative into an antisymmetric Bateman imaginary damping term and produces
     $\ddot{Q}_1 - 2i(\alpha/L)\dot{Q}_1 - (\alpha/L)^2 Q_1 = 0$ and
     $\ddot{Q}_2 + 2i(\alpha/L)\dot{Q}_2 - (\alpha/L)^2 Q_2 = 0$
     (`Papers.arxiv_2603_05018.stmLiteralDagger_isActionStationary_iff`).

## Source & Attribution

- **Title**: *Causal Fermion Systems, Non-Commutative Geometry and Generalized Trace Dynamics*
- **Author(s)**: Shane Farnsworth, Felix Finster, Claudio F. Paganini, Tejinder P. Singh
- **Copyright**: Copyright © 2026 Shane Farnsworth, Felix Finster, Claudio F. Paganini, Tejinder P. Singh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.05018v2 (`arXiv:2603.05018v2`); DOI: https://doi.org/10.22323/1.509.0253; PoS(Corfu2025)253 (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers the compiled mathematical definitions, structural lemmas, variational
derivations, and comparison theorems of `tracedynamics.tex`
(`arXiv:2603.05018v2`, PoS(Corfu2025)253, 2026) inside `namespace Papers.arxiv_2603_05018`.
Every theorem is proved strictly under **standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`), with zero `sorry`s and zero external axioms.

Sections of the source text that provide conceptual, physical, or heuristic surveys without formal
mathematical theorem statements—such as historical background on effective field theory, heuristic
asymptotic discussions of infinite-dimensional Dixmier-trace / heat-kernel expansions
(Eq. (2.11)) and Minkowski light-cone expansions (Eq. (2.28)), and qualitative
phenomenological proposals for $\mathrm{E}_8 \times \mathrm{E}_8$ symmetry breaking, spontaneous
localization, and collapse interpretations—are captured through their underlying formal structures
(finite-dimensional spectral action, local correlation operators, commutator inner products,
split bi-quaternion algebras, Grassmann-matrix Adler–Millard charges, and STM/Bateman trace
dynamics). Four statement and sign/normalization discrepancies discovered during formalization are
logged with explicit counterexamples and adjusted formulations in [Formalization Notes](#formalization-notes).

## Module Map

- **`Papers/arxiv_2603_05018.lean`**: Root module importing and re-exporting all nine submodules.
- **`Papers/arxiv_2603_05018/CausalFermionDefs.lean`**: Core CFS structures from Section 2.2
  (Definition 2.1, Definition 2.2, Eq. (2.15), Eq. (2.19), Eq. (2.20), Eq. (2.21), Eq. (2.24),
  Eq. (2.26)): spin spaces `spinSpace`, positive/negative eigenspaces, `causalFermionSpace`,
  `CausalFermionSystem`, `pushforwardCFS`, `spinProj`, `spinInner`, `physicalWaveFunction`,
  closed-chain polynomial and eigenvalues, `causalLagrangian`, `causalAction`,
  `boundednessFunctional`, `volumeFunctional`, `traceFunctional`, causal trichotomy (`IsSpacelike`,
  `IsTimelike`, `IsLightlike`), spacelike vanishing characterization
  `causalLagrangian_eq_zero_iff_isSpacelike`, and a nontrivial `n = 2` witness
  `causalFermionSystem_nonvacuity_witness`.
- **`Papers/arxiv_2603_05018/DiagonalAction.lean`**: Finite-rank Hilbert–Schmidt and trace-class
  bridge, diagonal causal action `diagonalCausalAction` (Section 3.4), Lemma 3.1
  (`causalLagrangian_self_eq_trace` and `causalLagrangian_self_eq_diagTraceMatrix_sq`), rank-1
  sharpness counterexample `regularity_necessary_for_Ldiag2_witness`, and the trace-dynamics
  integral reduction `diagonalCausalAction_eq_integral_trace`.
- **`Papers/arxiv_2603_05018/ConservationAndNoether.lean`**: Section 3.5 conservation laws:
  commutator inner product `commutatorInner`, sesquilinearity and Hermitian symmetry,
  Riesz-representing self-adjoint operator `representingOperator` / `commutatorOperator`,
  Definition 3.2 `RepresentsScalarProduct`, compression-vs.-restriction refinement of the operator
  condition following Definition 3.2 (`not_eqOn_of_representsScalarProduct_counterexample` alongside
  `representsScalarProduct_iff_starProjection` and `representsScalarProduct_iff_eqOn_of_invariant`),
  and finite-dimensional CCR and global-representation obstructions (`not_ccr_finiteDimensional`,
  `not_representsScalarProduct_top_of_trace_eq_zero`, `trace_zero_proper_subspace_witness`).
- **`Papers/arxiv_2603_05018/SpectralTripleEmbedding.lean`**: Sections 2.1.2 and 3.7 NCG–CFS
  bridge: finite spectral action `finiteSpectralAction` and spectral sum formula
  `trace_cfc_eq_finiteSpectralAction`; tensor enlargement `tensorLift` preserving
  `causalFermionSpace` and `IsRegular` (including `dim H_F = 32` in `tensorLift_sm_dim_thirtyTwo`);
  isometric internal embeddings `InternalEmbedding` and unitary quotient `EmbeddingQuotient`;
  commuting-block determinant `det_fromBlocks_of_commute` and off-diagonal characteristic
  polynomial; unconditional spectral symmetry and tracelessness for finite-dimensional
  `TauCeti.EvenSpectralTriple`, Lemma 3.3 and $\mathcal{D}_f$ counterexamples
  (`lem_nn_counterexample_zero`, `lem_nn_counterexample_nonzero_singular`) with adjusted formulation
  `lem_nn_of_ker_eq_bot`; zero-extension `zeroExtendOp`, NCG two-point correlator
  `ncgTwoPointCorrelatorOfBasis_eq`, and strict CFS generality witness
  `cfs_strictly_larger_than_ncg_witness`.
- **`Papers/arxiv_2603_05018/LocalCorrelationAndTwoPoint.lean`**: Remaining CFS and bridge
  constructions: basis-independent local correlation operator `localCorrelationOp` (Eq. (2.14)),
  orthonormal-basis matrix entries, self-adjointness, inertia bound into `causalFermionSpace`
  (`localCorrelationOp_mem_causalFermionSpace`), Dirac `(2, 2)` realization
  (`diracLocalCorrelationOp_mem_causalFermionSpace`, `diracLocalCorrelationOp_nonvacuity_witness`),
  closed-chain rank bound `finrank_spinSpace_mul_le`, `Tr(L_P² D²) = ∑ (L_P λ_i)²`, CFS two-point
  correlator `cfsTwoPointCorrelatorOfBasis_eq` (Eq. (2.27), with positive-sign comparison
  `cfsTwoPointCorrelatorOfBasis_posSign_eq`), `spinTrace_zeroExtendOp_eq_zero`, and unitary
  invariance / first variation of `freeTraceLagrangian`.
- **`Papers/arxiv_2603_05018/TraceDynamicsAndBateman.lean`**: Sections 2.3.3 and 3.5.3: split
  bi-quaternions `SplitBiquaternion`, anticommutation/commutation relations, conjugation, 6D `(3, 3)`
  norm `x6_mul_splitBiquatConj`, and 6D/4D Dirac symbol quadratic forms (`diracSymbol6`,
  `diracSymbol4`, `diracSymbol4Prime`); Grassmann-graded supercommutative matrix trace cyclicity,
  `adlerMillardCharge` (Eq. (2.33)), `adlerMillardCharge_conservation`, and a concrete nonzero
  conserved Grassmann realization over `ExteriorAlgebra ℂ (ℂ × ℂ)`.
- **`Papers/arxiv_2603_05018/ClassicalBateman.lean`**: Section 2.3.5 scalar Bateman oscillator:
  `classicalBatemanL`, variational equivalence `classicalBateman_isActionStationary_iff` via
  `TauCeti.isActionStationary_iff_eulerLagrange`, free limit, conserved Bateman energy
  `classicalBateman_energy_conserved`, explicit damped/amplified witness, and normal-mode ghost
  diagonalization `classicalBatemanL_normalModes`.
- **`Papers/arxiv_2603_05018/BatemanAndSTM.lean`**: Frobenius-normed matrix calculus (`realTraceCLM`,
  `realTracePairCLM`), free matrix trace-dynamics EOM `matrixTraceLagrangianFree_isActionStationary_iff`,
  unified STM reduction `stm_action_reduction_eq`, and comparison between the `+i` harmonic
  Lagrangian `stmHarmonicL` (`stmHarmonic_isActionStationary_iff`) and literal complex conjugation
  `-i` (`stmLiteralDaggerL`, `stmLiteralDagger_isActionStationary_iff`).
- **`Papers/arxiv_2603_05018/MatrixBatemanOscillator.lean`**: Section 2.3.5 matrix Bateman
  oscillator (`stmBatemanL`), exact EOM equivalence `stmBateman_isActionStationary_iff`, conserved
  trace-Hamiltonian `stmBateman_energy_conserved`, non-commuting `Fin 2` witness
  `stmBateman_matrix_witness`, matrix normal-mode diagonalization `stmBatemanL_normalModes` and
  ghost signature, plus the analysis of the self-quadratic $k$-term
  (`stmSelfQuad_isActionStationary_iff`, `stmSelfQuad_counterexample_add`,
  `stmSelfQuad_counterexample_sub`) and kinetic regulator threshold
  (`stmRegulatedKinetic_indefinite_below_half`, `stmRegulatedKinetic_posDef_of_gt_half`).
