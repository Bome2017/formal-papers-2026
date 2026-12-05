# Construction of EAQECCs with Imperfect Ebits (`arXiv:2605.23119v1`)

Lean 4 formalization of Guanmin Guo and Ruihu Li, *Construction of EAQECCs with imperfect ebits* (`arXiv:2605.23119v1`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All items below refer strictly to the compiled text of Guanmin Guo and Ruihu Li, *Construction of EAQECCs with imperfect ebits* (`arXiv:2605.23119v1`).

### 1. Section 2.2 (Lines 226–271): Trace Form and Isometry $\phi$ in Odd Characteristic

- **Source statement**: Definition 2 defines $(\mathbf{u}, \mathbf{v})_t = \mathrm{tr}_{K/F}((\mathbf{u}, \mathbf{v})_h)$ for $K = \mathbb{F}_{q^2}$, and lines 262–271 assert that $\phi((\mathbf{a} \mid \mathbf{b})) = \beta \mathbf{a} + \beta^q \mathbf{b}$ is an isometry from $(\mathbb{F}_q^{2n}, \langle \cdot, \cdot \rangle_s)$ to $(\mathbb{F}_{q^2}^n, (\cdot, \cdot)_t)$ for every basis $\{\beta, \beta^q\}$.
- **Note**: Because $\mathrm{tr}_{K/F}(\bar{z}) = \mathrm{tr}_{K/F}(z)$, the form $(\mathbf{u}, \mathbf{v})_t$ is symmetric rather than alternating whenever $\mathrm{char}(\mathbb{F}_q) \neq 2$, so it cannot match the alternating symplectic form $\langle \cdot, \cdot \rangle_s$.
- **Counterexample**: `Papers.arxiv_2605_23119.erratum_1_traceInner_not_isometry_odd` in [QuadraticCodes.lean](Papers/arxiv_2605_23119/QuadraticCodes.lean) constructs an explicit basis $\{\beta, \beta^3\}$ of $\mathbb{F}_9 / \mathbb{F}_3$ where $(\phi(1 \mid 0), \phi(0 \mid 1))_t \neq \langle (1 \mid 0), (0 \mid 1) \rangle_s = 1$.
- **Formalization**: Using the trace-alternating form $\langle \mathbf{u}, \mathbf{v} \rangle_a = \mathrm{tr}_{K/F}((\beta^2 - \bar{\beta}^2)^{-1}(\mathbf{u}, \mathbf{v})_h)$ (`traceAlternatingInner`), $\phi$ is an exact symplectic isometry for all prime powers $q$ (`traceAlternatingInner_phiMap`), and in characteristic $2$ with $\mathrm{tr}_{K/F}(\beta) = 1$ it agrees identically with $(\cdot, \cdot)_t$ (`traceAlternatingInner_eq_traceInner_of_charTwo`).

### 2. Section 2.3 (Lines 291–337): Pauli Group Phases, Abelian Subgroups over $\mathbb{F}_{p^r}$, and Normalizers

- **Source statements**:
  1. Line 291 writes $\mathcal{E}_n = \{\omega^i X(\mathbf{a})Z(\mathbf{b}) : i \in \mathbb{F}_p, \mathbf{a}, \mathbf{b} \in \mathbb{F}_q^n\}$ with $\omega = e^{2\pi i / p}$.
  2. Lemma 2 (line 304) writes $\mathcal{A} \subseteq \mathcal{G}_n$ and states that $\mathcal{A}$ is Abelian if and only if $\tau(\mathcal{A})$ is a totally isotropic subspace of $\mathbb{F}_q^{2n}$.
  3. Lines 320–337 (Theorems 2.1–2.2) denote the normalizer of $\mathcal{S} \le \mathcal{E}_n$ by $\mathcal{N}(\mathcal{S})$, write $\mathcal{S}_I = \mathcal{S} \cap \mathcal{N}(\mathcal{S})$, take $|\mathcal{S}_E| = q^{2c}$, and express distances via $\mathcal{N}(\mathcal{S}) \setminus \mathcal{S}$ and $\mathcal{N}(\mathcal{S}) \setminus \mathcal{S}_I$.
- **Discrepancies**:
  1. In characteristic $p = 2$, $X(1)Z(1)$ has order $4$ (`(X(1)Z(1))^2 = -I`), so $\mathcal{E}_n$ requires fourth roots of unity $\omega_4 = i$ (or order-$p$ lifts with scalar phase $i$) in order to admit scalar-free Abelian lifts.
  2. Lemma 2 refers to the quotient $\mathcal{G}_n = \mathcal{E}_n / Z(\mathcal{E}_n) \cong \mathbb{F}_q^{2n}$ where the group-theoretic notion of Abelianity applies to subgroups of $\mathcal{E}_n$; moreover, for $q = p^r$ with $r > 1$, two Pauli operators commute iff $\mathrm{tr}_{\mathbb{F}_q / \mathbb{F}_p}(\langle \tau(g), \tau(h) \rangle_s) = 0$ (`commute_quditPauliGroup_iff`), which is weaker than $\langle \tau(g), \tau(h) \rangle_s = 0$ over $\mathbb{F}_q$.
  3. Because the commutator subgroup of $\mathcal{E}_n$ lies in its scalar center $Z$, every subgroup containing $Z$ is normal ($\mathcal{N}(\mathcal{S}) = \mathcal{E}_n$, so $\mathcal{S} \cap \mathcal{N}(\mathcal{S}) = \mathcal{S}$); any subgroup $\mathcal{S}_E \le \mathcal{E}_n$ projecting onto a $2c$-dimensional symplectic subspace ($c \ge 1$) contains nontrivial commutators and hence has $|\mathcal{S}_E| \ge p q^{2c} > q^{2c}$; and for scalar-free $\mathcal{S}$, non-identity scalars $Z \setminus \{I\}$ lie in the centralizer $C(\mathcal{S}) \setminus \mathcal{S}$ with weight $0$.
- **Counterexamples**: `erratum_2a_strictPauli_no_lift_charTwo` and `erratum_2b_abelian_not_symplectic_isotropic` in [PauliGroup.lean](Papers/arxiv_2605_23119/PauliGroup.lean), and `erratum_2c_normalizer_eq_top`, `erratum_2c_entanglement_subgroup_card_gt`, and `erratum_2c_center_in_centralizer_diff` in [StabilizerCounterexamples.lean](Papers/arxiv_2605_23119/StabilizerCounterexamples.lean).
- **Formalization**: Using the full $2p$-th-root qudit Pauli group, characterizing commutation via `traceSymplecticInner`, taking $\mathcal{S}_I = \mathcal{S} \cap C(\mathcal{S})$ in the central-product decomposition $\mathcal{S} = \mathcal{S}_I \sqcup \mathcal{S}_E$ (`pauli_subgroup_decomp`), and defining logical distances over $\tau(g) \notin \tau(\mathcal{S})$ (`stabilizerDistance`, `eaStabilizerDistance`, with Alice-supported extended logical distance explicitly equated in `theorem_2_eaqecc_aliceDistance` for Theorem 2.2). For general $q = p^r$, `IsMatchingSubgroup`, `IsProperlyMatchingSubgroup`, `EAQECCNe`, `theorem_3_combination_eaqeccNe` (Theorem 3.1), and `remark_1_case_2` all formalize arbitrary scalar-free Abelian Bob subgroups $\mathcal{S}^b$ of size $q^{m - k_b}$ without requiring $\mathbb{F}_q$-linearity on $\tau(\mathcal{S}^b)$ or the joint stabilizer, while `theorem_3_subspace_eaqeccNe`, `isMatchingSubgroup_of_subspace`, and `isProperlyMatchingSubgroup_of_subspace` specialize to the $\mathbb{F}_q$-subspace setting used in Sections 4.2–4.3.

### 3. Section 3.2 (Remark 1, Line 416): Trivial Stabilizer on $c$ Ebits

- **Source statement**: Remark 1(1) writes $\mathcal{S}^b = \{\omega I\}$ when $\mathcal{Q}^{ea}$ is equivalent to a standard $[[n+c, k, d]]_q$ QECC.
- **Note**: For a primitive $p$-th root of unity $\omega$ ($p \ge 2$), the singleton $\{\omega I\}$ does not contain the identity $I$ and is not a subgroup.
- **Formalization**: `Papers.arxiv_2605_23119.remark_1_case_1` in [CombinationEAQECC.lean](Papers/arxiv_2605_23119/CombinationEAQECC.lean) takes the trivial subgroup $\mathcal{S}^b = \{I\}$ (`⊥`), which stabilizes $[[c, c, 1]]_q$.

### 4. Section 4.1 (Lemma 3, Lines 467–476): Purity and Choice of Punctured Coordinates

- **Source statement**: Lemma 3 states that a Hermitian self-orthogonal $[N, u]_{q^2}$ code $\mathcal{C}$ with dual distance $d$ stabilizes a pure QECC $[[N, N - 2u, d]]_q$, and puncturing on any $c$ coordinates ($0 < c \le u$) yields an equivalent $[[N - c, N - 2u, d; c]]_q$ EAQECC.
- **Discrepancies**:
  1. A Hermitian self-orthogonal code with dual distance $d$ need not be pure (it may contain nonzero codewords of weight $\le d$), in which case the quantum distance of the stabilized code can strictly exceed $d$.
  2. Puncturing on an arbitrary $c$-subset can fail to decrease the dimension of the Hermitian radical by $c$ (for example, puncturing $[6, 2]_4$ on two dependent columns leaves a Hermitian self-orthogonal $[4, 2]_4$ code with $c' = 0 \neq 2$).
- **Counterexamples**: `erratum_3a_impure_code_distance` (`[7, 3]_4` code with dual distance $2$ stabilizing a `[[7, 1, 3]]_2` code) and `erratum_3a_arbitrary_puncture_fails` (`[6, 2]_4` code punctured on $\{0, 1\}$) in [ConstructionsErrata.lean](Papers/arxiv_2605_23119/ConstructionsErrata.lean).
- **Formalization**: `lemma_3_pure_qecc_of_hermitian_selfOrthogonal` proves $d(\mathcal{Q}) \ge d(\mathcal{C}^{\perp_h})$ in general with equality under purity, and `lemma_3_punctured_equiv_eaqecc` in [Constructions.lean](Papers/arxiv_2605_23119/Constructions.lean) punctures on a $c$-element subset of an information set of $\mathcal{C}$, guaranteeing $\dim R_h(\mathcal{C}') = u - c$ and $d_{ea} \ge d(\mathcal{C}^{\perp_h})$.

### 5. Section 4.3 (Theorem 4.1, Lines 505–540, and Corollary 4.4, Line 560)

- **Source statements**:
  1. Theorem 4.1 (line 506) writes $\mathcal{E} = (n, q^{2k}, d_2)_{q^2}$ (for a code of length $m$ in the resulting $[[n+m, k, d; c]]_q$ construction), and its first proof (lines 533–539) computes $k = (n + m) - \frac{1}{2}(2n + 2m - l - 2k) = \frac{l}{2} + k$ and $c = k$.
  2. Corollary 4.4 (line 560) writes $[[14, 2, 9; 6]] + [[10, 6, 3]]_3$, omitting the subscript $3$ on the first factor.
- **Discrepancies & Clarifications**:
  1. In line 506, the length of $\mathcal{E}$ is $m$ rather than $n$ (as reflected by the block matrix $(G' \mid E)$ and total length $n + m$). In the first proof of Theorem 4.1, $|\mathcal{M}^{\perp_t}| = q^{2(n+m) - l - 2k}$ yields $k = (n+m) - c - l$ with $c = n + m - l - k$, as noted at line 539 and in the second proof (lines 542–551).
  2. Regarding $\mathcal{C} \cap \mathcal{C}' = \{\mathbf{0}\}$: Theorem 4.1's stated cardinality hypothesis $|\mathcal{C} + \mathcal{C}'| = q^{l + 2k}$ together with $|\mathcal{C}| = q^l$ and $|\mathcal{C}'| = q^{2k}$ already implies $\mathcal{C} \cap \mathcal{C}' = \{\mathbf{0}\}$ (`Disjoint C C'`). If this size/disjointness hypothesis is omitted so that $\mathcal{C} \cap \mathcal{C}' \neq \{\mathbf{0}\}$, the rows of $(G \mid \mathbf{0})$ and $(G' \mid E)$ can combine to produce low-weight codewords in $\mathcal{M} \setminus R_a(\mathcal{M})$, violating $d \ge d_1 + d_2$.
  3. In Corollary 4.4, matching $c = 6$ with $[[10, 6, 3]]_3$ over $\mathbb{F}_3$ requires the first factor to be the ternary code $[[14, 2, 9; 6]]_3$.
- **Witnesses**: `erratum_3b_first_proof_dimension_bug` in [ConstructionsErrata.lean](Papers/arxiv_2605_23119/ConstructionsErrata.lean) witnesses the arithmetic error in the first proof of Theorem 4.1, and `erratum_3b_non_disjoint_sum_fails` illustrates why the size/disjointness hypothesis ($|\mathcal{C} + \mathcal{C}'| = q^{l + 2k}$, equivalently $\mathcal{C} \cap \mathcal{C}' = \{\mathbf{0}\}$) is necessary rather than refuting Theorem 4.1 as stated.
- **Formalization**: `theorem_6_combining_additive_codes` and `theorem_6_combining_additive_codes_eaqeccNe` in [Constructions.lean](Papers/arxiv_2605_23119/Constructions.lean) formalize Theorem 4.1 with `E` over an independent length-`m` index type `J₂`, explicitly assume the equivalent condition `Disjoint C C'`, and prove $c = n + m - l - k$ and $d_{ea} \ge d_1 + d_2$; `corollary_4_4_case4` in [ConcreteCor44.lean](Papers/arxiv_2605_23119/ConcreteCor44.lean) unconditionally constructs $[[14, 2, 9; 6]]_3 + [[10, 6, 3]]_3$.

### 6. Section 5 (Line 647 & Figure 1(d)): Ratio Regime and Small-$p_a$ Crossover

- **Source statement**: Line 647 discusses the channel-fidelity comparison in the regime $p_b < p_a$ ($p_b = \lambda p_a$ with $\lambda < 1$), while Figure 1(d) shows $p_b = 0.99 p_a$ crossing over near $p_a \approx 0.20$.
- **Note**: Whenever Bob's error-correction radius satisfies $t^b < t$ (as in Example 5.1, where $t^b = 1 < 3 = t$), for any fixed ratio $\lambda > 0$ the second-order term in $P(D^b)$ of order $p_b^{t^b + 1}$ dominates $p_a^{t+1}$ for sufficiently small $p_a > 0$, yielding $P(D) < P(C)$ at small $p_a$ before overtaking $P(C)$ at larger $p_a$ (`exists_small_pa_eaqeccNeChannelFidelity_lt`, `example_5_1_case_d_small_pa`, `example_5_1_case_d_large_pa` in [ChannelFidelity.lean](Papers/arxiv_2605_23119/ChannelFidelity.lean)).

## Source & Attribution

- **Title**: *Construction of EAQECCs with imperfect ebits*
- **Author(s)**: Guanmin Guo, Ruihu Li
- **Copyright**: Copyright © 2026 Guanmin Guo, Ruihu Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.23119 (`arXiv:2605.23119v1`); arXiv quant-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Notes

All definitions, lemmas, propositions, theorems, corollaries, remarks, explicit constructions, and numerical channel-fidelity evaluations in the compiled preprint (`arXiv:2605.23119v1`) are formalized in namespace `Papers.arxiv_2605_23119` on canonical finite-field, bilinear-form, coding-theoretic, and unitary qudit Pauli-group carriers, and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Sections 2–3 (Stabilizer & Combination Formalism)**: General prime-power `q = p^r` symplectic spaces `𝔽_q^{2n}`, Hermitian and trace-alternating additive/linear codes over `𝔽_{q²}`, the projective Pauli map `τ`, order-`p` Abelian Pauli lifts, central-product decompositions `𝒮 = 𝒮_I ⊔ 𝒮_E`, complex stabilizer eigenspaces with Knill–Laflamme error correction (Theorems 2.1–2.2), matching/faithful/properly matching subgroups in `ℰ_n * ℰ_m`, and the Pauli, symplectic, additive, and Hermitian linear combination theorems (Theorems 3.1–3.3 and Corollary 1).
- **Section 4 (Unconditional Concrete Constructions)**: Puncturing Hermitian self-orthogonal codes on subsets of an information set to obtain equivalent EAQECCs (Lemma 3), combining additive codes `(G | 0)` and `(G' | E)` into EAQECCs-Ne (Theorem 4.1), unconditional construction of all eleven binary and ternary `[[m, c, 3]]_q` receiver stabilizer codes with exact distance `stabilizerDistance = 3` (`[[5,1,3]]_2`, `[[8,2,3]]_2`, `[[8,3,3]]_2`, `[[10,4,3]]_2`, `[[11,5,3]]_2`, `[[12,6,3]]_2`, `[[14,8,3]]_2`, `[[16,10,3]]_2`, `[[6,2,3]]_3`, `[[8,4,3]]_3`, `[[10,6,3]]_3`), unconditional constructions of all four infinite binary families (`m ≥ 2`, `ConcreteProp42Part1.lean`) and all seven explicit binary codes of Proposition 4.2 (`ConcreteProp42.lean`), and unconditional constructions of all five ternary EAQECCs-Ne of Corollary 4.4 (`ConcreteCor44.lean`) via explicit `𝔽_9` twisted-pair Hermitian (`TernaryAlgebraicCodes.lean`) and `RS₁₀` (`TernaryRSConstructions.lean`) codes.
- **Section 5 (Channel Fidelity Analysis)**: Exact binomial tail probabilities `P(C)` and `P(D) = P(D^{ea}) · P(D^b)`, block-length monotonicity, pointwise and uniform degradation-ratio thresholds `λ = p_b / p_a` ensuring `P(D) > P(C)` when `n < N`, small-`p_a` crossover when `t^b < t`, and exact rational evaluations for Example 5.1 (`[[11, 1, 7; 2]]_3 + [[6, 2, 3]]_3` vs. `[[17, 1, 7]]_3`) across the four regimes of Figure 1.
- **Source Discrepancies**: Minor statement and proof discrepancies in the preprint are documented with compiling counterexamples on canonical carriers and sharp amended theorems in `## Formalization Notes`.

## Module Map

| Source Section | Lean Module | Main Declarations |
|:--- |:--- |:--- |
| Sections 2–3 (carriers) | [Defs.lean](Papers/arxiv_2605_23119/Defs.lean) | `SymplecticSpace`, `symplecticInner`, `symplecticDual`, `pauliTau`, `pauliWeight`, `pauliCentralizer`, `stabilizerDistance`, `eaStabilizerDistance`, `CombinedPauliGroup`, `IsMatchingSubgroup`, `IsFaithfulMatchingSubgroup`, `IsProperlyMatchingSubgroup`, `EAQECCNe` |
| Section 2.1 | [SymplecticCodes.lean](Papers/arxiv_2605_23119/SymplecticCodes.lean) | `exists_symplectic_decomp`, `exists_symplectic_basis_of_isSymplecticNonIsotropic`, `eaqeccEbits_eq`, `eaqeccLogicalDim_eq` |
| Section 2.2 (Lemma 1) | [QuadraticCodes.lean](Papers/arxiv_2605_23119/QuadraticCodes.lean) | `quadConj`, `hermitianInner`, `traceInner`, `traceAlternatingInner`, `additiveAltDual`, `exists_additiveAlt_decomp`, `hermitianDual`, `phiLinearEquiv`, `phi_symplectic_decomp`, `erratum_1_traceInner_not_isometry_odd` |
| Section 2.3 (Lemma 2, lines 275–319) | [PauliGroup.lean](Papers/arxiv_2605_23119/PauliGroup.lean) | `traceSymplecticInner`, `pauliTau_mul`, `pauliTau_eq_zero_iff_mem_center`, `commute_quditPauliGroup_iff`, `pauliLiftGroupElem`, `exists_abelian_pauli_lift`, `erratum_2a_strictPauli_no_lift_charTwo`, `erratum_2b_abelian_not_symplectic_isotropic` |
| Section 2.3 (Theorems 2.1–2.2, lines 320–344) | [StabilizerCodes.lean](Papers/arxiv_2605_23119/StabilizerCodes.lean) | `pauli_subgroup_decomp`, `stabilizerCodeSpace`, `finrank_stabilizerCodeSpace`, `knillLaflamme_stabilizerCodeSpace`, `logicalErrorWeights_nonempty_of_card_lt`, `theorem_1_stabilizer_code`, `theorem_2_eaqecc`, `theorem_2_puncturing_equiv`, `theorem_2_eaqecc_aliceDistance` |
| Section 2.3 (notes) | [StabilizerCounterexamples.lean](Papers/arxiv_2605_23119/StabilizerCounterexamples.lean) | `erratum_2c_normalizer_eq_top`, `erratum_2c_entanglement_subgroup_card_gt`, `erratum_2c_center_in_centralizer_diff` |
| Sections 3.1–3.2 (Theorems 3.1–3.3, Remark 1, Corollary 1) | [CombinationEAQECC.lean](Papers/arxiv_2605_23119/CombinationEAQECC.lean) | `isMatchingSubgroup_of_subspace`, `isProperlyMatchingSubgroup_of_subspace`, `theorem_3_combination_eaqeccNe`, `theorem_3_subspace_eaqeccNe`, `remark_1_case_1`, `remark_1_case_2`, `theorem_4_symplectic_eaqeccNe`, `theorem_5_additive_eaqeccNe`, `corollary_1_linear_eaqeccNe` |
| Sections 4.1, 4.3 (Lemma 3, Theorem 4.1) | [Constructions.lean](Papers/arxiv_2605_23119/Constructions.lean) | `lemma_3_pure_qecc_of_hermitian_selfOrthogonal`, `lemma_3_punctured_equiv_eaqecc`, `theorem_6_combining_additive_codes`, `theorem_6_combining_additive_codes_eaqeccNe` |
| Sections 4.1, 4.3 (notes) | [ConstructionsErrata.lean](Papers/arxiv_2605_23119/ConstructionsErrata.lean) | `erratum_3a_impure_code_distance`, `erratum_3a_arbitrary_puncture_fails`, `erratum_3b_first_proof_dimension_bug`, `erratum_3b_non_disjoint_sum_fails` |
| Sections 4.2–4.3 | [ConcreteBobCodes.lean](Papers/arxiv_2605_23119/ConcreteBobCodes.lean) | `exists_stabilizer_ge_three_of_parityCheck`, `exists_stabilizer_eq_three_of_parityCheck`, `exists_bob_5_1_3_binary`–`exists_bob_10_6_3_ternary`, `combine_with_bob_witness`, `combine_symplecticSubspace_with_bob` |
| Section 4.2 | [PairDoubledCodes.lean](Papers/arxiv_2605_23119/PairDoubledCodes.lean) | `pairDoubledIsotropic`, `pairDoubledVec`, `pairDoubledDual`, `pairDoubledCode`, `exists_pairDoubled_symplecticSubspace` |
| Section 4.2 (Proposition 4.2(1)) | [ConcreteProp42Part1.lean](Papers/arxiv_2605_23119/ConcreteProp42Part1.lean) | `proposition_4_2_part1_case1`–`4` |
| Section 4.2 (Proposition 4.2(2)) | [ConcreteProp42.lean](Papers/arxiv_2605_23119/ConcreteProp42.lean) | `proposition_4_2_part2_case1`–`7`, `exists_concrete_7_2_5_5_plus_11_5_3_binary` |
| Section 4.3 (Twisted-Pair) | [TernaryAlgebraicCodes.lean](Papers/arxiv_2605_23119/TernaryAlgebraicCodes.lean) | `GF9`, `exists_cor44_26_symplectic`, `exists_cor44_28_4_symplectic`, `exists_cor44_28_6_symplectic` |
| Section 4.3 (`RS₁₀`) | [TernaryRSConstructions.lean](Papers/arxiv_2605_23119/TernaryRSConstructions.lean) | `rs10_mds`, `rs10_gram`, `exists_cor44_11_data`, `exists_cor44_14_data` |
| Section 4.3 (Corollary 4.4) | [ConcreteCor44.lean](Papers/arxiv_2605_23119/ConcreteCor44.lean) | `corollary_4_4_case1`–`5` |
| Section 5 (Example 5.1) | [ChannelFidelity.lean](Papers/arxiv_2605_23119/ChannelFidelity.lean) | `correctableRadius`, `binomTailProb`, `stabilizerChannelFidelity`, `eaqeccNeChannelFidelity`, `binomTailProb_strictAnti_length`, `eaqeccNeChannelFidelity_gt_of_small_ratio`, `exists_ratio_threshold_eaqeccNeChannelFidelity_gt`, `exists_uniform_ratio_threshold_eaqeccNeChannelFidelity_gt`, `exists_small_pa_eaqeccNeChannelFidelity_lt`, `example_5_1_case_a`–`d_large_pa` |
