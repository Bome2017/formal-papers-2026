# Faster Matrix Product State Preparation by Exploiting Symmetry-Induced Block-Sparsity

Lean 4 (`v4.36.0`) formalization of the mathematical definitions, matrix decompositions, quantum circuit identities, and analytical Toffoli-cost bounds in Rupprecht & Wölk (`arXiv:2605.28489v1`).

## Source & Attribution

- **Title**: *Faster matrix product state preparation by exploiting symmetry-induced block-sparsity*
- **Author(s)**: Felix Rupprecht, Sabine Wölk
- **Copyright**: Copyright © 2026 Felix Rupprecht, Sabine Wölk (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.28489 (`arXiv:2605.28489v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all analytical mathematical claims in Sections 1–3 and Appendices A–B of `main.tex` (`arXiv:2605.28489v1`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s:

- **Section 1** (`main.tex:62-177`): Open-boundary matrix product states (MPS), bond-gauge invariance, right-canonical form and its equivalence with site-isometry orthonormality (Eq. (1)), unitary extension of site isometries, and correctness of sequential MPS preparation (Figure 1).
- **Section 2** (`main.tex:178-391`): `2 × 2` Givens / `R_y` / `R_z` gate algebra, Clements `l`-layer alternating synthesis (Eq. (2)), `2 × 2` phase-push identity (Eq. (3)), parallel `R_y R_z` layer decomposition for `U(l)` (Eq. (4)), real `R_y`-only synthesis for `O(l)`, cyclic-shift conjugation between even and odd layers, full-layer sign-flip commutation, and AM–GM optimal Toffoli counts establishing the `√2` real-unitary speedup.
- **Section 3** (`main.tex:392-584`): Additive local charge conservation (Eq. (5)), global symmetry eigenstates, block-sparsity and sector height-width inequalities, size-ordered block-diagonal factorization `[U' *] = W V Qᴴ` (Figure 3), aligned block-diagonal layer synthesis with depth `≤ l₁ + 1` (and exact `l₁` when all maximal blocks have even offset), control-qubit ceiling-logarithm bounds, permutation circuits up to signs (Figure 4), full-circuit sign-flip consolidation through `W V Qᴴ`, block-diagonal Toffoli cost comparison, and a concrete entangled 2-site fermionic `(N, 2 S_z)` spin-singlet MPS witness.
- **Appendix A** (`main.tex:649-663`): Multi-qubit and single-qubit measurement-based uncomputation in the Pauli-`X` basis.
- **Appendix B** (`main.tex:664-972`): General rank-deficient rectangular QR over `[RCLike 𝕜]`, block-isometry decomposition lemma (Eq. (6)), the 7-factor decomposition of four-block unitaries (Figure 5), CNOT circuit equivalence, and complex vs. real Toffoli cost comparison.

**Empirical benchmark scope**: Table 1 (`main.tex:515-568`) and Appendix C / Table 2 (`main.tex:973-1026`) report numerical DMRG (`block2`) and quantum-circuit resource-estimation (`Qualtran`) outputs for cytochrome P450 and iron-sulfur clusters. These empirical benchmark tables are not mathematical theorems and are outside the scope of the Lean formalization.

## Module Overview

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2605_28489` | Top-level umbrella re-exporting all seven submodules |
| `Papers.arxiv_2605_28489.Defs` | Shared structures and definitions (`MPS`, `IsRightCanonical`, `ChargeConservingSite`, `IsBlockSparse`, `givensMat`, `rotY`, `rotZ`, `alternatingLayer`, `blockDiagFromSizes`, analytical Toffoli cost formulas) |
| `Papers.arxiv_2605_28489.GivensGates` | `2 × 2` gate unitarity/orthogonality, zeroing lemmas, Eq. (3) phase/sign push identities, embedded two-level gates, Section 2 counterexample and repair |
| `Papers.arxiv_2605_28489.Clements` | Polymorphic `l`-layer Clements synthesis (Eq. (2)), complex `R_y R_z` decomposition (Eq. (4)), real `R_y`-only decomposition |
| `Papers.arxiv_2605_28489.UnitarySynthesis` | Cyclic shift layer conjugation, full-layer sign commutation, AM–GM Toffoli optima and `√2` speedup, Appendix A measurement-based uncomputation, Section 3 permutation circuit up to signs |
| `Papers.arxiv_2605_28489.BerryDecomposition` | Appendix B rectangular QR, Lemma (Eq. (6)), 7-factor four-block unitary decomposition (Figure 5), CNOT equivalence, Appendix B cost comparison, counterexamples and repairs |
| `Papers.arxiv_2605_28489.BlockSparseMPS` | Section 1 gauge invariance, Eq. (1) site isometry, sequential MPS preparation, Section 3 Eq. (5) charge conservation, global eigenstate, sector bounds, `[U' *] = W V Qᴴ` factorization |
| `Papers.arxiv_2605_28489.BlockSparseSynthesis` | Aligned block-diagonal layer synthesis (complex and real), control-qubit ceiling-log bounds, full-circuit `W V Qᴴ` sign consolidation, block-diagonal cost comparison, fermionic singlet MPS witness |

## Theorem Correspondence

All Lean declarations below live in `namespace Papers.arxiv_2605_28489`.

| Source Item (`main.tex`) | Lean Declaration(s) |
| :--- | :--- |
| Sec. 1 MPS definition & amplitudes (`main.tex:80-90`) | `MPS`, `mpsPrefixProd`, `mpsAmplitude` |
| Sec. 1 bond gauge invariance (`main.tex:91`) | `gaugeTransformMPS`, `mps_gauge_invariance` |
| Sec. 1 Eq. (1) right-canonical form & site isometry (`main.tex:92-97`) | `IsRightCanonicalAt`, `IsRightCanonical`, `siteIsometry`, `siteIsometry_hasOrthonormalCols_iff_rightCanonicalAt`, `siteIsometry_hasOrthonormalCols_of_rightCanonical` |
| Sec. 1 unitary extension & sequential MPS preparation, Fig. 1 (`main.tex:98-176`) | `exists_unitary_extension_fin`, `seqPrepState`, `sequential_mps_preparation_correct` |
| Sec. 2 Givens zeroing & right-mul discrepancy (`main.tex:182-196`) | `givensMat`, `givensMat_mem_unitaryGroup`, `givens_right_mul_zeroing_counterexample`, `exists_givens_conjTranspose_zero_snd`, `exists_givens_mulVec_zero_snd`, `exists_givens_conjTranspose_zero_fst` |
| Sec. 2 alternating layer format Eq. (2) (`main.tex:200-226`) | `alternatingLayer`, `givensLayerMat`, `ryRzLayerMat`, `ryLayerMatReal`, `unitary_clements_givens_decomp` |
| Sec. 2 `2 × 2` phase push Eq. (3) (`main.tex:233-250`) | `givensMat_mul_diagPhase_eq`, `givensMat_conjTranspose_mul_diagPhase`, `givensLayerMat_mul_diagPhase` |
| Sec. 2 `R_y R_z` layer decomposition Eq. (4) (`main.tex:251-257`) | `unitary_ry_rz_layer_decomp` |
| Sec. 2 real orthogonal `R_y`-only synthesis (`main.tex:323-325`) | `orthogonal_ry_layer_decomp` |
| Sec. 2 cyclic shift between even & odd layers (`main.tex:349-350`) | `cyclicDecPerm`, `cyclicShift_conj_even_layer_eq_odd_layer` |
| Sec. 2 sign-flip commutation through `R_y R_z` and `R_y` layers (`main.tex:370-375`) | `rotY_mul_diagSign`, `rotZ_mul_diagSign`, `rotYReal_mul_diagSign`, `ryRzLayerMat_mul_diagSign`, `ryLayerMatReal_mul_diagSign`, `ryRzLayerProd_comm_diagSign`, `ryLayerProdReal_comm_diagSign` |
| Sec. 2 Toffoli optima & `√2` real-unitary speedup (`main.tex:342-347, 380-391`) | `layerToffoliComplex_ge`, `layerToffoliComplex_min_attained`, `layerToffoliReal_ge`, `layerToffoliReal_min_attained`, `real_unitary_synthesis_speedup_sqrt_two`, `totalToffoliReal_le_complex` |
| Sec. 3 charge conservation Eq. (5) & site 1 (`main.tex:412-425`) | `ChargeConservingSite`, `charge_conserving_implies_eigenstate`, `charge_conserving_iff_eigenstate`, `charge_conserving_site_one_iff`, `mps_charge_conserving_global_eigenstate` |
| Sec. 3 block-sparsity & sector height-width bound (`main.tex:426-436`) | `IsBlockSparse`, `siteIsometry_isBlockSparse_of_chargeConserving`, `blockSparse_sector_height_ge_width` |
| Sec. 3 block-diagonal factorization `[U' *] = W V Qᴴ`, Fig. 3 (`main.tex:435-443`) | `contigEquiv`, `blockDiagFromSizes`, `blockSparse_isometry_blockDiag_factorization`, `blockSparse_isometry_blockDiag_factorization_complex`, `blockSparse_isometry_blockDiag_factorization_real` |
| Sec. 3 aligned block-diagonal layer synthesis (`main.tex:444-457`) | `blockDiag_aligned_layer_decomp_complex`, `blockDiag_aligned_layer_decomp_real` |
| Sec. 3 control-qubit ceiling-log bound & `C_V` comparison (`main.tex:462-467`) | `control_qubit_ceil_log_bound_int`, `control_qubit_ceil_log_bound_nat`, `blockDiagToffoliReal_le_complex` |
| Sec. 3 permutation circuit up to signs, Fig. 4 (`main.tex:470-482`) | `permutation_circuit_up_to_signs`, `permToffoliCost` |
| Sec. 3 full-circuit sign-flip consolidation (`main.tex:575-583`) | `permMatrix_mul_diagSign`, `diagSign_mul_permMatrix_conjTranspose`, `blockSparse_circuit_sign_commutation_complex`, `blockSparse_circuit_sign_commutation_real` |
| Sec. 1 & 3 joint non-vacuity witness (entangled fermionic `(N, 2 S_z)` singlet MPS) | `fermionic_charge_conserving_mps_witness` |
| App. A measurement-based uncomputation (`main.tex:649-663`) | `ketPlus`, `ketMinus`, `computational_basis_x_expansion_zero`, `computational_basis_x_expansion_one`, `xBasisVec`, `xBasisVec_orthonormal`, `measurement_based_uncomputation_multi_qubit`, `measurement_based_uncomputation_single_qubit` |
| App. B Lemma (Eq. (6)) & rank-deficient QR (`main.tex:670-728`) | `exists_qr_rect`, `berry_lemma_without_le_counterexample`, `berry_block_isometry_decomp`, `berry_block_isometry_decomp_complex`, `berry_block_isometry_decomp_real`, `qr_rank_deficient_not_diagonal_witness` |
| App. B 7-factor four-block unitary decomposition & Fig. 5 (`main.tex:729-971`) | `berry_fifth_factor_zero_block_not_unitary`, `berry_four_block_unitary_decomp`, `berry_four_block_unitary_decomp_complex`, `berry_four_block_unitary_decomp_real`, `berry_circuit_cnot_equivalence`, `berryToffoliReal_le_complex`, `berry_four_block_nonvacuity_witness` |

## Formalization Notes

During formalization of `arXiv:2605.28489v1`, three minor statement discrepancies in `main.tex` required explicit clarification or typographical repair. For each item, the formalization provides both a compiling counterexample theorem under standard Lean axioms and the sharp repaired statement used by all downstream proofs:

1. **Section 2 right-multiplication by `G(θ, φ)` (`main.tex:193`, `arXiv:2605.28489v1`)**:
   Line 193 states that for any `(a, b) ∈ ℂ²` one can choose `(θ, φ)` so that `[a, b] G(θ, φ) = [ã, 0]`, where `G(θ, φ) = [[e^{iφ} cos θ, -sin θ], [e^{iφ} sin θ, cos θ]]`. Because the second column `[-sin θ, cos θ]ᵀ` is real, `[1, i] G(θ, φ)` has second entry `-sin θ + i cos θ`, whose modulus is identically `1` for all `θ, φ ∈ ℝ`. This is proved in `Papers.arxiv_2605_28489.givens_right_mul_zeroing_counterexample`. Right-multiplying instead by `G(θ, φ)ᴴ` (equivalently `G(θ, φ)⁻¹`, matching the inverse Givens convention in Clements et al. (2016) and the subsequent elimination step at `main.tex:196`) zeroes either entry for arbitrary `(a, b) ∈ ℂ²`, proved in `Papers.arxiv_2605_28489.exists_givens_conjTranspose_zero_snd` and `Papers.arxiv_2605_28489.exists_givens_conjTranspose_zero_fst`.

2. **Appendix B Lemma missing `k ≤ m` hypothesis (`main.tex:670-706`, Eq. (6), `arXiv:2605.28489v1`)**:
   The Lemma at `main.tex:670-706` states that for arbitrary `A, B ∈ ℂ^{m × k}` satisfying `Aᴴ A + Bᴴ B = I_k`, there exist unitaries `U₁, U₂ ∈ U(m)`, `V ∈ U(k)`, and real diagonal matrices `D₁, D₂ ∈ ℝ^{m × k}` with `A = U₁ D₁ V` and `B = U₂ D₂ V`, without stating `k ≤ m` (which is stated afterwards at `main.tex:732`). When `k > m`, `D₁` and `D₂` cannot satisfy `D₁ᴴ D₁ + D₂ᴴ D₂ = I_k` for all such pairs: for `m = 1, k = 2` with `A = [[1, 0]]` and `B = [[0, 1]]`, `Aᴴ A + Bᴴ B = I₂`, yet `A = U₁ D₁ V` and `B = U₂ D₂ V` would force `A` and `B` to have collinear row spaces (impossible since `[1, 0]` and `[0, 1]` are orthogonal). This is proved in `Papers.arxiv_2605_28489.berry_lemma_without_le_counterexample`. Adding the intended hypothesis `hkm : k ≤ m` yields the full decomposition in `Papers.arxiv_2605_28489.berry_block_isometry_decomp` (`_complex`, `_real`). Consistent with the authors' own observation at `main.tex:726`—that Berry et al.'s QR step on `B Vᴴ` does not in general yield a diagonal `D₂` when `B` is rank-deficient, which the authors fix by using a polar decomposition—`Papers.arxiv_2605_28489.qr_rank_deficient_not_diagonal_witness` formally witnesses this non-diagonality of rank-deficient QR, and the formal proof of `berry_four_block_unitary_decomp` uses general upper-triangular rectangular QR (`exists_qr_rect`).

3. **Appendix B 7-factor decomposition fifth factor `(4, 4)` block (`main.tex:883`, `arXiv:2605.28489v1`)**:
   In the displayed 7-factor matrix product at `main.tex:883`, the `(4, 4)` block of the fifth factor `diag(I, W₁, W₁, 0)` is printed as `0` instead of `I`. With a `0` block, that factor has zero columns and is not unitary for any `m ≥ 1`, as proved in `Papers.arxiv_2605_28489.berry_fifth_factor_zero_block_not_unitary`. Replacing that typographical `0` with `I` makes the fifth factor unitary (`diag(I, W₁, W₁, I)`), matches the CNOT circuit representation in Figure 5 (`main.tex:907-957`, formalized in `berry_circuit_cnot_equivalence`), and completes the exact 7-factor decomposition in `Papers.arxiv_2605_28489.berry_four_block_unitary_decomp` (`_complex`, `_real`).

## Upstream Libraries Reused

- **`Mathlib`**: `Matrix.unitaryGroup`, `Matrix.orthogonalGroup`, `Matrix.IsHermitian.spectral_theorem` / `eigenvectorUnitary` / `eigenvalues`, `Submodule.starProjection`, `Matrix.blockDiagonal'`, `Matrix.reindex`, `Equiv.Perm.permMatrix`, `Real.logb`, `Real.sqrt`, `Real.sin`/`Real.cos`, `Complex.exp`.
- **`TauCeti`**: `TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Basic` (`Matrix.permMatrix_mem_unitary`).
- **`CslibFrontier`**: `CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup` (`mem_unitaryGroup_iff_forall_norm_toEuclideanCLM`).
