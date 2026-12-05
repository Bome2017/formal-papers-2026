# Secure and Parallel Determinant Computation for Large-Scale Matrices in Edge Environments

Lean 4 (`v4.36.0`) formalization of Prajwal Panth, *Secure and Parallel Determinant Computation for Large-Scale Matrices in Edge Environments* (`arXiv:2605.22039`).

## Source & Attribution

- **Title**: *Secure and Parallel Determinant Computation for Large-Scale Matrices in Edge Environments*
- **Author(s)**: Prajwal Panth
- **Copyright**: Copyright © 2026 Prajwal Panth (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.22039 (`arXiv:2605.22039`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

All definitions, theorems, repairs, non-vacuity witnesses, and counterexample refutations live under `namespace Papers.arxiv_2605_22039` and are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

The formalization covers every mathematical claim in Sections 2–5 of `main.tex` (`arXiv:2605.22039`), including:

- **Sound core theorems** proved verbatim (and generalized to arbitrary commutative rings / fields where natural): the Panth Rotation Theorem (PRT), determinant-preserving matrix augmentation and minimal server-aligned padding, LU determinant identities, EWD/EWM determinant scaling, completeness of authentication checks `Q₁`, `Q₂`, and `Q₃`, and algebraic output non-identifiability on nonsingular matrices (`n ≥ 2`).
- **Repaired protocol components** (paired with compiling counterexamples to the literal source formulas): the dimension-dependent PRT sign factor in `Decipher` (`(-1)^(k * ⌊n/2⌋)`), the repaired `N`-server parallel block LU decomposition (achieving exact `L * U = X` with zero algebraic discrepancy for all `N, b`), a two-vector bilinear scalar authentication check `authQ2Bilin`, and end-to-end SPDC integrity (`spdc_end_to_end_ewd`, `spdc_end_to_end_ewm`) with an unconditional non-degenerate concrete witness (`spdc_end_to_end_nonvacuity`).
- **Formally refuted source claims**: compiling counterexamples under standard Lean axioms for the literal `(-1)^Rotate(ψ)` decipher sign factor, literal Parallel LU Algorithms 1–3, single-vector `Q₂` soundness, the `x_{ii} = L_{ii} U_{ii}` proof step in Section 5.3.2, and deterministic `Q₃` soundness (irreparably false for every `n ≥ 2`).

Sections 6–8 (`main.tex:1214-1411`) consist of comparative operation-count tables, protocol-characteristic tables, deployment comparisons, and future-work discussion without additional mathematical theorems.

## Summary of Refuted Claims

The following compiled mathematical claims in `main.tex` (`arXiv:2605.22039`) are false as stated and are formally refuted under standard Lean axioms (with no conditional wrappers around any refuted claim):

- **Section 5.3.2 — Proof of Correctness for `Q₃` (`main.tex:1196`, `arXiv:2605.22039`)**: Claimed that `Q₃ = 0` guarantees a correct LU decomposition (`L * U = X`). Irreparably refuted for every matrix dimension `n ≥ 2` on nonsingular matrices by `Papers.arxiv_2605_22039.refute_authQ3_soundness` and `Papers.arxiv_2605_22039.authQ3_forged_diag_eq_zero`.
- **Section 5.3.2 — Diagonal identity `x_{ii} = L_{ii} U_{ii}` (`main.tex:1165, 1194`, `arXiv:2605.22039`)**: Claimed that `x_{ii} = L_{ii} U_{ii}` and `∑ i, |L_{ii} U_{ii} - x_{ii}| = 0` for a valid LU decomposition. Refuted on a nonsingular `2 × 2` LU decomposition by `Papers.arxiv_2605_22039.refute_paper_diag_eq_mul_diag`.
- **Section 5.3.1 — Proof of Correctness for `Q₂` (`main.tex:1155`, `arXiv:2605.22039`)**: Claimed that `Q₂ = 0` confirms correctness of the LU decomposition. Refuted by `Papers.arxiv_2605_22039.refute_authQ2_soundness` and characterized exactly by `Papers.arxiv_2605_22039.forall_authQ2_eq_zero_iff` (repaired via two independent vectors in `Papers.arxiv_2605_22039.forall_authQ2Bilin_eq_zero_iff`).
- **Sections 4.6.2, 5.1.2, 5.2 — Literal PRT sign factor (`main.tex:1012, 1017, 1058, 1062, 1103, 1115, 1119`, `arXiv:2605.22039`)**: Claimed `det(M_R) = det(M) * (-1)^Rotate(ψ)` and decipher sign `(-1)^Rotate(ψ)`. Refuted on `n = 4` by `Papers.arxiv_2605_22039.refute_paper_prt_sign_formula`, `Papers.arxiv_2605_22039.refute_paperDecipherEWD`, and `Papers.arxiv_2605_22039.refute_paperDecipherEWM`, and repaired for all `n` in `Papers.arxiv_2605_22039.decipherEWD_cipherEWD` and `Papers.arxiv_2605_22039.decipherEWM_cipherEWM`.
- **Section 4.4.2 — Literal Parallel LU Algorithms 1–3 (`main.tex:739, 792, 799, 814, 861, 872, 876, 894`, `arXiv:2605.22039`)**: Refuted on nonsingular `6 × 6` and `8 × 8` block matrices (`b = 2 > 1`) by `Papers.arxiv_2605_22039.refute_literal_alg1_3server`, `Papers.arxiv_2605_22039.refute_literal_alg2_4server`, and `Papers.arxiv_2605_22039.refute_literal_alg3_step8_index`, and repaired for arbitrary `N, b` in `Papers.arxiv_2605_22039.IsParallelBlockLU.mul_eq` and `Papers.arxiv_2605_22039.IsParallelBlockLU.det_eq_prod_diag`.

Downstream results not formalized (depend on refuted Section 5.3.2 `Q₃` soundness claim): none (honest-server end-to-end SPDC integrity does not require malicious-server soundness of `Q₃`).

## Formalization Notes

1. **Dimension-dependent sign factor in `Decipher` and Section 5.1–5.2 (`main.tex:1012, 1017, 1058, 1062, 1103, 1115, 1119`, `arXiv:2605.22039`)**:
   Section 2.1 (`main.tex:264-277, 334, 351, 361`) correctly proves that rotating an `n × n` matrix by `90°` or `270°` multiplies its determinant by `(-1)^(⌊n/2⌋)`, which equals `+1` when `n ≡ 0, 1 (mod 4)` and `-1` when `n ≡ 2, 3 (mod 4)`. However, the later formulas in `Decipher` and Sections 5.1.2 and 5.2 write `(-1)^Rotate(ψ)` with `Rotate(ψ) ∈ {1, 2, 3}`, omitting the `⌊n/2⌋` factor in the exponent. Consequently, the literal formulas return `-det M` instead of `det M` whenever `n ≡ 0, 1 (mod 4)`, `Rotate(ψ) ∈ {1, 3}`, and `det M ≠ 0` (witnessed on `n = 4` by `refute_paper_prt_sign_formula`, `refute_paperDecipherEWD`, and `refute_paperDecipherEWM`, and characterized exactly by `paperDecipherEWD_eq_det_iff` and `paperDecipherEWM_eq_det_iff`). Replacing `(-1)^k` with `(-1)^(k * (n / 2))` restores exact determinant recovery for all `n` and `k` (`decipherEWD_cipherEWD`, `decipherEWM_cipherEWM`).

2. **Inverse-multiplication order and index mismatch in Parallel LU Algorithms 1–3 (`main.tex:739, 792, 799, 814, 861, 872, 876, 894`, `arXiv:2605.22039`)**:
   In block LU factorization `X = L U`, solving `L_{ii} U_{ij} = X_{ij} - ∑_{k<i} L_{ik} U_{kj}` requires multiplying on the left by `L_{ii}⁻¹`, solving `L_{ik} U_{kk} = X_{ik} - ∑_{m<k} L_{im} U_{mk}` requires multiplying on the right by `U_{kk}⁻¹`, and updating the diagonal block requires `X_{ii} - ∑_{k<i} L_{ik} U_{ki}` (as written in Section 5.1.1, `main.tex:1038`). In Section 4.4.2, several steps swap the multiplication side (`main.tex:739, 792, 799, 814, 861, 872, 894`) and Algorithm 3 Step 8 (`main.tex:876`) writes `L_{ik} U_{ik}` instead of `L_{ik} U_{ki}`. Because block matrices of size `b ≥ 2` do not commute in general (and `U_{ik} = 0` for `k < i`), these literal formulas alter both `L * U` and `det (L * U)` (`refute_literal_alg1_3server`, `refute_literal_alg2_4server`, `refute_literal_alg3_step8_index`). With the three algebraic equations aligned (`IsParallelBlockLU`), block LU reconstruction `assembleBlocks L * assembleBlocks U = assembleBlocks X` and determinant evaluation hold identically over any commutative ring for all `N` and `b` (`IsParallelBlockLU.mul_eq`, `IsParallelBlockLU.det_eq_prod_diag`, `exists_parallelBlockLU_of_leading_minors`), eliminating the algebraic discrepancy attributed to multi-server design in `main.tex:946, 992, 1199`.

3. **Authentication checks `Q₂` and `Q₃` (`main.tex:978-990, 1138-1197`, `arXiv:2605.22039`)**:
   - In Section 5.3.1, the definition `Q₂ = (Lᵀ r)ᵀ (U r) - (rᵀ X) r` (`main.tex:978, 1141`) equals the quadratic form `rᵀ (L U - X) r` (`authQ2_eq_quadratic`; the intermediate line `main.tex:1145` omits the transpose on `L`). While completeness (`L * U = X → Q₂ = 0`) and its contrapositive hold (`authQ2_eq_zero_of_mul_eq`, `mul_ne_of_authQ2_ne_zero`), `Q₂(r)` vanishes for **all** `r ∈ ℝⁿ` whenever `L * U - X` is nonzero and skew-symmetric (`forall_authQ2_eq_zero_iff`, `refute_authQ2_soundness`). Using two independent vectors `(r₁, r₂)` in `authQ2Bilin` achieves exact universal soundness (`forall_authQ2Bilin_eq_zero_iff`).
   - In Section 5.3.2, `main.tex:986, 1160` defines `Q₃` via the inner sum `∑_{j ≤ i} L_{ij} U_{ji}`, which equals `(L U)_{ii} = X_{ii}` for any valid triangular LU factorization (`diag_mul_eq_sum_Iic_of_lu`, yielding completeness `authQ3Sum_eq_zero_of_lu` and `authQ3Abs_eq_zero_of_lu`). The proof at `main.tex:1165, 1194` instead writes `x_{ii} = L_{ii} U_{ii}` and reduces `Q₃` to `∑ i, |L_{ii} U_{ii} - x_{ii}|`, which fails on non-diagonal LU factorizations (`refute_paper_diag_eq_mul_diag`). Moreover, because all variants of `Q₃` depend exclusively on the diagonal entries of `X`, the forged pair `(L, U) = (I_n, diag(X_{11}, …, X_{nn}))` achieves `Q₃ = 0` identically for every matrix `X` (`authQ3_forged_diag_eq_zero`), refuting `main.tex:1196` for every `n ≥ 2` (`refute_authQ3_soundness`).

4. **Algebraic output privacy vs. structural invariants of CED (`main.tex:486-490, 1071-1134`, `arXiv:2605.22039`)**:
   On nonsingular matrices (`n ≥ 2`), CED satisfies an exact algebraic output non-identifiability property: for every nonsingular ciphertext `X`, rotation `k`, and nonzero target determinant `d ≠ 0`, there exist a valid blinding vector `v` and plaintext matrix `M` encrypting to `X` with `det M = d` (`exists_plaintext_of_det_ne_zero_ewd`, `exists_plaintext_of_det_ne_zero_ewm`). At the same time, CED preserves singularity (`det X = 0 ↔ det M = 0`, `det_cipherEWD_eq_zero_iff` / `det_cipherEWM_eq_zero_iff`), exact zero-entry count (`card_zero_entries_cipherEWD` / `card_zero_entries_cipherEWM`), and intra-row entry ratios under EWO (`ewdMatrix_row_ratio_eq` / `ewmMatrix_row_ratio_eq`), showing that unconditional indistinguishability from random matrices and determinant-hiding on singular matrices do not hold as stated in `main.tex:486-490, 1072, 1129-1132`.

5. **Minor typographical note in Example 1 (`main.tex:649`, `arXiv:2605.22039`)**:
   For `N = 3` and `n = 4`, Example 1 derives `p = 2` and an augmented `6 × 6` matrix partitioned into `9` submatrices of size `2 × 2`, writing `(3/2) × (3/2) = 2 × 2` in prose where the ratio is `(4 + 2)/3 = 2` (`example_three_server_four_by_four`).

## Module Map & Source Correspondence

| Module | Source section (`main.tex`) | Key declarations |
| :--- | :--- | :--- |
| `Papers.arxiv_2605_22039.Rotation` | §2.1 PRT (`260–381`) | `rotate90`, `rotate180`, `rotate270`, `rotate360`, `rotateQuarter`, `det_rotate90`, `det_rotate180`, `det_rotate270`, `det_rotate360`, `det_rotateQuarter`, `panth_rotation_theorem`, `abs_det_rotateQuarter`, `rotate_four_by_four_illustration` |
| `Papers.arxiv_2605_22039.Augmentation` | §2.2 & §4.4.1 (`383–411, 631–662`) | `augmentLower`, `augmentUpper`, `augmentLowerBlock`, `augmentUpperBlock`, `det_augmentLower`, `det_augmentUpper`, `det_augmentLowerBlock`, `det_augmentUpperBlock`, `minPadding`, `paddedBlockSize`, `dvd_add_minPadding`, `one_lt_paddedBlockSize`, `minPadding_le`, `minPadding_eq_zero_iff`, `example_three_server_four_by_four`, `example_two_server_six_by_six` |
| `Papers.arxiv_2605_22039.Obfuscation` | §4.1–§4.3, §4.6.2, §5.1.2, §5.2 (`531–622, 1008–1020, 1053–1134`) | `matrixMean`, `matrixMax`, `IsBlindingVector`, `exists_isBlindingVector`, `ewdMatrix`, `ewmMatrix`, `rotationDegree`, `cipherEWD`, `cipherEWM`, `decipherEWD_cipherEWD`, `decipherEWM_cipherEWM`, `paperDecipherEWD_eq_det_iff`, `paperDecipherEWM_eq_det_iff`, `refute_paper_prt_sign_formula`, `refute_paperDecipherEWD`, `refute_paperDecipherEWM`, `exists_plaintext_of_det_ne_zero_ewd`, `exists_plaintext_of_det_ne_zero_ewm`, `det_cipherEWD_eq_zero_iff`, `card_zero_entries_cipherEWD`, `ewdMatrix_row_ratio_eq` |
| `Papers.arxiv_2605_22039.ParallelLU` | §2.3, §4.4.2, §4.6.1, §5.1.1 (`413–415, 707–937, 1002–1006, 1034–1052`) | `det_eq_prod_diag_of_lu`, `assembleBlocks`, `splitBlocks`, `IsParallelBlockLU`, `isParallelBlockLU_of_inv_formulas`, `IsParallelBlockLU.mul_eq`, `IsParallelBlockLU.isGeneralBlockLU`, `IsParallelBlockLU.det_eq_prod_diag`, `IsParallelBlockLU.det_eq_prod_block_det`, `exists_parallelBlockLU_of_leading_minors`, `parallelBlockLU_nonvacuity`, `refute_literal_alg1_3server`, `refute_literal_alg2_4server`, `refute_literal_alg3_step8_index` |
| `Papers.arxiv_2605_22039.Authentication` | §4.5 & §5.3 (`945–997, 1135–1206`) | `authQ1`, `authQ2`, `authQ2Bilin`, `authQ3Sum`, `authQ3Abs`, `paperQ3DiagOnly`, `forall_authQ1_eq_zero_iff`, `authQ2_eq_quadratic`, `authQ2_eq_zero_of_mul_eq`, `forall_authQ2_eq_zero_iff`, `refute_authQ2_soundness`, `forall_authQ2Bilin_eq_zero_iff`, `diag_mul_eq_sum_Iic_of_lu`, `authQ3Sum_eq_zero_of_lu`, `authQ3Abs_eq_zero_of_lu`, `refute_paper_diag_eq_mul_diag`, `authQ3_forged_diag_eq_zero`, `refute_authQ3_soundness`, `authenticatePasses_of_lu` |
| `Papers.arxiv_2605_22039.Protocol` | §3.1, §4, §5.1 (`439–473, 526–1067`) | `partitionAugmented`, `det_assembleBlocks_partitionAugmented`, `spdc_end_to_end_ewd`, `spdc_end_to_end_ewm`, `spdc_end_to_end_nonvacuity` |

## Upstream Dependencies Reused

- `Mathlib.LinearAlgebra.Matrix.Determinant.Basic` (`Matrix.det`, `Matrix.det_permute'`, `Matrix.det_transpose`, `Matrix.det_fromBlocks_zero₁₂`, `Matrix.det_fromBlocks_zero₂₁`, `Matrix.det_diagonal`, `Matrix.det_mul`)
- `Mathlib.LinearAlgebra.Matrix.Block` (`Matrix.IsLowerTriangular`, `Matrix.IsUpperTriangular`, `Matrix.BlockTriangular`, `Matrix.det_of_isLowerTriangular`, `Matrix.det_of_isUpperTriangular`)
- `TauCeti.GroupTheory.Perm.Inversion` (`Fin.sign_revPerm`)
- `TauCeti.LinearAlgebra.Matrix.LDU` (`Matrix.exists_blockLDU`)
- `TauCeti.LinearAlgebra.Matrix.Triangular` (`Matrix.mul_apply_eq_sum_Iic_of_isLowerTriangular_of_isUpperTriangular`)
- `PaperLib.LinearAlgebra.Matrix.BlockPLU.Basic` (`Matrix.IsGeneralBlockLU`)
