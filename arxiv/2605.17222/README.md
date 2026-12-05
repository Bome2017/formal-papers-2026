# Formalization of arXiv:2605.17222

Lean 4 (`v4.36.0`) formalization of the mathematical algorithms, algebraic correctness theorems,
operation-count analyses, parameter-optimality trade-offs, memory-optimized datapath properties,
and conflict-free bit-reversed NTT permutation proof from *Triple-Hoisted Baby-Step Giant-Step
Linear Transformation over CKKS Homomorphic Encryption and Hardware Accelerator* (`arXiv:2605.17222`),
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Triple-Hoisted Baby-Step Giant-Step Linear Transformation over CKKS Homomorphic Encryption and Hardware Accelerator*
- **Author(s)**: Sajjad Akherati, Xinmiao Zhang
- **Copyright**: Copyright © 2026 Sajjad Akherati, Xinmiao Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.17222 (`arXiv:2605.17222`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

All mathematical definitions, algebraic identities, algorithm correctness proofs, complexity counts,
AM-GM trade-off bounds, datapath memory theorems, and the Section V conflict-free permutation
theorem in `main.tex` (Sections II–V) are formalized in
`namespace Papers.arxiv_2605_17222` using Mathlib's canonical quotient-ring (`AdjoinRoot`),
modular-arithmetic (`ZMod`), matrix (`Matrix`), and real-inequality (`Real.geom_mean_le_arith_mean3_weighted`)
libraries. Section VI's empirical Xilinx Virtex UltraScale+ FPGA synthesis measurements
(LUT/FF/BRAM/URAM/DSP utilization, clock frequency, and simulated cycle latencies in Table VI)
and unprovided circuit schematic figures (such as the gate-level multiplexer diagram in Fig. 6,
whose PDF is absent from the staged TeX source) are empirical/hardware-implementation artifacts
outside mathematical theorem-proving scope; for the PE unit (Section V, lines 586–587), the exact
algebraic input–output semantics of all six operating modes and NTT/INTT butterfly invertibility
are formalized.

## Module Structure

- **`Papers/arxiv_2605_17222.lean`**: Root umbrella re-exporting all five modules.
- **`Papers/arxiv_2605_17222/RNSCKKS.lean`** (Section II-A):
  - Canonical negacyclic quotient ring `NegacyclicRing N R := AdjoinRoot (X ^ N + 1)` and RNS
    Chinese Remainder Theorem ring isomorphisms `RNSBasis.rnsEquiv` and `RNSBasis.polyRNSEquiv`
    (`main.tex:119`).
  - Exact RNS rescaling `rescaleRNS` and integer-quotient identity `rescaleRNS_eq_div`
    (Eq. (1), `main.tex:127`).
  - Galois rotation automorphisms `negacyclicAuto`, `rotAuto` with group law `rotAuto_apply_comp`,
    inverse `rotAuto_symm`, and exact multiplicative order `orderOf_five_zmod_two_mul_pow`
    (`orderOf (5 : ZMod (2 * 2^e)) = 2^(e - 1)` for `e ≥ 2`; Eq. (2), `main.tex:131–135`).
  - Basis conversion `RNSBasis.bconv`, CRT congruence `RNSBasis.bconvLift_cast_eq`, overflow bound
    `RNSBasis.bconvLift_lt` (Eq. (3), `main.tex:151`), `modDownScalar`, `modDownPoly`, exact
    cancellation `modDownScalar_mul_P` / `modDownPoly_eq_of_proj` (Eq. (4), `main.tex:155`),
    and the hoisting commutation theorem `hoisting_commute` / `hoistedKeySwitch_decrypt`
    (`main.tex:153, 210`).
- **`Papers/arxiv_2605_17222/BSGS.lean`** (Sections II-B & III):
  - Slot-level diagonal linear transformation `diagLT_eq_mulVec` (`main.tex:202`), two-layer BSGS
    equivalence `bsgsLT_eq_mulVec` (`eq:bsgs`, `main.tex:206`), and proposed three-layer TH-BSGS
    equivalence `thBsgsLT_eq_mulVec` / `thBsgsLT_eq_bsgsLT` (`eq:bsgs new`, `main.tex:222–225`).
  - Ciphertext-level execution of Algorithm 1 (`CKKSLTRingCtx.dhBsgsEval`, `main.tex:161–199`) and
    Algorithm 2 (`CKKSLTRingCtx.thBsgsEval`, `main.tex:230–273`) over `ℛ_Q` / `ℛ_{PQ}`, exact
    delayed-`ModDown` error propagation `CKKSLTRingCtx.thPhase3_decrypt_with_error`, exact noiseless
    decryption correctness `CKKSLTRingCtx.dhBsgs_noiseless_correct`,
    `CKKSLTRingCtx.thBsgs_noiseless_correct`, and `CKKSLTRingCtx.thBsgs_eq_dhBsgs_noiseless`.
  - Unconditional non-degenerate joint-hypothesis witness `thBsgs_joint_nonvacuity` instantiated
    on `N = 16`, `g = 5`, `n = 8 = 2 * 2 * 2`, `Q = 17 * 97`, `P = 113`, `β = 2`.
- **`Papers/arxiv_2605_17222/Complexity.lean`** (Section III, Table I, Tables IV–V):
  - Exact operation counts (`diag*`, `bsgs*`, `dhBsgs*`, `thBsgs*`) and closed forms
    `bsgsRotationCount_eq`, `dhBsgsDecompCount_eq`, `dhBsgsModDownCount_eq`,
    `thBsgsDecompCount_eq`, `thBsgsModDownCount_eq`, `thBsgsSwkCount_eq`,
    `thBsgsInnerProdCount_eq`.
  - AM-GM parameter-optimality theorems `bsgs_amgm_bound`, `bsgs_amgm_eq_iff` (`main.tex:208`),
    `thBsgs_amgm_bound`, `thBsgs_amgm_eq_iff`, `thBsgs_fixed_middle_amgm` (`main.tex:360`),
    strict switching-key reduction `thBsgs_fewer_swk_than_bsgs` for all cubic dimensions `n = k^3`
    (`k ≥ 3`), and parameter verifications `setA_params_valid`, `setB_params_valid`,
    `setC_params_valid` (`main.tex:684–688, 727–731`).
- **`Papers/arxiv_2605_17222/Datapath.lean`** (Section IV, Tables II–III):
  - Six-phase partitioned execution `sixPhaseEval` and exact functional equivalence
    `sixPhase_eq_thBsgs` (`main.tex:366–547`).
  - Phase 1 and Phase 3 ceiling-division round coverage (`phase1Rounds_covers`,
    `phase3Rounds_covers`, `main.tex:380, 420`).
  - Table III off-chip and peak on-chip memory formulas, optimal single-pass switching-key and
    LT-matrix reuse theorems (`total_swk_offchip_reads`, `total_lt_matrix_offchip_reads`),
    off-chip memory antitonicity (`phase2_offchip_antitone_m2`, `phase3_offchip_antitone_m3`,
    `phase4_offchip_antitone_m5`, `phase5_offchip_antitone_m6`), and on-chip monotonicity
    (`phase4_onchip_mono_m5`).
- **`Papers/arxiv_2605_17222/Permutation.lean`** (Section V):
  - `k`-bit reversal `bitrev` (`bitrev_example_1_3`, `bitrev_testBit`, `bitrev_involutive`,
    `bitrev_split`, `bitrevPerm`).
  - Negacyclic NTT evaluation `negacyclicNTT`, NTT-domain index permutation `autoIdx` /
    `autoIdxPerm` (Eq. (5), `main.tex:633`), and exact correspondence theorem `ntt_negacyclicAuto`.
  - Bit-reversed multi-bank decomposition `bitrev_addr_decomp` (`main.tex:639`), Eq. (6) line 1
    `eq_perm2_line1` (`main.tex:646`), carry-repaired Eq. (6) `eq_perm2_repaired`, the Section V
    contradiction proof `permV_injective` (`main.tex:653–658`), destination decomposition
    `dest_addr_decomp` (`main.tex:662`), and main conflict-free routing theorem
    `destBankPerm` / `bank_conflict_free` (`main.tex:665–667`).
  - Six-mode PE algebraic semantics `peEval`, NTT/INTT butterfly invertibility
    `pe_intt_ntt_inverse`, and rescaling realization `pe_cwpaCm_eq_rescaleRNS` (`main.tex:586–587`).

## Formalization Notes

During formalization of `main.tex` (`arXiv:2605.17222`), several
local notational and formula discrepancies in the compiled preprint were identified, documented
with compiling counterexamples under standard Lean axioms, and repaired so that all downstream
results hold as intended:

1. **Galois rotation exponent modulus (`main.tex:133`, `main.tex:635`)**:
   Eq. (2) writes `x^(g^r mod N) mod (x^N + 1)` and line 635 writes `g_r = g^r mod N`, although
   line 131 specifies that `g` has order `N / 2` modulo `2N` and Eq. (5) reduces modulo `2N`.
   Because `x^N = -1` in `ℛ_Q`, powers of `x` are periodic modulo `2N` rather than `N`. Theorem
   `Papers.arxiv_2605_17222.rotAuto_mod_N_counterexample` proves that at `N = 8`, `g = 5`,
   `Q = 17`, the literal `g^r mod N` map violates `φ_1 ∘ φ_1 = φ_2` (`-x ≠ x`). The
   formalization defines `rotAuto` using `g^r mod 2N`, recovering `rotAuto_apply_comp` and exact
   order `N / 2` for `g = 5` (`orderOf_five_zmod_two_mul_pow`).
2. **Inclusive summation upper bounds (`main.tex:202`, `main.tex:255`, `main.tex:257`)**:
   Line 202 writes `∑_{i=0}^n Rot(ct, i) · f_i` (despite indexing `f_i` over `0 ≤ i < n`), and
   Algorithm 2 lines 255 and 257 write `∑_{i=0}^{n'₁ n'₂}` (extending one index past `n'₁ n'₂ - 1`).
   Theorems `Papers.arxiv_2605_17222.diagLT_upper_bound_counterexample` and
   `Papers.arxiv_2605_17222.thBsgs_alg2_upper_bound_counterexample` witness the extra summand;
   the formalization uses the half-open ranges `Finset.range n` and `Finset.range (n'₁ * n'₂)`.
   Similarly, Algorithm 1 line 173 starts its key-switching loop at `i = 0`, whereas line 210
   counts `n₁ + n₂ - 2` switching keys (`1 ≤ i < n₁`, `1 ≤ j < n₂`, matching Algorithm 2);
   `CKKSLTRingCtx.dhBabyStep` preserves `(a_0, b_0)` at `i = 0`.
3. **Table I TH-BSGS complexity entries (`main.tex:336`, `main.tex:338`, `main.tex:341`)**:
   - Table I lists `n'₁ + n'₃` Decompose operations and `n'₁ + n'₃ + 1` ModDown operations,
     whereas Algorithm 2 and the prose directly below Table I (`main.tex:351`) give `n'₁ + n'₃ - 1`
     Decompose and `n'₁ + n'₃` ModDown operations (`thBsgs_table1_decomp_discrepancy`,
     `thBsgs_table1_modDown_discrepancy`).
   - Table I lists `2β(n'₁ + n'₂ + n'₃ - 3)(L + 1 + α) + 2n(L + 1 + α)` coefficient-wise
     polynomial multiplications for TH-BSGS, using the distinct switching-key count rather than the
     `(n'₁ - 1) + n'₁(n'₂ - 1) + (n'₃ - 1) = n'₁ n'₂ + n'₃ - 2` key-switching inner products
     executed in Algorithm 2 (lines 242–262). Theorems
     `Papers.arxiv_2605_17222.thBsgs_table1_cwpm_discrepancy` and
     `Papers.arxiv_2605_17222.thBsgs_table1_cwpm_counterexample_setC` quantify the exact
     difference `2β(n'₁ - 1)(n'₂ - 1)(L + 1 + α)`.
4. **Section IV Phase 1 & Table III Phase 2 parameter typos (`main.tex:380`, `main.tex:420`, `main.tex:454`)**:
   Line 380 writes `n_1` in place of `n'_1`; line 420 refers to Lines 6–7 where Phase 3 executes
   Lines 8–11; and Table III line 454 writes `((n'_1 - 1)/m_1)(L + 1 + α)` in the Phase 2
   `(I)NTT` column where `m_2` is the Phase 2 parallelism (`phase2_table3_m1_m2_counterexample`
   verifies `90 ≠ 360` on Set-B).
5. **Eq. (6) line 2 carry omission and middle-field modulus (`main.tex:647`)**:
   In Eq. (6) (`main.tex:647`), `[g_r i_f + t_f]_{dp}(N/dp) + [g_r j_f + u_f]_{N/dp} dp + v_f`
   reduces the middle field modulo `N / dp` instead of `N / dp^2` and omits the carry
   `⌊(g_r j_f + u_f) / (N / dp^2)⌋` into the high field `i'_f`. Theorem
   `Papers.arxiv_2605_17222.eq_perm2_line2_counterexample` shows that at `N = 16`, `dp = 2`,
   `g_r = 5`, `i_f = 1`, `j_f = 1`, `f = 0`, the literal line 647 expression evaluates to `20`,
   whereas `idx' = 4`. Theorem `Papers.arxiv_2605_17222.eq_perm2_repaired` proves the exact
   carry-corrected bit-field decomposition with `j'_f < N / dp^2` and `i'_f < dp`, leaving the
   paper's main conflict-free bank-permutation proof (`permV_injective`, `dest_addr_decomp`,
   `bank_conflict_free`) completely intact.
