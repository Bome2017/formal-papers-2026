module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Bogdan Dumitru and Mihai Prunescu, "Straight-line programs for the solutions of Pell's equation",
arXiv:2609.28649, https://arxiv.org/abs/2609.28649. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2609_28649.ArithSLP
public import Papers.arxiv_2609_28649.ArithmeticIdentities
public import Papers.arxiv_2609_28649.Reconstruction

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Arithmetic Subroutines for Pell Straight-Line Programs

This module constructs and verifies the concrete straight-line program (`ArithSLP`) subroutines
from Sections 2 and 4.1–4.2 of the paper:

1. `recoverProg` (`\Recover(d, A, B)`, 12 operations): recovers `(X_1, Y_1)` from coordinate sums
   `(A, B)` over `{0, ..., K - 1}^2`.
2. `coordGivenHProg` (14 operations) and `coordProg` (`\Coord(d, K, A, p, v)`, 15 operations):
   recovers `B` from `A` via central-binomial extraction.
3. `gPairGivenZProg` (10 operations), `gPairProg` (`\Gpair`, 11 operations), `gTripleTailProg`
   (12 operations), `gTripleGivenZProg` (22 operations), and `gTripleProg` (`\Gtriple`, 23
   operations): evaluates the generalized geometric progression moments `G_0, G_2, G_4` at
   `t = K - 1`.
4. `hwCoreProg` (21 operations), `hwDefaultHeadProg` (7 operations), `hwParamHeadProg`
   (8 operations), `hwDefaultProg` (`\mathsf H(m)`, 28 operations), and `hwParamProg`
   (`\mathsf H(m, e)`, 29 operations): evaluates `m.popcount` via central-binomial residue,
   arithmetic greatest common divisor, and `2`-adic valuation extraction, together with `SafeDiv`,
   `ExactSub`, `maxStepVal`, and `bitLen` bounds.

## Main declarations

- **Fundamental-solution reconstruction**: `recoverProg`, `recoverProg_run_x`, `recoverProg_run_y`,
  `recoverProg_evalPair`, `recoverProg_safeDiv`, `recoverProg_exactSub`,
  `recoverProg_maxStepVal_le`.
- **Coordinate recovery**: `coordGivenHProg`, `coordGivenHProg_run`, `coordGivenHProg_evalAt`,
  `coordGivenHProg_safeDiv`, `coordGivenHProg_exactSub`, `coordGivenHProg_maxStepVal_le`,
  `coordProg`, `coordProg_run`, `coordProg_evalAt`, `coordProg_safeDiv`, `coordProg_exactSub`,
  `coordProg_maxStepVal_le`.
- **Generalized geometric progressions**: `gPairGivenZProg`, `gPairGivenZProg_run_zero`,
  `gPairGivenZProg_run_two`, `gPairGivenZProg_evalPair`, `gPairGivenZProg_safeDiv`,
  `gPairGivenZProg_exactSub`, `gPairGivenZProg_maxStepVal_le`, `gPairProg`, `gPairProg_run_zero`,
  `gPairProg_run_two`, `gPairProg_evalPair`, `gPairProg_safeDiv`, `gPairProg_exactSub`,
  `gPairProg_maxStepVal_le`, `gTripleWireInp`, `gTripleTailProg`, `gTripleTailProg_run`,
  `gTripleTailProg_safeDiv`, `gTripleTailProg_exactSub`, `gTripleTailProg_maxStepVal_le`,
  `gTripleGivenZProg`, `gTripleGivenZProg_run_zero`, `gTripleGivenZProg_run_two`,
  `gTripleGivenZProg_run_four`, `gTripleGivenZProg_safeDiv`, `gTripleGivenZProg_exactSub`,
  `gTripleGivenZProg_maxStepVal_le`, `gTripleProg`, `gTripleProg_run_zero`,
  `gTripleProg_run_two`, `gTripleProg_run_four`, `gTripleProg_safeDiv`, `gTripleProg_exactSub`,
  `gTripleProg_maxStepVal_le`.
- **Hamming weight**: `hwCoreProg`, `hwCoreProg_run`, `hwCoreProg_evalAt`, `hwCoreProg_safeDiv`,
  `hwCoreProg_exactSub`, `hwCoreProg_maxStepVal_eq`, `hwCoreProg_maxStepVal_le`,
  `hwCoreProg_exp_lt`, `hwCoreProg_maxStepVal_le_exp`, `hwCoreProg_bitLen_maxStepVal_le`,
  `hwDefaultHeadProg`, `hwParamHeadProg`, `hwDefaultProg`, `hwDefaultProg_run`,
  `hwDefaultProg_evalAt`, `hwDefaultProg_safeDiv`, `hwDefaultProg_exactSub`,
  `hwDefaultProg_bitLen_maxStepVal_le`, `hwParamProg`, `hwParamProg_run`, `hwParamProg_evalAt`,
  `hwParamProg_safeDiv`, `hwParamProg_exactSub`, `hwParamProg_bitLen_maxStepVal_le`,
  `hwParamProg_bitLen_maxStepVal_le_of_le`.

## Source correspondence

`mainnew_3.tex` (`arXiv:2609.28649`):
- Section `\label{sec:reconstruction}` (lines 230–239, 329–343): `\Recover(d, A, B)` (`recoverProg`)
  and `\Coord(d, K, A, p, v)` (`coordProg`, `coordGivenHProg`).
- Section `\label{sec:arithmetic}` (lines 625–644): `\Gpair(Q, K, t)` (`gPairProg`,
  `gPairGivenZProg`) and `\Gtriple(Q, K, t)` (`gTripleProg`, `gTripleGivenZProg`).
- Section `\label{sec:hw}` (lines 730–763) and Section `\label{sec:expanded-size}`
  (lines 1420–1440): `\mathsf H(m)` (`hwDefaultProg`) and `\mathsf H(m, e)` (`hwParamProg`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_28649.SLP

/-! ### Private arithmetic helpers -/

private lemma choose_le_two_pow (n k : ℕ) (hk : k ≤ n) : Nat.choose n k ≤ 2 ^ n := by
  rw [← Nat.sum_range_choose n]
  exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega))

/-! ### Section 2: Fundamental-solution reconstruction `\Recover(d, A, B)` -/

/-- The 12-operation straight-line program `\Recover(d, A, B)` taking `(d, A, B)` in registers
`0, 1, 2` and computing `(X_1, Y_1)` in registers `11` and `14`. -/
def recoverProg : ArithSLP 3 12 :=
  ArithSLP.nil
    |>.step .mul (.reg 2) (.reg 2)    -- 3: B_sq = B * B
    |>.step .mul (.reg 0) (.reg 3)    -- 4: V_B = d * B_sq
    |>.step .mul (.reg 1) (.reg 1)    -- 5: A_sq = A * A
    |>.step .tsub (.reg 5) (.reg 1)   -- 6: A_sub = A_sq ∸ A
    |>.step .tsub (.reg 6) (.reg 4)   -- 7: c = A_sub ∸ V_B
    |>.step .mul (.reg 7) (.reg 7)    -- 8: V_c = c * c
    |>.step .tsub (.reg 8) (.reg 4)   -- 9: D_c = V_c ∸ V_B
    |>.step .add (.reg 8) (.reg 4)    -- 10: num_X = V_c + V_B
    |>.step .div (.reg 10) (.reg 9)   -- 11: X_1 = ⌊num_X / D_c⌋
    |>.step .mul (.const 2) (.reg 2)  -- 12: twoB = 2 * B
    |>.step .mul (.reg 12) (.reg 7)   -- 13: num_Y = twoB * c
    |>.step .div (.reg 13) (.reg 9)   -- 14: Y_1 = ⌊num_Y / D_c⌋

private lemma recover_c_toNat {d K : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d)
    (hK : pellX d 1 < K) :
    let A := pellSumX d K
    let B := pellSumY d K
    let c : ℤ := (A : ℤ) ^ 2 - A - d * B ^ 2
    1 ≤ A ∧ A ≤ A ^ 2 ∧ A ^ 2 - A - d * B ^ 2 = c.toNat := by
  intro A B c
  have hA2 : 2 ≤ A := by
    change 2 ≤ pellSumX d K
    rw [pellSumX_eq_floor_coordOmega_add_two hd hns hK]
    omega
  have hA1 : 1 ≤ A := by omega
  have hAle : A ≤ A ^ 2 := by nlinarith
  have hcpos : 0 < c := (reconstruction_c_gt hd hns hK).2.2
  have hsub1 : d * B ^ 2 < A ^ 2 - A := (reconstruction_sub_exact hd hns hK).1
  have hc_eq : (c.toNat : ℤ) = c := Int.toNat_of_nonneg hcpos.le
  have hZ : ((A ^ 2 - A - d * B ^ 2 : ℕ) : ℤ) = (c.toNat : ℤ) := by
    rw [Nat.cast_sub hsub1.le, Nat.cast_sub hAle, hc_eq]
    push_cast
    rfl
  exact ⟨hA1, hAle, Int.ofNat.inj hZ⟩

/-- Register `11` of `recoverProg` evaluated on `![d, pellSumX d K, pellSumY d K]` equals the
fundamental `x`-coordinate `pellX d 1`. -/
theorem recoverProg_run_x {d K : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d) (hK : pellX d 1 < K) :
    recoverProg.run ![d, pellSumX d K, pellSumY d K] ⟨11, by decide⟩ = pellX d 1 := by
  obtain ⟨_, _, hc_eq⟩ := recover_c_toNat hd hns hK
  have hx := reconstruction_x_eq hd hns hK
  have hB : pellSumY d K * pellSumY d K = pellSumY d K ^ 2 := (sq _).symm
  have hA : pellSumX d K * pellSumX d K = pellSumX d K ^ 2 := (sq _).symm
  have hgoal :
      ((pellSumX d K * pellSumX d K - pellSumX d K - d * (pellSumY d K * pellSumY d K)) *
          (pellSumX d K * pellSumX d K - pellSumX d K - d * (pellSumY d K * pellSumY d K)) +
        d * (pellSumY d K * pellSumY d K)) /
      ((pellSumX d K * pellSumX d K - pellSumX d K - d * (pellSumY d K * pellSumY d K)) *
          (pellSumX d K * pellSumX d K - pellSumX d K - d * (pellSumY d K * pellSumY d K)) -
        d * (pellSumY d K * pellSumY d K)) = pellX d 1 := by
    rw [hB, hA, hc_eq, ← sq, hx]
  simpa [recoverProg, ArithSLP.run_snoc_apply] using hgoal

/-- Register `14` of `recoverProg` evaluated on `![d, pellSumX d K, pellSumY d K]` equals the
fundamental `y`-coordinate `pellY d 1`. -/
theorem recoverProg_run_y {d K : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d) (hK : pellX d 1 < K) :
    recoverProg.run ![d, pellSumX d K, pellSumY d K] ⟨14, by decide⟩ = pellY d 1 := by
  obtain ⟨_, _, hc_eq⟩ := recover_c_toNat hd hns hK
  have hy := reconstruction_y_eq hd hns hK
  have hB : pellSumY d K * pellSumY d K = pellSumY d K ^ 2 := (sq _).symm
  have hA : pellSumX d K * pellSumX d K = pellSumX d K ^ 2 := (sq _).symm
  have hgoal :
      2 * pellSumY d K *
          (pellSumX d K * pellSumX d K - pellSumX d K - d * (pellSumY d K * pellSumY d K)) /
      ((pellSumX d K * pellSumX d K - pellSumX d K - d * (pellSumY d K * pellSumY d K)) *
          (pellSumX d K * pellSumX d K - pellSumX d K - d * (pellSumY d K * pellSumY d K)) -
        d * (pellSumY d K * pellSumY d K)) = pellY d 1 := by
    rw [hB, hA, hc_eq, ← sq, mul_assoc 2 (pellSumY d K) _, ← mul_assoc 2 _ _, hy]
  simpa [recoverProg, ArithSLP.run_snoc_apply] using hgoal

/-- Evaluating registers `(11, 14)` of `recoverProg` on `![d, pellSumX d K, pellSumY d K]`
recovers the fundamental solution pair `(pellX d 1, pellY d 1)`. -/
theorem recoverProg_evalPair {d K : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d)
    (hK : pellX d 1 < K) :
    recoverProg.evalPair ⟨11, by decide⟩ ⟨14, by decide⟩
        ![d, pellSumX d K, pellSumY d K] = (pellX d 1, pellY d 1) := by
  rw [ArithSLP.evalPair_def, recoverProg_run_x hd hns hK, recoverProg_run_y hd hns hK]

/-- Every division executed by `recoverProg` on `![d, pellSumX d K, pellSumY d K]` has a
strictly positive divisor. -/
theorem recoverProg_safeDiv {d K : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d) (hK : pellX d 1 < K) :
    recoverProg.SafeDiv ![d, pellSumX d K, pellSumY d K] := by
  obtain ⟨_, _, hc_eq⟩ := recover_c_toNat hd hns hK
  have hsub2 := (reconstruction_sub_exact hd hns hK).2
  have hB : pellSumY d K * pellSumY d K = pellSumY d K ^ 2 := (sq _).symm
  have hA : pellSumX d K * pellSumX d K = pellSumX d K ^ 2 := (sq _).symm
  have hpos :
      0 < (pellSumX d K * pellSumX d K - pellSumX d K - d * (pellSumY d K * pellSumY d K)) *
            (pellSumX d K * pellSumX d K - pellSumX d K - d * (pellSumY d K * pellSumY d K)) -
          d * (pellSumY d K * pellSumY d K) := by
    rw [hB, hA, hc_eq, ← sq]
    omega
  simp [recoverProg, ArithSLP.run_snoc_apply, hpos]

/-- Every truncated subtraction executed by `recoverProg` on `![d, pellSumX d K, pellSumY d K]`
is exact (`rhs ≤ lhs`). -/
theorem recoverProg_exactSub {d K : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d) (hK : pellX d 1 < K) :
    recoverProg.ExactSub ![d, pellSumX d K, pellSumY d K] := by
  obtain ⟨_, hAle, hc_eq⟩ := recover_c_toNat hd hns hK
  have hsub := reconstruction_sub_exact hd hns hK
  dsimp only at hc_eq hsub
  have hB : pellSumY d K * pellSumY d K = pellSumY d K ^ 2 := (sq _).symm
  have hA : pellSumX d K * pellSumX d K = pellSumX d K ^ 2 := (sq _).symm
  have h0 : pellSumX d K ≤ pellSumX d K * pellSumX d K := by rwa [hA]
  have h1 : d * (pellSumY d K * pellSumY d K) ≤ pellSumX d K * pellSumX d K - pellSumX d K := by
    rw [hB, hA]; exact hsub.1.le
  have h2 :
      d * (pellSumY d K * pellSumY d K) ≤
        (pellSumX d K * pellSumX d K - pellSumX d K - d * (pellSumY d K * pellSumY d K)) *
          (pellSumX d K * pellSumX d K - pellSumX d K - d * (pellSumY d K * pellSumY d K)) := by
    rw [hB, hA, hc_eq, ← sq]; exact hsub.2.le
  simp [recoverProg, ArithSLP.run_snoc_apply, h0, h1, h2]

/-- All intermediate step values computed by `recoverProg` on `![d, pellSumX d K, pellSumY d K]`
are bounded above by `20 * K ^ 4`. -/
theorem recoverProg_maxStepVal_le {d K : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d)
    (hK : pellX d 1 < K) :
    recoverProg.maxStepVal ![d, pellSumX d K, pellSumY d K] ≤ 20 * K ^ 4 := by
  have hX1 := two_le_pellX_one hd hns
  have hK3 : 3 ≤ K := by omega
  have hd_lt : d < K ^ 2 := by
    have := d_lt_pellX_one_sq hd hns
    nlinarith
  have hA_lt : pellSumX d K < 2 * K := pellSumX_lt_two_mul hd hns hK
  have hB_lt : pellSumY d K < 2 * K := pellSumY_lt_two_mul hd hns hK
  set A := pellSumX d K
  set B := pellSumY d K
  have hB2 : B * B ≤ 4 * K ^ 2 := by nlinarith
  have hVB : d * (B * B) ≤ 4 * K ^ 4 := by nlinarith
  have hA2 : A * A ≤ 4 * K ^ 2 := by nlinarith
  have hAsub : A * A - A ≤ 4 * K ^ 2 := (Nat.sub_le _ _).trans hA2
  have hc : A * A - A - d * (B * B) ≤ 4 * K ^ 2 := (Nat.sub_le _ _).trans hAsub
  have hVc : (A * A - A - d * (B * B)) * (A * A - A - d * (B * B)) ≤ 16 * K ^ 4 := by nlinarith
  have hDc : (A * A - A - d * (B * B)) * (A * A - A - d * (B * B)) - d * (B * B) ≤ 16 * K ^ 4 :=
    (Nat.sub_le _ _).trans hVc
  have hnumX : (A * A - A - d * (B * B)) * (A * A - A - d * (B * B)) + d * (B * B) ≤ 20 * K ^ 4 :=
    by omega
  have hXdiv : ((A * A - A - d * (B * B)) * (A * A - A - d * (B * B)) + d * (B * B)) /
      ((A * A - A - d * (B * B)) * (A * A - A - d * (B * B)) - d * (B * B)) ≤ 20 * K ^ 4 :=
    (Nat.div_le_self _ _).trans hnumX
  have htwoB : 2 * B ≤ 4 * K := by omega
  have hnumY : 2 * B * (A * A - A - d * (B * B)) ≤ 16 * K ^ 3 := by nlinarith
  have hYdiv : 2 * B * (A * A - A - d * (B * B)) /
      ((A * A - A - d * (B * B)) * (A * A - A - d * (B * B)) - d * (B * B)) ≤ 16 * K ^ 3 :=
    (Nat.div_le_self _ _).trans hnumY
  have h4K2 : 4 * K ^ 2 ≤ 20 * K ^ 4 := by nlinarith
  have h16K4 : 16 * K ^ 4 ≤ 20 * K ^ 4 := by omega
  have h4K : 4 * K ≤ 20 * K ^ 4 := by nlinarith
  have h16K3 : 16 * K ^ 3 ≤ 20 * K ^ 4 := by nlinarith
  simp only [recoverProg, ArithSLP.step_eq_snoc, ArithSLP.maxStepVal_snoc, ArithSLP.maxStepVal_nil,
    Nat.zero_max, max_le_iff]
  repeat' apply And.intro
  all_goals conv_lhs => simp [ArithSLP.run_snoc_apply]
  · exact hB2.trans h4K2
  · exact hVB.trans (by omega)
  · exact hA2.trans h4K2
  · exact hAsub.trans h4K2
  · exact hc.trans h4K2
  · exact hVc.trans h16K4
  · exact hDc.trans h16K4
  · exact hnumX
  · exact hXdiv
  · exact htwoB.trans h4K
  · exact hnumY.trans h16K3
  · exact hYdiv.trans h16K3

/-! ### Section 2: Coordinate-sum recovery `\Coord(d, K, A, p, v)` -/

/-- The 14-operation coordinate-recovery subroutine taking `(d, K, A, p, v, h)` in registers
`0..5` (with `h = 2 * K` precomputed) and computing `B` in register `19`. -/
def coordGivenHProg : ArithSLP 6 14 :=
  ArithSLP.nil
    |>.step .add (.reg 3) (.const 1)   -- 6: z_c = p + 1
    |>.step .pow (.reg 6) (.reg 5)     -- 7: z_ch = z_c ^ h
    |>.step .div (.reg 7) (.reg 4)     -- 8: q_K = ⌊z_ch / v⌋
    |>.step .mod (.reg 8) (.reg 3)     -- 9: c_K = q_K mod p
    |>.step .mul (.reg 0) (.reg 5)     -- 10: H_c = d * h
    |>.step .pow (.reg 6) (.reg 10)    -- 11: z_cHc = z_c ^ H_c
    |>.step .pow (.reg 4) (.reg 0)     -- 12: v_d = v ^ d
    |>.step .div (.reg 11) (.reg 12)   -- 13: q_dK = ⌊z_cHc / v_d⌋
    |>.step .mod (.reg 13) (.reg 3)    -- 14: c_dK = q_dK mod p
    |>.step .tsub (.reg 10) (.reg 5)   -- 15: diff = H_c ∸ h
    |>.step .pow (.const 2) (.reg 15)  -- 16: pow2 = 2 ^ diff
    |>.step .mul (.reg 16) (.reg 9)    -- 17: a_c = pow2 * c_K
    |>.step .mul (.reg 2) (.reg 14)    -- 18: num = A * c_dK
    |>.step .div (.reg 18) (.reg 17)   -- 19: B = ⌊num / a_c⌋

private lemma coord_binom_identities {d K p : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d)
    (hK : pellX d 1 < K) (hp : 2 ^ (2 * d * K) ≤ p) :
    0 < p ∧
      ((p + 1) ^ (2 * K) / p ^ K) % p = Nat.choose (2 * K) K ∧
      ((p + 1) ^ (d * (2 * K)) / (p ^ K) ^ d) % p = Nat.choose (2 * (d * K)) (d * K) ∧
      d * (2 * K) - 2 * K = 2 * d * K - 2 * K := by
  have hX1 := two_le_pellX_one hd hns
  have hK1 : 1 ≤ K := by omega
  have hdK1 : 1 ≤ d * K := by nlinarith
  have hpK : 2 ^ (2 * K) ≤ p := (Nat.pow_le_pow_right (by decide) (by nlinarith)).trans hp
  have hpdK : 2 ^ (2 * (d * K)) ≤ p := by simpa [mul_assoc] using hp
  have hp_pos : 0 < p := lt_of_lt_of_le (by positivity) hp
  have hcK := (choose_two_mul_eq_div_mod hK1 hpK).symm
  have hcdK := (choose_two_mul_eq_div_mod hdK1 hpdK).symm
  have hpow : (p ^ K) ^ d = p ^ (d * K) := by rw [← pow_mul, mul_comm K d]
  have hexp : 2 * (d * K) = d * (2 * K) := by ring
  rw [hpow, ← hexp]
  exact ⟨hp_pos, hcK, hcdK, by congr 1; ring⟩

/-- Register `19` of `coordGivenHProg` evaluated on `![d, K, pellSumX d K, p, p ^ K, 2 * K]`
recovers `pellSumY d K`. -/
theorem coordGivenHProg_run {d K p : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d)
    (hK : pellX d 1 < K) (hp : 2 ^ (2 * d * K) ≤ p) :
    coordGivenHProg.run ![d, K, pellSumX d K, p, p ^ K, 2 * K] ⟨19, by decide⟩ =
      pellSumY d K := by
  obtain ⟨_, hcK, hcdK, hdiff⟩ := coord_binom_identities hd hns hK hp
  simpa [coordGivenHProg, ArithSLP.run_snoc_apply, hcK, hcdK, hdiff] using
    (pellSumY_eq_nat_div hd hns hK).symm

/-- Evaluating `coordGivenHProg` at output register `19` on
`![d, K, pellSumX d K, p, p ^ K, 2 * K]` yields `pellSumY d K`. -/
theorem coordGivenHProg_evalAt {d K p : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d)
    (hK : pellX d 1 < K) (hp : 2 ^ (2 * d * K) ≤ p) :
    coordGivenHProg.evalAt ⟨19, by decide⟩ ![d, K, pellSumX d K, p, p ^ K, 2 * K] =
      pellSumY d K :=
  coordGivenHProg_run hd hns hK hp

/-- Every division and remainder executed by `coordGivenHProg` on
`![d, K, pellSumX d K, p, p ^ K, 2 * K]` has a strictly positive divisor. -/
theorem coordGivenHProg_safeDiv {d K p : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d)
    (hK : pellX d 1 < K) (hp : 2 ^ (2 * d * K) ≤ p) :
    coordGivenHProg.SafeDiv ![d, K, pellSumX d K, p, p ^ K, 2 * K] := by
  obtain ⟨hp_pos, hcK, -, -⟩ := coord_binom_identities hd hns hK hp
  have hchoose_pos : 0 < Nat.choose (2 * K) K := Nat.choose_pos (by omega)
  simp [coordGivenHProg, ArithSLP.run_snoc_apply, hcK, hp_pos, hchoose_pos]

/-- Every truncated subtraction executed by `coordGivenHProg` on
`![d, K, pellSumX d K, p, p ^ K, 2 * K]` is exact. -/
theorem coordGivenHProg_exactSub {d K p : ℕ} (hd : 2 ≤ d) :
    coordGivenHProg.ExactSub ![d, K, pellSumX d K, p, p ^ K, 2 * K] := by
  simpa [coordGivenHProg, ArithSLP.run_snoc_apply] using
    Nat.le_mul_of_pos_left (2 * K) (by omega : 0 < d)

/-- All intermediate step values of `coordGivenHProg` on
`![d, K, pellSumX d K, p, p ^ K, 2 * K]` are bounded above by `(p + 1) ^ (2 * d * K)`. -/
theorem coordGivenHProg_maxStepVal_le {d K p : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d)
    (hK : pellX d 1 < K) (hp : 2 ^ (2 * d * K) ≤ p) :
    coordGivenHProg.maxStepVal ![d, K, pellSumX d K, p, p ^ K, 2 * K] ≤
      (p + 1) ^ (2 * d * K) := by
  obtain ⟨_, hcK, hcdK, hdiff⟩ := coord_binom_identities hd hns hK hp
  have hX1 := two_le_pellX_one hd hns
  have hK1 : 1 ≤ K := by omega
  have hE1 : 1 ≤ 2 * d * K := by nlinarith
  have hE2 : 2 ≤ 2 * d * K := by nlinarith
  have hp1_pos : 1 ≤ p + 1 := by omega
  have h2K_le_E : 2 * K ≤ 2 * d * K := by nlinarith
  have hdK_le_E : d * K ≤ 2 * d * K := by nlinarith
  have hBnd : (p + 1) ^ (2 * K) ≤ (p + 1) ^ (2 * d * K) :=
    Nat.pow_le_pow_right hp1_pos h2K_le_E
  have hp_le_pow : p ≤ (p + 1) ^ (2 * d * K) :=
    (Nat.le_succ p).trans (Nat.le_self_pow (by omega) (p + 1))
  have hE_lt_two_pow : 2 * d * K < 2 ^ (2 * d * K) := Nat.lt_two_pow_self
  have hE_le_pow : 2 * d * K ≤ (p + 1) ^ (2 * d * K) := (hE_lt_two_pow.le.trans hp).trans hp_le_pow
  have hcK_le : Nat.choose (2 * K) K ≤ 2 ^ (2 * K) := choose_le_two_pow (2 * K) K (by omega)
  have hcdK_le : Nat.choose (2 * (d * K)) (d * K) ≤ 2 ^ (2 * d * K) := by
    simpa [mul_assoc] using choose_le_two_pow (2 * (d * K)) (d * K) (by omega)
  have hac_le : 2 ^ (2 * d * K - 2 * K) * Nat.choose (2 * K) K ≤ (p + 1) ^ (2 * d * K) := by
    calc 2 ^ (2 * d * K - 2 * K) * Nat.choose (2 * K) K
        ≤ 2 ^ (2 * d * K - 2 * K) * 2 ^ (2 * K) := Nat.mul_le_mul_left _ hcK_le
      _ = 2 ^ (2 * d * K) := by rw [← pow_add, Nat.sub_add_cancel h2K_le_E]
      _ ≤ p := hp
      _ ≤ (p + 1) ^ (2 * d * K) := hp_le_pow
  have hA_lt : pellSumX d K < 2 * K := pellSumX_lt_two_mul hd hns hK
  have hA_le_p : pellSumX d K ≤ p :=
    (hA_lt.le.trans h2K_le_E).trans (hE_lt_two_pow.le.trans hp)
  have hnum_le : pellSumX d K * Nat.choose (2 * (d * K)) (d * K) ≤ (p + 1) ^ (2 * d * K) := by
    calc pellSumX d K * Nat.choose (2 * (d * K)) (d * K)
        ≤ p * 2 ^ (2 * d * K) := Nat.mul_le_mul hA_le_p hcdK_le
      _ ≤ (p + 1) * (p + 1) := Nat.mul_le_mul (Nat.le_succ p) (hp.trans (Nat.le_succ p))
      _ = (p + 1) ^ 2 := (sq (p + 1)).symm
      _ ≤ (p + 1) ^ (2 * d * K) := Nat.pow_le_pow_right hp1_pos hE2
  have hpow2_le : 2 ^ (2 * d * K - 2 * K) ≤ (p + 1) ^ (2 * d * K) :=
    (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)).trans (hp.trans hp_le_pow)
  have hvd_le : (p ^ K) ^ d ≤ (p + 1) ^ (2 * d * K) := by
    rw [← pow_mul, mul_comm K d]
    exact (Nat.pow_le_pow_left (Nat.le_succ p) (d * K)).trans
      (Nat.pow_le_pow_right hp1_pos hdK_le_E)
  have hz_eq : d * (2 * K) = 2 * d * K := by ring
  simp only [coordGivenHProg, ArithSLP.step_eq_snoc, ArithSLP.maxStepVal_snoc,
    ArithSLP.maxStepVal_nil, Nat.zero_max, max_le_iff]
  repeat' apply And.intro
  all_goals conv_lhs => simp [ArithSLP.run_snoc_apply]
  · exact Nat.le_self_pow (by omega) (p + 1)
  · exact hBnd
  · exact (Nat.div_le_self _ _).trans hBnd
  · exact (Nat.mod_le _ _).trans ((Nat.div_le_self _ _).trans hBnd)
  · rw [hz_eq]; exact hE_le_pow
  · rw [hz_eq]
  · exact hvd_le
  · rw [hz_eq]; exact Nat.div_le_self _ _
  · rw [hz_eq]; exact (Nat.mod_le _ _).trans (Nat.div_le_self _ _)
  · exact (Nat.sub_le _ _).trans (by rw [hz_eq]; exact hE_le_pow)
  · rw [hdiff]; exact hpow2_le
  · rw [hcK, hdiff]; exact hac_le
  · rw [hcdK]; exact hnum_le
  · rw [hcdK]; exact (Nat.div_le_self _ _).trans hnum_le

/-- The 15-operation straight-line program `\Coord(d, K, A, p, v)` taking `(d, K, A, p, v)` in
registers `0..4`, computing `h = 2 * K` in register `5`, and calling `coordGivenHProg` to output
`B` in register `19`. -/
def coordProg : ArithSLP 5 15 :=
  (ArithSLP.nil.step .mul (.const 2) (.reg 1)).call coordGivenHProg
    ![.reg 0, .reg 1, .reg 2, .reg 3, .reg 4, .reg 5]

private lemma coordProg_wire_eval (d K A p v : ℕ) :
    (fun i : Fin 6 ↦
      ((![Operand.reg 0, .reg 1, .reg 2, .reg 3, .reg 4, .reg 5] :
        Fin 6 → Operand (5 + 1)) i).eval
        ((ArithSLP.nil.step .mul (.const 2) (.reg 1)).run ![d, K, A, p, v])) =
      ![d, K, A, p, v, 2 * K] := by
  funext i
  fin_cases i <;> simp [ArithSLP.run_snoc_apply]

/-- Register `19` of `coordProg` evaluated on `![d, K, pellSumX d K, p, p ^ K]` recovers
`pellSumY d K`. -/
theorem coordProg_run {d K p : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d)
    (hK : pellX d 1 < K) (hp : 2 ^ (2 * d * K) ≤ p) :
    coordProg.run ![d, K, pellSumX d K, p, p ^ K] ⟨19, by decide⟩ = pellSumY d K := by
  have hidx : (⟨19, by decide⟩ : Fin (5 + (1 + 14))) = ⟨5 + 1 + 13, by decide⟩ := rfl
  rw [coordProg, hidx, ArithSLP.run_call_new_mk _ coordGivenHProg _ _ (j := 13) (by decide),
    coordProg_wire_eval]
  exact coordGivenHProg_run hd hns hK hp

/-- Evaluating `coordProg` at output register `19` on `![d, K, pellSumX d K, p, p ^ K]` yields
`pellSumY d K`. -/
theorem coordProg_evalAt {d K p : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d)
    (hK : pellX d 1 < K) (hp : 2 ^ (2 * d * K) ≤ p) :
    coordProg.evalAt ⟨19, by decide⟩ ![d, K, pellSumX d K, p, p ^ K] = pellSumY d K :=
  coordProg_run hd hns hK hp

/-- Every division and remainder executed by `coordProg` on `![d, K, pellSumX d K, p, p ^ K]`
has a strictly positive divisor. -/
theorem coordProg_safeDiv {d K p : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d)
    (hK : pellX d 1 < K) (hp : 2 ^ (2 * d * K) ≤ p) :
    coordProg.SafeDiv ![d, K, pellSumX d K, p, p ^ K] := by
  rw [coordProg, ArithSLP.safeDiv_call_iff, coordProg_wire_eval]
  exact ⟨by simp, coordGivenHProg_safeDiv hd hns hK hp⟩

/-- Every truncated subtraction executed by `coordProg` on `![d, K, pellSumX d K, p, p ^ K]`
is exact. -/
theorem coordProg_exactSub {d K p : ℕ} (hd : 2 ≤ d) :
    coordProg.ExactSub ![d, K, pellSumX d K, p, p ^ K] := by
  rw [coordProg, ArithSLP.exactSub_call_iff, coordProg_wire_eval]
  exact ⟨by simp, coordGivenHProg_exactSub hd⟩

/-- All intermediate step values of `coordProg` on `![d, K, pellSumX d K, p, p ^ K]` are bounded
above by `(p + 1) ^ (2 * d * K)`. -/
theorem coordProg_maxStepVal_le {d K p : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d)
    (hK : pellX d 1 < K) (hp : 2 ^ (2 * d * K) ≤ p) :
    coordProg.maxStepVal ![d, K, pellSumX d K, p, p ^ K] ≤ (p + 1) ^ (2 * d * K) := by
  rw [coordProg, ArithSLP.maxStepVal_call, coordProg_wire_eval]
  have hhead : (ArithSLP.nil.step .mul (.const 2) (.reg 1)).maxStepVal
      ![d, K, pellSumX d K, p, p ^ K] = 2 * K := by
    simp
  have h2K : 2 * K ≤ (p + 1) ^ (2 * d * K) := by
    have hX1 := two_le_pellX_one hd hns
    have h1 : 2 * K ≤ 2 * d * K := by nlinarith
    have h2 : 2 * d * K < 2 ^ (2 * d * K) := Nat.lt_two_pow_self
    have h3 : p ≤ (p + 1) ^ (2 * d * K) :=
      (Nat.le_succ p).trans (Nat.le_self_pow (by nlinarith) (p + 1))
    exact h1.trans (h2.le.trans (hp.trans h3))
  rw [hhead, max_le_iff]
  exact ⟨h2K, coordGivenHProg_maxStepVal_le hd hns hK hp⟩

/-! ### Section 4.1: Generalized geometric progressions `\Gpair` and `\Gtriple` -/

/-- The 10-operation straight-line program `\Gpair` with precomputed `Z_Q = Q ^ K`, taking
`(Q, K, t, Z_Q)` in registers `0..3` and outputting `(G_0, G_2)` in registers `8` and `13`. -/
def gPairGivenZProg : ArithSLP 4 10 :=
  ArithSLP.nil
    |>.step .tsub (.reg 0) (.const 1)  -- 4: u = Q ∸ 1
    |>.step .mul (.reg 4) (.reg 2)     -- 5: v = u * t
    |>.step .add (.reg 0) (.const 1)   -- 6: Q_+ = Q + 1
    |>.step .pow (.reg 4) (.const 3)   -- 7: u_3 = u ^ 3
    |>.step .div (.reg 3) (.reg 4)     -- 8: G_0 = ⌊Z_Q / u⌋
    |>.step .tsub (.reg 5) (.const 2)  -- 9: z = v ∸ 2
    |>.step .mul (.reg 5) (.reg 9)     -- 10: vz = v * z
    |>.step .add (.reg 10) (.reg 6)    -- 11: g_2 = vz + Q_+
    |>.step .mul (.reg 3) (.reg 11)    -- 12: Z_g2 = Z_Q * g_2
    |>.step .div (.reg 12) (.reg 7)    -- 13: G_2 = ⌊Z_g2 / u_3⌋

/-- Register `8` of `gPairGivenZProg` on `![Q, K, K - 1, Q ^ K]` equals `momentSum 0 Q (K - 1)`.
-/
theorem gPairGivenZProg_run_zero {Q K : ℕ} (hQ : 4 ≤ Q) (hK : 2 ≤ K) :
    gPairGivenZProg.run ![Q, K, K - 1, Q ^ K] ⟨8, by decide⟩ = momentSum 0 Q (K - 1) := by
  simpa [gPairGivenZProg, ArithSLP.run_snoc_apply] using
    (momentSum_zero_eq_div hQ (by omega)).symm

/-- Register `13` of `gPairGivenZProg` on `![Q, K, K - 1, Q ^ K]` equals `momentSum 2 Q (K - 1)`.
-/
theorem gPairGivenZProg_run_two {Q K : ℕ} (hQ : 4 ≤ Q) (hK : 2 ≤ K) :
    gPairGivenZProg.run ![Q, K, K - 1, Q ^ K] ⟨13, by decide⟩ = momentSum 2 Q (K - 1) := by
  simpa [gPairGivenZProg, ArithSLP.run_snoc_apply] using
    (momentSum_two_eq_div hQ hK).2.symm

/-- Evaluating `(8, 13)` of `gPairGivenZProg` on `![Q, K, K - 1, Q ^ K]` returns
`(momentSum 0 Q (K - 1), momentSum 2 Q (K - 1))`. -/
theorem gPairGivenZProg_evalPair {Q K : ℕ} (hQ : 4 ≤ Q) (hK : 2 ≤ K) :
    gPairGivenZProg.evalPair ⟨8, by decide⟩ ⟨13, by decide⟩ ![Q, K, K - 1, Q ^ K] =
      (momentSum 0 Q (K - 1), momentSum 2 Q (K - 1)) := by
  rw [ArithSLP.evalPair_def, gPairGivenZProg_run_zero hQ hK, gPairGivenZProg_run_two hQ hK]

/-- Every division executed by `gPairGivenZProg` on `![Q, K, K - 1, Q ^ K]` has a positive
divisor. -/
theorem gPairGivenZProg_safeDiv {Q K : ℕ} (hQ : 4 ≤ Q) :
    gPairGivenZProg.SafeDiv ![Q, K, K - 1, Q ^ K] := by
  have hu : 0 < Q - 1 := by omega
  simp [gPairGivenZProg, ArithSLP.run_snoc_apply, hu]

/-- Every truncated subtraction executed by `gPairGivenZProg` on `![Q, K, K - 1, Q ^ K]` is
exact. -/
theorem gPairGivenZProg_exactSub {Q K : ℕ} (hQ : 4 ≤ Q) (hK : 2 ≤ K) :
    gPairGivenZProg.ExactSub ![Q, K, K - 1, Q ^ K] := by
  have h1 : 1 ≤ Q := by omega
  have h2 := (momentSum_two_eq_div hQ hK).1
  simp [gPairGivenZProg, ArithSLP.run_snoc_apply, h1, h2]

/-- All step values of `gPairGivenZProg` on `![Q, K, K - 1, Q ^ K]` are bounded above by
`Q ^ K * (2 * Q ^ 2 * K ^ 2)`. -/
theorem gPairGivenZProg_maxStepVal_le {Q K : ℕ} (hQ : 4 ≤ Q) (hK : 2 ≤ K) :
    gPairGivenZProg.maxStepVal ![Q, K, K - 1, Q ^ K] ≤ Q ^ K * (2 * Q ^ 2 * K ^ 2) := by
  have hQ2_le_QK : Q ^ 2 ≤ Q ^ K := Nat.pow_le_pow_right (by omega) hK
  have h1_le_QK : 1 ≤ Q ^ K := Nat.one_le_pow K Q (by omega)
  have hu_le : Q - 1 ≤ Q := Nat.sub_le Q 1
  have hv_le : (Q - 1) * (K - 1) ≤ Q * K := Nat.mul_le_mul hu_le (Nat.sub_le K 1)
  have hz_le : (Q - 1) * (K - 1) - 2 ≤ Q * K := (Nat.sub_le _ _).trans hv_le
  have hvz_le : (Q - 1) * (K - 1) * ((Q - 1) * (K - 1) - 2) ≤ Q ^ 2 * K ^ 2 := by
    calc (Q - 1) * (K - 1) * ((Q - 1) * (K - 1) - 2)
        ≤ (Q * K) * (Q * K) := Nat.mul_le_mul hv_le hz_le
      _ = Q ^ 2 * K ^ 2 := by ring
  have hQp_le : Q + 1 ≤ Q ^ 2 * K ^ 2 := by
    have h1 : Q + 1 ≤ Q * Q := by nlinarith
    have h2 : Q * Q ≤ Q ^ 2 * K ^ 2 := by
      rw [← sq Q]
      exact Nat.le_mul_of_pos_right _ (by positivity)
    exact h1.trans h2
  have hg2_le : (Q - 1) * (K - 1) * ((Q - 1) * (K - 1) - 2) + (Q + 1) ≤ 2 * Q ^ 2 * K ^ 2 := by
    linarith
  have hB_le : 2 * Q ^ 2 * K ^ 2 ≤ Q ^ K * (2 * Q ^ 2 * K ^ 2) :=
    Nat.le_mul_of_pos_left _ h1_le_QK
  have hQK_le : Q ^ K ≤ Q ^ K * (2 * Q ^ 2 * K ^ 2) :=
    Nat.le_mul_of_pos_right _ (by positivity)
  have hQ2K2_le : Q ^ 2 * K ^ 2 ≤ 2 * Q ^ 2 * K ^ 2 := by linarith
  have hQK_le2 : Q * K ≤ Q ^ 2 * K ^ 2 := by
    calc Q * K ≤ Q * K * (Q * K) := Nat.le_mul_of_pos_right _ (by positivity)
      _ = Q ^ 2 * K ^ 2 := by ring
  have hQ_le_B : Q ≤ Q ^ K * (2 * Q ^ 2 * K ^ 2) := by
    have h1 : Q ≤ Q * K := Nat.le_mul_of_pos_right _ (by omega)
    exact h1.trans (hQK_le2.trans (hQ2K2_le.trans hB_le))
  have hu3_le : (Q - 1) ^ 3 ≤ Q ^ K * (2 * Q ^ 2 * K ^ 2) := by
    have h1 : (Q - 1) ^ 3 ≤ Q ^ 3 := Nat.pow_le_pow_left hu_le 3
    have h2 : Q ^ 3 = Q ^ 2 * Q := by ring
    have h3 : Q ≤ 2 * Q ^ 2 * K ^ 2 := by
      have : Q ≤ Q * K := Nat.le_mul_of_pos_right _ (by omega)
      exact this.trans (hQK_le2.trans hQ2K2_le)
    have h4 : Q ^ 2 * Q ≤ Q ^ K * (2 * Q ^ 2 * K ^ 2) := Nat.mul_le_mul hQ2_le_QK h3
    calc (Q - 1) ^ 3 ≤ Q ^ 3 := h1
      _ = Q ^ 2 * Q := h2
      _ ≤ Q ^ K * (2 * Q ^ 2 * K ^ 2) := h4
  have hg2_mul : Q ^ K * ((Q - 1) * (K - 1) * ((Q - 1) * (K - 1) - 2) + (Q + 1)) ≤
      Q ^ K * (2 * Q ^ 2 * K ^ 2) := Nat.mul_le_mul_left _ hg2_le
  simp only [gPairGivenZProg, ArithSLP.step_eq_snoc, ArithSLP.maxStepVal_snoc,
    ArithSLP.maxStepVal_nil, Nat.zero_max, max_le_iff]
  repeat' apply And.intro
  all_goals conv_lhs => simp [ArithSLP.run_snoc_apply]
  · exact hu_le.trans hQ_le_B
  · exact hv_le.trans (hQK_le2.trans (hQ2K2_le.trans hB_le))
  · exact hQp_le.trans (hQ2K2_le.trans hB_le)
  · exact hu3_le
  · exact (Nat.div_le_self _ _).trans hQK_le
  · exact hz_le.trans (hQK_le2.trans (hQ2K2_le.trans hB_le))
  · exact hvz_le.trans (hQ2K2_le.trans hB_le)
  · exact hg2_le.trans hB_le
  · exact hg2_mul
  · exact (Nat.div_le_self _ _).trans hg2_mul

/-- The 11-operation straight-line program `\Gpair(Q, K, t)` taking `(Q, K, t)` in registers
`0, 1, 2`, computing `Z_Q = Q ^ K` in register `3`, and calling `gPairGivenZProg` to output
`(G_0, G_2)` in registers `8` and `13`. -/
def gPairProg : ArithSLP 3 11 :=
  (ArithSLP.nil.step .pow (.reg 0) (.reg 1)).call gPairGivenZProg
    ![.reg 0, .reg 1, .reg 2, .reg 3]

private lemma gPairProg_wire_eval (Q K t : ℕ) :
    (fun i : Fin 4 ↦
      ((![Operand.reg 0, .reg 1, .reg 2, .reg 3] : Fin 4 → Operand (3 + 1)) i).eval
        ((ArithSLP.nil.step .pow (.reg 0) (.reg 1)).run ![Q, K, t])) =
      ![Q, K, t, Q ^ K] := by
  funext i
  fin_cases i <;> simp [ArithSLP.run_snoc_apply]

/-- Register `8` of `gPairProg` on `![Q, K, K - 1]` equals `momentSum 0 Q (K - 1)`. -/
theorem gPairProg_run_zero {Q K : ℕ} (hQ : 4 ≤ Q) (hK : 2 ≤ K) :
    gPairProg.run ![Q, K, K - 1] ⟨8, by decide⟩ = momentSum 0 Q (K - 1) := by
  have hidx : (⟨8, by decide⟩ : Fin (3 + (1 + 10))) = ⟨3 + 1 + 4, by decide⟩ := rfl
  rw [gPairProg, hidx, ArithSLP.run_call_new_mk _ gPairGivenZProg _ _ (j := 4) (by decide),
    gPairProg_wire_eval]
  exact gPairGivenZProg_run_zero hQ hK

/-- Register `13` of `gPairProg` on `![Q, K, K - 1]` equals `momentSum 2 Q (K - 1)`. -/
theorem gPairProg_run_two {Q K : ℕ} (hQ : 4 ≤ Q) (hK : 2 ≤ K) :
    gPairProg.run ![Q, K, K - 1] ⟨13, by decide⟩ = momentSum 2 Q (K - 1) := by
  have hidx : (⟨13, by decide⟩ : Fin (3 + (1 + 10))) = ⟨3 + 1 + 9, by decide⟩ := rfl
  rw [gPairProg, hidx, ArithSLP.run_call_new_mk _ gPairGivenZProg _ _ (j := 9) (by decide),
    gPairProg_wire_eval]
  exact gPairGivenZProg_run_two hQ hK

/-- Evaluating `(8, 13)` of `gPairProg` on `![Q, K, K - 1]` returns
`(momentSum 0 Q (K - 1), momentSum 2 Q (K - 1))`. -/
theorem gPairProg_evalPair {Q K : ℕ} (hQ : 4 ≤ Q) (hK : 2 ≤ K) :
    gPairProg.evalPair ⟨8, by decide⟩ ⟨13, by decide⟩ ![Q, K, K - 1] =
      (momentSum 0 Q (K - 1), momentSum 2 Q (K - 1)) := by
  rw [ArithSLP.evalPair_def, gPairProg_run_zero hQ hK, gPairProg_run_two hQ hK]

/-- Every division executed by `gPairProg` on `![Q, K, K - 1]` has a positive divisor. -/
theorem gPairProg_safeDiv {Q K : ℕ} (hQ : 4 ≤ Q) :
    gPairProg.SafeDiv ![Q, K, K - 1] := by
  rw [gPairProg, ArithSLP.safeDiv_call_iff, gPairProg_wire_eval]
  exact ⟨by simp, gPairGivenZProg_safeDiv hQ⟩

/-- Every truncated subtraction executed by `gPairProg` on `![Q, K, K - 1]` is exact. -/
theorem gPairProg_exactSub {Q K : ℕ} (hQ : 4 ≤ Q) (hK : 2 ≤ K) :
    gPairProg.ExactSub ![Q, K, K - 1] := by
  rw [gPairProg, ArithSLP.exactSub_call_iff, gPairProg_wire_eval]
  exact ⟨by simp, gPairGivenZProg_exactSub hQ hK⟩

/-- All step values of `gPairProg` on `![Q, K, K - 1]` are bounded above by
`Q ^ K * (2 * Q ^ 2 * K ^ 2)`. -/
theorem gPairProg_maxStepVal_le {Q K : ℕ} (hQ : 4 ≤ Q) (hK : 2 ≤ K) :
    gPairProg.maxStepVal ![Q, K, K - 1] ≤ Q ^ K * (2 * Q ^ 2 * K ^ 2) := by
  rw [gPairProg, ArithSLP.maxStepVal_call, gPairProg_wire_eval]
  have hhead : (ArithSLP.nil.step .pow (.reg 0) (.reg 1)).maxStepVal ![Q, K, K - 1] = Q ^ K := by
    simp
  rw [hhead, max_le_iff]
  exact ⟨Nat.le_mul_of_pos_right _ (by positivity), gPairGivenZProg_maxStepVal_le hQ hK⟩

/-- The 12-operation tail subroutine of `\Gtriple` taking `(Q, u, Z_Q, v, Q_+, z, g_2)` in
registers `0..6` and computing `G_4` in register `18`. -/
def gTripleTailProg : ArithSLP 7 12 :=
  ArithSLP.nil
    |>.step .pow (.reg 1) (.const 5)   -- 7: u_5 = u ^ 5
    |>.step .add (.reg 0) (.const 9)   -- 8: Q9 = Q + 9
    |>.step .mul (.reg 4) (.reg 8)     -- 9: h = Q_+ * Q9
    |>.step .mul (.reg 6) (.reg 6)     -- 10: g2_sq = g_2 * g_2
    |>.step .mul (.const 4) (.reg 3)   -- 11: four_v = 4 * v
    |>.step .tsub (.reg 5) (.reg 4)    -- 12: z_sub = z ∸ Q_+
    |>.step .mul (.reg 11) (.reg 12)   -- 13: prod = four_v * z_sub
    |>.step .add (.reg 13) (.reg 9)    -- 14: inner = prod + h
    |>.step .mul (.reg 0) (.reg 14)    -- 15: q_inner = Q * inner
    |>.step .add (.reg 10) (.reg 15)   -- 16: g_4 = g2_sq + q_inner
    |>.step .mul (.reg 2) (.reg 16)    -- 17: Z_g4 = Z_Q * g_4
    |>.step .div (.reg 17) (.reg 7)    -- 18: G_4 = ⌊Z_g4 / u_5⌋

/-- Canonical input tuple `(Q, u, Z_Q, v, Q_+, z, g_2)` passed from `\Gpair` to
`gTripleTailProg` at `t = K - 1`. -/
def gTripleWireInp (Q K : ℕ) : Fin 7 → ℕ :=
  let u := Q - 1
  let v := u * (K - 1)
  let Qp := Q + 1
  let z := v - 2
  let g₂ := v * z + Qp
  ![Q, u, Q ^ K, v, Qp, z, g₂]

/-- Register `18` of `gTripleTailProg` evaluated on `gTripleWireInp Q K` recovers
`momentSum 4 Q (K - 1)`. -/
theorem gTripleTailProg_run {Q K : ℕ} (hQ : 7 ≤ Q) (hK : 3 ≤ K) :
    gTripleTailProg.run (gTripleWireInp Q K) ⟨18, by decide⟩ = momentSum 4 Q (K - 1) := by
  simpa [gTripleTailProg, gTripleWireInp, ArithSLP.run_snoc_apply] using
    (momentSum_four_eq_div hQ hK).2.symm

/-- Every division executed by `gTripleTailProg` on `gTripleWireInp Q K` has a positive divisor. -/
theorem gTripleTailProg_safeDiv {Q K : ℕ} (hQ : 7 ≤ Q) :
    gTripleTailProg.SafeDiv (gTripleWireInp Q K) := by
  have hu : 0 < Q - 1 := by omega
  simp [gTripleTailProg, gTripleWireInp, ArithSLP.run_snoc_apply, hu]

/-- Every truncated subtraction executed by `gTripleTailProg` on `gTripleWireInp Q K` is exact. -/
theorem gTripleTailProg_exactSub {Q K : ℕ} (hQ : 7 ≤ Q) (hK : 3 ≤ K) :
    gTripleTailProg.ExactSub (gTripleWireInp Q K) := by
  simpa [gTripleTailProg, gTripleWireInp, ArithSLP.run_snoc_apply] using
    (momentSum_four_eq_div hQ hK).1

/-- All step values of `gTripleTailProg` on `gTripleWireInp Q K` are bounded above by
`Q ^ K * (8 * Q ^ 4 * K ^ 4)`. -/
theorem gTripleTailProg_maxStepVal_le {Q K : ℕ} (hQ : 7 ≤ Q) (hK : 3 ≤ K) :
    gTripleTailProg.maxStepVal (gTripleWireInp Q K) ≤ Q ^ K * (8 * Q ^ 4 * K ^ 4) := by
  set u := Q - 1
  set v := u * (K - 1)
  set Qp := Q + 1
  set z := v - 2
  set g₂ := v * z + Qp
  have hQ3_le_QK : Q ^ 3 ≤ Q ^ K := Nat.pow_le_pow_right (by omega) hK
  have h1_le_QK : 1 ≤ Q ^ K := Nat.one_le_pow K Q (by omega)
  have hu_le : u ≤ Q := Nat.sub_le Q 1
  have hv_le : v ≤ Q * K := Nat.mul_le_mul hu_le (Nat.sub_le K 1)
  have hz_le : z ≤ Q * K := (Nat.sub_le _ _).trans hv_le
  have hzsub_le : z - Qp ≤ Q * K := (Nat.sub_le _ _).trans hz_le
  have hQ2_le : Q ^ 2 ≤ Q ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
  have hK2_le : K ^ 2 ≤ K ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
  have hQ2K2_le_4 : Q ^ 2 * K ^ 2 ≤ Q ^ 4 * K ^ 4 := Nat.mul_le_mul hQ2_le hK2_le
  have hQ2_le_4 : Q ^ 2 ≤ Q ^ 4 * K ^ 4 := hQ2_le.trans (Nat.le_mul_of_pos_right _ (by positivity))
  have hg2_le : g₂ ≤ 2 * Q ^ 2 * K ^ 2 := by
    have hvz : v * z ≤ Q ^ 2 * K ^ 2 := by
      calc v * z ≤ (Q * K) * (Q * K) := Nat.mul_le_mul hv_le hz_le
        _ = Q ^ 2 * K ^ 2 := by ring
    have hQp_le : Qp ≤ Q ^ 2 * K ^ 2 := by
      have h1 : Q + 1 ≤ Q ^ 2 := by nlinarith
      exact h1.trans (Nat.le_mul_of_pos_right _ (by positivity))
    dsimp only [g₂]; linarith
  have hg2sq_le : g₂ * g₂ ≤ 4 * Q ^ 4 * K ^ 4 := by
    calc g₂ * g₂ ≤ (2 * Q ^ 2 * K ^ 2) * (2 * Q ^ 2 * K ^ 2) := Nat.mul_le_mul hg2_le hg2_le
      _ = 4 * Q ^ 4 * K ^ 4 := by ring
  have hh_le : Qp * (Q + 9) ≤ 3 * Q ^ 2 := by dsimp only [Qp]; nlinarith
  have h4vz_le : 4 * v * (z - Qp) ≤ 4 * Q ^ 2 * K ^ 2 := by
    calc 4 * v * (z - Qp) ≤ 4 * (Q * K) * (Q * K) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 4 hv_le) hzsub_le
      _ = 4 * Q ^ 2 * K ^ 2 := by ring
  have hinner_le : 4 * v * (z - Qp) + Qp * (Q + 9) ≤ 4 * Q ^ 2 * K ^ 2 + 3 * Q ^ 2 := by linarith
  have hqinner_le : Q * (4 * v * (z - Qp) + Qp * (Q + 9)) ≤ 4 * Q ^ 4 * K ^ 4 := by
    have h1 : Q * (4 * v * (z - Qp) + Qp * (Q + 9)) ≤ Q * (4 * Q ^ 2 * K ^ 2 + 3 * Q ^ 2) :=
      Nat.mul_le_mul_left Q hinner_le
    have h2 : Q * (4 * Q ^ 2 * K ^ 2 + 3 * Q ^ 2) = 4 * Q ^ 3 * K ^ 2 + 3 * Q ^ 3 := by ring
    have ha : 4 * Q ^ 3 * K ^ 2 ≤ Q ^ 4 * K ^ 4 := by
      have h4Q : 4 * Q ^ 3 ≤ Q ^ 4 := by
        rw [show Q ^ 4 = Q * Q ^ 3 by ring]
        exact Nat.mul_le_mul_right _ (by omega)
      calc 4 * Q ^ 3 * K ^ 2 ≤ Q ^ 4 * K ^ 2 := Nat.mul_le_mul_right _ h4Q
        _ ≤ Q ^ 4 * K ^ 4 := Nat.mul_le_mul_left _ hK2_le
    have hb : 3 * Q ^ 3 ≤ Q ^ 4 * K ^ 4 := by
      have h3Q : 3 * Q ^ 3 ≤ Q ^ 4 := by
        rw [show Q ^ 4 = Q * Q ^ 3 by ring]
        exact Nat.mul_le_mul_right _ (by omega)
      exact h3Q.trans (Nat.le_mul_of_pos_right _ (by positivity))
    linarith
  have hg4_le : g₂ * g₂ + Q * (4 * v * (z - Qp) + Qp * (Q + 9)) ≤ 8 * Q ^ 4 * K ^ 4 := by linarith
  have hZg4_le : Q ^ K * (g₂ * g₂ + Q * (4 * v * (z - Qp) + Qp * (Q + 9))) ≤
      Q ^ K * (8 * Q ^ 4 * K ^ 4) := Nat.mul_le_mul_left _ hg4_le
  have hB_le : 8 * Q ^ 4 * K ^ 4 ≤ Q ^ K * (8 * Q ^ 4 * K ^ 4) :=
    Nat.le_mul_of_pos_left _ h1_le_QK
  have hQ2_B : Q ^ 2 ≤ 8 * Q ^ 4 * K ^ 4 := by linarith
  have hu5_le : u ^ 5 ≤ Q ^ K * (8 * Q ^ 4 * K ^ 4) := by
    have h1 : u ^ 5 ≤ Q ^ 5 := Nat.pow_le_pow_left hu_le 5
    have h2 : Q ^ 5 = Q ^ 3 * Q ^ 2 := by ring
    have h3 : Q ^ 3 * Q ^ 2 ≤ Q ^ K * (8 * Q ^ 4 * K ^ 4) := Nat.mul_le_mul hQ3_le_QK hQ2_B
    linarith
  have hQK_le_B : Q * K ≤ 8 * Q ^ 4 * K ^ 4 := by
    have h1 : Q * K ≤ Q ^ 2 * K ^ 2 := by
      calc Q * K ≤ Q * K * (Q * K) := Nat.le_mul_of_pos_right _ (by positivity)
        _ = Q ^ 2 * K ^ 2 := by ring
    linarith
  have hinner_B : 4 * Q ^ 2 * K ^ 2 + 3 * Q ^ 2 ≤ 8 * Q ^ 4 * K ^ 4 := by linarith
  have hQ9_le : Q + 9 ≤ Q ^ 2 := by nlinarith
  have h4v_le : 4 * v ≤ 8 * Q ^ 4 * K ^ 4 := by
    have h1 : 4 * v ≤ 4 * (Q * K) := Nat.mul_le_mul_left 4 hv_le
    have h2 : 4 * (Q * K) ≤ 4 * (Q ^ 2 * K ^ 2) := by
      have : Q * K ≤ Q ^ 2 * K ^ 2 := by
        calc Q * K ≤ Q * K * (Q * K) := Nat.le_mul_of_pos_right _ (by positivity)
          _ = Q ^ 2 * K ^ 2 := by ring
      linarith
    linarith
  simp only [gTripleTailProg, gTripleWireInp, ArithSLP.step_eq_snoc, ArithSLP.maxStepVal_snoc,
    ArithSLP.maxStepVal_nil, Nat.zero_max, max_le_iff]
  repeat' apply And.intro
  all_goals conv_lhs => simp [ArithSLP.run_snoc_apply]
  · exact hu5_le
  · exact hQ9_le.trans (hQ2_B.trans hB_le)
  · exact hh_le.trans (by linarith)
  · exact hg2sq_le.trans (by linarith)
  · exact h4v_le.trans hB_le
  · exact hzsub_le.trans (hQK_le_B.trans hB_le)
  · exact h4vz_le.trans (by linarith)
  · exact hinner_le.trans (hinner_B.trans hB_le)
  · exact hqinner_le.trans (by linarith)
  · exact hg4_le.trans hB_le
  · exact hZg4_le
  · exact (Nat.div_le_self _ _).trans hZg4_le

private lemma gPairGivenZProg_wire_eval (Q K : ℕ) :
    (fun i : Fin 7 ↦
      ((![Operand.reg 0, .reg 4, .reg 3, .reg 5, .reg 6, .reg 9, .reg 11] :
        Fin 7 → Operand (4 + 10)) i).eval (gPairGivenZProg.run ![Q, K, K - 1, Q ^ K])) =
      gTripleWireInp Q K := by
  funext i
  fin_cases i <;> simp [gPairGivenZProg, gTripleWireInp, ArithSLP.run_snoc_apply]

private lemma gPairProg_run_new {Q K : ℕ} (j : ℕ) (hj : j < 10) :
    gPairProg.run ![Q, K, K - 1] ⟨3 + 1 + j, by omega⟩ =
      gPairGivenZProg.run ![Q, K, K - 1, Q ^ K] ⟨4 + j, by omega⟩ := by
  rw [gPairProg, ArithSLP.run_call_new_mk _ gPairGivenZProg _ _ hj, gPairProg_wire_eval]

private lemma gPairProg_wire_eval_triple (Q K : ℕ) :
    (fun i : Fin 7 ↦
      ((![Operand.reg 0, .reg 4, .reg 3, .reg 5, .reg 6, .reg 9, .reg 11] :
        Fin 7 → Operand (3 + 11)) i).eval (gPairProg.run ![Q, K, K - 1])) =
      gTripleWireInp Q K := by
  funext i
  fin_cases i
  · dsimp
    have hidx : (0 : Fin (3 + (1 + 10))) = ⟨0, by decide⟩ := rfl
    rw [gPairProg, hidx, ArithSLP.run_call_old_mk _ gPairGivenZProg _ _ (i := 0) (by decide),
      ArithSLP.run_input _ _ (by decide)]
    rfl
  · dsimp
    have hidx : (4 : Fin (3 + (1 + 10))) = ⟨3 + 1 + 0, by decide⟩ := rfl
    rw [hidx, gPairProg_run_new 0 (by decide)]
    simp [gPairGivenZProg, gTripleWireInp, ArithSLP.run_snoc_apply]
  · dsimp
    have hidx : (3 : Fin (3 + (1 + 10))) = ⟨3, by decide⟩ := rfl
    rw [gPairProg, hidx, ArithSLP.run_call_old_mk _ gPairGivenZProg _ _ (i := 3) (by decide)]
    simp [gTripleWireInp, ArithSLP.run_snoc_apply]
  · dsimp
    have hidx : (5 : Fin (3 + (1 + 10))) = ⟨3 + 1 + 1, by decide⟩ := rfl
    rw [hidx, gPairProg_run_new 1 (by decide)]
    simp [gPairGivenZProg, gTripleWireInp, ArithSLP.run_snoc_apply]
  · dsimp
    have hidx : (6 : Fin (3 + (1 + 10))) = ⟨3 + 1 + 2, by decide⟩ := rfl
    rw [hidx, gPairProg_run_new 2 (by decide)]
    simp [gPairGivenZProg, gTripleWireInp, ArithSLP.run_snoc_apply]
  · dsimp
    have hidx : (9 : Fin (3 + (1 + 10))) = ⟨3 + 1 + 5, by decide⟩ := rfl
    rw [hidx, gPairProg_run_new 5 (by decide)]
    simp [gPairGivenZProg, gTripleWireInp, ArithSLP.run_snoc_apply]
  · dsimp
    have hidx : (11 : Fin (3 + (1 + 10))) = ⟨3 + 1 + 7, by decide⟩ := rfl
    rw [hidx, gPairProg_run_new 7 (by decide)]
    simp [gPairGivenZProg, gTripleWireInp, ArithSLP.run_snoc_apply]

/-- The 22-operation straight-line program `\Gtriple` with precomputed `Z_Q = Q ^ K`, taking
`(Q, K, t, Z_Q)` in registers `0..3` and outputting `(G_0, G_2, G_4)` in registers `8`, `13`, and
`25`. -/
def gTripleGivenZProg : ArithSLP 4 22 :=
  gPairGivenZProg.call gTripleTailProg
    ![.reg 0, .reg 4, .reg 3, .reg 5, .reg 6, .reg 9, .reg 11]

/-- Register `8` of `gTripleGivenZProg` on `![Q, K, K - 1, Q ^ K]` equals
`momentSum 0 Q (K - 1)`. -/
theorem gTripleGivenZProg_run_zero {Q K : ℕ} (hQ : 7 ≤ Q) (hK : 3 ≤ K) :
    gTripleGivenZProg.run ![Q, K, K - 1, Q ^ K] ⟨8, by decide⟩ = momentSum 0 Q (K - 1) := by
  have hidx : (⟨8, by decide⟩ : Fin (4 + (10 + 12))) = ⟨8, by omega⟩ := rfl
  rw [gTripleGivenZProg, hidx, ArithSLP.run_call_old_mk gPairGivenZProg gTripleTailProg _ _
    (i := 8) (by decide)]
  exact gPairGivenZProg_run_zero (by omega) (by omega)

/-- Register `13` of `gTripleGivenZProg` on `![Q, K, K - 1, Q ^ K]` equals
`momentSum 2 Q (K - 1)`. -/
theorem gTripleGivenZProg_run_two {Q K : ℕ} (hQ : 7 ≤ Q) (hK : 3 ≤ K) :
    gTripleGivenZProg.run ![Q, K, K - 1, Q ^ K] ⟨13, by decide⟩ = momentSum 2 Q (K - 1) := by
  have hidx : (⟨13, by decide⟩ : Fin (4 + (10 + 12))) = ⟨13, by omega⟩ := rfl
  rw [gTripleGivenZProg, hidx, ArithSLP.run_call_old_mk gPairGivenZProg gTripleTailProg _ _
    (i := 13) (by decide)]
  exact gPairGivenZProg_run_two (by omega) (by omega)

/-- Register `25` of `gTripleGivenZProg` on `![Q, K, K - 1, Q ^ K]` equals
`momentSum 4 Q (K - 1)`. -/
theorem gTripleGivenZProg_run_four {Q K : ℕ} (hQ : 7 ≤ Q) (hK : 3 ≤ K) :
    gTripleGivenZProg.run ![Q, K, K - 1, Q ^ K] ⟨25, by decide⟩ = momentSum 4 Q (K - 1) := by
  have hidx : (⟨25, by decide⟩ : Fin (4 + (10 + 12))) = ⟨4 + 10 + 11, by decide⟩ := rfl
  rw [gTripleGivenZProg, hidx,
    ArithSLP.run_call_new_mk gPairGivenZProg gTripleTailProg _ _ (j := 11) (by decide),
    gPairGivenZProg_wire_eval]
  exact gTripleTailProg_run hQ hK

/-- Every division executed by `gTripleGivenZProg` on `![Q, K, K - 1, Q ^ K]` has a positive
divisor. -/
theorem gTripleGivenZProg_safeDiv {Q K : ℕ} (hQ : 7 ≤ Q) :
    gTripleGivenZProg.SafeDiv ![Q, K, K - 1, Q ^ K] := by
  rw [gTripleGivenZProg, ArithSLP.safeDiv_call_iff, gPairGivenZProg_wire_eval]
  exact ⟨gPairGivenZProg_safeDiv (by omega), gTripleTailProg_safeDiv hQ⟩

/-- Every truncated subtraction executed by `gTripleGivenZProg` on `![Q, K, K - 1, Q ^ K]` is
exact. -/
theorem gTripleGivenZProg_exactSub {Q K : ℕ} (hQ : 7 ≤ Q) (hK : 3 ≤ K) :
    gTripleGivenZProg.ExactSub ![Q, K, K - 1, Q ^ K] := by
  rw [gTripleGivenZProg, ArithSLP.exactSub_call_iff, gPairGivenZProg_wire_eval]
  exact ⟨gPairGivenZProg_exactSub (by omega) (by omega), gTripleTailProg_exactSub hQ hK⟩

/-- All step values of `gTripleGivenZProg` on `![Q, K, K - 1, Q ^ K]` are bounded above by
`Q ^ K * (8 * Q ^ 4 * K ^ 4)`. -/
theorem gTripleGivenZProg_maxStepVal_le {Q K : ℕ} (hQ : 7 ≤ Q) (hK : 3 ≤ K) :
    gTripleGivenZProg.maxStepVal ![Q, K, K - 1, Q ^ K] ≤ Q ^ K * (8 * Q ^ 4 * K ^ 4) := by
  rw [gTripleGivenZProg, ArithSLP.maxStepVal_call, gPairGivenZProg_wire_eval, max_le_iff]
  have hQ2_le : Q ^ 2 ≤ Q ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
  have hK2_le : K ^ 2 ≤ K ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
  have hpair : gPairGivenZProg.maxStepVal ![Q, K, K - 1, Q ^ K] ≤ Q ^ K * (8 * Q ^ 4 * K ^ 4) := by
    refine (gPairGivenZProg_maxStepVal_le (by omega) (by omega)).trans ?_
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (by omega) hQ2_le) hK2_le)
  exact ⟨hpair, gTripleTailProg_maxStepVal_le hQ hK⟩

/-- The 23-operation straight-line program `\Gtriple(Q, K, t)` taking `(Q, K, t)` in registers
`0, 1, 2` and outputting `(G_0, G_2, G_4)` in registers `8`, `13`, and `25`. -/
def gTripleProg : ArithSLP 3 23 :=
  gPairProg.call gTripleTailProg
    ![.reg 0, .reg 4, .reg 3, .reg 5, .reg 6, .reg 9, .reg 11]

/-- Register `8` of `gTripleProg` on `![Q, K, K - 1]` equals `momentSum 0 Q (K - 1)`. -/
theorem gTripleProg_run_zero {Q K : ℕ} (hQ : 7 ≤ Q) (hK : 3 ≤ K) :
    gTripleProg.run ![Q, K, K - 1] ⟨8, by decide⟩ = momentSum 0 Q (K - 1) := by
  have hidx : (⟨8, by decide⟩ : Fin (3 + (11 + 12))) = ⟨8, by omega⟩ := rfl
  rw [gTripleProg, hidx, ArithSLP.run_call_old_mk gPairProg gTripleTailProg _ _
    (i := 8) (by decide)]
  exact gPairProg_run_zero (by omega) (by omega)

/-- Register `13` of `gTripleProg` on `![Q, K, K - 1]` equals `momentSum 2 Q (K - 1)`. -/
theorem gTripleProg_run_two {Q K : ℕ} (hQ : 7 ≤ Q) (hK : 3 ≤ K) :
    gTripleProg.run ![Q, K, K - 1] ⟨13, by decide⟩ = momentSum 2 Q (K - 1) := by
  have hidx : (⟨13, by decide⟩ : Fin (3 + (11 + 12))) = ⟨13, by omega⟩ := rfl
  rw [gTripleProg, hidx, ArithSLP.run_call_old_mk gPairProg gTripleTailProg _ _
    (i := 13) (by decide)]
  exact gPairProg_run_two (by omega) (by omega)

/-- Register `25` of `gTripleProg` on `![Q, K, K - 1]` equals `momentSum 4 Q (K - 1)`. -/
theorem gTripleProg_run_four {Q K : ℕ} (hQ : 7 ≤ Q) (hK : 3 ≤ K) :
    gTripleProg.run ![Q, K, K - 1] ⟨25, by decide⟩ = momentSum 4 Q (K - 1) := by
  have hidx : (⟨25, by decide⟩ : Fin (3 + (11 + 12))) = ⟨3 + 11 + 11, by decide⟩ := rfl
  rw [gTripleProg, hidx, ArithSLP.run_call_new_mk gPairProg gTripleTailProg _ _
    (j := 11) (by decide), gPairProg_wire_eval_triple]
  exact gTripleTailProg_run hQ hK

/-- Every division executed by `gTripleProg` on `![Q, K, K - 1]` has a positive divisor. -/
theorem gTripleProg_safeDiv {Q K : ℕ} (hQ : 7 ≤ Q) :
    gTripleProg.SafeDiv ![Q, K, K - 1] := by
  rw [gTripleProg, ArithSLP.safeDiv_call_iff, gPairProg_wire_eval_triple]
  exact ⟨gPairProg_safeDiv (by omega), gTripleTailProg_safeDiv hQ⟩

/-- Every truncated subtraction executed by `gTripleProg` on `![Q, K, K - 1]` is exact. -/
theorem gTripleProg_exactSub {Q K : ℕ} (hQ : 7 ≤ Q) (hK : 3 ≤ K) :
    gTripleProg.ExactSub ![Q, K, K - 1] := by
  rw [gTripleProg, ArithSLP.exactSub_call_iff, gPairProg_wire_eval_triple]
  exact ⟨gPairProg_exactSub (by omega) (by omega), gTripleTailProg_exactSub hQ hK⟩

/-- All step values of `gTripleProg` on `![Q, K, K - 1]` are bounded above by
`Q ^ K * (8 * Q ^ 4 * K ^ 4)`. -/
theorem gTripleProg_maxStepVal_le {Q K : ℕ} (hQ : 7 ≤ Q) (hK : 3 ≤ K) :
    gTripleProg.maxStepVal ![Q, K, K - 1] ≤ Q ^ K * (8 * Q ^ 4 * K ^ 4) := by
  rw [gTripleProg, ArithSLP.maxStepVal_call, gPairProg_wire_eval_triple, max_le_iff]
  have hQ2_le : Q ^ 2 ≤ Q ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
  have hK2_le : K ^ 2 ≤ K ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
  have hpair : gPairProg.maxStepVal ![Q, K, K - 1] ≤ Q ^ K * (8 * Q ^ 4 * K ^ 4) := by
    refine (gPairProg_maxStepVal_le (by omega) (by omega)).trans ?_
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (by omega) hQ2_le) hK2_le)
  exact ⟨hpair, gTripleTailProg_maxStepVal_le hQ hK⟩

/-! ### Section 4.2: Arithmetic Hamming weight `\mathsf H(m)` and `\mathsf H(m, e)` -/

/-- The shared 21-operation Hamming-weight core (`H2` + `H3`) taking `(α, π, e)` in registers
`0, 1, 2` and computing `ν` in register `23`. -/
def hwCoreProg : ArithSLP 3 21 :=
  ArithSLP.nil
    |>.step .mul (.reg 0) (.reg 1)     -- 3: γ = α * π
    |>.step .add (.reg 3) (.reg 0)     -- 4: γ + α
    |>.step .add (.reg 4) (.reg 1)     -- 5: γ + α + π
    |>.step .mul (.reg 3) (.reg 5)     -- 6: γ * (γ + α + π)
    |>.step .pow (.const 2) (.reg 6)   -- 7: N_g = 2 ^ (γ * (γ + α + π))
    |>.step .mul (.reg 3) (.reg 0)     -- 8: γ * α
    |>.step .pow (.const 2) (.reg 8)   -- 9: 2 ^ (γ * α)
    |>.step .tsub (.reg 9) (.const 1)  -- 10: 2 ^ (γ * α) ∸ 1
    |>.step .mul (.reg 3) (.reg 1)     -- 11: γ * π
    |>.step .pow (.const 2) (.reg 11)  -- 12: 2 ^ (γ * π)
    |>.step .tsub (.reg 12) (.const 1) -- 13: 2 ^ (γ * π) ∸ 1
    |>.step .mul (.reg 10) (.reg 13)   -- 14: D_g = (2 ^ (γ * α) ∸ 1) * (2 ^ (γ * π) ∸ 1)
    |>.step .div (.reg 7) (.reg 14)    -- 15: q_g = ⌊N_g / D_g⌋
    |>.step .pow (.const 2) (.reg 3)   -- 16: z_g = 2 ^ γ
    |>.step .mod (.reg 15) (.reg 16)   -- 17: r_g = q_g mod z_g
    |>.step .tsub (.reg 17) (.const 1) -- 18: g = r_g ∸ 1
    |>.step .tsub (.reg 1) (.const 1)  -- 19: u = π ∸ 1
    |>.step .mul (.reg 19) (.reg 19)   -- 20: u_2 = u * u
    |>.step .pow (.reg 18) (.reg 2)    -- 21: g ^ e
    |>.step .mod (.reg 21) (.reg 20)   -- 22: (g ^ e) mod u_2
    |>.step .div (.reg 22) (.reg 19)   -- 23: ⌊((g ^ e) mod u_2) / u⌋

/-- Register `23` of `hwCoreProg` evaluated on `![α, π, e]` extracts `ν` whenever `1 ≤ α`,
`2 ≤ e`, `π = 2 ^ e`, `Nat.gcd α π = 2 ^ ν`, and `ν < e`. -/
theorem hwCoreProg_run {α π e ν : ℕ} (hα : 1 ≤ α) (he : 2 ≤ e) (hπ : π = 2 ^ e)
    (hgcd : Nat.gcd α π = 2 ^ ν) (hν : ν < e) :
    hwCoreProg.run ![α, π, e] ⟨23, by decide⟩ = ν := by
  have hπ4 : 4 ≤ π := by
    rw [hπ]
    exact le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) he)
  have hgcd_term := (gcd_eq_arith_term hα (by omega : 1 ≤ π) (by nlinarith)).2
  rw [hgcd] at hgcd_term
  have hval := valuation_extract_eq he hν
  have hgoal :
      ((2 ^ (α * π * (α * π + α + π)) / ((2 ^ (α * π * α) - 1) * (2 ^ (α * π * π) - 1)) %
          2 ^ (α * π) - 1) ^ e % ((π - 1) * (π - 1))) / (π - 1) = ν := by
    rw [← sq (π - 1), ← hgcd_term, hπ]
    exact hval
  simpa [hwCoreProg, ArithSLP.run_snoc_apply] using hgoal

/-- Evaluating `hwCoreProg` at output register `23` on `![α, π, e]` yields `ν`. -/
theorem hwCoreProg_evalAt {α π e ν : ℕ} (hα : 1 ≤ α) (he : 2 ≤ e) (hπ : π = 2 ^ e)
    (hgcd : Nat.gcd α π = 2 ^ ν) (hν : ν < e) :
    hwCoreProg.evalAt ⟨23, by decide⟩ ![α, π, e] = ν :=
  hwCoreProg_run hα he hπ hgcd hν

/-- Every division and remainder executed by `hwCoreProg` on `![α, π, e]` has a positive
divisor when `1 ≤ α`, `2 ≤ e`, and `π = 2 ^ e`. -/
theorem hwCoreProg_safeDiv {α π e : ℕ} (hα : 1 ≤ α) (he : 2 ≤ e) (hπ : π = 2 ^ e) :
    hwCoreProg.SafeDiv ![α, π, e] := by
  have hπ4 : 4 ≤ π := by
    rw [hπ]
    exact le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) he)
  have hγ : 4 ≤ α * π := by nlinarith
  have hga : 1 ≤ α * π * α := Nat.mul_pos (by omega) hα
  have hgπ : 1 ≤ α * π * π := Nat.mul_pos (by omega) (by omega)
  have h1 : 1 < 2 ^ (α * π * α) :=
    lt_of_lt_of_le (by decide : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by decide) hga)
  have h2 : 1 < 2 ^ (α * π * π) :=
    lt_of_lt_of_le (by decide : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by decide) hgπ)
  have hd1 : 0 < 2 ^ (α * π * α) - 1 := by omega
  have hd2 : 0 < 2 ^ (α * π * π) - 1 := by omega
  have hu : 0 < π - 1 := by omega
  simp [hwCoreProg, ArithSLP.run_snoc_apply, hd1, hd2, hu]

/-- Every truncated subtraction executed by `hwCoreProg` on `![α, π, e]` is exact when `1 ≤ α`,
`2 ≤ e`, and `π = 2 ^ e`. -/
theorem hwCoreProg_exactSub {α π e : ℕ} (hα : 1 ≤ α) (he : 2 ≤ e) (hπ : π = 2 ^ e) :
    hwCoreProg.ExactSub ![α, π, e] := by
  have hπ4 : 4 ≤ π := by
    rw [hπ]
    exact le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) he)
  have hr := (gcd_eq_arith_term hα (by omega : 1 ≤ π) (by nlinarith)).1
  have hπ1 : 1 ≤ π := by omega
  have hp1 : 1 ≤ 2 ^ (α * π * α) := Nat.one_le_pow _ 2 (by decide)
  have hp2 : 1 ≤ 2 ^ (α * π * π) := Nat.one_le_pow _ 2 (by decide)
  simpa [hwCoreProg, ArithSLP.run_snoc_apply, hp1, hp2, hπ1] using hr

/-- The maximum intermediate step value of `hwCoreProg` on `![α, π, e]` equals
`2 ^ (α * π * (α * π + α + π))` whenever `1 ≤ α`, `2 ≤ e`, and `π = 2 ^ e`. -/
theorem hwCoreProg_maxStepVal_eq {α π e : ℕ} (hα : 1 ≤ α) (he : 2 ≤ e) (hπ : π = 2 ^ e) :
    hwCoreProg.maxStepVal ![α, π, e] = 2 ^ (α * π * (α * π + α + π)) := by
  have hπ4 : 4 ≤ π := by
    rw [hπ]
    exact le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) he)
  set γ := α * π
  set E := γ * (γ + α + π)
  have hγ4 : 4 ≤ γ := by dsimp only [γ]; nlinarith
  have hγ_le_E : γ ≤ E := Nat.le_mul_of_pos_right _ (by omega)
  have hga_le_E : γ * α ≤ E := Nat.mul_le_mul_left γ (by omega)
  have hgπ_le_E : γ * π ≤ E := Nat.mul_le_mul_left γ (by omega)
  have he_lt_π : e < π := by rw [hπ]; exact Nat.lt_two_pow_self
  have hge_le_E : γ * e ≤ E := Nat.mul_le_mul_left γ (by omega)
  have h2e_le_E : 2 * e ≤ E := by
    have h1 : 2 * e ≤ 2 * π := by omega
    have h2 : 2 * π ≤ γ * π := Nat.mul_le_mul_right π (by omega)
    exact h1.trans (h2.trans hgπ_le_E)
  have hE_lt : E < 2 ^ E := Nat.lt_two_pow_self
  have hγ_lt : γ < 2 ^ E := lt_of_le_of_lt hγ_le_E hE_lt
  have hga_lt : γ * α < 2 ^ E := lt_of_le_of_lt hga_le_E hE_lt
  have hgπ_lt : γ * π < 2 ^ E := lt_of_le_of_lt hgπ_le_E hE_lt
  have hpow_ga : 2 ^ (γ * α) ≤ 2 ^ E := Nat.pow_le_pow_right (by decide) hga_le_E
  have hpow_gπ : 2 ^ (γ * π) ≤ 2 ^ E := Nat.pow_le_pow_right (by decide) hgπ_le_E
  have hpow_γ : 2 ^ γ ≤ 2 ^ E := Nat.pow_le_pow_right (by decide) hγ_le_E
  have hD_le : (2 ^ (γ * α) - 1) * (2 ^ (γ * π) - 1) ≤ 2 ^ E := by
    calc (2 ^ (γ * α) - 1) * (2 ^ (γ * π) - 1)
        ≤ 2 ^ (γ * α) * 2 ^ (γ * π) := Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
      _ = 2 ^ (γ * α + γ * π) := (pow_add 2 _ _).symm
      _ ≤ 2 ^ E := Nat.pow_le_pow_right (by decide) (by dsimp only [E]; nlinarith)
  have hge_pow : ((((2 ^ E / ((2 ^ (γ * α) - 1) * (2 ^ (γ * π) - 1))) % 2 ^ γ) - 1)) ^ e ≤
      2 ^ E := by
    have hr_lt : (2 ^ E / ((2 ^ (γ * α) - 1) * (2 ^ (γ * π) - 1))) % 2 ^ γ < 2 ^ γ :=
      Nat.mod_lt _ (by positivity)
    have hg_le : ((2 ^ E / ((2 ^ (γ * α) - 1) * (2 ^ (γ * π) - 1))) % 2 ^ γ) - 1 ≤ 2 ^ γ :=
      (Nat.sub_le _ _).trans hr_lt.le
    calc (((2 ^ E / ((2 ^ (γ * α) - 1) * (2 ^ (γ * π) - 1))) % 2 ^ γ) - 1) ^ e
        ≤ (2 ^ γ) ^ e := Nat.pow_le_pow_left hg_le e
      _ = 2 ^ (γ * e) := (pow_mul 2 γ e).symm
      _ ≤ 2 ^ E := Nat.pow_le_pow_right (by decide) hge_le_E
  have hu2_le : (π - 1) * (π - 1) ≤ 2 ^ E := by
    have h1 : (π - 1) * (π - 1) ≤ π ^ 2 := by
      rw [sq]
      exact Nat.mul_le_mul (Nat.sub_le π 1) (Nat.sub_le π 1)
    have h2 : π ^ 2 = 2 ^ (2 * e) := by rw [hπ, ← pow_mul, mul_comm]
    have h3 : 2 ^ (2 * e) ≤ 2 ^ E := Nat.pow_le_pow_right (by decide) h2e_le_E
    omega
  have hγα_lt : γ + α ≤ 2 ^ E :=
    le_trans (by omega : γ + α ≤ γ + α + π)
      (le_trans (Nat.le_mul_of_pos_left _ (by omega : 1 ≤ γ)) hE_lt.le)
  have hγαπ_lt : γ + α + π ≤ 2 ^ E :=
    le_trans (Nat.le_mul_of_pos_left _ (by omega : 1 ≤ γ)) hE_lt.le
  have hπ_lt : π ≤ 2 ^ E := le_trans (by omega : π ≤ γ + α + π) hγαπ_lt
  have hle : hwCoreProg.maxStepVal ![α, π, e] ≤ 2 ^ E := by
    simp only [hwCoreProg, ArithSLP.step_eq_snoc, ArithSLP.maxStepVal_snoc, ArithSLP.maxStepVal_nil,
      Nat.zero_max, max_le_iff]
    repeat' apply And.intro
    all_goals conv_lhs => simp [ArithSLP.run_snoc_apply]
    · exact hγ_lt.le
    · exact hγα_lt
    · exact hγαπ_lt
    · exact hE_lt.le
    · exact hga_lt.le
    · exact hpow_ga
    · exact (Nat.sub_le _ _).trans hpow_ga
    · exact hgπ_lt.le
    · exact hpow_gπ
    · exact (Nat.sub_le _ _).trans hpow_gπ
    · exact hD_le
    · exact Nat.div_le_self _ _
    · exact hpow_γ
    · exact (Nat.mod_le _ _).trans (Nat.div_le_self _ _)
    · exact (Nat.sub_le _ _).trans ((Nat.mod_le _ _).trans (Nat.div_le_self _ _))
    · exact (Nat.sub_le _ _).trans hπ_lt
    · exact hu2_le
    · exact hge_pow
    · exact (Nat.mod_le _ _).trans hge_pow
    · exact (Nat.div_le_self _ _).trans ((Nat.mod_le _ _).trans hge_pow)
  have hge : 2 ^ E ≤ hwCoreProg.maxStepVal ![α, π, e] := by
    have hrun : hwCoreProg.run ![α, π, e] ⟨7, by decide⟩ ≤ hwCoreProg.maxStepVal ![α, π, e] :=
      hwCoreProg.le_maxStepVal_run ![α, π, e] ⟨4, by decide⟩
    have hval : hwCoreProg.run ![α, π, e] ⟨7, by decide⟩ = 2 ^ E := by
      simp [hwCoreProg, ArithSLP.run_snoc_apply]
      rfl
    exact hval ▸ hrun
  exact le_antisymm hle hge

/-- Upper bound `hwCoreProg.maxStepVal ![α, π, e] ≤ 2 ^ (α * π * (α * π + α + π))`. -/
theorem hwCoreProg_maxStepVal_le {α π e : ℕ} (hα : 1 ≤ α) (he : 2 ≤ e) (hπ : π = 2 ^ e) :
    hwCoreProg.maxStepVal ![α, π, e] ≤ 2 ^ (α * π * (α * π + α + π)) :=
  (hwCoreProg_maxStepVal_eq hα he hπ).le

/-- Exponent bound `α * π * (α * π + α + π) < 2 ^ (4 * e + 1)` whenever `α < π = 2 ^ e` and
`1 ≤ e`. -/
theorem hwCoreProg_exp_lt {α π e : ℕ} (hαπ : α < π) (he : 1 ≤ e) (hπ : π = 2 ^ e) :
    α * π * (α * π + α + π) < 2 ^ (4 * e + 1) := by
  have hπ2 : 2 ≤ π := by
    rw [hπ]
    exact le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) he)
  have h1 : α * π < π ^ 2 := by nlinarith
  have h2 : α * π + α + π < 2 * π ^ 2 := by nlinarith
  have h3 : α * π * (α * π + α + π) < 2 * π ^ 4 := by
    calc α * π * (α * π + α + π)
        < π ^ 2 * (2 * π ^ 2) := Nat.mul_lt_mul_of_lt_of_lt h1 h2
      _ = 2 * π ^ 4 := by ring
  have h4 : 2 * π ^ 4 = 2 ^ (4 * e + 1) := by
    rw [hπ, ← pow_mul, mul_comm e 4, pow_succ']
  omega

/-- Exponential height bound `hwCoreProg.maxStepVal ![α, π, e] ≤ 2 ^ (2 ^ (4 * e + 1) - 1)` when
`1 ≤ α < π = 2 ^ e` and `2 ≤ e`. -/
theorem hwCoreProg_maxStepVal_le_exp {α π e : ℕ} (hα : 1 ≤ α) (hαπ : α < π) (he : 2 ≤ e)
    (hπ : π = 2 ^ e) :
    hwCoreProg.maxStepVal ![α, π, e] ≤ 2 ^ (2 ^ (4 * e + 1) - 1) := by
  rw [hwCoreProg_maxStepVal_eq hα he hπ]
  have hexp := hwCoreProg_exp_lt hαπ (by omega) hπ
  exact Nat.pow_le_pow_right (by decide) (Nat.le_pred_of_lt hexp)

/-- Binary digit-length bound `bitLen (hwCoreProg.maxStepVal ![α, π, e]) ≤ 2 ^ (4 * e + 1)` when
`1 ≤ α < π = 2 ^ e` and `2 ≤ e`. -/
theorem hwCoreProg_bitLen_maxStepVal_le {α π e : ℕ} (hα : 1 ≤ α) (hαπ : α < π) (he : 2 ≤ e)
    (hπ : π = 2 ^ e) :
    bitLen (hwCoreProg.maxStepVal ![α, π, e]) ≤ 2 ^ (4 * e + 1) := by
  rw [hwCoreProg_maxStepVal_eq hα he hπ, bitLen_two_pow]
  exact hwCoreProg_exp_lt hαπ (by omega) hπ

/-- The 7-operation binomial-residue prefix (`H1`) for the default Hamming-weight program
`\mathsf H(m)`, taking `m` in register `0` and computing `a = 2 * m` (reg `1`), `L = 2 ^ a`
(reg `2`), and `α = ⌊(L + 1) ^ a / L ^ m⌋ mod L` (reg `7`). -/
def hwDefaultHeadProg : ArithSLP 1 7 :=
  ArithSLP.nil
    |>.step .mul (.const 2) (.reg 0)  -- 1: a = 2 * m
    |>.step .pow (.const 2) (.reg 1)  -- 2: L = 2 ^ a
    |>.step .add (.reg 2) (.const 1)  -- 3: L1 = L + 1
    |>.step .pow (.reg 3) (.reg 1)    -- 4: num = L1 ^ a
    |>.step .pow (.reg 2) (.reg 0)    -- 5: den = L ^ m
    |>.step .div (.reg 4) (.reg 5)    -- 6: q = ⌊num / den⌋
    |>.step .mod (.reg 6) (.reg 2)    -- 7: α = q mod L

/-- The 8-operation binomial-residue prefix (`H1`) for the parameterized Hamming-weight program
`\mathsf H(m, e)`, taking `(m, e)` in registers `0, 1` and computing `a = 2 * m` (reg `2`),
`L = 2 ^ a` (reg `3`), `π = 2 ^ e` (reg `4`), and `α = ⌊(L + 1) ^ a / L ^ m⌋ mod π` (reg `9`). -/
def hwParamHeadProg : ArithSLP 2 8 :=
  ArithSLP.nil
    |>.step .mul (.const 2) (.reg 0)  -- 2: a = 2 * m
    |>.step .pow (.const 2) (.reg 2)  -- 3: L = 2 ^ a
    |>.step .pow (.const 2) (.reg 1)  -- 4: π = 2 ^ e
    |>.step .add (.reg 3) (.const 1)  -- 5: L1 = L + 1
    |>.step .pow (.reg 5) (.reg 2)    -- 6: num = L1 ^ a
    |>.step .pow (.reg 3) (.reg 0)    -- 7: den = L ^ m
    |>.step .div (.reg 6) (.reg 7)    -- 8: q = ⌊num / den⌋
    |>.step .mod (.reg 8) (.reg 4)    -- 9: α = q mod π

/-- The 28-operation default Hamming-weight program `\mathsf H(m)` taking `m` in register `0` and
outputting `m.popcount` in register `28`. -/
def hwDefaultProg : ArithSLP 1 28 :=
  hwDefaultHeadProg.call hwCoreProg ![.reg 7, .reg 2, .reg 1]

/-- The 29-operation parameterized Hamming-weight program `\mathsf H(m, e)` taking `(m, e)` in
registers `0, 1` and outputting `m.popcount` in register `30`. -/
def hwParamProg : ArithSLP 2 29 :=
  hwParamHeadProg.call hwCoreProg ![.reg 9, .reg 4, .reg 1]

private lemma hwDefaultHeadProg_wire_eval (m : ℕ) (hm : 1 ≤ m) :
    (fun i : Fin 3 ↦
      ((![Operand.reg 7, .reg 2, .reg 1] : Fin 3 → Operand (1 + 7)) i).eval
        (hwDefaultHeadProg.run ![m])) =
      ![Nat.choose (2 * m) m % 2 ^ (2 * m), 2 ^ (2 * m), 2 * m] := by
  have hchoose := (choose_two_mul_mod_eq_div_mod hm le_rfl (dvd_refl (2 ^ (2 * m)))).symm
  funext i
  fin_cases i <;> simp [hwDefaultHeadProg, ArithSLP.run_snoc_apply, hchoose]

private lemma hwParamHeadProg_wire_eval {m e : ℕ} (hm : 1 ≤ m) (he2 : e ≤ 2 * m) :
    (fun i : Fin 3 ↦
      ((![Operand.reg 9, .reg 4, .reg 1] : Fin 3 → Operand (2 + 8)) i).eval
        (hwParamHeadProg.run ![m, e])) =
      ![Nat.choose (2 * m) m % 2 ^ e, 2 ^ e, e] := by
  have hdvd : 2 ^ e ∣ 2 ^ (2 * m) := Nat.pow_dvd_pow 2 he2
  have hchoose := (choose_two_mul_mod_eq_div_mod hm le_rfl hdvd).symm
  funext i
  fin_cases i <;> simp [hwParamHeadProg, ArithSLP.run_snoc_apply, hchoose]

private lemma hwDefaultHeadProg_maxStepVal_le {m : ℕ} (hm : 1 ≤ m) :
    hwDefaultHeadProg.maxStepVal ![m] ≤ (2 ^ (2 * m) + 1) ^ (2 * m) := by
  set L := 2 ^ (2 * m)
  set P := (L + 1) ^ (2 * m)
  have hm_lt : 2 * m < L := Nat.lt_two_pow_self
  have hL_le : L ≤ P := (Nat.le_succ L).trans (Nat.le_self_pow (by omega) (L + 1))
  have hL1_le : L + 1 ≤ P := Nat.le_self_pow (by omega) (L + 1)
  have hden_le : L ^ m ≤ P :=
    (Nat.pow_le_pow_left (Nat.le_succ L) m).trans (Nat.pow_le_pow_right (by omega) (by omega))
  simp only [hwDefaultHeadProg, ArithSLP.step_eq_snoc, ArithSLP.maxStepVal_snoc,
    ArithSLP.maxStepVal_nil, Nat.zero_max, max_le_iff]
  repeat' apply And.intro
  all_goals conv_lhs => simp [ArithSLP.run_snoc_apply]
  · exact hm_lt.le.trans hL_le
  · exact hL_le
  · exact hL1_le
  · exact hden_le
  · exact Nat.div_le_self _ _
  · exact (Nat.mod_le _ _).trans (Nat.div_le_self _ _)

private lemma hwParamHeadProg_maxStepVal_le {m e : ℕ} (hm : 1 ≤ m) (he2 : e ≤ 2 * m) :
    hwParamHeadProg.maxStepVal ![m, e] ≤ (2 ^ (2 * m) + 1) ^ (2 * m) := by
  set L := 2 ^ (2 * m)
  set P := (L + 1) ^ (2 * m)
  have hm_lt : 2 * m < L := Nat.lt_two_pow_self
  have hL_le : L ≤ P := (Nat.le_succ L).trans (Nat.le_self_pow (by omega) (L + 1))
  have hπ_le : 2 ^ e ≤ P := (Nat.pow_le_pow_right (by decide) he2).trans hL_le
  have hL1_le : L + 1 ≤ P := Nat.le_self_pow (by omega) (L + 1)
  have hden_le : L ^ m ≤ P :=
    (Nat.pow_le_pow_left (Nat.le_succ L) m).trans (Nat.pow_le_pow_right (by omega) (by omega))
  simp only [hwParamHeadProg, ArithSLP.step_eq_snoc, ArithSLP.maxStepVal_snoc,
    ArithSLP.maxStepVal_nil, Nat.zero_max, max_le_iff]
  repeat' apply And.intro
  all_goals conv_lhs => simp [ArithSLP.run_snoc_apply]
  · exact hm_lt.le.trans hL_le
  · exact hL_le
  · exact hπ_le
  · exact hL1_le
  · exact hden_le
  · exact Nat.div_le_self _ _
  · exact (Nat.mod_le _ _).trans (Nat.div_le_self _ _)

private lemma hwDefault_choose_pos {m : ℕ} (hm : 1 ≤ m) :
    m.popcount < 2 * m ∧
      0 < Nat.choose (2 * m) m % 2 ^ (2 * m) ∧
      Nat.gcd (Nat.choose (2 * m) m % 2 ^ (2 * m)) (2 ^ (2 * m)) = 2 ^ m.popcount := by
  have hpc_pos : 0 < m.popcount := Nat.popcount_pos_iff.mpr (by omega)
  have hpc_le : m.popcount ≤ m := Nat.popcount_le_self m
  have he1 : m.popcount < 2 * m := by omega
  obtain ⟨hpos, hgcd⟩ := gcd_choose_mod_two_pow hm he1
  exact ⟨he1, hpos, hgcd⟩

/-- Register `28` of `hwDefaultProg` evaluated on `![m]` equals `m.popcount` for `1 ≤ m`. -/
theorem hwDefaultProg_run {m : ℕ} (hm : 1 ≤ m) :
    hwDefaultProg.run ![m] ⟨28, by decide⟩ = m.popcount := by
  obtain ⟨he1, hpos, hgcd⟩ := hwDefault_choose_pos hm
  have he2 : 2 ≤ 2 * m := by omega
  have hidx : (⟨28, by decide⟩ : Fin (1 + (7 + 21))) = ⟨1 + 7 + 20, by decide⟩ := rfl
  rw [hwDefaultProg, hidx, ArithSLP.run_call_new_mk hwDefaultHeadProg hwCoreProg _ _
    (j := 20) (by decide), hwDefaultHeadProg_wire_eval m hm]
  exact hwCoreProg_run hpos he2 rfl hgcd he1

/-- Evaluating `hwDefaultProg` at output register `28` on `![m]` yields `m.popcount`. -/
theorem hwDefaultProg_evalAt {m : ℕ} (hm : 1 ≤ m) :
    hwDefaultProg.evalAt ⟨28, by decide⟩ ![m] = m.popcount :=
  hwDefaultProg_run hm

/-- Every division and remainder executed by `hwDefaultProg` on `![m]` has a positive divisor. -/
theorem hwDefaultProg_safeDiv {m : ℕ} (hm : 1 ≤ m) :
    hwDefaultProg.SafeDiv ![m] := by
  obtain ⟨-, hpos, -⟩ := hwDefault_choose_pos hm
  rw [hwDefaultProg, ArithSLP.safeDiv_call_iff, hwDefaultHeadProg_wire_eval m hm]
  refine ⟨?_, hwCoreProg_safeDiv hpos (by omega) rfl⟩
  simp [hwDefaultHeadProg, ArithSLP.run_snoc_apply]

/-- Every truncated subtraction executed by `hwDefaultProg` on `![m]` is exact. -/
theorem hwDefaultProg_exactSub {m : ℕ} (hm : 1 ≤ m) :
    hwDefaultProg.ExactSub ![m] := by
  obtain ⟨-, hpos, -⟩ := hwDefault_choose_pos hm
  rw [hwDefaultProg, ArithSLP.exactSub_call_iff, hwDefaultHeadProg_wire_eval m hm]
  exact ⟨by simp [hwDefaultHeadProg], hwCoreProg_exactSub hpos (by omega) rfl⟩

/-- Binary digit-length bound for the default Hamming-weight program:
`bitLen (hwDefaultProg.maxStepVal ![m]) ≤ 2 ^ (8 * m + 1)` for `1 ≤ m`. -/
theorem hwDefaultProg_bitLen_maxStepVal_le {m : ℕ} (hm : 1 ≤ m) :
    bitLen (hwDefaultProg.maxStepVal ![m]) ≤ 2 ^ (8 * m + 1) := by
  obtain ⟨-, hpos, -⟩ := hwDefault_choose_pos hm
  rw [hwDefaultProg, ArithSLP.maxStepVal_call, hwDefaultHeadProg_wire_eval m hm, bitLen_max,
    max_le_iff]
  have hhead : bitLen (hwDefaultHeadProg.maxStepVal ![m]) ≤ 2 ^ (8 * m + 1) := by
    have h1 := bitLen_le_bitLen (hwDefaultHeadProg_maxStepVal_le hm)
    rw [bitLen_two_pow_add_one_pow_two_mul hm] at h1
    have h2 : 2 * m < 2 ^ (2 * m) := Nat.lt_two_pow_self
    have h3 : 4 * m ^ 2 < 2 ^ (4 * m) := by
      calc 4 * m ^ 2 = (2 * m) ^ 2 := by ring
        _ < (2 ^ (2 * m)) ^ 2 := Nat.pow_lt_pow_left h2 (by decide)
        _ = 2 ^ (4 * m) := by rw [← pow_mul, show 2 * m * 2 = 4 * m by ring]
    have h4 : 2 ^ (4 * m) ≤ 2 ^ (8 * m + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hcore := hwCoreProg_bitLen_maxStepVal_le hpos (Nat.mod_lt _ (by positivity))
    (by omega : 2 ≤ 2 * m) rfl
  rw [show 4 * (2 * m) + 1 = 8 * m + 1 by ring] at hcore
  exact ⟨hhead, hcore⟩

/-- Register `30` of `hwParamProg` evaluated on `![m, e]` equals `m.popcount` whenever `1 ≤ m` and
`m.popcount < e ≤ 2 * m`. -/
theorem hwParamProg_run {m e : ℕ} (hm : 1 ≤ m) (he1 : m.popcount < e) (he2 : e ≤ 2 * m) :
    hwParamProg.run ![m, e] ⟨30, by decide⟩ = m.popcount := by
  have hpc_pos : 0 < m.popcount := Nat.popcount_pos_iff.mpr (by omega)
  have he_ge2 : 2 ≤ e := by omega
  obtain ⟨hpos, hgcd⟩ := gcd_choose_mod_two_pow hm he1
  have hidx : (⟨30, by decide⟩ : Fin (2 + (8 + 21))) = ⟨2 + 8 + 20, by decide⟩ := rfl
  rw [hwParamProg, hidx, ArithSLP.run_call_new_mk hwParamHeadProg hwCoreProg _ _
    (j := 20) (by decide), hwParamHeadProg_wire_eval hm he2]
  exact hwCoreProg_run hpos he_ge2 rfl hgcd he1

/-- Evaluating `hwParamProg` at output register `30` on `![m, e]` yields `m.popcount`. -/
theorem hwParamProg_evalAt {m e : ℕ} (hm : 1 ≤ m) (he1 : m.popcount < e) (he2 : e ≤ 2 * m) :
    hwParamProg.evalAt ⟨30, by decide⟩ ![m, e] = m.popcount :=
  hwParamProg_run hm he1 he2

/-- Every division and remainder executed by `hwParamProg` on `![m, e]` has a positive divisor. -/
theorem hwParamProg_safeDiv {m e : ℕ} (hm : 1 ≤ m) (he1 : m.popcount < e) (he2 : e ≤ 2 * m) :
    hwParamProg.SafeDiv ![m, e] := by
  have hpc_pos : 0 < m.popcount := Nat.popcount_pos_iff.mpr (by omega)
  have he_ge2 : 2 ≤ e := by omega
  obtain ⟨hpos, -⟩ := gcd_choose_mod_two_pow hm he1
  rw [hwParamProg, ArithSLP.safeDiv_call_iff, hwParamHeadProg_wire_eval hm he2]
  refine ⟨?_, hwCoreProg_safeDiv hpos he_ge2 rfl⟩
  simp [hwParamHeadProg, ArithSLP.run_snoc_apply]

/-- Every truncated subtraction executed by `hwParamProg` on `![m, e]` is exact. -/
theorem hwParamProg_exactSub {m e : ℕ} (hm : 1 ≤ m) (he1 : m.popcount < e) (he2 : e ≤ 2 * m) :
    hwParamProg.ExactSub ![m, e] := by
  have hpc_pos : 0 < m.popcount := Nat.popcount_pos_iff.mpr (by omega)
  have he_ge2 : 2 ≤ e := by omega
  obtain ⟨hpos, -⟩ := gcd_choose_mod_two_pow hm he1
  rw [hwParamProg, ArithSLP.exactSub_call_iff, hwParamHeadProg_wire_eval hm he2]
  exact ⟨by simp [hwParamHeadProg], hwCoreProg_exactSub hpos he_ge2 rfl⟩

/-- Binary digit-length bound for the parameterized Hamming-weight program:
`bitLen (hwParamProg.maxStepVal ![m, e]) ≤ max (4 * m ^ 2 + 1) (2 ^ (4 * e + 1))`. -/
theorem hwParamProg_bitLen_maxStepVal_le {m e : ℕ} (hm : 1 ≤ m) (he1 : m.popcount < e)
    (he2 : e ≤ 2 * m) :
    bitLen (hwParamProg.maxStepVal ![m, e]) ≤ max (4 * m ^ 2 + 1) (2 ^ (4 * e + 1)) := by
  have hpc_pos : 0 < m.popcount := Nat.popcount_pos_iff.mpr (by omega)
  have he_ge2 : 2 ≤ e := by omega
  obtain ⟨hpos, -⟩ := gcd_choose_mod_two_pow hm he1
  rw [hwParamProg, ArithSLP.maxStepVal_call, hwParamHeadProg_wire_eval hm he2, bitLen_max]
  have hhead : bitLen (hwParamHeadProg.maxStepVal ![m, e]) ≤ 4 * m ^ 2 + 1 := by
    have h1 := bitLen_le_bitLen (hwParamHeadProg_maxStepVal_le hm he2)
    rwa [bitLen_two_pow_add_one_pow_two_mul hm] at h1
  have hcore := hwCoreProg_bitLen_maxStepVal_le hpos (Nat.mod_lt _ (by positivity)) he_ge2 rfl
  exact max_le_max hhead hcore

/-- When `2 ^ (4 * e + 1) ≤ 4 * m ^ 2`, the binomial-extraction term dominates and
`bitLen (hwParamProg.maxStepVal ![m, e]) ≤ 4 * m ^ 2 + 1`. -/
theorem hwParamProg_bitLen_maxStepVal_le_of_le {m e : ℕ} (hm : 1 ≤ m) (he1 : m.popcount < e)
    (he2 : e ≤ 2 * m) (hdom : 2 ^ (4 * e + 1) ≤ 4 * m ^ 2) :
    bitLen (hwParamProg.maxStepVal ![m, e]) ≤ 4 * m ^ 2 + 1 :=
  (hwParamProg_bitLen_maxStepVal_le hm he1 he2).trans (max_le le_rfl (by omega))

end Papers.arxiv_2609_28649.SLP
