module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Longfei Gao, Frimpong Baidoo, "Dekker's
   floating point number system and compensated summation algorithms", arXiv:2602.19452 (v1),
   https://arxiv.org/abs/2602.19452v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.Tuple.Take
public import Papers.arxiv_2602_19452.SixOpEFT

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pedagogical Examples Separating Compensated Summation Schemes in Dekker's System

This module formalizes the symbolic parameterized pedagogical examples from Longfei Gao and
Frimpong Baidoo, *"Dekker's floating point number system and compensated summation algorithms"*
(`arXiv:2602.19452v1`), under standard Lean axioms:
1. Absorption $\mathrm{fl}(\beta^{t+k-1} \pm 1) = \beta^{t+k-1}$ (`1 < k`), order dependence of
   `add3op`, and order invariance of `add6op` on $(\beta^{t+k-1}, \pm 1)$ and $(2^{t+k-1}, \pm 1)$.
2. Three-term sequence $x = (2^{t+1}, -1, -1)$ (`pedagogicalSeq3`), separating `recSum` from
   `compSum3op` and `compSum6op`, which recover the exact sum $(2^t - 1) \cdot 2$.
3. Four-term cancellation sequence $x = (1, 2^{t+1}, -2^{t+1}, -1)$ (`pedagogicalSeq4`) of sum $0$,
   separating `compSum6op` ($(-1, 0)$) from `compSumDouble6op`
   (`compSumDouble6op_pedagogicalSeq4_of_optimal` for any optimal rounding and
   `compSumDouble6op_pedagogicalSeq4` for `F.rn`) and `compSumTriple6op` ($(0, 0)$).

## Main declarations

- `one_mem_dekkerSet`, `neg_one_mem_dekkerSet`, `base_pow_prec_add_sub_one_mem_dekkerSet`,
  `two_pow_prec_add_sub_one_mem_dekkerSet`, `optimalRound_two_pow_add_one`,
  `optimalRound_two_pow_sub_one`, `rn_two_pow_add_one`, `rn_two_pow_sub_one`,
  `rn_base_pow_add_one`, `rn_base_pow_sub_one`.
- `add3op_rn_base_pow_order`, `add6op_rn_base_pow_order`, `add3op_rn_two_pow_one`,
  `add3op_rn_two_pow_neg_one`, `add3op_rn_one_two_pow`, `add3op_rn_neg_one_two_pow`,
  `add3op_rn_one_two_pow_not_eft`, `add3op_rn_neg_one_two_pow_not_eft`,
  `add6op_rn_two_pow_one`, `add6op_rn_one_two_pow`, `add6op_rn_two_pow_neg_one`,
  `add6op_rn_neg_one_two_pow`, `add6op_rn_two_pow_one_comm`, `add6op_rn_two_pow_neg_one_comm`.
- `pedagogicalSeq3`, `pedagogicalSeq3_mem_dekkerSet`, `sum_pedagogicalSeq3`,
  `recSum_pedagogicalSeq3`, `compSum3op_pedagogicalSeq3_step1`, `compSum3op_pedagogicalSeq3_step2`,
  `compSum3op_pedagogicalSeq3`, `compSum6op_pedagogicalSeq3_step1`,
  `compSum6op_pedagogicalSeq3_step2`, `compSum6op_pedagogicalSeq3`,
  `pedagogicalSeq3_separates_recSum_and_compSum`, `pedagogicalSeq3_binary64Format`.
- `pedagogicalSeq4`, `pedagogicalSeq4_mem_dekkerSet`, `sum_pedagogicalSeq4`,
  `compSum6op_pedagogicalSeq4_step1`, `compSum6op_pedagogicalSeq4_step2`,
  `compSum6op_pedagogicalSeq4_step3`, `compSum6op_pedagogicalSeq4`,
  `compSumDouble6op_pedagogicalSeq4_step1`, `compSumDouble6op_pedagogicalSeq4_step2`,
  `compSumDouble6op_pedagogicalSeq4_step3`, `compSumDouble6op_pedagogicalSeq4_of_optimal`,
  `compSumDouble6op_pedagogicalSeq4`, `compSumTriple6op_pedagogicalSeq4_step1`,
  `compSumTriple6op_pedagogicalSeq4_step2`, `compSumTriple6op_pedagogicalSeq4_step3`,
  `compSumTriple6op_pedagogicalSeq4`, `pedagogicalSeq4_separates_single_and_higher_compSum`,
  `pedagogicalSeq4_binary64Format`.

## Source correspondence
- `arXiv:2602.19452v1`, Section 5.1 (`\subsection{Pedagogical}`, lines 2501–2573).

## Formalization notes
None.
-/

public section

namespace Papers.arxiv_2602_19452

variable {F : DekkerFormat} {k : ℤ}

/-! ### Building-block representability and floating-point absorption of `β ^ (t + k - 1) ± 1` -/

private lemma base_zpow_eq_normalLower (F : DekkerFormat) (k : ℤ) :
    (F.base : ℝ) ^ ((F.prec : ℤ) + k - 1) = (F.normalLower : ℝ) * (F.base : ℝ) ^ k := by
  rw [F.normalLower_def, Int.cast_pow, Int.cast_natCast, ← zpow_natCast, ← zpow_add₀ F.base_pos.ne']
  congr 1; have := F.one_le_prec; omega
private lemma base_zpow_eq_mantBound (F : DekkerFormat) (k : ℤ) :
    (F.base : ℝ) ^ ((F.prec : ℤ) + k - 1) = (F.mantBound : ℝ) * (F.base : ℝ) ^ (k - 1) := by
  rw [F.mantBound_def, Int.cast_pow, Int.cast_natCast, ← zpow_natCast, ← zpow_add₀ F.base_pos.ne']
  congr 1; ring
private lemma two_pow_prec_succ_eq_zpow (F : DekkerFormat) :
    (2 : ℝ) ^ (F.prec + 1) = (2 : ℝ) ^ ((F.prec : ℤ) + (2 : ℤ) - 1) := by
  rw [show (F.prec : ℤ) + (2 : ℤ) - 1 = ((F.prec + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast]

/-- Unit `1 = β ^ 0` belongs to `F.dekkerSet` whenever `E_min ≤ 0 ≤ E_max`. -/
theorem one_mem_dekkerSet (he0 : F.emin ≤ 0) (he_max : 0 ≤ F.emax) : (1 : ℝ) ∈ F.dekkerSet :=
  (F.mem_dekkerSet_iff_exists_mant_exp 1).mpr
    ⟨1, 0, by simpa using F.one_lt_mantBound, he0, he_max, by simp⟩
/-- Negative unit `-1 = -β ^ 0` belongs to `F.dekkerSet` whenever `E_min ≤ 0 ≤ E_max`. -/
theorem neg_one_mem_dekkerSet (he0 : F.emin ≤ 0) (he_max : 0 ≤ F.emax) : (-1 : ℝ) ∈ F.dekkerSet :=
  F.neg_mem_dekkerSet (one_mem_dekkerSet he0 he_max)
/-- Radix power `β ^ (t + k - 1)` belongs to `F.dekkerSet` whenever `E_min ≤ k ≤ E_max`. -/
theorem base_pow_prec_add_sub_one_mem_dekkerSet (he_lo : F.emin ≤ k) (he_hi : k ≤ F.emax) :
    (F.base : ℝ) ^ ((F.prec : ℤ) + k - 1) ∈ F.dekkerSet := by
  rw [base_zpow_eq_normalLower, F.mem_dekkerSet_iff_exists_mant_exp]
  exact ⟨F.normalLower, k, by simpa [abs_of_pos F.normalLower_pos] using F.normalLower_lt_mantBound,
    he_lo, he_hi, rfl⟩
/-- Binary power `2 ^ (t + k - 1)` belongs to `F.dekkerSet` (`F.base = 2`, `E_min ≤ k ≤ E_max`). -/
theorem two_pow_prec_add_sub_one_mem_dekkerSet (hb : F.base = 2) (he_lo : F.emin ≤ k)
    (he_hi : k ≤ F.emax) : (2 : ℝ) ^ ((F.prec : ℤ) + k - 1) ∈ F.dekkerSet := by
  simpa [hb] using base_pow_prec_add_sub_one_mem_dekkerSet (F := F) he_lo he_hi

private lemma optimalRound_base_pow_add_one {fl : ℝ → ℝ} (hfl : IsOptimalRound F.dekkerSet fl)
    (he_lo : F.emin ≤ k) (hek : k ≤ F.emax) (hk : 1 < k) :
    fl ((F.base : ℝ) ^ ((F.prec : ℤ) + k - 1) + 1) = (F.base : ℝ) ^ ((F.prec : ℤ) + k - 1) := by
  set c : ℝ := (F.base : ℝ) ^ ((F.prec : ℤ) + k - 1); set x : ℝ := c + 1
  set ζ : ℝ := (F.normalLower : ℝ) + (F.base : ℝ) ^ (-k); have hc_eq := base_zpow_eq_normalLower F k
  have hb2 : (2 : ℝ) ≤ (F.base : ℝ) := by exact_mod_cast F.two_le_base
  have hbk_ge : (4 : ℝ) ≤ (F.base : ℝ) ^ k :=
    (show (4 : ℝ) ≤ (F.base : ℝ) ^ (2 : ℤ) by rw [zpow_two]; nlinarith).trans
      (zpow_le_zpow_right₀ F.one_lt_base_real.le (by omega))
  have hneg_pos := zpow_pos F.base_pos (-k)
  have hneg_le : (F.base : ℝ) ^ (-k) ≤ 1 / 4 :=
    zpow_neg (F.base : ℝ) k ▸ (inv_anti₀ (by norm_num) hbk_ge).trans_eq (by norm_num)
  have hfl_ζ : ⌊ζ⌋ = F.normalLower := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
  have hcl_ζ := Int.ceil_eq_iff.mpr
    ⟨show ((F.normalLower + 1 : ℤ) : ℝ) - 1 < ζ by push_cast; linarith, by push_cast; linarith⟩
  have hcdist : |c - x| = 1 := by rw [show c - x = -1 by ring]; norm_num
  refine hfl.eq_of_strict_closest (base_pow_prec_add_sub_one_mem_dekkerSet he_lo hek)
    fun a ha hne ↦ ?_
  rcases F.dekkerSet_le_floor_or_ceil_le k (show (F.normalLower : ℝ) ≤ ζ by linarith) ha with h | h
  · rw [hfl_ζ, ← hc_eq] at h; have := lt_of_le_of_ne h hne
    rw [hcdist, abs_of_neg (by linarith)]; linarith
  · rw [hcl_ζ, Int.cast_add, Int.cast_one, add_mul, one_mul, ← hc_eq] at h
    rw [hcdist, abs_of_pos (by linarith)]; linarith
/-- Optimal binary rounding gives `fl (2 ^ (t + k - 1) + 1) = 2 ^ (t + k - 1)` for `1 < k`. -/
theorem optimalRound_two_pow_add_one {fl : ℝ → ℝ} (hb : F.base = 2)
    (hfl : IsOptimalRound F.dekkerSet fl) (he_lo : F.emin ≤ k) (hek : k ≤ F.emax) (hk : 1 < k) :
    fl ((2 : ℝ) ^ ((F.prec : ℤ) + k - 1) + 1) = (2 : ℝ) ^ ((F.prec : ℤ) + k - 1) := by
  simpa [hb] using optimalRound_base_pow_add_one hfl he_lo hek hk
private lemma optimalRound_base_pow_sub_one_of_two_lt {fl : ℝ → ℝ}
    (hfl : IsOptimalRound F.dekkerSet fl) (he_lo : F.emin ≤ k - 1) (hek : k ≤ F.emax)
    (hgap : (2 : ℝ) < (F.base : ℝ) ^ (k - 1)) :
    fl ((F.base : ℝ) ^ ((F.prec : ℤ) + k - 1) - 1) = (F.base : ℝ) ^ ((F.prec : ℤ) + k - 1) := by
  set c : ℝ := (F.base : ℝ) ^ ((F.prec : ℤ) + k - 1); set x : ℝ := c - 1
  set ζ : ℝ := (F.mantBound : ℝ) - (F.base : ℝ) ^ (1 - k); have hc_eq := base_zpow_eq_mantBound F k
  have hb1_pos := zpow_pos F.base_pos (1 - k)
  have hb1_lt : (F.base : ℝ) ^ (1 - k) < 1 / 2 := (show (1 - k : ℤ) = -(k - 1) by ring) ▸
    zpow_neg (F.base : ℝ) (k - 1) ▸ (inv_strictAnti₀ (by norm_num) hgap).trans_eq (by norm_num)
  have hnl : (F.normalLower : ℝ) + 1 ≤ F.mantBound := by exact_mod_cast F.normalLower_lt_mantBound
  have hfl_ζ : ⌊ζ⌋ = F.mantBound - 1 :=
    Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
  have hcl_ζ : ⌈ζ⌉ = F.mantBound := Int.ceil_eq_iff.mpr ⟨by linarith, by linarith⟩
  have hcdist : |c - x| = 1 := by rw [show c - x = 1 by ring]; norm_num
  refine hfl.eq_of_strict_closest (base_pow_prec_add_sub_one_mem_dekkerSet (by omega) hek)
    fun a ha hne ↦ ?_
  rcases F.dekkerSet_le_floor_or_ceil_le (k - 1) (show (F.normalLower : ℝ) ≤ ζ by linarith) ha with
    h | h
  · rw [hfl_ζ, Int.cast_sub, Int.cast_one, sub_mul, one_mul, ← hc_eq] at h
    rw [hcdist, abs_of_neg (by linarith)]; linarith
  · rw [hcl_ζ, ← hc_eq] at h; have := lt_of_le_of_ne h hne.symm
    rw [hcdist, abs_of_pos (by linarith)]; linarith
/-- Optimal binary rounding gives `fl (2 ^ (t + k - 1) - 1) = 2 ^ (t + k - 1)` for `2 < k`. -/
theorem optimalRound_two_pow_sub_one {fl : ℝ → ℝ} (hb : F.base = 2)
    (hfl : IsOptimalRound F.dekkerSet fl) (he_lo : F.emin ≤ k - 1) (hek : k ≤ F.emax) (hk : 2 < k) :
    fl ((2 : ℝ) ^ ((F.prec : ℤ) + k - 1) - 1) = (2 : ℝ) ^ ((F.prec : ℤ) + k - 1) := by
  have hgap : (2 : ℝ) < (F.base : ℝ) ^ (k - 1) := by
    rw [hb, Nat.cast_ofNat]
    exact (zpow_one (2 : ℝ)).symm.trans_lt (zpow_lt_zpow_right₀ (by norm_num) (by omega))
  simpa [hb] using optimalRound_base_pow_sub_one_of_two_lt hfl he_lo hek hgap
private lemma rn_two_pow_prec_succ_sub_one (hb : F.base = 2) (he1 : F.emin ≤ 1) (he2 : 2 ≤ F.emax) :
    F.rn ((2 : ℝ) ^ (F.prec + 1) - 1) = (2 : ℝ) ^ (F.prec + 1) := by
  set x : ℝ := (2 : ℝ) ^ (F.prec + 1) - 1
  have hmB : (F.mantBound : ℝ) = (2 : ℝ) ^ F.prec := by rw [F.mantBound_def, hb]; push_cast; rfl
  have hc : (2 : ℝ) ^ (F.prec + 1) = 2 * (F.mantBound : ℝ) := by rw [hmB, pow_succ, mul_comm]
  have hmB_ge : (2 : ℝ) ≤ F.mantBound := by exact_mod_cast F.two_le_mantBound
  have hx_pos : 0 < x := by linarith
  have hovf : |x| ≤ F.maxVal := by
    rw [abs_of_pos hx_pos, F.maxVal_def, hb, Nat.cast_ofNat]
    have hpow := (show (4 : ℝ) = (2 : ℝ) ^ (2 : ℤ) by norm_num).trans_le
      (zpow_le_zpow_right₀ (by norm_num) he2)
    exact (show x ≤ ((F.mantBound - 1 : ℤ) : ℝ) * 4 by push_cast; linarith).trans
      (mul_le_mul_of_nonneg_left hpow (by push_cast; linarith))
  have hexp : F.minBinExp x = 1 := by
    refine le_antisymm (F.minBinExp_le_of_abs_lt hovf he1 (by omega) ?_) ?_
    · rw [abs_of_pos hx_pos, hb, Nat.cast_ofNat, zpow_one]; linarith
    · by_contra hlt; push Not at hlt
      have hlt_bin := F.abs_lt_mantBound_mul_zpow_minBinExp hovf
      have hle0 := zpow_le_one_of_nonpos₀ F.one_lt_base_real.le (show F.minBinExp x ≤ 0 by omega)
      have hle_mB := mul_le_mul_of_nonneg_left hle0 (show 0 ≤ (F.mantBound : ℝ) by linarith)
      rw [mul_one] at hle_mB; rw [abs_of_pos hx_pos] at hlt_bin; linarith
  have hmB_even : Even F.mantBound := by
    rw [F.mantBound_def, hb, Nat.cast_ofNat, ← Nat.sub_add_cancel F.one_le_prec, pow_succ]
    exact ⟨(2 : ℤ) ^ (F.prec - 1), by ring⟩
  have hround := FloatingPoint.roundEven_eq_of_even_of_abs_sub_le_half hmB_even
    (show |x / 2 - (F.mantBound : ℝ)| ≤ 1 / 2 by
      rw [show x / 2 - (F.mantBound : ℝ) = -(1 / 2 : ℝ) by linarith]; norm_num)
  rw [F.rn_apply, F.roundWith_of_abs_le_maxVal FloatingPoint.roundEven hovf, hexp, hb,
    Nat.cast_ofNat, zpow_one, hround, hc, mul_comm]
/-- Under `F.rn` (`F.base = 2`), `F.rn (2 ^ (t + k - 1) + 1) = 2 ^ (t + k - 1)` for `1 < k`. -/
theorem rn_two_pow_add_one (hb : F.base = 2) (he0 : F.emin ≤ 0) (hek : k ≤ F.emax) (hk : 1 < k) :
    F.rn ((2 : ℝ) ^ ((F.prec : ℤ) + k - 1) + 1) = (2 : ℝ) ^ ((F.prec : ℤ) + k - 1) :=
  optimalRound_two_pow_add_one hb F.isOptimalRound_rn (by omega) hek hk
/-- Under `F.rn` (`F.base = 2`), `F.rn (2 ^ (t + k - 1) - 1) = 2 ^ (t + k - 1)` for `1 < k`. -/
theorem rn_two_pow_sub_one (hb : F.base = 2) (he0 : F.emin ≤ 0) (hek : k ≤ F.emax) (hk : 1 < k) :
    F.rn ((2 : ℝ) ^ ((F.prec : ℤ) + k - 1) - 1) = (2 : ℝ) ^ ((F.prec : ℤ) + k - 1) := by
  rcases (show k = 2 ∨ 2 < k by omega) with rfl | hk2
  · rw [← two_pow_prec_succ_eq_zpow]; exact rn_two_pow_prec_succ_sub_one hb (by omega) hek
  · exact optimalRound_two_pow_sub_one hb F.isOptimalRound_rn (by omega) hek hk2
/-- General-radix absorption `F.rn (β ^ (t + k - 1) + 1) = β ^ (t + k - 1)` for `1 < k`. -/
theorem rn_base_pow_add_one (he0 : F.emin ≤ 0) (hek : k ≤ F.emax) (hk : 1 < k) :
    F.rn ((F.base : ℝ) ^ ((F.prec : ℤ) + k - 1) + 1) = (F.base : ℝ) ^ ((F.prec : ℤ) + k - 1) :=
  optimalRound_base_pow_add_one F.isOptimalRound_rn (by omega) hek hk
/-- General-radix absorption `F.rn (β ^ (t + k - 1) - 1) = β ^ (t + k - 1)` for `1 < k`. -/
theorem rn_base_pow_sub_one (he0 : F.emin ≤ 0) (hek : k ≤ F.emax) (hk : 1 < k) :
    F.rn ((F.base : ℝ) ^ ((F.prec : ℤ) + k - 1) - 1) = (F.base : ℝ) ^ ((F.prec : ℤ) + k - 1) := by
  rcases (show F.base = 2 ∨ 3 ≤ F.base by have := F.two_le_base; omega) with hb2 | hb3
  · simpa [hb2] using rn_two_pow_sub_one hb2 he0 hek hk
  · refine optimalRound_base_pow_sub_one_of_two_lt F.isOptimalRound_rn (by omega) hek ?_
    have hb_ge : (3 : ℝ) ≤ (F.base : ℝ) := by exact_mod_cast hb3
    have hpow := zpow_le_zpow_right₀ F.one_lt_base_real.le (show (1 : ℤ) ≤ k - 1 by omega)
    exact (by norm_num : (2 : ℝ) < 3).trans_le ((hb_ge.trans_eq (zpow_one _).symm).trans hpow)

/-! ### Order dependence of `add3op` versus order invariance of `add6op` -/

/-- General-radix order sensitivity of `add3op F.rn` on `(β ^ (t + k - 1), ±1)` (`1 < k`). -/
theorem add3op_rn_base_pow_order (he0 : F.emin ≤ 0) (hek : k ≤ F.emax) (hk : 1 < k) :
    add3op F.rn ((F.base : ℝ) ^ ((F.prec : ℤ) + k - 1)) 1 =
        ((F.base : ℝ) ^ ((F.prec : ℤ) + k - 1), 1) ∧
      add3op F.rn ((F.base : ℝ) ^ ((F.prec : ℤ) + k - 1)) (-1) =
        ((F.base : ℝ) ^ ((F.prec : ℤ) + k - 1), -1) ∧
      add3op F.rn 1 ((F.base : ℝ) ^ ((F.prec : ℤ) + k - 1)) =
        ((F.base : ℝ) ^ ((F.prec : ℤ) + k - 1), 0) ∧
      add3op F.rn (-1) ((F.base : ℝ) ^ ((F.prec : ℤ) + k - 1)) =
        ((F.base : ℝ) ^ ((F.prec : ℤ) + k - 1), 0) := by
  set c : ℝ := (F.base : ℝ) ^ ((F.prec : ℤ) + k - 1)
  have h1 := one_mem_dekkerSet (F := F) he0 (by omega)
  have hn1 := neg_one_mem_dekkerSet (F := F) he0 (by omega)
  have hadd := rn_base_pow_add_one (F := F) he0 hek hk
  have hsub := rn_base_pow_sub_one (F := F) he0 hek hk
  have hcn1 : F.rn (c + -1) = c := sub_eq_add_neg c 1 ▸ hsub
  have h1c : F.rn (1 + c) = c := add_comm (1 : ℝ) c ▸ hadd
  have hn1c : F.rn (-1 + c) = c := (show -1 + c = c - 1 by ring) ▸ hsub
  have hc_n1 : F.rn (c - -1) = c := sub_neg_eq_add c 1 ▸ hadd
  exact ⟨Prod.ext (by rw [add3op_fst, hadd])
      (by rw [add3op_snd, hadd, sub_self, F.rn_zero, sub_zero, F.rn_eq_self h1]),
    Prod.ext (by rw [add3op_fst, hcn1])
      (by rw [add3op_snd, hcn1, sub_self, F.rn_zero, sub_zero, F.rn_eq_self hn1]),
    Prod.ext (by rw [add3op_fst, h1c]) (by rw [add3op_snd, h1c, hsub, sub_self, F.rn_zero]),
    Prod.ext (by rw [add3op_fst, hn1c]) (by rw [add3op_snd, hn1c, hc_n1, sub_self, F.rn_zero])⟩
/-- General-radix order invariance of `add6op F.rn` on `(β ^ (t + k - 1), ±1)` (`1 < k`). -/
theorem add6op_rn_base_pow_order (he0 : F.emin ≤ 0) (hek : k ≤ F.emax) (hk : 1 < k) :
    add6op F.rn ((F.base : ℝ) ^ ((F.prec : ℤ) + k - 1)) 1 =
        ((F.base : ℝ) ^ ((F.prec : ℤ) + k - 1), 1) ∧
      add6op F.rn 1 ((F.base : ℝ) ^ ((F.prec : ℤ) + k - 1)) =
        ((F.base : ℝ) ^ ((F.prec : ℤ) + k - 1), 1) ∧
      add6op F.rn ((F.base : ℝ) ^ ((F.prec : ℤ) + k - 1)) (-1) =
        ((F.base : ℝ) ^ ((F.prec : ℤ) + k - 1), -1) ∧
      add6op F.rn (-1) ((F.base : ℝ) ^ ((F.prec : ℤ) + k - 1)) =
        ((F.base : ℝ) ^ ((F.prec : ℤ) + k - 1), -1) := by
  set c : ℝ := (F.base : ℝ) ^ ((F.prec : ℤ) + k - 1)
  have hc := base_pow_prec_add_sub_one_mem_dekkerSet (F := F) (by omega) hek
  have h1 := one_mem_dekkerSet (F := F) he0 (by omega)
  have hn1 := neg_one_mem_dekkerSet (F := F) he0 (by omega)
  have hadd := rn_base_pow_add_one (F := F) he0 hek hk
  have hsub := rn_base_pow_sub_one (F := F) he0 hek hk
  have hcn1 : F.rn (c + -1) = c := sub_eq_add_neg c 1 ▸ hsub
  have h1c : F.rn (1 + c) = c := add_comm (1 : ℝ) c ▸ hadd
  have hn1c : F.rn (-1 + c) = c := (show -1 + c = c - 1 by ring) ▸ hsub
  have hc_n1 : F.rn (c - -1) = c := sub_neg_eq_add c 1 ▸ hadd
  refine ⟨Prod.ext (by rw [add6op_fst, hadd]) ?_, Prod.ext (by rw [add6op_fst, h1c]) ?_,
    Prod.ext (by rw [add6op_fst, hcn1]) ?_, Prod.ext (by rw [add6op_fst, hn1c]) ?_⟩
  · rw [add6op_snd]; dsimp only; rw [hadd, sub_self, F.rn_zero, sub_zero, F.rn_eq_self h1,
      zero_sub, F.rn_eq_self (F.neg_mem_dekkerSet hc), add_neg_cancel, F.rn_zero, add_zero,
      F.rn_eq_self h1]
  · rw [add6op_snd]; dsimp only; rw [h1c, hsub, sub_self, F.rn_zero, add_zero, F.rn_eq_self h1,
      zero_add, F.rn_eq_self h1]
  · rw [add6op_snd]; dsimp only; rw [hcn1, sub_self, F.rn_zero, sub_zero, F.rn_eq_self hn1,
      zero_sub, F.rn_eq_self (F.neg_mem_dekkerSet hc), add_neg_cancel, F.rn_zero, add_zero,
      F.rn_eq_self hn1]
  · rw [add6op_snd]; dsimp only; rw [hn1c, hc_n1, sub_self, F.rn_zero, add_zero, F.rn_eq_self hn1,
      zero_add, F.rn_eq_self hn1]
/-- With `x = 2 ^ (t + k - 1)` and `y = 1` (`1 < k`), `add3op F.rn x y = (x, 1)`. -/
theorem add3op_rn_two_pow_one (hb : F.base = 2) (he0 : F.emin ≤ 0) (hek : k ≤ F.emax) (hk : 1 < k) :
    add3op F.rn ((2 : ℝ) ^ ((F.prec : ℤ) + k - 1)) 1 = ((2 : ℝ) ^ ((F.prec : ℤ) + k - 1), 1) := by
  simpa [hb] using (add3op_rn_base_pow_order (F := F) he0 hek hk).1
/-- With `x = 2 ^ (t + k - 1)` and `y = -1` (`1 < k`), `add3op F.rn x y = (x, -1)`. -/
theorem add3op_rn_two_pow_neg_one (hb : F.base = 2) (he0 : F.emin ≤ 0) (hek : k ≤ F.emax)
    (hk : 1 < k) : add3op F.rn ((2 : ℝ) ^ ((F.prec : ℤ) + k - 1)) (-1) =
      ((2 : ℝ) ^ ((F.prec : ℤ) + k - 1), -1) := by
  simpa [hb] using (add3op_rn_base_pow_order (F := F) he0 hek hk).2.1
/-- Reversing inputs to `(1, 2 ^ (t + k - 1))` (`1 < k`) loses compensation in `add3op F.rn`. -/
theorem add3op_rn_one_two_pow (hb : F.base = 2) (he0 : F.emin ≤ 0) (hek : k ≤ F.emax) (hk : 1 < k) :
    add3op F.rn 1 ((2 : ℝ) ^ ((F.prec : ℤ) + k - 1)) = ((2 : ℝ) ^ ((F.prec : ℤ) + k - 1), 0) := by
  simpa [hb] using (add3op_rn_base_pow_order (F := F) he0 hek hk).2.2.1
/-- Reversing inputs to `(-1, 2 ^ (t + k - 1))` (`1 < k`) loses compensation in `add3op F.rn`. -/
theorem add3op_rn_neg_one_two_pow (hb : F.base = 2) (he0 : F.emin ≤ 0) (hek : k ≤ F.emax)
    (hk : 1 < k) : add3op F.rn (-1) ((2 : ℝ) ^ ((F.prec : ℤ) + k - 1)) =
      ((2 : ℝ) ^ ((F.prec : ℤ) + k - 1), 0) := by
  simpa [hb] using (add3op_rn_base_pow_order (F := F) he0 hek hk).2.2.2
/-- In reversed order `(1, 2 ^ (t + k - 1))` (`1 < k`), `add3op F.rn` fails `z + zz = x + y`. -/
theorem add3op_rn_one_two_pow_not_eft (hb : F.base = 2) (he0 : F.emin ≤ 0) (hek : k ≤ F.emax)
    (hk : 1 < k) : (add3op F.rn 1 ((2 : ℝ) ^ ((F.prec : ℤ) + k - 1))).1 +
        (add3op F.rn 1 ((2 : ℝ) ^ ((F.prec : ℤ) + k - 1))).2 ≠
      1 + (2 : ℝ) ^ ((F.prec : ℤ) + k - 1) := by
  rw [add3op_rn_one_two_pow hb he0 hek hk]; norm_num
/-- In reversed order `(-1, 2 ^ (t + k - 1))` (`1 < k`), `add3op F.rn` fails `z + zz = x + y`. -/
theorem add3op_rn_neg_one_two_pow_not_eft (hb : F.base = 2) (he0 : F.emin ≤ 0) (hek : k ≤ F.emax)
    (hk : 1 < k) : (add3op F.rn (-1) ((2 : ℝ) ^ ((F.prec : ℤ) + k - 1))).1 +
        (add3op F.rn (-1) ((2 : ℝ) ^ ((F.prec : ℤ) + k - 1))).2 ≠
      -1 + (2 : ℝ) ^ ((F.prec : ℤ) + k - 1) := by
  rw [add3op_rn_neg_one_two_pow hb he0 hek hk]; norm_num
/-- With `x = 2 ^ (t + k - 1)` and `y = 1` (`1 < k`), `add6op F.rn x y = (x, 1)`. -/
theorem add6op_rn_two_pow_one (hb : F.base = 2) (he0 : F.emin ≤ 0) (hek : k ≤ F.emax) (hk : 1 < k) :
    add6op F.rn ((2 : ℝ) ^ ((F.prec : ℤ) + k - 1)) 1 = ((2 : ℝ) ^ ((F.prec : ℤ) + k - 1), 1) := by
  simpa [hb] using (add6op_rn_base_pow_order (F := F) he0 hek hk).1
/-- With reversed inputs `(1, 2 ^ (t + k - 1))` (`1 < k`), `add6op F.rn` recovers `(y, 1)`. -/
theorem add6op_rn_one_two_pow (hb : F.base = 2) (he0 : F.emin ≤ 0) (hek : k ≤ F.emax) (hk : 1 < k) :
    add6op F.rn 1 ((2 : ℝ) ^ ((F.prec : ℤ) + k - 1)) = ((2 : ℝ) ^ ((F.prec : ℤ) + k - 1), 1) := by
  simpa [hb] using (add6op_rn_base_pow_order (F := F) he0 hek hk).2.1
/-- With `x = 2 ^ (t + k - 1)` and `y = -1` (`1 < k`), `add6op F.rn x y = (x, -1)`. -/
theorem add6op_rn_two_pow_neg_one (hb : F.base = 2) (he0 : F.emin ≤ 0) (hek : k ≤ F.emax)
    (hk : 1 < k) : add6op F.rn ((2 : ℝ) ^ ((F.prec : ℤ) + k - 1)) (-1) =
      ((2 : ℝ) ^ ((F.prec : ℤ) + k - 1), -1) := by
  simpa [hb] using (add6op_rn_base_pow_order (F := F) he0 hek hk).2.2.1
/-- With reversed inputs `(-1, 2 ^ (t + k - 1))` (`1 < k`), `add6op F.rn` recovers `(y, -1)`. -/
theorem add6op_rn_neg_one_two_pow (hb : F.base = 2) (he0 : F.emin ≤ 0) (hek : k ≤ F.emax)
    (hk : 1 < k) : add6op F.rn (-1) ((2 : ℝ) ^ ((F.prec : ℤ) + k - 1)) =
      ((2 : ℝ) ^ ((F.prec : ℤ) + k - 1), -1) := by
  simpa [hb] using (add6op_rn_base_pow_order (F := F) he0 hek hk).2.2.2
/-- Commutativity of `add6op F.rn` on `(2 ^ (t + k - 1), 1)` for `1 < k`. -/
theorem add6op_rn_two_pow_one_comm (hb : F.base = 2) (he0 : F.emin ≤ 0) (hek : k ≤ F.emax)
    (hk : 1 < k) : add6op F.rn ((2 : ℝ) ^ ((F.prec : ℤ) + k - 1)) 1 =
      add6op F.rn 1 ((2 : ℝ) ^ ((F.prec : ℤ) + k - 1)) := by
  rw [add6op_rn_two_pow_one hb he0 hek hk, add6op_rn_one_two_pow hb he0 hek hk]
/-- Commutativity of `add6op F.rn` on `(2 ^ (t + k - 1), -1)` for `1 < k`. -/
theorem add6op_rn_two_pow_neg_one_comm (hb : F.base = 2) (he0 : F.emin ≤ 0) (hek : k ≤ F.emax)
    (hk : 1 < k) : add6op F.rn ((2 : ℝ) ^ ((F.prec : ℤ) + k - 1)) (-1) =
      add6op F.rn (-1) ((2 : ℝ) ^ ((F.prec : ℤ) + k - 1)) := by
  rw [add6op_rn_two_pow_neg_one hb he0 hek hk, add6op_rn_neg_one_two_pow hb he0 hek hk]

/-! ### Three-term sequence separating uncompensated and compensated summation -/

private lemma init_take {n m : ℕ} (h : m + 1 ≤ n) (h' : m ≤ n) (v : Fin n → ℝ) :
    Fin.init (Fin.take (m + 1) h v) = Fin.take m h' v := by rw [← Fin.take_eq_init, Fin.take_take]
private lemma take_one_last {n : ℕ} (h : 1 ≤ n + 1) (x : Fin (n + 1) → ℝ) :
    Fin.take 1 h x (Fin.last 0) = x 0 := rfl
private lemma take_two_last {n : ℕ} (h : 2 ≤ n + 2) (x : Fin (n + 2) → ℝ) :
    Fin.take 2 h x (Fin.last 1) = x 1 := rfl
private lemma take_three_last {n : ℕ} (h : 3 ≤ n + 3) (x : Fin (n + 3) → ℝ) :
    Fin.take 3 h x (Fin.last 2) = x 2 := rfl
private lemma two_pow_prec_succ_mem (hb : F.base = 2) (he0 : F.emin ≤ 0) (he2 : 2 ≤ F.emax) :
    (2 : ℝ) ^ (F.prec + 1) ∈ F.dekkerSet :=
  two_pow_prec_succ_eq_zpow F ▸ two_pow_prec_add_sub_one_mem_dekkerSet hb (by omega) he2
private lemma neg_two_mem_dekkerSet (hb : F.base = 2) (he0 : F.emin ≤ 0) (he2 : 2 ≤ F.emax) :
    (-2 : ℝ) ∈ F.dekkerSet :=
  (F.mem_dekkerSet_iff_exists_mant_exp (-2)).mpr
    ⟨-1, 1, by simpa using F.one_lt_mantBound, by omega, by omega, by rw [hb]; norm_num⟩
private lemma exact_sum3_mem_dekkerSet (hb : F.base = 2) (he0 : F.emin ≤ 0) (he2 : 2 ≤ F.emax) :
    ((2 ^ F.prec - 1 : ℤ) : ℝ) * 2 ∈ F.dekkerSet := by
  rw [F.mem_dekkerSet_iff_exists_mant_exp]
  refine ⟨F.mantBound - 1, 1,
    by have := F.one_lt_mantBound; exact abs_lt.mpr ⟨by omega, by omega⟩, by omega, by omega, ?_⟩
  rw [F.mantBound_def, hb, zpow_one]; push_cast; rfl

/-- Three-term sequence `x = (2 ^ (t + 1), -1, -1)` separating `recSum` from compensated sums. -/
noncomputable def pedagogicalSeq3 (t : ℕ) : Fin 3 → ℝ := ![(2 : ℝ) ^ (t + 1), -1, -1]
theorem pedagogicalSeq3_def (t : ℕ) : pedagogicalSeq3 t = ![(2 : ℝ) ^ (t + 1), -1, -1] := by rfl
@[simp, grind =] theorem pedagogicalSeq3_zero (t : ℕ) : pedagogicalSeq3 t 0 = (2 : ℝ) ^ (t + 1) :=
  by rfl
@[simp, grind =] theorem pedagogicalSeq3_one (t : ℕ) : pedagogicalSeq3 t 1 = -1 := by rfl
@[simp, grind =] theorem pedagogicalSeq3_two (t : ℕ) : pedagogicalSeq3 t 2 = -1 := by rfl
/-- Every entry of `pedagogicalSeq3 F.prec` lies in `F.dekkerSet` (`F.base = 2`, `E_min ≤ 0`,
`2 ≤ E_max`). -/
theorem pedagogicalSeq3_mem_dekkerSet (hb : F.base = 2) (he0 : F.emin ≤ 0) (he2 : 2 ≤ F.emax)
    (i : Fin 3) : pedagogicalSeq3 F.prec i ∈ F.dekkerSet := by
  fin_cases i <;>
    first | exact two_pow_prec_succ_mem hb he0 he2 | exact neg_one_mem_dekkerSet he0 (by omega)
/-- Exact real sum `(2 ^ t - 1) * 2` of `pedagogicalSeq3 t`. -/
theorem sum_pedagogicalSeq3 (t : ℕ) :
    ∑ i : Fin 3, pedagogicalSeq3 t i = ((2 ^ t - 1 : ℤ) : ℝ) * 2 := by
  rw [Fin.sum_univ_three, pedagogicalSeq3_zero, pedagogicalSeq3_one, pedagogicalSeq3_two]
  push_cast; ring
/-- `recSum F.rn` on `pedagogicalSeq3 F.prec` drops both `-1` terms and returns `2 ^ (F.prec + 1)`.
-/
theorem recSum_pedagogicalSeq3 (hb : F.base = 2) (he0 : F.emin ≤ 0) (he2 : 2 ≤ F.emax) :
    recSum F.rn (pedagogicalSeq3 F.prec) = (2 : ℝ) ^ (F.prec + 1) := by
  have hsub := rn_two_pow_prec_succ_sub_one hb (by omega) he2
  have h1 : recSum F.rn (Fin.take 1 (by decide) (pedagogicalSeq3 F.prec)) =
      (2 : ℝ) ^ (F.prec + 1) := by
    rw [recSum_succ, init_take (by decide) (Nat.zero_le _), recSum_zero, take_one_last,
      pedagogicalSeq3_zero, zero_add, F.rn_eq_self (two_pow_prec_succ_mem hb he0 he2)]
  have h2 : recSum F.rn (Fin.take 2 (by decide) (pedagogicalSeq3 F.prec)) =
      (2 : ℝ) ^ (F.prec + 1) := by
    rw [recSum_succ, init_take (by decide) (by decide), h1, take_two_last, pedagogicalSeq3_one,
      ← sub_eq_add_neg, hsub]
  rw [recSum_succ, ← Fin.take_eq_init, h2, show Fin.last 2 = (2 : Fin 3) from rfl,
    pedagogicalSeq3_two, ← sub_eq_add_neg, hsub]
/-- Step `1` state `(2 ^ (F.prec + 1), 0)` of `compSum3op F.rn` on `pedagogicalSeq3 F.prec`. -/
theorem compSum3op_pedagogicalSeq3_step1 (hb : F.base = 2) (he0 : F.emin ≤ 0) (he2 : 2 ≤ F.emax) :
    compSum3op F.rn (Fin.take 1 (by decide) (pedagogicalSeq3 F.prec)) =
      ((2 : ℝ) ^ (F.prec + 1), 0) := by
  have hc := two_pow_prec_succ_mem hb he0 he2
  rw [compSum3op_succ, init_take (by decide) (Nat.zero_le _), compSum3op_zero, take_one_last,
    pedagogicalSeq3_zero]; dsimp only
  rw [zero_add, F.rn_eq_self hc, add3op_zero_left F.isFaithfulRound_rn hc]
/-- Step `2` state `(2 ^ (F.prec + 1), -1)` of `compSum3op F.rn` on `pedagogicalSeq3 F.prec`. -/
theorem compSum3op_pedagogicalSeq3_step2 (hb : F.base = 2) (he0 : F.emin ≤ 0) (he2 : 2 ≤ F.emax) :
    compSum3op F.rn (Fin.take 2 (by decide) (pedagogicalSeq3 F.prec)) =
      ((2 : ℝ) ^ (F.prec + 1), -1) := by
  rw [compSum3op_succ, init_take (by decide) (by decide),
    compSum3op_pedagogicalSeq3_step1 hb he0 he2, take_two_last, pedagogicalSeq3_one]; dsimp only
  rw [zero_add, F.rn_eq_self (neg_one_mem_dekkerSet he0 (by omega)), two_pow_prec_succ_eq_zpow]
  exact add3op_rn_two_pow_neg_one hb he0 he2 (by decide)
/-- Final state `((2 ^ F.prec - 1) * 2, 0)` of `compSum3op F.rn` on `pedagogicalSeq3 F.prec`. -/
theorem compSum3op_pedagogicalSeq3 (hb : F.base = 2) (he0 : F.emin ≤ 0) (he2 : 2 ≤ F.emax) :
    compSum3op F.rn (pedagogicalSeq3 F.prec) = (((2 ^ F.prec - 1 : ℤ) : ℝ) * 2, 0) := by
  set s3 : ℝ := ((2 ^ F.prec - 1 : ℤ) : ℝ) * 2
  have hn2 := neg_two_mem_dekkerSet hb he0 he2; have hs3 := exact_sum3_mem_dekkerSet hb he0 he2
  have hsum_eq : (2 : ℝ) ^ (F.prec + 1) + (-2 : ℝ) = s3 := by push_cast [s3]; ring
  rw [compSum3op_succ, ← Fin.take_eq_init, compSum3op_pedagogicalSeq3_step2 hb he0 he2,
    show Fin.last 2 = (2 : Fin 3) from rfl, pedagogicalSeq3_two]; dsimp only
  rw [show (-1 : ℝ) + -1 = -2 by norm_num, F.rn_eq_self hn2]
  exact Prod.ext (by rw [add3op_fst, hsum_eq, F.rn_eq_self hs3])
    (by rw [add3op_snd, hsum_eq, F.rn_eq_self hs3,
      show s3 - (2 : ℝ) ^ (F.prec + 1) = -2 by linarith, F.rn_eq_self hn2, sub_self, F.rn_zero])
/-- Step `1` state `(2 ^ (F.prec + 1), 0)` of `compSum6op F.rn` on `pedagogicalSeq3 F.prec`. -/
theorem compSum6op_pedagogicalSeq3_step1 (hb : F.base = 2) (he0 : F.emin ≤ 0) (he2 : 2 ≤ F.emax) :
    compSum6op F.rn (Fin.take 1 (by decide) (pedagogicalSeq3 F.prec)) =
      ((2 : ℝ) ^ (F.prec + 1), 0) := by
  have hc := two_pow_prec_succ_mem hb he0 he2
  rw [compSum6op_succ, init_take (by decide) (Nat.zero_le _), compSum6op_zero, take_one_last,
    pedagogicalSeq3_zero]; dsimp only
  rw [zero_add, F.rn_eq_self hc, add6op_zero_left F.isFaithfulRound_rn hc]
/-- Step `2` state `(2 ^ (F.prec + 1), -1)` of `compSum6op F.rn` on `pedagogicalSeq3 F.prec`. -/
theorem compSum6op_pedagogicalSeq3_step2 (hb : F.base = 2) (he0 : F.emin ≤ 0) (he2 : 2 ≤ F.emax) :
    compSum6op F.rn (Fin.take 2 (by decide) (pedagogicalSeq3 F.prec)) =
      ((2 : ℝ) ^ (F.prec + 1), -1) := by
  rw [compSum6op_succ, init_take (by decide) (by decide),
    compSum6op_pedagogicalSeq3_step1 hb he0 he2, take_two_last, pedagogicalSeq3_one]; dsimp only
  rw [zero_add, F.rn_eq_self (neg_one_mem_dekkerSet he0 (by omega)), two_pow_prec_succ_eq_zpow]
  exact add6op_rn_two_pow_neg_one hb he0 he2 (by decide)
/-- Final state `((2 ^ F.prec - 1) * 2, 0)` of `compSum6op F.rn` on `pedagogicalSeq3 F.prec`. -/
theorem compSum6op_pedagogicalSeq3 (hb : F.base = 2) (he0 : F.emin ≤ 0) (he2 : 2 ≤ F.emax) :
    compSum6op F.rn (pedagogicalSeq3 F.prec) = (((2 ^ F.prec - 1 : ℤ) : ℝ) * 2, 0) := by
  set s3 : ℝ := ((2 ^ F.prec - 1 : ℤ) : ℝ) * 2
  have hc := two_pow_prec_succ_mem hb he0 he2; have hn2 := neg_two_mem_dekkerSet hb he0 he2
  have hs3 := exact_sum3_mem_dekkerSet hb he0 he2
  have hsum_eq : (2 : ℝ) ^ (F.prec + 1) + (-2 : ℝ) = s3 := by push_cast [s3]; ring
  rw [compSum6op_succ, ← Fin.take_eq_init, compSum6op_pedagogicalSeq3_step2 hb he0 he2,
    show Fin.last 2 = (2 : Fin 3) from rfl, pedagogicalSeq3_two]; dsimp only
  rw [show (-1 : ℝ) + -1 = -2 by norm_num, F.rn_eq_self hn2, add6op_rn_eq_pair hb hc hn2,
    hsum_eq, F.rn_eq_self hs3, sub_self]
/-- Joint separation of `recSum` from `compSum3op` and `compSum6op` on `pedagogicalSeq3 F.prec`. -/
theorem pedagogicalSeq3_separates_recSum_and_compSum (hb : F.base = 2) (he0 : F.emin ≤ 0)
    (he2 : 2 ≤ F.emax) :
    recSum F.rn (pedagogicalSeq3 F.prec) = (2 : ℝ) ^ (F.prec + 1) ∧
      (compSum3op F.rn (pedagogicalSeq3 F.prec)).1 = ∑ i : Fin 3, pedagogicalSeq3 F.prec i ∧
      (compSum6op F.rn (pedagogicalSeq3 F.prec)).1 = ∑ i : Fin 3, pedagogicalSeq3 F.prec i ∧
      recSum F.rn (pedagogicalSeq3 F.prec) ≠ ∑ i : Fin 3, pedagogicalSeq3 F.prec i := by
  have hrec := recSum_pedagogicalSeq3 hb he0 he2; have hsum := sum_pedagogicalSeq3 F.prec
  refine ⟨hrec, by rw [compSum3op_pedagogicalSeq3 hb he0 he2, hsum],
    by rw [compSum6op_pedagogicalSeq3 hb he0 he2, hsum], ?_⟩
  rw [hrec, hsum]; push_cast; intro heq
  linarith [show (2 : ℝ) ^ (F.prec + 1) = (2 : ℝ) ^ F.prec * 2 from pow_succ 2 F.prec]

/-! ### Four-term cancellation sequence (`pedagogicalSeq4`) -/

/-- Four-term cancellation sequence `x = (1, 2 ^ (t + 1), -2 ^ (t + 1), -1)` with exact sum `0`. -/
noncomputable def pedagogicalSeq4 (t : ℕ) : Fin 4 → ℝ :=
  ![1, (2 : ℝ) ^ (t + 1), -(2 : ℝ) ^ (t + 1), -1]
theorem pedagogicalSeq4_def (t : ℕ) :
    pedagogicalSeq4 t = ![1, (2 : ℝ) ^ (t + 1), -(2 : ℝ) ^ (t + 1), -1] := by rfl
@[simp, grind =] theorem pedagogicalSeq4_zero (t : ℕ) : pedagogicalSeq4 t 0 = 1 := by rfl
@[simp, grind =] theorem pedagogicalSeq4_one (t : ℕ) : pedagogicalSeq4 t 1 = (2 : ℝ) ^ (t + 1) :=
  by rfl
@[simp, grind =] theorem pedagogicalSeq4_two (t : ℕ) : pedagogicalSeq4 t 2 = -(2 : ℝ) ^ (t + 1) :=
  by rfl
@[simp, grind =] theorem pedagogicalSeq4_three (t : ℕ) : pedagogicalSeq4 t 3 = -1 := by rfl
/-- Every entry of `pedagogicalSeq4 F.prec` lies in `F.dekkerSet` (`F.base = 2`, `E_min ≤ 0`,
`2 ≤ E_max`). -/
theorem pedagogicalSeq4_mem_dekkerSet (hb : F.base = 2) (he0 : F.emin ≤ 0) (he2 : 2 ≤ F.emax)
    (i : Fin 4) : pedagogicalSeq4 F.prec i ∈ F.dekkerSet := by
  fin_cases i
  · exact one_mem_dekkerSet he0 (by omega)
  · exact two_pow_prec_succ_mem hb he0 he2
  · exact F.neg_mem_dekkerSet (two_pow_prec_succ_mem hb he0 he2)
  · exact neg_one_mem_dekkerSet he0 (by omega)
/-- Exact real sum `0` of `pedagogicalSeq4 t`. -/
theorem sum_pedagogicalSeq4 (t : ℕ) : ∑ i : Fin 4, pedagogicalSeq4 t i = 0 := by
  rw [Fin.sum_univ_four, pedagogicalSeq4_zero, pedagogicalSeq4_one, pedagogicalSeq4_two,
    pedagogicalSeq4_three]; ring
private lemma rn_one_add_neg_two_pow_prec_succ (hb : F.base = 2) (he0 : F.emin ≤ 0)
    (he2 : 2 ≤ F.emax) : F.rn (1 + -(2 : ℝ) ^ (F.prec + 1)) = -(2 : ℝ) ^ (F.prec + 1) := by
  rw [show (1 : ℝ) + -(2 : ℝ) ^ (F.prec + 1) = -((2 : ℝ) ^ (F.prec + 1) - 1) by ring, F.rn_neg,
    rn_two_pow_prec_succ_sub_one hb (by omega) he2]
/-- Step `1` state `(1, 0)` of `compSum6op F.rn` on `pedagogicalSeq4 F.prec`. -/
theorem compSum6op_pedagogicalSeq4_step1 (he0 : F.emin ≤ 0) (he2 : 2 ≤ F.emax) :
    compSum6op F.rn (Fin.take 1 (by decide) (pedagogicalSeq4 F.prec)) = (1, 0) := by
  have h1 := one_mem_dekkerSet (F := F) he0 (by omega)
  rw [compSum6op_succ, init_take (by decide) (Nat.zero_le _), compSum6op_zero, take_one_last,
    pedagogicalSeq4_zero]; dsimp only
  rw [zero_add, F.rn_eq_self h1, add6op_zero_left F.isFaithfulRound_rn h1]
/-- Step `2` state `(2 ^ (F.prec + 1), 1)` of `compSum6op F.rn` on `pedagogicalSeq4 F.prec`. -/
theorem compSum6op_pedagogicalSeq4_step2 (hb : F.base = 2) (he0 : F.emin ≤ 0) (he2 : 2 ≤ F.emax) :
    compSum6op F.rn (Fin.take 2 (by decide) (pedagogicalSeq4 F.prec)) =
      ((2 : ℝ) ^ (F.prec + 1), 1) := by
  have hc := two_pow_prec_succ_mem hb he0 he2
  rw [compSum6op_succ, init_take (by decide) (by decide), compSum6op_pedagogicalSeq4_step1 he0 he2,
    take_two_last, pedagogicalSeq4_one]; dsimp only
  rw [zero_add, F.rn_eq_self hc, two_pow_prec_succ_eq_zpow]
  exact add6op_rn_one_two_pow hb he0 he2 (by decide)
/-- Step `3` state `(0, 0)` of `compSum6op F.rn` on `pedagogicalSeq4 F.prec` (`e_2 = 1` lost). -/
theorem compSum6op_pedagogicalSeq4_step3 (hb : F.base = 2) (he0 : F.emin ≤ 0) (he2 : 2 ≤ F.emax) :
    compSum6op F.rn (Fin.take 3 (by decide) (pedagogicalSeq4 F.prec)) = (0, 0) := by
  rw [compSum6op_succ, init_take (by decide) (by decide),
    compSum6op_pedagogicalSeq4_step2 hb he0 he2, take_three_last, pedagogicalSeq4_two]; dsimp only
  rw [rn_one_add_neg_two_pow_prec_succ hb he0 he2,
    add6op_add_neg_self F.isFaithfulRound_rn (two_pow_prec_succ_mem hb he0 he2)]
/-- Final state `(-1, 0)` of `compSum6op F.rn` on `pedagogicalSeq4 F.prec`. -/
theorem compSum6op_pedagogicalSeq4 (hb : F.base = 2) (he0 : F.emin ≤ 0) (he2 : 2 ≤ F.emax) :
    compSum6op F.rn (pedagogicalSeq4 F.prec) = (-1, 0) := by
  have hn1 := neg_one_mem_dekkerSet (F := F) he0 (by omega)
  rw [compSum6op_succ, ← Fin.take_eq_init, compSum6op_pedagogicalSeq4_step3 hb he0 he2,
    show Fin.last 3 = (3 : Fin 4) from rfl, pedagogicalSeq4_three]; dsimp only
  rw [zero_add, F.rn_eq_self hn1, add6op_zero_left F.isFaithfulRound_rn hn1]
/-- Step `1` state `(1, 0)` of `compSumDouble6op fl` on `pedagogicalSeq4 F.prec`. -/
theorem compSumDouble6op_pedagogicalSeq4_step1 {fl : ℝ → ℝ}
    (hfl : IsOptimalRound F.dekkerSet fl) (he0 : F.emin ≤ 0) (he2 : 2 ≤ F.emax) :
    compSumDouble6op fl (Fin.take 1 (by decide) (pedagogicalSeq4 F.prec)) = (1, 0) := by
  have hf := hfl.isFaithfulRound
  have h1 := one_mem_dekkerSet (F := F) he0 (by omega)
  rw [compSumDouble6op_succ, init_take (by decide) (Nat.zero_le _), compSumDouble6op_zero,
    take_one_last, pedagogicalSeq4_zero]; dsimp only; rw [add6op_zero_left hf h1]; dsimp only
  rw [add_zero, hf.eq_self F.zero_mem_dekkerSet, add6op_zero_right hf h1]
/-- Step `2` state `(2 ^ (F.prec + 1), 1)` of `compSumDouble6op fl` on `pedagogicalSeq4 F.prec`. -/
theorem compSumDouble6op_pedagogicalSeq4_step2 {fl : ℝ → ℝ} (hb : F.base = 2)
    (hfl : IsOptimalRound F.dekkerSet fl) (he0 : F.emin ≤ 0) (he2 : 2 ≤ F.emax) :
    compSumDouble6op fl (Fin.take 2 (by decide) (pedagogicalSeq4 F.prec)) =
      ((2 : ℝ) ^ (F.prec + 1), 1) := by
  have h1 := one_mem_dekkerSet (F := F) he0 (by omega); have hc := two_pow_prec_succ_mem hb he0 he2
  have habs := two_pow_prec_succ_eq_zpow F ▸
    optimalRound_two_pow_add_one hb hfl (by omega) he2 (by decide)
  have htv : add6op fl 1 ((2 : ℝ) ^ (F.prec + 1)) = ((2 : ℝ) ^ (F.prec + 1), 1) := by
    rw [add6op_eq_pair hb hfl h1 hc, add_comm (1 : ℝ), habs]; ext <;> ring
  have hse : add6op fl ((2 : ℝ) ^ (F.prec + 1)) 1 = ((2 : ℝ) ^ (F.prec + 1), 1) := by
    rw [add6op_eq_pair hb hfl hc h1, habs]; ext <;> ring
  rw [compSumDouble6op_succ, init_take (by decide) (by decide),
    compSumDouble6op_pedagogicalSeq4_step1 hfl he0 he2, take_two_last, pedagogicalSeq4_one]
  dsimp only; rw [htv]; dsimp only; rw [zero_add, hfl.eq_self h1, hse]
/-- Step `3` state `(1, 0)` of `compSumDouble6op fl` on `pedagogicalSeq4 F.prec` (`w_3 = 1`). -/
theorem compSumDouble6op_pedagogicalSeq4_step3 {fl : ℝ → ℝ} (hb : F.base = 2)
    (hfl : IsOptimalRound F.dekkerSet fl) (he0 : F.emin ≤ 0) (he2 : 2 ≤ F.emax) :
    compSumDouble6op fl (Fin.take 3 (by decide) (pedagogicalSeq4 F.prec)) = (1, 0) := by
  have hf := hfl.isFaithfulRound
  have h1 := one_mem_dekkerSet (F := F) he0 (by omega)
  rw [compSumDouble6op_succ, init_take (by decide) (by decide),
    compSumDouble6op_pedagogicalSeq4_step2 hb hfl he0 he2, take_three_last, pedagogicalSeq4_two]
  dsimp only; rw [add6op_add_neg_self hf (two_pow_prec_succ_mem hb he0 he2)]
  dsimp only; rw [add_zero, hf.eq_self h1, add6op_zero_left hf h1]
/-- Under optimal rounding `fl`, `compSumDouble6op fl` on `pedagogicalSeq4 F.prec` returns
`(0, 0)`. -/
theorem compSumDouble6op_pedagogicalSeq4_of_optimal {fl : ℝ → ℝ} (hb : F.base = 2)
    (hfl : IsOptimalRound F.dekkerSet fl) (he0 : F.emin ≤ 0) (he2 : 2 ≤ F.emax) :
    compSumDouble6op fl (pedagogicalSeq4 F.prec) = (0, 0) := by
  have hf := hfl.isFaithfulRound; have h0 := F.zero_mem_dekkerSet
  rw [compSumDouble6op_succ, ← Fin.take_eq_init,
    compSumDouble6op_pedagogicalSeq4_step3 hb hfl he0 he2,
    show Fin.last 3 = (3 : Fin 4) from rfl, pedagogicalSeq4_three]
  dsimp only; rw [add6op_add_neg_self hf (one_mem_dekkerSet he0 (by omega))]
  dsimp only; rw [add_zero, hf.eq_self h0, add6op_zero_left hf h0]
/-- Final state `(0, 0)` of `compSumDouble6op F.rn` on `pedagogicalSeq4 F.prec`. -/
theorem compSumDouble6op_pedagogicalSeq4 (hb : F.base = 2) (he0 : F.emin ≤ 0) (he2 : 2 ≤ F.emax) :
    compSumDouble6op F.rn (pedagogicalSeq4 F.prec) = (0, 0) :=
  compSumDouble6op_pedagogicalSeq4_of_optimal hb F.isOptimalRound_rn he0 he2
/-- Step `1` state `(1, 0)` of `compSumTriple6op F.rn` on `pedagogicalSeq4 F.prec`. -/
theorem compSumTriple6op_pedagogicalSeq4_step1 (he0 : F.emin ≤ 0) (he2 : 2 ≤ F.emax) :
    compSumTriple6op F.rn (Fin.take 1 (by decide) (pedagogicalSeq4 F.prec)) = (1, 0) := by
  have h1 := one_mem_dekkerSet (F := F) he0 (by omega)
  rw [compSumTriple6op_succ, init_take (by decide) (Nat.zero_le _), compSumTriple6op_zero,
    take_one_last, pedagogicalSeq4_zero]; dsimp only
  rw [add6op_zero_left F.isFaithfulRound_rn h1]; dsimp only
  rw [add6op_zero_left F.isFaithfulRound_rn h1]; dsimp only
  rw [add_zero, F.rn_zero, add6op_zero_right F.isFaithfulRound_rn h1]
/-- Step `2` state `(2 ^ (F.prec + 1), 1)` of `compSumTriple6op F.rn` on `pedagogicalSeq4 F.prec`.
-/
theorem compSumTriple6op_pedagogicalSeq4_step2 (hb : F.base = 2) (he0 : F.emin ≤ 0)
    (he2 : 2 ≤ F.emax) : compSumTriple6op F.rn (Fin.take 2 (by decide) (pedagogicalSeq4 F.prec)) =
      ((2 : ℝ) ^ (F.prec + 1), 1) := by
  have h1 := one_mem_dekkerSet (F := F) he0 (by omega); have hc := two_pow_prec_succ_mem hb he0 he2
  have htv := two_pow_prec_succ_eq_zpow F ▸ add6op_rn_one_two_pow hb he0 he2 (by decide)
  have hse := two_pow_prec_succ_eq_zpow F ▸ add6op_rn_two_pow_one hb he0 he2 (by decide)
  rw [compSumTriple6op_succ, init_take (by decide) (by decide),
    compSumTriple6op_pedagogicalSeq4_step1 he0 he2, take_two_last, pedagogicalSeq4_one]
  dsimp only; rw [add6op_zero_left F.isFaithfulRound_rn hc]; dsimp only
  rw [htv]; dsimp only; rw [zero_add, F.rn_eq_self h1, hse]
/-- Step `3` state `(1, 0)` of `compSumTriple6op F.rn` on `pedagogicalSeq4 F.prec` (`u_3 = 1`). -/
theorem compSumTriple6op_pedagogicalSeq4_step3 (hb : F.base = 2) (he0 : F.emin ≤ 0)
    (he2 : 2 ≤ F.emax) :
    compSumTriple6op F.rn (Fin.take 3 (by decide) (pedagogicalSeq4 F.prec)) = (1, 0) := by
  have h1 := one_mem_dekkerSet (F := F) he0 (by omega); have hc := two_pow_prec_succ_mem hb he0 he2
  have hyu : add6op F.rn 1 (-(2 : ℝ) ^ (F.prec + 1)) = (-(2 : ℝ) ^ (F.prec + 1), 1) := by
    rw [add6op_rn_eq_pair hb h1 (F.neg_mem_dekkerSet hc),
      rn_one_add_neg_two_pow_prec_succ hb he0 he2]; ext <;> ring
  rw [compSumTriple6op_succ, init_take (by decide) (by decide),
    compSumTriple6op_pedagogicalSeq4_step2 hb he0 he2, take_three_last, pedagogicalSeq4_two]
  dsimp only; rw [hyu]; dsimp only; rw [add6op_add_neg_self F.isFaithfulRound_rn hc]; dsimp only
  rw [add_zero, F.rn_eq_self h1, add6op_zero_left F.isFaithfulRound_rn h1]
/-- Final state `(0, 0)` of `compSumTriple6op F.rn` on `pedagogicalSeq4 F.prec`. -/
theorem compSumTriple6op_pedagogicalSeq4 (hb : F.base = 2) (he0 : F.emin ≤ 0) (he2 : 2 ≤ F.emax) :
    compSumTriple6op F.rn (pedagogicalSeq4 F.prec) = (0, 0) := by
  have h1 := one_mem_dekkerSet (F := F) he0 (by omega)
  have hn1 := neg_one_mem_dekkerSet (F := F) he0 (by omega)
  rw [compSumTriple6op_succ, ← Fin.take_eq_init,
    compSumTriple6op_pedagogicalSeq4_step3 hb he0 he2,
    show Fin.last 3 = (3 : Fin 4) from rfl, pedagogicalSeq4_three]
  dsimp only; rw [add6op_zero_left F.isFaithfulRound_rn hn1]; dsimp only
  rw [add6op_add_neg_self F.isFaithfulRound_rn h1]; dsimp only
  rw [add_zero, F.rn_zero, add6op_zero_left F.isFaithfulRound_rn F.zero_mem_dekkerSet]
/-- Joint separation of `compSum6op` from `compSumDouble6op` and `compSumTriple6op` on
`pedagogicalSeq4 F.prec`. -/
theorem pedagogicalSeq4_separates_single_and_higher_compSum (hb : F.base = 2) (he0 : F.emin ≤ 0)
    (he2 : 2 ≤ F.emax) :
    ∑ i : Fin 4, pedagogicalSeq4 F.prec i = 0 ∧
      compSum6op F.rn (pedagogicalSeq4 F.prec) = (-1, 0) ∧
      compSumDouble6op F.rn (pedagogicalSeq4 F.prec) = (0, 0) ∧
      compSumTriple6op F.rn (pedagogicalSeq4 F.prec) = (0, 0) ∧
      (compSum6op F.rn (pedagogicalSeq4 F.prec)).1 ≠ ∑ i : Fin 4, pedagogicalSeq4 F.prec i := by
  have hsum := sum_pedagogicalSeq4 F.prec; have h6 := compSum6op_pedagogicalSeq4 hb he0 he2
  exact ⟨hsum, h6, compSumDouble6op_pedagogicalSeq4 hb he0 he2,
    compSumTriple6op_pedagogicalSeq4 hb he0 he2, by rw [h6, hsum]; norm_num⟩
/-- Unconditional IEEE-754 `binary64Format` instantiation of the three-term separation example. -/
theorem pedagogicalSeq3_binary64Format :
    recSum binary64Format.rn (pedagogicalSeq3 53) = (2 : ℝ) ^ 54 ∧
      (compSum3op binary64Format.rn (pedagogicalSeq3 53)).1 = ∑ i : Fin 3, pedagogicalSeq3 53 i ∧
      (compSum6op binary64Format.rn (pedagogicalSeq3 53)).1 = ∑ i : Fin 3, pedagogicalSeq3 53 i ∧
      recSum binary64Format.rn (pedagogicalSeq3 53) ≠ ∑ i : Fin 3, pedagogicalSeq3 53 i := by
  simpa using pedagogicalSeq3_separates_recSum_and_compSum binary64Format_base (by simp) (by simp)
/-- Unconditional IEEE-754 `binary64Format` instantiation of the four-term cancellation example. -/
theorem pedagogicalSeq4_binary64Format :
    ∑ i : Fin 4, pedagogicalSeq4 53 i = 0 ∧
      compSum6op binary64Format.rn (pedagogicalSeq4 53) = (-1, 0) ∧
      compSumDouble6op binary64Format.rn (pedagogicalSeq4 53) = (0, 0) ∧
      compSumTriple6op binary64Format.rn (pedagogicalSeq4 53) = (0, 0) ∧
      (compSum6op binary64Format.rn (pedagogicalSeq4 53)).1 ≠
        ∑ i : Fin 4, pedagogicalSeq4 53 i := by
  simpa using pedagogicalSeq4_separates_single_and_higher_compSum binary64Format_base
    (by simp) (by simp)

end Papers.arxiv_2602_19452
