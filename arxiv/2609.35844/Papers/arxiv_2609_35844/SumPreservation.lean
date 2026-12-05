module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomonori Kouya, "A Branch-Free General
   Renormalization Scheme for Pair Arithmetic and Its Performance Evaluation", arXiv:2609.35844,
   https://arxiv.org/abs/2609.35844. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_35844.Defs
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Log

/-!
# Branch-Free General Renormalization for Pair Arithmetic: Sum Preservation

This module formalizes the exactness and sum-preservation results from Sections II.B and III of
Tomonori Kouya, *"A Branch-Free General Renormalization Scheme for Pair Arithmetic and Its
Performance Evaluation"* (`arXiv:2609.35844v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_35844.lemma_twoSum_unconditional`: unconditional exactness of Knuth--M\o ller
  $\mathrm{TwoSum}$ (Lemma 1).
- `Papers.arxiv_2609_35844.FastTwoSumExpCond`,
  `Papers.arxiv_2609_35844.fastTwoSumExpCond_of_abs_le`,
  `Papers.arxiv_2609_35844.exists_fastTwoSumExpCond_of_abs_lt_binary64`,
  `Papers.arxiv_2609_35844.lemma_fastTwoSum_expCond`: Dekker's $\mathrm{FastTwoSum}$ exponent
  condition and full five-part exactness theorem (Lemma 2), together with the binary64 witness
  showing $|a| \ge |b|$ is sufficient but not necessary.
- `Papers.arxiv_2609_35844.isBinaryFloatVec_vecSumSweep`,
  `Papers.arxiv_2609_35844.wordSum_vecSumSweep`: unconditional grid and sum preservation of
  Stage (0).
- `Papers.arxiv_2609_35844.tailFoldRun_eq_sum_sub_err`,
  `Papers.arxiv_2609_35844.isBinaryFloatVec_tailFold`,
  `Papers.arxiv_2609_35844.wordSum_tailFold`: Stage (1) running-sum telescoping identity and
  tail-fold sum relation.
- `Papers.arxiv_2609_35844.FastTwoSumSweepExpCond`,
  `Papers.arxiv_2609_35844.FastTwoSumRoundExpCond`,
  `Papers.arxiv_2609_35844.FastTwoSumChainExpCond`,
  `Papers.arxiv_2609_35844.isBinaryFloatVec_fastTwoSumChain`,
  `Papers.arxiv_2609_35844.wordSum_fastTwoSumChain`: gate-wise exponent-condition predicates and
  Stage (2) invariants.
- `Papers.arxiv_2609_35844.prop_sum_relation`,
  `Papers.arxiv_2609_35844.prop_sum_relation_eq`,
  `Papers.arxiv_2609_35844.prop_sum_relation_nonvacuous`: Proposition 1 (Equation (4)), its
  $n = K$ exact sum-preservation corollary, and a concrete binary64 non-vacuity witness.
- `Papers.arxiv_2609_35844.tailFoldUnguarded_self_doubles_last`,
  `Papers.arxiv_2609_35844.rem_guard_unguarded_nonOverlapping_wrong_sum`: Remark 1 showing that
  omitting the $n > K$ guard doubles the lowest word and produces a non-overlapping binary64 output
  with the wrong sum.

## Source correspondence

- Remark 1 (, `renorm_pair_arxiv.tex:275-285`):
  `tailFoldUnguarded_self_doubles_last`, `rem_guard_unguarded_nonOverlapping_wrong_sum`.
- Lemma 1 (, `renorm_pair_arxiv.tex:318-322`): `lemma_twoSum_unconditional`.
- Lemma 2 (, `renorm_pair_arxiv.tex:324-330`): `FastTwoSumExpCond`,
  `fastTwoSumExpCond_of_abs_le`, `exists_fastTwoSumExpCond_of_abs_lt_binary64`,
  `lemma_fastTwoSum_expCond`.
- Proposition 1 (, , `renorm_pair_arxiv.tex:332-360`):
  `prop_sum_relation`, `prop_sum_relation_eq`, `prop_sum_relation_nonvacuous`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_35844

open FloatingPoint

/-! ### Private grid helpers for Lemma 2 (`s - a` representability) -/

private lemma two_mul_zpow_two (e : ℤ) :
    (2 : ℝ) ^ e + (2 : ℝ) ^ e = (2 : ℝ) ^ (e + 1) := by
  rw [← two_mul, mul_comm]
  conv_lhs => arg 2; rw [← zpow_one (2 : ℝ)]
  rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]

private lemma isBinaryFloat_int_mul_zpow_of_natAbs_le {p : ℕ} (hp : 1 ≤ p) {k r : ℤ}
    (hk : k.natAbs ≤ 2 ^ p) : IsBinaryFloat p ((k : ℝ) * (2 : ℝ) ^ r) := by
  by_cases hk0 : k = 0
  · subst hk0; simp [isBinaryFloat_zero]
  · have hpos : 1 ≤ k.natAbs := Int.natAbs_pos.mpr hk0
    rcases hk.eq_or_lt with hEq | hLt
    · rcases Int.natAbs_eq k with h1 | h1
      · have hk_eq : k = (2 ^ p : ℤ) := by rw [h1, hEq]; rfl
        rw [hk_eq]
        have hval : ((2 ^ p : ℤ) : ℝ) * (2 : ℝ) ^ r = (2 : ℝ) ^ (r + (p : ℤ)) := by
          push_cast; rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), add_comm]
        rw [hval]
        exact isBinaryFloat_zpow_two hp (r + (p : ℤ))
      · have hk_eq : k = -(2 ^ p : ℤ) := by rw [h1, hEq]; rfl
        rw [hk_eq]
        have hval : ((-(2 ^ p : ℤ) : ℤ) : ℝ) * (2 : ℝ) ^ r = -((2 : ℝ) ^ (r + (p : ℤ))) := by
          rw [Int.cast_neg, Int.cast_pow, Int.cast_ofNat, neg_mul, ← zpow_natCast,
            ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), add_comm]
        rw [hval]
        exact (isBinaryFloat_zpow_two hp (r + (p : ℤ))).neg
    · have hlog_lo : 2 ^ Nat.log 2 k.natAbs ≤ k.natAbs :=
        Nat.pow_log_le_self 2 (by omega)
      have hk_lt : Nat.log 2 k.natAbs < p := by
        by_contra hle
        have hpow : 2 ^ p ≤ 2 ^ Nat.log 2 k.natAbs :=
          Nat.pow_le_pow_right (by norm_num) (Nat.le_of_not_lt hle)
        omega
      set j : ℕ := (p - 1) - Nat.log 2 k.natAbs
      have hj_add : Nat.log 2 k.natAbs + j = p - 1 := by omega
      have hlog_hi : k.natAbs < 2 ^ (Nat.log 2 k.natAbs + 1) :=
        Nat.lt_pow_succ_log_self (by norm_num) k.natAbs
      set m' : ℤ := k * ((2 ^ j : ℕ) : ℤ)
      have hm'_abs : m'.natAbs = k.natAbs * 2 ^ j := by simp [m', Int.natAbs_mul]
      have hm'_lo : 2 ^ (p - 1) ≤ m'.natAbs := by
        rw [hm'_abs, ← hj_add, pow_add]
        exact Nat.mul_le_mul_right (2 ^ j) hlog_lo
      have hm'_hi : m'.natAbs < 2 ^ p := by
        rw [hm'_abs, show p = (Nat.log 2 k.natAbs + 1) + j by omega, pow_add]
        exact Nat.mul_lt_mul_of_pos_right hlog_hi (by positivity)
      rw [isBinaryFloat_iff]
      refine Or.inr ⟨r + (p : ℤ) - 1 - (j : ℤ), m', hm'_lo, hm'_hi, ?_⟩
      have hpow : (2 : ℝ) ^ (r + (p : ℤ) - 1 - (j : ℤ) + 1 - (p : ℤ)) =
          (2 : ℝ) ^ (r - (j : ℤ)) := by
        congr 1; ring
      rw [hpow]
      have h2 : (2 : ℝ) ≠ 0 := by norm_num
      calc (k : ℝ) * (2 : ℝ) ^ r
          = (k : ℝ) * (2 : ℝ) ^ (j : ℤ) * (2 : ℝ) ^ (r - (j : ℤ)) := by
              rw [mul_assoc, ← zpow_add₀ h2, add_sub_cancel]
        _ = (m' : ℝ) * (2 : ℝ) ^ (r - (j : ℤ)) := by simp [m', zpow_natCast]

private lemma isBinaryFloat_of_eq_int_mul_zpow_of_abs_le {p : ℕ} (hp : 1 ≤ p) {y : ℝ}
    {e k : ℤ} (hy : y = (k : ℝ) * (2 : ℝ) ^ (e + 1 - (p : ℤ)))
    (habs : |y| ≤ (2 : ℝ) ^ (e + 1)) : IsBinaryFloat p y := by
  have hu_pos : (0 : ℝ) < (2 : ℝ) ^ (e + 1 - (p : ℤ)) := by positivity
  have hle_real : (k.natAbs : ℝ) * (2 : ℝ) ^ (e + 1 - (p : ℤ)) ≤
      (2 : ℝ) ^ p * (2 : ℝ) ^ (e + 1 - (p : ℤ)) := by
    have h1 : |y| = (k.natAbs : ℝ) * (2 : ℝ) ^ (e + 1 - (p : ℤ)) := by
      rw [hy, abs_mul, abs_of_pos hu_pos, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    have h2 : (2 : ℝ) ^ (e + 1) = (2 : ℝ) ^ p * (2 : ℝ) ^ (e + 1 - (p : ℤ)) := by
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      congr 1; ring
    linarith
  have hk_real : (k.natAbs : ℝ) ≤ ((2 ^ p : ℕ) : ℝ) := by
    simpa [Nat.cast_pow] using le_of_mul_le_mul_right hle_real hu_pos
  have hk_nat : k.natAbs ≤ 2 ^ p := by exact_mod_cast hk_real
  rw [hy]
  exact isBinaryFloat_int_mul_zpow_of_natAbs_le hp hk_nat

private lemma exists_int_mul_zpow_of_isBinaryFloat {p : ℕ} (hp : 1 ≤ p) {x : ℝ}
    (hx : IsBinaryFloat p x) (hne : x ≠ 0) :
    ∃ m : ℤ, m.natAbs < 2 ^ p ∧ x = (m : ℝ) * (2 : ℝ) ^ (binadeExponent x + 1 - (p : ℤ)) := by
  rw [isBinaryFloat_iff] at hx
  rcases hx with rfl | ⟨e, m, hlo, hhi, rfl⟩
  · exact False.elim (hne rfl)
  · have hu_pos : (0 : ℝ) < (2 : ℝ) ^ (e + 1 - (p : ℤ)) := by positivity
    have hexp : binadeExponent ((m : ℝ) * (2 : ℝ) ^ (e + 1 - (p : ℤ))) = e := by
      rw [binadeExponent_eq_iff hne, abs_mul, abs_of_pos hu_pos,
        show |(m : ℝ)| = (m.natAbs : ℝ) by rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]]
      refine ⟨?_, ?_⟩
      · have h1 : (2 : ℝ) ^ (p - 1) ≤ (m.natAbs : ℝ) := by exact_mod_cast hlo
        calc (2 : ℝ) ^ e
            = (2 : ℝ) ^ (p - 1) * (2 : ℝ) ^ (e + 1 - (p : ℤ)) := by
              rw [← zpow_natCast, show ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 by omega,
                ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
              congr 1; ring
          _ ≤ (m.natAbs : ℝ) * (2 : ℝ) ^ (e + 1 - (p : ℤ)) :=
              mul_le_mul_of_nonneg_right h1 hu_pos.le
      · have h2 : (m.natAbs : ℝ) < (2 : ℝ) ^ p := by exact_mod_cast hhi
        calc (m.natAbs : ℝ) * (2 : ℝ) ^ (e + 1 - (p : ℤ))
            < (2 : ℝ) ^ p * (2 : ℝ) ^ (e + 1 - (p : ℤ)) :=
              mul_lt_mul_of_pos_right h2 hu_pos
          _ = (2 : ℝ) ^ (e + 1) := by
              rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
              congr 1; ring
    exact ⟨m, hhi, by rw [hexp]⟩

private lemma exists_int_mul_zpow_of_le_binadeExponent {p : ℕ} (hp : 1 ≤ p) {x : ℝ}
    (hx : IsBinaryFloat p x) (hne : x ≠ 0) {e : ℤ} (he : e ≤ binadeExponent x) :
    ∃ k : ℤ, x = (k : ℝ) * (2 : ℝ) ^ (e + 1 - (p : ℤ)) := by
  obtain ⟨m, _, hm_eq⟩ := exists_int_mul_zpow_of_isBinaryFloat hp hx hne
  set d : ℕ := (binadeExponent x - e).toNat
  have hd : (d : ℤ) = binadeExponent x - e := Int.toNat_of_nonneg (by omega)
  refine ⟨m * (2 ^ d : ℤ), ?_⟩
  conv_lhs => rw [hm_eq]
  push_cast
  rw [mul_assoc, ← zpow_natCast, hd, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  congr 2; ring

private lemma abs_le_sub_ulp_of_isBinaryFloat {p : ℕ} (hp : 1 ≤ p) {x : ℝ}
    (hx : IsBinaryFloat p x) (hne : x ≠ 0) :
    |x| ≤ (2 : ℝ) ^ (binadeExponent x + 1) -
      (2 : ℝ) ^ (binadeExponent x + 1 - (p : ℤ)) := by
  obtain ⟨m, hm_hi, hm_eq⟩ := exists_int_mul_zpow_of_isBinaryFloat hp hx hne
  have hm_le : |(m : ℝ)| ≤ (2 : ℝ) ^ p - 1 := by
    have hm_nat : m.natAbs ≤ 2 ^ p - 1 := Nat.le_pred_of_lt hm_hi
    have hpos : 1 ≤ 2 ^ p := Nat.one_le_pow _ 2 (by norm_num)
    have hcast : (m.natAbs : ℝ) ≤ ((2 ^ p - 1 : ℕ) : ℝ) := by exact_mod_cast hm_nat
    rw [Nat.cast_sub hpos, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at hcast
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    exact hcast
  have hu_pos : (0 : ℝ) < (2 : ℝ) ^ (binadeExponent x + 1 - (p : ℤ)) := by positivity
  conv_lhs => rw [hm_eq, abs_mul, abs_of_pos hu_pos]
  calc |(m : ℝ)| * (2 : ℝ) ^ (binadeExponent x + 1 - (p : ℤ))
      ≤ ((2 : ℝ) ^ p - 1) * (2 : ℝ) ^ (binadeExponent x + 1 - (p : ℤ)) :=
        mul_le_mul_of_nonneg_right hm_le hu_pos.le
    _ = (2 : ℝ) ^ (binadeExponent x + 1) -
          (2 : ℝ) ^ (binadeExponent x + 1 - (p : ℤ)) := by
        rw [sub_mul, one_mul, ← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        congr 2; ring

private lemma exists_int_mul_ulp_rnBinade_of_le (p : ℕ) {x : ℝ} (hne : x ≠ 0) {e : ℤ}
    (he : e ≤ binadeExponent x) :
    ∃ k : ℤ, rnBinade p x = (k : ℝ) * (2 : ℝ) ^ (e + 1 - (p : ℤ)) := by
  have hbase : rnBinade p x =
      (roundEven (x / binadeUlp p x) : ℝ) * (2 : ℝ) ^ (binadeExponent x + 1 - (p : ℤ)) := by
    rw [rnBinade_of_ne_zero p hne, binadeUlp_of_ne_zero p hne]
  set d : ℕ := (binadeExponent x - e).toNat
  have hd : (d : ℤ) = binadeExponent x - e := Int.toNat_of_nonneg (by omega)
  refine ⟨roundEven (x / binadeUlp p x) * (2 ^ d : ℤ), ?_⟩
  rw [hbase]
  push_cast
  rw [mul_assoc, ← zpow_natCast, hd, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  congr 2; ring

private lemma isBinaryFloat_rnBinade_add_sub_left {p : ℕ} (hp : 1 ≤ p) {a b : ℝ}
    (ha : IsBinaryFloat p a) (hb : IsBinaryFloat p b)
    (hord : a = 0 ∨ b = 0 ∨ binadeExponent b ≤ binadeExponent a) :
    IsBinaryFloat p (rnBinade p (a + b) - a) := by
  rcases hord with rfl | rfl | hba
  · simpa [rnBinade_eq_self_of_isBinaryFloat hp hb] using hb
  · simp [rnBinade_eq_self_of_isBinaryFloat hp ha]
  · by_cases ha0 : a = 0
    · subst ha0; simpa [rnBinade_eq_self_of_isBinaryFloat hp hb] using hb
    · by_cases hb0 : b = 0
      · subst hb0; simp [rnBinade_eq_self_of_isBinaryFloat hp ha]
      · by_cases hab0 : a + b = 0
        · rw [hab0, rnBinade_zero, zero_sub]
          exact ha.neg
        · set s := rnBinade p (a + b)
          set ea := binadeExponent a
          set eb := binadeExponent b
          set es := binadeExponent (a + b)
          rcases le_or_gt es eb with hsb | hbs
          · obtain ⟨ka, hka⟩ :=
              exists_int_mul_zpow_of_le_binadeExponent hp ha ha0 (le_trans hsb hba)
            obtain ⟨kb, hkb⟩ := exists_int_mul_zpow_of_le_binadeExponent hp hb hb0 hsb
            have hu_pos : 0 < binadeUlp p (a + b) := binadeUlp_pos p hab0
            have hsum_eq : a + b = ((ka + kb : ℤ) : ℝ) * binadeUlp p (a + b) := by
              rw [binadeUlp_of_ne_zero p hab0, Int.cast_add, add_mul, ← hka, ← hkb]
            have hs_eq : s = a + b := by
              have hdiv : (a + b) / binadeUlp p (a + b) = ((ka + kb : ℤ) : ℝ) := by
                conv_lhs => arg 1; rw [hsum_eq]
                exact mul_div_cancel_right₀ _ hu_pos.ne'
              change rnBinade p (a + b) = a + b
              rw [rnBinade_of_ne_zero p hab0, hdiv, roundEven_intCast, ← hsum_eq]
            rw [hs_eq, show a + b - a = b by ring]
            exact hb
          · have hes_le : es ≤ ea + 1 := by
              have hpow_le : (2 : ℝ) ^ (eb + 1) ≤ (2 : ℝ) ^ (ea + 1) :=
                zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
              have hab_lt : |a + b| < (2 : ℝ) ^ (ea + 2) := by
                calc |a + b| ≤ |a| + |b| := abs_add_le a b
                  _ < (2 : ℝ) ^ (ea + 1) + (2 : ℝ) ^ (eb + 1) :=
                      add_lt_add (abs_lt_zpow_binadeExponent_add_one ha0)
                        (abs_lt_zpow_binadeExponent_add_one hb0)
                  _ ≤ (2 : ℝ) ^ (ea + 1) + (2 : ℝ) ^ (ea + 1) := by linarith
                  _ = (2 : ℝ) ^ (ea + 2) := by rw [two_mul_zpow_two, add_assoc]; norm_num
              have hpow_lt : (2 : ℝ) ^ es < (2 : ℝ) ^ (ea + 2) :=
                lt_of_le_of_lt (zpow_binadeExponent_le_abs hab0) hab_lt
              have : es < ea + 2 :=
                (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hpow_lt
              omega
            have herr : |s - (a + b)| ≤ (2 : ℝ) ^ (es - (p : ℤ)) := by
              have hhalf := abs_rnBinade_sub_le_half_ulp p (a + b)
              rw [binadeUlp_of_ne_zero p hab0] at hhalf
              have heq : (2 : ℝ) ^ (es + 1 - (p : ℤ)) / 2 = (2 : ℝ) ^ (es - (p : ℤ)) := by
                rw [show es + 1 - (p : ℤ) = (es - (p : ℤ)) + 1 by ring, ← two_mul_zpow_two]
                ring
              rwa [heq] at hhalf
            rcases lt_or_ge es ea with hlt | hge
            · obtain ⟨ks, hks⟩ := exists_int_mul_ulp_rnBinade_of_le p hab0 le_rfl
              obtain ⟨ka, hka⟩ := exists_int_mul_zpow_of_le_binadeExponent hp ha ha0 hlt.le
              have hdiff_eq : s - a = ((ks - ka : ℤ) : ℝ) * (2 : ℝ) ^ (es + 1 - (p : ℤ)) := by
                rw [Int.cast_sub, sub_mul, ← hks, ← hka]
              have habs : |s - a| ≤ (2 : ℝ) ^ (es + 1) := by
                have hb_lt : |b| < (2 : ℝ) ^ (eb + 1) := abs_lt_zpow_binadeExponent_add_one hb0
                have heb_le : (2 : ℝ) ^ (eb + 1) ≤ (2 : ℝ) ^ es :=
                  zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
                have herr_le : (2 : ℝ) ^ (es - (p : ℤ)) ≤ (2 : ℝ) ^ (es - 1) :=
                  zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
                have htri : |s - a| ≤ |s - (a + b)| + |b| := by
                  rw [show s - a = (s - (a + b)) + b by ring]
                  exact abs_add_le _ _
                have h1 : (2 : ℝ) ^ (es - 1) + (2 : ℝ) ^ (es - 1) = (2 : ℝ) ^ es := by
                  rw [two_mul_zpow_two, sub_add_cancel]
                have h2 : (2 : ℝ) ^ es + (2 : ℝ) ^ es = (2 : ℝ) ^ (es + 1) := two_mul_zpow_two es
                have hpos : (0 : ℝ) < (2 : ℝ) ^ (es - 1) := by positivity
                linarith
              exact isBinaryFloat_of_eq_int_mul_zpow_of_abs_le hp hdiff_eq habs
            · obtain ⟨ks, hks⟩ := exists_int_mul_ulp_rnBinade_of_le p hab0 hge
              obtain ⟨ka, hka⟩ := exists_int_mul_zpow_of_le_binadeExponent hp ha ha0 le_rfl
              have hdiff_eq : s - a = ((ks - ka : ℤ) : ℝ) * (2 : ℝ) ^ (ea + 1 - (p : ℤ)) := by
                rw [Int.cast_sub, sub_mul, ← hks, ← hka]
              have habs : |s - a| ≤ (2 : ℝ) ^ (ea + 1) := by
                have hb_sub : |b| ≤ (2 : ℝ) ^ (eb + 1) - (2 : ℝ) ^ (eb + 1 - (p : ℤ)) :=
                  abs_le_sub_ulp_of_isBinaryFloat hp hb hb0
                have hb_le : |b| ≤ (2 : ℝ) ^ (ea + 1) - (2 : ℝ) ^ (ea + 1 - (p : ℤ)) := by
                  have hfact : (2 : ℝ) ^ (eb + 1) - (2 : ℝ) ^ (eb + 1 - (p : ℤ)) =
                      ((2 : ℝ) ^ p - 1) * (2 : ℝ) ^ (eb + 1 - (p : ℤ)) := by
                    rw [sub_mul, one_mul, ← zpow_natCast,
                      ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
                    congr 2; ring
                  have hfact_a : (2 : ℝ) ^ (ea + 1) - (2 : ℝ) ^ (ea + 1 - (p : ℤ)) =
                      ((2 : ℝ) ^ p - 1) * (2 : ℝ) ^ (ea + 1 - (p : ℤ)) := by
                    rw [sub_mul, one_mul, ← zpow_natCast,
                      ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
                    congr 2; ring
                  have hcoeff : 0 ≤ (2 : ℝ) ^ p - 1 := by
                    have : (1 : ℝ) ≤ (2 : ℝ) ^ p := one_le_pow₀ (by norm_num)
                    linarith
                  have hpow : (2 : ℝ) ^ (eb + 1 - (p : ℤ)) ≤ (2 : ℝ) ^ (ea + 1 - (p : ℤ)) :=
                    zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
                  linarith [mul_le_mul_of_nonneg_left hpow hcoeff]
                have herr_a : |s - (a + b)| ≤ (2 : ℝ) ^ (ea + 1 - (p : ℤ)) :=
                  le_trans herr (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega))
                have htri : |s - a| ≤ |s - (a + b)| + |b| := by
                  rw [show s - a = (s - (a + b)) + b by ring]
                  exact abs_add_le _ _
                linarith
              exact isBinaryFloat_of_eq_int_mul_zpow_of_abs_le hp hdiff_eq habs

/-! ### Section III: Lemmas 1 and 2 (`TwoSum` and `FastTwoSum`) -/

/-- **Lemma 1** (, `renorm_pair_arxiv.tex:318-322`): Knuth--M\o ller
$\mathrm{TwoSum}$ satisfies $s + e = a + b$ and $e = a + b - s$ unconditionally for any
precision-$p$ binary floats $a, b$ ($p \ge 1$), with both outputs on the precision-$p$ grid. -/
theorem lemma_twoSum_unconditional {p : ℕ} (hp : 1 ≤ p) {a b : ℝ}
    (ha : IsBinaryFloat p a) (hb : IsBinaryFloat p b) :
    (twoSum p a b).1 + (twoSum p a b).2 = a + b ∧
      (twoSum p a b).2 = a + b - (twoSum p a b).1 ∧
      IsBinaryFloat p (twoSum p a b).1 ∧
      IsBinaryFloat p (twoSum p a b).2 := by
  obtain ⟨hsum, herr, hflt2⟩ := twoSum_exact hp ha hb
  refine ⟨hsum, herr, ?_, hflt2⟩
  rw [twoSum_fst]
  exact isBinaryFloat_rnBinade hp (a + b)

/-- Exponent condition for Dekker's $\mathrm{FastTwoSum}$ (`renorm_pair_arxiv.tex:314-316, 325`):
either $a = 0$, or $b = 0$, or $e_b \le e_a$ where $e_x = \lfloor \log_2 |x| \rfloor$. -/
def FastTwoSumExpCond (a b : ℝ) : Prop :=
  a = 0 ∨ b = 0 ∨ binadeExponent b ≤ binadeExponent a

theorem fastTwoSumExpCond_def (a b : ℝ) :
    FastTwoSumExpCond a b = (a = 0 ∨ b = 0 ∨ binadeExponent b ≤ binadeExponent a) := by rfl

@[simp]
theorem fastTwoSumExpCond_iff (a b : ℝ) :
    FastTwoSumExpCond a b ↔ a = 0 ∨ b = 0 ∨ binadeExponent b ≤ binadeExponent a := by rfl

/-- The magnitude ordering $|b| \le |a|$ is sufficient for `FastTwoSumExpCond a b`
(`renorm_pair_arxiv.tex:314-315`). -/
theorem fastTwoSumExpCond_of_abs_le {a b : ℝ} (hle : |b| ≤ |a|) :
    FastTwoSumExpCond a b := by
  rw [fastTwoSumExpCond_iff]
  by_cases ha : a = 0
  · exact Or.inl ha
  · by_cases hb : b = 0
    · exact Or.inr (Or.inl hb)
    · right; right
      have hpow : (2 : ℝ) ^ binadeExponent b < (2 : ℝ) ^ (binadeExponent a + 1) :=
        lt_of_le_of_lt (le_trans (zpow_binadeExponent_le_abs hb) hle)
          (abs_lt_zpow_binadeExponent_add_one ha)
      have hlt : binadeExponent b < binadeExponent a + 1 :=
        (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hpow
      omega

/-- Concrete binary64 witness (`renorm_pair_arxiv.tex:314-316`) showing that $|a| \ge |b|$ is
sufficient but not necessary for `FastTwoSumExpCond` and $\mathrm{FastTwoSum}$ exactness:
$a = 1$ and $b = -3/2$ satisfy $e_a = e_b = 0$ and $|a| < |b|$, yet $\mathrm{FastTwoSum}(a, b)$ is
exact. -/
theorem exists_fastTwoSumExpCond_of_abs_lt_binary64 :
    ∃ a b : ℝ, IsBinaryFloat 53 a ∧ IsBinaryFloat 53 b ∧
      FastTwoSumExpCond a b ∧ |a| < |b| ∧
      (fast2Sum 53 a b).1 + (fast2Sum 53 a b).2 = a + b := by
  refine ⟨1, -(3 / 2 : ℝ), isBinaryFloat_one (by omega), ?_, ?_, ?_, ?_⟩
  · have hb_eq : -(3 / 2 : ℝ) = ((-3 : ℤ) : ℝ) * (2 : ℝ) ^ (-1 : ℤ) := by norm_num
    rw [hb_eq]
    exact isBinaryFloat_int_mul_zpow_of_natAbs_le (p := 53) (by omega) (by norm_num)
  · rw [fastTwoSumExpCond_iff]
    right; right
    have hb_exp : binadeExponent (-(3 / 2 : ℝ)) = 0 := by
      rw [binadeExponent_eq_iff (by norm_num)]
      norm_num
    rw [hb_exp, binadeExponent_one]
  · norm_num
  · have hb_flt : IsBinaryFloat 53 (-(3 / 2 : ℝ)) := by
      have hb_eq : -(3 / 2 : ℝ) = ((-3 : ℤ) : ℝ) * (2 : ℝ) ^ (-1 : ℤ) := by norm_num
      rw [hb_eq]
      exact isBinaryFloat_int_mul_zpow_of_natAbs_le (p := 53) (by omega) (by norm_num)
    have hb_exp : binadeExponent (-(3 / 2 : ℝ)) = 0 := by
      rw [binadeExponent_eq_iff (by norm_num)]
      norm_num
    exact (fast2Sum_exact_of_binadeExponent_le (p := 53) (by omega)
      (isBinaryFloat_one (by omega)) hb_flt
      (Or.inr (Or.inr (by rw [hb_exp, binadeExponent_one])))).1

/-- **Lemma 2** (, `renorm_pair_arxiv.tex:324-330`): under the exponent condition
`FastTwoSumExpCond a b`, letting $(s, e) = \mathrm{FastTwoSum}(a, b)$,
1. $s - a$ is exactly representable as a precision-$p$ binary float;
2. $\mathrm{fl}(s - a) = s - a$;
3. $a + b - s$ is exactly representable as a precision-$p$ binary float;
4. $e = a + b - s$;
5. $s + e = a + b$;
and both $s$ and $e$ lie on the precision-$p$ binary floating-point grid. -/
theorem lemma_fastTwoSum_expCond {p : ℕ} (hp : 1 ≤ p) {a b : ℝ}
    (ha : IsBinaryFloat p a) (hb : IsBinaryFloat p b)
    (hord : FastTwoSumExpCond a b) :
    let s := (fast2Sum p a b).1
    let e := (fast2Sum p a b).2
    IsBinaryFloat p (s - a) ∧
      rnBinade p (s - a) = s - a ∧
      IsBinaryFloat p (a + b - s) ∧
      e = a + b - s ∧
      s + e = a + b ∧
      IsBinaryFloat p s ∧
      IsBinaryFloat p e := by
  dsimp only
  rw [fastTwoSumExpCond_iff] at hord
  obtain ⟨hsum, herr, hflt_e⟩ := fast2Sum_exact_of_binadeExponent_le hp ha hb hord
  have hflt_s : IsBinaryFloat p (fast2Sum p a b).1 := by
    rw [fast2Sum_fst]
    exact isBinaryFloat_rnBinade hp (a + b)
  have hflt_sa : IsBinaryFloat p ((fast2Sum p a b).1 - a) := by
    rw [fast2Sum_fst]
    exact isBinaryFloat_rnBinade_add_sub_left hp ha hb hord
  have hrn_sa : rnBinade p ((fast2Sum p a b).1 - a) = (fast2Sum p a b).1 - a :=
    rnBinade_eq_self_of_isBinaryFloat hp hflt_sa
  have hflt_rem : IsBinaryFloat p (a + b - (fast2Sum p a b).1) := by
    rwa [← herr]
  exact ⟨hflt_sa, hrn_sa, hflt_rem, herr, hsum, hflt_s, hflt_e⟩

/-! ### Stage (0) invariants (`vecSumSweep`) -/

private lemma isBinaryFloatVec_sweepDown_twoSum {p n : ℕ} (hp : 1 ≤ p) :
    ∀ {m : ℕ} {v : ℕ → ℝ}, m ≤ n - 1 → IsBinaryFloatVec p n v →
      IsBinaryFloatVec p n (sweepDown (updatePair (twoSum p)) m v)
  | 0, _, _, hv => by rw [sweepDown_zero]; exact hv
  | m + 1, v, hm, hv => by
    rw [sweepDown_succ]
    have hlt : m + 1 < n := by omega
    have hvm : IsBinaryFloat p (v m) := (isBinaryFloatVec_iff p n v).mp hv m (by omega)
    have hvm1 : IsBinaryFloat p (v (m + 1)) := (isBinaryFloatVec_iff p n v).mp hv (m + 1) hlt
    have hts := lemma_twoSum_unconditional hp hvm hvm1
    exact isBinaryFloatVec_sweepDown_twoSum hp (by omega)
      (isBinaryFloatVec_updatePair (twoSum p) hv hts.2.2.1 hts.2.2.2)

private lemma wordSum_sweepDown_twoSum {p n : ℕ} (hp : 1 ≤ p) :
    ∀ {m : ℕ} {v : ℕ → ℝ}, m ≤ n - 1 → IsBinaryFloatVec p n v →
      wordSum n (sweepDown (updatePair (twoSum p)) m v) = wordSum n v
  | 0, _, _, _ => by rw [sweepDown_zero]
  | m + 1, v, hm, hv => by
    rw [sweepDown_succ]
    have hlt : m + 1 < n := by omega
    have hvm : IsBinaryFloat p (v m) := (isBinaryFloatVec_iff p n v).mp hv m (by omega)
    have hvm1 : IsBinaryFloat p (v (m + 1)) := (isBinaryFloatVec_iff p n v).mp hv (m + 1) hlt
    have hts := lemma_twoSum_unconditional hp hvm hvm1
    have hv' : IsBinaryFloatVec p n (updatePair (twoSum p) m v) :=
      isBinaryFloatVec_updatePair (twoSum p) hv hts.2.2.1 hts.2.2.2
    rw [wordSum_sweepDown_twoSum hp (by omega) hv',
      wordSum_updatePair_eq_of_add_eq (twoSum p) hlt v hts.1]

/-- Stage (0) (`vecSumSweep`) unconditionally preserves the precision-$p$ binary floating-point
grid on the $n$-word array. -/
theorem isBinaryFloatVec_vecSumSweep {p n : ℕ} (hp : 1 ≤ p) {v : ℕ → ℝ}
    (hv : IsBinaryFloatVec p n v) :
    IsBinaryFloatVec p n (vecSumSweep p n v) := by
  rw [vecSumSweep_def]
  exact isBinaryFloatVec_sweepDown_twoSum hp le_rfl hv

/-- Stage (0) (`vecSumSweep`) unconditionally preserves the exact word sum (,
`renorm_pair_arxiv.tex:347-349`). -/
theorem wordSum_vecSumSweep {p n : ℕ} (hp : 1 ≤ p) {v : ℕ → ℝ}
    (hv : IsBinaryFloatVec p n v) :
    wordSum n (vecSumSweep p n v) = wordSum n v := by
  rw [vecSumSweep_def]
  exact wordSum_sweepDown_twoSum hp le_rfl hv

/-! ### Stage (1) invariants (`tailFoldRun`, `tailFoldErr`, `tailFold`) -/

private lemma sum_Icc_pred_left {a b : ℕ} (h1 : 1 ≤ a) (hab : a ≤ b) (f : ℕ → ℝ) :
    ∑ i ∈ Finset.Icc (a - 1) b, f i = f (a - 1) + ∑ i ∈ Finset.Icc a b, f i := by
  have ha : a - 1 + 1 = a := by omega
  have hle : a - 1 ≤ b := by omega
  have hmem : a - 1 ∉ Finset.Icc a b := by
    simp only [Finset.mem_Icc, not_and]
    intro h; omega
  have heq : Finset.Icc (a - 1) b = insert (a - 1) (Finset.Icc a b) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [heq, Finset.sum_insert hmem]

/-- Inductive identity for the Stage (1) running accumulator (`renorm_pair_arxiv.tex:349-353`):
for $K < n$ and $0 \le j \le n - 1 - K$,
$t_j = \sum_{i = n - 1 - j}^{n - 1} w_i - \sum_{m = 1}^{j} \delta_m$. -/
theorem tailFoldRun_eq_sum_sub_err (p n K : ℕ) (w : ℕ → ℝ) (hKn : K < n) :
    ∀ {j : ℕ}, j ≤ n - 1 - K →
      tailFoldRun p n w j =
        (∑ i ∈ Finset.Icc (n - 1 - j) (n - 1), w i) -
          ∑ m ∈ Finset.Icc 1 j, tailFoldErr p n K w m
  | 0, _ => by
    simp [tailFoldRun_zero]
  | j + 1, hj => by
    have ih := tailFoldRun_eq_sum_sub_err p n K w hKn (j := j) (by omega)
    have herr := tailFoldErr_of_lt p n K w (j := j + 1) (by omega) (by omega)
    have hsub : n - 1 - (j + 1) = n - 1 - j - 1 := by omega
    have hsum1 :
        ∑ i ∈ Finset.Icc (n - 1 - (j + 1)) (n - 1), w i =
          w (n - 1 - (j + 1)) + ∑ i ∈ Finset.Icc (n - 1 - j) (n - 1), w i := by
      rw [hsub]
      exact sum_Icc_pred_left (by omega) (by omega) w
    have hsum2 :
        ∑ m ∈ Finset.Icc 1 (j + 1), tailFoldErr p n K w m =
          (∑ m ∈ Finset.Icc 1 j, tailFoldErr p n K w m) + tailFoldErr p n K w (j + 1) :=
      Finset.sum_Icc_succ_top (by omega) (fun m ↦ tailFoldErr p n K w m)
    rw [hsum1, hsum2]
    have hstep : tailFoldRun p n w (j + 1) =
        tailFoldRun p n w j + w (n - 1 - (j + 1)) - tailFoldErr p n K w (j + 1) := by
      rw [herr]
      simp only [Nat.add_sub_cancel]
      ring
    linarith

/-- Stage (1) (`tailFold`) preserves the precision-$p$ binary floating-point grid on the $K$
retained words. -/
theorem isBinaryFloatVec_tailFold {p n K : ℕ} (hp : 1 ≤ p) (hKn : K ≤ n) {w : ℕ → ℝ}
    (hw : IsBinaryFloatVec p n w) :
    IsBinaryFloatVec p K (tailFold p n K w) := by
  by_cases hlt : K < n
  · rw [tailFold_of_lt p hlt, isBinaryFloatVec_iff]
    intro i hi
    by_cases heq : i = K - 1
    · subst heq
      rw [Function.update_self]
      exact isBinaryFloat_rnBinade hp _
    · rw [Function.update_of_ne heq]
      exact (isBinaryFloatVec_iff p n w).mp hw i (by omega)
  · rw [tailFold_of_le p (by omega)]
    exact hw.mono hKn

private lemma wordSum_add_sum_Icc {K n : ℕ} (hKn : K < n) (w : ℕ → ℝ) :
    wordSum K w + ∑ i ∈ Finset.Icc K (n - 1), w i = wordSum n w := by
  rw [wordSum_def, wordSum_def]
  have h1 : Finset.Icc K (n - 1) = Finset.Ico K n := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  have hrange : ∀ m : ℕ, Finset.range m = Finset.Ico 0 m := by
    intro m; ext x; simp
  rw [h1, hrange K, hrange n]
  exact Finset.sum_Ico_consecutive w (Nat.zero_le K) (le_of_lt hKn)

/-- Stage (1) (`tailFold`) exact sum relation (`renorm_pair_arxiv.tex:349-356`):
$\sum_{k=0}^{K-1} u_k = \sum_{i=0}^{n-1} w_i - \sum_{j=1}^{n-K} \delta_j$. -/
theorem wordSum_tailFold (p : ℕ) {n K : ℕ} (hK : 1 ≤ K) (hKn : K ≤ n) (w : ℕ → ℝ) :
    wordSum K (tailFold p n K w) =
      wordSum n w - ∑ j ∈ Finset.Icc 1 (n - K), tailFoldErr p n K w j := by
  rcases hKn.eq_or_lt with rfl | hlt
  · rw [tailFold_self, Nat.sub_self]
    have hemp : Finset.Icc 1 0 = ∅ := by decide
    rw [hemp, Finset.sum_empty, sub_zero]
  · have hK_eq : (K - 1) + 1 = K := by omega
    have hcongr : wordSum (K - 1) (tailFold p n K w) = wordSum (K - 1) w := by
      refine wordSum_congr (fun i hi ↦ ?_)
      rw [tailFold_of_lt p hlt, Function.update_of_ne (by omega)]
    have hlast : tailFold p n K w (K - 1) =
        w (K - 1) + tailFoldRun p n w (n - 1 - K) - tailFoldErr p n K w (n - K) := by
      rw [tailFold_of_lt p hlt, Function.update_self, tailFoldErr_last p n K w hlt]
      ring
    have hrun := tailFoldRun_eq_sum_sub_err p n K w hlt (j := n - 1 - K) le_rfl
    have hidx : n - 1 - (n - 1 - K) = K := by omega
    rw [hidx] at hrun
    have herr_split :
        ∑ j ∈ Finset.Icc 1 (n - K), tailFoldErr p n K w j =
          (∑ m ∈ Finset.Icc 1 (n - 1 - K), tailFoldErr p n K w m) +
            tailFoldErr p n K w (n - K) := by
      have hsucc : n - 1 - K + 1 = n - K := by omega
      conv_lhs => rw [← hsucc]
      rw [Finset.sum_Icc_succ_top (by omega), hsucc]
    have hsplit : wordSum K w = wordSum (K - 1) w + w (K - 1) := by
      conv_lhs => arg 1; rw [← hK_eq]
      exact wordSum_succ (K - 1) w
    have hsplit_u :
        wordSum K (tailFold p n K w) =
          wordSum (K - 1) (tailFold p n K w) + tailFold p n K w (K - 1) := by
      conv_lhs => arg 1; rw [← hK_eq]
      exact wordSum_succ (K - 1) (tailFold p n K w)
    have htotal := wordSum_add_sum_Icc hlt w
    linarith

/-! ### Stage (2) gate-wise exponent conditions and invariants (`fastTwoSumChain`) -/

/-- Gate-wise Lemma 2 exponent condition along a bottom-up $\mathrm{FastTwoSum}$ sweep of $m$
adjacent pairs (`sweepDown (updatePair (fast2Sum p)) m v`). -/
def FastTwoSumSweepExpCond (p : ℕ) : ℕ → (ℕ → ℝ) → Prop
  | 0, _ => True
  | m + 1, v =>
    FastTwoSumExpCond (v m) (v (m + 1)) ∧
      FastTwoSumSweepExpCond p m (updatePair (fast2Sum p) m v)

@[simp]
theorem fastTwoSumSweepExpCond_zero (p : ℕ) (v : ℕ → ℝ) :
    FastTwoSumSweepExpCond p 0 v := trivial

@[simp]
theorem fastTwoSumSweepExpCond_succ (p m : ℕ) (v : ℕ → ℝ) :
    FastTwoSumSweepExpCond p (m + 1) v ↔
      FastTwoSumExpCond (v m) (v (m + 1)) ∧
        FastTwoSumSweepExpCond p m (updatePair (fast2Sum p) m v) := Iff.rfl

/-- Gate-wise Lemma 2 exponent condition for one round of Stage (2) (`fastTwoSumRound p K v`). -/
def FastTwoSumRoundExpCond (p K : ℕ) (v : ℕ → ℝ) : Prop :=
  FastTwoSumSweepExpCond p (K - 1) v

theorem fastTwoSumRoundExpCond_def (p K : ℕ) (v : ℕ → ℝ) :
    FastTwoSumRoundExpCond p K v = FastTwoSumSweepExpCond p (K - 1) v := by rfl

@[simp]
theorem fastTwoSumRoundExpCond_iff (p K : ℕ) (v : ℕ → ℝ) :
    FastTwoSumRoundExpCond p K v ↔ FastTwoSumSweepExpCond p (K - 1) v := by rfl

/-- Gate-wise Lemma 2 exponent condition across all $r$ rounds of Stage (2)
(`fastTwoSumChain p K r v`, matching the hypothesis of Proposition 1,
`renorm_pair_arxiv.tex:334-335`). -/
def FastTwoSumChainExpCond (p K : ℕ) : ℕ → (ℕ → ℝ) → Prop
  | 0, _ => True
  | r + 1, v =>
    FastTwoSumRoundExpCond p K v ∧
      FastTwoSumChainExpCond p K r (fastTwoSumRound p K v)

@[simp]
theorem fastTwoSumChainExpCond_zero (p K : ℕ) (v : ℕ → ℝ) :
    FastTwoSumChainExpCond p K 0 v := trivial

@[simp]
theorem fastTwoSumChainExpCond_succ (p K r : ℕ) (v : ℕ → ℝ) :
    FastTwoSumChainExpCond p K (r + 1) v ↔
      FastTwoSumRoundExpCond p K v ∧
        FastTwoSumChainExpCond p K r (fastTwoSumRound p K v) := Iff.rfl

private lemma isBinaryFloatVec_sweepDown_fast2Sum {p K : ℕ} (hp : 1 ≤ p) :
    ∀ {m : ℕ} {u : ℕ → ℝ}, IsBinaryFloatVec p K u →
      IsBinaryFloatVec p K (sweepDown (updatePair (fast2Sum p)) m u)
  | 0, _, hu => by rw [sweepDown_zero]; exact hu
  | m + 1, u, hu => by
    rw [sweepDown_succ]
    have h1 : IsBinaryFloat p (fast2Sum p (u m) (u (m + 1))).1 := by
      rw [fast2Sum_fst]; exact isBinaryFloat_rnBinade hp _
    have h2 : IsBinaryFloat p (fast2Sum p (u m) (u (m + 1))).2 := by
      rw [fast2Sum_snd]; exact isBinaryFloat_rnBinade hp _
    exact isBinaryFloatVec_sweepDown_fast2Sum hp (isBinaryFloatVec_updatePair (fast2Sum p) hu h1 h2)

private lemma wordSum_sweepDown_fast2Sum {p K : ℕ} (hp : 1 ≤ p) :
    ∀ {m : ℕ} {u : ℕ → ℝ}, m ≤ K - 1 → IsBinaryFloatVec p K u →
      FastTwoSumSweepExpCond p m u →
      wordSum K (sweepDown (updatePair (fast2Sum p)) m u) = wordSum K u
  | 0, _, _, _, _ => by rw [sweepDown_zero]
  | m + 1, u, hm, hu, hcond => by
    rw [fastTwoSumSweepExpCond_succ] at hcond
    rcases hcond with ⟨hgate, hrest⟩
    rw [sweepDown_succ]
    have hlt : m + 1 < K := by omega
    have hum : IsBinaryFloat p (u m) := (isBinaryFloatVec_iff p K u).mp hu m (by omega)
    have hum1 : IsBinaryFloat p (u (m + 1)) := (isBinaryFloatVec_iff p K u).mp hu (m + 1) hlt
    have hfts := lemma_fastTwoSum_expCond hp hum hum1 hgate
    have hu' : IsBinaryFloatVec p K (updatePair (fast2Sum p) m u) :=
      isBinaryFloatVec_updatePair (fast2Sum p) hu hfts.2.2.2.2.2.1 hfts.2.2.2.2.2.2
    rw [wordSum_sweepDown_fast2Sum hp (by omega) hu' hrest,
      wordSum_updatePair_eq_of_add_eq (fast2Sum p) hlt u hfts.2.2.2.2.1]

/-- Stage (2) (`fastTwoSumChain`) preserves the precision-$p$ binary floating-point grid on the
$K$ retained words. -/
theorem isBinaryFloatVec_fastTwoSumChain {p K : ℕ} (hp : 1 ≤ p) :
    ∀ {r : ℕ} {u : ℕ → ℝ}, IsBinaryFloatVec p K u →
      IsBinaryFloatVec p K (fastTwoSumChain p K r u)
  | 0, _, hu => by rw [fastTwoSumChain_zero]; exact hu
  | r + 1, u, hu => by
    rw [fastTwoSumChain_succ]
    have hu' : IsBinaryFloatVec p K (fastTwoSumRound p K u) := by
      rw [fastTwoSumRound_def]
      exact isBinaryFloatVec_sweepDown_fast2Sum hp hu
    exact isBinaryFloatVec_fastTwoSumChain hp hu'

/-- Stage (2) (`fastTwoSumChain`) preserves the exact $K$-word sum whenever the exponent condition
of Lemma 2 holds at every $\mathrm{FastTwoSum}$ gate (`renorm_pair_arxiv.tex:356-357`). -/
theorem wordSum_fastTwoSumChain {p K : ℕ} (hp : 1 ≤ p) :
    ∀ {r : ℕ} {u : ℕ → ℝ}, IsBinaryFloatVec p K u →
      FastTwoSumChainExpCond p K r u →
      wordSum K (fastTwoSumChain p K r u) = wordSum K u
  | 0, _, _, _ => by rw [fastTwoSumChain_zero]
  | r + 1, u, hu, hcond => by
    rw [fastTwoSumChainExpCond_succ] at hcond
    rcases hcond with ⟨hround, hrest⟩
    rw [fastTwoSumChain_succ]
    have hu' : IsBinaryFloatVec p K (fastTwoSumRound p K u) := by
      rw [fastTwoSumRound_def]
      exact isBinaryFloatVec_sweepDown_fast2Sum hp hu
    have hsum_round : wordSum K (fastTwoSumRound p K u) = wordSum K u := by
      rw [fastTwoSumRound_def]
      exact wordSum_sweepDown_fast2Sum hp le_rfl hu ((fastTwoSumRoundExpCond_iff p K u).mp hround)
    rw [wordSum_fastTwoSumChain hp hu' hrest, hsum_round]

/-! ### Proposition 1 (, Equation (4)) and non-vacuity witness -/

/-- **Proposition 1 (Sum relation, Equation (4))** (, ,
`renorm_pair_arxiv.tex:332-360`): if the exponent condition of Lemma 2 holds at every
$\mathrm{FastTwoSum}$ gate of Stage (2), then
$S = \sum_{k=0}^{K-1} z_k + \sum_{j=1}^{n-K} \delta_j$ holds exactly, where $z$ is the output of
`renormBFPair p n K r v` and $\delta_j$ is the rounding error of the $j$-th tail-fold addition. -/
theorem prop_sum_relation {p n K r : ℕ} (hp : 1 ≤ p) (hK : 1 ≤ K) (hKn : K ≤ n)
    {v : ℕ → ℝ} (hv : IsBinaryFloatVec p n v)
    (hcond : FastTwoSumChainExpCond p K r (tailFold p n K (vecSumSweep p n v))) :
    wordSum n v =
      wordSum K (renormBFPair p n K r v) +
        ∑ j ∈ Finset.Icc 1 (n - K), tailFoldErr p n K (vecSumSweep p n v) j := by
  have hw_flt : IsBinaryFloatVec p n (vecSumSweep p n v) :=
    isBinaryFloatVec_vecSumSweep hp hv
  have hw_sum : wordSum n (vecSumSweep p n v) = wordSum n v :=
    wordSum_vecSumSweep hp hv
  have hu_flt : IsBinaryFloatVec p K (tailFold p n K (vecSumSweep p n v)) :=
    isBinaryFloatVec_tailFold hp hKn hw_flt
  have hu_sum :
      wordSum K (tailFold p n K (vecSumSweep p n v)) =
        wordSum n (vecSumSweep p n v) -
          ∑ j ∈ Finset.Icc 1 (n - K), tailFoldErr p n K (vecSumSweep p n v) j :=
    wordSum_tailFold p hK hKn (vecSumSweep p n v)
  have hz_sum :
      wordSum K (renormBFPair p n K r v) =
        wordSum K (tailFold p n K (vecSumSweep p n v)) := by
    rw [renormBFPair_def]
    exact wordSum_fastTwoSumChain hp hu_flt hcond
  linarith

/-- **Proposition 1 ($n = K$ exact sum preservation)** (,
`renorm_pair_arxiv.tex:341, 357-359`): when $n = K$, Stage (1) is skipped by the $n > K$ guard,
so under the Stage (2) exponent condition the output sum equals the input sum exactly. -/
theorem prop_sum_relation_eq {p K r : ℕ} (hp : 1 ≤ p) (hK : 1 ≤ K)
    {v : ℕ → ℝ} (hv : IsBinaryFloatVec p K v)
    (hcond : FastTwoSumChainExpCond p K r (vecSumSweep p K v)) :
    wordSum K (renormBFPair p K K r v) = wordSum K v := by
  have hcond' : FastTwoSumChainExpCond p K r (tailFold p K K (vecSumSweep p K v)) := by
    simpa [tailFold_self] using hcond
  have hrel := prop_sum_relation hp hK le_rfl hv hcond'
  have hemp : Finset.Icc 1 (K - K) = ∅ := by
    rw [Nat.sub_self]; decide
  rw [hemp, Finset.sum_empty, add_zero] at hrel
  exact hrel.symm

private lemma twoSum_binary64_one_zpow54 :
    twoSum 53 1 ((2 : ℝ) ^ (-54 : ℤ)) = (1, (2 : ℝ) ^ (-54 : ℤ)) := by
  have h1 : IsBinaryFloat 53 1 := isBinaryFloat_one (by omega)
  have h2 : IsBinaryFloat 53 ((2 : ℝ) ^ (-54 : ℤ)) := isBinaryFloat_zpow_two (by omega) (-54)
  have hrn : rnBinade 53 (1 + (2 : ℝ) ^ (-54 : ℤ)) = 1 := by
    apply rnBinade_one_add_eq_one_of_le (p := 53) (by omega) (by positivity)
    rw [unitRoundoff_def]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hts := lemma_twoSum_unconditional (p := 53) (by omega) h1 h2
  have hfst : (twoSum 53 1 ((2 : ℝ) ^ (-54 : ℤ))).1 = 1 := by
    rw [twoSum_fst, hrn]
  have hsnd : (twoSum 53 1 ((2 : ℝ) ^ (-54 : ℤ))).2 = (2 : ℝ) ^ (-54 : ℤ) := by
    rw [hts.2.1, hfst]; ring
  exact Prod.ext hfst hsnd

private lemma twoSum_binary64_zpow54_zpow108 :
    twoSum 53 ((2 : ℝ) ^ (-54 : ℤ)) ((2 : ℝ) ^ (-108 : ℤ)) =
      ((2 : ℝ) ^ (-54 : ℤ), (2 : ℝ) ^ (-108 : ℤ)) := by
  have hscale :
      twoSum 53 ((2 : ℝ) ^ (-54 : ℤ)) ((2 : ℝ) ^ (-108 : ℤ)) =
        twoSum 53 (1 * (2 : ℝ) ^ (-54 : ℤ)) ((2 : ℝ) ^ (-54 : ℤ) * (2 : ℝ) ^ (-54 : ℤ)) := by
    congr 1
    · ring
    · rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
  rw [hscale, twoSum_mul_zpow_two, twoSum_binary64_one_zpow54]
  simp only [one_mul, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  norm_num

/-- Non-vacuity witness for Proposition 1 (`prop_sum_relation`) in binary64 ($p = 53$) with
$n = 3$, $K = 2$, $r = 1$, and $v = (1, 2^{-54}, 2^{-108})$: all hypotheses of
`prop_sum_relation` hold jointly and the tail-fold rounding error $\delta_1 = 2^{-108}$ is
explicitly nonzero. -/
theorem prop_sum_relation_nonvacuous :
    let v : ℕ → ℝ := fun i ↦
      if i = 0 then 1 else if i = 1 then (2 : ℝ) ^ (-54 : ℤ) else if i = 2 then (2 : ℝ) ^ (-108 : ℤ)
      else 0
    IsBinaryFloatVec 53 3 v ∧
      FastTwoSumChainExpCond 53 2 1 (tailFold 53 3 2 (vecSumSweep 53 3 v)) ∧
      tailFoldErr 53 3 2 (vecSumSweep 53 3 v) 1 = (2 : ℝ) ^ (-108 : ℤ) ∧
      wordSum 3 v =
        wordSum 2 (renormBFPair 53 3 2 1 v) +
          ∑ j ∈ Finset.Icc 1 (3 - 2), tailFoldErr 53 3 2 (vecSumSweep 53 3 v) j := by
  let v : ℕ → ℝ := fun i ↦
    if i = 0 then 1 else if i = 1 then (2 : ℝ) ^ (-54 : ℤ) else if i = 2 then (2 : ℝ) ^ (-108 : ℤ)
    else 0
  have hv0 : v 0 = 1 := by simp [v]
  have hv1 : v 1 = (2 : ℝ) ^ (-54 : ℤ) := by simp [v]
  have hv2 : v 2 = (2 : ℝ) ^ (-108 : ℤ) := by simp [v]
  have hv_flt : IsBinaryFloatVec 53 3 v := by
    rw [isBinaryFloatVec_iff]
    intro i hi
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
    · rw [hv0]; exact isBinaryFloat_one (by omega)
    · rw [hv1]; exact isBinaryFloat_zpow_two (by omega) (-54)
    · rw [hv2]; exact isBinaryFloat_zpow_two (by omega) (-108)
  have hstep1 : updatePair (twoSum 53) 1 v = v := by
    funext j
    by_cases hj1 : j = 1
    · subst hj1
      rw [updatePair_self, hv1, show (1 : ℕ) + 1 = 2 by rfl, hv2, twoSum_binary64_zpow54_zpow108]
    · by_cases hj2 : j = 2
      · subst hj2
        rw [show (2 : ℕ) = 1 + 1 by rfl, updatePair_succ, hv1, hv2, twoSum_binary64_zpow54_zpow108]
      · exact updatePair_of_ne (twoSum 53) 1 v hj1 hj2
  have hw_eq : vecSumSweep 53 3 v = v := by
    rw [vecSumSweep_three, hstep1]
    funext j
    by_cases hj0 : j = 0
    · subst hj0
      rw [updatePair_self, hv0, show (0 : ℕ) + 1 = 1 by rfl, hv1, twoSum_binary64_one_zpow54]
    · by_cases hj1 : j = 1
      · subst hj1
        rw [show (1 : ℕ) = 0 + 1 by rfl, updatePair_succ, hv0, hv1, twoSum_binary64_one_zpow54]
      · exact updatePair_of_ne (twoSum 53) 0 v hj0 hj1
  have hrn_tail : rnBinade 53 ((2 : ℝ) ^ (-54 : ℤ) + (2 : ℝ) ^ (-108 : ℤ)) =
      (2 : ℝ) ^ (-54 : ℤ) := by
    have h := congrArg Prod.fst twoSum_binary64_zpow54_zpow108
    rwa [twoSum_fst] at h
  have hu0 : tailFold 53 3 2 (vecSumSweep 53 3 v) 0 = 1 := by
    rw [hw_eq, tailFold_of_lt 53 (by omega), Function.update_of_ne (by omega), hv0]
  have hu1 : tailFold 53 3 2 (vecSumSweep 53 3 v) 1 = (2 : ℝ) ^ (-54 : ℤ) := by
    rw [hw_eq, tailFold_of_lt 53 (by omega)]
    simp only [show (2 : ℕ) - 1 = 1 by omega, show (3 : ℕ) - 1 - 2 = 0 by omega,
      Function.update_self, tailFoldRun_zero, show (3 : ℕ) - 1 = 2 by omega, hv1, hv2]
    exact hrn_tail
  have hcond : FastTwoSumChainExpCond 53 2 1 (tailFold 53 3 2 (vecSumSweep 53 3 v)) := by
    simp only [fastTwoSumChainExpCond_succ, fastTwoSumChainExpCond_zero,
      fastTwoSumRoundExpCond_iff, show (2 : ℕ) - 1 = 1 by omega,
      fastTwoSumSweepExpCond_succ, fastTwoSumSweepExpCond_zero, and_true, hu0, hu1,
      fastTwoSumExpCond_iff, binadeExponent_one, binadeExponent_zpow_two]
    right; right; omega
  have herr : tailFoldErr 53 3 2 (vecSumSweep 53 3 v) 1 = (2 : ℝ) ^ (-108 : ℤ) := by
    rw [hw_eq]
    have hlast := tailFoldErr_last 53 3 2 v (by omega)
    simp only [show (3 : ℕ) - 2 = 1 by omega, show (3 : ℕ) - 1 - 2 = 0 by omega,
      tailFoldRun_zero, show (3 : ℕ) - 1 = 2 by omega, hv1, hv2, hrn_tail] at hlast
    rw [hlast]
    ring
  refine ⟨hv_flt, hcond, herr, ?_⟩
  exact prop_sum_relation (by omega) (by omega) (by omega) hv_flt hcond

/-! ### Remark 1: why the $n > K$ guard cannot be omitted -/

/-- **Remark 1 (first part)** (, `renorm_pair_arxiv.tex:275-281`): without the
$n > K$ guard in Stage (1), when $n = K \ge 1$ the loop over the tail is empty and the final
assignment sets $w_{K-1} \leftarrow \mathrm{fl}(w_{K-1} + w_{K-1}) = 2 w_{K-1}$, doubling the
lowest word and shifting the exact $K$-word sum by $+w_{K-1}$. -/
theorem tailFoldUnguarded_self_doubles_last {p K : ℕ} (hp : 1 ≤ p) (hK : 1 ≤ K)
    {w : ℕ → ℝ} (hw : IsBinaryFloatVec p K w) :
    tailFoldUnguarded p K K w (K - 1) = 2 * w (K - 1) ∧
      wordSum K (tailFoldUnguarded p K K w) = wordSum K w + w (K - 1) := by
  have hwlast : IsBinaryFloat p (w (K - 1)) :=
    (isBinaryFloatVec_iff p K w).mp hw (K - 1) (by omega)
  have hdouble : tailFoldUnguarded p K K w (K - 1) = 2 * w (K - 1) := by
    rw [tailFoldUnguarded_def, Function.update_self, show K - 1 - K = 0 by omega, tailFoldRun_zero]
    have hmul : w (K - 1) + w (K - 1) = w (K - 1) * (2 : ℝ) ^ (1 : ℤ) := by norm_num; ring
    rw [hmul, rnBinade_mul_zpow_two, rnBinade_eq_self_of_isBinaryFloat hp hwlast]
    norm_num; ring
  refine ⟨hdouble, ?_⟩
  have hK_eq : (K - 1) + 1 = K := by omega
  have hcongr : wordSum (K - 1) (tailFoldUnguarded p K K w) = wordSum (K - 1) w := by
    refine wordSum_congr (fun i hi ↦ ?_)
    rw [tailFoldUnguarded_def, Function.update_of_ne (by omega)]
  have hsplit_u :
      wordSum K (tailFoldUnguarded p K K w) =
        wordSum (K - 1) (tailFoldUnguarded p K K w) + tailFoldUnguarded p K K w (K - 1) := by
    conv_lhs => arg 1; rw [← hK_eq]
    exact wordSum_succ (K - 1) (tailFoldUnguarded p K K w)
  have hsplit_w : wordSum K w = wordSum (K - 1) w + w (K - 1) := by
    conv_lhs => arg 1; rw [← hK_eq]
    exact wordSum_succ (K - 1) w
  linarith

/-- **Remark 1 (second part)** (, `renorm_pair_arxiv.tex:281-285`): for the
binary64 input $v = (1, 2^{-54})$ with $n = K = 2$ and $r = 1$, omitting the $n > K$ guard yields
a pairwise non-overlapping output $(1, 2^{-53})$ (slipping through the non-overlap test) whose
exact sum is $1 + 2^{-53} \ne 1 + 2^{-54} = \sum v_i$, whereas the guarded algorithm preserves
the exact sum. -/
theorem rem_guard_unguarded_nonOverlapping_wrong_sum :
    let v : ℕ → ℝ := fun i ↦
      if i = 0 then 1 else if i = 1 then (2 : ℝ) ^ (-54 : ℤ) else 0
    IsBinaryFloatVec 53 2 v ∧
      IsNonOverlapping 53 2 (renormBFPairUnguarded 53 2 2 1 v) ∧
      wordSum 2 (renormBFPairUnguarded 53 2 2 1 v) = 1 + (2 : ℝ) ^ (-53 : ℤ) ∧
      wordSum 2 (renormBFPairUnguarded 53 2 2 1 v) ≠ wordSum 2 v ∧
      wordSum 2 (renormBFPair 53 2 2 1 v) = wordSum 2 v := by
  let v : ℕ → ℝ := fun i ↦
    if i = 0 then 1 else if i = 1 then (2 : ℝ) ^ (-54 : ℤ) else 0
  have hv0 : v 0 = 1 := by simp [v]
  have hv1 : v 1 = (2 : ℝ) ^ (-54 : ℤ) := by simp [v]
  have hv_flt : IsBinaryFloatVec 53 2 v := by
    rw [isBinaryFloatVec_iff]
    intro i hi
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · rw [hv0]; exact isBinaryFloat_one (by omega)
    · rw [hv1]; exact isBinaryFloat_zpow_two (by omega) (-54)
  have hw_eq : vecSumSweep 53 2 v = v := by
    rw [vecSumSweep_two]
    funext j
    by_cases hj0 : j = 0
    · subst hj0
      rw [updatePair_self, hv0, show (0 : ℕ) + 1 = 1 by rfl, hv1, twoSum_binary64_one_zpow54]
    · by_cases hj1 : j = 1
      · subst hj1
        rw [show (1 : ℕ) = 0 + 1 by rfl, updatePair_succ, hv0, hv1, twoSum_binary64_one_zpow54]
      · exact updatePair_of_ne (twoSum 53) 0 v hj0 hj1
  have hu0 : tailFoldUnguarded 53 2 2 (vecSumSweep 53 2 v) 0 = 1 := by
    rw [hw_eq, tailFoldUnguarded_def, Function.update_of_ne (by omega), hv0]
  have hu1 : tailFoldUnguarded 53 2 2 (vecSumSweep 53 2 v) 1 = (2 : ℝ) ^ (-53 : ℤ) := by
    rw [hw_eq]
    have hdbl := (tailFoldUnguarded_self_doubles_last (p := 53) (K := 2)
      (by omega) (by omega) hv_flt).1
    simp only [show (2 : ℕ) - 1 = 1 by omega, hv1] at hdbl
    rw [hdbl]
    norm_num
  have hfts53 : fast2Sum 53 1 ((2 : ℝ) ^ (-53 : ℤ)) = (1, (2 : ℝ) ^ (-53 : ℤ)) := by
    have h1 : IsBinaryFloat 53 1 := isBinaryFloat_one (by omega)
    have h2 : IsBinaryFloat 53 ((2 : ℝ) ^ (-53 : ℤ)) := isBinaryFloat_zpow_two (by omega) (-53)
    have hrn : rnBinade 53 (1 + (2 : ℝ) ^ (-53 : ℤ)) = 1 := by
      apply rnBinade_one_add_eq_one_of_le (p := 53) (by omega) (by positivity)
      rw [unitRoundoff_def]
      norm_num
    have hexp : FastTwoSumExpCond 1 ((2 : ℝ) ^ (-53 : ℤ)) := by
      rw [fastTwoSumExpCond_iff, binadeExponent_one, binadeExponent_zpow_two]
      right; right; omega
    have hlem := lemma_fastTwoSum_expCond (p := 53) (by omega) h1 h2 hexp
    have hfst : (fast2Sum 53 1 ((2 : ℝ) ^ (-53 : ℤ))).1 = 1 := by
      rw [fast2Sum_fst, hrn]
    have hsnd : (fast2Sum 53 1 ((2 : ℝ) ^ (-53 : ℤ))).2 = (2 : ℝ) ^ (-53 : ℤ) := by
      rw [hlem.2.2.2.1, hfst]; ring
    exact Prod.ext hfst hsnd
  have hz0 : renormBFPairUnguarded 53 2 2 1 v 0 = 1 := by
    rw [renormBFPairUnguarded_def, fastTwoSumChain_one, fastTwoSumRound_two,
      updatePair_self, hu0, hu1, hfts53]
  have hz1 : renormBFPairUnguarded 53 2 2 1 v 1 = (2 : ℝ) ^ (-53 : ℤ) := by
    rw [renormBFPairUnguarded_def, fastTwoSumChain_one, fastTwoSumRound_two,
      updatePair_succ, hu0, hu1, hfts53]
  have hno : IsNonOverlapping 53 2 (renormBFPairUnguarded 53 2 2 1 v) := by
    rw [isNonOverlapping_two_iff, hz0, hz1, binadeUlp_one, machineEps_def]
    norm_num
  have hsum_ung : wordSum 2 (renormBFPairUnguarded 53 2 2 1 v) = 1 + (2 : ℝ) ^ (-53 : ℤ) := by
    rw [wordSum_two, hz0, hz1]
  have hsum_v : wordSum 2 v = 1 + (2 : ℝ) ^ (-54 : ℤ) := by
    rw [wordSum_two, hv0, hv1]
  have hne : wordSum 2 (renormBFPairUnguarded 53 2 2 1 v) ≠ wordSum 2 v := by
    rw [hsum_ung, hsum_v]
    norm_num
  have hcond_g : FastTwoSumChainExpCond 53 2 1 (vecSumSweep 53 2 v) := by
    rw [hw_eq]
    simp only [fastTwoSumChainExpCond_succ, fastTwoSumChainExpCond_zero,
      fastTwoSumRoundExpCond_iff, show (2 : ℕ) - 1 = 1 by omega,
      fastTwoSumSweepExpCond_succ, fastTwoSumSweepExpCond_zero, and_true,
      show (0 : ℕ) + 1 = 1 by rfl, hv0, hv1, fastTwoSumExpCond_iff, binadeExponent_one,
      binadeExponent_zpow_two]
    right; right; omega
  have hguarded : wordSum 2 (renormBFPair 53 2 2 1 v) = wordSum 2 v :=
    prop_sum_relation_eq (by omega) (by omega) hv_flt hcond_g
  exact ⟨hv_flt, hno, hsum_ung, hne, hguarded⟩

end Papers.arxiv_2609_35844
