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

public import Papers.arxiv_2602_19452.Rounding

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Three-Operation Addition EFT and Unit-Roundoff Error Bounds in Dekker's System

This module formalizes Dekker's three-operation error-free transformation (`add3op`) for
floating-point addition under ordered exponents, its sharp extension to radices $\beta \le 3$,
counterexamples for $\beta > 3$ and underflow to zero, and unit-roundoff error bounds with respect
to both rounded outputs and exact inputs from Longfei Gao and Frimpong Baidoo, *"Dekker's floating
point number system and compensated summation algorithms"* (`arXiv:2602.19452v1`), under standard
Lean axioms.

## Main declarations

- `add3op`, `add3op_exact_steps_and_repr`, `add3op_eft`, `add3op_eft_roundWith`, `add3op_eft_rn`,
  `add3op_exact_steps_and_repr_of_base_le_three`, `add3op_eft_of_base_le_three`,
  `exists_repr_exp_le_of_abs_le`, `add3op_eft_of_abs_le`, `exists_add3op_not_eft_decimal`.
- `abs_round_sub_le_half_zpow`, `abs_round_sub_le_unitRoundoff_mul_abs`,
  `exists_not_abs_round_sub_le_unitRoundoff_at_zero`, `abs_flAdd_sub_bounds_output`,
  `add3op_snd_bounds_output`, `abs_flAdd_sub_le_unitRoundoff_mul_input`,
  `isFloatRound_flAdd_dekker`, `exists_rel_error_flAdd_dekker`,
  `add3op_snd_le_unitRoundoff_mul_add`.

## Source correspondence

- `arXiv:2602.19452v1`, Section 3:
  - `\label{DekkerAdditionEFT3op}`, `\label{thm:3opEFTadditionDekker}` (Theorem 3.1), and
    `\label{rmk:generality}` (Remark 5): `add3op`, `add3op_exact_steps_and_repr`, `add3op_eft`,
    `add3op_eft_rn`, `add3op_eft_of_base_le_three`, `exists_repr_exp_le_of_abs_le`,
    `add3op_eft_of_abs_le`, `exists_abs_lt_with_exp_ge_exampleFormat`.
  - `\label{lemma:bound_on_rounding_with_rounding_output}` (Lemma 3.5),
    `\label{lemma:bound_on_rounding_with_rounding_output_addition_special}` (Lemma 3.6),
    `\label{col:bound_zz_by_exponent_e(z)}` (Corollary 3.7, 3op),
    `\label{lemma:bound_on_rounding_with_rounding_inputs}` (Lemma 3.8), and
    `\label{col:bound_zz_by_(x+y)}` (Corollary 3.9, 3op): `abs_round_sub_le_half_zpow`,
    `abs_round_sub_le_unitRoundoff_mul_abs`, `abs_flAdd_sub_bounds_output`,
    `add3op_snd_bounds_output`, `abs_flAdd_sub_le_unitRoundoff_mul_input`,
    `isFloatRound_flAdd_dekker`, `exists_rel_error_flAdd_dekker`,
    `add3op_snd_le_unitRoundoff_mul_add`.

## Formalization notes

1. In `arXiv:2602.19452v1`, Theorem 3.1 (`\label{thm:3opEFTadditionDekker}`, lines 1025–1035) does
   not state an explicit radix hypothesis, whereas Case 4 of its proof (line 1186) specializes to
   $\beta = 2$. While the theorem holds for $\beta \le 3$ (`add3op_eft_of_base_le_three`), it does
   not hold for $\beta > 3$ (`exists_add3op_not_eft_decimal`).
2. In `arXiv:2602.19452v1`, Lemma 3.5 (`\label{lemma:bound_on_rounding_with_rounding_output}`,
   lines 1803–1805) states $|z - \tilde{z}| \le \epsilon |z|$ whenever $z$ is not subnormal; since
   $0$ is excluded from subnormal numbers by Definition 2.2, nonzero inputs underflowing to $z = 0$
   do not satisfy this bound (`exists_not_abs_round_sub_le_unitRoundoff_at_zero`), whereas adding
   the hypothesis $z \ne 0$ restores it (`abs_round_sub_le_unitRoundoff_mul_abs`).
-/

public section

namespace Papers.arxiv_2602_19452

/-! ### Dekker's three-operation addition transformation (`add3op`) -/

/-- Dekker's three-operation floating-point addition transformation computing the rounded sum
`z = fl (x + y)` together with the compensation term `zz = fl (y - fl (z - x))`. -/
def add3op (fl : ℝ → ℝ) (x y : ℝ) : ℝ × ℝ :=
  let z := fl (x + y)
  let w := fl (z - x)
  let zz := fl (y - w)
  (z, zz)

theorem add3op_def (fl : ℝ → ℝ) (x y : ℝ) :
    add3op fl x y =
      (let z := fl (x + y); let w := fl (z - x); let zz := fl (y - w); (z, zz)) := by rfl

/-- First output component `(add3op fl x y).1 = fl (x + y)`. -/
@[simp, grind =] theorem add3op_fst (fl : ℝ → ℝ) (x y : ℝ) : (add3op fl x y).1 = fl (x + y) := by
  rfl

/-- Second output component `(add3op fl x y).2 = fl (y - fl (fl (x + y) - x))`. -/
theorem add3op_snd (fl : ℝ → ℝ) (x y : ℝ) : (add3op fl x y).2 = fl (y - fl (fl (x + y) - x)) := by
  rfl

/-! ### Exactness of intermediate subtractions and 3op EFT for `β ≤ 3` and `β = 2` -/

private lemma abs_int_le_of_cast_le {ω B : ℤ} (h : |(ω : ℝ)| ≤ (B : ℝ)) : |ω| ≤ B := by
  rw [← Int.cast_abs] at h; exact_mod_cast h

private lemma abs_int_lt_of_cast_lt {ω B : ℤ} (h : |(ω : ℝ)| < (B : ℝ)) : |ω| < B := by
  rw [← Int.cast_abs] at h; exact_mod_cast h

private lemma exists_sub_repr_of_overflow {F : DekkerFormat} {fl : ℝ → ℝ}
    (hfl : IsFaithfulRound F.dekkerSet fl) (rx ry : DekkerRepr F) (hexp : ry.exp ≤ rx.exp)
    (hovf : F.maxVal < |rx.toReal + ry.toReal|) :
    ∃ rw : DekkerRepr F,
      ry.exp ≤ rw.exp ∧ rw.toReal = fl (rx.toReal + ry.toReal) - rx.toReal := by
  have hbx_pos : (0 : ℝ) < (F.base : ℝ) ^ rx.exp := zpow_pos F.base_pos rx.exp
  have hbemax_pos : (0 : ℝ) < (F.base : ℝ) ^ F.emax := zpow_pos F.base_pos F.emax
  have hM_nn : (0 : ℝ) ≤ ((F.mantBound - 1 : ℤ) : ℝ) := by
    have := F.one_lt_mantBound; exact_mod_cast (show (0 : ℤ) ≤ F.mantBound - 1 by omega)
  have hexp_eq : rx.exp = F.emax := by
    rcases rx.exp_le_emax.lt_or_eq with hlt | heq
    · exfalso
      have hx_le : |rx.toReal| ≤ ((F.mantBound - 1 : ℤ) : ℝ) * (F.base : ℝ) ^ rx.exp := by
        rw [rx.abs_toReal]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast rx.abs_mant_le_pred) hbx_pos.le
      have hy_le : |ry.toReal| ≤ ((F.mantBound - 1 : ℤ) : ℝ) * (F.base : ℝ) ^ rx.exp :=
        ry.abs_toReal ▸ le_trans
          (mul_le_mul_of_nonneg_right (by exact_mod_cast ry.abs_mant_le_pred)
            (zpow_pos F.base_pos ry.exp).le)
          (mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ F.one_lt_base_real.le hexp) hM_nn)
      have hsum_le : |rx.toReal + ry.toReal| ≤ F.maxVal := by
        rw [F.maxVal_def]
        calc |rx.toReal + ry.toReal|
            ≤ 2 * (((F.mantBound - 1 : ℤ) : ℝ) * (F.base : ℝ) ^ rx.exp) := by
              linarith [abs_add_le rx.toReal ry.toReal]
          _ ≤ (F.base : ℝ) * (((F.mantBound - 1 : ℤ) : ℝ) * (F.base : ℝ) ^ rx.exp) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast F.two_le_base)
                (mul_nonneg hM_nn hbx_pos.le)
          _ = ((F.mantBound - 1 : ℤ) : ℝ) * (F.base : ℝ) ^ (rx.exp + 1) := by
              rw [zpow_add_one₀ F.base_pos.ne']; ring
          _ ≤ ((F.mantBound - 1 : ℤ) : ℝ) * (F.base : ℝ) ^ F.emax :=
              mul_le_mul_of_nonneg_left
                (zpow_le_zpow_right₀ F.one_lt_base_real.le (by omega)) hM_nn
      linarith
    · exact heq
  have hry_abs := abs_le.mp ry.abs_toReal_le_maxVal
  have hrx_pred := abs_le.mp rx.abs_mant_le_pred
  rcases lt_abs.mp hovf with hpos | hneg
  · have hx_pos : 0 < rx.toReal := by linarith [hry_abs.2]
    rw [rx.toReal_def, hexp_eq] at hx_pos
    have hm_pos : 0 < rx.mant := by
      exact_mod_cast (pos_of_mul_pos_left hx_pos hbemax_pos.le : (0 : ℝ) < (rx.mant : ℝ))
    refine ⟨⟨(F.mantBound - 1) - rx.mant, F.emax, abs_lt.mpr ⟨by omega, by omega⟩,
      F.emin_le_emax, le_rfl⟩, ry.exp_le_emax, ?_⟩
    rw [hfl.eq_maxVal_of_le hpos.le, F.maxVal_def, rx.toReal_def, hexp_eq, DekkerRepr.toReal_mk]
    push_cast; ring
  · have hx_neg : rx.toReal < 0 := by linarith [hry_abs.1]
    rw [rx.toReal_def, hexp_eq] at hx_neg
    have hm_neg : rx.mant < 0 := by
      exact_mod_cast (neg_of_mul_neg_left hx_neg hbemax_pos.le : (rx.mant : ℝ) < 0)
    refine ⟨⟨-(F.mantBound - 1) - rx.mant, F.emax, abs_lt.mpr ⟨by omega, by omega⟩,
      F.emin_le_emax, le_rfl⟩, ry.exp_le_emax, ?_⟩
    rw [hfl.eq_neg_maxVal_of_le (by linarith), F.maxVal_def, rx.toReal_def, hexp_eq,
      DekkerRepr.toReal_mk]
    push_cast; ring

private lemma exists_sub_repr_of_no_overflow {F : DekkerFormat} {fl : ℝ → ℝ}
    (hb : F.base ≤ 3) (hfl : IsOptimalRound F.dekkerSet fl) (rx ry : DekkerRepr F)
    (hexp : ry.exp ≤ rx.exp) (hovf : |rx.toReal + ry.toReal| ≤ F.maxVal) :
    ∃ rw : DekkerRepr F,
      ry.exp ≤ rw.exp ∧ rw.toReal = fl (rx.toReal + ry.toReal) - rx.toReal := by
  obtain ⟨rz, hrz_exp, hrz_val⟩ := exists_repr_exp_le_add_one hfl rx ry hexp
  set ζ : ℝ := (rx.toReal + ry.toReal) / (F.base : ℝ) ^ rz.exp
  have hhalf : |(rz.mant : ℝ) - ζ| ≤ 1 / 2 := abs_mant_sub_div_le_half hfl hovf rz hrz_val
  have hry_pred : |(ry.mant : ℝ)| ≤ ((F.mantBound - 1 : ℤ) : ℝ) := by
    rw [← Int.cast_abs]; exact_mod_cast ry.abs_mant_le_pred
  have hM_nn : (0 : ℝ) ≤ ((F.mantBound - 1 : ℤ) : ℝ) := by
    have := F.one_lt_mantBound; exact_mod_cast (show (0 : ℤ) ≤ F.mantBound - 1 by omega)
  rcases le_or_gt rz.exp ry.exp with hcase1 | hgt_y
  · have hexact := flAdd_exact_of_exp_le_min hfl.isFaithfulRound rx ry rz hovf
      hrz_val (le_min (le_trans hcase1 hexp) hcase1)
    exact ⟨ry, le_rfl, by linarith⟩
  · rcases le_or_gt rz.exp rx.exp with hcase2 | hcase4
    · lift rx.exp - rz.exp to ℕ using sub_nonneg.mpr hcase2 with f hf
      set ω : ℤ := rz.mant - rx.mant * (F.base : ℤ) ^ f
      have hpow_le : (F.base : ℝ) ^ (ry.exp - rz.exp) ≤ 1 / 2 := by
        calc (F.base : ℝ) ^ (ry.exp - rz.exp)
            ≤ (F.base : ℝ) ^ (-1 : ℤ) := zpow_le_zpow_right₀ F.one_lt_base_real.le (by omega)
          _ = ((F.base : ℝ))⁻¹ := zpow_neg_one _
          _ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast F.two_le_base)
          _ = 1 / 2 := by norm_num
      have hy_div_le : |ry.toReal / (F.base : ℝ) ^ rz.exp| ≤
          ((F.mantBound - 1 : ℤ) : ℝ) / 2 := by
        rw [ry.toReal_div_zpow, abs_mul, abs_of_pos (zpow_pos F.base_pos _)]
        exact (mul_le_mul hry_pred hpow_le (zpow_pos F.base_pos _).le hM_nn).trans_eq (by ring)
      have hω_split : (ω : ℝ) = ((rz.mant : ℝ) - ζ) + ry.toReal / (F.base : ℝ) ^ rz.exp := by
        have hx_div : rx.toReal / (F.base : ℝ) ^ rz.exp = (rx.mant : ℝ) * (F.base : ℝ) ^ f := by
          rw [rx.toReal_div_zpow, ← hf, zpow_natCast]
        rw [show ζ = rx.toReal / (F.base : ℝ) ^ rz.exp + ry.toReal / (F.base : ℝ) ^ rz.exp from
          add_div _ _ _, hx_div]
        push_cast [ω]; ring
      have hω_lt : |ω| < F.mantBound := abs_int_lt_of_cast_lt <| by
        rw [hω_split]
        have htri := abs_add_le ((rz.mant : ℝ) - ζ) (ry.toReal / (F.base : ℝ) ^ rz.exp)
        have hM_pos : (0 : ℝ) < (F.mantBound : ℝ) := by exact_mod_cast F.mantBound_pos
        push_cast at hy_div_le; linarith
      refine ⟨⟨ω, rz.exp, hω_lt, rz.emin_le_exp, rz.exp_le_emax⟩, hgt_y.le, ?_⟩
      rw [DekkerRepr.toReal_mk, ← hrz_val, rz.toReal_def, rx.toReal_def,
        show rx.exp = (f : ℤ) + rz.exp by omega, zpow_add₀ F.base_pos.ne', zpow_natCast]
      push_cast [ω]; ring
    · have hrz_eq : rz.exp = rx.exp + 1 := by omega
      lift rx.exp - ry.exp to ℕ using sub_nonneg.mpr hexp with d hd
      set ω : ℤ := rz.mant * (F.base : ℤ) - rx.mant
      have hbd_pos : (0 : ℝ) < (F.base : ℝ) ^ d := pow_pos F.base_pos d
      have hζ_mul : (F.base : ℝ) * ζ = (rx.mant : ℝ) + (ry.mant : ℝ) / (F.base : ℝ) ^ d := by
        rw [show (F.base : ℝ) * ζ = (rx.toReal + ry.toReal) / (F.base : ℝ) ^ rx.exp by
          simp only [ζ, hrz_eq, zpow_add_one₀ F.base_pos.ne', ← div_div]
          exact mul_div_cancel₀ _ F.base_pos.ne',
          add_div, rx.toReal_div_zpow, sub_self, zpow_zero, mul_one, ry.toReal_div_zpow,
          show ry.exp - rx.exp = -(d : ℤ) by omega, zpow_neg, zpow_natCast, div_eq_mul_inv]
      have hω_split : (ω : ℝ) =
          (F.base : ℝ) * ((rz.mant : ℝ) - ζ) + (ry.mant : ℝ) / (F.base : ℝ) ^ d := by
        rw [show (F.base : ℝ) * ((rz.mant : ℝ) - ζ) =
          (rz.mant : ℝ) * (F.base : ℝ) - (F.base : ℝ) * ζ by ring, hζ_mul]; push_cast [ω]; ring
      have hω_val : (ω : ℝ) * (F.base : ℝ) ^ rx.exp =
          fl (rx.toReal + ry.toReal) - rx.toReal := by
        rw [← hrz_val, rz.toReal_def, rx.toReal_def, hrz_eq, zpow_add_one₀ F.base_pos.ne']
        push_cast [ω]; ring
      have hω_le : |ω| ≤ F.mantBound := abs_int_le_of_cast_le <| by
        rw [hω_split]
        have htri := abs_add_le ((F.base : ℝ) * ((rz.mant : ℝ) - ζ))
          ((ry.mant : ℝ) / (F.base : ℝ) ^ d)
        rcases (by have := F.two_le_base; omega : F.base = 2 ∨ F.base = 3) with hb2 | hb3
        · have h1 : |(F.base : ℝ) * ((rz.mant : ℝ) - ζ)| ≤ 1 := by
            rw [hb2, Nat.cast_ofNat, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
          have h2 : |(ry.mant : ℝ) / (F.base : ℝ) ^ d| ≤ ((F.mantBound - 1 : ℤ) : ℝ) := by
            rw [abs_div, abs_of_pos hbd_pos, div_le_iff₀ hbd_pos]
            calc |(ry.mant : ℝ)| ≤ ((F.mantBound - 1 : ℤ) : ℝ) * 1 := by rwa [mul_one]
              _ ≤ ((F.mantBound - 1 : ℤ) : ℝ) * (F.base : ℝ) ^ d :=
                  mul_le_mul_of_nonneg_left (one_le_pow₀ F.one_lt_base_real.le) hM_nn
          push_cast at h2; linarith
        · rcases Nat.eq_zero_or_pos d with rfl | hd_pos
          · set K : ℤ := rx.mant + ry.mant
            set q : ℤ := (K + 1) / 3
            have h3 : (3 : ℝ) * ζ = ((rx.mant + ry.mant : ℤ) : ℝ) := by
              simpa [hb3] using hζ_mul
            have hζ_eq : ζ = (K : ℝ) / 3 := by
              change ζ = ((rx.mant + ry.mant : ℤ) : ℝ) / 3; linarith
            have hlo : (-1 : ℝ) ≤ 3 * (q : ℝ) - (K : ℝ) := by
              exact_mod_cast (show -1 ≤ 3 * q - K by omega)
            have hhi : 3 * (q : ℝ) - (K : ℝ) ≤ 1 := by
              exact_mod_cast (show 3 * q - K ≤ 1 by omega)
            have hthird : |(rz.mant : ℝ) - ζ| ≤ 1 / 3 := by
              have hq : |(q : ℝ) - ζ| ≤ 1 / 3 := by
                rw [hζ_eq]; exact abs_le.mpr ⟨by linarith, by linarith⟩
              exact le_trans (abs_mant_sub_div_le_int hfl hovf rz hrz_val q) hq
            have h1 : |(F.base : ℝ) * ((rz.mant : ℝ) - ζ)| ≤ 1 := by
              rw [hb3, Nat.cast_ofNat, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]; linarith
            have h2 : |(ry.mant : ℝ) / (F.base : ℝ) ^ 0| ≤ ((F.mantBound - 1 : ℤ) : ℝ) := by
              simpa using hry_pred
            push_cast at h2; linarith
          · have hM_ge3 : (3 : ℝ) ≤ (F.mantBound : ℝ) := by
              exact_mod_cast (F.mantBound_def ▸ hb3 ▸ (pow_one (3 : ℤ)).symm.trans_le
                (pow_le_pow_right₀ (by norm_num) F.one_le_prec) : (3 : ℤ) ≤ F.mantBound)
            have hbd_ge3 : (3 : ℝ) ≤ (F.base : ℝ) ^ d := by
              rw [hb3, Nat.cast_ofNat]
              exact (pow_one (3 : ℝ)).symm.trans_le (pow_le_pow_right₀ (by norm_num) hd_pos)
            have h1 : |(F.base : ℝ) * ((rz.mant : ℝ) - ζ)| ≤ 3 / 2 := by
              rw [hb3, Nat.cast_ofNat, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]; linarith
            have h2 : |(ry.mant : ℝ) / (F.base : ℝ) ^ d| ≤ ((F.mantBound - 1 : ℤ) : ℝ) / 3 := by
              rw [abs_div, abs_of_pos hbd_pos, div_le_iff₀ hbd_pos]
              calc |(ry.mant : ℝ)| ≤ ((F.mantBound - 1 : ℤ) : ℝ) / 3 * 3 := by
                    rw [div_mul_cancel₀ _ (by norm_num)]; exact hry_pred
                _ ≤ ((F.mantBound - 1 : ℤ) : ℝ) / 3 * (F.base : ℝ) ^ d :=
                    mul_le_mul_of_nonneg_left hbd_ge3 (div_nonneg hM_nn (by norm_num))
            push_cast at h2; linarith
      rcases hω_le.lt_or_eq with hω_lt | hω_eq
      · exact ⟨⟨ω, rx.exp, hω_lt, rx.emin_le_exp, rx.exp_le_emax⟩, hexp,
          (DekkerRepr.toReal_mk ..).trans hω_val⟩
      · have hnl_lt : |F.normalLower| < F.mantBound := by
          simpa [abs_of_pos F.normalLower_pos] using F.normalLower_lt_mantBound
        have hstep : (F.normalLower : ℝ) * (F.base : ℝ) ^ rz.exp =
            (F.mantBound : ℝ) * (F.base : ℝ) ^ rx.exp := by
          have hmul : (F.normalLower : ℝ) * (F.base : ℝ) = (F.mantBound : ℝ) := by
            exact_mod_cast F.normalLower_mul_base
          rw [hrz_eq, zpow_add_one₀ F.base_pos.ne', show (F.normalLower : ℝ) *
            ((F.base : ℝ) ^ rx.exp * (F.base : ℝ)) =
            ((F.normalLower : ℝ) * (F.base : ℝ)) * (F.base : ℝ) ^ rx.exp by ring, hmul]
        rcases abs_eq F.mantBound_pos.le |>.mp hω_eq with hpos | hneg
        · exact ⟨⟨F.normalLower, rz.exp, hnl_lt, rz.emin_le_exp, rz.exp_le_emax⟩,
            le_trans hexp hcase4.le, by rw [DekkerRepr.toReal_mk, hstep, ← hpos, hω_val]⟩
        · exact ⟨⟨-F.normalLower, rz.exp, by simpa using hnl_lt, rz.emin_le_exp, rz.exp_le_emax⟩,
            le_trans hexp hcase4.le, by
              rw [DekkerRepr.toReal_mk, Int.cast_neg, neg_mul, hstep, ← neg_mul, ← Int.cast_neg,
                ← hneg, hω_val]⟩

private lemma exact_steps_and_comp_repr_of_sub_repr {F : DekkerFormat} {fl : ℝ → ℝ}
    (hfl : IsOptimalRound F.dekkerSet fl) (rx ry rw : DekkerRepr F) (hrw_exp : ry.exp ≤ rw.exp)
    (hrw_val : rw.toReal = fl (rx.toReal + ry.toReal) - rx.toReal) :
    let z := fl (rx.toReal + ry.toReal); let w := fl (z - rx.toReal); let zz := fl (ry.toReal - w)
    w = z - rx.toReal ∧ zz = ry.toReal - w ∧
      ∃ rzz : DekkerRepr F, rzz.exp = ry.exp ∧ rzz.toReal = zz := by
  dsimp only
  set z : ℝ := fl (rx.toReal + ry.toReal)
  have hw_exact : fl (z - rx.toReal) = z - rx.toReal :=
    hfl.eq_self (F.mem_dekkerSet_iff.mpr ⟨rw, hrw_val⟩)
  lift rw.exp - ry.exp to ℕ using sub_nonneg.mpr hrw_exp with h hh
  set mzz : ℤ := ry.mant - rw.mant * (F.base : ℤ) ^ h
  have hby_pos : (0 : ℝ) < (F.base : ℝ) ^ ry.exp := zpow_pos F.base_pos ry.exp
  have hmzz_val : (mzz : ℝ) * (F.base : ℝ) ^ ry.exp = ry.toReal - fl (z - rx.toReal) := by
    rw [hw_exact, ← hrw_val, ry.toReal_def, rw.toReal_def,
      show rw.exp = (h : ℤ) + ry.exp by omega, zpow_add₀ F.base_pos.ne', zpow_natCast]
    push_cast [mzz]; ring
  have hcomp_le : |ry.toReal - fl (z - rx.toReal)| ≤ |ry.toReal| := by
    rw [show ry.toReal - fl (z - rx.toReal) = -(z - (rx.toReal + ry.toReal)) by
      rw [hw_exact]; ring, abs_neg]
    exact (hfl.abs_sub_le (rx.toReal + ry.toReal) (F.mem_dekkerSet_iff.mpr ⟨rx, rfl⟩)).trans_eq
      (by rw [show rx.toReal - (rx.toReal + ry.toReal) = -ry.toReal by ring, abs_neg])
  have hmzz_lt : |mzz| < F.mantBound := by
    rw [← hmzz_val, abs_mul, abs_of_pos hby_pos, ry.abs_toReal,
      mul_le_mul_iff_left₀ hby_pos, ← Int.cast_abs, ← Int.cast_abs] at hcomp_le
    exact lt_of_le_of_lt (by exact_mod_cast hcomp_le) ry.abs_mant_lt
  let rzz : DekkerRepr F := ⟨mzz, ry.exp, hmzz_lt, ry.emin_le_exp, ry.exp_le_emax⟩
  have hzz_exact : fl (ry.toReal - fl (z - rx.toReal)) = ry.toReal - fl (z - rx.toReal) :=
    hfl.eq_self (F.mem_dekkerSet_iff.mpr ⟨rzz, (DekkerRepr.toReal_mk ..).trans hmzz_val⟩)
  exact ⟨hw_exact, hzz_exact, rzz, rfl,
    (DekkerRepr.toReal_mk ..).trans (hmzz_val.trans hzz_exact.symm)⟩

/-- Exactness of both subtraction steps and `ry.exp`-representability of the compensation in
`add3op` for any Dekker format with radix `F.base ≤ 3` and ordered exponents `ry.exp ≤ rx.exp`. -/
theorem add3op_exact_steps_and_repr_of_base_le_three {F : DekkerFormat} {fl : ℝ → ℝ}
    (hb : F.base ≤ 3) (hfl : IsOptimalRound F.dekkerSet fl)
    (rx ry : DekkerRepr F) (hexp : ry.exp ≤ rx.exp) :
    let z := fl (rx.toReal + ry.toReal); let w := fl (z - rx.toReal); let zz := fl (ry.toReal - w)
    w = z - rx.toReal ∧ zz = ry.toReal - w ∧
      ∃ rzz : DekkerRepr F, rzz.exp = ry.exp ∧ rzz.toReal = zz := by
  rcases le_or_gt |rx.toReal + ry.toReal| F.maxVal with hovf | hovf
  · obtain ⟨rw, hrw_exp, hrw_val⟩ := exists_sub_repr_of_no_overflow hb hfl rx ry hexp hovf
    exact exact_steps_and_comp_repr_of_sub_repr hfl rx ry rw hrw_exp hrw_val
  · obtain ⟨rw, hrw_exp, hrw_val⟩ :=
      exists_sub_repr_of_overflow hfl.isFaithfulRound rx ry hexp hovf
    exact exact_steps_and_comp_repr_of_sub_repr hfl rx ry rw hrw_exp hrw_val

/-- Exactness of both subtraction steps and `ry.exp`-representability of the compensation in
`add3op` for binary Dekker formats (`F.base = 2`) with ordered exponents `ry.exp ≤ rx.exp`. -/
theorem add3op_exact_steps_and_repr {F : DekkerFormat} {fl : ℝ → ℝ}
    (hb : F.base = 2) (hfl : IsOptimalRound F.dekkerSet fl) (rx ry : DekkerRepr F)
    (hexp : ry.exp ≤ rx.exp) :
    let z := fl (rx.toReal + ry.toReal); let w := fl (z - rx.toReal); let zz := fl (ry.toReal - w)
    w = z - rx.toReal ∧ zz = ry.toReal - w ∧
      ∃ rzz : DekkerRepr F, rzz.exp = ry.exp ∧ rzz.toReal = zz :=
  add3op_exact_steps_and_repr_of_base_le_three (by omega) hfl rx ry hexp

/-- Sharp radix generalization of Dekker's three-operation addition EFT: for `F.base ≤ 3`, ordered
input exponents `ry.exp ≤ rx.exp` ensure `(add3op fl x y).1 + (add3op fl x y).2 = x + y`. -/
theorem add3op_eft_of_base_le_three {F : DekkerFormat} {fl : ℝ → ℝ}
    (hb : F.base ≤ 3) (hfl : IsOptimalRound F.dekkerSet fl) {x y : ℝ}
    (hrep : ∃ rx ry : DekkerRepr F, rx.toReal = x ∧ ry.toReal = y ∧ ry.exp ≤ rx.exp) :
    (add3op fl x y).1 + (add3op fl x y).2 = x + y := by
  obtain ⟨rx, ry, rfl, rfl, hexp⟩ := hrep
  obtain ⟨hw, hzz, _⟩ := add3op_exact_steps_and_repr_of_base_le_three hb hfl rx ry hexp
  rw [add3op_fst, add3op_snd, hzz, hw]; ring

/-- Dekker's three-operation addition error-free transformation (`z + zz = x + y`) in any binary
Dekker format (`F.base = 2`) whenever `x` and `y` admit representations with `ry.exp ≤ rx.exp`. -/
theorem add3op_eft {F : DekkerFormat} {fl : ℝ → ℝ}
    (hb : F.base = 2) (hfl : IsOptimalRound F.dekkerSet fl) {x y : ℝ}
    (hrep : ∃ rx ry : DekkerRepr F, rx.toReal = x ∧ ry.toReal = y ∧ ry.exp ≤ rx.exp) :
    (add3op fl x y).1 + (add3op fl x y).2 = x + y :=
  add3op_eft_of_base_le_three (by omega) hfl hrep

/-- Specialization of `add3op_eft` to `F.roundWith intRound` for any nearest-integer rounding. -/
theorem add3op_eft_roundWith {F : DekkerFormat} {intRound : ℝ → ℤ}
    (hb : F.base = 2) (hint : IsNearestIntRound intRound) {x y : ℝ}
    (hrep : ∃ rx ry : DekkerRepr F, rx.toReal = x ∧ ry.toReal = y ∧ ry.exp ≤ rx.exp) :
    (add3op (F.roundWith intRound) x y).1 + (add3op (F.roundWith intRound) x y).2 = x + y :=
  add3op_eft hb (isOptimalRound_roundWith hint) hrep

/-- Specialization of `add3op_eft` to default round-to-nearest ties-to-even (`F.rn`). -/
theorem add3op_eft_rn {F : DekkerFormat} (hb : F.base = 2) {x y : ℝ}
    (hrep : ∃ rx ry : DekkerRepr F, rx.toReal = x ∧ ry.toReal = y ∧ ry.exp ≤ rx.exp) :
    (add3op F.rn x y).1 + (add3op F.rn x y).2 = x + y :=
  add3op_eft hb F.isOptimalRound_rn hrep

/-- Specialization of `add3op_eft_of_base_le_three` to default ties-to-even rounding `F.rn`. -/
theorem add3op_eft_rn_of_base_le_three {F : DekkerFormat} (hb : F.base ≤ 3) {x y : ℝ}
    (hrep : ∃ rx ry : DekkerRepr F, rx.toReal = x ∧ ry.toReal = y ∧ ry.exp ≤ rx.exp) :
    (add3op F.rn x y).1 + (add3op F.rn x y).2 = x + y :=
  add3op_eft_of_base_le_three hb F.isOptimalRound_rn hrep

/-- Exact rounding-error identity `(add3op fl x y).2 = x + y - fl (x + y)` for `F.base ≤ 3`. -/
theorem add3op_snd_eq_sub_of_base_le_three {F : DekkerFormat} {fl : ℝ → ℝ}
    (hb : F.base ≤ 3) (hfl : IsOptimalRound F.dekkerSet fl) {x y : ℝ}
    (hrep : ∃ rx ry : DekkerRepr F, rx.toReal = x ∧ ry.toReal = y ∧ ry.exp ≤ rx.exp) :
    (add3op fl x y).2 = x + y - fl (x + y) := by
  have heft := add3op_eft_of_base_le_three hb hfl hrep; rw [add3op_fst] at heft; linarith

/-- Exact rounding-error identity `(add3op fl x y).2 = x + y - fl (x + y)` for binary formats. -/
theorem add3op_snd_eq_sub {F : DekkerFormat} {fl : ℝ → ℝ}
    (hb : F.base = 2) (hfl : IsOptimalRound F.dekkerSet fl) {x y : ℝ}
    (hrep : ∃ rx ry : DekkerRepr F, rx.toReal = x ∧ ry.toReal = y ∧ ry.exp ≤ rx.exp) :
    (add3op fl x y).2 = x + y - fl (x + y) :=
  add3op_snd_eq_sub_of_base_le_three (by omega) hfl hrep

/-! ### Comparison with magnitude ordering (`|y| ≤ |x|`) -/

/-- Magnitude ordering `|y| ≤ |x|` in `F.dekkerSet` gives `ry.exp ≤ rx.exp` representations. -/
theorem exists_repr_exp_le_of_abs_le {F : DekkerFormat} {x y : ℝ}
    (hx : x ∈ F.dekkerSet) (hy : y ∈ F.dekkerSet) (hxy : |y| ≤ |x|) :
    ∃ rx ry : DekkerRepr F, rx.toReal = x ∧ ry.toReal = y ∧ ry.exp ≤ rx.exp := by
  obtain ⟨rx, rfl⟩ := F.mem_dekkerSet_iff.mp hx
  rcases F.exists_normal_or_emin_repr hy with ⟨ry, hry_norm, rfl⟩ | ⟨ry, hry_emin, _, rfl⟩
  · refine ⟨rx, ry, rfl, rfl, ?_⟩
    by_contra hlt; push Not at hlt
    linarith [DekkerRepr.abs_toReal_lt_of_exp_lt_of_isNormal hry_norm hlt]
  · exact ⟨rx, ry, rfl, rfl, hry_emin ▸ rx.emin_le_exp⟩

/-- Magnitude-ordered special case of `add3op_eft` in binary Dekker formats. -/
theorem add3op_eft_of_abs_le {F : DekkerFormat} {fl : ℝ → ℝ}
    (hb : F.base = 2) (hfl : IsOptimalRound F.dekkerSet fl) {x y : ℝ}
    (hx : x ∈ F.dekkerSet) (hy : y ∈ F.dekkerSet) (hxy : |y| ≤ |x|) :
    (add3op fl x y).1 + (add3op fl x y).2 = x + y :=
  add3op_eft hb hfl (exists_repr_exp_le_of_abs_le hx hy hxy)

/-- Concrete witness in `exampleFormat` showing `ry.exp ≤ rx.exp` is strictly weaker than
`|y| ≤ |x|`: `x = 1 / 4` and `y = 3 / 8` satisfy `|x| < |y|` yet `add3op` is exact. -/
theorem exists_abs_lt_with_exp_ge_exampleFormat :
    ∃ x y : ℝ, |x| < |y| ∧
      (∃ rx ry : DekkerRepr exampleFormat, rx.toReal = x ∧ ry.toReal = y ∧ ry.exp ≤ rx.exp) ∧
      (add3op exampleFormat.rn x y).1 + (add3op exampleFormat.rn x y).2 = x + y := by
  let ry : DekkerRepr exampleFormat := ⟨3, -3, by simp, by simp, by simp⟩
  have hx_val : exampleSubnormalHigh.toReal = (1 / 4 : ℝ) := by
    rw [DekkerRepr.toReal_def]; norm_num [exampleSubnormalHigh_mant, exampleSubnormalHigh_exp]
  have hy_val : ry.toReal = (3 / 8 : ℝ) := by
    rw [DekkerRepr.toReal_mk, exampleFormat_base]; norm_num
  have hrep : ∃ rx ry' : DekkerRepr exampleFormat,
      rx.toReal = (1 / 4 : ℝ) ∧ ry'.toReal = (3 / 8 : ℝ) ∧ ry'.exp ≤ rx.exp :=
    ⟨exampleSubnormalHigh, ry, hx_val, hy_val, by simp [ry, exampleSubnormalHigh_exp]⟩
  exact ⟨1 / 4, 3 / 8, by norm_num, hrep, add3op_eft_rn exampleFormat_base hrep⟩

/-! ### Sharpness counterexample for radix `β > 3` (`decimalExampleFormat`) -/

private lemma decimalExample_optimal_eq_ten_mul {fl : ℝ → ℝ}
    (hfl : IsOptimalRound decimalExampleFormat.dekkerSet fl) {x : ℝ} {k₀ : ℤ} (hk₀ : |k₀| < 100)
    (hclose : |(k₀ : ℝ) * 10 - x| < 5) (hgt99 : 99 < x - |(k₀ : ℝ) * 10 - x|) :
    fl x = (k₀ : ℝ) * 10 := by
  have hc_mem : (k₀ : ℝ) * 10 ∈ decimalExampleFormat.dekkerSet :=
    decimalExampleFormat.mem_dekkerSet_iff.mpr
      ⟨⟨k₀, 1, by simpa [DekkerFormat.mantBound_def] using hk₀, by simp, by simp⟩, by
        rw [DekkerRepr.toReal_mk, decimalExampleFormat_base]; norm_num⟩
  refine hfl.eq_of_strict_closest hc_mem fun a ha hne ↦ ?_
  obtain ⟨ra, rfl⟩ := decimalExampleFormat.mem_dekkerSet_iff.mp ha
  rcases le_or_gt ra.exp 0 with hexp0 | hexp1
  · have hm_lt : |ra.mant| < 100 := by simpa [DekkerFormat.mantBound_def] using ra.abs_mant_lt
    have hra_le : ra.toReal ≤ 99 := by
      calc ra.toReal ≤ |ra.toReal| := le_abs_self _
        _ = (|ra.mant| : ℝ) * (10 : ℝ) ^ ra.exp := by
            simpa [decimalExampleFormat_base] using ra.abs_toReal
        _ ≤ 99 * (10 : ℝ) ^ (0 : ℤ) :=
            mul_le_mul (by exact_mod_cast (show |ra.mant| ≤ 99 by omega))
              (zpow_le_zpow_right₀ (by norm_num) hexp0)
              (zpow_pos (by norm_num) ra.exp).le (by norm_num)
        _ = 99 := by norm_num
    have hdist : x - ra.toReal ≤ |ra.toReal - x| := abs_sub_comm ra.toReal x ▸ le_abs_self _
    linarith
  · lift ra.exp - 1 to ℕ using (by omega) with j hj
    set n : ℤ := ra.mant * (10 : ℤ) ^ j
    have hra_eq : ra.toReal = (n : ℝ) * 10 := by
      rw [ra.toReal_def, decimalExampleFormat_base, Nat.cast_ofNat,
        show ra.exp = (j : ℤ) + 1 by omega, zpow_add_one₀ (by norm_num), zpow_natCast]
      push_cast [n]; ring
    have hn_ne : n ≠ k₀ := fun h ↦ hne (by rw [hra_eq, h])
    have hgap : (10 : ℝ) ≤ |ra.toReal - (k₀ : ℝ) * 10| := by
      rw [hra_eq, ← sub_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10)]
      have h1 : (1 : ℝ) ≤ |(n : ℝ) - (k₀ : ℝ)| := by
        simpa [Int.cast_abs] using (show ((1 : ℤ) : ℝ) ≤ (|n - k₀| : ℝ) by
          exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hn_ne))
      linarith
    have htri : |ra.toReal - (k₀ : ℝ) * 10| ≤ |ra.toReal - x| + |(k₀ : ℝ) * 10 - x| := by
      simpa [sub_eq_add_neg, add_assoc] using abs_sub (ra.toReal - x) ((k₀ : ℝ) * 10 - x)
    linarith

/-- Counterexample showing that Dekker's `add3op` fails to be an error-free transformation in
decimal (`decimalExampleFormat`, `β = 10, t = 2`) even without overflow and with equal input
exponents `ry.exp = rx.exp = 0`, under every optimal rounding mode (`99 + 99 = 198` while
`z = 200`, `w = 100`, `zz = -1`, giving `z + zz = 199 ≠ 198`). -/
theorem exists_add3op_not_eft_decimal :
    ∃ rx ry : DekkerRepr decimalExampleFormat,
      ry.exp ≤ rx.exp ∧ |rx.toReal + ry.toReal| ≤ decimalExampleFormat.maxVal ∧
      ∀ fl : ℝ → ℝ, IsOptimalRound decimalExampleFormat.dekkerSet fl →
        (add3op fl rx.toReal ry.toReal).1 = 200 ∧
        fl ((add3op fl rx.toReal ry.toReal).1 - rx.toReal) = 100 ∧
        (add3op fl rx.toReal ry.toReal).2 = -1 ∧
        (add3op fl rx.toReal ry.toReal).1 + (add3op fl rx.toReal ry.toReal).2 = 199 ∧
        (add3op fl rx.toReal ry.toReal).1 + (add3op fl rx.toReal ry.toReal).2 ≠
          rx.toReal + ry.toReal := by
  let r99 : DekkerRepr decimalExampleFormat :=
    ⟨99, 0, by simp [DekkerFormat.mantBound_def], by simp, by simp⟩
  have hr99 : r99.toReal = 99 := by rw [DekkerRepr.toReal_mk]; norm_num
  refine ⟨r99, r99, le_rfl, ?_, fun fl hfl ↦ ?_⟩
  · rw [hr99, DekkerFormat.maxVal_def, DekkerFormat.mantBound_def, decimalExampleFormat_base,
      decimalExampleFormat_prec, decimalExampleFormat_emax]; norm_num
  · have hz : fl ((99 : ℝ) + 99) = 200 := by
      have h := decimalExample_optimal_eq_ten_mul hfl (x := 198) (k₀ := 20)
        (by decide) (by norm_num) (by norm_num); norm_num at h ⊢; exact h
    have hw : fl ((200 : ℝ) - 99) = 100 := by
      have h := decimalExample_optimal_eq_ten_mul hfl (x := 101) (k₀ := 10)
        (by decide) (by norm_num) (by norm_num); norm_num at h ⊢; exact h
    have hneg1_mem : (-1 : ℝ) ∈ decimalExampleFormat.dekkerSet :=
      decimalExampleFormat.mem_dekkerSet_iff.mpr
        ⟨⟨-1, 0, by simp [DekkerFormat.mantBound_def], by simp, by simp⟩, by
          rw [DekkerRepr.toReal_mk]; norm_num⟩
    have hzz : fl ((99 : ℝ) - 100) = -1 := by
      rw [show (99 : ℝ) - 100 = -1 by norm_num]; exact hfl.eq_self hneg1_mem
    rw [hr99]
    have hsum : (add3op fl 99 99).1 + (add3op fl 99 99).2 = 199 := by
      rw [add3op_fst, add3op_snd, hz, hw, hzz]; norm_num
    exact ⟨by simpa [add3op_fst] using hz, by rw [add3op_fst, hz]; exact hw,
      by rw [add3op_snd, hz, hw]; exact hzz, hsum, by rw [hsum]; norm_num⟩

/-! ### Unit-roundoff rounding bounds and underflow-to-zero counterexample -/

/-- Exact product identity `F.unitRoundoff * F.normalLower = 1 / 2`. -/
theorem DekkerFormat.unitRoundoff_mul_normalLower (F : DekkerFormat) :
    F.unitRoundoff * (F.normalLower : ℝ) = 1 / 2 := by
  rw [F.unitRoundoff_def, F.normalLower_def, Int.cast_pow, Int.cast_natCast, ← zpow_natCast,
    mul_assoc, ← zpow_add₀ F.base_pos.ne',
    show (1 - (F.prec : ℤ)) + ((F.prec - 1 : ℕ) : ℤ) = 0 by have := F.one_le_prec; omega,
    zpow_zero, mul_one]

/-- Half-ULP error bound `|fl z_tilde - z_tilde| ≤ (1 / 2) * β ^ rz.exp` for any representation
`rz` of a non-overflowing rounded output `fl z_tilde`. -/
theorem abs_round_sub_le_half_zpow {F : DekkerFormat} {fl : ℝ → ℝ}
    (hfl : IsOptimalRound F.dekkerSet fl) {z_tilde : ℝ} (hovf : |z_tilde| ≤ F.maxVal)
    (rz : DekkerRepr F) (hrz : rz.toReal = fl z_tilde) :
    |fl z_tilde - z_tilde| ≤ (1 / 2 : ℝ) * (F.base : ℝ) ^ rz.exp := by
  have hbz_pos : (0 : ℝ) < (F.base : ℝ) ^ rz.exp := zpow_pos F.base_pos rz.exp
  rw [← hrz, rz.toReal_def,
    show z_tilde = (z_tilde / (F.base : ℝ) ^ rz.exp) * (F.base : ℝ) ^ rz.exp from
      (div_mul_cancel₀ z_tilde hbz_pos.ne').symm,
    ← sub_mul, abs_mul, abs_of_pos hbz_pos]
  exact mul_le_mul_of_nonneg_right (abs_mant_sub_div_le_half hfl hovf rz hrz) hbz_pos.le

/-- Relative error bound `|fl z_tilde - z_tilde| ≤ F.unitRoundoff * |fl z_tilde|` when `fl z_tilde`
admits a normal representation. -/
theorem abs_round_sub_le_unitRoundoff_mul_abs_of_isNormal {F : DekkerFormat} {fl : ℝ → ℝ}
    (hfl : IsOptimalRound F.dekkerSet fl) {z_tilde : ℝ}
    (hovf : |z_tilde| ≤ F.maxVal) (rn : DekkerRepr F) (hrn_norm : rn.IsNormal)
    (hrn_val : rn.toReal = fl z_tilde) :
    |fl z_tilde - z_tilde| ≤ F.unitRoundoff * |fl z_tilde| := by
  have hbn_pos : (0 : ℝ) < (F.base : ℝ) ^ rn.exp := zpow_pos F.base_pos rn.exp
  have hnl : (F.normalLower : ℝ) ≤ (|rn.mant| : ℝ) := by
    exact_mod_cast (DekkerRepr.isNormal_iff rn |>.mp hrn_norm)
  calc |fl z_tilde - z_tilde|
      ≤ (1 / 2 : ℝ) * (F.base : ℝ) ^ rn.exp := abs_round_sub_le_half_zpow hfl hovf rn hrn_val
    _ = F.unitRoundoff * ((F.normalLower : ℝ) * (F.base : ℝ) ^ rn.exp) := by
        rw [← mul_assoc, F.unitRoundoff_mul_normalLower]
    _ ≤ F.unitRoundoff * ((|rn.mant| : ℝ) * (F.base : ℝ) ^ rn.exp) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hnl hbn_pos.le) F.unitRoundoff_pos.le
    _ = F.unitRoundoff * |fl z_tilde| := by rw [← rn.abs_toReal, hrn_val]

/-- Relative error bound `|fl z_tilde - z_tilde| ≤ F.unitRoundoff * |fl z_tilde|` for a nonzero,
non-subnormal rounded output. -/
theorem abs_round_sub_le_unitRoundoff_mul_abs {F : DekkerFormat} {fl : ℝ → ℝ}
    (hfl : IsOptimalRound F.dekkerSet fl) {z_tilde : ℝ} (hovf : |z_tilde| ≤ F.maxVal)
    (hnz : fl z_tilde ≠ 0) (hnsub : ¬ F.IsSubnormal (fl z_tilde)) :
    |fl z_tilde - z_tilde| ≤ F.unitRoundoff * |fl z_tilde| := by
  have hex_norm : ∃ rn : DekkerRepr F, rn.IsNormal ∧ rn.toReal = fl z_tilde := by
    by_contra hnot; exact hnsub ((F.isSubnormal_iff _).mpr ⟨hnz, hfl.mem _, hnot⟩)
  obtain ⟨rn, hrn_norm, hrn_val⟩ := hex_norm
  exact abs_round_sub_le_unitRoundoff_mul_abs_of_isNormal hfl hovf rn hrn_norm hrn_val

/-- Counterexample showing that `fl z_tilde ≠ 0` cannot be omitted from
`abs_round_sub_le_unitRoundoff_mul_abs`: on `exampleFormat`, `z_tilde = 2 ^ (-5)` rounds to `0`
under every optimal rounding `fl`, where `0` is not subnormal yet the output bound fails. -/
theorem exists_not_abs_round_sub_le_unitRoundoff_at_zero :
    ∃ z_tilde : ℝ, |z_tilde| ≤ exampleFormat.maxVal ∧
      ∀ fl : ℝ → ℝ, IsOptimalRound exampleFormat.dekkerSet fl →
        fl z_tilde = 0 ∧ ¬ exampleFormat.IsSubnormal (fl z_tilde) ∧
        ¬ (|fl z_tilde - z_tilde| ≤ exampleFormat.unitRoundoff * |fl z_tilde|) := by
  set z₀ : ℝ := (2 : ℝ) ^ (-5 : ℤ)
  have hz₀_val : z₀ = 1 / 32 := by norm_num [z₀]
  refine ⟨z₀, ?_, fun fl hfl ↦ ?_⟩
  · rw [hz₀_val, DekkerFormat.maxVal_def, exampleFormat_mantBound, exampleFormat_base,
      exampleFormat_emax]; norm_num
  · have hfl0 : fl z₀ = 0 := by
      refine hfl.eq_of_strict_closest exampleFormat.zero_mem_dekkerSet fun a ha hne ↦ ?_
      obtain ⟨ra, rfl⟩ := exampleFormat.mem_dekkerSet_iff.mp ha
      have hm_ne : ra.mant ≠ 0 := fun hm0 ↦ hne (ra.toReal_eq_zero_iff.mpr hm0)
      have ha_ge : (1 / 8 : ℝ) ≤ |ra.toReal| := by
        rw [ra.abs_toReal, exampleFormat_base, Nat.cast_ofNat]
        exact (show (1 / 8 : ℝ) = 1 * (2 : ℝ) ^ (-3 : ℤ) by norm_num).trans_le
          (mul_le_mul (by exact_mod_cast Int.one_le_abs hm_ne)
            (zpow_le_zpow_right₀ (by norm_num) (by simpa using ra.emin_le_exp))
            (by norm_num) (by positivity))
      have htri : |ra.toReal| ≤ |ra.toReal - (1 / 32 : ℝ)| + 1 / 32 := by
        simpa only [sub_add_cancel, show |(1 / 32 : ℝ)| = 1 / 32 by norm_num] using
          abs_add_le (ra.toReal - (1 / 32 : ℝ)) (1 / 32 : ℝ)
      rw [hz₀_val, show |(0 : ℝ) - 1 / 32| = 1 / 32 by norm_num]; linarith
    refine ⟨hfl0, ?_, by rw [hfl0, hz₀_val]; norm_num⟩
    rw [hfl0, exampleFormat.isSubnormal_iff]; rintro ⟨h0, _⟩; exact h0 rfl

/-! ### Output-relative and input-relative addition error bounds and 3op corollaries -/

/-- Unconditional output-relative rounding error bound for floating-point addition in `F.dekkerSet`
(including zero and subnormal outputs). -/
theorem abs_flAdd_sub_le_unitRoundoff_mul_output {F : DekkerFormat} {fl : ℝ → ℝ}
    (hfl : IsOptimalRound F.dekkerSet fl) {x y : ℝ}
    (hx : x ∈ F.dekkerSet) (hy : y ∈ F.dekkerSet) (hovf : |x + y| ≤ F.maxVal) :
    |fl (x + y) - (x + y)| ≤ F.unitRoundoff * |fl (x + y)| := by
  rcases F.exists_normal_or_emin_repr (hfl.mem (x + y)) with
    ⟨rn, hrn_norm, hrn_val⟩ | ⟨r, hr_exp, hr_sub, hr_val⟩
  · exact abs_round_sub_le_unitRoundoff_mul_abs_of_isNormal hfl hovf rn hrn_norm hrn_val
  · have hnon : fl (x + y) ∈ F.nonNormalSet := F.mem_nonNormalSet_iff.mpr
      ⟨r.mant, DekkerRepr.isSubnormalRepr_iff r |>.mp hr_sub,
        by rw [← hr_val, r.toReal_def, hr_exp]⟩
    rw [flAdd_exact_of_mem_nonNormalSet hfl.isFaithfulRound hx hy hnon,
      sub_self, abs_zero]
    exact mul_nonneg F.unitRoundoff_pos.le (abs_nonneg _)

/-- Combined half-ULP and output-relative error bounds for floating-point addition in `F.dekkerSet`
without any normality restriction on `fl (x + y)`. -/
theorem abs_flAdd_sub_bounds_output {F : DekkerFormat} {fl : ℝ → ℝ}
    (hfl : IsOptimalRound F.dekkerSet fl) {x y : ℝ} (hx : x ∈ F.dekkerSet)
    (hy : y ∈ F.dekkerSet) (hovf : |x + y| ≤ F.maxVal) (rz : DekkerRepr F)
    (hrz : rz.toReal = fl (x + y)) :
    |fl (x + y) - (x + y)| ≤ (1 / 2 : ℝ) * (F.base : ℝ) ^ rz.exp ∧
      |fl (x + y) - (x + y)| ≤ F.unitRoundoff * |fl (x + y)| :=
  ⟨abs_round_sub_le_half_zpow hfl hovf rz hrz,
    abs_flAdd_sub_le_unitRoundoff_mul_output hfl hx hy hovf⟩

/-- Output-based half-ULP and unit-roundoff bounds on the `add3op` compensation term `(z, zz).2`
for radices `F.base ≤ 3` when no overflow occurs. -/
theorem add3op_snd_bounds_output_of_base_le_three {F : DekkerFormat} {fl : ℝ → ℝ}
    (hb : F.base ≤ 3) (hfl : IsOptimalRound F.dekkerSet fl)
    (rx ry rz : DekkerRepr F) (hexp : ry.exp ≤ rx.exp) (hovf : |rx.toReal + ry.toReal| ≤ F.maxVal)
    (hrz : rz.toReal = (add3op fl rx.toReal ry.toReal).1) :
    |(add3op fl rx.toReal ry.toReal).2| ≤ (1 / 2 : ℝ) * (F.base : ℝ) ^ rz.exp ∧
      |(add3op fl rx.toReal ry.toReal).2| ≤
        F.unitRoundoff * |(add3op fl rx.toReal ry.toReal).1| := by
  rw [add3op_snd_eq_sub_of_base_le_three hb hfl ⟨rx, ry, rfl, rfl, hexp⟩, abs_sub_comm, add3op_fst]
  exact abs_flAdd_sub_bounds_output hfl (F.mem_dekkerSet_iff.mpr ⟨rx, rfl⟩)
    (F.mem_dekkerSet_iff.mpr ⟨ry, rfl⟩) hovf rz (by simpa [add3op_fst] using hrz)

/-- Output-based half-ULP and unit-roundoff bounds on the `add3op` compensation term `(z, zz).2`
in binary Dekker formats (`F.base = 2`) when no overflow occurs. -/
theorem add3op_snd_bounds_output {F : DekkerFormat} {fl : ℝ → ℝ}
    (hb : F.base = 2) (hfl : IsOptimalRound F.dekkerSet fl) (rx ry rz : DekkerRepr F)
    (hexp : ry.exp ≤ rx.exp) (hovf : |rx.toReal + ry.toReal| ≤ F.maxVal)
    (hrz : rz.toReal = (add3op fl rx.toReal ry.toReal).1) :
    |(add3op fl rx.toReal ry.toReal).2| ≤ (1 / 2 : ℝ) * (F.base : ℝ) ^ rz.exp ∧
      |(add3op fl rx.toReal ry.toReal).2| ≤ F.unitRoundoff * |(add3op fl rx.toReal ry.toReal).1| :=
  add3op_snd_bounds_output_of_base_le_three (by omega) hfl rx ry rz hexp hovf hrz

/-- Strict input-relative bound in higher exponent bins (`F.emin < F.minBinExp (x + y)`). -/
theorem abs_flAdd_sub_lt_unitRoundoff_mul_input_of_emin_lt {F : DekkerFormat} {fl : ℝ → ℝ}
    (hfl : IsOptimalRound F.dekkerSet fl) {x y : ℝ} (hovf : |x + y| ≤ F.maxVal)
    (hgt : F.emin < F.minBinExp (x + y)) :
    |fl (x + y) - (x + y)| < F.unitRoundoff * |x + y| := by
  set z_tilde : ℝ := x + y; set E : ℤ := F.minBinExp z_tilde
  have hbE_pos : (0 : ℝ) < (F.base : ℝ) ^ E := zpow_pos F.base_pos E
  rcases (F.normalLower_mul_zpow_minBinExp_le_abs hovf hgt).eq_or_lt with heq | hstrict
  · have hnl_lt : |F.normalLower| < F.mantBound := by
      simpa [abs_of_pos F.normalLower_pos] using F.normalLower_lt_mantBound
    have habs_mem : |z_tilde| ∈ F.dekkerSet := F.mem_dekkerSet_iff.mpr
      ⟨⟨F.normalLower, E, hnl_lt, F.emin_le_minBinExp z_tilde, F.minBinExp_le_emax z_tilde⟩,
        (DekkerRepr.toReal_mk ..).trans heq⟩
    have hz_mem : z_tilde ∈ F.dekkerSet := by
      rcases abs_cases z_tilde with ⟨hpos, _⟩ | ⟨hneg, _⟩
      · rwa [hpos] at habs_mem
      · rwa [hneg, F.neg_mem_dekkerSet_iff] at habs_mem
    rw [hfl.eq_self hz_mem, sub_self, abs_zero, ← heq]
    exact mul_pos F.unitRoundoff_pos (mul_pos (by exact_mod_cast F.normalLower_pos) hbE_pos)
  · set ζ : ℝ := z_tilde / (F.base : ℝ) ^ E
    have hz_eq : z_tilde = ζ * (F.base : ℝ) ^ E := (div_mul_cancel₀ z_tilde hbE_pos.ne').symm
    have hrn_val : F.rn z_tilde = (FloatingPoint.roundEven ζ : ℝ) * (F.base : ℝ) ^ E := by
      rw [F.rn_apply, F.roundWith_of_abs_le_maxVal FloatingPoint.roundEven hovf]
    calc |fl z_tilde - z_tilde|
        ≤ |F.rn z_tilde - z_tilde| := hfl.abs_sub_le z_tilde (F.rn_mem_dekkerSet z_tilde)
      _ = |(FloatingPoint.roundEven ζ : ℝ) - ζ| * (F.base : ℝ) ^ E := by
          rw [hrn_val, hz_eq, ← sub_mul, abs_mul, abs_of_pos hbE_pos]
      _ ≤ (1 / 2 : ℝ) * (F.base : ℝ) ^ E :=
          mul_le_mul_of_nonneg_right (isNearestIntRound_roundEven.abs_sub_le_half ζ) hbE_pos.le
      _ = F.unitRoundoff * ((F.normalLower : ℝ) * (F.base : ℝ) ^ E) := by
          rw [← mul_assoc, F.unitRoundoff_mul_normalLower]
      _ < F.unitRoundoff * |z_tilde| := mul_lt_mul_of_pos_left hstrict F.unitRoundoff_pos

/-- Input-relative error bound for floating-point addition in `F.dekkerSet` under any optimal
rounding `fl`: `|fl (x + y) - (x + y)| ≤ F.unitRoundoff * |x + y|`. -/
theorem abs_flAdd_sub_le_unitRoundoff_mul_input {F : DekkerFormat} {fl : ℝ → ℝ}
    (hfl : IsOptimalRound F.dekkerSet fl) {x y : ℝ}
    (hx : x ∈ F.dekkerSet) (hy : y ∈ F.dekkerSet) (hovf : |x + y| ≤ F.maxVal) :
    |fl (x + y) - (x + y)| ≤ F.unitRoundoff * |x + y| := by
  set z_tilde : ℝ := x + y
  have hlt_bin := F.abs_lt_mantBound_mul_zpow_minBinExp hovf
  rcases (F.emin_le_minBinExp z_tilde).eq_or_lt with hE_min | hE_gt
  · obtain ⟨rx, rfl⟩ := F.mem_dekkerSet_iff.mp hx; obtain ⟨ry, rfl⟩ := F.mem_dekkerSet_iff.mp hy
    lift rx.exp - F.emin to ℕ using sub_nonneg.mpr rx.emin_le_exp with kx hkx
    lift ry.exp - F.emin to ℕ using sub_nonneg.mpr ry.emin_le_exp with ky hky
    set m : ℤ := rx.mant * (F.base : ℤ) ^ kx + ry.mant * (F.base : ℤ) ^ ky
    have hemin_pos : (0 : ℝ) < (F.base : ℝ) ^ F.emin := zpow_pos F.base_pos F.emin
    have hz_eq : z_tilde = (m : ℝ) * (F.base : ℝ) ^ F.emin := by
      simp only [z_tilde, rx.toReal_def, ry.toReal_def, show rx.exp = (kx : ℤ) + F.emin by omega,
        show ry.exp = (ky : ℤ) + F.emin by omega, zpow_add₀ F.base_pos.ne', zpow_natCast]
      push_cast [m]; ring
    have hm_lt : |m| < F.mantBound := by
      rw [← hE_min, hz_eq, abs_mul, abs_of_pos hemin_pos,
        mul_lt_mul_iff_left₀ hemin_pos] at hlt_bin
      exact abs_int_lt_of_cast_lt hlt_bin
    have hz_mem : z_tilde ∈ F.dekkerSet := F.mem_dekkerSet_iff.mpr
      ⟨⟨m, F.emin, hm_lt, le_rfl, F.emin_le_emax⟩, (DekkerRepr.toReal_mk ..).trans hz_eq.symm⟩
    rw [hfl.eq_self hz_mem, sub_self, abs_zero]
    exact mul_nonneg F.unitRoundoff_pos.le (abs_nonneg _)
  · exact (abs_flAdd_sub_lt_unitRoundoff_mul_input_of_emin_lt hfl hovf hE_gt).le

/-- Canonical bridge to `FloatingPoint.IsFloatRound` for optimal addition in `F.dekkerSet`. -/
theorem isFloatRound_flAdd_dekker {F : DekkerFormat} {fl : ℝ → ℝ}
    (hfl : IsOptimalRound F.dekkerSet fl) {x y : ℝ} (hx : x ∈ F.dekkerSet) (hy : y ∈ F.dekkerSet)
    (hovf : |x + y| ≤ F.maxVal) :
    FloatingPoint.IsFloatRound F.unitRoundoff (x + y) (fl (x + y)) := by
  rw [FloatingPoint.isFloatRound_iff]
  have herr := abs_flAdd_sub_le_unitRoundoff_mul_input hfl hx hy hovf
  by_cases hz : x + y = 0
  · rw [hz, abs_zero, mul_zero] at herr
    exact ⟨0, by simpa using F.unitRoundoff_pos.le,
      by rw [hz, show fl 0 = 0 by simpa using abs_nonpos_iff.mp herr]; ring⟩
  · refine ⟨(fl (x + y) - (x + y)) / (x + y), by rwa [abs_div, div_le_iff₀ (abs_pos.mpr hz)], ?_⟩
    have := mul_div_cancel₀ (fl (x + y) - (x + y)) hz; linarith

/-- Relative-perturbation form `fl (x + y) = (1 + δ) * (x + y)` with `|δ| ≤ F.unitRoundoff`. -/
theorem exists_rel_error_flAdd_dekker {F : DekkerFormat} {fl : ℝ → ℝ}
    (hfl : IsOptimalRound F.dekkerSet fl) {x y : ℝ} (hx : x ∈ F.dekkerSet) (hy : y ∈ F.dekkerSet)
    (hovf : |x + y| ≤ F.maxVal) :
    ∃ δ : ℝ, |δ| ≤ F.unitRoundoff ∧ fl (x + y) = (1 + δ) * (x + y) := by
  obtain ⟨δ, hδ, heq⟩ :=
    (FloatingPoint.isFloatRound_iff _ _ _).mp (isFloatRound_flAdd_dekker hfl hx hy hovf)
  exact ⟨δ, hδ, by linarith⟩

/-- Input-relative bound `|(z, zz).2| ≤ F.unitRoundoff * |x + y|` for `add3op` when `F.base ≤ 3`. -/
theorem add3op_snd_le_unitRoundoff_mul_add_of_base_le_three {F : DekkerFormat} {fl : ℝ → ℝ}
    (hb : F.base ≤ 3) (hfl : IsOptimalRound F.dekkerSet fl)
    (rx ry : DekkerRepr F) (hexp : ry.exp ≤ rx.exp) (hovf : |rx.toReal + ry.toReal| ≤ F.maxVal) :
    |(add3op fl rx.toReal ry.toReal).2| ≤ F.unitRoundoff * |rx.toReal + ry.toReal| := by
  rw [add3op_snd_eq_sub_of_base_le_three hb hfl ⟨rx, ry, rfl, rfl, hexp⟩, abs_sub_comm]
  exact abs_flAdd_sub_le_unitRoundoff_mul_input hfl
    (F.mem_dekkerSet_iff.mpr ⟨rx, rfl⟩) (F.mem_dekkerSet_iff.mpr ⟨ry, rfl⟩) hovf

/-- Input-relative bound `|(z, zz).2| ≤ F.unitRoundoff * |x + y|` for `add3op` when `F.base = 2`. -/
theorem add3op_snd_le_unitRoundoff_mul_add {F : DekkerFormat} {fl : ℝ → ℝ}
    (hb : F.base = 2) (hfl : IsOptimalRound F.dekkerSet fl) (rx ry : DekkerRepr F)
    (hexp : ry.exp ≤ rx.exp) (hovf : |rx.toReal + ry.toReal| ≤ F.maxVal) :
    |(add3op fl rx.toReal ry.toReal).2| ≤ F.unitRoundoff * |rx.toReal + ry.toReal| :=
  add3op_snd_le_unitRoundoff_mul_add_of_base_le_three (by omega) hfl rx ry hexp hovf

end Papers.arxiv_2602_19452
