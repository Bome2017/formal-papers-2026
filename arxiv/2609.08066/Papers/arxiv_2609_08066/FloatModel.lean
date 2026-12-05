module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mohit Sinha, "Finite-Precision Symmetric Krylov Methods: Exact Rounding Examples, Block Paige
Identities, and a Variable-Block Lanczos Model", arXiv:2609.08066,
https://arxiv.org/abs/2609.08066. Original paper copyright (c) 2026 Mohit Sinha, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.NumericalAnalysis.FloatingPoint.Binade
public import Mathlib.GroupTheory.Perm.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Binary Floating-Point Model, Normal Range, and Higham Error Accumulation

This module establishes the scalar binary round-to-nearest model, finite normal-range predicates,
Higham's $\gamma_s$ constant, $(u, \omega)$ rounding bounds, and permutation-ordered floating-point
summation built directly on `PaperLib.NumericalAnalysis.FloatingPoint`.

## Main declarations

- `Papers.«arxiv-2609.08066».rnBinade_two_zpow_mul`,
  `Papers.«arxiv-2609.08066».rnBinade_div_zpow_two`,
  `Papers.«arxiv-2609.08066».rnBinade_sqrt_zpow_two_even`,
  `Papers.«arxiv-2609.08066».rnBinade_one_sub_eq_one_of_le`,
  `Papers.«arxiv-2609.08066».rnBinade_zpow_two_sub_eq_self_of_lt`.
- `Papers.«arxiv-2609.08066».IsNormalBinaryFloat`,
  `Papers.«arxiv-2609.08066».InNormalRange`,
  `Papers.«arxiv-2609.08066».fl_eq_self_of_isNormalBinaryFloat`,
  `Papers.«arxiv-2609.08066».fl_two_zpow_mul_eq`,
  `Papers.«arxiv-2609.08066».isFloatRound_of_inNormalRange`.
- `Papers.«arxiv-2609.08066».gamma`, `Papers.«arxiv-2609.08066».one_add_pow_sub_one_le_gamma`,
  `Papers.«arxiv-2609.08066».abs_fl_add_sub_le`, `Papers.«arxiv-2609.08066».abs_fl_sub_sub_le`,
  `Papers.«arxiv-2609.08066».abs_fl_mul_sub_le`, `Papers.«arxiv-2609.08066».abs_fl_div_sub_le`.
- `Papers.«arxiv-2609.08066».flSumOp`, `Papers.«arxiv-2609.08066».FlSumOpWithin`,
  `Papers.«arxiv-2609.08066».flSumPermOp`, `Papers.«arxiv-2609.08066».abs_flSumOp_sub_sum_le`.

## Source correspondence

- `main.tex` (`arXiv:2609.08066`):
  - Section `\label{sec:arithmetic-model}` (`\label{eq:relative-rounding-model}`,
    `\label{eq:dot-error-model}`, `\label{eq:absolute-rounding}`):
    `IsNormalBinaryFloat`, `InNormalRange`, `gamma`, `one_add_pow_sub_one_le_gamma`,
    `abs_fl_add_sub_le`, `abs_fl_sub_sub_le`, `abs_fl_mul_sub_le`, `abs_fl_div_sub_le`,
    `flSumOp`, `flSumPermOp`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2609_08066

open FloatingPoint

/-! ### Binary round-to-nearest helpers and finite normal-range predicates -/

section NormalRange

/-- Left-multiplication scaling equivariance:
`rnBinade p (2 ^ k * x) = 2 ^ k * rnBinade p x`. -/
theorem rnBinade_two_zpow_mul (p : ℕ) (k : ℤ) (x : ℝ) :
    rnBinade p ((2 : ℝ) ^ k * x) = (2 : ℝ) ^ k * rnBinade p x := by
  rw [mul_comm, rnBinade_mul_zpow_two, mul_comm]

/-- Division by a power of two commutes with `rnBinade`:
`rnBinade p (x / 2 ^ k) = rnBinade p x / 2 ^ k`. -/
theorem rnBinade_div_zpow_two (p : ℕ) (x : ℝ) (k : ℤ) :
    rnBinade p (x / (2 : ℝ) ^ k) = rnBinade p x / (2 : ℝ) ^ k := by
  rw [div_eq_mul_inv, div_eq_mul_inv, ← zpow_neg, rnBinade_mul_zpow_two]

/-- Exact square root of an even power of two under `rnBinade`:
`rnBinade p (√(2 ^ (2 * k))) = 2 ^ k` for `1 ≤ p`. -/
theorem rnBinade_sqrt_zpow_two_even {p : ℕ} (hp : 1 ≤ p) (k : ℤ) :
    rnBinade p (Real.sqrt ((2 : ℝ) ^ (2 * k))) = (2 : ℝ) ^ k := by
  have hkpos : (0 : ℝ) ≤ (2 : ℝ) ^ k := by positivity
  have hsq : (2 : ℝ) ^ (2 * k) = ((2 : ℝ) ^ k) ^ 2 := by
    rw [pow_two, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), two_mul]
  rw [hsq, Real.sqrt_sq hkpos, rnBinade_zpow_two hp k]

/-- Downward absorption at `1` (including the tie): for `2 ≤ p` and `0 ≤ ε ≤ unitRoundoff p / 2`,
`rnBinade p (1 - ε) = 1`. -/
theorem rnBinade_one_sub_eq_one_of_le {p : ℕ} (hp : 2 ≤ p) {ε : ℝ}
    (h0 : 0 ≤ ε) (hε : ε ≤ unitRoundoff p / 2) : rnBinade p (1 - ε) = 1 := by
  rcases h0.eq_or_lt with rfl | hεpos
  · simpa using rnBinade_one (by omega : 1 ≤ p)
  · have hu_pos : 0 < unitRoundoff p := unitRoundoff_pos p
    have hu_le : unitRoundoff p ≤ 1 / 4 := by
      rw [unitRoundoff_def]
      calc (2 : ℝ) ^ (-(p : ℤ)) ≤ (2 : ℝ) ^ (-2 : ℤ) :=
            zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
        _ = 1 / 4 := by norm_num
    have hx_lo : (2 : ℝ) ^ (-1 : ℤ) ≤ 1 - ε := by norm_num; linarith
    have hx_pos : 0 < 1 - ε := by linarith
    have hx_lt : 1 - ε < (2 : ℝ) ^ ((-1 : ℤ) + 1) := by norm_num; linarith
    have hexp : binadeExponent (1 - ε) = -1 := by
      rw [binadeExponent_eq_iff hx_pos.ne', abs_of_pos hx_pos]
      exact ⟨hx_lo, hx_lt⟩
    have hulp : binadeUlp p (1 - ε) = unitRoundoff p := by
      rw [binadeUlp_of_ne_zero p hx_pos.ne', hexp, unitRoundoff_def]
      congr 1; ring
    have hpow : ((2 ^ p : ℤ) : ℝ) * unitRoundoff p = 1 := by
      rw [unitRoundoff_def]; push_cast
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), add_neg_cancel, zpow_zero]
    have hdiv : (1 - ε) / unitRoundoff p - ((2 ^ p : ℤ) : ℝ) = -(ε / unitRoundoff p) := by
      rw [sub_div, show (1 : ℝ) / unitRoundoff p = ((2 ^ p : ℤ) : ℝ) by
        rw [div_eq_iff hu_pos.ne', hpow]]
      ring
    have hdist : |(1 - ε) / unitRoundoff p - ((2 ^ p : ℤ) : ℝ)| ≤ 1 / 2 := by
      rw [hdiv, abs_neg, abs_of_nonneg (div_nonneg hεpos.le hu_pos.le), div_le_iff₀ hu_pos]
      linarith
    have heven : Even ((2 ^ p : ℤ)) := by
      rw [show p = (p - 1) + 1 by omega, pow_succ']
      exact ⟨(2 ^ (p - 1) : ℤ), by ring⟩
    rw [rnBinade_of_ne_zero p hx_pos.ne', hulp,
      roundEven_eq_of_even_of_abs_sub_le_half heven hdist, hpow]

/-- Strict downward absorption at `1`: for `2 ≤ p`, `0 ≤ ε`, and `ε < unitRoundoff p / 2`,
`rnBinade p (1 - ε) = 1`. -/
theorem rnBinade_one_sub_eq_one_of_lt {p : ℕ} (hp : 2 ≤ p) {ε : ℝ}
    (h0 : 0 ≤ ε) (hε : ε < unitRoundoff p / 2) : rnBinade p (1 - ε) = 1 :=
  rnBinade_one_sub_eq_one_of_le hp h0 hε.le

/-- Strict downward absorption at `2 ^ k`: for `2 ≤ p`, `k : ℤ`, `0 ≤ ε`, and
`ε < 2 ^ k * unitRoundoff p / 2`, `rnBinade p (2 ^ k - ε) = 2 ^ k`. -/
theorem rnBinade_zpow_two_sub_eq_self_of_lt {p : ℕ} (hp : 2 ≤ p) (k : ℤ) {ε : ℝ}
    (h0 : 0 ≤ ε) (hε : ε < (2 : ℝ) ^ k * unitRoundoff p / 2) :
    rnBinade p ((2 : ℝ) ^ k - ε) = (2 : ℝ) ^ k := by
  have hkpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  rw [show (2 : ℝ) ^ k - ε = (1 - ε / (2 : ℝ) ^ k) * (2 : ℝ) ^ k by field_simp [hkpos.ne'],
    rnBinade_mul_zpow_two]
  have hlt : ε / (2 : ℝ) ^ k < unitRoundoff p / 2 := by
    rw [div_lt_iff₀ hkpos]; linarith
  rw [rnBinade_one_sub_eq_one_of_lt hp (div_nonneg h0 hkpos.le) hlt, one_mul]

/-- A real number `x` is a normal (or zero) binary precision-`p` float with exponent range
`[eMin, eMax]` if `x = 0` or `x` is on the precision-`p` binary grid with
`2 ^ eMin ≤ |x| ≤ (2 - machineEps p) * 2 ^ eMax`. -/
def IsNormalBinaryFloat (p : ℕ) (eMin eMax : ℤ) (x : ℝ) : Prop :=
  x = 0 ∨ (IsBinaryFloat p x ∧ (2 : ℝ) ^ eMin ≤ |x| ∧
    |x| ≤ (2 - machineEps p) * (2 : ℝ) ^ eMax)

/-- Definitional expansion of `IsNormalBinaryFloat`. -/
theorem isNormalBinaryFloat_def (p : ℕ) (eMin eMax : ℤ) (x : ℝ) :
    IsNormalBinaryFloat p eMin eMax x =
      (x = 0 ∨ (IsBinaryFloat p x ∧ (2 : ℝ) ^ eMin ≤ |x| ∧
        |x| ≤ (2 - machineEps p) * (2 : ℝ) ^ eMax)) := by rfl

@[simp, grind =] theorem isNormalBinaryFloat_iff (p : ℕ) (eMin eMax : ℤ) (x : ℝ) :
    IsNormalBinaryFloat p eMin eMax x ↔
      x = 0 ∨ (IsBinaryFloat p x ∧ (2 : ℝ) ^ eMin ≤ |x| ∧
        |x| ≤ (2 - machineEps p) * (2 : ℝ) ^ eMax) := by rfl

theorem isNormalBinaryFloat_zero (p : ℕ) (eMin eMax : ℤ) :
    IsNormalBinaryFloat p eMin eMax 0 := Or.inl rfl

theorem IsNormalBinaryFloat.isBinaryFloat {p : ℕ} {eMin eMax : ℤ} {x : ℝ}
    (hx : IsNormalBinaryFloat p eMin eMax x) : IsBinaryFloat p x := by
  rcases hx with rfl | ⟨hb, -, -⟩
  · exact isBinaryFloat_zero p
  · exact hb

theorem IsNormalBinaryFloat.neg {p : ℕ} {eMin eMax : ℤ} {x : ℝ}
    (hx : IsNormalBinaryFloat p eMin eMax x) : IsNormalBinaryFloat p eMin eMax (-x) := by
  rcases hx with rfl | ⟨hb, hlo, hhi⟩
  · exact Or.inl neg_zero
  · exact Or.inr ⟨hb.neg, by simpa using hlo, by simpa using hhi⟩

/-- Every power of two `2 ^ k` with `eMin ≤ k ≤ eMax` is a normal binary float for `1 ≤ p`. -/
theorem isNormalBinaryFloat_zpow_two {p : ℕ} (hp : 1 ≤ p) {eMin eMax k : ℤ}
    (hlo : eMin ≤ k) (hhi : k ≤ eMax) :
    IsNormalBinaryFloat p eMin eMax ((2 : ℝ) ^ k) := by
  refine Or.inr ⟨isBinaryFloat_zpow_two hp k, ?_, ?_⟩
  · rw [abs_of_pos (by positivity)]
    exact zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hlo
  · rw [abs_of_pos (by positivity)]
    have h1 : (1 : ℝ) ≤ 2 - machineEps p := by linarith [machineEps_le_one hp]
    calc (2 : ℝ) ^ k ≤ (2 : ℝ) ^ eMax := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hhi
      _ = 1 * (2 : ℝ) ^ eMax := (one_mul _).symm
      _ ≤ (2 - machineEps p) * (2 : ℝ) ^ eMax :=
          mul_le_mul_of_nonneg_right h1 (by positivity)

/-- A real number `z` lies in the normal rounding range for precision `p` and exponent bounds
`[eMin, eMax]` if `z = 0` or `2 ^ eMin ≤ |z|` and
`|rnBinade p z| ≤ (2 - machineEps p) * 2 ^ eMax`. -/
def InNormalRange (p : ℕ) (eMin eMax : ℤ) (z : ℝ) : Prop :=
  z = 0 ∨ ((2 : ℝ) ^ eMin ≤ |z| ∧ |rnBinade p z| ≤ (2 - machineEps p) * (2 : ℝ) ^ eMax)

/-- Definitional expansion of `InNormalRange`. -/
theorem inNormalRange_def (p : ℕ) (eMin eMax : ℤ) (z : ℝ) :
    InNormalRange p eMin eMax z =
      (z = 0 ∨ ((2 : ℝ) ^ eMin ≤ |z| ∧
        |rnBinade p z| ≤ (2 - machineEps p) * (2 : ℝ) ^ eMax)) := by rfl

@[simp, grind =] theorem inNormalRange_iff (p : ℕ) (eMin eMax : ℤ) (z : ℝ) :
    InNormalRange p eMin eMax z ↔
      z = 0 ∨ ((2 : ℝ) ^ eMin ≤ |z| ∧
        |rnBinade p z| ≤ (2 - machineEps p) * (2 : ℝ) ^ eMax) := by rfl

theorem inNormalRange_zero (p : ℕ) (eMin eMax : ℤ) :
    InNormalRange p eMin eMax 0 := Or.inl rfl

theorem InNormalRange.neg {p : ℕ} {eMin eMax : ℤ} {z : ℝ}
    (hz : InNormalRange p eMin eMax z) : InNormalRange p eMin eMax (-z) := by
  rcases hz with rfl | ⟨hlo, hhi⟩
  · exact Or.inl neg_zero
  · exact Or.inr ⟨by simpa using hlo, by simpa [rnBinade_neg] using hhi⟩

/-- Every normal binary float lies in `InNormalRange` for `1 ≤ p`. -/
theorem IsNormalBinaryFloat.inNormalRange {p : ℕ} (hp : 1 ≤ p) {eMin eMax : ℤ} {x : ℝ}
    (hx : IsNormalBinaryFloat p eMin eMax x) : InNormalRange p eMin eMax x := by
  rcases hx with rfl | ⟨hb, hlo, hhi⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨hlo, by rwa [rnBinade_eq_self_of_isBinaryFloat hp hb]⟩

/-- Any rounding map agreeing with `rnBinade p` on `InNormalRange p eMin eMax` fixes every normal
binary float when `1 ≤ p`. -/
theorem fl_eq_self_of_isNormalBinaryFloat {p : ℕ} (hp : 1 ≤ p) {eMin eMax : ℤ}
    {fl : ℝ → ℝ} (hfl : ∀ z, InNormalRange p eMin eMax z → fl z = rnBinade p z)
    {x : ℝ} (hx : IsNormalBinaryFloat p eMin eMax x) : fl x = x := by
  rw [hfl x (hx.inNormalRange hp), rnBinade_eq_self_of_isBinaryFloat hp hx.isBinaryFloat]

/-- Dyadic scaling equivariance for any rounding map agreeing with `rnBinade p` on
`InNormalRange p eMin eMax`, whenever both `z` and `2 ^ t * z` lie in the normal range. -/
theorem fl_two_zpow_mul_eq {p : ℕ} {eMin eMax : ℤ} {fl : ℝ → ℝ}
    (hfl : ∀ z, InNormalRange p eMin eMax z → fl z = rnBinade p z)
    (t : ℤ) {z : ℝ} (hz : InNormalRange p eMin eMax z)
    (hzt : InNormalRange p eMin eMax ((2 : ℝ) ^ t * z)) :
    fl ((2 : ℝ) ^ t * z) = (2 : ℝ) ^ t * fl z := by
  rw [hfl _ hzt, hfl _ hz, rnBinade_two_zpow_mul]

/-- Any rounding map agreeing with `rnBinade p` on `InNormalRange p eMin eMax` satisfies the
standard relative-error model `IsFloatRound (unitRoundoff p)` on `InNormalRange p eMin eMax`. -/
theorem isFloatRound_of_inNormalRange {p : ℕ} {eMin eMax : ℤ} {fl : ℝ → ℝ}
    (hfl : ∀ z, InNormalRange p eMin eMax z → fl z = rnBinade p z)
    {z : ℝ} (hz : InNormalRange p eMin eMax z) :
    IsFloatRound (unitRoundoff p) z (fl z) := by
  rw [hfl z hz]
  exact isFloatRound_rnBinade p z

end NormalRange

/-! ### Higham's `γ_s` constant and `(u, ω)` scalar rounding bounds -/

section GammaAndAbsModel

/-- Higham's error accumulation constant `γ_s = s * u / (1 - s * u)`. -/
noncomputable def gamma (s : ℕ) (u : ℝ) : ℝ := (s : ℝ) * u / (1 - (s : ℝ) * u)

/-- Definitional expansion of `gamma`. -/
theorem gamma_def (s : ℕ) (u : ℝ) : gamma s u = (s : ℝ) * u / (1 - (s : ℝ) * u) := by rfl

@[simp, grind =] theorem gamma_zero (u : ℝ) : gamma 0 u = 0 := by simp [gamma_def]

@[simp, grind =] theorem gamma_zero_right (s : ℕ) : gamma s 0 = 0 := by simp [gamma_def]

/-- `gamma s u` is nonnegative whenever `0 ≤ u` and `s * u < 1`. -/
theorem gamma_nonneg {s : ℕ} {u : ℝ} (hu : 0 ≤ u) (hsu : (s : ℝ) * u < 1) : 0 ≤ gamma s u := by
  rw [gamma_def]
  exact div_nonneg (mul_nonneg (Nat.cast_nonneg s) hu) (sub_pos.mpr hsu).le

/-- `gamma s u` is strictly positive whenever `1 ≤ s`, `0 < u`, and `s * u < 1`. -/
theorem gamma_pos {s : ℕ} (hs : 1 ≤ s) {u : ℝ} (hu : 0 < u) (hsu : (s : ℝ) * u < 1) :
    0 < gamma s u := by
  rw [gamma_def]
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  exact div_pos (mul_pos hs_pos hu) (sub_pos.mpr hsu)

/-- `gamma s u` is monotone in `s` whenever `0 ≤ u` and `t * u < 1`. -/
theorem gamma_mono_left {s t : ℕ} (hst : s ≤ t) {u : ℝ} (hu : 0 ≤ u)
    (htu : (t : ℝ) * u < 1) : gamma s u ≤ gamma t u := by
  have hstR : (s : ℝ) * u ≤ (t : ℝ) * u := mul_le_mul_of_nonneg_right (by exact_mod_cast hst) hu
  have hden_s : 0 < 1 - (s : ℝ) * u := by linarith
  have hden_t : 0 < 1 - (t : ℝ) * u := by linarith
  rw [gamma_def, gamma_def, div_le_div_iff₀ hden_s hden_t]
  nlinarith

/-- `gamma s u` is monotone in `u` whenever `0 ≤ u ≤ v` and `s * v < 1`. -/
theorem gamma_mono_right (s : ℕ) {u v : ℝ} (_hu : 0 ≤ u) (huv : u ≤ v)
    (hsv : (s : ℝ) * v < 1) : gamma s u ≤ gamma s v := by
  have hle : (s : ℝ) * u ≤ (s : ℝ) * v := mul_le_mul_of_nonneg_left huv (Nat.cast_nonneg s)
  have hden_u : 0 < 1 - (s : ℝ) * u := by linarith
  have hden_v : 0 < 1 - (s : ℝ) * v := by linarith
  rw [gamma_def, gamma_def, div_le_div_iff₀ hden_u hden_v]
  nlinarith [mul_nonneg (Nat.cast_nonneg s) _hu]

/-- `u ≤ gamma s u` whenever `1 ≤ s`, `0 ≤ u`, and `s * u < 1`. -/
theorem le_gamma_of_one_le {s : ℕ} (hs : 1 ≤ s) {u : ℝ} (hu : 0 ≤ u)
    (hsu : (s : ℝ) * u < 1) : u ≤ gamma s u := by
  have hden : 0 < 1 - (s : ℝ) * u := sub_pos.mpr hsu
  have hsR : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  rw [gamma_def, le_div_iff₀ hden]
  have h1 : u ≤ (s : ℝ) * u := le_mul_of_one_le_left hu hsR
  have h2 : u * (1 - (s : ℝ) * u) ≤ u := by
    have hnonneg : 0 ≤ (s : ℝ) * u * u := by positivity
    nlinarith
  exact h2.trans h1

/-- Higham's fundamental bound `(1 + u) ^ s - 1 ≤ gamma s u` for `0 ≤ u` and `s * u < 1`. -/
theorem one_add_pow_sub_one_le_gamma {s : ℕ} {u : ℝ} (hu : 0 ≤ u) (hsu : (s : ℝ) * u < 1) :
    (1 + u) ^ s - 1 ≤ gamma s u := by
  have hden : 0 < 1 - (s : ℝ) * u := sub_pos.mpr hsu
  have hgoal : (1 + u) ^ s ≤ 1 / (1 - (s : ℝ) * u) := by
    induction s with
    | zero => simp
    | succ k ih =>
      have hku : (k : ℝ) * u < 1 := by
        have hk : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
        nlinarith
      have hden_k : 0 < 1 - (k : ℝ) * u := sub_pos.mpr hku
      have hden_k1 : 0 < 1 - ((k + 1 : ℕ) : ℝ) * u := sub_pos.mpr hsu
      have hih := ih hku hden_k
      calc (1 + u) ^ (k + 1) = (1 + u) ^ k * (1 + u) := pow_succ (1 + u) k
        _ ≤ (1 / (1 - (k : ℝ) * u)) * (1 + u) :=
            mul_le_mul_of_nonneg_right hih (by linarith)
        _ = (1 + u) / (1 - (k : ℝ) * u) := by ring
        _ ≤ 1 / (1 - ((k + 1 : ℕ) : ℝ) * u) := by
            rw [div_le_div_iff₀ hden_k hden_k1]
            push_cast
            nlinarith [sq_nonneg u, Nat.cast_nonneg (α := ℝ) k]
  rw [gamma_def]
  have hsplit : (s : ℝ) * u / (1 - (s : ℝ) * u) = 1 / (1 - (s : ℝ) * u) - 1 := by
    field_simp [hden.ne']; ring
  linarith

/-- Higham's `γ_n` inner-product error bound for `flDot`: if `0 ≤ u`, `n * u < 1`, `|δ i| ≤ u`,
and `|η i| ≤ u`, then `|flDot x y δ η - ∑ i, x i * y i| ≤ gamma n u * ∑ i, |x i| * |y i|`. -/
theorem abs_flDot_sub_sum_le_gamma {n : ℕ} (x y δ η : Fin n → ℝ) {u : ℝ}
    (hu : 0 ≤ u) (hnu : (n : ℝ) * u < 1) (hδ : ∀ i, |δ i| ≤ u) (hη : ∀ i, |η i| ≤ u) :
    |flDot x y δ η - ∑ i : Fin n, x i * y i| ≤ gamma n u * ∑ i : Fin n, |x i| * |y i| := by
  rw [abs_sub_comm]
  refine le_trans (abs_dot_sub_flDot_le_mul x y δ η hu hδ hη) ?_
  exact mul_le_mul_of_nonneg_right (one_add_pow_sub_one_le_gamma hu hnu)
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _))

/-- Single-step absolute-plus-relative error bound for rounded addition
`fl (aHat + bHat)` under `|fl z - z| ≤ u * |z| + ω`. -/
theorem abs_fl_add_sub_le {fl : ℝ → ℝ} {u ω a b aHat bHat : ℝ}
    (hfl : |fl (aHat + bHat) - (aHat + bHat)| ≤ u * |aHat + bHat| + ω) :
    |fl (aHat + bHat) - (a + b)| ≤
      |aHat - a| + |bHat - b| + u * |aHat + bHat| + ω := by
  have hsplit : fl (aHat + bHat) - (a + b) =
      (fl (aHat + bHat) - (aHat + bHat)) + ((aHat - a) + (bHat - b)) := by ring
  rw [hsplit]
  have h1 := abs_add_le (fl (aHat + bHat) - (aHat + bHat)) ((aHat - a) + (bHat - b))
  have h2 := abs_add_le (aHat - a) (bHat - b)
  linarith

/-- Single-step absolute-plus-relative error bound for rounded subtraction
`fl (aHat - bHat)` under `|fl z - z| ≤ u * |z| + ω`. -/
theorem abs_fl_sub_sub_le {fl : ℝ → ℝ} {u ω a b aHat bHat : ℝ}
    (hfl : |fl (aHat - bHat) - (aHat - bHat)| ≤ u * |aHat - bHat| + ω) :
    |fl (aHat - bHat) - (a - b)| ≤
      |aHat - a| + |bHat - b| + u * |aHat - bHat| + ω := by
  have hsplit : fl (aHat - bHat) - (a - b) =
      (fl (aHat - bHat) - (aHat - bHat)) + ((aHat - a) - (bHat - b)) := by ring
  rw [hsplit]
  have h1 := abs_add_le (fl (aHat - bHat) - (aHat - bHat)) ((aHat - a) - (bHat - b))
  have h2 := abs_sub (aHat - a) (bHat - b)
  linarith

/-- Single-step absolute-plus-relative error bound for rounded multiplication
`fl (aHat * bHat)` under `|fl z - z| ≤ u * |z| + ω`. -/
theorem abs_fl_mul_sub_le {fl : ℝ → ℝ} {u ω a b aHat bHat : ℝ}
    (hfl : |fl (aHat * bHat) - aHat * bHat| ≤ u * |aHat * bHat| + ω) :
    |fl (aHat * bHat) - a * b| ≤
      |a| * |bHat - b| + |b| * |aHat - a| + |aHat - a| * |bHat - b| +
        u * |aHat * bHat| + ω := by
  have hsplit : fl (aHat * bHat) - a * b =
      (fl (aHat * bHat) - aHat * bHat) +
        (a * (bHat - b) + b * (aHat - a) + (aHat - a) * (bHat - b)) := by ring
  rw [hsplit]
  have h1 := abs_add_le (fl (aHat * bHat) - aHat * bHat)
    (a * (bHat - b) + b * (aHat - a) + (aHat - a) * (bHat - b))
  have h2 := abs_add_le (a * (bHat - b) + b * (aHat - a)) ((aHat - a) * (bHat - b))
  have h3 := abs_add_le (a * (bHat - b)) (b * (aHat - a))
  simp only [abs_mul] at h2 h3
  linarith

/-- Single-step absolute-plus-relative error bound for rounded division
`fl (aHat / bHat)` under `|fl z - z| ≤ u * |z| + ω` with nonzero `b` and `bHat`. -/
theorem abs_fl_div_sub_le {fl : ℝ → ℝ} {u ω a b aHat bHat : ℝ}
    (hb : b ≠ 0) (hbHat : bHat ≠ 0)
    (hfl : |fl (aHat / bHat) - aHat / bHat| ≤ u * |aHat / bHat| + ω) :
    |fl (aHat / bHat) - a / b| ≤
      |aHat - a| / |bHat| + |a| * |bHat - b| / (|b| * |bHat|) +
        u * |aHat / bHat| + ω := by
  have hsplit : fl (aHat / bHat) - a / b =
      (fl (aHat / bHat) - aHat / bHat) + ((aHat - a) / bHat - a * (bHat - b) / (b * bHat)) := by
    field_simp [hb, hbHat]; ring
  rw [hsplit]
  have h1 := abs_add_le (fl (aHat / bHat) - aHat / bHat)
    ((aHat - a) / bHat - a * (bHat - b) / (b * bHat))
  have h2 := abs_sub ((aHat - a) / bHat) (a * (bHat - b) / (b * bHat))
  simp only [abs_div, abs_mul] at h2
  linarith

end GammaAndAbsModel

/-! ### Left-to-right and permutation-ordered floating-point summation -/

section SumOps

/-- Left-to-right floating-point summation using a rounding map `fl : ℝ → ℝ`. -/
def flSumOp (fl : ℝ → ℝ) : {n : ℕ} → (Fin n → ℝ) → ℝ
  | 0, _ => 0
  | 1, x => x 0
  | _ + 2, x => fl (flSumOp fl (Fin.init x) + x (Fin.last _))

@[simp, grind =] theorem flSumOp_zero (fl : ℝ → ℝ) (x : Fin 0 → ℝ) : flSumOp fl x = 0 := by rfl

@[simp, grind =] theorem flSumOp_one (fl : ℝ → ℝ) (x : Fin 1 → ℝ) : flSumOp fl x = x 0 := by rfl

@[simp, grind =] theorem flSumOp_succ_succ (fl : ℝ → ℝ) {n : ℕ} (x : Fin (n + 2) → ℝ) :
    flSumOp fl x = fl (flSumOp fl (Fin.init x) + x (Fin.last _)) := by rfl

/-- Evaluation of `flSumOp` on `Fin 2`. -/
theorem flSumOp_fin_two (fl : ℝ → ℝ) (x : Fin 2 → ℝ) : flSumOp fl x = fl (x 0 + x 1) := by rfl

/-- Predicate stating that every intermediate unrounded addition of `flSumOp fl x` satisfies `P`. -/
def FlSumOpWithin (fl : ℝ → ℝ) (P : ℝ → Prop) : {n : ℕ} → (Fin n → ℝ) → Prop
  | 0, _ => True
  | 1, _ => True
  | _ + 2, x => FlSumOpWithin fl P (Fin.init x) ∧ P (flSumOp fl (Fin.init x) + x (Fin.last _))

@[simp, grind =] theorem flSumOpWithin_zero (fl : ℝ → ℝ) (P : ℝ → Prop) (x : Fin 0 → ℝ) :
    FlSumOpWithin fl P x ↔ True := Iff.rfl

@[simp, grind =] theorem flSumOpWithin_one (fl : ℝ → ℝ) (P : ℝ → Prop) (x : Fin 1 → ℝ) :
    FlSumOpWithin fl P x ↔ True := Iff.rfl

@[simp, grind =] theorem flSumOpWithin_succ_succ (fl : ℝ → ℝ) (P : ℝ → Prop) {n : ℕ}
    (x : Fin (n + 2) → ℝ) :
    FlSumOpWithin fl P x ↔
      FlSumOpWithin fl P (Fin.init x) ∧ P (flSumOp fl (Fin.init x) + x (Fin.last _)) := Iff.rfl

/-- If `P` holds everywhere, `FlSumOpWithin fl P x` holds automatically. -/
theorem flSumOpWithin_of_forall {fl : ℝ → ℝ} {P : ℝ → Prop} (hP : ∀ z, P z) :
    ∀ {n : ℕ} (x : Fin n → ℝ), FlSumOpWithin fl P x
  | 0, _ => trivial
  | 1, _ => trivial
  | _ + 2, x => ⟨flSumOpWithin_of_forall hP (Fin.init x), hP _⟩

/-- Dyadic scaling equivariance of `flSumOp` under a scaling-preserving predicate `P`. -/
theorem flSumOp_two_zpow_smul {fl : ℝ → ℝ} {P : ℝ → Prop} {t : ℤ}
    (hscale : ∀ z, P z → P ((2 : ℝ) ^ t * z) → fl ((2 : ℝ) ^ t * z) = (2 : ℝ) ^ t * fl z) :
    ∀ {n : ℕ} {x : Fin n → ℝ}, FlSumOpWithin fl P x →
      FlSumOpWithin fl P ((2 : ℝ) ^ t • x) →
      flSumOp fl ((2 : ℝ) ^ t • x) = (2 : ℝ) ^ t * flSumOp fl x
  | 0, _, _, _ => by simp
  | 1, x, _, _ => by simp
  | _ + 2, x, hx, hxt => by
    have hinit_smul : Fin.init ((2 : ℝ) ^ t • x) = (2 : ℝ) ^ t • Fin.init x := by
      ext i; rfl
    rw [flSumOpWithin_succ_succ] at hx hxt
    rw [flSumOp_succ_succ, flSumOp_succ_succ, hinit_smul]
    rw [hinit_smul] at hxt
    have hrec := flSumOp_two_zpow_smul hscale hx.1 hxt.1
    rw [hrec]
    have hlast : ((2 : ℝ) ^ t • x) (Fin.last _) = (2 : ℝ) ^ t * x (Fin.last _) := rfl
    rw [hlast, ← mul_add]
    have harg : P ((2 : ℝ) ^ t * (flSumOp fl (Fin.init x) + x (Fin.last _))) := by
      simpa [hrec, hlast, mul_add] using hxt.2
    exact hscale _ hx.2 harg

/-- Existence of perturbation vector `η` realizing `flSumOp fl x = flSum x η` when every
intermediate addition satisfies `IsFloatRound u`. -/
theorem exists_flSum_eq_flSumOp {fl : ℝ → ℝ} {u : ℝ} (hu : 0 ≤ u) :
    ∀ {n : ℕ} {x : Fin n → ℝ}, FlSumOpWithin fl (fun z ↦ IsFloatRound u z (fl z)) x →
      ∃ η : Fin n → ℝ, (∀ i, |η i| ≤ u) ∧ flSumOp fl x = flSum x η
  | 0, _, _ => ⟨fun i ↦ i.elim0, fun i ↦ i.elim0, by simp [flSum_zero]⟩
  | 1, _, _ => ⟨0, fun _ ↦ by simpa using hu, by simp [flSum_one]⟩
  | _ + 2, x, hx => by
    rw [flSumOpWithin_succ_succ] at hx
    obtain ⟨η0, hη0, heq0⟩ := exists_flSum_eq_flSumOp hu hx.1
    obtain ⟨δ, hδ, hfl⟩ := (isFloatRound_iff _ _ _).mp hx.2
    refine ⟨Fin.snoc (α := fun _ ↦ ℝ) η0 δ, fun i ↦ ?_, ?_⟩
    · refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simpa using hδ
      · simpa using hη0 j
    · rw [flSumOp_succ_succ, flSum_succ_succ, hfl, heq0]
      have hinit : Fin.init (Fin.snoc (α := fun _ ↦ ℝ) η0 δ) = η0 := by
        ext j; simp [Fin.init, Fin.snoc, j.isLt]
      rw [hinit, Fin.snoc_last]

/-- Forward error bound for `flSumOp` when every intermediate addition satisfies
`IsFloatRound u`. -/
theorem abs_flSumOp_sub_sum_le {fl : ℝ → ℝ} {u : ℝ} (hu : 0 ≤ u) {n : ℕ} {x : Fin n → ℝ}
    (hx : FlSumOpWithin fl (fun z ↦ IsFloatRound u z (fl z)) x) :
    |flSumOp fl x - ∑ i : Fin n, x i| ≤ ((1 + u) ^ (n - 1) - 1) * ∑ i : Fin n, |x i| := by
  obtain ⟨η, hη, heq⟩ := exists_flSum_eq_flSumOp hu hx
  rw [heq, abs_sub_comm]
  exact abs_sum_sub_flSum_le_mul x η hu hη

/-- Permutation-ordered floating-point summation: accumulates `x` in order `σ 0, σ 1, ...`. -/
def flSumPermOp (fl : ℝ → ℝ) {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ) : ℝ :=
  flSumOp fl (x ∘ σ)

/-- Definitional expansion of `flSumPermOp`. -/
theorem flSumPermOp_def (fl : ℝ → ℝ) {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ) :
    flSumPermOp fl σ x = flSumOp fl (x ∘ σ) := by rfl

@[simp, grind =] theorem flSumPermOp_refl (fl : ℝ → ℝ) {n : ℕ} (x : Fin n → ℝ) :
    flSumPermOp fl (Equiv.refl (Fin n)) x = flSumOp fl x := by rfl

end SumOps

end Papers.arxiv_2609_08066
