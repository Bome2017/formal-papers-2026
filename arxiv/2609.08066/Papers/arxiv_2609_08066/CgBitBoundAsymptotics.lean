module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mohit Sinha, "Finite-Precision Symmetric Krylov Methods: Exact Rounding Examples, Block Paige
Identities, and a Variable-Block Lanczos Model", arXiv:2609.08066,
https://arxiv.org/abs/2609.08066. Original paper copyright (c) 2026 Mohit Sinha, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2609_08066.CgBitBoundProof

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sufficient Significand Precision, Condition-Number Asymptotics, and `2 × 2` Witness

This module formalizes Corollary `\label{cor:cg-bit-count}` of `arXiv:2609.08066`: the explicit
sufficient significand precision `cgSufficientPrecision` (`\label{eq:cg-p-bound}`), its sufficiency
under unbounded-range binary round-to-nearest ties-to-even (`rnBinade p`), the explicit
$O(n^3 \log(2 + n \kappa_2(A) / \varepsilon))$ bit bound for `x0 = 0`, and a non-identity `2 × 2`
SPD non-vacuity witness under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2609.08066».cgSufficientPrecision`,
  `Papers.«arxiv-2609.08066».two_le_cgSufficientPrecision`,
  `Papers.«arxiv-2609.08066».cg_smallness_of_cgSufficientPrecision_le`.
- `Papers.«arxiv-2609.08066».cg_bit_count_backward_error`,
  `Papers.«arxiv-2609.08066».cgSufficientPrecision_zero_init_order`,
  `Papers.«arxiv-2609.08066».cg_bit_bound_fin_two_witness`.

## Source correspondence

- `main.tex` (`arXiv:2609.08066`), Section 5.2
  (`\label{cor:cg-bit-count}`, `\label{eq:cg-p-bound}`):
  `cgSufficientPrecision`, `cg_bit_count_backward_error`, `cgSufficientPrecision_zero_init_order`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2609_08066

open FloatingPoint
open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator

/-! ### Sufficient significand precision `p_suff` and smallness corollary -/

section SufficientPrecision

/-- Sufficient significand precision `p_suff` (`\label{eq:cg-p-bound}`):
`⌈max (log₂(2 / δ) + N * log₂(C)) (log₂(1024 * (V + 1)^2 * C_s^N_s / ε0^2))⌉₊`. -/
noncomputable def cgSufficientPrecision (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (b x0 : Fin n → ℝ) (ε : ℝ) : ℕ :=
  Nat.ceil (max
    (Real.logb 2 (2 / cgParamDelta n A ε) +
      (cgOpCount n : ℝ) * Real.logb 2 (cgParamC A b x0 ε))
    (Real.logb 2 (1024 * (cgSelectorV A b x0 + 1) ^ 2 *
      cgSelectorCs A b x0 ^ cgSelectorOpCount n / cgDyadicTol ε ^ 2)))

theorem cgSufficientPrecision_def (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (b x0 : Fin n → ℝ) (ε : ℝ) :
    cgSufficientPrecision n A b x0 ε =
      Nat.ceil (max
        (Real.logb 2 (2 / cgParamDelta n A ε) +
          (cgOpCount n : ℝ) * Real.logb 2 (cgParamC A b x0 ε))
        (Real.logb 2 (1024 * (cgSelectorV A b x0 + 1) ^ 2 *
          cgSelectorCs A b x0 ^ cgSelectorOpCount n / cgDyadicTol ε ^ 2))) := by rfl

private lemma cgParamDelta_pos_and_le_one {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {b : Fin n → ℝ} (hb : b ≠ 0) {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 1) :
    0 < cgParamDelta n A ε ∧ cgParamDelta n A ε ≤ 1 := by
  have hn : 1 ≤ n := one_le_n_of_ne_zero hb
  have hd_pos := (cgParamD_pos_and_le_one hA hb hε_pos hε_le).1
  have hε0_pos := cgDyadicTol_pos ε
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  rw [cgParamDelta_def]
  exact ⟨lt_min zero_lt_one (lt_min (by positivity) (by positivity)), min_le_left _ _⟩

private lemma two_le_cgParamC {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {b : Fin n → ℝ} (x0 : Fin n → ℝ) (hb : b ≠ 0) {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 1) :
    2 ≤ cgParamC A b x0 ε :=
  (cgParamC_coeffs hA x0 hb hε_pos hε_le le_rfl le_rfl).1

private lemma one_le_cgOpCount {n : ℕ} (hn : 1 ≤ n) : 1 ≤ cgOpCount n := by
  rw [cgOpCount_def]
  exact Nat.le_sub_of_add_le (by nlinarith)

/-- Lower bound `2 ≤ cgSufficientPrecision n A b x0 ε`. -/
theorem two_le_cgSufficientPrecision {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {b : Fin n → ℝ} (x0 : Fin n → ℝ) (hb : b ≠ 0) {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 1) :
    2 ≤ cgSufficientPrecision n A b x0 ε := by
  have hn : 1 ≤ n := one_le_n_of_ne_zero hb
  obtain ⟨hδ_pos, hδ_le⟩ := cgParamDelta_pos_and_le_one hA hb hε_pos hε_le
  have hC2 : 2 ≤ cgParamC A b x0 ε := two_le_cgParamC hA x0 hb hε_pos hε_le
  have hN1 : (1 : ℝ) ≤ (cgOpCount n : ℝ) := by exact_mod_cast one_le_cgOpCount hn
  have h12 : (1 : ℝ) < 2 := by norm_num
  have hlog_δ : 1 ≤ Real.logb 2 (2 / cgParamDelta n A ε) := by
    have h2 : 2 ≤ 2 / cgParamDelta n A ε := by
      rw [le_div_iff₀ hδ_pos]; linarith
    simpa [Real.logb_self_eq_one h12] using Real.logb_le_logb_of_le h12 (by norm_num) h2
  have hlog_C : 1 ≤ Real.logb 2 (cgParamC A b x0 ε) := by
    simpa [Real.logb_self_eq_one h12] using Real.logb_le_logb_of_le h12 (by norm_num) hC2
  have hterm1 : 2 ≤ Real.logb 2 (2 / cgParamDelta n A ε) +
      (cgOpCount n : ℝ) * Real.logb 2 (cgParamC A b x0 ε) := by
    have hmul : 1 ≤ (cgOpCount n : ℝ) * Real.logb 2 (cgParamC A b x0 ε) := by nlinarith
    linarith
  have hceil : (2 : ℝ) ≤ (cgSufficientPrecision n A b x0 ε : ℝ) := by
    rw [cgSufficientPrecision_def]
    exact (hterm1.trans (le_max_left _ _)).trans (Nat.le_ceil _)
  exact_mod_cast hceil

/-- When `cgSufficientPrecision n A b x0 ε ≤ p`, both smallness bounds `\eqref{eq:cg-smallness}`
hold for `u = unitRoundoff p` and `ω = 0`. -/
theorem cg_smallness_of_cgSufficientPrecision_le {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) {b : Fin n → ℝ} (x0 : Fin n → ℝ) (hb : b ≠ 0) {ε : ℝ}
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1) {p : ℕ} (hp : cgSufficientPrecision n A b x0 ε ≤ p) :
    2 * (unitRoundoff p + 0) * cgParamC A b x0 ε ^ cgOpCount n ≤ cgParamDelta n A ε ∧
    cgSelectorError n A b x0 (unitRoundoff p) 0 ≤ cgDyadicTol ε ^ 2 / 256 := by
  set δ := cgParamDelta n A ε
  set C := cgParamC A b x0 ε
  set N := cgOpCount n
  set V := cgSelectorV A b x0
  set Cs := cgSelectorCs A b x0
  set Ns := cgSelectorOpCount n
  set ε0 := cgDyadicTol ε
  obtain ⟨hδ_pos, -⟩ := cgParamDelta_pos_and_le_one hA hb hε_pos hε_le
  have hC2 : 2 ≤ C := two_le_cgParamC hA x0 hb hε_pos hε_le
  have hC_pos : 0 < C := by linarith
  have hε0_pos := cgDyadicTol_pos ε
  obtain ⟨hV2, hCs2, -, -, -, -, -⟩ := cgSelectorCs_coeffs hA x0 hb (ε := ε) le_rfl le_rfl
  have hp_le : max (Real.logb 2 (2 / δ) + (N : ℝ) * Real.logb 2 C)
      (Real.logb 2 (1024 * (V + 1) ^ 2 * Cs ^ Ns / ε0 ^ 2)) ≤ (p : ℝ) := by
    rw [cgSufficientPrecision_def] at hp
    exact Nat.ceil_le.mp hp
  have h12 : (1 : ℝ) < 2 := by norm_num
  have h2p_pos : (0 : ℝ) < (2 : ℝ) ^ p := by positivity
  have hu_eq : unitRoundoff p = ((2 : ℝ) ^ p)⁻¹ := by
    rw [unitRoundoff_def, zpow_neg, zpow_natCast]
  have hu_mul : (2 : ℝ) ^ p * unitRoundoff p = 1 := by
    rw [hu_eq, mul_inv_cancel₀ h2p_pos.ne']
  have hsmall1 : 2 * (unitRoundoff p + 0) * C ^ N ≤ δ := by
    have hlog1 : Real.logb 2 ((2 / δ) * C ^ N) ≤ (p : ℝ) := by
      have harg1 : (2 / δ) ≠ 0 := (div_pos (by norm_num) hδ_pos).ne'
      have harg2 : C ^ N ≠ 0 := (pow_pos hC_pos N).ne'
      rw [Real.logb_mul harg1 harg2, Real.logb_pow]
      exact (le_max_left _ _).trans hp_le
    have hpow1 : (2 / δ) * C ^ N ≤ (2 : ℝ) ^ p := by
      have h := (Real.logb_le_iff_le_rpow h12 (mul_pos (div_pos (by norm_num) hδ_pos)
        (pow_pos hC_pos N))).mp hlog1
      rwa [Real.rpow_natCast] at h
    have hmul : ((2 / δ) * C ^ N) * (unitRoundoff p * δ) ≤ (2 : ℝ) ^ p * (unitRoundoff p * δ) :=
      mul_le_mul_of_nonneg_right hpow1 (mul_nonneg (unitRoundoff_pos p).le hδ_pos.le)
    have hid1 : ((2 / δ) * C ^ N) * (unitRoundoff p * δ) = 2 * (unitRoundoff p + 0) * C ^ N := by
      rw [add_zero]; dsimp only [δ]; field_simp [hδ_pos.ne']
    have hid2 : (2 : ℝ) ^ p * (unitRoundoff p * δ) = δ := by
      rw [← mul_assoc, hu_mul, one_mul]
    linarith
  have hsmall2 : cgSelectorError n A b x0 (unitRoundoff p) 0 ≤ ε0 ^ 2 / 256 := by
    have hnum_pos : 0 < 1024 * (V + 1) ^ 2 * Cs ^ Ns / ε0 ^ 2 := by positivity
    have hlog2 : Real.logb 2 (1024 * (V + 1) ^ 2 * Cs ^ Ns / ε0 ^ 2) ≤ (p : ℝ) :=
      (le_max_right _ _).trans hp_le
    have hpow2 : 1024 * (V + 1) ^ 2 * Cs ^ Ns / ε0 ^ 2 ≤ (2 : ℝ) ^ p := by
      have h := (Real.logb_le_iff_le_rpow h12 hnum_pos).mp hlog2
      rwa [Real.rpow_natCast] at h
    have hmul : (1024 * (V + 1) ^ 2 * Cs ^ Ns / ε0 ^ 2) * (unitRoundoff p * (ε0 ^ 2 / 256)) ≤
        (2 : ℝ) ^ p * (unitRoundoff p * (ε0 ^ 2 / 256)) :=
      mul_le_mul_of_nonneg_right hpow2 (mul_nonneg (unitRoundoff_pos p).le (by positivity))
    have hid1 : (1024 * (V + 1) ^ 2 * Cs ^ Ns / ε0 ^ 2) * (unitRoundoff p * (ε0 ^ 2 / 256)) =
        cgSelectorError n A b x0 (unitRoundoff p) 0 := by
      rw [cgSelectorError_def, cgSelectorRho_def]
      dsimp only [V, Cs, Ns, ε0]
      field_simp [hε0_pos.ne']
      ring
    have hid2 : (2 : ℝ) ^ p * (unitRoundoff p * (ε0 ^ 2 / 256)) = ε0 ^ 2 / 256 := by
      rw [← mul_assoc, hu_mul, one_mul]
    linarith
  exact ⟨hsmall1, hsmall2⟩

/-- **Significand precision corollary** (`\label{cor:cg-bit-count}`): for unbounded-range binary
round-to-nearest ties-to-even (`rnBinade p`) with precision-`p` stored inputs and
`cgSufficientPrecision n A b x0 ε ≤ p`, Algorithm 2 encounters only positive denominators, returns a
nonzero iterate `xHat` within `n` steps, and satisfies
`relBackwardError ≤ matrixOnlyBackwardError ≤ cgDyadicTol ε ≤ ε`. -/
theorem cg_bit_count_backward_error {p n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {b x0 : Fin n → ℝ} (hb : b ≠ 0) (hA_lo : 1 / 2 ≤ ‖A‖) (hA_hi : ‖A‖ ≤ 1)
    (hb_lo : 1 / 2 ≤ ‖(WithLp.toLp 2 b : EuclideanSpace ℝ (Fin n))‖)
    (hb_hi : ‖(WithLp.toLp 2 b : EuclideanSpace ℝ (Fin n))‖ ≤ 1)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 1)
    (hA_fp : ∀ i j, IsBinaryFloat p (A i j))
    (hb_fp : ∀ i, IsBinaryFloat p (b i))
    (hx0_fp : ∀ i, IsBinaryFloat p (x0 i))
    (hp_suff : cgSufficientPrecision n A b x0 ε ≤ p) :
    ∃ iStar ≤ n, ∃ xHat : Fin n → ℝ,
      testedCgRun (rnBinade p) A b x0 (cgDyadicTol ε) n = .returned iStar xHat ∧
      (∀ i < iStar,
        let s := hscgIterRawFrom (rnBinade p) (Equiv.refl (Fin n)) A x0
          (hscgInitRes (rnBinade p) (Equiv.refl (Fin n)) A b x0)
          (hscgInitRes (rnBinade p) (Equiv.refl (Fin n)) A b x0) i
        0 < flDotOp (rnBinade p) s.2.1 s.2.1 ∧
        0 < flDotOp (rnBinade p) (flMulVecOp (rnBinade p) A s.2.2) s.2.2) ∧
      xHat ≠ 0 ∧
      relBackwardError A (WithLp.toLp 2 b) (WithLp.toLp 2 xHat) ≤
        matrixOnlyBackwardError A (WithLp.toLp 2 b) (WithLp.toLp 2 xHat) ∧
      matrixOnlyBackwardError A (WithLp.toLp 2 b) (WithLp.toLp 2 xHat) ≤ cgDyadicTol ε ∧
      cgDyadicTol ε ≤ ε := by
  have hp2 : 2 ≤ p := (two_le_cgSufficientPrecision hA x0 hb hε_pos hε_le).trans hp_suff
  have hRange : CgRangeAssumption (rnBinade p) (unitRoundoff p) 0 A b x0 ε :=
    cgRangeAssumption_rnBinade (by omega) ε hA_fp hb_fp hx0_fp
  obtain ⟨hSmall1, hSmall2⟩ :=
    cg_smallness_of_cgSufficientPrecision_le hA x0 hb hε_pos hε_le hp_suff
  exact cg_sufficient_precision_backward_error hA hb hA_lo hA_hi hb_lo hb_hi hε_pos hε_le
    (unitRoundoff_pos p).le le_rfl hRange hSmall1 hSmall2

end SufficientPrecision

/-! ### Condition-number complexity bound for `x0 = 0` and `2 × 2` witness -/

section ZeroInitAsymptoticsAndWitness

private lemma half_le_real_log_two : 1 / 2 ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
  rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv] at h
  linarith

private lemma logb_two_le_two_mul_log {x : ℝ} (hx : 1 ≤ x) : Real.logb 2 x ≤ 2 * Real.log x := by
  have hlog2 : 1 / 2 ≤ Real.log 2 := half_le_real_log_two
  have hlogx : 0 ≤ Real.log x := Real.log_nonneg hx
  rw [Real.logb, div_eq_mul_inv]
  have hinv : (Real.log 2)⁻¹ ≤ 2 := by
    rw [inv_le_iff_one_le_mul₀ (by linarith)]; linarith
  calc Real.log x * (Real.log 2)⁻¹ ≤ Real.log x * 2 := mul_le_mul_of_nonneg_left hinv hlogx
    _ = 2 * Real.log x := by ring

/-- Explicit `O(n^3 log(2 + n κ_2(A) / ε))` sufficient-precision bound for `x0 = 0`
(`\label{cor:cg-bit-count}`, `main.tex:1747-1751`). -/
theorem cgSufficientPrecision_zero_init_order {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) {b : Fin n → ℝ} (hb : b ≠ 0) {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 1) :
    (cgSufficientPrecision n A b 0 ε : ℝ) ≤
      1560 * (n : ℝ) ^ 3 * Real.log (2 + (n : ℝ) * Matrix.l2CondNumber A / ε) := by
  set κ := Matrix.l2CondNumber A
  set W := 2 + (n : ℝ) * κ / ε
  set δ := cgParamDelta n A ε
  set C := cgParamC A b 0 ε
  set N := cgOpCount n
  set V := cgSelectorV A b 0
  set Cs := cgSelectorCs A b 0
  set Ns := cgSelectorOpCount n
  set ε0 := cgDyadicTol ε
  have hn_nat : 1 ≤ n := one_le_n_of_ne_zero hb
  have hn_ge : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_nat
  have hNonempty : Nonempty (Fin n) := ⟨⟨0, hn_nat⟩⟩
  have hκ_ge : 1 ≤ κ := Matrix.one_le_l2CondNumber hA.isUnit
  have hε_inv : 1 ≤ 1 / ε := (one_le_div hε_pos).mpr hε_le
  have hW_ge3 : 3 ≤ W := by
    have hprod0 : 1 ≤ (n : ℝ) * κ := by nlinarith only [hn_ge, hκ_ge]
    have hprod : 1 ≤ (n : ℝ) * κ * (1 / ε) := by nlinarith only [hprod0, hε_inv]
    have heq : (n : ℝ) * κ * (1 / ε) = (n : ℝ) * κ / ε := by ring
    linarith
  have hW_pos : 0 < W := by linarith
  have h1W : 1 ≤ W := by linarith
  have hW_sq : W ≤ W ^ 2 := by nlinarith only [h1W]
  have h1_W2 : 1 ≤ W ^ 2 := by nlinarith only [h1W]
  have hn_le_W : (n : ℝ) ≤ W := by
    have h1 : (n : ℝ) * 1 ≤ (n : ℝ) * (κ / ε) :=
      mul_le_mul_of_nonneg_left ((one_le_div hε_pos).mpr (by linarith)) (by linarith)
    linarith [show (n : ℝ) * (κ / ε) = (n : ℝ) * κ / ε by ring]
  have hκ_le_W : κ ≤ W := by
    have h1 : κ * 1 ≤ κ * ((n : ℝ) / ε) :=
      mul_le_mul_of_nonneg_left ((one_le_div hε_pos).mpr (by linarith)) (by linarith)
    linarith [show κ * ((n : ℝ) / ε) = (n : ℝ) * κ / ε by ring]
  have hinv_le_W : 1 / ε ≤ W := by
    have h1 : (1 / ε) * 1 ≤ (1 / ε) * ((n : ℝ) * κ) :=
      mul_le_mul_of_nonneg_left (by nlinarith only [hn_ge, hκ_ge]) (by linarith)
    linarith [show (1 / ε) * ((n : ℝ) * κ) = (n : ℝ) * κ / ε by ring]
  have hκε_le_W : κ / ε ≤ W := by
    have h1 : (κ / ε) * 1 ≤ (κ / ε) * (n : ℝ) :=
      mul_le_mul_of_nonneg_left hn_ge (div_nonneg (by linarith) hε_pos.le)
    linarith [show (κ / ε) * (n : ℝ) = (n : ℝ) * κ / ε by ring]
  have hnε_le_W : (n : ℝ) / ε ≤ W := by
    have h1 : ((n : ℝ) / ε) * 1 ≤ ((n : ℝ) / ε) * κ :=
      mul_le_mul_of_nonneg_left hκ_ge (div_nonneg (by linarith) hε_pos.le)
    linarith [show ((n : ℝ) / ε) * κ = (n : ℝ) * κ / ε by ring]
  have hlogW_lo : 1 / 2 ≤ Real.log W := by
    have h2W : (2 : ℝ) ≤ W := by linarith
    exact half_le_real_log_two.trans (Real.log_le_log (by norm_num) h2W)
  have hlogW_pos : 0 < Real.log W := by linarith
  have hlogbW_le : Real.logb 2 W ≤ 2 * Real.log W := logb_two_le_two_mul_log h1W
  have hε0_lo : ε / 2 < ε0 := (cgDyadicTol_bounds hε_pos).1
  have hε0_pos := cgDyadicTol_pos ε
  have hχ : cgChi A b 0 = 1 := cgChi_zero_right A hb
  have hd_pos := (cgParamD_pos_and_le_one hA hb hε_pos hε_le).1
  have hd_inv_le : (cgParamD A ε)⁻¹ ≤ 800 * W ^ 2 := by
    rw [cgParamD_def, inv_div]
    have hε0_sq : ε ^ 2 / 4 ≤ ε0 ^ 2 := by nlinarith only [hε0_lo, hε_pos]
    calc 200 * κ / ε0 ^ 2 ≤ 200 * κ / (ε ^ 2 / 4) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hε0_sq
      _ = 800 * (κ / ε) * (1 / ε) := by ring
      _ ≤ 800 * W * W := by gcongr
      _ = 800 * W ^ 2 := by ring
  have hU_le : cgParamU A b 0 ε ≤ 812 * W ^ 2 := by
    rw [cgParamU_def, cgParamP_def, cgParamG_def, hχ]
    have h1 : 2 ≤ W ^ 2 := by nlinarith only [hW_ge3]
    have hκ2 : κ ^ 2 ≤ W ^ 2 := by nlinarith only [hκ_le_W, hκ_ge]
    have hκW2 : κ ≤ W ^ 2 := hκ_le_W.trans hW_sq
    linarith [show 2 + (cgParamD A ε)⁻¹ + κ * 1 ^ 2 + 2 * κ * (1 + 1) + (κ * 1) ^ 2 +
      (2 * κ + κ + 2) * (κ * 1) = 2 + (cgParamD A ε)⁻¹ + 7 * κ + 4 * κ ^ 2 by ring]
  have hC_pos : 0 < C := by linarith [two_le_cgParamC hA 0 hb hε_pos hε_le]
  have hC_le : C ≤ (2 : ℝ) ^ 43 * W ^ 8 := by
    rw [show C = cgParamC A b 0 ε from rfl, cgParamC_def, div_eq_mul_inv, ← inv_pow]
    have hU0 : 0 ≤ cgParamU A b 0 ε := by linarith [two_le_cgParamU hA 0 hb hε_pos hε_le]
    have hU_bin : cgParamU A b 0 ε ≤ (2 : ℝ) ^ 10 * W ^ 2 :=
      hU_le.trans (by nlinarith only [h1_W2])
    have hd_bin : (cgParamD A ε)⁻¹ ≤ (2 : ℝ) ^ 10 * W ^ 2 :=
      hd_inv_le.trans (by nlinarith only [h1_W2])
    calc 8 * cgParamU A b 0 ε ^ 2 * ((cgParamD A ε)⁻¹) ^ 2
        ≤ 8 * ((2 : ℝ) ^ 10 * W ^ 2) ^ 2 * ((2 : ℝ) ^ 10 * W ^ 2) ^ 2 := by gcongr
      _ = (2 : ℝ) ^ 43 * W ^ 8 := by ring
  have h12 : (1 : ℝ) < 2 := by norm_num
  have hlogC_le : Real.logb 2 C ≤ 102 * Real.log W := by
    calc Real.logb 2 C ≤ Real.logb 2 ((2 : ℝ) ^ 43 * W ^ 8) :=
          Real.logb_le_logb_of_le h12 hC_pos hC_le
      _ = Real.logb 2 ((2 : ℝ) ^ 43) + Real.logb 2 (W ^ 8) :=
          Real.logb_mul (by positivity) (by positivity)
      _ = 43 + 8 * Real.logb 2 W := by
          rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one h12, mul_one]; norm_num
      _ ≤ 43 + 8 * (2 * Real.log W) := by linarith
      _ ≤ 86 * Real.log W + 16 * Real.log W := by linarith
      _ = 102 * Real.log W := by ring
  obtain ⟨hδ_pos, -⟩ := cgParamDelta_pos_and_le_one hA hb hε_pos hε_le
  have hδ_floor : (1600 * W ^ 2)⁻¹ ≤ δ := by
    rw [show δ = cgParamDelta n A ε from rfl, cgParamDelta_def]
    refine le_min ?_ (le_min ?_ ?_)
    · rw [inv_le_one₀ (by positivity)]; nlinarith only [h1_W2]
    · rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2), ← inv_inv (cgParamD A ε)]
      have heq_inv : (1600 * W ^ 2)⁻¹ * 2 = (800 * W ^ 2)⁻¹ := by
        field_simp [hW_pos.ne']; ring
      rw [heq_inv]
      exact (inv_le_inv₀ (by positivity) (inv_pos.mpr hd_pos)).mpr hd_inv_le
    · have hsq_le : Real.sqrt n ≤ (n : ℝ) :=
        Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith only [hn_ge]⟩
      have hden_pos : 0 < 20 * Real.sqrt n := by positivity
      have hn_ne : (n : ℝ) ≠ 0 := by linarith
      calc (1600 * W ^ 2)⁻¹ ≤ (40 * W)⁻¹ := by
            rw [inv_le_inv₀ (by positivity) (by positivity)]
            nlinarith only [hW_sq, h1W]
        _ ≤ (40 * ((n : ℝ) / ε))⁻¹ := by
            rw [inv_le_inv₀ (by positivity) (by positivity)]
            nlinarith only [hnε_le_W]
        _ = (ε / 2) / (20 * (n : ℝ)) := by
            field_simp [hε_pos.ne', hn_ne]; ring
        _ ≤ ε0 / (20 * (n : ℝ)) :=
            div_le_div_of_nonneg_right hε0_lo.le (by positivity)
        _ ≤ ε0 / (20 * Real.sqrt n) :=
            div_le_div_of_nonneg_left hε0_pos.le hden_pos (by linarith [hsq_le])
  have h2δ_le : 2 / δ ≤ (2 : ℝ) ^ 12 * W ^ 2 := by
    calc 2 / δ ≤ 2 / (1600 * W ^ 2)⁻¹ :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) hδ_floor
      _ = 3200 * W ^ 2 := by rw [div_inv_eq_mul]; ring
      _ ≤ (2 : ℝ) ^ 12 * W ^ 2 := by nlinarith only [h1_W2]
  have hlogδ_le : Real.logb 2 (2 / δ) ≤ 28 * Real.log W := by
    calc Real.logb 2 (2 / δ) ≤ Real.logb 2 ((2 : ℝ) ^ 12 * W ^ 2) :=
          Real.logb_le_logb_of_le h12 (div_pos (by norm_num) hδ_pos) h2δ_le
      _ = 12 + 2 * Real.logb 2 W := by
          rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_pow,
            Real.logb_self_eq_one h12, mul_one]; norm_num
      _ ≤ 12 + 2 * (2 * Real.log W) := by linarith
      _ ≤ 24 * Real.log W + 4 * Real.log W := by linarith
      _ = 28 * Real.log W := by ring
  have hn3 : 1 ≤ (n : ℝ) ^ 3 := one_le_pow₀ hn_ge
  have hN_le : (N : ℝ) ≤ 15 * (n : ℝ) ^ 3 := by
    have hnat : N ≤ 2 * n ^ 3 + 13 * n ^ 2 := by
      rw [show N = cgOpCount n from rfl, cgOpCount_def]; exact Nat.sub_le _ _
    have hreal : (N : ℝ) ≤ 2 * (n : ℝ) ^ 3 + 13 * (n : ℝ) ^ 2 := by exact_mod_cast hnat
    nlinarith only [hreal, hn_ge]
  have hterm1 : Real.logb 2 (2 / δ) + (N : ℝ) * Real.logb 2 C ≤
      1558 * (n : ℝ) ^ 3 * Real.log W := by
    have hlogC_nn : 0 ≤ Real.logb 2 C :=
      Real.logb_nonneg h12 (by linarith [two_le_cgParamC hA 0 hb hε_pos hε_le])
    have hmul : (N : ℝ) * Real.logb 2 C ≤ (15 * (n : ℝ) ^ 3) * (102 * Real.log W) :=
      mul_le_mul hN_le hlogC_le hlogC_nn (by positivity)
    have hlead : 28 * Real.log W ≤ 28 * (n : ℝ) ^ 3 * Real.log W := by
      nlinarith only [hn3, hlogW_pos]
    linarith
  have hX_le : cgSelectorX A b 0 ≤ 5 * W := by
    rw [cgSelectorX_def, hχ]; linarith
  have hV_le : V + 1 ≤ (2 : ℝ) ^ 8 * W ^ 2 := by
    rw [show V = cgSelectorV A b 0 from rfl, cgSelectorV_def]
    have hX_nn : 0 ≤ cgSelectorX A b 0 := by rw [cgSelectorX_def, hχ]; positivity
    have h2X : 2 + cgSelectorX A b 0 ≤ 7 * W := by linarith
    have hsq : (2 + cgSelectorX A b 0) ^ 2 ≤ (7 * W) ^ 2 :=
      pow_le_pow_left₀ (by linarith) h2X 2
    have h1 : 4 * (2 + cgSelectorX A b 0) ^ 2 ≤ 196 * W ^ 2 :=
      (mul_le_mul_of_nonneg_left hsq (by norm_num)).trans_eq (by ring)
    nlinarith only [h1, h1_W2]
  have hV_pos : 0 < V := by
    linarith [(cgSelectorCs_coeffs hA 0 hb (ε := ε) le_rfl le_rfl).1]
  have hCs_pos : 0 < Cs := by
    linarith [(cgSelectorCs_coeffs hA 0 hb (ε := ε) le_rfl le_rfl).2.1]
  have hCs_le : Cs ≤ (2 : ℝ) ^ 19 * W ^ 4 := by
    rw [show Cs = cgSelectorCs A b 0 from rfl, cgSelectorCs_def]
    have hV_le' : V ≤ (2 : ℝ) ^ 8 * W ^ 2 := by linarith
    calc 8 * V ^ 2 ≤ 8 * ((2 : ℝ) ^ 8 * W ^ 2) ^ 2 := by gcongr
      _ = (2 : ℝ) ^ 19 * W ^ 4 := by ring
  have hpref_le : 1024 * (V + 1) ^ 2 / ε0 ^ 2 ≤ (2 : ℝ) ^ 28 * W ^ 6 := by
    have hε0_sq : ε ^ 2 / 4 ≤ ε0 ^ 2 := by nlinarith only [hε0_lo, hε_pos]
    calc 1024 * (V + 1) ^ 2 / ε0 ^ 2
        ≤ 1024 * ((2 : ℝ) ^ 8 * W ^ 2) ^ 2 / (ε ^ 2 / 4) :=
          div_le_div₀ (by positivity) (by gcongr) (by positivity) hε0_sq
      _ = (2 : ℝ) ^ 28 * W ^ 4 * (1 / ε) ^ 2 := by ring
      _ ≤ (2 : ℝ) ^ 28 * W ^ 4 * W ^ 2 := by gcongr
      _ = (2 : ℝ) ^ 28 * W ^ 6 := by ring
  have hNs_le : (Ns : ℝ) ≤ 8 * (n : ℝ) ^ 3 := by
    rw [show Ns = cgSelectorOpCount n from rfl, cgSelectorOpCount_def]
    push_cast; nlinarith only [hn_ge]
  have hlogCs_le : Real.logb 2 Cs ≤ 46 * Real.log W := by
    calc Real.logb 2 Cs ≤ Real.logb 2 ((2 : ℝ) ^ 19 * W ^ 4) :=
          Real.logb_le_logb_of_le h12 hCs_pos hCs_le
      _ = 19 + 4 * Real.logb 2 W := by
          rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_pow,
            Real.logb_self_eq_one h12, mul_one]; norm_num
      _ ≤ 19 + 4 * (2 * Real.log W) := by linarith
      _ ≤ 38 * Real.log W + 8 * Real.log W := by linarith
      _ = 46 * Real.log W := by ring
  have hterm2 : Real.logb 2 (1024 * (V + 1) ^ 2 * Cs ^ Ns / ε0 ^ 2) ≤
      436 * (n : ℝ) ^ 3 * Real.log W := by
    have hprod_eq : 1024 * (V + 1) ^ 2 * Cs ^ Ns / ε0 ^ 2 =
        (1024 * (V + 1) ^ 2 / ε0 ^ 2) * Cs ^ Ns := by ring
    have hlog_pref : Real.logb 2 (1024 * (V + 1) ^ 2 / ε0 ^ 2) ≤ 68 * Real.log W := by
      calc Real.logb 2 (1024 * (V + 1) ^ 2 / ε0 ^ 2)
          ≤ Real.logb 2 ((2 : ℝ) ^ 28 * W ^ 6) :=
            Real.logb_le_logb_of_le h12 (by positivity) hpref_le
        _ = 28 + 6 * Real.logb 2 W := by
            rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_pow,
              Real.logb_self_eq_one h12, mul_one]; norm_num
        _ ≤ 28 + 6 * (2 * Real.log W) := by linarith
        _ ≤ 56 * Real.log W + 12 * Real.log W := by linarith
        _ = 68 * Real.log W := by ring
    have hlogCs_nn : 0 ≤ Real.logb 2 Cs := by
      apply Real.logb_nonneg h12
      linarith [(cgSelectorCs_coeffs hA 0 hb (ε := ε) le_rfl le_rfl).2.1]
    have hmul : (Ns : ℝ) * Real.logb 2 Cs ≤ (8 * (n : ℝ) ^ 3) * (46 * Real.log W) :=
      mul_le_mul hNs_le hlogCs_le hlogCs_nn (by positivity)
    have hlead : 68 * Real.log W ≤ 68 * (n : ℝ) ^ 3 * Real.log W := by
      nlinarith only [hn3, hlogW_pos]
    rw [hprod_eq, Real.logb_mul (by positivity) (pow_pos hCs_pos Ns).ne', Real.logb_pow]
    linarith
  have hterm2' : Real.logb 2 (1024 * (V + 1) ^ 2 * Cs ^ Ns / ε0 ^ 2) ≤
      1558 * (n : ℝ) ^ 3 * Real.log W := by
    have hgap : 436 * (n : ℝ) ^ 3 * Real.log W ≤ 1558 * (n : ℝ) ^ 3 * Real.log W := by
      nlinarith only [hn3, hlogW_pos]
    exact hterm2.trans hgap
  have hmax : max (Real.logb 2 (2 / δ) + (N : ℝ) * Real.logb 2 C)
      (Real.logb 2 (1024 * (V + 1) ^ 2 * Cs ^ Ns / ε0 ^ 2)) ≤
      1558 * (n : ℝ) ^ 3 * Real.log W :=
    max_le hterm1 hterm2'
  have hmax_nn : 0 ≤ max (Real.logb 2 (2 / δ) + (N : ℝ) * Real.logb 2 C)
      (Real.logb 2 (1024 * (V + 1) ^ 2 * Cs ^ Ns / ε0 ^ 2)) := by
    have hp_ge2 : (2 : ℝ) ≤ (cgSufficientPrecision n A b 0 ε : ℝ) := by
      exact_mod_cast two_le_cgSufficientPrecision hA 0 hb hε_pos hε_le
    by_contra hneg
    push Not at hneg
    have hceil0 : cgSufficientPrecision n A b 0 ε = 0 := by
      rw [cgSufficientPrecision_def]; exact Nat.ceil_eq_zero.mpr hneg.le
    rw [hceil0] at hp_ge2; norm_num at hp_ge2
  have hceil_lt : (cgSufficientPrecision n A b 0 ε : ℝ) <
      max (Real.logb 2 (2 / δ) + (N : ℝ) * Real.logb 2 C)
        (Real.logb 2 (1024 * (V + 1) ^ 2 * Cs ^ Ns / ε0 ^ 2)) + 1 := by
    rw [cgSufficientPrecision_def]; exact Nat.ceil_lt_add_one hmax_nn
  have h1_le : 1 ≤ 2 * (n : ℝ) ^ 3 * Real.log W := by nlinarith only [hn3, hlogW_lo]
  linarith

/-- Non-vacuity witness on `Fin 2` (`A = diag(1, 1/2) ≠ I`, `b = ![1, 0]`, `x0 = 0`, `ε = 1/2`):
all hypotheses of Corollary `\label{cor:cg-bit-count}` and Theorem `\label{thm:cg-bit-bound}`
hold jointly and yield a certified backward-error bound. -/
theorem cg_bit_bound_fin_two_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 1 / 2]
    let b : Fin 2 → ℝ := ![1, 0]
    let x0 : Fin 2 → ℝ := 0
    let ε : ℝ := 1 / 2
    let p := cgSufficientPrecision 2 A b x0 ε
    A ≠ 1 ∧ A.PosDef ∧ b ≠ 0 ∧ (1 / 2 ≤ ‖A‖ ∧ ‖A‖ ≤ 1) ∧
      (1 / 2 ≤ ‖(WithLp.toLp 2 b : EuclideanSpace ℝ (Fin 2))‖ ∧
        ‖(WithLp.toLp 2 b : EuclideanSpace ℝ (Fin 2))‖ ≤ 1) ∧
      (0 < ε ∧ ε ≤ 1) ∧ 2 ≤ p ∧
      (∀ i j, IsBinaryFloat p (A i j)) ∧ (∀ i, IsBinaryFloat p (b i)) ∧
      (∀ i, IsBinaryFloat p (x0 i)) ∧
      CgRangeAssumption (rnBinade p) (unitRoundoff p) 0 A b x0 ε ∧
      (2 * (unitRoundoff p + 0) * cgParamC A b x0 ε ^ cgOpCount 2 ≤ cgParamDelta 2 A ε ∧
        cgSelectorError 2 A b x0 (unitRoundoff p) 0 ≤ cgDyadicTol ε ^ 2 / 256) ∧
      (∃ iStar ≤ 2, ∃ xHat : Fin 2 → ℝ,
        testedCgRun (rnBinade p) A b x0 (cgDyadicTol ε) 2 = .returned iStar xHat ∧
        xHat ≠ 0 ∧
        relBackwardError A (WithLp.toLp 2 b) (WithLp.toLp 2 xHat) ≤
          matrixOnlyBackwardError A (WithLp.toLp 2 b) (WithLp.toLp 2 xHat) ∧
        matrixOnlyBackwardError A (WithLp.toLp 2 b) (WithLp.toLp 2 xHat) ≤ cgDyadicTol ε ∧
        cgDyadicTol ε ≤ ε) := by
  dsimp only
  set A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 1 / 2]
  set b : Fin 2 → ℝ := ![1, 0]
  set x0 : Fin 2 → ℝ := 0
  set ε : ℝ := 1 / 2
  set p := cgSufficientPrecision 2 A b x0 ε
  have hA_ne1 : A ≠ 1 := fun h1 ↦ by
    have := congr_fun (congr_fun h1 1) 1
    norm_num [A] at this
  have hA : A.PosDef :=
    Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hb : b ≠ 0 := fun h0 ↦ by simpa [b] using congr_fun h0 0
  have hnormA : ‖A‖ = 1 := by
    rw [show A = Matrix.diagonal ![(1 : ℝ), 1 / 2] from rfl, Matrix.l2_opNorm_diagonal]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_)
      (by simpa using norm_le_pi_norm ![(1 : ℝ), 1 / 2] 0)
    fin_cases i <;> norm_num [Real.norm_eq_abs]
  have hnormb : ‖(WithLp.toLp 2 b : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [b]
  have hA_bds : 1 / 2 ≤ ‖A‖ ∧ ‖A‖ ≤ 1 := by rw [hnormA]; norm_num
  have hb_bds : 1 / 2 ≤ ‖(WithLp.toLp 2 b : EuclideanSpace ℝ (Fin 2))‖ ∧
      ‖(WithLp.toLp 2 b : EuclideanSpace ℝ (Fin 2))‖ ≤ 1 := by rw [hnormb]; norm_num
  have hε_bds : 0 < ε ∧ ε ≤ 1 := by norm_num [ε]
  have hp2 : 2 ≤ p := two_le_cgSufficientPrecision hA x0 hb hε_bds.1 hε_bds.2
  have hp1 : 1 ≤ p := by omega
  have hA_fp : ∀ i j, IsBinaryFloat p (A i j) := fun i j ↦ by
    fin_cases i <;> fin_cases j
    · simpa [A] using isBinaryFloat_one hp1
    · simp [A]
    · simp [A]
    · simpa [A, show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℤ) by norm_num] using
        isBinaryFloat_zpow_two hp1 (-1)
  have hb_fp : ∀ i, IsBinaryFloat p (b i) := fun i ↦ by
    fin_cases i
    · simpa [b] using isBinaryFloat_one hp1
    · simp [b]
  have hx0_fp : ∀ i, IsBinaryFloat p (x0 i) := fun _ ↦ isBinaryFloat_zero p
  have hRange := cgRangeAssumption_rnBinade hp1 ε hA_fp hb_fp hx0_fp
  have hSmall := cg_smallness_of_cgSufficientPrecision_le hA x0 hb hε_bds.1 hε_bds.2 le_rfl
  obtain ⟨iStar, hiStar, xHat, hrun, -, hx_ne, hrel, hmat, heta⟩ :=
    cg_bit_count_backward_error hA hb hA_bds.1 hA_bds.2 hb_bds.1 hb_bds.2 hε_bds.1 hε_bds.2
      hA_fp hb_fp hx0_fp le_rfl
  exact ⟨hA_ne1, hA, hb, hA_bds, hb_bds, hε_bds, hp2, hA_fp, hb_fp, hx0_fp, hRange, hSmall,
    ⟨iStar, hiStar, xHat, hrun, hx_ne, hrel, hmat, heta⟩⟩

end ZeroInitAsymptoticsAndWitness

end Papers.arxiv_2609_08066
