module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Lind, "On the $p$-variation of
   Riemann's "nondifferentiable'' function", arXiv:2608.21146, https://arxiv.org/abs/2608.21146.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Real.Irrational
public import Papers.arxiv_2608_21146.Defs
public import Papers.arxiv_2608_21146.VitaliCriterion

import Mathlib.Algebra.BigOperators.Module
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Counterexamples to Paper Claims on `liminf`, Translation/Dilation Invariance, and `p = 1`

This module formalizes four concrete, `sorry`-free counterexamples under standard Lean axioms
showing where auxiliary statements or proof steps in Martin Lind's *On the $p$-variation of
Riemann's "nondifferentiable'' function* (`arXiv:2608.21146`) require adjustment:

1. **Section 3 `liminf` discrepancy**: the odd-denominator super-exponential series
   `oddDenomLiouville := 1 + ∑' k : ℕ, 2 / 3 ^ (16 ^ (k + 1))` is irrational, yet an odd/odd
   Abel-summation estimate gives
   `Filter.liminf (eHolderQuotient riemannPhi (3 / 4) oddDenomLiouville) (nhdsWithin 0 {0}ᶜ) = 0`,
   refuting `liminf_{h → 0} ‖Φ(x + h) - Φ(x)‖ / |h|^(3/4) > 0` for all irrational `x`
   (Hardy's true theorem is the corresponding `limsup` bound, formalized in `HardyOscillation`).
2. **Section 2 translation non-invariance (Eq. `(2.1)`)**: for the continuous `2`-periodic
   function `sinPi x = sin (π * x)` and every `p > 1`, translating by `h = 1 / 2` strictly
   increases the $p$-variation on `[0, 2]`:
   `pVariationSeminorm p sinPi (Icc 0 2) <`
   `pVariationSeminorm p (fun x ↦ sinPi (x + 1/2)) (Icc 0 2)`.
3. **Section 2 dilation bound failure (Eq. `(2.2)`)**: for the same `2`-periodic continuous
   function `sinPi` and every `p > 1`, `δ_2` violates `V_p(δ_m f; [0, P]) ≤ m^(1/p) V_p(f; [0, P])`:
   `2 ^ (1/p) * pVariationSeminorm p sinPi (Icc 0 2) < pVariationSeminorm p (fun x ↦ sinPi (2*x))`.
4. **Section 2 proof gap at `p = 1`**: the geometric series `∑ l, 2 ^ (-2 * l * (1 - 1 / p))` used
   in the proof of Theorem 1.1 fails to converge at `p = 1`, where every term equals `1`.

## Main declarations

- `oddDenomLiouville`, `oddDenomLiouville_def`, `irrational_oddDenomLiouville`: the explicit
  irrational number `1 + ∑' k, 2 / 3 ^ (16 ^ (k + 1))` with odd/odd rational convergents.
- `norm_riemannPhi_rat_add_sub_le`: odd/odd Abel-summation bound
  `‖Φ(p / q + h) - Φ(p / q)‖ ≤ 100 * q * |h| ^ (7 / 8)` for `Odd p`, `Odd q`, `|h| ≤ 1`.
- `exists_lt_eHolderQuotient_riemannPhi_oddDenomLiouville`,
  `liminf_eHolderQuotient_riemannPhi_eq_zero_of_oddDenomLiouville`,
  `not_liminf_eHolderQuotient_riemannPhi_pos_of_oddDenomLiouville`,
  `exists_irrational_liminf_eHolderQuotient_riemannPhi_eq_zero`: refutation of the Section 3
  `liminf > 0` claim at `oddDenomLiouville`.
- `sinPi`, `sinPi_def`, `continuous_sinPi`, `periodic_sinPi`,
  `pVariationSeminorm_sinPi_rpow_le`, `two_rpow_le_pVariationSeminorm_sinPi_shift_rpow`,
  `pVariationSeminorm_sinPi_lt_shift`, `ePVariationOn_sinPi_shift_ne`,
  `exists_periodic_continuous_pVariationSeminorm_shift_ne`: refutation of Eq. `(2.1)` for all
  `p > 1`.
- `three_mul_two_rpow_add_two_le_pVariationSeminorm_sinPi_dilate_rpow`,
  `rpow_one_div_mul_pVariationSeminorm_sinPi_lt_dilate`,
  `exists_periodic_continuous_pVariationSeminorm_dilate_gt`: refutation of Eq. `(2.2)` for all
  `p > 1`.
- `not_summable_dyadic_coeff_at_one`: divergence of `∑ l, 2 ^ (-2 * l * (1 - 1 / 1))`.

## Source correspondence

Corresponds to `main__6_.tex`:
- Section 3, proof of Theorem 1.2(a) (`liminf > 0` display):
  `irrational_oddDenomLiouville`, `norm_riemannPhi_rat_add_sub_le`,
  `liminf_eHolderQuotient_riemannPhi_eq_zero_of_oddDenomLiouville`,
  `not_liminf_eHolderQuotient_riemannPhi_pos_of_oddDenomLiouville`.
- Section 2, Eq. `(2.1)`: `pVariationSeminorm_sinPi_lt_shift`,
  `ePVariationOn_sinPi_shift_ne`, `exists_periodic_continuous_pVariationSeminorm_shift_ne`.
- Section 2, Eq. `(2.2)`:
  `rpow_one_div_mul_pVariationSeminorm_sinPi_lt_dilate`,
  `exists_periodic_continuous_pVariationSeminorm_dilate_gt`.
- Section 2, proof of Theorem 1.1 (`c_p = ∑ 2^(-2l(1 - 1/p))` at `p = 1`):
  `not_summable_dyadic_coeff_at_one`.

## Formalization Notes

All four items documented in `README.md#formalization-notes` are verified by the theorems
in this module.
-/

public section

open Filter Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2608_21146

/-! ### Part 1: Odd-denominator Liouville series and `liminf = 0` for `riemannPhi` -/

section LiouvilleCounterexample

/-- An explicit irrational number `1 + ∑' k, 2 / 3 ^ (16 ^ (k + 1))` whose truncated partial sums
have odd numerator and odd denominator. -/
noncomputable def oddDenomLiouville : ℝ :=
  1 + ∑' k : ℕ, (2 : ℝ) / (3 : ℝ) ^ (16 ^ (k + 1))

/-- Explicit unfolding of `oddDenomLiouville`. -/
theorem oddDenomLiouville_def :
    oddDenomLiouville = 1 + ∑' k : ℕ, (2 : ℝ) / (3 : ℝ) ^ (16 ^ (k + 1)) := by rfl

private noncomputable def liouvilleApproxDen (K : ℕ) : ℕ := 3 ^ (16 ^ K)

private def liouvilleApproxNum : ℕ → ℤ
  | 0 => 3
  | K + 1 => liouvilleApproxNum K * (3 : ℤ) ^ (15 * 16 ^ K) + 2

private noncomputable def liouvilleRemainder (K : ℕ) : ℝ :=
  ∑' k : ℕ, (2 : ℝ) / (3 : ℝ) ^ (16 ^ (K + k + 1))

private lemma liouvilleApproxDen_pos (K : ℕ) : 1 ≤ liouvilleApproxDen K :=
  Nat.one_le_pow _ _ (by norm_num)

private lemma odd_liouvilleApproxDen (K : ℕ) : Odd ((liouvilleApproxDen K : ℕ) : ℤ) := by
  rw [liouvilleApproxDen]; push_cast; exact (by decide : Odd (3 : ℤ)).pow

private lemma odd_liouvilleApproxNum (K : ℕ) : Odd (liouvilleApproxNum K) := by
  induction K with
  | zero => exact by decide
  | succ K ih =>
    rw [liouvilleApproxNum]
    exact (ih.mul (by decide : Odd (3 : ℤ)).pow).add_even (by decide : Even (2 : ℤ))

private lemma nat_lt_pow {a : ℕ} (ha : 2 ≤ a) (n : ℕ) : n < a ^ n := by
  induction n with
  | zero => exact Nat.pow_pos (by omega)
  | succ n ih => rw [pow_succ]; have h1 : 1 ≤ a ^ n := Nat.one_le_pow _ _ (by omega); nlinarith

private lemma exp_sixteen_ge_add (K k : ℕ) : 16 ^ (K + 1) + k ≤ 16 ^ (K + k + 1) := by
  have hk : k + 1 ≤ 16 ^ k := nat_lt_pow (by norm_num) k
  have hpow : 16 ^ (K + k + 1) = 16 ^ (K + 1) * 16 ^ k := by
    rw [show K + k + 1 = (K + 1) + k by omega, pow_add]
  have h1 : 1 ≤ 16 ^ (K + 1) := Nat.one_le_pow _ _ (by norm_num)
  nlinarith

private lemma summable_liouvilleRemainder_term (K : ℕ) :
    Summable fun k : ℕ ↦ (2 : ℝ) / (3 : ℝ) ^ (16 ^ (K + k + 1)) := by
  have hgeom : Summable fun k : ℕ ↦
      ((2 : ℝ) / (3 : ℝ) ^ (16 ^ (K + 1))) * ((1 / 3 : ℝ) ^ k) :=
    (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left _
  refine hgeom.of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ ?_
  have hpow : (3 : ℝ) ^ (16 ^ (K + 1) + k) ≤ (3 : ℝ) ^ (16 ^ (K + k + 1)) :=
    pow_le_pow_right₀ (by norm_num) (exp_sixteen_ge_add K k)
  calc (2 : ℝ) / (3 : ℝ) ^ (16 ^ (K + k + 1))
      ≤ (2 : ℝ) / (3 : ℝ) ^ (16 ^ (K + 1) + k) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hpow
    _ = ((2 : ℝ) / (3 : ℝ) ^ (16 ^ (K + 1))) * ((1 / 3 : ℝ) ^ k) := by
        rw [pow_add, one_div, inv_pow]; ring

private lemma summable_oddDenomLiouville_term :
    Summable fun k : ℕ ↦ (2 : ℝ) / (3 : ℝ) ^ (16 ^ (k + 1)) := by
  simpa only [zero_add] using summable_liouvilleRemainder_term 0

private lemma partialSum_eq_liouvilleApprox (K : ℕ) :
    1 + ∑ k ∈ Finset.range K, (2 : ℝ) / (3 : ℝ) ^ (16 ^ (k + 1)) =
      (liouvilleApproxNum K : ℝ) / (liouvilleApproxDen K : ℝ) := by
  induction K with
  | zero => simp [liouvilleApproxNum, liouvilleApproxDen]
  | succ K ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ih]
    simp only [liouvilleApproxNum, liouvilleApproxDen]
    push_cast
    have hdenK : (3 : ℝ) ^ (16 ^ K) ≠ 0 := by positivity
    have hpow : (3 : ℝ) ^ (15 * 16 ^ K) ≠ 0 := by positivity
    have hden_eq : (3 : ℝ) ^ (16 ^ (K + 1)) = (3 : ℝ) ^ (16 ^ K) * (3 : ℝ) ^ (15 * 16 ^ K) := by
      rw [← pow_add, show 16 ^ K + 15 * 16 ^ K = 16 ^ (K + 1) by rw [pow_succ]; ring]
    rw [hden_eq]
    field_simp [hdenK, hpow]

private lemma oddDenomLiouville_eq_add_remainder (K : ℕ) :
    oddDenomLiouville =
      (liouvilleApproxNum K : ℝ) / (liouvilleApproxDen K : ℝ) + liouvilleRemainder K := by
  have hsplit := summable_oddDenomLiouville_term.sum_add_tsum_nat_add K
  rw [oddDenomLiouville_def, ← hsplit, ← add_assoc, partialSum_eq_liouvilleApprox K]
  congr 1
  rw [liouvilleRemainder]
  exact tsum_congr fun k ↦ by rw [show K + k + 1 = k + K + 1 by omega]

private lemma liouvilleRemainder_pos (K : ℕ) : 0 < liouvilleRemainder K :=
  (summable_liouvilleRemainder_term K).tsum_pos (fun _ ↦ by positivity) 0 (by positivity)

private lemma liouvilleRemainder_le (K : ℕ) :
    liouvilleRemainder K ≤ 3 / (liouvilleApproxDen K : ℝ) ^ 16 := by
  have hgeom : Summable fun k : ℕ ↦
      ((2 : ℝ) / (3 : ℝ) ^ (16 ^ (K + 1))) * ((1 / 3 : ℝ) ^ k) :=
    (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left _
  have hle : ∀ k : ℕ, (2 : ℝ) / (3 : ℝ) ^ (16 ^ (K + k + 1)) ≤
      ((2 : ℝ) / (3 : ℝ) ^ (16 ^ (K + 1))) * ((1 / 3 : ℝ) ^ k) := fun k ↦ by
    have hpow : (3 : ℝ) ^ (16 ^ (K + 1) + k) ≤ (3 : ℝ) ^ (16 ^ (K + k + 1)) :=
      pow_le_pow_right₀ (by norm_num) (exp_sixteen_ge_add K k)
    calc (2 : ℝ) / (3 : ℝ) ^ (16 ^ (K + k + 1))
        ≤ (2 : ℝ) / (3 : ℝ) ^ (16 ^ (K + 1) + k) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hpow
      _ = ((2 : ℝ) / (3 : ℝ) ^ (16 ^ (K + 1))) * ((1 / 3 : ℝ) ^ k) := by
          rw [pow_add, one_div, inv_pow]; ring
  have hsum_val : (∑' k : ℕ, ((2 : ℝ) / (3 : ℝ) ^ (16 ^ (K + 1))) * ((1 / 3 : ℝ) ^ k)) =
      3 / (liouvilleApproxDen K : ℝ) ^ 16 := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by norm_num)]
    have hden_pow : (liouvilleApproxDen K : ℝ) ^ 16 = (3 : ℝ) ^ (16 ^ (K + 1)) := by
      rw [liouvilleApproxDen]; push_cast; rw [← pow_mul, pow_succ]
    rw [hden_pow]; ring
  calc liouvilleRemainder K
      ≤ ∑' k : ℕ, ((2 : ℝ) / (3 : ℝ) ^ (16 ^ (K + 1))) * ((1 / 3 : ℝ) ^ k) :=
        (summable_liouvilleRemainder_term K).tsum_le_tsum hle hgeom
    _ = 3 / (liouvilleApproxDen K : ℝ) ^ 16 := hsum_val

private lemma liouvilleRemainder_le_one (K : ℕ) : liouvilleRemainder K ≤ 1 := by
  have hq : (3 : ℝ) ≤ liouvilleApproxDen K := by
    rw [liouvilleApproxDen]
    exact_mod_cast (Nat.pow_le_pow_right (by norm_num : 0 < 3)
      (Nat.one_le_pow K 16 (by norm_num)) : 3 ^ 1 ≤ 3 ^ (16 ^ K))
  have hpow : (3 : ℝ) ^ 16 ≤ (liouvilleApproxDen K : ℝ) ^ 16 := by gcongr
  calc liouvilleRemainder K
      ≤ 3 / (liouvilleApproxDen K : ℝ) ^ 16 := liouvilleRemainder_le K
    _ ≤ 3 / (3 : ℝ) ^ 16 := by gcongr
    _ ≤ 1 := by norm_num

/-- `oddDenomLiouville` is irrational. -/
theorem irrational_oddDenomLiouville : Irrational oddDenomLiouville := by
  rw [irrational_iff_ne_rational]
  intro a b hb hab
  let K : ℕ := 3 * b.natAbs + 1
  let qK : ℕ := liouvilleApproxDen K
  let pK : ℤ := liouvilleApproxNum K
  have hqK_ge : 3 * b.natAbs < qK := by
    have hK_lt : K < 3 ^ K := nat_lt_pow (by norm_num) K
    have hpow : 3 ^ K ≤ qK :=
      Nat.pow_le_pow_right (by norm_num) (nat_lt_pow (by norm_num) K).le
    omega
  have hqK_pos : (0 : ℝ) < (qK : ℝ) := by exact_mod_cast liouvilleApproxDen_pos K
  have hdiff : oddDenomLiouville - (pK : ℝ) / (qK : ℝ) = liouvilleRemainder K := by
    rw [oddDenomLiouville_eq_add_remainder K]; ring
  have hrem_pos : 0 < liouvilleRemainder K := liouvilleRemainder_pos K
  have hne_int : a * (qK : ℤ) - b * pK ≠ 0 := by
    intro h0
    have hr : (a : ℝ) / (b : ℝ) = (pK : ℝ) / (qK : ℝ) := by
      rw [div_eq_div_iff (Int.cast_ne_zero.mpr hb) hqK_pos.ne']
      have h0' : (a : ℝ) * (qK : ℝ) = (b : ℝ) * (pK : ℝ) := by
        exact_mod_cast sub_eq_zero.mp h0
      linarith
    rw [hab, hr, sub_self] at hdiff; linarith
  have h1_le_int : (1 : ℝ) ≤ |(a * (qK : ℤ) - b * pK : ℤ)| := by
    exact_mod_cast Int.one_le_abs hne_int
  have h_abs_b : |(b : ℝ)| = (b.natAbs : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have hlower : 1 / ((b.natAbs : ℝ) * (qK : ℝ)) ≤ liouvilleRemainder K := by
    have hsub : |(a : ℝ) / (b : ℝ) - (pK : ℝ) / (qK : ℝ)| =
        |(a * (qK : ℤ) - b * pK : ℤ)| / ((b.natAbs : ℝ) * (qK : ℝ)) := by
      rw [div_sub_div _ _ (Int.cast_ne_zero.mpr hb) hqK_pos.ne', abs_div, abs_mul, h_abs_b,
        abs_of_pos hqK_pos]
      push_cast; rfl
    rw [← abs_of_pos hrem_pos, ← hdiff, hab, hsub]
    exact div_le_div_of_nonneg_right h1_le_int (by positivity)
  have hineq : 1 / ((b.natAbs : ℝ) * (qK : ℝ)) ≤ 3 / (qK : ℝ) ^ 16 :=
    hlower.trans (liouvilleRemainder_le K)
  have hb_pos : (0 : ℝ) < (b.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hb
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul] at hineq
  have hqK_le : (qK : ℝ) ^ 15 ≤ 3 * (b.natAbs : ℝ) := by
    have hqK16 : (qK : ℝ) ^ 16 = (qK : ℝ) ^ 15 * (qK : ℝ) := by ring
    rw [hqK16] at hineq
    exact le_of_mul_le_mul_right
      (by linarith : (qK : ℝ) ^ 15 * (qK : ℝ) ≤ 3 * (b.natAbs : ℝ) * (qK : ℝ)) hqK_pos
  have hqK_pow15 : (qK : ℝ) ≤ (qK : ℝ) ^ 15 :=
    le_self_pow₀ (by exact_mod_cast liouvilleApproxDen_pos K) (by norm_num)
  have hqK_lt : 3 * (b.natAbs : ℝ) < (qK : ℝ) := by exact_mod_cast hqK_ge
  linarith

private lemma sum_inv_rpow_seven_eighths_le (M : ℕ) :
    ∑ n ∈ Finset.range M, ((n : ℝ) + 1) ^ (-(7 / 8 : ℝ)) ≤ 8 * (M : ℝ) ^ (1 / 8 : ℝ) := by
  have hstep : ∀ k : ℕ, ((k : ℝ) + 1) ^ (-(7 / 8 : ℝ)) ≤
      8 * (((k : ℝ) + 1) ^ (1 / 8 : ℝ) - (k : ℝ) ^ (1 / 8 : ℝ)) := fun k ↦ by
    let a : ℝ := (k : ℝ) ^ (1 / 8 : ℝ)
    let b : ℝ := ((k : ℝ) + 1) ^ (1 / 8 : ℝ)
    have ha0 : 0 ≤ a := Real.rpow_nonneg (Nat.cast_nonneg k) _
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hab : a ≤ b := Real.rpow_le_rpow (Nat.cast_nonneg k) (by linarith) (by norm_num)
    have hsum8 : b ^ 8 - a ^ 8 = (b - a) * ∑ j ∈ Finset.range 8, b ^ (7 - j) * a ^ j := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]; ring
    have hfac : ∑ j ∈ Finset.range 8, b ^ (7 - j) * a ^ j ≤ 8 * b ^ 7 := by
      calc ∑ j ∈ Finset.range 8, b ^ (7 - j) * a ^ j
          ≤ ∑ _j ∈ Finset.range 8, b ^ 7 := Finset.sum_le_sum fun j hj ↦ by
            have hj7 : j ≤ 7 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            calc b ^ (7 - j) * a ^ j
                ≤ b ^ (7 - j) * b ^ j :=
                  mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha0 hab j) (by positivity)
              _ = b ^ (7 - j + j) := (pow_add b (7 - j) j).symm
              _ = b ^ 7 := by rw [Nat.sub_add_cancel hj7]
        _ = 8 * b ^ 7 := by simp [Finset.sum_const, nsmul_eq_mul]
    have ha8 : a ^ 8 = (k : ℝ) := by
      dsimp only [a]; rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg k)]; norm_num
    have hb8 : b ^ 8 = (k : ℝ) + 1 := by
      dsimp only [b]; rw [← Real.rpow_natCast, ← Real.rpow_mul hk1_pos.le]; norm_num
    have h1_le : 1 ≤ (b - a) * (8 * b ^ 7) := by
      have hsub1 : b ^ 8 - a ^ 8 = 1 := by rw [hb8, ha8]; ring
      rw [← hsub1, hsum8]
      exact mul_le_mul_of_nonneg_left hfac (sub_nonneg.mpr hab)
    have hb7_eq : b ^ 7 = ((k : ℝ) + 1) ^ (7 / 8 : ℝ) := by
      dsimp only [b]; rw [← Real.rpow_natCast, ← Real.rpow_mul hk1_pos.le]; norm_num
    rw [hb7_eq] at h1_le
    rw [Real.rpow_neg hk1_pos.le, inv_eq_one_div,
      div_le_iff₀ (Real.rpow_pos_of_pos hk1_pos _)]
    linarith
  calc ∑ n ∈ Finset.range M, ((n : ℝ) + 1) ^ (-(7 / 8 : ℝ))
      ≤ ∑ n ∈ Finset.range M,
          (8 * ((n : ℝ) + 1) ^ (1 / 8 : ℝ) - 8 * (n : ℝ) ^ (1 / 8 : ℝ)) :=
        Finset.sum_le_sum fun k _ ↦ by linarith [hstep k]
    _ = 8 * (M : ℝ) ^ (1 / 8 : ℝ) := by
        simpa [Real.zero_rpow (by norm_num : (1 / 8 : ℝ) ≠ 0)] using
          Finset.sum_range_sub (fun k : ℕ ↦ 8 * (k : ℝ) ^ (1 / 8 : ℝ)) M

private lemma summable_one_div_add_sq :
    Summable fun n : ℕ ↦ (1 : ℝ) / ((n + 1 : ℝ) ^ 2) := by
  have h : Summable fun n : ℕ ↦ ((n : ℝ) ^ (2 : ℕ))⁻¹ :=
    Real.summable_nat_pow_inv.mpr one_lt_two
  simpa only [Nat.cast_add, Nat.cast_one, one_div] using (summable_nat_add_iff 1).mpr h

private lemma sum_one_div_add_sq_le (N M : ℕ) (hN : 1 ≤ N) :
    ∑ k ∈ Finset.range M, (1 : ℝ) / ((N + k + 1 : ℝ) ^ 2) ≤ 1 / (N : ℝ) := by
  have hterm : ∀ k ∈ Finset.range M,
      (1 : ℝ) / ((N + k + 1 : ℝ) ^ 2) ≤ 1 / ((N + k : ℝ)) - 1 / ((N + k + 1 : ℝ)) := fun k _ ↦ by
    have hNk_pos : (0 : ℝ) < (N + k : ℝ) := by positivity
    have hNk1_pos : (0 : ℝ) < (N + k + 1 : ℝ) := by positivity
    rw [div_sub_div _ _ hNk_pos.ne' hNk1_pos.ne', one_mul, mul_one, add_sub_cancel_left,
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  calc ∑ k ∈ Finset.range M, (1 : ℝ) / ((N + k + 1 : ℝ) ^ 2)
      ≤ ∑ k ∈ Finset.range M, (1 / ((N + k : ℝ)) - 1 / ((N + k + 1 : ℝ))) :=
        Finset.sum_le_sum hterm
    _ = 1 / (N : ℝ) - 1 / ((N + M : ℝ)) := by
        simpa [Nat.cast_add, add_assoc] using
          Finset.sum_range_sub' (fun k : ℕ ↦ (1 : ℝ) / ((N + k : ℝ))) M
    _ ≤ 1 / (N : ℝ) := sub_le_self _ (by positivity)

private lemma tsum_one_div_add_sq_le (N : ℕ) (hN : 1 ≤ N) :
    ∑' k : ℕ, (1 : ℝ) / ((N + k + 1 : ℝ) ^ 2) ≤ 1 / (N : ℝ) := by
  have hs : Summable fun k : ℕ ↦ (1 : ℝ) / ((N + k + 1 : ℝ) ^ 2) :=
    ((summable_nat_add_iff N).mpr summable_one_div_add_sq).congr fun k ↦ by push_cast; ring_nf
  refine hs.tsum_le_of_sum_le fun s ↦ ?_
  obtain ⟨M, hM⟩ := Finset.exists_nat_subset_range s
  exact (Finset.sum_le_sum_of_subset_of_nonneg hM fun _ _ _ ↦ by positivity).trans
    (sum_one_div_add_sq_le N M hN)

private noncomputable def oddExpTerm (p : ℤ) (q n : ℕ) : ℂ :=
  Complex.exp (Real.pi * Complex.I * ((n + 1 : ℝ) ^ 2) * ((p : ℝ) / (q : ℝ)))

private noncomputable def phiDiffFactor (h : ℝ) (n : ℕ) : ℂ :=
  (Complex.exp (Real.pi * Complex.I * ((n + 1 : ℝ) ^ 2) * h) - 1) /
    (Real.pi * Complex.I * ((n + 1 : ℝ) ^ 2))

private lemma oddExpTerm_add_eq_neg {p : ℤ} {q : ℕ} (hq : 1 ≤ q) (hp : Odd p)
    (hq_odd : Odd (q : ℤ)) (n : ℕ) :
    oddExpTerm p q (n + q) = -oddExpTerm p q n := by
  rw [oddExpTerm, oddExpTerm]
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  obtain ⟨m, hm⟩ := hp.mul hq_odd
  have hm' : p * (q : ℤ) = 2 * m + 1 := by omega
  have hz : ((n + q + 1 : ℤ) ^ 2) * p =
      ((n + 1 : ℤ) ^ 2) * p + (2 * (((n : ℤ) + 1) * p + m) + 1) * (q : ℤ) := by
    calc ((n + q + 1 : ℤ) ^ 2) * p
        = ((n + 1 : ℤ) ^ 2) * p + 2 * (n + 1) * p * (q : ℤ) + (p * (q : ℤ)) * (q : ℤ) := by ring
      _ = ((n + 1 : ℤ) ^ 2) * p + 2 * (n + 1) * p * (q : ℤ) + (2 * m + 1) * (q : ℤ) := by rw [hm']
      _ = ((n + 1 : ℤ) ^ 2) * p + (2 * (((n : ℤ) + 1) * p + m) + 1) * (q : ℤ) := by ring
  have hc : (((↑(n + q) + 1 : ℝ) ^ 2 : ℝ) : ℂ) * (p : ℂ) =
      (((n + 1 : ℝ) ^ 2 : ℝ) : ℂ) * (p : ℂ) +
        ((2 * (((n : ℤ) + 1) * p + m) + 1 : ℤ) : ℂ) * (q : ℂ) := by exact_mod_cast hz
  have harg : (Real.pi : ℂ) * Complex.I * ((↑(n + q) + 1 : ℝ) ^ 2) * ((p : ℝ) / (q : ℝ)) =
      (Real.pi : ℂ) * Complex.I * ((n + 1 : ℝ) ^ 2) * ((p : ℝ) / (q : ℝ)) +
        (((n : ℤ) + 1) * p + m : ℤ) * (2 * Real.pi * Complex.I) + Real.pi * Complex.I := by
    calc (Real.pi : ℂ) * Complex.I * ((↑(n + q) + 1 : ℝ) ^ 2) * ((p : ℝ) / (q : ℝ))
        = (Real.pi : ℂ) * Complex.I * ((((↑(n + q) + 1 : ℝ) ^ 2 : ℝ) : ℂ) * (p : ℂ)) /
            (q : ℂ) := by push_cast; ring
      _ = (Real.pi : ℂ) * Complex.I * ((((n + 1 : ℝ) ^ 2 : ℝ) : ℂ) * (p : ℂ) +
            ((2 * (((n : ℤ) + 1) * p + m) + 1 : ℤ) : ℂ) * (q : ℂ)) / (q : ℂ) := by rw [hc]
      _ = (Real.pi : ℂ) * Complex.I * ((n + 1 : ℝ) ^ 2) * ((p : ℝ) / (q : ℝ)) +
            (((n : ℤ) + 1) * p + m : ℤ) * (2 * Real.pi * Complex.I) + Real.pi * Complex.I := by
          push_cast; field_simp [hq0]; ring
  rw [harg, Complex.exp_add, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one,
    Complex.exp_pi_mul_I, mul_neg_one]

private lemma norm_oddExpTerm_eq_one (p : ℤ) (q n : ℕ) : ‖oddExpTerm p q n‖ = 1 := by
  rw [oddExpTerm]
  have harg : (Real.pi : ℂ) * Complex.I * ((n + 1 : ℝ) ^ 2) * ((p : ℝ) / (q : ℝ)) =
      (((Real.pi * ((n + 1 : ℝ) ^ 2) * ((p : ℝ) / (q : ℝ)) : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

private lemma norm_sum_oddExpTerm_le {p : ℤ} {q : ℕ} (hq : 1 ≤ q) (hp : Odd p)
    (hq_odd : Odd (q : ℤ)) (k : ℕ) :
    ‖∑ n ∈ Finset.range k, oddExpTerm p q n‖ ≤ 2 * (q : ℝ) := by
  let S : ℕ → ℂ := fun m ↦ ∑ n ∈ Finset.range m, oddExpTerm p q n
  have hper : ∀ m : ℕ, S (m + 2 * q) = S m := fun m ↦ by
    dsimp only [S]
    rw [show m + 2 * q = m + q + q by omega, Finset.sum_range_add, Finset.sum_range_add, add_assoc]
    have hcancel : (∑ i ∈ Finset.range q, oddExpTerm p q (m + i)) +
        ∑ i ∈ Finset.range q, oddExpTerm p q (m + q + i) = 0 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun i _ ↦ by
        rw [show m + q + i = m + i + q by omega, oddExpTerm_add_eq_neg hq hp hq_odd, add_neg_cancel]
    rw [hcancel, add_zero]
  have hmod : ∀ m r : ℕ, S (r + 2 * q * m) = S r := fun m ↦ by
    induction m with
    | zero => intro r; simp
    | succ m ih => intro r; rw [Nat.mul_succ, ← add_assoc, hper, ih]
  have hSk : S k = S (k % (2 * q)) := by
    conv_lhs => rw [← Nat.mod_add_div k (2 * q), hmod]
  change ‖S k‖ ≤ 2 * (q : ℝ)
  rw [hSk]
  have hlt : k % (2 * q) < 2 * q := Nat.mod_lt k (by omega)
  calc ‖S (k % (2 * q))‖
      ≤ ∑ n ∈ Finset.range (k % (2 * q)), ‖oddExpTerm p q n‖ := norm_sum_le _ _
    _ = ((k % (2 * q) : ℕ) : ℝ) := by
        simp only [norm_oddExpTerm_eq_one, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          mul_one]
    _ ≤ 2 * (q : ℝ) := by exact_mod_cast hlt.le

private lemma norm_phiDiffFactor_le (h : ℝ) (n : ℕ) :
    ‖phiDiffFactor h n‖ ≤ 2 / (Real.pi * ((n + 1 : ℝ) ^ 2)) := by
  rw [phiDiffFactor, norm_div]
  have hden : ‖(Real.pi : ℂ) * Complex.I * ((n + 1 : ℝ) : ℂ) ^ 2‖ =
      Real.pi * ((n + 1 : ℝ) ^ 2) := by
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_I, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_nonneg,
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1), mul_one]
  have harg : (Real.pi : ℂ) * Complex.I * ((n + 1 : ℝ) ^ 2) * (h : ℂ) =
      (((Real.pi * ((n + 1 : ℝ) ^ 2) * h : ℝ) : ℂ) * Complex.I) := by push_cast; ring
  have hnum : ‖Complex.exp ((Real.pi : ℂ) * Complex.I * ((n + 1 : ℝ) ^ 2) * (h : ℂ)) - 1‖ ≤ 2 := by
    calc ‖Complex.exp ((Real.pi : ℂ) * Complex.I * ((n + 1 : ℝ) ^ 2) * (h : ℂ)) - 1‖
        ≤ ‖Complex.exp (((Real.pi * ((n + 1 : ℝ) ^ 2) * h : ℝ) : ℂ) * Complex.I)‖ + ‖(1 : ℂ)‖ := by
          simpa only [harg] using
            norm_sub_le (Complex.exp (((Real.pi * ((n + 1 : ℝ) ^ 2) * h : ℝ) : ℂ) * Complex.I)) 1
      _ = 2 := by rw [Complex.norm_exp_ofReal_mul_I, norm_one]; norm_num
  rw [hden]
  exact div_le_div_of_nonneg_right hnum (by positivity)

private lemma norm_phiDiffFactor_sub_le (h : ℝ) {N : ℕ} (hN : 1 ≤ N) (n : ℕ) :
    ‖phiDiffFactor h (n + 1) - phiDiffFactor h n‖ ≤
      4 * |h| * ((n : ℝ) + 1) ^ (-(7 / 8 : ℝ)) +
        if N ≤ n then 4 / (Real.pi * (N : ℝ) * ((n : ℝ) + 1) ^ 2) else 0 := by
  rw [norm_sub_rev]
  let m : ℝ := (n : ℝ) + 1
  have hm1 : 1 ≤ m := by dsimp only [m]; linarith
  have hm0 : 0 < m := by positivity
  have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hmC0 : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm0.ne'
  have hm1C0 : ((m + 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  let e1 : ℂ := Complex.exp (((Real.pi * m ^ 2 * h : ℝ) : ℂ) * Complex.I)
  let e2 : ℂ := Complex.exp (((Real.pi * (m + 1) ^ 2 * h : ℝ) : ℂ) * Complex.I)
  let d1 : ℂ := (Real.pi : ℂ) * Complex.I * (m : ℂ) ^ 2
  let d2 : ℂ := (Real.pi : ℂ) * Complex.I * ((m + 1 : ℝ) : ℂ) ^ 2
  have hd1 : d1 ≠ 0 := mul_ne_zero (mul_ne_zero hpi0 Complex.I_ne_zero) (pow_ne_zero 2 hmC0)
  have hd2 : d2 ≠ 0 := mul_ne_zero (mul_ne_zero hpi0 Complex.I_ne_zero) (pow_ne_zero 2 hm1C0)
  have hphi_n : phiDiffFactor h n = (e1 - 1) / d1 := by
    rw [phiDiffFactor]
    have ha : (Real.pi : ℂ) * Complex.I * ((n + 1 : ℝ) ^ 2) * (h : ℂ) =
        (((Real.pi * m ^ 2 * h : ℝ) : ℂ) * Complex.I) := by dsimp only [m]; push_cast; ring
    have hb : (Real.pi : ℂ) * Complex.I * ((n + 1 : ℝ) ^ 2) = d1 := by
      dsimp only [d1, m]
    rw [ha, hb]
  have hphi_n1 : phiDiffFactor h (n + 1) = (e2 - 1) / d2 := by
    rw [phiDiffFactor]
    have ha : (Real.pi : ℂ) * Complex.I * ((↑(n + 1) + 1 : ℝ) ^ 2) * (h : ℂ) =
        (((Real.pi * (m + 1) ^ 2 * h : ℝ) : ℂ) * Complex.I) := by dsimp only [m]; push_cast; ring
    have hb : (Real.pi : ℂ) * Complex.I * ((↑(n + 1) + 1 : ℝ) ^ 2) = d2 := by
      dsimp only [d2, m]; push_cast; ring
    rw [ha, hb]
  have hdecomp : phiDiffFactor h n - phiDiffFactor h (n + 1) =
      (e1 - 1) * (1 / d1 - 1 / d2) + (e1 - e2) / d2 := by
    rw [hphi_n, hphi_n1]; field_simp [hd1, hd2]; ring
  have hd_diff : 1 / d1 - 1 / d2 =
      ((2 * m + 1 : ℝ) : ℂ) /
        ((Real.pi : ℂ) * Complex.I * (m : ℂ) ^ 2 * ((m + 1 : ℝ) : ℂ) ^ 2) := by
    dsimp only [d1, d2]; field_simp [hpi0, Complex.I_ne_zero, hmC0, hm1C0]; push_cast; ring
  have hd_diff_norm : ‖1 / d1 - 1 / d2‖ = (2 * m + 1) / (Real.pi * m ^ 2 * (m + 1) ^ 2) := by
    rw [hd_diff, norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_I, norm_pow, norm_pow,
      Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg Real.pi_nonneg,
      Real.norm_of_nonneg hm0.le, Real.norm_of_nonneg (by positivity), mul_one]
  have hd2_norm : ‖d2‖ = Real.pi * (m + 1) ^ 2 := by
    dsimp only [d2]
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_I, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_nonneg, Real.norm_of_nonneg (by positivity), mul_one]
  have he12 : e1 - e2 = -e1 * (Complex.exp (Complex.I * ((Real.pi * (2 * m + 1) * h : ℝ) : ℂ)) -
      1) := by
    dsimp only [e1, e2]
    rw [neg_mul, mul_sub_one, ← Complex.exp_add]
    have harg : (((Real.pi * m ^ 2 * h : ℝ) : ℂ) * Complex.I) +
        Complex.I * ((Real.pi * (2 * m + 1) * h : ℝ) : ℂ) =
        (((Real.pi * (m + 1) ^ 2 * h : ℝ) : ℂ) * Complex.I) := by push_cast; ring
    rw [harg]; ring
  have he12_norm : ‖e1 - e2‖ ≤ Real.pi * (2 * m + 1) * |h| := by
    rw [he12, norm_mul, norm_neg, Complex.norm_exp_ofReal_mul_I, one_mul]
    calc ‖Complex.exp (Complex.I * ((Real.pi * (2 * m + 1) * h : ℝ) : ℂ)) - 1‖
        ≤ ‖Real.pi * (2 * m + 1) * h‖ := Real.norm_exp_I_mul_ofReal_sub_one_le
      _ = Real.pi * (2 * m + 1) * |h| := by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
  have hm_inv_rpow : 1 / m ≤ m ^ (-(7 / 8 : ℝ)) := by
    rw [Real.rpow_neg hm0.le, one_div]
    exact inv_anti₀ (Real.rpow_pos_of_pos hm0 _) (by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num : (7 / 8 : ℝ) ≤ 1))
  have hm_frac : (2 * m + 1) / (m + 1) ^ 2 ≤ 2 / m := by
    rw [div_le_div_iff₀ (by positivity) hm0]; nlinarith
  have hpiece2 : ‖(e1 - e2) / d2‖ ≤ 2 * |h| * m ^ (-(7 / 8 : ℝ)) := by
    rw [norm_div, hd2_norm]
    calc ‖e1 - e2‖ / (Real.pi * (m + 1) ^ 2)
        ≤ (Real.pi * (2 * m + 1) * |h|) / (Real.pi * (m + 1) ^ 2) :=
          div_le_div_of_nonneg_right he12_norm (by positivity)
      _ = ((2 * m + 1) / (m + 1) ^ 2) * |h| := by field_simp [Real.pi_ne_zero]
      _ ≤ (2 / m) * |h| := by gcongr
      _ = 2 * |h| * (1 / m) := by ring
      _ ≤ 2 * |h| * m ^ (-(7 / 8 : ℝ)) := by gcongr
  have hpiece1 : ‖(e1 - 1) * (1 / d1 - 1 / d2)‖ ≤
      2 * |h| * m ^ (-(7 / 8 : ℝ)) +
        if N ≤ n then 4 / (Real.pi * (N : ℝ) * m ^ 2) else 0 := by
    rw [norm_mul, hd_diff_norm]
    by_cases hNn : N ≤ n
    · simp only [hNn, ↓reduceIte]
      have he1_le2 : ‖e1 - 1‖ ≤ 2 := by
        calc ‖e1 - 1‖ ≤ ‖e1‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
          _ = 2 := by dsimp only [e1]; rw [Complex.norm_exp_ofReal_mul_I, norm_one]; norm_num
      have hN_le_m1 : (N : ℝ) ≤ m + 1 := by
        have : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hNn
        dsimp only [m]; linarith
      have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
      have hsub_le : ‖e1 - 1‖ * ((2 * m + 1) / (Real.pi * m ^ 2 * (m + 1) ^ 2)) ≤
          4 / (Real.pi * (N : ℝ) * m ^ 2) := by
        calc ‖e1 - 1‖ * ((2 * m + 1) / (Real.pi * m ^ 2 * (m + 1) ^ 2))
            ≤ 2 * ((2 * (m + 1)) / (Real.pi * m ^ 2 * (m + 1) ^ 2)) := by
              gcongr; linarith
          _ = 4 / (Real.pi * (m + 1) * m ^ 2) := by field_simp [Real.pi_ne_zero]; ring
          _ ≤ 4 / (Real.pi * (N : ℝ) * m ^ 2) := by gcongr
      linarith [show 0 ≤ 2 * |h| * m ^ (-(7 / 8 : ℝ)) by positivity]
    · simp only [hNn, ↓reduceIte, add_zero]
      have he1_le : ‖e1 - 1‖ ≤ Real.pi * m ^ 2 * |h| := by
        have he1' : e1 = Complex.exp (Complex.I * ((Real.pi * m ^ 2 * h : ℝ) : ℂ)) := by
          dsimp only [e1]; rw [mul_comm]
        rw [he1']
        calc ‖Complex.exp (Complex.I * ((Real.pi * m ^ 2 * h : ℝ) : ℂ)) - 1‖
            ≤ ‖Real.pi * m ^ 2 * h‖ := Real.norm_exp_I_mul_ofReal_sub_one_le
          _ = Real.pi * m ^ 2 * |h| := by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
      calc ‖e1 - 1‖ * ((2 * m + 1) / (Real.pi * m ^ 2 * (m + 1) ^ 2))
          ≤ (Real.pi * m ^ 2 * |h|) * ((2 * m + 1) / (Real.pi * m ^ 2 * (m + 1) ^ 2)) := by gcongr
        _ = ((2 * m + 1) / (m + 1) ^ 2) * |h| := by field_simp [Real.pi_ne_zero]
        _ ≤ (2 / m) * |h| := by gcongr
        _ = 2 * |h| * (1 / m) := by ring
        _ ≤ 2 * |h| * m ^ (-(7 / 8 : ℝ)) := by gcongr
  rw [hdecomp]
  calc ‖(e1 - 1) * (1 / d1 - 1 / d2) + (e1 - e2) / d2‖
      ≤ ‖(e1 - 1) * (1 / d1 - 1 / d2)‖ + ‖(e1 - e2) / d2‖ := norm_add_le _ _
    _ ≤ (2 * |h| * m ^ (-(7 / 8 : ℝ)) +
          if N ≤ n then 4 / (Real.pi * (N : ℝ) * m ^ 2) else 0) +
          2 * |h| * m ^ (-(7 / 8 : ℝ)) := add_le_add hpiece1 hpiece2
    _ = 4 * |h| * m ^ (-(7 / 8 : ℝ)) +
          if N ≤ n then 4 / (Real.pi * (N : ℝ) * m ^ 2) else 0 := by ring

private lemma norm_abel_sum_phiDiffFactor_le {p : ℤ} {q M N : ℕ} (hq : 1 ≤ q) (hp : Odd p)
    (hq_odd : Odd (q : ℤ)) {h : ℝ} (hh : |h| ≤ 1) (hM1 : 1 ≤ M) (hN1 : 1 ≤ N)
    (hM_inv : 1 / (M : ℝ) ≤ 2 * |h|) (hN_inv_sq : 1 / (N : ℝ) ^ 2 ≤ 4 * |h|)
    (habs_le_rpow : |h| ≤ |h| ^ (7 / 8 : ℝ))
    (hM_rpow : |h| * (M : ℝ) ^ (1 / 8 : ℝ) ≤ |h| ^ (7 / 8 : ℝ)) :
    ‖∑ n ∈ Finset.range M, phiDiffFactor h n * oddExpTerm p q n‖ ≤
      81 * (q : ℝ) * |h| ^ (7 / 8 : ℝ) := by
  let S : ℕ → ℂ := fun m ↦ ∑ n ∈ Finset.range m, oddExpTerm p q n
  have hS_bound : ∀ m : ℕ, ‖S m‖ ≤ 2 * (q : ℝ) := norm_sum_oddExpTerm_le hq hp hq_odd
  have hby_parts : ∑ n ∈ Finset.range M, phiDiffFactor h n * oddExpTerm p q n =
      phiDiffFactor h (M - 1) * S M -
        ∑ n ∈ Finset.range (M - 1),
          (phiDiffFactor h (n + 1) - phiDiffFactor h n) * S (n + 1) := by
    simpa only [smul_eq_mul] using
      Finset.sum_range_by_parts (phiDiffFactor h) (oddExpTerm p q) M
  have hbd_norm : ‖phiDiffFactor h (M - 1) * S M‖ ≤ 6 * (q : ℝ) * |h| ^ (7 / 8 : ℝ) := by
    rw [norm_mul]
    have hM_sub : ((M - 1 : ℕ) : ℝ) + 1 = (M : ℝ) := by exact_mod_cast Nat.sub_add_cancel hM1
    have hphi_M : ‖phiDiffFactor h (M - 1)‖ ≤ 2 / (Real.pi * (M : ℝ) ^ 2) := by
      simpa only [hM_sub] using norm_phiDiffFactor_le h (M - 1)
    have h1_M_sq : (1 / (M : ℝ)) ^ 2 ≤ 4 * |h| ^ 2 := by
      calc (1 / (M : ℝ)) ^ 2 ≤ (2 * |h|) ^ 2 := by gcongr
        _ = 4 * |h| ^ 2 := by ring
    have hsq_le : |h| ^ 2 ≤ |h| ^ (7 / 8 : ℝ) :=
      (by nlinarith [abs_nonneg h, hh] : |h| ^ 2 ≤ |h|).trans habs_le_rpow
    have h16pi : 16 / Real.pi ≤ 6 := by rw [div_le_iff₀ Real.pi_pos]; linarith [Real.pi_gt_three]
    calc ‖phiDiffFactor h (M - 1)‖ * ‖S M‖
        ≤ (2 / (Real.pi * (M : ℝ) ^ 2)) * (2 * (q : ℝ)) :=
          mul_le_mul hphi_M (hS_bound M) (norm_nonneg _) (by positivity)
      _ = (4 / Real.pi) * (q : ℝ) * (1 / (M : ℝ)) ^ 2 := by ring
      _ ≤ (4 / Real.pi) * (q : ℝ) * (4 * |h| ^ 2) := by gcongr
      _ = (16 / Real.pi) * (q : ℝ) * |h| ^ 2 := by ring
      _ ≤ 6 * (q : ℝ) * |h| ^ (7 / 8 : ℝ) := by gcongr
  have hsum_diffs :
      ‖∑ n ∈ Finset.range (M - 1),
          (phiDiffFactor h (n + 1) - phiDiffFactor h n) * S (n + 1)‖ ≤
        75 * (q : ℝ) * |h| ^ (7 / 8 : ℝ) := by
    have hrpow_sum : ∑ n ∈ Finset.range (M - 1),
        4 * |h| * ((n : ℝ) + 1) ^ (-(7 / 8 : ℝ)) ≤ 32 * |h| ^ (7 / 8 : ℝ) := by
      have hsub_sum : ∑ n ∈ Finset.range (M - 1), ((n : ℝ) + 1) ^ (-(7 / 8 : ℝ)) ≤
          ∑ n ∈ Finset.range M, ((n : ℝ) + 1) ^ (-(7 / 8 : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.sub_le M 1))
          fun _ _ _ ↦ by positivity
      calc ∑ n ∈ Finset.range (M - 1), 4 * |h| * ((n : ℝ) + 1) ^ (-(7 / 8 : ℝ))
          = 4 * |h| * ∑ n ∈ Finset.range (M - 1), ((n : ℝ) + 1) ^ (-(7 / 8 : ℝ)) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ 4 * |h| * (8 * (M : ℝ) ^ (1 / 8 : ℝ)) := by
            gcongr; exact hsub_sum.trans (sum_inv_rpow_seven_eighths_le M)
        _ = 32 * (|h| * (M : ℝ) ^ (1 / 8 : ℝ)) := by ring
        _ ≤ 32 * |h| ^ (7 / 8 : ℝ) := by gcongr
    have hinv_sum : (∑ n ∈ Finset.range (M - 1),
        if N ≤ n then 4 / (Real.pi * (N : ℝ) * ((n : ℝ) + 1) ^ 2) else 0) ≤
        4 / (Real.pi * (N : ℝ) ^ 2) := by
      rw [← Finset.sum_filter]
      have hsub : (Finset.range (M - 1)).filter (fun n ↦ N ≤ n) ⊆ Finset.Ico N (N + M) :=
        fun n hn ↦ Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hn).2,
          by have := Finset.mem_range.mp (Finset.mem_filter.mp hn).1; omega⟩
      calc ∑ n ∈ (Finset.range (M - 1)).filter (fun n ↦ N ≤ n),
              4 / (Real.pi * (N : ℝ) * ((n : ℝ) + 1) ^ 2)
          ≤ ∑ n ∈ Finset.Ico N (N + M),
              4 / (Real.pi * (N : ℝ) * ((n : ℝ) + 1) ^ 2) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
        _ = (4 / (Real.pi * (N : ℝ))) *
              ∑ k ∈ Finset.range M, (1 : ℝ) / ((N + k + 1 : ℝ) ^ 2) := by
            rw [Finset.sum_Ico_eq_sum_range, add_tsub_cancel_left, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            simp only [Nat.cast_add]
            rw [div_mul_div_comm, mul_one, mul_assoc, add_assoc]
        _ ≤ (4 / (Real.pi * (N : ℝ))) * (1 / (N : ℝ)) := by
            gcongr; exact sum_one_div_add_sq_le N M hN1
        _ = 4 / (Real.pi * (N : ℝ) ^ 2) := by ring
    have h32pi : 32 / Real.pi ≤ 11 := by rw [div_le_iff₀ Real.pi_pos]; linarith [Real.pi_gt_three]
    have hinv_le : 2 * (q : ℝ) * (4 / (Real.pi * (N : ℝ) ^ 2)) ≤
        11 * (q : ℝ) * |h| ^ (7 / 8 : ℝ) :=
      calc 2 * (q : ℝ) * (4 / (Real.pi * (N : ℝ) ^ 2))
          = (8 / Real.pi) * (q : ℝ) * (1 / (N : ℝ) ^ 2) := by ring
        _ ≤ (8 / Real.pi) * (q : ℝ) * (4 * |h|) := by gcongr
        _ = (32 / Real.pi) * (q : ℝ) * |h| := by ring
        _ ≤ 11 * (q : ℝ) * |h| ^ (7 / 8 : ℝ) := by gcongr
    calc ‖∑ n ∈ Finset.range (M - 1),
            (phiDiffFactor h (n + 1) - phiDiffFactor h n) * S (n + 1)‖
        ≤ ∑ n ∈ Finset.range (M - 1),
            ‖(phiDiffFactor h (n + 1) - phiDiffFactor h n) * S (n + 1)‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.range (M - 1), 2 * (q : ℝ) * (4 * |h| * ((n : ℝ) + 1) ^ (-(7 / 8 : ℝ)) +
              if N ≤ n then 4 / (Real.pi * (N : ℝ) * ((n : ℝ) + 1) ^ 2) else 0) :=
          Finset.sum_le_sum fun n _ ↦ by
            rw [norm_mul, mul_comm (2 * (q : ℝ))]
            exact mul_le_mul (norm_phiDiffFactor_sub_le h hN1 n) (hS_bound (n + 1))
              (norm_nonneg _) (by positivity)
      _ = 2 * (q : ℝ) * ((∑ n ∈ Finset.range (M - 1),
              4 * |h| * ((n : ℝ) + 1) ^ (-(7 / 8 : ℝ))) + ∑ n ∈ Finset.range (M - 1),
              if N ≤ n then 4 / (Real.pi * (N : ℝ) * ((n : ℝ) + 1) ^ 2) else 0) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ 2 * (q : ℝ) * (32 * |h| ^ (7 / 8 : ℝ) + 4 / (Real.pi * (N : ℝ) ^ 2)) := by gcongr
      _ ≤ 75 * (q : ℝ) * |h| ^ (7 / 8 : ℝ) := by linarith
  calc ‖∑ n ∈ Finset.range M, phiDiffFactor h n * oddExpTerm p q n‖
      = ‖phiDiffFactor h (M - 1) * S M - ∑ n ∈ Finset.range (M - 1),
            (phiDiffFactor h (n + 1) - phiDiffFactor h n) * S (n + 1)‖ := by rw [hby_parts]
    _ ≤ ‖phiDiffFactor h (M - 1) * S M‖ + ‖∑ n ∈ Finset.range (M - 1),
            (phiDiffFactor h (n + 1) - phiDiffFactor h n) * S (n + 1)‖ := norm_sub_le _ _
    _ ≤ 81 * (q : ℝ) * |h| ^ (7 / 8 : ℝ) := by linarith

/-- Odd/odd Abel-summation increment bound for `riemannPhi`: whenever `1 ≤ q`, `Odd p`,
`Odd (q : ℤ)`, and `|h| ≤ 1`,
`‖riemannPhi (p / q + h) - riemannPhi (p / q)‖ ≤ 100 * q * |h| ^ (7 / 8)`. -/
theorem norm_riemannPhi_rat_add_sub_le {p : ℤ} {q : ℕ} (hq : 1 ≤ q)
    (hp : Odd p) (hq_odd : Odd (q : ℤ)) {h : ℝ} (hh : |h| ≤ 1) :
    ‖riemannPhi ((p : ℝ) / (q : ℝ) + h) - riemannPhi ((p : ℝ) / (q : ℝ))‖ ≤
      100 * (q : ℝ) * |h| ^ (7 / 8 : ℝ) := by
  by_cases hh0 : h = 0
  · simp [hh0, Real.zero_rpow (by norm_num : (7 / 8 : ℝ) ≠ 0)]
  have habs_pos : 0 < |h| := abs_pos.mpr hh0
  have hq1_le : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hinv_ge1 : 1 ≤ |h|⁻¹ := by rw [inv_eq_one_div, one_le_div habs_pos]; exact hh
  let M : ℕ := Nat.floor |h|⁻¹
  have hM1 : 1 ≤ M := Nat.floor_pos.mpr hinv_ge1
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hM_le : (M : ℝ) ≤ |h|⁻¹ := Nat.floor_le (by positivity)
  have hM_inv : 1 / (M : ℝ) < 2 * |h| := by
    have hM2 : |h|⁻¹ < 2 * (M : ℝ) := by
      have h1 : |h|⁻¹ < (M : ℝ) + 1 := Nat.lt_floor_add_one _
      have h2 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
      linarith
    rw [div_lt_iff₀ hM_pos]
    have := mul_lt_mul_of_pos_right hM2 habs_pos
    rw [inv_mul_cancel₀ habs_pos.ne'] at this; linarith
  let N : ℕ := Nat.floor (Real.sqrt |h|⁻¹)
  have hN1 : 1 ≤ N := Nat.floor_pos.mpr (Real.one_le_sqrt.mpr hinv_ge1)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN_inv_sq : 1 / (N : ℝ) ^ 2 < 4 * |h| := by
    have hlt : Real.sqrt |h|⁻¹ < 2 * (N : ℝ) := by
      have h1 : Real.sqrt |h|⁻¹ < (N : ℝ) + 1 := Nat.lt_floor_add_one _
      have h2 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
      linarith
    have hsq : |h|⁻¹ < (2 * (N : ℝ)) ^ 2 := by
      calc |h|⁻¹ = (Real.sqrt |h|⁻¹) ^ 2 := (Real.sq_sqrt (by positivity)).symm
        _ < (2 * (N : ℝ)) ^ 2 := by gcongr
    rw [div_lt_iff₀ (by positivity)]
    have := mul_lt_mul_of_pos_right hsq habs_pos
    rw [inv_mul_cancel₀ habs_pos.ne'] at this; linarith
  have habs_le_rpow : |h| ≤ |h| ^ (7 / 8 : ℝ) := by
    have h1 : |h| ^ (1 / 8 : ℝ) ≤ 1 := Real.rpow_le_one habs_pos.le hh (by norm_num)
    calc |h| = |h| ^ (1 / 8 : ℝ) * |h| ^ (7 / 8 : ℝ) := by
          rw [← Real.rpow_add habs_pos]; norm_num
      _ ≤ 1 * |h| ^ (7 / 8 : ℝ) := by gcongr
      _ = |h| ^ (7 / 8 : ℝ) := one_mul _
  have hM_rpow : |h| * (M : ℝ) ^ (1 / 8 : ℝ) ≤ |h| ^ (7 / 8 : ℝ) := by
    have h1 : (M : ℝ) ^ (1 / 8 : ℝ) ≤ |h| ^ (-(1 / 8 : ℝ)) := by
      rw [Real.rpow_neg habs_pos.le, ← Real.inv_rpow habs_pos.le]
      exact Real.rpow_le_rpow hM_pos.le hM_le (by norm_num)
    calc |h| * (M : ℝ) ^ (1 / 8 : ℝ) ≤ |h| * |h| ^ (-(1 / 8 : ℝ)) := by gcongr
      _ = |h| ^ (7 / 8 : ℝ) := by
          nth_rw 1 [← Real.rpow_one |h|]; rw [← Real.rpow_add habs_pos]; norm_num
  have hprod_eq : ∀ n : ℕ,
      Complex.exp (Real.pi * Complex.I * ((n + 1 : ℝ) ^ 2) * (((p : ℝ) / (q : ℝ) + h : ℝ) : ℂ)) /
          (Real.pi * Complex.I * ((n + 1 : ℝ) ^ 2)) -
        Complex.exp (Real.pi * Complex.I * ((n + 1 : ℝ) ^ 2) * (((p : ℝ) / (q : ℝ) : ℝ) : ℂ)) /
          (Real.pi * Complex.I * ((n + 1 : ℝ) ^ 2)) =
        phiDiffFactor h n * oddExpTerm p q n := fun n ↦ by
    rw [phiDiffFactor]
    have he_pq : oddExpTerm p q n =
        Complex.exp (Real.pi * Complex.I * ((n + 1 : ℝ) ^ 2) * (((p : ℝ) / (q : ℝ) : ℝ) : ℂ)) := by
      rw [oddExpTerm]; congr 2; push_cast; rfl
    have hadd_exp :
        Complex.exp (Real.pi * Complex.I * ((n + 1 : ℝ) ^ 2) * (((p : ℝ) / (q : ℝ) + h : ℝ) : ℂ)) =
          Complex.exp (Real.pi * Complex.I * ((n + 1 : ℝ) ^ 2) * (h : ℂ)) *
            Complex.exp (Real.pi * Complex.I * ((n + 1 : ℝ) ^ 2) *
              (((p : ℝ) / (q : ℝ) : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [he_pq, hadd_exp]
    ring
  have hs1 := summable_riemannPhi_term ((p : ℝ) / (q : ℝ) + h)
  have hs2 := summable_riemannPhi_term ((p : ℝ) / (q : ℝ))
  have hs_diff : Summable fun n : ℕ ↦ phiDiffFactor h n * oddExpTerm p q n :=
    (hs1.sub hs2).congr hprod_eq
  have hphi_sub : riemannPhi ((p : ℝ) / (q : ℝ) + h) - riemannPhi ((p : ℝ) / (q : ℝ)) =
      (∑ n ∈ Finset.range M, phiDiffFactor h n * oddExpTerm p q n) +
        ∑' k : ℕ, phiDiffFactor h (M + k) * oddExpTerm p q (M + k) := by
    rw [riemannPhi_def, riemannPhi_def, ← hs1.tsum_sub hs2]
    change (∑' n : ℕ, (Complex.exp (Real.pi * Complex.I * ((n + 1 : ℝ) ^ 2) *
          (((p : ℝ) / (q : ℝ) + h : ℝ) : ℂ)) / (Real.pi * Complex.I * ((n + 1 : ℝ) ^ 2)) -
        Complex.exp (Real.pi * Complex.I * ((n + 1 : ℝ) ^ 2) * (((p : ℝ) / (q : ℝ) : ℝ) : ℂ)) /
          (Real.pi * Complex.I * ((n + 1 : ℝ) ^ 2)))) = _
    rw [tsum_congr hprod_eq, ← hs_diff.sum_add_tsum_nat_add M]
    congr 1; exact tsum_congr fun k ↦ by rw [add_comm M k]
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have htail_norm :
      ‖∑' k : ℕ, phiDiffFactor h (M + k) * oddExpTerm p q (M + k)‖ ≤
        2 * (q : ℝ) * |h| ^ (7 / 8 : ℝ) := by
    have hnorm_sum : Summable fun k : ℕ ↦ ‖phiDiffFactor h (M + k) * oddExpTerm p q (M + k)‖ :=
      (((summable_nat_add_iff M).mpr hs_diff).congr fun k ↦ by simp [add_comm k M]).norm
    have hbound_sum : Summable fun k : ℕ ↦ (2 / Real.pi) * (1 / ((M + k + 1 : ℝ) ^ 2)) :=
      (((summable_nat_add_iff M).mpr summable_one_div_add_sq).congr
        fun k ↦ by push_cast; ring_nf).mul_left _
    have hle : ∀ k : ℕ, ‖phiDiffFactor h (M + k) * oddExpTerm p q (M + k)‖ ≤
        (2 / Real.pi) * (1 / ((M + k + 1 : ℝ) ^ 2)) := fun k ↦ by
      rw [norm_mul, norm_oddExpTerm_eq_one, mul_one]
      have hb : ‖phiDiffFactor h (M + k)‖ ≤ 2 / (Real.pi * ((M + k + 1 : ℝ) ^ 2)) := by
        simpa only [Nat.cast_add, Nat.cast_one] using norm_phiDiffFactor_le h (M + k)
      exact hb.trans_eq (by rw [← div_div, div_eq_mul_one_div])
    have h4pi : 4 / Real.pi ≤ 2 := by rw [div_le_iff₀ Real.pi_pos]; linarith
    calc ‖∑' k : ℕ, phiDiffFactor h (M + k) * oddExpTerm p q (M + k)‖
        ≤ ∑' k : ℕ, ‖phiDiffFactor h (M + k) * oddExpTerm p q (M + k)‖ :=
          norm_tsum_le_tsum_norm hnorm_sum
      _ ≤ ∑' k : ℕ, (2 / Real.pi) * (1 / ((M + k + 1 : ℝ) ^ 2)) :=
          hnorm_sum.tsum_le_tsum hle hbound_sum
      _ = (2 / Real.pi) * ∑' k : ℕ, (1 : ℝ) / ((M + k + 1 : ℝ) ^ 2) := tsum_mul_left
      _ ≤ (2 / Real.pi) * (1 / (M : ℝ)) :=
          mul_le_mul_of_nonneg_left (tsum_one_div_add_sq_le M hM1) (by positivity)
      _ ≤ (2 / Real.pi) * (2 * |h|) := by gcongr
      _ = (4 / Real.pi) * |h| := by ring
      _ ≤ 2 * |h| := by gcongr
      _ ≤ 2 * (q : ℝ) * |h| := by nlinarith [hq1_le, habs_pos.le]
      _ ≤ 2 * (q : ℝ) * |h| ^ (7 / 8 : ℝ) := by gcongr
  have habel_sum := norm_abel_sum_phiDiffFactor_le hq hp hq_odd hh hM1 hN1
    hM_inv.le hN_inv_sq.le habs_le_rpow hM_rpow
  calc ‖riemannPhi ((p : ℝ) / (q : ℝ) + h) - riemannPhi ((p : ℝ) / (q : ℝ))‖
      = ‖(∑ n ∈ Finset.range M, phiDiffFactor h n * oddExpTerm p q n) +
          ∑' k : ℕ, phiDiffFactor h (M + k) * oddExpTerm p q (M + k)‖ := by rw [hphi_sub]
    _ ≤ ‖∑ n ∈ Finset.range M, phiDiffFactor h n * oddExpTerm p q n‖ +
          ‖∑' k : ℕ, phiDiffFactor h (M + k) * oddExpTerm p q (M + k)‖ := norm_add_le _ _
    _ ≤ 100 * (q : ℝ) * |h| ^ (7 / 8 : ℝ) := by
        linarith [habel_sum, htail_norm, show 0 ≤ (q : ℝ) * |h| ^ (7 / 8 : ℝ) by positivity]

/-- At `oddDenomLiouville`, arbitrarily small nonzero increments `h` satisfy
`‖riemannPhi (oddDenomLiouville + h) - riemannPhi oddDenomLiouville‖ < ε * |h| ^ (3 / 4)`. -/
theorem exists_lt_eHolderQuotient_riemannPhi_oddDenomLiouville :
    ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ →
      ∃ h : ℝ, 0 < |h| ∧ |h| < δ ∧
        ‖riemannPhi (oddDenomLiouville + h) - riemannPhi oddDenomLiouville‖ <
          ε * |h| ^ (3 / 4 : ℝ) := by
  intro ε hε δ hδ
  have hK_ge : ∀ K : ℕ, K ≤ liouvilleApproxDen K := fun K ↦ by
    rw [liouvilleApproxDen]
    exact (nat_lt_pow (by norm_num) K).le.trans
      (Nat.pow_le_pow_right (by norm_num) (nat_lt_pow (by norm_num) K).le)
  obtain ⟨K1, hK1⟩ := exists_nat_one_div_lt (div_pos hδ (by norm_num : (0 : ℝ) < 3))
  obtain ⟨K2, hK2⟩ := exists_nat_one_div_lt (div_pos hε (by norm_num : (0 : ℝ) < 200))
  let K : ℕ := max K1 K2 + 1
  have hK1_lt : 1 / (liouvilleApproxDen K : ℝ) < δ / 3 :=
    (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast (by omega : K1 + 1 ≤ K).trans (hK_ge K))).trans_lt hK1
  have hK2_lt : 1 / (liouvilleApproxDen K : ℝ) < ε / 200 :=
    (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast (by omega : K2 + 1 ≤ K).trans (hK_ge K))).trans_lt hK2
  have hKδ : (3 : ℝ) / (liouvilleApproxDen K : ℝ) < δ :=
    by linarith [show (3 : ℝ) / (liouvilleApproxDen K : ℝ) =
      3 * (1 / (liouvilleApproxDen K : ℝ)) by ring]
  have hKε : (200 : ℝ) / (liouvilleApproxDen K : ℝ) < ε := by
    linarith [show (200 : ℝ) / (liouvilleApproxDen K : ℝ) =
      200 * (1 / (liouvilleApproxDen K : ℝ)) by ring]
  let pK : ℤ := liouvilleApproxNum K
  let qK : ℕ := liouvilleApproxDen K
  let rK : ℝ := liouvilleRemainder K
  let h : ℝ := -rK
  have hrK_pos : 0 < rK := liouvilleRemainder_pos K
  have hrK_le : rK ≤ 3 / (qK : ℝ) ^ 16 := liouvilleRemainder_le K
  have hqK_ge1 : 1 ≤ qK := liouvilleApproxDen_pos K
  have hqK_pos : (0 : ℝ) < (qK : ℝ) := by exact_mod_cast hqK_ge1
  have habs_h : |h| = rK := by dsimp only [h]; rw [abs_neg, abs_of_pos hrK_pos]
  have hh_lt_δ : |h| < δ := by
    have hqK_pow : (qK : ℝ) ≤ (qK : ℝ) ^ 16 :=
      le_self_pow₀ (by exact_mod_cast hqK_ge1) (by norm_num)
    exact habs_h ▸ (hrK_le.trans (by gcongr)).trans_lt hKδ
  have hx_eq : oddDenomLiouville = (pK : ℝ) / (qK : ℝ) + rK :=
    oddDenomLiouville_eq_add_remainder K
  have hxh_eq : oddDenomLiouville + h = (pK : ℝ) / (qK : ℝ) := by
    rw [hx_eq]; dsimp only [h]; ring
  have habel := norm_riemannPhi_rat_add_sub_le hqK_ge1 (odd_liouvilleApproxNum K)
    (odd_liouvilleApproxDen K) (by rw [abs_of_pos hrK_pos]; exact liouvilleRemainder_le_one K)
  have hnorm_le : ‖riemannPhi (oddDenomLiouville + h) - riemannPhi oddDenomLiouville‖ ≤
      100 * (qK : ℝ) * rK ^ (7 / 8 : ℝ) := by
    rw [hxh_eq, hx_eq, norm_sub_rev]
    simpa only [abs_of_pos hrK_pos] using habel
  have hrK_oct : rK ^ (1 / 8 : ℝ) ≤ 3 ^ (1 / 8 : ℝ) / (qK : ℝ) ^ 2 :=
    calc rK ^ (1 / 8 : ℝ) ≤ (3 / (qK : ℝ) ^ 16) ^ (1 / 8 : ℝ) :=
          Real.rpow_le_rpow hrK_pos.le hrK_le (by norm_num)
      _ = 3 ^ (1 / 8 : ℝ) / ((qK : ℝ) ^ 16) ^ (1 / 8 : ℝ) :=
          Real.div_rpow (by norm_num) (by positivity) _
      _ = 3 ^ (1 / 8 : ℝ) / (qK : ℝ) ^ 2 := by
          congr 1; rw [← Real.rpow_natCast, ← Real.rpow_mul hqK_pos.le]; norm_num
  have h3_oct : (3 : ℝ) ^ (1 / 8 : ℝ) < 2 := by
    rw [← Real.rpow_lt_rpow_iff (by positivity) (by positivity) (by norm_num : (0 : ℝ) < 8),
      ← Real.rpow_mul (by norm_num)]
    norm_num
  have hr34_pos : 0 < rK ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hrK_pos _
  have hfinal : ‖riemannPhi (oddDenomLiouville + h) - riemannPhi oddDenomLiouville‖ <
      ε * |h| ^ (3 / 4 : ℝ) :=
    calc ‖riemannPhi (oddDenomLiouville + h) - riemannPhi oddDenomLiouville‖
        ≤ 100 * (qK : ℝ) * rK ^ (7 / 8 : ℝ) := hnorm_le
      _ = 100 * (qK : ℝ) * rK ^ (1 / 8 : ℝ) * rK ^ (3 / 4 : ℝ) := by
          rw [show (7 / 8 : ℝ) = 1 / 8 + 3 / 4 by norm_num, Real.rpow_add hrK_pos]; ring
      _ ≤ 100 * (qK : ℝ) * (3 ^ (1 / 8 : ℝ) / (qK : ℝ) ^ 2) * rK ^ (3 / 4 : ℝ) := by gcongr
      _ = (100 * 3 ^ (1 / 8 : ℝ) / (qK : ℝ)) * rK ^ (3 / 4 : ℝ) := by field_simp [hqK_pos.ne']
      _ < (200 / (qK : ℝ)) * rK ^ (3 / 4 : ℝ) :=
          mul_lt_mul_of_pos_right (by gcongr; linarith) hr34_pos
      _ < ε * rK ^ (3 / 4 : ℝ) := mul_lt_mul_of_pos_right hKε hr34_pos
      _ = ε * |h| ^ (3 / 4 : ℝ) := by rw [habs_h]
  exact ⟨h, by rwa [habs_h], hh_lt_δ, hfinal⟩

/-- At `oddDenomLiouville`, the `3/4`-Hölder difference quotient of `riemannPhi` has `liminf`
equal to `0` as `h → 0` (`h ≠ 0`). -/
theorem liminf_eHolderQuotient_riemannPhi_eq_zero_of_oddDenomLiouville :
    Filter.liminf (eHolderQuotient riemannPhi (3 / 4) oddDenomLiouville)
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) = 0 := by
  by_contra hne
  have hb : 0 < Filter.liminf (eHolderQuotient riemannPhi (3 / 4) oddDenomLiouville)
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) := pos_iff_ne_zero.mpr hne
  obtain ⟨y, hy0, hy_lt⟩ := exists_between hb
  let c : ℝ := y.toReal
  have hc0 : 0 < c := ENNReal.toReal_pos hy0.ne' hy_lt.ne_top
  have hy_eq : ENNReal.ofReal c = y := ENNReal.ofReal_toReal hy_lt.ne_top
  have hfreq : ∃ᶠ h in nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ,
      eHolderQuotient riemannPhi (3 / 4) oddDenomLiouville h ≤ ENNReal.ofReal c := by
    have hbasis : (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ).HasBasis
        (fun δ : ℝ ↦ 0 < δ) (fun δ ↦ Metric.ball 0 δ ∩ {(0 : ℝ)}ᶜ) :=
      Metric.nhds_basis_ball.inf_principal _
    rw [hbasis.frequently_iff]
    intro δ hδ
    obtain ⟨h, hh0, hhδ, hlt⟩ :=
      exists_lt_eHolderQuotient_riemannPhi_oddDenomLiouville c hc0 δ hδ
    refine ⟨h, ⟨by simpa [Metric.mem_ball, dist_zero_right] using hhδ,
      Set.mem_compl_singleton_iff.mpr (abs_pos.mp hh0)⟩, ?_⟩
    have hpow_pos : 0 < |h| ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hh0 _
    have hden0 : ENNReal.ofReal (|h| ^ (3 / 4 : ℝ)) ≠ 0 := (ENNReal.ofReal_pos.mpr hpow_pos).ne'
    have hdenT : ENNReal.ofReal (|h| ^ (3 / 4 : ℝ)) ≠ ⊤ := ENNReal.ofReal_ne_top
    rw [eHolderQuotient_def, ENNReal.div_le_iff_le_mul (Or.inl hden0) (Or.inl hdenT),
      ← ENNReal.ofReal_mul hc0.le, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal hlt.le
  have hle := Filter.liminf_le_of_frequently_le' hfreq
  rw [hy_eq] at hle
  exact (lt_of_lt_of_le hy_lt hle).false

/-- Explicit negation of `0 < Filter.liminf (eHolderQuotient riemannPhi (3 / 4) x) ...`
at `x = oddDenomLiouville`. -/
theorem not_liminf_eHolderQuotient_riemannPhi_pos_of_oddDenomLiouville :
    ¬ (0 < Filter.liminf (eHolderQuotient riemannPhi (3 / 4) oddDenomLiouville)
      (nhdsWithin 0 {(0 : ℝ)}ᶜ)) := by
  rw [liminf_eHolderQuotient_riemannPhi_eq_zero_of_oddDenomLiouville]
  exact lt_irrefl 0

/-- There exists an irrational `x : ℝ` at which the `3/4`-Hölder difference quotient of
`riemannPhi` has `liminf = 0` as `h → 0` (`h ≠ 0`), refuting a strict `liminf > 0` bound on
all irrationals. -/
theorem exists_irrational_liminf_eHolderQuotient_riemannPhi_eq_zero :
    ∃ x : ℝ, Irrational x ∧
      Filter.liminf (eHolderQuotient riemannPhi (3 / 4) x) (nhdsWithin 0 {(0 : ℝ)}ᶜ) = 0 :=
  ⟨oddDenomLiouville, irrational_oddDenomLiouville,
    liminf_eHolderQuotient_riemannPhi_eq_zero_of_oddDenomLiouville⟩

end LiouvilleCounterexample

/-! ### Part 2: Counterexamples to Section 2 shift invariance `(2.1)` and dilation `(2.2)` -/

section ShiftDilationCounterexamples

/-- Continuous `2`-periodic test function $f(x) = \sin(\pi x)$ into `ℂ`. -/
noncomputable def sinPi (x : ℝ) : ℂ := (Real.sin (Real.pi * x) : ℂ)

/-- Explicit unfolding of `sinPi`. -/
theorem sinPi_def (x : ℝ) : sinPi x = (Real.sin (Real.pi * x) : ℂ) := by rfl

/-- `sinPi` is continuous on `ℝ`. -/
theorem continuous_sinPi : Continuous sinPi := by
  rw [show sinPi = fun x ↦ (Real.sin (Real.pi * x) : ℂ) from funext sinPi_def]; fun_prop

/-- `sinPi` is `2`-periodic on `ℝ`. -/
theorem periodic_sinPi : Function.Periodic sinPi 2 := fun x ↦ by
  simp only [sinPi_def]
  congr 1
  rw [show Real.pi * (x + 2) = Real.pi * x + 2 * Real.pi by ring, Real.sin_add_two_pi]

/-- Every affine precomposition `x ↦ sinPi (a * x + b)` has finite `p`-variation on `[0, 2]`
for `1 ≤ p`. -/
theorem hasFinitePVariationOn_sinPi_affine {p : ℝ} (hp : 1 ≤ p) (a b : ℝ) :
    HasFinitePVariationOn p (fun x ↦ sinPi (a * x + b)) (Set.Icc 0 2) := by
  let K : ℝ≥0 := ⟨|a * Real.pi|, abs_nonneg _⟩
  have hlip : LipschitzWith K (fun x : ℝ ↦ sinPi (a * x + b)) := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    simp only [sinPi_def, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs]
    have hsin := Real.lipschitzWith_sin.dist_le_mul (Real.pi * (a * x + b)) (Real.pi * (a * y + b))
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul] at hsin
    have hdiff : Real.pi * (a * x + b) - Real.pi * (a * y + b) = a * Real.pi * (x - y) := by ring
    rwa [hdiff, abs_mul] at hsin
  have hid : HasFinitePVariationOn p (id : ℝ → ℝ) (Set.Icc 0 2) := by
    rw [hasFinitePVariationOn_iff, ePVariationOn_id_Icc hp (by norm_num : (0 : ℝ) ≤ 2)]
    exact ENNReal.rpow_ne_top_of_nonneg (zero_le_one.trans hp) ENNReal.ofReal_ne_top
  exact hlip.hasFinitePVariationOn_comp (zero_le_one.trans hp) hid

/-- `sinPi` has finite `p`-variation on `[0, 2]` for every `1 ≤ p`. -/
theorem hasFinitePVariationOn_sinPi {p : ℝ} (hp : 1 ≤ p) :
    HasFinitePVariationOn p sinPi (Set.Icc 0 2) := by
  simpa only [one_mul, add_zero] using hasFinitePVariationOn_sinPi_affine hp 1 0

private lemma sinPiR_mono1 :
    MonotoneOn (fun x : ℝ ↦ Real.sin (Real.pi * x)) (Set.Icc 0 (1 / 2)) := fun x hx y hy hxy ↦
  Real.monotoneOn_sin ⟨by nlinarith [Real.pi_pos, hx.1], by nlinarith [Real.pi_pos, hx.2]⟩
    ⟨by nlinarith [Real.pi_pos, hy.1], by nlinarith [Real.pi_pos, hy.2]⟩
    (mul_le_mul_of_nonneg_left hxy Real.pi_pos.le)

private lemma sinPiR_anti :
    AntitoneOn (fun x : ℝ ↦ Real.sin (Real.pi * x)) (Set.Icc (1 / 2) (3 / 2)) := by
  intro x hx y hy hxy
  dsimp only
  have hsin_eq : ∀ z : ℝ, Real.sin (Real.pi * z) = -Real.sin (Real.pi * (z - 1)) := fun z ↦ by
    rw [show Real.pi * z = Real.pi * (z - 1) + Real.pi by ring, Real.sin_add_pi]
  rw [hsin_eq x, hsin_eq y, neg_le_neg_iff]
  exact Real.monotoneOn_sin
    ⟨by nlinarith [Real.pi_pos, hx.1], by nlinarith [Real.pi_pos, hx.2]⟩
    ⟨by nlinarith [Real.pi_pos, hy.1], by nlinarith [Real.pi_pos, hy.2]⟩
    (mul_le_mul_of_nonneg_left (sub_le_sub_right hxy 1) Real.pi_pos.le)

private lemma sinPiR_mono2 :
    MonotoneOn (fun x : ℝ ↦ Real.sin (Real.pi * x)) (Set.Icc (3 / 2) 2) := fun x hx y hy hxy ↦ by
  dsimp only
  have hsin_eq : ∀ z : ℝ, Real.sin (Real.pi * z) = Real.sin (Real.pi * (z - 2)) := fun z ↦ by
    rw [show Real.pi * z = Real.pi * (z - 2) + 2 * Real.pi by ring, Real.sin_add_two_pi]
  rw [hsin_eq x, hsin_eq y]
  exact Real.monotoneOn_sin
    ⟨by nlinarith [Real.pi_pos, hx.1], by nlinarith [Real.pi_pos, hx.2]⟩
    ⟨by nlinarith [Real.pi_pos, hy.1], by nlinarith [Real.pi_pos, hy.2]⟩
    (mul_le_mul_of_nonneg_left (sub_le_sub_right hxy 2) Real.pi_pos.le)

private lemma mono_le_of_step {h : ℕ → ℝ} {a b : ℕ}
    (hmono : ∀ i ∈ Finset.Ico a b, h i ≤ h (i + 1)) {k : ℕ} (hak : a ≤ k) (hkb : k ≤ b) :
    h a ≤ h k := by
  induction k with
  | zero => rw [show a = 0 by omega]
  | succ k ih =>
    rcases eq_or_lt_of_le hak with rfl | hlt
    · exact le_rfl
    · exact (ih (by omega) (by omega)).trans (hmono k (Finset.mem_Ico.mpr ⟨by omega, hkb⟩))

private lemma sum_Ico_abs_sub_rpow_le_of_mono {p : ℝ} (hp : 1 ≤ p) (h : ℕ → ℝ) {a b : ℕ}
    (hab : a ≤ b) (hmono : ∀ i ∈ Finset.Ico a b, h i ≤ h (i + 1)) :
    ∑ i ∈ Finset.Ico a b, |h (i + 1) - h i| ^ p ≤ (h b - h a) ^ p := by
  induction b with
  | zero => rw [show a = 0 by omega]; simp [Real.zero_rpow (by linarith : p ≠ 0)]
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp [Real.zero_rpow (by linarith : p ≠ 0)]
    · have hab' : a ≤ b := Nat.lt_succ_iff.mp hlt
      have ih' := ih hab' fun i hi ↦ hmono i (Finset.Ico_subset_Ico_right (Nat.le_succ b) hi)
      have hstep : h b ≤ h (b + 1) := hmono b (Finset.mem_Ico.mpr ⟨hab', Nat.lt_succ_self b⟩)
      have hnonneg : h a ≤ h b := mono_le_of_step hmono hab' (Nat.le_succ b)
      rw [Finset.sum_Ico_succ_top hab', abs_of_nonneg (sub_nonneg.mpr hstep)]
      calc (∑ i ∈ Finset.Ico a b, |h (i + 1) - h i| ^ p) + (h (b + 1) - h b) ^ p
          ≤ (h b - h a) ^ p + (h (b + 1) - h b) ^ p := add_le_add ih' le_rfl
        _ ≤ ((h b - h a) + (h (b + 1) - h b)) ^ p :=
            Real.add_rpow_le_rpow_add (sub_nonneg.mpr hnonneg) (sub_nonneg.mpr hstep) hp
        _ = (h (b + 1) - h a) ^ p := by ring_nf

private lemma sum_Ico_abs_sub_rpow_le_of_anti {p : ℝ} (hp : 1 ≤ p) (h : ℕ → ℝ) {a b : ℕ}
    (hab : a ≤ b) (hanti : ∀ i ∈ Finset.Ico a b, h (i + 1) ≤ h i) :
    ∑ i ∈ Finset.Ico a b, |h (i + 1) - h i| ^ p ≤ (h a - h b) ^ p := by
  have hsum := sum_Ico_abs_sub_rpow_le_of_mono hp (-h) hab fun i hi ↦ neg_le_neg (hanti i hi)
  simp only [Pi.neg_apply, sub_neg_eq_add] at hsum
  have hcongr : ∑ i ∈ Finset.Ico a b, |h (i + 1) - h i| ^ p =
      ∑ i ∈ Finset.Ico a b, |(-h (i + 1)) + h i| ^ p :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [show -h (i + 1) + h i = -(h (i + 1) - h i) by ring, abs_neg]
  rw [hcongr]
  simpa only [neg_add_eq_sub] using hsum

private lemma abs_sub_rpow_le_add_rpow {p x y : ℝ} (hp : 1 ≤ p) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |x - y| ^ p ≤ x ^ p + y ^ p := by
  have hmax : |x - y| ≤ max x y :=
    abs_le.mpr ⟨by linarith [le_max_right x y], by linarith [le_max_left x y]⟩
  refine (Real.rpow_le_rpow (abs_nonneg _) hmax (zero_le_one.trans hp)).trans ?_
  rcases le_total x y with hxy | hyx
  · rw [max_eq_right hxy]; exact le_add_of_nonneg_left (Real.rpow_nonneg hx p)
  · rw [max_eq_left hyx]; exact le_add_of_nonneg_right (Real.rpow_nonneg hy p)

private lemma filter_downward_eq_range {n : ℕ} {P : ℕ → Prop} [DecidablePred P]
    (hdown : ∀ i j, i ≤ j → j ≤ n → P j → P i) :
    (Finset.range (n + 1)).filter P =
      Finset.range (((Finset.range (n + 1)).filter P).card) := by
  let S : Finset ℕ := (Finset.range (n + 1)).filter P
  change S = Finset.range S.card
  by_cases hne : S.Nonempty
  · let m : ℕ := S.max' hne
    have hm_mem : m ∈ S := Finset.max'_mem S hne
    have hm_le : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hm_mem).1)
    have hSeq : S = Finset.range (m + 1) := by
      ext i; rw [Finset.mem_range, Nat.lt_succ_iff]
      exact ⟨fun hi ↦ Finset.le_max' S i hi, fun him ↦
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
          hdown i m him hm_le (Finset.mem_filter.mp hm_mem).2⟩⟩
    rw [hSeq, Finset.card_range]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Finset.range_zero]

private lemma sum_range_split_at {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) (f : ℕ → ℝ) :
    ∑ i ∈ Finset.range n, f i =
      (∑ i ∈ Finset.range (k - 1), f i) + f (k - 1) + ∑ i ∈ Finset.Ico k n, f i := by
  rw [← Nat.Ico_zero_eq_range, ← Finset.sum_Ico_consecutive f (Nat.zero_le k) hkn,
    Nat.Ico_zero_eq_range]
  nth_rw 1 [← Nat.sub_add_cancel hk1]
  rw [Finset.sum_range_succ]

private lemma sum_abs_sub_rpow_le_of_mono_anti {p : ℝ} (hp : 1 ≤ p) {g : ℝ → ℝ}
    {a c b M : ℝ} (hmono : MonotoneOn g (Set.Icc a c)) (hanti : AntitoneOn g (Set.Icc c b))
    (hleM : ∀ x ∈ Set.Icc a b, g x ≤ M) {n : ℕ} {u : ℕ → ℝ} (hu : MonotoneOn u (Set.Iic n))
    (hu_mem : ∀ i ≤ n, u i ∈ Set.Icc a b) :
    ∑ i ∈ Finset.range n, |g (u (i + 1)) - g (u i)| ^ p ≤
      (M - g (u 0)) ^ p + (M - g (u n)) ^ p := by
  let S : Finset ℕ := (Finset.range (n + 1)).filter (fun i ↦ u i ≤ c)
  have hS_eq : S = Finset.range S.card :=
    filter_downward_eq_range fun i j hij hjn hj ↦
      (hu (Set.mem_Iic.mpr (by omega)) (Set.mem_Iic.mpr hjn) hij).trans hj
  let k : ℕ := S.card
  have hk_iff : ∀ i ≤ n, u i ≤ c ↔ i < k := fun i hi ↦ by
    rw [← Finset.mem_range, ← hS_eq, Finset.mem_filter, Finset.mem_range]
    exact ⟨fun h ↦ ⟨by omega, h⟩, fun h ↦ h.2⟩
  have hk_le : k ≤ n + 1 := by
    simpa only [Finset.card_range] using
      Finset.card_le_card (Finset.filter_subset (fun i ↦ u i ≤ c) (Finset.range (n + 1)))
  have hM0 : 0 ≤ M - g (u 0) := sub_nonneg.mpr (hleM _ (hu_mem 0 (Nat.zero_le n)))
  have hMn : 0 ≤ M - g (u n) := sub_nonneg.mpr (hleM _ (hu_mem n le_rfl))
  by_cases hk_top : k = n + 1
  · have hmono' : ∀ i ∈ Finset.Ico 0 n, g (u i) ≤ g (u (i + 1)) := fun i hi ↦ by
      rw [Finset.mem_Ico] at hi
      exact hmono ⟨(hu_mem i hi.2.le).1, (hk_iff i hi.2.le).mpr (by omega)⟩
        ⟨(hu_mem (i + 1) hi.2).1, (hk_iff (i + 1) hi.2).mpr (by omega)⟩
        (hu (Set.mem_Iic.mpr hi.2.le) (Set.mem_Iic.mpr hi.2) (Nat.le_succ i))
    have hgu0n : 0 ≤ g (u n) - g (u 0) := sub_nonneg.mpr (hmono
      ⟨(hu_mem 0 (Nat.zero_le n)).1, (hk_iff 0 (Nat.zero_le n)).mpr (by omega)⟩
      ⟨(hu_mem n le_rfl).1, (hk_iff n le_rfl).mpr (by omega)⟩
      (hu (Set.mem_Iic.mpr (Nat.zero_le n)) (Set.mem_Iic.mpr le_rfl) (Nat.zero_le n)))
    rw [← Nat.Ico_zero_eq_range]
    calc ∑ i ∈ Finset.Ico 0 n, |g (u (i + 1)) - g (u i)| ^ p
        ≤ (g (u n) - g (u 0)) ^ p :=
          sum_Ico_abs_sub_rpow_le_of_mono hp (fun i ↦ g (u i)) (Nat.zero_le n) hmono'
      _ ≤ (M - g (u 0)) ^ p := Real.rpow_le_rpow hgu0n
          (sub_le_sub_right (hleM _ (hu_mem n le_rfl)) _) (zero_le_one.trans hp)
      _ ≤ (M - g (u 0)) ^ p + (M - g (u n)) ^ p := le_add_of_nonneg_right (Real.rpow_nonneg hMn p)
  · by_cases hk0 : k = 0
    · have hk_gt : ∀ i ≤ n, c < u i := fun i hi ↦ not_le.mp ((hk_iff i hi).not.mpr (by omega))
      have hanti' : ∀ i ∈ Finset.Ico 0 n, g (u (i + 1)) ≤ g (u i) := fun i hi ↦ by
        rw [Finset.mem_Ico] at hi
        exact hanti ⟨(hk_gt i hi.2.le).le, (hu_mem i hi.2.le).2⟩
          ⟨(hk_gt (i + 1) hi.2).le, (hu_mem (i + 1) hi.2).2⟩
          (hu (Set.mem_Iic.mpr hi.2.le) (Set.mem_Iic.mpr hi.2) (Nat.le_succ i))
      have hgu0n : 0 ≤ g (u 0) - g (u n) := sub_nonneg.mpr (hanti
        ⟨(hk_gt 0 (Nat.zero_le n)).le, (hu_mem 0 (Nat.zero_le n)).2⟩
        ⟨(hk_gt n le_rfl).le, (hu_mem n le_rfl).2⟩
        (hu (Set.mem_Iic.mpr (Nat.zero_le n)) (Set.mem_Iic.mpr le_rfl) (Nat.zero_le n)))
      rw [← Nat.Ico_zero_eq_range]
      calc ∑ i ∈ Finset.Ico 0 n, |g (u (i + 1)) - g (u i)| ^ p
          ≤ (g (u 0) - g (u n)) ^ p :=
            sum_Ico_abs_sub_rpow_le_of_anti hp (fun i ↦ g (u i)) (Nat.zero_le n) hanti'
        _ ≤ (M - g (u n)) ^ p := Real.rpow_le_rpow hgu0n
            (sub_le_sub_right (hleM _ (hu_mem 0 (Nat.zero_le n))) _) (zero_le_one.trans hp)
        _ ≤ (M - g (u 0)) ^ p + (M - g (u n)) ^ p := le_add_of_nonneg_left (Real.rpow_nonneg hM0 p)
    · have hk1 : 1 ≤ k := by omega
      have hkn : k ≤ n := by omega
      have hk_gt : ∀ j ≤ n, k ≤ j → c < u j := fun j hj hjk ↦
        not_le.mp ((hk_iff j hj).not.mpr (by omega))
      have hmono' : ∀ i ∈ Finset.Ico 0 (k - 1), g (u i) ≤ g (u (i + 1)) := fun i hi ↦ by
        rw [Finset.mem_Ico] at hi
        exact hmono ⟨(hu_mem i (by omega)).1, (hk_iff i (by omega)).mpr (by omega)⟩
          ⟨(hu_mem (i + 1) (by omega)).1, (hk_iff (i + 1) (by omega)).mpr (by omega)⟩
          (hu (Set.mem_Iic.mpr (by omega)) (Set.mem_Iic.mpr (by omega)) (Nat.le_succ i))
      have hanti' : ∀ i ∈ Finset.Ico k n, g (u (i + 1)) ≤ g (u i) := fun i hi ↦ by
        rw [Finset.mem_Ico] at hi
        exact hanti ⟨(hk_gt i hi.2.le hi.1).le, (hu_mem i hi.2.le).2⟩
          ⟨(hk_gt (i + 1) hi.2 (by omega)).le, (hu_mem (i + 1) hi.2).2⟩
          (hu (Set.mem_Iic.mpr hi.2.le) (Set.mem_Iic.mpr hi.2) (Nat.le_succ i))
      have hleft := sum_Ico_abs_sub_rpow_le_of_mono hp (fun i ↦ g (u i))
        (Nat.zero_le (k - 1)) hmono'
      rw [Nat.Ico_zero_eq_range] at hleft
      have hright := sum_Ico_abs_sub_rpow_le_of_anti hp (fun i ↦ g (u i)) hkn hanti'
      have hMk1 : 0 ≤ M - g (u (k - 1)) := sub_nonneg.mpr (hleM _ (hu_mem (k - 1) (by omega)))
      have hMk : 0 ≤ M - g (u k) := sub_nonneg.mpr (hleM _ (hu_mem k hkn))
      have hcross : |g (u k) - g (u (k - 1))| ^ p ≤
          (M - g (u (k - 1))) ^ p + (M - g (u k)) ^ p := by
        rw [show g (u k) - g (u (k - 1)) = (M - g (u (k - 1))) - (M - g (u k)) by ring]
        exact abs_sub_rpow_le_add_rpow hp hMk1 hMk
      have hgl : 0 ≤ g (u (k - 1)) - g (u 0) := sub_nonneg.mpr (hmono
        ⟨(hu_mem 0 (Nat.zero_le n)).1, (hk_iff 0 (Nat.zero_le n)).mpr hk1⟩
        ⟨(hu_mem (k - 1) (by omega)).1, (hk_iff (k - 1) (by omega)).mpr (by omega)⟩
        (hu (Set.mem_Iic.mpr (Nat.zero_le n)) (Set.mem_Iic.mpr (by omega)) (Nat.zero_le (k - 1))))
      have hgr : 0 ≤ g (u k) - g (u n) := sub_nonneg.mpr (hanti
        ⟨(hk_gt k hkn le_rfl).le, (hu_mem k hkn).2⟩ ⟨(hk_gt n le_rfl hkn).le, (hu_mem n le_rfl).2⟩
        (hu (Set.mem_Iic.mpr hkn) (Set.mem_Iic.mpr le_rfl) hkn))
      have hsum_eq := sum_range_split_at hk1 hkn (fun i ↦ |g (u (i + 1)) - g (u i)| ^ p)
      rw [Nat.sub_add_cancel hk1] at hsum_eq
      have hL : (∑ i ∈ Finset.range (k - 1), |g (u (i + 1)) - g (u i)| ^ p) +
          (M - g (u (k - 1))) ^ p ≤ (M - g (u 0)) ^ p :=
        (add_le_add hleft le_rfl).trans
          ((Real.add_rpow_le_rpow_add hgl hMk1 hp).trans_eq (by ring_nf))
      have hR : (M - g (u k)) ^ p + ∑ i ∈ Finset.Ico k n, |g (u (i + 1)) - g (u i)| ^ p ≤
          (M - g (u n)) ^ p :=
        (add_le_add le_rfl hright).trans
          ((Real.add_rpow_le_rpow_add hMk hgr hp).trans_eq (by ring_nf))
      linarith

/-- For every `p ≥ 1`, `pVariationSeminorm p sinPi (Set.Icc 0 2) ^ p ≤ 2 ^ p + 2`. -/
theorem pVariationSeminorm_sinPi_rpow_le {p : ℝ} (hp : 1 ≤ p) :
    pVariationSeminorm p sinPi (Set.Icc 0 2) ^ p ≤ 2 ^ p + 2 := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hrpow : pVariationSeminorm p sinPi (Set.Icc 0 2) ≤ (2 ^ p + 2) ^ (1 / p) := by
    refine pVariationSeminorm_le_of_sum_dist_rpow_le hp0 (by positivity) fun n u hu hu_mem ↦ ?_
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp0.ne', Real.rpow_one]
    let g : ℝ → ℝ := fun x ↦ Real.sin (Real.pi * x)
    have hdist_eq : ∀ i, dist (sinPi (u (i + 1))) (sinPi (u i)) =
        |g (u (i + 1)) - g (u i)| := fun i ↦ by
      simp only [sinPi_def, g, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs]
    simp_rw [hdist_eq]
    have hg_bounds : ∀ x : ℝ, -1 ≤ g x ∧ g x ≤ 1 := fun x ↦
      ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩
    have hg0 : g 0 = 0 := by dsimp only [g]; simp
    have hg2 : g 2 = 0 := by
      dsimp only [g]; rw [show Real.pi * 2 = 2 * Real.pi by ring, Real.sin_two_pi]
    rcases le_or_gt (u n) (3 / 2) with hun_le | hun_gt
    · rcases lt_or_ge (1 / 2) (u 0) with hu0_gt | hu0_le
      · have hanti' : ∀ i ∈ Finset.Ico 0 n, g (u (i + 1)) ≤ g (u i) := fun i hi ↦ by
          rw [Finset.mem_Ico] at hi
          have hi0 : 1 / 2 ≤ u i :=
            (hu0_gt.trans_le (hu (Set.mem_Iic.mpr (Nat.zero_le n))
              (Set.mem_Iic.mpr hi.2.le) (Nat.zero_le i))).le
          have hi1 : 1 / 2 ≤ u (i + 1) :=
            (hu0_gt.trans_le (hu (Set.mem_Iic.mpr (Nat.zero_le n))
              (Set.mem_Iic.mpr hi.2) (Nat.zero_le _))).le
          exact sinPiR_anti
            ⟨hi0, (hu (Set.mem_Iic.mpr hi.2.le) (Set.mem_Iic.mpr le_rfl) hi.2.le).trans hun_le⟩
            ⟨hi1, (hu (Set.mem_Iic.mpr hi.2) (Set.mem_Iic.mpr le_rfl) hi.2).trans hun_le⟩
            (hu (Set.mem_Iic.mpr hi.2.le) (Set.mem_Iic.mpr hi.2) (Nat.le_succ i))
        have hu0n : u 0 ≤ u n :=
          hu (Set.mem_Iic.mpr (Nat.zero_le n)) (Set.mem_Iic.mpr le_rfl) (Nat.zero_le n)
        have hdiff0 : 0 ≤ g (u 0) - g (u n) := sub_nonneg.mpr (sinPiR_anti
          ⟨hu0_gt.le, hu0n.trans hun_le⟩ ⟨(hu0_gt.trans_le hu0n).le, hun_le⟩ hu0n)
        rw [← Nat.Ico_zero_eq_range]
        calc ∑ i ∈ Finset.Ico 0 n, |g (u (i + 1)) - g (u i)| ^ p
            ≤ (g (u 0) - g (u n)) ^ p :=
              sum_Ico_abs_sub_rpow_le_of_anti hp (fun i ↦ g (u i)) (Nat.zero_le n) hanti'
          _ ≤ 2 ^ p := Real.rpow_le_rpow hdiff0
              (by linarith [(hg_bounds (u 0)).2, (hg_bounds (u n)).1]) hp0.le
          _ ≤ 2 ^ p + 2 := by linarith
      · have hu_mem' : ∀ i ≤ n, u i ∈ Set.Icc 0 (3 / 2) := fun i hi ↦
          ⟨(hu_mem i hi).1, (hu (Set.mem_Iic.mpr hi) (Set.mem_Iic.mpr le_rfl) hi).trans hun_le⟩
        have hsum := sum_abs_sub_rpow_le_of_mono_anti hp sinPiR_mono1 sinPiR_anti
          (fun x _ ↦ (hg_bounds x).2) hu hu_mem'
        have hgu0_ge : 0 ≤ g (u 0) :=
          hg0 ▸ sinPiR_mono1 ⟨le_rfl, by norm_num⟩ ⟨(hu_mem 0 (Nat.zero_le n)).1, hu0_le⟩
            (hu_mem 0 (Nat.zero_le n)).1
        have h1_u0 : (1 - g (u 0)) ^ p ≤ 1 := by
          simpa only [Real.one_rpow] using Real.rpow_le_rpow
            (sub_nonneg.mpr (hg_bounds (u 0)).2) (by linarith : 1 - g (u 0) ≤ 1) hp0.le
        have h1_un : (1 - g (u n)) ^ p ≤ 2 ^ p := Real.rpow_le_rpow
          (sub_nonneg.mpr (hg_bounds (u n)).2) (by linarith [(hg_bounds (u n)).1]) hp0.le
        linarith
    · have hgun_le0 : g (u n) ≤ 0 :=
        hg2 ▸ sinPiR_mono2 ⟨hun_gt.le, (hu_mem n le_rfl).2⟩ ⟨by norm_num, le_rfl⟩
          (hu_mem n le_rfl).2
      rcases lt_or_ge (1 / 2) (u 0) with hu0_gt | hu0_le
      · have hu_mem' : ∀ i ≤ n, u i ∈ Set.Icc (1 / 2) 2 := fun i hi ↦
          ⟨(hu0_gt.trans_le (hu (Set.mem_Iic.mpr (Nat.zero_le n))
            (Set.mem_Iic.mpr hi) (Nat.zero_le i))).le, (hu_mem i hi).2⟩
        have hsum := sum_abs_sub_rpow_le_of_mono_anti hp
          (fun x hx y hy hxy ↦ neg_le_neg (sinPiR_anti hx hy hxy))
          (fun x hx y hy hxy ↦ neg_le_neg (sinPiR_mono2 hx hy hxy))
          (fun x _ ↦ show (-g) x ≤ 1 from by dsimp only [Pi.neg_apply]; linarith [(hg_bounds x).1])
          hu hu_mem'
        have hcongr : ∑ i ∈ Finset.range n, |g (u (i + 1)) - g (u i)| ^ p =
            ∑ i ∈ Finset.range n, |-g (u (i + 1)) + g (u i)| ^ p :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [show -g (u (i + 1)) + g (u i) = -(g (u (i + 1)) - g (u i)) by ring, abs_neg]
        rw [hcongr]
        simp only [sub_neg_eq_add] at hsum
        have h1_u0 : (1 + g (u 0)) ^ p ≤ 2 ^ p := Real.rpow_le_rpow
          (by linarith [(hg_bounds (u 0)).1]) (by linarith [(hg_bounds (u 0)).2]) hp0.le
        have h1_un : (1 + g (u n)) ^ p ≤ 1 := by
          simpa only [Real.one_rpow] using Real.rpow_le_rpow
            (by linarith [(hg_bounds (u n)).1]) (by linarith : 1 + g (u n) ≤ 1) hp0.le
        linarith
      · let S : Finset ℕ := (Finset.range (n + 1)).filter (fun i ↦ u i ≤ 3 / 2)
        have hS_eq : S = Finset.range S.card :=
          filter_downward_eq_range fun i j hij hjn hj ↦
            (hu (Set.mem_Iic.mpr (by omega)) (Set.mem_Iic.mpr hjn) hij).trans hj
        let k : ℕ := S.card
        have hk_iff : ∀ i ≤ n, u i ≤ 3 / 2 ↔ i < k := fun i hi ↦ by
          rw [← Finset.mem_range, ← hS_eq, Finset.mem_filter, Finset.mem_range]
          exact ⟨fun h ↦ ⟨by omega, h⟩, fun h ↦ h.2⟩
        have hk1 : 1 ≤ k :=
          (hk_iff 0 (Nat.zero_le n)).mp (hu0_le.trans (by norm_num))
        have hkn : k ≤ n := not_lt.mp fun hlt ↦ hun_gt.not_ge ((hk_iff n le_rfl).mpr hlt)
        have hk_gt : ∀ j ≤ n, k ≤ j → 3 / 2 < u j := fun j hj hjk ↦
          not_le.mp ((hk_iff j hj).not.mpr (by omega))
        have hsum_eq := sum_range_split_at hk1 hkn (fun i ↦ |g (u (i + 1)) - g (u i)| ^ p)
        rw [Nat.sub_add_cancel hk1] at hsum_eq
        have hu_left : ∀ i ≤ k - 1, u i ∈ Set.Icc 0 (3 / 2) := fun i hi ↦
          ⟨(hu_mem i (by omega)).1, (hk_iff i (by omega)).mpr (by omega)⟩
        have hleft := sum_abs_sub_rpow_le_of_mono_anti hp sinPiR_mono1 sinPiR_anti
          (fun x _ ↦ (hg_bounds x).2) (hu.mono (Set.Iic_subset_Iic.mpr (by omega))) hu_left
        have hgu0_ge : 0 ≤ g (u 0) :=
          hg0 ▸ sinPiR_mono1 ⟨le_rfl, by norm_num⟩ ⟨(hu_mem 0 (Nat.zero_le n)).1, hu0_le⟩
            (hu_mem 0 (Nat.zero_le n)).1
        have h1_u0 : (1 - g (u 0)) ^ p ≤ 1 := by
          simpa only [Real.one_rpow] using Real.rpow_le_rpow
            (sub_nonneg.mpr (hg_bounds (u 0)).2) (by linarith : 1 - g (u 0) ≤ 1) hp0.le
        have hmono2' : ∀ i ∈ Finset.Ico k n, g (u i) ≤ g (u (i + 1)) := fun i hi ↦ by
          rw [Finset.mem_Ico] at hi
          exact sinPiR_mono2 ⟨(hk_gt i hi.2.le hi.1).le, (hu_mem i hi.2.le).2⟩
            ⟨(hk_gt (i + 1) hi.2 (by omega)).le, (hu_mem (i + 1) hi.2).2⟩
            (hu (Set.mem_Iic.mpr hi.2.le) (Set.mem_Iic.mpr hi.2) (Nat.le_succ i))
        have hright := sum_Ico_abs_sub_rpow_le_of_mono hp (fun i ↦ g (u i)) hkn hmono2'
        have hgr : 0 ≤ g (u n) - g (u k) := sub_nonneg.mpr (sinPiR_mono2
          ⟨(hk_gt k hkn le_rfl).le, (hu_mem k hkn).2⟩ ⟨(hk_gt n le_rfl hkn).le, (hu_mem n le_rfl).2⟩
          (hu (Set.mem_Iic.mpr hkn) (Set.mem_Iic.mpr le_rfl) hkn))
        have hcross : |g (u k) - g (u (k - 1))| ^ p ≤
            (1 + g (u (k - 1))) ^ p + (1 + g (u k)) ^ p := by
          rw [show g (u k) - g (u (k - 1)) = (1 + g (u k)) - (1 + g (u (k - 1))) by ring,
            add_comm ((1 + g (u (k - 1))) ^ p)]
          exact abs_sub_rpow_le_add_rpow hp (by linarith [(hg_bounds (u k)).1])
            (by linarith [(hg_bounds (u (k - 1))).1])
        have hmid : (1 - g (u (k - 1))) ^ p + (1 + g (u (k - 1))) ^ p ≤ 2 ^ p :=
          (Real.add_rpow_le_rpow_add (by linarith [(hg_bounds (u (k - 1))).2])
            (by linarith [(hg_bounds (u (k - 1))).1]) hp).trans_eq (by ring_nf)
        have hR : (1 + g (u k)) ^ p + ∑ i ∈ Finset.Ico k n, |g (u (i + 1)) - g (u i)| ^ p ≤ 1 :=
          calc (1 + g (u k)) ^ p + ∑ i ∈ Finset.Ico k n, |g (u (i + 1)) - g (u i)| ^ p
              ≤ (1 + g (u k)) ^ p + (g (u n) - g (u k)) ^ p := add_le_add le_rfl hright
            _ ≤ ((1 + g (u k)) + (g (u n) - g (u k))) ^ p :=
                Real.add_rpow_le_rpow_add (by linarith [(hg_bounds (u k)).1]) hgr hp
            _ = (1 + g (u n)) ^ p := by ring_nf
            _ ≤ (1 : ℝ) ^ p := Real.rpow_le_rpow (by linarith [(hg_bounds (u n)).1])
                (by linarith : 1 + g (u n) ≤ 1) hp0.le
            _ = 1 := Real.one_rpow p
        linarith
  exact Real.rpow_le_rpow (pVariationSeminorm_nonneg p sinPi (Set.Icc 0 2)) hrpow hp0.le |>.trans_eq
    (by rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp0.ne', Real.rpow_one])

/-- Shifting `sinPi` by `1 / 2` satisfies `2 ^ (p + 1) ≤ V_p(τ_{1/2} sinPi; [0, 2]) ^ p`
for every `1 ≤ p`. -/
theorem two_rpow_le_pVariationSeminorm_sinPi_shift_rpow {p : ℝ} (hp : 1 ≤ p) :
    (2 : ℝ) ^ (p + 1) ≤
      pVariationSeminorm p (fun x ↦ sinPi (x + 1 / 2)) (Set.Icc 0 2) ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hfin : HasFinitePVariationOn p (fun x ↦ sinPi (x + 1 / 2)) (Set.Icc 0 2) := by
    simpa only [one_mul] using hasFinitePVariationOn_sinPi_affine hp 1 (1 / 2)
  let u : ℕ → ℝ := fun | 0 => 0 | 1 => 1 | _ + 2 => 2
  have hu : MonotoneOn u (Set.Iic 2) := (monotone_nat_of_le_succ fun
    | 0 => by norm_num [u]
    | 1 => by norm_num [u]
    | _ + 2 => by simp [u]).monotoneOn _
  have hu_mem : ∀ i ≤ 2, u i ∈ Set.Icc (0 : ℝ) 2 := by
    intro i _; rcases i with _ | _ | i <;> simp [u]
  have hsum := hfin.sum_dist_rpow_le hp0 hu hu_mem
  have h0 : sinPi (u 0 + 1 / 2) = 1 := by
    dsimp only [u]
    rw [sinPi_def, zero_add, mul_one_div, Real.sin_pi_div_two, Complex.ofReal_one]
  have h1 : sinPi (u 1 + 1 / 2) = -1 := by
    dsimp only [u]
    rw [sinPi_def, show Real.pi * ((1 : ℝ) + 1 / 2) = Real.pi / 2 + Real.pi by ring,
      Real.sin_add_pi, Real.sin_pi_div_two]
    norm_num
  have h2 : sinPi (u 2 + 1 / 2) = 1 := by
    dsimp only [u]
    rw [sinPi_def, show Real.pi * ((2 : ℝ) + 1 / 2) = Real.pi / 2 + 2 * Real.pi by ring,
      Real.sin_add_two_pi, Real.sin_pi_div_two]
    norm_num
  have hval : (∑ i ∈ Finset.range 2,
      dist (sinPi (u (i + 1) + 1 / 2)) (sinPi (u i + 1 / 2)) ^ p) = (2 : ℝ) ^ (p + 1) := by
    rw [Finset.sum_range_succ, Finset.sum_range_one, h0, h1, h2]
    norm_num [dist_eq_norm, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    ring
  exact hval ▸ hsum

/-- For every `p > 1`, `sinPi` is a continuous `2`-periodic counterexample showing translation
non-invariance on `[0, 2]`:
`pVariationSeminorm p sinPi (Icc 0 2) < pVariationSeminorm p (fun x ↦ sinPi (x + 1/2)) (Icc 0 2)`.
-/
theorem pVariationSeminorm_sinPi_lt_shift {p : ℝ} (hp : 1 < p) :
    pVariationSeminorm p sinPi (Set.Icc 0 2) <
      pVariationSeminorm p (fun x ↦ sinPi (x + 1 / 2)) (Set.Icc 0 2) := by
  have hp1 : 1 ≤ p := hp.le
  have hp0 : 0 < p := zero_lt_one.trans hp
  have h2lt : (2 : ℝ) < (2 : ℝ) ^ p := by
    simpa only [Real.rpow_one] using
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hp
  have hpow_lt : pVariationSeminorm p sinPi (Set.Icc 0 2) ^ p <
      pVariationSeminorm p (fun x ↦ sinPi (x + 1 / 2)) (Set.Icc 0 2) ^ p :=
    calc pVariationSeminorm p sinPi (Set.Icc 0 2) ^ p
        ≤ 2 ^ p + 2 := pVariationSeminorm_sinPi_rpow_le hp1
      _ < 2 ^ p + 2 ^ p := by linarith
      _ = 2 ^ (p + 1) := by rw [Real.rpow_add (by norm_num), Real.rpow_one]; ring
      _ ≤ pVariationSeminorm p (fun x ↦ sinPi (x + 1 / 2)) (Set.Icc 0 2) ^ p :=
          two_rpow_le_pVariationSeminorm_sinPi_shift_rpow hp1
  exact (Real.rpow_lt_rpow_iff (pVariationSeminorm_nonneg p sinPi (Set.Icc 0 2))
    (pVariationSeminorm_nonneg p (fun x ↦ sinPi (x + 1 / 2)) (Set.Icc 0 2)) hp0).mp hpow_lt

/-- For every `p > 1`, `ePVariationOn p (fun x ↦ sinPi (x + 1 / 2)) (Set.Icc 0 2)` is strictly
distinct from `ePVariationOn p sinPi (Set.Icc 0 2)`. -/
theorem ePVariationOn_sinPi_shift_ne {p : ℝ} (hp : 1 < p) :
    ePVariationOn p (fun x ↦ sinPi (x + 1 / 2)) (Set.Icc 0 2) ≠
      ePVariationOn p sinPi (Set.Icc 0 2) := by
  intro heq
  have hlt := pVariationSeminorm_sinPi_lt_shift hp
  have hnorm_eq : pVariationSeminorm p (fun x ↦ sinPi (x + 1 / 2)) (Set.Icc 0 2) =
      pVariationSeminorm p sinPi (Set.Icc 0 2) := by
    rw [pVariationSeminorm_def, pVariationSeminorm_def, heq]
  linarith

/-- Existential counterexample to exact translation invariance of `p`-variation on `[0, 2]`
for every `p > 1`. -/
theorem exists_periodic_continuous_pVariationSeminorm_shift_ne {p : ℝ} (hp : 1 < p) :
    ∃ f : ℝ → ℂ, Continuous f ∧ Function.Periodic f 2 ∧
      HasFinitePVariationOn p f (Set.Icc 0 2) ∧
      HasFinitePVariationOn p (fun x ↦ f (x + 1 / 2)) (Set.Icc 0 2) ∧
      pVariationSeminorm p f (Set.Icc 0 2) <
        pVariationSeminorm p (fun x ↦ f (x + 1 / 2)) (Set.Icc 0 2) ∧
      ePVariationOn p (fun x ↦ f (x + 1 / 2)) (Set.Icc 0 2) ≠ ePVariationOn p f (Set.Icc 0 2) :=
  ⟨sinPi, continuous_sinPi, periodic_sinPi, hasFinitePVariationOn_sinPi hp.le,
    by simpa only [one_mul] using hasFinitePVariationOn_sinPi_affine hp.le 1 (1 / 2),
    pVariationSeminorm_sinPi_lt_shift hp, ePVariationOn_sinPi_shift_ne hp⟩

/-- Dilating `sinPi` by `m = 2` satisfies
`3 * 2 ^ p + 2 ≤ pVariationSeminorm p (fun x ↦ sinPi (2 * x)) (Set.Icc 0 2) ^ p` for `1 ≤ p`. -/
theorem three_mul_two_rpow_add_two_le_pVariationSeminorm_sinPi_dilate_rpow {p : ℝ} (hp : 1 ≤ p) :
    3 * (2 : ℝ) ^ p + 2 ≤
      pVariationSeminorm p (fun x ↦ sinPi ((2 : ℝ) * x)) (Set.Icc 0 2) ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hfin : HasFinitePVariationOn p (fun x ↦ sinPi ((2 : ℝ) * x)) (Set.Icc 0 2) := by
    simpa only [add_zero] using hasFinitePVariationOn_sinPi_affine hp 2 0
  let u : ℕ → ℝ := fun
    | 0 => 0 | 1 => 1 / 4 | 2 => 3 / 4 | 3 => 5 / 4 | 4 => 7 / 4 | _ + 5 => 2
  have hu : MonotoneOn u (Set.Iic 5) := (monotone_nat_of_le_succ fun
    | 0 => by norm_num [u] | 1 => by norm_num [u] | 2 => by norm_num [u]
    | 3 => by norm_num [u] | 4 => by norm_num [u] | _ + 5 => by simp [u]).monotoneOn _
  have hu_mem : ∀ i ≤ 5, u i ∈ Set.Icc (0 : ℝ) 2 := by
    intro i _; rcases i with _ | _ | _ | _ | _ | i <;> simp only [u, Set.mem_Icc] <;> norm_num
  have hsum := hfin.sum_dist_rpow_le hp0 hu hu_mem
  have h0 : sinPi ((2 : ℝ) * u 0) = 0 := by simp [u, sinPi_def]
  have h1 : sinPi ((2 : ℝ) * u 1) = 1 := by
    dsimp only [u]; rw [sinPi_def, show Real.pi * ((2 : ℝ) * (1 / 4)) = Real.pi / 2 by ring,
      Real.sin_pi_div_two, Complex.ofReal_one]
  have h2 : sinPi ((2 : ℝ) * u 2) = -1 := by
    dsimp only [u]; rw [sinPi_def,
      show Real.pi * ((2 : ℝ) * (3 / 4)) = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi,
      Real.sin_pi_div_two]
    norm_num
  have h3 : sinPi ((2 : ℝ) * u 3) = 1 := by
    dsimp only [u]; rw [sinPi_def,
      show Real.pi * ((2 : ℝ) * (5 / 4)) = Real.pi / 2 + 2 * Real.pi by ring,
      Real.sin_add_two_pi, Real.sin_pi_div_two, Complex.ofReal_one]
  have h4 : sinPi ((2 : ℝ) * u 4) = -1 := by
    dsimp only [u]; rw [sinPi_def,
      show Real.pi * ((2 : ℝ) * (7 / 4)) = (Real.pi / 2 + Real.pi) + 2 * Real.pi by ring,
      Real.sin_add_two_pi, Real.sin_add_pi, Real.sin_pi_div_two]
    norm_num
  have h5 : sinPi ((2 : ℝ) * u 5) = 0 := by
    dsimp only [u]; rw [sinPi_def,
      show Real.pi * ((2 : ℝ) * 2) = 2 * Real.pi + 2 * Real.pi by ring,
      Real.sin_add_two_pi, Real.sin_two_pi, Complex.ofReal_zero]
  have hval : (∑ i ∈ Finset.range 5,
      dist (sinPi ((2 : ℝ) * u (i + 1))) (sinPi ((2 : ℝ) * u i)) ^ p) =
      3 * (2 : ℝ) ^ p + 2 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one, h0, h1, h2, h3, h4, h5]
    norm_num [dist_eq_norm]
    ring
  exact hval ▸ hsum

/-- For every `p > 1`, `sinPi` and `m = 2` satisfy
`2 ^ (1/p) * pVariationSeminorm p sinPi (Icc 0 2) < pVariationSeminorm p (fun x ↦ sinPi (2*x))`.
-/
theorem rpow_one_div_mul_pVariationSeminorm_sinPi_lt_dilate {p : ℝ} (hp : 1 < p) :
    (2 : ℝ) ^ (1 / p) * pVariationSeminorm p sinPi (Set.Icc 0 2) <
      pVariationSeminorm p (fun x ↦ sinPi ((2 : ℝ) * x)) (Set.Icc 0 2) := by
  have hp1 : 1 ≤ p := hp.le
  have hp0 : 0 < p := zero_lt_one.trans hp
  have h2lt : (2 : ℝ) < (2 : ℝ) ^ p := by
    simpa only [Real.rpow_one] using
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hp
  have hpow_lt :
      ((2 : ℝ) ^ (1 / p) * pVariationSeminorm p sinPi (Set.Icc 0 2)) ^ p <
        pVariationSeminorm p (fun x ↦ sinPi ((2 : ℝ) * x)) (Set.Icc 0 2) ^ p :=
    calc ((2 : ℝ) ^ (1 / p) * pVariationSeminorm p sinPi (Set.Icc 0 2)) ^ p
        = ((2 : ℝ) ^ (1 / p)) ^ p * pVariationSeminorm p sinPi (Set.Icc 0 2) ^ p :=
          Real.mul_rpow (by positivity) (pVariationSeminorm_nonneg p sinPi (Set.Icc 0 2))
      _ = 2 * pVariationSeminorm p sinPi (Set.Icc 0 2) ^ p := by
          rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hp0.ne', Real.rpow_one]
      _ ≤ 2 * (2 ^ p + 2) := by gcongr; exact pVariationSeminorm_sinPi_rpow_le hp1
      _ = 2 * 2 ^ p + 4 := by ring
      _ < 3 * 2 ^ p + 2 := by linarith
      _ ≤ pVariationSeminorm p (fun x ↦ sinPi ((2 : ℝ) * x)) (Set.Icc 0 2) ^ p :=
          three_mul_two_rpow_add_two_le_pVariationSeminorm_sinPi_dilate_rpow hp1
  exact (Real.rpow_lt_rpow_iff
    (mul_nonneg (by positivity) (pVariationSeminorm_nonneg p sinPi (Set.Icc 0 2)))
    (pVariationSeminorm_nonneg p (fun x ↦ sinPi ((2 : ℝ) * x)) (Set.Icc 0 2)) hp0).mp hpow_lt

/-- Existential counterexample showing the naive dilation bound `m ^ (1 / p) * V_p(f; [0, 2])`
fails for `m = 2` and every `p > 1`. -/
theorem exists_periodic_continuous_pVariationSeminorm_dilate_gt {p : ℝ} (hp : 1 < p) :
    ∃ f : ℝ → ℂ, Continuous f ∧ Function.Periodic f 2 ∧
      HasFinitePVariationOn p f (Set.Icc 0 2) ∧
      HasFinitePVariationOn p (fun x ↦ f ((2 : ℝ) * x)) (Set.Icc 0 2) ∧
      (2 : ℝ) ^ (1 / p) * pVariationSeminorm p f (Set.Icc 0 2) <
        pVariationSeminorm p (fun x ↦ f ((2 : ℝ) * x)) (Set.Icc 0 2) :=
  ⟨sinPi, continuous_sinPi, periodic_sinPi, hasFinitePVariationOn_sinPi hp.le,
    by simpa only [add_zero] using hasFinitePVariationOn_sinPi_affine hp.le 2 0,
    rpow_one_div_mul_pVariationSeminorm_sinPi_lt_dilate hp⟩

end ShiftDilationCounterexamples

/-! ### Part 3: Section 2 dyadic geometric-series divergence at `p = 1` -/

section DyadicGapAtOne

/-- At `p = 1`, the geometric series `∑ l, 2 ^ (-2 * l * (1 - 1 / p))` reduces to `∑ l, 1`
and fails to converge. -/
theorem not_summable_dyadic_coeff_at_one :
    ¬ Summable fun l : ℕ ↦ (2 : ℝ) ^ (-2 * (l : ℝ) * (1 - 1 / (1 : ℝ))) := by
  have hconst : (fun l : ℕ ↦ (2 : ℝ) ^ (-2 * (l : ℝ) * (1 - 1 / (1 : ℝ)))) = fun _ ↦ (1 : ℝ) := by
    ext l; simp
  rw [hconst]
  intro hs
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hs.tendsto_atTop_zero)

end DyadicGapAtOne

end Papers.arxiv_2608_21146
