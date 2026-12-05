module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Tomonori Kouya,
"Ozaki Scheme II Is Fast on CPUs Too: Multiple-Precision Matrix Multiplication on Intel AMX-INT8
and Arm SVE2-i8mm", arXiv:2609.27831 (2026-08-19), https://arxiv.org/abs/2609.27831.
Original paper copyright (c) 2026 Tomonori Kouya, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author or licensor is implied.
See README.md. -/

public import PaperLib.Data.Int.ResidueSystem
public import PaperLib.NumericalAnalysis.FloatingPoint.ExactInteger
public import Papers.arxiv_2609_27831.Defs
public import Mathlib.Algebra.IsPrimePow
public import Mathlib.Data.Nat.Log

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Per-Backend Modulus Bounds, Prime-Power Pools, and Moduli Configurations for Ozaki Scheme II

This module formalizes under standard Lean axioms the per-backend overflow-free and rounding-free
modulus bounds, the 54 one-limb maximal prime-power moduli, the hybrid AMX-INT8 one- and two-limb
modulus pool, the IEEE-754 binary64 prime modulus pool at `K = 4096`, and all 16 moduli
configuration rows across all 8 precisions `p ∈ {53, 106, 113, 212, 256, 512, 1024, 2048}` from
Tomonori Kouya, *Ozaki Scheme II Is Fast on CPUs Too: Multiple-Precision Matrix Multiplication on
Intel AMX-INT8 and Arm SVE2-i8mm* (`arXiv:2609.27831v1`, Sections 2.3 and 4.3).

## Main declarations

- **Signed INT8 and INT32 accumulation and two-limb Karatsuba bounds**:
  `abs_centeredRem_le_127`, `centeredRem_127_255`, `int8AccumSafeBound_iff`,
  `abs_sum_centeredRem_mul_lt_two_pow_31`, `twoLimb_base128_karatsuba_int8_int32_safe`,
  `not_int8AccumSafe_133146`, `not_int8AccumSafe_133145`, `sum_centeredRem_255_overflow_133146`,
  `sum_centeredRem_255_overflow_133145`, `int8AccumSafe_implCap`.
- **IEEE-754 binary64 modulus bound and exact rounded inner products**:
  `fp64ModulusBound_iff_real`, `fp64ModulusBound_iff_le_sqrt`, `rnDot_binary64_centeredRem_eq`,
  `fp64ModulusBound_4096_iff`, `not_fp64ModulusBound_4096_2965821`,
  `fp64CenteredFloorBound_4096_2965821`, `rnDot_binary64_centeredRem_2965821_eq`.
- **54 one-limb maximal prime-power moduli (`m ≤ 255`)**:
  `amxOneLimbModuli`, `amxOneLimbModuli_length`, `amxOneLimbModuli_pos_and_le`,
  `amxOneLimbModuli_isPrimePow`, `amxOneLimbModuli_pairwise_coprime`,
  `exists_mem_amxOneLimbModuli_prime_dvd`, `card_le_54_of_pairwise_coprime_le_255`,
  `amxOneLimbModuli_prod_bounds`, `amxOneLimbModuli_crtCond_4096_iff`.
- **AMX-INT8 and binary64 modulus pools and configuration tables (`K = 4096`)**:
  `amxTwoLimbPrimes`, `amxModuliPool`, `fp64ModuliPool4096`, `truncBits`, `amxGemmCount`,
  `amxTable2_p53` through `amxTable2_p2048`, `fp64Table2_p53` through `fp64Table2_p2048`,
  `amxModuliPool_directCrtSigned_matrix_mul`,
  `fp64ModuliPool4096_rnDot_directCrtSigned_matrix_mul`.

## Source correspondence

- `paper_en.tex` Section 2.3 (lines 226–252), Section 4.3
  (lines 422–511), and Section 8 (lines 1237–1246):
  - : `amxOneLimbModuli_crtCond_4096_iff`,
    `amxModuliPool_directCrtSigned_matrix_mul`,
    `fp64ModuliPool4096_rnDot_directCrtSigned_matrix_mul`.
  - : `fp64ModulusBound_iff_real`, `fp64ModulusBound_iff_le_sqrt`,
    `rnDot_binary64_centeredRem_eq`, `fp64ModulusBound_4096_iff`.
  - : `amxTable2_p53`..`amxTable2_p2048`, `fp64Table2_p53`..`fp64Table2_p2048`.

## Formalization Notes

1. **Signed `INT32` worst-case inner-product bound (`133144` vs. `133146`)**: lines 239 and 441
   state that `K * 127 ^ 2 < 2 ^ 31` gives `K ≤ 133146`. Because `2 ^ 31 = 133144 * 16129 + 4072`,
   the sharp threshold is `K ≤ 133144` (`int8AccumSafeBound_iff`), while `K = 133145` and
   `K = 133146` satisfy `133145 * 127 ^ 2 = 2147495705 ≥ 2 ^ 31` and
   `133146 * 127 ^ 2 = 2147511834 ≥ 2 ^ 31` (`not_int8AccumSafe_133145`,
   `not_int8AccumSafe_133146`, `sum_centeredRem_255_overflow_133146`). The implementation cap
   `K ≤ 133000` (lines 442 and 1240) satisfies `K * 127 ^ 2 < 2 ^ 31` (`int8AccumSafe_implCap`).
2. **Binary64 modulus bound at `K = 4096` (`2965820` vs. `2965821`)**: line 480 evaluates
    (`q * m ^ 2 ≤ 2 ^ 55`, equivalently `m ≤ √(2 ^ 55 / q)`) at `q = 4096`
   as `m ≤ 2965821`. Since `√(2 ^ 55 / 4096) ≈ 2965820.80`, the sharp integer solution to
   `4096 * m ^ 2 ≤ 2 ^ 55` is `m ≤ 2965820` (`fp64ModulusBound_4096_iff`), and
   `4096 * 2965821 ^ 2 = 36028801859751936 > 2 ^ 55` (`not_fp64ModulusBound_4096_2965821`).
   However, for odd `m = 2965821`, centered residues satisfy `|r| ≤ 1482910` with
   `4096 * 1482910 ^ 2 ≤ 2 ^ 53` (`fp64CenteredFloorBound_4096_2965821`), so IEEE-754 binary64
   dot products remain exact (`rnDot_binary64_centeredRem_2965821_eq`), and `2965821 = 3 * 988607`
   is composite so the largest prime modulus `2965819` is unaffected.
-/

public section

namespace Papers.arxiv_2609_27831

open PaperLib

abbrev _root_.Int.balancedLow (r : ℤ) (B : ℕ) : ℤ := r.bmod B
abbrev _root_.Int.balancedHigh (r : ℤ) (B : ℕ) : ℤ := r.bdiv B

/-! ### 1. Per-Backend Exactness Bounds and Source Discrepancy Proofs -/

section BackendBounds

/-- For any positive modulus `m ≤ 255`, every centered residue `Int.centeredRem x m` has absolute
value at most `127`, fitting inside a signed 8-bit integer `[-128, 127]`. -/
theorem abs_centeredRem_le_127 {m : ℕ} (hm0 : 0 < m) (hm : m ≤ 255) (x : ℤ) :
    |Int.centeredRem x m| ≤ 127 := by
  have : NeZero m := ⟨hm0.ne'⟩
  have hlt := ZMod.val_lt (x : ZMod m)
  rw [Int.centeredRem, ZMod.valMinAbs_def_pos, abs_le]
  split_ifs <;> omega

/-- Signed 8-bit `[-128, 127]` range inclusion for centered residues modulo `0 < m ≤ 255`. -/
theorem centeredRem_mem_int8_range {m : ℕ} (hm0 : 0 < m) (hm : m ≤ 255) (x : ℤ) :
    -128 ≤ Int.centeredRem x m ∧ Int.centeredRem x m ≤ 127 := by
  have h := abs_le.mp (abs_centeredRem_le_127 hm0 hm x)
  omega

/-- Sharpness witness for the signed-byte bound: `Int.centeredRem 127 255 = 127`. -/
@[simp, grind =]
theorem centeredRem_127_255 : Int.centeredRem 127 255 = 127 :=
  Int.valMinAbs_intCast_eq_self_of_bounds (by norm_num) (by norm_num)

/-- Sharp equivalence for the signed `INT8` and `INT32` worst-case accumulation condition:
`K * 127 ^ 2 < 2 ^ 31` holds if and only if `K ≤ 133144`. -/
@[simp, grind =]
theorem int8AccumSafeBound_iff (K : ℕ) : K * 127 ^ 2 < 2 ^ 31 ↔ K ≤ 133144 := by
  have h1 : 127 ^ 2 = 16129 := by norm_num
  have h2 : 2 ^ 31 = 2147483648 := by norm_num
  omega

private lemma abs_sum_mul_lt_two_pow_31 {K : ℕ} (hK : K ≤ 133144) {a b : Fin K → ℤ}
    (ha : ∀ k, |a k| ≤ 127) (hb : ∀ k, |b k| ≤ 127) :
    |∑ k : Fin K, a k * b k| < 2 ^ 31 := by
  have hsafe : ((K * 127 ^ 2 : ℕ) : ℤ) < (2 ^ 31 : ℤ) := by
    exact_mod_cast (int8AccumSafeBound_iff K).mpr hK
  calc |∑ k : Fin K, a k * b k|
      ≤ ∑ k : Fin K, |a k * b k| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k : Fin K, |a k| * |b k| := Finset.sum_congr rfl fun k _ ↦ abs_mul _ _
    _ ≤ ∑ _k : Fin K, (127 : ℤ) * 127 :=
        Finset.sum_le_sum fun k _ ↦ mul_le_mul (ha k) (hb k) (abs_nonneg _) (by norm_num)
    _ = ((K * 127 ^ 2 : ℕ) : ℤ) := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; push_cast; ring
    _ < 2 ^ 31 := hsafe

/-- Exact `INT32` non-overflow bound for one-limb centered-residue inner products: for `K ≤ 133144`
and `0 < m ≤ 255`, `|∑ k : Fin K, Int.centeredRem (x k) m * Int.centeredRem (y k) m| < 2 ^ 31`. -/
theorem abs_sum_centeredRem_mul_lt_two_pow_31 {K m : ℕ} (hK : K ≤ 133144) (hm0 : 0 < m)
    (hm : m ≤ 255) (x y : Fin K → ℤ) :
    |∑ k : Fin K, Int.centeredRem (x k) m * Int.centeredRem (y k) m| < 2 ^ 31 :=
  abs_sum_mul_lt_two_pow_31 hK (fun k ↦ abs_centeredRem_le_127 hm0 hm (x k))
    (fun k ↦ abs_centeredRem_le_127 hm0 hm (y k))

/-- Two-limb balanced base-128 Karatsuba byte-fit, `INT32` accumulation safety, and exact
reconstruction for any modulus `0 < m ≤ 16191` and inner-product length `K ≤ 133144`. -/
theorem twoLimb_base128_karatsuba_int8_int32_safe {K m : ℕ} (hK : K ≤ 133144) (hm0 : 0 < m)
    (hm : m ≤ 16191) (x y : Fin K → ℤ) :
    let ra := fun k ↦ Int.centeredRem (x k) m
    let rb := fun k ↦ Int.centeredRem (y k) m
    let a₀ := fun k ↦ Int.balancedLow (ra k) 128
    let a₁ := fun k ↦ Int.balancedHigh (ra k) 128
    let b₀ := fun k ↦ Int.balancedLow (rb k) 128
    let b₁ := fun k ↦ Int.balancedHigh (rb k) 128
    let P₀ := ∑ k : Fin K, a₀ k * b₀ k
    let Ps := ∑ k : Fin K, (a₀ k + a₁ k) * (b₀ k + b₁ k)
    let P₂ := ∑ k : Fin K, a₁ k * b₁ k
    (∀ k, |a₀ k| ≤ 64 ∧ |a₁ k| ≤ 63 ∧ |a₀ k + a₁ k| ≤ 127) ∧
      (∀ k, |b₀ k| ≤ 64 ∧ |b₁ k| ≤ 63 ∧ |b₀ k + b₁ k| ≤ 127) ∧
      |P₀| < 2 ^ 31 ∧ |Ps| < 2 ^ 31 ∧ |P₂| < 2 ^ 31 ∧
      ∑ k : Fin K, ra k * rb k = P₀ + 128 * (Ps - P₀ - P₂) + 16384 * P₂ := by
  dsimp only
  set ra : Fin K → ℤ := fun k ↦ Int.centeredRem (x k) m
  set rb : Fin K → ℤ := fun k ↦ Int.centeredRem (y k) m
  have ha : ∀ k, |Int.balancedLow (ra k) 128| ≤ 64 ∧ |Int.balancedHigh (ra k) 128| ≤ 63 ∧
      |Int.balancedLow (ra k) 128 + Int.balancedHigh (ra k) 128| ≤ 127 := fun k ↦ by
    have hrem : |ra k| ≤ 8095 := by
      have : NeZero m := ⟨hm0.ne'⟩
      have hlt := ZMod.val_lt (x k : ZMod m)
      dsimp only [ra]
      rw [Int.centeredRem, ZMod.valMinAbs_def_pos, abs_le]
      split_ifs <;> omega
    have h := Int.bdiv_bmod_bounds_of_even_of_abs_le (r := ra k) (B := 128) (H := 63)
      (by norm_num) (by decide) (by norm_num; omega)
    simpa [Int.balancedLow, Int.balancedHigh] using h
  have hb : ∀ k, |Int.balancedLow (rb k) 128| ≤ 64 ∧ |Int.balancedHigh (rb k) 128| ≤ 63 ∧
      |Int.balancedLow (rb k) 128 + Int.balancedHigh (rb k) 128| ≤ 127 := fun k ↦ by
    have hrem : |rb k| ≤ 8095 := by
      have : NeZero m := ⟨hm0.ne'⟩
      have hlt := ZMod.val_lt (y k : ZMod m)
      dsimp only [rb]
      rw [Int.centeredRem, ZMod.valMinAbs_def_pos, abs_le]
      split_ifs <;> omega
    have h := Int.bdiv_bmod_bounds_of_even_of_abs_le (r := rb k) (B := 128) (H := 63)
      (by norm_num) (by decide) (by norm_num; omega)
    simpa [Int.balancedLow, Int.balancedHigh] using h
  refine ⟨ha, hb,
    abs_sum_mul_lt_two_pow_31 hK (fun k ↦ le_trans (ha k).1 (by norm_num))
      (fun k ↦ le_trans (hb k).1 (by norm_num)),
    abs_sum_mul_lt_two_pow_31 hK (fun k ↦ (ha k).2.2) (fun k ↦ (hb k).2.2),
    abs_sum_mul_lt_two_pow_31 hK (fun k ↦ le_trans (ha k).2.1 (by norm_num))
      (fun k ↦ le_trans (hb k).2.1 (by norm_num)), ?_⟩
  have hsum : ∑ k : Fin K, ra k * rb k =
      ∑ k : Fin K, ((ra k).bmod 128 * (rb k).bmod 128 +
        (128 : ℤ) * (((ra k).bmod 128 + (ra k).bdiv 128) *
          ((rb k).bmod 128 + (rb k).bdiv 128) -
          (ra k).bmod 128 * (rb k).bmod 128 - (ra k).bdiv 128 * (rb k).bdiv 128) +
        (128 : ℤ) ^ 2 * ((ra k).bdiv 128 * (rb k).bdiv 128)) :=
    Finset.sum_congr rfl fun k _ ↦ Int.bdiv_bmod_karatsuba_mul 128 (ra k) (rb k)
  rw [hsum]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
    Int.balancedLow, Int.balancedHigh]
  ring

/-- Disproof of the literal `K = 133146` worst-case bound stated on lines 239 and 441:
`133146 * 127 ^ 2 = 2147511834` exceeds `2 ^ 31 = 2147483648`. -/
theorem not_int8AccumSafe_133146 : ¬ (133146 * 127 ^ 2 < 2 ^ 31) := by norm_num

/-- Disproof of `K = 133145`: `133145 * 127 ^ 2 = 2147495705` also exceeds `2 ^ 31`. -/
theorem not_int8AccumSafe_133145 : ¬ (133145 * 127 ^ 2 < 2 ^ 31) := by norm_num

/-- Explicit signed-`INT32` overflow witness at `K = 133146` and modulus `m = 255`: constant
centered-residue vectors with entry `Int.centeredRem 127 255 = 127` produce inner product
`2147511834 ≥ 2 ^ 31`, overflowing the signed 32-bit range `[-2 ^ 31, 2 ^ 31 - 1]`. -/
theorem sum_centeredRem_255_overflow_133146 :
    (∑ _k : Fin 133146, Int.centeredRem 127 255 * Int.centeredRem 127 255) = 2147511834 ∧
      (2 ^ 31 : ℤ) ≤ ∑ _k : Fin 133146, Int.centeredRem 127 255 * Int.centeredRem 127 255 := by
  rw [centeredRem_127_255, Finset.sum_const, Finset.card_fin]
  norm_num

/-- Explicit signed-`INT32` overflow witness at `K = 133145` and modulus `m = 255`: constant
centered-residue vectors with entry `Int.centeredRem 127 255 = 127` produce inner product
`2147495705 ≥ 2 ^ 31`. -/
theorem sum_centeredRem_255_overflow_133145 :
    (∑ _k : Fin 133145, Int.centeredRem 127 255 * Int.centeredRem 127 255) = 2147495705 ∧
      (2 ^ 31 : ℤ) ≤ ∑ _k : Fin 133145, Int.centeredRem 127 255 * Int.centeredRem 127 255 := by
  rw [centeredRem_127_255, Finset.sum_const, Finset.card_fin]
  norm_num

/-- Verification of the implementation cap `K ≤ 133000` (lines 442 and 1240): every `K ≤ 133000`
satisfies `K * 127 ^ 2 < 2 ^ 31`. -/
theorem int8AccumSafe_implCap : ∀ K ≤ 133000, K * 127 ^ 2 < 2 ^ 31 :=
  fun K hK ↦ (int8AccumSafeBound_iff K).mpr (by omega)

/-- Equivalence of the IEEE-754 binary64 modulus condition `q * m ^ 2 ≤ 4 * 2 ^ 53` with `q * m
^ 2 ≤ 2 ^ 55` and `(q : ℝ) * (m : ℝ) ^ 2 ≤ (2 : ℝ) ^ 55`. -/
theorem fp64ModulusBound_iff_real (q m : ℕ) :
    q * m ^ 2 ≤ 4 * 2 ^ 53 ↔ q * m ^ 2 ≤ 2 ^ 55 ∧ (q : ℝ) * (m : ℝ) ^ 2 ≤ (2 : ℝ) ^ 55 := by
  have h55 : (4 * 2 ^ 53 : ℕ) = 2 ^ 55 := by norm_num
  rw [h55]
  refine ⟨fun h ↦ ⟨h, ?_⟩, fun h ↦ h.1⟩
  exact_mod_cast h

/-- Exact equivalence of  (`q * m ^ 2 ≤ 2 ^ 55`) with
`(m : ℝ) ≤ Real.sqrt ((2 : ℝ) ^ 55 / (q : ℝ))` for every positive inner-product length `0 < q`. -/
theorem fp64ModulusBound_iff_le_sqrt {q : ℕ} (hq : 0 < q) (m : ℕ) :
    q * m ^ 2 ≤ 2 ^ 55 ↔ (m : ℝ) ≤ Real.sqrt ((2 : ℝ) ^ 55 / (q : ℝ)) := by
  have hq_real : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  rw [Real.le_sqrt (Nat.cast_nonneg m) (by positivity), le_div_iff₀' hq_real]
  exact ⟨fun h ↦ by exact_mod_cast h, fun h ↦ by exact_mod_cast h⟩

/-- Under  (`q * m ^ 2 ≤ 2 ^ 55`) and `0 < m`, left-to-right IEEE-754
binary64 rounded inner products (`FloatingPoint.rnDot 53`) of centered residues modulo `m`
evaluate with zero rounding error to the exact integer inner product. -/
theorem rnDot_binary64_centeredRem_eq {q m : ℕ} (hm0 : 0 < m) (hbound : q * m ^ 2 ≤ 2 ^ 55)
    (x y : Fin q → ℤ) :
    FloatingPoint.rnDot 53 (fun k ↦ (Int.centeredRem (x k) m : ℝ))
        (fun k ↦ (Int.centeredRem (y k) m : ℝ)) =
      ∑ k : Fin q, ((Int.centeredRem (x k) m * Int.centeredRem (y k) m : ℤ) : ℝ) := by
  refine FloatingPoint.rnDot_binary64_eq_of_half_bound _ _ (fun k ↦ ?_) (fun k ↦ ?_) hbound
  · have : NeZero m := ⟨hm0.ne'⟩
    have hlt := ZMod.val_lt (x k : ZMod m)
    rw [Int.centeredRem, ZMod.valMinAbs_def_pos]
    split_ifs <;> omega
  · have : NeZero m := ⟨hm0.ne'⟩
    have hlt := ZMod.val_lt (y k : ZMod m)
    rw [Int.centeredRem, ZMod.valMinAbs_def_pos]
    split_ifs <;> omega

/-- Sharp evaluation of  at `K = 4096`: `4096 * m ^ 2 ≤ 2 ^ 55` holds if and
only if `m ≤ 2965820`. -/
@[simp, grind =]
theorem fp64ModulusBound_4096_iff (m : ℕ) : 4096 * m ^ 2 ≤ 2 ^ 55 ↔ m ≤ 2965820 := by
  constructor
  · intro h
    by_contra hgt
    have hm : 2965821 ≤ m := by omega
    have hsq : 4096 * 2965821 ^ 2 ≤ 4096 * m ^ 2 :=
      Nat.mul_le_mul_left 4096 (Nat.pow_le_pow_left hm 2)
    have hhi : 2 ^ 55 < 4096 * 2965821 ^ 2 := by norm_num
    omega
  · intro hm
    calc 4096 * m ^ 2 ≤ 4096 * 2965820 ^ 2 := Nat.mul_le_mul_left 4096 (Nat.pow_le_pow_left hm 2)
      _ ≤ 2 ^ 55 := by norm_num

/-- Disproof of `m = 2965821` against  at `K = 4096` (line 480):
`4096 * 2965821 ^ 2 = 36028801859751936 > 2 ^ 55 = 36028797018963968`. -/
theorem not_fp64ModulusBound_4096_2965821 : ¬ (4096 * 2965821 ^ 2 ≤ 2 ^ 55) := by norm_num

/-- Companion discrete floor bound for odd `m = 2965821` at `K = 4096`: centered residues satisfy
`|Int.centeredRem x 2965821| ≤ 2965821 / 2 = 1482910` and `4096 * (2965821 / 2) ^ 2 ≤ 2 ^ 53`. -/
theorem fp64CenteredFloorBound_4096_2965821 :
    (∀ x : ℤ, |Int.centeredRem x 2965821| ≤ (2965821 / 2 : ℕ)) ∧
      4096 * (2965821 / 2) ^ 2 ≤ 2 ^ 53 := by
  refine ⟨fun x ↦ ?_, by norm_num⟩
  have hlt := ZMod.val_lt (x : ZMod 2965821)
  rw [Int.centeredRem, ZMod.valMinAbs_def_pos, abs_le]
  split_ifs <;> omega

/-- Because `4096 * (2965821 / 2) ^ 2 ≤ 2 ^ 53`, IEEE-754 binary64 rounded inner products of
centered residues modulo `2965821` of length `4096` remain exact despite violating
`4096 * m ^ 2 ≤ 2 ^ 55`. -/
theorem rnDot_binary64_centeredRem_2965821_eq (x y : Fin 4096 → ℤ) :
    FloatingPoint.rnDot 53 (fun k ↦ (Int.centeredRem (x k) 2965821 : ℝ))
        (fun k ↦ (Int.centeredRem (y k) 2965821 : ℝ)) =
      ∑ k : Fin 4096, ((Int.centeredRem (x k) 2965821 * Int.centeredRem (y k) 2965821 : ℤ) : ℝ) :=
  FloatingPoint.rnDot_intCast_eq_of_uniform_bound (by omega : 1 ≤ 53) _ _
    (fun k ↦ by
      have h := fp64CenteredFloorBound_4096_2965821.1 (x k)
      rw [Int.abs_eq_natAbs] at h; exact_mod_cast h)
    (fun k ↦ by
      have h := fp64CenteredFloorBound_4096_2965821.1 (y k)
      rw [Int.abs_eq_natAbs] at h; exact_mod_cast h)
    fp64CenteredFloorBound_4096_2965821.2

end BackendBounds

/-! ### 2. The 54 One-Limb Maximal Prime-Power Moduli (`m ≤ 255`) -/

section OneLimbModuli

/-- The 54 maximal prime powers `m ≤ 255` in strictly descending order, used as the one-limb
AMX-INT8 and SVE2-i8mm moduli (1 GEMM per modulus). -/
def amxOneLimbModuli : List ℕ :=
  [251, 243, 241, 239, 233, 229, 227, 223, 211, 199, 197, 193, 191, 181, 179, 173, 169, 167, 163,
   157, 151, 149, 139, 137, 131, 128, 127, 125, 121, 113, 109, 107, 103, 101, 97, 89, 83, 79, 73,
   71, 67, 61, 59, 53, 49, 47, 43, 41, 37, 31, 29, 23, 19, 17]

theorem amxOneLimbModuli_def :
    amxOneLimbModuli =
      [251, 243, 241, 239, 233, 229, 227, 223, 211, 199, 197, 193, 191, 181, 179, 173, 169, 167,
       163, 157, 151, 149, 139, 137, 131, 128, 127, 125, 121, 113, 109, 107, 103, 101, 97, 89,
       83, 79, 73, 71, 67, 61, 59, 53, 49, 47, 43, 41, 37, 31, 29, 23, 19, 17] := by rfl

/-- `amxOneLimbModuli` contains exactly 54 moduli. -/
@[simp, grind =]
theorem amxOneLimbModuli_length : amxOneLimbModuli.length = 54 := by rfl

private def isStrictDesc : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => (b < a) && isStrictDesc (b :: rest)

private lemma pairwise_gt_of_isStrictDesc :
    ∀ {l : List ℕ}, isStrictDesc l = true → l.Pairwise (· > ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: rest, h => by
    simp only [isStrictDesc, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := pairwise_gt_of_isStrictDesc h.2
    rw [List.pairwise_cons]
    refine ⟨fun x hx ↦ ?_, ih⟩
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact h.1
    · exact Nat.lt_trans ((List.pairwise_cons.mp ih).1 x hx') h.1

private lemma bounds_of_pairwise_gt {a : ℕ} {rest : List ℕ} {lo hi : ℕ}
    (hpw : (a :: rest).Pairwise (· > ·)) (hhi : a ≤ hi)
    (hlo : lo ≤ (a :: rest).getLast (List.cons_ne_nil a rest)) :
    ∀ x ∈ a :: rest, lo ≤ x ∧ x ≤ hi := by
  induction rest generalizing a with
  | nil =>
    intro x hx; rcases List.mem_singleton.mp hx with rfl; exact ⟨hlo, hhi⟩
  | cons b tail ih =>
    have hcons := List.pairwise_cons.mp hpw
    have hba : b < a := hcons.1 b List.mem_cons_self
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · have hb_bounds := ih hcons.2 (le_trans (Nat.le_of_lt hba) hhi) hlo b List.mem_cons_self
      exact ⟨le_trans hb_bounds.1 (Nat.le_of_lt hba), hhi⟩
    · exact ih hcons.2 (le_trans (Nat.le_of_lt hba) hhi) hlo x hx'

/-- Strict descending order of `amxOneLimbModuli`. -/
theorem amxOneLimbModuli_pairwise_gt : amxOneLimbModuli.Pairwise (· > ·) :=
  pairwise_gt_of_isStrictDesc rfl

/-- Every modulus `m ∈ amxOneLimbModuli` satisfies `17 ≤ m ∧ m ≤ 251`. -/
theorem amxOneLimbModuli_mem_Icc : ∀ m ∈ amxOneLimbModuli, 17 ≤ m ∧ m ≤ 251 :=
  bounds_of_pairwise_gt amxOneLimbModuli_pairwise_gt (by decide) (by decide)

/-- Every modulus `m ∈ amxOneLimbModuli` is positive and at most `255`. -/
theorem amxOneLimbModuli_pos_and_le : ∀ m ∈ amxOneLimbModuli, 0 < m ∧ m ≤ 255 := by
  intro m hm; have h := amxOneLimbModuli_mem_Icc m hm; omega

private def oneLimbBase (m : ℕ) : ℕ :=
  if m = 243 then 3 else if m = 169 then 13 else if m = 128 then 2
  else if m = 125 then 5 else if m = 121 then 11 else if m = 49 then 7 else m

private def oneLimbExp (m : ℕ) : ℕ :=
  if m = 243 then 5 else if m = 169 then 2 else if m = 128 then 7
  else if m = 125 then 3 else if m = 121 then 2 else if m = 49 then 2 else 1

private def oneLimbRep (p : ℕ) : ℕ :=
  if p = 2 then 128 else if p = 3 then 243 else if p = 5 then 125
  else if p = 7 then 49 else if p = 11 then 121 else if p = 13 then 169 else p

private lemma oneLimb_factor_half1 :
    ∀ m ∈ amxOneLimbModuli.take 27,
      Nat.Prime (oneLimbBase m) ∧ 0 < oneLimbExp m ∧
        oneLimbBase m ^ oneLimbExp m = m ∧ oneLimbRep (oneLimbBase m) = m := by
  have heq : amxOneLimbModuli.take 27 =
      [251, 243, 241, 239, 233, 229, 227, 223, 211, 199, 197, 193, 191, 181,
        179, 173, 169, 167, 163, 157, 151, 149, 139, 137, 131, 128, 127] := rfl
  rw [heq]
  simp only [List.forall_mem_cons]
  norm_num [oneLimbBase, oneLimbExp, oneLimbRep]

private lemma oneLimb_factor_half2 :
    ∀ m ∈ amxOneLimbModuli.drop 27,
      Nat.Prime (oneLimbBase m) ∧ 0 < oneLimbExp m ∧
        oneLimbBase m ^ oneLimbExp m = m ∧ oneLimbRep (oneLimbBase m) = m := by
  have heq : amxOneLimbModuli.drop 27 =
      [125, 121, 113, 109, 107, 103, 101, 97, 89, 83, 79, 73, 71, 67, 61, 59,
        53, 49, 47, 43, 41, 37, 31, 29, 23, 19, 17] := rfl
  rw [heq]
  simp only [List.forall_mem_cons]
  norm_num [oneLimbBase, oneLimbExp, oneLimbRep]

private lemma oneLimb_factor_spec :
    ∀ m ∈ amxOneLimbModuli,
      Nat.Prime (oneLimbBase m) ∧ 0 < oneLimbExp m ∧
        oneLimbBase m ^ oneLimbExp m = m ∧ oneLimbRep (oneLimbBase m) = m := by
  intro m hm
  rw [← List.take_append_drop 27 amxOneLimbModuli, List.mem_append] at hm
  exact hm.elim (oneLimb_factor_half1 m) (oneLimb_factor_half2 m)

/-- Every element of `amxOneLimbModuli` is a prime power (`IsPrimePow`). -/
theorem amxOneLimbModuli_isPrimePow : ∀ m ∈ amxOneLimbModuli, IsPrimePow m := by
  intro m hm
  obtain ⟨hp, hk, heq, _⟩ := oneLimb_factor_spec m hm
  exact (isPrimePow_nat_iff m).mpr ⟨oneLimbBase m, oneLimbExp m, hp, hk, heq⟩

/-- All 54 moduli in `amxOneLimbModuli` are pairwise coprime. -/
theorem amxOneLimbModuli_pairwise_coprime : amxOneLimbModuli.Pairwise Nat.Coprime := by
  refine List.Pairwise.imp_of_mem ?_ amxOneLimbModuli_pairwise_gt
  intro a b ha hb hab
  obtain ⟨hpa, _, hpow_a, hrep_a⟩ := oneLimb_factor_spec a ha
  obtain ⟨hpb, _, hpow_b, hrep_b⟩ := oneLimb_factor_spec b hb
  have hne_base : oneLimbBase a ≠ oneLimbBase b := by
    intro heq; have : a = b := by rw [← hrep_a, heq, hrep_b]
    omega
  rw [← hpow_a, ← hpow_b]
  exact ((Nat.coprime_primes hpa hpb).mpr hne_base).pow _ _

private def sieve13 (n : ℕ) : Bool :=
  n % 2 != 0 && n % 3 != 0 && n % 5 != 0 && n % 7 != 0 && n % 11 != 0 && n % 13 != 0

private lemma sieve13_of_prime_ge_17 {p : ℕ} (hp : Nat.Prime p) (h17 : 17 ≤ p) :
    sieve13 p = true := by
  have hnd : ∀ q : ℕ, q < 17 → 2 ≤ q → p % q ≠ 0 := by
    intro q hq17 hq2 hmod
    rcases hp.eq_one_or_self_of_dvd q (Nat.dvd_of_mod_eq_zero hmod) with rfl | rfl <;> omega
  simp only [sieve13, Bool.and_eq_true, bne_iff_ne, ne_eq]
  exact ⟨⟨⟨⟨⟨hnd 2 (by omega) (by omega), hnd 3 (by omega) (by omega)⟩,
    hnd 5 (by omega) (by omega)⟩, hnd 7 (by omega) (by omega)⟩,
    hnd 11 (by omega) (by omega)⟩, hnd 13 (by omega) (by omega)⟩

private lemma sieve_range_mem {lo cnt p : ℕ}
    (hall : (List.range cnt).all (fun i ↦ !sieve13 (lo + i) ||
      amxOneLimbModuli.contains (lo + i)) = true)
    (hlo : lo ≤ p) (hhi : p < lo + cnt) (hs : sieve13 p = true) :
    p ∈ amxOneLimbModuli := by
  have h := List.all_eq_true.mp hall (p - lo) (List.mem_range.mpr (by omega))
  rw [show lo + (p - lo) = p by omega, hs] at h
  simpa using h

private lemma oneLimbRep_mem_of_prime {p : ℕ} (hp : Nat.Prime p) (hle : p ≤ 255) :
    oneLimbRep p ∈ amxOneLimbModuli ∧ p ∣ oneLimbRep p ∧
      ∃ k : ℕ, 1 ≤ k ∧ oneLimbRep p = p ^ k := by
  by_cases h17 : p < 17
  · have hp2 : 2 ≤ p := hp.two_le
    interval_cases p <;> norm_num at hp
    · exact ⟨by decide, by norm_num [oneLimbRep], 7, by omega, by norm_num [oneLimbRep]⟩
    · exact ⟨by decide, by norm_num [oneLimbRep], 5, by omega, by norm_num [oneLimbRep]⟩
    · exact ⟨by decide, by norm_num [oneLimbRep], 3, by omega, by norm_num [oneLimbRep]⟩
    · exact ⟨by decide, by norm_num [oneLimbRep], 2, by omega, by norm_num [oneLimbRep]⟩
    · exact ⟨by decide, by norm_num [oneLimbRep], 2, by omega, by norm_num [oneLimbRep]⟩
    · exact ⟨by decide, by norm_num [oneLimbRep], 2, by omega, by norm_num [oneLimbRep]⟩
  · push Not at h17
    have hrep : oneLimbRep p = p := by simp only [oneLimbRep]; split_ifs <;> omega
    rw [hrep]
    refine ⟨?_, dvd_rfl, 1, le_rfl, (pow_one p).symm⟩
    have hs := sieve13_of_prime_ge_17 hp h17
    by_cases h77 : p < 77
    · exact sieve_range_mem (lo := 17) (cnt := 60) rfl h17 (by omega) hs
    · by_cases h137 : p < 137
      · exact sieve_range_mem (lo := 77) (cnt := 60) rfl (by omega) (by omega) hs
      · by_cases h197 : p < 197
        · exact sieve_range_mem (lo := 137) (cnt := 60) rfl (by omega) (by omega) hs
        · exact sieve_range_mem (lo := 197) (cnt := 60) rfl (by omega) (by omega) hs

/-- Every prime `p ≤ 255` divides at least one modulus in `amxOneLimbModuli`. -/
theorem exists_mem_amxOneLimbModuli_prime_dvd {p : ℕ} (hp : Nat.Prime p) (hle : p ≤ 255) :
    ∃ m ∈ amxOneLimbModuli, p ∣ m := by
  obtain ⟨hmem, hdvd, _⟩ := oneLimbRep_mem_of_prime hp hle
  exact ⟨oneLimbRep p, hmem, hdvd⟩

/-- Maximality of `amxOneLimbModuli` on `[2, 255]`: no integer in `[2, 255]` is coprime to all 54
elements of `amxOneLimbModuli`. -/
theorem not_forall_coprime_amxOneLimbModuli {n : ℕ} (hn2 : 2 ≤ n) (hn255 : n ≤ 255) :
    ¬ ∀ m ∈ amxOneLimbModuli, Nat.Coprime n m := by
  intro hall
  have hp : Nat.Prime n.minFac := Nat.minFac_prime (by omega)
  have hple : n.minFac ≤ 255 := le_trans (Nat.minFac_le (by omega)) hn255
  obtain ⟨m, hm, hdvd⟩ := exists_mem_amxOneLimbModuli_prime_dvd hp hple
  have hdvd1 : n.minFac ∣ n.gcd m := Nat.dvd_gcd (Nat.minFac_dvd n) hdvd
  rw [(hall m hm).gcd_eq_one] at hdvd1
  exact hp.not_dvd_one hdvd1

/-- Sharp cardinality theorem on `[2, 255]`: **every** pairwise-coprime finite set `S ⊆ [2, 255]`
has cardinality `S.card ≤ 54`, and `amxOneLimbModuli.toFinset` attains `54`. -/
theorem card_le_54_of_pairwise_coprime_le_255 {S : Finset ℕ}
    (hS : ∀ m ∈ S, 2 ≤ m ∧ m ≤ 255) (hcop : (S : Set ℕ).Pairwise Nat.Coprime) :
    S.card ≤ 54 ∧ amxOneLimbModuli.toFinset.card = 54 := by
  have hcard54 : amxOneLimbModuli.toFinset.card = 54 := by
    rw [List.toFinset_card_of_nodup (amxOneLimbModuli_pairwise_gt.imp (by omega))]
    exact amxOneLimbModuli_length
  refine ⟨?_, hcard54⟩
  rw [← hcard54]
  refine Finset.card_le_card_of_injOn (fun x ↦ oneLimbRep x.minFac) (fun x hx ↦ ?_) ?_
  · obtain ⟨hx2, hx255⟩ := hS x hx
    have hp := Nat.minFac_prime (by omega : x ≠ 1)
    exact List.mem_toFinset.mpr
      (oneLimbRep_mem_of_prime hp (le_trans (Nat.minFac_le (by omega)) hx255)).1
  · intro x hx y hy hfeq
    dsimp only at hfeq
    by_contra hne
    obtain ⟨hx2, hx255⟩ := hS x hx
    obtain ⟨hy2, hy255⟩ := hS y hy
    have hpx := Nat.minFac_prime (by omega : x ≠ 1)
    have hpy := Nat.minFac_prime (by omega : y ≠ 1)
    obtain ⟨_, hdvd_rx, _⟩ :=
      oneLimbRep_mem_of_prime hpx (le_trans (Nat.minFac_le (by omega)) hx255)
    obtain ⟨_, _, ky, _, hpow_y⟩ :=
      oneLimbRep_mem_of_prime hpy (le_trans (Nat.minFac_le (by omega)) hy255)
    rw [hfeq, hpow_y] at hdvd_rx
    have hdvd_py : x.minFac ∣ y.minFac := hpx.dvd_of_dvd_pow hdvd_rx
    have hpeq : x.minFac = y.minFac :=
      (hpy.eq_one_or_self_of_dvd _ hdvd_py).resolve_left hpx.ne_one
    have hdvd_one : x.minFac ∣ x.gcd y := Nat.dvd_gcd (Nat.minFac_dvd x) (hpeq ▸ Nat.minFac_dvd y)
    rw [(hcop hx hy hne).gcd_eq_one] at hdvd_one
    exact hpx.not_dvd_one hdvd_one

end OneLimbModuli

/-! ### 3. Two-Limb AMX Primes and Binary64 Prime Pool -/

section ModuliPools

private def amxC1 : List ℕ :=
  [16189, 16187, 16183, 16141, 16139, 16127, 16111, 16103, 16097, 16091, 16087, 16073, 16069,
   16067, 16063, 16061, 16057, 16033, 16007, 16001, 15991, 15973, 15971, 15959, 15937]
private def amxC2 : List ℕ :=
  [15923, 15919, 15913, 15907, 15901, 15889, 15887, 15881, 15877, 15859, 15823, 15817, 15809,
   15803, 15797, 15791, 15787, 15773, 15767, 15761, 15749, 15739, 15737, 15733, 15731]
private def amxC3 : List ℕ :=
  [15727, 15683, 15679, 15671, 15667, 15661, 15649, 15647, 15643, 15641, 15629, 15619, 15607,
   15601, 15583, 15581, 15569, 15559, 15551, 15541, 15527, 15511, 15497, 15493, 15473]
private def amxC4 : List ℕ :=
  [15467, 15461, 15451, 15443, 15439, 15427, 15413, 15401, 15391, 15383, 15377, 15373, 15361,
   15359, 15349, 15331, 15329, 15319, 15313, 15307, 15299, 15289, 15287, 15277, 15271]
private def amxC5 : List ℕ :=
  [15269, 15263, 15259, 15241, 15233, 15227, 15217, 15199, 15193, 15187, 15173, 15161, 15149,
   15139, 15137, 15131, 15121, 15107, 15101, 15091, 15083, 15077, 15073, 15061, 15053]
private def amxC6 : List ℕ :=
  [15031, 15017, 15013, 14983, 14969, 14957, 14951, 14947, 14939, 14929, 14923, 14897, 14891,
   14887, 14879, 14869, 14867, 14851, 14843, 14831, 14827, 14821, 14813, 14797, 14783]
private def amxC7 : List ℕ :=
  [14779, 14771, 14767, 14759, 14753, 14747, 14741, 14737, 14731, 14723, 14717, 14713, 14699,
   14683, 14669, 14657, 14653, 14639, 14633, 14629, 14627, 14621, 14593, 14591, 14563]
private def amxC8 : List ℕ :=
  [14561, 14557, 14551, 14549, 14543, 14537, 14533, 14519, 14503, 14489, 14479, 14461, 14449,
   14447, 14437, 14431, 14423, 14419, 14411, 14407, 14401, 14389, 14387, 14369, 14347]
private def amxC9 : List ℕ :=
  [14341, 14327, 14323, 14321, 14303, 14293, 14281, 14251, 14249, 14243, 14221, 14207, 14197,
   14177, 14173, 14159, 14153, 14149, 14143, 14107, 14087, 14083, 14081, 14071, 14057]
private def amxC10 : List ℕ :=
  [14051, 14033, 14029, 14011, 14009, 13999, 13997, 13967, 13963, 13933, 13931, 13921, 13913,
   13907, 13903, 13901, 13883, 13879, 13877, 13873, 13859, 13841, 13831, 13829, 13807]
private def amxC11 : List ℕ :=
  [13799, 13789, 13781, 13763, 13759, 13757, 13751, 13729, 13723, 13721, 13711, 13709, 13697,
   13693, 13691, 13687, 13681, 13679, 13669, 13649, 13633, 13627, 13619, 13613, 13597]

private def amxG1 : List ℕ := (amxC1 ++ amxC2) ++ (amxC3 ++ amxC4)
private def amxG2 : List ℕ := (amxC5 ++ amxC6) ++ (amxC7 ++ amxC8)
private def amxG3 : List ℕ := (amxC9 ++ amxC10) ++ amxC11

/-- The 275 largest primes in `(255, 16191]` in strictly descending order (`16189` down to
`13597`), used as two-limb base-128 Karatsuba moduli on AMX-INT8 and SVE2-i8mm (3 GEMMs each). -/
def amxTwoLimbPrimes : List ℕ := (amxG1 ++ amxG2) ++ amxG3

/-- `amxTwoLimbPrimes` contains exactly 275 primes. -/
@[simp, grind =]
theorem amxTwoLimbPrimes_length : amxTwoLimbPrimes.length = 275 := by
  have h1 : amxG1.length = 100 := by simp only [amxG1, List.length_append]; rfl
  have h2 : amxG2.length = 100 := by simp only [amxG2, List.length_append]; rfl
  have h3 : amxG3.length = 75 := by simp only [amxG3, List.length_append]; rfl
  simp only [amxTwoLimbPrimes, List.length_append, h1, h2, h3]

private lemma amxC1_prime : ∀ p ∈ amxC1, Nat.Prime p := by
  rw [amxC1]; simp only [List.forall_mem_cons]; norm_num
private lemma amxC2_prime : ∀ p ∈ amxC2, Nat.Prime p := by
  rw [amxC2]; simp only [List.forall_mem_cons]; norm_num
private lemma amxC3_prime : ∀ p ∈ amxC3, Nat.Prime p := by
  rw [amxC3]; simp only [List.forall_mem_cons]; norm_num
private lemma amxC4_prime : ∀ p ∈ amxC4, Nat.Prime p := by
  rw [amxC4]; simp only [List.forall_mem_cons]; norm_num
private lemma amxC5_prime : ∀ p ∈ amxC5, Nat.Prime p := by
  rw [amxC5]; simp only [List.forall_mem_cons]; norm_num
private lemma amxC6_prime : ∀ p ∈ amxC6, Nat.Prime p := by
  rw [amxC6]; simp only [List.forall_mem_cons]; norm_num
private lemma amxC7_prime : ∀ p ∈ amxC7, Nat.Prime p := by
  rw [amxC7]; simp only [List.forall_mem_cons]; norm_num
private lemma amxC8_prime : ∀ p ∈ amxC8, Nat.Prime p := by
  rw [amxC8]; simp only [List.forall_mem_cons]; norm_num
private lemma amxC9_prime : ∀ p ∈ amxC9, Nat.Prime p := by
  rw [amxC9]; simp only [List.forall_mem_cons]; norm_num
private lemma amxC10_prime : ∀ p ∈ amxC10, Nat.Prime p := by
  rw [amxC10]; simp only [List.forall_mem_cons]; norm_num
private lemma amxC11_prime : ∀ p ∈ amxC11, Nat.Prime p := by
  rw [amxC11]; simp only [List.forall_mem_cons]; norm_num

/-- Every element of `amxTwoLimbPrimes` is prime (`Nat.Prime`). -/
theorem amxTwoLimbPrimes_prime : ∀ p ∈ amxTwoLimbPrimes, Nat.Prime p := by
  intro p hp
  simp only [amxTwoLimbPrimes, amxG1, amxG2, amxG3, List.mem_append] at hp
  rcases hp with (((h1 | h2) | (h3 | h4)) | ((h5 | h6) | (h7 | h8))) | ((h9 | h10) | h11)
  · exact amxC1_prime p h1
  · exact amxC2_prime p h2
  · exact amxC3_prime p h3
  · exact amxC4_prime p h4
  · exact amxC5_prime p h5
  · exact amxC6_prime p h6
  · exact amxC7_prime p h7
  · exact amxC8_prime p h8
  · exact amxC9_prime p h9
  · exact amxC10_prime p h10
  · exact amxC11_prime p h11

private lemma pairwise_gt_append_bounds {l₁ l₂ : List ℕ} {lo₁ hi₁ lo₂ hi₂ : ℕ}
    (hpw₁ : l₁.Pairwise (· > ·)) (hpw₂ : l₂.Pairwise (· > ·))
    (hb₁ : ∀ x ∈ l₁, lo₁ ≤ x ∧ x ≤ hi₁) (hb₂ : ∀ x ∈ l₂, lo₂ ≤ x ∧ x ≤ hi₂)
    (hlink : lo₂ ≤ hi₂ ∧ hi₂ < lo₁ ∧ lo₁ ≤ hi₁) :
    (l₁ ++ l₂).Pairwise (· > ·) ∧ ∀ x ∈ l₁ ++ l₂, lo₂ ≤ x ∧ x ≤ hi₁ := by
  refine ⟨List.pairwise_append.mpr ⟨hpw₁, hpw₂, fun x hx y hy ↦ ?_⟩, fun x hx ↦ ?_⟩
  · have := (hb₁ x hx).1; have := (hb₂ y hy).2; omega
  · rcases List.mem_append.mp hx with h | h
    · have := hb₁ x h; omega
    · have := hb₂ x h; omega

private def checkDescBounds (lo hi : ℕ) : List ℕ → Bool
  | [] => false
  | x :: xs => (x == hi) && isStrictDesc (x :: xs) &&
      ((x :: xs).getLast (List.cons_ne_nil x xs) == lo)

private lemma pw_and_bounds_of_check {l : List ℕ} {lo hi : ℕ}
    (h : checkDescBounds lo hi l = true) :
    l.Pairwise (· > ·) ∧ ∀ x ∈ l, lo ≤ x ∧ x ≤ hi := by
  cases l with
  | nil => simp [checkDescBounds] at h
  | cons a r =>
    simp only [checkDescBounds, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, hd⟩, hlast⟩ := h
    have hpw := pairwise_gt_of_isStrictDesc hd
    exact ⟨hpw, bounds_of_pairwise_gt hpw le_rfl (hlast ▸ le_rfl)⟩

private lemma amxTwoLimbPrimes_pw_and_Icc :
    amxTwoLimbPrimes.Pairwise (· > ·) ∧ ∀ p ∈ amxTwoLimbPrimes, 13597 ≤ p ∧ p ≤ 16189 := by
  have s1 := pw_and_bounds_of_check (l := amxC1) (lo := 15937) (hi := 16189) rfl
  have s2 := pw_and_bounds_of_check (l := amxC2) (lo := 15731) (hi := 15923) rfl
  have s3 := pw_and_bounds_of_check (l := amxC3) (lo := 15473) (hi := 15727) rfl
  have s4 := pw_and_bounds_of_check (l := amxC4) (lo := 15271) (hi := 15467) rfl
  have s5 := pw_and_bounds_of_check (l := amxC5) (lo := 15053) (hi := 15269) rfl
  have s6 := pw_and_bounds_of_check (l := amxC6) (lo := 14783) (hi := 15031) rfl
  have s7 := pw_and_bounds_of_check (l := amxC7) (lo := 14563) (hi := 14779) rfl
  have s8 := pw_and_bounds_of_check (l := amxC8) (lo := 14347) (hi := 14561) rfl
  have s9 := pw_and_bounds_of_check (l := amxC9) (lo := 14057) (hi := 14341) rfl
  have s10 := pw_and_bounds_of_check (l := amxC10) (lo := 13807) (hi := 14051) rfl
  have s11 := pw_and_bounds_of_check (l := amxC11) (lo := 13597) (hi := 13799) rfl
  have g12 := pairwise_gt_append_bounds s1.1 s2.1 s1.2 s2.2 (by omega)
  have g34 := pairwise_gt_append_bounds s3.1 s4.1 s3.2 s4.2 (by omega)
  have g56 := pairwise_gt_append_bounds s5.1 s6.1 s5.2 s6.2 (by omega)
  have g78 := pairwise_gt_append_bounds s7.1 s8.1 s7.2 s8.2 (by omega)
  have g910 := pairwise_gt_append_bounds s9.1 s10.1 s9.2 s10.2 (by omega)
  have g1 := pairwise_gt_append_bounds g12.1 g34.1 g12.2 g34.2 (by omega)
  have g2 := pairwise_gt_append_bounds g56.1 g78.1 g56.2 g78.2 (by omega)
  have g3 := pairwise_gt_append_bounds g910.1 s11.1 g910.2 s11.2 (by omega)
  have g12_all := pairwise_gt_append_bounds g1.1 g2.1 g1.2 g2.2 (by omega)
  exact pairwise_gt_append_bounds g12_all.1 g3.1 g12_all.2 g3.2 (by omega)

/-- Strict descending order of `amxTwoLimbPrimes`. -/
theorem amxTwoLimbPrimes_pairwise_gt : amxTwoLimbPrimes.Pairwise (· > ·) :=
  amxTwoLimbPrimes_pw_and_Icc.1

/-- Every element `p ∈ amxTwoLimbPrimes` lies in `(255, 16191]` (`13597 ≤ p ≤ 16189`). -/
theorem amxTwoLimbPrimes_bounds : ∀ p ∈ amxTwoLimbPrimes, 255 < p ∧ p ≤ 16191 := by
  intro p hp; have h := amxTwoLimbPrimes_pw_and_Icc.2 p hp; omega

/-- The full 329-modulus hybrid AMX-INT8 and SVE2-i8mm pool `amxOneLimbModuli ++ amxTwoLimbPrimes`
(54 one-limb prime powers `≤ 255` followed by 275 two-limb primes in `(255, 16191]`). -/
def amxModuliPool : List ℕ := amxOneLimbModuli ++ amxTwoLimbPrimes

theorem amxModuliPool_def : amxModuliPool = amxOneLimbModuli ++ amxTwoLimbPrimes := by rfl

/-- `amxModuliPool` contains `329` moduli (`54 + 275`). -/
@[simp, grind =]
theorem amxModuliPool_length : amxModuliPool.length = 329 := by
  rw [amxModuliPool_def, List.length_append, amxOneLimbModuli_length, amxTwoLimbPrimes_length]

/-- Every modulus in `amxModuliPool` is positive and at most `16191`. -/
theorem amxModuliPool_pos_and_le : ∀ m ∈ amxModuliPool, 0 < m ∧ m ≤ 16191 := by
  intro m hm
  rw [amxModuliPool_def, List.mem_append] at hm
  rcases hm with h1 | h2
  · have h := amxOneLimbModuli_pos_and_le m h1; omega
  · have h := amxTwoLimbPrimes_bounds m h2; omega

/-- All 329 moduli in `amxModuliPool` are pairwise coprime. -/
theorem amxModuliPool_pairwise_coprime : amxModuliPool.Pairwise Nat.Coprime := by
  rw [amxModuliPool_def]
  refine List.pairwise_append.mpr ⟨amxOneLimbModuli_pairwise_coprime, ?_, ?_⟩
  · refine List.Pairwise.imp_of_mem ?_ amxTwoLimbPrimes_pairwise_gt
    intro a b ha hb hab
    exact (Nat.coprime_primes (amxTwoLimbPrimes_prime a ha) (amxTwoLimbPrimes_prime b hb)).mpr
      (by omega)
  · intro m hm p hp
    obtain ⟨hm0, hm255⟩ := amxOneLimbModuli_pos_and_le m hm
    obtain ⟨hp255, _⟩ := amxTwoLimbPrimes_bounds p hp
    exact ((amxTwoLimbPrimes_prime p hp).coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt hm0 (by omega))).symm

private def fpC1 : List ℕ :=
  [2965819, 2965811, 2965799, 2965793, 2965783, 2965777, 2965763, 2965757, 2965733, 2965717,
   2965693, 2965687, 2965681, 2965631, 2965609, 2965603, 2965601, 2965591, 2965579, 2965561,
   2965549, 2965541, 2965537, 2965519, 2965499]
private def fpC2 : List ℕ :=
  [2965483, 2965481, 2965477, 2965471, 2965421, 2965411, 2965397, 2965381, 2965379, 2965373,
   2965363, 2965357, 2965351, 2965331, 2965307, 2965289, 2965253, 2965247, 2965223, 2965211,
   2965199, 2965189, 2965177, 2965153, 2965147]
private def fpC3 : List ℕ :=
  [2965141, 2965139, 2965117, 2965111, 2965099, 2965097, 2965093, 2965087, 2965073, 2965043,
   2965037, 2965033, 2965019, 2965003, 2964971, 2964967, 2964947, 2964943, 2964883, 2964881,
   2964869, 2964859, 2964853, 2964839]
private def fpC4 : List ℕ :=
  [2964827, 2964823, 2964821, 2964811, 2964743, 2964739, 2964737, 2964727, 2964719, 2964697,
   2964671, 2964667, 2964617, 2964601, 2964581, 2964571, 2964557, 2964553, 2964547, 2964527,
   2964523, 2964509, 2964497, 2964491]
private def fpC5 : List ℕ :=
  [2964461, 2964433, 2964427, 2964413, 2964397, 2964383, 2964371, 2964359, 2964349, 2964347,
   2964331, 2964319, 2964301, 2964289, 2964277, 2964257, 2964253, 2964233, 2964229, 2964211,
   2964191, 2964163, 2964161, 2964151]
private def fpC6 : List ℕ :=
  [2964121, 2964097, 2964089, 2964077, 2964067, 2964041, 2964011, 2963999, 2963977, 2963971,
   2963957, 2963953, 2963951, 2963923, 2963911, 2963903, 2963881, 2963869, 2963837, 2963833,
   2963809, 2963777, 2963743, 2963717]
private def fpC7 : List ℕ :=
  [2963687, 2963683, 2963671, 2963669, 2963657, 2963647, 2963621, 2963617, 2963599, 2963567,
   2963551, 2963549, 2963533, 2963509, 2963501, 2963497, 2963479, 2963473, 2963459, 2963453,
   2963437, 2963417, 2963407, 2963399]
private def fpC8 : List ℕ :=
  [2963381, 2963377, 2963371, 2963353, 2963347, 2963339, 2963333, 2963299, 2963281, 2963273,
   2963269, 2963267, 2963243, 2963231, 2963203, 2963201, 2963189, 2963179, 2963167, 2963161,
   2963137, 2963131, 2963101, 2963047]

private def fpG1 : List ℕ := (fpC1 ++ fpC2) ++ (fpC3 ++ fpC4)
private def fpG2 : List ℕ := (fpC5 ++ fpC6) ++ (fpC7 ++ fpC8)

/-- The 194 largest primes `≤ 2965820` in strictly descending order (`2965819` down to `2963047`),
forming the IEEE-754 binary64 DGEMM modulus pool at `K = 4096`. -/
def fp64ModuliPool4096 : List ℕ := fpG1 ++ fpG2

/-- `fp64ModuliPool4096` contains `194` primes. -/
@[simp, grind =]
theorem fp64ModuliPool4096_length : fp64ModuliPool4096.length = 194 := by
  have h1 : fpG1.length = 98 := by simp only [fpG1, List.length_append]; rfl
  have h2 : fpG2.length = 96 := by simp only [fpG2, List.length_append]; rfl
  simp only [fp64ModuliPool4096, List.length_append, h1, h2]

private lemma fpC1_prime : ∀ p ∈ fpC1, Nat.Prime p := by
  rw [fpC1]; simp only [List.forall_mem_cons]; norm_num
private lemma fpC2_prime : ∀ p ∈ fpC2, Nat.Prime p := by
  rw [fpC2]; simp only [List.forall_mem_cons]; norm_num
private lemma fpC3_prime : ∀ p ∈ fpC3, Nat.Prime p := by
  rw [fpC3]; simp only [List.forall_mem_cons]; norm_num
private lemma fpC4_prime : ∀ p ∈ fpC4, Nat.Prime p := by
  rw [fpC4]; simp only [List.forall_mem_cons]; norm_num
private lemma fpC5_prime : ∀ p ∈ fpC5, Nat.Prime p := by
  rw [fpC5]; simp only [List.forall_mem_cons]; norm_num
private lemma fpC6_prime : ∀ p ∈ fpC6, Nat.Prime p := by
  rw [fpC6]; simp only [List.forall_mem_cons]; norm_num
private lemma fpC7_prime : ∀ p ∈ fpC7, Nat.Prime p := by
  rw [fpC7]; simp only [List.forall_mem_cons]; norm_num
private lemma fpC8_prime : ∀ p ∈ fpC8, Nat.Prime p := by
  rw [fpC8]; simp only [List.forall_mem_cons]; norm_num

/-- Every element of `fp64ModuliPool4096` is prime (`Nat.Prime`). -/
theorem fp64ModuliPool4096_prime : ∀ p ∈ fp64ModuliPool4096, Nat.Prime p := by
  intro p hp
  simp only [fp64ModuliPool4096, fpG1, fpG2, List.mem_append] at hp
  rcases hp with ((h1 | h2) | (h3 | h4)) | ((h5 | h6) | (h7 | h8))
  · exact fpC1_prime p h1
  · exact fpC2_prime p h2
  · exact fpC3_prime p h3
  · exact fpC4_prime p h4
  · exact fpC5_prime p h5
  · exact fpC6_prime p h6
  · exact fpC7_prime p h7
  · exact fpC8_prime p h8

private lemma fp64ModuliPool4096_pw_and_Icc :
    fp64ModuliPool4096.Pairwise (· > ·) ∧
      ∀ p ∈ fp64ModuliPool4096, 2963047 ≤ p ∧ p ≤ 2965819 := by
  have s1 := pw_and_bounds_of_check (l := fpC1) (lo := 2965499) (hi := 2965819) rfl
  have s2 := pw_and_bounds_of_check (l := fpC2) (lo := 2965147) (hi := 2965483) rfl
  have s3 := pw_and_bounds_of_check (l := fpC3) (lo := 2964839) (hi := 2965141) rfl
  have s4 := pw_and_bounds_of_check (l := fpC4) (lo := 2964491) (hi := 2964827) rfl
  have s5 := pw_and_bounds_of_check (l := fpC5) (lo := 2964151) (hi := 2964461) rfl
  have s6 := pw_and_bounds_of_check (l := fpC6) (lo := 2963717) (hi := 2964121) rfl
  have s7 := pw_and_bounds_of_check (l := fpC7) (lo := 2963399) (hi := 2963687) rfl
  have s8 := pw_and_bounds_of_check (l := fpC8) (lo := 2963047) (hi := 2963381) rfl
  have g12 := pairwise_gt_append_bounds s1.1 s2.1 s1.2 s2.2 (by omega)
  have g34 := pairwise_gt_append_bounds s3.1 s4.1 s3.2 s4.2 (by omega)
  have g56 := pairwise_gt_append_bounds s5.1 s6.1 s5.2 s6.2 (by omega)
  have g78 := pairwise_gt_append_bounds s7.1 s8.1 s7.2 s8.2 (by omega)
  have g1 := pairwise_gt_append_bounds g12.1 g34.1 g12.2 g34.2 (by omega)
  have g2 := pairwise_gt_append_bounds g56.1 g78.1 g56.2 g78.2 (by omega)
  exact pairwise_gt_append_bounds g1.1 g2.1 g1.2 g2.2 (by omega)

/-- Strict descending order of `fp64ModuliPool4096`. -/
theorem fp64ModuliPool4096_pairwise_gt : fp64ModuliPool4096.Pairwise (· > ·) :=
  fp64ModuliPool4096_pw_and_Icc.1

/-- Every modulus `p ∈ fp64ModuliPool4096` lies in `[2963047, 2965819]` and satisfies the
 binary64 exactness inequality `4096 * p ^ 2 ≤ 2 ^ 55`. -/
theorem fp64ModuliPool4096_bounds :
    ∀ p ∈ fp64ModuliPool4096, 2963047 ≤ p ∧ p ≤ 2965820 ∧ 4096 * p ^ 2 ≤ 2 ^ 55 := by
  intro p hp
  have h := fp64ModuliPool4096_pw_and_Icc.2 p hp
  exact ⟨h.1, by omega, (fp64ModulusBound_4096_iff p).mpr (by omega)⟩

/-- All 194 prime moduli in `fp64ModuliPool4096` are pairwise coprime. -/
theorem fp64ModuliPool4096_pairwise_coprime : fp64ModuliPool4096.Pairwise Nat.Coprime := by
  refine List.Pairwise.imp_of_mem ?_ fp64ModuliPool4096_pairwise_gt
  intro a b ha hb hab
  exact (Nat.coprime_primes (fp64ModuliPool4096_prime a ha) (fp64ModuliPool4096_prime b hb)).mpr
    (by omega)

end ModuliPools

/-! ### 4. Chunked Fixed-Point Product Chains, One-Limb Threshold, and Table 2 Verification -/

section Table2Verification

/-- Truncation bit-width `t = p + 16 + ⌈log₂ K⌉` (`p + 16 + Nat.clog 2 K`) used in Table 2. -/
def truncBits (p K : ℕ) : ℕ := p + 16 + Nat.clog 2 K

theorem truncBits_def (p K : ℕ) : truncBits p K = p + 16 + Nat.clog 2 K := by rfl

/-- At `K = 4096 = 2 ^ 12`, `truncBits p 4096 = p + 28`. -/
@[simp, grind =]
theorem truncBits_4096 (p : ℕ) : truncBits p 4096 = p + 28 := by
  have h4096 : (4096 : ℕ) = 2 ^ 12 := by norm_num
  rw [truncBits_def, h4096, Nat.clog_pow 2 12 (by omega)]

/-- Number of low-precision AMX-INT8 GEMMs required by `L` moduli from `amxModuliPool`:
the first `min L 54` one-limb moduli cost `1` GEMM each and the remaining `L - 54` two-limb
moduli cost `3` GEMMs each via Karatsuba. -/
def amxGemmCount (L : ℕ) : ℕ := min L 54 + 3 * (L - 54)

theorem amxGemmCount_def (L : ℕ) : amxGemmCount L = min L 54 + 3 * (L - 54) := by rfl

@[simp, grind =]
theorem amxGemmCount_zero : amxGemmCount 0 = 0 := by rfl

/-- In the pure one-limb regime `L ≤ 54`, `amxGemmCount L = L`. -/
theorem amxGemmCount_of_le {L : ℕ} (hL : L ≤ 54) : amxGemmCount L = L := by
  rw [amxGemmCount_def]; omega

/-- In the hybrid one- and two-limb regime `54 ≤ L`, `amxGemmCount L = 54 + 3 * (L - 54)`. -/
theorem amxGemmCount_of_ge {L : ℕ} (hL : 54 ≤ L) : amxGemmCount L = 54 + 3 * (L - 54) := by
  rw [amxGemmCount_def]; omega

private def ProdInterval (n lo hi e : ℕ) : Prop :=
  lo * 2 ^ e ≤ n ∧ n ≤ hi * 2 ^ e

private abbrev ChainEntry := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

private def verifyChain : List ℕ → ℕ → ℕ → ℕ → ℕ → List ChainEntry → Bool
  | _, _, _, _, _, [] => true
  | rem, pos, lo₁, hi₁, e₁, (k, d, lo₂, hi₂, e₂, s, lo, hi, e) :: rest =>
    let p₂ := (rem.take d).prod
    (lo₂ * 2 ^ e₂ ≤ p₂) && (p₂ ≤ hi₂ * 2 ^ e₂) && (pos + d == k) &&
      (lo * 2 ^ s ≤ lo₁ * lo₂) && (hi₁ * hi₂ ≤ hi * 2 ^ s) && (e₁ + e₂ + s == e) &&
      verifyChain (rem.drop d) k lo hi e rest

private def lookupChain (L : ℕ) : List ChainEntry → Option (ℕ × ℕ × ℕ)
  | [] => none
  | (k, _, _, _, _, _, lo, hi, e) :: rest =>
    if k == L then some (lo, hi, e) else lookupChain L rest

private lemma prodInterval_of_lookupChain {l : List ℕ} :
    ∀ {steps : List ChainEntry} {rem : List ℕ} {pos lo₁ hi₁ e₁ L lo hi e : ℕ},
      rem = l.drop pos →
      ProdInterval (l.take pos).prod lo₁ hi₁ e₁ →
      verifyChain rem pos lo₁ hi₁ e₁ steps = true →
      lookupChain L steps = some (lo, hi, e) →
      ProdInterval (l.take L).prod lo hi e
  | [], _, _, _, _, _, _, _, _, _, _, _, _, hlook => by simp [lookupChain] at hlook
  | (k, d, lo₂, hi₂, e₂, s, lo', hi', e') :: rest, rem, pos, lo₁, hi₁, e₁, L, lo, hi, e,
      hrem, hinit, hver, hlook => by
    simp only [verifyChain, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hver
    rcases hver with ⟨⟨⟨⟨⟨⟨h2lo, h2hi⟩, rfl⟩, hlo⟩, hhi⟩, rfl⟩, hrest⟩
    have hstep : ProdInterval (l.take (pos + d)).prod lo' hi' (e₁ + e₂ + s) := by
      rw [ProdInterval, List.take_add, List.prod_append, ← hrem]
      refine ⟨?_, ?_⟩
      · calc lo' * 2 ^ (e₁ + e₂ + s)
            = lo' * 2 ^ s * (2 ^ e₁ * 2 ^ e₂) := by rw [pow_add, pow_add]; ring
          _ ≤ lo₁ * lo₂ * (2 ^ e₁ * 2 ^ e₂) := Nat.mul_le_mul_right _ hlo
          _ = (lo₁ * 2 ^ e₁) * (lo₂ * 2 ^ e₂) := by ring
          _ ≤ (l.take pos).prod * (rem.take d).prod := Nat.mul_le_mul hinit.1 h2lo
      · calc (l.take pos).prod * (rem.take d).prod
            ≤ (hi₁ * 2 ^ e₁) * (hi₂ * 2 ^ e₂) := Nat.mul_le_mul hinit.2 h2hi
          _ = hi₁ * hi₂ * (2 ^ e₁ * 2 ^ e₂) := by ring
          _ ≤ hi' * 2 ^ s * (2 ^ e₁ * 2 ^ e₂) := Nat.mul_le_mul_right _ hhi
          _ = hi' * 2 ^ (e₁ + e₂ + s) := by rw [pow_add, pow_add]; ring
    simp only [lookupChain] at hlook
    split_ifs at hlook with hk
    · rw [beq_iff_eq] at hk; subst hk
      simp only [Option.some.injEq, Prod.mk.injEq] at hlook
      obtain ⟨rfl, rfl, rfl⟩ := hlook
      exact hstep
    · refine prodInterval_of_lookupChain ?_ hstep hrest hlook
      rw [hrem, List.drop_drop, Nat.add_comm]

private lemma two_pow_lt_of_prodInterval {n lo hi e k m : ℕ}
    (h : ProdInterval n lo hi e) (hk : 2 ^ k < lo) (hm : k + e = m) : 2 ^ m < n := by
  subst hm
  calc 2 ^ (k + e) = 2 ^ k * 2 ^ e := pow_add 2 k e
    _ < lo * 2 ^ e := Nat.mul_lt_mul_of_pos_right hk (by positivity)
    _ ≤ n := h.1

private lemma lt_two_pow_of_prodInterval {n lo hi e k m : ℕ}
    (h : ProdInterval n lo hi e) (hk : hi < 2 ^ k) (hm : k + e = m) : n < 2 ^ m := by
  subst hm
  calc n ≤ hi * 2 ^ e := h.2
    _ < 2 ^ k * 2 ^ e := Nat.mul_lt_mul_of_pos_right hk (by positivity)
    _ = 2 ^ (k + e) := (pow_add 2 k e).symm

private lemma le_two_pow_of_prodInterval {n lo hi e k m : ℕ}
    (h : ProdInterval n lo hi e) (hk : hi ≤ 2 ^ k) (hm : k + e = m) : n ≤ 2 ^ m := by
  subst hm
  calc n ≤ hi * 2 ^ e := h.2
    _ ≤ 2 ^ k * 2 ^ e := Nat.mul_le_mul_right _ hk
    _ = 2 ^ (k + e) := (pow_add 2 k e).symm

private lemma clog_eq_of_two_pow_bounds {P b1 b : ℕ} (hb : b1 + 1 = b)
    (hlo : 2 ^ b1 < P) (hhi : P < 2 ^ b) : Nat.clog 2 P = b := by
  subst hb
  have hle : Nat.clog 2 P ≤ b1 + 1 := (Nat.clog_le_iff_le_pow (by omega)).mpr hhi.le
  have hgt : ¬ (Nat.clog 2 P ≤ b1) := by
    rw [Nat.clog_le_iff_le_pow (by omega)]; omega
  omega

private lemma take_prod_mono {l : List ℕ} (hpos : ∀ m ∈ l, 1 ≤ m) {i j : ℕ} (hij : i ≤ j) :
    (l.take i).prod ≤ (l.take j).prod := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [List.take_add, List.prod_append]
  have h1 : 1 ≤ ((l.drop i).take d).prod :=
    List.one_le_prod_of_one_le fun x hx ↦ hpos x (List.mem_of_mem_drop (List.mem_of_mem_take hx))
  exact Nat.le_mul_of_pos_right _ h1

private lemma isLeast_take_prod_gt {l : List ℕ} (hpos : ∀ m ∈ l, 1 ≤ m) {L B : ℕ}
    (hL1 : 1 ≤ L) (hL_le : L ≤ l.length) (hgt : B < (l.take L).prod)
    (hle_prev : (l.take (L - 1)).prod ≤ B) :
    IsLeast {n : ℕ | n ≤ l.length ∧ B < (l.take n).prod} L := by
  refine ⟨⟨hL_le, hgt⟩, fun n hn ↦ ?_⟩
  by_contra hlt
  have hn_le : n ≤ L - 1 := by omega
  have hprod_le : (l.take n).prod ≤ B := le_trans (take_prod_mono hpos hn_le) hle_prev
  exact absurd hn.2 (by omega)

private def amxChainSteps : List ChainEntry :=
  [(23,23,802059,802060,155,0,802059,802060,155), (24,1,137,137,0,7,858453,858455,162),
   (38,14,661675,661676,75,20,541703,541706,257), (39,1,73,73,0,6,617879,617884,263),
   (41,2,4757,4757,0,12,717590,717597,275), (42,1,61,61,0,6,683952,683960,281),
   (54,12,713355,713356,42,19,930596,930609,342), (63,9,917066,917067,106,20,813882,813896,468),
   (64,1,16091,16091,0,14,799327,799341,482), (69,5,952406,952407,50,20,726016,726031,552),
   (70,1,16061,16061,0,14,711703,711718,566), (83,13,750869,750870,162,19,1019278,1019302,747),
   (96,13,676030,676031,162,20,657141,657158,929),
   (106,10,702170,702171,120,19,880097,880122,1068), (107,1,15679,15679,0,14,842226,842251,1082),
   (120,13,568653,568654,162,19,913494,913524,1263),
   (133,13,1022509,1022510,161,20,890785,890816,1444),
   (146,13,921281,921282,161,20,782645,782674,1625),
   (159,13,846051,846052,161,20,631482,631507,1806),
   (172,13,767346,767347,161,19,924234,924273,1986),
   (180,8,537565,537566,92,19,947639,947681,2097), (181,1,15017,15017,0,14,868572,868612,2111),
   (194,13,629666,629667,161,19,1043148,1043199,2291),
   (207,13,567519,567520,161,20,564581,564610,2472),
   (220,13,1040099,1040100,160,20,560016,560047,2652),
   (233,13,934950,934951,160,19,998662,998720,2831),
   (246,13,842362,842363,160,20,802264,802312,3011),
   (259,13,758846,758847,160,20,580591,580628,3191),
   (272,13,660079,660080,160,19,730964,731013,3370),
   (285,13,573323,573324,160,19,799328,799384,3549),
   (298,13,1009231,1009232,159,20,769335,769391,3728),
   (311,13,903364,903365,159,20,662793,662843,3907),
   (324,13,815936,815937,159,19,1031487,1031567,4085),
   (328,4,1002399,1002400,35,20,986062,986141,4140), (329,1,13597,13597,0,14,818327,818394,4154)]
private lemma amxChain_ok : verifyChain amxModuliPool 0 1 1 0 amxChainSteps = true := rfl
private def fp64ChainSteps : List ChainEntry :=
  [(8,8,1048482,1048483,152,0,1048482,1048483,152), (9,1,741433,741434,2,20,741366,741369,174),
   (13,4,1048397,1048398,66,20,741239,741244,260), (14,1,741407,741408,2,19,1048202,1048211,281),
   (22,8,1047892,1047893,152,20,1047518,1047529,453),
   (23,1,741384,741385,2,20,740635,740645,475), (27,4,1048116,1048117,66,20,740310,740321,561),
   (28,1,741369,741370,2,19,1046834,1046852,582),
   (36,8,1047384,1047385,152,20,1045643,1045663,754),
   (44,8,1047089,1047090,152,20,1044160,1044182,926),
   (50,6,1047215,1047216,109,20,1042804,1042828,1055),
   (51,1,741285,741286,2,20,737204,737223,1077),
   (59,8,1046544,1046545,152,20,735775,735796,1249),
   (67,8,1046263,1046264,152,20,734151,734174,1421),
   (75,8,1045887,1045888,152,20,732268,732292,1593),
   (83,8,1045593,1045594,152,20,730184,730210,1765),
   (91,8,1045185,1045186,152,20,727822,727850,1937),
   (98,7,739183,739184,131,19,1026141,1026183,2087),
   (99,1,741115,741116,2,20,725258,725290,2109),
   (107,8,1044540,1044541,152,20,722466,722500,2281),
   (115,8,1044273,1044274,152,20,719501,719536,2453),
   (123,8,1043951,1043952,152,20,716327,716363,2625),
   (131,8,1043563,1043564,152,20,712902,712939,2797),
   (139,8,1043243,1043244,152,20,709276,709314,2969),
   (147,8,1042828,1042829,152,20,705387,705427,3141),
   (155,8,1042439,1042440,152,20,701258,701300,3313),
   (163,8,1042095,1042096,152,20,696923,696967,3485),
   (171,8,1041827,1041828,152,20,692437,692482,3657),
   (179,8,1041572,1041573,152,20,687811,687858,3829),
   (187,8,1041283,1041284,152,20,683027,683075,4001),
   (193,6,1042914,1042915,109,20,679338,679388,4130),
   (194,1,740761,740762,2,19,959829,959902,4151)]
private lemma fp64Chain_ok : verifyChain fp64ModuliPool4096 0 1 1 0 fp64ChainSteps = true := rfl

private lemma prodInterval_zero (l : List ℕ) : ProdInterval (l.take 0).prod 1 1 0 :=
  ⟨by norm_num, by norm_num⟩

/-- Tight power-of-two bounds on the product of all 54 one-limb moduli (`m ≤ 255`):
`2 ^ 361 < amxOneLimbModuli.prod ∧ amxOneLimbModuli.prod < 2 ^ 362` (`log₂ P ≈ 361.83`). -/
theorem amxOneLimbModuli_prod_bounds :
    2 ^ 361 < amxOneLimbModuli.prod ∧ amxOneLimbModuli.prod < 2 ^ 362 := by
  have htake : amxModuliPool.take 54 = amxOneLimbModuli := by
    rw [amxModuliPool_def, List.take_left' amxOneLimbModuli_length]
  have hint : ProdInterval (amxModuliPool.take 54).prod 930596 930609 342 :=
    prodInterval_of_lookupChain rfl (prodInterval_zero _) amxChain_ok rfl
  rw [← htake]
  exact ⟨two_pow_lt_of_prodInterval hint (k := 19) (by norm_num) (by omega),
    lt_two_pow_of_prodInterval hint (k := 20) (by norm_num) (by omega)⟩

private lemma pow_lt_iff_of_bounds {P a b e : ℕ} (hlo : 2 ^ a < P) (hhi : P < 2 ^ b)
    (hor : e ≤ a ∨ b ≤ e) : 2 ^ e < P ↔ e ≤ a := by
  refine ⟨fun hlt ↦ hor.resolve_right fun hbe ↦ ?_, fun hea ↦
    lt_of_le_of_lt (Nat.pow_le_pow_right Nat.two_pos hea) hlo⟩
  exact absurd (lt_of_lt_of_le hhi (Nat.pow_le_pow_right Nat.two_pos hbe)) (not_lt_of_ge hlt.le)

/-- Sharp evaluation of  (`2 * K * 2 ^ (2 * t) < P`) at `K = 4096` for the
54 one-limb moduli: pure one-limb CRT reconstruction holds if and only if `t ≤ 174` (proving
line 449's `t ≲ 174` threshold sharply, with `t = 175` failing). -/
theorem amxOneLimbModuli_crtCond_4096_iff (t : ℕ) :
    2 * 4096 * 2 ^ (2 * t) < amxOneLimbModuli.prod ↔ t ≤ 174 := by
  have hlhs : 2 * 4096 * 2 ^ (2 * t) = 2 ^ (2 * t + 13) := by
    rw [show (2 * 4096 : ℕ) = 2 ^ 13 by norm_num, ← pow_add]; congr 1; omega
  rw [hlhs, pow_lt_iff_of_bounds amxOneLimbModuli_prod_bounds.1 amxOneLimbModuli_prod_bounds.2
    (by omega)]
  omega

private lemma poolTable2_verify {pool : List ℕ} {steps : List ChainEntry}
    (hpos : ∀ m ∈ pool, 1 ≤ m) (hok : verifyChain pool 0 1 1 0 steps = true)
    (p t L Lm1 b1 b loL hiL eL loP hiP eP kLo kHi kPrev : ℕ)
    (hlookL : lookupChain L steps = some (loL, hiL, eL))
    (hlookP : lookupChain Lm1 steps = some (loP, hiP, eP))
    (hnum : p + 28 = t ∧ Lm1 + 1 = L ∧ L ≤ pool.length ∧ b1 + 1 = b ∧ 2 * t + 14 ≤ b1 ∧
      2 ^ kLo < loL ∧ kLo + eL = b1 ∧ hiL < 2 ^ kHi ∧ kHi + eL = b ∧
      hiP ≤ 2 ^ kPrev ∧ kPrev + eP = 2 * t + 14) :
    truncBits p 4096 = t ∧ 2 ^ (2 * t + 14) < (pool.take L).prod ∧
      (pool.take Lm1).prod ≤ 2 ^ (2 * t + 14) ∧
      IsLeast {n : ℕ | n ≤ pool.length ∧ 2 ^ (2 * t + 14) < (pool.take n).prod} L ∧
      2 ^ b1 < (pool.take L).prod ∧ (pool.take L).prod < 2 ^ b ∧
      Nat.clog 2 (pool.take L).prod = b := by
  obtain ⟨ht, hLm1, hLlen, hb1, hreq_le, hkLo, heLo, hkHi, heHi, hkPrev, hePrev⟩ := hnum
  have hIntL := prodInterval_of_lookupChain rfl (prodInterval_zero _) hok hlookL
  have hIntP := prodInterval_of_lookupChain rfl (prodInterval_zero _) hok hlookP
  have hblo : 2 ^ b1 < (pool.take L).prod := two_pow_lt_of_prodInterval hIntL hkLo heLo
  have hbhi : (pool.take L).prod < 2 ^ b := lt_two_pow_of_prodInterval hIntL hkHi heHi
  have hsafe : 2 ^ (2 * t + 14) < (pool.take L).prod :=
    lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) hreq_le) hblo
  have hprev : (pool.take Lm1).prod ≤ 2 ^ (2 * t + 14) :=
    le_two_pow_of_prodInterval hIntP hkPrev hePrev
  have hprev' : (pool.take (L - 1)).prod ≤ 2 ^ (2 * t + 14) := by
    simpa [show L - 1 = Lm1 by omega] using hprev
  exact ⟨(truncBits_4096 p).trans ht, hsafe, hprev,
    isLeast_take_prod_gt hpos (by omega) hLlen hsafe hprev',
    hblo, hbhi, clog_eq_of_two_pow_bounds hb1 hblo hbhi⟩

private lemma amxTable2_verify (p t L Lm1 G b1 b loL hiL eL loP hiP eP kLo kHi kPrev : ℕ)
    (hlookL : lookupChain L amxChainSteps = some (loL, hiL, eL))
    (hlookP : lookupChain Lm1 amxChainSteps = some (loP, hiP, eP)) (hG : amxGemmCount L = G)
    (hnum : p + 28 = t ∧ Lm1 + 1 = L ∧ L ≤ 329 ∧ b1 + 1 = b ∧ 2 * t + 14 ≤ b1 ∧
      2 ^ kLo < loL ∧ kLo + eL = b1 ∧ hiL < 2 ^ kHi ∧ kHi + eL = b ∧
      hiP ≤ 2 ^ kPrev ∧ kPrev + eP = 2 * t + 14) :
    truncBits p 4096 = t ∧ amxGemmCount L = G ∧
      2 ^ (2 * t + 14) < (amxModuliPool.take L).prod ∧
      (amxModuliPool.take Lm1).prod ≤ 2 ^ (2 * t + 14) ∧
      IsLeast {n : ℕ | n ≤ amxModuliPool.length ∧
        2 ^ (2 * t + 14) < (amxModuliPool.take n).prod} L ∧
      2 ^ b1 < (amxModuliPool.take L).prod ∧ (amxModuliPool.take L).prod < 2 ^ b ∧
      Nat.clog 2 (amxModuliPool.take L).prod = b := by
  have hv := poolTable2_verify (fun m hm ↦ (amxModuliPool_pos_and_le m hm).1) amxChain_ok
    p t L Lm1 b1 b loL hiL eL loP hiP eP kLo kHi kPrev hlookL hlookP
    (by simpa only [amxModuliPool_length] using hnum)
  exact ⟨hv.1, hG, hv.2⟩

private lemma fp64Table2_verify (p t L Lm1 b1 b loL hiL eL loP hiP eP kLo kHi kPrev : ℕ)
    (hlookL : lookupChain L fp64ChainSteps = some (loL, hiL, eL))
    (hlookP : lookupChain Lm1 fp64ChainSteps = some (loP, hiP, eP))
    (hnum : p + 28 = t ∧ Lm1 + 1 = L ∧ L ≤ 194 ∧ b1 + 1 = b ∧ 2 * t + 14 ≤ b1 ∧
      2 ^ kLo < loL ∧ kLo + eL = b1 ∧ hiL < 2 ^ kHi ∧ kHi + eL = b ∧
      hiP ≤ 2 ^ kPrev ∧ kPrev + eP = 2 * t + 14) :
    truncBits p 4096 = t ∧ 2 ^ (2 * t + 14) < (fp64ModuliPool4096.take L).prod ∧
      (fp64ModuliPool4096.take Lm1).prod ≤ 2 ^ (2 * t + 14) ∧
      IsLeast {n : ℕ | n ≤ fp64ModuliPool4096.length ∧
        2 ^ (2 * t + 14) < (fp64ModuliPool4096.take n).prod} L ∧
      2 ^ b1 < (fp64ModuliPool4096.take L).prod ∧ (fp64ModuliPool4096.take L).prod < 2 ^ b ∧
      Nat.clog 2 (fp64ModuliPool4096.take L).prod = b :=
  poolTable2_verify
    (fun m hm ↦ le_trans (by decide : 1 ≤ 2963047) (fp64ModuliPool4096_bounds m hm).1)
    fp64Chain_ok p t L Lm1 b1 b loL hiL eL loP hiP eP kLo kHi kPrev hlookL hlookP
    (by simpa only [fp64ModuliPool4096_length] using hnum)

/-- Table 2 AMX-INT8 row at `p = 53` (`K = 4096`, `t = 81`, `L = 24`,
`24` GEMMs, `⌈log₂ P⌉ = 182`). -/
theorem amxTable2_p53 :
    truncBits 53 4096 = 81 ∧ amxGemmCount 24 = 24 ∧
      2 ^ (2 * 81 + 14) < (amxModuliPool.take 24).prod ∧
      (amxModuliPool.take 23).prod ≤ 2 ^ (2 * 81 + 14) ∧
      IsLeast {n : ℕ | n ≤ amxModuliPool.length ∧
        2 ^ (2 * 81 + 14) < (amxModuliPool.take n).prod} 24 ∧
      2 ^ 181 < (amxModuliPool.take 24).prod ∧ (amxModuliPool.take 24).prod < 2 ^ 182 ∧
      Nat.clog 2 (amxModuliPool.take 24).prod = 182 :=
  amxTable2_verify 53 81 24 23 24 181 182 858453 858455 162 802059 802060 155
    19 20 21 rfl rfl rfl (by norm_num)

/-- Table 2 AMX-INT8 row at `p = 106` (`K = 4096`, `t = 134`, `L = 39`,
`39` GEMMs, `⌈log₂ P⌉ = 283`). -/
theorem amxTable2_p106 :
    truncBits 106 4096 = 134 ∧ amxGemmCount 39 = 39 ∧
      2 ^ (2 * 134 + 14) < (amxModuliPool.take 39).prod ∧
      (amxModuliPool.take 38).prod ≤ 2 ^ (2 * 134 + 14) ∧
      IsLeast {n : ℕ | n ≤ amxModuliPool.length ∧
        2 ^ (2 * 134 + 14) < (amxModuliPool.take n).prod} 39 ∧
      2 ^ 282 < (amxModuliPool.take 39).prod ∧ (amxModuliPool.take 39).prod < 2 ^ 283 ∧
      Nat.clog 2 (amxModuliPool.take 39).prod = 283 :=
  amxTable2_verify 106 134 39 38 39 282 283 617879 617884 263 541703 541706 257
    19 20 25 rfl rfl rfl (by norm_num)

/-- Table 2 AMX-INT8 row at `p = 113` (`K = 4096`, `t = 141`, `L = 42`,
`42` GEMMs, `⌈log₂ P⌉ = 301`). -/
theorem amxTable2_p113 :
    truncBits 113 4096 = 141 ∧ amxGemmCount 42 = 42 ∧
      2 ^ (2 * 141 + 14) < (amxModuliPool.take 42).prod ∧
      (amxModuliPool.take 41).prod ≤ 2 ^ (2 * 141 + 14) ∧
      IsLeast {n : ℕ | n ≤ amxModuliPool.length ∧
        2 ^ (2 * 141 + 14) < (amxModuliPool.take n).prod} 42 ∧
      2 ^ 300 < (amxModuliPool.take 42).prod ∧ (amxModuliPool.take 42).prod < 2 ^ 301 ∧
      Nat.clog 2 (amxModuliPool.take 42).prod = 301 :=
  amxTable2_verify 113 141 42 41 42 300 301 683952 683960 281 717590 717597 275
    19 20 21 rfl rfl rfl (by norm_num)

/-- Table 2 AMX-INT8 row at `p = 212` (`K = 4096`, `t = 240`, `L = 64`,
`84` GEMMs, `⌈log₂ P⌉ = 502`). -/
theorem amxTable2_p212 :
    truncBits 212 4096 = 240 ∧ amxGemmCount 64 = 84 ∧
      2 ^ (2 * 240 + 14) < (amxModuliPool.take 64).prod ∧
      (amxModuliPool.take 63).prod ≤ 2 ^ (2 * 240 + 14) ∧
      IsLeast {n : ℕ | n ≤ amxModuliPool.length ∧
        2 ^ (2 * 240 + 14) < (amxModuliPool.take n).prod} 64 ∧
      2 ^ 501 < (amxModuliPool.take 64).prod ∧ (amxModuliPool.take 64).prod < 2 ^ 502 ∧
      Nat.clog 2 (amxModuliPool.take 64).prod = 502 :=
  amxTable2_verify 212 240 64 63 84 501 502 799327 799341 482 813882 813896 468
    19 20 26 rfl rfl rfl (by norm_num)

/-- Table 2 AMX-INT8 row at `p = 256` (`K = 4096`, `t = 284`, `L = 70`,
`102` GEMMs, `⌈log₂ P⌉ = 586`). -/
theorem amxTable2_p256 :
    truncBits 256 4096 = 284 ∧ amxGemmCount 70 = 102 ∧
      2 ^ (2 * 284 + 14) < (amxModuliPool.take 70).prod ∧
      (amxModuliPool.take 69).prod ≤ 2 ^ (2 * 284 + 14) ∧
      IsLeast {n : ℕ | n ≤ amxModuliPool.length ∧
        2 ^ (2 * 284 + 14) < (amxModuliPool.take n).prod} 70 ∧
      2 ^ 585 < (amxModuliPool.take 70).prod ∧ (amxModuliPool.take 70).prod < 2 ^ 586 ∧
      Nat.clog 2 (amxModuliPool.take 70).prod = 586 :=
  amxTable2_verify 256 284 70 69 102 585 586 711703 711718 566 726016 726031 552
    19 20 30 rfl rfl rfl (by norm_num)

/-- Table 2 AMX-INT8 row at `p = 512` (`K = 4096`, `t = 540`, `L = 107`,
`213` GEMMs, `⌈log₂ P⌉ = 1102`). -/
theorem amxTable2_p512 :
    truncBits 512 4096 = 540 ∧ amxGemmCount 107 = 213 ∧
      2 ^ (2 * 540 + 14) < (amxModuliPool.take 107).prod ∧
      (amxModuliPool.take 106).prod ≤ 2 ^ (2 * 540 + 14) ∧
      IsLeast {n : ℕ | n ≤ amxModuliPool.length ∧
        2 ^ (2 * 540 + 14) < (amxModuliPool.take n).prod} 107 ∧
      2 ^ 1101 < (amxModuliPool.take 107).prod ∧ (amxModuliPool.take 107).prod < 2 ^ 1102 ∧
      Nat.clog 2 (amxModuliPool.take 107).prod = 1102 :=
  amxTable2_verify 512 540 107 106 213 1101 1102 842226 842251 1082 880097 880122 1068
    19 20 26 rfl rfl rfl (by norm_num)

/-- Table 2 AMX-INT8 row at `p = 1024` (`K = 4096`, `t = 1052`, `L = 181`,
`435` GEMMs, `⌈log₂ P⌉ = 2131`). -/
theorem amxTable2_p1024 :
    truncBits 1024 4096 = 1052 ∧ amxGemmCount 181 = 435 ∧
      2 ^ (2 * 1052 + 14) < (amxModuliPool.take 181).prod ∧
      (amxModuliPool.take 180).prod ≤ 2 ^ (2 * 1052 + 14) ∧
      IsLeast {n : ℕ | n ≤ amxModuliPool.length ∧
        2 ^ (2 * 1052 + 14) < (amxModuliPool.take n).prod} 181 ∧
      2 ^ 2130 < (amxModuliPool.take 181).prod ∧ (amxModuliPool.take 181).prod < 2 ^ 2131 ∧
      Nat.clog 2 (amxModuliPool.take 181).prod = 2131 :=
  amxTable2_verify 1024 1052 181 180 435 2130 2131 868572 868612 2111 947639 947681 2097
    19 20 21 rfl rfl rfl (by norm_num)

/-- Table 2 AMX-INT8 row at `p = 2048` (`K = 4096`, `t = 2076`, `L = 329`,
`879` GEMMs, `⌈log₂ P⌉ = 4174`). -/
theorem amxTable2_p2048 :
    truncBits 2048 4096 = 2076 ∧ amxGemmCount 329 = 879 ∧
      2 ^ (2 * 2076 + 14) < (amxModuliPool.take 329).prod ∧
      (amxModuliPool.take 328).prod ≤ 2 ^ (2 * 2076 + 14) ∧
      IsLeast {n : ℕ | n ≤ amxModuliPool.length ∧
        2 ^ (2 * 2076 + 14) < (amxModuliPool.take n).prod} 329 ∧
      2 ^ 4173 < (amxModuliPool.take 329).prod ∧ (amxModuliPool.take 329).prod < 2 ^ 4174 ∧
      Nat.clog 2 (amxModuliPool.take 329).prod = 4174 :=
  amxTable2_verify 2048 2076 329 328 879 4173 4174 818327 818394 4154 986062 986141 4140
    19 20 26 rfl rfl rfl (by norm_num)

/-- Table 2 binary64 row at `p = 53` (`K = 4096`, `t = 81`, `L = 9`
DGEMMs, `⌈log₂ P⌉ = 194`). -/
theorem fp64Table2_p53 :
    truncBits 53 4096 = 81 ∧ 2 ^ (2 * 81 + 14) < (fp64ModuliPool4096.take 9).prod ∧
      (fp64ModuliPool4096.take 8).prod ≤ 2 ^ (2 * 81 + 14) ∧
      IsLeast {n : ℕ | n ≤ fp64ModuliPool4096.length ∧
        2 ^ (2 * 81 + 14) < (fp64ModuliPool4096.take n).prod} 9 ∧
      2 ^ 193 < (fp64ModuliPool4096.take 9).prod ∧
      (fp64ModuliPool4096.take 9).prod < 2 ^ 194 ∧
      Nat.clog 2 (fp64ModuliPool4096.take 9).prod = 194 :=
  fp64Table2_verify 53 81 9 8 193 194 741366 741369 174 1048482 1048483 152
    19 20 24 rfl rfl (by norm_num)

/-- Table 2 binary64 row at `p = 106` (`K = 4096`, `t = 134`, `L = 14`
DGEMMs, `⌈log₂ P⌉ = 301`). -/
theorem fp64Table2_p106 :
    truncBits 106 4096 = 134 ∧ 2 ^ (2 * 134 + 14) < (fp64ModuliPool4096.take 14).prod ∧
      (fp64ModuliPool4096.take 13).prod ≤ 2 ^ (2 * 134 + 14) ∧
      IsLeast {n : ℕ | n ≤ fp64ModuliPool4096.length ∧
        2 ^ (2 * 134 + 14) < (fp64ModuliPool4096.take n).prod} 14 ∧
      2 ^ 300 < (fp64ModuliPool4096.take 14).prod ∧
      (fp64ModuliPool4096.take 14).prod < 2 ^ 301 ∧
      Nat.clog 2 (fp64ModuliPool4096.take 14).prod = 301 :=
  fp64Table2_verify 106 134 14 13 300 301 1048202 1048211 281 741239 741244 260
    19 20 22 rfl rfl (by norm_num)

/-- Table 2 binary64 row at `p = 113` (`K = 4096`, `t = 141`, `L = 14`
DGEMMs, `⌈log₂ P⌉ = 301`). -/
theorem fp64Table2_p113 :
    truncBits 113 4096 = 141 ∧ 2 ^ (2 * 141 + 14) < (fp64ModuliPool4096.take 14).prod ∧
      (fp64ModuliPool4096.take 13).prod ≤ 2 ^ (2 * 141 + 14) ∧
      IsLeast {n : ℕ | n ≤ fp64ModuliPool4096.length ∧
        2 ^ (2 * 141 + 14) < (fp64ModuliPool4096.take n).prod} 14 ∧
      2 ^ 300 < (fp64ModuliPool4096.take 14).prod ∧
      (fp64ModuliPool4096.take 14).prod < 2 ^ 301 ∧
      Nat.clog 2 (fp64ModuliPool4096.take 14).prod = 301 :=
  fp64Table2_verify 113 141 14 13 300 301 1048202 1048211 281 741239 741244 260
    19 20 36 rfl rfl (by norm_num)

/-- Table 2 binary64 row at `p = 212` (`K = 4096`, `t = 240`, `L = 23`
DGEMMs, `⌈log₂ P⌉ = 495`). -/
theorem fp64Table2_p212 :
    truncBits 212 4096 = 240 ∧ 2 ^ (2 * 240 + 14) < (fp64ModuliPool4096.take 23).prod ∧
      (fp64ModuliPool4096.take 22).prod ≤ 2 ^ (2 * 240 + 14) ∧
      IsLeast {n : ℕ | n ≤ fp64ModuliPool4096.length ∧
        2 ^ (2 * 240 + 14) < (fp64ModuliPool4096.take n).prod} 23 ∧
      2 ^ 494 < (fp64ModuliPool4096.take 23).prod ∧
      (fp64ModuliPool4096.take 23).prod < 2 ^ 495 ∧
      Nat.clog 2 (fp64ModuliPool4096.take 23).prod = 495 :=
  fp64Table2_verify 212 240 23 22 494 495 740635 740645 475 1047518 1047529 453
    19 20 41 rfl rfl (by norm_num)

/-- Table 2 binary64 row at `p = 256` (`K = 4096`, `t = 284`, `L = 28`
DGEMMs, `⌈log₂ P⌉ = 602`). -/
theorem fp64Table2_p256 :
    truncBits 256 4096 = 284 ∧ 2 ^ (2 * 284 + 14) < (fp64ModuliPool4096.take 28).prod ∧
      (fp64ModuliPool4096.take 27).prod ≤ 2 ^ (2 * 284 + 14) ∧
      IsLeast {n : ℕ | n ≤ fp64ModuliPool4096.length ∧
        2 ^ (2 * 284 + 14) < (fp64ModuliPool4096.take n).prod} 28 ∧
      2 ^ 601 < (fp64ModuliPool4096.take 28).prod ∧
      (fp64ModuliPool4096.take 28).prod < 2 ^ 602 ∧
      Nat.clog 2 (fp64ModuliPool4096.take 28).prod = 602 :=
  fp64Table2_verify 256 284 28 27 601 602 1046834 1046852 582 740310 740321 561
    19 20 21 rfl rfl (by norm_num)

/-- Table 2 binary64 row at `p = 512` (`K = 4096`, `t = 540`, `L = 51`
DGEMMs, `⌈log₂ P⌉ = 1097`). -/
theorem fp64Table2_p512 :
    truncBits 512 4096 = 540 ∧ 2 ^ (2 * 540 + 14) < (fp64ModuliPool4096.take 51).prod ∧
      (fp64ModuliPool4096.take 50).prod ≤ 2 ^ (2 * 540 + 14) ∧
      IsLeast {n : ℕ | n ≤ fp64ModuliPool4096.length ∧
        2 ^ (2 * 540 + 14) < (fp64ModuliPool4096.take n).prod} 51 ∧
      2 ^ 1096 < (fp64ModuliPool4096.take 51).prod ∧
      (fp64ModuliPool4096.take 51).prod < 2 ^ 1097 ∧
      Nat.clog 2 (fp64ModuliPool4096.take 51).prod = 1097 :=
  fp64Table2_verify 512 540 51 50 1096 1097 737204 737223 1077 1042804 1042828 1055
    19 20 39 rfl rfl (by norm_num)

/-- Table 2 binary64 row at `p = 1024` (`K = 4096`, `t = 1052`, `L = 99`
DGEMMs, `⌈log₂ P⌉ = 2129`). -/
theorem fp64Table2_p1024 :
    truncBits 1024 4096 = 1052 ∧ 2 ^ (2 * 1052 + 14) < (fp64ModuliPool4096.take 99).prod ∧
      (fp64ModuliPool4096.take 98).prod ≤ 2 ^ (2 * 1052 + 14) ∧
      IsLeast {n : ℕ | n ≤ fp64ModuliPool4096.length ∧
        2 ^ (2 * 1052 + 14) < (fp64ModuliPool4096.take n).prod} 99 ∧
      2 ^ 2128 < (fp64ModuliPool4096.take 99).prod ∧
      (fp64ModuliPool4096.take 99).prod < 2 ^ 2129 ∧
      Nat.clog 2 (fp64ModuliPool4096.take 99).prod = 2129 :=
  fp64Table2_verify 1024 1052 99 98 2128 2129 725258 725290 2109 1026141 1026183 2087
    19 20 31 rfl rfl (by norm_num)

/-- Table 2 binary64 row at `p = 2048` (`K = 4096`, `t = 2076`, `L = 194`
DGEMMs, `⌈log₂ P⌉ = 4171`). -/
theorem fp64Table2_p2048 :
    truncBits 2048 4096 = 2076 ∧ 2 ^ (2 * 2076 + 14) < (fp64ModuliPool4096.take 194).prod ∧
      (fp64ModuliPool4096.take 193).prod ≤ 2 ^ (2 * 2076 + 14) ∧
      IsLeast {n : ℕ | n ≤ fp64ModuliPool4096.length ∧
        2 ^ (2 * 2076 + 14) < (fp64ModuliPool4096.take n).prod} 194 ∧
      2 ^ 4170 < (fp64ModuliPool4096.take 194).prod ∧
      (fp64ModuliPool4096.take 194).prod < 2 ^ 4171 ∧
      Nat.clog 2 (fp64ModuliPool4096.take 194).prod = 4171 :=
  fp64Table2_verify 2048 2076 194 193 4170 4171 959829 959902 4151 679338 679388 4130
    19 20 36 rfl rfl (by norm_num)

private lemma pairwise_coprime_getElem {l : List ℕ} (hcop : l.Pairwise Nat.Coprime)
    {L : ℕ} (hL : L ≤ l.length) :
    Pairwise fun a b : Fin L ↦
      Nat.Coprime (l[a.val]'(lt_of_lt_of_le a.isLt hL)) (l[b.val]'(lt_of_lt_of_le b.isLt hL)) := by
  intro a b hab
  rcases lt_trichotomy a.val b.val with hlt | heq | hgt
  · exact List.pairwise_iff_getElem.mp hcop a.val b.val (lt_of_lt_of_le a.isLt hL)
      (lt_of_lt_of_le b.isLt hL) hlt
  · exact absurd (Fin.ext heq) hab
  · exact (List.pairwise_iff_getElem.mp hcop b.val a.val (lt_of_lt_of_le b.isLt hL)
      (lt_of_lt_of_le a.isLt hL) hgt).symm

private lemma rnsProd_take_eq {l : List ℕ} :
    ∀ {L : ℕ} (hL : L ≤ l.length),
      Int.rnsProd (fun ℓ : Fin L ↦ l[ℓ.val]'(lt_of_lt_of_le ℓ.isLt hL)) = (l.take L).prod
  | 0, _ => by simp [Int.rnsProd]
  | L + 1, hL => by
    have hL' : L ≤ l.length := Nat.le_of_succ_le hL
    unfold Int.rnsProd
    rw [Fin.prod_univ_castSucc]
    change Int.rnsProd (fun ℓ : Fin L ↦ l[ℓ.val]'(lt_of_lt_of_le ℓ.isLt hL')) * l[L]'hL =
      (l.take (L + 1)).prod
    rw [rnsProd_take_eq hL', List.take_succ_eq_append_getElem hL, List.prod_append,
      List.prod_singleton]

private lemma two_mul_abs_matMul_lt_prod {I J : Type*} {t P : ℕ}
    (hP : 2 ^ (2 * t + 14) < P) (A : Matrix I (Fin 4096) ℤ) (B : Matrix (Fin 4096) J ℤ)
    (hA : ∀ i k, |A i k| ≤ (2 : ℤ) ^ t) (hB : ∀ k j, |B k j| ≤ (2 : ℤ) ^ t) (i : I) (j : J) :
    2 * |(A * B) i j| < P := by
  have hentry : |(A * B) i j| ≤ 4096 * (2 : ℤ) ^ (2 * t) := by
    rw [Matrix.mul_apply]
    calc |∑ k : Fin 4096, A i k * B k j|
        ≤ ∑ k : Fin 4096, |A i k * B k j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k : Fin 4096, |A i k| * |B k j| := Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _
      _ ≤ ∑ _k : Fin 4096, (2 : ℤ) ^ t * (2 : ℤ) ^ t :=
          Finset.sum_le_sum fun k _ ↦ mul_le_mul (hA i k) (hB k j) (abs_nonneg _) (by positivity)
      _ = 4096 * (2 : ℤ) ^ (2 * t) := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← pow_add, two_mul]; norm_num
  have h13 : 2 * (4096 * (2 : ℤ) ^ (2 * t)) = ((2 ^ (2 * t + 13) : ℕ) : ℤ) := by
    have h8192 : (8192 : ℤ) = (2 : ℤ) ^ 13 := by norm_num
    push_cast; rw [pow_add, mul_comm ((2 : ℤ) ^ (2 * t)) ((2 : ℤ) ^ 13), ← h8192]; ring
  have h13_lt : 2 ^ (2 * t + 13) < P :=
    lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) (by omega)) hP
  have hP_int : ((2 ^ (2 * t + 13) : ℕ) : ℤ) < (P : ℤ) := by exact_mod_cast h13_lt
  linarith

/-- End-to-end exact signed-CRT matrix multiplication over any Table 2 prefix `L ≤ 329` of
`amxModuliPool`: whenever `2 ^ (2 * t + 14) < (amxModuliPool.take L).prod` and `A, B` have
entries bounded by `2 ^ t` at `K = 4096`, `Int.directCrtSigned` reconstructs `(A * B) i j`
without error from the centered modular products. -/
theorem amxModuliPool_directCrtSigned_matrix_mul {I J : Type*} {L t : ℕ}
    (hL : L ≤ amxModuliPool.length)
    (hprod : 2 ^ (2 * t + 14) < (amxModuliPool.take L).prod)
    (A : Matrix I (Fin 4096) ℤ) (B : Matrix (Fin 4096) J ℤ)
    (hA : ∀ i k, |A i k| ≤ (2 : ℤ) ^ t) (hB : ∀ k j, |B k j| ≤ (2 : ℤ) ^ t)
    (i : I) (j : J) :
    let m : Fin L → ℕ := fun ℓ ↦ amxModuliPool[ℓ.val]'(lt_of_lt_of_le ℓ.isLt hL)
    Int.directCrtSigned m
      (fun ℓ ↦ (A.map (Int.centeredRem · (m ℓ)) * B.map (Int.centeredRem · (m ℓ))) i j) =
      (A * B) i j := by
  intro m
  have hm_pos : ∀ ℓ : Fin L, 0 < m ℓ := fun ℓ ↦
    (amxModuliPool_pos_and_le _ (List.getElem_mem _)).1
  refine Int.directCrtSigned_matrix_mul_valMinAbs hm_pos
    (pairwise_coprime_getElem amxModuliPool_pairwise_coprime hL) A B (fun i' j' ↦ ?_) i j
  rw [rnsProd_take_eq hL]
  exact two_mul_abs_matMul_lt_prod hprod A B hA hB i' j'

/-- End-to-end IEEE-754 binary64 DGEMM and signed-CRT matrix multiplication over any Table 2 prefix
`L ≤ 194` of `fp64ModuliPool4096` at `K = 4096`: each per-modulus IEEE-754 binary64 rounded dot
product `FloatingPoint.rnDot 53` evaluates with zero rounding error to an integer, and feeding
those outputs into `Int.directCrtSigned` recovers `(A * B) i j` exactly. -/
theorem fp64ModuliPool4096_rnDot_directCrtSigned_matrix_mul {I J : Type*} {L t : ℕ}
    (hL : L ≤ fp64ModuliPool4096.length)
    (hprod : 2 ^ (2 * t + 14) < (fp64ModuliPool4096.take L).prod)
    (A : Matrix I (Fin 4096) ℤ) (B : Matrix (Fin 4096) J ℤ)
    (hA : ∀ i k, |A i k| ≤ (2 : ℤ) ^ t) (hB : ∀ k j, |B k j| ≤ (2 : ℤ) ^ t)
    (i : I) (j : J) :
    let m : Fin L → ℕ := fun ℓ ↦ fp64ModuliPool4096[ℓ.val]'(lt_of_lt_of_le ℓ.isLt hL)
    (∀ ℓ : Fin L,
      FloatingPoint.rnDot 53 (fun k ↦ (Int.centeredRem (A i k) (m ℓ) : ℝ))
          (fun k ↦ (Int.centeredRem (B k j) (m ℓ) : ℝ)) =
        (((A.map (Int.centeredRem · (m ℓ)) * B.map (Int.centeredRem · (m ℓ))) i j : ℤ) : ℝ)) ∧
      Int.directCrtSigned m
        (fun ℓ ↦ ⌊FloatingPoint.rnDot 53 (fun k ↦ (Int.centeredRem (A i k) (m ℓ) : ℝ))
          (fun k ↦ (Int.centeredRem (B k j) (m ℓ) : ℝ))⌋) =
        (A * B) i j := by
  intro m
  have hm_bounds : ∀ ℓ : Fin L, 0 < m ℓ ∧ 4096 * (m ℓ) ^ 2 ≤ 2 ^ 55 := fun ℓ ↦ by
    have hb := fp64ModuliPool4096_bounds _ (List.getElem_mem (lt_of_lt_of_le ℓ.isLt hL))
    exact ⟨lt_of_lt_of_le (by decide : 0 < 2963047) hb.1, hb.2.2⟩
  have hrn : ∀ ℓ : Fin L,
      FloatingPoint.rnDot 53 (fun k ↦ (Int.centeredRem (A i k) (m ℓ) : ℝ))
          (fun k ↦ (Int.centeredRem (B k j) (m ℓ) : ℝ)) =
        (((A.map (Int.centeredRem · (m ℓ)) * B.map (Int.centeredRem · (m ℓ))) i j : ℤ) : ℝ) := by
    intro ℓ
    rw [rnDot_binary64_centeredRem_eq (hm_bounds ℓ).1 (hm_bounds ℓ).2]
    simp only [Matrix.mul_apply, Matrix.map_apply, Int.cast_sum]
  refine ⟨hrn, ?_⟩
  have hfloor : (fun ℓ : Fin L ↦
      ⌊FloatingPoint.rnDot 53 (fun k ↦ (Int.centeredRem (A i k) (m ℓ) : ℝ))
        (fun k ↦ (Int.centeredRem (B k j) (m ℓ) : ℝ))⌋) =
      fun ℓ ↦ (A.map (Int.centeredRem · (m ℓ)) * B.map (Int.centeredRem · (m ℓ))) i j := by
    funext ℓ; rw [hrn ℓ, Int.floor_intCast]
  rw [hfloor]
  refine Int.directCrtSigned_matrix_mul_valMinAbs (fun ℓ ↦ (hm_bounds ℓ).1)
    (pairwise_coprime_getElem fp64ModuliPool4096_pairwise_coprime hL) A B (fun i' j' ↦ ?_) i j
  rw [rnsProd_take_eq hL]
  exact two_mul_abs_matMul_lt_prod hprod A B hA hB i' j'

end Table2Verification

end Papers.arxiv_2609_27831

end
