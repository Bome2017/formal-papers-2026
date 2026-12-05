module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Huachao Zhang and Chang-An Zhao,
"Weierstrass semigroups at totally ramified places of degree one on linearized function fields",
arXiv:2605.29311, https://arxiv.org/abs/2605.29311. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Floor, Ceiling, and Modular Residue Arithmetic for Linearized Function Fields

This module establishes the floor, ceiling, Gauss quotient-sum, coprime modular uniqueness, and
Hurwitz genus-numerator parity identities underlying the study of Weierstrass semigroups on
linearized function fields in `arXiv:2605.29311`:

1. Real floor/ceiling negation and unit-gap dichotomy (`FloorCeil.floor_neg_eq_neg_ceil_real`,
   `FloorCeil.ceil_neg_eq_neg_floor_real`, `FloorCeil.ceil_sub_floor_eq_zero_of_mem_range_intCast`,
   `FloorCeil.ceil_sub_floor_eq_one_of_forall_intCast_ne`, `FloorCeil.ceil_sub_floor_real`);
2. Rational floor/ceiling bridges to Euclidean integer division, divisibility criteria for unit
   floor jumps, affine multiple shifts, small-numerator evaluations, and remainder bounds;
3. Gauss's floor-quotient sum over `Finset.Icc 1 (b - 1)` for arbitrary integers, positive natural
   numbers, rationals, and reals (`FloorCeil.two_mul_sum_Icc_floor_mul_div_int`,
   `FloorCeil.two_mul_sum_Icc_div_nat`, `FloorCeil.sum_Icc_floor_mul_div_rat`,
   `FloorCeil.sum_Icc_floor_mul_div_real`, `FloorCeil.cast_sum_Icc_floor_mul_div_real`);
4. Unique bounded solutions to coprime linear congruences modulo `N` and `p ^ n`, modular inverses,
   and parity of the Hurwitz genus numerator `(p ^ n - 1) * (∑ n_i * d_i + ∑ d_i - 2)`.

## Main declarations

- `FloorCeil.floor_neg_eq_neg_ceil_real`, `FloorCeil.ceil_neg_eq_neg_floor_real`: negation duality
  between
  `⌊·⌋` and `⌈·⌉` on `ℝ`
- `FloorCeil.ceil_sub_floor_eq_zero_of_mem_range_intCast`,
  `FloorCeil.ceil_sub_floor_eq_one_of_forall_intCast_ne`,
  `FloorCeil.ceil_sub_floor_eq_zero_iff_real`,
  `FloorCeil.ceil_sub_floor_eq_one_iff_real`, `FloorCeil.ceil_sub_floor_real`: characterization of
  `⌈a⌉ - ⌊a⌋`
  on `ℝ`
- `FloorCeil.floor_neg_rat`, `FloorCeil.ceil_neg_rat`, `FloorCeil.floor_intCast_div_natCast`,
  `FloorCeil.ceil_intCast_div_natCast`, `FloorCeil.floor_neg_intCast_div_natCast`,
  `FloorCeil.ceil_neg_intCast_div_natCast`: bridges between `ℚ` floor/ceil and `ℤ` Euclidean
  division
- `FloorCeil.dvd_iff_exists_intCast_eq_div_rat`,
  `FloorCeil.ceil_sub_floor_intCast_div_natCast_of_dvd`,
  `FloorCeil.ceil_sub_floor_intCast_div_natCast_of_not_dvd`: divisibility dichotomy for
  `⌈(x : ℚ) / N⌉ - ⌊(x : ℚ) / N⌋`
- `FloorCeil.floor_add_mul_natCast_div`, `FloorCeil.ceil_add_mul_natCast_div`,
  `FloorCeil.ceil_natCast_sub_one_mul_div`: integer multiple shift identities for `ℚ` floor and
  ceiling
- `FloorCeil.floor_natCast_div_eq_zero`, `FloorCeil.ceil_natCast_div_eq_one`,
  `FloorCeil.ceil_neg_natCast_div_eq_zero`, `FloorCeil.floor_neg_natCast_div_eq_neg_one`: exact
  evaluations on
  bounded numerators `1 ≤ i < N`
- `FloorCeil.natCast_mul_floor_intCast_div_le`,
  `FloorCeil.natCast_mul_floor_intCast_div_lt_of_not_dvd`,
  `FloorCeil.le_natCast_mul_ceil_intCast_div`,
  `FloorCeil.natCast_mul_floor_intCast_div_add_sub_one_sub_nonneg`,
  `FloorCeil.natCast_mul_floor_intCast_div_add_sub_one_sub_eq_zero_iff`: Euclidean remainder
  inequalities
  and the congruence criterion `x ≡ -1 (mod N)` for Weierstrass semigroup symmetry
- `FloorCeil.floor_sub_one_div_eq_sub_one_of_dvd`, `FloorCeil.floor_sub_one_div_eq_of_not_dvd`,
  `FloorCeil.floor_sub_one_div_ne_iff_dvd`,
  `FloorCeil.floor_div_eq_floor_sub_one_div_add_one_iff_dvd`:
  step-jump characterization `⌊x / N⌋ ≠ ⌊(x - 1) / N⌋ ↔ (N : ℤ) ∣ x`
- `FloorCeil.two_mul_sum_Icc_floor_mul_div_int`,
  `FloorCeil.two_mul_sum_Icc_floor_mul_div_int_of_gcd_eq_one`, `FloorCeil.two_mul_sum_Icc_div_nat`,
  `FloorCeil.two_dvd_mul_sub_one_add_gcd_sub_one`, `FloorCeil.sum_Icc_floor_mul_div_rat`,
  `FloorCeil.two_mul_sum_Icc_floor_mul_div_rat_of_coprime`, `FloorCeil.sum_Icc_floor_mul_div_real`,
  `FloorCeil.cast_sum_Icc_floor_mul_div_real`: Gauss's floor-quotient sum formulas on `ℤ`, `ℕ`, `ℚ`,
  `ℝ`
- `FloorCeil.dvd_mul_iff_dvd_of_gcd_eq_one`, `FloorCeil.not_dvd_natCast_mul_of_gcd_eq_one`,
  `FloorCeil.ceil_sub_floor_natCast_mul_div_of_gcd_eq_one`,
  `FloorCeil.existsUnique_lt_and_dvd_sub_mul`, `FloorCeil.existsUnique_lt_and_dvd_sub_mul_nat`,
  `FloorCeil.existsUnique_lt_pow_and_dvd_sub_mul`,
  `FloorCeil.exists_int_gcd_eq_one_and_dvd_neg_mul_sub_one`,
  `FloorCeil.neg_natCast_eq_sub_natCast_mul_ceil_of_dvd`,
  `FloorCeil.floor_neg_natCast_mul_div_of_dvd`:
  coprime modular cancellation, unique bounded residue representatives, and modular-inverse shifts
- `FloorCeil.even_sub_one_mul_sum_int_of_forall_even`, `FloorCeil.even_pow_sub_one_mul_sum_int`,
  `FloorCeil.even_pow_sub_one_mul_sum_nat`, `FloorCeil.two_le_sum_mul_add_sum_of_nonempty`: parity
  and
  positivity bounds for the Hurwitz genus numerator

## Source correspondence

From `main_4_.tex` (`arXiv:2605.29311`):
- `\label{ceil_and_floor}` (part i): `FloorCeil.floor_neg_eq_neg_ceil_real`
- `\label{ceil_and_floor}` (part ii): `FloorCeil.ceil_sub_floor_real`,
  `FloorCeil.ceil_sub_floor_eq_zero_of_mem_range_intCast`,
  `FloorCeil.ceil_sub_floor_eq_one_of_forall_intCast_ne`
- `\label{ceil_and_floor}` (part iii): `FloorCeil.sum_Icc_floor_mul_div_real`,
  `FloorCeil.cast_sum_Icc_floor_mul_div_real`, `FloorCeil.sum_Icc_floor_mul_div_rat`,
  `FloorCeil.two_mul_sum_Icc_floor_mul_div_rat_of_coprime`, `FloorCeil.two_mul_sum_Icc_div_nat`,
  `FloorCeil.two_dvd_mul_sub_one_add_gcd_sub_one`
-/

public section

namespace Papers.arxiv_2605_29311

namespace FloorCeil

/-! ### Real Floor and Ceiling Identities -/

section RealFloorCeil

/-- For every real number `a`, the floor of `-a` equals the negated ceiling `-⌈a⌉`. -/
theorem floor_neg_eq_neg_ceil_real (a : ℝ) : ⌊-a⌋ = -⌈a⌉ :=
  Int.floor_neg

/-- For every real number `a`, the ceiling of `-a` equals the negated floor `-⌊a⌋`. -/
theorem ceil_neg_eq_neg_floor_real (a : ℝ) : ⌈-a⌉ = -⌊a⌋ :=
  Int.ceil_neg

/-- If a real number `a` lies in the range of `Int.cast`, then `⌈a⌉ - ⌊a⌋ = 0`. -/
theorem ceil_sub_floor_eq_zero_of_mem_range_intCast {a : ℝ}
    (ha : a ∈ Set.range (Int.cast : ℤ → ℝ)) : ⌈a⌉ - ⌊a⌋ = 0 := by
  rcases ha with ⟨z, rfl⟩
  simp

/-- If no integer casts to the real number `a`, then `⌈a⌉ - ⌊a⌋ = 1`. -/
theorem ceil_sub_floor_eq_one_of_forall_intCast_ne {a : ℝ}
    (ha : ∀ z : ℤ, (z : ℝ) ≠ a) : ⌈a⌉ - ⌊a⌋ = 1 := by
  have hnot : a ∉ Set.range (Int.cast : ℤ → ℝ) := by
    rintro ⟨z, rfl⟩
    exact ha z rfl
  rw [(Int.ceil_eq_floor_add_one_iff_notMem a).mpr hnot]
  omega

/-- For a real number `a`, `⌈a⌉ - ⌊a⌋ = 0` if and only if `a` is the cast of an integer. -/
theorem ceil_sub_floor_eq_zero_iff_real (a : ℝ) :
    ⌈a⌉ - ⌊a⌋ = 0 ↔ ∃ z : ℤ, (z : ℝ) = a := by
  constructor
  · intro h
    by_contra hne
    push Not at hne
    have hone := ceil_sub_floor_eq_one_of_forall_intCast_ne hne
    omega
  · exact ceil_sub_floor_eq_zero_of_mem_range_intCast

/-- For a real number `a`, `⌈a⌉ - ⌊a⌋ = 1` if and only if `a` is not the cast of any integer. -/
theorem ceil_sub_floor_eq_one_iff_real (a : ℝ) :
    ⌈a⌉ - ⌊a⌋ = 1 ↔ ∀ z : ℤ, (z : ℝ) ≠ a := by
  constructor
  · rintro h z rfl
    simp at h
  · exact ceil_sub_floor_eq_one_of_forall_intCast_ne

/-- For any real number `a`, the difference `⌈a⌉ - ⌊a⌋` equals `0` if `a` is an integer and `1`
otherwise. -/
theorem ceil_sub_floor_real (a : ℝ) :
    ⌈a⌉ - ⌊a⌋ = @ite ℤ (∃ z : ℤ, (z : ℝ) = a) (Classical.propDecidable _) 0 1 := by
  classical
  split_ifs with h
  · exact ceil_sub_floor_eq_zero_of_mem_range_intCast h
  · push Not at h
    exact ceil_sub_floor_eq_one_of_forall_intCast_ne h

end RealFloorCeil

/-! ### Rational Floor/Ceil, Euclidean Division, and Divisibility Dichotomy -/

section RatFloorCeil

/-- For every rational number `q`, `⌊-q⌋ = -⌈q⌉`. -/
theorem floor_neg_rat (q : ℚ) : ⌊-q⌋ = -⌈q⌉ :=
  Int.floor_neg

/-- For every rational number `q`, `⌈-q⌉ = -⌊q⌋`. -/
theorem ceil_neg_rat (q : ℚ) : ⌈-q⌉ = -⌊q⌋ :=
  Int.ceil_neg

/-- For a positive natural number `N` and any integer `x`, the rational floor `⌊(x : ℚ) / (N : ℚ)⌋`
coincides with the Euclidean integer quotient `x / (N : ℤ)`. -/
theorem floor_intCast_div_natCast {N : ℕ} (hN : 0 < N) (x : ℤ) :
    ⌊(x : ℚ) / (N : ℚ)⌋ = x / (N : ℤ) := by
  have hNq : (0 : ℚ) < (N : ℚ) := Nat.cast_pos.mpr hN
  have hNz : (0 : ℤ) < (N : ℤ) := Int.natCast_pos.mpr hN
  rw [Int.floor_eq_iff, le_div_iff₀ hNq, div_lt_iff₀ hNq]
  have hdiv : (x / (N : ℤ)) * (N : ℤ) + x % (N : ℤ) = x := by
    have he := Int.emod_def x (N : ℤ)
    linarith [mul_comm (N : ℤ) (x / (N : ℤ))]
  have hmod₀ : 0 ≤ x % (N : ℤ) := Int.emod_nonneg x hNz.ne'
  have hmod₁ : x % (N : ℤ) < (N : ℤ) := Int.emod_lt_of_pos x hNz
  constructor
  · exact_mod_cast (by linarith : (x / (N : ℤ)) * (N : ℤ) ≤ x)
  · exact_mod_cast (by linarith : x < (x / (N : ℤ) + 1) * (N : ℤ))

/-- For a positive natural number `N` and any integer `x`, the rational ceiling
`⌈(x : ℚ) / (N : ℚ)⌉` equals `-((-x) / (N : ℤ))`. -/
theorem ceil_intCast_div_natCast {N : ℕ} (hN : 0 < N) (x : ℤ) :
    ⌈(x : ℚ) / (N : ℚ)⌉ = -((-x) / (N : ℤ)) := by
  rw [← neg_inj, ← floor_neg_rat, ← neg_div, ← Int.cast_neg, floor_intCast_div_natCast hN,
    neg_neg]

/-- For a positive natural number `N` and any integer `x`,
`⌊((-x : ℤ) : ℚ) / (N : ℚ)⌋ = -⌈(x : ℚ) / (N : ℚ)⌉`. -/
theorem floor_neg_intCast_div_natCast {N : ℕ} (hN : 0 < N) (x : ℤ) :
    ⌊((-x : ℤ) : ℚ) / (N : ℚ)⌋ = -⌈(x : ℚ) / (N : ℚ)⌉ := by
  rw [floor_intCast_div_natCast hN, ceil_intCast_div_natCast hN, neg_neg]

/-- For a positive natural number `N` and any integer `x`,
`⌈((-x : ℤ) : ℚ) / (N : ℚ)⌉ = -⌊(x : ℚ) / (N : ℚ)⌋`. -/
theorem ceil_neg_intCast_div_natCast {N : ℕ} (hN : 0 < N) (x : ℤ) :
    ⌈((-x : ℤ) : ℚ) / (N : ℚ)⌉ = -⌊(x : ℚ) / (N : ℚ)⌋ := by
  rw [ceil_intCast_div_natCast hN, floor_intCast_div_natCast hN, neg_neg]

/-- For `0 < N` and `x : ℤ`, `(N : ℤ) ∣ x` holds if and only if `(x : ℚ) / (N : ℚ)` is the cast of
an integer. -/
theorem dvd_iff_exists_intCast_eq_div_rat {N : ℕ} (hN : 0 < N) (x : ℤ) :
    (N : ℤ) ∣ x ↔ ∃ z : ℤ, (z : ℚ) = (x : ℚ) / (N : ℚ) := by
  have hNq : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  constructor
  · rintro ⟨z, rfl⟩
    refine ⟨z, ?_⟩
    push_cast
    rw [mul_div_cancel_left₀ _ hNq]
  · rintro ⟨z, hz⟩
    refine ⟨z, ?_⟩
    have hmul : (z : ℚ) * (N : ℚ) = (x : ℚ) := (eq_div_iff hNq).mp hz
    have hmul' : z * (N : ℤ) = x := by exact_mod_cast hmul
    linarith

/-- When `(N : ℤ) ∣ x` with `0 < N`, the ceiling and floor of `(x : ℚ) / (N : ℚ)` coincide. -/
theorem ceil_sub_floor_intCast_div_natCast_of_dvd {N : ℕ} (hN : 0 < N) {x : ℤ}
    (h : (N : ℤ) ∣ x) : ⌈(x : ℚ) / (N : ℚ)⌉ - ⌊(x : ℚ) / (N : ℚ)⌋ = 0 := by
  obtain ⟨z, hz⟩ := (dvd_iff_exists_intCast_eq_div_rat hN x).mp h
  rw [← hz]
  simp

/-- When `¬ (N : ℤ) ∣ x` with `0 < N`, the ceiling and floor of `(x : ℚ) / (N : ℚ)` differ by `1`.
-/
theorem ceil_sub_floor_intCast_div_natCast_of_not_dvd {N : ℕ} (hN : 0 < N) {x : ℤ}
    (h : ¬ (N : ℤ) ∣ x) : ⌈(x : ℚ) / (N : ℚ)⌉ - ⌊(x : ℚ) / (N : ℚ)⌋ = 1 := by
  have hnot : (x : ℚ) / (N : ℚ) ∉ Set.range (Int.cast : ℤ → ℚ) := by
    intro hmem
    exact h ((dvd_iff_exists_intCast_eq_div_rat hN x).mpr hmem)
  rw [(Int.ceil_eq_floor_add_one_iff_notMem _).mpr hnot]
  omega

/-- Adding an integer multiple `b * N` to the numerator shifts `⌊(x : ℚ) / (N : ℚ)⌋` by `b`. -/
theorem floor_add_mul_natCast_div {N : ℕ} (hN : 0 < N) (x b : ℤ) :
    ⌊((x + b * (N : ℤ) : ℤ) : ℚ) / (N : ℚ)⌋ = ⌊(x : ℚ) / (N : ℚ)⌋ + b := by
  have hNq : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hsplit : ((x + b * (N : ℤ) : ℤ) : ℚ) / (N : ℚ) = (x : ℚ) / (N : ℚ) + (b : ℚ) := by
    push_cast
    rw [add_div, mul_div_cancel_right₀ _ hNq]
  rw [hsplit, Int.floor_add_intCast]

/-- Adding an integer multiple `b * N` to the numerator shifts `⌈(x : ℚ) / (N : ℚ)⌉` by `b`. -/
theorem ceil_add_mul_natCast_div {N : ℕ} (hN : 0 < N) (x b : ℤ) :
    ⌈((x + b * (N : ℤ) : ℤ) : ℚ) / (N : ℚ)⌉ = ⌈(x : ℚ) / (N : ℚ)⌉ + b := by
  have hNq : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hsplit : ((x + b * (N : ℤ) : ℤ) : ℚ) / (N : ℚ) = (x : ℚ) / (N : ℚ) + (b : ℚ) := by
    push_cast
    rw [add_div, mul_div_cancel_right₀ _ hNq]
  rw [hsplit, Int.ceil_add_intCast]

/-- For `0 < N` and any integer `x`, `⌈(((N : ℤ) - 1) * x : ℚ) / N⌉ = x - ⌊(x : ℚ) / N⌋`. -/
theorem ceil_natCast_sub_one_mul_div {N : ℕ} (hN : 0 < N) (x : ℤ) :
    ⌈((((N : ℤ) - 1) * x : ℤ) : ℚ) / (N : ℚ)⌉ = x - ⌊(x : ℚ) / (N : ℚ)⌋ := by
  have hrew : ((N : ℤ) - 1) * x = -x + x * (N : ℤ) := by ring
  rw [hrew, ceil_add_mul_natCast_div hN (-x) x, ceil_neg_intCast_div_natCast hN]
  omega

/-- For `i < N`, the rational floor `⌊(i : ℚ) / (N : ℚ)⌋` vanishes. -/
theorem floor_natCast_div_eq_zero {N i : ℕ} (hi : i < N) :
    ⌊(i : ℚ) / (N : ℚ)⌋ = 0 := by
  have hN : 0 < N := Nat.zero_le i |>.trans_lt hi
  rw [← Int.cast_natCast i, floor_intCast_div_natCast hN]
  exact_mod_cast Nat.div_eq_of_lt hi

/-- For `0 < i` and `i ≤ N`, the rational ceiling `⌈(i : ℚ) / (N : ℚ)⌉` equals `1`. -/
theorem ceil_natCast_div_eq_one {N i : ℕ} (hi₀ : 0 < i) (hi : i ≤ N) :
    ⌈(i : ℚ) / (N : ℚ)⌉ = 1 := by
  have hN : (0 : ℚ) < (N : ℚ) := Nat.cast_pos.mpr (hi₀.trans_le hi)
  rw [Int.ceil_eq_iff]
  push_cast
  rw [sub_self, div_pos_iff_of_pos_right hN, div_le_one hN]
  exact ⟨Nat.cast_pos.mpr hi₀, Nat.cast_le.mpr hi⟩

/-- For `i < N`, the rational ceiling `⌈(-(i : ℤ) : ℚ) / (N : ℚ)⌉` vanishes. -/
theorem ceil_neg_natCast_div_eq_zero {N i : ℕ} (hi : i < N) :
    ⌈(-(i : ℤ) : ℚ) / (N : ℚ)⌉ = 0 := by
  rw [neg_div, ceil_neg_rat, Int.cast_natCast, floor_natCast_div_eq_zero hi, neg_zero]

/-- For `0 < i` and `i ≤ N`, the rational floor `⌊(-(i : ℤ) : ℚ) / (N : ℚ)⌋` equals `-1`. -/
theorem floor_neg_natCast_div_eq_neg_one {N i : ℕ} (hi₀ : 0 < i) (hi : i ≤ N) :
    ⌊(-(i : ℤ) : ℚ) / (N : ℚ)⌋ = -1 := by
  rw [neg_div, floor_neg_rat, Int.cast_natCast, ceil_natCast_div_eq_one hi₀ hi]

/-- For `0 < N` and `x : ℤ`, `(N : ℤ) * ⌊(x : ℚ) / (N : ℚ)⌋ ≤ x`. -/
theorem natCast_mul_floor_intCast_div_le {N : ℕ} (hN : 0 < N) (x : ℤ) :
    (N : ℤ) * ⌊(x : ℚ) / (N : ℚ)⌋ ≤ x := by
  rw [floor_intCast_div_natCast hN]
  have hNz : (0 : ℤ) < (N : ℤ) := Int.natCast_pos.mpr hN
  have hdiv := Int.emod_def x (N : ℤ)
  have hmod := Int.emod_nonneg x hNz.ne'
  omega

/-- For `0 < N` and `¬ (N : ℤ) ∣ x`, `(N : ℤ) * ⌊(x : ℚ) / (N : ℚ)⌋ < x`. -/
theorem natCast_mul_floor_intCast_div_lt_of_not_dvd {N : ℕ} (hN : 0 < N) {x : ℤ}
    (h : ¬ (N : ℤ) ∣ x) : (N : ℤ) * ⌊(x : ℚ) / (N : ℚ)⌋ < x := by
  have hle := natCast_mul_floor_intCast_div_le hN x
  refine lt_of_le_of_ne hle fun heq ↦ h ?_
  exact ⟨⌊(x : ℚ) / (N : ℚ)⌋, heq.symm⟩

/-- For `0 < N` and `x : ℤ`, `x ≤ (N : ℤ) * ⌈(x : ℚ) / (N : ℚ)⌉`. -/
theorem le_natCast_mul_ceil_intCast_div {N : ℕ} (hN : 0 < N) (x : ℤ) :
    x ≤ (N : ℤ) * ⌈(x : ℚ) / (N : ℚ)⌉ := by
  have hle := natCast_mul_floor_intCast_div_le hN (-x)
  rw [floor_neg_intCast_div_natCast hN, mul_neg] at hle
  omega

/-- For `0 < N` and `x : ℤ`, the remainder deficit `(N : ℤ) * ⌊(x : ℚ) / (N : ℚ)⌋ + (N : ℤ) - 1 - x`
is nonnegative. -/
theorem natCast_mul_floor_intCast_div_add_sub_one_sub_nonneg {N : ℕ} (hN : 0 < N) (x : ℤ) :
    0 ≤ (N : ℤ) * ⌊(x : ℚ) / (N : ℚ)⌋ + (N : ℤ) - 1 - x := by
  rw [floor_intCast_div_natCast hN]
  have hNz : (0 : ℤ) < (N : ℤ) := Int.natCast_pos.mpr hN
  have hdiv := Int.emod_def x (N : ℤ)
  have hmod := Int.emod_lt_of_pos x hNz
  omega

/-- For `0 < N` and `x : ℤ`, `(N : ℤ) * ⌊(x : ℚ) / (N : ℚ)⌋ + (N : ℤ) - 1 - x = 0` holds if and
only if `(N : ℤ) ∣ (x + 1)`. -/
theorem natCast_mul_floor_intCast_div_add_sub_one_sub_eq_zero_iff {N : ℕ} (hN : 0 < N) (x : ℤ) :
    (N : ℤ) * ⌊(x : ℚ) / (N : ℚ)⌋ + (N : ℤ) - 1 - x = 0 ↔ (N : ℤ) ∣ (x + 1) := by
  rw [floor_intCast_div_natCast hN]
  have hNz : (0 : ℤ) < (N : ℤ) := Int.natCast_pos.mpr hN
  have hdiv := Int.emod_def x (N : ℤ)
  have hmod₀ := Int.emod_nonneg x hNz.ne'
  have hmod₁ := Int.emod_lt_of_pos x hNz
  constructor
  · intro h
    refine ⟨x / (N : ℤ) + 1, ?_⟩
    rw [mul_add, mul_one]
    omega
  · rintro ⟨q, hq⟩
    have hrem : (x + 1) % (N : ℤ) = 0 := by
      rw [hq, Int.mul_emod_right]
    have hxeq : x + 1 = (N : ℤ) * (x / (N : ℤ)) + (x % (N : ℤ) + 1) := by omega
    rw [hxeq, Int.mul_add_emod_self_left] at hrem
    have hlt : x % (N : ℤ) + 1 ≤ (N : ℤ) := by omega
    rcases hlt.eq_or_lt with heq | hstrict
    · omega
    · rw [Int.emod_eq_of_lt (by omega) hstrict] at hrem
      omega

/-- When `(N : ℤ) ∣ x` with `0 < N`, decrementing `x` by `1` drops `⌊(x : ℚ) / (N : ℚ)⌋` by `1`. -/
theorem floor_sub_one_div_eq_sub_one_of_dvd {N : ℕ} (hN : 0 < N) {x : ℤ} (h : (N : ℤ) ∣ x) :
    ⌊((x - 1 : ℤ) : ℚ) / (N : ℚ)⌋ = ⌊(x : ℚ) / (N : ℚ)⌋ - 1 := by
  rcases h with ⟨q, rfl⟩
  have h1 : (N : ℤ) * q - 1 = (-1 : ℤ) + q * (N : ℤ) := by ring
  have h2 : (N : ℤ) * q = 0 + q * (N : ℤ) := by ring
  rw [h1, floor_add_mul_natCast_div hN (-1) q, h2, floor_add_mul_natCast_div hN 0 q]
  have hneg1 : ⌊((-1 : ℤ) : ℚ) / (N : ℚ)⌋ = -1 := by
    simpa using floor_neg_natCast_div_eq_neg_one Nat.zero_lt_one hN
  rw [hneg1]
  simp only [Int.cast_zero, zero_div, Int.floor_zero, zero_add]
  omega

/-- When `¬ (N : ℤ) ∣ x` with `0 < N`, decrementing `x` by `1` leaves `⌊(x : ℚ) / (N : ℚ)⌋`
unchanged. -/
theorem floor_sub_one_div_eq_of_not_dvd {N : ℕ} (hN : 0 < N) {x : ℤ} (h : ¬ (N : ℤ) ∣ x) :
    ⌊((x - 1 : ℤ) : ℚ) / (N : ℚ)⌋ = ⌊(x : ℚ) / (N : ℚ)⌋ := by
  have hNz : (0 : ℤ) < (N : ℤ) := Int.natCast_pos.mpr hN
  set q := x / (N : ℤ)
  obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg x hNz.ne')
  have hdiv : x = (r : ℤ) + q * (N : ℤ) := by
    have hd := Int.emod_def x (N : ℤ)
    linarith [mul_comm (N : ℤ) q]
  have hr₁ : (r : ℤ) < (N : ℤ) := hr ▸ Int.emod_lt_of_pos x hNz
  have hr_ne : r ≠ 0 := by
    rintro rfl
    apply h
    exact Int.dvd_of_emod_eq_zero (by simpa using hr)
  have hr_ge : 1 ≤ r := Nat.pos_of_ne_zero hr_ne
  have hsub : x - 1 = ((r - 1 : ℕ) : ℤ) + q * (N : ℤ) := by
    rw [Nat.cast_sub hr_ge, Nat.cast_one]
    linarith
  have hr_lt_nat : r < N := Int.ofNat_lt.mp hr₁
  have hr_pred_lt : r - 1 < N := Nat.sub_lt_of_lt hr_lt_nat
  rw [hsub, floor_add_mul_natCast_div hN ((r - 1 : ℕ) : ℤ) q,
    hdiv, floor_add_mul_natCast_div hN (r : ℤ) q]
  simp only [Int.cast_natCast, floor_natCast_div_eq_zero hr_pred_lt,
    floor_natCast_div_eq_zero hr_lt_nat]

/-- For `0 < N` and `x : ℤ`, `⌊(x : ℚ) / (N : ℚ)⌋ ≠ ⌊((x - 1 : ℤ) : ℚ) / (N : ℚ)⌋` holds if and
only if `(N : ℤ) ∣ x`. -/
theorem floor_sub_one_div_ne_iff_dvd {N : ℕ} (hN : 0 < N) (x : ℤ) :
    ⌊(x : ℚ) / (N : ℚ)⌋ ≠ ⌊((x - 1 : ℤ) : ℚ) / (N : ℚ)⌋ ↔ (N : ℤ) ∣ x := by
  by_cases hd : (N : ℤ) ∣ x
  · rw [floor_sub_one_div_eq_sub_one_of_dvd hN hd]
    exact ⟨fun _ ↦ hd, fun _ ↦ by omega⟩
  · rw [floor_sub_one_div_eq_of_not_dvd hN hd]
    exact ⟨fun hne ↦ absurd rfl hne, fun h ↦ absurd h hd⟩

/-- For `0 < N` and `x : ℤ`, `⌊(x : ℚ) / (N : ℚ)⌋ = ⌊((x - 1 : ℤ) : ℚ) / (N : ℚ)⌋ + 1` holds if
and only if `(N : ℤ) ∣ x`. -/
theorem floor_div_eq_floor_sub_one_div_add_one_iff_dvd {N : ℕ} (hN : 0 < N) (x : ℤ) :
    ⌊(x : ℚ) / (N : ℚ)⌋ = ⌊((x - 1 : ℤ) : ℚ) / (N : ℚ)⌋ + 1 ↔ (N : ℤ) ∣ x := by
  by_cases hd : (N : ℤ) ∣ x
  · rw [floor_sub_one_div_eq_sub_one_of_dvd hN hd]
    exact ⟨fun _ ↦ hd, fun _ ↦ by omega⟩
  · rw [floor_sub_one_div_eq_of_not_dvd hN hd]
    exact ⟨fun heq ↦ by omega, fun h ↦ absurd h hd⟩

end RatFloorCeil

/-! ### Gauss's Floor-Quotient Sum on `ℤ`, `ℕ`, `ℚ`, and `ℝ` -/

section GaussFloorSum

private lemma card_filter_Icc_dvd_mul_int {N : ℕ} (hN : 0 < N) (x : ℤ) :
    ((Finset.Icc 1 (N - 1)).filter (fun k : ℕ ↦ (N : ℤ) ∣ (k : ℤ) * x)).card =
      Int.gcd x N - 1 := by
  set d := Nat.gcd x.natAbs N
  have hd_eq : Int.gcd x N = d := rfl
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right x.natAbs hN
  have hd_dvd_x : d ∣ x.natAbs := Nat.gcd_dvd_left x.natAbs N
  have hd_dvd_N : d ∣ N := Nat.gcd_dvd_right x.natAbs N
  set N' := N / d
  set x' := x.natAbs / d
  have hN_eq : N = N' * d := (Nat.div_mul_cancel hd_dvd_N).symm
  have hx_eq : x.natAbs = x' * d := (Nat.div_mul_cancel hd_dvd_x).symm
  have hN'_pos : 0 < N' := by
    by_contra h0
    have hN'0 : N' = 0 := Nat.eq_zero_of_not_pos h0
    rw [hN'0, zero_mul] at hN_eq
    omega
  have hcop : Nat.Coprime x' N' := Nat.coprime_div_gcd_div_gcd hd_pos
  have hdvd_iff : ∀ k : ℕ, ((N : ℤ) ∣ (k : ℤ) * x) ↔ N' ∣ k := by
    intro k
    rw [← Int.dvd_natAbs, Int.natAbs_mul, Int.natAbs_natCast, Int.natCast_dvd_natCast,
      hN_eq, hx_eq, ← mul_assoc]
    rw [Nat.mul_dvd_mul_iff_right hd_pos]
    exact ⟨fun h ↦ hcop.symm.dvd_of_dvd_mul_right h,
      fun ⟨m, hm⟩ ↦ ⟨m * x', by rw [hm, mul_assoc]⟩⟩
  have hfilter :
      (Finset.Icc 1 (N - 1)).filter (fun k : ℕ ↦ (N : ℤ) ∣ (k : ℤ) * x) =
        (Finset.Icc 1 (d - 1)).image (fun m ↦ m * N') := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, hdvd_iff]
    constructor
    · rintro ⟨⟨hk1, hk2⟩, m, rfl⟩
      refine ⟨m, ⟨?_, ?_⟩, mul_comm m N'⟩
      · by_contra hm0
        have hm_eq : m = 0 := Nat.eq_zero_of_not_pos hm0
        rw [hm_eq, mul_zero] at hk1
        omega
      · have hlt : N' * m < N' * d := by omega
        have hm_lt : m < d := (Nat.mul_lt_mul_left hN'_pos).mp hlt
        omega
    · rintro ⟨m, ⟨hm1, hm2⟩, rfl⟩
      have hm_lt : m < d := by omega
      have hprod_lt : m * N' < d * N' := (Nat.mul_lt_mul_right hN'_pos).mpr hm_lt
      have hprod_pos : 0 < m * N' := Nat.mul_pos (by omega) hN'_pos
      refine ⟨⟨by omega, ?_⟩, ⟨m, mul_comm m N'⟩⟩
      rw [mul_comm d N'] at hprod_lt
      omega
  rw [hfilter, Finset.card_image_of_injective _ (fun a b hab ↦ mul_right_cancel₀ hN'_pos.ne' hab),
    Nat.card_Icc, hd_eq]
  omega

/-- **Gauss's floor-quotient sum on `ℤ`**: for any `0 < N` and any integer `x` (positive, zero, or
negative), twice the sum of `⌊((k : ℤ) * x : ℚ) / (N : ℚ)⌋` over `1 ≤ k ≤ N - 1` equals
`(x - 1) * ((N : ℤ) - 1) + (Int.gcd x N : ℤ) - 1`. -/
theorem two_mul_sum_Icc_floor_mul_div_int {N : ℕ} (hN : 0 < N) (x : ℤ) :
    2 * ∑ k ∈ Finset.Icc 1 (N - 1), ⌊(((k : ℤ) * x : ℤ) : ℚ) / (N : ℚ)⌋ =
      (x - 1) * ((N : ℤ) - 1) + (Int.gcd x N : ℤ) - 1 := by
  classical
  have hNq : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  set S := Finset.Icc 1 (N - 1)
  have hrev :
      ∑ k ∈ S, ⌊(((k : ℤ) * x : ℤ) : ℚ) / (N : ℚ)⌋ =
        ∑ k ∈ S, ⌊((((N - k : ℕ) : ℤ) * x : ℤ) : ℚ) / (N : ℚ)⌋ := by
    refine Finset.sum_bij (fun k _ ↦ N - k) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_Icc] at hk ⊢
      omega
    · intro k₁ hk₁ k₂ hk₂ heq
      rw [Finset.mem_Icc] at hk₁ hk₂
      omega
    · intro k hk
      rw [Finset.mem_Icc] at hk
      exact ⟨N - k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk
      rw [Finset.mem_Icc] at hk
      have hk_eq : N - (N - k) = k := by omega
      rw [hk_eq]
  have htwo :
      2 * ∑ k ∈ S, ⌊(((k : ℤ) * x : ℤ) : ℚ) / (N : ℚ)⌋ =
        ∑ k ∈ S, (⌊(((k : ℤ) * x : ℤ) : ℚ) / (N : ℚ)⌋ +
          ⌊((((N - k : ℕ) : ℤ) * x : ℤ) : ℚ) / (N : ℚ)⌋) := by
    rw [Finset.sum_add_distrib, ← hrev, ← two_mul]
  rw [htwo]
  have hterm :
      ∀ k ∈ S,
        ⌊(((k : ℤ) * x : ℤ) : ℚ) / (N : ℚ)⌋ +
          ⌊((((N - k : ℕ) : ℤ) * x : ℤ) : ℚ) / (N : ℚ)⌋ =
          (x - 1) + if (N : ℤ) ∣ (k : ℤ) * x then 1 else 0 := by
    intro k hk
    have hk_le : k ≤ N := by
      rw [Finset.mem_Icc] at hk
      omega
    have hsplit :
        ((((N - k : ℕ) : ℤ) * x : ℤ) : ℚ) / (N : ℚ) =
          -((((k : ℤ) * x : ℤ) : ℚ) / (N : ℚ)) + (x : ℚ) := by
      rw [Nat.cast_sub hk_le]
      push_cast
      field_simp [hNq]
      ring
    rw [hsplit, Int.floor_add_intCast, floor_neg_rat]
    split_ifs with hd
    · have hgap := ceil_sub_floor_intCast_div_natCast_of_dvd hN hd
      omega
    · have hgap := ceil_sub_floor_intCast_div_natCast_of_not_dvd hN hd
      omega
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
    Finset.sum_boole]
  have hcardS : (S.card : ℤ) = (N : ℤ) - 1 := by
    have hc : S.card = N - 1 := by
      rw [Nat.card_Icc]
      omega
    rw [hc, Nat.cast_sub hN, Nat.cast_one]
  have hgcd_pos : 1 ≤ Int.gcd x N := Nat.gcd_pos_of_pos_right x.natAbs hN
  have hcardF : (S.filter (fun k : ℕ ↦ (N : ℤ) ∣ (k : ℤ) * x)).card = Int.gcd x N - 1 :=
    card_filter_Icc_dvd_mul_int hN x
  rw [hcardS, hcardF, Nat.cast_sub hgcd_pos, Nat.cast_one]
  ring

/-- Specialization of `Int.two_mul_sum_Icc_floor_mul_div_int` when `Int.gcd x N = 1`. -/
theorem two_mul_sum_Icc_floor_mul_div_int_of_gcd_eq_one {N : ℕ} (hN : 0 < N) {x : ℤ}
    (hx : Int.gcd x N = 1) :
    2 * ∑ k ∈ Finset.Icc 1 (N - 1), ⌊(((k : ℤ) * x : ℤ) : ℚ) / (N : ℚ)⌋ =
      (x - 1) * ((N : ℤ) - 1) := by
  rw [two_mul_sum_Icc_floor_mul_div_int hN x, hx]
  ring

/-- **Gauss's floor-quotient sum on `ℕ`**: for positive natural numbers `a` and `b`,
`2 * ∑ k ∈ Finset.Icc 1 (b - 1), (k * a) / b = (a - 1) * (b - 1) + Nat.gcd a b - 1`. -/
theorem two_mul_sum_Icc_div_nat {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    2 * ∑ k ∈ Finset.Icc 1 (b - 1), (k * a) / b =
      (a - 1) * (b - 1) + Nat.gcd a b - 1 := by
  have h := two_mul_sum_Icc_floor_mul_div_int hb (a : ℤ)
  have hsum :
      ∑ k ∈ Finset.Icc 1 (b - 1), ⌊(((k : ℤ) * (a : ℤ) : ℤ) : ℚ) / (b : ℚ)⌋ =
        ((∑ k ∈ Finset.Icc 1 (b - 1), (k * a) / b : ℕ) : ℤ) := by
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Nat.cast_mul, floor_intCast_div_natCast hb]
    exact Int.ofNat_ediv_ofNat
  rw [hsum] at h
  have hgcd_eq : Int.gcd (a : ℤ) b = Nat.gcd a b := by
    simp [Int.gcd]
  rw [hgcd_eq] at h
  have hgcd_pos : 1 ≤ Nat.gcd a b := Nat.gcd_pos_of_pos_left b ha
  have hrhs :
      ((a : ℤ) - 1) * ((b : ℤ) - 1) + (Nat.gcd a b : ℤ) - 1 =
        (((a - 1) * (b - 1) + Nat.gcd a b - 1 : ℕ) : ℤ) := by
    have hle : 1 ≤ (a - 1) * (b - 1) + Nat.gcd a b := le_add_of_le_right hgcd_pos
    rw [Nat.cast_sub hle, Nat.cast_add, Nat.cast_mul, Nat.cast_sub ha, Nat.cast_sub hb,
      Nat.cast_one]
  rw [hrhs] at h
  exact_mod_cast h

/-- For positive natural numbers `a` and `b`, `(a - 1) * (b - 1) + Nat.gcd a b - 1` is even. -/
theorem two_dvd_mul_sub_one_add_gcd_sub_one {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    2 ∣ ((a - 1) * (b - 1) + Nat.gcd a b - 1) :=
  ⟨∑ k ∈ Finset.Icc 1 (b - 1), (k * a) / b, (two_mul_sum_Icc_div_nat ha hb).symm⟩

/-- **Gauss's floor-quotient sum on `ℚ`**: for positive natural numbers `a` and `b`,
`∑ k ∈ Finset.Icc 1 (b - 1), ⌊((k * a : ℕ) : ℚ) / (b : ℚ)⌋` equals
`(((a - 1) * (b - 1) + Nat.gcd a b - 1 : ℕ) : ℤ) / 2`. -/
theorem sum_Icc_floor_mul_div_rat {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    ∑ k ∈ Finset.Icc 1 (b - 1), ⌊((k * a : ℕ) : ℚ) / (b : ℚ)⌋ =
      (((a - 1) * (b - 1) + Nat.gcd a b - 1 : ℕ) : ℤ) / 2 := by
  have hnat := two_mul_sum_Icc_div_nat ha hb
  have hsum :
      ∑ k ∈ Finset.Icc 1 (b - 1), ⌊((k * a : ℕ) : ℚ) / (b : ℚ)⌋ =
        ((∑ k ∈ Finset.Icc 1 (b - 1), (k * a) / b : ℕ) : ℤ) := by
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Int.cast_natCast (k * a), floor_intCast_div_natCast hb]
    exact Int.ofNat_ediv_ofNat
  rw [hsum, ← hnat]
  push_cast
  exact (Int.mul_ediv_cancel_left _ (by decide : (2 : ℤ) ≠ 0)).symm

/-- Coprime rational Gauss floor-sum formula: if `0 < a`, `0 < b`, and `Nat.Coprime a b`, then
`2 * ∑ k ∈ Finset.Icc 1 (b - 1), ⌊((k * a : ℕ) : ℚ) / (b : ℚ)⌋ = (a - 1 : ℤ) * (b - 1 : ℤ)`. -/
theorem two_mul_sum_Icc_floor_mul_div_rat_of_coprime {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hab : Nat.Coprime a b) :
    2 * ∑ k ∈ Finset.Icc 1 (b - 1), ⌊((k * a : ℕ) : ℚ) / (b : ℚ)⌋ =
      ((a : ℤ) - 1) * ((b : ℤ) - 1) := by
  have hnat := two_mul_sum_Icc_div_nat ha hb
  rw [hab.gcd_eq_one, Nat.add_sub_cancel] at hnat
  have hsum :
      ∑ k ∈ Finset.Icc 1 (b - 1), ⌊((k * a : ℕ) : ℚ) / (b : ℚ)⌋ =
        ((∑ k ∈ Finset.Icc 1 (b - 1), (k * a) / b : ℕ) : ℤ) := by
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Int.cast_natCast (k * a), floor_intCast_div_natCast hb]
    exact Int.ofNat_ediv_ofNat
  rw [hsum]
  have hcast :
      (2 : ℤ) * ((∑ k ∈ Finset.Icc 1 (b - 1), (k * a) / b : ℕ) : ℤ) =
        (((a - 1) * (b - 1) : ℕ) : ℤ) := by
    exact_mod_cast hnat
  rw [hcast, Nat.cast_mul, Nat.cast_sub ha, Nat.cast_sub hb, Nat.cast_one]

/-- **Gauss's floor-quotient sum on `ℝ`**: for positive natural numbers `a` and `b`,
`∑ k ∈ Finset.Icc 1 (b - 1), ⌊((k : ℝ) * (a : ℝ)) / (b : ℝ)⌋` equals
`(((a - 1) * (b - 1) + Nat.gcd a b - 1 : ℕ) : ℤ) / 2`. -/
theorem sum_Icc_floor_mul_div_real {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    ∑ k ∈ Finset.Icc 1 (b - 1), ⌊((k : ℝ) * (a : ℝ)) / (b : ℝ)⌋ =
      (((a - 1) * (b - 1) + Nat.gcd a b - 1 : ℕ) : ℤ) / 2 := by
  rw [← sum_Icc_floor_mul_div_rat ha hb]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hcast : ((k : ℝ) * (a : ℝ)) / (b : ℝ) = ((((k * a : ℕ) : ℚ) / (b : ℚ) : ℚ) : ℝ) := by
    push_cast
    rfl
  rw [hcast, Rat.floor_cast]

/-- Exact real-valued form of `FloorCeil.sum_Icc_floor_mul_div_real`, expressing the floor sum
directly as `(((a - 1) * (b - 1) + Nat.gcd a b - 1 : ℝ)) / 2` without integer division
truncation. -/
theorem cast_sum_Icc_floor_mul_div_real {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    ((∑ k ∈ Finset.Icc 1 (b - 1), ⌊((k : ℝ) * (a : ℝ)) / (b : ℝ)⌋ : ℤ) : ℝ) =
      (((a - 1) * (b - 1) + Nat.gcd a b - 1 : ℝ)) / 2 := by
  rw [sum_Icc_floor_mul_div_real ha hb]
  obtain ⟨m, hm⟩ := two_dvd_mul_sub_one_add_gcd_sub_one ha hb
  have hgcd_pos : 1 ≤ Nat.gcd a b := Nat.gcd_pos_of_pos_left b ha
  have hle : 1 ≤ (a - 1) * (b - 1) + Nat.gcd a b := le_add_of_le_right hgcd_pos
  have hrhs_cast :
      (((a - 1) * (b - 1) + Nat.gcd a b - 1 : ℕ) : ℝ) =
        ((a : ℝ) - 1) * ((b : ℝ) - 1) + (Nat.gcd a b : ℝ) - 1 := by
    rw [Nat.cast_sub hle, Nat.cast_add, Nat.cast_mul, Nat.cast_sub ha, Nat.cast_sub hb,
      Nat.cast_one]
  rw [← hrhs_cast, hm]
  push_cast
  rw [Int.mul_ediv_cancel_left _ (by decide : (2 : ℤ) ≠ 0)]
  push_cast
  ring

end GaussFloorSum

/-! ### Coprime Modular Uniqueness, Inverses, and Hurwitz Numerator Parity -/

section ModularAndParity

/-- If `Int.gcd m N = 1`, then `(N : ℤ) ∣ x * m` holds if and only if `(N : ℤ) ∣ x`. -/
theorem dvd_mul_iff_dvd_of_gcd_eq_one {N : ℕ} {m : ℤ} (hm : Int.gcd m N = 1) (x : ℤ) :
    (N : ℤ) ∣ x * m ↔ (N : ℤ) ∣ x :=
  ⟨fun h ↦ Int.dvd_of_dvd_mul_left_of_gcd_one h (Int.gcd_comm m (N : ℤ) ▸ hm),
    fun h ↦ dvd_mul_of_dvd_left h m⟩

/-- For `0 < i < N` and `Int.gcd m N = 1`, `(N : ℤ)` does not divide `(i : ℤ) * m`. -/
theorem not_dvd_natCast_mul_of_gcd_eq_one {N i : ℕ} (hi₀ : 0 < i) (hi : i < N) {m : ℤ}
    (hm : Int.gcd m N = 1) : ¬ (N : ℤ) ∣ (i : ℤ) * m := by
  rw [dvd_mul_iff_dvd_of_gcd_eq_one hm, Int.natCast_dvd_natCast]
  exact Nat.not_dvd_of_pos_of_lt hi₀ hi

/-- For `0 < i < N` and `Int.gcd m N = 1`, the ceiling and floor of `((i : ℤ) * m : ℚ) / N` differ
by `1`. -/
theorem ceil_sub_floor_natCast_mul_div_of_gcd_eq_one {N i : ℕ} (hi₀ : 0 < i) (hi : i < N)
    {m : ℤ} (hm : Int.gcd m N = 1) :
    ⌈(((i : ℤ) * m : ℤ) : ℚ) / (N : ℚ)⌉ - ⌊(((i : ℤ) * m : ℤ) : ℚ) / (N : ℚ)⌋ = 1 :=
  ceil_sub_floor_intCast_div_natCast_of_not_dvd (Nat.lt_trans hi₀ hi)
    (not_dvd_natCast_mul_of_gcd_eq_one hi₀ hi hm)

/-- For `0 < N` and `Int.gcd m N = 1`, every integer `a` admits a unique natural number `k < N`
satisfying `(N : ℤ) ∣ (a - (k : ℤ) * m)`. -/
theorem existsUnique_lt_and_dvd_sub_mul {N : ℕ} (hN : 0 < N) {m : ℤ} (hm : Int.gcd m N = 1)
    (a : ℤ) : ∃! k : ℕ, k < N ∧ (N : ℤ) ∣ (a - (k : ℤ) * m) := by
  have hNz : (0 : ℤ) < (N : ℤ) := Int.natCast_pos.mpr hN
  have hbez := Int.gcd_eq_gcd_ab m (N : ℤ)
  rw [hm, Nat.cast_one] at hbez
  obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg (a * Int.gcdA m (N : ℤ)) hNz.ne')
  have hr₁ : (r : ℤ) < (N : ℤ) := hr ▸ Int.emod_lt_of_pos (a * Int.gcdA m (N : ℤ)) hNz
  have hr_eq : (r : ℤ) = a * Int.gcdA m (N : ℤ) -
      (N : ℤ) * ((a * Int.gcdA m (N : ℤ)) / (N : ℤ)) :=
    hr.symm.trans (Int.emod_def _ _)
  have hr_dvd : (N : ℤ) ∣ (a - (r : ℤ) * m) := by
    refine ⟨a * Int.gcdB m (N : ℤ) + m * ((a * Int.gcdA m (N : ℤ)) / (N : ℤ)), ?_⟩
    calc
      a - (r : ℤ) * m
        = a * 1 - (a * Int.gcdA m (N : ℤ) -
            (N : ℤ) * ((a * Int.gcdA m (N : ℤ)) / (N : ℤ))) * m := by rw [mul_one, ← hr_eq]
      _ = a * (m * Int.gcdA m (N : ℤ) + (N : ℤ) * Int.gcdB m (N : ℤ)) -
            (a * Int.gcdA m (N : ℤ) -
              (N : ℤ) * ((a * Int.gcdA m (N : ℤ)) / (N : ℤ))) * m := by rw [← hbez]
      _ = (N : ℤ) * (a * Int.gcdB m (N : ℤ) + m * ((a * Int.gcdA m (N : ℤ)) / (N : ℤ))) := by ring
  refine ⟨r, ⟨Int.ofNat_lt.mp hr₁, hr_dvd⟩, ?_⟩
  rintro k ⟨hk_lt, hk_dvd⟩
  have hdiff : (N : ℤ) ∣ ((r : ℤ) - (k : ℤ)) * m := by
    have hsub : (N : ℤ) ∣ (a - (k : ℤ) * m) - (a - (r : ℤ) * m) := dvd_sub hk_dvd hr_dvd
    have heq : (a - (k : ℤ) * m) - (a - (r : ℤ) * m) = ((r : ℤ) - (k : ℤ)) * m := by ring
    rwa [heq] at hsub
  obtain ⟨q, hq⟩ := (dvd_mul_iff_dvd_of_gcd_eq_one hm ((r : ℤ) - (k : ℤ))).mp hdiff
  have hk_lt_z : (k : ℤ) < (N : ℤ) := Int.ofNat_lt.mpr hk_lt
  have hq0 : q = 0 := by nlinarith
  rw [hq0, mul_zero] at hq
  omega

/-- Natural-number coprime specialization of `FloorCeil.existsUnique_lt_and_dvd_sub_mul`. -/
theorem existsUnique_lt_and_dvd_sub_mul_nat {N m : ℕ} (hN : 0 < N) (hm : Nat.Coprime m N)
    (a : ℤ) : ∃! k : ℕ, k < N ∧ (N : ℤ) ∣ (a - (k : ℤ) * (m : ℤ)) := by
  have hgcd : Int.gcd (m : ℤ) (N : ℤ) = 1 := by
    rw [Int.gcd_def, Int.natAbs_natCast, Int.natAbs_natCast]
    exact hm
  exact existsUnique_lt_and_dvd_sub_mul hN hgcd a

/-- Prime-power specialization of `FloorCeil.existsUnique_lt_and_dvd_sub_mul`: for `p` prime, any
`n : ℕ`, and `Int.gcd m p = 1`, every integer `a` admits a unique `k < p ^ n` with
`(p ^ n : ℤ) ∣ (a - (k : ℤ) * m)`. -/
theorem existsUnique_lt_pow_and_dvd_sub_mul {p : ℕ} (hp : p.Prime) (n : ℕ) {m : ℤ}
    (hm : Int.gcd m p = 1) (a : ℤ) :
    ∃! k : ℕ, k < p ^ n ∧ ((p ^ n : ℕ) : ℤ) ∣ (a - (k : ℤ) * m) := by
  have hpow : Int.gcd m ((p ^ n : ℕ) : ℤ) = 1 := by
    rw [Nat.cast_pow]
    exact Int.gcd_pow_right_of_gcd_eq_one hm
  exact existsUnique_lt_and_dvd_sub_mul (pow_pos hp.pos n) hpow a

/-- For a prime `p`, `0 < n`, and `Int.gcd m p = 1`, there exists an integer `l` in
`1 ≤ l ≤ p ^ n - 1` coprime to `p` that is the modular inverse of `-m` modulo `p ^ n`, i.e.,
`((p ^ n : ℕ) : ℤ) ∣ (-l * m - 1)`. -/
theorem exists_int_gcd_eq_one_and_dvd_neg_mul_sub_one {p : ℕ} (hp : p.Prime) {n : ℕ}
    (hn : 0 < n) {m : ℤ} (hm : Int.gcd m p = 1) :
    ∃ l : ℤ, 1 ≤ l ∧ l ≤ ((p ^ n : ℕ) : ℤ) - 1 ∧ Int.gcd l p = 1 ∧
      ((p ^ n : ℕ) : ℤ) ∣ (-l * m - 1) := by
  obtain ⟨k, ⟨hk_lt, hk_dvd⟩, _⟩ := existsUnique_lt_pow_and_dvd_sub_mul hp n hm (-1)
  have hpn_ge : 2 ≤ p ^ n := by
    calc
      2 ≤ p ^ 1 := by rw [pow_one]; exact hp.two_le
      _ ≤ p ^ n := Nat.pow_le_pow_right hp.pos hn
  have hk_ne : k ≠ 0 := by
    rintro rfl
    simp only [Nat.cast_zero, zero_mul, sub_zero] at hk_dvd
    have hd : p ^ n ∣ 1 := by
      rw [← Int.natCast_dvd_natCast]
      simpa using hk_dvd
    have hle := Nat.le_of_dvd Nat.one_pos hd
    omega
  refine ⟨(k : ℤ), by omega, by omega, ?_, ?_⟩
  · rw [Int.gcd_def, Int.natAbs_natCast, Int.natAbs_natCast, ← Nat.coprime_iff_gcd_eq_one]
    refine Nat.coprime_comm.mp ((hp.coprime_iff_not_dvd).mpr fun hp_dvd ↦ ?_)
    have hpn_dvd_p : (p : ℤ) ∣ ((p ^ n : ℕ) : ℤ) := by
      exact_mod_cast dvd_pow_self p hn.ne'
    have hp_dvd_sub : (p : ℤ) ∣ (-1 - (k : ℤ) * m) := dvd_trans hpn_dvd_p hk_dvd
    have hp_dvd_km : (p : ℤ) ∣ (k : ℤ) * m :=
      dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hp_dvd) m
    have hp_dvd_neg1 : (p : ℤ) ∣ (-1 : ℤ) := by
      have hadd := dvd_add hp_dvd_sub hp_dvd_km
      simpa using hadd
    have hp_dvd_1 : p ∣ 1 := by
      rw [← Int.natCast_dvd_natCast]
      simpa using hp_dvd_neg1
    exact hp.not_dvd_one hp_dvd_1
  · have heq : -(k : ℤ) * m - 1 = -1 - (k : ℤ) * m := by ring
    rwa [heq]

/-- If `0 < N`, `u < N`, and `(N : ℤ) ∣ ((u : ℤ) + x)`, then `-(u : ℤ) = x - N * ⌈(x : ℚ) / N⌉`. -/
theorem neg_natCast_eq_sub_natCast_mul_ceil_of_dvd {N : ℕ} (hN : 0 < N) {u : ℕ} (hu : u < N)
    {x : ℤ} (hdvd : (N : ℤ) ∣ ((u : ℤ) + x)) :
    -(u : ℤ) = x - (N : ℤ) * ⌈(x : ℚ) / (N : ℚ)⌉ := by
  rcases hdvd with ⟨q, hq⟩
  have hx : x = -(u : ℤ) + q * (N : ℤ) := by linarith
  rw [hx, ceil_add_mul_natCast_div hN (-(u : ℤ)) q, Int.cast_neg, ceil_neg_natCast_div_eq_zero hu,
    zero_add]
  ring

/-- Under the hypotheses of `FloorCeil.neg_natCast_eq_sub_natCast_mul_ceil_of_dvd`, for every
`y : ℤ`, `⌊((-(u : ℤ) * y : ℤ) : ℚ) / N⌋ = ⌊((x * y : ℤ) : ℚ) / N⌋ - y * ⌈(x : ℚ) / N⌉`. -/
theorem floor_neg_natCast_mul_div_of_dvd {N : ℕ} (hN : 0 < N) {u : ℕ} (hu : u < N) {x : ℤ}
    (hdvd : (N : ℤ) ∣ ((u : ℤ) + x)) (y : ℤ) :
    ⌊((-(u : ℤ) * y : ℤ) : ℚ) / (N : ℚ)⌋ =
      ⌊((x * y : ℤ) : ℚ) / (N : ℚ)⌋ - y * ⌈(x : ℚ) / (N : ℚ)⌉ := by
  have hu_eq := neg_natCast_eq_sub_natCast_mul_ceil_of_dvd hN hu hdvd
  have hmul : -(u : ℤ) * y = x * y + (-(y * ⌈(x : ℚ) / (N : ℚ)⌉)) * (N : ℤ) := by
    rw [hu_eq]
    ring
  rw [hmul, floor_add_mul_natCast_div hN (x * y) (-(y * ⌈(x : ℚ) / (N : ℚ)⌉))]
  ring

/-- General parity identity for Hurwitz-type numerators over `ℤ`: if `(M - 1) * (n_exp i + 1)` is
even for every `i ∈ I`, then `(M - 1) * (∑ i ∈ I, n_exp i * d_deg i + ∑ i ∈ I, d_deg i - 2)` is
even. -/
theorem even_sub_one_mul_sum_int_of_forall_even {ι : Type*} (I : Finset ι) (M : ℤ)
    (n_exp d_deg : ι → ℤ) (heven : ∀ i ∈ I, Even ((M - 1) * (n_exp i + 1))) :
    Even ((M - 1) * (∑ i ∈ I, n_exp i * d_deg i + ∑ i ∈ I, d_deg i - 2)) := by
  have hrew :
      (M - 1) * (∑ i ∈ I, n_exp i * d_deg i + ∑ i ∈ I, d_deg i - 2) =
        (∑ i ∈ I, (M - 1) * (n_exp i + 1) * d_deg i) - 2 * (M - 1) := by
    have hsum_add :
        ∑ i ∈ I, n_exp i * d_deg i + ∑ i ∈ I, d_deg i =
          ∑ i ∈ I, (n_exp i + 1) * d_deg i := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum_add, mul_sub, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ by ring
    · ring
  rw [hrew]
  refine Even.sub ?_ ⟨M - 1, by ring⟩
  exact Finset.sum_induction _ (fun a ↦ Even a) (fun _ _ ha hb ↦ ha.add hb) Even.zero
    (fun i hi ↦ (heven i hi).mul_right (d_deg i))

/-- Integer parity of the Hurwitz genus numerator: for prime `p`, any `n : ℕ`, and exponents
`n_exp i` coprime to `p` on `I`,
`((p : ℤ) ^ n - 1) * (∑ i ∈ I, n_exp i * d_deg i + ∑ i ∈ I, d_deg i - 2)` is even. -/
theorem even_pow_sub_one_mul_sum_int {ι : Type*} (I : Finset ι) {p : ℕ} (hp : p.Prime)
    (n : ℕ) (n_exp d_deg : ι → ℤ) (hcop : ∀ i ∈ I, Int.gcd (n_exp i) p = 1) :
    Even (((p : ℤ) ^ n - 1) * (∑ i ∈ I, n_exp i * d_deg i + ∑ i ∈ I, d_deg i - 2)) := by
  refine even_sub_one_mul_sum_int_of_forall_even I ((p : ℤ) ^ n) n_exp d_deg fun i hi ↦ ?_
  rcases hp.eq_two_or_odd' with rfl | hp_odd
  · refine Even.mul_left ?_ _
    have hgcd : Nat.gcd (n_exp i).natAbs 2 = 1 := hcop i hi
    have hnot_dvd : ¬ (2 : ℤ) ∣ n_exp i := by
      rintro ⟨k, hk⟩
      have hdvd2 : 2 ∣ (n_exp i).natAbs := by
        rw [← Int.natCast_dvd_natCast]
        exact Int.dvd_natAbs.mpr ⟨k, hk⟩
      have h2_dvd_gcd : 2 ∣ Nat.gcd (n_exp i).natAbs 2 := Nat.dvd_gcd hdvd2 dvd_rfl
      rw [hgcd] at h2_dvd_gcd
      omega
    have hmod : n_exp i % 2 = 1 := by
      have hm₀ := Int.emod_nonneg (n_exp i) (by decide : (2 : ℤ) ≠ 0)
      have hm₁ := Int.emod_lt_of_pos (n_exp i) (by decide : (0 : ℤ) < 2)
      have hne0 : n_exp i % 2 ≠ 0 := fun h0 ↦ hnot_dvd (Int.dvd_of_emod_eq_zero h0)
      omega
    refine ⟨(n_exp i + 1) / 2, ?_⟩
    have hd := Int.emod_def (n_exp i + 1) 2
    omega
  · refine Even.mul_right ?_ _
    have hp_odd_z : Odd (p : ℤ) := by
      obtain ⟨k, hk⟩ := hp_odd
      exact ⟨k, by exact_mod_cast hk⟩
    obtain ⟨k, hk⟩ := Odd.pow hp_odd_z (n := n)
    exact ⟨k, by linarith⟩

/-- Natural-number parity of the Hurwitz genus numerator: for prime `p`, any `n : ℕ`, and exponents
`n_exp i` coprime to `p` on `I`, `(p ^ n - 1) * (∑ i ∈ I, n_exp i * d_deg i + ∑ i ∈ I, d_deg i - 2)`
is even. -/
theorem even_pow_sub_one_mul_sum_nat {ι : Type*} (I : Finset ι) {p : ℕ} (hp : p.Prime)
    (n : ℕ) (n_exp d_deg : ι → ℕ) (hcop : ∀ i ∈ I, Nat.Coprime (n_exp i) p) :
    Even ((p ^ n - 1) * (∑ i ∈ I, n_exp i * d_deg i + ∑ i ∈ I, d_deg i - 2)) := by
  have hpn_pos : 1 ≤ p ^ n := Nat.one_le_pow n p hp.pos
  by_cases hlt : ∑ i ∈ I, n_exp i * d_deg i + ∑ i ∈ I, d_deg i < 2
  · rcases hp.eq_two_or_odd' with rfl | hp_odd
    · have heven_sum : Even (∑ i ∈ I, n_exp i * d_deg i + ∑ i ∈ I, d_deg i) := by
        have hrew :
            ∑ i ∈ I, n_exp i * d_deg i + ∑ i ∈ I, d_deg i =
              ∑ i ∈ I, (n_exp i + 1) * d_deg i := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
        rw [hrew]
        refine Finset.sum_induction _ (fun a ↦ Even a) (fun _ _ ha hb ↦ ha.add hb) Even.zero
          (fun i hi ↦ ?_)
        have hodd_ni : Odd (n_exp i) := Nat.Coprime.odd_of_right (hcop i hi)
        exact (hodd_ni.add_odd odd_one).mul_right (d_deg i)
      obtain ⟨k, hk⟩ := heven_sum
      have h0 : ∑ i ∈ I, n_exp i * d_deg i + ∑ i ∈ I, d_deg i = 0 := by omega
      rw [h0]
      simp
    · refine Even.mul_right ?_ _
      obtain ⟨k, hk⟩ := hp_odd.pow (n := n)
      exact ⟨k, by omega⟩
  · push Not at hlt
    have hint := even_pow_sub_one_mul_sum_int I hp n (fun i ↦ (n_exp i : ℤ))
      (fun i ↦ (d_deg i : ℤ)) (fun i hi ↦ by
        rw [Int.gcd_def, Int.natAbs_natCast, Int.natAbs_natCast]
        exact hcop i hi)
    have hcast :
        (((p ^ n - 1) * (∑ i ∈ I, n_exp i * d_deg i + ∑ i ∈ I, d_deg i - 2) : ℕ) : ℤ) =
          ((p : ℤ) ^ n - 1) *
            (∑ i ∈ I, (n_exp i : ℤ) * (d_deg i : ℤ) + ∑ i ∈ I, (d_deg i : ℤ) - 2) := by
      rw [Nat.cast_mul, Nat.cast_sub hpn_pos, Nat.cast_pow, Nat.cast_one, Nat.cast_sub hlt]
      push_cast
      rfl
    rw [← Int.even_natCast, hcast]
    exact hint

/-- On a nonempty index set `I` with positive exponents `0 < n_exp i` and positive degrees
`0 < d_deg i`, the Hurwitz sum satisfies `2 ≤ ∑ i ∈ I, n_exp i * d_deg i + ∑ i ∈ I, d_deg i`. -/
theorem two_le_sum_mul_add_sum_of_nonempty {ι : Type*} {I : Finset ι} (hI : I.Nonempty)
    {n_exp d_deg : ι → ℕ} (hn : ∀ i ∈ I, 0 < n_exp i) (hd : ∀ i ∈ I, 0 < d_deg i) :
    2 ≤ ∑ i ∈ I, n_exp i * d_deg i + ∑ i ∈ I, d_deg i := by
  classical
  obtain ⟨i₀, hi₀⟩ := hI
  have h1 : 1 ≤ ∑ i ∈ I, n_exp i * d_deg i := by
    have hpos : 1 ≤ n_exp i₀ * d_deg i₀ := Nat.mul_pos (hn i₀ hi₀) (hd i₀ hi₀)
    have hsplit := Finset.add_sum_erase I (fun i ↦ n_exp i * d_deg i) hi₀
    omega
  have h2 : 1 ≤ ∑ i ∈ I, d_deg i := by
    have hpos : 1 ≤ d_deg i₀ := hd i₀ hi₀
    have hsplit := Finset.add_sum_erase I d_deg hi₀
    omega
  omega

end ModularAndParity

end FloorCeil

end Papers.arxiv_2605_29311
