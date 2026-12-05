module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamín Guzmán, "bsort: A theoretically
   efficient non-comparison-based sorting algorithm for integer and floating-point numbers",
   arXiv:2603.08929, https://arxiv.org/abs/2603.08929. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.Order.Field.Rat

import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Floating-Point Representation Theory: Theorems 1 and 2 and Normalized Sufficiency

This module formalizes the rational and floating-point representation theory of Section 3.2 of
arXiv:2603.08929 (`main.tex:464-568`):
- Theorem 1 (`theorem:rational-to-integer`, `main.tex:466-487`): every rational number with a
  finite fractional representation in an integer base `b > 1` can be written `x = s · m · b^p`
  with `s ∈ {-1, 1}`, `m ∈ ℕ`, and `p ∈ ℤ`, `p ≤ 0`, together with all five examples
  (`main.tex:491-497`).
- Counterexamples showing that hierarchical `(sign, exponent, mantissa)` sorting fails on
  *unnormalized* Theorem 1 representations (even using the paper's own representations of
  `0.0` and `0.5` from `main.tex:518`, and for any base `b > 1` using `1` and `1 + 1/b`).
- Sharp repair of Theorem 3 (`theorem:correctness-float`) on *normalized* base-`b` floating-point
  representations: hierarchical `sign → exponent → mantissa` order (with negative-partition
  direction inversion) is a total order agreeing monotonically with numerical `ℚ` order.
- Theorem 2 (`theorem:order-necessity`, `main.tex:509-532`): on normalized base-`b` floats (for
  any `b > 1` and precision `d ≥ 2`), every permutation of `{sign, exponent, mantissa}` other
  than `(sign, exponent, mantissa)` fails to respect numerical order under *every* choice of
  per-key sort directions. Also verifies the paper's specific counterexample triples
  `[-2.0, 0.0, 0.5]` and `[0.75, 2.0]` (`main.tex:518-530`).

## Main definitions

- `Papers.arxiv_2603_08929.HasFiniteBaseRep`: finite base-`b` fractional representation of a
  rational number.
- `Papers.arxiv_2603_08929.RationalFloatRep`: `(sign, exp, mant)` floating-point triple.
- `Papers.arxiv_2603_08929.FloatSortKey`: the three sort keys `sign`, `exponent`, `mantissa`.
- `Papers.arxiv_2603_08929.hierLt`: strict hierarchical 3-key comparison for any key ordering
  and direction schedule.
- `Papers.arxiv_2603_08929.canonicalFloatLe`: canonical `sign → exponent → mantissa` order
  with inverted direction for negative numbers.
- `Papers.arxiv_2603_08929.IsNormalizedRep`: normalized base-`b` precision-`d` representation.

## Main results

- `Papers.arxiv_2603_08929.theorem_rational_to_integer`: Theorem 1 (`main.tex:466-473`).
- `Papers.arxiv_2603_08929.theorem_correctness_float_unnormalized_counterexample`: refutation
  of hierarchical sorting on unnormalized Theorem 1 triples.
- `Papers.arxiv_2603_08929.canonicalFloatLe_toRat_le`: repaired Theorem 3 sufficiency on
  normalized base-`b` floating-point triples.
- `Papers.arxiv_2603_08929.theorem_order_necessity`: Theorem 2 (`main.tex:509-512`) proving
  necessity of the `(sign, exponent, mantissa)` hierarchy across all 5 non-canonical key orders.
-/

public section

namespace Papers.arxiv_2603_08929

/-- A rational number `x` has a finite fractional representation in integer base `b` if
`x = s · (a + c / b^q)` with `s ∈ {-1, 1}`, integer part `a : ℕ`, and `q`-digit fractional
part `c < b^q` (`main.tex:476-478`). -/
@[expose] def HasFiniteBaseRep (b : ℕ) (x : ℚ) : Prop :=
  ∃ (s : ℤ) (a q c : ℕ),
    (s = -1 ∨ s = 1) ∧ c < b ^ q ∧ x = (s : ℚ) * ((a : ℚ) + (c : ℚ) / (b : ℚ) ^ q)

/-- Equivalent characterization of `HasFiniteBaseRep b x` for `b > 1`: `x = k / b^q` for some
integer `k` and natural number `q`. -/
theorem hasFiniteBaseRep_iff_exists_div_pow {b : ℕ} (hb : 1 < b) (x : ℚ) :
    HasFiniteBaseRep b x ↔ ∃ (k : ℤ) (q : ℕ), x = (k : ℚ) / (b : ℚ) ^ q := by
  have hb0 : (b : ℚ) ≠ 0 := by exact_mod_cast (show b ≠ 0 by omega)
  constructor
  · rintro ⟨s, a, q, c, _, _, hx⟩
    refine ⟨s * (a * (b : ℤ) ^ q + c), q, ?_⟩
    rw [hx]
    have hbp : (b : ℚ) ^ q ≠ 0 := pow_ne_zero q hb0
    push_cast
    field_simp [hbp]
  · rintro ⟨k, q, hx⟩
    let s : ℤ := if k < 0 then -1 else 1
    let n : ℕ := k.natAbs
    let a : ℕ := n / b ^ q
    let c : ℕ := n % b ^ q
    have hpow_pos : 0 < b ^ q := Nat.pow_pos (by omega)
    have hc_lt : c < b ^ q := Nat.mod_lt n hpow_pos
    have hs_mem : s = -1 ∨ s = 1 := by
      dsimp only [s]
      split_ifs <;> simp
    have hk_eq : (k : ℚ) = (s : ℚ) * (n : ℚ) := by
      dsimp only [s, n]
      split_ifs with hneg
      · have h1 : (k.natAbs : ℤ) = -k := Int.ofNat_natAbs_of_nonpos (by omega)
        have h2 : (k.natAbs : ℚ) = -(k : ℚ) := by
          have := congrArg (Int.cast (R := ℚ)) h1
          simpa using this
        push_cast
        linarith
      · have h1 : (k.natAbs : ℤ) = k := Int.ofNat_natAbs_of_nonneg (by omega)
        have h2 : (k.natAbs : ℚ) = (k : ℚ) := by
          have := congrArg (Int.cast (R := ℚ)) h1
          simpa using this
        push_cast
        linarith
    have hn_eq : n = a * b ^ q + c := by
      dsimp only [a, c]
      have hdm := Nat.div_add_mod n (b ^ q)
      rw [Nat.mul_comm] at hdm
      exact hdm.symm
    refine ⟨s, a, q, c, hs_mem, hc_lt, ?_⟩
    rw [hx, hk_eq]
    have hn_rat : (n : ℚ) = (a : ℚ) * (b : ℚ) ^ q + (c : ℚ) := by exact_mod_cast hn_eq
    have hbp : (b : ℚ) ^ q ≠ 0 := pow_ne_zero q hb0
    rw [hn_rat]
    field_simp [hbp]

/-- **Theorem 1** (`theorem:rational-to-integer`, `main.tex:466-487`): Every rational number `x`
with a finite fractional representation in an integer base `b > 1` can be expressed in the form
`x = s · m · b^p` where `s ∈ {-1, 1}`, `m : ℕ`, and `p : ℤ` with `p ≤ 0`. -/
theorem theorem_rational_to_integer {b : ℕ} (hb : 1 < b) {x : ℚ}
    (hx : HasFiniteBaseRep b x) :
    ∃ (s : ℤ) (m : ℕ) (p : ℤ),
      (s = -1 ∨ s = 1) ∧ p ≤ 0 ∧ x = (s : ℚ) * (m : ℚ) * (b : ℚ) ^ p := by
  rcases hx with ⟨s, a, q, c, hs, _, hx_eq⟩
  have hb0 : (b : ℚ) ≠ 0 := by exact_mod_cast (show b ≠ 0 by omega)
  have hbp : (b : ℚ) ^ q ≠ 0 := pow_ne_zero q hb0
  refine ⟨s, a * b ^ q + c, -(q : ℤ), hs, by omega, ?_⟩
  rw [hx_eq, zpow_neg, zpow_natCast]
  push_cast
  field_simp [hbp]

/-- Verification of the five numerical examples of Theorem 1 (`main.tex:491-497`). -/
theorem theorem_rational_to_integer_examples :
    ((1129 : ℚ) / 10 = (1 : ℚ) * (1129 : ℕ) * (10 : ℚ) ^ (-1 : ℤ)) ∧
    ((-8348975 : ℚ) / 1000000 = (-1 : ℚ) * (8348975 : ℕ) * (10 : ℚ) ^ (-6 : ℤ)) ∧
    ((31 : ℚ) / 4 = (1 : ℚ) * (31 : ℕ) * (2 : ℚ) ^ (-2 : ℤ)) ∧
    ((-11 : ℚ) / 2 = (-1 : ℚ) * (11 : ℕ) * (2 : ℚ) ^ (-1 : ℤ)) ∧
    ((4789 : ℚ) = (1 : ℚ) * (4789 : ℕ) * (10 : ℚ) ^ (0 : ℤ)) := by
  norm_num

/-- A signed base-`b` floating-point representation triple `(neg, exp, mant)` representing the
rational value `s · mant · b^exp` with `s = -1` if `neg` and `s = 1` otherwise. -/
@[ext] structure RationalFloatRep (b : ℕ) where
  /-- Sign flag: `true` represents `-1`, `false` represents `+1`. -/
  neg : Bool
  /-- Integer exponent `p`. -/
  exp : ℤ
  /-- Non-negative integer mantissa `m`. -/
  mant : ℕ
deriving DecidableEq

/-- Integer sign `s ∈ {-1, 1}` associated with a `RationalFloatRep`. -/
@[expose] def RationalFloatRep.signInt {b : ℕ} (r : RationalFloatRep b) : ℤ :=
  if r.neg then -1 else 1

/-- Rational value `s · m · b^p` denoted by a `RationalFloatRep b`. -/
@[expose] def RationalFloatRep.toRat {b : ℕ} (r : RationalFloatRep b) : ℚ :=
  (r.signInt : ℚ) * (r.mant : ℚ) * (b : ℚ) ^ r.exp

/-- Predicate asserting that `r` adheres strictly to the Theorem 1 range (`p ≤ 0`). -/
def RationalFloatRep.IsThm1Rep {b : ℕ} (r : RationalFloatRep b) : Prop :=
  r.exp ≤ 0

/-- The three component keys of a floating-point representation (`main.tex:499-532`). -/
inductive FloatSortKey where
  /-- Sign component `s`. -/
  | sign
  /-- Exponent component `p`. -/
  | exponent
  /-- Mantissa component `m`. -/
  | mantissa
deriving DecidableEq

/-- Integer key value extracted from `r` for a given `FloatSortKey`. -/
@[expose] def FloatSortKey.keyVal {b : ℕ} (r : RationalFloatRep b) : FloatSortKey → ℤ
  | .sign => r.signInt
  | .exponent => r.exp
  | .mantissa => (r.mant : ℤ)

/-- Direction-parameterized strict integer comparison. -/
@[expose] def dirLt (asc : Bool) (u v : ℤ) : Prop :=
  if asc then u < v else v < u

/-- Strict hierarchical three-pass ordering for key permutation `(k₁, k₂, k₃)` and arbitrary
partition-conditioned direction schedule `(d₁, d₂, d₃)`:
- Pass 1 orders strictly by `k₁` using direction `d₁`;
- Pass 2 (within equal-`k₁` partitions) orders strictly by `k₂` using direction `d₂ (k₁ x)`;
- Pass 3 (within equal-`(k₁, k₂)` partitions) orders strictly by `k₃` using `d₃ (k₁ x) (k₂ x)`. -/
@[expose] def hierLt {b : ℕ} (k₁ k₂ k₃ : FloatSortKey)
    (d₁ : Bool) (d₂ : ℤ → Bool) (d₃ : ℤ → ℤ → Bool)
    (x y : RationalFloatRep b) : Prop :=
  dirLt d₁ (k₁.keyVal x) (k₁.keyVal y) ∨
  (k₁.keyVal x = k₁.keyVal y ∧ dirLt (d₂ (k₁.keyVal x)) (k₂.keyVal x) (k₂.keyVal y)) ∨
  (k₁.keyVal x = k₁.keyVal y ∧ k₂.keyVal x = k₂.keyVal y ∧
    dirLt (d₃ (k₁.keyVal x) (k₂.keyVal x)) (k₃.keyVal x) (k₃.keyVal y))

/-- Canonical strict hierarchical order (`sign → exponent → mantissa`) with direction inverted
for negative numbers (`main.tex:501-505`): `-1 < +1` on sign; descending `(exp, mant)` for
negative numbers (`signInt = -1`) and ascending `(exp, mant)` for non-negative numbers
(`signInt = 1`). -/
@[expose] def canonicalFloatLt {b : ℕ} (x y : RationalFloatRep b) : Prop :=
  hierLt .sign .exponent .mantissa true (fun s => decide (0 ≤ s)) (fun s _ => decide (0 ≤ s)) x y

/-- Canonical non-strict hierarchical order (`canonicalFloatLt x y ∨ x = y`). -/
@[expose] def canonicalFloatLe {b : ℕ} (x y : RationalFloatRep b) : Prop :=
  canonicalFloatLt x y ∨ x = y

/-- **Counterexample to unnormalized Theorem 3 (`main.tex:534-537`) — paper's own `0.0` vs `0.5`
witness (`main.tex:518`)**: under the unnormalized Theorem 1 representations `0.0 = 1 · 0 · 2^0`
and `0.5 = 1 · 1 · 2^(-1)`, canonical `sign → exponent → mantissa` order strictly places `0.5`
before `0.0` even though `0.5 > 0.0`. -/
theorem theorem_correctness_float_unnormalized_zero_half_counterexample :
    let rZero : RationalFloatRep 2 := ⟨false, 0, 0⟩
    let rHalf : RationalFloatRep 2 := ⟨false, -1, 1⟩
    rZero.IsThm1Rep ∧ rHalf.IsThm1Rep ∧
    rZero.toRat = 0 ∧ rHalf.toRat = 1 / 2 ∧
    canonicalFloatLt rHalf rZero ∧ rZero.toRat < rHalf.toRat := by
  refine ⟨le_refl 0, by norm_num [RationalFloatRep.IsThm1Rep], ?_, ?_, ?_, ?_⟩
  · simp [RationalFloatRep.toRat, RationalFloatRep.signInt]
  · norm_num [RationalFloatRep.toRat, RationalFloatRep.signInt]
  · right; left
    refine ⟨rfl, ?_⟩
    simp [FloatSortKey.keyVal, RationalFloatRep.signInt, dirLt]
  · norm_num [RationalFloatRep.toRat, RationalFloatRep.signInt]

/-- **Counterexample to unnormalized Theorem 3 (`main.tex:534-537`) for arbitrary base `b > 1` on
strictly positive minimal-fraction Theorem 1 representations**: `1 = 1 · 1 · b^0` and
`1 + 1/b = 1 · (b + 1) · b^(-1)` both satisfy `IsThm1Rep` and have positive values, yet canonical
`sign → exponent → mantissa` order strictly places `1 + 1/b` before `1`. -/
theorem theorem_correctness_float_unnormalized_counterexample {b : ℕ} (hb : 1 < b) :
    let rOne : RationalFloatRep b := ⟨false, 0, 1⟩
    let rFrac : RationalFloatRep b := ⟨false, -1, b + 1⟩
    rOne.IsThm1Rep ∧ rFrac.IsThm1Rep ∧
    0 < rOne.toRat ∧ 0 < rFrac.toRat ∧
    canonicalFloatLt rFrac rOne ∧ rOne.toRat < rFrac.toRat := by
  have hb_pos : (0 : ℚ) < (b : ℚ) := by exact_mod_cast (show 0 < b by omega)
  have hb_ne : (b : ℚ) ≠ 0 := ne_of_gt hb_pos
  have hOne : (⟨false, 0, 1⟩ : RationalFloatRep b).toRat = 1 := by
    simp [RationalFloatRep.toRat, RationalFloatRep.signInt]
  have hFrac : (⟨false, -1, b + 1⟩ : RationalFloatRep b).toRat = 1 + 1 / (b : ℚ) := by
    simp only [RationalFloatRep.toRat, RationalFloatRep.signInt, Bool.false_eq_true, ↓reduceIte,
      Int.cast_one, one_mul, Nat.cast_add, Nat.cast_one, zpow_neg_one]
    field_simp [hb_ne]
  refine ⟨le_refl 0, by norm_num [RationalFloatRep.IsThm1Rep], ?_, ?_, ?_, ?_⟩
  · rw [hOne]; norm_num
  · rw [hFrac]; positivity
  · right; left
    refine ⟨rfl, ?_⟩
    simp [FloatSortKey.keyVal, RationalFloatRep.signInt, dirLt]
  · rw [hOne, hFrac]
    have : (0 : ℚ) < 1 / (b : ℚ) := by positivity
    linarith

/-- Normalized fixed-precision base-`b` floating-point representation with precision `d ≥ 1` and
minimum zero exponent `eMin`: either signed zero `(exp = eMin, mant = 0)` or a normalized nonzero
value `(eMin < exp, b^(d - 1) ≤ mant < b^d)`. -/
@[expose] def IsNormalizedRep (b d : ℕ) (eMin : ℤ) (r : RationalFloatRep b) : Prop :=
  (r.exp = eMin ∧ r.mant = 0) ∨ (eMin < r.exp ∧ b ^ (d - 1) ≤ r.mant ∧ r.mant < b ^ d)

/-- Non-vacuity witness for `IsNormalizedRep b d eMin`: for every base `b > 1`, precision
`d ≥ 1`, and `eMin : ℤ`, there exist normalized representations of negative normal numbers,
`-0`, `+0`, and positive normal numbers. -/
theorem isNormalizedRep_nonempty {b d : ℕ} (hb : 1 < b) (hd : 1 ≤ d) (eMin : ℤ) :
    ∃ (rNeg rNegZero rPosZero rPos : RationalFloatRep b),
      IsNormalizedRep b d eMin rNeg ∧
      IsNormalizedRep b d eMin rNegZero ∧
      IsNormalizedRep b d eMin rPosZero ∧
      IsNormalizedRep b d eMin rPos ∧
      rNeg.toRat < 0 ∧ rNegZero.toRat = 0 ∧ rPosZero.toRat = 0 ∧ 0 < rPos.toRat := by
  have hpow_lt : b ^ (d - 1) < b ^ d := Nat.pow_lt_pow_right hb (by omega)
  have hpow_pos : (0 : ℚ) < (b : ℚ) ^ (d - 1) := by
    have : (0 : ℚ) < (b : ℚ) := by exact_mod_cast (show 0 < b by omega)
    positivity
  have hbp_pos : (0 : ℚ) < (b : ℚ) ^ (eMin + 1) := by
    have : (0 : ℚ) < (b : ℚ) := by exact_mod_cast (show 0 < b by omega)
    exact zpow_pos this (eMin + 1)
  refine ⟨⟨true, eMin + 1, b ^ (d - 1)⟩, ⟨true, eMin, 0⟩, ⟨false, eMin, 0⟩,
    ⟨false, eMin + 1, b ^ (d - 1)⟩,
    Or.inr ⟨by dsimp; omega, le_refl _, hpow_lt⟩,
    Or.inl ⟨rfl, rfl⟩,
    Or.inl ⟨rfl, rfl⟩,
    Or.inr ⟨by dsimp; omega, le_refl _, hpow_lt⟩, ?_, ?_, ?_, ?_⟩
  · simp only [RationalFloatRep.toRat, RationalFloatRep.signInt, ↓reduceIte, Int.cast_neg,
      Int.cast_one, neg_mul, one_mul, Nat.cast_pow]
    linarith [mul_pos hpow_pos hbp_pos]
  · simp [RationalFloatRep.toRat, RationalFloatRep.signInt]
  · simp [RationalFloatRep.toRat, RationalFloatRep.signInt]
  · simp only [RationalFloatRep.toRat, RationalFloatRep.signInt, Bool.false_eq_true, ↓reduceIte,
      Int.cast_one, one_mul, Nat.cast_pow]
    exact mul_pos hpow_pos hbp_pos

/-- Key magnitude monotonicity lemma for normalized representations: if `x, y` are normalized
with `x.exp < y.exp`, then `(x.mant : ℚ) * b ^ x.exp < (y.mant : ℚ) * b ^ y.exp`. -/
private theorem normalized_mag_lt_of_exp_lt {b d : ℕ} {eMin : ℤ} (hb : 1 < b) (hd : 1 ≤ d)
    {x y : RationalFloatRep b} (hx : IsNormalizedRep b d eMin x) (hy : IsNormalizedRep b d eMin y)
    (hexp : x.exp < y.exp) :
    (x.mant : ℚ) * (b : ℚ) ^ x.exp < (y.mant : ℚ) * (b : ℚ) ^ y.exp := by
  have hb_pos : (0 : ℚ) < (b : ℚ) := by exact_mod_cast (show 0 < b by omega)
  have hb_ge1 : (1 : ℚ) ≤ (b : ℚ) := by exact_mod_cast (show 1 ≤ b by omega)
  have hy_norm : eMin < y.exp ∧ b ^ (d - 1) ≤ y.mant ∧ y.mant < b ^ d := by
    rcases hy with ⟨hy_e, _⟩ | hy_n
    · rcases hx with ⟨hx_e, _⟩ | ⟨hx_gt, _, _⟩ <;> omega
    · exact hy_n
  have hy_mant_ge : (b : ℚ) ^ (d - 1) ≤ (y.mant : ℚ) := by exact_mod_cast hy_norm.2.1
  have hy_pos : (0 : ℚ) < (y.mant : ℚ) * (b : ℚ) ^ y.exp := by
    have h1 : (0 : ℚ) < (b : ℚ) ^ (d - 1) := by positivity
    have h2 : (0 : ℚ) < (b : ℚ) ^ y.exp := zpow_pos hb_pos y.exp
    exact mul_pos (lt_of_lt_of_le h1 hy_mant_ge) h2
  rcases hx with ⟨_, hx_m0⟩ | ⟨_, _, hx_mlt⟩
  · simp only [hx_m0, Nat.cast_zero, zero_mul]
    exact hy_pos
  · have hx_lt : (x.mant : ℚ) < (b : ℚ) ^ d := by exact_mod_cast hx_mlt
    have hstep1 : (x.mant : ℚ) * (b : ℚ) ^ x.exp < (b : ℚ) ^ d * (b : ℚ) ^ x.exp :=
      mul_lt_mul_of_pos_right hx_lt (zpow_pos hb_pos x.exp)
    have hd_eq : d = (d - 1) + 1 := by omega
    have hstep2 : (b : ℚ) ^ d * (b : ℚ) ^ x.exp = (b : ℚ) ^ (d - 1) * (b : ℚ) ^ (x.exp + 1) := by
      conv_lhs => rw [hd_eq]
      rw [pow_succ, mul_assoc, ← zpow_one_add₀ (ne_of_gt hb_pos), add_comm 1 x.exp]
    have hpow_le : (b : ℚ) ^ (x.exp + 1) ≤ (b : ℚ) ^ y.exp :=
      zpow_le_zpow_right₀ hb_ge1 (by omega)
    have hstep3 : (b : ℚ) ^ (d - 1) * (b : ℚ) ^ (x.exp + 1) ≤ (y.mant : ℚ) * (b : ℚ) ^ y.exp :=
      mul_le_mul hy_mant_ge hpow_le (le_of_lt (zpow_pos hb_pos _))
        (le_of_lt (lt_of_lt_of_le (by positivity) hy_mant_ge))
    linarith

/-- Non-negative magnitude of any `RationalFloatRep b` for `b > 1`. -/
private theorem mag_nonneg {b : ℕ} (hb : 1 < b) (r : RationalFloatRep b) :
    0 ≤ (r.mant : ℚ) * (b : ℚ) ^ r.exp := by
  have hb_pos : (0 : ℚ) < (b : ℚ) := by exact_mod_cast (show 0 < b by omega)
  exact mul_nonneg (Nat.cast_nonneg r.mant) (le_of_lt (zpow_pos hb_pos r.exp))

/-- **Repaired Theorem 3 on normalized base-`b` floating-point representations**: on normalized
representations (`IsNormalizedRep b d eMin` with `b > 1`, `d ≥ 1`), the canonical hierarchical
order `sign → exponent → mantissa` (with inverted direction for negative numbers) implies
numerical `≤` on `ℚ`. -/
theorem canonicalFloatLe_toRat_le {b d : ℕ} {eMin : ℤ} (hb : 1 < b) (hd : 1 ≤ d)
    {x y : RationalFloatRep b} (hx : IsNormalizedRep b d eMin x) (hy : IsNormalizedRep b d eMin y)
    (h : canonicalFloatLe x y) :
    x.toRat ≤ y.toRat := by
  rcases h with hlt | rfl
  · have hb_pos : (0 : ℚ) < (b : ℚ) := by exact_mod_cast (show 0 < b by omega)
    rcases hlt with hsign | ⟨hs, hexp⟩ | ⟨hs, he, hmant⟩
    · -- Case 1: different signs (`x.neg = true`, `y.neg = false`)
      have hxneg : x.neg = true := by
        cases hn : x.neg <;> cases hm : y.neg <;>
          simp [FloatSortKey.keyVal, RationalFloatRep.signInt, dirLt, hn, hm] at hsign
        rfl
      have hypos : y.neg = false := by
        cases hn : x.neg <;> cases hm : y.neg <;>
          simp [FloatSortKey.keyVal, RationalFloatRep.signInt, dirLt, hn, hm] at hsign
        rfl
      have hxle : x.toRat ≤ 0 := by
        simp only [RationalFloatRep.toRat, RationalFloatRep.signInt, hxneg, ↓reduceIte,
          Int.cast_neg, Int.cast_one, neg_mul, one_mul]
        linarith [mag_nonneg hb x]
      have hyge : 0 ≤ y.toRat := by
        simp only [RationalFloatRep.toRat, RationalFloatRep.signInt, hypos, Bool.false_eq_true,
          ↓reduceIte, Int.cast_one, one_mul]
        exact mag_nonneg hb y
      linarith
    · -- Case 2: same sign, strictly ordered exponent
      have hneq : x.neg = y.neg := by
        cases hn : x.neg <;> cases hm : y.neg <;>
          simp [FloatSortKey.keyVal, RationalFloatRep.signInt, hn, hm] at hs ⊢
      cases hxneg : x.neg
      · have hyneg : y.neg = false := by rw [← hneq, hxneg]
        have hexp_lt : x.exp < y.exp := by
          simpa [FloatSortKey.keyVal, RationalFloatRep.signInt, hxneg, dirLt] using hexp
        have hmag := normalized_mag_lt_of_exp_lt hb hd hx hy hexp_lt
        simp only [RationalFloatRep.toRat, RationalFloatRep.signInt, hxneg, hyneg,
          Bool.false_eq_true, ↓reduceIte, Int.cast_one, one_mul]
        exact le_of_lt hmag
      · have hyneg : y.neg = true := by rw [← hneq, hxneg]
        have hexp_lt : y.exp < x.exp := by
          simpa [FloatSortKey.keyVal, RationalFloatRep.signInt, hxneg, dirLt] using hexp
        have hmag := normalized_mag_lt_of_exp_lt hb hd hy hx hexp_lt
        simp only [RationalFloatRep.toRat, RationalFloatRep.signInt, hxneg, hyneg, ↓reduceIte,
          Int.cast_neg, Int.cast_one, neg_mul, one_mul]
        linarith
    · -- Case 3: same sign and exponent, strictly ordered mantissa
      have hneq : x.neg = y.neg := by
        cases hn : x.neg <;> cases hm : y.neg <;>
          simp [FloatSortKey.keyVal, RationalFloatRep.signInt, hn, hm] at hs ⊢
      have heq : x.exp = y.exp := by simpa [FloatSortKey.keyVal] using he
      cases hxneg : x.neg
      · have hyneg : y.neg = false := by rw [← hneq, hxneg]
        have hmlt : x.mant < y.mant := by
          have : (x.mant : ℤ) < (y.mant : ℤ) := by
            simpa [FloatSortKey.keyVal, RationalFloatRep.signInt, hxneg, dirLt] using hmant
          omega
        simp only [RationalFloatRep.toRat, RationalFloatRep.signInt, hxneg, hyneg,
          Bool.false_eq_true, ↓reduceIte, Int.cast_one, one_mul, heq]
        have hq : (x.mant : ℚ) ≤ (y.mant : ℚ) := by exact_mod_cast le_of_lt hmlt
        exact mul_le_mul_of_nonneg_right hq (le_of_lt (zpow_pos hb_pos y.exp))
      · have hyneg : y.neg = true := by rw [← hneq, hxneg]
        have hmlt : y.mant < x.mant := by
          have : (y.mant : ℤ) < (x.mant : ℤ) := by
            simpa [FloatSortKey.keyVal, RationalFloatRep.signInt, hxneg, dirLt] using hmant
          omega
        simp only [RationalFloatRep.toRat, RationalFloatRep.signInt, hxneg, hyneg, ↓reduceIte,
          Int.cast_neg, Int.cast_one, neg_mul, one_mul, heq]
        have hq : (y.mant : ℚ) ≤ (x.mant : ℚ) := by exact_mod_cast le_of_lt hmlt
        have hmul := mul_le_mul_of_nonneg_right hq (le_of_lt (zpow_pos hb_pos y.exp))
        linarith
  · exact le_refl _

/-- Totality of `canonicalFloatLe` on all `RationalFloatRep b`. -/
theorem canonicalFloatLe_total {b : ℕ} (x y : RationalFloatRep b) :
    canonicalFloatLe x y ∨ canonicalFloatLe y x := by
  by_cases hs : x.signInt = y.signInt
  · have hneq : x.neg = y.neg := by
      cases hn : x.neg <;> cases hm : y.neg <;> simp [RationalFloatRep.signInt, hn, hm] at hs ⊢
    by_cases he : x.exp = y.exp
    · by_cases hm : x.mant = y.mant
      · left; right; exact RationalFloatRep.ext hneq he hm
      · cases hxneg : x.neg
        · rcases lt_or_gt_of_ne hm with hlt | hgt
          · left; left; right; right
            refine ⟨hs, he, ?_⟩
            simp [FloatSortKey.keyVal, RationalFloatRep.signInt, hxneg, dirLt, hlt]
          · right; left; right; right
            refine ⟨hs.symm, he.symm, ?_⟩
            have hyneg : y.neg = false := by rw [← hneq, hxneg]
            simp [FloatSortKey.keyVal, RationalFloatRep.signInt, hyneg, dirLt, hgt]
        · rcases lt_or_gt_of_ne hm with hlt | hgt
          · right; left; right; right
            refine ⟨hs.symm, he.symm, ?_⟩
            have hyneg : y.neg = true := by rw [← hneq, hxneg]
            simp [FloatSortKey.keyVal, RationalFloatRep.signInt, hyneg, dirLt, hlt]
          · left; left; right; right
            refine ⟨hs, he, ?_⟩
            simp [FloatSortKey.keyVal, RationalFloatRep.signInt, hxneg, dirLt, hgt]
    · cases hxneg : x.neg
      · rcases lt_or_gt_of_ne he with hlt | hgt
        · left; left; right; left
          refine ⟨hs, ?_⟩
          simp [FloatSortKey.keyVal, RationalFloatRep.signInt, hxneg, dirLt, hlt]
        · right; left; right; left
          refine ⟨hs.symm, ?_⟩
          have hyneg : y.neg = false := by rw [← hneq, hxneg]
          simp [FloatSortKey.keyVal, RationalFloatRep.signInt, hyneg, dirLt, hgt]
      · rcases lt_or_gt_of_ne he with hlt | hgt
        · right; left; right; left
          refine ⟨hs.symm, ?_⟩
          have hyneg : y.neg = true := by rw [← hneq, hxneg]
          simp [FloatSortKey.keyVal, RationalFloatRep.signInt, hyneg, dirLt, hlt]
        · left; left; right; left
          refine ⟨hs, ?_⟩
          simp [FloatSortKey.keyVal, RationalFloatRep.signInt, hxneg, dirLt, hgt]
  · cases hxneg : x.neg <;> cases hyneg : y.neg <;>
      simp [RationalFloatRep.signInt, hxneg, hyneg] at hs
    · right; left; left
      simp [FloatSortKey.keyVal, RationalFloatRep.signInt, hxneg, hyneg, dirLt]
    · left; left; left
      simp [FloatSortKey.keyVal, RationalFloatRep.signInt, hxneg, hyneg, dirLt]

/-- Converse strict monotonicity: if `x.toRat < y.toRat` for normalized representations, then
`canonicalFloatLt x y`. -/
theorem canonicalFloatLt_of_toRat_lt {b d : ℕ} {eMin : ℤ} (hb : 1 < b) (hd : 1 ≤ d)
    {x y : RationalFloatRep b} (hx : IsNormalizedRep b d eMin x) (hy : IsNormalizedRep b d eMin y)
    (hlt : x.toRat < y.toRat) :
    canonicalFloatLt x y := by
  rcases canonicalFloatLe_total x y with (h | rfl) | h
  · exact h
  · exact False.elim (lt_irrefl _ hlt)
  · exact False.elim (not_le_of_gt hlt (canonicalFloatLe_toRat_le hb hd hy hx h))

/-- **Theorem 2** (`theorem:order-necessity`, `main.tex:509-532`): On normalized base-`b`
floating-point representations (for any base `b > 1`, precision `d ≥ 2`, and `eMin : ℤ`),
every permutation `(k₁, k₂, k₃)` of `{sign, exponent, mantissa}` other than
`(sign, exponent, mantissa)` fails to respect numerical order under *every* direction schedule
`(d₁, d₂, d₃)`: there always exist two normalized representations `x, y` such that `hierLt`
places `x` strictly before `y` while `y.toRat < x.toRat`. -/
theorem theorem_order_necessity {b d : ℕ} {eMin : ℤ} (hb : 1 < b) (hd : 2 ≤ d)
    (k₁ k₂ k₃ : FloatSortKey)
    (hperm : k₁ ≠ k₂ ∧ k₁ ≠ k₃ ∧ k₂ ≠ k₃)
    (hnot : ¬ (k₁ = .sign ∧ k₂ = .exponent ∧ k₃ = .mantissa))
    (d₁ : Bool) (d₂ : ℤ → Bool) (d₃ : ℤ → ℤ → Bool) :
    ∃ x y : RationalFloatRep b,
      IsNormalizedRep b d eMin x ∧ IsNormalizedRep b d eMin y ∧
      hierLt k₁ k₂ k₃ d₁ d₂ d₃ x y ∧ y.toRat < x.toRat := by
  have hb_pos : (0 : ℚ) < (b : ℚ) := by exact_mod_cast (show 0 < b by omega)
  have hd1 : 1 ≤ d := by omega
  have hpow_lt : b ^ (d - 1) + 1 < b ^ d := by
    have h1 : b ^ (d - 1) ≥ 2 := by
      have hle : b ^ 1 ≤ b ^ (d - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      rw [Nat.pow_one] at hle
      omega
    have h2 : b ^ d = b ^ (d - 1) * b := by
      conv_lhs => rw [show d = (d - 1) + 1 by omega]
      exact Nat.pow_succ b (d - 1)
    have h3 : b ^ (d - 1) * 2 ≤ b ^ (d - 1) * b := Nat.mul_le_mul_left _ (by omega)
    omega
  have hpow_pos : (0 : ℚ) < (b : ℚ) ^ (d - 1) := by positivity
  -- Helper normalized numbers:
  -- `pSmall`: `+(b^(d-1)) · b^(eMin+1)`
  -- `pSmallHiMant`: `+(b^(d-1)+1) · b^(eMin+1)`
  -- `pLarge`: `+(b^(d-1)) · b^(eMin+2)`
  -- `nSmall`: `-(b^(d-1)) · b^(eMin+1)`
  -- `nSmallHiMant`: `-(b^(d-1)+1) · b^(eMin+1)`
  -- `nLarge`: `-(b^(d-1)) · b^(eMin+2)`
  let pSmall : RationalFloatRep b := ⟨false, eMin + 1, b ^ (d - 1)⟩
  let pSmallHi : RationalFloatRep b := ⟨false, eMin + 1, b ^ (d - 1) + 1⟩
  let pLarge : RationalFloatRep b := ⟨false, eMin + 2, b ^ (d - 1)⟩
  let nSmall : RationalFloatRep b := ⟨true, eMin + 1, b ^ (d - 1)⟩
  let nSmallHi : RationalFloatRep b := ⟨true, eMin + 1, b ^ (d - 1) + 1⟩
  let nLarge : RationalFloatRep b := ⟨true, eMin + 2, b ^ (d - 1)⟩
  have hpSmall : IsNormalizedRep b d eMin pSmall :=
    Or.inr ⟨by dsimp [pSmall]; omega, le_refl _, by dsimp [pSmall]; omega⟩
  have hpSmallHi : IsNormalizedRep b d eMin pSmallHi :=
    Or.inr ⟨by dsimp [pSmallHi]; omega, Nat.le_succ _, hpow_lt⟩
  have hpLarge : IsNormalizedRep b d eMin pLarge :=
    Or.inr ⟨by dsimp [pLarge]; omega, le_refl _, by dsimp [pLarge]; omega⟩
  have hnSmall : IsNormalizedRep b d eMin nSmall :=
    Or.inr ⟨by dsimp [nSmall]; omega, le_refl _, by dsimp [nSmall]; omega⟩
  have hnSmallHi : IsNormalizedRep b d eMin nSmallHi :=
    Or.inr ⟨by dsimp [nSmallHi]; omega, Nat.le_succ _, hpow_lt⟩
  have hnLarge : IsNormalizedRep b d eMin nLarge :=
    Or.inr ⟨by dsimp [nLarge]; omega, le_refl _, by dsimp [nLarge]; omega⟩
  have h_pos_pSmall : 0 < pSmall.toRat := by
    simp only [pSmall, RationalFloatRep.toRat, RationalFloatRep.signInt, Bool.false_eq_true,
      ↓reduceIte, Int.cast_one, one_mul, Nat.cast_pow]
    exact mul_pos hpow_pos (zpow_pos hb_pos _)
  have h_pos_pSmallHi : 0 < pSmallHi.toRat := by
    simp only [pSmallHi, RationalFloatRep.toRat, RationalFloatRep.signInt, Bool.false_eq_true,
      ↓reduceIte, Int.cast_one, one_mul]
    exact mul_pos (by exact_mod_cast (show 0 < b ^ (d - 1) + 1 by omega)) (zpow_pos hb_pos _)
  have h_pos_pLarge : 0 < pLarge.toRat := by
    simp only [pLarge, RationalFloatRep.toRat, RationalFloatRep.signInt, Bool.false_eq_true,
      ↓reduceIte, Int.cast_one, one_mul, Nat.cast_pow]
    exact mul_pos hpow_pos (zpow_pos hb_pos _)
  have h_neg_nSmall : nSmall.toRat < 0 := by
    simp only [nSmall, RationalFloatRep.toRat, RationalFloatRep.signInt, ↓reduceIte, Int.cast_neg,
      Int.cast_one, neg_mul, one_mul, Nat.cast_pow]
    linarith [mul_pos hpow_pos (zpow_pos hb_pos (eMin + 1))]
  have h_neg_nSmallHi : nSmallHi.toRat < 0 := by
    simp only [nSmallHi, RationalFloatRep.toRat, RationalFloatRep.signInt, ↓reduceIte,
      Int.cast_neg, Int.cast_one, neg_mul, one_mul]
    have hm_pos : (0 : ℚ) < ((b ^ (d - 1) + 1 : ℕ) : ℚ) := by
      exact_mod_cast (show 0 < b ^ (d - 1) + 1 by omega)
    have hpos := mul_pos hm_pos (zpow_pos hb_pos (eMin + 1))
    linarith
  have h_neg_nLarge : nLarge.toRat < 0 := by
    simp only [nLarge, RationalFloatRep.toRat, RationalFloatRep.signInt, ↓reduceIte, Int.cast_neg,
      Int.cast_one, neg_mul, one_mul, Nat.cast_pow]
    linarith [mul_pos hpow_pos (zpow_pos hb_pos (eMin + 2))]
  cases k₁ with
  | exponent =>
    -- Case 1a: Exponent is the primary key.
    cases d₁
    · -- Descending primary exponent puts `pLarge` (exp eMin+2) before `nSmall` (exp eMin+1).
      refine ⟨pLarge, nSmall, hpLarge, hnSmall, ?_, by linarith⟩
      left
      simp [FloatSortKey.keyVal, pLarge, nSmall, dirLt]
    · -- Ascending primary exponent puts `pSmall` (exp eMin+1) before `nLarge` (exp eMin+2).
      refine ⟨pSmall, nLarge, hpSmall, hnLarge, ?_, by linarith⟩
      left
      simp [FloatSortKey.keyVal, pSmall, nLarge, dirLt]
  | mantissa =>
    -- Case 1b: Mantissa is the primary key.
    cases d₁
    · -- Descending primary mantissa puts `pSmallHi` before `nSmall`.
      refine ⟨pSmallHi, nSmall, hpSmallHi, hnSmall, ?_, by linarith⟩
      left
      simp [FloatSortKey.keyVal, pSmallHi, nSmall, dirLt]
    · -- Ascending primary mantissa puts `pSmall` before `nSmallHi`.
      refine ⟨pSmall, nSmallHi, hpSmall, hnSmallHi, ?_, by linarith⟩
      left
      simp [FloatSortKey.keyVal, pSmall, nSmallHi, dirLt]
  | sign =>
    -- Case 2: Sign is primary, so `k₂` must be `mantissa` and `k₃` must be `exponent`.
    have hk2 : k₂ = .mantissa := by
      cases k₂ with
      | sign => exact False.elim (hperm.1 rfl)
      | exponent =>
        cases k₃ with
        | sign => exact False.elim (hperm.2.1 rfl)
        | exponent => exact False.elim (hperm.2.2 rfl)
        | mantissa => exact False.elim (hnot ⟨rfl, rfl, rfl⟩)
      | mantissa => rfl
    subst hk2
    cases hdir : d₂ 1
    · -- Descending mantissa on positives puts `pSmallHi` before `pSmall`, yet `pSmall < pSmallHi`?
      -- Wait: `pSmall < pSmallHi`, so `pSmallHi` before `pSmall` ALREADY violates ascending order!
      have hlt_small : pSmall.toRat < pSmallHi.toRat := by
        simp only [pSmall, pSmallHi, RationalFloatRep.toRat, RationalFloatRep.signInt,
          Bool.false_eq_true, ↓reduceIte, Int.cast_one, one_mul]
        have hm : ((b ^ (d - 1) : ℕ) : ℚ) < ((b ^ (d - 1) + 1 : ℕ) : ℚ) := by
          exact_mod_cast Nat.lt_succ_self (b ^ (d - 1))
        exact mul_lt_mul_of_pos_right hm (zpow_pos hb_pos _)
      refine ⟨pSmallHi, pSmall, hpSmallHi, hpSmall, ?_, hlt_small⟩
      right; left
      refine ⟨rfl, ?_⟩
      simp [FloatSortKey.keyVal, RationalFloatRep.signInt, pSmallHi, pSmall, dirLt, hdir]
    · -- Ascending mantissa on positives puts `pLarge` (mant b^(d-1)) before `pSmallHi`
      -- (mant b^(d-1)+1), yet `pSmallHi < pLarge`!
      have hlt_large : pSmallHi.toRat < pLarge.toRat := by
        have hmag := normalized_mag_lt_of_exp_lt hb hd1 hpSmallHi hpLarge
          (by dsimp [pSmallHi, pLarge]; omega)
        simpa [pSmallHi, pLarge, RationalFloatRep.toRat, RationalFloatRep.signInt] using hmag
      refine ⟨pLarge, pSmallHi, hpLarge, hpSmallHi, ?_, hlt_large⟩
      right; left
      refine ⟨rfl, ?_⟩
      simp [FloatSortKey.keyVal, RationalFloatRep.signInt, pLarge, pSmallHi, dirLt, hdir]

/-- Verification of the paper's specific Case 1 & Case 2 counterexample witnesses in the proof of
Theorem 2 (`main.tex:518-530`):
- Case 1 (`[-2.0, 0.0, 0.5]`): ascending mantissa puts `0.0` before `-2.0`; ascending exponent puts
  `0.5` before `-2.0`.
- Case 2 (`[0.75, 2.0]`): ascending mantissa after sign puts `2.0` before `0.75`. -/
theorem theorem_order_necessity_paper_witnesses :
    let x : RationalFloatRep 2 := ⟨true, 0, 2⟩
    let y : RationalFloatRep 2 := ⟨false, 0, 0⟩
    let z : RationalFloatRep 2 := ⟨false, -1, 1⟩
    let u : RationalFloatRep 2 := ⟨false, -2, 3⟩
    let v : RationalFloatRep 2 := ⟨false, 0, 2⟩
    x.toRat = -2 ∧ y.toRat = 0 ∧ z.toRat = 1 / 2 ∧ u.toRat = 3 / 4 ∧ v.toRat = 2 ∧
    (∀ k₂ k₃ d₂ d₃, hierLt .mantissa k₂ k₃ true d₂ d₃ y x ∧ x.toRat < y.toRat) ∧
    (∀ k₂ k₃ d₂ d₃, hierLt .exponent k₂ k₃ true d₂ d₃ z x ∧ x.toRat < z.toRat) ∧
    (∀ d₁ d₃, hierLt .sign .mantissa .exponent d₁ (fun _ => true) d₃ v u ∧ u.toRat < v.toRat) := by
  refine ⟨by norm_num [RationalFloatRep.toRat, RationalFloatRep.signInt],
    by norm_num [RationalFloatRep.toRat, RationalFloatRep.signInt],
    by norm_num [RationalFloatRep.toRat, RationalFloatRep.signInt],
    by norm_num [RationalFloatRep.toRat, RationalFloatRep.signInt],
    by norm_num [RationalFloatRep.toRat, RationalFloatRep.signInt], ?_, ?_, ?_⟩
  · intro k₂ k₃ d₂ d₃
    refine ⟨Or.inl (by simp [FloatSortKey.keyVal, dirLt]), ?_⟩
    norm_num [RationalFloatRep.toRat, RationalFloatRep.signInt]
  · intro k₂ k₃ d₂ d₃
    refine ⟨Or.inl (by simp [FloatSortKey.keyVal, dirLt]), ?_⟩
    norm_num [RationalFloatRep.toRat, RationalFloatRep.signInt]
  · intro d₁ d₃
    refine ⟨Or.inr (Or.inl ⟨rfl, by simp [FloatSortKey.keyVal, dirLt]⟩), ?_⟩
    norm_num [RationalFloatRep.toRat, RationalFloatRep.signInt]

end Papers.arxiv_2603_08929
