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

public import Mathlib.Data.Int.Interval
public import Papers.arxiv_2602_19452.DekkerFormat

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rounding Modes, Integer-Mantissa Reduction, and Exact Addition in Dekker's System

This module formalizes floating-point rounding modes, symmetry and monotonicity properties,
floor-ceiling bracketing, reduction of floating-point rounding to nearest-integer mantissa rounding,
and exact-addition criteria in Dekker's floating-point format from Longfei Gao and Frimpong Baidoo,
*"Dekker's floating point number system and compensated summation algorithms"*
(`arXiv:2602.19452v1`), under standard Lean axioms.

## Main declarations

- `IsFaithfulRound`, `IsOptimalRound`, `IsOptimalRound.isFaithfulRound`, `flAddOp`, `flSubOp`,
  `isFaithfulRound_dekkerSet_iff_protoIEEESet`, `isOptimalRound_dekkerSet_iff_protoIEEESet`.
- `IsNearestIntRound`, `IsSymmetricIntRound`, `isNearestIntRound_roundEven`,
  `isSymmetricIntRound_roundEven`, `roundAwayZero`, `isNearestIntRound_roundAwayZero`,
  `isSymmetricIntRound_roundAwayZero`.
- `DekkerFormat.minBinExp`, `DekkerFormat.roundWith`, `DekkerFormat.rn`,
  `IsConsistentOptimalRound`, `isOptimalRound_roundWith`, `isConsistentOptimalRound_roundWith`.
- `optimalRound_neg_of_tie_symm`, `DekkerFormat.roundWith_neg`, `DekkerFormat.rn_neg`,
  `roundUpTie`, `roundWith_roundUpTie_not_neg_symm`, `IsOptimalRound.mono`,
  `abs_optimalRound_le_of_abs_le`, `exists_not_abs_optimalRound_le_of_abs_le`.
- `DekkerFormat.dekkerSet_le_floor_or_ceil_le`, `closest_floor_or_ceil_pos`,
  `closest_neg_floor_or_ceil_neg`, `optimalRound_mem_floor_or_ceil_pos`,
  `optimalRound_mem_neg_floor_or_ceil_neg`, `abs_mant_sub_div_le_int`,
  `abs_mant_sub_div_le_half`, `mant_eq_intRound_of_no_overflow`, `mant_eq_intRound_roundWith`,
  `mant_eq_roundEven_rn`.
- `IsFaithfulRound.exists_repr_exp_le_add_one`, `exists_repr_exp_le_add_one`,
  `flSub_exact_left_of_flAdd_exact`, `flSub_exact_right_of_flAdd_exact`,
  `flAdd_exact_of_exp_le_min`, `flAdd_exact_of_exp_emin`, `flAdd_exact_of_isSubnormal`.

## Source correspondence

- `arXiv:2602.19452v1`, Section 2.2:
  - Definition 2.4, Definition 2.5, overflow clipping: `IsFaithfulRound`,
    `IsFaithfulRound.eq_self`, `IsFaithfulRound.eq_maxVal_of_le`,
    `IsFaithfulRound.eq_neg_maxVal_of_le`, `IsOptimalRound`, `IsOptimalRound.isFaithfulRound`.
  - `\label{rmk:tie-breaking-ambiguity}` (Remark 4): `IsNearestIntRound`, `IsSymmetricIntRound`,
    `roundAwayZero`, `DekkerFormat.minBinExp`, `DekkerFormat.roundWith`, `DekkerFormat.rn`,
    `IsConsistentOptimalRound`.
  - `\label{Rule:AsIf}` (Rule 2.6): `flAddOp`, `flSubOp`,
    `isFaithfulRound_dekkerSet_iff_protoIEEESet`, `isOptimalRound_dekkerSet_iff_protoIEEESet`.
- `arXiv:2602.19452v1`, Section 2.3:
  - `\label{lemma:Symmetry}` (Lemma 2.7): `optimalRound_neg_of_tie_symm`,
    `DekkerFormat.roundWith_neg`, `DekkerFormat.rn_neg`, `roundUpTie`,
    `roundWith_roundUpTie_not_neg_symm`.
  - `\label{lemma:Monotonicity}` (Lemma 2.8): `IsOptimalRound.mono`,
    `abs_optimalRound_le_of_abs_le`, `exists_not_abs_optimalRound_le_of_abs_le`.
  - `\label{lemma:floor&ceiling_are_the_closest_for_normal_numbers}` (Lemma 2.9) and
    Corollary 2.10: `DekkerFormat.dekkerSet_le_floor_or_ceil_le`, `closest_floor_or_ceil_pos`,
    `closest_neg_floor_or_ceil_neg`, `optimalRound_mem_floor_or_ceil_pos`,
    `optimalRound_mem_neg_floor_or_ceil_neg`.
  - `\label{lemma:relationBetweenFloatingPointRoundingAndMantissaIntegerRounding}` (Lemma 2.11),
    `\label{eqn:m(z)=round(zeta)}`: `abs_mant_sub_div_le_int`, `abs_mant_sub_div_le_half`,
    `mant_eq_intRound_of_no_overflow`, `mant_eq_intRound_roundWith`, `mant_eq_roundEven_rn`.
- `arXiv:2602.19452v1`, Section 2.4:
  - `\label{lemma:e(z)BoundFromAbove}` (Lemma 2.12): `exists_repr_exp_le_add_one`.
  - `\label{lemma:z=x+yLeadsToExactSubtraction}` (Lemma 2.13):
    `flSub_exact_left_of_flAdd_exact`, `flSub_exact_right_of_flAdd_exact`.
  - `\label{lemma:FergusonCounterpart}` (Lemma 2.14): `flAdd_exact_of_exp_le_min`.
  - `\label{lemma:additionIsExactWhenEmin}` (Lemma 2.15): `flAdd_exact_of_exp_emin`,
    `flAdd_exact_of_isSubnormal`.

## Formalization notes

- Lemma 2.8 states magnitude monotonicity
  `|x| ≤ |y| → |fl x| ≤ |fl y|` for optimal rounding onto `F.dekkerSet`. Because optimal
  rounding without symmetric tie-breaking need not commute with negation
  (`roundWith_roundUpTie_not_neg_symm`), magnitude monotonicity requires symmetric tie-breaking
  (established in `abs_optimalRound_le_of_abs_le`, with the directed tie-breaking boundary
  witnessed by `exists_not_abs_optimalRound_le_of_abs_le`).
-/

public section

namespace Papers.arxiv_2602_19452

/-! ### Faithful and optimal rounding and the as-if arithmetic rule -/

/-- Faithful rounding onto a floating-point number set `S`: for each real `x`, `fl x` is either
the greatest element of `S` at most `x` or the least element of `S` at least `x`. -/
def IsFaithfulRound (S : Set ℝ) (fl : ℝ → ℝ) : Prop :=
  ∀ x : ℝ, IsGreatest {a ∈ S | a ≤ x} (fl x) ∨ IsLeast {a ∈ S | x ≤ a} (fl x)

theorem isFaithfulRound_def (S : Set ℝ) (fl : ℝ → ℝ) :
    IsFaithfulRound S fl =
      (∀ x : ℝ, IsGreatest {a ∈ S | a ≤ x} (fl x) ∨ IsLeast {a ∈ S | x ≤ a} (fl x)) := by rfl

@[simp, grind =] theorem isFaithfulRound_iff (S : Set ℝ) (fl : ℝ → ℝ) :
    IsFaithfulRound S fl ↔
      ∀ x : ℝ, IsGreatest {a ∈ S | a ≤ x} (fl x) ∨ IsLeast {a ∈ S | x ≤ a} (fl x) := by rfl

/-- Every output of a faithful rounding operator on `S` belongs to `S`. -/
theorem IsFaithfulRound.mem {S : Set ℝ} {fl : ℝ → ℝ} (h : IsFaithfulRound S fl) (x : ℝ) :
    fl x ∈ S := by rcases h x with ⟨⟨hm, _⟩, _⟩ | ⟨⟨hm, _⟩, _⟩ <;> exact hm

/-- Faithful rounding fixes every element already belonging to `S`. -/
theorem IsFaithfulRound.eq_self {S : Set ℝ} {fl : ℝ → ℝ} (h : IsFaithfulRound S fl) {x : ℝ}
    (hx : x ∈ S) : fl x = x := by
  rcases h x with ⟨⟨_, hle⟩, hmax⟩ | ⟨⟨_, hge⟩, hmin⟩
  · exact le_antisymm hle (hmax ⟨hx, le_rfl⟩)
  · exact le_antisymm (hmin ⟨hx, le_rfl⟩) hge

/-- Faithful rounding is idempotent. -/
theorem IsFaithfulRound.idem {S : Set ℝ} {fl : ℝ → ℝ} (h : IsFaithfulRound S fl) (x : ℝ) :
    fl (fl x) = fl x := h.eq_self (h.mem x)

/-- Upper bracketing by elements of `S`: if `b ∈ S` and `x ≤ b`, then `fl x ≤ b`. -/
theorem IsFaithfulRound.le_of_mem {S : Set ℝ} {fl : ℝ → ℝ} (h : IsFaithfulRound S fl) {x b : ℝ}
    (hb : b ∈ S) (hxb : x ≤ b) : fl x ≤ b := by
  rcases h x with ⟨⟨_, hle⟩, _⟩ | ⟨_, hmin⟩
  · exact le_trans hle hxb
  · exact hmin ⟨hb, hxb⟩

/-- Lower bracketing by elements of `S`: if `a ∈ S` and `a ≤ x`, then `a ≤ fl x`. -/
theorem IsFaithfulRound.ge_of_mem {S : Set ℝ} {fl : ℝ → ℝ} (h : IsFaithfulRound S fl) {a x : ℝ}
    (ha : a ∈ S) (hax : a ≤ x) : a ≤ fl x := by
  rcases h x with ⟨_, hmax⟩ | ⟨⟨_, hge⟩, _⟩
  · exact hmax ⟨ha, hax⟩
  · exact le_trans hax hge

/-- Positive overflow clipping in `F.dekkerSet`: any `x ≥ F.maxVal` rounds to `F.maxVal`. -/
theorem IsFaithfulRound.eq_maxVal_of_le {F : DekkerFormat} {fl : ℝ → ℝ}
    (h : IsFaithfulRound F.dekkerSet fl) {x : ℝ} (hx : F.maxVal ≤ x) : fl x = F.maxVal :=
  le_antisymm (abs_le.mp (F.abs_le_maxVal_of_mem_dekkerSet (h.mem x))).2
    (h.ge_of_mem F.maxVal_mem_dekkerSet hx)

/-- Negative overflow clipping in `F.dekkerSet`: any `x ≤ -F.maxVal` rounds to `-F.maxVal`. -/
theorem IsFaithfulRound.eq_neg_maxVal_of_le {F : DekkerFormat} {fl : ℝ → ℝ}
    (h : IsFaithfulRound F.dekkerSet fl) {x : ℝ} (hx : x ≤ -F.maxVal) : fl x = -F.maxVal :=
  le_antisymm (h.le_of_mem F.neg_maxVal_mem_dekkerSet hx)
    (abs_le.mp (F.abs_le_maxVal_of_mem_dekkerSet (h.mem x))).1

/-- Optimal (nearest) rounding onto a floating-point number set `S`: for each real `x`, `fl x ∈ S`
minimizes `|a - x|` over all `a ∈ S`. -/
def IsOptimalRound (S : Set ℝ) (fl : ℝ → ℝ) : Prop :=
  ∀ x : ℝ, fl x ∈ S ∧ ∀ a ∈ S, |fl x - x| ≤ |a - x|

theorem isOptimalRound_def (S : Set ℝ) (fl : ℝ → ℝ) :
    IsOptimalRound S fl = (∀ x : ℝ, fl x ∈ S ∧ ∀ a ∈ S, |fl x - x| ≤ |a - x|) := by rfl

@[simp, grind =] theorem isOptimalRound_iff (S : Set ℝ) (fl : ℝ → ℝ) :
    IsOptimalRound S fl ↔ ∀ x : ℝ, fl x ∈ S ∧ ∀ a ∈ S, |fl x - x| ≤ |a - x| := by rfl

/-- Every output of an optimal rounding operator on `S` belongs to `S`. -/
theorem IsOptimalRound.mem {S : Set ℝ} {fl : ℝ → ℝ} (h : IsOptimalRound S fl) (x : ℝ) :
    fl x ∈ S := (h x).1

/-- Nearest-element inequality `|fl x - x| ≤ |a - x|` for every `a ∈ S`. -/
theorem IsOptimalRound.abs_sub_le {S : Set ℝ} {fl : ℝ → ℝ} (h : IsOptimalRound S fl) (x : ℝ)
    {a : ℝ} (ha : a ∈ S) : |fl x - x| ≤ |a - x| := (h x).2 a ha

/-- Every optimal rounding operator is faithful. -/
theorem IsOptimalRound.isFaithfulRound {S : Set ℝ} {fl : ℝ → ℝ} (h : IsOptimalRound S fl) :
    IsFaithfulRound S fl := by
  intro x
  rcases le_total (fl x) x with hle | hge
  · refine Or.inl ⟨⟨h.mem x, hle⟩, fun a ⟨ha, hax⟩ ↦ ?_⟩
    have hdist := h.abs_sub_le x ha
    rw [abs_of_nonpos (sub_nonpos.mpr hle), abs_of_nonpos (sub_nonpos.mpr hax)] at hdist; linarith
  · refine Or.inr ⟨⟨h.mem x, hge⟩, fun a ⟨ha, hxa⟩ ↦ ?_⟩
    have hdist := h.abs_sub_le x ha
    rw [abs_of_nonneg (sub_nonneg.mpr hge), abs_of_nonneg (sub_nonneg.mpr hxa)] at hdist; linarith

/-- Optimal rounding fixes every element of `S`. -/
theorem IsOptimalRound.eq_self {S : Set ℝ} {fl : ℝ → ℝ} (h : IsOptimalRound S fl) {x : ℝ}
    (hx : x ∈ S) : fl x = x := h.isFaithfulRound.eq_self hx

/-- Optimal rounding is idempotent. -/
theorem IsOptimalRound.idem {S : Set ℝ} {fl : ℝ → ℝ} (h : IsOptimalRound S fl) (x : ℝ) :
    fl (fl x) = fl x := h.isFaithfulRound.idem x

/-- Positive overflow clipping in `F.dekkerSet` under optimal rounding. -/
theorem IsOptimalRound.eq_maxVal_of_le {F : DekkerFormat} {fl : ℝ → ℝ}
    (h : IsOptimalRound F.dekkerSet fl) {x : ℝ} (hx : F.maxVal ≤ x) : fl x = F.maxVal :=
  h.isFaithfulRound.eq_maxVal_of_le hx

/-- Negative overflow clipping in `F.dekkerSet` under optimal rounding. -/
theorem IsOptimalRound.eq_neg_maxVal_of_le {F : DekkerFormat} {fl : ℝ → ℝ}
    (h : IsOptimalRound F.dekkerSet fl) {x : ℝ} (hx : x ≤ -F.maxVal) : fl x = -F.maxVal :=
  h.isFaithfulRound.eq_neg_maxVal_of_le hx

/-- If `c ∈ S` is strictly closer to `x` than every other element of `S`, then `fl x = c`. -/
theorem IsOptimalRound.eq_of_strict_closest {S : Set ℝ} {fl : ℝ → ℝ} (h : IsOptimalRound S fl)
    {x c : ℝ} (hc : c ∈ S) (hstrict : ∀ a ∈ S, a ≠ c → |c - x| < |a - x|) : fl x = c := by
  by_contra hne
  exact lt_irrefl _ (lt_of_lt_of_le (hstrict (fl x) (h.mem x) hne) (h.abs_sub_le x hc))

/-- Floating-point addition `fl (x + y)` formed by rounding the exact real sum. -/
def flAddOp (fl : ℝ → ℝ) (x y : ℝ) : ℝ := fl (x + y)
@[simp, grind =] theorem flAddOp_def (fl : ℝ → ℝ) (x y : ℝ) : flAddOp fl x y = fl (x + y) := by rfl

/-- Floating-point subtraction `fl (x - y)` formed by rounding the exact real difference. -/
def flSubOp (fl : ℝ → ℝ) (x y : ℝ) : ℝ := fl (x - y)
@[simp, grind =] theorem flSubOp_def (fl : ℝ → ℝ) (x y : ℝ) : flSubOp fl x y = fl (x - y) := by rfl

/-- Equivalence of faithful rounding on `F.dekkerSet` and on `F.protoIEEESet`. -/
theorem isFaithfulRound_dekkerSet_iff_protoIEEESet (F : DekkerFormat) (fl : ℝ → ℝ) :
    IsFaithfulRound F.dekkerSet fl ↔ IsFaithfulRound F.protoIEEESet fl := by
  rw [F.dekkerSet_eq_protoIEEESet]

/-- Equivalence of optimal rounding on `F.dekkerSet` and on `F.protoIEEESet`. -/
theorem isOptimalRound_dekkerSet_iff_protoIEEESet (F : DekkerFormat) (fl : ℝ → ℝ) :
    IsOptimalRound F.dekkerSet fl ↔ IsOptimalRound F.protoIEEESet fl := by
  rw [F.dekkerSet_eq_protoIEEESet]

/-! ### Nearest-integer rounding, minimal exponent bins, and `roundWith` -/

/-- Nearest-integer rounding predicate: `intRound ζ` minimizes `|(k : ℝ) - ζ|` over `k : ℤ`. -/
def IsNearestIntRound (intRound : ℝ → ℤ) : Prop :=
  ∀ (ζ : ℝ) (k : ℤ), |(intRound ζ : ℝ) - ζ| ≤ |(k : ℝ) - ζ|

theorem isNearestIntRound_def (intRound : ℝ → ℤ) :
    IsNearestIntRound intRound =
      (∀ (ζ : ℝ) (k : ℤ), |(intRound ζ : ℝ) - ζ| ≤ |(k : ℝ) - ζ|) := by rfl

@[simp, grind =] theorem isNearestIntRound_iff (intRound : ℝ → ℤ) :
    IsNearestIntRound intRound ↔
      ∀ (ζ : ℝ) (k : ℤ), |(intRound ζ : ℝ) - ζ| ≤ |(k : ℝ) - ζ| := by rfl

/-- Oddness predicate `intRound (-ζ) = -intRound ζ` for integer rounding functions. -/
def IsSymmetricIntRound (intRound : ℝ → ℤ) : Prop := ∀ ζ : ℝ, intRound (-ζ) = -intRound ζ

theorem isSymmetricIntRound_def (intRound : ℝ → ℤ) :
    IsSymmetricIntRound intRound = (∀ ζ : ℝ, intRound (-ζ) = -intRound ζ) := by rfl

@[simp, grind =] theorem isSymmetricIntRound_iff (intRound : ℝ → ℤ) :
    IsSymmetricIntRound intRound ↔ ∀ ζ : ℝ, intRound (-ζ) = -intRound ζ := by rfl

/-- Nearest-integer rounding fixes every integer input. -/
theorem IsNearestIntRound.intCast {intRound : ℝ → ℤ} (h : IsNearestIntRound intRound) (k : ℤ) :
    intRound (k : ℝ) = k := by
  have hk := h (k : ℝ) k; rw [sub_self, abs_zero] at hk
  exact_mod_cast sub_eq_zero.mp (abs_nonpos_iff.mp hk)

/-- Half-unit error bound `|(intRound ζ : ℝ) - ζ| ≤ 1 / 2` for nearest-integer rounding. -/
theorem IsNearestIntRound.abs_sub_le_half {intRound : ℝ → ℤ} (h : IsNearestIntRound intRound)
    (ζ : ℝ) : |(intRound ζ : ℝ) - ζ| ≤ 1 / 2 := by
  have hfl : (⌊ζ⌋ : ℝ) ≤ ζ := Int.floor_le ζ
  have hlt : ζ < (⌊ζ⌋ : ℝ) + 1 := Int.lt_floor_add_one ζ
  by_cases hmid : ζ ≤ (⌊ζ⌋ : ℝ) + 1 / 2
  · refine le_trans (h ζ ⌊ζ⌋) ?_; rw [abs_of_nonpos (by linarith)]; linarith
  · refine le_trans (h ζ (⌊ζ⌋ + 1)) ?_; push_cast; rw [abs_of_nonneg (by linarith)]; linarith

/-- Equivalence between `IsNearestIntRound` and `∀ ζ, |(intRound ζ : ℝ) - ζ| ≤ 1 / 2`. -/
theorem isNearestIntRound_iff_abs_sub_le_half (intRound : ℝ → ℤ) :
    IsNearestIntRound intRound ↔ ∀ ζ : ℝ, |(intRound ζ : ℝ) - ζ| ≤ 1 / 2 := by
  refine ⟨IsNearestIntRound.abs_sub_le_half, fun h ζ k ↦ ?_⟩
  by_cases hk : k = intRound ζ
  · subst hk; exact le_rfl
  · have h1 : (1 : ℝ) ≤ |(k : ℝ) - (intRound ζ : ℝ)| := by
      simpa [Int.cast_abs] using
        (show ((1 : ℤ) : ℝ) ≤ (|k - intRound ζ| : ℝ) by
          exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hk))
    have htri : |(k : ℝ) - (intRound ζ : ℝ)| ≤ |(k : ℝ) - ζ| + |(intRound ζ : ℝ) - ζ| := by
      simpa [sub_eq_add_neg, add_assoc] using abs_sub ((k : ℝ) - ζ) ((intRound ζ : ℝ) - ζ)
    linarith [h ζ]

/-- If `|(m : ℝ) - ζ| < 1 / 2`, then any nearest-integer rounding maps `ζ` to `m`. -/
theorem IsNearestIntRound.eq_of_abs_sub_lt_half {intRound : ℝ → ℤ} (h : IsNearestIntRound intRound)
    {ζ : ℝ} {m : ℤ} (hm : |(m : ℝ) - ζ| < 1 / 2) : intRound ζ = m := by
  by_contra hne
  have h1 : (1 : ℝ) ≤ |(intRound ζ : ℝ) - (m : ℝ)| := by
    simpa [Int.cast_abs] using
      (show ((1 : ℤ) : ℝ) ≤ (|intRound ζ - m| : ℝ) by
        exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hne))
  have htri : |(intRound ζ : ℝ) - (m : ℝ)| ≤ |(intRound ζ : ℝ) - ζ| + |(m : ℝ) - ζ| := by
    simpa [sub_eq_add_neg, add_assoc] using abs_sub ((intRound ζ : ℝ) - ζ) ((m : ℝ) - ζ)
  linarith [h ζ m]

/-- Lower floor bound `⌊ζ⌋ ≤ intRound ζ` for nearest-integer rounding. -/
theorem IsNearestIntRound.floor_le {intRound : ℝ → ℤ} (h : IsNearestIntRound intRound) (ζ : ℝ) :
    ⌊ζ⌋ ≤ intRound ζ := by
  by_contra hlt; push Not at hlt
  have hle : (intRound ζ : ℝ) ≤ (⌊ζ⌋ : ℝ) - 1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
  linarith [(abs_le.mp (h.abs_sub_le_half ζ)).1, Int.floor_le ζ]

/-- Upper ceiling bound `intRound ζ ≤ ⌈ζ⌉` for nearest-integer rounding. -/
theorem IsNearestIntRound.le_ceil {intRound : ℝ → ℤ} (h : IsNearestIntRound intRound) (ζ : ℝ) :
    intRound ζ ≤ ⌈ζ⌉ := by
  by_contra hlt; push Not at hlt
  have hge : (⌈ζ⌉ : ℝ) + 1 ≤ (intRound ζ : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
  linarith [(abs_le.mp (h.abs_sub_le_half ζ)).2, Int.le_ceil ζ]

/-- Every nearest-integer rounding function is monotone. -/
theorem IsNearestIntRound.mono {intRound : ℝ → ℤ} (h : IsNearestIntRound intRound) :
    Monotone intRound := by
  intro x y hxy
  rcases hxy.eq_or_lt with rfl | hlt
  · exact le_rfl
  · by_contra hgt; push Not at hgt
    have hgt_real : (intRound y : ℝ) < (intRound x : ℝ) := by exact_mod_cast hgt
    have h1 : ((intRound x : ℝ) - x) ^ 2 ≤ ((intRound y : ℝ) - x) ^ 2 := sq_le_sq.mpr (h x _)
    have h2 : ((intRound y : ℝ) - y) ^ 2 ≤ ((intRound x : ℝ) - y) ^ 2 := sq_le_sq.mpr (h y _)
    exact not_lt_of_ge (by linarith : (y - x) * ((intRound x : ℝ) - (intRound y : ℝ)) ≤ 0)
      (mul_pos (sub_pos.mpr hlt) (sub_pos.mpr hgt_real))

private lemma abs_intRound_le_of_abs_le {intRound : ℝ → ℤ} (h : IsNearestIntRound intRound)
    {ζ : ℝ} {B : ℤ} (hζ : |ζ| ≤ (B : ℝ)) : |intRound ζ| ≤ B := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp hζ
  have hlo' : ((-B : ℤ) : ℝ) ≤ ζ := by rw [Int.cast_neg]; exact hlo
  exact abs_le.mpr ⟨h.intCast (-B) ▸ h.mono hlo', h.intCast B ▸ h.mono hhi⟩

/-- Round-to-nearest ties-to-even (`FloatingPoint.roundEven`) satisfies `IsNearestIntRound`. -/
theorem isNearestIntRound_roundEven : IsNearestIntRound FloatingPoint.roundEven := by
  rw [isNearestIntRound_iff]; intro ζ k
  rw [abs_sub_comm, abs_sub_comm (k : ℝ) ζ]; exact FloatingPoint.roundEven_nearest ζ k

/-- Round-to-nearest ties-to-even (`FloatingPoint.roundEven`) is odd. -/
theorem isSymmetricIntRound_roundEven : IsSymmetricIntRound FloatingPoint.roundEven :=
  FloatingPoint.roundEven_neg

/-- Nearest-integer rounding breaking exact half-integer ties away from zero. -/
noncomputable def roundAwayZero (ζ : ℝ) : ℤ :=
  if 0 ≤ ζ then ⌊ζ + 1 / 2⌋ else -⌊-ζ + 1 / 2⌋

theorem roundAwayZero_def (ζ : ℝ) :
    roundAwayZero ζ = if 0 ≤ ζ then ⌊ζ + 1 / 2⌋ else -⌊-ζ + 1 / 2⌋ := by rfl

/-- `roundAwayZero` satisfies `IsNearestIntRound`. -/
theorem isNearestIntRound_roundAwayZero : IsNearestIntRound roundAwayZero := by
  rw [isNearestIntRound_iff_abs_sub_le_half]; intro ζ; rw [roundAwayZero_def]; split_ifs with h0
  · rw [abs_le]
    exact ⟨by linarith [Int.lt_floor_add_one (ζ + 1 / 2)], by linarith [Int.floor_le (ζ + 1 / 2)]⟩
  · push_cast; rw [abs_le]
    exact ⟨by linarith [Int.floor_le (-ζ + 1 / 2)],
      by linarith [Int.lt_floor_add_one (-ζ + 1 / 2)]⟩

/-- `roundAwayZero` is odd on `ℝ`. -/
theorem isSymmetricIntRound_roundAwayZero : IsSymmetricIntRound roundAwayZero := by
  rw [isSymmetricIntRound_iff]; intro ζ
  rcases lt_trichotomy ζ 0 with hneg | rfl | hpos
  · rw [roundAwayZero_def, roundAwayZero_def, ite_eq_left (by linarith),
      ite_eq_right (by linarith), neg_neg]
  · rw [neg_zero, roundAwayZero_def, ite_eq_left le_rfl]
    have hfl : ⌊(0 : ℝ) + 1 / 2⌋ = 0 := Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
    omega
  · rw [roundAwayZero_def, roundAwayZero_def, ite_eq_right (by linarith), ite_eq_left hpos.le,
      neg_neg]

private lemma int_mul_zpow_mem_of_lt {F : DekkerFormat} {m e : ℤ} (hm : |m| < F.mantBound)
    (hlo : F.emin ≤ e) (hhi : e ≤ F.emax) : (m : ℝ) * (F.base : ℝ) ^ e ∈ F.dekkerSet :=
  (F.mem_dekkerSet_iff_exists_mant_exp _).mpr ⟨m, e, hm, hlo, hhi, rfl⟩

private lemma toReal_mem_dekkerSet {F : DekkerFormat} (r : DekkerRepr F) :
    r.toReal ∈ F.dekkerSet :=
  F.mem_dekkerSet_iff.mpr ⟨r, rfl⟩

private lemma normalLower_mul_zpow_eq_mantBound_pred (F : DekkerFormat) (e : ℤ) :
    (F.normalLower : ℝ) * (F.base : ℝ) ^ e = (F.mantBound : ℝ) * (F.base : ℝ) ^ (e - 1) := by
  rw [← F.normalLower_mul_base, Int.cast_mul, Int.cast_natCast, mul_assoc,
    ← zpow_one_add₀ F.base_pos.ne', show 1 + (e - 1) = e by ring]

namespace DekkerFormat

/-- Strict upper bound `F.maxVal < M * β ^ E_max`. -/
theorem maxVal_lt_mantBound_mul_zpow_emax (F : DekkerFormat) :
    F.maxVal < (F.mantBound : ℝ) * (F.base : ℝ) ^ F.emax := by
  rw [F.maxVal_def]
  exact mul_lt_mul_of_pos_right (by exact_mod_cast sub_one_lt F.mantBound)
    (zpow_pos F.base_pos F.emax)

/-- Any integer multiple `m * β ^ e` with `|m| ≤ M` and `E_min ≤ e < E_max` belongs to
`F.dekkerSet` (shifting `±M * β ^ e` to `±normalLower * β ^ (e + 1)` at the boundary). -/
theorem int_mul_zpow_mem_dekkerSet_of_le_mantBound {F : DekkerFormat} {m e : ℤ}
    (hm : |m| ≤ F.mantBound) (he_lo : F.emin ≤ e) (he_hi : e < F.emax) :
    (m : ℝ) * (F.base : ℝ) ^ e ∈ F.dekkerSet := by
  rcases hm.lt_or_eq with hlt | heq
  · exact int_mul_zpow_mem_of_lt hlt he_lo he_hi.le
  · have hstep := (normalLower_mul_zpow_eq_mantBound_pred F (e + 1)).symm
    rw [add_sub_cancel_right] at hstep
    rcases abs_eq F.mantBound_pos.le |>.mp heq with rfl | rfl
    · rw [hstep]
      exact int_mul_zpow_mem_of_lt
        (by simpa [abs_of_pos F.normalLower_pos] using F.normalLower_lt_mantBound)
        (by omega) (by omega)
    · rw [Int.cast_neg, neg_mul, hstep, ← neg_mul, ← Int.cast_neg]
      exact int_mul_zpow_mem_of_lt
        (by simpa [abs_neg, abs_of_pos F.normalLower_pos] using F.normalLower_lt_mantBound)
        (by omega) (by omega)

private noncomputable def minBinExpAux (F : DekkerFormat) (a : ℝ) : ℤ :=
  if ha : a ≤ F.maxVal then
    ((Finset.Icc F.emin F.emax).filter
      (fun e : ℤ ↦ a < (F.mantBound : ℝ) * (F.base : ℝ) ^ e)).min'
      ⟨F.emax, Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨F.emin_le_emax, le_rfl⟩,
          lt_of_le_of_lt ha F.maxVal_lt_mantBound_mul_zpow_emax⟩⟩
  else F.emax

/-- Minimal exponent bin `E ∈ [E_min, E_max]` satisfying `|x| < M * β ^ E` when `|x| ≤ F.maxVal`
(defaulting to `E_max` when `|x| > F.maxVal`). -/
noncomputable def minBinExp (F : DekkerFormat) (x : ℝ) : ℤ := minBinExpAux F |x|

theorem minBinExp_def (F : DekkerFormat) (x : ℝ) :
    F.minBinExp x =
      if hx : |x| ≤ F.maxVal then
        ((Finset.Icc F.emin F.emax).filter
          (fun e : ℤ ↦ |x| < (F.mantBound : ℝ) * (F.base : ℝ) ^ e)).min'
          ⟨F.emax, Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨F.emin_le_emax, le_rfl⟩,
              lt_of_le_of_lt hx F.maxVal_lt_mantBound_mul_zpow_emax⟩⟩
      else F.emax := by rfl

/-- Lower bound `E_min ≤ F.minBinExp x` for every real `x`. -/
theorem emin_le_minBinExp (F : DekkerFormat) (x : ℝ) : F.emin ≤ F.minBinExp x := by
  rw [minBinExp_def]; split_ifs with hx
  · exact (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.min'_mem _ _)).1).1
  · exact F.emin_le_emax

/-- Upper bound `F.minBinExp x ≤ E_max` for every real `x`. -/
theorem minBinExp_le_emax (F : DekkerFormat) (x : ℝ) : F.minBinExp x ≤ F.emax := by
  rw [minBinExp_def]; split_ifs with hx
  · exact (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.min'_mem _ _)).1).2
  · exact le_rfl

/-- Bin enclosure `|x| < M * β ^ F.minBinExp x` whenever `|x| ≤ F.maxVal`. -/
theorem abs_lt_mantBound_mul_zpow_minBinExp {F : DekkerFormat} {x : ℝ} (hx : |x| ≤ F.maxVal) :
    |x| < (F.mantBound : ℝ) * (F.base : ℝ) ^ F.minBinExp x := by
  have hmem : F.minBinExp x ∈ (Finset.Icc F.emin F.emax).filter
      (fun e : ℤ ↦ |x| < (F.mantBound : ℝ) * (F.base : ℝ) ^ e) := by
    rw [minBinExp_def]; split_ifs; exact Finset.min'_mem _ _
  exact (Finset.mem_filter.mp hmem).2

/-- Minimality of `F.minBinExp x`: any `e ∈ [E_min, E_max]` with `|x| < M * β ^ e` satisfies
`F.minBinExp x ≤ e`. -/
theorem minBinExp_le_of_abs_lt {F : DekkerFormat} {x : ℝ} {e : ℤ} (hx : |x| ≤ F.maxVal)
    (hlo : F.emin ≤ e) (hhi : e ≤ F.emax)
    (hlt : |x| < (F.mantBound : ℝ) * (F.base : ℝ) ^ e) : F.minBinExp x ≤ e := by
  rw [minBinExp_def]; split_ifs
  exact Finset.min'_le _ e (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hlo, hhi⟩, hlt⟩)

/-- Normal lower bound `β ^ (t - 1) * β ^ F.minBinExp x ≤ |x|` whenever `|x| ≤ F.maxVal` and
`E_min < F.minBinExp x`. -/
theorem normalLower_mul_zpow_minBinExp_le_abs {F : DekkerFormat} {x : ℝ} (hx : |x| ≤ F.maxVal)
    (hgt : F.emin < F.minBinExp x) :
    (F.normalLower : ℝ) * (F.base : ℝ) ^ F.minBinExp x ≤ |x| := by
  by_contra hlt; push Not at hlt
  rw [normalLower_mul_zpow_eq_mantBound_pred] at hlt
  have hle := F.minBinExp_le_of_abs_lt hx (by omega)
    (le_trans (by omega) (F.minBinExp_le_emax x)) hlt
  omega

@[simp, grind =] theorem minBinExp_neg (F : DekkerFormat) (x : ℝ) :
    F.minBinExp (-x) = F.minBinExp x := congr_arg (minBinExpAux F) (abs_neg x)

@[simp, grind =] theorem minBinExp_abs (F : DekkerFormat) (x : ℝ) :
    F.minBinExp |x| = F.minBinExp x := congr_arg (minBinExpAux F) (abs_abs x)

@[simp, grind =] theorem minBinExp_zero (F : DekkerFormat) : F.minBinExp 0 = F.emin := by
  refine le_antisymm (F.minBinExp_le_of_abs_lt (by simpa using F.maxVal_pos.le) le_rfl
    F.emin_le_emax ?_) (F.emin_le_minBinExp 0)
  rw [abs_zero]; exact mul_pos (by exact_mod_cast F.mantBound_pos) (zpow_pos F.base_pos F.emin)

/-- Rounding onto `F.dekkerSet` induced by an integer rounding operator `intRound : ℝ → ℤ` applied
in the minimal valid exponent bin `F.minBinExp x`, with overflow clipping to `±F.maxVal`. -/
noncomputable def roundWith (F : DekkerFormat) (intRound : ℝ → ℤ) (x : ℝ) : ℝ :=
  if x < -F.maxVal then -F.maxVal
  else if F.maxVal < x then F.maxVal
  else (intRound (x / (F.base : ℝ) ^ F.minBinExp x) : ℝ) * (F.base : ℝ) ^ F.minBinExp x

theorem roundWith_def (F : DekkerFormat) (intRound : ℝ → ℤ) (x : ℝ) :
    F.roundWith intRound x =
      if x < -F.maxVal then -F.maxVal
      else if F.maxVal < x then F.maxVal
      else (intRound (x / (F.base : ℝ) ^ F.minBinExp x) : ℝ) * (F.base : ℝ) ^ F.minBinExp x := by
  rfl

/-- Evaluation of `F.roundWith` below `-F.maxVal`. -/
theorem roundWith_of_lt_neg_maxVal {F : DekkerFormat} (intRound : ℝ → ℤ) {x : ℝ}
    (hx : x < -F.maxVal) : F.roundWith intRound x = -F.maxVal := by
  rw [roundWith_def, ite_eq_left hx]

/-- Evaluation of `F.roundWith` above `F.maxVal`. -/
theorem roundWith_of_maxVal_lt {F : DekkerFormat} (intRound : ℝ → ℤ) {x : ℝ}
    (hx : F.maxVal < x) : F.roundWith intRound x = F.maxVal := by
  rw [roundWith_def, ite_eq_right (by linarith [F.maxVal_pos]), ite_eq_left hx]

/-- Evaluation of `F.roundWith` on the in-range interval `|x| ≤ F.maxVal`. -/
theorem roundWith_of_abs_le_maxVal {F : DekkerFormat} (intRound : ℝ → ℤ) {x : ℝ}
    (hx : |x| ≤ F.maxVal) :
    F.roundWith intRound x =
      (intRound (x / (F.base : ℝ) ^ F.minBinExp x) : ℝ) * (F.base : ℝ) ^ F.minBinExp x := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp hx
  rw [roundWith_def, ite_eq_right (by linarith), ite_eq_right (by linarith)]

/-- Default nearest rounding onto `F.dekkerSet` breaking ties to even in the minimal valid exponent
bin. -/
noncomputable def rn (F : DekkerFormat) (x : ℝ) : ℝ := F.roundWith FloatingPoint.roundEven x

theorem rn_def (F : DekkerFormat) : F.rn = F.roundWith FloatingPoint.roundEven := by rfl
theorem rn_apply (F : DekkerFormat) (x : ℝ) : F.rn x = F.roundWith FloatingPoint.roundEven x := by
  rfl

end DekkerFormat

/-- Exact exponent-rescaled quotient `r.toReal / β ^ e = r.mant * β ^ (r.exp - e)`. -/
theorem DekkerRepr.toReal_div_zpow {F : DekkerFormat} (r : DekkerRepr F) (e : ℤ) :
    r.toReal / (F.base : ℝ) ^ e = (r.mant : ℝ) * (F.base : ℝ) ^ (r.exp - e) := by
  rw [r.toReal_def, mul_div_assoc, ← zpow_sub₀ F.base_pos.ne']

/-- Joint predicate asserting that `fl` is optimal on `F.dekkerSet`, `intRound` is a
nearest-integer rounding, and their tie-breaking choices agree whenever an in-range input `z_tilde`
lies at half-integer distance `1 / 2` in an exponent bin `r.exp` representing `fl z_tilde`. -/
def IsConsistentOptimalRound (F : DekkerFormat) (intRound : ℝ → ℤ) (fl : ℝ → ℝ) : Prop :=
  IsOptimalRound F.dekkerSet fl ∧ IsNearestIntRound intRound ∧
    ∀ (z_tilde : ℝ) (r : DekkerRepr F),
      |z_tilde| ≤ F.maxVal → r.toReal = fl z_tilde →
        |(r.mant : ℝ) - z_tilde / (F.base : ℝ) ^ r.exp| = 1 / 2 →
        |(intRound (z_tilde / (F.base : ℝ) ^ r.exp) : ℝ) -
            z_tilde / (F.base : ℝ) ^ r.exp| = 1 / 2 →
          intRound (z_tilde / (F.base : ℝ) ^ r.exp) = r.mant

theorem isConsistentOptimalRound_def (F : DekkerFormat) (intRound : ℝ → ℤ) (fl : ℝ → ℝ) :
    IsConsistentOptimalRound F intRound fl =
      (IsOptimalRound F.dekkerSet fl ∧ IsNearestIntRound intRound ∧
        ∀ (z_tilde : ℝ) (r : DekkerRepr F),
          |z_tilde| ≤ F.maxVal → r.toReal = fl z_tilde →
            |(r.mant : ℝ) - z_tilde / (F.base : ℝ) ^ r.exp| = 1 / 2 →
            |(intRound (z_tilde / (F.base : ℝ) ^ r.exp) : ℝ) -
                z_tilde / (F.base : ℝ) ^ r.exp| = 1 / 2 →
              intRound (z_tilde / (F.base : ℝ) ^ r.exp) = r.mant) := by rfl

@[simp, grind =] theorem isConsistentOptimalRound_iff (F : DekkerFormat) (intRound : ℝ → ℤ)
    (fl : ℝ → ℝ) :
    IsConsistentOptimalRound F intRound fl ↔
      IsOptimalRound F.dekkerSet fl ∧ IsNearestIntRound intRound ∧
        ∀ (z_tilde : ℝ) (r : DekkerRepr F),
          |z_tilde| ≤ F.maxVal → r.toReal = fl z_tilde →
            |(r.mant : ℝ) - z_tilde / (F.base : ℝ) ^ r.exp| = 1 / 2 →
            |(intRound (z_tilde / (F.base : ℝ) ^ r.exp) : ℝ) -
                z_tilde / (F.base : ℝ) ^ r.exp| = 1 / 2 →
              intRound (z_tilde / (F.base : ℝ) ^ r.exp) = r.mant := by rfl

/-- Projection to `IsOptimalRound F.dekkerSet fl` from `IsConsistentOptimalRound`. -/
theorem IsConsistentOptimalRound.isOptimalRound {F : DekkerFormat} {intRound : ℝ → ℤ}
    {fl : ℝ → ℝ} (h : IsConsistentOptimalRound F intRound fl) : IsOptimalRound F.dekkerSet fl :=
  h.1

/-- Projection to `IsNearestIntRound intRound` from `IsConsistentOptimalRound`. -/
theorem IsConsistentOptimalRound.isNearestIntRound {F : DekkerFormat} {intRound : ℝ → ℤ}
    {fl : ℝ → ℝ} (h : IsConsistentOptimalRound F intRound fl) : IsNearestIntRound intRound :=
  h.2.1

/-- For every nearest-integer rounding `intRound`, `F.roundWith intRound` is an optimal rounding
operator on `F.dekkerSet`. -/
theorem isOptimalRound_roundWith {F : DekkerFormat} {intRound : ℝ → ℤ}
    (h : IsNearestIntRound intRound) : IsOptimalRound F.dekkerSet (F.roundWith intRound) := by
  rw [isOptimalRound_iff]; intro x
  by_cases hlt : x < -F.maxVal
  · rw [F.roundWith_of_lt_neg_maxVal intRound hlt]
    refine ⟨F.neg_maxVal_mem_dekkerSet, fun w hw ↦ ?_⟩
    have hw_lo := (abs_le.mp (F.abs_le_maxVal_of_mem_dekkerSet hw)).1
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
  · by_cases hgt : F.maxVal < x
    · rw [F.roundWith_of_maxVal_lt intRound hgt]
      refine ⟨F.maxVal_mem_dekkerSet, fun w hw ↦ ?_⟩
      have hw_hi := (abs_le.mp (F.abs_le_maxVal_of_mem_dekkerSet hw)).2
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
    · have hx : |x| ≤ F.maxVal := abs_le.mpr ⟨by linarith, by linarith⟩
      rw [F.roundWith_of_abs_le_maxVal intRound hx]
      set E : ℤ := F.minBinExp x
      have hbe_pos : (0 : ℝ) < (F.base : ℝ) ^ E := zpow_pos F.base_pos E
      set ζ : ℝ := x / (F.base : ℝ) ^ E
      have hx_eq : x = ζ * (F.base : ℝ) ^ E := (div_mul_cancel₀ x hbe_pos.ne').symm
      set m : ℤ := intRound ζ
      have hm_mem : (m : ℝ) * (F.base : ℝ) ^ E ∈ F.dekkerSet := by
        rcases (F.minBinExp_le_emax x).lt_or_eq with hE_lt | hE_eq
        · have hζ_le : |ζ| ≤ (F.mantBound : ℝ) := by
            rw [abs_div, abs_of_pos hbe_pos, div_le_iff₀ hbe_pos]
            exact (F.abs_lt_mantBound_mul_zpow_minBinExp hx).le
          exact F.int_mul_zpow_mem_dekkerSet_of_le_mantBound (abs_intRound_le_of_abs_le h hζ_le)
            (F.emin_le_minBinExp x) hE_lt
        · have hζ_le : |ζ| ≤ ((F.mantBound - 1 : ℤ) : ℝ) := by
            rw [abs_div, abs_of_pos hbe_pos, div_le_iff₀ hbe_pos]
            simpa [E, hE_eq, F.maxVal_def] using hx
          have hm_pred : |m| < F.mantBound :=
            lt_of_le_of_lt (abs_intRound_le_of_abs_le h hζ_le) (sub_one_lt _)
          exact int_mul_zpow_mem_of_lt hm_pred (F.emin_le_minBinExp x) (F.minBinExp_le_emax x)
      refine ⟨hm_mem, fun w hw ↦ ?_⟩
      rcases F.mem_dekkerSet_iff.mp hw with ⟨rw, rfl⟩
      rcases le_or_gt E rw.exp with hge | hlt_exp
      · lift rw.exp - E to ℕ using sub_nonneg.mpr hge with k hk
        set kw : ℤ := rw.mant * (F.base : ℤ) ^ k
        have hrw : rw.toReal = (kw : ℝ) * (F.base : ℝ) ^ E := by
          rw [rw.toReal_def, show rw.exp = (k : ℤ) + E by omega, zpow_add₀ F.base_pos.ne',
            zpow_natCast]; simp [kw, mul_assoc]
        rw [hrw, hx_eq, ← sub_mul, ← sub_mul, abs_mul, abs_mul, abs_of_pos hbe_pos]
        exact mul_le_mul_of_nonneg_right (h ζ kw) hbe_pos.le
      · have hnorm_le := F.normalLower_mul_zpow_minBinExp_le_abs hx
          (lt_of_le_of_lt rw.emin_le_exp hlt_exp)
        have hrw_lt : |rw.toReal| < (F.normalLower : ℝ) * (F.base : ℝ) ^ E := by
          calc |rw.toReal| = (|rw.mant| : ℝ) * (F.base : ℝ) ^ rw.exp := rw.abs_toReal
            _ < (F.mantBound : ℝ) * (F.base : ℝ) ^ rw.exp :=
                mul_lt_mul_of_pos_right (by exact_mod_cast rw.abs_mant_lt)
                  (zpow_pos F.base_pos rw.exp)
            _ ≤ (F.mantBound : ℝ) * (F.base : ℝ) ^ (E - 1) :=
                mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ F.one_lt_base_real.le (by omega))
                  (by exact_mod_cast F.mantBound_pos.le)
            _ = (F.normalLower : ℝ) * (F.base : ℝ) ^ E :=
                (normalLower_mul_zpow_eq_mantBound_pred F E).symm
        rcases le_or_gt 0 x with hx_nn | hx_neg
        · have hcx : (F.normalLower : ℝ) * (F.base : ℝ) ^ E ≤ x := by
            rwa [abs_of_nonneg hx_nn] at hnorm_le
          have hwc : rw.toReal < (F.normalLower : ℝ) * (F.base : ℝ) ^ E :=
            lt_of_le_of_lt (le_abs_self _) hrw_lt
          have hm_le : |(m : ℝ) * (F.base : ℝ) ^ E - x| ≤
              |(F.normalLower : ℝ) * (F.base : ℝ) ^ E - x| := by
            rw [hx_eq, ← sub_mul, ← sub_mul, abs_mul, abs_mul, abs_of_pos hbe_pos]
            exact mul_le_mul_of_nonneg_right (h ζ F.normalLower) hbe_pos.le
          refine le_trans hm_le ?_; rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
          linarith
        · have hxc : x ≤ ((-F.normalLower : ℤ) : ℝ) * (F.base : ℝ) ^ E := by
            rw [abs_of_neg hx_neg] at hnorm_le; push_cast; linarith
          have hcw : ((-F.normalLower : ℤ) : ℝ) * (F.base : ℝ) ^ E < rw.toReal := by
            have := neg_le_abs rw.toReal; push_cast; linarith
          have hm_le : |(m : ℝ) * (F.base : ℝ) ^ E - x| ≤
              |((-F.normalLower : ℤ) : ℝ) * (F.base : ℝ) ^ E - x| := by
            rw [hx_eq, ← sub_mul, ← sub_mul, abs_mul, abs_mul, abs_of_pos hbe_pos]
            exact mul_le_mul_of_nonneg_right (h ζ (-F.normalLower)) hbe_pos.le
          refine le_trans hm_le ?_; rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
          linarith

/-! ### Symmetry and monotonicity of optimal rounding -/

/-- Symmetry of optimal rounding onto a negation-symmetric set `S`: if tie-breaking at equidistant
closest pairs `a < b` in `S` is consistent between `x` and `-x`, then `fl (-x) = -fl x` for every
`x : ℝ`. -/
theorem optimalRound_neg_of_tie_symm {S : Set ℝ} {fl : ℝ → ℝ} (hsymS : ∀ z ∈ S, -z ∈ S)
    (hfl : IsOptimalRound S fl)
    (htie : ∀ x a b : ℝ, a ∈ S → b ∈ S → a < b → |a - (-x)| = |b - (-x)| →
      (∀ c ∈ S, |a - (-x)| ≤ |c - (-x)|) → (fl x = -a → fl (-x) = a) ∧ (fl x = -b → fl (-x) = b)) :
    ∀ x : ℝ, fl (-x) = -fl x := by
  intro x
  have hu_mem : -fl x ∈ S := hsymS (fl x) (hfl.mem x)
  have hv_mem : fl (-x) ∈ S := hfl.mem (-x)
  have hu_opt : ∀ c ∈ S, |-fl x - (-x)| ≤ |c - (-x)| := by
    intro c hc
    have h1 : |-fl x - (-x)| = |fl x - x| := by
      rw [show -fl x - -x = -(fl x - x) by ring, abs_neg]
    have h2 : |c - (-x)| = |-c - x| := by rw [show c - -x = -(-c - x) by ring, abs_neg]
    rw [h1, h2]; exact hfl.abs_sub_le x (hsymS c hc)
  have heq : |-fl x - (-x)| = |fl (-x) - (-x)| :=
    le_antisymm (hu_opt (fl (-x)) hv_mem) (hfl.abs_sub_le (-x) hu_mem)
  rcases lt_trichotomy (-fl x) (fl (-x)) with hlt | hEq | hgt
  · exact (htie x (-fl x) (fl (-x)) hu_mem hv_mem hlt heq hu_opt).1 (neg_neg _).symm
  · exact hEq.symm
  · exact (htie x (fl (-x)) (-fl x) hv_mem hu_mem hgt heq.symm
      (fun c hc ↦ heq ▸ hu_opt c hc)).2 (neg_neg _).symm

/-- `F.roundWith intRound` is odd whenever `intRound` is odd (`IsSymmetricIntRound`). -/
theorem DekkerFormat.roundWith_neg {F : DekkerFormat} {intRound : ℝ → ℤ}
    (hsym : IsSymmetricIntRound intRound) (x : ℝ) :
    F.roundWith intRound (-x) = -F.roundWith intRound x := by
  have hmax := F.maxVal_pos
  by_cases hlt : x < -F.maxVal
  · rw [F.roundWith_of_lt_neg_maxVal intRound hlt,
      F.roundWith_of_maxVal_lt intRound (by linarith), neg_neg]
  · by_cases hgt : F.maxVal < x
    · rw [F.roundWith_of_maxVal_lt intRound hgt,
        F.roundWith_of_lt_neg_maxVal intRound (by linarith)]
    · have hx : |x| ≤ F.maxVal := abs_le.mpr ⟨by linarith, by linarith⟩
      rw [F.roundWith_of_abs_le_maxVal intRound (by rwa [abs_neg]),
        F.roundWith_of_abs_le_maxVal intRound hx, F.minBinExp_neg, neg_div, hsym _, Int.cast_neg,
        neg_mul]

@[simp, grind =] theorem DekkerFormat.rn_neg (F : DekkerFormat) (x : ℝ) :
    F.rn (-x) = -F.rn x := F.roundWith_neg isSymmetricIntRound_roundEven x

/-- `F.roundWith intRound 0 = 0` for any nearest-integer rounding `intRound`. -/
theorem DekkerFormat.roundWith_zero {F : DekkerFormat} {intRound : ℝ → ℤ}
    (h : IsNearestIntRound intRound) : F.roundWith intRound 0 = 0 := by
  rw [F.roundWith_of_abs_le_maxVal intRound (by simpa using F.maxVal_pos.le), zero_div]
  simpa using congr_arg (fun m : ℤ ↦ (m : ℝ) * (F.base : ℝ) ^ F.minBinExp 0) (h.intCast 0)

@[simp, grind =] theorem DekkerFormat.rn_zero (F : DekkerFormat) : F.rn 0 = 0 :=
  F.roundWith_zero isNearestIntRound_roundEven

/-- Directed tie-breaking nearest-integer rounding toward `+∞`. -/
noncomputable def roundUpTie (ζ : ℝ) : ℤ := ⌊ζ + 1 / 2⌋
theorem roundUpTie_def (ζ : ℝ) : roundUpTie ζ = ⌊ζ + 1 / 2⌋ := by rfl

/-- `roundUpTie` satisfies `IsNearestIntRound`. -/
theorem isNearestIntRound_roundUpTie : IsNearestIntRound roundUpTie := by
  rw [isNearestIntRound_iff_abs_sub_le_half]; intro ζ; rw [roundUpTie_def, abs_le]
  exact ⟨by linarith [Int.lt_floor_add_one (ζ + 1 / 2)], by linarith [Int.floor_le (ζ + 1 / 2)]⟩

/-- Concrete witness that symmetry fails under directed tie-breaking toward `+∞`: on
`exampleFormat`, `roundWith roundUpTie` does not commute with negation at `(1 / 2) * 2 ^ (-3)`. -/
theorem roundWith_roundUpTie_not_neg_symm :
    exampleFormat.roundWith roundUpTie (-(1 / 2 : ℝ) * 2 ^ (-3 : ℤ)) ≠
      -exampleFormat.roundWith roundUpTie ((1 / 2 : ℝ) * 2 ^ (-3 : ℤ)) := by
  have hmax : exampleFormat.maxVal = 7 := by
    rw [DekkerFormat.maxVal_def, exampleFormat_mantBound, exampleFormat_base, exampleFormat_emax]
    norm_num
  set x : ℝ := (1 / 2 : ℝ) * 2 ^ (-3 : ℤ)
  have hx_abs : |x| ≤ exampleFormat.maxVal := by rw [hmax]; norm_num [x]
  have hnx_abs : |-x| ≤ exampleFormat.maxVal := by rwa [abs_neg]
  have hexp : exampleFormat.minBinExp x = -3 := by
    refine le_antisymm ?_ (by simpa [exampleFormat_emin] using exampleFormat.emin_le_minBinExp x)
    exact exampleFormat.minBinExp_le_of_abs_lt hx_abs (by simp) (by simp) (by norm_num [x])
  have h1 : roundUpTie (x / (exampleFormat.base : ℝ) ^ (-3 : ℤ)) = 1 := by
    rw [roundUpTie_def, exampleFormat_base, Int.floor_eq_iff]; norm_num [x]
  have h2 : roundUpTie (-x / (exampleFormat.base : ℝ) ^ (-3 : ℤ)) = 0 := by
    rw [roundUpTie_def, exampleFormat_base, Int.floor_eq_iff]; norm_num [x]
  rw [show (-(1 / 2 : ℝ) * 2 ^ (-3 : ℤ)) = -x by ring,
    exampleFormat.roundWith_of_abs_le_maxVal roundUpTie hnx_abs,
    exampleFormat.roundWith_of_abs_le_maxVal roundUpTie hx_abs,
    exampleFormat.minBinExp_neg, hexp, h1, h2, exampleFormat_base]
  norm_num

/-- Optimal rounding onto any subset `S : Set ℝ` is monotone. -/
theorem IsOptimalRound.mono {S : Set ℝ} {fl : ℝ → ℝ} (h : IsOptimalRound S fl) : Monotone fl := by
  intro x y hxy
  rcases hxy.eq_or_lt with rfl | hlt
  · exact le_rfl
  · by_contra hgt; push Not at hgt
    have h1 : (fl x - x) ^ 2 ≤ (fl y - x) ^ 2 := sq_le_sq.mpr (h.abs_sub_le x (h.mem y))
    have h2 : (fl y - y) ^ 2 ≤ (fl x - y) ^ 2 := sq_le_sq.mpr (h.abs_sub_le y (h.mem x))
    exact not_lt_of_ge (by linarith : (y - x) * (fl x - fl y) ≤ 0)
      (mul_pos (sub_pos.mpr hlt) (sub_pos.mpr hgt))

/-- For an odd optimal rounding operator, `|fl x| = fl |x|` for every `x : ℝ`. -/
theorem abs_optimalRound_eq_optimalRound_abs {S : Set ℝ} {fl : ℝ → ℝ} (h : IsOptimalRound S fl)
    (hsym : ∀ x : ℝ, fl (-x) = -fl x) (x : ℝ) : |fl x| = fl |x| := by
  have h0 : fl 0 = 0 := by have := hsym 0; rw [neg_zero] at this; linarith
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx, abs_of_nonneg (h0 ▸ h.mono hx)]
  · have hfl_x : fl x ≤ 0 := by
      have hnn : 0 ≤ fl (-x) := h0 ▸ h.mono (by linarith : 0 ≤ -x)
      rw [hsym x] at hnn; linarith
    rw [abs_of_neg hx, abs_of_nonpos hfl_x, hsym x]

/-- Magnitude monotonicity of symmetric optimal rounding: if `|x| ≤ |y|`, then `|fl x| ≤ |fl y|`.
-/
theorem abs_optimalRound_le_of_abs_le {S : Set ℝ} {fl : ℝ → ℝ} (h : IsOptimalRound S fl)
    (hsym : ∀ x : ℝ, fl (-x) = -fl x) {x y : ℝ} (hxy : |x| ≤ |y|) : |fl x| ≤ |fl y| := by
  rw [abs_optimalRound_eq_optimalRound_abs h hsym x, abs_optimalRound_eq_optimalRound_abs h hsym y]
  exact h.mono hxy

/-- Concrete witness that magnitude monotonicity (`|x| ≤ |y| → |fl x| ≤ |fl y|`, Lemma 2.8)
fails under deterministic nearest rounding without symmetric tie-breaking: on `exampleFormat`
with directed tie-breaking `roundUpTie`, `x = (1 / 2) * 2 ^ (-3)` and `y = -(1 / 2) * 2 ^ (-3)`
satisfy `|x| ≤ |y|`, yet `|fl y| = 0 < 2 ^ (-3) = |fl x|`. -/
theorem exists_not_abs_optimalRound_le_of_abs_le :
    ∃ (F : DekkerFormat) (fl : ℝ → ℝ) (x y : ℝ),
      IsOptimalRound F.dekkerSet fl ∧ |x| ≤ |y| ∧ |fl y| < |fl x| := by
  set x : ℝ := (1 / 2 : ℝ) * 2 ^ (-3 : ℤ)
  refine ⟨exampleFormat, exampleFormat.roundWith roundUpTie, x, -x,
    isOptimalRound_roundWith isNearestIntRound_roundUpTie, by rw [abs_neg], ?_⟩
  have hmax : exampleFormat.maxVal = 7 := by
    rw [DekkerFormat.maxVal_def, exampleFormat_mantBound, exampleFormat_base, exampleFormat_emax]
    norm_num
  have hx_abs : |x| ≤ exampleFormat.maxVal := by rw [hmax]; norm_num [x]
  have hnx_abs : |-x| ≤ exampleFormat.maxVal := by rwa [abs_neg]
  have hexp : exampleFormat.minBinExp x = -3 := by
    refine le_antisymm ?_ (by simpa [exampleFormat_emin] using exampleFormat.emin_le_minBinExp x)
    exact exampleFormat.minBinExp_le_of_abs_lt hx_abs (by simp) (by simp) (by norm_num [x])
  have h1 : roundUpTie (x / (exampleFormat.base : ℝ) ^ (-3 : ℤ)) = 1 := by
    rw [roundUpTie_def, exampleFormat_base, Int.floor_eq_iff]; norm_num [x]
  have h2 : roundUpTie (-x / (exampleFormat.base : ℝ) ^ (-3 : ℤ)) = 0 := by
    rw [roundUpTie_def, exampleFormat_base, Int.floor_eq_iff]; norm_num [x]
  rw [exampleFormat.roundWith_of_abs_le_maxVal roundUpTie hnx_abs,
    exampleFormat.roundWith_of_abs_le_maxVal roundUpTie hx_abs,
    exampleFormat.minBinExp_neg, hexp, h1, h2, exampleFormat_base]
  norm_num

/-! ### Floor-ceiling bracketing and reduction to integer mantissa rounding -/

/-- Pointwise floor-ceiling gap property: for any `ζ ≥ β ^ (t - 1)` and exponent `ez`, no element
of `F.dekkerSet` lies strictly between `⌊ζ⌋ * β ^ ez` and `⌈ζ⌉ * β ^ ez`. -/
theorem DekkerFormat.dekkerSet_le_floor_or_ceil_le {F : DekkerFormat} {ζ : ℝ} (ez : ℤ)
    (hζ_lo : (F.normalLower : ℝ) ≤ ζ) {w : ℝ} (hw : w ∈ F.dekkerSet) :
    w ≤ (⌊ζ⌋ : ℝ) * (F.base : ℝ) ^ ez ∨ (⌈ζ⌉ : ℝ) * (F.base : ℝ) ^ ez ≤ w := by
  rcases F.mem_dekkerSet_iff.mp hw with ⟨rw, rfl⟩
  have hbe_pos : (0 : ℝ) < (F.base : ℝ) ^ ez := zpow_pos F.base_pos ez
  rcases lt_or_ge rw.exp ez with hlt | hge
  · refine Or.inl (le_of_lt ?_)
    have hexp_le : rw.exp ≤ ez - 1 := by omega
    calc rw.toReal ≤ |rw.toReal| := le_abs_self _
      _ = (|rw.mant| : ℝ) * (F.base : ℝ) ^ rw.exp := rw.abs_toReal
      _ < (F.mantBound : ℝ) * (F.base : ℝ) ^ rw.exp :=
          mul_lt_mul_of_pos_right (by exact_mod_cast rw.abs_mant_lt) (zpow_pos F.base_pos rw.exp)
      _ ≤ (F.mantBound : ℝ) * (F.base : ℝ) ^ (ez - 1) :=
          mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ F.one_lt_base_real.le hexp_le)
            (by exact_mod_cast F.mantBound_pos.le)
      _ = (F.normalLower : ℝ) * (F.base : ℝ) ^ ez :=
          (normalLower_mul_zpow_eq_mantBound_pred F ez).symm
      _ ≤ (⌊ζ⌋ : ℝ) * (F.base : ℝ) ^ ez :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Int.le_floor.mpr hζ_lo) hbe_pos.le
  · lift rw.exp - ez to ℕ using sub_nonneg.mpr hge with k hk
    set n : ℤ := rw.mant * (F.base : ℤ) ^ k
    have hval : rw.toReal = (n : ℝ) * (F.base : ℝ) ^ ez := by
      rw [rw.toReal_def, show rw.exp = (k : ℤ) + ez by omega, zpow_add₀ F.base_pos.ne',
        zpow_natCast]
      simp [n, mul_assoc]
    rw [hval]
    rcases le_or_gt (n : ℝ) ζ with hle | hgt
    · exact Or.inl (mul_le_mul_of_nonneg_right (by exact_mod_cast Int.le_floor.mpr hle) hbe_pos.le)
    · exact Or.inr (mul_le_mul_of_nonneg_right
        (by exact_mod_cast Int.ceil_le.mpr hgt.le) hbe_pos.le)

/-- For `z_tilde = ζ * β ^ ez` with `β ^ (t - 1) ≤ ζ ≤ β ^ t` and `E_min ≤ ez < E_max`, both
`⌊ζ⌋ * β ^ ez` and `⌈ζ⌉ * β ^ ez` belong to `F.dekkerSet`, and at least one of them minimizes
distance to `z_tilde` over `F.dekkerSet`. -/
theorem closest_floor_or_ceil_pos {F : DekkerFormat} {z_tilde ζ : ℝ} {ez : ℤ}
    (hz : z_tilde = ζ * (F.base : ℝ) ^ ez) (hζ_lo : (F.normalLower : ℝ) ≤ ζ)
    (hζ_hi : ζ ≤ (F.mantBound : ℝ)) (hez_lo : F.emin ≤ ez) (hez_hi : ez < F.emax) :
    ((⌊ζ⌋ : ℝ) * (F.base : ℝ) ^ ez ∈ F.dekkerSet ∧
      (⌈ζ⌉ : ℝ) * (F.base : ℝ) ^ ez ∈ F.dekkerSet) ∧
      ∃ c ∈ ({(⌊ζ⌋ : ℝ) * (F.base : ℝ) ^ ez, (⌈ζ⌉ : ℝ) * (F.base : ℝ) ^ ez} : Set ℝ),
        ∀ w ∈ F.dekkerSet, |c - z_tilde| ≤ |w - z_tilde| := by
  have hbe_pos : (0 : ℝ) < (F.base : ℝ) ^ ez := zpow_pos F.base_pos ez
  have hfl_nn : 0 ≤ ⌊ζ⌋ := le_trans F.normalLower_pos.le (Int.le_floor.mpr hζ_lo)
  have hfl_le : ⌊ζ⌋ ≤ F.mantBound := Int.floor_le_iff.mpr (by linarith)
  have hcl_nn : 0 ≤ ⌈ζ⌉ := le_trans hfl_nn (Int.floor_le_ceil ζ)
  have hcl_le : ⌈ζ⌉ ≤ F.mantBound := Int.ceil_le.mpr hζ_hi
  set a : ℝ := (⌊ζ⌋ : ℝ) * (F.base : ℝ) ^ ez
  set b : ℝ := (⌈ζ⌉ : ℝ) * (F.base : ℝ) ^ ez
  have ha_mem : a ∈ F.dekkerSet :=
    F.int_mul_zpow_mem_dekkerSet_of_le_mantBound (by rwa [abs_of_nonneg hfl_nn]) hez_lo hez_hi
  have hb_mem : b ∈ F.dekkerSet :=
    F.int_mul_zpow_mem_dekkerSet_of_le_mantBound (by rwa [abs_of_nonneg hcl_nn]) hez_lo hez_hi
  have haz : a ≤ z_tilde := hz ▸ mul_le_mul_of_nonneg_right (Int.floor_le ζ) hbe_pos.le
  have hzb : z_tilde ≤ b := hz ▸ mul_le_mul_of_nonneg_right (Int.le_ceil ζ) hbe_pos.le
  refine ⟨⟨ha_mem, hb_mem⟩, ?_⟩
  by_cases hab : |a - z_tilde| ≤ |b - z_tilde|
  · refine ⟨a, Set.mem_insert a _, fun w hw ↦ ?_⟩
    rcases F.dekkerSet_le_floor_or_ceil_le ez hζ_lo hw with hwa | hbw
    · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
    · refine le_trans hab ?_
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
  · refine ⟨b, Set.mem_insert_of_mem a rfl, fun w hw ↦ ?_⟩
    rcases F.dekkerSet_le_floor_or_ceil_le ez hζ_lo hw with hwa | hbw
    · refine le_trans (le_of_not_ge hab) ?_
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
    · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith

/-- Negative normal floor-ceiling closest-element corollary: for `z_tilde = ζ * β ^ ez` with
`-β ^ t ≤ ζ ≤ -β ^ (t - 1)` and `E_min ≤ ez < E_max`, the closest element in `F.dekkerSet` to
`z_tilde` is either `(-⌊-ζ⌋) * β ^ ez` or `(-⌈-ζ⌉) * β ^ ez`. -/
theorem closest_neg_floor_or_ceil_neg {F : DekkerFormat} {z_tilde ζ : ℝ} {ez : ℤ}
    (hz : z_tilde = ζ * (F.base : ℝ) ^ ez) (hζ_lo : -(F.mantBound : ℝ) ≤ ζ)
    (hζ_hi : ζ ≤ -(F.normalLower : ℝ)) (hez_lo : F.emin ≤ ez) (hez_hi : ez < F.emax) :
    ((((-⌊-ζ⌋ : ℤ) : ℝ) * (F.base : ℝ) ^ ez ∈ F.dekkerSet ∧
      ((-⌈-ζ⌉ : ℤ) : ℝ) * (F.base : ℝ) ^ ez ∈ F.dekkerSet)) ∧
      ∃ c ∈ ({((-⌊-ζ⌋ : ℤ) : ℝ) * (F.base : ℝ) ^ ez,
        ((-⌈-ζ⌉ : ℤ) : ℝ) * (F.base : ℝ) ^ ez} : Set ℝ),
        ∀ w ∈ F.dekkerSet, |c - z_tilde| ≤ |w - z_tilde| := by
  obtain ⟨⟨ha, hb⟩, c, hc_mem, hc_opt⟩ :=
    closest_floor_or_ceil_pos (F := F) (z_tilde := -z_tilde) (ζ := -ζ) (ez := ez)
      (by rw [hz]; ring) (by linarith) (by linarith) hez_lo hez_hi
  refine ⟨⟨by simpa [neg_mul] using F.neg_mem_dekkerSet ha,
      by simpa [neg_mul] using F.neg_mem_dekkerSet hb⟩, -c, ?_, ?_⟩
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc_mem ⊢
    rcases hc_mem with rfl | rfl
    · left; push_cast; ring
    · right; push_cast; ring
  · intro w hw
    have h1 : |-c - z_tilde| = |c - (-z_tilde)| := by
      rw [show -c - z_tilde = -(c - -z_tilde) by ring, abs_neg]
    have h2 : |w - z_tilde| = |-w - (-z_tilde)| := by
      rw [show w - z_tilde = -(-w - -z_tilde) by ring, abs_neg]
    rw [h1, h2]; exact hc_opt (-w) (F.neg_mem_dekkerSet hw)

/-- Under any optimal rounding `fl` onto `F.dekkerSet`, a positive normal input
`z_tilde = ζ * β ^ ez` (`β ^ (t - 1) ≤ ζ ≤ β ^ t`, `E_min ≤ ez < E_max`) rounds to either
`⌊ζ⌋ * β ^ ez` or `⌈ζ⌉ * β ^ ez`. -/
theorem optimalRound_mem_floor_or_ceil_pos {F : DekkerFormat} {fl : ℝ → ℝ}
    (hfl : IsOptimalRound F.dekkerSet fl) {z_tilde ζ : ℝ} {ez : ℤ}
    (hz : z_tilde = ζ * (F.base : ℝ) ^ ez) (hζ_lo : (F.normalLower : ℝ) ≤ ζ)
    (hζ_hi : ζ ≤ (F.mantBound : ℝ)) (hez_lo : F.emin ≤ ez) (hez_hi : ez < F.emax) :
    fl z_tilde = (⌊ζ⌋ : ℝ) * (F.base : ℝ) ^ ez ∨
      fl z_tilde = (⌈ζ⌉ : ℝ) * (F.base : ℝ) ^ ez := by
  obtain ⟨⟨ha_mem, hb_mem⟩, _⟩ := closest_floor_or_ceil_pos hz hζ_lo hζ_hi hez_lo hez_hi
  have hbe_pos : (0 : ℝ) < (F.base : ℝ) ^ ez := zpow_pos F.base_pos ez
  set a : ℝ := (⌊ζ⌋ : ℝ) * (F.base : ℝ) ^ ez
  set b : ℝ := (⌈ζ⌉ : ℝ) * (F.base : ℝ) ^ ez
  have haz : a ≤ z_tilde := hz ▸ mul_le_mul_of_nonneg_right (Int.floor_le ζ) hbe_pos.le
  have hzb : z_tilde ≤ b := hz ▸ mul_le_mul_of_nonneg_right (Int.le_ceil ζ) hbe_pos.le
  rcases F.dekkerSet_le_floor_or_ceil_le ez hζ_lo (hfl.mem z_tilde) with hle | hge
  · rcases hle.eq_or_lt with h | hlt
    · exact Or.inl h
    · exfalso
      have hd := hfl.abs_sub_le z_tilde ha_mem
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)] at hd; linarith
  · rcases hge.eq_or_lt with h | hlt
    · exact Or.inr h.symm
    · exfalso
      have hd := hfl.abs_sub_le z_tilde hb_mem
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)] at hd; linarith

/-- Under any optimal rounding `fl` onto `F.dekkerSet`, a negative normal input
`z_tilde = ζ * β ^ ez` (`-β ^ t ≤ ζ ≤ -β ^ (t - 1)`, `E_min ≤ ez < E_max`) rounds to either
`(-⌊-ζ⌋) * β ^ ez` or `(-⌈-ζ⌉) * β ^ ez`. -/
theorem optimalRound_mem_neg_floor_or_ceil_neg {F : DekkerFormat} {fl : ℝ → ℝ}
    (hfl : IsOptimalRound F.dekkerSet fl) {z_tilde ζ : ℝ} {ez : ℤ}
    (hz : z_tilde = ζ * (F.base : ℝ) ^ ez) (hζ_lo : -(F.mantBound : ℝ) ≤ ζ)
    (hζ_hi : ζ ≤ -(F.normalLower : ℝ)) (hez_lo : F.emin ≤ ez) (hez_hi : ez < F.emax) :
    fl z_tilde = ((-⌊-ζ⌋ : ℤ) : ℝ) * (F.base : ℝ) ^ ez ∨
      fl z_tilde = ((-⌈-ζ⌉ : ℤ) : ℝ) * (F.base : ℝ) ^ ez := by
  have hfl' : IsOptimalRound F.dekkerSet fun u ↦ -fl (-u) := by
    intro u
    refine ⟨F.neg_mem_dekkerSet (hfl.mem (-u)), fun a ha ↦ ?_⟩
    have h1 : |-fl (-u) - u| = |fl (-u) - (-u)| := by
      rw [show -fl (-u) - u = -(fl (-u) - -u) by ring, abs_neg]
    have h2 : |a - u| = |-a - (-u)| := by
      rw [show a - u = -(-a - -u) by ring, abs_neg]
    rw [h1, h2]
    exact hfl.abs_sub_le (-u) (F.neg_mem_dekkerSet ha)
  rcases optimalRound_mem_floor_or_ceil_pos hfl' (z_tilde := -z_tilde) (ζ := -ζ) (ez := ez)
      (by rw [hz]; ring) (by linarith) (by linarith) hez_lo hez_hi with h | h
  · left; rw [neg_neg] at h; push_cast; linarith
  · right; rw [neg_neg] at h; push_cast; linarith

/-- For every nearest-integer rounding `intRound`, `F.roundWith intRound` satisfies
`IsConsistentOptimalRound F intRound (F.roundWith intRound)`. -/
theorem isConsistentOptimalRound_roundWith {F : DekkerFormat} {intRound : ℝ → ℤ}
    (h : IsNearestIntRound intRound) :
    IsConsistentOptimalRound F intRound (F.roundWith intRound) := by
  refine ⟨isOptimalRound_roundWith h, h, fun z_tilde r hovf hr hdist_r _ ↦ ?_⟩
  rw [F.roundWith_of_abs_le_maxVal intRound hovf] at hr
  set E : ℤ := F.minBinExp z_tilde
  set ζE : ℝ := z_tilde / (F.base : ℝ) ^ E
  set mE : ℤ := intRound ζE
  have hbE_pos : (0 : ℝ) < (F.base : ℝ) ^ E := zpow_pos F.base_pos E
  rcases lt_trichotomy r.exp E with hlt | heq | hgt
  · exfalso
    have hnorm : (F.normalLower : ℝ) ≤ |ζE| := by
      rw [abs_div, abs_of_pos hbE_pos, le_div_iff₀ hbE_pos]
      exact F.normalLower_mul_zpow_minBinExp_le_abs hovf (lt_of_le_of_lt r.emin_le_exp hlt)
    have hmE_abs : F.normalLower ≤ |mE| := by
      rcases le_abs.mp hnorm with hpos | hneg
      · exact le_trans (h.intCast F.normalLower ▸ h.mono hpos) (le_abs_self mE)
      · have hneg' : ζE ≤ ((-F.normalLower : ℤ) : ℝ) := by rw [Int.cast_neg]; linarith
        have hle : mE ≤ -F.normalLower := h.intCast (-F.normalLower) ▸ h.mono hneg'
        exact le_trans (by omega : F.normalLower ≤ -mE) (neg_le_abs mE)
    have hge : (F.mantBound : ℝ) * (F.base : ℝ) ^ r.exp ≤ |r.toReal| := by
      calc (F.mantBound : ℝ) * (F.base : ℝ) ^ r.exp
          ≤ (F.mantBound : ℝ) * (F.base : ℝ) ^ (E - 1) :=
            mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ F.one_lt_base_real.le (by omega))
              (by exact_mod_cast F.mantBound_pos.le)
        _ = (F.normalLower : ℝ) * (F.base : ℝ) ^ E :=
            (normalLower_mul_zpow_eq_mantBound_pred F E).symm
        _ ≤ (|mE| : ℝ) * (F.base : ℝ) ^ E :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hmE_abs) hbE_pos.le
        _ = |r.toReal| := by rw [hr, abs_mul, ← Int.cast_abs, abs_of_pos hbE_pos]
    have hlt_abs : |r.toReal| < (F.mantBound : ℝ) * (F.base : ℝ) ^ r.exp := by
      rw [r.abs_toReal]
      exact mul_lt_mul_of_pos_right (by exact_mod_cast r.abs_mant_lt) (zpow_pos F.base_pos r.exp)
    linarith
  · rw [r.toReal_def, heq] at hr
    rw [heq]; exact_mod_cast (mul_right_cancel₀ hbE_pos.ne' hr).symm
  · exfalso
    lift r.exp - E to ℕ using sub_nonneg.mpr hgt.le with k hk
    have hk_pos : 1 ≤ k := by omega
    have hbk_ge : (2 : ℝ) ≤ (F.base : ℝ) ^ k := by
      calc (2 : ℝ) ≤ (F.base : ℝ) := by exact_mod_cast F.two_le_base
        _ = (F.base : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (F.base : ℝ) ^ k := pow_le_pow_right₀ F.one_lt_base_real.le hk_pos
    have hbk_pos : (0 : ℝ) < (F.base : ℝ) ^ k := by linarith
    have hmE_eq : (mE : ℝ) = (r.mant : ℝ) * (F.base : ℝ) ^ k := by
      rw [r.toReal_def, show r.exp = (k : ℤ) + E by omega, zpow_add₀ F.base_pos.ne',
        zpow_natCast, ← mul_assoc] at hr
      exact (mul_right_cancel₀ hbE_pos.ne' hr).symm
    have hdiv_eq : z_tilde / (F.base : ℝ) ^ r.exp = ζE / (F.base : ℝ) ^ k := by
      rw [show r.exp = E + (k : ℤ) by omega, zpow_add₀ F.base_pos.ne', zpow_natCast, ← div_div]
    have hquot : (r.mant : ℝ) - z_tilde / (F.base : ℝ) ^ r.exp =
        ((mE : ℝ) - ζE) / (F.base : ℝ) ^ k := by
      rw [hdiv_eq, hmE_eq, sub_div, mul_div_cancel_right₀ _ hbk_pos.ne']
    have hlt_half : |(r.mant : ℝ) - z_tilde / (F.base : ℝ) ^ r.exp| < 1 / 2 := by
      rw [hquot, abs_div, abs_of_pos hbk_pos, div_lt_iff₀ hbk_pos]
      linarith [h.abs_sub_le_half ζE]
    linarith [hdist_r]

namespace DekkerFormat

/-- `F.roundWith intRound` maps into `F.dekkerSet` for any nearest-integer rounding `intRound`. -/
theorem roundWith_mem_dekkerSet {F : DekkerFormat} {intRound : ℝ → ℤ}
    (h : IsNearestIntRound intRound) (x : ℝ) : F.roundWith intRound x ∈ F.dekkerSet :=
  (isOptimalRound_roundWith h).mem x

/-- `F.roundWith intRound` fixes every element of `F.dekkerSet`. -/
theorem roundWith_eq_self {F : DekkerFormat} {intRound : ℝ → ℤ} (h : IsNearestIntRound intRound)
    {x : ℝ} (hx : x ∈ F.dekkerSet) : F.roundWith intRound x = x :=
  (isOptimalRound_roundWith h).eq_self hx

/-- `F.roundWith intRound` is monotone on `ℝ`. -/
theorem roundWith_mono {F : DekkerFormat} {intRound : ℝ → ℤ} (h : IsNearestIntRound intRound) :
    Monotone (F.roundWith intRound) := (isOptimalRound_roundWith h).mono

/-- Magnitude monotonicity of `F.roundWith intRound` when `intRound` is nearest and odd. -/
theorem abs_roundWith_le_of_abs_le {F : DekkerFormat} {intRound : ℝ → ℤ}
    (h : IsNearestIntRound intRound) (hsym : IsSymmetricIntRound intRound) {x y : ℝ}
    (hxy : |x| ≤ |y|) : |F.roundWith intRound x| ≤ |F.roundWith intRound y| :=
  abs_optimalRound_le_of_abs_le (isOptimalRound_roundWith h) (F.roundWith_neg hsym) hxy

/-- Default round-to-nearest-even `F.rn` is optimal on `F.dekkerSet`. -/
theorem isOptimalRound_rn (F : DekkerFormat) : IsOptimalRound F.dekkerSet F.rn :=
  isOptimalRound_roundWith isNearestIntRound_roundEven

/-- Default round-to-nearest-even `F.rn` is faithful on `F.dekkerSet`. -/
theorem isFaithfulRound_rn (F : DekkerFormat) : IsFaithfulRound F.dekkerSet F.rn :=
  F.isOptimalRound_rn.isFaithfulRound

/-- Default round-to-nearest-even `F.rn` is tie-consistent with `FloatingPoint.roundEven`. -/
theorem isConsistentOptimalRound_rn (F : DekkerFormat) :
    IsConsistentOptimalRound F FloatingPoint.roundEven F.rn :=
  isConsistentOptimalRound_roundWith isNearestIntRound_roundEven

/-- Every output of `F.rn` belongs to `F.dekkerSet`. -/
theorem rn_mem_dekkerSet (F : DekkerFormat) (x : ℝ) : F.rn x ∈ F.dekkerSet :=
  F.isOptimalRound_rn.mem x

/-- `F.rn` fixes every element of `F.dekkerSet`. -/
theorem rn_eq_self {F : DekkerFormat} {x : ℝ} (hx : x ∈ F.dekkerSet) : F.rn x = x :=
  F.isOptimalRound_rn.eq_self hx

@[simp, grind =] theorem rn_idem (F : DekkerFormat) (x : ℝ) : F.rn (F.rn x) = F.rn x :=
  F.isOptimalRound_rn.idem x

/-- `F.rn` is monotone on `ℝ`. -/
theorem rn_mono (F : DekkerFormat) : Monotone F.rn := F.isOptimalRound_rn.mono

/-- Magnitude monotonicity `|x| ≤ |y| → |F.rn x| ≤ |F.rn y|` for `F.rn`. -/
theorem abs_rn_le_of_abs_le (F : DekkerFormat) {x y : ℝ} (hxy : |x| ≤ |y|) : |F.rn x| ≤ |F.rn y| :=
  abs_optimalRound_le_of_abs_le F.isOptimalRound_rn F.rn_neg hxy

/-- Positive overflow clipping `F.maxVal ≤ x → F.rn x = F.maxVal`. -/
theorem rn_eq_maxVal_of_le {F : DekkerFormat} {x : ℝ} (hx : F.maxVal ≤ x) : F.rn x = F.maxVal :=
  F.isOptimalRound_rn.eq_maxVal_of_le hx

/-- Negative overflow clipping `x ≤ -F.maxVal → F.rn x = -F.maxVal`. -/
theorem rn_eq_neg_maxVal_of_le {F : DekkerFormat} {x : ℝ} (hx : x ≤ -F.maxVal) :
    F.rn x = -F.maxVal := F.isOptimalRound_rn.eq_neg_maxVal_of_le hx

end DekkerFormat

/-- Under optimal rounding without overflow, any representation `r` of `fl z_tilde` has integer
mantissa minimizing distance to `z_tilde / β ^ r.exp` over all integers `k : ℤ` (no global
tie-breaking consistency hypothesis required). -/
theorem abs_mant_sub_div_le_int {F : DekkerFormat} {fl : ℝ → ℝ}
    (hfl : IsOptimalRound F.dekkerSet fl) {z_tilde : ℝ} (hovf : |z_tilde| ≤ F.maxVal)
    (r : DekkerRepr F) (hr : r.toReal = fl z_tilde) (k : ℤ) :
    |(r.mant : ℝ) - z_tilde / (F.base : ℝ) ^ r.exp| ≤
      |(k : ℝ) - z_tilde / (F.base : ℝ) ^ r.exp| := by
  set e : ℤ := r.exp
  have hbe_pos : (0 : ℝ) < (F.base : ℝ) ^ e := zpow_pos F.base_pos e
  set ζ : ℝ := z_tilde / (F.base : ℝ) ^ e
  have hz_eq : z_tilde = ζ * (F.base : ℝ) ^ e := (div_mul_cancel₀ z_tilde hbe_pos.ne').symm
  have hdist_of_mem : ∀ m : ℤ, (m : ℝ) * (F.base : ℝ) ^ e ∈ F.dekkerSet →
      |(r.mant : ℝ) - ζ| ≤ |(m : ℝ) - ζ| := by
    intro m hm_mem
    have hdist := hfl.abs_sub_le z_tilde hm_mem
    rwa [← hr, r.toReal_def, hz_eq, ← sub_mul, ← sub_mul, abs_mul, abs_mul, abs_of_pos hbe_pos,
      mul_le_mul_iff_left₀ hbe_pos] at hdist
  have hbound : ∀ (B : ℤ), |ζ| ≤ (B : ℝ) →
      (∀ m : ℤ, |m| ≤ B → (m : ℝ) * (F.base : ℝ) ^ e ∈ F.dekkerSet) →
      |(r.mant : ℝ) - ζ| ≤ |(k : ℝ) - ζ| := by
    intro B hζ_B hmem_B
    have hB_nn : 0 ≤ B := by
      have : (0 : ℝ) ≤ (B : ℝ) := le_trans (abs_nonneg ζ) hζ_B
      exact_mod_cast this
    rcases le_or_gt |k| B with hk_le | hk_gt
    · exact hdist_of_mem k (hmem_B k hk_le)
    · rcases lt_abs.mp hk_gt with hpos | hneg
      · have hB_mem := hmem_B B (by rw [abs_of_nonneg hB_nn])
        have hle_k : |(B : ℝ) - ζ| ≤ |(k : ℝ) - ζ| := by
          have h1 : ζ ≤ (B : ℝ) := (abs_le.mp hζ_B).2
          have h2 : (B : ℝ) < (k : ℝ) := by exact_mod_cast hpos
          rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
        exact le_trans (hdist_of_mem B hB_mem) hle_k
      · have hnB_mem := hmem_B (-B) (by rw [abs_neg, abs_of_nonneg hB_nn])
        have hle_k : |((-B : ℤ) : ℝ) - ζ| ≤ |(k : ℝ) - ζ| := by
          have h1 : -(B : ℝ) ≤ ζ := (abs_le.mp hζ_B).1
          have h2 : (k : ℝ) < -(B : ℝ) := by exact_mod_cast (by omega : k < -B)
          push_cast
          rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
        exact le_trans (hdist_of_mem (-B) hnB_mem) hle_k
  rcases r.exp_le_emax.lt_or_eq with he_lt | he_eq
  · have hζ_abs : |ζ| ≤ (F.mantBound : ℝ) := by
      by_contra hgt; push Not at hgt
      rcases lt_abs.mp hgt with hpos | hneg
      · have hM_mem := F.int_mul_zpow_mem_dekkerSet_of_le_mantBound
          (by rw [abs_of_pos F.mantBound_pos]) r.emin_le_exp he_lt
        have hdist := hdist_of_mem F.mantBound hM_mem
        have hrm : (r.mant : ℝ) ≤ (F.mantBound : ℝ) - 1 := by
          exact_mod_cast le_trans (le_abs_self r.mant) r.abs_mant_le_pred
        rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)] at hdist; linarith
      · have hM_mem := F.int_mul_zpow_mem_dekkerSet_of_le_mantBound
          (by rw [abs_neg, abs_of_pos F.mantBound_pos]) r.emin_le_exp he_lt
        have hdist := hdist_of_mem (-F.mantBound) hM_mem
        have hrm : -((F.mantBound : ℝ) - 1) ≤ (r.mant : ℝ) := by
          have := neg_le_abs r.mant; have := r.abs_mant_le_pred
          exact_mod_cast (show -(F.mantBound - 1) ≤ r.mant by omega)
        push_cast at hdist
        rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)] at hdist; linarith
    exact hbound F.mantBound hζ_abs fun m hm ↦
      F.int_mul_zpow_mem_dekkerSet_of_le_mantBound hm r.emin_le_exp he_lt
  · have hζ_abs : |ζ| ≤ ((F.mantBound - 1 : ℤ) : ℝ) := by
      rw [abs_div, abs_of_pos hbe_pos, div_le_iff₀ hbe_pos]
      simpa [e, he_eq, F.maxVal_def] using hovf
    exact hbound (F.mantBound - 1) hζ_abs fun m hm ↦
      int_mul_zpow_mem_of_lt (lt_of_le_of_lt hm (sub_one_lt _)) r.emin_le_exp r.exp_le_emax

/-- Under optimal rounding without overflow, any representation `r` of `fl z_tilde` satisfies
`|(r.mant : ℝ) - z_tilde / β ^ r.exp| ≤ 1 / 2`. -/
theorem abs_mant_sub_div_le_half {F : DekkerFormat} {fl : ℝ → ℝ}
    (hfl : IsOptimalRound F.dekkerSet fl) {z_tilde : ℝ} (hovf : |z_tilde| ≤ F.maxVal)
    (r : DekkerRepr F) (hr : r.toReal = fl z_tilde) :
    |(r.mant : ℝ) - z_tilde / (F.base : ℝ) ^ r.exp| ≤ 1 / 2 :=
  (abs_mant_sub_div_le_int hfl hovf r hr (FloatingPoint.roundEven _)).trans
    (isNearestIntRound_roundEven.abs_sub_le_half _)

/-- Reduction of floating-point optimal rounding to integer mantissa rounding: for any in-range
`z_tilde` (`|z_tilde| ≤ F.maxVal`) and any representation `r : DekkerRepr F` of `fl z_tilde`,
`r.mant = intRound (z_tilde / β ^ r.exp)`. -/
theorem mant_eq_intRound_of_no_overflow {F : DekkerFormat} {intRound : ℝ → ℤ} {fl : ℝ → ℝ}
    (hfl : IsConsistentOptimalRound F intRound fl) {z_tilde : ℝ} (hovf : |z_tilde| ≤ F.maxVal)
    (r : DekkerRepr F) (hr : r.toReal = fl z_tilde) :
    r.mant = intRound (z_tilde / (F.base : ℝ) ^ r.exp) := by
  obtain ⟨hopt, hint, htie⟩ := hfl
  set ζ : ℝ := z_tilde / (F.base : ℝ) ^ r.exp
  set m₀ : ℤ := intRound ζ
  have hle_m₀ : |(r.mant : ℝ) - ζ| ≤ |(m₀ : ℝ) - ζ| :=
    abs_mant_sub_div_le_int hopt hovf r hr m₀
  have hhalf_m₀ : |(m₀ : ℝ) - ζ| ≤ 1 / 2 := hint.abs_sub_le_half ζ
  by_contra hne
  have h1 : (1 : ℝ) ≤ |(r.mant : ℝ) - (m₀ : ℝ)| := by
    simpa [Int.cast_abs] using
      (show ((1 : ℤ) : ℝ) ≤ (|r.mant - m₀| : ℝ) by
        exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hne))
  have htri : |(r.mant : ℝ) - (m₀ : ℝ)| ≤ |(r.mant : ℝ) - ζ| + |(m₀ : ℝ) - ζ| := by
    simpa [sub_eq_add_neg, add_assoc] using abs_sub ((r.mant : ℝ) - ζ) ((m₀ : ℝ) - ζ)
  exact hne (htie z_tilde r hovf hr (by linarith) (by linarith)).symm

/-- Integer-mantissa reduction specialized to `F.roundWith intRound`. -/
theorem mant_eq_intRound_roundWith {F : DekkerFormat} {intRound : ℝ → ℤ}
    (h : IsNearestIntRound intRound) {z_tilde : ℝ} (hovf : |z_tilde| ≤ F.maxVal)
    (r : DekkerRepr F) (hr : r.toReal = F.roundWith intRound z_tilde) :
    r.mant = intRound (z_tilde / (F.base : ℝ) ^ r.exp) :=
  mant_eq_intRound_of_no_overflow (isConsistentOptimalRound_roundWith h) hovf r hr

/-- Integer-mantissa reduction specialized to default ties-to-even rounding `F.rn`. -/
theorem mant_eq_roundEven_rn {F : DekkerFormat} {z_tilde : ℝ} (hovf : |z_tilde| ≤ F.maxVal)
    (r : DekkerRepr F) (hr : r.toReal = F.rn z_tilde) :
    r.mant = FloatingPoint.roundEven (z_tilde / (F.base : ℝ) ^ r.exp) :=
  mant_eq_intRound_roundWith isNearestIntRound_roundEven hovf r hr

/-! ### Preparatory results on floating-point addition -/

/-- Upper exponent bound for rounded sums under faithful rounding: if `ry.exp ≤ rx.exp`, then
`fl (rx.toReal + ry.toReal)` admits a representation in `F` with exponent at most `rx.exp + 1`. -/
theorem IsFaithfulRound.exists_repr_exp_le_add_one {F : DekkerFormat} {fl : ℝ → ℝ}
    (hfl : IsFaithfulRound F.dekkerSet fl) (rx ry : DekkerRepr F) (hexp : ry.exp ≤ rx.exp) :
    ∃ rz : DekkerRepr F, rz.exp ≤ rx.exp + 1 ∧ rz.toReal = fl (rx.toReal + ry.toReal) := by
  rcases rx.exp_le_emax.lt_or_eq with hlt | heq
  · set B : DekkerRepr F :=
      { mant := F.mantBound - 1, exp := rx.exp + 1
        abs_mant_lt := by have := F.one_lt_mantBound; exact abs_lt.mpr ⟨by omega, by omega⟩
        emin_le_exp := by have := rx.emin_le_exp; omega, exp_le_emax := by omega }
    have hbx_pos : (0 : ℝ) < (F.base : ℝ) ^ rx.exp := zpow_pos F.base_pos rx.exp
    have hM_nn : (0 : ℝ) ≤ ((F.mantBound - 1 : ℤ) : ℝ) := by
      have := F.one_lt_mantBound; exact_mod_cast (show (0 : ℤ) ≤ F.mantBound - 1 by omega)
    have hx_le : |rx.toReal| ≤ ((F.mantBound - 1 : ℤ) : ℝ) * (F.base : ℝ) ^ rx.exp := by
      rw [rx.abs_toReal]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast rx.abs_mant_le_pred)
        hbx_pos.le
    have hy_le : |ry.toReal| ≤ ((F.mantBound - 1 : ℤ) : ℝ) * (F.base : ℝ) ^ rx.exp := by
      rw [ry.abs_toReal]
      calc (|ry.mant| : ℝ) * (F.base : ℝ) ^ ry.exp
          ≤ ((F.mantBound - 1 : ℤ) : ℝ) * (F.base : ℝ) ^ ry.exp :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast ry.abs_mant_le_pred)
              (zpow_pos F.base_pos ry.exp).le
        _ ≤ ((F.mantBound - 1 : ℤ) : ℝ) * (F.base : ℝ) ^ rx.exp :=
            mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ F.one_lt_base_real.le hexp) hM_nn
    have hsum_abs : |rx.toReal + ry.toReal| ≤ B.toReal := by
      calc |rx.toReal + ry.toReal| ≤ |rx.toReal| + |ry.toReal| := abs_add_le _ _
        _ ≤ 2 * (((F.mantBound - 1 : ℤ) : ℝ) * (F.base : ℝ) ^ rx.exp) := by linarith
        _ ≤ (F.base : ℝ) * (((F.mantBound - 1 : ℤ) : ℝ) * (F.base : ℝ) ^ rx.exp) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast F.two_le_base)
              (mul_nonneg hM_nn hbx_pos.le)
        _ = B.toReal := by rw [B.toReal_def, zpow_add_one₀ F.base_pos.ne']; ring
    obtain ⟨hlo_sum, hhi_sum⟩ := abs_le.mp hsum_abs
    have hfl_lo : -B.toReal ≤ fl (rx.toReal + ry.toReal) :=
      hfl.ge_of_mem (B.toReal_neg ▸ toReal_mem_dekkerSet B.neg) hlo_sum
    have hfl_hi : fl (rx.toReal + ry.toReal) ≤ B.toReal :=
      hfl.le_of_mem (toReal_mem_dekkerSet B) hhi_sum
    have hfl_lt : |fl (rx.toReal + ry.toReal)| <
        (F.mantBound : ℝ) * (F.base : ℝ) ^ (rx.exp + 1) := by
      refine lt_of_le_of_lt (abs_le.mpr ⟨hfl_lo, hfl_hi⟩) ?_
      rw [B.toReal_def]
      exact mul_lt_mul_of_pos_right (by exact_mod_cast sub_one_lt F.mantBound)
        (zpow_pos F.base_pos (rx.exp + 1))
    exact F.exists_repr_exp_le_of_abs_lt (hfl.mem _) (by have := rx.emin_le_exp; omega) hfl_lt
  · obtain ⟨rz, hrz⟩ := F.mem_dekkerSet_iff.mp (hfl.mem (rx.toReal + ry.toReal))
    exact ⟨rz, by have := rz.exp_le_emax; omega, hrz⟩

/-- Upper exponent bound for rounded sums under optimal rounding: if `ry.exp ≤ rx.exp`, then
`fl (rx.toReal + ry.toReal)` admits a representation in `F` with exponent at most `rx.exp + 1`. -/
theorem exists_repr_exp_le_add_one {F : DekkerFormat} {fl : ℝ → ℝ}
    (hfl : IsOptimalRound F.dekkerSet fl) (rx ry : DekkerRepr F) (hexp : ry.exp ≤ rx.exp) :
    ∃ rz : DekkerRepr F, rz.exp ≤ rx.exp + 1 ∧ rz.toReal = fl (rx.toReal + ry.toReal) :=
  hfl.isFaithfulRound.exists_repr_exp_le_add_one rx ry hexp

/-- Exact left recovery after exact floating-point addition: if `y ∈ F.dekkerSet` and
`fl (x + y) = x + y`, then `fl (fl (x + y) - x) = fl (x + y) - x`. -/
theorem flSub_exact_left_of_flAdd_exact {F : DekkerFormat} {fl : ℝ → ℝ}
    (hfl : IsFaithfulRound F.dekkerSet fl) {x y : ℝ} (hy : y ∈ F.dekkerSet)
    (hz : fl (x + y) = x + y) : fl (fl (x + y) - x) = fl (x + y) - x := by
  have hsub : fl (x + y) - x = y := by linarith
  rw [hsub]; exact hfl.eq_self hy

/-- Exact right recovery after exact floating-point addition: if `x ∈ F.dekkerSet` and
`fl (x + y) = x + y`, then `fl (fl (x + y) - y) = fl (x + y) - y`. -/
theorem flSub_exact_right_of_flAdd_exact {F : DekkerFormat} {fl : ℝ → ℝ}
    (hfl : IsFaithfulRound F.dekkerSet fl) {x y : ℝ} (hx : x ∈ F.dekkerSet)
    (hz : fl (x + y) = x + y) : fl (fl (x + y) - y) = fl (x + y) - y := by
  have hsub : fl (x + y) - y = x := by linarith
  rw [hsub]; exact hfl.eq_self hx

/-- Exactness of floating-point addition when the output exponent does not exceed either input
exponent and no overflow occurs (`|rx.toReal + ry.toReal| ≤ F.maxVal`). -/
theorem flAdd_exact_of_exp_le_min {F : DekkerFormat} {fl : ℝ → ℝ}
    (hfl : IsFaithfulRound F.dekkerSet fl) (rx ry rz : DekkerRepr F)
    (hovf : |rx.toReal + ry.toReal| ≤ F.maxVal) (hrz : rz.toReal = fl (rx.toReal + ry.toReal))
    (hexp : rz.exp ≤ min rx.exp ry.exp) :
    fl (rx.toReal + ry.toReal) = rx.toReal + ry.toReal := by
  obtain ⟨hez_x, hez_y⟩ := le_min_iff.mp hexp
  lift rx.exp - rz.exp to ℕ using sub_nonneg.mpr hez_x with kx hkx
  lift ry.exp - rz.exp to ℕ using sub_nonneg.mpr hez_y with ky hky
  set ζ : ℤ := rx.mant * (F.base : ℤ) ^ kx + ry.mant * (F.base : ℤ) ^ ky
  have hbz_pos : (0 : ℝ) < (F.base : ℝ) ^ rz.exp := zpow_pos F.base_pos rz.exp
  have hsum_eq : rx.toReal + ry.toReal = (ζ : ℝ) * (F.base : ℝ) ^ rz.exp := by
    rw [rx.toReal_def, ry.toReal_def, show rx.exp = (kx : ℤ) + rz.exp by omega,
      show ry.exp = (ky : ℤ) + rz.exp by omega, zpow_add₀ F.base_pos.ne',
      zpow_add₀ F.base_pos.ne', zpow_natCast, zpow_natCast]
    simp [ζ, add_mul, mul_assoc]
  have hζ_lt : |ζ| < F.mantBound := by
    by_contra hge; push Not at hge
    have hez_lt : rz.exp < F.emax := by
      rcases rz.exp_le_emax.lt_or_eq with hlt | heq
      · exact hlt
      · exfalso
        have h1 : (F.mantBound : ℝ) * (F.base : ℝ) ^ F.emax ≤ |rx.toReal + ry.toReal| := by
          rw [hsum_eq, heq, abs_mul, ← Int.cast_abs, abs_of_pos (zpow_pos F.base_pos F.emax)]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hge) (zpow_pos F.base_pos F.emax).le
        linarith [F.maxVal_lt_mantBound_mul_zpow_emax]
    have hrz_abs_lt : |rz.toReal| < (F.mantBound : ℝ) * (F.base : ℝ) ^ rz.exp := by
      rw [rz.abs_toReal]; exact mul_lt_mul_of_pos_right (by exact_mod_cast rz.abs_mant_lt) hbz_pos
    rcases le_abs.mp hge with hpos | hneg
    · have hM_mem := F.int_mul_zpow_mem_dekkerSet_of_le_mantBound
        (by rw [abs_of_pos F.mantBound_pos]) rz.emin_le_exp hez_lt
      have hM_le : (F.mantBound : ℝ) * (F.base : ℝ) ^ rz.exp ≤ rx.toReal + ry.toReal := by
        rw [hsum_eq]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hpos) hbz_pos.le
      linarith [hrz ▸ hfl.ge_of_mem hM_mem hM_le, le_abs_self rz.toReal]
    · have hM_mem := F.int_mul_zpow_mem_dekkerSet_of_le_mantBound
        (by rw [abs_neg, abs_of_pos F.mantBound_pos]) rz.emin_le_exp hez_lt
      have hM_ge : rx.toReal + ry.toReal ≤ ((-F.mantBound : ℤ) : ℝ) * (F.base : ℝ) ^ rz.exp := by
        rw [hsum_eq]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : ζ ≤ -F.mantBound))
          hbz_pos.le
      have hneg_lt : ((-F.mantBound : ℤ) : ℝ) * (F.base : ℝ) ^ rz.exp < rz.toReal := by
        have := neg_le_abs rz.toReal; push_cast; linarith
      linarith [hrz ▸ hfl.le_of_mem hM_mem hM_ge]
  exact hfl.eq_self (hsum_eq ▸ int_mul_zpow_mem_of_lt hζ_lt rz.emin_le_exp rz.exp_le_emax)

/-- Exactness of floating-point addition when the rounded sum admits a representation at the
minimal exponent `F.emin` (no separate non-overflow assumption required). -/
theorem flAdd_exact_of_exp_emin {F : DekkerFormat} {fl : ℝ → ℝ}
    (hfl : IsFaithfulRound F.dekkerSet fl) (rx ry rz : DekkerRepr F)
    (hrz : rz.toReal = fl (rx.toReal + ry.toReal)) (hemin : rz.exp = F.emin) :
    fl (rx.toReal + ry.toReal) = rx.toReal + ry.toReal := by
  have hovf : |rx.toReal + ry.toReal| ≤ F.maxVal := by
    by_contra hgt; push Not at hgt
    have habs_fl : |rz.toReal| = F.maxVal := by
      rw [hrz]
      rcases lt_abs.mp hgt with hpos | hneg
      · rw [hfl.eq_maxVal_of_le hpos.le, abs_of_pos F.maxVal_pos]
      · rw [hfl.eq_neg_maxVal_of_le (by linarith), abs_neg, abs_of_pos F.maxVal_pos]
    have hlt_max : |rz.toReal| < F.maxVal := by
      rw [rz.abs_toReal, hemin, F.maxVal_def]
      calc (|rz.mant| : ℝ) * (F.base : ℝ) ^ F.emin
          ≤ ((F.mantBound - 1 : ℤ) : ℝ) * (F.base : ℝ) ^ F.emin :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast rz.abs_mant_le_pred)
              (zpow_pos F.base_pos F.emin).le
        _ < ((F.mantBound - 1 : ℤ) : ℝ) * (F.base : ℝ) ^ F.emax :=
            mul_lt_mul_of_pos_left (zpow_lt_zpow_right₀ F.one_lt_base_real F.emin_lt_emax)
              (by have := F.one_lt_mantBound
                  exact_mod_cast (show (0 : ℤ) < F.mantBound - 1 by omega))
    linarith
  exact flAdd_exact_of_exp_le_min hfl rx ry rz hovf hrz
    (hemin ▸ le_min rx.emin_le_exp ry.emin_le_exp)

/-- Exactness of floating-point addition whenever the rounded sum belongs to `F.nonNormalSet`
(either `0` or a subnormal number). -/
theorem flAdd_exact_of_mem_nonNormalSet {F : DekkerFormat} {fl : ℝ → ℝ}
    (hfl : IsFaithfulRound F.dekkerSet fl) {x y : ℝ} (hx : x ∈ F.dekkerSet)
    (hy : y ∈ F.dekkerSet) (hnon : fl (x + y) ∈ F.nonNormalSet) : fl (x + y) = x + y := by
  rcases F.mem_dekkerSet_iff.mp hx with ⟨rx, rfl⟩
  rcases F.mem_dekkerSet_iff.mp hy with ⟨ry, rfl⟩
  obtain ⟨m, hm, hval⟩ := F.mem_nonNormalSet_iff.mp hnon
  let rz : DekkerRepr F :=
    ⟨m, F.emin, lt_trans hm F.normalLower_lt_mantBound, le_rfl, F.emin_le_emax⟩
  exact flAdd_exact_of_exp_emin hfl rx ry rz ((DekkerRepr.toReal_mk ..).trans hval.symm) rfl

/-- Exactness of floating-point addition whenever the rounded sum `fl (x + y)` is subnormal. -/
theorem flAdd_exact_of_isSubnormal {F : DekkerFormat} {fl : ℝ → ℝ}
    (hfl : IsFaithfulRound F.dekkerSet fl) {x y : ℝ} (hx : x ∈ F.dekkerSet)
    (hy : y ∈ F.dekkerSet) (hsub : F.IsSubnormal (fl (x + y))) : fl (x + y) = x + y := by
  have h := (F.isSubnormal_iff _).mp hsub
  exact flAdd_exact_of_mem_nonNormalSet hfl hx hy
    ((F.mem_dekkerSet_and_not_exists_isNormal_iff _).mp ⟨h.2.1, h.2.2⟩)

end Papers.arxiv_2602_19452
