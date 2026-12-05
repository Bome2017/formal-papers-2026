module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuxin Zhao, Han Huang, Fangji Fu, Zhifeng
   Hao, "Generalizing Unit Commitment Problem Solving via SAT-based Decoupling",
   arXiv:2604.16489, https://arxiv.org/abs/2604.16489. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Fin

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fixed-Point Binary Representation and Lexicographic Order

This module formalizes the `(n, m)`-bit fixed-point binary representation (`eq:variable-encoding`,
`main.tex:445-450`) and proves its exact equivalence with MSB-first lexicographic comparison
(`eq:compare-tseitin-1`, `main.tex:454-457`).

## Main definitions

- `Papers.arxiv_2604_16489.fixedPointNat`: unsigned big-endian integer value of an `L`-bit vector.
- `Papers.arxiv_2604_16489.fixedPointVal`: fixed-point real value
  `∑_{i=1}^{n+m} 2^{n - i} p_i` (`eq:variable-encoding`).
- `Papers.arxiv_2604_16489.bitsOfNat`: canonical `L`-bit big-endian binary encoding of `k < 2^L`.
- `Papers.arxiv_2604_16489.LexGt`: MSB-first strict lexicographic comparison formula
  (`eq:compare-tseitin-1`).

## Main results

- `Papers.arxiv_2604_16489.fixedPointVal_eq_div`:
  `fixedPointVal n m p = (fixedPointNat p : ℝ) / 2 ^ m`.
- `Papers.arxiv_2604_16489.fixedPointNat_lt_two_pow` and `fixedPointVal_lt_two_pow`: exact range
  bounds.
- `Papers.arxiv_2604_16489.fixedPointNat_bitsOfNat` and `fixedPointNat_injective`: bijection
  between `Fin L → Bool` and `{k : ℕ // k < 2 ^ L}`.
- `Papers.arxiv_2604_16489.fixedPointVal_gt_iff_lexGt`: exact order isomorphism between
  fixed-point value comparison `X > Y` and Formula `eq:compare-tseitin-1`.
-/

public section

namespace Papers.arxiv_2604_16489

/-- Unsigned big-endian integer value `∑_{i=0}^{L-1} 2^{L - 1 - i} p_i` of a bit vector
`p : Fin L → Bool` (where index `0` is the most significant bit `p_1`). -/
def fixedPointNat {L : ℕ} (p : Fin L → Bool) : ℕ :=
  ∑ i : Fin L, if p i then 2 ^ (L - 1 - i.val) else 0

/-- Fixed-point real value `∑_{i=1}^{n+m} 2^{n - i} p_i` (`eq:variable-encoding`,
`main.tex:447-449`) with `n` integer bits and `m` fractional bits, indexed MSB-first. -/
noncomputable def fixedPointVal (n m : ℕ) (p : Fin (n + m) → Bool) : ℝ :=
  ∑ i : Fin (n + m),
    (2 : ℝ) ^ ((n : ℤ) - ((i.val : ℤ) + 1)) * (if p i then (1 : ℝ) else 0)

/-- Big-endian `L`-bit binary representation of a natural number `k` (exact for `k < 2 ^ L`). -/
def bitsOfNat (L k : ℕ) : Fin L → Bool :=
  fun i => k.testBit (L - 1 - i.val)

/-- MSB-first strict lexicographic comparison predicate (`eq:compare-tseitin-1`, `main.tex:456`):
there exists a bit position `i` where `x i = true`, `y i = false`, and all more significant bits
`j < i` agree. -/
def LexGt {L : ℕ} (x y : Fin L → Bool) : Prop :=
  ∃ i : Fin L, (x i = true ∧ y i = false) ∧ ∀ j : Fin L, j < i → x j = y j

/-- Characterization of `LexGt` by the first differing MSB position. -/
theorem lexGt_iff {L : ℕ} (x y : Fin L → Bool) :
    LexGt x y ↔ ∃ i : Fin L, (x i = true ∧ y i = false) ∧ ∀ j : Fin L, j < i → x j = y j :=
  Iff.rfl

/-- `fixedPointNat` on `L = 0` is `0`. -/
@[simp] theorem fixedPointNat_zero_len (p : Fin 0 → Bool) : fixedPointNat p = 0 := by
  simp [fixedPointNat]

/-- MSB recursion for `fixedPointNat`: splitting off the most significant bit `p 0`. -/
theorem fixedPointNat_succ {L : ℕ} (p : Fin (L + 1) → Bool) :
    fixedPointNat p =
      (if p 0 then 2 ^ L else 0) + fixedPointNat (fun i : Fin L => p i.succ) := by
  unfold fixedPointNat
  rw [Fin.sum_univ_succ]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have hsub : L + 1 - 1 - i.succ.val = L - 1 - i.val := by
    simp only [Fin.val_succ]
    omega
  rw [hsub]

/-- Every `L`-bit vector has integer value strictly less than `2 ^ L`. -/
theorem fixedPointNat_lt_two_pow {L : ℕ} (p : Fin L → Bool) :
    fixedPointNat p < 2 ^ L := by
  induction L with
  | zero => simp [fixedPointNat]
  | succ L ih =>
    rw [fixedPointNat_succ]
    have htail := ih (fun i : Fin L => p i.succ)
    cases p 0 <;> simp [pow_succ'] <;> omega

/-- Value of the all-false bit vector is `0`. -/
@[simp] theorem fixedPointNat_const_false (L : ℕ) :
    fixedPointNat (fun _ : Fin L => false) = 0 := by
  simp [fixedPointNat]

/-- Value of the all-true bit vector is `2 ^ L - 1`. -/
theorem fixedPointNat_const_true (L : ℕ) :
    fixedPointNat (fun _ : Fin L => true) = 2 ^ L - 1 := by
  induction L with
  | zero => simp [fixedPointNat]
  | succ L ih =>
    rw [fixedPointNat_succ]
    have htail : fixedPointNat (fun _ : Fin L => true) = 2 ^ L - 1 := ih
    rw [htail]
    have hpos : 1 ≤ 2 ^ L := Nat.one_le_two_pow
    simp only [↓reduceIte, pow_succ']
    omega

/-- `fixedPointNat p = 0` iff every bit of `p` is `false`. -/
theorem fixedPointNat_eq_zero_iff {L : ℕ} (p : Fin L → Bool) :
    fixedPointNat p = 0 ↔ ∀ i : Fin L, p i = false := by
  constructor
  · intro h i
    have hterm : (if p i then 2 ^ (L - 1 - i.val) else 0) = 0 := by
      have hle : (if p i then 2 ^ (L - 1 - i.val) else 0) ≤ fixedPointNat p :=
        Finset.single_le_sum (f := fun j : Fin L => if p j then 2 ^ (L - 1 - j.val) else 0)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
    cases hp : p i
    · rfl
    · simp [hp] at hterm
  · intro h
    simp [fixedPointNat, h]

/-- Scaling identity: `fixedPointVal n m p = (fixedPointNat p : ℝ) / 2 ^ m`. -/
theorem fixedPointVal_eq_div (n m : ℕ) (p : Fin (n + m) → Bool) :
    fixedPointVal n m p = (fixedPointNat p : ℝ) / (2 : ℝ) ^ m := by
  unfold fixedPointVal fixedPointNat
  rw [Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases p i
  · simp
  · simp only [↓reduceIte, mul_one, Nat.cast_pow, Nat.cast_ofNat]
    have hexp : (n : ℤ) - ((i.val : ℤ) + 1) = ((n + m - 1 - i.val : ℕ) : ℤ) - (m : ℤ) := by
      omega
    rw [hexp, zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast, zpow_natCast]

/-- Every fixed-point value encoded by `eq:variable-encoding` is nonnegative (`main.tex:450`). -/
theorem fixedPointVal_nonneg (n m : ℕ) (p : Fin (n + m) → Bool) :
    0 ≤ fixedPointVal n m p := by
  rw [fixedPointVal_eq_div]
  positivity

/-- Every `(n, m)`-bit fixed-point value is strictly below `2 ^ n`. -/
theorem fixedPointVal_lt_two_pow (n m : ℕ) (p : Fin (n + m) → Bool) :
    fixedPointVal n m p < (2 : ℝ) ^ n := by
  rw [fixedPointVal_eq_div, div_lt_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ m)]
  have hlt : (fixedPointNat p : ℝ) < ((2 ^ (n + m) : ℕ) : ℝ) := by
    exact_mod_cast fixedPointNat_lt_two_pow p
  simpa [pow_add] using hlt

/-- Every `(n, m)`-bit fixed-point value is at most `2 ^ n - 2 ^ (-m)`. -/
theorem fixedPointVal_le_max (n m : ℕ) (p : Fin (n + m) → Bool) :
    fixedPointVal n m p ≤ (2 : ℝ) ^ n - (2 : ℝ) ^ (-(m : ℤ)) := by
  rw [fixedPointVal_eq_div, zpow_neg, zpow_natCast]
  have hle : fixedPointNat p + 1 ≤ 2 ^ (n + m) := fixedPointNat_lt_two_pow p
  have hreal : (fixedPointNat p : ℝ) + 1 ≤ (2 : ℝ) ^ n * (2 : ℝ) ^ m := by
    have : ((fixedPointNat p + 1 : ℕ) : ℝ) ≤ ((2 ^ (n + m) : ℕ) : ℝ) := by exact_mod_cast hle
    simpa [pow_add] using this
  have hm : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  rw [le_sub_iff_add_le, inv_eq_one_div, ← add_div, div_le_iff₀ hm]
  linarith

/-- Fixed-point value of the all-zero vector is `0`. -/
@[simp] theorem fixedPointVal_const_false (n m : ℕ) :
    fixedPointVal n m (fun _ : Fin (n + m) => false) = 0 := by
  simp [fixedPointVal_eq_div]

/-- `fixedPointVal n m p = 0` iff every bit of `p` is `false`. -/
theorem fixedPointVal_eq_zero_iff (n m : ℕ) (p : Fin (n + m) → Bool) :
    fixedPointVal n m p = 0 ↔ ∀ i : Fin (n + m), p i = false := by
  rw [fixedPointVal_eq_div, div_eq_zero_iff]
  have hm : (2 : ℝ) ^ m ≠ 0 := by positivity
  simp [hm, fixedPointNat_eq_zero_iff]

/-- Exact characterization of integer order `fixedPointNat x > fixedPointNat y` by MSB-first
lexicographic order `LexGt x y`. -/
theorem fixedPointNat_gt_iff_lexGt {L : ℕ} (x y : Fin L → Bool) :
    fixedPointNat y < fixedPointNat x ↔ LexGt x y := by
  induction L with
  | zero =>
    simp [LexGt]
  | succ L ih =>
    rw [fixedPointNat_succ x, fixedPointNat_succ y]
    have hxTail := fixedPointNat_lt_two_pow (fun i : Fin L => x i.succ)
    have hyTail := fixedPointNat_lt_two_pow (fun i : Fin L => y i.succ)
    cases hx0 : x 0 <;> cases hy0 : y 0
    · simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
      rw [ih]
      constructor
      · rintro ⟨i, hi, hpre⟩
        refine ⟨i.succ, hi, fun j hj => ?_⟩
        refine Fin.cases ?_ (fun j' h => hpre j' (Fin.succ_lt_succ_iff.mp h)) j hj
        simp [hx0, hy0]
      · rintro ⟨i, hi, hpre⟩
        refine Fin.cases (fun hi0 _ => ?_) (fun i' hi' hpre' => ?_) i hi hpre
        · simp [hx0] at hi0
        · exact ⟨i', hi', fun j hj => hpre' j.succ (Fin.succ_lt_succ_iff.mpr hj)⟩
    · constructor
      · intro hlt
        simp only [Bool.false_eq_true, ↓reduceIte, zero_add] at hlt
        omega
      · rintro ⟨i, hi, hpre⟩
        refine Fin.cases (fun hi0 _ => ?_) (fun i' _ hpre' => ?_) i hi hpre
        · simp [hx0] at hi0
        · have h0 := hpre' 0 (Fin.succ_pos i')
          simp [hx0, hy0] at h0
    · constructor
      · intro _
        exact ⟨0, ⟨hx0, hy0⟩, fun j hj => (Fin.not_lt_zero j hj).elim⟩
      · intro _
        simp only [↓reduceIte, Bool.false_eq_true, zero_add]
        omega
    · simp only [↓reduceIte, Nat.add_lt_add_iff_left]
      rw [ih]
      constructor
      · rintro ⟨i, hi, hpre⟩
        refine ⟨i.succ, hi, fun j hj => ?_⟩
        refine Fin.cases ?_ (fun j' h => hpre j' (Fin.succ_lt_succ_iff.mp h)) j hj
        simp [hx0, hy0]
      · rintro ⟨i, hi, hpre⟩
        refine Fin.cases (fun hi0 _ => ?_) (fun i' hi' hpre' => ?_) i hi hpre
        · simp [hy0] at hi0
        · exact ⟨i', hi', fun j hj => hpre' j.succ (Fin.succ_lt_succ_iff.mpr hj)⟩

/-- Strict order on `fixedPointVal` agrees with strict order on `fixedPointNat`. -/
theorem fixedPointVal_lt_iff_nat (n m : ℕ) (x y : Fin (n + m) → Bool) :
    fixedPointVal n m x < fixedPointVal n m y ↔ fixedPointNat x < fixedPointNat y := by
  rw [fixedPointVal_eq_div, fixedPointVal_eq_div,
    div_lt_div_iff_of_pos_right (by positivity : (0 : ℝ) < (2 : ℝ) ^ m)]
  exact Nat.cast_lt

/-- Weak order on `fixedPointVal` agrees with weak order on `fixedPointNat`. -/
theorem fixedPointVal_le_iff_nat (n m : ℕ) (x y : Fin (n + m) → Bool) :
    fixedPointVal n m x ≤ fixedPointVal n m y ↔ fixedPointNat x ≤ fixedPointNat y := by
  rw [fixedPointVal_eq_div, fixedPointVal_eq_div,
    div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < (2 : ℝ) ^ m)]
  exact Nat.cast_le

/-- Exact equivalence of fixed-point strict comparison `X > Y` with Formula `eq:compare-tseitin-1`
(`main.tex:456`):
`fixedPointVal n m x > fixedPointVal n m y ↔ LexGt x y`. -/
theorem fixedPointVal_gt_iff_lexGt (n m : ℕ) (x y : Fin (n + m) → Bool) :
    fixedPointVal n m y < fixedPointVal n m x ↔ LexGt x y := by
  rw [fixedPointVal_lt_iff_nat, fixedPointNat_gt_iff_lexGt]

/-- Explicit split form of Formula `eq:compare-tseitin-1` (`main.tex:456`) for `L = k + 1 ≥ 1`:
`(x_1 ∧ ¬y_1) ∨ ∃ i ≥ 2, (x_i ∧ ¬y_i) ∧ ∀ j < i, (x_j ↔ y_j)`. -/
theorem lexGt_succ_iff {k : ℕ} (x y : Fin (k + 1) → Bool) :
    LexGt x y ↔
      (x 0 = true ∧ y 0 = false) ∨
        ∃ i : Fin k, (x i.succ = true ∧ y i.succ = false) ∧
          ∀ j : Fin (k + 1), j < i.succ → x j = y j := by
  constructor
  · rintro ⟨i, hi, hpre⟩
    refine Fin.cases (fun hi0 _ => Or.inl hi0) (fun i' hi' hpre' => Or.inr ⟨i', hi', hpre'⟩)
      i hi hpre
  · rintro (h0 | ⟨i, hi, hpre⟩)
    · exact ⟨0, h0, fun j hj => (Fin.not_lt_zero j hj).elim⟩
    · exact ⟨i.succ, hi, hpre⟩

/-- Injectivity of `fixedPointNat`. -/
theorem fixedPointNat_injective {L : ℕ} : Function.Injective (@fixedPointNat L) := by
  intro x y hxy
  funext i
  by_contra hne
  classical
  have hex : ∃ k : ℕ, ∃ hk : k < L, x ⟨k, hk⟩ ≠ y ⟨k, hk⟩ := ⟨i.val, i.isLt, hne⟩
  let m := Nat.find hex
  have hm : ∃ hk : m < L, x ⟨m, hk⟩ ≠ y ⟨m, hk⟩ := Nat.find_spec hex
  rcases hm with ⟨hmlt, hmne⟩
  have hpre : ∀ j : Fin L, j < ⟨m, hmlt⟩ → x j = y j := by
    intro j hj
    by_contra hneq
    exact Nat.find_min hex hj ⟨j.isLt, hneq⟩
  cases hx : x ⟨m, hmlt⟩ <;> cases hy : y ⟨m, hmlt⟩
  · exact hmne (by rw [hx, hy])
  · have hlt : fixedPointNat x < fixedPointNat y :=
      (fixedPointNat_gt_iff_lexGt y x).mpr
        ⟨⟨m, hmlt⟩, ⟨hy, hx⟩, fun j hj => (hpre j hj).symm⟩
    omega
  · have hlt : fixedPointNat y < fixedPointNat x :=
      (fixedPointNat_gt_iff_lexGt x y).mpr ⟨⟨m, hmlt⟩, ⟨hx, hy⟩, hpre⟩
    omega
  · exact hmne (by rw [hx, hy])

/-- Injectivity of the `(n, m)`-bit fixed-point binary representation `fixedPointVal n m`. -/
theorem fixedPointVal_injective (n m : ℕ) : Function.Injective (fixedPointVal n m) := by
  intro x y hxy
  apply fixedPointNat_injective
  have hm : (2 : ℝ) ^ m ≠ 0 := by positivity
  rw [fixedPointVal_eq_div, fixedPointVal_eq_div, div_left_inj₀ hm] at hxy
  exact_mod_cast hxy

/-- `bitsOfNat L` is a right inverse of `fixedPointNat` on `{k : ℕ | k < 2 ^ L}`. -/
theorem fixedPointNat_bitsOfNat {L k : ℕ} (hk : k < 2 ^ L) :
    fixedPointNat (bitsOfNat L k) = k := by
  induction L generalizing k with
  | zero =>
    simp only [pow_zero] at hk
    simp [fixedPointNat_zero_len]
    omega
  | succ L ih =>
    rw [fixedPointNat_succ]
    have htail : (fun i : Fin L => bitsOfNat (L + 1) k i.succ) = bitsOfNat L (k % 2 ^ L) := by
      funext i
      unfold bitsOfNat
      have hsub : L + 1 - 1 - i.succ.val = L - 1 - i.val := by
        simp only [Fin.val_succ]
        omega
      rw [hsub]
      rw [Nat.testBit_mod_two_pow]
      have hlt : L - 1 - i.val < L := by omega
      simp [hlt]
    rw [htail, ih (Nat.mod_lt k (by positivity))]
    unfold bitsOfNat
    simp only [Fin.val_zero, Nat.add_sub_cancel, Nat.sub_zero]
    rw [Nat.testBit_eq_decide_div_mod_eq]
    have hdivlt : k / 2 ^ L < 2 := by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]
      simpa [pow_succ'] using hk
    have hdivmod : k = 2 ^ L * (k / 2 ^ L) + k % 2 ^ L := (Nat.div_add_mod k (2 ^ L)).symm
    cases hq : k / 2 ^ L with
    | zero =>
      rw [hq] at hdivmod
      simp only [Nat.zero_mod, zero_ne_one, decide_false, Bool.false_eq_true, ↓reduceIte,
        zero_add, mul_zero] at hdivmod ⊢
      exact hdivmod.symm
    | succ q =>
      have hq0 : q = 0 := by omega
      subst hq0
      rw [hq] at hdivmod
      simp only [Nat.zero_add, decide_true, ↓reduceIte, mul_one] at hdivmod ⊢
      exact hdivmod.symm

/-- `bitsOfNat L` is a left inverse of `fixedPointNat`. -/
theorem bitsOfNat_fixedPointNat {L : ℕ} (p : Fin L → Bool) :
    bitsOfNat L (fixedPointNat p) = p :=
  fixedPointNat_injective (fixedPointNat_bitsOfNat (fixedPointNat_lt_two_pow p))

end Papers.arxiv_2604_16489
