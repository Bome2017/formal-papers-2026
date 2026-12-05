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

public import Papers.arxiv_2603_08929.SinglePass

/-!
# Algorithms 2 and 3: Binary Quicksort and `bsort` for Signed Integers

This module formalizes:
- Algorithm 2 (`alg:binary-quicksort`, `main.tex:232-256`): `binaryQuickSort` for unsigned and
  equally-signed two's complement integers, plus its pruned counterpart `binaryQuickSortPruned`
  (proved extensionally identical on all inputs).
- Section 3 unnumbered proof (`main.tex:262-274`): standard `binaryQuickSort` fails on mixed-sign
  two's complement integers `[x, y]` with `x < 0 ≤ y`.
- Algorithm 3 (`alg:bsort-signed`, `main.tex:284-308`): `bsortSigned` for arbitrary signed two's
  complement integers of word width `w ≥ 1`, plus the paper's tracing examples (Figures 1 and 2).

## Main definitions

- `Papers.arxiv_2603_08929.orderDir`: ascending (`≤`) or descending (`≥`) order relation.
- `Papers.arxiv_2603_08929.SortedIn`: pairwise sortedness on a half-open array slice `[ps, pe)`.
- `Papers.arxiv_2603_08929.binaryQuickSort`: Algorithm 2 (`alg:binary-quicksort`).
- `Papers.arxiv_2603_08929.binaryQuickSortPruned`: early-exit variant skipping size `≤ 1`.
- `Papers.arxiv_2603_08929.bsortUnsigned`: top-level unsigned integer binary quicksort.
- `Papers.arxiv_2603_08929.bsortSigned`: Algorithm 3 (`alg:bsort-signed`).

## Main results

- `Papers.arxiv_2603_08929.binaryQuickSort_unfold`: exact Algorithm 2 recursive equation.
- `Papers.arxiv_2603_08929.binaryQuickSortPruned_eq_binaryQuickSort`: early-exit pruning
  preserves output identically.
- `Papers.arxiv_2603_08929.bsortUnsigned_correct`: correctness for unsigned integers.
- `Papers.arxiv_2603_08929.binaryQuickSort_equally_signed_correct`: correctness of Algorithm 2
  on equally-signed two's complement integers.
- `Papers.arxiv_2603_08929.binaryQuickSort_fails_mixed_sign`: Section 3 failure proof for
  mixed-sign two's complement pairs.
- `Papers.arxiv_2603_08929.bsortSigned_correct`: correctness of Algorithm 3 (`bsortSigned`)
  for all signed `w`-bit two's complement integers (`w ≥ 1`).
-/

public section

namespace Papers.arxiv_2603_08929

/-- Direction-parameterized order relation: ascending (`x ≤ y`) when `asc = true`, and descending
(`y ≤ x`) when `asc = false`. -/
@[expose] def orderDir {α : Type*} [LE α] (asc : Bool) (x y : α) : Prop :=
  if asc then x ≤ y else y ≤ x

/-- Ascending `orderDir` reduces to `x ≤ y`. -/
@[simp] theorem orderDir_true {α : Type*} [LE α] (x y : α) :
    orderDir true x y ↔ x ≤ y := Iff.rfl

/-- Descending `orderDir` reduces to `y ≤ x`. -/
@[simp] theorem orderDir_false {α : Type*} [LE α] (x y : α) :
    orderDir false x y ↔ y ≤ x := Iff.rfl

/-- Half-open slice `[ps, pe)` of `a` is sorted with respect to relation `r`. -/
@[expose] def SortedIn {α : Type*} (r : α → α → Prop) (a : Array α) (ps pe : ℕ) : Prop :=
  ∀ i j, (hi : i < a.size) → (hj : j < a.size) → ps ≤ i → i < j → j < pe → r a[i] a[j]

/-- `SortedIn r a 0 a.size` is equivalent to `a.toList.Pairwise r`. -/
theorem sortedIn_full_iff_pairwise {α : Type*} (r : α → α → Prop) (a : Array α) :
    SortedIn r a 0 a.size ↔ a.toList.Pairwise r := by
  rw [List.pairwise_iff_getElem]
  constructor
  · intro h i j hi hj hij
    exact h i j hi hj (Nat.zero_le i) hij hj
  · intro h i j hi hj _ hij _
    exact h i j hi hj hij

/-- Merging two adjacent sorted sub-slices `[ps, k)` and `[k, pe)` given the cross-boundary
ordering invariant. -/
theorem sortedIn_split {α : Type*} {r : α → α → Prop} {a : Array α} {ps k pe : ℕ}
    (hL : SortedIn r a ps k) (hR : SortedIn r a k pe)
    (hCross : ∀ i j, (hi : i < a.size) → (hj : j < a.size) →
      ps ≤ i → i < k → k ≤ j → j < pe → r a[i] a[j]) :
    SortedIn r a ps pe := by
  intro i j hi hj hpsi hij hjpe
  by_cases hjk : j < k
  · exact hL i j hi hj hpsi hij hjk
  · by_cases hik : i < k
    · exact hCross i j hi hj hpsi hik (by omega) hjpe
    · exact hR i j hi hj (by omega) hij hjpe

/-- Value of `(1 : BitVec w) <<< b` as a natural number when `b < w`. -/
theorem bitVec_one_shiftLeft_toNat {w b : ℕ} (hb : b < w) :
    ((1 : BitVec w) <<< b).toNat = 2 ^ b := by
  have hlt : 2 ^ b < 2 ^ w := Nat.pow_lt_pow_right (by omega) hb
  simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hlt]

/-- Shifting a single-bit mask `(1 : BitVec w) <<< (b + 1)` logically right by 1 yields
`(1 : BitVec w) <<< b` whenever `b + 1 < w`. -/
theorem bitVec_one_shiftLeft_ushiftRight {w b : ℕ} (hb : b + 1 < w) :
    ((1 : BitVec w) <<< (b + 1)) >>> 1 = (1 : BitVec w) <<< b := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, bitVec_one_shiftLeft_toNat hb,
    bitVec_one_shiftLeft_toNat (by omega), Nat.shiftRight_eq_div_pow, Nat.pow_one, Nat.pow_succ]
  exact Nat.mul_div_cancel (2 ^ b) (by omega)

/-- Shifting `(1 : BitVec w)` logically right by 1 always yields `0`. -/
theorem bitVec_one_ushiftRight_eq_zero {w : ℕ} :
    ((1 : BitVec w) >>> 1) = 0 := by
  apply BitVec.eq_of_toNat_eq
  cases w with
  | zero => simp
  | succ w' =>
    have hpow : 1 < 2 ^ (w' + 1) := Nat.one_lt_two_pow (by omega)
    simp [BitVec.toNat_ushiftRight, Nat.mod_eq_of_lt hpow]

/-- A single-bit mask `(1 : BitVec w) <<< b` with `b < w` is nonzero. -/
theorem bitVec_one_shiftLeft_ne_zero {w b : ℕ} (hb : b < w) :
    ((1 : BitVec w) <<< b) ≠ 0 := by
  intro h
  have hnat := congrArg BitVec.toNat h
  rw [bitVec_one_shiftLeft_toNat hb] at hnat
  have h0 : (0 : BitVec w).toNat = 0 := rfl
  rw [h0] at hnat
  exact absurd hnat (Nat.ne_of_gt (Nat.two_pow_pos b))

/-- Lexicographical comparison of `Nat` values from their most significant differing bit. -/
private theorem nat_lt_of_msb_diff {u v b : ℕ}
    (hhi : ∀ t, b < t → u.testBit t = v.testBit t)
    (hu : u.testBit b = false) (hv : v.testBit b = true) :
    u < v := by
  have hdiv : u / 2 ^ (b + 1) = v / 2 ^ (b + 1) := by
    apply Nat.eq_of_testBit_eq
    intro t
    rw [Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]
    exact hhi (t + (b + 1)) (by omega)
  have hmod_u : u % 2 ^ (b + 1) < 2 ^ b := by
    have hbit : (u / 2 ^ b) % 2 = 0 := by
      simpa [Nat.testBit_eq_decide_div_mod_eq] using hu
    have hq : (u % 2 ^ (b + 1)) / 2 ^ b = (u / 2 ^ b) % 2 := by
      rw [Nat.pow_succ, Nat.mod_mul_right_div_self]
    have h0 : (u % 2 ^ (b + 1)) / 2 ^ b = 0 := hq.trans hbit
    have hdivmod := Nat.div_add_mod (u % 2 ^ (b + 1)) (2 ^ b)
    have hlt := Nat.mod_lt (u % 2 ^ (b + 1)) (Nat.two_pow_pos b)
    rw [h0, Nat.mul_zero, Nat.zero_add] at hdivmod
    omega
  have hmod_v : 2 ^ b ≤ v % 2 ^ (b + 1) := by
    have hbit : (v / 2 ^ b) % 2 = 1 := by
      simpa [Nat.testBit_eq_decide_div_mod_eq] using hv
    have hq : (v % 2 ^ (b + 1)) / 2 ^ b = (v / 2 ^ b) % 2 := by
      rw [Nat.pow_succ, Nat.mod_mul_right_div_self]
    have h1 : (v % 2 ^ (b + 1)) / 2 ^ b = 1 := hq.trans hbit
    have hdivmod := Nat.div_add_mod (v % 2 ^ (b + 1)) (2 ^ b)
    rw [h1, Nat.mul_one] at hdivmod
    omega
  have hu_eq := Nat.div_add_mod u (2 ^ (b + 1))
  have hv_eq := Nat.div_add_mod v (2 ^ (b + 1))
  rw [hdiv] at hu_eq
  omega

/-- If two `BitVec w` values agree on all bits strictly above `b`, with bit `b` equal to `false`
for `x` and `true` for `y`, then `x.toNat < y.toNat`. -/
theorem bitVec_toNat_lt_of_msb_diff {w b : ℕ} {x y : BitVec w}
    (hhi : ∀ t, b < t → t < w → x.getLsbD t = y.getLsbD t)
    (hx : x.getLsbD b = false) (hy : y.getLsbD b = true) :
    x.toNat < y.toNat := by
  apply nat_lt_of_msb_diff (b := b)
  · intro t hbt
    by_cases htw : t < w
    · simpa [BitVec.getLsbD] using hhi t hbt htw
    · have h1 : x.toNat.testBit t = false :=
        Nat.testBit_lt_two_pow
          (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by omega) (by omega)))
      have h2 : y.toNat.testBit t = false :=
        Nat.testBit_lt_two_pow
          (Nat.lt_of_lt_of_le y.isLt (Nat.pow_le_pow_right (by omega) (by omega)))
      rw [h1, h2]
  · simpa [BitVec.getLsbD] using hx
  · simpa [BitVec.getLsbD] using hy

/-- Two's complement signed comparison agrees with unsigned comparison on equally-signed words. -/
theorem bitVec_toInt_le_iff_toNat_le_of_msb_eq {w : ℕ} {x y : BitVec w} (h : x.msb = y.msb) :
    x.toInt ≤ y.toInt ↔ x.toNat ≤ y.toNat := by
  rw [BitVec.toInt_eq_msb_cond, BitVec.toInt_eq_msb_cond, h]
  cases y.msb <;> simp

/-- Negative two's complement words (`msb = true`) have strictly negative `toInt`. -/
theorem bitVec_toInt_lt_zero_of_msb_true {w : ℕ} {x : BitVec w} (h : x.msb = true) :
    x.toInt < 0 := by
  rw [BitVec.toInt_eq_msb_cond, h]
  simp only [↓reduceIte]
  have hlt : (x.toNat : Int) < (2 ^ w : Int) := by exact_mod_cast x.isLt
  omega

/-- Non-negative two's complement words (`msb = false`) have non-negative `toInt`. -/
theorem bitVec_toInt_nonneg_of_msb_false {w : ℕ} {x : BitVec w} (h : x.msb = false) :
    0 ≤ x.toInt := by
  rw [BitVec.toInt_eq_msb_cond, h]
  simp

/-- Equivalence between `x.msb = true` and `x.toInt < 0`. -/
theorem bitVec_msb_eq_true_iff_toInt_lt_zero {w : ℕ} {x : BitVec w} :
    x.msb = true ↔ x.toInt < 0 := by
  constructor
  · exact bitVec_toInt_lt_zero_of_msb_true
  · intro h
    cases hm : x.msb
    · exact False.elim (by have := bitVec_toInt_nonneg_of_msb_false hm; omega)
    · rfl

/-- Equivalence between `x.msb = false` and `0 ≤ x.toInt`. -/
theorem bitVec_msb_eq_false_iff_toInt_nonneg {w : ℕ} {x : BitVec w} :
    x.msb = false ↔ 0 ≤ x.toInt := by
  constructor
  · exact bitVec_toInt_nonneg_of_msb_false
  · intro h
    cases hm : x.msb
    · rfl
    · exact False.elim (by have := bitVec_toInt_lt_zero_of_msb_true hm; omega)

/-- Fuel-indexed core of Algorithm 2 (`binaryQuickSort`, `main.tex:232-256`). Since every
`m : BitVec w` satisfies `m.toNat < 2 ^ w`, running with `fuel = w` always reaches `m' = 0`
before exhausting `fuel`. -/
@[expose] def binaryQuickSortFuel {w : ℕ} :
    ℕ → Array (BitVec w) → BitVec w → ℕ → ℕ → Bool → Array (BitVec w)
  | 0, a, _, _, _, _ => a
  | fuel + 1, a, m, ps, pe, asc =>
    let res := singlePassBSort a m ps pe asc
    let m' := m >>> 1
    if m' == 0 then
      res.1
    else
      let a₁ := binaryQuickSortFuel fuel res.1 m' ps res.2 asc
      binaryQuickSortFuel fuel a₁ m' res.2 pe asc

/-- Algorithm 2 (`alg:binary-quicksort`, `main.tex:232-256`): recursive binary quicksort on
half-open slice `[ps, pe)` starting at bitmask `m` with sort direction `asc`. -/
@[expose] def binaryQuickSort {w : ℕ} (a : Array (BitVec w)) (m : BitVec w)
    (ps pe : ℕ) (asc : Bool) : Array (BitVec w) :=
  binaryQuickSortFuel w a m ps pe asc

/-- Fuel-indexed early-exit variant of Algorithm 2 that returns immediately when `pe ≤ ps + 1`. -/
@[expose] def binaryQuickSortPrunedFuel {w : ℕ} :
    ℕ → Array (BitVec w) → BitVec w → ℕ → ℕ → Bool → Array (BitVec w)
  | 0, a, _, _, _, _ => a
  | fuel + 1, a, m, ps, pe, asc =>
    if pe ≤ ps + 1 then
      a
    else
      let res := singlePassBSort a m ps pe asc
      let m' := m >>> 1
      if m' == 0 then
        res.1
      else
        let a₁ := binaryQuickSortPrunedFuel fuel res.1 m' ps res.2 asc
        binaryQuickSortPrunedFuel fuel a₁ m' res.2 pe asc

/-- Early-exit variant of Algorithm 2 (`binaryQuickSort`) returning immediately on empty or
singleton slices (`pe ≤ ps + 1`). Produces the exact same output array as `binaryQuickSort`. -/
@[expose] def binaryQuickSortPruned {w : ℕ} (a : Array (BitVec w)) (m : BitVec w)
    (ps pe : ℕ) (asc : Bool) : Array (BitVec w) :=
  binaryQuickSortPrunedFuel w a m ps pe asc

/-- Step equation for `binaryQuickSortFuel` on `fuel + 1`. -/
theorem binaryQuickSortFuel_succ {w : ℕ} (fuel : ℕ) (a : Array (BitVec w)) (m : BitVec w)
    (ps pe : ℕ) (asc : Bool) :
    binaryQuickSortFuel (fuel + 1) a m ps pe asc =
      let res := singlePassBSort a m ps pe asc
      let m' := m >>> 1
      if m' == 0 then res.1
      else
        let a₁ := binaryQuickSortFuel fuel res.1 m' ps res.2 asc
        binaryQuickSortFuel fuel a₁ m' res.2 pe asc := rfl

/-- Step equation for `binaryQuickSortPrunedFuel` on `fuel + 1`. -/
theorem binaryQuickSortPrunedFuel_succ {w : ℕ} (fuel : ℕ) (a : Array (BitVec w)) (m : BitVec w)
    (ps pe : ℕ) (asc : Bool) :
    binaryQuickSortPrunedFuel (fuel + 1) a m ps pe asc =
      if pe ≤ ps + 1 then a
      else
        let res := singlePassBSort a m ps pe asc
        let m' := m >>> 1
        if m' == 0 then res.1
        else
          let a₁ := binaryQuickSortPrunedFuel fuel res.1 m' ps res.2 asc
          binaryQuickSortPrunedFuel fuel a₁ m' res.2 pe asc := rfl

/-- With zero mask `m = 0`, `binaryQuickSortFuel` leaves `a` unchanged for any `fuel`. -/
theorem binaryQuickSortFuel_mask_zero {w : ℕ} (fuel : ℕ) (a : Array (BitVec w))
    (ps pe : ℕ) (asc : Bool) :
    binaryQuickSortFuel fuel a 0 ps pe asc = a := by
  cases fuel with
  | zero => rfl
  | succ f =>
    dsimp only [binaryQuickSortFuel]
    have h0 : ((0 : BitVec w) >>> 1 == 0) = true := by simp
    simp only [h0, ↓reduceIte]
    exact singlePassBSort_mask_zero a asc

/-- With zero mask `m = 0`, `binaryQuickSort` leaves `a` unchanged. -/
theorem binaryQuickSort_mask_zero {w : ℕ} (a : Array (BitVec w)) (ps pe : ℕ) (asc : Bool) :
    binaryQuickSort a 0 ps pe asc = a :=
  binaryQuickSortFuel_mask_zero w a ps pe asc

/-- Fuel independence of `binaryQuickSortFuel`: any two fuel bounds with `m.toNat < 2 ^ fuel`
produce the identical result. -/
theorem binaryQuickSortFuel_eq_of_lt_two_pow {w : ℕ} {fuel₁ fuel₂ : ℕ}
    (a : Array (BitVec w)) (m : BitVec w) (ps pe : ℕ) (asc : Bool)
    (h₁ : m.toNat < 2 ^ fuel₁) (h₂ : m.toNat < 2 ^ fuel₂) :
    binaryQuickSortFuel fuel₁ a m ps pe asc = binaryQuickSortFuel fuel₂ a m ps pe asc := by
  induction fuel₁ generalizing fuel₂ a m ps pe with
  | zero =>
    have hm0 : m = 0 := by
      apply BitVec.eq_of_toNat_eq
      have h0 : (0 : BitVec w).toNat = 0 := rfl
      simp only [Nat.pow_zero] at h₁
      omega
    subst hm0
    exact (binaryQuickSortFuel_mask_zero fuel₂ a ps pe asc).symm
  | succ f₁ ih =>
    cases fuel₂ with
    | zero =>
      have hm0 : m = 0 := by
        apply BitVec.eq_of_toNat_eq
        have h0 : (0 : BitVec w).toNat = 0 := rfl
        simp only [Nat.pow_zero] at h₂
        omega
      subst hm0
      exact binaryQuickSortFuel_mask_zero (f₁ + 1) a ps pe asc
    | succ f₂ =>
      dsimp only [binaryQuickSortFuel]
      split_ifs with hm'
      · rfl
      · have hdiv : (m >>> 1).toNat = m.toNat / 2 := by
          simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
        have hlt₁ : (m >>> 1).toNat < 2 ^ f₁ := by
          rw [hdiv, Nat.div_lt_iff_lt_mul (by omega)]
          simpa [Nat.pow_succ] using h₁
        have hlt₂ : (m >>> 1).toNat < 2 ^ f₂ := by
          rw [hdiv, Nat.div_lt_iff_lt_mul (by omega)]
          simpa [Nat.pow_succ] using h₂
        rw [ih _ (m >>> 1) ps _ hlt₁ hlt₂]
        exact ih _ (m >>> 1) _ pe hlt₁ hlt₂

/-- Exact recursive unfolding equation of Algorithm 2 (`alg:binary-quicksort`, `main.tex:241-253`),
holding unconditionally for all `w`, `a`, `m`, `ps`, `pe`, `asc`. -/
theorem binaryQuickSort_unfold {w : ℕ} (a : Array (BitVec w)) (m : BitVec w)
    (ps pe : ℕ) (asc : Bool) :
    binaryQuickSort a m ps pe asc =
      let res := singlePassBSort a m ps pe asc
      let m' := m >>> 1
      if m' = 0 then
        res.1
      else
        let a₁ := binaryQuickSort res.1 m' ps res.2 asc
        binaryQuickSort a₁ m' res.2 pe asc := by
  have hlt : m.toNat < 2 ^ (w + 1) :=
    Nat.lt_trans m.isLt (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self w))
  have heq : binaryQuickSort a m ps pe asc = binaryQuickSortFuel (w + 1) a m ps pe asc :=
    binaryQuickSortFuel_eq_of_lt_two_pow a m ps pe asc m.isLt hlt
  rw [heq]
  dsimp only [binaryQuickSortFuel, binaryQuickSort]
  by_cases hm' : m >>> 1 = 0
  · simp [hm']
  · simp

/-- On an empty or singleton slice (`pe ≤ ps + 1`), `binaryQuickSortFuel` leaves `a` unchanged. -/
theorem binaryQuickSortFuel_of_subsingleton {w : ℕ} (fuel : ℕ) (a : Array (BitVec w))
    (m : BitVec w) {ps pe : ℕ} (asc : Bool) (hsub : pe ≤ ps + 1) :
    binaryQuickSortFuel fuel a m ps pe asc = a := by
  induction fuel generalizing a m ps pe with
  | zero => rfl
  | succ f ih =>
    dsimp only [binaryQuickSortFuel]
    have hsp := singlePassBSort_of_subsingleton a m asc hsub
    have hbnd := singlePassBSort_subsingleton_bounds a m asc hsub
    split_ifs
    · exact hsp
    · rw [hsp, ih a (m >>> 1) hbnd.1, ih a (m >>> 1) hbnd.2]

/-- On an empty or singleton slice (`pe ≤ ps + 1`), `binaryQuickSort` leaves `a` unchanged. -/
theorem binaryQuickSort_of_subsingleton {w : ℕ} (a : Array (BitVec w)) (m : BitVec w)
    {ps pe : ℕ} (asc : Bool) (hsub : pe ≤ ps + 1) :
    binaryQuickSort a m ps pe asc = a :=
  binaryQuickSortFuel_of_subsingleton w a m asc hsub

/-- `binaryQuickSortPrunedFuel` produces the exact same output array as `binaryQuickSortFuel`. -/
theorem binaryQuickSortPrunedFuel_eq {w : ℕ} (fuel : ℕ) (a : Array (BitVec w)) (m : BitVec w)
    (ps pe : ℕ) (asc : Bool) :
    binaryQuickSortPrunedFuel fuel a m ps pe asc = binaryQuickSortFuel fuel a m ps pe asc := by
  induction fuel generalizing a m ps pe with
  | zero => rfl
  | succ f ih =>
    by_cases hsub : pe ≤ ps + 1
    · dsimp only [binaryQuickSortPrunedFuel]
      simp only [hsub, ↓reduceIte]
      exact (binaryQuickSortFuel_of_subsingleton (f + 1) a m asc hsub).symm
    · dsimp only [binaryQuickSortPrunedFuel, binaryQuickSortFuel]
      simp only [hsub, ↓reduceIte]
      split_ifs
      · rfl
      · rw [ih, ih]

/-- `binaryQuickSortPruned` produces the exact same output array as `binaryQuickSort` on every
input. -/
theorem binaryQuickSortPruned_eq_binaryQuickSort {w : ℕ} (a : Array (BitVec w)) (m : BitVec w)
    (ps pe : ℕ) (asc : Bool) :
    binaryQuickSortPruned a m ps pe asc = binaryQuickSort a m ps pe asc :=
  binaryQuickSortPrunedFuel_eq w a m ps pe asc

/-- Structural invariants of `binaryQuickSortFuel`: size preservation, invariance outside
`[ps, pe)`, and slice permutation. -/
private theorem binaryQuickSortFuel_structural {w : ℕ} (fuel : ℕ) (a : Array (BitVec w))
    (m : BitVec w) {ps pe : ℕ} (asc : Bool) (hps : ps ≤ pe) (hpe : pe ≤ a.size) :
    let out := binaryQuickSortFuel fuel a m ps pe asc
    out.size = a.size ∧
    (∀ j, (hj₁ : j < out.size) → (hj₂ : j < a.size) → (j < ps ∨ pe ≤ j) → out[j] = a[j]) ∧
    (arraySlice out ps pe).Perm (arraySlice a ps pe) := by
  induction fuel generalizing a m ps pe with
  | zero =>
    exact ⟨rfl, fun _ _ _ _ => rfl, List.Perm.refl _⟩
  | succ f ih =>
    dsimp only [binaryQuickSortFuel]
    set res := singlePassBSort a m ps pe asc
    have hsp_sz : res.1.size = a.size := singlePassBSort_size a m asc hps hpe
    have hsp_bnd : ps ≤ res.2 ∧ res.2 ≤ pe := singlePassBSort_bounds a m asc hps hpe
    have hsp_perm : (arraySlice res.1 ps pe).Perm (arraySlice a ps pe) :=
      singlePassBSort_perm_slice a m asc hps hpe
    split_ifs with hm'
    · exact ⟨hsp_sz,
        fun j hj₁ hj₂ ho => singlePassBSort_outside a m asc hps hpe hj₁ hj₂ ho, hsp_perm⟩
    · set a₁ := binaryQuickSortFuel f res.1 (m >>> 1) ps res.2 asc
      set a₂ := binaryQuickSortFuel f a₁ (m >>> 1) res.2 pe asc
      have hrec1 := ih res.1 (m >>> 1) hsp_bnd.1 (by omega)
      have hsz1 : a₁.size = res.1.size := hrec1.1
      have hout1 := hrec1.2.1
      have hperm1 : (arraySlice a₁ ps res.2).Perm (arraySlice res.1 ps res.2) := hrec1.2.2
      have hrec2 := ih a₁ (m >>> 1) hsp_bnd.2 (by omega)
      have hsz2 : a₂.size = a₁.size := hrec2.1
      have hout2 := hrec2.2.1
      have hperm2 : (arraySlice a₂ res.2 pe).Perm (arraySlice a₁ res.2 pe) := hrec2.2.2
      refine ⟨by omega, ?_, ?_⟩
      · intro j hj₁ hj₂ hcond
        have hj_a₁ : j < a₁.size := by omega
        have hj_res : j < res.1.size := by omega
        have h2 : a₂[j] = a₁[j] := hout2 j hj₁ hj_a₁ (by omega)
        have h1 : a₁[j] = res.1[j] := hout1 j hj_a₁ hj_res (by omega)
        have h0 : res.1[j] = a[j] := singlePassBSort_outside a m asc hps hpe hj_res hj₂ hcond
        exact h2.trans (h1.trans h0)
      · rw [arraySlice_append a₂ hsp_bnd.1 hsp_bnd.2]
        have hleft_eq : arraySlice a₂ ps res.2 = arraySlice a₁ ps res.2 := by
          apply arraySlice_congr (by omega) (by omega)
          intro j hj₁ hj₂ _ hlt
          exact hout2 j hj₁ hj₂ (Or.inl hlt)
        have hright_eq : arraySlice a₁ res.2 pe = arraySlice res.1 res.2 pe := by
          apply arraySlice_congr (by omega) (by omega)
          intro j hj₁ hj₂ hge _
          exact hout1 j hj₁ hj₂ (Or.inr hge)
        rw [hleft_eq]
        have hstep : (arraySlice a₁ ps res.2 ++ arraySlice a₂ res.2 pe).Perm
            (arraySlice res.1 ps res.2 ++ arraySlice res.1 res.2 pe) := by
          apply List.Perm.append hperm1
          rw [← hright_eq]
          exact hperm2
        rw [← arraySlice_append res.1 hsp_bnd.1 hsp_bnd.2] at hstep
        exact hstep.trans hsp_perm

/-- `binaryQuickSort` preserves array size. -/
theorem binaryQuickSort_size {w : ℕ} (a : Array (BitVec w)) (m : BitVec w)
    {ps pe : ℕ} (asc : Bool) (hps : ps ≤ pe) (hpe : pe ≤ a.size) :
    (binaryQuickSort a m ps pe asc).size = a.size :=
  (binaryQuickSortFuel_structural w a m asc hps hpe).1

/-- `binaryQuickSort` leaves entries outside `[ps, pe)` unchanged. -/
theorem binaryQuickSort_outside {w : ℕ} (a : Array (BitVec w)) (m : BitVec w)
    {ps pe : ℕ} (asc : Bool) (hps : ps ≤ pe) (hpe : pe ≤ a.size)
    {j : ℕ} (hj₁ : j < (binaryQuickSort a m ps pe asc).size) (hj₂ : j < a.size)
    (hout : j < ps ∨ pe ≤ j) :
    (binaryQuickSort a m ps pe asc)[j] = a[j] :=
  (binaryQuickSortFuel_structural w a m asc hps hpe).2.1 j hj₁ hj₂ hout

/-- `binaryQuickSort` permutes the slice `[ps, pe)` in-place. -/
theorem binaryQuickSort_perm_slice {w : ℕ} (a : Array (BitVec w)) (m : BitVec w)
    {ps pe : ℕ} (asc : Bool) (hps : ps ≤ pe) (hpe : pe ≤ a.size) :
    (arraySlice (binaryQuickSort a m ps pe asc) ps pe).Perm (arraySlice a ps pe) :=
  (binaryQuickSortFuel_structural w a m asc hps hpe).2.2

/-- `binaryQuickSort` produces a permutation of the entire input array. -/
theorem binaryQuickSort_perm {w : ℕ} (a : Array (BitVec w)) (m : BitVec w)
    {ps pe : ℕ} (asc : Bool) (hps : ps ≤ pe) (hpe : pe ≤ a.size) :
    (binaryQuickSort a m ps pe asc).toList.Perm a.toList := by
  let a' := binaryQuickSort a m ps pe asc
  have hsz : a'.size = a.size := binaryQuickSort_size a m asc hps hpe
  rw [← arraySlice_full a', ← arraySlice_full a, hsz]
  rw [arraySlice_append a' (Nat.zero_le pe) hpe, arraySlice_append a' (Nat.zero_le ps) hps]
  rw [arraySlice_append a (Nat.zero_le pe) hpe, arraySlice_append a (Nat.zero_le ps) hps]
  have hpre : arraySlice a' 0 ps = arraySlice a 0 ps := by
    apply arraySlice_congr (by omega) (by omega)
    intro j hj₁ hj₂ _ hlt
    exact binaryQuickSort_outside a m asc hps hpe hj₁ hj₂ (Or.inl hlt)
  have hsuf : arraySlice a' pe a.size = arraySlice a pe a.size := by
    apply arraySlice_congr (by omega) (Nat.le_refl _)
    intro j hj₁ hj₂ hge _
    exact binaryQuickSort_outside a m asc hps hpe hj₁ hj₂ (Or.inr hge)
  rw [hpre, hsuf]
  exact ((List.Perm.refl _).append (binaryQuickSort_perm_slice a m asc hps hpe)).append
    (List.Perm.refl _)

/-- Any element-wise property holding on `[ps, pe)` is preserved by `binaryQuickSort`. -/
theorem binaryQuickSort_preserves_forall {w : ℕ} (a : Array (BitVec w)) (m : BitVec w)
    {ps pe : ℕ} (asc : Bool) (hps : ps ≤ pe) (hpe : pe ≤ a.size) (P : BitVec w → Prop)
    (hP : ∀ i, (hi : i < a.size) → ps ≤ i → i < pe → P a[i]) :
    ∀ i, (hi : i < (binaryQuickSort a m ps pe asc).size) → ps ≤ i → i < pe →
      P (binaryQuickSort a m ps pe asc)[i] := by
  intro i hi hps_i hi_pe
  have hsz := binaryQuickSort_size a m asc hps hpe
  have hmem : (binaryQuickSort a m ps pe asc)[i] ∈
      arraySlice (binaryQuickSort a m ps pe asc) ps pe :=
    (mem_arraySlice_iff (by omega)).mpr ⟨i, hi, hps_i, hi_pe, rfl⟩
  have hmem0 : (binaryQuickSort a m ps pe asc)[i] ∈ arraySlice a ps pe :=
    (binaryQuickSort_perm_slice a m asc hps hpe).subset hmem
  rcases (mem_arraySlice_iff hpe).mp hmem0 with ⟨j, hj, hps_j, hj_pe, hEq⟩
  rw [← hEq]
  exact hP j hj hps_j hj_pe

/-- Core inductive sorting theorem for Algorithm 2 (`binaryQuickSort`): if all elements in
`[ps, pe)` agree on all bits strictly above `b` (`b < w`), then calling `binaryQuickSort` with
mask `m = 1 <<< b` sorts `[ps, pe)` in ascending or descending unsigned order. -/
theorem binaryQuickSort_sorted_of_highBits_eq {w b : ℕ} (hb : b < w)
    (a : Array (BitVec w)) {ps pe : ℕ} (asc : Bool) (hps : ps ≤ pe) (hpe : pe ≤ a.size)
    (hhi : ∀ i j, (hi : i < a.size) → (hj : j < a.size) →
      ps ≤ i → i < pe → ps ≤ j → j < pe →
      ∀ t, b < t → t < w → a[i].getLsbD t = a[j].getLsbD t) :
    SortedIn (fun x y => orderDir asc x.toNat y.toNat)
      (binaryQuickSort a ((1 : BitVec w) <<< b) ps pe asc) ps pe := by
  induction b generalizing a ps pe with
  | zero =>
    have hshift : ((1 : BitVec w) <<< 0) = (1 : BitVec w) := by simp
    rw [binaryQuickSort_unfold]
    simp only [hshift, bitVec_one_ushiftRight_eq_zero, ↓reduceIte]
    have hsz : (singlePassBSort a 1 ps pe asc).1.size = a.size :=
      singlePassBSort_size a 1 asc hps hpe
    have hbnd := singlePassBSort_bounds a 1 asc hps hpe
    have hpart := singlePassBSort_partition a 1 asc hps hpe
    have hpe_res : pe ≤ (singlePassBSort a 1 ps pe asc).1.size := by rw [hsz]; exact hpe
    have hhi_res : ∀ i j, (hi : i < (singlePassBSort a 1 ps pe asc).1.size) →
        (hj : j < (singlePassBSort a 1 ps pe asc).1.size) →
        ps ≤ i → i < pe → ps ≤ j → j < pe →
        ∀ t, 0 < t → t < w →
          (singlePassBSort a 1 ps pe asc).1[i].getLsbD t =
          (singlePassBSort a 1 ps pe asc).1[j].getLsbD t := by
      intro i j hi hj h1 h2 h3 h4 t ht0 htw
      have hi_mem : (singlePassBSort a 1 ps pe asc).1[i] ∈ arraySlice a ps pe :=
        (singlePassBSort_perm_slice a 1 asc hps hpe).subset
          ((mem_arraySlice_iff hpe_res).mpr ⟨i, hi, h1, h2, rfl⟩)
      have hj_mem : (singlePassBSort a 1 ps pe asc).1[j] ∈ arraySlice a ps pe :=
        (singlePassBSort_perm_slice a 1 asc hps hpe).subset
          ((mem_arraySlice_iff hpe_res).mpr ⟨j, hj, h3, h4, rfl⟩)
      rcases (mem_arraySlice_iff hpe).mp hi_mem with ⟨i', hi', h1', h2', hEqi⟩
      rcases (mem_arraySlice_iff hpe).mp hj_mem with ⟨j', hj', h3', h4', hEqj⟩
      rw [← hEqi, ← hEqj]
      exact hhi i' j' hi' hj' h1' h2' h3' h4' t ht0 htw
    have hbit_front : ∀ i, (hi : i < (singlePassBSort a 1 ps pe asc).1.size) →
        ps ≤ i → i < (singlePassBSort a 1 ps pe asc).2 →
        (singlePassBSort a 1 ps pe asc).1[i].getLsbD 0 = !asc := by
      intro i hi h1 h2
      have hp := hpart.1 i hi h1 h2
      have hiff := passesMask_one_shiftLeft_iff (singlePassBSort a 1 ps pe asc).1[i] hb asc
      rw [hshift] at hiff
      exact hiff.mp hp
    have hbit_back : ∀ i, (hi : i < (singlePassBSort a 1 ps pe asc).1.size) →
        (singlePassBSort a 1 ps pe asc).2 ≤ i → i < pe →
        (singlePassBSort a 1 ps pe asc).1[i].getLsbD 0 = asc := by
      intro i hi h1 h2
      have hp := hpart.2 i hi h1 h2
      have hiff := passesMask_one_shiftLeft_iff (singlePassBSort a 1 ps pe asc).1[i] hb asc
      rw [hshift] at hiff
      have hnot : ¬ (singlePassBSort a 1 ps pe asc).1[i].getLsbD 0 = !asc := by
        intro h
        have := hiff.mpr h
        rw [this] at hp
        exact Bool.noConfusion hp
      cases hx : (singlePassBSort a 1 ps pe asc).1[i].getLsbD 0 <;> cases asc <;> simp_all
    refine sortedIn_split (k := (singlePassBSort a 1 ps pe asc).2) ?_ ?_ ?_
    · intro i j hi hj h1 hij h2
      have heq : (singlePassBSort a 1 ps pe asc).1[i] = (singlePassBSort a 1 ps pe asc).1[j] := by
        apply BitVec.eq_of_getLsbD_eq
        intro t ht
        by_cases ht0 : t = 0
        · subst ht0
          rw [hbit_front i hi h1 (by omega), hbit_front j hj (by omega) h2]
        · exact hhi_res i j hi hj h1 (by omega) (by omega) (by omega) t (by omega) ht
      rw [heq]; cases asc <;> simp [orderDir]
    · intro i j hi hj h1 hij h2
      have heq : (singlePassBSort a 1 ps pe asc).1[i] = (singlePassBSort a 1 ps pe asc).1[j] := by
        apply BitVec.eq_of_getLsbD_eq
        intro t ht
        by_cases ht0 : t = 0
        · subst ht0
          rw [hbit_back i hi h1 (by omega), hbit_back j hj (by omega) h2]
        · exact hhi_res i j hi hj (by omega) (by omega) (by omega) h2 t (by omega) ht
      rw [heq]; cases asc <;> simp [orderDir]
    · intro i j hi hj h1 h2 h3 h4
      have hbi := hbit_front i hi h1 h2
      have hbj := hbit_back j hj h3 h4
      cases asc
      · simp only [orderDir, Bool.false_eq_true, ↓reduceIte]
        have hlt := bitVec_toNat_lt_of_msb_diff
          (fun t ht0 htw => (hhi_res i j hi hj h1 (by omega) (by omega) h4 t ht0 htw).symm)
          hbj hbi
        exact Nat.le_of_lt hlt
      · simp only [orderDir, ↓reduceIte]
        have hlt := bitVec_toNat_lt_of_msb_diff
          (fun t ht0 htw => hhi_res i j hi hj h1 (by omega) (by omega) h4 t ht0 htw)
          hbi hbj
        exact Nat.le_of_lt hlt
  | succ b ih =>
    have hb_lt : b < w := by omega
    rw [binaryQuickSort_unfold]
    have hshift : ((1 : BitVec w) <<< (b + 1)) >>> 1 = (1 : BitVec w) <<< b :=
      bitVec_one_shiftLeft_ushiftRight hb
    have hne : ((1 : BitVec w) <<< b) ≠ 0 := bitVec_one_shiftLeft_ne_zero hb_lt
    simp only [hshift, hne, ↓reduceIte]
    set m : BitVec w := (1 : BitVec w) <<< (b + 1)
    set m' : BitVec w := (1 : BitVec w) <<< b
    set res := singlePassBSort a m ps pe asc
    have hsz : res.1.size = a.size := singlePassBSort_size a m asc hps hpe
    have hbnd : ps ≤ res.2 ∧ res.2 ≤ pe := singlePassBSort_bounds a m asc hps hpe
    have hpart := singlePassBSort_partition a m asc hps hpe
    have hpe_res : pe ≤ res.1.size := by omega
    have hhi_res : ∀ i j, (hi : i < res.1.size) → (hj : j < res.1.size) →
        ps ≤ i → i < pe → ps ≤ j → j < pe →
        ∀ t, b + 1 < t → t < w → res.1[i].getLsbD t = res.1[j].getLsbD t := by
      intro i j hi hj h1 h2 h3 h4 t ht htw
      have hi_mem : res.1[i] ∈ arraySlice a ps pe :=
        (singlePassBSort_perm_slice a m asc hps hpe).subset
          ((mem_arraySlice_iff hpe_res).mpr ⟨i, hi, h1, h2, rfl⟩)
      have hj_mem : res.1[j] ∈ arraySlice a ps pe :=
        (singlePassBSort_perm_slice a m asc hps hpe).subset
          ((mem_arraySlice_iff hpe_res).mpr ⟨j, hj, h3, h4, rfl⟩)
      rcases (mem_arraySlice_iff hpe).mp hi_mem with ⟨i', hi', h1', h2', hEqi⟩
      rcases (mem_arraySlice_iff hpe).mp hj_mem with ⟨j', hj', h3', h4', hEqj⟩
      rw [← hEqi, ← hEqj]
      exact hhi i' j' hi' hj' h1' h2' h3' h4' t ht htw
    have hbit_front : ∀ i, (hi : i < res.1.size) → ps ≤ i → i < res.2 →
        res.1[i].getLsbD (b + 1) = !asc := fun i hi h1 h2 =>
      (passesMask_one_shiftLeft_iff _ hb asc).mp (hpart.1 i hi h1 h2)
    have hbit_back : ∀ i, (hi : i < res.1.size) → res.2 ≤ i → i < pe →
        res.1[i].getLsbD (b + 1) = asc := by
      intro i hi h1 h2
      have hp := hpart.2 i hi h1 h2
      have hnot : ¬ res.1[i].getLsbD (b + 1) = !asc := by
        intro h
        have := (passesMask_one_shiftLeft_iff _ hb asc).mpr h
        rw [this] at hp
        exact Bool.noConfusion hp
      cases hx : res.1[i].getLsbD (b + 1) <;> cases asc <;> simp_all
    set a₁ := binaryQuickSort res.1 m' ps res.2 asc
    have hsz₁ : a₁.size = res.1.size :=
      binaryQuickSort_size res.1 m' asc hbnd.1 (Nat.le_trans hbnd.2 hpe_res)
    have hsort₁ : SortedIn (fun x y => orderDir asc x.toNat y.toNat) a₁ ps res.2 := by
      apply ih hb_lt res.1 hbnd.1 (Nat.le_trans hbnd.2 hpe_res)
      intro i j hi hj h1 h2 h3 h4 t htb htw
      by_cases ht_eq : t = b + 1
      · subst ht_eq; rw [hbit_front i hi h1 h2, hbit_front j hj h3 h4]
      · exact hhi_res i j hi hj h1 (by omega) h3 (by omega) t (by omega) htw
    set a₂ := binaryQuickSort a₁ m' res.2 pe asc
    have hsz₂ : a₂.size = a₁.size := binaryQuickSort_size a₁ m' asc hbnd.2 (by omega)
    have hsort₂ : SortedIn (fun x y => orderDir asc x.toNat y.toNat) a₂ res.2 pe := by
      apply ih hb_lt a₁ hbnd.2 (by omega)
      intro i j hi hj h1 h2 h3 h4 t htb htw
      have hi_eq : a₁[i] = res.1[i]'(by omega) :=
        binaryQuickSort_outside res.1 m' asc hbnd.1 (by omega) hi (by omega) (Or.inr h1)
      have hj_eq : a₁[j] = res.1[j]'(by omega) :=
        binaryQuickSort_outside res.1 m' asc hbnd.1 (by omega) hj (by omega) (Or.inr h3)
      rw [hi_eq, hj_eq]
      by_cases ht_eq : t = b + 1
      · subst ht_eq; rw [hbit_back i (by omega) h1 h2, hbit_back j (by omega) h3 h4]
      · exact hhi_res i j (by omega) (by omega) (by omega) h2 (by omega) h4 t (by omega) htw
    refine sortedIn_split (k := res.2) ?_ ?_ ?_
    · intro i j hi hj h1 hij h2
      have hi_eq : a₂[i] = a₁[i]'(by omega) :=
        binaryQuickSort_outside a₁ m' asc hbnd.2 (by omega) hi (by omega) (Or.inl (by omega))
      have hj_eq : a₂[j] = a₁[j]'(by omega) :=
        binaryQuickSort_outside a₁ m' asc hbnd.2 (by omega) hj (by omega) (Or.inl h2)
      rw [hi_eq, hj_eq]
      exact hsort₁ i j (by omega) (by omega) h1 hij h2
    · exact hsort₂
    · intro i j hi hj h1 h2 h3 h4
      have hi_eq : a₂[i] = a₁[i]'(by omega) :=
        binaryQuickSort_outside a₁ m' asc hbnd.2 (by omega) hi (by omega) (Or.inl h2)
      have hi_mem : a₂[i] ∈ arraySlice res.1 ps res.2 := by
        rw [hi_eq]
        have hperm₁ : (arraySlice a₁ ps res.2).Perm (arraySlice res.1 ps res.2) :=
          binaryQuickSort_perm_slice res.1 m' asc hbnd.1 (by omega)
        exact hperm₁.subset ((mem_arraySlice_iff (by omega)).mpr ⟨i, by omega, h1, h2, rfl⟩)
      have hj_mem : a₂[j] ∈ arraySlice a₁ res.2 pe := by
        have hperm₂ : (arraySlice a₂ res.2 pe).Perm (arraySlice a₁ res.2 pe) :=
          binaryQuickSort_perm_slice a₁ m' asc hbnd.2 (by omega)
        exact hperm₂.subset ((mem_arraySlice_iff (by omega)).mpr ⟨j, hj, h3, h4, rfl⟩)
      rcases (mem_arraySlice_iff (by omega)).mp hi_mem with ⟨i', hi', h1', h2', hEqi⟩
      rcases (mem_arraySlice_iff (by omega)).mp hj_mem with ⟨j', hj', h3', h4', hEqj⟩
      have hj'_eq : a₁[j'] = res.1[j']'(by omega) :=
        binaryQuickSort_outside res.1 m' asc hbnd.1 (by omega) hj' (by omega) (Or.inr h3')
      rw [← hEqi, ← hEqj, hj'_eq]
      have hbi := hbit_front i' hi' h1' h2'
      have hbj := hbit_back j' (by omega) h3' h4'
      cases asc
      · simp only [orderDir, Bool.false_eq_true, ↓reduceIte]
        have hlt := bitVec_toNat_lt_of_msb_diff
          (fun t ht htw =>
            (hhi_res i' j' hi' (by omega) h1' (by omega) (by omega) h4' t ht htw).symm)
          hbj hbi
        exact Nat.le_of_lt hlt
      · simp only [orderDir, ↓reduceIte]
        have hlt := bitVec_toNat_lt_of_msb_diff
          (fun t ht htw => hhi_res i' j' hi' (by omega) h1' (by omega) (by omega) h4' t ht htw)
          hbi hbj
        exact Nat.le_of_lt hlt

/-- Top-level binary quicksort for unsigned `w`-bit integers (`w ≥ 1`). -/
@[expose] def bsortUnsigned {w : ℕ} (a : Array (BitVec w)) (asc : Bool) : Array (BitVec w) :=
  binaryQuickSort a ((1 : BitVec w) <<< (w - 1)) 0 a.size asc

/-- Correctness of binary quicksort (`alg:binary-quicksort`) for unsigned integers of word
width `w ≥ 1`. -/
theorem bsortUnsigned_correct {w : ℕ} (hw : 1 ≤ w) (a : Array (BitVec w)) (asc : Bool) :
    (bsortUnsigned a asc).toList.Perm a.toList ∧
    (bsortUnsigned a asc).toList.Pairwise (fun x y => orderDir asc x.toNat y.toNat) := by
  refine ⟨binaryQuickSort_perm a _ asc (Nat.zero_le _) (Nat.le_refl _), ?_⟩
  rw [← sortedIn_full_iff_pairwise]
  unfold bsortUnsigned
  rw [binaryQuickSort_size a ((1 : BitVec w) <<< (w - 1)) asc (Nat.zero_le _) (Nat.le_refl _)]
  exact binaryQuickSort_sorted_of_highBits_eq (by omega) a asc (Nat.zero_le _) (Nat.le_refl _)
    (fun _ _ _ _ _ _ _ _ t ht htw => by omega)

/-- Correctness of Algorithm 2 (`alg:binary-quicksort`) on equally-signed two's complement
integers: if all entries in `[ps, pe)` have the same sign bit, sorting the remaining bits yields
a slice sorted by `BitVec.toInt`. -/
theorem binaryQuickSort_equally_signed_correct {w : ℕ} (hw : 1 ≤ w)
    (a : Array (BitVec w)) {ps pe : ℕ} (asc : Bool) (hps : ps ≤ pe) (hpe : pe ≤ a.size)
    (hsame : ∀ i j, (hi : i < a.size) → (hj : j < a.size) →
      ps ≤ i → i < pe → ps ≤ j → j < pe → a[i].msb = a[j].msb) :
    let out := binaryQuickSort a (((1 : BitVec w) <<< (w - 1)) >>> 1) ps pe asc
    (arraySlice out ps pe).Perm (arraySlice a ps pe) ∧
    SortedIn (fun x y => orderDir asc x.toInt y.toInt) out ps pe := by
  intro out
  refine ⟨binaryQuickSort_perm_slice a _ asc hps hpe, ?_⟩
  by_cases hw1 : w = 1
  · subst hw1
    have hout : out = a := by
      dsimp only [out]
      have h0 : ((1 : BitVec 1) <<< 0) >>> 1 = 0 := by simp
      rw [h0, binaryQuickSort_mask_zero]
    rw [hout]
    intro i j hi hj h1 hij h2
    have heq : a[i] = a[j] := by
      apply BitVec.eq_of_getLsbD_eq
      intro t ht
      have ht0 : t = 0 := by omega
      subst ht0
      rw [← BitVec.msb_eq_getLsbD_last, ← BitVec.msb_eq_getLsbD_last]
      exact hsame i j hi hj h1 (by omega) (by omega) h2
    rw [heq]; cases asc <;> simp [orderDir]
  · have hw2 : 2 ≤ w := by omega
    have hshift : (((1 : BitVec w) <<< (w - 1)) >>> 1) = (1 : BitVec w) <<< (w - 2) := by
      have hw_eq : w - 1 = (w - 2) + 1 := by omega
      rw [hw_eq]
      exact bitVec_one_shiftLeft_ushiftRight (by omega)
    have hnat : SortedIn (fun x y => orderDir asc x.toNat y.toNat) out ps pe := by
      dsimp only [out]
      rw [hshift]
      apply binaryQuickSort_sorted_of_highBits_eq (by omega) a asc hps hpe
      intro i j hi hj h1 h2 h3 h4 t ht htw
      have ht_top : t = w - 1 := by omega
      subst ht_top
      rw [← BitVec.msb_eq_getLsbD_last, ← BitVec.msb_eq_getLsbD_last]
      exact hsame i j hi hj h1 h2 h3 h4
    have hsz : out.size = a.size := binaryQuickSort_size a _ asc hps hpe
    have hpe_out : pe ≤ out.size := by rw [hsz]; exact hpe
    intro i j hi hj h1 hij h2
    have hi_mem : out[i] ∈ arraySlice a ps pe :=
      (binaryQuickSort_perm_slice a _ asc hps hpe).subset
        ((mem_arraySlice_iff hpe_out).mpr ⟨i, hi, h1, by omega, rfl⟩)
    have hj_mem : out[j] ∈ arraySlice a ps pe :=
      (binaryQuickSort_perm_slice a _ asc hps hpe).subset
        ((mem_arraySlice_iff hpe_out).mpr ⟨j, hj, by omega, h2, rfl⟩)
    rcases (mem_arraySlice_iff hpe).mp hi_mem with ⟨i', hi', h1', h2', hEqi⟩
    rcases (mem_arraySlice_iff hpe).mp hj_mem with ⟨j', hj', h3', h4', hEqj⟩
    have hmsb : out[i].msb = out[j].msb := by
      rw [← hEqi, ← hEqj]
      exact hsame i' j' hi' hj' h1' h2' h3' h4'
    have hstep := hnat i j hi hj h1 hij h2
    cases asc
    · simp only [orderDir, Bool.false_eq_true, ↓reduceIte] at hstep ⊢
      exact (bitVec_toInt_le_iff_toNat_le_of_msb_eq hmsb.symm).mpr hstep
    · simp only [orderDir, ↓reduceIte] at hstep ⊢
      exact (bitVec_toInt_le_iff_toNat_le_of_msb_eq hmsb).mpr hstep

/-- Section 3 unnumbered proof (`main.tex:262-274`): standard ascending `binaryQuickSort` fails
on any two-element mixed-sign two's complement array `#[x, y]` with `x < 0 ≤ y`, placing `y`
before `x`. -/
theorem binaryQuickSort_fails_mixed_sign {w : ℕ} (hw : 1 ≤ w) (x y : BitVec w)
    (hx : x.toInt < 0) (hy : 0 ≤ y.toInt) :
    (singlePassBSort #[x, y] ((1 : BitVec w) <<< (w - 1)) 0 2 true).1 = #[y, x] ∧
    bsortUnsigned #[x, y] true = #[y, x] ∧
    ¬ (bsortUnsigned #[x, y] true).toList.Pairwise (fun u v => u.toInt ≤ v.toInt) := by
  have hx_msb : x.msb = true := bitVec_msb_eq_true_iff_toInt_lt_zero.mpr hx
  have hy_msb : y.msb = false := bitVec_msb_eq_false_iff_toInt_nonneg.mpr hy
  have hx_pass : passesMask x ((1 : BitVec w) <<< (w - 1)) true = false := by
    have hbit : x.getLsbD (w - 1) = true := by rw [← BitVec.msb_eq_getLsbD_last, hx_msb]
    have hne : x &&& ((1 : BitVec w) <<< (w - 1)) ≠ 0 :=
      (and_one_shiftLeft_ne_zero_iff x (by omega)).mpr hbit
    exact (passesMask_true_false_iff _ _).mpr hne
  have hy_pass : passesMask y ((1 : BitVec w) <<< (w - 1)) true = true := by
    have hbit : y.getLsbD (w - 1) = false := by rw [← BitVec.msb_eq_getLsbD_last, hy_msb]
    have hzero : y &&& ((1 : BitVec w) <<< (w - 1)) = 0 :=
      (and_one_shiftLeft_eq_zero_iff y (by omega)).mpr hbit
    exact (passesMask_true_iff _ _).mpr hzero
  have hsp : singlePassBSort #[x, y] ((1 : BitVec w) <<< (w - 1)) 0 2 true = (#[y, x], 1) := by
    rw [singlePassBSort_pair, hx_pass, hy_pass]
  have hbqs : bsortUnsigned #[x, y] true = #[y, x] := by
    unfold bsortUnsigned
    change binaryQuickSort #[x, y] ((1 : BitVec w) <<< (w - 1)) 0 2 true = #[y, x]
    rw [binaryQuickSort_unfold, hsp]
    dsimp only
    split_ifs with hm'
    · rfl
    · rw [binaryQuickSort_of_subsingleton #[y, x] _ true (by omega)]
      exact binaryQuickSort_of_subsingleton #[y, x] _ true (by omega)
  refine ⟨congrArg Prod.fst hsp, hbqs, ?_⟩
  rw [hbqs]
  intro hpw
  have hle : y.toInt ≤ x.toInt := by
    have h := (List.pairwise_iff_getElem.mp hpw) 0 1 (by simp) (by simp) (by omega)
    simpa using h
  omega

/-- Algorithm 3 (`alg:bsort-signed`, `main.tex:284-308`): `bsort` for signed two's complement
integers of word width `w`. Inverts the sort direction on the sign-bit pass, then runs
`binaryQuickSort` on each equally-signed partition. -/
@[expose] def bsortSigned {w : ℕ} (a : Array (BitVec w)) (asc : Bool) : Array (BitVec w) :=
  let m : BitVec w := (1 : BitVec w) <<< (w - 1)
  let res := singlePassBSort a m 0 a.size (!asc)
  let m' := m >>> 1
  let a₁ := binaryQuickSort res.1 m' 0 res.2 asc
  binaryQuickSort a₁ m' res.2 a.size asc

/-- Early-exit variant of Algorithm 3 (`bsortSigned`) using `binaryQuickSortPruned`. -/
@[expose] def bsortSignedPruned {w : ℕ} (a : Array (BitVec w)) (asc : Bool) : Array (BitVec w) :=
  let m : BitVec w := (1 : BitVec w) <<< (w - 1)
  let res := singlePassBSort a m 0 a.size (!asc)
  let m' := m >>> 1
  let a₁ := binaryQuickSortPruned res.1 m' 0 res.2 asc
  binaryQuickSortPruned a₁ m' res.2 a.size asc

/-- `bsortSignedPruned` produces the exact same output array as `bsortSigned`. -/
theorem bsortSignedPruned_eq_bsortSigned {w : ℕ} (a : Array (BitVec w)) (asc : Bool) :
    bsortSignedPruned a asc = bsortSigned a asc := by
  unfold bsortSignedPruned bsortSigned
  simp only [binaryQuickSortPruned_eq_binaryQuickSort]

/-- `bsortSigned` is the identity on empty or singleton arrays. -/
theorem bsortSigned_of_subsingleton {w : ℕ} (a : Array (BitVec w)) (asc : Bool)
    (hsz : a.size ≤ 1) : bsortSigned a asc = a := by
  unfold bsortSigned
  dsimp only
  have h1 := singlePassBSort_of_subsingleton a ((1 : BitVec w) <<< (w - 1)) (!asc) (by omega)
  have hb := singlePassBSort_subsingleton_bounds a ((1 : BitVec w) <<< (w - 1)) (!asc) (by omega)
  rw [h1, binaryQuickSort_of_subsingleton _ _ _ hb.1, binaryQuickSort_of_subsingleton _ _ _ hb.2]

/-- When shifting the sign mask right by 1 yields `0` (in particular `w ≤ 1`), `bsortSigned`
reduces to its initial sign-bit `singlePassBSort`. -/
theorem bsortSigned_of_mask_zero {w : ℕ} (a : Array (BitVec w)) (asc : Bool)
    (hm : ((1 : BitVec w) <<< (w - 1)) >>> 1 = 0) :
    bsortSigned a asc = (singlePassBSort a ((1 : BitVec w) <<< (w - 1)) 0 a.size (!asc)).1 := by
  unfold bsortSigned
  simp only [hm, binaryQuickSort_mask_zero]

/-- For word width `w ≥ 2`, `bsortSigned` performs one sign-bit pass followed by two
`binaryQuickSort` calls starting at bit mask `1 <<< (w - 2)`. -/
theorem bsortSigned_of_two_le {w : ℕ} (hw : 2 ≤ w) (a : Array (BitVec w)) (asc : Bool) :
    bsortSigned a asc =
      let res := singlePassBSort a ((1 : BitVec w) <<< (w - 1)) 0 a.size (!asc)
      let m' : BitVec w := (1 : BitVec w) <<< (w - 2)
      let a₁ := binaryQuickSort res.1 m' 0 res.2 asc
      binaryQuickSort a₁ m' res.2 a.size asc := by
  have hshift : ((1 : BitVec w) <<< (w - 1)) >>> 1 = (1 : BitVec w) <<< (w - 2) := by
    have heq : w - 1 = (w - 2) + 1 := by omega
    rw [heq]
    exact bitVec_one_shiftLeft_ushiftRight (by omega)
  unfold bsortSigned
  simp only [hshift]

/-- Correctness of Algorithm 3 (`alg:bsort-signed`, `main.tex:284-308`): for every word width
`w ≥ 1`, every array `a : Array (BitVec w)`, and every direction `asc : Bool`, `bsortSigned a asc`
is a permutation of `a` sorted in ascending or descending signed two's complement order. -/
theorem bsortSigned_correct {w : ℕ} (hw : 1 ≤ w) (a : Array (BitVec w)) (asc : Bool) :
    (bsortSigned a asc).toList.Perm a.toList ∧
    (bsortSigned a asc).toList.Pairwise (fun x y => orderDir asc x.toInt y.toInt) := by
  set m : BitVec w := (1 : BitVec w) <<< (w - 1)
  set res := singlePassBSort a m 0 a.size (!asc)
  set m' := m >>> 1
  set a₁ := binaryQuickSort res.1 m' 0 res.2 asc
  set a₂ := binaryQuickSort a₁ m' res.2 a.size asc
  have hsp_sz : res.1.size = a.size :=
    singlePassBSort_size a m (!asc) (Nat.zero_le _) (Nat.le_refl _)
  have hbnd : 0 ≤ res.2 ∧ res.2 ≤ a.size :=
    singlePassBSort_bounds a m (!asc) (Nat.zero_le _) (Nat.le_refl _)
  have hpart := singlePassBSort_partition a m (!asc) (Nat.zero_le _) (Nat.le_refl _)
  have hmsb_front : ∀ i, (hi : i < res.1.size) → 0 ≤ i → i < res.2 → res.1[i].msb = asc := by
    intro i hi h1 h2
    have hp := (passesMask_one_shiftLeft_iff _ (by omega) (!asc)).mp (hpart.1 i hi h1 h2)
    rw [← BitVec.msb_eq_getLsbD_last] at hp
    simpa using hp
  have hmsb_back : ∀ i, (hi : i < res.1.size) → res.2 ≤ i → i < a.size →
      res.1[i].msb = !asc := by
    intro i hi h1 h2
    have hp := hpart.2 i hi h1 h2
    have hnot : ¬ res.1[i].getLsbD (w - 1) = asc := by
      intro h
      have h' : res.1[i].getLsbD (w - 1) = !(!asc) := by simpa using h
      have := (passesMask_one_shiftLeft_iff _ (by omega) (!asc)).mpr h'
      rw [this] at hp
      exact Bool.noConfusion hp
    rw [← BitVec.msb_eq_getLsbD_last] at hnot
    cases hm : res.1[i].msb <;> cases asc <;> simp_all
  have hsz₁ : a₁.size = a.size := by
    rw [binaryQuickSort_size res.1 m' asc hbnd.1 (by omega), hsp_sz]
  have hsz₂ : a₂.size = a.size := by
    rw [binaryQuickSort_size a₁ m' asc hbnd.2 (by omega), hsz₁]
  have hperm : a₂.toList.Perm a.toList := by
    have p2 : a₂.toList.Perm a₁.toList := binaryQuickSort_perm a₁ m' asc hbnd.2 (by omega)
    have p1 : a₁.toList.Perm res.1.toList :=
      binaryQuickSort_perm res.1 m' asc hbnd.1 (by rw [hsp_sz]; exact hbnd.2)
    have p0 : res.1.toList.Perm a.toList :=
      singlePassBSort_perm a m (!asc) (Nat.zero_le _) (Nat.le_refl _)
    exact p2.trans (p1.trans p0)
  refine ⟨hperm, ?_⟩
  rw [← sortedIn_full_iff_pairwise]
  change SortedIn _ a₂ 0 a₂.size
  rw [hsz₂]
  have hsort₁ : SortedIn (fun x y => orderDir asc x.toInt y.toInt) a₁ 0 res.2 := by
    have h := binaryQuickSort_equally_signed_correct hw res.1 asc hbnd.1
      (by rw [hsp_sz]; exact hbnd.2)
      (fun i j hi hj h1 h2 h3 h4 => by rw [hmsb_front i hi h1 h2, hmsb_front j hj h3 h4])
    exact h.2
  have hsort₂ : SortedIn (fun x y => orderDir asc x.toInt y.toInt) a₂ res.2 a.size := by
    have h := binaryQuickSort_equally_signed_correct hw a₁ asc hbnd.2 (by omega)
      (fun i j hi hj h1 h2 h3 h4 => by
        have hi_eq : a₁[i] = res.1[i]'(by omega) :=
          binaryQuickSort_outside res.1 m' asc hbnd.1 (by omega) hi (by omega) (Or.inr h1)
        have hj_eq : a₁[j] = res.1[j]'(by omega) :=
          binaryQuickSort_outside res.1 m' asc hbnd.1 (by omega) hj (by omega) (Or.inr h3)
        rw [hi_eq, hj_eq, hmsb_back i (by omega) h1 h2, hmsb_back j (by omega) h3 h4])
    exact h.2
  refine sortedIn_split (k := res.2) ?_ ?_ ?_
  · intro i j hi hj h1 hij h2
    have hi_eq : a₂[i] = a₁[i]'(by omega) :=
      binaryQuickSort_outside a₁ m' asc hbnd.2 (by omega) hi (by omega) (Or.inl (by omega))
    have hj_eq : a₂[j] = a₁[j]'(by omega) :=
      binaryQuickSort_outside a₁ m' asc hbnd.2 (by omega) hj (by omega) (Or.inl h2)
    rw [hi_eq, hj_eq]
    exact hsort₁ i j (by omega) (by omega) h1 hij h2
  · exact hsort₂
  · intro i j hi hj h1 h2 h3 h4
    have hi_eq : a₂[i] = a₁[i]'(by omega) :=
      binaryQuickSort_outside a₁ m' asc hbnd.2 (by omega) hi (by omega) (Or.inl h2)
    have hi_mem : a₂[i] ∈ arraySlice res.1 0 res.2 := by
      rw [hi_eq]
      have hperm₁ : (arraySlice a₁ 0 res.2).Perm (arraySlice res.1 0 res.2) :=
        binaryQuickSort_perm_slice res.1 m' asc hbnd.1 (by omega)
      exact hperm₁.subset ((mem_arraySlice_iff (by omega)).mpr ⟨i, by omega, h1, h2, rfl⟩)
    have hj_mem : a₂[j] ∈ arraySlice a₁ res.2 a.size := by
      have hperm₂ : (arraySlice a₂ res.2 a.size).Perm (arraySlice a₁ res.2 a.size) :=
        binaryQuickSort_perm_slice a₁ m' asc hbnd.2 (by omega)
      exact hperm₂.subset ((mem_arraySlice_iff (by omega)).mpr ⟨j, hj, h3, h4, rfl⟩)
    rcases (mem_arraySlice_iff (by omega)).mp hi_mem with ⟨i', hi', h1', h2', hEqi⟩
    rcases (mem_arraySlice_iff (by omega)).mp hj_mem with ⟨j', hj', h3', h4', hEqj⟩
    have hj'_eq : a₁[j'] = res.1[j']'(by omega) :=
      binaryQuickSort_outside res.1 m' asc hbnd.1 (by omega) hj' (by omega) (Or.inr h3')
    rw [← hEqi, ← hEqj, hj'_eq]
    have hmi := hmsb_front i' hi' h1' h2'
    have hmj := hmsb_back j' (by omega) h3' h4'
    cases asc
    · simp only [orderDir, Bool.false_eq_true, ↓reduceIte]
      have hpos := bitVec_toInt_nonneg_of_msb_false hmi
      have hneg := bitVec_toInt_lt_zero_of_msb_true hmj
      omega
    · simp only [orderDir, ↓reduceIte]
      have hneg := bitVec_toInt_lt_zero_of_msb_true hmi
      have hpos := bitVec_toInt_nonneg_of_msb_false hmj
      omega

/-- Verification of the Figure 1 tracing example (`main.tex:85`): sorting `[5, 7, 1, 6, 3, 4, 0]`
in ascending 3-bit unsigned order. -/
theorem fig1_binaryQuickSort_example :
    bsortUnsigned #[5#3, 7#3, 1#3, 6#3, 3#3, 4#3, 0#3] true =
      #[0#3, 1#3, 3#3, 4#3, 5#3, 6#3, 7#3] := by
  decide

/-- Verification of the Figure 2 tracing example (`main.tex:315`): sorting
`[-8, -1, 3, -7, 2, 6, 3]` in descending 4-bit two's complement signed order. -/
theorem fig2_bsortSigned_example :
    bsortSigned
      #[BitVec.ofInt 4 (-8), BitVec.ofInt 4 (-1), BitVec.ofInt 4 3, BitVec.ofInt 4 (-7),
        BitVec.ofInt 4 2, BitVec.ofInt 4 6, BitVec.ofInt 4 3] false =
      #[BitVec.ofInt 4 6, BitVec.ofInt 4 3, BitVec.ofInt 4 3, BitVec.ofInt 4 2,
        BitVec.ofInt 4 (-1), BitVec.ofInt 4 (-7), BitVec.ofInt 4 (-8)] := by
  decide

end Papers.arxiv_2603_08929
