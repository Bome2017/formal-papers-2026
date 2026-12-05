module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junye Ji, "Machine-Checked Arithmetic Bit
   Complexity of the Kannan-Bachem Smith Normal Form in Lean 4", arXiv:2607.22524,
   https://arxiv.org/abs/2607.22524. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_22524.BinarySize
public import Papers.arxiv_2607_22524.Codec

import Mathlib.Data.Nat.Bits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Canonical Sign-Magnitude Arithmetic Primitives and Cost Bounds

Executable canonical sign-magnitude binary arithmetic primitives with structural step counters
for Junye Ji, *Machine-Checked Arithmetic Bit Complexity of the Kannan--Bachem Smith Normal Form
in Lean 4* (`arXiv:2607.22524`), Section 6.1, Table `tab:primitives`, and Appendix A.1.

## Main definitions

* `addCost`, `mulCost`, `divCost`: closed scalar upper bounds (`eq:addbound`--`eq:divbound`).
* `xgcdCoeffWidth`, `xgcdRedWidth`, `xgcdRedCost`, `xgcdEuclidCost`, `xgcdBound`,
  `scalarBound`: Appendix A.1 scalar-transition cost bounds (`eq:scalarapp`).
* `SignMagInt`: canonical sign-magnitude binary integer representation.
* `magCmpRun`, `signMagnitudeAddRun`, `signMagnitudeMulRun`, `signMagnitudeDivModRun`,
  `normUnitVal`: value-producing instrumented sign-magnitude primitives.

## Main results

* `magCmpRun_ord`, `magCmpRun_cost_le`: magnitude comparison correctness and bound `ℓ_x + ℓ_y + 1`.
* `signMagnitudeAddRun_val`, `signMagnitudeAddRun_cost_le`: addition correctness and `AddCost`.
* `signMagnitudeMulRun_val`, `signMagnitudeMulRun_cost_le`: multiplication correctness and
  `MulCost`.
* `signMagnitudeDivModRun_val`, `signMagnitudeDivModRun_cost_le`: Euclidean quotient/remainder
  correctness and `DivCost`.
-/

public section

namespace Papers.arxiv_2607_22524

/-! ### Closed scalar cost functions (Section 7.1, Appendix A.1) -/

/-- Closed addition cost bound `AddCost(x, y) = 1 + 2 * (x + y + 1)^2` (`eq:addbound`). -/
@[expose] def addCost (x y : ℕ) : ℕ :=
  1 + 2 * (x + y + 1) ^ 2

/-- Closed multiplication cost bound `MulCost(x, y) = 1 + y * (1 + (2*x + y + 2)^2)`
(`eq:mulbound`). -/
@[expose] def mulCost (x y : ℕ) : ℕ :=
  1 + y * (1 + (2 * x + y + 2) ^ 2)

/-- Closed quotient/remainder cost bound `DivCost(x, y) = 8 + x*(3 + 2*y) + 3*x + 3*y`
(`eq:divbound`). -/
@[expose] def divCost (x y : ℕ) : ℕ :=
  8 + x * (3 + 2 * y) + 3 * x + 3 * y

/-- Bounded-XGCD coefficient width `c_X(w) = 2 * (w + 2)` (Appendix A.1). -/
@[expose] def xgcdCoeffWidth (w : ℕ) : ℕ :=
  2 * (w + 2)

/-- Bounded-XGCD reduction width `r_X(w) = w + 2 * c_X(w) + 2` (Appendix A.1). -/
@[expose] def xgcdRedWidth (w : ℕ) : ℕ :=
  w + 2 * xgcdCoeffWidth w + 2

/-- Bounded-XGCD reduction cost `R_X(w)` (Appendix A.1). -/
@[expose] def xgcdRedCost (w : ℕ) : ℕ :=
  2 * w + 2 + divCost (xgcdRedWidth w) w + mulCost (xgcdRedWidth w + 1) w +
    addCost (xgcdRedWidth w) (xgcdRedWidth w + 1 + w)

/-- Bounded-XGCD Euclidean step cost `E_X(w)` (Appendix A.1). -/
@[expose] def xgcdEuclidCost (w : ℕ) : ℕ :=
  1 + divCost w w + mulCost (w + 1) (xgcdCoeffWidth w) +
    addCost (xgcdCoeffWidth w) (w + 1 + xgcdCoeffWidth w)

/-- Uniform bounded-XGCD cost `X(w) = 3 + (2*w + 1) * (E_X(w) + R_X(w))` (Appendix A.1). -/
@[expose] def xgcdBound (w : ℕ) : ℕ :=
  3 + (2 * w + 1) * (xgcdEuclidCost w + xgcdRedCost w)

/-- Uniform scalar-transition bound `Scalar(w) = X(w) + 1 + 3 * DivCost(w, w) + 1`
(`eq:scalarapp`). -/
@[expose] def scalarBound (w : ℕ) : ℕ :=
  xgcdBound w + 1 + 3 * divCost w w + 1

/-- Monotonicity of `addCost`. -/
theorem addCost_mono {x₁ x₂ y₁ y₂ : ℕ} (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) :
    addCost x₁ y₁ ≤ addCost x₂ y₂ := by
  unfold addCost
  have h1 : (x₁ + y₁ + 1) ^ 2 ≤ (x₂ + y₂ + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  omega

/-- Monotonicity of `mulCost`. -/
theorem mulCost_mono {x₁ x₂ y₁ y₂ : ℕ} (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) :
    mulCost x₁ y₁ ≤ mulCost x₂ y₂ := by
  unfold mulCost
  have h1 : (2 * x₁ + y₁ + 2) ^ 2 ≤ (2 * x₂ + y₂ + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have h2 : y₁ * (1 + (2 * x₁ + y₁ + 2) ^ 2) ≤ y₂ * (1 + (2 * x₂ + y₂ + 2) ^ 2) :=
    Nat.mul_le_mul hy (by omega)
  omega

/-- Monotonicity of `divCost`. -/
theorem divCost_mono {x₁ x₂ y₁ y₂ : ℕ} (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) :
    divCost x₁ y₁ ≤ divCost x₂ y₂ := by
  unfold divCost
  have h1 : x₁ * (3 + 2 * y₁) ≤ x₂ * (3 + 2 * y₂) := Nat.mul_le_mul hx (by omega)
  omega

/-- Monotonicity of `xgcdBound`. -/
theorem xgcdBound_mono {w₁ w₂ : ℕ} (hw : w₁ ≤ w₂) : xgcdBound w₁ ≤ xgcdBound w₂ := by
  unfold xgcdBound xgcdEuclidCost xgcdRedCost xgcdRedWidth xgcdCoeffWidth
  have hd1 := divCost_mono hw hw
  have hm1 := mulCost_mono (show w₁ + 1 ≤ w₂ + 1 by omega)
    (show 2 * (w₁ + 2) ≤ 2 * (w₂ + 2) by omega)
  have ha1 := addCost_mono (show 2 * (w₁ + 2) ≤ 2 * (w₂ + 2) by omega)
    (show w₁ + 1 + 2 * (w₁ + 2) ≤ w₂ + 1 + 2 * (w₂ + 2) by omega)
  have hrw : w₁ + 2 * (2 * (w₁ + 2)) + 2 ≤ w₂ + 2 * (2 * (w₂ + 2)) + 2 := by omega
  have hd2 := divCost_mono hrw hw
  have hm2 := mulCost_mono (by omega : w₁ + 2 * (2 * (w₁ + 2)) + 2 + 1 ≤
      w₂ + 2 * (2 * (w₂ + 2)) + 2 + 1) hw
  have ha2 := addCost_mono hrw (by omega :
      w₁ + 2 * (2 * (w₁ + 2)) + 2 + 1 + w₁ ≤ w₂ + 2 * (2 * (w₂ + 2)) + 2 + 1 + w₂)
  have hm := Nat.mul_le_mul (show 2 * w₁ + 1 ≤ 2 * w₂ + 1 by omega) (by omega :
    1 + divCost w₁ w₁ + mulCost (w₁ + 1) (2 * (w₁ + 2)) +
      addCost (2 * (w₁ + 2)) (w₁ + 1 + 2 * (w₁ + 2)) +
      (2 * w₁ + 2 + divCost (w₁ + 2 * (2 * (w₁ + 2)) + 2) w₁ +
        mulCost (w₁ + 2 * (2 * (w₁ + 2)) + 2 + 1) w₁ +
        addCost (w₁ + 2 * (2 * (w₁ + 2)) + 2) (w₁ + 2 * (2 * (w₁ + 2)) + 2 + 1 + w₁)) ≤
    1 + divCost w₂ w₂ + mulCost (w₂ + 1) (2 * (w₂ + 2)) +
      addCost (2 * (w₂ + 2)) (w₂ + 1 + 2 * (w₂ + 2)) +
      (2 * w₂ + 2 + divCost (w₂ + 2 * (2 * (w₂ + 2)) + 2) w₂ +
        mulCost (w₂ + 2 * (2 * (w₂ + 2)) + 2 + 1) w₂ +
        addCost (w₂ + 2 * (2 * (w₂ + 2)) + 2) (w₂ + 2 * (2 * (w₂ + 2)) + 2 + 1 + w₂)))
  omega

/-- Monotonicity of `scalarBound`. -/
theorem scalarBound_mono {w₁ w₂ : ℕ} (hw : w₁ ≤ w₂) : scalarBound w₁ ≤ scalarBound w₂ := by
  unfold scalarBound
  have h1 := xgcdBound_mono hw
  have h2 := divCost_mono hw hw
  omega

/-- Semantic width inequality `w + 1 ≤ xgcdCoeffWidth w`. -/
theorem succ_le_xgcdCoeffWidth (w : ℕ) : w + 1 ≤ xgcdCoeffWidth w := by
  unfold xgcdCoeffWidth; omega

/-- Semantic width inequality `w + 2 ≤ xgcdRedWidth w`. -/
theorem add_two_le_xgcdRedWidth (w : ℕ) : w + 2 ≤ xgcdRedWidth w := by
  unfold xgcdRedWidth xgcdCoeffWidth; omega

/-- Semantic step aggregation bounding one bounded-XGCD Euclidean iteration by
`xgcdEuclidCost w + xgcdRedCost w`. -/
theorem xgcd_step_le_euclid_add_red {w c1 c2 c3 c4 c5 c6 : ℕ}
    (h1 : c1 ≤ 2 * w + 2) (h2 : c2 ≤ divCost w w)
    (h3 : c3 ≤ mulCost (w + 1) (xgcdCoeffWidth w))
    (h4 : c4 ≤ addCost (xgcdCoeffWidth w) (w + 1 + xgcdCoeffWidth w))
    (h5 : c5 ≤ mulCost (xgcdRedWidth w + 1) w)
    (h6 : c6 ≤ addCost (xgcdRedWidth w) (xgcdRedWidth w + 1 + w)) :
    c1 + c2 + c3 + c4 + c5 + c6 ≤ xgcdEuclidCost w + xgcdRedCost w := by
  unfold xgcdEuclidCost xgcdRedCost; omega

/-- Semantic lower bound `3 ≤ xgcdBound w`. -/
theorem three_le_xgcdBound (w : ℕ) : 3 ≤ xgcdBound w := by
  unfold xgcdBound; omega

/-- Semantic loop-cost bound `2 + 1 + m * (E_X(w) + R_X(w)) ≤ X(w)` whenever `m ≤ 2 * w + 1`. -/
theorem xgcd_loop_le_xgcdBound {w m : ℕ} (hm : m ≤ 2 * w + 1) :
    2 + 1 + m * (xgcdEuclidCost w + xgcdRedCost w) ≤ xgcdBound w := by
  unfold xgcdBound
  have hmul := Nat.mul_le_mul_right (xgcdEuclidCost w + xgcdRedCost w) hm
  omega

/-- Semantic Bezout-block bound `c_xg + 1 + c_d1 + c_d2 ≤ Scalar(w)`. -/
theorem bezout_cost_le_scalarBound {w c_xg c_d1 c_d2 : ℕ}
    (hxg : c_xg ≤ xgcdBound w) (hd1 : c_d1 ≤ divCost w w) (hd2 : c_d2 ≤ divCost w w) :
    c_xg + 1 + c_d1 + c_d2 ≤ scalarBound w := by
  unfold scalarBound; omega

/-- Semantic single-division bound `divCost w w ≤ scalarBound w`. -/
theorem divCost_le_scalarBound (w : ℕ) : divCost w w ≤ scalarBound w := by
  unfold scalarBound; omega

/-- Semantic unit-normalization bound `2 ≤ scalarBound w`. -/
theorem two_le_scalarBound (w : ℕ) : 2 ≤ scalarBound w := by
  unfold scalarBound; omega

/-! ### Canonical binary magnitude operations with structural step counters -/

/-- Canonical bit-list constructor eliminating trailing zero bits. -/
def consBit (b : Bool) (rest : List Bool) : List Bool :=
  match b, rest with
  | false, [] => []
  | _, _ => b :: rest

private theorem consBit_bits (b : Bool) (n : ℕ) :
    consBit b n.bits = (Nat.bit b n).bits := by
  by_cases h : n = 0 ∧ b = false
  · rcases h with ⟨rfl, rfl⟩
    simp [consBit]
  · have hn : n = 0 → b = true := by
      intro h0; cases b with | true => rfl | false => exact absurd ⟨h0, rfl⟩ h
    rw [Nat.bits_append_bit n b hn]
    cases b with
    | true => rfl
    | false =>
      have hne : n ≠ 0 := fun h0 ↦ absurd ⟨h0, rfl⟩ h
      cases hb : n.bits with
      | nil =>
        have hsz : n.size = 0 := by rw [← Nat.size_eq_bits_len, hb]; rfl
        exact absurd (Nat.size_eq_zero.mp hsz) hne
      | cons _ _ => rfl

private theorem consBit_length_le (b : Bool) (rest : List Bool) :
    (consBit b rest).length ≤ rest.length + 1 := by
  cases b <;> cases rest <;> simp [consBit]

private theorem bit_ne_zero_of_not_zero_false {b : Bool} {n : ℕ}
    (h : ¬(n = 0 ∧ b = false)) : Nat.bit b n ≠ 0 := by
  intro h0
  have hb0 := congr_arg Nat.bodd h0
  have hd0 := congr_arg Nat.div2 h0
  simp only [Nat.bodd_bit, Nat.bodd_zero, Nat.div2_bit, Nat.div2_zero] at hb0 hd0
  exact h ⟨hd0, hb0⟩

private theorem bits_ne_nil_of_ne_zero {n : ℕ} (hn : n ≠ 0) : n.bits ≠ [] := by
  intro hnil
  have hsz : n.size = 0 := by rw [← Nat.size_eq_bits_len, hnil]; rfl
  exact hn (Nat.size_eq_zero.mp hsz)

private theorem bits_isEmpty_eq_false {n : ℕ} (hn : n ≠ 0) : n.bits.isEmpty = false := by
  cases hb : n.bits with
  | nil => exact absurd hb (bits_ne_nil_of_ne_zero hn)
  | cons _ _ => rfl

/-- Structural magnitude comparison on LSB-first canonical bit lists, returning
`(ordering, stepCount)`. -/
def cmpMagAux : List Bool → List Bool → Ordering × ℕ
  | [], [] => (.eq, 1)
  | [], _ :: _ => (.lt, 1)
  | _ :: _, [] => (.gt, 1)
  | a :: xs, b :: ys =>
      let res := cmpMagAux xs ys
      let ord := if res.1 != .eq then res.1 else compare a b
      (ord, res.2 + 1)

private theorem cmpMagAux_cost_le (xs ys : List Bool) :
    (cmpMagAux xs ys).2 ≤ min xs.length ys.length + 1 := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [cmpMagAux]
  | cons a xs ih =>
    cases ys with
    | nil => simp [cmpMagAux]
    | cons b ys =>
      simp only [cmpMagAux, List.length_cons]
      have h := ih ys
      omega

private theorem cmpMagAux_bits (m n : ℕ) :
    (cmpMagAux m.bits n.bits).1 = compare m n := by
  induction m using Nat.binaryRec generalizing n with
  | zero =>
    cases n with
    | zero => simp [cmpMagAux]
    | succ k =>
      cases hb : (k + 1).bits with
      | nil => exact absurd hb (bits_ne_nil_of_ne_zero (Nat.succ_ne_zero k))
      | cons _ _ => simp [cmpMagAux, compare, compareOfLessAndEq]
  | bit a m' ih =>
    induction n using Nat.binaryRec with
    | zero =>
      by_cases hm : m' = 0 ∧ a = false
      · rcases hm with ⟨rfl, rfl⟩
        simp [cmpMagAux]
      · have hne := bit_ne_zero_of_not_zero_false hm
        cases hb : (Nat.bit a m').bits with
        | nil => exact absurd hb (bits_ne_nil_of_ne_zero hne)
        | cons _ _ =>
          have hpos : 0 < Nat.bit a m' := Nat.pos_of_ne_zero hne
          simp [cmpMagAux, compare, compareOfLessAndEq, ne_of_gt hpos]
    | bit b n' _ =>
      by_cases hm : m' = 0 ∧ a = false
      · rcases hm with ⟨rfl, rfl⟩
        by_cases hn : n' = 0 ∧ b = false
        · rcases hn with ⟨rfl, rfl⟩
          simp [cmpMagAux]
        · have hne := bit_ne_zero_of_not_zero_false hn
          have hzero : Nat.bit false 0 = 0 := rfl
          rw [hzero, Nat.zero_bits]
          cases hb : (Nat.bit b n').bits with
          | nil => exact absurd hb (bits_ne_nil_of_ne_zero hne)
          | cons _ _ =>
            have hpos : 0 < Nat.bit b n' := Nat.pos_of_ne_zero hne
            simp [cmpMagAux, compare, compareOfLessAndEq, hpos]
      · by_cases hn : n' = 0 ∧ b = false
        · rcases hn with ⟨rfl, rfl⟩
          have hne := bit_ne_zero_of_not_zero_false hm
          have hzero : Nat.bit false 0 = 0 := rfl
          rw [hzero, Nat.zero_bits]
          cases hb : (Nat.bit a m').bits with
          | nil => exact absurd hb (bits_ne_nil_of_ne_zero hne)
          | cons _ _ =>
            have hpos : 0 < Nat.bit a m' := Nat.pos_of_ne_zero hne
            simp [cmpMagAux, compare, compareOfLessAndEq, ne_of_gt hpos]
        · have hm' : m' = 0 → a = true := by
            intro h0; cases a with | true => rfl | false => exact absurd ⟨h0, rfl⟩ hm
          have hn' : n' = 0 → b = true := by
            intro h0; cases b with | true => rfl | false => exact absurd ⟨h0, rfl⟩ hn
          rw [Nat.bits_append_bit m' a hm', Nat.bits_append_bit n' b hn']
          simp only [cmpMagAux, ih n']
          have hba : Nat.bit a m' = 2 * m' + a.toNat := by cases a <;> simp [Nat.bit]
          have hbb : Nat.bit b n' = 2 * n' + b.toNat := by cases b <;> simp [Nat.bit]
          rw [hba, hbb]
          rcases lt_trichotomy m' n' with hlt | rfl | hgt
          · have hcmp : compare m' n' = .lt := compare_lt_iff_lt.mpr hlt
            have hlt2 : 2 * m' + a.toNat < 2 * n' + b.toNat := by
              cases a <;> cases b <;> simp <;> omega
            rw [hcmp]
            exact (compare_lt_iff_lt.mpr hlt2).symm
          · have hself : compare m' m' = .eq := by simp [compare, compareOfLessAndEq]
            rw [hself]
            cases a <;> cases b <;> simp [compare, compareOfLessAndEq]
          · have hcmp : compare m' n' = .gt := compare_gt_iff_gt.mpr hgt
            have hgt2 : 2 * n' + b.toNat < 2 * m' + a.toNat := by
              cases a <;> cases b <;> simp <;> omega
            rw [hcmp]
            exact (compare_gt_iff_gt.mpr hgt2).symm

/-- Ripple-carry addition on LSB-first bit lists returning `(canonicalSumBits, stepCount)`. -/
def addMagCarry : Bool → List Bool → List Bool → List Bool × ℕ
  | false, [], ys => (ys, 1)
  | false, xs, [] => (xs, 1)
  | true, [], [] => ([true], 1)
  | true, [], y :: ys =>
      let res := addMagCarry y [] ys
      (consBit (!y) res.1, res.2 + 1)
  | true, x :: xs, [] =>
      let res := addMagCarry x xs []
      (consBit (!x) res.1, res.2 + 1)
  | c, x :: xs, y :: ys =>
      let s := xor (xor x y) c
      let c' := (x && y) || (c && (x || y))
      let res := addMagCarry c' xs ys
      (consBit s res.1, res.2 + 1)

private theorem addMagCarry_cost_le (c : Bool) (xs ys : List Bool) :
    (addMagCarry c xs ys).2 ≤ xs.length + ys.length + 1 := by
  induction xs generalizing c ys with
  | nil =>
    induction ys generalizing c with
    | nil => cases c <;> simp [addMagCarry]
    | cons y ys ihy =>
      cases c with
      | false => simp [addMagCarry]
      | true =>
        simp only [addMagCarry, List.length_nil, List.length_cons]
        have h := ihy y
        simp only [List.length_nil] at h
        omega
  | cons x xs ihx =>
    cases ys with
    | nil =>
      cases c with
      | false => simp [addMagCarry]
      | true =>
        simp only [addMagCarry, List.length_nil, List.length_cons]
        have h := ihx x []
        simp only [List.length_nil] at h
        omega
    | cons y ys =>
      simp only [addMagCarry, List.length_cons]
      have h := ihx ((x && y) || (c && (x || y))) ys
      omega

private theorem addMagCarry_zero_left (c : Bool) (n : ℕ) :
    (addMagCarry c [] n.bits).1 = (n + c.toNat).bits := by
  induction n using Nat.binaryRec generalizing c with
  | zero => cases c <;> simp [addMagCarry, Nat.one_bits]
  | bit b n' ihn =>
    by_cases hn : n' = 0 ∧ b = false
    · rcases hn with ⟨rfl, rfl⟩
      cases c <;> simp [addMagCarry, Nat.one_bits]
    · have hne : n' = 0 → b = true := by
        intro h0; cases b with | true => rfl | false => exact absurd ⟨h0, rfl⟩ hn
      rw [Nat.bits_append_bit n' b hne]
      cases c with
      | false => simp [addMagCarry, Nat.bits_append_bit n' b hne]
      | true =>
        simp only [addMagCarry, ihn b, consBit_bits]
        congr 1
        cases b with
        | false => simp [Nat.bit]
        | true => simp [Nat.bit]; omega

private theorem addMagCarry_bits (c : Bool) (m n : ℕ) :
    (addMagCarry c m.bits n.bits).1 = (m + n + c.toNat).bits := by
  induction m using Nat.binaryRec generalizing c n with
  | zero =>
    rw [Nat.zero_bits, zero_add]
    exact addMagCarry_zero_left c n
  | bit a m' ihm =>
    by_cases hm : m' = 0 ∧ a = false
    · rcases hm with ⟨rfl, rfl⟩
      have h0 : Nat.bit false 0 = 0 := rfl
      rw [h0, Nat.zero_bits, zero_add]
      exact addMagCarry_zero_left c n
    · have hm' : m' = 0 → a = true := by
        intro h0; cases a with | true => rfl | false => exact absurd ⟨h0, rfl⟩ hm
      rw [Nat.bits_append_bit m' a hm']
      induction n using Nat.binaryRec with
      | zero =>
        rw [Nat.zero_bits]
        cases c with
        | false => simp [addMagCarry, Nat.bits_append_bit m' a hm']
        | true =>
          simp only [addMagCarry]
          have hrec := ihm a 0
          rw [Nat.zero_bits] at hrec
          rw [hrec, consBit_bits]
          congr 1
          cases a with
          | false => simp [Nat.bit]
          | true => simp [Nat.bit]; omega
      | bit b n' _ =>
        by_cases hn : n' = 0 ∧ b = false
        · rcases hn with ⟨rfl, rfl⟩
          have h0 : Nat.bit false 0 = 0 := rfl
          rw [h0, Nat.zero_bits]
          cases c with
          | false => simp [addMagCarry, Nat.bits_append_bit m' a hm']
          | true =>
            simp only [addMagCarry]
            have hrec := ihm a 0
            rw [Nat.zero_bits] at hrec
            rw [hrec, consBit_bits]
            congr 1
            cases a with
            | false => simp [Nat.bit]
            | true => simp [Nat.bit]; omega
        · have hn' : n' = 0 → b = true := by
            intro h0; cases b with | true => rfl | false => exact absurd ⟨h0, rfl⟩ hn
          rw [Nat.bits_append_bit n' b hn']
          simp only [addMagCarry, ihm ((a && b) || (c && (a || b))) n', consBit_bits]
          congr 1
          cases a <;> cases b <;> cases c <;> simp [Nat.bit] <;> omega

/-- Ripple-borrow subtraction on LSB-first bit lists returning `(canonicalDiffBits, stepCount)`. -/
def subMagBorrow : Bool → List Bool → List Bool → List Bool × ℕ
  | false, xs, [] => (xs, 1)
  | true, x :: xs, [] =>
      let res := subMagBorrow (!x) xs []
      (consBit (!x) res.1, res.2 + 1)
  | b, x :: xs, y :: ys =>
      let d := xor (xor x y) b
      let b' := (!x && (y || b)) || (y && b)
      let res := subMagBorrow b' xs ys
      (consBit d res.1, res.2 + 1)
  | _, [], _ => ([], 1)

private theorem subMagBorrow_cost_le (b : Bool) (xs ys : List Bool) :
    (subMagBorrow b xs ys).2 ≤ xs.length + 1 := by
  induction xs generalizing b ys with
  | nil => cases b <;> cases ys <;> simp [subMagBorrow]
  | cons x xs ih =>
    cases ys with
    | nil =>
      cases b with
      | false => simp [subMagBorrow]
      | true =>
        simp only [subMagBorrow, List.length_cons]
        have h := ih (!x) []
        omega
    | cons y ys =>
      simp only [subMagBorrow, List.length_cons]
      have h := ih ((!x && (y || b)) || (y && b)) ys
      omega

private theorem subMagBorrow_bits (bw : Bool) (m n : ℕ) (hmn : n + bw.toNat ≤ m) :
    (subMagBorrow bw m.bits n.bits).1 = (m - n - bw.toNat).bits := by
  induction m using Nat.binaryRec generalizing bw n with
  | zero =>
    have hn : n = 0 := by omega
    have hbw : bw = false := by cases bw <;> simp_all
    subst hn; subst hbw
    simp [subMagBorrow]
  | bit a m' ihm =>
    by_cases hm : m' = 0 ∧ a = false
    · rcases hm with ⟨rfl, rfl⟩
      have h0 : Nat.bit false 0 = 0 := rfl
      rw [h0] at hmn ⊢
      have hn : n = 0 := by omega
      have hbw : bw = false := by cases bw <;> simp_all
      subst hn; subst hbw
      simp [subMagBorrow]
    · have hm' : m' = 0 → a = true := by
        intro h0; cases a with | true => rfl | false => exact absurd ⟨h0, rfl⟩ hm
      rw [Nat.bits_append_bit m' a hm']
      induction n using Nat.binaryRec with
      | zero =>
        rw [Nat.zero_bits]
        cases bw with
        | false => simp [subMagBorrow, Nat.bits_append_bit m' a hm']
        | true =>
          simp only [subMagBorrow]
          have hsub : 0 + (!a).toNat ≤ m' := by
            cases a with
            | false => simp [Nat.bit] at hmn ⊢; omega
            | true => simp
          have hrec := ihm (!a) 0 hsub
          rw [Nat.zero_bits] at hrec
          rw [hrec, consBit_bits]
          congr 1
          cases a with
          | false => simp [Nat.bit] at hmn ⊢; omega
          | true => simp [Nat.bit]
      | bit b n' _ =>
        by_cases hn : n' = 0 ∧ b = false
        · rcases hn with ⟨rfl, rfl⟩
          have h0 : Nat.bit false 0 = 0 := rfl
          rw [h0] at hmn ⊢
          rw [Nat.zero_bits]
          cases bw with
          | false => simp [subMagBorrow, Nat.bits_append_bit m' a hm']
          | true =>
            simp only [subMagBorrow]
            have hsub : 0 + (!a).toNat ≤ m' := by
              cases a with
              | false => simp [Nat.bit] at hmn ⊢; omega
              | true => simp
            have hrec := ihm (!a) 0 hsub
            rw [Nat.zero_bits] at hrec
            rw [hrec, consBit_bits]
            congr 1
            cases a with
            | false => simp [Nat.bit] at hmn ⊢; omega
            | true => simp [Nat.bit]
        · have hn' : n' = 0 → b = true := by
            intro h0; cases b with | true => rfl | false => exact absurd ⟨h0, rfl⟩ hn
          rw [Nat.bits_append_bit n' b hn']
          simp only [subMagBorrow]
          have hsub : n' + ((!a && (b || bw)) || (b && bw)).toNat ≤ m' := by
            cases a <;> cases b <;> cases bw <;> simp [Nat.bit] at hmn ⊢ <;> omega
          rw [ihm _ n' hsub, consBit_bits]
          congr 1
          cases a <;> cases b <;> cases bw <;> simp [Nat.bit] at hmn ⊢ <;> omega

/-- Schoolbook shift-and-add binary multiplication on LSB-first canonical bit lists. -/
def mulMag (xs : List Bool) : List Bool → List Bool × ℕ
  | [] => ([], 1)
  | b :: ys =>
      let recRes := mulMag xs ys
      let shifted := consBit false recRes.1
      if b then
        let sumRes := addMagCarry false shifted xs
        (sumRes.1, recRes.2 + 1 + sumRes.2)
      else
        (shifted, recRes.2 + 1)

private theorem mulMag_bits (m n : ℕ) : (mulMag m.bits n.bits).1 = (m * n).bits := by
  induction n using Nat.binaryRec with
  | zero => simp [mulMag]
  | bit b n' ih =>
    by_cases hn : n' = 0 ∧ b = false
    · rcases hn with ⟨rfl, rfl⟩
      simp [mulMag]
    · have hn' : n' = 0 → b = true := by
        intro h0; cases b with | true => rfl | false => exact absurd ⟨h0, rfl⟩ hn
      rw [Nat.bits_append_bit n' b hn']
      simp only [mulMag, ih, consBit_bits]
      cases b with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        congr 1
        simp [Nat.bit]; ring
      | true =>
        simp only [↓reduceIte, addMagCarry_bits, Bool.toNat_false, add_zero]
        congr 1
        simp [Nat.bit]; ring

private theorem mulMag_cost_le (m n : ℕ) :
    (mulMag m.bits n.bits).2 ≤ mulCost m.size n.size := by
  induction n using Nat.binaryRec with
  | zero => simp [mulMag, mulCost]
  | bit b n' ih =>
    by_cases hn : n' = 0 ∧ b = false
    · rcases hn with ⟨rfl, rfl⟩
      simp [mulMag, mulCost]
    · have hn' : n' = 0 → b = true := by
        intro h0; cases b with | true => rfl | false => exact absurd ⟨h0, rfl⟩ hn
      have hne := bit_ne_zero_of_not_zero_false hn
      rw [Nat.bits_append_bit n' b hn', Nat.size_bit hne, Nat.succ_eq_add_one]
      simp only [mulMag]
      have hrec_len : (mulMag m.bits n'.bits).1.length ≤ m.size + n'.size := by
        rw [mulMag_bits, Nat.size_eq_bits_len]
        exact nat_size_mul_le m n'
      have hshift_len : (consBit false (mulMag m.bits n'.bits).1).length ≤ m.size + n'.size + 1 :=
        le_trans (consBit_length_le false _) (by omega)
      have hmono : mulCost m.size n'.size ≤
          1 + n'.size * (1 + (2 * m.size + (n'.size + 1) + 2) ^ 2) := by
        unfold mulCost
        have hsq : (2 * m.size + n'.size + 2) ^ 2 ≤ (2 * m.size + (n'.size + 1) + 2) ^ 2 :=
          Nat.pow_le_pow_left (by omega) 2
        have hmul := Nat.mul_le_mul_left n'.size (show 1 + (2 * m.size + n'.size + 2) ^ 2 ≤
          1 + (2 * m.size + (n'.size + 1) + 2) ^ 2 by omega)
        omega
      cases b with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        unfold mulCost
        rw [Nat.succ_mul]
        omega
      | true =>
        simp only [↓reduceIte]
        have hadd := addMagCarry_cost_le false (consBit false (mulMag m.bits n'.bits).1) m.bits
        rw [Nat.size_eq_bits_len] at hadd
        have hlin : 2 * m.size + n'.size + 2 ≤ (2 * m.size + (n'.size + 1) + 2) ^ 2 := by
          have hle : 2 * m.size + n'.size + 2 ≤ 2 * m.size + (n'.size + 1) + 2 := by omega
          exact le_trans hle (Nat.le_self_pow (by omega : 2 ≠ 0) _)
        unfold mulCost
        rw [Nat.succ_mul]
        omega

/-- Binary long division on LSB-first canonical bit lists for nonzero divisor `ys`. -/
def divModMag : List Bool → List Bool → (List Bool × List Bool) × ℕ
  | [], _ => (([], []), 1)
  | b :: xs, ys =>
      let recRes := divModMag xs ys
      let r1 := consBit b recRes.1.2
      let cmp := cmpMagAux r1 ys
      if cmp.1 == .lt then
        ((consBit false recRes.1.1, r1), recRes.2 + 1 + cmp.2)
      else
        let subRes := subMagBorrow false r1 ys
        ((consBit true recRes.1.1, subRes.1), recRes.2 + 1 + cmp.2 + subRes.2)

private theorem divModMag_bits (m n : ℕ) (hn : 0 < n) :
    (divModMag m.bits n.bits).1 = ((m / n).bits, (m % n).bits) := by
  induction m using Nat.binaryRec with
  | zero => simp [divModMag]
  | bit b m' ih =>
    by_cases hm : m' = 0 ∧ b = false
    · rcases hm with ⟨rfl, rfl⟩
      simp [divModMag]
    · have hm' : m' = 0 → b = true := by
        intro h0; cases b with | true => rfl | false => exact absurd ⟨h0, rfl⟩ hm
      rw [Nat.bits_append_bit m' b hm']
      simp only [divModMag, ih, consBit_bits, cmpMagAux_bits]
      have hr1 : Nat.bit b (m' % n) = 2 * (m' % n) + b.toNat := by
        cases b <;> simp [Nat.bit]
      have hmb : Nat.bit b m' = 2 * m' + b.toNat := by
        cases b <;> simp [Nat.bit]
      have hmod_lt : m' % n < n := Nat.mod_lt m' hn
      have hdiv_eq : m' = n * (m' / n) + m' % n := (Nat.div_add_mod m' n).symm
      by_cases hlt : Nat.bit b (m' % n) < n
      · have hcmp : (compare (Nat.bit b (m' % n)) n == .lt) = true := by
          rw [compare_lt_iff_lt.mpr hlt]; rfl
        simp only [hcmp, ↓reduceIte]
        have hsplit : 2 * m' + b.toNat = n * (2 * (m' / n)) + (2 * (m' % n) + b.toNat) := by
          have : n * (2 * (m' / n)) = 2 * (n * (m' / n)) := by ring
          omega
        have hq : Nat.bit b m' / n = Nat.bit false (m' / n) := by
          have hbf : Nat.bit false (m' / n) = 2 * (m' / n) := by simp [Nat.bit]
          rw [hbf, hmb, hsplit, Nat.mul_add_div hn,
            Nat.div_eq_of_lt (by omega : 2 * (m' % n) + b.toNat < n), add_zero]
        have hr : Nat.bit b m' % n = Nat.bit b (m' % n) := by
          rw [hmb, hr1, hsplit, Nat.mul_add_mod,
            Nat.mod_eq_of_lt (by omega : 2 * (m' % n) + b.toNat < n)]
        rw [hq, hr]
      · have hge : n ≤ Nat.bit b (m' % n) := Nat.le_of_not_lt hlt
        have hcmp : (compare (Nat.bit b (m' % n)) n == .lt) = false := by
          cases h : compare (Nat.bit b (m' % n)) n with
          | lt => exact absurd (compare_lt_iff_lt.mp h) hlt
          | eq => rfl
          | gt => rfl
        simp only [hcmp, Bool.false_eq_true, ↓reduceIte]
        rw [subMagBorrow_bits false _ _ (by simpa using hge)]
        simp only [Bool.toNat_false, Nat.sub_zero]
        have hsplit : 2 * m' + b.toNat =
            n * (2 * (m' / n) + 1) + (2 * (m' % n) + b.toNat - n) := by
          have : n * (2 * (m' / n) + 1) = 2 * (n * (m' / n)) + n := by ring
          omega
        have hlt2 : 2 * (m' % n) + b.toNat - n < n := by
          cases b <;> simp at hr1 hge ⊢ <;> omega
        have hq : Nat.bit b m' / n = Nat.bit true (m' / n) := by
          have hbt : Nat.bit true (m' / n) = 2 * (m' / n) + 1 := by simp [Nat.bit]
          rw [hbt, hmb, hsplit, Nat.mul_add_div hn, Nat.div_eq_of_lt hlt2, add_zero]
        have hr : Nat.bit b m' % n = Nat.bit b (m' % n) - n := by
          rw [hmb, hr1, hsplit, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt2]
        rw [hq, hr]

private theorem divModMag_cost_le (m n : ℕ) (hn : 0 < n) :
    (divModMag m.bits n.bits).2 ≤ 1 + m.size * (4 + 2 * n.size) := by
  induction m using Nat.binaryRec with
  | zero => simp [divModMag]
  | bit b m' ih =>
    by_cases hm : m' = 0 ∧ b = false
    · rcases hm with ⟨rfl, rfl⟩
      simp [divModMag]
    · have hm' : m' = 0 → b = true := by
        intro h0; cases b with | true => rfl | false => exact absurd ⟨h0, rfl⟩ hm
      have hne := bit_ne_zero_of_not_zero_false hm
      rw [Nat.bits_append_bit m' b hm', Nat.size_bit hne, Nat.succ_eq_add_one]
      simp only [divModMag]
      have hr' : (divModMag m'.bits n.bits).1.2 = (m' % n).bits := by
        rw [divModMag_bits m' n hn]
      have hr1_len : (consBit b (divModMag m'.bits n.bits).1.2).length ≤ n.size + 1 := by
        rw [hr', consBit_bits, Nat.size_eq_bits_len]
        have hbit : Nat.bit b (m' % n) < 2 ^ (n.size + 1) := by
          have h1 : m' % n < 2 ^ n.size :=
            Nat.lt_of_lt_of_le (Nat.mod_lt m' hn) (le_of_lt (Nat.lt_size_self n))
          have hba : Nat.bit b (m' % n) = 2 * (m' % n) + b.toNat := by
            cases b <;> simp [Nat.bit]
          rw [hba, pow_succ]
          cases b <;> simp <;> omega
        exact Nat.size_le.mpr hbit
      have hcmp := cmpMagAux_cost_le (consBit b (divModMag m'.bits n.bits).1.2) n.bits
      rw [Nat.size_eq_bits_len] at hcmp
      have hsub := subMagBorrow_cost_le false (consBit b (divModMag m'.bits n.bits).1.2) n.bits
      rw [Nat.succ_mul]
      split_ifs <;> omega

/-! ### Canonical sign-magnitude integers and Table `tab:primitives` runs -/

/-- Canonical sign-magnitude binary integer (`neg = true` only when `mag ≠ []`). -/
@[ext] structure SignMagInt where
  /-- Sign bit (`true` for strictly negative integers, `false` for `≥ 0`). -/
  neg : Bool
  /-- Canonical LSB-first binary magnitude (`Nat.bits z.natAbs`). -/
  mag : List Bool

/-- Convert an integer to its canonical sign-magnitude representation. -/
def SignMagInt.ofInt (z : ℤ) : SignMagInt :=
  ⟨decide (z < 0), z.natAbs.bits⟩

/-- Interpret a sign-magnitude integer as a mathematical integer. -/
def SignMagInt.toInt (x : SignMagInt) : ℤ :=
  if x.neg then -((bitsToNat x.mag : ℕ) : ℤ) else ((bitsToNat x.mag : ℕ) : ℤ)

/-- Magnitude bit length of `SignMagInt.ofInt z` equals `integerBitLength z`. -/
theorem SignMagInt.ofInt_length (z : ℤ) : (SignMagInt.ofInt z).mag.length = integerBitLength z :=
  Nat.size_eq_bits_len z.natAbs

/-- Round-trip `toInt (ofInt z) = z`. -/
theorem SignMagInt.toInt_ofInt (z : ℤ) : (SignMagInt.ofInt z).toInt = z := by
  unfold SignMagInt.toInt SignMagInt.ofInt
  rw [bitsToNat_bits]
  by_cases hz : z < 0
  · simp only [hz, decide_true, ↓reduceIte]
    omega
  · simp only [hz, decide_false, Bool.false_eq_true, ↓reduceIte]
    omega

/-- Result of a magnitude-comparison primitive run. -/
@[ext] structure MagCmpResult where
  /-- Resulting magnitude ordering. -/
  ord : Ordering
  /-- Exact stored structural constructor count `C_cmp(x, y)`. -/
  cost : ℕ

/-- Execute magnitude comparison on `(x, y)` in the sign-magnitude model. -/
def magCmpRun (x y : ℤ) : MagCmpResult :=
  let r := cmpMagAux (SignMagInt.ofInt x).mag (SignMagInt.ofInt y).mag
  ⟨r.1, r.2⟩

/-- Exact value of `magCmpRun`. -/
theorem magCmpRun_ord (x y : ℤ) : (magCmpRun x y).ord = compare x.natAbs y.natAbs :=
  cmpMagAux_bits x.natAbs y.natAbs

/-- Verified Table `tab:primitives` bound for magnitude comparison:
`C_cmp(x, y) ≤ bitlen(x) + bitlen(y) + 1`. -/
theorem magCmpRun_cost_le (x y : ℤ) :
    (magCmpRun x y).cost ≤ integerBitLength x + integerBitLength y + 1 := by
  have h := cmpMagAux_cost_le (SignMagInt.ofInt x).mag (SignMagInt.ofInt y).mag
  rw [SignMagInt.ofInt_length, SignMagInt.ofInt_length] at h
  change (cmpMagAux (SignMagInt.ofInt x).mag (SignMagInt.ofInt y).mag).2 ≤ _
  omega

/-- Result of a sign-magnitude addition primitive run. -/
@[ext] structure AddResult where
  /-- Exact integer sum. -/
  val : ℤ
  /-- Exact stored step counter `signMagnitudeAddSteps`. -/
  cost : ℕ

/-- Execute canonical sign-magnitude addition on `(x, y)` (Table `tab:primitives`). -/
def signMagnitudeAddRun (x y : ℤ) : AddResult :=
  let sx := SignMagInt.ofInt x
  let sy := SignMagInt.ofInt y
  if sx.neg == sy.neg then
    let r := addMagCarry false sx.mag sy.mag
    ⟨(SignMagInt.mk sx.neg r.1).toInt, r.2 + 1⟩
  else
    let cmp := cmpMagAux sx.mag sy.mag
    match cmp.1 with
    | .eq => ⟨0, cmp.2 + 1⟩
    | .gt =>
        let r := subMagBorrow false sx.mag sy.mag
        ⟨(SignMagInt.mk sx.neg r.1).toInt, cmp.2 + r.2 + 1⟩
    | .lt =>
        let r := subMagBorrow false sy.mag sx.mag
        ⟨(SignMagInt.mk sy.neg r.1).toInt, cmp.2 + r.2 + 1⟩

/-- Exact value of `signMagnitudeAddRun x y` equals `x + y`. -/
theorem signMagnitudeAddRun_val (x y : ℤ) : (signMagnitudeAddRun x y).val = x + y := by
  unfold signMagnitudeAddRun SignMagInt.ofInt
  by_cases hsign : decide (x < 0) = decide (y < 0)
  · simp only [hsign, beq_self_eq_true, ↓reduceIte, addMagCarry_bits, Bool.toNat_false, add_zero,
      SignMagInt.toInt, bitsToNat_bits]
    by_cases hy : y < 0
    · have hx : x < 0 := by simpa [hy] using hsign
      simp only [hy, decide_true, ↓reduceIte]
      omega
    · have hx : ¬ x < 0 := by simpa [hy] using hsign
      simp only [hy, decide_false, Bool.false_eq_true, ↓reduceIte]
      omega
  · have hbeq : (decide (x < 0) == decide (y < 0)) = false := beq_false_of_ne hsign
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    have hcmp : (cmpMagAux x.natAbs.bits y.natAbs.bits).1 = compare x.natAbs y.natAbs :=
      cmpMagAux_bits x.natAbs y.natAbs
    cases h : (cmpMagAux x.natAbs.bits y.natAbs.bits).1 with
    | eq =>
      have heq : x.natAbs = y.natAbs := compare_eq_iff_eq.mp (hcmp.symm.trans h)
      dsimp only
      by_cases hx : x < 0
      · have hy : ¬ y < 0 := by intro hy'; exact hsign (by simp [hx, hy'])
        omega
      · have hy : y < 0 := by
          by_contra hy'
          exact hsign (by simp [hx, hy'])
        omega
    | gt =>
      have hgt : y.natAbs < x.natAbs := compare_gt_iff_gt.mp (hcmp.symm.trans h)
      have hsub := subMagBorrow_bits false x.natAbs y.natAbs (by simp; omega)
      simp only [Bool.toNat_false, Nat.sub_zero] at hsub
      dsimp only
      rw [SignMagInt.toInt, hsub, bitsToNat_bits]
      by_cases hx : x < 0
      · have hy : ¬ y < 0 := by intro hy'; exact hsign (by simp [hx, hy'])
        simp only [hx, decide_true, ↓reduceIte]
        omega
      · have hy : y < 0 := by
          by_contra hy'
          exact hsign (by simp [hx, hy'])
        simp only [hx, decide_false, Bool.false_eq_true, ↓reduceIte]
        omega
    | lt =>
      have hlt : x.natAbs < y.natAbs := compare_lt_iff_lt.mp (hcmp.symm.trans h)
      have hsub := subMagBorrow_bits false y.natAbs x.natAbs (by simp; omega)
      simp only [Bool.toNat_false, Nat.sub_zero] at hsub
      dsimp only
      rw [SignMagInt.toInt, hsub, bitsToNat_bits]
      by_cases hy : y < 0
      · have hx : ¬ x < 0 := by intro hx'; exact hsign (by simp [hx', hy])
        simp only [hy, decide_true, ↓reduceIte]
        omega
      · have hx : x < 0 := by
          by_contra hx'
          exact hsign (by simp [hx', hy])
        simp only [hy, decide_false, Bool.false_eq_true, ↓reduceIte]
        omega

/-- Verified Table `tab:primitives` bound for sign-magnitude addition:
`signMagnitudeAddSteps ≤ AddCost(bitlen(x), bitlen(y))`. -/
theorem signMagnitudeAddRun_cost_le (x y : ℤ) :
    (signMagnitudeAddRun x y).cost ≤ addCost (integerBitLength x) (integerBitLength y) := by
  unfold signMagnitudeAddRun addCost
  have hadd := addMagCarry_cost_le false (SignMagInt.ofInt x).mag (SignMagInt.ofInt y).mag
  have hcmp := cmpMagAux_cost_le (SignMagInt.ofInt x).mag (SignMagInt.ofInt y).mag
  have hsub1 := subMagBorrow_cost_le false (SignMagInt.ofInt x).mag (SignMagInt.ofInt y).mag
  have hsub2 := subMagBorrow_cost_le false (SignMagInt.ofInt y).mag (SignMagInt.ofInt x).mag
  rw [SignMagInt.ofInt_length, SignMagInt.ofInt_length] at hadd hcmp
  rw [SignMagInt.ofInt_length] at hsub1 hsub2
  have hsq : integerBitLength x + integerBitLength y + 1 ≤
      (integerBitLength x + integerBitLength y + 1) ^ 2 :=
    Nat.le_self_pow (by omega : 2 ≠ 0) _
  dsimp only
  split_ifs
  · dsimp only; omega
  · cases h : (cmpMagAux (SignMagInt.ofInt x).mag (SignMagInt.ofInt y).mag).1 <;>
      dsimp only <;> omega

/-- Result of a sign-magnitude multiplication primitive run. -/
@[ext] structure MulResult where
  /-- Exact integer product. -/
  val : ℤ
  /-- Exact stored step counter `signMagnitudeMulSteps`. -/
  cost : ℕ

/-- Execute canonical sign-magnitude multiplication on `(x, y)` (Table `tab:primitives`). -/
def signMagnitudeMulRun (x y : ℤ) : MulResult :=
  let sx := SignMagInt.ofInt x
  let sy := SignMagInt.ofInt y
  let r := mulMag sx.mag sy.mag
  let neg := if r.1.isEmpty then false else xor sx.neg sy.neg
  ⟨(SignMagInt.mk neg r.1).toInt, r.2⟩

/-- Exact value of `signMagnitudeMulRun x y` equals `x * y`. -/
theorem signMagnitudeMulRun_val (x y : ℤ) : (signMagnitudeMulRun x y).val = x * y := by
  unfold signMagnitudeMulRun SignMagInt.ofInt SignMagInt.toInt
  simp only [mulMag_bits, bitsToNat_bits]
  by_cases hprod : x.natAbs * y.natAbs = 0
  · have hzero : x = 0 ∨ y = 0 := by
      rcases Nat.mul_eq_zero.mp hprod with hx | hy
      · exact Or.inl (Int.natAbs_eq_zero.mp hx)
      · exact Or.inr (Int.natAbs_eq_zero.mp hy)
    rw [hprod]
    rcases hzero with rfl | rfl <;> simp
  · have hne := bits_isEmpty_eq_false hprod
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    have hx0 : x ≠ 0 := fun h ↦ by simp [h] at hprod
    have hy0 : y ≠ 0 := fun h ↦ by simp [h] at hprod
    rcases lt_or_gt_of_ne hx0 with hx | hx <;> rcases lt_or_gt_of_ne hy0 with hy | hy
    · have hsign : xor (decide (x < 0)) (decide (y < 0)) = false := by simp [hx, hy]
      rw [hsign]
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_mul]
      have h1 : (x.natAbs : ℤ) = -x := by omega
      have h2 : (y.natAbs : ℤ) = -y := by omega
      rw [h1, h2]; ring
    · have hsign : xor (decide (x < 0)) (decide (y < 0)) = true := by
        simp [hx, not_lt.mpr (le_of_lt hy)]
      rw [hsign]
      simp only [↓reduceIte, Nat.cast_mul]
      have h1 : (x.natAbs : ℤ) = -x := by omega
      have h2 : (y.natAbs : ℤ) = y := by omega
      rw [h1, h2]; ring
    · have hsign : xor (decide (x < 0)) (decide (y < 0)) = true := by
        simp [hy, not_lt.mpr (le_of_lt hx)]
      rw [hsign]
      simp only [↓reduceIte, Nat.cast_mul]
      have h1 : (x.natAbs : ℤ) = x := by omega
      have h2 : (y.natAbs : ℤ) = -y := by omega
      rw [h1, h2]; ring
    · have hsign : xor (decide (x < 0)) (decide (y < 0)) = false := by
        simp [not_lt.mpr (le_of_lt hx), not_lt.mpr (le_of_lt hy)]
      rw [hsign]
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_mul]
      have h1 : (x.natAbs : ℤ) = x := by omega
      have h2 : (y.natAbs : ℤ) = y := by omega
      rw [h1, h2]

/-- Verified Table `tab:primitives` bound for sign-magnitude multiplication:
`signMagnitudeMulSteps ≤ MulCost(bitlen(x), bitlen(y))`. -/
theorem signMagnitudeMulRun_cost_le (x y : ℤ) :
    (signMagnitudeMulRun x y).cost ≤ mulCost (integerBitLength x) (integerBitLength y) :=
  mulMag_cost_le x.natAbs y.natAbs

/-- Result of a sign-magnitude Euclidean quotient/remainder primitive run. -/
@[ext] structure DivModResult where
  /-- Exact Euclidean quotient `x / y`. -/
  quot : ℤ
  /-- Exact Euclidean remainder `x % y`. -/
  rem : ℤ
  /-- Exact stored step counter `signMagnitudeDivModSteps`. -/
  cost : ℕ

/-- Execute canonical sign-magnitude Euclidean quotient/remainder on `(x, y)`
(Table `tab:primitives`). -/
def signMagnitudeDivModRun (x y : ℤ) : DivModResult :=
  let sx := SignMagInt.ofInt x
  let sy := SignMagInt.ofInt y
  if sy.mag.isEmpty then
    ⟨0, x, 1⟩
  else
    let dm := divModMag sx.mag sy.mag
    let qMag := dm.1.1
    let rMag := dm.1.2
    if !sx.neg then
      let qNeg := if qMag.isEmpty then false else sy.neg
      ⟨(SignMagInt.mk qNeg qMag).toInt, (SignMagInt.mk false rMag).toInt, dm.2 + 1⟩
    else if rMag.isEmpty then
      let qNeg := if qMag.isEmpty then false else !sy.neg
      ⟨(SignMagInt.mk qNeg qMag).toInt, 0, dm.2 + 2⟩
    else
      let q1 := addMagCarry true qMag []
      let r1 := subMagBorrow false sy.mag rMag
      ⟨(SignMagInt.mk (!sy.neg) q1.1).toInt, (SignMagInt.mk false r1.1).toInt,
        dm.2 + q1.2 + r1.2 + 2⟩

private theorem int_ediv_emod_unique {x y q r : ℤ} (hy : y ≠ 0)
    (heq : x = y * q + r) (hr0 : 0 ≤ r) (hr1 : r < (y.natAbs : ℤ)) :
    q = x / y ∧ r = x % y := by
  rcases lt_or_gt_of_ne hy with hyneg | hypos
  · have hpos : 0 < -y := by omega
    have hrlt : r < -y := by omega
    have heq' : x = (-y) * (-q) + r := by linarith
    have hq' : x / (-y) = -q := by
      conv_lhs => rw [heq']
      rw [Int.mul_add_ediv_left _ _ (ne_of_gt hpos), Int.ediv_eq_zero_of_lt hr0 hrlt, add_zero]
    have hr' : x % (-y) = r := by
      conv_lhs => rw [heq']
      rw [Int.mul_add_emod_self_left, Int.emod_eq_of_lt hr0 hrlt]
    rw [Int.ediv_neg] at hq'
    rw [Int.emod_neg] at hr'
    constructor <;> omega
  · have hrlt : r < y := by omega
    have hq' : x / y = q := by
      conv_lhs => rw [heq]
      rw [Int.mul_add_ediv_left _ _ hy, Int.ediv_eq_zero_of_lt hr0 hrlt, add_zero]
    have hr' : x % y = r := by
      conv_lhs => rw [heq]
      rw [Int.mul_add_emod_self_left, Int.emod_eq_of_lt hr0 hrlt]
    exact ⟨hq'.symm, hr'.symm⟩

/-- Exact Euclidean quotient and remainder values of `signMagnitudeDivModRun x y`. -/
theorem signMagnitudeDivModRun_val (x y : ℤ) :
    (signMagnitudeDivModRun x y).quot = x / y ∧
    (signMagnitudeDivModRun x y).rem = x % y := by
  unfold signMagnitudeDivModRun SignMagInt.ofInt
  by_cases hy0 : y = 0
  · subst hy0; simp
  · have hypos : 0 < y.natAbs := Int.natAbs_pos.mpr hy0
    have hyne := bits_isEmpty_eq_false (Nat.ne_of_gt hypos)
    simp only [hyne, Bool.false_eq_true, ↓reduceIte, divModMag_bits x.natAbs y.natAbs hypos]
    have hdiv : (y.natAbs : ℤ) * (x.natAbs / y.natAbs : ℕ) + (x.natAbs % y.natAbs : ℕ) =
        (x.natAbs : ℤ) := by exact_mod_cast Nat.div_add_mod x.natAbs y.natAbs
    have hr_lt : x.natAbs % y.natAbs < y.natAbs := Nat.mod_lt x.natAbs hypos
    by_cases hx : x < 0
    · have hxn : (!decide (x < 0)) = false := by simp [hx]
      simp only [hxn, Bool.false_eq_true, ↓reduceIte]
      have hx' : (x.natAbs : ℤ) = -x := by omega
      by_cases hrem : x.natAbs % y.natAbs = 0
      · have hrem_nil : (x.natAbs % y.natAbs).bits.isEmpty = true := by rw [hrem]; rfl
        simp only [hrem_nil, ↓reduceIte, SignMagInt.toInt, bitsToNat_bits]
        have hq_pos : 0 < x.natAbs / y.natAbs := by
          have hxpos : 0 < x.natAbs := Int.natAbs_pos.mpr (ne_of_lt hx)
          rcases Nat.eq_zero_or_pos (x.natAbs / y.natAbs) with hz | hp
          · have hd := Nat.div_add_mod x.natAbs y.natAbs; rw [hz, hrem] at hd; omega
          · exact hp
        have hq_ne := bits_isEmpty_eq_false (Nat.ne_of_gt hq_pos)
        simp only [hq_ne, Bool.false_eq_true, ↓reduceIte]
        rw [hrem, Nat.cast_zero, add_zero, hx'] at hdiv
        apply int_ediv_emod_unique hy0 _ (le_refl 0) (by omega)
        rcases lt_or_gt_of_ne hy0 with hy | hy
        · simp only [hy, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have hy' : (y.natAbs : ℤ) = -y := by omega
          rw [hy'] at hdiv; linarith
        · simp only [not_lt.mpr (le_of_lt hy), decide_false, Bool.not_false, ↓reduceIte]
          have hy' : (y.natAbs : ℤ) = y := by omega
          rw [hy'] at hdiv; linarith
      · have hrem_ne := bits_isEmpty_eq_false hrem
        simp only [hrem_ne, Bool.false_eq_true, ↓reduceIte]
        have hadd1 : (addMagCarry true (x.natAbs / y.natAbs).bits []).1 =
            (x.natAbs / y.natAbs + 1).bits := by
          have := addMagCarry_bits true (x.natAbs / y.natAbs) 0
          simpa using this
        have hsub1 : (subMagBorrow false y.natAbs.bits (x.natAbs % y.natAbs).bits).1 =
            (y.natAbs - x.natAbs % y.natAbs).bits := by
          have := subMagBorrow_bits false y.natAbs (x.natAbs % y.natAbs) (by simp; omega)
          simpa using this
        rw [hadd1, hsub1]
        simp only [SignMagInt.toInt, Bool.false_eq_true, ↓reduceIte, bitsToNat_bits]
        have hcast : ((y.natAbs - x.natAbs % y.natAbs : ℕ) : ℤ) =
            (y.natAbs : ℤ) - (x.natAbs % y.natAbs : ℕ) := by omega
        apply int_ediv_emod_unique hy0 _ (by omega) (by omega)
        rw [hcast, Nat.cast_add, Nat.cast_one]
        rcases lt_or_gt_of_ne hy0 with hy | hy
        · simp only [hy, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have hy' : (y.natAbs : ℤ) = -y := by omega
          rw [hy', hx'] at hdiv; linarith
        · simp only [not_lt.mpr (le_of_lt hy), decide_false, Bool.not_false, ↓reduceIte]
          have hy' : (y.natAbs : ℤ) = y := by omega
          rw [hy', hx'] at hdiv; linarith
    · have hxn : (!decide (x < 0)) = true := by simp [hx]
      simp only [hxn, ↓reduceIte, SignMagInt.toInt, Bool.false_eq_true, bitsToNat_bits]
      have hx' : (x.natAbs : ℤ) = x := by omega
      apply int_ediv_emod_unique hy0 _ (Int.natCast_nonneg _) (by exact_mod_cast hr_lt)
      rcases lt_or_gt_of_ne hy0 with hy | hy
      · have hy' : (y.natAbs : ℤ) = -y := by omega
        by_cases hqz : x.natAbs / y.natAbs = 0
        · simp only [hqz, Nat.zero_bits, List.isEmpty_nil, ↓reduceIte, Bool.false_eq_true,
            Nat.cast_zero, mul_zero, zero_add]
          rw [hqz, Nat.cast_zero, mul_zero, zero_add, hx'] at hdiv
          exact hdiv.symm
        · have hqne := bits_isEmpty_eq_false hqz
          simp only [hqne, Bool.false_eq_true, ↓reduceIte, hy, decide_true]
          rw [hy', hx'] at hdiv; linarith
      · have hy' : (y.natAbs : ℤ) = y := by omega
        simp only [not_lt.mpr (le_of_lt hy), decide_false, ite_self, Bool.false_eq_true, ↓reduceIte]
        rw [hy', hx'] at hdiv; linarith

/-- Verified Table `tab:primitives` bound for sign-magnitude quotient/remainder:
`signMagnitudeDivModSteps ≤ DivCost(bitlen(x), bitlen(y))`. -/
theorem signMagnitudeDivModRun_cost_le (x y : ℤ) :
    (signMagnitudeDivModRun x y).cost ≤ divCost (integerBitLength x) (integerBitLength y) := by
  rw [integerBitLength_eq_natAbs_size, integerBitLength_eq_natAbs_size]
  unfold signMagnitudeDivModRun divCost SignMagInt.ofInt
  by_cases hy0 : y = 0
  · subst hy0; simp; omega
  · have hypos : 0 < y.natAbs := Int.natAbs_pos.mpr hy0
    have hyne := bits_isEmpty_eq_false (Nat.ne_of_gt hypos)
    simp only [hyne, Bool.false_eq_true, ↓reduceIte]
    have hdm := divModMag_cost_le x.natAbs y.natAbs hypos
    have hqlen : (divModMag x.natAbs.bits y.natAbs.bits).1.1.length ≤ x.natAbs.size := by
      rw [divModMag_bits x.natAbs y.natAbs hypos, Nat.size_eq_bits_len]
      exact Nat.size_le_size (Nat.div_le_self x.natAbs y.natAbs)
    have hadd := addMagCarry_cost_le true (divModMag x.natAbs.bits y.natAbs.bits).1.1 []
    have hsub := subMagBorrow_cost_le false y.natAbs.bits
      (divModMag x.natAbs.bits y.natAbs.bits).1.2
    rw [Nat.size_eq_bits_len] at hsub
    simp only [List.length_nil] at hadd
    have hmul_id : x.natAbs.size * (4 + 2 * y.natAbs.size) =
        x.natAbs.size * (3 + 2 * y.natAbs.size) + x.natAbs.size := by ring
    split_ifs <;> dsimp only <;> omega

/-- Normalization unit `±1` for an integer (`1` if `x ≥ 0`, `-1` if `x < 0`), cost `1`. -/
def normUnitVal (x : ℤ) : ℤ :=
  if x < 0 then -1 else 1

/-- `normUnitVal x * x = x.natAbs`. -/
theorem normUnitVal_mul (x : ℤ) : normUnitVal x * x = (x.natAbs : ℤ) := by
  unfold normUnitVal
  split_ifs with h <;> omega

/-- `normUnitVal x * normUnitVal x = 1`. -/
theorem normUnitVal_mul_self (x : ℤ) : normUnitVal x * normUnitVal x = 1 := by
  unfold normUnitVal
  split_ifs <;> norm_num

/-- Bit length of `normUnitVal x` is `1`. -/
theorem integerBitLength_normUnitVal (x : ℤ) : integerBitLength (normUnitVal x) = 1 := by
  unfold normUnitVal
  split_ifs <;> simp

end Papers.arxiv_2607_22524

end
