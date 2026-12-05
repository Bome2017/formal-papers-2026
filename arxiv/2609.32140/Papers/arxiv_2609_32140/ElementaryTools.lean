module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shisheng Li, "Unit fractions with semiprime
   denominators: an elementary proof of Erdős Problem #306", arXiv:2609.32140,
   https://arxiv.org/abs/2609.32140. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Round
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Elementary Real, Trigonometric, Finite-Fourier, and CRT Phase Tools

Elementary analytic and modular-arithmetic tools used in Shisheng Li's proof of Erdős Problem #306
(`arXiv:2609.32140`):

- **Nearest-integer distance and cosine Gaussian bound**: `nint`, basic metric and periodicity
  properties (`nint_nonneg`, `nint_le_half`, `nint_le_abs_sub_int`, `nint_add_int`, `nint_sub_int`,
  `nint_neg`, `nint_add_le`, `nint_sub_le`, `nint_div_of_abs_le_half`), phase reduction
  `abs_cos_pi_mul_eq_nint`, and the Gaussian upper bound `abs_cos_pi_mul_le_exp`.
- **Standard additive character and balanced frequency range**: `stdExp`, functional equations
  (`stdExp_zero`, `stdExp_add`, `stdExp_neg`, `stdExp_add_neg`, `stdExp_int`, `norm_stdExp`), the
  half-angle factorization `one_add_stdExp_eq` and `norm_one_add_stdExp_div_two`, the symmetric
  interval `freqRange` with cardinality `card_freqRange`, real characterization
  `mem_freqRange_iff_real`, modular equivalence `freqRangeEquivZMod`, and finite-Fourier
  orthogonality `sum_freqRange_stdExp_eq_ite`.
- **Balanced Chinese remainder representatives and table phases**: `balancedCrtRep`, its range and
  residue properties (`balancedCrtRep_mem_freqRange`, `balancedCrtRep_abs_le`,
  `balancedCrtRep_cast_left`, `balancedCrtRep_cast_right`, `balancedCrtRep_unique`), `tablePhase`,
  phase reduction (`nint_tablePhase_eq`, `abs_cos_pi_mul_div_eq_tablePhase`,
  `nint_div_eq_nint_tablePhase`), and the column-difference phase formula `nint_tablePhase_sub_eq`.

## Main declarations

- `nint`, `nint_def`, `nint_nonneg`, `nint_le_half`, `nint_le_abs_sub_int`, `nint_add_int`,
  `nint_sub_int`, `nint_neg`, `nint_add_le`, `nint_sub_le`, `nint_div_of_abs_le_half`,
  `abs_cos_pi_mul_eq_nint`, `abs_cos_pi_mul_le_exp`
- `stdExp`, `stdExp_def`, `stdExp_zero`, `stdExp_add`, `stdExp_neg`, `stdExp_add_neg`,
  `stdExp_int`, `norm_stdExp`, `one_add_stdExp_eq`, `norm_one_add_stdExp_div_two`,
  `freqRange`, `freqRange_def`, `card_freqRange`, `mem_freqRange_iff_real`,
  `freqRangeEquivZMod`, `freqRangeEquivZMod_apply`, `sum_freqRange_stdExp_eq_ite`
- `balancedCrtRep`, `balancedCrtRep_mem_freqRange`, `balancedCrtRep_abs_le`,
  `balancedCrtRep_cast_left`, `balancedCrtRep_cast_right`, `balancedCrtRep_unique`,
  `tablePhase`, `tablePhase_def`, `nint_tablePhase_eq`, `abs_cos_pi_mul_div_eq_tablePhase`,
  `nint_div_eq_nint_tablePhase`, `nint_tablePhase_sub_eq`

## Source correspondence

- `erdos306.tex`:
  - Section 5: `stdExp`, `freqRange`, and geometric-sum orthogonality
    (`sum_freqRange_stdExp_eq_ite`).
  - Section 6, `\eqref{eq:half}`: half-angle identity (`one_add_stdExp_eq`,
    `norm_one_add_stdExp_div_two`) and table phase (`tablePhase`).
  - Section 8, `\ref{lem:cos}` and `\eqref{eq:pf}`: `nint`, Gaussian cosine bound
    (`abs_cos_pi_mul_le_exp`), balanced CRT representatives (`balancedCrtRep`), and column-label
    phase difference (`nint_tablePhase_sub_eq`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_32140

/-! ### Nearest-integer distance and cosine Gaussian bound -/

/-- Distance from a real number `x` to the nearest integer. -/
noncomputable def nint (x : ℝ) : ℝ := |x - round x|

/-- Unfolding lemma for `nint`. -/
theorem nint_def (x : ℝ) : nint x = |x - round x| := rfl

/-- The nearest-integer distance is always nonnegative. -/
@[simp]
theorem nint_nonneg (x : ℝ) : 0 ≤ nint x :=
  abs_nonneg _

/-- Every real number lies within distance `1 / 2` of an integer. -/
theorem nint_le_half (x : ℝ) : nint x ≤ 1 / 2 :=
  abs_sub_round x

/-- `nint x` is at most the distance from `x` to any integer `k`. -/
theorem nint_le_abs_sub_int (x : ℝ) (k : ℤ) : nint x ≤ |x - k| :=
  round_le x k

/-- Adding an integer does not change the nearest-integer distance. -/
@[simp]
theorem nint_add_int (x : ℝ) (k : ℤ) : nint (x + k) = nint x := by
  rw [nint_def, round_add_intCast, Int.cast_add, add_sub_add_right_eq_sub, ← nint_def]

/-- Subtracting an integer does not change the nearest-integer distance. -/
@[simp]
theorem nint_sub_int (x : ℝ) (k : ℤ) : nint (x - k) = nint x := by
  rw [nint_def, round_sub_intCast, Int.cast_sub, sub_sub_sub_cancel_right, ← nint_def]

/-- Negating a real number preserves its nearest-integer distance. -/
@[simp]
theorem nint_neg (x : ℝ) : nint (-x) = nint x := by
  refine le_antisymm ?_ ?_
  · calc
      nint (-x) ≤ |-x - ((-round x : ℤ) : ℝ)| := nint_le_abs_sub_int (-x) (-round x)
      _ = |-(x - round x)| := by push_cast; ring_nf
      _ = nint x := by rw [abs_neg, nint_def]
  · calc
      nint x ≤ |x - ((-round (-x) : ℤ) : ℝ)| := nint_le_abs_sub_int x (-round (-x))
      _ = |-(-x - round (-x))| := by push_cast; ring_nf
      _ = nint (-x) := by rw [abs_neg, nint_def]

/-- Subadditivity (triangle inequality) of `nint`. -/
theorem nint_add_le (x y : ℝ) : nint (x + y) ≤ nint x + nint y := by
  calc
    nint (x + y) ≤ |(x + y) - ((round x + round y : ℤ) : ℝ)| :=
      nint_le_abs_sub_int (x + y) (round x + round y)
    _ = |(x - round x) + (y - round y)| := by push_cast; ring_nf
    _ ≤ |x - round x| + |y - round y| := abs_add_le _ _
    _ = nint x + nint y := rfl

/-- Triangle inequality for the nearest-integer distance of a difference. -/
theorem nint_sub_le (x y : ℝ) : nint (x - y) ≤ nint x + nint y := by
  rw [sub_eq_add_neg]
  exact (nint_add_le x (-y)).trans_eq (by rw [nint_neg])

private lemma nint_eq_abs_of_abs_le_half {x : ℝ} (hx : |x| ≤ 1 / 2) : nint x = |x| := by
  refine le_antisymm ?_ ?_
  · simpa using nint_le_abs_sub_int x 0
  · rw [nint_def]
    rcases eq_or_ne (round x) 0 with h0 | h0
    · simp [h0]
    · have h1 : (1 : ℝ) ≤ |(round x : ℝ)| := by
        exact_mod_cast Int.one_le_abs h0
      have htri : |(round x : ℝ)| - |x| ≤ |(round x : ℝ) - x| := abs_sub_abs_le_abs_sub _ _
      rw [abs_sub_comm] at htri
      linarith

/-- For `|J| ≤ m / 2` with `m > 0`, the nearest-integer distance of `J / m` is `|J| / m`. -/
theorem nint_div_of_abs_le_half {J : ℤ} {m : ℕ} (hm : 0 < m)
    (hJ : |(J : ℝ)| ≤ (m : ℝ) / 2) : nint ((J : ℝ) / m) = |(J : ℝ)| / m := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have habs : |(J : ℝ) / m| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos hm_pos]
    calc
      |(J : ℝ)| / m ≤ ((m : ℝ) / 2) / m := div_le_div_of_nonneg_right hJ hm_pos.le
      _ = 1 / 2 := by field_simp
  rw [nint_eq_abs_of_abs_le_half habs, abs_div, abs_of_pos hm_pos]

/-- Periodicity and evenness reduction of `|cos (π * x)|` to `cos (π * nint x)`. -/
theorem abs_cos_pi_mul_eq_nint (x : ℝ) :
    |Real.cos (Real.pi * x)| = Real.cos (Real.pi * nint x) := by
  have hcos : |Real.cos (Real.pi * nint x)| = |Real.cos (Real.pi * x)| := by
    rw [nint_def, ← abs_of_pos Real.pi_pos, ← abs_mul, Real.cos_abs,
      mul_sub, mul_comm Real.pi (round x : ℝ), Real.cos_sub_int_mul_pi,
      abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul, abs_of_pos Real.pi_pos]
  have hnonneg : 0 ≤ Real.cos (Real.pi * nint x) := by
    apply Real.cos_nonneg_of_mem_Icc
    refine ⟨by nlinarith [Real.pi_pos, nint_nonneg x],
      by nlinarith [Real.pi_pos, nint_le_half x]⟩
  rw [← hcos, abs_of_nonneg hnonneg]

/-- Gaussian upper bound `|cos (π * x)| ≤ exp (-2 * nint x ^ 2)` via concavity of `sin`. -/
theorem abs_cos_pi_mul_le_exp (x : ℝ) :
    |Real.cos (Real.pi * x)| ≤ Real.exp (-2 * nint x ^ 2) := by
  set t : ℝ := nint x
  have ht0 : 0 ≤ t := nint_nonneg x
  have ht1 : t ≤ 1 / 2 := nint_le_half x
  have hpi0 : 0 ≤ Real.pi * t := mul_nonneg Real.pi_pos.le ht0
  have hpi1 : Real.pi * t ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
  have hsin : 2 * t ≤ Real.sin (Real.pi * t) := by
    have hmul := Real.mul_le_sin hpi0 hpi1
    have h2t : 2 / Real.pi * (Real.pi * t) = 2 * t := by
      field_simp [Real.pi_ne_zero]
    linarith
  have hsq : Real.cos (Real.pi * t) ^ 2 ≤ Real.exp (-2 * t ^ 2) ^ 2 := by
    have hsin_sq : 4 * t ^ 2 ≤ Real.sin (Real.pi * t) ^ 2 := by
      have : (2 * t) ^ 2 ≤ Real.sin (Real.pi * t) ^ 2 :=
        pow_le_pow_left₀ (by linarith) hsin 2
      linarith
    have hexp : 1 - 4 * t ^ 2 ≤ Real.exp (-4 * t ^ 2) := by
      linarith [Real.add_one_le_exp (-4 * t ^ 2)]
    have hexp_sq : Real.exp (-4 * t ^ 2) = Real.exp (-2 * t ^ 2) ^ 2 := by
      rw [← Real.exp_nat_mul]
      ring_nf
    calc
      Real.cos (Real.pi * t) ^ 2 = 1 - Real.sin (Real.pi * t) ^ 2 := Real.cos_sq' (Real.pi * t)
      _ ≤ 1 - 4 * t ^ 2 := by linarith
      _ ≤ Real.exp (-4 * t ^ 2) := hexp
      _ = Real.exp (-2 * t ^ 2) ^ 2 := hexp_sq
  rw [abs_cos_pi_mul_eq_nint]
  exact (abs_le_of_sq_le_sq' hsq (Real.exp_nonneg _)).2

/-! ### Complex additive character, half-angle identity, and frequency range -/

/-- Standard normalized complex additive character `e(x) = exp (2 * π * i * x)`. -/
noncomputable def stdExp (x : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * x * Complex.I)

/-- Unfolding lemma for `stdExp`. -/
theorem stdExp_def (x : ℝ) : stdExp x = Complex.exp (2 * Real.pi * x * Complex.I) := rfl

/-- `stdExp 0 = 1`. -/
@[simp]
theorem stdExp_zero : stdExp 0 = 1 := by
  simp [stdExp]

/-- Multiplicativity of `stdExp` under real addition. -/
theorem stdExp_add (x y : ℝ) : stdExp (x + y) = stdExp x * stdExp y := by
  rw [stdExp_def, stdExp_def, stdExp_def, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Negation property `stdExp (-x) = (stdExp x)⁻¹`. -/
theorem stdExp_neg (x : ℝ) : stdExp (-x) = (stdExp x)⁻¹ := by
  rw [stdExp_def, stdExp_def, ← Complex.exp_neg]
  congr 1
  push_cast
  ring

/-- Cosine identity `stdExp x + stdExp (-x) = 2 * cos (2 * π * x)`. -/
theorem stdExp_add_neg (x : ℝ) : stdExp x + stdExp (-x) = 2 * Real.cos (2 * Real.pi * x) := by
  rw [stdExp_def, stdExp_def, Complex.ofReal_cos]
  have h1 : (2 : ℂ) * Real.pi * x * Complex.I = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  have h2 : (2 : ℂ) * Real.pi * ((-x : ℝ) : ℂ) * Complex.I =
      -((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h1, h2, Complex.cos]
  ring

/-- Periodicity of `stdExp` at integer arguments. -/
theorem stdExp_int (k : ℤ) : stdExp k = 1 := by
  rw [stdExp_def]
  have h : (2 : ℂ) * Real.pi * ((k : ℝ) : ℂ) * Complex.I =
      (k : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

/-- Every value of `stdExp` lies on the unit circle. -/
@[simp]
theorem norm_stdExp (x : ℝ) : ‖stdExp x‖ = 1 := by
  rw [stdExp_def]
  have h : (2 : ℂ) * Real.pi * x * Complex.I = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

/-- Half-angle identity `1 + stdExp x = 2 * stdExp (x / 2) * cos (π * x)`. -/
theorem one_add_stdExp_eq (x : ℝ) :
    1 + stdExp x = 2 * stdExp (x / 2) * Complex.cos (Real.pi * x) := by
  have hadd : stdExp x = stdExp (x / 2) * stdExp (x / 2) := by
    rw [← stdExp_add, add_halves]
  have hne : stdExp (x / 2) ≠ 0 := Complex.exp_ne_zero _
  have hinv : stdExp (x / 2) * stdExp (-(x / 2)) = 1 := by
    rw [stdExp_neg, mul_inv_cancel₀ hne]
  have hcos : stdExp (x / 2) + stdExp (-(x / 2)) = 2 * Complex.cos (Real.pi * x) := by
    have h := stdExp_add_neg (x / 2)
    have harg : 2 * Real.pi * (x / 2) = Real.pi * x := by ring
    rw [harg, Complex.ofReal_cos] at h
    push_cast at h ⊢
    exact h
  calc
    1 + stdExp x = stdExp (x / 2) * stdExp (-(x / 2)) + stdExp (x / 2) * stdExp (x / 2) := by
      rw [hinv, hadd]
    _ = stdExp (x / 2) * (stdExp (x / 2) + stdExp (-(x / 2))) := by ring
    _ = stdExp (x / 2) * (2 * Complex.cos (Real.pi * x)) := by rw [hcos]
    _ = 2 * stdExp (x / 2) * Complex.cos (Real.pi * x) := by ring

/-- Modulus of the normalized exponential factor `(1 + stdExp x) / 2`. -/
theorem norm_one_add_stdExp_div_two (x : ℝ) :
    ‖(1 + stdExp x) / 2‖ = |Real.cos (Real.pi * x)| := by
  rw [one_add_stdExp_eq x]
  have hdiv : (2 : ℂ) * stdExp (x / 2) * Complex.cos (Real.pi * x) / 2 =
      stdExp (x / 2) * ((Real.cos (Real.pi * x) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cos]
    push_cast
    ring
  rw [hdiv, norm_mul, norm_stdExp, one_mul, Complex.norm_real, Real.norm_eq_abs]

/-- Balanced set of integer frequencies `(-L / 2, L / 2]`. -/
def freqRange (L : ℕ) : Finset ℤ :=
  Finset.Ioc (-(L : ℤ) / 2) ((L : ℤ) / 2)

/-- Unfolding lemma for `freqRange`. -/
theorem freqRange_def (L : ℕ) : freqRange L = Finset.Ioc (-(L : ℤ) / 2) ((L : ℤ) / 2) := rfl

/-- For `L > 0`, the balanced frequency range `freqRange L` has cardinality `L`. -/
theorem card_freqRange {L : ℕ} (hL : 0 < L) : (freqRange L).card = L := by
  rw [freqRange_def, Int.card_Ioc]
  omega

/-- Real-inequality characterization of membership in `freqRange L`. -/
theorem mem_freqRange_iff_real {L : ℕ} (hL : 0 < L) (h : ℤ) :
    h ∈ freqRange L ↔ -(L : ℝ) / 2 < (h : ℝ) ∧ (h : ℝ) ≤ (L : ℝ) / 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hL.ne'
  rw [freqRange_def, Finset.mem_Ioc]
  obtain ⟨k, hk | hk⟩ := Nat.even_or_odd' (m + 1)
  · have hLz : ((m + 1 : ℕ) : ℤ) = 2 * k := by exact_mod_cast hk
    have hLr : ((m + 1 : ℕ) : ℝ) = 2 * k := by exact_mod_cast hk
    rw [hLz, hLr]
    have h1 : -(2 * (k : ℤ)) / 2 = -(k : ℤ) := by omega
    have h2 : 2 * (k : ℤ) / 2 = (k : ℤ) := by omega
    rw [h1, h2]
    have hr1 : -(2 * (k : ℝ)) / 2 = -(k : ℝ) := by ring
    have hr2 : 2 * (k : ℝ) / 2 = (k : ℝ) := by ring
    rw [hr1, hr2]
    exact_mod_cast Iff.rfl
  · have hLz : ((m + 1 : ℕ) : ℤ) = 2 * k + 1 := by exact_mod_cast hk
    have hLr : ((m + 1 : ℕ) : ℝ) = 2 * k + 1 := by exact_mod_cast hk
    rw [hLz, hLr]
    have h1 : -(2 * (k : ℤ) + 1) / 2 = -(k : ℤ) - 1 := by omega
    have h2 : (2 * (k : ℤ) + 1) / 2 = (k : ℤ) := by omega
    rw [h1, h2]
    have hr1 : -(2 * (k : ℝ) + 1) / 2 = -(k : ℝ) - 1 / 2 := by ring
    have hr2 : (2 * (k : ℝ) + 1) / 2 = (k : ℝ) + 1 / 2 := by ring
    rw [hr1, hr2]
    constructor
    · rintro ⟨ha, hb⟩
      have ha' : -(k : ℝ) ≤ (h : ℝ) := by exact_mod_cast (by omega : -(k : ℤ) ≤ h)
      have hb' : (h : ℝ) ≤ (k : ℝ) := by exact_mod_cast hb
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨ha, hb⟩
      have ha' : -(k : ℤ) ≤ h := by
        by_contra hlt
        have hle : (h : ℝ) ≤ -(k : ℝ) - 1 := by exact_mod_cast (by omega : h ≤ -(k : ℤ) - 1)
        linarith
      have hb' : h ≤ (k : ℤ) := by
        by_contra hlt
        have hge : (k : ℝ) + 1 ≤ (h : ℝ) := by exact_mod_cast (by omega : (k : ℤ) + 1 ≤ h)
        linarith
      exact ⟨by omega, hb'⟩

/-- Bijection between the balanced frequency range `freqRange L` and `ZMod L`. -/
def freqRangeEquivZMod {L : ℕ} (hL : 0 < L) : freqRange L ≃ ZMod L where
  toFun x := (x.1 : ZMod L)
  invFun z :=
    have : NeZero L := ⟨hL.ne'⟩
    ⟨if (z.val : ℤ) ≤ (L : ℤ) / 2 then (z.val : ℤ) else (z.val : ℤ) - L, by
      rw [freqRange_def, Finset.mem_Ioc]
      have hv0 : 0 ≤ (z.val : ℤ) := Int.natCast_nonneg _
      have hvL : (z.val : ℤ) < L := Int.ofNat_lt.mpr (ZMod.val_lt z)
      split_ifs with hle
      · exact ⟨by omega, hle⟩
      · exact ⟨by omega, by omega⟩⟩
  left_inv := by
    have : NeZero L := ⟨hL.ne'⟩
    let g : ZMod L → freqRange L := fun z ↦
      ⟨if (z.val : ℤ) ≤ (L : ℤ) / 2 then (z.val : ℤ) else (z.val : ℤ) - L, by
        rw [freqRange_def, Finset.mem_Ioc]
        have hv0 : 0 ≤ (z.val : ℤ) := Int.natCast_nonneg _
        have hvL : (z.val : ℤ) < L := Int.ofNat_lt.mpr (ZMod.val_lt z)
        split_ifs with hle
        · exact ⟨by omega, hle⟩
        · exact ⟨by omega, by omega⟩⟩
    have hright : Function.RightInverse g (fun x : freqRange L ↦ (x.1 : ZMod L)) := by
      intro z
      dsimp only [g]
      split_ifs
      · rw [Int.cast_natCast, ZMod.natCast_zmod_val]
      · rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val,
          ZMod.natCast_self, sub_zero]
    have hinj : Function.Injective (fun x : freqRange L ↦ (x.1 : ZMod L)) := by
      refine ((Fintype.bijective_iff_surjective_and_card _).mpr ⟨hright.surjective, ?_⟩).injective
      rw [Fintype.card_coe, card_freqRange hL, ZMod.card L]
    intro x
    exact hinj (hright (x.1 : ZMod L))
  right_inv z := by
    have : NeZero L := ⟨hL.ne'⟩
    dsimp only
    split_ifs
    · rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    · rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val,
        ZMod.natCast_self, sub_zero]

/-- Evaluation of `freqRangeEquivZMod` on an element of `freqRange L`. -/
@[simp]
theorem freqRangeEquivZMod_apply {L : ℕ} (hL : 0 < L) (x : freqRange L) :
    freqRangeEquivZMod hL x = (x.1 : ZMod L) := rfl

private lemma stdExp_mul_div_congr {L : ℕ} (hL : 0 < L) (m : ℤ) {h₁ h₂ : ℤ}
    (hmod : (h₁ : ZMod L) = (h₂ : ZMod L)) :
    stdExp ((h₁ : ℝ) * m / L) = stdExp ((h₂ : ℝ) * m / L) := by
  have hdvd : (L : ℤ) ∣ h₁ - h₂ := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]
    exact hmod
  obtain ⟨q, hq⟩ := hdvd
  have h12 : h₁ = h₂ + q * L := by linarith
  have hL_ne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
  have hreal : (h₁ : ℝ) * m / L = (h₂ : ℝ) * m / L + ((q * m : ℤ) : ℝ) := by
    rw [h12]
    push_cast
    field_simp
  rw [hreal, stdExp_add, stdExp_int, mul_one]

/-- Finite-Fourier orthogonality over `freqRange L`. -/
theorem sum_freqRange_stdExp_eq_ite {L : ℕ} (hL : 0 < L) (m : ℤ) :
    ∑ h ∈ freqRange L, stdExp ((h : ℝ) * m / L) = if (L : ℤ) ∣ m then (L : ℂ) else 0 := by
  have : NeZero L := ⟨hL.ne'⟩
  have hL_ne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
  have hsum1 : ∑ h ∈ freqRange L, stdExp ((h : ℝ) * m / L) =
      ∑ x : freqRange L, stdExp (((freqRangeEquivZMod hL x).val : ℕ) * (m : ℝ) / L) := by
    rw [← Finset.sum_coe_sort (freqRange L)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    apply stdExp_mul_div_congr hL m
    rw [freqRangeEquivZMod_apply, Int.cast_natCast, ZMod.natCast_zmod_val]
  have hsum2 : (∑ x : freqRange L, stdExp (((freqRangeEquivZMod hL x).val : ℕ) * (m : ℝ) / L)) =
      ∑ k ∈ Finset.range L, stdExp ((k : ℝ) * m / L) := by
    rw [Fintype.sum_equiv (freqRangeEquivZMod hL)
      (fun x ↦ stdExp (((freqRangeEquivZMod hL x).val : ℕ) * (m : ℝ) / L))
      (fun z ↦ stdExp ((z.val : ℕ) * (m : ℝ) / L)) (fun _ ↦ rfl)]
    refine Finset.sum_nbij (fun z : ZMod L ↦ z.val) ?_ ?_ ?_ ?_
    · intro z _
      exact Finset.mem_range.mpr (ZMod.val_lt z)
    · intro z₁ _ z₂ _ h
      exact ZMod.val_injective L h
    · intro k hk
      exact ⟨(k : ZMod L), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hk)⟩
    · intro z _
      rfl
  set ζ : ℂ := stdExp ((m : ℝ) / L)
  have hpow : ∀ k : ℕ, stdExp ((k : ℝ) * m / L) = ζ ^ k := by
    intro k
    induction k with
    | zero => simp [ζ]
    | succ k ih =>
      have harg : ((k + 1 : ℕ) : ℝ) * m / L = (k : ℝ) * m / L + (m : ℝ) / L := by
        push_cast
        ring
      rw [harg, stdExp_add, ih, pow_succ]
  have hsum3 : ∑ k ∈ Finset.range L, stdExp ((k : ℝ) * m / L) = ∑ k ∈ Finset.range L, ζ ^ k :=
    Finset.sum_congr rfl fun k _ ↦ hpow k
  rw [hsum1, hsum2, hsum3]
  split_ifs with hdvd
  · obtain ⟨q, rfl⟩ := hdvd
    have hζ : ζ = 1 := by
      have harg : ((L * q : ℤ) : ℝ) / L = (q : ℝ) := by
        push_cast
        field_simp
      rw [← stdExp_int q, ← harg]
    simp [hζ]
  · have hζ_ne : ζ ≠ 1 := by
      intro hζ1
      dsimp only [ζ] at hζ1
      rw [stdExp_def, Complex.exp_eq_one_iff] at hζ1
      obtain ⟨q, hq⟩ := hζ1
      have h2piI : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hdiv : (((m : ℝ) / L : ℝ) : ℂ) = (q : ℂ) := by
        apply mul_right_cancel₀ h2piI
        calc
          (((m : ℝ) / L : ℝ) : ℂ) * (2 * Real.pi * Complex.I) =
              2 * Real.pi * (((m : ℝ) / L : ℝ) : ℂ) * Complex.I := by ring
          _ = (q : ℂ) * (2 * Real.pi * Complex.I) := hq
      have hreal : (m : ℝ) / L = (q : ℝ) := by
        exact_mod_cast hdiv
      have hm_eq : (m : ℝ) = ((L * q : ℤ) : ℝ) := by
        have : (m : ℝ) = (q : ℝ) * L := (div_eq_iff hL_ne).mp hreal
        push_cast
        linarith
      have hm_int : m = L * q := by exact_mod_cast hm_eq
      exact hdvd ⟨q, hm_int⟩
    rw [geom_sum_eq hζ_ne L]
    have hζL : ζ ^ L = 1 := by
      rw [← hpow L]
      have harg : (L : ℝ) * m / L = (m : ℝ) := by field_simp
      rw [harg, stdExp_int]
    simp [hζL]

/-! ### Balanced Chinese remainder representatives and table phases -/

/-- Unique integer in `(-v * u / 2, v * u / 2]` congruent to `a (mod v)` and `b (mod u)`. -/
def balancedCrtRep (v u : ℕ) (hv : v.Prime) (hu : u.Prime) (hvu : v ≠ u)
    (a : ZMod v) (b : ZMod u) : ℤ :=
  ((freqRangeEquivZMod (mul_pos hv.pos hu.pos)).symm
    ((ZMod.chineseRemainder ((Nat.coprime_primes hv hu).mpr hvu)).symm (a, b))).1

/-- `balancedCrtRep` lies in `freqRange (v * u)`. -/
theorem balancedCrtRep_mem_freqRange (v u : ℕ) (hv : v.Prime) (hu : u.Prime) (hvu : v ≠ u)
    (a : ZMod v) (b : ZMod u) :
    balancedCrtRep v u hv hu hvu a b ∈ freqRange (v * u) :=
  ((freqRangeEquivZMod (mul_pos hv.pos hu.pos)).symm _).2

/-- Absolute value bound `|balancedCrtRep| ≤ v * u / 2`. -/
theorem balancedCrtRep_abs_le (v u : ℕ) (hv : v.Prime) (hu : u.Prime) (hvu : v ≠ u)
    (a : ZMod v) (b : ZMod u) :
    |(balancedCrtRep v u hv hu hvu a b : ℝ)| ≤ (v : ℝ) * u / 2 := by
  have hmem := (mem_freqRange_iff_real (mul_pos hv.pos hu.pos) _).mp
    (balancedCrtRep_mem_freqRange v u hv hu hvu a b)
  have hcast : ((v * u : ℕ) : ℝ) = (v : ℝ) * u := by push_cast; rfl
  rw [hcast] at hmem
  exact abs_le.mpr ⟨by linarith, hmem.2⟩

private lemma balancedCrtRep_cast_mul (v u : ℕ) (hv : v.Prime) (hu : u.Prime) (hvu : v ≠ u)
    (a : ZMod v) (b : ZMod u) :
    (balancedCrtRep v u hv hu hvu a b : ZMod (v * u)) =
      (ZMod.chineseRemainder ((Nat.coprime_primes hv hu).mpr hvu)).symm (a, b) := by
  have hL := mul_pos hv.pos hu.pos
  have hcop := (Nat.coprime_primes hv hu).mpr hvu
  rw [balancedCrtRep, ← freqRangeEquivZMod_apply hL, (freqRangeEquivZMod hL).apply_symm_apply]

/-- Residue of `balancedCrtRep` modulo `v` equals `a`. -/
@[simp]
theorem balancedCrtRep_cast_left (v u : ℕ) (hv : v.Prime) (hu : u.Prime) (hvu : v ≠ u)
    (a : ZMod v) (b : ZMod u) :
    (balancedCrtRep v u hv hu hvu a b : ZMod v) = a := by
  have hcop := (Nat.coprime_primes hv hu).mpr hvu
  have h := congrArg (ZMod.chineseRemainder hcop) (balancedCrtRep_cast_mul v u hv hu hvu a b)
  rw [map_intCast, (ZMod.chineseRemainder hcop).apply_symm_apply] at h
  exact congrArg Prod.fst h

/-- Residue of `balancedCrtRep` modulo `u` equals `b`. -/
@[simp]
theorem balancedCrtRep_cast_right (v u : ℕ) (hv : v.Prime) (hu : u.Prime) (hvu : v ≠ u)
    (a : ZMod v) (b : ZMod u) :
    (balancedCrtRep v u hv hu hvu a b : ZMod u) = b := by
  have hcop := (Nat.coprime_primes hv hu).mpr hvu
  have h := congrArg (ZMod.chineseRemainder hcop) (balancedCrtRep_cast_mul v u hv hu hvu a b)
  rw [map_intCast, (ZMod.chineseRemainder hcop).apply_symm_apply] at h
  exact congrArg Prod.snd h

/-- Uniqueness modulo `v * u` of integers with residues `a (mod v)` and `b (mod u)`. -/
theorem balancedCrtRep_unique (v u : ℕ) (hv : v.Prime) (hu : u.Prime) (hvu : v ≠ u)
    (a : ZMod v) (b : ZMod u) {J : ℤ} (hJv : (J : ZMod v) = a) (hJu : (J : ZMod u) = b) :
    ∃ k : ℤ, J = balancedCrtRep v u hv hu hvu a b + k * ((v : ℤ) * u) := by
  have hcop := (Nat.coprime_primes hv hu).mpr hvu
  set r := balancedCrtRep v u hv hu hvu a b
  have hcrt : (ZMod.chineseRemainder hcop) (J : ZMod (v * u)) =
      (ZMod.chineseRemainder hcop) (r : ZMod (v * u)) := by
    rw [map_intCast, map_intCast]
    ext
    · simp [hJv, r]
    · simp [hJu, r]
  have hmod : (J : ZMod (v * u)) = (r : ZMod (v * u)) :=
    (ZMod.chineseRemainder hcop).injective hcrt
  have hdvd : ((v * u : ℕ) : ℤ) ∣ J - r := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]
    exact hmod
  obtain ⟨k, hk⟩ := hdvd
  refine ⟨k, ?_⟩
  push_cast at hk
  linarith

/-- Normalized table phase `balancedCrtRep / (v * u)` in `(-1 / 2, 1 / 2]`. -/
noncomputable def tablePhase (v u : ℕ) (hv : v.Prime) (hu : u.Prime) (hvu : v ≠ u)
    (a : ZMod v) (b : ZMod u) : ℝ :=
  (balancedCrtRep v u hv hu hvu a b : ℝ) / ((v : ℝ) * u)

/-- Unfolding lemma for `tablePhase`. -/
theorem tablePhase_def (v u : ℕ) (hv : v.Prime) (hu : u.Prime) (hvu : v ≠ u)
    (a : ZMod v) (b : ZMod u) :
    tablePhase v u hv hu hvu a b = (balancedCrtRep v u hv hu hvu a b : ℝ) / ((v : ℝ) * u) := rfl

/-- Nearest-integer distance of `tablePhase` equals `|balancedCrtRep| / (v * u)`. -/
theorem nint_tablePhase_eq (v u : ℕ) (hv : v.Prime) (hu : u.Prime) (hvu : v ≠ u)
    (a : ZMod v) (b : ZMod u) :
    nint (tablePhase v u hv hu hvu a b) =
      |(balancedCrtRep v u hv hu hvu a b : ℝ)| / ((v : ℝ) * u) := by
  have hle : |(balancedCrtRep v u hv hu hvu a b : ℝ)| ≤ ((v * u : ℕ) : ℝ) / 2 := by
    push_cast
    exact balancedCrtRep_abs_le v u hv hu hvu a b
  have h := nint_div_of_abs_le_half (mul_pos hv.pos hu.pos) hle
  push_cast at h
  exact h

/-- Nearest-integer distance of `J / (v * u)` depends only on the residues of `J` mod `v` and
`u`. -/
theorem nint_div_eq_nint_tablePhase (v u : ℕ) (hv : v.Prime) (hu : u.Prime) (hvu : v ≠ u)
    (a : ZMod v) (b : ZMod u) {J : ℤ} (hJv : (J : ZMod v) = a) (hJu : (J : ZMod u) = b) :
    nint ((J : ℝ) / ((v : ℝ) * u)) = nint (tablePhase v u hv hu hvu a b) := by
  obtain ⟨k, rfl⟩ := balancedCrtRep_unique v u hv hu hvu a b hJv hJu
  have hv_ne : (v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hv.ne_zero
  have hu_ne : (u : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hu.ne_zero
  have hsplit : ((balancedCrtRep v u hv hu hvu a b + k * ((v : ℤ) * u) : ℤ) : ℝ) /
      ((v : ℝ) * u) = tablePhase v u hv hu hvu a b + (k : ℝ) := by
    rw [tablePhase_def]
    push_cast
    field_simp
  rw [hsplit, nint_add_int]

/-- Cosine table entry `|cos (π * J / (v * u))|` equals `|cos (π * tablePhase)|`. -/
theorem abs_cos_pi_mul_div_eq_tablePhase (v u : ℕ) (hv : v.Prime) (hu : u.Prime) (hvu : v ≠ u)
    (a : ZMod v) (b : ZMod u) {J : ℤ} (hJv : (J : ZMod v) = a) (hJu : (J : ZMod u) = b) :
    |Real.cos (Real.pi * ((J : ℝ) / ((v : ℝ) * u)))| =
      |Real.cos (Real.pi * tablePhase v u hv hu hvu a b)| := by
  rw [abs_cos_pi_mul_eq_nint, abs_cos_pi_mul_eq_nint,
    nint_div_eq_nint_tablePhase v u hv hu hvu a b hJv hJu]

/-- Phase-difference identity when changing the column label `b'` to `b` with fixed row label
`a`. -/
theorem nint_tablePhase_sub_eq (v u : ℕ) (hv : v.Prime) (hu : u.Prime) (hvu : v ≠ u)
    (a : ZMod v) (b b' : ZMod u) (s : ℤ) (hs : (s : ZMod u) = b - b') :
    nint (tablePhase v u hv hu hvu a b - tablePhase v u hv hu hvu a b') =
      nint ((s : ℝ) * (((v : ZMod u)⁻¹).val : ℝ) / u) := by
  have : NeZero u := ⟨hu.ne_zero⟩
  set J := balancedCrtRep v u hv hu hvu a b
  set J' := balancedCrtRep v u hv hu hvu a b'
  have hv_dvd : (v : ℤ) ∣ J - J' := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, balancedCrtRep_cast_left,
      balancedCrtRep_cast_left, sub_self]
  obtain ⟨k, hk⟩ := hv_dvd
  have hinv : (v : ZMod u)⁻¹ * (v : ZMod u) = 1 := by
    rw [mul_comm]
    exact ZMod.coe_mul_inv_eq_one v ((Nat.coprime_primes hv hu).mpr hvu)
  have hk_mod : (k : ZMod u) = (s : ZMod u) * (v : ZMod u)⁻¹ := by
    have hJJ' : ((J - J' : ℤ) : ZMod u) = (s : ZMod u) := by
      rw [Int.cast_sub, balancedCrtRep_cast_right, balancedCrtRep_cast_right, hs]
    rw [hk, Int.cast_mul, Int.cast_natCast] at hJJ'
    calc
      (k : ZMod u) = (v : ZMod u)⁻¹ * (v : ZMod u) * (k : ZMod u) := by
        rw [hinv, one_mul]
      _ = (v : ZMod u)⁻¹ * ((v : ZMod u) * (k : ZMod u)) := mul_assoc _ _ _
      _ = (v : ZMod u)⁻¹ * (s : ZMod u) := by rw [hJJ']
      _ = (s : ZMod u) * (v : ZMod u)⁻¹ := mul_comm _ _
  set w : ℕ := ((v : ZMod u)⁻¹).val
  have hw_cast : ((w : ℤ) : ZMod u) = (v : ZMod u)⁻¹ := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have hu_dvd : (u : ℤ) ∣ k - s * (w : ℤ) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_mul, hk_mod, hw_cast, sub_self]
  obtain ⟨q, hq⟩ := hu_dvd
  have hv_ne : (v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hv.ne_zero
  have hu_ne : (u : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hu.ne_zero
  have hsub : tablePhase v u hv hu hvu a b - tablePhase v u hv hu hvu a b' =
      (s : ℝ) * (w : ℝ) / u + (q : ℝ) := by
    rw [tablePhase_def, tablePhase_def]
    have hJJ'_real : (J : ℝ) - (J' : ℝ) = (v : ℝ) * ((s : ℝ) * (w : ℝ) + (q : ℝ) * u) := by
      have hJJ'_int : J - J' = (v : ℤ) * (s * (w : ℤ) + q * (u : ℤ)) := by
        rw [hk]
        congr 1
        linarith
      exact_mod_cast hJJ'_int
    calc
      (J : ℝ) / ((v : ℝ) * u) - (J' : ℝ) / ((v : ℝ) * u) =
          ((J : ℝ) - (J' : ℝ)) / ((v : ℝ) * u) := by ring
      _ = ((v : ℝ) * ((s : ℝ) * (w : ℝ) + (q : ℝ) * u)) / ((v : ℝ) * u) := by rw [hJJ'_real]
      _ = (s : ℝ) * (w : ℝ) / u + (q : ℝ) := by field_simp
  rw [hsub, nint_add_int]

end Papers.arxiv_2609_32140
