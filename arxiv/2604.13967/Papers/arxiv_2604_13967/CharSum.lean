module

public import Papers.arxiv_2604_13967.Defs
public import PaperLib.NumberTheory.Kloosterman.WeilBound.ExtensionIdentity
public import Mathlib.Algebra.Algebra.ZMod
public import Mathlib.NumberTheory.AddCharacter.Trace

import Mathlib.Algebra.CharP.Algebra

/-!
# The Sequence $\tau_m$, Closed-Form Identity, and Binary Kloosterman Sums

This module formalizes Section 2.3 (lines 414–443) of Haode Yan and Kangquan Li,
*A class of locally differentially $4$-uniform power functions with Niho exponents*
(`arXiv:2604.13967v1`), together with the Carlitz binary Kloosterman sum evaluations over
$\mathbb{F}_4$, $\mathbb{F}_q$, and $\mathbb{F}_{q^2}$ ($q = 2^m$) that connect the sequence
$\tau_m$ to the four-variable power-sum system in Lemma 4.

## Main declarations

- `Papers.arxiv_2604_13967.tauSeq`, `Papers.arxiv_2604_13967.tauSeq_one`,
  `Papers.arxiv_2604_13967.tauSeq_two`, `Papers.arxiv_2604_13967.tauSeq_rec`:
  the rational sequence $\tau_m$ defined by $\tau_0 = 2$, $\tau_1 = 1/2$, $\tau_2 = -7/4$, and
  $\tau_m = \frac{1}{2}\tau_{m-1} - \tau_{m-2}$ for $m \ge 3$.
- `Papers.arxiv_2604_13967.tauSeq_table2`: Table 2 giving the
  exact values of $\tau_m$ for $1 \le m \le 10$.
- `Papers.arxiv_2604_13967.tauIntSeq`, `Papers.arxiv_2604_13967.two_pow_mul_tauSeq_eq_intCast`,
  `Papers.arxiv_2604_13967.odd_tauIntSeq`,
  `Papers.arxiv_2604_13967.eight_dvd_tauIntSeq_sub_one_of_even`: the integer sequence
  $2^m \tau_m \in \mathbb{Z}$ and its parity and mod-$8$ congruences.
- `Papers.arxiv_2604_13967.tauRootPos`, `Papers.arxiv_2604_13967.tauRootNeg`,
  `Papers.arxiv_2604_13967.carlitzRootPos`, `Papers.arxiv_2604_13967.carlitzRootNeg`:
  the complex characteristic roots $\frac{1 \pm i\sqrt{15}}{4}$ and $\frac{1 \pm i\sqrt{15}}{2}$.
- `Papers.arxiv_2604_13967.tauSeq_eq_pow_add_pow`,
  `Papers.arxiv_2604_13967.two_pow_mul_tauSeq_eq_pow_add_pow`,
  `Papers.arxiv_2604_13967.tauSeq_eq_sum_choose`: closed-form root power-sum and binomial-sum
  identities for $\tau_m$ (Eq. (12)).
- `Papers.arxiv_2604_13967.tauSeq_two_mul`, `Papers.arxiv_2604_13967.abs_tauSeq_le_two`,
  `Papers.arxiv_2604_13967.abs_tauSeq_lt_two_pow`: the duplication identity
  $\tau_{2k} = \tau_k^2 - 2$ and magnitude bounds $|\tau_m| \le 2$ and $|\tau_m| < 2^m$.
- `Papers.arxiv_2604_13967.stdAddChar₂`,
  `Papers.arxiv_2604_13967.addChar_eq_stdAddChar₂_of_frob`,
  `Papers.arxiv_2604_13967.kloostermanSum_gf4_eq_neg_one`,
  `Papers.arxiv_2604_13967.kloostermanSum_eq_neg_two_pow_mul_tauSeq`,
  `Papers.arxiv_2604_13967.kloostermanSum_fq_sq_eq_q_mul_tauSeq_add_two`:
  canonical characteristic-$2$ additive character, uniqueness of nontrivial Frobenius-invariant
  additive characters, and Carlitz Kloosterman sum evaluations at
  $\omega \in \mathbb{F}_4 \setminus \mathbb{F}_2$ over $\mathbb{F}_4$, $\mathbb{F}_{q^2}$, and
  $\mathbb{F}_q$.

## Source correspondence

- `locally4.tex`, Section 2.3 (lines 414–443): recursive definition
  of $\tau_m$, closed-form Eq. (12), and Table 2.
- `locally4.tex`, Section 3 (line 610): the inequality
  $|\tau_m| < 2^m$ used in the proof of Theorem 4.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_13967

open Finset

/-! ### Section 2.3: The sequence $\tau_m$, integer scaling $2^m \tau_m$, and Table 2 -/

section TauSeq

/-- The rational sequence $\tau_m$ from Section 2.3 of `arXiv:2604.13967v1`, defined with
$\tau_0 = 2$, $\tau_1 = 1/2$, and $\tau_{m+2} = \frac{1}{2}\tau_{m+1} - \tau_m$ for all $m \ge 0$
(so that $\tau_2 = -7/4$ and $\tau_m = \frac{1}{2}\tau_{m-1} - \tau_{m-2}$ for $m \ge 3$). -/
def tauSeq : ℕ → ℚ
  | 0 => 2
  | 1 => 1 / 2
  | m + 2 => (1 / 2) * tauSeq (m + 1) - tauSeq m

@[simp] lemma tauSeq_zero : tauSeq 0 = 2 := by rfl

@[simp] lemma tauSeq_one : tauSeq 1 = 1 / 2 := by rfl

lemma tauSeq_add_two (m : ℕ) : tauSeq (m + 2) = (1 / 2) * tauSeq (m + 1) - tauSeq m := by rfl

lemma tauSeq_add_three (m : ℕ) :
    tauSeq (m + 3) = (1 / 2) * tauSeq (m + 2) - tauSeq (m + 1) := by rfl

@[simp] lemma tauSeq_two : tauSeq 2 = -7 / 4 := by
  rw [tauSeq_add_two 0, tauSeq_one, tauSeq_zero]; norm_num

/-- Two-term recurrence $\tau_m = \frac{1}{2}\tau_{m-1} - \tau_{m-2}$ for all $m \ge 2$. -/
theorem tauSeq_rec_of_two_le {m : ℕ} (hm : 2 ≤ m) :
    tauSeq m = (1 / 2) * tauSeq (m - 1) - tauSeq (m - 2) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [add_comm 2 k]; rfl

/-- Two-term recurrence $\tau_m = \frac{1}{2}\tau_{m-1} - \tau_{m-2}$ for $m \ge 3$
(Section 2.3, lines 415–417). -/
theorem tauSeq_rec {m : ℕ} (hm : 3 ≤ m) :
    tauSeq m = (1 / 2) * tauSeq (m - 1) - tauSeq (m - 2) :=
  tauSeq_rec_of_two_le (by omega)

@[simp] lemma tauSeq_three : tauSeq 3 = -11 / 8 := by
  rw [tauSeq_add_two 1, tauSeq_two, tauSeq_one]; norm_num

@[simp] lemma tauSeq_four : tauSeq 4 = 17 / 16 := by
  rw [tauSeq_add_two 2, tauSeq_three, tauSeq_two]; norm_num

@[simp] lemma tauSeq_five : tauSeq 5 = 61 / 32 := by
  rw [tauSeq_add_two 3, tauSeq_four, tauSeq_three]; norm_num

@[simp] lemma tauSeq_six : tauSeq 6 = -7 / 64 := by
  rw [tauSeq_add_two 4, tauSeq_five, tauSeq_four]; norm_num

@[simp] lemma tauSeq_seven : tauSeq 7 = -251 / 128 := by
  rw [tauSeq_add_two 5, tauSeq_six, tauSeq_five]; norm_num

@[simp] lemma tauSeq_eight : tauSeq 8 = -223 / 256 := by
  rw [tauSeq_add_two 6, tauSeq_seven, tauSeq_six]; norm_num

@[simp] lemma tauSeq_nine : tauSeq 9 = 781 / 512 := by
  rw [tauSeq_add_two 7, tauSeq_eight, tauSeq_seven]; norm_num

@[simp] lemma tauSeq_ten : tauSeq 10 = 1673 / 1024 := by
  rw [tauSeq_add_two 8, tauSeq_nine, tauSeq_eight]; norm_num

/-- **Table 2** (`\label{tab:valuesoflambda}`, lines 428–443): values of $\tau_m$ for
$1 \le m \le 10$. -/
theorem tauSeq_table2 :
    tauSeq 1 = 1 / 2 ∧
      tauSeq 2 = -7 / 4 ∧
      tauSeq 3 = -11 / 8 ∧
      tauSeq 4 = 17 / 16 ∧
      tauSeq 5 = 61 / 32 ∧
      tauSeq 6 = -7 / 64 ∧
      tauSeq 7 = -251 / 128 ∧
      tauSeq 8 = -223 / 256 ∧
      tauSeq 9 = 781 / 512 ∧
      tauSeq 10 = 1673 / 1024 := by
  simp

/-- The integer sequence $T_m = 2^m \tau_m \in \mathbb{Z}$, satisfying $T_0 = 2$, $T_1 = 1$, and
$T_{m+2} = T_{m+1} - 4 T_m$. -/
def tauIntSeq : ℕ → ℤ
  | 0 => 2
  | 1 => 1
  | m + 2 => tauIntSeq (m + 1) - 4 * tauIntSeq m

@[simp] lemma tauIntSeq_zero : tauIntSeq 0 = 2 := by rfl

@[simp] lemma tauIntSeq_one : tauIntSeq 1 = 1 := by rfl

lemma tauIntSeq_add_two (m : ℕ) :
    tauIntSeq (m + 2) = tauIntSeq (m + 1) - 4 * tauIntSeq m := by rfl

@[simp] lemma tauIntSeq_two : tauIntSeq 2 = -7 := by rfl

private lemma two_pow_mul_tauSeq_pair (m : ℕ) :
    (2 : ℚ) ^ m * tauSeq m = (tauIntSeq m : ℚ) ∧
      (2 : ℚ) ^ (m + 1) * tauSeq (m + 1) = (tauIntSeq (m + 1) : ℚ) := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    refine ⟨ih.2, ?_⟩
    rw [tauSeq_add_two, tauIntSeq_add_two, Int.cast_sub, Int.cast_mul, Int.cast_ofNat,
      ← ih.1, ← ih.2]
    ring

/-- For every $m \in \mathbb{N}$, $2^m \tau_m = \mathrm{tauIntSeq}(m)$ in $\mathbb{Q}$. -/
theorem two_pow_mul_tauSeq_eq_intCast (m : ℕ) :
    (2 : ℚ) ^ m * tauSeq m = (tauIntSeq m : ℚ) :=
  (two_pow_mul_tauSeq_pair m).1

/-- For every $m \in \mathbb{N}$, $\tau_m = \mathrm{tauIntSeq}(m) / 2^m$. -/
theorem tauSeq_eq_tauIntSeq_div_two_pow (m : ℕ) :
    tauSeq m = (tauIntSeq m : ℚ) / (2 : ℚ) ^ m := by
  rw [← two_pow_mul_tauSeq_eq_intCast, mul_div_cancel_left₀]
  positivity

private lemma four_dvd_tauIntSeq_add_one_sub_one (k : ℕ) :
    (4 : ℤ) ∣ tauIntSeq (k + 1) - 1 := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    have hstep : tauIntSeq (k + 2) - 1 = (tauIntSeq (k + 1) - 1) - 4 * tauIntSeq k := by
      rw [tauIntSeq_add_two]
      ring
    rw [hstep]
    exact dvd_sub ih (dvd_mul_right 4 (tauIntSeq k))

/-- For all $m \ge 1$, $\mathrm{tauIntSeq}(m) \equiv 1 \pmod{4}$. -/
theorem four_dvd_tauIntSeq_sub_one {m : ℕ} (hm : 1 ≤ m) :
    (4 : ℤ) ∣ tauIntSeq m - 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [add_comm 1 k]
  exact four_dvd_tauIntSeq_add_one_sub_one k

/-- For all $m \ge 1$, $\mathrm{tauIntSeq}(m) = 2^m \tau_m$ is an odd integer. -/
theorem odd_tauIntSeq {m : ℕ} (hm : 1 ≤ m) : Odd (tauIntSeq m) := by
  rcases four_dvd_tauIntSeq_sub_one hm with ⟨c, hc⟩
  exact ⟨2 * c, by linarith⟩

private lemma eight_dvd_tauIntSeq_two_mul_add_two_sub_one (j : ℕ) :
    (8 : ℤ) ∣ tauIntSeq (2 * j + 2) - 1 := by
  induction j with
  | zero =>
    exact ⟨-1, by decide⟩
  | succ j ih =>
    have hidx : 2 * (j + 1) + 2 = (2 * j + 2) + 2 := by omega
    rw [hidx, tauIntSeq_add_two, show 2 * j + 2 + 1 = (2 * j + 1) + 2 by omega,
      tauIntSeq_add_two]
    rcases odd_tauIntSeq (m := 2 * j + 1) (by omega) with ⟨t, ht⟩
    rcases ih with ⟨c, hc⟩
    refine ⟨-3 * c - t - 1, ?_⟩
    linarith

/-- For every even $m \ge 2$, $\mathrm{tauIntSeq}(m) = 2^m \tau_m \equiv 1 \pmod{8}$. -/
theorem eight_dvd_tauIntSeq_sub_one_of_even {m : ℕ} (hm : 2 ≤ m) (heven : Even m) :
    (8 : ℤ) ∣ tauIntSeq m - 1 := by
  rcases heven with ⟨k, rfl⟩
  have hk : 1 ≤ k := by omega
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hidx : 1 + j + (1 + j) = 2 * j + 2 := by omega
  rw [hidx]
  exact eight_dvd_tauIntSeq_two_mul_add_two_sub_one j

end TauSeq

/-! ### Closed-form Equation (12), duplication, and magnitude bounds -/

section ClosedForm

/-- The positive complex root $\alpha_+ = \frac{1 + i\sqrt{15}}{4}$ of
$x^2 - \frac{1}{2}x + 1 = 0$. -/
noncomputable def tauRootPos : ℂ :=
  (1 + Complex.I * (Real.sqrt 15 : ℂ)) / 4

/-- The negative complex root $\alpha_- = \frac{1 - i\sqrt{15}}{4}$ of
$x^2 - \frac{1}{2}x + 1 = 0$. -/
noncomputable def tauRootNeg : ℂ :=
  (1 - Complex.I * (Real.sqrt 15 : ℂ)) / 4

/-- The positive Carlitz root $2\alpha_+ = \frac{1 + i\sqrt{15}}{2}$ of $x^2 - x + 4 = 0$. -/
noncomputable def carlitzRootPos : ℂ :=
  (1 + Complex.I * (Real.sqrt 15 : ℂ)) / 2

/-- The negative Carlitz root $2\alpha_- = \frac{1 - i\sqrt{15}}{2}$ of $x^2 - x + 4 = 0$. -/
noncomputable def carlitzRootNeg : ℂ :=
  (1 - Complex.I * (Real.sqrt 15 : ℂ)) / 2

lemma tauRootPos_def : tauRootPos = (1 + Complex.I * (Real.sqrt 15 : ℂ)) / 4 := by
  rfl

lemma tauRootNeg_def : tauRootNeg = (1 - Complex.I * (Real.sqrt 15 : ℂ)) / 4 := by
  rfl

lemma carlitzRootPos_def : carlitzRootPos = (1 + Complex.I * (Real.sqrt 15 : ℂ)) / 2 := by
  rfl

lemma carlitzRootNeg_def : carlitzRootNeg = (1 - Complex.I * (Real.sqrt 15 : ℂ)) / 2 := by
  rfl

private lemma I_mul_sqrt_15_sq :
    (Complex.I * (Real.sqrt 15 : ℂ)) ^ 2 = -15 := by
  have h15 : ((Real.sqrt 15 : ℂ) ^ 2) = 15 := by
    norm_cast
    exact Real.sq_sqrt (by norm_num)
  calc (Complex.I * (Real.sqrt 15 : ℂ)) ^ 2
      = Complex.I ^ 2 * (Real.sqrt 15 : ℂ) ^ 2 := by ring
    _ = -15 := by rw [Complex.I_sq, h15]; ring

lemma tauRootPos_add_tauRootNeg : tauRootPos + tauRootNeg = 1 / 2 := by
  rw [tauRootPos_def, tauRootNeg_def]
  ring

lemma tauRootPos_mul_tauRootNeg : tauRootPos * tauRootNeg = 1 := by
  calc tauRootPos * tauRootNeg
      = (1 - (Complex.I * (Real.sqrt 15 : ℂ)) ^ 2) / 16 := by
          rw [tauRootPos_def, tauRootNeg_def]
          ring
    _ = 1 := by
          rw [I_mul_sqrt_15_sq]
          norm_num

lemma tauRootPos_sq : tauRootPos ^ 2 = (1 / 2) * tauRootPos - 1 := by
  calc tauRootPos ^ 2
      = (tauRootPos + tauRootNeg) * tauRootPos - tauRootPos * tauRootNeg := by ring
    _ = (1 / 2) * tauRootPos - 1 := by rw [tauRootPos_add_tauRootNeg, tauRootPos_mul_tauRootNeg]

lemma tauRootNeg_sq : tauRootNeg ^ 2 = (1 / 2) * tauRootNeg - 1 := by
  calc tauRootNeg ^ 2
      = (tauRootPos + tauRootNeg) * tauRootNeg - tauRootPos * tauRootNeg := by ring
    _ = (1 / 2) * tauRootNeg - 1 := by rw [tauRootPos_add_tauRootNeg, tauRootPos_mul_tauRootNeg]

lemma carlitzRootPos_eq_two_mul : carlitzRootPos = 2 * tauRootPos := by
  rw [carlitzRootPos_def, tauRootPos_def]
  ring

lemma carlitzRootNeg_eq_two_mul : carlitzRootNeg = 2 * tauRootNeg := by
  rw [carlitzRootNeg_def, tauRootNeg_def]
  ring

lemma carlitzRootPos_add_carlitzRootNeg : carlitzRootPos + carlitzRootNeg = 1 := by
  rw [carlitzRootPos_eq_two_mul, carlitzRootNeg_eq_two_mul, ← mul_add, tauRootPos_add_tauRootNeg]
  ring

lemma carlitzRootPos_mul_carlitzRootNeg : carlitzRootPos * carlitzRootNeg = 4 := by
  rw [carlitzRootPos_eq_two_mul, carlitzRootNeg_eq_two_mul]
  calc (2 * tauRootPos) * (2 * tauRootNeg)
      = 4 * (tauRootPos * tauRootNeg) := by ring
    _ = 4 := by rw [tauRootPos_mul_tauRootNeg, mul_one]

private lemma tauSeq_eq_tauRoot_pow_add_pair (m : ℕ) :
    (tauSeq m : ℂ) = tauRootPos ^ m + tauRootNeg ^ m ∧
      (tauSeq (m + 1) : ℂ) = tauRootPos ^ (m + 1) + tauRootNeg ^ (m + 1) := by
  induction m with
  | zero =>
    refine ⟨?_, ?_⟩
    · rw [tauSeq_zero, pow_zero, pow_zero]
      norm_num
    · simp [tauRootPos_add_tauRootNeg]
  | succ m ih =>
    refine ⟨ih.2, ?_⟩
    rw [tauSeq_add_two, Rat.cast_sub, Rat.cast_mul, ih.1, ih.2]
    have hhalf : ((1 / 2 : ℚ) : ℂ) = 1 / 2 := by norm_num
    rw [hhalf]
    calc (1 / 2 : ℂ) * (tauRootPos ^ (m + 1) + tauRootNeg ^ (m + 1)) -
          (tauRootPos ^ m + tauRootNeg ^ m)
        = tauRootPos ^ m * ((1 / 2) * tauRootPos - 1) +
            tauRootNeg ^ m * ((1 / 2) * tauRootNeg - 1) := by ring
      _ = tauRootPos ^ m * tauRootPos ^ 2 + tauRootNeg ^ m * tauRootNeg ^ 2 := by
            rw [← tauRootPos_sq, ← tauRootNeg_sq]
      _ = tauRootPos ^ (m + 2) + tauRootNeg ^ (m + 2) := by ring

/-- First closed-form identity in Eq. (12) (`\label{taum}`, line 421) in terms of
`tauRootPos` and `tauRootNeg`: $\tau_m = \alpha_+^m + \alpha_-^m$. -/
theorem tauSeq_eq_tauRoot_pow_add (m : ℕ) :
    (tauSeq m : ℂ) = tauRootPos ^ m + tauRootNeg ^ m :=
  (tauSeq_eq_tauRoot_pow_add_pair m).1

/-- First closed-form identity in Eq. (12) (`\label{taum}`, line 421):
$\tau_m = \left(\frac{1 + i\sqrt{15}}{4}\right)^m + \left(\frac{1 - i\sqrt{15}}{4}\right)^m$. -/
theorem tauSeq_eq_pow_add_pow (m : ℕ) :
    (tauSeq m : ℂ) =
      ((1 + Complex.I * (Real.sqrt 15 : ℂ)) / 4) ^ m +
        ((1 - Complex.I * (Real.sqrt 15 : ℂ)) / 4) ^ m :=
  tauSeq_eq_tauRoot_pow_add m

/-- Scaled root power-sum formula $2^m \tau_m = (2\alpha_+)^m + (2\alpha_-)^m$. -/
theorem two_pow_mul_tauSeq_eq_carlitzRoot_pow_add (m : ℕ) :
    ((2 : ℚ) ^ m * tauSeq m : ℂ) = carlitzRootPos ^ m + carlitzRootNeg ^ m := by
  push_cast
  rw [tauSeq_eq_tauRoot_pow_add, carlitzRootPos_eq_two_mul, carlitzRootNeg_eq_two_mul,
    mul_pow, mul_pow, mul_add]

/-- Scaled closed-form identity:
$2^m \tau_m = \left(\frac{1 + i\sqrt{15}}{2}\right)^m + \left(\frac{1 - i\sqrt{15}}{2}\right)^m$. -/
theorem two_pow_mul_tauSeq_eq_pow_add_pow (m : ℕ) :
    ((2 : ℚ) ^ m * tauSeq m : ℂ) =
      ((1 + Complex.I * (Real.sqrt 15 : ℂ)) / 2) ^ m +
        ((1 - Complex.I * (Real.sqrt 15 : ℂ)) / 2) ^ m :=
  two_pow_mul_tauSeq_eq_carlitzRoot_pow_add m

/-- Integer-sequence root power-sum formula:
$\mathrm{tauIntSeq}(m) = (2\alpha_+)^m + (2\alpha_-)^m$. -/
theorem tauIntSeq_eq_carlitzRoot_pow_add (m : ℕ) :
    (tauIntSeq m : ℂ) = carlitzRootPos ^ m + carlitzRootNeg ^ m := by
  have h : ((tauIntSeq m : ℚ) : ℂ) = carlitzRootPos ^ m + carlitzRootNeg ^ m := by
    rw [← two_pow_mul_tauSeq_eq_intCast]
    push_cast
    exact two_pow_mul_tauSeq_eq_carlitzRoot_pow_add m
  simpa using h

/-- **Duplication identity** for $\tau_m$: $\tau_{2k} = \tau_k^2 - 2$ for every
$k \in \mathbb{N}$. -/
theorem tauSeq_two_mul (k : ℕ) :
    tauSeq (2 * k) = tauSeq k ^ 2 - 2 := by
  apply Rat.cast_injective (α := ℂ)
  push_cast
  rw [tauSeq_eq_tauRoot_pow_add (2 * k), tauSeq_eq_tauRoot_pow_add k]
  have h1 : (tauRootPos * tauRootNeg) ^ k = 1 := by
    rw [tauRootPos_mul_tauRootNeg, one_pow]
  calc tauRootPos ^ (2 * k) + tauRootNeg ^ (2 * k)
      = (tauRootPos ^ k + tauRootNeg ^ k) ^ 2 - 2 * (tauRootPos ^ k * tauRootNeg ^ k) := by
          rw [mul_comm 2 k, pow_mul, pow_mul]
          ring
    _ = (tauRootPos ^ k + tauRootNeg ^ k) ^ 2 - 2 := by
          rw [← mul_pow, h1, mul_one]

/-- Scaled duplication identity:
$\mathrm{tauIntSeq}(2k) = \mathrm{tauIntSeq}(k)^2 - 2 \cdot 4^k$. -/
theorem tauIntSeq_two_mul (k : ℕ) :
    tauIntSeq (2 * k) = tauIntSeq k ^ 2 - 2 * 4 ^ k := by
  apply Int.cast_injective (α := ℚ)
  push_cast
  rw [← two_pow_mul_tauSeq_eq_intCast (2 * k), ← two_pow_mul_tauSeq_eq_intCast k,
    tauSeq_two_mul k]
  have h2 : (2 : ℚ) ^ (2 * k) = ((2 : ℚ) ^ k) ^ 2 := by
    rw [mul_comm 2 k, pow_mul]
  have h4 : (4 : ℚ) ^ k = ((2 : ℚ) ^ k) ^ 2 := by
    rw [show (4 : ℚ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm 2 k, pow_mul]
  rw [h2, h4]
  ring

private lemma one_add_pow_add_one_sub_pow {R : Type*} [CommRing R] (z : R) (m : ℕ) :
    (1 + z) ^ m + (1 - z) ^ m =
      2 * ∑ i ∈ Finset.range (m / 2 + 1), (Nat.choose m (2 * i) : R) * (z ^ 2) ^ i := by
  rw [add_comm 1 z, sub_eq_add_neg, add_comm 1 (-z), add_pow, add_pow, ← Finset.sum_add_distrib]
  have hsimp :
      (∑ k ∈ Finset.range (m + 1),
        (z ^ k * 1 ^ (m - k) * (Nat.choose m k : R) +
          (-z) ^ k * 1 ^ (m - k) * (Nat.choose m k : R))) =
      ∑ k ∈ Finset.range (m + 1), (Nat.choose m k : R) * (z ^ k + (-z) ^ k) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [one_pow, mul_one, mul_one]
    ring
  rw [hsimp, ← Finset.sum_filter_add_sum_filter_not (Finset.range (m + 1)) Even]
  have hodd :
      ∑ k ∈ (Finset.range (m + 1)).filter (fun k ↦ ¬Even k),
        (Nat.choose m k : R) * (z ^ k + (-z) ^ k) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk_odd : Odd k := Nat.not_even_iff_odd.mp (Finset.mem_filter.mp hk).2
    rw [hk_odd.neg_pow, add_neg_cancel, mul_zero]
  rw [hodd, add_zero, Finset.mul_sum]
  symm
  refine Finset.sum_bij (fun i _ ↦ 2 * i) ?_ ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_range] at hi
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, even_two_mul i⟩
  · intro i₁ _ i₂ _ h
    omega
  · intro k hk
    rw [Finset.mem_filter, Finset.mem_range] at hk
    rcases hk.2 with ⟨i, rfl⟩
    exact ⟨i, Finset.mem_range.mpr (by omega), two_mul i⟩
  · intro i _
    rw [pow_mul, pow_mul, neg_sq]
    ring

/-- Polynomial form of the binomial sum identity in Eq. (12) (`\label{taum}`, line 421), valid for
all $m \ge 0$:
$2^{2m} \tau_m = 2 \sum_{i=0}^{\lfloor m/2 \rfloor} \binom{m}{2i} (-15)^i$. -/
theorem two_pow_two_mul_mul_tauSeq_eq_two_mul_sum_choose (m : ℕ) :
    (2 : ℚ) ^ (2 * m) * tauSeq m =
      2 * ∑ i ∈ Finset.range (m / 2 + 1), (Nat.choose m (2 * i) : ℚ) * (-15 : ℚ) ^ i := by
  apply Rat.cast_injective (α := ℂ)
  push_cast
  rw [tauSeq_eq_pow_add_pow m]
  set z : ℂ := Complex.I * (Real.sqrt 15 : ℂ)
  have h4 : (2 : ℂ) ^ (2 * m) = 4 ^ m := by
    rw [pow_mul]
    norm_num
  have hmul :
      (4 : ℂ) ^ m * (((1 + z) / 4) ^ m + ((1 - z) / 4) ^ m) = (1 + z) ^ m + (1 - z) ^ m := by
    rw [div_pow, div_pow, mul_add, mul_div_cancel₀ _ (pow_ne_zero m (by norm_num)),
      mul_div_cancel₀ _ (pow_ne_zero m (by norm_num))]
  rw [h4, hmul, one_add_pow_add_one_sub_pow z m, I_mul_sqrt_15_sq]

/-- Second closed-form identity in Eq. (12) (`\label{taum}`, line 421): for all $m \ge 1$,
$\tau_m = \frac{1}{2^{2m-1}} \sum_{i=0}^{\lfloor m/2 \rfloor} \binom{m}{2i} (-15)^i$. -/
theorem tauSeq_eq_sum_choose {m : ℕ} (hm : 1 ≤ m) :
    tauSeq m =
      (1 / (2 : ℚ) ^ (2 * m - 1)) *
        ∑ i ∈ Finset.range (m / 2 + 1), (Nat.choose m (2 * i) : ℚ) * (-15 : ℚ) ^ i := by
  have h := two_pow_two_mul_mul_tauSeq_eq_two_mul_sum_choose m
  have hpow : (2 : ℚ) ^ (2 * m) = 2 * (2 : ℚ) ^ (2 * m - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ 2 * m), pow_succ']
  rw [hpow, mul_assoc] at h
  have h2 :
      (2 : ℚ) ^ (2 * m - 1) * tauSeq m =
        ∑ i ∈ Finset.range (m / 2 + 1), (Nat.choose m (2 * i) : ℚ) * (-15 : ℚ) ^ i :=
    mul_left_cancel₀ (by norm_num : (2 : ℚ) ≠ 0) h
  rw [← h2, one_div, inv_mul_cancel_left₀ (by positivity)]

private lemma star_tauRootPos : (starRingEnd ℂ) tauRootPos = tauRootNeg := by
  rw [tauRootPos_def, tauRootNeg_def, map_div₀, map_add, map_one, map_mul, Complex.conj_I,
    Complex.conj_ofReal, map_ofNat]
  ring

private lemma normSq_tauRootPos_pow (m : ℕ) :
    Complex.normSq (tauRootPos ^ m) = 1 := by
  have h := Complex.mul_conj (tauRootPos ^ m)
  rw [map_pow, star_tauRootPos, ← mul_pow, tauRootPos_mul_tauRootNeg, one_pow] at h
  exact_mod_cast h.symm

/-- For every $m \in \mathbb{N}$, $\tau_m^2 \le 4$. -/
theorem tauSeq_sq_le_four (m : ℕ) : tauSeq m ^ 2 ≤ 4 := by
  have hre : (tauSeq m : ℝ) = 2 * (tauRootPos ^ m).re := by
    have hc := congrArg Complex.re (tauSeq_eq_tauRoot_pow_add m)
    rw [← Complex.ofReal_ratCast, Complex.ofReal_re, Complex.add_re, ← star_tauRootPos,
      ← map_pow, Complex.conj_re] at hc
    linarith
  have hre_sq : (tauRootPos ^ m).re ^ 2 ≤ 1 := by
    have hnorm := normSq_tauRootPos_pow m
    rw [Complex.normSq_apply] at hnorm
    have him : 0 ≤ (tauRootPos ^ m).im * (tauRootPos ^ m).im := mul_self_nonneg _
    nlinarith
  have hreal : ((tauSeq m ^ 2 : ℚ) : ℝ) ≤ (4 : ℝ) := by
    push_cast
    rw [hre]
    nlinarith
  exact_mod_cast hreal

/-- For every $m \in \mathbb{N}$, $|\tau_m| \le 2$. -/
theorem abs_tauSeq_le_two (m : ℕ) : |tauSeq m| ≤ 2 := by
  have h : |tauSeq m| ^ 2 ≤ (2 : ℚ) ^ 2 := by
    rw [sq_abs]
    linarith [tauSeq_sq_le_four m]
  exact nonneg_le_nonneg_of_sq_le_sq (by norm_num) (by linarith)

/-- For every $m \ge 1$, $|\tau_m| < 2^m$ (used in Theorem 4 proof, line 610). -/
theorem abs_tauSeq_lt_two_pow_of_one_le {m : ℕ} (hm : 1 ≤ m) :
    |tauSeq m| < (2 : ℚ) ^ m := by
  rcases eq_or_lt_of_le hm with rfl | hm2
  · norm_num [tauSeq_one]
  · have hlt : (2 : ℚ) ^ 1 < (2 : ℚ) ^ m :=
      pow_lt_pow_right₀ (by norm_num) hm2
    exact lt_of_le_of_lt (abs_tauSeq_le_two m) (by simpa using hlt)

/-- For every $m \ge 2$, $|\tau_m| < 2^m$ (Section 3, line 610). -/
theorem abs_tauSeq_lt_two_pow {m : ℕ} (hm : 2 ≤ m) :
    |tauSeq m| < (2 : ℚ) ^ m :=
  abs_tauSeq_lt_two_pow_of_one_le (by omega)

/-- For every $m \in \mathbb{N}$, $|\mathrm{tauIntSeq}(m)| \le 2 \cdot 2^m$. -/
theorem abs_tauIntSeq_le_two_mul_two_pow (m : ℕ) :
    |tauIntSeq m| ≤ 2 * (2 : ℤ) ^ m := by
  have h : |(tauIntSeq m : ℚ)| ≤ (2 : ℚ) * (2 : ℚ) ^ m := by
    rw [← two_pow_mul_tauSeq_eq_intCast, abs_mul, abs_of_pos (by positivity), mul_comm (2 : ℚ)]
    exact mul_le_mul_of_nonneg_left (abs_tauSeq_le_two m) (by positivity)
  exact_mod_cast h

/-- For every $m \ge 2$, $|\mathrm{tauIntSeq}(m)| < 4^m$. -/
theorem abs_tauIntSeq_lt_four_pow {m : ℕ} (hm : 2 ≤ m) :
    |tauIntSeq m| < (4 : ℤ) ^ m := by
  have h : |(tauIntSeq m : ℚ)| < (4 : ℚ) ^ m := by
    rw [← two_pow_mul_tauSeq_eq_intCast, abs_mul, abs_of_pos (by positivity)]
    have h4 : (4 : ℚ) ^ m = (2 : ℚ) ^ m * (2 : ℚ) ^ m := by
      rw [← mul_pow]
      norm_num
    rw [h4]
    exact mul_lt_mul_of_pos_left (abs_tauSeq_lt_two_pow hm) (by positivity)
  exact_mod_cast h

end ClosedForm

/-! ### Binary Kloosterman and Carlitz trace-lift evaluations -/

section BinaryKloosterman

/-- The canonical nontrivial additive character $\psi_E(x) = (-1)^{\mathrm{Tr}_{E/\mathbb{F}_2}(x)}$
on a field $E$ of characteristic $2$. -/
noncomputable def stdAddChar₂ (E : Type*) [Field E] [CharP E 2] : AddChar E ℂ :=
  let _ : Algebra (ZMod 2) E := ZMod.algebra E 2
  AddChar.traceChar E (IsPrimitiveRoot.neg_one (R := ℂ) 0 (by decide))

lemma stdAddChar₂_def (E : Type*) [Field E] [CharP E 2] :
    stdAddChar₂ E =
      let _ : Algebra (ZMod 2) E := ZMod.algebra E 2
      AddChar.traceChar E (IsPrimitiveRoot.neg_one (R := ℂ) 0 (by decide)) := by
  rfl

/-- Over any finite field $E$ of characteristic $2$, the canonical additive character
`stdAddChar₂ E` is nontrivial ($\ne 1$). -/
theorem stdAddChar₂_ne_one (E : Type*) [Field E] [Finite E] [CharP E 2] :
    stdAddChar₂ E ≠ 1 := by
  let _ : Algebra (ZMod 2) E := ZMod.algebra E 2
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact AddChar.traceChar_ne_one (IsPrimitiveRoot.neg_one (R := ℂ) 0 (by decide))

/-- Over any finite field $E$ of characteristic $2$, `stdAddChar₂ E` is Frobenius-invariant:
$\psi_E(x^2) = \psi_E(x)$ for all $x \in E$. -/
theorem stdAddChar₂_sq {E : Type*} [Field E] [Finite E] [CharP E 2] (x : E) :
    stdAddChar₂ E (x ^ 2) = stdAddChar₂ E x := by
  let _ : Algebra (ZMod 2) E := ZMod.algebra E 2
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact AddChar.traceChar_apply_pow (IsPrimitiveRoot.neg_one (R := ℂ) 0 (by decide)) x

/-- Tower compatibility of `stdAddChar₂`: for any extension $E / F_0$ of finite fields of
characteristic $2$, $\psi_{F_0} \circ \mathrm{Tr}_{E/F_0} = \psi_E$. -/
theorem stdAddChar₂_comp_trace {F₀ E : Type*} [Field F₀] [Finite F₀] [CharP F₀ 2]
    [Field E] [Finite E] [CharP E 2] [Algebra F₀ E] :
    (stdAddChar₂ F₀).compAddMonoidHom (Algebra.trace F₀ E).toAddMonoidHom = stdAddChar₂ E := by
  let _ : Algebra (ZMod 2) F₀ := ZMod.algebra F₀ 2
  let _ : Algebra (ZMod 2) E := ZMod.algebra E 2
  ext x
  simp only [stdAddChar₂_def, AddChar.compAddMonoidHom_apply, LinearMap.toAddMonoidHom_coe,
    AddChar.traceChar_apply]
  rw [Algebra.trace_trace (R := ZMod 2) (S := F₀) (T := E)]

private lemma addChar_apply_eq_one_or_neg_one {E : Type*} [Ring E] [CharP E 2]
    (ψ : AddChar E ℂ) (x : E) : ψ x = 1 ∨ ψ x = -1 := by
  have hsq : (ψ x) ^ 2 = 1 := by
    rw [sq, ← AddChar.map_add_eq_mul, CharTwo.add_self_eq_zero, AddChar.map_zero_eq_one]
  exact sq_eq_one_iff.mp hsq

/-- **Uniqueness of nontrivial Frobenius-invariant additive characters** in characteristic $2$:
if $\psi \colon E \to \mathbb{C}^\times$ is a nontrivial additive character on a finite field $E$
of characteristic $2$ satisfying $\psi(x^2) = \psi(x)$ for all $x \in E$, then
$\psi = \mathrm{stdAddChar}_2(E)$. -/
theorem addChar_eq_stdAddChar₂_of_frob {E : Type*} [Field E] [Finite E] [CharP E 2]
    {ψ : AddChar E ℂ} (hψ : ψ ≠ 1) (hfrob : ∀ x : E, ψ (x ^ 2) = ψ x) :
    ψ = stdAddChar₂ E := by
  classical
  let _ : Fintype E := Fintype.ofFinite E
  let A : E → E := fun x ↦ x ^ 2 + x
  let I : Finset E := Finset.univ.image A
  have htwo_I : 2 * I.card = Fintype.card E := by
    have hmaps : ∀ x ∈ (Finset.univ : Finset E), A x ∈ I :=
      fun x hx ↦ Finset.mem_image_of_mem A hx
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise hmaps]
    have hfib : ∀ y ∈ I, (Finset.univ.filter fun x : E ↦ A x = y).card = 2 := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨x₀, _, rfl⟩
      have hset : (Finset.univ.filter fun x : E ↦ A x = A x₀) = {x₀, x₀ + 1} := by
        ext x
        rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        simp only [Finset.mem_univ, true_and, A]
        constructor
        · intro h
          have hfac : (x + x₀) * (x + x₀ + 1) = 0 := by
            calc (x + x₀) * (x + x₀ + 1)
                = (x + x₀) ^ 2 + (x + x₀) := by ring
              _ = (x ^ 2 + x) + (x₀ ^ 2 + x₀) := by
                    rw [add_pow_char]
                    ring
              _ = 0 := by rw [h, CharTwo.add_self_eq_zero]
          rcases mul_eq_zero.mp hfac with h1 | h2
          · left
            exact CharTwo.add_eq_zero.mp h1
          · right
            have h3 : x + (x₀ + 1) = 0 := by
              simpa [add_assoc] using h2
            exact CharTwo.add_eq_zero.mp h3
        · rintro (rfl | rfl)
          · rfl
          · rw [add_pow_char, one_pow]
            calc x₀ ^ 2 + 1 + (x₀ + 1)
                = x₀ ^ 2 + x₀ + (1 + 1) := by ring
              _ = x₀ ^ 2 + x₀ := by rw [CharTwo.add_self_eq_zero, add_zero]
      rw [hset, Finset.card_pair]
      intro h
      have h1 : (1 : E) = 0 := by linear_combination -h
      exact one_ne_zero h1
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]
  have hker : ∀ φ : AddChar E ℂ, φ ≠ 1 → (∀ x : E, φ (x ^ 2) = φ x) →
      (Finset.univ.filter fun x : E ↦ φ x = 1) = I := by
    intro φ hφ hφ_frob
    let K : Finset E := Finset.univ.filter fun x : E ↦ φ x = 1
    have hsub : I ⊆ K := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨x, _, rfl⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      dsimp only [A]
      rw [AddChar.map_add_eq_mul, hφ_frob x, ← sq]
      rcases addChar_apply_eq_one_or_neg_one φ x with h1 | h1 <;> rw [h1] <;> norm_num
    have hsum_zero : ∑ x : E, φ x = 0 := AddChar.sum_eq_zero_of_ne_one hφ
    have hsum_one_add : ∑ x : E, (1 + φ x) = (Fintype.card E : ℂ) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
        hsum_zero, add_zero]
    have hsplit : ∑ x : E, (1 + φ x) = (2 * K.card : ℂ) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : E ↦ φ x = 1)]
      have h1 : ∑ x ∈ K, (1 + φ x) = (2 * K.card : ℂ) := by
        have hcongr : ∑ x ∈ K, (1 + φ x) = ∑ _x ∈ K, (2 : ℂ) := by
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          rw [(Finset.mem_filter.mp hx).2]
          norm_num
        rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_comm]
      have h2 : ∑ x ∈ Finset.univ.filter (fun x : E ↦ ¬φ x = 1), (1 + φ x) = 0 := by
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        have hne : φ x ≠ 1 := (Finset.mem_filter.mp hx).2
        rcases addChar_apply_eq_one_or_neg_one φ x with h1' | h2'
        · exact False.elim (hne h1')
        · rw [h2', add_neg_cancel]
      rw [h1, h2, add_zero]
    have hcard_eq : K.card = I.card := by
      have hc : (2 * K.card : ℂ) = (2 * I.card : ℂ) := by
        have hI : (2 * I.card : ℂ) = (Fintype.card E : ℂ) := by exact_mod_cast htwo_I
        exact hsplit.symm.trans (hsum_one_add.trans hI.symm)
      have hnat : 2 * K.card = 2 * I.card := by exact_mod_cast hc
      omega
    exact (Finset.eq_of_subset_of_card_le hsub (by rw [hcard_eq])).symm
  have hK :
      (Finset.univ.filter fun x : E ↦ ψ x = 1) =
        (Finset.univ.filter fun x : E ↦ stdAddChar₂ E x = 1) :=
    (hker ψ hψ hfrob).trans (hker (stdAddChar₂ E) (stdAddChar₂_ne_one E) stdAddChar₂_sq).symm
  ext x
  have hx : ψ x = 1 ↔ stdAddChar₂ E x = 1 := by
    have hmem := Finset.ext_iff.mp hK x
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hmem
  rcases addChar_apply_eq_one_or_neg_one ψ x with h1 | h1 <;>
    rcases addChar_apply_eq_one_or_neg_one (stdAddChar₂ E) x with h2 | h2
  · rw [h1, h2]
  · exfalso
    have : stdAddChar₂ E x = 1 := hx.mp h1
    rw [h2] at this
    norm_num at this
  · exfalso
    have : ψ x = 1 := hx.mpr h2
    rw [h1] at this
    norm_num at this
  · rw [h1, h2]

private lemma eq_zero_or_one_or_omega_of_pow_four_eq {E : Type*} [Field E] [CharP E 2]
    {ω : E} (hω : ω ^ 2 + ω + 1 = 0) {x : E} (hx : x ^ 4 = x) :
    x = 0 ∨ x = 1 ∨ x = ω ∨ x = ω + 1 := by
  have hω2 : ω ^ 2 + ω = 1 := CharTwo.add_eq_zero.mp (by linear_combination hω)
  have h1 : x * (x + 1) = x ^ 2 + x := by ring
  have h2 : (x + ω) * (x + (ω + 1)) = (x ^ 2 + x) + 1 := by
    calc (x + ω) * (x + (ω + 1))
        = (x + ω) ^ 2 + (x + ω) := by ring
      _ = (x ^ 2 + x) + (ω ^ 2 + ω) := by
            rw [add_pow_char]
            ring
      _ = (x ^ 2 + x) + 1 := by rw [hω2]
  have hfac : x * (x + 1) * (x + ω) * (x + (ω + 1)) = 0 := by
    calc x * (x + 1) * (x + ω) * (x + (ω + 1))
        = (x * (x + 1)) * ((x + ω) * (x + (ω + 1))) := by ring
      _ = (x ^ 2 + x) * ((x ^ 2 + x) + 1) := by rw [h1, h2]
      _ = (x ^ 2 + x) ^ 2 + (x ^ 2 + x) := by ring
      _ = (x ^ 2) ^ 2 + (x ^ 2 + x ^ 2) + x := by
            rw [add_pow_char]
            ring
      _ = x ^ 4 + x := by
            rw [CharTwo.add_self_eq_zero, add_zero]
            ring
      _ = 0 := by rw [hx, CharTwo.add_self_eq_zero]
  rcases mul_eq_zero.mp hfac with h123 | h4
  · rcases mul_eq_zero.mp h123 with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1' | h2'
      · exact Or.inl h1'
      · exact Or.inr (Or.inl (CharTwo.add_eq_zero.mp h2'))
    · exact Or.inr (Or.inr (Or.inl (CharTwo.add_eq_zero.mp h3)))
  · exact Or.inr (Or.inr (Or.inr (CharTwo.add_eq_zero.mp h4)))

private lemma pow_four_eq_self_of_sq_add_self_add_one {E : Type*} [Field E] [CharP E 2]
    {ω : E} (hω : ω ^ 2 + ω + 1 = 0) : ω ^ 4 = ω := by
  have hω2 : ω ^ 2 = ω + 1 := CharTwo.add_eq_zero.mp (by linear_combination hω)
  calc ω ^ 4 = (ω ^ 2) ^ 2 := by ring
    _ = (ω + 1) ^ 2 := by rw [hω2]
    _ = ω ^ 2 + 1 := by rw [add_pow_char, one_pow]
    _ = (ω + 1) + 1 := by rw [hω2]
    _ = ω := by rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]

private lemma omega_ne_zero {E : Type*} [Field E] {ω : E} (hω : ω ^ 2 + ω + 1 = 0) :
    ω ≠ 0 := by
  rintro rfl
  norm_num at hω

private lemma omega_ne_one {E : Type*} [Field E] [CharP E 2] {ω : E}
    (hω : ω ^ 2 + ω + 1 = 0) : ω ≠ 1 := by
  rintro rfl
  have h1 : (1 : E) + 1 + 1 = 0 := by simpa using hω
  rw [CharTwo.add_self_eq_zero, zero_add] at h1
  exact one_ne_zero h1

/-- Over a finite field $F_0$ of cardinality $4$, for any root $\omega \in F_0$ of
$\omega^2 + \omega + 1 = 0$ and any nontrivial additive character
$\psi_0 \colon F_0 \to \mathbb{C}^\times$ with $\psi_0(1) = 1$, the Kloosterman sum
$K_{F_0}(\psi_0; 1, \omega)$ equals $-1$. -/
theorem kloostermanSum_gf4_eq_neg_one {F₀ : Type*} [Field F₀] [Fintype F₀] [Fintype F₀ˣ]
    (hcard₀ : Fintype.card F₀ = 4) {ψ₀ : AddChar F₀ ℂ} (hψ₀ : ψ₀ ≠ 1) (hψ₀_one : ψ₀ 1 = 1)
    {ω : F₀} (hω : ω ^ 2 + ω + 1 = 0) :
    AddChar.kloostermanSum ψ₀ 1 ω = -1 := by
  classical
  have : CharP F₀ 2 := charP_two_of_card_eq (q := 2) (m := 1) rfl le_rfl hcard₀
  have hω0 : ω ≠ 0 := omega_ne_zero hω
  have hω1 : ω ≠ 1 := omega_ne_one hω
  have hω1_ne_0 : ω + 1 ≠ 0 := fun h ↦ hω1 (CharTwo.add_eq_zero.mp h)
  have hω1_ne_1 : ω + 1 ≠ 1 := fun h ↦ hω0 (by linear_combination h)
  have hω_ne_ω1 : ω ≠ ω + 1 := fun h ↦ one_ne_zero (by linear_combination -h)
  have huniv : (Finset.univ : Finset F₀) = {0, 1, ω, ω + 1} := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have hx4 : x ^ 4 = x := by
      rw [← hcard₀]
      exact FiniteField.pow_card x
    exact eq_zero_or_one_or_omega_of_pow_four_eq hω hx4
  have h0_not : (0 : F₀) ∉ ({1, ω, ω + 1} : Finset F₀) := by
    simp [hω0.symm, hω1_ne_0.symm]
  have h1_not : (1 : F₀) ∉ ({ω, ω + 1} : Finset F₀) := by
    simp [hω1.symm, hω1_ne_1.symm]
  have hω_not : ω ∉ ({ω + 1} : Finset F₀) := by
    simp [hω_ne_ω1]
  have hψ₀_ω1 : ψ₀ (ω + 1) = ψ₀ ω := by
    rw [AddChar.map_add_eq_mul, hψ₀_one, mul_one]
  have hψ₀_ω : ψ₀ ω = -1 := by
    have hsum : ∑ x : F₀, ψ₀ x = 0 := AddChar.sum_eq_zero_of_ne_one hψ₀
    rw [huniv, Finset.sum_insert h0_not, Finset.sum_insert h1_not, Finset.sum_insert hω_not,
      Finset.sum_singleton, AddChar.map_zero_eq_one, hψ₀_one, hψ₀_ω1] at hsum
    linear_combination (1 / 2 : ℂ) * hsum
  have hinv_ω1 : (ω + 1)⁻¹ = ω := by
    apply inv_eq_of_mul_eq_one_right
    calc (ω + 1) * ω = ω ^ 2 + ω := by ring
      _ = 1 := CharTwo.add_eq_zero.mp (by linear_combination hω)
  have hsum_kloos :
      ∑ x : F₀, ψ₀ (1 * x + ω * x⁻¹) = 1 + AddChar.kloostermanSum ψ₀ 1 ω := by
    rw [Fintype.sum_eq_zero_add_sum_units, mul_zero, inv_zero, mul_zero, add_zero,
      AddChar.map_zero_eq_one, AddChar.kloostermanSum_def]
    simp only [Units.val_inv_eq_inv_val]
  rw [huniv, Finset.sum_insert h0_not, Finset.sum_insert h1_not, Finset.sum_insert hω_not,
    Finset.sum_singleton] at hsum_kloos
  have ht0 : ψ₀ (1 * (0 : F₀) + ω * (0 : F₀)⁻¹) = 1 := by
    simp
  have ht1 : ψ₀ (1 * (1 : F₀) + ω * (1 : F₀)⁻¹) = -1 := by
    rw [mul_one, inv_one, mul_one, add_comm 1 ω, hψ₀_ω1, hψ₀_ω]
  have htω : ψ₀ (1 * ω + ω * ω⁻¹) = -1 := by
    rw [one_mul, mul_inv_cancel₀ hω0, hψ₀_ω1, hψ₀_ω]
  have htω1 : ψ₀ (1 * (ω + 1) + ω * (ω + 1)⁻¹) = 1 := by
    rw [one_mul, hinv_ω1]
    have hz : ω + 1 + ω * ω = 0 := by
      calc ω + 1 + ω * ω = ω ^ 2 + ω + 1 := by ring
        _ = 0 := hω
    rw [hz, AddChar.map_zero_eq_one]
  rw [ht0, ht1, htω, htω1] at hsum_kloos
  linear_combination -hsum_kloos

/-- Carlitz trace-lift evaluation over any degree-$n$ extension $E / F_0$ of a $4$-element finite
field $F_0$: for $\omega \in F_0$ with $\omega^2 + \omega + 1 = 0$ and nontrivial
$\psi_0 \colon F_0 \to \mathbb{C}^\times$ with $\psi_0(1) = 1$,
$K_E(\psi_0 \circ \mathrm{Tr}_{E/F_0}; 1, \omega) = -2^n \tau_n$. -/
theorem kloostermanSum_comp_trace_gf4_eq_neg_two_pow_mul_tauSeq
    {F₀ E : Type*} [Field F₀] [Fintype F₀] [Field E] [Finite E] [Fintype Eˣ]
    [Algebra F₀ E] (hcard₀ : Fintype.card F₀ = 4) {ψ₀ : AddChar F₀ ℂ} (hψ₀ : ψ₀ ≠ 1)
    (hψ₀_one : ψ₀ 1 = 1) {ω : F₀} (hω : ω ^ 2 + ω + 1 = 0) {n : ℕ} (hn : 1 ≤ n)
    (hfin : Module.finrank F₀ E = n) :
    AddChar.kloostermanSum (ψ₀.compAddMonoidHom (Algebra.trace F₀ E).toAddMonoidHom)
        1 (algebraMap F₀ E ω) = -((2 : ℚ) ^ n * tauSeq n : ℂ) := by
  let _ : Fintype F₀ˣ := Fintype.ofFinite F₀ˣ
  have hK₀ : AddChar.kloostermanSum ψ₀ 1 ω = -1 :=
    kloostermanSum_gf4_eq_neg_one hcard₀ hψ₀ hψ₀_one hω
  have hsum : carlitzRootPos + carlitzRootNeg = -AddChar.kloostermanSum ψ₀ 1 ω := by
    rw [carlitzRootPos_add_carlitzRootNeg, hK₀, neg_neg]
  have hmul : carlitzRootPos * carlitzRootNeg = (Fintype.card F₀ : ℂ) := by
    rw [carlitzRootPos_mul_carlitzRootNeg, hcard₀]
    norm_num
  have h1 : (algebraMap F₀ E 1) = 1 := map_one (algebraMap F₀ E)
  rw [← h1, AddChar.kloostermanSum_comp_trace_eq_neg_pow_add_pow hψ₀ one_ne_zero
    (omega_ne_zero hω) hsum hmul hn hfin, two_pow_mul_tauSeq_eq_carlitzRoot_pow_add]

/-- The degree-$2$ subfield $\mathbb{F}_4 = \{x \in E : x^4 = x\}$ inside any field $E$ of
characteristic $2$. -/
def gf4Subfield (E : Type*) [Field E] [CharP E 2] : Subfield E where
  carrier := {x : E | x ^ 4 = x}
  zero_mem' := by norm_num
  one_mem' := by norm_num
  add_mem' {x y} hx hy := by
    change (x + y) ^ 4 = x + y
    have h4 : (4 : ℕ) = 2 ^ 2 := rfl
    rw [h4, add_pow_char_pow]
    change x ^ 4 + y ^ 4 = x + y
    rw [hx, hy]
  neg_mem' {x} hx := by
    change (-x) ^ 4 = -x
    rw [CharTwo.neg_eq, hx]
  mul_mem' {x y} hx hy := by
    change (x * y) ^ 4 = x * y
    rw [mul_pow, hx, hy]
  inv_mem' {x} hx := by
    change x⁻¹ ^ 4 = x⁻¹
    rw [inv_pow, hx]

@[simp]
lemma mem_gf4Subfield_iff {E : Type*} [Field E] [CharP E 2] {x : E} :
    x ∈ gf4Subfield E ↔ x ^ 4 = x :=
  Iff.rfl

/-- **Carlitz evaluation of binary Kloosterman sums at
$\omega \in \mathbb{F}_4 \setminus \mathbb{F}_2$**: for any finite field $E$ of cardinality $4^n$
($n \ge 1$), any root $\omega \in E$ of $\omega^2 + \omega + 1 = 0$, and any nontrivial
Frobenius-invariant additive character $\psi \colon E \to \mathbb{C}^\times$ (in particular
$\psi = \mathrm{stdAddChar}_2(E)$), $K_E(\psi; 1, \omega) = -2^n \tau_n$. -/
theorem kloostermanSum_eq_neg_two_pow_mul_tauSeq
    {E : Type*} [Field E] [Fintype E] [Fintype Eˣ] {n : ℕ} (hn : 1 ≤ n)
    (hcard : Fintype.card E = 4 ^ n)
    {ψ : AddChar E ℂ} (hψ : ψ ≠ 1) (hfrob : ∀ x : E, ψ (x ^ 2) = ψ x)
    {ω : E} (hω : ω ^ 2 + ω + 1 = 0) :
    AddChar.kloostermanSum ψ 1 ω = -((2 : ℚ) ^ n * tauSeq n : ℂ) := by
  classical
  have hcard_sq : Fintype.card E = (2 ^ n) ^ 2 := by
    rw [hcard, show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_mul, mul_comm 2 n, pow_mul]
  have : CharP E 2 := charP_two_of_card_eq rfl hn hcard_sq
  let F₀ := gf4Subfield E
  have : CharP F₀ 2 := Subfield.charP F₀ 2
  have hω_mem : ω ∈ F₀ := pow_four_eq_self_of_sq_add_self_add_one hω
  let ω₀ : F₀ := ⟨ω, hω_mem⟩
  have hω₀ : ω₀ ^ 2 + ω₀ + 1 = 0 := by
    ext
    exact hω
  have hω₀_ne_0 : ω₀ ≠ 0 := omega_ne_zero hω₀
  have hω₀_ne_1 : ω₀ ≠ 1 := omega_ne_one hω₀
  have hω₀1_ne_0 : ω₀ + 1 ≠ 0 := fun h ↦ hω₀_ne_1 (CharTwo.add_eq_zero.mp h)
  have hω₀1_ne_1 : ω₀ + 1 ≠ 1 := fun h ↦ hω₀_ne_0 (by linear_combination h)
  have hω₀_ne_ω₀1 : ω₀ ≠ ω₀ + 1 := fun h ↦ one_ne_zero (by linear_combination -h)
  have hcard₀ : Fintype.card F₀ = 4 := by
    have huniv : (Finset.univ : Finset F₀) = {0, 1, ω₀, ω₀ + 1} := by
      ext x
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      have hx4 : x ^ 4 = x := by
        ext
        exact x.2
      exact eq_zero_or_one_or_omega_of_pow_four_eq hω₀ hx4
    rw [← Finset.card_univ, huniv,
      Finset.card_insert_of_notMem (by simp [hω₀_ne_0.symm, hω₀1_ne_0.symm]),
      Finset.card_insert_of_notMem (by simp [hω₀_ne_1.symm, hω₀1_ne_1.symm]),
      Finset.card_pair hω₀_ne_ω₀1]
  have hfin : Module.finrank F₀ E = n := by
    have hpow := Module.natCard_eq_pow_finrank (K := F₀) (V := E)
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hcard, hcard₀] at hpow
    exact Nat.pow_right_injective (by decide : 1 < 4) hpow.symm
  have hψ₀_one : stdAddChar₂ F₀ 1 = 1 := by
    have h1 : (1 : F₀) = ω₀ ^ 2 + ω₀ :=
      CharTwo.add_eq_zero.mp (by linear_combination hω₀)
    rw [h1, AddChar.map_add_eq_mul, stdAddChar₂_sq, ← sq]
    rcases addChar_apply_eq_one_or_neg_one (stdAddChar₂ F₀) ω₀ with h | h <;> rw [h] <;> norm_num
  have hψ_eq : ψ = (stdAddChar₂ F₀).compAddMonoidHom (Algebra.trace F₀ E).toAddMonoidHom := by
    rw [stdAddChar₂_comp_trace, addChar_eq_stdAddChar₂_of_frob hψ hfrob]
  rw [hψ_eq]
  exact kloostermanSum_comp_trace_gf4_eq_neg_two_pow_mul_tauSeq hcard₀ (stdAddChar₂_ne_one F₀)
    hψ₀_one hω₀ hn hfin

/-- Two-parameter form of `kloostermanSum_eq_neg_two_pow_mul_tauSeq`: for any $a, b \in E$ with
$(ab)^2 + ab + 1 = 0$, $K_E(\psi; a, b) = -2^n \tau_n$. -/
theorem kloostermanSum_eq_neg_two_pow_mul_tauSeq_of_mul
    {E : Type*} [Field E] [Fintype E] [Fintype Eˣ] {n : ℕ} (hn : 1 ≤ n)
    (hcard : Fintype.card E = 4 ^ n)
    {ψ : AddChar E ℂ} (hψ : ψ ≠ 1) (hfrob : ∀ x : E, ψ (x ^ 2) = ψ x)
    {a b : E} (hab : (a * b) ^ 2 + a * b + 1 = 0) :
    AddChar.kloostermanSum ψ a b = -((2 : ℚ) ^ n * tauSeq n : ℂ) := by
  have ha0 : a ≠ 0 := by
    rintro rfl
    norm_num at hab
  let u : Eˣ := Units.mk0 a ha0
  have hu : (u : E) = a := rfl
  rw [← hu, AddChar.kloostermanSum_unit_left, hu]
  exact kloostermanSum_eq_neg_two_pow_mul_tauSeq hn hcard hψ hfrob hab

/-- Over $F = \mathbb{F}_{q^2}$ with $q = 2^m$ ($m \ge 1$) and $|F| = q^2$, for any root
$\omega \in F$ of $\omega^2 + \omega + 1 = 0$ and any nontrivial Frobenius-invariant additive
character $\psi \colon F \to \mathbb{C}^\times$,
$K_F(\psi; 1, \omega) = -q \tau_m$. -/
theorem kloostermanSum_fq_sq_eq_neg_q_mul_tauSeq
    {F : Type*} [Field F] [Fintype F] [Fintype Fˣ] {q m : ℕ} (hq : q = 2 ^ m) (hm : 1 ≤ m)
    (hcard : Fintype.card F = q ^ 2)
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) (hfrob : ∀ x : F, ψ (x ^ 2) = ψ x)
    {ω : F} (hω : ω ^ 2 + ω + 1 = 0) :
    AddChar.kloostermanSum ψ 1 ω = -((q : ℚ) * tauSeq m : ℂ) := by
  have hcard4 : Fintype.card F = 4 ^ m := by
    rw [hcard, hq, ← pow_mul, mul_comm m 2, pow_mul]
    rfl
  rw [kloostermanSum_eq_neg_two_pow_mul_tauSeq hm hcard4 hψ hfrob hω, hq]
  push_cast
  rfl

/-- Over $E_q = \mathbb{F}_q$ with $q = 2^m$ and $m \ge 1$ even, for any root $\omega \in E_q$ of
$\omega^2 + \omega + 1 = 0$ and any nontrivial Frobenius-invariant additive character
$\psi_q \colon E_q \to \mathbb{C}^\times$,
$K_{E_q}(\psi_q; 1, \omega)^2 = q (\tau_m + 2)$. -/
theorem kloostermanSum_fq_sq_eq_q_mul_tauSeq_add_two
    {E_q : Type*} [Field E_q] [Fintype E_q] [Fintype E_qˣ] {q m : ℕ} (hq : q = 2 ^ m) (hm : 1 ≤ m)
    (heven : Even m) (hcard : Fintype.card E_q = q)
    {ψ_q : AddChar E_q ℂ} (hψ : ψ_q ≠ 1) (hfrob : ∀ x : E_q, ψ_q (x ^ 2) = ψ_q x)
    {ω : E_q} (hω : ω ^ 2 + ω + 1 = 0) :
    AddChar.kloostermanSum ψ_q 1 ω ^ 2 = ((q : ℚ) * (tauSeq m + 2) : ℂ) := by
  rcases heven with ⟨k, hk⟩
  rw [← two_mul] at hk
  subst hk
  have hk1 : 1 ≤ k := by omega
  have hcard4 : Fintype.card E_q = 4 ^ k := by
    rw [hcard, hq, pow_mul]
    rfl
  rw [kloostermanSum_eq_neg_two_pow_mul_tauSeq hk1 hcard4 hψ hfrob hω, neg_sq, tauSeq_two_mul k,
    hq]
  push_cast
  have h2 : (2 : ℂ) ^ (2 * k) = ((2 : ℂ) ^ k) ^ 2 := by
    rw [mul_comm 2 k, pow_mul]
  rw [h2]
  ring

end BinaryKloosterman

end Papers.arxiv_2604_13967

end
