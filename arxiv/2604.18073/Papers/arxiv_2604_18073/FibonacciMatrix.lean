module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tian Caolin, "Pick-up Sticks and the
   General Fibonacci Numbers", arXiv:2604.18073, https://arxiv.org/abs/2604.18073. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Interval.Finset.SuccPred
import Mathlib.Tactic.Linarith

/-!
# Generalized Fibonacci Recurrence and Companion Matrix $A_k$

This module formalizes the $k$-step Fibonacci-type recurrence, the $k \times k$ companion
transition matrix $A_k$, and the algebraic identity expressing entries of the column vectors
$R^l = A_k^{l - 1} R^1$ (and their backward extension $R^{t + 2 - k} = A_k^t e_0$) in terms of the
$k$-step Fibonacci sequence, together with positivity bounds for all denominator factors in the
main probability formula.

## Main declarations

* `kStepFib`: $k$-step Fibonacci-type recurrence indexed by `l : ℤ`, with `kStepFib_of_nonpos`,
  `kStepFib_zero`, `kStepFib_one`, `kStepFib_rec`, `kStepFib_pos`, and `kStepFib_two_eq_fib`.
* `matA`: $k \times k$ transition matrix $A_k$, with `matA_apply` and `matA_mulVec_apply`.
* `vecR`, `vecRExt`: matrix-power vectors $R^l = A_k^{l - 1} \mathbf{1}$ and their extension
  $R^{t + 2 - k} = A_k^t e_0$, with `vecRExt_of_lt`, `vecRExt_sub_one`, `vecRExt_add_sub_one`.
* `vecRExt_apply_last`, `vecRExt_apply_pred`, `vecRExt_apply_lt`: extended entry formulas for
  all `t : ℕ`.
* `vecR_apply_last`, `vecR_apply_pred`, `vecR_apply_lt`: entry formulas for $R^l$ ($l \ge 1$).
* `one_le_vecR`, `one_le_vecRExt_of_le`, `thm1DenomFactor_eq_vecRExt`, `one_le_thm1DenomFactor`:
  positivity bounds for $R^l$ and the trailing denominator factors.

## Source correspondence

* `main.tex`:
  * Definition 1 ($k$-step Fibonacci-type recurrence) — `kStepFib`, `kStepFib_of_nonpos`,
    `kStepFib_one`, `kStepFib_rec`, `kStepFib_two_eq_fib`.
  * Eq. (1) (companion transition matrix $A_k$) — `matA`, `matA_apply`, `matA_mulVec_apply`.
  * Lemma 2 and its proof — `vecR`, `vecRExt`, `vecRExt_of_lt`,
    `vecRExt_add_sub_one`, `vecRExt_apply_last`, `vecRExt_apply_pred`, `vecRExt_apply_lt`,
    `vecR_apply_last`, `vecR_apply_pred`, `vecR_apply_lt`.
  * Positivity of integration factors (`one_le_vecR`, `one_le_thm1DenomFactor`).
-/

public section

open scoped Matrix

namespace Papers.arxiv_2604_18073

/-! ### The $k$-step Fibonacci-type recurrence -/

private def kStepFibNat (k : ℕ) (n : ℕ) : ℕ :=
  match n with
  | 0 => 0
  | 1 => 1
  | m + 2 => ∑ j ∈ (Finset.Icc 1 k).attach, kStepFibNat k (m + 2 - j.1)
termination_by n
decreasing_by
  have hj : 1 ≤ j.1 := (Finset.mem_Icc.mp j.2).1
  omega

private lemma kStepFibNat_add_two (k m : ℕ) :
    kStepFibNat k (m + 2) = ∑ j ∈ Finset.Icc 1 k, kStepFibNat k (m + 2 - j) := by
  rw [kStepFibNat]
  exact Finset.sum_attach (Finset.Icc 1 k) (fun j => kStepFibNat k (m + 2 - j))

/-- The $k$-step Fibonacci-type recurrence `kStepFib k l` ($k \ge 2$, $l \in \mathbb{Z}$),
satisfying `0` for `l ≤ 0`, `1` for `l = 1`, and `∑ j ∈ Finset.Icc 1 k, kStepFib k (l - j)`
for `l ≥ 2`. -/
def kStepFib (k : ℕ) (l : ℤ) : ℕ :=
  kStepFibNat k l.toNat

/-- Base values of `kStepFib k l` for `l ≤ 0`. -/
@[simp]
theorem kStepFib_of_nonpos {k : ℕ} {l : ℤ} (hl : l ≤ 0) : kStepFib k l = 0 := by
  rw [kStepFib, Int.toNat_of_nonpos hl, kStepFibNat]

/-- Zero index value of `kStepFib`. -/
theorem kStepFib_zero (k : ℕ) : kStepFib k 0 = 0 :=
  kStepFib_of_nonpos le_rfl

/-- Initial condition `kStepFib k 1 = 1`. -/
@[simp]
theorem kStepFib_one (k : ℕ) : kStepFib k 1 = 1 := by
  rw [kStepFib]
  change kStepFibNat k 1 = 1
  rw [kStepFibNat]

/-- Recurrence relation for `kStepFib k l` when `2 ≤ l`. -/
theorem kStepFib_rec {k : ℕ} {l : ℤ} (hl : 2 ≤ l) :
    kStepFib k l = ∑ j ∈ Finset.Icc 1 k, kStepFib k (l - j) := by
  let m : ℕ := (l - 2).toNat
  have hln : l.toNat = m + 2 := by omega
  have hlm : l = (m + 2 : ℕ) := by omega
  rw [kStepFib, hln, kStepFibNat_add_two]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [kStepFib]
  have hsub : (l - (j : ℤ)).toNat = m + 2 - j := by
    by_cases hnonneg : 0 ≤ l - (j : ℤ)
    · rw [hlm] at hnonneg ⊢
      omega
    · have hlt : l - (j : ℤ) < 0 := lt_of_not_ge hnonneg
      rw [Int.toNat_of_nonpos hlt.le]
      omega
  rw [hsub]

/-- Value of `kStepFib k 2` for `1 ≤ k`. -/
@[simp]
theorem kStepFib_two {k : ℕ} (hk : 1 ≤ k) : kStepFib k 2 = 1 := by
  rw [kStepFib_rec le_rfl]
  have h1 : 1 ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨le_rfl, hk⟩
  rw [← Finset.add_sum_erase (Finset.Icc 1 k) (fun j => kStepFib k (2 - (j : ℤ))) h1]
  have hzero : ∀ j ∈ (Finset.Icc 1 k).erase 1, kStepFib k (2 - (j : ℤ)) = 0 := by
    intro j hj
    have hjne : j ≠ 1 := (Finset.mem_erase.mp hj).1
    have hjge : 1 ≤ j := (Finset.mem_Icc.mp (Finset.mem_erase.mp hj).2).1
    exact kStepFib_of_nonpos (by omega)
  rw [Finset.sum_eq_zero hzero, add_zero]
  norm_num

private lemma kStepFib_natCast_pos {k : ℕ} (hk : 1 ≤ k) :
    ∀ n : ℕ, 1 ≤ n → 0 < kStepFib k (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    rcases n with _ | _ | m
    · omega
    · simp
    · rw [show ((m + 2 : ℕ) : ℤ) = (m : ℤ) + 2 by omega, kStepFib_rec (by omega)]
      have h1 : 1 ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨le_rfl, hk⟩
      have hm : 0 < kStepFib k (((m : ℤ) + 2) - (1 : ℕ)) := by
        have heq : (m : ℤ) + 2 - (1 : ℕ) = ((m + 1 : ℕ) : ℤ) := by omega
        rw [heq]
        exact ih (m + 1) (by omega) (by omega)
      exact lt_of_lt_of_le hm
        (Finset.single_le_sum (f := fun j : ℕ => kStepFib k ((m : ℤ) + 2 - (j : ℤ)))
          (fun _ _ => Nat.zero_le _) h1)

/-- Positivity of `kStepFib k l` for `1 ≤ k` and `1 ≤ l`. -/
theorem kStepFib_pos {k : ℕ} (hk : 1 ≤ k) {l : ℤ} (hl : 1 ≤ l) : 0 < kStepFib k l := by
  have hl' : l = (l.toNat : ℤ) := by omega
  rw [hl']
  exact kStepFib_natCast_pos hk l.toNat (by omega)

private lemma kStepFib_two_natCast (n : ℕ) : kStepFib 2 (n : ℤ) = Nat.fib n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | m
    · simp
    · simp
    · have hIcc : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
      have hrec := kStepFib_rec (k := 2) (l := ((m + 2 : ℕ) : ℤ)) (by omega)
      rw [hrec, hIcc, Finset.sum_pair (by decide)]
      have h1 : ((m + 2 : ℕ) : ℤ) - (1 : ℕ) = ((m + 1 : ℕ) : ℤ) := by omega
      have h2 : ((m + 2 : ℕ) : ℤ) - (2 : ℕ) = (m : ℤ) := by omega
      rw [h1, h2, ih (m + 1) (by omega), ih m (by omega), Nat.fib_add_two, add_comm]

/-- For `k = 2` and `0 ≤ l`, `kStepFib 2 l` agrees with `Nat.fib l.toNat`. -/
theorem kStepFib_two_eq_fib {l : ℤ} (hl : 0 ≤ l) : kStepFib 2 l = Nat.fib l.toNat := by
  have hl' : l = (l.toNat : ℤ) := by omega
  conv_lhs => rw [hl']
  exact kStepFib_two_natCast l.toNat

/-! ### Companion transition matrix $A_k$ and power vectors $R^l$ -/

/-- The $k \times k$ companion transition matrix $A_k$ with entries
`A_k i j = (if j = i - 1 then 1 else 0) + (if j = k - 1 then (k - 1 - i) else 0)`. -/
@[expose] def matA (k : ℕ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j =>
    (if j.1 = i.1 - 1 then 1 else 0) +
    (if j.1 = k - 1 then (k - 1 - i.1 : ℝ) else 0)

/-- Entry formula for `matA k`. -/
@[simp, grind =]
theorem matA_apply (k : ℕ) (i j : Fin k) :
    matA k i j =
      (if j.1 = i.1 - 1 then 1 else 0) +
      (if j.1 = k - 1 then (k - 1 - i.1 : ℝ) else 0) :=
  rfl

/-- Coordinatewise action of `matA k` on a vector `v : Fin k → ℝ` for `2 ≤ k`. -/
theorem matA_mulVec_apply {k : ℕ} (hk : 2 ≤ k) (v : Fin k → ℝ) (i : Fin k) :
    (matA k *ᵥ v) i =
      v ⟨i.1 - 1, by omega⟩ + (k - 1 - i.1 : ℝ) * v ⟨k - 1, by omega⟩ := by
  rw [Matrix.mulVec_apply_eq_sum]
  simp only [matA_apply, add_mul, Finset.sum_add_distrib]
  have h1 : (∑ j : Fin k, (if j.1 = i.1 - 1 then (1 : ℝ) else 0) * v j) =
      v ⟨i.1 - 1, by omega⟩ := by
    have hsum : (∑ j : Fin k, (if j.1 = i.1 - 1 then (1 : ℝ) else 0) * v j) =
        ∑ j : Fin k, if j = ⟨i.1 - 1, by omega⟩ then v j else 0 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [Fin.ext_iff]
    rw [hsum, Finset.sum_ite_eq']
    simp
  have h2 : (∑ j : Fin k, (if j.1 = k - 1 then (k - 1 - i.1 : ℝ) else 0) * v j) =
      (k - 1 - i.1 : ℝ) * v ⟨k - 1, by omega⟩ := by
    have hsum : (∑ j : Fin k, (if j.1 = k - 1 then (k - 1 - i.1 : ℝ) else 0) * v j) =
        ∑ j : Fin k, if j = ⟨k - 1, by omega⟩ then (k - 1 - i.1 : ℝ) * v j else 0 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [Fin.ext_iff]
    rw [hsum, Finset.sum_ite_eq']
    simp
  rw [h1, h2]

/-- The vector $R^l = A_k^{l - 1} \mathbf{1} \in \mathbb{R}^k$ for $l \ge 1$. -/
@[expose] def vecR (k : ℕ) (l : ℤ) : Fin k → ℝ :=
  (matA k ^ (l - 1).toNat) *ᵥ (fun _ => 1)

/-- Definition unfolding lemma for `vecR`. -/
theorem vecR_def (k : ℕ) (l : ℤ) :
    vecR k l = (matA k ^ (l - 1).toNat) *ᵥ (fun _ => 1) :=
  rfl

/-- Base vector $R^1 = (1, \dots, 1)^T$. -/
@[simp]
theorem vecR_one (k : ℕ) : vecR k 1 = fun _ => 1 := by
  simp [vecR]

/-- One-step transition `vecR k (l + 1) = matA k *ᵥ vecR k l` for `1 ≤ l`. -/
theorem vecR_add_one {k : ℕ} {l : ℤ} (hl : 1 ≤ l) :
    vecR k (l + 1) = matA k *ᵥ vecR k l := by
  have htoNat : (l + 1 - 1).toNat = (l - 1).toNat + 1 := by omega
  rw [vecR, htoNat, pow_succ', ← Matrix.mulVec_mulVec, ← vecR]

/-- Extended sequence `vecRExt k t = A_k^t e_0`, corresponding to $R^{t + 2 - k}$. -/
@[expose] def vecRExt (k t : ℕ) : Fin k → ℝ :=
  (matA k ^ t) *ᵥ fun i => if i.1 = 0 then 1 else 0

/-- Definition unfolding lemma for `vecRExt`. -/
theorem vecRExt_def (k t : ℕ) :
    vecRExt k t = (matA k ^ t) *ᵥ fun i => if i.1 = 0 then 1 else 0 :=
  rfl

/-- For `0 < k`, `vecRExt k t` equals `(matA k ^ t) *ᵥ Pi.single ⟨0, hk⟩ 1`. -/
theorem vecRExt_eq_mulVec_single {k : ℕ} (hk : 0 < k) (t : ℕ) :
    vecRExt k t = (matA k ^ t) *ᵥ Pi.single ⟨0, hk⟩ 1 := by
  rw [vecRExt]
  congr 1
  ext i
  simp [Pi.single_apply, Fin.ext_iff]

/-- When `[NeZero k]`, `vecRExt k t` equals `(matA k ^ t) *ᵥ Pi.single 0 1`. -/
theorem vecRExt_eq_mulVec_single' (k t : ℕ) [NeZero k] :
    vecRExt k t = (matA k ^ t) *ᵥ Pi.single 0 1 := by
  rw [vecRExt]
  congr 1
  ext i
  simp only [Pi.single_apply, Fin.ext_iff, Fin.val_zero]

/-- Initial vector `vecRExt k 0 = e_0`. -/
@[simp]
theorem vecRExt_zero (k : ℕ) :
    vecRExt k 0 = fun i => if i.1 = 0 then 1 else 0 := by
  simp [vecRExt]

/-- One-step transition `vecRExt k (t + 1) = matA k *ᵥ vecRExt k t`. -/
theorem vecRExt_succ (k t : ℕ) :
    vecRExt k (t + 1) = matA k *ᵥ vecRExt k t := by
  rw [vecRExt, pow_succ', ← Matrix.mulVec_mulVec, ← vecRExt]

/-- Multi-step transition `vecRExt k (s + t) = (matA k ^ s) *ᵥ vecRExt k t`. -/
theorem vecRExt_add (k s t : ℕ) :
    vecRExt k (s + t) = (matA k ^ s) *ᵥ vecRExt k t := by
  rw [vecRExt, pow_add, ← Matrix.mulVec_mulVec, ← vecRExt]

/-- Prefix values of `vecRExt k t`: for `t < k`, the first `t + 1` coordinates are `1` and the
rest are `0`. -/
theorem vecRExt_of_lt {k t : ℕ} (hk : 2 ≤ k) (ht : t < k) (i : Fin k) :
    vecRExt k t i = if i.1 ≤ t then 1 else 0 := by
  induction t generalizing i with
  | zero =>
    rw [vecRExt_zero]
    simp
  | succ t ih =>
    rw [vecRExt_succ, matA_mulVec_apply hk]
    have hlast : vecRExt k t ⟨k - 1, by omega⟩ = 0 := by
      rw [ih (by omega) ⟨k - 1, by omega⟩]
      simp [show ¬ (k - 1 ≤ t) by omega]
    rw [hlast, mul_zero, add_zero, ih (by omega) ⟨i.1 - 1, by omega⟩]
    by_cases hi : i.1 ≤ t + 1
    · have hi' : i.1 - 1 ≤ t := by omega
      simp [hi, hi']
    · have hi' : ¬ (i.1 - 1 ≤ t) := by omega
      simp [hi, hi']

/-- At `t = k - 1`, `vecRExt k (k - 1)` is the all-ones vector `R^1`. -/
@[simp]
theorem vecRExt_sub_one {k : ℕ} (hk : 2 ≤ k) :
    vecRExt k (k - 1) = fun _ => 1 := by
  ext i
  rw [vecRExt_of_lt hk (by omega) i]
  have hi : i.1 ≤ k - 1 := by omega
  simp [hi]

/-- Shift identification `vecRExt k (t + (k - 1)) = vecR k (t + 1)` for `2 ≤ k`. -/
theorem vecRExt_add_sub_one {k : ℕ} (hk : 2 ≤ k) (t : ℕ) :
    vecRExt k (t + (k - 1)) = vecR k (t + 1) := by
  rw [vecRExt_add, vecRExt_sub_one hk, vecR_def]
  have htoNat : ((t : ℤ) + 1 - 1).toNat = t := by omega
  rw [htoNat]

/-! ### Extended Lemma 2 and specialization to `vecR` -/

private lemma vecRExt_top_eq_unroll {k : ℕ} (hk : 2 ≤ k) (s : ℕ) :
    ∀ r, ∀ (_hr : r ≤ k - 1),
      vecRExt k (s + k) ⟨k - 1, by omega⟩ =
        vecRExt k (s + k - r) ⟨k - 1 - r, by omega⟩ +
          ∑ j ∈ Finset.Ico 1 r, (j : ℝ) * vecRExt k (s + k - 1 - j) ⟨k - 1, by omega⟩ := by
  intro r
  induction r with
  | zero =>
    intro _
    simp
  | succ r ih =>
    intro hr
    have hstep := ih (by omega)
    have hsub : s + k - r = s + k - (r + 1) + 1 := by omega
    have hmul :
        vecRExt k (s + k - r) ⟨k - 1 - r, by omega⟩ =
          vecRExt k (s + k - (r + 1)) ⟨k - 1 - (r + 1), by omega⟩ +
            (r : ℝ) * vecRExt k (s + k - 1 - r) ⟨k - 1, by omega⟩ := by
      rw [hsub, vecRExt_succ, matA_mulVec_apply hk]
      have hidx : (⟨(k - 1 - r) - 1, by omega⟩ : Fin k) = ⟨k - 1 - (r + 1), by omega⟩ := by
        apply Fin.ext
        dsimp
        omega
      have hcoeff : (k - 1 - ((k - 1 - r : ℕ) : ℝ)) = (r : ℝ) := by
        have hle : r ≤ k - 1 := by omega
        have hk1 : 1 ≤ k := by omega
        have h1 : ((k - 1 - r : ℕ) : ℝ) = (k : ℝ) - 1 - (r : ℝ) := by
          rw [Nat.cast_sub hle, Nat.cast_sub hk1, Nat.cast_one]
        rw [h1]
        ring
      have htime : s + k - (r + 1) = s + k - 1 - r := by omega
      rw [hidx, hcoeff, htime]
    rw [hstep, hmul]
    rcases Nat.eq_zero_or_pos r with rfl | hrpos
    · simp
    · rw [Finset.sum_Ico_succ_top hrpos]
      ring

private lemma vecRExt_col1_telescope {k : ℕ} (hk : 2 ≤ k) (s : ℕ) :
    ∀ r, 1 ≤ r → ∀ (_hr : r ≤ k - 1),
      vecRExt k (s + 1) ⟨1, by omega⟩ +
          ∑ i ∈ Finset.Ico 1 r,
            ((k - 1 - i : ℕ) : ℝ) * vecRExt k (s + i) ⟨k - 1, by omega⟩ =
        vecRExt k (s + r) ⟨r, by omega⟩ +
          ∑ i ∈ Finset.Ico 1 r, vecRExt k (s + i) ⟨k - 1, by omega⟩ := by
  intro r
  induction r with
  | zero =>
    intro hr _
    omega
  | succ r ih =>
    intro _ hr2
    rcases Nat.eq_zero_or_pos r with rfl | hrpos
    · simp
    · have hih := ih hrpos (by omega)
      rw [Finset.sum_Ico_succ_top hrpos, Finset.sum_Ico_succ_top hrpos]
      have hstep :
          vecRExt k (s + r) ⟨r, by omega⟩ +
              ((k - 1 - r : ℕ) : ℝ) * vecRExt k (s + r) ⟨k - 1, by omega⟩ =
            vecRExt k (s + (r + 1)) ⟨r + 1, by omega⟩ + vecRExt k (s + r) ⟨k - 1, by omega⟩ := by
        have htime : s + (r + 1) = (s + r) + 1 := by omega
        rw [htime, vecRExt_succ, matA_mulVec_apply hk]
        have hidx : (⟨r + 1 - 1, by omega⟩ : Fin k) = ⟨r, by omega⟩ := rfl
        have hcoeff : ((k - 1 - r : ℕ) : ℝ) = (k - 1 - ((r + 1 : ℕ) : ℝ)) + 1 := by
          have h2 : 1 ≤ k := by omega
          have hrk : r ≤ k - 1 := by omega
          rw [Nat.cast_sub hrk, Nat.cast_sub h2, Nat.cast_one, Nat.cast_add, Nat.cast_one]
          ring
        rw [hidx, hcoeff]
        ring
      linarith

private lemma vecRExt_last_rec {k : ℕ} (hk : 2 ≤ k) (s : ℕ) :
    vecRExt k (s + k) ⟨k - 1, by omega⟩ =
      ∑ j ∈ Finset.Icc 1 k, vecRExt k (s + k - j) ⟨k - 1, by omega⟩ := by
  have h1 := vecRExt_top_eq_unroll hk s (k - 1) le_rfl
  have hksub : s + k - (k - 1) = s + 1 := by omega
  have hkidx : (⟨k - 1 - (k - 1), by omega⟩ : Fin k) = ⟨0, by omega⟩ := by
    apply Fin.ext
    dsimp
    omega
  rw [hksub, hkidx] at h1
  have hrev :
      ∑ j ∈ Finset.Ico 1 (k - 1), (j : ℝ) * vecRExt k (s + k - 1 - j) ⟨k - 1, by omega⟩ =
        ∑ i ∈ Finset.Ico 1 (k - 1),
          ((k - 1 - i : ℕ) : ℝ) * vecRExt k (s + i) ⟨k - 1, by omega⟩ := by
    refine Finset.sum_bij (fun j _ => k - 1 - j) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_Ico] at hj ⊢
      omega
    · intro j₁ hj₁ j₂ hj₂ heq
      rw [Finset.mem_Ico] at hj₁ hj₂
      omega
    · intro i hi
      rw [Finset.mem_Ico] at hi
      refine ⟨k - 1 - i, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro j hj
      rw [Finset.mem_Ico] at hj
      have hj' : j = k - 1 - (k - 1 - j) := by omega
      have htime : s + k - 1 - j = s + (k - 1 - j) := by omega
      rw [htime]
      congr 1
      exact congrArg ((↑) : ℕ → ℝ) hj'
  have h01 :
      vecRExt k (s + 1) ⟨0, by omega⟩ =
        vecRExt k (s + 1) ⟨1, by omega⟩ + vecRExt k s ⟨k - 1, by omega⟩ := by
    rw [vecRExt_succ, matA_mulVec_apply hk, matA_mulVec_apply hk]
    simp only [Nat.cast_zero, sub_zero, Nat.cast_one]
    have hidx0 : (⟨(0 : ℕ) - 1, by omega⟩ : Fin k) = ⟨0, by omega⟩ := rfl
    have hidx1 : (⟨(1 : ℕ) - 1, by omega⟩ : Fin k) = ⟨0, by omega⟩ := rfl
    rw [hidx0, hidx1]
    ring
  have h2 := vecRExt_col1_telescope hk s (k - 1) (by omega) le_rfl
  have htop :
      vecRExt k (s + (k - 1)) ⟨k - 1, by omega⟩ +
          ∑ i ∈ Finset.Ico 1 (k - 1), vecRExt k (s + i) ⟨k - 1, by omega⟩ =
        ∑ i ∈ Finset.Ico 0 k, vecRExt k (s + i) ⟨k - 1, by omega⟩ -
          vecRExt k s ⟨k - 1, by omega⟩ := by
    have hbot :
        ∑ i ∈ Finset.Ico 0 k, vecRExt k (s + i) ⟨k - 1, by omega⟩ =
          vecRExt k s ⟨k - 1, by omega⟩ +
            ∑ i ∈ Finset.Ico 1 k, vecRExt k (s + i) ⟨k - 1, by omega⟩ := by
      rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < k), add_zero]
    have hico :
        ∑ i ∈ Finset.Ico 1 k, vecRExt k (s + i) ⟨k - 1, by omega⟩ =
          ∑ i ∈ Finset.Ico 1 (k - 1), vecRExt k (s + i) ⟨k - 1, by omega⟩ +
            vecRExt k (s + (k - 1)) ⟨k - 1, by omega⟩ := by
      have hico_eq : Finset.Ico 1 (k - 1 + 1) = Finset.Ico 1 k := by
        congr 1
        omega
      rw [← hico_eq]
      exact Finset.sum_Ico_succ_top (by omega : 1 ≤ k - 1) _
    rw [hbot, hico]
    ring
  have hrange :
      ∑ i ∈ Finset.Ico 0 k, vecRExt k (s + i) ⟨k - 1, by omega⟩ =
        ∑ j ∈ Finset.Icc 1 k, vecRExt k (s + k - j) ⟨k - 1, by omega⟩ := by
    refine Finset.sum_bij (fun i _ => k - i) ?_ ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_Ico] at hi
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro i₁ hi₁ i₂ hi₂ heq
      rw [Finset.mem_Ico] at hi₁ hi₂
      omega
    · intro j hj
      rw [Finset.mem_Icc] at hj
      refine ⟨k - j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro i hi
      rw [Finset.mem_Ico] at hi
      have htime : s + i = s + k - (k - i) := by omega
      rw [htime]
  linarith

/-- Extended last-coordinate formula: for `2 ≤ k` and all `t : ℕ`,
`vecRExt k t ⟨k - 1, _⟩ = kStepFib k (t + 2 - k)`. -/
theorem vecRExt_apply_last {k : ℕ} (hk : 2 ≤ k) (t : ℕ) :
    vecRExt k t ⟨k - 1, by omega⟩ = (kStepFib k ((t : ℤ) + 2 - k) : ℝ) := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    by_cases htk : t < k
    · rw [vecRExt_of_lt hk htk ⟨k - 1, by omega⟩]
      by_cases heq : t = k - 1
      · subst heq
        have h1 : ((k - 1 : ℕ) : ℤ) + 2 - k = 1 := by omega
        simp [h1]
      · have hle : ¬ (k - 1 ≤ t) := by omega
        have hnonpos : (t : ℤ) + 2 - k ≤ 0 := by omega
        simp [hle, kStepFib_of_nonpos hnonpos]
    · have hk_le : k ≤ t := Nat.le_of_not_lt htk
      let s := t - k
      have hts : t = s + k := by omega
      rw [hts, vecRExt_last_rec hk s]
      have hrec : kStepFib k ((s + k : ℤ) + 2 - k) =
          ∑ j ∈ Finset.Icc 1 k, kStepFib k (((s + k : ℕ) : ℤ) + 2 - k - j) := by
        have hcast : ((s + k : ℕ) : ℤ) = (s : ℤ) + k := by omega
        rw [hcast]
        exact kStepFib_rec (by omega)
      have hcast : ((s + k : ℕ) : ℤ) = (s : ℤ) + k := by omega
      rw [hcast, hrec, Nat.cast_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_Icc] at hj
      have hlt : s + k - j < t := by omega
      rw [ih (s + k - j) hlt]
      have heq : ((s + k - j : ℕ) : ℤ) + 2 - k = ((s + k : ℕ) : ℤ) + 2 - k - j := by omega
      rw [heq]

/-- Extended penultimate-coordinate formula: for `2 ≤ k` and all `t : ℕ`,
`vecRExt k t ⟨k - 2, _⟩ = kStepFib k (t + 3 - k)`. -/
theorem vecRExt_apply_pred {k : ℕ} (hk : 2 ≤ k) (t : ℕ) :
    vecRExt k t ⟨k - 2, by omega⟩ = (kStepFib k ((t : ℤ) + 3 - k) : ℝ) := by
  have hstep : vecRExt k (t + 1) ⟨k - 1, by omega⟩ = vecRExt k t ⟨k - 2, by omega⟩ := by
    rw [vecRExt_succ, matA_mulVec_apply hk]
    have hidx : (⟨(k - 1) - 1, by omega⟩ : Fin k) = ⟨k - 2, by omega⟩ := by
      apply Fin.ext
      dsimp
      omega
    have hcoeff : ((k : ℝ) - 1 - ((k - 1 : ℕ) : ℝ)) = 0 := by
      have hk1 : 1 ≤ k := by omega
      rw [Nat.cast_sub hk1, Nat.cast_one]
      ring
    rw [hidx, hcoeff, zero_mul, add_zero]
  rw [← hstep, vecRExt_apply_last hk (t + 1)]
  have harg : ((t + 1 : ℕ) : ℤ) + 2 - k = (t : ℤ) + 3 - k := by omega
  rw [harg]

private lemma vecRExt_apply_sub {k : ℕ} (hk : 2 ≤ k) :
    ∀ d, ∀ (_hd : d ≤ k - 2), ∀ t : ℕ,
      vecRExt k t ⟨k - 2 - d, by omega⟩ =
        (kStepFib k ((t : ℤ) + 1 - ((k - 2 - d : ℕ) : ℤ)) : ℝ) -
          ∑ j ∈ Finset.Icc 1 d,
            ((d + 1 - j : ℕ) : ℝ) * (kStepFib k ((t : ℤ) + j + 1 - k) : ℝ) := by
  intro d
  induction d with
  | zero =>
    intro _ t
    simp only [Nat.sub_zero, Finset.Icc_eq_empty_of_lt (by decide : 0 < 1), Finset.sum_empty,
      sub_zero]
    rw [vecRExt_apply_pred hk t]
    have harg : (t : ℤ) + 1 - ((k - 2 : ℕ) : ℤ) = (t : ℤ) + 3 - k := by omega
    rw [harg]
  | succ d ih =>
    intro hd t
    have hstep :
        vecRExt k (t + 1) ⟨k - 2 - d, by omega⟩ =
          vecRExt k t ⟨k - 2 - (d + 1), by omega⟩ +
            ((d + 1 : ℕ) : ℝ) * vecRExt k t ⟨k - 1, by omega⟩ := by
      rw [vecRExt_succ, matA_mulVec_apply hk]
      have hidx : (⟨(k - 2 - d) - 1, by omega⟩ : Fin k) = ⟨k - 2 - (d + 1), by omega⟩ := by
        apply Fin.ext
        dsimp
        omega
      have hcoeff : ((k : ℝ) - 1 - ((k - 2 - d : ℕ) : ℝ)) = ((d + 1 : ℕ) : ℝ) := by
        have hle : d ≤ k - 2 := by omega
        have h2k : 2 ≤ k := hk
        rw [Nat.cast_sub hle, Nat.cast_sub h2k, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one]
        ring
      rw [hidx, hcoeff]
    have hlast := vecRExt_apply_last hk t
    rw [hlast] at hstep
    have hih := ih (by omega) (t + 1)
    have hmain : (kStepFib k (((t + 1 : ℕ) : ℤ) + 1 - ((k - 2 - d : ℕ) : ℤ)) : ℝ) =
        (kStepFib k ((t : ℤ) + 1 - ((k - 2 - (d + 1) : ℕ) : ℤ)) : ℝ) := by
      have harg : ((t + 1 : ℕ) : ℤ) + 1 - ((k - 2 - d : ℕ) : ℤ) =
          (t : ℤ) + 1 - ((k - 2 - (d + 1) : ℕ) : ℤ) := by
        omega
      rw [harg]
    have hshift :
        ∑ j ∈ Finset.Icc 1 d,
            ((d + 1 - j : ℕ) : ℝ) * (kStepFib k (((t + 1 : ℕ) : ℤ) + j + 1 - k) : ℝ) =
          ∑ j ∈ Finset.Icc 2 (d + 1),
            ((d + 1 + 1 - j : ℕ) : ℝ) * (kStepFib k ((t : ℤ) + j + 1 - k) : ℝ) := by
      refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_Icc] at hj ⊢
        omega
      · intro j₁ _ j₂ _ heq
        omega
      · intro j hj
        rw [Finset.mem_Icc] at hj
        refine ⟨j - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro j _
        have harg : ((t + 1 : ℕ) : ℤ) + (j : ℤ) + 1 - k = (t : ℤ) + ((j + 1 : ℕ) : ℤ) + 1 - k := by
          omega
        have hcoeff : d + 1 - j = d + 1 + 1 - (j + 1) := by omega
        rw [harg, hcoeff]
    have hcombine :
        ((d + 1 : ℕ) : ℝ) * (kStepFib k ((t : ℤ) + 2 - k) : ℝ) +
            ∑ j ∈ Finset.Icc 2 (d + 1),
              ((d + 1 + 1 - j : ℕ) : ℝ) * (kStepFib k ((t : ℤ) + j + 1 - k) : ℝ) =
          ∑ j ∈ Finset.Icc 1 (d + 1),
            ((d + 1 + 1 - j : ℕ) : ℝ) * (kStepFib k ((t : ℤ) + j + 1 - k) : ℝ) := by
      have hne : (1 : ℕ) ∉ Finset.Icc 2 (d + 1) := by simp
      have hIcc : insert (1 : ℕ) (Finset.Icc 2 (d + 1)) = Finset.Icc 1 (d + 1) := by
        simpa using Finset.insert_Icc_add_one_left_eq_Icc (by omega : 1 ≤ d + 1)
      rw [← hIcc, Finset.sum_insert hne]
      have hterm1 :
          ((d + 1 + 1 - 1 : ℕ) : ℝ) * (kStepFib k ((t : ℤ) + (1 : ℕ) + 1 - k) : ℝ) =
            ((d + 1 : ℕ) : ℝ) * (kStepFib k ((t : ℤ) + 2 - k) : ℝ) := by
        have hc : d + 1 + 1 - 1 = d + 1 := by omega
        have ha : (t : ℤ) + ((1 : ℕ) : ℤ) + 1 - k = (t : ℤ) + 2 - k := by omega
        rw [hc, ha]
      rw [hterm1]
    linarith

/-- Extended early-coordinate formula (`i.1 ≤ k - 3`): for `2 ≤ k` and all `t : ℕ`,
`vecRExt k t i = kStepFib k (t + 1 - i) - ∑ j ∈ Icc 1 (k - 2 - i), (k - 1 - i - j) F_k^{t+j+1-k}`.
-/
theorem vecRExt_apply_lt {k : ℕ} (hk : 2 ≤ k) (t : ℕ) {i : Fin k} (hi : i.1 ≤ k - 3) :
    vecRExt k t i =
      (kStepFib k ((t : ℤ) + 1 - i.1) : ℝ) -
        ∑ j ∈ Finset.Icc 1 (k - 2 - i.1),
          ((k - 1 - i.1 - j : ℕ) : ℝ) * (kStepFib k ((t : ℤ) + j + 1 - k) : ℝ) := by
  let d := k - 2 - i.1
  have hd : d ≤ k - 2 := by omega
  have hidx : (⟨k - 2 - d, by omega⟩ : Fin k) = i := by
    apply Fin.ext
    dsimp [d]
    omega
  have hsub := vecRExt_apply_sub hk d hd t
  rw [hidx] at hsub
  rw [hsub]
  have hfirst : ((k - 2 - d : ℕ) : ℤ) = (i.1 : ℤ) := by
    dsimp [d]
    omega
  rw [hfirst]
  dsimp [d]
  simp_rw [show k - 2 - i.1 + 1 = k - 1 - i.1 by omega]

/-- Last-coordinate entry formula: `vecR k l ⟨k - 1, _⟩ = kStepFib k l` for `2 ≤ k` and
`1 ≤ l`. -/
theorem vecR_apply_last {k : ℕ} (hk : 2 ≤ k) {l : ℤ} (hl : 1 ≤ l) :
    vecR k l ⟨k - 1, by omega⟩ = (kStepFib k l : ℝ) := by
  let t := (l - 1).toNat
  have hlt : (t : ℤ) + 1 = l := by omega
  rw [← hlt, ← vecRExt_add_sub_one hk t, vecRExt_apply_last hk (t + (k - 1))]
  have harg : ((t + (k - 1) : ℕ) : ℤ) + 2 - k = (t : ℤ) + 1 := by omega
  rw [harg]

/-- Penultimate-coordinate entry formula: `vecR k l ⟨k - 2, _⟩ = kStepFib k (l + 1)` for `2 ≤ k`
and `1 ≤ l`. -/
theorem vecR_apply_pred {k : ℕ} (hk : 2 ≤ k) {l : ℤ} (hl : 1 ≤ l) :
    vecR k l ⟨k - 2, by omega⟩ = (kStepFib k (l + 1) : ℝ) := by
  let t := (l - 1).toNat
  have hlt : (t : ℤ) + 1 = l := by omega
  rw [← hlt, ← vecRExt_add_sub_one hk t, vecRExt_apply_pred hk (t + (k - 1))]
  have harg : ((t + (k - 1) : ℕ) : ℤ) + 3 - k = (t : ℤ) + 1 + 1 := by omega
  rw [harg]

/-- Early-coordinate entry formula (`i.1 ≤ k - 3`): for `2 ≤ k` and `1 ≤ l`,
`vecR k l i = kStepFib k (l + k - 1 - i) - ∑ j ∈ Icc 1 (k - 2 - i), (k - 1 - i - j) F_k^{l+j-1}`.
-/
theorem vecR_apply_lt {k : ℕ} (hk : 2 ≤ k) {l : ℤ} (hl : 1 ≤ l)
    {i : Fin k} (hi : i.1 ≤ k - 3) :
    vecR k l i =
      (kStepFib k (l + k - 1 - i.1) : ℝ) -
        ∑ j ∈ Finset.Icc 1 (k - 2 - i.1),
          ((k - 1 - i.1 - j : ℕ) : ℝ) * (kStepFib k (l + j - 1) : ℝ) := by
  let t := (l - 1).toNat
  have hlt : (t : ℤ) + 1 = l := by omega
  rw [← hlt, ← vecRExt_add_sub_one hk t, vecRExt_apply_lt hk (t + (k - 1)) hi]
  have harg1 : ((t + (k - 1) : ℕ) : ℤ) + 1 - i.1 = (t : ℤ) + 1 + k - 1 - i.1 := by omega
  rw [harg1]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have harg2 : ((t + (k - 1) : ℕ) : ℤ) + (j : ℤ) + 1 - k = (t : ℤ) + 1 + j - 1 := by omega
  rw [harg2]

/-! ### Positivity bounds and trailing denominator factors -/

private lemma one_le_vecR_nat {k : ℕ} (hk : 2 ≤ k) (t : ℕ) (i : Fin k) :
    1 ≤ vecR k ((t : ℤ) + 1) i := by
  induction t generalizing i with
  | zero =>
    simp
  | succ t ih =>
    have hstep : vecR k (((t + 1 : ℕ) : ℤ) + 1) = matA k *ᵥ vecR k ((t : ℤ) + 1) := by
      have hcast : ((t + 1 : ℕ) : ℤ) + 1 = ((t : ℤ) + 1) + 1 := by omega
      rw [hcast]
      exact vecR_add_one (by omega)
    rw [hstep, matA_mulVec_apply hk]
    have h1 : 1 ≤ vecR k ((t : ℤ) + 1) ⟨i.1 - 1, by omega⟩ := ih ⟨i.1 - 1, by omega⟩
    have h2 : 0 ≤ vecR k ((t : ℤ) + 1) ⟨k - 1, by omega⟩ :=
      le_trans zero_le_one (ih ⟨k - 1, by omega⟩)
    have hc : 0 ≤ (k - 1 - i.1 : ℝ) := by
      have hik : i.1 ≤ k - 1 := by omega
      have hk1 : 1 ≤ k := by omega
      have hsub : ((k - 1 - i.1 : ℕ) : ℝ) = (k : ℝ) - 1 - (i.1 : ℝ) := by
        rw [Nat.cast_sub hik, Nat.cast_sub hk1, Nat.cast_one]
      rw [← hsub]
      exact Nat.cast_nonneg _
    nlinarith

/-- Every entry of `vecR k l` is at least `1` for `2 ≤ k` and `1 ≤ l`. -/
theorem one_le_vecR {k : ℕ} (hk : 2 ≤ k) {l : ℤ} (hl : 1 ≤ l) (i : Fin k) :
    1 ≤ vecR k l i := by
  have hlt : ((l - 1).toNat : ℤ) + 1 = l := by omega
  rw [← hlt]
  exact one_le_vecR_nat hk (l - 1).toNat i

/-- Entry `i` of `vecRExt k t` is at least `1` whenever `k - 1 ≤ t` or `i.1 ≤ t`. -/
theorem one_le_vecRExt_of_le {k t : ℕ} (hk : 2 ≤ k) {i : Fin k}
    (hi : k - 1 ≤ t ∨ i.1 ≤ t) : 1 ≤ vecRExt k t i := by
  by_cases htk : t < k - 1
  · have hit : i.1 ≤ t := hi.resolve_left (by omega)
    rw [vecRExt_of_lt hk (by omega) i]
    simp [hit]
  · have hle : k - 1 ≤ t := Nat.le_of_not_lt htk
    have hts : t = (t - (k - 1)) + (k - 1) := by omega
    rw [hts, vecRExt_add_sub_one hk (t - (k - 1))]
    exact one_le_vecR hk (by omega) i

/-- For `2 ≤ k`, `1 ≤ n`, and `1 ≤ i ≤ k - 2`, the `i`-th trailing denominator factor in the
polygon-avoidance probability formula equals `vecRExt k (n - 1) ⟨i - 1, _⟩`. -/
theorem thm1DenomFactor_eq_vecRExt {k n i : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n)
    (hi1 : 1 ≤ i) (hi2 : i ≤ k - 2) :
    (kStepFib k ((n : ℤ) - i + 1) : ℝ) -
        ∑ j ∈ Finset.Icc 1 (k - i - 1),
          ((k - i - j : ℕ) : ℝ) * (kStepFib k ((n : ℤ) - k + j) : ℝ) =
      vecRExt k (n - 1) ⟨i - 1, by omega⟩ := by
  rw [vecRExt_apply_lt hk (n - 1) (i := ⟨i - 1, by omega⟩) (by dsimp; omega)]
  have harg1 : ((n - 1 : ℕ) : ℤ) + 1 - ((i - 1 : ℕ) : ℤ) = (n : ℤ) - i + 1 := by omega
  have hbound : k - 2 - (i - 1) = k - i - 1 := by omega
  dsimp
  rw [harg1, hbound]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have hcoeff : k - 1 - (i - 1) - j = k - i - j := by omega
  have harg2 : ((n - 1 : ℕ) : ℤ) + (j : ℤ) + 1 - k = (n : ℤ) - k + j := by omega
  rw [hcoeff, harg2]

/-- Variant of `thm1DenomFactor_eq_vecRExt` handling the entire `n ≥ k - 2` range
(matching `1` when `n = 0, k = 2`). -/
theorem thm1DenomFactor_eq_ite {k n i : ℕ} (hk : 2 ≤ k) (hn : k - 2 ≤ n)
    (hi1 : 1 ≤ i) (hi2 : i ≤ k - 2) :
    (kStepFib k ((n : ℤ) - i + 1) : ℝ) -
        ∑ j ∈ Finset.Icc 1 (k - i - 1),
          ((k - i - j : ℕ) : ℝ) * (kStepFib k ((n : ℤ) - k + j) : ℝ) =
      if 1 ≤ n then vecRExt k (n - 1) ⟨i - 1, by omega⟩ else 1 := by
  have hn1 : 1 ≤ n := by omega
  simp only [hn1, ↓reduceIte]
  exact thm1DenomFactor_eq_vecRExt hk hn1 hi1 hi2

/-- For `2 ≤ k`, `n ≥ k - 2`, and `1 ≤ i ≤ k - 2`, the trailing denominator factor is at least
`1`. -/
theorem one_le_thm1DenomFactor {k n i : ℕ} (hk : 2 ≤ k) (hn : k - 2 ≤ n)
    (hi1 : 1 ≤ i) (hi2 : i ≤ k - 2) :
    1 ≤
      (kStepFib k ((n : ℤ) - i + 1) : ℝ) -
        ∑ j ∈ Finset.Icc 1 (k - i - 1),
          ((k - i - j : ℕ) : ℝ) * (kStepFib k ((n : ℤ) - k + j) : ℝ) := by
  have hn1 : 1 ≤ n := by omega
  rw [thm1DenomFactor_eq_vecRExt hk hn1 hi1 hi2]
  exact one_le_vecRExt_of_le hk (Or.inr (by dsimp; omega))

/-- For `2 ≤ k` and `n ≥ k - 2`, the product of the trailing denominator factors equals the
product of `vecRExt k (n - 1) ⟨i - 1, _⟩` when `1 ≤ n` (and `1` when `n = 0, k = 2`). -/
theorem prod_thm1DenomFactor_eq {k n : ℕ} (hk : 2 ≤ k) (hn : k - 2 ≤ n) :
    ∏ i ∈ Finset.Icc 1 (k - 2),
        ((kStepFib k ((n : ℤ) - i + 1) : ℝ) -
          ∑ j ∈ Finset.Icc 1 (k - i - 1),
            ((k - i - j : ℕ) : ℝ) * (kStepFib k ((n : ℤ) - k + j) : ℝ)) =
      if 1 ≤ n then
        ∏ i ∈ (Finset.Icc 1 (k - 2)).attach,
          vecRExt k (n - 1) ⟨i.1 - 1, by
            have hi := (Finset.mem_Icc.mp i.2).2
            omega⟩
      else 1 := by
  by_cases hn1 : 1 ≤ n
  · simp only [hn1, ↓reduceIte]
    rw [← Finset.prod_attach (Finset.Icc 1 (k - 2)) fun i =>
      (kStepFib k ((n : ℤ) - i + 1) : ℝ) -
        ∑ j ∈ Finset.Icc 1 (k - i - 1),
          ((k - i - j : ℕ) : ℝ) * (kStepFib k ((n : ℤ) - k + j) : ℝ)]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hi := Finset.mem_Icc.mp i.2
    exact thm1DenomFactor_eq_vecRExt hk hn1 hi.1 hi.2
  · have hk2 : k = 2 := by omega
    simp [hn1, hk2]

/-- For `2 ≤ k` and `n ≥ k - 2`, the product of the trailing denominator factors is at least
`1`. -/
theorem one_le_prod_thm1DenomFactor {k n : ℕ} (hk : 2 ≤ k) (hn : k - 2 ≤ n) :
    1 ≤
      ∏ i ∈ Finset.Icc 1 (k - 2),
        ((kStepFib k ((n : ℤ) - i + 1) : ℝ) -
          ∑ j ∈ Finset.Icc 1 (k - i - 1),
            ((k - i - j : ℕ) : ℝ) * (kStepFib k ((n : ℤ) - k + j) : ℝ)) := by
  refine Finset.one_le_prod₀ fun i hi => ?_
  rw [Finset.mem_Icc] at hi
  exact one_le_thm1DenomFactor hk hn hi.1 hi.2

end Papers.arxiv_2604_18073
