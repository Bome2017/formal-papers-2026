module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Lewko, "A Fourier-Free
   Density-Increment Proof of Roth's Theorem", arXiv:2605.19310,
   https://arxiv.org/abs/2605.19310v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SetFamily.ArithmeticProgression
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Combinatorics.Additive.AP.Three.Defs
public import Mathlib.Data.ZMod.Basic

import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Preliminaries for Fourier-Free Density Increment (arXiv:2605.19310)

This module sets up the ambient cyclic group `ZMod m` (`4N < m < 8N` prime via Bertrand's
postulate), the balanced function `balancedFn N m A`, correlation function `corrFn` (`R_g`),
correlation energy `corrEnergy` (`E(g)`), non-negativity of dilated correlations (`lem:pos`),
the trilinear 3-AP counting operator `trilinearOp`, modular progression sums `progSum` (`S_d(x)`)
and second moments `progSecondMoment` (`V_d`), and rescaling identities along canonical integer
arithmetic progressions `Finset.arithProg`.

## Main declarations

* `exists_prime_four_mul_lt_lt_eight_mul`: prime `m` with `4 * N < m < 8 * N` for `0 < N`.
* `zmodInd`, `balancedFn`: indicator and balanced function `1_A - α 1_[N]` on `ZMod m`.
* `corrFn`, `corrEnergy`: autocorrelation `R(t)` and energy `∑ t, R(t)^2`.
* `sum_corrFn_mul_nonneg`: non-negativity `0 ≤ ∑ d, R(h * d) * R(k * d)` on `ZMod m`.
* `trilinearOp`: 3-AP trilinear operator `Λ(f₁, f₂, f₃)` and evaluations on `1_A` and `1_[N]`.
* `progSum`, `progSecondMoment`: modular progression sum `S_d(x)` and second moment `V_d`.
* `threeAPFree_rescale`, `card_filter_rescale`: 3-AP rescaling and intersection count for
  `Finset.arithProg`.

## Source correspondence

* `main_3.tex:80-143`, `lem:pos` (`eq:positivity`, `main_3.tex:108-128`), and `main_3.tex:248-255`
  of `arXiv:2605.19310`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_19310

open Finset
open scoped BigOperators

section BertrandPrime

/-- By Bertrand's postulate, for every positive integer `N` there exists a prime `m` satisfying
`4 * N < m` and `m < 8 * N`. -/
theorem exists_prime_four_mul_lt_lt_eight_mul {N : ℕ} (hN : 0 < N) :
    ∃ m : ℕ, m.Prime ∧ 4 * N < m ∧ m < 8 * N := by
  have h4N : 4 * N ≠ 0 := by omega
  obtain ⟨m, hm_prime, hm_gt, hm_le⟩ := Nat.bertrand (4 * N) h4N
  refine ⟨m, hm_prime, hm_gt, lt_of_le_of_ne (by omega : m ≤ 8 * N) ?_⟩
  intro h_eq
  have h_even : Even m := h_eq ▸ ⟨4 * N, by omega⟩
  have hm2 : m = 2 := (Nat.Prime.even_iff hm_prime).mp h_even
  omega

end BertrandPrime

section IndicatorsAndBalancedFn

/-- Indicator function of a finite set `S : Finset ℕ` embedded into `ZMod m` via `ZMod.val`. -/
noncomputable def zmodInd (S : Finset ℕ) (m : ℕ) (x : ZMod m) : ℝ :=
  if x.val ∈ S then 1 else 0

/-- Definitional equality for `zmodInd`. -/
theorem zmodInd_def (S : Finset ℕ) (m : ℕ) :
    zmodInd S m = fun x : ZMod m ↦ if x.val ∈ S then (1 : ℝ) else 0 := by
  rfl

/-- Evaluation of `zmodInd`. -/
@[simp]
theorem zmodInd_apply (S : Finset ℕ) (m : ℕ) (x : ZMod m) :
    zmodInd S m x = if x.val ∈ S then 1 else 0 := by
  rfl

/-- `zmodInd` takes values in `[0, 1]`. -/
theorem zmodInd_nonneg (S : Finset ℕ) (m : ℕ) (x : ZMod m) : 0 ≤ zmodInd S m x := by
  rw [zmodInd_apply]
  split_ifs <;> norm_num

/-- `zmodInd` is bounded above by `1`. -/
theorem zmodInd_le_one (S : Finset ℕ) (m : ℕ) (x : ZMod m) : zmodInd S m x ≤ 1 := by
  rw [zmodInd_apply]
  split_ifs <;> norm_num

/-- Absolute value of `zmodInd` is bounded by `1`. -/
theorem abs_zmodInd_le_one (S : Finset ℕ) (m : ℕ) (x : ZMod m) : |zmodInd S m x| ≤ 1 :=
  abs_le.mpr ⟨by linarith [zmodInd_nonneg S m x], zmodInd_le_one S m x⟩

/-- `zmodInd` vanishes outside `S`. -/
theorem zmodInd_eq_zero_of_not_mem {S : Finset ℕ} {m : ℕ} {x : ZMod m} (hx : x.val ∉ S) :
    zmodInd S m x = 0 := by
  rw [zmodInd_apply, ite_eq_right_iff]
  exact fun h ↦ (hx h).elim

/-- Sum of `zmodInd S m` over `ZMod m` equals `S.card` when every element of `S` is `< m`. -/
theorem sum_zmodInd_eq_card {S : Finset ℕ} {m : ℕ} [NeZero m]
    (hSm : ∀ a ∈ S, a < m) :
    ∑ x : ZMod m, zmodInd S m x = (S.card : ℝ) := by
  simp only [zmodInd_apply]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 1
  have hinj : ∀ a ∈ S, (a : ZMod m).val = a := fun a ha ↦
    ZMod.val_natCast_of_lt (hSm a ha)
  have hbij : (Finset.univ.filter fun x : ZMod m ↦ x.val ∈ S) =
      S.image (Nat.cast : ℕ → ZMod m) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hx
      exact ⟨x.val, hx, ZMod.natCast_zmod_val x⟩
    · rintro ⟨a, ha, rfl⟩
      rwa [hinj a ha]
  rw [hbij, Finset.card_image_of_injOn]
  intro a ha b hb hab
  have := congrArg ZMod.val hab
  rwa [hinj a ha, hinj b hb] at this

/-- Sum of `zmodInd (Finset.range N) m` over `ZMod m` equals `N` when `N ≤ m`. -/
theorem sum_zmodInd_range {N m : ℕ} [NeZero m] (hNm : N ≤ m) :
    ∑ x : ZMod m, zmodInd (Finset.range N) m x = (N : ℝ) := by
  rw [sum_zmodInd_eq_card (fun a ha ↦ lt_of_lt_of_le (Finset.mem_range.mp ha) hNm),
    Finset.card_range]

/-- The balanced function `f = 1_A - α 1_[N]` on `ZMod m`, where `α = A.card / N`. -/
noncomputable def balancedFn (N m : ℕ) (A : Finset ℕ) (x : ZMod m) : ℝ :=
  zmodInd A m x - ((A.card : ℝ) / (N : ℝ)) * zmodInd (Finset.range N) m x

/-- Definitional equality for `balancedFn`. -/
theorem balancedFn_def (N m : ℕ) (A : Finset ℕ) :
    balancedFn N m A = fun x ↦
      zmodInd A m x - ((A.card : ℝ) / (N : ℝ)) * zmodInd (Finset.range N) m x := by
  rfl

/-- Evaluation of `balancedFn`. -/
@[simp]
theorem balancedFn_apply (N m : ℕ) (A : Finset ℕ) (x : ZMod m) :
    balancedFn N m A x =
      zmodInd A m x - ((A.card : ℝ) / (N : ℝ)) * zmodInd (Finset.range N) m x := by
  rfl

/-- `balancedFn` vanishes outside `[N]` whenever `A ⊆ Finset.range N`. -/
theorem balancedFn_eq_zero_of_ge {N m : ℕ} {A : Finset ℕ}
    (hAN : A ⊆ Finset.range N) {x : ZMod m} (hx : N ≤ x.val) :
    balancedFn N m A x = 0 := by
  have hxR : x.val ∉ Finset.range N := by simpa [Finset.mem_range] using hx
  have hxA : x.val ∉ A := fun h ↦ hxR (hAN h)
  rw [balancedFn_apply, zmodInd_eq_zero_of_not_mem hxA, zmodInd_eq_zero_of_not_mem hxR]
  ring

/-- Explicit formula for `balancedFn` inside `[N]`. -/
theorem balancedFn_eq_of_lt {N m : ℕ} {A : Finset ℕ} {x : ZMod m} (hx : x.val < N) :
    balancedFn N m A x = (if x.val ∈ A then (1 : ℝ) else 0) - (A.card : ℝ) / (N : ℝ) := by
  have hxR : x.val ∈ Finset.range N := Finset.mem_range.mpr hx
  rw [balancedFn_apply, zmodInd_apply, zmodInd_apply]
  split_ifs <;> simp_all

/-- Mean zero of `balancedFn` over `ZMod m` when `0 < N ≤ m` and `A ⊆ Finset.range N`. -/
theorem sum_balancedFn {N m : ℕ} [NeZero m] {A : Finset ℕ}
    (hN : 0 < N) (hNm : N ≤ m) (hAN : A ⊆ Finset.range N) :
    ∑ x : ZMod m, balancedFn N m A x = 0 := by
  simp only [balancedFn_apply, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [sum_zmodInd_eq_card (fun a ha ↦ lt_of_lt_of_le (Finset.mem_range.mp (hAN ha)) hNm)]
  rw [sum_zmodInd_range hNm]
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  field_simp [hNr]
  ring

/-- Lower bound `-(A.card / N) ≤ balancedFn N m A x` when `0 < N` and `A ⊆ Finset.range N`. -/
theorem balancedFn_ge_neg_density {N m : ℕ} {A : Finset ℕ}
    (hN : 0 < N) (hAN : A ⊆ Finset.range N) (x : ZMod m) :
    -((A.card : ℝ) / (N : ℝ)) ≤ balancedFn N m A x := by
  have hα_nn : 0 ≤ (A.card : ℝ) / (N : ℝ) := by positivity
  by_cases hx : x.val < N
  · rw [balancedFn_eq_of_lt hx]
    split_ifs <;> linarith
  · rw [not_lt] at hx
    rw [balancedFn_eq_zero_of_ge hAN hx]
    linarith

/-- Upper bound `balancedFn N m A x ≤ 1`. -/
theorem balancedFn_le_one {N m : ℕ} {A : Finset ℕ} (x : ZMod m) :
    balancedFn N m A x ≤ 1 := by
  rw [balancedFn_apply]
  have h1 := zmodInd_le_one A m x
  have h2 := zmodInd_nonneg (Finset.range N) m x
  have hα_nn : 0 ≤ (A.card : ℝ) / (N : ℝ) := by positivity
  nlinarith

/-- Absolute value bound `|balancedFn N m A x| ≤ 1` when `0 < N` and `A ⊆ Finset.range N`. -/
theorem abs_balancedFn_le_one {N m : ℕ} {A : Finset ℕ}
    (hN : 0 < N) (hAN : A ⊆ Finset.range N) (x : ZMod m) :
    |balancedFn N m A x| ≤ 1 := by
  have hα_le : (A.card : ℝ) / (N : ℝ) ≤ 1 := by
    rw [div_le_one (Nat.cast_pos.mpr hN)]
    exact_mod_cast (Finset.card_le_card hAN).trans_eq (Finset.card_range N)
  refine abs_le.mpr ⟨?_, balancedFn_le_one x⟩
  linarith [balancedFn_ge_neg_density hN hAN x (m := m)]

/-- Exact formula for `∑ x, balancedFn N m A x ^ 2` when `0 < N ≤ m` and `A ⊆ Finset.range N`. -/
theorem sum_sq_balancedFn {N m : ℕ} [NeZero m] {A : Finset ℕ}
    (hN : 0 < N) (hNm : N ≤ m) (hAN : A ⊆ Finset.range N) :
    ∑ x : ZMod m, balancedFn N m A x ^ 2 =
      ((A.card : ℝ) / (N : ℝ)) * (1 - (A.card : ℝ) / (N : ℝ)) * (N : ℝ) := by
  let α : ℝ := (A.card : ℝ) / (N : ℝ)
  have h_pt : ∀ x : ZMod m,
      balancedFn N m A x ^ 2 =
        (1 - 2 * α) * zmodInd A m x + α ^ 2 * zmodInd (Finset.range N) m x := by
    intro x
    rw [balancedFn_apply, zmodInd_apply, zmodInd_apply]
    split_ifs with hxA hxR
    · dsimp only [α]; ring
    · exact (hxR (hAN hxA)).elim
    · dsimp only [α]; ring
    · ring
  simp_rw [h_pt, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [sum_zmodInd_eq_card (fun a ha ↦ lt_of_lt_of_le (Finset.mem_range.mp (hAN ha)) hNm)]
  rw [sum_zmodInd_range hNm]
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  dsimp only [α]
  field_simp [hNr]
  ring

/-- Upper bound `∑ x, balancedFn N m A x ^ 2 ≤ (A.card / N) * m`. -/
theorem sum_sq_balancedFn_le {N m : ℕ} [NeZero m] {A : Finset ℕ}
    (hN : 0 < N) (hNm : N ≤ m) (hAN : A ⊆ Finset.range N) :
    ∑ x : ZMod m, balancedFn N m A x ^ 2 ≤ ((A.card : ℝ) / (N : ℝ)) * (m : ℝ) := by
  rw [sum_sq_balancedFn hN hNm hAN]
  have hα_nn : 0 ≤ (A.card : ℝ) / (N : ℝ) := by positivity
  have h1_sub : 1 - (A.card : ℝ) / (N : ℝ) ≤ 1 := by linarith
  have hN_le_m : (N : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hNm
  calc ((A.card : ℝ) / (N : ℝ)) * (1 - (A.card : ℝ) / (N : ℝ)) * (N : ℝ)
      ≤ ((A.card : ℝ) / (N : ℝ)) * 1 * (N : ℝ) := by
        gcongr
    _ ≤ ((A.card : ℝ) / (N : ℝ)) * (m : ℝ) := by
        rw [mul_one]
        gcongr

end IndicatorsAndBalancedFn

section CorrelationAndEnergy

/-- The autocorrelation `R_g(t) = ∑ x ∈ ZMod m, g(x) * g(x + t)`. -/
def corrFn {m : ℕ} [NeZero m] (g : ZMod m → ℝ) (t : ZMod m) : ℝ :=
  ∑ x : ZMod m, g x * g (x + t)

/-- Definitional equality for `corrFn`. -/
theorem corrFn_def {m : ℕ} [NeZero m] (g : ZMod m → ℝ) :
    corrFn g = fun t ↦ ∑ x : ZMod m, g x * g (x + t) := by
  rfl

/-- Evaluation of `corrFn`. -/
@[simp]
theorem corrFn_apply {m : ℕ} [NeZero m] (g : ZMod m → ℝ) (t : ZMod m) :
    corrFn g t = ∑ x : ZMod m, g x * g (x + t) := by
  rfl

/-- At `t = 0`, `corrFn g 0 = ∑ x, g x ^ 2`. -/
theorem corrFn_zero {m : ℕ} [NeZero m] (g : ZMod m → ℝ) :
    corrFn g 0 = ∑ x : ZMod m, g x ^ 2 := by
  simp [corrFn_apply, add_zero, sq]

/-- `corrFn g 0` is nonnegative. -/
theorem corrFn_zero_nonneg {m : ℕ} [NeZero m] (g : ZMod m → ℝ) : 0 ≤ corrFn g 0 := by
  rw [corrFn_zero]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Symmetry `corrFn g (-t) = corrFn g t`. -/
theorem corrFn_neg {m : ℕ} [NeZero m] (g : ZMod m → ℝ) (t : ZMod m) :
    corrFn g (-t) = corrFn g t := by
  rw [corrFn_apply, corrFn_apply]
  refine Fintype.sum_equiv (Equiv.addRight (-t)) _ _ fun x ↦ ?_
  simp only [Equiv.coe_addRight, neg_add_cancel_right, mul_comm]

/-- Cauchy-Schwarz bound `|corrFn g t| ≤ corrFn g 0`. -/
theorem abs_corrFn_le_corrFn_zero {m : ℕ} [NeZero m] (g : ZMod m → ℝ) (t : ZMod m) :
    |corrFn g t| ≤ corrFn g 0 := by
  rw [corrFn_apply, corrFn_zero]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ g (fun x ↦ g (x + t))
  have hshift : ∑ x : ZMod m, g (x + t) ^ 2 = ∑ x : ZMod m, g x ^ 2 :=
    Fintype.sum_equiv (Equiv.addRight t) _ _ fun _ ↦ rfl
  rw [hshift, ← sq] at hcs
  have hnn : 0 ≤ ∑ x : ZMod m, g x ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  exact abs_le.mpr (abs_le_of_sq_le_sq' hcs hnn)

/-- Total sum of `corrFn g t` equals `(∑ x, g x) ^ 2`. -/
theorem sum_corrFn {m : ℕ} [NeZero m] (g : ZMod m → ℝ) :
    ∑ t : ZMod m, corrFn g t = (∑ x : ZMod m, g x) ^ 2 := by
  simp only [corrFn_apply]
  rw [Finset.sum_comm]
  calc ∑ x : ZMod m, ∑ t : ZMod m, g x * g (x + t)
      = ∑ x : ZMod m, g x * ∑ t : ZMod m, g (x + t) := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.mul_sum]
    _ = ∑ x : ZMod m, g x * ∑ y : ZMod m, g y := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        congr 1
        exact Fintype.sum_equiv (Equiv.addLeft x) _ _ fun _ ↦ rfl
    _ = (∑ x : ZMod m, g x) ^ 2 := by
        rw [← Finset.sum_mul, sq]

/-- The correlation energy `E(g) = ∑ t ∈ ZMod m, corrFn g t ^ 2`. -/
def corrEnergy {m : ℕ} [NeZero m] (g : ZMod m → ℝ) : ℝ :=
  ∑ t : ZMod m, corrFn g t ^ 2

/-- Definitional equality for `corrEnergy`. -/
theorem corrEnergy_def {m : ℕ} [NeZero m] (g : ZMod m → ℝ) :
    corrEnergy g = ∑ t : ZMod m, corrFn g t ^ 2 := by
  rfl

/-- Evaluation of `corrEnergy`. -/
@[simp]
theorem corrEnergy_apply {m : ℕ} [NeZero m] (g : ZMod m → ℝ) :
    corrEnergy g = ∑ t : ZMod m, corrFn g t ^ 2 := by
  rfl

/-- `corrEnergy g` is nonnegative. -/
theorem corrEnergy_nonneg {m : ℕ} [NeZero m] (g : ZMod m → ℝ) : 0 ≤ corrEnergy g :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Diagonal term bound `corrFn g 0 ^ 2 ≤ corrEnergy g`. -/
theorem corrFn_zero_sq_le_corrEnergy {m : ℕ} [NeZero m] (g : ZMod m → ℝ) :
    corrFn g 0 ^ 2 ≤ corrEnergy g := by
  rw [corrEnergy_apply]
  exact Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ 0)

/-- Upper bound `corrEnergy g ≤ m * corrFn g 0 ^ 2`. -/
theorem corrEnergy_le_card_mul_corrFn_zero_sq {m : ℕ} [NeZero m] (g : ZMod m → ℝ) :
    corrEnergy g ≤ (m : ℝ) * corrFn g 0 ^ 2 := by
  rw [corrEnergy_apply]
  calc ∑ t : ZMod m, corrFn g t ^ 2
      ≤ ∑ _t : ZMod m, corrFn g 0 ^ 2 := by
        refine Finset.sum_le_sum fun t _ ↦ ?_
        rw [← sq_abs (corrFn g t)]
        exact sq_le_sq' (by linarith [abs_corrFn_le_corrFn_zero g t, abs_nonneg (corrFn g t)])
          (abs_corrFn_le_corrFn_zero g t)
    _ = (m : ℝ) * corrFn g 0 ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]

/-- Non-negativity of dilated correlation inner products (`lem:pos`, `eq:positivity`):
for any prime `m`, `g : ZMod m → ℝ`, and `h, k ∈ ZMod m`,
`0 ≤ ∑ d : ZMod m, corrFn g (h * d) * corrFn g (k * d)`. -/
theorem sum_corrFn_mul_nonneg {m : ℕ} [Fact m.Prime] (g : ZMod m → ℝ) (h k : ZMod m) :
    0 ≤ ∑ d : ZMod m, corrFn g (h * d) * corrFn g (k * d) := by
  by_cases hh : h = 0
  · subst hh
    simp only [zero_mul, ← Finset.mul_sum]
    by_cases hk : k = 0
    · subst hk
      simp only [zero_mul, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      exact mul_nonneg (corrFn_zero_nonneg g)
        (mul_nonneg (Nat.cast_nonneg m) (corrFn_zero_nonneg g))
    · have hsum : ∑ d : ZMod m, corrFn g (k * d) = (∑ x : ZMod m, g x) ^ 2 := by
        calc ∑ d : ZMod m, corrFn g (k * d)
            = ∑ t : ZMod m, corrFn g t :=
              Fintype.sum_equiv (Equiv.mulLeft₀ k hk) _ _ fun _ ↦ rfl
          _ = (∑ x : ZMod m, g x) ^ 2 := sum_corrFn g
      rw [hsum]
      exact mul_nonneg (corrFn_zero_nonneg g) (sq_nonneg _)
  let lam : ZMod m := k * h⁻¹
  have h_bij : ∑ d : ZMod m, corrFn g (h * d) * corrFn g (k * d) =
      ∑ t : ZMod m, corrFn g t * corrFn g (lam * t) := by
    refine Fintype.sum_equiv (Equiv.mulLeft₀ h hh) _ _ fun d ↦ ?_
    simp only [Equiv.mulLeft₀_apply, lam]
    congr 2
    rw [mul_assoc, inv_mul_cancel_left₀ hh]
  rw [h_bij]
  have h_expand : ∑ t : ZMod m, corrFn g t * corrFn g (lam * t) =
      ∑ u : ZMod m, (∑ a : ZMod m, g a * g (u + lam * a)) ^ 2 := by
    calc ∑ t : ZMod m, corrFn g t * corrFn g (lam * t)
        = ∑ t : ZMod m, ∑ a : ZMod m, ∑ b : ZMod m,
            g a * g (a + t) * (g b * g (b + lam * t)) := by
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          simp only [corrFn_apply, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
      _ = ∑ a : ZMod m, ∑ t : ZMod m, ∑ b : ZMod m,
            g a * g (a + t) * (g b * g (b + lam * t)) := Finset.sum_comm
      _ = ∑ a : ZMod m, ∑ c : ZMod m, ∑ u : ZMod m,
            (g a * g (u + lam * a)) * (g c * g (u + lam * c)) := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          refine Fintype.sum_equiv (Equiv.addLeft a) _ _ fun t ↦ ?_
          refine (Fintype.sum_equiv (Equiv.addRight (lam * a)) _ _ fun u ↦ ?_).symm
          simp only [Equiv.coe_addLeft, Equiv.coe_addRight]
          have h_id : u + lam * a + lam * t = u + lam * (a + t) := by ring
          rw [h_id]
          ring
      _ = ∑ a : ZMod m, ∑ u : ZMod m, ∑ c : ZMod m,
            (g a * g (u + lam * a)) * (g c * g (u + lam * c)) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ u : ZMod m, ∑ a : ZMod m, ∑ c : ZMod m,
            (g a * g (u + lam * a)) * (g c * g (u + lam * c)) := Finset.sum_comm
      _ = ∑ u : ZMod m, (∑ a : ZMod m, g a * g (u + lam * a)) ^ 2 := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.mul_sum]
  rw [h_expand]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

end CorrelationAndEnergy

section TrilinearOperator

/-- The trilinear 3-term progression counting operator
`Λ(f₁, f₂, f₃) = ∑ x, ∑ r, f₁(x) * f₂(x + r) * f₃(x + 2 * r)` on `ZMod m`. -/
def trilinearOp {m : ℕ} [NeZero m] (f₁ f₂ f₃ : ZMod m → ℝ) : ℝ :=
  ∑ x : ZMod m, ∑ r : ZMod m, f₁ x * f₂ (x + r) * f₃ (x + 2 * r)

/-- Definitional equality for `trilinearOp`. -/
theorem trilinearOp_def {m : ℕ} [NeZero m] (f₁ f₂ f₃ : ZMod m → ℝ) :
    trilinearOp f₁ f₂ f₃ = ∑ x : ZMod m, ∑ r : ZMod m, f₁ x * f₂ (x + r) * f₃ (x + 2 * r) := by
  rfl

/-- Evaluation of `trilinearOp`. -/
@[simp]
theorem trilinearOp_apply {m : ℕ} [NeZero m] (f₁ f₂ f₃ : ZMod m → ℝ) :
    trilinearOp f₁ f₂ f₃ = ∑ x : ZMod m, ∑ r : ZMod m, f₁ x * f₂ (x + r) * f₃ (x + 2 * r) := by
  rfl

/-- Linearity of `trilinearOp` under subtraction in the first argument. -/
theorem trilinearOp_sub_left {m : ℕ} [NeZero m] (f₁ g₁ f₂ f₃ : ZMod m → ℝ) :
    trilinearOp (f₁ - g₁) f₂ f₃ = trilinearOp f₁ f₂ f₃ - trilinearOp g₁ f₂ f₃ := by
  simp only [trilinearOp_apply, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

/-- Linearity of `trilinearOp` under subtraction in the second argument. -/
theorem trilinearOp_sub_mid {m : ℕ} [NeZero m] (f₁ f₂ g₂ f₃ : ZMod m → ℝ) :
    trilinearOp f₁ (f₂ - g₂) f₃ = trilinearOp f₁ f₂ f₃ - trilinearOp f₁ g₂ f₃ := by
  simp only [trilinearOp_apply, Pi.sub_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]

/-- Linearity of `trilinearOp` under subtraction in the third argument. -/
theorem trilinearOp_sub_right {m : ℕ} [NeZero m] (f₁ f₂ f₃ g₃ : ZMod m → ℝ) :
    trilinearOp f₁ f₂ (f₃ - g₃) = trilinearOp f₁ f₂ f₃ - trilinearOp f₁ f₂ g₃ := by
  simp only [trilinearOp_apply, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

/-- Telescoping identity `Λ(u, u, u) - Λ(v, v, v) = Λ(u-v, u, u) + Λ(v, u-v, u) + Λ(v, v, u-v)`. -/
theorem trilinearOp_cube_sub_eq {m : ℕ} [NeZero m] (u v : ZMod m → ℝ) :
    trilinearOp u u u - trilinearOp v v v =
      trilinearOp (u - v) u u + trilinearOp v (u - v) u + trilinearOp v v (u - v) := by
  rw [trilinearOp_sub_left, trilinearOp_sub_mid, trilinearOp_sub_right]
  ring

/-- Scalar homogeneity of `trilinearOp` on all three arguments. -/
theorem trilinearOp_smul_cube {m : ℕ} [NeZero m] (c : ℝ) (g : ZMod m → ℝ) :
    trilinearOp (fun x ↦ c * g x) (fun x ↦ c * g x) (fun x ↦ c * g x) =
      c ^ 3 * trilinearOp g g g := by
  simp only [trilinearOp_apply]
  have h_pt : ∀ x r : ZMod m,
      (c * g x) * (c * g (x + r)) * (c * g (x + 2 * r)) =
        c ^ 3 * (g x * g (x + r) * g (x + 2 * r)) := fun _ _ ↦ by ring
  simp_rw [h_pt, ← Finset.mul_sum]

/-- If `A ⊆ Finset.range N` is `ThreeAPFree` and `2 * N < m`, then
`trilinearOp (zmodInd A m) (zmodInd A m) (zmodInd A m) = A.card`. -/
theorem trilinearOp_ind_eq_card_of_threeAPFree {N m : ℕ} [NeZero m] {A : Finset ℕ}
    (hm : 2 * N < m) (hAN : A ⊆ Finset.range N) (hfree : ThreeAPFree (A : Set ℕ)) :
    trilinearOp (zmodInd A m) (zmodInd A m) (zmodInd A m) = (A.card : ℝ) := by
  rw [trilinearOp_apply]
  have hr0 : ∀ x : ZMod m,
      (∑ r : ZMod m, zmodInd A m x * zmodInd A m (x + r) * zmodInd A m (x + 2 * r)) =
        zmodInd A m x := by
    intro x
    rw [Finset.sum_eq_single 0]
    · simp only [add_zero, mul_zero, zmodInd_apply]
      split_ifs <;> norm_num
    · intro r _ hr0
      by_cases hx : x.val ∈ A
      · by_cases hxr : (x + r).val ∈ A
        · by_cases hx2r : (x + 2 * r).val ∈ A
          · exfalso
            have ha : x.val < N := Finset.mem_range.mp (hAN hx)
            have hb : (x + r).val < N := Finset.mem_range.mp (hAN hxr)
            have hc : (x + 2 * r).val < N := Finset.mem_range.mp (hAN hx2r)
            have hmod : ((x.val + (x + 2 * r).val : ℕ) : ZMod m) =
                (((x + r).val + (x + r).val : ℕ) : ZMod m) := by
              push_cast
              simp only [ZMod.natCast_zmod_val]
              ring
            have hval := congrArg ZMod.val hmod
            rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
            have heq := hfree hx hxr hx2r hval
            have hxr_eq : x + r = x := by
              have hcast := congrArg (Nat.cast : ℕ → ZMod m) heq
              simpa [ZMod.natCast_zmod_val] using hcast.symm
            exact hr0 (add_eq_left.mp hxr_eq)
          · rw [zmodInd_eq_zero_of_not_mem hx2r, mul_zero]
        · rw [zmodInd_eq_zero_of_not_mem hxr, mul_zero, zero_mul]
      · rw [zmodInd_eq_zero_of_not_mem hx, zero_mul, zero_mul]
    · intro h0
      exact (h0 (Finset.mem_univ 0)).elim
  simp_rw [hr0]
  exact sum_zmodInd_eq_card (fun a ha ↦ Nat.lt_trans (Finset.mem_range.mp (hAN ha)) (by omega))

private theorem sum_range_triangle_ge : ∀ N : ℕ,
    N ^ 2 ≤ 4 * ∑ r ∈ Finset.range ((N + 1) / 2), (N - 2 * r)
  | 0 => by simp
  | 1 => by simp
  | N + 2 => by
    have ih := sum_range_triangle_ge N
    have hdiv : (N + 2 + 1) / 2 = (N + 1) / 2 + 1 := by omega
    rw [hdiv, Finset.sum_range_succ']
    have hstep : ∀ s : ℕ, N + 2 - 2 * (s + 1) = N - 2 * s := fun s ↦ by omega
    simp_rw [hstep, Nat.mul_zero, Nat.sub_zero]
    nlinarith

/-- Lower bound `N ^ 2 / 4 ≤ trilinearOp (zmodInd (Finset.range N) m) ...` when `N ≤ m`. -/
theorem trilinearOp_range_ge {N m : ℕ} [NeZero m] (hNm : N ≤ m) :
    (N : ℝ) ^ 2 / 4 ≤
      trilinearOp (zmodInd (Finset.range N) m)
        (zmodInd (Finset.range N) m) (zmodInd (Finset.range N) m) := by
  let S : Finset (ℕ × ℕ) := (Finset.range N ×ˢ Finset.range N).filter fun p ↦ p.1 + 2 * p.2 < N
  have hS_inj : ∀ p₁ ∈ S, ∀ p₂ ∈ S,
      ((p₁.1 : ZMod m), (p₁.2 : ZMod m)) = ((p₂.1 : ZMod m), (p₂.2 : ZMod m)) → p₁ = p₂ := by
    rintro ⟨x₁, r₁⟩ hp₁ ⟨x₂, r₂⟩ hp₂ heq
    have hx₁ : x₁ < N := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp₁).1).1
    have hr₁ : r₁ < N := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp₁).1).2
    have hx₂ : x₂ < N := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp₂).1).1
    have hr₂ : r₂ < N := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp₂).1).2
    rw [Prod.ext_iff] at heq ⊢
    have h1 := congrArg ZMod.val heq.1
    have h2 := congrArg ZMod.val heq.2
    rw [ZMod.val_natCast_of_lt (hx₁.trans_le hNm),
      ZMod.val_natCast_of_lt (hx₂.trans_le hNm)] at h1
    rw [ZMod.val_natCast_of_lt (hr₁.trans_le hNm),
      ZMod.val_natCast_of_lt (hr₂.trans_le hNm)] at h2
    exact ⟨h1, h2⟩
  let g_prod : ZMod m × ZMod m → ℝ := fun q ↦
    zmodInd (Finset.range N) m q.1 * zmodInd (Finset.range N) m (q.1 + q.2) *
      zmodInd (Finset.range N) m (q.1 + 2 * q.2)
  have hS_card_le : (S.card : ℝ) ≤
      trilinearOp (zmodInd (Finset.range N) m)
        (zmodInd (Finset.range N) m) (zmodInd (Finset.range N) m) := by
    rw [trilinearOp_apply, ← Finset.sum_product', Finset.univ_product_univ]
    have hsum_img : (S.card : ℝ) =
        ∑ _q ∈ S.image (fun p ↦ ((p.1 : ZMod m), (p.2 : ZMod m))), (1 : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_image_of_injOn hS_inj]
    rw [hsum_img]
    calc ∑ _q ∈ S.image (fun p ↦ ((p.1 : ZMod m), (p.2 : ZMod m))), (1 : ℝ)
        ≤ ∑ q ∈ S.image (fun p ↦ ((p.1 : ZMod m), (p.2 : ZMod m))), g_prod q := by
          refine Finset.sum_le_sum fun q hq ↦ ?_
          rw [Finset.mem_image] at hq
          obtain ⟨⟨x, r⟩, hxr, rfl⟩ := hq
          have hlt : x + 2 * r < N := (Finset.mem_filter.mp hxr).2
          have hx_lt : ((x : ZMod m)).val < N := by
            rw [ZMod.val_natCast_of_lt (by omega)]; omega
          have hxr_lt : (((x : ZMod m) + (r : ZMod m))).val < N := by
            have h_eq : ((x : ZMod m) + (r : ZMod m)) = ((x + r : ℕ) : ZMod m) := by
              push_cast; rfl
            rw [h_eq, ZMod.val_natCast_of_lt (by omega)]; omega
          have hx2r_lt : (((x : ZMod m) + 2 * (r : ZMod m))).val < N := by
            have h_eq : ((x : ZMod m) + 2 * (r : ZMod m)) = ((x + 2 * r : ℕ) : ZMod m) := by
              push_cast; rfl
            rw [h_eq, ZMod.val_natCast_of_lt (by omega)]; omega
          dsimp only [g_prod]
          rw [zmodInd_apply, zmodInd_apply, zmodInd_apply]
          split_ifs with h1 h2 h3
          · norm_num
          · exact (h3 (Finset.mem_range.mpr hx2r_lt)).elim
          · exact (h2 (Finset.mem_range.mpr hxr_lt)).elim
          · exact (h2 (Finset.mem_range.mpr hxr_lt)).elim
          · exact (h1 (Finset.mem_range.mpr hx_lt)).elim
          · exact (h1 (Finset.mem_range.mpr hx_lt)).elim
          · exact (h1 (Finset.mem_range.mpr hx_lt)).elim
          · exact (h1 (Finset.mem_range.mpr hx_lt)).elim
      _ ≤ ∑ q : ZMod m × ZMod m, g_prod q := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun q _ _ ↦ ?_
          dsimp only [g_prod]
          exact mul_nonneg (mul_nonneg (zmodInd_nonneg _ _ _) (zmodInd_nonneg _ _ _))
            (zmodInd_nonneg _ _ _)
  have hS_ge_nat : N ^ 2 ≤ 4 * S.card := by
    let T : Finset (Σ _r : ℕ, ℕ) :=
      (Finset.range ((N + 1) / 2)).sigma (fun r ↦ Finset.range (N - 2 * r))
    have hT_card : T.card = ∑ r ∈ Finset.range ((N + 1) / 2), (N - 2 * r) := by
      simp [T, Finset.card_sigma, Finset.card_range]
    have hT_le : T.card ≤ S.card := by
      refine Finset.card_le_card_of_injOn (fun p ↦ (p.2, p.1)) ?_ ?_
      · rintro ⟨r, x⟩ hp
        simp only [T, Finset.mem_coe, Finset.mem_sigma, Finset.mem_range] at hp
        simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        exact ⟨⟨by omega, by omega⟩, by omega⟩
      · rintro ⟨r₁, x₁⟩ _ ⟨r₂, x₂⟩ _ h
        simp only [Prod.mk.injEq] at h
        cases h.1; cases h.2; rfl
    exact (sum_range_triangle_ge N).trans (Nat.mul_le_mul_left 4 (hT_card ▸ hT_le))
  have hS_ge_real : (N : ℝ) ^ 2 / 4 ≤ (S.card : ℝ) := by
    have : (N : ℝ) ^ 2 ≤ 4 * (S.card : ℝ) := by exact_mod_cast hS_ge_nat
    linarith
  exact hS_ge_real.trans hS_card_le

end TrilinearOperator

section ProgressionSumsAndIntegerAPs

/-- Modular progression sum `S_d(x) = ∑ i < ℓ, g(x + i * d)`. -/
def progSum {m : ℕ} (g : ZMod m → ℝ) (ℓ : ℕ) (d x : ZMod m) : ℝ :=
  ∑ i ∈ Finset.range ℓ, g (x + (i : ZMod m) * d)

/-- Definitional equality for `progSum`. -/
theorem progSum_def {m : ℕ} (g : ZMod m → ℝ) (ℓ : ℕ) (d : ZMod m) :
    progSum g ℓ d = fun x ↦ ∑ i ∈ Finset.range ℓ, g (x + (i : ZMod m) * d) := by
  rfl

/-- Evaluation of `progSum`. -/
@[simp]
theorem progSum_apply {m : ℕ} (g : ZMod m → ℝ) (ℓ : ℕ) (d x : ZMod m) :
    progSum g ℓ d x = ∑ i ∈ Finset.range ℓ, g (x + (i : ZMod m) * d) := by
  rfl

/-- Pointwise bound `|progSum g ℓ d x| ≤ ℓ * B` when `|g| ≤ B`. -/
theorem abs_progSum_le {m : ℕ} {g : ZMod m → ℝ} {B : ℝ} (hg : ∀ y, |g y| ≤ B)
    (ℓ : ℕ) (d x : ZMod m) :
    |progSum g ℓ d x| ≤ (ℓ : ℝ) * B := by
  rw [progSum_apply]
  calc |∑ i ∈ Finset.range ℓ, g (x + (i : ZMod m) * d)|
      ≤ ∑ i ∈ Finset.range ℓ, |g (x + (i : ZMod m) * d)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ Finset.range ℓ, B := Finset.sum_le_sum fun i _ ↦ hg _
    _ = (ℓ : ℝ) * B := by simp

/-- Total sum of `progSum g ℓ d x` over `x ∈ ZMod m`. -/
theorem sum_progSum_eq {m : ℕ} [NeZero m] (g : ZMod m → ℝ) (ℓ : ℕ) (d : ZMod m) :
    ∑ x : ZMod m, progSum g ℓ d x = (ℓ : ℝ) * ∑ x : ZMod m, g x := by
  simp only [progSum_apply]
  rw [Finset.sum_comm]
  calc ∑ i ∈ Finset.range ℓ, ∑ x : ZMod m, g (x + (i : ZMod m) * d)
      = ∑ _i ∈ Finset.range ℓ, ∑ x : ZMod m, g x := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        exact Fintype.sum_equiv (Equiv.addRight ((i : ZMod m) * d)) _ _ fun _ ↦ rfl
    _ = (ℓ : ℝ) * ∑ x : ZMod m, g x := by simp

/-- Second moment `V_d = ∑ x ∈ ZMod m, progSum g ℓ d x ^ 2`. -/
def progSecondMoment {m : ℕ} [NeZero m] (g : ZMod m → ℝ) (ℓ : ℕ) (d : ZMod m) : ℝ :=
  ∑ x : ZMod m, progSum g ℓ d x ^ 2

/-- Definitional equality for `progSecondMoment`. -/
theorem progSecondMoment_def {m : ℕ} [NeZero m] (g : ZMod m → ℝ) (ℓ : ℕ) (d : ZMod m) :
    progSecondMoment g ℓ d = ∑ x : ZMod m, progSum g ℓ d x ^ 2 := by
  rfl

/-- Evaluation of `progSecondMoment`. -/
@[simp]
theorem progSecondMoment_apply {m : ℕ} [NeZero m] (g : ZMod m → ℝ) (ℓ : ℕ) (d : ZMod m) :
    progSecondMoment g ℓ d = ∑ x : ZMod m, progSum g ℓ d x ^ 2 := by
  rfl

/-- `progSecondMoment` is nonnegative. -/
theorem progSecondMoment_nonneg {m : ℕ} [NeZero m] (g : ZMod m → ℝ) (ℓ : ℕ) (d : ZMod m) :
    0 ≤ progSecondMoment g ℓ d :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- At zero step `d = 0`, `progSecondMoment g ℓ 0 = ℓ ^ 2 * corrFn g 0`. -/
theorem progSecondMoment_zero {m : ℕ} [NeZero m] (g : ZMod m → ℝ) (ℓ : ℕ) :
    progSecondMoment g ℓ 0 = (ℓ : ℝ) ^ 2 * corrFn g 0 := by
  simp only [progSecondMoment_apply, progSum_apply, mul_zero, add_zero, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, mul_pow, ← Finset.mul_sum, corrFn_zero]

/-- Rescaling a `ThreeAPFree` subset along a positive-step arithmetic progression preserves
`ThreeAPFree`. -/
theorem threeAPFree_rescale {A : Finset ℕ} (hfree : ThreeAPFree (A : Set ℕ))
    (a₀ : ℕ) {r : ℕ} (hr : 0 < r) (L : ℕ) :
    ThreeAPFree (((Finset.range L).filter fun j ↦ a₀ + j * r ∈ A) : Set ℕ) := by
  intro i hi j hj k hk heq
  have hiA := (Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2
  have hjA := (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).2
  have hkA := (Finset.mem_filter.mp (Finset.mem_coe.mp hk)).2
  have hmap := hfree hiA hjA hkA (by
    calc a₀ + i * r + (a₀ + k * r) = 2 * a₀ + (i + k) * r := by ring
      _ = 2 * a₀ + (j + j) * r := by rw [heq]
      _ = a₀ + j * r + (a₀ + j * r) := by ring)
  nlinarith

/-- Cardinality of `A ∩ Finset.arithProg a₀ r L` equals the count of `j < L` with
`a₀ + j * r ∈ A`. -/
theorem card_filter_rescale (A : Finset ℕ) (a₀ : ℕ) {r : ℕ} (hr : 0 < r) (L : ℕ) :
    ((Finset.range L).filter fun j ↦ a₀ + j * r ∈ A).card =
      (A ∩ Finset.arithProg a₀ r L).card := by
  refine Finset.card_nbij' (fun j ↦ a₀ + j * r) (fun y ↦ (y - a₀) / r) ?_ ?_ ?_ ?_
  · intro j hj
    obtain ⟨hjL, hjA⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_inter.mpr
      ⟨hjA, Finset.mem_arithProg.mpr ⟨j, Finset.mem_range.mp hjL, rfl⟩⟩
  · intro y hy
    obtain ⟨hyA, hyP⟩ := Finset.mem_inter.mp hy
    obtain ⟨j, hjL, rfl⟩ := Finset.mem_arithProg.mp hyP
    have hdiv : (a₀ + j * r - a₀) / r = j := by
      rw [Nat.add_sub_cancel_left, Nat.mul_div_cancel j hr]
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
    dsimp only
    rw [hdiv]
    exact ⟨hjL, hyA⟩
  · intro j _
    dsimp only
    rw [Nat.add_sub_cancel_left, Nat.mul_div_cancel j hr]
  · intro y hy
    obtain ⟨_, hyP⟩ := Finset.mem_inter.mp hy
    obtain ⟨j, _, rfl⟩ := Finset.mem_arithProg.mp hyP
    dsimp only
    rw [Nat.add_sub_cancel_left, Nat.mul_div_cancel j hr]

end ProgressionSumsAndIntegerAPs

end Papers.arxiv_2605_19310
