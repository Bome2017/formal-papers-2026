module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henrik Bachmann, "A Weighted Sum Formula
   for Double Eisenstein Series", arXiv:2607.21358, https://arxiv.org/abs/2607.21358. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.MultipleZeta.MultipleEisenstein.FourierExpansion
public import Papers.arxiv_2607_21358.Weights

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Papers.arxiv_2607_21358.DivisorSumIdentity
import Papers.arxiv_2607_21358.DoubleShuffleSection

/-!
# Weighted Sum Formula for Double Eisenstein Series

This module proves the weighted sum formula expressing the depth-$1$ Eisenstein series
$G_k(\tau)$ ($k \ge 6$) as a linear combination of depth-$2$ Eisenstein series $G_{a,b}(\tau)$
with weights $\alpha_{a,b}$, together with the explicit weight-$6, 7, 8, 9$ specializations, under
standard Lean axioms.

The proof combines the Gangl--Kaneko--Zagier Fourier expansions of `singleEisenstein` and
`doubleEisenstein` with:
- the weighted sum formula `weighted_sum_multipleZeta` for the constant terms $\zeta(a, k - a)$,
- the divisor-sum generating series identity `main_divisorSum` for the depth-$2$ $q$-series
  $g_{a, k - a}(q)$, and
- polynomial cancellation of the depth-$1$ Fourier correction terms derived from
  `mu_generating_poly`.

## Main declarations

- `Papers.«arxiv-2607.21358».mu_fourier_cancellation_poly`: polynomial cancellation identity for
  the unnormalized weights $\mu_{i,k}$.
- `Papers.«arxiv-2607.21358».mu_fourier_cancellation_coeff`: extracted coefficient identity for
  each depth-$1$ Fourier mode $j \in [2, k - 2]$.
- `Papers.«arxiv-2607.21358».main_doubleEisenstein`: weighted sum formula for double Eisenstein
  series for all integers $k \ge 6$ and $\tau \in \mathbb{H}$.
- `Papers.«arxiv-2607.21358».singleEisenstein_six`,
  `Papers.«arxiv-2607.21358».singleEisenstein_seven`,
  `Papers.«arxiv-2607.21358».singleEisenstein_eight`,
  `Papers.«arxiv-2607.21358».singleEisenstein_nine`: explicit weight-$6, 7, 8, 9$ identities.
-/

@[expose] public section

namespace Papers.arxiv_2607_21358

open PaperLib
open MultipleEisenstein
open scoped UpperHalfPlane

/-! ### Polynomial Cancellation and Coefficient Extraction -/

/-- Polynomial cancellation identity for the unnormalized weights `mu i k` over an arbitrary
commutative ring. -/
theorem mu_fourier_cancellation_poly {R : Type*} [CommRing R] {k : ℕ} (hk : 6 ≤ k) (T : R) :
    ∑ i ∈ Finset.Icc 2 (k - 3), (mu i k : R) * T ^ i -
        ∑ i ∈ Finset.Icc 2 (k - 3), (mu i k : R) * (1 + T) ^ i * (-1 : R) ^ (k - 2 - i) +
        ∑ i ∈ Finset.Icc 2 (k - 3), (mu i k : R) * (T - 1) ^ (k - 2 - i) =
      -2 * T ^ (k - 3) - 16 * T ^ (k - 5) := by
  have h1 := mu_generating_poly (R := R) hk T 1
  have h2 := mu_generating_poly (R := R) hk (1 + T) (-1)
  have h3 := mu_generating_poly (R := R) hk 1 (T - 1)
  simp only [one_pow, mul_one, one_mul] at h1 h3
  rw [h1, h2, h3]
  rw [show k - 3 = (k - 6) + 3 by omega, show k - 5 = (k - 6) + 1 by omega,
    pow_add T (k - 6) 3, pow_add T (k - 6) 1,
    show 2 * (1 + T) + (-1 : R) = 2 * T + 1 by ring, show (1 + T) + (-1 : R) = T by ring,
    show (1 : R) + (T - 1) = T by ring, show (2 : R) + (T - 1) = T + 1 by ring]
  ring

private lemma sum_Icc_shift_succ {R : Type*} [AddCommMonoid R] {k : ℕ} (hk : 6 ≤ k)
    (f : ℕ → R) :
    ∑ i ∈ Finset.Icc 2 (k - 3), f i = ∑ a ∈ Finset.Icc 3 (k - 2), f (a - 1) := by
  refine Finset.sum_bij (fun i _ ↦ i + 1) ?_ ?_ ?_ ?_
  · intro i hi; simp only [Finset.mem_Icc] at hi ⊢; omega
  · intro _ _ _ _ h; omega
  · intro a ha; simp only [Finset.mem_Icc] at ha
    exact ⟨a - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro i _; rw [Nat.add_sub_cancel]

private lemma coeff_Icc_X_pow {k j : ℕ} (hk : 6 ≤ k) (hj : j ∈ Finset.Icc 2 (k - 2)) :
    (∑ i ∈ Finset.Icc 2 (k - 3), (mu i k : Polynomial ℂ) * Polynomial.X ^ i).coeff (j - 1) =
      ∑ a ∈ Finset.Icc 3 (k - 2), if a = j then (mu (a - 1) k : ℂ) else 0 := by
  have hjm : 2 ≤ j := (Finset.mem_Icc.mp hj).1
  rw [Polynomial.finsetSum_coeff, sum_Icc_shift_succ hk]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have ha3 : 3 ≤ a := (Finset.mem_Icc.mp ha).1
  rw [show (mu (a - 1) k : Polynomial ℂ) = Polynomial.C (mu (a - 1) k : ℂ) from
    (map_intCast (Polynomial.C (R := ℂ)) _).symm, Polynomial.coeff_C_mul_X_pow]
  have hcond : j - 1 = a - 1 ↔ a = j := by omega
  simp only [hcond]

private lemma coeff_one_add_X_pow (n m : ℕ) :
    ((1 + Polynomial.X : Polynomial ℂ) ^ n).coeff m =
      if m ≤ n then (Nat.choose n m : ℂ) else 0 := by
  rw [add_comm (1 : Polynomial ℂ) Polynomial.X, add_pow Polynomial.X 1 n,
    Polynomial.finsetSum_coeff]
  have hterm : ∀ r ∈ Finset.range (n + 1),
      ((Polynomial.X : Polynomial ℂ) ^ r * 1 ^ (n - r) *
        (Nat.choose n r : Polynomial ℂ)).coeff m =
      if m = r then (Nat.choose n r : ℂ) else 0 := by
    intro r _
    rw [one_pow, mul_one, mul_comm,
      show (Nat.choose n r : Polynomial ℂ) = Polynomial.C (Nat.choose n r : ℂ) from
        (map_natCast (Polynomial.C (R := ℂ)) _).symm,
      Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq]
  simp only [Finset.mem_range, Nat.lt_succ_iff]

private lemma coeff_X_sub_one_pow (n m : ℕ) :
    ((Polynomial.X - 1 : Polynomial ℂ) ^ n).coeff m =
      if m ≤ n then (-1 : ℂ) ^ (n - m) * (Nat.choose n m : ℂ) else 0 := by
  rw [sub_eq_add_neg (Polynomial.X : Polynomial ℂ) 1, add_pow Polynomial.X (-1) n,
    Polynomial.finsetSum_coeff]
  have hterm : ∀ r ∈ Finset.range (n + 1),
      ((Polynomial.X : Polynomial ℂ) ^ r * (-1 : Polynomial ℂ) ^ (n - r) *
        (Nat.choose n r : Polynomial ℂ)).coeff m =
      if m = r then (-1 : ℂ) ^ (n - r) * (Nat.choose n r : ℂ) else 0 := by
    intro r _
    have hc : (-1 : Polynomial ℂ) ^ (n - r) * (Nat.choose n r : Polynomial ℂ) =
        Polynomial.C ((-1 : ℂ) ^ (n - r) * (Nat.choose n r : ℂ)) := by
      rw [map_mul, map_pow, map_neg, map_one, map_natCast]
    rw [mul_assoc, hc, mul_comm, Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq]
  simp only [Finset.mem_range, Nat.lt_succ_iff]

private lemma coeff_Icc_one_add_X_pow {k j : ℕ} (hk : 6 ≤ k) (hj : j ∈ Finset.Icc 2 (k - 2)) :
    (-(∑ i ∈ Finset.Icc 2 (k - 3),
        (mu i k : Polynomial ℂ) * (1 + Polynomial.X) ^ i *
          (-1 : Polynomial ℂ) ^ (k - 2 - i))).coeff (j - 1) =
      ∑ a ∈ Finset.Icc 3 (k - 2),
        if j ≤ a then
          (mu (a - 1) k : ℂ) * (-1 : ℂ) ^ (k - a) * (Nat.choose (a - 1) (j - 1) : ℂ)
        else 0 := by
  have hjm : 2 ≤ j := (Finset.mem_Icc.mp hj).1
  rw [Polynomial.coeff_neg, Polynomial.finsetSum_coeff, ← Finset.sum_neg_distrib,
    sum_Icc_shift_succ hk]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have ha' := Finset.mem_Icc.mp ha
  have hcoeff :
      ((mu (a - 1) k : Polynomial ℂ) * (1 + Polynomial.X) ^ (a - 1) *
        (-1 : Polynomial ℂ) ^ (k - 2 - (a - 1))) =
        Polynomial.C ((mu (a - 1) k : ℂ) * (-1 : ℂ) ^ (k - 2 - (a - 1))) *
          (1 + Polynomial.X) ^ (a - 1) := by
    rw [map_mul, map_intCast, map_pow, map_neg, map_one]; ring
  rw [hcoeff, Polynomial.coeff_C_mul, coeff_one_add_X_pow]
  have hexp : -((-1 : ℂ) ^ (k - 2 - (a - 1))) = (-1 : ℂ) ^ (k - a) := by
    rw [show k - a = (k - 2 - (a - 1)) + 1 by omega, pow_succ]; ring
  split_ifs with h1 h2 h2
  · rw [← hexp]; ring
  · omega
  · omega
  · ring

private lemma coeff_Icc_X_sub_one_pow {k j : ℕ} (hk : 6 ≤ k) (hj : j ∈ Finset.Icc 2 (k - 2)) :
    (∑ i ∈ Finset.Icc 2 (k - 3),
        (mu i k : Polynomial ℂ) * (Polynomial.X - 1) ^ (k - 2 - i)).coeff (j - 1) =
      ∑ a ∈ Finset.Icc 3 (k - 2),
        if j ≤ k - a then
          (mu (a - 1) k : ℂ) * (-1 : ℂ) ^ (k - a - j) * (Nat.choose (k - a - 1) (j - 1) : ℂ)
        else 0 := by
  have hjm : 2 ≤ j := (Finset.mem_Icc.mp hj).1
  rw [Polynomial.finsetSum_coeff, sum_Icc_shift_succ hk]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have ha' := Finset.mem_Icc.mp ha
  rw [show (mu (a - 1) k : Polynomial ℂ) = Polynomial.C (mu (a - 1) k : ℂ) from
    (map_intCast (Polynomial.C (R := ℂ)) _).symm, Polynomial.coeff_C_mul,
    coeff_X_sub_one_pow, show k - 2 - (a - 1) = k - a - 1 by omega]
  split_ifs with h1 h2 h2
  · rw [show k - a - 1 - (j - 1) = k - a - j by omega, mul_assoc]
  · omega
  · omega
  · ring

/-- Extracted `T ^ (j - 1)` coefficient of the polynomial cancellation identity for each
`j ∈ Finset.Icc 2 (k - 2)`. -/
theorem mu_fourier_cancellation_coeff {k j : ℕ} (hk : 6 ≤ k) (hj : j ∈ Finset.Icc 2 (k - 2)) :
    ∑ a ∈ Finset.Icc 3 (k - 2),
        (mu (a - 1) k : ℂ) *
          ((if a = j then (1 : ℂ) else 0) +
            (if j ≤ a then (-1 : ℂ) ^ (k - a) * (Nat.choose (a - 1) (j - 1) : ℂ) else 0) +
            (if j ≤ k - a then
              (-1 : ℂ) ^ (k - a - j) * (Nat.choose (k - a - 1) (j - 1) : ℂ)
            else 0)) =
      (if j = k - 2 then (-2 : ℂ) else 0) + (if j = k - 4 then (-16 : ℂ) else 0) := by
  have hjm : 2 ≤ j := (Finset.mem_Icc.mp hj).1
  have hpoly := congrArg (fun p : Polynomial ℂ ↦ p.coeff (j - 1))
    (mu_fourier_cancellation_poly (R := Polynomial ℂ) hk Polynomial.X)
  rw [sub_eq_add_neg, Polynomial.coeff_add, Polynomial.coeff_add, coeff_Icc_X_pow hk hj,
    coeff_Icc_one_add_X_pow hk hj, coeff_Icc_X_sub_one_pow hk hj,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib] at hpoly
  have hlhs :
      ∑ a ∈ Finset.Icc 3 (k - 2),
        (mu (a - 1) k : ℂ) *
          ((if a = j then (1 : ℂ) else 0) +
            (if j ≤ a then (-1 : ℂ) ^ (k - a) * (Nat.choose (a - 1) (j - 1) : ℂ) else 0) +
            (if j ≤ k - a then
              (-1 : ℂ) ^ (k - a - j) * (Nat.choose (k - a - 1) (j - 1) : ℂ)
            else 0)) =
      ∑ a ∈ Finset.Icc 3 (k - 2),
        ((if a = j then (mu (a - 1) k : ℂ) else 0) +
          (if j ≤ a then
            (mu (a - 1) k : ℂ) * (-1 : ℂ) ^ (k - a) * (Nat.choose (a - 1) (j - 1) : ℂ)
          else 0) +
          (if j ≤ k - a then
            (mu (a - 1) k : ℂ) * (-1 : ℂ) ^ (k - a - j) * (Nat.choose (k - a - 1) (j - 1) : ℂ)
          else 0)) := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_; split_ifs <;> ring
  have hrhs :
      (-2 * (Polynomial.X : Polynomial ℂ) ^ (k - 3) -
        16 * (Polynomial.X : Polynomial ℂ) ^ (k - 5)).coeff (j - 1) =
      (if j = k - 2 then (-2 : ℂ) else 0) + (if j = k - 4 then (-16 : ℂ) else 0) := by
    rw [Polynomial.coeff_sub,
      show -2 * (Polynomial.X : Polynomial ℂ) ^ (k - 3) =
        -(Polynomial.C (2 : ℂ) * Polynomial.X ^ (k - 3)) by
        rw [map_ofNat (Polynomial.C (R := ℂ)) 2]; ring,
      Polynomial.coeff_neg,
      show (16 : Polynomial ℂ) * Polynomial.X ^ (k - 5) =
        Polynomial.C (16 : ℂ) * Polynomial.X ^ (k - 5) by
        rw [map_ofNat (Polynomial.C (R := ℂ)) 16],
      Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X_pow]
    split_ifs <;> first | omega | ring
  exact hlhs.trans (hpoly.trans hrhs)

/-! ### Factorial-Binomial Identities and Fourier Mode Cancellation -/

private lemma choose_mul_factorial_left {k a j : ℕ} (hak : a ≤ k - 2)
    (hj : 2 ≤ j) (hja : j ≤ a) :
    (a - 1).factorial * (k - a - 1).factorial * Nat.choose (k - j - 1) (k - a - 1) =
      (j - 1).factorial * (k - j - 1).factorial * Nat.choose (a - 1) (j - 1) := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (by omega : k - a - 1 ≤ k - j - 1)
  have h2 := Nat.choose_mul_factorial_mul_factorial (by omega : j - 1 ≤ a - 1)
  rw [show k - j - 1 - (k - a - 1) = a - j by omega] at h1
  rw [show a - 1 - (j - 1) = a - j by omega] at h2
  apply Nat.mul_right_cancel (Nat.factorial_pos (a - j))
  calc
    (a - 1).factorial * (k - a - 1).factorial * Nat.choose (k - j - 1) (k - a - 1) *
        (a - j).factorial
        = (a - 1).factorial *
            (Nat.choose (k - j - 1) (k - a - 1) * (k - a - 1).factorial * (a - j).factorial) := by
          ring
    _ = (k - j - 1).factorial *
          (Nat.choose (a - 1) (j - 1) * (j - 1).factorial * (a - j).factorial) := by
          rw [h1, h2]; ring
    _ = (j - 1).factorial * (k - j - 1).factorial * Nat.choose (a - 1) (j - 1) *
          (a - j).factorial := by ring

private lemma choose_mul_factorial_right {k a j : ℕ} (ha : 3 ≤ a)
    (hj : 2 ≤ j) (hjka : j ≤ k - a) :
    (a - 1).factorial * (k - a - 1).factorial * Nat.choose (k - j - 1) (a - 1) =
      (j - 1).factorial * (k - j - 1).factorial * Nat.choose (k - a - 1) (j - 1) := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (by omega : a - 1 ≤ k - j - 1)
  have h2 := Nat.choose_mul_factorial_mul_factorial (by omega : j - 1 ≤ k - a - 1)
  rw [show k - j - 1 - (a - 1) = k - a - j by omega] at h1
  rw [show k - a - 1 - (j - 1) = k - a - j by omega] at h2
  apply Nat.mul_right_cancel (Nat.factorial_pos (k - a - j))
  calc
    (a - 1).factorial * (k - a - 1).factorial * Nat.choose (k - j - 1) (a - 1) *
        (k - a - j).factorial
        = (k - a - 1).factorial *
            (Nat.choose (k - j - 1) (a - 1) * (a - 1).factorial * (k - a - j).factorial) := by
          ring
    _ = (k - j - 1).factorial *
          (Nat.choose (k - a - 1) (j - 1) * (j - 1).factorial * (k - a - j).factorial) := by
          rw [h1, h2]; ring
    _ = (j - 1).factorial * (k - j - 1).factorial * Nat.choose (k - a - 1) (j - 1) *
          (k - a - j).factorial := by ring

private lemma alpha_mul_fourier_coeff {k a j : ℕ} (ha : a ∈ Finset.Icc 3 (k - 2))
    (hj : j ∈ Finset.Icc 2 (k - 2)) :
    (alpha a (k - a) : ℂ) *
        ((if a = j then (1 : ℂ) else 0) +
          (if j ≤ a then (-1 : ℂ) ^ (k - a) * (Nat.choose (k - j - 1) (k - a - 1) : ℂ) else 0) +
          (if j ≤ k - a then
            (-1 : ℂ) ^ (k - a - j) * (Nat.choose (k - j - 1) (a - 1) : ℂ)
          else 0)) =
      (60 * ((j - 1).factorial : ℂ) * ((k - j - 1).factorial : ℂ) / ((k - 1).factorial : ℂ)) *
        ((mu (a - 1) k : ℂ) *
          ((if a = j then (1 : ℂ) else 0) +
            (if j ≤ a then (-1 : ℂ) ^ (k - a) * (Nat.choose (a - 1) (j - 1) : ℂ) else 0) +
            (if j ≤ k - a then
              (-1 : ℂ) ^ (k - a - j) * (Nat.choose (k - a - 1) (j - 1) : ℂ)
            else 0))) := by
  simp only [Finset.mem_Icc] at ha hj
  have halpha := congrArg (Rat.cast : ℚ → ℂ)
    (alpha_eq_factorial_mul_mu (by omega : 3 ≤ a) (by omega : 2 ≤ k - a))
  push_cast at halpha
  rw [show a + (k - a) - 1 = k - 1 by omega, show a + (k - a) = k by omega] at halpha
  rw [halpha]
  have h1 :
      (60 * ((a - 1).factorial : ℂ) * ((k - a - 1).factorial : ℂ) / ((k - 1).factorial : ℂ) *
          (mu (a - 1) k : ℂ)) * (if a = j then (1 : ℂ) else 0) =
        (60 * ((j - 1).factorial : ℂ) * ((k - j - 1).factorial : ℂ) / ((k - 1).factorial : ℂ)) *
          ((mu (a - 1) k : ℂ) * (if a = j then (1 : ℂ) else 0)) := by
    split_ifs with h <;> [subst h; skip] <;> ring
  have h2 :
      (60 * ((a - 1).factorial : ℂ) * ((k - a - 1).factorial : ℂ) / ((k - 1).factorial : ℂ) *
          (mu (a - 1) k : ℂ)) *
          (if j ≤ a then (-1 : ℂ) ^ (k - a) * (Nat.choose (k - j - 1) (k - a - 1) : ℂ) else 0) =
        (60 * ((j - 1).factorial : ℂ) * ((k - j - 1).factorial : ℂ) / ((k - 1).factorial : ℂ)) *
          ((mu (a - 1) k : ℂ) *
            (if j ≤ a then (-1 : ℂ) ^ (k - a) * (Nat.choose (a - 1) (j - 1) : ℂ) else 0)) := by
    split_ifs with h
    · have hid := congrArg (Nat.cast : ℕ → ℂ) (choose_mul_factorial_left ha.2 hj.1 h)
      push_cast at hid
      calc
        60 * ((a - 1).factorial : ℂ) * ((k - a - 1).factorial : ℂ) / ((k - 1).factorial : ℂ) *
            (mu (a - 1) k : ℂ) * ((-1 : ℂ) ^ (k - a) * (Nat.choose (k - j - 1) (k - a - 1) : ℂ))
            = 60 * ((a - 1).factorial * (k - a - 1).factorial *
                (Nat.choose (k - j - 1) (k - a - 1) : ℂ)) / ((k - 1).factorial : ℂ) *
                (mu (a - 1) k : ℂ) * (-1 : ℂ) ^ (k - a) := by ring
        _ = _ := by rw [hid]; ring
    · ring
  have h3 :
      (60 * ((a - 1).factorial : ℂ) * ((k - a - 1).factorial : ℂ) / ((k - 1).factorial : ℂ) *
          (mu (a - 1) k : ℂ)) *
          (if j ≤ k - a then
            (-1 : ℂ) ^ (k - a - j) * (Nat.choose (k - j - 1) (a - 1) : ℂ)
          else 0) =
        (60 * ((j - 1).factorial : ℂ) * ((k - j - 1).factorial : ℂ) / ((k - 1).factorial : ℂ)) *
          ((mu (a - 1) k : ℂ) *
            (if j ≤ k - a then
              (-1 : ℂ) ^ (k - a - j) * (Nat.choose (k - a - 1) (j - 1) : ℂ)
            else 0)) := by
    split_ifs with h
    · have hid := congrArg (Nat.cast : ℕ → ℂ) (choose_mul_factorial_right ha.1 hj.1 h)
      push_cast at hid
      calc
        60 * ((a - 1).factorial : ℂ) * ((k - a - 1).factorial : ℂ) / ((k - 1).factorial : ℂ) *
            (mu (a - 1) k : ℂ) * ((-1 : ℂ) ^ (k - a - j) * (Nat.choose (k - j - 1) (a - 1) : ℂ))
            = 60 * ((a - 1).factorial * (k - a - 1).factorial *
                (Nat.choose (k - j - 1) (a - 1) : ℂ)) / ((k - 1).factorial : ℂ) *
                (mu (a - 1) k : ℂ) * (-1 : ℂ) ^ (k - a - j) := by ring
        _ = _ := by rw [hid]; ring
    · ring
  rw [mul_add, mul_add, h1, h2, h3]
  ring

private lemma sum_Icc_subset_ite {R : Type*} [AddCommMonoid R] {m n N : ℕ} (hnN : n ≤ N)
    (f : ℕ → R) :
    ∑ j ∈ Finset.Icc m n, f j = ∑ j ∈ Finset.Icc m N, if j ≤ n then f j else 0 := by
  have hcongr :
      ∑ j ∈ Finset.Icc m n, f j = ∑ j ∈ Finset.Icc m n, if j ≤ n then f j else 0 := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    exact (ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_Icc.mp hj).2 h).symm
  rw [hcongr]
  refine Finset.sum_subset (Finset.Icc_subset_Icc_right hnN) fun j hj hjn ↦ ?_
  simp only [Finset.mem_Icc] at hj hjn
  exact ite_eq_right_iff.mpr fun h ↦ absurd ⟨hj.1, h⟩ hjn

private lemma sum_depth_one_fourier_terms {k : ℕ} (hk : 6 ≤ k) (τ : ℍ) :
    let q := Complex.exp (2 * Real.pi * Complex.I * τ)
    let z := (-2 * Real.pi * Complex.I : ℂ)
    ∑ a ∈ Finset.Icc 3 (k - 2),
        (alpha a (k - a) : ℂ) *
          (z ^ a * (MultipleZeta.multipleZeta [k - a] : ℂ) * singleGSeries a q +
            (∑ j ∈ Finset.Icc 2 a,
              ((-1 : ℂ) ^ (k - a) * (Nat.choose (k - j - 1) (k - a - 1) : ℂ) *
                (MultipleZeta.multipleZeta [k - j] : ℂ) * z ^ j) * singleGSeries j q) +
            (∑ j ∈ Finset.Icc 2 (k - a),
              ((-1 : ℂ) ^ (k - a - j) * (Nat.choose (k - j - 1) (a - 1) : ℂ) *
                (MultipleZeta.multipleZeta [k - j] : ℂ) * z ^ j) * singleGSeries j q)) =
      z ^ k *
        ((5 : ℂ) / (((k - 1 : ℕ) : ℂ) * ((k - 2 : ℕ) : ℂ)) * singleGSeries (k - 2) q -
          (4 : ℂ) / (((k - 1 : ℕ) : ℂ) * ((k - 2 : ℕ) : ℂ) *
            ((k - 3 : ℕ) : ℂ) * ((k - 4 : ℕ) : ℂ)) * singleGSeries (k - 4) q) := by
  intro q z
  let term : ℕ → ℂ := fun j ↦
    (MultipleZeta.multipleZeta [k - j] : ℂ) * z ^ j * singleGSeries j q
  have hinner : ∀ a ∈ Finset.Icc 3 (k - 2),
      (alpha a (k - a) : ℂ) *
          (z ^ a * (MultipleZeta.multipleZeta [k - a] : ℂ) * singleGSeries a q +
            (∑ j ∈ Finset.Icc 2 a,
              ((-1 : ℂ) ^ (k - a) * (Nat.choose (k - j - 1) (k - a - 1) : ℂ) *
                (MultipleZeta.multipleZeta [k - j] : ℂ) * z ^ j) * singleGSeries j q) +
            (∑ j ∈ Finset.Icc 2 (k - a),
              ((-1 : ℂ) ^ (k - a - j) * (Nat.choose (k - j - 1) (a - 1) : ℂ) *
                (MultipleZeta.multipleZeta [k - j] : ℂ) * z ^ j) * singleGSeries j q)) =
        ∑ j ∈ Finset.Icc 2 (k - 2),
          (alpha a (k - a) : ℂ) *
            ((if a = j then (1 : ℂ) else 0) +
              (if j ≤ a then
                (-1 : ℂ) ^ (k - a) * (Nat.choose (k - j - 1) (k - a - 1) : ℂ)
              else 0) +
              (if j ≤ k - a then
                (-1 : ℂ) ^ (k - a - j) * (Nat.choose (k - j - 1) (a - 1) : ℂ)
              else 0)) * term j := by
    intro a ha
    have ha' := Finset.mem_Icc.mp ha
    have h1 :
        z ^ a * (MultipleZeta.multipleZeta [k - a] : ℂ) * singleGSeries a q =
          ∑ j ∈ Finset.Icc 2 (k - 2), (if a = j then (1 : ℂ) else 0) * term j := by
      have ha_mem : a ∈ Finset.Icc 2 (k - 2) := Finset.mem_Icc.mpr ⟨by omega, ha'.2⟩
      have heq : ∀ j ∈ Finset.Icc 2 (k - 2),
          (if a = j then (1 : ℂ) else 0) * term j = if a = j then term j else 0 := by
        intro j _
        split_ifs <;> ring
      rw [Finset.sum_congr rfl heq, Finset.sum_ite_eq,
        ite_eq_left_iff.mpr fun h ↦ absurd ha_mem h]
      dsimp only [term]; ring
    have h2 :
        (∑ j ∈ Finset.Icc 2 a,
          ((-1 : ℂ) ^ (k - a) * (Nat.choose (k - j - 1) (k - a - 1) : ℂ) *
            (MultipleZeta.multipleZeta [k - j] : ℂ) * z ^ j) * singleGSeries j q) =
          ∑ j ∈ Finset.Icc 2 (k - 2),
            (if j ≤ a then
              (-1 : ℂ) ^ (k - a) * (Nat.choose (k - j - 1) (k - a - 1) : ℂ)
            else 0) * term j := by
      rw [sum_Icc_subset_ite ha'.2]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> dsimp only [term] <;> ring
    have h3 :
        (∑ j ∈ Finset.Icc 2 (k - a),
          ((-1 : ℂ) ^ (k - a - j) * (Nat.choose (k - j - 1) (a - 1) : ℂ) *
            (MultipleZeta.multipleZeta [k - j] : ℂ) * z ^ j) * singleGSeries j q) =
          ∑ j ∈ Finset.Icc 2 (k - 2),
            (if j ≤ k - a then
              (-1 : ℂ) ^ (k - a - j) * (Nat.choose (k - j - 1) (a - 1) : ℂ)
            else 0) * term j := by
      rw [sum_Icc_subset_ite (by omega : k - a ≤ k - 2)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> dsimp only [term] <;> ring
    rw [h1, h2, h3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
  have hj_eval : ∀ j ∈ Finset.Icc 2 (k - 2),
      (∑ a ∈ Finset.Icc 3 (k - 2),
        (alpha a (k - a) : ℂ) *
          ((if a = j then (1 : ℂ) else 0) +
            (if j ≤ a then (-1 : ℂ) ^ (k - a) * (Nat.choose (k - j - 1) (k - a - 1) : ℂ) else 0) +
            (if j ≤ k - a then
              (-1 : ℂ) ^ (k - a - j) * (Nat.choose (k - j - 1) (a - 1) : ℂ)
            else 0)) * term j) =
        ((60 * ((j - 1).factorial : ℂ) * ((k - j - 1).factorial : ℂ) / ((k - 1).factorial : ℂ)) *
          ((if j = k - 2 then (-2 : ℂ) else 0) + (if j = k - 4 then (-16 : ℂ) else 0))) *
          term j := by
    intro j hj
    rw [← Finset.sum_mul]
    congr 1
    rw [Finset.sum_congr rfl (fun a ha ↦ alpha_mul_fourier_coeff ha hj), ← Finset.mul_sum,
      mu_fourier_cancellation_coeff hk hj]
  rw [Finset.sum_congr rfl hj_eval]
  have hsplit :
      (∑ j ∈ Finset.Icc 2 (k - 2),
        ((60 * ((j - 1).factorial : ℂ) * ((k - j - 1).factorial : ℂ) / ((k - 1).factorial : ℂ)) *
          ((if j = k - 2 then (-2 : ℂ) else 0) + (if j = k - 4 then (-16 : ℂ) else 0))) *
          term j) =
      (∑ j ∈ Finset.Icc 2 (k - 2),
        if j = k - 2 then
          (60 * ((j - 1).factorial : ℂ) * ((k - j - 1).factorial : ℂ) / ((k - 1).factorial : ℂ)) *
            (-2 : ℂ) * term j
        else 0) +
      (∑ j ∈ Finset.Icc 2 (k - 2),
        if j = k - 4 then
          (60 * ((j - 1).factorial : ℂ) * ((k - j - 1).factorial : ℂ) / ((k - 1).factorial : ℂ)) *
            (-16 : ℂ) * term j
        else 0) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
  rw [hsplit, Finset.sum_ite_eq', Finset.sum_ite_eq',
    ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) h,
    ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) h]
  have hk1_ne : ((k - 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk2_ne : ((k - 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk3_ne : ((k - 3 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk4_ne : ((k - 4 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfac3_ne : ((k - 3).factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - 3))
  have hfac5_ne : ((k - 5).factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - 5))
  have hfac13 : ((k - 1).factorial : ℂ) =
      ((k - 1 : ℕ) : ℂ) * ((k - 2 : ℕ) : ℂ) * ((k - 3).factorial : ℂ) := by
    exact_mod_cast (show (k - 1).factorial = (k - 1) * (k - 2) * (k - 3).factorial by
      rw [show k - 1 = (k - 3) + 2 by omega, Nat.factorial_succ, Nat.factorial_succ,
        show k - 3 + 2 = k - 1 by omega, show k - 3 + 1 = k - 2 by omega]; ring)
  have hfac15 : ((k - 1).factorial : ℂ) = ((k - 1 : ℕ) : ℂ) * ((k - 2 : ℕ) : ℂ) *
      ((k - 3 : ℕ) : ℂ) * ((k - 4 : ℕ) : ℂ) * ((k - 5).factorial : ℂ) := by
    rw [hfac13]
    exact_mod_cast (show (k - 1) * (k - 2) * (k - 3).factorial =
        (k - 1) * (k - 2) * (k - 3) * (k - 4) * (k - 5).factorial by
      rw [show k - 3 = (k - 5) + 2 by omega, Nat.factorial_succ, Nat.factorial_succ,
        show k - 5 + 2 = k - 3 by omega, show k - 5 + 1 = k - 4 by omega]; ring)
  have hz2 : z ^ 2 = -4 * (Real.pi : ℂ) ^ 2 := by
    dsimp only [z]
    rw [show (-2 * Real.pi * Complex.I) ^ 2 = 4 * (Real.pi : ℂ) ^ 2 * Complex.I ^ 2 by ring,
      Complex.I_sq]; ring
  have hz4 : z ^ 4 = 16 * (Real.pi : ℂ) ^ 4 := by
    rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add, hz2]; ring
  have hzk2 : z ^ k = z ^ (k - 2) * z ^ 2 := by rw [← pow_add, show k - 2 + 2 = k by omega]
  have hzk4 : z ^ k = z ^ (k - 4) * z ^ 4 := by rw [← pow_add, show k - 4 + 4 = k by omega]
  have hT2 :
      60 * (((k - 2 - 1).factorial : ℂ)) * (((k - (k - 2) - 1).factorial : ℂ)) /
          ((k - 1).factorial : ℂ) * (-2 : ℂ) * term (k - 2) =
        z ^ k * ((5 : ℂ) / (((k - 1 : ℕ) : ℂ) * ((k - 2 : ℕ) : ℂ)) * singleGSeries (k - 2) q) := by
    dsimp only [term]
    rw [show k - 2 - 1 = k - 3 by omega, show k - (k - 2) - 1 = 1 by omega,
      show k - (k - 2) = 2 by omega, Nat.factorial_one, Nat.cast_one,
      multipleZeta_two_coe, hfac13, hzk2, hz2]
    field_simp; ring
  have hT4 :
      60 * (((k - 4 - 1).factorial : ℂ)) * (((k - (k - 4) - 1).factorial : ℂ)) /
          ((k - 1).factorial : ℂ) * (-16 : ℂ) * term (k - 4) =
        -(z ^ k * ((4 : ℂ) / (((k - 1 : ℕ) : ℂ) * ((k - 2 : ℕ) : ℂ) *
          ((k - 3 : ℕ) : ℂ) * ((k - 4 : ℕ) : ℂ)) * singleGSeries (k - 4) q)) := by
    dsimp only [term]
    rw [show k - 4 - 1 = k - 5 by omega, show k - (k - 4) - 1 = 3 by omega,
      show k - (k - 4) = 4 by omega, show Nat.factorial 3 = 6 from rfl,
      show ((6 : ℕ) : ℂ) = 6 from rfl, multipleZeta_four_coe, hfac15, hzk4, hz4]
    field_simp; ring
  rw [hT2, hT4]; ring

/-! ### Main Weighted Sum Identity and Low-Weight Specializations -/

/-- **Weighted sum formula for double Eisenstein series**: for every integer $k \ge 6$ and
$\tau \in \mathbb{H}$,
$$G_k(\tau) = \sum_{\substack{a+b=k \\ a \ge 3,\, b \ge 2}} \alpha_{a,b}\, G_{a,b}(\tau).$$ -/
theorem main_doubleEisenstein (k : ℕ) (hk : 6 ≤ k) (τ : ℍ) :
    singleEisenstein k τ =
      ∑ a ∈ Finset.Icc 3 (k - 2),
        (alpha a (k - a) : ℂ) * doubleEisenstein a (k - a) τ := by
  let q := Complex.exp (2 * Real.pi * Complex.I * τ)
  let z := (-2 * Real.pi * Complex.I : ℂ)
  have hq : ‖q‖ < 1 := norm_cexp_two_pi_mul_I_mul_lt_one τ
  have hfourier : ∀ a ∈ Finset.Icc 3 (k - 2),
      (alpha a (k - a) : ℂ) * doubleEisenstein a (k - a) τ =
        (alpha a (k - a) : ℂ) * (MultipleZeta.multipleZeta [a, k - a] : ℂ) +
          z ^ k * ((alpha a (k - a) : ℂ) * doubleGSeries a (k - a) q) +
          (alpha a (k - a) : ℂ) *
            (z ^ a * (MultipleZeta.multipleZeta [k - a] : ℂ) * singleGSeries a q +
              (∑ j ∈ Finset.Icc 2 a,
                ((-1 : ℂ) ^ (k - a) * (Nat.choose (k - j - 1) (k - a - 1) : ℂ) *
                  (MultipleZeta.multipleZeta [k - j] : ℂ) * z ^ j) * singleGSeries j q) +
              (∑ j ∈ Finset.Icc 2 (k - a),
                ((-1 : ℂ) ^ (k - a - j) * (Nat.choose (k - j - 1) (a - 1) : ℂ) *
                  (MultipleZeta.multipleZeta [k - j] : ℂ) * z ^ j) * singleGSeries j q)) := by
    intro a ha
    have ha' := Finset.mem_Icc.mp ha
    rw [doubleEisenstein_eq_fourier (by omega : 3 ≤ a) (by omega : 2 ≤ k - a) τ,
      show a + (k - a) = k by omega]
    ring
  rw [Finset.sum_congr rfl hfourier, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  have hmzv := congrArg Complex.ofReal (weighted_sum_multipleZeta k hk)
  push_cast at hmzv
  rw [← hmzv, ← main_divisorSum k hk hq, sum_depth_one_fourier_terms hk τ,
    singleEisenstein_eq_fourier (by omega : 3 ≤ k) τ]
  dsimp only [q, z]; ring

/-- Weight-$6$ specialization of the double Eisenstein series weighted sum formula:
$G_6(\tau) = 6 G_{3,3}(\tau) - 3 G_{4,2}(\tau)$. -/
theorem singleEisenstein_six (τ : ℍ) :
    singleEisenstein 6 τ = 6 * doubleEisenstein 3 3 τ - 3 * doubleEisenstein 4 2 τ := by
  rw [main_doubleEisenstein 6 (by decide) τ, show 6 - 2 = 4 from rfl,
    Finset.sum_Icc_succ_top (by decide : 3 ≤ 4), Finset.Icc_self, Finset.sum_singleton,
    show 6 - 3 = 3 from rfl, show 6 - 4 = 2 from rfl, alpha_3_3, alpha_4_2]
  push_cast; ring

/-- Weight-$7$ specialization of the double Eisenstein series weighted sum formula:
$G_7(\tau) = 4 G_{3,4}(\tau) + 3 G_{4,3}(\tau) - 2 G_{5,2}(\tau)$. -/
theorem singleEisenstein_seven (τ : ℍ) :
    singleEisenstein 7 τ =
      4 * doubleEisenstein 3 4 τ + 3 * doubleEisenstein 4 3 τ - 2 * doubleEisenstein 5 2 τ := by
  rw [main_doubleEisenstein 7 (by decide) τ, show 7 - 2 = 5 from rfl,
    Finset.sum_Icc_succ_top (by decide : 3 ≤ 5), Finset.sum_Icc_succ_top (by decide : 3 ≤ 4),
    Finset.Icc_self, Finset.sum_singleton, show 7 - 3 = 4 from rfl, show 7 - 4 = 3 from rfl,
    show 7 - 5 = 2 from rfl, alpha_3_4, alpha_4_3, alpha_5_2]
  push_cast; ring

/-- Weight-$8$ specialization of the double Eisenstein series weighted sum formula:
$G_8(\tau) = \frac{1}{7}(20 G_{3,5}(\tau) + 30 G_{4,4}(\tau) + 16 G_{5,3}(\tau)
  - 10 G_{6,2}(\tau))$. -/
theorem singleEisenstein_eight (τ : ℍ) :
    singleEisenstein 8 τ =
      (1 / 7 : ℂ) *
        (20 * doubleEisenstein 3 5 τ + 30 * doubleEisenstein 4 4 τ +
          16 * doubleEisenstein 5 3 τ - 10 * doubleEisenstein 6 2 τ) := by
  rw [main_doubleEisenstein 8 (by decide) τ, show 8 - 2 = 6 from rfl,
    Finset.sum_Icc_succ_top (by decide : 3 ≤ 6), Finset.sum_Icc_succ_top (by decide : 3 ≤ 5),
    Finset.sum_Icc_succ_top (by decide : 3 ≤ 4), Finset.Icc_self, Finset.sum_singleton,
    show 8 - 3 = 5 from rfl, show 8 - 4 = 4 from rfl, show 8 - 5 = 3 from rfl,
    show 8 - 6 = 2 from rfl, alpha_3_5, alpha_4_4, alpha_5_3, alpha_6_2]
  push_cast; ring

/-- Weight-$9$ specialization of the double Eisenstein series weighted sum formula:
$G_9(\tau) = \frac{1}{14}(30 G_{3,6}(\tau) + 60 G_{4,5}(\tau) + 66 G_{5,4}(\tau)
  + 35 G_{6,3}(\tau) - 15 G_{7,2}(\tau))$. -/
theorem singleEisenstein_nine (τ : ℍ) :
    singleEisenstein 9 τ =
      (1 / 14 : ℂ) *
        (30 * doubleEisenstein 3 6 τ + 60 * doubleEisenstein 4 5 τ +
          66 * doubleEisenstein 5 4 τ + 35 * doubleEisenstein 6 3 τ -
          15 * doubleEisenstein 7 2 τ) := by
  rw [main_doubleEisenstein 9 (by decide) τ, show 9 - 2 = 7 from rfl,
    Finset.sum_Icc_succ_top (by decide : 3 ≤ 7), Finset.sum_Icc_succ_top (by decide : 3 ≤ 6),
    Finset.sum_Icc_succ_top (by decide : 3 ≤ 5), Finset.sum_Icc_succ_top (by decide : 3 ≤ 4),
    Finset.Icc_self, Finset.sum_singleton, show 9 - 3 = 6 from rfl, show 9 - 4 = 5 from rfl,
    show 9 - 5 = 4 from rfl, show 9 - 6 = 3 from rfl, show 9 - 7 = 2 from rfl,
    alpha_3_6, alpha_4_5, alpha_5_4, alpha_6_3, alpha_7_2]
  push_cast; ring

end Papers.arxiv_2607_21358
