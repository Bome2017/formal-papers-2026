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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Weight Coefficients for the Double Eisenstein Series Weighted Sum Formula

This module defines the rational weight coefficients `alpha a b` and their unnormalized integer
counterparts `mu i k`, establishes the factorial normalization identities relating `alpha` and
`mu`, proves the generating polynomial identity for `mu`, and verifies small-weight values.

## Main declarations

- `Papers.«arxiv-2607.21358».mu`: unnormalized integer coefficients `μ_{i,k}`.
- `Papers.«arxiv-2607.21358».alpha`: normalized rational coefficients `α_{a,b}`.
- `Papers.«arxiv-2607.21358».alpha_eq_mu_div`: expression of `alpha a b` via `mu (a - 1) (a + b)`.
- `Papers.«arxiv-2607.21358».alpha_eq_factorial_mul_mu`: factorial normalization identity.
- `Papers.«arxiv-2607.21358».mu_generating_poly`: generating polynomial identity for `mu`.
-/

@[expose] public section

namespace Papers.arxiv_2607_21358

/-- Unnormalized integer coefficients `μ_{i,k}` for the weighted sum formula, with the convention
that binomial coefficients with negative lower index vanish (guarded by `3 ≤ i` on `i - 3`). -/
def mu (i k : ℕ) : ℤ :=
  (2 ^ (i - 1) - 1 : ℤ) * (Nat.choose (k - 6) (i - 1) : ℤ) +
    (2 ^ (i - 2) + 2 : ℤ) * (Nat.choose (k - 6) (i - 2) : ℤ) -
    (if 3 ≤ i then (Nat.choose (k - 6) (i - 3) : ℤ) else 0)

/-- Equational characterization of `mu` as a function. -/
theorem mu_def :
    mu = fun i k ↦
      (2 ^ (i - 1) - 1 : ℤ) * (Nat.choose (k - 6) (i - 1) : ℤ) +
        (2 ^ (i - 2) + 2 : ℤ) * (Nat.choose (k - 6) (i - 2) : ℤ) -
        (if 3 ≤ i then (Nat.choose (k - 6) (i - 3) : ℤ) else 0) :=
  rfl

/-- Applied equational lemma for `mu i k`. -/
theorem mu_apply (i k : ℕ) :
    mu i k =
      (2 ^ (i - 1) - 1 : ℤ) * (Nat.choose (k - 6) (i - 1) : ℤ) +
        (2 ^ (i - 2) + 2 : ℤ) * (Nat.choose (k - 6) (i - 2) : ℤ) -
        (if 3 ≤ i then (Nat.choose (k - 6) (i - 3) : ℤ) else 0) :=
  rfl

/-- Normalized rational weight coefficients `α_{a,b}` for the weighted sum formula, with the
convention that binomial coefficients with negative lower index vanish (`4 ≤ a` guard). -/
def alpha (a b : ℕ) : ℚ :=
  let k := a + b
  (60 : ℚ) / (b : ℚ) * (Nat.choose (k - 1) (a - 1) : ℚ)⁻¹ *
    ((2 ^ (a - 2) - 1 : ℚ) * (Nat.choose (k - 6) (a - 2) : ℚ) +
      (2 ^ (a - 3) + 2 : ℚ) * (Nat.choose (k - 6) (a - 3) : ℚ) -
      (if 4 ≤ a then (Nat.choose (k - 6) (a - 4) : ℚ) else 0))

/-- Equational characterization of `alpha` as a function. -/
theorem alpha_def :
    alpha = fun (a b : ℕ) ↦
      (60 : ℚ) / (b : ℚ) * (Nat.choose (a + b - 1) (a - 1) : ℚ)⁻¹ *
        ((2 ^ (a - 2) - 1 : ℚ) * (Nat.choose (a + b - 6) (a - 2) : ℚ) +
          (2 ^ (a - 3) + 2 : ℚ) * (Nat.choose (a + b - 6) (a - 3) : ℚ) -
          (if 4 ≤ a then (Nat.choose (a + b - 6) (a - 4) : ℚ) else 0)) :=
  rfl

/-- Applied equational lemma for `alpha a b`. -/
theorem alpha_apply (a b : ℕ) :
    alpha a b =
      (60 : ℚ) / (b : ℚ) * (Nat.choose (a + b - 1) (a - 1) : ℚ)⁻¹ *
        ((2 ^ (a - 2) - 1 : ℚ) * (Nat.choose (a + b - 6) (a - 2) : ℚ) +
          (2 ^ (a - 3) + 2 : ℚ) * (Nat.choose (a + b - 6) (a - 3) : ℚ) -
          (if 4 ≤ a then (Nat.choose (a + b - 6) (a - 4) : ℚ) else 0)) :=
  rfl

/-- Expresses `alpha a b` in terms of `mu (a - 1) (a + b)` for `3 ≤ a` and `2 ≤ b`. -/
theorem alpha_eq_mu_div {a b : ℕ} (ha : 3 ≤ a) (_hb : 2 ≤ b) :
    alpha a b =
      (60 : ℚ) / (b : ℚ) * (Nat.choose (a + b - 1) (a - 1) : ℚ)⁻¹ *
        (mu (a - 1) (a + b) : ℚ) := by
  rw [alpha_apply, mu_apply]
  have h1 : a - 1 - 1 = a - 2 := by omega
  have h2 : a - 1 - 2 = a - 3 := by omega
  have h3 : a - 1 - 3 = a - 4 := by omega
  rw [h1, h2, h3]
  congr 1
  split_ifs <;> first | omega | (push_cast; ring)

/-- Factorial normalization identity expressing `alpha a b` via factorials and
`mu (a - 1) (a + b)`. -/
theorem alpha_eq_factorial_mul_mu {a b : ℕ} (ha : 3 ≤ a) (hb : 2 ≤ b) :
    alpha a b =
      (60 : ℚ) * ((a - 1).factorial : ℚ) * ((b - 1).factorial : ℚ) /
        ((a + b - 1).factorial : ℚ) * (mu (a - 1) (a + b) : ℚ) := by
  rw [alpha_eq_mu_div ha hb]
  have hle : a - 1 ≤ a + b - 1 := by omega
  have hsub : a + b - 1 - (a - 1) = b := by omega
  have hchoose := Nat.choose_mul_factorial_mul_factorial hle
  rw [hsub] at hchoose
  have hchooseQ :
      (Nat.choose (a + b - 1) (a - 1) : ℚ) * ((a - 1).factorial : ℚ) * (b.factorial : ℚ) =
        ((a + b - 1).factorial : ℚ) := by
    exact_mod_cast hchoose
  have hbfac : (b.factorial : ℚ) = (b : ℚ) * ((b - 1).factorial : ℚ) := by
    cases b with
    | zero => omega
    | succ b' =>
      simp [Nat.factorial_succ]
  have hb0 : (b : ℚ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
  have hchoose0 : (Nat.choose (a + b - 1) (a - 1) : ℚ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt (Nat.choose_pos hle)
  have hfac_k : ((a + b - 1).factorial : ℚ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero (a + b - 1)
  have hfac_a : ((a - 1).factorial : ℚ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero (a - 1)
  have hfac_b : ((b - 1).factorial : ℚ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero (b - 1)
  rw [hbfac] at hchooseQ
  field_simp
  calc
    (mu (a - 1) (a + b) : ℚ) * ((a + b - 1).factorial : ℚ)
        = (mu (a - 1) (a + b) : ℚ) *
            ((Nat.choose (a + b - 1) (a - 1) : ℚ) * ((a - 1).factorial : ℚ) *
              ((b : ℚ) * ((b - 1).factorial : ℚ))) := by rw [← hchooseQ]
    _ = (b : ℚ) * (Nat.choose (a + b - 1) (a - 1) : ℚ) * (mu (a - 1) (a + b) : ℚ) *
          ((a - 1).factorial : ℚ) * ((b - 1).factorial : ℚ) := by ring

private lemma sum_Icc_shift_one {R : Type*} [AddCommMonoid R] (n : ℕ) (f : ℕ → R)
    (hf0 : f 1 = 0) (hf1 : f (n + 2) = 0) (hf2 : f (n + 3) = 0) :
    ∑ i ∈ Finset.Icc 2 (n + 3), f i = ∑ j ∈ Finset.range (n + 1), f (j + 1) := by
  have hleft : ∑ i ∈ Finset.Icc 2 (n + 3), f i = ∑ i ∈ Finset.Icc 1 (n + 3), f i := by
    have hmem : (1 : ℕ) ∉ Finset.Icc 2 (n + 3) := by simp
    have hinsert : insert 1 (Finset.Icc 2 (n + 3)) = Finset.Icc 1 (n + 3) := by
      ext i
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [← hinsert, Finset.sum_insert hmem, hf0, zero_add]
  rw [hleft]
  have hsplit : ∑ i ∈ Finset.Icc 1 (n + 3), f i = ∑ i ∈ Finset.Icc 1 (n + 1), f i := by
    have h1 : Finset.Icc 1 (n + 3) = insert (n + 3) (Finset.Icc 1 (n + 2)) := by
      ext i
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have h2 : Finset.Icc 1 (n + 2) = insert (n + 2) (Finset.Icc 1 (n + 1)) := by
      ext i
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hm1 : n + 3 ∉ Finset.Icc 1 (n + 2) := by simp
    have hm2 : n + 2 ∉ Finset.Icc 1 (n + 1) := by simp
    rw [h1, Finset.sum_insert hm1, hf2, zero_add, h2, Finset.sum_insert hm2, hf1, zero_add]
  rw [hsplit]
  refine Finset.sum_bij (fun i _ ↦ i - 1) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_Icc] at hi
    simp only [Finset.mem_range]
    omega
  · intro i₁ hi₁ i₂ hi₂ h
    simp only [Finset.mem_Icc] at hi₁ hi₂
    omega
  · intro j hj
    simp only [Finset.mem_range] at hj
    exact ⟨j + 1, by simp only [Finset.mem_Icc]; omega, by omega⟩
  · intro i hi
    simp only [Finset.mem_Icc] at hi
    congr 1
    omega

private lemma sum_Icc_shift_two {R : Type*} [AddCommMonoid R] (n : ℕ) (f : ℕ → R)
    (hf : f (n + 3) = 0) :
    ∑ i ∈ Finset.Icc 2 (n + 3), f i = ∑ j ∈ Finset.range (n + 1), f (j + 2) := by
  have h1 : Finset.Icc 2 (n + 3) = insert (n + 3) (Finset.Icc 2 (n + 2)) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hm1 : n + 3 ∉ Finset.Icc 2 (n + 2) := by simp
  rw [h1, Finset.sum_insert hm1, hf, zero_add]
  refine Finset.sum_bij (fun i _ ↦ i - 2) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_Icc] at hi
    simp only [Finset.mem_range]
    omega
  · intro i₁ hi₁ i₂ hi₂ h
    simp only [Finset.mem_Icc] at hi₁ hi₂
    omega
  · intro j hj
    simp only [Finset.mem_range] at hj
    exact ⟨j + 2, by simp only [Finset.mem_Icc]; omega, by omega⟩
  · intro i hi
    simp only [Finset.mem_Icc] at hi
    congr 1
    omega

private lemma sum_Icc_shift_three {R : Type*} [AddCommMonoid R] (n : ℕ) (f : ℕ → R)
    (hf : f 2 = 0) :
    ∑ i ∈ Finset.Icc 2 (n + 3), f i = ∑ j ∈ Finset.range (n + 1), f (j + 3) := by
  have h1 : Finset.Icc 2 (n + 3) = insert 2 (Finset.Icc 3 (n + 3)) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hm1 : (2 : ℕ) ∉ Finset.Icc 3 (n + 3) := by simp
  rw [h1, Finset.sum_insert hm1, hf, zero_add]
  refine Finset.sum_bij (fun i _ ↦ i - 3) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_Icc] at hi
    simp only [Finset.mem_range]
    omega
  · intro i₁ hi₁ i₂ hi₂ h
    simp only [Finset.mem_Icc] at hi₁ hi₂
    omega
  · intro j hj
    simp only [Finset.mem_range] at hj
    exact ⟨j + 3, by simp only [Finset.mem_Icc]; omega, by omega⟩
  · intro i hi
    simp only [Finset.mem_Icc] at hi
    congr 1
    omega

/-- Generating polynomial identity for `mu i k` over an arbitrary commutative ring. -/
theorem mu_generating_poly {R : Type*} [CommRing R] {k : ℕ} (hk : 6 ≤ k) (x y : R) :
    ∑ i ∈ Finset.Icc 2 (k - 3), (mu i k : R) * x ^ i * y ^ (k - 2 - i) =
      x * y * (y * (x + y) * (2 * x + y) ^ (k - 6) - (x - y) ^ 2 * (x + y) ^ (k - 6)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hk3 : n + 6 - 3 = n + 3 := by omega
  have hk6 : n + 6 - 6 = n := by omega
  rw [hk3, hk6]
  have h_lhs :
      ∑ i ∈ Finset.Icc 2 (n + 3), (mu i (n + 6) : R) * x ^ i * y ^ (n + 6 - 2 - i) =
        ∑ i ∈ Finset.Icc 2 (n + 3),
          ((2 ^ (i - 1) - 1 : R) * (Nat.choose n (i - 1) : R) * x ^ i * y ^ (n + 4 - i)) +
        ∑ i ∈ Finset.Icc 2 (n + 3),
          ((2 ^ (i - 2) + 2 : R) * (Nat.choose n (i - 2) : R) * x ^ i * y ^ (n + 4 - i)) -
        ∑ i ∈ Finset.Icc 2 (n + 3),
          ((if 3 ≤ i then (Nat.choose n (i - 3) : R) else 0) * x ^ i * y ^ (n + 4 - i)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hk2 : n + 6 - 2 - i = n + 4 - i := by omega
    rw [mu_apply, hk6, hk2]
    split_ifs <;> push_cast <;> ring
  rw [h_lhs]
  have hs1 :
      ∑ i ∈ Finset.Icc 2 (n + 3),
          (2 ^ (i - 1) - 1 : R) * (Nat.choose n (i - 1) : R) * x ^ i * y ^ (n + 4 - i) =
        ∑ j ∈ Finset.range (n + 1),
          (2 ^ j - 1 : R) * (Nat.choose n j : R) * x ^ (j + 1) * y ^ (n - j + 3) := by
    refine (sum_Icc_shift_one n (fun i ↦
      (2 ^ (i - 1) - 1 : R) * (Nat.choose n (i - 1) : R) * x ^ i * y ^ (n + 4 - i))
      ?_ ?_ ?_).trans (Finset.sum_congr rfl fun j hj ↦ ?_)
    · simp
    · simp
    · simp [Nat.choose_eq_zero_of_lt (by omega : n < n + 2)]
    · simp only [Finset.mem_range] at hj
      have hexp : n + 4 - (j + 1) = n - j + 3 := by omega
      rw [Nat.add_sub_cancel, hexp]
  have hs2 :
      ∑ i ∈ Finset.Icc 2 (n + 3),
          (2 ^ (i - 2) + 2 : R) * (Nat.choose n (i - 2) : R) * x ^ i * y ^ (n + 4 - i) =
        ∑ j ∈ Finset.range (n + 1),
          (2 ^ j + 2 : R) * (Nat.choose n j : R) * x ^ (j + 2) * y ^ (n - j + 2) := by
    refine (sum_Icc_shift_two n (fun i ↦
      (2 ^ (i - 2) + 2 : R) * (Nat.choose n (i - 2) : R) * x ^ i * y ^ (n + 4 - i))
      ?_).trans (Finset.sum_congr rfl fun j hj ↦ ?_)
    · simp
    · simp only [Finset.mem_range] at hj
      have hexp : n + 4 - (j + 2) = n - j + 2 := by omega
      rw [Nat.add_sub_cancel, hexp]
  have hs3 :
      ∑ i ∈ Finset.Icc 2 (n + 3),
          (if 3 ≤ i then (Nat.choose n (i - 3) : R) else 0) * x ^ i * y ^ (n + 4 - i) =
        ∑ j ∈ Finset.range (n + 1),
          (Nat.choose n j : R) * x ^ (j + 3) * y ^ (n - j + 1) := by
    refine (sum_Icc_shift_three n (fun i ↦
      (if 3 ≤ i then (Nat.choose n (i - 3) : R) else 0) * x ^ i * y ^ (n + 4 - i))
      ?_).trans (Finset.sum_congr rfl fun j hj ↦ ?_)
    · simp
    · simp only [Finset.mem_range] at hj
      have h3 : 3 ≤ j + 3 := by omega
      have hexp : n + 4 - (j + 3) = n - j + 1 := by omega
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd h3 h), Nat.add_sub_cancel, hexp]
  rw [hs1, hs2, hs3]
  have h2xy : (2 * x + y) ^ n =
      ∑ j ∈ Finset.range (n + 1), (2 * x) ^ j * y ^ (n - j) * (Nat.choose n j : R) :=
    add_pow (2 * x) y n
  have hxy : (x + y) ^ n =
      ∑ j ∈ Finset.range (n + 1), x ^ j * y ^ (n - j) * (Nat.choose n j : R) :=
    add_pow x y n
  rw [h2xy, hxy]
  simp only [mul_sub, ← mul_assoc, Finset.mul_sum]
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_pow, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add]
  ring

/-- Small-weight check: `alpha 3 3 = 6`. -/
theorem alpha_3_3 : alpha 3 3 = 6 := by
  rw [alpha_apply]
  norm_num [Nat.choose_succ_succ]

/-- Small-weight check: `alpha 4 2 = -3`. -/
theorem alpha_4_2 : alpha 4 2 = -3 := by
  rw [alpha_apply]
  norm_num [Nat.choose_succ_succ]

/-- Small-weight check: `alpha 3 4 = 4`. -/
theorem alpha_3_4 : alpha 3 4 = 4 := by
  rw [alpha_apply]
  norm_num [Nat.choose_succ_succ]

/-- Small-weight check: `alpha 4 3 = 3`. -/
theorem alpha_4_3 : alpha 4 3 = 3 := by
  rw [alpha_apply]
  norm_num [Nat.choose_succ_succ]

/-- Small-weight check: `alpha 5 2 = -2`. -/
theorem alpha_5_2 : alpha 5 2 = -2 := by
  rw [alpha_apply]
  norm_num [Nat.choose_succ_succ]

/-- Small-weight check: `alpha 3 5 = 20 / 7`. -/
theorem alpha_3_5 : alpha 3 5 = 20 / 7 := by
  rw [alpha_apply]
  norm_num [Nat.choose_succ_succ]

/-- Small-weight check: `alpha 4 4 = 30 / 7`. -/
theorem alpha_4_4 : alpha 4 4 = 30 / 7 := by
  rw [alpha_apply]
  norm_num [Nat.choose_succ_succ]

/-- Small-weight check: `alpha 5 3 = 16 / 7`. -/
theorem alpha_5_3 : alpha 5 3 = 16 / 7 := by
  rw [alpha_apply]
  norm_num [Nat.choose_succ_succ]

/-- Small-weight check: `alpha 6 2 = -10 / 7`. -/
theorem alpha_6_2 : alpha 6 2 = -10 / 7 := by
  rw [alpha_apply]
  norm_num [Nat.choose_succ_succ]

/-- Small-weight check: `alpha 3 6 = 30 / 14`. -/
theorem alpha_3_6 : alpha 3 6 = 30 / 14 := by
  rw [alpha_apply]
  norm_num [Nat.choose_succ_succ]

/-- Small-weight check: `alpha 4 5 = 60 / 14`. -/
theorem alpha_4_5 : alpha 4 5 = 60 / 14 := by
  rw [alpha_apply]
  norm_num [Nat.choose_succ_succ]

/-- Small-weight check: `alpha 5 4 = 66 / 14`. -/
theorem alpha_5_4 : alpha 5 4 = 66 / 14 := by
  rw [alpha_apply]
  norm_num [Nat.choose_succ_succ]

/-- Small-weight check: `alpha 6 3 = 35 / 14`. -/
theorem alpha_6_3 : alpha 6 3 = 35 / 14 := by
  rw [alpha_apply]
  norm_num [Nat.choose_succ_succ]

/-- Small-weight check: `alpha 7 2 = -15 / 14`. -/
theorem alpha_7_2 : alpha 7 2 = -15 / 14 := by
  rw [alpha_apply]
  norm_num [Nat.choose_succ_succ]

end Papers.arxiv_2607_21358
