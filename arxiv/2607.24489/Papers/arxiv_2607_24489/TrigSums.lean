module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atiratch Laoharenoo and
   Chanatip Sujsuntinukul, "Asymptotic areas between powers of sine and cosine curves",
   arXiv:2607.24489 (v1), https://arxiv.org/abs/2607.24489.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2607_24489.Defs

/-!
# Finite Trigonometric Sums, Power Reductions, and Explicit Area Sums

This module formalizes the finite arithmetic-progression sums of sines and cosines, the
trigonometric power-reduction identities for $\sin^n \theta$ and $\cos^n \theta$, the resulting
harmonic expansions of `sinPowDiff` and `cosPowDiff`, and the closed-form finite-sum expressions
appearing in the explicit evaluation of $I_{n,\rho}$ and $J_{n,\rho}$ on $[0, 1/2]$.

## Main declarations

* `sum_Icc_cos_add_mul`, `sum_Icc_cos_add_two_mul_sub_one`, `sum_Icc_sin_add_mul`,
  `sum_Icc_sin_add_two_mul_sub_one`: closed forms for finite arithmetic-progression sums of
  cosines and sines.
* `sin_pow_eq_sum_odd`, `sin_pow_eq_sum_even`, `cos_pow_eq_sum_odd`, `cos_pow_eq_sum_even`:
  power-reduction formulas for `sin θ ^ n` and `cos θ ^ n`.
* `sinPowDiff_eq_sum_odd`, `sinPowDiff_eq_sum_even`, `cosPowDiff_eq_sum_odd`,
  `cosPowDiff_eq_sum_even`: harmonic expansions of `sinPowDiff` and `cosPowDiff` in terms of
  `sinHarmDiff` and `cosHarmDiff`.
* `sinAreaFormulaOdd`, `cosAreaFormulaOdd`, `sinAreaFormulaEven`, `cosAreaFormulaEven`:
  closed-form finite trigonometric sums for $I_{n,\rho}$ and $J_{n,\rho}$ on $[0, 1/2]$.

## Source correspondence

Formalized from `arXiv:2607.24489v1`:

* : `sum_Icc_cos_add_mul`, `sum_Icc_cos_add_two_mul_sub_one`,
  `sum_Icc_sin_add_mul`, `sum_Icc_sin_add_two_mul_sub_one`, `sin_pow_eq_sum_odd`,
  `sin_pow_eq_sum_even`, `cos_pow_eq_sum_odd`, `cos_pow_eq_sum_even`.
* Section 1 ( RHS sums) and Section 3 (harmonic expansions of $s_{n,k}$ and
  $c_{n,k}$): `sinPowDiff_eq_sum_odd`, `sinPowDiff_eq_sum_even`, `cosPowDiff_eq_sum_odd`,
  `cosPowDiff_eq_sum_even`, `sinAreaFormulaOdd`, `cosAreaFormulaOdd`, `sinAreaFormulaEven`,
  `cosAreaFormulaEven`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_24489

open scoped BigOperators

/-! ### Finite trigonometric sums -/

/-- Closed form for the finite cosine arithmetic-progression sum
`∑ k ∈ Finset.Icc 1 n, cos (α + k * θ)` whenever `sin (θ / 2) ≠ 0`. -/
theorem sum_Icc_cos_add_mul (α : ℝ) {θ : ℝ} (hθ : Real.sin (θ / 2) ≠ 0) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, Real.cos (α + (k : ℝ) * θ) =
      (Real.sin (α + ((n : ℝ) + 1 / 2) * θ) - Real.sin (α + θ / 2)) /
        (2 * Real.sin (θ / 2)) := by
  have hden : 2 * Real.sin (θ / 2) ≠ 0 := mul_ne_zero two_ne_zero hθ
  rw [eq_div_iff hden]
  induction n with
  | zero =>
    simp [div_eq_mul_inv, mul_comm]
  | succ n ih =>
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : n + 1 ∉ Finset.Icc 1 n := by simp
    rw [hIcc, Finset.sum_insert hnotmem, add_mul, ih]
    have hstep : Real.cos (α + ((n + 1 : ℕ) : ℝ) * θ) * (2 * Real.sin (θ / 2)) =
        Real.sin (α + (((n + 1 : ℕ) : ℝ) + 1 / 2) * θ) -
          Real.sin (α + ((n : ℝ) + 1 / 2) * θ) := by
      rw [Real.sin_sub_sin]
      push_cast
      have ha : (α + ((n : ℝ) + 1 + 1 / 2) * θ - (α + ((n : ℝ) + 1 / 2) * θ)) / 2 = θ / 2 := by
        ring
      have hb : (α + ((n : ℝ) + 1 + 1 / 2) * θ + (α + ((n : ℝ) + 1 / 2) * θ)) / 2 =
          α + ((n : ℝ) + 1) * θ := by
        ring
      rw [ha, hb]
      ring
    linarith

/-- Closed form for the finite odd-step cosine sum
`∑ k ∈ Finset.Icc 1 n, cos (α + (2 * k - 1) * θ)` whenever `sin θ ≠ 0`. -/
theorem sum_Icc_cos_add_two_mul_sub_one (α : ℝ) {θ : ℝ} (hθ : Real.sin θ ≠ 0) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, Real.cos (α + (2 * (k : ℝ) - 1) * θ) =
      (Real.sin (α + 2 * (n : ℝ) * θ) - Real.sin α) / (2 * Real.sin θ) := by
  have hθ' : Real.sin ((2 * θ) / 2) ≠ 0 := by simpa using hθ
  have h := sum_Icc_cos_add_mul (α - θ) hθ' n
  have hlhs : ∑ k ∈ Finset.Icc 1 n, Real.cos (α + (2 * (k : ℝ) - 1) * θ) =
      ∑ k ∈ Finset.Icc 1 n, Real.cos (α - θ + (k : ℝ) * (2 * θ)) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    ring
  rw [hlhs, h]
  have h1 : α - θ + ((n : ℝ) + 1 / 2) * (2 * θ) = α + 2 * (n : ℝ) * θ := by ring
  have h2 : α - θ + (2 * θ) / 2 = α := by ring
  have h3 : (2 * θ) / 2 = θ := by ring
  rw [h1, h2, h3]

/-- Closed form for the finite sine arithmetic-progression sum
`∑ k ∈ Finset.Icc 1 n, sin (α + k * θ)` whenever `sin (θ / 2) ≠ 0`. -/
theorem sum_Icc_sin_add_mul (α : ℝ) {θ : ℝ} (hθ : Real.sin (θ / 2) ≠ 0) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, Real.sin (α + (k : ℝ) * θ) =
      (Real.cos (α + θ / 2) - Real.cos (α + ((n : ℝ) + 1 / 2) * θ)) /
        (2 * Real.sin (θ / 2)) := by
  have hlhs : ∑ k ∈ Finset.Icc 1 n, Real.sin (α + (k : ℝ) * θ) =
      ∑ k ∈ Finset.Icc 1 n, Real.cos (α - Real.pi / 2 + (k : ℝ) * θ) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show α - Real.pi / 2 + (k : ℝ) * θ = α + (k : ℝ) * θ - Real.pi / 2 by ring,
      Real.cos_sub_pi_div_two]
  rw [hlhs, sum_Icc_cos_add_mul (α - Real.pi / 2) hθ n,
    show α - Real.pi / 2 + ((n : ℝ) + 1 / 2) * θ =
      α + ((n : ℝ) + 1 / 2) * θ - Real.pi / 2 by ring,
    show α - Real.pi / 2 + θ / 2 = α + θ / 2 - Real.pi / 2 by ring,
    Real.sin_sub_pi_div_two, Real.sin_sub_pi_div_two]
  ring

/-- Closed form for the finite odd-step sine sum
`∑ k ∈ Finset.Icc 1 n, sin (α + (2 * k - 1) * θ)` whenever `sin θ ≠ 0`. -/
theorem sum_Icc_sin_add_two_mul_sub_one (α : ℝ) {θ : ℝ} (hθ : Real.sin θ ≠ 0) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, Real.sin (α + (2 * (k : ℝ) - 1) * θ) =
      (Real.cos α - Real.cos (α + 2 * (n : ℝ) * θ)) / (2 * Real.sin θ) := by
  have h := sum_Icc_sin_add_mul (α - θ) (show Real.sin ((2 * θ) / 2) ≠ 0 by simpa using hθ) n
  have hlhs : ∑ k ∈ Finset.Icc 1 n, Real.sin (α + (2 * (k : ℝ) - 1) * θ) =
      ∑ k ∈ Finset.Icc 1 n, Real.sin (α - θ + (k : ℝ) * (2 * θ)) :=
    Finset.sum_congr rfl fun k _ ↦ by congr 1; ring
  rw [hlhs, h, show α - θ + ((n : ℝ) + 1 / 2) * (2 * θ) = α + 2 * (n : ℝ) * θ by ring,
    show α - θ + (2 * θ) / 2 = α by ring, show (2 * θ) / 2 = θ by ring]

/-! ### Power-reduction formulas -/

private lemma complex_exp_I_mul_add_exp_neg_I_mul (x : ℝ) :
    Complex.exp ((x : ℂ) * Complex.I) + Complex.exp (-((x : ℂ) * Complex.I)) =
      2 * (Real.cos x : ℂ) := by
  rw [Complex.ofReal_cos, Complex.cos, show -(x : ℂ) * Complex.I = -((x : ℂ) * Complex.I) by ring]
  ring

private lemma complex_exp_I_mul_sub_exp_neg_I_mul (x : ℝ) :
    Complex.exp ((x : ℂ) * Complex.I) - Complex.exp (-((x : ℂ) * Complex.I)) =
      2 * Complex.I * (Real.sin x : ℂ) := by
  rw [Complex.ofReal_sin, Complex.sin, show -(x : ℂ) * Complex.I = -((x : ℂ) * Complex.I) by ring]
  have hI2 : (Complex.I : ℂ) ^ 2 = -1 := Complex.I_sq
  linear_combination -(Complex.exp (-((x : ℂ) * Complex.I)) -
    Complex.exp ((x : ℂ) * Complex.I)) * hI2

private lemma complex_exp_I_mul_pow_sub_of_le {n m : ℕ} (hm : m ≤ n) (θ : ℝ) :
    Complex.exp ((θ : ℂ) * Complex.I) ^ (n - m) *
      Complex.exp (-((θ : ℂ) * Complex.I)) ^ m =
    Complex.exp ((((n : ℝ) - 2 * (m : ℝ)) * θ : ℝ) * Complex.I) := by
  rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add, Nat.cast_sub hm]
  congr 1
  push_cast
  ring

private lemma complex_exp_I_mul_pow_sub_rev_of_le {n m : ℕ} (hm : m ≤ n) (θ : ℝ) :
    Complex.exp ((θ : ℂ) * Complex.I) ^ m *
      Complex.exp (-((θ : ℂ) * Complex.I)) ^ (n - m) =
    Complex.exp (-((((n : ℝ) - 2 * (m : ℝ)) * θ : ℝ) * Complex.I)) := by
  rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add, Nat.cast_sub hm]
  congr 1
  push_cast
  ring

private lemma sum_Icc_reflect {α : Type*} [AddCommMonoid α] (a n : ℕ) (ha : a ≤ n) (f : ℕ → α) :
    ∑ m ∈ Finset.Icc a n, f m = ∑ m ∈ Finset.Iic (n - a), f (n - m) := by
  refine Finset.sum_bij (fun m _ ↦ n - m) ?_ ?_ ?_ ?_
  · intro m hm; simp only [Finset.mem_Icc, Finset.mem_Iic] at hm ⊢; omega
  · intro m₁ hm₁ m₂ hm₂ _; simp only [Finset.mem_Icc] at hm₁ hm₂; omega
  · intro m hm; simp only [Finset.mem_Iic] at hm
    exact ⟨n - m, by simp only [Finset.mem_Icc]; omega, by omega⟩
  · intro m hm; simp only [Finset.mem_Icc] at hm; congr 1; omega

private lemma sum_range_add_one_odd_pair {α : Type*} [AddCommMonoid α] (k : ℕ) (f : ℕ → α) :
    ∑ m ∈ Finset.range (2 * k + 2), f m =
      ∑ m ∈ Finset.Iic k, (f m + f (2 * k + 1 - m)) := by
  have hsplit : Finset.range (2 * k + 2) = Finset.Iic k ∪ Finset.Icc (k + 1) (2 * k + 1) := by
    ext m; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Iic, Finset.mem_Icc]; omega
  have hdisj : Disjoint (Finset.Iic k) (Finset.Icc (k + 1) (2 * k + 1)) := by
    rw [Finset.disjoint_left]; intro m hm1 hm2
    simp only [Finset.mem_Iic, Finset.mem_Icc] at hm1 hm2; omega
  rw [hsplit, Finset.sum_union hdisj, sum_Icc_reflect (k + 1) (2 * k + 1) (by omega),
    show 2 * k + 1 - (k + 1) = k by omega, Finset.sum_add_distrib]

private lemma sum_range_add_one_even_pair {α : Type*} [AddCommMonoid α] (k : ℕ) (f : ℕ → α) :
    ∑ m ∈ Finset.range (2 * k + 3), f m =
      f (k + 1) + ∑ m ∈ Finset.Iic k, (f m + f (2 * k + 2 - m)) := by
  have h1 : Finset.range (2 * k + 3) =
      insert (k + 1) (Finset.Iic k ∪ Finset.Icc (k + 2) (2 * k + 2)) := by
    ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_union,
      Finset.mem_Iic, Finset.mem_Icc]; omega
  have hnotmem : k + 1 ∉ Finset.Iic k ∪ Finset.Icc (k + 2) (2 * k + 2) := by
    simp only [Finset.mem_union, Finset.mem_Iic, Finset.mem_Icc]; omega
  have hdisj : Disjoint (Finset.Iic k) (Finset.Icc (k + 2) (2 * k + 2)) := by
    rw [Finset.disjoint_left]; intro m hm1 hm2
    simp only [Finset.mem_Iic, Finset.mem_Icc] at hm1 hm2; omega
  rw [h1, Finset.sum_insert hnotmem, Finset.sum_union hdisj,
    sum_Icc_reflect (k + 2) (2 * k + 2) (by omega),
    show 2 * k + 2 - (k + 2) = k by omega, Finset.sum_add_distrib]

private lemma sub_pow_eq_sum_choose (z w : ℂ) (n : ℕ) :
    (z - w) ^ n =
      ∑ m ∈ Finset.range (n + 1), (-1 : ℂ) ^ m * (n.choose m : ℂ) * z ^ (n - m) * w ^ m := by
  rw [sub_eq_add_neg, add_comm, add_pow]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [neg_eq_neg_one_mul, mul_pow]
  ring

private lemma add_pow_eq_sum_choose (z w : ℂ) (n : ℕ) :
    (z + w) ^ n =
      ∑ m ∈ Finset.range (n + 1), (n.choose m : ℂ) * z ^ (n - m) * w ^ m := by
  rw [add_comm, add_pow]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  ring

private lemma neg_one_pow_sub {n m : ℕ} (hm : m ≤ n) :
    (-1 : ℂ) ^ (n - m) = (-1 : ℂ) ^ n * (-1 : ℂ) ^ m := by
  have h : (-1 : ℂ) ^ m * (-1 : ℂ) ^ m = 1 := by rw [← pow_add, ← two_mul, pow_mul]; norm_num
  calc (-1 : ℂ) ^ (n - m)
      = (-1 : ℂ) ^ (n - m) * ((-1 : ℂ) ^ m * (-1 : ℂ) ^ m) := by rw [h, mul_one]
    _ = (-1 : ℂ) ^ (n - m + m) * (-1 : ℂ) ^ m := by rw [pow_add]; ring
    _ = (-1 : ℂ) ^ n * (-1 : ℂ) ^ m := by rw [Nat.sub_add_cancel hm]

private lemma neg_one_pow_sub_odd {k m : ℕ} (hm : m ≤ 2 * k + 1) :
    (-1 : ℂ) ^ (2 * k + 1 - m) = -((-1 : ℂ) ^ m) := by
  rw [neg_one_pow_sub hm, pow_succ, pow_mul]; norm_num

private lemma neg_one_pow_sub_even {k m : ℕ} (hm : m ≤ 2 * k + 2) :
    (-1 : ℂ) ^ (2 * k + 2 - m) = (-1 : ℂ) ^ m := by
  rw [neg_one_pow_sub hm, show 2 * k + 2 = 2 * (k + 1) by omega, pow_mul]; norm_num

private lemma choose_exp_pair_cos {n m : ℕ} (hm : m ≤ n) (θ : ℝ) :
    ((n.choose m : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ^ (n - m) *
        Complex.exp (-((θ : ℂ) * Complex.I)) ^ m +
      (n.choose (n - m) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ^ (n - (n - m)) *
        Complex.exp (-((θ : ℂ) * Complex.I)) ^ (n - m)) =
      2 * (n.choose m : ℂ) * (Real.cos (((n : ℕ) - 2 * (m : ℝ)) * θ) : ℂ) := by
  rw [Nat.choose_symm hm, show n - (n - m) = m by omega]
  have hfac : (n.choose m : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ^ (n - m) *
        Complex.exp (-((θ : ℂ) * Complex.I)) ^ m +
      (n.choose m : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ^ m *
        Complex.exp (-((θ : ℂ) * Complex.I)) ^ (n - m) =
      (n.choose m : ℂ) * (Complex.exp ((θ : ℂ) * Complex.I) ^ (n - m) *
          Complex.exp (-((θ : ℂ) * Complex.I)) ^ m +
        Complex.exp ((θ : ℂ) * Complex.I) ^ m *
          Complex.exp (-((θ : ℂ) * Complex.I)) ^ (n - m)) := by ring
  rw [hfac, complex_exp_I_mul_pow_sub_of_le hm θ, complex_exp_I_mul_pow_sub_rev_of_le hm θ,
    complex_exp_I_mul_add_exp_neg_I_mul]
  ring

private lemma choose_exp_pair_sin {n m : ℕ} (hm : m ≤ n) (θ : ℝ) :
    ((n.choose m : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ^ (n - m) *
        Complex.exp (-((θ : ℂ) * Complex.I)) ^ m -
      (n.choose (n - m) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ^ (n - (n - m)) *
        Complex.exp (-((θ : ℂ) * Complex.I)) ^ (n - m)) =
      2 * Complex.I * (n.choose m : ℂ) * (Real.sin (((n : ℕ) - 2 * (m : ℝ)) * θ) : ℂ) := by
  rw [Nat.choose_symm hm, show n - (n - m) = m by omega]
  have hfac : (n.choose m : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ^ (n - m) *
        Complex.exp (-((θ : ℂ) * Complex.I)) ^ m -
      (n.choose m : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ^ m *
        Complex.exp (-((θ : ℂ) * Complex.I)) ^ (n - m) =
      (n.choose m : ℂ) * (Complex.exp ((θ : ℂ) * Complex.I) ^ (n - m) *
          Complex.exp (-((θ : ℂ) * Complex.I)) ^ m -
        Complex.exp ((θ : ℂ) * Complex.I) ^ m *
          Complex.exp (-((θ : ℂ) * Complex.I)) ^ (n - m)) := by ring
  rw [hfac, complex_exp_I_mul_pow_sub_of_le hm θ, complex_exp_I_mul_pow_sub_rev_of_le hm θ,
    complex_exp_I_mul_sub_exp_neg_I_mul]
  ring

private lemma exp_sub_exp_pow_odd (k : ℕ) (θ : ℝ) :
    (Complex.exp ((θ : ℂ) * Complex.I) - Complex.exp (-((θ : ℂ) * Complex.I))) ^ (2 * k + 1) =
      2 * Complex.I * ∑ m ∈ Finset.Iic k,
        (-1 : ℂ) ^ m * ((2 * k + 1).choose m : ℂ) *
          (Real.sin (((2 * k + 1 : ℕ) - 2 * (m : ℝ)) * θ) : ℂ) := by
  rw [sub_pow_eq_sum_choose, sum_range_add_one_odd_pair k, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm_le : m ≤ 2 * k + 1 := by simp only [Finset.mem_Iic] at hm; omega
  rw [neg_one_pow_sub_odd hm_le]
  linear_combination (-1 : ℂ) ^ m * choose_exp_pair_sin hm_le θ

private lemma exp_sub_exp_pow_even (k : ℕ) (θ : ℝ) :
    (Complex.exp ((θ : ℂ) * Complex.I) - Complex.exp (-((θ : ℂ) * Complex.I))) ^ (2 * k + 2) =
      (-1 : ℂ) ^ (k + 1) * ((2 * k + 2).choose (k + 1) : ℂ) +
        2 * ∑ m ∈ Finset.Iic k,
          (-1 : ℂ) ^ m * ((2 * k + 2).choose m : ℂ) *
            (Real.cos (((2 * k + 2 : ℕ) - 2 * (m : ℝ)) * θ) : ℂ) := by
  rw [sub_pow_eq_sum_choose, sum_range_add_one_even_pair k]
  have hmid : Complex.exp ((θ : ℂ) * Complex.I) ^ (2 * k + 2 - (k + 1)) *
      Complex.exp (-((θ : ℂ) * Complex.I)) ^ (k + 1) = 1 := by
    rw [show 2 * k + 2 - (k + 1) = k + 1 by omega, ← mul_pow, ← Complex.exp_add]; simp
  rw [mul_assoc _ (_ ^ _), hmid, mul_one, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm_le : m ≤ 2 * k + 2 := by simp only [Finset.mem_Iic] at hm; omega
  rw [neg_one_pow_sub_even hm_le]
  linear_combination (-1 : ℂ) ^ m * choose_exp_pair_cos hm_le θ

private lemma exp_add_exp_pow_odd (k : ℕ) (θ : ℝ) :
    (Complex.exp ((θ : ℂ) * Complex.I) + Complex.exp (-((θ : ℂ) * Complex.I))) ^ (2 * k + 1) =
      2 * ∑ m ∈ Finset.Iic k,
        ((2 * k + 1).choose m : ℂ) * (Real.cos (((2 * k + 1 : ℕ) - 2 * (m : ℝ)) * θ) : ℂ) := by
  rw [add_pow_eq_sum_choose, sum_range_add_one_odd_pair k, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm_le : m ≤ 2 * k + 1 := by simp only [Finset.mem_Iic] at hm; omega
  simpa [mul_assoc] using choose_exp_pair_cos hm_le θ

private lemma exp_add_exp_pow_even (k : ℕ) (θ : ℝ) :
    (Complex.exp ((θ : ℂ) * Complex.I) + Complex.exp (-((θ : ℂ) * Complex.I))) ^ (2 * k + 2) =
      ((2 * k + 2).choose (k + 1) : ℂ) +
        2 * ∑ m ∈ Finset.Iic k,
          ((2 * k + 2).choose m : ℂ) * (Real.cos (((2 * k + 2 : ℕ) - 2 * (m : ℝ)) * θ) : ℂ) := by
  rw [add_pow_eq_sum_choose, sum_range_add_one_even_pair k]
  have hmid : Complex.exp ((θ : ℂ) * Complex.I) ^ (2 * k + 2 - (k + 1)) *
      Complex.exp (-((θ : ℂ) * Complex.I)) ^ (k + 1) = 1 := by
    rw [show 2 * k + 2 - (k + 1) = k + 1 by omega, ← mul_pow, ← Complex.exp_add]; simp
  rw [mul_assoc _ (_ ^ _), hmid, mul_one, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm_le : m ≤ 2 * k + 2 := by simp only [Finset.mem_Iic] at hm; omega
  simpa [mul_assoc] using choose_exp_pair_cos hm_le θ

/-- Power-reduction identity expressing an odd power `sin θ ^ n` as a linear combination of
`sin ((n - 2 * m) * θ)` for `0 ≤ m ≤ (n - 1) / 2`. -/
theorem sin_pow_eq_sum_odd {n : ℕ} (hn : Odd n) (θ : ℝ) :
    Real.sin θ ^ n =
      (-1 : ℝ) ^ ((n - 1) / 2) / (2 : ℝ) ^ (n - 1) *
        ∑ m ∈ Finset.Iic ((n - 1) / 2),
          (-1 : ℝ) ^ m * (n.choose m : ℝ) * Real.sin (((n : ℝ) - 2 * (m : ℝ)) * θ) := by
  obtain ⟨k, rfl⟩ := hn
  rw [show (2 * k + 1 - 1) / 2 = k by omega, show 2 * k + 1 - 1 = 2 * k by omega]
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_neg,
    Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_sum, Complex.ofReal_natCast]
  have heq : (2 : ℂ) ^ (2 * k + 1) * (-1 : ℂ) ^ k * Complex.I * (Real.sin θ : ℂ) ^ (2 * k + 1) =
      2 * Complex.I * ∑ m ∈ Finset.Iic k,
        (-1 : ℂ) ^ m * ((2 * k + 1).choose m : ℂ) *
          (Real.sin (((2 * k + 1 : ℕ) - 2 * (m : ℝ)) * θ) : ℂ) := by
    rw [← exp_sub_exp_pow_odd k θ, complex_exp_I_mul_sub_exp_neg_I_mul, mul_pow,
      mul_pow, pow_succ Complex.I, pow_mul Complex.I, Complex.I_sq]
    ring
  have h2I_ne : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  have h2k_ne : (2 : ℂ) ^ (2 * k) ≠ 0 := pow_ne_zero _ two_ne_zero
  have hneg1 : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by rw [← pow_add, ← two_mul, pow_mul]; norm_num
  have hcancel : (2 : ℂ) ^ (2 * k) * (-1 : ℂ) ^ k * (Real.sin θ : ℂ) ^ (2 * k + 1) =
      ∑ m ∈ Finset.Iic k,
        (-1 : ℂ) ^ m * ((2 * k + 1).choose m : ℂ) *
          (Real.sin (((2 * k + 1 : ℕ) - 2 * (m : ℝ)) * θ) : ℂ) := by
    apply mul_left_cancel₀ h2I_ne
    calc (2 * Complex.I : ℂ) * ((2 : ℂ) ^ (2 * k) * (-1 : ℂ) ^ k * (Real.sin θ : ℂ) ^ (2 * k + 1))
        = (2 : ℂ) ^ (2 * k + 1) * (-1 : ℂ) ^ k * Complex.I * (Real.sin θ : ℂ) ^ (2 * k + 1) := by
          rw [pow_succ]; ring
      _ = _ := heq
  rw [← hcancel]
  field_simp [h2k_ne]
  linear_combination -(Real.sin θ : ℂ) ^ (2 * k + 1) * hneg1

/-- Power-reduction identity expressing a positive even power `sin θ ^ n` as a constant term plus
a linear combination of `cos ((n - 2 * m) * θ)` for `0 ≤ m ≤ (n - 2) / 2`. -/
theorem sin_pow_eq_sum_even {n : ℕ} (hn₀ : 0 < n) (hn : Even n) (θ : ℝ) :
    Real.sin θ ^ n =
      (n.choose (n / 2) : ℝ) / (2 : ℝ) ^ n +
        (-1 : ℝ) ^ (n / 2) / (2 : ℝ) ^ (n - 1) *
          ∑ m ∈ Finset.Iic ((n - 2) / 2),
            (-1 : ℝ) ^ m * (n.choose m : ℝ) * Real.cos (((n : ℝ) - 2 * (m : ℝ)) * θ) := by
  obtain ⟨r, rfl⟩ := hn
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  rw [show k + 1 + (k + 1) = 2 * k + 2 by omega, show (2 * k + 2) / 2 = k + 1 by omega,
    show (2 * k + 2 - 2) / 2 = k by omega, show 2 * k + 2 - 1 = 2 * k + 1 by omega]
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_pow, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_sum,
    Complex.ofReal_natCast]
  set S : ℂ := ∑ m ∈ Finset.Iic k,
    (-1 : ℂ) ^ m * ((2 * k + 2).choose m : ℂ) *
      (Real.cos (((2 * k + 2 : ℕ) - 2 * (m : ℝ)) * θ) : ℂ)
  have heq : 2 * (2 : ℂ) ^ (2 * k + 1) * (-1 : ℂ) ^ (k + 1) * (Real.sin θ : ℂ) ^ (2 * k + 2) =
      (-1 : ℂ) ^ (k + 1) * ((2 * k + 2).choose (k + 1) : ℂ) + 2 * S := by
    rw [← exp_sub_exp_pow_even k θ, complex_exp_I_mul_sub_exp_neg_I_mul, mul_pow, mul_pow,
      show 2 * k + 2 = 2 * (k + 1) by omega, pow_mul Complex.I, Complex.I_sq,
      show (2 : ℂ) ^ (2 * (k + 1)) = 2 * (2 : ℂ) ^ (2 * k + 1) by
        rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, pow_succ]; ring]
  have h2k1_ne : (2 : ℂ) ^ (2 * k + 1) ≠ 0 := pow_ne_zero _ two_ne_zero
  have hneg1 : (-1 : ℂ) ^ (k + 1) * (-1 : ℂ) ^ (k + 1) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  rw [show (2 : ℂ) ^ (2 * k + 2) = 2 * (2 : ℂ) ^ (2 * k + 1) by rw [pow_succ]; ring]
  calc (Real.sin θ : ℂ) ^ (2 * k + 2)
      = ((-1 : ℂ) ^ (k + 1) / (2 * (2 : ℂ) ^ (2 * k + 1))) *
          (2 * (2 : ℂ) ^ (2 * k + 1) * (-1 : ℂ) ^ (k + 1) * (Real.sin θ : ℂ) ^ (2 * k + 2)) := by
        field_simp [h2k1_ne]; linear_combination -(Real.sin θ : ℂ) ^ (2 * k + 2) * hneg1
    _ = ((-1 : ℂ) ^ (k + 1) / (2 * (2 : ℂ) ^ (2 * k + 1))) *
          ((-1 : ℂ) ^ (k + 1) * ((2 * k + 2).choose (k + 1) : ℂ) + 2 * S) := by rw [heq]
    _ = ((2 * k + 2).choose (k + 1) : ℂ) / (2 * (2 : ℂ) ^ (2 * k + 1)) +
          (-1 : ℂ) ^ (k + 1) / (2 : ℂ) ^ (2 * k + 1) * S := by
        field_simp [h2k1_ne]; linear_combination ((2 * k + 2).choose (k + 1) : ℂ) * hneg1

/-- Power-reduction identity expressing an odd power `cos θ ^ n` as a linear combination of
`cos ((n - 2 * m) * θ)` for `0 ≤ m ≤ (n - 1) / 2`. -/
theorem cos_pow_eq_sum_odd {n : ℕ} (hn : Odd n) (θ : ℝ) :
    Real.cos θ ^ n =
      1 / (2 : ℝ) ^ (n - 1) *
        ∑ m ∈ Finset.Iic ((n - 1) / 2),
          (n.choose m : ℝ) * Real.cos (((n : ℝ) - 2 * (m : ℝ)) * θ) := by
  obtain ⟨k, rfl⟩ := hn
  rw [show (2 * k + 1 - 1) / 2 = k by omega, show 2 * k + 1 - 1 = 2 * k by omega]
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_ofNat, Complex.ofReal_sum, Complex.ofReal_natCast]
  have heq : 2 * (2 : ℂ) ^ (2 * k) * (Real.cos θ : ℂ) ^ (2 * k + 1) =
      2 * ∑ m ∈ Finset.Iic k,
        ((2 * k + 1).choose m : ℂ) * (Real.cos (((2 * k + 1 : ℕ) - 2 * (m : ℝ)) * θ) : ℂ) := by
    rw [← exp_add_exp_pow_odd k θ, complex_exp_I_mul_add_exp_neg_I_mul, mul_pow, pow_succ]
    ring
  have h2k_ne : (2 : ℂ) ^ (2 * k) ≠ 0 := pow_ne_zero _ two_ne_zero
  have hcancel : (2 : ℂ) ^ (2 * k) * (Real.cos θ : ℂ) ^ (2 * k + 1) =
      ∑ m ∈ Finset.Iic k,
        ((2 * k + 1).choose m : ℂ) * (Real.cos (((2 * k + 1 : ℕ) - 2 * (m : ℝ)) * θ) : ℂ) := by
    apply mul_left_cancel₀ (two_ne_zero (α := ℂ))
    simpa [mul_assoc] using heq
  rw [← hcancel]
  field_simp [h2k_ne]

/-- Power-reduction identity expressing a positive even power `cos θ ^ n` as a constant term plus
a linear combination of `cos ((n - 2 * m) * θ)` for `0 ≤ m ≤ (n - 2) / 2`. -/
theorem cos_pow_eq_sum_even {n : ℕ} (hn₀ : 0 < n) (hn : Even n) (θ : ℝ) :
    Real.cos θ ^ n =
      (n.choose (n / 2) : ℝ) / (2 : ℝ) ^ n +
        1 / (2 : ℝ) ^ (n - 1) *
          ∑ m ∈ Finset.Iic ((n - 2) / 2),
            (n.choose m : ℝ) * Real.cos (((n : ℝ) - 2 * (m : ℝ)) * θ) := by
  obtain ⟨r, rfl⟩ := hn
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  rw [show k + 1 + (k + 1) = 2 * k + 2 by omega, show (2 * k + 2) / 2 = k + 1 by omega,
    show (2 * k + 2 - 2) / 2 = k by omega, show 2 * k + 2 - 1 = 2 * k + 1 by omega]
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_pow, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_sum, Complex.ofReal_natCast]
  set S : ℂ := ∑ m ∈ Finset.Iic k,
    ((2 * k + 2).choose m : ℂ) * (Real.cos (((2 * k + 2 : ℕ) - 2 * (m : ℝ)) * θ) : ℂ)
  have heq : 2 * (2 : ℂ) ^ (2 * k + 1) * (Real.cos θ : ℂ) ^ (2 * k + 2) =
      ((2 * k + 2).choose (k + 1) : ℂ) + 2 * S := by
    rw [← exp_add_exp_pow_even k θ, complex_exp_I_mul_add_exp_neg_I_mul, mul_pow, pow_succ]
    ring
  have h2k1_ne : (2 : ℂ) ^ (2 * k + 1) ≠ 0 := pow_ne_zero _ two_ne_zero
  rw [show (2 : ℂ) ^ (2 * k + 2) = 2 * (2 : ℂ) ^ (2 * k + 1) by rw [pow_succ]; ring]
  calc (Real.cos θ : ℂ) ^ (2 * k + 2)
      = (2 * (2 : ℂ) ^ (2 * k + 1) * (Real.cos θ : ℂ) ^ (2 * k + 2)) /
          (2 * (2 : ℂ) ^ (2 * k + 1)) := by field_simp [h2k1_ne]
    _ = (((2 * k + 2).choose (k + 1) : ℂ) + 2 * S) / (2 * (2 : ℂ) ^ (2 * k + 1)) := by rw [heq]
    _ = ((2 * k + 2).choose (k + 1) : ℂ) / (2 * (2 : ℂ) ^ (2 * k + 1)) +
          1 / (2 : ℂ) ^ (2 * k + 1) * S := by field_simp [h2k1_ne]

/-! ### Harmonic expansions of `sinPowDiff` and `cosPowDiff` -/

private lemma sin_sub_sin_eq_sinHarmDiff {n m : ℕ} (hm : 2 * m ≤ n) (k : ℕ) (x : ℝ) :
    Real.sin (((n : ℝ) - 2 * (m : ℝ)) * ((k : ℝ) * x)) -
        Real.sin (((n : ℝ) - 2 * (m : ℝ)) * x) =
      sinHarmDiff (n - 2 * m) k x := by
  rw [sinHarmDiff_def, Nat.cast_sub hm]
  push_cast
  ring_nf

private lemma cos_sub_cos_eq_cosHarmDiff {n m : ℕ} (hm : 2 * m ≤ n) (k : ℕ) (x : ℝ) :
    Real.cos (((n : ℝ) - 2 * (m : ℝ)) * ((k : ℝ) * x)) -
        Real.cos (((n : ℝ) - 2 * (m : ℝ)) * x) =
      cosHarmDiff (n - 2 * m) k x := by
  rw [cosHarmDiff_def, Nat.cast_sub hm]
  push_cast
  ring_nf

/-- Harmonic expansion of `sinPowDiff n k x` when `n` is odd. -/
theorem sinPowDiff_eq_sum_odd {n : ℕ} (hn : Odd n) (k : ℕ) (x : ℝ) :
    sinPowDiff n k x =
      (-1 : ℝ) ^ ((n - 1) / 2) / (2 : ℝ) ^ (n - 1) *
        ∑ m ∈ Finset.Iic ((n - 1) / 2),
          (-1 : ℝ) ^ m * (n.choose m : ℝ) * sinHarmDiff (n - 2 * m) k x := by
  rw [sinPowDiff_def, sin_pow_eq_sum_odd hn ((k : ℝ) * x), sin_pow_eq_sum_odd hn x,
    ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  obtain ⟨r, hr⟩ := hn
  rw [← mul_sub, sin_sub_sin_eq_sinHarmDiff (by simp only [Finset.mem_Iic] at hm; omega)]

/-- Harmonic expansion of `sinPowDiff n k x` when `n > 0` is even (constant terms cancel). -/
theorem sinPowDiff_eq_sum_even {n : ℕ} (hn₀ : 0 < n) (hn : Even n) (k : ℕ) (x : ℝ) :
    sinPowDiff n k x =
      (-1 : ℝ) ^ (n / 2) / (2 : ℝ) ^ (n - 1) *
        ∑ m ∈ Finset.Iic ((n - 2) / 2),
          (-1 : ℝ) ^ m * (n.choose m : ℝ) * cosHarmDiff (n - 2 * m) k x := by
  rw [sinPowDiff_def, sin_pow_eq_sum_even hn₀ hn ((k : ℝ) * x), sin_pow_eq_sum_even hn₀ hn x,
    add_sub_add_left_eq_sub, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  obtain ⟨r, hr⟩ := hn
  rw [← mul_sub, cos_sub_cos_eq_cosHarmDiff (by simp only [Finset.mem_Iic] at hm; omega)]

/-- Harmonic expansion of `cosPowDiff n k x` when `n` is odd. -/
theorem cosPowDiff_eq_sum_odd {n : ℕ} (hn : Odd n) (k : ℕ) (x : ℝ) :
    cosPowDiff n k x =
      1 / (2 : ℝ) ^ (n - 1) *
        ∑ m ∈ Finset.Iic ((n - 1) / 2),
          (n.choose m : ℝ) * cosHarmDiff (n - 2 * m) k x := by
  rw [cosPowDiff_def, cos_pow_eq_sum_odd hn ((k : ℝ) * x), cos_pow_eq_sum_odd hn x,
    ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  obtain ⟨r, hr⟩ := hn
  rw [← mul_sub, cos_sub_cos_eq_cosHarmDiff (by simp only [Finset.mem_Iic] at hm; omega)]

/-- Harmonic expansion of `cosPowDiff n k x` when `n > 0` is even (constant terms cancel). -/
theorem cosPowDiff_eq_sum_even {n : ℕ} (hn₀ : 0 < n) (hn : Even n) (k : ℕ) (x : ℝ) :
    cosPowDiff n k x =
      1 / (2 : ℝ) ^ (n - 1) *
        ∑ m ∈ Finset.Iic ((n - 2) / 2),
          (n.choose m : ℝ) * cosHarmDiff (n - 2 * m) k x := by
  rw [cosPowDiff_def, cos_pow_eq_sum_even hn₀ hn ((k : ℝ) * x), cos_pow_eq_sum_even hn₀ hn x,
    add_sub_add_left_eq_sub, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  obtain ⟨r, hr⟩ := hn
  rw [← mul_sub, cos_sub_cos_eq_cosHarmDiff (by simp only [Finset.mem_Iic] at hm; omega)]

/-! ### Closed-form trigonometric sum formulas on `[0, 1 / 2]` -/

/-- Closed-form finite trigonometric sum for $I_{n,\rho}$ when $n$ is odd and $\rho \in [0, 1/2]$.
-/
noncomputable def sinAreaFormulaOdd (n : ℕ) (ρ : ℝ) : ℝ :=
  (-1 : ℝ) ^ ((n - 1) / 2) / ((2 : ℝ) ^ ((n : ℤ) - 3) * Real.pi) *
      ∑ m ∈ Finset.Iic ((n - 1) / 2),
        (-1 : ℝ) ^ m * (n.choose m : ℝ) *
          (Real.sin (((n : ℝ) - 2 * (m : ℝ)) * ρ * Real.pi) /
            ((n : ℝ) - 2 * (m : ℝ)) ^ 2) +
    (-1 : ℝ) ^ ((n + 1) / 2) * (ρ / (2 : ℝ) ^ ((n : ℤ) - 2)) *
      ∑ m ∈ Finset.Iic ((n - 1) / 2),
        (-1 : ℝ) ^ m * (n.choose m : ℝ) *
          (Real.cos (((n : ℝ) - 2 * (m : ℝ)) * ρ * Real.pi) /
            ((n : ℝ) - 2 * (m : ℝ)))

/-- Closed-form finite trigonometric sum for $J_{n,\rho}$ when $n$ is odd and $\rho \in [0, 1/2]$.
-/
noncomputable def cosAreaFormulaOdd (n : ℕ) (ρ : ℝ) : ℝ :=
  1 / ((2 : ℝ) ^ ((n : ℤ) - 3) * Real.pi) *
      ∑ m ∈ Finset.Iic ((n - 1) / 2),
        (n.choose m : ℝ) *
          ((1 - Real.cos (((n : ℝ) - 2 * (m : ℝ)) * ρ * Real.pi)) /
            ((n : ℝ) - 2 * (m : ℝ)) ^ 2) -
    (2 * ρ - 1) / (2 : ℝ) ^ ((n : ℤ) - 1) *
      ∑ m ∈ Finset.Iic ((n - 1) / 2),
        (n.choose m : ℝ) *
          (Real.sin (((n : ℝ) - 2 * (m : ℝ)) * ρ * Real.pi) /
            ((n : ℝ) - 2 * (m : ℝ)))

/-- Closed-form finite trigonometric sum for $I_{n,\rho}$ when $n > 0$ is even and
$\rho \in [0, 1/2]$. -/
noncomputable def sinAreaFormulaEven (n : ℕ) (ρ : ℝ) : ℝ :=
  (-1 : ℝ) ^ ((n - 2) / 2) / ((2 : ℝ) ^ ((n : ℤ) - 4) * Real.pi) *
      ∑ m ∈ Finset.Iic ((n - 2) / 2),
        (-1 : ℝ) ^ m * (n.choose m : ℝ) *
          ((1 - Real.cos (((n : ℝ) - 2 * (m : ℝ)) * ρ * Real.pi)) /
            ((n : ℝ) - 2 * (m : ℝ)) ^ 2) +
    (-1 : ℝ) ^ (n / 2) * ((4 * ρ - 1) / (2 : ℝ) ^ ((n : ℤ) - 1)) *
      ∑ m ∈ Finset.Iic ((n - 2) / 2),
        (-1 : ℝ) ^ m * (n.choose m : ℝ) *
          (Real.sin (((n : ℝ) - 2 * (m : ℝ)) * ρ * Real.pi) /
            ((n : ℝ) - 2 * (m : ℝ)))

/-- Closed-form finite trigonometric sum for $J_{n,\rho}$ when $n > 0$ is even and
$\rho \in [0, 1/2]$. -/
noncomputable def cosAreaFormulaEven (n : ℕ) (ρ : ℝ) : ℝ :=
  1 / ((2 : ℝ) ^ ((n : ℤ) - 4) * Real.pi) *
      ∑ m ∈ Finset.Iic ((n - 2) / 2),
        (n.choose m : ℝ) *
          ((1 - Real.cos (((n : ℝ) - 2 * (m : ℝ)) * ρ * Real.pi)) /
            ((n : ℝ) - 2 * (m : ℝ)) ^ 2) -
    (4 * ρ - 1) / (2 : ℝ) ^ ((n : ℤ) - 1) *
      ∑ m ∈ Finset.Iic ((n - 2) / 2),
        (n.choose m : ℝ) *
          (Real.sin (((n : ℝ) - 2 * (m : ℝ)) * ρ * Real.pi) /
            ((n : ℝ) - 2 * (m : ℝ)))

lemma sinAreaFormulaOdd_def (n : ℕ) (ρ : ℝ) :
    sinAreaFormulaOdd n ρ =
      (-1 : ℝ) ^ ((n - 1) / 2) / ((2 : ℝ) ^ ((n : ℤ) - 3) * Real.pi) *
          ∑ m ∈ Finset.Iic ((n - 1) / 2),
            (-1 : ℝ) ^ m * (n.choose m : ℝ) *
              (Real.sin (((n : ℝ) - 2 * (m : ℝ)) * ρ * Real.pi) /
                ((n : ℝ) - 2 * (m : ℝ)) ^ 2) +
        (-1 : ℝ) ^ ((n + 1) / 2) * (ρ / (2 : ℝ) ^ ((n : ℤ) - 2)) *
          ∑ m ∈ Finset.Iic ((n - 1) / 2),
            (-1 : ℝ) ^ m * (n.choose m : ℝ) *
              (Real.cos (((n : ℝ) - 2 * (m : ℝ)) * ρ * Real.pi) /
                ((n : ℝ) - 2 * (m : ℝ))) := by
  rfl

lemma cosAreaFormulaOdd_def (n : ℕ) (ρ : ℝ) :
    cosAreaFormulaOdd n ρ =
      1 / ((2 : ℝ) ^ ((n : ℤ) - 3) * Real.pi) *
          ∑ m ∈ Finset.Iic ((n - 1) / 2),
            (n.choose m : ℝ) *
              ((1 - Real.cos (((n : ℝ) - 2 * (m : ℝ)) * ρ * Real.pi)) /
                ((n : ℝ) - 2 * (m : ℝ)) ^ 2) -
        (2 * ρ - 1) / (2 : ℝ) ^ ((n : ℤ) - 1) *
          ∑ m ∈ Finset.Iic ((n - 1) / 2),
            (n.choose m : ℝ) *
              (Real.sin (((n : ℝ) - 2 * (m : ℝ)) * ρ * Real.pi) /
                ((n : ℝ) - 2 * (m : ℝ))) := by
  rfl

lemma sinAreaFormulaEven_def (n : ℕ) (ρ : ℝ) :
    sinAreaFormulaEven n ρ =
      (-1 : ℝ) ^ ((n - 2) / 2) / ((2 : ℝ) ^ ((n : ℤ) - 4) * Real.pi) *
          ∑ m ∈ Finset.Iic ((n - 2) / 2),
            (-1 : ℝ) ^ m * (n.choose m : ℝ) *
              ((1 - Real.cos (((n : ℝ) - 2 * (m : ℝ)) * ρ * Real.pi)) /
                ((n : ℝ) - 2 * (m : ℝ)) ^ 2) +
        (-1 : ℝ) ^ (n / 2) * ((4 * ρ - 1) / (2 : ℝ) ^ ((n : ℤ) - 1)) *
          ∑ m ∈ Finset.Iic ((n - 2) / 2),
            (-1 : ℝ) ^ m * (n.choose m : ℝ) *
              (Real.sin (((n : ℝ) - 2 * (m : ℝ)) * ρ * Real.pi) /
                ((n : ℝ) - 2 * (m : ℝ))) := by
  rfl

lemma cosAreaFormulaEven_def (n : ℕ) (ρ : ℝ) :
    cosAreaFormulaEven n ρ =
      1 / ((2 : ℝ) ^ ((n : ℤ) - 4) * Real.pi) *
          ∑ m ∈ Finset.Iic ((n - 2) / 2),
            (n.choose m : ℝ) *
              ((1 - Real.cos (((n : ℝ) - 2 * (m : ℝ)) * ρ * Real.pi)) /
                ((n : ℝ) - 2 * (m : ℝ)) ^ 2) -
        (4 * ρ - 1) / (2 : ℝ) ^ ((n : ℤ) - 1) *
          ∑ m ∈ Finset.Iic ((n - 2) / 2),
            (n.choose m : ℝ) *
              (Real.sin (((n : ℝ) - 2 * (m : ℝ)) * ρ * Real.pi) /
                ((n : ℝ) - 2 * (m : ℝ))) := by
  rfl

@[simp, grind =]
lemma sinAreaFormulaOdd_zero_right (n : ℕ) : sinAreaFormulaOdd n 0 = 0 := by
  simp [sinAreaFormulaOdd]

@[simp, grind =]
lemma cosAreaFormulaOdd_zero_right (n : ℕ) : cosAreaFormulaOdd n 0 = 0 := by
  simp [cosAreaFormulaOdd]

@[simp, grind =]
lemma sinAreaFormulaEven_zero_right (n : ℕ) : sinAreaFormulaEven n 0 = 0 := by
  simp [sinAreaFormulaEven]

@[simp, grind =]
lemma cosAreaFormulaEven_zero_right (n : ℕ) : cosAreaFormulaEven n 0 = 0 := by
  simp [cosAreaFormulaEven]

/-- Continuity of `ρ ↦ sinAreaFormulaOdd n ρ`. -/
lemma continuous_sinAreaFormulaOdd (n : ℕ) : Continuous (sinAreaFormulaOdd n) := by
  unfold sinAreaFormulaOdd
  fun_prop

/-- Continuity of `ρ ↦ cosAreaFormulaOdd n ρ`. -/
lemma continuous_cosAreaFormulaOdd (n : ℕ) : Continuous (cosAreaFormulaOdd n) := by
  unfold cosAreaFormulaOdd
  fun_prop

/-- Continuity of `ρ ↦ sinAreaFormulaEven n ρ`. -/
lemma continuous_sinAreaFormulaEven (n : ℕ) : Continuous (sinAreaFormulaEven n) := by
  unfold sinAreaFormulaEven
  fun_prop

/-- Continuity of `ρ ↦ cosAreaFormulaEven n ρ`. -/
lemma continuous_cosAreaFormulaEven (n : ℕ) : Continuous (cosAreaFormulaEven n) := by
  unfold cosAreaFormulaEven
  fun_prop

end Papers.arxiv_2607_24489

end
