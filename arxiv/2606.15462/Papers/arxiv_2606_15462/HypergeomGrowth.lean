module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Shvets, "A full $p^{4r}$
   supercongruence tower for a level-three symmetric-cube hypergeometric sequence",
   arXiv:2606.15462, https://arxiv.org/abs/2606.15462. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_15462.Defs

/-!
# Hypergeometric Recurrences, Initial Coefficients, and Growth Bounds

This module establishes the two-term recurrence for the scaled `₂F₁(1/3, 1/3; 1; ±27 z)`
coefficients, computes the initial symmetric-cube coefficients `A_0, …, A_5`, proves the
polynomial-exponential growth bound `|B_k| ≤ (k + 1)^2 27^k`, and deduces absolute summability of
`∑_{n ≥ 0} B_n t(τ)^n` whenever `‖27 t(τ)‖ < 1`.

## Main results

* `Papers.«arxiv-2606.15462».hypergeomCubeCoeff_zero` through `hypergeomCubeCoeff_five`: exact
  values `A_0 = 1`, `A_1 = 9`, `A_2 = 135`, `A_3 = 2439`, `A_4 = 48519`, `A_5 = 1023759`.
* `Papers.«arxiv-2606.15462».abs_altHypergeomCubeCoeff_le`: growth bound
  `|B_k| ≤ (k + 1)^2 27^k`.
* `Papers.«arxiv-2606.15462».prop_modparam_summable`: absolute summability of
  `∑_{n ≥ 0} B_n t(τ)^n` for `‖27 t(τ)‖ < 1`.

## Source correspondence

* Section 1 and Section 2, Proposition 2.1 (`prop:modparam`)
  (`a395287_full_p4r_tower_arxiv_v1_3.tex`, `arXiv:2606.15462`).
-/

public section

open Complex UpperHalfPlane PowerSeries Filter
open scoped Topology

namespace Papers.arxiv_2606_15462

private noncomputable def hypUnitCoeff (n : ℕ) : ℚ :=
  ordinaryHypergeometricCoefficient (1 / 3 : ℚ) (1 / 3 : ℚ) 1 n

private noncomputable def hypScaledCoeff (n : ℕ) : ℚ :=
  hypUnitCoeff n * (27 : ℚ) ^ n

/-- Alternating scaled hypergeometric coefficient `(-27)^n (1/3)_n^2 / (n!)^2`. -/
noncomputable def hypAltScaledCoeff (n : ℕ) : ℚ :=
  hypUnitCoeff n * (-27 : ℚ) ^ n

/-- Unfolded definition of `hypAltScaledCoeff`. -/
theorem hypAltScaledCoeff_def (n : ℕ) :
    hypAltScaledCoeff n =
      ordinaryHypergeometricCoefficient (1 / 3 : ℚ) (1 / 3 : ℚ) 1 n * (-27 : ℚ) ^ n := by
  rw [hypAltScaledCoeff, hypUnitCoeff]

private theorem hypUnitCoeff_zero : hypUnitCoeff 0 = 1 := by
  simp [hypUnitCoeff, ordinaryHypergeometricCoefficient]

private theorem hypUnitCoeff_succ (n : ℕ) :
    ((n + 1 : ℚ) ^ 2) * hypUnitCoeff (n + 1) = (n + 1 / 3 : ℚ) ^ 2 * hypUnitCoeff n := by
  simp only [hypUnitCoeff, ordinaryHypergeometricCoefficient, ascPochhammer_succ_right,
    Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_natCast,
    ascPochhammer_eval_one, Nat.factorial_succ]
  have hn1 : (n + 1 : ℚ) ≠ 0 := by positivity
  have hfac : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  push_cast; field_simp [hn1, hfac]; ring

private theorem hypUnitCoeff_nonneg (n : ℕ) : 0 ≤ hypUnitCoeff n := by
  induction n with
  | zero => rw [hypUnitCoeff_zero]; norm_num
  | succ n ih =>
    have h := hypUnitCoeff_succ n
    have hpos : (0 : ℚ) < (n + 1 : ℚ) ^ 2 := by positivity
    nlinarith [sq_nonneg (n + 1 / 3 : ℚ)]

private theorem hypUnitCoeff_le_one (n : ℕ) : hypUnitCoeff n ≤ 1 := by
  induction n with
  | zero => rw [hypUnitCoeff_zero]
  | succ n ih =>
    have h := hypUnitCoeff_succ n
    have hnn := hypUnitCoeff_nonneg n
    have hn : (0 : ℚ) ≤ (n : ℚ) := Nat.cast_nonneg n
    have hsq : (n + 1 / 3 : ℚ) ^ 2 ≤ (n + 1 : ℚ) ^ 2 := by nlinarith
    have hpos : (0 : ℚ) < (n + 1 : ℚ) ^ 2 := by positivity
    nlinarith

private theorem hypScaledCoeff_zero : hypScaledCoeff 0 = 1 := by
  simp [hypScaledCoeff, hypUnitCoeff_zero]

private theorem hypScaledCoeff_succ (n : ℕ) :
    ((n + 1 : ℚ) ^ 2) * hypScaledCoeff (n + 1) =
      3 * (3 * (n : ℚ) + 1) ^ 2 * hypScaledCoeff n := by
  have h := hypUnitCoeff_succ n
  simp only [hypScaledCoeff, pow_succ (27 : ℚ)]
  calc
    ((n + 1 : ℚ) ^ 2) * (hypUnitCoeff (n + 1) * ((27 : ℚ) ^ n * 27))
      = (((n + 1 : ℚ) ^ 2) * hypUnitCoeff (n + 1)) * (27 : ℚ) ^ n * 27 := by ring
    _ = ((n + 1 / 3 : ℚ) ^ 2 * hypUnitCoeff n) * (27 : ℚ) ^ n * 27 := by rw [h]
    _ = 3 * (3 * (n : ℚ) + 1) ^ 2 * (hypUnitCoeff n * (27 : ℚ) ^ n) := by ring

/-- Zeroth alternating scaled hypergeometric coefficient `hypAltScaledCoeff 0 = 1`. -/
theorem hypAltScaledCoeff_zero : hypAltScaledCoeff 0 = 1 := by
  simp [hypAltScaledCoeff, hypUnitCoeff_zero]

/-- Two-term recurrence for `hypAltScaledCoeff`. -/
theorem hypAltScaledCoeff_succ (n : ℕ) :
    ((n + 1 : ℚ) ^ 2) * hypAltScaledCoeff (n + 1) =
      -3 * (3 * (n : ℚ) + 1) ^ 2 * hypAltScaledCoeff n := by
  have h := hypUnitCoeff_succ n
  simp only [hypAltScaledCoeff, pow_succ (-27 : ℚ)]
  calc
    ((n + 1 : ℚ) ^ 2) * (hypUnitCoeff (n + 1) * ((-27 : ℚ) ^ n * (-27)))
      = (((n + 1 : ℚ) ^ 2) * hypUnitCoeff (n + 1)) * (-27 : ℚ) ^ n * (-27) := by ring
    _ = ((n + 1 / 3 : ℚ) ^ 2 * hypUnitCoeff n) * (-27 : ℚ) ^ n * (-27) := by rw [h]
    _ = -3 * (3 * (n : ℚ) + 1) ^ 2 * (hypUnitCoeff n * (-27 : ℚ) ^ n) := by ring

private theorem hypScaledCoeff_one : hypScaledCoeff 1 = 3 := by
  have h := hypScaledCoeff_succ 0; rw [hypScaledCoeff_zero] at h; norm_num at h; linarith

private theorem hypScaledCoeff_two : hypScaledCoeff 2 = 36 := by
  have h := hypScaledCoeff_succ 1; rw [hypScaledCoeff_one] at h; norm_num at h; linarith

private theorem hypScaledCoeff_three : hypScaledCoeff 3 = 588 := by
  have h := hypScaledCoeff_succ 2; rw [hypScaledCoeff_two] at h; norm_num at h; linarith

private theorem hypScaledCoeff_four : hypScaledCoeff 4 = 11025 := by
  have h := hypScaledCoeff_succ 3; rw [hypScaledCoeff_three] at h; norm_num at h; linarith

private theorem hypScaledCoeff_five : hypScaledCoeff 5 = 223587 := by
  have h := hypScaledCoeff_succ 4; rw [hypScaledCoeff_four] at h; norm_num at h; linarith

private theorem hypergeomCubeCoeff_eq_sum (k : ℕ) :
    hypergeomCubeCoeff k =
      ∑ i ∈ Finset.range (k + 1),
        (∑ j ∈ Finset.range (i + 1), hypScaledCoeff j * hypScaledCoeff (i - j)) *
          hypScaledCoeff (k - i) := by
  let f : PowerSeries ℚ := PowerSeries.mk hypScaledCoeff
  have hf : hypergeomCubeSeries = (f * f) * f := by
    rw [hypergeomCubeSeries_def]; change f ^ (3 : ℕ) = (f * f) * f; ring
  rw [hypergeomCubeCoeff_def, hf, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ (f * f).coeff i * f.coeff j)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦ f.coeff a * f.coeff b)]
  simp [f]

/-- `A_0 = 1`. -/
theorem hypergeomCubeCoeff_zero : hypergeomCubeCoeff 0 = 1 := by
  rw [hypergeomCubeCoeff_eq_sum]; simp [hypScaledCoeff_zero]

/-- `A_1 = 9`. -/
theorem hypergeomCubeCoeff_one : hypergeomCubeCoeff 1 = 9 := by
  rw [hypergeomCubeCoeff_eq_sum]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, Nat.sub_zero,
    Nat.sub_self, hypScaledCoeff_zero, hypScaledCoeff_one]; norm_num

/-- `A_2 = 135`. -/
theorem hypergeomCubeCoeff_two : hypergeomCubeCoeff 2 = 135 := by
  rw [hypergeomCubeCoeff_eq_sum]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, Nat.sub_zero,
    Nat.sub_self, Nat.reduceSub, hypScaledCoeff_zero, hypScaledCoeff_one, hypScaledCoeff_two]
  norm_num

/-- `A_3 = 2439`. -/
theorem hypergeomCubeCoeff_three : hypergeomCubeCoeff 3 = 2439 := by
  rw [hypergeomCubeCoeff_eq_sum]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, Nat.sub_zero,
    Nat.sub_self, Nat.reduceSub, hypScaledCoeff_zero, hypScaledCoeff_one, hypScaledCoeff_two,
    hypScaledCoeff_three]; norm_num

/-- `A_4 = 48519`. -/
theorem hypergeomCubeCoeff_four : hypergeomCubeCoeff 4 = 48519 := by
  rw [hypergeomCubeCoeff_eq_sum]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, Nat.sub_zero,
    Nat.sub_self, Nat.reduceSub, hypScaledCoeff_zero, hypScaledCoeff_one, hypScaledCoeff_two,
    hypScaledCoeff_three, hypScaledCoeff_four]; norm_num

/-- `A_5 = 1023759`. -/
theorem hypergeomCubeCoeff_five : hypergeomCubeCoeff 5 = 1023759 := by
  rw [hypergeomCubeCoeff_eq_sum]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, Nat.sub_zero,
    Nat.sub_self, Nat.reduceSub, hypScaledCoeff_zero, hypScaledCoeff_one, hypScaledCoeff_two,
    hypScaledCoeff_three, hypScaledCoeff_four, hypScaledCoeff_five]; norm_num

/-- Polynomial-exponential growth bound `|B_k| ≤ (k + 1)^2 27^k`. -/
theorem abs_altHypergeomCubeCoeff_le (k : ℕ) :
    |altHypergeomCubeCoeff k| ≤ ((k + 1 : ℚ) ^ 2) * (27 : ℚ) ^ k := by
  have h1 : |altHypergeomCubeCoeff k| = |hypergeomCubeCoeff k| := by
    rw [altHypergeomCubeCoeff_def, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  rw [h1, hypergeomCubeCoeff_eq_sum]
  have hnn : ∀ n : ℕ, 0 ≤ hypScaledCoeff n ∧ hypScaledCoeff n ≤ (27 : ℚ) ^ n := fun n ↦
    ⟨mul_nonneg (hypUnitCoeff_nonneg n) (by positivity), by
      simpa [hypScaledCoeff] using mul_le_mul_of_nonneg_right (hypUnitCoeff_le_one n)
        (by positivity : (0 : ℚ) ≤ (27 : ℚ) ^ n)⟩
  rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ mul_nonneg
    (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (hnn _).1 (hnn _).1) (hnn _).1)]
  calc
    ∑ i ∈ Finset.range (k + 1),
        (∑ j ∈ Finset.range (i + 1), hypScaledCoeff j * hypScaledCoeff (i - j)) *
          hypScaledCoeff (k - i)
      ≤ ∑ i ∈ Finset.range (k + 1), ((i + 1 : ℚ) * (27 : ℚ) ^ k) := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hinner : ∑ j ∈ Finset.range (i + 1), hypScaledCoeff j * hypScaledCoeff (i - j) ≤
            (i + 1 : ℚ) * (27 : ℚ) ^ i := by
          calc
            ∑ j ∈ Finset.range (i + 1), hypScaledCoeff j * hypScaledCoeff (i - j)
              ≤ ∑ _j ∈ Finset.range (i + 1), (27 : ℚ) ^ i := by
                refine Finset.sum_le_sum fun j hj ↦ ?_
                have hji : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
                calc hypScaledCoeff j * hypScaledCoeff (i - j)
                      ≤ (27 : ℚ) ^ j * (27 : ℚ) ^ (i - j) :=
                        mul_le_mul (hnn j).2 (hnn (i - j)).2 (hnn _).1 (by positivity)
                  _ = (27 : ℚ) ^ (j + (i - j)) := (pow_add 27 j (i - j)).symm
                  _ = (27 : ℚ) ^ i := by rw [Nat.add_sub_cancel' hji]
            _ = (i + 1 : ℚ) * (27 : ℚ) ^ i := by simp [Finset.sum_const, nsmul_eq_mul]
        calc
          (∑ j ∈ Finset.range (i + 1), hypScaledCoeff j * hypScaledCoeff (i - j)) *
              hypScaledCoeff (k - i)
            ≤ ((i + 1 : ℚ) * (27 : ℚ) ^ i) * (27 : ℚ) ^ (k - i) :=
              mul_le_mul hinner (hnn (k - i)).2 (hnn _).1 (by positivity)
          _ = (i + 1 : ℚ) * ((27 : ℚ) ^ i * (27 : ℚ) ^ (k - i)) := by ring
          _ = (i + 1 : ℚ) * (27 : ℚ) ^ (i + (k - i)) := by rw [← pow_add]
          _ = (i + 1 : ℚ) * (27 : ℚ) ^ k := by rw [Nat.add_sub_cancel' hik]
    _ ≤ ∑ _i ∈ Finset.range (k + 1), ((k + 1 : ℚ) * (27 : ℚ) ^ k) := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hik : (i : ℚ) ≤ (k : ℚ) :=
          Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
        gcongr
    _ = ((k + 1 : ℚ) ^ 2) * (27 : ℚ) ^ k := by simp [Finset.sum_const, nsmul_eq_mul]; ring

/-- Absolute summability of `∑_{n ≥ 0} B_n t(τ)^n` whenever `‖27 t(τ)‖ < 1`. -/
theorem prop_modparam_summable (τ : ℍ) (hconv : ‖(27 : ℂ) * hauptmodulT τ‖ < 1) :
    Summable (fun n : ℕ ↦ (altHypergeomCubeCoeff n : ℂ) * hauptmodulT τ ^ n) := by
  set r : ℝ := ‖(27 : ℂ) * hauptmodulT τ‖
  have hr_nn : 0 ≤ r := norm_nonneg _
  have hr_norm : ‖r‖ < 1 := by simpa [Real.norm_of_nonneg hr_nn] using hconv
  have hsum_poly : Summable (fun n : ℕ ↦ ((n + 1 : ℝ) ^ 2) * r ^ n) := by
    have h0 := summable_geometric_of_lt_one hr_nn hconv
    have h1 : Summable (fun n : ℕ ↦ (n : ℝ) * r ^ n) :=
      (summable_pow_mul_geometric_of_norm_lt_one (k := 1) hr_norm).congr fun n ↦ by simp
    have h2 := summable_pow_mul_geometric_of_norm_lt_one (k := 2) hr_norm
    exact ((h2.add (h1.mul_left 2)).add h0).congr fun n ↦ by ring
  refine Summable.of_norm_bounded hsum_poly fun n ↦ ?_
  rw [norm_mul, norm_pow, Complex.norm_ratCast]
  have hb : (|altHypergeomCubeCoeff n| : ℝ) ≤ ((n + 1 : ℝ) ^ 2) * (27 : ℝ) ^ n := by
    exact_mod_cast abs_altHypergeomCubeCoeff_le n
  calc
    (|altHypergeomCubeCoeff n| : ℝ) * ‖hauptmodulT τ‖ ^ n
      ≤ (((n + 1 : ℝ) ^ 2) * (27 : ℝ) ^ n) * ‖hauptmodulT τ‖ ^ n :=
        mul_le_mul_of_nonneg_right hb (pow_nonneg (norm_nonneg _) n)
    _ = ((n + 1 : ℝ) ^ 2) * r ^ n := by simp [r, mul_pow]; ring

end Papers.arxiv_2606_15462
