module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael López,
   "Circles-foliated stationary surfaces of the Dirichlet energy", arXiv:2605.11646,
   https://arxiv.org/abs/2605.11646. Original paper copyright © 2026 Rafael López, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Algebra.Polynomial.Roots

/-!
# Trigonometric Polynomial Lift and Coefficient Extraction

This module develops the univariate complex polynomial lift on the unit circle
`θ ↦ Complex.exp (θ * Complex.I)` and the Fourier linear-independence and coefficient-extraction
engine for finite trigonometric sums used across the classification of circles-foliated stationary
surfaces of the Dirichlet energy.

## Main declarations

* **Unit-circle exponential and complex-power helpers**:
  * `exp_nat_mul_I`, `exp_theta_I_ne_zero`, `eq_zero_of_pow_eq_zero_re_im`.
* **Elementary cosine and sine polynomial lifts**:
  * `cosPoly`, `cosPoly_def`, `eval_zero_cosPoly`, `natDegree_cosPoly`, `cosPoly_ne_zero`,
    `eval_exp_cosPoly`.
  * `sinPoly`, `sinPoly_def`, `eval_zero_sinPoly`, `natDegree_sinPoly`, `sinPoly_ne_zero`,
    `eval_exp_sinPoly`.
* **Polynomial vanishing from unit-circle subsets**:
  * `injOn_exp_Ico_two_pi`, `eq_zero_of_infinite_eval_exp_eq_zero`,
    `eq_zero_of_isOpen_eval_exp_eq_zero`, `eq_zero_of_eval_exp_eq_zero_of_continuous_ne_zero`.
* **Finite trigonometric sums, complex polynomial lift, and harmonic vanishing**:
  * `trigPolySum`, `trigPolySum_def`, `trigPolySum_zero`.
  * `trigLiftPoly`, `trigLiftPoly_def`, `trigLiftPoly_zero`, `eval_exp_trigLiftPoly`,
    `coeff_trigLiftPoly_mid`, `coeff_trigLiftPoly_sub`, `coeff_trigLiftPoly_add`.
  * `trigPolySum_eq_zero_of_isOpen`, `trigPolySum_eq_zero_of_forall`,
    `trigPolySum_eq_zero_of_continuous_ne_zero`.
  * `eq_zero_of_cubic_harmonic_eq_zero`, `eq_zero_of_quartic_harmonic_eq_zero`,
    `eq_zero_of_quintic_harmonic_eq_zero`.

## Source correspondence

* `arXiv:2605.11646`, Section 3 (`\label{s3}`), Fourier expansion of `\eqref{h3}` for `0 ≤ n ≤ 3`,
  cubic leading coefficients `A_3`, `B_3`, and degree-1 reduction `\eqref{k}`–`\eqref{rie}`.
* `arXiv:2605.11646`, Section 4.1, equation `\eqref{ab}` (`0 ≤ n ≤ 10` Fourier expansion) and
  leading-coefficient vanishing.
* `arXiv:2605.11646`, Section 4.2 (`\label{32}`) and Section 5 (`\label{s5}`), equation
  `\eqref{pol}` (trigonometric polynomial identities on regular open loci).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2605_11646

open Polynomial

/-- Raising the unit-circle exponential `Complex.exp (θ * Complex.I)` to a natural power `n` shifts
the angle by `n`. -/
theorem exp_nat_mul_I (n : ℕ) (θ : ℝ) :
    Complex.exp (θ * Complex.I) ^ n = Complex.exp (n * θ * Complex.I) := by
  rw [← Complex.exp_nat_mul, mul_assoc]

/-- The unit-circle exponential `Complex.exp (θ * Complex.I)` is never zero. -/
theorem exp_theta_I_ne_zero (θ : ℝ) : Complex.exp (θ * Complex.I) ≠ 0 :=
  Complex.exp_ne_zero _

/-- If a nonzero natural power of `(a : ℂ) + Complex.I * (b : ℂ)` vanishes for `a, b : ℝ`, then both
`a` and `b` vanish. -/
theorem eq_zero_of_pow_eq_zero_re_im {a b : ℝ} {n : ℕ} (hn : n ≠ 0)
    (h : ((a : ℂ) + Complex.I * (b : ℂ)) ^ n = 0) : a = 0 ∧ b = 0 := by
  have hz : (a : ℂ) + Complex.I * (b : ℂ) = 0 := (pow_eq_zero_iff hn).mp h
  have hre : ((a : ℂ) + Complex.I * (b : ℂ)).re = 0 := by rw [hz, Complex.zero_re]
  have him : ((a : ℂ) + Complex.I * (b : ℂ)).im = 0 := by rw [hz, Complex.zero_im]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
    Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, add_zero] at hre
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, zero_mul,
    Complex.I_im, Complex.ofReal_re, one_mul, zero_add] at him
  exact ⟨hre, him⟩

/-- Degree-2 complex polynomial `C (1 / 2) * (X ^ 2 + 1)` lifting `z * cos θ` at
`z = exp (θ * I)`. -/
noncomputable def cosPoly : Polynomial ℂ :=
  C (1 / 2 : ℂ) * (X ^ 2 + 1)

/-- Explicit formula for `cosPoly`. -/
theorem cosPoly_def : cosPoly = C (1 / 2 : ℂ) * (X ^ 2 + 1) := by
  rw [cosPoly]

/-- Degree-2 complex polynomial `C (-I / 2) * (X ^ 2 - 1)` lifting `z * sin θ` at
`z = exp (θ * I)`. -/
noncomputable def sinPoly : Polynomial ℂ :=
  C (-Complex.I / 2) * (X ^ 2 - 1)

/-- Explicit formula for `sinPoly`. -/
theorem sinPoly_def : sinPoly = C (-Complex.I / 2) * (X ^ 2 - 1) := by
  rw [sinPoly]

@[simp, grind =]
theorem eval_zero_cosPoly : cosPoly.eval 0 = (1 / 2 : ℂ) := by
  simp [cosPoly]

@[simp, grind =]
theorem eval_zero_sinPoly : sinPoly.eval 0 = Complex.I / 2 := by
  simp [sinPoly]
  ring

@[simp]
theorem natDegree_cosPoly : cosPoly.natDegree = 2 := by
  have h1 : (1 / 2 : ℂ) ≠ 0 := by norm_num
  rw [cosPoly, natDegree_C_mul h1]
  have hlt : (1 : Polynomial ℂ).natDegree < (X ^ 2 : Polynomial ℂ).natDegree := by simp
  rw [natDegree_add_eq_left_of_natDegree_lt hlt, natDegree_X_pow]

@[simp]
theorem natDegree_sinPoly : sinPoly.natDegree = 2 := by
  have h1 : (-Complex.I / 2 : ℂ) ≠ 0 := by
    simp [Complex.I_ne_zero]
  rw [sinPoly, natDegree_C_mul h1, sub_eq_add_neg,
    natDegree_add_eq_left_of_natDegree_lt (by simp), natDegree_X_pow]

@[simp]
theorem cosPoly_ne_zero : cosPoly ≠ 0 := by
  intro h
  have h0 : cosPoly.eval 0 = 0 := by simp [h]
  rw [eval_zero_cosPoly] at h0
  norm_num at h0

@[simp]
theorem sinPoly_ne_zero : sinPoly ≠ 0 := by
  intro h
  have h0 : sinPoly.eval 0 = 0 := by simp [h]
  rw [eval_zero_sinPoly] at h0
  simp [Complex.I_ne_zero] at h0

/-- Evaluating `cosPoly` at `Complex.exp (θ * Complex.I)` yields
`Complex.exp (θ * Complex.I) * (Real.cos θ : ℂ)`. -/
theorem eval_exp_cosPoly (θ : ℝ) :
    cosPoly.eval (Complex.exp (θ * Complex.I)) =
      Complex.exp (θ * Complex.I) * (Real.cos θ : ℂ) := by
  have hcs : (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq θ
  rw [cosPoly]
  simp only [eval_mul, eval_C, eval_add, eval_pow, eval_X, eval_one]
  rw [Complex.exp_ofReal_mul_I]
  linear_combination -(1 / 2 : ℂ) * hcs + (1 / 2 : ℂ) * (Real.sin θ : ℂ) ^ 2 * Complex.I_sq

/-- Evaluating `sinPoly` at `Complex.exp (θ * Complex.I)` yields
`Complex.exp (θ * Complex.I) * (Real.sin θ : ℂ)`. -/
theorem eval_exp_sinPoly (θ : ℝ) :
    sinPoly.eval (Complex.exp (θ * Complex.I)) =
      Complex.exp (θ * Complex.I) * (Real.sin θ : ℂ) := by
  have hcs : (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq θ
  rw [sinPoly]
  simp only [eval_mul, eval_C, eval_sub, eval_pow, eval_X, eval_one]
  rw [Complex.exp_ofReal_mul_I, ← hcs]
  linear_combination
    (-((Real.cos θ : ℂ) * (Real.sin θ : ℂ)) - (Complex.I / 2) * (Real.sin θ : ℂ) ^ 2) *
      Complex.I_sq

/-- The angle-to-unit-circle map `θ ↦ Complex.exp (θ * Complex.I)` is injective on
`Set.Ico 0 (2 * Real.pi)`. -/
theorem injOn_exp_Ico_two_pi :
    Set.InjOn (fun θ : ℝ ↦ Complex.exp (θ * Complex.I)) (Set.Ico 0 (2 * Real.pi)) := by
  intro θ₁ hθ₁ θ₂ hθ₂ heq
  dsimp only at heq
  have h1 : -(2 * Real.pi) < θ₁ - θ₂ := by linarith [hθ₁.1, hθ₂.2]
  have h2 : θ₁ - θ₂ < 2 * Real.pi := by linarith [hθ₁.2, hθ₂.1]
  have hdiv : Complex.exp (((θ₁ - θ₂ : ℝ) : ℂ) * Complex.I) = 1 := by
    rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, heq, div_self (Complex.exp_ne_zero _)]
  have hcos : Real.cos (θ₁ - θ₂) = 1 := by
    rw [← Complex.exp_ofReal_mul_I_re, hdiv, Complex.one_re]
  linarith [(Real.cos_eq_one_iff_of_lt_of_lt h1 h2).mp hcos]

/-- A complex polynomial vanishing at `Complex.exp (θ * Complex.I)` for infinitely many angles in
`Set.Ico 0 (2 * Real.pi)` is identically zero. -/
theorem eq_zero_of_infinite_eval_exp_eq_zero {P : Polynomial ℂ}
    (h : {θ ∈ Set.Ico 0 (2 * Real.pi) | P.eval (Complex.exp (θ * Complex.I)) = 0}.Infinite) :
    P = 0 := by
  apply eq_zero_of_infinite_isRoot
  have hinj :
      Set.InjOn (fun θ : ℝ ↦ Complex.exp (θ * Complex.I))
        {θ ∈ Set.Ico 0 (2 * Real.pi) | P.eval (Complex.exp (θ * Complex.I)) = 0} :=
    injOn_exp_Ico_two_pi.mono (fun _ hθ ↦ hθ.1)
  refine (h.image hinj).mono ?_
  rintro _ ⟨θ, hθ, rfl⟩
  exact hθ.2

/-- A complex polynomial vanishing at `Complex.exp (θ * Complex.I)` for all angles `θ` in a nonempty
open subset `U ⊆ ℝ` is identically zero. -/
theorem eq_zero_of_isOpen_eval_exp_eq_zero {P : Polynomial ℂ} {U : Set ℝ} (hU : IsOpen U)
    (hne : U.Nonempty) (h : ∀ θ ∈ U, P.eval (Complex.exp (θ * Complex.I)) = 0) : P = 0 := by
  obtain ⟨θ₀, hθ₀⟩ := hne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU θ₀ hθ₀
  have htwo_pi : 0 < 2 * Real.pi := by positivity
  let k : ℤ := ⌊θ₀ / (2 * Real.pi)⌋
  let φ₀ : ℝ := θ₀ - k * (2 * Real.pi)
  have hφ₀_nonneg : 0 ≤ φ₀ := by
    have hle : (k : ℝ) ≤ θ₀ / (2 * Real.pi) := Int.floor_le _
    have hmul : (k : ℝ) * (2 * Real.pi) ≤ θ₀ := (le_div_iff₀ htwo_pi).mp hle
    linarith
  have hφ₀_lt : φ₀ < 2 * Real.pi := by
    have hlt : θ₀ / (2 * Real.pi) < (k : ℝ) + 1 := Int.lt_floor_add_one _
    have hmul : θ₀ < ((k : ℝ) + 1) * (2 * Real.pi) := (div_lt_iff₀ htwo_pi).mp hlt
    linarith
  let δ : ℝ := min ε (2 * Real.pi - φ₀)
  have hδ : 0 < δ := lt_min hε (sub_pos.mpr hφ₀_lt)
  apply eq_zero_of_infinite_eval_exp_eq_zero
  refine (Set.Ioo_infinite (lt_add_of_pos_right φ₀ hδ)).mono ?_
  intro φ hφ
  refine ⟨⟨hφ₀_nonneg.trans hφ.1.le, ?_⟩, ?_⟩
  · have hδ_le : δ ≤ 2 * Real.pi - φ₀ := min_le_right _ _
    linarith [hφ.2]
  · have hθ_mem : φ + k * (2 * Real.pi) ∈ U := by
      apply hball
      rw [Metric.mem_ball, Real.dist_eq]
      have hδ_le : δ ≤ ε := min_le_left _ _
      have hsub : φ + k * (2 * Real.pi) - θ₀ = φ - φ₀ := by ring
      rw [hsub, abs_of_pos (sub_pos.mpr hφ.1)]
      linarith [hφ.2]
    have hper :
        Complex.exp (((φ + k * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) =
          Complex.exp ((φ : ℂ) * Complex.I) := by
      simpa using (Complex.exp_mul_I_periodic.int_mul k) φ
    rw [← hper]
    exact h _ hθ_mem

/-- A complex polynomial vanishing at `Complex.exp (θ * Complex.I)` wherever a non-identically-zero
continuous real function `g` is nonzero is identically zero. -/
theorem eq_zero_of_eval_exp_eq_zero_of_continuous_ne_zero {P : Polynomial ℂ} {g : ℝ → ℝ}
    (hg : Continuous g) (hne : ∃ θ : ℝ, g θ ≠ 0)
    (h : ∀ θ : ℝ, g θ ≠ 0 → P.eval (Complex.exp (θ * Complex.I)) = 0) : P = 0 :=
  eq_zero_of_isOpen_eval_exp_eq_zero (isOpen_ne_fun hg continuous_const) hne h

/-- Finite trigonometric polynomial of order `N`,
`A 0 + ∑ k ∈ Finset.Icc 1 N, (A k * cos (k * θ) + B k * sin (k * θ))`. -/
noncomputable def trigPolySum (N : ℕ) (A B : ℕ → ℝ) (θ : ℝ) : ℝ :=
  A 0 + ∑ k ∈ Finset.Icc 1 N, (A k * Real.cos (k * θ) + B k * Real.sin (k * θ))

/-- Explicit formula for `trigPolySum`. -/
theorem trigPolySum_def (N : ℕ) (A B : ℕ → ℝ) (θ : ℝ) :
    trigPolySum N A B θ =
      A 0 + ∑ k ∈ Finset.Icc 1 N, (A k * Real.cos (k * θ) + B k * Real.sin (k * θ)) := by
  rw [trigPolySum]

@[simp, grind =]
theorem trigPolySum_zero (A B : ℕ → ℝ) (θ : ℝ) : trigPolySum 0 A B θ = A 0 := by
  simp [trigPolySum]

/-- Complex polynomial of degree at most `2 * N` whose evaluation at `Complex.exp (θ * Complex.I)`
equals `Complex.exp (N * θ * Complex.I) * (trigPolySum N A B θ : ℂ)`. -/
noncomputable def trigLiftPoly (N : ℕ) (A B : ℕ → ℝ) : Polynomial ℂ :=
  C (A 0 : ℂ) * X ^ N +
    ∑ k ∈ Finset.Icc 1 N,
      (C (((A k : ℂ) - Complex.I * (B k : ℂ)) / 2) * X ^ (N + k) +
        C (((A k : ℂ) + Complex.I * (B k : ℂ)) / 2) * X ^ (N - k))

/-- Explicit formula for `trigLiftPoly`. -/
theorem trigLiftPoly_def (N : ℕ) (A B : ℕ → ℝ) :
    trigLiftPoly N A B =
      C (A 0 : ℂ) * X ^ N +
        ∑ k ∈ Finset.Icc 1 N,
          (C (((A k : ℂ) - Complex.I * (B k : ℂ)) / 2) * X ^ (N + k) +
            C (((A k : ℂ) + Complex.I * (B k : ℂ)) / 2) * X ^ (N - k)) := by
  rw [trigLiftPoly]

@[simp, grind =]
theorem trigLiftPoly_zero (A B : ℕ → ℝ) : trigLiftPoly 0 A B = C (A 0 : ℂ) := by
  simp [trigLiftPoly]

/-- Evaluating `trigLiftPoly N A B` at `Complex.exp (θ * Complex.I)` yields
`Complex.exp (N * θ * Complex.I) * (trigPolySum N A B θ : ℂ)`. -/
theorem eval_exp_trigLiftPoly (N : ℕ) (A B : ℕ → ℝ) (θ : ℝ) :
    (trigLiftPoly N A B).eval (Complex.exp (θ * Complex.I)) =
      Complex.exp (N * θ * Complex.I) * (trigPolySum N A B θ : ℂ) := by
  rw [trigLiftPoly, trigPolySum]
  simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_finsetSum, Complex.ofReal_add,
    Complex.ofReal_sum, Complex.ofReal_mul, mul_add, Finset.mul_sum]
  congr 1
  · rw [exp_nat_mul_I, mul_comm]
  · refine Finset.sum_congr rfl (fun k hk ↦ ?_)
    have hkN : k ≤ N := (Finset.mem_Icc.mp hk).2
    rw [exp_nat_mul_I, exp_nat_mul_I]
    have hadd :
        Complex.exp ((↑(N + k) : ℂ) * (θ : ℂ) * Complex.I) =
          Complex.exp ((N : ℂ) * (θ : ℂ) * Complex.I) *
            Complex.exp (((k * θ : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    have hsub :
        Complex.exp ((↑(N - k) : ℂ) * (θ : ℂ) * Complex.I) =
          Complex.exp ((N : ℂ) * (θ : ℂ) * Complex.I) *
            Complex.exp (((-(k * θ) : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1
      rw [Nat.cast_sub hkN]
      push_cast
      ring
    rw [hadd, hsub, Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg,
      Complex.ofReal_neg]
    linear_combination
      (Complex.exp ((N : ℂ) * (θ : ℂ) * Complex.I) * (B k : ℂ) * (Real.sin (k * θ) : ℂ)) *
        (-Complex.I_sq)

/-- The middle degree-`N` coefficient of `trigLiftPoly N A B` equals `(A 0 : ℂ)`. -/
theorem coeff_trigLiftPoly_mid (N : ℕ) (A B : ℕ → ℝ) :
    (trigLiftPoly N A B).coeff N = (A 0 : ℂ) := by
  rw [trigLiftPoly, coeff_add, coeff_C_mul_X_pow, ite_eq_left rfl, finsetSum_coeff]
  have hsum :
      ∑ k ∈ Finset.Icc 1 N,
        (C (((A k : ℂ) - Complex.I * (B k : ℂ)) / 2) * X ^ (N + k) +
          C (((A k : ℂ) + Complex.I * (B k : ℂ)) / 2) * X ^ (N - k)).coeff N = 0 := by
    refine Finset.sum_eq_zero (fun k hk ↦ ?_)
    obtain ⟨hk1, hkN⟩ := Finset.mem_Icc.mp hk
    rw [coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X_pow, ite_eq_right (by omega),
      ite_eq_right (by omega), add_zero]
  rw [hsum, add_zero]

/-- For `1 ≤ k ≤ N`, the degree-`(N - k)` coefficient of `trigLiftPoly N A B` equals
`((A k : ℂ) + Complex.I * (B k : ℂ)) / 2`. -/
theorem coeff_trigLiftPoly_sub {N k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N) (A B : ℕ → ℝ) :
    (trigLiftPoly N A B).coeff (N - k) = ((A k : ℂ) + Complex.I * (B k : ℂ)) / 2 := by
  rw [trigLiftPoly, coeff_add, coeff_C_mul_X_pow, ite_eq_right (by omega), zero_add,
    finsetSum_coeff]
  rw [Finset.sum_eq_single k]
  · rw [coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X_pow, ite_eq_right (by omega), ite_eq_left rfl,
      zero_add]
  · intro j hj hjk
    obtain ⟨hj1, hjN⟩ := Finset.mem_Icc.mp hj
    rw [coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X_pow, ite_eq_right (by omega),
      ite_eq_right (by omega), add_zero]
  · intro hk_not_mem
    exact False.elim (hk_not_mem (Finset.mem_Icc.mpr ⟨hk1, hkN⟩))

/-- For `1 ≤ k ≤ N`, the degree-`(N + k)` coefficient of `trigLiftPoly N A B` equals
`((A k : ℂ) - Complex.I * (B k : ℂ)) / 2`. -/
theorem coeff_trigLiftPoly_add {N k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N) (A B : ℕ → ℝ) :
    (trigLiftPoly N A B).coeff (N + k) = ((A k : ℂ) - Complex.I * (B k : ℂ)) / 2 := by
  rw [trigLiftPoly, coeff_add, coeff_C_mul_X_pow, ite_eq_right (by omega), zero_add,
    finsetSum_coeff]
  rw [Finset.sum_eq_single k]
  · rw [coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X_pow, ite_eq_left rfl, ite_eq_right (by omega),
      add_zero]
  · intro j hj hjk
    obtain ⟨hj1, hjN⟩ := Finset.mem_Icc.mp hj
    rw [coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X_pow, ite_eq_right (by omega),
      ite_eq_right (by omega), add_zero]
  · intro hk_not_mem
    exact False.elim (hk_not_mem (Finset.mem_Icc.mpr ⟨hk1, hkN⟩))

/-- If `trigPolySum N A B` vanishes on a nonempty open subset `U ⊆ ℝ`, then its constant term
`A 0` and all Fourier coefficients `A k, B k` for `1 ≤ k ≤ N` vanish. -/
theorem trigPolySum_eq_zero_of_isOpen {N : ℕ} {A B : ℕ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hne : U.Nonempty) (h : ∀ θ ∈ U, trigPolySum N A B θ = 0) :
    A 0 = 0 ∧ ∀ k ∈ Finset.Icc 1 N, A k = 0 ∧ B k = 0 := by
  have hP : trigLiftPoly N A B = 0 := by
    refine eq_zero_of_isOpen_eval_exp_eq_zero hU hne (fun θ hθ ↦ ?_)
    rw [eval_exp_trigLiftPoly, h θ hθ, Complex.ofReal_zero, mul_zero]
  refine ⟨?_, fun k hk ↦ ?_⟩
  · have h0 : (A 0 : ℂ) = 0 := by
      rw [← coeff_trigLiftPoly_mid N A B, hP, coeff_zero]
    exact Complex.ofReal_eq_zero.mp h0
  · obtain ⟨hk1, hkN⟩ := Finset.mem_Icc.mp hk
    have hk_div : ((A k : ℂ) + Complex.I * (B k : ℂ)) / 2 = 0 := by
      rw [← coeff_trigLiftPoly_sub hk1 hkN A B, hP, coeff_zero]
    have hk_sum : ((A k : ℂ) + Complex.I * (B k : ℂ)) ^ 1 = 0 := by
      rw [pow_one]
      linear_combination 2 * hk_div
    exact eq_zero_of_pow_eq_zero_re_im one_ne_zero hk_sum

/-- If `trigPolySum N A B θ = 0` for all `θ : ℝ`, then `A 0 = 0` and `A k = 0`, `B k = 0` for
all `k ∈ Finset.Icc 1 N`. -/
theorem trigPolySum_eq_zero_of_forall {N : ℕ} {A B : ℕ → ℝ}
    (h : ∀ θ : ℝ, trigPolySum N A B θ = 0) :
    A 0 = 0 ∧ ∀ k ∈ Finset.Icc 1 N, A k = 0 ∧ B k = 0 :=
  trigPolySum_eq_zero_of_isOpen isOpen_univ Set.univ_nonempty (fun θ _ ↦ h θ)

/-- If `trigPolySum N A B` vanishes wherever a non-identically-zero continuous real function
`g` is nonzero, then `A 0 = 0` and `A k = 0`, `B k = 0` for all `k ∈ Finset.Icc 1 N`. -/
theorem trigPolySum_eq_zero_of_continuous_ne_zero {N : ℕ} {A B : ℕ → ℝ} {g : ℝ → ℝ}
    (hg : Continuous g) (hne : ∃ θ : ℝ, g θ ≠ 0)
    (h : ∀ θ : ℝ, g θ ≠ 0 → trigPolySum N A B θ = 0) :
    A 0 = 0 ∧ ∀ k ∈ Finset.Icc 1 N, A k = 0 ∧ B k = 0 :=
  trigPolySum_eq_zero_of_isOpen (isOpen_ne_fun hg continuous_const) hne h

/-- Simultaneous vanishing of the real and imaginary cubic harmonic polynomials
`a * (a ^ 2 - 3 * b ^ 2)` and `b * (3 * a ^ 2 - b ^ 2)` forces `a = 0` and `b = 0`. -/
theorem eq_zero_of_cubic_harmonic_eq_zero {a b : ℝ} (h₁ : a * (a ^ 2 - 3 * b ^ 2) = 0)
    (h₂ : b * (3 * a ^ 2 - b ^ 2) = 0) : a = 0 ∧ b = 0 := by
  apply eq_zero_of_pow_eq_zero_re_im (n := 3) (by decide)
  have h₁' : (a : ℂ) * ((a : ℂ) ^ 2 - 3 * (b : ℂ) ^ 2) = 0 := by exact_mod_cast h₁
  have h₂' : (b : ℂ) * (3 * (a : ℂ) ^ 2 - (b : ℂ) ^ 2) = 0 := by exact_mod_cast h₂
  linear_combination
    h₁' + Complex.I * h₂' + (3 * (a : ℂ) * (b : ℂ) ^ 2 + Complex.I * (b : ℂ) ^ 3) * Complex.I_sq

/-- Simultaneous vanishing of the real and imaginary quartic harmonic polynomials
`a ^ 4 - 6 * a ^ 2 * b ^ 2 + b ^ 4` and `a * b * (a ^ 2 - b ^ 2)` forces `a = 0` and `b = 0`. -/
theorem eq_zero_of_quartic_harmonic_eq_zero {a b : ℝ}
    (h₁ : a ^ 4 - 6 * a ^ 2 * b ^ 2 + b ^ 4 = 0) (h₂ : a * b * (a ^ 2 - b ^ 2) = 0) :
    a = 0 ∧ b = 0 := by
  apply eq_zero_of_pow_eq_zero_re_im (n := 4) (by decide)
  have h₁' : (a : ℂ) ^ 4 - 6 * (a : ℂ) ^ 2 * (b : ℂ) ^ 2 + (b : ℂ) ^ 4 = 0 := by
    exact_mod_cast h₁
  have h₂' : (a : ℂ) * (b : ℂ) * ((a : ℂ) ^ 2 - (b : ℂ) ^ 2) = 0 := by exact_mod_cast h₂
  linear_combination
    h₁' + 4 * Complex.I * h₂' +
      (6 * (a : ℂ) ^ 2 * (b : ℂ) ^ 2 + 4 * Complex.I * (a : ℂ) * (b : ℂ) ^ 3 +
        (b : ℂ) ^ 4 * (Complex.I ^ 2 - 1)) * Complex.I_sq

/-- Simultaneous vanishing of the real and imaginary quintic harmonic polynomials
`a * (a ^ 4 - 10 * a ^ 2 * b ^ 2 + 5 * b ^ 4)` and
`b * (5 * a ^ 4 - 10 * a ^ 2 * b ^ 2 + b ^ 4)` forces `a = 0` and `b = 0`. -/
theorem eq_zero_of_quintic_harmonic_eq_zero {a b : ℝ}
    (h₁ : a * (a ^ 4 - 10 * a ^ 2 * b ^ 2 + 5 * b ^ 4) = 0)
    (h₂ : b * (5 * a ^ 4 - 10 * a ^ 2 * b ^ 2 + b ^ 4) = 0) : a = 0 ∧ b = 0 := by
  apply eq_zero_of_pow_eq_zero_re_im (n := 5) (by decide)
  have h₁' : (a : ℂ) * ((a : ℂ) ^ 4 - 10 * (a : ℂ) ^ 2 * (b : ℂ) ^ 2 + 5 * (b : ℂ) ^ 4) = 0 := by
    exact_mod_cast h₁
  have h₂' : (b : ℂ) * (5 * (a : ℂ) ^ 4 - 10 * (a : ℂ) ^ 2 * (b : ℂ) ^ 2 + (b : ℂ) ^ 4) = 0 := by
    exact_mod_cast h₂
  linear_combination
    h₁' + Complex.I * h₂' +
      (10 * (a : ℂ) ^ 3 * (b : ℂ) ^ 2 + 10 * Complex.I * (a : ℂ) ^ 2 * (b : ℂ) ^ 3 +
        5 * (a : ℂ) * (b : ℂ) ^ 4 * (Complex.I ^ 2 - 1) +
        Complex.I * (b : ℂ) ^ 5 * (Complex.I ^ 2 - 1)) * Complex.I_sq

end Papers.arxiv_2605_11646

end
