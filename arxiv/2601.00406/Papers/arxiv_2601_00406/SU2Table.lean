module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simran Sain, Siddharth Dwivedi,
   "Large-party limit of topological entanglement entropy in Chern-Simons theory",
   arXiv:2601.00406 (v1), https://arxiv.org/abs/2601.00406, DOI:
   https://doi.org/10.1007/JHEP05(2026)295. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_00406.SU2Coefficients
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Verification of Table 1 (`CDTable`, `Arxiv.tex:318-355`)

Formal verification under standard Lean axioms of all 21 rows of Table 1 (`n = 1..6`,
`0 ≤ r < n`) in Sain and Dwivedi (`arXiv:2601.00406v1`): exact values of $C(r, n)$, $D(r, n)$,
and the large-$k$ entanglement entropy $\mathrm{EE}_{\mathrm{LP}}^{\infty}$.
-/

public section

noncomputable section

namespace Papers.arxiv_2601_00406

open Complex Finset
open scoped Real

private lemma norm_sq_cexp_mul_real (θ : ℝ) (c : ℝ) :
    ‖Complex.exp ((θ : ℂ) * I) * (c : ℂ)‖ ^ 2 = c ^ 2 := by
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
    sq_abs]

private lemma norm_sq_add_two_phase (θ₁ θ₂ : ℝ) (c₁ c₂ : ℝ) :
    ‖Complex.exp ((θ₁ : ℂ) * I) * (c₁ : ℂ) + Complex.exp ((θ₂ : ℂ) * I) * (c₂ : ℂ)‖ ^ 2 =
      c₁ ^ 2 + c₂ ^ 2 + 2 * c₁ * c₂ * Real.cos (θ₁ - θ₂) := by
  have hrew : Complex.exp ((θ₁ : ℂ) * I) * (c₁ : ℂ) + Complex.exp ((θ₂ : ℂ) * I) * (c₂ : ℂ) =
      Complex.exp ((θ₂ : ℂ) * I) *
        (Complex.exp (((θ₁ - θ₂ : ℝ) : ℂ) * I) * (c₁ : ℂ) + (c₂ : ℂ)) := by
    calc Complex.exp ((θ₁ : ℂ) * I) * (c₁ : ℂ) + Complex.exp ((θ₂ : ℂ) * I) * (c₂ : ℂ)
        = Complex.exp ((θ₂ : ℂ) * I + ((θ₁ - θ₂ : ℝ) : ℂ) * I) * (c₁ : ℂ) +
            Complex.exp ((θ₂ : ℂ) * I) * (c₂ : ℂ) := by congr 3; push_cast; ring
      _ = Complex.exp ((θ₂ : ℂ) * I) *
            (Complex.exp (((θ₁ - θ₂ : ℝ) : ℂ) * I) * (c₁ : ℂ) + (c₂ : ℂ)) := by
          rw [Complex.exp_add]; ring
  rw [hrew, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, mul_zero, sub_zero, add_zero, Complex.add_im, Complex.mul_im, mul_one]
  nlinarith [Real.sin_sq_add_cos_sq (θ₁ - θ₂)]

private lemma sin_sq_two_pi_div_five : Real.sin (2 * Real.pi / 5) ^ 2 = (5 + Real.sqrt 5) / 8 := by
  have hcos : Real.cos (4 * Real.pi / 5) = -(1 + Real.sqrt 5) / 4 := by
    rw [show (4 * Real.pi / 5 : ℝ) = Real.pi - Real.pi / 5 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_five]; ring
  rw [Real.sin_sq_eq_half_sub, show 2 * (2 * Real.pi / 5) = 4 * Real.pi / 5 by ring, hcos]; ring

private lemma sin_sq_four_pi_div_five : Real.sin (4 * Real.pi / 5) ^ 2 = (5 - Real.sqrt 5) / 8 := by
  have hcos2 : Real.cos (2 * Real.pi / 5) = (Real.sqrt 5 - 1) / 4 := by
    rw [show (2 * Real.pi / 5 : ℝ) = 2 * (Real.pi / 5) by ring, Real.cos_two_mul,
      Real.cos_pi_div_five]
    have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    linarith
  rw [Real.sin_sq_eq_half_sub, show 2 * (4 * Real.pi / 5) = 2 * Real.pi - 2 * Real.pi / 5 by ring,
    Real.cos_two_pi_sub, hcos2]; ring

/-- Table 1, $n = 1, 2$ rows (`Arxiv.tex:318-324`): asymptotic coefficients and entropies.
(At $n = 1$, $M_0, M_k \sim 2\pi^2 / k^3$; at $n = 2$, $M_0 = O(k^{-3})$ so $C(r, 2) = 0$ and
$M_k \sim 4 / k$ so $D(r, 2) = 4$.) -/
theorem table1_n1_n2 :
    su2AsympEntropy (2 * Real.pi ^ 2) (2 * Real.pi ^ 2) = Real.log 2 ∧
    su2LargeKC 0 2 = 0 ∧ su2LargeKD 0 2 = 4 ∧ su2AsympEntropy 0 4 = 0 ∧
    su2LargeKC 1 2 = 0 ∧ su2LargeKD 1 2 = 4 ∧ su2AsympEntropy 0 4 = 0 := by
  have hpi2 : 0 < 2 * Real.pi ^ 2 := by positivity
  have hC2 : ∀ r : ℤ, su2LargeKC r 2 = 0 := fun r ↦ by rw [su2LargeKC_def]; simp
  have hD2 : ∀ r : ℤ, su2LargeKD r 2 = 4 := fun r ↦ by
    rw [su2LargeKD_def]
    have hsum : ∑ s ∈ Finset.Icc (1 : ℕ) (2 / 2),
        Complex.exp (-Real.pi * I * ((r + 2 : ℤ) : ℂ) * (1 - 2 * (s : ℂ)) ^ 2 /
            (2 * ((2 : ℕ) : ℂ))) *
          ((Real.sin ((Real.pi - 2 * Real.pi * (s : ℝ)) / ((2 : ℕ) : ℝ)) ^ 2 : ℝ) : ℂ) =
        Complex.exp (((-Real.pi * ((r + 2 : ℤ) : ℝ) / 4 : ℝ) : ℂ) * I) * ((1 : ℝ) : ℂ) := by
      rw [show 2 / 2 = 1 by decide, Finset.Icc_self, Finset.sum_singleton]
      have hsin : Real.sin ((Real.pi - 2 * Real.pi * ((1 : ℕ) : ℝ)) / ((2 : ℕ) : ℝ)) ^ 2 = 1 := by
        rw [show (Real.pi - 2 * Real.pi * ((1 : ℕ) : ℝ)) / ((2 : ℕ) : ℝ) = -(Real.pi / 2) by
            norm_num; ring, Real.sin_neg, Real.sin_pi_div_two]; norm_num
      rw [hsin]; push_cast; ring_nf
    rw [hsum, norm_sq_cexp_mul_real]; norm_num
  exact ⟨su2AsympEntropy_self hpi2, hC2 0, hD2 0, su2AsympEntropy_zero_left (by norm_num),
    hC2 1, hD2 1, su2AsympEntropy_zero_left (by norm_num)⟩

/-- Table 1, $n = 3$ rows ($r = 0, 1, 2$): $C = D = 3/2$ and $\mathrm{EE}_{\mathrm{LP}}^{\infty}
= \ln 2$. -/
theorem table1_n3 (r : ℤ) :
    su2LargeKC r 3 = 3 / 2 ∧ su2LargeKD r 3 = 3 / 2 ∧
      su2AsympEntropy (su2LargeKC r 3) (su2LargeKD r 3) = Real.log 2 := by
  have hC : su2LargeKC r 3 = 3 / 2 := by
    rw [su2LargeKC_def]
    have hsum : ∑ s ∈ Finset.Icc (1 : ℕ) ((3 - 1) / 2),
        Complex.exp (-2 * Real.pi * I * ((r + 2 : ℤ) : ℂ) * (s : ℂ) ^ 2 / ((3 : ℕ) : ℂ)) *
          ((Real.sin (2 * Real.pi * (s : ℝ) / ((3 : ℕ) : ℝ)) ^ 2 : ℝ) : ℂ) =
        Complex.exp (((-2 * Real.pi * ((r + 2 : ℤ) : ℝ) / 3 : ℝ) : ℂ) * I) *
          (((3 / 4 : ℝ) : ℂ)) := by
      rw [show (3 - 1) / 2 = 1 by decide, Finset.Icc_self, Finset.sum_singleton]
      have hsin : Real.sin (2 * Real.pi * ((1 : ℕ) : ℝ) / ((3 : ℕ) : ℝ)) ^ 2 = 3 / 4 := by
        rw [show 2 * Real.pi * ((1 : ℕ) : ℝ) / ((3 : ℕ) : ℝ) = Real.pi - Real.pi / 3 by
            norm_num; ring,
          Real.sin_pi_sub, Real.sin_pi_div_three, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
      rw [hsin]; push_cast; ring_nf
    rw [hsum, norm_sq_cexp_mul_real]; norm_num
  have hD : su2LargeKD r 3 = 3 / 2 := by
    rw [← su2LargeKC_eq_su2LargeKD_of_odd r (by decide : Odd 3), hC]
  exact ⟨hC, hD, by rw [hC, hD]; exact su2AsympEntropy_self (by norm_num)⟩

/-- Table 1, $n = 4$ rows ($r = 0, 1, 2, 3$): $(C, D) = (2, 2)$ for even $r$ and $(2, 0)$ for odd
$r$. -/
theorem table1_n4 :
    (su2LargeKC 0 4 = 2 ∧ su2LargeKD 0 4 = 2 ∧ su2AsympEntropy 2 2 = Real.log 2) ∧
    (su2LargeKC 1 4 = 2 ∧ su2LargeKD 1 4 = 0 ∧ su2AsympEntropy 2 0 = 0) ∧
    (su2LargeKC 2 4 = 2 ∧ su2LargeKD 2 4 = 2 ∧ su2AsympEntropy 2 2 = Real.log 2) ∧
    (su2LargeKC 3 4 = 2 ∧ su2LargeKD 3 4 = 0 ∧ su2AsympEntropy 2 0 = 0) := by
  have hC : ∀ r : ℤ, su2LargeKC r 4 = 2 := fun r ↦ by
    rw [su2LargeKC_def]
    have hsum : ∑ s ∈ Finset.Icc (1 : ℕ) ((4 - 1) / 2),
        Complex.exp (-2 * Real.pi * I * ((r + 2 : ℤ) : ℂ) * (s : ℂ) ^ 2 / ((4 : ℕ) : ℂ)) *
          ((Real.sin (2 * Real.pi * (s : ℝ) / ((4 : ℕ) : ℝ)) ^ 2 : ℝ) : ℂ) =
        Complex.exp (((-Real.pi * ((r + 2 : ℤ) : ℝ) / 2 : ℝ) : ℂ) * I) * ((1 : ℝ) : ℂ) := by
      rw [show (4 - 1) / 2 = 1 by decide, Finset.Icc_self, Finset.sum_singleton]
      have hsin : Real.sin (2 * Real.pi * ((1 : ℕ) : ℝ) / ((4 : ℕ) : ℝ)) ^ 2 = 1 := by
        rw [show 2 * Real.pi * ((1 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) = Real.pi / 2 by norm_num; ring,
          Real.sin_pi_div_two, one_pow]
      rw [hsin]; push_cast; ring_nf
    rw [hsum, norm_sq_cexp_mul_real]; norm_num
  have hD_even : ∀ r : ℤ, Even r → su2LargeKD r 4 = 2 := fun r hr ↦ by
    rcases hr with ⟨t, rfl⟩
    rw [su2LargeKD_def]
    have hIcc : Finset.Icc (1 : ℕ) (4 / 2) = {1, 2} := by decide
    have hsin1 : Real.sin ((Real.pi - 2 * Real.pi * ((1 : ℕ) : ℝ)) / ((4 : ℕ) : ℝ)) ^ 2 =
        1 / 2 := by
      rw [show (Real.pi - 2 * Real.pi * ((1 : ℕ) : ℝ)) / ((4 : ℕ) : ℝ) = -(Real.pi / 4) by
          norm_num; ring, Real.sin_neg, Real.sin_pi_div_four, neg_sq, div_pow,
        Real.sq_sqrt (by norm_num)]; norm_num
    have hsin2 : Real.sin ((Real.pi - 2 * Real.pi * ((2 : ℕ) : ℝ)) / ((4 : ℕ) : ℝ)) ^ 2 =
        1 / 2 := by
      rw [show (Real.pi - 2 * Real.pi * ((2 : ℕ) : ℝ)) / ((4 : ℕ) : ℝ) = -(3 * Real.pi / 4) by
          norm_num; ring,
        show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.sin_neg, Real.sin_pi_sub,
        Real.sin_pi_div_four, neg_sq, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hexp2 : Complex.exp (-Real.pi * I * (((t + t + 2 : ℤ) : ℂ)) * (1 - 2 * ((2 : ℕ) : ℂ)) ^ 2 /
          (2 * ((4 : ℕ) : ℂ))) =
        Complex.exp (-Real.pi * I * (((t + t + 2 : ℤ) : ℂ)) * (1 - 2 * ((1 : ℕ) : ℂ)) ^ 2 /
          (2 * ((4 : ℕ) : ℂ))) := by
      have harg : -Real.pi * I * ((t + t + 2 : ℤ) : ℂ) * (1 - 2 * ((2 : ℕ) : ℂ)) ^ 2 /
            (2 * ((4 : ℕ) : ℂ)) =
          -Real.pi * I * ((t + t + 2 : ℤ) : ℂ) * (1 - 2 * ((1 : ℕ) : ℂ)) ^ 2 /
            (2 * ((4 : ℕ) : ℂ)) + ((-(t + 1) : ℤ) : ℂ) * (2 * Real.pi * I) := by
        push_cast; ring
      rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have hsum : ∑ s ∈ Finset.Icc (1 : ℕ) (4 / 2),
        Complex.exp (-Real.pi * I * (((t + t + 2 : ℤ) : ℂ)) * (1 - 2 * (s : ℂ)) ^ 2 /
          (2 * ((4 : ℕ) : ℂ))) *
          ((Real.sin ((Real.pi - 2 * Real.pi * (s : ℝ)) / ((4 : ℕ) : ℝ)) ^ 2 : ℝ) : ℂ) =
        Complex.exp (((-Real.pi * ((t + t + 2 : ℤ) : ℝ) / 8 : ℝ) : ℂ) * I) * ((1 : ℝ) : ℂ) := by
      rw [hIcc, Finset.sum_pair (by decide), hsin1, hsin2, hexp2]
      push_cast; ring_nf
    rw [hsum, norm_sq_cexp_mul_real]; norm_num
  have hD1 : su2LargeKD 1 4 = 0 :=
    (su2LargeKC_or_su2LargeKD_eq_zero_of_even_of_odd (by decide : Odd (1 : ℤ)) 2).2 (by decide)
  have hD3 : su2LargeKD 3 4 = 0 :=
    (su2LargeKC_or_su2LargeKD_eq_zero_of_even_of_odd (by decide : Odd (3 : ℤ)) 2).2 (by decide)
  exact ⟨⟨hC 0, hD_even 0 (by decide), su2AsympEntropy_self (by norm_num)⟩,
    ⟨hC 1, hD1, su2AsympEntropy_zero_right (by norm_num)⟩,
    ⟨hC 2, hD_even 2 (by decide), su2AsympEntropy_self (by norm_num)⟩,
    ⟨hC 3, hD3, su2AsympEntropy_zero_right (by norm_num)⟩⟩

private lemma su2LargeKC_n5_formula (r : ℤ) :
    su2LargeKC r 5 = 3 / 2 + Real.cos (6 * Real.pi * ((r + 2 : ℤ) : ℝ) / 5) := by
  rw [su2LargeKC_def]
  have hIcc : Finset.Icc (1 : ℕ) ((5 - 1) / 2) = {1, 2} := by decide
  rw [hIcc, Finset.sum_pair (by decide)]
  have h1 : Real.sin (2 * Real.pi * ((1 : ℕ) : ℝ) / ((5 : ℕ) : ℝ)) ^ 2 = (5 + Real.sqrt 5) / 8 := by
    simpa [mul_one] using sin_sq_two_pi_div_five
  have h2 : Real.sin (2 * Real.pi * ((2 : ℕ) : ℝ) / ((5 : ℕ) : ℝ)) ^ 2 = (5 - Real.sqrt 5) / 8 := by
    rw [show 2 * Real.pi * ((2 : ℕ) : ℝ) / ((5 : ℕ) : ℝ) = 4 * Real.pi / 5 by norm_num; ring]
    exact sin_sq_four_pi_div_five
  have hterm :
      Complex.exp (-2 * Real.pi * I * ((r + 2 : ℤ) : ℂ) * ((1 : ℕ) : ℂ) ^ 2 / ((5 : ℕ) : ℂ)) *
          ((Real.sin (2 * Real.pi * ((1 : ℕ) : ℝ) / ((5 : ℕ) : ℝ)) ^ 2 : ℝ) : ℂ) +
        Complex.exp (-2 * Real.pi * I * ((r + 2 : ℤ) : ℂ) * ((2 : ℕ) : ℂ) ^ 2 / ((5 : ℕ) : ℂ)) *
          ((Real.sin (2 * Real.pi * ((2 : ℕ) : ℝ) / ((5 : ℕ) : ℝ)) ^ 2 : ℝ) : ℂ) =
      Complex.exp (((-2 * Real.pi * ((r + 2 : ℤ) : ℝ) / 5 : ℝ) : ℂ) * I) *
          (((5 + Real.sqrt 5) / 8 : ℝ) : ℂ) +
        Complex.exp (((-8 * Real.pi * ((r + 2 : ℤ) : ℝ) / 5 : ℝ) : ℂ) * I) *
          (((5 - Real.sqrt 5) / 8 : ℝ) : ℂ) := by
    rw [h1, h2]; congr 1 <;> congr 1 <;> congr 1 <;> push_cast <;> ring
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsum_sq : ((5 + Real.sqrt 5) / 8) ^ 2 + ((5 - Real.sqrt 5) / 8) ^ 2 = 15 / 16 := by
    linarith [show ((5 + Real.sqrt 5) / 8) ^ 2 + ((5 - Real.sqrt 5) / 8) ^ 2 =
      (25 + Real.sqrt 5 ^ 2) / 32 by ring, hsq5]
  have hprod : 2 * ((5 + Real.sqrt 5) / 8) * ((5 - Real.sqrt 5) / 8) = 5 / 8 := by
    linarith [show 2 * ((5 + Real.sqrt 5) / 8) * ((5 - Real.sqrt 5) / 8) =
      (25 - Real.sqrt 5 ^ 2) / 32 by ring, hsq5]
  rw [hterm, norm_sq_add_two_phase, hsum_sq, hprod,
    show -2 * Real.pi * ((r + 2 : ℤ) : ℝ) / 5 - -8 * Real.pi * ((r + 2 : ℤ) : ℝ) / 5 =
      6 * Real.pi * ((r + 2 : ℤ) : ℝ) / 5 by ring]
  norm_num; ring

/-- Table 1, $n = 5$ rows ($r = 0, 1, 2, 3, 4$): exact quadratic-radical values in
$\mathbb{Q}(\sqrt{5})$ and $\mathrm{EE}_{\mathrm{LP}}^{\infty} = \ln 2$. -/
theorem table1_n5 :
    (su2LargeKC 0 5 = (5 + Real.sqrt 5) / 4 ∧ su2LargeKD 0 5 = (5 + Real.sqrt 5) / 4 ∧
      su2AsympEntropy ((5 + Real.sqrt 5) / 4) ((5 + Real.sqrt 5) / 4) = Real.log 2) ∧
    (su2LargeKC 1 5 = (5 + Real.sqrt 5) / 4 ∧ su2LargeKD 1 5 = (5 + Real.sqrt 5) / 4 ∧
      su2AsympEntropy ((5 + Real.sqrt 5) / 4) ((5 + Real.sqrt 5) / 4) = Real.log 2) ∧
    (su2LargeKC 2 5 = (5 - Real.sqrt 5) / 4 ∧ su2LargeKD 2 5 = (5 - Real.sqrt 5) / 4 ∧
      su2AsympEntropy ((5 - Real.sqrt 5) / 4) ((5 - Real.sqrt 5) / 4) = Real.log 2) ∧
    (su2LargeKC 3 5 = 5 / 2 ∧ su2LargeKD 3 5 = 5 / 2 ∧
      su2AsympEntropy (5 / 2) (5 / 2) = Real.log 2) ∧
    (su2LargeKC 4 5 = (5 - Real.sqrt 5) / 4 ∧ su2LargeKD 4 5 = (5 - Real.sqrt 5) / 4 ∧
      su2AsympEntropy ((5 - Real.sqrt 5) / 4) ((5 - Real.sqrt 5) / 4) = Real.log 2) := by
  have hpos_p : 0 < (5 + Real.sqrt 5) / 4 := by positivity
  have hpos_m : 0 < (5 - Real.sqrt 5) / 4 := by
    have : Real.sqrt 5 < 5 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
    linarith
  have hcos2 : Real.cos (2 * Real.pi / 5) = (Real.sqrt 5 - 1) / 4 := by
    rw [show (2 * Real.pi / 5 : ℝ) = 2 * (Real.pi / 5) by ring, Real.cos_two_mul,
      Real.cos_pi_div_five]
    have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    linarith [show 2 * ((1 + Real.sqrt 5) / 4) ^ 2 - 1 =
      (Real.sqrt 5 ^ 2 + 2 * Real.sqrt 5 - 7) / 8 by ring]
  have hcos4 : Real.cos (4 * Real.pi / 5) = -(1 + Real.sqrt 5) / 4 := by
    rw [show (4 * Real.pi / 5 : ℝ) = Real.pi - Real.pi / 5 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_five]; ring
  have hc0 : su2LargeKC 0 5 = (5 + Real.sqrt 5) / 4 := by
    rw [su2LargeKC_n5_formula,
      show 6 * Real.pi * (((0 + 2 : ℤ) : ℝ)) / 5 = 2 * Real.pi / 5 + 2 * Real.pi by norm_num; ring,
      Real.cos_add_two_pi, hcos2]
    ring
  have hc1 : su2LargeKC 1 5 = (5 + Real.sqrt 5) / 4 := by
    rw [su2LargeKC_n5_formula,
      show 6 * Real.pi * ((1 + 2 : ℤ) : ℝ) / 5 = -(2 * Real.pi / 5) + (2 : ℕ) * (2 * Real.pi) by
        norm_num; ring,
      Real.cos_add_nat_mul_two_pi, Real.cos_neg, hcos2]
    ring
  have hc2 : su2LargeKC 2 5 = (5 - Real.sqrt 5) / 4 := by
    rw [su2LargeKC_n5_formula,
      show 6 * Real.pi * ((2 + 2 : ℤ) : ℝ) / 5 = 4 * Real.pi / 5 + (2 : ℕ) * (2 * Real.pi) by
        norm_num; ring,
      Real.cos_add_nat_mul_two_pi, hcos4]
    ring
  have hc3 : su2LargeKC 3 5 = 5 / 2 := by
    rw [su2LargeKC_n5_formula,
      show 6 * Real.pi * ((3 + 2 : ℤ) : ℝ) / 5 = 0 + (3 : ℕ) * (2 * Real.pi) by norm_num; ring,
      Real.cos_add_nat_mul_two_pi, Real.cos_zero]
    ring
  have hc4 : su2LargeKC 4 5 = (5 - Real.sqrt 5) / 4 := by
    rw [su2LargeKC_n5_formula,
      show 6 * Real.pi * ((4 + 2 : ℤ) : ℝ) / 5 = -(4 * Real.pi / 5) + (4 : ℕ) * (2 * Real.pi) by
        norm_num; ring,
      Real.cos_add_nat_mul_two_pi, Real.cos_neg, hcos4]
    ring
  have hd_eq : ∀ r : ℤ, su2LargeKD r 5 = su2LargeKC r 5 :=
    fun r ↦ (su2LargeKC_eq_su2LargeKD_of_odd r (by decide : Odd 5)).symm
  exact ⟨⟨hc0, by rw [hd_eq, hc0], su2AsympEntropy_self hpos_p⟩,
    ⟨hc1, by rw [hd_eq, hc1], su2AsympEntropy_self hpos_p⟩,
    ⟨hc2, by rw [hd_eq, hc2], su2AsympEntropy_self hpos_m⟩,
    ⟨hc3, by rw [hd_eq, hc3], su2AsympEntropy_self (by norm_num)⟩,
    ⟨hc4, by rw [hd_eq, hc4], su2AsympEntropy_self hpos_m⟩⟩

private lemma su2LargeKD_n6_formula (r : ℤ) :
    su2LargeKD r 6 =
      (4 / 3 : ℝ) * (5 / 4 + Real.cos (2 * Real.pi * ((r + 2 : ℤ) : ℝ) / 3)) := by
  rw [su2LargeKD_def]
  have hIcc : Finset.Icc (1 : ℕ) (6 / 2) = {1, 2, 3} := by decide
  have h1 : Real.sin ((Real.pi - 2 * Real.pi * ((1 : ℕ) : ℝ)) / ((6 : ℕ) : ℝ)) ^ 2 = 1 / 4 := by
    rw [show (Real.pi - 2 * Real.pi * ((1 : ℕ) : ℝ)) / ((6 : ℕ) : ℝ) = -(Real.pi / 6) by
        norm_num; ring, Real.sin_neg, Real.sin_pi_div_six, neg_sq]; norm_num
  have h2 : Real.sin ((Real.pi - 2 * Real.pi * ((2 : ℕ) : ℝ)) / ((6 : ℕ) : ℝ)) ^ 2 = 1 := by
    rw [show (Real.pi - 2 * Real.pi * ((2 : ℕ) : ℝ)) / ((6 : ℕ) : ℝ) = -(Real.pi / 2) by
        norm_num; ring, Real.sin_neg, Real.sin_pi_div_two, neg_sq, one_pow]
  have h3 : Real.sin ((Real.pi - 2 * Real.pi * ((3 : ℕ) : ℝ)) / ((6 : ℕ) : ℝ)) ^ 2 = 1 / 4 := by
    rw [show (Real.pi - 2 * Real.pi * ((3 : ℕ) : ℝ)) / ((6 : ℕ) : ℝ) = -(5 * Real.pi / 6) by
        norm_num; ring,
      show 5 * Real.pi / 6 = Real.pi - Real.pi / 6 by ring, Real.sin_neg, Real.sin_pi_sub,
      Real.sin_pi_div_six, neg_sq]; norm_num
  have hexp3 : Complex.exp (-Real.pi * I * ((r + 2 : ℤ) : ℂ) * (1 - 2 * ((3 : ℕ) : ℂ)) ^ 2 /
        (2 * ((6 : ℕ) : ℂ))) =
      Complex.exp (-Real.pi * I * ((r + 2 : ℤ) : ℂ) * (1 - 2 * ((1 : ℕ) : ℂ)) ^ 2 /
        (2 * ((6 : ℕ) : ℂ))) := by
    have harg : -Real.pi * I * ((r + 2 : ℤ) : ℂ) * (1 - 2 * ((3 : ℕ) : ℂ)) ^ 2 /
          (2 * ((6 : ℕ) : ℂ)) =
        -Real.pi * I * ((r + 2 : ℤ) : ℂ) * (1 - 2 * ((1 : ℕ) : ℂ)) ^ 2 / (2 * ((6 : ℕ) : ℂ)) +
          ((-(r + 2) : ℤ) : ℂ) * (2 * Real.pi * I) := by
      push_cast; ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hsum : ∑ s ∈ Finset.Icc (1 : ℕ) (6 / 2),
      Complex.exp (-Real.pi * I * ((r + 2 : ℤ) : ℂ) * (1 - 2 * (s : ℂ)) ^ 2 /
          (2 * ((6 : ℕ) : ℂ))) *
        ((Real.sin ((Real.pi - 2 * Real.pi * (s : ℝ)) / ((6 : ℕ) : ℝ)) ^ 2 : ℝ) : ℂ) =
      Complex.exp (((-Real.pi * ((r + 2 : ℤ) : ℝ) / 12 : ℝ) : ℂ) * I) * ((1 / 2 : ℝ) : ℂ) +
        Complex.exp (((-3 * Real.pi * ((r + 2 : ℤ) : ℝ) / 4 : ℝ) : ℂ) * I) * ((1 : ℝ) : ℂ) := by
    rw [hIcc, Finset.sum_insert (by decide), Finset.sum_pair (by decide), h1, h2, h3, hexp3]
    push_cast; ring_nf
  rw [hsum, norm_sq_add_two_phase,
    show -Real.pi * ((r + 2 : ℤ) : ℝ) / 12 - -3 * Real.pi * ((r + 2 : ℤ) : ℝ) / 4 =
      2 * Real.pi * ((r + 2 : ℤ) : ℝ) / 3 by ring]
  norm_num

/-- Table 1, $n = 6$ rows ($r = 0, 1, 2, 3, 4, 5$). Note `ln(4 / 3^(3/4)) = su2AsympEntropy 3 1`. -/
theorem table1_n6 :
    (su2LargeKC 0 6 = 3 ∧ su2LargeKD 0 6 = 1 ∧
      su2AsympEntropy 3 1 = Real.log (4 / (3 : ℝ) ^ (3 / 4 : ℝ))) ∧
    (su2LargeKC 1 6 = 0 ∧ su2LargeKD 1 6 = 3 ∧ su2AsympEntropy 0 3 = 0) ∧
    (su2LargeKC 2 6 = 3 ∧ su2LargeKD 2 6 = 1 ∧
      su2AsympEntropy 3 1 = Real.log (4 / (3 : ℝ) ^ (3 / 4 : ℝ))) ∧
    (su2LargeKC 3 6 = 0 ∧ su2LargeKD 3 6 = 1 ∧ su2AsympEntropy 0 1 = 0) ∧
    (su2LargeKC 4 6 = 3 ∧ su2LargeKD 4 6 = 3 ∧ su2AsympEntropy 3 3 = Real.log 2) ∧
    (su2LargeKC 5 6 = 0 ∧ su2LargeKD 5 6 = 1 ∧ su2AsympEntropy 0 1 = 0) := by
  have hC_even : ∀ r : ℤ, Even r → su2LargeKC r 6 = 3 := fun r hr ↦ by
    rcases hr with ⟨t, rfl⟩
    rw [su2LargeKC_def]
    have hIcc : Finset.Icc (1 : ℕ) ((6 - 1) / 2) = {1, 2} := by decide
    have h1 : Real.sin (2 * Real.pi * ((1 : ℕ) : ℝ) / ((6 : ℕ) : ℝ)) ^ 2 = 3 / 4 := by
      rw [show 2 * Real.pi * ((1 : ℕ) : ℝ) / ((6 : ℕ) : ℝ) = Real.pi / 3 by norm_num; ring,
        Real.sin_pi_div_three, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have h2 : Real.sin (2 * Real.pi * ((2 : ℕ) : ℝ) / ((6 : ℕ) : ℝ)) ^ 2 = 3 / 4 := by
      rw [show 2 * Real.pi * ((2 : ℕ) : ℝ) / ((6 : ℕ) : ℝ) = Real.pi - Real.pi / 3 by
          norm_num; ring, Real.sin_pi_sub, Real.sin_pi_div_three, div_pow,
        Real.sq_sqrt (by norm_num)]; norm_num
    have hexp2 : Complex.exp (-2 * Real.pi * I * (((t + t + 2 : ℤ) : ℂ)) * ((2 : ℕ) : ℂ) ^ 2 /
          ((6 : ℕ) : ℂ)) =
        Complex.exp (-2 * Real.pi * I * (((t + t + 2 : ℤ) : ℂ)) * ((1 : ℕ) : ℂ) ^ 2 /
          ((6 : ℕ) : ℂ)) := by
      have harg : -2 * Real.pi * I * ((t + t + 2 : ℤ) : ℂ) * ((2 : ℕ) : ℂ) ^ 2 / ((6 : ℕ) : ℂ) =
          -2 * Real.pi * I * ((t + t + 2 : ℤ) : ℂ) * ((1 : ℕ) : ℂ) ^ 2 / ((6 : ℕ) : ℂ) +
            ((-(t + 1) : ℤ) : ℂ) * (2 * Real.pi * I) := by
        push_cast; ring
      rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have hsum : ∑ s ∈ Finset.Icc (1 : ℕ) ((6 - 1) / 2),
        Complex.exp (-2 * Real.pi * I * (((t + t + 2 : ℤ) : ℂ)) * (s : ℂ) ^ 2 / ((6 : ℕ) : ℂ)) *
          ((Real.sin (2 * Real.pi * (s : ℝ) / ((6 : ℕ) : ℝ)) ^ 2 : ℝ) : ℂ) =
        Complex.exp (((-Real.pi * ((t + t + 2 : ℤ) : ℝ) / 3 : ℝ) : ℂ) * I) *
          (((3 / 2 : ℝ) : ℂ)) := by
      rw [hIcc, Finset.sum_pair (by decide), h1, h2, hexp2]
      push_cast; ring_nf
    rw [hsum, norm_sq_cexp_mul_real]; norm_num
  have hC_odd : ∀ r : ℤ, Odd r → su2LargeKC r 6 = 0 := fun r hr ↦
    (su2LargeKC_or_su2LargeKD_eq_zero_of_even_of_odd hr 3).1 (by decide)
  have hcos_2pi_3 : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
    rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
  have hD0 : su2LargeKD 0 6 = 1 := by
    rw [su2LargeKD_n6_formula,
      show 2 * Real.pi * ((0 + 2 : ℤ) : ℝ) / 3 = -(2 * Real.pi / 3) + 2 * Real.pi by
        norm_num; ring,
      Real.cos_add_two_pi, Real.cos_neg, hcos_2pi_3]; norm_num
  have hD1 : su2LargeKD 1 6 = 3 := by
    rw [su2LargeKD_n6_formula,
      show 2 * Real.pi * ((1 + 2 : ℤ) : ℝ) / 3 = 2 * Real.pi by norm_num,
      Real.cos_two_pi]; norm_num
  have hD2 : su2LargeKD 2 6 = 1 := by
    rw [su2LargeKD_n6_formula,
      show 2 * Real.pi * ((2 + 2 : ℤ) : ℝ) / 3 = 2 * Real.pi / 3 + 2 * Real.pi by
        norm_num; ring,
      Real.cos_add_two_pi, hcos_2pi_3]; norm_num
  have hD3 : su2LargeKD 3 6 = 1 := by
    rw [su2LargeKD_n6_formula,
      show 2 * Real.pi * ((3 + 2 : ℤ) : ℝ) / 3 = -(2 * Real.pi / 3) + (2 : ℕ) * (2 * Real.pi) by
        norm_num; ring,
      Real.cos_add_nat_mul_two_pi, Real.cos_neg, hcos_2pi_3]; norm_num
  have hD4 : su2LargeKD 4 6 = 3 := by
    rw [su2LargeKD_n6_formula,
      show 2 * Real.pi * ((4 + 2 : ℤ) : ℝ) / 3 = 0 + (2 : ℕ) * (2 * Real.pi) by norm_num; ring,
      Real.cos_add_nat_mul_two_pi, Real.cos_zero]; norm_num
  have hD5 : su2LargeKD 5 6 = 1 := by
    rw [su2LargeKD_n6_formula,
      show 2 * Real.pi * ((5 + 2 : ℤ) : ℝ) / 3 = 2 * Real.pi / 3 + (2 : ℕ) * (2 * Real.pi) by
        norm_num; ring,
      Real.cos_add_nat_mul_two_pi, hcos_2pi_3]; norm_num
  have h31 : su2AsympEntropy 3 1 = Real.log (4 / (3 : ℝ) ^ (3 / 4 : ℝ)) := by
    rw [su2AsympEntropy_def, Real.log_div (by norm_num) (by positivity),
      Real.log_rpow (by norm_num : (0 : ℝ) < 3), Real.log_one]
    norm_num; ring
  exact ⟨⟨hC_even 0 (by decide), hD0, h31⟩,
    ⟨hC_odd 1 (by decide), hD1, su2AsympEntropy_zero_left (by norm_num)⟩,
    ⟨hC_even 2 (by decide), hD2, h31⟩,
    ⟨hC_odd 3 (by decide), hD3, su2AsympEntropy_zero_left (by norm_num)⟩,
    ⟨hC_even 4 (by decide), hD4, su2AsympEntropy_self (by norm_num)⟩,
    ⟨hC_odd 5 (by decide), hD5, su2AsympEntropy_zero_left (by norm_num)⟩⟩

end Papers.arxiv_2601_00406

end
