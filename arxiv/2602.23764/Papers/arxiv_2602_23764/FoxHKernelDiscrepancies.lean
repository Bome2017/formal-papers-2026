module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Snehasis Bera, Sourav Das, Abhijit
   Banerjee, "A new class of coherent states involving Fox-Wright functions and their
   generalization in the bicomplex framework", arXiv:2602.23764 (v1),
   https://arxiv.org/abs/2602.23764. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_23764.FoxHKernel

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Genuine-Carrier Section 2 Discrepancy Counterexamples

This module formalizes four machine-checked counterexamples documenting printed discrepancies in
Section 2 of Bera, Das, and Banerjee (`arXiv:2602.23764v1`), under standard Lean axioms:

1. `inner_foxWrightCoherentState_ne_printed_xd6` (`\label{eq:xd6}`, `main.tex` line 154):
   refutes the printed overlap denominator $\sqrt{\mathcal{N}^{(p,q)}(|z'|)}$ (in place of
   $\sqrt{\mathcal{N}^{(p,q)}(|z'|^2)}$) on `FockSpace` at $p = q = 1$,
   $a_1 = b_1 = A_1 = B_1 = 1$, $z = 0$, $z' = 2$.
2. `exists_foxWrightDiscreteWeight_neg_under_standing_assumptions` (`main.tex` lines 237–239):
   refutes universal positivity $W(|z|^2) > 0$ under $a_l, b_r, A_l, B_r > 0$ and $\Delta > 0$ via
   `Hypergeometric.exists_pos_foxHReal_re_neg_upperEmpty_witness` at $p = q = 1$,
   $a_1 = 1/4, b_1 = 2, A_1 = B_1 = 1$.
3. `not_exists_nonneg_moment_density_one_one`: proves non-existence of any non-negative radial
   moment density $w \ge 0$ satisfying `\label{eq:s9d}` at $p = q = 1$,
   $a_1 = 1/4, b_1 = 2, A_1 = B_1 = 1$, because
   $\rho^{(1,1)}(2) - 8\rho^{(1,1)}(1) + 16\rho^{(1,1)}(0) = -48/5 < 0$.
4. `continuous_resolution_of_unity_printed_angular_ne_witness` (`main.tex` lines 274–278):
   refutes the printed angular integration domain $0 < \theta < 2\pi$ (in place of $\theta \in
   \mathbb{R}$) for continuous-spectrum coherent states on `ContFockSpace` at $p = q = 1$,
   $a_1 = b_1 = A_1 = B_1 = 1$ using $\phi = \mathbf{1}_{(0, 1/4)}$ and
   $\psi = \mathbf{1}_{(1/4, 1/2)}$.

## Source correspondence

- `main.tex`: `\label{eq:xd6}` (line 154), lines 237–239,
  `\label{eq:s9d}` (line 232), and lines 274–278.
-/

public section

noncomputable section

open Complex Real Filter Set Topology MeasureTheory
open scoped BigOperators Nat ComplexOrder ENNReal

namespace Papers.arxiv_2602_23764

private abbrev toCVecD {n : ℕ} (v : Fin n → ℝ) : Fin n → ℂ := fun i ↦ (v i : ℂ)

private lemma complex_sqrt_ofReal_nn {x : ℝ} (hx : 0 ≤ x) :
    Complex.sqrt (x : ℂ) = (Real.sqrt x : ℂ) := by
  rw [Complex.sqrt_of_nonneg (by simpa using hx), Complex.ofReal_re]

private lemma gamma_real_ne_zero {x : ℝ} (hx : 0 < x) : Complex.Gamma (x : ℂ) ≠ 0 := by
  rw [Complex.Gamma_ofReal]; exact Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos hx).ne'

private lemma gamma_one_fourth_add (k : ℕ) :
    Real.Gamma (1 / 4 + k) = (∏ i ∈ Finset.range k, (1 / 4 + (i : ℝ))) * Real.Gamma (1 / 4) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, ← add_assoc, Real.Gamma_add_one (by positivity), ih,
      Finset.prod_range_succ]; ring

private lemma rho_one_fourth_two (k : ℕ) :
    foxWrightParamRho ![(1 / 4 : ℂ)] ![(1 : ℝ)] ![(2 : ℂ)] ![(1 : ℝ)] k =
      ((k.factorial * (k + 1).factorial : ℕ) : ℝ) /
        ((∏ i ∈ Finset.range k, (1 / 4 + (i : ℝ))) : ℝ) := by
  rw [foxWrightParamRho_def]
  simp only [Fin.prod_univ_one, Matrix.cons_val_zero, ofReal_one, mul_one]
  have h14 : (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) := by norm_num
  have h2 : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
  have hG14 : Real.Gamma (1 / 4) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  rw [h14, h2, show ((k : ℂ) + 1) = (((k + 1 : ℕ) : ℝ) : ℂ) by push_cast; ring,
    show ((2 : ℝ) : ℂ) + ((k : ℕ) : ℂ) = (((k + 2 : ℕ) : ℝ) : ℂ) by push_cast; ring,
    show ((1 / 4 : ℝ) : ℂ) + ((k : ℕ) : ℂ) = ((1 / 4 + k : ℝ) : ℂ) by push_cast; ring,
    Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
    Complex.Gamma_ofReal, ← ofReal_div, ← ofReal_div, ← ofReal_mul, ← ofReal_mul]
  rw [Nat.cast_succ k, Real.Gamma_nat_eq_factorial, Real.Gamma_two,
    show ((k + 2 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) + 1 by push_cast; ring,
    Real.Gamma_nat_eq_factorial, gamma_one_fourth_add]
  push_cast; field_simp [hG14]

/-- **Counterexample to Printed Overlap Denominator (`\label{eq:xd6}`, `main.tex` line 154)**:
at $p = q = 1$, $a_1 = b_1 = A_1 = B_1 = 1$ ($\Delta = 1 > 0$), for $z = 0$ and $z' = 2$,
$\langle 0 | 2 \rangle_{\ell^2(\mathbb{N})} = e^{-2} \neq e^{-1}$. -/
theorem inner_foxWrightCoherentState_ne_printed_xd6 :
    let a : Fin 1 → ℝ := ![1]
    let A : Fin 1 → ℝ := ![1]
    let b : Fin 1 → ℝ := ![1]
    let B : Fin 1 → ℝ := ![1]
    let z : ℂ := 0
    let z' : ℂ := 2
    (∀ l, 0 < a l) ∧ (∀ j, 0 < b j) ∧ (∀ l, 0 < A l) ∧ (∀ j, 0 < B j) ∧
      0 < foxWrightDelta A B ∧
      inner ℂ (foxWrightCoherentState (fun l ↦ (a l : ℂ)) A (fun j ↦ (b j : ℂ)) B z)
          (foxWrightCoherentState (fun l ↦ (a l : ℂ)) A (fun j ↦ (b j : ℂ)) B z') ≠
        foxWrightNormFactor (fun l ↦ (a l : ℂ)) A (fun j ↦ (b j : ℂ)) B (star z * z') /
          (Complex.sqrt (foxWrightNormFactor (fun l ↦ (a l : ℂ)) A (fun j ↦ (b j : ℂ)) B
            ((‖z‖ ^ 2 : ℝ) : ℂ)) *
          Complex.sqrt (foxWrightNormFactor (fun l ↦ (a l : ℂ)) A (fun j ↦ (b j : ℂ)) B
            (‖z'‖ : ℂ))) := by
  dsimp only
  have ha : ∀ l : Fin 1, 0 < (![(1 : ℝ)] l) := fun l ↦ by fin_cases l; norm_num
  have hΔ : 0 < foxWrightDelta ![(1 : ℝ)] ![(1 : ℝ)] := by rw [foxWrightDelta_def]; simp
  refine ⟨ha, ha, ha, ha, hΔ, ?_⟩
  have hN_exp : ∀ ζ : ℂ,
      foxWrightNormFactor (fun l : Fin 1 ↦ ((![(1 : ℝ)] l : ℝ) : ℂ)) ![(1 : ℝ)]
        (fun j : Fin 1 ↦ ((![(1 : ℝ)] j : ℝ) : ℂ)) ![(1 : ℝ)] ζ = Complex.exp ζ := fun ζ ↦ by
    rw [foxWrightNormFactor_def]
    simp only [Fin.prod_univ_one, Matrix.cons_val_zero, ofReal_one, Complex.Gamma_one,
      div_self one_ne_zero, one_mul, foxWright_def, Complex.exp_eq_exp_ℂ,
      NormedSpace.exp_eq_tsum_div]
    refine tsum_congr fun k ↦ ?_
    simp only [foxWrightTerm_def, Fin.prod_univ_one, Matrix.cons_val_zero, ofReal_one, mul_one]
    have hne : Complex.Gamma (1 + (k : ℂ)) ≠ 0 := by
      rw [add_comm, Complex.Gamma_nat_eq_factorial]
      exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    rw [div_self hne, one_mul]
  have hnum := foxWrightNumerNonPole_of_pos ha ha; have hden := foxWrightDenomNonPole_of_pos ha ha
  have hsum0 := (summable_norm_foxWrightTerm_of_delta_pos ha ha hnum hden hΔ
    ((‖(0 : ℂ)‖ ^ 2 : ℝ) : ℂ)).of_norm
  have hsum2 := (summable_norm_foxWrightTerm_of_delta_pos ha ha hnum hden hΔ
    ((‖(2 : ℂ)‖ ^ 2 : ℝ) : ℂ)).of_norm
  rw [inner_foxWrightCoherentState ha ha ha ha 0 2 hsum0 hsum2]
  simp only [star_zero, zero_mul, norm_zero, ne_eq, Complex.norm_ofNat, hN_exp, Complex.exp_zero]
  have hs0 : Complex.sqrt (Complex.exp ((0 ^ 2 : ℝ) : ℂ)) = 1 := by
    rw [show ((0 ^ 2 : ℝ) : ℂ) = ((0 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_exp, Real.exp_zero,
      complex_sqrt_ofReal_nn zero_le_one, Real.sqrt_one, ofReal_one]
  have hs4 : Complex.sqrt (Complex.exp ((2 ^ 2 : ℝ) : ℂ)) = (Real.exp 2 : ℂ) := by
    rw [← Complex.ofReal_exp, complex_sqrt_ofReal_nn (Real.exp_pos _).le,
      show (2 ^ 2 : ℝ) = 2 + 2 by norm_num, Real.exp_add, Real.sqrt_mul_self (Real.exp_pos 2).le]
  have hs2 : Complex.sqrt (Complex.exp ((2 : ℝ) : ℂ)) = (Real.exp 1 : ℂ) := by
    rw [← Complex.ofReal_exp, complex_sqrt_ofReal_nn (Real.exp_pos _).le,
      show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add, Real.sqrt_mul_self (Real.exp_pos 1).le]
  rw [hs0, one_mul, one_mul, hs4, hs2]
  intro heq; have hre := congrArg Complex.re heq
  rw [one_div, one_div, ← ofReal_inv, ← ofReal_inv, Complex.ofReal_re, Complex.ofReal_re,
    ← Real.exp_neg, ← Real.exp_neg, Real.exp_eq_exp] at hre
  norm_num at hre

/-- **Counterexample to Universal Positivity of $W(r)$ (`main.tex` lines 237–239)**:
at $p = q = 1$, $a_1 = 1/4 > 0$, $b_1 = 2 > 0$, $A_1 = B_1 = 1 > 0$ ($\Delta = 1 > 0$), all
standing assumptions of Section 2 hold, yet `foxWrightDiscreteWeight ![1/4] ![1] ![2] ![1]`
takes strictly negative values on `(0, ∞)`. -/
theorem exists_foxWrightDiscreteWeight_neg_under_standing_assumptions :
    let a : Fin 1 → ℝ := ![1 / 4]
    let A : Fin 1 → ℝ := ![1]
    let b : Fin 1 → ℝ := ![2]
    let B : Fin 1 → ℝ := ![1]
    (∀ l, 0 < a l) ∧ (∀ j, 0 < b j) ∧ (∀ l, 0 < A l) ∧ (∀ j, 0 < B j) ∧
      0 < foxWrightDelta A B ∧
      ∃ r > 0, foxWrightDiscreteWeight a A b B r < 0 := by
  dsimp only
  have ha : ∀ l : Fin 1, 0 < (![(1 / 4 : ℝ)] l) := fun l ↦ by fin_cases l; norm_num
  have hb : ∀ j : Fin 1, 0 < (![(2 : ℝ)] j) := fun j ↦ by fin_cases j; norm_num
  have h1 : ∀ l : Fin 1, 0 < (![(1 : ℝ)] l) := fun l ↦ by fin_cases l; norm_num
  have hΔ : 0 < foxWrightDelta ![(1 : ℝ)] ![(1 : ℝ)] := by rw [foxWrightDelta_def]; simp
  refine ⟨ha, hb, h1, h1, hΔ, ?_⟩
  have hc : 0 < foxWrightKernelAbscissa ![(2 : ℝ)] ![(1 : ℝ)] := by
    have hnn : 0 ≤ foxWrightPoleBound ![(2 : ℝ)] ![(1 : ℝ)] := by
      rw [foxWrightPoleBound_def, Finset.le_fold_max]; exact Or.inl le_rfl
    rw [foxWrightKernelAbscissa_def]; linarith
  obtain ⟨r, hr_pos, hr_neg⟩ := Hypergeometric.exists_pos_foxHReal_re_neg_upperEmpty_witness hc
  refine ⟨r, hr_pos, ?_⟩
  have hnum := foxWrightNumerNonPole_of_pos ha h1; have hden := foxWrightDenomNonPole_of_pos hb h1
  have hsum := (summable_norm_foxWrightTerm_of_delta_pos h1 h1 hnum hden hΔ (r : ℂ)).of_norm
  obtain ⟨N, hN_pos, hN⟩ := foxWrightNormFactor_real_pos ha hb h1 h1 hr_pos.le hsum
  have hfw_pos : 0 < (foxWright (fun l ↦ ((![(1 / 4 : ℝ)] l : ℝ) : ℂ)) ![(1 : ℝ)]
      (fun j ↦ ((![(2 : ℝ)] j : ℝ) : ℂ)) ![(1 : ℝ)] (r : ℂ)).re := by
    rw [foxWrightNormFactor_def, Fin.prod_univ_one, Fin.prod_univ_one, Matrix.cons_val_zero,
      Matrix.cons_val_zero] at hN
    have hG14 : (Real.Gamma (1 / 4) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have hG2 : (Real.Gamma 2 : ℂ) ≠ 0 := by rw [Real.Gamma_two]; norm_num
    have hfw : foxWright (fun l ↦ ((![(1 / 4 : ℝ)] l : ℝ) : ℂ)) ![(1 : ℝ)]
        (fun j ↦ ((![(2 : ℝ)] j : ℝ) : ℂ)) ![(1 : ℝ)] (r : ℂ) =
        ((N * Real.Gamma (1 / 4) / Real.Gamma 2 : ℝ) : ℂ) := by
      rw [Complex.Gamma_ofReal, Complex.Gamma_ofReal] at hN
      rw [ofReal_div, ofReal_mul]
      field_simp [hG14, hG2] at hN ⊢
      linear_combination hN
    rw [hfw, Complex.ofReal_re]
    exact div_pos (mul_pos hN_pos (Real.Gamma_pos_of_pos (by norm_num)))
      (Real.Gamma_pos_of_pos (by norm_num))
  rw [foxWrightDiscreteWeight_apply]
  have hker_eq : foxWrightHKernel ![(1 / 4 : ℝ)] ![(1 : ℝ)] ![(2 : ℝ)] ![(1 : ℝ)] r =
      (Hypergeometric.foxHReal 2 0 ![(-3 / 4 : ℂ)] ![(1 : ℝ)] ![(0 : ℂ), 1] ![(1 : ℝ), 1]
        (foxWrightKernelAbscissa ![(2 : ℝ)] ![(1 : ℝ)]) r).re := by
    rw [foxWrightHKernel_apply]
    have hpa : (fun l : Fin 1 ↦ ((![(1 / 4 : ℝ)] l - ![(1 : ℝ)] l : ℝ) : ℂ)) =
        ![(-3 / 4 : ℂ)] := by ext l; fin_cases l; norm_num
    have hpb : (Fin.cons 0 (fun j : Fin 1 ↦ ((![(2 : ℝ)] j - ![(1 : ℝ)] j : ℝ) : ℂ)) :
        Fin 2 → ℂ) = ![(0 : ℂ), 1] := by ext j; fin_cases j <;> norm_num
    have hpB : (Fin.cons 1 ![(1 : ℝ)] : Fin 2 → ℝ) = ![(1 : ℝ), 1] := by
      ext j; fin_cases j <;> norm_num
    rw [hpa, hpb, hpB]
  rw [hker_eq]
  exact mul_neg_of_pos_of_neg hfw_pos hr_neg

/-- **Non-Existence of Any Non-Negative Moment Density at $a_1 = 1/4, b_1 = 2, A_1 = B_1 = 1$**:
there is no `w : ℝ → ℝ` non-negative on `(0, ∞)` satisfying `\label{eq:s9d}` at
$p = q = 1, a_1 = 1/4, b_1 = 2, A_1 = B_1 = 1$. -/
theorem not_exists_nonneg_moment_density_one_one :
    ¬ ∃ w : ℝ → ℝ, (∀ r > 0, 0 ≤ w r) ∧
      ∀ k : ℕ, (∫ r : ℝ in Set.Ioi 0, (w r : ℂ) * (r : ℂ) ^ k) =
        foxWrightParamRho ![(1 / 4 : ℂ)] ![(1 : ℝ)] ![(2 : ℂ)] ![(1 : ℝ)] k := by
  rintro ⟨w, hw_nn, hw⟩
  have hrho0 : foxWrightParamRho ![(1 / 4 : ℂ)] ![(1 : ℝ)] ![(2 : ℂ)] ![(1 : ℝ)] 0 = 1 := by
    rw [rho_one_fourth_two]; norm_num
  have hrho1 : foxWrightParamRho ![(1 / 4 : ℂ)] ![(1 : ℝ)] ![(2 : ℂ)] ![(1 : ℝ)] 1 = 8 := by
    rw [rho_one_fourth_two, Finset.prod_range_one]; norm_num
  have hrho2 : foxWrightParamRho ![(1 / 4 : ℂ)] ![(1 : ℝ)] ![(2 : ℂ)] ![(1 : ℝ)] 2 = 192 / 5 := by
    rw [rho_one_fourth_two, Finset.prod_range_succ, Finset.prod_range_one]; norm_num
  have hint (k : ℕ)
      (hk : foxWrightParamRho ![(1 / 4 : ℂ)] ![(1 : ℝ)] ![(2 : ℂ)] ![(1 : ℝ)] k ≠ 0) :
      Integrable (fun r : ℝ ↦ (w r : ℂ) * (r : ℂ) ^ k) contMeasure := by
    by_contra hnot; have h0 := hw k; rw [integral_undef hnot] at h0; exact hk h0.symm
  have hi0 := hint 0 (by rw [hrho0]; norm_num); have hi1 := hint 1 (by rw [hrho1]; norm_num)
  have hi2 := hint 2 (by rw [hrho2]; norm_num)
  set Q : ℝ → ℂ := fun r ↦ (w r : ℂ) * (r : ℂ) ^ 2 - (8 : ℂ) * ((w r : ℂ) * (r : ℂ) ^ 1) +
    (16 : ℂ) * ((w r : ℂ) * (r : ℂ) ^ 0)
  have hQ_int : Integrable Q contMeasure :=
    (hi2.sub (hi1.const_mul (8 : ℂ))).add (hi0.const_mul (16 : ℂ))
  have hQ_eq : ∀ r : ℝ, (Q r).re = w r * (r - 4) ^ 2 := fun r ↦ by
    dsimp only [Q]; rw [pow_zero, pow_one, ← ofReal_pow]
    simp only [mul_one, add_re, sub_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero,
      re_ofNat, im_ofNat]; ring
  have hQ_nn : 0 ≤ ∫ r : ℝ in Set.Ioi 0, (Q r).re := by
    rw [setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ hQ_eq r]
    exact setIntegral_nonneg measurableSet_Ioi fun r hr ↦ mul_nonneg (hw_nn r hr) (sq_nonneg _)
  have hQ_val : ∫ r : ℝ in Set.Ioi 0, Q r = (-48 / 5 : ℂ) := by
    have h12 := integral_sub hi2 (hi1.const_mul (8 : ℂ))
    have h123 := integral_add (hi2.sub (hi1.const_mul (8 : ℂ))) (hi0.const_mul (16 : ℂ))
    dsimp only [Pi.add_apply, Pi.sub_apply] at h12 h123
    change ∫ r : ℝ in Set.Ioi 0,
      ((w r : ℂ) * (r : ℂ) ^ 2 - (8 : ℂ) * ((w r : ℂ) * (r : ℂ) ^ 1)) +
      (16 : ℂ) * ((w r : ℂ) * (r : ℂ) ^ 0) = _
    rw [h123, h12, integral_const_mul, integral_const_mul, hw 2, hw 1, hw 0, hrho2, hrho1, hrho0]
    norm_num
  have hcomm := Complex.reCLM.integral_comp_comm hQ_int
  change (∫ r : ℝ in Set.Ioi 0, (Q r).re) = (∫ r : ℝ in Set.Ioi 0, Q r).re at hcomm
  rw [hcomm, hQ_val] at hQ_nn; norm_num at hQ_nn

private noncomputable def balG (r E : ℝ) : ℝ := r ^ (E / 2) / Real.sqrt (Real.Gamma (E + 1))

private noncomputable def balHc (r E E' θ : ℝ) : ℂ :=
  ((balG r E * balG r E' : ℝ) : ℂ) * Complex.exp (((E : ℂ) - (E' : ℂ)) * (θ : ℂ) * Complex.I)

private def balT : Set (ℝ × ℝ × ℝ) :=
  Set.Icc 0 (2 * Real.pi) ×ˢ (Set.Icc 0 (1 / 4) ×ˢ Set.Icc (1 / 4) (1 / 2))

private def balS : Set (ℝ × ℝ × ℝ) :=
  Set.Ioc 0 (2 * Real.pi) ×ˢ (Set.Ioc 0 (1 / 4) ×ˢ Set.Ioc (1 / 4) (1 / 2))

private lemma balS_subset_balT : balS ⊆ balT := Set.prod_mono Set.Ioc_subset_Icc_self
  (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)

private lemma balG_pos {r E : ℝ} (hr : 0 < r) (hE : 0 ≤ E) : 0 < balG r E :=
  div_pos (Real.rpow_pos_of_pos hr _) (Real.sqrt_pos.mpr (Real.Gamma_pos_of_pos (by linarith)))

private lemma continuousAt_gamma_add_one {E : ℝ} (hE : 0 ≤ E) :
    ContinuousAt (fun x : ℝ ↦ Real.Gamma (x + 1)) E :=
  ContinuousAt.comp (f := fun x : ℝ ↦ x + 1) (g := Real.Gamma)
    (Real.differentiableAt_Gamma fun m _ ↦ by
      linarith [hE, Nat.cast_nonneg (α := ℝ) m]).continuousAt
    (continuousAt_id.add continuousAt_const)

private lemma continuousOn_balG {r : ℝ} (hr : 0 < r) :
    ContinuousOn (balG r) (Set.Icc (0 : ℝ) (1 / 2)) :=
  (ContinuousOn.rpow continuousOn_const (continuousOn_id.div_const 2) fun _ _ ↦ Or.inl hr.ne').div
    (ContinuousOn.sqrt fun _ hE ↦ (continuousAt_gamma_add_one hE.1).continuousWithinAt)
    fun _ hE ↦ (Real.sqrt_pos.mpr (Real.Gamma_pos_of_pos (by linarith [hE.1]))).ne'

private lemma volume_restrict_balS :
    volume.restrict balS = (volume.restrict (Set.Ioc 0 (2 * Real.pi))).prod
      ((volume.restrict (Set.Ioc 0 (1 / 4))).prod (volume.restrict (Set.Ioc (1 / 4) (1 / 2)))) := by
  rw [balS, Measure.volume_eq_prod ℝ (ℝ × ℝ), Measure.volume_eq_prod ℝ ℝ,
    Measure.prod_restrict, Measure.prod_restrict]

private lemma continuousOn_balHc {r : ℝ} (hr : 0 < r) :
    ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ balHc r q.2.1 q.2.2 q.1) balT :=
  (Complex.continuous_ofReal.comp_continuousOn
    (((continuousOn_balG hr).comp (continuous_fst.comp continuous_snd).continuousOn
        fun (_ : ℝ × ℝ × ℝ) (hq : _ ∈ balT) ↦ ⟨hq.2.1.1, hq.2.1.2.trans (by norm_num)⟩).mul
      ((continuousOn_balG hr).comp (continuous_snd.comp continuous_snd).continuousOn
        fun (_ : ℝ × ℝ × ℝ) (hq : _ ∈ balT) ↦
          ⟨(by norm_num : (0 : ℝ) ≤ 1 / 4).trans hq.2.2.1, hq.2.2.2⟩))).mul
    (Complex.continuous_exp.comp (((Complex.continuous_ofReal.comp
      (continuous_fst.comp continuous_snd)).sub (Complex.continuous_ofReal.comp
      (continuous_snd.comp continuous_snd))).mul
      (Complex.continuous_ofReal.comp continuous_fst) |>.mul continuous_const)).continuousOn

private lemma contLogFun_one_one_eq {r : ℝ} (hr : 0 < r) (θ : ℝ) {Nr : ℝ} (hNr_pos : 0 < Nr)
    (hNr : fwGenNuFun (toCVecD ![(1 : ℝ)]) ![(1 : ℝ)] (toCVecD ![(1 : ℝ)]) ![(1 : ℝ)] (r : ℂ) =
      (Nr : ℂ)) {E : ℝ} (hE : 0 < E) :
    foxWrightContLogFun (toCVecD ![(1 : ℝ)]) ![(1 : ℝ)] (toCVecD ![(1 : ℝ)]) ![(1 : ℝ)] r θ E =
      (Real.sqrt Nr : ℂ)⁻¹ * ((balG r E : ℂ) * Complex.exp ((E : ℂ) * (θ : ℂ) * Complex.I)) := by
  have hρ : foxWrightContParamRho (toCVecD ![(1 : ℝ)]) ![(1 : ℝ)]
      (toCVecD ![(1 : ℝ)]) ![(1 : ℝ)] E = (Real.Gamma (E + 1) : ℂ) := by
    rw [foxWrightContParamRho_def]; dsimp only [toCVecD]
    simp only [Fin.prod_univ_one, Matrix.cons_val_zero, ofReal_one, mul_one]
    have hg : Complex.Gamma (1 + (E : ℂ)) ≠ 0 :=
      Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
    rw [Complex.Gamma_one, div_self one_ne_zero, mul_one, div_self hg, mul_one,
      ← Complex.Gamma_ofReal, ofReal_add, ofReal_one]
  have hrpow : (Real.sqrt r : ℂ) ^ (E : ℂ) = ((r ^ (E / 2) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_cpow (Real.sqrt_nonneg r) E, Real.sqrt_eq_rpow, ← Real.rpow_mul hr.le]
    congr 1; ring_nf
  rw [foxWrightContLogFun_def, hNr, complex_sqrt_ofReal_nn hNr_pos.le, hrpow, hρ,
    complex_sqrt_ofReal_nn (Real.Gamma_pos_of_pos (by linarith)).le, balG, ofReal_div]
  ring

private lemma contLogFun_one_one_memLp {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    MemLp (foxWrightContLogFun (toCVecD ![(1 : ℝ)]) ![(1 : ℝ)]
      (toCVecD ![(1 : ℝ)]) ![(1 : ℝ)] r θ) 2 contMeasure := by
  have h1 : ∀ l : Fin 1, (0 : ℝ) < ![(1 : ℝ)] l := fun l ↦ by fin_cases l; norm_num
  have hΔ : 0 < foxWrightDelta ![(1 : ℝ)] ![(1 : ℝ)] := by rw [foxWrightDelta_def]; simp
  obtain ⟨Nr, hNr_pos, hNr⟩ := fwGenNuFun_real_pos h1 h1 h1 h1 hΔ hr
  have hae : foxWrightContLogFun (toCVecD ![(1 : ℝ)]) ![(1 : ℝ)]
      (toCVecD ![(1 : ℝ)]) ![(1 : ℝ)] r θ =ᵐ[contMeasure] fun E : ℝ ↦ (Real.sqrt Nr : ℂ)⁻¹ *
        ((balG r E : ℂ) * Complex.exp ((E : ℂ) * (θ : ℂ) * Complex.I)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with E hE
    exact contLogFun_one_one_eq hr θ hNr_pos hNr (Set.mem_Ioi.mp hE)
  rw [memLp_two_iff_integrable_sq_norm]
  · refine ((integrableOn_fwContRealIntegrand_of_delta_pos h1 h1 h1 h1 hΔ hr).const_mul
      ((Real.sqrt Nr)⁻¹ ^ 2)).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with E hE
    have hE_pos : 0 < E := Set.mem_Ioi.mp hE
    rw [contLogFun_one_one_eq hr θ hNr_pos hNr hE_pos]
    have hexp : ‖Complex.exp ((E : ℂ) * (θ : ℂ) * Complex.I)‖ = 1 := by
      rw [show (E : ℂ) * (θ : ℂ) * Complex.I = ((E * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    have hG_pos : 0 < Real.Gamma (E + 1) := Real.Gamma_pos_of_pos (by linarith)
    have hr2 : (r ^ (E / 2)) ^ 2 = r ^ E := by
      rw [← Real.rpow_natCast (r ^ (E / 2)) 2, ← Real.rpow_mul hr.le]; congr 1; norm_num
    have hfw : fwContRealIntegrand ![(1 : ℝ)] ![(1 : ℝ)] ![(1 : ℝ)] ![(1 : ℝ)] r E =
        r ^ E / Real.Gamma (E + 1) := by
      rw [fwContRealIntegrand_def]; simp [Real.Gamma_one, add_comm 1 E, div_self hG_pos.ne']
    have hNr_n : ‖(Real.sqrt Nr : ℂ)⁻¹‖ ^ 2 = (Real.sqrt Nr)⁻¹ ^ 2 := by
      rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg Nr)]
    simp only [balG, norm_mul, hNr_n, Complex.norm_real, hexp, mul_one, mul_pow,
      Real.norm_eq_abs, div_pow, abs_div, abs_of_pos (Real.rpow_pos_of_pos hr _),
      abs_of_pos (Real.sqrt_pos.mpr hG_pos), Real.sq_sqrt hG_pos.le, hr2, hfw]
  · refine (ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi).congr hae.symm
    have hpow_cont : ContinuousOn (fun E : ℝ ↦ r ^ (E / 2)) (Set.Ioi 0) :=
      fun E _ ↦ ((Real.continuousAt_const_rpow hr.ne').comp
        (continuousAt_id.div_const 2)).continuousWithinAt
    refine continuousOn_const.mul ((Complex.continuous_ofReal.comp_continuousOn
      (hpow_cont.div (ContinuousOn.sqrt fun _ hE ↦
          (continuousAt_gamma_add_one (Set.mem_Ioi.mp hE).le).continuousWithinAt)
        fun _ hE ↦ (Real.sqrt_pos.mpr (Real.Gamma_pos_of_pos (by
          linarith [Set.mem_Ioi.mp hE]))).ne')).mul
      (Complex.continuous_exp.comp ((Complex.continuous_ofReal.mul continuous_const).mul
        continuous_const)).continuousOn)

private lemma inner_indicator_contLogState {I : Set ℝ} (hI : MeasurableSet I)
    (hI0 : I ⊆ Set.Ioi 0) (hμ : contMeasure I ≠ ⊤) {r Nr : ℝ} (θ : ℝ)
    (hstate : (foxWrightContLogState (toCVecD ![(1 : ℝ)]) ![(1 : ℝ)]
      (toCVecD ![(1 : ℝ)]) ![(1 : ℝ)] r θ : ℝ → ℂ) =ᵐ[contMeasure] fun E : ℝ ↦
      (Real.sqrt Nr : ℂ)⁻¹ * ((balG r E : ℂ) * Complex.exp ((E : ℂ) * (θ : ℂ) * Complex.I))) :
    inner ℂ (indicatorConstLp 2 hI hμ (1 : ℂ))
        (foxWrightContLogState (toCVecD ![(1 : ℝ)]) ![(1 : ℝ)]
          (toCVecD ![(1 : ℝ)]) ![(1 : ℝ)] r θ) =
      (Real.sqrt Nr : ℂ)⁻¹ * ∫ E in I,
        (balG r E : ℂ) * Complex.exp ((E : ℂ) * (θ : ℂ) * Complex.I) := by
  rw [MeasureTheory.L2.inner_def]
  have hae : (fun E ↦ inner ℂ ((indicatorConstLp 2 hI hμ (1 : ℂ) : ℝ → ℂ) E)
        ((foxWrightContLogState (toCVecD ![(1 : ℝ)]) ![(1 : ℝ)]
          (toCVecD ![(1 : ℝ)]) ![(1 : ℝ)] r θ : ℝ → ℂ) E)) =ᵐ[contMeasure]
      I.indicator fun E ↦ (Real.sqrt Nr : ℂ)⁻¹ *
        ((balG r E : ℂ) * Complex.exp ((E : ℂ) * (θ : ℂ) * Complex.I)) := by
    filter_upwards [indicatorConstLp_coeFn (p := (2 : ℝ≥0∞)) (hs := hI) (hμs := hμ)
      (c := (1 : ℂ)), hstate] with E hE1 hE2
    rw [RCLike.inner_apply', hE1, hE2, mul_comm]
    by_cases hEm : E ∈ I
    · rw [Set.indicator_of_mem hEm, Set.indicator_of_mem hEm, map_one, mul_one]
    · rw [Set.indicator_of_notMem hEm, Set.indicator_of_notMem hEm, map_zero, mul_zero]
  rw [integral_congr_ae hae, integral_indicator hI, Measure.restrict_restrict hI,
    Set.inter_eq_left.mpr hI0, integral_const_mul]

private lemma integrable_balHc {r : ℝ} (hr : 0 < r) :
    Integrable (fun q : ℝ × ℝ × ℝ ↦ balHc r q.2.1 q.2.2 q.1)
      ((volume.restrict (Set.Ioc 0 (2 * Real.pi))).prod
        ((volume.restrict (Set.Ioc 0 (1 / 4))).prod
          (volume.restrict (Set.Ioc (1 / 4) (1 / 2))))) := by
  simpa only [← volume_restrict_balS, IntegrableOn] using
    ((continuousOn_balHc hr).integrableOn_compact
      (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))).mono_set balS_subset_balT

private lemma balHc_re_pos (r : ℝ) (hr : 0 < r) :
    0 < (∫ q in balS, balHc r q.2.1 q.2.2 q.1).re := by
  let Hr : ℝ → ℝ → ℝ → ℝ := fun E E' θ ↦ balG r E * balG r E' * Real.cos ((E - E') * θ)
  have hHc_re (E E' θ : ℝ) : (balHc r E E' θ).re = Hr E E' θ := by
    dsimp [balHc, Hr]
    rw [show (((E : ℂ) - (E' : ℂ)) * (θ : ℂ)) * Complex.I =
      (((E - E') * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  have hprod_Hc := integrable_balHc hr
  have hprod_Hr : Integrable (fun q : ℝ × ℝ × ℝ ↦ Hr q.2.1 q.2.2 q.1)
      ((volume.restrict (Set.Ioc 0 (2 * Real.pi))).prod
        ((volume.restrict (Set.Ioc 0 (1 / 4))).prod
          (volume.restrict (Set.Ioc (1 / 4) (1 / 2))))) := by
    simpa only [Hr, ← hHc_re, RCLike.re_to_complex] using hprod_Hc.re
  have hinner_cos (E E' : ℝ) (hlt : E < E') :
      (∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi), Hr E E' θ) =
        balG r E * balG r E' * (Real.sin (2 * Real.pi * (E' - E)) / (E' - E)) := by
    have hc : E' - E ≠ 0 := sub_ne_zero.mpr hlt.ne'
    rw [show (fun θ : ℝ ↦ Hr E E' θ) = fun θ : ℝ ↦ (balG r E * balG r E') * Real.cos ((E' - E) * θ)
      from funext fun θ ↦ by dsimp [Hr]; rw [show (E - E') * θ = -((E' - E) * θ) by ring,
        Real.cos_neg], intervalIntegral.integral_const_mul]
    have hd : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun x : ℝ ↦ Real.sin ((E' - E) * x) / (E' - E))
          (Real.cos ((E' - E) * θ)) θ := fun θ _ ↦ by
      have h1 := ((Real.hasDerivAt_sin ((E' - E) * θ)).comp θ
        (by simpa using (hasDerivAt_id θ).const_mul (E' - E))).div_const (E' - E)
      rwa [mul_comm (Real.cos ((E' - E) * θ)) (E' - E), mul_div_cancel_left₀ _ hc] at h1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0
        (2 * Real.pi))]
    simp [mul_comm (E' - E) (2 * Real.pi)]
  have hre_S : (∫ q in balS, balHc r q.2.1 q.2.2 q.1).re = ∫ q in balS, Hr q.2.1 q.2.2 q.1 := by
    have hi : Integrable (fun q : ℝ × ℝ × ℝ ↦ balHc r q.2.1 q.2.2 q.1) (volume.restrict balS) := by
      simpa only [volume_restrict_balS] using hprod_Hc
    simpa only [Complex.reCLM_apply, hHc_re] using (Complex.reCLM.integral_comp_comm hi).symm
  have hswap : (∫ q in balS, Hr q.2.1 q.2.2 q.1) =
      ∫ E : ℝ in (0 : ℝ)..(1 / 4), ∫ E' : ℝ in (1 / 4 : ℝ)..(1 / 2),
        balG r E * balG r E' * (Real.sin (2 * Real.pi * (E' - E)) / (E' - E)) := by
    rw [volume_restrict_balS, integral_prod_symm _ hprod_Hr,
      integral_prod _ hprod_Hr.integral_prod_right, intervalIntegral.integral_of_le (by norm_num)]
    refine setIntegral_congr_fun measurableSet_Ioc fun E hE ↦ ?_
    rw [intervalIntegral.integral_of_le (by norm_num)]
    refine setIntegral_congr_fun measurableSet_Ioc fun E' hE' ↦ ?_
    rw [← intervalIntegral.integral_of_le (by positivity),
      hinner_cos E E' (lt_of_le_of_lt hE.2 hE'.1)]
  rw [hre_S, hswap]
  refine intervalIntegral.intervalIntegral_pos_of_pos_on ?_ (fun E hE ↦ ?_) (by norm_num)
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
    refine IntegrableOn.congr_fun hprod_Hr.integral_prod_right.integral_prod_left
      (fun E hE ↦ ?_) measurableSet_Ioc
    rw [intervalIntegral.integral_of_le (by norm_num)]
    refine setIntegral_congr_fun measurableSet_Ioc fun E' hE' ↦ ?_
    rw [← intervalIntegral.integral_of_le (by positivity),
      hinner_cos E E' (lt_of_le_of_lt hE.2 hE'.1)]
  · have hcont_E' : ContinuousOn
        (fun E' : ℝ ↦ balG r E * balG r E' * (Real.sin (2 * Real.pi * (E' - E)) / (E' - E)))
        (Set.Icc (1 / 4) (1 / 2)) :=
      (continuousOn_const.mul ((continuousOn_balG hr).mono
        fun (_ : ℝ) (hE' : _ ∈ Set.Icc (1 / 4) (1 / 2)) ↦
          ⟨(by norm_num : (0 : ℝ) ≤ 1 / 4).trans hE'.1, hE'.2⟩)).mul
        ((Real.continuous_sin.comp
          (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn.div
          (continuous_id.sub continuous_const).continuousOn
          fun (_ : ℝ) (hE' : _ ∈ Set.Icc (1 / 4) (1 / 2)) ↦ by linarith [hE.2, hE'.1])
    refine intervalIntegral.intervalIntegral_pos_of_pos_on
      ((intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mpr
        hcont_E'.integrableOn_Icc) (fun E' hE' ↦ ?_) (by norm_num)
    have hlt : E < E' := lt_trans hE.2 hE'.1
    have hlt_half : E' - E < 1 / 2 := by linarith [hE.1, hE'.2]
    exact mul_pos (mul_pos (balG_pos hr hE.1.le) (balG_pos hr (by linarith [hE'.1])))
      (div_pos (Real.sin_pos_of_pos_of_lt_pi (mul_pos (by positivity) (sub_pos.mpr hlt))
        (by nlinarith [Real.pi_pos, hlt_half]))
        (sub_pos.mpr hlt))

private lemma cont_kernel_Ioi_ne_zero {K : ℝ → ℂ}
    (hK_prod : ∀ r ∈ Set.Ioi (0 : ℝ), K r = ((Real.exp (-r) / (2 * Real.pi) : ℝ) : ℂ) *
      ∫ q in balS, balHc r q.2.1 q.2.2 q.1)
    (hK_re_pos : ∀ r ∈ Set.Ioi (0 : ℝ), 0 < (K r).re) :
    ∫ r : ℝ in Set.Ioi (0 : ℝ), K r ≠ 0 := by
  by_cases hK_int : IntegrableOn K (Set.Ioi 0)
  · have hcomm := Complex.reCLM.integral_comp_comm hK_int
    change (∫ r : ℝ in Set.Ioi (0 : ℝ), (K r).re) = (∫ r : ℝ in Set.Ioi (0 : ℝ), K r).re at hcomm
    have hre_pos : 0 < (∫ r : ℝ in Set.Ioi (0 : ℝ), K r).re := by
      rw [← hcomm, setIntegral_pos_iff_support_of_nonneg_ae
        (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr ↦ (hK_re_pos r hr).le) hK_int.re,
        Set.inter_eq_right.mpr fun r hr ↦ (hK_re_pos r hr).ne', Real.volume_Ioi]
      exact ENNReal.zero_lt_top
    intro heq; rw [heq, Complex.zero_re] at hre_pos; exact lt_irrefl 0 hre_pos
  · exfalso; apply hK_int
    have hT_comp : IsCompact balT := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
    have hS_fin : volume balS < ⊤ := (measure_mono balS_subset_balT).trans_lt hT_comp.measure_lt_top
    obtain ⟨E₀, hE₀, hmin⟩ := isCompact_Icc.exists_isMinOn (s := Set.Icc (0 : ℝ) (1 / 2))
      ⟨0, by norm_num⟩ fun _ hE ↦ (continuousAt_gamma_add_one hE.1).continuousWithinAt
    set m₀ : ℝ := Real.Gamma (E₀ + 1)
    have hm₀_pos : 0 < m₀ := Real.Gamma_pos_of_pos (by linarith [hE₀.1])
    have hHc_norm_le : ∀ {r : ℝ}, 0 < r → ∀ q ∈ balS,
        ‖balHc r q.2.1 q.2.2 q.1‖ ≤ ((1 + Real.sqrt r) / Real.sqrt m₀) ^ 2 := fun {r} hr q hq ↦ by
      have h1 := (balS_subset_balT hq).2.1; have h2 := (balS_subset_balT hq).2.2
      have hg_le : ∀ {E : ℝ}, 0 ≤ E → E ≤ 1 / 2 → balG r E ≤ (1 + Real.sqrt r) / Real.sqrt m₀ :=
        fun {E} hE0 hE1 ↦ div_le_div₀ (by positivity) (by
          rcases le_total r 1 with hr1 | hr1
          · exact (Real.rpow_le_one hr.le hr1 (by linarith)).trans
              (by linarith [Real.sqrt_nonneg r])
          · have := Real.rpow_le_rpow_of_exponent_le hr1 (by linarith : E / 2 ≤ 1 / 2)
            rw [← Real.sqrt_eq_rpow] at this; linarith) (Real.sqrt_pos.mpr hm₀_pos)
          (Real.sqrt_le_sqrt (hmin ⟨hE0, hE1⟩))
      dsimp [balHc]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        show (((q.2.1 : ℂ) - (q.2.2 : ℂ)) * (q.1 : ℂ)) * Complex.I =
          (((q.2.1 - q.2.2) * q.1 : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one,
        abs_of_nonneg (mul_nonneg (balG_pos hr h1.1).le (balG_pos hr (by linarith [h2.1])).le), sq]
      exact mul_le_mul (hg_le h1.1 (h1.2.trans (by norm_num)))
        (hg_le ((by norm_num : (0 : ℝ) ≤ 1 / 4).trans h2.1) h2.2)
        (balG_pos hr (by linarith [h2.1])).le (by positivity)
    have hcont : ContinuousOn K (Set.Ioi 0) := fun r₀ hr₀ ↦ by
      have hr₀_pos : 0 < r₀ := Set.mem_Ioi.mp hr₀
      have hint_cont : ContinuousAt (fun r : ℝ ↦ ∫ q in balS, balHc r q.2.1 q.2.2 q.1) r₀ := by
        refine tendsto_integral_filter_of_dominated_convergence
          (fun _ ↦ ((1 + Real.sqrt (r₀ + 1)) / Real.sqrt m₀) ^ 2) ?_ ?_
          (integrableOn_const hS_fin.ne) ?_
        · exact Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hr₀_pos) fun r hr ↦
            ((continuousOn_balHc hr).aestronglyMeasurable hT_comp.measurableSet).mono_set
              balS_subset_balT
        · refine Filter.eventually_of_mem
            (isOpen_Ioo.mem_nhds ⟨half_lt_self hr₀_pos, lt_add_one r₀⟩) fun r hr ↦
            ae_restrict_of_forall_mem
              (measurableSet_Ioc.prod (measurableSet_Ioc.prod measurableSet_Ioc)) fun q hq ↦
              (hHc_norm_le (lt_trans (half_pos hr₀_pos) hr.1) q hq).trans
                (pow_le_pow_left₀ (by positivity)
                  (div_le_div_of_nonneg_right (by linarith [Real.sqrt_le_sqrt hr.2.le])
                    (Real.sqrt_nonneg m₀)) 2)
        · refine ae_restrict_of_forall_mem
            (measurableSet_Ioc.prod (measurableSet_Ioc.prod measurableSet_Ioc)) fun q _ ↦ ?_
          dsimp only [balHc, balG]
          exact ((Complex.continuous_ofReal.continuousAt.comp
            (((Real.continuousAt_rpow_const r₀ (q.2.1 / 2) (Or.inl hr₀_pos.ne')).div_const _).mul
            ((Real.continuousAt_rpow_const r₀ (q.2.2 / 2)
              (Or.inl hr₀_pos.ne')).div_const _))).mul continuousAt_const).tendsto
      have hprod_cont : ContinuousWithinAt
          (fun r : ℝ ↦ ((Real.exp (-r) / (2 * Real.pi) : ℝ) : ℂ) *
            ∫ q in balS, balHc r q.2.1 q.2.2 q.1) (Set.Ioi 0) r₀ :=
        ((Complex.continuous_ofReal.continuousAt.comp
          ((Real.continuous_exp.comp continuous_neg).div_const _).continuousAt).mul
          hint_cont).continuousWithinAt
      exact hprod_cont.congr (fun r hr ↦ hK_prod r hr) (hK_prod r₀ hr₀)
    let C : ℝ := 4 * ((volume.real balS / (2 * Real.pi)) / m₀)
    refine ((integrableOn_exp_mul_Ioi (by norm_num : -(1 / 2 : ℝ) < 0) 0).const_mul C).mono'
      (hcont.aestronglyMeasurable measurableSet_Ioi)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr ↦ ?_)
    have hr_pos : 0 < r := Set.mem_Ioi.mp hr
    rw [hK_prod r hr, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hnorm_S : ‖∫ q in balS, balHc r q.2.1 q.2.2 q.1‖ ≤
        volume.real balS * ((1 + Real.sqrt r) ^ 2 / m₀) := by
      rw [← Real.sq_sqrt hm₀_pos.le, ← div_pow]
      refine (norm_integral_le_integral_norm _).trans ((setIntegral_mono_on
        ((continuousOn_balHc hr_pos).integrableOn_compact hT_comp |>.mono_set balS_subset_balT
          |>.norm) (integrableOn_const hS_fin.ne)
        (measurableSet_Ioc.prod (measurableSet_Ioc.prod measurableSet_Ioc))
        fun q hq ↦ hHc_norm_le hr_pos q hq).trans_eq (by simp [smul_eq_mul]))
    have hsq_exp : (1 + Real.sqrt r) ^ 2 ≤ 4 * Real.exp (r / 2) := by
      have h1 : (1 + Real.sqrt r) ^ 2 ≤ 2 * (1 + r) := by
        nlinarith [sq_nonneg (1 - Real.sqrt r), Real.sq_sqrt hr_pos.le]
      linarith [Real.add_one_le_exp (r / 2)]
    calc Real.exp (-r) / (2 * Real.pi) * ‖∫ q in balS, balHc r q.2.1 q.2.2 q.1‖
        ≤ Real.exp (-r) / (2 * Real.pi) * (volume.real balS * ((1 + Real.sqrt r) ^ 2 / m₀)) := by
          gcongr
      _ ≤ Real.exp (-r) / (2 * Real.pi) * (volume.real balS * ((4 * Real.exp (r / 2)) / m₀)) := by
          gcongr
      _ = C * Real.exp (-(1 / 2 : ℝ) * r) := by
          have hexp : Real.exp (-r) * Real.exp (r / 2) = Real.exp (-(1 / 2 : ℝ) * r) := by
            rw [← Real.exp_add]; congr 1; ring
          dsimp [C]; linear_combination (4 * volume.real balS / (2 * Real.pi) / m₀) * hexp

/-- **Counterexample to Printed `(0, 2π)` Angular Integration Domain (`main.tex` lines 274–278)**:
on $p = q = 1$, $a_1 = b_1 = A_1 = B_1 = 1$, taking $\phi = \mathbf{1}_{(0, 1/4)}$ and
$\psi = \mathbf{1}_{(1/4, 1/2)}$ gives $\langle \phi | \psi \rangle = 0$, whereas integrating
`θ` over `(0 : ℝ)..(2 * Real.pi)` yields strictly positive real part $\neq 0$. -/
theorem continuous_resolution_of_unity_printed_angular_ne_witness :
    let a : Fin 1 → ℝ := ![1]
    let A : Fin 1 → ℝ := ![1]
    let b : Fin 1 → ℝ := ![1]
    let B : Fin 1 → ℝ := ![1]
    ∃ phi psi : ContFockSpace,
      (∀ l, 0 < a l) ∧ (∀ j, 0 < b j) ∧ (∀ l, 0 < A l) ∧ (∀ j, 0 < B j) ∧
        0 < foxWrightDelta A B ∧ (∀ r : ℝ, 0 < r → 0 < foxWrightHKernel a A b B r) ∧
        inner ℂ phi psi = 0 ∧
        (∫ r : ℝ in Set.Ioi (0 : ℝ),
          (∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi),
            inner ℂ phi
              (foxWrightContLogState (fun l ↦ (a l : ℂ)) A (fun j ↦ (b j : ℂ)) B r θ) *
            inner ℂ
              (foxWrightContLogState (fun l ↦ (a l : ℂ)) A (fun j ↦ (b j : ℂ)) B r θ) psi *
            (1 / (2 * Real.pi : ℂ))) *
          (foxWrightContWeight a A b B r : ℂ)) ≠ inner ℂ phi psi := by
  let a : Fin 1 → ℝ := ![1]; let A : Fin 1 → ℝ := ![1]
  let b : Fin 1 → ℝ := ![1]; let B : Fin 1 → ℝ := ![1]
  let I₁ : Set ℝ := Set.Ioo (0 : ℝ) (1 / 4); let I₂ : Set ℝ := Set.Ioo (1 / 4 : ℝ) (1 / 2)
  have hI₂_sub : I₂ ⊆ Set.Ioi 0 := fun _ h ↦ lt_trans (by norm_num) h.1
  have hμ₁ : contMeasure I₁ ≠ ⊤ := ((Measure.restrict_apply_le _ _).trans_lt
    ((measure_mono Set.Ioo_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top)).ne
  have hμ₂ : contMeasure I₂ ≠ ⊤ := ((Measure.restrict_apply_le _ _).trans_lt
    ((measure_mono Set.Ioo_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top)).ne
  let phi : ContFockSpace := indicatorConstLp 2 measurableSet_Ioo hμ₁ (1 : ℂ)
  let psi : ContFockSpace := indicatorConstLp 2 measurableSet_Ioo hμ₂ (1 : ℂ)
  have h1 : ∀ l : Fin 1, 0 < a l := fun l ↦ by fin_cases l; simp [a]
  have hΔ : 0 < foxWrightDelta A B := by rw [foxWrightDelta_def]; simp [A, B]
  have hker_pos : ∀ r : ℝ, 0 < r → 0 < foxWrightHKernel a A b B r := fun r hr ↦ by
    rw [foxWrightHKernel_eq_exp_neg_of_eq h1 hr]; exact Real.exp_pos _
  have hinner_zero : inner ℂ phi psi = 0 := by
    rw [MeasureTheory.L2.inner_def]; refine integral_eq_zero_of_ae ?_
    filter_upwards [indicatorConstLp_coeFn (p := (2 : ℝ≥0∞)) (hs := measurableSet_Ioo)
      (hμs := hμ₁) (c := (1 : ℂ)), indicatorConstLp_coeFn (p := (2 : ℝ≥0∞))
      (hs := measurableSet_Ioo) (hμs := hμ₂) (c := (1 : ℂ))] with E hE1 hE2
    rw [RCLike.inner_apply', hE1, hE2]
    by_cases h1m : E ∈ Set.Ioo (0 : ℝ) (1 / 4)
    · have h2m : E ∉ Set.Ioo (1 / 4 : ℝ) (1 / 2) := fun hm ↦ by linarith [h1m.2, hm.1]
      rw [Set.indicator_of_mem h1m, Set.indicator_of_notMem h2m, mul_zero, Pi.zero_apply]
    · rw [Set.indicator_of_notMem h1m, map_zero, zero_mul, Pi.zero_apply]
  refine ⟨phi, psi, h1, h1, h1, h1, hΔ, hker_pos, hinner_zero, ?_⟩
  let K : ℝ → ℂ := fun r ↦
    (∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi),
      inner ℂ phi (foxWrightContLogState (toCVecD a) A (toCVecD b) B r θ) *
      inner ℂ (foxWrightContLogState (toCVecD a) A (toCVecD b) B r θ) psi *
      (1 / (2 * Real.pi : ℂ))) * (foxWrightContWeight a A b B r : ℂ)
  have hK_prod : ∀ r ∈ Set.Ioi (0 : ℝ),
      K r = ((Real.exp (-r) / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ q in balS, balHc r q.2.1 q.2.2 q.1 := fun r hr ↦ by
    have hr_pos : 0 < r := Set.mem_Ioi.mp hr
    obtain ⟨Nr, hNr_pos, hNr⟩ := fwGenNuFun_real_pos h1 h1 h1 h1 hΔ hr_pos
    have hstate_ae (θ : ℝ) :
        (foxWrightContLogState (toCVecD a) A (toCVecD b) B r θ : ℝ → ℂ) =ᵐ[contMeasure]
          fun E : ℝ ↦ (Real.sqrt Nr : ℂ)⁻¹ *
            ((balG r E : ℂ) * Complex.exp ((E : ℂ) * (θ : ℂ) * Complex.I)) := by
      filter_upwards [foxWrightContLogState_coeFn (contLogFun_one_one_memLp hr_pos θ),
        ae_restrict_mem measurableSet_Ioi] with E hE1 hE2
      exact hE1.trans (contLogFun_one_one_eq hr_pos θ hNr_pos hNr (Set.mem_Ioi.mp hE2))
    have hinner_psi (θ : ℝ) :
        inner ℂ (foxWrightContLogState (toCVecD a) A (toCVecD b) B r θ) psi =
          (Real.sqrt Nr : ℂ)⁻¹ * ∫ E' in I₂,
            (balG r E' : ℂ) * Complex.exp (-((E' : ℂ) * (θ : ℂ) * Complex.I)) := by
      rw [← inner_conj_symm, inner_indicator_contLogState measurableSet_Ioo hI₂_sub hμ₂ θ
        (hstate_ae θ), map_mul, map_inv₀, Complex.conj_ofReal, ← integral_conj]
      congr 1; refine setIntegral_congr_fun measurableSet_Ioo fun E' _ ↦ ?_
      rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, map_mul,
        Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofReal]; ring_nf
    have hNr_cancel : ((Real.sqrt Nr : ℂ)⁻¹ * (Real.sqrt Nr : ℂ)⁻¹) *
        (foxWrightContWeight a A b B r : ℂ) = (Real.exp (-r) : ℂ) := by
      rw [ofReal_foxWrightContWeight_eq_fwGenNuFun_mul_density h1 h1 h1 h1 hΔ hr_pos, hNr,
        foxWrightHDensity_apply, foxWrightHKernel_eq_exp_neg_of_eq h1 hr_pos]
      simp only [a, Fin.prod_univ_one, Matrix.cons_val_zero, Real.Gamma_one, div_one, one_mul]
      rw [← ofReal_inv, ← ofReal_mul, ← ofReal_mul, ← ofReal_mul]; congr 1
      rw [← mul_inv, Real.mul_self_sqrt hNr_pos.le, ← mul_assoc, inv_mul_cancel₀ hNr_pos.ne',
        one_mul]
    have hprod_θ (θ : ℝ) :
        (∫ E in I₁, (balG r E : ℂ) * Complex.exp ((E : ℂ) * (θ : ℂ) * Complex.I)) *
          (∫ E' in I₂, (balG r E' : ℂ) * Complex.exp (-((E' : ℂ) * (θ : ℂ) * Complex.I))) =
          ∫ p : ℝ × ℝ, balHc r p.1 p.2 θ ∂(volume.restrict (Set.Ioc 0 (1 / 4))).prod
            (volume.restrict (Set.Ioc (1 / 4) (1 / 2))) := by
      have hsub : Integrable (fun p : ℝ × ℝ ↦ balHc r p.1 p.2 θ)
          ((volume.restrict (Set.Ioc 0 (1 / 4))).prod
            (volume.restrict (Set.Ioc (1 / 4) (1 / 2)))) := by
        rw [Measure.prod_restrict, ← Measure.volume_eq_prod ℝ ℝ]
        have hcont_sub : ContinuousOn (fun p : ℝ × ℝ ↦ balHc r p.1 p.2 θ)
            (Set.Icc (0 : ℝ) (1 / 4) ×ˢ Set.Icc (1 / 4 : ℝ) (1 / 2)) :=
          (Complex.continuous_ofReal.comp_continuousOn
            (((continuousOn_balG hr_pos).comp continuous_fst.continuousOn
                fun (_ : ℝ × ℝ) (hp : _ ∈ Set.Icc (0 : ℝ) (1 / 4) ×ˢ Set.Icc (1 / 4 : ℝ) (1 / 2)) ↦
                  ⟨hp.1.1, hp.1.2.trans (by norm_num)⟩).mul
              ((continuousOn_balG hr_pos).comp continuous_snd.continuousOn
                fun (_ : ℝ × ℝ) (hp : _ ∈ Set.Icc (0 : ℝ) (1 / 4) ×ˢ Set.Icc (1 / 4 : ℝ) (1 / 2)) ↦
                  ⟨(by norm_num : (0 : ℝ) ≤ 1 / 4).trans hp.2.1, hp.2.2⟩))).mul
            (Complex.continuous_exp.comp ((((Complex.continuous_ofReal.comp continuous_fst).sub
              (Complex.continuous_ofReal.comp continuous_snd)).mul continuous_const).mul
              continuous_const)).continuousOn
        exact (hcont_sub.integrableOn_compact
          (isCompact_Icc.prod isCompact_Icc)).mono_set
          (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
      rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
        integral_prod _ hsub, ← integral_mul_const]
      refine setIntegral_congr_fun measurableSet_Ioc fun E _ ↦ ?_
      rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioc fun E' _ ↦ ?_
      dsimp [balHc]; rw [ofReal_mul, mul_mul_mul_comm, ← Complex.exp_add]
      rw [show (E : ℂ) * (θ : ℂ) * Complex.I + -((E' : ℂ) * (θ : ℂ) * Complex.I) =
        ((E : ℂ) - (E' : ℂ)) * (θ : ℂ) * Complex.I by ring]
    have hK_θ (θ : ℝ) :
        inner ℂ phi (foxWrightContLogState (toCVecD a) A (toCVecD b) B r θ) *
        inner ℂ (foxWrightContLogState (toCVecD a) A (toCVecD b) B r θ) psi *
        (1 / (2 * Real.pi : ℂ)) =
        ((Real.sqrt Nr : ℂ)⁻¹ * (Real.sqrt Nr : ℂ)⁻¹ * (1 / (2 * Real.pi : ℂ))) *
          ∫ p : ℝ × ℝ, balHc r p.1 p.2 θ ∂(volume.restrict (Set.Ioc 0 (1 / 4))).prod
            (volume.restrict (Set.Ioc (1 / 4) (1 / 2))) := by
      rw [inner_indicator_contLogState measurableSet_Ioo Set.Ioo_subset_Ioi_self hμ₁ θ
        (hstate_ae θ), hinner_psi θ, ← hprod_θ θ]; ring
    dsimp [K]
    simp_rw [hK_θ]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le (by positivity),
      ← integral_prod _ (integrable_balHc hr_pos), ← volume_restrict_balS]
    calc ((Real.sqrt Nr : ℂ)⁻¹ * (Real.sqrt Nr : ℂ)⁻¹ * (1 / (2 * Real.pi : ℂ)) *
          ∫ q in balS, balHc r q.2.1 q.2.2 q.1) * (foxWrightContWeight a A b B r : ℂ)
        = (1 / (2 * Real.pi : ℂ) * (((Real.sqrt Nr : ℂ)⁻¹ * (Real.sqrt Nr : ℂ)⁻¹) *
            (foxWrightContWeight a A b B r : ℂ))) *
            ∫ q in balS, balHc r q.2.1 q.2.2 q.1 := by ring
      _ = _ := by rw [hNr_cancel, ofReal_div, ofReal_mul, ofReal_ofNat]; ring
  rw [hinner_zero]
  change ∫ r : ℝ in Set.Ioi (0 : ℝ), K r ≠ 0
  exact cont_kernel_Ioi_ne_zero hK_prod fun r hr ↦ by
    rw [hK_prod r hr, Complex.re_ofReal_mul]
    exact mul_pos (div_pos (Real.exp_pos _) (by positivity))
      (balHc_re_pos r (Set.mem_Ioi.mp hr))

end Papers.arxiv_2602_23764
