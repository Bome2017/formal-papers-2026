module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexander Barvinok, "Computing Gaussian and exponential integrals in R^n", arXiv:2606.23556
(v3), https://arxiv.org/abs/2606.23556. Original paper copyright (c) 2026 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2606.23556/README.md. -/

public import Papers.arxiv_2606_23556.Approximation
public import Papers.arxiv_2606_23556.Gaussian
public import Papers.arxiv_2606_23556.Polyhedra.Basic

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Hubbard–Stratonovich Representation, Non-Vanishing, and Approximation for Polyhedra

This module formalizes the Hubbard–Stratonovich Gaussian integral representation of `partitionPhi`,
non-vanishing and scaling into the non-vanishing regime for row-sparse matrices, and the parametric
partition function `gPoly` with its derivative formula, repaired disc bounds, relative Taylor
approximation, and counterexample to the unscaled disc bound in Alexander Barvinok,
*Computing Gaussian and exponential integrals in $\mathbb{R}^n$* (`arXiv:2606.23556v3`,
Sections 3.3–3.6).

## Main declarations

* `Papers.«arxiv-2606.23556».hubbardFactor`, `Papers.«arxiv-2606.23556».hubbardFactor_def`,
  `Papers.«arxiv-2606.23556».hubbardFactor_apply`,
  `Papers.«arxiv-2606.23556».continuous_hubbardFactor`,
  `Papers.«arxiv-2606.23556».norm_hubbardFactor_le`,
  `Papers.«arxiv-2606.23556».hubbard_stratonovich`,
  `Papers.«arxiv-2606.23556».hubbard_stratonovich_lebesgue`: Hubbard–Stratonovich Gaussian
  integral representation of `partitionPhi`.
* `Papers.«arxiv-2606.23556».partitionPhi_ne_zero`,
  `Papers.«arxiv-2606.23556».partitionPhi_ne_zero_and_norm_le`,
  `Papers.«arxiv-2606.23556».exists_scale_satisfies_theorem_3_3`: non-vanishing and norm bounds
  for row-sparse matrices, and scaling into the non-vanishing regime.
* `Papers.«arxiv-2606.23556».gPoly`, `Papers.«arxiv-2606.23556».gPoly_def`,
  `Papers.«arxiv-2606.23556».gPoly_apply`, `Papers.«arxiv-2606.23556».gPoly_zero`,
  `Papers.«arxiv-2606.23556».gPoly_one`,
  `Papers.«arxiv-2606.23556».differentiableOn_gPoly`,
  `Papers.«arxiv-2606.23556».iteratedDeriv_gPoly_zero`,
  `Papers.«arxiv-2606.23556».gPoly_ne_zero_and_norm_le_repaired`,
  `Papers.«arxiv-2606.23556».gPoly_norm_le_exp_mul_repaired`,
  `Papers.«arxiv-2606.23556».gPoly_norm_lt_exp_mul_repaired`,
  `Papers.«arxiv-2606.23556».relative_approx_gPoly`,
  `Papers.«arxiv-2606.23556».erratum_3_4_bound_counterexample`: parametric partition function,
  derivative formula, repaired disc bounds, relative Taylor approximation, and counterexample to
  the unscaled disc bound.

## Source correspondence

Corresponds to Sections 3.3–3.6 (lines 362–456) of `lipschitz.tex`
(`arXiv:2606.23556v3`):

* Theorem 3.3 & Section 3.6 (`(3.6.1)`, lines 362–383, 433–456):
  `Papers.«arxiv-2606.23556».partitionPhi_ne_zero`,
  `Papers.«arxiv-2606.23556».partitionPhi_ne_zero_and_norm_le`,
  `Papers.«arxiv-2606.23556».exists_scale_satisfies_theorem_3_3`.
* Section 3.4 (`(3.4.1)`, lines 386–408): `Papers.«arxiv-2606.23556».gPoly`,
  `Papers.«arxiv-2606.23556».differentiableOn_gPoly`,
  `Papers.«arxiv-2606.23556».iteratedDeriv_gPoly_zero`,
  `Papers.«arxiv-2606.23556».gPoly_ne_zero_and_norm_le_repaired`,
  `Papers.«arxiv-2606.23556».gPoly_norm_lt_exp_mul_repaired`,
  `Papers.«arxiv-2606.23556».relative_approx_gPoly`,
  `Papers.«arxiv-2606.23556».erratum_3_4_bound_counterexample`.
* Lemma 3.5 (lines 414–431): `Papers.«arxiv-2606.23556».hubbardFactor`,
  `Papers.«arxiv-2606.23556».hubbard_stratonovich`,
  `Papers.«arxiv-2606.23556».hubbard_stratonovich_lebesgue`.

## Formalization notes

* In Section 3.4 (`arXiv:2606.23556v3`, `lipschitz.tex`, line 396), for `z` in the closed disc
  `Metric.closedBall 0 ρ` (`ρ > 1`), the upper bound on `‖gPoly A b q z‖` is stated with
  `∏ j, (1 - ‖q j‖)⁻¹` in place of `∏ j, (1 - ρ * ‖q j‖)⁻¹`, and the bound
  `< exp(m / 128) * (ρ / (ρ - 1))^n` requires `ρ ^ 2 * ‖q j‖ ≤ 1` (together with `1 ≤ m` or
  strict inequality on some coordinate). See
  `Papers.«arxiv-2606.23556».erratum_3_4_bound_counterexample` (which refutes both
  `exp(1/2 * ∑ i, b i ^ 2) * ∏ j, (1 - ‖q j‖)⁻¹` and `exp(m / 128) * (ρ / (ρ - 1))^n`),
  `Papers.«arxiv-2606.23556».gPoly_ne_zero_and_norm_le_repaired`,
  `Papers.«arxiv-2606.23556».gPoly_norm_le_exp_mul_repaired`, and
  `Papers.«arxiv-2606.23556».gPoly_norm_lt_exp_mul_repaired`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2606_23556

/-! ### Section 3.5: Hubbard–Stratonovich transformation -/

/-- The `j`-th Fourier-analytic factor
`f_j(t) = (1 - q_j * exp(I * ∑ i, A i j * t i))⁻¹` in the Hubbard–Stratonovich identity. -/
noncomputable def hubbardFactor {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (q : Fin n → ℂ) (j : Fin n) (t : Fin m → ℝ) : ℂ :=
  (1 - q j * Complex.exp (Complex.I * ∑ i : Fin m, (A i j : ℂ) * (t i : ℂ)))⁻¹

theorem hubbardFactor_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (q : Fin n → ℂ) (j : Fin n) (t : Fin m → ℝ) :
    hubbardFactor A q j t =
      (1 - q j * Complex.exp (Complex.I * ∑ i : Fin m, (A i j : ℂ) * (t i : ℂ)))⁻¹ := rfl

@[grind =]
theorem hubbardFactor_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (q : Fin n → ℂ) (j : Fin n) (t : Fin m → ℝ) :
    hubbardFactor A q j t =
      (1 - q j * Complex.exp (Complex.I * ∑ i : Fin m, (A i j : ℂ) * (t i : ℂ)))⁻¹ := rfl

private lemma norm_exp_I_sum_eq_one {m : ℕ} (c : Fin m → ℝ) (t : Fin m → ℝ) :
    ‖Complex.exp (Complex.I * ∑ i : Fin m, (c i : ℂ) * (t i : ℂ))‖ = 1 := by
  have heq : Complex.I * ∑ i : Fin m, (c i : ℂ) * (t i : ℂ) =
      ((∑ i : Fin m, c i * t i : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [heq, Complex.norm_exp_ofReal_mul_I]

private lemma one_sub_norm_le_norm_hubbardDenom {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (q : Fin n → ℂ) (j : Fin n) (t : Fin m → ℝ) :
    1 - ‖q j‖ ≤
      ‖1 - q j * Complex.exp (Complex.I * ∑ i : Fin m, (A i j : ℂ) * (t i : ℂ))‖ := by
  have hnorm : ‖q j * Complex.exp (Complex.I * ∑ i : Fin m, (A i j : ℂ) * (t i : ℂ))‖ = ‖q j‖ := by
    rw [norm_mul, norm_exp_I_sum_eq_one (fun i ↦ A i j) t, mul_one]
  calc 1 - ‖q j‖
      = ‖(1 : ℂ)‖ - ‖q j * Complex.exp (Complex.I * ∑ i : Fin m, (A i j : ℂ) * (t i : ℂ))‖ := by
        rw [norm_one, hnorm]
    _ ≤ ‖1 - q j * Complex.exp (Complex.I * ∑ i : Fin m, (A i j : ℂ) * (t i : ℂ))‖ :=
        norm_sub_norm_le _ _

/-- Continuity of `hubbardFactor A q j` when `‖q j‖ < 1`. -/
@[fun_prop]
theorem continuous_hubbardFactor {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {q : Fin n → ℂ} {j : Fin n} (hq : ‖q j‖ < 1) :
    Continuous (hubbardFactor A q j) := by
  have hne : ∀ t : Fin m → ℝ,
      1 - q j * Complex.exp (Complex.I * ∑ i : Fin m, (A i j : ℂ) * (t i : ℂ)) ≠ 0 := fun t ↦
    norm_pos_iff.mp (lt_of_lt_of_le (sub_pos.mpr hq) (one_sub_norm_le_norm_hubbardDenom A q j t))
  exact Continuous.inv₀ (by fun_prop) hne

/-- Pointwise norm bound `‖hubbardFactor A q j t‖ ≤ (1 - ‖q j‖)⁻¹` when `‖q j‖ < 1`. -/
theorem norm_hubbardFactor_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {q : Fin n → ℂ} {j : Fin n} (hq : ‖q j‖ < 1) (t : Fin m → ℝ) :
    ‖hubbardFactor A q j t‖ ≤ (1 - ‖q j‖)⁻¹ := by
  rw [hubbardFactor_def, norm_inv]
  exact inv_anti₀ (sub_pos.mpr hq) (one_sub_norm_le_norm_hubbardDenom A q j t)

private lemma integral_exp_I_sum_stdGaussianPi {m : ℕ} (c : Fin m → ℝ) :
    ∫ t : Fin m → ℝ, Complex.exp (Complex.I * ∑ i : Fin m, (c i : ℂ) * (t i : ℂ))
        ∂stdGaussianPi m =
      (Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin m, c i ^ 2) : ℂ) := by
  rw [stdGaussianPi_def]
  have hprod : (fun t : Fin m → ℝ ↦
      Complex.exp (Complex.I * ∑ i : Fin m, (c i : ℂ) * (t i : ℂ))) =
      fun t : Fin m → ℝ ↦ ∏ i : Fin m, Complex.exp ((c i : ℂ) * (t i : ℂ) * Complex.I) := by
    ext t
    rw [Finset.mul_sum, Complex.exp_sum]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    congr 1
    ring
  rw [hprod, integral_fintype_prod_eq_prod
    (f := fun i (τ : ℝ) ↦ Complex.exp ((c i : ℂ) * (τ : ℂ) * Complex.I))]
  have hfactor : ∀ i : Fin m,
      (∫ τ : ℝ, Complex.exp ((c i : ℂ) * (τ : ℂ) * Complex.I) ∂gaussianReal 0 1) =
        Complex.exp (-((c i : ℂ) ^ 2 / 2)) := fun i ↦ by
    have hcf := charFun_gaussianReal (μ := 0) (v := 1) (c i)
    simp only [charFun_apply_real, Complex.ofReal_zero, mul_zero, zero_mul,
      NNReal.coe_one, Complex.ofReal_one, one_mul, zero_sub] at hcf
    exact hcf
  simp_rw [hfactor, ← Complex.exp_sum]
  push_cast
  have hsum_eq : (∑ i : Fin m, -((c i : ℂ) ^ 2 / 2)) =
      -(1 / 2 : ℂ) * ∑ i : Fin m, (c i : ℂ) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hsum_eq]

/-- Hubbard–Stratonovich identity with respect to `stdGaussianPi m`:
`partitionPhi A b q =`
`∫ t, Complex.exp (-Complex.I * ∑ i, b i * t i) * ∏ j, hubbardFactor A q j t ∂stdGaussianPi m`. -/
theorem hubbard_stratonovich {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    {q : Fin n → ℂ} (hq : ∀ j, ‖q j‖ < 1) :
    partitionPhi A b q =
      ∫ t : Fin m → ℝ,
        Complex.exp (-Complex.I * ∑ i : Fin m, (b i : ℂ) * (t i : ℂ)) *
          ∏ j : Fin n, hubbardFactor A q j t ∂stdGaussianPi m := by
  let G : (Fin n → ℕ) → (Fin m → ℝ) → ℂ := fun x t ↦
    Complex.exp (-Complex.I * ∑ i : Fin m, (b i : ℂ) * (t i : ℂ)) *
      ∏ j : Fin n, (q j * Complex.exp (Complex.I * ∑ i : Fin m, (A i j : ℂ) * (t i : ℂ))) ^ x j
  have hG_term : ∀ x : Fin n → ℕ,
      (Real.exp (-(1 / 2 : ℝ) * quadPenalty A b (natCastVec x)) : ℂ) *
        ∏ j : Fin n, q j ^ x j = ∫ t : Fin m → ℝ, G x t ∂stdGaussianPi m := by
    intro x
    let c : Fin m → ℝ := fun i ↦ -b i + ∑ j : Fin n, A i j * (x j : ℝ)
    have hc_eq : quadPenalty A b (natCastVec x) = ∑ i : Fin m, c i ^ 2 := by
      simp [quadPenalty_def, c]
    rw [hc_eq, ← integral_exp_I_sum_stdGaussianPi c, ← integral_mul_const]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    dsimp only [G]
    have hpow_split : (∏ j : Fin n,
        (q j * Complex.exp (Complex.I * ∑ i : Fin m, (A i j : ℂ) * (t i : ℂ))) ^ x j) =
        (∏ j : Fin n, q j ^ x j) *
          Complex.exp (∑ j : Fin n, (x j : ℂ) *
            (Complex.I * ∑ i : Fin m, (A i j : ℂ) * (t i : ℂ))) := by
      simp_rw [mul_pow, Finset.prod_mul_distrib, ← Complex.exp_nat_mul, ← Complex.exp_sum]
    rw [hpow_split]
    have hexp_arg :
        (-Complex.I * ∑ i : Fin m, (b i : ℂ) * (t i : ℂ)) +
          ∑ j : Fin n, (x j : ℂ) * (Complex.I * ∑ i : Fin m, (A i j : ℂ) * (t i : ℂ)) =
        Complex.I * ∑ i : Fin m, (c i : ℂ) * (t i : ℂ) := by
      simp only [c]
      push_cast
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hterm : (∑ j : Fin n, (x j : ℂ) * (Complex.I * ((A i j : ℂ) * (t i : ℂ)))) =
          (Complex.I * ∑ j : Fin n, (A i j : ℂ) * (x j : ℂ)) * (t i : ℂ) := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      rw [hterm]
      ring
    rw [mul_left_comm (Complex.exp (-Complex.I * ∑ i : Fin m, (b i : ℂ) * (t i : ℂ)))
      (∏ j : Fin n, q j ^ x j), ← Complex.exp_add, hexp_arg, mul_comm]
  have hG_norm : ∀ x : Fin n → ℕ, ∀ t : Fin m → ℝ, ‖G x t‖ ≤ ∏ j : Fin n, ‖q j‖ ^ x j := by
    intro x t
    dsimp only [G]
    rw [norm_mul, norm_prod]
    have hb_norm : ‖Complex.exp (-Complex.I * ∑ i : Fin m, (b i : ℂ) * (t i : ℂ))‖ = 1 := by
      have heq : -Complex.I * ∑ i : Fin m, (b i : ℂ) * (t i : ℂ) =
          ((∑ i : Fin m, (-b i) * t i : ℝ) : ℂ) * Complex.I := by
        push_cast
        simp_rw [neg_mul, Finset.sum_neg_distrib]
        ring
      rw [heq, Complex.norm_exp_ofReal_mul_I]
    rw [hb_norm, one_mul]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦ ?_
    rw [norm_pow, norm_mul, norm_exp_I_sum_eq_one (fun i ↦ A i j) t, mul_one]
  have hG_int : ∀ x : Fin n → ℕ, Integrable (G x) (stdGaussianPi m) := fun x ↦
    Integrable.of_bound (by dsimp only [G]; fun_prop) (∏ j : Fin n, ‖q j‖ ^ x j)
      (.of_forall (hG_norm x))
  have hG_sum : Summable (fun x : Fin n → ℕ ↦ ∫ t : Fin m → ℝ, ‖G x t‖ ∂stdGaussianPi m) := by
    have hdom := (hasSum_pi_pow_real (fun _ ↦ norm_nonneg _) hq).summable
    refine hdom.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun x ↦ ?_
    calc ∫ t : Fin m → ℝ, ‖G x t‖ ∂stdGaussianPi m
        ≤ ∫ _ : Fin m → ℝ, ∏ j : Fin n, ‖q j‖ ^ x j ∂stdGaussianPi m :=
          integral_mono (hG_int x).norm (integrable_const _) (hG_norm x)
      _ = ∏ j : Fin n, ‖q j‖ ^ x j := by simp
  rw [partitionPhi_def]
  simp_rw [hG_term]
  rw [integral_tsum_of_summable_integral_norm hG_int hG_sum]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only [G]
  have hnorm_u : ∀ j : Fin n,
      ‖q j * Complex.exp (Complex.I * ∑ i : Fin m, (A i j : ℂ) * (t i : ℂ))‖ < 1 := fun j ↦ by
    rw [norm_mul, norm_exp_I_sum_eq_one (fun i ↦ A i j) t, mul_one]
    exact hq j
  have hu := (hasSum_pi_pow_complex n hnorm_u).mul_left
    (Complex.exp (-Complex.I * ∑ i : Fin m, (b i : ℂ) * (t i : ℂ)))
  simpa only [hubbardFactor_def] using hu.tsum_eq

/-- Hubbard–Stratonovich identity in Lebesgue density form:
`partitionPhi A b q = (((2 * π) ^ (-(m : ℝ) / 2) : ℝ) : ℂ) * ∫ t,`
`Complex.exp (-Complex.I * ∑ i, b i * t i - (1 / 2) * ∑ i, t i ^ 2) *`
`∏ j, hubbardFactor A q j t ∂Measure.pi (fun _ ↦ volume)`. -/
theorem hubbard_stratonovich_lebesgue {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    {q : Fin n → ℂ} (hq : ∀ j, ‖q j‖ < 1) :
    partitionPhi A b q =
      (((2 * π) ^ (-(m : ℝ) / 2) : ℝ) : ℂ) *
        ∫ t : Fin m → ℝ,
          Complex.exp (-Complex.I * ∑ i : Fin m, (b i : ℂ) * (t i : ℂ) -
            (1 / 2 : ℂ) * ∑ i : Fin m, (t i : ℂ) ^ 2) *
            ∏ j : Fin n, hubbardFactor A q j t
          ∂(Measure.pi fun _ : Fin m ↦ (volume : Measure ℝ)) := by
  rw [hubbard_stratonovich A b hq, stdGaussianPi_eq_withDensity m]
  let w : (Fin m → ℝ) → ℝ :=
    fun t ↦ (2 * π) ^ (-(m : ℝ) / 2) * Real.exp (-(∑ i : Fin m, t i ^ 2) / 2)
  have hw_meas : Measurable (fun t ↦ ENNReal.ofReal (w t)) :=
    Measurable.ennreal_ofReal (by dsimp only [w]; fun_prop)
  have hw_nonneg : ∀ t, 0 ≤ w t := fun t ↦ by positivity
  rw [integral_withDensity_eq_integral_toReal_smul hw_meas
    (ae_of_all _ fun t ↦ ENNReal.ofReal_lt_top), ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (hw_nonneg t), Complex.real_smul]
  have hw_cast : (w t : ℂ) =
      (((2 * π) ^ (-(m : ℝ) / 2) : ℝ) : ℂ) *
        Complex.exp (-((∑ i : Fin m, (t i : ℂ) ^ 2) / 2)) := by
    dsimp only [w]
    rw [Complex.ofReal_mul, Complex.ofReal_exp]
    congr 2
    push_cast
    ring
  rw [hw_cast]
  have hexp_eq :
      Complex.exp (-((∑ i : Fin m, (t i : ℂ) ^ 2) / 2)) *
        Complex.exp (-Complex.I * ∑ i : Fin m, (b i : ℂ) * (t i : ℂ)) =
      Complex.exp (-Complex.I * ∑ i : Fin m, (b i : ℂ) * (t i : ℂ) -
        (1 / 2 : ℂ) * ∑ i : Fin m, (t i : ℂ) ^ 2) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  calc ((((2 * π) ^ (-(m : ℝ) / 2) : ℝ) : ℂ) *
        Complex.exp (-((∑ i : Fin m, (t i : ℂ) ^ 2) / 2))) *
        (Complex.exp (-Complex.I * ∑ i : Fin m, (b i : ℂ) * (t i : ℂ)) *
          ∏ j : Fin n, hubbardFactor A q j t)
      = (((2 * π) ^ (-(m : ℝ) / 2) : ℝ) : ℂ) *
          ((Complex.exp (-((∑ i : Fin m, (t i : ℂ) ^ 2) / 2)) *
            Complex.exp (-Complex.I * ∑ i : Fin m, (b i : ℂ) * (t i : ℂ))) *
            ∏ j : Fin n, hubbardFactor A q j t) := by ring
    _ = (((2 * π) ^ (-(m : ℝ) / 2) : ℝ) : ℂ) *
          (Complex.exp (-Complex.I * ∑ i : Fin m, (b i : ℂ) * (t i : ℂ) -
            (1 / 2 : ℂ) * ∑ i : Fin m, (t i : ℂ) ^ 2) *
            ∏ j : Fin n, hubbardFactor A q j t) := by
        rw [hexp_eq]

/-! ### Section 3.3 & Section 3.6: Non-vanishing of `partitionPhi` -/

private lemma norm_log_one_sub_exp_I_sum_le {m : ℕ} (a : Fin m → ℝ) (q₀ : ℂ) (hq₀ : ‖q₀‖ < 1)
    (x y : Fin m → ℝ) :
    ‖Complex.log (1 - q₀ * Complex.exp (Complex.I * ∑ i : Fin m, (a i : ℂ) * (x i : ℂ))) -
        Complex.log (1 - q₀ * Complex.exp (Complex.I * ∑ i : Fin m, (a i : ℂ) * (y i : ℂ)))‖ ≤
      (‖q₀‖ / (1 - ‖q₀‖)) * √(∑ i : Fin m, a i ^ 2) * l2Norm (x - y) := by
  let θ : (Fin m → ℝ) → ℝ := fun t ↦ ∑ i : Fin m, a i * t i
  let z : (Fin m → ℝ) → ℂ := fun t ↦ 1 - q₀ * Complex.exp (Complex.I * (θ t : ℂ))
  have hz_eq : ∀ t : Fin m → ℝ,
      1 - q₀ * Complex.exp (Complex.I * ∑ i : Fin m, (a i : ℂ) * (t i : ℂ)) = z t := fun t ↦ by
    simp only [z, θ]
    push_cast
    rfl
  rw [hz_eq x, hz_eq y]
  have hz_mem : ∀ t : Fin m → ℝ, z t ∈ Metric.closedBall (1 : ℂ) ‖q₀‖ := fun t ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hsub : z t - 1 = -(q₀ * Complex.exp (Complex.I * (θ t : ℂ))) := by simp [z]
    rw [hsub, norm_neg, norm_mul, mul_comm Complex.I (θ t : ℂ),
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hlog_lip :
      ‖Complex.log (z x) - Complex.log (z y)‖ ≤ (1 - ‖q₀‖)⁻¹ * ‖z x - z y‖ := by
    have hconv : Convex ℝ (Metric.closedBall (1 : ℂ) ‖q₀‖) := convex_closedBall 1 ‖q₀‖
    have hdiff : ∀ w ∈ Metric.closedBall (1 : ℂ) ‖q₀‖, DifferentiableAt ℂ Complex.log w := by
      intro w hw
      rw [Metric.mem_closedBall, dist_eq_norm] at hw
      have hre : 0 < w.re := by
        have h1 : 1 - ‖q₀‖ ≤ 1 - ‖w - 1‖ := sub_le_sub_left hw 1
        have h2 : 1 - ‖w - 1‖ ≤ 1 + (w - 1).re := by
          linarith [neg_le_abs (w - 1).re, Complex.abs_re_le_norm (w - 1)]
        have h3 : 1 + (w - 1).re = w.re := by simp
        linarith [sub_pos.mpr hq₀]
      exact Complex.differentiableAt_log (Complex.mem_slitPlane_iff.mpr (Or.inl hre))
    have hderiv : ∀ w ∈ Metric.closedBall (1 : ℂ) ‖q₀‖,
        ‖deriv Complex.log w‖ ≤ (1 - ‖q₀‖)⁻¹ := by
      intro w hw
      rw [Metric.mem_closedBall, dist_eq_norm] at hw
      have hre : 0 < w.re := by
        have h1 : 1 - ‖q₀‖ ≤ 1 - ‖w - 1‖ := sub_le_sub_left hw 1
        have h2 : 1 - ‖w - 1‖ ≤ 1 + (w - 1).re := by
          linarith [neg_le_abs (w - 1).re, Complex.abs_re_le_norm (w - 1)]
        have h3 : 1 + (w - 1).re = w.re := by simp
        linarith [sub_pos.mpr hq₀]
      have hw_norm : 1 - ‖q₀‖ ≤ ‖w‖ := by
        calc 1 - ‖q₀‖
            ≤ ‖(1 : ℂ)‖ - ‖1 - w‖ := by rw [norm_one, norm_sub_rev]; linarith
          _ ≤ ‖(1 : ℂ) - (1 - w)‖ := norm_sub_norm_le _ _
          _ = ‖w‖ := by simp
      rw [Complex.deriv_log (Complex.mem_slitPlane_iff.mpr (Or.inl hre)), norm_inv]
      exact inv_anti₀ (sub_pos.mpr hq₀) hw_norm
    exact Convex.norm_image_sub_le_of_norm_deriv_le hdiff hderiv hconv (hz_mem y) (hz_mem x)
  have hexp_lip : ‖Complex.exp (Complex.I * (θ x : ℂ)) - Complex.exp (Complex.I * (θ y : ℂ))‖ ≤
      |θ x - θ y| := by
    let g : ℝ → ℂ := fun s ↦ Complex.exp (Complex.I * (s : ℂ))
    have hg_deriv : ∀ s : ℝ, HasDerivAt g (Complex.I * Complex.exp (Complex.I * (s : ℂ))) s := by
      intro s
      have hlin : HasDerivAt (fun u : ℝ ↦ Complex.I * (u : ℂ)) Complex.I s := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul Complex.I
      simpa [g, mul_comm] using hlin.cexp
    have hg_norm : ∀ s : ℝ, ‖deriv g s‖ ≤ (1 : ℝ) := fun s ↦ by
      rw [(hg_deriv s).deriv, norm_mul, Complex.norm_I, one_mul,
        mul_comm Complex.I (s : ℂ), Complex.norm_exp_ofReal_mul_I]
    simpa [g, Real.norm_eq_abs] using
      Convex.norm_image_sub_le_of_norm_deriv_le
        (fun s _ ↦ (hg_deriv s).differentiableAt)
        (fun s _ ↦ hg_norm s) convex_univ (Set.mem_univ (θ y)) (Set.mem_univ (θ x))
  have hz_diff : ‖z x - z y‖ ≤ ‖q₀‖ * |θ x - θ y| := by
    have hsub : z x - z y =
        -q₀ * (Complex.exp (Complex.I * (θ x : ℂ)) - Complex.exp (Complex.I * (θ y : ℂ))) := by
      simp only [z]
      ring
    rw [hsub, norm_mul, norm_neg]
    exact mul_le_mul_of_nonneg_left hexp_lip (norm_nonneg q₀)
  have hθ_diff : |θ x - θ y| ≤ √(∑ i : Fin m, a i ^ 2) * l2Norm (x - y) := by
    have hsub : θ x - θ y = ∑ i : Fin m, a i * (x i - y i) := by
      simp only [θ, ← Finset.sum_sub_distrib, ← mul_sub]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m)) a (fun i ↦ x i - y i)
    rw [hsub, l2Norm_def]
    calc |∑ i : Fin m, a i * (x i - y i)|
        = √((∑ i : Fin m, a i * (x i - y i)) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ √((∑ i : Fin m, a i ^ 2) * ∑ i : Fin m, (x i - y i) ^ 2) := Real.sqrt_le_sqrt hcs
      _ = √(∑ i : Fin m, a i ^ 2) * √(∑ i : Fin m, (x i - y i) ^ 2) :=
          Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _
  calc ‖Complex.log (z x) - Complex.log (z y)‖
      ≤ (1 - ‖q₀‖)⁻¹ * ‖z x - z y‖ := hlog_lip
    _ ≤ (1 - ‖q₀‖)⁻¹ * (‖q₀‖ * |θ x - θ y|) :=
        mul_le_mul_of_nonneg_left hz_diff (inv_nonneg.mpr (sub_nonneg.mpr hq₀.le))
    _ = (‖q₀‖ / (1 - ‖q₀‖)) * |θ x - θ y| := by ring
    _ ≤ (‖q₀‖ / (1 - ‖q₀‖)) * (√(∑ i : Fin m, a i ^ 2) * l2Norm (x - y)) :=
        mul_le_mul_of_nonneg_left hθ_diff (div_nonneg (norm_nonneg q₀) (sub_nonneg.mpr hq₀.le))
    _ = (‖q₀‖ / (1 - ‖q₀‖)) * √(∑ i : Fin m, a i ^ 2) * l2Norm (x - y) := by ring

/-- Non-vanishing of `partitionPhi A b q` for row-sparse matrices `A` (`1 ≤ r` nonzeros per row)
satisfying the quadratic row bound `(2)` and neighborhood-column bound `(3)` of Theorem 3.3. -/
theorem partitionPhi_ne_zero {m n : ℕ} {r : ℝ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (q : Fin n → ℂ)
    (hr : 1 ≤ r) (hq : ∀ j, ‖q j‖ < 1)
    (hrow : ∀ i : Fin m, ((Finset.univ.filter fun j : Fin n ↦ A i j ≠ 0).card : ℝ) ≤ r)
    (hcond2 : ∀ i : Fin m,
      b i ^ 2 + ∑ j : Fin n, ‖q j‖ ^ 2 * A i j ^ 2 / (1 - ‖q j‖) ^ 2 ≤ 1 / (64 * (r + 1)))
    (hcond3 : ∀ k : Fin n,
      (∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ A i k ≠ 0), b i ^ 2) +
        ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ ∃ i : Fin m, A i j ≠ 0 ∧ A i k ≠ 0),
          (‖q j‖ ^ 2 / (1 - ‖q j‖) ^ 2) * ∑ i : Fin m, A i j ^ 2 ≤
        1 / (64 * (r + 1))) :
    partitionPhi A b q ≠ 0 := by
  let ψ₁ : Fin m → (Fin m → ℝ) → ℂ := fun i t ↦ -Complex.I * (b i : ℂ) * (t i : ℂ)
  let ψ₂ : Fin n → (Fin m → ℝ) → ℂ := fun j t ↦
    -Complex.log (1 - q j * Complex.exp (Complex.I * ∑ i : Fin m, (A i j : ℂ) * (t i : ℂ)))
  let ϕ : Fin (m + n) → (Fin m → ℝ) → ℂ := Fin.addCases ψ₁ ψ₂
  let L₁ : Fin m → ℝ := fun i ↦ |b i|
  let L₂ : Fin n → ℝ := fun j ↦ (‖q j‖ / (1 - ‖q j‖)) * √(∑ i : Fin m, A i j ^ 2)
  let L : Fin (m + n) → ℝ := Fin.addCases L₁ L₂
  have hL0 : ∀ k : Fin (m + n), 0 ≤ L k := by
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_)
    · simp [L, L₁]
    · simpa [L, L₂] using mul_nonneg (div_nonneg (norm_nonneg (q j)) (sub_nonneg.mpr (hq j).le))
        (Real.sqrt_nonneg _)
  have hψ₁_lip : ∀ i : Fin m, IsL2Lipschitz (L₁ i) (ψ₁ i) := by
    intro i x y
    have hsub : ψ₁ i x - ψ₁ i y = -Complex.I * (b i : ℂ) * ((x i - y i : ℝ) : ℂ) := by
      simp only [ψ₁]
      push_cast
      ring
    have hcoord : |x i - y i| ≤ l2Norm (x - y) := by
      rw [l2Norm_def]
      calc |x i - y i|
          = √((x i - y i) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ ≤ √(∑ i' : Fin m, (x i' - y i') ^ 2) :=
            Real.sqrt_le_sqrt (Finset.single_le_sum (fun i' _ ↦ sq_nonneg (x i' - y i'))
              (Finset.mem_univ i))
    rw [hsub, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hcoord (abs_nonneg _)
  have hψ₂_lip : ∀ j : Fin n, IsL2Lipschitz (L₂ j) (ψ₂ j) := by
    intro j x y
    have hsub : ψ₂ j x - ψ₂ j y =
        -(Complex.log (1 - q j * Complex.exp (Complex.I * ∑ i : Fin m, (A i j : ℂ) * (x i : ℂ))) -
          Complex.log
            (1 - q j * Complex.exp (Complex.I * ∑ i : Fin m, (A i j : ℂ) * (y i : ℂ)))) := by
      simp only [ψ₂]
      ring
    rw [hsub, norm_neg]
    exact norm_log_one_sub_exp_I_sum_le (fun i ↦ A i j) (q j) (hq j) x y
  have hϕ_lip : ∀ k : Fin (m + n), IsL2Lipschitz (L k) (ϕ k) := by
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_)
    · simpa [ϕ, L] using hψ₁_lip i
    · simpa [ϕ, L] using hψ₂_lip j
  let colSupp : Fin n → Finset (Fin m) := fun j ↦ Finset.univ.filter fun i : Fin m ↦ A i j ≠ 0
  let S : Fin (m + n) → Finset (Fin m) := Fin.addCases (fun i ↦ ({i} : Finset (Fin m))) colSupp
  have hϕ_supp : ∀ k : Fin (m + n), coordSupport (ϕ k) ⊆ S k := by
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_)
    · refine coordSupport_subset_of_dependsOn _ _ fun x y hxy ↦ ?_
      have hxi : x i = y i := hxy i (by simp [S])
      simp only [ϕ, Fin.addCases_left, ψ₁, hxi]
    · refine coordSupport_subset_of_dependsOn _ _ fun x y hxy ↦ ?_
      simp only [ϕ, Fin.addCases_right, ψ₂]
      have hsum_eq :
          (∑ i : Fin m, (A i j : ℂ) * (x i : ℂ)) = ∑ i : Fin m, (A i j : ℂ) * (y i : ℂ) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hij : A i j = 0
        · simp [hij]
        · have hiS : i ∈ S (Fin.natAdd m j) := by
            simp [S, colSupp, hij]
          rw [hxy i hiS]
      rw [hsum_eq]
  have hS_col : ∀ i : Fin m,
      ((Finset.univ.filter fun k : Fin (m + n) ↦ i ∈ S k).card : ℝ) ≤ r + 1 := by
    intro i
    have hcard : (Finset.univ.filter fun k : Fin (m + n) ↦ i ∈ S k).card ≤
        1 + (Finset.univ.filter fun j : Fin n ↦ A i j ≠ 0).card := by
      rw [Finset.card_filter, Fin.sum_univ_add]
      refine add_le_add ?_ ?_
      · calc (∑ i' : Fin m, if i ∈ S (Fin.castAdd n i') then 1 else 0)
            = ∑ i' : Fin m, if i' = i then 1 else 0 := by
              refine Finset.sum_congr rfl fun i' _ ↦ ?_
              simp [S, eq_comm]
          _ ≤ 1 := by simp
      · rw [Finset.card_filter]
        refine le_of_eq (Finset.sum_congr rfl fun j _ ↦ ?_)
        simp [S, colSupp]
    have hcast : ((Finset.univ.filter fun k : Fin (m + n) ↦ i ∈ S k).card : ℝ) ≤
        1 + ((Finset.univ.filter fun j : Fin n ↦ A i j ≠ 0).card : ℝ) := by
      exact_mod_cast hcard
    linarith [hrow i]
  have hL₁_sq : ∀ i : Fin m, L (Fin.castAdd n i) ^ 2 = b i ^ 2 := fun i ↦ by
    simp [L, L₁, sq_abs]
  have hL₂_sq : ∀ j : Fin n,
      L (Fin.natAdd m j) ^ 2 = (‖q j‖ ^ 2 / (1 - ‖q j‖) ^ 2) * ∑ i : Fin m, A i j ^ 2 :=
    fun j ↦ by
      simp only [L, Fin.addCases_right, L₂, mul_pow, div_pow,
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  have hsplit : ∀ k : Fin (m + n),
      (∑ k' ∈ Finset.univ.filter (fun k' : Fin (m + n) ↦ ¬ Disjoint (S k') (S k)), L k' ^ 2) =
        (∑ i : Fin m, if ¬ Disjoint (S (Fin.castAdd n i)) (S k) then b i ^ 2 else 0) +
        (∑ j : Fin n, if ¬ Disjoint (S (Fin.natAdd m j)) (S k) then
          (‖q j‖ ^ 2 / (1 - ‖q j‖) ^ 2) * ∑ i : Fin m, A i j ^ 2 else 0) := by
    intro k
    rw [Finset.sum_filter, Fin.sum_univ_add]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hL₁_sq i]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hL₂_sq j]
  have hsum : ∀ k : Fin (m + n),
      (∑ k' ∈ Finset.univ.filter (fun k' : Fin (m + n) ↦ ¬ Disjoint (S k') (S k)), L k' ^ 2) ≤
        1 / (64 * (r + 1)) := by
    refine Fin.addCases (fun i₀ ↦ ?_) (fun k₀ ↦ ?_)
    · rw [hsplit]
      have hleft : (∑ i : Fin m,
          if ¬ Disjoint (S (Fin.castAdd n i)) (S (Fin.castAdd n i₀)) then b i ^ 2 else 0) =
          b i₀ ^ 2 := by
        have heq : (∑ i : Fin m,
            if ¬ Disjoint (S (Fin.castAdd n i)) (S (Fin.castAdd n i₀)) then b i ^ 2 else 0) =
            ∑ i : Fin m, if i = i₀ then b i ^ 2 else 0 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [S, Fin.addCases_left, Finset.disjoint_singleton, not_not]
        rw [heq]
        simp
      have hright_eq : (∑ j : Fin n,
          if ¬ Disjoint (S (Fin.natAdd m j)) (S (Fin.castAdd n i₀)) then
            (‖q j‖ ^ 2 / (1 - ‖q j‖) ^ 2) * ∑ i : Fin m, A i j ^ 2 else 0) =
          ∑ j : Fin n, if A i₀ j ≠ 0 then
            (‖q j‖ ^ 2 / (1 - ‖q j‖) ^ 2) * ∑ i : Fin m, A i j ^ 2 else 0 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [S, Fin.addCases_right, Fin.addCases_left, Finset.disjoint_singleton_right,
          not_not, colSupp, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hleft, hright_eq]
      by_cases hzero : ∀ j : Fin n, A i₀ j = 0
      · have hright0 : (∑ j : Fin n, if A i₀ j ≠ 0 then
            (‖q j‖ ^ 2 / (1 - ‖q j‖) ^ 2) * ∑ i : Fin m, A i j ^ 2 else 0) = 0 :=
          Finset.sum_eq_zero fun j _ ↦ by simp [hzero j]
        rw [hright0, add_zero]
        have htail_nn : 0 ≤ ∑ j : Fin n, ‖q j‖ ^ 2 * A i₀ j ^ 2 / (1 - ‖q j‖) ^ 2 :=
          Finset.sum_nonneg fun _ _ ↦ by positivity
        exact (le_add_of_nonneg_right htail_nn).trans (hcond2 i₀)
      · push Not at hzero
        obtain ⟨j₀, hij₀⟩ := hzero
        have hleft_le : b i₀ ^ 2 ≤
            ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ A i j₀ ≠ 0), b i ^ 2 :=
          Finset.single_le_sum (fun _ _ ↦ sq_nonneg _)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hij₀⟩)
        have hright_le : (∑ j : Fin n, if A i₀ j ≠ 0 then
              (‖q j‖ ^ 2 / (1 - ‖q j‖) ^ 2) * ∑ i : Fin m, A i j ^ 2 else 0) ≤
            ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ ∃ i : Fin m, A i j ≠ 0 ∧ A i j₀ ≠ 0),
              (‖q j‖ ^ 2 / (1 - ‖q j‖) ^ 2) * ∑ i : Fin m, A i j ^ 2 := by
          rw [Finset.sum_filter]
          refine Finset.sum_le_sum fun j _ ↦ ?_
          by_cases hij : A i₀ j ≠ 0
          · have hex : ∃ i : Fin m, A i j ≠ 0 ∧ A i j₀ ≠ 0 := ⟨i₀, hij, hij₀⟩
            simp [hij, hex]
          · simp only [hij, ↓reduceIte]
            split_ifs
            · exact mul_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _))
                (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
            · exact le_rfl
        exact (add_le_add hleft_le hright_le).trans (hcond3 j₀)
    · rw [hsplit]
      have hleft_eq : (∑ i : Fin m,
          if ¬ Disjoint (S (Fin.castAdd n i)) (S (Fin.natAdd m k₀)) then b i ^ 2 else 0) =
          ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ A i k₀ ≠ 0), b i ^ 2 := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [S, Fin.addCases_left, Fin.addCases_right, Finset.disjoint_singleton_left,
          not_not, colSupp, Finset.mem_filter, Finset.mem_univ, true_and]
      have hright_eq : (∑ j : Fin n,
          if ¬ Disjoint (S (Fin.natAdd m j)) (S (Fin.natAdd m k₀)) then
            (‖q j‖ ^ 2 / (1 - ‖q j‖) ^ 2) * ∑ i : Fin m, A i j ^ 2 else 0) =
          ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ ∃ i : Fin m, A i j ≠ 0 ∧ A i k₀ ≠ 0),
            (‖q j‖ ^ 2 / (1 - ‖q j‖) ^ 2) * ∑ i : Fin m, A i j ^ 2 := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hiff : ¬ Disjoint (S (Fin.natAdd m j)) (S (Fin.natAdd m k₀)) ↔
            ∃ i : Fin m, A i j ≠ 0 ∧ A i k₀ ≠ 0 := by
          simp only [S, Fin.addCases_right, Finset.not_disjoint_iff, colSupp, Finset.mem_filter,
            Finset.mem_univ, true_and]
        simp only [hiff]
      rw [hleft_eq, hright_eq]
      exact hcond3 k₀
  have hc : (1 : ℝ) ≤ r + 1 := by linarith
  have hne := gaussian_integral_ne_zero_of_support_subset hc ϕ S L hL0 hϕ_lip hϕ_supp hS_col hsum
  have hint_eq :
      (∫ t : Fin m → ℝ, Complex.exp (∑ k : Fin (m + n), ϕ k t) ∂stdGaussianPi m) =
        partitionPhi A b q := by
    rw [hubbard_stratonovich A b hq]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    dsimp only [ϕ]
    rw [Fin.sum_univ_add]
    simp only [Fin.addCases_left, Fin.addCases_right]
    rw [Complex.exp_add]
    congr 1
    · congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [ψ₁]
      ring
    · rw [Complex.exp_sum]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hw_ne :
          1 - q j * Complex.exp (Complex.I * ∑ i : Fin m, (A i j : ℂ) * (t i : ℂ)) ≠ 0 := by
        have hpos :
            0 < ‖1 - q j * Complex.exp (Complex.I * ∑ i : Fin m, (A i j : ℂ) * (t i : ℂ))‖ :=
          lt_of_lt_of_le (sub_pos.mpr (hq j)) (one_sub_norm_le_norm_hubbardDenom A q j t)
        exact norm_pos_iff.mp hpos
      dsimp only [ψ₂]
      rw [Complex.exp_neg, Complex.exp_log hw_ne, hubbardFactor_def]
  rwa [hint_eq] at hne

/-- Combined non-vanishing and upper norm bound for `partitionPhi A b q`. -/
theorem partitionPhi_ne_zero_and_norm_le {m n : ℕ} {r : ℝ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (q : Fin n → ℂ)
    (hr : 1 ≤ r) (hq : ∀ j, ‖q j‖ < 1)
    (hrow : ∀ i : Fin m, ((Finset.univ.filter fun j : Fin n ↦ A i j ≠ 0).card : ℝ) ≤ r)
    (hcond2 : ∀ i : Fin m,
      b i ^ 2 + ∑ j : Fin n, ‖q j‖ ^ 2 * A i j ^ 2 / (1 - ‖q j‖) ^ 2 ≤ 1 / (64 * (r + 1)))
    (hcond3 : ∀ k : Fin n,
      (∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ A i k ≠ 0), b i ^ 2) +
        ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ ∃ i : Fin m, A i j ≠ 0 ∧ A i k ≠ 0),
          (‖q j‖ ^ 2 / (1 - ‖q j‖) ^ 2) * ∑ i : Fin m, A i j ^ 2 ≤
        1 / (64 * (r + 1))) :
    0 < ‖partitionPhi A b q‖ ∧ ‖partitionPhi A b q‖ ≤ ∏ j : Fin n, (1 - ‖q j‖)⁻¹ :=
  ⟨norm_pos_iff.mpr (partitionPhi_ne_zero A b q hr hq hrow hcond2 hcond3),
    norm_partitionPhi_le A b hq⟩

/-- Scaling remark: for any `(A, b, q)` with `‖q j‖ < 1` and row-sparsity bound `r ≥ 1`, there
exists `s > 0` preserving `polyhedron A b` such that `(s • A, s • b, q)` satisfies the hypotheses
and non-vanishing conclusion of Theorem 3.3. -/
theorem exists_scale_satisfies_theorem_3_3 {m n : ℕ} {r : ℝ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (q : Fin n → ℂ)
    (hr : 1 ≤ r) (hq : ∀ j, ‖q j‖ < 1)
    (hrow : ∀ i : Fin m, ((Finset.univ.filter fun j : Fin n ↦ A i j ≠ 0).card : ℝ) ≤ r) :
    ∃ s : ℝ, 0 < s ∧ polyhedron (s • A) (s • b) = polyhedron A b ∧
      (∀ i : Fin m, ((Finset.univ.filter fun j : Fin n ↦ (s • A) i j ≠ 0).card : ℝ) ≤ r) ∧
      (∀ i : Fin m,
        (s • b) i ^ 2 + ∑ j : Fin n, ‖q j‖ ^ 2 * (s • A) i j ^ 2 / (1 - ‖q j‖) ^ 2 ≤
          1 / (64 * (r + 1))) ∧
      (∀ k : Fin n,
        (∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ (s • A) i k ≠ 0), (s • b) i ^ 2) +
          ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ ∃ i : Fin m,
            (s • A) i j ≠ 0 ∧ (s • A) i k ≠ 0),
            (‖q j‖ ^ 2 / (1 - ‖q j‖) ^ 2) * ∑ i : Fin m, (s • A) i j ^ 2 ≤
          1 / (64 * (r + 1))) ∧
      partitionPhi (s • A) (s • b) q ≠ 0 := by
  let B : ℝ := 1 / (64 * (r + 1))
  have hB_pos : 0 < B := by positivity
  let Mb : ℝ := ∑ i : Fin m, b i ^ 2
  let MA : ℝ := ∑ j : Fin n, (‖q j‖ ^ 2 / (1 - ‖q j‖) ^ 2) * ∑ i : Fin m, A i j ^ 2
  have hMb_nn : 0 ≤ Mb := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hMA_nn : 0 ≤ MA := Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  let denom : ℝ := Mb + MA + 1
  have hdenom_pos : 0 < denom := by positivity
  let s : ℝ := √(B / denom)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (div_pos hB_pos hdenom_pos)
  have hs_sq : s ^ 2 = B / denom := Real.sq_sqrt (div_nonneg hB_pos.le hdenom_pos.le)
  have hrow_s : ∀ i : Fin m,
      ((Finset.univ.filter fun j : Fin n ↦ (s • A) i j ≠ 0).card : ℝ) ≤ r := by
    intro i
    have hfilt : (Finset.univ.filter fun j : Fin n ↦ (s • A) i j ≠ 0) =
        Finset.univ.filter fun j : Fin n ↦ A i j ≠ 0 := by
      ext j
      simp [hs_pos.ne']
    rw [hfilt]
    exact hrow i
  have hscale_bound : s ^ 2 * (Mb + MA) ≤ B := by
    rw [hs_sq]
    calc (B / denom) * (Mb + MA)
        = B * ((Mb + MA) / denom) := by ring
      _ ≤ B * 1 := mul_le_mul_of_nonneg_left ((div_le_one hdenom_pos).mpr (by linarith)) hB_pos.le
      _ = B := mul_one B
  have hcond2_s : ∀ i : Fin m,
      (s • b) i ^ 2 + ∑ j : Fin n, ‖q j‖ ^ 2 * (s • A) i j ^ 2 / (1 - ‖q j‖) ^ 2 ≤ B := by
    intro i
    have hscale_eq :
        (s • b) i ^ 2 + ∑ j : Fin n, ‖q j‖ ^ 2 * (s • A) i j ^ 2 / (1 - ‖q j‖) ^ 2 =
          s ^ 2 * (b i ^ 2 + ∑ j : Fin n, ‖q j‖ ^ 2 * A i j ^ 2 / (1 - ‖q j‖) ^ 2) := by
      simp_rw [Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, mul_pow, mul_add, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    have hbi_le : b i ^ 2 ≤ Mb := Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
    have hA_le : (∑ j : Fin n, ‖q j‖ ^ 2 * A i j ^ 2 / (1 - ‖q j‖) ^ 2) ≤ MA := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hterm : ‖q j‖ ^ 2 * A i j ^ 2 / (1 - ‖q j‖) ^ 2 =
          (‖q j‖ ^ 2 / (1 - ‖q j‖) ^ 2) * A i j ^ 2 := by ring
      rw [hterm]
      exact mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (f := fun i' : Fin m ↦ A i' j ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))
        (div_nonneg (sq_nonneg _) (sq_nonneg _))
    rw [hscale_eq]
    exact (mul_le_mul_of_nonneg_left (add_le_add hbi_le hA_le) (sq_nonneg s)).trans hscale_bound
  have hcond3_s : ∀ k : Fin n,
      (∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ (s • A) i k ≠ 0), (s • b) i ^ 2) +
        ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ ∃ i : Fin m,
          (s • A) i j ≠ 0 ∧ (s • A) i k ≠ 0),
          (‖q j‖ ^ 2 / (1 - ‖q j‖) ^ 2) * ∑ i : Fin m, (s • A) i j ^ 2 ≤
        B := by
    intro k
    have hfilt1 : (Finset.univ.filter fun i : Fin m ↦ (s • A) i k ≠ 0) =
        Finset.univ.filter fun i : Fin m ↦ A i k ≠ 0 := by
      ext i
      simp [hs_pos.ne']
    have hfilt2 :
        (Finset.univ.filter fun j : Fin n ↦ ∃ i : Fin m, (s • A) i j ≠ 0 ∧ (s • A) i k ≠ 0) =
          Finset.univ.filter fun j : Fin n ↦ ∃ i : Fin m, A i j ≠ 0 ∧ A i k ≠ 0 := by
      ext j
      simp [hs_pos.ne']
    rw [hfilt1, hfilt2]
    have hs1 : (∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ A i k ≠ 0), (s • b) i ^ 2) =
        s ^ 2 * ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ A i k ≠ 0), b i ^ 2 := by
      simp_rw [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
    have hs2 :
        (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ ∃ i : Fin m, A i j ≠ 0 ∧ A i k ≠ 0),
          (‖q j‖ ^ 2 / (1 - ‖q j‖) ^ 2) * ∑ i : Fin m, (s • A) i j ^ 2) =
          s ^ 2 * ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ ∃ i : Fin m, A i j ≠ 0 ∧ A i k ≠ 0),
            (‖q j‖ ^ 2 / (1 - ‖q j‖) ^ 2) * ∑ i : Fin m, A i j ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hsum_j : ∑ i : Fin m, (s • A) i j ^ 2 = s ^ 2 * ∑ i : Fin m, A i j ^ 2 := by
        simp_rw [Matrix.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
      rw [hsum_j]
      ring
    have hscale_eq :
        (∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ A i k ≠ 0), (s • b) i ^ 2) +
          ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ ∃ i : Fin m, A i j ≠ 0 ∧ A i k ≠ 0),
            (‖q j‖ ^ 2 / (1 - ‖q j‖) ^ 2) * ∑ i : Fin m, (s • A) i j ^ 2 =
          s ^ 2 * ((∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ A i k ≠ 0), b i ^ 2) +
            ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ ∃ i : Fin m, A i j ≠ 0 ∧ A i k ≠ 0),
              (‖q j‖ ^ 2 / (1 - ‖q j‖) ^ 2) * ∑ i : Fin m, A i j ^ 2) := by
      rw [hs1, hs2, ← mul_add]
    have h1_le : (∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ A i k ≠ 0), b i ^ 2) ≤ Mb :=
      Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
    have h2_le :
        (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ ∃ i : Fin m, A i j ≠ 0 ∧ A i k ≠ 0),
          (‖q j‖ ^ 2 / (1 - ‖q j‖) ^ 2) * ∑ i : Fin m, A i j ^ 2) ≤ MA :=
      Finset.sum_le_univ_sum_of_nonneg fun _ ↦
        mul_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _))
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    rw [hscale_eq]
    exact (mul_le_mul_of_nonneg_left (add_le_add h1_le h2_le) (sq_nonneg s)).trans hscale_bound
  exact ⟨s, hs_pos, polyhedron_smul A b hs_pos.ne', hrow_s, hcond2_s, hcond3_s,
    partitionPhi_ne_zero (s • A) (s • b) q hr hq hrow_s hcond2_s hcond3_s⟩

/-! ### Section 3.4: Parametric partition function `gPoly`, derivatives, and approximation -/

/-- Normalized parametric partition function
`g(z) = exp(1/2 * ∑ i, b i ^ 2) * partitionPhi A b (fun j ↦ z * q j)`. -/
noncomputable def gPoly {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (q : Fin n → ℂ) (z : ℂ) : ℂ :=
  Complex.exp ((1 / 2 : ℝ) * ∑ i : Fin m, (b i : ℂ) ^ 2) *
    partitionPhi A b (fun j ↦ z * q j)

theorem gPoly_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (q : Fin n → ℂ) (z : ℂ) :
    gPoly A b q z =
      Complex.exp ((1 / 2 : ℝ) * ∑ i : Fin m, (b i : ℂ) ^ 2) *
        partitionPhi A b (fun j ↦ z * q j) := rfl

@[grind =]
theorem gPoly_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (q : Fin n → ℂ) (z : ℂ) :
    gPoly A b q z =
      Complex.exp ((1 / 2 : ℝ) * ∑ i : Fin m, (b i : ℂ) ^ 2) *
        partitionPhi A b (fun j ↦ z * q j) := rfl

@[simp]
theorem gPoly_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (q : Fin n → ℂ) :
    gPoly A b q 0 = 1 := by
  rw [gPoly_def]
  have hq0 : (fun j : Fin n ↦ (0 : ℂ) * q j) = 0 := by ext j; simp
  rw [hq0, partitionPhi_zero_q]
  push_cast
  rw [← Complex.exp_add]
  simp

@[simp]
theorem gPoly_one {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (q : Fin n → ℂ) :
    gPoly A b q 1 =
      Complex.exp ((1 / 2 : ℝ) * ∑ i : Fin m, (b i : ℂ) ^ 2) * partitionPhi A b q := by
  simp [gPoly_def]

private noncomputable def gPolyCoeff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (q : Fin n → ℂ) (k : ℕ) : ℂ :=
  Complex.exp ((1 / 2 : ℝ) * ∑ i : Fin m, (b i : ℂ) ^ 2) *
    ∑ x ∈ (Fintype.piFinset fun _ : Fin n ↦ Finset.range (k + 1)).filter
        (fun x ↦ ∑ j : Fin n, x j = k),
      (Real.exp (-(1 / 2 : ℝ) * quadPenalty A b (natCastVec x)) : ℂ) *
        ∏ j : Fin n, q j ^ x j

private lemma hasFPowerSeriesOnBall_gPoly {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (q : Fin n → ℂ) {R : ℝ} (hR : 0 < R) (hqR : ∀ j : Fin n, R * ‖q j‖ < 1) :
    HasFPowerSeriesOnBall (gPoly A b q)
      (FormalMultilinearSeries.ofScalars ℂ (gPolyCoeff A b q)) 0 (ENNReal.ofReal R) := by
  let c : ℕ → ℂ := gPolyCoeff A b q
  let p : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ c
  let rNN : ℝ≥0 := ⟨R, hR.le⟩
  have hr_eq : (rNN : ℝ≥0∞) = ENNReal.ofReal R := (ENNReal.ofReal_eq_coe_nnreal hR.le).symm
  let C0 : ℝ := ‖Complex.exp ((1 / 2 : ℝ) * ∑ i : Fin m, (b i : ℂ) ^ 2)‖
  have hC0_nn : 0 ≤ C0 := norm_nonneg _
  have hdom_sum := hasSum_pi_pow_real (fun _ ↦ mul_nonneg hR.le (norm_nonneg _)) hqR
  have hrad : (rNN : ℝ≥0∞) ≤ p.radius := by
    refine p.le_radius_of_bound (C0 * ∏ j : Fin n, (1 - R * ‖q j‖)⁻¹) fun k ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_norm]
    let Sk : Finset (Fin n → ℕ) :=
      (Fintype.piFinset fun _ : Fin n ↦ Finset.range (k + 1)).filter
        (fun x ↦ ∑ j : Fin n, x j = k)
    have hck : ‖c k‖ * R ^ k ≤ C0 * ∑ x ∈ Sk, ∏ j : Fin n, (R * ‖q j‖) ^ x j := by
      dsimp only [c, gPolyCoeff, C0]
      rw [norm_mul, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hC0_nn
      have hmul_eq :
          (∑ x ∈ Sk, (Real.exp (-(1 / 2 : ℝ) * quadPenalty A b (natCastVec x)) : ℂ) *
              ∏ j : Fin n, q j ^ x j) * ((R ^ k : ℝ) : ℂ) =
            ∑ x ∈ Sk, (Real.exp (-(1 / 2 : ℝ) * quadPenalty A b (natCastVec x)) : ℂ) *
              (∏ j : Fin n, q j ^ x j) * ((R ^ k : ℝ) : ℂ) :=
        Finset.sum_mul _ _ _
      rw [← Real.norm_of_nonneg (pow_nonneg hR.le k), ← Complex.norm_real, ← norm_mul, hmul_eq]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x hx ↦ ?_)
      have hdeg : ∑ j : Fin n, x j = k := (Finset.mem_filter.mp hx).2
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
        Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hR.le k), norm_prod]
      have hexp_le : Real.exp (-(1 / 2 : ℝ) * quadPenalty A b (natCastVec x)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [quadPenalty_nonneg A b (natCastVec x)])
      have hpow_eq : (∏ j : Fin n, ‖q j‖ ^ x j) * R ^ k = ∏ j : Fin n, (R * ‖q j‖) ^ x j := by
        simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
        ring
      have hprod_norm : (∏ j : Fin n, ‖q j ^ x j‖) = ∏ j : Fin n, ‖q j‖ ^ x j :=
        Finset.prod_congr rfl fun j _ ↦ norm_pow (q j) (x j)
      rw [hprod_norm]
      calc Real.exp (-(1 / 2 : ℝ) * quadPenalty A b (natCastVec x)) *
            (∏ j : Fin n, ‖q j‖ ^ x j) * R ^ k
          ≤ 1 * ((∏ j : Fin n, ‖q j‖ ^ x j) * R ^ k) := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_right hexp_le
              (mul_nonneg (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg _) _)
                (pow_nonneg hR.le k))
        _ = ∏ j : Fin n, (R * ‖q j‖) ^ x j := by rw [one_mul, hpow_eq]
    have hsum_le : ∑ x ∈ Sk, ∏ j : Fin n, (R * ‖q j‖) ^ x j ≤ ∏ j : Fin n, (1 - R * ‖q j‖)⁻¹ :=
      (hdom_sum.summable.sum_le_tsum Sk fun x _ ↦
        Finset.prod_nonneg fun _ _ ↦ pow_nonneg (mul_nonneg hR.le (norm_nonneg _)) _).trans_eq
        hdom_sum.tsum_eq
    exact hck.trans (mul_le_mul_of_nonneg_left hsum_le hC0_nn)
  rw [← hr_eq]
  refine ⟨hrad, ENNReal.coe_pos.mpr hR, fun {z} hz ↦ ?_⟩
  have hz_norm : ‖z‖ < R := by
    rw [hr_eq, Metric.mem_eball, edist_zero_right, ← ofReal_norm,
      ENNReal.ofReal_lt_ofReal_iff hR] at hz
    exact hz
  simp only [zero_add, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
  have hzq : ∀ j : Fin n, ‖z * q j‖ < 1 := fun j ↦ by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right hz_norm.le (norm_nonneg _)).trans_lt (hqR j)
  let u : (Fin n → ℕ) → ℂ := fun x ↦
    Complex.exp ((1 / 2 : ℝ) * ∑ i : Fin m, (b i : ℂ) ^ 2) *
      ((Real.exp (-(1 / 2 : ℝ) * quadPenalty A b (natCastVec x)) : ℂ) *
        ∏ j : Fin n, (z * q j) ^ x j)
  have hu_sum : Summable u := (summable_partitionPhi A b hzq).mul_left _
  have hu_tsum : ∑' x : Fin n → ℕ, u x = gPoly A b q z := by
    dsimp only [u, gPoly]
    rw [tsum_mul_left, partitionPhi_def]
  let deg : (Fin n → ℕ) → ℕ := fun x ↦ ∑ j : Fin n, x j
  have hfib : HasSum (fun k : ℕ ↦ ∑' x : deg ⁻¹' {k}, u x) (∑' x : Fin n → ℕ, u x) := by
    have h1 := hu_sum.hasSum
    let eqv := Equiv.sigmaFiberEquiv deg
    have h2 : HasSum (fun p : Σ k : ℕ, deg ⁻¹' {k} ↦ u p.2) (∑' x : Fin n → ℕ, u x) :=
      eqv.hasSum_iff.mpr h1
    exact h2.sigma fun k ↦ (hu_sum.subtype _).hasSum
  rw [hu_tsum] at hfib
  refine hfib.congr_fun fun k ↦ ?_
  let Sk : Finset (Fin n → ℕ) :=
    (Fintype.piFinset fun _ : Fin n ↦ Finset.range (k + 1)).filter
      (fun x ↦ ∑ j : Fin n, x j = k)
  have hset_eq : (deg ⁻¹' {k} : Set (Fin n → ℕ)) = (Sk : Set (Fin n → ℕ)) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Finset.mem_coe, Finset.mem_filter,
      Fintype.mem_piFinset, Finset.mem_range, deg, Sk]
    refine ⟨fun hx ↦ ⟨fun j ↦ ?_, hx⟩, fun hx ↦ hx.2⟩
    have hle : x j ≤ ∑ j' : Fin n, x j' :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
    omega
  have hsub_sum : (∑' x : deg ⁻¹' {k}, u x) = ∑ x ∈ Sk, u x := by
    rw [tsum_congr_set_coe u hset_eq, Finset.tsum_subtype' Sk u]
  rw [hsub_sum]
  dsimp only [c, gPolyCoeff, u]
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hdeg : ∑ j : Fin n, x j = k := (Finset.mem_filter.mp hx).2
  have hprod : ∏ j : Fin n, (z * q j) ^ x j = (∏ j : Fin n, q j ^ x j) * z ^ k := by
    simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
    ring
  rw [hprod]
  ring

private lemma exists_radius_gt_mul_norm_lt_one {n : ℕ} (q : Fin n → ℂ) {ρ : ℝ}
    (hq : ∀ j, ρ * ‖q j‖ < 1) :
    ∃ R : ℝ, ρ < R ∧ ∀ j : Fin n, R * ‖q j‖ < 1 := by
  suffices h : ∀ s : Finset (Fin n), ∃ R : ℝ, ρ < R ∧ ∀ j ∈ s, R * ‖q j‖ < 1 by
    simpa using h Finset.univ
  intro s
  induction s using Finset.induction with
  | empty => exact ⟨ρ + 1, by linarith, fun _ hj ↦ (Finset.notMem_empty _ hj).elim⟩
  | @insert j s _ ih =>
      obtain ⟨R₁, hρR₁, hR₁⟩ := ih
      by_cases hqj : ‖q j‖ = 0
      · refine ⟨R₁, hρR₁, fun i hi ↦ ?_⟩
        rcases Finset.mem_insert.mp hi with rfl | his
        · simp [hqj]
        · exact hR₁ i his
      · have hqj_pos : 0 < ‖q j‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hqj)
        have hlt_inv : ρ < 1 / ‖q j‖ := (lt_div_iff₀ hqj_pos).mpr (hq j)
        let R : ℝ := min R₁ ((ρ + 1 / ‖q j‖) / 2)
        have hρR : ρ < R := lt_min hρR₁ (by linarith)
        refine ⟨R, hρR, fun i hi ↦ ?_⟩
        rcases Finset.mem_insert.mp hi with rfl | his
        · have hR_lt : R < 1 / ‖q i‖ := (min_le_right _ _).trans_lt (by linarith)
          exact (lt_div_iff₀ hqj_pos).mp hR_lt
        · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)).trans_lt (hR₁ i his)

/-- Holomorphicity of `gPoly A b q` on `Metric.closedBall 0 ρ` whenever `0 ≤ ρ` and
`∀ j, ρ * ‖q j‖ < 1`. -/
theorem differentiableOn_gPoly {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (q : Fin n → ℂ) {ρ : ℝ} (hρ : 0 ≤ ρ) (hq : ∀ j, ρ * ‖q j‖ < 1) :
    DifferentiableOn ℂ (gPoly A b q) (Metric.closedBall 0 ρ) := by
  obtain ⟨R, hρR, hqR⟩ := exists_radius_gt_mul_norm_lt_one q hq
  have hR_pos : 0 < R := lt_of_le_of_lt hρ hρR
  have hp := hasFPowerSeriesOnBall_gPoly A b q hR_pos hqR
  have hball_eq : Metric.eball (0 : ℂ) (ENNReal.ofReal R) = Metric.ball (0 : ℂ) R := by
    rw [ENNReal.ofReal_eq_coe_nnreal hR_pos.le, Metric.eball_coe]
    rfl
  have hdiff_ball : DifferentiableOn ℂ (gPoly A b q) (Metric.ball 0 R) := by
    simpa [hball_eq] using hp.differentiableOn
  exact hdiff_ball.mono (Metric.closedBall_subset_ball hρR)

/-- Explicit formula for the `k`-th derivative of `gPoly A b q` at `0`:
`iteratedDeriv k (gPoly A b q) 0 = k! * exp(1/2 * ∑ i, b i ^ 2) *`
`∑ x with ∑ j, x j = k, exp(-1/2 * quadPenalty A b x) * ∏ j, q j ^ x j`. -/
theorem iteratedDeriv_gPoly_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (q : Fin n → ℂ) (k : ℕ) :
    iteratedDeriv k (gPoly A b q) 0 =
      (Nat.factorial k : ℂ) * Complex.exp ((1 / 2 : ℝ) * ∑ i : Fin m, (b i : ℂ) ^ 2) *
        ∑ x ∈ (Fintype.piFinset fun _ : Fin n ↦ Finset.range (k + 1)).filter
            (fun x ↦ ∑ j : Fin n, x j = k),
          (Real.exp (-(1 / 2 : ℝ) * quadPenalty A b (natCastVec x)) : ℂ) *
            ∏ j : Fin n, q j ^ x j := by
  let R : ℝ := (2 * (1 + ∑ j : Fin n, ‖q j‖))⁻¹
  have hdenom_pos : 0 < 2 * (1 + ∑ j : Fin n, ‖q j‖) := by
    have hsum_nn : 0 ≤ ∑ j : Fin n, ‖q j‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    linarith
  have hR_pos : 0 < R := inv_pos.mpr hdenom_pos
  have hqR : ∀ j : Fin n, R * ‖q j‖ < 1 := by
    intro j
    have hj_le : ‖q j‖ ≤ ∑ i : Fin n, ‖q i‖ :=
      Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ j)
    rw [inv_mul_lt_iff₀ hdenom_pos]
    linarith
  have hp := hasFPowerSeriesOnBall_gPoly A b q hR_pos hqR
  have hq := hp.analyticAt.hasFPowerSeriesAt
  have heq_series := HasFPowerSeriesAt.eq_formalMultilinearSeries hp.hasFPowerSeriesAt hq
  have hcoeff : gPolyCoeff A b q k = iteratedDeriv k (gPoly A b q) 0 / (Nat.factorial k : ℂ) :=
    congrFun (FormalMultilinearSeries.ofScalars_series_injective ℂ ℂ heq_series) k
  have hfac_ne : (Nat.factorial k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [eq_div_iff hfac_ne] at hcoeff
  rw [← hcoeff]
  dsimp only [gPolyCoeff]
  ring

private lemma div_one_sub_mono {x y : ℝ} (hxy : x ≤ y) (hy1 : y < 1) :
    x / (1 - x) ≤ y / (1 - y) := by
  have h1x : 0 < 1 - x := by linarith
  have h1y : 0 < 1 - y := by linarith
  rw [div_le_div_iff₀ h1x h1y]
  nlinarith

/-- Repaired non-vanishing and upper bound on `Metric.closedBall 0 ρ` for `gPoly A b q`:
`gPoly A b q z ≠ 0` and `‖gPoly A b q z‖ ≤ Real.exp (1/2 * ∑ i, b i ^ 2) * ∏ j, (1 - ρ * ‖q j‖)⁻¹`.
-/
theorem gPoly_ne_zero_and_norm_le_repaired {m n : ℕ} {r : ℝ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (q : Fin n → ℂ)
    {ρ : ℝ} (hρ : 1 < ρ) (hr : 1 ≤ r)
    (hq : ∀ j, ‖(ρ : ℂ) * q j‖ < 1)
    (hrow : ∀ i : Fin m, ((Finset.univ.filter fun j : Fin n ↦ A i j ≠ 0).card : ℝ) ≤ r)
    (hcond2 : ∀ i : Fin m,
      b i ^ 2 +
          ∑ j : Fin n, ‖(ρ : ℂ) * q j‖ ^ 2 * A i j ^ 2 / (1 - ‖(ρ : ℂ) * q j‖) ^ 2 ≤
        1 / (64 * (r + 1)))
    (hcond3 : ∀ k : Fin n,
      (∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ A i k ≠ 0), b i ^ 2) +
        ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ ∃ i : Fin m, A i j ≠ 0 ∧ A i k ≠ 0),
          (‖(ρ : ℂ) * q j‖ ^ 2 / (1 - ‖(ρ : ℂ) * q j‖) ^ 2) * ∑ i : Fin m, A i j ^ 2 ≤
        1 / (64 * (r + 1)))
    {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) ρ) :
    gPoly A b q z ≠ 0 ∧
      ‖gPoly A b q z‖ ≤
        Real.exp ((1 / 2 : ℝ) * ∑ i : Fin m, b i ^ 2) * ∏ j : Fin n, (1 - ρ * ‖q j‖)⁻¹ := by
  have hρ_pos : 0 < ρ := by linarith
  have hz_norm : ‖z‖ ≤ ρ := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
  have hρq_norm : ∀ j : Fin n, ‖(ρ : ℂ) * q j‖ = ρ * ‖q j‖ := fun j ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le]
  have hzq_le : ∀ j : Fin n, ‖z * q j‖ ≤ ρ * ‖q j‖ := fun j ↦ by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right hz_norm (norm_nonneg _)
  have hzq_lt : ∀ j : Fin n, ‖z * q j‖ < 1 := fun j ↦
    (hzq_le j).trans_lt (by rw [← hρq_norm j]; exact hq j)
  have hfrac_le : ∀ j : Fin n,
      ‖z * q j‖ ^ 2 / (1 - ‖z * q j‖) ^ 2 ≤
        ‖(ρ : ℂ) * q j‖ ^ 2 / (1 - ‖(ρ : ℂ) * q j‖) ^ 2 := fun j ↦ by
    have hdiv : ‖z * q j‖ / (1 - ‖z * q j‖) ≤ ‖(ρ : ℂ) * q j‖ / (1 - ‖(ρ : ℂ) * q j‖) :=
      div_one_sub_mono (by rw [hρq_norm j]; exact hzq_le j) (hq j)
    have hdiv_nn : 0 ≤ ‖z * q j‖ / (1 - ‖z * q j‖) :=
      div_nonneg (norm_nonneg _) (sub_nonneg.mpr (hzq_lt j).le)
    simpa only [div_pow] using pow_le_pow_left₀ hdiv_nn hdiv 2
  have hcond2_z : ∀ i : Fin m,
      b i ^ 2 + ∑ j : Fin n, ‖z * q j‖ ^ 2 * A i j ^ 2 / (1 - ‖z * q j‖) ^ 2 ≤
        1 / (64 * (r + 1)) := by
    intro i
    have hsum_le :
        (∑ j : Fin n, ‖z * q j‖ ^ 2 * A i j ^ 2 / (1 - ‖z * q j‖) ^ 2) ≤
          ∑ j : Fin n, ‖(ρ : ℂ) * q j‖ ^ 2 * A i j ^ 2 / (1 - ‖(ρ : ℂ) * q j‖) ^ 2 := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have h1 : ‖z * q j‖ ^ 2 * A i j ^ 2 / (1 - ‖z * q j‖) ^ 2 =
          (‖z * q j‖ ^ 2 / (1 - ‖z * q j‖) ^ 2) * A i j ^ 2 := by ring
      have h2 : ‖(ρ : ℂ) * q j‖ ^ 2 * A i j ^ 2 / (1 - ‖(ρ : ℂ) * q j‖) ^ 2 =
          (‖(ρ : ℂ) * q j‖ ^ 2 / (1 - ‖(ρ : ℂ) * q j‖) ^ 2) * A i j ^ 2 := by ring
      rw [h1, h2]
      exact mul_le_mul_of_nonneg_right (hfrac_le j) (sq_nonneg _)
    exact (add_le_add le_rfl hsum_le).trans (hcond2 i)
  have hcond3_z : ∀ k : Fin n,
      (∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ A i k ≠ 0), b i ^ 2) +
        ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ ∃ i : Fin m, A i j ≠ 0 ∧ A i k ≠ 0),
          (‖z * q j‖ ^ 2 / (1 - ‖z * q j‖) ^ 2) * ∑ i : Fin m, A i j ^ 2 ≤
        1 / (64 * (r + 1)) := by
    intro k
    have hsum_le :
        (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ ∃ i : Fin m, A i j ≠ 0 ∧ A i k ≠ 0),
            (‖z * q j‖ ^ 2 / (1 - ‖z * q j‖) ^ 2) * ∑ i : Fin m, A i j ^ 2) ≤
          ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ ∃ i : Fin m, A i j ≠ 0 ∧ A i k ≠ 0),
            (‖(ρ : ℂ) * q j‖ ^ 2 / (1 - ‖(ρ : ℂ) * q j‖) ^ 2) * ∑ i : Fin m, A i j ^ 2 :=
      Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_right (hfrac_le j) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    exact (add_le_add le_rfl hsum_le).trans (hcond3 k)
  obtain ⟨hphi_pos, hphi_le⟩ :=
    partitionPhi_ne_zero_and_norm_le A b (fun j ↦ z * q j) hr hzq_lt hrow hcond2_z hcond3_z
  have hexp_norm : ‖Complex.exp ((1 / 2 : ℝ) * ∑ i : Fin m, (b i : ℂ) ^ 2)‖ =
      Real.exp ((1 / 2 : ℝ) * ∑ i : Fin m, b i ^ 2) := by
    rw [Complex.norm_exp]
    congr 1
    have hre : ((1 / 2 : ℝ) * ∑ i : Fin m, (b i : ℂ) ^ 2) =
        (((1 / 2 : ℝ) * ∑ i : Fin m, b i ^ 2 : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [hre, Complex.ofReal_re]
  refine ⟨mul_ne_zero (Complex.exp_ne_zero _) (norm_pos_iff.mp hphi_pos), ?_⟩
  rw [gPoly_def, norm_mul, hexp_norm]
  refine mul_le_mul_of_nonneg_left (hphi_le.trans ?_) (Real.exp_pos _).le
  refine Finset.prod_le_prod₀ (fun j _ ↦ inv_nonneg.mpr (sub_nonneg.mpr (hzq_lt j).le))
    fun j _ ↦ ?_
  have h1ρq : 0 < 1 - ρ * ‖q j‖ := sub_pos.mpr (by rw [← hρq_norm j]; exact hq j)
  exact inv_anti₀ h1ρq (sub_le_sub_left (hzq_le j) 1)

private lemma half_sum_sq_le_div_256 {m : ℕ} {r : ℝ} (hr : 1 ≤ r)
    {b : Fin m → ℝ} (hb : ∀ i : Fin m, b i ^ 2 ≤ 1 / (64 * (r + 1))) :
    (1 / 2 : ℝ) * ∑ i : Fin m, b i ^ 2 ≤ (m : ℝ) / 256 := by
  have hB_le : 1 / (64 * (r + 1)) ≤ 1 / 128 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  calc (1 / 2 : ℝ) * ∑ i : Fin m, b i ^ 2
      ≤ (1 / 2 : ℝ) * ∑ _i : Fin m, (1 / 128 : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ (hb i).trans hB_le)
          (by norm_num)
    _ = (m : ℝ) / 256 := by simp; ring

private lemma inv_one_sub_mul_le_div {ρ u : ℝ} (hρ : 1 < ρ) (hu : ρ ^ 2 * u ≤ 1) :
    (1 - ρ * u)⁻¹ ≤ ρ / (ρ - 1) := by
  have hρ_pos : 0 < ρ := by linarith
  have hρ1_pos : 0 < ρ - 1 := by linarith
  have hρu_lt : ρ * u < 1 := by nlinarith
  rw [inv_eq_one_div, div_le_div_iff₀ (sub_pos.mpr hρu_lt) hρ1_pos]
  nlinarith

/-- Repaired coarse upper bound on `Metric.closedBall 0 ρ` when `∀ j, ρ ^ 2 * ‖q j‖ ≤ 1`:
`‖gPoly A b q z‖ ≤ Real.exp ((m : ℝ) / 128) * (ρ / (ρ - 1)) ^ n`. -/
theorem gPoly_norm_le_exp_mul_repaired {m n : ℕ} {r : ℝ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (q : Fin n → ℂ)
    {ρ : ℝ} (hρ : 1 < ρ) (hr : 1 ≤ r)
    (hq : ∀ j, ρ ^ 2 * ‖q j‖ ≤ 1)
    (hrow : ∀ i : Fin m, ((Finset.univ.filter fun j : Fin n ↦ A i j ≠ 0).card : ℝ) ≤ r)
    (hcond2 : ∀ i : Fin m,
      b i ^ 2 +
          ∑ j : Fin n, ‖(ρ : ℂ) * q j‖ ^ 2 * A i j ^ 2 / (1 - ‖(ρ : ℂ) * q j‖) ^ 2 ≤
        1 / (64 * (r + 1)))
    (hcond3 : ∀ k : Fin n,
      (∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ A i k ≠ 0), b i ^ 2) +
        ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ ∃ i : Fin m, A i j ≠ 0 ∧ A i k ≠ 0),
          (‖(ρ : ℂ) * q j‖ ^ 2 / (1 - ‖(ρ : ℂ) * q j‖) ^ 2) * ∑ i : Fin m, A i j ^ 2 ≤
        1 / (64 * (r + 1)))
    {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) ρ) :
    ‖gPoly A b q z‖ ≤ Real.exp ((m : ℝ) / 128) * (ρ / (ρ - 1)) ^ n := by
  have hρ_pos : 0 < ρ := by linarith
  have hρq_lt : ∀ j : Fin n, ‖(ρ : ℂ) * q j‖ < 1 := fun j ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le]
    nlinarith [hq j, norm_nonneg (q j)]
  have hbase :=
    (gPoly_ne_zero_and_norm_le_repaired A b q hρ hr hρq_lt hrow hcond2 hcond3 hz).2
  have hb_sq : ∀ i : Fin m, b i ^ 2 ≤ 1 / (64 * (r + 1)) := fun i ↦
    (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ by positivity)).trans (hcond2 i)
  have hexp_le : Real.exp ((1 / 2 : ℝ) * ∑ i : Fin m, b i ^ 2) ≤ Real.exp ((m : ℝ) / 128) := by
    refine Real.exp_le_exp.mpr ((half_sum_sq_le_div_256 hr hb_sq).trans ?_)
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    linarith
  have hprod_le : (∏ j : Fin n, (1 - ρ * ‖q j‖)⁻¹) ≤ (ρ / (ρ - 1)) ^ n := by
    calc ∏ j : Fin n, (1 - ρ * ‖q j‖)⁻¹
        ≤ ∏ _j : Fin n, ρ / (ρ - 1) :=
          Finset.prod_le_prod₀
            (fun j _ ↦ inv_nonneg.mpr (by nlinarith [hq j, norm_nonneg (q j)]))
            fun j _ ↦ inv_one_sub_mul_le_div hρ (hq j)
      _ = (ρ / (ρ - 1)) ^ n := by simp [div_pow]
  exact hbase.trans (mul_le_mul hexp_le hprod_le
    (Finset.prod_nonneg fun j _ ↦ inv_nonneg.mpr (by nlinarith [hq j, norm_nonneg (q j)]))
    (Real.exp_pos _).le)

/-- Strict repaired coarse upper bound on `Metric.closedBall 0 ρ` when `1 ≤ m` and
`∀ j, ρ ^ 2 * ‖q j‖ ≤ 1`: `‖gPoly A b q z‖ < Real.exp ((m : ℝ) / 128) * (ρ / (ρ - 1)) ^ n`. -/
theorem gPoly_norm_lt_exp_mul_repaired {m n : ℕ} {r : ℝ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (q : Fin n → ℂ)
    {ρ : ℝ} (hρ : 1 < ρ) (hm : 1 ≤ m) (hr : 1 ≤ r)
    (hq : ∀ j, ρ ^ 2 * ‖q j‖ ≤ 1)
    (hrow : ∀ i : Fin m, ((Finset.univ.filter fun j : Fin n ↦ A i j ≠ 0).card : ℝ) ≤ r)
    (hcond2 : ∀ i : Fin m,
      b i ^ 2 +
          ∑ j : Fin n, ‖(ρ : ℂ) * q j‖ ^ 2 * A i j ^ 2 / (1 - ‖(ρ : ℂ) * q j‖) ^ 2 ≤
        1 / (64 * (r + 1)))
    (hcond3 : ∀ k : Fin n,
      (∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ A i k ≠ 0), b i ^ 2) +
        ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ ∃ i : Fin m, A i j ≠ 0 ∧ A i k ≠ 0),
          (‖(ρ : ℂ) * q j‖ ^ 2 / (1 - ‖(ρ : ℂ) * q j‖) ^ 2) * ∑ i : Fin m, A i j ^ 2 ≤
        1 / (64 * (r + 1)))
    {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) ρ) :
    ‖gPoly A b q z‖ < Real.exp ((m : ℝ) / 128) * (ρ / (ρ - 1)) ^ n := by
  have hρ_pos : 0 < ρ := by linarith
  have hρq_lt : ∀ j : Fin n, ‖(ρ : ℂ) * q j‖ < 1 := fun j ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le]
    nlinarith [hq j, norm_nonneg (q j)]
  have hbase :=
    (gPoly_ne_zero_and_norm_le_repaired A b q hρ hr hρq_lt hrow hcond2 hcond3 hz).2
  have hb_sq : ∀ i : Fin m, b i ^ 2 ≤ 1 / (64 * (r + 1)) := fun i ↦
    (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ by positivity)).trans (hcond2 i)
  have hexp_lt : Real.exp ((1 / 2 : ℝ) * ∑ i : Fin m, b i ^ 2) < Real.exp ((m : ℝ) / 128) := by
    refine Real.exp_lt_exp.mpr (lt_of_le_of_lt (half_sum_sq_le_div_256 hr hb_sq) ?_)
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hprod_le : (∏ j : Fin n, (1 - ρ * ‖q j‖)⁻¹) ≤ (ρ / (ρ - 1)) ^ n := by
    calc ∏ j : Fin n, (1 - ρ * ‖q j‖)⁻¹
        ≤ ∏ _j : Fin n, ρ / (ρ - 1) :=
          Finset.prod_le_prod₀
            (fun j _ ↦ inv_nonneg.mpr (by nlinarith [hq j, norm_nonneg (q j)]))
            fun j _ ↦ inv_one_sub_mul_le_div hρ (hq j)
      _ = (ρ / (ρ - 1)) ^ n := by simp [div_pow]
  have hprod_pos : 0 < (ρ / (ρ - 1)) ^ n := by
    have h1 : 0 < ρ / (ρ - 1) := div_pos hρ_pos (by linarith)
    exact pow_pos h1 n
  have hle_mul :
      Real.exp ((1 / 2 : ℝ) * ∑ i : Fin m, b i ^ 2) * (∏ j : Fin n, (1 - ρ * ‖q j‖)⁻¹) ≤
        Real.exp ((1 / 2 : ℝ) * ∑ i : Fin m, b i ^ 2) * (ρ / (ρ - 1)) ^ n :=
    mul_le_mul_of_nonneg_left hprod_le (Real.exp_pos _).le
  exact (hbase.trans hle_mul).trans_lt (mul_lt_mul_of_pos_right hexp_lt hprod_pos)

/-- Relative Taylor approximation of `partitionPhi A b q` on `Metric.closedBall 0 ρ`: when
`1 < ρ`, `1 ≤ n`, and `∀ j, ρ ^ 2 * ‖q j‖ ≤ 1` under the row-sparsity and quadratic bounds of
Theorem 3.3, there exists a holomorphic logarithm branch `f` of `gPoly A b q` on `Metric.ball 0 ρ`
and a polynomial degree `k = O_ρ(log m + log n - log ε)` such that
`Complex.exp (-1/2 * ∑ i, b i ^ 2) * Complex.exp (Complex.taylorSum k f 0 1)` approximates
`partitionPhi A b q` within `RelApprox ε`. -/
theorem relative_approx_gPoly {m n : ℕ} {r : ℝ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (q : Fin n → ℂ)
    {ρ ε : ℝ} (hρ : 1 < ρ) (hn : 1 ≤ n) (hr : 1 ≤ r) (hε : 0 < ε)
    (hq : ∀ j, ρ ^ 2 * ‖q j‖ ≤ 1)
    (hrow : ∀ i : Fin m, ((Finset.univ.filter fun j : Fin n ↦ A i j ≠ 0).card : ℝ) ≤ r)
    (hcond2 : ∀ i : Fin m,
      b i ^ 2 +
          ∑ j : Fin n, ‖(ρ : ℂ) * q j‖ ^ 2 * A i j ^ 2 / (1 - ‖(ρ : ℂ) * q j‖) ^ 2 ≤
        1 / (64 * (r + 1)))
    (hcond3 : ∀ k : Fin n,
      (∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ A i k ≠ 0), b i ^ 2) +
        ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ ∃ i : Fin m, A i j ≠ 0 ∧ A i k ≠ 0),
          (‖(ρ : ℂ) * q j‖ ^ 2 / (1 - ‖(ρ : ℂ) * q j‖) ^ 2) * ∑ i : Fin m, A i j ^ 2 ≤
        1 / (64 * (r + 1))) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (Metric.ball 0 ρ) ∧ f 0 = 0 ∧
      Set.EqOn (Complex.exp ∘ f) (gPoly A b q) (Metric.ball 0 ρ) ∧
      ∃ k : ℕ,
        k ≤ Nat.ceil
          (Real.log ((4 * (ρ + 1) * ((m : ℝ) / 128 + (n : ℝ) * Real.log (ρ / (ρ - 1)))) /
            ((ρ - 1) ^ 2 * ε)) / Real.log ((ρ + 1) / 2)) ∧
        RelApprox ε
          (Complex.exp (-(1 / 2 : ℝ) * ∑ i : Fin m, (b i : ℂ) ^ 2) *
            Complex.exp (Complex.taylorSum k f 0 1))
          (partitionPhi A b q) := by
  have hρ_pos : 0 < ρ := by linarith
  have hρq_lt : ∀ j : Fin n, ρ * ‖q j‖ < 1 := fun j ↦ by nlinarith [hq j, norm_nonneg (q j)]
  have hρq_norm_lt : ∀ j : Fin n, ‖(ρ : ℂ) * q j‖ < 1 := fun j ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le]
    exact hρq_lt j
  let M : ℝ := Real.exp ((m : ℝ) / 128) * (ρ / (ρ - 1)) ^ n
  have hratio_gt : 1 < ρ / (ρ - 1) := (one_lt_div (by linarith)).mpr (by linarith)
  have hpow_gt : 1 < (ρ / (ρ - 1)) ^ n := one_lt_pow₀ hratio_gt (by omega)
  have hexp_ge : 1 ≤ Real.exp ((m : ℝ) / 128) := Real.one_le_exp (by positivity)
  have hM1 : 1 < M := by
    dsimp only [M]
    nlinarith
  have hg_diff : DifferentiableOn ℂ (gPoly A b q) (Metric.closedBall 0 ρ) :=
    differentiableOn_gPoly A b q hρ_pos.le hρq_lt
  have hg_bound : ∀ z ∈ Metric.closedBall (0 : ℂ) ρ, gPoly A b q z ≠ 0 ∧ ‖gPoly A b q z‖ ≤ M :=
    fun z hz ↦
      ⟨(gPoly_ne_zero_and_norm_le_repaired A b q hρ hr hρq_norm_lt hrow hcond2 hcond3 hz).1,
        gPoly_norm_le_exp_mul_repaired A b q hρ hr hq hrow hcond2 hcond3 hz⟩
  obtain ⟨f, hf_diff, hf0, hf_eq, k, hk_le, hrel⟩ :=
    relative_taylor_approx_closedDisc hρ hM1 hε hg_diff (gPoly_zero A b q) hg_bound
  have hlogM : Real.log M = (m : ℝ) / 128 + (n : ℝ) * Real.log (ρ / (ρ - 1)) := by
    dsimp only [M]
    rw [Real.log_mul (Real.exp_pos _).ne' (pow_ne_zero n (by positivity)),
      Real.log_exp, Real.log_pow]
  rw [hlogM] at hk_le
  refine ⟨f, hf_diff, hf0, hf_eq, k, hk_le, ?_⟩
  let c₀ : ℂ := Complex.exp (-(1 / 2 : ℝ) * ∑ i : Fin m, (b i : ℂ) ^ 2)
  have hrel_mul := hrel.const_mul (c := c₀) (Complex.exp_ne_zero _)
  have hphi_eq : c₀ * gPoly A b q 1 = partitionPhi A b q := by
    dsimp only [c₀]
    rw [gPoly_one, ← mul_assoc, ← Complex.exp_add]
    simp
  rwa [hphi_eq] at hrel_mul

/-- Counterexample to the unscaled disc upper bounds in Section 3.4 (`lipschitz.tex:396`): for
`r = 1`, `m = 1`, `n = 1`, `ρ = 2`, `A = ![![1 / 100]]`, `b = ![0]`, `q = ![2 / 5]`, and `z = 2`,
all hypotheses of Section 3.4 hold, yet `‖gPoly A b q z‖` exceeds both
`Real.exp (1/2 * ∑ i, b i ^ 2) * ∏ j, (1 - ‖q j‖)⁻¹` and
`Real.exp (m / 128) * (ρ / (ρ - 1)) ^ n`. -/
theorem erratum_3_4_bound_counterexample :
    let m : ℕ := 1
    let n : ℕ := 1
    let r : ℝ := 1
    let ρ : ℝ := 2
    let A : Matrix (Fin m) (Fin n) ℝ := ![![(1 / 100 : ℝ)]]
    let b : Fin m → ℝ := ![0]
    let q : Fin n → ℂ := ![(2 / 5 : ℂ)]
    let z : ℂ := 2
    (1 < ρ) ∧ (1 ≤ r) ∧ (∀ j, ‖(ρ : ℂ) * q j‖ < 1) ∧
      (∀ i : Fin m, ((Finset.univ.filter fun j : Fin n ↦ A i j ≠ 0).card : ℝ) ≤ r) ∧
      (∀ i : Fin m,
        b i ^ 2 +
            ∑ j : Fin n, ‖(ρ : ℂ) * q j‖ ^ 2 * A i j ^ 2 / (1 - ‖(ρ : ℂ) * q j‖) ^ 2 ≤
          1 / (64 * (r + 1))) ∧
      (∀ k : Fin n,
        (∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ A i k ≠ 0), b i ^ 2) +
          ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ ∃ i : Fin m, A i j ≠ 0 ∧ A i k ≠ 0),
            (‖(ρ : ℂ) * q j‖ ^ 2 / (1 - ‖(ρ : ℂ) * q j‖) ^ 2) * ∑ i : Fin m, A i j ^ 2 ≤
          1 / (64 * (r + 1))) ∧
      (z ∈ Metric.closedBall (0 : ℂ) ρ) ∧
      ¬ (‖gPoly A b q z‖ ≤
        Real.exp ((1 / 2 : ℝ) * ∑ i : Fin m, b i ^ 2) * ∏ j : Fin n, (1 - ‖q j‖)⁻¹) ∧
      ¬ (‖gPoly A b q z‖ ≤ Real.exp ((m : ℝ) / 128) * (ρ / (ρ - 1)) ^ n) := by
  intro m n r ρ A b q z
  have hρ : 1 < ρ := by norm_num
  have hr : 1 ≤ r := by norm_num
  have hq : ∀ j : Fin n, ‖(ρ : ℂ) * q j‖ < 1 := fun j ↦ by
    rcases Fin.eq_zero j with rfl
    simp only [ρ, q, Matrix.cons_val_zero]
    norm_num
  have hrow : ∀ i : Fin m, ((Finset.univ.filter fun j : Fin n ↦ A i j ≠ 0).card : ℝ) ≤ r := by
    intro i
    have hle : (Finset.univ.filter fun j : Fin n ↦ A i j ≠ 0).card ≤ 1 :=
      (Finset.card_le_univ _).trans (by simp [n])
    have hcast : ((Finset.univ.filter fun j : Fin n ↦ A i j ≠ 0).card : ℝ) ≤ 1 := by
      exact_mod_cast hle
    simpa [r] using hcast
  have hcond2 : ∀ i : Fin m,
      b i ^ 2 +
          ∑ j : Fin n, ‖(ρ : ℂ) * q j‖ ^ 2 * A i j ^ 2 / (1 - ‖(ρ : ℂ) * q j‖) ^ 2 ≤
        1 / (64 * (r + 1)) := fun i ↦ by
    rcases Fin.eq_zero i with rfl
    simp [n, r, ρ, A, b, q]
    norm_num
  have hcond3 : ∀ k : Fin n,
      (∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ A i k ≠ 0), b i ^ 2) +
        ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ ∃ i : Fin m, A i j ≠ 0 ∧ A i k ≠ 0),
          (‖(ρ : ℂ) * q j‖ ^ 2 / (1 - ‖(ρ : ℂ) * q j‖) ^ 2) * ∑ i : Fin m, A i j ^ 2 ≤
        1 / (64 * (r + 1)) := fun k ↦ by
    rcases Fin.eq_zero k with rfl
    have hsum1 : (∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ A i 0 ≠ 0), b i ^ 2) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rcases Fin.eq_zero i with rfl
      simp [b]
    have hsum2 :
        (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ ∃ i : Fin m, A i j ≠ 0 ∧ A i 0 ≠ 0),
          (‖(ρ : ℂ) * q j‖ ^ 2 / (1 - ‖(ρ : ℂ) * q j‖) ^ 2) * ∑ i : Fin m, A i j ^ 2) ≤
          (‖(ρ : ℂ) * q 0‖ ^ 2 / (1 - ‖(ρ : ℂ) * q 0‖) ^ 2) * ∑ i : Fin m, A i 0 ^ 2 :=
      Finset.sum_le_univ_sum_of_nonneg (fun _ ↦
        mul_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _))
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
        |>.trans_eq (by simp [n])
    rw [hsum1, zero_add]
    refine hsum2.trans ?_
    simp [m, r, ρ, A, q]
    norm_num
  have hz : z ∈ Metric.closedBall (0 : ℂ) ρ := by
    simp only [z, ρ, Metric.mem_closedBall, dist_zero_right]
    norm_num
  let term : ℕ → ℝ := fun k ↦ Real.exp (-(1 / 2 : ℝ) * ((k : ℝ) / 100) ^ 2) * (4 / 5 : ℝ) ^ k
  have hterm_nn : ∀ k : ℕ, 0 ≤ term k := fun k ↦ by positivity
  have hterm_sum : Summable term := by
    refine (summable_geometric_of_lt_one (r := (4 / 5 : ℝ))
      (by norm_num) (by norm_num)).of_nonneg_of_le hterm_nn fun k ↦ ?_
    exact mul_le_of_le_one_left (by positivity)
      (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ((k : ℝ) / 100)]))
  have hg_eq : gPoly A b q z = ((∑' k : ℕ, term k : ℝ) : ℂ) := by
    rw [gPoly_def]
    have hb0 : Complex.exp ((1 / 2 : ℝ) * ∑ i : Fin m, (b i : ℂ) ^ 2) = 1 := by
      simp [m, b]
    rw [hb0, one_mul, partitionPhi_def]
    let e : ℕ ≃ (Fin 1 → ℕ) := (Equiv.funUnique (Fin 1) ℕ).symm
    have hsum1 : (∑' x : Fin n → ℕ,
        (Real.exp (-(1 / 2 : ℝ) * quadPenalty A b (natCastVec x)) : ℂ) *
          ∏ j : Fin n, (z * q j) ^ x j) =
        ∑' k : ℕ, (term k : ℂ) := by
      refine (e.tsum_eq fun x : Fin 1 → ℕ ↦
        (Real.exp (-(1 / 2 : ℝ) * quadPenalty A b (natCastVec x)) : ℂ) *
          ∏ j : Fin 1, (z * q j) ^ x j).symm.trans ?_
      refine tsum_congr fun k ↦ ?_
      have hpen : quadPenalty A b (natCastVec (e k)) = ((k : ℝ) / 100) ^ 2 := by
        rw [quadPenalty_def]
        simp [m, n, A, b, e]
        ring
      have hprod : ∏ j : Fin 1, (z * q j) ^ (e k j) = ((4 / 5 : ℝ) ^ k : ℂ) := by
        simp [z, q, e]
        norm_num
      rw [hpen, hprod]
      dsimp only [term]
      push_cast
      rfl
    exact hsum1.trans (Complex.ofReal_tsum term).symm
  have hnorm_g_ge : (24 : ℝ) / 10 ≤ ‖gPoly A b q z‖ := by
    have htsum_nn : 0 ≤ ∑' k : ℕ, term k := tsum_nonneg hterm_nn
    have hnorm_g : ‖gPoly A b q z‖ = ∑' k : ℕ, term k := by
      rw [hg_eq, Complex.norm_real, Real.norm_of_nonneg htsum_nn]
    have hsum_ge : ∑ k ∈ Finset.range 3, term k ≤ ∑' k : ℕ, term k :=
      hterm_sum.sum_le_tsum (Finset.range 3) (fun k _ ↦ hterm_nn k)
    have h0 : term 0 = 1 := by simp [term]
    have h1 : (19999 : ℝ) / 25000 ≤ term 1 := by
      dsimp only [term]
      have hexp1 : (19999 : ℝ) / 20000 ≤ Real.exp (-(1 / 2 : ℝ) * ((1 : ℝ) / 100) ^ 2) := by
        linarith [Real.add_one_le_exp (-(1 / 2 : ℝ) * ((1 : ℝ) / 100) ^ 2)]
      linarith
    have h2 : (79984 : ℝ) / 125000 ≤ term 2 := by
      dsimp only [term]
      have hexp2 : (4999 : ℝ) / 5000 ≤ Real.exp (-(1 / 2 : ℝ) * ((2 : ℝ) / 100) ^ 2) := by
        linarith [Real.add_one_le_exp (-(1 / 2 : ℝ) * ((2 : ℝ) / 100) ^ 2)]
      linarith
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hsum_ge
    linarith
  refine ⟨hρ, hr, hq, hrow, hcond2, hcond3, hz, ?_, ?_⟩
  · have hrhs1 : Real.exp ((1 / 2 : ℝ) * ∑ i : Fin m, b i ^ 2) * ∏ j : Fin n, (1 - ‖q j‖)⁻¹ =
        5 / 3 := by
      simp [m, n, b, q]
      norm_num
    linarith
  · have hexp_ub : Real.exp ((m : ℝ) / 128) ≤ 128 / 127 := by
      have hneg : (127 : ℝ) / 128 ≤ Real.exp (-(1 / 128 : ℝ)) := by
        linarith [Real.add_one_le_exp (-(1 / 128 : ℝ))]
      have hm1 : (m : ℝ) / 128 = 1 / 128 := by simp [m]
      rw [hm1]
      calc Real.exp (1 / 128)
          = (Real.exp (-(1 / 128 : ℝ)))⁻¹ := by rw [Real.exp_neg, inv_inv]
        _ ≤ ((127 : ℝ) / 128)⁻¹ := inv_anti₀ (by norm_num) hneg
        _ = 128 / 127 := by norm_num
    have hrhs2 : Real.exp ((m : ℝ) / 128) * (ρ / (ρ - 1)) ^ n ≤ 256 / 127 := by
      have hpow : (ρ / (ρ - 1)) ^ n = 2 := by
        simp only [n, ρ]
        norm_num
      rw [hpow]
      linarith
    linarith

end Papers.arxiv_2606_23556
