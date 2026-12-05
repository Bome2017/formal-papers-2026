/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dan Pirjol, "The logistic-normal integral
   and the moments of the logistic-normal distribution", arXiv:2607.07889 (v2),
   https://arxiv.org/abs/2607.07889. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2607_07889.JacobiTheta

/-!
# Poisson-Resummed Jacobi Theta Series for the Logistic-Normal Integral

This module proves Proposition 3.1 (`\label{propPoisson}`) of Pirjol (2026), expressing $g(z, t)$
as ratios of two rapidly convergent bilateral $q$-series with denominators
$\vartheta_4(\frac{i}{2}z, \frac{it}{2\pi})$ (`\label{PoissonTheta4}`) and
$\vartheta_2(\frac{i}{2}z, \frac{it}{2\pi})$ (`\label{PoissonTheta2}`).

## Main declarations

- `Papers.«arxiv-2607.07889».coshGaussianIntegral_theta4_series`: Proposition 3.1(i)
  (`\label{PoissonTheta4}`).
- `Papers.«arxiv-2607.07889».coshGaussianIntegral_theta2_series`: Proposition 3.1(ii)
  (`\label{PoissonTheta2}`).

## Source correspondence

- `paperR1.tex`, Section 3 (`\label{propPoisson}`,
  `\label{PoissonTheta4}`, `\label{PoissonTheta2}`, lines 250–278) and Appendix B
  (`\label{sec:app.B}`, lines 1166–1246).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2607_07889

open MeasureTheory ProbabilityTheory Real Complex Set Filter
open scoped ENNReal NNReal BigOperators Topology FourierTransform

/-- Unrolling the functional equation (`\label{Mordell2g}`) for $m \in \mathbb{N}$ positive steps:
$$g(z + m t, t) = (-1)^m e^{-m z - \frac{1}{2}m^2 t} g(z, t) +
2 \sum_{j=1}^m (-1)^{m - j}
  e^{-(m - j + \frac{1}{2}) z - \frac{1}{2}(m^2 - (j - \frac{1}{2})^2) t}.$$ -/
private lemma coshGaussianIntegral_add_nat_mul {t : ℝ} (ht : 0 < t) (z : ℂ) (m : ℕ) :
    coshGaussianIntegral (z + (m : ℂ) * t) t =
      (-1 : ℂ) ^ m * Complex.exp (-(m : ℂ) * z - (1 / 2 : ℂ) * (m : ℂ) ^ 2 * t) *
        coshGaussianIntegral z t +
      2 * ∑ j ∈ Finset.Icc 1 m, (-1 : ℂ) ^ (m - j) *
        Complex.exp (-((m : ℂ) - (j : ℂ) + 1 / 2) * z -
          (1 / 2 : ℂ) * ((m : ℂ) ^ 2 - ((j : ℂ) - 1 / 2) ^ 2) * t) := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    have hstep : z + ((m + 1 : ℕ) : ℂ) * t = (z + (m : ℂ) * t) + t := by
      push_cast; ring
    have hrec_raw := coshGaussianIntegral_rec ht (z + (m : ℂ) * t + (1 / 2 : ℂ) * t)
    have ha1 : z + (m : ℂ) * t + (1 / 2 : ℂ) * t - (1 / 2 : ℂ) * t = z + (m : ℂ) * t := by ring
    have ha2 : z + (m : ℂ) * t + (1 / 2 : ℂ) * t + (1 / 2 : ℂ) * t = z + (m : ℂ) * t + t := by ring
    rw [ha1, ha2] at hrec_raw
    have hrec :
        coshGaussianIntegral ((z + (m : ℂ) * t) + t) t =
          2 * Complex.exp (-(z + (m : ℂ) * t) / 2 - 3 * (t : ℂ) / 8) -
            Complex.exp (-(z + (m : ℂ) * t) - (t : ℂ) / 2) *
              coshGaussianIntegral (z + (m : ℂ) * t) t := by
      have hmul := congrArg (fun w : ℂ ↦
        Complex.exp (-(1 / 2 : ℂ) * (z + (m : ℂ) * t + (1 / 2 : ℂ) * t)) * w) hrec_raw
      rw [mul_add, ← mul_assoc, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add] at hmul
      have he0 : -(1 / 2 : ℂ) * (z + (m : ℂ) * t + (1 / 2 : ℂ) * t) +
          (1 / 2 : ℂ) * (z + (m : ℂ) * t + (1 / 2 : ℂ) * t) = 0 := by ring
      rw [he0, Complex.exp_zero, one_mul] at hmul
      have hsub := eq_sub_of_add_eq' hmul
      have hexp1 : -(1 / 2 : ℂ) * (z + (m : ℂ) * t + (1 / 2 : ℂ) * t) + -(1 / 8 : ℂ) * t =
          -(z + (m : ℂ) * t) / 2 - 3 * (t : ℂ) / 8 := by ring
      have hexp2 : -(1 / 2 : ℂ) * (z + (m : ℂ) * t + (1 / 2 : ℂ) * t) +
          -(1 / 2 : ℂ) * (z + (m : ℂ) * t + (1 / 2 : ℂ) * t) =
          -(z + (m : ℂ) * t) - (t : ℂ) / 2 := by ring
      calc
        coshGaussianIntegral ((z + (m : ℂ) * t) + t) t
          = Complex.exp (-(1 / 2 : ℂ) * (z + (m : ℂ) * t + (1 / 2 : ℂ) * t)) *
              (2 * Complex.exp (-(1 / 8 : ℂ) * t)) -
              Complex.exp (-(1 / 2 : ℂ) * (z + (m : ℂ) * t + (1 / 2 : ℂ) * t) +
                -(1 / 2 : ℂ) * (z + (m : ℂ) * t + (1 / 2 : ℂ) * t)) *
                coshGaussianIntegral (z + (m : ℂ) * t) t := hsub
        _ = 2 * (Complex.exp (-(1 / 2 : ℂ) * (z + (m : ℂ) * t + (1 / 2 : ℂ) * t)) *
              Complex.exp (-(1 / 8 : ℂ) * t)) -
              Complex.exp (-(z + (m : ℂ) * t) - (t : ℂ) / 2) *
                coshGaussianIntegral (z + (m : ℂ) * t) t := by rw [hexp2]; ring
        _ = 2 * Complex.exp (-(z + (m : ℂ) * t) / 2 - 3 * (t : ℂ) / 8) -
              Complex.exp (-(z + (m : ℂ) * t) - (t : ℂ) / 2) *
                coshGaussianIntegral (z + (m : ℂ) * t) t := by
            rw [← Complex.exp_add, hexp1]
    rw [hstep, hrec, ih]
    have htop :
        2 * ((-1 : ℂ) ^ (m + 1 - (m + 1)) *
          Complex.exp (-(((m + 1 : ℕ) : ℂ) - ((m + 1 : ℕ) : ℂ) + 1 / 2) * z -
            (1 / 2 : ℂ) * (((m + 1 : ℕ) : ℂ) ^ 2 - (((m + 1 : ℕ) : ℂ) - 1 / 2) ^ 2) * t)) =
        2 * Complex.exp (-(z + (m : ℂ) * t) / 2 - 3 * (t : ℂ) / 8) := by
      rw [Nat.sub_self, pow_zero, one_mul]
      congr 2
      push_cast
      ring
    have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : m + 1 ∉ Finset.Icc 1 m := by simp
    rw [hsplit, Finset.sum_insert hnotmem, mul_add, mul_add, htop]
    have hsum_shift :
        -Complex.exp (-(z + (m : ℂ) * t) - (t : ℂ) / 2) *
          (2 * ∑ j ∈ Finset.Icc 1 m, (-1 : ℂ) ^ (m - j) *
            Complex.exp (-((m : ℂ) - (j : ℂ) + 1 / 2) * z -
              (1 / 2 : ℂ) * ((m : ℂ) ^ 2 - ((j : ℂ) - 1 / 2) ^ 2) * t)) =
        2 * ∑ j ∈ Finset.Icc 1 m, (-1 : ℂ) ^ (m + 1 - j) *
          Complex.exp (-(((m + 1 : ℕ) : ℂ) - (j : ℂ) + 1 / 2) * z -
            (1 / 2 : ℂ) * (((m + 1 : ℕ) : ℂ) ^ 2 - ((j : ℂ) - 1 / 2) ^ 2) * t) := by
      rw [← mul_assoc, mul_comm (-Complex.exp _) 2, mul_assoc, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_le : j ≤ m := (Finset.mem_Icc.mp hj).2
      have hsub_idx : m + 1 - j = (m - j) + 1 := by omega
      rw [hsub_idx, pow_succ]
      have hexp :
          Complex.exp (-(z + (m : ℂ) * t) - (t : ℂ) / 2) *
            Complex.exp (-((m : ℂ) - (j : ℂ) + 1 / 2) * z -
              (1 / 2 : ℂ) * ((m : ℂ) ^ 2 - ((j : ℂ) - 1 / 2) ^ 2) * t) =
          Complex.exp (-(((m + 1 : ℕ) : ℂ) - (j : ℂ) + 1 / 2) * z -
            (1 / 2 : ℂ) * (((m + 1 : ℕ) : ℂ) ^ 2 - ((j : ℂ) - 1 / 2) ^ 2) * t) := by
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      calc
        -Complex.exp (-(z + (m : ℂ) * t) - (t : ℂ) / 2) *
            ((-1 : ℂ) ^ (m - j) *
              Complex.exp (-((m : ℂ) - (j : ℂ) + 1 / 2) * z -
                (1 / 2 : ℂ) * ((m : ℂ) ^ 2 - ((j : ℂ) - 1 / 2) ^ 2) * t))
          = -((-1 : ℂ) ^ (m - j)) *
              (Complex.exp (-(z + (m : ℂ) * t) - (t : ℂ) / 2) *
                Complex.exp (-((m : ℂ) - (j : ℂ) + 1 / 2) * z -
                  (1 / 2 : ℂ) * ((m : ℂ) ^ 2 - ((j : ℂ) - 1 / 2) ^ 2) * t)) := by ring
        _ = (-1 : ℂ) ^ (m - j) * (-1 : ℂ) *
              Complex.exp (-(((m + 1 : ℕ) : ℂ) - (j : ℂ) + 1 / 2) * z -
                (1 / 2 : ℂ) * (((m + 1 : ℕ) : ℂ) ^ 2 - ((j : ℂ) - 1 / 2) ^ 2) * t) := by
              rw [hexp]; ring
    have hhom :
        -Complex.exp (-(z + (m : ℂ) * t) - (t : ℂ) / 2) *
          ((-1 : ℂ) ^ m * Complex.exp (-(m : ℂ) * z - (1 / 2 : ℂ) * (m : ℂ) ^ 2 * t) *
            coshGaussianIntegral z t) =
        (-1 : ℂ) ^ (m + 1) *
          Complex.exp (-((m + 1 : ℕ) : ℂ) * z - (1 / 2 : ℂ) * ((m + 1 : ℕ) : ℂ) ^ 2 * t) *
          coshGaussianIntegral z t := by
      rw [pow_succ]
      have hexp :
          Complex.exp (-(z + (m : ℂ) * t) - (t : ℂ) / 2) *
            Complex.exp (-(m : ℂ) * z - (1 / 2 : ℂ) * (m : ℂ) ^ 2 * t) =
          Complex.exp (-((m + 1 : ℕ) : ℂ) * z - (1 / 2 : ℂ) * ((m + 1 : ℕ) : ℂ) ^ 2 * t) := by
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      calc
        -Complex.exp (-(z + (m : ℂ) * t) - (t : ℂ) / 2) *
            ((-1 : ℂ) ^ m * Complex.exp (-(m : ℂ) * z - (1 / 2 : ℂ) * (m : ℂ) ^ 2 * t) *
              coshGaussianIntegral z t)
          = -((-1 : ℂ) ^ m) *
              (Complex.exp (-(z + (m : ℂ) * t) - (t : ℂ) / 2) *
                Complex.exp (-(m : ℂ) * z - (1 / 2 : ℂ) * (m : ℂ) ^ 2 * t)) *
              coshGaussianIntegral z t := by ring
        _ = _ := by rw [hexp]; ring
    have harg_neg : -(z + (m : ℂ) * t) = -z + -((m : ℂ) * t) := by ring
    have hsub_neg :
        -(Complex.exp (-(z + (m : ℂ) * t) - (t : ℂ) / 2) *
            ((-1 : ℂ) ^ m * Complex.exp (-(m : ℂ) * z - (1 / 2 : ℂ) * (m : ℂ) ^ 2 * t) *
              coshGaussianIntegral z t) +
          Complex.exp (-(z + (m : ℂ) * t) - (t : ℂ) / 2) *
            (2 * ∑ j ∈ Finset.Icc 1 m, (-1 : ℂ) ^ (m - j) *
              Complex.exp (-((m : ℂ) - (j : ℂ) + 1 / 2) * z -
                (1 / 2 : ℂ) * ((m : ℂ) ^ 2 - ((j : ℂ) - 1 / 2) ^ 2) * t))) =
        (-Complex.exp (-(z + (m : ℂ) * t) - (t : ℂ) / 2) *
            ((-1 : ℂ) ^ m * Complex.exp (-(m : ℂ) * z - (1 / 2 : ℂ) * (m : ℂ) ^ 2 * t) *
              coshGaussianIntegral z t)) +
        (-Complex.exp (-(z + (m : ℂ) * t) - (t : ℂ) / 2) *
            (2 * ∑ j ∈ Finset.Icc 1 m, (-1 : ℂ) ^ (m - j) *
              Complex.exp (-((m : ℂ) - (j : ℂ) + 1 / 2) * z -
                (1 / 2 : ℂ) * ((m : ℂ) ^ 2 - ((j : ℂ) - 1 / 2) ^ 2) * t))) := by ring
    rw [sub_eq_add_neg, hsub_neg]
    simp only [harg_neg] at hhom hsum_shift ⊢
    rw [hhom, hsum_shift]
    ring

private lemma tsum_int_split {f : ℤ → ℂ}
    (hpos : Summable (fun n : ℕ ↦ f n)) (hneg : Summable (fun n : ℕ ↦ f (-(n + 1 : ℕ)))) :
    (∑' k : ℤ, f k) = (∑' n : ℕ, f n) + ∑' n : ℕ, f (-(n + 1 : ℕ)) := by
  let e : ℕ ⊕ ℕ ≃ ℤ :=
    { toFun := Sum.elim (fun n ↦ (n : ℤ)) (fun n ↦ -(n + 1 : ℕ))
      invFun := fun k ↦ match k with
        | Int.ofNat n => Sum.inl n
        | Int.negSucc n => Sum.inr n
      left_inv := by rintro (n | n) <;> rfl
      right_inv := by rintro (n | n) <;> rfl }
  rw [← e.tsum_eq, Summable.tsum_sum hpos hneg]
  rfl

private noncomputable def theta4_shiftPhi (z : ℂ) (t : ℝ) (x : ℝ) : ℂ :=
  coshGaussianIntegral (z + (x : ℂ) * t) t

private noncomputable def theta4_homTerm (z : ℂ) (t : ℝ) (k : ℤ) : ℂ :=
  (-1 : ℂ) ^ k * Complex.exp (-(k : ℂ) * z - (1 / 2 : ℂ) * (k : ℂ) ^ 2 * t)

private noncomputable def theta4_tailPair (z : ℂ) (t : ℝ) (n : ℕ) : ℂ :=
  2 * ∑ j ∈ Finset.Icc 1 (n + 1), (-1 : ℂ) ^ (n + 1 - j) *
    (Complex.exp (-(((n + 1 : ℕ) : ℂ) - (j : ℂ) + 1 / 2) * z) +
     Complex.exp ((((n + 1 : ℕ) : ℂ) - (j : ℂ) + 1 / 2) * z)) *
    Complex.exp (-(1 / 2 : ℂ) * (((n + 1 : ℕ) : ℂ) ^ 2 - ((j : ℂ) - 1 / 2) ^ 2) * t)

private noncomputable def theta4_resPair (z : ℂ) (t : ℝ) (r : ℕ) : ℂ :=
  2 * (-1 : ℂ) ^ r *
    (Complex.exp (-((r : ℂ) + 1 / 2) * z) + Complex.exp (((r : ℂ) + 1 / 2) * z)) *
    (Complex.exp (-(1 / 2 : ℂ) * (t : ℂ) * (((r + 1 : ℕ) : ℂ) ^ 2 - 1 / 4)) /
      (1 - (Complex.exp (-(1 / 2 : ℂ) * (t : ℂ))) ^ (2 * r + 1)))

attribute [local irreducible] theta4_shiftPhi theta4_homTerm theta4_tailPair theta4_resPair
  coshGaussianIntegral jacobiTheta4

private lemma norm_cexp_neg_half_lt_one {t : ℝ} (ht : 0 < t) :
    ‖Complex.exp (-(1 / 2 : ℂ) * (t : ℂ))‖ < 1 := by
  rw [Complex.norm_exp]
  have hre : (-(1 / 2 : ℂ) * (t : ℂ)).re = -t / 2 := by simp; ring
  rw [hre, Real.exp_lt_one_iff]
  linarith

private lemma summable_theta4_resPair {t : ℝ} (ht : 0 < t) (z : ℂ) :
    Summable (theta4_resPair z t) := by
  let q : ℂ := Complex.exp (-(1 / 2 : ℂ) * (t : ℂ))
  have hq_norm : ‖q‖ < 1 := norm_cexp_neg_half_lt_one ht
  let C_G : ℝ := 4 * Real.exp (|z.re| / 2) / (1 - ‖q‖)
  refine Summable.of_norm_bounded_eventually_nat
    (g := fun r : ℕ ↦ C_G * (Real.exp (-1 : ℝ)) ^ r)
    ((summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (by norm_num))).mul_left C_G) ?_
  rw [Filter.eventually_atTop]
  refine ⟨Nat.ceil (2 * (|z.re| + 1) / t), fun r hr ↦ ?_⟩
  have hr_real : 2 * (|z.re| + 1) / t ≤ (r : ℝ) := Nat.le_of_ceil_le hr
  have hden_ge : 1 - ‖q‖ ≤ ‖1 - q ^ (2 * r + 1)‖ := by
    have h1 : 1 - ‖q ^ (2 * r + 1)‖ ≤ ‖1 - q ^ (2 * r + 1)‖ := by
      simpa using norm_sub_norm_le (1 : ℂ) (q ^ (2 * r + 1))
    rw [norm_pow] at h1
    have h2 : ‖q‖ ^ (2 * r + 1) ≤ ‖q‖ :=
      pow_le_of_le_one (norm_nonneg _) hq_norm.le (by omega)
    linarith
  have hsum_exp_le :
      ‖Complex.exp (-((r : ℂ) + 1 / 2) * z) + Complex.exp (((r : ℂ) + 1 / 2) * z)‖ ≤
      2 * Real.exp (((r : ℝ) + 1 / 2) * |z.re|) := by
    have h1 : ‖Complex.exp (-((r : ℂ) + 1 / 2) * z)‖ ≤
        Real.exp (((r : ℝ) + 1 / 2) * |z.re|) := by
      rw [Complex.norm_exp, Real.exp_le_exp]
      have hre : (-((r : ℂ) + 1 / 2) * z).re = -(((r : ℝ) + 1 / 2) * z.re) := by
        simp [Complex.mul_re]; ring
      rw [hre]
      calc
        -(((r : ℝ) + 1 / 2) * z.re) ≤ |((r : ℝ) + 1 / 2) * z.re| := neg_le_abs _
        _ = ((r : ℝ) + 1 / 2) * |z.re| := by rw [abs_mul, abs_of_pos (by positivity)]
    have h2 : ‖Complex.exp (((r : ℂ) + 1 / 2) * z)‖ ≤
        Real.exp (((r : ℝ) + 1 / 2) * |z.re|) := by
      rw [Complex.norm_exp, Real.exp_le_exp]
      have hre : (((r : ℂ) + 1 / 2) * z).re = ((r : ℝ) + 1 / 2) * z.re := by
        simp [Complex.mul_re]
      rw [hre]
      calc
        ((r : ℝ) + 1 / 2) * z.re ≤ |((r : ℝ) + 1 / 2) * z.re| := le_abs_self _
        _ = ((r : ℝ) + 1 / 2) * |z.re| := by rw [abs_mul, abs_of_pos (by positivity)]
    linarith [norm_add_le (Complex.exp (-((r : ℂ) + 1 / 2) * z))
      (Complex.exp (((r : ℂ) + 1 / 2) * z))]
  have hq_r_le :
      ‖Complex.exp (-(1 / 2 : ℂ) * (t : ℂ) * (((r + 1 : ℕ) : ℂ) ^ 2 - 1 / 4))‖ ≤
      Real.exp (-(t / 2) * (r : ℝ) ^ 2) := by
    rw [Complex.norm_exp, Real.exp_le_exp]
    have hcast : (-(1 / 2 : ℂ) * (t : ℂ) * (((r + 1 : ℕ) : ℂ) ^ 2 - 1 / 4)) =
        ((-(1 / 2 : ℝ) * t * (((r + 1 : ℕ) : ℝ) ^ 2 - 1 / 4) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hcast, Complex.ofReal_re]
    push_cast
    nlinarith [show (0 : ℝ) ≤ r by positivity]
  have hquad_r : -(t / 2) * (r : ℝ) ^ 2 + (r : ℝ) * |z.re| ≤ -(r : ℝ) := by
    have : 2 * (|z.re| + 1) ≤ t * (r : ℝ) := by
      have h := (div_le_iff₀ ht).mp hr_real
      linarith
    nlinarith [show (0 : ℝ) ≤ r by positivity]
  unfold theta4_resPair
  change ‖2 * (-1 : ℂ) ^ r *
    (Complex.exp (-((r : ℂ) + 1 / 2) * z) + Complex.exp (((r : ℂ) + 1 / 2) * z)) *
    (Complex.exp (-(1 / 2 : ℂ) * (t : ℂ) * (((r + 1 : ℕ) : ℂ) ^ 2 - 1 / 4)) /
      (1 - q ^ (2 * r + 1)))‖ ≤ _
  rw [norm_mul, norm_mul, norm_mul, norm_div, Complex.norm_ofNat, norm_pow, norm_neg,
    norm_one, one_pow, mul_one]
  have hexp_mul :
      Real.exp (((r : ℝ) + 1 / 2) * |z.re|) * Real.exp (-(t / 2) * (r : ℝ) ^ 2) =
        Real.exp (|z.re| / 2) * Real.exp (-(t / 2) * (r : ℝ) ^ 2 + (r : ℝ) * |z.re|) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hnum_le :
      2 * ‖Complex.exp (-((r : ℂ) + 1 / 2) * z) + Complex.exp (((r : ℂ) + 1 / 2) * z)‖ *
        ‖Complex.exp (-(1 / 2 : ℂ) * (t : ℂ) * (((r + 1 : ℕ) : ℂ) ^ 2 - 1 / 4))‖ ≤
      4 * Real.exp (|z.re| / 2) * (Real.exp (-1 : ℝ)) ^ r := by
    calc
      2 * ‖Complex.exp (-((r : ℂ) + 1 / 2) * z) + Complex.exp (((r : ℂ) + 1 / 2) * z)‖ *
          ‖Complex.exp (-(1 / 2 : ℂ) * (t : ℂ) * (((r + 1 : ℕ) : ℂ) ^ 2 - 1 / 4))‖
        ≤ 2 * (2 * Real.exp (((r : ℝ) + 1 / 2) * |z.re|)) *
            Real.exp (-(t / 2) * (r : ℝ) ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hsum_exp_le zero_le_two) hq_r_le
            (norm_nonneg _) (by positivity)
      _ = 4 * (Real.exp (((r : ℝ) + 1 / 2) * |z.re|) *
            Real.exp (-(t / 2) * (r : ℝ) ^ 2)) := by ring
      _ = 4 * Real.exp (|z.re| / 2) *
            Real.exp (-(t / 2) * (r : ℝ) ^ 2 + (r : ℝ) * |z.re|) := by
          rw [hexp_mul]; ring
      _ ≤ 4 * Real.exp (|z.re| / 2) * Real.exp (-(r : ℝ)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hquad_r) (by positivity)
      _ = 4 * Real.exp (|z.re| / 2) * (Real.exp (-1 : ℝ)) ^ r := by
          rw [← Real.exp_nat_mul]; congr 2; ring
  have hpos_den : 0 < 1 - ‖q‖ := sub_pos.mpr hq_norm
  calc
    2 * ‖Complex.exp (-((r : ℂ) + 1 / 2) * z) + Complex.exp (((r : ℂ) + 1 / 2) * z)‖ *
        (‖Complex.exp (-(1 / 2 : ℂ) * (t : ℂ) * (((r + 1 : ℕ) : ℂ) ^ 2 - 1 / 4))‖ /
          ‖1 - q ^ (2 * r + 1)‖)
      = (2 * ‖Complex.exp (-((r : ℂ) + 1 / 2) * z) + Complex.exp (((r : ℂ) + 1 / 2) * z)‖ *
          ‖Complex.exp (-(1 / 2 : ℂ) * (t : ℂ) * (((r + 1 : ℕ) : ℂ) ^ 2 - 1 / 4))‖) /
          ‖1 - q ^ (2 * r + 1)‖ := by ring
    _ ≤ (4 * Real.exp (|z.re| / 2) * (Real.exp (-1 : ℝ)) ^ r) / (1 - ‖q‖) :=
          div_le_div₀ (by positivity) hnum_le hpos_den hden_ge
    _ = C_G * (Real.exp (-1 : ℝ)) ^ r := by dsimp only [C_G]; ring

private lemma theta4_tailPair_tsum_eq {t : ℝ} (ht : 0 < t) (z : ℂ)
    (htail_summ : Summable (theta4_tailPair z t)) :
    (∑' n : ℕ, theta4_tailPair z t n) = ∑' r : ℕ, theta4_resPair z t r := by
  let q : ℂ := Complex.exp (-(1 / 2 : ℂ) * (t : ℂ))
  have hq_norm : ‖q‖ < 1 := norm_cexp_neg_half_lt_one ht
  have hq_pow_ne : ∀ r : ℕ, 1 - q ^ (2 * r + 1) ≠ 0 := by
    intro r h0
    have h1 : ‖q ^ (2 * r + 1)‖ = 1 := by
      have : q ^ (2 * r + 1) = 1 := (sub_eq_zero.mp h0).symm
      rw [this, norm_one]
    rw [norm_pow] at h1
    have hlt : ‖q‖ ^ (2 * r + 1) < 1 := pow_lt_one₀ (norm_nonneg _) hq_norm (by omega)
    linarith
  have htri_sum : ∀ N : ℕ,
      (∑ n ∈ Finset.range N, theta4_tailPair z t n) =
      ∑ r ∈ Finset.range N,
        theta4_resPair z t r * (1 - (q ^ (2 * r + 1)) ^ (N - r)) := by
    intro N
    have hreidx : ∀ (F : ℕ → ℕ → ℂ),
        (∑ n ∈ Finset.range N, ∑ j ∈ Finset.Icc 1 (n + 1), F (n + 1 - j) (j - 1)) =
        ∑ r ∈ Finset.range N, ∑ s ∈ Finset.range (N - r), F r s := by
      intro F
      induction N with
      | zero => simp
      | succ N ih =>
        have h1 : N + 1 - N = 1 := by omega
        rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, h1, Finset.sum_range_one]
        have hsplit : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsplit, Finset.sum_insert (by simp), Nat.sub_self, Nat.add_sub_cancel]
        have hrel_icc : (∑ j ∈ Finset.Icc 1 N, F (N + 1 - j) (j - 1)) =
            ∑ r ∈ Finset.range N, F (N - r) r := by
          refine Finset.sum_bij (fun j _ ↦ j - 1) ?_ ?_ ?_ ?_
          · intro j hj; simp only [Finset.mem_Icc] at hj; simp only [Finset.mem_range]; omega
          · intro j₁ hj₁ j₂ hj₂ h; simp only [Finset.mem_Icc] at hj₁ hj₂; omega
          · intro r hr; simp only [Finset.mem_range] at hr
            exact ⟨r + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro j hj; simp only [Finset.mem_Icc] at hj
            congr 1; omega
        rw [hrel_icc, ← add_assoc, add_comm (∑ r ∈ Finset.range N, _) (F 0 N), add_assoc,
          ← Finset.sum_add_distrib]
        cases N with
        | zero => simp
        | succ M =>
          have hlhs_m :
              (∑ r ∈ Finset.range (M + 1),
                (∑ s ∈ Finset.range (M + 1 - r), F r s + F (M + 1 - r) r)) =
              (∑ r ∈ Finset.range M,
                (∑ s ∈ Finset.range (M + 1 - (r + 1)), F (r + 1) s +
                  F (M + 1 - (r + 1)) (r + 1))) +
              (∑ s ∈ Finset.range (M + 1), F 0 s + F (M + 1) 0) := by
            rw [Finset.sum_range_succ' (n := M)]; simp only [Nat.sub_zero]
          have h0 : F 0 (M + 1) + ∑ s ∈ Finset.range (M + 1), F 0 s =
              ∑ s ∈ Finset.range (M + 1 + 1), F 0 s := by
            rw [Finset.sum_range_succ (n := M + 1)]; ring
          have hrhs_m :
              (∑ x ∈ Finset.range (M + 1), ∑ s ∈ Finset.range (M + 1 + 1 - x), F x s) =
              (∑ x ∈ Finset.range M,
                (∑ s ∈ Finset.range (M + 1 - (x + 1)), F (x + 1) s +
                  F (x + 1) (M + 1 - (x + 1)))) +
                ∑ s ∈ Finset.range (M + 1 + 1), F 0 s := by
            rw [Finset.sum_range_succ' (n := M)]
            simp only [Nat.sub_zero]
            congr 1
            refine Finset.sum_congr rfl fun x hx ↦ ?_
            simp only [Finset.mem_range] at hx
            have hsub : M + 1 + 1 - (x + 1) = (M + 1 - (x + 1)) + 1 := by omega
            rw [hsub, Finset.sum_range_succ]
          have hdiag :
              (∑ r ∈ Finset.range M, F (M + 1 - (r + 1)) (r + 1)) =
              ∑ x ∈ Finset.range M, F (x + 1) (M + 1 - (x + 1)) := by
            rw [← Finset.sum_range_reflect (fun x ↦ F (x + 1) (M + 1 - (x + 1))) M]
            refine Finset.sum_congr rfl fun r hr ↦ ?_
            simp only [Finset.mem_range] at hr
            exact congrArg₂ F (by omega) (by omega)
          rw [hlhs_m, hrhs_m, Finset.sum_add_distrib, Finset.sum_add_distrib, ← h0, hdiag]
          ring
    have h_inner : ∀ n ∈ Finset.range N,
        theta4_tailPair z t n = ∑ j ∈ Finset.Icc 1 (n + 1),
          (2 * (-1 : ℂ) ^ (n + 1 - j) *
            (Complex.exp (-(((n + 1 - j : ℕ) : ℂ) + 1 / 2) * z) +
             Complex.exp ((((n + 1 - j : ℕ) : ℂ) + 1 / 2) * z)) *
            Complex.exp (-(1 / 2 : ℂ) * (t : ℂ) *
              ((((n + 1 - j + 1 : ℕ) : ℂ) ^ 2 - 1 / 4))) *
            (q ^ (2 * (n + 1 - j) + 1)) ^ (j - 1)) := by
      intro n _
      unfold theta4_tailPair
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hjn : j ≤ n + 1 := (Finset.mem_Icc.mp hj).2
      have hsub1 : (((n + 1 - j : ℕ) : ℂ)) = (n : ℂ) + 1 - (j : ℂ) := by
        rw [Nat.cast_sub hjn]; push_cast; ring
      have hsub2 : (((j - 1 : ℕ) : ℂ)) = (j : ℂ) - 1 := by
        rw [Nat.cast_sub hj1]; push_cast; ring
      have hsub3 : (((n + 1 - j + 1 : ℕ) : ℂ)) = (n : ℂ) + 1 - (j : ℂ) + 1 := by
        rw [Nat.cast_add, Nat.cast_one, hsub1]
      dsimp only [q]
      rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
        mul_assoc _ (Complex.exp _) (Complex.exp _), ← Complex.exp_add,
        mul_assoc (2 : ℂ), mul_assoc (2 : ℂ), hsub1, hsub3, hsub2]
      congr 1
      congr 1
      · congr 2 <;> rw [Nat.cast_add, Nat.cast_one]
      · congr 1; simp only [Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat, hsub1]; ring
    simp_rw [Finset.sum_congr rfl h_inner]
    rw [hreidx (fun r s ↦ 2 * (-1 : ℂ) ^ r *
      (Complex.exp (-((r : ℂ) + 1 / 2) * z) + Complex.exp (((r : ℂ) + 1 / 2) * z)) *
      Complex.exp (-(1 / 2 : ℂ) * (t : ℂ) * (((r + 1 : ℕ) : ℂ) ^ 2 - 1 / 4)) *
      (q ^ (2 * r + 1)) ^ s)]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← Finset.mul_sum, geom_sum_eq (fun h ↦ hq_pow_ne r (by rw [h, sub_self]))]
    unfold theta4_resPair
    dsimp only [q]
    have hden_neg : (Complex.exp (-(1 / 2 : ℂ) * (t : ℂ))) ^ (2 * r + 1) - 1 =
        -(1 - (Complex.exp (-(1 / 2 : ℂ) * (t : ℂ))) ^ (2 * r + 1)) := by ring
    rw [hden_neg, div_neg]
    ring
  have hG_summ : Summable (theta4_resPair z t) := summable_theta4_resPair ht z
  have ht1 : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, theta4_tailPair z t n)
      atTop (𝓝 (∑' n : ℕ, theta4_tailPair z t n)) := htail_summ.hasSum.tendsto_sum_nat
  have ht2 : Tendsto (fun N : ℕ ↦ ∑ r ∈ Finset.range N, theta4_resPair z t r)
      atTop (𝓝 (∑' r : ℕ, theta4_resPair z t r)) := hG_summ.hasSum.tendsto_sum_nat
  have hrem_zero : Tendsto (fun N : ℕ ↦
      ∑ r ∈ Finset.range N, theta4_resPair z t r * (q ^ (2 * r + 1)) ^ (N - r)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (g := fun N : ℕ ↦ (∑' r : ℕ, ‖theta4_resPair z t r‖) * ‖q‖ ^ N)
      (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) ?_
    · calc
        ‖∑ r ∈ Finset.range N, theta4_resPair z t r * (q ^ (2 * r + 1)) ^ (N - r)‖
          ≤ ∑ r ∈ Finset.range N, ‖theta4_resPair z t r * (q ^ (2 * r + 1)) ^ (N - r)‖ :=
              norm_sum_le _ _
        _ ≤ ∑ r ∈ Finset.range N, ‖theta4_resPair z t r‖ * ‖q‖ ^ N := by
            refine Finset.sum_le_sum fun r hr ↦ ?_
            have hrN : r < N := Finset.mem_range.mp hr
            rw [norm_mul, norm_pow, norm_pow, ← pow_mul]
            refine mul_le_mul_of_nonneg_left
              (pow_le_pow_of_le_one (norm_nonneg _) hq_norm.le ?_) (norm_nonneg _)
            rcases r with _ | r
            · simp
            · have hd : 1 ≤ N - (r + 1) := by omega
              have h3 : 3 ≤ 2 * (r + 1) + 1 := by omega
              have hN : r + 1 + (N - (r + 1)) = N := Nat.add_sub_of_le hrN.le
              nlinarith
        _ = (∑ r ∈ Finset.range N, ‖theta4_resPair z t r‖) * ‖q‖ ^ N := by rw [Finset.sum_mul]
        _ ≤ (∑' r : ℕ, ‖theta4_resPair z t r‖) * ‖q‖ ^ N :=
            mul_le_mul_of_nonneg_right (hG_summ.norm.sum_le_tsum _ fun _ _ ↦ norm_nonneg _)
              (pow_nonneg (norm_nonneg _) _)
    · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hq_norm).const_mul _
  have hdiff_tendsto : Tendsto (fun N : ℕ ↦
      (∑ r ∈ Finset.range N, theta4_resPair z t r) -
        ∑ r ∈ Finset.range N, theta4_resPair z t r * (q ^ (2 * r + 1)) ^ (N - r))
      atTop (𝓝 ((∑' r : ℕ, theta4_resPair z t r) - 0)) := ht2.sub hrem_zero
  have heq_fn : (fun N : ℕ ↦ ∑ n ∈ Finset.range N, theta4_tailPair z t n) =
      fun N : ℕ ↦ (∑ r ∈ Finset.range N, theta4_resPair z t r) -
        ∑ r ∈ Finset.range N, theta4_resPair z t r * (q ^ (2 * r + 1)) ^ (N - r) := by
    ext N
    rw [htri_sum N, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    ring
  rw [heq_fn] at ht1
  simpa only [sub_zero] using tendsto_nhds_unique ht1 hdiff_tendsto

private lemma theta4_resPair_tsum_eq {t : ℝ} (ht : 0 < t) (z : ℂ) :
    (∑' r : ℕ, theta4_resPair z t r) =
      -2 * (∑' k : ℤ, (-1 : ℂ) ^ k * Complex.exp (((k : ℂ) - 1 / 2) * z) *
        (Complex.exp (-(1 / 2 : ℂ) * (t : ℂ) * ((k : ℂ) ^ 2 - 1 / 4)) /
          (1 - Complex.exp (-(1 / 2 : ℂ) * (t : ℂ) * (2 * (k : ℂ) - 1))))) := by
  let q : ℂ := Complex.exp (-(1 / 2 : ℂ) * (t : ℂ))
  have hq_norm : ‖q‖ < 1 := norm_cexp_neg_half_lt_one ht
  let A : ℤ → ℂ := fun k ↦
    (-1 : ℂ) ^ k * Complex.exp (((k : ℂ) - 1 / 2) * z) *
      (Complex.exp (-(1 / 2 : ℂ) * (t : ℂ) * ((k : ℂ) ^ 2 - 1 / 4)) /
        (1 - Complex.exp (-(1 / 2 : ℂ) * (t : ℂ) * (2 * (k : ℂ) - 1))))
  have hA_pair : ∀ r : ℕ, -(2 * (A (r + 1) + A (-r))) = theta4_resPair z t r := by
    intro r
    unfold theta4_resPair
    have hsign_pos : (-1 : ℂ) ^ ((r : ℤ) + 1) = -(-1 : ℂ) ^ r := by
      have h1 : (-1 : ℂ) ^ ((r : ℤ) + 1) = (-1 : ℂ) ^ (r : ℤ) * (-1 : ℂ) ^ (1 : ℤ) :=
        zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0) (r : ℤ) 1
      rw [h1, zpow_natCast, zpow_one]; ring
    have hsign_neg : (-1 : ℂ) ^ (-(r : ℤ)) = (-1 : ℂ) ^ r := by
      rw [zpow_neg, zpow_natCast, ← inv_pow, inv_neg_one]
    have hden_neg :
        1 - Complex.exp (-(1 / 2 : ℂ) * (t : ℂ) * (2 * (-(r : ℤ) : ℂ) - 1)) =
        -(Complex.exp ((1 / 2 : ℂ) * (t : ℂ) * (2 * (r : ℂ) + 1)) *
          (1 - Complex.exp (-(1 / 2 : ℂ) * (t : ℂ) * (2 * (r : ℂ) + 1)))) := by
      have hprod :
          Complex.exp ((1 / 2 : ℂ) * (t : ℂ) * (2 * (r : ℂ) + 1)) *
            (1 - Complex.exp (-(1 / 2 : ℂ) * (t : ℂ) * (2 * (r : ℂ) + 1))) =
          Complex.exp ((1 / 2 : ℂ) * (t : ℂ) * (2 * (r : ℂ) + 1)) - 1 := by
        rw [mul_sub, mul_one, ← Complex.exp_add]
        have he1 : (1 / 2 : ℂ) * (t : ℂ) * (2 * (r : ℂ) + 1) +
            -(1 / 2 : ℂ) * (t : ℂ) * (2 * (r : ℂ) + 1) = 0 := by ring
        rw [he1, Complex.exp_zero]
      have he2 : -(1 / 2 : ℂ) * (t : ℂ) * (2 * (-(r : ℤ) : ℂ) - 1) =
          (1 / 2 : ℂ) * (t : ℂ) * (2 * (r : ℂ) + 1) := by push_cast; ring
      rw [hprod, he2]
      ring
    have hnum_neg :
        Complex.exp (-(1 / 2 : ℂ) * (t : ℂ) * ((-(r : ℤ) : ℂ) ^ 2 - 1 / 4)) /
          (1 - Complex.exp (-(1 / 2 : ℂ) * (t : ℂ) * (2 * (-(r : ℤ) : ℂ) - 1))) =
        -(Complex.exp (-(1 / 2 : ℂ) * (t : ℂ) * (((r + 1 : ℕ) : ℂ) ^ 2 - 1 / 4)) /
          (1 - Complex.exp (-(1 / 2 : ℂ) * (t : ℂ)) ^ (2 * r + 1))) := by
      rw [hden_neg, div_neg, ← Complex.exp_nat_mul]
      congr 1
      have hdiv_exp :
          Complex.exp (-(1 / 2 : ℂ) * (t : ℂ) * ((-(r : ℤ) : ℂ) ^ 2 - 1 / 4)) /
            Complex.exp ((1 / 2 : ℂ) * (t : ℂ) * (2 * (r : ℂ) + 1)) =
          Complex.exp (-(1 / 2 : ℂ) * (t : ℂ) * (((r + 1 : ℕ) : ℂ) ^ 2 - 1 / 4)) := by
        rw [← Complex.exp_sub]
        congr 1
        push_cast
        ring
      have hpow_exp : ((2 * r + 1 : ℕ) : ℂ) * (-(1 / 2 : ℂ) * (t : ℂ)) =
          -(1 / 2 : ℂ) * (t : ℂ) * (2 * (r : ℂ) + 1) := by push_cast; ring
      rw [hpow_exp, div_mul_eq_div_div, hdiv_exp]
    have hpos_term :
        A (r + 1) = -(-1 : ℂ) ^ r * Complex.exp (((r : ℂ) + 1 / 2) * z) *
          (Complex.exp (-(1 / 2 : ℂ) * (t : ℂ) * (((r + 1 : ℕ) : ℂ) ^ 2 - 1 / 4)) /
            (1 - Complex.exp (-(1 / 2 : ℂ) * (t : ℂ)) ^ (2 * r + 1))) := by
      dsimp only [A]
      rw [hsign_pos, ← Complex.exp_nat_mul]
      have hpow_exp : ((2 * r + 1 : ℕ) : ℂ) * (-(1 / 2 : ℂ) * (t : ℂ)) =
          -(1 / 2 : ℂ) * (t : ℂ) * (2 * (((r : ℤ) + 1 : ℤ) : ℂ) - 1) := by push_cast; ring
      rw [hpow_exp]
      congr 1
      congr 1
      congr 1
      push_cast; ring
    have hneg_term :
        A (-r) = (-1 : ℂ) ^ r * Complex.exp (-((r : ℂ) + 1 / 2) * z) *
          (-(Complex.exp (-(1 / 2 : ℂ) * (t : ℂ) * (((r + 1 : ℕ) : ℂ) ^ 2 - 1 / 4)) /
            (1 - Complex.exp (-(1 / 2 : ℂ) * (t : ℂ)) ^ (2 * r + 1)))) := by
      dsimp only [A]
      rw [hsign_neg]
      simp only [Int.cast_neg, Int.cast_natCast] at hnum_neg ⊢
      rw [hnum_neg]
      congr 1
      congr 1
      congr 1
      ring
    rw [hpos_term, hneg_term]
    ring
  have hA_pos : Summable (fun r : ℕ ↦ A (r + 1)) := by
    let C_A : ℝ := Real.exp (|z.re| / 2) / (1 - ‖q‖)
    refine Summable.of_norm_bounded_eventually_nat
      (g := fun r : ℕ ↦ C_A * (Real.exp (-1 : ℝ)) ^ r)
      ((summable_geometric_of_lt_one (Real.exp_pos _).le
        (Real.exp_lt_one_iff.mpr (by norm_num))).mul_left C_A) ?_
    rw [Filter.eventually_atTop]
    refine ⟨Nat.ceil (2 * (|z.re| + 1) / t), fun r hr ↦ ?_⟩
    have hr_real : 2 * (|z.re| + 1) / t ≤ (r : ℝ) := Nat.le_of_ceil_le hr
    have hden_ge : 1 - ‖q‖ ≤ ‖1 - q ^ (2 * r + 1)‖ := by
      have h1 : 1 - ‖q ^ (2 * r + 1)‖ ≤ ‖1 - q ^ (2 * r + 1)‖ := by
        simpa using norm_sub_norm_le (1 : ℂ) (q ^ (2 * r + 1))
      rw [norm_pow] at h1
      have h2 : ‖q‖ ^ (2 * r + 1) ≤ ‖q‖ :=
        pow_le_of_le_one (norm_nonneg _) hq_norm.le (by omega)
      linarith
    have hexp_z_le :
        ‖Complex.exp (((r : ℂ) + 1 / 2) * z)‖ ≤
          Real.exp (((r : ℝ) + 1 / 2) * |z.re|) := by
      rw [Complex.norm_exp, Real.exp_le_exp]
      have hre : (((r : ℂ) + 1 / 2) * z).re = ((r : ℝ) + 1 / 2) * z.re := by
        simp [Complex.mul_re]
      rw [hre]
      calc
        ((r : ℝ) + 1 / 2) * z.re ≤ |((r : ℝ) + 1 / 2) * z.re| := le_abs_self _
        _ = ((r : ℝ) + 1 / 2) * |z.re| := by rw [abs_mul, abs_of_pos (by positivity)]
    have hq_r_le :
        ‖Complex.exp (-(1 / 2 : ℂ) * (t : ℂ) * (((r + 1 : ℕ) : ℂ) ^ 2 - 1 / 4))‖ ≤
          Real.exp (-(t / 2) * (r : ℝ) ^ 2) := by
      rw [Complex.norm_exp, Real.exp_le_exp]
      have hcast : (-(1 / 2 : ℂ) * (t : ℂ) * (((r + 1 : ℕ) : ℂ) ^ 2 - 1 / 4)) =
          ((-(1 / 2 : ℝ) * t * (((r + 1 : ℕ) : ℝ) ^ 2 - 1 / 4) : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hcast, Complex.ofReal_re]
      push_cast
      nlinarith [show (0 : ℝ) ≤ r by positivity]
    have hquad_r : -(t / 2) * (r : ℝ) ^ 2 + (r : ℝ) * |z.re| ≤ -(r : ℝ) := by
      have : 2 * (|z.re| + 1) ≤ t * (r : ℝ) := by
        have h := (div_le_iff₀ ht).mp hr_real
        linarith
      nlinarith [show (0 : ℝ) ≤ r by positivity]
    have hpos_term :
        A (r + 1) = -(-1 : ℂ) ^ r * Complex.exp (((r : ℂ) + 1 / 2) * z) *
          (Complex.exp (-(1 / 2 : ℂ) * (t : ℂ) * (((r + 1 : ℕ) : ℂ) ^ 2 - 1 / 4)) /
            (1 - q ^ (2 * r + 1))) := by
      dsimp only [A, q]
      have hsign_pos : (-1 : ℂ) ^ ((r : ℤ) + 1) = -(-1 : ℂ) ^ r := by
        have h1 : (-1 : ℂ) ^ ((r : ℤ) + 1) = (-1 : ℂ) ^ (r : ℤ) * (-1 : ℂ) ^ (1 : ℤ) :=
          zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0) (r : ℤ) 1
        rw [h1, zpow_natCast, zpow_one]
        ring
      rw [hsign_pos, ← Complex.exp_nat_mul]
      have hpow_exp : ((2 * r + 1 : ℕ) : ℂ) * (-(1 / 2 : ℂ) * (t : ℂ)) =
          -(1 / 2 : ℂ) * (t : ℂ) * (2 * (((r + 1 : ℕ) : ℤ) : ℂ) - 1) := by push_cast; ring
      rw [hpow_exp]; congr 3; push_cast; ring
    rw [hpos_term]
    simp only [norm_mul, norm_div, norm_neg, norm_pow, norm_one, one_pow, one_mul]
    have hnum_le :
        ‖Complex.exp (((r : ℂ) + 1 / 2) * z)‖ *
          ‖Complex.exp (-(1 / 2 : ℂ) * (t : ℂ) * (((r + 1 : ℕ) : ℂ) ^ 2 - 1 / 4))‖ ≤
        Real.exp (|z.re| / 2) * (Real.exp (-1 : ℝ)) ^ r := by
      calc
        ‖Complex.exp (((r : ℂ) + 1 / 2) * z)‖ *
            ‖Complex.exp (-(1 / 2 : ℂ) * (t : ℂ) * (((r + 1 : ℕ) : ℂ) ^ 2 - 1 / 4))‖
          ≤ Real.exp (((r : ℝ) + 1 / 2) * |z.re|) * Real.exp (-(t / 2) * (r : ℝ) ^ 2) :=
            mul_le_mul hexp_z_le hq_r_le (norm_nonneg _) (by positivity)
        _ = Real.exp (|z.re| / 2) * Real.exp (-(t / 2) * (r : ℝ) ^ 2 + (r : ℝ) * |z.re|) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (|z.re| / 2) * Real.exp (-(r : ℝ)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hquad_r) (by positivity)
        _ = Real.exp (|z.re| / 2) * (Real.exp (-1 : ℝ)) ^ r := by
            rw [← Real.exp_nat_mul]; congr 2; ring
    have hpos_den : 0 < 1 - ‖q‖ := sub_pos.mpr hq_norm
    calc
      ‖Complex.exp (((r : ℂ) + 1 / 2) * z)‖ *
          (‖Complex.exp (-(1 / 2 : ℂ) * (t : ℂ) * (((r + 1 : ℕ) : ℂ) ^ 2 - 1 / 4))‖ /
            ‖1 - q ^ (2 * r + 1)‖)
        = (‖Complex.exp (((r : ℂ) + 1 / 2) * z)‖ *
            ‖Complex.exp (-(1 / 2 : ℂ) * (t : ℂ) * (((r + 1 : ℕ) : ℂ) ^ 2 - 1 / 4))‖) /
            ‖1 - q ^ (2 * r + 1)‖ := by ring
      _ ≤ (Real.exp (|z.re| / 2) * (Real.exp (-1 : ℝ)) ^ r) / (1 - ‖q‖) :=
            div_le_div₀ (by positivity) hnum_le hpos_den hden_ge
      _ = C_A * (Real.exp (-1 : ℝ)) ^ r := by dsimp only [C_A]; ring
  have hsum_pair : Summable (fun r : ℕ ↦ A (r + 1) + A (-r)) := by
    have hG_half : Summable (fun r : ℕ ↦ -(1 / 2 : ℂ) * theta4_resPair z t r) :=
      (summable_theta4_resPair ht z).mul_left _
    refine hG_half.congr fun r ↦ ?_
    rw [← hA_pair r]; ring
  have hA_nonpos : Summable (fun r : ℕ ↦ A (-r)) := by
    simpa using hsum_pair.sub hA_pos
  have hA_nat : Summable (fun m : ℕ ↦ A m) :=
    (summable_nat_add_iff 1).mp (by simpa using hA_pos)
  have hA_neg : Summable (fun m : ℕ ↦ A (-(m + 1 : ℕ))) := by
    have h := hA_nonpos.comp_injective Nat.succ_injective
    refine h.congr fun m ↦ ?_
    dsimp [Function.comp_def]
  have hA_tsum_eq : -2 * (∑' k : ℤ, A k) = ∑' n : ℕ, theta4_resPair z t n := by
    rw [tsum_int_split hA_nat hA_neg, hA_nat.tsum_eq_zero_add]
    have hnonpos_split : (∑' r : ℕ, A (-r)) = A 0 + ∑' m : ℕ, A (-(m + 1 : ℕ)) := by
      rw [hA_nonpos.tsum_eq_zero_add]
      refine congrArg₂ (· + ·) (by simp) (tsum_congr fun m ↦ ?_)
      congr 1
    have hrearr :
        ((A 0 + ∑' r : ℕ, A ((r + 1 : ℕ) : ℤ)) + ∑' m : ℕ, A (-(m + 1 : ℕ))) =
        (∑' r : ℕ, A (r + 1)) + ∑' r : ℕ, A (-r) := by
      rw [hnonpos_split]
      have hshift_eq : (∑' r : ℕ, A ((r + 1 : ℕ) : ℤ)) = ∑' r : ℕ, A (r + 1) :=
        tsum_congr fun r ↦ by congr 1
      rw [hshift_eq]
      ring
    have hA0 : A ((0 : ℕ) : ℤ) = A 0 := by simp
    rw [hA0, hrearr, ← hA_pos.tsum_add hA_nonpos, ← tsum_mul_left]
    refine tsum_congr fun r ↦ ?_
    rw [← hA_pair r]; ring
  dsimp only [A] at hA_tsum_eq
  exact hA_tsum_eq.symm

/-- Proposition 3.1(i) (`\label{propPoisson}`, `\label{PoissonTheta4}`):
With $q = e^{-\frac{1}{2}t}$ and $q_1 = e^{-\frac{2\pi^2}{t}}$,
$$\vartheta_4\left(\frac{i}{2}z, \frac{it}{2\pi}\right) g(z, t) =
2 \sum_{n=-\infty}^\infty (-1)^n e^{(n - \frac{1}{2}) z}
\frac{q^{n^2 - \frac{1}{4}}}{1 - q^{2n - 1}}
+ \frac{4\pi}{t} \sum_{n=-\infty}^\infty \exp\left(\frac{2\pi i n z}{t}\right)
\frac{q_1^{n^2 + n}}{1 + q_1^{2n}}.$$ -/
theorem coshGaussianIntegral_theta4_series {t : ℝ} (ht : 0 < t) (z : ℂ) :
    jacobiTheta4 (I * z / 2) (I * (t : ℂ) / (2 * Real.pi)) * coshGaussianIntegral z t =
      2 * (∑' n : ℤ, (-1 : ℂ) ^ n * Complex.exp (((n : ℂ) - 1 / 2) * z) *
        (Complex.exp (-(1 / 2 : ℂ) * (t : ℂ) * ((n : ℂ) ^ 2 - 1 / 4)) /
          (1 - Complex.exp (-(1 / 2 : ℂ) * (t : ℂ) * (2 * (n : ℂ) - 1))))) +
      (4 * Real.pi / (t : ℂ)) * (∑' n : ℤ,
        Complex.exp (2 * Real.pi * I * (n : ℂ) * z / t) *
          (Complex.exp (-(2 * Real.pi ^ 2 / (t : ℂ)) * ((n : ℂ) ^ 2 + (n : ℂ))) /
            (1 + Complex.exp (-(2 * Real.pi ^ 2 / (t : ℂ)) * (2 * (n : ℂ)))))) := by
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  -- Step 1: Poisson summation on theta4_shiftPhi z t x = g(z + x * t, t)
  have hcont_φ : Continuous (theta4_shiftPhi z t) := by
    unfold theta4_shiftPhi coshGaussianIntegral
    have hdom : ∀ x₀ : ℝ, ∃ bound : ℝ → ℝ, Integrable bound ∧
        ∀ᶠ x : ℝ in 𝓝 x₀, ∀ y : ℝ,
          ‖((Real.sqrt (2 * Real.pi * t))⁻¹ : ℂ) *
            Complex.exp (-(1 / (2 * (t : ℂ))) * ((y : ℂ) - (z + (x : ℂ) * t)) ^ 2) *
            (Complex.cosh ((y : ℂ) / 2))⁻¹‖ ≤ bound y := by
      intro x₀
      let E₀ : ℝ := Real.exp (z.im ^ 2 / (2 * t))
      refine ⟨fun y ↦ 2 * E₀ * (Real.sqrt (2 * Real.pi * t))⁻¹ *
        Real.exp (-(1 / 2) * |y|),
        (integrable_exp_neg_mul_abs (by positivity : (0 : ℝ) < 1 / 2)).const_mul _,
        Filter.Eventually.of_forall fun x y ↦ ?_⟩
      have hre : (-(1 / (2 * (t : ℂ))) * ((y : ℂ) - (z + (x : ℂ) * t)) ^ 2).re =
          z.im ^ 2 / (2 * t) - (1 / (2 * t)) * (y - (z.re + x * t)) ^ 2 := by
        simp [Complex.mul_re, sq]
        field_simp [ht.ne']
        ring
      have hcosh_eq : Complex.cosh ((y : ℂ) / 2) = (Real.cosh (y / 2) : ℂ) := by
        push_cast; rfl
      rw [norm_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        Complex.norm_exp, hre, Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg, hcosh_eq,
        norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.cosh_pos _).le]
      have hneg_arg : -(1 / (2 * t) * (y - (z.re + x * t)) ^ 2) =
          -(1 / (2 * t)) * (y - (z.re + x * t)) ^ 2 := by ring
      rw [hneg_arg]
      have hexp_le1 : Real.exp (-(1 / (2 * t)) * (y - (z.re + x * t)) ^ 2) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        nlinarith [show 0 < 1 / (2 * t) by positivity, sq_nonneg (y - (z.re + x * t))]
      have hcosh_b : (Real.cosh (y / 2))⁻¹ ≤ 2 * Real.exp (-(1 / 2) * |y|) := by
        simpa [div_eq_mul_inv, mul_comm] using inv_cosh_le_two_exp_neg_abs (y / 2)
      dsimp only [E₀]
      calc
        (Real.sqrt (2 * Real.pi * t))⁻¹ *
            (Real.exp (z.im ^ 2 / (2 * t)) * Real.exp (-(1 / (2 * t)) * (y - (z.re + x * t)) ^ 2)) *
            (Real.cosh (y / 2))⁻¹
          ≤ (Real.sqrt (2 * Real.pi * t))⁻¹ * (Real.exp (z.im ^ 2 / (2 * t)) * 1) *
              (2 * Real.exp (-(1 / 2) * |y|)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hexp_le1 (Real.exp_pos _).le) (by positivity))
              hcosh_b (by positivity) (by positivity)
        _ = _ := by ring
    refine continuous_iff_continuousAt.mpr fun x₀ ↦ ?_
    obtain ⟨bound, hbound_int, hbound_ev⟩ := hdom x₀
    exact continuousAt_of_dominated
      (Filter.Eventually.of_forall fun x ↦ by fun_prop)
      (hbound_ev.mono fun x hx ↦ ae_of_all _ hx)
      hbound_int
      (ae_of_all _ fun y ↦ by fun_prop)
  obtain ⟨C₁, hC₁⟩ := norm_coshGaussianIntegral_shift_le ht z
  have hfourier_decay : ∃ C₂ : ℝ, ∀ ξ : ℝ, 1 ≤ |ξ| →
      ‖𝓕 (theta4_shiftPhi z t) ξ‖ ≤ C₂ * |ξ| ^ (-2 : ℝ) := by
    let α : ℝ := 2 * Real.pi ^ 2 / t
    have hα : 0 < α := by positivity
    let β : ℝ := 2 * Real.pi * |z.im| / t
    let M : ℝ := 2 * β / α + 1
    let K : ℝ := (4 * Real.pi / t) * Real.exp (β ^ 2 / (2 * α)) * (2 / (α / 2))
    refine ⟨max K ((4 * Real.pi / t) * Real.exp (β * M) * M ^ 2), fun ξ hξ1 ↦ ?_⟩
    have hξ0 : 0 < |ξ| := lt_of_lt_of_le zero_lt_one hξ1
    rw [Real.rpow_neg hξ0.le, Real.rpow_two, ← div_eq_mul_inv]
    have hfeq : 𝓕 (theta4_shiftPhi z t) ξ =
        (2 * Real.pi / t) *
          Complex.exp (2 * Real.pi * I * (ξ : ℂ) * z / t - 2 * Real.pi ^ 2 * (ξ : ℂ) ^ 2 / t) *
          (Complex.cosh (2 * Real.pi ^ 2 * (ξ : ℂ) / t))⁻¹ := by
      rw [Real.fourier_real_eq_integral_exp_smul]
      simp only [smul_eq_mul]
      refine (integral_congr_ae (ae_of_all _ fun v ↦ ?_)).trans
        (fourierIntegral_coshGaussianIntegral_shift ht z ξ)
      unfold theta4_shiftPhi
      congr 1
      congr 1
      push_cast
      ring
    rw [hfeq]
    have hre : (2 * Real.pi * I * (ξ : ℂ) * z / t - 2 * Real.pi ^ 2 * (ξ : ℂ) ^ 2 / t).re =
        -(2 * Real.pi * ξ * z.im / t) - α * |ξ| ^ 2 := by
      dsimp only [α]
      simp [Complex.mul_re, Complex.div_ofReal_re, sq]
      field_simp [ht.ne']
    have hcosh_eq : Complex.cosh (2 * Real.pi ^ 2 * (ξ : ℂ) / t) =
        (Real.cosh (α * ξ) : ℂ) := by
      dsimp only [α]; push_cast; ring_nf
    have hlin_b : -(2 * Real.pi * ξ * z.im / t) ≤ β * |ξ| := by
      have h1 : -(2 * Real.pi * ξ * z.im / t) ≤ |2 * Real.pi * ξ * z.im / t| := neg_le_abs _
      have h2 : |2 * Real.pi * ξ * z.im / t| = β * |ξ| := by
        dsimp only [β]
        rw [abs_div, abs_mul, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos Real.pi_pos,
          abs_of_pos ht]
        ring
      linarith
    rw [norm_mul, norm_mul, Complex.norm_div, Complex.norm_mul, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_real,
      Real.norm_of_nonneg ht.le, Complex.norm_exp, hre, hcosh_eq, norm_inv,
      Complex.norm_real, Real.norm_of_nonneg (Real.cosh_pos _).le]
    have hcosh_b : (Real.cosh (α * ξ))⁻¹ ≤ 2 := by
      calc
        (Real.cosh (α * ξ))⁻¹ ≤ 2 * Real.exp (-|α * ξ|) := inv_cosh_le_two_exp_neg_abs _
        _ ≤ 2 * 1 := by
            apply mul_le_mul_of_nonneg_left _ zero_le_two
            rw [Real.exp_le_one_iff]
            nlinarith [abs_nonneg (α * ξ)]
        _ = 2 := mul_one 2
    by_cases hbig : M ≤ |ξ|
    · have hquad : β * |ξ| - α * |ξ| ^ 2 ≤ -(α / 2) * |ξ| ^ 2 := by
        have h1 : β ≤ (α / 2) * |ξ| := by
          have : 2 * β ≤ α * M := by dsimp only [M]; field_simp [hα.ne']; nlinarith
          nlinarith
        nlinarith [hξ0]
      have hu : 0 < (α / 2) * |ξ| ^ 2 := by positivity
      have hexp_u : (α / 2) * |ξ| ^ 2 ≤ Real.exp ((α / 2) * |ξ| ^ 2) := by
        linarith [Real.add_one_le_exp ((α / 2) * |ξ| ^ 2)]
      have hneg_u : -(α / 2) * |ξ| ^ 2 = -((α / 2) * |ξ| ^ 2) := by ring
      calc
        2 * Real.pi / t * Real.exp (-(2 * Real.pi * ξ * z.im / t) - α * |ξ| ^ 2) *
            (Real.cosh (α * ξ))⁻¹
          ≤ (2 * Real.pi / t) * Real.exp (-(α / 2) * |ξ| ^ 2) * 2 :=
            mul_le_mul (mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.mpr (by linarith)) (by positivity))
              hcosh_b (by positivity) (by positivity)
        _ = (4 * Real.pi / t) * (Real.exp ((α / 2) * |ξ| ^ 2))⁻¹ := by
            rw [hneg_u, Real.exp_neg]; ring
        _ ≤ (4 * Real.pi / t) * ((α / 2) * |ξ| ^ 2)⁻¹ :=
            mul_le_mul_of_nonneg_left (inv_anti₀ hu hexp_u) (by positivity)
        _ ≤ K / |ξ| ^ 2 := by
            dsimp only [K]
            have he1 : 1 ≤ Real.exp (β ^ 2 / (2 * α)) := Real.one_le_exp (by positivity)
            have hhalf : (α / 2)⁻¹ ≤ 2 / (α / 2) := by
              have : (α / 2)⁻¹ * (α / 2) = 1 := inv_mul_cancel₀ (by positivity)
              have : (2 / (α / 2)) * (α / 2) = 2 := div_mul_cancel₀ 2 (by positivity)
              nlinarith [show 0 < α / 2 by positivity]
            calc
              (4 * Real.pi / t) * ((α / 2) * |ξ| ^ 2)⁻¹
                = (4 * Real.pi / t) * 1 * (α / 2)⁻¹ / |ξ| ^ 2 := by
                    rw [mul_inv]; ring
              _ ≤ (4 * Real.pi / t) * Real.exp (β ^ 2 / (2 * α)) * (2 / (α / 2)) / |ξ| ^ 2 := by
                    gcongr
        _ ≤ max K ((4 * Real.pi / t) * Real.exp (β * M) * M ^ 2) / |ξ| ^ 2 := by
            gcongr; exact le_max_left _ _
    · push Not at hbig
      calc
        2 * Real.pi / t * Real.exp (-(2 * Real.pi * ξ * z.im / t) - α * |ξ| ^ 2) *
            (Real.cosh (α * ξ))⁻¹
          ≤ (2 * Real.pi / t) * Real.exp (β * M) * 2 := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.mpr ?_) (by positivity)) hcosh_b (by positivity) (by positivity)
            have : 0 ≤ β * (M - |ξ|) := mul_nonneg (by positivity) (by linarith)
            nlinarith [sq_nonneg |ξ|]
        _ = (4 * Real.pi / t) * Real.exp (β * M) := by ring
        _ ≤ ((4 * Real.pi / t) * Real.exp (β * M) * M ^ 2) / |ξ| ^ 2 := by
            rw [le_div_iff₀ (sq_pos_of_pos hξ0)]
            have hsq_le : |ξ| ^ 2 ≤ M ^ 2 := by nlinarith [hξ0]
            nlinarith [show 0 < (4 * Real.pi / t) * Real.exp (β * M) by positivity]
        _ ≤ max K ((4 * Real.pi / t) * Real.exp (β * M) * M ^ 2) / |ξ| ^ 2 := by
            gcongr; exact le_max_right _ _
  have hev_cocompact : ∀ᶠ x : ℝ in cocompact ℝ, 1 ≤ |x| := by
    have hcompl : (Metric.closedBall (0 : ℝ) 1)ᶜ ∈ cocompact ℝ :=
      Filter.mem_cocompact.mpr ⟨Metric.closedBall (0 : ℝ) 1, isCompact_closedBall (0 : ℝ) 1,
        fun _ hx ↦ hx⟩
    refine Filter.mem_of_superset hcompl fun x hx ↦ ?_
    simp only [Set.mem_compl_iff, Metric.mem_closedBall, Real.dist_eq, sub_zero] at hx
    exact le_of_not_ge hx
  have hφ_bigO : (theta4_shiftPhi z t) =O[cocompact ℝ] fun x : ℝ ↦ |x| ^ (-2 : ℝ) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨max C₁ 0, hev_cocompact.mono fun x hx ↦ ?_⟩
    unfold theta4_shiftPhi
    have hnn : 0 ≤ |x| ^ (-2 : ℝ) := Real.rpow_nonneg (abs_nonneg x) _
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    exact (hC₁ x hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hnn)
  obtain ⟨C₂, hC₂⟩ := hfourier_decay
  have hfourier_bigO : (𝓕 (theta4_shiftPhi z t)) =O[cocompact ℝ] fun ξ : ℝ ↦ |ξ| ^ (-2 : ℝ) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨max C₂ 0, hev_cocompact.mono fun ξ hξ ↦ ?_⟩
    have hnn : 0 ≤ |ξ| ^ (-2 : ℝ) := Real.rpow_nonneg (abs_nonneg ξ) _
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    exact (hC₂ ξ hξ).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hnn)
  have hpoisson := Real.tsum_eq_tsum_fourier_of_rpow_decay hcont_φ
    (by norm_num : (1 : ℝ) < 2) hφ_bigO hfourier_bigO
  -- Step 2: Evaluate the RHS Fourier sum into the q₁ series
  have hrhs_eq :
      (∑' n : ℤ, 𝓕 (theta4_shiftPhi z t) n) =
      (4 * Real.pi / (t : ℂ)) * (∑' n : ℤ,
        Complex.exp (2 * Real.pi * I * (n : ℂ) * z / t) *
          (Complex.exp (-(2 * Real.pi ^ 2 / (t : ℂ)) * ((n : ℂ) ^ 2 + (n : ℂ))) /
            (1 + Complex.exp (-(2 * Real.pi ^ 2 / (t : ℂ)) * (2 * (n : ℂ)))))) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [Real.fourier_real_eq_integral_exp_smul]
    simp only [smul_eq_mul]
    rw [show (∫ v : ℝ, Complex.exp (((-2 * Real.pi * v * (n : ℝ) : ℝ) : ℂ) * I) *
        theta4_shiftPhi z t v) =
      (4 * Real.pi / (t : ℂ)) *
        (Complex.exp (2 * Real.pi * I * (n : ℂ) * z / t) *
          (Complex.exp (-(2 * Real.pi ^ 2 / (t : ℂ)) * ((n : ℂ) ^ 2 + (n : ℂ))) /
            (1 + Complex.exp (-(2 * Real.pi ^ 2 / (t : ℂ)) * (2 * (n : ℂ)))))) by
      have hint_eq :
          (∫ v : ℝ, Complex.exp (((-2 * Real.pi * v * (n : ℝ) : ℝ) : ℂ) * I) *
            theta4_shiftPhi z t v) =
          ∫ v : ℝ, Complex.exp (-2 * Real.pi * I * (v : ℂ) * ((n : ℝ) : ℂ)) *
            coshGaussianIntegral (z + (v : ℂ) * t) t := by
        refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
        unfold theta4_shiftPhi
        simp only [Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_ofNat]
        ring_nf
      rw [hint_eq, fourierIntegral_coshGaussianIntegral_shift ht z n]
      have hcosh_q1 :
          (Complex.cosh (2 * Real.pi ^ 2 * ((n : ℝ) : ℂ) / t))⁻¹ =
          2 * (Complex.exp (-(2 * Real.pi ^ 2 / (t : ℂ)) * (n : ℂ)) /
            (1 + Complex.exp (-(2 * Real.pi ^ 2 / (t : ℂ)) * (2 * (n : ℂ))))) := by
        have hden0 : 1 + Complex.exp (-(2 * Real.pi ^ 2 / (t : ℂ)) * (2 * (n : ℂ))) ≠ 0 := by
          intro h0
          have hre_eq := congrArg Complex.re h0
          have hcast : Complex.exp (-(2 * Real.pi ^ 2 / (t : ℂ)) * (2 * (n : ℂ))) =
              ((Real.exp (-(2 * Real.pi ^ 2 / t) * (2 * (n : ℝ))) : ℝ) : ℂ) := by
            rw [Complex.ofReal_exp]; push_cast; rfl
          rw [hcast] at hre_eq
          simp only [Complex.zero_re, Complex.add_re, Complex.one_re, Complex.ofReal_re] at hre_eq
          linarith [Real.exp_pos (-(2 * Real.pi ^ 2 / t) * (2 * (n : ℝ)))]
        rw [Complex.cosh, inv_div, ← mul_div_assoc]
        have hrel :
            (Complex.exp (2 * Real.pi ^ 2 * ((n : ℝ) : ℂ) / t) +
              Complex.exp (-(2 * Real.pi ^ 2 * ((n : ℝ) : ℂ) / t))) *
              Complex.exp (-(2 * Real.pi ^ 2 / (t : ℂ)) * (n : ℂ)) =
            1 + Complex.exp (-(2 * Real.pi ^ 2 / (t : ℂ)) * (2 * (n : ℂ))) := by
          rw [add_mul, ← Complex.exp_add, ← Complex.exp_add]
          have he1 : 2 * Real.pi ^ 2 * ((n : ℝ) : ℂ) / t +
              -(2 * Real.pi ^ 2 / (t : ℂ)) * (n : ℂ) = 0 := by push_cast; ring
          have he2 : -(2 * Real.pi ^ 2 * ((n : ℝ) : ℂ) / t) +
              -(2 * Real.pi ^ 2 / (t : ℂ)) * (n : ℂ) =
              -(2 * Real.pi ^ 2 / (t : ℂ)) * (2 * (n : ℂ)) := by push_cast; ring
          rw [he1, he2, Complex.exp_zero]
        rw [div_eq_div_iff (by
          intro h0
          have := congrArg (· * Complex.exp (-(2 * Real.pi ^ 2 / (t : ℂ)) * (n : ℂ))) h0
          rw [zero_mul, hrel] at this
          exact hden0 this) hden0]
        calc
          2 * (1 + Complex.exp (-(2 * Real.pi ^ 2 / (t : ℂ)) * (2 * (n : ℂ))))
            = 2 * ((Complex.exp (2 * Real.pi ^ 2 * ((n : ℝ) : ℂ) / t) +
                Complex.exp (-(2 * Real.pi ^ 2 * ((n : ℝ) : ℂ) / t))) *
                Complex.exp (-(2 * Real.pi ^ 2 / (t : ℂ)) * (n : ℂ))) := by rw [hrel]
          _ = _ := by ring
      rw [hcosh_q1]
      have hexp_q1 :
          Complex.exp (2 * Real.pi * I * ((n : ℝ) : ℂ) * z / t -
              2 * Real.pi ^ 2 * ((n : ℝ) : ℂ) ^ 2 / t) *
            Complex.exp (-(2 * Real.pi ^ 2 / (t : ℂ)) * (n : ℂ)) =
          Complex.exp (2 * Real.pi * I * (n : ℂ) * z / t) *
            Complex.exp (-(2 * Real.pi ^ 2 / (t : ℂ)) * ((n : ℂ) ^ 2 + (n : ℂ))) := by
        rw [← Complex.exp_add, ← Complex.exp_add]
        congr 1
        push_cast
        ring
      calc
        2 * (Real.pi : ℂ) / (t : ℂ) *
            Complex.exp (2 * Real.pi * I * ((n : ℝ) : ℂ) * z / t -
              2 * Real.pi ^ 2 * ((n : ℝ) : ℂ) ^ 2 / t) *
            (2 * (Complex.exp (-(2 * Real.pi ^ 2 / (t : ℂ)) * (n : ℂ)) /
              (1 + Complex.exp (-(2 * Real.pi ^ 2 / (t : ℂ)) * (2 * (n : ℂ))))))
          = (4 * (Real.pi : ℂ) / (t : ℂ)) *
              ((Complex.exp (2 * Real.pi * I * ((n : ℝ) : ℂ) * z / t -
                  2 * Real.pi ^ 2 * ((n : ℝ) : ℂ) ^ 2 / t) *
                Complex.exp (-(2 * Real.pi ^ 2 / (t : ℂ)) * (n : ℂ))) /
                (1 + Complex.exp (-(2 * Real.pi ^ 2 / (t : ℂ)) * (2 * (n : ℂ))))) := by ring
        _ = _ := by rw [hexp_q1]; ring]
  -- Step 3: Evaluate the LHS lattice sum via unrolling and triangular geometric summation
  have hlhs_summ : Summable (fun k : ℤ ↦ theta4_shiftPhi z t k) := by
    refine Summable.of_norm_bounded_eventually
      (g := fun k : ℤ ↦ C₁ * ((|(k : ℝ)|) ^ 2)⁻¹) ?_ ?_
    · have hs_nat : Summable (fun n : ℕ ↦ C₁ * ((|(n : ℝ)|) ^ 2)⁻¹) := by
        have htele : Summable (fun n : ℕ ↦
            2 * C₁ * (((n + 1 : ℝ))⁻¹ - ((n + 2 : ℝ))⁻¹)) := by
          refine Summable.mul_left (2 * C₁)
            ⟨1, (hasSum_iff_tendsto_nat_of_nonneg (fun n ↦ ?_) 1).mpr
              (Metric.tendsto_atTop.mpr fun ε hε ↦ ?_)⟩
          · rw [sub_nonneg]
            exact inv_anti₀ (by positivity) (by linarith)
          · let M₀ : ℕ := Nat.ceil ε⁻¹ + 1
            refine ⟨M₀, fun N hN ↦ ?_⟩
            have hsum_t : ∀ K : ℕ, (∑ i ∈ Finset.range K, (((i + 1 : ℝ))⁻¹ - ((i + 2 : ℝ))⁻¹)) =
                1 - ((K + 1 : ℝ))⁻¹ := by
              intro K
              induction K with
              | zero => simp
              | succ K ih =>
                rw [Finset.sum_range_succ, ih]
                push_cast
                ring
            rw [hsum_t N, Real.dist_eq]
            have hposN : (0 : ℝ) < N + 1 := by positivity
            have hlt : ((N + 1 : ℝ))⁻¹ < ε := by
              rw [inv_lt_comm₀ hposN hε]
              have : ε⁻¹ ≤ (N : ℝ) :=
                le_trans (Nat.le_ceil _) (by exact_mod_cast (by omega : Nat.ceil ε⁻¹ ≤ N))
              linarith
            rw [show (1 - ((N + 1 : ℝ))⁻¹) - 1 = -((N + 1 : ℝ))⁻¹ by ring,
              abs_neg, abs_of_pos (inv_pos.mpr hposN)]
            exact hlt
        have hC₁_nonneg : 0 ≤ C₁ :=
          le_trans (norm_nonneg _) (by simpa using hC₁ 1 (by norm_num))
        have hshift_back : Summable (fun n : ℕ ↦ C₁ * ((n : ℝ) ^ 2)⁻¹) := by
          rw [← summable_nat_add_iff 1]
          refine Summable.of_nonneg_of_le
            (fun n ↦ mul_nonneg hC₁_nonneg (by positivity))
            (fun n ↦ ?_) htele
          have hdiff : ((n + 1 : ℝ))⁻¹ - ((n + 2 : ℝ))⁻¹ =
              (((n + 1 : ℝ) * (n + 2 : ℝ)))⁻¹ := by
            have h1 : (n + 1 : ℝ) ≠ 0 := by positivity
            have h2 : (n + 2 : ℝ) ≠ 0 := by positivity
            field_simp [h1, h2]
            ring
          rw [hdiff, show 2 * C₁ * (((n + 1 : ℝ) * (n + 2 : ℝ)))⁻¹ =
              C₁ * (2 * (((n + 1 : ℝ) * (n + 2 : ℝ)))⁻¹) by ring]
          refine mul_le_mul_of_nonneg_left ?_ hC₁_nonneg
          rw [le_mul_inv_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity)]
          push_cast
          calc
            ((n : ℝ) + 1) * ((n : ℝ) + 2)
              ≤ ((n : ℝ) + 1) * (2 * ((n : ℝ) + 1)) :=
                  mul_le_mul_of_nonneg_left (by linarith [show (0 : ℝ) ≤ (n : ℝ) by positivity])
                    (by positivity)
            _ = 2 * ((n : ℝ) + 1) ^ 2 := by ring
            _ = ((n : ℝ) + 1) ^ 2 * 2 := by ring
        refine hshift_back.congr fun n ↦ ?_
        simp
      exact Summable.of_nat_of_neg hs_nat (by simpa using hs_nat)
    · rw [Filter.eventually_cofinite]
      have hfin : {k : ℤ | ¬‖theta4_shiftPhi z t k‖ ≤ C₁ * ((|(k : ℝ)|) ^ 2)⁻¹} ⊆ {-1, 0, 1} := by
        intro k hk
        simp only [Set.mem_ofPred_eq] at hk
        by_contra hnot
        simp only [mem_insert_iff, mem_singleton_iff, not_or] at hnot
        have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by
          rcases k with (_ | n) | n
          · exact False.elim (hnot.2.1 rfl)
          · by_cases hn : n = 0
            · subst hn; exact False.elim (hnot.2.2 rfl)
            · have : (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n + 1)
              have hnn : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by positivity
              rw [Int.ofNat_eq_natCast, Int.cast_natCast, abs_of_nonneg hnn]
              linarith
          · by_cases hn : n = 0
            · subst hn; exact False.elim (hnot.1 rfl)
            · have : (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n + 1)
              have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
              rw [Int.cast_negSucc, abs_neg, abs_of_pos hpos]
              linarith
        have hle := hC₁ (k : ℝ) hk1
        have hx0 : 0 < |(k : ℝ)| := lt_of_lt_of_le zero_lt_one hk1
        rw [Real.rpow_neg hx0.le, Real.rpow_two] at hle
        unfold theta4_shiftPhi at hk
        exact hk hle
      exact (Set.Finite.subset (by simp) hfin)
  have hhom_summ : Summable (theta4_homTerm z t) := by
    have hτ : 0 < (I * (t : ℂ) / (2 * Real.pi)).im := by
      have : (I * (t : ℂ) / (2 * Real.pi)).im = t / (2 * Real.pi) := by
        rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.div_ofReal_im]
        simp
      rw [this]; positivity
    have hs := (summable_jacobiTheta₂_term_iff (I * z / (2 * Real.pi) + 1 / 2)
      (I * (t : ℂ) / (2 * Real.pi))).mpr hτ
    refine hs.congr fun k ↦ ?_
    unfold jacobiTheta₂_term theta4_homTerm
    have hsign : Complex.exp ((k : ℂ) * (Real.pi * I)) = (-1 : ℂ) ^ k := by
      rw [Complex.exp_int_mul, Complex.exp_pi_mul_I]
    rw [← hsign, ← Complex.exp_add]
    congr 1
    field_simp [hpi0]
    ring_nf
    simp [Complex.I_sq]
    ring
  have hhom_theta4 :
      (∑' k : ℤ, theta4_homTerm z t k) =
        jacobiTheta4 (I * z / 2) (I * (t : ℂ) / (2 * Real.pi)) := by
    rw [jacobiTheta4_eq_tsum_int]
    refine tsum_congr fun k ↦ ?_
    unfold theta4_homTerm
    congr 2
    field_simp [hpi0]
    ring_nf
    simp [Complex.I_sq]
    ring
  have hφ_pos : ∀ m : ℕ, theta4_shiftPhi z t m =
      theta4_homTerm z t m * coshGaussianIntegral z t +
      2 * ∑ j ∈ Finset.Icc 1 m, (-1 : ℂ) ^ (m - j) *
        Complex.exp (-((m : ℂ) - (j : ℂ) + 1 / 2) * z -
          (1 / 2 : ℂ) * ((m : ℂ) ^ 2 - ((j : ℂ) - 1 / 2) ^ 2) * t) := by
    intro m
    unfold theta4_shiftPhi theta4_homTerm
    exact coshGaussianIntegral_add_nat_mul ht z m
  have hφ_neg : ∀ m : ℕ, theta4_shiftPhi z t (-(m + 1 : ℕ)) =
      theta4_homTerm z t (-(m + 1 : ℕ)) * coshGaussianIntegral z t +
      2 * ∑ j ∈ Finset.Icc 1 (m + 1), (-1 : ℂ) ^ (m + 1 - j) *
        Complex.exp ((((m + 1 : ℕ) : ℂ) - (j : ℂ) + 1 / 2) * z -
          (1 / 2 : ℂ) * (((m + 1 : ℕ) : ℂ) ^ 2 - ((j : ℂ) - 1 / 2) ^ 2) * t) := by
    intro m
    unfold theta4_shiftPhi theta4_homTerm
    rw [Int.cast_neg, Int.cast_natCast, Complex.ofReal_neg, Complex.ofReal_natCast]
    have harg : z + -((m + 1 : ℕ) : ℂ) * (t : ℂ) =
        -((-z) + ((m + 1 : ℕ) : ℂ) * (t : ℂ)) := by ring
    rw [harg, coshGaussianIntegral_neg, coshGaussianIntegral_add_nat_mul ht (-z) (m + 1),
      coshGaussianIntegral_neg]
    have hsign : (-1 : ℂ) ^ (-(m + 1 : ℕ) : ℤ) = (-1 : ℂ) ^ (m + 1) := by
      rw [zpow_neg, zpow_natCast, ← inv_pow, inv_neg_one]
    rw [hsign]
    congr 1
    · congr 1
      congr 1
      simp only [Nat.cast_add, Nat.cast_one]; ring_nf
    · congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1
      congr 1
      simp only [Nat.cast_add, Nat.cast_one]; ring_nf
  have hsumm_pos : Summable (fun m : ℕ ↦ theta4_shiftPhi z t m) := by
    have h := hlhs_summ.comp_injective Nat.cast_injective
    refine h.congr fun m ↦ ?_
    dsimp [Function.comp_def]
    simp
  have hsumm_neg : Summable (fun m : ℕ ↦ theta4_shiftPhi z t (-(m + 1 : ℕ))) := by
    have h := hlhs_summ.comp_injective
      (fun a b (hab : (-(a + 1 : ℕ) : ℤ) = -(b + 1 : ℕ)) ↦ by omega)
    refine h.congr fun m ↦ ?_
    dsimp [Function.comp_def]
    congr 1; push_cast; ring
  have hsumm_hom_pos :
      Summable (fun m : ℕ ↦ theta4_homTerm z t m * coshGaussianIntegral z t) :=
    (hhom_summ.comp_injective Nat.cast_injective).mul_right _
  have hsumm_hom_neg :
      Summable (fun m : ℕ ↦ theta4_homTerm z t (-(m + 1 : ℕ)) * coshGaussianIntegral z t) :=
    (hhom_summ.comp_injective
      (fun a b (h : (-(a + 1 : ℕ) : ℤ) = -(b + 1 : ℕ)) ↦ by omega)).mul_right _
  have hsumm_rem_pos : Summable (fun m : ℕ ↦
      theta4_shiftPhi z t m - theta4_homTerm z t m * coshGaussianIntegral z t) :=
    hsumm_pos.sub hsumm_hom_pos
  have hsumm_rem_neg : Summable (fun m : ℕ ↦
      theta4_shiftPhi z t (-(m + 1 : ℕ)) -
        theta4_homTerm z t (-(m + 1 : ℕ)) * coshGaussianIntegral z t) :=
    hsumm_neg.sub hsumm_hom_neg
  have htail_pair_eq : ∀ n : ℕ,
      (theta4_shiftPhi z t ((n : ℝ) + 1) -
          theta4_homTerm z t ((n : ℤ) + 1) * coshGaussianIntegral z t) +
      (theta4_shiftPhi z t (-(n + 1 : ℕ)) -
          theta4_homTerm z t (-(n + 1 : ℕ)) * coshGaussianIntegral z t) =
        theta4_tailPair z t n := by
    intro n
    have hp := hφ_pos (n + 1)
    push_cast at hp
    rw [hp, hφ_neg n]
    unfold theta4_tailPair
    rw [add_sub_cancel_left, add_sub_cancel_left, ← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [sub_eq_add_neg (-_ * z), Complex.exp_add, sub_eq_add_neg (_ * z), Complex.exp_add]
    have hq_exp :
        Complex.exp (-(1 / 2 * (((n : ℂ) + 1) ^ 2 - ((j : ℂ) - 1 / 2) ^ 2) * t)) =
        Complex.exp (-(1 / 2 * (((n + 1 : ℕ) : ℂ) ^ 2 - ((j : ℂ) - 1 / 2) ^ 2) * t)) := by
      push_cast; rfl
    rw [hq_exp, ← mul_add, ← add_mul, ← mul_assoc]
    refine congrArg₂ (· * ·)
      (congrArg ((-1 : ℂ) ^ (n + 1 - j) * ·)
        (congrArg₂ (· + ·) (congrArg Complex.exp (by push_cast; ring)) rfl))
      (congrArg Complex.exp (by ring))
  have htail_summ : Summable (theta4_tailPair z t) := by
    have hshift' : Summable (fun n : ℕ ↦
        theta4_shiftPhi z t ((n + 1 : ℕ) : ℝ) -
          theta4_homTerm z t (n + 1 : ℕ) * coshGaussianIntegral z t) :=
      (summable_nat_add_iff 1).mpr hsumm_rem_pos
    have hshift : Summable (fun n : ℕ ↦
        theta4_shiftPhi z t ((n : ℝ) + 1) -
          theta4_homTerm z t ((n : ℤ) + 1) * coshGaussianIntegral z t) :=
      hshift'.congr fun n ↦ by push_cast; rfl
    simpa only [htail_pair_eq] using hshift.add hsumm_rem_neg
  have hlhs_total :
      (∑' k : ℤ, theta4_shiftPhi z t k) =
      jacobiTheta4 (I * z / 2) (I * (t : ℂ) / (2 * Real.pi)) * coshGaussianIntegral z t +
        ∑' n : ℕ, theta4_tailPair z t n := by
    have hsplit_phi :
        (∑' k : ℤ, theta4_shiftPhi z t k) =
        (∑' m : ℕ, theta4_shiftPhi z t m) +
          ∑' m : ℕ, theta4_shiftPhi z t (-(m + 1 : ℕ)) := by
      rw [tsum_int_split hsumm_pos (hsumm_neg.congr fun n ↦ by congr 1; push_cast; ring)]
      congr 1
      refine tsum_congr fun m ↦ ?_
      congr 1; push_cast; ring
    have hpos_split : (∑' m : ℕ, theta4_shiftPhi z t m) =
        (∑' m : ℕ, theta4_homTerm z t m * coshGaussianIntegral z t) +
          ∑' m : ℕ, (theta4_shiftPhi z t m - theta4_homTerm z t m * coshGaussianIntegral z t) := by
      rw [← hsumm_hom_pos.tsum_add hsumm_rem_pos]
      refine tsum_congr fun m ↦ ?_; ring
    have hneg_split : (∑' m : ℕ, theta4_shiftPhi z t (-(m + 1 : ℕ))) =
        (∑' m : ℕ, theta4_homTerm z t (-(m + 1 : ℕ)) * coshGaussianIntegral z t) +
          ∑' m : ℕ, (theta4_shiftPhi z t (-(m + 1 : ℕ)) -
            theta4_homTerm z t (-(m + 1 : ℕ)) * coshGaussianIntegral z t) := by
      rw [← hsumm_hom_neg.tsum_add hsumm_rem_neg]
      refine tsum_congr fun m ↦ ?_; ring
    have hrem0 : theta4_shiftPhi z t ((0 : ℕ) : ℝ) -
        theta4_homTerm z t ((0 : ℕ) : ℤ) * coshGaussianIntegral z t = 0 := by
      rw [hφ_pos 0]; simp [theta4_homTerm]
    have hpos_tail_shift :
        (∑' m : ℕ, (theta4_shiftPhi z t m - theta4_homTerm z t m * coshGaussianIntegral z t)) =
        ∑' n : ℕ, (theta4_shiftPhi z t ((n : ℝ) + 1) -
          theta4_homTerm z t ((n : ℤ) + 1) * coshGaussianIntegral z t) := by
      rw [hsumm_rem_pos.tsum_eq_zero_add, hrem0, zero_add]
      refine tsum_congr fun n ↦ ?_
      push_cast; rfl
    have hhom_comb :
        (∑' m : ℕ, theta4_homTerm z t m * coshGaussianIntegral z t) +
          (∑' m : ℕ, theta4_homTerm z t (-(m + 1 : ℕ)) * coshGaussianIntegral z t) =
        jacobiTheta4 (I * z / 2) (I * (t : ℂ) / (2 * Real.pi)) * coshGaussianIntegral z t := by
      have hsplit_hom :
          (∑' m : ℕ, theta4_homTerm z t m) +
            (∑' m : ℕ, theta4_homTerm z t (-(m + 1 : ℕ))) =
          ∑' k : ℤ, theta4_homTerm z t k := by
        rw [tsum_int_split (hhom_summ.comp_injective Nat.cast_injective)
          (hhom_summ.comp_injective (fun a b (h : (-(a + 1 : ℕ) : ℤ) = -(b + 1 : ℕ)) ↦ by omega))]
      rw [tsum_mul_right, tsum_mul_right, ← add_mul, hsplit_hom, hhom_theta4]
    have htail_comb :
        (∑' n : ℕ, (theta4_shiftPhi z t ((n : ℝ) + 1) -
            theta4_homTerm z t ((n : ℤ) + 1) * coshGaussianIntegral z t)) +
          (∑' n : ℕ, (theta4_shiftPhi z t (-(n + 1 : ℕ)) -
            theta4_homTerm z t (-(n + 1 : ℕ)) * coshGaussianIntegral z t)) =
        ∑' n : ℕ, theta4_tailPair z t n := by
      have hshift' : Summable (fun n : ℕ ↦
          theta4_shiftPhi z t ((n + 1 : ℕ) : ℝ) -
            theta4_homTerm z t (n + 1 : ℕ) * coshGaussianIntegral z t) :=
        (summable_nat_add_iff 1).mpr hsumm_rem_pos
      have hshift : Summable (fun n : ℕ ↦
          theta4_shiftPhi z t ((n : ℝ) + 1) -
            theta4_homTerm z t ((n : ℤ) + 1) * coshGaussianIntegral z t) :=
        hshift'.congr fun n ↦ by push_cast; rfl
      rw [← hshift.tsum_add hsumm_rem_neg]
      exact tsum_congr htail_pair_eq
    have h4 (a b c d : ℂ) : (a + b) + (c + d) = (a + c) + (b + d) := by ring
    exact ((hsplit_phi.trans (congrArg₂ (· + ·) hpos_split hneg_split)).trans
      (congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl hpos_tail_shift) rfl)).trans
      ((h4 _ _ _ _).trans (congrArg₂ (· + ·) hhom_comb htail_comb))
  have htail_eq_G : (∑' n : ℕ, theta4_tailPair z t n) = ∑' r : ℕ, theta4_resPair z t r :=
    theta4_tailPair_tsum_eq ht z htail_summ
  have hres_eq := theta4_resPair_tsum_eq ht z
  have hpoisson0 : (∑' k : ℤ, theta4_shiftPhi z t k) = ∑' n : ℤ, 𝓕 (theta4_shiftPhi z t) n := by
    simpa using hpoisson 0
  have hcomb := hpoisson0.trans hrhs_eq
  rw [hlhs_total, htail_eq_G, hres_eq] at hcomb
  linear_combination hcomb

/-- Proposition 3.1(ii) (`\label{propPoisson}`, `\label{PoissonTheta2}`):
With $q = e^{-\frac{1}{2}t}$ and $q_1 = e^{-\frac{2\pi^2}{t}}$,
$$\vartheta_2\left(\frac{i}{2}z, \frac{it}{2\pi}\right) g(z, t) =
\frac{4\pi}{t} \sum_{n=-\infty}^\infty (-1)^n e^{-\frac{2\pi i}{t}(n - \frac{1}{2}) z}
\frac{q_1^{n^2 - \frac{1}{4}}}{1 - q_1^{2n - 1}}
+ 2 \sum_{n=-\infty}^\infty e^{n z} \frac{q^{n^2 + n}}{1 + q^{2n}}.$$ -/
theorem coshGaussianIntegral_theta2_series {t : ℝ} (ht : 0 < t) (z : ℂ) :
    jacobiTheta2 (I * z / 2) (I * (t : ℂ) / (2 * Real.pi)) * coshGaussianIntegral z t =
      (4 * Real.pi / (t : ℂ)) * (∑' n : ℤ, (-1 : ℂ) ^ n *
        Complex.exp (-2 * Real.pi * I / (t : ℂ) * ((n : ℂ) - 1 / 2) * z) *
        (Complex.exp (-(2 * Real.pi ^ 2 / (t : ℂ)) * ((n : ℂ) ^ 2 - 1 / 4)) /
          (1 - Complex.exp (-(2 * Real.pi ^ 2 / (t : ℂ)) * (2 * (n : ℂ) - 1))))) +
      2 * (∑' n : ℤ, Complex.exp ((n : ℂ) * z) *
        (Complex.exp (-(1 / 2 : ℂ) * (t : ℂ) * ((n : ℂ) ^ 2 + (n : ℂ))) /
          (1 + Complex.exp (-(1 / 2 : ℂ) * (t : ℂ) * (2 * (n : ℂ)))))) := by
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  let t' : ℝ := 4 * Real.pi ^ 2 / t
  have ht' : 0 < t' := by dsimp only [t']; positivity
  have ht'0 : (t' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht'.ne'
  let z' : ℂ := 2 * Real.pi * z / (I * (t : ℂ))
  have hbase := coshGaussianIntegral_theta4_series ht' z'
  have htheta_rel :
      jacobiTheta4 (I * z' / 2) (I * (t' : ℂ) / (2 * Real.pi)) =
        (Real.sqrt (t / (2 * Real.pi)) : ℂ) * Complex.exp (-z ^ 2 / (2 * (t : ℂ))) *
          jacobiTheta2 (I * z / 2) (I * (t : ℂ) / (2 * Real.pi)) := by
    rw [jacobiTheta4_imaginary_transform ht' z']
    have hsq : Real.sqrt (2 * Real.pi / t') = Real.sqrt (t / (2 * Real.pi)) := by
      congr 1; dsimp only [t']; field_simp [ht.ne', Real.pi_ne_zero]; norm_num
    have hexp : Complex.exp (z' ^ 2 / (2 * (t' : ℂ))) = Complex.exp (-z ^ 2 / (2 * (t : ℂ))) := by
      congr 1; dsimp only [z', t']; push_cast; field_simp [ht0, hpi0, Complex.I_ne_zero]
      ring_nf; simp [Complex.I_sq]
    have hw : Real.pi * z' / (t' : ℂ) = -(I * z / 2) := by
      dsimp only [z', t']; push_cast; field_simp [ht0, hpi0, Complex.I_ne_zero]
      ring_nf; simp [Complex.I_sq]
    have htau : I * (2 * Real.pi / (t' : ℂ)) = I * (t : ℂ) / (2 * Real.pi) := by
      dsimp only [t']; push_cast; field_simp [ht0, hpi0]; norm_num
    rw [hsq, hexp, hw, htau, jacobiTheta2_neg_left]
  have hg_rel :
      coshGaussianIntegral z t =
        (Real.sqrt (2 * Real.pi / t) : ℂ) * Complex.exp (-(1 / (2 * (t : ℂ))) * z ^ 2) *
          coshGaussianIntegral z' t' := by
    simpa only [z', t'] using coshGaussianIntegral_modular ht z
  have hlhs_prod :
      ((2 * Real.pi : ℂ) / (t : ℂ)) *
        (jacobiTheta4 (I * z' / 2) (I * (t' : ℂ) / (2 * Real.pi)) * coshGaussianIntegral z' t') =
      jacobiTheta2 (I * z / 2) (I * (t : ℂ) / (2 * Real.pi)) * coshGaussianIntegral z t := by
    rw [htheta_rel, hg_rel]
    have hsq_prod :
        ((2 * Real.pi : ℂ) / (t : ℂ)) * (Real.sqrt (t / (2 * Real.pi)) : ℂ) =
          (Real.sqrt (2 * Real.pi / t) : ℂ) := by
      have hcast : ((2 * Real.pi : ℂ) / (t : ℂ)) = ((2 * Real.pi / t : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hcast, ← Complex.ofReal_mul]
      congr 1
      calc
        (2 * Real.pi / t) * Real.sqrt (t / (2 * Real.pi))
          = (Real.sqrt (2 * Real.pi / t) * Real.sqrt (2 * Real.pi / t)) *
              Real.sqrt (t / (2 * Real.pi)) := by
            rw [Real.mul_self_sqrt (by positivity)]
        _ = Real.sqrt (2 * Real.pi / t) *
              (Real.sqrt (2 * Real.pi / t) * Real.sqrt (t / (2 * Real.pi))) := by ring
        _ = Real.sqrt (2 * Real.pi / t) * Real.sqrt ((2 * Real.pi / t) * (t / (2 * Real.pi))) := by
            rw [← Real.sqrt_mul (by positivity)]
        _ = Real.sqrt (2 * Real.pi / t) := by
            have h1 : (2 * Real.pi / t) * (t / (2 * Real.pi)) = 1 := by
              field_simp [ht.ne', Real.pi_ne_zero]
            rw [h1, Real.sqrt_one, mul_one]
    have hexp_eq : Complex.exp (-z ^ 2 / (2 * (t : ℂ))) =
        Complex.exp (-(1 / (2 * (t : ℂ))) * z ^ 2) := by
      congr 1; ring
    rw [hexp_eq]
    calc
      ((2 * Real.pi : ℂ) / (t : ℂ)) *
          ((Real.sqrt (t / (2 * Real.pi)) : ℂ) * Complex.exp (-(1 / (2 * (t : ℂ))) * z ^ 2) *
            jacobiTheta2 (I * z / 2) (I * (t : ℂ) / (2 * Real.pi)) *
            coshGaussianIntegral z' t')
        = (((2 * Real.pi : ℂ) / (t : ℂ)) * (Real.sqrt (t / (2 * Real.pi)) : ℂ)) *
            Complex.exp (-(1 / (2 * (t : ℂ))) * z ^ 2) *
            jacobiTheta2 (I * z / 2) (I * (t : ℂ) / (2 * Real.pi)) *
            coshGaussianIntegral z' t' := by ring
      _ = (Real.sqrt (2 * Real.pi / t) : ℂ) * Complex.exp (-(1 / (2 * (t : ℂ))) * z ^ 2) *
            jacobiTheta2 (I * z / 2) (I * (t : ℂ) / (2 * Real.pi)) *
            coshGaussianIntegral z' t' := by rw [hsq_prod]
      _ = _ := by ring
  rw [← hlhs_prod, hbase, mul_add]
  congr 1
  · rw [← mul_assoc, ← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    have hc : ((2 * Real.pi : ℂ) / (t : ℂ)) * 2 = 4 * Real.pi / (t : ℂ) := by ring
    have he1 : ((n : ℂ) - 1 / 2) * z' = -2 * Real.pi * I / (t : ℂ) * ((n : ℂ) - 1 / 2) * z := by
      dsimp only [z']; field_simp [ht0, Complex.I_ne_zero]; ring_nf; simp [Complex.I_sq]; ring
    have he2 : -(1 / 2 : ℂ) * (t' : ℂ) = -(2 * Real.pi ^ 2 / (t : ℂ)) := by
      dsimp only [t']; push_cast; field_simp [ht0]; ring
    rw [← mul_assoc, hc, he1, he2]
    ring
  · rw [← mul_assoc, ← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    have hc : ((2 * Real.pi : ℂ) / (t : ℂ)) * (4 * Real.pi / (t' : ℂ)) = 2 := by
      dsimp only [t']; push_cast; field_simp [ht0, hpi0]
    have he1 : 2 * Real.pi * I * (n : ℂ) * z' / (t' : ℂ) = (n : ℂ) * z := by
      dsimp only [z', t']; push_cast; field_simp [ht0, hpi0, Complex.I_ne_zero]; ring
    have he2 : -(2 * Real.pi ^ 2 / (t' : ℂ)) = -(1 / 2 : ℂ) * (t : ℂ) := by
      dsimp only [t']; push_cast; field_simp [ht0, hpi0]; ring
    rw [← mul_assoc, hc, he1, he2, mul_assoc]

end Papers.arxiv_2607_07889
