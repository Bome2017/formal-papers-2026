module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tolibjon Ismoilov, "Sharp sign uncertainty
   for trigonometric polynomials", arXiv:2606.02299, https://arxiv.org/abs/2606.02299. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_02299.RKHSKernel
public import Papers.arxiv_2606_02299.OPUCBridge

import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# RKHS Phase Function, Para-Orthogonal Zero Interlacing, and Laurent Quadrature

This module formalizes the self-reciprocal auxiliary polynomials `A`, `B` and para-orthogonal
polynomials `T_θ` (`§3.1.1`), the smooth monotone phase function `φ(t)` with derivative formula
(`lem:derivative-of-the-phase`), simplicity and interlacing of zeros
(`lem:interlacing-property-of-zeros`, `§3.1.2`), the `H_n(P)` norm quadrature identity
`\eqref{eq:quadrature formula for the norm in RKHSoP}`, and the `(n + 1)`-point quadrature formula
for Laurent and trigonometric polynomials (`lem:quadrature-formula-for-laurent-polynomials`,
`§3.3.2`) of Tolibjon Ismoilov, *Sharp sign uncertainty for trigonometric polynomials*
(`arXiv:2606.02299v1`).

## Main declarations

* `Papers.«arxiv-2606.02299».IsHermiteBiehlerPoly`: formal-degree `n + 1` Hermite–Biehler condition
  unifying `IsRKHSPoly n P` and `opucRKHSPoly μ n` (including zero Verblunsky coefficients).
* `Papers.«arxiv-2606.02299».rkhsPolyA`, `Papers.«arxiv-2606.02299».rkhsPolyB`,
  `Papers.«arxiv-2606.02299».rkhsParaOrthog`: auxiliary self-reciprocal polynomials `A`, `B`,
  para-orthogonal polynomials `T_θ`, kernel representation
  `\eqref{eq:reproducing-kernel-with-A-and-B}`, unit-circle root localization, and kernel
  orthogonality.
* `Papers.«arxiv-2606.02299».rkhsPhaseIntegrand`, `Papers.«arxiv-2606.02299».rkhsPhaseInit`,
  `Papers.«arxiv-2606.02299».rkhsPhase`, `Papers.«arxiv-2606.02299».hasDerivAt_rkhsPhase`,
  `Papers.«arxiv-2606.02299».strictMono_rkhsPhase`,
  `Papers.«arxiv-2606.02299».exp_two_mul_I_mul_rkhsPhase`,
  `Papers.«arxiv-2606.02299».eval_rkhsParaOrthog_exp_eq_zero_iff`,
  `Papers.«arxiv-2606.02299».nodup_roots_rkhsParaOrthog`,
  `Papers.«arxiv-2606.02299».card_roots_toFinset_rkhsParaOrthog`,
  `Papers.«arxiv-2606.02299».rkhsPhase_add_one`,
  `Papers.«arxiv-2606.02299».rkhsParaOrthog_zeros_interlace`: smooth phase function, derivative
  identity, zero simplicity, period increment, and zero interlacing.
* `Papers.«arxiv-2606.02299».rkhsInner_eq_sum_roots_rkhsParaOrthog`,
  `Papers.«arxiv-2606.02299».rkhsInner_self_re_eq_sum_roots_rkhsParaOrthog`: orthogonal kernel
  expansion and norm quadrature `\eqref{eq:quadrature formula for the norm in RKHSoP}`.
* `Papers.«arxiv-2606.02299».isHermiteBiehlerPoly_opucRKHSPoly`,
  `Papers.«arxiv-2606.02299».rkhsInner_opucRKHSPoly_eq_circlePolyInner`,
  `Papers.«arxiv-2606.02299».laurent_monomial_quadrature`,
  `Papers.«arxiv-2606.02299».trigPoly_quadrature_formula`: `(n + 1)`-point quadrature formula
  for Laurent and trigonometric polynomials.

## Source correspondence

* Auxiliary polynomials `A`, `B`, `T_θ`, kernel formula
  `\eqref{eq:reproducing-kernel-with-A-and-B}`, and norm quadrature
  `\eqref{eq:quadrature formula for the norm in RKHSoP}` (Section 3.1.1, lines 709–730 of
  `arXiv:2606.02299v1`).
* Phase function `\varphi(t)`, Lemma `\ref{lem:derivative-of-the-phase}`, and Lemma
  `\ref{lem:interlacing-property-of-zeros}` (Section 3.1.2, lines 733–799 of `arXiv:2606.02299v1`).
* Lemma `\ref{lem:quadrature-formula-for-laurent-polynomials}` (Section 3.3.2, lines 904–958 of
  `arXiv:2606.02299v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_02299

open Polynomial Finset MeasureTheory Set
open scoped ComplexConjugate

/-! ### Formal-Degree Hermite–Biehler Condition and Reproducing Kernel API -/

/-- Formal-degree `n + 1` Hermite–Biehler condition: `P.degree ≤ n + 1`, strict inequality
`‖P^*(z)‖ < ‖P(z)‖` on the open unit disk `‖z‖ < 1`, and nonvanishing on `Circle`. This includes
both `IsRKHSPoly n P` and `opucRKHSPoly μ n` (even when `α_{n+1} = 0`, e.g. Haar measure). -/
@[expose] def IsHermiteBiehlerPoly (n : ℕ) (P : ℂ[X]) : Prop :=
  P.degree ≤ ((n + 1 : ℕ) : WithBot ℕ) ∧
    (∀ z : ℂ, ‖z‖ < 1 → ‖(Polynomial.circleStar (n + 1) P).eval z‖ < ‖P.eval z‖) ∧
    (∀ z : Circle, P.eval (z : ℂ) ≠ 0)

theorem isHermiteBiehlerPoly_def (n : ℕ) (P : ℂ[X]) :
    IsHermiteBiehlerPoly n P =
      (P.degree ≤ ((n + 1 : ℕ) : WithBot ℕ) ∧
        (∀ z : ℂ, ‖z‖ < 1 → ‖(Polynomial.circleStar (n + 1) P).eval z‖ < ‖P.eval z‖) ∧
        (∀ z : Circle, P.eval (z : ℂ) ≠ 0)) :=
  rfl

@[simp, grind =]
theorem isHermiteBiehlerPoly_iff {n : ℕ} {P : ℂ[X]} :
    IsHermiteBiehlerPoly n P ↔
      P.degree ≤ ((n + 1 : ℕ) : WithBot ℕ) ∧
        (∀ z : ℂ, ‖z‖ < 1 → ‖(Polynomial.circleStar (n + 1) P).eval z‖ < ‖P.eval z‖) ∧
        (∀ z : Circle, P.eval (z : ℂ) ≠ 0) :=
  Iff.rfl

theorem IsHermiteBiehlerPoly.degree_le {n : ℕ} {P : ℂ[X]} (hP : IsHermiteBiehlerPoly n P) :
    P.degree ≤ ((n + 1 : ℕ) : WithBot ℕ) :=
  hP.1

theorem IsHermiteBiehlerPoly.hermiteBiehler {n : ℕ} {P : ℂ[X]} (hP : IsHermiteBiehlerPoly n P)
    {z : ℂ} (hz : ‖z‖ < 1) :
    ‖(Polynomial.circleStar (n + 1) P).eval z‖ < ‖P.eval z‖ :=
  hP.2.1 z hz

theorem IsHermiteBiehlerPoly.eval_circle_ne_zero {n : ℕ} {P : ℂ[X]}
    (hP : IsHermiteBiehlerPoly n P) (z : Circle) :
    P.eval (z : ℂ) ≠ 0 :=
  hP.2.2 z

theorem IsRKHSPoly.isHermiteBiehlerPoly {n : ℕ} {P : ℂ[X]} (hP : IsRKHSPoly n P) :
    IsHermiteBiehlerPoly n P :=
  ⟨hP.degree_eq.le, fun _ hz ↦ hP.hermiteBiehler hz, hP.eval_circle_ne_zero⟩

theorem IsHermiteBiehlerPoly.eval_ne_zero_of_norm_lt_one {n : ℕ} {P : ℂ[X]}
    (hP : IsHermiteBiehlerPoly n P) {z : ℂ} (hz : ‖z‖ < 1) :
    P.eval z ≠ 0 := by
  intro h0
  have hlt := hP.hermiteBiehler hz
  rw [h0, norm_zero] at hlt
  exact (norm_nonneg _).not_gt hlt

theorem IsHermiteBiehlerPoly.eval_ne_zero_closedBall {n : ℕ} {P : ℂ[X]}
    (hP : IsHermiteBiehlerPoly n P) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    P.eval z ≠ 0 := by
  rcases lt_or_eq_of_le hz with hlt | heq
  · exact hP.eval_ne_zero_of_norm_lt_one hlt
  · exact hP.eval_circle_ne_zero ⟨z, mem_sphere_zero_iff_norm.mpr heq⟩

theorem IsHermiteBiehlerPoly.norm_gt_on_ext {n : ℕ} {P : ℂ[X]}
    (hP : IsHermiteBiehlerPoly n P) {z : ℂ} (hz : 1 < ‖z‖) :
    ‖P.eval z‖ < ‖(Polynomial.circleStar (n + 1) P).eval z‖ := by
  have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  let w : ℂ := (starRingEnd ℂ z)⁻¹
  have hw_lt : ‖w‖ < 1 := by
    rw [norm_inv, Complex.norm_conj]
    exact inv_lt_one_of_one_lt₀ hz
  have hstar_eq : (Polynomial.circleStar (n + 1) P).eval z =
      z ^ (n + 1) * starRingEnd ℂ (P.eval w) :=
    Polynomial.eval_circleStar_eq_pow_mul_conj_eval (n + 1) hP.degree_le hz_ne
  have hdouble_eq : P.eval z =
      z ^ (n + 1) * starRingEnd ℂ ((Polynomial.circleStar (n + 1) P).eval w) := by
    calc
      P.eval z = (Polynomial.circleStar (n + 1) (Polynomial.circleStar (n + 1) P)).eval z := by
        rw [Polynomial.circleStar_circleStar hP.degree_le]
      _ = z ^ (n + 1) * starRingEnd ℂ ((Polynomial.circleStar (n + 1) P).eval w) :=
        Polynomial.eval_circleStar_eq_pow_mul_conj_eval (n + 1)
          (Polynomial.degree_circleStar_le (n + 1) P) hz_ne
  rw [hdouble_eq, hstar_eq, norm_mul, norm_mul, norm_pow, Complex.norm_conj, Complex.norm_conj]
  exact mul_lt_mul_of_pos_left (hP.hermiteBiehler hw_lt) (pow_pos (norm_pos_iff.mpr hz_ne) (n + 1))

theorem IsHermiteBiehlerPoly.circleStar_eval_ne_zero_of_one_le_norm {n : ℕ} {P : ℂ[X]}
    (hP : IsHermiteBiehlerPoly n P) {z : ℂ} (hz : 1 ≤ ‖z‖) :
    (Polynomial.circleStar (n + 1) P).eval z ≠ 0 := by
  rcases lt_or_eq_of_le hz with hlt | heq
  · exact norm_ne_zero_iff.mp ((norm_nonneg _).trans_lt (hP.norm_gt_on_ext hlt)).ne'
  · let zc : Circle := ⟨z, mem_sphere_zero_iff_norm.mpr heq.symm⟩
    have hzc : ‖(Polynomial.circleStar (n + 1) P).eval z‖ = ‖P.eval z‖ := by
      rw [Polynomial.eval_circleStar_circle (n + 1) hP.degree_le zc, norm_mul, norm_pow,
        Circle.norm_coe, one_pow, one_mul, Complex.norm_conj]
    exact norm_ne_zero_iff.mp (hzc ▸ norm_ne_zero_iff.mpr (hP.eval_ne_zero_closedBall heq.ge))

/-! ### Auxiliary Polynomials `A`, `B`, and Para-Orthogonal Polynomials `T_θ` (`§3.1.1`) -/

/-- Self-reciprocal auxiliary polynomial `A(z) = (P(z) + P^*(z)) / 2` from Section 3.1.1. -/
@[expose] noncomputable def rkhsPolyA (n : ℕ) (P : ℂ[X]) : ℂ[X] :=
  C (1 / 2 : ℂ) * (P + Polynomial.circleStar (n + 1) P)

/-- Self-reciprocal auxiliary polynomial `B(z) = (i / 2) (P(z) - P^*(z))` from Section 3.1.1. -/
@[expose] noncomputable def rkhsPolyB (n : ℕ) (P : ℂ[X]) : ℂ[X] :=
  C (Complex.I / 2) * (P - Polynomial.circleStar (n + 1) P)

/-- Para-orthogonal polynomial `T_θ(z) = e^{iθ} P(z) - e^{-iθ} P^*(z)` from Section 3.1.1–3.1.2. -/
@[expose] noncomputable def rkhsParaOrthog (n : ℕ) (P : ℂ[X]) (θ : ℝ) : ℂ[X] :=
  C (Complex.exp (Complex.I * θ)) * P -
    C (Complex.exp (-Complex.I * θ)) * Polynomial.circleStar (n + 1) P

theorem rkhsPolyA_def (n : ℕ) (P : ℂ[X]) :
    rkhsPolyA n P = C (1 / 2 : ℂ) * (P + Polynomial.circleStar (n + 1) P) :=
  rfl

theorem rkhsPolyB_def (n : ℕ) (P : ℂ[X]) :
    rkhsPolyB n P = C (Complex.I / 2) * (P - Polynomial.circleStar (n + 1) P) :=
  rfl

theorem rkhsParaOrthog_def (n : ℕ) (P : ℂ[X]) (θ : ℝ) :
    rkhsParaOrthog n P θ =
      C (Complex.exp (Complex.I * θ)) * P -
        C (Complex.exp (-Complex.I * θ)) * Polynomial.circleStar (n + 1) P :=
  rfl

@[simp, grind =]
theorem rkhsPolyA_eval (n : ℕ) (P : ℂ[X]) (z : ℂ) :
    (rkhsPolyA n P).eval z =
      (1 / 2 : ℂ) * (P.eval z + (Polynomial.circleStar (n + 1) P).eval z) := by
  simp [rkhsPolyA_def]

@[simp, grind =]
theorem rkhsPolyB_eval (n : ℕ) (P : ℂ[X]) (z : ℂ) :
    (rkhsPolyB n P).eval z =
      (Complex.I / 2) * (P.eval z - (Polynomial.circleStar (n + 1) P).eval z) := by
  simp [rkhsPolyB_def]

@[simp, grind =]
theorem rkhsParaOrthog_eval (n : ℕ) (P : ℂ[X]) (θ : ℝ) (z : ℂ) :
    (rkhsParaOrthog n P θ).eval z =
      Complex.exp (Complex.I * θ) * P.eval z -
        Complex.exp (-Complex.I * θ) * (Polynomial.circleStar (n + 1) P).eval z := by
  simp [rkhsParaOrthog_def]

/-- Reconstruction identity `P = A - i B` from Section 3.1.1. -/
theorem rkhsPolyA_sub_I_mul_rkhsPolyB (n : ℕ) (P : ℂ[X]) :
    rkhsPolyA n P - C Complex.I * rkhsPolyB n P = P := by
  rw [rkhsPolyA_def, rkhsPolyB_def, ← mul_assoc, ← C_mul]
  have hI : Complex.I * (Complex.I / 2) = -(1 / 2 : ℂ) := by
    calc
      Complex.I * (Complex.I / 2) = (Complex.I * Complex.I) / 2 := by ring
      _ = -(1 / 2 : ℂ) := by rw [Complex.I_mul_I]; ring
  rw [hI, map_neg, neg_mul, sub_neg_eq_add, ← mul_add]
  have hsum : P + Polynomial.circleStar (n + 1) P +
      (P - Polynomial.circleStar (n + 1) P) = C (2 : ℂ) * P := by
    rw [map_ofNat]
    ring
  rw [hsum, ← mul_assoc, ← C_mul]
  norm_num

/-- `A^* = A` for `P` of degree at most `n + 1`. -/
theorem circleStar_rkhsPolyA {n : ℕ} {P : ℂ[X]} (hdeg : P.degree ≤ ((n + 1 : ℕ) : WithBot ℕ)) :
    Polynomial.circleStar (n + 1) (rkhsPolyA n P) = rkhsPolyA n P := by
  have hhalf : starRingEnd ℂ (1 / 2 : ℂ) = 1 / 2 := by
    rw [map_div₀, map_one, Complex.conj_ofNat]
  rw [rkhsPolyA_def, Polynomial.circleStar_C_mul, Polynomial.circleStar_add,
    Polynomial.circleStar_circleStar hdeg, add_comm, hhalf]

/-- `B^* = B` for `P` of degree at most `n + 1`. -/
theorem circleStar_rkhsPolyB {n : ℕ} {P : ℂ[X]} (hdeg : P.degree ≤ ((n + 1 : ℕ) : WithBot ℕ)) :
    Polynomial.circleStar (n + 1) (rkhsPolyB n P) = rkhsPolyB n P := by
  have hconj : starRingEnd ℂ (Complex.I / 2) = -(Complex.I / 2) := by
    rw [map_div₀, Complex.conj_I, Complex.conj_ofNat, neg_div]
  rw [rkhsPolyB_def, Polynomial.circleStar_C_mul, Polynomial.circleStar_sub,
    Polynomial.circleStar_circleStar hdeg, hconj, map_neg, neg_mul, ← mul_neg, neg_sub]

/-- Reproducing kernel representation `\eqref{eq:reproducing-kernel-with-A-and-B}` in terms of
`A` and `B` away from `starRingEnd ℂ w * z = 1`. -/
theorem rkhsKernel_eq_div_rkhsPolyA_rkhsPolyB {n : ℕ} {P : ℂ[X]}
    (hdeg : P.degree ≤ ((n + 1 : ℕ) : WithBot ℕ)) {w z : ℂ} (hzw : starRingEnd ℂ w * z ≠ 1) :
    rkhsKernel n P w z =
      (2 / Complex.I) *
        ((rkhsPolyB n P).eval z * starRingEnd ℂ ((rkhsPolyA n P).eval w) -
          (rkhsPolyA n P).eval z * starRingEnd ℂ ((rkhsPolyB n P).eval w)) /
        (1 - starRingEnd ℂ w * z) := by
  rw [rkhsKernel_eq_div hdeg hzw]
  congr 1
  simp only [rkhsPolyA_eval, rkhsPolyB_eval, map_mul, map_add, map_sub]
  have hc1 : starRingEnd ℂ (1 / 2 : ℂ) = 1 / 2 := by
    rw [map_div₀, map_one, Complex.conj_ofNat]
  have hc2 : starRingEnd ℂ (Complex.I / 2) = -(Complex.I / 2) := by
    rw [map_div₀, Complex.conj_I, Complex.conj_ofNat, neg_div]
  rw [hc1, hc2]
  have hnum : (2 / Complex.I) *
      ((Complex.I / 2 * (P.eval z - (Polynomial.circleStar (n + 1) P).eval z)) *
          (1 / 2 * (starRingEnd ℂ (P.eval w) +
            starRingEnd ℂ ((Polynomial.circleStar (n + 1) P).eval w))) -
        (1 / 2 * (P.eval z + (Polynomial.circleStar (n + 1) P).eval z)) *
          (-(Complex.I / 2) * (starRingEnd ℂ (P.eval w) -
            starRingEnd ℂ ((Polynomial.circleStar (n + 1) P).eval w)))) =
      P.eval z * starRingEnd ℂ (P.eval w) -
        (Polynomial.circleStar (n + 1) P).eval z *
          starRingEnd ℂ ((Polynomial.circleStar (n + 1) P).eval w) := by
    field_simp [Complex.I_ne_zero]
    ring
  exact hnum.symm

/-- `rkhsParaOrthog n P θ` has degree at most `n + 1` whenever `P.degree ≤ n + 1`. -/
theorem degree_rkhsParaOrthog_le {n : ℕ} {P : ℂ[X]}
    (hdeg : P.degree ≤ ((n + 1 : ℕ) : WithBot ℕ)) (θ : ℝ) :
    (rkhsParaOrthog n P θ).degree ≤ ((n + 1 : ℕ) : WithBot ℕ) := by
  rw [rkhsParaOrthog_def]
  refine (Polynomial.degree_sub_le _ _).trans (max_le ?_ ?_)
  · exact (Polynomial.degree_mul_le _ _).trans (by
      simpa using add_le_add (Polynomial.degree_C_le (a := Complex.exp (Complex.I * θ))) hdeg)
  · exact (Polynomial.degree_mul_le _ _).trans (by
      simpa using add_le_add (Polynomial.degree_C_le (a := Complex.exp (-Complex.I * θ)))
        (Polynomial.degree_circleStar_le (n + 1) P))

/-- Under `IsHermiteBiehlerPoly n P`, `rkhsParaOrthog n P θ` has exact `natDegree = n + 1`. -/
theorem IsHermiteBiehlerPoly.natDegree_rkhsParaOrthog {n : ℕ} {P : ℂ[X]}
    (hP : IsHermiteBiehlerPoly n P) (θ : ℝ) :
    (rkhsParaOrthog n P θ).natDegree = n + 1 := by
  have hle : (rkhsParaOrthog n P θ).natDegree ≤ n + 1 :=
    Polynomial.natDegree_le_of_degree_le (degree_rkhsParaOrthog_le hP.degree_le θ)
  have hcoeff_ne : (rkhsParaOrthog n P θ).coeff (n + 1) ≠ 0 := by
    rw [rkhsParaOrthog_def, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
      Polynomial.coeff_circleStar_self]
    have hlt0 : ‖(Polynomial.circleStar (n + 1) P).eval 0‖ < ‖P.eval 0‖ :=
      hP.hermiteBiehler (by simp)
    rw [Polynomial.eval_circleStar_zero, Complex.norm_conj, ← Polynomial.coeff_zero_eq_eval_zero]
      at hlt0
    intro heq
    have hsub := sub_eq_zero.mp heq
    have hnorm := congrArg norm hsub
    rw [norm_mul, norm_mul, Complex.norm_conj] at hnorm
    have he1 : ‖Complex.exp (Complex.I * θ)‖ = 1 := by simp
    have he2 : ‖Complex.exp (-Complex.I * θ)‖ = 1 := by
      rw [show -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    rw [he1, he2, one_mul, one_mul] at hnorm
    linarith
  exact le_antisymm hle (Polynomial.le_natDegree_of_ne_zero hcoeff_ne)

theorem IsHermiteBiehlerPoly.rkhsParaOrthog_ne_zero {n : ℕ} {P : ℂ[X]}
    (hP : IsHermiteBiehlerPoly n P) (θ : ℝ) :
    rkhsParaOrthog n P θ ≠ 0 := by
  intro h0
  have hnd := hP.natDegree_rkhsParaOrthog θ
  rw [h0, Polynomial.natDegree_zero] at hnd
  omega

/-- Every root `ξ` of `rkhsParaOrthog n P θ` lies on the unit circle `‖ξ‖ = 1`
(Lemma `\ref{lem:interlacing-property-of-zeros}` part (i)). -/
theorem IsHermiteBiehlerPoly.norm_eq_one_of_eval_rkhsParaOrthog_eq_zero {n : ℕ} {P : ℂ[X]}
    (hP : IsHermiteBiehlerPoly n P) {θ : ℝ} {ξ : ℂ}
    (hξ : (rkhsParaOrthog n P θ).eval ξ = 0) :
    ‖ξ‖ = 1 := by
  rw [rkhsParaOrthog_eval, sub_eq_zero] at hξ
  have hnorm := congrArg norm hξ
  rw [norm_mul, norm_mul] at hnorm
  have he1 : ‖Complex.exp (Complex.I * θ)‖ = 1 := by simp
  have he2 : ‖Complex.exp (-Complex.I * θ)‖ = 1 := by
    rw [show -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  rw [he1, he2, one_mul, one_mul] at hnorm
  rcases lt_trichotomy ‖ξ‖ 1 with hlt | heq | hgt
  · exact absurd hnorm (hP.hermiteBiehler hlt).ne'
  · exact heq
  · exact absurd hnorm (hP.norm_gt_on_ext hgt).ne

/-- Distinct roots `ξ₁ ≠ ξ₂` of `rkhsParaOrthog n P θ` satisfy `rkhsKernel n P ξ₁ ξ₂ = 0`. -/
theorem IsHermiteBiehlerPoly.rkhsKernel_eq_zero_of_roots_rkhsParaOrthog {n : ℕ} {P : ℂ[X]}
    (hP : IsHermiteBiehlerPoly n P) {θ : ℝ} {ξ₁ ξ₂ : ℂ}
    (hξ₁ : (rkhsParaOrthog n P θ).eval ξ₁ = 0)
    (hξ₂ : (rkhsParaOrthog n P θ).eval ξ₂ = 0)
    (hne : ξ₁ ≠ ξ₂) :
    rkhsKernel n P ξ₁ ξ₂ = 0 := by
  have hnorm₁ : ‖ξ₁‖ = 1 := hP.norm_eq_one_of_eval_rkhsParaOrthog_eq_zero hξ₁
  have hξ₁_ne : ξ₁ ≠ 0 := norm_ne_zero_iff.mp (by rw [hnorm₁]; exact one_ne_zero)
  have hconj₁ : starRingEnd ℂ ξ₁ = ξ₁⁻¹ := by
    rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hnorm₁]; simp
  have hzw : starRingEnd ℂ ξ₁ * ξ₂ ≠ 1 := by
    intro h
    rw [hconj₁] at h
    have hm := congrArg (fun u : ℂ ↦ ξ₁ * u) h
    rw [← mul_assoc, mul_inv_cancel₀ hξ₁_ne, one_mul, mul_one] at hm
    exact hne hm.symm
  have hstar_rel : ∀ ξ : ℂ, (rkhsParaOrthog n P θ).eval ξ = 0 →
      (Polynomial.circleStar (n + 1) P).eval ξ = Complex.exp (2 * Complex.I * θ) * P.eval ξ := by
    intro ξ hξ
    rw [rkhsParaOrthog_eval, sub_eq_zero] at hξ
    have hm := congrArg (fun u : ℂ ↦ Complex.exp (Complex.I * θ) * u) hξ
    have hexp1 : Complex.exp (Complex.I * θ) * Complex.exp (Complex.I * θ) =
        Complex.exp (2 * Complex.I * θ) := by
      rw [← Complex.exp_add]; congr 1; ring
    have hexp2 : Complex.exp (Complex.I * θ) * Complex.exp (-Complex.I * θ) = 1 := by
      rw [← Complex.exp_add, show Complex.I * (θ : ℂ) + -Complex.I * θ = 0 by ring,
        Complex.exp_zero]
    calc
      (Polynomial.circleStar (n + 1) P).eval ξ
          = (Complex.exp (Complex.I * θ) * Complex.exp (-Complex.I * θ)) *
              (Polynomial.circleStar (n + 1) P).eval ξ := by rw [hexp2, one_mul]
      _ = Complex.exp (Complex.I * θ) *
            (Complex.exp (-Complex.I * θ) * (Polynomial.circleStar (n + 1) P).eval ξ) := by ring
      _ = Complex.exp (Complex.I * θ) * (Complex.exp (Complex.I * θ) * P.eval ξ) := hm.symm
      _ = Complex.exp (2 * Complex.I * θ) * P.eval ξ := by rw [← mul_assoc, hexp1]
  rw [rkhsKernel_eq_div hP.degree_le hzw, hstar_rel ξ₁ hξ₁, hstar_rel ξ₂ hξ₂, map_mul]
  have hexp_norm :
      Complex.exp (2 * Complex.I * θ) * starRingEnd ℂ (Complex.exp (2 * Complex.I * θ)) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hn : ‖Complex.exp (2 * Complex.I * θ)‖ = 1 := by
      rw [show 2 * Complex.I * (θ : ℂ) = ((2 * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    rw [hn]; norm_num
  have hnum : P.eval ξ₂ * starRingEnd ℂ (P.eval ξ₁) -
      Complex.exp (2 * Complex.I * θ) * P.eval ξ₂ *
        (starRingEnd ℂ (Complex.exp (2 * Complex.I * θ)) * starRingEnd ℂ (P.eval ξ₁)) = 0 := by
    calc
      _ = P.eval ξ₂ * starRingEnd ℂ (P.eval ξ₁) *
            (1 - Complex.exp (2 * Complex.I * θ) *
              starRingEnd ℂ (Complex.exp (2 * Complex.I * θ))) := by ring
      _ = 0 := by rw [hexp_norm, sub_self, mul_zero]
  rw [hnum, zero_div]

/-! ### Reproducing Property and Positivity under `IsHermiteBiehlerPoly` -/

private lemma eval_map_conj' (p : ℂ[X]) (u : ℂ) :
    (p.map (starRingEnd ℂ)).eval u = starRingEnd ℂ (p.eval (starRingEnd ℂ u)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial k a => simp

private lemma isHermiteBiehlerPoly_rkhsInner_rkhsKernelPoly_of_ball {n : ℕ} {P Q : ℂ[X]}
    (hP : IsHermiteBiehlerPoly n P) (hQ : Q.natDegree ≤ n) {w : ℂ} (hw : ‖w‖ < 1) :
    rkhsInner P Q (rkhsKernelPoly n P w) = Q.eval w := by
  have hQ_deg : Q.degree ≤ (n : WithBot ℕ) := Polynomial.natDegree_le_iff_degree_le.mp hQ
  have hP_deg := hP.degree_le
  let f₁ : ℂ → ℂ := fun z ↦ Q.eval z * P.eval w / P.eval z
  let f₂ : ℂ → ℂ := fun z ↦
    (z / (z - w)) *
      (Q.eval z * (Polynomial.circleStar (n + 1) P).eval w /
        (Polynomial.circleStar (n + 1) P).eval z)
  have hsphere : Set.EqOn
      (fun z : ℂ ↦ Q.eval z * starRingEnd ℂ (rkhsKernel n P w z) / ((‖P.eval z‖ ^ 2 : ℝ) : ℂ))
      (fun z : ℂ ↦ ((z - 0) / (z - w)) • f₁ z - f₂ z) (Metric.sphere (0 : ℂ) |(1 : ℝ)|) := by
    intro z hz
    rw [abs_one, mem_sphere_zero_iff_norm] at hz
    have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero)
    have hzw_ne : z - w ≠ 0 := sub_ne_zero.mpr fun h ↦ by linarith [h ▸ hz]
    have hconj_z : starRingEnd ℂ z = z⁻¹ := by
      rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hz]; simp
    have hzw1 : starRingEnd ℂ z * w ≠ 1 := by
      intro h
      have hnorm := congrArg norm h
      rw [norm_mul, Complex.norm_conj, hz, one_mul, norm_one] at hnorm
      linarith
    have hnorm_sq : ((‖P.eval z‖ ^ 2 : ℝ) : ℂ) = P.eval z * starRingEnd ℂ (P.eval z) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    let zc : Circle := ⟨z, mem_sphere_zero_iff_norm.mpr hz⟩
    have hstar_z : (Polynomial.circleStar (n + 1) P).eval z =
        z ^ (n + 1) * starRingEnd ℂ (P.eval z) :=
      Polynomial.eval_circleStar_circle (n + 1) hP_deg zc
    have hP_ne : P.eval z ≠ 0 := hP.eval_circle_ne_zero zc
    have hstar_conj : starRingEnd ℂ ((Polynomial.circleStar (n + 1) P).eval z) =
        (z⁻¹) ^ (n + 1) * P.eval z := by
      rw [hstar_z, map_mul, map_pow, hconj_z, RingHomCompTriple.comp_apply, RingHom.id_apply]
    dsimp only
    rw [rkhsKernel_conj_symm, rkhsKernel_eq_div hP_deg hzw1, hnorm_sq, hstar_conj, sub_zero,
      smul_eq_mul]
    have hden : 1 - starRingEnd ℂ z * w = (z - w) / z := by
      rw [hconj_z]; field_simp [hz_ne]
    rw [hden]
    have hstar_ratio : (z⁻¹) ^ (n + 1) * P.eval z / (P.eval z * starRingEnd ℂ (P.eval z)) =
        1 / (Polynomial.circleStar (n + 1) P).eval z := by
      rw [hstar_z]
      field_simp [hz_ne, hP_ne]
      rw [one_div, ← mul_pow, inv_mul_cancel₀ hz_ne, one_pow]
    calc
      Q.eval z *
          ((P.eval w * starRingEnd ℂ (P.eval z) -
              (Polynomial.circleStar (n + 1) P).eval w * ((z⁻¹) ^ (n + 1) * P.eval z)) /
            ((z - w) / z)) /
          (P.eval z * starRingEnd ℂ (P.eval z))
          = (z / (z - w)) * (Q.eval z * P.eval w * starRingEnd ℂ (P.eval z) /
              (P.eval z * starRingEnd ℂ (P.eval z))) -
            (z / (z - w)) * (Q.eval z * (Polynomial.circleStar (n + 1) P).eval w *
              ((z⁻¹) ^ (n + 1) * P.eval z / (P.eval z * starRingEnd ℂ (P.eval z)))) := by
            field_simp [hz_ne, hzw_ne, hP_ne]
      _ = (z / (z - w)) * (Q.eval z * P.eval w / P.eval z) -
            (z / (z - w)) * (Q.eval z * (Polynomial.circleStar (n + 1) P).eval w /
              (Polynomial.circleStar (n + 1) P).eval z) := by
            rw [hstar_ratio]
            have h1 : Q.eval z * P.eval w * starRingEnd ℂ (P.eval z) /
                (P.eval z * starRingEnd ℂ (P.eval z)) = Q.eval z * P.eval w / P.eval z := by
              have hc : starRingEnd ℂ (P.eval z) ≠ 0 :=
                (map_ne_zero_iff _ (RingHom.injective _)).mpr hP_ne
              field_simp [hP_ne, hc]
            rw [h1]; ring
  have hci1 : CircleIntegrable (fun z : ℂ ↦ ((z - 0) / (z - w)) • f₁ z) 0 1 := by
    have hcont : Continuous (fun θ : ℝ ↦ ((circleMap 0 1 θ - 0) / (circleMap 0 1 θ - w)) •
        f₁ (circleMap 0 1 θ)) := by
      refine Continuous.smul (Continuous.div ((continuous_circleMap 0 1).sub continuous_const)
        ((continuous_circleMap 0 1).sub continuous_const) fun θ ↦ sub_ne_zero.mpr fun h ↦ by
          have hn := norm_circleMap_zero 1 θ
          rw [h, abs_one] at hn; linarith) ?_
      refine ((Q.continuous.comp (continuous_circleMap 0 1)).mul continuous_const).div
        (P.continuous.comp (continuous_circleMap 0 1)) fun θ ↦ ?_
      exact hP.eval_ne_zero_closedBall (by simp [norm_circleMap_zero])
    exact hcont.intervalIntegrable 0 (2 * Real.pi)
  have hci2 : CircleIntegrable f₂ 0 1 := by
    have hcont : Continuous (fun θ : ℝ ↦ f₂ (circleMap 0 1 θ)) := by
      refine (Continuous.div (continuous_circleMap 0 1)
        ((continuous_circleMap 0 1).sub continuous_const) fun θ ↦ sub_ne_zero.mpr fun h ↦ by
          have hn := norm_circleMap_zero 1 θ
          rw [h, abs_one] at hn; linarith).mul ?_
      refine ((Q.continuous.comp (continuous_circleMap 0 1)).mul continuous_const).div
        ((Polynomial.circleStar (n + 1) P).continuous.comp (continuous_circleMap 0 1))
        fun θ ↦ hP.circleStar_eval_ne_zero_of_one_le_norm (by simp [norm_circleMap_zero])
    exact hcont.intervalIntegrable 0 (2 * Real.pi)
  rw [rkhsInner_eq_circleAverage]
  have hcongr : Real.circleAverage (fun z : ℂ ↦
      Q.eval z * starRingEnd ℂ ((rkhsKernelPoly n P w).eval z) / ((‖P.eval z‖ ^ 2 : ℝ) : ℂ)) 0 1 =
      Real.circleAverage (fun z : ℂ ↦ ((z - 0) / (z - w)) • f₁ z - f₂ z) 0 1 :=
    Real.circleAverage_congr_sphere (by simpa [rkhsKernelPoly_eval] using hsphere)
  rw [hcongr, Real.circleAverage_fun_sub hci1 hci2]
  have havg1 : Real.circleAverage (fun z : ℂ ↦ ((z - 0) / (z - w)) • f₁ z) 0 1 = f₁ w := by
    have hdiff1 : DiffContOnCl ℂ f₁ (Metric.ball (0 : ℂ) |(1 : ℝ)|) := by
      have hdiff_on : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, DifferentiableAt ℂ f₁ z := fun z hz ↦
        ((Q.differentiableAt.mul (differentiableAt_const _)).div P.differentiableAt
          (hP.eval_ne_zero_closedBall (by simpa using hz)))
      refine ⟨fun z hz ↦
          (hdiff_on z (Metric.ball_subset_closedBall (by simpa using hz))).differentiableWithinAt,
        fun z hz ↦ ?_⟩
      have hcl : z ∈ Metric.closedBall (0 : ℂ) 1 := by
        simpa [closure_ball (0 : ℂ) one_ne_zero] using hz
      exact (hdiff_on z hcl).continuousAt.continuousWithinAt
    exact hdiff1.circleAverage_smul_div (by simpa using hw)
  have hf1_w : f₁ w = Q.eval w := by
    dsimp [f₁]
    exact mul_div_cancel_right₀ _ (hP.eval_ne_zero_of_norm_lt_one hw)
  have havg2 : Real.circleAverage f₂ 0 1 = 0 := by
    rw [← Real.circleAverage_zero_one_congr_inv]
    let Qrev : ℂ[X] := (Polynomial.circleStar n Q).map (starRingEnd ℂ)
    let Pconj : ℂ[X] := P.map (starRingEnd ℂ)
    let h₂ : ℂ → ℂ := fun u ↦
      u * Qrev.eval u * (Polynomial.circleStar (n + 1) P).eval w / ((1 - w * u) * Pconj.eval u)
    have hsphere2 : Set.EqOn (fun u : ℂ ↦ f₂ u⁻¹) h₂ (Metric.sphere (0 : ℂ) |(1 : ℝ)|) := by
      intro u hu
      rw [abs_one, mem_sphere_zero_iff_norm] at hu
      have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
      have h1wu : 1 - w * u ≠ 0 := sub_ne_zero.mpr fun heq ↦ by
        have hnw := congrArg norm heq
        rw [norm_one, norm_mul, hu, mul_one] at hnw
        linarith
      have hPconj_ne : Pconj.eval u ≠ 0 := by
        rw [show Pconj = P.map (starRingEnd ℂ) from rfl, eval_map_conj']
        exact (map_ne_zero_iff _ (RingHom.injective _)).mpr
          (hP.eval_ne_zero_closedBall (by rw [Complex.norm_conj, hu]))
      have hQ_inv : Q.eval u⁻¹ = (u⁻¹) ^ n * Qrev.eval u := by
        have hstarQ : (Polynomial.circleStar n Q).eval (starRingEnd ℂ u) =
            (starRingEnd ℂ u) ^ n * starRingEnd ℂ (Q.eval u⁻¹) := by
          rw [Polynomial.eval_circleStar_eq_pow_mul_conj_eval n hQ_deg
            ((map_ne_zero_iff _ (RingHom.injective _)).mpr hu_ne)]
          simp
        have hconjQ : Qrev.eval u =
            starRingEnd ℂ ((Polynomial.circleStar n Q).eval (starRingEnd ℂ u)) := by
          rw [show Qrev = (Polynomial.circleStar n Q).map (starRingEnd ℂ) from rfl, eval_map_conj']
        have hu_pow : u ^ n * (u⁻¹) ^ n = 1 := by
          rw [← mul_pow, mul_inv_cancel₀ hu_ne, one_pow]
        rw [hconjQ, hstarQ, map_mul, map_pow, RingHomCompTriple.comp_apply, RingHom.id_apply,
          RingHomCompTriple.comp_apply, RingHom.id_apply, ← mul_assoc,
          mul_comm ((u⁻¹) ^ n) (u ^ n), hu_pow, one_mul]
      have hPstar_inv : (Polynomial.circleStar (n + 1) P).eval u⁻¹ =
          (u⁻¹) ^ (n + 1) * Pconj.eval u := by
        rw [Polynomial.eval_circleStar_eq_pow_mul_conj_eval (n + 1) hP_deg (inv_ne_zero hu_ne),
          show Pconj = P.map (starRingEnd ℂ) from rfl, eval_map_conj']
        simp
      dsimp only [f₂, h₂]
      rw [hQ_inv, hPstar_inv]
      have hfrac : u⁻¹ / (u⁻¹ - w) = 1 / (1 - w * u) := by
        field_simp [hu_ne, h1wu]
      rw [hfrac, pow_succ (u⁻¹) n]
      field_simp [hu_ne, h1wu, hPconj_ne]
    have hdiff2 : DiffContOnCl ℂ h₂ (Metric.ball (0 : ℂ) |(1 : ℝ)|) := by
      have hdiff_on : ∀ u ∈ Metric.closedBall (0 : ℂ) 1, DifferentiableAt ℂ h₂ u := fun u hu ↦ by
        rw [Metric.mem_closedBall, dist_zero_right] at hu
        have h1wu : 1 - w * u ≠ 0 := sub_ne_zero.mpr fun heq ↦ by
          have hnw := congrArg norm heq
          rw [norm_one, norm_mul] at hnw
          have : ‖w‖ * ‖u‖ ≤ ‖w‖ * 1 := mul_le_mul_of_nonneg_left hu (norm_nonneg w)
          linarith
        have hPconj_ne : Pconj.eval u ≠ 0 := by
          rw [show Pconj = P.map (starRingEnd ℂ) from rfl, eval_map_conj']
          exact (map_ne_zero_iff _ (RingHom.injective _)).mpr
            (hP.eval_ne_zero_closedBall (by rwa [Complex.norm_conj]))
        refine ((differentiableAt_id.mul Qrev.differentiableAt).mul
          (differentiableAt_const _)).div ?_ (mul_ne_zero h1wu hPconj_ne)
        exact ((differentiableAt_const _).sub
          ((differentiableAt_const _).mul differentiableAt_id)).mul Pconj.differentiableAt
      refine ⟨fun u hu ↦
          (hdiff_on u (Metric.ball_subset_closedBall (by simpa using hu))).differentiableWithinAt,
        fun u hu ↦ ?_⟩
      have hcl : u ∈ Metric.closedBall (0 : ℂ) 1 := by
        simpa [closure_ball (0 : ℂ) one_ne_zero] using hu
      exact (hdiff_on u hcl).continuousAt.continuousWithinAt
    rw [Real.circleAverage_congr_sphere hsphere2, hdiff2.circleAverage]
    simp [h₂]
  rw [havg1, hf1_w, havg2, sub_zero]

/-- Reproducing property `(3.3)` of `rkhsKernelPoly` under `IsHermiteBiehlerPoly n P`. -/
theorem IsHermiteBiehlerPoly.rkhsInner_rkhsKernelPoly {n : ℕ} {P Q : ℂ[X]}
    (hP : IsHermiteBiehlerPoly n P) (hQ : Q.natDegree ≤ n) (w : ℂ) :
    rkhsInner P Q (rkhsKernelPoly n P w) = Q.eval w := by
  let G : ℂ[X] :=
    ∑ i ∈ Finset.range (n + 2), ∑ j ∈ Finset.range (n + 2),
      C (P.coeff i * starRingEnd ℂ (P.coeff j)) *
        if i + j ≤ n + 1 then
          ∑ k ∈ Finset.range (n + 1 - i - j),
            C (rkhsInner P (X ^ (i + k)) Q) * X ^ (j + k)
        else
          -(∑ k ∈ Finset.range (i + j - (n + 1)),
            C (rkhsInner P (X ^ (n + 1 - j + k)) Q) * X ^ (n + 1 - i + k))
  have hG_eval : ∀ u : ℂ, G.eval u = rkhsInner P (rkhsKernelPoly n P (starRingEnd ℂ u)) Q := by
    intro u
    rw [rkhsKernelPoly_def, rkhsInner_sum_left hP.eval_circle_ne_zero]
    simp_rw [rkhsInner_sum_left hP.eval_circle_ne_zero, rkhsInner_C_mul_left]
    simp only [G, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, map_mul]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hconj_u : starRingEnd ℂ (starRingEnd ℂ u) = u := by
      simp [RingHomCompTriple.comp_apply, RingHom.id_apply]
    split_ifs with hij
    · rw [rkhsInner_sum_left hP.eval_circle_ne_zero]
      simp_rw [rkhsInner_C_mul_left, hconj_u]
      simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    · rw [rkhsInner_neg_left, rkhsInner_sum_left hP.eval_circle_ne_zero]
      simp_rw [rkhsInner_C_mul_left, hconj_u]
      simp only [Polynomial.eval_neg, Polynomial.eval_finsetSum, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      congr 1; congr 1
      refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hpoly : G = Q.map (starRingEnd ℂ) := by
    refine Polynomial.eq_of_infinite_eval_eq _ _ ?_
    have hsub : Metric.ball (0 : ℂ) 1 ⊆
        {u : ℂ | G.eval u = (Q.map (starRingEnd ℂ)).eval u} := by
      intro u hu
      rw [Metric.mem_ball, dist_zero_right] at hu
      have hu' : ‖starRingEnd ℂ u‖ < 1 := by rwa [Complex.norm_conj]
      simp only [Set.mem_ofPred_eq, hG_eval, eval_map_conj']
      rw [← rkhsInner_conj_symm,
        isHermiteBiehlerPoly_rkhsInner_rkhsKernelPoly_of_ball hP hQ hu']
    have hinf : (Metric.ball (0 : ℂ) 1).Infinite := by
      have hinj : InjOn (fun r : ℝ ↦ (r : ℂ)) (Set.Ioo 0 1) := fun a _ b _ hab ↦
        Complex.ofReal_injective hab
      refine ((Set.Ioo_infinite zero_lt_one).image hinj).mono ?_
      rintro _ ⟨r, hr, rfl⟩
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hr.1]
      exact hr.2
    exact hinf.mono hsub
  have hw := congrArg (fun p : ℂ[X] ↦ starRingEnd ℂ (p.eval (starRingEnd ℂ w))) hpoly
  rw [hG_eval, eval_map_conj'] at hw
  simpa [rkhsInner_conj_symm, RingHomCompTriple.comp_apply, RingHom.id_apply] using hw

theorem IsHermiteBiehlerPoly.rkhsKernel_eq_inner {n : ℕ} {P : ℂ[X]}
    (hP : IsHermiteBiehlerPoly n P) (w z : ℂ) :
    rkhsKernel n P w z = rkhsInner P (rkhsKernelPoly n P w) (rkhsKernelPoly n P z) :=
  (hP.rkhsInner_rkhsKernelPoly (natDegree_rkhsKernelPoly_le n P w) z).symm

theorem IsHermiteBiehlerPoly.rkhsKernelPoly_ne_zero {n : ℕ} {P : ℂ[X]}
    (hP : IsHermiteBiehlerPoly n P) (w : ℂ) :
    rkhsKernelPoly n P w ≠ 0 := by
  intro h0
  have h1 := hP.rkhsInner_rkhsKernelPoly (by simp : (1 : ℂ[X]).natDegree ≤ n) w
  rw [h0, rkhsInner_zero_right, Polynomial.eval_one] at h1
  exact zero_ne_one h1

theorem IsHermiteBiehlerPoly.rkhsKernel_diag_im {n : ℕ} {P : ℂ[X]}
    (hP : IsHermiteBiehlerPoly n P) (w : ℂ) :
    (rkhsKernel n P w w).im = 0 := by
  rw [hP.rkhsKernel_eq_inner w w]
  exact rkhsInner_self_im hP.eval_circle_ne_zero (rkhsKernelPoly n P w)

theorem IsHermiteBiehlerPoly.rkhsKernel_diag_pos {n : ℕ} {P : ℂ[X]}
    (hP : IsHermiteBiehlerPoly n P) (w : ℂ) :
    0 < (rkhsKernel n P w w).re := by
  rw [hP.rkhsKernel_eq_inner w w]
  exact rkhsInner_self_re_pos hP.eval_circle_ne_zero (hP.rkhsKernelPoly_ne_zero w)

theorem IsHermiteBiehlerPoly.rkhsKernel_diag_eq_ofReal {n : ℕ} {P : ℂ[X]}
    (hP : IsHermiteBiehlerPoly n P) (w : ℂ) :
    rkhsKernel n P w w = ((rkhsKernel n P w w).re : ℂ) :=
  Complex.ext rfl (hP.rkhsKernel_diag_im w)

theorem IsHermiteBiehlerPoly.rkhsKernel_diag_ne_zero {n : ℕ} {P : ℂ[X]}
    (hP : IsHermiteBiehlerPoly n P) (w : ℂ) :
    rkhsKernel n P w w ≠ 0 := by
  intro h0
  have hpos := hP.rkhsKernel_diag_pos w
  rw [h0, Complex.zero_re] at hpos
  exact lt_irrefl 0 hpos

end Papers.arxiv_2606_02299
