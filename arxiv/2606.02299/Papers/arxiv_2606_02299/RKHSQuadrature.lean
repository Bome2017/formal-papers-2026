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

public import Papers.arxiv_2606_02299.RKHSPhase

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# RKHS Phase Function, Zero Interlacing, Norm Quadrature, and Laurent Quadrature

This module formalizes the smooth monotone phase function `φ(t)` (`§3.1.2`), the derivative
formula (`lem:derivative-of-the-phase`), the period increment `φ(t + 1) = φ(t) + π (n + 1)`, the
root characterization, simplicity, count `n + 1`, and interlacing of para-orthogonal zeros
(`lem:interlacing-property-of-zeros`), the `H_n(P)` orthogonal kernel expansion and norm
quadrature (`\eqref{eq:quadrature formula for the norm in RKHSoP}`), and the `(n + 1)`-point
quadrature formula for Laurent and trigonometric polynomials
(`lem:quadrature-formula-for-laurent-polynomials`, `§3.3.2`) of Tolibjon Ismoilov, *Sharp sign
uncertainty for trigonometric polynomials* (`arXiv:2606.02299v1`).

## Main declarations

* `Papers.«arxiv-2606.02299».rkhsPhaseIntegrand`,
  `Papers.«arxiv-2606.02299».rkhsPhaseInit`, `Papers.«arxiv-2606.02299».rkhsPhase`: smooth
  phase function `φ(t)` defined via the integral of `π K(e^{2πit}, e^{2πit}) / |P(e^{2πit})|²`.
* `Papers.«arxiv-2606.02299».hasDerivAt_rkhsPhase`,
  `Papers.«arxiv-2606.02299».strictMono_rkhsPhase`,
  `Papers.«arxiv-2606.02299».exp_two_mul_I_mul_rkhsPhase`,
  `Papers.«arxiv-2606.02299».rkhsPhase_add_one`: derivative positivity, strict monotonicity,
  exponential phase identity, and period increment.
* `Papers.«arxiv-2606.02299».eval_rkhsParaOrthog_exp_eq_zero_iff`,
  `Papers.«arxiv-2606.02299».card_roots_toFinset_rkhsParaOrthog`,
  `Papers.«arxiv-2606.02299».nodup_roots_rkhsParaOrthog`,
  `Papers.«arxiv-2606.02299».rkhsParaOrthog_zeros_interlace`: zero characterization, exact root
  count `n + 1`, simplicity, and interlacing (`lem:interlacing-property-of-zeros`).
* `Papers.«arxiv-2606.02299».rkhsInner_eq_sum_roots_rkhsParaOrthog`,
  `Papers.«arxiv-2606.02299».rkhsInner_self_re_eq_sum_roots_rkhsParaOrthog`: orthogonal kernel
  expansion and norm quadrature `\eqref{eq:quadrature formula for the norm in RKHSoP}`.
* `Papers.«arxiv-2606.02299».isHermiteBiehlerPoly_opucRKHSPoly`,
  `Papers.«arxiv-2606.02299».rkhsInner_opucRKHSPoly_eq_circlePolyInner`,
  `Papers.«arxiv-2606.02299».laurent_monomial_quadrature`,
  `Papers.«arxiv-2606.02299».trigPoly_quadrature_formula`: `(n + 1)`-point quadrature formula
  for Laurent and trigonometric polynomials (`lem:quadrature-formula-for-laurent-polynomials`).

## Source correspondence

* Section 3.1.1 (`arXiv:2606.02299v1`, lines 718–730): orthogonal kernel basis and norm
  quadrature `\eqref{eq:quadrature formula for the norm in RKHSoP}`.
* Section 3.1.2 (`arXiv:2606.02299v1`, lines 733–799): phase function `φ(t)`,
  Lemma `\ref{lem:derivative-of-the-phase}`, and Lemma `\ref{lem:interlacing-property-of-zeros}`.
* Section 3.3.2 (`arXiv:2606.02299v1`, lines 904–958):
  Lemma `\ref{lem:quadrature-formula-for-laurent-polynomials}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_02299

open Polynomial Finset MeasureTheory Set
open scoped ComplexConjugate

/-! ### Smooth Monotone Phase Function `φ(t)` (`§3.1.2`) -/

/-- Derivative integrand `π K_n(e^{2πit}, e^{2πit}) / ‖P(e^{2πit})‖²` of the phase function. -/
noncomputable def rkhsPhaseIntegrand (n : ℕ) (P : ℂ[X]) (t : ℝ) : ℝ :=
  Real.pi *
    (rkhsKernel n P (Complex.exp (2 * Real.pi * Complex.I * t))
      (Complex.exp (2 * Real.pi * Complex.I * t))).re /
    ‖P.eval (Complex.exp (2 * Real.pi * Complex.I * t))‖ ^ 2

/-- Initial value `-arg P(1)` of the phase function at `t = 0`. -/
noncomputable def rkhsPhaseInit (_n : ℕ) (P : ℂ[X]) : ℝ :=
  -Complex.arg (P.eval 1)

/-- Smooth monotone phase function `φ(t)` on `ℝ` associated to a Hermite–Biehler polynomial `P`. -/
noncomputable def rkhsPhase (n : ℕ) (P : ℂ[X]) (t : ℝ) : ℝ :=
  rkhsPhaseInit n P + ∫ u in (0 : ℝ)..t, rkhsPhaseIntegrand n P u

theorem rkhsPhaseIntegrand_def (n : ℕ) (P : ℂ[X]) (t : ℝ) :
    rkhsPhaseIntegrand n P t =
      Real.pi *
        (rkhsKernel n P (Complex.exp (2 * Real.pi * Complex.I * t))
          (Complex.exp (2 * Real.pi * Complex.I * t))).re /
        ‖P.eval (Complex.exp (2 * Real.pi * Complex.I * t))‖ ^ 2 := by
  unfold rkhsPhaseIntegrand; rfl

theorem rkhsPhase_def (n : ℕ) (P : ℂ[X]) (t : ℝ) :
    rkhsPhase n P t = rkhsPhaseInit n P + ∫ u in (0 : ℝ)..t, rkhsPhaseIntegrand n P u := by
  unfold rkhsPhase; rfl

@[simp]
theorem rkhsPhase_zero (n : ℕ) (P : ℂ[X]) : rkhsPhase n P 0 = rkhsPhaseInit n P := by
  simp [rkhsPhase_def]

private noncomputable def circleExp (t : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * t)

private lemma circleExp_norm (t : ℝ) : ‖circleExp t‖ = 1 := by
  dsimp only [circleExp]
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.norm_exp_ofReal_mul_I]

private lemma circleExp_ne_zero (t : ℝ) : circleExp t ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [circleExp_norm]; exact one_ne_zero)

private lemma circleExp_add_one (t : ℝ) : circleExp (t + 1) = circleExp t := by
  dsimp only [circleExp]
  rw [show 2 * (Real.pi : ℂ) * Complex.I * ((t + 1 : ℝ) : ℂ) =
      2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) + 2 * Real.pi * Complex.I by push_cast; ring,
    Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

private lemma hasDerivAt_circleExp (t : ℝ) :
    HasDerivAt circleExp (2 * Real.pi * Complex.I * circleExp t) t := by
  have h1 : HasDerivAt (fun u : ℝ ↦ 2 * (Real.pi : ℂ) * Complex.I * (u : ℂ))
      (2 * (Real.pi : ℂ) * Complex.I) t := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (2 * (Real.pi : ℂ) * Complex.I)
  exact h1.cexp.congr_deriv (by dsimp only [circleExp]; ring)

private lemma continuous_circleExp : Continuous circleExp :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_circleExp t).continuousAt

private lemma continuous_sum_range (m : ℕ) (f : ℕ → ℂ → ℂ) (hf : ∀ i < m, Continuous (f i)) :
    Continuous (fun w : ℂ ↦ ∑ i ∈ Finset.range m, f i w) := by
  induction m with
  | zero => simp [continuous_const]
  | succ m ih =>
    simp_rw [Finset.sum_range_succ]
    exact (ih fun i hi ↦ hf i (Nat.lt_succ_of_lt hi)).add (hf m (Nat.lt_succ_self m))

private lemma continuous_rkhsKernel_diag (n : ℕ) (P : ℂ[X]) :
    Continuous (fun w : ℂ ↦ rkhsKernel n P w w) := by
  have h : (fun w : ℂ ↦ rkhsKernel n P w w) =
      fun w : ℂ ↦ ∑ i ∈ Finset.range (n + 2), ∑ j ∈ Finset.range (n + 2),
        (P.coeff i * starRingEnd ℂ (P.coeff j)) *
          if i + j ≤ n + 1 then
            ∑ k ∈ Finset.range (n + 1 - i - j), (starRingEnd ℂ w) ^ (j + k) * w ^ (i + k)
          else
            -(∑ k ∈ Finset.range (i + j - (n + 1)),
              (starRingEnd ℂ w) ^ (n + 1 - i + k) * w ^ (n + 1 - j + k)) := by
    ext w
    simp only [rkhsKernel_def, rkhsKernelPoly_def, Polynomial.eval_finsetSum,
      Polynomial.eval_mul, Polynomial.eval_C]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1; split_ifs <;> simp [Polynomial.eval_finsetSum]
  rw [h]
  refine continuous_sum_range (n + 2) _ fun i _ ↦
    continuous_sum_range (n + 2) _ fun j _ ↦ continuous_const.mul ?_
  split_ifs
  · exact continuous_sum_range _ _ fun k _ ↦ (continuous_star.pow _).mul (continuous_id.pow _)
  · exact (continuous_sum_range _ _ fun k _ ↦
      (continuous_star.pow _).mul (continuous_id.pow _)).neg

theorem continuous_rkhsPhaseIntegrand {n : ℕ} {P : ℂ[X]} (hP : IsHermiteBiehlerPoly n P) :
    Continuous (rkhsPhaseIntegrand n P) := by
  have hnum : Continuous (fun t : ℝ ↦
      Real.pi * (rkhsKernel n P (circleExp t) (circleExp t)).re) :=
    continuous_const.mul (Complex.continuous_re.comp
      ((continuous_rkhsKernel_diag n P).comp continuous_circleExp))
  have hden : Continuous (fun t : ℝ ↦ ‖P.eval (circleExp t)‖ ^ 2) :=
    ((P.continuous.comp continuous_circleExp).norm).pow 2
  exact hnum.div hden fun t ↦
    pow_ne_zero 2 (norm_ne_zero_iff.mpr (hP.eval_ne_zero_closedBall (circleExp_norm t).le))

theorem rkhsPhaseIntegrand_pos {n : ℕ} {P : ℂ[X]} (hP : IsHermiteBiehlerPoly n P) (t : ℝ) :
    0 < rkhsPhaseIntegrand n P t :=
  div_pos (mul_pos Real.pi_pos (hP.rkhsKernel_diag_pos (circleExp t)))
    (sq_pos_of_pos (norm_pos_iff.mpr (hP.eval_ne_zero_closedBall (circleExp_norm t).le)))

/-- Derivative formula for the phase function (`lem:derivative-of-the-phase`). -/
theorem hasDerivAt_rkhsPhase {n : ℕ} {P : ℂ[X]} (hP : IsHermiteBiehlerPoly n P) (t : ℝ) :
    HasDerivAt (rkhsPhase n P) (rkhsPhaseIntegrand n P t) t := by
  have hcont := continuous_rkhsPhaseIntegrand hP
  have hint := intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 t)
    hcont.aestronglyMeasurable.stronglyMeasurableAtFilter hcont.continuousAt
  rw [show rkhsPhase n P = fun x ↦ rkhsPhaseInit n P + ∫ u in (0 : ℝ)..x, rkhsPhaseIntegrand n P u
    from funext (rkhsPhase_def n P)]
  exact hint.const_add (rkhsPhaseInit n P)

/-- Strict monotonicity of the phase function `φ(t)` on `ℝ`. -/
theorem strictMono_rkhsPhase {n : ℕ} {P : ℂ[X]} (hP : IsHermiteBiehlerPoly n P) :
    StrictMono (rkhsPhase n P) :=
  strictMono_of_deriv_pos fun t ↦ by
    rw [(hasDerivAt_rkhsPhase hP t).deriv]; exact rkhsPhaseIntegrand_pos hP t

theorem continuous_rkhsPhase {n : ℕ} {P : ℂ[X]} (hP : IsHermiteBiehlerPoly n P) :
    Continuous (rkhsPhase n P) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_rkhsPhase hP t).continuousAt

private lemma circleStar_circleExp_eq {n : ℕ} {P : ℂ[X]}
    (hdeg : P.degree ≤ ((n + 1 : ℕ) : WithBot ℕ)) (t : ℝ) :
    (Polynomial.circleStar (n + 1) P).eval (circleExp t) =
      (circleExp t) ^ (n + 1) * starRingEnd ℂ (P.eval (circleExp t)) :=
  Polynomial.eval_circleStar_circle (n + 1) hdeg
    ⟨circleExp t, mem_sphere_zero_iff_norm.mpr (circleExp_norm t)⟩

/-- Exponential phase identity `e^{2i φ(t)} P(e^{2πit}) = P^*(e^{2πit})`. -/
theorem exp_two_mul_I_mul_rkhsPhase {n : ℕ} {P : ℂ[X]} (hP : IsHermiteBiehlerPoly n P) (t : ℝ) :
    Complex.exp (2 * Complex.I * rkhsPhase n P t) *
        P.eval (Complex.exp (2 * Real.pi * Complex.I * t)) =
      (Polynomial.circleStar (n + 1) P).eval (Complex.exp (2 * Real.pi * Complex.I * t)) := by
  let G : ℝ → ℂ := fun u ↦
    Complex.exp (2 * Complex.I * rkhsPhase n P u) * P.eval (circleExp u) /
      (Polynomial.circleStar (n + 1) P).eval (circleExp u)
  have hG_deriv : ∀ u : ℝ, HasDerivAt G 0 u := by
    intro u
    let z := circleExp u
    have hP_ne : P.eval z ≠ 0 := hP.eval_ne_zero_closedBall (circleExp_norm u).le
    have hS_ne : (Polynomial.circleStar (n + 1) P).eval z ≠ 0 :=
      hP.circleStar_eval_ne_zero_of_one_le_norm (circleExp_norm u).ge
    have hExp : HasDerivAt (fun s : ℝ ↦ Complex.exp (2 * Complex.I * rkhsPhase n P s))
        (Complex.exp (2 * Complex.I * rkhsPhase n P u) *
          (2 * Complex.I * (rkhsPhaseIntegrand n P u : ℂ))) u := by
      simpa using ((hasDerivAt_rkhsPhase hP u).ofReal_comp.const_mul (2 * Complex.I)).cexp
    have hPz : HasDerivAt (fun s : ℝ ↦ P.eval (circleExp s))
        (P.derivative.eval (circleExp u) * (2 * Real.pi * Complex.I * circleExp u)) u :=
      (P.hasDerivAt (circleExp u)).comp u (hasDerivAt_circleExp u)
    have hConj : HasDerivAt (fun s : ℝ ↦ starRingEnd ℂ (P.eval (circleExp s)))
        (starRingEnd ℂ
          (P.derivative.eval (circleExp u) * (2 * Real.pi * Complex.I * circleExp u))) u :=
      Complex.conjCLE.hasFDerivAt.comp_hasDerivAt u hPz
    have hpow : HasDerivAt (fun s : ℝ ↦ circleExp s ^ (n + 1))
        (((n + 1 : ℕ) : ℂ) * circleExp u ^ n * (2 * Real.pi * Complex.I * circleExp u)) u := by
      convert (hasDerivAt_circleExp u).pow (n + 1) using 1
      simp
    have hSz : HasDerivAt (fun s : ℝ ↦ (Polynomial.circleStar (n + 1) P).eval (circleExp s))
        ((((n + 1 : ℕ) : ℂ) * z ^ n * (2 * Real.pi * Complex.I * z)) *
            starRingEnd ℂ (P.eval z) +
          z ^ (n + 1) *
            starRingEnd ℂ (P.derivative.eval z * (2 * Real.pi * Complex.I * z))) u := by
      convert hpow.mul hConj using 1
      ext s; exact circleStar_circleExp_eq hP.degree_le s
    have hquot := (hExp.mul hPz).div hSz hS_ne
    convert hquot using 1
    have hnsq_real : ((‖P.eval z‖ ^ 2 : ℝ) : ℂ) = P.eval z * starRingEnd ℂ (P.eval z) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hker : ((rkhsKernel n P z z).re : ℂ) =
        ((n + 1 : ℂ) * (P.eval z * starRingEnd ℂ (P.eval z)) -
          (z * P.derivative.eval z * starRingEnd ℂ (P.eval z) +
            starRingEnd ℂ (z * P.derivative.eval z) * P.eval z)) := by
      have hs := rkhsKernel_self_circle hP.degree_le (circleExp_norm u)
      rw [hP.rkhsKernel_diag_eq_ofReal z] at hs
      have hs' := Complex.ofReal_injective hs
      have h2r : (2 : ℂ) * ((z * P.derivative.eval z * starRingEnd ℂ (P.eval z)).re : ℂ) =
          z * P.derivative.eval z * starRingEnd ℂ (P.eval z) +
            starRingEnd ℂ (z * P.derivative.eval z) * P.eval z := by
        have hsum := Complex.add_conj (z * P.derivative.eval z * starRingEnd ℂ (P.eval z))
        simp only [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply] at hsum ⊢
        push_cast at hsum; rw [← hsum]
      have hnsq2 : ((‖P.eval (circleExp u)‖ : ℂ) ^ 2) =
          P.eval (circleExp u) * starRingEnd ℂ (P.eval (circleExp u)) := by
        simpa [z] using hnsq_real
      dsimp only [z] at h2r
      rw [hs']; push_cast; rw [hnsq2, h2r]
    have hphi_c : (rkhsPhaseIntegrand n P u : ℂ) =
        (Real.pi : ℂ) * ((rkhsKernel n P z z).re : ℂ) / ((‖P.eval z‖ ^ 2 : ℝ) : ℂ) := by
      rw [rkhsPhaseIntegrand_def]; push_cast; rfl
    have hcP_ne : starRingEnd ℂ (P.eval z) ≠ 0 :=
      (map_ne_zero_iff _ (RingHom.injective _)).mpr hP_ne
    have hS_eq : (Polynomial.circleStar (n + 1) P).eval z =
        z ^ (n + 1) * starRingEnd ℂ (P.eval z) := circleStar_circleExp_eq hP.degree_le u
    have hconj_z : starRingEnd ℂ z = z⁻¹ := by
      rw [Complex.inv_def, Complex.normSq_eq_norm_sq, circleExp_norm u]; simp
    simp only [Pi.mul_apply, z] at hP_ne hcP_ne hS_ne hker hnsq_real hphi_c hS_eq hconj_z ⊢
    rw [hphi_c, hker, hnsq_real, hS_eq, pow_succ]
    simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, Nat.cast_add, Nat.cast_one]
    rw [hconj_z]
    field_simp [hP_ne, hcP_ne, hS_ne, circleExp_ne_zero u]
    ring
  have hconst : G t = G 0 :=
    is_const_of_deriv_eq_zero (fun u ↦ (hG_deriv u).differentiableAt)
      (fun u ↦ (hG_deriv u).deriv) t 0
  have hG0 : G 0 = 1 := by
    have hce0 : circleExp 0 = 1 := by simp [circleExp]
    have hP1 : P.eval 1 ≠ 0 := hP.eval_ne_zero_closedBall (by simp)
    have hS1 : (Polynomial.circleStar (n + 1) P).eval 1 = starRingEnd ℂ (P.eval 1) := by
      simpa [hce0] using circleStar_circleExp_eq hP.degree_le 0
    have hcP1 : starRingEnd ℂ (P.eval 1) ≠ 0 :=
      (map_ne_zero_iff _ (RingHom.injective _)).mpr hP1
    have harg : P.eval 1 = ((‖P.eval 1‖ : ℝ) : ℂ) *
        Complex.exp ((Complex.arg (P.eval 1) : ℂ) * Complex.I) :=
      (Complex.norm_mul_exp_arg_mul_I (P.eval 1)).symm
    have hcarg : starRingEnd ℂ (P.eval 1) =
        ((‖P.eval 1‖ : ℝ) : ℂ) * Complex.exp (-(Complex.arg (P.eval 1) : ℂ) * Complex.I) := by
      have hc := congrArg (starRingEnd ℂ) harg
      rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
        Complex.conj_I] at hc
      convert hc using 2; ring
    have hdiv : P.eval 1 / starRingEnd ℂ (P.eval 1) =
        Complex.exp (2 * Complex.I * (Complex.arg (P.eval 1) : ℂ)) := by
      rw [div_eq_iff hcP1]; conv_lhs => rw [harg]
      rw [hcarg]; ring_nf; rw [mul_assoc, ← Complex.exp_add]; congr 2; ring
    dsimp only [G]
    rw [rkhsPhase_zero, rkhsPhaseInit, hce0, hS1, mul_div_assoc, hdiv, ← Complex.exp_add]
    push_cast; simp
  rw [hG0] at hconst
  exact (div_eq_one_iff_eq
    (hP.circleStar_eval_ne_zero_of_one_le_norm (circleExp_norm t).ge)).mp hconst

private lemma eq_of_continuous_forall_int {f : ℝ → ℝ} (hf : Continuous f)
    (hint : ∀ x : ℝ, ∃ k : ℤ, f x = (k : ℝ)) (a b : ℝ) : f a = f b := by
  wlog hab : a ≤ b
  · exact (this hf hint b a (le_of_lt (lt_of_not_ge hab))).symm
  by_contra hne
  obtain ⟨k₀, hk₀⟩ := hint a
  obtain ⟨k₁, hk₁⟩ := hint b
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [hk₀, hk₁] at hlt
    have hlt' : k₀ < k₁ := Int.cast_lt.mp hlt
    have hle' : (k₀ : ℝ) + 1 ≤ (k₁ : ℝ) := by exact_mod_cast (by omega : k₀ + 1 ≤ k₁)
    have hb1 : f a ≤ f a + 1 / 2 := by linarith
    have hb2 : f a + 1 / 2 ≤ f b := by linarith
    obtain ⟨x, _, hx⟩ := intermediate_value_Icc hab hf.continuousOn ⟨hb1, hb2⟩
    obtain ⟨k, hk⟩ := hint x; rw [hk₀, hk] at hx
    have hk1 : k₀ < k := Int.cast_lt.mp (by linarith : (k₀ : ℝ) < (k : ℝ))
    have hk2 : k < k₀ + 1 := Int.cast_lt.mp (by push_cast; linarith : (k : ℝ) < ((k₀ + 1 : ℤ) : ℝ))
    omega
  · rw [hk₀, hk₁] at hgt
    have hgt' : k₁ < k₀ := Int.cast_lt.mp hgt
    have hle' : (k₁ : ℝ) + 1 ≤ (k₀ : ℝ) := by exact_mod_cast (by omega : k₁ + 1 ≤ k₀)
    have hb1 : f b ≤ f b + 1 / 2 := by linarith
    have hb2 : f b + 1 / 2 ≤ f a := by linarith
    obtain ⟨x, _, hx⟩ := intermediate_value_Icc' hab hf.continuousOn ⟨hb1, hb2⟩
    obtain ⟨k, hk⟩ := hint x; rw [hk₁, hk] at hx
    have hk1 : k₁ < k := Int.cast_lt.mp (by linarith : (k₁ : ℝ) < (k : ℝ))
    have hk2 : k < k₁ + 1 := Int.cast_lt.mp (by push_cast; linarith : (k : ℝ) < ((k₁ + 1 : ℤ) : ℝ))
    omega

/-- Period increment `φ(t + 1) = φ(t) + π (n + 1)` of the phase function. -/
theorem rkhsPhase_add_one {n : ℕ} {P : ℂ[X]} (hP : IsHermiteBiehlerPoly n P) (t : ℝ) :
    rkhsPhase n P (t + 1) = rkhsPhase n P t + Real.pi * (n + 1 : ℕ) := by
  have hexp_eq : ∀ u : ℝ,
      Complex.exp (2 * Complex.I * rkhsPhase n P (u + 1)) =
        Complex.exp (2 * Complex.I * rkhsPhase n P u) := by
    intro u
    have h1 := exp_two_mul_I_mul_rkhsPhase hP (u + 1)
    have h2 := exp_two_mul_I_mul_rkhsPhase hP u
    have hce : Complex.exp (2 * Real.pi * Complex.I * ((u + 1 : ℝ) : ℂ)) =
        Complex.exp (2 * Real.pi * Complex.I * (u : ℂ)) := circleExp_add_one u
    rw [hce] at h1
    exact mul_right_cancel₀ (hP.eval_ne_zero_closedBall (circleExp_norm u).le) (h1.trans h2.symm)
  have hdiff_int : ∀ u : ℝ, ∃ k : ℤ,
      (rkhsPhase n P (u + 1) - rkhsPhase n P u) / Real.pi = (k : ℝ) := by
    intro u
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp (hexp_eq u)
    refine ⟨k, ?_⟩
    have hk' : (2 * Complex.I) * ((rkhsPhase n P (u + 1) - rkhsPhase n P u : ℝ) : ℂ) =
        (2 * Complex.I) * ((k : ℝ) * Real.pi : ℂ) := by push_cast; linear_combination hk
    have hreal : rkhsPhase n P (u + 1) - rkhsPhase n P u = (k : ℝ) * Real.pi :=
      Complex.ofReal_injective (by
        simpa using mul_left_cancel₀ (mul_ne_zero two_ne_zero Complex.I_ne_zero) hk')
    rw [hreal, mul_div_cancel_right₀ _ Real.pi_ne_zero]
  let clamp01 : ℝ → ℝ := fun s ↦ max 0 (min 1 s)
  have hclamp_mem : ∀ s : ℝ, clamp01 s ∈ Set.Icc (0 : ℝ) 1 := fun s ↦
    ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 s)⟩
  let W : ℝ → ℂ := fun s ↦ ∫ u in (0 : ℝ)..1,
    ((clamp01 s : ℂ) * circleExp u * P.derivative.eval ((clamp01 s : ℂ) * circleExp u)) /
      P.eval ((clamp01 s : ℂ) * circleExp u)
  have hW_int : ∀ s : ℝ, ∃ m : ℤ, (W s).re = (m : ℝ) := by
    intro s
    have hs := hclamp_mem s
    let c := clamp01 s
    let f_int : ℝ → ℂ := fun u ↦
      ((c : ℂ) * circleExp u * P.derivative.eval ((c : ℂ) * circleExp u)) /
        P.eval ((c : ℂ) * circleExp u)
    have hf_cont : Continuous f_int := by
      refine ((continuous_const.mul continuous_circleExp).mul
        (P.derivative.continuous.comp (continuous_const.mul continuous_circleExp))).div
        (P.continuous.comp (continuous_const.mul continuous_circleExp)) fun u ↦
        hP.eval_ne_zero_closedBall ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1, circleExp_norm u, mul_one]
      exact hs.2
    let G : ℝ → ℂ := fun v ↦
      Complex.exp (-2 * Real.pi * Complex.I * ∫ u in (0 : ℝ)..v, f_int u) *
        P.eval ((c : ℂ) * circleExp v)
    have hG_deriv : ∀ v : ℝ, HasDerivAt G 0 v := by
      intro v
      have hPv_ne : P.eval ((c : ℂ) * circleExp v) ≠ 0 := by
        refine hP.eval_ne_zero_closedBall ?_
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1, circleExp_norm v, mul_one]
        exact hs.2
      have hi := intervalIntegral.integral_hasDerivAt_right (hf_cont.intervalIntegrable 0 v)
        hf_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hf_cont.continuousAt
      have he := (hi.const_mul (-2 * (Real.pi : ℂ) * Complex.I)).cexp
      have hp := (P.hasDerivAt ((c : ℂ) * circleExp v)).comp v
        ((hasDerivAt_circleExp v).const_mul (c : ℂ))
      exact (he.mul hp).congr_deriv (by
        dsimp only [f_int, Function.comp_apply]; field_simp [hPv_ne]; ring)
    have hG10 : G 1 = G 0 :=
      is_const_of_deriv_eq_zero (fun v ↦ (hG_deriv v).differentiableAt)
        (fun v ↦ (hG_deriv v).deriv) 1 0
    have hce1 : circleExp 1 = 1 := by simp [circleExp]
    have hce0 : circleExp 0 = 1 := by simp [circleExp]
    have hPs_ne : P.eval (c : ℂ) ≠ 0 := by
      refine hP.eval_ne_zero_closedBall ?_
      rw [Complex.norm_real, Real.norm_of_nonneg hs.1]; exact hs.2
    have hexp1 : Complex.exp (-2 * Real.pi * Complex.I * ∫ u in (0 : ℝ)..1, f_int u) = 1 := by
      dsimp only [G] at hG10
      rw [hce1, hce0, mul_one, intervalIntegral.integral_same, mul_zero, Complex.exp_zero,
        one_mul] at hG10
      exact mul_right_cancel₀ hPs_ne (hG10.trans (one_mul _).symm)
    obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp (hexp1.trans Complex.exp_zero.symm)
    refine ⟨-m, ?_⟩
    have hm' : (-2 * Real.pi * Complex.I) * (∫ u in (0 : ℝ)..1, f_int u) =
        (-2 * Real.pi * Complex.I) * ((-m : ℤ) : ℂ) := by push_cast; linear_combination hm
    have hcoeff_ne : (-2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    dsimp only [W]
    rw [mul_left_cancel₀ hcoeff_ne hm']; simp
  have hW_cont : Continuous (fun s : ℝ ↦ (W s).re) := by
    refine Complex.continuous_re.comp
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 1)
    have hclamp_cont : Continuous clamp01 :=
      continuous_const.max (continuous_const.min continuous_id)
    have hz_cont : Continuous (fun p : ℝ × ℝ ↦ (clamp01 p.1 : ℂ) * circleExp p.2) :=
      (Complex.continuous_ofReal.comp (hclamp_cont.comp continuous_fst)).mul
        (continuous_circleExp.comp continuous_snd)
    refine ((hz_cont.mul (P.derivative.continuous.comp hz_cont)).div
      (P.continuous.comp hz_cont)) fun p ↦ hP.eval_ne_zero_closedBall ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hclamp_mem p.1).1,
      circleExp_norm p.2, mul_one]
    exact (hclamp_mem p.1).2
  have hW0 : (W 0).re = 0 := by simp [W, clamp01]
  have hW1 : (W 1).re = 0 := (eq_of_continuous_forall_int hW_cont hW_int 1 0).trans hW0
  have hint_01 : ∫ u in (0 : ℝ)..1, rkhsPhaseIntegrand n P u = Real.pi * (n + 1 : ℕ) := by
    have hpt : ∀ u : ℝ, rkhsPhaseIntegrand n P u =
        Real.pi * (n + 1 : ℕ) -
          2 * Real.pi *
            (circleExp u * P.derivative.eval (circleExp u) / P.eval (circleExp u)).re := by
      intro u
      let z := circleExp u
      have hP_ne : P.eval z ≠ 0 := hP.eval_ne_zero_closedBall (circleExp_norm u).le
      have hker_re : (rkhsKernel n P z z).re =
          (n + 1 : ℝ) * ‖P.eval z‖ ^ 2 -
            2 * (z * P.derivative.eval z * starRingEnd ℂ (P.eval z)).re :=
        congrArg Complex.re (rkhsKernel_self_circle hP.degree_le (circleExp_norm u))
      have hdiv_re : (z * P.derivative.eval z / P.eval z).re =
          (z * P.derivative.eval z * starRingEnd ℂ (P.eval z)).re / ‖P.eval z‖ ^ 2 := by
        have heq : z * P.derivative.eval z / P.eval z =
            (z * P.derivative.eval z * starRingEnd ℂ (P.eval z)) /
              ((‖P.eval z‖ ^ 2 : ℝ) : ℂ) := by
          have hnsq : ((‖P.eval z‖ ^ 2 : ℝ) : ℂ) = P.eval z * starRingEnd ℂ (P.eval z) := by
            rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
          have hcP : starRingEnd ℂ (P.eval z) ≠ 0 :=
            (map_ne_zero_iff _ (RingHom.injective _)).mpr hP_ne
          rw [hnsq]; field_simp [hP_ne, hcP]
        rw [heq, Complex.div_ofReal_re]
      have hden_ne : ‖P.eval z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hP_ne)
      rw [rkhsPhaseIntegrand_def]
      change Real.pi * (rkhsKernel n P z z).re / ‖P.eval z‖ ^ 2 = _
      rw [hker_re, hdiv_re]; push_cast; field_simp [hden_ne]
    simp_rw [hpt]
    have hcont_c : Continuous (fun u : ℝ ↦
        circleExp u * P.derivative.eval (circleExp u) / P.eval (circleExp u)) :=
      (continuous_circleExp.mul (P.derivative.continuous.comp continuous_circleExp)).div
        (P.continuous.comp continuous_circleExp) fun u ↦
          hP.eval_ne_zero_closedBall (circleExp_norm u).le
    have hcont_re : Continuous (fun u : ℝ ↦
        (circleExp u * P.derivative.eval (circleExp u) / P.eval (circleExp u)).re) :=
      Complex.continuous_re.comp hcont_c
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      ((hcont_re.intervalIntegrable 0 1).const_mul (2 * Real.pi)),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul]
    have hW1_eq : (W 1).re = ∫ u in (0 : ℝ)..1,
        (circleExp u * P.derivative.eval (circleExp u) / P.eval (circleExp u)).re := by
      have hW1_unfold : W 1 = ∫ u in (0 : ℝ)..1,
          (circleExp u * P.derivative.eval (circleExp u) / P.eval (circleExp u)) := by
        dsimp only [W]; simp [clamp01]
      rw [hW1_unfold, ← Complex.reCLM_apply,
        ← Complex.reCLM.intervalIntegral_comp_comm (hcont_c.intervalIntegrable 0 1)]
      rfl
    rw [← hW1_eq, hW1]; simp
  have h0_val : (rkhsPhase n P (0 + 1) - rkhsPhase n P 0) / Real.pi = (n + 1 : ℕ) := by
    rw [zero_add, rkhsPhase_def, rkhsPhase_zero, add_sub_cancel_left, hint_01,
      mul_div_cancel_left₀ _ Real.pi_ne_zero]
  let diff : ℝ → ℝ := fun u ↦ (rkhsPhase n P (u + 1) - rkhsPhase n P u) / Real.pi
  have hdiff_cont : Continuous diff :=
    (((continuous_rkhsPhase hP).comp (continuous_id.add continuous_const)).sub
      (continuous_rkhsPhase hP)).div_const Real.pi
  have hdiff_eq : diff t = diff 0 := eq_of_continuous_forall_int hdiff_cont hdiff_int t 0
  dsimp only [diff] at hdiff_eq
  rw [h0_val, div_eq_iff Real.pi_ne_zero] at hdiff_eq
  linarith

/-! ### Zeros and Interlacing of Para-Orthogonal Polynomials
(`lem:interlacing-property-of-zeros`) -/

/-- Trigonometric root characterization `\eqref{eq:modular-equation-for-the-phase}`:
`T_θ(e^{2πit}) = 0 ↔ ∃ m : ℤ, φ(t) = θ + m π`. -/
theorem eval_rkhsParaOrthog_exp_eq_zero_iff {n : ℕ} {P : ℂ[X]}
    (hP : IsHermiteBiehlerPoly n P) (θ t : ℝ) :
    (rkhsParaOrthog n P θ).eval (Complex.exp (2 * Real.pi * Complex.I * t)) = 0 ↔
      ∃ m : ℤ, rkhsPhase n P t = θ + m * Real.pi := by
  let z := Complex.exp (2 * Real.pi * Complex.I * t)
  have hP_ne : P.eval z ≠ 0 := hP.eval_ne_zero_closedBall (circleExp_norm t).le
  rw [rkhsParaOrthog_eval]
  change Complex.exp (Complex.I * θ) * P.eval z -
    Complex.exp (-Complex.I * θ) * (Polynomial.circleStar (n + 1) P).eval z = 0 ↔ _
  rw [← exp_two_mul_I_mul_rkhsPhase hP t]
  have hfac : Complex.exp (Complex.I * θ) * P.eval z -
      Complex.exp (-Complex.I * θ) * (Complex.exp (2 * Complex.I * rkhsPhase n P t) * P.eval z) =
      Complex.exp (-Complex.I * θ) * P.eval z *
        (Complex.exp (2 * Complex.I * θ) - Complex.exp (2 * Complex.I * rkhsPhase n P t)) := by
    have h1 : Complex.exp (-Complex.I * θ) * Complex.exp (2 * Complex.I * θ) =
        Complex.exp (Complex.I * θ) := by
      rw [← Complex.exp_add]; congr 1; ring
    calc
      _ = Complex.exp (-Complex.I * θ) * Complex.exp (2 * Complex.I * θ) * P.eval z -
            Complex.exp (-Complex.I * θ) *
              (Complex.exp (2 * Complex.I * rkhsPhase n P t) * P.eval z) := by rw [h1]
      _ = _ := by ring
  rw [hfac, mul_eq_zero, mul_eq_zero]
  simp only [Complex.exp_ne_zero, hP_ne, false_or]
  rw [sub_eq_zero, eq_comm, Complex.exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hk' : (2 * Complex.I) * (rkhsPhase n P t : ℂ) =
        (2 * Complex.I) * ((θ + (k : ℝ) * Real.pi : ℝ) : ℂ) := by
      push_cast; linear_combination hk
    exact Complex.ofReal_injective (by
      simpa using mul_left_cancel₀ (mul_ne_zero two_ne_zero Complex.I_ne_zero) hk')
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    have hm' : (rkhsPhase n P t : ℂ) = ((θ + (m : ℝ) * Real.pi : ℝ) : ℂ) := by exact_mod_cast hm
    push_cast at hm'
    linear_combination (2 * Complex.I) * hm'

/-- `rkhsParaOrthog n P θ` has exactly `n + 1` distinct roots in `ℂ`. -/
theorem card_roots_toFinset_rkhsParaOrthog {n : ℕ} {P : ℂ[X]}
    (hP : IsHermiteBiehlerPoly n P) (θ : ℝ) :
    (rkhsParaOrthog n P θ).roots.toFinset.card = n + 1 := by
  let m₀ : ℤ := Int.ceil ((rkhsPhase n P 0 - θ) / Real.pi)
  have hm₀_lo : rkhsPhase n P 0 ≤ θ + m₀ * Real.pi := by
    have hmul := (div_le_iff₀ Real.pi_pos).mp (Int.le_ceil ((rkhsPhase n P 0 - θ) / Real.pi))
    linarith
  have hm₀_hi : θ + m₀ * Real.pi < rkhsPhase n P 0 + Real.pi := by
    have hc : (m₀ : ℝ) - 1 < (rkhsPhase n P 0 - θ) / Real.pi := by
      linarith [Int.ceil_lt_add_one ((rkhsPhase n P 0 - θ) / Real.pi)]
    have hmul := (lt_div_iff₀ Real.pi_pos).mp hc
    linarith
  have hex_t : ∀ k : Fin (n + 1), ∃ t ∈ Set.Ico (0 : ℝ) 1,
      rkhsPhase n P t = θ + (m₀ + (k.1 : ℤ)) * Real.pi := by
    intro k
    have hk_le : (k.1 : ℝ) + 1 ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_le_of_lt k.isLt
    have hk_pi : ((k.1 : ℝ) + 1) * Real.pi ≤ (n + 1 : ℕ) * Real.pi :=
      mul_le_mul_of_nonneg_right hk_le Real.pi_pos.le
    have hlo : rkhsPhase n P 0 ≤ θ + (m₀ + (k.1 : ℤ)) * Real.pi := by
      push_cast; nlinarith [Real.pi_pos]
    have hhi : θ + (m₀ + (k.1 : ℤ)) * Real.pi < rkhsPhase n P 1 := by
      have h1 : rkhsPhase n P 1 = rkhsPhase n P 0 + Real.pi * (n + 1 : ℕ) := by
        simpa using rkhsPhase_add_one hP 0
      rw [h1]; push_cast at hk_pi ⊢; linarith
    exact intermediate_value_Ico zero_le_one (continuous_rkhsPhase hP).continuousOn ⟨hlo, hhi⟩
  let t_fn : Fin (n + 1) → ℝ := fun k ↦ Classical.choose (hex_t k)
  have ht_spec : ∀ k : Fin (n + 1), t_fn k ∈ Set.Ico (0 : ℝ) 1 ∧
      rkhsPhase n P (t_fn k) = θ + (m₀ + (k.1 : ℤ)) * Real.pi := fun k ↦
    Classical.choose_spec (hex_t k)
  let z_fn : Fin (n + 1) → ℂ := fun k ↦ circleExp (t_fn k)
  have hz_inj : Function.Injective z_fn := by
    intro a b hab
    have hcoe : ((t_fn a : ℝ) : AddCircle (1 : ℝ)) = ((t_fn b : ℝ) : AddCircle (1 : ℝ)) := by
      apply AddCircle.injective_toCircle one_ne_zero; ext1
      rw [coe_toCircle_coe_eq_exp, coe_toCircle_coe_eq_exp]; exact hab
    have htab : t_fn a = t_fn b :=
      (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := 0)
        (by simpa using (ht_spec a).1) (by simpa using (ht_spec b).1)).mp hcoe
    have hphi := congrArg (rkhsPhase n P) htab
    rw [(ht_spec a).2, (ht_spec b).2] at hphi
    have hk_eq : (a.1 : ℝ) = (b.1 : ℝ) := by
      have hsub : ((a.1 : ℝ) - (b.1 : ℝ)) * Real.pi = 0 := by push_cast at hphi; linarith
      rcases mul_eq_zero.mp hsub with h | hpi
      · linarith
      · exact absurd hpi Real.pi_ne_zero
    exact Fin.ext (Nat.cast_injective hk_eq)
  have hz_sub : Finset.univ.image z_fn ⊆ (rkhsParaOrthog n P θ).roots.toFinset := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨k, _, rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (hP.rkhsParaOrthog_ne_zero θ),
      Polynomial.IsRoot.def]
    exact (eval_rkhsParaOrthog_exp_eq_zero_iff hP θ (t_fn k)).mpr
      ⟨m₀ + (k.1 : ℤ), by push_cast; exact (ht_spec k).2⟩
  have hge : n + 1 ≤ (rkhsParaOrthog n P θ).roots.toFinset.card := by
    calc
      n + 1 = (Finset.univ : Finset (Fin (n + 1))).card := (Finset.card_fin (n + 1)).symm
      _ = (Finset.univ.image z_fn).card := (Finset.card_image_of_injective _ hz_inj).symm
      _ ≤ (rkhsParaOrthog n P θ).roots.toFinset.card := Finset.card_le_card hz_sub
  have hle : (rkhsParaOrthog n P θ).roots.toFinset.card ≤ n + 1 :=
    (Multiset.toFinset_card_le _).trans
      ((Polynomial.card_roots' _).trans_eq (hP.natDegree_rkhsParaOrthog θ))
  exact le_antisymm hle hge

/-- All roots of `rkhsParaOrthog n P θ` are simple (`Nodup` of `roots`). -/
theorem nodup_roots_rkhsParaOrthog {n : ℕ} {P : ℂ[X]}
    (hP : IsHermiteBiehlerPoly n P) (θ : ℝ) :
    (rkhsParaOrthog n P θ).roots.Nodup := by
  rw [← Multiset.dedup_card_eq_card_iff_nodup]
  refine le_antisymm (Multiset.card_le_card (Multiset.dedup_le _)) ?_
  change (rkhsParaOrthog n P θ).roots.card ≤ (rkhsParaOrthog n P θ).roots.toFinset.card
  rw [card_roots_toFinset_rkhsParaOrthog hP θ, ← hP.natDegree_rkhsParaOrthog θ]
  exact Polynomial.card_roots' _

/-- Interlacing of zeros (`lem:interlacing-property-of-zeros` part (iii)): if `θ₁ - θ₂ ∉ π ℤ`,
then between any two consecutive zeros `s₁ < s₂` of `t ↦ T_{θ₁}(e^{2πit})` there is a unique zero
`t ∈ (s₁, s₂)` of `t ↦ T_{θ₂}(e^{2πit})`. -/
theorem rkhsParaOrthog_zeros_interlace {n : ℕ} {P : ℂ[X]}
    (hP : IsHermiteBiehlerPoly n P) {θ₁ θ₂ : ℝ} (hθ : ∀ m : ℤ, θ₁ - θ₂ ≠ m * Real.pi)
    {s₁ s₂ : ℝ} (hs12 : s₁ < s₂)
    (hz₁ : (rkhsParaOrthog n P θ₁).eval (Complex.exp (2 * Real.pi * Complex.I * s₁)) = 0)
    (hz₂ : (rkhsParaOrthog n P θ₁).eval (Complex.exp (2 * Real.pi * Complex.I * s₂)) = 0)
    (hconsec : ∀ s ∈ Set.Ioo s₁ s₂,
      (rkhsParaOrthog n P θ₁).eval (Complex.exp (2 * Real.pi * Complex.I * s)) ≠ 0) :
    ∃! t ∈ Set.Ioo s₁ s₂,
      (rkhsParaOrthog n P θ₂).eval (Complex.exp (2 * Real.pi * Complex.I * t)) = 0 := by
  obtain ⟨m₁, hm₁⟩ := (eval_rkhsParaOrthog_exp_eq_zero_iff hP θ₁ s₁).mp hz₁
  obtain ⟨m₂, hm₂⟩ := (eval_rkhsParaOrthog_exp_eq_zero_iff hP θ₁ s₂).mp hz₂
  have hm_lt : m₁ < m₂ := by
    have hphi_lt := strictMono_rkhsPhase hP hs12
    rw [hm₁, hm₂] at hphi_lt
    exact Int.cast_lt.mp (by nlinarith [Real.pi_pos] : (m₁ : ℝ) < (m₂ : ℝ))
  have hm_succ : m₂ = m₁ + 1 := by
    by_contra hne
    have hm_ge : m₁ + 2 ≤ m₂ := by omega
    have hlo : rkhsPhase n P s₁ < θ₁ + ((m₁ + 1 : ℤ) : ℝ) * Real.pi := by
      rw [hm₁]; push_cast; nlinarith [Real.pi_pos]
    have hhi : θ₁ + ((m₁ + 1 : ℤ) : ℝ) * Real.pi < rkhsPhase n P s₂ := by
      rw [hm₂]; push_cast
      have : ((m₁ + 2 : ℤ) : ℝ) ≤ (m₂ : ℝ) := Int.cast_le.mpr hm_ge
      push_cast at this; nlinarith [Real.pi_pos]
    obtain ⟨s, hs_mem, hs_eq⟩ := intermediate_value_Icc hs12.le
      (continuous_rkhsPhase hP).continuousOn ⟨hlo.le, hhi.le⟩
    have hs_oo : s ∈ Set.Ioo s₁ s₂ := by
      refine ⟨lt_of_le_of_ne hs_mem.1 fun h ↦ ?_, lt_of_le_of_ne hs_mem.2 fun h ↦ ?_⟩
      · rw [h, hs_eq] at hlo; exact lt_irrefl _ hlo
      · rw [← h, hs_eq] at hhi; exact lt_irrefl _ hhi
    exact hconsec s hs_oo ((eval_rkhsParaOrthog_exp_eq_zero_iff hP θ₁ s).mpr ⟨m₁ + 1, hs_eq⟩)
  let c := Int.ceil ((θ₁ - θ₂) / Real.pi)
  let k : ℤ := c + m₁
  have hc_le : θ₁ - θ₂ ≤ (c : ℝ) * Real.pi := (div_le_iff₀ Real.pi_pos).mp (Int.le_ceil _)
  have hc_gt : ((c : ℝ) - 1) * Real.pi < θ₁ - θ₂ :=
    (lt_div_iff₀ Real.pi_pos).mp (by linarith [Int.ceil_lt_add_one ((θ₁ - θ₂) / Real.pi)])
  have hk_gt : rkhsPhase n P s₁ < θ₂ + (k : ℝ) * Real.pi := by
    have hstrict : θ₁ - θ₂ < (c : ℝ) * Real.pi := lt_of_le_of_ne hc_le (hθ c)
    dsimp only [k]; rw [hm₁]; push_cast; linarith
  have hk_lt : θ₂ + (k : ℝ) * Real.pi < rkhsPhase n P s₂ := by
    dsimp only [k]; rw [hm₂, hm_succ]; push_cast; linarith
  obtain ⟨t, ht_mem, ht_eq⟩ := intermediate_value_Icc hs12.le
    (continuous_rkhsPhase hP).continuousOn ⟨hk_gt.le, hk_lt.le⟩
  have ht_oo : t ∈ Set.Ioo s₁ s₂ := by
    refine ⟨lt_of_le_of_ne ht_mem.1 fun h ↦ ?_, lt_of_le_of_ne ht_mem.2 fun h ↦ ?_⟩
    · rw [h, ht_eq] at hk_gt; exact lt_irrefl _ hk_gt
    · rw [← h, ht_eq] at hk_lt; exact lt_irrefl _ hk_lt
  refine ⟨t, ⟨ht_oo, (eval_rkhsParaOrthog_exp_eq_zero_iff hP θ₂ t).mpr ⟨k, ht_eq⟩⟩, ?_⟩
  rintro u ⟨hu_oo, hu_z⟩
  obtain ⟨ku, hku⟩ := (eval_rkhsParaOrthog_exp_eq_zero_iff hP θ₂ u).mp hu_z
  have hku_gt : (k : ℝ) - 1 < (ku : ℝ) := by
    have hphi_lt := strictMono_rkhsPhase hP hu_oo.1
    rw [hku] at hphi_lt
    have hlo2 : θ₂ + ((k : ℝ) - 1) * Real.pi ≤ rkhsPhase n P s₁ := by
      dsimp only [k]; rw [hm₁]; push_cast; linarith
    have : (k : ℝ) * Real.pi - Real.pi < (ku : ℝ) * Real.pi := by linarith
    nlinarith [Real.pi_pos]
  have hku_lt : (ku : ℝ) < (k : ℝ) + 1 := by
    have hphi_lt := strictMono_rkhsPhase hP hu_oo.2
    rw [hku] at hphi_lt
    have hhi2 : rkhsPhase n P s₂ ≤ θ₂ + ((k : ℝ) + 1) * Real.pi := by
      dsimp only [k]; rw [hm₂, hm_succ]; push_cast; linarith
    have : (ku : ℝ) * Real.pi < (k : ℝ) * Real.pi + Real.pi := by linarith
    nlinarith [Real.pi_pos]
  have hku_eq : ku = k := by
    have h1 : k - 1 < ku := Int.cast_lt.mp (by push_cast; exact hku_gt)
    have h2 : ku < k + 1 := Int.cast_lt.mp (by push_cast; exact hku_lt)
    omega
  subst hku_eq
  exact (strictMono_rkhsPhase hP).injective (hku.trans ht_eq.symm)

/-! ### Orthogonal Kernel Basis and `H_n(P)` Norm Quadrature (`§3.1.1`) -/

/-- Orthogonal kernel expansion in `H_n(P)` over the `n + 1` zeros of `rkhsParaOrthog n P θ`. -/
theorem eq_sum_rkhsKernelPoly_of_natDegree_le {n : ℕ} {P Q : ℂ[X]}
    (hP : IsHermiteBiehlerPoly n P) (θ : ℝ) (hQ : Q.natDegree ≤ n) :
    Q = ∑ ξ ∈ (rkhsParaOrthog n P θ).roots.toFinset,
      C (Q.eval ξ / rkhsKernel n P ξ ξ) * rkhsKernelPoly n P ξ := by
  let S := (rkhsParaOrthog n P θ).roots.toFinset
  let Q₀ : ℂ[X] := ∑ ξ ∈ S, C (Q.eval ξ / rkhsKernel n P ξ ξ) * rkhsKernelPoly n P ξ
  have hQ₀_deg : Q₀.natDegree ≤ n :=
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun ξ _ ↦
      (Polynomial.natDegree_C_mul_le _ _).trans (natDegree_rkhsKernelPoly_le n P ξ)
  have hroots_diff : ∀ η ∈ S, (Q - Q₀).eval η = 0 := by
    intro η hη
    have hη_root : (rkhsParaOrthog n P θ).eval η = 0 :=
      (Polynomial.mem_roots (hP.rkhsParaOrthog_ne_zero θ)).mp (Multiset.mem_toFinset.mp hη)
    have hdeg_diff : (Q - Q₀).natDegree ≤ n :=
      (Polynomial.natDegree_sub_le Q Q₀).trans (max_le hQ hQ₀_deg)
    rw [← hP.rkhsInner_rkhsKernelPoly hdeg_diff η,
      rkhsInner_sub_left hP.eval_circle_ne_zero, hP.rkhsInner_rkhsKernelPoly hQ η]
    dsimp only [Q₀]
    rw [rkhsInner_sum_left hP.eval_circle_ne_zero]
    simp_rw [rkhsInner_C_mul_left, ← hP.rkhsKernel_eq_inner]
    rw [Finset.sum_eq_single η]
    · rw [div_mul_cancel₀ _ (hP.rkhsKernel_diag_ne_zero η), sub_self]
    · intro ξ hξ hne
      have hξ_root : (rkhsParaOrthog n P θ).eval ξ = 0 :=
        (Polynomial.mem_roots (hP.rkhsParaOrthog_ne_zero θ)).mp (Multiset.mem_toFinset.mp hξ)
      rw [hP.rkhsKernel_eq_zero_of_roots_rkhsParaOrthog hξ_root hη_root hne, mul_zero]
    · intro hnot; exact absurd hη hnot
  by_contra hne
  have hdiff_ne : Q - Q₀ ≠ 0 := sub_ne_zero.mpr hne
  have hsub : S ⊆ (Q - Q₀).roots.toFinset := fun η hη ↦
    Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hdiff_ne).mpr (hroots_diff η hη))
  have hle : n + 1 ≤ n :=
    (card_roots_toFinset_rkhsParaOrthog hP θ).symm.trans_le
      ((Finset.card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans
        ((Polynomial.card_roots' _).trans
          ((Polynomial.natDegree_sub_le Q Q₀).trans (max_le hQ hQ₀_deg)))))
  omega

/-- Sesquilinear quadrature expansion of `rkhsInner P Q R` on polynomials of degree at most `n`. -/
theorem rkhsInner_eq_sum_roots_rkhsParaOrthog {n : ℕ} {P Q R : ℂ[X]}
    (hP : IsHermiteBiehlerPoly n P) (θ : ℝ) (hQ : Q.natDegree ≤ n) (hR : R.natDegree ≤ n) :
    rkhsInner P Q R =
      ∑ ξ ∈ (rkhsParaOrthog n P θ).roots.toFinset,
        Q.eval ξ * starRingEnd ℂ (R.eval ξ) / rkhsKernel n P ξ ξ := by
  conv_lhs => rw [eq_sum_rkhsKernelPoly_of_natDegree_le hP θ hQ]
  rw [rkhsInner_sum_left hP.eval_circle_ne_zero]
  refine Finset.sum_congr rfl fun ξ _ ↦ ?_
  rw [rkhsInner_C_mul_left, ← rkhsInner_conj_symm, hP.rkhsInner_rkhsKernelPoly hR ξ]
  ring

/-- Norm quadrature `\eqref{eq:quadrature formula for the norm in RKHSoP}` in `H_n(P)`. -/
theorem rkhsInner_self_re_eq_sum_roots_rkhsParaOrthog {n : ℕ} {P Q : ℂ[X]}
    (hP : IsHermiteBiehlerPoly n P) (θ : ℝ) (hQ : Q.natDegree ≤ n) :
    (rkhsInner P Q Q).re =
      ∑ ξ ∈ (rkhsParaOrthog n P θ).roots.toFinset,
        ‖Q.eval ξ‖ ^ 2 / (rkhsKernel n P ξ ξ).re := by
  rw [rkhsInner_eq_sum_roots_rkhsParaOrthog hP θ hQ hQ, Complex.re_sum]
  refine Finset.sum_congr rfl fun ξ _ ↦ ?_
  rw [hP.rkhsKernel_diag_eq_ofReal ξ, Complex.div_ofReal_re, Complex.mul_conj,
    Complex.normSq_eq_norm_sq]
  rfl

/-! ### OPUC Bridge and Quadrature for Laurent and Trigonometric Polynomials (`§3.3.2`) -/

/-- `opucRKHSPoly μ n` satisfies `IsHermiteBiehlerPoly n` whenever
`((n + 1 : ℕ) : ℕ∞) ≤ μ.support.encard`. -/
theorem isHermiteBiehlerPoly_opucRKHSPoly {μ : Measure Circle} [IsFiniteMeasure μ]
    {n : ℕ} (hn : ((n + 1 : ℕ) : ℕ∞) ≤ μ.support.encard) :
    IsHermiteBiehlerPoly n (opucRKHSPoly μ n) :=
  ⟨degree_opucRKHSPoly_le μ n, fun _ hz ↦ norm_circleStar_opucRKHSPoly_lt_of_norm_lt_one hn hz,
    opucRKHSPoly_eval_ne_zero_circle hn⟩

private lemma rkhsKernelPoly_opucRKHSPoly_eq {μ : Measure Circle} [IsFiniteMeasure μ]
    {n : ℕ} (hn : ((n + 1 : ℕ) : ℕ∞) ≤ μ.support.encard) (w : ℂ) :
    rkhsKernelPoly n (opucRKHSPoly μ n) w =
      ∑ j ∈ Finset.range (n + 1),
        C (starRingEnd ℂ ((opucVarphi μ j).eval w)) * opucVarphi μ j := by
  refine Polynomial.eq_of_infinite_eval_eq _ _ ?_
  have hsub : {u : ℂ | starRingEnd ℂ w * u ≠ 1} ⊆
      {u : ℂ | (rkhsKernelPoly n (opucRKHSPoly μ n) w).eval u =
        (∑ j ∈ Finset.range (n + 1),
          C (starRingEnd ℂ ((opucVarphi μ j).eval w)) * opucVarphi μ j).eval u} := by
    intro u hu
    simp only [Set.mem_ofPred_eq] at hu ⊢
    rw [rkhsKernelPoly_eval, rkhsKernel_eq_div (degree_opucRKHSPoly_le μ n) hu,
      opucRKHSPoly_christoffel_darboux hn u w,
      mul_div_cancel_left₀ _ (sub_ne_zero.mpr hu.symm), Polynomial.eval_finsetSum]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [mul_comm]
  refine Set.Infinite.mono hsub ?_
  by_cases hw0 : w = 0
  · simp [hw0, Set.infinite_univ]
  · have hc_ne : starRingEnd ℂ w ≠ 0 := (map_ne_zero_iff _ (RingHom.injective _)).mpr hw0
    have heq : {u : ℂ | starRingEnd ℂ w * u ≠ 1} = ({(starRingEnd ℂ w)⁻¹} : Set ℂ)ᶜ := by
      ext u
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_singleton_iff, ne_eq, not_iff_not]
      exact ⟨fun h ↦ (inv_eq_of_mul_eq_one_right h).symm, fun h ↦ by rw [h, mul_inv_cancel₀ hc_ne]⟩
    rw [heq]
    exact (Set.finite_singleton _).infinite_compl

/-- Kernel expansion `\eqref{eq:christoffel-darboux-identity-of-K}` of `opucRKHSPoly μ n` in terms
of orthonormal polynomials `opucVarphi μ j` (`j ≤ n`). -/
theorem rkhsKernel_opucRKHSPoly_eq {μ : Measure Circle} [IsFiniteMeasure μ]
    {n : ℕ} (hn : ((n + 1 : ℕ) : ℕ∞) ≤ μ.support.encard) (w z : ℂ) :
    rkhsKernel n (opucRKHSPoly μ n) w z =
      ∑ j ∈ Finset.range (n + 1),
        (opucVarphi μ j).eval z * starRingEnd ℂ ((opucVarphi μ j).eval w) := by
  rw [← rkhsKernelPoly_eval, rkhsKernelPoly_opucRKHSPoly_eq hn w, Polynomial.eval_finsetSum]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [mul_comm]

/-- Equivalence of `rkhsInner (opucRKHSPoly μ n)` and `circlePolyInner μ` on polynomials of
degree at most `n` (`§3.3.2`). -/
theorem rkhsInner_opucRKHSPoly_eq_circlePolyInner {μ : Measure Circle} [IsFiniteMeasure μ]
    {n : ℕ} (hn : ((n + 1 : ℕ) : ℕ∞) ≤ μ.support.encard) {Q R : ℂ[X]}
    (hQ : Q.natDegree ≤ n) (hR : R.natDegree ≤ n) :
    rkhsInner (opucRKHSPoly μ n) Q R = circlePolyInner μ Q R := by
  let P := opucRKHSPoly μ n
  have hP : IsHermiteBiehlerPoly n P := isHermiteBiehlerPoly_opucRKHSPoly hn
  have hker_inner : ∀ ξ₁ ξ₂ : ℂ,
      circlePolyInner μ (rkhsKernelPoly n P ξ₁) (rkhsKernelPoly n P ξ₂) =
        rkhsKernel n P ξ₁ ξ₂ := by
    intro ξ₁ ξ₂
    rw [rkhsKernelPoly_opucRKHSPoly_eq hn ξ₁, rkhsKernelPoly_opucRKHSPoly_eq hn ξ₂,
      circlePolyInner_sum_left]
    simp_rw [circlePolyInner_sum_right, circlePolyInner_C_mul_left, circlePolyInner_C_mul_right,
      RingHomCompTriple.comp_apply, RingHom.id_apply]
    have horth : ∀ i ∈ Finset.range (n + 1), ∀ j ∈ Finset.range (n + 1),
        starRingEnd ℂ ((opucVarphi μ i).eval ξ₁) *
          ((opucVarphi μ j).eval ξ₂ * circlePolyInner μ (opucVarphi μ i) (opucVarphi μ j)) =
        if i = j then (opucVarphi μ i).eval ξ₂ * starRingEnd ℂ ((opucVarphi μ i).eval ξ₁)
        else 0 := by
      intro i hi j hj
      rw [opucVarphi_orthonormal
        (lt_of_lt_of_le (Nat.cast_lt.mpr (Finset.mem_range.mp hi)) hn)
        (lt_of_lt_of_le (Nat.cast_lt.mpr (Finset.mem_range.mp hj)) hn)]
      split_ifs with hij
      · subst hij; ring
      · simp
    calc
      ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
          starRingEnd ℂ ((opucVarphi μ i).eval ξ₁) *
            ((opucVarphi μ j).eval ξ₂ * circlePolyInner μ (opucVarphi μ i) (opucVarphi μ j))
          = ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
              if i = j then (opucVarphi μ i).eval ξ₂ * starRingEnd ℂ ((opucVarphi μ i).eval ξ₁)
              else 0 :=
            Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ horth i hi j hj
      _ = ∑ i ∈ Finset.range (n + 1),
            (opucVarphi μ i).eval ξ₂ * starRingEnd ℂ ((opucVarphi μ i).eval ξ₁) :=
          Finset.sum_congr rfl fun i hi ↦ by rw [Finset.sum_ite_eq, ite_eq_left hi]
      _ = rkhsKernel n P ξ₁ ξ₂ := (rkhsKernel_opucRKHSPoly_eq hn ξ₁ ξ₂).symm
  conv_lhs => rw [eq_sum_rkhsKernelPoly_of_natDegree_le hP 0 hQ,
    eq_sum_rkhsKernelPoly_of_natDegree_le hP 0 hR]
  conv_rhs => rw [eq_sum_rkhsKernelPoly_of_natDegree_le hP 0 hQ,
    eq_sum_rkhsKernelPoly_of_natDegree_le hP 0 hR]
  rw [rkhsInner_sum_left hP.eval_circle_ne_zero, circlePolyInner_sum_left]
  refine Finset.sum_congr rfl fun ξ₁ _ ↦ ?_
  rw [rkhsInner_sum_right hP.eval_circle_ne_zero, circlePolyInner_sum_right]
  refine Finset.sum_congr rfl fun ξ₂ _ ↦ ?_
  rw [rkhsInner_C_mul_left, rkhsInner_C_mul_right, circlePolyInner_C_mul_left,
    circlePolyInner_C_mul_right, ← hP.rkhsKernel_eq_inner, hker_inner]

/-- `(n + 1)`-point quadrature formula for Laurent monomials `fourier k` (`-n ≤ k ≤ n`)
(Lemma `\ref{lem:quadrature-formula-for-laurent-polynomials}`). -/
theorem laurent_monomial_quadrature {μ : Measure (AddCircle (1 : ℝ))} [IsFiniteMeasure μ]
    {n : ℕ} (hn : ((n + 1 : ℕ) : ℕ∞) ≤ (addCircleToCircleMeasure μ).support.encard)
    (θ : ℝ) {k : ℤ} (hk1 : -(n : ℤ) ≤ k) (hk2 : k ≤ (n : ℤ)) :
    ∫ x : AddCircle (1 : ℝ), fourier k x ∂μ =
      ∑ ξ ∈ (rkhsParaOrthog n (opucRKHSPoly (addCircleToCircleMeasure μ) n) θ).roots.toFinset,
        ξ ^ k / rkhsKernel n (opucRKHSPoly (addCircleToCircleMeasure μ) n) ξ ξ := by
  let ν := addCircleToCircleMeasure μ
  let P := opucRKHSPoly ν n
  have hP : IsHermiteBiehlerPoly n P := isHermiteBiehlerPoly_opucRKHSPoly hn
  rcases le_or_gt 0 k with hk_nonneg | hk_neg
  · let m := k.toNat
    have hm_eq : (m : ℤ) = k := Int.toNat_of_nonneg hk_nonneg
    have hm_le : m ≤ n := by omega
    have hint : ∫ x : AddCircle (1 : ℝ), fourier k x ∂μ = circlePolyInner ν (X ^ m) 1 := by
      rw [circlePolyInner_def, integral_addCircleToCircleMeasure]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      simp only [eval_pow, eval_X, eval_one, map_one, mul_one,
        fourier_eq_homeomorphCircleOne_zpow, ← hm_eq, zpow_natCast]
    rw [hint, ← rkhsInner_opucRKHSPoly_eq_circlePolyInner hn
      ((Polynomial.natDegree_X_pow_le m).trans hm_le) (by simp),
      rkhsInner_eq_sum_roots_rkhsParaOrthog hP θ
        ((Polynomial.natDegree_X_pow_le m).trans hm_le) (by simp)]
    refine Finset.sum_congr rfl fun ξ _ ↦ ?_
    simp only [eval_pow, eval_X, eval_one, map_one, mul_one, ← hm_eq, zpow_natCast, P, ν]
  · let m := (-k).toNat
    have hm_eq : (m : ℤ) = -k := Int.toNat_of_nonneg (by omega)
    have hm_le : m ≤ n := by omega
    have hint : ∫ x : AddCircle (1 : ℝ), fourier k x ∂μ = circlePolyInner ν 1 (X ^ m) := by
      rw [circlePolyInner_def, integral_addCircleToCircleMeasure]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      have hconj : starRingEnd ℂ ((homeomorphCircleOne x : ℂ) ^ m) =
          (homeomorphCircleOne x : ℂ) ^ k := by
        rw [map_pow, ← Circle.coe_inv_eq_conj, Circle.coe_inv, inv_pow, ← zpow_natCast,
          ← zpow_neg, hm_eq, neg_neg]
      simp only [eval_one, eval_pow, eval_X, one_mul, fourier_eq_homeomorphCircleOne_zpow, hconj]
    rw [hint, ← rkhsInner_opucRKHSPoly_eq_circlePolyInner hn (by simp)
      ((Polynomial.natDegree_X_pow_le m).trans hm_le),
      rkhsInner_eq_sum_roots_rkhsParaOrthog hP θ (by simp)
        ((Polynomial.natDegree_X_pow_le m).trans hm_le)]
    refine Finset.sum_congr rfl fun ξ hξ ↦ ?_
    have hξ_root : (rkhsParaOrthog n P θ).eval ξ = 0 :=
      (Polynomial.mem_roots (hP.rkhsParaOrthog_ne_zero θ)).mp (Multiset.mem_toFinset.mp hξ)
    have hnorm1 : ‖ξ‖ = 1 := hP.norm_eq_one_of_eval_rkhsParaOrthog_eq_zero hξ_root
    have hconj_ξ : starRingEnd ℂ ξ = ξ⁻¹ := by
      rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hnorm1]; simp
    have hpow : starRingEnd ℂ (ξ ^ m) = ξ ^ k := by
      rw [map_pow, hconj_ξ, inv_pow, ← zpow_natCast, ← zpow_neg, hm_eq, neg_neg]
    simp only [eval_one, one_mul, eval_pow, eval_X, hpow, P, ν]

/-- `(n + 1)`-point quadrature formula for real trigonometric polynomials of degree at most `n`
(Lemma `\ref{lem:quadrature-formula-for-laurent-polynomials}`). -/
theorem trigPoly_quadrature_formula {μ : Measure (AddCircle (1 : ℝ))} [IsFiniteMeasure μ]
    {n : ℕ} (hn : ((n + 1 : ℕ) : ℕ∞) ≤ (addCircleToCircleMeasure μ).support.encard)
    (θ : ℝ) {f : AddCircle (1 : ℝ) → ℝ} (hf : IsRealTrigPoly n f) :
    ∫ x : AddCircle (1 : ℝ), f x ∂μ =
      ∑ ξ ∈
        (rkhsParaOrthog n (opucRKHSPoly (addCircleToCircleMeasure μ) n) θ).roots.toFinset.attach,
        f (homeomorphCircleOne.symm
          ⟨ξ.1, mem_sphere_zero_iff_norm.mpr
            ((isHermiteBiehlerPoly_opucRKHSPoly hn).norm_eq_one_of_eval_rkhsParaOrthog_eq_zero
              ((Polynomial.mem_roots
                ((isHermiteBiehlerPoly_opucRKHSPoly hn).rkhsParaOrthog_ne_zero θ)).mp
                (Multiset.mem_toFinset.mp ξ.2)))⟩) /
          (rkhsKernel n (opucRKHSPoly (addCircleToCircleMeasure μ) n) ξ.1 ξ.1).re := by
  let ν := addCircleToCircleMeasure μ
  let P := opucRKHSPoly ν n
  have hP : IsHermiteBiehlerPoly n P := isHermiteBiehlerPoly_opucRKHSPoly hn
  rcases hf with ⟨c, hc⟩
  have hint_c : ((∫ x : AddCircle (1 : ℝ), f x ∂μ : ℝ) : ℂ) =
      ∫ x : AddCircle (1 : ℝ), (f x : ℂ) ∂μ :=
    (integral_ofReal (f := f) (μ := μ)).symm
  have hsum_int : ∫ x : AddCircle (1 : ℝ), (f x : ℂ) ∂μ =
      ∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), c k * ∫ x : AddCircle (1 : ℝ), fourier k x ∂μ := by
    simp_rw [hc]
    have hint_k : ∀ k : ℤ, Integrable (fun x : AddCircle (1 : ℝ) ↦ c k * fourier k x) μ :=
      fun k ↦ (continuous_const.mul (fourier k).continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hint_s : ∀ s : Finset ℤ,
        Integrable (fun x : AddCircle (1 : ℝ) ↦ ∑ k ∈ s, c k * fourier k x) μ := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (hint_k a).add ih
    induction Finset.Icc (-(n : ℤ)) (n : ℤ) using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      rw [integral_add (hint_k a) (hint_s s), integral_const_mul, ih]
  have hquad_c : ((∫ x : AddCircle (1 : ℝ), f x ∂μ : ℝ) : ℂ) =
      ∑ ξ ∈ (rkhsParaOrthog n P θ).roots.toFinset.attach,
        ((f (homeomorphCircleOne.symm
          ⟨ξ.1, mem_sphere_zero_iff_norm.mpr
            (hP.norm_eq_one_of_eval_rkhsParaOrthog_eq_zero
              ((Polynomial.mem_roots (hP.rkhsParaOrthog_ne_zero θ)).mp
                (Multiset.mem_toFinset.mp ξ.2)))⟩) : ℝ) : ℂ) /
          rkhsKernel n P ξ.1 ξ.1 := by
    rw [hint_c, hsum_int]
    have hinner : ∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
          c k * ∫ x : AddCircle (1 : ℝ), fourier k x ∂μ =
        ∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
          ∑ ξ ∈ (rkhsParaOrthog n P θ).roots.toFinset.attach,
            c k * (ξ.1 ^ k / rkhsKernel n P ξ.1 ξ.1) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_Icc] at hk
      rw [laurent_monomial_quadrature hn θ hk.1 hk.2, ← Finset.sum_attach, Finset.mul_sum]
    rw [hinner, Finset.sum_comm]
    refine Finset.sum_congr rfl fun ξ _ ↦ ?_
    let zc : Circle := ⟨ξ.1, mem_sphere_zero_iff_norm.mpr
      (hP.norm_eq_one_of_eval_rkhsParaOrthog_eq_zero
        ((Polynomial.mem_roots (hP.rkhsParaOrthog_ne_zero θ)).mp
          (Multiset.mem_toFinset.mp ξ.2)))⟩
    have hzc : (homeomorphCircleOne (homeomorphCircleOne.symm zc) : ℂ) = ξ.1 := by
      rw [Homeomorph.apply_symm_apply]
    rw [hc (homeomorphCircleOne.symm zc), Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [fourier_eq_homeomorphCircleOne_zpow, hzc]; ring
  have hre := congrArg Complex.re hquad_c
  rw [Complex.ofReal_re, Complex.re_sum] at hre
  rw [hre]
  refine Finset.sum_congr rfl fun ξ _ ↦ ?_
  have hd := hP.rkhsKernel_diag_eq_ofReal ξ.1
  dsimp only [P, ν] at hd ⊢
  rw [hd, Complex.div_ofReal_re]
  rfl

end Papers.arxiv_2606_02299
