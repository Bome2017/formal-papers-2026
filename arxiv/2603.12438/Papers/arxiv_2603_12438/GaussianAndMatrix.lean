module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taro Kimura, "Determinantal formulas for
   Sklyanin-Whittaker integrals", arXiv:2603.12438 (v1), https://arxiv.org/abs/2603.12438.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.BarnesG
public import PaperLib.NumberTheory.LanglandsTrace.BarnesDoubleGamma
public import Papers.arxiv_2603_12438.HermitianExternalSource
public import Papers.arxiv_2603_12438.RootData
public import Papers.arxiv_2603_12438.SklyaninIntegral

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.RingTheory.Polynomial.Hermite.Basic

/-!
# Gaussian Sklyanin--Whittaker Integrals and External-Source Matrix Integrals

Formalization of Subsections 2.1 and 2.2 of Taro Kimura, *"Determinantal formulas for
Sklyanin--Whittaker integrals"* (`arXiv:2603.12438v1`).

## Main declarations

* `Papers.arxiv_2603_12438.gaussianWeight`, `gaussianWeight_def`, `gaussianWeight_even`,
  `integral_gaussianWeight`: normalized standard Gaussian density
  (Section 2.1, `draft.v1.tex:345`).
* `Papers.arxiv_2603_12438.hermite_orthogonality`: orthogonality of monic probabilists' Hermite
  polynomials under `gaussianWeight` (eq. (2.10)).
* `Papers.arxiv_2603_12438.hermite_exp_moment`: exponential expectation of Hermite polynomials
  (Lemma 2.4, eq. (2.11)).
* `Papers.arxiv_2603_12438.det_shifted_sq_vandermonde_of_real`,
  `Papers.arxiv_2603_12438.det_shifted_sq_vandermonde_cleared`,
  `Papers.arxiv_2603_12438.det_shifted_sq_vandermonde`,
  `Papers.arxiv_2603_12438.det_shifted_sq_vandermonde_complex_nonvacuity`: shifted squared
  Vandermonde determinant in terms of the Barnes $G$-function for real $a > 0$ and general complex
  $a \in \mathbb{C}$ via analytic continuation (Lemma 2.5, eq. (2.13)).
* `Papers.arxiv_2603_12438.gaussian_sklyaninWhittakerIntegral_A`,
  `gaussian_sklyaninWhittakerIntegral_B`, `gaussian_sklyaninWhittakerIntegral_C`,
  `gaussian_sklyaninWhittakerIntegral_D`, `gaussian_strange_formula_exponent`: exact evaluation of
  the Gaussian Sklyanin--Whittaker integral for classical types and the Freudenthal--de Vries
  strange formula exponent (Proposition 2.6, eqs. (2.15a)–(2.15d); Section 2.1 inline strange
  formula, `draft.v1.tex:409`).
* Subsection 2.2 declarations (`hciz_formula_typeA`, `matrixExternalSourceIntegral`,
  `matrixExternalSourceEigenvalueIntegral`, `matrixExternalSourceEigenvalueIntegral_def`,
  `matrixExternalSourceEigenvalueIntegral_eq_det`,
  `matrixExternalSourceIntegral_eq_eigenvalueIntegral`, `matrixExternalSource_weylVector_eq_sw`,
  `matrixExternalSourceIntegral_weylVector_eq_sw`,
  `matrixExternalSourceIntegral_gaussian_fin_two`) are re-exported from
  `Papers.arxiv_2603_12438.HermitianExternalSource` (Lemma 2.7, Proposition 2.8,
  eqs. (2.16)–(2.20)).
-/

public section

namespace Papers.arxiv_2603_12438

open Finset Matrix MeasureTheory Polynomial
open scoped Polynomial

/-! ### Subsection 2.1: Gaussian weight, Hermite orthogonality, and exponential moments -/

/-- Normalized standard Gaussian weight $w(x) = \mathrm{e}^{-x^2 / 2} / \sqrt{2\pi}$
(Section 2.1, `draft.v1.tex:345`). -/
@[expose] noncomputable def gaussianWeight (x : ℝ) : ℝ :=
  Real.exp (-(x ^ 2 / 2)) / Real.sqrt (2 * Real.pi)

/-- Definitional unfolding of `gaussianWeight`. -/
theorem gaussianWeight_def (x : ℝ) :
    gaussianWeight x = Real.exp (-(x ^ 2 / 2)) / Real.sqrt (2 * Real.pi) := rfl

/-- `gaussianWeight` is an even function. -/
theorem gaussianWeight_even : Function.Even gaussianWeight := fun x ↦ by
  simp [gaussianWeight_def]

/-- Normalization $\int_{\mathbb{R}} w(x)\,\mathrm{d}x = 1$. -/
theorem integral_gaussianWeight : ∫ x : ℝ, gaussianWeight x = 1 := by
  have hrew : (fun x : ℝ ↦ gaussianWeight x) =
      fun x : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by
    ext x; simp only [gaussianWeight_def, div_eq_inv_mul]; congr 2; ring
  rw [hrew, integral_const_mul, integral_gaussian (1 / 2 : ℝ),
    show Real.pi / (1 / 2 : ℝ) = 2 * Real.pi by ring,
    inv_mul_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne']

/-- Integrability of $x^k w(x)$ on $\mathbb{R}$. -/
theorem integrable_pow_mul_gaussianWeight (k : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ k * gaussianWeight x) := by
  have hk_gt : (-1 : ℝ) < (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
  refine ((integrable_rpow_mul_exp_neg_mul_sq (b := (1 / 2 : ℝ)) (by norm_num)
    (s := (k : ℝ)) hk_gt).const_mul (Real.sqrt (2 * Real.pi))⁻¹).congr
    (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [gaussianWeight_def, div_eq_mul_inv, Real.rpow_natCast]
  rw [show -(1 * 2⁻¹) * x ^ 2 = -(x ^ 2 * 2⁻¹) by ring]; ring

/-- Integrability of $p(x) w(x)$ on $\mathbb{R}$ for any real polynomial `p`. -/
theorem integrable_poly_mul_gaussianWeight (p : ℝ[X]) :
    Integrable (fun x : ℝ ↦ p.eval x * gaussianWeight x) := by
  have hsum : (fun x : ℝ ↦ p.eval x * gaussianWeight x) =
      fun x : ℝ ↦ ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * (x ^ k * gaussianWeight x) := by
    ext x; rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsum]
  exact integrable_finsetSum _ fun k _ ↦ (integrable_pow_mul_gaussianWeight k).const_mul _

private lemma hermite_derivative_succ (n : ℕ) :
    Polynomial.derivative (Polynomial.hermite (n + 1)) =
      Polynomial.C ((n + 1 : ℕ) : ℤ) * Polynomial.hermite n := by
  induction n with
  | zero => rw [Polynomial.hermite_one, Polynomial.derivative_X, Polynomial.hermite_zero]; simp
  | succ n ih =>
    rw [Polynomial.hermite_succ (n + 1), Polynomial.derivative_sub, Polynomial.derivative_mul,
      Polynomial.derivative_X, one_mul, ih, Polynomial.derivative_mul, Polynomial.derivative_C,
      zero_mul, zero_add, Polynomial.hermite_succ n]
    have hC : Polynomial.C (((n + 1 + 1 : ℕ) : ℤ)) =
        Polynomial.C ((n + 1 : ℕ) : ℤ) + 1 := by
      push_cast; rw [map_add, map_one]
    rw [hC]; ring

private lemma integral_hermite_succ_mul_poly (k : ℕ) (q : ℝ[X]) :
    ∫ x : ℝ, Polynomial.aeval x (Polynomial.hermite (k + 1)) * q.eval x * gaussianWeight x =
      ∫ x : ℝ, Polynomial.aeval x (Polynomial.hermite k) * (Polynomial.derivative q).eval x *
        gaussianWeight x := by
  let hkR : ℝ[X] := (Polynomial.hermite k).map (algebraMap ℤ ℝ)
  let F : ℝ → ℝ := fun x ↦ (hkR * q).eval x * gaussianWeight x
  let F' : ℝ → ℝ := fun x ↦
    (Polynomial.aeval x (Polynomial.hermite k) * (Polynomial.derivative q).eval x -
      Polynomial.aeval x (Polynomial.hermite (k + 1)) * q.eval x) * gaussianWeight x
  have hderiv : ∀ x : ℝ, HasDerivAt F (F' x) x := fun x ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ -(t ^ 2 / 2)) (-x) x := by
      convert ((hasDerivAt_pow 2 x).div_const 2).neg using 1; norm_num
    refine ((hkR * q).hasDerivAt x |>.mul
      (h1.exp.div_const (Real.sqrt (2 * Real.pi)))).congr_deriv ?_
    dsimp only [F', gaussianWeight, hkR]
    have haev (p : Polynomial ℤ) : Polynomial.aeval x p = (p.map (algebraMap ℤ ℝ)).eval x := by
      rw [Polynomial.aeval_def, Polynomial.eval_map]
    rw [haev (Polynomial.hermite (k + 1)), haev (Polynomial.hermite k),
      Polynomial.hermite_succ, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_X,
      Polynomial.derivative_mul, Polynomial.derivative_map]
    simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X]
    ring
  have hf' : Integrable F' := by
    let R : ℝ[X] := hkR * Polynomial.derivative q -
      ((Polynomial.hermite (k + 1)).map (algebraMap ℤ ℝ)) * q
    refine (integrable_poly_mul_gaussianWeight R).congr (Filter.Eventually.of_forall fun x ↦ ?_)
    simp [F', R, hkR, Polynomial.aeval_def, Polynomial.eval_map]
  have h0 := integral_eq_zero_of_hasDerivAt_of_integrable hderiv hf'
    (integrable_poly_mul_gaussianWeight (hkR * q))
  have h1 : Integrable (fun x : ℝ ↦
      Polynomial.aeval x (Polynomial.hermite k) * (Polynomial.derivative q).eval x *
        gaussianWeight x) :=
    (integrable_poly_mul_gaussianWeight (hkR * Polynomial.derivative q)).congr
      (Filter.Eventually.of_forall fun x ↦ by simp [hkR, Polynomial.aeval_def, Polynomial.eval_map])
  have h2 : Integrable (fun x : ℝ ↦
      Polynomial.aeval x (Polynomial.hermite (k + 1)) * q.eval x * gaussianWeight x) :=
    (integrable_poly_mul_gaussianWeight
      ((Polynomial.hermite (k + 1)).map (algebraMap ℤ ℝ) * q)).congr
      (Filter.Eventually.of_forall fun x ↦ by simp [Polynomial.aeval_def, Polynomial.eval_map])
  have hsplit : ∫ x : ℝ, F' x =
      (∫ x : ℝ, Polynomial.aeval x (Polynomial.hermite k) * (Polynomial.derivative q).eval x *
        gaussianWeight x) -
      (∫ x : ℝ, Polynomial.aeval x (Polynomial.hermite (k + 1)) * q.eval x * gaussianWeight x) := by
    rw [← integral_sub h1 h2]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by dsimp only [F']; ring)
  linarith

/-- Orthogonality of monic Hermite polynomials under the standard Gaussian weight (eq. (2.10)):
$\int_{\mathbb{R}} H_k(x) H_l(x) w(x)\,\mathrm{d}x = k! \, \delta_{k,l}$. -/
theorem hermite_orthogonality (k l : ℕ) :
    ∫ x : ℝ, Polynomial.aeval x (Polynomial.hermite k) *
        Polynomial.aeval x (Polynomial.hermite l) * gaussianWeight x =
      if k = l then (k.factorial : ℝ) else 0 := by
  induction k generalizing l with
  | zero =>
    cases l with
    | zero => simp [integral_gaussianWeight]
    | succ m =>
      have hcomm : (fun x : ℝ ↦ Polynomial.aeval x (Polynomial.hermite 0) *
          Polynomial.aeval x (Polynomial.hermite (m + 1)) * gaussianWeight x) =
        fun x : ℝ ↦ Polynomial.aeval x (Polynomial.hermite (m + 1)) * (1 : ℝ[X]).eval x *
          gaussianWeight x := funext fun x ↦ by simp
      rw [hcomm, integral_hermite_succ_mul_poly]; simp
  | succ k ih =>
    cases l with
    | zero =>
      have h1 : (fun x : ℝ ↦ Polynomial.aeval x (Polynomial.hermite (k + 1)) *
          Polynomial.aeval x (Polynomial.hermite 0) * gaussianWeight x) =
        fun x : ℝ ↦ Polynomial.aeval x (Polynomial.hermite (k + 1)) * (1 : ℝ[X]).eval x *
          gaussianWeight x := funext fun x ↦ by simp
      rw [h1, integral_hermite_succ_mul_poly]; simp
    | succ m =>
      have h1 : (fun x : ℝ ↦ Polynomial.aeval x (Polynomial.hermite (k + 1)) *
          Polynomial.aeval x (Polynomial.hermite (m + 1)) * gaussianWeight x) =
        fun x : ℝ ↦ Polynomial.aeval x (Polynomial.hermite (k + 1)) *
          ((Polynomial.hermite (m + 1)).map (algebraMap ℤ ℝ)).eval x * gaussianWeight x :=
        funext fun x ↦ by simp [Polynomial.aeval_def, Polynomial.eval_map]
      rw [h1, integral_hermite_succ_mul_poly]
      have h2 : (fun x : ℝ ↦ Polynomial.aeval x (Polynomial.hermite k) *
          (Polynomial.derivative
            ((Polynomial.hermite (m + 1)).map (algebraMap ℤ ℝ))).eval x * gaussianWeight x) =
        fun x : ℝ ↦ ((m + 1 : ℕ) : ℝ) * (Polynomial.aeval x (Polynomial.hermite k) *
          Polynomial.aeval x (Polynomial.hermite m) * gaussianWeight x) := by
        ext x
        rw [Polynomial.derivative_map, hermite_derivative_succ, Polynomial.map_mul,
          Polynomial.map_C, Polynomial.eval_mul, Polynomial.eval_C, eq_intCast,
          Int.cast_natCast]
        simp only [Polynomial.aeval_def, Polynomial.eval_map]; ring
      rw [h2, integral_const_mul, ih m]
      by_cases hkm : k = m
      · subst hkm; simp [Nat.factorial_succ]
      · simp [hkm]

private lemma hermite_shift_expansion (i : ℕ) (y s : ℝ) :
    Polynomial.aeval (y + s) (Polynomial.hermite i) =
      ∑ k ∈ Finset.range (i + 1),
        (i.choose k : ℝ) * s ^ (i - k) * Polynomial.aeval y (Polynomial.hermite k) := by
  have hrec (m : ℕ) (z : ℝ) : Polynomial.aeval z (Polynomial.hermite (m + 1)) =
      z * Polynomial.aeval z (Polynomial.hermite m) -
        (m : ℝ) * Polynomial.aeval z (Polynomial.hermite (m - 1)) := by
    cases m with
    | zero => simp
    | succ r =>
      rw [Polynomial.hermite_succ (r + 1), map_sub, map_mul, Polynomial.aeval_X,
        hermite_derivative_succ, map_mul, Polynomial.aeval_C]; simp
  induction i using Nat.strong_induction_on generalizing y with
  | ind i ih =>
    rcases i with _ | n
    · simp
    · have hterm1 : (∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * s ^ (n - k) *
          (y * Polynomial.aeval y (Polynomial.hermite k) -
            (k : ℝ) * Polynomial.aeval y (Polynomial.hermite (k - 1)))) =
        (∑ k ∈ Finset.range (n + 1),
          y * ((n.choose k : ℝ) * s ^ (n - k) * Polynomial.aeval y (Polynomial.hermite k))) -
        (n : ℝ) * Polynomial.aeval (y + s) (Polynomial.hermite (n - 1)) := by
        simp_rw [mul_sub]
        rw [Finset.sum_sub_distrib]
        congr 1
        · exact Finset.sum_congr rfl fun k _ ↦ by ring
        · cases n with
          | zero => simp
          | succ m =>
            rw [Nat.add_sub_cancel, ih m (by omega) y, Finset.sum_range_succ', Finset.mul_sum]
            simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero, Nat.add_sub_cancel]
            have hchoose_mul : ∀ a b : ℕ,
                (a + 1).choose (b + 1) * (b + 1) = (a + 1) * a.choose b := by
              intro a; induction a with
              | zero =>
                intro b; cases b with
                | zero => simp
                | succ b =>
                  simp [Nat.choose_eq_zero_of_lt (show 0 + 1 < b + 1 + 1 by omega),
                    Nat.choose_eq_zero_of_lt (show 0 < b + 1 by omega)]
              | succ a iha =>
                intro b; cases b with
                | zero => simp
                | succ b =>
                  rw [Nat.choose_succ_succ (a + 1) (b + 1)]
                  have h1 := iha (b + 1)
                  have h2 := iha b
                  have h3 : (a + 1).choose (b + 1) = a.choose b + a.choose (b + 1) :=
                    Nat.choose_succ_succ a b
                  calc ((a + 1).choose (b + 1) + (a + 1).choose (b + 1 + 1)) * (b + 1 + 1)
                    _ = (a + 1).choose (b + 1) * (b + 1) + (a + 1).choose (b + 1) +
                          (a + 1).choose (b + 1 + 1) * (b + 1 + 1) := by ring
                    _ = (a + 1) * (a.choose b + a.choose (b + 1)) +
                          (a + 1).choose (b + 1) := by rw [h1, h2]; ring
                    _ = (a + 1 + 1) * (a + 1).choose (b + 1) := by rw [← h3]; ring
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            have hch : ((m + 1).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) =
                ((m + 1 : ℕ) : ℝ) * (m.choose k : ℝ) := by
              exact_mod_cast hchoose_mul m k
            calc ((m + 1).choose (k + 1) : ℝ) * s ^ (m + 1 - (k + 1)) *
                  (((k + 1 : ℕ) : ℝ) * Polynomial.aeval y (Polynomial.hermite k))
              _ = (((m + 1).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ)) *
                    s ^ (m - k) * Polynomial.aeval y (Polynomial.hermite k) := by
                  rw [show m + 1 - (k + 1) = m - k by omega]; ring
              _ = ((m + 1 : ℕ) : ℝ) * ((m.choose k : ℝ) *
                    s ^ (m - k) * Polynomial.aeval y (Polynomial.hermite k)) := by
                  rw [hch]; ring
      have hsplit : Polynomial.aeval (y + s) (Polynomial.hermite (n + 1)) =
          ∑ k ∈ Finset.range (n + 1),
            (n.choose k : ℝ) * s ^ (n - k) * Polynomial.aeval y (Polynomial.hermite (k + 1)) +
          ∑ k ∈ Finset.range (n + 1),
            (n.choose k : ℝ) * s ^ (n + 1 - k) * Polynomial.aeval y (Polynomial.hermite k) := by
        rw [hrec n (y + s), ih n (Nat.lt_succ_self n) y, add_mul, Finset.mul_sum, Finset.mul_sum]
        have hterm2 : ∑ k ∈ Finset.range (n + 1),
            (n.choose k : ℝ) * s ^ (n + 1 - k) * Polynomial.aeval y (Polynomial.hermite k) =
            ∑ k ∈ Finset.range (n + 1),
              s * ((n.choose k : ℝ) * s ^ (n - k) * Polynomial.aeval y (Polynomial.hermite k)) := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          rw [show n + 1 - k = (n - k) + 1 by omega, pow_succ]; ring
        have hshift1 : (∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * s ^ (n - k) *
            (y * Polynomial.aeval y (Polynomial.hermite k) -
              (k : ℝ) * Polynomial.aeval y (Polynomial.hermite (k - 1)))) =
            ∑ k ∈ Finset.range (n + 1),
              (n.choose k : ℝ) * s ^ (n - k) * Polynomial.aeval y (Polynomial.hermite (k + 1)) :=
          Finset.sum_congr rfl fun k _ ↦ by rw [hrec k y]
        rw [← hshift1, hterm1, hterm2]; ring
      rw [hsplit]
      have hrhs_split : ∑ k ∈ Finset.range (n + 1 + 1),
          ((n + 1).choose k : ℝ) * s ^ (n + 1 - k) * Polynomial.aeval y (Polynomial.hermite k) =
          (∑ k ∈ Finset.range n, ((n + 1).choose (k + 1) : ℝ) * s ^ (n + 1 - (k + 1)) *
            Polynomial.aeval y (Polynomial.hermite (k + 1))) +
          Polynomial.aeval y (Polynomial.hermite (n + 1)) + s ^ (n + 1) := by
        rw [Finset.sum_range_succ', Finset.sum_range_succ]
        simp [Nat.choose_zero_right, Nat.choose_self]
      have hlhs1 : ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℝ) * s ^ (n - k) * Polynomial.aeval y (Polynomial.hermite (k + 1)) =
          (∑ k ∈ Finset.range n,
            (n.choose k : ℝ) * s ^ (n - k) * Polynomial.aeval y (Polynomial.hermite (k + 1))) +
          Polynomial.aeval y (Polynomial.hermite (n + 1)) := by
        rw [Finset.sum_range_succ]; simp [Nat.choose_self]
      have hlhs2 : ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℝ) * s ^ (n + 1 - k) * Polynomial.aeval y (Polynomial.hermite k) =
          (∑ k ∈ Finset.range n,
            (n.choose (k + 1) : ℝ) * s ^ (n + 1 - (k + 1)) *
              Polynomial.aeval y (Polynomial.hermite (k + 1))) + s ^ (n + 1) := by
        rw [Finset.sum_range_succ']; simp [Nat.choose_zero_right]
      rw [hrhs_split, hlhs1, hlhs2]
      have hcomb : (∑ k ∈ Finset.range n,
          (n.choose k : ℝ) * s ^ (n - k) * Polynomial.aeval y (Polynomial.hermite (k + 1))) +
          ∑ k ∈ Finset.range n, (n.choose (k + 1) : ℝ) * s ^ (n + 1 - (k + 1)) *
            Polynomial.aeval y (Polynomial.hermite (k + 1)) =
          ∑ k ∈ Finset.range n, ((n + 1).choose (k + 1) : ℝ) * s ^ (n + 1 - (k + 1)) *
            Polynomial.aeval y (Polynomial.hermite (k + 1)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk_lt : k < n := Finset.mem_range.mp hk
        rw [show n + 1 - (k + 1) = n - k by omega, Nat.choose_succ_succ, Nat.cast_add]; ring
      linarith

/-- Integrability of $x^k \mathrm{e}^{s x} w(x)$ on $\mathbb{R}$. -/
theorem integrable_pow_mul_exp_mul_gaussianWeight (k : ℕ) (s : ℝ) :
    Integrable (fun x : ℝ ↦ x ^ k * Real.exp (s * x) * gaussianWeight x) := by
  have hshift := ((MeasureTheory.measurePreserving_add_right (volume : Measure ℝ) (-s))
    |>.integrable_comp_emb
    (MeasurableEquiv.addRight (-s)).measurableEmbedding
    (g := fun y : ℝ ↦ (y + s) ^ k * gaussianWeight y)).mpr
    (by
      have hp : (fun y : ℝ ↦ (y + s) ^ k * gaussianWeight y) =
          fun y : ℝ ↦ ((Polynomial.X + Polynomial.C s) ^ k).eval y * gaussianWeight y :=
        funext fun y ↦ by simp
      rw [hp]; exact integrable_poly_mul_gaussianWeight _)
  refine (hshift.const_mul (Real.exp (s ^ 2 / 2))).congr
    (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [Function.comp_apply, gaussianWeight_def, neg_add_cancel_right, div_eq_mul_inv]
  have hexp : Real.exp (s ^ 2 * 2⁻¹) * Real.exp (-((x + -s) ^ 2 * 2⁻¹)) =
      Real.exp (s * x) * Real.exp (-(x ^ 2 * 2⁻¹)) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  rw [show Real.exp (s ^ 2 * 2⁻¹) * (x ^ k * (Real.exp (-((x + -s) ^ 2 * 2⁻¹)) *
        (Real.sqrt (2 * Real.pi))⁻¹)) =
      x ^ k * (Real.exp (s ^ 2 * 2⁻¹) * Real.exp (-((x + -s) ^ 2 * 2⁻¹))) *
        (Real.sqrt (2 * Real.pi))⁻¹ by ring, hexp]
  ring

/-- **Lemma 2.4** (`\label{lem:Hermite_average}`, eq. (2.11)):
$\int_{\mathbb{R}} H_i(x) \mathrm{e}^{s x} w(x)\,\mathrm{d}x = \mathrm{e}^{s^2 / 2} s^i$. -/
theorem hermite_exp_moment (i : ℕ) (s : ℝ) :
    ∫ x : ℝ, Polynomial.aeval x (Polynomial.hermite i) * Real.exp (s * x) * gaussianWeight x =
      Real.exp (s ^ 2 / 2) * s ^ i := by
  have hpt : (fun x : ℝ ↦
      Polynomial.aeval x (Polynomial.hermite i) * Real.exp (s * x) * gaussianWeight x) =
      fun x : ℝ ↦ Real.exp (s ^ 2 / 2) *
        (Polynomial.aeval ((x - s) + s) (Polynomial.hermite i) * gaussianWeight (x - s)) := by
    ext x; rw [sub_add_cancel]; simp only [gaussianWeight_def, div_eq_mul_inv]
    have hexp : Real.exp (s ^ 2 * 2⁻¹) * Real.exp (-((x - s) ^ 2 * 2⁻¹)) =
        Real.exp (s * x) * Real.exp (-(x ^ 2 * 2⁻¹)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [show Real.exp (s ^ 2 * 2⁻¹) * (Polynomial.aeval x (Polynomial.hermite i) *
          (Real.exp (-((x - s) ^ 2 * 2⁻¹)) * (Real.sqrt (2 * Real.pi))⁻¹)) =
        Polynomial.aeval x (Polynomial.hermite i) *
          (Real.exp (s ^ 2 * 2⁻¹) * Real.exp (-((x - s) ^ 2 * 2⁻¹))) *
          (Real.sqrt (2 * Real.pi))⁻¹ by ring, hexp]
    ring
  rw [hpt, integral_const_mul, MeasureTheory.integral_sub_right_eq_self
    (fun y : ℝ ↦ Polynomial.aeval (y + s) (Polynomial.hermite i) * gaussianWeight y) s]
  congr 1
  have hexp : (fun y : ℝ ↦ Polynomial.aeval (y + s) (Polynomial.hermite i) * gaussianWeight y) =
      fun y : ℝ ↦ ∑ k ∈ Finset.range (i + 1), ((i.choose k : ℝ) * s ^ (i - k)) *
        (Polynomial.aeval y (Polynomial.hermite k) * Polynomial.aeval y (Polynomial.hermite 0) *
          gaussianWeight y) := by
    ext y; rw [hermite_shift_expansion, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Polynomial.hermite_zero, map_one, mul_one]; ring
  have hint : ∀ k ∈ Finset.range (i + 1), Integrable (fun y : ℝ ↦
      Polynomial.aeval y (Polynomial.hermite k) * Polynomial.aeval y (Polynomial.hermite 0) *
        gaussianWeight y) := fun k _ ↦
    (integrable_poly_mul_gaussianWeight ((Polynomial.hermite k).map (algebraMap ℤ ℝ))).congr
      (Filter.Eventually.of_forall fun y ↦ by simp [Polynomial.aeval_def, Polynomial.eval_map])
  rw [hexp, integral_finsetSum _ fun k hk ↦ (hint k hk).const_mul _]
  simp_rw [integral_const_mul, hermite_orthogonality]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro k _ hk0; simp [hk0]
  · intro h0; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ i)) h0

/-! ### Lemma 2.5: Shifted squared Vandermonde determinant -/

private lemma prod_Ioi_shifted_sq_eq_det (n : ℕ) (a : ℝ) :
    (Matrix.of fun i j : Fin n ↦ ((j.1 : ℝ) + a) ^ (2 * i.1)).det =
      ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (((j.1 : ℝ) + a) ^ 2 - ((i.1 : ℝ) + a) ^ 2) := by
  have hmat : (Matrix.of fun i j : Fin n ↦ ((j.1 : ℝ) + a) ^ (2 * i.1)) =
      (Matrix.vandermonde fun i : Fin n ↦ ((i.1 : ℝ) + a) ^ 2).transpose := by
    ext i j; simp [Matrix.vandermonde_apply, pow_mul]
  rw [hmat, Matrix.det_transpose, Matrix.det_vandermonde]

private lemma prod_range_nat_sub_eq_factorial (m : ℕ) :
    (∏ i ∈ Finset.range m, ((m : ℝ) - (i : ℝ))) = (m.factorial : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ', Nat.factorial_succ]
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, sub_zero, add_sub_add_right_eq_sub, ih]
    push_cast; ring

private lemma prod_range_add_eq_Gamma_div (m : ℕ) {z : ℝ} (hz : 0 < z) :
    (∏ k ∈ Finset.range m, (z + (k : ℝ))) = Real.Gamma (z + (m : ℝ)) / Real.Gamma z := by
  induction m with
  | zero => simp [div_self (Real.Gamma_pos_of_pos hz).ne']
  | succ m ih =>
    have hzm : z + (m : ℝ) ≠ 0 := by positivity
    rw [Finset.prod_range_succ, ih, Nat.cast_add, Nat.cast_one, ← add_assoc,
      Real.Gamma_add_one hzm]
    field_simp [hzm]

/-- **Lemma 2.5** (`\label{lem:shifted_Vandermonde}`, eq. (2.13), real specialization):
for `0 < a`, $\det_{0 \le i,j \le n-1} (j + a)^{2i}$ evaluates in closed form via the real Barnes
$G$-function. -/
theorem det_shifted_sq_vandermonde_of_real (n : ℕ) {a : ℝ} (ha : 0 < a) :
    (Matrix.of fun i j : Fin n ↦ ((j.1 : ℝ) + a) ^ (2 * i.1)).det =
      2 ^ (((n : ℝ) - 1) * ((n : ℝ) + 2 * a - 1)) / Real.pi ^ (((n : ℝ) - 1) / 2) *
        Real.barnesG ((n : ℝ) + 1) *
        (Real.barnesG ((n : ℝ) + a) * Real.barnesG ((n : ℝ) + a + 1 / 2) *
          Real.barnesG (1 + 2 * a) /
          (Real.barnesG (1 + a) * Real.barnesG (3 / 2 + a) * Real.barnesG ((n : ℝ) + 2 * a))) := by
  rw [prod_Ioi_shifted_sq_eq_det]
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have h2 : (0 : ℝ) < 2 := two_pos
  induction n with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty, Nat.cast_zero, zero_sub, zero_add]
    have hG_a : Real.barnesG (1 + a) = Real.Gamma a * Real.barnesG a := by
      rw [add_comm, Real.barnesG_add_one ha.ne']
    have hG_ah : Real.barnesG (3 / 2 + a) = Real.Gamma (a + 1 / 2) * Real.barnesG (a + 1 / 2) := by
      rw [show (3 / 2 : ℝ) + a = (a + 1 / 2) + 1 by ring, Real.barnesG_add_one (by linarith)]
    have hG_2a : Real.barnesG (1 + 2 * a) = Real.Gamma (2 * a) * Real.barnesG (2 * a) := by
      rw [add_comm, Real.barnesG_add_one (by linarith)]
    have hpi_half : Real.pi ^ ((-1 : ℝ) / 2) = (Real.sqrt Real.pi)⁻¹ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hpi.le]; congr 1; norm_num
    have h2_pow : (2 : ℝ) ^ ((-1 : ℝ) * (2 * a - 1)) = (2 : ℝ) ^ (1 - 2 * a) := by
      congr 1; ring
    have hG_ne : Real.barnesG a * Real.barnesG (a + 1 / 2) * Real.barnesG (2 * a) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (Real.barnesG_ne_zero_of_pos ha)
        (Real.barnesG_ne_zero_of_pos (by linarith))) (Real.barnesG_ne_zero_of_pos (by linarith))
    have hGam2_ne : Real.Gamma (2 * a) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have h2_ne : (2 : ℝ) ^ (1 - 2 * a) ≠ 0 := (Real.rpow_pos_of_pos h2 _).ne'
    have hsq_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr hpi).ne'
    rw [hG_a, hG_ah, hG_2a, hpi_half, h2_pow, Real.barnesG_one, mul_one]
    have hfrac : Real.barnesG a * Real.barnesG (a + 1 / 2) *
          (Real.Gamma (2 * a) * Real.barnesG (2 * a)) /
          (Real.Gamma a * Real.barnesG a * (Real.Gamma (a + 1 / 2) * Real.barnesG (a + 1 / 2)) *
            Real.barnesG (2 * a)) =
        Real.Gamma (2 * a) / (Real.Gamma a * Real.Gamma (a + 1 / 2)) := by
      rw [show Real.barnesG a * Real.barnesG (a + 1 / 2) *
            (Real.Gamma (2 * a) * Real.barnesG (2 * a)) =
          Real.Gamma (2 * a) * (Real.barnesG a * Real.barnesG (a + 1 / 2) * Real.barnesG (2 * a))
          by ring,
        show Real.Gamma a * Real.barnesG a *
            (Real.Gamma (a + 1 / 2) * Real.barnesG (a + 1 / 2)) * Real.barnesG (2 * a) =
          (Real.Gamma a * Real.Gamma (a + 1 / 2)) *
            (Real.barnesG a * Real.barnesG (a + 1 / 2) * Real.barnesG (2 * a)) by ring,
        mul_div_mul_right _ _ hG_ne]
    rw [hfrac, Real.Gamma_mul_Gamma_add_half a]
    field_simp [hGam2_ne, h2_ne, hsq_ne]
  | succ m ih =>
    rw [Fin.prod_univ_castSucc]
    have hlast : ∏ j ∈ Finset.Ioi (Fin.last m),
        (((j.1 : ℝ) + a) ^ 2 - (((Fin.last m).1 : ℝ) + a) ^ 2) = 1 :=
      Finset.prod_eq_one fun j hj ↦ absurd (Finset.mem_Ioi.mp hj) (not_lt.mpr (Fin.le_last j))
    have hcast : ∀ i : Fin m, (∏ j ∈ Finset.Ioi i.castSucc,
        (((j.1 : ℝ) + a) ^ 2 - ((i.castSucc.1 : ℝ) + a) ^ 2)) =
        (∏ j ∈ Finset.Ioi i, (((j.1 : ℝ) + a) ^ 2 - ((i.1 : ℝ) + a) ^ 2)) *
          (((m : ℝ) + a) ^ 2 - ((i.1 : ℝ) + a) ^ 2) := by
      intro i
      have hioi : Finset.Ioi i.castSucc =
          (Finset.Ioi i).map ⟨Fin.castSucc, Fin.castSucc_injective m⟩ ∪ {Fin.last m} := by
        ext j; simp only [Finset.mem_Ioi, Finset.mem_union, Finset.mem_map,
          Function.Embedding.coeFn_mk, Finset.mem_singleton, Fin.lt_def, Fin.val_castSucc]
        exact ⟨fun hj ↦ (Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp j.2)).elim
          (fun hjm ↦ Or.inl ⟨⟨j.1, hjm⟩, hj, rfl⟩) (fun hjm ↦ Or.inr (Fin.ext hjm)),
          by rintro (⟨k, hk, rfl⟩ | rfl); exacts [hk, i.2]⟩
      have hdisj : Disjoint ((Finset.Ioi i).map ⟨Fin.castSucc, Fin.castSucc_injective m⟩)
          {Fin.last m} := by
        rw [Finset.disjoint_singleton_right, Finset.mem_map]
        rintro ⟨k, _, hk⟩; have hv := congrArg Fin.val hk; simp at hv; omega
      rw [hioi, Finset.prod_union hdisj, Finset.prod_map, Finset.prod_singleton]; simp
    simp_rw [hcast]
    rw [hlast, mul_one, Finset.prod_mul_distrib, ih]
    have htail : (∏ i : Fin m, (((m : ℝ) + a) ^ 2 - ((i.1 : ℝ) + a) ^ 2)) =
        (m.factorial : ℝ) *
          (Real.Gamma ((m : ℝ) + 2 * a + (m : ℝ)) / Real.Gamma ((m : ℝ) + 2 * a)) := by
      simp_rw [show ∀ i : Fin m, (((m : ℝ) + a) ^ 2 - ((i.1 : ℝ) + a) ^ 2) =
        ((m : ℝ) - (i.1 : ℝ)) * (((m : ℝ) + 2 * a) + (i.1 : ℝ)) from fun _ ↦ by ring]
      rw [Finset.prod_mul_distrib, Fin.prod_univ_eq_prod_range (fun i : ℕ ↦ (m : ℝ) - (i : ℝ)) m,
        Fin.prod_univ_eq_prod_range (fun i : ℕ ↦ ((m : ℝ) + 2 * a) + (i : ℝ)) m,
        prod_range_nat_sub_eq_factorial, prod_range_add_eq_Gamma_div m (by positivity)]
    rw [htail]
    have hm1 : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
    have hGm1 : Real.barnesG (((m + 1 : ℕ) : ℝ) + 1) =
        (m.factorial : ℝ) * Real.barnesG ((m : ℝ) + 1) := by
      rw [hm1, add_assoc, add_comm (1 : ℝ) 1, ← add_assoc,
        Real.barnesG_add_one (by positivity), Real.Gamma_nat_eq_factorial]
    have hGma : Real.barnesG (((m + 1 : ℕ) : ℝ) + a) =
        Real.Gamma ((m : ℝ) + a) * Real.barnesG ((m : ℝ) + a) := by
      rw [hm1, show (m : ℝ) + 1 + a = ((m : ℝ) + a) + 1 by ring,
        Real.barnesG_add_one (by positivity)]
    have hGmah : Real.barnesG (((m + 1 : ℕ) : ℝ) + a + 1 / 2) =
        Real.Gamma ((m : ℝ) + a + 1 / 2) * Real.barnesG ((m : ℝ) + a + 1 / 2) := by
      rw [hm1, show (m : ℝ) + 1 + a + 1 / 2 = ((m : ℝ) + a + 1 / 2) + 1 by ring,
        Real.barnesG_add_one (by positivity)]
    have hGm2a : Real.barnesG (((m + 1 : ℕ) : ℝ) + 2 * a) =
        Real.Gamma ((m : ℝ) + 2 * a) * Real.barnesG ((m : ℝ) + 2 * a) := by
      rw [hm1, show (m : ℝ) + 1 + 2 * a = ((m : ℝ) + 2 * a) + 1 by ring,
        Real.barnesG_add_one (by positivity)]
    have hdup := Real.Gamma_mul_Gamma_add_half ((m : ℝ) + a)
    rw [show 2 * ((m : ℝ) + a) = (m : ℝ) + 2 * a + (m : ℝ) by ring] at hdup
    have h2split : (2 : ℝ) ^ ((((m + 1 : ℕ) : ℝ) - 1) * (((m + 1 : ℕ) : ℝ) + 2 * a - 1)) =
        (2 : ℝ) ^ (((m : ℝ) - 1) * ((m : ℝ) + 2 * a - 1)) *
          ((2 : ℝ) ^ (1 - ((m : ℝ) + 2 * a + (m : ℝ))))⁻¹ := by
      rw [hm1, ← Real.rpow_neg h2.le, ← Real.rpow_add h2]; congr 1; ring
    have hpisplit : Real.pi ^ ((((m + 1 : ℕ) : ℝ) - 1) / 2) =
        Real.pi ^ (((m : ℝ) - 1) / 2) * Real.sqrt Real.pi := by
      rw [hm1, Real.sqrt_eq_rpow, ← Real.rpow_add hpi]; congr 1; ring
    rw [hGm1, hGma, hGmah, hGm2a, h2split, hpisplit]
    set P2 := (2 : ℝ) ^ (((m : ℝ) - 1) * ((m : ℝ) + 2 * a - 1))
    set R2 := (2 : ℝ) ^ (1 - ((m : ℝ) + 2 * a + (m : ℝ)))
    set Ppi := Real.pi ^ (((m : ℝ) - 1) / 2)
    set G1 := Real.barnesG ((m : ℝ) + 1)
    set Ga := Real.barnesG ((m : ℝ) + a)
    set Gah := Real.barnesG ((m : ℝ) + a + 1 / 2)
    set G12a := Real.barnesG (1 + 2 * a)
    set G1a := Real.barnesG (1 + a)
    set G32a := Real.barnesG (3 / 2 + a)
    set Gm2a := Real.barnesG ((m : ℝ) + 2 * a)
    set Gama := Real.Gamma ((m : ℝ) + a)
    set Gamah := Real.Gamma ((m : ℝ) + a + 1 / 2)
    set Gam2 := Real.Gamma ((m : ℝ) + 2 * a + (m : ℝ))
    set Gam0 := Real.Gamma ((m : ℝ) + 2 * a)
    have hR2_ne : R2 ≠ 0 := (Real.rpow_pos_of_pos h2 _).ne'
    have hsq_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr hpi).ne'
    have hGam0_ne : Gam0 ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
    calc P2 / Ppi * G1 * (Ga * Gah * G12a / (G1a * G32a * Gm2a)) *
          ((m.factorial : ℝ) * (Gam2 / Gam0))
      _ = P2 / Ppi * ((m.factorial : ℝ) * G1) *
            ((Ga * Gah * G12a * (R2⁻¹ / Real.sqrt Real.pi *
              (Gam2 * R2 * Real.sqrt Real.pi / Gam0))) / (G1a * G32a * Gm2a)) := by
          have hcancel : R2⁻¹ / Real.sqrt Real.pi * (Gam2 * R2 * Real.sqrt Real.pi / Gam0) =
              Gam2 / Gam0 := by field_simp [hR2_ne, hsq_ne, hGam0_ne]
          rw [hcancel]; ring
      _ = (P2 * R2⁻¹) / (Ppi * Real.sqrt Real.pi) * ((m.factorial : ℝ) * G1) *
            ((Ga * Gah * G12a * (Gam2 * R2 * Real.sqrt Real.pi / Gam0)) /
              (G1a * G32a * Gm2a)) := by ring
      _ = (P2 * R2⁻¹) / (Ppi * Real.sqrt Real.pi) * ((m.factorial : ℝ) * G1) *
            ((Gama * Ga) * (Gamah * Gah) * G12a / (G1a * G32a * (Gam0 * Gm2a))) := by
          congr 1; rw [← hdup]
          rw [show Ga * Gah * G12a * (Gama * Gamah / Gam0) =
            ((Gama * Ga) * (Gamah * Gah) * G12a) / Gam0 by ring, div_div]
          congr 1; ring

private lemma differentiable_det_shifted_sq (n : ℕ) :
    Differentiable ℂ (fun a : ℂ ↦
      (Matrix.of fun i j : Fin n ↦ ((j.1 : ℂ) + a) ^ (2 * i.1)).det) := by
  have heq : (fun a : ℂ ↦ (Matrix.of fun i j : Fin n ↦ ((j.1 : ℂ) + a) ^ (2 * i.1)).det) =
      fun a : ℂ ↦ ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℂ) *
        ∏ i : Fin n, (((i.1 : ℂ) + a) ^ (2 * (σ i).1)) := by
    ext a
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp only [Units.smul_def, zsmul_eq_mul, Matrix.of_apply]
  rw [heq]
  fun_prop

/-- **Lemma 2.5** (`\label{lem:shifted_Vandermonde}`, eq. (2.13), cleared-denominator entire
identity): for all `n : ℕ` and `a : ℂ`, clearing denominators of the shifted squared Vandermonde
identity yields an unconditional equality of entire functions of `a`. -/
theorem det_shifted_sq_vandermonde_cleared (n : ℕ) (a : ℂ) :
    (Real.pi : ℂ) ^ (((n : ℂ) - 1) / 2) *
        (AutomorphicForm.barnesG (1 + a) * AutomorphicForm.barnesG (3 / 2 + a) *
          AutomorphicForm.barnesG ((n : ℂ) + 2 * a)) *
        (Matrix.of fun i j : Fin n ↦ ((j.1 : ℂ) + a) ^ (2 * i.1)).det =
      (2 : ℂ) ^ (((n : ℂ) - 1) * ((n : ℂ) + 2 * a - 1)) *
        AutomorphicForm.barnesG ((n : ℂ) + 1) *
        (AutomorphicForm.barnesG ((n : ℂ) + a) *
          AutomorphicForm.barnesG ((n : ℂ) + a + 1 / 2) *
          AutomorphicForm.barnesG (1 + 2 * a)) := by
  let f : ℂ → ℂ := fun z ↦
    (Real.pi : ℂ) ^ (((n : ℂ) - 1) / 2) *
      (AutomorphicForm.barnesG (1 + z) * AutomorphicForm.barnesG (3 / 2 + z) *
        AutomorphicForm.barnesG ((n : ℂ) + 2 * z)) *
      (Matrix.of fun i j : Fin n ↦ ((j.1 : ℂ) + z) ^ (2 * i.1)).det
  let g : ℂ → ℂ := fun z ↦
    (2 : ℂ) ^ (((n : ℂ) - 1) * ((n : ℂ) + 2 * z - 1)) *
      AutomorphicForm.barnesG ((n : ℂ) + 1) *
      (AutomorphicForm.barnesG ((n : ℂ) + z) *
        AutomorphicForm.barnesG ((n : ℂ) + z + 1 / 2) *
        AutomorphicForm.barnesG (1 + 2 * z))
  have hf_diff : Differentiable ℂ f := by
    have h1 : Differentiable ℂ (fun z : ℂ ↦ AutomorphicForm.barnesG (1 + z)) :=
      AutomorphicForm.differentiable_barnesG.comp ((differentiable_const 1).add differentiable_id)
    have h2 : Differentiable ℂ (fun z : ℂ ↦ AutomorphicForm.barnesG (3 / 2 + z)) :=
      AutomorphicForm.differentiable_barnesG.comp
        ((differentiable_const _).add differentiable_id)
    have h3 : Differentiable ℂ (fun z : ℂ ↦ AutomorphicForm.barnesG ((n : ℂ) + 2 * z)) :=
      AutomorphicForm.differentiable_barnesG.comp
        ((differentiable_const _).add ((differentiable_const 2).mul differentiable_id))
    exact ((differentiable_const _).mul ((h1.mul h2).mul h3)).mul
      (differentiable_det_shifted_sq n)
  have hg_diff : Differentiable ℂ g := by
    have hpow : (fun z : ℂ ↦ (2 : ℂ) ^ (((n : ℂ) - 1) * ((n : ℂ) + 2 * z - 1))) =
        fun z : ℂ ↦ Complex.exp (Complex.log 2 * (((n : ℂ) - 1) * ((n : ℂ) + 2 * z - 1))) :=
      funext fun z ↦ Complex.cpow_def_of_ne_zero (by norm_num) _
    have hp : Differentiable ℂ
        (fun z : ℂ ↦ (2 : ℂ) ^ (((n : ℂ) - 1) * ((n : ℂ) + 2 * z - 1))) := by
      rw [hpow]
      exact Complex.differentiable_exp.comp ((differentiable_const _).mul
        ((differentiable_const _).mul (((differentiable_const _).add
          ((differentiable_const 2).mul differentiable_id)).sub (differentiable_const _))))
    have h1 : Differentiable ℂ (fun z : ℂ ↦ AutomorphicForm.barnesG ((n : ℂ) + z)) :=
      AutomorphicForm.differentiable_barnesG.comp ((differentiable_const _).add differentiable_id)
    have h2 : Differentiable ℂ (fun z : ℂ ↦ AutomorphicForm.barnesG ((n : ℂ) + z + 1 / 2)) :=
      AutomorphicForm.differentiable_barnesG.comp
        (((differentiable_const _).add differentiable_id).add (differentiable_const _))
    have h3 : Differentiable ℂ (fun z : ℂ ↦ AutomorphicForm.barnesG (1 + 2 * z)) :=
      AutomorphicForm.differentiable_barnesG.comp
        ((differentiable_const _).add ((differentiable_const 2).mul differentiable_id))
    exact (hp.mul (differentiable_const _)).mul ((h1.mul h2).mul h3)
  have hreal (r : ℝ) (hr : 0 < r) : f (r : ℂ) = g (r : ℂ) := by
    have hrr := det_shifted_sq_vandermonde_of_real n hr
    have hpi0 : Real.pi ^ (((n : ℝ) - 1) / 2) ≠ 0 :=
      (Real.rpow_pos_of_pos Real.pi_pos _).ne'
    have hG1 : Real.barnesG (1 + r) ≠ 0 := Real.barnesG_ne_zero_of_pos (by positivity)
    have hG32 : Real.barnesG (3 / 2 + r) ≠ 0 := Real.barnesG_ne_zero_of_pos (by positivity)
    have hGn2r : Real.barnesG ((n : ℝ) + 2 * r) ≠ 0 :=
      Real.barnesG_ne_zero_of_pos (by positivity)
    have hcleared : Real.pi ^ (((n : ℝ) - 1) / 2) *
          (Real.barnesG (1 + r) * Real.barnesG (3 / 2 + r) * Real.barnesG ((n : ℝ) + 2 * r)) *
          (Matrix.of fun i j : Fin n ↦ ((j.1 : ℝ) + r) ^ (2 * i.1)).det =
        (2 : ℝ) ^ (((n : ℝ) - 1) * ((n : ℝ) + 2 * r - 1)) *
          Real.barnesG ((n : ℝ) + 1) *
          (Real.barnesG ((n : ℝ) + r) * Real.barnesG ((n : ℝ) + r + 1 / 2) *
            Real.barnesG (1 + 2 * r)) := by
      rw [hrr]
      set P := Real.pi ^ (((n : ℝ) - 1) / 2)
      set D := Real.barnesG (1 + r) * Real.barnesG (3 / 2 + r) * Real.barnesG ((n : ℝ) + 2 * r)
      have hD : D ≠ 0 := mul_ne_zero (mul_ne_zero hG1 hG32) hGn2r
      field_simp [hpi0, hD]
    have hcast := congrArg (Complex.ofReal : ℝ → ℂ) hcleared
    have hdet_c : (((Matrix.of fun i j : Fin n ↦ ((j.1 : ℝ) + r) ^ (2 * i.1)).det : ℝ) : ℂ) =
        (Matrix.of fun i j : Fin n ↦ ((j.1 : ℂ) + (r : ℂ)) ^ (2 * i.1)).det := by
      have hm := RingHom.map_det Complex.ofRealHom
        (Matrix.of fun i j : Fin n ↦ ((j.1 : ℝ) + r) ^ (2 * i.1))
      convert hm using 2
      ext i j; simp
    have hpi_c : ((Real.pi ^ (((n : ℝ) - 1) / 2) : ℝ) : ℂ) =
        (Real.pi : ℂ) ^ (((n : ℂ) - 1) / 2) := by
      rw [Complex.ofReal_cpow Real.pi_pos.le]; push_cast; rfl
    have h2_c : (((2 : ℝ) ^ (((n : ℝ) - 1) * ((n : ℝ) + 2 * r - 1)) : ℝ) : ℂ) =
        (2 : ℂ) ^ (((n : ℂ) - 1) * ((n : ℂ) + 2 * (r : ℂ) - 1)) := by
      rw [Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 2)]; push_cast; rfl
    dsimp only [f, g]
    simp only [Complex.ofReal_mul] at hcast
    rw [hpi_c, h2_c, hdet_c] at hcast
    simp only [Real.ofReal_barnesG] at hcast
    push_cast at hcast
    exact hcast
  have hfreq : ∃ᶠ (z : ℂ) in nhdsWithin (1 : ℂ) {(1 : ℂ)}ᶜ, f z = g z := by
    rw [Filter.frequently_iff]
    intro U hU
    obtain ⟨ε, hε, hε_sub⟩ := Metric.mem_nhdsWithin_iff.mp hU
    set δ : ℝ := min (ε / 2) 1
    have hδ_pos : 0 < δ := lt_min (half_pos hε) one_pos
    have hδ_lt : δ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
    refine ⟨((1 + δ : ℝ) : ℂ), hε_sub ⟨?_, ?_⟩, hreal (1 + δ) (by linarith)⟩
    · rw [Metric.mem_ball, Complex.dist_eq,
        show ((1 + δ : ℝ) : ℂ) - 1 = (δ : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_of_nonneg hδ_pos.le]
      exact hδ_lt
    · simp [Set.mem_compl_iff, Set.mem_singleton_iff, hδ_pos.ne']
  exact (hf_diff.differentiableOn.analyticOnNhd isOpen_univ).eqOn_of_preconnected_of_frequently_eq
    (hg_diff.differentiableOn.analyticOnNhd isOpen_univ) isPreconnected_univ (Set.mem_univ 1)
    hfreq (Set.mem_univ a)

/-- **Lemma 2.5** (`\label{lem:shifted_Vandermonde}`, eq. (2.13)):
for all `a : ℂ` away from the denominator poles of $\mathsf{G}(1+a)$, $\mathsf{G}(\frac{3}{2}+a)$,
and $\mathsf{G}(n+2a)$, $\det_{0 \le i,j \le n-1} (j + a)^{2i}$ evaluates in closed form via the
complex Barnes $G$-function. -/
theorem det_shifted_sq_vandermonde (n : ℕ) {a : ℂ}
    (ha1 : ∀ k : ℕ, 1 + a ≠ -(k : ℂ))
    (ha32 : ∀ k : ℕ, 3 / 2 + a ≠ -(k : ℂ))
    (ha2a : ∀ k : ℕ, (n : ℂ) + 2 * a ≠ -(k : ℂ)) :
    (Matrix.of fun i j : Fin n ↦ ((j.1 : ℂ) + a) ^ (2 * i.1)).det =
      (2 : ℂ) ^ (((n : ℂ) - 1) * ((n : ℂ) + 2 * a - 1)) /
          (Real.pi : ℂ) ^ (((n : ℂ) - 1) / 2) *
        AutomorphicForm.barnesG ((n : ℂ) + 1) *
        (AutomorphicForm.barnesG ((n : ℂ) + a) *
          AutomorphicForm.barnesG ((n : ℂ) + a + 1 / 2) *
          AutomorphicForm.barnesG (1 + 2 * a) /
          (AutomorphicForm.barnesG (1 + a) * AutomorphicForm.barnesG (3 / 2 + a) *
            AutomorphicForm.barnesG ((n : ℂ) + 2 * a))) := by
  have hcleared := det_shifted_sq_vandermonde_cleared n a
  have hpi_ne : (Real.pi : ℂ) ^ (((n : ℂ) - 1) / 2) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
  have hG1 : AutomorphicForm.barnesG (1 + a) ≠ 0 := fun h ↦ by
    obtain ⟨k, hk⟩ := (AutomorphicForm.barnesG_eq_zero_iff _).mp h
    exact ha1 k hk
  have hG32 : AutomorphicForm.barnesG (3 / 2 + a) ≠ 0 := fun h ↦ by
    obtain ⟨k, hk⟩ := (AutomorphicForm.barnesG_eq_zero_iff _).mp h
    exact ha32 k hk
  have hGn2a : AutomorphicForm.barnesG ((n : ℂ) + 2 * a) ≠ 0 := fun h ↦ by
    obtain ⟨k, hk⟩ := (AutomorphicForm.barnesG_eq_zero_iff _).mp h
    exact ha2a k hk
  have hden_ne : (Real.pi : ℂ) ^ (((n : ℂ) - 1) / 2) *
      (AutomorphicForm.barnesG (1 + a) * AutomorphicForm.barnesG (3 / 2 + a) *
        AutomorphicForm.barnesG ((n : ℂ) + 2 * a)) ≠ 0 :=
    mul_ne_zero hpi_ne (mul_ne_zero (mul_ne_zero hG1 hG32) hGn2a)
  apply mul_left_cancel₀ hden_ne
  rw [hcleared]
  set P := (Real.pi : ℂ) ^ (((n : ℂ) - 1) / 2)
  set D := AutomorphicForm.barnesG (1 + a) * AutomorphicForm.barnesG (3 / 2 + a) *
    AutomorphicForm.barnesG ((n : ℂ) + 2 * a)
  have hD : D ≠ 0 := mul_ne_zero (mul_ne_zero hG1 hG32) hGn2a
  field_simp [hpi_ne, hD]

/-- Non-vacuity witness for `det_shifted_sq_vandermonde` on non-real complex input ($n = 2$,
$a = \mathrm{i}$). -/
theorem det_shifted_sq_vandermonde_complex_nonvacuity :
    (Matrix.of fun i j : Fin 2 ↦ ((j.1 : ℂ) + Complex.I) ^ (2 * i.1)).det =
      (2 : ℂ) ^ (((2 : ℂ) - 1) * ((2 : ℂ) + 2 * Complex.I - 1)) /
          (Real.pi : ℂ) ^ (((2 : ℂ) - 1) / 2) *
        AutomorphicForm.barnesG ((2 : ℂ) + 1) *
        (AutomorphicForm.barnesG ((2 : ℂ) + Complex.I) *
          AutomorphicForm.barnesG ((2 : ℂ) + Complex.I + 1 / 2) *
          AutomorphicForm.barnesG (1 + 2 * Complex.I) /
          (AutomorphicForm.barnesG (1 + Complex.I) *
            AutomorphicForm.barnesG (3 / 2 + Complex.I) *
            AutomorphicForm.barnesG ((2 : ℂ) + 2 * Complex.I))) ∧
      (Matrix.of fun i j : Fin 2 ↦ ((j.1 : ℂ) + Complex.I) ^ (2 * i.1)).det ≠ 0 := by
  have ha1 : ∀ k : ℕ, 1 + Complex.I ≠ -(k : ℂ) := fun k h ↦ by
    have him := congrArg Complex.im h; simp at him
  have ha32 : ∀ k : ℕ, 3 / 2 + Complex.I ≠ -(k : ℂ) := fun k h ↦ by
    have him := congrArg Complex.im h; simp at him
  have ha2a : ∀ k : ℕ, ((2 : ℕ) : ℂ) + 2 * Complex.I ≠ -(k : ℂ) := fun k h ↦ by
    have him := congrArg Complex.im h; simp at him
  refine ⟨?_, ?_⟩
  · simpa using det_shifted_sq_vandermonde 2 ha1 ha32 ha2a
  · rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one,
      zero_add, mul_zero, pow_zero, mul_one]
    intro h0
    have hre := congrArg Complex.re h0
    norm_num [sq, Complex.I_sq] at hre

/-! ### Proposition 2.6: Gaussian Sklyanin--Whittaker integrals -/

private lemma hermite_eval_subseq (φ : ℕ → ℕ) (hφ_mono : StrictMono φ)
    (hφ_parity : ∀ k m : ℕ, Even (φ k + m) → ∃ a : ℕ, m = φ a) (k : ℕ) (x : ℝ) :
    Polynomial.aeval x (Polynomial.hermite (φ k)) =
      ∑ a ∈ Finset.range (k + 1), ((Polynomial.hermite (φ k)).coeff (φ a) : ℝ) * x ^ (φ a) := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, Polynomial.natDegree_hermite]
  have hzero : ∀ m ∈ Finset.range (φ k + 1), m ∉ (Finset.range (k + 1)).image φ →
      algebraMap ℤ ℝ ((Polynomial.hermite (φ k)).coeff m) * x ^ m = 0 := by
    intro m hm hnot
    by_cases hpar : Even (φ k + m)
    · obtain ⟨a, rfl⟩ := hφ_parity k m hpar
      have hm_lt : φ a < φ k + 1 := Finset.mem_range.mp hm
      have ha_lt : a < k + 1 := by
        by_contra hge; push Not at hge
        have hlt : φ k < φ a := hφ_mono (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hge)
        omega
      exact absurd (Finset.mem_image.mpr ⟨a, Finset.mem_range.mpr ha_lt, rfl⟩) hnot
    · rw [Polynomial.coeff_hermite_of_odd_add (Nat.not_even_iff_odd.mp hpar), map_zero, zero_mul]
  rw [← Finset.sum_subset (fun m hm ↦ by
      rcases Finset.mem_image.mp hm with ⟨a, ha, rfl⟩
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le
        (hφ_mono.monotone (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha))))) hzero,
    Finset.sum_image (fun a _ b _ h ↦ hφ_mono.injective h)]
  exact Finset.sum_congr rfl fun a _ ↦ by simp

private lemma det_hermite_integral_eq {n : ℕ} (φ : ℕ → ℕ) (hφ_mono : StrictMono φ)
    (hφ_parity : ∀ k m : ℕ, Even (φ k + m) → ∃ a : ℕ, m = φ a)
    {g : Fin n → ℝ → ℝ} (hint : ∀ a j : Fin n, Integrable (fun x : ℝ ↦ x ^ (φ a.1) * g j x)) :
    (Matrix.of fun i j : Fin n ↦
        ∫ x : ℝ, Polynomial.aeval x (Polynomial.hermite (φ i.1)) * g j x).det =
      (Matrix.of fun i j : Fin n ↦ ∫ x : ℝ, x ^ (φ i.1) * g j x).det := by
  let L : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i a ↦ ((Polynomial.hermite (φ i.1)).coeff (φ a.1) : ℝ)
  let M : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun a j ↦ ∫ x : ℝ, x ^ (φ a.1) * g j x
  have hmat : (Matrix.of fun i j : Fin n ↦
        ∫ x : ℝ, Polynomial.aeval x (Polynomial.hermite (φ i.1)) * g j x) = L * M := by
    ext i j; simp only [Matrix.of_apply, Matrix.mul_apply, L, M]
    have hexp : (fun x : ℝ ↦ Polynomial.aeval x (Polynomial.hermite (φ i.1)) * g j x) =
        fun x : ℝ ↦ ∑ a : Fin n,
          ((Polynomial.hermite (φ i.1)).coeff (φ a.1) : ℝ) * (x ^ (φ a.1) * g j x) := by
      ext x; rw [hermite_eval_subseq φ hφ_mono hφ_parity, Finset.sum_mul]
      have htrunc : ∀ a ∈ Finset.range n, a ∉ Finset.range (i.1 + 1) →
          ((Polynomial.hermite (φ i.1)).coeff (φ a) : ℝ) * x ^ (φ a) * g j x = 0 := by
        intro a _ hnot
        have hlt : i.1 < a := by simp only [Finset.mem_range] at hnot; omega
        rw [Polynomial.coeff_hermite_of_lt (hφ_mono hlt), Int.cast_zero, zero_mul, zero_mul]
      rw [Finset.sum_subset (fun a ha ↦ by
          have hi : i.1 < n := i.2; have ha' : a < i.1 + 1 := Finset.mem_range.mp ha
          exact Finset.mem_range.mpr (by omega)) htrunc, ← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun a _ ↦ by ring
    rw [hexp, integral_finsetSum Finset.univ fun a _ ↦ (hint a j).const_mul _]
    simp_rw [integral_const_mul]
  have hL : L.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular L fun i a hia ↦ by
      simp only [L, Matrix.of_apply, Int.cast_eq_zero]
      exact Polynomial.coeff_hermite_of_lt (hφ_mono hia)]
    exact Finset.prod_eq_one fun i _ ↦ by simp [L, Matrix.of_apply, Polynomial.coeff_hermite_self]
  rw [hmat, Matrix.det_mul, hL, one_mul]

private lemma hermite_signed_exp_moment (i : ℕ) (ε s : ℝ) :
    ∫ x : ℝ, Polynomial.aeval x (Polynomial.hermite i) *
        ((1 / 2 : ℝ) * (Real.exp (s * x) + ε * Real.exp (-s * x))) * gaussianWeight x =
      Real.exp (s ^ 2 / 2) * ((1 / 2 : ℝ) * (s ^ i + ε * (-s) ^ i)) := by
  have hint_s (t : ℝ) : Integrable (fun x : ℝ ↦
      Polynomial.aeval x (Polynomial.hermite i) * Real.exp (t * x) * gaussianWeight x) := by
    have hsum : (fun x : ℝ ↦
        Polynomial.aeval x (Polynomial.hermite i) * Real.exp (t * x) * gaussianWeight x) =
        fun x : ℝ ↦ ∑ k ∈ Finset.range (i + 1), ((Polynomial.hermite i).coeff k : ℝ) *
          (x ^ k * Real.exp (t * x) * gaussianWeight x) := by
      ext x; rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, Polynomial.natDegree_hermite,
        Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ ↦ by simp; ring
    rw [hsum]; exact integrable_finsetSum _ fun k _ ↦
      (integrable_pow_mul_exp_mul_gaussianWeight k t).const_mul _
  have hpt : (fun x : ℝ ↦ Polynomial.aeval x (Polynomial.hermite i) *
        ((1 / 2 : ℝ) * (Real.exp (s * x) + ε * Real.exp (-s * x))) * gaussianWeight x) =
      fun x : ℝ ↦ (1 / 2 : ℝ) *
        ((Polynomial.aeval x (Polynomial.hermite i) * Real.exp (s * x) * gaussianWeight x) +
          ε * (Polynomial.aeval x (Polynomial.hermite i) * Real.exp (-s * x) *
            gaussianWeight x)) := funext fun x ↦ by ring
  rw [hpt, integral_const_mul, integral_add (hint_s s) ((hint_s (-s)).const_mul ε),
    integral_const_mul, hermite_exp_moment, hermite_exp_moment,
    show (-s) ^ 2 / 2 = s ^ 2 / 2 by ring]; ring

private lemma four_pi_sq_inv_pow (m : ℕ) :
    (4 * Real.pi ^ 2)⁻¹ ^ m = ((2 : ℝ) ^ (2 * m) * Real.pi ^ (2 * m))⁻¹ := by
  have h1 : (4 * Real.pi ^ 2 : ℝ) ^ m = (2 : ℝ) ^ (2 * m) * Real.pi ^ (2 * m) := by
    rw [show (4 * Real.pi ^ 2 : ℝ) = (2 * Real.pi) ^ 2 by ring, mul_pow, mul_pow,
      ← pow_mul, ← pow_mul, mul_comm 2]
  rw [inv_pow, h1]

private lemma prod_exp_half_weyl_sq (G : ClassicalRootType) {n : ℕ} (hn : 1 ≤ n)
    (s : Fin n → ℝ) (hs : ∀ j : Fin n, s j ^ 2 = weylVector G n (Fin.revPerm j) ^ 2) :
    (∏ j : Fin n, Real.exp (s j ^ 2 / 2)) =
      Real.exp ((if G = .C then 2 else 1) *
        ((dualCoxeterNumber G n * lieDim G n : ℕ) : ℝ) / 24) := by
  rw [← Real.exp_sum]
  congr 1
  have hst := twelve_mul_weylVector_normSq_eq G hn
  have hsum : ∑ j : Fin n, s j ^ 2 = ∑ i : Fin n, weylVector G n i ^ 2 := by
    rw [← Equiv.sum_comp (Fin.revPerm (n := n)) (fun i ↦ weylVector G n i ^ 2)]
    exact Finset.sum_congr rfl fun j _ ↦ hs j
  rw [← Finset.sum_div, hsum, Nat.cast_mul]; linarith

private lemma barnesG_nat_add_two_div_add_one (n : ℕ) :
    Real.barnesG ((n : ℝ) + 2) / Real.barnesG ((n : ℝ) + 1) = (n.factorial : ℝ) := by
  have hG : Real.barnesG ((n : ℝ) + 2) = (n.factorial : ℝ) * Real.barnesG ((n : ℝ) + 1) := by
    rw [show (n : ℝ) + 2 = ((n : ℝ) + 1) + 1 by ring,
      Real.barnesG_add_one (by positivity), Real.Gamma_nat_eq_factorial]
  rw [hG, mul_div_cancel_right₀ _ (Real.barnesG_ne_zero_of_pos (by positivity))]

/-- Freudenthal--de Vries strange formula exponential identity
(Section 2.1 inline strange formula, `draft.v1.tex:409`):
$\frac{1}{2} \lVert \rho \rVert^2 = \frac{h^\vee \dim G}{24}$ (with factor $2$ for type $C_n$ in
standard Euclidean root normalization). -/
theorem gaussian_strange_formula_exponent (G : ClassicalRootType) {n : ℕ} (hn : 1 ≤ n) :
    (1 / 2 : ℝ) * ∑ i : Fin n, (weylVector G n i) ^ 2 =
      (if G = .C then 2 else 1) * ((dualCoxeterNumber G n * lieDim G n : ℕ) : ℝ) / 24 := by
  have h12 := twelve_mul_weylVector_normSq_eq G hn
  rw [Nat.cast_mul]; linarith

/-- **Proposition 2.6(a)** (eq. (2.15a)): Gaussian Sklyanin--Whittaker integral of type $A_{n-1}$,
$Z_{A_{n-1}} = \frac{\mathrm{e}^{n(n^2-1)/24}}{2^{n(n-1)} \pi^{n(n-1)}} \mathsf{G}(n+1)$. -/
theorem gaussian_sklyaninWhittakerIntegral_A (n : ℕ) :
    sklyaninWhittakerIntegral .A n gaussianWeight =
      Real.exp (((n : ℝ) * ((n : ℝ) ^ 2 - 1)) / 24) /
        (2 ^ (n * (n - 1)) * Real.pi ^ (n * (n - 1))) * Real.barnesG ((n : ℝ) + 1) := by
  rw [sklyaninWhittakerIntegral_A_eq_det
    (fun i j ↦ integrable_pow_mul_exp_mul_gaussianWeight i.1 _)]
  let s : Fin n → ℝ := fun j ↦ (j.1 : ℝ) - ((n : ℝ) - 1) / 2
  have hdet_h : (Matrix.of fun i j : Fin n ↦ sklyaninMoment gaussianWeight i.1 (s j)).det =
      (Matrix.of fun i j : Fin n ↦ ∫ x : ℝ, Polynomial.aeval x (Polynomial.hermite i.1) *
        (Real.exp (s j * x) * gaussianWeight x)).det := by
    have h := det_hermite_integral_eq id strictMono_id (fun k m _ ↦ ⟨m, rfl⟩)
      (g := fun j x ↦ Real.exp (s j * x) * gaussianWeight x)
      (fun a j ↦ (integrable_pow_mul_exp_mul_gaussianWeight a.1 (s j)).congr
        (Filter.Eventually.of_forall fun x ↦ by simp only [id_eq]; ring))
    refine Eq.trans ?_ h.symm
    congr 1; ext i j; simp only [Matrix.of_apply, sklyaninMoment_def, id_eq]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by ring)
  have hmat_eval : (Matrix.of fun i j : Fin n ↦
        ∫ x : ℝ, Polynomial.aeval x (Polynomial.hermite i.1) *
          (Real.exp (s j * x) * gaussianWeight x)) =
      Matrix.of fun i j : Fin n ↦ Real.exp (s j ^ 2 / 2) * s j ^ i.1 := by
    ext i j; simp only [Matrix.of_apply]
    have h1 : (fun x : ℝ ↦ Polynomial.aeval x (Polynomial.hermite i.1) *
        (Real.exp (s j * x) * gaussianWeight x)) =
      fun x : ℝ ↦ Polynomial.aeval x (Polynomial.hermite i.1) *
        Real.exp (s j * x) * gaussianWeight x := funext fun x ↦ by ring
    rw [h1, hermite_exp_moment]
  rw [hdet_h, hmat_eval, Matrix.det_mul_row (fun j : Fin n ↦ Real.exp (s j ^ 2 / 2))
    (fun i j : Fin n ↦ s j ^ i.1)]
  have hvdm : (Matrix.of fun i j : Fin n ↦ s j ^ i.1).det = Real.barnesG ((n : ℝ) + 1) := by
    have htr : (Matrix.of fun i j : Fin n ↦ s j ^ i.1).det =
        (Matrix.of fun i j : Fin n ↦ s i ^ j.1).det := by rw [← Matrix.det_transpose]; rfl
    rw [htr, ← prod_Ioi_sub_eq_det_vandermonde, Real.barnesG_nat_add_one,
      ← Fin.prod_univ_eq_prod_range]
    simp only [s]; clear s hdet_h hmat_eval htr
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
      have hlast : (∏ j ∈ Finset.Ioi (Fin.last m),
          (((j.1 : ℝ) - ((m + 1 : ℕ) - 1) / 2) -
            (((Fin.last m).1 : ℝ) - ((m + 1 : ℕ) - 1) / 2))) = 1 :=
        Finset.prod_eq_one fun j hj ↦ absurd (Finset.mem_Ioi.mp hj) (not_lt.mpr (Fin.le_last j))
      have hcast : ∀ i : Fin m, (∏ j ∈ Finset.Ioi i.castSucc,
          (((j.1 : ℝ) - ((m + 1 : ℕ) - 1) / 2) - ((i.castSucc.1 : ℝ) - ((m + 1 : ℕ) - 1) / 2))) =
          (∏ j ∈ Finset.Ioi i,
              (((j.1 : ℝ) - ((m : ℝ) - 1) / 2) - ((i.1 : ℝ) - ((m : ℝ) - 1) / 2))) *
            ((m : ℝ) - (i.1 : ℝ)) := by
        intro i
        have hioi : Finset.Ioi i.castSucc =
            (Finset.Ioi i).map ⟨Fin.castSucc, Fin.castSucc_injective m⟩ ∪ {Fin.last m} := by
          ext j; simp only [Finset.mem_Ioi, Finset.mem_union, Finset.mem_map,
            Function.Embedding.coeFn_mk, Finset.mem_singleton, Fin.lt_def, Fin.val_castSucc]
          exact ⟨fun hj ↦ (Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp j.2)).elim
            (fun hjm ↦ Or.inl ⟨⟨j.1, hjm⟩, hj, rfl⟩) (fun hjm ↦ Or.inr (Fin.ext hjm)),
            by rintro (⟨k, hk, rfl⟩ | rfl); exacts [hk, i.2]⟩
        have hdisj : Disjoint ((Finset.Ioi i).map ⟨Fin.castSucc, Fin.castSucc_injective m⟩)
            {Fin.last m} := by
          rw [Finset.disjoint_singleton_right, Finset.mem_map]
          rintro ⟨k, _, hk⟩; have hv := congrArg Fin.val hk; simp at hv; omega
        rw [hioi, Finset.prod_union hdisj, Finset.prod_map, Finset.prod_singleton]
        congr 1
        · exact Finset.prod_congr rfl fun j _ ↦ by
            simp only [Function.Embedding.coeFn_mk, Fin.val_castSucc]; ring
        · simp only [Fin.val_last, Fin.val_castSucc]; ring
      simp_rw [hcast]
      rw [hlast, mul_one, Finset.prod_mul_distrib, ih,
        Fin.prod_univ_eq_prod_range (fun i : ℕ ↦ (m : ℝ) - (i : ℝ)) m,
        prod_range_nat_sub_eq_factorial]; simp
  have hexp : (∏ j : Fin n, Real.exp (s j ^ 2 / 2)) =
      Real.exp (((n : ℝ) * ((n : ℝ) ^ 2 - 1)) / 24) := by
    cases n with
    | zero => simp
    | succ m =>
      rw [prod_exp_half_weyl_sq .A (by omega : 1 ≤ m + 1) s (fun j ↦ by
        simp only [s, weylVector_def, Fin.revPerm_apply, Fin.val_rev]
        rw [Nat.cast_sub (by omega : j.1 + 1 ≤ m + 1)]; push_cast; ring_nf)]
      simp only [dualCoxeterNumber_def, lieDim_def, reduceCtorEq, ↓reduceIte, one_mul, Nat.cast_mul]
      rw [Nat.cast_sub (Nat.one_le_pow 2 (m + 1) (Nat.succ_pos m)), Nat.cast_pow, Nat.cast_one]
  have hpre : (4 * Real.pi ^ 2)⁻¹ ^ (n * (n - 1) / 2) =
      (2 ^ (n * (n - 1)) * Real.pi ^ (n * (n - 1)))⁻¹ := by
    have heven : 2 * (n * (n - 1) / 2) = n * (n - 1) :=
      Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_pred_self n))
    rw [four_pi_sq_inv_pow, heven]
  calc (4 * Real.pi ^ 2)⁻¹ ^ (n * (n - 1) / 2) *
        ((∏ j : Fin n, Real.exp (s j ^ 2 / 2)) * (Matrix.of fun i j : Fin n ↦ s j ^ i.1).det)
    _ = (2 ^ (n * (n - 1)) * Real.pi ^ (n * (n - 1)))⁻¹ *
          (Real.exp (((n : ℝ) * ((n : ℝ) ^ 2 - 1)) / 24) * Real.barnesG ((n : ℝ) + 1)) := by
        rw [hvdm, hexp, hpre]
    _ = Real.exp (((n : ℝ) * ((n : ℝ) ^ 2 - 1)) / 24) /
          (2 ^ (n * (n - 1)) * Real.pi ^ (n * (n - 1))) * Real.barnesG ((n : ℝ) + 1) := by
        rw [div_eq_mul_inv]; ring

private lemma odd_parity_subseq (k m : ℕ) (h : Even ((2 * k + 1) + m)) :
    ∃ a : ℕ, m = 2 * a + 1 := by
  obtain ⟨r, hr⟩ := h; exact ⟨r - k - 1, by omega⟩

private lemma even_parity_subseq (k m : ℕ) (h : Even (2 * k + m)) :
    ∃ a : ℕ, m = 2 * a := by
  obtain ⟨r, hr⟩ := h; exact ⟨r - k, by omega⟩

private lemma det_odd_hermite_signed_moments {n : ℕ} (s : Fin n → ℝ) :
    (Matrix.of fun i j : Fin n ↦
        (1 / 2 : ℝ) * (sklyaninMoment gaussianWeight (2 * i.1 + 1) (s j) -
          sklyaninMoment gaussianWeight (2 * i.1 + 1) (-(s j)))).det =
      (∏ j : Fin n, Real.exp (s j ^ 2 / 2) * s j) *
        (Matrix.of fun i j : Fin n ↦ s j ^ (2 * i.1)).det := by
  let g : Fin n → ℝ → ℝ := fun j x ↦
    (1 / 2 : ℝ) * (Real.exp (s j * x) + (-1 : ℝ) * Real.exp (-s j * x)) * gaussianWeight x
  have hdet_h : (Matrix.of fun i j : Fin n ↦
        (1 / 2 : ℝ) * (sklyaninMoment gaussianWeight (2 * i.1 + 1) (s j) -
          sklyaninMoment gaussianWeight (2 * i.1 + 1) (-(s j)))).det =
      (Matrix.of fun i j : Fin n ↦
        ∫ x : ℝ, Polynomial.aeval x (Polynomial.hermite (2 * i.1 + 1)) * g j x).det := by
    have h := det_hermite_integral_eq (fun k ↦ 2 * k + 1)
      (fun a b hab ↦ Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left hab two_pos) 1)
      odd_parity_subseq (g := g) (fun a j ↦
        (((integrable_pow_mul_exp_mul_gaussianWeight (2 * a.1 + 1) (s j)).add
          ((integrable_pow_mul_exp_mul_gaussianWeight (2 * a.1 + 1) (-s j)).const_mul
            (-1 : ℝ))).const_mul (1 / 2 : ℝ)).congr
          (Filter.Eventually.of_forall fun x ↦ by dsimp only [g, Pi.add_apply]; ring))
    refine Eq.trans ?_ h.symm
    congr 1; ext i j; simp only [Matrix.of_apply, sklyaninMoment_def, g]
    rw [← integral_sub (integrable_pow_mul_exp_mul_gaussianWeight _ _)
          (integrable_pow_mul_exp_mul_gaussianWeight _ _),
        ← integral_const_mul (1 / 2 : ℝ)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by dsimp only; ring)
  have hmat_eval : (Matrix.of fun i j : Fin n ↦
        ∫ x : ℝ, Polynomial.aeval x (Polynomial.hermite (2 * i.1 + 1)) * g j x) =
      Matrix.of fun i j : Fin n ↦ (Real.exp (s j ^ 2 / 2) * s j) * s j ^ (2 * i.1) := by
    ext i j; simp only [Matrix.of_apply, g]
    have hmul : (fun x : ℝ ↦ Polynomial.aeval x (Polynomial.hermite (2 * i.1 + 1)) *
          ((1 / 2 : ℝ) * (Real.exp (s j * x) + (-1 : ℝ) * Real.exp (-s j * x)) *
            gaussianWeight x)) =
        fun x : ℝ ↦ Polynomial.aeval x (Polynomial.hermite (2 * i.1 + 1)) *
          ((1 / 2 : ℝ) * (Real.exp (s j * x) + (-1 : ℝ) * Real.exp (-s j * x))) *
            gaussianWeight x := funext fun x ↦ by ring
    rw [hmul, hermite_signed_exp_moment, Odd.neg_pow ⟨i.1, rfl⟩, pow_succ']; ring
  rw [hdet_h, hmat_eval, Matrix.det_mul_row (fun j : Fin n ↦ Real.exp (s j ^ 2 / 2) * s j)
    (fun i j : Fin n ↦ s j ^ (2 * i.1))]; rfl

/-- **Proposition 2.6(b)** (eq. (2.15b)): Gaussian Sklyanin--Whittaker integral of type $B_n$,
$Z_{B_n} = \frac{\mathrm{e}^{n(4n^2-1)/24}}{2^{n(n+1)} \pi^{2n^2 + n/2}}
\frac{\mathsf{G}(n+1)\mathsf{G}(n+3/2)}{\mathsf{G}(3/2)}$. -/
theorem gaussian_sklyaninWhittakerIntegral_B {n : ℕ} (hn : 1 ≤ n) :
    sklyaninWhittakerIntegral .B n gaussianWeight =
      Real.exp (((n : ℝ) * (4 * (n : ℝ) ^ 2 - 1)) / 24) /
        (2 ^ (n * (n + 1)) * Real.pi ^ (2 * (n : ℝ) ^ 2 + (n : ℝ) / 2)) *
        (Real.barnesG ((n : ℝ) + 1) * Real.barnesG ((n : ℝ) + 3 / 2) / Real.barnesG (3 / 2)) := by
  rw [sklyaninWhittakerIntegral_B_eq_det hn gaussianWeight_even
    (fun i j ↦ integrable_pow_mul_exp_mul_gaussianWeight _ _),
    det_odd_hermite_signed_moments (fun j : Fin n ↦ (j.1 : ℝ) + 1 / 2),
    Finset.prod_mul_distrib, det_shifted_sq_vandermonde_of_real n (a := 1 / 2) (by norm_num)]
  have hexp : (∏ j : Fin n, Real.exp (((j.1 : ℝ) + 1 / 2) ^ 2 / 2)) =
      Real.exp (((n : ℝ) * (4 * (n : ℝ) ^ 2 - 1)) / 24) := by
    rw [prod_exp_half_weyl_sq .B hn _ (fun j ↦ by
      simp only [weylVector_def, Fin.revPerm_apply, Fin.val_rev]
      rw [Nat.cast_sub (by omega : j.1 + 1 ≤ n)]; push_cast; ring_nf)]
    simp only [dualCoxeterNumber_def, lieDim_def, reduceCtorEq, ↓reduceIte, one_mul, Nat.cast_mul]
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * n)]; push_cast; congr 1; ring
  have hcol : (∏ j : Fin n, ((j.1 : ℝ) + 1 / 2)) =
      (Real.sqrt Real.pi)⁻¹ *
        (Real.barnesG ((n : ℝ) + 3 / 2) / Real.barnesG ((n : ℝ) + 1 / 2)) := by
    simp_rw [add_comm ((_ : ℝ)) (1 / 2 : ℝ)]
    rw [Fin.prod_univ_eq_prod_range (fun k : ℕ ↦ (1 / 2 : ℝ) + (k : ℝ)) n,
      prod_range_add_eq_Gamma_div n (by positivity),
      show (1 / 2 : ℝ) + (n : ℝ) = (n : ℝ) + 1 / 2 by ring, Real.Gamma_one_half_eq,
      show Real.barnesG ((n : ℝ) + 3 / 2) =
        Real.Gamma ((n : ℝ) + 1 / 2) * Real.barnesG ((n : ℝ) + 1 / 2) by
        rw [show (n : ℝ) + 3 / 2 = ((n : ℝ) + 1 / 2) + 1 by ring,
          Real.barnesG_add_one (by positivity)],
      mul_div_cancel_right₀ _ (Real.barnesG_ne_zero_of_pos (by positivity)), div_eq_inv_mul]
  rw [hexp, hcol, show Real.barnesG (1 + 2 * (1 / 2 : ℝ)) = 1 by norm_num,
    show Real.barnesG (3 / 2 + (1 / 2 : ℝ)) = 1 by norm_num,
    show (n : ℝ) + 2 * (1 / 2 : ℝ) = (n : ℝ) + 1 by ring,
    show (n : ℝ) + (1 / 2 : ℝ) + 1 / 2 = (n : ℝ) + 1 by ring,
    show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num, four_pi_sq_inv_pow]
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have h2_eq : (2 : ℝ) ^ (((n : ℝ) - 1) * ((n : ℝ) + 1 - 1)) =
      (2 : ℝ) ^ (n * (n - 1)) := by
    rw [← Real.rpow_natCast (2 : ℝ), Nat.cast_mul, Nat.cast_sub hn, Nat.cast_one]; congr 1; ring
  have h2_comb : (2 : ℝ) ^ (n * (n - 1)) * ((2 : ℝ) ^ (2 * n ^ 2))⁻¹ =
      ((2 : ℝ) ^ (n * (n + 1)))⁻¹ := by
    have hsplit : 2 * n ^ 2 = n * (n - 1) + n * (n + 1) := by
      cases n with | zero => omega | succ m => simp; ring
    rw [hsplit, pow_add, _root_.mul_inv_rev]
    field_simp [(by positivity : (2 : ℝ) ^ (n * (n - 1)) ≠ 0)]
  have hpi_comb : (Real.pi ^ (((n : ℝ) - 1) / 2))⁻¹ * (Real.sqrt Real.pi)⁻¹ *
      (Real.pi ^ (2 * n ^ 2))⁻¹ = (Real.pi ^ (2 * (n : ℝ) ^ 2 + (n : ℝ) / 2))⁻¹ := by
    rw [← Real.rpow_natCast Real.pi, Real.sqrt_eq_rpow, ← _root_.mul_inv_rev,
      ← _root_.mul_inv_rev, ← Real.rpow_add hpi, ← Real.rpow_add hpi]
    congr 2; push_cast; ring
  rw [h2_eq]
  set E := Real.exp (((n : ℝ) * (4 * (n : ℝ) ^ 2 - 1)) / 24)
  set G1 := Real.barnesG ((n : ℝ) + 1)
  set Gh := Real.barnesG ((n : ℝ) + 1 / 2)
  set G3 := Real.barnesG ((n : ℝ) + 3 / 2)
  set G32 := Real.barnesG (3 / 2)
  have hG_cancel : (G3 / Gh) * (G1 * (Gh * G1 * 1 / (G32 * 1 * G1))) = G1 * G3 / G32 := by
    rw [mul_one, mul_one, mul_div_mul_right Gh G32 (Real.barnesG_ne_zero_of_pos (by positivity))]
    field_simp [Real.barnesG_ne_zero_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1 / 2),
      Real.barnesG_ne_zero_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
    rw [show G3 * Gh * G1 = Gh * (G3 * G1) by ring,
      mul_div_mul_left _ _ (Real.barnesG_ne_zero_of_pos (by positivity))]
  calc ((2 : ℝ) ^ (2 * n ^ 2) * Real.pi ^ (2 * n ^ 2))⁻¹ *
        (E * ((Real.sqrt Real.pi)⁻¹ * (G3 / Gh)) *
          ((2 : ℝ) ^ (n * (n - 1)) / Real.pi ^ (((n : ℝ) - 1) / 2) * G1 *
            (Gh * G1 * 1 / (G32 * 1 * G1))))
    _ = E * ((2 : ℝ) ^ (n * (n - 1)) * ((2 : ℝ) ^ (2 * n ^ 2))⁻¹) *
          ((Real.pi ^ (((n : ℝ) - 1) / 2))⁻¹ * (Real.sqrt Real.pi)⁻¹ *
            (Real.pi ^ (2 * n ^ 2))⁻¹) *
          ((G3 / Gh) * (G1 * (Gh * G1 * 1 / (G32 * 1 * G1)))) := by
        rw [_root_.mul_inv_rev, div_eq_mul_inv (2 ^ (n * (n - 1)))]; ring
    _ = E * ((2 : ℝ) ^ (n * (n + 1)))⁻¹ * (Real.pi ^ (2 * (n : ℝ) ^ 2 + (n : ℝ) / 2))⁻¹ *
          (G1 * G3 / G32) := by rw [h2_comb, hpi_comb, hG_cancel]
    _ = E / (2 ^ (n * (n + 1)) * Real.pi ^ (2 * (n : ℝ) ^ 2 + (n : ℝ) / 2)) *
          (G1 * G3 / G32) := by rw [div_eq_mul_inv E, _root_.mul_inv_rev]; ring

private lemma det_shifted_one_sq_vandermonde {n : ℕ} (hn : 1 ≤ n) :
    (Matrix.of fun i j : Fin n ↦ ((j.1 : ℝ) + 1) ^ (2 * i.1)).det =
      (2 : ℝ) ^ (n ^ 2) / Real.pi ^ ((n : ℝ) / 2) *
        (Real.barnesG ((n : ℝ) + 1) ^ 2 * Real.barnesG ((n : ℝ) + 3 / 2) /
          (Real.barnesG (3 / 2) * Real.barnesG ((n : ℝ) + 2))) := by
  rw [det_shifted_sq_vandermonde_of_real n (a := 1) zero_lt_one]
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hG52 : Real.barnesG (3 / 2 + (1 : ℝ)) =
      (1 / 2 : ℝ) * Real.sqrt Real.pi * Real.barnesG (3 / 2) := by
    rw [show 3 / 2 + (1 : ℝ) = (3 / 2 : ℝ) + 1 by ring, Real.barnesG_add_one (by norm_num),
      show (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
  rw [show Real.barnesG (1 + 2 * (1 : ℝ)) = 1 by norm_num [Real.barnesG_three],
    show Real.barnesG (1 + (1 : ℝ)) = 1 by norm_num, hG52,
    show (n : ℝ) + 1 + 1 / 2 = (n : ℝ) + 3 / 2 by ring,
    show (n : ℝ) + 2 * (1 : ℝ) = (n : ℝ) + 2 by ring]
  have h2_eq : (2 : ℝ) ^ (((n : ℝ) - 1) * ((n : ℝ) + 2 - 1)) =
      (2 : ℝ) ^ (n ^ 2 - 1) := by
    rw [← Real.rpow_natCast (2 : ℝ), Nat.cast_sub (by nlinarith : 1 ≤ n ^ 2), Nat.cast_pow,
      Nat.cast_one]; congr 1; ring
  have h2_step : (2 : ℝ) ^ (n ^ 2 - 1) * 2 = (2 : ℝ) ^ (n ^ 2) := by
    rw [← pow_succ, Nat.sub_add_cancel (by nlinarith : 1 ≤ n ^ 2)]
  have hpi_eq : Real.pi ^ (((n : ℝ) - 1) / 2) * Real.sqrt Real.pi = Real.pi ^ ((n : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hpi]; congr 1; ring
  rw [h2_eq]
  have hG32_ne : Real.barnesG (3 / 2) ≠ 0 := Real.barnesG_ne_zero_of_pos (by positivity)
  have hGn2_ne : Real.barnesG ((n : ℝ) + 2) ≠ 0 := Real.barnesG_ne_zero_of_pos (by positivity)
  have hpi1_ne : Real.pi ^ (((n : ℝ) - 1) / 2) ≠ 0 := (Real.rpow_pos_of_pos hpi _).ne'
  have hsq_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr hpi).ne'
  calc (2 : ℝ) ^ (n ^ 2 - 1) / Real.pi ^ (((n : ℝ) - 1) / 2) * Real.barnesG ((n : ℝ) + 1) *
        (Real.barnesG ((n : ℝ) + 1) * Real.barnesG ((n : ℝ) + 3 / 2) * 1 /
          (1 * ((1 / 2 : ℝ) * Real.sqrt Real.pi * Real.barnesG (3 / 2)) *
            Real.barnesG ((n : ℝ) + 2)))
    _ = ((2 : ℝ) ^ (n ^ 2 - 1) * 2) / (Real.pi ^ (((n : ℝ) - 1) / 2) * Real.sqrt Real.pi) *
          (Real.barnesG ((n : ℝ) + 1) ^ 2 * Real.barnesG ((n : ℝ) + 3 / 2) /
            (Real.barnesG (3 / 2) * Real.barnesG ((n : ℝ) + 2))) := by
        field_simp [hG32_ne, hGn2_ne, hpi1_ne, hsq_ne]
    _ = (2 : ℝ) ^ (n ^ 2) / Real.pi ^ ((n : ℝ) / 2) *
          (Real.barnesG ((n : ℝ) + 1) ^ 2 * Real.barnesG ((n : ℝ) + 3 / 2) /
            (Real.barnesG (3 / 2) * Real.barnesG ((n : ℝ) + 2))) := by rw [h2_step, hpi_eq]

/-- **Proposition 2.6(c)** (eq. (2.15c)): Gaussian Sklyanin--Whittaker integral of type $C_n$,
$Z_{C_n} = \frac{\mathrm{e}^{n(n+1)(2n+1)/12}}{2^{n(n-1)} \pi^{2n^2 + n/2}}
\frac{\mathsf{G}(n+1)\mathsf{G}(n+3/2)}{\mathsf{G}(3/2)}$. -/
theorem gaussian_sklyaninWhittakerIntegral_C {n : ℕ} (hn : 1 ≤ n) :
    sklyaninWhittakerIntegral .C n gaussianWeight =
      Real.exp (((n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1)) / 12) /
        (2 ^ (n * (n - 1)) * Real.pi ^ (2 * (n : ℝ) ^ 2 + (n : ℝ) / 2)) *
        (Real.barnesG ((n : ℝ) + 1) * Real.barnesG ((n : ℝ) + 3 / 2) / Real.barnesG (3 / 2)) := by
  rw [sklyaninWhittakerIntegral_C_eq_det hn gaussianWeight_even
    (fun i j ↦ integrable_pow_mul_exp_mul_gaussianWeight _ _),
    det_odd_hermite_signed_moments (fun j : Fin n ↦ (j.1 : ℝ) + 1),
    Finset.prod_mul_distrib, det_shifted_one_sq_vandermonde hn, four_pi_sq_inv_pow]
  have hexp : (∏ j : Fin n, Real.exp (((j.1 : ℝ) + 1) ^ 2 / 2)) =
      Real.exp (((n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1)) / 12) := by
    rw [prod_exp_half_weyl_sq .C hn _ (fun j ↦ by
      simp only [weylVector_def, Fin.revPerm_apply, Fin.val_rev]
      rw [Nat.cast_sub (by omega : j.1 + 1 ≤ n)]; push_cast; ring_nf)]
    simp only [dualCoxeterNumber_def, lieDim_def, ↓reduceIte, Nat.cast_mul]
    push_cast; congr 1; ring
  have hcol : (∏ j : Fin n, ((j.1 : ℝ) + 1)) =
      Real.barnesG ((n : ℝ) + 2) / Real.barnesG ((n : ℝ) + 1) := by
    rw [barnesG_nat_add_two_div_add_one, Fin.prod_univ_eq_prod_range (fun k : ℕ ↦ (k : ℝ) + 1) n]
    clear hn hexp
    induction n with
    | zero => simp
    | succ m ih => rw [Finset.prod_range_succ, ih, Nat.factorial_succ]; push_cast; ring
  rw [hexp, hcol]
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have h2_comb : (2 : ℝ) ^ n * (2 : ℝ) ^ (n ^ 2) * ((2 : ℝ) ^ (2 * n ^ 2))⁻¹ =
      ((2 : ℝ) ^ (n * (n - 1)))⁻¹ := by
    have hsplit : 2 * n ^ 2 = (n + n ^ 2) + n * (n - 1) := by
      cases n with | zero => omega | succ m => simp; ring
    rw [← pow_add, hsplit, pow_add (2 : ℝ) (n + n ^ 2), _root_.mul_inv_rev]
    field_simp [(by positivity : (2 : ℝ) ^ (n + n ^ 2) ≠ 0)]
  have hpi_comb : (Real.pi ^ ((n : ℝ) / 2))⁻¹ * (Real.pi ^ (2 * n ^ 2))⁻¹ =
      (Real.pi ^ (2 * (n : ℝ) ^ 2 + (n : ℝ) / 2))⁻¹ := by
    rw [← Real.rpow_natCast Real.pi, ← _root_.mul_inv_rev, ← Real.rpow_add hpi]
    congr 2; push_cast; ring
  set E := Real.exp (((n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1)) / 12)
  set G1 := Real.barnesG ((n : ℝ) + 1)
  set Gn2 := Real.barnesG ((n : ℝ) + 2)
  set G3 := Real.barnesG ((n : ℝ) + 3 / 2)
  set G32 := Real.barnesG (3 / 2)
  have hG_cancel : (Gn2 / G1) * (G1 ^ 2 * G3 / (G32 * Gn2)) = G1 * G3 / G32 := by
    rw [show (Gn2 / G1) * (G1 ^ 2 * G3 / (G32 * Gn2)) =
        (Gn2 * (G1 * (G1 * G3))) / (Gn2 * (G1 * G32)) by rw [sq]; ring,
      mul_div_mul_left _ _ (Real.barnesG_ne_zero_of_pos (by positivity)),
      mul_div_mul_left _ _ (Real.barnesG_ne_zero_of_pos (by positivity))]
  calc (2 : ℝ) ^ n * ((2 : ℝ) ^ (2 * n ^ 2) * Real.pi ^ (2 * n ^ 2))⁻¹ *
        (E * (Gn2 / G1) * ((2 : ℝ) ^ (n ^ 2) / Real.pi ^ ((n : ℝ) / 2) *
          (G1 ^ 2 * G3 / (G32 * Gn2))))
    _ = E * ((2 : ℝ) ^ n * (2 : ℝ) ^ (n ^ 2) * ((2 : ℝ) ^ (2 * n ^ 2))⁻¹) *
          ((Real.pi ^ ((n : ℝ) / 2))⁻¹ * (Real.pi ^ (2 * n ^ 2))⁻¹) *
          ((Gn2 / G1) * (G1 ^ 2 * G3 / (G32 * Gn2))) := by
        rw [_root_.mul_inv_rev, div_eq_mul_inv ((2 : ℝ) ^ (n ^ 2))]; ring
    _ = E * ((2 : ℝ) ^ (n * (n - 1)))⁻¹ * (Real.pi ^ (2 * (n : ℝ) ^ 2 + (n : ℝ) / 2))⁻¹ *
          (G1 * G3 / G32) := by rw [h2_comb, hpi_comb, hG_cancel]
    _ = E / (2 ^ (n * (n - 1)) * Real.pi ^ (2 * (n : ℝ) ^ 2 + (n : ℝ) / 2)) *
          (G1 * G3 / G32) := by rw [div_eq_mul_inv E, _root_.mul_inv_rev]; ring

private lemma det_nat_sq_vandermonde {n : ℕ} (hn : 1 ≤ n) :
    (Matrix.of fun i j : Fin n ↦ (j.1 : ℝ) ^ (2 * i.1)).det =
      (2 : ℝ) ^ ((n - 1) ^ 2) / Real.pi ^ (((n : ℝ) - 1) / 2) *
        (Real.barnesG ((n : ℝ) + 1 / 2) * Real.barnesG ((n : ℝ) + 1) / Real.barnesG (3 / 2)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  cases m with
  | zero =>
    simp only [Nat.sub_self, Nat.cast_one, sub_self, zero_div, Real.rpow_zero, div_one]
    norm_num [Real.barnesG_two,
      div_self (Real.barnesG_ne_zero_of_pos (by norm_num : (0 : ℝ) < 3 / 2))]
  | succ k =>
    let m : ℕ := k + 1
    have hm1 : 1 ≤ m := by omega
    have hcol0 : (Matrix.of fun i j : Fin (m + 1) ↦ (j.1 : ℝ) ^ (2 * i.1)).det =
        (Matrix.of fun i j : Fin m ↦ ((j.1 : ℝ) + 1) ^ (2 * (i.1 + 1))).det := by
      rw [Matrix.det_succ_column_zero]
      simp only [Matrix.of_apply, Fin.val_zero, Nat.cast_zero, zero_pow_eq]
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, mul_zero, ↓reduceIte, Fin.val_succ,
        Nat.mul_eq_zero, OfNat.ofNat_ne_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        or_self, zero_mul, Finset.sum_const_zero, add_zero, pow_zero, one_mul]
      congr 1; ext i j; simp [Matrix.submatrix_apply]
    have hfactor : (Matrix.of fun i j : Fin m ↦ ((j.1 : ℝ) + 1) ^ (2 * (i.1 + 1))).det =
        (∏ j : Fin m, ((j.1 : ℝ) + 1) ^ 2) *
          (Matrix.of fun i j : Fin m ↦ ((j.1 : ℝ) + 1) ^ (2 * i.1)).det := by
      rw [← Matrix.det_mul_row]; congr 1; ext i j; simp only [Matrix.of_apply]
      rw [show 2 * (i.1 + 1) = 2 + 2 * i.1 by ring, pow_add]
    have hprod_sq : (∏ j : Fin m, ((j.1 : ℝ) + 1) ^ 2) =
        (Real.barnesG ((m : ℝ) + 2) / Real.barnesG ((m : ℝ) + 1)) ^ 2 := by
      rw [Finset.prod_pow, barnesG_nat_add_two_div_add_one,
        Fin.prod_univ_eq_prod_range (fun r : ℕ ↦ (r : ℝ) + 1) m]
      clear hn hcol0 hfactor
      induction m with
      | zero => simp
      | succ r ih => rw [Finset.prod_range_succ, mul_pow, ih, Nat.factorial_succ]; push_cast; ring
    rw [hcol0, hfactor, hprod_sq, det_shifted_one_sq_vandermonde hm1]
    have hm_cast : (((k + 1).succ : ℕ) : ℝ) = (m : ℝ) + 1 := by
      change ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1; push_cast; ring
    have hm_sub : (k + 1).succ - 1 = m := rfl
    rw [hm_cast, hm_sub, show (m : ℝ) + 1 - 1 = (m : ℝ) by ring,
      show (m : ℝ) + 1 + 1 / 2 = (m : ℝ) + 3 / 2 by ring,
      show (m : ℝ) + 1 + 1 = (m : ℝ) + 2 by ring]
    field_simp [Real.barnesG_ne_zero_of_pos (by positivity : (0 : ℝ) < (m : ℝ) + 1),
      Real.barnesG_ne_zero_of_pos (by positivity : (0 : ℝ) < (m : ℝ) + 2),
      Real.barnesG_ne_zero_of_pos (by norm_num : (0 : ℝ) < 3 / 2),
      (Real.rpow_pos_of_pos Real.pi_pos ((m : ℝ) / 2)).ne']

/-- **Proposition 2.6(d)** (eq. (2.15d)): Gaussian Sklyanin--Whittaker integral of type $D_n$,
$Z_{D_n} = \frac{\mathrm{e}^{n(n-1)(2n-1)/12}}{2^{n^2 - 1} \pi^{2n(n-1) + (n-1)/2}}
\frac{\mathsf{G}(n+1/2)\mathsf{G}(n+1)}{\mathsf{G}(3/2)}$. -/
theorem gaussian_sklyaninWhittakerIntegral_D {n : ℕ} (hn : 1 ≤ n) :
    sklyaninWhittakerIntegral .D n gaussianWeight =
      Real.exp (((n : ℝ) * ((n : ℝ) - 1) * (2 * (n : ℝ) - 1)) / 12) /
        (2 ^ (n ^ 2 - 1) * Real.pi ^ (2 * (n : ℝ) * ((n : ℝ) - 1) + ((n : ℝ) - 1) / 2)) *
        (Real.barnesG ((n : ℝ) + 1 / 2) * Real.barnesG ((n : ℝ) + 1) / Real.barnesG (3 / 2)) := by
  rw [sklyaninWhittakerIntegral_D_eq_det hn gaussianWeight_even
    (fun i j ↦ integrable_pow_mul_exp_mul_gaussianWeight _ _)]
  let g : Fin n → ℝ → ℝ := fun j x ↦
    (1 / 2 : ℝ) * (Real.exp ((j.1 : ℝ) * x) + (1 : ℝ) * Real.exp (-(j.1 : ℝ) * x)) *
      gaussianWeight x
  have hdet_h : (Matrix.of fun i j : Fin n ↦
        (1 / 2 : ℝ) * (sklyaninMoment gaussianWeight (2 * i.1) (j.1 : ℝ) +
          sklyaninMoment gaussianWeight (2 * i.1) (-(j.1 : ℝ)))).det =
      (Matrix.of fun i j : Fin n ↦
        ∫ x : ℝ, Polynomial.aeval x (Polynomial.hermite (2 * i.1)) * g j x).det := by
    have h := det_hermite_integral_eq (fun k ↦ 2 * k)
      (fun a b hab ↦ Nat.mul_lt_mul_of_pos_left hab two_pos)
      even_parity_subseq (g := g) (fun a j ↦
        (((integrable_pow_mul_exp_mul_gaussianWeight (2 * a.1) (j.1 : ℝ)).add
          ((integrable_pow_mul_exp_mul_gaussianWeight (2 * a.1) (-(j.1 : ℝ))).const_mul
            (1 : ℝ))).const_mul (1 / 2 : ℝ)).congr
          (Filter.Eventually.of_forall fun x ↦ by dsimp only [g, Pi.add_apply]; ring))
    refine Eq.trans ?_ h.symm
    congr 1; ext i j; simp only [Matrix.of_apply, sklyaninMoment_def, g]
    rw [← integral_add (integrable_pow_mul_exp_mul_gaussianWeight _ _)
          (integrable_pow_mul_exp_mul_gaussianWeight _ _),
        ← integral_const_mul (1 / 2 : ℝ)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by dsimp only; ring)
  have hmat_eval : (Matrix.of fun i j : Fin n ↦
        ∫ x : ℝ, Polynomial.aeval x (Polynomial.hermite (2 * i.1)) * g j x) =
      Matrix.of fun i j : Fin n ↦ Real.exp ((j.1 : ℝ) ^ 2 / 2) * (j.1 : ℝ) ^ (2 * i.1) := by
    ext i j; simp only [Matrix.of_apply, g]
    have hmul : (fun x : ℝ ↦ Polynomial.aeval x (Polynomial.hermite (2 * i.1)) *
          ((1 / 2 : ℝ) * (Real.exp ((j.1 : ℝ) * x) + (1 : ℝ) * Real.exp (-(j.1 : ℝ) * x)) *
            gaussianWeight x)) =
        fun x : ℝ ↦ Polynomial.aeval x (Polynomial.hermite (2 * i.1)) *
          ((1 / 2 : ℝ) * (Real.exp ((j.1 : ℝ) * x) + (1 : ℝ) * Real.exp (-(j.1 : ℝ) * x))) *
            gaussianWeight x := funext fun x ↦ by ring
    rw [hmul, hermite_signed_exp_moment, Even.neg_pow ⟨i.1, two_mul i.1⟩]; ring
  rw [hdet_h, hmat_eval, Matrix.det_mul_row (fun j : Fin n ↦ Real.exp ((j.1 : ℝ) ^ 2 / 2))
    (fun i j : Fin n ↦ (j.1 : ℝ) ^ (2 * i.1))]
  have hexp : (∏ j : Fin n, Real.exp ((j.1 : ℝ) ^ 2 / 2)) =
      Real.exp (((n : ℝ) * ((n : ℝ) - 1) * (2 * (n : ℝ) - 1)) / 12) := by
    rw [prod_exp_half_weyl_sq .D hn _ (fun j ↦ by
      simp only [weylVector_def, Fin.revPerm_apply, Fin.val_rev]
      rw [Nat.cast_sub (by omega : j.1 + 1 ≤ n)]; push_cast; ring_nf)]
    simp only [dualCoxeterNumber_def, lieDim_def, reduceCtorEq, ↓reduceIte, one_mul, Nat.cast_mul]
    rw [Nat.cast_sub (by omega : 2 ≤ 2 * n), Nat.cast_sub (by omega : 1 ≤ 2 * n)]
    push_cast; congr 1; ring
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have h2_comb : (2 : ℝ) ^ ((n - 1) ^ 2) * ((2 : ℝ) ^ (2 * (n * (n - 1))))⁻¹ =
      ((2 : ℝ) ^ (n ^ 2 - 1))⁻¹ := by
    have hsplit : 2 * (n * (n - 1)) = (n - 1) ^ 2 + (n ^ 2 - 1) := by
      cases n with
      | zero => omega
      | succ m =>
        have hsub1 : m + 1 - 1 = m := rfl
        have hsub2 : (m + 1) ^ 2 - 1 = m ^ 2 + 2 * m := by
          have : (m + 1) ^ 2 = (m ^ 2 + 2 * m) + 1 := by ring
          omega
        rw [hsub1, hsub2]; ring
    rw [hsplit, pow_add, _root_.mul_inv_rev]
    field_simp [(by positivity : (2 : ℝ) ^ ((n - 1) ^ 2) ≠ 0)]
  have hpi_comb : (Real.pi ^ (((n : ℝ) - 1) / 2))⁻¹ * (Real.pi ^ (2 * (n * (n - 1))))⁻¹ =
      (Real.pi ^ (2 * (n : ℝ) * ((n : ℝ) - 1) + ((n : ℝ) - 1) / 2))⁻¹ := by
    rw [← Real.rpow_natCast Real.pi, ← _root_.mul_inv_rev, ← Real.rpow_add hpi]
    congr 2; rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hn, Nat.cast_one]; ring
  set E := Real.exp (((n : ℝ) * ((n : ℝ) - 1) * (2 * (n : ℝ) - 1)) / 12)
  set G_fac := Real.barnesG ((n : ℝ) + 1 / 2) * Real.barnesG ((n : ℝ) + 1) / Real.barnesG (3 / 2)
  calc (4 * Real.pi ^ 2)⁻¹ ^ (n * (n - 1)) *
        ((∏ j : Fin n, Real.exp ((j.1 : ℝ) ^ 2 / 2)) *
          (Matrix.of fun i j : Fin n ↦ (j.1 : ℝ) ^ (2 * i.1)).det)
    _ = ((2 : ℝ) ^ (2 * (n * (n - 1))) * Real.pi ^ (2 * (n * (n - 1))))⁻¹ *
          (E * ((2 : ℝ) ^ ((n - 1) ^ 2) / Real.pi ^ (((n : ℝ) - 1) / 2) * G_fac)) := by
        rw [four_pi_sq_inv_pow, hexp, det_nat_sq_vandermonde hn]
    _ = E * ((2 : ℝ) ^ ((n - 1) ^ 2) * ((2 : ℝ) ^ (2 * (n * (n - 1))))⁻¹) *
          ((Real.pi ^ (((n : ℝ) - 1) / 2))⁻¹ * (Real.pi ^ (2 * (n * (n - 1))))⁻¹) * G_fac := by
        rw [_root_.mul_inv_rev, div_eq_mul_inv ((2 : ℝ) ^ ((n - 1) ^ 2))]; ring
    _ = E * ((2 : ℝ) ^ (n ^ 2 - 1))⁻¹ *
          (Real.pi ^ (2 * (n : ℝ) * ((n : ℝ) - 1) + ((n : ℝ) - 1) / 2))⁻¹ * G_fac := by
        rw [h2_comb, hpi_comb]
    _ = E / (2 ^ (n ^ 2 - 1) * Real.pi ^ (2 * (n : ℝ) * ((n : ℝ) - 1) + ((n : ℝ) - 1) / 2)) *
          G_fac := by rw [div_eq_mul_inv E, _root_.mul_inv_rev]; ring

end Papers.arxiv_2603_12438
