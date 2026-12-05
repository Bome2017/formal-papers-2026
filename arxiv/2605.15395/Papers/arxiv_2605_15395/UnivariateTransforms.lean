module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oscar Peralta, "Equivalence and Separation
   for Multivariate Matrix-Exponential and Phase-Type Distribution Classes", arXiv:2605.15395v1,
   https://arxiv.org/abs/2605.15395v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Papers.arxiv_2605_15395.Definitions

import PaperLib.LinearAlgebra.Matrix.CompanionRegular
import PaperLib.LinearAlgebra.Matrix.Substochastic
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Density

/-!
# Rational Transforms and Univariate Phase-Type Distributions

This module formalizes the rational Laplace--Stieltjes characterization of univariate
matrix-exponential ($\mathrm{ME}$) distributions and the univariate phase-type ($\mathrm{PH}$)
class with its closure properties in Section 2 of Oscar Peralta, *Equivalence and Separation for
Multivariate Matrix-Exponential and Phase-Type Distribution Classes* (`arXiv:2605.15395`), under
standard Lean axioms:

1. **Rational Laplace--Stieltjes characterization of univariate $\mathrm{ME}$**:
   `IsMatrixExponential.exists_coprime_rational_laplaceStieltjes`,
   `isMatrixExponential_of_rational_laplaceStieltjes`, and
   `isMatrixExponential_iff_rational_laplaceStieltjes`, establishing the equivalence between
   Hurwitz-stable matrix-exponential representations and proper rational Laplace--Stieltjes
   transforms without poles on `[0, ∞)` (and with Hurwitz denominator in reduced form).
2. **Univariate phase-type ($\mathrm{PH}$) distributions and closure laws**:
   `IsPhaseType` (`phClass`), the inclusion `phClass_subset_meClass`, membership of the point
   mass at `0` (`dirac_zero_mem_phClass`), exponential laws (`expMeasureReal_mem_phClass` and
   `expMeasure_mem_phClass`), nonnegative scaling (`map_mul_mem_phClass`), convolution closure
   (`conv_mem_phClass`), and hypoexponential laws (`hypoexponentialMeasure_mem_phClass`).

## Main declarations

* Rational $\mathrm{ME}$ characterization:
  `IsMatrixExponential.exists_coprime_rational_laplaceStieltjes`,
  `isMatrixExponential_of_rational_laplaceStieltjes`,
  `isMatrixExponential_iff_rational_laplaceStieltjes`.
* Univariate $\mathrm{PH}$ and closure laws: `IsPhaseType`, `phClass`,
  `phClass_subset_meClass`, `dirac_zero_mem_phClass`, `expMeasureReal_mem_phClass`,
  `expMeasure_mem_phClass`, `map_mul_mem_phClass`, `conv_mem_phClass`,
  `hypoexponentialMeasure_mem_phClass`.

## Source correspondence

Corresponds to `MVME_MVPH_Final.tex`, Section `\label{sec-defs}`:
* `\label{def-univariate}` and `\label{eq-univariate-me}` (rational Laplace--Stieltjes
  characterization of $\mathrm{ME}$ and definition of $\mathrm{PH}$):
  `IsMatrixExponential.exists_coprime_rational_laplaceStieltjes`,
  `isMatrixExponential_of_rational_laplaceStieltjes`,
  `isMatrixExponential_iff_rational_laplaceStieltjes`, `IsPhaseType`, `phClass`,
  `phClass_subset_meClass`, `dirac_zero_mem_phClass`, `expMeasureReal_mem_phClass`,
  `expMeasure_mem_phClass`, `map_mul_mem_phClass`, `conv_mem_phClass`,
  `hypoexponentialMeasure_mem_phClass`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Polynomial Set
open scoped ENNReal NNReal Matrix Topology MeasureTheory

namespace Papers.arxiv_2605_15395

/-! ### 1. Rational Laplace--Stieltjes Characterization of Univariate ME -/

private lemma natDegree_charmatrix_apply_le_one {m : ℕ} (T : Matrix (Fin m) (Fin m) ℝ)
    (i j : Fin m) : (T.charmatrix i j).natDegree ≤ 1 := by
  by_cases hij : i = j
  · subst hij; rw [Matrix.charmatrix_apply_eq]
    exact (Polynomial.natDegree_sub_le _ _).trans (max_le Polynomial.natDegree_X_le (by simp))
  · rw [Matrix.charmatrix_apply_ne _ _ _ hij]; simp

private lemma natDegree_adjugate_charmatrix_apply_le {n : ℕ}
    (T : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (i j : Fin (n + 1)) :
    (T.charmatrix.adjugate i j).natDegree ≤ n + 1 := by
  rw [Matrix.adjugate_apply, Matrix.det_apply]
  refine (Polynomial.natDegree_sum_le _ _).trans
    ((Finset.fold_max_le (c := n + 1)).mpr ⟨Nat.zero_le _, ?_⟩)
  intro σ _
  refine (Polynomial.natDegree_smul_le _ _).trans ((Polynomial.natDegree_prod_le _ _).trans ?_)
  calc ∑ k : Fin (n + 1), ((T.charmatrix.updateRow j (Pi.single i 1)) (σ k) k).natDegree
      ≤ ∑ _k : Fin (n + 1), 1 := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        by_cases hrow : σ k = j
        · subst hrow; rw [Matrix.updateRow_self]
          by_cases hcol : i = k
          · subst hcol; simp
          · simp [Pi.single_eq_of_ne (Ne.symm hcol)]
        · rw [Matrix.updateRow_ne hrow]; exact natDegree_charmatrix_apply_le_one T (σ k) k
    _ = n + 1 := by simp

private lemma map_eval_charmatrix {m : ℕ} (T : Matrix (Fin m) (Fin m) ℝ) (s : ℝ) :
    T.charmatrix.map (Polynomial.eval s) = s • (1 : Matrix (Fin m) (Fin m) ℝ) - T := by
  ext i j; by_cases hij : i = j <;> simp [hij, Matrix.charmatrix_apply_eq]

private lemma eval_sum_C_mul_adjugate {m : ℕ} (M : Matrix (Fin m) (Fin m) (Polynomial ℝ))
    (α t : Fin m → ℝ) (s : ℝ) :
    (∑ i : Fin m, ∑ j : Fin m, Polynomial.C (α i * t j) * M.adjugate i j).eval s =
      α ⬝ᵥ ((M.map (Polynomial.eval s)).adjugate *ᵥ t) := by
  have hadj : M.adjugate.map (Polynomial.eval s) = (M.map (Polynomial.eval s)).adjugate :=
    (Polynomial.evalRingHom s).map_adjugate M
  change (Polynomial.evalRingHom s) _ = _
  simp only [map_sum, map_mul, Polynomial.coe_evalRingHom, Polynomial.eval_C,
    dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hij : M.adjugate.map (Polynomial.eval s) i j = (M.map (Polynomial.eval s)).adjugate i j :=
    congrFun (congrFun hadj i) j
  rw [← hij, Matrix.map_apply]; ring

private lemma coprime_monic_reduce (P Q : Polynomial ℝ) (hQ : Q ≠ 0) :
    ∃ P₀ Q₀ : Polynomial ℝ,
      Q₀.Monic ∧ IsCoprime P₀ Q₀ ∧
      (P.natDegree ≤ Q.natDegree → P₀.natDegree ≤ Q₀.natDegree) ∧
      (∀ z : ℂ, Polynomial.aeval z Q₀ = 0 → Polynomial.aeval z Q = 0) ∧
      (∀ s : ℝ, Q.eval s ≠ 0 →
        Q₀.eval s ≠ 0 ∧ P.eval s / Q.eval s = P₀.eval s / Q₀.eval s) := by
  let g : Polynomial ℝ := EuclideanDomain.gcd P Q
  have hgQ : g ∣ Q := EuclideanDomain.gcd_dvd_right P Q
  have hgP : g ∣ P := EuclideanDomain.gcd_dvd_left P Q
  have hg0 : g ≠ 0 := fun h0 ↦ hQ (by simpa [h0] using hgQ)
  obtain ⟨P', hP'_mul⟩ := exists_eq_mul_left_of_dvd hgP
  obtain ⟨Q', hQ'_mul⟩ := exists_eq_mul_left_of_dvd hgQ
  have hQ'0 : Q' ≠ 0 := fun h0 ↦ hQ (by rw [hQ'_mul, h0, zero_mul])
  let c : ℝ := Q'.leadingCoeff
  have hc0 : c ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ'0
  let P₀ : Polynomial ℝ := P' * Polynomial.C c⁻¹
  let Q₀ : Polynomial ℝ := Q' * Polynomial.C c⁻¹
  have hfac : ∀ R R' : Polynomial ℝ, R = R' * g →
      R = (R' * Polynomial.C c⁻¹) * Polynomial.C c * g := fun R R' hR ↦ by
    rw [hR, mul_assoc R', ← Polynomial.C_mul, inv_mul_cancel₀ hc0, Polynomial.C_1, mul_one]
  refine ⟨P₀, Q₀, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
    exact mul_inv_cancel₀ hc0
  · have hbez : P * EuclideanDomain.gcdA P Q + Q * EuclideanDomain.gcdB P Q = g :=
      (EuclideanDomain.gcd_eq_gcd_ab P Q).symm
    have hbez' : (P' * EuclideanDomain.gcdA P Q + Q' * EuclideanDomain.gcdB P Q) * g = 1 * g := by
      calc (P' * EuclideanDomain.gcdA P Q + Q' * EuclideanDomain.gcdB P Q) * g
          = (P' * g) * EuclideanDomain.gcdA P Q + (Q' * g) * EuclideanDomain.gcdB P Q := by ring
        _ = 1 * g := by rw [← hP'_mul, ← hQ'_mul, hbez, one_mul]
    have hcop' := mul_right_cancel₀ hg0 hbez'
    refine ⟨EuclideanDomain.gcdA P Q * Polynomial.C c,
      EuclideanDomain.gcdB P Q * Polynomial.C c, ?_⟩
    calc (EuclideanDomain.gcdA P Q * Polynomial.C c) * P₀ +
          (EuclideanDomain.gcdB P Q * Polynomial.C c) * Q₀
        = (P' * EuclideanDomain.gcdA P Q + Q' * EuclideanDomain.gcdB P Q) *
            Polynomial.C (c * c⁻¹) := by dsimp [P₀, Q₀]; rw [Polynomial.C_mul]; ring
      _ = 1 := by simp [hcop', mul_inv_cancel₀ hc0]
  · intro hdeg
    rw [Polynomial.natDegree_mul_C (inv_ne_zero hc0)]
    by_cases hP'0 : P' = 0
    · simp [hP'0]
    · rw [Polynomial.natDegree_mul_C (inv_ne_zero hc0)]
      rw [hP'_mul, hQ'_mul, Polynomial.natDegree_mul hP'0 hg0,
        Polynomial.natDegree_mul hQ'0 hg0] at hdeg
      omega
  · intro z hz
    rw [hfac Q Q' hQ'_mul, map_mul, map_mul, hz, zero_mul, zero_mul]
  · intro s hQs
    have hQe : Q.eval s = Q₀.eval s * c * g.eval s := by
      rw [hfac Q Q' hQ'_mul, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C]
    have hPe : P.eval s = P₀.eval s * c * g.eval s := by
      rw [hfac P P' hP'_mul, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C]
    have hQ₀s : Q₀.eval s ≠ 0 := fun h0 ↦ hQs (by rw [hQe, h0, zero_mul, zero_mul])
    have hgs : g.eval s ≠ 0 := fun h0 ↦ hQs (by rw [hQe, h0, mul_zero])
    refine ⟨hQ₀s, ?_⟩
    rw [hPe, hQe]; field_simp [hQ₀s, hc0, hgs]

/-- Every univariate $\mathrm{ME}$ distribution admits a reduced rational Laplace--Stieltjes
transform `P / Q` on `[0, ∞)` with monic Hurwitz denominator `Q`, coprime `P` and `Q`, and
`P.natDegree ≤ Q.natDegree`. -/
theorem IsMatrixExponential.exists_coprime_rational_laplaceStieltjes {μ : Measure ℝ}
    (hμ : IsMatrixExponential μ) :
    ∃ P Q : Polynomial ℝ, Q.Monic ∧ IsCoprime P Q ∧ P.natDegree ≤ Q.natDegree ∧
      (∀ z : ℂ, Polynomial.aeval z Q = 0 → z.re < 0) ∧
      ∀ s : ℝ, 0 ≤ s → Q.eval s ≠ 0 ∧ laplaceStieltjes μ s = P.eval s / Q.eval s := by
  obtain ⟨_hsupp, m, hm, α, T, t, hT, _hp0, hL⟩ := hμ
  cases m with
  | zero => omega
  | succ n =>
    let m : ℕ := n + 1
    let p₀ : ℝ := 1 - α ⬝ᵥ ((-T)⁻¹ *ᵥ t)
    let Q₁ : Polynomial ℝ := T.charpoly
    let Npoly : Polynomial ℝ :=
      ∑ i : Fin m, ∑ j : Fin m, Polynomial.C (α i * t j) * T.charmatrix.adjugate i j
    let P₁ : Polynomial ℝ := Polynomial.C p₀ * Q₁ + Npoly
    have hQ₁_monic : Q₁.Monic := Matrix.charpoly_monic T
    have hQ₁_deg : Q₁.natDegree = m := by
      dsimp only [Q₁, m]; simp [Matrix.charpoly_natDegree_eq_dim]
    have hN_deg : Npoly.natDegree ≤ m := by
      refine (Polynomial.natDegree_sum_le _ _).trans
        ((Finset.fold_max_le (c := m)).mpr ⟨Nat.zero_le _, ?_⟩)
      intro i _
      refine (Polynomial.natDegree_sum_le _ _).trans
        ((Finset.fold_max_le (c := m)).mpr ⟨Nat.zero_le _, ?_⟩)
      intro j _
      exact (Polynomial.natDegree_C_mul_le _ _).trans (natDegree_adjugate_charmatrix_apply_le T i j)
    have hP₁_deg : P₁.natDegree ≤ Q₁.natDegree := by
      rw [hQ₁_deg]
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ hN_deg)
      exact (Polynomial.natDegree_C_mul_le _ _).trans hQ₁_deg.le
    have hQ₁_eval : ∀ s : ℝ, Q₁.eval s = (s • (1 : Matrix (Fin m) (Fin m) ℝ) - T).det :=
      fun s ↦ by
        rw [Matrix.eval_charpoly]; congr 1; ext i j; by_cases hij : i = j <;> simp [hij]
    have hQ₁_ne : ∀ s : ℝ, 0 ≤ s → Q₁.eval s ≠ 0 := fun s hs ↦ by
      rw [hQ₁_eval]
      exact isUnit_iff_ne_zero.mp
        ((Matrix.isUnit_iff_isUnit_det _).mp (IsHurwitzStable.isUnit_smul_one_sub hT hs))
    have hQ₁_rep : ∀ s : ℝ, 0 ≤ s → laplaceStieltjes μ s = P₁.eval s / Q₁.eval s := by
      intro s hs
      have hQs := hQ₁_ne s hs
      have hN_eval :
          Npoly.eval s = α ⬝ᵥ ((s • (1 : Matrix (Fin m) (Fin m) ℝ) - T).adjugate *ᵥ t) := by
        rw [eval_sum_C_mul_adjugate, map_eval_charmatrix]
      have hinv : (s • (1 : Matrix (Fin m) (Fin m) ℝ) - T)⁻¹ =
          (Q₁.eval s)⁻¹ • (s • (1 : Matrix (Fin m) (Fin m) ℝ) - T).adjugate := by
        rw [Matrix.inv_def, Ring.inverse_eq_inv', hQ₁_eval]
      rw [hL s hs]; dsimp only [P₁, p₀]
      rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, hN_eval, hinv,
        Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      field_simp [hQs]
    obtain ⟨P₀, Q₀, hQ₀_monic, hcop, hdeg_red, hroots_red, heval_red⟩ :=
      coprime_monic_reduce P₁ Q₁ hQ₁_monic.ne_zero
    refine ⟨P₀, Q₀, hQ₀_monic, hcop, hdeg_red hP₁_deg,
      fun z hz ↦ (Matrix.isHurwitzStable_iff.mp hT) z (hroots_red z hz), fun s hs ↦ ?_⟩
    obtain ⟨hQ₀s, hrat⟩ := heval_red s (hQ₁_ne s hs)
    exact ⟨hQ₀s, (hQ₁_rep s hs).trans hrat⟩

private lemma continuousOn_complexLaplace {μ : Measure ℝ} (hμ : IsSupportedOnNonneg μ) :
    ContinuousOn (fun w : ℂ ↦ ∫ x : ℝ, Complex.exp (-w * (x : ℂ)) ∂μ) {w : ℂ | 0 ≤ w.re} := by
  let _ := hμ.isProbabilityMeasure
  intro w₀ _hw₀
  refine tendsto_integral_filter_of_norm_le_const
    (Eventually.of_forall fun w ↦
      (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable)
    ⟨1, eventually_nhdsWithin_of_forall fun w (hw : 0 ≤ w.re) ↦ ?_⟩
    (Eventually.of_forall fun x ↦
      ((Complex.continuous_exp.comp (continuous_id.neg.mul continuous_const)).tendsto w₀).mono_left
        nhdsWithin_le_nhds)
  filter_upwards [hμ.ae_nonneg] with x hx
  rw [Complex.norm_exp, show (-w * (x : ℂ)).re = -w.re * x by simp, Real.exp_le_one_iff]
  nlinarith

private lemma differentiableOn_complexLaplace {μ : Measure ℝ} (hμ : IsSupportedOnNonneg μ) :
    DifferentiableOn ℂ (fun w : ℂ ↦ ∫ x : ℝ, Complex.exp (-w * (x : ℂ)) ∂μ) {w : ℂ | 0 < w.re} := by
  let _ := hμ.isProbabilityMeasure
  intro w₀ (hw₀ : 0 < w₀.re)
  let δ : ℝ := w₀.re / 2
  have hδ : 0 < δ := half_pos hw₀
  have hsub : ∀ w ∈ Metric.ball w₀ δ, δ < w.re := fun w hw ↦ by
    have h1 : ‖w - w₀‖ < δ := by simpa [dist_eq_norm] using Metric.mem_ball.mp hw
    have h2 : |w.re - w₀.re| ≤ ‖w - w₀‖ := by
      simpa [Complex.sub_re, Real.norm_eq_abs] using Complex.abs_re_le_norm (w - w₀)
    have hlt := (abs_lt.mp (lt_of_le_of_lt h2 h1)).1
    dsimp only [δ] at hlt ⊢; linarith
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := fun w x ↦ Complex.exp (-w * (x : ℂ)))
    (F' := fun w x ↦ -(x : ℂ) * Complex.exp (-w * (x : ℂ)))
    (bound := fun _ ↦ δ⁻¹) (Metric.ball_mem_nhds w₀ hδ)
    (Eventually.of_forall fun _ ↦
      (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable)
    ?_ ((Complex.continuous_ofReal.neg.mul (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal))).aestronglyMeasurable)
    ?_ (integrable_const δ⁻¹)
    (Eventually.of_forall fun x w _ ↦ ?_)).2.differentiableAt.differentiableWithinAt
  · refine Integrable.mono' (integrable_const (1 : ℝ))
      (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable ?_
    filter_upwards [hμ.ae_nonneg] with x hx
    rw [Complex.norm_exp, show (-w₀ * (x : ℂ)).re = -w₀.re * x by simp, Real.exp_le_one_iff]
    nlinarith
  · filter_upwards [hμ.ae_nonneg] with x hx w hw
    have hwre : δ < w.re := hsub w hw
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hx, Complex.norm_exp,
      show (-w * (x : ℂ)).re = -w.re * x by simp]
    have hexp_le : Real.exp (-w.re * x) ≤ Real.exp (-δ * x) := Real.exp_le_exp.mpr (by nlinarith)
    have hlin : δ * x ≤ Real.exp (δ * x) := by linarith [Real.add_one_le_exp (δ * x)]
    calc x * Real.exp (-w.re * x) ≤ x * Real.exp (-δ * x) := mul_le_mul_of_nonneg_left hexp_le hx
      _ = δ⁻¹ * ((δ * x) * Real.exp (-δ * x)) := by field_simp [hδ.ne']
      _ ≤ δ⁻¹ * (Real.exp (δ * x) * Real.exp (-δ * x)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlin (Real.exp_pos _).le)
            (inv_nonneg.mpr hδ.le)
      _ = δ⁻¹ := by rw [← Real.exp_add, show δ * x + -δ * x = 0 by ring, Real.exp_zero, mul_one]
  · simpa [mul_comm] using (((hasDerivAt_id w).neg.mul_const (x : ℂ)).cexp)

private lemma differentiable_aeval_complex (P : Polynomial ℝ) :
    Differentiable ℂ (fun w : ℂ ↦ Polynomial.aeval w P) := by
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq => simp only [map_add]; exact ihp.add ihq
  | monomial n a =>
    simp only [Polynomial.aeval_monomial]
    exact (differentiable_const _).mul (differentiable_id.pow n)

private lemma aeval_ofReal_eq_ofReal_eval (P : Polynomial ℝ) (t : ℝ) :
    Polynomial.aeval (t : ℂ) P = ((P.eval t : ℝ) : ℂ) := by
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq => simp [map_add, ihp, ihq]
  | monomial n a => simp [Polynomial.aeval_monomial]

private lemma tendsto_inv_nat_add_one_atTop_zero :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
  tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

private lemma hurwitz_roots_of_coprime_rational_laplaceStieltjes {μ : Measure ℝ}
    (hsupp : IsSupportedOnNonneg μ) {P₀ Q₀ : Polynomial ℝ}
    (hcop : IsCoprime P₀ Q₀)
    (hPQ : ∀ s : ℝ, 0 ≤ s → Q₀.eval s ≠ 0 ∧ laplaceStieltjes μ s = P₀.eval s / Q₀.eval s) :
    ∀ z : ℂ, Polynomial.aeval z Q₀ = 0 → z.re < 0 := by
  intro z hz; by_contra! hz_re
  let F : ℂ → ℂ := fun w ↦ ∫ x : ℝ, Complex.exp (-w * (x : ℂ)) ∂μ
  let G : ℂ → ℂ := fun w ↦ F w * Polynomial.aeval w Q₀ - Polynomial.aeval w P₀
  let U : Set ℂ := {w : ℂ | 0 < w.re}
  have hQ_diff := differentiable_aeval_complex Q₀
  have hP_diff := differentiable_aeval_complex P₀
  have hG_an : AnalyticOnNhd ℂ G U :=
    (((differentiableOn_complexLaplace hsupp).mul hQ_diff.differentiableOn).sub
      hP_diff.differentiableOn).analyticOnNhd (isOpen_lt continuous_const Complex.continuous_re)
  have hG_real : ∀ t : ℝ, 0 < t → G (t : ℂ) = 0 := by
    intro t ht; obtain ⟨hQt, hrat⟩ := hPQ t ht.le
    have hFt : F (t : ℂ) = (laplaceStieltjes μ t : ℂ) := by
      dsimp only [F]
      have hint : (fun x : ℝ ↦ Complex.exp (-(t : ℂ) * (x : ℂ))) =
          fun x : ℝ ↦ Complex.ofRealCLM (Real.exp (-t * x)) := by
        funext x; rw [← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_exp]; rfl
      rw [hint, Complex.ofRealCLM.integral_comp_comm (hsupp.integrable_exp_neg_mul ht.le),
        laplaceStieltjes_def]; rfl
    dsimp only [G]
    rw [hFt, aeval_ofReal_eq_ofReal_eval, aeval_ofReal_eq_ofReal_eval,
      ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.ofReal_eq_zero,
      hrat, div_mul_cancel₀ _ hQt, sub_self]
  have hfreq : ∃ᶠ w in 𝓝[≠] (1 : ℂ), G w = 0 := by
    let seq : ℕ → ℂ := fun n ↦ ((1 + ((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)
    have htend : Tendsto seq atTop (𝓝[≠] (1 : ℂ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨(Complex.continuous_ofReal.tendsto 1).comp (by
        simpa using tendsto_const_nhds.add tendsto_inv_nat_add_one_atTop_zero),
        Eventually.of_forall fun n h1 ↦ ?_⟩
      have hre := congrArg Complex.re h1
      simp only [seq, Complex.ofReal_re, Complex.one_re] at hre
      have hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
      linarith
    exact htend.frequently (Eventually.of_forall fun (n : ℕ) ↦
      hG_real (1 + ((n : ℝ) + 1)⁻¹) (by positivity)).frequently
  have hG_U : EqOn G 0 U :=
    hG_an.eqOn_of_preconnected_of_frequently_eq analyticOnNhd_const
      (convex_halfSpace_gt Complex.reCLM.isLinear 0).isPreconnected (by simp [U]) hfreq
  have hG_cont : ContinuousOn G {w : ℂ | 0 ≤ w.re} :=
    ((continuousOn_complexLaplace hsupp).mul hQ_diff.continuous.continuousOn).sub
      hP_diff.continuous.continuousOn
  have hGz : G z = 0 := by
    let seq : ℕ → ℂ := fun n ↦ z + ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)
    have hseq_re : ∀ n : ℕ, (seq n).re = z.re + ((n : ℝ) + 1)⁻¹ := fun n ↦ by
      simp only [seq, Complex.add_re, Complex.ofReal_re]
    have hseq_U : ∀ n : ℕ, seq n ∈ U := fun n ↦ by
      rw [Set.mem_ofPred_eq, hseq_re]
      have : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
      linarith
    have htend : Tendsto seq atTop (𝓝[{w : ℂ | 0 ≤ w.re}] z) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall fun n ↦ ?_⟩
      · simpa [seq] using tendsto_const_nhds.add
          ((Complex.continuous_ofReal.tendsto 0).comp tendsto_inv_nat_add_one_atTop_zero)
      · rw [Set.mem_ofPred_eq, hseq_re]
        have : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
        linarith
    have hlim : Tendsto (G ∘ seq) atTop (𝓝 (G z)) := ((hG_cont z hz_re).tendsto).comp htend
    rw [show G ∘ seq = fun _ ↦ (0 : ℂ) from funext fun n ↦ hG_U (hseq_U n)] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  have hPz : Polynomial.aeval z P₀ = 0 := by
    dsimp only [G] at hGz; rw [hz, mul_zero, zero_sub, neg_eq_zero] at hGz; exact hGz
  obtain ⟨A, B, hAB⟩ := hcop
  have h1 := congrArg (Polynomial.aeval z) hAB
  simp only [map_add, map_mul, hPz, hz, mul_zero, add_zero, map_one] at h1
  exact zero_ne_one h1

private lemma tendsto_finset_sum_nhds {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (a : ι → ℝ)
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun x : ℝ ↦ ∑ i ∈ s, f i x) atTop (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert b s hb ih =>
    simp only [Finset.sum_insert hb]
    exact (hf b (Finset.mem_insert_self b s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_eval_div_eval_of_monic_of_natDegree_le {P₀ Q₀ : Polynomial ℝ}
    (hQ₀ : Q₀.Monic) (hdeg : P₀.natDegree ≤ Q₀.natDegree) :
    Tendsto (fun s : ℝ ↦ P₀.eval s / Q₀.eval s) atTop (𝓝 (P₀.coeff Q₀.natDegree)) := by
  let d : ℕ := Q₀.natDegree
  have hQ_sum : ∀ s : ℝ, Q₀.eval s = s ^ d + ∑ j ∈ Finset.range d, Q₀.coeff j * s ^ j := fun s ↦ by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_self d), Finset.sum_range_succ,
      show Q₀.coeff d = 1 from hQ₀, one_mul, add_comm]
  have hP_sum : ∀ s : ℝ,
      P₀.eval s = P₀.coeff d * s ^ d + ∑ j ∈ Finset.range d, P₀.coeff j * s ^ j := fun s ↦ by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg), Finset.sum_range_succ, add_comm]
  have hterm : ∀ j ∈ Finset.range d, Tendsto (fun s : ℝ ↦ s ^ j / s ^ d) atTop (𝓝 0) := by
    intro j hj; have hjd : j < d := Finset.mem_range.mp hj
    have hpow : Tendsto (fun s : ℝ ↦ (s⁻¹) ^ (d - j)) atTop (𝓝 0) := by
      have h0 := (tendsto_inv_atTop_zero (𝕜 := ℝ)).pow (d - j)
      rwa [zero_pow (Nat.sub_ne_zero_of_lt hjd)] at h0
    refine hpow.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    nth_rw 2 [(Nat.add_sub_of_le hjd.le).symm]; rw [pow_add, inv_pow]; field_simp [hs.ne']
  have hQ_lim : Tendsto (fun s : ℝ ↦ Q₀.eval s / s ^ d) atTop (𝓝 1) := by
    have hlim0 : Tendsto (fun s : ℝ ↦ 1 + ∑ j ∈ Finset.range d, Q₀.coeff j * (s ^ j / s ^ d))
        atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add (tendsto_finset_sum_nhds (Finset.range d) _ _
        fun j hj ↦ (hterm j hj).const_mul (Q₀.coeff j))
    refine hlim0.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    rw [hQ_sum, add_div, div_self (pow_ne_zero d hs.ne'), Finset.sum_div]
    exact congrArg (1 + ·) (Finset.sum_congr rfl fun j _ ↦ by ring)
  have hP_lim : Tendsto (fun s : ℝ ↦ P₀.eval s / s ^ d) atTop (𝓝 (P₀.coeff d)) := by
    have hlim0 :
        Tendsto (fun s : ℝ ↦ P₀.coeff d + ∑ j ∈ Finset.range d, P₀.coeff j * (s ^ j / s ^ d))
          atTop (𝓝 (P₀.coeff d)) := by
      simpa using tendsto_const_nhds.add (tendsto_finset_sum_nhds (Finset.range d) _ _
        fun j hj ↦ (hterm j hj).const_mul (P₀.coeff j))
    refine hlim0.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    rw [hP_sum, add_div, mul_div_cancel_right₀ _ (pow_ne_zero d hs.ne'), Finset.sum_div]
    exact congrArg (P₀.coeff d + ·) (Finset.sum_congr rfl fun j _ ↦ by ring)
  have hdiv := hP_lim.div hQ_lim one_ne_zero; rw [div_one] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
  dsimp only [Pi.div_apply]; field_simp [pow_ne_zero d hs.ne']

/-- Converse rational characterization of univariate $\mathrm{ME}$: a probability measure supported
on `[0, ∞)` whose Laplace--Stieltjes transform agrees on `[0, ∞)` with a proper rational function
`P / Q` without poles on `[0, ∞)` belongs to `meClass`. -/
theorem isMatrixExponential_of_rational_laplaceStieltjes {μ : Measure ℝ}
    (hsupp : IsSupportedOnNonneg μ) {P Q : Polynomial ℝ}
    (hPQ : ∀ s : ℝ, 0 ≤ s → Q.eval s ≠ 0 ∧ laplaceStieltjes μ s = P.eval s / Q.eval s)
    (hdeg : P.natDegree ≤ Q.natDegree) :
    IsMatrixExponential μ := by
  let _ := hsupp.isProbabilityMeasure
  have hQ_ne0 : Q ≠ 0 := fun h0 ↦ (hPQ 0 le_rfl).1 (by simp [h0])
  obtain ⟨P₀, Q₀, hQ₀_monic, hcop, hdeg_red, _hroots, heval_red⟩ :=
    coprime_monic_reduce P Q hQ_ne0
  have hdeg₀ : P₀.natDegree ≤ Q₀.natDegree := hdeg_red hdeg
  have hPQ₀ : ∀ s : ℝ, 0 ≤ s → Q₀.eval s ≠ 0 ∧ laplaceStieltjes μ s = P₀.eval s / Q₀.eval s := by
    intro s hs; obtain ⟨hQs, hLs⟩ := hPQ s hs; obtain ⟨hQ₀s, hrat⟩ := heval_red s hQs
    exact ⟨hQ₀s, hLs.trans hrat⟩
  have hhurw_roots := hurwitz_roots_of_coprime_rational_laplaceStieltjes hsupp hcop hPQ₀
  cases hd : Q₀.natDegree with
  | zero =>
    have hQ₀_eq : Q₀ = 1 := Polynomial.eq_one_of_monic_natDegree_zero hQ₀_monic hd
    have hP₀_eq : P₀ = Polynomial.C (P₀.coeff 0) :=
      Polynomial.eq_C_of_natDegree_le_zero (hd ▸ hdeg₀)
    have hp0 : P₀.coeff 0 = 1 := by
      have h0 := (hPQ₀ 0 le_rfl).2
      rw [laplaceStieltjes_zero, hQ₀_eq, hP₀_eq] at h0; simpa using h0.symm
    let T : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ -1
    have hT : T.IsHurwitzStable := by
      rw [Matrix.isHurwitzStable_iff]; intro z hz
      have hchar : T.charpoly = Polynomial.X + 1 := by
        rw [Matrix.charpoly, Matrix.det_fin_one, Matrix.charmatrix_apply_eq]
        simp [T, sub_eq_add_neg]
      rw [hchar, map_add, Polynomial.aeval_X, map_one] at hz
      rw [eq_neg_of_add_eq_zero_left hz]; norm_num
    refine ⟨hsupp, 1, le_rfl, 0, T, 1, hT, by simp, fun s hs ↦ ?_⟩
    have hLs := (hPQ₀ s hs).2; rw [hQ₀_eq, hP₀_eq, hp0] at hLs; simpa using hLs
  | succ k =>
    let m : ℕ := k + 1
    have hm_deg : Q₀.natDegree = m := hd
    let p₀ : ℝ := P₀.coeff m
    have hp₀_nn : 0 ≤ p₀ := by
      have hlim := tendsto_eval_div_eval_of_monic_of_natDegree_le hQ₀_monic hdeg₀
      rw [hm_deg] at hlim
      exact ge_of_tendsto
        (hlim.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun s hs ↦ ((hPQ₀ s hs).2).symm))
        ((eventually_ge_atTop (0 : ℝ)).mono fun s _ ↦ laplaceStieltjes_nonneg μ s)
    let R : Polynomial ℝ := P₀ - Polynomial.C p₀ * Q₀
    have hR_coeff : ∀ n : ℕ, m ≤ n → R.coeff n = 0 := by
      intro n hn; dsimp only [R]; rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      rcases eq_or_lt_of_le hn with rfl | hgt
      · simp [p₀, show Q₀.coeff m = 1 by rw [← hm_deg]; exact hQ₀_monic]
      · simp [Polynomial.coeff_eq_zero_of_natDegree_lt ((hm_deg ▸ hdeg₀).trans_lt hgt),
          Polynomial.coeff_eq_zero_of_natDegree_lt (hm_deg ▸ hgt)]
    have hR_eval : ∀ s : ℝ, R.eval s = ∑ j : Fin m, R.coeff j.val * s ^ j.val := fun s ↦ by
      rw [Polynomial.eval_eq_sum_range' (n := m) (by
        by_contra! hle
        exact Polynomial.leadingCoeff_ne_zero.mpr (fun hR0 ↦ by simp [hR0] at hle)
          (hR_coeff R.natDegree hle)), Finset.sum_range]
    let c : Fin m → ℝ := fun j ↦ Q₀.coeff (k - j.val)
    let T : Matrix (Fin m) (Fin m) ℝ := Matrix.kostantCompanion c
    have hrev_j : ∀ j : Fin m, c (Fin.rev j) = Q₀.coeff j.val := fun j ↦ by
      dsimp only [c, Fin.rev]; congr 1; omega
    have hcharT : T.charpoly = Q₀ := by
      rw [Matrix.charpoly_kostantCompanion]
      have hsum : (∑ j : Fin m, Polynomial.C (c (Fin.rev j)) * Polynomial.X ^ j.val) =
          ∑ j ∈ Finset.range m, Polynomial.C (Q₀.coeff j) * Polynomial.X ^ j := by
        rw [Finset.sum_range]; exact Finset.sum_congr rfl fun j _ ↦ by rw [hrev_j]
      rw [hsum, add_comm]
      have hQ_range := Polynomial.as_sum_range' Q₀ Q₀.natDegree.succ (Nat.lt_succ_self _)
      rw [Finset.sum_range_succ, Polynomial.coeff_natDegree,
        show Q₀.leadingCoeff = 1 from hQ₀_monic] at hQ_range
      simp only [hm_deg, ← Polynomial.C_mul_X_pow_eq_monomial, map_one, one_mul] at hQ_range
      exact hQ_range.symm
    have hT : T.IsHurwitzStable := by rw [Matrix.isHurwitzStable_iff, hcharT]; exact hhurw_roots
    let t : Fin m → ℝ := Pi.single (Fin.last k) 1
    let α : Fin m → ℝ := fun j ↦ R.coeff j.val
    have hres_formula : ∀ s : ℝ, 0 ≤ s →
        α ⬝ᵥ ((s • (1 : Matrix (Fin m) (Fin m) ℝ) - T)⁻¹ *ᵥ t) = R.eval s / Q₀.eval s := by
      intro s hs; have hQs := (hPQ₀ s hs).1
      let w : Fin m → ℝ := fun j ↦ s ^ j.val / Q₀.eval s
      have hsys : (s • (1 : Matrix (Fin m) (Fin m) ℝ) - T) *ᵥ w = t := by
        ext i; by_cases hilast : i.val = k
        · have hi_eq : i = Fin.last k := Fin.ext hilast; subst hi_eq
          have hQ_expand : Q₀.eval s = s ^ m + ∑ j : Fin m, Q₀.coeff j.val * s ^ j.val := by
            nth_rw 1 [← hcharT, Matrix.charpoly_kostantCompanion]
            change (Polynomial.evalRingHom s) _ = _
            rw [map_add, map_pow, map_sum, Polynomial.coe_evalRingHom, Polynomial.eval_X]
            congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
              Polynomial.eval_X, hrev_j]
          have hsum_div : (∑ j : Fin m, Q₀.coeff j.val * (s ^ j.val / Q₀.eval s)) =
              (∑ j : Fin m, Q₀.coeff j.val * s ^ j.val) / Q₀.eval s := by
            rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ ↦ by ring
          have hrow_last : ((s • (1 : Matrix (Fin m) (Fin m) ℝ) - T) *ᵥ w) (Fin.last k) =
              s * w (Fin.last k) + ∑ j : Fin m, Q₀.coeff j.val * w j := by
            simp only [T, Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.smul_apply,
              Matrix.one_apply, smul_eq_mul, Matrix.kostantCompanion_apply_last, sub_neg_eq_add,
              hrev_j, add_mul, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, ite_mul,
              zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
          rw [hrow_last]; simp only [t, Pi.single_eq_same, w]
          rw [hsum_div, Fin.val_last, ← mul_div_assoc, ← add_div, ← pow_succ']
          change (s ^ m + ∑ j : Fin m, Q₀.coeff j.val * s ^ j.val) / Q₀.eval s = 1
          rw [← hQ_expand, div_self hQs]
        · have hilt : i.val < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) hilast
          have hne_last : i ≠ Fin.last k := fun h ↦ hilast (congrArg Fin.val h)
          simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply,
            Pi.smul_apply, smul_eq_mul, t, Pi.single_eq_of_ne hne_last]
          let inext : Fin m := ⟨i.val + 1, by omega⟩
          have hTw : (T *ᵥ w) i = w inext := by
            rw [Matrix.mulVec, dotProduct, Fintype.sum_eq_single inext]
            · dsimp only [T]; simp [inext, Matrix.kostantCompanion_apply_of_val_succ_eq]
            · intro j hj; dsimp only [T]
              rw [Matrix.kostantCompanion_apply_of_val_succ_lt c (by omega)
                (fun h ↦ hj (Fin.ext h.symm)), zero_mul]
          rw [hTw]; dsimp only [w, inext]; rw [pow_succ', mul_div_assoc, sub_self]
      have hdet : IsUnit (s • (1 : Matrix (Fin m) (Fin m) ℝ) - T).det :=
        (Matrix.isUnit_iff_isUnit_det _).mp (IsHurwitzStable.isUnit_smul_one_sub hT hs)
      have hinv_w : (s • (1 : Matrix (Fin m) (Fin m) ℝ) - T)⁻¹ *ᵥ t = w := by
        rw [← hsys, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
      rw [hinv_w, hR_eval, Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [α, w]; ring
    have h0_term : 1 - α ⬝ᵥ ((-T)⁻¹ *ᵥ t) = p₀ := by
      have h0 := hres_formula 0 le_rfl; rw [zero_smul, zero_sub] at h0
      have hL0 := (hPQ₀ 0 le_rfl).2; rw [laplaceStieltjes_zero] at hL0
      rw [h0, show R.eval 0 = P₀.eval 0 - p₀ * Q₀.eval 0 by simp [R], sub_div,
        mul_div_cancel_right₀ _ (hPQ₀ 0 le_rfl).1, ← hL0]; ring
    refine ⟨hsupp, m, by omega, α, T, t, hT, by rw [h0_term]; exact hp₀_nn, fun s hs ↦ ?_⟩
    rw [h0_term, hres_formula s hs, (hPQ₀ s hs).2,
      show R.eval s = P₀.eval s - p₀ * Q₀.eval s by simp [R], sub_div,
      mul_div_cancel_right₀ _ (hPQ₀ s hs).1]; ring

/-- **Rational Laplace--Stieltjes characterization of univariate $\mathrm{ME}$**: a Borel measure
`μ` on `ℝ` belongs to `meClass` if and only if it is a probability measure supported on `[0, ∞)`
whose Laplace--Stieltjes transform agrees on `[0, ∞)` with a proper rational function `P / Q`
having no poles on `[0, ∞)`. -/
theorem isMatrixExponential_iff_rational_laplaceStieltjes {μ : Measure ℝ} :
    IsMatrixExponential μ ↔
      IsSupportedOnNonneg μ ∧
        ∃ P Q : Polynomial ℝ,
          (∀ s : ℝ, 0 ≤ s → Q.eval s ≠ 0 ∧ laplaceStieltjes μ s = P.eval s / Q.eval s) ∧
          P.natDegree ≤ Q.natDegree := by
  refine ⟨fun hμ ↦ ?_, fun ⟨hsupp, P, Q, hPQ, hdeg⟩ ↦
    isMatrixExponential_of_rational_laplaceStieltjes hsupp hPQ hdeg⟩
  obtain ⟨P, Q, _hmonic, _hcop, hdeg, _hroots, hPQ⟩ := hμ.exists_coprime_rational_laplaceStieltjes
  exact ⟨hμ.isSupportedOnNonneg, P, Q, hPQ, hdeg⟩

/-! ### 2. Univariate Phase-Type Distributions and Closure Laws -/

/-- A probability measure `μ` on `ℝ` is **phase-type** ($\mathrm{PH}$) if it is supported on
`[0, ∞)` and admits an `m`-state transient Markov subgenerator representation `(α, T)` (`m ≥ 1`)
with `α i ≥ 0`, `α ⬝ᵥ 1 ≤ 1`, and
`laplaceStieltjes μ s = (1 - α ⬝ᵥ 1) + α ⬝ᵥ ((s • 1 - T)⁻¹ *ᵥ (-(T *ᵥ 1)))` for all `s ≥ 0`. -/
@[expose] def IsPhaseType (μ : Measure ℝ) : Prop :=
  IsSupportedOnNonneg μ ∧
    ∃ (m : ℕ) (_ : 1 ≤ m) (α : Fin m → ℝ) (T : Matrix (Fin m) (Fin m) ℝ),
      IsTransientSubgenerator T ∧ (∀ i, 0 ≤ α i) ∧ α ⬝ᵥ 1 ≤ 1 ∧
        ∀ s : ℝ, 0 ≤ s →
          laplaceStieltjes μ s = (1 - α ⬝ᵥ 1) + α ⬝ᵥ ((s • 1 - T)⁻¹ *ᵥ (-(T *ᵥ 1)))

/-- Definitional unfolding of `IsPhaseType`. -/
theorem isPhaseType_def (μ : Measure ℝ) :
    IsPhaseType μ ↔
      IsSupportedOnNonneg μ ∧
        ∃ (m : ℕ) (_ : 1 ≤ m) (α : Fin m → ℝ) (T : Matrix (Fin m) (Fin m) ℝ),
          IsTransientSubgenerator T ∧ (∀ i, 0 ≤ α i) ∧ α ⬝ᵥ 1 ≤ 1 ∧
            ∀ s : ℝ, 0 ≤ s →
              laplaceStieltjes μ s = (1 - α ⬝ᵥ 1) + α ⬝ᵥ ((s • 1 - T)⁻¹ *ᵥ (-(T *ᵥ 1))) :=
  Iff.rfl

@[grind =]
theorem isPhaseType_iff {μ : Measure ℝ} :
    IsPhaseType μ ↔
      IsSupportedOnNonneg μ ∧
        ∃ (m : ℕ) (_ : 1 ≤ m) (α : Fin m → ℝ) (T : Matrix (Fin m) (Fin m) ℝ),
          IsTransientSubgenerator T ∧ (∀ i, 0 ≤ α i) ∧ α ⬝ᵥ 1 ≤ 1 ∧
            ∀ s : ℝ, 0 ≤ s →
              laplaceStieltjes μ s = (1 - α ⬝ᵥ 1) + α ⬝ᵥ ((s • 1 - T)⁻¹ *ᵥ (-(T *ᵥ 1))) :=
  Iff.rfl

/-- Extract `IsSupportedOnNonneg μ` from `IsPhaseType μ`. -/
theorem IsPhaseType.isSupportedOnNonneg {μ : Measure ℝ} (hμ : IsPhaseType μ) :
    IsSupportedOnNonneg μ :=
  hμ.1

/-- The set $\mathrm{PH}$ of univariate phase-type probability measures on `ℝ`. -/
@[expose] def phClass : Set (Measure ℝ) :=
  {μ | IsPhaseType μ}

/-- Definitional unfolding of `phClass`. -/
theorem phClass_def : phClass = {μ | IsPhaseType μ} :=
  rfl

@[simp, grind =]
theorem mem_phClass_iff {μ : Measure ℝ} : μ ∈ phClass ↔ IsPhaseType μ :=
  Iff.rfl

/-- Every univariate phase-type distribution is matrix-exponential: $\mathrm{PH} \subseteq
\mathrm{ME}$. -/
theorem phClass_subset_meClass : phClass ⊆ meClass := by
  intro μ hμ
  obtain ⟨hsupp, m, hm, α, T, hT, _hα_nn, hα1, hL⟩ := hμ
  refine ⟨hsupp, m, hm, α, T, -(T *ᵥ 1), hT.2.2.2, ?_, ?_⟩
  · rw [hT.neg_inv_mulVec_neg_mulVec_one]
    linarith
  · intro s hs
    rw [hT.neg_inv_mulVec_neg_mulVec_one]
    exact hL s hs

/-- The Dirac point mass at `0` belongs to `phClass`. -/
theorem dirac_zero_mem_phClass : Measure.dirac (0 : ℝ) ∈ phClass := by
  let T : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ -1
  have hT : IsTransientSubgenerator T := by
    refine ⟨?_, fun i ↦ by fin_cases i; simp [T],
      fun i ↦ by fin_cases i; simp [T, Matrix.mulVec, dotProduct], ?_⟩
    · intro i j hij
      fin_cases i; fin_cases j
      exact absurd rfl hij
    · rw [Matrix.isHurwitzStable_iff]
      intro z hz
      have hchar : T.charpoly = Polynomial.X + 1 := by
        rw [Matrix.charpoly, Matrix.det_fin_one, Matrix.charmatrix_apply_eq]
        simp [T, sub_eq_add_neg]
      rw [hchar, map_add, Polynomial.aeval_X, map_one] at hz
      have hz1 : z = -1 := eq_neg_of_add_eq_zero_left hz
      rw [hz1]
      norm_num
  refine ⟨isSupportedOnNonneg_dirac_zero, 1, le_rfl, 0, T, hT, fun _ ↦ le_rfl, by simp,
    fun s _hs ↦ ?_⟩
  simp

private lemma integral_Ioi_exp_neg_mul_rate {r s : ℝ} (hr : 0 < r) (hs : 0 ≤ s) :
    ∫ x in Ioi (0 : ℝ), Real.exp (-s * x) * (r * Real.exp (-r * x)) = r / (s + r) := by
  have hsr : 0 < s + r := by linarith
  let F : ℝ → ℝ := fun x ↦ -(r / (s + r)) * Real.exp (-(s + r) * x)
  have hF_deriv : ∀ x ∈ Ici (0 : ℝ),
      HasDerivAt F (Real.exp (-s * x) * (r * Real.exp (-r * x))) x := by
    intro x _hx
    have h1 : HasDerivAt (fun u : ℝ ↦ -(s + r) * u) (-(s + r)) x := by
      simpa using (hasDerivAt_id x).const_mul (-(s + r))
    have h2 := (h1.exp).const_mul (-(r / (s + r)))
    refine h2.congr_deriv ?_
    have heq : -(s + r) * x = -s * x + -r * x := by ring
    rw [heq, Real.exp_add]
    field_simp [hsr.ne']
  have hF_int : IntegrableOn (fun x ↦ Real.exp (-s * x) * (r * Real.exp (-r * x))) (Ioi 0) := by
    have hbase : IntegrableOn (fun x ↦ r * Real.exp (-(s + r) * x)) (Ioi 0) :=
      (exp_neg_integrableOn_Ioi 0 hsr).const_mul r
    refine hbase.congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
    dsimp only
    have heq : -(s + r) * x = -s * x + -r * x := by ring
    rw [heq, Real.exp_add]
    ring
  have hF_tend : Tendsto F atTop (𝓝 0) := by
    have hneg : -(s + r) < 0 := neg_lt_zero.mpr hsr
    have harg : Tendsto (fun x : ℝ ↦ -(s + r) * x) atTop atBot := by
      simpa [mul_comm] using tendsto_id.atTop_mul_const_of_neg hneg
    simpa [F] using (Real.tendsto_exp_atBot.comp harg).const_mul (-(r / (s + r)))
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hF_deriv hF_int hF_tend
  simpa [F] using hftc

/-- Every exponential distribution on `(0, ∞)` with rate `r > 0` belongs to `phClass`. -/
theorem expMeasureReal_mem_phClass {r : ℝ} (hr : 0 < r) :
    (volume.restrict (Set.Ioi (0 : ℝ))).withDensity
      (fun x ↦ ENNReal.ofReal (r * Real.exp (-r * x))) ∈ phClass := by
  let dens : ℝ → ℝ := fun x ↦ r * Real.exp (-r * x)
  let μ : Measure ℝ := (volume.restrict (Ioi 0)).withDensity (fun x ↦ ENNReal.ofReal (dens x))
  have hdens_cont : Continuous dens :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have hdens_nn : ∀ x : ℝ, 0 ≤ dens x := fun x ↦ mul_nonneg hr.le (Real.exp_pos _).le
  have hdens_int : IntegrableOn dens (Ioi 0) := by
    have h0 : IntegrableOn (fun x ↦ r * Real.exp (-r * x)) (Ioi 0) :=
      (exp_neg_integrableOn_Ioi 0 hr).const_mul r
    exact h0
  have huniv : μ univ = 1 := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hofReal := ofReal_integral_eq_lintegral_ofReal hdens_int
      (ae_of_all _ fun x ↦ hdens_nn x)
    rw [← hofReal]
    have hint0 : ∫ x in Ioi 0, dens x = 1 := by
      have h0 := integral_Ioi_exp_neg_mul_rate hr le_rfl
      simpa [dens, hr.ne'] using h0
    rw [hint0, ENNReal.ofReal_one]
  have hprob : IsProbabilityMeasure μ := ⟨huniv⟩
  have hsupp : IsSupportedOnNonneg μ := by
    refine ⟨hprob, ?_⟩
    have hdisj : (Ici (0 : ℝ))ᶜ ∩ Ioi 0 = ∅ :=
      Set.ext fun x ↦ ⟨fun ⟨h1, h2⟩ ↦ h1 (le_of_lt h2), False.elim⟩
    rw [withDensity_apply _ measurableSet_Ici.compl,
      Measure.restrict_restrict measurableSet_Ici.compl, hdisj]
    simp
  let T : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ -r
  have hT : IsTransientSubgenerator T := by
    refine ⟨?_, fun i ↦ by fin_cases i; simp [T, hr],
      fun i ↦ by fin_cases i; simp [T, Matrix.mulVec, dotProduct, hr.le], ?_⟩
    · intro i j hij
      fin_cases i; fin_cases j
      exact absurd rfl hij
    · rw [Matrix.isHurwitzStable_iff]
      intro z hz
      have hchar : T.charpoly = Polynomial.X + Polynomial.C r := by
        rw [Matrix.charpoly, Matrix.det_fin_one, Matrix.charmatrix_apply_eq]
        simp [T, sub_eq_add_neg]
      rw [hchar, map_add, Polynomial.aeval_X, Polynomial.aeval_C] at hz
      have hzr : z = -(r : ℂ) := eq_neg_of_add_eq_zero_left hz
      rw [hzr]
      simp [hr]
  refine ⟨hsupp, 1, le_rfl, 1, T, hT, fun _ ↦ zero_le_one, by simp, fun s hs ↦ ?_⟩
  rw [laplaceStieltjes_def, TauCeti.Probability.integral_withDensity_ofReal
    hdens_cont.aemeasurable (ae_of_all _ hdens_nn) (fun x : ℝ ↦ Real.exp (-s * x))]
  have hlap : ∫ x in Ioi 0, dens x • Real.exp (-s * x) = r / (s + r) := by
    have h0 := integral_Ioi_exp_neg_mul_rate hr hs
    simpa [dens, smul_eq_mul, mul_comm] using h0
  rw [hlap]
  have hres : (s • (1 : Matrix (Fin 1) (Fin 1) ℝ) - T)⁻¹ =
      Matrix.of fun _ _ ↦ (s + r)⁻¹ := by
    have hsr : 0 < s + r := by linarith
    have hmul : (s • (1 : Matrix (Fin 1) (Fin 1) ℝ) - T) *
        (Matrix.of fun _ _ ↦ (s + r)⁻¹) = 1 := by
      ext i j
      rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
      simp only [T, Matrix.mul_apply, sub_eq_add_neg, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq,
        Matrix.neg_apply, Matrix.of_apply, smul_eq_mul, mul_one, neg_neg]
      exact mul_inv_cancel₀ hsr.ne'
    exact Matrix.inv_eq_right_inv hmul
  simp only [Pi.one_apply, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, one_mul, sub_self, zero_add, hres, Matrix.mulVec, Matrix.of_apply,
    Pi.neg_apply, T, div_eq_inv_mul]
  ring

/-- Mathlib's exponential distribution `ProbabilityTheory.expMeasure r` (`r > 0`) belongs to
`phClass`. -/
theorem expMeasure_mem_phClass {r : ℝ} (hr : 0 < r) :
    ProbabilityTheory.expMeasure r ∈ phClass := by
  let _ : IsProbabilityMeasure (ProbabilityTheory.expMeasure r) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure hr
  let μ : Measure ℝ :=
    (volume.restrict (Ioi (0 : ℝ))).withDensity
      (fun x ↦ ENNReal.ofReal (r * Real.exp (-r * x)))
  have hμ_ph : μ ∈ phClass := expMeasureReal_mem_phClass hr
  have hsupp_exp : IsSupportedOnNonneg (ProbabilityTheory.expMeasure r) := by
    have hae := TauCeti.Probability.ae_pos_expMeasure r
    rw [ae_iff] at hae
    exact ⟨inferInstance,
      measure_mono_null (fun x (hx : x ∉ Ici (0 : ℝ)) ↦ not_lt.mpr (le_of_not_ge hx)) hae⟩
  have heq : ProbabilityTheory.expMeasure r = μ := by
    refine ext_of_laplaceStieltjes_eq hsupp_exp hμ_ph.isSupportedOnNonneg fun s hs ↦ ?_
    have hlap_exp : laplaceStieltjes (ProbabilityTheory.expMeasure r) s = r / (s + r) := by
      have hmgf := TauCeti.Probability.mgf_id_expMeasure hr (t := -s) (by linarith)
      rw [mgf] at hmgf
      change ∫ x : ℝ, Real.exp (-s * id x) ∂ProbabilityTheory.expMeasure r = _
      rw [hmgf]
      ring
    have hlap_μ : laplaceStieltjes μ s = r / (s + r) := by
      have hcont : Continuous (fun x : ℝ ↦ r * Real.exp (-r * x)) :=
        continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
      dsimp only [μ]
      rw [laplaceStieltjes_def, TauCeti.Probability.integral_withDensity_ofReal
        hcont.aemeasurable
        (ae_of_all _ fun x ↦ mul_nonneg hr.le (Real.exp_pos _).le)
        (fun x : ℝ ↦ Real.exp (-s * x))]
      have h0 := integral_Ioi_exp_neg_mul_rate hr hs
      simpa [smul_eq_mul, mul_comm] using h0
    rw [hlap_exp, hlap_μ]
  rw [heq]
  exact hμ_ph

/-- Scaling a univariate phase-type distribution by a nonnegative constant `c ≥ 0` stays in
`phClass`. -/
theorem map_mul_mem_phClass {μ : Measure ℝ} (hμ : μ ∈ phClass) {c : ℝ} (hc : 0 ≤ c) :
    μ.map (fun x ↦ c * x) ∈ phClass := by
  obtain ⟨hsupp, m, hm, α, T, hT, hα_nn, hα1, hL⟩ := hμ
  let _ := hsupp.isProbabilityMeasure
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · have hdirac : μ.map (fun _ : ℝ ↦ (0 : ℝ)) = Measure.dirac 0 := by
      rw [Measure.map_const, measure_univ, one_smul]
    simpa [hdirac] using dirac_zero_mem_phClass
  · have hmeas : Measurable (fun x : ℝ ↦ c * x) := (continuous_const.mul continuous_id).measurable
    have hprob_map : IsProbabilityMeasure (μ.map (fun x ↦ c * x)) :=
      ⟨by rw [Measure.map_apply hmeas MeasurableSet.univ, preimage_univ, measure_univ]⟩
    have hsupp' : IsSupportedOnNonneg (μ.map (fun x ↦ c * x)) := by
      refine ⟨hprob_map, ?_⟩
      rw [Measure.map_apply hmeas measurableSet_Ici.compl]
      refine measure_mono_null
        (fun x (hx : x ∈ (fun x : ℝ ↦ c * x) ⁻¹' (Ici (0 : ℝ))ᶜ) ↦ ?_) hsupp.2
      simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_Ici] at hx ⊢
      exact fun hcx ↦ hx (mul_nonneg hc hcx)
    let T' : Matrix (Fin m) (Fin m) ℝ := c⁻¹ • T
    have hc_inv : 0 < c⁻¹ := inv_pos.mpr hc_pos
    have hT' : IsTransientSubgenerator T' := by
      refine ⟨fun i j hij ↦ mul_nonneg hc_inv.le (hT.1.offDiag hij),
        fun i ↦ mul_neg_of_pos_of_neg hc_inv (hT.2.1 i),
        fun i ↦ ?_, ?_⟩
      · simp only [T', Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
        exact mul_nonpos_of_nonneg_of_nonpos hc_inv.le (hT.2.2.1 i)
      · rw [Matrix.isHurwitzStable_iff_forall_eigenvector]
        intro z v hv hTv
        have hTv' : T.map (algebraMap ℝ ℂ) *ᵥ v = ((c : ℂ) * z) • v := by
          have hmap : T'.map (algebraMap ℝ ℂ) = (c⁻¹ : ℂ) • T.map (algebraMap ℝ ℂ) := by
            ext i j; simp [T']
          rw [hmap, Matrix.smul_mulVec] at hTv
          have hc_mul : (c : ℂ) * (c⁻¹ : ℂ) = 1 := by
            rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, mul_inv_cancel₀ hc_pos.ne',
              Complex.ofReal_one]
          calc T.map (algebraMap ℝ ℂ) *ᵥ v
              = ((c : ℂ) * (c⁻¹ : ℂ)) • (T.map (algebraMap ℝ ℂ) *ᵥ v) := by
                rw [hc_mul, one_smul]
            _ = (c : ℂ) • ((c⁻¹ : ℂ) • (T.map (algebraMap ℝ ℂ) *ᵥ v)) := by rw [smul_smul]
            _ = (c : ℂ) • (z • v) := by rw [hTv]
            _ = ((c : ℂ) * z) • v := by rw [smul_smul]
        have hhurw := hT.2.2.2
        rw [Matrix.isHurwitzStable_iff_forall_eigenvector] at hhurw
        have hre := hhurw ((c : ℂ) * z) v hv hTv'
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hre
        exact (mul_neg_iff.mp hre).resolve_right (fun h ↦ by linarith [h.1]) |>.2
    refine ⟨hsupp', m, hm, α, T', hT', hα_nn, hα1, fun s hs ↦ ?_⟩
    have hlap : laplaceStieltjes (μ.map (fun x ↦ c * x)) s = laplaceStieltjes μ (s * c) := by
      rw [laplaceStieltjes_def,
        integral_map (φ := fun x : ℝ ↦ c * x) (f := fun x : ℝ ↦ Real.exp (-s * x))
          hmeas.aemeasurable
          (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable,
        laplaceStieltjes_def]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      ring_nf
    rw [hlap, hL (s * c) (mul_nonneg hs hc)]
    congr 2
    have hmat : s • (1 : Matrix (Fin m) (Fin m) ℝ) - T' =
        c⁻¹ • ((s * c) • (1 : Matrix (Fin m) (Fin m) ℝ) - T) := by
      dsimp only [T']
      rw [smul_sub, smul_smul, inv_mul_eq_div, mul_div_cancel_right₀ _ hc_pos.ne']
    have ht' : -(T' *ᵥ (1 : Fin m → ℝ)) = c⁻¹ • (-(T *ᵥ 1)) := by
      simp [T', Matrix.smul_mulVec]
    have hdetA : IsUnit ((s * c) • (1 : Matrix (Fin m) (Fin m) ℝ) - T).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (hT.isUnit_sub_of_nonneg (mul_nonneg hs hc))
    have hinv_smul : (c⁻¹ • ((s * c) • (1 : Matrix (Fin m) (Fin m) ℝ) - T))⁻¹ =
        c • ((s * c) • (1 : Matrix (Fin m) (Fin m) ℝ) - T)⁻¹ := by
      refine Matrix.inv_eq_right_inv ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hc_pos.ne', one_smul,
        Matrix.mul_nonsing_inv _ hdetA]
    rw [hmat, ht', hinv_smul, Matrix.smul_mulVec, Matrix.mulVec_smul,
      smul_smul, mul_inv_cancel₀ hc_pos.ne', one_smul]

/-- The convolution `μ₁ ∗ μ₂` of two univariate phase-type distributions belongs to `phClass`. -/
theorem conv_mem_phClass {μ₁ μ₂ : Measure ℝ} (h₁ : μ₁ ∈ phClass) (h₂ : μ₂ ∈ phClass) :
    μ₁ ∗ μ₂ ∈ phClass := by
  obtain ⟨hsupp₁, m₁, hm₁, α₁, T₁, hT₁, hα₁_nn, hα₁_1, hL₁⟩ := h₁
  obtain ⟨hsupp₂, m₂, hm₂, α₂, T₂, hT₂, hα₂_nn, hα₂_1, hL₂⟩ := h₂
  let _ := hsupp₁.isProbabilityMeasure
  let _ := hsupp₂.isProbabilityMeasure
  have hadd_meas : Measurable (fun p : ℝ × ℝ ↦ p.1 + p.2) :=
    (continuous_fst.add continuous_snd).measurable
  have hsupp_conv : IsSupportedOnNonneg (μ₁ ∗ μ₂) := by
    refine ⟨inferInstance, ?_⟩
    change (Measure.map (fun p : ℝ × ℝ ↦ p.1 + p.2) (μ₁.prod μ₂)) (Ici (0 : ℝ))ᶜ = 0
    rw [Measure.map_apply hadd_meas measurableSet_Ici.compl]
    have hprod : (μ₁.prod μ₂) ((Ici (0 : ℝ))ᶜ ×ˢ univ ∪ univ ×ˢ (Ici (0 : ℝ))ᶜ) = 0 := by
      rw [← nonpos_iff_eq_zero]
      refine (measure_union_le _ _).trans ?_
      rw [Measure.prod_prod, Measure.prod_prod, hsupp₁.2, hsupp₂.2, zero_mul, mul_zero, add_zero]
    refine measure_mono_null
      (fun p (hp : p ∈ (fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' (Ici (0 : ℝ))ᶜ) ↦ ?_) hprod
    simp only [Set.mem_preimage, Set.mem_union, Set.mem_prod, Set.mem_compl_iff, Set.mem_Ici,
      Set.mem_univ, and_true, true_and] at hp ⊢
    by_contra! hnot
    exact hp (add_nonneg hnot.1 hnot.2)
  let t₁ : Fin m₁ → ℝ := -(T₁ *ᵥ 1)
  let t₂ : Fin m₂ → ℝ := -(T₂ *ᵥ 1)
  let p₁ : ℝ := 1 - α₁ ⬝ᵥ 1
  let p₂ : ℝ := 1 - α₂ ⬝ᵥ 1
  have ht₁_nn : ∀ i, 0 ≤ t₁ i := fun i ↦ neg_nonneg.mpr (hT₁.2.2.1 i)
  have ht₂_nn : ∀ i, 0 ≤ t₂ i := fun i ↦ neg_nonneg.mpr (hT₂.2.2.1 i)
  have hp₁_nn : 0 ≤ p₁ := sub_nonneg.mpr hα₁_1
  have hp₂_nn : 0 ≤ p₂ := sub_nonneg.mpr hα₂_1
  let e : Fin m₁ ⊕ Fin m₂ ≃ Fin (m₁ + m₂) := finSumFinEquiv
  let α_sum : Fin m₁ ⊕ Fin m₂ → ℝ := Sum.elim α₁ (p₁ • α₂)
  let T_sum : Matrix (Fin m₁ ⊕ Fin m₂) (Fin m₁ ⊕ Fin m₂) ℝ :=
    Matrix.fromBlocks T₁ (Matrix.vecMulVec t₁ α₂) 0 T₂
  let α : Fin (m₁ + m₂) → ℝ := α_sum ∘ e.symm
  let T : Matrix (Fin (m₁ + m₂)) (Fin (m₁ + m₂)) ℝ := Matrix.reindex e e T_sum
  have hT_sum_metz : T_sum.IsMetzler := by
    intro i j hij
    rcases i with i₁ | i₂ <;> rcases j with j₁ | j₂
    · exact hT₁.1.offDiag fun h ↦ hij (congrArg Sum.inl h)
    · exact mul_nonneg (ht₁_nn i₁) (hα₂_nn j₂)
    · simp [T_sum]
    · exact hT₂.1.offDiag fun h ↦ hij (congrArg Sum.inr h)
  have hT_sum_row : ∀ i, (T_sum *ᵥ 1) i ≤ 0 := by
    intro i
    rcases i with i₁ | i₂
    · have hrow1 : (T_sum *ᵥ 1) (Sum.inl i₁) = -p₂ * t₁ i₁ := by
        simp only [T_sum, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
          Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.vecMulVec_apply,
          Pi.one_apply, mul_one]
        have h1 : ∑ j : Fin m₁, T₁ i₁ j = -t₁ i₁ := by simp [t₁, Matrix.mulVec, dotProduct]
        have h2 : ∑ j : Fin m₂, t₁ i₁ * α₂ j = t₁ i₁ * (α₂ ⬝ᵥ 1) := by
          rw [← Finset.mul_sum]; simp [dotProduct]
        rw [h1, h2]
        dsimp only [p₂]
        ring
      rw [hrow1]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hp₂_nn) (ht₁_nn i₁)
    · have hrow2 : (T_sum *ᵥ 1) (Sum.inr i₂) = -t₂ i₂ := by
        simp [T_sum, t₂, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
      rw [hrow2]
      exact neg_nonpos.mpr (ht₂_nn i₂)
  have hT_sum_hurw : T_sum.IsHurwitzStable := by
    rw [Matrix.isHurwitzStable_iff, Matrix.charpoly_fromBlocks_zero₂₁]
    intro z hz
    rw [map_mul, mul_eq_zero] at hz
    rcases hz with hz₁ | hz₂
    · exact (Matrix.isHurwitzStable_iff.mp hT₁.2.2.2) z hz₁
    · exact (Matrix.isHurwitzStable_iff.mp hT₂.2.2.2) z hz₂
  have hT : IsTransientSubgenerator T := by
    refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, ?_⟩
    · simpa [T] using hT_sum_metz.offDiag fun h ↦ hij (e.symm.injective h)
    · rcases hi : e.symm i with i₁ | i₂
      · simpa [T, T_sum, hi] using hT₁.2.1 i₁
      · simpa [T, T_sum, hi] using hT₂.2.1 i₂
    · have hrow : (T *ᵥ 1) i = (T_sum *ᵥ 1) (e.symm i) := by
        simp only [T, Matrix.reindex_apply, Matrix.mulVec, dotProduct, Matrix.submatrix_apply,
          Pi.one_apply, mul_one]
        exact Equiv.sum_comp e.symm (fun j ↦ T_sum (e.symm i) j)
      rw [hrow]
      exact hT_sum_row (e.symm i)
    · rw [Matrix.isHurwitzStable_iff, Matrix.charpoly_reindex]
      exact Matrix.isHurwitzStable_iff.mp hT_sum_hurw
  have hα_nn : ∀ i, 0 ≤ α i := by
    intro i
    rcases hi : e.symm i with i₁ | i₂
    · simpa [α, α_sum, hi] using hα₁_nn i₁
    · simpa [α, α_sum, hi] using mul_nonneg hp₁_nn (hα₂_nn i₂)
  have hα_dot_1 : α ⬝ᵥ 1 = α₁ ⬝ᵥ 1 + p₁ * (α₂ ⬝ᵥ 1) := by
    simp only [α, dotProduct, Function.comp_apply, Pi.one_apply, mul_one]
    rw [Equiv.sum_comp e.symm α_sum, Fintype.sum_sum_type]
    simp [α_sum, Finset.mul_sum]
  have h1_sub_α : 1 - α ⬝ᵥ 1 = p₁ * p₂ := by
    rw [hα_dot_1]
    dsimp only [p₁, p₂]
    ring
  have hα1 : α ⬝ᵥ 1 ≤ 1 := by
    have hprod_nn : 0 ≤ p₁ * p₂ := mul_nonneg hp₁_nn hp₂_nn
    linarith
  refine ⟨hsupp_conv, m₁ + m₂, Nat.le_add_right_of_le hm₁, α, T, hT, hα_nn, hα1, fun s hs ↦ ?_⟩
  let w₂ : Fin m₂ → ℝ := (s • (1 : Matrix (Fin m₂) (Fin m₂) ℝ) - T₂)⁻¹ *ᵥ t₂
  let w₁ : Fin m₁ → ℝ :=
    (s • (1 : Matrix (Fin m₁) (Fin m₁) ℝ) - T₁)⁻¹ *ᵥ ((p₂ + α₂ ⬝ᵥ w₂) • t₁)
  let w_sum : Fin m₁ ⊕ Fin m₂ → ℝ := Sum.elim w₁ w₂
  have hdet₁ : IsUnit (s • (1 : Matrix (Fin m₁) (Fin m₁) ℝ) - T₁).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (hT₁.isUnit_sub_of_nonneg hs)
  have hdet₂ : IsUnit (s • (1 : Matrix (Fin m₂) (Fin m₂) ℝ) - T₂).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (hT₂.isUnit_sub_of_nonneg hs)
  have hw₂_eq : (s • (1 : Matrix (Fin m₂) (Fin m₂) ℝ) - T₂) *ᵥ w₂ = t₂ := by
    dsimp only [w₂]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet₂, Matrix.one_mulVec]
  have hw₁_eq : (s • (1 : Matrix (Fin m₁) (Fin m₁) ℝ) - T₁) *ᵥ w₁ = (p₂ + α₂ ⬝ᵥ w₂) • t₁ := by
    dsimp only [w₁]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet₁, Matrix.one_mulVec]
  have hsys : (s • (1 : Matrix (Fin (m₁ + m₂)) (Fin (m₁ + m₂)) ℝ) - T) *ᵥ (w_sum ∘ e.symm) =
      -(T *ᵥ 1) := by
    ext i
    have hleft :
        ((s • (1 : Matrix (Fin (m₁ + m₂)) (Fin (m₁ + m₂)) ℝ) - T) *ᵥ (w_sum ∘ e.symm)) i =
          ((s • (1 : Matrix (Fin m₁ ⊕ Fin m₂) (Fin m₁ ⊕ Fin m₂) ℝ) - T_sum) *ᵥ w_sum)
            (e.symm i) := by
      simp only [T, Function.comp_apply, Matrix.reindex_apply, Matrix.mulVec, dotProduct]
      rw [← Equiv.sum_comp e.symm
        (fun y ↦ ((s • (1 : Matrix (Fin m₁ ⊕ Fin m₂) (Fin m₁ ⊕ Fin m₂) ℝ) - T_sum)
          (e.symm i) y) * w_sum y)]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hix : e.symm i = e.symm x
      · have hx : i = x := e.symm.injective hix
        subst hx
        simp
      · have hx : i ≠ x := fun h ↦ hix (congrArg e.symm h)
        simp [hix, hx]
    have hright : (-(T *ᵥ 1)) i = (-(T_sum *ᵥ 1)) (e.symm i) := by
      simp only [T, Pi.neg_apply, Matrix.reindex_apply, Matrix.mulVec, dotProduct,
        Matrix.submatrix_apply, Pi.one_apply, mul_one]
      congr 1
      exact Equiv.sum_comp e.symm (fun j ↦ T_sum (e.symm i) j)
    rw [hleft, hright]
    rcases hi : e.symm i with i₁ | i₂
    · have hrow1 :
          ((s • (1 : Matrix (Fin m₁ ⊕ Fin m₂) (Fin m₁ ⊕ Fin m₂) ℝ) - T_sum) *ᵥ w_sum) (Sum.inl i₁) =
            p₂ * t₁ i₁ := by
        have h1 : s * w₁ i₁ - ∑ j : Fin m₁, T₁ i₁ j * w₁ j =
            ((s • (1 : Matrix (Fin m₁) (Fin m₁) ℝ) - T₁) *ᵥ w₁) i₁ := by
          rw [Matrix.sub_mulVec, Pi.sub_apply]
          simp [Matrix.mulVec, dotProduct, Matrix.one_apply]
        have h2 : ∑ j : Fin m₂, t₁ i₁ * α₂ j * w₂ j = t₁ i₁ * (α₂ ⬝ᵥ w₂) := by
          simp only [mul_assoc, dotProduct, Finset.mul_sum]
        have hexp :
            ((s • (1 : Matrix (Fin m₁ ⊕ Fin m₂) (Fin m₁ ⊕ Fin m₂) ℝ) - T_sum) *ᵥ w_sum)
              (Sum.inl i₁) =
              (s * w₁ i₁ - ∑ j : Fin m₁, T₁ i₁ j * w₁ j) -
                ∑ j : Fin m₂, t₁ i₁ * α₂ j * w₂ j := by
          rw [Matrix.sub_mulVec, Pi.sub_apply]
          simp [w_sum, T_sum, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply,
            Matrix.vecMulVec_apply]
          ring
        rw [hexp, h1, hw₁_eq, h2]
        simp only [Pi.smul_apply, smul_eq_mul]
        ring
      have hrhs1 : (-(T_sum *ᵥ 1)) (Sum.inl i₁) = p₂ * t₁ i₁ := by
        simp only [Pi.neg_apply, T_sum, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
          Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.vecMulVec_apply,
          Pi.one_apply, mul_one]
        have h1 : ∑ j : Fin m₁, T₁ i₁ j = -t₁ i₁ := by simp [t₁, Matrix.mulVec, dotProduct]
        have h2 : ∑ j : Fin m₂, t₁ i₁ * α₂ j = t₁ i₁ * (α₂ ⬝ᵥ 1) := by
          rw [← Finset.mul_sum]; simp [dotProduct]
        rw [h1, h2]
        dsimp only [p₂]
        ring
      rw [hrow1, hrhs1]
    · have hrow2 :
          ((s • (1 : Matrix (Fin m₁ ⊕ Fin m₂) (Fin m₁ ⊕ Fin m₂) ℝ) - T_sum) *ᵥ w_sum) (Sum.inr i₂) =
            t₂ i₂ := by
        have h2 : s * w₂ i₂ - ∑ j : Fin m₂, T₂ i₂ j * w₂ j =
            ((s • (1 : Matrix (Fin m₂) (Fin m₂) ℝ) - T₂) *ᵥ w₂) i₂ := by
          rw [Matrix.sub_mulVec, Pi.sub_apply]
          simp [Matrix.mulVec, dotProduct, Matrix.one_apply]
        have hexp :
            ((s • (1 : Matrix (Fin m₁ ⊕ Fin m₂) (Fin m₁ ⊕ Fin m₂) ℝ) - T_sum) *ᵥ w_sum)
              (Sum.inr i₂) =
              s * w₂ i₂ - ∑ j : Fin m₂, T₂ i₂ j * w₂ j := by
          rw [Matrix.sub_mulVec, Pi.sub_apply]
          simp [w_sum, T_sum, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]
        rw [hexp, h2, hw₂_eq]
      have hrhs2 : (-(T_sum *ᵥ 1)) (Sum.inr i₂) = t₂ i₂ := by
        simp [T_sum, t₂, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
      rw [hrow2, hrhs2]
  have hdet : IsUnit (s • (1 : Matrix (Fin (m₁ + m₂)) (Fin (m₁ + m₂)) ℝ) - T).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (hT.isUnit_sub_of_nonneg hs)
  have hinv_w :
      (s • (1 : Matrix (Fin (m₁ + m₂)) (Fin (m₁ + m₂)) ℝ) - T)⁻¹ *ᵥ (-(T *ᵥ 1)) =
        w_sum ∘ e.symm := by
    rw [← hsys, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  have hdot_w : α ⬝ᵥ (w_sum ∘ e.symm) = α₁ ⬝ᵥ w₁ + p₁ * (α₂ ⬝ᵥ w₂) := by
    simp only [α, dotProduct, Function.comp_apply]
    rw [Equiv.sum_comp e.symm (fun i ↦ α_sum i * w_sum i), Fintype.sum_sum_type]
    simp [α_sum, w_sum, Finset.mul_sum, mul_assoc]
  have hw₁_dot : α₁ ⬝ᵥ w₁ =
      (p₂ + α₂ ⬝ᵥ w₂) * (α₁ ⬝ᵥ ((s • (1 : Matrix (Fin m₁) (Fin m₁) ℝ) - T₁)⁻¹ *ᵥ t₁)) := by
    dsimp only [w₁]
    rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, mul_comm]
  have hconv_lap :
      laplaceStieltjes (μ₁ ∗ μ₂) s = laplaceStieltjes μ₁ s * laplaceStieltjes μ₂ s := by
    change laplaceStieltjes (Measure.map (fun p : ℝ × ℝ ↦ p.1 + p.2) (μ₁.prod μ₂)) s = _
    rw [laplaceStieltjes_def,
      integral_map (φ := fun p : ℝ × ℝ ↦ p.1 + p.2) (f := fun x : ℝ ↦ Real.exp (-s * x))
        hadd_meas.aemeasurable
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable]
    have hint_eq : (fun p : ℝ × ℝ ↦ Real.exp (-s * (p.1 + p.2))) =
        fun p : ℝ × ℝ ↦ Real.exp (-s * p.1) * Real.exp (-s * p.2) := by
      funext p
      rw [mul_add, Real.exp_add]
    rw [hint_eq,
      integral_prod_mul (fun x ↦ Real.exp (-s * x)) (fun y ↦ Real.exp (-s * y))]
    rfl
  rw [hconv_lap, hL₁ s hs, hL₂ s hs, h1_sub_α, hinv_w, hdot_w, hw₁_dot]
  dsimp only [p₁, p₂, t₁, t₂, w₂]
  ring

/-- Every hypoexponential distribution with strictly positive rates `r : Fin k → ℝ` belongs to
`phClass`. -/
theorem hypoexponentialMeasure_mem_phClass {k : ℕ} {r : Fin k → ℝ} (hr : ∀ i, 0 < r i) :
    TauCeti.Probability.hypoexponentialMeasure r ∈ phClass := by
  induction k with
  | zero =>
    rw [TauCeti.Probability.hypoexponentialMeasure_of_isEmpty]
    exact dirac_zero_mem_phClass
  | succ m ih =>
    let _ : IsProbabilityMeasure (TauCeti.Probability.hypoexponentialMeasure r) :=
      TauCeti.Probability.isProbabilityMeasure_hypoexponentialMeasure hr
    have hsupp : IsSupportedOnNonneg (TauCeti.Probability.hypoexponentialMeasure r) := by
      have hae := TauCeti.Probability.ae_pos_hypoexponentialMeasure r
      rw [ae_iff] at hae
      exact ⟨inferInstance,
        measure_mono_null (fun x (hx : x ∉ Ici (0 : ℝ)) ↦ not_lt.mpr (le_of_not_ge hx)) hae⟩
    let μ₀ : Measure ℝ :=
      (volume.restrict (Ioi (0 : ℝ))).withDensity
        (fun x ↦ ENNReal.ofReal (r 0 * Real.exp (-r 0 * x)))
    let μ_tail : Measure ℝ := TauCeti.Probability.hypoexponentialMeasure (fun i : Fin m ↦ r i.succ)
    have hμ₀ : μ₀ ∈ phClass := expMeasureReal_mem_phClass (hr 0)
    have hμ_tail : μ_tail ∈ phClass := ih fun i ↦ hr i.succ
    have hconv : μ₀ ∗ μ_tail ∈ phClass := conv_mem_phClass hμ₀ hμ_tail
    have heq : TauCeti.Probability.hypoexponentialMeasure r = μ₀ ∗ μ_tail := by
      refine ext_of_laplaceStieltjes_eq hsupp hconv.isSupportedOnNonneg fun s hs ↦ ?_
      have hlap_full : laplaceStieltjes (TauCeti.Probability.hypoexponentialMeasure r) s =
          ∏ i : Fin (m + 1), r i / (r i + s) := by
        have hmgf := TauCeti.Probability.mgf_id_hypoexponentialMeasure hr (t := -s)
          (fun i ↦ by linarith [hr i])
        rw [mgf] at hmgf
        change ∫ x : ℝ, Real.exp (-s * id x) ∂TauCeti.Probability.hypoexponentialMeasure r = _
        rw [hmgf]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        ring_nf
      have hlap_tail : laplaceStieltjes μ_tail s =
          ∏ i : Fin m, r i.succ / (r i.succ + s) := by
        have hmgf :=
          TauCeti.Probability.mgf_id_hypoexponentialMeasure (r := fun i : Fin m ↦ r i.succ)
            (fun i ↦ hr i.succ) (t := -s) (fun i ↦ by linarith [hr i.succ])
        rw [mgf] at hmgf
        change ∫ x : ℝ, Real.exp (-s * id x) ∂μ_tail = _
        rw [hmgf]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        ring_nf
      have hlap₀ : laplaceStieltjes μ₀ s = r 0 / (r 0 + s) := by
        have h0 := integral_Ioi_exp_neg_mul_rate (hr 0) hs
        have hcont0 : Continuous (fun x : ℝ ↦ r 0 * Real.exp (-r 0 * x)) :=
          continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
        have h1 : laplaceStieltjes μ₀ s =
            ∫ x in Ioi (0 : ℝ), (r 0 * Real.exp (-r 0 * x)) • Real.exp (-s * x) := by
          dsimp only [μ₀]
          rw [laplaceStieltjes_def,
            TauCeti.Probability.integral_withDensity_ofReal
              hcont0.aemeasurable
              (ae_of_all _ fun x ↦ mul_nonneg (hr 0).le (Real.exp_pos _).le)
              (fun x : ℝ ↦ Real.exp (-s * x))]
        rw [h1]
        simpa [smul_eq_mul, mul_comm, add_comm] using h0
      have hlap_conv : laplaceStieltjes (μ₀ ∗ μ_tail) s =
          laplaceStieltjes μ₀ s * laplaceStieltjes μ_tail s := by
        let _ := hμ₀.isSupportedOnNonneg.isProbabilityMeasure
        let _ := hμ_tail.isSupportedOnNonneg.isProbabilityMeasure
        change laplaceStieltjes (Measure.map (fun p : ℝ × ℝ ↦ p.1 + p.2) (μ₀.prod μ_tail)) s = _
        rw [laplaceStieltjes_def,
          integral_map (φ := fun p : ℝ × ℝ ↦ p.1 + p.2) (f := fun x : ℝ ↦ Real.exp (-s * x))
            (continuous_fst.add continuous_snd).measurable.aemeasurable
            (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable]
        have hint_eq : (fun p : ℝ × ℝ ↦ Real.exp (-s * (p.1 + p.2))) =
            fun p : ℝ × ℝ ↦ Real.exp (-s * p.1) * Real.exp (-s * p.2) := by
          funext p
          rw [mul_add, Real.exp_add]
        rw [hint_eq,
          integral_prod_mul (fun x ↦ Real.exp (-s * x)) (fun y ↦ Real.exp (-s * y))]
        rfl
      rw [hlap_full, hlap_conv, hlap₀, hlap_tail, Fin.prod_univ_succ]
    rw [heq]
    exact hconv

/-- A probability measure supported on `[0, ∞)` whose Laplace--Stieltjes transform agrees
with a rational function `P / Q` (`Q ≠ 0`) away from the roots of `Q` on `[0, ∞)` belongs to
`meClass`. -/
theorem isMatrixExponential_of_ae_rational_laplaceStieltjes {ν : Measure ℝ}
    (hsupp : IsSupportedOnNonneg ν) {P Q : Polynomial ℝ} (hQ : Q ≠ 0)
    (hPQ : ∀ u : ℝ, 0 ≤ u → Q.eval u ≠ 0 → laplaceStieltjes ν u = P.eval u / Q.eval u) :
    IsMatrixExponential ν := by
  obtain ⟨P₀, Q₀, hQ₀_monic, hcop, _hdeg_red, _hroots, heval_red⟩ :=
    coprime_monic_reduce P Q hQ
  have hcont_L : ContinuousOn (laplaceStieltjes ν) (Ici 0) := hsupp.continuousOn_laplaceStieltjes
  have hQ_near : ∀ u : ℝ, ∀ᶠ v in 𝓝[≠] u, Q.eval v ≠ 0 := by
    intro u
    have hfin : ((Q.roots.toFinset.erase u : Finset ℝ) : Set ℝ).Finite := Finset.finite_toSet _
    have hcompl : ((Q.roots.toFinset.erase u : Finset ℝ) : Set ℝ)ᶜ ∈ 𝓝 u :=
      hfin.isClosed.isOpen_compl.mem_nhds (by simp)
    rw [eventually_nhdsWithin_iff]
    filter_upwards [hcompl] with v hv hvu hQv
    apply hv
    simp only [Finset.coe_erase, Set.mem_sdiff, Finset.mem_coe, Multiset.mem_toFinset,
      Polynomial.mem_roots hQ, Set.mem_singleton_iff]
    exact ⟨hQv, hvu⟩
  have hQ₀_pos_all : ∀ u : ℝ, 0 ≤ u → Q₀.eval u ≠ 0 := by
    intro u hu hQ₀u
    let seq : ℕ → ℝ := fun k ↦ u + ((k : ℝ) + 1)⁻¹
    have htend_nhds : Tendsto seq atTop (𝓝 u) := by
      simpa [seq] using tendsto_const_nhds.add tendsto_inv_nat_add_one_atTop_zero
    have htend_ne : Tendsto seq atTop (𝓝[≠] u) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨htend_nhds, Eventually.of_forall fun k hku ↦ ?_⟩
      simp only [Set.mem_singleton_iff] at hku
      have hpos : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
      dsimp only [seq] at hku
      linarith
    have htend_Ici : Tendsto seq atTop (𝓝[Ici (0 : ℝ)] u) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨htend_nhds, Eventually.of_forall fun k ↦ ?_⟩
      rw [Set.mem_Ici]
      have hpos : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
      dsimp only [seq]
      linarith
    have hprod_seq : ∀ᶠ k : ℕ in atTop,
        laplaceStieltjes ν (seq k) * Q₀.eval (seq k) = P₀.eval (seq k) := by
      filter_upwards [htend_ne.eventually (hQ_near u)] with k hQk
      have hk0 : 0 ≤ seq k := by
        have hpos : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
        dsimp only [seq]; linarith
      obtain ⟨hQ₀k, hrat⟩ := heval_red (seq k) hQk
      rw [(hPQ (seq k) hk0 hQk).trans hrat, div_mul_cancel₀ _ hQ₀k]
    have hlim_lhs : Tendsto (fun k : ℕ ↦ laplaceStieltjes ν (seq k) * Q₀.eval (seq k))
        atTop (𝓝 (laplaceStieltjes ν u * Q₀.eval u)) :=
      (((hcont_L u hu).tendsto).comp htend_Ici).mul ((Q₀.continuous.tendsto u).comp htend_nhds)
    have hlim_rhs : Tendsto (fun k : ℕ ↦ P₀.eval (seq k)) atTop (𝓝 (P₀.eval u)) :=
      (P₀.continuous.tendsto u).comp htend_nhds
    have hPu : P₀.eval u = 0 := by
      have hlim_eq := tendsto_nhds_unique (hlim_lhs.congr' hprod_seq) hlim_rhs
      rw [hQ₀u, mul_zero] at hlim_eq
      exact hlim_eq.symm
    obtain ⟨A, B, hAB⟩ := hcop
    have h1 := congrArg (Polynomial.eval u) hAB
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one, hPu, hQ₀u,
      mul_zero, add_zero] at h1
    exact zero_ne_one h1
  have hPQ₀_all :
      ∀ u : ℝ, 0 ≤ u → Q₀.eval u ≠ 0 ∧ laplaceStieltjes ν u = P₀.eval u / Q₀.eval u := by
    intro u hu
    have hQ₀u := hQ₀_pos_all u hu
    refine ⟨hQ₀u, ?_⟩
    let seq : ℕ → ℝ := fun k ↦ u + ((k : ℝ) + 1)⁻¹
    have htend_nhds : Tendsto seq atTop (𝓝 u) := by
      simpa [seq] using tendsto_const_nhds.add tendsto_inv_nat_add_one_atTop_zero
    have htend_ne : Tendsto seq atTop (𝓝[≠] u) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨htend_nhds, Eventually.of_forall fun k hku ↦ ?_⟩
      simp only [Set.mem_singleton_iff] at hku
      have hpos : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
      dsimp only [seq] at hku; linarith
    have htend_Ici : Tendsto seq atTop (𝓝[Ici (0 : ℝ)] u) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨htend_nhds, Eventually.of_forall fun k ↦ ?_⟩
      rw [Set.mem_Ici]
      have hpos : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
      dsimp only [seq]; linarith
    have heq_seq : ∀ᶠ k : ℕ in atTop,
        laplaceStieltjes ν (seq k) = P₀.eval (seq k) / Q₀.eval (seq k) := by
      filter_upwards [htend_ne.eventually (hQ_near u)] with k hQk
      have hk0 : 0 ≤ seq k := by
        have hpos : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
        dsimp only [seq]; linarith
      exact (hPQ (seq k) hk0 hQk).trans (heval_red (seq k) hQk).2
    have hlim_l : Tendsto (fun k : ℕ ↦ laplaceStieltjes ν (seq k))
        atTop (𝓝 (laplaceStieltjes ν u)) := ((hcont_L u hu).tendsto).comp htend_Ici
    have hlim_r : Tendsto (fun k : ℕ ↦ P₀.eval (seq k) / Q₀.eval (seq k))
        atTop (𝓝 (P₀.eval u / Q₀.eval u)) :=
      ((P₀.continuous.tendsto u).comp htend_nhds).div
        ((Q₀.continuous.tendsto u).comp htend_nhds) hQ₀u
    exact tendsto_nhds_unique (hlim_l.congr' heq_seq) hlim_r
  have hdeg₀ : P₀.natDegree ≤ Q₀.natDegree := by
    by_contra! hgt
    have hd_pos : 0 < P₀.natDegree - Q₀.natDegree := Nat.sub_pos_of_lt hgt
    have hP₀_ne0 : P₀ ≠ 0 := by intro h0; simp [h0] at hgt
    have hlc : P₀.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP₀_ne0
    have hQ_norm : Tendsto (fun u : ℝ ↦ Q₀.eval u / u ^ Q₀.natDegree) atTop (𝓝 1) := by
      have h0 := tendsto_eval_div_eval_of_monic_of_natDegree_le (P₀ := Q₀)
        (Q₀ := Polynomial.X ^ Q₀.natDegree) (Polynomial.monic_X_pow _) (by simp)
      simpa [show Q₀.coeff Q₀.natDegree = 1 from hQ₀_monic] using h0
    have hP_norm :
        Tendsto (fun u : ℝ ↦ P₀.eval u / u ^ P₀.natDegree) atTop (𝓝 P₀.leadingCoeff) := by
      have h0 := tendsto_eval_div_eval_of_monic_of_natDegree_le (P₀ := P₀)
        (Q₀ := Polynomial.X ^ P₀.natDegree) (Polynomial.monic_X_pow _) (by simp)
      simpa using h0
    have hpow_atTop : Tendsto (fun u : ℝ ↦ u ^ (P₀.natDegree - Q₀.natDegree)) atTop atTop :=
      tendsto_pow_atTop hd_pos.ne'
    have hratio_abs : Tendsto (fun u : ℝ ↦ |P₀.eval u / Q₀.eval u|) atTop atTop := by
      have hquot : Tendsto
          (fun u : ℝ ↦ |P₀.eval u / u ^ P₀.natDegree| / |Q₀.eval u / u ^ Q₀.natDegree|)
          atTop (𝓝 |P₀.leadingCoeff|) := by
        have hdiv := hP_norm.abs.div hQ_norm.abs (by norm_num)
        rw [abs_one, div_one] at hdiv
        exact hdiv
      have hprod : Tendsto
          (fun u : ℝ ↦
            (|P₀.eval u / u ^ P₀.natDegree| / |Q₀.eval u / u ^ Q₀.natDegree|) *
              u ^ (P₀.natDegree - Q₀.natDegree)) atTop atTop :=
        Tendsto.pos_mul_atTop (abs_pos.mpr hlc) hquot hpow_atTop
      refine hprod.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
      have hsplit : P₀.natDegree = Q₀.natDegree + (P₀.natDegree - Q₀.natDegree) :=
        (Nat.add_sub_of_le hgt.le).symm
      have huQ : u ^ Q₀.natDegree ≠ 0 := pow_ne_zero _ hu.ne'
      rw [abs_div, abs_div, abs_div, abs_of_pos (pow_pos hu _), abs_of_pos (pow_pos hu _),
        hsplit, pow_add, Nat.add_sub_cancel_left]
      field_simp [huQ, abs_ne_zero.mpr (hQ₀_pos_all u hu.le)]
    obtain ⟨u, hu1, hu2⟩ := (hratio_abs.eventually (eventually_gt_atTop (1 : ℝ))).and
      (eventually_ge_atTop (0 : ℝ)) |>.exists
    rw [← (hPQ₀_all u hu2).2, abs_of_nonneg (laplaceStieltjes_nonneg ν u)] at hu1
    linarith [hsupp.laplaceStieltjes_le_one hu2]
  exact isMatrixExponential_of_rational_laplaceStieltjes hsupp hPQ₀_all hdeg₀

end Papers.arxiv_2605_15395
