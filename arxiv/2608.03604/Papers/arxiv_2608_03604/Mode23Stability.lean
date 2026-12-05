module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Dooley, Camden Kilton, Brynley
   Needham, Graham Walther, Todd R. Young, "Population Structures with Positive Feedback and
   Asymmetric Division", arXiv:2608.03604 (v1), https://arxiv.org/abs/2608.03604v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_03604.Mode23Maps

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Mode 2:3 Characteristic Polynomials, Stability, and Theorem 4.4

This module formalizes Section 4.3 of *Population Structures with Positive Feedback and Asymmetric
Division* by Gabriel Dooley, Camden Kilton, Brynley Needham, Graham Walther, and Todd R. Young
(`arXiv:2608.03604v1`) under standard Lean axioms, building on `Mode23Maps`:

1. **Characteristic polynomials and Lemma 4.3**:
   `charpoly_jacobian23Fixed`, `charpoly_jacobian23Fixed_factor`, `charpoly_jacobian23Switching`,
   `jacobian23Fixed_asymptoticallyStable`, `enestromBounds_charpoly_jacobian23Switching`,
   `jacobian23Switching_root_annulus` ($1/\alpha \le \|z\| < 1$),
   `jacobian23Switching_asymptoticallyStable`, and `poincare23_jacobians_asymptoticallyStable`.
2. **Nonlinear discrete asymptotic stability**:
   `isDiscreteLocallyAsymptoticallyStable_partialReturnMap23Fixed`,
   `isDiscreteLocallyAsymptoticallyStable_partialReturnMap23Switching`,
   `isDiscreteLocallyAsymptoticallyStable_poincareMap23Fixed`,
   `isDiscreteLocallyAsymptoticallyStable_poincareMap23Switching`, and their
   `Dynamics.IsDiscreteAttractingPt` counterparts.
3. **Repaired Theorem 4.4, structural stability, and linear-feedback benchmark**:
   `exists_asymptoticallyStable_mode23PCS` (with explicit $0 < \rho(1/5)$ ensuring
   $1 < \alpha_{2:3}$), `exists_asymptoticallyStable_mode23PCS_of_strict`,
   `exists_open_asymptoticallyStable_mode23PCS`, and `benchmark_mode23PCS_linearFeedback` at
   $\rho(x) = 3x$.

## Source correspondence

- `Asymmetric_Positive_Feedback.tex` (Section 4.3, Lemma 4.3
  `\label{lem:23stab}` and Theorem 4.4, lines 1880–1945; Section 5 Discussion, lines
  1967–1970).
-/

public section

namespace Papers.arxiv_2608_03604

open Matrix Polynomial
open scoped Polynomial

/-! ### Characteristic Polynomials and Lemma 4.3 -/

private lemma det_fin_four {R : Type*} [CommRing R] (A : Matrix (Fin 4) (Fin 4) R) :
    A.det =
      A 0 0 * (A.submatrix Fin.succ (Fin.succAbove 0)).det -
      A 0 1 * (A.submatrix Fin.succ (Fin.succAbove 1)).det +
      A 0 2 * (A.submatrix Fin.succ (Fin.succAbove 2)).det -
      A 0 3 * (A.submatrix Fin.succ (Fin.succAbove 3)).det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp
  ring

/-- Characteristic polynomial of `jacobian23Fixed α` for $\alpha \neq 0$:
$\lambda^4 + \lambda^3 - \frac{1}{\alpha}\lambda - \frac{1}{\alpha^2}$. -/
theorem charpoly_jacobian23Fixed {α : ℝ} (hα : α ≠ 0) :
    (jacobian23Fixed α).charpoly =
      X ^ 4 + X ^ 3 - C (1 / α) * X - C (1 / α ^ 2) := by
  rw [Matrix.charpoly, det_fin_four]
  simp only [Matrix.det_fin_three, Matrix.charmatrix_apply, Matrix.submatrix_apply,
    Matrix.diagonal_apply, Fin.isValue, jacobian23Fixed_def, Matrix.of_apply]
  have hC1 : C ((α - 1) / α) = (1 : ℝ[X]) - C (α⁻¹) := by
    rw [← map_one C, ← map_sub]
    congr 1
    field_simp
  have hC2 : C (α⁻¹) * C (α⁻¹) = C ((α ^ 2)⁻¹) := by
    rw [← map_mul]
    congr 1
    ring
  norm_num [Fin.succ, Fin.succAbove, Fin.castSucc, Fin.lt_def]
  simp only [hC1]
  linear_combination -hC2

/-- Factorization of the characteristic polynomial of `jacobian23Fixed α`:
$\lambda^4 + \lambda^3 - \frac{1}{\alpha}\lambda - \frac{1}{\alpha^2} =
(\lambda^2 - \frac{1}{\alpha})(\lambda^2 + \lambda + \frac{1}{\alpha})$. -/
theorem charpoly_jacobian23Fixed_factor {α : ℝ} (hα : α ≠ 0) :
    (jacobian23Fixed α).charpoly =
      (X ^ 2 - C (1 / α)) * (X ^ 2 + X + C (1 / α)) := by
  rw [charpoly_jacobian23Fixed hα]
  have hC2 : C (1 / α) * C (1 / α) = C (1 / α ^ 2) := by
    rw [← map_mul]; congr 1; ring
  calc X ^ 4 + X ^ 3 - C (1 / α) * X - C (1 / α ^ 2)
      = X ^ 4 + X ^ 3 - C (1 / α) * X - C (1 / α) * C (1 / α) := by rw [hC2]
    _ = (X ^ 2 - C (1 / α)) * (X ^ 2 + X + C (1 / α)) := by ring

/-- Characteristic polynomial of `jacobian23Switching α` for $\alpha \neq 0$:
$\lambda^4 + \lambda^3 + \frac{1}{\alpha}\lambda^2 + \frac{1}{\alpha}\lambda +
\frac{1}{\alpha^2}$. -/
theorem charpoly_jacobian23Switching {α : ℝ} (hα : α ≠ 0) :
    (jacobian23Switching α).charpoly =
      X ^ 4 + X ^ 3 + C (1 / α) * X ^ 2 + C (1 / α) * X + C (1 / α ^ 2) := by
  rw [Matrix.charpoly, det_fin_four]
  simp only [Matrix.det_fin_three, Matrix.charmatrix_apply, Matrix.submatrix_apply,
    Matrix.diagonal_apply, Fin.isValue, jacobian23Switching_def, Matrix.of_apply]
  have hC1 : C ((α - 1) / α) = (1 : ℝ[X]) - C (α⁻¹) := by
    rw [← map_one C, ← map_sub]
    congr 1
    field_simp
  have hC2 : C (α⁻¹) * C (α⁻¹) = C ((α ^ 2)⁻¹) := by
    rw [← map_mul]
    congr 1
    ring
  norm_num [Fin.succ, Fin.succAbove, Fin.castSucc, Fin.lt_def]
  simp only [hC1]
  linear_combination hC2

/-- Fixed-model partial return Jacobian stability (`Lemma 4.3`): for every $\alpha > 1$, every
complex root $z$ of `(jacobian23Fixed α).charpoly` satisfies $\|z\| < 1$. -/
theorem jacobian23Fixed_asymptoticallyStable {α : ℝ} (hα : 1 < α) :
    IsJacobianAsymptoticallyStable (jacobian23Fixed α) := by
  intro z hz
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hinv_pos : 0 < 1 / α := one_div_pos.mpr hα0
  have hinv_lt : 1 / α < 1 := (div_lt_one hα0).mpr hα
  rw [charpoly_jacobian23Fixed_factor hα0.ne', map_mul, mul_eq_zero] at hz
  rcases hz with h1 | h2
  · have hz2 : z ^ 2 = ((1 / α : ℝ) : ℂ) := by
      simp only [map_sub, map_pow, aeval_X, aeval_C, Complex.coe_algebraMap] at h1
      exact sub_eq_zero.mp h1
    have hnorm2 : ‖z‖ ^ 2 = 1 / α := by
      calc ‖z‖ ^ 2 = ‖z ^ 2‖ := (norm_pow z 2).symm
        _ = ‖((1 / α : ℝ) : ℂ)‖ := by rw [hz2]
        _ = 1 / α := by rw [Complex.norm_real, Real.norm_of_nonneg hinv_pos.le]
    nlinarith [norm_nonneg z]
  · have hq : z ^ 2 + z + ((1 / α : ℝ) : ℂ) = 0 := by simpa using h2
    have hsq_im : (z ^ 2).im = 2 * z.re * z.im := by rw [sq, Complex.mul_im]; ring
    have hsq_re : (z ^ 2).re = z.re ^ 2 - z.im ^ 2 := by rw [sq, Complex.mul_re]; ring
    have him : z.im * (2 * z.re + 1) = 0 := by
      have h := congrArg Complex.im hq
      simp only [Complex.add_im, Complex.ofReal_im, Complex.zero_im, add_zero] at h
      linarith
    have hre : z.re ^ 2 - z.im ^ 2 + z.re + 1 / α = 0 := by
      have h := congrArg Complex.re hq
      simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at h
      linarith
    rcases mul_eq_zero.mp him with him0 | hre_mid
    · have hzre : z.re ^ 2 + z.re + 1 / α = 0 := by rw [him0] at hre; linarith
      have hsq : (2 * z.re + 1) ^ 2 < 1 := by linarith
      have habs : |2 * z.re + 1| < 1 := by rw [← sq_lt_one_iff_abs_lt_one]; exact hsq
      have hbounds := abs_lt.mp habs
      have hre_abs : |z.re| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
      have hnorm2 : ‖z‖ ^ 2 = z.re ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply, him0]; ring
      have hre_sq : z.re ^ 2 < 1 := by rw [← sq_abs]; nlinarith [abs_nonneg z.re]
      nlinarith [norm_nonneg z]
    · have hzre : z.re = -1 / 2 := by linarith
      have hnsq : z.re ^ 2 + z.im ^ 2 = 1 / α := by nlinarith
      have hnorm2 : ‖z‖ ^ 2 = 1 / α := by
        rw [Complex.sq_norm, Complex.normSq_apply]; linarith
      nlinarith [norm_nonneg z]

private lemma coeff_charpoly_jacobian23Switching {α : ℝ} (hα : α ≠ 0) :
    let s := (jacobian23Switching α).charpoly
    s.coeff 0 = 1 / α ^ 2 ∧ s.coeff 1 = 1 / α ∧ s.coeff 2 = 1 / α ∧
      s.coeff 3 = 1 ∧ s.coeff 4 = 1 ∧ ∀ k > 4, s.coeff k = 0 := by
  intro s
  have hs : s = X ^ 4 + X ^ 3 + C (1 / α) * X ^ 2 + C (1 / α) * X + C (1 / α ^ 2) :=
    charpoly_jacobian23Switching hα
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hs]; simp [coeff_X_pow]
  · rw [hs]; simp [coeff_X_pow]
  · rw [hs]; simp [coeff_X_pow]
  · rw [hs]; simp [coeff_X_pow]
  · rw [hs]; simp [coeff_X_pow]
  · intro k hk
    rw [hs]
    simp only [coeff_add, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
    have h4 : k ≠ 4 := by omega
    have h3 : k ≠ 3 := by omega
    have h2 : k ≠ 2 := by omega
    have h1 : k ≠ 1 := by omega
    have h0 : k ≠ 0 := by omega
    simp [h4, h3, h2, h1, h0]

/-- Exact Eneström–Kakeya ratio bounds $\alpha_4(s) = 1/\alpha$ and $\beta_4(s) = 1$ for the
switching characteristic polynomial
$s(\lambda) = \lambda^4 + \lambda^3 + \frac{1}{\alpha}\lambda^2 + \frac{1}{\alpha}\lambda +
\frac{1}{\alpha^2}$ when $\alpha > 1$. -/
theorem enestromBounds_charpoly_jacobian23Switching {α : ℝ} (hα : 1 < α) :
    Polynomial.enestromLower 4 (jacobian23Switching α).charpoly = 1 / α ∧
    Polynomial.enestromUpper 4 (jacobian23Switching α).charpoly = 1 := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  obtain ⟨hc0, hc1, hc2, hc3, hc4, _⟩ := coeff_charpoly_jacobian23Switching hα0.ne'
  set s := (jacobian23Switching α).charpoly
  have hinv_le : 1 / α ≤ 1 := (div_le_one hα0).mpr hα.le
  have hr0 : s.coeff 0 / s.coeff 1 = 1 / α := by rw [hc0, hc1]; field_simp
  have hr1 : s.coeff 1 / s.coeff 2 = 1 := by rw [hc1, hc2, div_self (one_div_pos.mpr hα0).ne']
  have hr2 : s.coeff 2 / s.coeff 3 = 1 / α := by rw [hc2, hc3, div_one]
  have hr3 : s.coeff 3 / s.coeff 4 = 1 := by rw [hc3, hc4, div_one]
  refine ⟨le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩
  · calc Polynomial.enestromLower 4 s ≤ s.coeff 0 / s.coeff 1 :=
        Polynomial.enestromLower_le_div (by decide) s
      _ = 1 / α := hr0
  · rw [Polynomial.le_enestromLower_iff (by decide)]
    intro k hk; interval_cases k <;> linarith [hr0, hr1, hr2, hr3, hinv_le]
  · rw [Polynomial.enestromUpper_le_iff (by decide)]
    intro k hk; interval_cases k <;> linarith [hr0, hr1, hr2, hr3, hinv_le]
  · calc (1 : ℝ) = s.coeff 3 / s.coeff 4 := hr3.symm
      _ ≤ Polynomial.enestromUpper 4 s := Polynomial.div_le_enestromUpper (by decide) s

/-- Half-open annulus enclosure for the switching-model Jacobian: for every $\alpha > 1$, every
complex root $z$ of `(jacobian23Switching α).charpoly` satisfies $1 / \alpha \le \|z\| < 1$. -/
theorem jacobian23Switching_root_annulus {α : ℝ} (hα : 1 < α) {z : ℂ}
    (hz : aeval z (jacobian23Switching α).charpoly = 0) :
    1 / α ≤ ‖z‖ ∧ ‖z‖ < 1 := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  obtain ⟨hc0, hc1, hc2, hc3, hc4, hc_gt⟩ := coeff_charpoly_jacobian23Switching hα0.ne'
  obtain ⟨hlo, hhi⟩ := enestromBounds_charpoly_jacobian23Switching hα
  have hpos : ∀ k ≤ 4, 0 < (jacobian23Switching α).charpoly.coeff k := by
    intro k hk
    interval_cases k
    · rw [hc0]; positivity
    · rw [hc1]; positivity
    · rw [hc2]; positivity
    · rw [hc3]; positivity
    · rw [hc4]; positivity
  have hstrict : (jacobian23Switching α).charpoly.coeff 0 /
      (jacobian23Switching α).charpoly.coeff 1 <
      Polynomial.enestromUpper 4 (jacobian23Switching α).charpoly := by
    rw [hc0, hc1, hhi]
    have : (1 / α ^ 2) / (1 / α) = 1 / α := by field_simp
    rw [this]
    exact (div_lt_one hα0).mpr hα
  have hann := anderson_enestrom_kakeya_half_open_annulus (by decide) hc_gt hpos hstrict hz
  rwa [hlo, hhi] at hann

/-- Switching-model partial return Jacobian stability (`Lemma 4.3`): for every $\alpha > 1$, every
complex root $z$ of `(jacobian23Switching α).charpoly` satisfies $\|z\| < 1$. -/
theorem jacobian23Switching_asymptoticallyStable {α : ℝ} (hα : 1 < α) :
    IsJacobianAsymptoticallyStable (jacobian23Switching α) :=
  fun _ hz ↦ (jacobian23Switching_root_annulus hα hz).2

private lemma det_list_prod {d : ℕ} (l : List (Matrix (Fin d) (Fin d) ℂ)) :
    l.prod.det = (l.map Matrix.det).prod := by
  induction l with
  | nil => simp
  | cons A l ih => simp [Matrix.det_mul, ih]

private lemma isJacobianAsymptoticallyStable_pow {d k : ℕ} (hk : 1 ≤ k)
    {J : Matrix (Fin d) (Fin d) ℝ} (hJ : IsJacobianAsymptoticallyStable J) :
    IsJacobianAsymptoticallyStable (J ^ k) := by
  intro w hw
  let Jℂ : Matrix (Fin d) (Fin d) ℂ := J.map (algebraMap ℝ ℂ)
  have hw_eval : (Jℂ ^ k).charpoly.eval w = 0 := by
    have hmap : (J ^ k).map (algebraMap ℝ ℂ) = Jℂ ^ k := Matrix.map_pow J (algebraMap ℝ ℂ) k
    have hcp : ((J ^ k).charpoly).map (algebraMap ℝ ℂ) = (Jℂ ^ k).charpoly := by
      rw [← hmap, Matrix.charpoly_map]
    rw [← hcp, Polynomial.eval_map, ← Polynomial.aeval_def]
    exact hw
  have hdet0 : (Jℂ ^ k - Matrix.scalar (Fin d) w).det = 0 := by
    rw [Matrix.eval_charpoly] at hw_eval
    have hneg : Jℂ ^ k - Matrix.scalar (Fin d) w = -(Matrix.scalar (Fin d) w - Jℂ ^ k) := by
      abel
    rw [hneg, Matrix.det_neg, hw_eval, mul_zero]
  let p : ℂ[X] := X ^ k - C w
  have hp_monic : p.Monic := Polynomial.monic_X_pow_sub_C w (by omega)
  have hp_splits : p.Splits := IsAlgClosed.splits p
  have hp_prod : p = (p.roots.map fun ζ ↦ X - C ζ).prod :=
    hp_splits.eq_prod_roots_of_monic hp_monic
  obtain ⟨l, hl⟩ := Quotient.exists_rep p.roots
  have hp_list : p = (l.map fun ζ ↦ X - C ζ).prod := by rw [hp_prod, ← hl]; rfl
  have hmat_prod : Jℂ ^ k - Matrix.scalar (Fin d) w =
      (l.map fun ζ ↦ Jℂ - Matrix.scalar (Fin d) ζ).prod := by
    have ha : aeval Jℂ p = Jℂ ^ k - Matrix.scalar (Fin d) w := by
      simp only [p, map_sub, map_pow, aeval_X, aeval_C]; rfl
    rw [← ha, hp_list, map_list_prod]
    congr 1
    rw [List.map_map]
    refine List.map_congr_left fun ζ _ ↦ ?_
    simp only [Function.comp_apply, map_sub, aeval_X, aeval_C]; rfl
  rw [hmat_prod, det_list_prod, List.prod_eq_zero_iff, List.mem_map] at hdet0
  obtain ⟨Mζ, hMζ_mem, hMζ0⟩ := hdet0
  rw [List.mem_map] at hMζ_mem
  obtain ⟨ζ, hζ_mem, rfl⟩ := hMζ_mem
  have hζ_root : IsRoot p ζ := by
    have hζ_roots : ζ ∈ p.roots := by rw [← hl]; exact hζ_mem
    exact (Polynomial.mem_roots hp_monic.ne_zero).mp hζ_roots
  have hζ_pow : ζ ^ k = w := by
    have := hζ_root.eq_zero
    simp only [p, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at this
    exact this
  have hζ_char : aeval ζ J.charpoly = 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, ← Matrix.charpoly_map, Matrix.eval_charpoly]
    have hneg : Matrix.scalar (Fin d) ζ - Jℂ = -(Jℂ - Matrix.scalar (Fin d) ζ) := by abel
    rw [hneg, Matrix.det_neg, hMζ0, mul_zero]
  have hζ_lt : ‖ζ‖ < 1 := hJ ζ hζ_char
  rw [← hζ_pow, norm_pow]
  exact pow_lt_one₀ (norm_nonneg ζ) hζ_lt (by omega)

/-- Stability of both full Poincaré map Jacobians $DP_{\mathbf{f}} = (DF_{\mathbf{f}})^6$ and
$DP_{\mathbf{s}} = (DF_{\mathbf{s}})^5$ for any $\alpha > 1$. -/
theorem poincare23_jacobians_asymptoticallyStable {α : ℝ} (hα : 1 < α) :
    IsJacobianAsymptoticallyStable ((jacobian23Fixed α) ^ 6) ∧
    IsJacobianAsymptoticallyStable ((jacobian23Switching α) ^ 5) :=
  ⟨isJacobianAsymptoticallyStable_pow (by decide) (jacobian23Fixed_asymptoticallyStable hα),
   isJacobianAsymptoticallyStable_pow (by decide) (jacobian23Switching_asymptoticallyStable hα)⟩

/-! ### Nonlinear Discrete Asymptotic Stability -/

/-- Nonlinear discrete local asymptotic stability of `partialReturnMap23Fixed` at
`mode23FixedPoint P α` for any $\alpha > 1$ and `IsMode23OrderParams P α`. -/
theorem isDiscreteLocallyAsymptoticallyStable_partialReturnMap23Fixed {P : RegionParams}
    {α : ℝ} (hα : 1 < α) (hOrd : IsMode23OrderParams P α) :
    Dynamics.IsDiscreteLocallyAsymptoticallyStable
      (partialReturnMap23Fixed P α) (mode23FixedPoint P α) :=
  isDiscreteLocallyAsymptoticallyStable_of_isJacobianAsymptoticallyStable
    (mode23FixedPoint_is_fixed (by linarith) (by linarith) hOrd).1
    (hasFDerivAt_partialReturnMap23Fixed (by linarith)
      (mode23FixedPoint_mem_isPerturbed23Domain hOrd))
    (jacobian23Fixed_asymptoticallyStable hα)

/-- Nonlinear discrete local asymptotic stability of `partialReturnMap23Switching` at
`mode23FixedPoint P α` for any $\alpha > 1$ and `IsMode23OrderParams P α`. -/
theorem isDiscreteLocallyAsymptoticallyStable_partialReturnMap23Switching {P : RegionParams}
    {α : ℝ} (hα : 1 < α) (hOrd : IsMode23OrderParams P α) :
    Dynamics.IsDiscreteLocallyAsymptoticallyStable
      (partialReturnMap23Switching P α) (mode23FixedPoint P α) :=
  isDiscreteLocallyAsymptoticallyStable_of_isJacobianAsymptoticallyStable
    (mode23FixedPoint_is_fixed (by linarith) (by linarith) hOrd).2.1
    (hasFDerivAt_partialReturnMap23Switching (by linarith)
      (mode23FixedPoint_mem_isPerturbed23Domain hOrd))
    (jacobian23Switching_asymptoticallyStable hα)

/-- Nonlinear discrete local asymptotic stability of `poincareMap23Fixed` at
`mode23FixedPoint P α` for any $\alpha > 1$ and `IsMode23OrderParams P α`. -/
theorem isDiscreteLocallyAsymptoticallyStable_poincareMap23Fixed {P : RegionParams}
    {α : ℝ} (hα : 1 < α) (hOrd : IsMode23OrderParams P α) :
    Dynamics.IsDiscreteLocallyAsymptoticallyStable
      (poincareMap23Fixed P α) (mode23FixedPoint P α) :=
  isDiscreteLocallyAsymptoticallyStable_of_isJacobianAsymptoticallyStable
    (mode23FixedPoint_is_fixed (by linarith) (by linarith) hOrd).2.2.1
    (hasFDerivAt_poincareMap23Fixed (by linarith) (by linarith) hOrd)
    (poincare23_jacobians_asymptoticallyStable hα).1

/-- Nonlinear discrete local asymptotic stability of `poincareMap23Switching` at
`mode23FixedPoint P α` for any $\alpha > 1$ and `IsMode23OrderParams P α`. -/
theorem isDiscreteLocallyAsymptoticallyStable_poincareMap23Switching {P : RegionParams}
    {α : ℝ} (hα : 1 < α) (hOrd : IsMode23OrderParams P α) :
    Dynamics.IsDiscreteLocallyAsymptoticallyStable
      (poincareMap23Switching P α) (mode23FixedPoint P α) :=
  isDiscreteLocallyAsymptoticallyStable_of_isJacobianAsymptoticallyStable
    (mode23FixedPoint_is_fixed (by linarith) (by linarith) hOrd).2.2.2
    (hasFDerivAt_poincareMap23Switching (by linarith) (by linarith) hOrd)
    (poincare23_jacobians_asymptoticallyStable hα).2

/-- Discrete attracting fixed point property of `partialReturnMap23Fixed` at
`mode23FixedPoint P α`. -/
theorem isDiscreteAttractingPt_partialReturnMap23Fixed {P : RegionParams}
    {α : ℝ} (hα : 1 < α) (hOrd : IsMode23OrderParams P α) :
    Dynamics.IsDiscreteAttractingPt
      (partialReturnMap23Fixed P α) (mode23FixedPoint P α) :=
  isDiscreteAttractingPt_of_isJacobianAsymptoticallyStable
    (mode23FixedPoint_is_fixed (by linarith) (by linarith) hOrd).1
    (hasFDerivAt_partialReturnMap23Fixed (by linarith)
      (mode23FixedPoint_mem_isPerturbed23Domain hOrd))
    (jacobian23Fixed_asymptoticallyStable hα)

/-- Discrete attracting fixed point property of `partialReturnMap23Switching` at
`mode23FixedPoint P α`. -/
theorem isDiscreteAttractingPt_partialReturnMap23Switching {P : RegionParams}
    {α : ℝ} (hα : 1 < α) (hOrd : IsMode23OrderParams P α) :
    Dynamics.IsDiscreteAttractingPt
      (partialReturnMap23Switching P α) (mode23FixedPoint P α) :=
  isDiscreteAttractingPt_of_isJacobianAsymptoticallyStable
    (mode23FixedPoint_is_fixed (by linarith) (by linarith) hOrd).2.1
    (hasFDerivAt_partialReturnMap23Switching (by linarith)
      (mode23FixedPoint_mem_isPerturbed23Domain hOrd))
    (jacobian23Switching_asymptoticallyStable hα)

/-- Discrete attracting fixed point property of `poincareMap23Fixed` at
`mode23FixedPoint P α`. -/
theorem isDiscreteAttractingPt_poincareMap23Fixed {P : RegionParams}
    {α : ℝ} (hα : 1 < α) (hOrd : IsMode23OrderParams P α) :
    Dynamics.IsDiscreteAttractingPt
      (poincareMap23Fixed P α) (mode23FixedPoint P α) :=
  isDiscreteAttractingPt_of_isJacobianAsymptoticallyStable
    (mode23FixedPoint_is_fixed (by linarith) (by linarith) hOrd).2.2.1
    (hasFDerivAt_poincareMap23Fixed (by linarith) (by linarith) hOrd)
    (poincare23_jacobians_asymptoticallyStable hα).1

/-- Discrete attracting fixed point property of `poincareMap23Switching` at
`mode23FixedPoint P α`. -/
theorem isDiscreteAttractingPt_poincareMap23Switching {P : RegionParams}
    {α : ℝ} (hα : 1 < α) (hOrd : IsMode23OrderParams P α) :
    Dynamics.IsDiscreteAttractingPt
      (poincareMap23Switching P α) (mode23FixedPoint P α) :=
  isDiscreteAttractingPt_of_isJacobianAsymptoticallyStable
    (mode23FixedPoint_is_fixed (by linarith) (by linarith) hOrd).2.2.2
    (hasFDerivAt_poincareMap23Switching (by linarith) (by linarith) hOrd)
    (poincare23_jacobians_asymptoticallyStable hα).2

/-! ### Repaired Theorem 4.4 and Linear-Feedback Benchmark -/

/-- Repaired Theorem 4.4: existence and nonlinear asymptotic stability of a Mode $2:3$ PCS under
any positive feedback function $\rho$ with $0 < \rho(1/5)$ (so $\alpha_{2:3} = 1 + \rho(1/5) > 1$).
-/
theorem exists_asymptoticallyStable_mode23PCS {ρ : ℝ → ℝ} (hρ : IsPositiveFeedback ρ)
    (hpos : 0 < ρ (1 / 5)) :
    ∃ (P : RegionParams) (g w : ℝ) (Xtraj : ℝ → ClusterState 2 3),
      let α := alpha23 ρ
      let uStar := mode23FixedPoint P α
      g ∈ Set.Ico (0 : ℝ) 1 ∧ w ∈ Set.Ico (0 : ℝ) 1 ∧
      P.s₂ < g ∧ g < P.r₁ ∧ P.r₂ < w ∧ w = 1 - g ∧
      g = gFormula23 P α ∧ w = wFormula23 P α ∧
      IsMode23OrderParams P α ∧
      (Xtraj 0).mother 1 = w ∧
      IsModePCSCycle P ρ 2 3 g g Xtraj (pcsCycle23 P α) ∧
      IsModePCS P ρ 2 3 g Xtraj ∧
      IsClusterODESolutionOn P ρ (pcsCycle23 P α) 0 g ∧
      FollowsEventOrder P (fun t ↦ (pcsCycle23 P α t).daughter) canonicalEventOrder
        [P.r₁ - g, P.s₁, (P.r₂ - P.s₁ - g) / α + P.s₁, P.s₂, g] ∧
      partialReturnMap23Fixed P α uStar = uStar ∧
      partialReturnMap23Switching P α uStar = uStar ∧
      poincareMap23Fixed P α uStar = uStar ∧
      poincareMap23Switching P α uStar = uStar ∧
      LinearMap.toMatrix' ((fderiv ℝ (poincareMap23Fixed P α) uStar :
        (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ)) : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) =
        (jacobian23Fixed α) ^ 6 ∧
      LinearMap.toMatrix' ((fderiv ℝ (poincareMap23Switching P α) uStar :
        (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ)) : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) =
        (jacobian23Switching α) ^ 5 ∧
      IsJacobianAsymptoticallyStable (jacobian23Fixed α) ∧
      IsJacobianAsymptoticallyStable (jacobian23Switching α) ∧
      IsJacobianAsymptoticallyStable ((jacobian23Fixed α) ^ 6) ∧
      IsJacobianAsymptoticallyStable ((jacobian23Switching α) ^ 5) ∧
      Dynamics.IsDiscreteLocallyAsymptoticallyStable (poincareMap23Fixed P α) uStar ∧
      Dynamics.IsDiscreteLocallyAsymptoticallyStable (poincareMap23Switching P α) uStar ∧
      Dynamics.IsDiscreteAttractingPt (poincareMap23Fixed P α) uStar ∧
      Dynamics.IsDiscreteAttractingPt (poincareMap23Switching P α) uStar := by
  have hα : 1 < alpha23 ρ := one_lt_alpha23 hpos
  have hα0 : 0 < alpha23 ρ := zero_lt_one.trans hα
  have h2α : 1 + 2 * alpha23 ρ ≠ 0 := by linarith
  set α := alpha23 ρ
  set P := explicitMode23Params α (one_le_alpha23 hρ)
  have hOrd : IsMode23OrderParams P α :=
    explicitMode23Params_isMode23OrderParams α (one_le_alpha23 hρ)
  set g := gFormula23 P α
  set w := wFormula23 P α
  set Xtraj := pcsTraj23 P α
  obtain ⟨hcyc, hPCS, hODE, hFE⟩ := mode23Trajectory_isModePCS hρ hOrd
  have hfix := mode23FixedPoint_is_fixed hα0.ne' h2α hOrd
  have hDf := fderiv_poincareMap23Fixed hα0.ne' h2α hOrd
  have hDs := fderiv_poincareMap23Switching hα0.ne' h2α hOrd
  have hStabP := poincare23_jacobians_asymptoticallyStable hα
  have hX0_m1 : (Xtraj 0).mother 1 = w := by
    dsimp [Xtraj, α]
    rw [← hcyc.cycle_zero]
    change (pcsCycle23 P (alpha23 ρ) 0).mother 1 = wFormula23 P α
    simp [pcsCycle23_apply, α]
  have hOrd' := hOrd
  rw [isMode23OrderParams_def] at hOrd'
  rcases hOrd' with ⟨hs₂g, hgr₁, hr₂w, hw1, _⟩
  exact ⟨P, g, w, Xtraj,
    ⟨(P.s₂_pos.trans hs₂g).le, hgr₁.trans P.r₁_lt_one⟩,
    ⟨(P.r₂_pos.trans hr₂w).le, hw1⟩,
    hs₂g, hgr₁, hr₂w, wFormula23_def P α, rfl, rfl, hOrd, hX0_m1,
    hcyc, hPCS, hODE, hFE, hfix.1, hfix.2.1, hfix.2.2.1, hfix.2.2.2, hDf, hDs,
    jacobian23Fixed_asymptoticallyStable hα, jacobian23Switching_asymptoticallyStable hα,
    hStabP.1, hStabP.2,
    isDiscreteLocallyAsymptoticallyStable_poincareMap23Fixed hα hOrd,
    isDiscreteLocallyAsymptoticallyStable_poincareMap23Switching hα hOrd,
    isDiscreteAttractingPt_poincareMap23Fixed hα hOrd,
    isDiscreteAttractingPt_poincareMap23Switching hα hOrd⟩

/-- Existence and nonlinear asymptotic stability of a Mode $2:3$ PCS under any strictly positive
feedback function `IsStrictPositiveFeedback ρ`. -/
theorem exists_asymptoticallyStable_mode23PCS_of_strict {ρ : ℝ → ℝ}
    (hρ : IsStrictPositiveFeedback ρ) :
    ∃ (P : RegionParams) (g w : ℝ) (Xtraj : ℝ → ClusterState 2 3),
      let α := alpha23 ρ
      let uStar := mode23FixedPoint P α
      g ∈ Set.Ico (0 : ℝ) 1 ∧ w ∈ Set.Ico (0 : ℝ) 1 ∧
      P.s₂ < g ∧ g < P.r₁ ∧ P.r₂ < w ∧ w = 1 - g ∧
      g = gFormula23 P α ∧ w = wFormula23 P α ∧
      IsMode23OrderParams P α ∧
      (Xtraj 0).mother 1 = w ∧
      IsModePCSCycle P ρ 2 3 g g Xtraj (pcsCycle23 P α) ∧
      IsModePCS P ρ 2 3 g Xtraj ∧
      IsClusterODESolutionOn P ρ (pcsCycle23 P α) 0 g ∧
      FollowsEventOrder P (fun t ↦ (pcsCycle23 P α t).daughter) canonicalEventOrder
        [P.r₁ - g, P.s₁, (P.r₂ - P.s₁ - g) / α + P.s₁, P.s₂, g] ∧
      partialReturnMap23Fixed P α uStar = uStar ∧
      partialReturnMap23Switching P α uStar = uStar ∧
      poincareMap23Fixed P α uStar = uStar ∧
      poincareMap23Switching P α uStar = uStar ∧
      LinearMap.toMatrix' ((fderiv ℝ (poincareMap23Fixed P α) uStar :
        (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ)) : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) =
        (jacobian23Fixed α) ^ 6 ∧
      LinearMap.toMatrix' ((fderiv ℝ (poincareMap23Switching P α) uStar :
        (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ)) : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) =
        (jacobian23Switching α) ^ 5 ∧
      IsJacobianAsymptoticallyStable (jacobian23Fixed α) ∧
      IsJacobianAsymptoticallyStable (jacobian23Switching α) ∧
      IsJacobianAsymptoticallyStable ((jacobian23Fixed α) ^ 6) ∧
      IsJacobianAsymptoticallyStable ((jacobian23Switching α) ^ 5) ∧
      Dynamics.IsDiscreteLocallyAsymptoticallyStable (poincareMap23Fixed P α) uStar ∧
      Dynamics.IsDiscreteLocallyAsymptoticallyStable (poincareMap23Switching P α) uStar ∧
      Dynamics.IsDiscreteAttractingPt (poincareMap23Fixed P α) uStar ∧
      Dynamics.IsDiscreteAttractingPt (poincareMap23Switching P α) uStar :=
  exists_asymptoticallyStable_mode23PCS hρ.isPositiveFeedback (hρ.pos_of_pos (by norm_num))

/-- Structural stability on a nonempty open parameter neighborhood: for any positive feedback
function $\rho$ with $0 < \rho(1/5)$, there exist admissible parameters $P_0$ and $\varepsilon > 0$
such that every $(s_1', s_2', r_1', r_2')$ within $\varepsilon$ of $P_0$ realizes an ODE-solving,
linearly and nonlinearly asymptotically stable mode $2:3$ PCS in both $\mathbf{C_f}$ and
$\mathbf{C_s}$. -/
theorem exists_open_asymptoticallyStable_mode23PCS {ρ : ℝ → ℝ} (hρ : IsPositiveFeedback ρ)
    (hpos : 0 < ρ (1 / 5)) :
    ∃ (P₀ : RegionParams) (ε : ℝ), 0 < ε ∧
      ∀ s₁' s₂' r₁' r₂' : ℝ,
        |s₁' - P₀.s₁| < ε → |s₂' - P₀.s₂| < ε → |r₁' - P₀.r₁| < ε → |r₂' - P₀.r₂| < ε →
        ∃ P' : RegionParams, P'.s₁ = s₁' ∧ P'.s₂ = s₂' ∧ P'.r₁ = r₁' ∧ P'.r₂ = r₂' ∧
          let α := alpha23 ρ
          let g := gFormula23 P' α
          let w := wFormula23 P' α
          let uStar := mode23FixedPoint P' α
          g ∈ Set.Ico (0 : ℝ) 1 ∧ w ∈ Set.Ico (0 : ℝ) 1 ∧
          P'.s₂ < g ∧ g < P'.r₁ ∧ P'.r₂ < w ∧ w = 1 - g ∧
          IsMode23OrderParams P' α ∧
          IsModePCSCycle P' ρ 2 3 g g (pcsTraj23 P' α) (pcsCycle23 P' α) ∧
          IsModePCS P' ρ 2 3 g (pcsTraj23 P' α) ∧
          IsClusterODESolutionOn P' ρ (pcsCycle23 P' α) 0 g ∧
          FollowsEventOrder P' (fun t ↦ (pcsCycle23 P' α t).daughter) canonicalEventOrder
            [P'.r₁ - g, P'.s₁, (P'.r₂ - P'.s₁ - g) / α + P'.s₁, P'.s₂, g] ∧
          IsJacobianAsymptoticallyStable ((jacobian23Fixed α) ^ 6) ∧
          IsJacobianAsymptoticallyStable ((jacobian23Switching α) ^ 5) ∧
          Dynamics.IsDiscreteLocallyAsymptoticallyStable (poincareMap23Fixed P' α) uStar ∧
          Dynamics.IsDiscreteLocallyAsymptoticallyStable (poincareMap23Switching P' α) uStar ∧
          Dynamics.IsDiscreteAttractingPt (poincareMap23Fixed P' α) uStar ∧
          Dynamics.IsDiscreteAttractingPt (poincareMap23Switching P' α) uStar := by
  have hα : 1 < alpha23 ρ := one_lt_alpha23 hpos
  obtain ⟨P₀, ε, hε, hOpen⟩ := exists_open_mode23OrderParams hα.le
  refine ⟨P₀, ε, hε, fun s₁' s₂' r₁' r₂' hs₁ hs₂ hr₁ hr₂ ↦ ?_⟩
  obtain ⟨P', hs₁', hs₂', hr₁', hr₂', hOrd⟩ := hOpen s₁' s₂' r₁' r₂' hs₁ hs₂ hr₁ hr₂
  obtain ⟨hcyc, hPCS, hODE, hFE⟩ := mode23Trajectory_isModePCS hρ hOrd
  have hStabP := poincare23_jacobians_asymptoticallyStable hα
  have hOrd' := hOrd
  rw [isMode23OrderParams_def] at hOrd'
  rcases hOrd' with ⟨hs₂g, hgr₁, hr₂w, hw1, _⟩
  exact ⟨P', hs₁', hs₂', hr₁', hr₂',
    ⟨(P'.s₂_pos.trans hs₂g).le, hgr₁.trans P'.r₁_lt_one⟩,
    ⟨(P'.r₂_pos.trans hr₂w).le, hw1⟩,
    hs₂g, hgr₁, hr₂w, wFormula23_def P' (alpha23 ρ), hOrd, hcyc, hPCS, hODE, hFE,
    hStabP.1, hStabP.2,
    isDiscreteLocallyAsymptoticallyStable_poincareMap23Fixed hα hOrd,
    isDiscreteLocallyAsymptoticallyStable_poincareMap23Switching hα hOrd,
    isDiscreteAttractingPt_poincareMap23Fixed hα hOrd,
    isDiscreteAttractingPt_poincareMap23Switching hα hOrd⟩

/-- Concrete benchmark instantiation of Mode $2:3$ PCS existence and nonlinear asymptotic
stability for the linear positive feedback $\rho(x) = 3x$, where $\alpha = 8/5$ and
`explicitMode23Params (8 / 5)` yields $(s_1, s_2, r_1, r_2) = (2/21, 11/42, 5/14, 25/42)$,
$g = 13/42$, and $w = 29/42$. -/
theorem benchmark_mode23PCS_linearFeedback :
    let ρ : ℝ → ℝ := fun x ↦ 3 * x
    let P := explicitMode23Params (8 / 5) (by norm_num)
    let α := alpha23 ρ
    let g := gFormula23 P α
    let uStar := mode23FixedPoint P α
    α = 8 / 5 ∧
    P.s₁ = 2 / 21 ∧ P.s₂ = 11 / 42 ∧ P.r₁ = 5 / 14 ∧ P.r₂ = 25 / 42 ∧
    g = 13 / 42 ∧ wFormula23 P α = 29 / 42 ∧
    IsMode23OrderParams P α ∧
    IsModePCS P ρ 2 3 g (pcsTraj23 P α) ∧
    IsJacobianAsymptoticallyStable (jacobian23Fixed α) ∧
    IsJacobianAsymptoticallyStable (jacobian23Switching α) ∧
    Dynamics.IsDiscreteLocallyAsymptoticallyStable (poincareMap23Fixed P α) uStar ∧
    Dynamics.IsDiscreteLocallyAsymptoticallyStable (poincareMap23Switching P α) uStar := by
  intro ρ P α g uStar
  have hρ : IsStrictPositiveFeedback ρ := isStrictPositiveFeedback_const_mul (by norm_num)
  have hα : α = 8 / 5 := by dsimp [α]; rw [alpha23_def]; dsimp [ρ]; norm_num
  have hα_gt : 1 < α := by rw [hα]; norm_num
  have hOrd : IsMode23OrderParams P α := by
    rw [hα]
    exact explicitMode23Params_isMode23OrderParams (8 / 5) (by norm_num)
  have hPCS : IsModePCS P ρ 2 3 g (pcsTraj23 P α) :=
    (mode23Trajectory_isModePCS hρ.isPositiveFeedback hOrd).2.1
  refine ⟨hα, ?_, ?_, ?_, ?_, ?_, ?_, hOrd, hPCS,
    jacobian23Fixed_asymptoticallyStable hα_gt,
    jacobian23Switching_asymptoticallyStable hα_gt,
    isDiscreteLocallyAsymptoticallyStable_poincareMap23Fixed hα_gt hOrd,
    isDiscreteLocallyAsymptoticallyStable_poincareMap23Switching hα_gt hOrd⟩
  · rw [explicitMode23Params_s₁]; norm_num
  · rw [explicitMode23Params_s₂]; norm_num
  · rw [explicitMode23Params_r₁]; norm_num
  · rw [explicitMode23Params_r₂]; norm_num
  · dsimp [g]; rw [hα, gFormula23_explicitMode23Params]; norm_num
  · rw [hα, wFormula23_explicitMode23Params]; norm_num

end Papers.arxiv_2608_03604
