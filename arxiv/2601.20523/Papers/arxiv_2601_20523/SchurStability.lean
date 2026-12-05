module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haiyan Wang, Melinda Wang, "Necessary and
   Sufficient Conditions for Existence of a Unique Solution to Gamma Moment Closure for the
   Stochastic Ricker Equation", arXiv:2601.20523, https://arxiv.org/abs/2601.20523. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.DifferenceEquation.Stability
public import PaperLib.Dynamics.DiscreteStability.Basic

import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Topology.Algebra.Module.Equiv.Pi

/-!
# Two-Dimensional Schur-Cohn Stability Criterion for Real Jacobian Matrices

This module formalizes the $2 \times 2$ Schur-Cohn stability inequalities and proves their exact
equivalence with Schur stability (`Matrix.IsSchurStable`) and discrete-time spectral attraction
(`Dynamics.IsDiscreteAttracting`) for real $2 \times 2$ matrices, together with linearization
bridges to local asymptotic stability (`Dynamics.IsDiscreteLocallyAsymptoticallyStable`) and
attracting fixed points (`Dynamics.IsDiscreteAttractingPt`) on both `Fin 2 → ℝ` and `ℝ × ℝ`.

## Main declarations

In `Papers.arxiv_2601_20523`:
- `schurInequalities`: the three $2 \times 2$ Schur inequalities `1 - J.trace + J.det > 0`,
  `1 + J.trace + J.det > 0`, and `1 - J.det > 0`, with `schurInequalities_def` and
  `schurInequalities_iff`.
- `mem_spectrum_ofReal_fin_two_iff`: characterization of the complex spectrum of
  `J.map Complex.ofRealHom` via $\mu^2 - (\mathrm{tr}\,J)\mu + \det J = 0$.
- `isSchurStable_iff_schurInequalities`: exact equivalence
  `J.IsSchurStable ↔ schurInequalities J`.
- `isDiscreteAttracting_toLin'_iff_isSchurStable`,
  `isDiscreteAttracting_toLin'_iff_schurInequalities`: exact equivalences
  `Dynamics.IsDiscreteAttracting (Matrix.toLin' J) ↔ J.IsSchurStable` and
  `Dynamics.IsDiscreteAttracting (Matrix.toLin' J) ↔ schurInequalities J`.
- `isDiscreteLocallyAsymptoticallyStable_of_hasFDerivAt_schurInequalities`,
  `isDiscreteLocallyAsymptoticallyStable_of_schurInequalities`,
  `isDiscreteLocallyAsymptoticallyStable_prod_of_schurInequalities`:
  local asymptotic stability of fixed points on `Fin 2 → ℝ` and `ℝ × ℝ` from `schurInequalities`.
- `isDiscreteAttractingPt_of_hasFDerivAt_schurInequalities`,
  `isDiscreteAttractingPt_of_schurInequalities`,
  `isDiscreteAttractingPt_prod_of_schurInequalities`:
  spectral attracting fixed-point criteria on `Fin 2 → ℝ` and `ℝ × ℝ`.
- `schurInequalities_witness`, `not_isSchurStable_diag_one_zero`,
  `not_isSchurStable_diag_neg_one_zero`, `not_isSchurStable_rotQuarter`: non-vacuity and sharpness
  of each of the three Schur inequalities.

## Source correspondence

Corresponds to `1-26-26-ricker.tex`, Section :
- Schur inequalities $1 - \mathrm{tr}\,J + \det J > 0$, $1 + \mathrm{tr}\,J + \det J > 0$,
  $1 - \det J > 0$: `schurInequalities`, `schurInequalities_def`, `schurInequalities_iff`.
- Necessary and sufficient condition for all eigenvalues of a $2 \times 2$ real Jacobian matrix
  to lie inside the open unit disk: `isSchurStable_iff_schurInequalities`,
  `isDiscreteAttracting_toLin'_iff_schurInequalities`.
- Local asymptotic stability of a fixed point when all eigenvalues of the Jacobian lie inside
  the unit circle: `isDiscreteLocallyAsymptoticallyStable_of_hasFDerivAt_schurInequalities`,
  `isDiscreteLocallyAsymptoticallyStable_of_schurInequalities`,
  `isDiscreteLocallyAsymptoticallyStable_prod_of_schurInequalities`,
  `isDiscreteAttractingPt_of_hasFDerivAt_schurInequalities`,
  `isDiscreteAttractingPt_of_schurInequalities`,
  `isDiscreteAttractingPt_prod_of_schurInequalities`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2601_20523

open Filter
open scoped Topology Matrix

/-! ### Schur inequalities and 2×2 spectrum characterization -/

section SchurCohn

/-- The three $2 \times 2$ Schur-Cohn stability inequalities for a real matrix `J`:
$1 - \mathrm{tr}\,J + \det J > 0$, $1 + \mathrm{tr}\,J + \det J > 0$, and $1 - \det J > 0$. -/
def schurInequalities (J : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  1 - J.trace + J.det > 0 ∧ 1 + J.trace + J.det > 0 ∧ 1 - J.det > 0

/-- Definitional equality for `schurInequalities`. -/
theorem schurInequalities_def (J : Matrix (Fin 2) (Fin 2) ℝ) :
    schurInequalities J =
      (1 - J.trace + J.det > 0 ∧ 1 + J.trace + J.det > 0 ∧ 1 - J.det > 0) :=
  rfl

/-- Characterization of `schurInequalities` by its three trace-determinant inequalities. -/
@[simp, grind =]
theorem schurInequalities_iff {J : Matrix (Fin 2) (Fin 2) ℝ} :
    schurInequalities J ↔
      1 - J.trace + J.det > 0 ∧ 1 + J.trace + J.det > 0 ∧ 1 - J.det > 0 :=
  Iff.rfl

/-- A complex number `μ` lies in the spectrum of `J.map Complex.ofRealHom` for a $2 \times 2$
real matrix `J` if and only if $\mu^2 - (\mathrm{tr}\,J)\mu + \det J = 0$. -/
theorem mem_spectrum_ofReal_fin_two_iff (J : Matrix (Fin 2) (Fin 2) ℝ) (μ : ℂ) :
    μ ∈ spectrum ℂ (J.map Complex.ofRealHom) ↔
      μ ^ 2 - (J.trace : ℂ) * μ + (J.det : ℂ) = 0 := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_fin_two, Polynomial.IsRoot.def]
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C, Matrix.trace_fin_two, Matrix.det_fin_two,
    Matrix.map_apply, Complex.ofRealHom_eq_coe]
  push_cast
  rfl

private lemma mem_complexifiedSpectrum_toLin'_iff_mem_spectrum_ofReal
    (J : Matrix (Fin 2) (Fin 2) ℝ) (μ : ℂ) :
    μ ∈ Dynamics.complexifiedSpectrum (Matrix.toLin' J) ↔
      μ ∈ spectrum ℂ (J.map Complex.ofRealHom) := by
  rw [Dynamics.mem_complexifiedSpectrum_toLin'_iff_aeval_charpoly,
    mem_spectrum_ofReal_fin_two_iff, Matrix.charpoly_fin_two]
  simp only [map_add, map_sub, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
    Complex.coe_algebraMap]

private lemma schurInequalities_of_forall_mem_spectrum_norm_lt_one
    {J : Matrix (Fin 2) (Fin 2) ℝ}
    (hspec : ∀ μ ∈ spectrum ℂ (J.map Complex.ofRealHom), ‖μ‖ < 1) :
    schurInequalities J := by
  let Δ : ℝ := J.trace ^ 2 - 4 * J.det
  by_cases hΔ : 0 ≤ Δ
  · let s : ℝ := √Δ
    have hs2 : s ^ 2 = Δ := Real.sq_sqrt hΔ
    let r₁ : ℝ := (J.trace + s) / 2
    let r₂ : ℝ := (J.trace - s) / 2
    have hr₁_poly : r₁ ^ 2 - J.trace * r₁ + J.det = 0 := by
      dsimp only [r₁, Δ] at hs2 ⊢
      nlinarith
    have hr₂_poly : r₂ ^ 2 - J.trace * r₂ + J.det = 0 := by
      dsimp only [r₂, Δ] at hs2 ⊢
      nlinarith
    have hr₁_mem : (r₁ : ℂ) ∈ spectrum ℂ (J.map Complex.ofRealHom) := by
      rw [mem_spectrum_ofReal_fin_two_iff]
      exact_mod_cast hr₁_poly
    have hr₂_mem : (r₂ : ℂ) ∈ spectrum ℂ (J.map Complex.ofRealHom) := by
      rw [mem_spectrum_ofReal_fin_two_iff]
      exact_mod_cast hr₂_poly
    have hr₁_lt : |r₁| < 1 := by
      have h := hspec (r₁ : ℂ) hr₁_mem
      rwa [Complex.norm_real, Real.norm_eq_abs] at h
    have hr₂_lt : |r₂| < 1 := by
      have h := hspec (r₂ : ℂ) hr₂_mem
      rwa [Complex.norm_real, Real.norm_eq_abs] at h
    have hr₁_Ioo : -1 < r₁ ∧ r₁ < 1 := abs_lt.mp hr₁_lt
    have hr₂_Ioo : -1 < r₂ ∧ r₂ < 1 := abs_lt.mp hr₂_lt
    have hsum : r₁ + r₂ = J.trace := by dsimp only [r₁, r₂]; ring
    have hprod : r₁ * r₂ = J.det := by
      dsimp only [r₁, r₂, Δ] at hs2 ⊢
      nlinarith
    have hdet_lt : J.det < 1 := by
      have hmul : |r₁ * r₂| < 1 := by
        rw [abs_mul]
        calc |r₁| * |r₂| ≤ |r₁| * 1 := mul_le_mul_of_nonneg_left hr₂_lt.le (abs_nonneg _)
          _ < 1 := by linarith
      rw [← hprod]
      exact (abs_lt.mp hmul).2
    refine ⟨?_, ?_, sub_pos.mpr hdet_lt⟩
    · have h1m : 1 - J.trace + J.det = (1 - r₁) * (1 - r₂) := by
        rw [← hsum, ← hprod]; ring
      rw [h1m]
      exact mul_pos (sub_pos.mpr hr₁_Ioo.2) (sub_pos.mpr hr₂_Ioo.2)
    · have h1p : 1 + J.trace + J.det = (1 + r₁) * (1 + r₂) := by
        rw [← hsum, ← hprod]; ring
      rw [h1p]
      exact mul_pos (by linarith [hr₁_Ioo.1]) (by linarith [hr₂_Ioo.1])
  · have hΔ_neg : Δ < 0 := lt_of_not_ge hΔ
    have hneg_pos : 0 < -Δ := neg_pos.mpr hΔ_neg
    let s : ℝ := √(-Δ)
    have hs2 : s ^ 2 = -Δ := Real.sq_sqrt hneg_pos.le
    let μ : ℂ := ⟨J.trace / 2, s / 2⟩
    have hμ_poly : μ ^ 2 - (J.trace : ℂ) * μ + (J.det : ℂ) = 0 := by
      rw [Complex.ext_iff]
      constructor
      · simp only [μ, sq, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, Complex.zero_re]
        dsimp only [Δ] at hs2
        linarith
      · simp only [μ, sq, Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.zero_im]
        ring
    have hμ_mem : μ ∈ spectrum ℂ (J.map Complex.ofRealHom) :=
      (mem_spectrum_ofReal_fin_two_iff J μ).mpr hμ_poly
    have hμ_lt : ‖μ‖ < 1 := hspec μ hμ_mem
    have hnorm_sq : ‖μ‖ ^ 2 = J.det := by
      rw [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq]
      dsimp only [μ, Δ] at hs2 ⊢
      linarith
    have hdet_lt : J.det < 1 := by
      have hsq : ‖μ‖ ^ 2 < 1 ^ 2 := by nlinarith [norm_nonneg μ]
      linarith
    refine ⟨?_, ?_, sub_pos.mpr hdet_lt⟩
    · have hsq4 : 4 * (1 - J.trace + J.det) = (J.trace - 2) ^ 2 + (-Δ) := by
        dsimp only [Δ]; ring
      nlinarith [sq_nonneg (J.trace - 2)]
    · have hsq4 : 4 * (1 + J.trace + J.det) = (J.trace + 2) ^ 2 + (-Δ) := by
        dsimp only [Δ]; ring
      nlinarith [sq_nonneg (J.trace + 2)]

private lemma norm_lt_one_of_schurInequalities_of_quad_eq_zero
    {J : Matrix (Fin 2) (Fin 2) ℝ} (hJ : schurInequalities J) {μ : ℂ}
    (hpoly : μ ^ 2 - (J.trace : ℂ) * μ + (J.det : ℂ) = 0) :
    ‖μ‖ < 1 := by
  obtain ⟨h1m, h1p, hdet⟩ := hJ
  have hre : μ.re ^ 2 - μ.im ^ 2 - J.trace * μ.re + J.det = 0 := by
    have h := congr_arg Complex.re hpoly
    simp only [sq, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.zero_re] at h
    linarith
  have him : (2 * μ.re - J.trace) * μ.im = 0 := by
    have h := congr_arg Complex.im hpoly
    simp only [sq, Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.zero_im] at h
    linarith
  have hnorm_sq : ‖μ‖ ^ 2 = μ.re ^ 2 + μ.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
  rcases mul_eq_zero.mp him with hre_mid | him0
  · have hre_eq : μ.re = J.trace / 2 := by linarith
    have hnsq_eq : μ.re ^ 2 + μ.im ^ 2 = J.det := by nlinarith
    have hlt1 : ‖μ‖ ^ 2 < 1 ^ 2 := by rw [hnorm_sq, hnsq_eq]; linarith
    nlinarith [norm_nonneg μ]
  · have hquad : μ.re ^ 2 - J.trace * μ.re + J.det = 0 := by
      rw [him0] at hre
      linarith
    have htr_lt : J.trace < 2 := by linarith
    have htr_gt : -2 < J.trace := by linarith
    have hlt1 : μ.re < 1 := by
      by_contra! hge
      have hprod : 0 ≤ (μ.re - 1) * (μ.re + 1 - J.trace) :=
        mul_nonneg (sub_nonneg.mpr hge) (by linarith)
      have hfactor : μ.re ^ 2 - J.trace * μ.re + J.det =
          (μ.re - 1) * (μ.re + 1 - J.trace) + (1 - J.trace + J.det) := by ring
      linarith
    have hgt_neg1 : -1 < μ.re := by
      by_contra! hle
      have hprod : 0 ≤ (-μ.re - 1) * (-μ.re + 1 + J.trace) :=
        mul_nonneg (by linarith) (by linarith)
      have hfactor : μ.re ^ 2 - J.trace * μ.re + J.det =
          (-μ.re - 1) * (-μ.re + 1 + J.trace) + (1 + J.trace + J.det) := by ring
      linarith
    have hsq_lt : ‖μ‖ ^ 2 < 1 := by
      rw [hnorm_sq, him0]
      nlinarith
    nlinarith [norm_nonneg μ]

/-- **2×2 Schur-Cohn stability equivalence**: a real $2 \times 2$ matrix `J` is Schur stable if
and only if `schurInequalities J` holds. -/
theorem isSchurStable_iff_schurInequalities (J : Matrix (Fin 2) (Fin 2) ℝ) :
    J.IsSchurStable ↔ schurInequalities J := by
  rw [Matrix.isSchurStable_iff_forall_mem_spectrum_norm_lt_one]
  refine ⟨schurInequalities_of_forall_mem_spectrum_norm_lt_one, fun hJ μ hμ ↦ ?_⟩
  exact norm_lt_one_of_schurInequalities_of_quad_eq_zero hJ
    ((mem_spectrum_ofReal_fin_two_iff J μ).mp hμ)

/-- A real $2 \times 2$ matrix `J` induces a discrete-time attracting linear endomorphism
`Matrix.toLin' J` if and only if `J` is Schur stable. -/
theorem isDiscreteAttracting_toLin'_iff_isSchurStable (J : Matrix (Fin 2) (Fin 2) ℝ) :
    Dynamics.IsDiscreteAttracting (Matrix.toLin' J) ↔ J.IsSchurStable := by
  simp only [Dynamics.isDiscreteAttracting_iff,
    Matrix.isSchurStable_iff_forall_mem_spectrum_norm_lt_one,
    mem_complexifiedSpectrum_toLin'_iff_mem_spectrum_ofReal]

/-- **2×2 Schur-Cohn spectral attraction equivalence**: `Matrix.toLin' J` is discrete-time
attracting if and only if `schurInequalities J` holds. -/
theorem isDiscreteAttracting_toLin'_iff_schurInequalities (J : Matrix (Fin 2) (Fin 2) ℝ) :
    Dynamics.IsDiscreteAttracting (Matrix.toLin' J) ↔ schurInequalities J :=
  (isDiscreteAttracting_toLin'_iff_isSchurStable J).trans
    (isSchurStable_iff_schurInequalities J)

end SchurCohn

/-! ### Fixed-point local asymptotic stability and spectral attraction bridges -/

section FixedPointBridges

/-- **2×2 Schur linearization on `Fin 2 → ℝ`**: if `xstar` is a fixed point of
`F : (Fin 2 → ℝ) → (Fin 2 → ℝ)` with Fréchet derivative `(Matrix.toLin' J).toContinuousLinearMap`
and `schurInequalities J`, then `xstar` is discrete-time locally asymptotically stable under `F`. -/
theorem isDiscreteLocallyAsymptoticallyStable_of_hasFDerivAt_schurInequalities
    {F : (Fin 2 → ℝ) → (Fin 2 → ℝ)} {xstar : Fin 2 → ℝ} {J : Matrix (Fin 2) (Fin 2) ℝ}
    (hfix : F xstar = xstar)
    (hF : HasFDerivAt F (Matrix.toLin' J).toContinuousLinearMap xstar)
    (hJ : schurInequalities J) :
    Dynamics.IsDiscreteLocallyAsymptoticallyStable F xstar :=
  Dynamics.isDiscreteLocallyAsymptoticallyStable_of_isSchurStable hfix hF
    ((isSchurStable_iff_schurInequalities J).mpr hJ)

/-- **2×2 Schur linearization via `Dynamics.jacobianMatrix`**: if `xstar` is a fixed point of a
differentiable map `F : (Fin 2 → ℝ) → (Fin 2 → ℝ)` whose coordinate Jacobian satisfies
`schurInequalities`, then `xstar` is discrete-time locally asymptotically stable under `F`. -/
theorem isDiscreteLocallyAsymptoticallyStable_of_schurInequalities
    {F : (Fin 2 → ℝ) → (Fin 2 → ℝ)} {xstar : Fin 2 → ℝ}
    (hfix : F xstar = xstar) (hdiff : DifferentiableAt ℝ F xstar)
    (hJ : schurInequalities (Dynamics.jacobianMatrix F xstar)) :
    Dynamics.IsDiscreteLocallyAsymptoticallyStable F xstar :=
  Dynamics.isDiscreteLocallyAsymptoticallyStable_of_hasFDerivAt_of_isSchurStable hfix
    hdiff.hasFDerivAt
    (fun v ↦ by
      change (fderiv ℝ F xstar).toLinearMap v = _
      rw [← Dynamics.toLin'_jacobianMatrix, Matrix.toLin'_apply])
    ((isSchurStable_iff_schurInequalities _).mpr hJ)

/-- **2×2 spectral attraction at a fixed point on `Fin 2 → ℝ`**: if `xstar` is a fixed point of
`F : (Fin 2 → ℝ) → (Fin 2 → ℝ)` with Fréchet derivative `(Matrix.toLin' J).toContinuousLinearMap`
and `schurInequalities J`, then `xstar` is a discrete-time attracting fixed point of `F`. -/
theorem isDiscreteAttractingPt_of_hasFDerivAt_schurInequalities
    {F : (Fin 2 → ℝ) → (Fin 2 → ℝ)} {xstar : Fin 2 → ℝ} {J : Matrix (Fin 2) (Fin 2) ℝ}
    (hfix : F xstar = xstar)
    (hF : HasFDerivAt F (Matrix.toLin' J).toContinuousLinearMap xstar)
    (hJ : schurInequalities J) :
    Dynamics.IsDiscreteAttractingPt F xstar := by
  refine ⟨hfix, hF.differentiableAt, ?_⟩
  rw [hF.fderiv]
  exact (isDiscreteAttracting_toLin'_iff_schurInequalities J).mpr hJ

/-- **2×2 spectral attraction via `Dynamics.jacobianMatrix`**: if `xstar` is a fixed point of a
differentiable map `F : (Fin 2 → ℝ) → (Fin 2 → ℝ)` whose coordinate Jacobian satisfies
`schurInequalities`, then `xstar` is a discrete-time attracting fixed point of `F`. -/
theorem isDiscreteAttractingPt_of_schurInequalities
    {F : (Fin 2 → ℝ) → (Fin 2 → ℝ)} {xstar : Fin 2 → ℝ}
    (hfix : F xstar = xstar) (hdiff : DifferentiableAt ℝ F xstar)
    (hJ : schurInequalities (Dynamics.jacobianMatrix F xstar)) :
    Dynamics.IsDiscreteAttractingPt F xstar := by
  refine ⟨hfix, hdiff, ?_⟩
  rw [← Dynamics.toLin'_jacobianMatrix]
  exact (isDiscreteAttracting_toLin'_iff_schurInequalities _).mpr hJ

/-- **2×2 Schur linearization on `ℝ × ℝ`**: if `p` is a fixed point of `F : ℝ × ℝ → ℝ × ℝ` whose
Fréchet derivative `L` has coordinate matrix `J : Matrix (Fin 2) (Fin 2) ℝ` satisfying
`schurInequalities J`, then `p` is discrete-time locally asymptotically stable under `F`. -/
theorem isDiscreteLocallyAsymptoticallyStable_prod_of_schurInequalities
    {F : ℝ × ℝ → ℝ × ℝ} {p : ℝ × ℝ} {L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)}
    {J : Matrix (Fin 2) (Fin 2) ℝ}
    (hfix : F p = p) (hF : HasFDerivAt F L p)
    (hLJ : ∀ v : ℝ × ℝ, L v = (J 0 0 * v.1 + J 0 1 * v.2, J 1 0 * v.1 + J 1 1 * v.2))
    (hJ : schurInequalities J) :
    Dynamics.IsDiscreteLocallyAsymptoticallyStable F p := by
  let e : (Fin 2 → ℝ) ≃L[ℝ] ℝ × ℝ := ContinuousLinearEquiv.finTwoArrow ℝ ℝ
  let f : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x ↦ e.symm (F (e x))
  let xstar : Fin 2 → ℝ := e.symm p
  have hex : e xstar = p := e.apply_symm_apply p
  have hf_fix : f xstar = xstar := by
    dsimp only [f]
    rw [hex, hfix]
  have hF' : HasFDerivAt F L (e xstar) := by rwa [hex]
  have hf_comp : HasFDerivAt f
      (e.symm.toContinuousLinearMap.comp (L.comp e.toContinuousLinearMap)) xstar :=
    e.symm.toContinuousLinearMap.hasFDerivAt.comp xstar
      (hF'.comp xstar e.toContinuousLinearMap.hasFDerivAt)
  have hf_lin :
      e.symm.toContinuousLinearMap.comp (L.comp e.toContinuousLinearMap) =
        (Matrix.toLin' J).toContinuousLinearMap := by
    ext v i
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two]
    have hev : e v = (v 0, v 1) := rfl
    rw [hev, hLJ (v 0, v 1)]
    fin_cases i <;> simp [e]
  rw [hf_lin] at hf_comp
  have hf_stab : Dynamics.IsDiscreteLocallyAsymptoticallyStable f xstar :=
    isDiscreteLocallyAsymptoticallyStable_of_hasFDerivAt_schurInequalities hf_fix hf_comp hJ
  have hconj : Function.Semiconj e.toHomeomorph f F := fun x ↦ by
    dsimp only [f, ContinuousLinearEquiv.coe_toHomeomorph]
    exact e.apply_symm_apply (F (e x))
  have hF_stab := (Dynamics.isDiscreteLocallyAsymptoticallyStable_homeomorph_iff
    e.toHomeomorph hconj).mpr hf_stab
  simpa [ContinuousLinearEquiv.coe_toHomeomorph, hex] using hF_stab

/-- **2×2 spectral attraction at a fixed point on `ℝ × ℝ`**: if `p` is a fixed point of
`F : ℝ × ℝ → ℝ × ℝ` whose Fréchet derivative `L` has coordinate matrix `J` satisfying
`schurInequalities J`, then `p` is a discrete-time attracting fixed point of `F`. -/
theorem isDiscreteAttractingPt_prod_of_schurInequalities
    {F : ℝ × ℝ → ℝ × ℝ} {p : ℝ × ℝ} {L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)}
    {J : Matrix (Fin 2) (Fin 2) ℝ}
    (hfix : F p = p) (hF : HasFDerivAt F L p)
    (hLJ : ∀ v : ℝ × ℝ, L v = (J 0 0 * v.1 + J 0 1 * v.2, J 1 0 * v.1 + J 1 1 * v.2))
    (hJ : schurInequalities J) :
    Dynamics.IsDiscreteAttractingPt F p := by
  refine ⟨hfix, hF.differentiableAt, ?_⟩
  rw [hF.fderiv]
  let e : (Fin 2 → ℝ) ≃L[ℝ] ℝ × ℝ := ContinuousLinearEquiv.finTwoArrow ℝ ℝ
  have hconj : e.toLinearEquiv.conj (Matrix.toLin' J) = L.toLinearMap := by
    apply LinearMap.ext
    intro v
    change e (Matrix.toLin' J (e.symm v)) = L v
    have hev : e.symm v = ![v.1, v.2] := by
      ext i
      fin_cases i <;> rfl
    rw [hev, hLJ v]
    apply Prod.ext <;> simp [e, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hchar : L.toLinearMap.charpoly = J.charpoly := by
    rw [← hconj, LinearEquiv.charpoly_conj, Matrix.charpoly_toLin']
  intro z hz
  rw [Dynamics.mem_complexifiedSpectrum_iff_aeval_charpoly, hchar,
    ← Dynamics.mem_complexifiedSpectrum_toLin'_iff_aeval_charpoly] at hz
  exact ((isDiscreteAttracting_toLin'_iff_schurInequalities J).mpr hJ) z hz

end FixedPointBridges

/-! ### Non-vacuity witness and sharpness counterexamples -/

section Witnesses

/-- Concrete non-vacuity witness: `[[1/2, 1/4], [-1/4, 1/2]]` satisfies `schurInequalities`, is
Schur stable, and induces a locally asymptotically stable and attracting fixed point on `ℝ × ℝ`. -/
theorem schurInequalities_witness :
    let J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1 / 2, 1 / 4], ![-1 / 4, 1 / 2]]
    let F : ℝ × ℝ → ℝ × ℝ := fun v ↦ (J 0 0 * v.1 + J 0 1 * v.2, J 1 0 * v.1 + J 1 1 * v.2)
    schurInequalities J ∧ J.IsSchurStable ∧
      Dynamics.IsDiscreteLocallyAsymptoticallyStable F (0, 0) ∧
      Dynamics.IsDiscreteAttractingPt F (0, 0) := by
  intro J F
  have hJ : schurInequalities J := by
    rw [schurInequalities_iff]
    norm_num [J, Matrix.trace_fin_two, Matrix.det_fin_two]
  have hS : J.IsSchurStable := (isSchurStable_iff_schurInequalities J).mpr hJ
  let L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    ((J 0 0) • ContinuousLinearMap.fst ℝ ℝ ℝ + (J 0 1) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      ((J 1 0) • ContinuousLinearMap.fst ℝ ℝ ℝ + (J 1 1) • ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hL_eq : F = L := by
    ext v <;> simp [F, L, smul_eq_mul]
  have hF : HasFDerivAt F L (0, 0) := by
    rw [hL_eq]
    exact L.hasFDerivAt
  refine ⟨hJ, hS,
    isDiscreteLocallyAsymptoticallyStable_prod_of_schurInequalities
      (by simp [F]) hF (fun v ↦ by simp [L, smul_eq_mul]) hJ,
    isDiscreteAttractingPt_prod_of_schurInequalities
      (by simp [F]) hF (fun v ↦ by simp [L, smul_eq_mul]) hJ⟩

private lemma not_schur_and_not_isSchurStable_of_not
    {J : Matrix (Fin 2) (Fin 2) ℝ} (hnot : ¬ schurInequalities J) :
    ¬ schurInequalities J ∧ ¬ J.IsSchurStable :=
  ⟨hnot, fun hS ↦ hnot ((isSchurStable_iff_schurInequalities J).mp hS)⟩

/-- Sharpness witness for `1 - tr J + det J > 0`: `diag(1, 0)` satisfies `1 + tr + det > 0`
and `1 - det > 0`, but fails `1 - tr + det > 0` and is not Schur stable. -/
theorem not_isSchurStable_diag_one_zero :
    let J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
    (1 + J.trace + J.det > 0) ∧ (1 - J.det > 0) ∧ ¬ schurInequalities J ∧ ¬ J.IsSchurStable := by
  intro J
  refine ⟨?_, ?_, not_schur_and_not_isSchurStable_of_not ?_⟩ <;>
    norm_num [schurInequalities_iff, J, Matrix.trace_fin_two, Matrix.det_fin_two]

/-- Sharpness witness for `1 + tr J + det J > 0`: `diag(-1, 0)` satisfies `1 - tr + det > 0`
and `1 - det > 0`, but fails `1 + tr + det > 0` and is not Schur stable. -/
theorem not_isSchurStable_diag_neg_one_zero :
    let J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![-1, 0]
    (1 - J.trace + J.det > 0) ∧ (1 - J.det > 0) ∧ ¬ schurInequalities J ∧ ¬ J.IsSchurStable := by
  intro J
  refine ⟨?_, ?_, not_schur_and_not_isSchurStable_of_not ?_⟩ <;>
    norm_num [schurInequalities_iff, J, Matrix.trace_fin_two, Matrix.det_fin_two]

/-- Sharpness witness for `1 - det J > 0`: the quarter-turn rotation `[[0, -1], [1, 0]]`
satisfies `1 - tr + det > 0` and `1 + tr + det > 0`, but fails `1 - det > 0` and is not Schur
stable. -/
theorem not_isSchurStable_rotQuarter :
    let J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, -1], ![1, 0]]
    (1 - J.trace + J.det > 0) ∧ (1 + J.trace + J.det > 0) ∧
      ¬ schurInequalities J ∧ ¬ J.IsSchurStable := by
  intro J
  refine ⟨?_, ?_, not_schur_and_not_isSchurStable_of_not ?_⟩ <;>
    norm_num [schurInequalities_iff, J, Matrix.trace_fin_two, Matrix.det_fin_two]

end Witnesses

end Papers.arxiv_2601_20523
