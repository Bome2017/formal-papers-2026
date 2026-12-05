module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shengbo Ma, Luhao Xue, Zhiwen Zhang,
   "Parametric Sensitivity of POD Reduced-Order Models for Semilinear Evolution Equations with
   Applications to G-Equations", arXiv:2607.23212, https://arxiv.org/abs/2607.23212. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_23212.ViscousGEquation

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.Fourier.Torus.Decay

/-!
# Example 3: Mean-Free Viscous Strain G-Equation Verification

This module formalizes the pointwise strain quotient and its global Lipschitz estimate on a real
inner product space, the incompressible two-dimensional strain cellular velocity field together
with its periodic Jacobian operator and sharp $L^\infty$ operator-norm bound, the nonlinear strain
operator on the zero-mean periodic Gelfand triple, and the verification of all structural
assumptions and numerical benchmark data under standard Lean axioms.

## Main declarations

- **Strain quotient**: `strainQuotient`, `abs_strainQuotient_le`, `abs_strainQuotient_sub_le`,
  `continuous_strainQuotient`.
- **Strain cellular flow and Jacobian**: `strainFlowV0`, `strainFlowV0_lift_eq`,
  `norm_strainFlowV0_le`, `strainFlowJacobian`, `fderiv_lift_strainFlow`,
  `div_lift_strainFlowV0_eq_zero`, `norm_strainFlowJacobian_le`, `norm_strainFlowJacobian_zero`.
- **Mean-free strain G-equation and benchmark**: `strainGPointwise`, `strainGEnergyL2`,
  `strainGNonlinear`, `isCrossSpaceLipschitz_strainGNonlinear`,
  `isNonlinearParamCont_strainGNonlinear`, `strainG_assumptions`, `strainGInitialDatum`,
  `strainG_benchmark`.

## Source correspondence

- `ex_article_V5_26pages.tex` (`arXiv:2607.23212`): Example 3,
  `\eqref{eq:strain-quotient-lipschitz}`, and
  Appendix `\label{section: Verification}`.

## Formalization Notes

None.
-/

public section
noncomputable section
namespace Papers.arxiv_2607_23212

open Complex Filter MeasureTheory Set Topology
open scoped ContDiff ENNReal InnerProductSpace

local instance instFactOnePosStrainG : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-! ### Pointwise Strain Quotient and Global Lipschitz Inequality -/
section StrainQuotient
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
/-- Pointwise normalized quadratic strain quotient $p \mapsto \langle p, M p \rangle / \|p\|$,
continuously extended by $0$ at $p = 0$. -/
def strainQuotient (M : E →L[ℝ] E) (p : E) : ℝ := if ‖p‖ = 0 then 0 else ⟪p, M p⟫_ℝ / ‖p‖
/-- Defining formula for `Papers.arxiv_2607_23212.strainQuotient`. -/
theorem strainQuotient_def (M : E →L[ℝ] E) (p : E) :
    strainQuotient M p = if ‖p‖ = 0 then 0 else ⟪p, M p⟫_ℝ / ‖p‖ := by rfl
/-- The pointwise strain quotient vanishes at the origin. -/
@[simp, grind =]
theorem strainQuotient_zero (M : E →L[ℝ] E) : strainQuotient M 0 = 0 := by simp [strainQuotient_def]
/-- Away from the origin, `strainQuotient M p` equals $\langle p, M p \rangle / \|p\|$. -/
theorem strainQuotient_of_ne_zero (M : E →L[ℝ] E) {p : E} (hp : p ≠ 0) :
    strainQuotient M p = ⟪p, M p⟫_ℝ / ‖p‖ := by
  rw [strainQuotient_def, ite_eq_right_iff.mpr fun h ↦ absurd (norm_eq_zero.mp h) hp]
/-- Unconditional division representation of `Papers.arxiv_2607_23212.strainQuotient`. -/
theorem strainQuotient_eq_div (M : E →L[ℝ] E) (p : E) : strainQuotient M p = ⟪p, M p⟫_ℝ / ‖p‖ := by
  by_cases hp : p = 0 <;> [simp [hp]; exact strainQuotient_of_ne_zero M hp]
/-- Linearity of `strainQuotient` with respect to operator subtraction. -/
theorem strainQuotient_sub_left (M N : E →L[ℝ] E) (p : E) :
    strainQuotient (M - N) p = strainQuotient M p - strainQuotient N p := by
  rw [strainQuotient_eq_div, strainQuotient_eq_div, strainQuotient_eq_div, sub_apply,
    inner_sub_right, sub_div]
/-- Sublinear growth bound $|q_M(p)| \le \|M\| \|p\|$ for the pointwise strain quotient. -/
theorem abs_strainQuotient_le (M : E →L[ℝ] E) (p : E) : |strainQuotient M p| ≤ ‖M‖ * ‖p‖ := by
  by_cases hp : p = 0; · simp [hp]
  have hp_pos : 0 < ‖p‖ := norm_pos_iff.mpr hp
  rw [strainQuotient_of_ne_zero M hp, abs_div, abs_of_pos hp_pos, div_le_iff₀ hp_pos]
  exact (abs_real_inner_le_norm p (M p)).trans
    ((mul_le_mul_of_nonneg_left (M.le_opNorm p) (norm_nonneg p)).trans_eq (by ring))
private lemma abs_strainQuotient_sub_le_of_norm_le (M : E →L[ℝ] E) {p q : E} (hqp : ‖q‖ ≤ ‖p‖) :
    |strainQuotient M p - strainQuotient M q| ≤ 3 * ‖M‖ * ‖p - q‖ := by
  by_cases hp : p = 0; · simp [hp, norm_le_zero_iff.mp (by simpa [hp] using hqp)]
  by_cases hq : q = 0
  · subst hq; rw [strainQuotient_zero, sub_zero, sub_zero]
    exact (abs_strainQuotient_le M p).trans (by nlinarith [norm_nonneg M, norm_nonneg p])
  have hp_pos : 0 < ‖p‖ := norm_pos_iff.mpr hp
  have hq_pos : 0 < ‖q‖ := norm_pos_iff.mpr hq
  have hdecomp : strainQuotient M p - strainQuotient M q = ⟪p - q, M p⟫_ℝ / ‖p‖ +
      ⟪q, M (p - q)⟫_ℝ / ‖p‖ + strainQuotient M q * (‖q‖ - ‖p‖) / ‖p‖ := by
    rw [strainQuotient_of_ne_zero M hp, strainQuotient_of_ne_zero M hq,
      show ⟪p, M p⟫_ℝ = ⟪p - q, M p⟫_ℝ + ⟪q, M (p - q)⟫_ℝ + ⟪q, M q⟫_ℝ by
        rw [add_assoc, ← inner_add_right, ← map_add, sub_add_cancel, ← inner_add_left,
          sub_add_cancel]]
    field_simp [hp_pos.ne', hq_pos.ne']; ring
  have h1 : |⟪p - q, M p⟫_ℝ / ‖p‖| ≤ ‖M‖ * ‖p - q‖ := by
    rw [abs_div, abs_of_pos hp_pos, div_le_iff₀ hp_pos]
    exact (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_left (M.le_opNorm p) (norm_nonneg _)).trans_eq (by ring))
  have h2 : |⟪q, M (p - q)⟫_ℝ / ‖p‖| ≤ ‖M‖ * ‖p - q‖ := by
    rw [abs_div, abs_of_pos hp_pos, div_le_iff₀ hp_pos]
    exact (abs_real_inner_le_norm _ _).trans ((mul_le_mul hqp (M.le_opNorm (p - q))
      (norm_nonneg _) (norm_nonneg _)).trans_eq (by ring))
  have h3 : |strainQuotient M q * (‖q‖ - ‖p‖) / ‖p‖| ≤ ‖M‖ * ‖p - q‖ := by
    rw [abs_div, abs_mul, abs_of_pos hp_pos, div_le_iff₀ hp_pos]
    have hnpq : |‖q‖ - ‖p‖| ≤ ‖p - q‖ := by rw [norm_sub_rev]; exact abs_norm_sub_norm_le q p
    exact (mul_le_mul (abs_strainQuotient_le M q) hnpq (abs_nonneg _)
      (mul_nonneg (norm_nonneg M) (norm_nonneg q))).trans
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hqp (norm_nonneg M))
        (norm_nonneg _)).trans_eq (by ring))
  rw [hdecomp]
  exact (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans
    ((add_le_add (add_le_add h1 h2) h3).trans_eq (by ring)))
/-- Global pointwise Lipschitz inequality for the normalized quadratic strain quotient:
$|q_M(p) - q_M(q)| \le 3 \|M\| \|p - q\|$ for all $p, q \in E$. -/
theorem abs_strainQuotient_sub_le (M : E →L[ℝ] E) (p q : E) :
    |strainQuotient M p - strainQuotient M q| ≤ 3 * ‖M‖ * ‖p - q‖ := by
  rcases le_total ‖q‖ ‖p‖ with hqp | hpq
  · exact abs_strainQuotient_sub_le_of_norm_le M hqp
  · rw [abs_sub_comm, norm_sub_rev]; exact abs_strainQuotient_sub_le_of_norm_le M hpq
/-- Joint continuity of `(M, p) ↦ strainQuotient M p` on `(E →L[ℝ] E) × E`. -/
theorem continuous_strainQuotient :
    Continuous fun Mp : (E →L[ℝ] E) × E ↦ strainQuotient Mp.1 Mp.2 := by
  refine Metric.continuous_iff.mpr fun ⟨M₀, p₀⟩ ε hε ↦ ?_
  have hden_pos : 0 < ‖p₀‖ + 3 * ‖M₀‖ + 2 := by positivity
  let δ := min 1 (ε / (‖p₀‖ + 3 * ‖M₀‖ + 2))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hε hden_pos)
  refine ⟨δ, hδ_pos, fun ⟨M, p⟩ hdist ↦ ?_⟩
  have hdM : ‖M - M₀‖ < δ :=
    (le_max_left ‖M - M₀‖ ‖p - p₀‖).trans_lt (by simpa [Prod.dist_eq, dist_eq_norm] using hdist)
  have hdp : ‖p - p₀‖ < δ :=
    (le_max_right ‖M - M₀‖ ‖p - p₀‖).trans_lt (by simpa [Prod.dist_eq, dist_eq_norm] using hdist)
  have hp_le : ‖p‖ ≤ ‖p₀‖ + 1 := by linarith [norm_le_insert' p p₀, hdp.le.trans (min_le_left _ _)]
  have hlt : δ * (‖p₀‖ + 1) + 3 * ‖M₀‖ * δ < δ * (‖p₀‖ + 3 * ‖M₀‖ + 2) := by
    rw [show δ * (‖p₀‖ + 1) + 3 * ‖M₀‖ * δ = δ * (‖p₀‖ + 3 * ‖M₀‖ + 1) by ring]
    exact mul_lt_mul_of_pos_left (by linarith) hδ_pos
  rw [Real.dist_eq, show strainQuotient M p - strainQuotient M₀ p₀ =
      strainQuotient (M - M₀) p + (strainQuotient M₀ p - strainQuotient M₀ p₀) by
    rw [strainQuotient_sub_left]; ring]
  exact ((abs_add_le _ _).trans (add_le_add (abs_strainQuotient_le (M - M₀) p)
    (abs_strainQuotient_sub_le M₀ p p₀))).trans_lt (((add_le_add
      (mul_le_mul hdM.le hp_le (norm_nonneg _) (by positivity))
      (mul_le_mul_of_nonneg_left hdp.le (by positivity))).trans_lt hlt).trans_le
      ((mul_le_mul_of_nonneg_right (min_le_right _ _) hden_pos.le).trans_eq
        (div_mul_cancel₀ ε hden_pos.ne')))
end StrainQuotient

/-! ### Two-Dimensional Strain Cellular Flow and Periodic Jacobian -/
section StrainCellularFlow
/-- Two-dimensional cellular velocity field $\vec V_0(x, y) = (-\cos(2\pi x)\sin(2\pi y),
\sin(2\pi x)\cos(2\pi y))^\top$ on `UnitAddTorus (Fin 2)`. -/
def strainFlowV0 (z : UnitAddTorus (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2
    ![-(1 / 2 : ℝ) * ((UnitAddTorus.mFourier ![1, 1] z).im - (UnitAddTorus.mFourier ![1, -1] z).im),
      (1 / 2 : ℝ) * ((UnitAddTorus.mFourier ![1, 1] z).im + (UnitAddTorus.mFourier ![1, -1] z).im)]
/-- Defining formula for `Papers.arxiv_2607_23212.strainFlowV0`. -/
theorem strainFlowV0_def : strainFlowV0 = fun z : UnitAddTorus (Fin 2) ↦ WithLp.toLp 2
    ![-(1 / 2 : ℝ) * ((UnitAddTorus.mFourier ![1, 1] z).im - (UnitAddTorus.mFourier ![1, -1] z).im),
      (1 / 2 : ℝ) * ((UnitAddTorus.mFourier ![1, 1] z).im +
        (UnitAddTorus.mFourier ![1, -1] z).im)] := by rfl
/-- Continuity of `Papers.arxiv_2607_23212.strainFlowV0` on `UnitAddTorus (Fin 2)`. -/
theorem continuous_strainFlowV0 : Continuous strainFlowV0 := by
  rw [strainFlowV0_def]
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact continuous_const.mul ((Complex.continuous_im.comp
      (UnitAddTorus.mFourier ![1, 1]).continuous).sub
      (Complex.continuous_im.comp (UnitAddTorus.mFourier ![1, -1]).continuous))
  · exact continuous_const.mul ((Complex.continuous_im.comp
      (UnitAddTorus.mFourier ![1, 1]).continuous).add
      (Complex.continuous_im.comp (UnitAddTorus.mFourier ![1, -1]).continuous))
private lemma mFourier_lift_eq_two (k : Fin 2 → ℤ) (x : EuclideanSpace ℝ (Fin 2)) :
    UnitAddTorus.mFourier k (fun i ↦ ((x i : ℝ) : UnitAddCircle)) =
      (Real.cos (2 * Real.pi * ((k 0 : ℝ) * x 0 + (k 1 : ℝ) * x 1)) : ℂ) +
        (Real.sin (2 * Real.pi * ((k 0 : ℝ) * x 0 + (k 1 : ℝ) * x 1)) : ℂ) * I := by
  rw [TauCeti.UnitAddTorus.mFourier_coe_apply]
  have harg : (2 * ↑Real.pi * I * ∑ i : Fin 2, (k i : ℂ) * ((x i : ℝ) : ℂ)) =
      ((2 * Real.pi * ((k 0 : ℝ) * x 0 + (k 1 : ℝ) * x 1) : ℝ) : ℂ) * I := by
    rw [Fin.sum_univ_two]; push_cast; ring
  rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
private lemma mFourier_lift_re_two (k : Fin 2 → ℤ) (x : EuclideanSpace ℝ (Fin 2)) :
    (UnitAddTorus.mFourier k (fun i ↦ ((x i : ℝ) : UnitAddCircle))).re =
      Real.cos (2 * Real.pi * ((k 0 : ℝ) * x 0 + (k 1 : ℝ) * x 1)) := by
  rw [mFourier_lift_eq_two]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im]; ring
private lemma mFourier_lift_im_two (k : Fin 2 → ℤ) (x : EuclideanSpace ℝ (Fin 2)) :
    (UnitAddTorus.mFourier k (fun i ↦ ((x i : ℝ) : UnitAddCircle))).im =
      Real.sin (2 * Real.pi * ((k 0 : ℝ) * x 0 + (k 1 : ℝ) * x 1)) := by
  rw [mFourier_lift_eq_two]
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_re,
    Complex.I_im]; ring
/-- Lifting `strainFlowV0` to `EuclideanSpace ℝ (Fin 2)` recovers
$(-\cos(2\pi x)\sin(2\pi y), \sin(2\pi x)\cos(2\pi y))^\top$. -/
theorem strainFlowV0_lift_eq (x : EuclideanSpace ℝ (Fin 2)) :
    strainFlowV0 (fun i ↦ ((x i : ℝ) : UnitAddCircle)) =
      WithLp.toLp 2 ![-Real.cos (2 * Real.pi * x 0) * Real.sin (2 * Real.pi * x 1),
        Real.sin (2 * Real.pi * x 0) * Real.cos (2 * Real.pi * x 1)] := by
  have hp : (UnitAddTorus.mFourier ![1, 1] (fun j ↦ ((x j : ℝ) : UnitAddCircle))).im =
      Real.sin (2 * Real.pi * x 0 + 2 * Real.pi * x 1) := by
    rw [mFourier_lift_im_two]; simp; ring_nf
  have hm : (UnitAddTorus.mFourier ![1, -1] (fun j ↦ ((x j : ℝ) : UnitAddCircle))).im =
      Real.sin (2 * Real.pi * x 0 - 2 * Real.pi * x 1) := by
    rw [mFourier_lift_im_two]; simp; ring_nf
  ext i; fin_cases i <;>
    simp only [strainFlowV0, PiLp.toLp_apply, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
      Matrix.cons_val_one] <;> rw [hp, hm, Real.sin_add, Real.sin_sub] <;> ring
/-- Uniform Euclidean norm bound $\|\vec V_0(z)\|_2 \le 1$ on `UnitAddTorus (Fin 2)`. -/
theorem norm_strainFlowV0_le (z : UnitAddTorus (Fin 2)) : ‖strainFlowV0 z‖ ≤ 1 := by
  let s₁ := (UnitAddTorus.mFourier ![1, 1] z).im
  let s₂ := (UnitAddTorus.mFourier ![1, -1] z).im
  have hs₁ : s₁ ^ 2 ≤ 1 := by
    nlinarith [abs_nonneg s₁, sq_abs s₁,
      (Complex.abs_im_le_norm _).trans_eq (UnitAddTorus.norm_mFourier_apply ![1, 1] z)]
  have hs₂ : s₂ ^ 2 ≤ 1 := by
    nlinarith [abs_nonneg s₂, sq_abs s₂,
      (Complex.abs_im_le_norm _).trans_eq (UnitAddTorus.norm_mFourier_apply ![1, -1] z)]
  have hsq : ‖strainFlowV0 z‖ ^ 2 ≤ 1 ^ 2 := by
    rw [strainFlowV0, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
    change (-(1 / 2 : ℝ) * (s₁ - s₂)) ^ 2 + ((1 / 2 : ℝ) * (s₁ + s₂)) ^ 2 ≤ 1 ^ 2; nlinarith
  nlinarith [norm_nonneg (strainFlowV0 z)]
private lemma strainFlowV0_lift_eq_sum (x : EuclideanSpace ℝ (Fin 2)) :
    strainFlowV0 (fun i ↦ ((x i : ℝ) : UnitAddCircle)) =
      (-Real.cos (2 * Real.pi * x 0) * Real.sin (2 * Real.pi * x 1)) •
          EuclideanSpace.basisFun (Fin 2) ℝ 0 +
        (Real.sin (2 * Real.pi * x 0) * Real.cos (2 * Real.pi * x 1)) •
          EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
  rw [strainFlowV0_lift_eq]; ext i; fin_cases i <;> simp [EuclideanSpace.basisFun_apply]
/-- Smoothness of the periodic lift of `Papers.arxiv_2607_23212.strainFlowV0`. -/
theorem contDiff_lift_strainFlowV0 :
    ContDiff ℝ 1 fun x : EuclideanSpace ℝ (Fin 2) ↦
      strainFlowV0 (fun i ↦ ((x i : ℝ) : UnitAddCircle)) := by
  rw [funext strainFlowV0_lift_eq_sum]
  have hp (i : Fin 2) : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦ 2 * Real.pi * x i) :=
    contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff
  exact (((Real.contDiff_cos.comp (hp 0)).neg.mul (Real.contDiff_sin.comp (hp 1))).smul
    contDiff_const).add (((Real.contDiff_sin.comp (hp 0)).mul (Real.contDiff_cos.comp (hp 1))).smul
      contDiff_const)
private def strainModeOpMinus : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) -
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))).smulRight
    (EuclideanSpace.basisFun (Fin 2) ℝ 0 + EuclideanSpace.basisFun (Fin 2) ℝ 1)
private def strainModeOpPlus : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) +
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))).smulRight
    (-EuclideanSpace.basisFun (Fin 2) ℝ 0 + EuclideanSpace.basisFun (Fin 2) ℝ 1)
/-- Periodic spatial Jacobian field $\nabla \vec V(z)$ for $\vec V = A \vec V_0$. -/
def strainFlowJacobian (A : ℝ) (z : UnitAddTorus (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (Real.pi * A * (UnitAddTorus.mFourier ![1, -1] z).re) • strainModeOpMinus +
    (Real.pi * A * (UnitAddTorus.mFourier ![1, 1] z).re) • strainModeOpPlus
/-- Defining formula for `Papers.arxiv_2607_23212.strainFlowJacobian`. -/
theorem strainFlowJacobian_def (A : ℝ) (z : UnitAddTorus (Fin 2)) :
    strainFlowJacobian A z =
      (Real.pi * A * (UnitAddTorus.mFourier ![1, -1] z).re) •
          (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) -
              (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))).smulRight
            (EuclideanSpace.basisFun (Fin 2) ℝ 0 + EuclideanSpace.basisFun (Fin 2) ℝ 1)) +
        (Real.pi * A * (UnitAddTorus.mFourier ![1, 1] z).re) •
          (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) +
              (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))).smulRight
            (-EuclideanSpace.basisFun (Fin 2) ℝ 0 + EuclideanSpace.basisFun (Fin 2) ℝ 1)) := by rfl
/-- Continuity of the periodic Jacobian operator field `strainFlowJacobian A`. -/
theorem continuous_strainFlowJacobian (A : ℝ) : Continuous (strainFlowJacobian A) :=
  ((continuous_const.mul (Complex.continuous_re.comp
    (UnitAddTorus.mFourier ![1, -1]).continuous)).smul continuous_const).add
      ((continuous_const.mul (Complex.continuous_re.comp
        (UnitAddTorus.mFourier ![1, 1]).continuous)).smul continuous_const)
private lemma strainFlowJacobian_apply_eq (A : ℝ) (z : UnitAddTorus (Fin 2))
    (v : EuclideanSpace ℝ (Fin 2)) :
    strainFlowJacobian A z v = WithLp.toLp 2
      ![Real.pi * A * ((UnitAddTorus.mFourier ![1, -1] z).re * (v 0 - v 1) -
          (UnitAddTorus.mFourier ![1, 1] z).re * (v 0 + v 1)),
        Real.pi * A * ((UnitAddTorus.mFourier ![1, -1] z).re * (v 0 - v 1) +
          (UnitAddTorus.mFourier ![1, 1] z).re * (v 0 + v 1))] := by
  have hp0 : (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) v = v 0 := rfl
  have hp1 : (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) v = v 1 := rfl
  ext i; fin_cases i <;>
    simp [strainFlowJacobian, strainModeOpMinus, strainModeOpPlus, EuclideanSpace.basisFun_apply,
      hp0, hp1] <;> ring
/-- Explicit matrix-vector action of `strainFlowJacobian` on the periodic lift in $\mathbb{R}^2$. -/
theorem strainFlowJacobian_lift_apply (A : ℝ) (x v : EuclideanSpace ℝ (Fin 2)) :
    strainFlowJacobian A (fun i ↦ ((x i : ℝ) : UnitAddCircle)) v = WithLp.toLp 2
      ![2 * Real.pi * A * (Real.sin (2 * Real.pi * x 0) * Real.sin (2 * Real.pi * x 1) * v 0 -
          Real.cos (2 * Real.pi * x 0) * Real.cos (2 * Real.pi * x 1) * v 1),
        2 * Real.pi * A * (Real.cos (2 * Real.pi * x 0) * Real.cos (2 * Real.pi * x 1) * v 0 -
          Real.sin (2 * Real.pi * x 0) * Real.sin (2 * Real.pi * x 1) * v 1)] := by
  have hp : (UnitAddTorus.mFourier ![1, 1] (fun j ↦ ((x j : ℝ) : UnitAddCircle))).re =
      Real.cos (2 * Real.pi * x 0 + 2 * Real.pi * x 1) := by
    rw [mFourier_lift_re_two]; simp; ring_nf
  have hm : (UnitAddTorus.mFourier ![1, -1] (fun j ↦ ((x j : ℝ) : UnitAddCircle))).re =
      Real.cos (2 * Real.pi * x 0 - 2 * Real.pi * x 1) := by
    rw [mFourier_lift_re_two]; simp; ring_nf
  rw [strainFlowJacobian_apply_eq, hp, hm, Real.cos_add, Real.cos_sub]
  ext i; fin_cases i <;> simp <;> ring
/-- The Fréchet derivative of the periodic lift of $A \vec V_0$ at $x \in \mathbb{R}^2$ coincides
with `strainFlowJacobian A` evaluated at the projected torus point. -/
theorem fderiv_lift_strainFlow (A : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦
      A • strainFlowV0 (fun i ↦ ((y i : ℝ) : UnitAddCircle))) x =
        strainFlowJacobian A (fun i ↦ ((x i : ℝ) : UnitAddCircle)) := by
  let L (i : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    (2 * Real.pi) • (EuclideanSpace.proj (𝕜 := ℝ) i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
  have hL (i : Fin 2) : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ 2 * Real.pi * y i)
      (L i) x := ((EuclideanSpace.proj (𝕜 := ℝ) i :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt (x := x)).const_smul (2 * Real.pi)
  have hfn : (fun y : EuclideanSpace ℝ (Fin 2) ↦
        A • strainFlowV0 (fun i ↦ ((y i : ℝ) : UnitAddCircle))) =
      fun y ↦ A • ((-Real.cos (2 * Real.pi * y 0) * Real.sin (2 * Real.pi * y 1)) •
          EuclideanSpace.basisFun (Fin 2) ℝ 0 +
        (Real.sin (2 * Real.pi * y 0) * Real.cos (2 * Real.pi * y 1)) •
          EuclideanSpace.basisFun (Fin 2) ℝ 1) := funext fun y ↦ by rw [strainFlowV0_lift_eq_sum]
  have htot : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦
      A • ((-Real.cos (2 * Real.pi * y 0) * Real.sin (2 * Real.pi * y 1)) •
          EuclideanSpace.basisFun (Fin 2) ℝ 0 +
        (Real.sin (2 * Real.pi * y 0) * Real.cos (2 * Real.pi * y 1)) •
          EuclideanSpace.basisFun (Fin 2) ℝ 1)) _ x :=
    (((((Real.hasDerivAt_cos _).comp_hasFDerivAt x (hL 0)).neg.mul
      ((Real.hasDerivAt_sin _).comp_hasFDerivAt x (hL 1))).smul_const
        (EuclideanSpace.basisFun (Fin 2) ℝ 0)).add
      ((((Real.hasDerivAt_sin _).comp_hasFDerivAt x (hL 0)).mul
        ((Real.hasDerivAt_cos _).comp_hasFDerivAt x (hL 1))).smul_const
          (EuclideanSpace.basisFun (Fin 2) ℝ 1))).const_smul A
  rw [hfn, htot.fderiv]; ext v i; rw [strainFlowJacobian_lift_apply]
  fin_cases i <;> simp [L, EuclideanSpace.basisFun_apply] <;> ring
private lemma div_lift_smul_strainFlowV0_eq_zero (A : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ∑ j : Fin 2, (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦
      A • strainFlowV0 (fun i ↦ ((y i : ℝ) : UnitAddCircle))) x
        (EuclideanSpace.basisFun (Fin 2) ℝ j)) j = 0 := by
  rw [fderiv_lift_strainFlow, Fin.sum_univ_two, strainFlowJacobian_lift_apply,
    strainFlowJacobian_lift_apply]; simp [EuclideanSpace.basisFun_apply]
/-- Pointwise incompressibility $\nabla \cdot \vec V_0 = 0$ on the periodic lift. -/
theorem div_lift_strainFlowV0_eq_zero (x : EuclideanSpace ℝ (Fin 2)) :
    ∑ j : Fin 2, (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦
      strainFlowV0 (fun i ↦ ((y i : ℝ) : UnitAddCircle))) x
        (EuclideanSpace.basisFun (Fin 2) ℝ j)) j = 0 := by
  simpa only [one_smul] using div_lift_smul_strainFlowV0_eq_zero 1 x
/-- Sharp uniform operator-norm bound $\|\nabla \vec V(z)\|_{\mathrm{op}} \le 2\pi |A|$. -/
theorem norm_strainFlowJacobian_le (A : ℝ) (z : UnitAddTorus (Fin 2)) :
    ‖strainFlowJacobian A z‖ ≤ 2 * Real.pi * |A| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  let cm := (UnitAddTorus.mFourier ![1, -1] z).re
  let cp := (UnitAddTorus.mFourier ![1, 1] z).re
  have hcm : cm ^ 2 ≤ 1 := by
    nlinarith [abs_nonneg cm, sq_abs cm,
      (Complex.abs_re_le_norm _).trans_eq (UnitAddTorus.norm_mFourier_apply ![1, -1] z)]
  have hcp : cp ^ 2 ≤ 1 := by
    nlinarith [abs_nonneg cp, sq_abs cp,
      (Complex.abs_re_le_norm _).trans_eq (UnitAddTorus.norm_mFourier_apply ![1, 1] z)]
  have hsq : ‖strainFlowJacobian A z v‖ ^ 2 ≤ (2 * Real.pi * |A| * ‖v‖) ^ 2 := by
    rw [strainFlowJacobian_apply_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, mul_pow,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show (Real.pi * A * (cm * (v 0 - v 1) - cp * (v 0 + v 1))) ^ 2 +
        (Real.pi * A * (cm * (v 0 - v 1) + cp * (v 0 + v 1))) ^ 2 =
        2 * Real.pi ^ 2 * A ^ 2 * (cm ^ 2 * (v 0 - v 1) ^ 2 + cp ^ 2 * (v 0 + v 1) ^ 2) by ring,
      show (2 * Real.pi * |A|) ^ 2 * (v 0 ^ 2 + v 1 ^ 2) =
        2 * Real.pi ^ 2 * A ^ 2 * ((v 0 - v 1) ^ 2 + (v 0 + v 1) ^ 2) by
          rw [show (2 * Real.pi * |A|) ^ 2 = 4 * Real.pi ^ 2 * |A| ^ 2 by ring, sq_abs]; ring]
    exact mul_le_mul_of_nonneg_left (add_le_add
      ((mul_le_mul_of_nonneg_right hcm (sq_nonneg _)).trans_eq (one_mul _))
      ((mul_le_mul_of_nonneg_right hcp (sq_nonneg _)).trans_eq (one_mul _))) (by positivity)
  have hrhs_nonneg : 0 ≤ 2 * Real.pi * |A| * ‖v‖ := by positivity
  nlinarith [norm_nonneg (strainFlowJacobian A z v)]
/-- Sharpness of `norm_strainFlowJacobian_le`: at $z = 0$, the operator norm equals $2\pi |A|$. -/
theorem norm_strainFlowJacobian_zero (A : ℝ) : ‖strainFlowJacobian A 0‖ = 2 * Real.pi * |A| := by
  refine le_antisymm (norm_strainFlowJacobian_le A 0) ?_
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.basisFun (Fin 2) ℝ 0
  have he₀ : ‖e₀‖ = 1 := (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.1 0
  have he₁ : ‖EuclideanSpace.basisFun (Fin 2) ℝ 1‖ = 1 :=
    (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.1 1
  have heval : strainFlowJacobian A 0 e₀ =
      (2 * Real.pi * A) • EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
    rw [show (0 : UnitAddTorus (Fin 2)) =
      fun i ↦ (((0 : EuclideanSpace ℝ (Fin 2)) i : ℝ) : UnitAddCircle) by ext i; simp,
      strainFlowJacobian_lift_apply]
    ext i; fin_cases i <;> simp [e₀, EuclideanSpace.basisFun_apply]
  have hle := (strainFlowJacobian A 0).le_opNorm e₀
  rwa [heval, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos Real.two_pi_pos, he₀, mul_one,
    he₁, mul_one] at hle
private lemma integral_mFourier_eq_zero_strain {m : Fin 2 → ℤ} (hm0 : m ≠ 0) :
    ∫ z : UnitAddTorus (Fin 2), UnitAddTorus.mFourier m z = 0 := by
  have hm := TauCeti.UnitAddTorus.mFourierCoeff_mFourier m 0
  rw [Pi.single_apply, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hm0] at hm
  simpa [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, UnitAddTorus.mFourier_zero]
    using hm
private lemma integral_mFourier_im_eq_zero_strain {k : Fin 2 → ℤ} (hk : k ≠ 0) :
    ∫ z : UnitAddTorus (Fin 2), (UnitAddTorus.mFourier k z).im = 0 := by
  have hint : Integrable (UnitAddTorus.mFourier k : UnitAddTorus (Fin 2) → ℂ) :=
    (UnitAddTorus.mFourier k).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  simpa [Complex.imCLM_apply, integral_mFourier_eq_zero_strain hk] using
    Complex.imCLM.integral_comp_comm hint
/-- Zero spatial mean of $z \mapsto \langle \vec V_0(z), \vec P \rangle_{\mathbb{R}^2}$. -/
theorem isPeriodicZeroMean_strainFlowDot (P_dir : EuclideanSpace ℝ (Fin 2)) :
    UnitAddTorus.IsPeriodicZeroMean
      (periodicInnerL2 strainFlowV0 continuous_strainFlowV0 P_dir) := by
  rw [UnitAddTorus.isPeriodicZeroMean_iff,
    UnitAddTorus.torusCosCoeff_congr_ae ((UnitAddTorus.ae_periodicBoxMeasure_iff zero_lt_one).1
      (periodicInnerL2_apply_ae strainFlowV0 continuous_strainFlowV0 P_dir)),
    UnitAddTorus.torusCosCoeff_zero]
  have hint (k : Fin 2 → ℤ) : Integrable (fun z : UnitAddTorus (Fin 2) ↦
      (UnitAddTorus.mFourier k z).im) := (Complex.continuous_im.comp
    (UnitAddTorus.mFourier k).continuous).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [show (fun z : UnitAddTorus (Fin 2) ↦ ⟪strainFlowV0 z, P_dir⟫_ℝ) = fun z ↦
      (P_dir 0 * -(1 / 2 : ℝ) + P_dir 1 * (1 / 2 : ℝ)) * (UnitAddTorus.mFourier ![1, 1] z).im +
        (P_dir 0 * (1 / 2 : ℝ) + P_dir 1 * (1 / 2 : ℝ)) * (UnitAddTorus.mFourier ![1, -1] z).im by
    funext z; rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [strainFlowV0, RCLike.inner_apply, conj_trivial, PiLp.toLp_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]; ring,
    integral_add ((hint _).const_mul _) ((hint _).const_mul _), integral_const_mul,
    integral_const_mul, integral_mFourier_im_eq_zero_strain (by decide),
    integral_mFourier_im_eq_zero_strain (by decide)]; simp
end StrainCellularFlow

/-! ### Mean-Free Viscous Strain G-Equation Nonlinear Operator -/
section StrainGNonlinear
/-- Pointwise strain-modified propagation term $S_l \|q\| + \mu \, q_{\nabla \vec V(z)}(q)$. -/
def strainGPointwise
    (DV : UnitAddTorus (Fin 2) → (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)))
    (S_l μ : ℝ) (q : EuclideanSpace ℝ (Fin 2)) (z : UnitAddTorus (Fin 2)) : ℝ :=
  S_l * ‖q‖ + μ * strainQuotient (DV z) q
/-- Defining formula for `Papers.arxiv_2607_23212.strainGPointwise`. -/
theorem strainGPointwise_def
    (DV : UnitAddTorus (Fin 2) → (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)))
    (S_l μ : ℝ) :
    strainGPointwise DV S_l μ = fun q z ↦ S_l * ‖q‖ + μ * strainQuotient (DV z) q := by rfl
/-- Evaluation formula for `Papers.arxiv_2607_23212.strainGPointwise`. -/
@[simp, grind =]
theorem strainGPointwise_apply
    (DV : UnitAddTorus (Fin 2) → (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)))
    (S_l μ : ℝ) (q : EuclideanSpace ℝ (Fin 2)) (z : UnitAddTorus (Fin 2)) :
    strainGPointwise DV S_l μ q z = S_l * ‖q‖ + μ * strainQuotient (DV z) q := by rfl
private lemma memLp_strainGPointwise_comp
    (DV : UnitAddTorus (Fin 2) → (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)))
    (hDV : Continuous DV) (S_l μ : ℝ) {g : UnitAddTorus (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hg_mem : MemLp g 2 (UnitAddTorus.periodicBoxMeasure 2 1)) :
    MemLp (fun z ↦ strainGPointwise DV S_l μ (g z) z) 2 (UnitAddTorus.periodicBoxMeasure 2 1) := by
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hDV.continuousOn
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.basisFun (Fin 2) ℝ 0
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.basisFun (Fin 2) ℝ 1
  have hg (i : Fin 2) :
      AEStronglyMeasurable (fun z ↦ g z i) (UnitAddTorus.periodicBoxMeasure 2 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_aestronglyMeasurable
      hg_mem.aestronglyMeasurable
  have hDVg_eq : (fun z ↦ DV z (g z)) = fun z ↦ g z 0 • DV z e₀ + g z 1 • DV z e₁ := by
    funext z; conv_lhs => rw [show g z = g z 0 • e₀ + g z 1 • e₁ by
      ext i; fin_cases i <;> simp [e₀, e₁, EuclideanSpace.basisFun_apply]]
    rw [map_add, map_smul, map_smul]
  have hDVg : AEStronglyMeasurable (fun z ↦ DV z (g z)) (UnitAddTorus.periodicBoxMeasure 2 1) := by
    rw [hDVg_eq]; exact ((hg 0).smul (hDV.clm_apply continuous_const).aestronglyMeasurable).add
      ((hg 1).smul (hDV.clm_apply continuous_const).aestronglyMeasurable)
  have haesm_sq : AEStronglyMeasurable (fun z ↦ strainQuotient (DV z) (g z))
      (UnitAddTorus.periodicBoxMeasure 2 1) := by
    rw [funext fun z ↦ strainQuotient_eq_div (DV z) (g z)]
    exact ((hg_mem.aestronglyMeasurable.inner hDVg).div₀ hg_mem.aestronglyMeasurable.norm).congr
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hsq_mem : MemLp (fun z ↦ strainQuotient (DV z) (g z))
      2 (UnitAddTorus.periodicBoxMeasure 2 1) :=
    hg_mem.of_le_mul (c := max M 0) haesm_sq (Filter.Eventually.of_forall fun z ↦ by
      rw [Real.norm_eq_abs]; exact (abs_strainQuotient_le (DV z) (g z)).trans
        (mul_le_mul_of_nonneg_right ((hM z (Set.mem_univ z)).trans (le_max_left _ _))
          (norm_nonneg _)))
  exact ((hg_mem.norm.const_mul S_l).add (hsq_mem.const_mul μ)).ae_eq
    (Filter.Eventually.of_forall fun z ↦ by simp only [Pi.add_apply, strainGPointwise_apply])
private lemma memLp_strainGEnergy
    (DV : UnitAddTorus (Fin 2) → (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)))
    (hDV : Continuous DV) (S_l : ℝ) (P_dir : EuclideanSpace ℝ (Fin 2)) (μ : ℝ)
    (u : PeriodicZeroMeanH1) :
    MemLp (fun z ↦ strainGPointwise DV S_l μ (P_dir + UnitAddTorus.periodicGradL2 2 1 u.1 z) z)
      2 (UnitAddTorus.periodicBoxMeasure 2 1) :=
  memLp_strainGPointwise_comp DV hDV S_l μ (((MeasureTheory.memLp_const P_dir).add
    (Lp.memLp (UnitAddTorus.periodicGradL2 2 1 u.1))).ae_eq
      (Filter.Eventually.of_forall fun _ ↦ rfl))
/-- Strain-modified flame energy $\sigma(u; \mu)|\vec P + \nabla u|$ in $L^2(\mathbb{T}^2)$. -/
def strainGEnergyL2
    (DV : UnitAddTorus (Fin 2) → (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)))
    (hDV : Continuous DV) (S_l : ℝ) (P_dir : EuclideanSpace ℝ (Fin 2)) (μ : ℝ)
    (u : PeriodicZeroMeanH1) : Lp ℝ 2 (UnitAddTorus.periodicBoxMeasure 2 1) :=
  (memLp_strainGEnergy DV hDV S_l P_dir μ u).toLp
    (fun z ↦ strainGPointwise DV S_l μ (P_dir + UnitAddTorus.periodicGradL2 2 1 u.1 z) z)
/-- Almost-everywhere evaluation of `Papers.arxiv_2607_23212.strainGEnergyL2`. -/
theorem strainGEnergyL2_apply_ae
    (DV : UnitAddTorus (Fin 2) → (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)))
    (hDV : Continuous DV) (S_l : ℝ) (P_dir : EuclideanSpace ℝ (Fin 2)) (μ : ℝ)
    (u : PeriodicZeroMeanH1) :
    (strainGEnergyL2 DV hDV S_l P_dir μ u : UnitAddTorus (Fin 2) → ℝ) =ᵐ[
      UnitAddTorus.periodicBoxMeasure 2 1] fun z ↦
        strainGPointwise DV S_l μ (P_dir + UnitAddTorus.periodicGradL2 2 1 u.1 z) z :=
  (memLp_strainGEnergy DV hDV S_l P_dir μ u).coeFn_toLp
/-- Nonlinear operator of the mean-free viscous strain G-equation in $L_0^2([0, 1]^2)$. -/
def strainGNonlinear
    (DV : UnitAddTorus (Fin 2) → (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)))
    (hDV : Continuous DV) (V_flow : UnitAddTorus (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (hV : Continuous V_flow)
    (hV_zm : ∀ P, UnitAddTorus.IsPeriodicZeroMean (periodicInnerL2 V_flow hV P))
    (S_l : ℝ) (P_dir : EuclideanSpace ℝ (Fin 2)) (μ : ℝ) (u : PeriodicZeroMeanH1) :
    PeriodicZeroMeanL2 :=
  ⟨UnitAddTorus.periodicFluctProjL2 2 zero_lt_one (strainGEnergyL2 DV hDV S_l P_dir μ u) +
      periodicInnerL2 V_flow hV P_dir,
    (UnitAddTorus.mem_periodicZeroMeanL2Subspace_iff _).2
      ((UnitAddTorus.isPeriodicZeroMean_periodicFluctProjL2 zero_lt_one _).add zero_lt_one
        (hV_zm P_dir))⟩
/-- Defining formula for `Papers.arxiv_2607_23212.strainGNonlinear`. -/
theorem strainGNonlinear_def
    (DV : UnitAddTorus (Fin 2) → (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)))
    (hDV : Continuous DV) (V_flow : UnitAddTorus (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (hV : Continuous V_flow)
    (hV_zm : ∀ P, UnitAddTorus.IsPeriodicZeroMean (periodicInnerL2 V_flow hV P))
    (S_l : ℝ) (P_dir : EuclideanSpace ℝ (Fin 2)) (μ : ℝ) :
    strainGNonlinear DV hDV V_flow hV hV_zm S_l P_dir μ = fun u : PeriodicZeroMeanH1 ↦
      ⟨UnitAddTorus.periodicFluctProjL2 2 zero_lt_one (strainGEnergyL2 DV hDV S_l P_dir μ u) +
          periodicInnerL2 V_flow hV P_dir,
        (UnitAddTorus.mem_periodicZeroMeanL2Subspace_iff _).2
          ((UnitAddTorus.isPeriodicZeroMean_periodicFluctProjL2 zero_lt_one _).add zero_lt_one
            (hV_zm P_dir))⟩ := by rfl
/-- Underlying $L^2(\mathbb{T}^2)$ value of `Papers.arxiv_2607_23212.strainGNonlinear`. -/
@[simp, grind =]
theorem coe_strainGNonlinear
    (DV : UnitAddTorus (Fin 2) → (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)))
    (hDV : Continuous DV) (V_flow : UnitAddTorus (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (hV : Continuous V_flow)
    (hV_zm : ∀ P, UnitAddTorus.IsPeriodicZeroMean (periodicInnerL2 V_flow hV P))
    (S_l : ℝ) (P_dir : EuclideanSpace ℝ (Fin 2)) (μ : ℝ) (u : PeriodicZeroMeanH1) :
    (strainGNonlinear DV hDV V_flow hV hV_zm S_l P_dir μ u :
      Lp ℝ 2 (UnitAddTorus.periodicBoxMeasure 2 1)) =
        UnitAddTorus.periodicFluctProjL2 2 zero_lt_one (strainGEnergyL2 DV hDV S_l P_dir μ u) +
          periodicInnerL2 V_flow hV P_dir := by rfl
/-- Cross-space Lipschitz continuity of `strainGNonlinear` with Lipschitz constant
$L_F(\mu) = 2(S_l + 3\mu M_{DV})$ for $\mu \ge 0$. -/
theorem isCrossSpaceLipschitz_strainGNonlinear {P : Set ℝ} (hP_nonneg : ∀ μ ∈ P, 0 ≤ μ)
    {DV : UnitAddTorus (Fin 2) → (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))}
    (hDV : Continuous DV) {M_DV : ℝ} (hM_nonneg : 0 ≤ M_DV)
    (hDV_bound : ∀ z : UnitAddTorus (Fin 2), ‖DV z‖ ≤ M_DV)
    {V_flow : UnitAddTorus (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hV : Continuous V_flow)
    (hV_zm : ∀ P_d, UnitAddTorus.IsPeriodicZeroMean (periodicInnerL2 V_flow hV P_d))
    {S_l : ℝ} (hS_l : 0 ≤ S_l) (P_dir : EuclideanSpace ℝ (Fin 2)) :
    IsCrossSpaceLipschitz P (strainGNonlinear DV hDV V_flow hV hV_zm S_l P_dir)
      (fun μ ↦ 2 * (S_l + 3 * μ * M_DV)) := by
  rw [isCrossSpaceLipschitz_iff]
  refine ⟨(continuous_const.mul (continuous_const.add
    ((continuous_const.mul continuous_id).mul continuous_const))).continuousOn,
    fun μ hμ ↦ by nlinarith [hP_nonneg μ hμ], fun μ hμ u v ↦ ?_⟩
  have hμ0 : 0 ≤ μ := hP_nonneg μ hμ
  have hC0 : 0 ≤ S_l + 3 * μ * M_DV := by nlinarith
  let eu := strainGEnergyL2 DV hDV S_l P_dir μ u
  let ev := strainGEnergyL2 DV hDV S_l P_dir μ v
  have hsub : (strainGNonlinear DV hDV V_flow hV hV_zm S_l P_dir μ u :
        Lp ℝ 2 (UnitAddTorus.periodicBoxMeasure 2 1)) -
      (strainGNonlinear DV hDV V_flow hV hV_zm S_l P_dir μ v :
        Lp ℝ 2 (UnitAddTorus.periodicBoxMeasure 2 1)) =
      UnitAddTorus.periodicFluctProjL2 2 zero_lt_one (eu - ev) := by
    rw [coe_strainGNonlinear, coe_strainGNonlinear, map_sub]; abel
  have hdiff_le : ‖eu - ev‖ ≤
      (S_l + 3 * μ * M_DV) * ‖UnitAddTorus.periodicGradL2 2 1 (u.1 - v.1)‖ := by
    have hae : ∀ᵐ z ∂UnitAddTorus.periodicBoxMeasure 2 1, ‖(eu - ev) z‖ ≤
        (S_l + 3 * μ * M_DV) * ‖UnitAddTorus.periodicGradL2 2 1 (u.1 - v.1) z‖ := by
      filter_upwards [Lp.coeFn_sub eu ev, strainGEnergyL2_apply_ae DV hDV S_l P_dir μ u,
        strainGEnergyL2_apply_ae DV hDV S_l P_dir μ v,
        Lp.coeFn_sub (UnitAddTorus.periodicGradL2 2 1 u.1)
          (UnitAddTorus.periodicGradL2 2 1 v.1)] with z hsub_e hu hv hsub_g
      rw [hsub_e, Pi.sub_apply, hu, hv, strainGPointwise_apply, strainGPointwise_apply,
        Real.norm_eq_abs, map_sub, hsub_g, Pi.sub_apply]
      let qu := P_dir + UnitAddTorus.periodicGradL2 2 1 u.1 z
      let qv := P_dir + UnitAddTorus.periodicGradL2 2 1 v.1 z
      have hqdiff : qu - qv =
          UnitAddTorus.periodicGradL2 2 1 u.1 z - UnitAddTorus.periodicGradL2 2 1 v.1 z := by
        dsimp only [qu, qv]; abel
      rw [← hqdiff, show S_l * ‖qu‖ + μ * strainQuotient (DV z) qu -
          (S_l * ‖qv‖ + μ * strainQuotient (DV z) qv) =
          S_l * (‖qu‖ - ‖qv‖) + μ * (strainQuotient (DV z) qu - strainQuotient (DV z) qv) by ring]
      have h1 : |S_l * (‖qu‖ - ‖qv‖)| ≤ S_l * ‖qu - qv‖ := by
        rw [abs_mul, abs_of_nonneg hS_l]
        exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le qu qv) hS_l
      have h2 : |μ * (strainQuotient (DV z) qu - strainQuotient (DV z) qv)| ≤
          3 * μ * M_DV * ‖qu - qv‖ := by
        rw [abs_mul, abs_of_nonneg hμ0]
        exact (mul_le_mul_of_nonneg_left (abs_strainQuotient_sub_le (DV z) qu qv) hμ0).trans
          ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hDV_bound z) (by positivity)) (norm_nonneg _))
              hμ0).trans_eq (by ring))
      exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
    have heLp := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (Lp.aestronglyMeasurable _) hae 2
    rw [Lp.norm_def, Lp.norm_def]
    have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (Lp.eLpNorm_ne_top (UnitAddTorus.periodicGradL2 2 1 (u.1 - v.1)))) heLp
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC0] at htr
  rw [← Submodule.norm_coe, Submodule.coe_sub, hsub]
  refine (UnitAddTorus.norm_periodicFluctProjL2_le zero_lt_one _).trans (hdiff_le.trans ?_)
  refine (mul_le_mul_of_nonneg_left ?_ hC0).trans
    (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  rw [← Submodule.norm_coe (u - v), Submodule.coe_sub]
  exact UnitAddTorus.norm_periodicGradL2_le (u.1 - v.1)
/-- Parameter continuity of `strainGNonlinear` governed by
`lipschitzModulus (2 * M_DV * max 1 ‖P_dir‖)` matching
$C_{\mathrm{strain}} = 2 \|\nabla \vec V\|_{L^\infty} \max\{1, |\vec P|\}$. -/
theorem isNonlinearParamCont_strainGNonlinear (P : Set ℝ)
    {DV : UnitAddTorus (Fin 2) → (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))}
    (hDV : Continuous DV) {M_DV : ℝ} (hM_nonneg : 0 ≤ M_DV)
    (hDV_bound : ∀ z : UnitAddTorus (Fin 2), ‖DV z‖ ≤ M_DV)
    {V_flow : UnitAddTorus (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hV : Continuous V_flow)
    (hV_zm : ∀ P_d, UnitAddTorus.IsPeriodicZeroMean (periodicInnerL2 V_flow hV P_d))
    (S_l : ℝ) (P_dir : EuclideanSpace ℝ (Fin 2)) :
    IsNonlinearParamCont P (strainGNonlinear DV hDV V_flow hV hV_zm S_l P_dir)
      (lipschitzModulus (2 * M_DV * max 1 ‖P_dir‖)) := by
  rw [isNonlinearParamCont_iff]
  have hC_strain : 0 ≤ 2 * M_DV * max 1 ‖P_dir‖ :=
    mul_nonneg (by linarith) (le_max_of_le_left zero_le_one)
  refine ⟨isContinuityModulus_lipschitzModulus hC_strain, fun μ _ ν _ u ↦ ?_⟩
  let eμ := strainGEnergyL2 DV hDV S_l P_dir μ u
  let eν := strainGEnergyL2 DV hDV S_l P_dir ν u
  have hsub : (strainGNonlinear DV hDV V_flow hV hV_zm S_l P_dir μ u :
        Lp ℝ 2 (UnitAddTorus.periodicBoxMeasure 2 1)) -
      (strainGNonlinear DV hDV V_flow hV hV_zm S_l P_dir ν u :
        Lp ℝ 2 (UnitAddTorus.periodicBoxMeasure 2 1)) =
      UnitAddTorus.periodicFluctProjL2 2 zero_lt_one (eμ - eν) := by
    rw [coe_strainGNonlinear, coe_strainGNonlinear, map_sub]; abel
  let gLp : Lp (EuclideanSpace ℝ (Fin 2)) 2 (UnitAddTorus.periodicBoxMeasure 2 1) :=
    Lp.const 2 (UnitAddTorus.periodicBoxMeasure 2 1) P_dir + UnitAddTorus.periodicGradL2 2 1 u.1
  have hdiff_le : ‖eμ - eν‖ ≤ (|μ - ν| * M_DV) * ‖gLp‖ := by
    have hae : ∀ᵐ z ∂UnitAddTorus.periodicBoxMeasure 2 1,
        ‖(eμ - eν) z‖ ≤ (|μ - ν| * M_DV) * ‖gLp z‖ := by
      filter_upwards [Lp.coeFn_sub eμ eν, strainGEnergyL2_apply_ae DV hDV S_l P_dir μ u,
        strainGEnergyL2_apply_ae DV hDV S_l P_dir ν u,
        Lp.coeFn_add (Lp.const 2 (UnitAddTorus.periodicBoxMeasure 2 1) P_dir)
          (UnitAddTorus.periodicGradL2 2 1 u.1),
        Lp.coeFn_const 2 (UnitAddTorus.periodicBoxMeasure 2 1) P_dir]
          with z hsub_e hμu hνu hg_add hg_const
      have hg_eq : gLp z = P_dir + UnitAddTorus.periodicGradL2 2 1 u.1 z := by
        dsimp only [gLp]; rw [hg_add, Pi.add_apply, hg_const, Function.const_apply]
      rw [hsub_e, Pi.sub_apply, hμu, hνu, strainGPointwise_apply, strainGPointwise_apply,
        hg_eq, Real.norm_eq_abs,
        show S_l * ‖P_dir + UnitAddTorus.periodicGradL2 2 1 u.1 z‖ +
            μ * strainQuotient (DV z) (P_dir + UnitAddTorus.periodicGradL2 2 1 u.1 z) -
          (S_l * ‖P_dir + UnitAddTorus.periodicGradL2 2 1 u.1 z‖ +
            ν * strainQuotient (DV z) (P_dir + UnitAddTorus.periodicGradL2 2 1 u.1 z)) =
          (μ - ν) * strainQuotient (DV z) (P_dir + UnitAddTorus.periodicGradL2 2 1 u.1 z) by ring,
        abs_mul]
      exact (mul_le_mul_of_nonneg_left (abs_strainQuotient_le (DV z) _) (abs_nonneg _)).trans
        ((mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (hDV_bound z) (norm_nonneg _)) (abs_nonneg _)).trans_eq
            (by ring))
    have heLp := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (Lp.aestronglyMeasurable _) hae 2
    rw [Lp.norm_def, Lp.norm_def]
    have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (Lp.eLpNorm_ne_top gLp)) heLp
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg (abs_nonneg _) hM_nonneg)] at htr
  have hconst_norm : ‖Lp.const 2 (UnitAddTorus.periodicBoxMeasure 2 1) P_dir‖ ≤ ‖P_dir‖ := by
    rw [Lp.norm_def,
      eLpNorm_congr_ae (Lp.coeFn_const 2 (UnitAddTorus.periodicBoxMeasure 2 1) P_dir)]
    change (eLpNorm (fun _ : UnitAddTorus (Fin 2) ↦ P_dir) 2
      (UnitAddTorus.periodicBoxMeasure 2 1)).toReal ≤ ‖P_dir‖
    rw [MeasureTheory.eLpNorm_const' P_dir two_ne_zero ENNReal.ofNat_ne_top,
      UnitAddTorus.periodicBoxMeasure_univ 2 1]; simp
  have hgLp_le : ‖gLp‖ ≤ max 1 ‖P_dir‖ * (‖u‖ + 1) := by
    have hgu : ‖gLp‖ ≤ ‖P_dir‖ + ‖u‖ := (norm_add_le _ _).trans (add_le_add hconst_norm
      ((UnitAddTorus.norm_periodicGradL2_le u.1).trans_eq (Submodule.norm_coe u)))
    linarith [le_max_right 1 ‖P_dir‖, le_max_left 1 ‖P_dir‖,
      le_mul_of_one_le_left (norm_nonneg u) (le_max_left 1 ‖P_dir‖)]
  rw [← Submodule.norm_coe, Submodule.coe_sub, hsub, lipschitzModulus_apply,
    max_eq_left (abs_nonneg (μ - ν))]
  refine (UnitAddTorus.norm_periodicFluctProjL2_le zero_lt_one _).trans (hdiff_le.trans ?_)
  refine (mul_le_mul_of_nonneg_left hgLp_le (mul_nonneg (abs_nonneg _) hM_nonneg)).trans ?_
  have hnonneg : 0 ≤ M_DV * max 1 ‖P_dir‖ * |μ - ν| * (‖u‖ + 1) :=
    mul_nonneg (mul_nonneg (mul_nonneg hM_nonneg (le_max_of_le_left zero_le_one))
      (abs_nonneg _)) (by positivity)
  linarith
end StrainGNonlinear

/-! ### Complete Verification of Bilinear and Nonlinear Assumptions and Benchmark -/
section StrainGVerification
/-- Complete verification of bilinear continuity, coercivity, bilinear parameter continuity,
cross-space Lipschitz continuity, and nonlinear parameter continuity for the mean-free viscous
strain G-equation with cellular velocity $\vec V = A \vec V_0$ and diffusion $D_\mu = \mu S_l$. -/
theorem strainG_assumptions {P : Set ℝ} (hP_pos : ∀ μ ∈ P, 0 < μ) (A : ℝ) {S_l : ℝ} (hS_l : 0 < S_l)
    (P_dir : EuclideanSpace ℝ (Fin 2)) :
    let V_flow : UnitAddTorus (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun z ↦ A • strainFlowV0 z
    let hV : Continuous V_flow := continuous_strainFlowV0.const_smul A
    let hV_zm : ∀ P_d, UnitAddTorus.IsPeriodicZeroMean (periodicInnerL2 V_flow hV P_d) :=
      fun P_d ↦ isPeriodicZeroMean_periodicInnerL2_smul A (isPeriodicZeroMean_strainFlowDot P_d)
    let B : ℝ → UnitAddTorus (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ ↦ V_flow
    let hB : ∀ μ, Continuous (B μ) := fun _ ↦ hV
    let a := periodicAdvDiffBilin B hB (fun μ ↦ μ * S_l)
    let F := strainGNonlinear (strainFlowJacobian A) (continuous_strainFlowJacobian A)
      V_flow hV hV_zm S_l P_dir
    IsBilinearCont P a (fun μ ↦ |A| + μ * S_l) ∧
      IsBilinearCoercive P a (fun μ ↦ μ * S_l / ((2 * Real.pi) ^ (-2 : ℤ) + 1)) ∧
      IsBilinearParamCont P a (lipschitzModulus S_l) ∧
      IsCrossSpaceLipschitz P F (fun μ ↦ 2 * (S_l + 3 * μ * (2 * Real.pi * |A|))) ∧
      IsNonlinearParamCont P F
        (lipschitzModulus (2 * (2 * Real.pi * |A|) * max 1 ‖P_dir‖)) := by
  intro V_flow hV hV_zm B hB a F
  have hD_cont : ContinuousOn (fun μ : ℝ ↦ μ * S_l) P :=
    (continuous_id.mul continuous_const).continuousOn
  have hD_pos : ∀ μ ∈ P, 0 < μ * S_l := fun μ hμ ↦ mul_pos (hP_pos μ hμ) hS_l
  have hB_bound : ∀ μ ∈ P, ∀ z : UnitAddTorus (Fin 2), ‖B μ z‖ ≤ |A| := fun _ _ z ↦ by
    dsimp only [B, V_flow]; rw [norm_smul, Real.norm_eq_abs]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (norm_strainFlowV0_le z) (abs_nonneg A)
  have hM_DV : 0 ≤ 2 * Real.pi * |A| := by positivity
  refine ⟨isBilinearCont_periodicAdvDiffBilin hB continuousOn_const hD_cont hB_bound hD_pos,
    isBilinearCoercive_periodicAdvDiffBilin hB
      (fun _ _ ↦ contDiff_lift_strainFlowV0.const_smul A)
      (fun _ _ x ↦ div_lift_smul_strainFlowV0_eq_zero A x) hD_cont hD_pos,
    isBilinearParamCont_periodicAdvDiffBilin hB (isContinuityModulus_lipschitzModulus hS_l.le)
      (fun μ _ ν _ _ ↦ ?_),
    isCrossSpaceLipschitz_strainGNonlinear (fun μ hμ ↦ (hP_pos μ hμ).le)
      (continuous_strainFlowJacobian A) hM_DV (norm_strainFlowJacobian_le A) hV hV_zm hS_l.le P_dir,
    isNonlinearParamCont_strainGNonlinear P (continuous_strainFlowJacobian A) hM_DV
      (norm_strainFlowJacobian_le A) hV hV_zm S_l P_dir⟩
  simp only [B, sub_self, norm_zero, zero_add, lipschitzModulus_apply,
    max_eq_left (abs_nonneg (μ - ν))]
  rw [← sub_mul, abs_mul, abs_of_pos hS_l, mul_comm]
private lemma torusCoeff_mFourier_im_eq_zero_of_ne {k n : Fin 2 → ℤ} (hnk : n ≠ k) (hnmk : n ≠ -k) :
    UnitAddTorus.torusCosCoeff (fun z : UnitAddTorus (Fin 2) ↦
        (UnitAddTorus.mFourier k z).im) n = 0 ∧
      UnitAddTorus.torusSinCoeff (fun z : UnitAddTorus (Fin 2) ↦
        (UnitAddTorus.mFourier k z).im) n = 0 := by
  let g : UnitAddTorus (Fin 2) → ℂ := fun z ↦ UnitAddTorus.mFourier (-n) z *
    (UnitAddTorus.mFourier k z - UnitAddTorus.mFourier (-k) z)
  have hint_m (m : Fin 2 → ℤ) : Integrable (UnitAddTorus.mFourier m : UnitAddTorus (Fin 2) → ℂ) :=
    (UnitAddTorus.mFourier m).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hg_split : g = fun z ↦
      UnitAddTorus.mFourier (-n + k) z - UnitAddTorus.mFourier (-n + -k) z := by
    funext z; simp only [g, mul_sub, ← UnitAddTorus.mFourier_add]
  have hint_g : ∫ z : UnitAddTorus (Fin 2), g z = 0 := by
    rw [hg_split, integral_sub (hint_m _) (hint_m _),
      integral_mFourier_eq_zero_strain (fun h ↦ hnk (neg_add_eq_zero.1 h)),
      integral_mFourier_eq_zero_strain (fun h ↦ hnmk (neg_add_eq_zero.1 h)), sub_self]
  have hg_integrable : Integrable g := by rw [hg_split]; exact (hint_m _).sub (hint_m _)
  have hg_re (z : UnitAddTorus (Fin 2)) :
      (g z).re = -2 * ((UnitAddTorus.mFourier (-n) z).im * (UnitAddTorus.mFourier k z).im) := by
    simp only [g, UnitAddTorus.mFourier_neg, Complex.mul_re, Complex.sub_re, Complex.sub_im,
      Complex.conj_re, Complex.conj_im]; ring
  have hg_im (z : UnitAddTorus (Fin 2)) :
      (g z).im = 2 * ((UnitAddTorus.mFourier (-n) z).re * (UnitAddTorus.mFourier k z).im) := by
    simp only [g, UnitAddTorus.mFourier_neg, Complex.mul_im, Complex.sub_re, Complex.sub_im,
      Complex.conj_re, Complex.conj_im]; ring
  have hre0 : ∫ z : UnitAddTorus (Fin 2), (g z).re = 0 := by
    simpa [Complex.reCLM_apply, hint_g] using Complex.reCLM.integral_comp_comm hg_integrable
  have him0 : ∫ z : UnitAddTorus (Fin 2), (g z).im = 0 := by
    simpa [Complex.imCLM_apply, hint_g] using Complex.imCLM.integral_comp_comm hg_integrable
  simp_rw [hg_re, integral_const_mul] at hre0; simp_rw [hg_im, integral_const_mul] at him0
  rw [UnitAddTorus.torusCosCoeff_def, UnitAddTorus.torusSinCoeff_def]
  simp only [smul_eq_mul]; exact ⟨by linarith, by linarith⟩
private def periodicSinModeH1 (k : Fin 2 → ℤ) (hk : k ≠ 0) : PeriodicZeroMeanH1 :=
  let fk : UnitAddTorus (Fin 2) → ℝ := fun z ↦ (UnitAddTorus.mFourier k z).im
  let hmemLp : MemLp fk 2 (UnitAddTorus.periodicBoxMeasure 2 1) :=
    (Complex.continuous_im.comp (UnitAddTorus.mFourier k).continuous).memLp_of_hasCompactSupport
      (μ := UnitAddTorus.periodicBoxMeasure 2 1) (.of_compactSpace _)
  let uk : Lp ℝ 2 (UnitAddTorus.periodicBoxMeasure 2 1) := hmemLp.toLp fk
  have hae_vol : (uk : UnitAddTorus (Fin 2) → ℝ) =ᵐ[volume] fk :=
    (UnitAddTorus.ae_periodicBoxMeasure_iff zero_lt_one).1 hmemLp.coeFn_toLp
  have hsob : UnitAddTorus.MemPeriodicSobolev 1 1 uk := by
    rw [UnitAddTorus.memPeriodicSobolev_iff]
    refine summable_of_ne_finset_zero (s := {k, -k}) fun n hn ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    obtain ⟨hc, hs⟩ := torusCoeff_mFourier_im_eq_zero_of_ne hn.1 hn.2
    rw [UnitAddTorus.torusCosCoeff_congr_ae hae_vol, UnitAddTorus.torusSinCoeff_congr_ae hae_vol,
      hc, hs]; simp
  have hzm : UnitAddTorus.PeriodicSobolev.mk uk hsob ∈
      @UnitAddTorus.periodicZeroMeanSubspace 2 1 ⟨zero_lt_one⟩ 1 := by
    rw [UnitAddTorus.mem_periodicZeroMeanSubspace_iff, UnitAddTorus.isPeriodicZeroMean_iff,
      UnitAddTorus.PeriodicSobolev.toL2_apply, UnitAddTorus.torusCosCoeff_congr_ae hae_vol]
    exact (torusCoeff_mFourier_im_eq_zero_of_ne hk.symm (fun h ↦ hk (neg_eq_zero.mp h.symm))).1
  ⟨⟨uk, hsob⟩, hzm⟩
private lemma periodicSinModeH1_ae (k : Fin 2 → ℤ) (hk : k ≠ 0) :
    UnitAddTorus.PeriodicSobolev.toL2 (periodicSinModeH1 k hk).1 =ᵐ[
      UnitAddTorus.periodicBoxMeasure 2 1] fun z ↦ (UnitAddTorus.mFourier k z).im := by
  rw [UnitAddTorus.PeriodicSobolev.toL2_apply]
  exact ((Complex.continuous_im.comp
    (UnitAddTorus.mFourier k).continuous).memLp_of_hasCompactSupport
      (μ := UnitAddTorus.periodicBoxMeasure 2 1) (.of_compactSpace _)).coeFn_toLp
/-- Continuous periodic function on `UnitAddTorus (Fin 2)` representing the mean-free initial
profile $f_0(x, y) = 0.1 \sin(2\pi x)\cos(2\pi y) + 0.05 \cos(4\pi x)\sin(4\pi y)$. -/
def strainGInitialFn (z : UnitAddTorus (Fin 2)) : ℝ :=
  (0.05 : ℝ) * ((UnitAddTorus.mFourier ![1, 1] z).im + (UnitAddTorus.mFourier ![1, -1] z).im) +
    (0.025 : ℝ) * ((UnitAddTorus.mFourier ![2, 2] z).im - (UnitAddTorus.mFourier ![2, -2] z).im)
/-- Defining formula for `Papers.arxiv_2607_23212.strainGInitialFn`. -/
theorem strainGInitialFn_def : strainGInitialFn = fun z : UnitAddTorus (Fin 2) ↦
    (0.05 : ℝ) * ((UnitAddTorus.mFourier ![1, 1] z).im + (UnitAddTorus.mFourier ![1, -1] z).im) +
      (0.025 : ℝ) * ((UnitAddTorus.mFourier ![2, 2] z).im -
        (UnitAddTorus.mFourier ![2, -2] z).im) := by rfl
/-- Evaluation formula for `Papers.arxiv_2607_23212.strainGInitialFn`. -/
@[simp, grind =]
theorem strainGInitialFn_apply (z : UnitAddTorus (Fin 2)) : strainGInitialFn z =
    (0.05 : ℝ) * ((UnitAddTorus.mFourier ![1, 1] z).im + (UnitAddTorus.mFourier ![1, -1] z).im) +
      (0.025 : ℝ) * ((UnitAddTorus.mFourier ![2, 2] z).im -
        (UnitAddTorus.mFourier ![2, -2] z).im) := by rfl
/-- Continuity of `Papers.arxiv_2607_23212.strainGInitialFn`. -/
theorem continuous_strainGInitialFn : Continuous strainGInitialFn := by
  rw [strainGInitialFn_def]; fun_prop
/-- Lifting `strainGInitialFn` to `EuclideanSpace ℝ (Fin 2)` recovers
$0.1 \sin(2\pi x)\cos(2\pi y) + 0.05 \cos(4\pi x)\sin(4\pi y)$. -/
theorem strainGInitialFn_lift_eq (x : EuclideanSpace ℝ (Fin 2)) :
    strainGInitialFn (fun i ↦ ((x i : ℝ) : UnitAddCircle)) =
      0.1 * Real.sin (2 * Real.pi * x 0) * Real.cos (2 * Real.pi * x 1) +
        0.05 * Real.cos (4 * Real.pi * x 0) * Real.sin (4 * Real.pi * x 1) := by
  have hm (a b : ℤ) : (UnitAddTorus.mFourier ![a, b] (fun j ↦ ((x j : ℝ) : UnitAddCircle))).im =
      Real.sin (2 * Real.pi * ((a : ℝ) * x 0 + (b : ℝ) * x 1)) := by
    rw [mFourier_lift_im_two]; simp
  rw [strainGInitialFn_apply, hm, hm, hm, hm]; push_cast
  rw [show 2 * Real.pi * (1 * x 0 + 1 * x 1) = 2 * Real.pi * x 0 + 2 * Real.pi * x 1 by ring,
    show 2 * Real.pi * (1 * x 0 + -1 * x 1) = 2 * Real.pi * x 0 - 2 * Real.pi * x 1 by ring,
    show 2 * Real.pi * (2 * x 0 + 2 * x 1) = 4 * Real.pi * x 0 + 4 * Real.pi * x 1 by ring,
    show 2 * Real.pi * (2 * x 0 + -2 * x 1) = 4 * Real.pi * x 0 - 4 * Real.pi * x 1 by ring,
    Real.sin_add, Real.sin_sub, Real.sin_add, Real.sin_sub]; ring
/-- Canonical element of `PeriodicZeroMeanH1` representing the mean-free initial condition
$\hat{u}(\mathbf{x}, 0) = 0.1 \sin(2\pi x)\cos(2\pi y) + 0.05 \cos(4\pi x)\sin(4\pi y)$. -/
def strainGInitialDatum : PeriodicZeroMeanH1 :=
  ((0.05 : ℝ) • periodicSinModeH1 ![1, 1] (by decide) +
      (0.05 : ℝ) • periodicSinModeH1 ![1, -1] (by decide)) +
    ((0.025 : ℝ) • periodicSinModeH1 ![2, 2] (by decide) +
      (-0.025 : ℝ) • periodicSinModeH1 ![2, -2] (by decide))
/-- Almost-everywhere agreement of `strainGInitialDatum` with `strainGInitialFn`. -/
theorem coe_strainGInitialDatum_ae :
    ((periodicZeroMeanEmbedding strainGInitialDatum : PeriodicZeroMeanL2) :
      Lp ℝ 2 (UnitAddTorus.periodicBoxMeasure 2 1)) =ᵐ[
        UnitAddTorus.periodicBoxMeasure 2 1] strainGInitialFn := by
  rw [coe_periodicZeroMeanEmbedding]
  have hadd {f g : Lp ℝ 2 (UnitAddTorus.periodicBoxMeasure 2 1)} {f' g' : UnitAddTorus (Fin 2) → ℝ}
      (hf : f =ᵐ[UnitAddTorus.periodicBoxMeasure 2 1] f')
      (hg : g =ᵐ[UnitAddTorus.periodicBoxMeasure 2 1] g') :
      (f + g : Lp ℝ 2 _) =ᵐ[UnitAddTorus.periodicBoxMeasure 2 1] fun z ↦ f' z + g' z := by
    filter_upwards [Lp.coeFn_add f g, hf, hg] with z h1 h2 h3; rw [h1, Pi.add_apply, h2, h3]
  have hsm (c : ℝ) {f : Lp ℝ 2 (UnitAddTorus.periodicBoxMeasure 2 1)}
      {f' : UnitAddTorus (Fin 2) → ℝ} (hf : f =ᵐ[UnitAddTorus.periodicBoxMeasure 2 1] f') :
      (c • f : Lp ℝ 2 _) =ᵐ[UnitAddTorus.periodicBoxMeasure 2 1] fun z ↦ c * f' z := by
    filter_upwards [Lp.coeFn_smul c f, hf] with z h1 h2; rw [h1, Pi.smul_apply, smul_eq_mul, h2]
  dsimp only [strainGInitialDatum]
  simp only [Submodule.coe_add, SetLike.val_smul, map_add, map_smul]
  filter_upwards [hadd (hadd (hsm 0.05 (periodicSinModeH1_ae ![1, 1] (by decide)))
      (hsm 0.05 (periodicSinModeH1_ae ![1, -1] (by decide))))
    (hadd (hsm 0.025 (periodicSinModeH1_ae ![2, 2] (by decide)))
      (hsm (-0.025) (periodicSinModeH1_ae ![2, -2] (by decide))))] with z hz
  rw [hz, strainGInitialFn_apply]; ring
/-- Non-degeneracy of the benchmark mean-free initial datum `strainGInitialDatum`. -/
theorem strainGInitialDatum_ne_zero : strainGInitialDatum ≠ 0 := by
  intro h0
  have hbox : strainGInitialFn =ᵐ[UnitAddTorus.periodicBoxMeasure 2 1]
      (fun _ : UnitAddTorus (Fin 2) ↦ (0 : ℝ)) := by
    refine coe_strainGInitialDatum_ae.symm.trans ?_
    rw [h0, map_zero, Submodule.coe_zero]
    exact Lp.coeFn_zero ℝ 2 (UnitAddTorus.periodicBoxMeasure 2 1)
  have heq : strainGInitialFn = fun _ ↦ 0 := MeasureTheory.Measure.eq_of_ae_eq
    ((UnitAddTorus.ae_periodicBoxMeasure_iff zero_lt_one).1 hbox)
    continuous_strainGInitialFn continuous_const
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 4, 0]
  have hx₀ := congrFun heq (fun i ↦ ((x₀ i : ℝ) : UnitAddCircle))
  rw [strainGInitialFn_lift_eq] at hx₀
  have hsin : Real.sin (2 * Real.pi * x₀ 0) = 1 := by
    rw [show 2 * Real.pi * x₀ 0 = Real.pi / 2 by simp [x₀]; ring, Real.sin_pi_div_two]
  have hcos : Real.cos (2 * Real.pi * x₀ 1) = 1 := by simp [x₀]
  have hsin4 : Real.sin (4 * Real.pi * x₀ 1) = 0 := by simp [x₀]
  rw [hsin, hcos, hsin4] at hx₀; norm_num at hx₀
/-- Benchmark instantiation for the mean-free viscous strain G-equation with $A = 1$, $S_l = 1$,
$\vec P = (1, 0)$, $\mu_0 = 0.05$, $\mu_1 = 0.058$, $\mathcal{P} = [0.04, 0.06]$, and
nontrivial mean-free initial profile `strainGInitialDatum`. -/
theorem strainG_benchmark :
    let P : Set ℝ := Icc (0.04 : ℝ) 0.06
    let P_dir : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let V_flow : UnitAddTorus (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun z ↦ (1 : ℝ) • strainFlowV0 z
    let hV : Continuous V_flow := continuous_strainFlowV0.const_smul (1 : ℝ)
    let hV_zm : ∀ P_d, UnitAddTorus.IsPeriodicZeroMean (periodicInnerL2 V_flow hV P_d) :=
      fun P_d ↦
        isPeriodicZeroMean_periodicInnerL2_smul (1 : ℝ) (isPeriodicZeroMean_strainFlowDot P_d)
    let B : ℝ → UnitAddTorus (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ ↦ V_flow
    let hB : ∀ μ, Continuous (B μ) := fun _ ↦ hV
    let a := periodicAdvDiffBilin B hB (fun μ ↦ μ * 1)
    let F := strainGNonlinear (strainFlowJacobian 1) (continuous_strainFlowJacobian 1)
      V_flow hV hV_zm 1 P_dir
    IsCompact P ∧ P.Nonempty ∧ (0.05 : ℝ) ∈ P ∧ (0.058 : ℝ) ∈ P ∧
      strainGInitialDatum ≠ 0 ∧
      (((periodicZeroMeanEmbedding strainGInitialDatum : PeriodicZeroMeanL2) :
        Lp ℝ 2 (UnitAddTorus.periodicBoxMeasure 2 1)) =ᵐ[
          UnitAddTorus.periodicBoxMeasure 2 1] strainGInitialFn) ∧
      IsBilinearCont P a (fun μ ↦ |(1 : ℝ)| + μ * 1) ∧
      IsBilinearCoercive P a (fun μ ↦ μ * 1 / ((2 * Real.pi) ^ (-2 : ℤ) + 1)) ∧
      IsBilinearParamCont P a (lipschitzModulus 1) ∧
      IsCrossSpaceLipschitz P F (fun μ ↦ 2 * (1 + 3 * μ * (2 * Real.pi * |(1 : ℝ)|))) ∧
      IsNonlinearParamCont P F
        (lipschitzModulus (2 * (2 * Real.pi * |(1 : ℝ)|) * max 1 ‖P_dir‖)) :=
  ⟨isCompact_Icc, ⟨0.05, by norm_num⟩, by norm_num, by norm_num,
    strainGInitialDatum_ne_zero, coe_strainGInitialDatum_ae,
    strainG_assumptions (fun μ hμ ↦ by linarith [hμ.1]) 1 zero_lt_one (WithLp.toLp 2 ![1, 0])⟩
end StrainGVerification
end Papers.arxiv_2607_23212
end
