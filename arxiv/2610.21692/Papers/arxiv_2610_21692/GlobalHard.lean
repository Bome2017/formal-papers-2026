module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanpeng Liang and Luo Luo,
   "On the Complexity of Finding Stationary Points in Stochastic (L_0, L_1)-Smooth Nonconvex
   Optimization", arXiv:2610.21692 (v1), https://arxiv.org/abs/2610.21692.
   Original paper copyright (c) 2026 Yanpeng Liang, Luo Luo (retained under license), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), legal code:
   https://creativecommons.org/licenses/by/4.0/legalcode (Sec. 5 disclaimer of warranties;
   provided without warranties). Modifications: mathematical statements and proofs translated
   and formalized in Lean 4; no endorsement by the original authors or licensor is implied.
   See README.md. -/

public import PaperLib.MeasureTheory.Geometric.StiefelConcentration
public import Papers.arxiv_2610_21692.HardChain
public import Papers.arxiv_2610_21692.ProblemSetting

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Radially Compressed Regularized Hard Instance, Relaxed-Smoothness Scaling, and Curvature Sharpness

Formalization of the radially compressed and quadratically regularized hard instance
$H_{U,\mu} : \mathbb{R}^d \to \mathbb{R}$ and its $(L_0, L_1)$-smooth and $(L_0, 0)$-smooth
scalings from Section 3 (`\label{sec:L0-L1-smooth}`) and Appendices A.4–A.6 of Yanpeng Liang and
Luo Luo, *On the Complexity of Finding Stationary Points in Stochastic $(L_0, L_1)$-Smooth
Nonconvex Optimization* (`arXiv:2610.21692v1`), proved under standard Lean axioms:

1. **Soft radial compression**: image-ball, first-derivative, and second-derivative norm bounds for
   $\rho_R$ on `EuclideanSpace ℝ (Fin d)` and symmetry of `radialCompressionFDeriv R x`.
2. **Compressed regularized hard objective `globalHard` ($H_{U,\mu}$)**: $C^2$ regularity,
   explicit gradient formula, uniform Hessian bound $\|\nabla^2 H_{U,\mu}(x)\| \le 59$, optimality
   gap $\le 2T$, unfinished-coordinate gradient lower bound $\|\nabla H_{U,\mu}(x)\| \ge 1 / 4$,
   and self-bounding Hessian bound
   $\|\nabla^2 H_{U,\mu}(x)\| \le 240(\|\nabla H_{U,\mu}(x)\| + \mu \log(1 / \mu))$.
3. **Relaxed-smoothness repair and critical-point counterexample**: local
   $(480 \mu \log(1 / \mu), 480)$-smoothness of $H_{U,\mu}$, general Hessian necessary condition
   $\|\nabla^2 f(x)\| \le L_0 + L_1 \|\nabla f(x)\|$, and critical-point counterexample at
   $d = T = 1$, $U = I_1 \in \mathrm{St}(1, 1)$, $\mu = e^{-6} \in (0, 10^{-2}]$ refuting local
   $(\mu \log(1 / \mu), L_1)$-smoothness for every $L_1 \in \mathbb{R}$.
4. **Scaled hard objectives `scaledHard`, `hardScaledObj`, and `smoothScaledObj`**: parametric
   rescaling $f_U(x) = a H_{U,\mu}(x / b)$ and parameter calibrations achieving
   $f_U \in \mathcal{F}(L_0, L_1, \Delta)$ and $f_U \in \mathcal{F}(L_0, 0, \Delta)$.

## Main declarations

- **Compression**: `radialCompression_properties`, `inner_radialCompressionFDeriv_left`.
- **Objective $H_{U,\mu}$**: `globalHardRadius`, `globalHard`, `contDiff_globalHard`,
  `differentiable_globalHard`, `contDiff_one_gradient_globalHard`, `gradient_globalHard_eq`,
  `continuous_uncurry_gradient_globalHard`, `norm_fderiv_gradient_globalHard_lt_fifty_nine`,
  `norm_fderiv_gradient_globalHard_le_fifty_nine`, `isLocalL0L1Smooth_fifty_nine_zero_globalHard`,
  `globalHard_zero`, `bddBelow_range_globalHard`, `globalHard_zero_sub_le`,
  `globalHard_zero_sub_sInf_le`, `one_quarter_le_norm_gradient_globalHard`,
  `norm_fderiv_gradient_globalHard_le`, `globalHard_properties`.
- **Smoothness repair & counterexample**: `isLocalL0L1Smooth_globalHard`,
  `norm_fderiv_gradient_le_of_isLocalL0L1Smooth`,
  `not_isLocalL0L1Smooth_mu_log_globalHard_exp_neg_six`,
  `exists_globalHard_not_isLocalL0L1Smooth_mu_log`,
  `not_isLocalL0L1Smooth_three_hundred_globalHard`.
- **Scaled objectives $f_U$**: `scaledHard`, `gradient_scaledHard_eq`,
  `fderiv_gradient_scaledHard_eq`, `continuous_uncurry_gradient_scaledHard`,
  `scaledHard_zero_sub_sInf_le`, `norm_gradient_scaledHard_ge`,
  `four_mul_le_norm_gradient_scaledHard`, `hardDelta0`, `hardMu`, `hardScaleA`, `hardScaleB`,
  `hardScaledObj`, `hardMu_mul_log_inv_le`, `isLocalL0L1Smooth_hardScaledObj`,
  `hardScaledObj_zero_sub_sInf_le`, `four_mul_le_norm_gradient_hardScaledObj`,
  `hardScaledObj_properties`, `hardScaledObj_mem_funcClass`, `smoothScaleA`, `smoothScaleB`,
  `smoothScaledObj`, `isLocalL0L1Smooth_smoothScaledObj`, `smoothScaledObj_zero_sub_sInf_le`,
  `four_mul_le_norm_gradient_smoothScaledObj`, `smoothScaledObj_mem_funcClass`.

## Source correspondence

- `\eqref{eq:radial-compression}`, `\eqref{eq:radial-compression1}`,
  `\label{lem:radial-compression-properties}`: `radialCompression_properties`,
  `inner_radialCompressionFDeriv_left`.
- `\eqref{eq:global-hard-function}`, `\eqref{eq:global-gradient-formula}`,
  `\eqref{eq:global-uniform-hessian}`: `globalHardRadius`, `globalHard`, `gradient_globalHard_eq`,
  `norm_fderiv_gradient_globalHard_le_fifty_nine`, `isLocalL0L1Smooth_fifty_nine_zero_globalHard`.
- `\label{lem:global-hard-properties}`, `\eqref{eq:global-hard-gap}`,
  `\eqref{eq:global-hard-gradient}`, `\eqref{eq:global-hard-curvature}`:
  `globalHard_zero_sub_sInf_le`, `one_quarter_le_norm_gradient_globalHard`,
  `norm_fderiv_gradient_globalHard_le`, `globalHard_properties`.
- Unlabelled remark (`main.tex:369-372`): `isLocalL0L1Smooth_globalHard`,
  `norm_fderiv_gradient_le_of_isLocalL0L1Smooth`,
  `exists_globalHard_not_isLocalL0L1Smooth_mu_log`,
  `not_isLocalL0L1Smooth_three_hundred_globalHard`.
- `\eqref{eq:scaled-hard-function}`, `\eqref{eq:hard-scaling-parameters}`,
  `\eqref{eq:scaled-mu-bound}`, `\label{lem:hard-scaling}`: `scaledHard`, `hardDelta0`, `hardMu`,
  `hardScaleA`, `hardScaleB`, `hardScaledObj`, `hardMu_mul_log_inv_le`, `hardScaledObj_properties`,
  `hardScaledObj_mem_funcClass`.
-/

public section

namespace Papers.arxiv_2610_21692

open Filter Optimization Set
open scoped Gradient Matrix RealInnerProductSpace Topology

/-! ### 1. Soft radial compression properties and Stiefel linear operators -/

/-- Image-norm, first-derivative, and second-derivative operator-norm bounds for soft radial
compression `radialCompression R` on `EuclideanSpace ℝ (Fin d)` when `0 < R`. -/
theorem radialCompression_properties {d : ℕ} {R : ℝ} (hR : 0 < R)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖radialCompression R x‖ ≤ R ∧ ‖fderiv ℝ (radialCompression R) x‖ ≤ 1 ∧
      ‖fderiv ℝ (fderiv ℝ (radialCompression R)) x‖ ≤ 3 / R :=
  ⟨norm_radialCompression_le hR x, norm_fderiv_radialCompression_le_one hR x,
   norm_fderiv_fderiv_radialCompression_le hR x⟩

/-- Symmetry (self-adjointness) of `radialCompressionFDeriv R x` with respect to the Euclidean
inner product. -/
theorem inner_radialCompressionFDeriv_left {d : ℕ} (R : ℝ) (x h k : EuclideanSpace ℝ (Fin d)) :
    ⟪radialCompressionFDeriv R x h, k⟫ = ⟪h, radialCompressionFDeriv R x k⟫ := by
  rw [radialCompressionFDeriv_apply, radialCompressionFDeriv_apply, inner_sub_left, inner_sub_right,
    inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right, real_inner_comm h x]
  simp only [RCLike.conj_to_real]; ring

private noncomputable def stiefelTransposeCLM {d T : ℕ} (U : Matrix.Stiefel d T) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin T) :=
  LinearMap.mkContinuous ⟨⟨Matrix.stiefelTransposeVec U, Matrix.stiefelTransposeVec_add U⟩,
    Matrix.stiefelTransposeVec_smul U⟩ 1
    (fun x ↦ by simpa using Matrix.norm_stiefelTransposeVec_le U x)

private noncomputable def stiefelVecCLM {d T : ℕ} (U : Matrix.Stiefel d T) :
    EuclideanSpace ℝ (Fin T) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearMap.mkContinuous ⟨⟨Matrix.stiefelVec U, Matrix.stiefelVec_add U⟩,
    Matrix.stiefelVec_smul U⟩ 1 (fun y ↦ by simp [Matrix.norm_stiefelVec])

private lemma inner_stiefelCol_stiefelVec {d T : ℕ} (U : Matrix.Stiefel d T) (j : Fin T)
    (v : EuclideanSpace ℝ (Fin T)) :
    ⟪Matrix.stiefelCol U j, Matrix.stiefelVec U v⟫ = v j := by
  rw [← Matrix.stiefelTransposeVec_apply, Matrix.stiefelTransposeVec_stiefelVec]

private noncomputable def radialAlpha {d : ℕ} (R : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (Real.sqrt (1 + ‖x‖ ^ 2 / R ^ 2))⁻¹

/-! ### 2. Compressed regularized hard objective `globalHard` ($H_{U,\mu}$) -/

/-- Compression radius $R = 1000 \sqrt{T} / \mu$ for the global hard objective $H_{U,\mu}$. -/
noncomputable def globalHardRadius (T : ℕ) (μ : ℝ) : ℝ := 1000 * Real.sqrt (T : ℝ) / μ

/-- Definitional unfolding of `globalHardRadius`. -/
theorem globalHardRadius_def (T : ℕ) (μ : ℝ) :
    globalHardRadius T μ = 1000 * Real.sqrt (T : ℝ) / μ := by rfl

/-- Strict positivity of `globalHardRadius T μ` when `1 ≤ T` and `0 < μ`. -/
theorem globalHardRadius_pos {T : ℕ} {μ : ℝ} (hT : 1 ≤ T) (hμ : 0 < μ) :
    0 < globalHardRadius T μ := by
  rw [globalHardRadius_def]; have : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT; positivity

/-- Radially compressed and quadratically regularized hard objective
$H_{U,\mu}(x) = \bar f_T(U^\top \rho_R(x)) + (\mu / 2) \|x\|^2$ on `EuclideanSpace ℝ (Fin d)`
with $R = 1000 \sqrt{T} / \mu$. -/
noncomputable def globalHard {d T : ℕ} (U : Matrix.Stiefel d T) (μ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  hardChain T (Matrix.stiefelTransposeVec U (radialCompression (globalHardRadius T μ) x)) +
    μ / 2 * ‖x‖ ^ 2

/-- Unapplied definitional unfolding of `globalHard`. -/
theorem globalHard_def {d T : ℕ} (U : Matrix.Stiefel d T) (μ : ℝ) :
    globalHard U μ = fun x ↦
      hardChain T (Matrix.stiefelTransposeVec U (radialCompression (globalHardRadius T μ) x)) +
        μ / 2 * ‖x‖ ^ 2 := by rfl

/-- Pointwise evaluation of `globalHard`. -/
@[simp, grind =]
theorem globalHard_apply {d T : ℕ} (U : Matrix.Stiefel d T) (μ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    globalHard U μ x =
      hardChain T (Matrix.stiefelTransposeVec U (radialCompression (globalHardRadius T μ) x)) +
        μ / 2 * ‖x‖ ^ 2 := by rfl

/-- Twice continuous differentiability ($C^2$) of `globalHard U μ` for `1 ≤ T` and `0 < μ`. -/
theorem contDiff_globalHard {d T : ℕ} (U : Matrix.Stiefel d T) {μ : ℝ}
    (hT : 1 ≤ T) (hμ : 0 < μ) : ContDiff ℝ 2 (globalHard U μ) := by
  rw [globalHard_def]
  exact ((contDiff_hardChain T).comp ((stiefelTransposeCLM U).contDiff.comp
    (contDiff_radialCompression (globalHardRadius_pos hT hμ)))).add
    (contDiff_const.mul (contDiff_norm_sq ℝ))

/-- Everywhere differentiability of `globalHard U μ` for `1 ≤ T` and `0 < μ`. -/
theorem differentiable_globalHard {d T : ℕ} (U : Matrix.Stiefel d T) {μ : ℝ}
    (hT : 1 ≤ T) (hμ : 0 < μ) : Differentiable ℝ (globalHard U μ) :=
  ((contDiff_globalHard U hT hμ).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiable
    one_ne_zero

/-- Continuous differentiability ($C^1$) of `gradient (globalHard U μ)` for `1 ≤ T` and `0 < μ`. -/
theorem contDiff_one_gradient_globalHard {d T : ℕ} (U : Matrix.Stiefel d T) {μ : ℝ}
    (hT : 1 ≤ T) (hμ : 0 < μ) : ContDiff ℝ 1 (gradient (globalHard U μ)) :=
  (contDiff_globalHard U hT hμ).gradient_right (by norm_num)

/-- Explicit gradient formula $\nabla H_{U,\mu}(x) = D\rho_R(x)\,U\,\nabla\bar f_T(y) + \mu x$
with $y = U^\top \rho_R(x)$ and $R = 1000 \sqrt{T} / \mu$. -/
theorem gradient_globalHard_eq {d T : ℕ} (U : Matrix.Stiefel d T) {μ : ℝ}
    (hT : 1 ≤ T) (hμ : 0 < μ) (x : EuclideanSpace ℝ (Fin d)) :
    gradient (globalHard U μ) x =
      radialCompressionFDeriv (globalHardRadius T μ) x
        (Matrix.stiefelVec U (gradient (hardChain T)
          (Matrix.stiefelTransposeVec U (radialCompression (globalHardRadius T μ) x)))) +
      μ • x := by
  set R := globalHardRadius T μ
  set y := Matrix.stiefelTransposeVec U (radialCompression R x)
  set g := radialCompressionFDeriv R x (Matrix.stiefelVec U (gradient (hardChain T) y)) + μ • x
  suffices HasGradientAt (globalHard U μ) g x from this.gradient
  rw [hasGradientAt_iff_hasFDerivAt, globalHard_def]
  have hy_fd := (stiefelTransposeCLM U).hasFDerivAt.comp x
    (hasFDerivAt_radialCompression (globalHardRadius_pos hT hμ) x)
  refine (((differentiable_hardChain T y).hasGradientAt.hasFDerivAt.comp x hy_fd).add
    ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (μ / 2))).congr_fderiv ?_
  ext h
  simp only [add_apply, ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply,
    smul_apply, innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul]
  change ⟪gradient (hardChain T) y, Matrix.stiefelTransposeVec U (radialCompressionFDeriv R x h)⟫ +
      μ / 2 * (2 * ⟪x, h⟫) = ⟪g, h⟫
  rw [← Matrix.inner_stiefelVec_left, ← inner_radialCompressionFDeriv_left]
  dsimp only [g]; rw [inner_add_left, inner_smul_left]; simp only [RCLike.conj_to_real]; ring

/-- Joint continuity of `(U, x) ↦ gradient (globalHard U μ) x` on
`Matrix.Stiefel d T × EuclideanSpace ℝ (Fin d)` for `1 ≤ T` and `0 < μ`. -/
theorem continuous_uncurry_gradient_globalHard {d T : ℕ} {μ : ℝ} (hT : 1 ≤ T) (hμ : 0 < μ) :
    Continuous (fun p : Matrix.Stiefel d T × EuclideanSpace ℝ (Fin d) ↦
      gradient (globalHard p.1 μ) p.2) := by
  rw [funext fun p : Matrix.Stiefel d T × EuclideanSpace ℝ (Fin d) ↦
    gradient_globalHard_eq p.1 hT hμ p.2]
  set R := globalHardRadius T μ
  have hρ : Continuous (fun p : Matrix.Stiefel d T × EuclideanSpace ℝ (Fin d) ↦
      radialCompression R p.2) :=
    (contDiff_radialCompression (globalHardRadius_pos hT hμ)).continuous.comp continuous_snd
  have hUt : Continuous (fun p : Matrix.Stiefel d T × EuclideanSpace ℝ (Fin d) ↦
      Matrix.stiefelTransposeVec p.1 (radialCompression R p.2)) := by
    rw [funext fun p : Matrix.Stiefel d T × EuclideanSpace ℝ (Fin d) ↦
      Matrix.stiefelTransposeVec_def p.1 (radialCompression R p.2)]
    exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦
      ((Matrix.continuous_stiefelCol j).comp continuous_fst).inner hρ)
  have hgT : Continuous (fun p : Matrix.Stiefel d T × EuclideanSpace ℝ (Fin d) ↦
      gradient (hardChain T) (Matrix.stiefelTransposeVec p.1 (radialCompression R p.2))) :=
    (contDiff_one_gradient_hardChain T).continuous.comp hUt
  have hw : Continuous (fun p : Matrix.Stiefel d T × EuclideanSpace ℝ (Fin d) ↦
      Matrix.stiefelVec p.1 (gradient (hardChain T)
        (Matrix.stiefelTransposeVec p.1 (radialCompression R p.2)))) := by
    rw [funext fun p : Matrix.Stiefel d T × EuclideanSpace ℝ (Fin d) ↦
      Matrix.stiefelVec_def p.1 _]
    have hsum : ∀ s : Finset (Fin T),
        Continuous (fun p : Matrix.Stiefel d T × EuclideanSpace ℝ (Fin d) ↦
          ∑ j ∈ s, (gradient (hardChain T)
            (Matrix.stiefelTransposeVec p.1 (radialCompression R p.2)) j) •
            Matrix.stiefelCol p.1 j) := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert j s hj ih =>
        simp_rw [Finset.sum_insert hj]
        exact (((PiLp.continuous_apply 2 _ j).comp hgT).smul
          ((Matrix.continuous_stiefelCol j).comp continuous_fst)).add ih
    exact hsum Finset.univ
  have hα : Continuous (fun p : Matrix.Stiefel d T × EuclideanSpace ℝ (Fin d) ↦
      (Real.sqrt (1 + ‖p.2‖ ^ 2 / R ^ 2))⁻¹) :=
    Continuous.inv₀ (Real.continuous_sqrt.comp
      (continuous_const.add ((continuous_snd.norm.pow 2).div_const (R ^ 2))))
      (fun _ ↦ (Real.sqrt_pos.mpr (by positivity)).ne')
  have hDρ : Continuous (fun p : Matrix.Stiefel d T × EuclideanSpace ℝ (Fin d) ↦
      radialCompressionFDeriv R p.2 (Matrix.stiefelVec p.1 (gradient (hardChain T)
        (Matrix.stiefelTransposeVec p.1 (radialCompression R p.2))))) := by
    rw [funext fun p : Matrix.Stiefel d T × EuclideanSpace ℝ (Fin d) ↦
      radialCompressionFDeriv_apply R p.2 _]
    exact (hα.smul hw).sub
      ((((hα.pow 3).div_const (R ^ 2)).mul (continuous_snd.inner hw)).smul continuous_snd)
  exact hDρ.add ((continuous_const (y := μ)).smul continuous_snd)

private lemma fderiv_gradient_globalHard_apply {d T : ℕ} (U : Matrix.Stiefel d T) {μ : ℝ}
    (hT : 1 ≤ T) (hμ : 0 < μ) (x k : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (gradient (globalHard U μ)) x k =
      radialCompressionFDeriv (globalHardRadius T μ) x
        (Matrix.stiefelVec U (fderiv ℝ (gradient (hardChain T))
          (Matrix.stiefelTransposeVec U (radialCompression (globalHardRadius T μ) x))
          (Matrix.stiefelTransposeVec U
            (radialCompressionFDeriv (globalHardRadius T μ) x k)))) +
      radialCompressionFDeriv2 (globalHardRadius T μ) x k
        (Matrix.stiefelVec U (gradient (hardChain T)
          (Matrix.stiefelTransposeVec U (radialCompression (globalHardRadius T μ) x)))) +
      μ • k := by
  let R := globalHardRadius T μ
  have hR := globalHardRadius_pos hT hμ
  let y := Matrix.stiefelTransposeVec U (radialCompression R x)
  have hy_fd := (stiefelTransposeCLM U).hasFDerivAt.comp x (hasFDerivAt_radialCompression hR x)
  have hg_fd := HasFDerivAt.comp (g := gradient (hardChain T)) x
    (((contDiff_one_gradient_hardChain T).differentiable one_ne_zero y).hasFDerivAt) hy_fd
  have hw_fd := (stiefelVecCLM U).hasFDerivAt.comp x hg_fd
  have hfull : HasFDerivAt (gradient (globalHard U μ))
      (((radialCompressionFDeriv R x).comp ((stiefelVecCLM U).comp
          ((fderiv ℝ (gradient (hardChain T)) y).comp
            ((stiefelTransposeCLM U).comp (radialCompressionFDeriv R x))))) +
        (radialCompressionFDeriv2 R x).flip (Matrix.stiefelVec U (gradient (hardChain T) y)) +
        μ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) x := by
    rw [funext (gradient_globalHard_eq U hT hμ)]
    exact ((hasFDerivAt_radialCompressionFDeriv hR x).clm_apply hw_fd).fun_add
      ((hasFDerivAt_id x).const_smul μ)
  rw [hfull.fderiv]; rfl

private lemma norm_fderiv_gradient_globalHard_le_add {d T : ℕ} (U : Matrix.Stiefel d T) {μ : ℝ}
    (hT : 1 ≤ T) (hμ : 0 < μ) (x : EuclideanSpace ℝ (Fin d)) :
    ‖fderiv ℝ (gradient (globalHard U μ)) x‖ ≤
      ‖fderiv ℝ (gradient (hardChain T))
        (Matrix.stiefelTransposeVec U (radialCompression (globalHardRadius T μ) x))‖ +
      1027 / 1000 * μ := by
  set R := globalHardRadius T μ
  have hR := globalHardRadius_pos hT hμ
  set y := Matrix.stiefelTransposeVec U (radialCompression R x)
  have hsqrt_pos : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hT)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun k ↦ ?_
  rw [fderiv_gradient_globalHard_apply U hT hμ x k]
  set t1 := radialCompressionFDeriv R x (Matrix.stiefelVec U (fderiv ℝ (gradient (hardChain T)) y
    (Matrix.stiefelTransposeVec U (radialCompressionFDeriv R x k))))
  set t2 := radialCompressionFDeriv2 R x k (Matrix.stiefelVec U (gradient (hardChain T) y))
  have ht1 : ‖t1‖ ≤ ‖fderiv ℝ (gradient (hardChain T)) y‖ * ‖k‖ := by
    have h1 := (radialCompressionFDeriv R x).le_opNorm
      (Matrix.stiefelVec U (fderiv ℝ (gradient (hardChain T)) y
        (Matrix.stiefelTransposeVec U (radialCompressionFDeriv R x k))))
    rw [Matrix.norm_stiefelVec] at h1
    have h2 : ‖fderiv ℝ (gradient (hardChain T)) y
        (Matrix.stiefelTransposeVec U (radialCompressionFDeriv R x k))‖ ≤
        ‖fderiv ℝ (gradient (hardChain T)) y‖ * ‖k‖ :=
      ((fderiv ℝ (gradient (hardChain T)) y).le_opNorm _).trans
        ((mul_le_mul_of_nonneg_left (Matrix.norm_stiefelTransposeVec_le U _) (norm_nonneg _)).trans
          ((mul_le_mul_of_nonneg_left (((radialCompressionFDeriv R x).le_opNorm k).trans
            (mul_le_mul_of_nonneg_right (norm_radialCompressionFDeriv_le_one hR x)
              (norm_nonneg k))) (norm_nonneg _)).trans_eq (by ring)))
    exact h1.trans ((mul_le_mul_of_nonneg_right (norm_radialCompressionFDeriv_le_one hR x)
      (norm_nonneg _)).trans (by linarith))
  have ht2 : ‖t2‖ ≤ (27 / 1000 * μ) * ‖k‖ := by
    have h2a : ‖t2‖ ≤ ‖radialCompressionFDeriv2 R x‖ * ‖k‖ * ‖gradient (hardChain T) y‖ := by
      rw [← Matrix.norm_stiefelVec U (gradient (hardChain T) y)]
      exact ((radialCompressionFDeriv2 R x k).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right ((radialCompressionFDeriv2 R x).le_opNorm k) (norm_nonneg _))
    have h2b : ‖radialCompressionFDeriv2 R x‖ * ‖k‖ * ‖gradient (hardChain T) y‖ ≤
        (3 / R) * ‖k‖ * (9 * Real.sqrt (T : ℝ)) :=
      mul_le_mul (mul_le_mul_of_nonneg_right (norm_radialCompressionFDeriv2_le hR x)
        (norm_nonneg k)) (norm_gradient_hardChain_le T y) (norm_nonneg _)
        (mul_nonneg (by positivity) (norm_nonneg k))
    have hR_eq : (3 / R) * (9 * Real.sqrt (T : ℝ)) = 27 / 1000 * μ := by
      dsimp only [R]; rw [globalHardRadius_def]; field_simp [hμ.ne', hsqrt_pos.ne']; ring
    exact h2a.trans (h2b.trans_eq (by linear_combination ‖k‖ * hR_eq))
  have ht3 : ‖μ • k‖ = μ * ‖k‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hμ]
  linarith [norm_add_le (t1 + t2) (μ • k), norm_add_le t1 t2]

/-- Strict uniform Hessian operator-norm bound `‖fderiv ℝ (gradient (globalHard U μ)) x‖ < 59`
for `1 ≤ T`, `0 < μ`, and `μ ≤ 1 / 100`. -/
theorem norm_fderiv_gradient_globalHard_lt_fifty_nine {d T : ℕ} (U : Matrix.Stiefel d T) {μ : ℝ}
    (hT : 1 ≤ T) (hμ₀ : 0 < μ) (hμ₁ : μ ≤ 1 / 100) (x : EuclideanSpace ℝ (Fin d)) :
    ‖fderiv ℝ (gradient (globalHard U μ)) x‖ < 59 := by
  linarith [norm_fderiv_gradient_globalHard_le_add U hT hμ₀ x,
    norm_fderiv_gradient_hardChain_le T
      (Matrix.stiefelTransposeVec U (radialCompression (globalHardRadius T μ) x))]

/-- Uniform Hessian operator-norm bound `‖fderiv ℝ (gradient (globalHard U μ)) x‖ ≤ 59`
for `1 ≤ T`, `0 < μ`, and `μ ≤ 1 / 100`. -/
theorem norm_fderiv_gradient_globalHard_le_fifty_nine {d T : ℕ} (U : Matrix.Stiefel d T) {μ : ℝ}
    (hT : 1 ≤ T) (hμ₀ : 0 < μ) (hμ₁ : μ ≤ 1 / 100) (x : EuclideanSpace ℝ (Fin d)) :
    ‖fderiv ℝ (gradient (globalHard U μ)) x‖ ≤ 59 :=
  (norm_fderiv_gradient_globalHard_lt_fifty_nine U hT hμ₀ hμ₁ x).le

/-- Uniform $(59, 0)$-smoothness of `globalHard U μ` when `1 ≤ T`, `0 < μ`, and `μ ≤ 1 / 100`. -/
theorem isLocalL0L1Smooth_fifty_nine_zero_globalHard {d T : ℕ} (U : Matrix.Stiefel d T) {μ : ℝ}
    (hT : 1 ≤ T) (hμ₀ : 0 < μ) (hμ₁ : μ ≤ 1 / 100) :
    IsLocalL0L1Smooth 59 0 (globalHard U μ) :=
  isLocalL0L1Smooth_zero_of_norm_fderiv_gradient_le (by norm_num)
    (differentiable_globalHard U hT hμ₀)
    ((contDiff_one_gradient_globalHard U hT hμ₀).differentiable one_ne_zero)
    (norm_fderiv_gradient_globalHard_le_fifty_nine U hT hμ₀ hμ₁)

/-! ### 3. Optimality gap, unfinished-coordinate gradient lower bound, and curvature bound -/

/-- At the origin `0`, `globalHard U μ 0 = -1` for every `1 ≤ T`. -/
theorem globalHard_zero {d T : ℕ} (U : Matrix.Stiefel d T) (μ : ℝ) (hT : 1 ≤ T) :
    globalHard U μ 0 = -1 := by simp [Matrix.stiefelTransposeVec_zero, hardChain_zero hT]

/-- `Set.range (globalHard U μ)` is bounded below whenever `0 ≤ μ`. -/
theorem bddBelow_range_globalHard {d T : ℕ} (U : Matrix.Stiefel d T) {μ : ℝ} (hμ : 0 ≤ μ) :
    BddBelow (Set.range (globalHard U μ)) := by
  refine ⟨-2 * (T : ℝ), fun _ ⟨x, hx⟩ ↦ ?_⟩
  rw [← hx, globalHard_apply]
  have h2 : 0 ≤ μ / 2 * ‖x‖ ^ 2 := by positivity
  linarith [neg_two_mul_le_hardChain T
    (Matrix.stiefelTransposeVec U (radialCompression (globalHardRadius T μ) x))]

/-- Pointwise optimality gap bound `globalHard U μ 0 - globalHard U μ x ≤ 2 * T` for `1 ≤ T` and
`0 ≤ μ`. -/
theorem globalHard_zero_sub_le {d T : ℕ} (U : Matrix.Stiefel d T) {μ : ℝ}
    (hT : 1 ≤ T) (hμ : 0 ≤ μ) (x : EuclideanSpace ℝ (Fin d)) :
    globalHard U μ 0 - globalHard U μ x ≤ 2 * (T : ℝ) := by
  rw [globalHard_zero U μ hT, globalHard_apply]
  have h2 : 0 ≤ μ / 2 * ‖x‖ ^ 2 := by positivity
  linarith [neg_two_mul_le_hardChain T
    (Matrix.stiefelTransposeVec U (radialCompression (globalHardRadius T μ) x))]

/-- Initial optimality gap bound `globalHard U μ 0 - sInf (Set.range (globalHard U μ)) ≤ 2 * T`
for `1 ≤ T` and `0 ≤ μ`. -/
theorem globalHard_zero_sub_sInf_le {d T : ℕ} (U : Matrix.Stiefel d T) {μ : ℝ}
    (hT : 1 ≤ T) (hμ : 0 ≤ μ) :
    globalHard U μ 0 - sInf (Set.range (globalHard U μ)) ≤ 2 * (T : ℝ) := by
  linarith [le_csInf (Set.range_nonempty (globalHard U μ)) fun _ ⟨x, hx⟩ ↦
    show globalHard U μ 0 - 2 * (T : ℝ) ≤ _ by linarith [hx, globalHard_zero_sub_le U hT hμ x]]

private lemma eleven_le_norm_gradient_globalHard_of_twenty_le {d T : ℕ} (U : Matrix.Stiefel d T)
    {μ : ℝ} (hT : 1 ≤ T) (hμ : 0 < μ) {x : EuclideanSpace ℝ (Fin d)}
    (hx : 20 * Real.sqrt (T : ℝ) / μ ≤ ‖x‖) :
    11 ≤ ‖gradient (globalHard U μ) x‖ := by
  set R := globalHardRadius T μ
  set y := Matrix.stiefelTransposeVec U (radialCompression R x)
  set v := radialCompressionFDeriv R x (Matrix.stiefelVec U (gradient (hardChain T) y))
  have hv : ‖v‖ ≤ 9 * Real.sqrt (T : ℝ) :=
    ((radialCompressionFDeriv R x).le_opNorm _).trans (by
      rw [Matrix.norm_stiefelVec]
      exact (mul_le_mul_of_nonneg_right
        (norm_radialCompressionFDeriv_le_one (globalHardRadius_pos hT hμ) x)
        (norm_nonneg _)).trans (by linarith [norm_gradient_hardChain_le T y]))
  have hμx : 20 * Real.sqrt (T : ℝ) ≤ ‖μ • x‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hμ]
    linarith [mul_le_mul_of_nonneg_left hx hμ.le,
      show μ * (20 * Real.sqrt (T : ℝ) / μ) = 20 * Real.sqrt (T : ℝ) by field_simp [hμ.ne']]
  have htri : ‖μ • x‖ ≤ ‖gradient (globalHard U μ) x‖ + ‖v‖ := by
    rw [show μ • x = gradient (globalHard U μ) x - v by rw [gradient_globalHard_eq U hT hμ x]; abel]
    exact norm_sub_le _ _
  have hsqrt1 : (1 : ℝ) ≤ Real.sqrt (T : ℝ) :=
    Real.sqrt_one ▸ Real.sqrt_le_sqrt (by exact_mod_cast hT)
  linarith

private lemma radialAlpha_bounds_of_norm_lt {d T : ℕ} {μ : ℝ} (hT : 1 ≤ T) (hμ : 0 < μ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ < 20 * Real.sqrt (T : ℝ) / μ) :
    0 < radialAlpha (globalHardRadius T μ) x ∧
      radialAlpha (globalHardRadius T μ) x ≤ 1 ∧
      99 / 100 < radialAlpha (globalHardRadius T μ) x ∧
      1 / radialAlpha (globalHardRadius T μ) x < 101 / 100 := by
  set R := globalHardRadius T μ
  have hR_pos : 0 < R := globalHardRadius_pos hT hμ
  have hxR : ‖x‖ < R / 50 := hx.trans_eq (by
    dsimp only [R]; rw [globalHardRadius_def]; field_simp [hμ.ne']; ring)
  have hsq_lt : 1 + ‖x‖ ^ 2 / R ^ 2 < (101 / 100 : ℝ) ^ 2 := by
    have h1 : ‖x‖ ^ 2 < (R / 50) ^ 2 := by
      rwa [sq_lt_sq, abs_of_nonneg (norm_nonneg x), abs_of_pos (by positivity)]
    linarith [div_lt_div_of_pos_right h1 (sq_pos_of_pos hR_pos),
      show (R / 50) ^ 2 / R ^ 2 = (1 / 2500 : ℝ) by field_simp [hR_pos.ne']; ring]
  set s := Real.sqrt (1 + ‖x‖ ^ 2 / R ^ 2)
  have hs_ge1 : 1 ≤ s := Real.sqrt_one ▸
    Real.sqrt_le_sqrt (by linarith [div_nonneg (sq_nonneg ‖x‖) (sq_nonneg R)])
  have hs_lt : s < 101 / 100 :=
    (Real.sqrt_lt_sqrt (by positivity) hsq_lt).trans_eq (Real.sqrt_sq (by norm_num))
  have hs_pos : 0 < s := by linarith
  change 0 < s⁻¹ ∧ s⁻¹ ≤ 1 ∧ 99 / 100 < s⁻¹ ∧ 1 / s⁻¹ < 101 / 100
  exact ⟨inv_pos.mpr hs_pos, inv_le_one_of_one_le₀ hs_ge1,
    by linarith [inv_strictAnti₀ hs_pos hs_lt], by simpa only [one_div, inv_inv] using hs_lt⟩

private lemma inner_stiefelCol_gradient_globalHard {d T : ℕ} (U : Matrix.Stiefel d T) {μ : ℝ}
    (hT : 1 ≤ T) (hμ : 0 < μ) (x : EuclideanSpace ℝ (Fin d)) (j : Fin T) :
    ⟪Matrix.stiefelCol U j, gradient (globalHard U μ) x⟫ =
      radialAlpha (globalHardRadius T μ) x *
        gradient (hardChain T)
          (Matrix.stiefelTransposeVec U (radialCompression (globalHardRadius T μ) x)) j -
      radialAlpha (globalHardRadius T μ) x ^ 3 / globalHardRadius T μ ^ 2 *
        ⟪Matrix.stiefelCol U j, x⟫ *
        ⟪x, Matrix.stiefelVec U (gradient (hardChain T)
          (Matrix.stiefelTransposeVec U (radialCompression (globalHardRadius T μ) x)))⟫ +
      μ * ⟪Matrix.stiefelCol U j, x⟫ := by
  rw [gradient_globalHard_eq U hT hμ x, radialCompressionFDeriv_apply, inner_add_right,
    inner_sub_right, inner_smul_right, inner_smul_right, inner_smul_right,
    inner_stiefelCol_stiefelVec]
  dsimp only [radialAlpha]; ring

private lemma stiefelTransposeVec_radialCompression_apply {d T : ℕ} (U : Matrix.Stiefel d T)
    (R : ℝ) (x : EuclideanSpace ℝ (Fin d)) (j : Fin T) :
    Matrix.stiefelTransposeVec U (radialCompression R x) j =
      radialAlpha R x * ⟪Matrix.stiefelCol U j, x⟫ := by
  rw [Matrix.stiefelTransposeVec_apply, radialCompression_def, inner_smul_right, radialAlpha]

private lemma abs_compression_error_le {d T : ℕ} (U : Matrix.Stiefel d T) {μ K : ℝ}
    (hT : 1 ≤ T) (hμ : 0 < μ) (hK : 0 ≤ K) {x : EuclideanSpace ℝ (Fin d)}
    (hx : ‖x‖ < 20 * Real.sqrt (T : ℝ) / μ) (j : Fin T)
    (hyj : |Matrix.stiefelTransposeVec U (radialCompression (globalHardRadius T μ) x) j| ≤ K) :
    |radialAlpha (globalHardRadius T μ) x ^ 3 / globalHardRadius T μ ^ 2 *
        ⟪Matrix.stiefelCol U j, x⟫ *
        ⟪x, Matrix.stiefelVec U (gradient (hardChain T)
          (Matrix.stiefelTransposeVec U (radialCompression (globalHardRadius T μ) x)))⟫| ≤
      (9 / 50000) * μ * K := by
  set R := globalHardRadius T μ
  have hR_pos := globalHardRadius_pos hT hμ
  have hsqrt_pos : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hT)
  set α := radialAlpha R x
  set y := Matrix.stiefelTransposeVec U (radialCompression R x)
  obtain ⟨hα_pos, hα_le1, _, _⟩ := radialAlpha_bounds_of_norm_lt hT hμ hx
  have hu_le : |⟪Matrix.stiefelCol U j, x⟫| ≤ K / α := by
    rw [le_div_iff₀' hα_pos]
    rwa [stiefelTransposeVec_radialCompression_apply U R x j, abs_mul, abs_of_pos hα_pos] at hyj
  have hcs : |⟪x, Matrix.stiefelVec U (gradient (hardChain T) y)⟫| ≤
      ‖x‖ * (9 * Real.sqrt (T : ℝ)) :=
    (abs_real_inner_le_norm _ _).trans (by
      rw [Matrix.norm_stiefelVec]
      exact mul_le_mul_of_nonneg_left (norm_gradient_hardChain_le T y) (norm_nonneg x))
  rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < α ^ 3 / R ^ 2)]
  have hstep1 : α ^ 3 / R ^ 2 * |⟪Matrix.stiefelCol U j, x⟫| *
      |⟪x, Matrix.stiefelVec U (gradient (hardChain T) y)⟫| ≤
      α ^ 2 * (9 * Real.sqrt (T : ℝ) * ‖x‖ / R ^ 2) * K :=
    (mul_le_mul (mul_le_mul_of_nonneg_left hu_le (by positivity : 0 ≤ α ^ 3 / R ^ 2)) hcs
      (abs_nonneg _) (by positivity)).trans_eq (by field_simp [hα_pos.ne', hR_pos.ne'])
  have hstep2 : 9 * Real.sqrt (T : ℝ) * ‖x‖ / R ^ 2 ≤ 9 / 50000 * μ :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hx.le (by positivity))
      (sq_nonneg R)).trans_eq (by
        dsimp only [R]; rw [globalHardRadius_def]; field_simp [hμ.ne', hsqrt_pos.ne']; norm_num)
  have hα2 : α ^ 2 ≤ 1 := by nlinarith
  have hq_le : α ^ 2 * (9 * Real.sqrt (T : ℝ) * ‖x‖ / R ^ 2) ≤ 9 / 50000 * μ := by
    nlinarith [show 0 ≤ 9 * Real.sqrt (T : ℝ) * ‖x‖ / R ^ 2 by positivity]
  exact hstep1.trans (mul_le_mul_of_nonneg_right hq_le hK)

/-- Unfinished-coordinate gradient lower bound: if `1 ≤ T`, `0 < μ ≤ 1 / 100`, and there exists
`i : Fin T` with
`|Matrix.stiefelTransposeVec U (radialCompression (globalHardRadius T μ) x) i| ≤ 1`, then
`1 / 4 ≤ ‖gradient (globalHard U μ) x‖`. -/
theorem one_quarter_le_norm_gradient_globalHard {d T : ℕ} (U : Matrix.Stiefel d T) {μ : ℝ}
    (hT : 1 ≤ T) (hμ₀ : 0 < μ) (hμ₁ : μ ≤ 1 / 100) {x : EuclideanSpace ℝ (Fin d)}
    (hx_coord : ∃ i : Fin T,
      |Matrix.stiefelTransposeVec U (radialCompression (globalHardRadius T μ) x) i| ≤ 1) :
    (1 / 4 : ℝ) ≤ ‖gradient (globalHard U μ) x‖ := by
  rcases le_or_gt (20 * Real.sqrt (T : ℝ) / μ) ‖x‖ with hx_big | hx_small
  · linarith [eleven_le_norm_gradient_globalHard_of_twenty_le U hT hμ₀ hx_big]
  · set R := globalHardRadius T μ
    set α := radialAlpha R x
    obtain ⟨hα_pos, _, hα_gt, h1α_lt⟩ := radialAlpha_bounds_of_norm_lt hT hμ₀ hx_small
    obtain ⟨iStar, hiStar_le, _, hgrad_lt⟩ :=
      exists_index_abs_le_one_and_gradient_hardChain_lt hx_coord
    set u := Matrix.stiefelCol U iStar
    have hu_coord : |⟪u, x⟫| ≤ 1 / α := by
      rw [le_div_iff₀' hα_pos]
      have hle := hiStar_le
      rwa [stiefelTransposeVec_radialCompression_apply U R x iStar, abs_mul,
        abs_of_pos hα_pos] at hle
    have hcomp_err := (abs_compression_error_le U hT hμ₀ zero_le_one hx_small iStar hiStar_le).trans
      (by linarith : (9 / 50000) * μ * 1 ≤ 2 / 1000000)
    have hreg_err : |μ * ⟪u, x⟫| ≤ 101 / 10000 := by
      rw [abs_mul, abs_of_pos hμ₀]
      exact (mul_le_mul_of_nonneg_left hu_coord hμ₀.le).trans
        ((mul_le_mul hμ₁ h1α_lt.le (by positivity) (by norm_num)).trans_eq (by norm_num))
    have hdir := inner_stiefelCol_gradient_globalHard U hT hμ₀ x iStar
    have hmain : α * gradient (hardChain T)
        (Matrix.stiefelTransposeVec U (radialCompression R x)) iStar < -(2 / 5) * (99 / 100) := by
      nlinarith [mul_lt_mul_of_pos_left hgrad_lt hα_pos]
    have hcs_grad : |⟪u, gradient (globalHard U μ) x⟫| ≤ ‖gradient (globalHard U μ) x‖ := by
      simpa [u, Matrix.norm_stiefelCol] using abs_real_inner_le_norm u (gradient (globalHard U μ) x)
    linarith [(abs_le.mp hcomp_err).1, (abs_le.mp hcomp_err).2, (abs_le.mp hreg_err).1,
      (abs_le.mp hreg_err).2, neg_le_abs ⟪u, gradient (globalHard U μ) x⟫]

private lemma four_lt_log_one_div_of_le_one_hundredth {μ : ℝ} (hμ₀ : 0 < μ) (hμ₁ : μ ≤ 1 / 100) :
    4 < Real.log (1 / μ) := by
  have he1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  have hexp4 : Real.exp 4 < 100 := by
    rw [show Real.exp 4 = (Real.exp 1) ^ 4 by simp [← Real.exp_nat_mul]]
    linarith [pow_lt_pow_left₀ he1 (Real.exp_pos 1).le (by norm_num : 4 ≠ 0)]
  exact (Real.log_exp 4).symm.trans_lt
    (Real.log_lt_log (Real.exp_pos 4) (hexp4.trans_le ((le_div_iff₀ hμ₀).mpr (by linarith))))

/-- Self-bounding Hessian curvature inequality
`‖fderiv ℝ (gradient (globalHard U μ)) x‖ ≤ 240 * (‖gradient (globalHard U μ) x‖ + μ * log(1 / μ))`
for all `x` when `1 ≤ T`, `0 < μ`, and `μ ≤ 1 / 100`. -/
theorem norm_fderiv_gradient_globalHard_le {d T : ℕ} (U : Matrix.Stiefel d T) {μ : ℝ}
    (hT : 1 ≤ T) (hμ₀ : 0 < μ) (hμ₁ : μ ≤ 1 / 100) (x : EuclideanSpace ℝ (Fin d)) :
    ‖fderiv ℝ (gradient (globalHard U μ)) x‖ ≤
      240 * (‖gradient (globalHard U μ) x‖ + μ * Real.log (1 / μ)) := by
  set R := globalHardRadius T μ
  set y := Matrix.stiefelTransposeVec U (radialCompression R x)
  have hlog_gt4 := four_lt_log_one_div_of_le_one_hundredth hμ₀ hμ₁
  have hμlog_pos : 0 < μ * Real.log (1 / μ) := mul_pos hμ₀ (by linarith)
  have hμ_le_μlog : μ ≤ μ * Real.log (1 / μ) := le_mul_of_one_le_right hμ₀.le (by linarith)
  by_cases hy_unfin : ∃ i : Fin T, |y i| ≤ 1
  · linarith [one_quarter_le_norm_gradient_globalHard U hT hμ₀ hμ₁ hy_unfin,
      norm_fderiv_gradient_globalHard_le_fifty_nine U hT hμ₀ hμ₁ x]
  · push Not at hy_unfin
    rcases le_or_gt (20 * Real.sqrt (T : ℝ) / μ) ‖x‖ with hx_big | hx_small
    · linarith [eleven_le_norm_gradient_globalHard_of_twenty_le U hT hμ₀ hx_big,
        norm_fderiv_gradient_globalHard_le_fifty_nine U hT hμ₀ hμ₁ x]
    · set α := radialAlpha R x
      obtain ⟨hα_pos, _, hα_gt, h1α_lt⟩ := radialAlpha_bounds_of_norm_lt hT hμ₀ hx_small
      obtain ⟨j, _, hj_max⟩ := Finset.exists_max_image Finset.univ
        (fun i : Fin T ↦ deriv gatePhi (y i)) ⟨⟨0, hT⟩, Finset.mem_univ _⟩
      set M := deriv gatePhi (y j)
      have hM_pos : 0 < M := (deriv_gatePhi_pos_and_le_one (y j)).1
      have hsat_hess := norm_fderiv_gradient_hardChain_le_two_mul_sup_of_forall_one_lt_abs
        hy_unfin hM_pos.le fun i ↦ hj_max i (Finset.mem_univ i)
      have hM_bound : M ≤ 2 * (‖gradient (globalHard U μ) x‖ + μ * Real.log (1 / μ)) := by
        rcases le_or_gt (Real.log (1 / μ)) |y j| with hyj_big | hyj_small
        · have hexp_le : Real.exp (-2 * |y j|) ≤ μ ^ 2 := by
            rw [one_div, Real.log_inv] at hyj_big
            exact (Real.exp_le_exp.mpr (by rw [Real.log_pow, Nat.cast_ofNat]; linarith)).trans_eq
              (Real.exp_log (sq_pos_of_pos hμ₀))
          have h2 : 4 * μ ^ 2 ≤ μ * Real.log (1 / μ) := by nlinarith
          linarith [deriv_gatePhi_le_four_mul_exp (y j), norm_nonneg (gradient (globalHard U μ) x)]
        · set u := Matrix.stiefelCol U j
          have huj_lt : |⟪u, x⟫| ≤ Real.log (1 / μ) / α := by
            rw [le_div_iff₀' hα_pos]
            have hle := hyj_small.le
            rwa [stiefelTransposeVec_radialCompression_apply U R x j, abs_mul,
              abs_of_pos hα_pos] at hle
          have hdir := inner_stiefelCol_gradient_globalHard U hT hμ₀ x j
          change ⟪u, gradient (globalHard U μ) x⟫ = α * gradient (hardChain T) y j -
            α ^ 3 / R ^ 2 * ⟪u, x⟫ * ⟪x, Matrix.stiefelVec U (gradient (hardChain T) y)⟫ +
            μ * ⟪u, x⟫ at hdir
          rw [gradient_hardChain_apply_of_forall_one_lt_abs hy_unfin j] at hdir
          have hcs_grad : |⟪u, gradient (globalHard U μ) x⟫| ≤ ‖gradient (globalHard U μ) x‖ := by
            simpa [u, Matrix.norm_stiefelCol] using
              abs_real_inner_le_norm u (gradient (globalHard U μ) x)
          have hcomp_err := (abs_compression_error_le U hT hμ₀ (by linarith) hx_small j
            hyj_small.le).trans (by linarith : (9 / 50000) * μ * Real.log (1 / μ) ≤
              1 / 5000 * (μ * Real.log (1 / μ)))
          have hreg_err : |μ * ⟪u, x⟫| ≤ (101 / 100) * (μ * Real.log (1 / μ)) := by
            rw [abs_mul, abs_of_pos hμ₀]
            exact ((mul_le_mul_of_nonneg_left huj_lt hμ₀.le).trans_eq
              (by ring : μ * (Real.log (1 / μ) / α) = (1 / α) * (μ * Real.log (1 / μ)))).trans
              (mul_le_mul_of_nonneg_right h1α_lt.le hμlog_pos.le)
          have hαM : α * M ≤ ‖gradient (globalHard U μ) x‖ +
              (1 / 5000 + 101 / 100) * (μ * Real.log (1 / μ)) := by
            dsimp only [M]
            linarith [(abs_le.mp hcs_grad).1, (abs_le.mp hcomp_err).1, (abs_le.mp hreg_err).2]
          linarith [mul_le_mul_of_nonneg_right hα_gt.le hM_pos.le,
            norm_nonneg (gradient (globalHard U μ) x)]
      linarith [norm_fderiv_gradient_globalHard_le_add U hT hμ₀ x,
        norm_nonneg (gradient (globalHard U μ) x)]

/-- Combined optimality-gap, unfinished-coordinate gradient, and self-bounding curvature
properties of `globalHard U μ` for `1 ≤ T` and `0 < μ ≤ 1 / 100`. -/
theorem globalHard_properties {d T : ℕ} (U : Matrix.Stiefel d T) {μ : ℝ}
    (hT : 1 ≤ T) (hμ₀ : 0 < μ) (hμ₁ : μ ≤ 1 / 100) :
    globalHard U μ 0 - sInf (Set.range (globalHard U μ)) ≤ 2 * (T : ℝ) ∧
    (∀ x : EuclideanSpace ℝ (Fin d),
      (∃ i : Fin T,
        |Matrix.stiefelTransposeVec U (radialCompression (globalHardRadius T μ) x) i| ≤ 1) →
      (1 / 4 : ℝ) ≤ ‖gradient (globalHard U μ) x‖) ∧
    (∀ x : EuclideanSpace ℝ (Fin d),
      ‖fderiv ℝ (gradient (globalHard U μ)) x‖ ≤
        240 * (‖gradient (globalHard U μ) x‖ + μ * Real.log (1 / μ))) :=
  ⟨globalHard_zero_sub_sInf_le U hT hμ₀.le,
   fun _ hx ↦ one_quarter_le_norm_gradient_globalHard U hT hμ₀ hμ₁ hx,
   norm_fderiv_gradient_globalHard_le U hT hμ₀ hμ₁⟩

/-! ### 4. Relaxed-smoothness repair and critical-point curvature counterexample -/

/-- Local `(480 * μ * Real.log (1 / μ), 480)`-smoothness of `globalHard U μ` when `1 ≤ T`,
`0 < μ`, and `μ ≤ 1 / 100`. -/
theorem isLocalL0L1Smooth_globalHard {d T : ℕ} (U : Matrix.Stiefel d T) {μ : ℝ}
    (hT : 1 ≤ T) (hμ₀ : 0 < μ) (hμ₁ : μ ≤ 1 / 100) :
    IsLocalL0L1Smooth (480 * μ * Real.log (1 / μ)) 480 (globalHard U μ) := by
  have hlog_pos : 0 < Real.log (1 / μ) :=
    lt_trans (by norm_num) (four_lt_log_one_div_of_le_one_hundredth hμ₀ hμ₁)
  refine isLocalL0L1Smooth_of_norm_fderiv_gradient_le (by positivity) (by norm_num)
    (differentiable_globalHard U hT hμ₀) (contDiff_one_gradient_globalHard U hT hμ₀) fun x ↦ ?_
  linarith [norm_fderiv_gradient_globalHard_le U hT hμ₀ hμ₁ x]

/-- Necessary Hessian operator-norm bound `‖fderiv ℝ (gradient f) x‖ ≤ L₀ + L₁ * ‖gradient f x‖`
for any locally `(L₀, L₁)`-smooth function `f` on a real Hilbert space `H` whose gradient is
differentiable at `x`. -/
theorem norm_fderiv_gradient_le_of_isLocalL0L1Smooth
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {L₀ L₁ : ℝ} {f : H → ℝ} (hf : IsLocalL0L1Smooth L₀ L₁ f) {x : H}
    (hgrad : DifferentiableAt ℝ (gradient f) x) :
    ‖fderiv ℝ (gradient f) x‖ ≤ L₀ + L₁ * ‖gradient f x‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (add_nonneg hf.nonneg_left (mul_nonneg hf.nonneg_right (norm_nonneg _))) fun v ↦ ?_
  have hray : HasDerivAt (fun t : ℝ ↦ gradient f (x + t • v)) (fderiv ℝ (gradient f) x v) 0 := by
    have hγ : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    have hgx : DifferentiableAt ℝ (gradient f) (x + (0 : ℝ) • v) := by simpa using hgrad
    simpa [Function.comp_def] using hgx.hasFDerivAt.comp_hasDerivAt 0 hγ
  have hlim : Tendsto (fun t : ℝ ↦ ‖slope (fun s ↦ gradient f (x + s • v)) 0 t‖)
      (𝓝[>] (0 : ℝ)) (𝓝 ‖fderiv ℝ (gradient f) x v‖) :=
    ((hasDerivAt_iff_tendsto_slope.mp hray).mono_left
      (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt ht)).norm
  have hrad_ev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), L₁ * (t * ‖v‖) ≤ 1 := by
    have hc : Continuous (fun t : ℝ ↦ L₁ * (t * ‖v‖)) := by fun_prop
    have ht00 := hc.continuousAt.tendsto (x := (0 : ℝ))
    simp only [zero_mul, mul_zero] at ht00
    exact ((ht00.mono_left nhdsWithin_le_nhds).eventually
      (Iio_mem_nhds zero_lt_one)).mono fun _ ht ↦ le_of_lt ht
  refine le_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin, hrad_ev] with t ht_pos hrad
  have ht0 : (0 : ℝ) < t := ht_pos
  have hnorm_v : ‖x - (x + t • v)‖ = t * ‖v‖ := by
    rw [show x - (x + t • v) = -(t • v) by abel, norm_neg, norm_smul,
      Real.norm_eq_abs, abs_of_pos ht0]
  have hstep := hf.norm_gradient_sub_le (hnorm_v ▸ hrad)
  rw [hnorm_v, norm_sub_rev (gradient f x)] at hstep
  rw [slope_def_module, sub_zero]
  simp only [zero_smul, add_zero]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht0), inv_mul_le_iff₀ ht0]
  linarith

private lemma stiefel_one_identities (U₁ : Matrix.Stiefel 1 1) (hU₁ : U₁.1 = 1) :
    (∀ v : EuclideanSpace ℝ (Fin 1), Matrix.stiefelTransposeVec U₁ v = v) ∧
      (∀ v : EuclideanSpace ℝ (Fin 1), Matrix.stiefelVec U₁ v = v) := by
  have hcol : Matrix.stiefelCol U₁ 0 = EuclideanSpace.single 0 1 := by
    ext i; rw [Subsingleton.elim i 0]; simp [Matrix.stiefelCol_apply, hU₁]
  exact ⟨fun v ↦ by ext i; rw [Subsingleton.elim i 0, Matrix.stiefelTransposeVec_apply, hcol,
    EuclideanSpace.inner_single_left]; simp,
    fun v ↦ by ext i; rw [Subsingleton.elim i 0]; simp [Matrix.stiefelVec_apply, hU₁]⟩

private lemma radialCompressionFDeriv_one_e0 {R₀ : ℝ} (hR₀ : 0 < R₀) (t : ℝ) :
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    radialCompressionFDeriv R₀ (t • e₀) e₀ =
      ((Real.sqrt (1 + t ^ 2 / R₀ ^ 2))⁻¹ ^ 3) • e₀ := by
  intro e₀
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hnsq : ‖t • e₀‖ ^ 2 = t ^ 2 := by rw [norm_smul, he₀, mul_one, Real.norm_eq_abs, sq_abs]
  have hin : ⟪t • e₀, e₀⟫ = t := by rw [inner_smul_left, real_inner_self_eq_norm_sq, he₀]; simp
  rw [radialCompressionFDeriv_apply, hnsq, hin]
  set αt := (Real.sqrt (1 + t ^ 2 / R₀ ^ 2))⁻¹
  have hpos : 0 < 1 + t ^ 2 / R₀ ^ 2 := by positivity
  have hα_sq : αt ^ 2 * (1 + t ^ 2 / R₀ ^ 2) = 1 := by
    dsimp only [αt]; rw [inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
  rw [smul_smul, ← sub_smul]; congr 1; field_simp [hR₀.ne'] at hα_sq ⊢
  linear_combination -αt * hα_sq

private lemma gradient_globalHard_one_apply (U₁ : Matrix.Stiefel 1 1) (hU₁ : U₁.1 = 1)
    {μ₀ : ℝ} (hμ : 0 < μ₀) (t : ℝ) :
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let R₀ : ℝ := globalHardRadius 1 μ₀
    gradient (globalHard U₁ μ₀) (t • e₀) 0 =
      -((Real.sqrt (1 + t ^ 2 / R₀ ^ 2))⁻¹ ^ 3) *
        deriv gatePhi ((Real.sqrt (1 + t ^ 2 / R₀ ^ 2))⁻¹ * t) + μ₀ * t := by
  intro e₀ R₀
  obtain ⟨hUt_id, hU_id⟩ := stiefel_one_identities U₁ hU₁
  have hnsq : ‖t • e₀‖ ^ 2 = t ^ 2 := by
    have he₀ : ‖e₀‖ = 1 := by simp [e₀]
    rw [norm_smul, he₀, mul_one, Real.norm_eq_abs, sq_abs]
  rw [gradient_globalHard_eq U₁ le_rfl hμ (t • e₀), hUt_id, hU_id]
  set yt := radialCompression R₀ (t • e₀)
  have hyt0 : yt 0 = (Real.sqrt (1 + t ^ 2 / R₀ ^ 2))⁻¹ * t := by
    simp [yt, radialCompression_def, hnsq, e₀]
  have hg1 : gradient (hardChain 1) yt = (-deriv gatePhi (yt 0)) • e₀ := by
    ext i; rw [Subsingleton.elim i 0, gradient_hardChain_apply]; simp [e₀]
  rw [hg1, map_smul, radialCompressionFDeriv_one_e0 (globalHardRadius_pos le_rfl hμ) t,
    smul_smul, hyt0]
  simp [e₀]; ring

private lemma one_dim_alpha_near {R₀ t : ℝ} (hR₀_gt : 403000 < R₀) (ht : t ∈ Icc (3 : ℝ) 4) :
    999 / 1000 < (Real.sqrt (1 + t ^ 2 / R₀ ^ 2))⁻¹ ∧
      (Real.sqrt (1 + t ^ 2 / R₀ ^ 2))⁻¹ ≤ 1 := by
  have ht_sq : t ^ 2 ≤ 16 := by nlinarith [ht.1, ht.2]
  have hR_sq : (400000 : ℝ) ^ 2 < R₀ ^ 2 :=
    pow_lt_pow_left₀ (by linarith) (by norm_num) (by norm_num)
  have hquot : 1 + t ^ 2 / R₀ ^ 2 < (1000 / 999 : ℝ) ^ 2 := by
    linarith [(div_le_div_of_nonneg_right ht_sq (sq_nonneg R₀)).trans
      (div_le_div_of_nonneg_left (by norm_num) (by positivity) hR_sq.le)]
  set s := Real.sqrt (1 + t ^ 2 / R₀ ^ 2)
  have hs_ge1 : 1 ≤ s := Real.sqrt_one ▸
    Real.sqrt_le_sqrt (by linarith [div_nonneg (sq_nonneg t) (sq_nonneg R₀)])
  have hs_lt : s < 1000 / 999 :=
    (Real.sqrt_lt_sqrt (by positivity) hquot).trans_eq (Real.sqrt_sq (by norm_num))
  exact ⟨by linarith [inv_strictAnti₀ (by linarith : 0 < s) hs_lt], inv_le_one_of_one_le₀ hs_ge1⟩

/-- At $d = T = 1$, $U_1 = I_1 \in \mathrm{St}(1, 1)$, and $\mu_0 = e^{-6} \in (0, 10^{-2}]$,
`globalHard U₁ μ₀` fails local $(\mu_0 \log(1 / \mu_0), L_1)$-smoothness for every
$L_1 \in \mathbb{R}$. -/
theorem not_isLocalL0L1Smooth_mu_log_globalHard_exp_neg_six :
    let U₁ : Matrix.Stiefel 1 1 :=
      Matrix.Stiefel.mkOfTransposeMulSelf (U := (1 : Matrix (Fin 1) (Fin 1) ℝ)) (by simp)
    let μ₀ : ℝ := Real.exp (-6)
    0 < μ₀ ∧ μ₀ ≤ 1 / 100 ∧
      ∀ L₁ : ℝ, ¬ IsLocalL0L1Smooth (μ₀ * Real.log (1 / μ₀)) L₁ (globalHard U₁ μ₀) := by
  intro U₁ μ₀
  have hμ_pos : 0 < μ₀ := Real.exp_pos (-6)
  have hexp6_gt : 403 < Real.exp 6 := by
    have he1_gt : (2718 / 1000 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    rw [show Real.exp 6 = (Real.exp 1) ^ 6 by simp [← Real.exp_nat_mul]]
    exact lt_of_le_of_lt (by norm_num) (pow_lt_pow_left₀ he1_gt (by norm_num) (by norm_num))
  have hμ_inv : μ₀ = (Real.exp 6)⁻¹ := by dsimp only [μ₀]; rw [Real.exp_neg]
  have hμ_lt : μ₀ < 1 / 403 := by
    rw [hμ_inv, one_div]; exact inv_strictAnti₀ (by norm_num) hexp6_gt
  refine ⟨hμ_pos, by linarith, fun L₁ hsmooth ↦ ?_⟩
  obtain ⟨hUt_id, hU_id⟩ := stiefel_one_identities U₁ rfl
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  let R₀ := globalHardRadius 1 μ₀
  have hR₀_pos := globalHardRadius_pos le_rfl hμ_pos
  have hR₀_gt : 403000 < R₀ := by
    change 403000 < globalHardRadius 1 μ₀
    rw [globalHardRadius_def, Nat.cast_one, Real.sqrt_one, hμ_inv, div_inv_eq_mul]; linarith
  let ψ₁ : ℝ → ℝ := fun t ↦ gradient (globalHard U₁ μ₀) (t • e₀) 0
  have hψ₁_cont : Continuous ψ₁ := (PiLp.continuous_apply 2 _ 0).comp
    ((contDiff_one_gradient_globalHard U₁ le_rfl hμ_pos).continuous.comp
      (continuous_id.smul continuous_const))
  have hψ₁_3 : ψ₁ 3 ≤ 0 := by
    change gradient (globalHard U₁ μ₀) ((3 : ℝ) • e₀) 0 ≤ 0
    rw [gradient_globalHard_one_apply U₁ rfl hμ_pos 3]
    obtain ⟨hα3_gt, hα3_le⟩ :=
      one_dim_alpha_near hR₀_gt (⟨by norm_num, by norm_num⟩ : (3 : ℝ) ∈ Icc 3 4)
    set y3 := (Real.sqrt (1 + 3 ^ 2 / R₀ ^ 2))⁻¹ * 3
    have hy3_pos : 0 ≤ y3 := by positivity
    have hy3_le : y3 ≤ 3 := by dsimp only [y3]; nlinarith
    have hcosh_le : Real.cosh y3 ≤ 11 := by
      rw [Real.cosh_eq]
      have he1 : Real.exp 1 < (272 / 100 : ℝ) := by linarith [Real.exp_one_lt_d9]
      have he3 : Real.exp 3 < 21 := by
        rw [show Real.exp 3 = (Real.exp 1) ^ 3 by simp [← Real.exp_nat_mul]]
        exact lt_of_lt_of_le (pow_lt_pow_left₀ he1 (Real.exp_pos 1).le (by norm_num)) (by norm_num)
      linarith [Real.exp_le_exp.mpr hy3_le, Real.exp_le_one_iff.mpr (by linarith : -y3 ≤ 0)]
    have hphi3 : 1 / 121 ≤ deriv gatePhi y3 := by
      rw [deriv_gatePhi, inv_pow, le_inv_comm₀ (by norm_num) (pow_pos (Real.cosh_pos y3) 2)]
      nlinarith [Real.cosh_pos y3]
    have hα3_pow : (99 / 100 : ℝ) < (Real.sqrt (1 + 3 ^ 2 / R₀ ^ 2))⁻¹ ^ 3 :=
      lt_trans (by norm_num : (99 / 100 : ℝ) < (999 / 1000) ^ 3)
        (pow_lt_pow_left₀ hα3_gt (by norm_num) (by norm_num))
    nlinarith
  have hψ₁_4 : 0 ≤ ψ₁ 4 := by
    change 0 ≤ gradient (globalHard U₁ μ₀) ((4 : ℝ) • e₀) 0
    rw [gradient_globalHard_one_apply U₁ rfl hμ_pos 4]
    obtain ⟨hα4_gt, hα4_le⟩ :=
      one_dim_alpha_near hR₀_gt (⟨by norm_num, by norm_num⟩ : (4 : ℝ) ∈ Icc 3 4)
    set α4 := (Real.sqrt (1 + 4 ^ 2 / R₀ ^ 2))⁻¹
    set y4 := α4 * 4
    have hy4_gt : 3 < y4 := by dsimp only [y4, α4] at *; linarith
    have hphi4 : deriv gatePhi y4 < 4 * μ₀ := by
      have h1 := deriv_gatePhi_le_four_mul_exp y4
      rw [abs_of_pos (by linarith)] at h1
      linarith [Real.exp_lt_exp.mpr (by linarith : -2 * y4 < -6)]
    have hα4_pow : α4 ^ 3 ≤ 1 := pow_le_one₀ (by linarith) hα4_le
    nlinarith [(deriv_gatePhi_pos_and_le_one y4).1.le]
  obtain ⟨tStar, htStar_mem, htStar_eq⟩ := intermediate_value_Icc (by norm_num : (3 : ℝ) ≤ 4)
    hψ₁_cont.continuousOn (⟨hψ₁_3, hψ₁_4⟩ : (0 : ℝ) ∈ Icc (ψ₁ 3) (ψ₁ 4))
  let xStar : EuclideanSpace ℝ (Fin 1) := tStar • e₀
  have hgrad_zero : gradient (globalHard U₁ μ₀) xStar = 0 := by
    ext i; rw [Subsingleton.elim i 0]; exact htStar_eq
  obtain ⟨hαS_gt, _⟩ := one_dim_alpha_near hR₀_gt htStar_mem
  set αS := (Real.sqrt (1 + tStar ^ 2 / R₀ ^ 2))⁻¹
  set yS := αS * tStar
  have hyS_gt2 : 2 < yS := by dsimp only [yS, αS] at *; nlinarith [htStar_mem.1]
  have hcrit : αS ^ 3 * deriv gatePhi yS = μ₀ * tStar := by
    have h : gradient (globalHard U₁ μ₀) (tStar • e₀) 0 = 0 := htStar_eq
    rw [gradient_globalHard_one_apply U₁ rfl hμ_pos tStar] at h
    dsimp only [αS, yS] at *; linarith
  have htanh_gt : (15 / 17 : ℝ) < Real.tanh yS := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq,
      div_div_div_cancel_right₀ (by norm_num : (2 : ℝ) ≠ 0),
      lt_div_iff₀ (add_pos (Real.exp_pos yS) (Real.exp_pos (-yS)))]
    have h1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have he4 : (16 : ℝ) < Real.exp 4 := by
      rw [show Real.exp 4 = (Real.exp 1) ^ 4 by simp [← Real.exp_nat_mul]]
      exact lt_of_le_of_lt (by norm_num) (pow_lt_pow_left₀ h1 (by norm_num) (by norm_num))
    have hprod := mul_lt_mul_of_pos_right (Real.exp_lt_exp.mpr (by linarith : 4 < 2 * yS))
      (Real.exp_pos (-yS))
    have hrew : Real.exp (2 * yS) * Real.exp (-yS) = Real.exp yS := by
      rw [← Real.exp_add]; congr 1; ring
    nlinarith [Real.exp_pos (-yS)]
  have hhess_gt : 6 * μ₀ < ‖fderiv ℝ (gradient (globalHard U₁ μ₀)) xStar‖ := by
    have hfderiv_eq := fderiv_gradient_globalHard_apply U₁ le_rfl hμ_pos xStar e₀
    let yVec := Matrix.stiefelTransposeVec U₁ (radialCompression R₀ xStar)
    have hyVec0 : yVec 0 = yS := by
      have hnsq : ‖xStar‖ ^ 2 = tStar ^ 2 := by
        change ‖tStar • e₀‖ ^ 2 = tStar ^ 2
        rw [norm_smul, he₀_norm, mul_one, Real.norm_eq_abs, sq_abs]
      change Matrix.stiefelTransposeVec U₁ (radialCompression R₀ xStar) 0 = yS
      rw [hUt_id]; simp [radialCompression_def, hnsq, xStar, e₀, yS, αS]
    have hy_sat : ∀ i : Fin 1, 1 < |yVec i| := fun i ↦ by
      rw [Subsingleton.elim i 0, hyVec0, abs_of_pos (by linarith)]; linarith
    have ht1_eq : (radialCompressionFDeriv R₀ xStar
        (Matrix.stiefelVec U₁ (fderiv ℝ (gradient (hardChain 1)) yVec
          (Matrix.stiefelTransposeVec U₁ (radialCompressionFDeriv R₀ xStar e₀))))) 0 =
        2 * αS ^ 3 * Real.tanh yS * (μ₀ * tStar) := by
      rw [hUt_id, hU_id, radialCompressionFDeriv_one_e0 hR₀_pos tStar]
      have hd : fderiv ℝ (gradient (hardChain 1)) yVec (αS ^ 3 • e₀) =
          (-deriv (deriv gatePhi) yS * αS ^ 3) • e₀ := by
        ext i; rw [Subsingleton.elim i 0,
          fderiv_gradient_hardChain_apply_of_forall_one_lt_abs hy_sat, hyVec0]
        simp [e₀]
      rw [hd, map_smul, radialCompressionFDeriv_one_e0 hR₀_pos tStar, smul_smul]
      simp only [PiLp.smul_apply, PiLp.single_apply, ↓reduceIte, smul_eq_mul, mul_one]
      rw [deriv_deriv_gatePhi, ← deriv_gatePhi]
      dsimp only [αS]; linear_combination (2 * αS ^ 3 * Real.tanh yS) * hcrit
    let errVec := radialCompressionFDeriv2 R₀ xStar e₀
      (Matrix.stiefelVec U₁ (gradient (hardChain 1) yVec))
    have herr_le : |errVec 0| ≤ 27 / 1000 * μ₀ := by
      have h1 : |errVec 0| ≤ ‖errVec‖ := by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le errVec 0
      have hg9 : ‖gradient (hardChain 1) yVec‖ ≤ 9 := by
        simpa using norm_gradient_hardChain_le 1 yVec
      have h2a : ‖errVec‖ ≤ ‖radialCompressionFDeriv2 R₀ xStar e₀‖ *
          ‖gradient (hardChain 1) yVec‖ := by
        have hop := (radialCompressionFDeriv2 R₀ xStar e₀).le_opNorm
          (Matrix.stiefelVec U₁ (gradient (hardChain 1) yVec))
        rwa [Matrix.norm_stiefelVec] at hop
      have h2b : ‖radialCompressionFDeriv2 R₀ xStar e₀‖ ≤ 3 / R₀ := by
        have hop := (radialCompressionFDeriv2 R₀ xStar).le_opNorm e₀
        rw [he₀_norm, mul_one] at hop
        exact hop.trans (norm_radialCompressionFDeriv2_le hR₀_pos xStar)
      have h3 : (3 / R₀) * 9 = 27 / 1000 * μ₀ := by
        change (3 / globalHardRadius 1 μ₀) * 9 = 27 / 1000 * μ₀
        rw [globalHardRadius_def, Nat.cast_one, Real.sqrt_one]; field_simp [hμ_pos.ne']; ring
      linarith [h2a.trans (mul_le_mul h2b hg9 (norm_nonneg _) (by positivity))]
    have hα3_gt : (99 / 100 : ℝ) < αS ^ 3 :=
      lt_trans (by norm_num : (99 / 100 : ℝ) < (999 / 1000) ^ 3)
        (pow_lt_pow_left₀ hαS_gt (by norm_num) (by norm_num))
    have hmain_gt : (524 / 100) * μ₀ < 2 * αS ^ 3 * Real.tanh yS * (μ₀ * tStar) := by
      have h1 : (297 / 170 : ℝ) < 2 * αS ^ 3 * Real.tanh yS := by
        linarith [mul_lt_mul'' hα3_gt htanh_gt (by norm_num) (by norm_num)]
      linarith [mul_lt_mul_of_pos_right h1 (by positivity : 0 < 3 * μ₀),
        mul_le_mul_of_nonneg_left (by nlinarith [htStar_mem.1] : 3 * μ₀ ≤ μ₀ * tStar)
          (by linarith : 0 ≤ 2 * αS ^ 3 * Real.tanh yS)]
    have hval0 : 6 * μ₀ < (fderiv ℝ (gradient (globalHard U₁ μ₀)) xStar e₀) 0 := by
      have happly0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hfderiv_eq
      simp only [PiLp.add_apply, PiLp.smul_apply, e₀, PiLp.single_apply, ↓reduceIte,
        smul_eq_mul, mul_one] at happly0
      change (fderiv ℝ (gradient (globalHard U₁ μ₀)) xStar e₀) 0 =
        (radialCompressionFDeriv R₀ xStar (Matrix.stiefelVec U₁
          (fderiv ℝ (gradient (hardChain 1)) yVec
            (Matrix.stiefelTransposeVec U₁ (radialCompressionFDeriv R₀ xStar e₀))))) 0 +
          errVec 0 + μ₀ at happly0
      rw [happly0, ht1_eq]; linarith [(abs_le.mp herr_le).1]
    have hle_vec : (fderiv ℝ (gradient (globalHard U₁ μ₀)) xStar e₀) 0 ≤
        ‖fderiv ℝ (gradient (globalHard U₁ μ₀)) xStar e₀‖ :=
      (le_abs_self _).trans (by
        simpa only [Real.norm_eq_abs] using
          PiLp.norm_apply_le (fderiv ℝ (gradient (globalHard U₁ μ₀)) xStar e₀) 0)
    have hle_op : ‖fderiv ℝ (gradient (globalHard U₁ μ₀)) xStar e₀‖ ≤
        ‖fderiv ℝ (gradient (globalHard U₁ μ₀)) xStar‖ := by
      simpa [he₀_norm] using (fderiv ℝ (gradient (globalHard U₁ μ₀)) xStar).le_opNorm e₀
    linarith
  have hnec := norm_fderiv_gradient_le_of_isLocalL0L1Smooth hsmooth
    ((contDiff_one_gradient_globalHard U₁ le_rfl hμ_pos).differentiable one_ne_zero xStar)
  have hlog_eq : Real.log (1 / μ₀) = 6 := by
    dsimp only [μ₀]; rw [one_div, ← Real.exp_neg, neg_neg, Real.log_exp]
  rw [hgrad_zero, norm_zero, mul_zero, add_zero, hlog_eq] at hnec
  linarith

/-- Genuine-carrier counterexample showing that there exist $U \in \mathrm{St}(1, 1)$ and
$\mu \in (0, 10^{-2}]$ such that `globalHard U μ` is not locally $(\mu \log(1 / \mu), L_1)$-smooth
for any $L_1 \in \mathbb{R}$. -/
theorem exists_globalHard_not_isLocalL0L1Smooth_mu_log :
    ∃ (U : Matrix.Stiefel 1 1) (μ : ℝ),
      0 < μ ∧ μ ≤ 1 / 100 ∧
      ∀ L₁ : ℝ, ¬ IsLocalL0L1Smooth (μ * Real.log (1 / μ)) L₁ (globalHard U μ) :=
  ⟨Matrix.Stiefel.mkOfTransposeMulSelf (U := (1 : Matrix (Fin 1) (Fin 1) ℝ)) (by simp),
    Real.exp (-6), not_isLocalL0L1Smooth_mu_log_globalHard_exp_neg_six⟩

/-- Specialization of `not_isLocalL0L1Smooth_mu_log_globalHard_exp_neg_six` at $L_1 = 300$. -/
theorem not_isLocalL0L1Smooth_three_hundred_globalHard :
    ¬ IsLocalL0L1Smooth (Real.exp (-6) * Real.log (1 / Real.exp (-6))) 300
      (globalHard
        (Matrix.Stiefel.mkOfTransposeMulSelf (U := (1 : Matrix (Fin 1) (Fin 1) ℝ)) (by simp))
        (Real.exp (-6))) :=
  not_isLocalL0L1Smooth_mu_log_globalHard_exp_neg_six.2.2 300

/-! ### 5. Parametric scaling `scaledHard` and calibrated $(L_0, L_1)$ and $(L_0, 0)$ instances -/

/-- General rescaled hard objective $f_U(x) = a H_{U,\mu}(x / b)$ on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def scaledHard {d T : ℕ} (a b μ : ℝ) (U : Matrix.Stiefel d T)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ := a * globalHard U μ (b⁻¹ • x)

/-- Unapplied definitional unfolding of `scaledHard`. -/
theorem scaledHard_def {d T : ℕ} (a b μ : ℝ) (U : Matrix.Stiefel d T) :
    scaledHard a b μ U = fun x ↦ a * globalHard U μ (b⁻¹ • x) := by rfl

/-- Pointwise evaluation of `scaledHard`. -/
@[simp, grind =]
theorem scaledHard_apply {d T : ℕ} (a b μ : ℝ) (U : Matrix.Stiefel d T)
    (x : EuclideanSpace ℝ (Fin d)) :
    scaledHard a b μ U x = a * globalHard U μ (b⁻¹ • x) := by rfl

/-- Twice continuous differentiability ($C^2$) of `scaledHard a b μ U` for `1 ≤ T` and `0 < μ`. -/
theorem contDiff_scaledHard {d T : ℕ} (a b : ℝ) {μ : ℝ} (U : Matrix.Stiefel d T)
    (hT : 1 ≤ T) (hμ : 0 < μ) : ContDiff ℝ 2 (scaledHard a b μ U) := by
  rw [scaledHard_def]
  exact contDiff_const.mul ((contDiff_globalHard U hT hμ).comp (contDiff_id.const_smul b⁻¹))

/-- Everywhere differentiability of `scaledHard a b μ U` for `1 ≤ T` and `0 < μ`. -/
theorem differentiable_scaledHard {d T : ℕ} (a b : ℝ) {μ : ℝ} (U : Matrix.Stiefel d T)
    (hT : 1 ≤ T) (hμ : 0 < μ) : Differentiable ℝ (scaledHard a b μ U) :=
  ((contDiff_scaledHard a b U hT hμ).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiable
    one_ne_zero

/-- Explicit gradient scaling formula
`gradient (scaledHard a b μ U) x = (a / b) • gradient (globalHard U μ) (b⁻¹ • x)`. -/
theorem gradient_scaledHard_eq {d T : ℕ} (a b : ℝ) {μ : ℝ} (U : Matrix.Stiefel d T)
    (hT : 1 ≤ T) (hμ : 0 < μ) (x : EuclideanSpace ℝ (Fin d)) :
    gradient (scaledHard a b μ U) x = (a / b) • gradient (globalHard U μ) (b⁻¹ • x) := by
  suffices HasGradientAt (scaledHard a b μ U)
      ((a / b) • gradient (globalHard U μ) (b⁻¹ • x)) x from this.gradient
  rw [hasGradientAt_iff_hasFDerivAt, scaledHard_def]
  refine (((differentiable_globalHard U hT hμ (b⁻¹ • x)).hasGradientAt.hasFDerivAt.comp
    x ((hasFDerivAt_id x).const_smul b⁻¹)).const_mul a).congr_fderiv ?_
  ext h
  simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    InnerProductSpace.toDual_apply_apply, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, smul_eq_mul, div_eq_mul_inv]; ring

/-- Explicit Hessian scaling formula
`fderiv ℝ (gradient (scaledHard a b μ U)) x =
  (a / b ^ 2) • fderiv ℝ (gradient (globalHard U μ)) (b⁻¹ • x)`. -/
theorem fderiv_gradient_scaledHard_eq {d T : ℕ} (a b : ℝ) {μ : ℝ} (U : Matrix.Stiefel d T)
    (hT : 1 ≤ T) (hμ : 0 < μ) (x : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (gradient (scaledHard a b μ U)) x =
      (a / b ^ 2) • fderiv ℝ (gradient (globalHard U μ)) (b⁻¹ • x) := by
  rw [funext (gradient_scaledHard_eq a b U hT hμ)]
  have hg_diff : DifferentiableAt ℝ (gradient (globalHard U μ)) (b⁻¹ • x) :=
    (contDiff_one_gradient_globalHard U hT hμ).differentiable one_ne_zero (b⁻¹ • x)
  have hfd : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦
      (a / b) • gradient (globalHard U μ) (b⁻¹ • z))
      ((a / b) • ((fderiv ℝ (gradient (globalHard U μ)) (b⁻¹ • x)).comp
        (b⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))))) x :=
    (hg_diff.hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul b⁻¹)).const_smul (a / b)
  rw [hfd.fderiv]
  refine ContinuousLinearMap.ext fun h ↦ ?_
  simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    map_smul, smul_smul, div_eq_mul_inv, sq, mul_inv_rev]
  congr 1; ring

/-- Joint continuity of `(U, x) ↦ gradient (scaledHard a b μ U) x` on
`Matrix.Stiefel d T × EuclideanSpace ℝ (Fin d)` for `1 ≤ T` and `0 < μ`. -/
theorem continuous_uncurry_gradient_scaledHard {d T : ℕ} (a b : ℝ) {μ : ℝ}
    (hT : 1 ≤ T) (hμ : 0 < μ) :
    Continuous (fun p : Matrix.Stiefel d T × EuclideanSpace ℝ (Fin d) ↦
      gradient (scaledHard a b μ p.1) p.2) := by
  rw [funext fun p : Matrix.Stiefel d T × EuclideanSpace ℝ (Fin d) ↦
    gradient_scaledHard_eq a b p.1 hT hμ p.2]
  exact (continuous_const (y := a / b)).smul ((continuous_uncurry_gradient_globalHard hT hμ).comp
    (continuous_fst.prodMk ((continuous_const (y := b⁻¹)).smul continuous_snd)))

/-- `Set.range (scaledHard a b μ U)` is bounded below whenever `0 ≤ a` and `0 ≤ μ`. -/
theorem bddBelow_range_scaledHard {d T : ℕ} {a : ℝ} (b : ℝ) {μ : ℝ} (U : Matrix.Stiefel d T)
    (ha : 0 ≤ a) (hμ : 0 ≤ μ) : BddBelow (Set.range (scaledHard a b μ U)) := by
  obtain ⟨m, hm⟩ := bddBelow_range_globalHard U hμ
  exact ⟨a * m, fun _ ⟨x, hx⟩ ↦ hx ▸ mul_le_mul_of_nonneg_left (hm ⟨b⁻¹ • x, rfl⟩) ha⟩

/-- Initial optimality gap bound
`scaledHard a b μ U 0 - sInf (Set.range (scaledHard a b μ U)) ≤ 2 * a * T` for `1 ≤ T`,
`0 ≤ a`, and `0 ≤ μ`. -/
theorem scaledHard_zero_sub_sInf_le {d T : ℕ} {a : ℝ} (b : ℝ) {μ : ℝ} (U : Matrix.Stiefel d T)
    (hT : 1 ≤ T) (ha : 0 ≤ a) (hμ : 0 ≤ μ) :
    scaledHard a b μ U 0 - sInf (Set.range (scaledHard a b μ U)) ≤ 2 * a * (T : ℝ) := by
  have hsub : ∀ x : EuclideanSpace ℝ (Fin d),
      scaledHard a b μ U 0 - scaledHard a b μ U x ≤ 2 * a * (T : ℝ) := fun x ↦ by
    simp only [scaledHard_apply, smul_zero]
    linarith [mul_le_mul_of_nonneg_left (globalHard_zero_sub_le U hT hμ (b⁻¹ • x)) ha]
  linarith [le_csInf (Set.range_nonempty (scaledHard a b μ U)) fun _ ⟨x, hx⟩ ↦
    show scaledHard a b μ U 0 - 2 * a * (T : ℝ) ≤ _ by linarith [hx, hsub x]]

/-- Unfinished-coordinate gradient lower bound `a / (4 * b) ≤ ‖gradient (scaledHard a b μ U) x‖`
for `1 ≤ T`, `0 ≤ a`, `0 < b`, and `0 < μ ≤ 1 / 100`. -/
theorem norm_gradient_scaledHard_ge {d T : ℕ} {a b μ : ℝ} (U : Matrix.Stiefel d T)
    (hT : 1 ≤ T) (ha : 0 ≤ a) (hb : 0 < b) (hμ₀ : 0 < μ) (hμ₁ : μ ≤ 1 / 100)
    {x : EuclideanSpace ℝ (Fin d)}
    (hx : ∃ i : Fin T,
      |Matrix.stiefelTransposeVec U (radialCompression (globalHardRadius T μ) (b⁻¹ • x)) i| ≤ 1) :
    a / (4 * b) ≤ ‖gradient (scaledHard a b μ U) x‖ := by
  rw [gradient_scaledHard_eq a b U hT hμ₀ x, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg ha hb.le)]
  linarith [mul_le_mul_of_nonneg_left (one_quarter_le_norm_gradient_globalHard U hT hμ₀ hμ₁ hx)
    (div_nonneg ha hb.le), show a / b * (1 / 4) = a / (4 * b) by ring]

/-- Unfinished-coordinate gradient lower bound `4 * ε ≤ ‖gradient (scaledHard a b μ U) x‖` when
`a / b = 16 * ε`. -/
theorem four_mul_le_norm_gradient_scaledHard {d T : ℕ} {a b μ ε : ℝ} (U : Matrix.Stiefel d T)
    (hT : 1 ≤ T) (ha : 0 ≤ a) (hb : 0 < b) (hμ₀ : 0 < μ) (hμ₁ : μ ≤ 1 / 100)
    (hab : a / b = 16 * ε) {x : EuclideanSpace ℝ (Fin d)}
    (hx : ∃ i : Fin T,
      |Matrix.stiefelTransposeVec U (radialCompression (globalHardRadius T μ) (b⁻¹ • x)) i| ≤ 1) :
    4 * ε ≤ ‖gradient (scaledHard a b μ U) x‖ := by
  linarith [norm_gradient_scaledHard_ge U hT ha hb hμ₀ hμ₁ hx,
    show a / (4 * b) = 4 * ε by calc a / (4 * b) = (a / b) / 4 := by ring
      _ = 4 * ε := by rw [hab]; ring]

/-! ### 6. Calibration for $(L_0, L_1)$-smoothness (`hardScaledObj`) -/

/-- Auxiliary parameter $\delta_0 = \min(1 / 100, L_0 / (16 L_1 \varepsilon))$ for $(L_0, L_1)$
hard-instance scaling. -/
noncomputable def hardDelta0 (L₀ L₁ ε : ℝ) : ℝ := min (1 / 100) (L₀ / (16 * L₁ * ε))

/-- Definitional unfolding of `hardDelta0`. -/
theorem hardDelta0_def (L₀ L₁ ε : ℝ) :
    hardDelta0 L₀ L₁ ε = min (1 / 100) (L₀ / (16 * L₁ * ε)) := by rfl

/-- Regularization parameter $\mu = \delta_0 / (4 \log(e / \delta_0))$ for $(L_0, L_1)$
hard-instance scaling. -/
noncomputable def hardMu (L₀ L₁ ε : ℝ) : ℝ :=
  hardDelta0 L₀ L₁ ε / (4 * Real.log (Real.exp 1 / hardDelta0 L₀ L₁ ε))

/-- Definitional unfolding of `hardMu`. -/
theorem hardMu_def (L₀ L₁ ε : ℝ) :
    hardMu L₀ L₁ ε = hardDelta0 L₀ L₁ ε / (4 * Real.log (Real.exp 1 / hardDelta0 L₀ L₁ ε)) := by rfl

/-- Value scaling factor $a = 7680 \varepsilon / L_1$ for $(L_0, L_1)$ hard-instance scaling. -/
noncomputable def hardScaleA (L₁ ε : ℝ) : ℝ := 7680 * ε / L₁

/-- Definitional unfolding of `hardScaleA`. -/
theorem hardScaleA_def (L₁ ε : ℝ) : hardScaleA L₁ ε = 7680 * ε / L₁ := by rfl

/-- Domain scaling factor $b = 480 / L_1$ for $(L_0, L_1)$ hard-instance scaling. -/
noncomputable def hardScaleB (L₁ : ℝ) : ℝ := 480 / L₁

/-- Definitional unfolding of `hardScaleB`. -/
theorem hardScaleB_def (L₁ : ℝ) : hardScaleB L₁ = 480 / L₁ := by rfl

/-- Calibrated $(L_0, L_1)$-smooth hard objective $f_U(x) = a H_{U,\mu}(x / b)$ on
`EuclideanSpace ℝ (Fin d)`. -/
noncomputable def hardScaledObj {d T : ℕ} (L₀ L₁ ε : ℝ) (U : Matrix.Stiefel d T) :
    EuclideanSpace ℝ (Fin d) → ℝ :=
  scaledHard (hardScaleA L₁ ε) (hardScaleB L₁) (hardMu L₀ L₁ ε) U

/-- Unapplied definitional unfolding of `hardScaledObj`. -/
theorem hardScaledObj_def {d T : ℕ} (L₀ L₁ ε : ℝ) (U : Matrix.Stiefel d T) :
    hardScaledObj L₀ L₁ ε U =
      scaledHard (hardScaleA L₁ ε) (hardScaleB L₁) (hardMu L₀ L₁ ε) U := by rfl

/-- Pointwise evaluation of `hardScaledObj`. -/
@[simp, grind =]
theorem hardScaledObj_apply {d T : ℕ} (L₀ L₁ ε : ℝ) (U : Matrix.Stiefel d T)
    (x : EuclideanSpace ℝ (Fin d)) :
    hardScaledObj L₀ L₁ ε U x =
      hardScaleA L₁ ε * globalHard U (hardMu L₀ L₁ ε) ((hardScaleB L₁)⁻¹ • x) := by rfl

/-- Strict positivity of `hardDelta0 L₀ L₁ ε` for `0 < L₀`, `0 < L₁`, and `0 < ε`. -/
theorem hardDelta0_pos {L₀ L₁ ε : ℝ} (hL₀ : 0 < L₀) (hL₁ : 0 < L₁) (hε : 0 < ε) :
    0 < hardDelta0 L₀ L₁ ε := lt_min (by norm_num) (by positivity)

/-- Upper bound `hardDelta0 L₀ L₁ ε ≤ 1 / 100`. -/
theorem hardDelta0_le_one_hundredth (L₀ L₁ ε : ℝ) : hardDelta0 L₀ L₁ ε ≤ 1 / 100 := min_le_left _ _

private lemma one_lt_log_exp_one_div_hardDelta0 {L₀ L₁ ε : ℝ} (hL₀ : 0 < L₀) (hL₁ : 0 < L₁)
    (hε : 0 < ε) : 1 < Real.log (Real.exp 1 / hardDelta0 L₀ L₁ ε) := by
  have hδ_pos := hardDelta0_pos hL₀ hL₁ hε
  have hδ_le := hardDelta0_le_one_hundredth L₀ L₁ ε
  exact (Real.log_exp 1).symm.trans_lt (Real.log_lt_log (Real.exp_pos 1)
    ((lt_div_iff₀ hδ_pos).mpr (by nlinarith [Real.exp_pos 1])))

/-- Strict positivity of `hardMu L₀ L₁ ε` for `0 < L₀`, `0 < L₁`, and `0 < ε`. -/
theorem hardMu_pos {L₀ L₁ ε : ℝ} (hL₀ : 0 < L₀) (hL₁ : 0 < L₁) (hε : 0 < ε) :
    0 < hardMu L₀ L₁ ε := by
  rw [hardMu_def]
  have := hardDelta0_pos hL₀ hL₁ hε; have := one_lt_log_exp_one_div_hardDelta0 hL₀ hL₁ hε
  positivity

/-- Upper bound `hardMu L₀ L₁ ε ≤ 1 / 100` for `0 < L₀`, `0 < L₁`, and `0 < ε`. -/
theorem hardMu_le_one_hundredth {L₀ L₁ ε : ℝ} (hL₀ : 0 < L₀) (hL₁ : 0 < L₁) (hε : 0 < ε) :
    hardMu L₀ L₁ ε ≤ 1 / 100 := by
  rw [hardMu_def]
  have hL := one_lt_log_exp_one_div_hardDelta0 hL₀ hL₁ hε
  exact (div_le_self (hardDelta0_pos hL₀ hL₁ hε).le (by linarith)).trans
    (hardDelta0_le_one_hundredth L₀ L₁ ε)

/-- Logarithmic product bound
`hardMu L₀ L₁ ε * Real.log (1 / hardMu L₀ L₁ ε) ≤ hardDelta0 L₀ L₁ ε / 2` and
`hardMu L₀ L₁ ε * Real.log (1 / hardMu L₀ L₁ ε) ≤ L₀ / (32 * L₁ * ε)` for `0 < L₀`, `0 < L₁`,
and `0 < ε`. -/
theorem hardMu_mul_log_inv_le {L₀ L₁ ε : ℝ} (hL₀ : 0 < L₀) (hL₁ : 0 < L₁) (hε : 0 < ε) :
    hardMu L₀ L₁ ε * Real.log (1 / hardMu L₀ L₁ ε) ≤ hardDelta0 L₀ L₁ ε / 2 ∧
      hardMu L₀ L₁ ε * Real.log (1 / hardMu L₀ L₁ ε) ≤ L₀ / (32 * L₁ * ε) := by
  set δ₀ := hardDelta0 L₀ L₁ ε
  set L := Real.log (Real.exp 1 / δ₀)
  have hδ_pos := hardDelta0_pos hL₀ hL₁ hε
  have hL_pos : 0 < L := lt_trans zero_lt_one (one_lt_log_exp_one_div_hardDelta0 hL₀ hL₁ hε)
  have hL_eq : L = 1 + Real.log (1 / δ₀) := by
    dsimp only [L]
    rw [Real.log_div (Real.exp_pos 1).ne' hδ_pos.ne', Real.log_exp, one_div, Real.log_inv]; ring
  have hlog4_lt2 : Real.log 4 < 2 := by
    have he1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have he2 : (4 : ℝ) < Real.exp 2 := by
      rw [show Real.exp 2 = (Real.exp 1) ^ 2 by simp [← Real.exp_nat_mul]]
      exact lt_of_le_of_lt (by norm_num) (pow_lt_pow_left₀ he1 (by norm_num) (by norm_num))
    exact (Real.log_lt_log (by norm_num) he2).trans_eq (Real.log_exp 2)
  have h1μ_eq : 1 / hardMu L₀ L₁ ε = (1 / δ₀) * (4 * L) := by
    rw [hardMu_def]; dsimp only [δ₀, L]; field_simp [hδ_pos.ne', hL_pos.ne']
  have hlog_inv : Real.log (1 / hardMu L₀ L₁ ε) ≤ 2 * L := by
    rw [h1μ_eq, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) hL_pos.ne']
    linarith [Real.log_le_sub_one_of_pos hL_pos]
  have hfirst : hardMu L₀ L₁ ε * Real.log (1 / hardMu L₀ L₁ ε) ≤ δ₀ / 2 :=
    (mul_le_mul_of_nonneg_left hlog_inv (hardMu_pos hL₀ hL₁ hε).le).trans_eq
      (by rw [hardMu_def]; change (δ₀ / (4 * L)) * (2 * L) = δ₀ / 2; field_simp [hL_pos.ne']; ring)
  exact ⟨hfirst, hfirst.trans ((div_le_div_of_nonneg_right (min_le_right _ _)
    (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring))⟩

/-- Strict positivity of `hardScaleA L₁ ε` for `0 < L₁` and `0 < ε`. -/
theorem hardScaleA_pos {L₁ ε : ℝ} (hL₁ : 0 < L₁) (hε : 0 < ε) : 0 < hardScaleA L₁ ε := by
  rw [hardScaleA_def]; positivity

/-- Strict positivity of `hardScaleB L₁` for `0 < L₁`. -/
theorem hardScaleB_pos {L₁ : ℝ} (hL₁ : 0 < L₁) : 0 < hardScaleB L₁ := by
  rw [hardScaleB_def]; positivity

/-- Ratio identity `hardScaleA L₁ ε / hardScaleB L₁ = 16 * ε` for `L₁ ≠ 0`. -/
theorem hardScaleA_div_hardScaleB {L₁ : ℝ} (hL₁ : L₁ ≠ 0) (ε : ℝ) :
    hardScaleA L₁ ε / hardScaleB L₁ = 16 * ε := by
  rw [hardScaleA_def, hardScaleB_def]; field_simp [hL₁]; ring

/-- Local `(L₀, L₁)`-smoothness of `hardScaledObj L₀ L₁ ε U` for `1 ≤ T`, `0 < L₀`, `0 < L₁`,
and `0 < ε`. -/
theorem isLocalL0L1Smooth_hardScaledObj {d T : ℕ} {L₀ L₁ ε : ℝ} (U : Matrix.Stiefel d T)
    (hT : 1 ≤ T) (hL₀ : 0 < L₀) (hL₁ : 0 < L₁) (hε : 0 < ε) :
    IsLocalL0L1Smooth L₀ L₁ (hardScaledObj L₀ L₁ ε U) := by
  have hscaled := (isLocalL0L1Smooth_globalHard U hT (hardMu_pos hL₀ hL₁ hε)
    (hardMu_le_one_hundredth hL₀ hL₁ hε)).scale (hardScaleA_pos hL₁ hε).le (hardScaleB_pos hL₁)
  rw [← scaledHard_def, ← hardScaledObj_def] at hscaled
  refine hscaled.mono ?_ (by rw [hardScaleB_def, div_div_cancel₀ (by norm_num)])
  rw [show hardScaleA L₁ ε * (480 * hardMu L₀ L₁ ε * Real.log (1 / hardMu L₀ L₁ ε)) /
      hardScaleB L₁ ^ 2 = 16 * L₁ * ε * (hardMu L₀ L₁ ε * Real.log (1 / hardMu L₀ L₁ ε)) by
    rw [hardScaleA_def, hardScaleB_def]; field_simp [hL₁.ne']; ring]
  linarith [mul_le_mul_of_nonneg_left (hardMu_mul_log_inv_le hL₀ hL₁ hε).2
    (by positivity : 0 ≤ 16 * L₁ * ε),
    show 16 * L₁ * ε * (L₀ / (32 * L₁ * ε)) = L₀ / 2 by field_simp [hL₁.ne', hε.ne']; ring]

/-- Initial optimality gap bound
`hardScaledObj L₀ L₁ ε U 0 - sInf (Set.range (hardScaledObj L₀ L₁ ε U)) ≤ 2 * hardScaleA L₁ ε * T`
for `1 ≤ T`, `0 < L₀`, `0 < L₁`, and `0 < ε`. -/
theorem hardScaledObj_zero_sub_sInf_le {d T : ℕ} {L₀ L₁ ε : ℝ} (U : Matrix.Stiefel d T)
    (hT : 1 ≤ T) (hL₀ : 0 < L₀) (hL₁ : 0 < L₁) (hε : 0 < ε) :
    hardScaledObj L₀ L₁ ε U 0 - sInf (Set.range (hardScaledObj L₀ L₁ ε U)) ≤
      2 * hardScaleA L₁ ε * (T : ℝ) :=
  scaledHard_zero_sub_sInf_le (hardScaleB L₁) U hT (hardScaleA_pos hL₁ hε).le
    (hardMu_pos hL₀ hL₁ hε).le

/-- Unfinished-coordinate gradient lower bound `4 * ε ≤ ‖gradient (hardScaledObj L₀ L₁ ε U) x‖`
for `1 ≤ T`, `0 < L₀`, `0 < L₁`, and `0 < ε`. -/
theorem four_mul_le_norm_gradient_hardScaledObj {d T : ℕ} {L₀ L₁ ε : ℝ}
    (U : Matrix.Stiefel d T) (hT : 1 ≤ T) (hL₀ : 0 < L₀) (hL₁ : 0 < L₁) (hε : 0 < ε)
    {x : EuclideanSpace ℝ (Fin d)}
    (hx : ∃ i : Fin T,
      |Matrix.stiefelTransposeVec U
        (radialCompression (globalHardRadius T (hardMu L₀ L₁ ε))
          ((hardScaleB L₁)⁻¹ • x)) i| ≤ 1) :
    4 * ε ≤ ‖gradient (hardScaledObj L₀ L₁ ε U) x‖ :=
  four_mul_le_norm_gradient_scaledHard U hT (hardScaleA_pos hL₁ hε).le (hardScaleB_pos hL₁)
    (hardMu_pos hL₀ hL₁ hε) (hardMu_le_one_hundredth hL₀ hL₁ hε)
    (hardScaleA_div_hardScaleB hL₁.ne' ε) hx

/-- Combined $(L_0, L_1)$-smoothness, optimality-gap, and gradient-lower-bound properties of
`hardScaledObj L₀ L₁ ε U` for `1 ≤ T`, `0 < L₀`, `0 < L₁`, and `0 < ε`. -/
theorem hardScaledObj_properties {d T : ℕ} {L₀ L₁ ε : ℝ} (U : Matrix.Stiefel d T)
    (hT : 1 ≤ T) (hL₀ : 0 < L₀) (hL₁ : 0 < L₁) (hε : 0 < ε) :
    IsLocalL0L1Smooth L₀ L₁ (hardScaledObj L₀ L₁ ε U) ∧
    hardScaledObj L₀ L₁ ε U 0 - sInf (Set.range (hardScaledObj L₀ L₁ ε U)) ≤
      2 * hardScaleA L₁ ε * (T : ℝ) ∧
    (∀ x : EuclideanSpace ℝ (Fin d),
      (∃ i : Fin T,
        |Matrix.stiefelTransposeVec U
          (radialCompression (globalHardRadius T (hardMu L₀ L₁ ε))
            ((hardScaleB L₁)⁻¹ • x)) i| ≤ 1) →
      4 * ε ≤ ‖gradient (hardScaledObj L₀ L₁ ε U) x‖) :=
  ⟨isLocalL0L1Smooth_hardScaledObj U hT hL₀ hL₁ hε,
   hardScaledObj_zero_sub_sInf_le U hT hL₀ hL₁ hε,
   fun _ hx ↦ four_mul_le_norm_gradient_hardScaledObj U hT hL₀ hL₁ hε hx⟩

/-- Membership `hardScaledObj L₀ L₁ ε U ∈ funcClass d L₀ L₁ Δ` whenever `1 ≤ T`, `0 < L₀`,
`0 < L₁`, `0 < ε`, and `2 * hardScaleA L₁ ε * T ≤ Δ`. -/
theorem hardScaledObj_mem_funcClass {d T : ℕ} {L₀ L₁ ε Δ : ℝ} (U : Matrix.Stiefel d T)
    (hT : 1 ≤ T) (hL₀ : 0 < L₀) (hL₁ : 0 < L₁) (hε : 0 < ε)
    (hΔ : 2 * hardScaleA L₁ ε * (T : ℝ) ≤ Δ) :
    hardScaledObj L₀ L₁ ε U ∈ funcClass d L₀ L₁ Δ :=
  mem_funcClass_iff.mpr
    ⟨isLocalL0L1Smooth_hardScaledObj U hT hL₀ hL₁ hε,
     bddBelow_range_scaledHard (hardScaleB L₁) U (hardScaleA_pos hL₁ hε).le
       (hardMu_pos hL₀ hL₁ hε).le,
     (hardScaledObj_zero_sub_sInf_le U hT hL₀ hL₁ hε).trans hΔ⟩

/-! ### 7. Calibration for standard $(L_0, 0)$-smoothness (`smoothScaledObj`) -/

/-- Value scaling factor $a = 15104 \varepsilon^2 / L_0$ for $(L_0, 0)$-smooth hard-instance
scaling. -/
noncomputable def smoothScaleA (L₀ ε : ℝ) : ℝ := 15104 * ε ^ 2 / L₀

/-- Definitional unfolding of `smoothScaleA`. -/
theorem smoothScaleA_def (L₀ ε : ℝ) : smoothScaleA L₀ ε = 15104 * ε ^ 2 / L₀ := by rfl

/-- Domain scaling factor $b = 944 \varepsilon / L_0$ for $(L_0, 0)$-smooth hard-instance
scaling. -/
noncomputable def smoothScaleB (L₀ ε : ℝ) : ℝ := 944 * ε / L₀

/-- Definitional unfolding of `smoothScaleB`. -/
theorem smoothScaleB_def (L₀ ε : ℝ) : smoothScaleB L₀ ε = 944 * ε / L₀ := by rfl

/-- Calibrated $(L_0, 0)$-smooth hard objective
$f_U(x) = a H_{U, 1/100}(x / b)$ on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def smoothScaledObj {d T : ℕ} (L₀ ε : ℝ) (U : Matrix.Stiefel d T) :
    EuclideanSpace ℝ (Fin d) → ℝ :=
  scaledHard (smoothScaleA L₀ ε) (smoothScaleB L₀ ε) (1 / 100) U

/-- Unapplied definitional unfolding of `smoothScaledObj`. -/
theorem smoothScaledObj_def {d T : ℕ} (L₀ ε : ℝ) (U : Matrix.Stiefel d T) :
    smoothScaledObj L₀ ε U = scaledHard (smoothScaleA L₀ ε) (smoothScaleB L₀ ε) (1 / 100) U := by
  rfl

/-- Pointwise evaluation of `smoothScaledObj`. -/
@[simp, grind =]
theorem smoothScaledObj_apply {d T : ℕ} (L₀ ε : ℝ) (U : Matrix.Stiefel d T)
    (x : EuclideanSpace ℝ (Fin d)) :
    smoothScaledObj L₀ ε U x =
      smoothScaleA L₀ ε * globalHard U (1 / 100) ((smoothScaleB L₀ ε)⁻¹ • x) := by rfl

/-- Strict positivity of `smoothScaleA L₀ ε` for `0 < L₀` and `0 < ε`. -/
theorem smoothScaleA_pos {L₀ ε : ℝ} (hL₀ : 0 < L₀) (hε : 0 < ε) : 0 < smoothScaleA L₀ ε := by
  rw [smoothScaleA_def]; positivity

/-- Strict positivity of `smoothScaleB L₀ ε` for `0 < L₀` and `0 < ε`. -/
theorem smoothScaleB_pos {L₀ ε : ℝ} (hL₀ : 0 < L₀) (hε : 0 < ε) : 0 < smoothScaleB L₀ ε := by
  rw [smoothScaleB_def]; positivity

/-- Ratio identity `smoothScaleA L₀ ε / smoothScaleB L₀ ε = 16 * ε` for `L₀ ≠ 0` and `ε ≠ 0`. -/
theorem smoothScaleA_div_smoothScaleB {L₀ ε : ℝ} (hL₀ : L₀ ≠ 0) (hε : ε ≠ 0) :
    smoothScaleA L₀ ε / smoothScaleB L₀ ε = 16 * ε := by
  rw [smoothScaleA_def, smoothScaleB_def]; field_simp [hL₀, hε]; ring

/-- Global $(L_0, 0)$-smoothness of `smoothScaledObj L₀ ε U` for `1 ≤ T`, `0 < L₀`, and `0 < ε`. -/
theorem isLocalL0L1Smooth_smoothScaledObj {d T : ℕ} {L₀ ε : ℝ} (U : Matrix.Stiefel d T)
    (hT : 1 ≤ T) (hL₀ : 0 < L₀) (hε : 0 < ε) :
    IsLocalL0L1Smooth L₀ 0 (smoothScaledObj L₀ ε U) := by
  have hscaled := (isLocalL0L1Smooth_fifty_nine_zero_globalHard U hT
    (by norm_num : (0 : ℝ) < 1 / 100) le_rfl).scale (smoothScaleA_pos hL₀ hε).le
    (smoothScaleB_pos hL₀ hε)
  rw [← scaledHard_def, ← smoothScaledObj_def] at hscaled
  refine hscaled.mono ?_ (by simp)
  exact (by rw [smoothScaleA_def, smoothScaleB_def]; field_simp [hL₀.ne', hε.ne']; ring :
    smoothScaleA L₀ ε * 59 / smoothScaleB L₀ ε ^ 2 = L₀).le

/-- Initial optimality gap bound
`smoothScaledObj L₀ ε U 0 - sInf (Set.range (smoothScaledObj L₀ ε U)) ≤ 2 * smoothScaleA L₀ ε * T`
for `1 ≤ T`, `0 < L₀`, and `0 < ε`. -/
theorem smoothScaledObj_zero_sub_sInf_le {d T : ℕ} {L₀ ε : ℝ} (U : Matrix.Stiefel d T)
    (hT : 1 ≤ T) (hL₀ : 0 < L₀) (hε : 0 < ε) :
    smoothScaledObj L₀ ε U 0 - sInf (Set.range (smoothScaledObj L₀ ε U)) ≤
      2 * smoothScaleA L₀ ε * (T : ℝ) :=
  scaledHard_zero_sub_sInf_le (smoothScaleB L₀ ε) U hT (smoothScaleA_pos hL₀ hε).le (by norm_num)

/-- Unfinished-coordinate gradient lower bound `4 * ε ≤ ‖gradient (smoothScaledObj L₀ ε U) x‖`
for `1 ≤ T`, `0 < L₀`, and `0 < ε`. -/
theorem four_mul_le_norm_gradient_smoothScaledObj {d T : ℕ} {L₀ ε : ℝ} (U : Matrix.Stiefel d T)
    (hT : 1 ≤ T) (hL₀ : 0 < L₀) (hε : 0 < ε) {x : EuclideanSpace ℝ (Fin d)}
    (hx : ∃ i : Fin T,
      |Matrix.stiefelTransposeVec U
        (radialCompression (globalHardRadius T (1 / 100))
          ((smoothScaleB L₀ ε)⁻¹ • x)) i| ≤ 1) :
    4 * ε ≤ ‖gradient (smoothScaledObj L₀ ε U) x‖ :=
  four_mul_le_norm_gradient_scaledHard U hT (smoothScaleA_pos hL₀ hε).le
    (smoothScaleB_pos hL₀ hε) (by norm_num) le_rfl
    (smoothScaleA_div_smoothScaleB hL₀.ne' hε.ne') hx

/-- Membership `smoothScaledObj L₀ ε U ∈ funcClass d L₀ L₁ Δ` whenever `1 ≤ T`, `0 < L₀`,
`0 ≤ L₁`, `0 < ε`, and `2 * smoothScaleA L₀ ε * T ≤ Δ`. -/
theorem smoothScaledObj_mem_funcClass {d T : ℕ} {L₀ L₁ ε Δ : ℝ} (U : Matrix.Stiefel d T)
    (hT : 1 ≤ T) (hL₀ : 0 < L₀) (hL₁ : 0 ≤ L₁) (hε : 0 < ε)
    (hΔ : 2 * smoothScaleA L₀ ε * (T : ℝ) ≤ Δ) :
    smoothScaledObj L₀ ε U ∈ funcClass d L₀ L₁ Δ :=
  mem_funcClass_iff.mpr
    ⟨(isLocalL0L1Smooth_smoothScaledObj U hT hL₀ hε).of_zero_right hL₁,
     bddBelow_range_scaledHard (smoothScaleB L₀ ε) U (smoothScaleA_pos hL₀ hε).le (by norm_num),
     (smoothScaledObj_zero_sub_sInf_le U hT hL₀ hε).trans hΔ⟩

end Papers.arxiv_2610_21692
