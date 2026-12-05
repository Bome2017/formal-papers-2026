module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huan Liu, Kaushik Bhattacharya, "Local
   growth laws determine global shape of molluscan shells", arXiv:2604.21988 (v1),
   https://arxiv.org/abs/2604.21988. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_21988.LieGroupGrowth
public import Papers.arxiv_2604_21988.DarbouxSurface

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Necessity of Local Geometric Growth Laws for Conformal Lie Group Shells

This module formalizes the necessity direction of Theorem 1 (`\ref{theorem1}`, `\ref{app:thm}`,
eqs. 24–29) of Huan Liu and Kaushik Bhattacharya, *Local growth laws determine global shape of
molluscan shells* (`arXiv:2604.21988v1`).

## Main declarations

- `lieShellSurface_paramTangent_zero`, `lieShellSurface_paramTangent_one`,
  `lieShellSurface_initial_vel`: coordinate tangents $\partial_t \mathbf{y} = \mathbf{A}\mathbf{y}$,
  $\partial_x \mathbf{y} = \lambda^t \mathbf{R}(t) \mathbf{y}_0'(x)$, and initial velocity
  conditions at $t = 0$ (`\ref{initial_vu}`, eq. 26).
- `lieShellSurface_growthSpeed`, `lieShellSurface_lateralSpeed`, `lieShellSurface_coordAngle`,
  `lieShellSurface_equal_speeds`: exponential speed scaling $v(t,x) = \lambda^t v(0,x)$,
  $u(t,x) = \lambda^t u(0,x)$, time-independence of the coordinate angle $\theta$, and equality
  $u(t,x) = v(t,x)$ under unit-ratio seed parametrization (`\ref{eq:uv}`).
- `lieShellSurface_covariantDeriv_vel`, `lieShellSurface_christoffelSecond_vel`,
  `lieShellSurface_speed_deriv_and_geodesicCurv1`: covariant velocity gradient
  $\nabla \mathbf{v} = \mathbf{P}\mathbf{A}\mathbf{P}$, Christoffel symbols
  $\Gamma^i_{1j} = \log\lambda\,\delta^i_j +
  \langle \mathbf{e}^i, \mathbf{w} \times \mathbf{e}_j \rangle$,
  and eq. 29 (`\ref{governing}`, `\ref{covariant_christoffel}`, `\ref{S20}`).
- `theorem1_necessity`: necessity of the local geometric growth law eq. 25 (`\ref{growth_laws}`).
-/

public section

open Filter InnerProductGeometry Matrix ParametricSurface Set Topology WithLp
open scoped ContDiff EuclideanSpace Matrix Matrix.Norms.Operator RealInnerProductSpace

namespace Papers.arxiv_2604_21988

noncomputable section

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Regularity and coordinate tangents (`\ref{initial_vu}`, eq. 26) -/

section CoordinateTangents

/-- Continuous linear map realizing the Lie algebra generator action
$z \mapsto (\log \lambda) z + w \times z$ on $\mathbb{R}^3$. -/
def growthActCLM (lam : ℝ) (w : ℝ³) : ℝ³ →L[ℝ] ℝ³ :=
  (Real.log lam • (LinearMap.id : ℝ³ →ₗ[ℝ] ℝ³) + crossLinear w).toContinuousLinearMap

/-- Pointwise evaluation of `growthActCLM` agrees with `growthAct`. -/
@[simp]
theorem growthActCLM_apply (lam : ℝ) (w z : ℝ³) :
    growthActCLM lam w z = growthAct lam w z := by
  rw [growthAct_def]; rfl

private def mulVecCLM3 : Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  LinearMap.mkContinuous₂
    { toFun := fun M ↦
        { toFun := fun v ↦ M *ᵥ v
          map_add' := fun u v ↦ Matrix.mulVec_add M u v
          map_smul' := fun c v ↦ by simp [Matrix.mulVec_smul] }
      map_add' := fun M N ↦ by ext v i; simp [Matrix.add_mulVec]
      map_smul' := fun c M ↦ by ext v i; simp [Matrix.smul_mulVec] }
    1
    fun M v ↦ by
      change ‖M *ᵥ v‖ ≤ 1 * ‖M‖ * ‖v‖
      simpa only [one_mul] using Matrix.linfty_opNorm_mulVec M v

private def toLp3CLM : (Fin 3 → ℝ) →L[ℝ] ℝ³ :=
  (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv.toContinuousLinearMap

private def ofLp3CLM : ℝ³ →L[ℝ] (Fin 3 → ℝ) :=
  (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toContinuousLinearEquiv.toContinuousLinearMap

private lemma lieShellSurface_eq_decomp (lam : ℝ) (w : ℝ³) (y0 : ℝ → ℝ³) (q : ℝ²) :
    lieShellSurface lam w y0 q =
      (lam ^ (q 0)) • toLp3CLM (mulVecCLM3 (rotMatrix w (q 0)) (ofLp3CLM (y0 (q 1)))) := by
  rw [lieShellSurface_def, conformalGrowthAct_def, rotAct_apply]; rfl

private lemma hasDerivAt_slice0 (t x : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (toLp 2 ![s, x] : ℝ²)) (EuclideanSpace.single (0 : Fin 2) 1) t := by
  have hfun : (fun s : ℝ ↦ (toLp 2 ![s, x] : ℝ²)) = fun s ↦
      s • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        x • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    funext s; ext i; fin_cases i <;> simp
  rw [hfun]
  simpa using ((hasDerivAt_id t).smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).add_const
    (x • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))

private lemma hasDerivAt_slice1 (t x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ (toLp 2 ![t, y] : ℝ²)) (EuclideanSpace.single (1 : Fin 2) 1) x := by
  have hfun : (fun y : ℝ ↦ (toLp 2 ![t, y] : ℝ²)) = fun y ↦
      t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        y • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    funext y; ext i; fin_cases i <;> simp
  rw [hfun]
  simpa using (((hasDerivAt_id x).smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))).const_add
    (t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)))

private def mulRightCrossCLM (w : ℝ³) :
    Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] Matrix (Fin 3) (Fin 3) ℝ :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ M * crossMatrix w
      map_add' := fun M N ↦ Matrix.add_mul M N (crossMatrix w)
      map_smul' := fun c M ↦ Matrix.smul_mul c M (crossMatrix w) }
    ‖crossMatrix w‖
    fun M ↦ by
      change ‖M * crossMatrix w‖ ≤ ‖crossMatrix w‖ * ‖M‖
      simpa only [mul_comm] using norm_mul_le M (crossMatrix w)

private lemma contDiff_rotMatrix (w : ℝ³) : ContDiff ℝ 2 (rotMatrix w) := by
  have hdiff : Differentiable ℝ (rotMatrix w) :=
    fun s ↦ (hasDerivAt_rotMatrix w s).differentiableAt
  have hderiv_eq : (fun s ↦ mulRightCrossCLM w (rotMatrix w s)) = deriv (rotMatrix w) :=
    funext fun s ↦ ((hasDerivAt_rotMatrix w s).deriv).symm
  have hcd1 : ContDiff ℝ 1 (rotMatrix w) := by
    rw [contDiff_one_iff_deriv]
    exact ⟨hdiff, hderiv_eq ▸ (mulRightCrossCLM w).continuous.comp hdiff.continuous⟩
  change ContDiff ℝ ((1 : ℕ) + 1) (rotMatrix w)
  rw [contDiff_succ_iff_deriv]
  refine ⟨hdiff, fun h ↦ by simp at h, ?_⟩
  exact hderiv_eq ▸ ((mulRightCrossCLM w).contDiff (n := 1)).comp hcd1

/-- Total differentiability of `lieShellSurface lam w y0` at `(t, x)` when `lam > 0` and `y0` is
differentiable at `x`. -/
theorem differentiableAt_lieShellSurface {lam : ℝ} (hlam : 0 < lam) (w : ℝ³)
    {y0 : ℝ → ℝ³} {x : ℝ} (hy0 : DifferentiableAt ℝ y0 x) (t : ℝ) :
    DifferentiableAt ℝ (lieShellSurface lam w y0) (toLp 2 ![t, x]) := by
  let p : ℝ² := toLp 2 ![t, x]
  have hp1 : p 1 = x := by simp [p]
  let proj0 : ℝ² →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let proj1 : ℝ² →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  have hq0 : DifferentiableAt ℝ (fun q : ℝ² ↦ q 0) p := proj0.differentiableAt
  have hq1 : DifferentiableAt ℝ (fun q : ℝ² ↦ q 1) p := proj1.differentiableAt
  have hrpow : DifferentiableAt ℝ (fun q : ℝ² ↦ lam ^ (q 0)) p :=
    ((Real.hasStrictDerivAt_const_rpow hlam (p 0)).hasDerivAt.differentiableAt).comp p hq0
  have hrot : DifferentiableAt ℝ (fun q : ℝ² ↦ rotMatrix w (q 0)) p :=
    (hasDerivAt_rotMatrix w (p 0)).differentiableAt.comp p hq0
  have hy_comp : DifferentiableAt ℝ (fun q : ℝ² ↦ ofLp3CLM (y0 (q 1))) p := by
    have hy_at : DifferentiableAt ℝ y0 (p 1) := by rwa [hp1]
    exact ofLp3CLM.differentiableAt.comp p (hy_at.comp p hq1)
  have hbilin : DifferentiableAt ℝ
      (fun q : ℝ² ↦ mulVecCLM3 (rotMatrix w (q 0)) (ofLp3CLM (y0 (q 1)))) p := by
    change DifferentiableAt ℝ
      ((fun x : Matrix (Fin 3) (Fin 3) ℝ × (Fin 3 → ℝ) ↦ mulVecCLM3 x.1 x.2) ∘
        fun q : ℝ² ↦ (rotMatrix w (q 0), ofLp3CLM (y0 (q 1)))) p
    exact (mulVecCLM3.isBoundedBilinearMap.differentiableAt
      (p := (rotMatrix w (p 0), ofLp3CLM (y0 (p 1))))).comp p (hrot.prodMk hy_comp)
  have hfun : lieShellSurface lam w y0 = fun q : ℝ² ↦
      (lam ^ (q 0)) • toLp3CLM (mulVecCLM3 (rotMatrix w (q 0)) (ofLp3CLM (y0 (q 1)))) :=
    funext (lieShellSurface_eq_decomp lam w y0)
  rw [hfun]
  exact hrpow.smul (toLp3CLM.differentiableAt.comp p hbilin)

/-- `C²` smoothness of `lieShellSurface lam w y0` when `lam > 0` and `y0` is `C²`. -/
theorem contDiff_lieShellSurface {lam : ℝ} (hlam : 0 < lam) (w : ℝ³)
    {y0 : ℝ → ℝ³} (hy0 : ContDiff ℝ 2 y0) :
    ContDiff ℝ 2 (lieShellSurface lam w y0) := by
  let proj0 : ℝ² →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let proj1 : ℝ² →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  have hq0 : ContDiff ℝ 2 (fun q : ℝ² ↦ q 0) := proj0.contDiff
  have hq1 : ContDiff ℝ 2 (fun q : ℝ² ↦ q 1) := proj1.contDiff
  have hrpow : ContDiff ℝ 2 (fun q : ℝ² ↦ lam ^ (q 0)) := by
    simp_rw [Real.rpow_def_of_pos hlam]
    exact (Real.contDiff_exp.of_le le_top).comp (contDiff_const.mul hq0)
  have hrot : ContDiff ℝ 2 (fun q : ℝ² ↦ rotMatrix w (q 0)) :=
    (contDiff_rotMatrix w).comp hq0
  have hy_comp : ContDiff ℝ 2 (fun q : ℝ² ↦ ofLp3CLM (y0 (q 1))) :=
    ofLp3CLM.contDiff.comp (hy0.comp hq1)
  have hbilin : ContDiff ℝ 2
      (fun q : ℝ² ↦ mulVecCLM3 (rotMatrix w (q 0)) (ofLp3CLM (y0 (q 1)))) :=
    mulVecCLM3.isBoundedBilinearMap.contDiff.comp (hrot.prodMk hy_comp)
  have hfun : lieShellSurface lam w y0 = fun q : ℝ² ↦
      (lam ^ (q 0)) • toLp3CLM (mulVecCLM3 (rotMatrix w (q 0)) (ofLp3CLM (y0 (q 1)))) :=
    funext (lieShellSurface_eq_decomp lam w y0)
  rw [hfun]
  exact hrpow.smul (toLp3CLM.contDiff.comp hbilin)

/-- Growth velocity tangent vector $\mathbf{e}_1 = \partial_t \mathbf{y}(t, x) =
\mathbf{A}\mathbf{y}(t, x)$. -/
theorem lieShellSurface_paramTangent_zero {lam : ℝ} (hlam : 0 < lam) (w : ℝ³)
    {y0 : ℝ → ℝ³} {x : ℝ} (hy0 : DifferentiableAt ℝ y0 x) (t : ℝ) :
    paramTangent (lieShellSurface lam w y0) (toLp 2 ![t, x]) 0 =
      growthAct lam w (lieShellSurface lam w y0 (toLp 2 ![t, x])) := by
  have hdiff := differentiableAt_lieShellSurface hlam w hy0 t
  have hcomp := hdiff.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_slice0 t x)
  exact hcomp.unique (hasDerivAt_lieShellSurface_fst hlam w y0 t x)

/-- Lateral tangent vector $\mathbf{e}_2 = \partial_x \mathbf{y}(t, x) =
\lambda^t \mathbf{R}(t) \mathbf{y}_0'(x)$. -/
theorem lieShellSurface_paramTangent_one {lam : ℝ} (hlam : 0 < lam) (w : ℝ³)
    {y0 : ℝ → ℝ³} {y0' : ℝ³} {x : ℝ} (hy0 : HasDerivAt y0 y0' x) (t : ℝ) :
    paramTangent (lieShellSurface lam w y0) (toLp 2 ![t, x]) 1 =
      conformalGrowthAct lam w t y0' := by
  have hdiff := differentiableAt_lieShellSurface hlam w hy0.differentiableAt t
  have hcomp := hdiff.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_slice1 t x)
  exact hcomp.unique (hasDerivAt_lieShellSurface_snd lam w hy0 t)

/-- Lateral tangent vector expressed in terms of `deriv y0 x`. -/
theorem lieShellSurface_paramTangent_one_deriv {lam : ℝ} (hlam : 0 < lam) (w : ℝ³)
    {y0 : ℝ → ℝ³} {x : ℝ} (hy0 : DifferentiableAt ℝ y0 x) (t : ℝ) :
    paramTangent (lieShellSurface lam w y0) (toLp 2 ![t, x]) 1 =
      conformalGrowthAct lam w t (deriv y0 x) :=
  lieShellSurface_paramTangent_one hlam w hy0.hasDerivAt t

/-- Initial velocity conditions at $t = 0$ (`\ref{initial_vu}`, eq. 26):
$\mathbf{v}_0 = (\log\lambda\,\mathbf{I} + \mathbf{W})\mathbf{y}_0(x)$ and
$\mathbf{u}_0 = \mathbf{y}_{0,x}(x)$. -/
theorem lieShellSurface_initial_vel {lam : ℝ} (hlam : 0 < lam) (w : ℝ³)
    {y0 : ℝ → ℝ³} {x : ℝ} (hy0 : DifferentiableAt ℝ y0 x) :
    paramTangent (lieShellSurface lam w y0) (toLp 2 ![0, x]) 0 = growthAct lam w (y0 x) ∧
      paramTangent (lieShellSurface lam w y0) (toLp 2 ![0, x]) 1 = deriv y0 x := by
  refine ⟨?_, ?_⟩
  · rw [lieShellSurface_paramTangent_zero hlam w hy0 0, lieShellSurface_zero]
  · rw [lieShellSurface_paramTangent_one_deriv hlam w hy0 0, conformalGrowthAct_zero]

/-- Commutation $\mathbf{A}(\lambda^t \mathbf{R}(t) z) = \lambda^t \mathbf{R}(t)(\mathbf{A} z)$
of the Lie algebra generator with the conformal group action. -/
theorem growthAct_conformalGrowthAct_comm (lam : ℝ) (w : ℝ³) (t : ℝ) (z : ℝ³) :
    growthAct lam w (conformalGrowthAct lam w t z) =
      conformalGrowthAct lam w t (growthAct lam w z) := by
  have hrot_cross : crossLinear w (rotAct w t z) = rotAct w t (crossLinear w z) := by
    ext i
    have hmat : crossMatrix w * rotMatrix w t = rotMatrix w t * crossMatrix w :=
      ((rotMatrix_commute_crossMatrix w t).eq).symm
    have hm := congrFun (congrArg (fun M ↦ M *ᵥ ofLp z) hmat) i
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at hm
    have h1 := congrFun (crossMatrix_mulVec_ofLp w (rotAct w t z)) i
    have h2 := congrArg (fun u : Fin 3 → ℝ ↦ (rotMatrix w t *ᵥ u) i) (crossMatrix_mulVec_ofLp w z)
    rw [ofLp_rotAct] at h1
    rw [ofLp_rotAct, ← h1, ← h2]
    exact hm
  rw [growthAct_def, growthAct_def, conformalGrowthAct_def, conformalGrowthAct_def,
    map_add, map_smul, map_smul, smul_add, smul_comm (Real.log lam) (lam ^ t), hrot_cross]

/-- Regularity (`normalCross ≠ 0`) at $t = 0$ propagates to all $t \in \mathbb{R}$. -/
theorem lieShellSurface_normalCross_ne_zero {lam : ℝ} (hlam : 0 < lam) (w : ℝ³)
    {y0 : ℝ → ℝ³} {x : ℝ} (hy0 : DifferentiableAt ℝ y0 x) (t : ℝ)
    (hnc0 : normalCross (lieShellSurface lam w y0) (toLp 2 ![0, x]) ≠ 0) :
    normalCross (lieShellSurface lam w y0) (toLp 2 ![t, x]) ≠ 0 := by
  let σ := lieShellSurface lam w y0
  let p₀ : ℝ² := toLp 2 ![0, x]
  let p : ℝ² := toLp 2 ![t, x]
  let g : ℝ³ →ₗ[ℝ] ℝ³ := (lam ^ t) • (rotAct w t).toLinearMap
  have hginj : Function.Injective g := by
    intro a b hab
    have hlam_ne : lam ^ t ≠ 0 := (Real.rpow_pos_of_pos hlam t).ne'
    exact (rotAct w t).injective (smul_right_injective ℝ³ hlam_ne hab)
  have hmap : ∀ i : Fin 2, paramTangent σ p i = g (paramTangent σ p₀ i) := by
    intro i
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one]
    · rw [lieShellSurface_paramTangent_zero hlam w hy0 t, lieShellSurface_apply,
        (lieShellSurface_initial_vel hlam w hy0).1, growthAct_conformalGrowthAct_comm,
        conformalGrowthAct_def]
      rfl
    · rw [lieShellSurface_paramTangent_one_deriv hlam w hy0 t,
        (lieShellSurface_initial_vel hlam w hy0).2, conformalGrowthAct_def]
      rfl
  have hli0 : LinearIndependent ℝ (paramTangent σ p₀) :=
    (normalCross_ne_zero_iff_linearIndependent σ p₀).mp hnc0
  have hli : LinearIndependent ℝ (paramTangent σ p) := by
    have hfun : paramTangent σ p = g ∘ paramTangent σ p₀ := funext hmap
    rw [hfun]
    exact hli0.map' g (LinearMap.ker_eq_bot.mpr hginj)
  exact (normalCross_ne_zero_iff_linearIndependent σ p).mpr hli

end CoordinateTangents

/-! ### 2. Speed scaling and `t`-independence of `θ` (`shell.tex:794–799`, eq. `\ref{eq:uv}`) -/

section SpeedScalingAndAngle

/-- Exponential scaling $v(t, x) = \lambda^t v(0, x)$ of the growth velocity speed. -/
theorem lieShellSurface_growthSpeed {lam : ℝ} (hlam : 0 < lam) (w : ℝ³)
    {y0 : ℝ → ℝ³} {x : ℝ} (hy0 : DifferentiableAt ℝ y0 x) (t : ℝ) :
    growthSpeed (lieShellSurface lam w y0) (toLp 2 ![t, x]) =
      lam ^ t * growthSpeed (lieShellSurface lam w y0) (toLp 2 ![0, x]) := by
  rw [growthSpeed_def, growthSpeed_def,
    lieShellSurface_paramTangent_zero hlam w hy0 t,
    lieShellSurface_paramTangent_zero hlam w hy0 0,
    lieShellSurface_apply, lieShellSurface_zero,
    growthAct_conformalGrowthAct_comm, norm_conformalGrowthAct hlam]

/-- Exponential scaling $u(t, x) = \lambda^t u(0, x)$ of the lateral dilatation speed. -/
theorem lieShellSurface_lateralSpeed {lam : ℝ} (hlam : 0 < lam) (w : ℝ³)
    {y0 : ℝ → ℝ³} {x : ℝ} (hy0 : DifferentiableAt ℝ y0 x) (t : ℝ) :
    lateralSpeed (lieShellSurface lam w y0) (toLp 2 ![t, x]) =
      lam ^ t * lateralSpeed (lieShellSurface lam w y0) (toLp 2 ![0, x]) := by
  rw [lateralSpeed_def, lateralSpeed_def,
    lieShellSurface_paramTangent_one_deriv hlam w hy0 t,
    lieShellSurface_paramTangent_one_deriv hlam w hy0 0,
    conformalGrowthAct_zero, norm_conformalGrowthAct hlam]

/-- Unit growth direction rotates rigidly:
$\hat{\mathbf{e}}_1(t, x) = \mathbf{R}(t) \hat{\mathbf{e}}_1(0, x)$. -/
theorem lieShellSurface_unitE1 {lam : ℝ} (hlam : 0 < lam) (w : ℝ³)
    {y0 : ℝ → ℝ³} {x : ℝ} (hy0 : DifferentiableAt ℝ y0 x) (t : ℝ) :
    unitE1 (lieShellSurface lam w y0) (toLp 2 ![t, x]) =
      rotAct w t (unitE1 (lieShellSurface lam w y0) (toLp 2 ![0, x])) := by
  have hlam_ne : lam ^ t ≠ 0 := (Real.rpow_pos_of_pos hlam t).ne'
  rw [unitE1_def, unitE1_def, lieShellSurface_growthSpeed hlam w hy0 t,
    lieShellSurface_paramTangent_zero hlam w hy0 t,
    lieShellSurface_paramTangent_zero hlam w hy0 0,
    lieShellSurface_apply, lieShellSurface_zero,
    growthAct_conformalGrowthAct_comm, conformalGrowthAct_def,
    _root_.mul_inv_rev, mul_smul, smul_comm (lam ^ t)⁻¹, map_smul, smul_inv_smul₀ hlam_ne]

/-- Unit lateral tangent rotates rigidly:
$\hat{\mathbf{e}}_2(t, x) = \mathbf{R}(t) \hat{\mathbf{e}}_2(0, x)$. -/
theorem lieShellSurface_unitE2 {lam : ℝ} (hlam : 0 < lam) (w : ℝ³)
    {y0 : ℝ → ℝ³} {x : ℝ} (hy0 : DifferentiableAt ℝ y0 x) (t : ℝ) :
    unitE2 (lieShellSurface lam w y0) (toLp 2 ![t, x]) =
      rotAct w t (unitE2 (lieShellSurface lam w y0) (toLp 2 ![0, x])) := by
  have hlam_ne : lam ^ t ≠ 0 := (Real.rpow_pos_of_pos hlam t).ne'
  rw [unitE2_def, unitE2_def, lieShellSurface_lateralSpeed hlam w hy0 t,
    lieShellSurface_paramTangent_one_deriv hlam w hy0 t,
    lieShellSurface_paramTangent_one_deriv hlam w hy0 0,
    conformalGrowthAct_zero, conformalGrowthAct_def,
    _root_.mul_inv_rev, mul_smul, smul_comm (lam ^ t)⁻¹, map_smul, smul_inv_smul₀ hlam_ne]

/-- Time-independence of the coordinate angle $\theta(t, x) = \theta(0, x)$ (`shell.tex:794`). -/
theorem lieShellSurface_coordAngle {lam : ℝ} (hlam : 0 < lam) (w : ℝ³)
    {y0 : ℝ → ℝ³} {x : ℝ} (hy0 : DifferentiableAt ℝ y0 x) (t : ℝ) :
    coordAngle (lieShellSurface lam w y0) (toLp 2 ![t, x]) =
      coordAngle (lieShellSurface lam w y0) (toLp 2 ![0, x]) := by
  rw [coordAngle_def, coordAngle_def,
    lieShellSurface_unitE1 hlam w hy0 t, lieShellSurface_unitE2 hlam w hy0 t, inner_rotAct]

/-- Vanishing time derivative $\partial_t \theta(t, x) = 0$. -/
theorem hasDerivAt_lieShellSurface_coordAngle_fst {lam : ℝ} (hlam : 0 < lam) (w : ℝ³)
    {y0 : ℝ → ℝ³} {x : ℝ} (hy0 : DifferentiableAt ℝ y0 x) (t : ℝ) :
    HasDerivAt (fun s ↦ coordAngle (lieShellSurface lam w y0) (toLp 2 ![s, x])) 0 t :=
  (hasDerivAt_const t
    (coordAngle (lieShellSurface lam w y0) (toLp 2 ![0, x]))).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦ lieShellSurface_coordAngle hlam w hy0 s)

/-- Preservation of equal speeds $u(t, x) = v(t, x)$ from $t = 0$ to all $t \in \mathbb{R}$
(`\ref{eq:uv}`). -/
theorem lieShellSurface_equal_speeds {lam : ℝ} (hlam : 0 < lam) (w : ℝ³)
    {y0 : ℝ → ℝ³} {x : ℝ} (hy0 : DifferentiableAt ℝ y0 x)
    (h0 : lateralSpeed (lieShellSurface lam w y0) (toLp 2 ![0, x]) =
      growthSpeed (lieShellSurface lam w y0) (toLp 2 ![0, x])) (t : ℝ) :
    lateralSpeed (lieShellSurface lam w y0) (toLp 2 ![t, x]) =
      growthSpeed (lieShellSurface lam w y0) (toLp 2 ![t, x]) := by
  rw [lieShellSurface_lateralSpeed hlam w hy0 t, lieShellSurface_growthSpeed hlam w hy0 t, h0]

end SpeedScalingAndAngle

/-! ### 3. Covariant derivative, Christoffel relations & eq. 29 (`\ref{governing}`, `\ref{S20}`) -/

section CovariantAndChristoffel

/-- Covariant velocity gradient identity $\nabla \mathbf{v}(\mathbf{e}_j) =
\mathbf{P}(\mathbf{A}\mathbf{e}_j)$ (`\ref{governing}`, eq. 27). -/
theorem lieShellSurface_covariantDeriv_vel {lam : ℝ} (hlam : 0 < lam) (w : ℝ³)
    {y0 : ℝ → ℝ³} (hy0 : Differentiable ℝ y0) {p : ℝ²}
    (hnc : normalCross (lieShellSurface lam w y0) p ≠ 0) (j : Fin 2) :
    covariantDerivVel (lieShellSurface lam w y0) p
      (paramTangent (lieShellSurface lam w y0) p j) =
      tangentProj (lieShellSurface lam w y0) p
        (growthAct lam w (paramTangent (lieShellSurface lam w y0) p j)) := by
  have hp : (toLp 2 ![p 0, p 1] : ℝ²) = p := by ext i; fin_cases i <;> simp
  have hdiff : DifferentiableAt ℝ (lieShellSurface lam w y0) p := by
    rw [← hp]; exact differentiableAt_lieShellSurface hlam w (hy0 (p 1)) (p 0)
  have hv : ∀ q : ℝ²,
      paramTangent (lieShellSurface lam w y0) q 0 =
        growthActCLM lam w (lieShellSurface lam w y0 q) := by
    intro q
    have hq : (toLp 2 ![q 0, q 1] : ℝ²) = q := by ext i; fin_cases i <;> simp
    rw [← hq, growthActCLM_apply]
    exact lieShellSurface_paramTangent_zero hlam w (hy0 (q 1)) (q 0)
  have hclm := covariantDerivVel_paramTangent_of_clm hdiff hnc hv j
  rwa [growthActCLM_apply] at hclm

/-- Christoffel symbol identity (`\ref{covariant_christoffel}`, eq. 28):
$\Gamma^i_{1j} = \log\lambda\,\delta^i_j +
\langle \mathbf{e}^i, \mathbf{w} \times \mathbf{e}_j \rangle$. -/
theorem lieShellSurface_christoffelSecond_vel {lam : ℝ} (hlam : 0 < lam) (w : ℝ³)
    {y0 : ℝ → ℝ³} (hy0 : ContDiff ℝ 2 y0) {p : ℝ²}
    (hnc : normalCross (lieShellSurface lam w y0) p ≠ 0) (i j : Fin 2) :
    christoffelSecond (lieShellSurface lam w y0) p i 0 j =
      (if i = j then Real.log lam else 0) +
        ⟪reciprocalTangent (lieShellSurface lam w y0) p i,
          crossLinear w (paramTangent (lieShellSurface lam w y0) p j)⟫ := by
  let σ := lieShellSurface lam w y0
  have hσ : ContDiffAt ℝ 2 σ p := (contDiff_lieShellSurface hlam w hy0).contDiffAt
  have hcov1 := covariantDerivVel_paramTangent hσ hnc j
  have hcov2 := lieShellSurface_covariantDeriv_vel hlam w (hy0.differentiable (by decide)) hnc j
  rw [tangentProj_eq_sum_reciprocal hnc] at hcov2
  have heq := hcov1.symm.trans hcov2
  have hinner := congrArg (fun z : ℝ³ ↦ ⟪reciprocalTangent σ p i, z⟫) heq
  rw [inner_sum, inner_sum] at hinner
  have hleft :
      (∑ k : Fin 2, ⟪reciprocalTangent σ p i, christoffelSecond σ p k 0 j • paramTangent σ p k⟫) =
        christoffelSecond σ p i 0 j := by
    rw [Fin.sum_univ_two]
    simp only [real_inner_smul_right]
    rw [inner_reciprocalTangent_paramTangent hnc, inner_reciprocalTangent_paramTangent hnc]
    fin_cases i <;> simp
  have hright :
      (∑ k : Fin 2, ⟪reciprocalTangent σ p i,
          ⟪reciprocalTangent σ p k, growthAct lam w (paramTangent σ p j)⟫ • paramTangent σ p k⟫) =
        ⟪reciprocalTangent σ p i, growthAct lam w (paramTangent σ p j)⟫ := by
    rw [Fin.sum_univ_two]
    simp only [real_inner_smul_right]
    rw [inner_reciprocalTangent_paramTangent hnc, inner_reciprocalTangent_paramTangent hnc]
    fin_cases i <;> simp
  rw [hleft, hright, growthAct_def, inner_add_right, real_inner_smul_right,
    inner_reciprocalTangent_paramTangent hnc] at hinner
  simpa [mul_ite] using hinner

/-- Speed time-derivatives and geodesic curvature identity (`\ref{S20}`, eq. 29):
$v_{,t} = (\log\lambda) v$, $u_{,t} = (\log\lambda) u$, and
$v \kappa_{g1} = \langle \mathbf{w}, \hat{\mathbf{n}} \rangle$. -/
theorem lieShellSurface_speed_deriv_and_geodesicCurv1 {lam : ℝ} (hlam : 0 < lam) (w : ℝ³)
    {y0 : ℝ → ℝ³} (hy0 : ContDiff ℝ 2 y0) {t x : ℝ}
    (hnc : normalCross (lieShellSurface lam w y0) (toLp 2 ![t, x]) ≠ 0) :
    deriv (fun s ↦ growthSpeed (lieShellSurface lam w y0) (toLp 2 ![s, x])) t =
        Real.log lam * growthSpeed (lieShellSurface lam w y0) (toLp 2 ![t, x]) ∧
      deriv (fun s ↦ lateralSpeed (lieShellSurface lam w y0) (toLp 2 ![s, x])) t =
        Real.log lam * lateralSpeed (lieShellSurface lam w y0) (toLp 2 ![t, x]) ∧
      growthSpeed (lieShellSurface lam w y0) (toLp 2 ![t, x]) *
        geodesicCurv1 (lieShellSurface lam w y0) (toLp 2 ![t, x]) =
        ⟪w, unitNormal (lieShellSurface lam w y0) (toLp 2 ![t, x])⟫ := by
  let σ := lieShellSurface lam w y0
  let p : ℝ² := toLp 2 ![t, x]
  have hy0_diff : DifferentiableAt ℝ y0 x := hy0.differentiable (by decide) x
  have hrpow : HasDerivAt (fun s : ℝ ↦ lam ^ s) (lam ^ t * Real.log lam) t :=
    (Real.hasStrictDerivAt_const_rpow hlam t).hasDerivAt
  refine ⟨?_, ?_, ?_⟩
  · have hv_eq : (fun s ↦ growthSpeed σ (toLp 2 ![s, x])) =
        fun s ↦ lam ^ s * growthSpeed σ (toLp 2 ![0, x]) :=
      funext (lieShellSurface_growthSpeed hlam w hy0_diff)
    rw [hv_eq, (hrpow.mul_const (growthSpeed σ (toLp 2 ![0, x]))).deriv,
      lieShellSurface_growthSpeed hlam w hy0_diff t]
    ring
  · have hu_eq : (fun s ↦ lateralSpeed σ (toLp 2 ![s, x])) =
        fun s ↦ lam ^ s * lateralSpeed σ (toLp 2 ![0, x]) :=
      funext (lieShellSurface_lateralSpeed hlam w hy0_diff)
    rw [hu_eq, (hrpow.mul_const (lateralSpeed σ (toLp 2 ![0, x]))).deriv,
      lieShellSurface_lateralSpeed hlam w hy0_diff t]
    ring
  · have hσ : ContDiffAt ℝ 2 σ p := (contDiff_lieShellSurface hlam w hy0).contDiffAt
    have hchris1 := lieShellSurface_christoffelSecond_vel hlam w hy0 hnc 1 0
    have hchris2 := christoffelSecond_one_zero_zero hσ hnc
    have hchris_eq := hchris2.symm.trans hchris1
    simp only [one_ne_zero, ↓reduceIte, zero_add] at hchris_eq
    rw [reciprocalTangent_one_eq hnc, paramTangent_zero_eq_smul hnc, map_smul,
      real_inner_smul_left, real_inner_smul_right] at hchris_eq
    have htriple : ⟪unitE1Perp σ p, crossLinear w (unitE1 σ p)⟫ = ⟪w, unitNormal σ p⟫ := by
      have hf := isRightHandedFrame3_darboux1 hnc
      rw [crossLinear_eq_cross3, ← tripleProduct3_def, tripleProduct3_cyclic,
        tripleProduct3_def, hf.cross3_t_n, real_inner_comm]
    rw [htriple] at hchris_eq
    change growthSpeed σ p ^ 2 * geodesicCurv1 σ p /
        (lateralSpeed σ p * Real.sin (coordAngle σ p)) =
      1 / (lateralSpeed σ p * Real.sin (coordAngle σ p)) *
        (growthSpeed σ p * ⟪w, unitNormal σ p⟫) at hchris_eq
    have hv : growthSpeed σ p ≠ 0 := (growthSpeed_pos hnc).ne'
    have hu : lateralSpeed σ p ≠ 0 := (lateralSpeed_pos hnc).ne'
    have hs : Real.sin (coordAngle σ p) ≠ 0 := (sin_coordAngle_pos hnc).ne'
    have h1 := congrArg (· * (lateralSpeed σ p * Real.sin (coordAngle σ p))) hchris_eq
    field_simp [hv, hu, hs] at h1
    exact h1

end CovariantAndChristoffel

/-! ### 4. Necessity of the local geometric growth laws (`\ref{theorem1}`, eq. 25) -/

section MainNecessity

/-- **Theorem 1 (Necessity, `\ref{theorem1}`, `\ref{growth_laws}`, eq. 25)**:
On the global conformal Lie group shell surface
$\mathbf{y}(t, x) = \lambda^t \mathbf{R}(t) \mathbf{y}_0(x)$ parametrized at $t = 0$ with
$u(0, x) = v(0, x)$, the speeds satisfy $u(t, x) = v(t, x)$ and
$$v(t, x) =
  \frac{\log\lambda \sin\theta(x) + \theta_{,x}(x)}
       {\kappa_{g2}(t, x) - \kappa_{g1}(t, x) \cos\theta(x)}.$$ -/
theorem theorem1_necessity {lam : ℝ} (hlam : 0 < lam) (w : ℝ³)
    {y0 : ℝ → ℝ³} (hy0 : ContDiff ℝ 2 y0) {t x : ℝ}
    (hnc0 : normalCross (lieShellSurface lam w y0) (toLp 2 ![0, x]) ≠ 0)
    (hspeed0 : lateralSpeed (lieShellSurface lam w y0) (toLp 2 ![0, x]) =
      growthSpeed (lieShellSurface lam w y0) (toLp 2 ![0, x]))
    (hdenom :
      geodesicCurv2 (lieShellSurface lam w y0) (toLp 2 ![t, x]) -
        geodesicCurv1 (lieShellSurface lam w y0) (toLp 2 ![t, x]) *
          Real.cos (coordAngle (lieShellSurface lam w y0) (toLp 2 ![0, x])) ≠ 0) :
    lateralSpeed (lieShellSurface lam w y0) (toLp 2 ![t, x]) =
        growthSpeed (lieShellSurface lam w y0) (toLp 2 ![t, x]) ∧
      growthSpeed (lieShellSurface lam w y0) (toLp 2 ![t, x]) =
        (Real.log lam * Real.sin (coordAngle (lieShellSurface lam w y0) (toLp 2 ![0, x])) +
          deriv (fun x' ↦ coordAngle (lieShellSurface lam w y0) (toLp 2 ![0, x'])) x) /
        (geodesicCurv2 (lieShellSurface lam w y0) (toLp 2 ![t, x]) -
          geodesicCurv1 (lieShellSurface lam w y0) (toLp 2 ![t, x]) *
            Real.cos (coordAngle (lieShellSurface lam w y0) (toLp 2 ![0, x]))) := by
  let σ := lieShellSurface lam w y0
  let p : ℝ² := toLp 2 ![t, x]
  let p₀ : ℝ² := toLp 2 ![0, x]
  have hy0_diff : Differentiable ℝ y0 := hy0.differentiable (by decide)
  have hnc : normalCross σ p ≠ 0 := lieShellSurface_normalCross_ne_zero hlam w (hy0_diff x) t hnc0
  have huv : lateralSpeed σ p = growthSpeed σ p :=
    lieShellSurface_equal_speeds hlam w (hy0_diff x) hspeed0 t
  refine ⟨huv, ?_⟩
  have hσ : ContDiffAt ℝ 2 σ p := (contDiff_lieShellSurface hlam w hy0).contDiffAt
  have hp0 : p 0 = t := by simp [p]
  have hp1 : p 1 = x := by simp [p]
  have hθt : HasDerivAt (fun s ↦ coordAngle σ (toLp 2 ![s, p 1])) 0 (p 0) := by
    rw [hp0, hp1]
    exact hasDerivAt_lieShellSurface_coordAngle_fst hlam w (hy0_diff x) t
  have hcompat := compatibility_speed_geodesicCurv hσ hnc hθt
  rw [hp0, hp1] at hcompat
  have hut := (lieShellSurface_speed_deriv_and_geodesicCurv1 hlam w hy0 hnc).2.1
  have hθ_eq : coordAngle σ p = coordAngle σ p₀ :=
    lieShellSurface_coordAngle hlam w (hy0_diff x) t
  have hθ_fun : (fun x' ↦ coordAngle σ (toLp 2 ![t, x'])) =
      fun x' ↦ coordAngle σ (toLp 2 ![0, x']) :=
    funext fun x' ↦ lieShellSurface_coordAngle hlam w (hy0_diff x') t
  rw [hut, huv, hθ_eq, hθ_fun] at hcompat
  have hv_ne : growthSpeed σ p ≠ 0 := (growthSpeed_pos hnc).ne'
  have hfac :
      growthSpeed σ p *
        (Real.log lam * Real.sin (coordAngle σ p₀) +
          deriv (fun x' ↦ coordAngle σ (toLp 2 ![0, x'])) x) =
      growthSpeed σ p *
        (growthSpeed σ p *
          (geodesicCurv2 σ p - geodesicCurv1 σ p * Real.cos (coordAngle σ p₀))) := by
    linarith
  exact (eq_div_iff hdenom).mpr (mul_left_cancel₀ hv_ne hfac).symm

end MainNecessity

end

end Papers.arxiv_2604_21988
