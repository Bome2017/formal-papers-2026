module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rishad Shahmurov,
   "Threshold Decomposition of Vorticity Stretching and Palinstrophy",
   arXiv:2605.01873 (arXiv:2605.01873v3), https://arxiv.org/abs/2605.01873v3.
   Original paper copyright (c) 2026 Rishad Shahmurov, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import PaperLib.Analysis.IncompressibleNavierStokesRegularity.Defs
public import Mathlib.Geometry.Euclidean.Volume.Measure

import PaperLib.Analysis.IncompressibleNavierStokesRegularity.DivCurlLiouville
import PaperLib.Optimization.NonlinearProgramming.GeneralizedIFT
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Threshold Decomposition Definitions and Vorticity-Magnitude Identity

Foundational differential operators, polar vorticity quantities, smooth 3D Navier–Stokes predicates,
pointwise vorticity and vorticity-magnitude evolution identities, polar velocity-gradient
orthogonality, and threshold and layer-cake dissipation functionals for `arXiv:2605.01873v3`.

## Main declarations
* `spatialGradVec`, `vecLaplacian`, `velGradMulVec`, `vorticity`, `vorticityMag`,
  `vorticityDirVec`, `vorticityDir`, `strainTensor`, `antisymGrad`, `stretchingRate`
* `IsSmoothNavierStokesOn`, `HasUniformVorticityDecayOn`
* `vorticity_evolution_eq`, `vorticityMag_evolution_eq`, `spatialDiv_vecCurl_eq_zero`
* `gradient_norm_eq_zero_of_eq_zero`, `velGradNormSq_eq_grad_norm_sq_add_dir_sq`,
  `ae_spatialGradVec_eq_zero_on_zero_locus`, `ae_velGradNormSq_eq_grad_norm_sq_add_dir_sq`
* `posPart`, `spacetimeSlab`, `superlevelSlab`, `thresholdFunctional`, `thresholdDissipation`,
  `localizedThresholdFunctional`, `localizedThresholdDissipation`, `weightedThresholdIntegral`,
  `weightedThresholdReal`, `dissipativeLayerCake`, `dissipativeLayerCakeReal`

## Source correspondence
* `\label{eq:vorticity-vector}` — `vorticity_evolution_eq`
* `\label{lem:magnitude}` — `vorticityMag_evolution_eq`
* `\label{thm:threshold}` — `thresholdFunctional`, `thresholdDissipation`
* `\label{thm:localized-threshold}` — `localizedThresholdFunctional`,
  `localizedThresholdDissipation`
* `\label{thm:layercake}` — `weightedThresholdIntegral`, `weightedThresholdReal`,
  `dissipativeLayerCake`, `dissipativeLayerCakeReal`

## Formalization Notes
None.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2605_01873

open EuclideanSpace IncompressibleNavierStokes MeasureTheory Metric Set Filter TopologicalSpace
open scoped ContDiff ENNReal Gradient Laplacian NNReal RealInnerProductSpace Topology

/-! ### 1. Differential operators, polar vorticity quantities, and Navier–Stokes predicates -/

/-- Spatial $3 \times 3$ Jacobian array $(\partial_{x_j} w_i(x))_{i,j}$ of a vector field
$w : \mathbb{R}^3 \to \mathbb{R}^3$ at $x \in \mathbb{R}^3$. -/
def spatialGradVec (w : Vec3 → Vec3) (x : Vec3) : VelGrad3 := fun i j ↦ ∇ (fun y ↦ w y i) x j

lemma spatialGradVec_def (w : Vec3 → Vec3) (x : Vec3) :
    spatialGradVec w x = fun i j ↦ ∇ (fun y ↦ w y i) x j := rfl

@[simp, grind =] lemma spatialGradVec_apply (w : Vec3 → Vec3) (x : Vec3) (i j : Fin 3) :
    spatialGradVec w x i j = ∇ (fun y ↦ w y i) x j := rfl

@[simp, grind =] lemma spatialVelGrad_eq_spatialGradVec (ψ : Spacetime3 → Vec3) (z : Spacetime3) :
    spatialVelGrad ψ z = spatialGradVec (fun x ↦ ψ (x, z.2)) z.1 := by
  ext i j; simp [spatialVelGrad_apply, spatialGradVec_apply]

/-- Componentwise spatial vector Laplacian $(\Delta w_i(x))_i$ of
$w : \mathbb{R}^3 \to \mathbb{R}^3$ at $x \in \mathbb{R}^3$. -/
def vecLaplacian (w : Vec3 → Vec3) (x : Vec3) : Vec3 :=
  WithLp.toLp 2 fun i ↦ Δ (fun y ↦ w y i) x

lemma vecLaplacian_def (w : Vec3 → Vec3) (x : Vec3) :
    vecLaplacian w x = WithLp.toLp 2 fun i ↦ Δ (fun y ↦ w y i) x := rfl

@[simp, grind =] lemma vecLaplacian_apply (w : Vec3 → Vec3) (x : Vec3) (i : Fin 3) :
    vecLaplacian w x i = Δ (fun y ↦ w y i) x := rfl

/-- Matrix-vector product $(G v)_i = \sum_{j=0}^2 G_{i,j} v_j$ of a $3 \times 3$ velocity-gradient
array $G$ with $v \in \mathbb{R}^3$. -/
def velGradMulVec (G : VelGrad3) (v : Vec3) : Vec3 := WithLp.toLp 2 fun i ↦ ∑ j, G i j * v j

lemma velGradMulVec_def (G : VelGrad3) (v : Vec3) :
    velGradMulVec G v = WithLp.toLp 2 fun i ↦ ∑ j, G i j * v j := rfl

@[simp, grind =] lemma velGradMulVec_apply (G : VelGrad3) (v : Vec3) (i : Fin 3) :
    velGradMulVec G v i = ∑ j, G i j * v j := rfl

/-- Spatial vorticity $\omega(x, t) = (\nabla_x \times u(\cdot, t))(x)$ of a space-time velocity
field $u : \mathbb{R}^3 \times \mathbb{R} \to \mathbb{R}^3$ at $z = (x, t)$. -/
def vorticity (u : Spacetime3 → Vec3) (z : Spacetime3) : Vec3 := vecCurl (fun x ↦ u (x, z.2)) z.1

lemma vorticity_def (u : Spacetime3 → Vec3) (z : Spacetime3) :
    vorticity u z = vecCurl (fun x ↦ u (x, z.2)) z.1 := rfl

@[simp, grind =] lemma vorticity_apply (u : Spacetime3 → Vec3) (z : Spacetime3) (m : Fin 3) :
    vorticity u z m = vecCurl (fun x ↦ u (x, z.2)) z.1 m := rfl

/-- Scalar vorticity magnitude $f(x, t) = \|\omega(x, t)\|$ of $u$ at $z = (x, t)$. -/
def vorticityMag (u : Spacetime3 → Vec3) (z : Spacetime3) : ℝ := ‖vorticity u z‖

lemma vorticityMag_def (u : Spacetime3 → Vec3) (z : Spacetime3) :
    vorticityMag u z = ‖vorticity u z‖ := rfl

@[simp, grind =] lemma vorticityMag_apply (u : Spacetime3 → Vec3) (z : Spacetime3) :
    vorticityMag u z = ‖vorticity u z‖ := rfl

/-- Normalized direction vector $\|w(x)\|^{-1} w(x)$ of a spatial vector field
$w : \mathbb{R}^3 \to \mathbb{R}^3$, equal to $0$ wherever $w(x) = 0$. -/
def vorticityDirVec (w : Vec3 → Vec3) (x : Vec3) : Vec3 := (‖w x‖)⁻¹ • w x

lemma vorticityDirVec_def (w : Vec3 → Vec3) (x : Vec3) :
    vorticityDirVec w x = (‖w x‖)⁻¹ • w x := rfl

@[simp, grind =] lemma vorticityDirVec_apply (w : Vec3 → Vec3) (x : Vec3) (i : Fin 3) :
    vorticityDirVec w x i = (‖w x‖)⁻¹ * w x i := rfl

/-- Normalized vorticity direction $\xi(x, t) = f(x, t)^{-1} \omega(x, t)$ of $u$ at $z = (x, t)$,
equal to $0$ wherever $f(x, t) = 0$. -/
def vorticityDir (u : Spacetime3 → Vec3) (z : Spacetime3) : Vec3 :=
  (vorticityMag u z)⁻¹ • vorticity u z

lemma vorticityDir_def (u : Spacetime3 → Vec3) (z : Spacetime3) :
    vorticityDir u z = (vorticityMag u z)⁻¹ • vorticity u z := rfl

@[simp, grind =] lemma vorticityDir_apply (u : Spacetime3 → Vec3) (z : Spacetime3) (i : Fin 3) :
    vorticityDir u z i = (vorticityMag u z)⁻¹ * vorticity u z i := rfl

lemma vorticityDir_eq_vorticityDirVec (u : Spacetime3 → Vec3) (z : Spacetime3) :
    vorticityDir u z = vorticityDirVec (fun x ↦ vorticity u (x, z.2)) z.1 := rfl

/-- Symmetric spatial strain tensor
$S[u]_{i,j}(z) = \frac{1}{2}(\partial_{x_j} u_i(z) + \partial_{x_i} u_j(z))$ of $u$ at $z$. -/
def strainTensor (u : Spacetime3 → Vec3) (z : Spacetime3) : VelGrad3 :=
  fun i j ↦ (1 / 2 : ℝ) * (spatialVelGrad u z i j + spatialVelGrad u z j i)

lemma strainTensor_def (u : Spacetime3 → Vec3) (z : Spacetime3) :
    strainTensor u z =
      fun i j ↦ (1 / 2 : ℝ) * (spatialVelGrad u z i j + spatialVelGrad u z j i) := rfl

@[simp, grind =] lemma strainTensor_apply (u : Spacetime3 → Vec3) (z : Spacetime3) (i j : Fin 3) :
    strainTensor u z i j = (1 / 2 : ℝ) * (spatialVelGrad u z i j + spatialVelGrad u z j i) := rfl

/-- Antisymmetric spatial velocity-gradient tensor
$A[u]_{i,j}(z) = \frac{1}{2}(\partial_{x_j} u_i(z) - \partial_{x_i} u_j(z))$ of $u$ at $z$. -/
def antisymGrad (u : Spacetime3 → Vec3) (z : Spacetime3) : VelGrad3 :=
  fun i j ↦ (1 / 2 : ℝ) * (spatialVelGrad u z i j - spatialVelGrad u z j i)

lemma antisymGrad_def (u : Spacetime3 → Vec3) (z : Spacetime3) :
    antisymGrad u z =
      fun i j ↦ (1 / 2 : ℝ) * (spatialVelGrad u z i j - spatialVelGrad u z j i) := rfl

@[simp, grind =] lemma antisymGrad_apply (u : Spacetime3 → Vec3) (z : Spacetime3) (i j : Fin 3) :
    antisymGrad u z i j = (1 / 2 : ℝ) * (spatialVelGrad u z i j - spatialVelGrad u z j i) := rfl

/-- Scalar vortex-stretching rate $\alpha(z) = \sum_{i,j=0}^2 \xi_i(z) S[u]_{i,j}(z) \xi_j(z)$ of
$u$ at $z$. -/
def stretchingRate (u : Spacetime3 → Vec3) (z : Spacetime3) : ℝ :=
  ∑ i, ∑ j, vorticityDir u z i * strainTensor u z i j * vorticityDir u z j

lemma stretchingRate_def (u : Spacetime3 → Vec3) (z : Spacetime3) :
    stretchingRate u z =
      ∑ i, ∑ j, vorticityDir u z i * strainTensor u z i j * vorticityDir u z j := rfl

@[simp, grind =] lemma stretchingRate_apply (u : Spacetime3 → Vec3) (z : Spacetime3) :
    stretchingRate u z =
      ∑ i, ∑ j, vorticityDir u z i * strainTensor u z i j * vorticityDir u z j := rfl

/-- Classical smooth incompressible Navier–Stokes solution $(u, p)$ with viscosity
$\nu \in \mathbb{R}$ on the space-time slab $\mathbb{R}^3 \times [t_0, t_1]$. -/
def IsSmoothNavierStokesOn (ν t₀ t₁ : ℝ) (u : Spacetime3 → Vec3) (p : Spacetime3 → ℝ) : Prop :=
  ContDiff ℝ ∞ u ∧ ContDiff ℝ ∞ p ∧
    (∀ z : Spacetime3, z.2 ∈ Icc t₀ t₁ → spatialDiv (fun x ↦ u (x, z.2)) z.1 = 0) ∧
    (∀ z : Spacetime3, z.2 ∈ Icc t₀ t₁ →
      timeDerivSpacetime u z + spatialConvection (fun x ↦ u (x, z.2)) (fun x ↦ u (x, z.2)) z.1 +
        ∇ (fun x ↦ p (x, z.2)) z.1 = ν • vecLaplacian (fun x ↦ u (x, z.2)) z.1)

lemma isSmoothNavierStokesOn_def (ν t₀ t₁ : ℝ) (u : Spacetime3 → Vec3) (p : Spacetime3 → ℝ) :
    IsSmoothNavierStokesOn ν t₀ t₁ u p =
      (ContDiff ℝ ∞ u ∧ ContDiff ℝ ∞ p ∧
        (∀ z : Spacetime3, z.2 ∈ Icc t₀ t₁ → spatialDiv (fun x ↦ u (x, z.2)) z.1 = 0) ∧
        (∀ z : Spacetime3, z.2 ∈ Icc t₀ t₁ →
          timeDerivSpacetime u z +
            spatialConvection (fun x ↦ u (x, z.2)) (fun x ↦ u (x, z.2)) z.1 +
            ∇ (fun x ↦ p (x, z.2)) z.1 = ν • vecLaplacian (fun x ↦ u (x, z.2)) z.1)) := rfl

@[simp, grind =]
lemma isSmoothNavierStokesOn_iff {ν t₀ t₁ : ℝ} {u : Spacetime3 → Vec3} {p : Spacetime3 → ℝ} :
    IsSmoothNavierStokesOn ν t₀ t₁ u p ↔
      ContDiff ℝ ∞ u ∧ ContDiff ℝ ∞ p ∧
        (∀ z : Spacetime3, z.2 ∈ Icc t₀ t₁ → spatialDiv (fun x ↦ u (x, z.2)) z.1 = 0) ∧
        (∀ z : Spacetime3, z.2 ∈ Icc t₀ t₁ →
          timeDerivSpacetime u z +
            spatialConvection (fun x ↦ u (x, z.2)) (fun x ↦ u (x, z.2)) z.1 +
            ∇ (fun x ↦ p (x, z.2)) z.1 = ν • vecLaplacian (fun x ↦ u (x, z.2)) z.1) := Iff.rfl

/-- Uniform spatial decay of the vorticity magnitude $\|\omega(x, t)\| \to 0$ as $\|x\| \to \infty$
uniformly for $t \in [t_0, t_1]$. -/
def HasUniformVorticityDecayOn (t₀ t₁ : ℝ) (u : Spacetime3 → Vec3) : Prop :=
  ∀ ε > 0, ∃ R > 0, ∀ x : Vec3, R ≤ ‖x‖ → ∀ t ∈ Icc t₀ t₁, vorticityMag u (x, t) ≤ ε

lemma hasUniformVorticityDecayOn_def (t₀ t₁ : ℝ) (u : Spacetime3 → Vec3) :
    HasUniformVorticityDecayOn t₀ t₁ u =
      (∀ ε > 0, ∃ R > 0, ∀ x : Vec3, R ≤ ‖x‖ → ∀ t ∈ Icc t₀ t₁, vorticityMag u (x, t) ≤ ε) := rfl

@[simp, grind =] lemma hasUniformVorticityDecayOn_iff {t₀ t₁ : ℝ} {u : Spacetime3 → Vec3} :
    HasUniformVorticityDecayOn t₀ t₁ u ↔
      ∀ ε > 0, ∃ R > 0, ∀ x : Vec3, R ≤ ‖x‖ → ∀ t ∈ Icc t₀ t₁, vorticityMag u (x, t) ≤ ε := Iff.rfl

/-! ### 2. Polar gradient orthogonality and zero-set identities -/

lemma gradient_apply_eq_fderiv (f : Vec3 → ℝ) (x : Vec3) (j : Fin 3) :
    ∇ f x j = fderiv ℝ f x (single j 1) := by
  have h : ⟪∇ f x, single j (1 : ℝ)⟫ = fderiv ℝ f x (single j 1) := inner_gradient_left
  rw [PiLp.inner_apply] at h
  simpa using h

private lemma snd_fderiv_comm {g : Vec3 → ℝ} {x : Vec3} (hg : ContDiffAt ℝ 2 g x) (i j : Fin 3) :
    fderiv ℝ (fun y ↦ fderiv ℝ g y (single j 1)) x (single i 1) =
      fderiv ℝ (fun y ↦ fderiv ℝ g y (single i 1)) x (single j 1) := by
  have hf' : DifferentiableAt ℝ (fderiv ℝ g) x :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hs := hg.isSymmSndFDerivAt (by simp) (single i 1) (single j 1)
  rw [fderiv_clm_apply hf' (differentiableAt_const _),
    fderiv_clm_apply hf' (differentiableAt_const _)]
  simpa using hs

/-- The curl of any $C^2$ vector field on $\mathbb{R}^3$ has vanishing divergence everywhere. -/
theorem spatialDiv_vecCurl_eq_zero {w : Vec3 → Vec3} (hw : ContDiff ℝ 2 w) (x : Vec3) :
    spatialDiv (vecCurl w) x = 0 := by
  have hwi : ∀ k : Fin 3, ContDiff ℝ 2 (fun y ↦ w y k) :=
    fun k ↦ (proj k : Vec3 →L[ℝ] ℝ).contDiff.comp hw
  have hd : ∀ k j : Fin 3, DifferentiableAt ℝ (fun y ↦ fderiv ℝ (fun z ↦ w z k) y (single j 1)) x :=
    fun k j ↦ (((hwi k).fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const)
      |>.differentiable one_ne_zero x
  have hsymm : ∀ k i j : Fin 3,
      fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ w z k) y (single j 1)) x (single i 1) =
        fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ w z k) y (single i 1)) x (single j 1) :=
    fun k i j ↦ snd_fderiv_comm ((hwi k).contDiffAt (x := x)) i j
  rw [spatialDiv_apply, Fin.sum_univ_three]
  simp only [vecCurl_apply, curlIndexPair_zero, curlIndexPair_one, curlIndexPair_two]
  rw [fderiv_fun_sub (hd 2 1) (hd 1 2), fderiv_fun_sub (hd 0 2) (hd 2 0),
    fderiv_fun_sub (hd 1 0) (hd 0 1)]
  simp only [sub_apply]
  linarith [hsymm 2 0 1, hsymm 1 0 2, hsymm 0 1 2]

/-- At any zero of a vector field $w : \mathbb{R}^3 \to \mathbb{R}^3$, the spatial gradient of the
Euclidean norm $y \mapsto \|w(y)\|$ vanishes. -/
theorem gradient_norm_eq_zero_of_eq_zero {w : Vec3 → Vec3} {x : Vec3} (hx : w x = 0) :
    ∇ (fun y ↦ ‖w y‖) x = 0 := by
  have hfderiv : fderiv ℝ (fun y ↦ ‖w y‖) x = 0 := by
    by_cases hd : DifferentiableAt ℝ (fun y ↦ ‖w y‖) x
    · have hmin : IsLocalMin (fun y ↦ ‖w y‖) x := Filter.Eventually.of_forall fun y ↦ by simp [hx]
      exact hmin.fderiv_eq_zero
    · exact fderiv_zero_of_not_differentiableAt hd
  ext j; rw [gradient_apply_eq_fderiv, hfderiv]; simp

lemma hasFDerivAt_norm_comp_of_ne_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {w : E → Vec3} {x : E} (hw : DifferentiableAt ℝ w x) (hx : w x ≠ 0) :
    HasFDerivAt (fun y ↦ ‖w y‖) ((‖w x‖)⁻¹ • (innerSL ℝ (w x)).comp (fderiv ℝ w x)) x := by
  convert (TauCeti.hasFDerivAt_norm_rpow_of_ne 1 hx).comp x hw.hasFDerivAt using 1
  · ext y; simp
  · ext v; simp [show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one]

private lemma fderiv_vorticityDirVec_apply {w : Vec3 → Vec3} {x : Vec3} (hw : ContDiff ℝ 1 w)
    (hx : w x ≠ 0) (j : Fin 3) :
    fderiv ℝ (vorticityDirVec w) x (single j 1) =
      (‖w x‖)⁻¹ • (fderiv ℝ w x (single j 1) -
        (∇ (fun y ↦ ‖w y‖) x j) • vorticityDirVec w x) := by
  have hwd : DifferentiableAt ℝ w x := (hw.differentiable one_ne_zero) x
  have hnd := hasFDerivAt_norm_comp_of_ne_zero hwd hx
  have hnorm_ne : ‖w x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hinv : HasFDerivAt (fun y ↦ (‖w y‖)⁻¹)
      (-(‖w x‖ ^ 2)⁻¹ • ((‖w x‖)⁻¹ • (innerSL ℝ (w x)).comp (fderiv ℝ w x))) x := by
    convert (hasDerivAt_inv hnorm_ne).comp_hasFDerivAt x hnd using 1; ext v; simp
  have hsmul := hinv.smul hwd.hasFDerivAt
  have hgj : ∇ (fun y ↦ ‖w y‖) x j = (‖w x‖)⁻¹ * ⟪w x, fderiv ℝ w x (single j 1)⟫ := by
    rw [gradient_apply_eq_fderiv, hnd.fderiv]; simp
  change fderiv ℝ (vorticityDirVec w) x _ = _
  have hv_eq : vorticityDirVec w = (fun y ↦ (‖w y‖)⁻¹) • w := rfl
  rw [hv_eq, hsmul.fderiv]
  ext i
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply, PiLp.add_apply, PiLp.smul_apply,
    PiLp.sub_apply, smul_eq_mul, hgj]
  change _ = ‖w x‖⁻¹ * (_ - _ * ((‖w x‖)⁻¹ * w x i))
  field_simp [hnorm_ne]; ring

lemma spatialGradVec_apply_eq_fderiv {w : Vec3 → Vec3} {x : Vec3}
    (hw : DifferentiableAt ℝ w x) (i j : Fin 3) :
    spatialGradVec w x i j = fderiv ℝ w x (single j 1) i := by
  rw [spatialGradVec_apply, gradient_apply_eq_fderiv]
  exact congr_arg (· (single j 1))
    (((proj i : Vec3 →L[ℝ] ℝ).hasFDerivAt.comp x hw.hasFDerivAt).fderiv)

/-- Polar orthogonality decomposition
$\|\nabla w(x)\|_{\mathrm{HS}}^2 = \|\nabla \|w\|(x)\|^2 + \|w(x)\|^2
\|\nabla(w/\|w\|)(x)\|_{\mathrm{HS}}^2$ at every nonvanishing point $w(x) \ne 0$ of a $C^1$
vector field $w : \mathbb{R}^3 \to \mathbb{R}^3$. -/
theorem velGradNormSq_eq_grad_norm_sq_add_dir_sq {w : Vec3 → Vec3} {x : Vec3}
    (hw : ContDiff ℝ 1 w) (hx : w x ≠ 0) :
    velGradNormSq (spatialGradVec w x) =
      ‖∇ (fun y ↦ ‖w y‖) x‖ ^ 2 +
        ‖w x‖ ^ 2 * velGradNormSq (spatialGradVec (vorticityDirVec w) x) := by
  have hwd : DifferentiableAt ℝ w x := (hw.differentiable one_ne_zero) x
  have hnorm_ne : ‖w x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hnd := hasFDerivAt_norm_comp_of_ne_zero hwd hx
  have hdir_diff : DifferentiableAt ℝ (vorticityDirVec w) x :=
    (hnd.differentiableAt.inv hnorm_ne).smul hwd
  have hgj : ∀ j : Fin 3,
      ∇ (fun y ↦ ‖w y‖) x j = ⟪vorticityDirVec w x, fderiv ℝ w x (single j 1)⟫ := fun j ↦ by
    rw [gradient_apply_eq_fderiv, hnd.fderiv]; simp [vorticityDirVec_def, inner_smul_left]
  have hunit : ‖vorticityDirVec w x‖ ^ 2 = 1 := by
    rw [vorticityDirVec_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ hnorm_ne, one_pow]
  have horth : ∀ j : Fin 3,
      ⟪vorticityDirVec w x, fderiv ℝ (vorticityDirVec w) x (single j 1)⟫ = 0 := fun j ↦ by
    rw [fderiv_vorticityDirVec_apply hw hx j, inner_smul_right, inner_sub_right,
      inner_smul_right, real_inner_self_eq_norm_sq, hunit, mul_one, hgj j, sub_self, mul_zero]
  have hdecomp : ∀ j : Fin 3,
      fderiv ℝ w x (single j 1) = (∇ (fun y ↦ ‖w y‖) x j) • vorticityDirVec w x +
        ‖w x‖ • fderiv ℝ (vorticityDirVec w) x (single j 1) := fun j ↦ by
    rw [fderiv_vorticityDirVec_apply hw hx j, smul_smul, mul_inv_cancel₀ hnorm_ne, one_smul]; abel
  have hcol : ∀ j : Fin 3, ∑ i : Fin 3, spatialGradVec w x i j ^ 2 =
      (∇ (fun y ↦ ‖w y‖) x j) ^ 2 +
        ‖w x‖ ^ 2 * ∑ i : Fin 3, spatialGradVec (vorticityDirVec w) x i j ^ 2 := fun j ↦ by
    have h1 : ∑ i : Fin 3, spatialGradVec w x i j ^ 2 = ‖fderiv ℝ w x (single j 1)‖ ^ 2 := by
      simp_rw [spatialGradVec_apply_eq_fderiv hwd, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs,
        sq_abs]
    have h2 : ∑ i : Fin 3, spatialGradVec (vorticityDirVec w) x i j ^ 2 =
        ‖fderiv ℝ (vorticityDirVec w) x (single j 1)‖ ^ 2 := by
      simp_rw [spatialGradVec_apply_eq_fderiv hdir_diff, EuclideanSpace.norm_sq_eq,
        Real.norm_eq_abs, sq_abs]
    rw [h1, h2, hdecomp j, norm_add_sq_real, inner_smul_left, inner_smul_right, horth j]
    simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hunit, mul_one, mul_zero]; ring
  rw [velGradNormSq_apply, Finset.sum_comm]
  simp_rw [hcol, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ), ← velGradNormSq_apply]
  congr 1; rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]

/-- Stampacchia zero-locus property for $C^1$ vector fields on $\mathbb{R}^3$: the spatial Jacobian
`spatialGradVec w` vanishes almost everywhere on $\{x \in \mathbb{R}^3 \mid w(x) = 0\}$. -/
theorem ae_spatialGradVec_eq_zero_on_zero_locus {w : Vec3 → Vec3} (hw : ContDiff ℝ 1 w) :
    ∀ᵐ x : Vec3 ∂volume, w x = 0 → spatialGradVec w x = 0 := by
  have hae_rest := Optimization.ae_fderiv_eq_zero_on_zero_set (μ := volume)
    (U := (univ : Set Vec3)) (Filter.Eventually.of_forall fun x ↦ (hw.differentiable one_ne_zero) x)
  have hmeas : MeasurableSet {x ∈ (univ : Set Vec3) | w x = 0} := by
    rw [show {x ∈ (univ : Set Vec3) | w x = 0} = w ⁻¹' {(0 : Vec3)} by ext; simp]
    exact (isClosed_singleton.preimage hw.continuous).measurableSet
  filter_upwards [(ae_restrict_iff' hmeas).mp hae_rest] with x hx hwx
  ext i j
  rw [spatialGradVec_apply_eq_fderiv ((hw.differentiable one_ne_zero) x), hx ⟨mem_univ x, hwx⟩]
  simp

/-- Almost-everywhere polar orthogonality decomposition
$\|\nabla w\|_{\mathrm{HS}}^2 = \|\nabla \|w\|\|^2 + \|w\|^2 \|\nabla(w/\|w\|)\|_{\mathrm{HS}}^2$
across the entire space $\mathbb{R}^3$ (including the zero set) for every $C^1$ vector field $w$. -/
theorem ae_velGradNormSq_eq_grad_norm_sq_add_dir_sq {w : Vec3 → Vec3} (hw : ContDiff ℝ 1 w) :
    ∀ᵐ x : Vec3 ∂volume,
      velGradNormSq (spatialGradVec w x) =
        ‖∇ (fun y ↦ ‖w y‖) x‖ ^ 2 +
          ‖w x‖ ^ 2 * velGradNormSq (spatialGradVec (vorticityDirVec w) x) := by
  filter_upwards [ae_spatialGradVec_eq_zero_on_zero_locus hw] with x hx
  by_cases hwx : w x = 0
  · rw [hx hwx, velGradNormSq_zero, gradient_norm_eq_zero_of_eq_zero hwx, hwx]; simp
  · exact velGradNormSq_eq_grad_norm_sq_add_dir_sq hw hwx

/-! ### 3. Vorticity evolution and vorticity-magnitude identity -/

lemma vecCurl_add_eq {F G : Vec3 → Vec3} (hF : ContDiff ℝ 1 F) (hG : ContDiff ℝ 1 G)
    (x : Vec3) : vecCurl (fun y ↦ F y + G y) x = vecCurl F x + vecCurl G x := by
  ext m
  rw [vecCurl_apply, PiLp.add_apply, vecCurl_apply, vecCurl_apply]
  have hF1 : DifferentiableAt ℝ (fun y ↦ F y (curlIndexPair m).2) x :=
    (((proj _ : Vec3 →L[ℝ] ℝ).contDiff.comp hF).differentiable one_ne_zero) x
  have hG1 : DifferentiableAt ℝ (fun y ↦ G y (curlIndexPair m).2) x :=
    (((proj _ : Vec3 →L[ℝ] ℝ).contDiff.comp hG).differentiable one_ne_zero) x
  have hF2 : DifferentiableAt ℝ (fun y ↦ F y (curlIndexPair m).1) x :=
    (((proj _ : Vec3 →L[ℝ] ℝ).contDiff.comp hF).differentiable one_ne_zero) x
  have hG2 : DifferentiableAt ℝ (fun y ↦ G y (curlIndexPair m).1) x :=
    (((proj _ : Vec3 →L[ℝ] ℝ).contDiff.comp hG).differentiable one_ne_zero) x
  simp only [PiLp.add_apply]
  rw [fderiv_fun_add hF1 hG1, fderiv_fun_add hF2 hG2, add_apply, add_apply]
  ring

lemma vecCurl_smul_eq {F : Vec3 → Vec3} (c : ℝ) (hF : ContDiff ℝ 1 F) (x : Vec3) :
    vecCurl (fun y ↦ c • F y) x = c • vecCurl F x := by
  ext m
  rw [vecCurl_apply, PiLp.smul_apply, vecCurl_apply, smul_eq_mul]
  have h1 : DifferentiableAt ℝ (fun y ↦ F y (curlIndexPair m).2) x :=
    (((proj _ : Vec3 →L[ℝ] ℝ).contDiff.comp hF).differentiable one_ne_zero) x
  have h2 : DifferentiableAt ℝ (fun y ↦ F y (curlIndexPair m).1) x :=
    (((proj _ : Vec3 →L[ℝ] ℝ).contDiff.comp hF).differentiable one_ne_zero) x
  simp only [PiLp.smul_apply, smul_eq_mul]
  rw [fderiv_const_mul h1, fderiv_const_mul h2, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
  ring

lemma vecCurl_gradient_eq_zero {q : Vec3 → ℝ} (hq : ContDiff ℝ 2 q) (x : Vec3) :
    vecCurl (∇ q) x = 0 := by
  have hd : ∀ k : Fin 3, (fun y ↦ ∇ q y k) = fun y ↦ fderiv ℝ q y (single k 1) :=
    fun k ↦ funext fun y ↦ gradient_apply_eq_fderiv q y k
  ext m
  fin_cases m <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, vecCurl_apply, curlIndexPair_zero,
      curlIndexPair_one, curlIndexPair_two, PiLp.zero_apply, hd]
  · linarith [snd_fderiv_comm (hq.contDiffAt (x := x)) 1 2]
  · linarith [snd_fderiv_comm (hq.contDiffAt (x := x)) 2 0]
  · linarith [snd_fderiv_comm (hq.contDiffAt (x := x)) 0 1]

private lemma vecCurl_vecLaplacian_eq {w : Vec3 → Vec3} (hw : ContDiff ℝ 3 w) (x : Vec3) :
    vecCurl (vecLaplacian w) x = vecLaplacian (vecCurl w) x := by
  let b := basisFun (Fin 3) ℝ
  have hb : ∀ j : Fin 3, b j = single j (1 : ℝ) := fun j ↦ by simp [b]
  have hwi : ∀ k : Fin 3, ContDiff ℝ 3 (fun y ↦ w y k) :=
    fun k ↦ (proj k : Vec3 →L[ℝ] ℝ).contDiff.comp hw
  have hd1 : ∀ k i : Fin 3, ContDiff ℝ 2 (fun y ↦ fderiv ℝ (fun z ↦ w z k) y (single i 1)) :=
    fun k i ↦ ((hwi k).fderiv_right (m := 2) (by norm_num)).clm_apply contDiff_const
  have hd2 : ∀ k i j : Fin 3,
      ContDiff ℝ 1 (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ (fun p ↦ w p k) z (single i 1)) y
        (single j 1)) :=
    fun k i j ↦ ((hd1 k i).fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hlap_w : ∀ k : Fin 3, Δ (fun y ↦ w y k) =
      fun y ↦ ∑ j : Fin 3, fderiv ℝ (fun z ↦ fderiv ℝ (fun p ↦ w p k) z (single j 1)) y
        (single j 1) := fun k ↦ funext fun y ↦ by
    have hf' : DifferentiableAt ℝ (fderiv ℝ (fun p ↦ w p k)) y :=
      ((hwi k).fderiv_right (m := 2) (by norm_num)).differentiable (by norm_num) y
    simpa [hb] using TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b (x := y) hf'
  have hcomm3 : ∀ k a j : Fin 3,
      fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ (fun p ↦ w p k) z (single j 1)) y (single j 1))
          x (single a 1) =
        fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ (fun p ↦ w p k) z (single a 1)) y
          (single j 1)) x (single j 1) := fun k a j ↦ by
    have h1 := snd_fderiv_comm ((hd1 k j).contDiffAt (x := x)) a j
    have hswap : (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ (fun p ↦ w p k) z (single j 1)) y
        (single a 1)) =
        (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ (fun p ↦ w p k) z (single a 1)) y (single j 1)) :=
      funext fun y ↦ snd_fderiv_comm (((hwi k).of_le (by norm_num)).contDiffAt (x := y)) a j
    rw [h1, hswap]
  ext m
  have hcurl_cd : ContDiff ℝ 2 (fun y ↦ vecCurl w y m) :=
    (proj m : Vec3 →L[ℝ] ℝ).contDiff.comp (hw.vecCurl (m := 2) (by norm_num))
  have hlap_curl : Δ (fun y ↦ vecCurl w y m) x =
      ∑ j : Fin 3, fderiv ℝ (fun z ↦ fderiv ℝ (fun y ↦ vecCurl w y m) z (single j 1)) x
        (single j 1) := by
    have hf' : DifferentiableAt ℝ (fderiv ℝ (fun y ↦ vecCurl w y m)) x :=
      (hcurl_cd.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
    simpa [hb] using TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b (x := x) hf'
  rw [vecCurl_apply, vecLaplacian_apply, hlap_curl]
  simp only [vecLaplacian_apply, hlap_w]
  rw [fderiv_fun_sum fun j _ ↦ ((hd2 _ j j).differentiable one_ne_zero) x,
    fderiv_fun_sum fun j _ ↦ ((hd2 _ j j).differentiable one_ne_zero) x]
  simp only [sum_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsub1 : (fun z ↦ fderiv ℝ (fun y ↦ vecCurl w y m) z (single j 1)) =
      fun z ↦ fderiv ℝ (fun y ↦ fderiv ℝ (fun p ↦ w p (curlIndexPair m).2) y
          (single (curlIndexPair m).1 1)) z (single j 1) -
        fderiv ℝ (fun y ↦ fderiv ℝ (fun p ↦ w p (curlIndexPair m).1) y
          (single (curlIndexPair m).2 1)) z (single j 1) := funext fun z ↦ by
    have heq : (fun y ↦ vecCurl w y m) =
        fun y ↦ fderiv ℝ (fun p ↦ w p (curlIndexPair m).2) y (single (curlIndexPair m).1 1) -
          fderiv ℝ (fun p ↦ w p (curlIndexPair m).1) y (single (curlIndexPair m).2 1) :=
      funext fun y ↦ vecCurl_apply w y m
    rw [heq, fderiv_fun_sub (((hd1 _ _).differentiable (by norm_num)) z)
      (((hd1 _ _).differentiable (by norm_num)) z), sub_apply]
  rw [hsub1, fderiv_fun_sub (((hd2 _ _ j).differentiable one_ne_zero) x)
    (((hd2 _ _ j).differentiable one_ne_zero) x), sub_apply,
    hcomm3 (curlIndexPair m).2 (curlIndexPair m).1 j,
    hcomm3 (curlIndexPair m).1 (curlIndexPair m).2 j]

private lemma vecCurl_spatialConvection_self_eq {w : Vec3 → Vec3} (hw : ContDiff ℝ 2 w)
    {x : Vec3} (hdiv : spatialDiv w x = 0) :
    vecCurl (spatialConvection w w) x =
      spatialConvection w (vecCurl w) x - spatialConvection (vecCurl w) w x := by
  have hwi : ∀ k : Fin 3, ContDiff ℝ 2 (fun y ↦ w y k) :=
    fun k ↦ (proj k : Vec3 →L[ℝ] ℝ).contDiff.comp hw
  have hdiff0 : ∀ k : Fin 3, Differentiable ℝ (fun y ↦ w y k) :=
    fun k ↦ (hwi k).differentiable (by norm_num)
  have hd1 : ∀ k i : Fin 3, ContDiff ℝ 1 (fun y ↦ fderiv ℝ (fun z ↦ w z k) y (single i 1)) :=
    fun k i ↦ ((hwi k).fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hdiff1 : ∀ k i : Fin 3, Differentiable ℝ (fun y ↦ fderiv ℝ (fun z ↦ w z k) y (single i 1)) :=
    fun k i ↦ (hd1 k i).differentiable one_ne_zero
  have hconv : ∀ k : Fin 3, (fun y ↦ spatialConvection w w y k) =
      fun y ↦ ∑ j : Fin 3, w y j * fderiv ℝ (fun z ↦ w z k) y (single j 1) := fun k ↦
    funext fun y ↦ by
      rw [spatialConvection_apply, PiLp.inner_apply]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [gradient_apply_eq_fderiv, RCLike.inner_apply, conj_trivial, mul_comm]
  have hd_conv : ∀ k a : Fin 3,
      fderiv ℝ (fun y ↦ spatialConvection w w y k) x (single a 1) =
        ∑ j : Fin 3, (fderiv ℝ (fun z ↦ w z j) x (single a 1) *
            fderiv ℝ (fun z ↦ w z k) x (single j 1) +
          w x j * fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ w z k) y (single j 1)) x (single a 1)) :=
    fun k a ↦ by
      rw [hconv k, fderiv_fun_sum fun j _ ↦
        DifferentiableAt.fun_mul (hdiff0 j x) (hdiff1 k j x), sum_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [fderiv_fun_mul (hdiff0 j x) (hdiff1 k j x)]
      simp only [add_apply, smul_apply, smul_eq_mul]
      ring
  have hd_curl : ∀ m j : Fin 3,
      ∇ (fun y ↦ vecCurl w y m) x j =
        fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ w z (curlIndexPair m).2) y
            (single (curlIndexPair m).1 1)) x (single j 1) -
          fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ w z (curlIndexPair m).1) y
            (single (curlIndexPair m).2 1)) x (single j 1) := fun m j ↦ by
    rw [gradient_apply_eq_fderiv]
    have heq : (fun y ↦ vecCurl w y m) =
        fun y ↦ fderiv ℝ (fun z ↦ w z (curlIndexPair m).2) y (single (curlIndexPair m).1 1) -
          fderiv ℝ (fun z ↦ w z (curlIndexPair m).1) y (single (curlIndexPair m).2 1) :=
      funext fun y ↦ vecCurl_apply w y m
    rw [heq, fderiv_fun_sub (hdiff1 _ _ x) (hdiff1 _ _ x), sub_apply]
  have hsymm : ∀ k i j : Fin 3,
      fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ w z k) y (single j 1)) x (single i 1) =
        fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ w z k) y (single i 1)) x (single j 1) :=
    fun k i j ↦ snd_fderiv_comm ((hwi k).contDiffAt (x := x)) i j
  rw [spatialDiv_apply, Fin.sum_univ_three] at hdiv
  ext m
  rw [vecCurl_apply, PiLp.sub_apply, spatialConvection_apply, spatialConvection_apply,
    PiLp.inner_apply, PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, Fin.sum_univ_three]
  simp_rw [hd_curl]
  fin_cases m <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, curlIndexPair_zero, curlIndexPair_one,
      curlIndexPair_two, hd_conv, gradient_apply_eq_fderiv, vecCurl_apply, Fin.sum_univ_three]
  · linear_combination
      (fderiv ℝ (fun z ↦ w z 2) x (single 1 1) - fderiv ℝ (fun z ↦ w z 1) x (single 2 1)) * hdiv +
      w x 0 * (hsymm 2 1 0 - hsymm 1 2 0) +
      w x 1 * (hsymm 2 1 1 - hsymm 1 2 1) +
      w x 2 * (hsymm 2 1 2 - hsymm 1 2 2)
  · linear_combination
      (fderiv ℝ (fun z ↦ w z 0) x (single 2 1) - fderiv ℝ (fun z ↦ w z 2) x (single 0 1)) * hdiv +
      w x 0 * (hsymm 0 2 0 - hsymm 2 0 0) +
      w x 1 * (hsymm 0 2 1 - hsymm 2 0 1) +
      w x 2 * (hsymm 0 2 2 - hsymm 2 0 2)
  · linear_combination
      (fderiv ℝ (fun z ↦ w z 1) x (single 0 1) - fderiv ℝ (fun z ↦ w z 0) x (single 1 1)) * hdiv +
      w x 0 * (hsymm 1 0 0 - hsymm 0 1 0) +
      w x 1 * (hsymm 1 0 1 - hsymm 0 1 1) +
      w x 2 * (hsymm 1 0 2 - hsymm 0 1 2)

private lemma spatialConvection_curl_self_eq_strain_mul {u : Spacetime3 → Vec3} (z : Spacetime3) :
    spatialConvection (fun x ↦ vorticity u (x, z.2)) (fun x ↦ u (x, z.2)) z.1 =
      velGradMulVec (strainTensor u z) (vorticity u z) := by
  ext i
  rw [spatialConvection_apply, velGradMulVec_apply, PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, strainTensor_apply, spatialVelGrad_apply,
    vorticity_apply, vecCurl_apply, Fin.sum_univ_three, curlIndexPair_zero, curlIndexPair_one,
    curlIndexPair_two, gradient_apply_eq_fderiv]
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> ring

private lemma contDiff_vorticity {u : Spacetime3 → Vec3} (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (vorticity u) := by
  refine (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 ↦ ℝ).symm.contDiff.comp
    (contDiff_pi.mpr fun m ↦ ?_)
  have hsf : ∀ (k a : Fin 3) (w : Spacetime3),
      fderiv ℝ (fun y ↦ u (y, w.2) k) w.1 (single a 1) =
        fderiv ℝ (fun q : Spacetime3 ↦ u q k) w (single a 1, 0) := fun k a w ↦ by
    have hc : HasFDerivAt (fun y : Vec3 ↦ (y, w.2)) (ContinuousLinearMap.inl ℝ Vec3 ℝ) w.1 :=
      (hasFDerivAt_id w.1).prodMk (hasFDerivAt_const w.2 w.1)
    exact congr_arg (· (single a 1)) (((((proj k : Vec3 →L[ℝ] ℝ).contDiff.comp hu).differentiable
      (by simp) w).hasFDerivAt).comp w.1 hc).fderiv
  change ContDiff ℝ ∞ (fun w : Spacetime3 ↦
    fderiv ℝ (fun y ↦ u (y, w.2) (curlIndexPair m).2) w.1 (single (curlIndexPair m).1 1) -
      fderiv ℝ (fun y ↦ u (y, w.2) (curlIndexPair m).1) w.1 (single (curlIndexPair m).2 1))
  simp_rw [hsf]
  exact (((((proj _ : Vec3 →L[ℝ] ℝ).contDiff.comp hu).fderiv_right (m := ∞)
      (by simp)).clm_apply contDiff_const).sub
    ((((proj _ : Vec3 →L[ℝ] ℝ).contDiff.comp hu).fderiv_right (m := ∞)
      (by simp)).clm_apply contDiff_const))

private lemma timeDerivSpacetime_vorticity_eq {u : Spacetime3 → Vec3} (hu : ContDiff ℝ ∞ u)
    (z : Spacetime3) :
    timeDerivSpacetime (vorticity u) z =
      vecCurl (fun x ↦ timeDerivSpacetime u (x, z.2)) z.1 := by
  have hui : ∀ k : Fin 3, ContDiff ℝ ∞ (fun p : Spacetime3 ↦ u p k) :=
    fun k ↦ (proj k : Vec3 →L[ℝ] ℝ).contDiff.comp hu
  have hslice_fderiv : ∀ (k a : Fin 3) (w : Spacetime3),
      fderiv ℝ (fun y ↦ u (y, w.2) k) w.1 (single a 1) =
        fderiv ℝ (fun p : Spacetime3 ↦ u p k) w (single a 1, 0) := fun k a w ↦ by
    have hcomp : HasFDerivAt (fun y : Vec3 ↦ (y, w.2)) (ContinuousLinearMap.inl ℝ Vec3 ℝ) w.1 :=
      (hasFDerivAt_id w.1).prodMk (hasFDerivAt_const w.2 w.1)
    exact congr_arg (· (single a 1))
      ((((hui k).differentiable (by simp) w).hasFDerivAt).comp w.1 hcomp).fderiv
  have htime_coord : ∀ (k : Fin 3) (w : Spacetime3),
      timeDerivSpacetime u w k = fderiv ℝ (fun p : Spacetime3 ↦ u p k) w (0, 1) := fun k w ↦ by
    have h2 : HasDerivAt (fun s : ℝ ↦ (w.1, s)) ((0 : Vec3), (1 : ℝ)) w.2 :=
      (hasDerivAt_const w.2 w.1).prodMk (hasDerivAt_id w.2)
    have hd_u : HasDerivAt (fun s : ℝ ↦ u (w.1, s)) ((fderiv ℝ u w) (0, 1)) w.2 :=
      ((hu.differentiable (by simp) w).hasFDerivAt).comp_hasDerivAt w.2 h2
    rw [timeDerivSpacetime_apply, hd_u.deriv]
    exact (congr_arg (· (0, 1)) (((proj k : Vec3 →L[ℝ] ℝ).hasFDerivAt.comp w
      (hu.differentiable (by simp) w).hasFDerivAt).fderiv)).symm
  have hmixed : ∀ k a : Fin 3,
      deriv (fun s ↦ fderiv ℝ (fun y ↦ u (y, s) k) z.1 (single a 1)) z.2 =
        fderiv ℝ (fun y ↦ timeDerivSpacetime u (y, z.2) k) z.1 (single a 1) := fun k a ↦ by
    let F : Spacetime3 → ℝ := fun p ↦ u p k
    have hF : ContDiff ℝ 2 F := (hui k).of_le (by simp)
    have hF' : DifferentiableAt ℝ (fderiv ℝ F) z :=
      (hF.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero z
    let v_a : Spacetime3 := (single a 1, 0)
    let v_t : Spacetime3 := (0, 1)
    have lhs_eq : deriv (fun s ↦ fderiv ℝ (fun y ↦ u (y, s) k) z.1 (single a 1)) z.2 =
        fderiv ℝ (fderiv ℝ F) z v_t v_a := by
      have hfun : (fun s ↦ fderiv ℝ (fun y ↦ u (y, s) k) z.1 (single a 1)) =
          ((ContinuousLinearMap.apply ℝ ℝ v_a) ∘ fderiv ℝ F) ∘ fun s : ℝ ↦ (z.1, s) :=
        funext fun s ↦ hslice_fderiv k a (z.1, s)
      have h2 : HasDerivAt (fun s : ℝ ↦ (z.1, s)) v_t z.2 :=
        (hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2)
      rw [hfun, (((ContinuousLinearMap.apply ℝ ℝ v_a).hasFDerivAt.comp z
        hF'.hasFDerivAt).comp_hasDerivAt z.2 h2).deriv]; rfl
    have rhs_eq : fderiv ℝ (fun y ↦ timeDerivSpacetime u (y, z.2) k) z.1 (single a 1) =
        fderiv ℝ (fderiv ℝ F) z v_a v_t := by
      have hfun : (fun y ↦ timeDerivSpacetime u (y, z.2) k) =
          ((ContinuousLinearMap.apply ℝ ℝ v_t) ∘ fderiv ℝ F) ∘ fun y : Vec3 ↦ (y, z.2) :=
        funext fun y ↦ htime_coord k (y, z.2)
      have hcomp : HasFDerivAt (fun y : Vec3 ↦ (y, z.2)) (ContinuousLinearMap.inl ℝ Vec3 ℝ) z.1 :=
        (hasFDerivAt_id z.1).prodMk (hasFDerivAt_const z.2 z.1)
      rw [hfun, (((ContinuousLinearMap.apply ℝ ℝ v_t).hasFDerivAt.comp z
        hF'.hasFDerivAt).comp z.1 hcomp).fderiv]; rfl
    rw [lhs_eq, rhs_eq]
    exact (hF.contDiffAt (x := z)).isSymmSndFDerivAt (by simp) v_t v_a
  have hvort_cd := contDiff_vorticity hu
  ext m
  have hd_v : HasDerivAt (fun s : ℝ ↦ vorticity u (z.1, s))
      (fderiv ℝ (vorticity u) z (0, 1)) z.2 := by
    have h2 : HasDerivAt (fun s : ℝ ↦ (z.1, s)) ((0 : Vec3), (1 : ℝ)) z.2 :=
      (hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2)
    exact ((hvort_cd.differentiable (by simp) z).hasFDerivAt).comp_hasDerivAt z.2 h2
  have hlhs : (timeDerivSpacetime (vorticity u) z) m =
      deriv (fun s : ℝ ↦ vorticity u (z.1, s) m) z.2 := by
    have hd_vm := (proj m : Vec3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt z.2 hd_v
    rw [timeDerivSpacetime_apply, hd_v.deriv]
    exact hd_vm.deriv.symm
  rw [hlhs, vecCurl_apply]
  have hdiff_s : ∀ k a : Fin 3,
      DifferentiableAt ℝ (fun s ↦ fderiv ℝ (fun y ↦ u (y, s) k) z.1 (single a 1)) z.2 :=
    fun k a ↦ by
      simp_rw [hslice_fderiv k a (z.1, _)]
      exact (((((hui k).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).comp
        (contDiff_const.prodMk contDiff_id)).differentiable (by simp)) z.2
  change deriv ((fun s ↦ fderiv ℝ (fun y ↦ u (y, s) (curlIndexPair m).2) z.1
      (single (curlIndexPair m).1 1)) -
    fun s ↦ fderiv ℝ (fun y ↦ u (y, s) (curlIndexPair m).1) z.1
      (single (curlIndexPair m).2 1)) z.2 = _
  rw [((hdiff_s _ _).hasDerivAt.sub (hdiff_s _ _).hasDerivAt).deriv, hmixed, hmixed]

/-- Pointwise vorticity evolution equation
$\partial_t \omega + (u \cdot \nabla)\omega - \nu \Delta \omega = S[u]\omega$
on $\mathbb{R}^3 \times [t_0, t_1]$ for every smooth incompressible Navier–Stokes solution. -/
theorem vorticity_evolution_eq {ν t₀ t₁ : ℝ} {u : Spacetime3 → Vec3} {p : Spacetime3 → ℝ}
    {z : Spacetime3} (hns : IsSmoothNavierStokesOn ν t₀ t₁ u p) (hz : z.2 ∈ Icc t₀ t₁) :
    timeDerivSpacetime (vorticity u) z +
      spatialConvection (fun x ↦ u (x, z.2)) (fun x ↦ vorticity u (x, z.2)) z.1 -
      ν • vecLaplacian (fun x ↦ vorticity u (x, z.2)) z.1 =
      velGradMulVec (strainTensor u z) (vorticity u z) := by
  obtain ⟨hu, hp, hdiv, hmom⟩ := isSmoothNavierStokesOn_iff.mp hns
  have hu_slice : ContDiff ℝ ∞ (fun x ↦ u (x, z.2)) := hu.comp (contDiff_id.prodMk contDiff_const)
  have hp_slice : ContDiff ℝ ∞ (fun x ↦ p (x, z.2)) := hp.comp (contDiff_id.prodMk contDiff_const)
  have hcurl_eq : vecCurl (fun x ↦ timeDerivSpacetime u (x, z.2) +
      spatialConvection (fun y ↦ u (y, z.2)) (fun y ↦ u (y, z.2)) x +
      ∇ (fun y ↦ p (y, z.2)) x) z.1 =
      vecCurl (fun x ↦ ν • vecLaplacian (fun y ↦ u (y, z.2)) x) z.1 :=
    congr_arg (fun F ↦ vecCurl F z.1) (funext fun x ↦ hmom (x, z.2) hz)
  have htd_cd : ContDiff ℝ ∞ (fun x ↦ timeDerivSpacetime u (x, z.2)) := by
    have heq : (fun x ↦ timeDerivSpacetime u (x, z.2)) =
        fun x ↦ fderiv ℝ u (x, z.2) (0, 1) := funext fun x ↦ by
      have h2 : HasDerivAt (fun s : ℝ ↦ ((x : Vec3), s)) ((0 : Vec3), (1 : ℝ)) z.2 :=
        (hasDerivAt_const z.2 x).prodMk (hasDerivAt_id z.2)
      exact (((hu.differentiable (by simp) (x, z.2)).hasFDerivAt).comp_hasDerivAt z.2 h2).deriv
    rw [heq]
    exact ((hu.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).comp
      (contDiff_id.prodMk contDiff_const)
  have hconv_cd : ContDiff ℝ ∞
      (spatialConvection (fun y ↦ u (y, z.2)) (fun y ↦ u (y, z.2))) :=
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 ↦ ℝ).symm.contDiff.comp
      (contDiff_pi.mpr fun i ↦ hu_slice.inner ℝ
        (((proj i : Vec3 →L[ℝ] ℝ).contDiff.comp hu_slice).gradient_right (by simp)))
  have hlap_cd : ContDiff ℝ ∞ (vecLaplacian (fun y ↦ u (y, z.2))) :=
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 ↦ ℝ).symm.contDiff.comp
      (contDiff_pi.mpr fun i ↦ ((proj i : Vec3 →L[ℝ] ℝ).contDiff.comp hu_slice).laplacian (by simp))
  rw [vecCurl_add_eq ((htd_cd.add hconv_cd).of_le (by simp))
      ((hp_slice.gradient_right (m := ∞) (by simp)).of_le (by simp)) z.1,
    vecCurl_add_eq (htd_cd.of_le (by simp)) (hconv_cd.of_le (by simp)) z.1,
    vecCurl_gradient_eq_zero (hp_slice.of_le (by simp)) z.1, add_zero,
    vecCurl_smul_eq ν (hlap_cd.of_le (by simp)) z.1,
    vecCurl_vecLaplacian_eq (hu_slice.of_le (by simp)) z.1,
    ← timeDerivSpacetime_vorticity_eq hu z,
    vecCurl_spatialConvection_self_eq (hu_slice.of_le (by simp)) (hdiv z hz)] at hcurl_eq
  change timeDerivSpacetime (vorticity u) z +
    (spatialConvection (fun x ↦ u (x, z.2)) (fun x ↦ vorticity u (x, z.2)) z.1 -
      spatialConvection (fun x ↦ vorticity u (x, z.2)) (fun x ↦ u (x, z.2)) z.1) =
    ν • vecLaplacian (fun x ↦ vorticity u (x, z.2)) z.1 at hcurl_eq
  rw [spatialConvection_curl_self_eq_strain_mul z] at hcurl_eq
  calc
    timeDerivSpacetime (vorticity u) z +
        spatialConvection (fun x ↦ u (x, z.2)) (fun x ↦ vorticity u (x, z.2)) z.1 -
        ν • vecLaplacian (fun x ↦ vorticity u (x, z.2)) z.1 =
      (timeDerivSpacetime (vorticity u) z +
        (spatialConvection (fun x ↦ u (x, z.2)) (fun x ↦ vorticity u (x, z.2)) z.1 -
          velGradMulVec (strainTensor u z) (vorticity u z))) -
        ν • vecLaplacian (fun x ↦ vorticity u (x, z.2)) z.1 +
        velGradMulVec (strainTensor u z) (vorticity u z) := by abel
    _ = velGradMulVec (strainTensor u z) (vorticity u z) := by rw [hcurl_eq, sub_self, zero_add]

/-- Pointwise vorticity-magnitude evolution identity
$(\partial_t + u \cdot \nabla - \nu \Delta) f = \alpha f - \nu f \|\nabla \xi\|_{\mathrm{HS}}^2$
at every point $z \in \mathbb{R}^3 \times [t_0, t_1]$ with $f(z) = \|\omega(z)\| > 0$. -/
theorem vorticityMag_evolution_eq {ν t₀ t₁ : ℝ} {u : Spacetime3 → Vec3} {p : Spacetime3 → ℝ}
    {z : Spacetime3} (hns : IsSmoothNavierStokesOn ν t₀ t₁ u p) (hz : z.2 ∈ Icc t₀ t₁)
    (hpos : 0 < vorticityMag u z) :
    deriv (fun s ↦ vorticityMag u (z.1, s)) z.2 +
      ⟪u z, ∇ (fun y ↦ vorticityMag u (y, z.2)) z.1⟫ -
      ν * Δ (fun y ↦ vorticityMag u (y, z.2)) z.1 =
      stretchingRate u z * vorticityMag u z -
        ν * vorticityMag u z * velGradNormSq (spatialVelGrad (vorticityDir u) z) := by
  have hu : ContDiff ℝ ∞ u := (isSmoothNavierStokesOn_iff.mp hns).1
  let ωs : Vec3 → Vec3 := fun x ↦ vorticity u (x, z.2)
  have hωs_cd : ContDiff ℝ ∞ ωs := (hu.comp (contDiff_id.prodMk contDiff_const)).vecCurl (by simp)
  have hωz_ne : vorticity u z ≠ 0 := norm_pos_iff.mp hpos
  have hf_ne : vorticityMag u z ≠ 0 := hpos.ne'
  have hvort_cd := contDiff_vorticity hu
  -- 1. Time derivative of vorticityMag: ∂_t f = ⟪ξ, ∂_t ω⟫
  have htime : deriv (fun s ↦ vorticityMag u (z.1, s)) z.2 =
      ⟪vorticityDir u z, timeDerivSpacetime (vorticity u) z⟫ := by
    have hωt : DifferentiableAt ℝ (fun s ↦ vorticity u (z.1, s)) z.2 :=
      ((hvort_cd.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)) z.2
    have hnt := hasFDerivAt_norm_comp_of_ne_zero hωt hωz_ne
    have hnt_d := hnt.hasDerivAt
    rw [hωt.hasDerivAt.hasFDerivAt.fderiv] at hnt_d
    have hval : ((‖vorticity u (z.1, z.2)‖)⁻¹ •
        (innerSL ℝ (vorticity u (z.1, z.2))).comp
          (ContinuousLinearMap.toSpanSingleton ℝ (deriv (fun s ↦ vorticity u (z.1, s)) z.2))) 1 =
        ⟪vorticityDir u z, deriv (fun s ↦ vorticity u (z.1, s)) z.2⟫ := by
      simp only [smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.toSpanSingleton_apply, one_smul, innerSL_apply_apply, smul_eq_mul,
        Prod.mk.eta, vorticityDir_def, vorticityMag_def, inner_smul_left, conj_trivial]
    rw [hval] at hnt_d
    exact hnt_d.deriv
  -- 2. Transport term: ⟪u, ∇ f⟫ = ⟪ξ, (u · ∇) ω⟫
  have hconv : ⟪u z, ∇ (fun y ↦ vorticityMag u (y, z.2)) z.1⟫ =
      ⟪vorticityDir u z, spatialConvection (fun x ↦ u (x, z.2)) ωs z.1⟫ := by
    have hωd : DifferentiableAt ℝ ωs z.1 := (hωs_cd.differentiable (by simp)) z.1
    have hnx := hasFDerivAt_norm_comp_of_ne_zero hωd hωz_ne
    have hgj : ∀ j : Fin 3,
        ∇ (fun y ↦ vorticityMag u (y, z.2)) z.1 j =
          ∑ i : Fin 3, vorticityDir u z i * ∇ (fun y ↦ ωs y i) z.1 j := fun j ↦ by
      rw [gradient_apply_eq_fderiv]
      have h1 : fderiv ℝ (fun y ↦ vorticityMag u (y, z.2)) z.1 (single j 1) =
          ⟪vorticityDir u z, fderiv ℝ ωs z.1 (single j 1)⟫ := by
        change fderiv ℝ (fun y ↦ ‖ωs y‖) z.1 (single j 1) = _
        rw [hnx.fderiv]
        simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, smul_eq_mul,
          vorticityDir_def, vorticityMag_def, ωs, Prod.mk.eta, inner_smul_left, conj_trivial]
      rw [h1, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [RCLike.inner_apply, conj_trivial, ← spatialGradVec_apply_eq_fderiv hωd i j,
        spatialGradVec_apply, mul_comm]
    rw [PiLp.inner_apply, PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, spatialConvection_apply, hgj]
    simp_rw [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  -- 3. Laplacian term via Δ(‖ω‖²) = 2 ∑_j ‖Dω(e_j)‖² + 2 ⟪ω, Δω⟫ and Δ(f²) = 2 ‖∇f‖² + 2 f Δf
  have hlap : ⟪vorticityDir u z, vecLaplacian ωs z.1⟫ =
      Δ (fun y ↦ vorticityMag u (y, z.2)) z.1 -
        vorticityMag u z * velGradNormSq (spatialVelGrad (vorticityDir u) z) := by
    let b := basisFun (Fin 3) ℝ
    have hb : ∀ j : Fin 3, b j = single j (1 : ℝ) := fun j ↦ by simp [b]
    have hω_at : ContDiffAt ℝ 2 ωs z.1 := (hωs_cd.of_le (by simp)).contDiffAt
    have hf_at : ContDiffAt ℝ 2 (fun y ↦ ‖ωs y‖) z.1 :=
      (contDiffAt_norm ℝ hωz_ne).comp z.1 hω_at
    have hsq1 : Δ (fun y ↦ ‖ωs y‖ ^ 2) z.1 =
        2 * ∑ j : Fin 3, ‖fderiv ℝ ωs z.1 (b j)‖ ^ 2 + 2 * ⟪ωs z.1, Δ ωs z.1⟫ :=
      hω_at.laplacian_norm_sq b
    have hsq2 : Δ (fun y ↦ ‖ωs y‖ * ‖ωs y‖) z.1 =
        ‖ωs z.1‖ * Δ (fun y ↦ ‖ωs y‖) z.1 +
          2 * ⟪∇ (fun y ↦ ‖ωs y‖) z.1, ∇ (fun y ↦ ‖ωs y‖) z.1⟫ +
          ‖ωs z.1‖ * Δ (fun y ↦ ‖ωs y‖) z.1 :=
      hf_at.laplacian_fun_mul hf_at
    have hfun_sq : (fun y ↦ ‖ωs y‖ ^ 2) = fun y ↦ ‖ωs y‖ * ‖ωs y‖ :=
      funext fun y ↦ sq ‖ωs y‖
    have hhs : ∑ j : Fin 3, ‖fderiv ℝ ωs z.1 (b j)‖ ^ 2 =
        velGradNormSq (spatialGradVec ωs z.1) := by
      have hωd : DifferentiableAt ℝ ωs z.1 := (hωs_cd.differentiable (by simp)) z.1
      rw [velGradNormSq_apply, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hb j, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs, spatialGradVec_apply_eq_fderiv hωd]
    have hlap_vec : Δ ωs z.1 = vecLaplacian ωs z.1 := by
      ext i
      have hc := hω_at.laplacian_CLM_comp_left (l := (proj i : Vec3 →L[ℝ] ℝ))
      have hcomp : (⇑(proj i : Vec3 →L[ℝ] ℝ) ∘ ωs) = fun y ↦ ωs y i := rfl
      rw [vecLaplacian_apply, ← hcomp, hc]
      rfl
    have hpolar := velGradNormSq_eq_grad_norm_sq_add_dir_sq (hωs_cd.of_le (by simp)) hωz_ne
    have hdir_grad : spatialVelGrad (vorticityDir u) z =
        spatialGradVec (vorticityDirVec ωs) z.1 := by
      rw [spatialVelGrad_eq_spatialGradVec]
      rfl
    rw [hfun_sq, hsq2, hhs, hpolar, hlap_vec, real_inner_self_eq_norm_sq] at hsq1
    have hinner_dir : ⟪ωs z.1, vecLaplacian ωs z.1⟫ =
        vorticityMag u z * ⟪vorticityDir u z, vecLaplacian ωs z.1⟫ := by
      have hω_eq : ωs z.1 = vorticityMag u z • vorticityDir u z := by
        change vorticity u z = _
        rw [vorticityDir_def, smul_smul, mul_inv_cancel₀ hf_ne, one_smul]
      rw [hω_eq, real_inner_smul_left]
    have hmag_eq : (fun y ↦ vorticityMag u (y, z.2)) = fun y ↦ ‖ωs y‖ := rfl
    rw [hinner_dir, ← hdir_grad, ← hmag_eq] at hsq1
    have hf_val : ‖ωs z.1‖ = vorticityMag u z := rfl
    rw [hf_val] at hsq1
    have hlin : 2 * vorticityMag u z * ⟪vorticityDir u z, vecLaplacian ωs z.1⟫ =
        2 * vorticityMag u z * (Δ (fun y ↦ vorticityMag u (y, z.2)) z.1 -
          vorticityMag u z * velGradNormSq (spatialVelGrad (vorticityDir u) z)) := by
      linarith
    exact mul_left_cancel₀ (mul_ne_zero two_ne_zero hf_ne) hlin
  -- 4. Stretching rate term: ⟪ξ, S[u] ω⟫ = α f
  have hstretch : ⟪vorticityDir u z, velGradMulVec (strainTensor u z) (vorticity u z)⟫ =
      stretchingRate u z * vorticityMag u z := by
    have hω_eq : ∀ j : Fin 3, vorticity u z j = vorticityMag u z * vorticityDir u z j := fun j ↦ by
      rw [vorticityDir_apply, ← mul_assoc, mul_inv_cancel₀ hf_ne, one_mul]
    rw [PiLp.inner_apply, stretchingRate_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [RCLike.inner_apply, conj_trivial, velGradMulVec_apply, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hω_eq j]
    ring
  -- 5. Combine everything using vorticity_evolution_eq
  have hevol := congr_arg (fun v : Vec3 ↦ ⟪vorticityDir u z, v⟫) (vorticity_evolution_eq hns hz)
  rw [inner_sub_right, inner_add_right, real_inner_smul_right, hstretch] at hevol
  have hωs_eq : (fun x ↦ vorticity u (x, z.2)) = ωs := rfl
  rw [hωs_eq] at hevol
  rw [htime, hconv]
  linear_combination hevol + ν * hlap

/-! ### 4. Threshold and layer-cake dissipation functionals -/

/-- Positive part $(s)_+ = \max(s, 0)$ of a real number $s$. -/
def posPart (s : ℝ) : ℝ := max s 0

lemma posPart_def (s : ℝ) : posPart s = max s 0 := rfl
@[simp, grind =] lemma posPart_apply (s : ℝ) : posPart s = max s 0 := rfl

/-- The positive part $(s)_+$ is always nonnegative. -/
lemma posPart_nonneg (s : ℝ) : 0 ≤ posPart s := le_max_right s 0

/-- For $s \le 0$, the positive part $(s)_+$ vanishes. -/
lemma posPart_of_nonpos {s : ℝ} (hs : s ≤ 0) : posPart s = 0 := max_eq_right hs

/-- For $0 \le s$, the positive part $(s)_+$ equals $s$. -/
lemma posPart_of_nonneg {s : ℝ} (hs : 0 ≤ s) : posPart s = s := max_eq_left hs

/-- Closed-interval space-time slab $\mathbb{R}^3 \times [t_0, t_1]$. -/
def spacetimeSlab (t₀ t₁ : ℝ) : Set Spacetime3 := univ ×ˢ Icc t₀ t₁

lemma spacetimeSlab_def (t₀ t₁ : ℝ) : spacetimeSlab t₀ t₁ = univ ×ˢ Icc t₀ t₁ := rfl

@[simp, grind =] lemma mem_spacetimeSlab_iff {t₀ t₁ : ℝ} {z : Spacetime3} :
    z ∈ spacetimeSlab t₀ t₁ ↔ z.2 ∈ Icc t₀ t₁ := by simp [spacetimeSlab]

/-- Vorticity-magnitude superlevel slab
$\{(x, t) \in \mathbb{R}^3 \times [t_0, t_1] \mid a < \|\omega(x, t)\|\}$ above threshold $a$. -/
def superlevelSlab (u : Spacetime3 → Vec3) (t₀ t₁ a : ℝ) : Set Spacetime3 :=
  {z : Spacetime3 | z.2 ∈ Icc t₀ t₁ ∧ a < vorticityMag u z}

lemma superlevelSlab_def (u : Spacetime3 → Vec3) (t₀ t₁ a : ℝ) :
    superlevelSlab u t₀ t₁ a = {z : Spacetime3 | z.2 ∈ Icc t₀ t₁ ∧ a < vorticityMag u z} := rfl

@[simp, grind =] lemma mem_superlevelSlab_iff {u : Spacetime3 → Vec3} {t₀ t₁ a : ℝ}
    {z : Spacetime3} :
    z ∈ superlevelSlab u t₀ t₁ a ↔ z.2 ∈ Icc t₀ t₁ ∧ a < vorticityMag u z := Iff.rfl

/-- Endpoint-corrected threshold stretching functional $\widehat{Q}_I(a)$ on
$I = [t_0, t_1]$ at amplitude level $a \in \mathbb{R}$. -/
def thresholdFunctional (u : Spacetime3 → Vec3) (t₀ t₁ a : ℝ) : ℝ :=
  (∫ z in superlevelSlab u t₀ t₁ a, stretchingRate u z * vorticityMag u z) -
    ((∫ x : Vec3, posPart (vorticityMag u (x, t₁) - a)) -
      ∫ x : Vec3, posPart (vorticityMag u (x, t₀) - a))

lemma thresholdFunctional_def (u : Spacetime3 → Vec3) (t₀ t₁ a : ℝ) :
    thresholdFunctional u t₀ t₁ a =
      (∫ z in superlevelSlab u t₀ t₁ a, stretchingRate u z * vorticityMag u z) -
        ((∫ x : Vec3, posPart (vorticityMag u (x, t₁) - a)) -
          ∫ x : Vec3, posPart (vorticityMag u (x, t₀) - a)) := rfl

@[simp, grind =] lemma thresholdFunctional_apply (u : Spacetime3 → Vec3) (t₀ t₁ a : ℝ) :
    thresholdFunctional u t₀ t₁ a =
      (∫ z in superlevelSlab u t₀ t₁ a, stretchingRate u z * vorticityMag u z) -
        ((∫ x : Vec3, posPart (vorticityMag u (x, t₁) - a)) -
          ∫ x : Vec3, posPart (vorticityMag u (x, t₀) - a)) := rfl

/-- Viscous threshold dissipation functional combining bulk directional dissipation on $\{f > a\}$
and normalized two-dimensional Euclidean Hausdorff surface dissipation on $\{f = a\}$. -/
def thresholdDissipation (ν : ℝ) (u : Spacetime3 → Vec3) (t₀ t₁ a : ℝ) : ℝ :=
  ν * (∫ z in superlevelSlab u t₀ t₁ a,
      vorticityMag u z * velGradNormSq (spatialVelGrad (vorticityDir u) z)) +
    ν * ∫ t in Icc t₀ t₁, ∫ x in {x : Vec3 | vorticityMag u (x, t) = a},
      ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖ ∂μHE[2]

lemma thresholdDissipation_def (ν : ℝ) (u : Spacetime3 → Vec3) (t₀ t₁ a : ℝ) :
    thresholdDissipation ν u t₀ t₁ a =
      ν * (∫ z in superlevelSlab u t₀ t₁ a,
          vorticityMag u z * velGradNormSq (spatialVelGrad (vorticityDir u) z)) +
        ν * ∫ t in Icc t₀ t₁, ∫ x in {x : Vec3 | vorticityMag u (x, t) = a},
          ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖ ∂μHE[2] := rfl

@[simp, grind =] lemma thresholdDissipation_apply (ν : ℝ) (u : Spacetime3 → Vec3) (t₀ t₁ a : ℝ) :
    thresholdDissipation ν u t₀ t₁ a =
      ν * (∫ z in superlevelSlab u t₀ t₁ a,
          vorticityMag u z * velGradNormSq (spatialVelGrad (vorticityDir u) z)) +
        ν * ∫ t in Icc t₀ t₁, ∫ x in {x : Vec3 | vorticityMag u (x, t) = a},
          ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖ ∂μHE[2] := rfl

/-- Localized moving-cutoff threshold functional $\widehat{Q}_{I,\varphi}(a)$ with smooth space-time
weight $\varphi : \mathbb{R}^3 \times \mathbb{R} \to \mathbb{R}$. -/
def localizedThresholdFunctional (ν : ℝ) (u : Spacetime3 → Vec3) (φ : Spacetime3 → ℝ)
    (t₀ t₁ a : ℝ) : ℝ :=
  (∫ z in superlevelSlab u t₀ t₁ a, φ z * stretchingRate u z * vorticityMag u z) -
    ((∫ x : Vec3, φ (x, t₁) * posPart (vorticityMag u (x, t₁) - a)) -
      ∫ x : Vec3, φ (x, t₀) * posPart (vorticityMag u (x, t₀) - a)) +
    ∫ z in spacetimeSlab t₀ t₁, posPart (vorticityMag u z - a) *
      (deriv (fun s ↦ φ (z.1, s)) z.2 + ⟪u z, ∇ (fun y ↦ φ (y, z.2)) z.1⟫ +
        ν * Δ (fun y ↦ φ (y, z.2)) z.1)

lemma localizedThresholdFunctional_def (ν : ℝ) (u : Spacetime3 → Vec3) (φ : Spacetime3 → ℝ)
    (t₀ t₁ a : ℝ) :
    localizedThresholdFunctional ν u φ t₀ t₁ a =
      (∫ z in superlevelSlab u t₀ t₁ a, φ z * stretchingRate u z * vorticityMag u z) -
        ((∫ x : Vec3, φ (x, t₁) * posPart (vorticityMag u (x, t₁) - a)) -
          ∫ x : Vec3, φ (x, t₀) * posPart (vorticityMag u (x, t₀) - a)) +
        ∫ z in spacetimeSlab t₀ t₁, posPart (vorticityMag u z - a) *
          (deriv (fun s ↦ φ (z.1, s)) z.2 + ⟪u z, ∇ (fun y ↦ φ (y, z.2)) z.1⟫ +
            ν * Δ (fun y ↦ φ (y, z.2)) z.1) := rfl

@[simp, grind =]
lemma localizedThresholdFunctional_apply (ν : ℝ) (u : Spacetime3 → Vec3) (φ : Spacetime3 → ℝ)
    (t₀ t₁ a : ℝ) :
    localizedThresholdFunctional ν u φ t₀ t₁ a =
      (∫ z in superlevelSlab u t₀ t₁ a, φ z * stretchingRate u z * vorticityMag u z) -
        ((∫ x : Vec3, φ (x, t₁) * posPart (vorticityMag u (x, t₁) - a)) -
          ∫ x : Vec3, φ (x, t₀) * posPart (vorticityMag u (x, t₀) - a)) +
        ∫ z in spacetimeSlab t₀ t₁, posPart (vorticityMag u z - a) *
          (deriv (fun s ↦ φ (z.1, s)) z.2 + ⟪u z, ∇ (fun y ↦ φ (y, z.2)) z.1⟫ +
            ν * Δ (fun y ↦ φ (y, z.2)) z.1) := rfl

/-- Localized viscous threshold dissipation functional weighted by a space-time cutoff $\varphi$. -/
def localizedThresholdDissipation (ν : ℝ) (u : Spacetime3 → Vec3) (φ : Spacetime3 → ℝ)
    (t₀ t₁ a : ℝ) : ℝ :=
  ν * (∫ z in superlevelSlab u t₀ t₁ a,
      φ z * vorticityMag u z * velGradNormSq (spatialVelGrad (vorticityDir u) z)) +
    ν * ∫ t in Icc t₀ t₁, ∫ x in {x : Vec3 | vorticityMag u (x, t) = a},
      φ (x, t) * ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖ ∂μHE[2]

lemma localizedThresholdDissipation_def (ν : ℝ) (u : Spacetime3 → Vec3) (φ : Spacetime3 → ℝ)
    (t₀ t₁ a : ℝ) :
    localizedThresholdDissipation ν u φ t₀ t₁ a =
      ν * (∫ z in superlevelSlab u t₀ t₁ a,
          φ z * vorticityMag u z * velGradNormSq (spatialVelGrad (vorticityDir u) z)) +
        ν * ∫ t in Icc t₀ t₁, ∫ x in {x : Vec3 | vorticityMag u (x, t) = a},
          φ (x, t) * ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖ ∂μHE[2] := rfl

@[simp, grind =]
lemma localizedThresholdDissipation_apply (ν : ℝ) (u : Spacetime3 → Vec3) (φ : Spacetime3 → ℝ)
    (t₀ t₁ a : ℝ) :
    localizedThresholdDissipation ν u φ t₀ t₁ a =
      ν * (∫ z in superlevelSlab u t₀ t₁ a,
          φ z * vorticityMag u z * velGradNormSq (spatialVelGrad (vorticityDir u) z)) +
        ν * ∫ t in Icc t₀ t₁, ∫ x in {x : Vec3 | vorticityMag u (x, t) = a},
          φ (x, t) * ‖∇ (fun y ↦ vorticityMag u (y, t)) x‖ ∂μHE[2] := rfl

/-- Extended nonnegative weighted threshold integral
$\widehat{\mathfrak{Q}}_{p,I} = \int_0^\infty a^{p-2} \widehat{Q}_I(a)\,da \in [0, \infty]$. -/
def weightedThresholdIntegral (p : ℝ) (u : Spacetime3 → Vec3) (t₀ t₁ : ℝ) : ℝ≥0∞ :=
  ∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal (a ^ (p - 2) * thresholdFunctional u t₀ t₁ a)

lemma weightedThresholdIntegral_def (p : ℝ) (u : Spacetime3 → Vec3) (t₀ t₁ : ℝ) :
    weightedThresholdIntegral p u t₀ t₁ =
      ∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal (a ^ (p - 2) * thresholdFunctional u t₀ t₁ a) := rfl

@[simp, grind =] lemma weightedThresholdIntegral_apply (p : ℝ) (u : Spacetime3 → Vec3) (t₀ t₁ : ℝ) :
    weightedThresholdIntegral p u t₀ t₁ =
      ∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal (a ^ (p - 2) * thresholdFunctional u t₀ t₁ a) := rfl

/-- Real-valued Bochner weighted threshold integral
$\int_0^\infty a^{p-2} \widehat{Q}_I(a)\,da \in \mathbb{R}$. -/
def weightedThresholdReal (p : ℝ) (u : Spacetime3 → Vec3) (t₀ t₁ : ℝ) : ℝ :=
  ∫ a in Ioi (0 : ℝ), a ^ (p - 2) * thresholdFunctional u t₀ t₁ a

lemma weightedThresholdReal_def (p : ℝ) (u : Spacetime3 → Vec3) (t₀ t₁ : ℝ) :
    weightedThresholdReal p u t₀ t₁ =
      ∫ a in Ioi (0 : ℝ), a ^ (p - 2) * thresholdFunctional u t₀ t₁ a := rfl

@[simp, grind =] lemma weightedThresholdReal_apply (p : ℝ) (u : Spacetime3 → Vec3) (t₀ t₁ : ℝ) :
    weightedThresholdReal p u t₀ t₁ =
      ∫ a in Ioi (0 : ℝ), a ^ (p - 2) * thresholdFunctional u t₀ t₁ a := rfl

/-- Extended nonnegative dissipative layer-cake functional
$\frac{\nu}{p-1}\iint_I f^p \|\nabla\xi\|_{\mathrm{HS}}^2 + \nu \iint_I f^{p-2} \|\nabla f\|^2$
valued in $[0, \infty]$. -/
def dissipativeLayerCake (ν p : ℝ) (u : Spacetime3 → Vec3) (t₀ t₁ : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (ν / (p - 1)) * (∫⁻ z in spacetimeSlab t₀ t₁,
      ENNReal.ofReal (vorticityMag u z ^ p * velGradNormSq (spatialVelGrad (vorticityDir u) z))) +
    ENNReal.ofReal ν * ∫⁻ z in spacetimeSlab t₀ t₁,
      ENNReal.ofReal (vorticityMag u z ^ (p - 2) * ‖∇ (fun y ↦ vorticityMag u (y, z.2)) z.1‖ ^ 2)

lemma dissipativeLayerCake_def (ν p : ℝ) (u : Spacetime3 → Vec3) (t₀ t₁ : ℝ) :
    dissipativeLayerCake ν p u t₀ t₁ =
      ENNReal.ofReal (ν / (p - 1)) * (∫⁻ z in spacetimeSlab t₀ t₁, ENNReal.ofReal
          (vorticityMag u z ^ p * velGradNormSq (spatialVelGrad (vorticityDir u) z))) +
        ENNReal.ofReal ν * ∫⁻ z in spacetimeSlab t₀ t₁, ENNReal.ofReal
          (vorticityMag u z ^ (p - 2) * ‖∇ (fun y ↦ vorticityMag u (y, z.2)) z.1‖ ^ 2) := rfl

@[simp, grind =] lemma dissipativeLayerCake_apply (ν p : ℝ) (u : Spacetime3 → Vec3) (t₀ t₁ : ℝ) :
    dissipativeLayerCake ν p u t₀ t₁ =
      ENNReal.ofReal (ν / (p - 1)) * (∫⁻ z in spacetimeSlab t₀ t₁, ENNReal.ofReal
          (vorticityMag u z ^ p * velGradNormSq (spatialVelGrad (vorticityDir u) z))) +
        ENNReal.ofReal ν * ∫⁻ z in spacetimeSlab t₀ t₁, ENNReal.ofReal
          (vorticityMag u z ^ (p - 2) * ‖∇ (fun y ↦ vorticityMag u (y, z.2)) z.1‖ ^ 2) := rfl

/-- Real-valued dissipative layer-cake functional
$\frac{\nu}{p-1}\iint_I f^p \|\nabla\xi\|_{\mathrm{HS}}^2 + \nu \iint_I f^{p-2} \|\nabla f\|^2$. -/
def dissipativeLayerCakeReal (ν p : ℝ) (u : Spacetime3 → Vec3) (t₀ t₁ : ℝ) : ℝ :=
  (ν / (p - 1)) * (∫ z in spacetimeSlab t₀ t₁,
      vorticityMag u z ^ p * velGradNormSq (spatialVelGrad (vorticityDir u) z)) +
    ν * ∫ z in spacetimeSlab t₀ t₁,
      vorticityMag u z ^ (p - 2) * ‖∇ (fun y ↦ vorticityMag u (y, z.2)) z.1‖ ^ 2

lemma dissipativeLayerCakeReal_def (ν p : ℝ) (u : Spacetime3 → Vec3) (t₀ t₁ : ℝ) :
    dissipativeLayerCakeReal ν p u t₀ t₁ =
      (ν / (p - 1)) * (∫ z in spacetimeSlab t₀ t₁,
          vorticityMag u z ^ p * velGradNormSq (spatialVelGrad (vorticityDir u) z)) +
        ν * ∫ z in spacetimeSlab t₀ t₁,
          vorticityMag u z ^ (p - 2) * ‖∇ (fun y ↦ vorticityMag u (y, z.2)) z.1‖ ^ 2 := rfl

@[simp, grind =]
lemma dissipativeLayerCakeReal_apply (ν p : ℝ) (u : Spacetime3 → Vec3) (t₀ t₁ : ℝ) :
    dissipativeLayerCakeReal ν p u t₀ t₁ =
      (ν / (p - 1)) * (∫ z in spacetimeSlab t₀ t₁,
          vorticityMag u z ^ p * velGradNormSq (spatialVelGrad (vorticityDir u) z)) +
        ν * ∫ z in spacetimeSlab t₀ t₁,
          vorticityMag u z ^ (p - 2) * ‖∇ (fun y ↦ vorticityMag u (y, z.2)) z.1‖ ^ 2 := rfl

end Papers.arxiv_2605_01873
