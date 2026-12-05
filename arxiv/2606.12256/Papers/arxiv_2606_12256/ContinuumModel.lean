module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. F. P. ten Eikelder, A. Brunk, "Symmetric
   structure-preserving discretization of N-phase incompressible fluid mixtures with arbitrary
   density ratios", arXiv:2606.12256, https://arxiv.org/abs/2606.12256. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_12256.AlgebraicStructure
public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomainGreen
public import PaperLib.Analysis.PDE.IncompressibleFluid
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Calculus.ParametricFDeriv

/-!
# Continuum Formulation and Structural Identities of the N-Phase NSCH System

Continuum differential operators, strong `2N + 2` formulations, Korteweg stress identity,
energy-dissipation evolution laws, and mixture-aware hierarchy reductions for the N-phase
Navier--Stokes--Cahn--Hilliard (NSCH) mixture model (`arXiv:2606.12256v1`), proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff InnerProductSpace Matrix Topology

namespace Papers.arxiv_2606_12256

open TauCeti.PDE (directionalConvection divVec)

local notation:max "Euc " d:arg => EuclideanSpace ℝ (Fin d)

/-! ### 1. Continuum differential and constitutive operators -/

section Operators
variable {N d : ℕ}

/-- Spatial Jacobian matrix `(∇u)_{ij} = ∂_j u_i` of a vector field on `ℝ^d`. -/
def jacobianMatrix (u : Euc d → Euc d) (x : Euc d) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ fderiv ℝ (fun y ↦ u y i) x (EuclideanSpace.single j 1)
theorem jacobianMatrix_def : jacobianMatrix (d := d) = fun u x ↦
    Matrix.of fun i j ↦ fderiv ℝ (fun y ↦ u y i) x (EuclideanSpace.single j 1) := by rfl
@[simp] theorem jacobianMatrix_apply (u : Euc d → Euc d) (x : Euc d) (i j : Fin d) :
    jacobianMatrix u x i j = fderiv ℝ (fun y ↦ u y i) x (EuclideanSpace.single j 1) := by rfl

/-- Trace of the spatial Jacobian matrix equals the divergence for differentiable fields. -/
theorem trace_jacobianMatrix {u : Euc d → Euc d} {x : Euc d} (hu : DifferentiableAt ℝ u x) :
    Matrix.trace (jacobianMatrix u x) = divVec u x := by
  rw [TauCeti.PDE.divVec_eq_sum_single hu]; rfl

/-- Row-wise divergence `(div M)_i = ∑_j ∂_j M_{ij}` of a matrix field. -/
def divMatrix (M : Euc d → Matrix (Fin d) (Fin d) ℝ) (x : Euc d) : Euc d :=
  WithLp.toLp 2 fun i ↦ divVec (fun y ↦ WithLp.toLp 2 fun j ↦ M y i j) x
theorem divMatrix_def : divMatrix (d := d) = fun M x ↦
    WithLp.toLp 2 fun i ↦ divVec (fun y ↦ WithLp.toLp 2 fun j ↦ M y i j) x := by rfl
@[simp] theorem divMatrix_apply (M : Euc d → Matrix (Fin d) (Fin d) ℝ) (x : Euc d) (i : Fin d) :
    divMatrix M x i = divVec (fun y ↦ WithLp.toLp 2 fun j ↦ M y i j) x := by rfl

/-- Matrix-vector product `(S v)_i = ∑_j S_{ij} v_j` on `ℝ^d`. -/
def stressVecMul (S : Matrix (Fin d) (Fin d) ℝ) (v : Euc d) : Euc d :=
  WithLp.toLp 2 fun i ↦ ∑ j : Fin d, S i j * v j
theorem stressVecMul_def :
    stressVecMul (d := d) = fun S v ↦ WithLp.toLp 2 fun i ↦ ∑ j : Fin d, S i j * v j := by rfl
@[simp] theorem stressVecMul_apply (S : Matrix (Fin d) (Fin d) ℝ) (v : Euc d) (i : Fin d) :
    stressVecMul S v i = ∑ j : Fin d, S i j * v j := by rfl

/-- Transposed vector-tensor product `(vᵀ K)_j = ∑_i v_i K_{ij}` on `ℝ^d`. -/
def vecTransposeMulTensor (K : Matrix (Fin d) (Fin d) ℝ) (v : Euc d) : Euc d :=
  WithLp.toLp 2 fun j ↦ ∑ i : Fin d, v i * K i j
theorem vecTransposeMulTensor_def : vecTransposeMulTensor (d := d) =
    fun K v ↦ WithLp.toLp 2 fun j ↦ ∑ i : Fin d, v i * K i j := by rfl
@[simp] theorem vecTransposeMulTensor_apply (K : Matrix (Fin d) (Fin d) ℝ) (v : Euc d)
    (j : Fin d) : vecTransposeMulTensor K v j = ∑ i : Fin d, v i * K i j := by rfl

/-- For a symmetric tensor `Sᵀ = S`, `stressVecMul S v = vecTransposeMulTensor S v`. -/
theorem stressVecMul_eq_vecTransposeMulTensor_of_transpose_eq {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : Sᵀ = S) (v : Euc d) : stressVecMul S v = vecTransposeMulTensor S v := by
  ext j; simp only [stressVecMul_apply, vecTransposeMulTensor_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hji : S j i = S i j := by
    simpa [Matrix.transpose_apply] using (congr_fun (congr_fun hS j) i).symm
  rw [hji, mul_comm]

/-- Tensor outer product `(u ⊗ w)_{ij} = u_i w_j` of two Euclidean vectors. -/
def vecOuter (u w : Euc d) : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j ↦ u i * w j
theorem vecOuter_def : vecOuter (d := d) = fun u w ↦ Matrix.of fun i j ↦ u i * w j := by rfl
@[simp] theorem vecOuter_apply (u w : Euc d) (i j : Fin d) :
    vecOuter u w i j = u i * w j := by rfl

/-- Material time derivative `∂_t f + v · ∇f` along a velocity field `v`. -/
def materialDeriv (v : ℝ → Euc d → Euc d) (f : ℝ → Euc d → ℝ) (t : ℝ) (x : Euc d) : ℝ :=
  deriv (fun s ↦ f s x) t + ⟪v t x, gradient (f t) x⟫_ℝ
theorem materialDeriv_def : materialDeriv (d := d) =
    fun v f t x ↦ deriv (fun s ↦ f s x) t + ⟪v t x, gradient (f t) x⟫_ℝ := by rfl
@[simp] theorem materialDeriv_apply (v : ℝ → Euc d → Euc d) (f : ℝ → Euc d → ℝ) (t : ℝ)
    (x : Euc d) :
    materialDeriv v f t x = deriv (fun s ↦ f s x) t + ⟪v t x, gradient (f t) x⟫_ℝ := by rfl

/-- Gravitational body force vector `-g • j`. -/
def gravBodyForce (gGrav : ℝ) (jVec : Euc d) : Euc d := (-gGrav) • jVec
theorem gravBodyForce_def : gravBodyForce (d := d) = fun gGrav jVec ↦ (-gGrav) • jVec := by rfl
@[simp] theorem gravBodyForce_apply (gGrav : ℝ) (jVec : Euc d) :
    gravBodyForce gGrav jVec = (-gGrav) • jVec := by rfl

/-- Modified chemical potential `g_α = ρ_α⁻¹ * (μ_α + λ)`. -/
def chemPotG (ρ : Fin N → ℝ) (μ : Fin N → ℝ → Euc d → ℝ) (lam : ℝ → Euc d → ℝ) (α : Fin N)
    (t : ℝ) (x : Euc d) : ℝ := (ρ α)⁻¹ * (μ α t x + lam t x)
theorem chemPotG_def :
    chemPotG (N := N) (d := d) = fun ρ μ lam α t x ↦ (ρ α)⁻¹ * (μ α t x + lam t x) := by rfl
@[simp] theorem chemPotG_apply (ρ : Fin N → ℝ) (μ : Fin N → ℝ → Euc d → ℝ) (lam : ℝ → Euc d → ℝ)
    (α : Fin N) (t : ℝ) (x : Euc d) :
    chemPotG ρ μ lam α t x = (ρ α)⁻¹ * (μ α t x + lam t x) := by rfl

/-- Spatial phase diffusive flux field `J_α(x) = -∑_β M_{αβ}(φ(x)) ∇g_β(x)`. -/
def phaseDiffusiveFlux (m : Fin N → Fin N → ℝ) (φ g : Fin N → Euc d → ℝ) (α : Fin N)
    (x : Euc d) : Euc d := diffusiveFlux m (fun γ ↦ φ γ x) (fun β ↦ gradient (g β) x) α
theorem phaseDiffusiveFlux_def : phaseDiffusiveFlux (N := N) (d := d) =
    fun m φ g α x ↦ diffusiveFlux m (fun γ ↦ φ γ x) (fun β ↦ gradient (g β) x) α := by rfl
@[simp] theorem phaseDiffusiveFlux_apply (m : Fin N → Fin N → ℝ) (φ g : Fin N → Euc d → ℝ)
    (α : Fin N) (x : Euc d) : phaseDiffusiveFlux m φ g α x =
      -∑ β : Fin N, mobilityMatrix m (fun γ ↦ φ γ x) α β • gradient (g β) x := by
  change diffusiveFlux m (fun γ ↦ φ γ x) (fun β ↦ gradient (g β) x) α = _; rw [diffusiveFlux_eq]

/-- Fréchet partial derivative `∂Ψ / ∂φ_α` of a Helmholtz free-energy density. -/
def partialPsiPhi (ψ : (Fin N → ℝ) → (Fin N → Euc d) → ℝ) (φ : Fin N → ℝ) (gφ : Fin N → Euc d)
    (α : Fin N) : ℝ := fderiv ℝ (fun p ↦ ψ p gφ) φ (Pi.single α 1)
theorem partialPsiPhi_def : partialPsiPhi (N := N) (d := d) =
    fun ψ φ gφ α ↦ fderiv ℝ (fun p ↦ ψ p gφ) φ (Pi.single α 1) := by rfl
@[simp] theorem partialPsiPhi_apply (ψ : (Fin N → ℝ) → (Fin N → Euc d) → ℝ) (φ : Fin N → ℝ)
    (gφ : Fin N → Euc d) (α : Fin N) :
    partialPsiPhi ψ φ gφ α = fderiv ℝ (fun p ↦ ψ p gφ) φ (Pi.single α 1) := by rfl

/-- Fréchet partial gradient `∂Ψ / ∂(∇φ_α)` of a Helmholtz free-energy density. -/
def partialPsiGrad (ψ : (Fin N → ℝ) → (Fin N → Euc d) → ℝ) (φ : Fin N → ℝ) (gφ : Fin N → Euc d)
    (α : Fin N) : Euc d := (InnerProductSpace.toDual ℝ (Euc d)).symm
  ((fderiv ℝ (fun q ↦ ψ φ q) gφ).comp (ContinuousLinearMap.single ℝ (fun _ : Fin N ↦ Euc d) α))
theorem partialPsiGrad_def : partialPsiGrad (N := N) (d := d) = fun ψ φ gφ α ↦
    (InnerProductSpace.toDual ℝ (Euc d)).symm ((fderiv ℝ (fun q ↦ ψ φ q) gφ).comp
      (ContinuousLinearMap.single ℝ (fun _ : Fin N ↦ Euc d) α)) := by rfl
@[simp] theorem inner_partialPsiGrad_left (ψ : (Fin N → ℝ) → (Fin N → Euc d) → ℝ) (φ : Fin N → ℝ)
    (gφ : Fin N → Euc d) (α : Fin N) (w : Euc d) : ⟪partialPsiGrad ψ φ gφ α, w⟫_ℝ =
      fderiv ℝ (fun q ↦ ψ φ q) gφ (ContinuousLinearMap.single ℝ (fun _ : Fin N ↦ Euc d) α w) :=
  by rw [partialPsiGrad_def, InnerProductSpace.toDual_symm_apply]; rfl

/-- Korteweg stress tensor `((∑_α φ_α μ_α - Ψ) I + ∑_α ∇φ_α ⊗ ∂Ψ / ∂(∇φ_α))`. -/
def kortewegTensor (ψ : (Fin N → ℝ) → (Fin N → Euc d) → ℝ) (φ μ : Fin N → Euc d → ℝ)
    (x : Euc d) : Matrix (Fin d) (Fin d) ℝ :=
  ((∑ α, φ α x * μ α x) - ψ (fun α ↦ φ α x) (fun α ↦ gradient (φ α) x)) • 1 + ∑ α,
    vecOuter (gradient (φ α) x) (partialPsiGrad ψ (fun γ ↦ φ γ x) (fun γ ↦ gradient (φ γ) x) α)
theorem kortewegTensor_def (ψ : (Fin N → ℝ) → (Fin N → Euc d) → ℝ) (φ μ : Fin N → Euc d → ℝ)
    (x : Euc d) : kortewegTensor ψ φ μ x =
      ((∑ α, φ α x * μ α x) - ψ (fun α ↦ φ α x) (fun α ↦ gradient (φ α) x)) • 1 + ∑ α,
        vecOuter (gradient (φ α) x)
          (partialPsiGrad ψ (fun γ ↦ φ γ x) (fun γ ↦ gradient (φ γ) x) α) := by rfl

/-- Modified Korteweg stress tensor `((∑_α g_α ρ_α φ_α - Ψ) I + ∑_α ∇φ_α ⊗ ∂Ψ / ∂(∇φ_α))`. -/
def modifiedKortewegTensor (ρ : Fin N → ℝ) (ψ : (Fin N → ℝ) → (Fin N → Euc d) → ℝ)
    (φ g : Fin N → Euc d → ℝ) (x : Euc d) : Matrix (Fin d) (Fin d) ℝ :=
  ((∑ α, g α x * partialDensity ρ (fun γ ↦ φ γ x) α) -
    ψ (fun α ↦ φ α x) (fun α ↦ gradient (φ α) x)) • 1 + ∑ α,
    vecOuter (gradient (φ α) x) (partialPsiGrad ψ (fun γ ↦ φ γ x) (fun γ ↦ gradient (φ γ) x) α)
theorem modifiedKortewegTensor_def (ρ : Fin N → ℝ) (ψ : (Fin N → ℝ) → (Fin N → Euc d) → ℝ)
    (φ g : Fin N → Euc d → ℝ) (x : Euc d) : modifiedKortewegTensor ρ ψ φ g x =
      ((∑ α, g α x * partialDensity ρ (fun γ ↦ φ γ x) α) -
          ψ (fun α ↦ φ α x) (fun α ↦ gradient (φ α) x)) • 1 + ∑ α,
        vecOuter (gradient (φ α) x)
          (partialPsiGrad ψ (fun γ ↦ φ γ x) (fun γ ↦ gradient (φ γ) x) α) := by rfl

/-- Total Cahn--Hilliard Helmholtz free-energy density `ψ₀(φ) + gradientEnergy ε₀ κ gφ`. -/
def cahnHilliardFreeEnergy (ψ₀ : (Fin N → ℝ) → ℝ) (ε₀ : ℝ) (κ : Fin N → Fin N → ℝ)
    (φ : Fin N → ℝ) (gφ : Fin N → Euc d) : ℝ := ψ₀ φ + gradientEnergy ε₀ κ gφ
theorem cahnHilliardFreeEnergy_def (ψ₀ : (Fin N → ℝ) → ℝ) (ε₀ : ℝ) (κ : Fin N → Fin N → ℝ) :
    cahnHilliardFreeEnergy (d := d) ψ₀ ε₀ κ = fun φ gφ ↦ ψ₀ φ + gradientEnergy ε₀ κ gφ := by rfl
@[simp] theorem cahnHilliardFreeEnergy_apply (ψ₀ : (Fin N → ℝ) → ℝ) (ε₀ : ℝ)
    (κ : Fin N → Fin N → ℝ) (φ : Fin N → ℝ) (gφ : Fin N → Euc d) :
    cahnHilliardFreeEnergy ψ₀ ε₀ κ φ gφ = ψ₀ φ + gradientEnergy ε₀ κ gφ := by rfl

private theorem diff_toLp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → Fin d → ℝ} {x : E} (hF : ∀ i, DifferentiableAt ℝ (fun y ↦ F y i) x) :
    DifferentiableAt ℝ (fun y ↦ WithLp.toLp 2 (F y)) x :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm.differentiableAt.comp x (differentiableAt_pi.mpr hF)

private theorem diff_coord {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → Euc d} {x : E} (hF : DifferentiableAt ℝ F x) (i : Fin d) :
    DifferentiableAt ℝ (fun y ↦ F y i) x :=
  (EuclideanSpace.proj i : Euc d →L[ℝ] ℝ).differentiableAt.comp x hF

private theorem grad_apply {f : Euc d → ℝ} {x : Euc d} (hf : DifferentiableAt ℝ f x) (i : Fin d) :
    gradient f x i = fderiv ℝ f x (EuclideanSpace.single i 1) := by
  rw [(hasGradientAt_iff_hasFDerivAt.mp hf.hasGradientAt).fderiv,
    InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_right]; simp

private theorem diff_grad {u : Euc d → ℝ} {x : Euc d} (hu : ContDiffAt ℝ 2 u x) :
    DifferentiableAt ℝ (gradient u) x :=
  (hu.gradient_right (m := 1) (by norm_num)).differentiableAt one_ne_zero

private theorem cd_space {u : ℝ → Euc d → ℝ} {t : ℝ} {x : Euc d}
    (hu : ContDiffAt ℝ 2 (Function.uncurry u) (t, x)) : ContDiffAt ℝ 2 (u t) x :=
  hu.comp x (contDiffAt_const.prodMk contDiffAt_id)

private theorem diff_time {u : ℝ → Euc d → ℝ} {t : ℝ} {x : Euc d}
    (hu : ContDiffAt ℝ 2 (Function.uncurry u) (t, x)) : DifferentiableAt ℝ (fun s ↦ u s x) t :=
  (TauCeti.hasDerivAt_parameterCurve_uncurry (hu.differentiableAt (by simp))).differentiableAt

private theorem diff_totalDensity (ρ : Fin N → ℝ) {φ : Fin N → Euc d → ℝ} {x : Euc d}
    (hφ : ∀ α, DifferentiableAt ℝ (φ α) x) :
    DifferentiableAt ℝ (fun y ↦ totalDensity ρ (fun α ↦ φ α y)) x := by
  simp_rw [totalDensity_apply]; exact DifferentiableAt.fun_sum fun α _ ↦ (hφ α).const_mul (ρ α)

private theorem symm_snd_partials {u : Euc d → ℝ} {x : Euc d} (hu : ContDiffAt ℝ 2 u x)
    (i : Fin d) :
    fderiv ℝ (gradient u) x (EuclideanSpace.single i 1) = gradient (fun y ↦ gradient u y i) x := by
  have hfd := (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  let dualInv := (InnerProductSpace.toDual ℝ (Euc d)).symm.toContinuousLinearEquiv
    |>.toContinuousLinearMap
  have hev : (fun y ↦ gradient u y i) =ᶠ[𝓝 x]
      fun y ↦ fderiv ℝ u y (EuclideanSpace.single i 1) := by
    filter_upwards [hu.eventually (by simp)] with y hy
    exact grad_apply ((hy : ContDiffAt ℝ 2 u y).differentiableAt (by simp)) i
  have hstep : fderiv ℝ (fun y ↦ fderiv ℝ u y (EuclideanSpace.single i 1)) x =
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).comp
        (fderiv ℝ (fderiv ℝ u) x) :=
    ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).hasFDerivAt.comp
      x hfd.hasFDerivAt).fderiv
  ext j
  rw [grad_apply (diff_coord (diff_grad hu) i) j, hev.fderiv_eq, hstep,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    ← (hu.isSymmSndFDerivAt (by simp)).eq (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)]
  rw [← show ⟪fderiv ℝ (gradient u) x (EuclideanSpace.single i 1),
        EuclideanSpace.single j 1⟫_ℝ = (fderiv ℝ (gradient u) x (EuclideanSpace.single i 1)) j by
      rw [EuclideanSpace.inner_single_right]; simp]
  have hfd_g : HasFDerivAt (gradient u) (dualInv.comp (fderiv ℝ (fderiv ℝ u) x)) x :=
    dualInv.hasFDerivAt.comp x hfd.hasFDerivAt
  rw [hfd_g.fderiv, ContinuousLinearMap.comp_apply]
  exact InnerProductSpace.toDual_symm_apply

private theorem grad_const_mul_add {a : ℝ} {f g : Euc d → ℝ} {x : Euc d}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    gradient (fun y ↦ a * (f y + g y)) x = a • (gradient f x + gradient g x) := by
  change gradient (a • (f + g)) x = _
  rw [TauCeti.gradient_const_smul, TauCeti.gradient_add hf hg]; simp

private theorem divVec_zero_field (x : Euc d) : divVec (0 : Euc d → Euc d) x = 0 := by
  rw [TauCeti.PDE.divVec_eq_sum_orthonormalBasis (EuclideanSpace.basisFun (Fin d) ℝ)]; simp

private theorem divVec_const_smul_fun {c : ℝ} {F : Euc d → Euc d} {x : Euc d}
    (hF : DifferentiableAt ℝ F x) : divVec (fun y ↦ c • F y) x = c * divVec F x := by
  rw [TauCeti.PDE.divVec_smul_fun (differentiableAt_const c) hF,
    show gradient (fun _ : Euc d ↦ c) x = 0 by simp, inner_zero_left, zero_add]

private theorem diff_partialPsiGrad_comp {ψ : (Fin N → ℝ) → (Fin N → Euc d) → ℝ}
    {φ : Fin N → Euc d → ℝ} {x : Euc d}
    (hψ : ContDiffAt ℝ 2 (Function.uncurry ψ) (fun γ ↦ φ γ x, fun γ ↦ gradient (φ γ) x))
    (hφ : ∀ γ, ContDiffAt ℝ 2 (φ γ) x) (α : Fin N) :
    DifferentiableAt ℝ
      (fun y ↦ partialPsiGrad ψ (fun γ ↦ φ γ y) (fun γ ↦ gradient (φ γ) y) α) x := by
  have hpq : DifferentiableAt ℝ (fun y ↦ (fun γ ↦ φ γ y, fun γ ↦ gradient (φ γ) y)) x :=
    (differentiableAt_pi.mpr fun γ ↦ (hφ γ).differentiableAt (by simp)).prodMk
      (differentiableAt_pi.mpr fun γ ↦ diff_grad (hφ γ))
  have hfd_psi := (hψ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have hnhd : ∀ᶠ y in 𝓝 x,
      DifferentiableAt ℝ (Function.uncurry ψ) (fun γ ↦ φ γ y, fun γ ↦ gradient (φ γ) y) := by
    filter_upwards [hpq.continuousAt.preimage_mem_nhds (hψ.eventually (by simp))] with y hy
    change ContDiffAt ℝ 2 (Function.uncurry ψ) _ at hy
    exact hy.differentiableAt (by norm_num)
  refine diff_toLp fun j ↦ ?_
  let ev := ContinuousLinearMap.apply ℝ ℝ ((0 : Fin N → ℝ),
    ContinuousLinearMap.single ℝ (fun _ : Fin N ↦ Euc d) α (EuclideanSpace.single j (1 : ℝ)))
  have heq : (fun y ↦ partialPsiGrad ψ (fun γ ↦ φ γ y) (fun γ ↦ gradient (φ γ) y) α j) =ᶠ[𝓝 x]
      fun y ↦ ev (fderiv ℝ (Function.uncurry ψ) (fun γ ↦ φ γ y, fun γ ↦ gradient (φ γ) y)) := by
    filter_upwards [hnhd] with y hy
    have hq : fderiv ℝ (fun q ↦ ψ (fun γ ↦ φ γ y) q) (fun γ ↦ gradient (φ γ) y) =
        (fderiv ℝ (Function.uncurry ψ) (fun γ ↦ φ γ y, fun γ ↦ gradient (φ γ) y)).comp
          ((0 : (Fin N → Euc d) →L[ℝ] (Fin N → ℝ)).prod (ContinuousLinearMap.id ℝ _)) :=
      (hy.hasFDerivAt.comp _ ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _))).fderiv
    have hin : partialPsiGrad ψ (fun γ ↦ φ γ y) (fun γ ↦ gradient (φ γ) y) α j =
        ⟪partialPsiGrad ψ (fun γ ↦ φ γ y) (fun γ ↦ gradient (φ γ) y) α,
          EuclideanSpace.single j 1⟫_ℝ := by rw [EuclideanSpace.inner_single_right]; simp
    rw [hin, inner_partialPsiGrad_left, hq]; rfl
  exact (ev.hasFDerivAt.comp x
    (hfd_psi.hasFDerivAt.comp x hpq.hasFDerivAt)).differentiableAt.congr_of_eventuallyEq heq

/-- Product rule for `div(vᵀ K) = K : ∇v + v · div K`. -/
theorem divVec_vecTransposeMulTensor {K : Euc d → Matrix (Fin d) (Fin d) ℝ} {v : Euc d → Euc d}
    {x : Euc d} (hK : ∀ i j, DifferentiableAt ℝ (fun y ↦ K y i j) x)
    (hv : DifferentiableAt ℝ v x) :
    divVec (fun y ↦ vecTransposeMulTensor (K y) (v y)) x =
      frobeniusInner (K x) (jacobianMatrix v x) + ⟪v x, divMatrix K x⟫_ℝ := by
  have hrow := fun i ↦ diff_toLp (fun j ↦ hK i j); have hvi := diff_coord hv
  have hsum : (fun y ↦ vecTransposeMulTensor (K y) (v y)) =
      fun y ↦ ∑ i : Fin d, v y i • (WithLp.toLp 2 fun j ↦ K y i j) := by
    ext y j; simp [vecTransposeMulTensor_apply]
  rw [hsum, TauCeti.PDE.divVec_sum Finset.univ
    (F := fun i y ↦ v y i • (WithLp.toLp 2 fun j ↦ K y i j)) (fun i _ ↦ (hvi i).smul (hrow i))]
  have hterm : ∀ i : Fin d, divVec (fun y ↦ v y i • (WithLp.toLp 2 fun j ↦ K y i j)) x =
      (∑ j : Fin d, K x i j * jacobianMatrix v x i j) + v x i * divMatrix K x i := fun i ↦ by
    rw [TauCeti.PDE.divVec_smul_fun (hvi i) (hrow i), divMatrix_apply]; congr 1
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    exact Finset.sum_congr rfl fun j _ ↦ by
      simp only [star_trivial, grad_apply (hvi i) j, jacobianMatrix_apply]
  simp_rw [hterm, Finset.sum_add_distrib, frobeniusInner_apply]; congr 1
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]

/-- Product rule for `div(S v) = S : ∇v + v · div S` for symmetric `S`. -/
theorem divVec_stressVecMul_of_symm {S : Euc d → Matrix (Fin d) (Fin d) ℝ} {v : Euc d → Euc d}
    {x : Euc d} (hS_symm : ∀ y, (S y)ᵀ = S y)
    (hS : ∀ i j, DifferentiableAt ℝ (fun y ↦ S y i j) x) (hv : DifferentiableAt ℝ v x) :
    divVec (fun y ↦ stressVecMul (S y) (v y)) x =
      frobeniusInner (S x) (jacobianMatrix v x) + ⟪v x, divMatrix S x⟫_ℝ := by
  rw [funext fun y ↦ stressVecMul_eq_vecTransposeMulTensor_of_transpose_eq (hS_symm y) (v y)]
  exact divVec_vecTransposeMulTensor hS hv

/-- Row-wise divergence of `r • (u ⊗ w)` equals `div(r • w) • u + r • (w · ∇)u`. -/
theorem divMatrix_smul_vecOuter {r : Euc d → ℝ} {u w : Euc d → Euc d} {x : Euc d}
    (hr : DifferentiableAt ℝ r x) (hu : DifferentiableAt ℝ u x) (hw : DifferentiableAt ℝ w x) :
    divMatrix (fun y ↦ r y • vecOuter (u y) (w y)) x =
      divVec (fun y ↦ r y • w y) x • u x + r x • directionalConvection w u x := by
  ext i; rw [divMatrix_apply]
  have hrow : (fun y ↦ WithLp.toLp 2 fun j ↦ (r y • vecOuter (u y) (w y)) i j) =
      fun y ↦ u y i • (r y • w y) := by ext y j; simp [vecOuter_apply, mul_left_comm]
  have hui := diff_coord hu i
  rw [hrow, TauCeti.PDE.divVec_smul_fun (F := fun y ↦ r y • w y) hui (hr.smul hw)]
  have hconv : ⟪gradient (fun y ↦ u y i) x, r x • w x⟫_ℝ = r x * directionalConvection w u x i := by
    have hci := (EuclideanSpace.proj i : Euc d →L[ℝ] ℝ).hasFDerivAt.comp x hu.hasFDerivAt
    rw [real_inner_smul_right, ← InnerProductSpace.toDual_apply_apply,
      ← (hasGradientAt_iff_hasFDerivAt.mp hui.hasGradientAt).fderiv,
      show (fun y ↦ u y i) = (EuclideanSpace.proj i : Euc d →L[ℝ] ℝ) ∘ u from rfl,
      hci.fderiv, TauCeti.PDE.directionalConvection_apply]; rfl
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hconv]
  ring

/-- Total Fréchet derivative decomposition of `Function.uncurry ψ`. -/
theorem fderiv_uncurry_psi_apply {ψ : (Fin N → ℝ) → (Fin N → Euc d) → ℝ} {φ : Fin N → ℝ}
    {gφ : Fin N → Euc d} (hψ : DifferentiableAt ℝ (Function.uncurry ψ) (φ, gφ))
    (dp : Fin N → ℝ) (dq : Fin N → Euc d) :
    fderiv ℝ (Function.uncurry ψ) (φ, gφ) (dp, dq) =
      ∑ α : Fin N, partialPsiPhi ψ φ gφ α * dp α +
        ∑ α : Fin N, ⟪partialPsiGrad ψ φ gφ α, dq α⟫_ℝ := by
  have hp := (HasFDerivAt.comp (f := fun p : Fin N → ℝ ↦ (p, gφ)) (g := Function.uncurry ψ) φ
    hψ.hasFDerivAt ((hasFDerivAt_id φ).prodMk (hasFDerivAt_const gφ φ))).fderiv
  have hq := (HasFDerivAt.comp (f := fun q : Fin N → Euc d ↦ (φ, q)) (g := Function.uncurry ψ) gφ
    hψ.hasFDerivAt ((hasFDerivAt_const φ gφ).prodMk (hasFDerivAt_id gφ))).fderiv
  rw [show (dp, dq) = (dp, 0) + (0, dq) by simp, map_add]; congr 1
  · have hdp : dp = ∑ α : Fin N, dp α • Pi.single α (1 : ℝ) := by ext β; simp [Pi.single_apply]
    conv_lhs =>
      rw [show fderiv ℝ (Function.uncurry ψ) (φ, gφ) (dp, 0) =
          fderiv ℝ (fun p ↦ ψ p gφ) φ dp by
          rw [show (fun p ↦ ψ p gφ) = Function.uncurry ψ ∘ fun p ↦ (p, gφ) from rfl, hp]; rfl,
        hdp, map_sum]
    exact Finset.sum_congr rfl fun α _ ↦ by
      rw [map_smul, smul_eq_mul, mul_comm, partialPsiPhi_apply]
  · have hdq : dq = ∑ α : Fin N, ContinuousLinearMap.single ℝ (fun _ : Fin N ↦ Euc d) α (dq α) :=
      by ext β i; simp [Pi.single_apply]
    conv_lhs =>
      rw [show fderiv ℝ (Function.uncurry ψ) (φ, gφ) (0, dq) =
          fderiv ℝ (fun q ↦ ψ φ q) gφ dq by
          rw [show (fun q ↦ ψ φ q) = Function.uncurry ψ ∘ fun q ↦ (φ, q) from rfl, hq]; rfl,
        hdq, map_sum]
    exact Finset.sum_congr rfl fun α _ ↦ by rw [inner_partialPsiGrad_left]

/-- Bulk partial derivative of the Cahn--Hilliard free energy. -/
theorem partialPsiPhi_cahnHilliardFreeEnergy (ψ₀ : (Fin N → ℝ) → ℝ) (ε₀ : ℝ)
    (κ : Fin N → Fin N → ℝ) (φ : Fin N → ℝ) (gφ : Fin N → Euc d) (α : Fin N) :
    partialPsiPhi (cahnHilliardFreeEnergy ψ₀ ε₀ κ) φ gφ α = fderiv ℝ ψ₀ φ (Pi.single α 1) := by
  simp only [partialPsiPhi_apply, cahnHilliardFreeEnergy_apply, fderiv_add_const]

private theorem hasFDerivAt_gradientEnergy (ε₀ : ℝ) (κ : Fin N → Fin N → ℝ) (gφ : Fin N → Euc d) :
    HasFDerivAt (gradientEnergy ε₀ κ) ((ε₀ / 2) • ∑ γ : Fin N, ∑ δ : Fin N, κ γ δ •
      ((fderivInnerCLM ℝ (gφ γ, gφ δ)).comp
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ Euc d) γ).prod
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ Euc d) δ)))) gφ := by
  rw [funext (gradientEnergy_def (E := Euc d) ε₀ κ)]
  refine (HasFDerivAt.fun_sum fun γ _ ↦ HasFDerivAt.fun_sum fun δ _ ↦ ?_).const_mul (ε₀ / 2)
  exact (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ Euc d) γ).hasFDerivAt.inner ℝ
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ Euc d) δ).hasFDerivAt).const_mul _)

/-- Gradient partial derivative of the Cahn--Hilliard free energy for symmetric `κ`. -/
theorem partialPsiGrad_cahnHilliardFreeEnergy (ψ₀ : (Fin N → ℝ) → ℝ) (ε₀ : ℝ)
    {κ : Fin N → Fin N → ℝ} (hκ : ∀ α β, κ α β = κ β α) (φ : Fin N → ℝ) (gφ : Fin N → Euc d)
    (α : Fin N) : partialPsiGrad (cahnHilliardFreeEnergy ψ₀ ε₀ κ) φ gφ α =
      ε₀ • ∑ β : Fin N, κ α β • gφ β := by
  apply ext_inner_right ℝ; intro w; rw [inner_partialPsiGrad_left]
  have hfd := (hasFDerivAt_gradientEnergy ε₀ κ gφ).const_add (ψ₀ φ)
  rw [← show (fun q : Fin N → Euc d ↦ cahnHilliardFreeEnergy ψ₀ ε₀ κ φ q) =
      fun q ↦ ψ₀ φ + gradientEnergy ε₀ κ q from funext fun q ↦ cahnHilliardFreeEnergy_apply ..]
    at hfd
  rw [hfd.fderiv]
  simp only [smul_apply, sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.proj_apply,
    ContinuousLinearMap.single_apply, fderivInnerCLM_apply, smul_eq_mul, Pi.single_apply, mul_add,
    Finset.sum_add_distrib]
  have s1 : ∑ γ, ∑ δ, κ γ δ * ⟪gφ γ, if δ = α then w else 0⟫_ℝ = ∑ β, κ α β * ⟪gφ β, w⟫_ℝ :=
    Finset.sum_congr rfl fun β _ ↦ by
      rw [Finset.sum_eq_single α (fun _ _ h ↦ by simp [h]) (fun h ↦ absurd (Finset.mem_univ α) h)]
      simp [hκ β α]
  have s2 : ∑ γ, ∑ δ, κ γ δ * ⟪if γ = α then w else 0, gφ δ⟫_ℝ = ∑ β, κ α β * ⟪gφ β, w⟫_ℝ := by
    rw [Finset.sum_eq_single α (fun _ _ h ↦ by simp [h]) (fun h ↦ absurd (Finset.mem_univ α) h)]
    exact Finset.sum_congr rfl fun β _ ↦ by simp [real_inner_comm]
  rw [s1, s2, real_inner_smul_left, sum_inner]; simp only [real_inner_smul_left]; ring

/-- Symmetry of the Cahn--Hilliard Korteweg stress tensor for symmetric `κ`. -/
theorem kortewegTensor_cahnHilliard_transpose_eq (ψ₀ : (Fin N → ℝ) → ℝ) (ε₀ : ℝ)
    {κ : Fin N → Fin N → ℝ} (hκ : ∀ α β, κ α β = κ β α) (φ μ : Fin N → Euc d → ℝ) (x : Euc d) :
    (kortewegTensor (cahnHilliardFreeEnergy ψ₀ ε₀ κ) φ μ x)ᵀ =
      kortewegTensor (cahnHilliardFreeEnergy ψ₀ ε₀ κ) φ μ x := by
  ext i j
  simp only [Matrix.transpose_apply, kortewegTensor_def, Matrix.add_apply, Matrix.smul_apply,
    Matrix.one_apply, Matrix.sum_apply, vecOuter_apply, smul_eq_mul,
    partialPsiGrad_cahnHilliardFreeEnergy ψ₀ ε₀ hκ, WithLp.ofLp_smul, WithLp.ofLp_sum,
    Pi.smul_apply, Finset.sum_apply]
  congr 1; · by_cases hij : i = j <;> simp [hij, eq_comm]
  · simp_rw [Finset.mul_sum, mul_left_comm _ ε₀]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ by rw [hκ β α]; ring

/-- Chemical potential formula for the Cahn--Hilliard free energy on `C²` phase fields. -/
theorem cahnHilliard_chemPot_eq (ψ₀ : (Fin N → ℝ) → ℝ) (ε₀ : ℝ) {κ : Fin N → Fin N → ℝ}
    (hκ : ∀ α β, κ α β = κ β α) {φ : Fin N → Euc d → ℝ} {x : Euc d}
    (hφ : ∀ β, ContDiffAt ℝ 2 (φ β) x) (α : Fin N) :
    partialPsiPhi (cahnHilliardFreeEnergy ψ₀ ε₀ κ)
        (fun γ ↦ φ γ x) (fun γ ↦ gradient (φ γ) x) α -
      divVec (fun y ↦ partialPsiGrad (cahnHilliardFreeEnergy ψ₀ ε₀ κ)
        (fun γ ↦ φ γ y) (fun γ ↦ gradient (φ γ) y) α) x =
      fderiv ℝ ψ₀ (fun γ ↦ φ γ x) (Pi.single α 1) -
        ε₀ * ∑ β : Fin N, κ α β * Laplacian.laplacian (φ β) x := by
  rw [partialPsiPhi_cahnHilliardFreeEnergy]; congr 1
  simp_rw [partialPsiGrad_cahnHilliardFreeEnergy ψ₀ ε₀ hκ]
  have hg_d := fun β ↦ diff_grad (hφ β)
  rw [divVec_const_smul_fun (F := fun y ↦ ∑ β : Fin N, κ α β • gradient (φ β) y)
      (DifferentiableAt.fun_sum (u := Finset.univ) fun β _ ↦ (hg_d β).const_smul (κ α β)),
    TauCeti.PDE.divVec_sum Finset.univ (F := fun β y ↦ κ α β • gradient (φ β) y)
      (fun β _ ↦ (hg_d β).const_smul (κ α β))]
  congr 1; refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [divVec_const_smul_fun (hg_d β), TauCeti.PDE.divVec_gradient_eq_laplacian (hφ β)]

/-- Row-wise divergence of the Korteweg tensor equals `∑_α φ_α ∇μ_α` when
`μ_α = ∂_{φ_α} Ψ - div(∂_{∇φ_α} Ψ)`. -/
theorem divMatrix_kortewegTensor_eq_sum_smul_gradient {ψ : (Fin N → ℝ) → (Fin N → Euc d) → ℝ}
    {φ μ : Fin N → Euc d → ℝ} {x : Euc d}
    (hψ : ContDiffAt ℝ 2 (Function.uncurry ψ) (fun γ ↦ φ γ x, fun γ ↦ gradient (φ γ) x))
    (hφ : ∀ α, ContDiffAt ℝ 2 (φ α) x) (hμ : ∀ α, DifferentiableAt ℝ (μ α) x)
    (hchem : ∀ α, μ α x = partialPsiPhi ψ (fun γ ↦ φ γ x) (fun γ ↦ gradient (φ γ) x) α -
      divVec (fun y ↦ partialPsiGrad ψ (fun γ ↦ φ γ y) (fun γ ↦ gradient (φ γ) y) α) x) :
    divMatrix (kortewegTensor ψ φ μ) x = ∑ α : Fin N, φ α x • gradient (μ α) x := by
  let p := fun α y ↦ partialPsiGrad ψ (fun γ ↦ φ γ y) (fun γ ↦ gradient (φ γ) y) α
  let E := fun y ↦ (∑ α, φ α y * μ α y) - ψ (fun α ↦ φ α y) (fun α ↦ gradient (φ α) y)
  have hφ_d := fun α ↦ (hφ α).differentiableAt (by simp)
  have hg_d := fun α ↦ diff_grad (hφ α); have hψ_d := hψ.differentiableAt (by simp)
  have hPsi_hfd : HasFDerivAt (fun y ↦ ψ (fun α ↦ φ α y) (fun α ↦ gradient (φ α) y))
      ((fderiv ℝ (Function.uncurry ψ) (fun γ ↦ φ γ x, fun γ ↦ gradient (φ γ) x)).comp
        ((ContinuousLinearMap.pi fun α ↦ fderiv ℝ (φ α) x).prod
          (ContinuousLinearMap.pi fun α ↦ fderiv ℝ (gradient (φ α)) x))) x :=
    show HasFDerivAt ((Function.uncurry ψ) ∘ _) _ x from
      hψ_d.hasFDerivAt.comp x ((hasFDerivAt_pi.mpr fun α ↦ (hφ_d α).hasFDerivAt).prodMk
        (hasFDerivAt_pi.mpr fun α ↦ (hg_d α).hasFDerivAt))
  have hprod : HasFDerivAt (fun y ↦ ∑ α, φ α y * μ α y) (∑ α,
      ((fderiv ℝ (φ α) x).smulRight (μ α x) + (fderiv ℝ (μ α) x).smulRight (φ α x))) x := by
    convert HasFDerivAt.fun_sum fun α _ ↦ (hφ_d α).hasFDerivAt.mul (hμ α).hasFDerivAt using 1
    ext v; simp only [sum_apply, add_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
      smul_eq_mul]; exact Finset.sum_congr rfl fun α _ ↦ by ring
  have hE_d : DifferentiableAt ℝ E x := (hprod.fun_sub hPsi_hfd).differentiableAt
  have hp_d := fun α ↦ diff_partialPsiGrad_comp hψ hφ α
  ext i; rw [divMatrix_apply]
  have hrow : (fun y ↦ WithLp.toLp 2 fun j ↦ kortewegTensor ψ φ μ y i j) =
      fun y ↦ E y • EuclideanSpace.single i (1 : ℝ) + ∑ α, (gradient (φ α) y i) • p α y := by
    ext y j; simp only [kortewegTensor_def, E, p, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, Matrix.sum_apply, vecOuter_apply, WithLp.ofLp_add, WithLp.ofLp_smul,
      WithLp.ofLp_sum, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
      PiLp.single_apply]
    congr 1; by_cases hij : i = j <;> simp [hij, eq_comm]
  rw [hrow, TauCeti.PDE.divVec_add (F := fun y ↦ E y • EuclideanSpace.single i (1 : ℝ))
      (G := fun y ↦ ∑ α, (gradient (φ α) y i) • p α y) (hE_d.smul (differentiableAt_const _))
      (DifferentiableAt.fun_sum (u := Finset.univ) fun α _ ↦
        (diff_coord (hg_d α) i).smul (hp_d α)),
    TauCeti.PDE.divVec_smul_fun (f := E) (F := fun _ ↦ EuclideanSpace.single i (1 : ℝ))
      hE_d (differentiableAt_const _),
    show divVec (fun _ : Euc d ↦ EuclideanSpace.single i (1 : ℝ)) x = 0 by
      rw [TauCeti.PDE.divVec_eq_sum_single (differentiableAt_const _)]; simp,
    mul_zero, add_zero, EuclideanSpace.inner_single_right, one_mul, starRingEnd_apply,
    star_trivial, grad_apply hE_d i, (hprod.fun_sub hPsi_hfd).fderiv]
  simp only [sub_apply, sum_apply, add_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, smul_eq_mul]
  rw [fderiv_uncurry_psi_apply hψ_d]; simp only [ContinuousLinearMap.pi_apply]
  rw [TauCeti.PDE.divVec_sum Finset.univ (F := fun α y ↦ (gradient (φ α) y i) • p α y)
    (fun α _ ↦ (diff_coord (hg_d α) i).smul (hp_d α))]
  have hdt : ∀ α, divVec (fun y ↦ (gradient (φ α) y i) • p α y) x =
      ⟪p α x, fderiv ℝ (gradient (φ α)) x (EuclideanSpace.single i 1)⟫_ℝ +
        fderiv ℝ (φ α) x (EuclideanSpace.single i 1) * divVec (p α) x := fun α ↦ by
    rw [TauCeti.PDE.divVec_smul_fun (diff_coord (hg_d α) i) (hp_d α),
      ← symm_snd_partials (hφ α) i, real_inner_comm, grad_apply (hφ_d α) i]
  simp_rw [hdt, Finset.sum_add_distrib]
  have hc : (∑ α, fderiv ℝ (φ α) x (EuclideanSpace.single i 1) * μ α x) -
      (∑ α, partialPsiPhi ψ (fun γ ↦ φ γ x) (fun γ ↦ gradient (φ γ) x) α *
        fderiv ℝ (φ α) x (EuclideanSpace.single i 1)) +
      (∑ α, fderiv ℝ (φ α) x (EuclideanSpace.single i 1) * divVec (p α) x) = 0 := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun α _ ↦ by rw [hchem α]; ring
  rw [show (∑ α : Fin N, φ α x • gradient (μ α) x) i =
      ∑ α : Fin N, φ α x * fderiv ℝ (μ α) x (EuclideanSpace.single i 1) by
        simp [grad_apply (hμ _) i],
    ← show ∑ α, fderiv ℝ (μ α) x (EuclideanSpace.single i 1) * φ α x =
      ∑ α, φ α x * fderiv ℝ (μ α) x (EuclideanSpace.single i 1) from
      Finset.sum_congr rfl fun α _ ↦ mul_comm _ _]
  dsimp only [p] at *; linarith

/-- Korteweg stress identity: under `∑_α φ_α = 1` on open `Ω` and `g_α = ρ_α⁻¹ (μ_α + λ)`
(`ρ_α ≠ 0`), `div K + ∇λ = ∑_α (ρ_α φ_α) ∇g_α`. -/
theorem korteweg_identity {Ω : Set (Euc d)} (hΩ : IsOpen Ω) {ρ : Fin N → ℝ} (hρ : ∀ α, ρ α ≠ 0)
    {ψ : (Fin N → ℝ) → (Fin N → Euc d) → ℝ} {φ μ g : Fin N → Euc d → ℝ} {lam : Euc d → ℝ}
    {x : Euc d} (hx : x ∈ Ω)
    (hψ : ContDiffAt ℝ 2 (Function.uncurry ψ) (fun γ ↦ φ γ x, fun γ ↦ gradient (φ γ) x))
    (hφ : ∀ α, ContDiffAt ℝ 2 (φ α) x) (hμ : ∀ α, DifferentiableAt ℝ (μ α) x)
    (hlam : DifferentiableAt ℝ lam x) (hsat : ∑ α : Fin N, φ α x = 1)
    (hchem : ∀ α, μ α x = partialPsiPhi ψ (fun γ ↦ φ γ x) (fun γ ↦ gradient (φ γ) x) α -
      divVec (fun y ↦ partialPsiGrad ψ (fun γ ↦ φ γ y) (fun γ ↦ gradient (φ γ) y) α) x)
    (hg : ∀ α, ∀ y ∈ Ω, g α y = (ρ α)⁻¹ * (μ α y + lam y)) :
    divMatrix (kortewegTensor ψ φ μ) x + gradient lam x =
      ∑ α : Fin N, partialDensity ρ (fun β ↦ φ β x) α • gradient (g α) x := by
  rw [divMatrix_kortewegTensor_eq_sum_smul_gradient hψ hφ hμ hchem]
  have hgrad_g : ∀ α, ρ α • gradient (g α) x = gradient (μ α) x + gradient lam x := fun α ↦ by
    have hev : g α =ᶠ[𝓝 x] fun y ↦ (ρ α)⁻¹ * (μ α y + lam y) :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ω, hΩ.mem_nhds hx, hg α⟩
    rw [hev.gradient.eq_of_nhds, grad_const_mul_add (hμ α) hlam, smul_smul,
      mul_inv_cancel₀ (hρ α), one_smul]
  calc (∑ α, φ α x • gradient (μ α) x) + gradient lam x
      = (∑ α, φ α x • gradient (μ α) x) + (∑ α, φ α x) • gradient lam x := by rw [hsat, one_smul]
    _ = ∑ α, φ α x • (gradient (μ α) x + gradient lam x) := by
          rw [Finset.sum_smul, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun α _ ↦ (smul_add _ _ _).symm
    _ = ∑ α, partialDensity ρ (fun β ↦ φ β x) α • gradient (g α) x :=
          Finset.sum_congr rfl fun α _ ↦ by
            rw [← hgrad_g α, partialDensity_apply, mul_comm, mul_smul]

/-- Pure-phase incompressibility: if `φ` takes values in the Gibbs simplex on open `Ω` and
`φ α₀ = 1` on `Ω`, then `div v + ∑_α ρ_α⁻¹ div J_α = 0` implies `div v = 0` on `Ω`. -/
theorem divVec_eq_zero_of_purePhase {Ω : Set (Euc d)} (hΩ : IsOpen Ω) (ρ : Fin N → ℝ)
    (m : Fin N → Fin N → ℝ) {v : Euc d → Euc d} {φ g : Fin N → Euc d → ℝ} {α₀ : Fin N}
    (hsimpl : ∀ y ∈ Ω,
      (fun γ ↦ φ γ y) ∈ Set.range (fun t : Convexity.StdSimplex ℝ (Fin N) ↦ ⇑t.weights))
    (hpure : ∀ y ∈ Ω, φ α₀ y = 1) {x : Euc d} (hx : x ∈ Ω)
    (hdiv : divVec v x + ∑ α : Fin N, (ρ α)⁻¹ * divVec (phaseDiffusiveFlux m φ g α) x = 0) :
    divVec v x = 0 := by
  have hJ : ∀ α, divVec (phaseDiffusiveFlux m φ g α) x = 0 := fun α ↦ by
    have hev : phaseDiffusiveFlux m φ g α =ᶠ[𝓝 x] 0 :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ω, hΩ.mem_nhds hx, fun y hy ↦ by
        rw [phaseDiffusiveFlux_def]
        exact congr_fun (diffusiveFlux_eq_zero_of_purePhase m (hsimpl y hy) (hpure y hy) _) α⟩
    rw [TauCeti.PDE.divVec_eq_sum_orthonormalBasis (EuclideanSpace.basisFun (Fin d) ℝ),
      hev.fderiv_eq]; simp
  simp_rw [hJ, mul_zero, Finset.sum_const_zero, add_zero] at hdiv; exact hdiv

end Operators

/-! ### 2. Strong `2N + 2` systems and exact momentum equivalence -/

section StrongSystems
variable {N d : ℕ}

/-- Strong momentum balance residual in conservative chemical-potential variables `(v, φ, λ, μ)`. -/
def sys2MomResidual (ρ : Fin N → ℝ) (ν barLam gGrav : ℝ) (jVec : Euc d) (v : ℝ → Euc d → Euc d)
    (φ : Fin N → ℝ → Euc d → ℝ) (lam : ℝ → Euc d → ℝ) (μ : Fin N → ℝ → Euc d → ℝ) (t : ℝ)
    (x : Euc d) : Euc d :=
  deriv (fun s ↦ totalDensity ρ (fun α ↦ φ α s x) • v s x) t +
    divMatrix (fun y ↦ totalDensity ρ (fun α ↦ φ α t y) • vecOuter (v t y) (v t y)) x +
    (∑ β, φ β t x • gradient (μ β t) x) + gradient (lam t) x -
    divMatrix (fun y ↦ viscousStress ν barLam (jacobianMatrix (v t) y)) x -
    totalDensity ρ (fun α ↦ φ α t x) • gravBodyForce gGrav jVec
theorem sys2MomResidual_def : sys2MomResidual (N := N) (d := d) = fun ρ ν barLam gGrav jVec v φ
    lam μ t x ↦ deriv (fun s ↦ totalDensity ρ (fun α ↦ φ α s x) • v s x) t +
    divMatrix (fun y ↦ totalDensity ρ (fun α ↦ φ α t y) • vecOuter (v t y) (v t y)) x +
    (∑ β, φ β t x • gradient (μ β t) x) + gradient (lam t) x -
    divMatrix (fun y ↦ viscousStress ν barLam (jacobianMatrix (v t) y)) x -
    totalDensity ρ (fun α ↦ φ α t x) • gravBodyForce gGrav jVec := by rfl
@[simp] theorem sys2MomResidual_apply (ρ : Fin N → ℝ) (ν barLam gGrav : ℝ) (jVec : Euc d)
    (v : ℝ → Euc d → Euc d) (φ : Fin N → ℝ → Euc d → ℝ) (lam : ℝ → Euc d → ℝ)
    (μ : Fin N → ℝ → Euc d → ℝ) (t : ℝ) (x : Euc d) :
    sys2MomResidual ρ ν barLam gGrav jVec v φ lam μ t x =
      deriv (fun s ↦ totalDensity ρ (fun α ↦ φ α s x) • v s x) t +
      divMatrix (fun y ↦ totalDensity ρ (fun α ↦ φ α t y) • vecOuter (v t y) (v t y)) x +
      (∑ β, φ β t x • gradient (μ β t) x) + gradient (lam t) x -
      divMatrix (fun y ↦ viscousStress ν barLam (jacobianMatrix (v t) y)) x -
      totalDensity ρ (fun α ↦ φ α t x) • gravBodyForce gGrav jVec := by rfl

/-- Strong phase mass-balance residual in `(v, φ, λ, μ)` variables. -/
def sys2MassResidual (ρ : Fin N → ℝ) (m : Fin N → Fin N → ℝ) (v : ℝ → Euc d → Euc d)
    (φ : Fin N → ℝ → Euc d → ℝ) (lam : ℝ → Euc d → ℝ) (μ : Fin N → ℝ → Euc d → ℝ) (α : Fin N)
    (t : ℝ) (x : Euc d) : ℝ :=
  deriv (fun s ↦ φ α s x) t + divVec (fun y ↦ φ α t y • v t y) x +
    (ρ α)⁻¹ * divVec (phaseDiffusiveFlux m (fun γ ↦ φ γ t) (fun β ↦ chemPotG ρ μ lam β t) α) x
theorem sys2MassResidual_def : sys2MassResidual (N := N) (d := d) = fun ρ m v φ lam μ α t x ↦
    deriv (fun s ↦ φ α s x) t + divVec (fun y ↦ φ α t y • v t y) x + (ρ α)⁻¹ *
      divVec (phaseDiffusiveFlux m (fun γ ↦ φ γ t) (fun β ↦ chemPotG ρ μ lam β t) α) x := by rfl
@[simp] theorem sys2MassResidual_apply (ρ : Fin N → ℝ) (m : Fin N → Fin N → ℝ)
    (v : ℝ → Euc d → Euc d) (φ : Fin N → ℝ → Euc d → ℝ) (lam : ℝ → Euc d → ℝ)
    (μ : Fin N → ℝ → Euc d → ℝ) (α : Fin N) (t : ℝ) (x : Euc d) :
    sys2MassResidual ρ m v φ lam μ α t x = deriv (fun s ↦ φ α s x) t +
      divVec (fun y ↦ φ α t y • v t y) x + (ρ α)⁻¹ *
        divVec (phaseDiffusiveFlux m (fun γ ↦ φ γ t) (fun β ↦ chemPotG ρ μ lam β t) α) x := by
  rfl

/-- Strong volume-averaged divergence residual in `(v, φ, λ, μ)` variables. -/
def sys2DivResidual (ρ : Fin N → ℝ) (m : Fin N → Fin N → ℝ) (v : ℝ → Euc d → Euc d)
    (φ : Fin N → ℝ → Euc d → ℝ) (lam : ℝ → Euc d → ℝ) (μ : Fin N → ℝ → Euc d → ℝ) (t : ℝ)
    (x : Euc d) : ℝ := divVec (v t) x +
  ∑ α, (ρ α)⁻¹ * divVec (phaseDiffusiveFlux m (fun γ ↦ φ γ t) (fun β ↦ chemPotG ρ μ lam β t) α) x
theorem sys2DivResidual_def : sys2DivResidual (N := N) (d := d) = fun ρ m v φ lam μ t x ↦
    divVec (v t) x + ∑ α, (ρ α)⁻¹ *
      divVec (phaseDiffusiveFlux m (fun γ ↦ φ γ t) (fun β ↦ chemPotG ρ μ lam β t) α) x := by rfl
@[simp] theorem sys2DivResidual_apply (ρ : Fin N → ℝ) (m : Fin N → Fin N → ℝ)
    (v : ℝ → Euc d → Euc d) (φ : Fin N → ℝ → Euc d → ℝ) (lam : ℝ → Euc d → ℝ)
    (μ : Fin N → ℝ → Euc d → ℝ) (t : ℝ) (x : Euc d) :
    sys2DivResidual ρ m v φ lam μ t x = divVec (v t) x + ∑ α, (ρ α)⁻¹ *
      divVec (phaseDiffusiveFlux m (fun γ ↦ φ γ t) (fun β ↦ chemPotG ρ μ lam β t) α) x := by rfl

/-- Strong chemical-potential residual `μ_α - ∂_{φ_α} Ψ + div(∂_{∇φ_α} Ψ)`. -/
def sys2ChemResidual (ψ : (Fin N → ℝ) → (Fin N → Euc d) → ℝ) (φ μ : Fin N → ℝ → Euc d → ℝ)
    (α : Fin N) (t : ℝ) (x : Euc d) : ℝ :=
  μ α t x - partialPsiPhi ψ (fun γ ↦ φ γ t x) (fun γ ↦ gradient (φ γ t) x) α +
    divVec (fun y ↦ partialPsiGrad ψ (fun γ ↦ φ γ t y) (fun γ ↦ gradient (φ γ t) y) α) x
theorem sys2ChemResidual_def : sys2ChemResidual (N := N) (d := d) = fun ψ φ μ α t x ↦
    μ α t x - partialPsiPhi ψ (fun γ ↦ φ γ t x) (fun γ ↦ gradient (φ γ t) x) α +
      divVec (fun y ↦ partialPsiGrad ψ (fun γ ↦ φ γ t y) (fun γ ↦ gradient (φ γ t) y) α) x := by
  rfl
@[simp] theorem sys2ChemResidual_apply (ψ : (Fin N → ℝ) → (Fin N → Euc d) → ℝ)
    (φ μ : Fin N → ℝ → Euc d → ℝ) (α : Fin N) (t : ℝ) (x : Euc d) :
    sys2ChemResidual ψ φ μ α t x =
      μ α t x - partialPsiPhi ψ (fun γ ↦ φ γ t x) (fun γ ↦ gradient (φ γ t) x) α +
      divVec (fun y ↦ partialPsiGrad ψ (fun γ ↦ φ γ t y) (fun γ ↦ gradient (φ γ t) y) α) x := by
  rfl

/-- Alternative strong momentum balance residual in `(v, φ, λ, g)` variables, retaining the
`(1 / 2) (∂_t ρ) v` kinetic consistency term required by the momentum reformulation identity,
the energy evolution proof, the variational formulation, and the discrete scheme. -/
def sys3MomResidual (ρ : Fin N → ℝ) (ν barLam gGrav : ℝ) (jVec : Euc d) (v : ℝ → Euc d → Euc d)
    (φ : Fin N → ℝ → Euc d → ℝ) (lam : ℝ → Euc d → ℝ) (g : Fin N → ℝ → Euc d → ℝ) (t : ℝ)
    (x : Euc d) : Euc d :=
  (1 / 2 : ℝ) • (deriv (fun s ↦ totalDensity ρ (fun α ↦ φ α s x)) t • v t x) +
    totalDensity ρ (fun α ↦ φ α t x) • deriv (fun s ↦ v s x) t +
    (1 / 2 : ℝ) • (divVec (fun y ↦ totalDensity ρ (fun α ↦ φ α t y) • v t y) x • v t x) +
    totalDensity ρ (fun α ↦ φ α t x) • directionalConvection (v t) (v t) x +
    (∑ β, partialDensity ρ (fun α ↦ φ α t x) β • gradient (g β t) x) +
    (1 - ∑ β, φ β t x) • gradient (lam t) x -
    divMatrix (fun y ↦ viscousStress ν barLam (jacobianMatrix (v t) y)) x -
    totalDensity ρ (fun α ↦ φ α t x) • gravBodyForce gGrav jVec
theorem sys3MomResidual_def : sys3MomResidual (N := N) (d := d) = fun ρ ν barLam gGrav jVec v φ
    lam g t x ↦ (1 / 2 : ℝ) • (deriv (fun s ↦ totalDensity ρ (fun α ↦ φ α s x)) t • v t x) +
    totalDensity ρ (fun α ↦ φ α t x) • deriv (fun s ↦ v s x) t +
    (1 / 2 : ℝ) • (divVec (fun y ↦ totalDensity ρ (fun α ↦ φ α t y) • v t y) x • v t x) +
    totalDensity ρ (fun α ↦ φ α t x) • directionalConvection (v t) (v t) x +
    (∑ β, partialDensity ρ (fun α ↦ φ α t x) β • gradient (g β t) x) +
    (1 - ∑ β, φ β t x) • gradient (lam t) x -
    divMatrix (fun y ↦ viscousStress ν barLam (jacobianMatrix (v t) y)) x -
    totalDensity ρ (fun α ↦ φ α t x) • gravBodyForce gGrav jVec := by rfl
@[simp] theorem sys3MomResidual_apply (ρ : Fin N → ℝ) (ν barLam gGrav : ℝ) (jVec : Euc d)
    (v : ℝ → Euc d → Euc d) (φ : Fin N → ℝ → Euc d → ℝ) (lam : ℝ → Euc d → ℝ)
    (g : Fin N → ℝ → Euc d → ℝ) (t : ℝ) (x : Euc d) :
    sys3MomResidual ρ ν barLam gGrav jVec v φ lam g t x =
      (1 / 2 : ℝ) • (deriv (fun s ↦ totalDensity ρ (fun α ↦ φ α s x)) t • v t x) +
      totalDensity ρ (fun α ↦ φ α t x) • deriv (fun s ↦ v s x) t +
      (1 / 2 : ℝ) • (divVec (fun y ↦ totalDensity ρ (fun α ↦ φ α t y) • v t y) x • v t x) +
      totalDensity ρ (fun α ↦ φ α t x) • directionalConvection (v t) (v t) x +
      (∑ β, partialDensity ρ (fun α ↦ φ α t x) β • gradient (g β t) x) +
      (1 - ∑ β, φ β t x) • gradient (lam t) x -
      divMatrix (fun y ↦ viscousStress ν barLam (jacobianMatrix (v t) y)) x -
      totalDensity ρ (fun α ↦ φ α t x) • gravBodyForce gGrav jVec := by rfl

/-- Printed (erroneous) alternative strong momentum balance residual from Section 3.1
(`\eqref{eq:sys3: mom}`, line 605 of `arXiv:2606.12256v1`), which omits the `(1/2) (∂_t ρ) v`
kinetic-consistency term present in `\eqref{eq:ID: mom}`, Lemma 3.2, the variational form, and the
discrete scheme. -/
def printedL605Sys3MomResidual (ρ : Fin N → ℝ) (ν barLam gGrav : ℝ) (jVec : Euc d)
    (v : ℝ → Euc d → Euc d) (φ : Fin N → ℝ → Euc d → ℝ) (lam : ℝ → Euc d → ℝ)
    (g : Fin N → ℝ → Euc d → ℝ) (t : ℝ) (x : Euc d) : Euc d :=
  totalDensity ρ (fun α ↦ φ α t x) • deriv (fun s ↦ v s x) t +
    (1 / 2 : ℝ) • (divVec (fun y ↦ totalDensity ρ (fun α ↦ φ α t y) • v t y) x • v t x) +
    totalDensity ρ (fun α ↦ φ α t x) • directionalConvection (v t) (v t) x +
    (∑ β, partialDensity ρ (fun α ↦ φ α t x) β • gradient (g β t) x) +
    (1 - ∑ β, φ β t x) • gradient (lam t) x -
    divMatrix (fun y ↦ viscousStress ν barLam (jacobianMatrix (v t) y)) x -
    totalDensity ρ (fun α ↦ φ α t x) • gravBodyForce gGrav jVec
theorem printedL605Sys3MomResidual_def : printedL605Sys3MomResidual (N := N) (d := d) =
    fun ρ ν barLam gGrav jVec v φ lam g t x ↦
      totalDensity ρ (fun α ↦ φ α t x) • deriv (fun s ↦ v s x) t +
      (1 / 2 : ℝ) • (divVec (fun y ↦ totalDensity ρ (fun α ↦ φ α t y) • v t y) x • v t x) +
      totalDensity ρ (fun α ↦ φ α t x) • directionalConvection (v t) (v t) x +
      (∑ β, partialDensity ρ (fun α ↦ φ α t x) β • gradient (g β t) x) +
      (1 - ∑ β, φ β t x) • gradient (lam t) x -
      divMatrix (fun y ↦ viscousStress ν barLam (jacobianMatrix (v t) y)) x -
      totalDensity ρ (fun α ↦ φ α t x) • gravBodyForce gGrav jVec := by rfl
@[simp] theorem printedL605Sys3MomResidual_apply (ρ : Fin N → ℝ) (ν barLam gGrav : ℝ)
    (jVec : Euc d) (v : ℝ → Euc d → Euc d) (φ : Fin N → ℝ → Euc d → ℝ)
    (lam : ℝ → Euc d → ℝ) (g : Fin N → ℝ → Euc d → ℝ) (t : ℝ) (x : Euc d) :
    printedL605Sys3MomResidual ρ ν barLam gGrav jVec v φ lam g t x =
      totalDensity ρ (fun α ↦ φ α t x) • deriv (fun s ↦ v s x) t +
      (1 / 2 : ℝ) • (divVec (fun y ↦ totalDensity ρ (fun α ↦ φ α t y) • v t y) x • v t x) +
      totalDensity ρ (fun α ↦ φ α t x) • directionalConvection (v t) (v t) x +
      (∑ β, partialDensity ρ (fun α ↦ φ α t x) β • gradient (g β t) x) +
      (1 - ∑ β, φ β t x) • gradient (lam t) x -
      divMatrix (fun y ↦ viscousStress ν barLam (jacobianMatrix (v t) y)) x -
      totalDensity ρ (fun α ↦ φ α t x) • gravBodyForce gGrav jVec := by rfl

/-- Relationship between the repaired `sys3MomResidual` and the printed L605 residual. -/
theorem sys3MomResidual_eq_half_dt_rho_add_printedL605 (ρ : Fin N → ℝ) (ν barLam gGrav : ℝ)
    (jVec : Euc d) (v : ℝ → Euc d → Euc d) (φ : Fin N → ℝ → Euc d → ℝ)
    (lam : ℝ → Euc d → ℝ) (g : Fin N → ℝ → Euc d → ℝ) (t : ℝ) (x : Euc d) :
    sys3MomResidual ρ ν barLam gGrav jVec v φ lam g t x =
      (1 / 2 : ℝ) • (deriv (fun s ↦ totalDensity ρ (fun α ↦ φ α s x)) t • v t x) +
        printedL605Sys3MomResidual ρ ν barLam gGrav jVec v φ lam g t x := by
  simp only [sys3MomResidual_apply, printedL605Sys3MomResidual_apply]; abel

/-- Strong phase mass-balance residual in `(v, φ, λ, g)` variables. -/
def sys3MassResidual (ρ : Fin N → ℝ) (m : Fin N → Fin N → ℝ) (v : ℝ → Euc d → Euc d)
    (φ g : Fin N → ℝ → Euc d → ℝ) (α : Fin N) (t : ℝ) (x : Euc d) : ℝ :=
  deriv (fun s ↦ φ α s x) t + divVec (fun y ↦ φ α t y • v t y) x +
    (ρ α)⁻¹ * divVec (phaseDiffusiveFlux m (fun γ ↦ φ γ t) (fun β ↦ g β t) α) x
theorem sys3MassResidual_def : sys3MassResidual (N := N) (d := d) = fun ρ m v φ g α t x ↦
    deriv (fun s ↦ φ α s x) t + divVec (fun y ↦ φ α t y • v t y) x +
      (ρ α)⁻¹ * divVec (phaseDiffusiveFlux m (fun γ ↦ φ γ t) (fun β ↦ g β t) α) x := by rfl
@[simp] theorem sys3MassResidual_apply (ρ : Fin N → ℝ) (m : Fin N → Fin N → ℝ)
    (v : ℝ → Euc d → Euc d) (φ g : Fin N → ℝ → Euc d → ℝ) (α : Fin N) (t : ℝ) (x : Euc d) :
    sys3MassResidual ρ m v φ g α t x = deriv (fun s ↦ φ α s x) t +
      divVec (fun y ↦ φ α t y • v t y) x +
      (ρ α)⁻¹ * divVec (phaseDiffusiveFlux m (fun γ ↦ φ γ t) (fun β ↦ g β t) α) x := by rfl

/-- Strong volume-averaged divergence residual in `(v, φ, λ, g)` variables. -/
def sys3DivResidual (ρ : Fin N → ℝ) (m : Fin N → Fin N → ℝ) (v : ℝ → Euc d → Euc d)
    (φ g : Fin N → ℝ → Euc d → ℝ) (t : ℝ) (x : Euc d) : ℝ :=
  divVec (v t) x + ∑ α, (ρ α)⁻¹ * divVec (phaseDiffusiveFlux m (fun γ ↦ φ γ t) (fun β ↦ g β t) α) x
theorem sys3DivResidual_def : sys3DivResidual (N := N) (d := d) = fun ρ m v φ g t x ↦
    divVec (v t) x +
      ∑ α, (ρ α)⁻¹ * divVec (phaseDiffusiveFlux m (fun γ ↦ φ γ t) (fun β ↦ g β t) α) x := by rfl
@[simp] theorem sys3DivResidual_apply (ρ : Fin N → ℝ) (m : Fin N → Fin N → ℝ)
    (v : ℝ → Euc d → Euc d) (φ g : Fin N → ℝ → Euc d → ℝ) (t : ℝ) (x : Euc d) :
    sys3DivResidual ρ m v φ g t x = divVec (v t) x +
      ∑ α, (ρ α)⁻¹ * divVec (phaseDiffusiveFlux m (fun γ ↦ φ γ t) (fun β ↦ g β t) α) x := by rfl

/-- Strong modified-chemical-potential residual `ρ_α g_α - ∂_{φ_α} Ψ + div(∂_{∇φ_α} Ψ) - λ`. -/
def sys3ChemResidual (ρ : Fin N → ℝ) (ψ : (Fin N → ℝ) → (Fin N → Euc d) → ℝ)
    (φ : Fin N → ℝ → Euc d → ℝ) (lam : ℝ → Euc d → ℝ) (g : Fin N → ℝ → Euc d → ℝ) (α : Fin N)
    (t : ℝ) (x : Euc d) : ℝ :=
  ρ α * g α t x - partialPsiPhi ψ (fun γ ↦ φ γ t x) (fun γ ↦ gradient (φ γ t) x) α +
    divVec (fun y ↦ partialPsiGrad ψ (fun γ ↦ φ γ t y) (fun γ ↦ gradient (φ γ t) y) α) x -
    lam t x
theorem sys3ChemResidual_def : sys3ChemResidual (N := N) (d := d) = fun ρ ψ φ lam g α t x ↦
    ρ α * g α t x - partialPsiPhi ψ (fun γ ↦ φ γ t x) (fun γ ↦ gradient (φ γ t) x) α +
      divVec (fun y ↦ partialPsiGrad ψ (fun γ ↦ φ γ t y) (fun γ ↦ gradient (φ γ t) y) α) x -
      lam t x := by rfl
@[simp] theorem sys3ChemResidual_apply (ρ : Fin N → ℝ) (ψ : (Fin N → ℝ) → (Fin N → Euc d) → ℝ)
    (φ : Fin N → ℝ → Euc d → ℝ) (lam : ℝ → Euc d → ℝ) (g : Fin N → ℝ → Euc d → ℝ) (α : Fin N)
    (t : ℝ) (x : Euc d) : sys3ChemResidual ρ ψ φ lam g α t x =
      ρ α * g α t x - partialPsiPhi ψ (fun γ ↦ φ γ t x) (fun γ ↦ gradient (φ γ t) x) α +
      divVec (fun y ↦ partialPsiGrad ψ (fun γ ↦ φ γ t y) (fun γ ↦ gradient (φ γ t) y) α) x -
      lam t x := by rfl

/-- Classical strong solution predicate for the `2N + 2` conservative NSCH system in
`(v, φ, λ, μ)` variables on `I × Ω`. -/
def SolvesStrongSys2 (ρ : Fin N → ℝ) (ν barLam : ℝ) (m : Fin N → Fin N → ℝ) (gGrav : ℝ)
    (jVec : Euc d) (ψ : (Fin N → ℝ) → (Fin N → Euc d) → ℝ) (I : Set ℝ) (Ω : Set (Euc d))
    (v : ℝ → Euc d → Euc d) (φ : Fin N → ℝ → Euc d → ℝ) (lam : ℝ → Euc d → ℝ)
    (μ : Fin N → ℝ → Euc d → ℝ) : Prop :=
  (∀ t ∈ I, ∀ x ∈ Ω, DifferentiableAt ℝ (fun s ↦ v s x) t) ∧
  (∀ t ∈ I, ∀ x ∈ Ω, ContDiffAt ℝ 2 (v t) x) ∧
  (∀ α, ∀ t ∈ I, ∀ x ∈ Ω, ContDiffAt ℝ 2 (Function.uncurry (φ α)) (t, x)) ∧
  (∀ t ∈ I, ∀ x ∈ Ω, ContDiffAt ℝ 2 (lam t) x) ∧ (∀ α, ∀ t ∈ I, ∀ x ∈ Ω, ContDiffAt ℝ 2 (μ α t) x) ∧
  (∀ t ∈ I, ∀ x ∈ Ω,
    ContDiffAt ℝ 2 (Function.uncurry ψ) (fun γ ↦ φ γ t x, fun γ ↦ gradient (φ γ t) x)) ∧
  (∀ t ∈ I, ∀ x ∈ Ω, sys2MomResidual ρ ν barLam gGrav jVec v φ lam μ t x = 0) ∧
  (∀ α, ∀ t ∈ I, ∀ x ∈ Ω, sys2MassResidual ρ m v φ lam μ α t x = 0) ∧
  (∀ t ∈ I, ∀ x ∈ Ω, sys2DivResidual ρ m v φ lam μ t x = 0) ∧
  (∀ α, ∀ t ∈ I, ∀ x ∈ Ω, sys2ChemResidual ψ φ μ α t x = 0)
@[simp] theorem solvesStrongSys2_iff (ρ : Fin N → ℝ) (ν barLam : ℝ) (m : Fin N → Fin N → ℝ)
    (gGrav : ℝ) (jVec : Euc d) (ψ : (Fin N → ℝ) → (Fin N → Euc d) → ℝ) (I : Set ℝ)
    (Ω : Set (Euc d)) (v : ℝ → Euc d → Euc d) (φ : Fin N → ℝ → Euc d → ℝ) (lam : ℝ → Euc d → ℝ)
    (μ : Fin N → ℝ → Euc d → ℝ) : SolvesStrongSys2 ρ ν barLam m gGrav jVec ψ I Ω v φ lam μ ↔
      (∀ t ∈ I, ∀ x ∈ Ω, DifferentiableAt ℝ (fun s ↦ v s x) t) ∧
      (∀ t ∈ I, ∀ x ∈ Ω, ContDiffAt ℝ 2 (v t) x) ∧
      (∀ α, ∀ t ∈ I, ∀ x ∈ Ω, ContDiffAt ℝ 2 (Function.uncurry (φ α)) (t, x)) ∧
      (∀ t ∈ I, ∀ x ∈ Ω, ContDiffAt ℝ 2 (lam t) x) ∧
      (∀ α, ∀ t ∈ I, ∀ x ∈ Ω, ContDiffAt ℝ 2 (μ α t) x) ∧
      (∀ t ∈ I, ∀ x ∈ Ω,
        ContDiffAt ℝ 2 (Function.uncurry ψ) (fun γ ↦ φ γ t x, fun γ ↦ gradient (φ γ t) x)) ∧
      (∀ t ∈ I, ∀ x ∈ Ω, sys2MomResidual ρ ν barLam gGrav jVec v φ lam μ t x = 0) ∧
      (∀ α, ∀ t ∈ I, ∀ x ∈ Ω, sys2MassResidual ρ m v φ lam μ α t x = 0) ∧
      (∀ t ∈ I, ∀ x ∈ Ω, sys2DivResidual ρ m v φ lam μ t x = 0) ∧
      (∀ α, ∀ t ∈ I, ∀ x ∈ Ω, sys2ChemResidual ψ φ μ α t x = 0) := by rfl

/-- Classical strong solution predicate for the `2N + 2` alternative NSCH system in
`(v, φ, λ, g)` variables on `I × Ω`. -/
def SolvesStrongSys3 (ρ : Fin N → ℝ) (ν barLam : ℝ) (m : Fin N → Fin N → ℝ) (gGrav : ℝ)
    (jVec : Euc d) (ψ : (Fin N → ℝ) → (Fin N → Euc d) → ℝ) (I : Set ℝ) (Ω : Set (Euc d))
    (v : ℝ → Euc d → Euc d) (φ : Fin N → ℝ → Euc d → ℝ) (lam : ℝ → Euc d → ℝ)
    (g : Fin N → ℝ → Euc d → ℝ) : Prop :=
  (∀ t ∈ I, ∀ x ∈ Ω, DifferentiableAt ℝ (fun s ↦ v s x) t) ∧
  (∀ t ∈ I, ∀ x ∈ Ω, ContDiffAt ℝ 2 (v t) x) ∧
  (∀ α, ∀ t ∈ I, ∀ x ∈ Ω, ContDiffAt ℝ 2 (Function.uncurry (φ α)) (t, x)) ∧
  (∀ t ∈ I, ∀ x ∈ Ω, ContDiffAt ℝ 2 (lam t) x) ∧ (∀ α, ∀ t ∈ I, ∀ x ∈ Ω, ContDiffAt ℝ 2 (g α t) x) ∧
  (∀ t ∈ I, ∀ x ∈ Ω,
    ContDiffAt ℝ 2 (Function.uncurry ψ) (fun γ ↦ φ γ t x, fun γ ↦ gradient (φ γ t) x)) ∧
  (∀ t ∈ I, ∀ x ∈ Ω, sys3MomResidual ρ ν barLam gGrav jVec v φ lam g t x = 0) ∧
  (∀ α, ∀ t ∈ I, ∀ x ∈ Ω, sys3MassResidual ρ m v φ g α t x = 0) ∧
  (∀ t ∈ I, ∀ x ∈ Ω, sys3DivResidual ρ m v φ g t x = 0) ∧
  (∀ α, ∀ t ∈ I, ∀ x ∈ Ω, sys3ChemResidual ρ ψ φ lam g α t x = 0)
@[simp] theorem solvesStrongSys3_iff (ρ : Fin N → ℝ) (ν barLam : ℝ) (m : Fin N → Fin N → ℝ)
    (gGrav : ℝ) (jVec : Euc d) (ψ : (Fin N → ℝ) → (Fin N → Euc d) → ℝ) (I : Set ℝ)
    (Ω : Set (Euc d)) (v : ℝ → Euc d → Euc d) (φ : Fin N → ℝ → Euc d → ℝ) (lam : ℝ → Euc d → ℝ)
    (g : Fin N → ℝ → Euc d → ℝ) : SolvesStrongSys3 ρ ν barLam m gGrav jVec ψ I Ω v φ lam g ↔
      (∀ t ∈ I, ∀ x ∈ Ω, DifferentiableAt ℝ (fun s ↦ v s x) t) ∧
      (∀ t ∈ I, ∀ x ∈ Ω, ContDiffAt ℝ 2 (v t) x) ∧
      (∀ α, ∀ t ∈ I, ∀ x ∈ Ω, ContDiffAt ℝ 2 (Function.uncurry (φ α)) (t, x)) ∧
      (∀ t ∈ I, ∀ x ∈ Ω, ContDiffAt ℝ 2 (lam t) x) ∧
      (∀ α, ∀ t ∈ I, ∀ x ∈ Ω, ContDiffAt ℝ 2 (g α t) x) ∧
      (∀ t ∈ I, ∀ x ∈ Ω,
        ContDiffAt ℝ 2 (Function.uncurry ψ) (fun γ ↦ φ γ t x, fun γ ↦ gradient (φ γ t) x)) ∧
      (∀ t ∈ I, ∀ x ∈ Ω, sys3MomResidual ρ ν barLam gGrav jVec v φ lam g t x = 0) ∧
      (∀ α, ∀ t ∈ I, ∀ x ∈ Ω, sys3MassResidual ρ m v φ g α t x = 0) ∧
      (∀ t ∈ I, ∀ x ∈ Ω, sys3DivResidual ρ m v φ g t x = 0) ∧
      (∀ α, ∀ t ∈ I, ∀ x ∈ Ω, sys3ChemResidual ρ ψ φ lam g α t x = 0) := by rfl

private theorem hd_totalDensity (ρ : Fin N → ℝ) {φ : Fin N → ℝ → Euc d → ℝ} {t : ℝ} {x : Euc d}
    (hφ : ∀ α, DifferentiableAt ℝ (fun s ↦ φ α s x) t) :
    HasDerivAt (fun s ↦ totalDensity ρ (fun α ↦ φ α s x))
      (∑ α, ρ α * deriv (fun s ↦ φ α s x) t) t := by
  rw [funext fun s ↦ totalDensity_apply ρ (fun α ↦ φ α s x)]
  exact HasDerivAt.fun_sum fun α _ ↦ ((hφ α).hasDerivAt).const_mul (ρ α)

private theorem div_totalDensity_smul_v (ρ : Fin N → ℝ) {v : Euc d → Euc d}
    {φ : Fin N → Euc d → ℝ} {x : Euc d} (hv : DifferentiableAt ℝ v x)
    (hφ : ∀ α, DifferentiableAt ℝ (φ α) x) :
    divVec (fun y ↦ totalDensity ρ (fun α ↦ φ α y) • v y) x =
      ∑ α, ρ α * divVec (fun y ↦ φ α y • v y) x := by
  rw [show (fun y ↦ totalDensity ρ (fun α ↦ φ α y) • v y) =
      fun y ↦ ∑ α, (ρ α) • (φ α y • v y) by ext y i; simp [totalDensity_apply, Finset.sum_mul,
        mul_assoc],
    TauCeti.PDE.divVec_sum Finset.univ (F := fun α y ↦ (ρ α) • (φ α y • v y))
      (fun α _ ↦ ((hφ α).smul hv).const_smul (ρ α))]
  exact Finset.sum_congr rfl fun α _ ↦ divVec_const_smul_fun ((hφ α).smul hv)

/-- Time-derivative momentum reformulation identity:
`∂_t(ρ v) - (1/2) (∑_α ∂_t(ρ_α φ_α)) v = (1/2) (∂_t ρ) v + ρ ∂_t v`. -/
theorem dt_rho_v_sub_half_sum (ρ : Fin N → ℝ) {v : ℝ → Euc d → Euc d}
    {φ : Fin N → ℝ → Euc d → ℝ} {t : ℝ} {x : Euc d}
    (hv : DifferentiableAt ℝ (fun s ↦ v s x) t)
    (hφ : ∀ α, DifferentiableAt ℝ (fun s ↦ φ α s x) t) :
    deriv (fun s ↦ totalDensity ρ (fun α ↦ φ α s x) • v s x) t -
      (1 / 2 : ℝ) • ((∑ α, deriv (fun s ↦ partialDensity ρ (fun γ ↦ φ γ s x) α) t) • v t x) =
      (1 / 2 : ℝ) • (deriv (fun s ↦ totalDensity ρ (fun α ↦ φ α s x)) t • v t x) +
        totalDensity ρ (fun α ↦ φ α t x) • deriv (fun s ↦ v s x) t := by
  have hr := hd_totalDensity ρ hφ
  have hsum : ∑ α, deriv (fun s ↦ partialDensity ρ (fun γ ↦ φ γ s x) α) t =
      ∑ α, ρ α * deriv (fun s ↦ φ α s x) t := Finset.sum_congr rfl fun α _ ↦ by
    simp_rw [partialDensity_apply]; exact (((hφ α).hasDerivAt).const_mul (ρ α)).deriv
  rw [(hr.fun_smul hv.hasDerivAt).deriv, hr.deriv, hsum]; ext i
  simp only [WithLp.ofLp_sub, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.sub_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]; ring

/-- Convective momentum reformulation identity:
`div(ρ v ⊗ v) - (1/2) (∑_α div(ρ_α φ_α v)) v = (1/2) div(ρ v) v + ρ (v · ∇)v`. -/
theorem div_rho_v_outer_sub_half_sum (ρ : Fin N → ℝ) {v : Euc d → Euc d} {φ : Fin N → Euc d → ℝ}
    {x : Euc d} (hv : DifferentiableAt ℝ v x) (hφ : ∀ α, DifferentiableAt ℝ (φ α) x) :
    divMatrix (fun y ↦ totalDensity ρ (fun α ↦ φ α y) • vecOuter (v y) (v y)) x -
      (1 / 2 : ℝ) • ((∑ α,
        divVec (fun y ↦ partialDensity ρ (fun γ ↦ φ γ y) α • v y) x) • v x) =
      (1 / 2 : ℝ) • (divVec (fun y ↦ totalDensity ρ (fun α ↦ φ α y) • v y) x • v x) +
        totalDensity ρ (fun α ↦ φ α x) • directionalConvection v v x := by
  have hsum : ∑ α, divVec (fun y ↦ partialDensity ρ (fun γ ↦ φ γ y) α • v y) x =
      divVec (fun y ↦ totalDensity ρ (fun α ↦ φ α y) • v y) x := by
    rw [← TauCeti.PDE.divVec_sum Finset.univ (F := fun α y ↦ partialDensity ρ (fun γ ↦ φ γ y) α •
        v y) fun α _ ↦ by simp_rw [partialDensity_apply]; exact ((hφ α).const_mul (ρ α)).smul hv]
    congr 1; ext y i; simp [totalDensity_apply, partialDensity_apply, Finset.sum_mul]
  rw [divMatrix_smul_vecOuter (diff_totalDensity ρ hφ) hv hv, hsum]; ext i
  simp only [WithLp.ofLp_sub, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.sub_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]; ring

private theorem diff_phaseDiffusiveFlux (m : Fin N → Fin N → ℝ) {φ g : Fin N → Euc d → ℝ}
    {x : Euc d} (hφ : ∀ γ, DifferentiableAt ℝ (φ γ) x) (hg : ∀ β, ContDiffAt ℝ 2 (g β) x)
    (α : Fin N) : DifferentiableAt ℝ (phaseDiffusiveFlux m φ g α) x := by
  have hmob : ∀ β, DifferentiableAt ℝ (fun y ↦ mobilityMatrix m (fun γ ↦ φ γ y) α β) x :=
    fun β ↦ by
      by_cases hαβ : α = β
      · subst hαβ; simp_rw [mobilityMatrix_self]
        exact (hφ α).mul (DifferentiableAt.fun_sum (u := Finset.univ.erase α)
          fun γ _ ↦ (hφ γ).const_mul (m α γ))
      · simp_rw [mobilityMatrix_ne m _ hαβ]; exact ((hφ α).const_mul (-m α β)).mul (hφ β)
  rw [funext (phaseDiffusiveFlux_apply m φ g α)]
  exact (DifferentiableAt.fun_sum (u := Finset.univ) fun β _ ↦ (hmob β).smul (diff_grad (hg β))).neg

/-- Zero-sum divergence identity for diffusive fluxes: for symmetric `m`, `∑_α div J_α = 0`. -/
theorem sum_div_diffusiveFlux_eq_zero {m : Fin N → Fin N → ℝ} (hm : ∀ α β, m α β = m β α)
    {φ g : Fin N → Euc d → ℝ} {x : Euc d} (hφ : ∀ α, DifferentiableAt ℝ (φ α) x)
    (hg : ∀ β, ContDiffAt ℝ 2 (g β) x) :
    ∑ α : Fin N, divVec (phaseDiffusiveFlux m φ g α) x = 0 := by
  rw [← TauCeti.PDE.divVec_sum Finset.univ (F := fun α ↦ phaseDiffusiveFlux m φ g α)
    (fun α _ ↦ diff_phaseDiffusiveFlux m hφ hg α),
    show (fun y ↦ ∑ α, phaseDiffusiveFlux m φ g α y) = 0 by
      ext y i; simpa [phaseDiffusiveFlux_def] using congr_arg (fun w : Euc d ↦ w i)
        (sum_diffusiveFlux hm (fun γ ↦ φ γ y) (fun β ↦ gradient (g β) y)),
    divVec_zero_field]

/-- Exact momentum balance reformulation identity relating `sys2MomResidual`, `sys2MassResidual`,
and `sys3MomResidual`. -/
theorem alternative_momentum_identity {ρ : Fin N → ℝ} (hρ : ∀ α, ρ α ≠ 0) (ν barLam : ℝ)
    {m : Fin N → Fin N → ℝ} (hm : ∀ α β, m α β = m β α) (gGrav : ℝ) (jVec : Euc d)
    {v : ℝ → Euc d → Euc d} {φ : Fin N → ℝ → Euc d → ℝ} {lam : ℝ → Euc d → ℝ}
    {μ : Fin N → ℝ → Euc d → ℝ} {t : ℝ} {x : Euc d}
    (hv_t : DifferentiableAt ℝ (fun s ↦ v s x) t) (hv_x : DifferentiableAt ℝ (v t) x)
    (hφ_t : ∀ α, DifferentiableAt ℝ (fun s ↦ φ α s x) t)
    (hφ_x : ∀ α, DifferentiableAt ℝ (φ α t) x) (hlam_x : ContDiffAt ℝ 2 (lam t) x)
    (hμ_x : ∀ β, ContDiffAt ℝ 2 (μ β t) x) :
    sys2MomResidual ρ ν barLam gGrav jVec v φ lam μ t x -
      (1 / 2 : ℝ) • ((∑ α : Fin N, ρ α * sys2MassResidual ρ m v φ lam μ α t x) • v t x) =
      sys3MomResidual ρ ν barLam gGrav jVec v φ lam (chemPotG ρ μ lam) t x := by
  have hg_cd : ∀ β, ContDiffAt ℝ 2 (chemPotG ρ μ lam β t) x :=
    fun β ↦ contDiffAt_const.mul ((hμ_x β).add hlam_x)
  have hdt := dt_rho_v_sub_half_sum ρ hv_t hφ_t
  have hdiv := div_rho_v_outer_sub_half_sum ρ hv_x hφ_x
  have hJ_p : ∑ α, ρ α * ((ρ α)⁻¹ *
      divVec (phaseDiffusiveFlux m (fun γ ↦ φ γ t) (fun β ↦ chemPotG ρ μ lam β t) α) x) = 0 := by
    simp_rw [← mul_assoc, mul_inv_cancel₀ (hρ _), one_mul]
    exact sum_div_diffusiveFlux_eq_zero hm hφ_x hg_cd
  have hmass : ∑ α, ρ α * sys2MassResidual ρ m v φ lam μ α t x =
      (∑ α, deriv (fun s ↦ partialDensity ρ (fun γ ↦ φ γ s x) α) t) +
        ∑ α, divVec (fun y ↦ partialDensity ρ (fun γ ↦ φ γ t y) α • v t y) x := by
    simp only [sys2MassResidual_apply, mul_add, Finset.sum_add_distrib, hJ_p, add_zero]
    congr 1 <;> refine Finset.sum_congr rfl fun α _ ↦ ?_
    · simp_rw [partialDensity_apply]; exact ((((hφ_t α).hasDerivAt).const_mul (ρ α)).deriv).symm
    · rw [show (fun y ↦ partialDensity ρ (fun γ ↦ φ γ t y) α • v t y) =
          fun y ↦ ρ α • (φ α t y • v t y) by ext y i; simp [partialDensity_apply, mul_assoc],
        divVec_const_smul_fun (F := fun y ↦ φ α t y • v t y) ((hφ_x α).smul hv_x)]
  have hgr_g : ∀ β, ρ β • gradient (chemPotG ρ μ lam β t) x =
      gradient (μ β t) x + gradient (lam t) x := fun β ↦ by
    change ρ β • gradient (fun y ↦ (ρ β)⁻¹ * (μ β t y + lam t y)) x = _
    rw [grad_const_mul_add ((hμ_x β).differentiableAt (by simp))
      (hlam_x.differentiableAt (by simp)), smul_smul, mul_inv_cancel₀ (hρ β), one_smul]
  have hgrad_rel : (∑ β, φ β t x • gradient (μ β t) x) + gradient (lam t) x =
      (∑ β, partialDensity ρ (fun α ↦ φ α t x) β • gradient (chemPotG ρ μ lam β t) x) +
        (1 - ∑ β, φ β t x) • gradient (lam t) x := by
    have hsg : ∑ β, partialDensity ρ (fun α ↦ φ α t x) β • gradient (chemPotG ρ μ lam β t) x =
        (∑ β, φ β t x • gradient (μ β t) x) + (∑ β, φ β t x) • gradient (lam t) x := by
      simp_rw [partialDensity_apply, mul_comm (ρ _), mul_smul, hgr_g, smul_add,
        Finset.sum_add_distrib, ← Finset.sum_smul]
    rw [hsg]; ext i
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [sys2MomResidual_apply, sys3MomResidual_apply, hmass]; ext i
  have hdt_i := congr_arg (fun w : Euc d ↦ w i) hdt
  have hdiv_i := congr_arg (fun w : Euc d ↦ w i) hdiv
  have hgrad_i := congr_arg (fun w : Euc d ↦ w i) hgrad_rel
  simp only [WithLp.ofLp_sub, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.sub_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul] at hdt_i hdiv_i hgrad_i ⊢; linarith

/-- Exact equivalence between `SolvesStrongSys2` and `SolvesStrongSys3` on an open spatial
domain `Ω` when `g_α = ρ_α⁻¹ (μ_α + λ)` and `ρ_α ≠ 0`. -/
theorem solvesStrongSys2_iff_solvesStrongSys3 {Ω : Set (Euc d)} (hΩ : IsOpen Ω) {ρ : Fin N → ℝ}
    (hρ : ∀ α, ρ α ≠ 0) (ν barLam : ℝ) {m : Fin N → Fin N → ℝ} (hm : ∀ α β, m α β = m β α)
    (gGrav : ℝ) (jVec : Euc d) (ψ : (Fin N → ℝ) → (Fin N → Euc d) → ℝ) (I : Set ℝ)
    (v : ℝ → Euc d → Euc d) (φ : Fin N → ℝ → Euc d → ℝ) (lam : ℝ → Euc d → ℝ)
    (μ g : Fin N → ℝ → Euc d → ℝ)
    (hg : ∀ α, ∀ t ∈ I, ∀ x ∈ Ω, g α t x = chemPotG ρ μ lam α t x) :
    SolvesStrongSys2 ρ ν barLam m gGrav jVec ψ I Ω v φ lam μ ↔
      SolvesStrongSys3 ρ ν barLam m gGrav jVec ψ I Ω v φ lam g := by
  have hg_ev : ∀ α, ∀ t ∈ I, ∀ x ∈ Ω, g α t =ᶠ[𝓝 x] chemPotG ρ μ lam α t := fun α t ht x hx ↦
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ω, hΩ.mem_nhds hx, hg α t ht⟩
  have hμ_ev : ∀ α, ∀ t ∈ I, ∀ x ∈ Ω, μ α t =ᶠ[𝓝 x] fun y ↦ ρ α * g α t y - lam t y :=
    fun α t ht x hx ↦ Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ω, hΩ.mem_nhds hx, fun y hy ↦ by
      dsimp only; rw [hg α t ht y hy, chemPotG_apply, ← mul_assoc, mul_inv_cancel₀ (hρ α)]; ring⟩
  have hdivJ : ∀ α, ∀ t ∈ I, ∀ x ∈ Ω,
      divVec (phaseDiffusiveFlux m (fun γ ↦ φ γ t) (fun β ↦ g β t) α) x =
        divVec (phaseDiffusiveFlux m (fun γ ↦ φ γ t) (fun β ↦ chemPotG ρ μ lam β t) α) x :=
    fun α t ht x hx ↦ by
      have hev : phaseDiffusiveFlux m (fun γ ↦ φ γ t) (fun β ↦ g β t) α =ᶠ[𝓝 x]
          phaseDiffusiveFlux m (fun γ ↦ φ γ t) (fun β ↦ chemPotG ρ μ lam β t) α := by
        filter_upwards [eventually_all.mpr fun β ↦ (hg_ev β t ht x hx).gradient] with y hy
        simp only [phaseDiffusiveFlux_def]; congr 1; ext β; rw [hy β]
      simp only [TauCeti.PDE.divVec_eq_sum_orthonormalBasis (EuclideanSpace.basisFun (Fin d) ℝ),
        hev.fderiv_eq]
  have hmom3 : ∀ t ∈ I, ∀ x ∈ Ω, sys3MomResidual ρ ν barLam gGrav jVec v φ lam g t x =
      sys3MomResidual ρ ν barLam gGrav jVec v φ lam (chemPotG ρ μ lam) t x := fun t ht x hx ↦ by
    simp only [sys3MomResidual_apply]
    rw [Finset.sum_congr rfl fun β _ ↦ by rw [(hg_ev β t ht x hx).gradient.eq_of_nhds]]
  have hmass_eq : ∀ α, ∀ t ∈ I, ∀ x ∈ Ω,
      sys3MassResidual ρ m v φ g α t x = sys2MassResidual ρ m v φ lam μ α t x := fun α t ht x hx ↦
    by simp only [sys3MassResidual_apply, sys2MassResidual_apply, hdivJ α t ht x hx]
  have hdiv_eq : ∀ t ∈ I, ∀ x ∈ Ω,
      sys3DivResidual ρ m v φ g t x = sys2DivResidual ρ m v φ lam μ t x := fun t ht x hx ↦ by
    simp only [sys3DivResidual_apply, sys2DivResidual_apply]
    rw [Finset.sum_congr rfl fun α _ ↦ by rw [hdivJ α t ht x hx]]
  have hchem_eq : ∀ α, ∀ t ∈ I, ∀ x ∈ Ω,
      sys3ChemResidual ρ ψ φ lam g α t x = sys2ChemResidual ψ φ μ α t x := fun α t ht x hx ↦ by
    simp only [sys3ChemResidual_apply, sys2ChemResidual_apply, hg α t ht x hx, chemPotG_apply]
    rw [← mul_assoc, mul_inv_cancel₀ (hρ α), one_mul]; ring
  constructor
  · rintro ⟨hv_t, hv_x, hφ_tx, hlam_x, hμ_x, hψ, hmom, hmass, hdiv, hchem⟩
    refine ⟨hv_t, hv_x, hφ_tx, hlam_x, fun α t ht x hx ↦
      (contDiffAt_const.mul ((hμ_x α t ht x hx).add (hlam_x t ht x hx))).congr_of_eventuallyEq
        (hg_ev α t ht x hx), hψ, fun t ht x hx ↦ ?_,
      fun α t ht x hx ↦ by rw [hmass_eq α t ht x hx, hmass α t ht x hx],
      fun t ht x hx ↦ by rw [hdiv_eq t ht x hx, hdiv t ht x hx],
      fun α t ht x hx ↦ by rw [hchem_eq α t ht x hx, hchem α t ht x hx]⟩
    have hid := alternative_momentum_identity hρ ν barLam hm gGrav jVec (hv_t t ht x hx)
      ((hv_x t ht x hx).differentiableAt (by simp)) (fun α ↦ diff_time (hφ_tx α t ht x hx))
      (fun α ↦ (cd_space (hφ_tx α t ht x hx)).differentiableAt (by simp))
      (hlam_x t ht x hx) (fun β ↦ hμ_x β t ht x hx)
    simp only [hmom t ht x hx, hmass _ t ht x hx, mul_zero, Finset.sum_const_zero] at hid
    rw [hmom3 t ht x hx, ← hid]; simp
  · rintro ⟨hv_t, hv_x, hφ_tx, hlam_x, hg_x, hψ, hmom3', hmass3, hdiv3, hchem3⟩
    have hμ_x : ∀ α, ∀ t ∈ I, ∀ x ∈ Ω, ContDiffAt ℝ 2 (μ α t) x := fun α t ht x hx ↦
      ((contDiffAt_const.mul (hg_x α t ht x hx)).sub (hlam_x t ht x hx)).congr_of_eventuallyEq
        (hμ_ev α t ht x hx)
    have hmass2 : ∀ α, ∀ t ∈ I, ∀ x ∈ Ω, sys2MassResidual ρ m v φ lam μ α t x = 0 :=
      fun α t ht x hx ↦ by rw [← hmass_eq α t ht x hx, hmass3 α t ht x hx]
    refine ⟨hv_t, hv_x, hφ_tx, hlam_x, hμ_x, hψ, fun t ht x hx ↦ ?_, hmass2,
      fun t ht x hx ↦ by rw [← hdiv_eq t ht x hx, hdiv3 t ht x hx],
      fun α t ht x hx ↦ by rw [← hchem_eq α t ht x hx, hchem3 α t ht x hx]⟩
    have hid := alternative_momentum_identity hρ ν barLam hm gGrav jVec (hv_t t ht x hx)
      ((hv_x t ht x hx).differentiableAt (by simp)) (fun α ↦ diff_time (hφ_tx α t ht x hx))
      (fun α ↦ (cd_space (hφ_tx α t ht x hx)).differentiableAt (by simp))
      (hlam_x t ht x hx) (fun β ↦ hμ_x β t ht x hx)
    rw [← hmom3 t ht x hx, hmom3' t ht x hx] at hid
    simp only [hmass2 _ t ht x hx, mul_zero, Finset.sum_const_zero, zero_smul] at hid
    simpa using hid

/-- **Counterexample to Printed Section 3.1 Momentum Equation (`arxiv_structure_preserving.tex`,
line 605)**: exhibits a smooth strictly positive 2-phase solution `(v, φ, λ, μ)` on `I × Ω` with
`d = 1`, `N = 2`, unequal positive densities `ρ = ![1, 2]`, and `g = chemPotG ρ μ λ = 0` that
satisfies both `SolvesStrongSys2` and repaired `SolvesStrongSys3`, while violating both the printed
`\eqref{eq:sys3: mom}` equation (`printedL605Sys3MomResidual ≠ 0`) and the Lemma 3.2 kinetic
energy balance (`∂_t K + div(K v) = 0 ≠ -1/2 = ⟨v, printedL605Sys3MomResidual⟩`). -/
theorem erratum_L605_counterexample :
    ∃ (ρ : Fin 2 → ℝ) (m : Fin 2 → Fin 2 → ℝ) (ν barLam gGrav : ℝ) (jVec : Euc 1)
      (ψ : (Fin 2 → ℝ) → (Fin 2 → Euc 1) → ℝ) (I : Set ℝ) (Ω : Set (Euc 1))
      (v : ℝ → Euc 1 → Euc 1) (φ : Fin 2 → ℝ → Euc 1 → ℝ)
      (lam : ℝ → Euc 1 → ℝ) (μ g : Fin 2 → ℝ → Euc 1 → ℝ),
      (∀ α, 0 < ρ α) ∧ (∀ α β, m α β = m β α) ∧ (0 : ℝ) ∈ I ∧ (0 : Euc 1) ∈ Ω ∧
      (∀ t ∈ I, ∀ x ∈ Ω, (∀ α, 0 < φ α t x) ∧
        (fun α ↦ φ α t x) ∈ Set.range (fun s : Convexity.StdSimplex ℝ (Fin 2) ↦ ⇑s.weights)) ∧
      (∀ α t x, g α t x = chemPotG ρ μ lam α t x) ∧
      SolvesStrongSys2 ρ ν barLam m gGrav jVec ψ I Ω v φ lam μ ∧
      SolvesStrongSys3 ρ ν barLam m gGrav jVec ψ I Ω v φ lam g ∧
      printedL605Sys3MomResidual ρ ν barLam gGrav jVec v φ lam g 0 0 ≠ 0 ∧
      ⟪v 0 0, printedL605Sys3MomResidual ρ ν barLam gGrav jVec v φ lam g 0 0⟫_ℝ ≠
        deriv (fun s ↦ (1 / 2 : ℝ) * totalDensity ρ (fun α ↦ φ α s 0) * ‖v s 0‖ ^ 2) 0 +
          divVec (fun y ↦
            ((1 / 2 : ℝ) * totalDensity ρ (fun α ↦ φ α 0 y) * ‖v 0 y‖ ^ 2) • v 0 y) 0 := by
  let ρ : Fin 2 → ℝ := ![1, 2]
  let m : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 0
  let v : ℝ → Euc 1 → Euc 1 := fun _ _ ↦ EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  let φ : Fin 2 → ℝ → Euc 1 → ℝ :=
    fun α t x ↦ if α = 0 then (1 / 2 : ℝ) + x 0 - t else (1 / 2 : ℝ) - x 0 + t
  let lam : ℝ → Euc 1 → ℝ := fun _ _ ↦ 0
  let μ : Fin 2 → ℝ → Euc 1 → ℝ := fun _ _ _ ↦ 0
  let g : Fin 2 → ℝ → Euc 1 → ℝ := fun _ _ _ ↦ 0
  let I : Set ℝ := Set.Ioo (-(1 / 8 : ℝ)) (1 / 8)
  let Ω : Set (Euc 1) := Metric.ball (0 : Euc 1) (1 / 4)
  refine ⟨ρ, m, 0, 0, 0, 0, fun _ _ ↦ 0, I, Ω, v, φ, lam, μ, g, ?_, fun _ _ ↦ rfl, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · intro α; fin_cases α <;> norm_num [ρ]
  · simp [I]
  · simp [Ω]
  · intro t ht x hx
    have hxn : |x 0| < 1 / 4 := by
      have hx' : ‖x‖ < 1 / 4 := by simpa [Ω, Metric.mem_ball, dist_zero_right] using hx
      have hle : |x 0| ≤ ‖x‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x (0 : Fin 1)
      linarith
    have hxa := abs_lt.mp hxn
    have hpos : ∀ α : Fin 2, 0 < φ α t x := fun α ↦ by
      fin_cases α <;> simp [φ] <;> linarith [ht.1, ht.2, hxa.1, hxa.2]
    refine ⟨hpos, mem_gibbsSimplex_iff.mpr ⟨fun α ↦ (hpos α).le, ?_⟩⟩
    rw [Fin.sum_univ_two]; simp [φ]; norm_num
  · intro α t x; simp [g, chemPotG_apply, μ, lam]
  all_goals
    have hρ_ne : ∀ α : Fin 2, ρ α ≠ 0 := fun α ↦ by fin_cases α <;> norm_num [ρ]
    have hφ_cd : ∀ α : Fin 2, ContDiff ℝ ⊤ (Function.uncurry (φ α)) := fun α ↦ by
      fin_cases α
      · change ContDiff ℝ ⊤ (fun p : ℝ × Euc 1 ↦ (1 / 2 : ℝ) + p.2 0 - p.1)
        exact (contDiff_const.add
          ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.comp contDiff_snd)).sub
          contDiff_fst
      · change ContDiff ℝ ⊤ (fun p : ℝ × Euc 1 ↦ (1 / 2 : ℝ) - p.2 0 + p.1)
        exact (contDiff_const.sub
          ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.comp contDiff_snd)).add
          contDiff_fst
    have hdiv_c : ∀ (c : Euc 1) (y : Euc 1), divVec (fun _ ↦ c) y = 0 := fun c y ↦ by
      rw [TauCeti.PDE.divVec_eq_sum_single (differentiableAt_const c)]; simp
    have hproj_div : ∀ (a b c : ℝ),
        divVec (fun y : Euc 1 ↦ (a + b * y 0 + c) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) =
          fun _ ↦ b := fun a b c ↦ by
      ext y
      have hsc : DifferentiableAt ℝ (fun y : Euc 1 ↦ a + b * y 0 + c) y :=
        ((differentiableAt_const a).add ((differentiableAt_const b).mul
          ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).differentiableAt))).add
          (differentiableAt_const c)
      have hfd : HasFDerivAt (fun y : Euc 1 ↦ a + b * y 0 + c)
          (b • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) : Euc 1 →L[ℝ] ℝ)) y :=
        (((hasFDerivAt_const a y).add
          ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt.const_mul b)).add
          (hasFDerivAt_const c y)).congr_fderiv (by ext u; simp)
      rw [TauCeti.PDE.divVec_smul_fun hsc (differentiableAt_const _), hdiv_c, mul_zero, add_zero,
        ← InnerProductSpace.toDual_apply_apply,
        ← (hasGradientAt_iff_hasFDerivAt.mp hsc.hasGradientAt).fderiv, hfd.fderiv]
      simp
    have hρ_eq : ∀ s (y : Euc 1),
        totalDensity ρ (fun α ↦ φ α s y) = (3 / 2 : ℝ) + (-1 : ℝ) * y 0 + s := fun s y ↦ by
      simp only [totalDensity_apply, Fin.sum_univ_two, φ, ρ]; norm_num; ring
    have hdt_ρ : ∀ t (x : Euc 1),
        deriv (fun s ↦ totalDensity ρ (fun α ↦ φ α s x)) t = 1 := fun t x ↦ by
      simp_rw [hρ_eq]
      exact (((hasDerivAt_const t _).add (hasDerivAt_id t)).congr_deriv (by ring)).deriv
    have hdiv_ρv : ∀ t (x : Euc 1),
        divVec (fun y ↦ totalDensity ρ (fun α ↦ φ α t y) • v t y) x = -1 := fun t x ↦ by
      simp_rw [hρ_eq]
      change divVec (fun y : Euc 1 ↦
        ((3 / 2 : ℝ) + (-1 : ℝ) * y 0 + t) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) x = -1
      rw [hproj_div]
    have hdivM0 : ∀ t (x : Euc 1),
        divMatrix (fun y ↦ viscousStress (0 : ℝ) 0 (jacobianMatrix (v t) y)) x = 0 :=
      fun t x ↦ by
        rw [show (fun y ↦ viscousStress (0 : ℝ) 0 (jacobianMatrix (v t) y)) = fun _ ↦ 0 from
          funext fun y ↦ by ext i j; simp [viscousStress_apply]]
        ext i; rw [divMatrix_apply,
          show (fun _ : Euc 1 ↦ WithLp.toLp 2 fun j : Fin 1 ↦
            (0 : Matrix (Fin 1) (Fin 1) ℝ) i j) = fun _ ↦ (0 : Euc 1) from by ext y j; simp,
          hdiv_c]; rfl
    have hsol3 : SolvesStrongSys3 ρ 0 0 m 0 0 (fun _ _ ↦ 0) I Ω v φ lam g := by
      refine ⟨fun _ _ _ _ ↦ differentiableAt_const _,
        fun _ _ _ _ ↦ contDiffAt_const, fun α t _ x _ ↦ (hφ_cd α).contDiffAt.of_le (by norm_num),
        fun _ _ _ _ ↦ contDiffAt_const, fun _ _ _ _ _ ↦ contDiffAt_const,
        fun _ _ _ _ ↦ contDiffAt_const, fun t _ x _ ↦ ?_, fun α t _ x _ ↦ ?_,
        fun t _ x _ ↦ ?_, fun α t _ x _ ↦ ?_⟩
      · rw [sys3MomResidual_apply, hdt_ρ t x, hdiv_ρv t x, hdivM0 t x]
        simp [v, lam, g, TauCeti.PDE.directionalConvection_apply, gravBodyForce_apply]
      · rw [sys3MassResidual_apply,
          show phaseDiffusiveFlux m (fun γ ↦ φ γ t) (fun β ↦ g β t) α = 0 from funext fun y ↦ by
            simp [phaseDiffusiveFlux_apply, m, mobilityMatrix_apply],
          divVec_zero_field, mul_zero, add_zero]
        fin_cases α <;> dsimp
        · have hd : deriv (fun s ↦ φ 0 s x) t = -1 := by
            simp only [φ, ↓reduceIte]
            exact (((hasDerivAt_const t ((1 / 2 : ℝ) + x 0)).sub (hasDerivAt_id t)).congr_deriv
              (by ring)).deriv
          have hdv : divVec (fun y ↦ φ 0 t y • v t y) x = 1 := by
            have heq : (fun y : Euc 1 ↦ φ 0 t y • v t y) =
                fun y : Euc 1 ↦ ((1 / 2 : ℝ) + (1 : ℝ) * y 0 + (-t)) •
                  EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := funext fun y ↦ by
              simp only [φ, v, ↓reduceIte]; congr 1; ring
            rw [heq, hproj_div]
          rw [hd, hdv]; ring
        · have h10 : (1 : Fin 2) ≠ 0 := by decide
          have hd : deriv (fun s ↦ φ 1 s x) t = 1 := by
            simp only [φ, h10, ↓reduceIte]
            exact (((hasDerivAt_const t ((1 / 2 : ℝ) - x 0)).add (hasDerivAt_id t)).congr_deriv
              (by ring)).deriv
          have hdv : divVec (fun y ↦ φ 1 t y • v t y) x = -1 := by
            have heq : (fun y : Euc 1 ↦ φ 1 t y • v t y) =
                fun y : Euc 1 ↦ ((1 / 2 : ℝ) + (-1 : ℝ) * y 0 + t) •
                  EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := funext fun y ↦ by
              simp only [φ, v, h10, ↓reduceIte]; congr 1; ring
            rw [heq, hproj_div]
          rw [hd, hdv]; ring
      · simp only [sys3DivResidual_apply, v, hdiv_c, zero_add]
        simp [phaseDiffusiveFlux_def, m, hdiv_c]
      · simp [sys3ChemResidual_apply, g, lam, partialPsiPhi_apply, partialPsiGrad_def, hdiv_c]
  · exact (solvesStrongSys2_iff_solvesStrongSys3 Metric.isOpen_ball hρ_ne 0 0 (fun _ _ ↦ rfl) 0 0
      (fun _ _ ↦ 0) I v φ lam μ g fun _ _ _ _ _ ↦ by simp [g, chemPotG_apply, μ, lam]).mpr hsol3
  · exact hsol3
  · have hres : printedL605Sys3MomResidual ρ 0 0 0 0 v φ lam g 0 0 =
        (-1 / 2 : ℝ) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
      rw [printedL605Sys3MomResidual_apply, hdiv_ρv 0 0, hdivM0 0 0]
      simp [v, lam, g, TauCeti.PDE.directionalConvection_apply, gravBodyForce_apply]; norm_num
    rw [hres]
    intro h0
    have hcomp := congr_arg (fun w : Euc 1 ↦ w 0) h0
    simp at hcomp
  · have hres : printedL605Sys3MomResidual ρ 0 0 0 0 v φ lam g 0 0 =
        (-1 / 2 : ℝ) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
      rw [printedL605Sys3MomResidual_apply, hdiv_ρv 0 0, hdivM0 0 0]
      simp [v, lam, g, TauCeti.PDE.directionalConvection_apply, gravBodyForce_apply]; norm_num
    have hnorm : ‖EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ ^ 2 = 1 := by simp
    have hdtK : deriv (fun s ↦ (1 / 2 : ℝ) * totalDensity ρ (fun α ↦ φ α s 0) * ‖v s 0‖ ^ 2) 0 =
        1 / 2 := by
      simp_rw [v, hnorm, mul_one, hρ_eq]
      have hd : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * ((3 / 2 : ℝ) + (-1 : ℝ) * (0 : Euc 1) 0 + s))
          (1 / 2) 0 := by
        simpa using (((hasDerivAt_const (0 : ℝ) ((3 / 2 : ℝ) + (-1 : ℝ) * (0 : Euc 1) 0)).add
          (hasDerivAt_id (0 : ℝ))).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
      exact hd.deriv
    have hdivKv : divVec (fun y ↦ ((1 / 2 : ℝ) * totalDensity ρ (fun α ↦ φ α 0 y) *
        ‖v 0 y‖ ^ 2) • v 0 y) 0 = -(1 / 2 : ℝ) := by
      have heq : (fun y : Euc 1 ↦ ((1 / 2 : ℝ) * totalDensity ρ (fun α ↦ φ α 0 y) *
          ‖v 0 y‖ ^ 2) • v 0 y) = fun y : Euc 1 ↦
          ((3 / 4 : ℝ) + (-1 / 2 : ℝ) * y 0 + 0) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) :=
        funext fun y ↦ by
          simp only [v, hnorm, mul_one, hρ_eq]; congr 1; ring
      rw [heq, hproj_div]; norm_num
    rw [hres, hdtK, hdivKv]
    simp only [v, EuclideanSpace.inner_single_left]
    norm_num

end StrongSystems

end Papers.arxiv_2606_12256
