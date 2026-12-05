module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhammad Zakwan, Vaibhav Gupta, Alireza
   Karimi, Efe C. Balta, Giancarlo Ferrari-Trecate, "Controller Design for Structured
   State-space Models via Contraction Theory", arXiv:2604.07069 (v1),
   https://arxiv.org/abs/2604.07069. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.RandomizedSketching
public import PaperLib.Topology.MetricSpace.BiLipschitz
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.PosDef

import PaperLib.NumericalAnalysis.LinearAlgebra.Conditioning
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Matrix.QuadraticBounds

/-!
# Definitions and Preliminaries for Structured State-Space Model Control

Shared mathematical structures, bi-Lipschitz and Jacobian-disk bridges, discrete-time SSM
dynamics, discrete-time control contraction metrics, and matrix quadratic-form helpers for the
formalization of `arXiv:2604.07069v1`.

## Main declarations

- `Papers.«arxiv-2604.07069».biLipschitzWith_iff_mul_norm_le`,
  `Papers.«arxiv-2604.07069».fderivMatrix`,
  `Papers.«arxiv-2604.07069».minSingularValue_ge_and_l2OpNorm_le_of_biLipschitzWith`:
  Euclidean bi-Lipschitz characterization and Jacobian singular-value bounds.
- `Papers.«arxiv-2604.07069».IncrementalDiskBound`,
  `Papers.«arxiv-2604.07069».incrementalDiskBound_of_fderiv_sub_smul_le`,
  `Papers.«arxiv-2604.07069».biLipschitzWith_of_incrementalDiskBound`: incremental disk
  condition $\|(f(u) - f(v)) - \alpha (u - v)\| \le \beta \|u - v\|$.
- `Papers.«arxiv-2604.07069».StructuredStateSpace`: discrete-time SSM with linear recurrent unit
  $(A, B, C, D)$ and nonlinear scaffoldings $(\mathcal{S}_u, \mathcal{S}_y)$.
- `Papers.«arxiv-2604.07069».IsUniformlyBoundedMetric`,
  `Papers.«arxiv-2604.07069».IsContractingOn`: discrete-time control contraction condition.

## Source correspondence

- `content/prelims.tex:5-14`: bi-Lipschitz definition and Jacobian singular-value bounds.
- `content/prelims.tex:32-58`: discrete-time LRU (`eq:S4_RU`) and nonlinear SSM
  (`eq:SSM_nonlinear_model`).
- `content/prelims.tex:63-99`: discrete-time control-affine system (`eq:contraction:system`),
  differential dynamics (`eq:contraction:differential_system`), differential feedback
  (`equ:contraction:state_fbk`), and contraction definition (`def:contraction_condition`).
-/

public section

namespace Papers.arxiv_2604_07069

open Matrix
open scoped MatrixOrder Topology

/-! ### Bi-Lipschitz Mappings and Jacobians on Euclidean Space -/

section BiLipschitzAndJacobian

variable {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]

/-- On Euclidean spaces, `BiLipschitzWith (Real.toNNReal μ⁻¹) (Real.toNNReal ν) f` with
`0 < μ` and `0 ≤ ν` coincides with the two-sided norm inequality
`μ * ‖x - y‖ ≤ ‖f x - f y‖ ≤ ν * ‖x - y‖`. -/
theorem biLipschitzWith_iff_mul_norm_le {μ ν : ℝ} (hμ : 0 < μ) (hν : 0 ≤ ν)
    {f : EuclideanSpace ℝ ι₁ → EuclideanSpace ℝ ι₂} :
    BiLipschitzWith (Real.toNNReal μ⁻¹) (Real.toNNReal ν) f ↔
      ∀ x y, μ * ‖x - y‖ ≤ ‖f x - f y‖ ∧ ‖f x - f y‖ ≤ ν * ‖x - y‖ := by
  rw [biLipschitzWith_iff_dist]
  refine forall₂_congr fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (inv_nonneg.mpr hμ.le),
    Real.coe_toNNReal _ hν, le_inv_mul_iff₀ hμ]

/-- For a map `f` differentiable at `x` and globally `(μ, ν)`-bi-Lipschitz, its Fréchet
derivative at `x` satisfies `μ * ‖v‖ ≤ ‖fderiv ℝ f x v‖ ≤ ν * ‖v‖` for every `v`. -/
theorem mul_norm_le_fderiv_and_le_mul_norm {μ ν : ℝ} (hμ : 0 < μ) (hν : 0 ≤ ν)
    {f : EuclideanSpace ℝ ι₁ → EuclideanSpace ℝ ι₂}
    {x : EuclideanSpace ℝ ι₁} (hf_diff : DifferentiableAt ℝ f x)
    (hf_bl : BiLipschitzWith (Real.toNNReal μ⁻¹) (Real.toNNReal ν) f)
    (v : EuclideanSpace ℝ ι₁) :
    μ * ‖v‖ ≤ ‖fderiv ℝ f x v‖ ∧ ‖fderiv ℝ f x v‖ ≤ ν * ‖v‖ := by
  have hnorm := (biLipschitzWith_iff_mul_norm_le hμ hν).mp hf_bl
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
    have hsmul : HasDerivAt (fun t : ℝ ↦ t • v) ((1 : ℝ) • v) 0 :=
      (hasDerivAt_id (0 : ℝ)).smul_const v
    simpa only [one_smul] using hsmul.const_add x
  have hcomp : HasDerivAt (fun t : ℝ ↦ f (x + t • v)) (fderiv ℝ f x v) 0 :=
    hf_diff.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
  have hslope : Filter.Tendsto
      (fun t : ℝ ↦ t⁻¹ • (f (x + t • v) - f x)) (nhdsWithin 0 {0}ᶜ) (𝓝 (fderiv ℝ f x v)) := by
    simpa only [zero_smul, add_zero, zero_add, sub_zero, slope_def_module] using
      hcomp.tendsto_slope_zero
  have hnorm_tend : Filter.Tendsto
      (fun t : ℝ ↦ ‖t⁻¹ • (f (x + t • v) - f x)‖) (nhdsWithin 0 {0}ᶜ) (𝓝 ‖fderiv ℝ f x v‖) :=
    hslope.norm
  have hbound : ∀ᶠ t : ℝ in nhdsWithin 0 {0}ᶜ,
      μ * ‖v‖ ≤ ‖t⁻¹ • (f (x + t • v) - f x)‖ ∧
        ‖t⁻¹ • (f (x + t • v) - f x)‖ ≤ ν * ‖v‖ := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
    have hxy := hnorm (x + t • v) x
    simp only [add_sub_cancel_left, norm_smul, Real.norm_eq_abs] at hxy
    simp only [norm_smul, norm_inv, Real.norm_eq_abs]
    have ht_pos : 0 < |t| := abs_pos.mpr ht
    constructor
    · rw [le_inv_mul_iff₀ ht_pos]
      nlinarith [hxy.1]
    · rw [inv_mul_le_iff₀ ht_pos]
      nlinarith [hxy.2]
  exact ⟨ge_of_tendsto hnorm_tend (hbound.mono fun _ h ↦ h.1),
    le_of_tendsto hnorm_tend (hbound.mono fun _ h ↦ h.2)⟩

section JacobianMatrix

variable [DecidableEq ι₁]

/-- The Jacobian matrix of a map `f : EuclideanSpace ℝ ι₁ → EuclideanSpace ℝ ι₂` at `x` with
respect to the standard orthonormal bases. -/
noncomputable def fderivMatrix (f : EuclideanSpace ℝ ι₁ → EuclideanSpace ℝ ι₂)
    (x : EuclideanSpace ℝ ι₁) : Matrix ι₂ ι₁ ℝ :=
  LinearMap.toMatrix (EuclideanSpace.basisFun ι₁ ℝ).toBasis
    (EuclideanSpace.basisFun ι₂ ℝ).toBasis (fderiv ℝ f x : _ →ₗ[ℝ] _)

/-- Definitional formula for `fderivMatrix`. -/
theorem fderivMatrix_def (f : EuclideanSpace ℝ ι₁ → EuclideanSpace ℝ ι₂)
    (x : EuclideanSpace ℝ ι₁) :
    fderivMatrix f x =
      LinearMap.toMatrix (EuclideanSpace.basisFun ι₁ ℝ).toBasis
        (EuclideanSpace.basisFun ι₂ ℝ).toBasis (fderiv ℝ f x : _ →ₗ[ℝ] _) := by
  rfl

/-- Applying `fderivMatrix f x` via `Matrix.toEuclideanLin` recovers `fderiv ℝ f x`. -/
@[simp, grind =]
theorem toEuclideanLin_fderivMatrix (f : EuclideanSpace ℝ ι₁ → EuclideanSpace ℝ ι₂)
    (x : EuclideanSpace ℝ ι₁) :
    (fderivMatrix f x).toEuclideanLin = (fderiv ℝ f x : _ →ₗ[ℝ] _) := by
  rw [fderivMatrix_def, Matrix.toEuclideanLin_eq_toLin_orthonormal]
  exact Matrix.toLin_toMatrix _ _ _

/-- Coordinate action of `fderivMatrix f x`. -/
@[simp, grind =]
theorem fderivMatrix_mulVec (f : EuclideanSpace ℝ ι₁ → EuclideanSpace ℝ ι₂)
    (x v : EuclideanSpace ℝ ι₁) :
    fderivMatrix f x *ᵥ v.ofLp = (fderiv ℝ f x v).ofLp := by
  have h := congrArg (fun L : EuclideanSpace ℝ ι₁ →ₗ[ℝ] EuclideanSpace ℝ ι₂ ↦ (L v).ofLp)
    (toEuclideanLin_fderivMatrix f x)
  exact h

open scoped Matrix.Norms.L2Operator in
/-- Singular-value and Euclidean spectral-norm bounds for the Jacobian `fderivMatrix f x` of a
`(μ, ν)`-bi-Lipschitz map differentiable at `x`. -/
theorem minSingularValue_ge_and_l2OpNorm_le_of_biLipschitzWith [Nonempty ι₁]
    {μ ν : ℝ} (hμ : 0 < μ) (hν : 0 ≤ ν)
    {f : EuclideanSpace ℝ ι₁ → EuclideanSpace ℝ ι₂}
    {x : EuclideanSpace ℝ ι₁} (hf_diff : DifferentiableAt ℝ f x)
    (hf_bl : BiLipschitzWith (Real.toNNReal μ⁻¹) (Real.toNNReal ν) f) :
    μ ≤ (fderivMatrix f x).minSingularValue ∧ ‖fderivMatrix f x‖ ≤ ν := by
  have hv := fun v ↦ mul_norm_le_fderiv_and_le_mul_norm hμ hν hf_diff hf_bl v
  have hlin : ∀ v, μ * ‖v‖ ≤ ‖(fderivMatrix f x).toEuclideanLin v‖ ∧
      ‖(fderivMatrix f x).toEuclideanLin v‖ ≤ ν * ‖v‖ := fun v ↦ by
    simpa [toEuclideanLin_fderivMatrix] using hv v
  constructor
  · have hlt : Fintype.card ι₁ - 1 < Module.finrank ℝ (EuclideanSpace ℝ ι₁) := by
      rw [finrank_euclideanSpace]
      exact Nat.sub_lt Fintype.card_pos Nat.one_pos
    have heig :=
      (fderivMatrix f x).toEuclideanLin.hasEigenvalue_adjoint_comp_self_sq_singularValues hlt
    obtain ⟨v, hv⟩ := heig.exists_hasEigenvector
    have hv_apply :
        ((fderivMatrix f x).toEuclideanLin.adjoint ∘ₗ (fderivMatrix f x).toEuclideanLin) v =
          ((fderivMatrix f x).minSingularValue ^ 2) • v := by
      simpa [Matrix.minSingularValue_def] using hv.apply_eq_smul
    have hnorm_sq :
        ‖(fderivMatrix f x).toEuclideanLin v‖ ^ 2 =
          (fderivMatrix f x).minSingularValue ^ 2 * ‖v‖ ^ 2 := by
      calc
        ‖(fderivMatrix f x).toEuclideanLin v‖ ^ 2
          = inner ℝ ((fderivMatrix f x).toEuclideanLin v)
              ((fderivMatrix f x).toEuclideanLin v) := by
              rw [real_inner_self_eq_norm_sq]
        _ = inner ℝ v (((fderivMatrix f x).toEuclideanLin.adjoint ∘ₗ
              (fderivMatrix f x).toEuclideanLin) v) := by
              rw [LinearMap.comp_apply, ← LinearMap.adjoint_inner_right]
        _ = inner ℝ v (((fderivMatrix f x).minSingularValue ^ 2) • v) := by rw [hv_apply]
        _ = (fderivMatrix f x).minSingularValue ^ 2 * ‖v‖ ^ 2 := by
              rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
    have hsq_le : μ ^ 2 * ‖v‖ ^ 2 ≤ (fderivMatrix f x).minSingularValue ^ 2 * ‖v‖ ^ 2 := by
      rw [← mul_pow, ← hnorm_sq]
      exact pow_le_pow_left₀ (mul_nonneg hμ.le (norm_nonneg v)) (hlin v).1 2
    have hv_sq_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv.2)
    have hsq : μ ^ 2 ≤ (fderivMatrix f x).minSingularValue ^ 2 :=
      le_of_mul_le_mul_right hsq_le hv_sq_pos
    nlinarith [(fderivMatrix f x).minSingularValue_nonneg, hμ.le]
  · rw [Matrix.l2_opNorm_def]
    exact ContinuousLinearMap.opNorm_le_bound _ hν fun v ↦ (hlin v).2

end JacobianMatrix

end BiLipschitzAndJacobian

/-! ### Incremental Sector / Disk Condition -/

section IncrementalDisk

variable {ι : Type*} [Fintype ι]

/-- The incremental disk (sector) bound with center `α` and radius `β`:
`‖(f u - f v) - α • (u - v)‖ ≤ β * ‖u - v‖` for all `u, v`. When `α = (ν + μ) / 2` and
`β = (ν - μ) / 2` (`0 < μ ≤ ν`), this strengthens `(μ, ν)`-bi-Lipschitzness to confine the
differential/incremental gain to the operator disk of center `α I` and radius `β`. -/
def IncrementalDiskBound (α β : ℝ) (f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) : Prop :=
  ∀ u v : EuclideanSpace ℝ ι, ‖(f u - f v) - α • (u - v)‖ ≤ β * ‖u - v‖

/-- Definitional expansion of `IncrementalDiskBound`. -/
theorem incrementalDiskBound_def (α β : ℝ) (f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) :
    IncrementalDiskBound α β f =
      (∀ u v : EuclideanSpace ℝ ι, ‖(f u - f v) - α • (u - v)‖ ≤ β * ‖u - v‖) := by
  rfl

/-- Characterization of `IncrementalDiskBound`. -/
@[simp, grind =]
theorem incrementalDiskBound_iff (α β : ℝ) (f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) :
    IncrementalDiskBound α β f ↔
      ∀ u v : EuclideanSpace ℝ ι, ‖(f u - f v) - α • (u - v)‖ ≤ β * ‖u - v‖ :=
  Iff.rfl

/-- Applying `IncrementalDiskBound` to a pair of inputs. -/
theorem IncrementalDiskBound.norm_sub_smul_le {α β : ℝ}
    {f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hf : IncrementalDiskBound α β f)
    (u v : EuclideanSpace ℝ ι) :
    ‖(f u - f v) - α • (u - v)‖ ≤ β * ‖u - v‖ :=
  hf u v

/-- Every map satisfying `IncrementalDiskBound α β f` with `β < α` (so `μ = α - β > 0` and
`ν = α + β`) is `(α - β, α + β)`-bi-Lipschitz. -/
theorem biLipschitzWith_of_incrementalDiskBound {α β : ℝ} (hβα : β < α) (hβ : 0 ≤ β)
    {f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hf : IncrementalDiskBound α β f) :
    BiLipschitzWith (Real.toNNReal (α - β)⁻¹) (Real.toNNReal (α + β)) f := by
  have hμ : 0 < α - β := sub_pos.mpr hβα
  have hα : 0 ≤ α := hβ.trans hβα.le
  rw [biLipschitzWith_iff_mul_norm_le hμ (add_nonneg hα hβ)]
  intro u v
  have hd := hf u v
  constructor
  · have htri : ‖α • (u - v)‖ ≤ ‖f u - f v‖ + ‖(f u - f v) - α • (u - v)‖ := by
      calc
        ‖α • (u - v)‖ = ‖(f u - f v) - ((f u - f v) - α • (u - v))‖ := by
          simp only [sub_sub_cancel]
        _ ≤ ‖f u - f v‖ + ‖(f u - f v) - α • (u - v)‖ := norm_sub_le _ _
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hα] at htri
    linarith
  · calc
      ‖f u - f v‖ = ‖((f u - f v) - α • (u - v)) + α • (u - v)‖ := by
        simp only [sub_add_cancel]
      _ ≤ ‖(f u - f v) - α • (u - v)‖ + ‖α • (u - v)‖ := norm_add_le _ _
      _ ≤ β * ‖u - v‖ + α * ‖u - v‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hα]
        exact add_le_add_left hd _
      _ = (α + β) * ‖u - v‖ := by ring

open scoped Matrix.Norms.L2Operator in
/-- Mean-value criterion: if `f` is differentiable everywhere and its Jacobian stays inside the
closed operator ball of radius `β` around `α • 1`, then `IncrementalDiskBound α β f` holds. -/
theorem incrementalDiskBound_of_fderiv_sub_smul_le [DecidableEq ι] {α β : ℝ}
    {f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hf_diff : ∀ z, DifferentiableAt ℝ f z)
    (hJ : ∀ z, ‖fderivMatrix f z - α • 1‖ ≤ β) :
    IncrementalDiskBound α β f := by
  intro u v
  let φ : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι := α • ContinuousLinearMap.id ℝ _
  have hnorm : ∀ z ∈ Set.univ, ‖fderiv ℝ f z - φ‖ ≤ β := by
    intro z _
    have hmat :
        ((fderiv ℝ f z - φ : _ →L[ℝ] _) : _ →ₗ[ℝ] _) =
          (fderivMatrix f z - α • (1 : Matrix ι ι ℝ)).toEuclideanLin := by
      ext w i
      simp [φ, toEuclideanLin_fderivMatrix]
    have hclm : fderiv ℝ f z - φ =
        (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap)
          (fderivMatrix f z - α • (1 : Matrix ι ι ℝ)) := by
      ext w i
      exact congrArg (fun L : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι ↦ (L w).ofLp i) hmat
    rw [hclm, ← Matrix.l2_opNorm_def]
    exact hJ z
  have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le' (𝕜 := ℝ) (φ := φ)
    (fun z _ ↦ hf_diff z) hnorm convex_univ (Set.mem_univ v) (Set.mem_univ u)
  simpa [φ] using hmv

end IncrementalDisk

/-! ### Structured State-Space Models and Contraction Metrics -/

section SSMDefs

/-- A discrete-time Structured State-Space Model (SSM) consisting of a linear recurrent unit
$(A, B, C, D)$ together with input scaffolding $\mathcal{S}_u$ and output scaffolding
$\mathcal{S}_y$:
$x_{k+1} = A x_k + B \mathcal{S}_u(u_k)$ and
$y_k = \mathcal{S}_y(C x_k + D \mathcal{S}_u(u_k))$. -/
structure StructuredStateSpace (ιx ιu ιuBar ιyBar ιy : Type*) where
  /-- Linear recurrent unit state transition matrix $A$. -/
  A : Matrix ιx ιx ℝ
  /-- Linear recurrent unit lifted-input matrix $B$. -/
  B : Matrix ιx ιuBar ℝ
  /-- Linear recurrent unit pre-projection output matrix $C$. -/
  C : Matrix ιyBar ιx ℝ
  /-- Linear recurrent unit feedthrough matrix $D$. -/
  D : Matrix ιyBar ιuBar ℝ
  /-- Nonlinear input lifting map $\mathcal{S}_u$. -/
  Su : EuclideanSpace ℝ ιu → EuclideanSpace ℝ ιuBar
  /-- Nonlinear output projection map $\mathcal{S}_y$. -/
  Sy : EuclideanSpace ℝ ιyBar → EuclideanSpace ℝ ιy

section SSMOperations

variable {ιx ιu ιuBar ιyBar ιy : Type*}
variable [Fintype ιx] [Fintype ιuBar] [DecidableEq ιx] [DecidableEq ιuBar]

/-- One-step nonlinear state transition $x_{k+1} = A x_k + B \mathcal{S}_u(u_k)$ of an SSM. -/
noncomputable def StructuredStateSpace.stateStep
    (ssm : StructuredStateSpace ιx ιu ιuBar ιyBar ιy)
    (x : EuclideanSpace ℝ ιx) (u : EuclideanSpace ℝ ιu) : EuclideanSpace ℝ ιx :=
  ssm.A.toEuclideanLin x + ssm.B.toEuclideanLin (ssm.Su u)

/-- Definitional formula for `StructuredStateSpace.stateStep`. -/
theorem StructuredStateSpace.stateStep_def
    (ssm : StructuredStateSpace ιx ιu ιuBar ιyBar ιy)
    (x : EuclideanSpace ℝ ιx) (u : EuclideanSpace ℝ ιu) :
    ssm.stateStep x u = ssm.A.toEuclideanLin x + ssm.B.toEuclideanLin (ssm.Su u) := by
  rfl

/-- Instantaneous nonlinear output $y_k = \mathcal{S}_y(C x_k + D \mathcal{S}_u(u_k))$ of an SSM. -/
noncomputable def StructuredStateSpace.outputAt
    (ssm : StructuredStateSpace ιx ιu ιuBar ιyBar ιy)
    (x : EuclideanSpace ℝ ιx) (u : EuclideanSpace ℝ ιu) : EuclideanSpace ℝ ιy :=
  ssm.Sy (ssm.C.toEuclideanLin x + ssm.D.toEuclideanLin (ssm.Su u))

/-- Definitional formula for `StructuredStateSpace.outputAt`. -/
theorem StructuredStateSpace.outputAt_def
    (ssm : StructuredStateSpace ιx ιu ιuBar ιyBar ιy)
    (x : EuclideanSpace ℝ ιx) (u : EuclideanSpace ℝ ιu) :
    ssm.outputAt x u = ssm.Sy (ssm.C.toEuclideanLin x + ssm.D.toEuclideanLin (ssm.Su u)) := by
  rfl

/-- Discrete-time state trajectory generated by an input sequence `u : ℕ → EuclideanSpace ℝ ιu`
starting from `x₀`. -/
noncomputable def StructuredStateSpace.stateTraj
    (ssm : StructuredStateSpace ιx ιu ιuBar ιyBar ιy)
    (x₀ : EuclideanSpace ℝ ιx) (u : ℕ → EuclideanSpace ℝ ιu) : ℕ → EuclideanSpace ℝ ιx :=
  Nat.rec x₀ fun k xk ↦ ssm.stateStep xk (u k)

/-- Initial condition of `StructuredStateSpace.stateTraj`. -/
@[simp, grind =]
theorem StructuredStateSpace.stateTraj_zero
    (ssm : StructuredStateSpace ιx ιu ιuBar ιyBar ιy)
    (x₀ : EuclideanSpace ℝ ιx) (u : ℕ → EuclideanSpace ℝ ιu) :
    ssm.stateTraj x₀ u 0 = x₀ := by
  rfl

/-- One-step recurrence of `StructuredStateSpace.stateTraj`. -/
@[simp, grind =]
theorem StructuredStateSpace.stateTraj_succ
    (ssm : StructuredStateSpace ιx ιu ιuBar ιyBar ιy)
    (x₀ : EuclideanSpace ℝ ιx) (u : ℕ → EuclideanSpace ℝ ιu) (k : ℕ) :
    ssm.stateTraj x₀ u (k + 1) = ssm.stateStep (ssm.stateTraj x₀ u k) (u k) := by
  rfl

/-- Output trajectory corresponding to `StructuredStateSpace.stateTraj`. -/
noncomputable def StructuredStateSpace.outputTraj
    (ssm : StructuredStateSpace ιx ιu ιuBar ιyBar ιy)
    (x₀ : EuclideanSpace ℝ ιx) (u : ℕ → EuclideanSpace ℝ ιu) (k : ℕ) : EuclideanSpace ℝ ιy :=
  ssm.outputAt (ssm.stateTraj x₀ u k) (u k)

/-- Definitional expansion of `StructuredStateSpace.outputTraj`. -/
theorem StructuredStateSpace.outputTraj_def
    (ssm : StructuredStateSpace ιx ιu ιuBar ιyBar ιy)
    (x₀ : EuclideanSpace ℝ ιx) (u : ℕ → EuclideanSpace ℝ ιu) (k : ℕ) :
    ssm.outputTraj x₀ u k = ssm.outputAt (ssm.stateTraj x₀ u k) (u k) := by
  rfl

/-- Closed-loop transition map $\Phi(x) = A x + B \mathcal{S}_u(K x)$ under linear static state
feedback $u = K x$. -/
noncomputable def StructuredStateSpace.closedLoopMap
    (ssm : StructuredStateSpace ιx ιu ιuBar ιyBar ιy) (K : Matrix ιu ιx ℝ)
    (x : EuclideanSpace ℝ ιx) : EuclideanSpace ℝ ιx :=
  ssm.stateStep x (K.toEuclideanLin x)

/-- Definitional expansion of `StructuredStateSpace.closedLoopMap`. -/
theorem StructuredStateSpace.closedLoopMap_def
    (ssm : StructuredStateSpace ιx ιu ιuBar ιyBar ιy) (K : Matrix ιu ιx ℝ)
    (x : EuclideanSpace ℝ ιx) :
    ssm.closedLoopMap K x = ssm.stateStep x (K.toEuclideanLin x) := by
  rfl

end SSMOperations

section ContractionCondition

variable {ιx ιu : Type*}

/-- A matrix-valued metric $M : \mathbb{R}^{n_x} \to \mathbb{R}^{n_x \times n_x}$ is uniformly
bounded, symmetric, and positive definite on $X \subseteq \mathbb{R}^{n_x}$ if there exist constants
$0 < c_{\mathrm{lo}} \le c_{\mathrm{hi}}$ such that $(M(x))$ is symmetric and
$c_{\mathrm{lo}} I \preceq M(x) \preceq c_{\mathrm{hi}} I$ (and hence $M(x) \succ 0$) for all
$x \in X$. -/
def IsUniformlyBoundedMetric [DecidableEq ιx] (X : Set (EuclideanSpace ℝ ιx))
    (M : EuclideanSpace ℝ ιx → Matrix ιx ιx ℝ) : Prop :=
  ∃ cLo cHi : ℝ, 0 < cLo ∧ cLo ≤ cHi ∧
    ∀ x ∈ X, (M x).PosDef ∧ cLo • (1 : Matrix ιx ιx ℝ) ≤ M x ∧ M x ≤ cHi • (1 : Matrix ιx ιx ℝ)

/-- Definitional formula for `IsUniformlyBoundedMetric`. -/
theorem isUniformlyBoundedMetric_def [DecidableEq ιx] (X : Set (EuclideanSpace ℝ ιx))
    (M : EuclideanSpace ℝ ιx → Matrix ιx ιx ℝ) :
    IsUniformlyBoundedMetric X M =
      (∃ cLo cHi : ℝ, 0 < cLo ∧ cLo ≤ cHi ∧ ∀ x ∈ X,
        (M x).PosDef ∧ cLo • (1 : Matrix ιx ιx ℝ) ≤ M x ∧ M x ≤ cHi • (1 : Matrix ιx ιx ℝ)) := by
  rfl

/-- Every constant positive-definite matrix `M₀` induces a uniformly bounded metric on any set. -/
theorem isUniformlyBoundedMetric_const [Finite ιx] [DecidableEq ιx]
    {X : Set (EuclideanSpace ℝ ιx)} {M₀ : Matrix ιx ιx ℝ} (hM₀ : M₀.PosDef) :
    IsUniformlyBoundedMetric X (fun _ ↦ M₀) := by
  let _instF : Fintype ιx := Fintype.ofFinite ιx
  obtain ⟨a, b, ha, hb, hquad⟩ := TauCeti.exists_uniform_quadratic_bounds
    (fun _ : Unit ↦ M₀) continuous_const (fun _ ↦ hM₀)
  refine ⟨a, max a b, ha, le_max_left a b, fun _ _ ↦ ⟨hM₀, ?_, ?_⟩⟩
  · rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hM₀.isHermitian.sub (Matrix.isHermitian_one.smul (IsSelfAdjoint.all a)), fun v ↦ ?_⟩
    have hv := (hquad () (WithLp.toLp 2 v)).1
    simp only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, sub_nonneg] at hv ⊢
    calc
      a * (v ⬝ᵥ v) = a * ‖WithLp.toLp 2 v‖ ^ 2 := by
        congr 1
        rw [EuclideanSpace.norm_sq_eq]
        simp [dotProduct, pow_two]
      _ ≤ M₀.toQuadraticForm' v := hv
      _ = v ⬝ᵥ (M₀ *ᵥ v) := by rw [Matrix.toQuadraticForm'_apply]
  · rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨(Matrix.isHermitian_one.smul (IsSelfAdjoint.all (max a b))).sub hM₀.isHermitian,
      fun v ↦ ?_⟩
    have hv := (hquad () (WithLp.toLp 2 v)).2
    simp only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, sub_nonneg]
    calc
      v ⬝ᵥ (M₀ *ᵥ v) = M₀.toQuadraticForm' v := by rw [Matrix.toQuadraticForm'_apply]
      _ ≤ b * ‖WithLp.toLp 2 v‖ ^ 2 := hv
      _ ≤ (max a b) * ‖WithLp.toLp 2 v‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (le_max_right a b) (sq_nonneg _)
      _ = (max a b) * (v ⬝ᵥ v) := by
        congr 1
        rw [EuclideanSpace.norm_sq_eq]
        simp [dotProduct, pow_two]

/-- Discrete-time contraction condition (`def:contraction_condition`): a control-affine system
$x_{k+1} = f(x_k) + g(x_k) u_k$ with closed-loop state feedback $u_k = \kappa(x_k)$ (and
differential controller $K(x) = D\kappa(x)$) is contracting on a subset $\mathcal{X}$ with
respect to a uniformly bounded metric $M$ and contraction rate $\rho \in (0, 1)$ if
$(A(x) + B(x) K(x))^\top M(f(x) + g(x)\kappa(x)) (A(x) + B(x) K(x)) - (1 - \rho) M(x) \prec 0$
for all $x \in \mathcal{X}$, where $A(x)$ and $B(x)$ are the partial Jacobians of
$x_{k+1}$ with respect to $x_k$ and $u_k$. -/
def IsContractingOn [Fintype ιx] [Fintype ιu] [DecidableEq ιx] [DecidableEq ιu]
    (f : EuclideanSpace ℝ ιx → EuclideanSpace ℝ ιx)
    (g : EuclideanSpace ℝ ιx → Matrix ιx ιu ℝ) (κ : EuclideanSpace ℝ ιx → EuclideanSpace ℝ ιu)
    (X : Set (EuclideanSpace ℝ ιx)) (M : EuclideanSpace ℝ ιx → Matrix ιx ιx ℝ)
    (ρ : ℝ) : Prop :=
  IsUniformlyBoundedMetric X M ∧ ρ ∈ Set.Ioo (0 : ℝ) 1 ∧
    ∀ x ∈ X,
      let next := f x + (g x).toEuclideanLin (κ x)
      let A_k := fderivMatrix (fun z ↦ f z + (g z).toEuclideanLin (κ x)) x
      let B_k := g x
      let K_k := fderivMatrix κ x
      ((1 - ρ) • M x - (A_k + B_k * K_k)ᵀ * M next * (A_k + B_k * K_k)).PosDef

/-- Unfolding characterization of `IsContractingOn`. -/
theorem isContractingOn_iff [Fintype ιx] [Fintype ιu] [DecidableEq ιx] [DecidableEq ιu]
    (f : EuclideanSpace ℝ ιx → EuclideanSpace ℝ ιx)
    (g : EuclideanSpace ℝ ιx → Matrix ιx ιu ℝ) (κ : EuclideanSpace ℝ ιx → EuclideanSpace ℝ ιu)
    (X : Set (EuclideanSpace ℝ ιx)) (M : EuclideanSpace ℝ ιx → Matrix ιx ιx ℝ)
    (ρ : ℝ) :
    IsContractingOn f g κ X M ρ ↔
      IsUniformlyBoundedMetric X M ∧ ρ ∈ Set.Ioo (0 : ℝ) 1 ∧
        ∀ x ∈ X,
          let next := f x + (g x).toEuclideanLin (κ x)
          let A_k := fderivMatrix (fun z ↦ f z + (g z).toEuclideanLin (κ x)) x
          let K_k := fderivMatrix κ x
          ((1 - ρ) • M x - (A_k + g x * K_k)ᵀ * M next * (A_k + g x * K_k)).PosDef := by
  rfl

/-- Chain-rule identification: for differentiable `f`, `g`, `κ`, the closed-loop Jacobian of
$x \mapsto f(x) + g(x) \kappa(x)$ equals $A(x) + B(x) K(x)$. -/
theorem fderivMatrix_controlAffine_eq [Fintype ιx] [Fintype ιu] [DecidableEq ιx] [DecidableEq ιu]
    (f : EuclideanSpace ℝ ιx → EuclideanSpace ℝ ιx)
    (g : EuclideanSpace ℝ ιx → Matrix ιx ιu ℝ) (κ : EuclideanSpace ℝ ιx → EuclideanSpace ℝ ιu)
    (x : EuclideanSpace ℝ ιx)
    (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ (fun z ↦ (g z).toEuclideanLin.toContinuousLinearMap) x)
    (hκ : DifferentiableAt ℝ κ x) :
    fderivMatrix (fun z ↦ f z + (g z).toEuclideanLin (κ z)) x =
      fderivMatrix (fun z ↦ f z + (g z).toEuclideanLin (κ x)) x + g x * fderivMatrix κ x := by
  have hg_ev : DifferentiableAt ℝ (fun z ↦ (g z).toEuclideanLin (κ x)) x :=
    (hg.hasFDerivAt.clm_apply (hasFDerivAt_const (κ x) x)).differentiableAt
  have h1 : HasFDerivAt (fun z ↦ f z + (g z).toEuclideanLin (κ x))
      (fderiv ℝ f x + fderiv ℝ (fun z ↦ (g z).toEuclideanLin (κ x)) x) x :=
    hf.hasFDerivAt.add hg_ev.hasFDerivAt
  have h2 : HasFDerivAt (fun z ↦ f z + (g z).toEuclideanLin (κ z))
      (fderiv ℝ f x +
        (((g x).toEuclideanLin.toContinuousLinearMap).comp (fderiv ℝ κ x) +
          (fderiv ℝ (fun z ↦ (g z).toEuclideanLin.toContinuousLinearMap) x).flip (κ x))) x :=
    hf.hasFDerivAt.add (hg.hasFDerivAt.clm_apply hκ.hasFDerivAt)
  have h3 : HasFDerivAt (fun z ↦ (g z).toEuclideanLin (κ x))
      (((g x).toEuclideanLin.toContinuousLinearMap).comp (0 : EuclideanSpace ℝ ιx →L[ℝ] _) +
        (fderiv ℝ (fun z ↦ (g z).toEuclideanLin.toContinuousLinearMap) x).flip (κ x)) x :=
    hg.hasFDerivAt.clm_apply (hasFDerivAt_const (κ x) x)
  have hflip : fderiv ℝ (fun z ↦ (g z).toEuclideanLin (κ x)) x =
      (fderiv ℝ (fun z ↦ (g z).toEuclideanLin.toContinuousLinearMap) x).flip (κ x) := by
    simpa [ContinuousLinearMap.comp_zero, zero_add] using h3.fderiv
  have hfd_eq : fderiv ℝ (fun z ↦ f z + (g z).toEuclideanLin (κ z)) x =
      fderiv ℝ (fun z ↦ f z + (g z).toEuclideanLin (κ x)) x +
        (g x).toEuclideanLin.toContinuousLinearMap.comp (fderiv ℝ κ x) := by
    rw [h2.fderiv, h1.fderiv, hflip]
    ext v i
    simp only [add_apply, ContinuousLinearMap.comp_apply, PiLp.add_apply]
    ring
  have hmul : (g x * fderivMatrix κ x).toEuclideanLin =
      (g x).toEuclideanLin.comp (fderivMatrix κ x).toEuclideanLin := by
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toEuclideanLin_eq_toLin_orthonormal,
      Matrix.toEuclideanLin_eq_toLin_orthonormal]
    exact Matrix.toLin_mul (EuclideanSpace.basisFun ιx ℝ).toBasis
      (EuclideanSpace.basisFun ιu ℝ).toBasis (EuclideanSpace.basisFun ιx ℝ).toBasis
      (g x) (fderivMatrix κ x)
  apply Matrix.toEuclideanLin.injective
  rw [map_add, toEuclideanLin_fderivMatrix, toEuclideanLin_fderivMatrix, hmul,
    toEuclideanLin_fderivMatrix]
  ext v i
  exact congrArg (fun L : EuclideanSpace ℝ ιx →L[ℝ] EuclideanSpace ℝ ιx ↦ (L v).ofLp i) hfd_eq

end ContractionCondition

end SSMDefs

/-! ### Quadratic Form, LMI Congruence, and Rank-One Matrix Helpers -/

section MatrixHelpers

/-- If `P` and `Yᵀ + Y - P` are positive definite, then `Y` is invertible (`IsUnit Y`). -/
theorem isUnit_of_add_transpose_sub_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P Y : Matrix ι ι ℝ} (hP : P.PosDef) (hY : (Yᵀ + Y - P).PosDef) : IsUnit Y := by
  refine Matrix.mulVec_injective_iff_isUnit.mp fun x₁ x₂ h ↦ ?_
  have h0 : Y *ᵥ (x₁ - x₂) = 0 := by rw [mulVec_sub, h, sub_self]
  by_contra hne
  have hz : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hne
  have hpos := hY.dotProduct_mulVec_pos hz
  have hPpos := hP.dotProduct_mulVec_pos hz
  rw [star_trivial] at hpos hPpos
  have hYt : (x₁ - x₂) ⬝ᵥ (Yᵀ *ᵥ (x₁ - x₂)) = (x₁ - x₂) ⬝ᵥ (Y *ᵥ (x₁ - x₂)) := by
    rw [dotProduct_transpose_mulVec, dotProduct_comm]
  have hmul : (x₁ - x₂) ⬝ᵥ ((Yᵀ + Y - P) *ᵥ (x₁ - x₂)) =
      2 * ((x₁ - x₂) ⬝ᵥ (Y *ᵥ (x₁ - x₂))) - (x₁ - x₂) ⬝ᵥ (P *ᵥ (x₁ - x₂)) := by
    rw [sub_mulVec, add_mulVec, dotProduct_sub, dotProduct_add, hYt]
    ring
  rw [hmul, h0, dotProduct_zero, mul_zero, zero_sub] at hpos
  linarith

/-- For a positive-definite real matrix `P`, its quadratic form satisfies uniform upper and lower
bounds `0 < cLo ≤ cHi` in Euclidean norm squared. -/
theorem exists_posDef_quad_bounds {ι : Type*} [Fintype ι] {P : Matrix ι ι ℝ} (hP : P.PosDef) :
    ∃ cLo cHi : ℝ, 0 < cLo ∧ cLo ≤ cHi ∧
      ∀ v : EuclideanSpace ℝ ι,
        cLo * ‖v‖ ^ 2 ≤ v.ofLp ⬝ᵥ (P *ᵥ v.ofLp) ∧ v.ofLp ⬝ᵥ (P *ᵥ v.ofLp) ≤ cHi * ‖v‖ ^ 2 := by
  classical
  obtain ⟨a, b, ha, hb, hquad⟩ := TauCeti.exists_uniform_quadratic_bounds
    (fun _ : Unit ↦ P) continuous_const (fun _ ↦ hP)
  refine ⟨a, max a b, ha, le_max_left a b, fun v ↦ ?_⟩
  have hv := hquad () v
  rw [Matrix.toQuadraticForm'_apply] at hv
  exact ⟨hv.1, hv.2.trans (mul_le_mul_of_nonneg_right (le_max_right a b) (sq_nonneg _))⟩

open scoped Matrix.Norms.L2Operator in
/-- Given vectors `r, w` with `‖r‖ ≤ β * ‖w‖` (`0 ≤ β`), there exists a matrix `Δ` of Euclidean
spectral norm at most `1` such that `(β • Δ) *ᵥ w.ofLp = r.ofLp`. -/
theorem exists_l2OpNorm_le_one_mulVec_eq {ιu : Type*} [Fintype ιu] [DecidableEq ιu]
    {β : ℝ} (hβ : 0 ≤ β) (r w : EuclideanSpace ℝ ιu) (hrw : ‖r‖ ≤ β * ‖w‖) :
    ∃ Δ : Matrix ιu ιu ℝ, ‖Δ‖ ≤ 1 ∧ (β • Δ) *ᵥ w.ofLp = r.ofLp := by
  by_cases hβ0 : β = 0
  · refine ⟨0, by simp, ?_⟩
    have hr0 : r = 0 := norm_le_zero_iff.mp (by simpa [hβ0] using hrw)
    simp [hr0]
  · have hβpos : 0 < β := lt_of_le_of_ne hβ (Ne.symm hβ0)
    by_cases hw0 : w = 0
    · refine ⟨0, by simp, ?_⟩
      have hr0 : r = 0 := norm_le_zero_iff.mp (by simpa [hw0] using hrw)
      simp [hr0, hw0]
    · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      let c : ℝ := (β * ‖w‖ ^ 2)⁻¹
      let Δ : Matrix ιu ιu ℝ := c • Matrix.vecMulVec r.ofLp w.ofLp
      refine ⟨Δ, ?_, ?_⟩
      · rw [Matrix.l2_opNorm_def]
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ ?_
        have hmul : (Matrix.toEuclideanLin Δ) z = (c * inner ℝ w z) • r := by
          ext i
          have hid : ((Matrix.toEuclideanLin Δ) z).ofLp i =
              c * ∑ j, (r.ofLp i * w.ofLp j) * z.ofLp j := by
            simp only [Δ, Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
              Matrix.smul_mulVec, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply,
              Pi.smul_apply, smul_eq_mul]
          rw [hid]
          have hsum : ∑ j, r.ofLp i * w.ofLp j * z.ofLp j =
              (∑ j, w.ofLp j * z.ofLp j) * r.ofLp i := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
          rw [hsum]
          have hinn : inner ℝ w z = ∑ j, w.ofLp j * z.ofLp j := by
            rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
            exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
          rw [ ← hinn]
          simp only [PiLp.smul_apply, smul_eq_mul]
          ring
        change ‖(Matrix.toEuclideanLin Δ) z‖ ≤ 1 * ‖z‖
        rw [hmul, norm_smul, Real.norm_eq_abs, one_mul]
        have hcs : |inner ℝ w z| ≤ ‖w‖ * ‖z‖ := abs_real_inner_le_norm w z
        have hc_nonneg : 0 ≤ c := inv_nonneg.mpr (by positivity)
        calc
          |c * inner ℝ w z| * ‖r‖ = c * |inner ℝ w z| * ‖r‖ := by
            rw [abs_mul, abs_of_nonneg hc_nonneg]
          _ ≤ c * (‖w‖ * ‖z‖) * (β * ‖w‖) := by gcongr
          _ = ‖z‖ := by
            dsimp only [c]
            field_simp [hβpos.ne', hw_pos.ne']
      · have hww : w.ofLp ⬝ᵥ w.ofLp = ‖w‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
        ext i
        have hid : ((β • Δ) *ᵥ w.ofLp) i =
            β * (c * ∑ j, (r.ofLp i * w.ofLp j) * w.ofLp j) := by
          simp only [Δ, Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.vecMulVec_apply,
            smul_eq_mul, mul_assoc, Finset.mul_sum]
        rw [hid]
        have hsum : ∑ j, (r.ofLp i * w.ofLp j) * w.ofLp j =
            r.ofLp i * (w.ofLp ⬝ᵥ w.ofLp) := by
          rw [dotProduct, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hsum, hww]
        dsimp only [c]
        field_simp [hβpos.ne', hw_pos.ne']

/-- Completing the square on a `2 × 2` symmetric block matrix: if `P` and
`(1 - ρ) • P - A_cl * P * A_clᵀ` are positive definite, then
`fromBlocks ((1 - ρ) • P) (A_cl * P) (P * A_clᵀ) P` is positive definite. -/
theorem posDef_fromBlocks_schur_upper {ιx : Type*} [Fintype ιx] {P A_cl : Matrix ιx ιx ℝ} {ρ : ℝ}
    (hP : P.PosDef) (hSchur : ((1 - ρ) • P - A_cl * P * A_clᵀ).PosDef) :
    (fromBlocks ((1 - ρ) • P) (A_cl * P) (P * A_clᵀ) P).PosDef := by
  have hPT : Pᵀ = P := hP.isHermitian.eq
  have hsymm : (fromBlocks ((1 - ρ) • P) (A_cl * P) (P * A_clᵀ) P).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.fromBlocks_transpose, Matrix.transpose_smul, hPT, Matrix.transpose_mul,
      Matrix.transpose_transpose, hPT, Matrix.transpose_mul, hPT]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun x hx ↦ ?_
  let x₁ : ιx → ℝ := x ∘ Sum.inl
  let x₂ : ιx → ℝ := x ∘ Sum.inr
  have hid : star x ⬝ᵥ fromBlocks ((1 - ρ) • P) (A_cl * P) (P * A_clᵀ) P *ᵥ x =
      x₁ ⬝ᵥ ((1 - ρ) • P - A_cl * P * A_clᵀ) *ᵥ x₁ +
        (x₂ + A_clᵀ *ᵥ x₁) ⬝ᵥ P *ᵥ (x₂ + A_clᵀ *ᵥ x₁) := by
    simp only [star_trivial]
    rw [Matrix.fromBlocks_mulVec]
    have hsplit : ∀ a b c d : ιx → ℝ,
        (Sum.elim a b) ⬝ᵥ (Sum.elim c d) = a ⬝ᵥ c + b ⬝ᵥ d := fun a b c d ↦ by
      simp [dotProduct, Fintype.sum_sum_type]
    rw [← Sum.elim_comp_inl_inr x, hsplit]
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]
    change x₁ ⬝ᵥ (((1 - ρ) • P) *ᵥ x₁ + (A_cl * P) *ᵥ x₂) +
        x₂ ⬝ᵥ ((P * A_clᵀ) *ᵥ x₁ + P *ᵥ x₂) =
      x₁ ⬝ᵥ ((1 - ρ) • P - A_cl * P * A_clᵀ) *ᵥ x₁ +
        (x₂ + A_clᵀ *ᵥ x₁) ⬝ᵥ P *ᵥ (x₂ + A_clᵀ *ᵥ x₁)
    rw [sub_mulVec, dotProduct_sub, mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
      dotProduct_add, dotProduct_add]
    have hc1 : x₁ ⬝ᵥ ((A_cl * P) *ᵥ x₂) = (A_clᵀ *ᵥ x₁) ⬝ᵥ (P *ᵥ x₂) := by
      rw [← mulVec_mulVec, ← dotProduct_transpose_mulVec, dotProduct_comm]
    have hc2 : x₂ ⬝ᵥ ((P * A_clᵀ) *ᵥ x₁) = (A_clᵀ *ᵥ x₁) ⬝ᵥ (P *ᵥ x₂) := by
      rw [← mulVec_mulVec, ← dotProduct_transpose_mulVec, hPT, dotProduct_comm]
    have hc3 : x₂ ⬝ᵥ (P *ᵥ (A_clᵀ *ᵥ x₁)) = (A_clᵀ *ᵥ x₁) ⬝ᵥ (P *ᵥ x₂) := by
      rw [← dotProduct_transpose_mulVec, hPT, dotProduct_comm]
    have hc4 : x₁ ⬝ᵥ ((A_cl * P * A_clᵀ) *ᵥ x₁) = (A_clᵀ *ᵥ x₁) ⬝ᵥ (P *ᵥ (A_clᵀ *ᵥ x₁)) := by
      rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, ← dotProduct_transpose_mulVec,
        dotProduct_comm]
    linarith [hc1, hc2, hc3, hc4]
  rw [hid]
  by_cases hx₁ : x₁ = 0
  · have hx₂ : x₂ ≠ 0 := by
      intro h2
      apply hx
      ext i
      cases i with
      | inl a => exact congrFun hx₁ a
      | inr b => exact congrFun h2 b
    have ht1 : x₁ ⬝ᵥ ((1 - ρ) • P - A_cl * P * A_clᵀ) *ᵥ x₁ = 0 := by simp [hx₁]
    have ht2 : 0 < (x₂ + A_clᵀ *ᵥ x₁) ⬝ᵥ P *ᵥ (x₂ + A_clᵀ *ᵥ x₁) := by
      simpa [hx₁] using hP.dotProduct_mulVec_pos hx₂
    linarith
  · have ht1 : 0 < x₁ ⬝ᵥ ((1 - ρ) • P - A_cl * P * A_clᵀ) *ᵥ x₁ := by
      simpa using hSchur.dotProduct_mulVec_pos hx₁
    have ht2 : 0 ≤ (x₂ + A_clᵀ *ᵥ x₁) ⬝ᵥ P *ᵥ (x₂ + A_clᵀ *ᵥ x₁) := by
      simpa using hP.posSemidef.dotProduct_mulVec_nonneg (x₂ + A_clᵀ *ᵥ x₁)
    linarith

end MatrixHelpers

end Papers.arxiv_2604_07069
