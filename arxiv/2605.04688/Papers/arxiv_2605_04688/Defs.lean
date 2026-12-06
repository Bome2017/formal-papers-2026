module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziqian Li, Enrique Zuazua, "Hamiltonian
   Interface Dynamics for Reduced-Order Optimization of Incompressible Mixing",
   arXiv:2605.04688, https://arxiv.org/abs/2605.04688. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.IncompressibleFluid
public import PaperLib.Geometry.MeasureTheory.Quasiminimizer.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Core Geometric and Analytic Definitions for Hamiltonian Interface Dynamics

Canonical planar symplectic structure, Hamiltonian velocity field, regularized Euclidean norm,
smooth stream-function bases on bounded $C^2$ domains (`TauCeti.IsC2BoundedDomain`), and
$W^{2,\infty}$ initial interfaces.

## Main declarations

* `Papers.arxiv_2605_04688.symplecticJ`: the canonical $2 \times 2$ symplectic operator
  $J(v_0, v_1) = (-v_1, v_0)$ on `EuclideanSpace ℝ (Fin 2)` and its isometry/skew-adjoint API.
* `Papers.arxiv_2605_04688.streamVelocity`: the Hamiltonian velocity field
  $\mathbf{v} = \nabla^\perp \psi = J \nabla \psi$ and its incompressibility
  (`pointwiseDiv_streamVelocity_eq_zero`, `isClassicalDivergenceFreeOn_streamVelocity` on
  `TauCeti.PDE.pointwiseDiv` and `TauCeti.PDE.IsClassicalDivergenceFreeOn`).
* `Papers.arxiv_2605_04688.regNorm`, `Papers.arxiv_2605_04688.regNormGrad`: the
  $\varepsilon$-regularized Euclidean norm $\ell_\varepsilon(z) = \sqrt{|z|^2 + \varepsilon^2}$,
  its gradient, global $1$-Lipschitz bound, and quadratic Taylor remainder bound.
* `Papers.arxiv_2605_04688.IsStreamBasis`, `Papers.arxiv_2605_04688.IsW2InfCurve`,
  `Papers.arxiv_2605_04688.norm_curveDeriv_sub_le`: standing assumptions on the
  finite-dimensional stream-function basis and $W^{2,\infty}$ initial curve.

## Source correspondence

* `arXiv:2605.04688`, `main.tex`:
  - Section 2: `symplecticJ`, `streamVelocity`,
    `pointwiseDiv_streamVelocity_eq_zero`, `isClassicalDivergenceFreeOn_streamVelocity`.
  - Section 3.1: `regNorm`, `regNormGrad`,
    `IsStreamBasis`, `IsW2InfCurve`.

## Formalization Notes

None in the definitions formalized in this module.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Matrix NNReal InnerProductSpace Topology

namespace Papers.arxiv_2605_04688

/-! ### Canonical symplectic operator and Hamiltonian velocity field -/

section SymplecticAndVelocity

/-- The canonical $2 \times 2$ symplectic matrix
$J = \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}$. -/
@[nolint defsWithUnderscore]
def symplecticJMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then -1 else if i = 1 ∧ j = 0 then 1 else 0

/-- Definitional unfolding of `symplecticJMatrix`. -/
lemma symplecticJMatrix_def :
    symplecticJMatrix =
      Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then -1 else if i = 1 ∧ j = 0 then 1 else 0 := by
  rw [symplecticJMatrix]

/-- The canonical $2 \times 2$ symplectic linear map $J(v_0, v_1) = (-v_1, v_0)$ on
`EuclideanSpace ℝ (Fin 2)`. -/
@[nolint defsWithUnderscore]
noncomputable def symplecticJ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) symplecticJMatrix

/-- Definitional unfolding of `symplecticJ`. -/
lemma symplecticJ_def :
    symplecticJ = Matrix.toEuclideanCLM (𝕜 := ℝ) symplecticJMatrix := by
  rw [symplecticJ]

@[simp]
lemma symplecticJ_apply_zero (v : EuclideanSpace ℝ (Fin 2)) : symplecticJ v 0 = -v 1 := by
  rw [symplecticJ_def, Matrix.ofLp_toEuclideanCLM, symplecticJMatrix_def]
  simp [Matrix.mulVec, dotProduct]

@[simp]
lemma symplecticJ_apply_one (v : EuclideanSpace ℝ (Fin 2)) : symplecticJ v 1 = v 0 := by
  rw [symplecticJ_def, Matrix.ofLp_toEuclideanCLM, symplecticJMatrix_def]
  simp [Matrix.mulVec, dotProduct]

/-- The symplectic operator satisfies $J^2 = -I$. -/
@[simp]
theorem symplecticJ_symplecticJ (v : EuclideanSpace ℝ (Fin 2)) :
    symplecticJ (symplecticJ v) = -v := by
  ext i
  fin_cases i <;> simp

/-- Composition form $J \circ J = -I$. -/
@[simp]
theorem symplecticJ_comp_symplecticJ :
    symplecticJ.comp symplecticJ = -ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
  ext v i
  fin_cases i <;> simp

/-- The symplectic operator preserves the Euclidean inner product. -/
@[simp]
theorem inner_symplecticJ_symplecticJ (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪symplecticJ u, symplecticJ v⟫_ℝ = ⟪u, v⟫_ℝ := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  ring

/-- The symplectic operator is an isometry: `‖J v‖ = ‖v‖`. -/
@[simp]
theorem norm_symplecticJ (v : EuclideanSpace ℝ (Fin 2)) : ‖symplecticJ v‖ = ‖v‖ := by
  have h : ‖symplecticJ v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_symplecticJ_symplecticJ]
  nlinarith [norm_nonneg (symplecticJ v), norm_nonneg v]

/-- Operator norm of `symplecticJ`. -/
@[simp]
theorem opNorm_symplecticJ : ‖symplecticJ‖ = 1 := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    simp
  · have h := symplecticJ.le_opNorm (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
    have hnorm : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1 := by
      simp [PiLp.norm_single]
    rw [norm_symplecticJ, hnorm, mul_one] at h
    exact h

/-- Skew-symmetry of `symplecticJ`: `⟪J u, v⟫ = -⟪u, J v⟫`. -/
theorem inner_symplecticJ_left (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪symplecticJ u, v⟫_ℝ = -⟪u, symplecticJ v⟫_ℝ := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]

/-- Skew-symmetry on the right: `⟪u, J v⟫ = -⟪J u, v⟫`. -/
theorem inner_symplecticJ_right (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, symplecticJ v⟫_ℝ = -⟪symplecticJ u, v⟫_ℝ := by
  rw [inner_symplecticJ_left, neg_neg]

/-- Orthogonality of `J v` and `v`: `⟪J v, v⟫ = 0`. -/
@[simp]
theorem inner_symplecticJ_self (v : EuclideanSpace ℝ (Fin 2)) : ⟪symplecticJ v, v⟫_ℝ = 0 := by
  have h1 := inner_symplecticJ_left v v
  have h2 : ⟪v, symplecticJ v⟫_ℝ = ⟪symplecticJ v, v⟫_ℝ := real_inner_comm _ _
  linarith

/-- Orthogonality on the right: `⟪v, J v⟫ = 0`. -/
@[simp]
theorem inner_self_symplecticJ (v : EuclideanSpace ℝ (Fin 2)) : ⟪v, symplecticJ v⟫_ℝ = 0 := by
  rw [real_inner_comm, inner_symplecticJ_self]

/-- The Hilbert-space adjoint of `symplecticJ` is `-symplecticJ`. -/
@[simp]
theorem adjoint_symplecticJ : ContinuousLinearMap.adjoint symplecticJ = -symplecticJ := by
  apply ContinuousLinearMap.ext
  intro u
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, neg_apply, inner_neg_left,
    inner_symplecticJ_right]

/-- The Hamiltonian velocity field $\mathbf{v}(x) = \nabla^\perp \psi(x) = J \nabla \psi(x)$
associated with a planar stream function $\psi : \mathbb{R}^2 \to \mathbb{R}$. -/
@[nolint defsWithUnderscore]
noncomputable def streamVelocity (ψ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  symplecticJ (gradient ψ x)

/-- Definitional unfolding of `streamVelocity`. -/
lemma streamVelocity_def (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    streamVelocity ψ x = symplecticJ (gradient ψ x) := by
  rw [streamVelocity]

@[simp]
lemma streamVelocity_apply (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    streamVelocity ψ x = symplecticJ (gradient ψ x) :=
  streamVelocity_def ψ x

/-- Coordinate representation of `streamVelocity`:
$\mathbf{v}(x) = (-\partial_{x_2}\psi(x), \partial_{x_1}\psi(x))$. -/
theorem streamVelocity_coords {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hψ : DifferentiableAt ℝ ψ x) :
    streamVelocity ψ x 0 = -fderiv ℝ ψ x (EuclideanSpace.single 1 1) ∧
    streamVelocity ψ x 1 = fderiv ℝ ψ x (EuclideanSpace.single 0 1) := by
  have hgrad : ∀ i : Fin 2, gradient ψ x i = fderiv ℝ ψ x (EuclideanSpace.single i 1) := by
    intro i
    have h1 := hψ.hasGradientAt.hasFDerivAt.fderiv
    have h2 : fderiv ℝ ψ x (EuclideanSpace.single i 1) =
        ⟪gradient ψ x, EuclideanSpace.single i 1⟫_ℝ := by
      rw [h1]; rfl
    rw [h2, EuclideanSpace.inner_single_right]
    simp
  exact ⟨by rw [streamVelocity_apply, symplecticJ_apply_zero, hgrad 1],
    by rw [streamVelocity_apply, symplecticJ_apply_one, hgrad 0]⟩

private lemma pointwiseDiv_euclideanFinTwo_eq
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {x : EuclideanSpace ℝ (Fin 2)}
    (hF : DifferentiableAt ℝ F x) :
    TauCeti.PDE.pointwiseDiv F x =
      ∑ i : Fin 2, fderiv ℝ (fun y ↦ F y i) x (EuclideanSpace.single i 1) := by
  rw [TauCeti.PDE.pointwiseDiv_apply,
    LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin 2) ℝ)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcomp : HasFDerivAt (fun y ↦ F y i) ((EuclideanSpace.proj i).comp (fderiv ℝ F x)) x := by
    simpa [Function.comp_def] using (EuclideanSpace.proj i).hasFDerivAt.comp x hF.hasFDerivAt
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_coe,
    EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left, starRingEnd_apply, star_one,
    one_mul]
  rfl

/-- Incompressibility: every $C^2$ stream function generates a divergence-free velocity field
$\nabla \cdot (\nabla^\perp \psi) = 0$. -/
theorem pointwiseDiv_streamVelocity_eq_zero {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hψ : ContDiffAt ℝ 2 ψ x) :
    TauCeti.PDE.pointwiseDiv (streamVelocity ψ) x = 0 := by
  have hfd_c1 : ContDiffAt ℝ 1 (fderiv ℝ ψ) x :=
    hψ.fderiv_right (by norm_num)
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ ψ) x :=
    hfd_c1.differentiableAt (by norm_num)
  have hgrad_hasFDeriv : HasFDerivAt (gradient ψ)
      (((InnerProductSpace.toDual ℝ _).symm.toContinuousLinearMap).comp (fderiv ℝ (fderiv ℝ ψ) x))
      x :=
    (InnerProductSpace.toDual ℝ _).symm.toContinuousLinearMap.hasFDerivAt.comp x
      hfd_diff.hasFDerivAt
  have hgrad_diff : DifferentiableAt ℝ (gradient ψ) x := hgrad_hasFDeriv.differentiableAt
  have hvel_diff : DifferentiableAt ℝ (streamVelocity ψ) x := by
    have heq : streamVelocity ψ = fun y ↦ symplecticJ (gradient ψ y) :=
      funext fun y ↦ streamVelocity_def ψ y
    rw [heq]
    exact symplecticJ.differentiableAt.comp x hgrad_diff
  have hcomp : ∀ i : Fin 2,
      fderiv ℝ (fun y ↦ streamVelocity ψ y i) x =
        (EuclideanSpace.proj i).comp (symplecticJ.comp (fderiv ℝ (gradient ψ) x)) := by
    intro i
    have h1 : HasFDerivAt (fun y ↦ streamVelocity ψ y i)
        ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (symplecticJ.comp (fderiv ℝ (gradient ψ) x))) x :=
      ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x
        (symplecticJ.hasFDerivAt.comp x hgrad_diff.hasFDerivAt))
    exact h1.fderiv
  have hsymm : ∀ u v : EuclideanSpace ℝ (Fin 2),
      fderiv ℝ (fderiv ℝ ψ) x u v = fderiv ℝ (fderiv ℝ ψ) x v u :=
    fun u v ↦ hψ.isSymmSndFDerivAt (by simp) u v
  have hfg : ∀ u v : EuclideanSpace ℝ (Fin 2),
      ⟪fderiv ℝ (gradient ψ) x u, v⟫_ℝ = fderiv ℝ (fderiv ℝ ψ) x u v := by
    intro u v
    rw [hgrad_hasFDeriv.fderiv]
    simp [ContinuousLinearMap.comp_apply]
  rw [pointwiseDiv_euclideanFinTwo_eq hvel_diff, Fin.sum_univ_two, hcomp 0, hcomp 1]
  change symplecticJ (fderiv ℝ (gradient ψ) x (EuclideanSpace.single 0 1)) 0 +
      symplecticJ (fderiv ℝ (gradient ψ) x (EuclideanSpace.single 1 1)) 1 = 0
  rw [symplecticJ_apply_zero, symplecticJ_apply_one]
  have h01 : fderiv ℝ (gradient ψ) x (EuclideanSpace.single 0 1) 1 =
      fderiv ℝ (fderiv ℝ ψ) x (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) := by
    rw [← hfg, EuclideanSpace.inner_single_right]; simp
  have h10 : fderiv ℝ (gradient ψ) x (EuclideanSpace.single 1 1) 0 =
      fderiv ℝ (fderiv ℝ ψ) x (EuclideanSpace.single 1 1) (EuclideanSpace.single 0 1) := by
    rw [← hfg, EuclideanSpace.inner_single_right]; simp
  rw [h01, h10, hsymm]
  ring

/-- Classical divergence-freeness of `streamVelocity ψ` on any open set $U \subseteq \mathbb{R}^2$
where $\psi$ is $C^2$. -/
theorem isClassicalDivergenceFreeOn_streamVelocity {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U) (hψ : ContDiffOn ℝ 2 ψ U) :
    TauCeti.PDE.IsClassicalDivergenceFreeOn U (streamVelocity ψ) := by
  refine ⟨fun x hx ↦ ?_,
    fun x hx ↦ pointwiseDiv_streamVelocity_eq_zero (hψ.contDiffAt (hU.mem_nhds hx))⟩
  have hψx : ContDiffAt ℝ 2 ψ x := hψ.contDiffAt (hU.mem_nhds hx)
  have hgrad_diff : DifferentiableAt ℝ (gradient ψ) x :=
    ((InnerProductSpace.toDual ℝ _).symm.toContinuousLinearMap.differentiableAt).comp x
      ((hψx.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
  have heq : streamVelocity ψ = fun y ↦ symplecticJ (gradient ψ y) :=
    funext fun y ↦ streamVelocity_def ψ y
  rw [heq]
  exact (symplecticJ.differentiableAt.comp x hgrad_diff).differentiableWithinAt

end SymplecticAndVelocity

/-! ### Regularized Euclidean norm $\ell_\varepsilon$ -/

section RegularizedNorm

/-- The $\varepsilon$-regularized Euclidean norm
$\ell_\varepsilon(z) = \sqrt{|z|^2 + \varepsilon^2}$ on $\mathbb{R}^2$. -/
@[nolint defsWithUnderscore]
noncomputable def regNorm (ε : ℝ) (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.sqrt (‖z‖ ^ 2 + ε ^ 2)

/-- Definitional unfolding of `regNorm`. -/
lemma regNorm_def (ε : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    regNorm ε z = Real.sqrt (‖z‖ ^ 2 + ε ^ 2) := by
  rw [regNorm]

/-- The gradient $\nabla \ell_\varepsilon(z) = z / \sqrt{|z|^2 + \varepsilon^2}$. -/
@[nolint defsWithUnderscore]
noncomputable def regNormGrad (ε : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  (regNorm ε z)⁻¹ • z

/-- Definitional unfolding of `regNormGrad`. -/
lemma regNormGrad_def (ε : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    regNormGrad ε z = (regNorm ε z)⁻¹ • z := by
  rw [regNormGrad]

/-- Positivity of $\ell_\varepsilon(z)$ when $\varepsilon > 0$. -/
theorem regNorm_pos {ε : ℝ} (hε : 0 < ε) (z : EuclideanSpace ℝ (Fin 2)) : 0 < regNorm ε z := by
  rw [regNorm_def]
  exact Real.sqrt_pos.mpr (by positivity)

/-- Nonnegativity of $\ell_\varepsilon(z)$. -/
lemma regNorm_nonneg (ε : ℝ) (z : EuclideanSpace ℝ (Fin 2)) : 0 ≤ regNorm ε z := by
  rw [regNorm_def]
  exact Real.sqrt_nonneg _

/-- Lower bound $|z| \le \ell_\varepsilon(z)$. -/
theorem norm_le_regNorm (ε : ℝ) (z : EuclideanSpace ℝ (Fin 2)) : ‖z‖ ≤ regNorm ε z := by
  rw [regNorm_def]
  calc ‖z‖ = Real.sqrt (‖z‖ ^ 2) := (Real.sqrt_sq (norm_nonneg z)).symm
    _ ≤ Real.sqrt (‖z‖ ^ 2 + ε ^ 2) := Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg ε))

/-- Lower bound $\varepsilon \le \ell_\varepsilon(z)$ for $\varepsilon \ge 0$. -/
theorem le_regNorm {ε : ℝ} (hε : 0 ≤ ε) (z : EuclideanSpace ℝ (Fin 2)) : ε ≤ regNorm ε z := by
  rw [regNorm_def]
  calc ε = Real.sqrt (ε ^ 2) := (Real.sqrt_sq hε).symm
    _ ≤ Real.sqrt (‖z‖ ^ 2 + ε ^ 2) := Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg ‖z‖))

/-- Upper bound $\ell_\varepsilon(z) \le |z| + \varepsilon$ for $\varepsilon \ge 0$. -/
theorem regNorm_le_norm_add {ε : ℝ} (hε : 0 ≤ ε) (z : EuclideanSpace ℝ (Fin 2)) :
    regNorm ε z ≤ ‖z‖ + ε := by
  rw [regNorm_def, Real.sqrt_le_left (by positivity)]
  nlinarith [norm_nonneg z]

/-- Norm of the gradient satisfies $|\nabla \ell_\varepsilon(z)| \le 1$. -/
theorem norm_regNormGrad_le_one {ε : ℝ} (hε : 0 < ε) (z : EuclideanSpace ℝ (Fin 2)) :
    ‖regNormGrad ε z‖ ≤ 1 := by
  rw [regNormGrad_def, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (regNorm_pos hε z)),
    inv_mul_le_iff₀ (regNorm_pos hε z), mul_one]
  exact norm_le_regNorm ε z

/-- Smoothness of $\ell_\varepsilon$ on $\mathbb{R}^2$ for $\varepsilon > 0$. -/
theorem contDiff_regNorm {ε : ℝ} (hε : 0 < ε) : ContDiff ℝ ∞ (regNorm ε) := by
  have h1 : ContDiff ℝ ∞ (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖ ^ 2 + ε ^ 2) :=
    (contDiff_norm_sq ℝ).add contDiff_const
  exact h1.sqrt fun z ↦ ne_of_gt (by positivity)

/-- Fréchet derivative of $\ell_\varepsilon$ at $z$:
$D\ell_\varepsilon(z)[h] = \langle \nabla \ell_\varepsilon(z), h \rangle$. -/
theorem hasFDerivAt_regNorm {ε : ℝ} (hε : 0 < ε) (z : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (regNorm ε) (innerSL ℝ (regNormGrad ε z)) z := by
  have hpos : 0 < ‖z‖ ^ 2 + ε ^ 2 := by positivity
  have hsq : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ ‖w‖ ^ 2 + ε ^ 2)
      ((2 : ℝ) • innerSL ℝ z) z := by
    have h0 := (hasStrictFDerivAt_norm_sq z).hasFDerivAt.add_const (ε ^ 2)
    simpa [two_smul] using h0
  have hsqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt (‖z‖ ^ 2 + ε ^ 2))) (‖z‖ ^ 2 + ε ^ 2) :=
    Real.hasDerivAt_sqrt hpos.ne'
  have hcomp := hsqrt.comp_hasFDerivAt z hsq
  refine hcomp.congr_fderiv ?_
  ext h
  simp only [smul_apply, innerSL_apply_apply, regNormGrad_def, regNorm_def,
    inner_smul_left, RCLike.conj_to_real, smul_eq_mul]
  field_simp [Real.sqrt_pos.mpr hpos]

/-- Gradient of $\ell_\varepsilon$ at $z$. -/
theorem hasGradientAt_regNorm {ε : ℝ} (hε : 0 < ε) (z : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (regNorm ε) (regNormGrad ε z) z :=
  hasFDerivAt_regNorm hε z

/-- Global $1$-Lipschitz property of $\ell_\varepsilon$ for $\varepsilon > 0$. -/
theorem lipschitzWith_one_regNorm {ε : ℝ} (hε : 0 < ε) : LipschitzWith 1 (regNorm ε) := by
  refine lipschitzWith_of_nnNorm_fderiv_le (fun z ↦ (hasFDerivAt_regNorm hε z).differentiableAt)
    fun z ↦ ?_
  rw [(hasFDerivAt_regNorm hε z).fderiv, ← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one,
    innerSL_apply_norm]
  exact norm_regNormGrad_le_one hε z

/-- Pointwise $1$-Lipschitz inequality
$|\ell_\varepsilon(z_1) - \ell_\varepsilon(z_2)| \le |z_1 - z_2|$. -/
theorem abs_regNorm_sub_le {ε : ℝ} (hε : 0 < ε) (z₁ z₂ : EuclideanSpace ℝ (Fin 2)) :
    |regNorm ε z₁ - regNorm ε z₂| ≤ ‖z₁ - z₂‖ := by
  simpa [Real.dist_eq, dist_eq_norm] using (lipschitzWith_one_regNorm hε).dist_le_mul z₁ z₂

/-- Global Lipschitz bound on $\nabla \ell_\varepsilon$:
$\|\nabla \ell_\varepsilon(z_1) - \nabla \ell_\varepsilon(z_2)\| \le \frac{2}{\varepsilon}
\|z_1 - z_2\|$. -/
theorem norm_regNormGrad_sub_le {ε : ℝ} (hε : 0 < ε) (z₁ z₂ : EuclideanSpace ℝ (Fin 2)) :
    ‖regNormGrad ε z₁ - regNormGrad ε z₂‖ ≤ (2 / ε) * ‖z₁ - z₂‖ := by
  have h1 : 0 < regNorm ε z₁ := regNorm_pos hε z₁
  have h2 : 0 < regNorm ε z₂ := regNorm_pos hε z₂
  have hsplit : regNormGrad ε z₁ - regNormGrad ε z₂ =
      (regNorm ε z₁)⁻¹ • (z₁ - z₂) + ((regNorm ε z₁)⁻¹ - (regNorm ε z₂)⁻¹) • z₂ := by
    simp only [regNormGrad_def, smul_sub, sub_smul]
    abel
  rw [hsplit]
  have hterm1 : ‖(regNorm ε z₁)⁻¹ • (z₁ - z₂)‖ ≤ ε⁻¹ * ‖z₁ - z₂‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h1)]
    exact mul_le_mul_of_nonneg_right
      (inv_anti₀ hε (le_regNorm hε.le z₁)) (norm_nonneg _)
  have hterm2 : ‖((regNorm ε z₁)⁻¹ - (regNorm ε z₂)⁻¹) • z₂‖ ≤ ε⁻¹ * ‖z₁ - z₂‖ := by
    rw [norm_smul, Real.norm_eq_abs, inv_sub_inv h1.ne' h2.ne', abs_div,
      abs_of_pos (mul_pos h1 h2)]
    have hnum : |regNorm ε z₂ - regNorm ε z₁| ≤ ‖z₁ - z₂‖ := by
      rw [abs_sub_comm]; exact abs_regNorm_sub_le hε z₁ z₂
    have hz₂ : ‖z₂‖ / regNorm ε z₂ ≤ 1 :=
      (div_le_one h2).mpr (norm_le_regNorm ε z₂)
    calc |regNorm ε z₂ - regNorm ε z₁| / (regNorm ε z₁ * regNorm ε z₂) * ‖z₂‖
      _ = (|regNorm ε z₂ - regNorm ε z₁| / regNorm ε z₁) * (‖z₂‖ / regNorm ε z₂) := by ring
      _ ≤ (‖z₁ - z₂‖ / ε) * 1 := by
        refine mul_le_mul ?_ hz₂ (by positivity) (by positivity)
        exact div_le_div₀ (norm_nonneg _) hnum hε (le_regNorm hε.le z₁)
      _ = ε⁻¹ * ‖z₁ - z₂‖ := by ring
  calc ‖(regNorm ε z₁)⁻¹ • (z₁ - z₂) + ((regNorm ε z₁)⁻¹ - (regNorm ε z₂)⁻¹) • z₂‖
    _ ≤ ‖(regNorm ε z₁)⁻¹ • (z₁ - z₂)‖ + ‖((regNorm ε z₁)⁻¹ - (regNorm ε z₂)⁻¹) • z₂‖ :=
      norm_add_le _ _
    _ ≤ ε⁻¹ * ‖z₁ - z₂‖ + ε⁻¹ * ‖z₁ - z₂‖ := add_le_add hterm1 hterm2
    _ = (2 / ε) * ‖z₁ - z₂‖ := by ring

/-- Exact quadratic Taylor remainder bound for $\ell_\varepsilon$:
$|\ell_\varepsilon(z + h) - \ell_\varepsilon(z) - \langle \nabla \ell_\varepsilon(z), h \rangle|
\le \frac{1}{\varepsilon} \|h\|^2$. -/
theorem abs_regNorm_taylor_remainder_le {ε : ℝ} (hε : 0 < ε)
    (z h : EuclideanSpace ℝ (Fin 2)) :
    |regNorm ε (z + h) - regNorm ε z - ⟪regNormGrad ε z, h⟫_ℝ| ≤ (1 / ε) * ‖h‖ ^ 2 := by
  let g : ℝ → ℝ := fun s ↦ regNorm ε (z + s • h) - s * ⟪regNormGrad ε z, h⟫_ℝ
  have hg_deriv : ∀ s : ℝ,
      HasDerivAt g (⟪regNormGrad ε (z + s • h) - regNormGrad ε z, h⟫_ℝ) s := by
    intro s
    have hline : HasDerivAt (fun t : ℝ ↦ z + t • h) h s := by
      simpa using ((hasDerivAt_id s).smul_const h).const_add z
    have h1 : HasDerivAt (fun t : ℝ ↦ regNorm ε (z + t • h))
        (⟪regNormGrad ε (z + s • h), h⟫_ℝ) s := by
      have hc := HasFDerivAt.comp_hasDerivAt s (hasFDerivAt_regNorm hε (z + s • h)) hline
      simpa [Function.comp_def, innerSL_apply_apply] using hc
    have h2 : HasDerivAt (fun t : ℝ ↦ t * ⟪regNormGrad ε z, h⟫_ℝ)
        (⟪regNormGrad ε z, h⟫_ℝ) s := by
      simpa using (hasDerivAt_id s).mul_const ⟪regNormGrad ε z, h⟫_ℝ
    exact (h1.sub h2).congr_deriv (inner_sub_left ..).symm
  have hg_cont : ContinuousOn (fun s : ℝ ↦ ⟪regNormGrad ε (z + s • h) - regNormGrad ε z, h⟫_ℝ)
      (uIcc 0 1) := by
    have hreg_cont : Continuous (regNormGrad ε) := by
      have hne : ∀ w : EuclideanSpace ℝ (Fin 2), regNorm ε w ≠ 0 := fun w ↦ (regNorm_pos hε w).ne'
      exact ((contDiff_regNorm hε).continuous.inv₀ hne).smul continuous_id
    exact (((hreg_cont.comp (continuous_const.add (continuous_id.smul continuous_const))).sub
      continuous_const).inner continuous_const).continuousOn
  have hftc : ∫ s in (0 : ℝ)..1, ⟪regNormGrad ε (z + s • h) - regNormGrad ε z, h⟫_ℝ =
      g 1 - g 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hg_deriv s)
      hg_cont.intervalIntegrable
  have hgsub : g 1 - g 0 = regNorm ε (z + h) - regNorm ε z - ⟪regNormGrad ε z, h⟫_ℝ := by
    simp only [g, one_smul, one_mul, zero_smul, add_zero, zero_mul, sub_zero]
    ring
  rw [← hgsub, ← hftc, ← Real.norm_eq_abs]
  have hbound : ∀ s ∈ Ioc (0 : ℝ) 1,
      ‖⟪regNormGrad ε (z + s • h) - regNormGrad ε z, h⟫_ℝ‖ ≤ (2 / ε) * ‖h‖ ^ 2 * s := by
    intro s hs
    have hcs := abs_real_inner_le_norm (regNormGrad ε (z + s • h) - regNormGrad ε z) h
    have hlip := norm_regNormGrad_sub_le hε (z + s • h) z
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hs.1] at hlip
    rw [Real.norm_eq_abs]
    calc |⟪regNormGrad ε (z + s • h) - regNormGrad ε z, h⟫_ℝ|
      _ ≤ ‖regNormGrad ε (z + s • h) - regNormGrad ε z‖ * ‖h‖ := hcs
      _ ≤ ((2 / ε) * (s * ‖h‖)) * ‖h‖ :=
        mul_le_mul_of_nonneg_right hlip (norm_nonneg h)
      _ = (2 / ε) * ‖h‖ ^ 2 * s := by ring
  have hint_rhs : IntervalIntegrable (fun s : ℝ ↦ (2 / ε) * ‖h‖ ^ 2 * s) volume 0 1 :=
    (continuous_const.mul continuous_id).intervalIntegrable 0 1
  have hle := intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (Eventually.of_forall hbound) hint_rhs
  refine hle.trans_eq ?_
  rw [intervalIntegral.integral_const_mul, integral_id]
  ring

end RegularizedNorm

/-! ### Stream-function bases and $W^{2,\infty}$ initial curves -/

section DomainAndBasis

/-- Standing hypothesis on the finite-dimensional stream-function basis $\{h_k\}_{k=1}^N$:
each $h_k$ is $C^\infty$ on an open neighborhood $W \supseteq \overline{\Omega}$, vanishes on
$\partial\Omega$, and the family $\{h_k\}$ is linearly independent on $\Omega$. -/
@[nolint defsWithUnderscore]
def IsStreamBasis (Ω W : Set (EuclideanSpace ℝ (Fin 2))) {N : ℕ}
    (h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  IsOpen W ∧ closure Ω ⊆ W ∧
    (∀ k : Fin N, ContDiffOn ℝ ∞ (h k) W) ∧
    (∀ k : Fin N, ∀ x ∈ frontier Ω, h k x = 0) ∧
    (∀ c : Fin N → ℝ, (∀ x ∈ Ω, ∑ k : Fin N, c k * h k x = 0) → c = 0)

/-- Definitional unfolding of `IsStreamBasis`. -/
lemma isStreamBasis_def (Ω W : Set (EuclideanSpace ℝ (Fin 2))) {N : ℕ}
    (h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ) :
    IsStreamBasis Ω W h =
      (IsOpen W ∧ closure Ω ⊆ W ∧
        (∀ k : Fin N, ContDiffOn ℝ ∞ (h k) W) ∧
        (∀ k : Fin N, ∀ x ∈ frontier Ω, h k x = 0) ∧
        (∀ c : Fin N → ℝ, (∀ x ∈ Ω, ∑ k : Fin N, c k * h k x = 0) → c = 0)) := by
  rw [IsStreamBasis]

/-- Regularity hypothesis $\gamma_0 \in W^{2,\infty}([0, 1]; \overline{\Omega})$ on the initial
material interface: $\gamma_0([0, 1]) \subseteq \overline{\Omega}$, $\gamma_0$ is $C^1$ on $[0, 1]$
with derivative $\gamma_1$, and $\gamma_1$ is the integral of an essentially bounded second
derivative $\gamma_2 \in L^\infty([0, 1]; \mathbb{R}^2)$. -/
@[nolint defsWithUnderscore]
def IsW2InfCurve (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)) : Prop :=
  (∀ s ∈ Icc (0 : ℝ) 1, γ₀ s ∈ closure Ω) ∧
    ∃ (γ₁ γ₂ : ℝ → EuclideanSpace ℝ (Fin 2)) (M₂ : ℝ),
      0 ≤ M₂ ∧
      (∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt γ₀ (γ₁ s) (Icc 0 1) s) ∧
      AEStronglyMeasurable γ₂ (volume.restrict (Icc 0 1)) ∧
      (∀ᵐ s ∂volume.restrict (Icc 0 1), ‖γ₂ s‖ ≤ M₂) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, γ₁ s = γ₁ 0 + ∫ σ in (0 : ℝ)..s, γ₂ σ)

/-- Definitional unfolding of `IsW2InfCurve`. -/
lemma isW2InfCurve_def (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)) :
    IsW2InfCurve Ω γ₀ =
      ((∀ s ∈ Icc (0 : ℝ) 1, γ₀ s ∈ closure Ω) ∧
        ∃ (γ₁ γ₂ : ℝ → EuclideanSpace ℝ (Fin 2)) (M₂ : ℝ),
          0 ≤ M₂ ∧
          (∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt γ₀ (γ₁ s) (Icc 0 1) s) ∧
          AEStronglyMeasurable γ₂ (volume.restrict (Icc 0 1)) ∧
          (∀ᵐ s ∂volume.restrict (Icc 0 1), ‖γ₂ s‖ ≤ M₂) ∧
          (∀ s ∈ Icc (0 : ℝ) 1, γ₁ s = γ₁ 0 + ∫ σ in (0 : ℝ)..s, γ₂ σ)) := by
  rw [IsW2InfCurve]

/-- First derivative of a $W^{2,\infty}([0, 1]; \overline{\Omega})$ curve on $[0, 1]$. -/
@[nolint defsWithUnderscore]
noncomputable def curveDeriv (γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  derivWithin γ₀ (Icc 0 1) s

/-- Definitional unfolding of `curveDeriv`. -/
lemma curveDeriv_def (γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    curveDeriv γ₀ s = derivWithin γ₀ (Icc 0 1) s := by
  rw [curveDeriv]

/-- Uniform $L^\infty([0, 1])$ norm of $\gamma_0'$. -/
@[nolint defsWithUnderscore]
noncomputable def curveDerivNorm (γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  sSup ((fun s ↦ ‖curveDeriv γ₀ s‖) '' Icc (0 : ℝ) 1)

/-- Definitional unfolding of `curveDerivNorm`. -/
lemma curveDerivNorm_def (γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)) :
    curveDerivNorm γ₀ = sSup ((fun s ↦ ‖curveDeriv γ₀ s‖) '' Icc (0 : ℝ) 1) := by
  rw [curveDerivNorm]

/-- Essential supremum norm $\|\gamma_0''\|_{L^\infty([0, 1])}$ of the second derivative. -/
@[nolint defsWithUnderscore]
noncomputable def curveSecondDerivNorm (γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (eLpNorm (deriv (curveDeriv γ₀)) ⊤ (volume.restrict (Icc (0 : ℝ) 1))).toReal

/-- Definitional unfolding of `curveSecondDerivNorm`. -/
lemma curveSecondDerivNorm_def (γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)) :
    curveSecondDerivNorm γ₀ =
      (eLpNorm (deriv (curveDeriv γ₀)) ⊤ (volume.restrict (Icc (0 : ℝ) 1))).toReal := by
  rw [curveSecondDerivNorm]

/-- On `[0, 1]`, the first derivative of a `W^{2,∞}` curve is continuous and Lipschitz with constant
bounded by `M₂`. -/
theorem IsW2InfCurve.exists_deriv_lipschitz {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)} (hγ : IsW2InfCurve Ω γ₀) :
    ContinuousOn (curveDeriv γ₀) (Icc 0 1) ∧
    (∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt γ₀ (curveDeriv γ₀ s) (Icc 0 1) s) ∧
    0 ≤ curveDerivNorm γ₀ ∧
    (∀ s ∈ Icc (0 : ℝ) 1, ‖curveDeriv γ₀ s‖ ≤ curveDerivNorm γ₀) ∧
    ∃ (γ₂ : ℝ → EuclideanSpace ℝ (Fin 2)) (M₂ : ℝ),
      0 ≤ M₂ ∧
      AEStronglyMeasurable γ₂ (volume.restrict (Icc 0 1)) ∧
      (∀ᵐ s ∂volume.restrict (Icc 0 1), ‖γ₂ s‖ ≤ M₂) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, curveDeriv γ₀ s = curveDeriv γ₀ 0 + ∫ σ in (0 : ℝ)..s, γ₂ σ) ∧
      (∀ s₁ ∈ Icc (0 : ℝ) 1, ∀ s₂ ∈ Icc (0 : ℝ) 1,
        ‖curveDeriv γ₀ s₁ - curveDeriv γ₀ s₂‖ ≤ M₂ * |s₁ - s₂|) := by
  obtain ⟨_, γ₁, γ₂, M₂, hM₂, hderiv, hmeas, hbdd, hint⟩ := hγ
  have huniq : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have heq : ∀ s ∈ Icc (0 : ℝ) 1, curveDeriv γ₀ s = γ₁ s := fun s hs ↦
    (hderiv s hs).derivWithin (huniq s hs)
  have hγ₂_int : IntegrableOn γ₂ (Icc 0 1) :=
    (integrableOn_const (hs := measure_Icc_lt_top.ne) (C := M₂)).mono' hmeas
      (hbdd.mono fun _ ht ↦ by simpa [Real.norm_of_nonneg hM₂] using ht)
  have hlip : ∀ s₁ ∈ Icc (0 : ℝ) 1, ∀ s₂ ∈ Icc (0 : ℝ) 1,
      ‖γ₁ s₁ - γ₁ s₂‖ ≤ M₂ * |s₁ - s₂| := by
    have hle : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, a ≤ b →
        ‖γ₁ b - γ₁ a‖ ≤ M₂ * (b - a) := by
      intro a ha b hb hab
      have hi1 : IntervalIntegrable γ₂ volume 0 a :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le ha.1).mpr
          (hγ₂_int.mono_set (Icc_subset_Icc_right ha.2))
      have hi2 : IntervalIntegrable γ₂ volume a b :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
          (hγ₂_int.mono_set (Icc_subset_Icc ha.1 hb.2))
      have hdiff : γ₁ b - γ₁ a = ∫ σ in a..b, γ₂ σ := by
        rw [hint b hb, hint a ha, add_sub_add_left_eq_sub,
          ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2, add_sub_cancel_left]
      rw [hdiff]
      refine (intervalIntegral.norm_integral_le_of_norm_le hab ?_
        intervalIntegrable_const).trans_eq
        (by rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm])
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hbdd] with σ hσ hσab
      exact hσ ⟨ha.1.trans hσab.1.le, hσab.2.trans hb.2⟩
    intro s₁ hs₁ s₂ hs₂
    rcases le_total s₁ s₂ with hle12 | hle21
    · rw [norm_sub_rev, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle12)]
      exact hle s₁ hs₁ s₂ hs₂ hle12
    · rw [abs_of_nonneg (sub_nonneg.mpr hle21)]
      exact hle s₂ hs₂ s₁ hs₁ hle21
  have hcont₁ : ContinuousOn γ₁ (Icc 0 1) :=
    (LipschitzOnWith.of_dist_le_mul (K := Real.toNNReal M₂) fun s₁ hs₁ s₂ hs₂ ↦ by
      rw [dist_eq_norm, Real.dist_eq, Real.coe_toNNReal _ hM₂]
      exact hlip s₁ hs₁ s₂ hs₂).continuousOn
  have hcont : ContinuousOn (curveDeriv γ₀) (Icc 0 1) := hcont₁.congr heq
  have hbdd_norm : BddAbove ((fun s ↦ ‖curveDeriv γ₀ s‖) '' Icc (0 : ℝ) 1) :=
    (isCompact_Icc.image_of_continuousOn hcont.norm).bddAbove
  have hle_norm : ∀ s ∈ Icc (0 : ℝ) 1, ‖curveDeriv γ₀ s‖ ≤ curveDerivNorm γ₀ :=
    fun s hs ↦ le_csSup hbdd_norm ⟨s, hs, rfl⟩
  refine ⟨hcont, fun s hs ↦ heq s hs ▸ hderiv s hs,
    (norm_nonneg (curveDeriv γ₀ 0)).trans (hle_norm 0 ⟨le_rfl, zero_le_one⟩), hle_norm,
    γ₂, M₂, hM₂, hmeas, hbdd, ?_, ?_⟩
  · intro s hs
    rw [heq s hs, heq 0 ⟨le_rfl, zero_le_one⟩]
    exact hint s hs
  · intro s₁ hs₁ s₂ hs₂
    rw [heq s₁ hs₁, heq s₂ hs₂]
    exact hlip s₁ hs₁ s₂ hs₂

/-- Nonnegativity of `curveSecondDerivNorm`. -/
lemma curveSecondDerivNorm_nonneg (γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)) :
    0 ≤ curveSecondDerivNorm γ₀ := by
  rw [curveSecondDerivNorm_def]
  exact ENNReal.toReal_nonneg

/-- Sharp Lipschitz constant of $\gamma_0'$ equals $\|\gamma_0''\|_{L^\infty([0, 1])}$. -/
theorem norm_curveDeriv_sub_le {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)} (hγ : IsW2InfCurve Ω γ₀)
    {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ Icc 0 1) (hs₂ : s₂ ∈ Icc 0 1) :
    ‖curveDeriv γ₀ s₁ - curveDeriv γ₀ s₂‖ ≤ curveSecondDerivNorm γ₀ * |s₁ - s₂| := by
  obtain ⟨_, _, _, _, γ₂, M₂, hM₂, hmeas, hbdd, hint, _⟩ := hγ.exists_deriv_lipschitz
  have hγ₂_int : IntegrableOn γ₂ (Icc 0 1) :=
    (integrableOn_const (hs := measure_Icc_lt_top.ne) (C := M₂)).mono' hmeas
      (hbdd.mono fun _ ht ↦ by simpa [Real.norm_of_nonneg hM₂] using ht)
  have hderiv : ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) 1), HasDerivAt (curveDeriv γ₀) (γ₂ s) s := by
    have hγ₂_i := (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr hγ₂_int
    rw [ae_restrict_iff' measurableSet_Icc]
    have hne0 : ∀ᵐ s : ℝ, s ≠ 0 := by simp [ae_iff, measure_singleton]
    have hne1 : ∀ᵐ s : ℝ, s ≠ 1 := by simp [ae_iff, measure_singleton]
    filter_upwards [hγ₂_i.ae_hasDerivAt_integral, hne0, hne1] with s hsg hs0 hs1 hs
    refine ((hsg (uIcc_of_le (zero_le_one (α := ℝ)) ▸ hs) 0 left_mem_uIcc).const_add
      (curveDeriv γ₀ 0)).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds (hs.1.lt_of_ne' hs0) (hs.2.lt_of_ne hs1)] with σ hσ
    exact hint σ (Ioo_subset_Icc_self hσ)
  have hderiv_eq : deriv (curveDeriv γ₀) =ᵐ[volume.restrict (Icc 0 1)] γ₂ := by
    filter_upwards [hderiv] with s hs; exact hs.deriv
  have hfin : eLpNorm (deriv (curveDeriv γ₀)) ⊤ (volume.restrict (Icc 0 1)) ≠ ⊤ := by
    rw [eLpNorm_congr_ae hderiv_eq]
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := M₂)) ?_
    rw [eLpNorm_exponent_top]
    · exact essSup_le_of_ae_le _ (hbdd.mono fun s hs ↦ by
        dsimp only; rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal hs)
    · exact hmeas
  have hae_le : ∀ᵐ s ∂volume.restrict (Icc 0 1), ‖γ₂ s‖ ≤ curveSecondDerivNorm γ₀ := by
    filter_upwards [ae_le_eLpNormEssSup (f := deriv (curveDeriv γ₀))
      (μ := volume.restrict (Icc 0 1)), hderiv_eq] with s hs heq
    rw [← heq, curveSecondDerivNorm_def]
    have h1 : ‖deriv (curveDeriv γ₀) s‖ₑ ≤
        eLpNorm (deriv (curveDeriv γ₀)) ⊤ (volume.restrict (Icc 0 1)) := by
      rw [eLpNorm_exponent_top]
      · exact hs
      · exact hmeas.congr hderiv_eq.symm
    have h2 := ENNReal.toReal_mono hfin h1
    rw [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _)] at h2
    exact h2
  have hle : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, a ≤ b →
      ‖curveDeriv γ₀ b - curveDeriv γ₀ a‖ ≤ curveSecondDerivNorm γ₀ * (b - a) := by
    intro a ha b hb hab
    have hdiff : curveDeriv γ₀ b - curveDeriv γ₀ a = ∫ σ in a..b, γ₂ σ := by
      rw [hint b hb, hint a ha, add_sub_add_left_eq_sub,
        intervalIntegral.integral_interval_sub_left
          ((intervalIntegrable_iff_integrableOn_Icc_of_le hb.1).mpr
            (hγ₂_int.mono_set (Icc_subset_Icc_right hb.2)))
          ((intervalIntegrable_iff_integrableOn_Icc_of_le ha.1).mpr
            (hγ₂_int.mono_set (Icc_subset_Icc_right ha.2)))]
    rw [hdiff]
    have hae_Ioc : ∀ᵐ σ, σ ∈ Ioc a b → ‖γ₂ σ‖ ≤ curveSecondDerivNorm γ₀ := by
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hae_le] with σ hσ hmem
      exact hσ ⟨ha.1.trans hmem.1.le, hmem.2.trans hb.2⟩
    calc ‖∫ σ in a..b, γ₂ σ‖
      _ ≤ ∫ _ in a..b, curveSecondDerivNorm γ₀ :=
          intervalIntegral.norm_integral_le_of_norm_le hab hae_Ioc intervalIntegrable_const
      _ = curveSecondDerivNorm γ₀ * (b - a) := by
          rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  rcases le_total s₂ s₁ with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]; exact hle s₂ hs₂ s₁ hs₁ h
  · rw [norm_sub_rev, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]; exact hle s₁ hs₁ s₂ hs₂ h

end DomainAndBasis

end Papers.arxiv_2605_04688
