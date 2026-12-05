module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Umpei Miyamoto, "A linear-algebraic
   formulation of dimensional analysis with constraints", arXiv:2603.21527 (v2),
   https://arxiv.org/abs/2603.21527. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_21527.LogScaling
public import TauCeti.Geometry.Manifold.ConstantRank
public import TauCeti.Geometry.Manifold.LinearSlice
public import TauCeti.Geometry.Manifold.LocallyFlat.Smooth
public import TauCeti.Geometry.Manifold.TangentCone.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.TangentCone.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Section 3.1 Rank-Constancy Domain Counterexample (`arXiv:2603.21527v2`, §3.1)

Explicit smooth, scale-invariant counterexample clarifying the rank-constancy domain on line 329
of `arxiv_v2.tex` (line 260 of `constraint_arXiv_v1.tex` in `v1`; §3.1 of Umpei Miyamoto, *A
linear-algebraic formulation of dimensional analysis with constraints*, `arXiv:2603.21527v2`).

For `sqDiffScaleA = [1, 1]` (`m = 1`, `n = 2`, `rank A = 1`, `d = 1`) and the scale-invariant
constraints `sqDiffScalePhi x = (ln(x₀ / x₁))²` on `ℝ_{>0}²` and `sqDiffScalePsi y = (y₀ - y₁)²`
on `ℝ²`, the map `sqDiffScalePsi` is `C^ω`, satisfies `J(y) Aᵀ = 0` everywhere, and has constant
Jacobian rank `0` at every point of `ℳ = sqDiffScalePsi⁻¹(0) = {y | y₀ = y₁}`, while having rank
`1` at every off-manifold point `(ε, 0)` with `ε ≠ 0`. Consequently, rank constancy restricted to
`ℳ` alone does not suffice: at `0 ∈ ℳ`, `T₀ ℳ ≠ ker J(0)`, `dim T₀ ℳ ≠ 2 - rank J(0)`, and `ℳ`
is not a `(2 - rank J(0))`-dimensional embedded submanifold.

## Main declarations

- `Papers.arxiv_2603_21527.sqDiffScaleA`,
  `Papers.arxiv_2603_21527.sqDiffScaleA_ne_zero`,
  `Papers.arxiv_2603_21527.sqDiffScaleA_rank`,
  `Papers.arxiv_2603_21527.dimlessCount_sqDiffScaleA`: dimension matrix `[1, 1]` of rank `1`.
- `Papers.arxiv_2603_21527.sqDiffScalePhi`,
  `Papers.arxiv_2603_21527.sqDiffScalePsi`,
  `Papers.arxiv_2603_21527.sqDiffScalePhi_eq_sqDiffScalePsi_logVec`,
  `Papers.arxiv_2603_21527.isPosVec_one_one`,
  `Papers.arxiv_2603_21527.logVec_one_one`,
  `Papers.arxiv_2603_21527.sqDiffScalePhi_one_one`,
  `Papers.arxiv_2603_21527.contDiffOn_sqDiffScalePhi`,
  `Papers.arxiv_2603_21527.sqDiffScalePhi_scaleInvariant`,
  `Papers.arxiv_2603_21527.contDiff_sqDiffScalePsi`,
  `Papers.arxiv_2603_21527.sqDiffScalePsi_scaleInvariant`: physical and logarithmic constraint
  maps, smoothness, exact scaling invariance, and evaluation at `(1, 1)`.
- `Papers.arxiv_2603_21527.jacobianMatrix_sqDiffScalePsi`,
  `Papers.arxiv_2603_21527.jacobianMatrix_sqDiffScalePsi_mul_transpose`,
  `Papers.arxiv_2603_21527.isScaleInvariantJacobian_sqDiffScalePsi`,
  `Papers.arxiv_2603_21527.sqDiffScalePsi_rank_eq_zero_on_manifold`,
  `Papers.arxiv_2603_21527.sqDiffScalePsi_tangentSubspace_ne_ker`,
  `Papers.arxiv_2603_21527.sqDiffScalePsi_finrank_tangent_ne`,
  `Papers.arxiv_2603_21527.not_exists_sliceChart_sqDiffScalePsi_two`,
  `Papers.arxiv_2603_21527.not_isEmbeddedSubmanifold_sqDiffScalePsi_two`,
  `Papers.arxiv_2603_21527.sqDiffScalePsi_rank_ne_zero_off_manifold`,
  `Papers.arxiv_2603_21527.sqDiffScalePsi_isEmbeddedSubmanifold_one`,
  `Papers.arxiv_2603_21527.sqDiffScalePsi_finrank_tangent`: constant zero rank on `ℳ`,
  failure of `T₀ ℳ = ker J(0)`, no 2-dimensional slice chart or smooth embedding at `0`,
  off-manifold rank `1` witness, and proof via the linear slice `y ↦ (y₀, y₀ - y₁)` that `ℳ`
  is a genuine `1`-dimensional `C^ω` embedded and locally flat submanifold with `dim T₀ ℳ = 1`.
-/

public section

namespace Papers.arxiv_2603_21527

open Function Manifold Matrix Module Set Topology
open scoped ContDiff Matrix

section Line260Counterexample

/-- Dimensional matrix `A = [1, 1]` for a 2-variable system (`m = 1`, `n = 2`). -/
@[expose] def sqDiffScaleA : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of ![![1, 1]]

theorem sqDiffScaleA_def : sqDiffScaleA = Matrix.of ![![1, 1]] :=
  rfl

@[simp]
theorem sqDiffScaleA_apply (i : Fin 1) (j : Fin 2) : sqDiffScaleA i j = 1 := by
  fin_cases i
  fin_cases j <;> simp [sqDiffScaleA]

/-- The dimension matrix `sqDiffScaleA = [1, 1]` is nonzero. -/
theorem sqDiffScaleA_ne_zero : sqDiffScaleA ≠ 0 := by
  intro h
  have h00 := congrFun (congrFun h 0) 0
  simp at h00

/-- The dimension matrix `sqDiffScaleA = [1, 1]` has rank `1`. -/
theorem sqDiffScaleA_rank : sqDiffScaleA.rank = 1 := by
  have hli : LinearIndependent ℝ sqDiffScaleA.row := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    fin_cases i
    simpa using congrFun hc 0
  exact (LinearIndependent.rank_matrix hli).trans (Fintype.card_fin 1)

/-- The number of independent dimensionless quantities for `sqDiffScaleA` is `d = 2 - 1 = 1`. -/
theorem dimlessCount_sqDiffScaleA : dimlessCount sqDiffScaleA = 1 := by
  rw [dimlessCount_def, sqDiffScaleA_rank]

/-- Scale-invariant physical constraint `φ(x₀, x₁) = (ln(x₀ / x₁))²` (`n = 2`, `l = 1`). -/
@[expose] noncomputable def sqDiffScalePhi (x : Fin 2 → ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 fun _ ↦ (Real.log (x 0 / x 1)) ^ 2

theorem sqDiffScalePhi_def (x : Fin 2 → ℝ) :
    sqDiffScalePhi x = WithLp.toLp 2 fun _ ↦ (Real.log (x 0 / x 1)) ^ 2 :=
  rfl

@[simp]
theorem sqDiffScalePhi_apply (x : Fin 2 → ℝ) (i : Fin 1) :
    sqDiffScalePhi x i = (Real.log (x 0 / x 1)) ^ 2 :=
  rfl

/-- Scale-invariant logarithmic constraint `ψ(y₀, y₁) = (y₀ - y₁)²` (`n = 2`, `l = 1`). -/
@[expose] noncomputable def sqDiffScalePsi (y : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 fun _ ↦ (y 0 - y 1) ^ 2

theorem sqDiffScalePsi_def (y : EuclideanSpace ℝ (Fin 2)) :
    sqDiffScalePsi y = WithLp.toLp 2 fun _ ↦ (y 0 - y 1) ^ 2 :=
  rfl

@[simp]
theorem sqDiffScalePsi_apply (y : EuclideanSpace ℝ (Fin 2)) (i : Fin 1) :
    sqDiffScalePsi y i = (y 0 - y 1) ^ 2 :=
  rfl

/-- On positive vectors `x ∈ ℝ_{>0}²`, `sqDiffScalePhi x` equals `sqDiffScalePsi (logVec x)`. -/
theorem sqDiffScalePhi_eq_sqDiffScalePsi_logVec {x : Fin 2 → ℝ} (hx : IsPosVec x) :
    sqDiffScalePhi x = sqDiffScalePsi (logVec x) := by
  ext i
  simp [Real.log_div (hx 0).ne' (hx 1).ne']

/-- The physical point `x = (1, 1)` lies in the positive orthant `ℝ_{>0}²`. -/
theorem isPosVec_one_one : IsPosVec (![1, 1] : Fin 2 → ℝ) := by
  intro j
  fin_cases j <;> norm_num

/-- Logarithmic coordinates map the physical point `(1, 1) ∈ ℝ_{>0}²` to `0 ∈ ℝ²`. -/
theorem logVec_one_one : logVec (![1, 1] : Fin 2 → ℝ) = 0 := by
  ext j
  fin_cases j <;> simp

/-- The physical constraint `sqDiffScalePhi` vanishes at `(1, 1) ∈ ℝ_{>0}²`. -/
theorem sqDiffScalePhi_one_one : sqDiffScalePhi (![1, 1] : Fin 2 → ℝ) = 0 := by
  ext i
  simp

/-- `sqDiffScalePsi` is globally smooth (`C^ω`). -/
theorem contDiff_sqDiffScalePsi : ContDiff ℝ ω sqDiffScalePsi := by
  let e1 := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).symm
  let e2 := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).toContinuousLinearMap
  let c0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).comp e2
  let c1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).comp e2
  have hfun : sqDiffScalePsi = fun y ↦ e1 (fun _ ↦ (c0 y - c1 y) ^ 2) := rfl
  rw [hfun]
  refine e1.contDiff.comp (contDiff_pi.2 fun _ ↦ ?_)
  exact (c0.contDiff.sub c1.contDiff).pow 2

/-- `sqDiffScalePhi` is analytic (`C^ω`) on the positive orthant `{x | IsPosVec x}`. -/
theorem contDiffOn_sqDiffScalePhi : ContDiffOn ℝ ω sqDiffScalePhi {x | IsPosVec x} := by
  have hcomp : ContDiffOn ℝ ω (fun x : Fin 2 → ℝ ↦ sqDiffScalePsi (logVec x))
      {x | IsPosVec x} :=
    contDiff_sqDiffScalePsi.comp_contDiffOn contDiffOn_logVec
  exact hcomp.congr fun _ hx ↦ sqDiffScalePhi_eq_sqDiffScalePsi_logVec hx

/-- `sqDiffScalePsi` is globally invariant under all scaling shifts `y ↦ y + sqDiffScaleAᵀ λ`. -/
theorem sqDiffScalePsi_scaleInvariant (lam : EuclideanSpace ℝ (Fin 1))
    (y : EuclideanSpace ℝ (Fin 2)) :
    sqDiffScalePsi (y + Matrix.toEuclideanLin sqDiffScaleAᵀ lam) = sqDiffScalePsi y := by
  ext i
  have h0 : (Matrix.toEuclideanLin sqDiffScaleAᵀ lam) 0 = lam 0 := by
    simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]
  have h1 : (Matrix.toEuclideanLin sqDiffScaleAᵀ lam) 1 = lam 0 := by
    simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]
  change ((y 0 + (Matrix.toEuclideanLin sqDiffScaleAᵀ lam) 0) -
      (y 1 + (Matrix.toEuclideanLin sqDiffScaleAᵀ lam) 1)) ^ 2 = (y 0 - y 1) ^ 2
  rw [h0, h1]
  ring

/-- `sqDiffScalePhi` is invariant on `ℝ_{>0}²` under unit rescalings `scaleQuantities`. -/
theorem sqDiffScalePhi_scaleInvariant (lam : EuclideanSpace ℝ (Fin 1))
    {x : Fin 2 → ℝ} (hx : IsPosVec x) :
    sqDiffScalePhi (scaleQuantities sqDiffScaleA lam x) = sqDiffScalePhi x := by
  rw [sqDiffScalePhi_eq_sqDiffScalePsi_logVec (isPosVec_scaleQuantities sqDiffScaleA lam hx),
    logVec_scaleQuantities sqDiffScaleA lam hx,
    sqDiffScalePsi_scaleInvariant lam (logVec x),
    ← sqDiffScalePhi_eq_sqDiffScalePsi_logVec hx]

/-- Explicit Jacobian matrix `J(y) = [2(y₀ - y₁), -2(y₀ - y₁)]` of `sqDiffScalePsi`. -/
theorem jacobianMatrix_sqDiffScalePsi (y : EuclideanSpace ℝ (Fin 2)) :
    jacobianMatrix sqDiffScalePsi y = Matrix.of ![![2 * (y 0 - y 1), -(2 * (y 0 - y 1))]] := by
  let e1 := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).symm.toContinuousLinearMap
  let e2 := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).toContinuousLinearMap
  let c0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).comp e2
  let c1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).comp e2
  let d : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := c0 - c1
  have hsub : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0 - z 1) d y :=
    (c0.hasFDerivAt (x := y)).sub (c1.hasFDerivAt (x := y))
  have hsq : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ (z 0 - z 1) ^ 2)
      ((2 * (y 0 - y 1)) • d) y := by
    have hmul := hsub.mul hsub
    have hfun : (fun z : EuclideanSpace ℝ (Fin 2) ↦ (z 0 - z 1) ^ 2) =
        fun z ↦ (z 0 - z 1) * (z 0 - z 1) := funext fun z ↦ sq (z 0 - z 1)
    rw [hfun]
    convert hmul using 1
    ext v
    simp [d, c0, c1, e2]
    ring
  have hpi : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ fun _ : Fin 1 ↦ (z 0 - z 1) ^ 2)
      (ContinuousLinearMap.pi fun _ ↦ (2 * (y 0 - y 1)) • d) y :=
    hasFDerivAt_pi.2 fun _ ↦ hsq
  have hderiv : HasFDerivAt sqDiffScalePsi
      (e1.comp (ContinuousLinearMap.pi fun _ ↦ (2 * (y 0 - y 1)) • d)) y :=
    e1.hasFDerivAt.comp y hpi
  ext i j
  fin_cases i
  fin_cases j
  · simp [jacobianMatrix_apply, hderiv.fderiv, e1, d, c0, c1, e2]
  · simp [jacobianMatrix_apply, hderiv.fderiv, e1, d, c0, c1, e2]

/-- Infinitesimal scale invariance `J(y) Aᵀ = 0` holds at every point `y`. -/
theorem jacobianMatrix_sqDiffScalePsi_mul_transpose (y : EuclideanSpace ℝ (Fin 2)) :
    jacobianMatrix sqDiffScalePsi y * sqDiffScaleAᵀ = 0 := by
  ext i k
  fin_cases i
  fin_cases k
  simp [jacobianMatrix_sqDiffScalePsi, Matrix.mul_apply]

/-- The Jacobian matrix `J(y)` satisfies `IsScaleInvariantJacobian sqDiffScaleA (J y)` at every
point `y`. -/
theorem isScaleInvariantJacobian_sqDiffScalePsi (y : EuclideanSpace ℝ (Fin 2)) :
    IsScaleInvariantJacobian sqDiffScaleA (jacobianMatrix sqDiffScalePsi y) := by
  rw [isScaleInvariantJacobian_def]
  rintro _ ⟨lam, rfl⟩
  rw [LinearMap.mem_ker]
  apply (WithLp.equiv 2 (Fin 1 → ℝ)).injective
  change jacobianMatrix sqDiffScalePsi y *ᵥ (sqDiffScaleAᵀ *ᵥ WithLp.ofLp lam) = 0
  rw [Matrix.mulVec_mulVec, jacobianMatrix_sqDiffScalePsi_mul_transpose y, Matrix.zero_mulVec]

/-- Along the entire constraint manifold `ℳ = sqDiffScalePsi⁻¹(0)`, `rank J(y) = 0` is
constant. -/
theorem sqDiffScalePsi_rank_eq_zero_on_manifold {y : EuclideanSpace ℝ (Fin 2)}
    (hy : y ∈ constraintManifold sqDiffScalePsi Set.univ) :
    (jacobianMatrix sqDiffScalePsi y).rank = 0 := by
  have hy0 : (y 0 - y 1) ^ 2 = 0 := by
    have h := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0)
      (mem_constraintManifold_iff.1 hy).1
    simpa using h
  have hsub : y 0 - y 1 = 0 := sq_eq_zero_iff.1 hy0
  have hJ : jacobianMatrix sqDiffScalePsi y = 0 := by
    rw [jacobianMatrix_sqDiffScalePsi]
    ext i j
    fin_cases i
    fin_cases j <;> simp [hsub]
  rw [hJ, Matrix.rank_zero]

private noncomputable def sqDiffLinear : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 -
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).toContinuousLinearMap

@[simp]
private theorem sqDiffLinear_apply (y : EuclideanSpace ℝ (Fin 2)) :
    sqDiffLinear y = y 0 - y 1 :=
  rfl

private theorem constraintManifold_sqDiffScalePsi_eq_ker :
    constraintManifold sqDiffScalePsi Set.univ =
      (LinearMap.ker sqDiffLinear.toLinearMap : Set (EuclideanSpace ℝ (Fin 2))) := by
  ext y
  simp only [mem_constraintManifold_iff, Set.mem_univ, and_true, SetLike.mem_coe,
    LinearMap.mem_ker, ContinuousLinearMap.coe_coe, sqDiffLinear_apply]
  constructor
  · intro hy
    have h0 : (y 0 - y 1) ^ 2 = 0 := by
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hy
    exact sq_eq_zero_iff.1 h0
  · intro hy
    ext i
    fin_cases i
    simp [hy]

private theorem sqDiffScalePsi_span_mtangentConeAt_eq :
    Submodule.span ℝ (TauCeti.mtangentConeAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (constraintManifold sqDiffScalePsi Set.univ) 0) =
      LinearMap.ker sqDiffLinear.toLinearMap := by
  rw [TauCeti.mtangentConeAt_eq_tangentConeAt, constraintManifold_sqDiffScalePsi_eq_ker,
    Submodule.tangentConeAt_eq _ sqDiffLinear.isClosed_ker (zero_mem _)]
  exact Submodule.span_eq _

/-- Every vector in the tangent space of `sqDiffScalePsi⁻¹(0)` at `0` satisfies `v 0 = v 1`. -/
private theorem sqDiffScalePsi_tangentSubspace_mem_eq (v : EuclideanSpace ℝ (Fin 2))
    (hv : v ∈ Submodule.span ℝ (TauCeti.mtangentConeAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (constraintManifold sqDiffScalePsi Set.univ) 0)) :
    v 0 = v 1 := by
  rw [sqDiffScalePsi_span_mtangentConeAt_eq, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    sqDiffLinear_apply] at hv
  exact sub_eq_zero.1 hv

/-- Clarification of line 329 of `arxiv_v2.tex` (line 260 of `constraint_arXiv_v1.tex`): even though
`sqDiffScalePsi` is smooth, strictly scale-invariant (`J Aᵀ = 0`), and has constant rank `0`
everywhere on `ℳ`, the equality `T₀ ℳ = ker J(0)` fails at `0 ∈ ℳ`. -/
theorem sqDiffScalePsi_tangentSubspace_ne_ker :
    Submodule.span ℝ (TauCeti.mtangentConeAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (constraintManifold sqDiffScalePsi Set.univ) 0) ≠
      LinearMap.ker (Matrix.toEuclideanLin (jacobianMatrix sqDiffScalePsi 0)) := by
  intro heq_sub
  have hJ0 : jacobianMatrix sqDiffScalePsi 0 = 0 := by
    rw [jacobianMatrix_sqDiffScalePsi]
    ext i j
    fin_cases i
    fin_cases j <;> simp
  have htop : LinearMap.ker (Matrix.toEuclideanLin (jacobianMatrix sqDiffScalePsi 0)) = ⊤ := by
    rw [hJ0]
    ext v
    simp
  have hmem_T : WithLp.toLp 2 ![1, 0] ∈
      Submodule.span ℝ (TauCeti.mtangentConeAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (constraintManifold sqDiffScalePsi Set.univ) 0) := by
    have h0 : WithLp.toLp 2 ![1, 0] ∈
        LinearMap.ker (Matrix.toEuclideanLin (jacobianMatrix sqDiffScalePsi 0)) := by
      rw [htop]
      exact Submodule.mem_top
    rwa [← heq_sub] at h0
  have hcontra := sqDiffScalePsi_tangentSubspace_mem_eq (WithLp.toLp 2 ![1, 0]) hmem_T
  norm_num at hcontra

/-- Failure of `dim T₀ ℳ = n - rank J(0)` for `sqDiffScalePsi` at `0 ∈ ℳ`. -/
theorem sqDiffScalePsi_finrank_tangent_ne :
    Module.finrank ℝ (Submodule.span ℝ (TauCeti.mtangentConeAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (constraintManifold sqDiffScalePsi Set.univ) 0)) ≠
      2 - (jacobianMatrix sqDiffScalePsi 0).rank := by
  have h0mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ constraintManifold sqDiffScalePsi Set.univ := by
    refine mem_constraintManifold_iff.2 ⟨?_, Set.mem_univ _⟩
    ext i
    simp
  rw [sqDiffScalePsi_rank_eq_zero_on_manifold h0mem, Nat.sub_zero]
  intro hfin
  have htop : Submodule.span ℝ (TauCeti.mtangentConeAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (constraintManifold sqDiffScalePsi Set.univ) 0) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by simpa [finrank_euclideanSpace_fin] using hfin)
  let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ)
  have hmem_T := (Submodule.eq_top_iff'.1 htop) w
  have hcontra := sqDiffScalePsi_tangentSubspace_mem_eq w hmem_T
  simp [w] at hcontra

/-- No `C^ω` slice chart in the maximal atlas of `ℝ²` flattens `ℳ` onto a
`(2 - rank J(0))`-dimensional linear subspace `L` around `0 ∈ ℳ`. -/
theorem not_exists_sliceChart_sqDiffScalePsi_two :
    ¬ ∃ (q : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)))
        (L : Submodule ℝ (EuclideanSpace ℝ (Fin 2))),
      q ∈ IsManifold.maximalAtlas 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ω
          (EuclideanSpace ℝ (Fin 2)) ∧
        TauCeti.IsSliceChart q (L : Set (EuclideanSpace ℝ (Fin 2)))
          (constraintManifold sqDiffScalePsi Set.univ) ∧
        (0 : EuclideanSpace ℝ (Fin 2)) ∈ q.source ∧
        Module.finrank ℝ L = 2 - (jacobianMatrix sqDiffScalePsi 0).rank := by
  rintro ⟨q, L, hq, hslice, h0q, hdim⟩
  have h0mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ constraintManifold sqDiffScalePsi Set.univ := by
    refine mem_constraintManifold_iff.2 ⟨?_, Set.mem_univ _⟩
    ext i
    simp
  have hfin := hslice.finrank_span_mtangentConeAt (by simp) hq L.isClosed_of_finiteDimensional
    h0q h0mem
  exact sqDiffScalePsi_finrank_tangent_ne (hfin.trans hdim)

/-- Failure of `ℳ` to be an `(n - rank J(0))`-dimensional `C^ω` embedded submanifold of `ℝ²`. -/
theorem not_isEmbeddedSubmanifold_sqDiffScalePsi_two :
    ¬ ∃ C : ChartedSpace (Fin (2 - (jacobianMatrix sqDiffScalePsi 0).rank) → ℝ)
        ↥(constraintManifold sqDiffScalePsi Set.univ),
      let := C
      IsManifold 𝓘(ℝ, Fin (2 - (jacobianMatrix sqDiffScalePsi 0).rank) → ℝ) ω
          ↥(constraintManifold sqDiffScalePsi Set.univ) ∧
        Manifold.IsSmoothEmbedding
          𝓘(ℝ, Fin (2 - (jacobianMatrix sqDiffScalePsi 0).rank) → ℝ)
          𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ω
          (Subtype.val : ↥(constraintManifold sqDiffScalePsi Set.univ) →
            EuclideanSpace ℝ (Fin 2)) := by
  rintro ⟨C, _, hemb⟩
  let := C
  have h0mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ constraintManifold sqDiffScalePsi Set.univ := by
    refine mem_constraintManifold_iff.2 ⟨?_, Set.mem_univ _⟩
    ext i
    simp
  let x₀ : ↥(constraintManifold sqDiffScalePsi Set.univ) := ⟨0, h0mem⟩
  let f' : (Fin (2 - (jacobianMatrix sqDiffScalePsi 0).rank) → ℝ) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin 2) :=
    (mfderiv 𝓘(ℝ, Fin (2 - (jacobianMatrix sqDiffScalePsi 0).rank) → ℝ)
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (Subtype.val : ↥(constraintManifold sqDiffScalePsi Set.univ) →
        EuclideanSpace ℝ (Fin 2)) x₀).toLinearMap
  have hdiff : MDifferentiableAt 𝓘(ℝ, Fin (2 - (jacobianMatrix sqDiffScalePsi 0).rank) → ℝ)
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (Subtype.val : ↥(constraintManifold sqDiffScalePsi Set.univ) → EuclideanSpace ℝ (Fin 2))
      x₀ :=
    (hemb.contMDiff.mdifferentiable (by simp)) x₀
  have hmaps := (hdiff.hasMFDerivAt.hasMFDerivWithinAt (s := Set.univ)).mapsTo_mtangentConeAt
  have hcone : TauCeti.mtangentConeAt
      𝓘(ℝ, Fin (2 - (jacobianMatrix sqDiffScalePsi 0).rank) → ℝ)
      (Set.univ : Set ↥(constraintManifold sqDiffScalePsi Set.univ)) x₀ = Set.univ := by
    rw [TauCeti.mtangentConeAt_def, Set.preimage_univ,
      (𝓘(ℝ, Fin (2 - (jacobianMatrix sqDiffScalePsi 0).rank) → ℝ)).range_eq_univ,
      Set.inter_univ, tangentConeAt_univ]
  have hle : LinearMap.range f' ≤
      Submodule.span ℝ (TauCeti.mtangentConeAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (constraintManifold sqDiffScalePsi Set.univ) 0) := by
    rintro _ ⟨v, rfl⟩
    have hv : v ∈ TauCeti.mtangentConeAt
        𝓘(ℝ, Fin (2 - (jacobianMatrix sqDiffScalePsi 0).rank) → ℝ)
        (Set.univ : Set ↥(constraintManifold sqDiffScalePsi Set.univ)) x₀ := by
      rw [hcone]
      trivial
    have hmv : f' v ∈ TauCeti.mtangentConeAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (constraintManifold sqDiffScalePsi Set.univ) 0 := by
      have h := hmaps hv
      rw [Set.image_univ, Subtype.range_coe] at h
      exact h
    exact Submodule.subset_span hmv
  have hinj : Function.Injective f' :=
    hemb.isImmersion.mfderiv_injective (by simp) x₀
  have hrank : Module.finrank ℝ (LinearMap.range f') =
      2 - (jacobianMatrix sqDiffScalePsi 0).rank := by
    rw [LinearMap.finrank_range_of_inj hinj]
    exact Module.finrank_fin_fun ℝ
  have hfin_ge : 2 - (jacobianMatrix sqDiffScalePsi 0).rank ≤
      Module.finrank ℝ (Submodule.span ℝ (TauCeti.mtangentConeAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (constraintManifold sqDiffScalePsi Set.univ) 0)) := by
    simpa [hrank] using Submodule.finrank_mono hle
  have hfin_le : Module.finrank ℝ (Submodule.span ℝ (TauCeti.mtangentConeAt
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (constraintManifold sqDiffScalePsi Set.univ) 0)) ≤ 2 := by
    simpa [finrank_euclideanSpace_fin] using Submodule.finrank_le
      (Submodule.span ℝ (TauCeti.mtangentConeAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (constraintManifold sqDiffScalePsi Set.univ) 0))
  have hd2 : 2 - (jacobianMatrix sqDiffScalePsi 0).rank = 2 := by
    simp [sqDiffScalePsi_rank_eq_zero_on_manifold h0mem]
  rw [hd2] at hfin_ge
  exact sqDiffScalePsi_finrank_tangent_ne (by rw [hd2]; exact le_antisymm hfin_le hfin_ge)

/-- Ambient-rank witness clarifying why line 329 of arxiv_v2.tex (v1 line 260) requires an ambient
neighborhood hypothesis: off `ℳ`, `rank J(ε, 0) = 1 ≠ 0` for every `ε ≠ 0`, so `J` does not have
locally constant rank on any ambient open neighborhood of `0`. -/
theorem sqDiffScalePsi_rank_ne_zero_off_manifold {ε : ℝ} (hε : ε ≠ 0) :
    (jacobianMatrix sqDiffScalePsi (WithLp.toLp 2 ![ε, 0])).rank = 1 := by
  have hne : 2 * (WithLp.toLp 2 ![ε, (0 : ℝ)] 0 - WithLp.toLp 2 ![ε, (0 : ℝ)] 1) ≠ 0 := by
    simpa using mul_ne_zero two_ne_zero hε
  have hli : LinearIndependent ℝ (jacobianMatrix sqDiffScalePsi (WithLp.toLp 2 ![ε, 0])).row := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    fin_cases i
    have hc0 := congrFun hc 0
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Pi.smul_apply,
      Matrix.row_apply, jacobianMatrix_sqDiffScalePsi, Matrix.of_apply, Matrix.cons_val_zero,
      smul_eq_mul, Pi.zero_apply] at hc0
    exact (mul_eq_zero.1 hc0).resolve_right hne
  exact (LinearIndependent.rank_matrix hli).trans (Fintype.card_fin 1)

private noncomputable def sqDiffLinearEquiv :
    EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] ((Fin 1 → ℝ) × (Fin 1 → ℝ)) where
  toFun y := (fun _ ↦ y 0, fun _ ↦ y 0 - y 1)
  invFun p := WithLp.toLp 2 ![p.1 0, p.1 0 - p.2 0]
  left_inv y := by
    ext j
    fin_cases j <;> simp
  right_inv p := by
    ext i <;> fin_cases i <;> simp
  map_add' x y := by
    ext i
    · simp
    · simp; ring
  map_smul' c x := by
    ext i
    · simp
    · simp; ring

private noncomputable def sqDiffEquiv :
    EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ((Fin 1 → ℝ) × (Fin 1 → ℝ)) :=
  sqDiffLinearEquiv.toContinuousLinearEquiv

@[simp]
private theorem sqDiffEquiv_apply (y : EuclideanSpace ℝ (Fin 2)) :
    sqDiffEquiv y = (fun _ ↦ y 0, fun _ ↦ y 0 - y 1) :=
  rfl

/-- Although `sqDiffScalePsi` is singular along `ℳ`, `ℳ = {y | y₀ - y₁ = 0}` is a genuine
`1`-dimensional `C^ω` embedded and locally flat submanifold of `ℝ²` via the linear slice chart
`y ↦ (y₀, y₀ - y₁)`. -/
theorem sqDiffScalePsi_isEmbeddedSubmanifold_one :
    ∃ C : ChartedSpace (Fin 1 → ℝ) ↥(constraintManifold sqDiffScalePsi Set.univ),
      let := C
      IsManifold 𝓘(ℝ, Fin 1 → ℝ) ω ↥(constraintManifold sqDiffScalePsi Set.univ) ∧
        Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin 1 → ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ω
          (Subtype.val : ↥(constraintManifold sqDiffScalePsi Set.univ) →
            EuclideanSpace ℝ (Fin 2)) ∧
        TauCeti.IsLocallyFlat (Fin 1 → ℝ) (Fin 1 → ℝ)
          (Subtype.val : ↥(constraintManifold sqDiffScalePsi Set.univ) →
            EuclideanSpace ℝ (Fin 2)) := by
  let e : ↥(constraintManifold sqDiffScalePsi Set.univ) →
      OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) ((Fin 1 → ℝ) × (Fin 1 → ℝ)) :=
    fun _ ↦ sqDiffEquiv.toHomeomorph.toOpenPartialHomeomorph
  have he : ∀ x, TauCeti.IsSliceChart (e x)
      ((Set.univ : Set (Fin 1 → ℝ)) ×ˢ ({0} : Set (Fin 1 → ℝ)))
      (constraintManifold sqDiffScalePsi Set.univ) := by
    intro _
    refine TauCeti.isSliceChart_iff.2 fun y _ ↦ ?_
    rw [constraintManifold_sqDiffScalePsi_eq_ker, SetLike.mem_coe, LinearMap.mem_ker,
      ContinuousLinearMap.coe_coe, sqDiffLinear_apply]
    simp only [e, Homeomorph.toOpenPartialHomeomorph_apply,
      ContinuousLinearEquiv.coe_toHomeomorph, Set.mem_prod, Set.mem_univ, Set.mem_singleton_iff,
      true_and, sqDiffEquiv_apply]
    constructor
    · intro h
      ext i
      simp [h]
    · intro h
      simpa using congrFun h 0
  have hcover : ∀ x : ↥(constraintManifold sqDiffScalePsi Set.univ),
      (x : EuclideanSpace ℝ (Fin 2)) ∈ (e x).source := fun _ ↦ Set.mem_univ _
  have hs : ∀ x, ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, (Fin 1 → ℝ) × (Fin 1 → ℝ)) ω
      (e x) (e x).source :=
    fun _ ↦ sqDiffEquiv.contDiff.contMDiff.contMDiffOn
  have hi : ∀ x, ContMDiffOn 𝓘(ℝ, (Fin 1 → ℝ) × (Fin 1 → ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ω
      (e x).symm (e x).target :=
    fun _ ↦ sqDiffEquiv.symm.contDiff.contMDiff.contMDiffOn
  refine ⟨TauCeti.linearSliceChartedSpace e he hcover, ?_, ?_, ?_⟩
  · exact TauCeti.isManifold_linearSliceChartedSpace e he
      (fun x z hz ↦ (hs x z hz).contMDiffAt (by simp [e]))
      (fun x z hz ↦ (hi x z hz).contMDiffAt (by simp [e])) hcover
  · exact TauCeti.isSmoothEmbedding_subtypeVal_linearSliceChartedSpace e he
      (fun _ ↦ sqDiffEquiv.symm) hs hi hcover
  · let := TauCeti.linearSliceChartedSpace e he hcover
    exact TauCeti.IsLocallyFlat.of_isImmersionOfComplement_of_isEmbedding
      (TauCeti.isImmersionOfComplement_subtypeVal_linearSliceChartedSpace e he
        (fun _ ↦ sqDiffEquiv.symm) hs hi hcover)
      IsEmbedding.subtypeVal

/-- The intrinsic tangent space of `ℳ` at `0` has dimension `1`, matching the reduced linear
defining equation `y₀ - y₁ = 0`. -/
theorem sqDiffScalePsi_finrank_tangent :
    Module.finrank ℝ (Submodule.span ℝ (TauCeti.mtangentConeAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (constraintManifold sqDiffScalePsi Set.univ) 0)) = 1 := by
  rw [sqDiffScalePsi_span_mtangentConeAt_eq]
  have htop : LinearMap.range sqDiffLinear.toLinearMap = ⊤ := by
    rw [eq_top_iff]
    intro r _
    exact ⟨WithLp.toLp 2 ![r, 0], by simp⟩
  have hadd := LinearMap.finrank_range_add_finrank_ker sqDiffLinear.toLinearMap
  rw [htop, finrank_top, Module.finrank_self, finrank_euclideanSpace_fin] at hadd
  omega

end Line260Counterexample

end Papers.arxiv_2603_21527
