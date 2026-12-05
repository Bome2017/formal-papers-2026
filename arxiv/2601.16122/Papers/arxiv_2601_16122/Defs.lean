module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jörg Schröder, Maximilian Vorwerk,
   "Canonical structure of the LLG equation for exponential updates in micromagnetism",
   arXiv:2601.16122v1, https://arxiv.org/abs/2601.16122. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.VectorCalculus.Operators
public import PaperLib.Analysis.Matrix.ContinuumStrain
public import PaperLib.Geometry.Euclidean.CayleyTransform
public import PaperLib.Geometry.Lie.Rodrigues
public import PaperLib.LinearAlgebra.Matrix.CofactorMinor
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Matrix.Trace
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.Analysis.Normed.Algebra.MatrixExponential
public import TauCeti.LinearAlgebra.Matrix.CrossProduct

/-!
# Shared Micromagnetic and Canonical LLG Definitions

Shared canonical definitions for `arXiv:2601.16122v1` (*"Canonical structure of the LLG equation
for exponential updates in micromagnetism"*), built on canonical `Mathlib`, `TauCeti`, and
`PaperLib` carriers (`EuclideanSpace ℝ (Fin 3)`, `crossProduct`, `TauCeti.crossProductMatrix`,
`Matrix.vecMulVec`, `Matrix.infinitesimalRotation`, `Matrix.cofactor`, `Matrix.orthCayley`,
`Matrix.rodriguesMatrix`, `Matrix.deformationMatrix`,
`EuclideanSpace.divergence`, `NormedSpace.exp`, and Frobenius matrix norms) under standard Lean
axioms, together with coordinate extensionality (`ext_fin_three`) and Gilbert denominator
positivity (`one_add_sq_pos`, `one_add_sq_ne_zero`).
-/

public section

noncomputable section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2601_16122

/-- Coordinatewise extensionality on `EuclideanSpace ℝ (Fin 3)`. -/
theorem ext_fin_three {u v : EuclideanSpace ℝ (Fin 3)} (h0 : u 0 = v 0) (h1 : u 1 = v 1)
    (h2 : u 2 = v 2) : u = v := by ext i; fin_cases i <;> assumption

/-- Construct a vector in $\mathbb{R}^3$ with the Euclidean $L^2$ norm from Cartesian components. -/
def vec3 (x y z : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![x, y, z]

/-- Definitional unfolding of `vec3`. -/
theorem vec3_def (x y z : ℝ) : vec3 x y z = WithLp.toLp 2 ![x, y, z] := by rfl

/-- Underlying function representation of `vec3 x y z`. -/
@[simp, grind =] theorem ofLp_vec3 (x y z : ℝ) : (vec3 x y z).ofLp = ![x, y, z] := by rfl
/-- Zeroth coordinate of `vec3 x y z`. -/
@[simp, grind =] theorem vec3_zero_apply (x y z : ℝ) : vec3 x y z 0 = x := by rfl
/-- First coordinate of `vec3 x y z`. -/
@[simp, grind =] theorem vec3_one_apply (x y z : ℝ) : vec3 x y z 1 = y := by rfl
/-- Second coordinate of `vec3 x y z`. -/
@[simp, grind =] theorem vec3_two_apply (x y z : ℝ) : vec3 x y z 2 = z := by rfl

/-- The $\mathbb{R}$-bilinear cross product on `EuclideanSpace ℝ (Fin 3)`, lifted from
`crossProduct` (`⨯₃`). -/
def crossVec :
    EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.mk₂ ℝ (fun u v ↦ WithLp.toLp 2 (u.ofLp ⨯₃ v.ofLp))
    (fun u₁ u₂ v ↦ by simp [WithLp.ofLp_add, ← WithLp.toLp_add])
    (fun c u v ↦ by simp [WithLp.ofLp_smul, ← WithLp.toLp_smul])
    (fun u v₁ v₂ ↦ by simp [WithLp.ofLp_add, ← WithLp.toLp_add])
    (fun c u v ↦ by simp [WithLp.ofLp_smul, ← WithLp.toLp_smul])

/-- Definitional unfolding of `crossVec`. -/
theorem crossVec_def (u v : EuclideanSpace ℝ (Fin 3)) :
    crossVec u v = WithLp.toLp 2 (u.ofLp ⨯₃ v.ofLp) := by rfl
/-- Underlying coordinate tuple of `crossVec u v`. -/
theorem ofLp_crossVec (u v : EuclideanSpace ℝ (Fin 3)) :
    (crossVec u v).ofLp = u.ofLp ⨯₃ v.ofLp := by rfl
/-- Zeroth coordinate of `crossVec u v`. -/
@[simp, grind =] theorem crossVec_zero_apply (u v : EuclideanSpace ℝ (Fin 3)) :
    crossVec u v 0 = u 1 * v 2 - u 2 * v 1 := by rfl
/-- First coordinate of `crossVec u v`. -/
@[simp, grind =] theorem crossVec_one_apply (u v : EuclideanSpace ℝ (Fin 3)) :
    crossVec u v 1 = u 2 * v 0 - u 0 * v 2 := by rfl
/-- Second coordinate of `crossVec u v`. -/
@[simp, grind =] theorem crossVec_two_apply (u v : EuclideanSpace ℝ (Fin 3)) :
    crossVec u v 2 = u 0 * v 1 - u 1 * v 0 := by rfl

/-- Skew-symmetric axial matrix $\bm{\Omega}_{[\bm{v}]}$ via `TauCeti.crossProductMatrix`. -/
public abbrev axialMatrix (v : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  TauCeti.crossProductMatrix ℝ v.ofLp

/-- Dyadic outer product matrix $\bm{u} \otimes \bm{v}$ via `Matrix.vecMulVec`. -/
public abbrev outerMatrix (u v : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.vecMulVec u.ofLp v.ofLp

/-- Cofactor matrix $\mathrm{Cof}[\bm{A}] = \mathrm{adj}(\bm{A})^T$ via `Matrix.cofactor`. -/
public abbrev cofactorMatrix (A : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  A.cofactor
/-- Definitional unfolding of `cofactorMatrix`. -/
theorem cofactorMatrix_def (A : Matrix (Fin 3) (Fin 3) ℝ) :
    cofactorMatrix A = A.adjugateᵀ := by rfl
/-- Entry $(i, j)$ of `cofactorMatrix A` equals entry $(j, i)$ of `A.adjugate`. -/
@[simp, grind =] theorem cofactorMatrix_apply (A : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    cofactorMatrix A i j = A.adjugate j i := by rfl

/-- Magnetic moment vector $\bm{M} = M_s \bm{m}$. -/
def magneticMoment (Ms : ℝ) (m : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  Ms • m
/-- Definitional unfolding of `magneticMoment`. -/
theorem magneticMoment_def (Ms : ℝ) (m : EuclideanSpace ℝ (Fin 3)) :
    magneticMoment Ms m = Ms • m := by rfl
/-- Coordinate evaluation of `magneticMoment Ms m`. -/
@[simp, grind =] theorem magneticMoment_apply_coord (Ms : ℝ) (m : EuclideanSpace ℝ (Fin 3))
    (i : Fin 3) : magneticMoment Ms m i = Ms * m i := by rfl

/-- For every real Gilbert damping parameter $\alpha$, $1 + \alpha^2 > 0$. -/
theorem one_add_sq_pos (α : ℝ) : 0 < 1 + α ^ 2 := by positivity
/-- For every real Gilbert damping parameter $\alpha$, $1 + \alpha^2 \ne 0$. -/
theorem one_add_sq_ne_zero (α : ℝ) : 1 + α ^ 2 ≠ 0 := (one_add_sq_pos α).ne'

/-- Effective precessional scaling factor $\beta = \gamma / (1 + \alpha^2)$. -/
def llgBeta (γ α : ℝ) : ℝ := γ / (1 + α ^ 2)
/-- Definitional unfolding of `llgBeta`. -/
theorem llgBeta_def (γ α : ℝ) : llgBeta γ α = γ / (1 + α ^ 2) := by rfl

/-- Semi-implicit Gilbert LLG equation:
$\partial_t \bm{m} = -\gamma \, \bm{m} \times \bm{H} + \alpha \, \bm{m} \times \partial_t \bm{m}$.
-/
def IsSemiImplicitLLG (γ α : ℝ) (m H dm : EuclideanSpace ℝ (Fin 3)) : Prop :=
  dm = -γ • crossVec m H + α • crossVec m dm
/-- Definitional unfolding of `IsSemiImplicitLLG`. -/
theorem isSemiImplicitLLG_def (γ α : ℝ) (m H dm : EuclideanSpace ℝ (Fin 3)) :
    IsSemiImplicitLLG γ α m H dm = (dm = -γ • crossVec m H + α • crossVec m dm) := by rfl
/-- Logical characterization of `IsSemiImplicitLLG`. -/
@[simp, grind =] theorem isSemiImplicitLLG_iff {γ α : ℝ} {m H dm : EuclideanSpace ℝ (Fin 3)} :
    IsSemiImplicitLLG γ α m H dm ↔ dm = -γ • crossVec m H + α • crossVec m dm := by rfl

/-- Explicit Landau-Lifshitz right-hand side. -/
def explicitLLGRHS (γ α : ℝ) (H m : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  -(γ / (1 + α ^ 2)) • crossVec m H - (α * γ / (1 + α ^ 2)) • crossVec m (crossVec m H)
/-- Definitional unfolding of `explicitLLGRHS`. -/
theorem explicitLLGRHS_def (γ α : ℝ) (H m : EuclideanSpace ℝ (Fin 3)) :
    explicitLLGRHS γ α H m =
      -(γ / (1 + α ^ 2)) • crossVec m H - (α * γ / (1 + α ^ 2)) • crossVec m (crossVec m H) := by
  rfl

/-- Canonical skew-symmetric LLG generator matrix
$\bm{W}(\bm{m}, \bm{H}) =
  \beta (\bm{\Omega}_{[\bm{H}]} - \alpha \, \bm{\Omega}_{[\bm{H} \times \bm{m}]})$. -/
def canonicalLLGMatrix (γ α : ℝ) (H m : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  llgBeta γ α • (axialMatrix H - α • axialMatrix (crossVec H m))
/-- Definitional unfolding of `canonicalLLGMatrix`. -/
theorem canonicalLLGMatrix_def (γ α : ℝ) (H m : EuclideanSpace ℝ (Fin 3)) :
    canonicalLLGMatrix γ α H m =
      llgBeta γ α • (axialMatrix H - α • axialMatrix (crossVec H m)) := by rfl
/-- Entrywise evaluation of `canonicalLLGMatrix`. -/
@[simp, grind =] theorem canonicalLLGMatrix_apply (γ α : ℝ) (H m : EuclideanSpace ℝ (Fin 3))
    (i j : Fin 3) : canonicalLLGMatrix γ α H m i j =
      llgBeta γ α * (axialMatrix H i j - α * axialMatrix (crossVec H m) i j) := by rfl

/-- Canonical axial vector $\bm{w} = \beta (\bm{H} - \alpha \, \bm{H} \times \bm{m})$. -/
def canonicalLLGVector (γ α : ℝ) (H m : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  llgBeta γ α • (H - α • crossVec H m)
/-- Definitional unfolding of `canonicalLLGVector`. -/
theorem canonicalLLGVector_def (γ α : ℝ) (H m : EuclideanSpace ℝ (Fin 3)) :
    canonicalLLGVector γ α H m = llgBeta γ α • (H - α • crossVec H m) := by rfl
/-- Coordinate evaluation of `canonicalLLGVector`. -/
@[simp, grind =] theorem canonicalLLGVector_apply (γ α : ℝ) (H m : EuclideanSpace ℝ (Fin 3))
    (i : Fin 3) : canonicalLLGVector γ α H m i = llgBeta γ α * (H i - α * crossVec H m i) := by
  rfl

/-- The $i$-th canonical crystallographic unit axis $\bm{a}_i \in \mathbb{R}^3$. -/
def anisoAxis (i : Fin 3) : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single i 1
/-- Definitional unfolding of `anisoAxis`. -/
theorem anisoAxis_def (i : Fin 3) : anisoAxis i = EuclideanSpace.single i 1 := by rfl
/-- Coordinate evaluation of `anisoAxis i` at index `j`. -/
@[simp, grind =] theorem anisoAxis_apply (i j : Fin 3) :
    anisoAxis i j = if j = i then 1 else 0 := by
  rw [anisoAxis_def, PiLp.single_apply]

/-- Directional anisotropy invariant $J_i(\bm{m}) = \bm{m} \cdot \bm{a}_i$. -/
def anisoProj (i : Fin 3) (m : EuclideanSpace ℝ (Fin 3)) : ℝ := ⟪m, anisoAxis i⟫_ℝ
/-- Definitional unfolding of `anisoProj`. -/
theorem anisoProj_def (i : Fin 3) (m : EuclideanSpace ℝ (Fin 3)) :
    anisoProj i m = ⟪m, anisoAxis i⟫_ℝ := by rfl

/-- Micromagnetic material parameter set $(K_1, K_2, A^{\mathrm{exc}}, M_s, \mu_0, \gamma_0)$
from Table 1. -/
@[ext]
structure MicromagneticParams where
  /-- First magnetocrystalline anisotropy constant $K_1$ ($\mathrm{J/m^3}$). -/
  K₁ : ℝ
  /-- Second magnetocrystalline anisotropy constant $K_2$ ($\mathrm{J/m^3}$). -/
  K₂ : ℝ
  /-- Exchange stiffness constant $A^{\mathrm{exc}}$ ($\mathrm{J/m}$). -/
  Aexc : ℝ
  /-- Saturation magnetization $M_s$ ($\mathrm{A/m}$). -/
  Ms : ℝ
  /-- Vacuum permeability $\mu_0$ ($\mathrm{H/m}$). -/
  μ₀ : ℝ
  /-- Electron gyromagnetic ratio $\gamma_0$ ($\mathrm{1/(T \cdot s)}$). -/
  γ₀ : ℝ

/-- Effective LLG gyromagnetic ratio $\gamma = \mu_0 \gamma_0$ ($\mathrm{m/(A \cdot s)}$). -/
def MicromagneticParams.gyromagneticRatio (p : MicromagneticParams) : ℝ := p.μ₀ * p.γ₀
/-- Definitional unfolding of `MicromagneticParams.gyromagneticRatio`. -/
theorem MicromagneticParams.gyromagneticRatio_def (p : MicromagneticParams) :
    p.gyromagneticRatio = p.μ₀ * p.γ₀ := by rfl
/-- Evaluation of `MicromagneticParams.gyromagneticRatio`. -/
@[simp, grind =] theorem MicromagneticParams.gyromagneticRatio_apply (p : MicromagneticParams) :
    p.gyromagneticRatio = p.μ₀ * p.γ₀ := by rfl

/-- Experimental micromagnetic material parameters for Galfenol Fe$_{81.3}$Ga$_{18.7}$. -/
def galfenolParams : MicromagneticParams where
  K₁ := 2e4
  K₂ := -4.5e4
  Aexc := 1e-11
  Ms := 1.432e6
  μ₀ := 4 * Real.pi * 1e-7
  γ₀ := 1.76e11

/-- Definitional unfolding of `galfenolParams`. -/
theorem galfenolParams_def :
    galfenolParams =
      { K₁ := 2e4, K₂ := -4.5e4, Aexc := 1e-11, Ms := 1.432e6,
        μ₀ := 4 * Real.pi * 1e-7, γ₀ := 1.76e11 } := by rfl

/-- First anisotropy constant of `galfenolParams`. -/
@[simp, grind =] theorem galfenolParams_K₁ : galfenolParams.K₁ = 2e4 := by rfl
/-- Second anisotropy constant of `galfenolParams`. -/
@[simp, grind =] theorem galfenolParams_K₂ : galfenolParams.K₂ = -4.5e4 := by rfl
/-- Exchange stiffness of `galfenolParams`. -/
@[simp, grind =] theorem galfenolParams_Aexc : galfenolParams.Aexc = 1e-11 := by rfl
/-- Saturation magnetization of `galfenolParams`. -/
@[simp, grind =] theorem galfenolParams_Ms : galfenolParams.Ms = 1.432e6 := by rfl
/-- Vacuum permeability of `galfenolParams`. -/
@[simp, grind =] theorem galfenolParams_μ₀ : galfenolParams.μ₀ = 4 * Real.pi * 1e-7 := by rfl
/-- Gyromagnetic constant $\gamma_0$ of `galfenolParams`. -/
@[simp, grind =] theorem galfenolParams_γ₀ : galfenolParams.γ₀ = 1.76e11 := by rfl

end Papers.arxiv_2601_16122
