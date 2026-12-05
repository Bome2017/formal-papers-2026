module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zagorka Matić, Srboljub Simić, and Peter Ván, "Constitutive Modelling of Korteweg Fluids Using
Liu's Method", arXiv:2604.26846 (v1), https://arxiv.org/abs/2604.26846. Original paper
copyright (c) 2026 Zagorka Matić, Srboljub Simić, and Peter Ván, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.FDeriv.MixedPartial
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Continuum Mechanics Differential Operators and Balance Laws

Formalizes the 3D Euclidean vector/tensor kinematics, spacetime partial derivative calculus,
velocity gradient decomposition (Appendix A.1, , ),
and continuum conservation/balance operators including the gradient of the mass conservation law
(`\eqref{grad zom}`, `\eqref{gradijent odrzanja mase}`) for Euler and Korteweg fluids
(`arXiv:2604.26846v1`).

## Main declarations

- `Papers.arxiv_2604_26846.Vec3`, `Papers.arxiv_2604_26846.Mat3`: canonical 3D Euclidean space
  and $3 \times 3$ matrix carriers.
- `Papers.arxiv_2604_26846.kronecker`, `Papers.arxiv_2604_26846.matTrace`,
  `Papers.arxiv_2604_26846.matContract`, `Papers.arxiv_2604_26846.IsSymmetricMat`,
  `Papers.arxiv_2604_26846.IsSkewMat`, `Papers.arxiv_2604_26846.symPart`,
  `Papers.arxiv_2604_26846.skewPart`, `Papers.arxiv_2604_26846.deviatoric`: 3D tensor algebra
  and contractions.
- `Papers.arxiv_2604_26846.dt`, `Papers.arxiv_2604_26846.dx`,
  `Papers.arxiv_2604_26846.spatialGrad`, `Papers.arxiv_2604_26846.spatialHess`,
  `Papers.arxiv_2604_26846.spatialLaplacian`, `Papers.arxiv_2604_26846.spatialDiv`,
  `Papers.arxiv_2604_26846.velGrad`, `Papers.arxiv_2604_26846.strainRate`,
  `Papers.arxiv_2604_26846.vorticity`: spacetime differential operators via `deriv` and `fderiv`.
- `Papers.arxiv_2604_26846.velGrad_eq_strainRate_add_vorticity`,
  `Papers.arxiv_2604_26846.div_strainRate_eq`, `Papers.arxiv_2604_26846.div_vorticity_eq`,
  `Papers.arxiv_2604_26846.div_strainRate_add_vorticity`: Appendix A.1 identities.
- `Papers.arxiv_2604_26846.massBalanceLHS`, `Papers.arxiv_2604_26846.momentumBalanceLHS`,
  `Papers.arxiv_2604_26846.energyBalanceLHS`, `Papers.arxiv_2604_26846.gradMassBalanceLHS`,
  `Papers.arxiv_2604_26846.entropyBalanceLHS`,
  `Papers.arxiv_2604_26846.gradMassBalanceLHS_eq_dx_massBalanceLHS`: conservation equations and
  the derived balance law for $\nabla \rho$.

## Source correspondence

Corresponds to Appendix A.1, Section 3.1, and
Section 4.1 (`\eqref{grad zom}`, `\eqref{gradijent odrzanja mase}`) of
`MSV_Korteweg_Fluids.tex` (`arXiv:2604.26846v1`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2604_26846

/-! ### Three-dimensional Euclidean vectors and `3×3` tensors -/

/-- Canonical 3D Euclidean vector space $\mathbb{R}^3$. -/
abbrev Vec3 := EuclideanSpace ℝ (Fin 3)

/-- Canonical real $3 \times 3$ Cartesian tensor space. -/
abbrev Mat3 := Fin 3 → Fin 3 → ℝ

/-- Standard basis vector $e_i$ in `Vec3`. -/
def vecBasis (i : Fin 3) : Vec3 := EuclideanSpace.single i 1

/-- Definitional unfolding of `vecBasis`. -/
theorem vecBasis_def (i : Fin 3) : vecBasis i = EuclideanSpace.single i 1 := rfl

/-- Evaluation of `vecBasis i` at coordinate `j`. -/
@[simp, grind =]
theorem vecBasis_apply (i j : Fin 3) : (vecBasis i) j = if j = i then 1 else 0 := by
  simp [vecBasis]

/-- Elementary matrix $E_{kl}$ in `Mat3`. -/
def matBasis (k l : Fin 3) : Mat3 := fun i j ↦ if i = k ∧ j = l then 1 else 0

/-- Definitional unfolding of `matBasis`. -/
theorem matBasis_def (k l : Fin 3) :
    matBasis k l = fun i j ↦ if i = k ∧ j = l then 1 else 0 := rfl

/-- Evaluation of `matBasis k l`. -/
@[simp, grind =]
theorem matBasis_apply (k l i j : Fin 3) :
    matBasis k l i j = if i = k ∧ j = l then 1 else 0 := rfl

/-- Kronecker delta $\delta_{ij}$ on `Fin 3`. -/
def kronecker (i j : Fin 3) : ℝ := if i = j then 1 else 0

/-- Definitional unfolding of `kronecker`. -/
theorem kronecker_def (i j : Fin 3) : kronecker i j = if i = j then 1 else 0 := rfl

/-- Symmetry of the Kronecker delta. -/
theorem kronecker_symm (i j : Fin 3) : kronecker i j = kronecker j i := by
  simp only [kronecker, eq_comm]

/-- Diagonal entries of `kronecker`. -/
@[simp]
theorem kronecker_self (i : Fin 3) : kronecker i i = 1 := by simp [kronecker]

/-- Trace $A_{kk}$ of a `3×3` tensor. -/
def matTrace (A : Mat3) : ℝ := ∑ i : Fin 3, A i i

/-- Definitional unfolding of `matTrace`. -/
theorem matTrace_def (A : Mat3) : matTrace A = ∑ i : Fin 3, A i i := rfl

/-- Double contraction $A_{ij} B_{ij}$ of two `3×3` tensors. -/
def matContract (A B : Mat3) : ℝ := ∑ i : Fin 3, ∑ j : Fin 3, A i j * B i j

/-- Definitional unfolding of `matContract`. -/
theorem matContract_def (A B : Mat3) :
    matContract A B = ∑ i : Fin 3, ∑ j : Fin 3, A i j * B i j := rfl

/-- Symmetry predicate $A_{ij} = A_{ji}$ for `3×3` tensors. -/
def IsSymmetricMat (A : Mat3) : Prop := ∀ i j : Fin 3, A i j = A j i

/-- Iff unfolding of `IsSymmetricMat`. -/
@[simp, grind =]
theorem isSymmetricMat_iff (A : Mat3) :
    IsSymmetricMat A ↔ ∀ i j : Fin 3, A i j = A j i := Iff.rfl

/-- Skew-symmetry predicate $A_{ij} = -A_{ji}$ for `3×3` tensors. -/
def IsSkewMat (A : Mat3) : Prop := ∀ i j : Fin 3, A i j = -A j i

/-- Iff unfolding of `IsSkewMat`. -/
@[simp, grind =]
theorem isSkewMat_iff (A : Mat3) :
    IsSkewMat A ↔ ∀ i j : Fin 3, A i j = -A j i := Iff.rfl

/-- Symmetric part $\frac{1}{2}(A_{ij} + A_{ji})$. -/
def symPart (A : Mat3) : Mat3 := fun i j ↦ (1 / 2 : ℝ) * (A i j + A j i)

/-- Definitional unfolding of `symPart`. -/
theorem symPart_def (A : Mat3) :
    symPart A = fun i j ↦ (1 / 2 : ℝ) * (A i j + A j i) := rfl

/-- Skew-symmetric part $\frac{1}{2}(A_{ij} - A_{ji})$. -/
def skewPart (A : Mat3) : Mat3 := fun i j ↦ (1 / 2 : ℝ) * (A i j - A j i)

/-- Definitional unfolding of `skewPart`. -/
theorem skewPart_def (A : Mat3) :
    skewPart A = fun i j ↦ (1 / 2 : ℝ) * (A i j - A j i) := rfl

/-- Deviatoric (trace-free) part $A^D_{ij} = A_{ij} - \frac{1}{3} A_{kk} \delta_{ij}$. -/
def deviatoric (A : Mat3) : Mat3 :=
  fun i j ↦ A i j - (1 / 3 : ℝ) * matTrace A * kronecker i j

/-- Definitional unfolding of `deviatoric`. -/
theorem deviatoric_def (A : Mat3) :
    deviatoric A = fun i j ↦ A i j - (1 / 3 : ℝ) * matTrace A * kronecker i j := rfl

/-- Standard coordinate expansion in `Vec3`. -/
theorem vec3_eq_sum_single (v : Vec3) : v = ∑ i : Fin 3, v i • vecBasis i := by
  ext j
  simp [vecBasis, Pi.single_apply]

/-- Linear map evaluation on `Vec3` via standard basis vectors. -/
theorem clm_vec3_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : Vec3 →L[ℝ] F) (v : Vec3) :
    L v = ∑ i : Fin 3, v i • L (vecBasis i) := by
  conv_lhs => rw [vec3_eq_sum_single v, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul]

/-- Coordinate projection `w ↦ w m` as a continuous linear functional `Vec3 →L[ℝ] ℝ`. -/
def vecCoordCLM (m : Fin 3) : Vec3 →L[ℝ] ℝ := innerSL ℝ (vecBasis m)

/-- Evaluation of `vecCoordCLM m` equals the `m`-th component. -/
@[simp, grind =]
theorem vecCoordCLM_apply (m : Fin 3) (w : Vec3) : vecCoordCLM m w = w m := by
  rw [vecCoordCLM, innerSL_apply_apply, PiLp.inner_apply]
  simp [vecBasis]

/-- Squared Euclidean norm as sum of squared coordinates. -/
theorem vec3_norm_sq_eq_sum (v : Vec3) : ‖v‖ ^ 2 = ∑ i : Fin 3, v i ^ 2 := by
  have h : ‖v‖ ^ 2 = ⟪v, v⟫_ℝ := (real_inner_self_eq_norm_sq v).symm
  rw [h, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [sq]

/-- Standard basis expansion of a `3×3` tensor. -/
theorem mat_eq_sum_matBasis (A : Mat3) :
    A = ∑ k : Fin 3, ∑ l : Fin 3, A k l • matBasis k l := by
  ext i j
  simp only [Finset.sum_apply, Pi.smul_apply, matBasis_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero]
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_three]

/-- Linear map evaluation on `Mat3` via elementary matrices `matBasis`. -/
theorem clm_mat3_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : Mat3 →L[ℝ] F) (A : Mat3) :
    L A = ∑ k : Fin 3, ∑ l : Fin 3, A k l • L (matBasis k l) := by
  conv_lhs => rw [mat_eq_sum_matBasis A, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_sum]
  exact Finset.sum_congr rfl fun l _ ↦ map_smul L (A k l) (matBasis k l)

/-- Every `Mat3` decomposes into its symmetric and skew-symmetric parts. -/
theorem mat_eq_symPart_add_skewPart (A : Mat3) : A = symPart A + skewPart A := by
  ext i j
  simp only [Pi.add_apply, symPart_def, skewPart_def]
  ring

/-- `symPart A` is symmetric. -/
theorem symPart_isSymmetric (A : Mat3) : IsSymmetricMat (symPart A) := by
  intro i j
  simp only [symPart_def]
  ring

/-- `skewPart A` is skew-symmetric. -/
theorem skewPart_isSkew (A : Mat3) : IsSkewMat (skewPart A) := by
  intro i j
  simp only [skewPart_def]
  ring

/-- Double contraction of a symmetric tensor with a skew-symmetric tensor vanishes. -/
theorem matContract_sym_skew {S W : Mat3} (hS : IsSymmetricMat S) (hW : IsSkewMat W) :
    matContract S W = 0 := by
  simp only [matContract_def, Fin.sum_univ_three]
  have h01 : S 0 1 * W 0 1 + S 1 0 * W 1 0 = 0 := by rw [hS 0 1, hW 0 1]; ring
  have h02 : S 0 2 * W 0 2 + S 2 0 * W 2 0 = 0 := by rw [hS 0 2, hW 0 2]; ring
  have h12 : S 1 2 * W 1 2 + S 2 1 * W 2 1 = 0 := by rw [hS 1 2, hW 1 2]; ring
  have h00 : W 0 0 = 0 := by linarith [hW 0 0]
  have h11 : W 1 1 = 0 := by linarith [hW 1 1]
  have h22 : W 2 2 = 0 := by linarith [hW 2 2]
  simp only [h00, h11, h22, mul_zero, zero_add, add_zero]
  linarith

/-- Double contraction of a tensor with `kronecker` equals its trace. -/
@[simp]
theorem matContract_kronecker_right (A : Mat3) : matContract A kronecker = matTrace A := by
  simp [matContract_def, matTrace_def, kronecker_def]

/-- Double contraction of `kronecker` with a tensor equals its trace. -/
@[simp]
theorem matContract_kronecker_left (A : Mat3) : matContract kronecker A = matTrace A := by
  simp [matContract_def, matTrace_def, kronecker_def]

/-- Trace of the deviatoric part vanishes: $A^D_{kk} = 0$. -/
@[simp]
theorem matTrace_deviatoric (A : Mat3) : matTrace (deviatoric A) = 0 := by
  simp only [matTrace_def, deviatoric_def, Fin.sum_univ_three, kronecker_self]
  ring

/-- Contraction of the deviatoric part with `kronecker` vanishes. -/
theorem matContract_deviatoric_kronecker (A : Mat3) :
    matContract (deviatoric A) kronecker = 0 := by
  rw [matContract_kronecker_right, matTrace_deviatoric]

/-- Decomposition $D_{ij} = \frac{1}{3} D_{kk} \delta_{ij} + D^D_{ij}$. -/
theorem mat_eq_spherical_add_deviatoric (D : Mat3) :
    D = fun i j ↦ (1 / 3 : ℝ) * matTrace D * kronecker i j + deviatoric D i j := by
  ext i j
  simp only [deviatoric_def]
  ring

/-- Orthogonal splitting $A : D = \frac{1}{3} D_{kk} (A : \delta) + A : D^D$. -/
theorem matContract_eq_sph_add_dev (A D : Mat3) :
    matContract A D =
      (1 / 3 : ℝ) * matTrace D * matContract A kronecker + matContract A (deviatoric D) := by
  simp only [matContract_def, matTrace_def, deviatoric_def, kronecker_def, Fin.sum_univ_three]
  norm_num
  ring

/-- Orthogonal quadratic splitting $D : D = \frac{1}{3} (D_{kk})^2 + D^D : D^D$. -/
theorem matContract_self_eq_sph_add_dev (D : Mat3) :
    matContract D D =
      (1 / 3 : ℝ) * matTrace D ^ 2 + matContract (deviatoric D) (deviatoric D) := by
  simp only [matContract_def, matTrace_def, deviatoric_def, kronecker_def, Fin.sum_univ_three]
  norm_num
  ring

/-- Double contraction of a rank-one product $u_i v_j$ with `kronecker` equals $u \cdot v$. -/
theorem matContract_outer_kronecker (u v : Vec3) :
    matContract (fun i j ↦ u i * v j) kronecker = ∑ i : Fin 3, u i * v i := by
  rw [matContract_kronecker_right, matTrace_def]

/-! ### Spacetime partial derivatives and continuum operators -/

/-- Time partial derivative $\partial_t f(t, x)$. -/
def dt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ℝ → Vec3 → F) (t : ℝ) (x : Vec3) : F :=
  deriv (fun τ ↦ f τ x) t

/-- Definitional unfolding of `dt`. -/
theorem dt_def {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ℝ → Vec3 → F) (t : ℝ) (x : Vec3) :
    dt f t x = deriv (fun τ ↦ f τ x) t := rfl

/-- Spatial partial derivative $\partial_{x_i} f(t, x)$ in direction `vecBasis i`. -/
def dx {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Fin 3) (f : ℝ → Vec3 → F) (t : ℝ) (x : Vec3) : F :=
  fderiv ℝ (fun y ↦ f t y) x (vecBasis i)

/-- Definitional unfolding of `dx`. -/
theorem dx_def {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Fin 3) (f : ℝ → Vec3 → F) (t : ℝ) (x : Vec3) :
    dx i f t x = fderiv ℝ (fun y ↦ f t y) x (vecBasis i) := rfl

/-- Spatial gradient $\nabla f(t, x) \in \mathbb{R}^3$. -/
def spatialGrad (f : ℝ → Vec3 → ℝ) (t : ℝ) (x : Vec3) : Vec3 :=
  WithLp.toLp 2 (fun i ↦ dx i f t x)

/-- Component evaluation of `spatialGrad`. -/
@[simp, grind =]
theorem spatialGrad_apply (f : ℝ → Vec3 → ℝ) (t : ℝ) (x : Vec3) (i : Fin 3) :
    spatialGrad f t x i = dx i f t x := rfl

/-- Spatial Hessian $f_{,kl}(t, x) = \partial_{x_l}(\partial_{x_k} f)(t, x)$. -/
def spatialHess (f : ℝ → Vec3 → ℝ) (t : ℝ) (x : Vec3) : Mat3 :=
  fun k l ↦ dx l (dx k f) t x

/-- Component evaluation of `spatialHess`. -/
@[simp, grind =]
theorem spatialHess_apply (f : ℝ → Vec3 → ℝ) (t : ℝ) (x : Vec3) (k l : Fin 3) :
    spatialHess f t x k l = dx l (dx k f) t x := rfl

/-- Spatial Laplacian $\Delta f(t, x) = \sum_{k=1}^3 f_{,kk}(t, x)$. -/
def spatialLaplacian (f : ℝ → Vec3 → ℝ) (t : ℝ) (x : Vec3) : ℝ :=
  ∑ k : Fin 3, spatialHess f t x k k

/-- Definitional unfolding of `spatialLaplacian`. -/
theorem spatialLaplacian_def (f : ℝ → Vec3 → ℝ) (t : ℝ) (x : Vec3) :
    spatialLaplacian f t x = ∑ k : Fin 3, spatialHess f t x k k := rfl

/-- Spatial divergence $\partial_j F_j(t, x)$ of a 3D vector field. -/
def spatialDiv (F : ℝ → Vec3 → Vec3) (t : ℝ) (x : Vec3) : ℝ :=
  ∑ j : Fin 3, dx j (fun τ y ↦ F τ y j) t x

/-- Definitional unfolding of `spatialDiv`. -/
theorem spatialDiv_def (F : ℝ → Vec3 → Vec3) (t : ℝ) (x : Vec3) :
    spatialDiv F t x = ∑ j : Fin 3, dx j (fun τ y ↦ F τ y j) t x := rfl

/-- Velocity gradient tensor $L_{ij} = \partial v_i / \partial x_j$. -/
def velGrad (v : ℝ → Vec3 → Vec3) (t : ℝ) (x : Vec3) : Mat3 :=
  fun i j ↦ dx j (fun τ y ↦ v τ y i) t x

/-- Component evaluation of `velGrad`. -/
@[simp, grind =]
theorem velGrad_apply (v : ℝ → Vec3 → Vec3) (t : ℝ) (x : Vec3) (i j : Fin 3) :
    velGrad v t x i j = dx j (fun τ y ↦ v τ y i) t x := rfl

/-- Strain-rate (symmetric velocity gradient) tensor $D_{ij} = \frac{1}{2}(v_{i,j} + v_{j,i})$. -/
def strainRate (v : ℝ → Vec3 → Vec3) (t : ℝ) (x : Vec3) : Mat3 :=
  symPart (velGrad v t x)

/-- Component evaluation of `strainRate`. -/
@[simp, grind =]
theorem strainRate_apply (v : ℝ → Vec3 → Vec3) (t : ℝ) (x : Vec3) (i j : Fin 3) :
    strainRate v t x i j =
      (1 / 2 : ℝ) * (dx j (fun τ y ↦ v τ y i) t x + dx i (fun τ y ↦ v τ y j) t x) := rfl

/-- Vorticity (skew-symmetric velocity gradient) tensor
$W_{ij} = \frac{1}{2}(v_{i,j} - v_{j,i})$. -/
def vorticity (v : ℝ → Vec3 → Vec3) (t : ℝ) (x : Vec3) : Mat3 :=
  skewPart (velGrad v t x)

/-- Component evaluation of `vorticity`. -/
@[simp, grind =]
theorem vorticity_apply (v : ℝ → Vec3 → Vec3) (t : ℝ) (x : Vec3) (i j : Fin 3) :
    vorticity v t x i j =
      (1 / 2 : ℝ) * (dx j (fun τ y ↦ v τ y i) t x - dx i (fun τ y ↦ v τ y j) t x) := rfl

/-- `dt` linearity for addition. -/
theorem dt_add {f g : ℝ → Vec3 → ℝ} {t : ℝ} {x : Vec3}
    (hf : DifferentiableAt ℝ (fun τ ↦ f τ x) t)
    (hg : DifferentiableAt ℝ (fun τ ↦ g τ x) t) :
    dt (fun τ y ↦ f τ y + g τ y) t x = dt f t x + dt g t x := by
  simp only [dt_def]
  exact deriv_add hf hg

/-- `dt` product rule. -/
theorem dt_mul {f g : ℝ → Vec3 → ℝ} {t : ℝ} {x : Vec3}
    (hf : DifferentiableAt ℝ (fun τ ↦ f τ x) t)
    (hg : DifferentiableAt ℝ (fun τ ↦ g τ x) t) :
    dt (fun τ y ↦ f τ y * g τ y) t x = dt f t x * g t x + f t x * dt g t x := by
  simp only [dt_def]
  exact deriv_mul hf hg

/-- `dt` scalar multiplication rule. -/
theorem dt_const_mul {f : ℝ → Vec3 → ℝ} (c : ℝ) {t : ℝ} {x : Vec3}
    (hf : DifferentiableAt ℝ (fun τ ↦ f τ x) t) :
    dt (fun τ y ↦ c * f τ y) t x = c * dt f t x := by
  simp only [dt_def]
  exact deriv_const_mul c hf

/-- `dx` linearity for addition. -/
theorem dx_add (i : Fin 3) {f g : ℝ → Vec3 → ℝ} {t : ℝ} {x : Vec3}
    (hf : DifferentiableAt ℝ (f t) x) (hg : DifferentiableAt ℝ (g t) x) :
    dx i (fun τ y ↦ f τ y + g τ y) t x = dx i f t x + dx i g t x := by
  simp only [dx_def]
  have h := (hf.hasFDerivAt.fun_add hg.hasFDerivAt).fderiv
  rw [h, add_apply]

/-- `dx` linearity for subtraction. -/
theorem dx_sub (i : Fin 3) {f g : ℝ → Vec3 → ℝ} {t : ℝ} {x : Vec3}
    (hf : DifferentiableAt ℝ (f t) x) (hg : DifferentiableAt ℝ (g t) x) :
    dx i (fun τ y ↦ f τ y - g τ y) t x = dx i f t x - dx i g t x := by
  simp only [dx_def]
  have h := (hf.hasFDerivAt.fun_sub hg.hasFDerivAt).fderiv
  rw [h, sub_apply]

/-- `dx` product rule. -/
theorem dx_mul (i : Fin 3) {f g : ℝ → Vec3 → ℝ} {t : ℝ} {x : Vec3}
    (hf : DifferentiableAt ℝ (f t) x) (hg : DifferentiableAt ℝ (g t) x) :
    dx i (fun τ y ↦ f τ y * g τ y) t x = dx i f t x * g t x + f t x * dx i g t x := by
  simp only [dx_def]
  have h := (hf.hasFDerivAt.fun_mul hg.hasFDerivAt).fderiv
  rw [h, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
  ring

/-- `dx` scalar multiplication rule. -/
theorem dx_const_mul (i : Fin 3) (c : ℝ) {f : ℝ → Vec3 → ℝ} {t : ℝ} {x : Vec3}
    (hf : DifferentiableAt ℝ (f t) x) :
    dx i (fun τ y ↦ c * f τ y) t x = c * dx i f t x := by
  simp only [dx_def]
  have h := ((hasFDerivAt_const c x).fun_mul hf.hasFDerivAt).fderiv
  rw [h, add_apply, smul_apply, smul_apply, zero_apply, smul_zero, add_zero, smul_eq_mul]

/-- `dx` of a finite sum. -/
theorem dx_sum {ι : Type*} (s : Finset ι) (i : Fin 3) {f : ι → ℝ → Vec3 → ℝ}
    {t : ℝ} {x : Vec3} (hf : ∀ a ∈ s, DifferentiableAt ℝ (f a t) x) :
    dx i (fun τ y ↦ ∑ a ∈ s, f a τ y) t x = ∑ a ∈ s, dx i (f a) t x := by
  simp only [dx_def]
  have hsum : HasFDerivAt (fun y ↦ ∑ a ∈ s, f a t y)
      (∑ a ∈ s, fderiv ℝ (f a t) x) x :=
    HasFDerivAt.fun_sum fun a ha ↦ (hf a ha).hasFDerivAt
  rw [hsum.fderiv, sum_apply]

/-- `dx` of `(g t y)⁻¹` when `g t x ≠ 0`. -/
theorem dx_inv (i : Fin 3) {g : ℝ → Vec3 → ℝ} {t : ℝ} {x : Vec3}
    (hg : DifferentiableAt ℝ (g t) x) (hg0 : g t x ≠ 0) :
    dx i (fun τ y ↦ (g τ y)⁻¹) t x = -(dx i g t x) / g t x ^ 2 := by
  simp only [dx_def]
  have h : fderiv ℝ (fun y ↦ (g t y)⁻¹) x =
      (ContinuousLinearMap.toSpanSingleton ℝ (-(g t x ^ 2)⁻¹)).comp (fderiv ℝ (g t) x) :=
    ((hasFDerivAt_inv hg0).comp x hg.hasFDerivAt).fderiv
  rw [h, ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
  ring

/-- `dx` of `f / g` when `g t x ≠ 0`. -/
theorem dx_div (i : Fin 3) {f g : ℝ → Vec3 → ℝ} {t : ℝ} {x : Vec3}
    (hf : DifferentiableAt ℝ (f t) x) (hg : DifferentiableAt ℝ (g t) x)
    (hg0 : g t x ≠ 0) :
    dx i (fun τ y ↦ f τ y / g τ y) t x =
      (dx i f t x * g t x - f t x * dx i g t x) / g t x ^ 2 := by
  have hinv : DifferentiableAt ℝ (fun y ↦ (g t y)⁻¹) x :=
    ((hasFDerivAt_inv hg0).comp x hg.hasFDerivAt).differentiableAt
  have hmul := dx_mul i (f := f) (g := fun τ y ↦ (g τ y)⁻¹) hf hinv
  have heq : (fun y ↦ f t y / g t y) = fun y ↦ f t y * (g t y)⁻¹ :=
    funext fun y ↦ div_eq_mul_inv (f t y) (g t y)
  have hdx_inv : dx i (fun τ y ↦ (g τ y)⁻¹) t x = -(dx i g t x) / g t x ^ 2 :=
    dx_inv i hg hg0
  simp only [dx_def] at hmul hdx_inv ⊢
  rw [heq, hmul, hdx_inv]
  field_simp [hg0]
  ring

/-- Spatial $C^2$ regularity of a vector field implies spatial $C^2$ regularity of its
coordinate components. -/
theorem contDiffAt_vecCoord {v : Vec3 → Vec3} {x : Vec3} (m : Fin 3) (hv : ContDiffAt ℝ 2 v x) :
    ContDiffAt ℝ 2 (fun y ↦ v y m) x := by
  have h : (fun y ↦ v y m) = vecCoordCLM m ∘ v :=
    funext fun y ↦ (vecCoordCLM_apply m (v y)).symm
  rw [h]
  exact (vecCoordCLM m).contDiff.comp_contDiffAt x hv

/-- Spatial $C^2$ regularity implies differentiability of first partial derivatives `dx i f t`. -/
theorem differentiableAt_dx {f : ℝ → Vec3 → ℝ} {t : ℝ} {x : Vec3} (i : Fin 3)
    (hf : ContDiffAt ℝ 2 (f t) x) :
    DifferentiableAt ℝ (dx i f t) x := by
  have hfd : HasFDerivAt (fun y ↦ fderiv ℝ (f t) y (vecBasis i))
      ((ContinuousLinearMap.apply ℝ ℝ (vecBasis i)).comp (fderiv ℝ (fderiv ℝ (f t)) x)) x :=
    (ContinuousLinearMap.apply ℝ ℝ (vecBasis i)).hasFDerivAt.comp x
      ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  exact hfd.differentiableAt

/-- Commutativity of spatial second partial derivatives `dx i (dx j f) = dx j (dx i f)` at a
spatial $C^2$ point. -/
theorem dx_comm (i j : Fin 3) {f : ℝ → Vec3 → ℝ} {t : ℝ} {x : Vec3}
    (hf : ContDiffAt ℝ 2 (f t) x) :
    dx i (dx j f) t x = dx j (dx i f) t x := by
  simpa only [dx_def] using
    TauCeti.fderiv_fderiv_apply_comm (g := f t) hf (by simp) (vecBasis j) (vecBasis i)

/-- Spatial Hessian of a $C^2$ scalar field is symmetric. -/
theorem spatialHess_isSymmetric {f : ℝ → Vec3 → ℝ} {t : ℝ} {x : Vec3}
    (hf : ContDiffAt ℝ 2 (f t) x) : IsSymmetricMat (spatialHess f t x) :=
  fun k l ↦ dx_comm l k hf

/-- Schwarz–Peano spacetime mixed partial commutativity (`∂ₜ ∂_{x_i} f = ∂_{x_i} ∂ₜ f`) via
`TauCeti.hasDerivWithinAt_spatialDeriv_of_continuousWithinAt`, requiring only continuous mixed
spatial derivatives of `dt f` (no second time derivative needed). -/
theorem dt_dx_eq_dx_dt_of_continuousWithinAt (i : Fin 3) {f : ℝ → Vec3 → ℝ} {t : ℝ} {x : Vec3}
    (hxf : ∀ᶠ τ in nhds t, DifferentiableAt ℝ (f τ) x)
    (htf : ∀ᶠ p : Vec3 × ℝ in nhds x ×ˢ nhds t,
      HasDerivAt (fun τ ↦ f τ p.1) (dt f p.2 p.1) p.2)
    (hxdf : ∀ᶠ p : Vec3 × ℝ in nhds x ×ˢ nhds t,
      DifferentiableAt ℝ (dt f p.2) p.1)
    (hwc : ContinuousAt (fun p : Vec3 × ℝ ↦ fderiv ℝ (dt f p.2) p.1) (x, t)) :
    dt (dx i f) t x = dx i (dt f) t x := by
  have ht_within :
      HasDerivWithinAt (fun τ ↦ fderiv ℝ (f τ) x) (fderiv ℝ (dt f t) x) Set.univ t := by
    refine TauCeti.hasDerivWithinAt_spatialDeriv_of_continuousWithinAt
      (u := fun y τ ↦ f τ y) (v := fun τ ↦ fderiv ℝ (f τ) x)
      (g := fun y τ ↦ dt f τ y) (w := fun y τ ↦ fderiv ℝ (dt f τ) y)
      convex_univ (Set.mem_univ t) ?_ ?_ ?_ ?_
    · rw [nhdsWithin_univ]
      exact hxf.mono fun τ hτ ↦ hτ.hasFDerivAt
    · rw [nhdsWithin_univ]
      exact htf.mono fun p hp ↦ hp.hasDerivWithinAt
    · rw [nhdsWithin_univ]
      exact hxdf.mono fun p hp ↦ hp.hasFDerivAt
    · exact hwc.continuousWithinAt
  have h1 : HasDerivAt (fun τ ↦ fderiv ℝ (f τ) x) (fderiv ℝ (dt f t) x) t :=
    hasDerivWithinAt_univ.mp ht_within
  have h2 := ((ContinuousLinearMap.apply ℝ ℝ (vecBasis i)).hasFDerivAt.comp_hasDerivAt t h1).deriv
  simp only [dt_def, dx_def, Function.comp_def, ContinuousLinearMap.apply_apply] at h2 ⊢
  exact h2

/-- Spacetime mixed partial commutativity at a jointly $C^2$ spacetime point `(t, x)`. -/
theorem dt_dx_eq_dx_dt (i : Fin 3) {f : ℝ → Vec3 → ℝ} {t : ℝ} {x : Vec3}
    (hf : ContDiffAt ℝ 2 (fun p : ℝ × Vec3 ↦ f p.1 p.2) (t, x)) :
    dt (dx i f) t x = dx i (dt f) t x := by
  let g : ℝ × Vec3 → ℝ := fun p ↦ f p.1 p.2
  have hdiff_ev : ∀ᶠ p : ℝ × Vec3 in nhds (t, x), DifferentiableAt ℝ g p :=
    (hf.eventually (by simp)).mono fun _ hq ↦ hq.differentiableAt (by norm_num)
  have hfd_s : (fun τ ↦ fderiv ℝ (f τ) x (vecBasis i)) =ᶠ[nhds t]
      fun τ ↦ fderiv ℝ g (τ, x) (0, vecBasis i) := by
    have ht : ∀ᶠ τ in nhds t, DifferentiableAt ℝ g (τ, x) :=
      (continuous_id.prodMk continuous_const).continuousAt.eventually hdiff_ev
    filter_upwards [ht] with τ hτ
    have hcomp : HasFDerivAt (fun y : Vec3 ↦ g (τ, y))
        ((fderiv ℝ g (τ, x)).comp (ContinuousLinearMap.inr ℝ ℝ Vec3)) x :=
      hτ.hasFDerivAt.comp x (hasFDerivAt_prodMk_right τ x)
    rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
  have h1 : HasDerivAt (fun τ ↦ fderiv ℝ g (τ, x) (0, vecBasis i))
      (fderiv ℝ (fderiv ℝ g) (t, x) (1, 0) (0, vecBasis i)) t := by
    have h2 := ((ContinuousLinearMap.apply ℝ ℝ (0, vecBasis i)).hasFDerivAt.comp (t, x)
      ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
      ).comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))
    simpa only [Function.comp_def, id_eq, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply] using h2
  have hfd_t : (fun y ↦ deriv (fun τ ↦ f τ y) t) =ᶠ[nhds x]
      fun y ↦ fderiv ℝ (fun p : ℝ × Vec3 ↦ f p.1 p.2) (t, y) (1, 0) := by
    have hx : ∀ᶠ y in nhds x, DifferentiableAt ℝ g (t, y) :=
      (continuous_const.prodMk continuous_id).continuousAt.eventually hdiff_ev
    filter_upwards [hx] with y hy
    exact (hy.hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t y))).deriv
  have h3_base :
      HasFDerivAt (fun p : ℝ × Vec3 ↦ fderiv ℝ (fun q : ℝ × Vec3 ↦ f q.1 q.2) p (1, 0))
        ((ContinuousLinearMap.apply ℝ ℝ ((1, 0) : ℝ × Vec3)).comp
          (fderiv ℝ (fderiv ℝ (fun q : ℝ × Vec3 ↦ f q.1 q.2)) (t, x))) (t, x) :=
    (ContinuousLinearMap.apply ℝ ℝ ((1, 0) : ℝ × Vec3)).hasFDerivAt.comp (t, x)
      ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have h3 : HasFDerivAt (fun y ↦ fderiv ℝ (fun q : ℝ × Vec3 ↦ f q.1 q.2) (t, y) (1, 0))
      (((ContinuousLinearMap.apply ℝ ℝ (1, 0)).comp
        (fderiv ℝ (fderiv ℝ (fun q : ℝ × Vec3 ↦ f q.1 q.2)) (t, x))).comp
          (ContinuousLinearMap.inr ℝ ℝ Vec3)) x :=
    h3_base.comp x (hasFDerivAt_prodMk_right t x)
  simp only [dt_def, dx_def]
  rw [(h1.congr_of_eventuallyEq hfd_s).deriv, (h3.congr_of_eventuallyEq hfd_t).fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    ContinuousLinearMap.inr_apply]
  exact (hf.isSymmSndFDerivAt (by simp)).eq (1, 0) (0, vecBasis i)

/-! ### Appendix A.1: Velocity gradient decomposition and divergence identities -/

/-- Appendix A.1: decomposition $L_{ij} = D_{ij} + W_{ij}$. -/
theorem velGrad_eq_strainRate_add_vorticity (v : ℝ → Vec3 → Vec3) (t : ℝ) (x : Vec3) :
    velGrad v t x = strainRate v t x + vorticity v t x :=
  mat_eq_symPart_add_skewPart (velGrad v t x)

/-- Strain-rate tensor `strainRate v t x` is symmetric. -/
theorem strainRate_isSymmetric (v : ℝ → Vec3 → Vec3) (t : ℝ) (x : Vec3) :
    IsSymmetricMat (strainRate v t x) :=
  symPart_isSymmetric (velGrad v t x)

/-- Vorticity tensor `vorticity v t x` is skew-symmetric. -/
theorem vorticity_isSkew (v : ℝ → Vec3 → Vec3) (t : ℝ) (x : Vec3) :
    IsSkewMat (vorticity v t x) :=
  skewPart_isSkew (velGrad v t x)

/-- Appendix A.1: $\partial_j v_j = D_{jj} = D : \delta$. -/
theorem spatialDiv_eq_matTrace_strainRate (v : ℝ → Vec3 → Vec3) (t : ℝ) (x : Vec3) :
    spatialDiv v t x = matTrace (strainRate v t x) := by
  simp only [spatialDiv_def, matTrace_def, strainRate_apply, Fin.sum_univ_three]
  ring

/-- Helper expanding the $j$-divergence of a `symPart` or `skewPart` velocity gradient. -/
private theorem div_velGrad_terms (v : ℝ → Vec3 → Vec3) {t : ℝ} {x : Vec3}
    (hv : ContDiffAt ℝ 2 (v t) x) (i j : Fin 3) :
    dx j (fun τ y ↦ strainRate v τ y j i) t x =
      (1 / 2 : ℝ) * (dx j (dx i (fun τ y ↦ v τ y j)) t x +
        dx j (dx j (fun τ y ↦ v τ y i)) t x) ∧
    dx j (fun τ y ↦ vorticity v τ y j i) t x =
      (1 / 2 : ℝ) * (dx j (dx i (fun τ y ↦ v τ y j)) t x -
        dx j (dx j (fun τ y ↦ v τ y i)) t x) := by
  have hvi := contDiffAt_vecCoord i hv
  have hvj := contDiffAt_vecCoord j hv
  have hd_ji : DifferentiableAt ℝ (dx i (fun τ y ↦ v τ y j) t) x := differentiableAt_dx i hvj
  have hd_ij : DifferentiableAt ℝ (dx j (fun τ y ↦ v τ y i) t) x := differentiableAt_dx j hvi
  refine ⟨?_, ?_⟩
  · have h1 := dx_const_mul j (1 / 2 : ℝ)
      (f := fun τ y ↦ dx i (fun τ z ↦ v τ z j) τ y + dx j (fun τ z ↦ v τ z i) τ y)
      (hd_ji.fun_add hd_ij)
    have h2 := dx_add j
      (f := fun τ y ↦ dx i (fun τ z ↦ v τ z j) τ y)
      (g := fun τ y ↦ dx j (fun τ z ↦ v τ z i) τ y) hd_ji hd_ij
    simpa only [strainRate_apply] using h1.trans (congrArg ((1 / 2 : ℝ) * ·) h2)
  · have h1 := dx_const_mul j (1 / 2 : ℝ)
      (f := fun τ y ↦ dx i (fun τ z ↦ v τ z j) τ y - dx j (fun τ z ↦ v τ z i) τ y)
      (hd_ji.fun_sub hd_ij)
    have h2 := dx_sub j
      (f := fun τ y ↦ dx i (fun τ z ↦ v τ z j) τ y)
      (g := fun τ y ↦ dx j (fun τ z ↦ v τ z i) τ y) hd_ji hd_ij
    simpa only [vorticity_apply] using h1.trans (congrArg ((1 / 2 : ℝ) * ·) h2)

/-- Appendix A.1:
$\partial_j D_{ji} = \frac{1}{2}(\partial_i \partial_j v_j + \partial_j \partial_j v_i)$. -/
theorem div_strainRate_eq (v : ℝ → Vec3 → Vec3) {t : ℝ} {x : Vec3}
    (hv : ContDiffAt ℝ 2 (v t) x) (i : Fin 3) :
    ∑ j : Fin 3, dx j (fun τ y ↦ strainRate v τ y j i) t x =
      (1 / 2 : ℝ) *
        (∑ j : Fin 3, dx i (dx j (fun τ y ↦ v τ y j)) t x +
          ∑ j : Fin 3, dx j (dx j (fun τ y ↦ v τ y i)) t x) := by
  have hterm : ∀ j : Fin 3,
      dx j (fun τ y ↦ strainRate v τ y j i) t x =
        (1 / 2 : ℝ) * (dx i (dx j (fun τ y ↦ v τ y j)) t x +
          dx j (dx j (fun τ y ↦ v τ y i)) t x) := by
    intro j
    rw [(div_velGrad_terms v hv i j).1, dx_comm j i (contDiffAt_vecCoord j hv)]
  simp only [hterm, Fin.sum_univ_three]
  ring

/-- Appendix A.1:
$\partial_j W_{ji} = \frac{1}{2}(\partial_i \partial_j v_j - \partial_j \partial_j v_i)$. -/
theorem div_vorticity_eq (v : ℝ → Vec3 → Vec3) {t : ℝ} {x : Vec3}
    (hv : ContDiffAt ℝ 2 (v t) x) (i : Fin 3) :
    ∑ j : Fin 3, dx j (fun τ y ↦ vorticity v τ y j i) t x =
      (1 / 2 : ℝ) *
        (∑ j : Fin 3, dx i (dx j (fun τ y ↦ v τ y j)) t x -
          ∑ j : Fin 3, dx j (dx j (fun τ y ↦ v τ y i)) t x) := by
  have hterm : ∀ j : Fin 3,
      dx j (fun τ y ↦ vorticity v τ y j i) t x =
        (1 / 2 : ℝ) * (dx i (dx j (fun τ y ↦ v τ y j)) t x -
          dx j (dx j (fun τ y ↦ v τ y i)) t x) := by
    intro j
    rw [(div_velGrad_terms v hv i j).2, dx_comm j i (contDiffAt_vecCoord j hv)]
  simp only [hterm, Fin.sum_univ_three]
  ring

/-- Appendix A.1:
$\partial_j D_{ji} + \partial_j W_{ji} = \partial_i (\partial_j v_j) = \partial_i(D_{kl}\delta_{kl})
= (\partial_i D_{kl})\delta_{kl}$. -/
theorem div_strainRate_add_vorticity (v : ℝ → Vec3 → Vec3) {t : ℝ} {x : Vec3}
    (hv : ContDiffAt ℝ 2 (v t) x) (i : Fin 3) :
    ∑ j : Fin 3, dx j (fun τ y ↦ strainRate v τ y j i) t x +
        ∑ j : Fin 3, dx j (fun τ y ↦ vorticity v τ y j i) t x =
      dx i (spatialDiv v) t x ∧
      dx i (spatialDiv v) t x =
        ∑ k : Fin 3, ∑ l : Fin 3, dx i (fun τ y ↦ strainRate v τ y k l) t x * kronecker k l := by
  have hsum_div :
      ∑ j : Fin 3, dx j (fun τ y ↦ strainRate v τ y j i) t x +
          ∑ j : Fin 3, dx j (fun τ y ↦ vorticity v τ y j i) t x =
        ∑ j : Fin 3, dx i (dx j (fun τ y ↦ v τ y j)) t x := by
    rw [div_strainRate_eq v hv i, div_vorticity_eq v hv i]
    ring
  have hdiv :
      dx i (spatialDiv v) t x = ∑ j : Fin 3, dx i (dx j (fun τ y ↦ v τ y j)) t x := by
    refine dx_sum Finset.univ i fun j _ ↦ ?_
    exact differentiableAt_dx j (contDiffAt_vecCoord j hv)
  have htr :
      dx i (spatialDiv v) t x =
        ∑ k : Fin 3, ∑ l : Fin 3, dx i (fun τ y ↦ strainRate v τ y k l) t x * kronecker k l := by
    have hcongr : spatialDiv v = fun τ y ↦ ∑ k : Fin 3, strainRate v τ y k k := by
      ext τ y
      exact spatialDiv_eq_matTrace_strainRate v τ y
    rw [hcongr]
    have hd_kk : ∀ k ∈ (Finset.univ : Finset (Fin 3)),
        DifferentiableAt ℝ (fun y ↦ strainRate v t y k k) x := by
      intro k _
      have hk := differentiableAt_dx k (f := fun τ z ↦ v τ z k) (contDiffAt_vecCoord k hv)
      simpa only [strainRate_apply] using
        ((differentiableAt_const (1 / 2 : ℝ)).fun_mul (hk.fun_add hk) :
          DifferentiableAt ℝ (fun y ↦ (1 / 2 : ℝ) *
            (dx k (fun τ z ↦ v τ z k) t y + dx k (fun τ z ↦ v τ z k) t y)) x)
    rw [dx_sum Finset.univ i hd_kk]
    simp only [kronecker_def, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
  exact ⟨hsum_div.trans hdiv.symm, htr⟩

/-! ### Conservation laws and gradient of the mass balance law -/

/-- Mass conservation residual
$\partial_t \rho + \partial_{x_j}(\rho v_j)$. -/
def massBalanceLHS (rho : ℝ → Vec3 → ℝ) (v : ℝ → Vec3 → Vec3) (t : ℝ) (x : Vec3) : ℝ :=
  dt rho t x + spatialDiv (fun τ y ↦ rho τ y • v τ y) t x

/-- Definitional unfolding of `massBalanceLHS`. -/
theorem massBalanceLHS_def (rho : ℝ → Vec3 → ℝ) (v : ℝ → Vec3 → Vec3) (t : ℝ) (x : Vec3) :
    massBalanceLHS rho v t x =
      dt rho t x + spatialDiv (fun τ y ↦ rho τ y • v τ y) t x := rfl

/-- Momentum conservation residual (index `i`)
$\partial_t (\rho v_i) + \partial_{x_j}(\rho v_i v_j - t_{ij})$. -/
def momentumBalanceLHS (rho : ℝ → Vec3 → ℝ) (v : ℝ → Vec3 → Vec3) (T : ℝ → Vec3 → Mat3)
    (t : ℝ) (x : Vec3) (i : Fin 3) : ℝ :=
  dt (fun τ y ↦ rho τ y * v τ y i) t x +
    ∑ j : Fin 3, dx j (fun τ y ↦ rho τ y * v τ y i * v τ y j - T τ y i j) t x

/-- Definitional unfolding of `momentumBalanceLHS`. -/
theorem momentumBalanceLHS_def (rho : ℝ → Vec3 → ℝ) (v : ℝ → Vec3 → Vec3)
    (T : ℝ → Vec3 → Mat3) (t : ℝ) (x : Vec3) (i : Fin 3) :
    momentumBalanceLHS rho v T t x i =
      dt (fun τ y ↦ rho τ y * v τ y i) t x +
        ∑ j : Fin 3, dx j (fun τ y ↦ rho τ y * v τ y i * v τ y j - T τ y i j) t x := rfl

/-- Energy conservation residual
$\partial_t (\frac{1}{2}\rho |v|^2 + \rho e) +
\partial_{x_j}((\frac{1}{2}\rho |v|^2 + \rho e) v_j - t_{ij} v_i + q_j)$. -/
def energyBalanceLHS (rho : ℝ → Vec3 → ℝ) (v : ℝ → Vec3 → Vec3) (e : ℝ → Vec3 → ℝ)
    (T : ℝ → Vec3 → Mat3) (q : ℝ → Vec3 → Vec3) (t : ℝ) (x : Vec3) : ℝ :=
  dt (fun τ y ↦ (1 / 2 : ℝ) * rho τ y * ‖v τ y‖ ^ 2 + rho τ y * e τ y) t x +
    ∑ j : Fin 3, dx j (fun τ y ↦
      ((1 / 2 : ℝ) * rho τ y * ‖v τ y‖ ^ 2 + rho τ y * e τ y) * v τ y j -
        (∑ i : Fin 3, T τ y i j * v τ y i) + q τ y j) t x

/-- Definitional unfolding of `energyBalanceLHS`. -/
theorem energyBalanceLHS_def (rho : ℝ → Vec3 → ℝ) (v : ℝ → Vec3 → Vec3) (e : ℝ → Vec3 → ℝ)
    (T : ℝ → Vec3 → Mat3) (q : ℝ → Vec3 → Vec3) (t : ℝ) (x : Vec3) :
    energyBalanceLHS rho v e T q t x =
      dt (fun τ y ↦ (1 / 2 : ℝ) * rho τ y * ‖v τ y‖ ^ 2 + rho τ y * e τ y) t x +
        ∑ j : Fin 3, dx j (fun τ y ↦
          ((1 / 2 : ℝ) * rho τ y * ‖v τ y‖ ^ 2 + rho τ y * e τ y) * v τ y j -
            (∑ i : Fin 3, T τ y i j * v τ y i) + q τ y j) t x := rfl

/-- Density-gradient balance residual `\eqref{gradijent odrzanja mase}` (index `i`):
$\partial_t \rho_{,i} + \partial_{x_j}(\rho_{,i} v_j + \rho(D_{ji} + W_{ji}))$. -/
def gradMassBalanceLHS (rho : ℝ → Vec3 → ℝ) (v : ℝ → Vec3 → Vec3)
    (t : ℝ) (x : Vec3) (i : Fin 3) : ℝ :=
  dt (dx i rho) t x +
    ∑ j : Fin 3, dx j (fun τ y ↦
      dx i rho τ y * v τ y j + rho τ y * (strainRate v τ y j i + vorticity v τ y j i)) t x

/-- Definitional unfolding of `gradMassBalanceLHS`. -/
theorem gradMassBalanceLHS_def (rho : ℝ → Vec3 → ℝ) (v : ℝ → Vec3 → Vec3)
    (t : ℝ) (x : Vec3) (i : Fin 3) :
    gradMassBalanceLHS rho v t x i =
      dt (dx i rho) t x +
        ∑ j : Fin 3, dx j (fun τ y ↦
          dx i rho τ y * v τ y j + rho τ y * (strainRate v τ y j i + vorticity v τ y j i)) t x :=
  rfl

/-- Entropy production $\Sigma = \partial_t(\rho s) + \partial_{x_j}(\rho s v_j + \varphi_j)$. -/
def entropyBalanceLHS (rho : ℝ → Vec3 → ℝ) (v : ℝ → Vec3 → Vec3) (s : ℝ → Vec3 → ℝ)
    (phi : ℝ → Vec3 → Vec3) (t : ℝ) (x : Vec3) : ℝ :=
  dt (fun τ y ↦ rho τ y * s τ y) t x +
    ∑ j : Fin 3, dx j (fun τ y ↦ rho τ y * s τ y * v τ y j + phi τ y j) t x

/-- Definitional unfolding of `entropyBalanceLHS`. -/
theorem entropyBalanceLHS_def (rho : ℝ → Vec3 → ℝ) (v : ℝ → Vec3 → Vec3)
    (s : ℝ → Vec3 → ℝ) (phi : ℝ → Vec3 → Vec3) (t : ℝ) (x : Vec3) :
    entropyBalanceLHS rho v s phi t x =
      dt (fun τ y ↦ rho τ y * s τ y) t x +
        ∑ j : Fin 3, dx j (fun τ y ↦ rho τ y * s τ y * v τ y j + phi τ y j) t x := rfl

/-- Derivation of `\eqref{grad zom}` and `\eqref{gradijent odrzanja mase}` from the mass
conservation law: at any spacetime point where `dt rho` and `spatialDiv (fun τ y ↦ rho τ y • v τ y)`
are spatially differentiable and `rho` is jointly $C^2$, `gradMassBalanceLHS` equals the spatial
gradient `dx i (massBalanceLHS rho v)`. -/
theorem gradMassBalanceLHS_eq_dx_massBalanceLHS (rho : ℝ → Vec3 → ℝ) (v : ℝ → Vec3 → Vec3)
    {t : ℝ} {x : Vec3}
    (hrho_st : ContDiffAt ℝ 2 (fun p : ℝ × Vec3 ↦ rho p.1 p.2) (t, x))
    (hrho_x : ContDiffAt ℝ 2 (rho t) x)
    (hv_x : ContDiffAt ℝ 2 (v t) x) :
    gradMassBalanceLHS rho v t x = fun i ↦ dx i (massBalanceLHS rho v) t x := by
  ext i
  have hdt_comm : dt (dx i rho) t x = dx i (dt rho) t x := dt_dx_eq_dx_dt i hrho_st
  have hdt_diff : DifferentiableAt ℝ (dt rho t) x := by
    let g : ℝ × Vec3 → ℝ := fun p ↦ rho p.1 p.2
    have hdiff_ev : ∀ᶠ p : ℝ × Vec3 in nhds (t, x), DifferentiableAt ℝ g p :=
      (hrho_st.eventually (by simp)).mono fun _ hq ↦ hq.differentiableAt (by norm_num)
    have hfd_t : (fun y ↦ deriv (fun τ ↦ rho τ y) t) =ᶠ[nhds x]
        fun y ↦ fderiv ℝ (fun p : ℝ × Vec3 ↦ rho p.1 p.2) (t, y) (1, 0) := by
      have hx : ∀ᶠ y in nhds x,
          DifferentiableAt ℝ (fun p : ℝ × Vec3 ↦ rho p.1 p.2) (t, y) :=
        (continuous_const.prodMk continuous_id).continuousAt.eventually hdiff_ev
      filter_upwards [hx] with y hy
      exact (hy.hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_id t).prodMk (hasDerivAt_const t y))).deriv
    have h3_base :
        HasFDerivAt (fun p : ℝ × Vec3 ↦ fderiv ℝ (fun q : ℝ × Vec3 ↦ rho q.1 q.2) p (1, 0))
          ((ContinuousLinearMap.apply ℝ ℝ ((1, 0) : ℝ × Vec3)).comp
            (fderiv ℝ (fderiv ℝ (fun q : ℝ × Vec3 ↦ rho q.1 q.2)) (t, x))) (t, x) :=
      (ContinuousLinearMap.apply ℝ ℝ ((1, 0) : ℝ × Vec3)).hasFDerivAt.comp (t, x)
        ((hrho_st.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
    have h3 : HasFDerivAt (fun y ↦ fderiv ℝ (fun q : ℝ × Vec3 ↦ rho q.1 q.2) (t, y) (1, 0))
        (((ContinuousLinearMap.apply ℝ ℝ (1, 0)).comp
          (fderiv ℝ (fderiv ℝ (fun q : ℝ × Vec3 ↦ rho q.1 q.2)) (t, x))).comp
            (ContinuousLinearMap.inr ℝ ℝ Vec3)) x :=
      h3_base.comp x (hasFDerivAt_prodMk_right t x)
    exact (h3.congr_of_eventuallyEq hfd_t).differentiableAt
  have hv_comp : ∀ j : Fin 3, ContDiffAt ℝ 2 (fun y ↦ v t y j) x :=
    fun j ↦ contDiffAt_vecCoord j hv_x
  have hflux_diff : ∀ j : Fin 3,
      DifferentiableAt ℝ (fun y ↦ dx j (fun τ z ↦ (rho τ z • v τ z) j) t y) x := by
    intro j
    have hterm_cd : ContDiffAt ℝ 2 (fun y ↦ rho t y * v t y j) x := hrho_x.mul (hv_comp j)
    have hcongr : (fun y ↦ dx j (fun τ z ↦ (rho τ z • v τ z) j) t y) =
        dx j (fun τ z ↦ rho τ z * v τ z j) t := rfl
    rw [hcongr]
    exact differentiableAt_dx j hterm_cd
  have hdiv_diff : DifferentiableAt ℝ (spatialDiv (fun τ y ↦ rho τ y • v τ y) t) x := by
    change DifferentiableAt ℝ (fun y ↦ ∑ j : Fin 3, dx j (fun τ z ↦ (rho τ z • v τ z) j) t y) x
    exact DifferentiableAt.fun_sum fun j _ ↦ hflux_diff j
  have hmass_split : dx i (massBalanceLHS rho v) t x =
      dx i (dt rho) t x + dx i (spatialDiv (fun τ y ↦ rho τ y • v τ y)) t x :=
    dx_add i hdt_diff hdiv_diff
  have hdiv_swap :
      dx i (spatialDiv (fun τ y ↦ rho τ y • v τ y)) t x =
        ∑ j : Fin 3, dx i (dx j (fun τ y ↦ rho τ y * v τ y j)) t x := by
    refine dx_sum Finset.univ i fun j _ ↦ hflux_diff j
  have hterm_comm : ∀ j : Fin 3,
      dx i (dx j (fun τ y ↦ rho τ y * v τ y j)) t x =
        dx j (dx i (fun τ y ↦ rho τ y * v τ y j)) t x := by
    intro j
    exact dx_comm i j (hrho_x.mul (hv_comp j))
  have hprod_eq : ∀ j : Fin 3,
      ∀ᶠ y in nhds x,
        dx i (fun τ z ↦ rho τ z * v τ z j) t y =
          dx i rho t y * v t y j +
            rho t y * (strainRate v t y j i + vorticity v t y j i) := by
    have hrho_ev : ∀ᶠ y in nhds x, DifferentiableAt ℝ (rho t) y :=
      ((hrho_x.of_le (by norm_num)).eventually (by simp)).mono fun _ h ↦
        h.differentiableAt one_ne_zero
    have hv_ev : ∀ j : Fin 3, ∀ᶠ y in nhds x, DifferentiableAt ℝ (fun z ↦ v t z j) y :=
      fun j ↦ (((hv_comp j).of_le (by norm_num)).eventually (by simp)).mono fun _ h ↦
        h.differentiableAt one_ne_zero
    intro j
    filter_upwards [hrho_ev, hv_ev j] with y hyρ hyv
    have hmul := dx_mul i (f := rho) (g := fun τ z ↦ v τ z j) hyρ hyv
    have hvw : strainRate v t y j i + vorticity v t y j i =
        dx i (fun τ z ↦ v τ z j) t y := by
      simp only [strainRate_apply, vorticity_apply]
      ring
    rw [hvw]
    exact hmul
  have hflux_eq : ∀ j : Fin 3,
      dx j (dx i (fun τ y ↦ rho τ y * v τ y j)) t x =
        dx j (fun τ y ↦
          dx i rho τ y * v τ y j + rho τ y * (strainRate v τ y j i + vorticity v τ y j i)) t x := by
    intro j
    simp only [dx_def]
    exact congrFun (congrArg DFunLike.coe (Filter.EventuallyEq.fderiv_eq (hprod_eq j))) (vecBasis j)
  rw [gradMassBalanceLHS_def, hdt_comm, hmass_split, hdiv_swap]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hterm_comm j, hflux_eq j]

/-- If the mass conservation law `massBalanceLHS rho v = 0` holds in a spatial neighborhood of
`x` at time `t` (with jointly $C^2$ density and spatially $C^2$ velocity), then the density
gradient balance `\eqref{gradijent odrzanja mase}` holds at `(t, x)`. -/
theorem gradMassBalanceLHS_eq_zero_of_massBalanceLHS (rho : ℝ → Vec3 → ℝ) (v : ℝ → Vec3 → Vec3)
    {t : ℝ} {x : Vec3}
    (hrho_st : ContDiffAt ℝ 2 (fun p : ℝ × Vec3 ↦ rho p.1 p.2) (t, x))
    (hrho_x : ContDiffAt ℝ 2 (rho t) x)
    (hv_x : ContDiffAt ℝ 2 (v t) x)
    (hmass : ∀ᶠ y in nhds x, massBalanceLHS rho v t y = 0) :
    ∀ i : Fin 3, gradMassBalanceLHS rho v t x i = 0 := by
  intro i
  rw [gradMassBalanceLHS_eq_dx_massBalanceLHS rho v hrho_st hrho_x hv_x]
  dsimp only
  rw [dx_def]
  simp [(Filter.EventuallyEq.fderiv_eq hmass).trans (fderiv_const_apply (0 : ℝ))]

end Papers.arxiv_2604_26846
