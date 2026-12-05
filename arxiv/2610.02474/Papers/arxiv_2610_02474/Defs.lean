module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minyoung Kim, "Linear stability of
   electroconvection in a viscoelastic electrolyte: polymeric-work pathways and eigenmode
   selection", arXiv:2610.02474 (v1), https://arxiv.org/abs/2610.02474. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Definitions for Viscoelastic Electroconvection Stability and Polymeric Work

This module defines the dimensionless governing equations, Poiseuille/Oldroyd-B base state,
linearized normal-mode perturbation system, solvent/polymer stress tensors, and normal--shear
polymer work functionals for electroconvection in an Oldroyd-B electrolyte.

## Main declarations

* `Papers.«arxiv-2610.02474».IsElectroconvectionSolution`: Full 2D dimensionless Oldroyd-B
  Stokes--Nernst--Planck--Poisson PDE system.
* `Papers.«arxiv-2610.02474».poiseuilleBaseVel`, `Papers.«arxiv-2610.02474».baseConformation`,
  `Papers.«arxiv-2610.02474».IsSteadyBaseElectrolyteOn`: Steady 1D base state on `[0, 2]`.
* `Papers.«arxiv-2610.02474».IsDivergenceFreeModeOn`,
  `Papers.«arxiv-2610.02474».SatisfiesLinearizedMomentumOn`,
  `Papers.«arxiv-2610.02474».SatisfiesLinearizedConformationOn`,
  `Papers.«arxiv-2610.02474».SatisfiesLinearizedEigenproblemOn`: Linearized normal-mode system.
* `Papers.«arxiv-2610.02474».shearRate`, `Papers.«arxiv-2610.02474».polymerStressComp`,
  `Papers.«arxiv-2610.02474».normalPolymerWork`,
  `Papers.«arxiv-2610.02474».shearPolymerWork`: Perturbation stress and polymer work functionals.

## Source correspondence

Formalizes the governing system (`eq:fullmomentum`--`eq:fullA`), base state
(`eq:basec+`--`eq:baseAyy`), perturbation equations (`eq:perturbAxx`--`eq:perturbc-` and
boundary conditions), and mechanical-work primitives (`eq:stress_perturbations_work`--
`eq:shear_work`) of `FLMguide.tex` (`arXiv:2610.02474v1`).
See `Papers/arxiv-2610.02474/README.md` (`## Formalization Notes`) for the omitted `V` factor
in the printed perturbation anion flux expression and the intermediate conjugation sign typo
in the normal--shear decomposition.
-/

public section
noncomputable section
namespace Papers.arxiv_2610_02474

open MeasureTheory Set
open scoped Matrix

/-! ### 1. Differential Operators and Full 2D Governing PDE System -/

/-- Spatial partial derivative $\partial_x f(x, y, t)$ for a spacetime scalar field. -/
def pdx (f : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ := deriv (fun s ↦ f s y t) x

/-- Definitional unfolding of `pdx`. -/
theorem pdx_def : pdx = fun f x y t ↦ deriv (fun s ↦ f s y t) x := (rfl)

/-- Evaluation of `pdx`. -/
@[simp] theorem pdx_apply (f : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    pdx f x y t = deriv (fun s ↦ f s y t) x := (rfl)

/-- Spatial partial derivative $\partial_y f(x, y, t)$ for a spacetime scalar field. -/
def pdy (f : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ := deriv (fun s ↦ f x s t) y

/-- Definitional unfolding of `pdy`. -/
theorem pdy_def : pdy = fun f x y t ↦ deriv (fun s ↦ f x s t) y := (rfl)

/-- Evaluation of `pdy`. -/
@[simp] theorem pdy_apply (f : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    pdy f x y t = deriv (fun s ↦ f x s t) y := (rfl)

/-- Time partial derivative $\partial_t f(x, y, t)$ for a spacetime scalar field. -/
def pdt (f : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ := deriv (fun s ↦ f x y s) t

/-- Definitional unfolding of `pdt`. -/
theorem pdt_def : pdt = fun f x y t ↦ deriv (fun s ↦ f x y s) t := (rfl)

/-- Evaluation of `pdt`. -/
@[simp] theorem pdt_apply (f : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    pdt f x y t = deriv (fun s ↦ f x y s) t := (rfl)

/-- Two-dimensional spatial Laplacian $\nabla^2 f = \partial_{xx} f + \partial_{yy} f$. -/
def lap2D (f : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  pdx (pdx f) x y t + pdy (pdy f) x y t

/-- Definitional unfolding of `lap2D`. -/
theorem lap2D_def : lap2D = fun f x y t ↦ pdx (pdx f) x y t + pdy (pdy f) x y t := (rfl)

/-- Evaluation of `lap2D`. -/
@[simp] theorem lap2D_apply (f : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    lap2D f x y t = pdx (pdx f) x y t + pdy (pdy f) x y t := (rfl)

/-- Planar advection term $\mathbf{u} \cdot \nabla f = u \partial_x f + v \partial_y f$. -/
def adv2D (u v f : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  u x y t * pdx f x y t + v x y t * pdy f x y t

/-- Definitional unfolding of `adv2D`. -/
theorem adv2D_def :
    adv2D = fun u v f x y t ↦ u x y t * pdx f x y t + v x y t * pdy f x y t := (rfl)

/-- Evaluation of `adv2D`. -/
@[simp] theorem adv2D_apply (u v f : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    adv2D u v f x y t = u x y t * pdx f x y t + v x y t * pdy f x y t := (rfl)

/-- Gradient inner product $\nabla f \cdot \nabla g = \partial_x f \partial_x g +
\partial_y f \partial_y g$. -/
def gradDot2D (f g : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  pdx f x y t * pdx g x y t + pdy f x y t * pdy g x y t

/-- Definitional unfolding of `gradDot2D`. -/
theorem gradDot2D_def :
    gradDot2D = fun f g x y t ↦ pdx f x y t * pdx g x y t + pdy f x y t * pdy g x y t := (rfl)

/-- Evaluation of `gradDot2D`. -/
@[simp] theorem gradDot2D_apply (f g : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    gradDot2D f g x y t = pdx f x y t * pdx g x y t + pdy f x y t * pdy g x y t := (rfl)

/-- Planar velocity divergence $\nabla \cdot \mathbf{u} = \partial_x u + \partial_y v$. -/
def divVec2D (u v : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ := pdx u x y t + pdy v x y t

/-- Definitional unfolding of `divVec2D`. -/
theorem divVec2D_def : divVec2D = fun u v x y t ↦ pdx u x y t + pdy v x y t := (rfl)

/-- Evaluation of `divVec2D`. -/
@[simp] theorem divVec2D_apply (u v : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    divVec2D u v x y t = pdx u x y t + pdy v x y t := (rfl)

/-- Planar velocity gradient tensor $(\nabla \mathbf{u})_{ij} = \partial_i u_j$. -/
def velGradMat (u v : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    match i, j with
    | 0, 0 => pdx u x y t
    | 0, 1 => pdx v x y t
    | 1, 0 => pdy u x y t
    | 1, 1 => pdy v x y t

/-- Definitional unfolding of `velGradMat`. -/
theorem velGradMat_def :
    velGradMat = fun u v x y t ↦
      Matrix.of fun i j : Fin 2 ↦
        match i, j with
        | 0, 0 => pdx u x y t
        | 0, 1 => pdx v x y t
        | 1, 0 => pdy u x y t
        | 1, 1 => pdy v x y t := (rfl)

/-- Component evaluation of `velGradMat`. -/
@[simp] theorem velGradMat_apply (u v : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) (i j : Fin 2) :
    velGradMat u v x y t i j =
      match i, j with
      | 0, 0 => pdx u x y t
      | 0, 1 => pdx v x y t
      | 1, 0 => pdy u x y t
      | 1, 1 => pdy v x y t := (rfl)

/-- Row-wise divergence $(\nabla \cdot \mathsf{A})_i = \partial_x A_{i0} + \partial_y A_{i1}$. -/
def matDivVec2D (A : ℝ → ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ) (x y t : ℝ) (i : Fin 2) : ℝ :=
  pdx (fun x' y' t' ↦ A x' y' t' i 0) x y t + pdy (fun x' y' t' ↦ A x' y' t' i 1) x y t

/-- Definitional unfolding of `matDivVec2D`. -/
theorem matDivVec2D_def :
    matDivVec2D = fun A x y t i ↦
      pdx (fun x' y' t' ↦ A x' y' t' i 0) x y t +
        pdy (fun x' y' t' ↦ A x' y' t' i 1) x y t := (rfl)

/-- Evaluation of `matDivVec2D`. -/
@[simp] theorem matDivVec2D_apply (A : ℝ → ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (x y t : ℝ) (i : Fin 2) :
    matDivVec2D A x y t i =
      pdx (fun x' y' t' ↦ A x' y' t' i 0) x y t +
        pdy (fun x' y' t' ↦ A x' y' t' i 1) x y t := (rfl)

/-- Material derivative $\partial_t \mathsf{A} + (\mathbf{u} \cdot \nabla)\mathsf{A}$. -/
def matDeriv2D (u v : ℝ → ℝ → ℝ → ℝ) (A : ℝ → ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (x y t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    pdt (fun x' y' t' ↦ A x' y' t' i j) x y t +
      adv2D u v (fun x' y' t' ↦ A x' y' t' i j) x y t

/-- Definitional unfolding of `matDeriv2D`. -/
theorem matDeriv2D_def :
    matDeriv2D = fun u v A x y t ↦
      Matrix.of fun i j ↦
        pdt (fun x' y' t' ↦ A x' y' t' i j) x y t +
          adv2D u v (fun x' y' t' ↦ A x' y' t' i j) x y t := (rfl)

/-- Component evaluation of `matDeriv2D`. -/
@[simp] theorem matDeriv2D_apply (u v : ℝ → ℝ → ℝ → ℝ)
    (A : ℝ → ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ) (x y t : ℝ) (i j : Fin 2) :
    matDeriv2D u v A x y t i j =
      pdt (fun x' y' t' ↦ A x' y' t' i j) x y t +
        adv2D u v (fun x' y' t' ↦ A x' y' t' i j) x y t := (rfl)

/-- Upper-convected time derivative
$\partial_t \mathsf{A} + \mathbf{u}\cdot\nabla \mathsf{A} - (\nabla \mathbf{u})^{\mathsf{T}}
\mathsf{A} - \mathsf{A} \nabla \mathbf{u}$ appearing on the left-hand side of the Oldroyd-B
constitutive equation. -/
def upperConvectedLHS (u v : ℝ → ℝ → ℝ → ℝ) (A : ℝ → ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (x y t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  matDeriv2D u v A x y t - (velGradMat u v x y t)ᵀ * A x y t -
    A x y t * velGradMat u v x y t

/-- Definitional unfolding of `upperConvectedLHS`. -/
theorem upperConvectedLHS_def :
    upperConvectedLHS = fun u v A x y t ↦
      matDeriv2D u v A x y t - (velGradMat u v x y t)ᵀ * A x y t -
        A x y t * velGradMat u v x y t := (rfl)

/-- Evaluation of `upperConvectedLHS`. -/
@[simp] theorem upperConvectedLHS_apply (u v : ℝ → ℝ → ℝ → ℝ)
    (A : ℝ → ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ) (x y t : ℝ) :
    upperConvectedLHS u v A x y t =
      matDeriv2D u v A x y t - (velGradMat u v x y t)ᵀ * A x y t -
        A x y t * velGradMat u v x y t := (rfl)

/-- Full 2D dimensionless governing PDE system for an incompressible Oldroyd-B binary
electrolyte on a spacetime region `Ω`:
incompressibility, Stokes--Oldroyd-B momentum with electric body force, Nernst--Planck
cation and anion transport, Poisson equation, and Oldroyd-B conformation evolution. -/
def IsElectroconvectionSolution (Ω : Set (ℝ × ℝ × ℝ)) (β Wi RaE Pe V ε : ℝ)
    (u v p cPos cNeg phi : ℝ → ℝ → ℝ → ℝ)
    (A : ℝ → ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  ∀ q ∈ Ω,
    let x := q.1
    let y := q.2.1
    let t := q.2.2
    (A x y t).IsSymm ∧
    divVec2D u v x y t = 0 ∧
    0 = -pdx p x y t + β * lap2D u x y t + ((1 - β) / Wi) * matDivVec2D A x y t 0 +
      (RaE / Pe) * lap2D phi x y t * pdx phi x y t ∧
    0 = -pdy p x y t + β * lap2D v x y t + ((1 - β) / Wi) * matDivVec2D A x y t 1 +
      (RaE / Pe) * lap2D phi x y t * pdy phi x y t ∧
    pdt cPos x y t + adv2D u v cPos x y t =
      (1 / Pe) * (V * (gradDot2D cPos phi x y t + cPos x y t * lap2D phi x y t) +
        lap2D cPos x y t) ∧
    pdt cNeg x y t + adv2D u v cNeg x y t =
      -(1 / Pe) * (V * (gradDot2D cNeg phi x y t + cNeg x y t * lap2D phi x y t) -
        lap2D cNeg x y t) ∧
    -2 * ε ^ 2 * V * lap2D phi x y t = cPos x y t - cNeg x y t ∧
    upperConvectedLHS u v A x y t = -(1 / Wi) • (A x y t - (1 : Matrix (Fin 2) (Fin 2) ℝ))

/-- Characterization of `IsElectroconvectionSolution`. -/
theorem isElectroconvectionSolution_iff (Ω : Set (ℝ × ℝ × ℝ)) (β Wi RaE Pe V ε : ℝ)
    (u v p cPos cNeg phi : ℝ → ℝ → ℝ → ℝ)
    (A : ℝ → ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ) :
    IsElectroconvectionSolution Ω β Wi RaE Pe V ε u v p cPos cNeg phi A ↔
      ∀ q ∈ Ω,
        let x := q.1
        let y := q.2.1
        let t := q.2.2
        (A x y t).IsSymm ∧
        divVec2D u v x y t = 0 ∧
        0 = -pdx p x y t + β * lap2D u x y t + ((1 - β) / Wi) * matDivVec2D A x y t 0 +
          (RaE / Pe) * lap2D phi x y t * pdx phi x y t ∧
        0 = -pdy p x y t + β * lap2D v x y t + ((1 - β) / Wi) * matDivVec2D A x y t 1 +
          (RaE / Pe) * lap2D phi x y t * pdy phi x y t ∧
        pdt cPos x y t + adv2D u v cPos x y t =
          (1 / Pe) * (V * (gradDot2D cPos phi x y t + cPos x y t * lap2D phi x y t) +
            lap2D cPos x y t) ∧
        pdt cNeg x y t + adv2D u v cNeg x y t =
          -(1 / Pe) * (V * (gradDot2D cNeg phi x y t + cNeg x y t * lap2D phi x y t) -
            lap2D cNeg x y t) ∧
        -2 * ε ^ 2 * V * lap2D phi x y t = cPos x y t - cNeg x y t ∧
        upperConvectedLHS u v A x y t =
          -(1 / Wi) • (A x y t - (1 : Matrix (Fin 2) (Fin 2) ℝ)) :=
  Iff.rfl

/-! ### 2. Steady 1D Base State and Poiseuille Oldroyd-B Formulas -/

/-- Base Poiseuille channel velocity profile $\bar{U}(y) = y(2 - y)$ on $y \in [0, 2]$. -/
def poiseuilleBaseVel (y : ℝ) : ℝ := y * (2 - y)

/-- Definitional unfolding of `poiseuilleBaseVel`. -/
theorem poiseuilleBaseVel_def : poiseuilleBaseVel = fun y ↦ y * (2 - y) := (rfl)

/-- Evaluation of `poiseuilleBaseVel`. -/
@[simp] theorem poiseuilleBaseVel_apply (y : ℝ) : poiseuilleBaseVel y = y * (2 - y) := (rfl)

/-- Base Poiseuille shear rate $g(y) = D\bar{U}(y) = 2 - 2y$. -/
def poiseuilleBaseShear (y : ℝ) : ℝ := 2 - 2 * y

/-- Definitional unfolding of `poiseuilleBaseShear`. -/
theorem poiseuilleBaseShear_def : poiseuilleBaseShear = fun y ↦ 2 - 2 * y := (rfl)

/-- Evaluation of `poiseuilleBaseShear`. -/
@[simp] theorem poiseuilleBaseShear_apply (y : ℝ) : poiseuilleBaseShear y = 2 - 2 * y := (rfl)

/-- Base streamwise conformation component $\bar{A}_{xx}(y) = 2[(2 - 2y) Wi]^2 + 1$. -/
def baseAxx (Wi y : ℝ) : ℝ := 2 * ((2 - 2 * y) * Wi) ^ 2 + 1

/-- Definitional unfolding of `baseAxx`. -/
theorem baseAxx_def : baseAxx = fun Wi y ↦ 2 * ((2 - 2 * y) * Wi) ^ 2 + 1 := (rfl)

/-- Evaluation of `baseAxx`. -/
@[simp] theorem baseAxx_apply (Wi y : ℝ) :
    baseAxx Wi y = 2 * ((2 - 2 * y) * Wi) ^ 2 + 1 := (rfl)

/-- Base shear conformation component $\bar{A}_{xy}(y) = (2 - 2y) Wi$. -/
def baseAxy (Wi y : ℝ) : ℝ := (2 - 2 * y) * Wi

/-- Definitional unfolding of `baseAxy`. -/
theorem baseAxy_def : baseAxy = fun Wi y ↦ (2 - 2 * y) * Wi := (rfl)

/-- Evaluation of `baseAxy`. -/
@[simp] theorem baseAxy_apply (Wi y : ℝ) : baseAxy Wi y = (2 - 2 * y) * Wi := (rfl)

/-- Base wall-normal conformation component $\bar{A}_{yy}(y) = 1$. -/
def baseAyy (_Wi _y : ℝ) : ℝ := 1

/-- Definitional unfolding of `baseAyy`. -/
theorem baseAyy_def : baseAyy = fun _ _ : ℝ ↦ (1 : ℝ) := (rfl)

/-- Evaluation of `baseAyy`. -/
@[simp] theorem baseAyy_apply (Wi y : ℝ) : baseAyy Wi y = 1 := (rfl)

/-- Base Oldroyd-B conformation tensor matrix $\bar{\mathsf{A}}(y)$. -/
def baseConformation (Wi y : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    match i, j with
    | 0, 0 => baseAxx Wi y
    | 0, 1 => baseAxy Wi y
    | 1, 0 => baseAxy Wi y
    | 1, 1 => baseAyy Wi y

/-- Definitional unfolding of `baseConformation`. -/
theorem baseConformation_def :
    baseConformation = fun Wi y ↦
      Matrix.of fun i j : Fin 2 ↦
        match i, j with
        | 0, 0 => baseAxx Wi y
        | 0, 1 => baseAxy Wi y
        | 1, 0 => baseAxy Wi y
        | 1, 1 => baseAyy Wi y := (rfl)

/-- Component evaluation of `baseConformation`. -/
@[simp] theorem baseConformation_apply (Wi y : ℝ) (i j : Fin 2) :
    baseConformation Wi y i j =
      match i, j with
      | 0, 0 => baseAxx Wi y
      | 0, 1 => baseAxy Wi y
      | 1, 0 => baseAxy Wi y
      | 1, 1 => baseAyy Wi y := (rfl)

/-- Symmetry of the analytical Poiseuille base conformation tensor. -/
theorem isSymm_baseConformation (Wi y : ℝ) : (baseConformation Wi y).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Base pressure $\bar{p}(x, y) = -2 x + \frac{Ra_E}{2 Pe} (\bar{\phi}'(y))^2$ balancing the
Poiseuille viscous/polymeric shear drag and wall-normal Maxwell stress. -/
def basePressure (RaE Pe : ℝ) (phiBar : ℝ → ℝ) (x y : ℝ) : ℝ :=
  -2 * x + (RaE / (2 * Pe)) * (deriv phiBar y) ^ 2

/-- Definitional unfolding of `basePressure`. -/
theorem basePressure_def :
    basePressure = fun RaE Pe phiBar x y ↦
      -2 * x + (RaE / (2 * Pe)) * (deriv phiBar y) ^ 2 := (rfl)

/-- Evaluation of `basePressure`. -/
@[simp] theorem basePressure_apply (RaE Pe : ℝ) (phiBar : ℝ → ℝ) (x y : ℝ) :
    basePressure RaE Pe phiBar x y = -2 * x + (RaE / (2 * Pe)) * (deriv phiBar y) ^ 2 := (rfl)

/-- Steady 1D Nernst--Planck--Poisson base state on `[0, 2]` with membrane concentrations and
potential boundary values $\bar{c}_+(0)=\bar{c}_+(2)=2.5$, $\int_0^2 \bar{c}_-\,dy = 2$,
$\bar{\phi}(0)=0$, and $\bar{\phi}(2)=1$. -/
def IsSteadyBaseElectrolyteOn (V ε : ℝ) (cPosBar cNegBar phiBar : ℝ → ℝ) : Prop :=
  Differentiable ℝ cPosBar ∧ Differentiable ℝ (deriv cPosBar) ∧
  Differentiable ℝ cNegBar ∧ Differentiable ℝ (deriv cNegBar) ∧
  Differentiable ℝ phiBar ∧ Differentiable ℝ (deriv phiBar) ∧
  cPosBar 0 = 2.5 ∧ cPosBar 2 = 2.5 ∧
  (∫ y in (0 : ℝ)..2, cNegBar y) = 2 ∧
  phiBar 0 = 0 ∧ phiBar 2 = 1 ∧
  ∀ y ∈ Icc (0 : ℝ) 2,
    deriv (deriv cPosBar) y +
      V * (deriv cPosBar y * deriv phiBar y + cPosBar y * deriv (deriv phiBar) y) = 0 ∧
    deriv (deriv cNegBar) y -
      V * (deriv cNegBar y * deriv phiBar y + cNegBar y * deriv (deriv phiBar) y) = 0 ∧
    -2 * ε ^ 2 * V * deriv (deriv phiBar) y = cPosBar y - cNegBar y

/-- Characterization of `IsSteadyBaseElectrolyteOn`. -/
theorem isSteadyBaseElectrolyteOn_iff (V ε : ℝ) (cPosBar cNegBar phiBar : ℝ → ℝ) :
    IsSteadyBaseElectrolyteOn V ε cPosBar cNegBar phiBar ↔
      Differentiable ℝ cPosBar ∧ Differentiable ℝ (deriv cPosBar) ∧
      Differentiable ℝ cNegBar ∧ Differentiable ℝ (deriv cNegBar) ∧
      Differentiable ℝ phiBar ∧ Differentiable ℝ (deriv phiBar) ∧
      cPosBar 0 = 2.5 ∧ cPosBar 2 = 2.5 ∧
      (∫ y in (0 : ℝ)..2, cNegBar y) = 2 ∧
      phiBar 0 = 0 ∧ phiBar 2 = 1 ∧
      ∀ y ∈ Icc (0 : ℝ) 2,
        deriv (deriv cPosBar) y +
          V * (deriv cPosBar y * deriv phiBar y + cPosBar y * deriv (deriv phiBar) y) = 0 ∧
        deriv (deriv cNegBar) y -
          V * (deriv cNegBar y * deriv phiBar y + cNegBar y * deriv (deriv phiBar) y) = 0 ∧
        -2 * ε ^ 2 * V * deriv (deriv phiBar) y = cPosBar y - cNegBar y :=
  Iff.rfl

/-! ### 3. Linearized Normal-Mode Perturbation System and Work Primitives -/

/-- Perturbation shear rate $\hat{\gamma} = D\hat{u} + ik\hat{v} = 2\hat{E}_{xy}$. -/
def shearRate (k : ℝ) (uHat vHat : ℝ → ℂ) (y : ℝ) : ℂ :=
  deriv uHat y + Complex.I * (k : ℂ) * vHat y

/-- Definitional unfolding of `shearRate`. -/
theorem shearRate_def :
    shearRate = fun (k : ℝ) uHat vHat y ↦ deriv uHat y + Complex.I * (k : ℂ) * vHat y := (rfl)

/-- Evaluation of `shearRate`. -/
@[simp] theorem shearRate_apply (k : ℝ) (uHat vHat : ℝ → ℂ) (y : ℝ) :
    shearRate k uHat vHat y = deriv uHat y + Complex.I * (k : ℂ) * vHat y := (rfl)

/-- Streamwise perturbation solvent stress $\hat{\tau}_{\mathrm{sol},xx} = 2\beta i k \hat{u}$. -/
def solventStressXX (β k : ℝ) (uHat : ℝ → ℂ) (y : ℝ) : ℂ :=
  2 * (β : ℂ) * (Complex.I * (k : ℂ) * uHat y)

/-- Definitional unfolding of `solventStressXX`. -/
theorem solventStressXX_def :
    solventStressXX = fun (β k : ℝ) uHat y ↦
      2 * (β : ℂ) * (Complex.I * (k : ℂ) * uHat y) := (rfl)

/-- Evaluation of `solventStressXX`. -/
@[simp] theorem solventStressXX_apply (β k : ℝ) (uHat : ℝ → ℂ) (y : ℝ) :
    solventStressXX β k uHat y = 2 * (β : ℂ) * (Complex.I * (k : ℂ) * uHat y) := (rfl)

/-- Perturbation solvent shear stress $\hat{\tau}_{\mathrm{sol},xy} = \beta \hat{\gamma}$. -/
def solventStressXY (β k : ℝ) (uHat vHat : ℝ → ℂ) (y : ℝ) : ℂ :=
  (β : ℂ) * shearRate k uHat vHat y

/-- Definitional unfolding of `solventStressXY`. -/
theorem solventStressXY_def :
    solventStressXY = fun (β k : ℝ) uHat vHat y ↦
      (β : ℂ) * shearRate k uHat vHat y := (rfl)

/-- Evaluation of `solventStressXY`. -/
@[simp] theorem solventStressXY_apply (β k : ℝ) (uHat vHat : ℝ → ℂ) (y : ℝ) :
    solventStressXY β k uHat vHat y = (β : ℂ) * shearRate k uHat vHat y := (rfl)

/-- Wall-normal perturbation solvent stress $\hat{\tau}_{\mathrm{sol},yy} = 2\beta D\hat{v}$. -/
def solventStressYY (β : ℝ) (vHat : ℝ → ℂ) (y : ℝ) : ℂ :=
  2 * (β : ℂ) * deriv vHat y

/-- Definitional unfolding of `solventStressYY`. -/
theorem solventStressYY_def :
    solventStressYY = fun (β : ℝ) vHat y ↦ 2 * (β : ℂ) * deriv vHat y := (rfl)

/-- Evaluation of `solventStressYY`. -/
@[simp] theorem solventStressYY_apply (β : ℝ) (vHat : ℝ → ℂ) (y : ℝ) :
    solventStressYY β vHat y = 2 * (β : ℂ) * deriv vHat y := (rfl)

/-- Perturbation polymer stress component $\hat{\tau}_{p,\alpha\gamma} =
\frac{1 - \beta}{Wi} \hat{A}_{\alpha\gamma}$. -/
def polymerStressComp (β Wi : ℝ) (Acomp : ℂ) : ℂ :=
  (((1 - β) / Wi : ℝ) : ℂ) * Acomp

/-- Definitional unfolding of `polymerStressComp`. -/
theorem polymerStressComp_def :
    polymerStressComp = fun β Wi Acomp ↦ (((1 - β) / Wi : ℝ) : ℂ) * Acomp := (rfl)

/-- Evaluation of `polymerStressComp`. -/
@[simp] theorem polymerStressComp_apply (β Wi : ℝ) (Acomp : ℂ) :
    polymerStressComp β Wi Acomp = (((1 - β) / Wi : ℝ) : ℂ) * Acomp := (rfl)

/-- Streamwise linearized electric body force $\hat{f}_{e,x} =
\frac{Ra_E}{Pe} (D^2 \bar{\phi}) (i k \hat{\phi})$. -/
def linearizedElectricForceX (RaE Pe k : ℝ) (phiBar : ℝ → ℝ) (phiHat : ℝ → ℂ)
    (y : ℝ) : ℂ :=
  ((RaE / Pe : ℝ) : ℂ) *
    (((deriv (deriv phiBar) y : ℝ) : ℂ) * (Complex.I * (k : ℂ) * phiHat y))

/-- Definitional unfolding of `linearizedElectricForceX`. -/
theorem linearizedElectricForceX_def :
    linearizedElectricForceX = fun (RaE Pe k : ℝ) (phiBar : ℝ → ℝ) phiHat y ↦
      ((RaE / Pe : ℝ) : ℂ) *
        (((deriv (deriv phiBar) y : ℝ) : ℂ) * (Complex.I * (k : ℂ) * phiHat y)) := (rfl)

/-- Evaluation of `linearizedElectricForceX`. -/
@[simp] theorem linearizedElectricForceX_apply (RaE Pe k : ℝ) (phiBar : ℝ → ℝ)
    (phiHat : ℝ → ℂ) (y : ℝ) :
    linearizedElectricForceX RaE Pe k phiBar phiHat y =
      ((RaE / Pe : ℝ) : ℂ) *
        (((deriv (deriv phiBar) y : ℝ) : ℂ) * (Complex.I * (k : ℂ) * phiHat y)) := (rfl)

/-- Wall-normal linearized electric body force
$\hat{f}_{e,y} = \frac{Ra_E}{Pe}[(D^2\bar{\phi})D\hat{\phi} +
(D^2 - k^2)\hat{\phi}\, D\bar{\phi}]$. -/
def linearizedElectricForceY (RaE Pe k : ℝ) (phiBar : ℝ → ℝ) (phiHat : ℝ → ℂ)
    (y : ℝ) : ℂ :=
  ((RaE / Pe : ℝ) : ℂ) *
    (((deriv (deriv phiBar) y : ℝ) : ℂ) * deriv phiHat y +
      (deriv (deriv phiHat) y - (k : ℂ) ^ 2 * phiHat y) * ((deriv phiBar y : ℝ) : ℂ))

/-- Definitional unfolding of `linearizedElectricForceY`. -/
theorem linearizedElectricForceY_def :
    linearizedElectricForceY = fun (RaE Pe k : ℝ) (phiBar : ℝ → ℝ) phiHat y ↦
      ((RaE / Pe : ℝ) : ℂ) *
        (((deriv (deriv phiBar) y : ℝ) : ℂ) * deriv phiHat y +
          (deriv (deriv phiHat) y - (k : ℂ) ^ 2 * phiHat y) *
            ((deriv phiBar y : ℝ) : ℂ)) := (rfl)

/-- Evaluation of `linearizedElectricForceY`. -/
@[simp] theorem linearizedElectricForceY_apply (RaE Pe k : ℝ) (phiBar : ℝ → ℝ)
    (phiHat : ℝ → ℂ) (y : ℝ) :
    linearizedElectricForceY RaE Pe k phiBar phiHat y =
      ((RaE / Pe : ℝ) : ℂ) *
        (((deriv (deriv phiBar) y : ℝ) : ℂ) * deriv phiHat y +
          (deriv (deriv phiHat) y - (k : ℂ) ^ 2 * phiHat y) *
            ((deriv phiBar y : ℝ) : ℂ)) := (rfl)

/-- Perturbation continuity equation $i k \hat{u} + D\hat{v} = 0$ on `[y₁, y₂]`. -/
def IsDivergenceFreeModeOn (y₁ y₂ k : ℝ) (uHat vHat : ℝ → ℂ) : Prop :=
  ∀ y ∈ Icc y₁ y₂, Complex.I * (k : ℂ) * uHat y + deriv vHat y = 0

/-- Characterization of `IsDivergenceFreeModeOn`. -/
@[simp] theorem isDivergenceFreeModeOn_iff (y₁ y₂ k : ℝ) (uHat vHat : ℝ → ℂ) :
    IsDivergenceFreeModeOn y₁ y₂ k uHat vHat ↔
      ∀ y ∈ Icc y₁ y₂, Complex.I * (k : ℂ) * uHat y + deriv vHat y = 0 :=
  Iff.rfl

/-- Fourier-transformed linearized momentum equation on `[y₁, y₂]` in primitive stress form:
$0 = -\nabla_k \hat{p} + \nabla_k \cdot \hat{\boldsymbol{\tau}}_{\mathrm{sol}} +
\nabla_k \cdot \hat{\boldsymbol{\tau}}_p + \hat{\boldsymbol{f}}_e$. -/
def SatisfiesLinearizedMomentumOn (y₁ y₂ β Wi k Pe RaE : ℝ) (phiBar : ℝ → ℝ)
    (uHat vHat pHat phiHat AxxHat AxyHat AyyHat : ℝ → ℂ) : Prop :=
  ∀ y ∈ Icc y₁ y₂,
    0 = -(Complex.I * (k : ℂ) * pHat y) +
        (Complex.I * (k : ℂ) * solventStressXX β k uHat y +
          deriv (solventStressXY β k uHat vHat) y) +
        (Complex.I * (k : ℂ) * polymerStressComp β Wi (AxxHat y) +
          deriv (fun s ↦ polymerStressComp β Wi (AxyHat s)) y) +
        linearizedElectricForceX RaE Pe k phiBar phiHat y ∧
    0 = -deriv pHat y +
        (Complex.I * (k : ℂ) * solventStressXY β k uHat vHat y +
          deriv (solventStressYY β vHat) y) +
        (Complex.I * (k : ℂ) * polymerStressComp β Wi (AxyHat y) +
          deriv (fun s ↦ polymerStressComp β Wi (AyyHat s)) y) +
        linearizedElectricForceY RaE Pe k phiBar phiHat y

/-- Characterization of `SatisfiesLinearizedMomentumOn`. -/
theorem satisfiesLinearizedMomentumOn_iff (y₁ y₂ β Wi k Pe RaE : ℝ) (phiBar : ℝ → ℝ)
    (uHat vHat pHat phiHat AxxHat AxyHat AyyHat : ℝ → ℂ) :
    SatisfiesLinearizedMomentumOn y₁ y₂ β Wi k Pe RaE phiBar
        uHat vHat pHat phiHat AxxHat AxyHat AyyHat ↔
      ∀ y ∈ Icc y₁ y₂,
        0 = -(Complex.I * (k : ℂ) * pHat y) +
            (Complex.I * (k : ℂ) * solventStressXX β k uHat y +
              deriv (solventStressXY β k uHat vHat) y) +
            (Complex.I * (k : ℂ) * polymerStressComp β Wi (AxxHat y) +
              deriv (fun s ↦ polymerStressComp β Wi (AxyHat s)) y) +
            linearizedElectricForceX RaE Pe k phiBar phiHat y ∧
        0 = -deriv pHat y +
            (Complex.I * (k : ℂ) * solventStressXY β k uHat vHat y +
              deriv (solventStressYY β vHat) y) +
            (Complex.I * (k : ℂ) * polymerStressComp β Wi (AxyHat y) +
              deriv (fun s ↦ polymerStressComp β Wi (AyyHat s)) y) +
            linearizedElectricForceY RaE Pe k phiBar phiHat y :=
  Iff.rfl

/-- Linearized Oldroyd-B conformation system on `[y₁, y₂]` in componentwise velocity-gradient
form: $\Lambda \hat{A}_{xx}$, $\Lambda \hat{A}_{xy}$, and $\Lambda \hat{A}_{yy}$. -/
def SatisfiesLinearizedConformationOn (y₁ y₂ Wi k : ℝ) (σ : ℂ)
    (Ubar AxxBar AxyBar AyyBar : ℝ → ℝ) (uHat vHat AxxHat AxyHat AyyHat : ℝ → ℂ) : Prop :=
  ∀ y ∈ Icc y₁ y₂,
    let lam := σ + Complex.I * (k : ℂ) * (Ubar y : ℂ) + ((Wi⁻¹ : ℝ) : ℂ)
    lam * AxxHat y =
      2 * ((deriv Ubar y : ℝ) : ℂ) * AxyHat y + 2 * (AxyBar y : ℂ) * deriv uHat y -
        2 * (AxxBar y : ℂ) * deriv vHat y - vHat y * ((deriv AxxBar y : ℝ) : ℂ) ∧
    lam * AxyHat y =
      ((deriv Ubar y : ℝ) : ℂ) * AyyHat y + (AyyBar y : ℂ) * deriv uHat y -
        vHat y * ((deriv AxyBar y : ℝ) : ℂ) + (AxxBar y : ℂ) * (Complex.I * (k : ℂ) * vHat y) ∧
    lam * AyyHat y =
      2 * (AxyBar y : ℂ) * (Complex.I * (k : ℂ) * vHat y) +
        2 * (AyyBar y : ℂ) * deriv vHat y

/-- Characterization of `SatisfiesLinearizedConformationOn`. -/
theorem satisfiesLinearizedConformationOn_iff (y₁ y₂ Wi k : ℝ) (σ : ℂ)
    (Ubar AxxBar AxyBar AyyBar : ℝ → ℝ) (uHat vHat AxxHat AxyHat AyyHat : ℝ → ℂ) :
    SatisfiesLinearizedConformationOn y₁ y₂ Wi k σ Ubar AxxBar AxyBar AyyBar
        uHat vHat AxxHat AxyHat AyyHat ↔
      ∀ y ∈ Icc y₁ y₂,
        let lam := σ + Complex.I * (k : ℂ) * (Ubar y : ℂ) + ((Wi⁻¹ : ℝ) : ℂ)
        lam * AxxHat y =
          2 * ((deriv Ubar y : ℝ) : ℂ) * AxyHat y + 2 * (AxyBar y : ℂ) * deriv uHat y -
            2 * (AxxBar y : ℂ) * deriv vHat y - vHat y * ((deriv AxxBar y : ℝ) : ℂ) ∧
        lam * AxyHat y =
          ((deriv Ubar y : ℝ) : ℂ) * AyyHat y + (AyyBar y : ℂ) * deriv uHat y -
            vHat y * ((deriv AxyBar y : ℝ) : ℂ) +
            (AxxBar y : ℂ) * (Complex.I * (k : ℂ) * vHat y) ∧
        lam * AyyHat y =
          2 * (AxyBar y : ℂ) * (Complex.I * (k : ℂ) * vHat y) +
            2 * (AyyBar y : ℂ) * deriv vHat y :=
  Iff.rfl

/-- Eliminated-$\hat{u}$ linearized conformation equations written in terms of $\hat{v}$ and its
wall-normal derivatives, matching the Methods formulation for $k \neq 0$. -/
def SatisfiesEliminatedConformationOn (y₁ y₂ Wi k : ℝ) (σ : ℂ)
    (Ubar AxxBar AxyBar AyyBar : ℝ → ℝ) (vHat AxxHat AxyHat AyyHat : ℝ → ℂ) : Prop :=
  ∀ y ∈ Icc y₁ y₂,
    let lam := σ + Complex.I * (k : ℂ) * (Ubar y : ℂ) + ((Wi⁻¹ : ℝ) : ℂ)
    σ * AxxHat y =
      -(Complex.I * (k : ℂ) * (Ubar y : ℂ) + ((Wi⁻¹ : ℝ) : ℂ)) * AxxHat y +
        2 * ((deriv Ubar y : ℝ) : ℂ) * AxyHat y +
        (2 * (AxyBar y : ℂ) * (Complex.I / (k : ℂ)) * deriv (deriv vHat) y -
          2 * (AxxBar y : ℂ) * deriv vHat y - ((deriv AxxBar y : ℝ) : ℂ) * vHat y) ∧
    σ * AxyHat y =
      -(Complex.I * (k : ℂ) * (Ubar y : ℂ) + ((Wi⁻¹ : ℝ) : ℂ)) * AxyHat y +
        ((deriv Ubar y : ℝ) : ℂ) * AyyHat y +
        ((AyyBar y : ℂ) * (Complex.I / (k : ℂ)) * deriv (deriv vHat) y -
          ((deriv AxyBar y : ℝ) : ℂ) * vHat y +
          Complex.I * (k : ℂ) * (AxxBar y : ℂ) * vHat y) ∧
    σ * AyyHat y =
      -(Complex.I * (k : ℂ) * (Ubar y : ℂ) + ((Wi⁻¹ : ℝ) : ℂ)) * AyyHat y +
        2 * (Complex.I * (k : ℂ) * (AxyBar y : ℂ) * vHat y +
          (AyyBar y : ℂ) * deriv vHat y) ∧
    lam = σ + Complex.I * (k : ℂ) * (Ubar y : ℂ) + ((Wi⁻¹ : ℝ) : ℂ)

/-- Characterization of `SatisfiesEliminatedConformationOn`. -/
theorem satisfiesEliminatedConformationOn_iff (y₁ y₂ Wi k : ℝ) (σ : ℂ)
    (Ubar AxxBar AxyBar AyyBar : ℝ → ℝ) (vHat AxxHat AxyHat AyyHat : ℝ → ℂ) :
    SatisfiesEliminatedConformationOn y₁ y₂ Wi k σ Ubar AxxBar AxyBar AyyBar
        vHat AxxHat AxyHat AyyHat ↔
      ∀ y ∈ Icc y₁ y₂,
        let lam := σ + Complex.I * (k : ℂ) * (Ubar y : ℂ) + ((Wi⁻¹ : ℝ) : ℂ)
        σ * AxxHat y =
          -(Complex.I * (k : ℂ) * (Ubar y : ℂ) + ((Wi⁻¹ : ℝ) : ℂ)) * AxxHat y +
            2 * ((deriv Ubar y : ℝ) : ℂ) * AxyHat y +
            (2 * (AxyBar y : ℂ) * (Complex.I / (k : ℂ)) * deriv (deriv vHat) y -
              2 * (AxxBar y : ℂ) * deriv vHat y - ((deriv AxxBar y : ℝ) : ℂ) * vHat y) ∧
        σ * AxyHat y =
          -(Complex.I * (k : ℂ) * (Ubar y : ℂ) + ((Wi⁻¹ : ℝ) : ℂ)) * AxyHat y +
            ((deriv Ubar y : ℝ) : ℂ) * AyyHat y +
            ((AyyBar y : ℂ) * (Complex.I / (k : ℂ)) * deriv (deriv vHat) y -
              ((deriv AxyBar y : ℝ) : ℂ) * vHat y +
              Complex.I * (k : ℂ) * (AxxBar y : ℂ) * vHat y) ∧
        σ * AyyHat y =
          -(Complex.I * (k : ℂ) * (Ubar y : ℂ) + ((Wi⁻¹ : ℝ) : ℂ)) * AyyHat y +
            2 * (Complex.I * (k : ℂ) * (AxyBar y : ℂ) * vHat y +
              (AyyBar y : ℂ) * deriv vHat y) ∧
        lam = σ + Complex.I * (k : ℂ) * (Ubar y : ℂ) + ((Wi⁻¹ : ℝ) : ℂ) :=
  Iff.rfl

/-- Perturbation anion flux $\hat{J}_- = D\hat{c}_- - V(\bar{c}_- D\hat{\phi} +
\hat{c}_- D\bar{\phi})$ consistent with the Nernst--Planck anion transport equation. -/
def perturbationAnionFlux (V : ℝ) (cNegBar phiBar : ℝ → ℝ) (cNegHat phiHat : ℝ → ℂ)
    (y : ℝ) : ℂ :=
  deriv cNegHat y -
    (V : ℂ) * ((cNegBar y : ℂ) * deriv phiHat y + cNegHat y * ((deriv phiBar y : ℝ) : ℂ))

/-- Definitional unfolding of `perturbationAnionFlux`. -/
theorem perturbationAnionFlux_def :
    perturbationAnionFlux = fun (V : ℝ) (cNegBar phiBar : ℝ → ℝ) cNegHat phiHat y ↦
      deriv cNegHat y -
        (V : ℂ) *
          ((cNegBar y : ℂ) * deriv phiHat y + cNegHat y * ((deriv phiBar y : ℝ) : ℂ)) := (rfl)

/-- Evaluation of `perturbationAnionFlux`. -/
@[simp] theorem perturbationAnionFlux_apply (V : ℝ) (cNegBar phiBar : ℝ → ℝ)
    (cNegHat phiHat : ℝ → ℂ) (y : ℝ) :
    perturbationAnionFlux V cNegBar phiBar cNegHat phiHat y =
      deriv cNegHat y -
        (V : ℂ) *
          ((cNegBar y : ℂ) * deriv phiHat y + cNegHat y * ((deriv phiBar y : ℝ) : ℂ)) := (rfl)

/-- Printed expression $\hat{J}_-^{\mathrm{printed}} = D\hat{c}_- - (\bar{c}_- D\hat{\phi} +
\hat{c}_- D\bar{\phi})$ omitting the factor $V$ in the source boundary-condition display. -/
def perturbationAnionFluxPrinted (cNegBar phiBar : ℝ → ℝ) (cNegHat phiHat : ℝ → ℂ)
    (y : ℝ) : ℂ :=
  deriv cNegHat y -
    ((cNegBar y : ℂ) * deriv phiHat y + cNegHat y * ((deriv phiBar y : ℝ) : ℂ))

/-- Definitional unfolding of `perturbationAnionFluxPrinted`. -/
theorem perturbationAnionFluxPrinted_def :
    perturbationAnionFluxPrinted = fun (cNegBar phiBar : ℝ → ℝ) cNegHat phiHat y ↦
      deriv cNegHat y -
        ((cNegBar y : ℂ) * deriv phiHat y + cNegHat y * ((deriv phiBar y : ℝ) : ℂ)) := (rfl)

/-- Evaluation of `perturbationAnionFluxPrinted`. -/
@[simp] theorem perturbationAnionFluxPrinted_apply (cNegBar phiBar : ℝ → ℝ)
    (cNegHat phiHat : ℝ → ℂ) (y : ℝ) :
    perturbationAnionFluxPrinted cNegBar phiBar cNegHat phiHat y =
      deriv cNegHat y -
        ((cNegBar y : ℂ) * deriv phiHat y + cNegHat y * ((deriv phiBar y : ℝ) : ℂ)) := (rfl)

/-- Full linearized generalized eigenvalue system on `[0, 2]` (Poisson, fourth-order momentum,
cation/anion Nernst--Planck, conformation equations, and wall boundary conditions). -/
def SatisfiesLinearizedEigenproblemOn (β Wi k Pe RaE V ε : ℝ) (σ : ℂ)
    (Ubar AxxBar AxyBar AyyBar cPosBar cNegBar phiBar : ℝ → ℝ)
    (vHat phiHat cPosHat cNegHat AxxHat AxyHat AyyHat : ℝ → ℂ) : Prop :=
  (∀ y ∈ Icc (0 : ℝ) 2,
    -2 * (ε : ℂ) ^ 2 * (V : ℂ) * (deriv (deriv phiHat) y - (k : ℂ) ^ 2 * phiHat y) =
      cPosHat y - cNegHat y ∧
    (β : ℂ) * (deriv (deriv (deriv (deriv vHat))) y - 2 * (k : ℂ) ^ 2 * deriv (deriv vHat) y +
        (k : ℂ) ^ 4 * vHat y) +
      (((1 - β) / Wi : ℝ) : ℂ) *
        ((k : ℂ) ^ 2 * deriv AxxHat y -
          Complex.I * (k : ℂ) * (deriv (deriv AxyHat) y + (k : ℂ) ^ 2 * AxyHat y) -
          (k : ℂ) ^ 2 * deriv AyyHat y) =
      (k : ℂ) ^ 2 * ((RaE / Pe : ℝ) : ℂ) * (deriv (deriv phiHat) y - (k : ℂ) ^ 2 * phiHat y) *
          ((deriv phiBar y : ℝ) : ℂ) -
        (k : ℂ) ^ 2 * ((RaE / Pe : ℝ) : ℂ) * phiHat y *
          ((deriv (deriv (deriv phiBar)) y : ℝ) : ℂ) ∧
    σ * cPosHat y + Complex.I * (k : ℂ) * (Ubar y : ℂ) * cPosHat y +
        vHat y * ((deriv cPosBar y : ℝ) : ℂ) =
      ((Pe⁻¹ : ℝ) : ℂ) * (deriv (deriv cPosHat) y - (k : ℂ) ^ 2 * cPosHat y -
        (k : ℂ) ^ 2 * (V : ℂ) * (cPosBar y : ℂ) * phiHat y +
        (V : ℂ) * deriv (fun s ↦ (cPosBar s : ℂ) * deriv phiHat s +
          cPosHat s * ((deriv phiBar s : ℝ) : ℂ)) y) ∧
    σ * cNegHat y + Complex.I * (k : ℂ) * (Ubar y : ℂ) * cNegHat y +
        vHat y * ((deriv cNegBar y : ℝ) : ℂ) =
      ((Pe⁻¹ : ℝ) : ℂ) * (deriv (deriv cNegHat) y - (k : ℂ) ^ 2 * cNegHat y +
        (k : ℂ) ^ 2 * (V : ℂ) * (cNegBar y : ℂ) * phiHat y -
        (V : ℂ) * deriv (fun s ↦ (cNegBar s : ℂ) * deriv phiHat s +
          cNegHat s * ((deriv phiBar s : ℝ) : ℂ)) y)) ∧
  SatisfiesEliminatedConformationOn 0 2 Wi k σ Ubar AxxBar AxyBar AyyBar
    vHat AxxHat AxyHat AyyHat ∧
  cPosHat 0 = 0 ∧ cPosHat 2 = 0 ∧
  perturbationAnionFlux V cNegBar phiBar cNegHat phiHat 0 = 0 ∧
  perturbationAnionFlux V cNegBar phiBar cNegHat phiHat 2 = 0 ∧
  vHat 0 = 0 ∧ vHat 2 = 0 ∧ deriv vHat 0 = 0 ∧ deriv vHat 2 = 0 ∧
  phiHat 0 = 0 ∧ phiHat 2 = 0

/-- Characterization of `SatisfiesLinearizedEigenproblemOn`. -/
theorem satisfiesLinearizedEigenproblemOn_iff (β Wi k Pe RaE V ε : ℝ) (σ : ℂ)
    (Ubar AxxBar AxyBar AyyBar cPosBar cNegBar phiBar : ℝ → ℝ)
    (vHat phiHat cPosHat cNegHat AxxHat AxyHat AyyHat : ℝ → ℂ) :
    SatisfiesLinearizedEigenproblemOn β Wi k Pe RaE V ε σ
        Ubar AxxBar AxyBar AyyBar cPosBar cNegBar phiBar
        vHat phiHat cPosHat cNegHat AxxHat AxyHat AyyHat ↔
      (∀ y ∈ Icc (0 : ℝ) 2,
        -2 * (ε : ℂ) ^ 2 * (V : ℂ) * (deriv (deriv phiHat) y - (k : ℂ) ^ 2 * phiHat y) =
          cPosHat y - cNegHat y ∧
        (β : ℂ) * (deriv (deriv (deriv (deriv vHat))) y - 2 * (k : ℂ) ^ 2 * deriv (deriv vHat) y +
            (k : ℂ) ^ 4 * vHat y) +
          (((1 - β) / Wi : ℝ) : ℂ) *
            ((k : ℂ) ^ 2 * deriv AxxHat y -
              Complex.I * (k : ℂ) * (deriv (deriv AxyHat) y + (k : ℂ) ^ 2 * AxyHat y) -
              (k : ℂ) ^ 2 * deriv AyyHat y) =
          (k : ℂ) ^ 2 * ((RaE / Pe : ℝ) : ℂ) *
              (deriv (deriv phiHat) y - (k : ℂ) ^ 2 * phiHat y) * ((deriv phiBar y : ℝ) : ℂ) -
            (k : ℂ) ^ 2 * ((RaE / Pe : ℝ) : ℂ) * phiHat y *
              ((deriv (deriv (deriv phiBar)) y : ℝ) : ℂ) ∧
        σ * cPosHat y + Complex.I * (k : ℂ) * (Ubar y : ℂ) * cPosHat y +
            vHat y * ((deriv cPosBar y : ℝ) : ℂ) =
          ((Pe⁻¹ : ℝ) : ℂ) * (deriv (deriv cPosHat) y - (k : ℂ) ^ 2 * cPosHat y -
            (k : ℂ) ^ 2 * (V : ℂ) * (cPosBar y : ℂ) * phiHat y +
            (V : ℂ) * deriv (fun s ↦ (cPosBar s : ℂ) * deriv phiHat s +
              cPosHat s * ((deriv phiBar s : ℝ) : ℂ)) y) ∧
        σ * cNegHat y + Complex.I * (k : ℂ) * (Ubar y : ℂ) * cNegHat y +
            vHat y * ((deriv cNegBar y : ℝ) : ℂ) =
          ((Pe⁻¹ : ℝ) : ℂ) * (deriv (deriv cNegHat) y - (k : ℂ) ^ 2 * cNegHat y +
            (k : ℂ) ^ 2 * (V : ℂ) * (cNegBar y : ℂ) * phiHat y -
            (V : ℂ) * deriv (fun s ↦ (cNegBar s : ℂ) * deriv phiHat s +
              cNegHat s * ((deriv phiBar s : ℝ) : ℂ)) y)) ∧
      SatisfiesEliminatedConformationOn 0 2 Wi k σ Ubar AxxBar AxyBar AyyBar
        vHat AxxHat AxyHat AyyHat ∧
      cPosHat 0 = 0 ∧ cPosHat 2 = 0 ∧
      perturbationAnionFlux V cNegBar phiBar cNegHat phiHat 0 = 0 ∧
      perturbationAnionFlux V cNegBar phiBar cNegHat phiHat 2 = 0 ∧
      vHat 0 = 0 ∧ vHat 2 = 0 ∧ deriv vHat 0 = 0 ∧ deriv vHat 2 = 0 ∧
      phiHat 0 = 0 ∧ phiHat 2 = 0 :=
  Iff.rfl

/-- Normal-stress-difference polymer work rate
$W_N = \mathrm{Re} \int_{y_1}^{y_2} i k \hat{u}^* (\hat{\tau}_{p,xx} -
\hat{\tau}_{p,yy})\,\mathrm{d}y$. -/
def normalPolymerWork (y₁ y₂ β Wi k : ℝ) (uHat AxxHat AyyHat : ℝ → ℂ) : ℝ :=
  ∫ y in y₁..y₂,
    (Complex.I * (k : ℂ) * starRingEnd ℂ (uHat y) *
      (polymerStressComp β Wi (AxxHat y) - polymerStressComp β Wi (AyyHat y))).re

/-- Definitional unfolding of `normalPolymerWork`. -/
theorem normalPolymerWork_def :
    normalPolymerWork = fun (y₁ y₂ β Wi k : ℝ) uHat AxxHat AyyHat ↦
      ∫ y in y₁..y₂,
        (Complex.I * (k : ℂ) * starRingEnd ℂ (uHat y) *
          (polymerStressComp β Wi (AxxHat y) -
            polymerStressComp β Wi (AyyHat y))).re := (rfl)

/-- Evaluation of `normalPolymerWork`. -/
@[simp] theorem normalPolymerWork_apply (y₁ y₂ β Wi k : ℝ) (uHat AxxHat AyyHat : ℝ → ℂ) :
    normalPolymerWork y₁ y₂ β Wi k uHat AxxHat AyyHat =
      ∫ y in y₁..y₂,
        (Complex.I * (k : ℂ) * starRingEnd ℂ (uHat y) *
          (polymerStressComp β Wi (AxxHat y) -
            polymerStressComp β Wi (AyyHat y))).re := (rfl)

/-- Shear-stress polymer work rate
$W_S = -\mathrm{Re} \int_{y_1}^{y_2} \hat{\gamma}^* \hat{\tau}_{p,xy}\,\mathrm{d}y$. -/
def shearPolymerWork (y₁ y₂ β Wi k : ℝ) (uHat vHat AxyHat : ℝ → ℂ) : ℝ :=
  -∫ y in y₁..y₂,
    (starRingEnd ℂ (shearRate k uHat vHat y) * polymerStressComp β Wi (AxyHat y)).re

/-- Definitional unfolding of `shearPolymerWork`. -/
theorem shearPolymerWork_def :
    shearPolymerWork = fun (y₁ y₂ β Wi k : ℝ) uHat vHat AxyHat ↦
      -∫ y in y₁..y₂,
        (starRingEnd ℂ (shearRate k uHat vHat y) *
          polymerStressComp β Wi (AxyHat y)).re := (rfl)

/-- Evaluation of `shearPolymerWork`. -/
@[simp] theorem shearPolymerWork_apply (y₁ y₂ β Wi k : ℝ) (uHat vHat AxyHat : ℝ → ℂ) :
    shearPolymerWork y₁ y₂ β Wi k uHat vHat AxyHat =
      -∫ y in y₁..y₂,
        (starRingEnd ℂ (shearRate k uHat vHat y) *
          polymerStressComp β Wi (AxyHat y)).re := (rfl)

end Papers.arxiv_2610_02474
