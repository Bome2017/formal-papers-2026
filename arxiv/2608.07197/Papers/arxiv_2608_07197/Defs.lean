module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeyu Liu, Fabrice Deluzet, Chang Yang, "An
   Asymptotic-Preserving Micro--Macro Scheme for Plasma Simulations in Quasi-Neutral and
   Low-Mach-Number Regimes with Kinetic Upgrades", arXiv:2608.07197,
   https://arxiv.org/abs/2608.07197. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.MaxwellianProjection
public import PaperLib.NumericalAnalysis.FiniteDifference.StaggeredBlock
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.CrossProduct

/-!
# Definitions for Micro--Macro Vlasov--BGK--Poisson and AP Discretizations

Shared mathematical definitions on canonical `Mathlib` and `PaperLib` carriers for the
multidimensional and 1D-1V Vlasov--BGK--Poisson equations, isothermal micro--macro decomposition,
quasi-neutral Poisson reformulation, augmented low-Mach system, semi-discrete AP/IMEX schemes,
and staggered finite-difference / Lax--Friedrichs fully discrete schemes.

## Main declarations

- **Multidimensional differential operators and Maxwellian**: `spatialPartial`, `velPartial`,
  `spatialGrad`, `velGrad`, `spatialDiv`, `spatialLaplacian`, `tensorDiv`, `doubleTensorDiv`,
  `dimMaxwellian`, `dimlessMaxwellian`, `maxwellianProjMD`, `maxwellianProjPerpMD`.
- **Continuous PDE predicates**: `SolvesDimVlasovBGKPoisson3D`,
  `SolvesDimlessVlasovBGKPoisson3D`, `SolvesMicroMacro3D`, `poissonDeviation3D`,
  `ReformulatedPoisson3D`, `QuasiNeutralElliptic3D`, `SolvesMicroMacro1D`,
  `SolvesHilbertLimit1D`, `SolvesAugmentedMicroMacro1D`, `SolvesAugmentedLimit1D`.
- **Semi-discrete schemes**: `microStepRHS1D`, `SolvesSemiDiscreteMicro1D`,
  `SolvesSemiDiscreteIMEX1D`, `SolvesSemiDiscreteAP1D`, `SolvesSemiDiscreteAPLimit1D`.
- **Fully discrete staggered/Lax--Friedrichs schemes**: `fullyDiscreteMicroStep`,
  `fullyDiscreteRHS1`, `fullyDiscreteRHS2`, `SolvesFullyDiscreteAP`,
  `SolvesFullyDiscreteAPPost`, `SolvesFullyDiscreteIMEX`.

## Source correspondence

- `paper-arxiv.tex` (`arXiv:2608.07197`):
  - Section 2.1 (`\eqref{1}`): `dimMaxwellian`, `SolvesDimVlasovBGKPoisson3D`.
  - Section 2.2 (`\eqref{2}`, `\eqref{5}`): `dimlessMaxwellian`,
    `SolvesDimlessVlasovBGKPoisson3D`.
  - Section 2.3 (`\eqref{6}`--`\eqref{10}`, `\eqref{MMd}`--`\eqref{MMp}`): `maxwellianProjMD`,
    `maxwellianProjPerpMD`, `SolvesMicroMacro3D`.
  - Section 2.4.1 (`\eqref{eq:init_cond}`, `\eqref{eq:poisson_reformulated}`):
    `poissonDeviation3D`, `ReformulatedPoisson3D`, `QuasiNeutralElliptic3D`.
  - Section 2.4.2 (`\eqref{eq:M0:1}`--`\eqref{eq:M0:5b}`, `\eqref{eq:aug:wave}`--`\eqref{eq:aug:5}`,
    `\eqref{eq:aug:wave:0}`--`\eqref{eq:aug:5:0}`): `SolvesHilbertLimit1D`,
    `SolvesAugmentedMicroMacro1D`, `SolvesAugmentedLimit1D`.
  - Section 3.1--3.3 (`\eqref{12}`--`\eqref{25:0}`, `\eqref{eq:fully-discrete-micro}`--
    `\eqref{eq:fully-discrete-IMEX-momentum}`): `SolvesMicroMacro1D`,
    `SolvesSemiDiscreteMicro1D`, `SolvesSemiDiscreteIMEX1D`, `SolvesSemiDiscreteAP1D`,
    `SolvesSemiDiscreteAPLimit1D`, `fullyDiscreteMicroStep`, `SolvesFullyDiscreteAP`,
    `SolvesFullyDiscreteAPPost`, `SolvesFullyDiscreteIMEX`.

## Formalization Notes

- See `README.md#formalization-notes` for `\eqref{eq:aug:3:0}` (`SolvesAugmentedLimit1D`
  uses the corrected `+` sign `η ∂_x(n_e ∂_x φ) = T0 ∂_{xx} n_e` consistent with differentiating
  `\eqref{eq:M0:2}` and matching `\eqref{23:0}`).
-/

public section

namespace Papers.arxiv_2608_07197

open KineticTransport NumericalAnalysis MeasureTheory Real
open scoped Matrix

/-! ### 1. Spatial and Velocity Differential Operators -/

section DiffOps

variable {d : ℕ}

/-- Spatial partial derivative in coordinate `j : Fin d` at `(t, x)`. -/
noncomputable def spatialPartial (F : ℝ → (Fin d → ℝ) → ℝ) (t : ℝ) (x : Fin d → ℝ)
    (j : Fin d) : ℝ :=
  fderiv ℝ (fun y ↦ F t y) x (Pi.single j 1)

theorem spatialPartial_def (F : ℝ → (Fin d → ℝ) → ℝ) (t : ℝ) (x : Fin d → ℝ) :
    spatialPartial F t x = fun j ↦ fderiv ℝ (fun y ↦ F t y) x (Pi.single j 1) :=
  funext fun _ ↦ by rw [spatialPartial]

@[simp, grind =]
theorem spatialPartial_apply (F : ℝ → (Fin d → ℝ) → ℝ) (t : ℝ) (x : Fin d → ℝ) (j : Fin d) :
    spatialPartial F t x j = fderiv ℝ (fun y ↦ F t y) x (Pi.single j 1) := by
  rw [spatialPartial]

/-- Spatial gradient vector field `(∇_x φ)_j = ∂_{x_j} φ`. -/
noncomputable def spatialGrad (φ : ℝ → (Fin d → ℝ) → ℝ) (t : ℝ) (x : Fin d → ℝ) :
    Fin d → ℝ :=
  fun j ↦ spatialPartial φ t x j

theorem spatialGrad_def (φ : ℝ → (Fin d → ℝ) → ℝ) (t : ℝ) (x : Fin d → ℝ) :
    spatialGrad φ t x = fun j ↦ spatialPartial φ t x j :=
  funext fun _ ↦ by rw [spatialGrad]

@[simp, grind =]
theorem spatialGrad_apply (φ : ℝ → (Fin d → ℝ) → ℝ) (t : ℝ) (x : Fin d → ℝ) (j : Fin d) :
    spatialGrad φ t x j = spatialPartial φ t x j := by
  rw [spatialGrad]

/-- Spatial divergence `∇_x · U = ∑ j, ∂_{x_j} U_j`. -/
noncomputable def spatialDiv (U : ℝ → (Fin d → ℝ) → Fin d → ℝ) (t : ℝ) (x : Fin d → ℝ) : ℝ :=
  ∑ j : Fin d, spatialPartial (fun τ y ↦ U τ y j) t x j

theorem spatialDiv_def (U : ℝ → (Fin d → ℝ) → Fin d → ℝ) (t : ℝ) :
    spatialDiv U t = fun x ↦ ∑ j : Fin d, spatialPartial (fun τ y ↦ U τ y j) t x j :=
  funext fun _ ↦ by rw [spatialDiv]

@[simp, grind =]
theorem spatialDiv_apply (U : ℝ → (Fin d → ℝ) → Fin d → ℝ) (t : ℝ) (x : Fin d → ℝ) :
    spatialDiv U t x = ∑ j : Fin d, spatialPartial (fun τ y ↦ U τ y j) t x j := by
  rw [spatialDiv]

/-- Spatial Laplacian `Δ_x φ = ∇_x · (∇_x φ)`. -/
noncomputable def spatialLaplacian (φ : ℝ → (Fin d → ℝ) → ℝ) (t : ℝ) (x : Fin d → ℝ) : ℝ :=
  spatialDiv (spatialGrad φ) t x

theorem spatialLaplacian_def (φ : ℝ → (Fin d → ℝ) → ℝ) (t : ℝ) :
    spatialLaplacian φ t = fun x ↦ spatialDiv (spatialGrad φ) t x :=
  funext fun _ ↦ by rw [spatialLaplacian]

@[simp, grind =]
theorem spatialLaplacian_apply (φ : ℝ → (Fin d → ℝ) → ℝ) (t : ℝ) (x : Fin d → ℝ) :
    spatialLaplacian φ t x = spatialDiv (spatialGrad φ) t x := by
  rw [spatialLaplacian]

/-- Spatial row-wise tensor divergence `(∇_x · T)_i = ∑ j, ∂_{x_j} T_{ij}`. -/
noncomputable def tensorDiv (T : ℝ → (Fin d → ℝ) → Fin d → Fin d → ℝ) (t : ℝ)
    (x : Fin d → ℝ) (i : Fin d) : ℝ :=
  ∑ j : Fin d, spatialPartial (fun τ y ↦ T τ y i j) t x j

theorem tensorDiv_def (T : ℝ → (Fin d → ℝ) → Fin d → Fin d → ℝ) (t : ℝ) (x : Fin d → ℝ) :
    tensorDiv T t x = fun i ↦ ∑ j : Fin d, spatialPartial (fun τ y ↦ T τ y i j) t x j :=
  funext fun _ ↦ by rw [tensorDiv]

@[simp, grind =]
theorem tensorDiv_apply (T : ℝ → (Fin d → ℝ) → Fin d → Fin d → ℝ) (t : ℝ)
    (x : Fin d → ℝ) (i : Fin d) :
    tensorDiv T t x i = ∑ j : Fin d, spatialPartial (fun τ y ↦ T τ y i j) t x j := by
  rw [tensorDiv]

/-- Double spatial divergence `∇_x^2 : T = ∇_x · (∇_x · T)`. -/
noncomputable def doubleTensorDiv (T : ℝ → (Fin d → ℝ) → Fin d → Fin d → ℝ) (t : ℝ)
    (x : Fin d → ℝ) : ℝ :=
  spatialDiv (tensorDiv T) t x

theorem doubleTensorDiv_def (T : ℝ → (Fin d → ℝ) → Fin d → Fin d → ℝ) (t : ℝ) :
    doubleTensorDiv T t = fun x ↦ spatialDiv (tensorDiv T) t x :=
  funext fun _ ↦ by rw [doubleTensorDiv]

@[simp, grind =]
theorem doubleTensorDiv_apply (T : ℝ → (Fin d → ℝ) → Fin d → Fin d → ℝ) (t : ℝ)
    (x : Fin d → ℝ) :
    doubleTensorDiv T t x = spatialDiv (tensorDiv T) t x := by
  rw [doubleTensorDiv]

/-- Velocity partial derivative in coordinate `j : Fin d` at `(t, x, v)`. -/
noncomputable def velPartial (f : ℝ → (Fin d → ℝ) → (Fin d → ℝ) → ℝ) (t : ℝ)
    (x v : Fin d → ℝ) (j : Fin d) : ℝ :=
  fderiv ℝ (fun w ↦ f t x w) v (Pi.single j 1)

theorem velPartial_def (f : ℝ → (Fin d → ℝ) → (Fin d → ℝ) → ℝ) (t : ℝ) (x v : Fin d → ℝ) :
    velPartial f t x v = fun j ↦ fderiv ℝ (fun w ↦ f t x w) v (Pi.single j 1) :=
  funext fun _ ↦ by rw [velPartial]

@[simp, grind =]
theorem velPartial_apply (f : ℝ → (Fin d → ℝ) → (Fin d → ℝ) → ℝ) (t : ℝ)
    (x v : Fin d → ℝ) (j : Fin d) :
    velPartial f t x v j = fderiv ℝ (fun w ↦ f t x w) v (Pi.single j 1) := by
  rw [velPartial]

/-- Velocity gradient vector `(∇_v f)_j = ∂_{v_j} f`. -/
noncomputable def velGrad (f : ℝ → (Fin d → ℝ) → (Fin d → ℝ) → ℝ) (t : ℝ)
    (x v : Fin d → ℝ) : Fin d → ℝ :=
  fun j ↦ velPartial f t x v j

theorem velGrad_def (f : ℝ → (Fin d → ℝ) → (Fin d → ℝ) → ℝ) (t : ℝ) (x v : Fin d → ℝ) :
    velGrad f t x v = fun j ↦ velPartial f t x v j :=
  funext fun _ ↦ by rw [velGrad]

@[simp, grind =]
theorem velGrad_apply (f : ℝ → (Fin d → ℝ) → (Fin d → ℝ) → ℝ) (t : ℝ)
    (x v : Fin d → ℝ) (j : Fin d) :
    velGrad f t x v j = velPartial f t x v j := by
  rw [velGrad]

end DiffOps

/-! ### 2. Multidimensional Maxwellian and Hydrodynamic Projection -/

section MaxwellianMD

/-- Dimensional `d`-dimensional Maxwellian distribution:
`n * (m_e / (2π k_B T))^(d/2) * exp(-m_e |u - v|^2 / (2 k_B T))`, realized as the scaled
product of 1D Maxwellians `KineticTransport.maxwellian1D`. -/
noncomputable def dimMaxwellian (d : ℕ) (mE kB n T : ℝ) (u v : Fin d → ℝ) : ℝ :=
  n * ∏ i : Fin d, maxwellian1D 1 (u i) ((kB * T) / mE) (v i)

theorem dimMaxwellian_def (d : ℕ) (mE kB n T : ℝ) (u : Fin d → ℝ) :
    dimMaxwellian d mE kB n T u =
      fun v ↦ n * ∏ i : Fin d, maxwellian1D 1 (u i) ((kB * T) / mE) (v i) :=
  funext fun _ ↦ by rw [dimMaxwellian]

theorem dimMaxwellian_apply (d : ℕ) (mE kB n T : ℝ) (u v : Fin d → ℝ) :
    dimMaxwellian d mE kB n T u v =
      n * ∏ i : Fin d, maxwellian1D 1 (u i) ((kB * T) / mE) (v i) := by
  rw [dimMaxwellian]

/-- Dimensionless `d`-dimensional isothermal/local Maxwellian with Mach shift `M`:
`n * (2π T)^(-d/2) * exp(-|M u - v|^2 / (2 T))`. -/
noncomputable def dimlessMaxwellian (d : ℕ) (M T n : ℝ) (u v : Fin d → ℝ) : ℝ :=
  n * ∏ i : Fin d, maxwellian1D 1 (M * u i) T (v i)

theorem dimlessMaxwellian_def (d : ℕ) (M T n : ℝ) (u : Fin d → ℝ) :
    dimlessMaxwellian d M T n u = fun v ↦ n * ∏ i : Fin d, maxwellian1D 1 (M * u i) T (v i) :=
  funext fun _ ↦ by rw [dimlessMaxwellian]

theorem dimlessMaxwellian_apply (d : ℕ) (M T n : ℝ) (u v : Fin d → ℝ) :
    dimlessMaxwellian d M T n u v = n * ∏ i : Fin d, maxwellian1D 1 (M * u i) T (v i) := by
  rw [dimlessMaxwellian]

/-- Evaluates `dimlessMaxwellian` in 1D as `KineticTransport.maxwellian1D n (M * u 0) T (v 0)`. -/
@[simp]
theorem dimlessMaxwellian_one (M T n : ℝ) (u v : Fin 1 → ℝ) :
    dimlessMaxwellian 1 M T n u v = maxwellian1D n (M * u 0) T (v 0) := by
  simp only [dimlessMaxwellian_apply, Fin.prod_univ_one, maxwellian1D_apply]
  ring

/-- Velocity moment of `φ : (Fin d → ℝ) → ℝ` over `ℝ^d`. -/
noncomputable def velAvg (d : ℕ) (φ : (Fin d → ℝ) → ℝ) : ℝ :=
  ∫ v : Fin d → ℝ, φ v

theorem velAvg_apply (d : ℕ) (φ : (Fin d → ℝ) → ℝ) : velAvg d φ = ∫ v : Fin d → ℝ, φ v := by
  rw [velAvg]

/-- Multidimensional BGK hydrodynamic projection onto `span{M_e, (v - M u_e) M_e}`:
`(Π_M φ)(v) = (1/n) * [⟨φ⟩ + ((v - M u) / T) · ⟨(v - M u) φ⟩] * M_e(v)`. -/
noncomputable def maxwellianProjMD (d : ℕ) (M T n : ℝ) (u : Fin d → ℝ)
    (φ : (Fin d → ℝ) → ℝ) (v : Fin d → ℝ) : ℝ :=
  (1 / n) * ((∫ w : Fin d → ℝ, φ w) +
    (1 / T) * dotProduct (v - M • u) (fun j ↦ ∫ w : Fin d → ℝ, (w j - M * u j) * φ w)) *
    dimlessMaxwellian d M T n u v

theorem maxwellianProjMD_def (d : ℕ) (M T n : ℝ) (u : Fin d → ℝ) (φ : (Fin d → ℝ) → ℝ) :
    maxwellianProjMD d M T n u φ = fun v ↦
      (1 / n) * ((∫ w : Fin d → ℝ, φ w) +
        (1 / T) * dotProduct (v - M • u) (fun j ↦ ∫ w : Fin d → ℝ, (w j - M * u j) * φ w)) *
        dimlessMaxwellian d M T n u v :=
  funext fun _ ↦ by rw [maxwellianProjMD]

theorem maxwellianProjMD_apply (d : ℕ) (M T n : ℝ) (u : Fin d → ℝ)
    (φ : (Fin d → ℝ) → ℝ) (v : Fin d → ℝ) :
    maxwellianProjMD d M T n u φ v =
      (1 / n) * ((∫ w : Fin d → ℝ, φ w) +
        (1 / T) * dotProduct (v - M • u) (fun j ↦ ∫ w : Fin d → ℝ, (w j - M * u j) * φ w)) *
        dimlessMaxwellian d M T n u v := by
  rw [maxwellianProjMD]

/-- Multidimensional microscopic complement `(I - Π_M) φ`. -/
noncomputable def maxwellianProjPerpMD (d : ℕ) (M T n : ℝ) (u : Fin d → ℝ)
    (φ : (Fin d → ℝ) → ℝ) (v : Fin d → ℝ) : ℝ :=
  φ v - maxwellianProjMD d M T n u φ v

theorem maxwellianProjPerpMD_def (d : ℕ) (M T n : ℝ) (u : Fin d → ℝ) (φ : (Fin d → ℝ) → ℝ) :
    maxwellianProjPerpMD d M T n u φ = fun v ↦ φ v - maxwellianProjMD d M T n u φ v :=
  funext fun _ ↦ by rw [maxwellianProjPerpMD]

theorem maxwellianProjPerpMD_apply (d : ℕ) (M T n : ℝ) (u : Fin d → ℝ)
    (φ : (Fin d → ℝ) → ℝ) (v : Fin d → ℝ) :
    maxwellianProjPerpMD d M T n u φ v = φ v - maxwellianProjMD d M T n u φ v := by
  rw [maxwellianProjPerpMD]

end MaxwellianMD

/-! ### 3. Continuous 3D Vlasov--BGK--Poisson and Micro--Macro Systems -/

section Continuous3D

/-- The dimensional 3D Vlasov--BGK--Poisson system:
1. `∂_t f_e + v · ∇_x f_e - (e / m_e) (E + v × B) · ∇_v f_e = ν_ee (M_e - f_e)`,
2. `-Δ_x φ = (e / ε_0) (n_i - n_e)`, where `E = -∇_x φ`, `M_e = dimMaxwellian 3 ...`. -/
def SolvesDimVlasovBGKPoisson3D (eChg mE eps0 kB : ℝ)
    (fE : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ)
    (nE : ℝ → (Fin 3 → ℝ) → ℝ) (uE : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ)
    (TE : ℝ → (Fin 3 → ℝ) → ℝ) (phi : ℝ → (Fin 3 → ℝ) → ℝ)
    (B : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ) (nuEE : ℝ → (Fin 3 → ℝ) → ℝ)
    (nI : ℝ → (Fin 3 → ℝ) → ℝ) : Prop :=
  (∀ t x v,
    let E := -(spatialGrad phi t x)
    deriv (fun τ ↦ fE τ x v) t + dotProduct v (spatialGrad (fun τ y ↦ fE τ y v) t x) -
      (eChg / mE) * dotProduct (E + crossProduct v (B t x)) (velGrad fE t x v) =
      nuEE t x * (dimMaxwellian 3 mE kB (nE t x) (TE t x) (uE t x) v - fE t x v)) ∧
  (∀ t x, -(spatialLaplacian phi t x) = (eChg / eps0) * (nI t x - nE t x))

theorem solvesDimVlasovBGKPoisson3D_iff (eChg mE eps0 kB : ℝ)
    (fE : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ)
    (nE : ℝ → (Fin 3 → ℝ) → ℝ) (uE : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ)
    (TE : ℝ → (Fin 3 → ℝ) → ℝ) (phi : ℝ → (Fin 3 → ℝ) → ℝ)
    (B : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ) (nuEE : ℝ → (Fin 3 → ℝ) → ℝ)
    (nI : ℝ → (Fin 3 → ℝ) → ℝ) :
    SolvesDimVlasovBGKPoisson3D eChg mE eps0 kB fE nE uE TE phi B nuEE nI ↔
      (∀ t x v,
        let E := -(spatialGrad phi t x)
        deriv (fun τ ↦ fE τ x v) t + dotProduct v (spatialGrad (fun τ y ↦ fE τ y v) t x) -
          (eChg / mE) * dotProduct (E + crossProduct v (B t x)) (velGrad fE t x v) =
          nuEE t x * (dimMaxwellian 3 mE kB (nE t x) (TE t x) (uE t x) v - fE t x v)) ∧
      (∀ t x, -(spatialLaplacian phi t x) = (eChg / eps0) * (nI t x - nE t x)) :=
  Iff.rfl

/-- The dimensionless 3D Vlasov--BGK--Poisson system with isothermal or local temperature `T_e`:
1. `M ∂_t f_e + v · ∇_x f_e - η E · ∇_v f_e - Ω_e M (v × B) · ∇_v f_e = (M/κ) ν_ee (M_e - f_e)`,
2. `-λ^2 η Δ_x φ = n_i - n_e`. -/
def SolvesDimlessVlasovBGKPoisson3D (M lam eta OmegaE kappa : ℝ)
    (fE : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ)
    (nE : ℝ → (Fin 3 → ℝ) → ℝ) (uE : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ)
    (TE : ℝ → (Fin 3 → ℝ) → ℝ) (phi : ℝ → (Fin 3 → ℝ) → ℝ)
    (B : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ) (nuEE : ℝ → (Fin 3 → ℝ) → ℝ)
    (nI : ℝ → (Fin 3 → ℝ) → ℝ) : Prop :=
  (∀ t x v,
    let E := -(spatialGrad phi t x)
    M * deriv (fun τ ↦ fE τ x v) t + dotProduct v (spatialGrad (fun τ y ↦ fE τ y v) t x) -
      eta * dotProduct E (velGrad fE t x v) -
      OmegaE * M * dotProduct (crossProduct v (B t x)) (velGrad fE t x v) =
      (M / kappa) * nuEE t x * (dimlessMaxwellian 3 M (TE t x) (nE t x) (uE t x) v - fE t x v)) ∧
  (∀ t x, -(lam ^ 2 * eta * spatialLaplacian phi t x) = nI t x - nE t x)

theorem solvesDimlessVlasovBGKPoisson3D_iff (M lam eta OmegaE kappa : ℝ)
    (fE : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ)
    (nE : ℝ → (Fin 3 → ℝ) → ℝ) (uE : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ)
    (TE : ℝ → (Fin 3 → ℝ) → ℝ) (phi : ℝ → (Fin 3 → ℝ) → ℝ)
    (B : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ) (nuEE : ℝ → (Fin 3 → ℝ) → ℝ)
    (nI : ℝ → (Fin 3 → ℝ) → ℝ) :
    SolvesDimlessVlasovBGKPoisson3D M lam eta OmegaE kappa fE nE uE TE phi B nuEE nI ↔
      (∀ t x v,
        let E := -(spatialGrad phi t x)
        M * deriv (fun τ ↦ fE τ x v) t + dotProduct v (spatialGrad (fun τ y ↦ fE τ y v) t x) -
          eta * dotProduct E (velGrad fE t x v) -
          OmegaE * M * dotProduct (crossProduct v (B t x)) (velGrad fE t x v) =
          (M / kappa) * nuEE t x *
            (dimlessMaxwellian 3 M (TE t x) (nE t x) (uE t x) v - fE t x v)) ∧
      (∀ t x, -(lam ^ 2 * eta * spatialLaplacian phi t x) = nI t x - nE t x) :=
  Iff.rfl

/-- Moment constraints on a 3D microscopic perturbation `g_e`: `⟨g_e⟩ = 0` and `⟨v g_e⟩ = 0`. -/
def HasZeroMoments3D (gE : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ) : Prop :=
  (∀ t x, (∫ v : Fin 3 → ℝ, gE t x v) = 0) ∧
  (∀ t x j, (∫ v : Fin 3 → ℝ, v j * gE t x v) = 0)

theorem hasZeroMoments3D_iff (gE : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ) :
    HasZeroMoments3D gE ↔
      (∀ t x, (∫ v : Fin 3 → ℝ, gE t x v) = 0) ∧
      (∀ t x j, (∫ v : Fin 3 → ℝ, v j * gE t x v) = 0) :=
  Iff.rfl

/-- The 3D isothermal micro--macro system at constant electron temperature `T0`:
continuity, momentum with kinetic pressure `-∇_x · ⟨v ⊗ v g_e⟩`, microscopic evolution,
and Poisson equation. -/
def SolvesMicroMacro3D (M lam eta OmegaE kappa T0 : ℝ)
    (nE : ℝ → (Fin 3 → ℝ) → ℝ) (uE : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ)
    (gE : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ) (phi : ℝ → (Fin 3 → ℝ) → ℝ)
    (B : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ) (nuEE : ℝ → (Fin 3 → ℝ) → ℝ)
    (nI : ℝ → (Fin 3 → ℝ) → ℝ) : Prop :=
  (∀ t x,
    deriv (fun τ ↦ nE τ x) t + spatialDiv (fun τ y j ↦ nE τ y * uE τ y j) t x = 0) ∧
  (∀ t x i,
    M ^ 2 * (deriv (fun τ ↦ nE τ x * uE τ x i) t +
      tensorDiv (fun τ y a b ↦ nE τ y * uE τ y a * uE τ y b) t x i) +
      T0 * spatialPartial nE t x i - eta * nE t x * spatialPartial phi t x i +
      OmegaE * M ^ 2 * nE t x * crossProduct (uE t x) (B t x) i =
      -(tensorDiv (fun τ y a b ↦ ∫ v : Fin 3 → ℝ, v a * v b * gE τ y v) t x i)) ∧
  (∀ t x v,
    let E := -(spatialGrad phi t x)
    let me := fun τ y w ↦ dimlessMaxwellian 3 M T0 (nE τ y) (uE τ y) w
    let transG := fun w ↦ dotProduct w (spatialGrad (fun τ y ↦ gE τ y w) t x) -
      OmegaE * M * dotProduct (crossProduct w (B t x)) (velGrad gE t x w)
    let transM := fun w ↦ dotProduct w (spatialGrad (fun τ y ↦ me τ y w) t x) -
      OmegaE * M * dotProduct (crossProduct w (B t x)) (velGrad me t x w)
    M * deriv (fun τ ↦ gE τ x v) t +
      maxwellianProjPerpMD 3 M T0 (nE t x) (uE t x) transG v -
      eta * dotProduct E (velGrad gE t x v) =
      -((M / kappa) * nuEE t x * gE t x v) -
      maxwellianProjPerpMD 3 M T0 (nE t x) (uE t x) transM v) ∧
  (∀ t x, -(lam ^ 2 * eta * spatialLaplacian phi t x) = nI t x - nE t x)

theorem solvesMicroMacro3D_iff (M lam eta OmegaE kappa T0 : ℝ)
    (nE : ℝ → (Fin 3 → ℝ) → ℝ) (uE : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ)
    (gE : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ) (phi : ℝ → (Fin 3 → ℝ) → ℝ)
    (B : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ) (nuEE : ℝ → (Fin 3 → ℝ) → ℝ)
    (nI : ℝ → (Fin 3 → ℝ) → ℝ) :
    SolvesMicroMacro3D M lam eta OmegaE kappa T0 nE uE gE phi B nuEE nI ↔
      (∀ t x,
        deriv (fun τ ↦ nE τ x) t + spatialDiv (fun τ y j ↦ nE τ y * uE τ y j) t x = 0) ∧
      (∀ t x i,
        M ^ 2 * (deriv (fun τ ↦ nE τ x * uE τ x i) t +
          tensorDiv (fun τ y a b ↦ nE τ y * uE τ y a * uE τ y b) t x i) +
          T0 * spatialPartial nE t x i - eta * nE t x * spatialPartial phi t x i +
          OmegaE * M ^ 2 * nE t x * crossProduct (uE t x) (B t x) i =
          -(tensorDiv (fun τ y a b ↦ ∫ v : Fin 3 → ℝ, v a * v b * gE τ y v) t x i)) ∧
      (∀ t x v,
        let E := -(spatialGrad phi t x)
        let me := fun τ y w ↦ dimlessMaxwellian 3 M T0 (nE τ y) (uE τ y) w
        let transG := fun w ↦ dotProduct w (spatialGrad (fun τ y ↦ gE τ y w) t x) -
          OmegaE * M * dotProduct (crossProduct w (B t x)) (velGrad gE t x w)
        let transM := fun w ↦ dotProduct w (spatialGrad (fun τ y ↦ me τ y w) t x) -
          OmegaE * M * dotProduct (crossProduct w (B t x)) (velGrad me t x w)
        M * deriv (fun τ ↦ gE τ x v) t +
          maxwellianProjPerpMD 3 M T0 (nE t x) (uE t x) transG v -
          eta * dotProduct E (velGrad gE t x v) =
          -((M / kappa) * nuEE t x * gE t x v) -
          maxwellianProjPerpMD 3 M T0 (nE t x) (uE t x) transM v) ∧
      (∀ t x, -(lam ^ 2 * eta * spatialLaplacian phi t x) = nI t x - nE t x) :=
  Iff.rfl

/-- Deviation from Poisson equation `E(t, x) = λ^2 η Δ_x φ + n_i - n_e`. -/
noncomputable def poissonDeviation3D (lam eta : ℝ)
    (nI nE phi : ℝ → (Fin 3 → ℝ) → ℝ) (t : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  lam ^ 2 * eta * spatialLaplacian phi t x + nI t x - nE t x

theorem poissonDeviation3D_def (lam eta : ℝ) (nI nE phi : ℝ → (Fin 3 → ℝ) → ℝ) (t : ℝ) :
    poissonDeviation3D lam eta nI nE phi t =
      fun x ↦ lam ^ 2 * eta * spatialLaplacian phi t x + nI t x - nE t x :=
  funext fun _ ↦ by rw [poissonDeviation3D]

@[simp, grind =]
theorem poissonDeviation3D_apply (lam eta : ℝ) (nI nE phi : ℝ → (Fin 3 → ℝ) → ℝ)
    (t : ℝ) (x : Fin 3 → ℝ) :
    poissonDeviation3D lam eta nI nE phi t x =
      lam ^ 2 * eta * spatialLaplacian phi t x + nI t x - nE t x := by
  rw [poissonDeviation3D]

/-- Initial Poisson compatibility conditions at `t = 0`:
`-λ^2 η Δ_x φ|_{t=0} = (n_i - n_e)|_{t=0}` and
`-λ^2 η Δ_x ∂_t φ|_{t=0} = ∇_x · (n_e u_e)|_{t=0}`. -/
def InitialPoissonCompat3D (lam eta : ℝ)
    (nI nE phi : ℝ → (Fin 3 → ℝ) → ℝ) (uE : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ) : Prop :=
  (∀ x, -(lam ^ 2 * eta * spatialLaplacian phi 0 x) = nI 0 x - nE 0 x) ∧
  (∀ x, -(lam ^ 2 * eta * spatialLaplacian (fun t y ↦ deriv (fun τ ↦ phi τ y) t) 0 x) =
    spatialDiv (fun t y j ↦ nE t y * uE t y j) 0 x)

theorem initialPoissonCompat3D_iff (lam eta : ℝ)
    (nI nE phi : ℝ → (Fin 3 → ℝ) → ℝ) (uE : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ) :
    InitialPoissonCompat3D lam eta nI nE phi uE ↔
      (∀ x, -(lam ^ 2 * eta * spatialLaplacian phi 0 x) = nI 0 x - nE 0 x) ∧
      (∀ x, -(lam ^ 2 * eta * spatialLaplacian (fun t y ↦ deriv (fun τ ↦ phi τ y) t) 0 x) =
        spatialDiv (fun t y j ↦ nE t y * uE t y j) 0 x) :=
  Iff.rfl

/-- Reformulated Poisson equation (for all `t` and `x`):
`-(∇_x · (η n_e ∇_x φ) + M^2 λ^2 η Δ_x ∂_{tt} φ) = -M^2 ∇_x^2 : (n_e u_e ⊗ u_e) - T_0 Δ_x n_e
  - Ω_e M^2 ∇_x · (n_e u_e × B) - ∇_x^2 : ⟨v ⊗ v g_e⟩`. -/
def ReformulatedPoisson3D (M lam eta OmegaE T0 : ℝ)
    (nE : ℝ → (Fin 3 → ℝ) → ℝ) (uE : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ)
    (gE : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ) (phi : ℝ → (Fin 3 → ℝ) → ℝ)
    (B : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ) : Prop :=
  ∀ t x,
    -(spatialDiv (fun τ y j ↦ eta * nE τ y * spatialPartial phi τ y j) t x +
      M ^ 2 * lam ^ 2 * eta *
        spatialLaplacian (fun τ y ↦ deriv (deriv (fun s ↦ phi s y)) τ) t x) =
      -(M ^ 2 * doubleTensorDiv (fun τ y a b ↦ nE τ y * uE τ y a * uE τ y b) t x) -
      T0 * spatialLaplacian nE t x -
      OmegaE * M ^ 2 *
        spatialDiv (fun τ y j ↦ nE τ y * crossProduct (uE τ y) (B τ y) j) t x -
      doubleTensorDiv (fun τ y a b ↦ ∫ v : Fin 3 → ℝ, v a * v b * gE τ y v) t x

theorem reformulatedPoisson3D_iff (M lam eta OmegaE T0 : ℝ)
    (nE : ℝ → (Fin 3 → ℝ) → ℝ) (uE : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ)
    (gE : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ) (phi : ℝ → (Fin 3 → ℝ) → ℝ)
    (B : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ) :
    ReformulatedPoisson3D M lam eta OmegaE T0 nE uE gE phi B ↔
      ∀ t x,
        -(spatialDiv (fun τ y j ↦ eta * nE τ y * spatialPartial phi τ y j) t x +
          M ^ 2 * lam ^ 2 * eta *
            spatialLaplacian (fun τ y ↦ deriv (deriv (fun s ↦ phi s y)) τ) t x) =
          -(M ^ 2 * doubleTensorDiv (fun τ y a b ↦ nE τ y * uE τ y a * uE τ y b) t x) -
          T0 * spatialLaplacian nE t x -
          OmegaE * M ^ 2 *
            spatialDiv (fun τ y j ↦ nE τ y * crossProduct (uE τ y) (B τ y) j) t x -
          doubleTensorDiv (fun τ y a b ↦ ∫ v : Fin 3 → ℝ, v a * v b * gE τ y v) t x :=
  Iff.rfl

/-- Quasi-neutral elliptic limit (`λ = 0`) of the reformulated Poisson equation. -/
def QuasiNeutralElliptic3D (M eta OmegaE T0 : ℝ)
    (nE : ℝ → (Fin 3 → ℝ) → ℝ) (uE : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ)
    (gE : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ) (phi : ℝ → (Fin 3 → ℝ) → ℝ)
    (B : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ) : Prop :=
  ReformulatedPoisson3D M 0 eta OmegaE T0 nE uE gE phi B

theorem quasiNeutralElliptic3D_iff (M eta OmegaE T0 : ℝ)
    (nE : ℝ → (Fin 3 → ℝ) → ℝ) (uE : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ)
    (gE : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ) (phi : ℝ → (Fin 3 → ℝ) → ℝ)
    (B : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ) :
    QuasiNeutralElliptic3D M eta OmegaE T0 nE uE gE phi B ↔
      ReformulatedPoisson3D M 0 eta OmegaE T0 nE uE gE phi B :=
  Iff.rfl

end Continuous3D

/-! ### 4. Continuous 1D-1V Models, Hilbert Limit, and Augmented System -/

section Continuous1D

/-- Moment constraints on a 1D-1V microscopic perturbation `g_e`: `⟨g_e⟩ = 0` and `⟨v g_e⟩ = 0`. -/
def HasZeroMoments1D (gE : ℝ → ℝ → ℝ → ℝ) : Prop :=
  (∀ t x, (∫ v : ℝ, gE t x v) = 0) ∧
  (∀ t x, (∫ v : ℝ, v * gE t x v) = 0)

theorem hasZeroMoments1D_iff (gE : ℝ → ℝ → ℝ → ℝ) :
    HasZeroMoments1D gE ↔
      (∀ t x, (∫ v : ℝ, gE t x v) = 0) ∧
      (∀ t x, (∫ v : ℝ, v * gE t x v) = 0) :=
  Iff.rfl

/-- 1D-1V micro--macro system without magnetic field:
continuity, momentum, microscopic equation, and Poisson equation. -/
def SolvesMicroMacro1D (M lam eta kappa T0 : ℝ)
    (nE uE phi : ℝ → ℝ → ℝ) (gE : ℝ → ℝ → ℝ → ℝ)
    (nuEE : ℝ → ℝ → ℝ) (nI : ℝ → ℝ) : Prop :=
  (∀ t x, deriv (fun τ ↦ nE τ x) t + deriv (fun y ↦ nE t y * uE t y) x = 0) ∧
  (∀ t x,
    M ^ 2 * (deriv (fun τ ↦ nE τ x * uE τ x) t + deriv (fun y ↦ nE t y * uE t y ^ 2) x) +
      T0 * deriv (nE t) x - eta * nE t x * deriv (phi t) x =
      -(deriv (fun y ↦ ∫ v : ℝ, v ^ 2 * gE t y v) x)) ∧
  (∀ t x v,
    M * kappa * deriv (fun τ ↦ gE τ x v) t +
      kappa * maxwellianProjPerp1D (nE t x) (M * uE t x) T0
        (fun w ↦ w * (deriv (fun y ↦ gE t y w) x +
          deriv (fun y ↦ maxwellian1D (nE t y) (M * uE t y) T0 w) x)) v +
      kappa * eta * deriv (phi t) x * deriv (gE t x) v =
      -(M * nuEE t x * gE t x v)) ∧
  (∀ t x, -(lam ^ 2 * eta * deriv (deriv (phi t)) x) = nI x - nE t x)

theorem solvesMicroMacro1D_iff (M lam eta kappa T0 : ℝ)
    (nE uE phi : ℝ → ℝ → ℝ) (gE : ℝ → ℝ → ℝ → ℝ)
    (nuEE : ℝ → ℝ → ℝ) (nI : ℝ → ℝ) :
    SolvesMicroMacro1D M lam eta kappa T0 nE uE phi gE nuEE nI ↔
      (∀ t x, deriv (fun τ ↦ nE τ x) t + deriv (fun y ↦ nE t y * uE t y) x = 0) ∧
      (∀ t x,
        M ^ 2 * (deriv (fun τ ↦ nE τ x * uE τ x) t + deriv (fun y ↦ nE t y * uE t y ^ 2) x) +
          T0 * deriv (nE t) x - eta * nE t x * deriv (phi t) x =
          -(deriv (fun y ↦ ∫ v : ℝ, v ^ 2 * gE t y v) x)) ∧
      (∀ t x v,
        M * kappa * deriv (fun τ ↦ gE τ x v) t +
          kappa * maxwellianProjPerp1D (nE t x) (M * uE t x) T0
            (fun w ↦ w * (deriv (fun y ↦ gE t y w) x +
              deriv (fun y ↦ maxwellian1D (nE t y) (M * uE t y) T0 w) x)) v +
          kappa * eta * deriv (phi t) x * deriv (gE t x) v =
          -(M * nuEE t x * gE t x v)) ∧
      (∀ t x, -(lam ^ 2 * eta * deriv (deriv (phi t)) x) = nI x - nE t x) :=
  Iff.rfl

/-- Microscopic transport operator `T(g)(v) = -(I - Π_M)(v ∂_x g) + η E ∂_v g` in 1D-1V. -/
noncomputable def microTransport1D (M T0 eta n u E : ℝ)
    (dxG : ℝ → ℝ) (dvG : ℝ → ℝ) (v : ℝ) : ℝ :=
  -(maxwellianProjPerp1D n (M * u) T0 (fun w ↦ w * dxG w) v) + eta * E * dvG v

theorem microTransport1D_def (M T0 eta n u E : ℝ) (dxG dvG : ℝ → ℝ) :
    microTransport1D M T0 eta n u E dxG dvG =
      fun v ↦ -(maxwellianProjPerp1D n (M * u) T0 (fun w ↦ w * dxG w) v) + eta * E * dvG v :=
  funext fun _ ↦ by rw [microTransport1D]

@[simp, grind =]
theorem microTransport1D_apply (M T0 eta n u E : ℝ) (dxG dvG : ℝ → ℝ) (v : ℝ) :
    microTransport1D M T0 eta n u E dxG dvG v =
      -(maxwellianProjPerp1D n (M * u) T0 (fun w ↦ w * dxG w) v) + eta * E * dvG v := by
  rw [microTransport1D]

/-- Microscopic source term `S_e(v) = -(I - Π_M)(v ∂_x M_e)` in 1D-1V. -/
noncomputable def microSource1D (M T0 n u dxN dxU : ℝ) (v : ℝ) : ℝ :=
  -(maxwellianProjPerp1D n (M * u) T0
    (fun w ↦ w * ((dxN / n + M * dxU * (w - M * u) / T0) * maxwellian1D n (M * u) T0 w)) v)

theorem microSource1D_def (M T0 n u dxN dxU : ℝ) :
    microSource1D M T0 n u dxN dxU = fun v ↦
      -(maxwellianProjPerp1D n (M * u) T0
        (fun w ↦ w * ((dxN / n + M * dxU * (w - M * u) / T0) *
          maxwellian1D n (M * u) T0 w)) v) :=
  funext fun _ ↦ by rw [microSource1D]

@[simp, grind =]
theorem microSource1D_apply (M T0 n u dxN dxU v : ℝ) :
    microSource1D M T0 n u dxN dxU v =
      -(maxwellianProjPerp1D n (M * u) T0
        (fun w ↦ w * ((dxN / n + M * dxU * (w - M * u) / T0) *
          maxwellian1D n (M * u) T0 w)) v) := by
  rw [microSource1D]

/-- Formal `O(M^2)` Hilbert limit system in 1D-1V:
continuity, Boltzmann relation, first-order momentum balance, `g_e = 0`, and Poisson orders. -/
def SolvesHilbertLimit1D (lam eta T0 : ℝ) (nI : ℝ → ℝ)
    (n0 u0 phi0 n1 phi1 : ℝ → ℝ → ℝ) (gE : ℝ → ℝ → ℝ → ℝ) : Prop :=
  (∀ t x, deriv (fun τ ↦ n0 τ x) t + deriv (fun y ↦ n0 t y * u0 t y) x = 0) ∧
  (∀ t x, T0 * deriv (n0 t) x - eta * n0 t x * deriv (phi0 t) x = 0) ∧
  (∀ t x,
    deriv (fun τ ↦ n0 τ x * u0 τ x) t + deriv (fun y ↦ n0 t y * u0 t y ^ 2) x =
      eta * (n0 t x * deriv (phi1 t) x + n1 t x * deriv (phi0 t) x) -
        T0 * deriv (n1 t) x) ∧
  (∀ t x v, gE t x v = 0) ∧
  (∀ t x, -(lam ^ 2 * eta * deriv (deriv (phi0 t)) x) = nI x - n0 t x) ∧
  (∀ t x, -(lam ^ 2 * eta * deriv (deriv (phi1 t)) x) = -n1 t x)

theorem solvesHilbertLimit1D_iff (lam eta T0 : ℝ) (nI : ℝ → ℝ)
    (n0 u0 phi0 n1 phi1 : ℝ → ℝ → ℝ) (gE : ℝ → ℝ → ℝ → ℝ) :
    SolvesHilbertLimit1D lam eta T0 nI n0 u0 phi0 n1 phi1 gE ↔
      (∀ t x, deriv (fun τ ↦ n0 τ x) t + deriv (fun y ↦ n0 t y * u0 t y) x = 0) ∧
      (∀ t x, T0 * deriv (n0 t) x - eta * n0 t x * deriv (phi0 t) x = 0) ∧
      (∀ t x,
        deriv (fun τ ↦ n0 τ x * u0 τ x) t + deriv (fun y ↦ n0 t y * u0 t y ^ 2) x =
          eta * (n0 t x * deriv (phi1 t) x + n1 t x * deriv (phi0 t) x) -
            T0 * deriv (n1 t) x) ∧
      (∀ t x v, gE t x v = 0) ∧
      (∀ t x, -(lam ^ 2 * eta * deriv (deriv (phi0 t)) x) = nI x - n0 t x) ∧
      (∀ t x, -(lam ^ 2 * eta * deriv (deriv (phi1 t)) x) = -n1 t x) :=
  Iff.rfl

/-- Augmented 1D-1V micro--macro system with auxiliary field `L`:
wave equation for `n_e`, evolutionary momentum with `∂_x L`, rescaled balance `M^2 ∂_x L`,
microscopic equation, Poisson equation, and initial time-derivative compatibility. -/
def SolvesAugmentedMicroMacro1D (M lam eta kappa T0 : ℝ)
    (nE uE L phi : ℝ → ℝ → ℝ) (gE : ℝ → ℝ → ℝ → ℝ)
    (nuEE : ℝ → ℝ → ℝ) (nI : ℝ → ℝ) : Prop :=
  (∀ t x,
    deriv (deriv (fun τ ↦ nE τ x)) t -
      deriv (deriv (fun y ↦ nE t y * uE t y ^ 2 + L t y)) x = 0) ∧
  (∀ t x,
    deriv (fun τ ↦ nE τ x * uE τ x) t + deriv (fun y ↦ nE t y * uE t y ^ 2) x +
      deriv (L t) x = 0) ∧
  (∀ t x,
    M ^ 2 * deriv (L t) x =
      T0 * deriv (nE t) x - eta * nE t x * deriv (phi t) x +
        deriv (fun y ↦ ∫ v : ℝ, v ^ 2 * gE t y v) x) ∧
  (∀ t x v,
    M * deriv (fun τ ↦ gE τ x v) t + (M / kappa) * nuEE t x * gE t x v =
      -(maxwellianProjPerp1D (nE t x) (M * uE t x) T0
        (fun w ↦ w * deriv (fun y ↦ gE t y w) x) v) +
        eta * (-(deriv (phi t) x)) * deriv (gE t x) v -
        maxwellianProjPerp1D (nE t x) (M * uE t x) T0
          (fun w ↦ w * deriv (fun y ↦ maxwellian1D (nE t y) (M * uE t y) T0 w) x) v) ∧
  (∀ t x, -(lam ^ 2 * eta * deriv (deriv (phi t)) x) = nI x - nE t x) ∧
  (∀ x, deriv (fun τ ↦ nE τ x) 0 = -deriv (fun y ↦ nE 0 y * uE 0 y) x)

theorem solvesAugmentedMicroMacro1D_iff (M lam eta kappa T0 : ℝ)
    (nE uE L phi : ℝ → ℝ → ℝ) (gE : ℝ → ℝ → ℝ → ℝ)
    (nuEE : ℝ → ℝ → ℝ) (nI : ℝ → ℝ) :
    SolvesAugmentedMicroMacro1D M lam eta kappa T0 nE uE L phi gE nuEE nI ↔
      (∀ t x,
        deriv (deriv (fun τ ↦ nE τ x)) t -
          deriv (deriv (fun y ↦ nE t y * uE t y ^ 2 + L t y)) x = 0) ∧
      (∀ t x,
        deriv (fun τ ↦ nE τ x * uE τ x) t + deriv (fun y ↦ nE t y * uE t y ^ 2) x +
          deriv (L t) x = 0) ∧
      (∀ t x,
        M ^ 2 * deriv (L t) x =
          T0 * deriv (nE t) x - eta * nE t x * deriv (phi t) x +
            deriv (fun y ↦ ∫ v : ℝ, v ^ 2 * gE t y v) x) ∧
      (∀ t x v,
        M * deriv (fun τ ↦ gE τ x v) t + (M / kappa) * nuEE t x * gE t x v =
          -(maxwellianProjPerp1D (nE t x) (M * uE t x) T0
            (fun w ↦ w * deriv (fun y ↦ gE t y w) x) v) +
            eta * (-(deriv (phi t) x)) * deriv (gE t x) v -
            maxwellianProjPerp1D (nE t x) (M * uE t x) T0
              (fun w ↦ w * deriv (fun y ↦ maxwellian1D (nE t y) (M * uE t y) T0 w) x) v) ∧
      (∀ t x, -(lam ^ 2 * eta * deriv (deriv (phi t)) x) = nI x - nE t x) ∧
      (∀ x, deriv (fun τ ↦ nE τ x) 0 = -deriv (fun y ↦ nE 0 y * uE 0 y) x) :=
  Iff.rfl

/-- Formal `M = 0` limit of the augmented 1D-1V micro--macro system (with the corrected `+` sign
`η ∂_x(n_e ∂_x φ) = T_{e,0} ∂_{xx} n_e` in `\eqref{eq:aug:3:0}` obtained by differentiating the
spatial Boltzmann equilibrium `\eqref{eq:M0:2}`). -/
def SolvesAugmentedLimit1D (lam eta T0 : ℝ) (nI : ℝ → ℝ)
    (nE uE L phi : ℝ → ℝ → ℝ) (gE : ℝ → ℝ → ℝ → ℝ) : Prop :=
  (∀ t x,
    -(deriv (deriv (L t)) x) =
      -(deriv (deriv (fun τ ↦ nE τ x)) t) +
        deriv (deriv (fun y ↦ nE t y * uE t y ^ 2)) x) ∧
  (∀ t x,
    deriv (fun τ ↦ nE τ x * uE τ x) t + deriv (fun y ↦ nE t y * uE t y ^ 2) x +
      deriv (L t) x = 0) ∧
  (∀ t x, eta * deriv (fun y ↦ nE t y * deriv (phi t) y) x =
    T0 * deriv (deriv (nE t)) x) ∧
  (∀ t x v, gE t x v = 0) ∧
  (∀ t x, nE t x = nI x + lam ^ 2 * eta * deriv (deriv (phi t)) x)

theorem solvesAugmentedLimit1D_iff (lam eta T0 : ℝ) (nI : ℝ → ℝ)
    (nE uE L phi : ℝ → ℝ → ℝ) (gE : ℝ → ℝ → ℝ → ℝ) :
    SolvesAugmentedLimit1D lam eta T0 nI nE uE L phi gE ↔
      (∀ t x,
        -(deriv (deriv (L t)) x) =
          -(deriv (deriv (fun τ ↦ nE τ x)) t) +
            deriv (deriv (fun y ↦ nE t y * uE t y ^ 2)) x) ∧
      (∀ t x,
        deriv (fun τ ↦ nE τ x * uE τ x) t + deriv (fun y ↦ nE t y * uE t y ^ 2) x +
          deriv (L t) x = 0) ∧
      (∀ t x, eta * deriv (fun y ↦ nE t y * deriv (phi t) y) x =
        T0 * deriv (deriv (nE t)) x) ∧
      (∀ t x v, gE t x v = 0) ∧
      (∀ t x, nE t x = nI x + lam ^ 2 * eta * deriv (deriv (phi t)) x) :=
  Iff.rfl

end Continuous1D

/-! ### 5. Semi-Discrete AP and IMEX Time Discretizations -/

section SemiDiscrete

/-- Expanded explicit complement `(I - Π_{M^k}) f^k` in the semi-discrete microscopic step. -/
noncomputable def microProjPerpExpanded1D (M T0 nK uK : ℝ) (fK : ℝ → ℝ) (v : ℝ) : ℝ :=
  fK v + (maxwellian1D nK (M * uK) T0 v / nK) * (M * uK * ((v - M * uK) / T0) - 1) *
    (∫ w : ℝ, fK w) -
    ((v - M * uK) / (nK * T0)) * (∫ w : ℝ, w * fK w) * maxwellian1D nK (M * uK) T0 v

theorem microProjPerpExpanded1D_def (M T0 nK uK : ℝ) (fK : ℝ → ℝ) :
    microProjPerpExpanded1D M T0 nK uK fK = fun v ↦
      fK v + (maxwellian1D nK (M * uK) T0 v / nK) * (M * uK * ((v - M * uK) / T0) - 1) *
        (∫ w : ℝ, fK w) -
        ((v - M * uK) / (nK * T0)) * (∫ w : ℝ, w * fK w) * maxwellian1D nK (M * uK) T0 v :=
  funext fun _ ↦ by rw [microProjPerpExpanded1D]

@[simp, grind =]
theorem microProjPerpExpanded1D_apply (M T0 nK uK : ℝ) (fK : ℝ → ℝ) (v : ℝ) :
    microProjPerpExpanded1D M T0 nK uK fK v =
      fK v + (maxwellian1D nK (M * uK) T0 v / nK) * (M * uK * ((v - M * uK) / T0) - 1) *
        (∫ w : ℝ, fK w) -
        ((v - M * uK) / (nK * T0)) * (∫ w : ℝ, w * fK w) * maxwellian1D nK (M * uK) T0 v := by
  rw [microProjPerpExpanded1D]

/-- Right-hand side of the explicit semi-discrete microscopic update for `g_e^{k+1}`. -/
noncomputable def microStepRHS1D (M dt kappa eta T0 nK uK dxPhiK : ℝ)
    (gK : ℝ → ℝ → ℝ) (mK : ℝ → ℝ → ℝ) (x v : ℝ) : ℝ :=
  (kappa / dt) * gK x v -
    (kappa / M) * (eta * dxPhiK * deriv (gK x) v +
      maxwellianProjPerp1D nK (M * uK) T0
        (fun w ↦ w * (deriv (fun y ↦ gK y w) x + deriv (fun y ↦ mK y w) x)) v)

theorem microStepRHS1D_def (M dt kappa eta T0 nK uK dxPhiK : ℝ)
    (gK mK : ℝ → ℝ → ℝ) (x : ℝ) :
    microStepRHS1D M dt kappa eta T0 nK uK dxPhiK gK mK x = fun v ↦
      (kappa / dt) * gK x v -
        (kappa / M) * (eta * dxPhiK * deriv (gK x) v +
          maxwellianProjPerp1D nK (M * uK) T0
            (fun w ↦ w * (deriv (fun y ↦ gK y w) x + deriv (fun y ↦ mK y w) x)) v) :=
  funext fun _ ↦ by rw [microStepRHS1D]

@[simp, grind =]
theorem microStepRHS1D_apply (M dt kappa eta T0 nK uK dxPhiK : ℝ)
    (gK mK : ℝ → ℝ → ℝ) (x v : ℝ) :
    microStepRHS1D M dt kappa eta T0 nK uK dxPhiK gK mK x v =
      (kappa / dt) * gK x v -
        (kappa / M) * (eta * dxPhiK * deriv (gK x) v +
          maxwellianProjPerp1D nK (M * uK) T0
            (fun w ↦ w * (deriv (fun y ↦ gK y w) x + deriv (fun y ↦ mK y w) x)) v) := by
  rw [microStepRHS1D]

/-- Semi-discrete microscopic update `(κ/Δt + ν_ee) g_e^{k+1} = microStepRHS1D ...`. -/
def SolvesSemiDiscreteMicro1D (M dt kappa eta T0 : ℝ) (nuEE : ℝ → ℝ)
    (nK uK phiK : ℝ → ℝ) (gK gNext : ℝ → ℝ → ℝ) : Prop :=
  let mK : ℝ → ℝ → ℝ := fun y w ↦ maxwellian1D (nK y) (M * uK y) T0 w
  ∀ x v, (kappa / dt + nuEE x) * gNext x v =
    microStepRHS1D M dt kappa eta T0 (nK x) (uK x) (deriv phiK x) gK mK x v

theorem solvesSemiDiscreteMicro1D_iff (M dt kappa eta T0 : ℝ) (nuEE : ℝ → ℝ)
    (nK uK phiK : ℝ → ℝ) (gK gNext : ℝ → ℝ → ℝ) :
    SolvesSemiDiscreteMicro1D M dt kappa eta T0 nuEE nK uK phiK gK gNext ↔
      let mK : ℝ → ℝ → ℝ := fun y w ↦ maxwellian1D (nK y) (M * uK y) T0 w
      ∀ x v, (kappa / dt + nuEE x) * gNext x v =
        microStepRHS1D M dt kappa eta T0 (nK x) (uK x) (deriv phiK x) gK mK x v :=
  Iff.rfl

/-- Semi-discrete IMEX macroscopic step `(n_e^{k+1}, (n_e u_e)^{k+1}, φ^{k+1})`. -/
def SolvesSemiDiscreteIMEX1D (M dt lam eta T0 : ℝ) (nI nK nuK : ℝ → ℝ)
    (gNext : ℝ → ℝ → ℝ) (nNext nuNext phiNext : ℝ → ℝ) : Prop :=
  let momFluxK : ℝ → ℝ := fun y ↦ if nK y = 0 then 0 else nuK y ^ 2 / nK y
  let kineticPressNext : ℝ → ℝ := fun y ↦ ∫ v : ℝ, v ^ 2 * gNext y v
  (∀ x, nNext x = nK x - dt * deriv nuNext x) ∧
  (∀ x, nuNext x = nuK x - dt * deriv momFluxK x - dt * T0 * deriv nK x -
    (dt / M ^ 2) * ((1 - M ^ 2) * T0 * deriv nNext x - eta * nK x * deriv phiNext x) -
    (dt / M ^ 2) * deriv kineticPressNext x) ∧
  (∀ x, -(lam ^ 2 * eta * deriv (deriv phiNext) x) = nI x - nNext x)

theorem solvesSemiDiscreteIMEX1D_iff (M dt lam eta T0 : ℝ) (nI nK nuK : ℝ → ℝ)
    (gNext : ℝ → ℝ → ℝ) (nNext nuNext phiNext : ℝ → ℝ) :
    SolvesSemiDiscreteIMEX1D M dt lam eta T0 nI nK nuK gNext nNext nuNext phiNext ↔
      let momFluxK : ℝ → ℝ := fun y ↦ if nK y = 0 then 0 else nuK y ^ 2 / nK y
      let kineticPressNext : ℝ → ℝ := fun y ↦ ∫ v : ℝ, v ^ 2 * gNext y v
      (∀ x, nNext x = nK x - dt * deriv nuNext x) ∧
      (∀ x, nuNext x = nuK x - dt * deriv momFluxK x - dt * T0 * deriv nK x -
        (dt / M ^ 2) * ((1 - M ^ 2) * T0 * deriv nNext x - eta * nK x * deriv phiNext x) -
        (dt / M ^ 2) * deriv kineticPressNext x) ∧
      (∀ x, -(lam ^ 2 * eta * deriv (deriv phiNext) x) = nI x - nNext x) :=
  Iff.rfl

/-- Semi-discrete AP macroscopic step with auxiliary field `L^{k+1}`. -/
def SolvesSemiDiscreteAP1D (M dt lam eta T0 : ℝ) (nI nK nuK : ℝ → ℝ)
    (gNext : ℝ → ℝ → ℝ) (nNext nuNext LNext phiNext : ℝ → ℝ) : Prop :=
  let momFluxK : ℝ → ℝ := fun y ↦ if nK y = 0 then 0 else nuK y ^ 2 / nK y
  let kineticPressNext : ℝ → ℝ := fun y ↦ ∫ v : ℝ, v ^ 2 * gNext y v
  (∀ x, (dt ^ 2)⁻¹ * (nNext x - nK x) + dt⁻¹ * deriv nuK x - deriv (deriv momFluxK) x =
    -(deriv (deriv LNext) x)) ∧
  (∀ x, nuNext x = nuK x - dt * deriv momFluxK x + dt * deriv LNext x) ∧
  (∀ x, M ^ 2 * deriv (deriv LNext) x =
    -(1 - M ^ 2) * T0 * deriv (deriv nNext) x - M ^ 2 * T0 * deriv (deriv nK) x +
      eta * deriv (fun y ↦ nK y * deriv phiNext y) x - deriv (deriv kineticPressNext) x) ∧
  (∀ x, -(lam ^ 2 * eta * deriv (deriv phiNext) x) = nI x - nNext x)

theorem solvesSemiDiscreteAP1D_iff (M dt lam eta T0 : ℝ) (nI nK nuK : ℝ → ℝ)
    (gNext : ℝ → ℝ → ℝ) (nNext nuNext LNext phiNext : ℝ → ℝ) :
    SolvesSemiDiscreteAP1D M dt lam eta T0 nI nK nuK gNext nNext nuNext LNext phiNext ↔
      let momFluxK : ℝ → ℝ := fun y ↦ if nK y = 0 then 0 else nuK y ^ 2 / nK y
      let kineticPressNext : ℝ → ℝ := fun y ↦ ∫ v : ℝ, v ^ 2 * gNext y v
      (∀ x, (dt ^ 2)⁻¹ * (nNext x - nK x) + dt⁻¹ * deriv nuK x - deriv (deriv momFluxK) x =
        -(deriv (deriv LNext) x)) ∧
      (∀ x, nuNext x = nuK x - dt * deriv momFluxK x + dt * deriv LNext x) ∧
      (∀ x, M ^ 2 * deriv (deriv LNext) x =
        -(1 - M ^ 2) * T0 * deriv (deriv nNext) x - M ^ 2 * T0 * deriv (deriv nK) x +
          eta * deriv (fun y ↦ nK y * deriv phiNext y) x - deriv (deriv kineticPressNext) x) ∧
      (∀ x, -(lam ^ 2 * eta * deriv (deriv phiNext) x) = nI x - nNext x) :=
  Iff.rfl

/-- Semi-discrete `M = 0` AP limit system. -/
def SolvesSemiDiscreteAPLimit1D (dt lam eta T0 : ℝ) (nI nK nuK : ℝ → ℝ)
    (nNext nuNext LNext phiNext : ℝ → ℝ) (gNext : ℝ → ℝ → ℝ) : Prop :=
  let momFluxK : ℝ → ℝ := fun y ↦ if nK y = 0 then 0 else nuK y ^ 2 / nK y
  (∀ x, (dt ^ 2)⁻¹ * (nNext x - nK x) + dt⁻¹ * deriv nuK x - deriv (deriv momFluxK) x =
    -(deriv (deriv LNext) x)) ∧
  (∀ x, nuNext x = nuK x - dt * deriv momFluxK x + dt * deriv LNext x) ∧
  (∀ x, T0 * deriv (deriv nNext) x = eta * deriv (fun y ↦ nK y * deriv phiNext y) x) ∧
  (∀ x, -(lam ^ 2 * eta * deriv (deriv phiNext) x) = nI x - nNext x) ∧
  (∀ x v, gNext x v = 0)

theorem solvesSemiDiscreteAPLimit1D_iff (dt lam eta T0 : ℝ) (nI nK nuK : ℝ → ℝ)
    (nNext nuNext LNext phiNext : ℝ → ℝ) (gNext : ℝ → ℝ → ℝ) :
    SolvesSemiDiscreteAPLimit1D dt lam eta T0 nI nK nuK nNext nuNext LNext phiNext gNext ↔
      let momFluxK : ℝ → ℝ := fun y ↦ if nK y = 0 then 0 else nuK y ^ 2 / nK y
      (∀ x, (dt ^ 2)⁻¹ * (nNext x - nK x) + dt⁻¹ * deriv nuK x - deriv (deriv momFluxK) x =
        -(deriv (deriv LNext) x)) ∧
      (∀ x, nuNext x = nuK x - dt * deriv momFluxK x + dt * deriv LNext x) ∧
      (∀ x, T0 * deriv (deriv nNext) x = eta * deriv (fun y ↦ nK y * deriv phiNext y) x) ∧
      (∀ x, -(lam ^ 2 * eta * deriv (deriv phiNext) x) = nI x - nNext x) ∧
      (∀ x v, gNext x v = 0) :=
  Iff.rfl

end SemiDiscrete

/-! ### 6. Fully Discrete Staggered / Lax--Friedrichs Discretizations -/

section FullyDiscrete

/-- Fully discrete microscopic update at time step `k` on spatial grid `ZMod Nx` and
velocity grid `Fin (Nv + 2)` using `NumericalAnalysis.lfVelDiv`. -/
noncomputable def fullyDiscreteMicroStep {Nx Nv : ℕ} (M dt dv kappa alphaV : ℝ)
    (nuEE E fLeft fRight : ZMod Nx → ℝ)
    (velAdvTerm : ZMod Nx → Fin (Nv + 2) → ℝ)
    (gK : ZMod Nx → Fin (Nv + 2) → ℝ) (i : ZMod Nx) (j : Fin (Nv + 2)) : ℝ :=
  ((kappa / dt) * gK i j -
    (kappa / M) * lfVelDiv dv (E i) alphaV (fLeft i) (fRight i) (gK i) j -
    (kappa / M) * velAdvTerm i j) / (kappa / dt + nuEE i)

theorem fullyDiscreteMicroStep_def {Nx Nv : ℕ} (M dt dv kappa alphaV : ℝ)
    (nuEE E fLeft fRight : ZMod Nx → ℝ) (velAdvTerm : ZMod Nx → Fin (Nv + 2) → ℝ)
    (gK : ZMod Nx → Fin (Nv + 2) → ℝ) (i : ZMod Nx) :
    fullyDiscreteMicroStep M dt dv kappa alphaV nuEE E fLeft fRight velAdvTerm gK i =
      fun j ↦ ((kappa / dt) * gK i j -
        (kappa / M) * lfVelDiv dv (E i) alphaV (fLeft i) (fRight i) (gK i) j -
        (kappa / M) * velAdvTerm i j) / (kappa / dt + nuEE i) :=
  funext fun _ ↦ by rw [fullyDiscreteMicroStep]

@[simp, grind =]
theorem fullyDiscreteMicroStep_apply {Nx Nv : ℕ} (M dt dv kappa alphaV : ℝ)
    (nuEE E fLeft fRight : ZMod Nx → ℝ) (velAdvTerm : ZMod Nx → Fin (Nv + 2) → ℝ)
    (gK : ZMod Nx → Fin (Nv + 2) → ℝ) (i : ZMod Nx) (j : Fin (Nv + 2)) :
    fullyDiscreteMicroStep M dt dv kappa alphaV nuEE E fLeft fRight velAdvTerm gK i j =
      ((kappa / dt) * gK i j -
        (kappa / M) * lfVelDiv dv (E i) alphaV (fLeft i) (fRight i) (gK i) j -
        (kappa / M) * velAdvTerm i j) / (kappa / dt + nuEE i) := by
  rw [fullyDiscreteMicroStep]

/-- Known density-equation RHS vector `b_1^k` in the fully discrete AP block system. -/
noncomputable def fullyDiscreteRHS1 {N : ℕ} (dx dt : ℝ)
    (nK nuK qK : ZMod N → ℝ) : ZMod N → ℝ :=
  fun i ↦ -(nK i / dt ^ 2) + (1 / dt) * staggeredDiv1D dx nuK i - staggeredDiv1D dx qK i

theorem fullyDiscreteRHS1_def {N : ℕ} (dx dt : ℝ) (nK nuK qK : ZMod N → ℝ) :
    fullyDiscreteRHS1 dx dt nK nuK qK =
      fun i ↦ -(nK i / dt ^ 2) + (1 / dt) * staggeredDiv1D dx nuK i - staggeredDiv1D dx qK i :=
  funext fun _ ↦ by rw [fullyDiscreteRHS1]

@[simp, grind =]
theorem fullyDiscreteRHS1_apply {N : ℕ} (dx dt : ℝ) (nK nuK qK : ZMod N → ℝ) (i : ZMod N) :
    fullyDiscreteRHS1 dx dt nK nuK qK i =
      -(nK i / dt ^ 2) + (1 / dt) * staggeredDiv1D dx nuK i - staggeredDiv1D dx qK i := by
  rw [fullyDiscreteRHS1]

/-- Known momentum-equation RHS vector `b_2^k` in the fully discrete AP block system. -/
noncomputable def fullyDiscreteRHS2 {N : ℕ} (M dx T0 : ℝ)
    (nK gammaNext : ZMod N → ℝ) : ZMod N → ℝ :=
  fun i ↦ -(M ^ 2 * T0 * staggeredLaplacian dx nK i) - staggeredLaplacian dx gammaNext i

theorem fullyDiscreteRHS2_def {N : ℕ} (M dx T0 : ℝ) (nK gammaNext : ZMod N → ℝ) :
    fullyDiscreteRHS2 M dx T0 nK gammaNext =
      fun i ↦ -(M ^ 2 * T0 * staggeredLaplacian dx nK i) - staggeredLaplacian dx gammaNext i :=
  funext fun _ ↦ by rw [fullyDiscreteRHS2]

@[simp, grind =]
theorem fullyDiscreteRHS2_apply {N : ℕ} (M dx T0 : ℝ) (nK gammaNext : ZMod N → ℝ)
    (i : ZMod N) :
    fullyDiscreteRHS2 M dx T0 nK gammaNext i =
      -(M ^ 2 * T0 * staggeredLaplacian dx nK i) - staggeredLaplacian dx gammaNext i := by
  rw [fullyDiscreteRHS2]

/-- Fully discrete AP macroscopic step on periodic grid `ZMod N`: solves the `3 × 3`
`augmentedBlock3x3` system for `(L^{k+1}, n_e^{k+1}, φ^{k+1})` and updates momentum via
`G_h L^{k+1}`. -/
def SolvesFullyDiscreteAP {N : ℕ} [NeZero N] (M dt dx lam eta T0 : ℝ)
    (nI nK nuK qK gammaNext : ZMod N → ℝ)
    (LNext nNext phiNext nuNext : ZMod N → ℝ) : Prop :=
  augmentedBlock3x3 (staggeredLaplacianMatrix N dx) (varCoeffEllipticMatrix N dx nK)
      M dt T0 eta lam *ᵥ
    Sum.elim LNext (Sum.elim nNext phiNext) =
    Sum.elim (fullyDiscreteRHS1 dx dt nK nuK qK)
      (Sum.elim (fullyDiscreteRHS2 M dx T0 nK gammaNext) nI) ∧
  nuNext = nuK - dt • qK + dt • staggeredGrad dx LNext

theorem solvesFullyDiscreteAP_iff {N : ℕ} [NeZero N] (M dt dx lam eta T0 : ℝ)
    (nI nK nuK qK gammaNext : ZMod N → ℝ)
    (LNext nNext phiNext nuNext : ZMod N → ℝ) :
    SolvesFullyDiscreteAP M dt dx lam eta T0 nI nK nuK qK gammaNext
        LNext nNext phiNext nuNext ↔
      augmentedBlock3x3 (staggeredLaplacianMatrix N dx) (varCoeffEllipticMatrix N dx nK)
          M dt T0 eta lam *ᵥ
        Sum.elim LNext (Sum.elim nNext phiNext) =
        Sum.elim (fullyDiscreteRHS1 dx dt nK nuK qK)
          (Sum.elim (fullyDiscreteRHS2 M dx T0 nK gammaNext) nI) ∧
      nuNext = nuK - dt • qK + dt • staggeredGrad dx LNext :=
  Iff.rfl

/-- Fully discrete AP-post scheme on `ZMod N`: solves the reduced `2 × 2` `reducedBlock2x2`
system for `(n_e^{k+1}, φ^{k+1})`, recovers `L^{k+1}` from the first block row, and updates
momentum via `G_h L^{k+1}`. -/
def SolvesFullyDiscreteAPPost {N : ℕ} [NeZero N] (M dt dx lam eta T0 : ℝ)
    (nI nK nuK qK gammaNext : ZMod N → ℝ)
    (LNext nNext phiNext nuNext : ZMod N → ℝ) : Prop :=
  let b1 := fullyDiscreteRHS1 dx dt nK nuK qK
  let b2 := fullyDiscreteRHS2 M dx T0 nK gammaNext
  reducedBlock2x2 (staggeredLaplacianMatrix N dx) (varCoeffEllipticMatrix N dx nK)
      M dt T0 eta lam *ᵥ
    Sum.elim nNext phiNext = Sum.elim (-(M ^ 2 • b1) - b2) nI ∧
  (-(staggeredLaplacianMatrix N dx) *ᵥ LNext - (dt ^ 2)⁻¹ • nNext = b1) ∧
  nuNext = nuK - dt • qK + dt • staggeredGrad dx LNext

theorem solvesFullyDiscreteAPPost_iff {N : ℕ} [NeZero N] (M dt dx lam eta T0 : ℝ)
    (nI nK nuK qK gammaNext : ZMod N → ℝ)
    (LNext nNext phiNext nuNext : ZMod N → ℝ) :
    SolvesFullyDiscreteAPPost M dt dx lam eta T0 nI nK nuK qK gammaNext
        LNext nNext phiNext nuNext ↔
      let b1 := fullyDiscreteRHS1 dx dt nK nuK qK
      let b2 := fullyDiscreteRHS2 M dx T0 nK gammaNext
      reducedBlock2x2 (staggeredLaplacianMatrix N dx) (varCoeffEllipticMatrix N dx nK)
          M dt T0 eta lam *ᵥ
        Sum.elim nNext phiNext = Sum.elim (-(M ^ 2 • b1) - b2) nI ∧
      (-(staggeredLaplacianMatrix N dx) *ᵥ LNext - (dt ^ 2)⁻¹ • nNext = b1) ∧
      nuNext = nuK - dt • qK + dt • staggeredGrad dx LNext :=
  Iff.rfl

/-- Fully discrete IMEX scheme on `ZMod N`: solves the same `2 × 2` `reducedBlock2x2`
density--potential system and updates momentum directly with the `1/M^2` force balance. -/
def SolvesFullyDiscreteIMEX {N : ℕ} [NeZero N] (M dt dx lam eta T0 : ℝ)
    (nI nK nuK qK gammaNext : ZMod N → ℝ)
    (nNext phiNext nuNext : ZMod N → ℝ) : Prop :=
  let b1 := fullyDiscreteRHS1 dx dt nK nuK qK
  let b2 := fullyDiscreteRHS2 M dx T0 nK gammaNext
  reducedBlock2x2 (staggeredLaplacianMatrix N dx) (varCoeffEllipticMatrix N dx nK)
      M dt T0 eta lam *ᵥ
    Sum.elim nNext phiNext = Sum.elim (-(M ^ 2 • b1) - b2) nI ∧
  nuNext = nuK - dt • qK - dt • T0 • staggeredGrad dx nK -
    (dt / M ^ 2) • (((1 - M ^ 2) * T0) • staggeredGrad dx nNext -
      eta • (faceAvg nK * staggeredGrad dx phiNext) + staggeredGrad dx gammaNext)

theorem solvesFullyDiscreteIMEX_iff {N : ℕ} [NeZero N] (M dt dx lam eta T0 : ℝ)
    (nI nK nuK qK gammaNext : ZMod N → ℝ)
    (nNext phiNext nuNext : ZMod N → ℝ) :
    SolvesFullyDiscreteIMEX M dt dx lam eta T0 nI nK nuK qK gammaNext
        nNext phiNext nuNext ↔
      let b1 := fullyDiscreteRHS1 dx dt nK nuK qK
      let b2 := fullyDiscreteRHS2 M dx T0 nK gammaNext
      reducedBlock2x2 (staggeredLaplacianMatrix N dx) (varCoeffEllipticMatrix N dx nK)
          M dt T0 eta lam *ᵥ
        Sum.elim nNext phiNext = Sum.elim (-(M ^ 2 • b1) - b2) nI ∧
      nuNext = nuK - dt • qK - dt • T0 • staggeredGrad dx nK -
        (dt / M ^ 2) • (((1 - M ^ 2) * T0) • staggeredGrad dx nNext -
          eta • (faceAvg nK * staggeredGrad dx phiNext) + staggeredGrad dx gammaNext) :=
  Iff.rfl

end FullyDiscrete

end Papers.arxiv_2608_07197
