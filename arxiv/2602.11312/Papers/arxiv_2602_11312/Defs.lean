module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. A. Rego-Monteiro, E. M. F. Curado, "A
   Nonlinear $q$-Deformed Schrödinger Equation", arXiv:2602.11312 (v1),
   https://arxiv.org/abs/2602.11312, DOI: https://doi.org/10.1016/j.physleta.2025.131100. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2602_11312/README.md.
-/

public import PaperLib.Analysis.QCalculus.PowerDerivative
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Basic.Complex.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Core Definitions for the Nonlinear $q$-Deformed Schrödinger Equation

Defines the spatial differential operators (`spacePartial`, `spaceGrad`, `spaceDiv`, `vecDot`,
`spaceLaplacian`) on `EuclideanSpace ℝ (Fin d)`, the $q$-deformed Schrödinger Lagrangian and PDE
in both power-derivative and modulus-factor forms, the $U(1)$ gauge-covariant derivatives and
electromagnetic Lagrangian, the deformed probability density and current, the energy density and
flux, and the momentum density and kinetic stress terms of Rego-Monteiro and Curado.

## Main declarations

- `Papers.arxiv_2602_11312.spacePartial`, `spaceGrad`, `spaceDiv`, `vecDot`, `spaceLaplacian`:
  spatial differential operators on `EuclideanSpace ℝ (Fin d)`.
- `Papers.arxiv_2602_11312.qSchrodingerLagrangian` and `qSchrodingerLagrangianExpanded`:
  deformed Schrödinger Lagrangian densities.
- `Papers.arxiv_2602_11312.IsQSchrodingerSolution` and `IsQSchrodingerProperSolution`:
  the nonlinear $q$-deformed Schrödinger equation in power-derivative and modulus-factor forms.
- `Papers.arxiv_2602_11312.covariantSpaceGrad`, `covariantTimeDeriv`,
  `gaugedQSchrodingerLagrangian`: electromagnetic covariant derivatives and locally gauge-invariant
  Lagrangian.
- `Papers.arxiv_2602_11312.qProbDensity`, `qProbCurrent`: deformed probability density
  $\rho = (\Psi^* \Psi)^q$ and probability current $\vec{j}$.
- `Papers.arxiv_2602_11312.qEnergyDensity`, `faultyEnergyDensity`, `qEnergyCurrent`:
  energy density $\mathcal{H} = \frac{\hbar^2}{2m}\vec{\nabla}\Psi^* \cdot \vec{\nabla}\Psi +
  V\Psi^*\Psi$, the unconjugated variant $\frac{\hbar^2}{2m}\vec{\nabla}\Psi \cdot
  \vec{\nabla}\Psi + V\Psi^*\Psi$ (as printed in Eq. (33)), and the energy flux vector.
- `Papers.arxiv_2602_11312.qMomentumDensity`, `qMomentumCurrent`, `faultyMomentumCurrent`,
  `kineticEnergyDensity`: momentum density, momentum flux (both with the physical $\hbar^2/(2m)$
  prefactor and the unscaled variant printed in Eq. (50)), and kinetic energy density.

## Source correspondence

- `RegoMonteiro_Curado-PLA.tex` (`arXiv:2602.11312v1`), Sections 3–4 (Eqs. (8)–(10), (12)–(13),
  (16), (18)–(19), (33)–(35), (42), (44), and (49)–(50)).
-/

public section

namespace Papers.arxiv_2602_11312

open Complex InnerProductSpace

/-- Canonical $i$-th basis vector of `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def spaceBasis (d : ℕ) (i : Fin d) : EuclideanSpace ℝ (Fin d) :=
  EuclideanSpace.basisFun (Fin d) ℝ i

/-- Definitional unfolding of `spaceBasis`. -/
theorem spaceBasis_def (d : ℕ) (i : Fin d) :
    spaceBasis d i = EuclideanSpace.basisFun (Fin d) ℝ i := by
  unfold spaceBasis
  rfl

/-- Spatial partial derivative $\partial_{x_i} \psi(x)$ of $\psi : \mathbb{R}^d \to \mathbb{C}$
along the $i$-th canonical basis vector. -/
noncomputable def spacePartial {d : ℕ} (i : Fin d) (ψ : EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  fderiv ℝ ψ x (spaceBasis d i)

/-- Definitional unfolding of `spacePartial`. -/
theorem spacePartial_def {d : ℕ} (i : Fin d) (ψ : EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) :
    spacePartial i ψ x = fderiv ℝ ψ x (spaceBasis d i) := by
  unfold spacePartial
  rfl

/-- Spatial gradient $\vec{\nabla}\psi(x) = (\partial_{x_1}\psi(x), \dots, \partial_{x_d}\psi(x))$
on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def spaceGrad {d : ℕ} (ψ : EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) : Fin d → ℂ :=
  fun i ↦ spacePartial i ψ x

/-- Definitional unfolding of `spaceGrad`. -/
theorem spaceGrad_def {d : ℕ} (ψ : EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) :
    spaceGrad ψ x = fun i ↦ spacePartial i ψ x := by
  unfold spaceGrad
  rfl

@[simp, grind =]
theorem spaceGrad_apply {d : ℕ} (ψ : EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    spaceGrad ψ x i = spacePartial i ψ x := by
  rw [spaceGrad_def]

/-- Spatial divergence $\vec{\nabla} \cdot \vec{F}(x) = \sum_{i=1}^d \partial_{x_i} F_i(x)$
of a complex vector field on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def spaceDiv {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → Fin d → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∑ i : Fin d, spacePartial i (fun y ↦ F y i) x

/-- Definitional unfolding of `spaceDiv`. -/
theorem spaceDiv_def {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → Fin d → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) :
    spaceDiv F x = ∑ i : Fin d, spacePartial i (fun y ↦ F y i) x := by
  unfold spaceDiv
  rfl

/-- Euclidean dot product $\vec{u} \cdot \vec{v} = \sum_{i=1}^d u_i v_i$ in $\mathbb{C}^d$. -/
def vecDot {d : ℕ} (u v : Fin d → ℂ) : ℂ :=
  ∑ i : Fin d, u i * v i

/-- Definitional unfolding of `vecDot`. -/
theorem vecDot_def {d : ℕ} (u v : Fin d → ℂ) :
    vecDot u v = ∑ i : Fin d, u i * v i := by
  unfold vecDot
  rfl

/-- Partial time derivative $\partial_t \Psi(x, t)$. -/
noncomputable def timeDeriv {d : ℕ} (Ψ : EuclideanSpace ℝ (Fin d) → ℝ → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℂ :=
  deriv (fun s ↦ Ψ x s) t

/-- Definitional unfolding of `timeDeriv`. -/
theorem timeDeriv_def {d : ℕ} (Ψ : EuclideanSpace ℝ (Fin d) → ℝ → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    timeDeriv Ψ x t = deriv (fun s ↦ Ψ x s) t := by
  unfold timeDeriv
  rfl

/-- Spatial Laplacian $\nabla^2 \psi(x) = \Delta \psi(x)$ on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def spaceLaplacian {d : ℕ} (ψ : EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  Laplacian.laplacian ψ x

/-- Definitional unfolding of `spaceLaplacian`. -/
theorem spaceLaplacian_def {d : ℕ} (ψ : EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) :
    spaceLaplacian ψ x = Laplacian.laplacian ψ x := by
  unfold spaceLaplacian
  rfl

/-- Complex conjugation commutes with `spacePartial`. -/
theorem spacePartial_conj {d : ℕ} (i : Fin d) (ψ : EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) :
    spacePartial i (fun y ↦ star (ψ y)) x = star (spacePartial i ψ x) := by
  rw [spacePartial_def, spacePartial_def]
  have hstar : (fun y ↦ star (ψ y)) = (Complex.conjCLE : ℂ →L[ℝ] ℂ) ∘ ψ := rfl
  by_cases hψ : DifferentiableAt ℝ ψ x
  · rw [hstar, ((Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp x hψ.hasFDerivAt).fderiv]
    rfl
  · have hnot : ¬ DifferentiableAt ℝ ((Complex.conjCLE : ℂ →L[ℝ] ℂ) ∘ ψ) x := by
      intro hd
      have hback : DifferentiableAt ℝ
          ((Complex.conjCLE : ℂ →L[ℝ] ℂ) ∘ ((Complex.conjCLE : ℂ →L[ℝ] ℂ) ∘ ψ)) x :=
        (Complex.conjCLE : ℂ →L[ℝ] ℂ).differentiableAt.comp x hd
      have hid :
          ((Complex.conjCLE : ℂ →L[ℝ] ℂ) ∘ ((Complex.conjCLE : ℂ →L[ℝ] ℂ) ∘ ψ)) = ψ := by
        ext y
        simp
      rw [hid] at hback
      exact hψ hback
    rw [hstar, fderiv_zero_of_not_differentiableAt hψ, fderiv_zero_of_not_differentiableAt hnot]
    simp

/-- On `EuclideanSpace ℝ (Fin d)`, the spatial Laplacian equals the sum of iterated partial
derivatives $\sum_{i=1}^d \partial_{x_i}^2 \psi(x)$ whenever `fderiv ℝ ψ` is differentiable at
$x$. -/
theorem spaceLaplacian_eq_sum_spacePartial {d : ℕ} {ψ : EuclideanSpace ℝ (Fin d) → ℂ}
    {x : EuclideanSpace ℝ (Fin d)} (hψ : DifferentiableAt ℝ (fderiv ℝ ψ) x) :
    spaceLaplacian ψ x = ∑ i : Fin d, spacePartial i (fun y ↦ spacePartial i ψ y) x := by
  rw [spaceLaplacian_def]
  simp only [spacePartial_def, spaceBasis_def]
  exact TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin d) ℝ) hψ

/-- Nonlinear $q$-deformed Schrödinger Lagrangian density
$\mathcal{L} = i\hbar \Psi^{*q} \mathbb{D}^{(q)}_t \Psi - \frac{\hbar^2}{2m}
\vec{\nabla}\Psi^* \cdot \vec{\nabla}\Psi - V(\vec{x}) \Psi^* \Psi$. -/
noncomputable def qSchrodingerLagrangian {d : ℕ} (hbar m q : ℝ)
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (Ψ : EuclideanSpace ℝ (Fin d) → ℝ → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℂ :=
  Complex.I * (hbar : ℂ) * (star (Ψ x t) ^ (q : ℂ)) *
      QCalculus.cpowerDeriv q (fun s ↦ Ψ x s) t -
    ((hbar ^ 2 / (2 * m) : ℝ) : ℂ) *
      vecDot (spaceGrad (fun y ↦ star (Ψ y t)) x) (spaceGrad (fun y ↦ Ψ y t) x) -
    (V x : ℂ) * (star (Ψ x t) * Ψ x t)

/-- Definitional unfolding of `qSchrodingerLagrangian`. -/
theorem qSchrodingerLagrangian_def {d : ℕ} (hbar m q : ℝ)
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (Ψ : EuclideanSpace ℝ (Fin d) → ℝ → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    qSchrodingerLagrangian hbar m q V Ψ x t =
      Complex.I * (hbar : ℂ) * (star (Ψ x t) ^ (q : ℂ)) *
          QCalculus.cpowerDeriv q (fun s ↦ Ψ x s) t -
        ((hbar ^ 2 / (2 * m) : ℝ) : ℂ) *
          vecDot (spaceGrad (fun y ↦ star (Ψ y t)) x) (spaceGrad (fun y ↦ Ψ y t) x) -
        (V x : ℂ) * (star (Ψ x t) * Ψ x t) := by
  unfold qSchrodingerLagrangian
  rfl

/-- Expanded form of the deformed Lagrangian density
$\mathcal{L} = \frac{i\hbar}{q} \Psi^{*q} \partial_t(\Psi^q) - \frac{\hbar^2}{2m}
\vec{\nabla}\Psi^* \cdot \vec{\nabla}\Psi - V(\vec{x}) \Psi^* \Psi$. -/
noncomputable def qSchrodingerLagrangianExpanded {d : ℕ} (hbar m q : ℝ)
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (Ψ : EuclideanSpace ℝ (Fin d) → ℝ → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℂ :=
  (Complex.I * (hbar : ℂ) / (q : ℂ)) * (star (Ψ x t) ^ (q : ℂ)) *
      deriv (fun s ↦ (Ψ x s) ^ (q : ℂ)) t -
    ((hbar ^ 2 / (2 * m) : ℝ) : ℂ) *
      vecDot (spaceGrad (fun y ↦ star (Ψ y t)) x) (spaceGrad (fun y ↦ Ψ y t) x) -
    (V x : ℂ) * (star (Ψ x t) * Ψ x t)

/-- Definitional unfolding of `qSchrodingerLagrangianExpanded`. -/
theorem qSchrodingerLagrangianExpanded_def {d : ℕ} (hbar m q : ℝ)
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (Ψ : EuclideanSpace ℝ (Fin d) → ℝ → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    qSchrodingerLagrangianExpanded hbar m q V Ψ x t =
      (Complex.I * (hbar : ℂ) / (q : ℂ)) * (star (Ψ x t) ^ (q : ℂ)) *
          deriv (fun s ↦ (Ψ x s) ^ (q : ℂ)) t -
        ((hbar ^ 2 / (2 * m) : ℝ) : ℂ) *
          vecDot (spaceGrad (fun y ↦ star (Ψ y t)) x) (spaceGrad (fun y ↦ Ψ y t) x) -
        (V x : ℂ) * (star (Ψ x t) * Ψ x t) := by
  unfold qSchrodingerLagrangianExpanded
  rfl

/-- The nonlinear $q$-deformed Schrödinger equation in power-derivative form:
$i\hbar \partial_t(\Psi^q) + \frac{\hbar^2}{2m} \Psi^{*(1-q)} \nabla^2 \Psi -
V(\vec{x}) \Psi^{*(1-q)} \Psi = 0$. -/
def IsQSchrodingerSolution {d : ℕ} (hbar m q : ℝ)
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (Ψ : EuclideanSpace ℝ (Fin d) → ℝ → ℂ) : Prop :=
  ∀ (x : EuclideanSpace ℝ (Fin d)) (t : ℝ),
    Complex.I * (hbar : ℂ) * deriv (fun s ↦ (Ψ x s) ^ (q : ℂ)) t +
      ((hbar ^ 2 / (2 * m) : ℝ) : ℂ) * (star (Ψ x t) ^ ((1 - q : ℝ) : ℂ)) *
        spaceLaplacian (fun y ↦ Ψ y t) x -
      (V x : ℂ) * (star (Ψ x t) ^ ((1 - q : ℝ) : ℂ)) * Ψ x t = 0

/-- Definitional unfolding of `IsQSchrodingerSolution`. -/
theorem isQSchrodingerSolution_def {d : ℕ} (hbar m q : ℝ)
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (Ψ : EuclideanSpace ℝ (Fin d) → ℝ → ℂ) :
    IsQSchrodingerSolution hbar m q V Ψ ↔
      ∀ (x : EuclideanSpace ℝ (Fin d)) (t : ℝ),
        Complex.I * (hbar : ℂ) * deriv (fun s ↦ (Ψ x s) ^ (q : ℂ)) t +
          ((hbar ^ 2 / (2 * m) : ℝ) : ℂ) * (star (Ψ x t) ^ ((1 - q : ℝ) : ℂ)) *
            spaceLaplacian (fun y ↦ Ψ y t) x -
          (V x : ℂ) * (star (Ψ x t) ^ ((1 - q : ℝ) : ℂ)) * Ψ x t = 0 := by
  unfold IsQSchrodingerSolution
  rfl

/-- Nonlinear modulus factor $f \equiv (\Psi^* \Psi)^{1-q} = (\|\Psi\|^2)^{1-q}$. -/
noncomputable def qModulusFactor {d : ℕ} (q : ℝ) (Ψ : EuclideanSpace ℝ (Fin d) → ℝ → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  (‖Ψ x t‖ ^ 2) ^ (1 - q)

/-- Definitional unfolding of `qModulusFactor`. -/
theorem qModulusFactor_def {d : ℕ} (q : ℝ) (Ψ : EuclideanSpace ℝ (Fin d) → ℝ → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    qModulusFactor q Ψ x t = (‖Ψ x t‖ ^ 2) ^ (1 - q) := by
  unfold qModulusFactor
  rfl

/-- The nonlinear $q$-deformed Schrödinger equation in modulus-factor form:
$i q \hbar \partial_t \Psi + \frac{\hbar^2}{2m} f \nabla^2 \Psi - V f \Psi = 0$ with
$f = (\Psi^* \Psi)^{1-q}$. -/
def IsQSchrodingerProperSolution {d : ℕ} (hbar m q : ℝ)
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (Ψ : EuclideanSpace ℝ (Fin d) → ℝ → ℂ) : Prop :=
  ∀ (x : EuclideanSpace ℝ (Fin d)) (t : ℝ),
    Complex.I * (q : ℂ) * (hbar : ℂ) * timeDeriv Ψ x t +
      ((hbar ^ 2 / (2 * m) : ℝ) : ℂ) * (qModulusFactor q Ψ x t : ℂ) *
        spaceLaplacian (fun y ↦ Ψ y t) x -
      (V x : ℂ) * (qModulusFactor q Ψ x t : ℂ) * Ψ x t = 0

/-- Definitional unfolding of `IsQSchrodingerProperSolution`. -/
theorem isQSchrodingerProperSolution_def {d : ℕ} (hbar m q : ℝ)
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (Ψ : EuclideanSpace ℝ (Fin d) → ℝ → ℂ) :
    IsQSchrodingerProperSolution hbar m q V Ψ ↔
      ∀ (x : EuclideanSpace ℝ (Fin d)) (t : ℝ),
        Complex.I * (q : ℂ) * (hbar : ℂ) * timeDeriv Ψ x t +
          ((hbar ^ 2 / (2 * m) : ℝ) : ℂ) * (qModulusFactor q Ψ x t : ℂ) *
            spaceLaplacian (fun y ↦ Ψ y t) x -
          (V x : ℂ) * (qModulusFactor q Ψ x t : ℂ) * Ψ x t = 0 := by
  unfold IsQSchrodingerProperSolution
  rfl

/-- Spatial electromagnetic covariant derivative
$\vec{\mathcal{D}}\psi = (\vec{\nabla} - i e \vec{A})\psi$. -/
noncomputable def covariantSpaceGrad {d : ℕ} (e : ℝ)
    (A : EuclideanSpace ℝ (Fin d) → ℝ → Fin d → ℝ)
    (ψ : EuclideanSpace ℝ (Fin d) → ℂ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : Fin d → ℂ :=
  fun i ↦ spacePartial i ψ x - Complex.I * (e : ℂ) * (A x t i : ℂ) * ψ x

/-- Definitional unfolding of `covariantSpaceGrad`. -/
theorem covariantSpaceGrad_def {d : ℕ} (e : ℝ)
    (A : EuclideanSpace ℝ (Fin d) → ℝ → Fin d → ℝ)
    (ψ : EuclideanSpace ℝ (Fin d) → ℂ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) (i : Fin d) :
    covariantSpaceGrad e A ψ x t i =
      spacePartial i ψ x - Complex.I * (e : ℂ) * (A x t i : ℂ) * ψ x := by
  unfold covariantSpaceGrad
  rfl

/-- Conjugate spatial electromagnetic covariant derivative
$(\vec{\nabla} + i e \vec{A})\psi^*$. -/
noncomputable def covariantSpaceGradConj {d : ℕ} (e : ℝ)
    (A : EuclideanSpace ℝ (Fin d) → ℝ → Fin d → ℝ)
    (ψ : EuclideanSpace ℝ (Fin d) → ℂ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : Fin d → ℂ :=
  fun i ↦ spacePartial i (fun y ↦ star (ψ y)) x + Complex.I * (e : ℂ) * (A x t i : ℂ) * star (ψ x)

/-- Definitional unfolding of `covariantSpaceGradConj`. -/
theorem covariantSpaceGradConj_def {d : ℕ} (e : ℝ)
    (A : EuclideanSpace ℝ (Fin d) → ℝ → Fin d → ℝ)
    (ψ : EuclideanSpace ℝ (Fin d) → ℂ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) (i : Fin d) :
    covariantSpaceGradConj e A ψ x t i =
      spacePartial i (fun y ↦ star (ψ y)) x + Complex.I * (e : ℂ) * (A x t i : ℂ) * star (ψ x) := by
  unfold covariantSpaceGradConj
  rfl

/-- Temporal electromagnetic covariant derivative on $\Psi^q$:
$\mathcal{D}_t(\Psi^q) = (\partial_t + i e q A_t)\Psi^q$. -/
noncomputable def covariantTimeDeriv {d : ℕ} (e q : ℝ)
    (At : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (Ψ : EuclideanSpace ℝ (Fin d) → ℝ → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℂ :=
  deriv (fun s ↦ (Ψ x s) ^ (q : ℂ)) t +
    Complex.I * (e : ℂ) * (q : ℂ) * (At x t : ℂ) * (Ψ x t) ^ (q : ℂ)

/-- Definitional unfolding of `covariantTimeDeriv`. -/
theorem covariantTimeDeriv_def {d : ℕ} (e q : ℝ)
    (At : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (Ψ : EuclideanSpace ℝ (Fin d) → ℝ → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    covariantTimeDeriv e q At Ψ x t =
      deriv (fun s ↦ (Ψ x s) ^ (q : ℂ)) t +
        Complex.I * (e : ℂ) * (q : ℂ) * (At x t : ℂ) * (Ψ x t) ^ (q : ℂ) := by
  unfold covariantTimeDeriv
  rfl

/-- Locally $U(1)$ gauge-invariant Lagrangian interacting with electromagnetic potentials
$(\vec{A}, A_t)$:
$\mathcal{L}_{\mathrm{EM}} = \frac{i\hbar}{q} \Psi^{*q} \mathcal{D}_t(\Psi^q) -
\frac{\hbar^2}{2m} \vec{\mathcal{D}}\Psi^* \cdot \vec{\mathcal{D}}\Psi - V(\vec{x}) \Psi^* \Psi$. -/
noncomputable def gaugedQSchrodingerLagrangian {d : ℕ} (hbar m e q : ℝ)
    (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (A : EuclideanSpace ℝ (Fin d) → ℝ → Fin d → ℝ)
    (At : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (Ψ : EuclideanSpace ℝ (Fin d) → ℝ → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℂ :=
  (Complex.I * (hbar : ℂ) / (q : ℂ)) * (star (Ψ x t) ^ (q : ℂ)) *
      covariantTimeDeriv e q At Ψ x t -
    ((hbar ^ 2 / (2 * m) : ℝ) : ℂ) *
      vecDot (covariantSpaceGradConj e A (fun y ↦ Ψ y t) x t)
        (covariantSpaceGrad e A (fun y ↦ Ψ y t) x t) -
    (V x : ℂ) * (star (Ψ x t) * Ψ x t)

/-- Definitional unfolding of `gaugedQSchrodingerLagrangian`. -/
theorem gaugedQSchrodingerLagrangian_def {d : ℕ} (hbar m e q : ℝ)
    (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (A : EuclideanSpace ℝ (Fin d) → ℝ → Fin d → ℝ)
    (At : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (Ψ : EuclideanSpace ℝ (Fin d) → ℝ → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    gaugedQSchrodingerLagrangian hbar m e q V A At Ψ x t =
      (Complex.I * (hbar : ℂ) / (q : ℂ)) * (star (Ψ x t) ^ (q : ℂ)) *
          covariantTimeDeriv e q At Ψ x t -
        ((hbar ^ 2 / (2 * m) : ℝ) : ℂ) *
          vecDot (covariantSpaceGradConj e A (fun y ↦ Ψ y t) x t)
            (covariantSpaceGrad e A (fun y ↦ Ψ y t) x t) -
        (V x : ℂ) * (star (Ψ x t) * Ψ x t) := by
  unfold gaugedQSchrodingerLagrangian
  rfl

/-- Generalized probability density $\rho(\vec{x}, t) = (\Psi^* \Psi)^q = (\|\Psi\|^2)^q$. -/
noncomputable def qProbDensity {d : ℕ} (q : ℝ) (Ψ : EuclideanSpace ℝ (Fin d) → ℝ → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  (‖Ψ x t‖ ^ 2) ^ q

/-- Definitional unfolding of `qProbDensity`. -/
theorem qProbDensity_def {d : ℕ} (q : ℝ) (Ψ : EuclideanSpace ℝ (Fin d) → ℝ → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    qProbDensity q Ψ x t = (‖Ψ x t‖ ^ 2) ^ q := by
  unfold qProbDensity
  rfl

/-- Generalized probability current
$\vec{j} = \frac{\hbar}{2im} (\Psi^* \vec{\nabla}\Psi - \Psi \vec{\nabla}\Psi^*)$. -/
noncomputable def qProbCurrent {d : ℕ} (hbar m : ℝ) (Ψ : EuclideanSpace ℝ (Fin d) → ℝ → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : Fin d → ℂ :=
  fun i ↦ ((hbar : ℂ) / (2 * Complex.I * (m : ℂ))) *
    (star (Ψ x t) * spacePartial i (fun y ↦ Ψ y t) x -
      Ψ x t * spacePartial i (fun y ↦ star (Ψ y t)) x)

/-- Definitional unfolding of `qProbCurrent`. -/
theorem qProbCurrent_def {d : ℕ} (hbar m : ℝ) (Ψ : EuclideanSpace ℝ (Fin d) → ℝ → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) (i : Fin d) :
    qProbCurrent hbar m Ψ x t i =
      ((hbar : ℂ) / (2 * Complex.I * (m : ℂ))) *
        (star (Ψ x t) * spacePartial i (fun y ↦ Ψ y t) x -
          Ψ x t * spacePartial i (fun y ↦ star (Ψ y t)) x) := by
  unfold qProbCurrent
  rfl

/-- Energy density
$\mathcal{H} = \frac{\hbar^2}{2m} \vec{\nabla}\Psi^* \cdot \vec{\nabla}\Psi +
V(\vec{x}) \Psi^* \Psi$. -/
noncomputable def qEnergyDensity {d : ℕ} (hbar m : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (Ψ : EuclideanSpace ℝ (Fin d) → ℝ → ℂ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℂ :=
  ((hbar ^ 2 / (2 * m) : ℝ) : ℂ) *
      vecDot (spaceGrad (fun y ↦ star (Ψ y t)) x) (spaceGrad (fun y ↦ Ψ y t) x) +
    (V x : ℂ) * (star (Ψ x t) * Ψ x t)

/-- Definitional unfolding of `qEnergyDensity`. -/
theorem qEnergyDensity_def {d : ℕ} (hbar m : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (Ψ : EuclideanSpace ℝ (Fin d) → ℝ → ℂ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    qEnergyDensity hbar m V Ψ x t =
      ((hbar ^ 2 / (2 * m) : ℝ) : ℂ) *
          vecDot (spaceGrad (fun y ↦ star (Ψ y t)) x) (spaceGrad (fun y ↦ Ψ y t) x) +
        (V x : ℂ) * (star (Ψ x t) * Ψ x t) := by
  unfold qEnergyDensity
  rfl

/-- Unconjugated energy-density expression from the source display
$\mathcal{H}_{\mathrm{raw}} = \frac{\hbar^2}{2m} \vec{\nabla}\Psi \cdot \vec{\nabla}\Psi +
V(\vec{x}) \Psi^* \Psi$ (missing the conjugation star on the first gradient). -/
noncomputable def faultyEnergyDensity {d : ℕ} (hbar m : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (Ψ : EuclideanSpace ℝ (Fin d) → ℝ → ℂ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℂ :=
  ((hbar ^ 2 / (2 * m) : ℝ) : ℂ) *
      vecDot (spaceGrad (fun y ↦ Ψ y t) x) (spaceGrad (fun y ↦ Ψ y t) x) +
    (V x : ℂ) * (star (Ψ x t) * Ψ x t)

/-- Definitional unfolding of `faultyEnergyDensity`. -/
theorem faultyEnergyDensity_def {d : ℕ} (hbar m : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (Ψ : EuclideanSpace ℝ (Fin d) → ℝ → ℂ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    faultyEnergyDensity hbar m V Ψ x t =
      ((hbar ^ 2 / (2 * m) : ℝ) : ℂ) *
          vecDot (spaceGrad (fun y ↦ Ψ y t) x) (spaceGrad (fun y ↦ Ψ y t) x) +
        (V x : ℂ) * (star (Ψ x t) * Ψ x t) := by
  unfold faultyEnergyDensity
  rfl

/-- Energy flux vector $\vec{j}_E$ in the energy continuity equation
$\partial_t \mathcal{H} + \vec{\nabla}\cdot\vec{j}_E = 0$:
$\vec{j}_E = \frac{\hbar^3}{4 i q m^2} f [(\vec{\nabla}\Psi^*)(\nabla^2\Psi) -
(\nabla^2\Psi^*)(\vec{\nabla}\Psi)] + \frac{\hbar}{2 i q m} V f [\Psi^*\vec{\nabla}\Psi -
(\vec{\nabla}\Psi^*)\Psi]$. -/
noncomputable def qEnergyCurrent {d : ℕ} (hbar m q : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (Ψ : EuclideanSpace ℝ (Fin d) → ℝ → ℂ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : Fin d → ℂ :=
  fun i ↦
    ((hbar ^ 3 : ℝ) : ℂ) / (4 * Complex.I * (q : ℂ) * ((m ^ 2 : ℝ) : ℂ)) *
        (qModulusFactor q Ψ x t : ℂ) *
        (spacePartial i (fun y ↦ star (Ψ y t)) x * spaceLaplacian (fun y ↦ Ψ y t) x -
          spaceLaplacian (fun y ↦ star (Ψ y t)) x * spacePartial i (fun y ↦ Ψ y t) x) +
      (hbar : ℂ) / (2 * Complex.I * (q : ℂ) * (m : ℂ)) * (V x : ℂ) *
        (qModulusFactor q Ψ x t : ℂ) *
        (star (Ψ x t) * spacePartial i (fun y ↦ Ψ y t) x -
          spacePartial i (fun y ↦ star (Ψ y t)) x * Ψ x t)

/-- Definitional unfolding of `qEnergyCurrent`. -/
theorem qEnergyCurrent_def {d : ℕ} (hbar m q : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (Ψ : EuclideanSpace ℝ (Fin d) → ℝ → ℂ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) (i : Fin d) :
    qEnergyCurrent hbar m q V Ψ x t i =
      ((hbar ^ 3 : ℝ) : ℂ) / (4 * Complex.I * (q : ℂ) * ((m ^ 2 : ℝ) : ℂ)) *
          (qModulusFactor q Ψ x t : ℂ) *
          (spacePartial i (fun y ↦ star (Ψ y t)) x * spaceLaplacian (fun y ↦ Ψ y t) x -
            spaceLaplacian (fun y ↦ star (Ψ y t)) x * spacePartial i (fun y ↦ Ψ y t) x) +
        (hbar : ℂ) / (2 * Complex.I * (q : ℂ) * (m : ℂ)) * (V x : ℂ) *
          (qModulusFactor q Ψ x t : ℂ) *
          (star (Ψ x t) * spacePartial i (fun y ↦ Ψ y t) x -
            spacePartial i (fun y ↦ star (Ψ y t)) x * Ψ x t) := by
  unfold qEnergyCurrent
  rfl

/-- $j$-th component of the deformed momentum density
$\mathcal{P}_j = \frac{i\hbar}{q} \Psi^{*q} \partial_{x_j}(\Psi^q)$. -/
noncomputable def qMomentumDensity {d : ℕ} (hbar q : ℝ) (j : Fin d)
    (Ψ : EuclideanSpace ℝ (Fin d) → ℝ → ℂ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℂ :=
  (Complex.I * (hbar : ℂ) / (q : ℂ)) * (star (Ψ x t) ^ (q : ℂ)) *
    spacePartial j (fun y ↦ (Ψ y t) ^ (q : ℂ)) x

/-- Definitional unfolding of `qMomentumDensity`. -/
theorem qMomentumDensity_def {d : ℕ} (hbar q : ℝ) (j : Fin d)
    (Ψ : EuclideanSpace ℝ (Fin d) → ℝ → ℂ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    qMomentumDensity hbar q j Ψ x t =
      (Complex.I * (hbar : ℂ) / (q : ℂ)) * (star (Ψ x t) ^ (q : ℂ)) *
        spacePartial j (fun y ↦ (Ψ y t) ^ (q : ℂ)) x := by
  unfold qMomentumDensity
  rfl

/-- Kinetic energy density $K(\vec{x}, t) = -\frac{\hbar^2}{2m} \Psi^* \nabla^2 \Psi$. -/
noncomputable def kineticEnergyDensity {d : ℕ} (hbar m : ℝ)
    (Ψ : EuclideanSpace ℝ (Fin d) → ℝ → ℂ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℂ :=
  -((hbar ^ 2 / (2 * m) : ℝ) : ℂ) * star (Ψ x t) * spaceLaplacian (fun y ↦ Ψ y t) x

/-- Definitional unfolding of `kineticEnergyDensity`. -/
theorem kineticEnergyDensity_def {d : ℕ} (hbar m : ℝ)
    (Ψ : EuclideanSpace ℝ (Fin d) → ℝ → ℂ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    kineticEnergyDensity hbar m Ψ x t =
      -((hbar ^ 2 / (2 * m) : ℝ) : ℂ) * star (Ψ x t) * spaceLaplacian (fun y ↦ Ψ y t) x := by
  unfold kineticEnergyDensity
  rfl

/-- Momentum flux vector (with the physical $\hbar^2/(2m)$ prefactor) for the $j$-th momentum
component:
$\vec{j}_{\mathrm{mom}, j} = \frac{\hbar^2}{2m} (\Psi^* \vec{\nabla}(\partial_{x_j}\Psi) -
(\partial_{x_j}\Psi)\vec{\nabla}\Psi^*)$. -/
noncomputable def qMomentumCurrent {d : ℕ} (hbar m : ℝ) (j : Fin d)
    (Ψ : EuclideanSpace ℝ (Fin d) → ℝ → ℂ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : Fin d → ℂ :=
  fun i ↦ ((hbar ^ 2 / (2 * m) : ℝ) : ℂ) *
    (star (Ψ x t) * spacePartial i (fun y ↦ spacePartial j (fun z ↦ Ψ z t) y) x -
      spacePartial j (fun y ↦ Ψ y t) x * spacePartial i (fun y ↦ star (Ψ y t)) x)

/-- Definitional unfolding of `qMomentumCurrent`. -/
theorem qMomentumCurrent_def {d : ℕ} (hbar m : ℝ) (j : Fin d)
    (Ψ : EuclideanSpace ℝ (Fin d) → ℝ → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) (i : Fin d) :
    qMomentumCurrent hbar m j Ψ x t i =
      ((hbar ^ 2 / (2 * m) : ℝ) : ℂ) *
        (star (Ψ x t) * spacePartial i (fun y ↦ spacePartial j (fun z ↦ Ψ z t) y) x -
          spacePartial j (fun y ↦ Ψ y t) x * spacePartial i (fun y ↦ star (Ψ y t)) x) := by
  unfold qMomentumCurrent
  rfl

/-- Unscaled momentum flux expression from the source display (omitting $\hbar^2/(2m)$):
$\vec{j}_{\mathrm{raw}, j} = \Psi^* \vec{\nabla}(\partial_{x_j}\Psi) -
(\partial_{x_j}\Psi)\vec{\nabla}\Psi^*$. -/
noncomputable def faultyMomentumCurrent {d : ℕ} (j : Fin d)
    (Ψ : EuclideanSpace ℝ (Fin d) → ℝ → ℂ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : Fin d → ℂ :=
  fun i ↦ star (Ψ x t) * spacePartial i (fun y ↦ spacePartial j (fun z ↦ Ψ z t) y) x -
    spacePartial j (fun y ↦ Ψ y t) x * spacePartial i (fun y ↦ star (Ψ y t)) x

/-- Definitional unfolding of `faultyMomentumCurrent`. -/
theorem faultyMomentumCurrent_def {d : ℕ} (j : Fin d)
    (Ψ : EuclideanSpace ℝ (Fin d) → ℝ → ℂ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) (i : Fin d) :
    faultyMomentumCurrent j Ψ x t i =
      star (Ψ x t) * spacePartial i (fun y ↦ spacePartial j (fun z ↦ Ψ z t) y) x -
        spacePartial j (fun y ↦ Ψ y t) x * spacePartial i (fun y ↦ star (Ψ y t)) x := by
  unfold faultyMomentumCurrent
  rfl

end Papers.arxiv_2602_11312
