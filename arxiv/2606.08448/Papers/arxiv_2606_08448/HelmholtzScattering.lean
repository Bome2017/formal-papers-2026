module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zilin You, Zhenli Xu, Wei Cai, "Multiscale
   Fourier Neural Operator for Inverse Wave Scattering in Highly Oscillatory Media",
   arXiv:2606.08448, https://arxiv.org/abs/2606.08448v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.MetricSpace.Bounded
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Inhomogeneous Helmholtz Scattering and Sommerfeld Radiation Condition

This module formalizes in Lean with standard Lean axioms the partial differential equation and
radiation foundations of acoustic wave scattering in inhomogeneous media on $\mathbb{R}^d$:

1. **Inhomogeneous Helmholtz operator and scattered-field reduction**:
   The acoustic Helmholtz operator $\Delta u(x) + k^2 (1 + \alpha(x)) u(x)$ for background
   wavenumber $k \in \mathbb{R}$, real-valued relative medium perturbation
   $\alpha : \mathbb{R}^d \to \mathbb{R}$, and complex wavefield $u : \mathbb{R}^d \to \mathbb{C}$,
   together with classical $C^2$ solutions on domains $\Omega \subseteq \mathbb{R}^d$,
   distributional point-source solutions against compactly supported $C^2$ test functions paired
   with the Dirac measure $\delta_{x_s}$, punctured homogeneous incident waves off $x_s$, the
   total-field decomposition $u = u^{\mathrm{inc}} + u^s$, the effective contrast source
   $-k^2 \alpha u^{\mathrm{inc}}$, and exact equivalence theorems relating the total-field and
   scattered-field boundary-value problems on open domains and punctured domains $\Omega \setminus
   \{x_s\}$.

2. **Sommerfeld radiation condition and three-dimensional spherical Green's functions**:
   The radial derivative $\partial u / \partial |x|$ along the outward unit vector $|x|^{-1} x$,
   the $d$-dimensional Sommerfeld defect $|x|^{(d-1)/2} (\partial u^s / \partial |x| - i k u^s)$,
   and the outgoing radiation condition as $|x| \to \infty$ (equivalently along the cocompact
   filter on $\mathbb{R}^d$). For $d = 3$ and any source location $x_s \in \mathbb{R}^3$, we prove
   that the outgoing spherical wave $u^{\mathrm{inc}}(x) = -e^{i k |x - x_s|} / (4 \pi |x - x_s|)$
   is $C^\infty$ on $\mathbb{R}^3 \setminus \{x_s\}$, solves the punctured homogeneous Helmholtz
   equation $\Delta u + k^2 u = 0$ off $x_s$, and satisfies the outgoing Sommerfeld radiation
   condition, whereas its incoming counterpart $-e^{-i k |x|} / (4 \pi |x|)$ solves the same
   punctured homogeneous Helmholtz equation at $x_s = 0$ yet violates the outgoing Sommerfeld
   radiation condition for every $k \neq 0$.

## Main declarations

* `Papers.arxiv_2606_08448.helmholtzOp`: inhomogeneous Helmholtz differential operator
  $\Delta u(x) + k^2 (1 + \alpha(x)) u(x)$.
* `Papers.arxiv_2606_08448.SolvesHelmholtzOn`: classical $C^2(\Omega)$ solution predicate for the
  inhomogeneous Helmholtz equation.
* `Papers.arxiv_2606_08448.SolvesDistributionalPointSource`: distributional point-source
  formulation against compactly supported $C^2$ test functions and $\delta_{x_s}$.
* `Papers.arxiv_2606_08448.SolvesHomogHelmholtzOff`: punctured classical homogeneous Helmholtz
  solution away from a point source $x_s$.
* `Papers.arxiv_2606_08448.totalWavefield`, `Papers.arxiv_2606_08448.scatteredSource`,
  `Papers.arxiv_2606_08448.SolvesScatteredHelmholtzOn`: total-field decomposition and scattered
  Helmholtz problem.
* `Papers.arxiv_2606_08448.solvesHelmholtzOn_totalWavefield_iff`,
  `Papers.arxiv_2606_08448.solvesHelmholtzOn_diff_singleton_totalWavefield_iff`: equivalence
  between total-field and scattered-field Helmholtz equations.
* `Papers.arxiv_2606_08448.radialDeriv`, `Papers.arxiv_2606_08448.sommerfeldDefect`,
  `Papers.arxiv_2606_08448.SatisfiesSommerfeld`: radial derivative and Sommerfeld radiation
  condition in $\mathbb{R}^d$.
* `Papers.arxiv_2606_08448.outgoingSphericalGreen3D`,
  `Papers.arxiv_2606_08448.incomingSphericalGreen3D`: 3D outgoing and incoming spherical
  point-source waves.
* `Papers.arxiv_2606_08448.solvesHomogHelmholtzOff_outgoingSphericalGreen3D`,
  `Papers.arxiv_2606_08448.satisfiesSommerfeld_outgoingSphericalGreen3D`,
  `Papers.arxiv_2606_08448.not_satisfiesSommerfeld_incomingSphericalGreen3D_zero`: exact 3D PDE
  verification, outgoing Sommerfeld satisfaction, and incoming Sommerfeld failure.

## Source correspondence

* `arXiv:2606.08448`, Section 2 (`\label{helm_eq}`, Eqs. (1)–(4), lines 86–112):
  `helmholtzOp`, `SolvesHelmholtzOn`, `SolvesDistributionalPointSource`,
  `SolvesHomogHelmholtzOff`, `totalWavefield`, `scatteredSource`, `SolvesScatteredHelmholtzOn`,
  `helmholtzOp_totalWavefield`, `solvesHelmholtzOn_totalWavefield_iff`,
  `solvesHelmholtzOn_diff_singleton_totalWavefield_iff`,
  `solvesScatteredHelmholtzOn_zero_of_zero_on`.
* `arXiv:2606.08448`, Section 2 (Eq. (5) and spherical incident wave, lines 105–120):
  `radialDeriv`, `sommerfeldDefect`, `SatisfiesSommerfeld`, `outgoingSphericalGreen3D`,
  `incomingSphericalGreen3D`, `contDiffOn_outgoingSphericalGreen3D`,
  `solvesHomogHelmholtzOff_outgoingSphericalGreen3D`,
  `satisfiesSommerfeld_outgoingSphericalGreen3D`,
  `solvesHomogHelmholtzOff_incomingSphericalGreen3D`,
  `not_satisfiesSommerfeld_incomingSphericalGreen3D_zero`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_08448

open Filter InnerProductSpace Laplacian MeasureTheory
open scoped Topology RealInnerProductSpace

/-! ### Inhomogeneous Helmholtz operator and scattered-field reduction -/

section HelmholtzPDE

variable {d : ℕ}

/-- The inhomogeneous acoustic Helmholtz differential operator
$\Delta u(x) + k^2 (1 + \alpha(x)) u(x)$ at $x \in \mathbb{R}^d$, for background wavenumber
$k \in \mathbb{R}$, real medium perturbation $\alpha : \mathbb{R}^d \to \mathbb{R}$, and complex
wavefield $u : \mathbb{R}^d \to \mathbb{C}$. -/
noncomputable def helmholtzOp (k : ℝ) (α : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℂ) (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  Δ u x + (k : ℂ) ^ 2 * (1 + (α x : ℂ)) * u x

theorem helmholtzOp_def (k : ℝ) (α : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℂ) :
    helmholtzOp k α u = fun x ↦ Δ u x + (k : ℂ) ^ 2 * (1 + (α x : ℂ)) * u x :=
  rfl

@[simp, grind =]
theorem helmholtzOp_apply (k : ℝ) (α : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℂ) (x : EuclideanSpace ℝ (Fin d)) :
    helmholtzOp k α u x = Δ u x + (k : ℂ) ^ 2 * (1 + (α x : ℂ)) * u x :=
  rfl

/-- In a homogeneous background medium ($\alpha = 0$), the Helmholtz operator reduces to
$\Delta u + k^2 u$. -/
@[simp]
theorem helmholtzOp_zero_medium (k : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℂ) :
    helmholtzOp k (0 : EuclideanSpace ℝ (Fin d) → ℝ) u =
      fun x ↦ Δ u x + (k : ℂ) ^ 2 * u x := by
  ext x
  simp

/-- The Helmholtz operator maps the identically zero wavefield to zero. -/
@[simp]
theorem helmholtzOp_zero_field (k : ℝ) (α : EuclideanSpace ℝ (Fin d) → ℝ) :
    helmholtzOp k α (0 : EuclideanSpace ℝ (Fin d) → ℂ) = 0 := by
  ext x
  change Δ (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℂ)) x +
      (k : ℂ) ^ 2 * (1 + (α x : ℂ)) * 0 = 0
  simp

/-- At zero wavenumber ($k = 0$), the Helmholtz operator reduces to the Laplacian $\Delta u$. -/
@[simp]
theorem helmholtzOp_zero_wavenumber (α : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℂ) :
    helmholtzOp 0 α u = Δ u := by
  ext x
  simp

/-- Sign reversal of the real wavenumber $k \mapsto -k$ leaves the Helmholtz operator unchanged. -/
@[simp]
theorem helmholtzOp_neg_wavenumber (k : ℝ) (α : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℂ) :
    helmholtzOp (-k) α u = helmholtzOp k α u := by
  ext x
  simp

/-- On a spatially constant wavefield $u \equiv c$, the Helmholtz operator evaluates to
$k^2 (1 + \alpha(x)) c$. -/
theorem helmholtzOp_const (k : ℝ) (α : EuclideanSpace ℝ (Fin d) → ℝ) (c : ℂ)
    (x : EuclideanSpace ℝ (Fin d)) :
    helmholtzOp k α (fun _ ↦ c) x = (k : ℂ) ^ 2 * (1 + (α x : ℂ)) * c := by
  simp

/-- Negation linearity of `helmholtzOp` in the wavefield argument. -/
theorem helmholtzOp_neg (k : ℝ) (α : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℂ) (x : EuclideanSpace ℝ (Fin d)) :
    helmholtzOp k α (-u) x = -helmholtzOp k α u x := by
  simp only [helmholtzOp_apply, laplacian_neg, Pi.neg_apply, mul_neg]
  ring

/-- Additive linearity of `helmholtzOp` at a point $x$ where both wavefields are $C^2$. -/
theorem helmholtzOp_add {k : ℝ} {α : EuclideanSpace ℝ (Fin d) → ℝ}
    {u v : EuclideanSpace ℝ (Fin d) → ℂ} {x : EuclideanSpace ℝ (Fin d)}
    (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    helmholtzOp k α (u + v) x = helmholtzOp k α u x + helmholtzOp k α v x := by
  simp only [helmholtzOp_apply, hu.laplacian_add hv, Pi.add_apply]
  ring

/-- Subtractive linearity of `helmholtzOp` at a point $x$ where both wavefields are $C^2$. -/
theorem helmholtzOp_sub {k : ℝ} {α : EuclideanSpace ℝ (Fin d) → ℝ}
    {u v : EuclideanSpace ℝ (Fin d) → ℂ} {x : EuclideanSpace ℝ (Fin d)}
    (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    helmholtzOp k α (u - v) x = helmholtzOp k α u x - helmholtzOp k α v x := by
  simp only [helmholtzOp_apply, hu.laplacian_sub hv, Pi.sub_apply]
  ring

/-- Complex scalar homogeneity of `helmholtzOp` at a point $x$ where the wavefield is $C^2$. -/
theorem helmholtzOp_smul {k : ℝ} {α : EuclideanSpace ℝ (Fin d) → ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℂ} {x : EuclideanSpace ℝ (Fin d)}
    (c : ℂ) (hu : ContDiffAt ℝ 2 u x) :
    helmholtzOp k α (c • u) x = c * helmholtzOp k α u x := by
  simp only [helmholtzOp_apply, laplacian_smul c hu, Pi.smul_apply, smul_eq_mul]
  ring

/-- Locality of `helmholtzOp`: if $u_1$ and $u_2$ agree in a neighborhood of $x$ and
$\alpha_1(x) = \alpha_2(x)$, then their Helmholtz operators agree at $x$. -/
theorem helmholtzOp_congr_nhds {k : ℝ} {α₁ α₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    {u₁ u₂ : EuclideanSpace ℝ (Fin d) → ℂ} {x : EuclideanSpace ℝ (Fin d)}
    (hu : u₁ =ᶠ[𝓝 x] u₂) (hα : α₁ x = α₂ x) :
    helmholtzOp k α₁ u₁ x = helmholtzOp k α₂ u₂ x := by
  simp only [helmholtzOp_apply, (laplacian_congr_nhds hu).eq_of_nhds, hu.eq_of_nhds, hα]

/-- Classical $C^2$ solution predicate for the inhomogeneous Helmholtz equation
$\Delta u(x) + k^2 (1 + \alpha(x)) u(x) = f(x)$ on a domain $\Omega \subseteq \mathbb{R}^d$. -/
def SolvesHelmholtzOn (Ω : Set (EuclideanSpace ℝ (Fin d))) (k : ℝ)
    (α : EuclideanSpace ℝ (Fin d) → ℝ) (f u : EuclideanSpace ℝ (Fin d) → ℂ) : Prop :=
  ContDiffOn ℝ 2 u Ω ∧ ∀ x ∈ Ω, helmholtzOp k α u x = f x

theorem solvesHelmholtzOn_def (Ω : Set (EuclideanSpace ℝ (Fin d))) (k : ℝ)
    (α : EuclideanSpace ℝ (Fin d) → ℝ) (f u : EuclideanSpace ℝ (Fin d) → ℂ) :
    SolvesHelmholtzOn Ω k α f u =
      (ContDiffOn ℝ 2 u Ω ∧ ∀ x ∈ Ω, helmholtzOp k α u x = f x) :=
  rfl

@[simp, grind =]
theorem solvesHelmholtzOn_iff (Ω : Set (EuclideanSpace ℝ (Fin d))) (k : ℝ)
    (α : EuclideanSpace ℝ (Fin d) → ℝ) (f u : EuclideanSpace ℝ (Fin d) → ℂ) :
    SolvesHelmholtzOn Ω k α f u ↔
      ContDiffOn ℝ 2 u Ω ∧ ∀ x ∈ Ω, helmholtzOp k α u x = f x :=
  Iff.rfl

/-- The identically zero wavefield solves the homogeneous Helmholtz equation on every set. -/
theorem solvesHelmholtzOn_zero (Ω : Set (EuclideanSpace ℝ (Fin d))) (k : ℝ)
    (α : EuclideanSpace ℝ (Fin d) → ℝ) :
    SolvesHelmholtzOn Ω k α 0 0 :=
  ⟨contDiffOn_const, fun x _ ↦ by
    change Δ (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℂ)) x +
      (k : ℂ) ^ 2 * (1 + (α x : ℂ)) * 0 = 0
    simp [InnerProductSpace.laplacian_const]⟩

/-- Restriction of a classical Helmholtz solution to a subdomain $\Omega' \subseteq \Omega$. -/
theorem SolvesHelmholtzOn.mono {Ω Ω' : Set (EuclideanSpace ℝ (Fin d))} {k : ℝ}
    {α : EuclideanSpace ℝ (Fin d) → ℝ} {f u : EuclideanSpace ℝ (Fin d) → ℂ}
    (hsub : Ω' ⊆ Ω) (h : SolvesHelmholtzOn Ω k α f u) :
    SolvesHelmholtzOn Ω' k α f u :=
  ⟨h.1.mono hsub, fun x hx ↦ h.2 x (hsub hx)⟩

/-- Invariance of `SolvesHelmholtzOn` under wavenumber negation $k \mapsto -k$. -/
theorem solvesHelmholtzOn_neg_wavenumber (Ω : Set (EuclideanSpace ℝ (Fin d))) (k : ℝ)
    (α : EuclideanSpace ℝ (Fin d) → ℝ) (f u : EuclideanSpace ℝ (Fin d) → ℂ) :
    SolvesHelmholtzOn Ω (-k) α f u ↔ SolvesHelmholtzOn Ω k α f u := by
  simp [SolvesHelmholtzOn]

/-- Superposition principle for classical Helmholtz solutions on an open domain $\Omega$. -/
theorem SolvesHelmholtzOn.add {Ω : Set (EuclideanSpace ℝ (Fin d))} {k : ℝ}
    {α : EuclideanSpace ℝ (Fin d) → ℝ} {f₁ f₂ u₁ u₂ : EuclideanSpace ℝ (Fin d) → ℂ}
    (hΩ : IsOpen Ω) (h₁ : SolvesHelmholtzOn Ω k α f₁ u₁)
    (h₂ : SolvesHelmholtzOn Ω k α f₂ u₂) :
    SolvesHelmholtzOn Ω k α (f₁ + f₂) (u₁ + u₂) := by
  refine ⟨h₁.1.add h₂.1, fun x hx ↦ ?_⟩
  have hu₁ : ContDiffAt ℝ 2 u₁ x := h₁.1.contDiffAt (hΩ.mem_nhds hx)
  have hu₂ : ContDiffAt ℝ 2 u₂ x := h₂.1.contDiffAt (hΩ.mem_nhds hx)
  rw [helmholtzOp_add hu₁ hu₂, h₁.2 x hx, h₂.2 x hx, Pi.add_apply]

/-- Distributional point-source Helmholtz equation
$\Delta u^{\mathrm{inc}} + k^2 u^{\mathrm{inc}} = \delta(\cdot - x_s)$ in a homogeneous medium on
$\mathbb{R}^d$, formulated by pairing against compactly supported $C^2$ test functions $\varphi$
and integrating $\varphi$ against the Dirac measure $\delta_{x_s}$. -/
def SolvesDistributionalPointSource (k : ℝ) (x_s : EuclideanSpace ℝ (Fin d))
    (u_inc : EuclideanSpace ℝ (Fin d) → ℂ) : Prop :=
  ∀ φ : EuclideanSpace ℝ (Fin d) → ℂ,
    ContDiff ℝ 2 φ →
    HasCompactSupport φ →
    Integrable (fun x ↦ u_inc x * (Δ φ x + (k : ℂ) ^ 2 * φ x)) →
    (∫ x, u_inc x * (Δ φ x + (k : ℂ) ^ 2 * φ x)) =
      ∫ x, φ x ∂(MeasureTheory.Measure.dirac x_s)

theorem solvesDistributionalPointSource_def (k : ℝ) (x_s : EuclideanSpace ℝ (Fin d))
    (u_inc : EuclideanSpace ℝ (Fin d) → ℂ) :
    SolvesDistributionalPointSource k x_s u_inc =
      ∀ φ : EuclideanSpace ℝ (Fin d) → ℂ,
        ContDiff ℝ 2 φ →
        HasCompactSupport φ →
        Integrable (fun x ↦ u_inc x * (Δ φ x + (k : ℂ) ^ 2 * φ x)) →
        (∫ x, u_inc x * (Δ φ x + (k : ℂ) ^ 2 * φ x)) =
          ∫ x, φ x ∂(MeasureTheory.Measure.dirac x_s) :=
  rfl

/-- Evaluating the Dirac integral $\int \varphi \, d\delta_{x_s} = \varphi(x_s)$ simplifies the
distributional point-source Helmholtz condition to point evaluation at $x_s$. -/
@[simp, grind =]
theorem solvesDistributionalPointSource_iff (k : ℝ) (x_s : EuclideanSpace ℝ (Fin d))
    (u_inc : EuclideanSpace ℝ (Fin d) → ℂ) :
    SolvesDistributionalPointSource k x_s u_inc ↔
      ∀ φ : EuclideanSpace ℝ (Fin d) → ℂ,
        ContDiff ℝ 2 φ →
        HasCompactSupport φ →
        Integrable (fun x ↦ u_inc x * (Δ φ x + (k : ℂ) ^ 2 * φ x)) →
        (∫ x, u_inc x * (Δ φ x + (k : ℂ) ^ 2 * φ x)) = φ x_s := by
  simp [SolvesDistributionalPointSource]

/-- Applying a distributional point-source incident wave to an admissible test function $\varphi$
recovers $\varphi(x_s)$. -/
theorem SolvesDistributionalPointSource.integral_eq {k : ℝ} {x_s : EuclideanSpace ℝ (Fin d)}
    {u_inc φ : EuclideanSpace ℝ (Fin d) → ℂ}
    (h : SolvesDistributionalPointSource k x_s u_inc)
    (hφ : ContDiff ℝ 2 φ) (hsupp : HasCompactSupport φ)
    (hint : Integrable (fun x ↦ u_inc x * (Δ φ x + (k : ℂ) ^ 2 * φ x))) :
    (∫ x, u_inc x * (Δ φ x + (k : ℂ) ^ 2 * φ x)) = φ x_s := by
  simpa using h φ hφ hsupp hint

/-- Punctured classical homogeneous Helmholtz solution predicate away from a point source $x_s$:
$u^{\mathrm{inc}}$ is $C^2$ on $\mathbb{R}^d \setminus \{x_s\}$ and satisfies
$\Delta u^{\mathrm{inc}}(x) + k^2 u^{\mathrm{inc}}(x) = 0$ for all $x \neq x_s$. -/
def SolvesHomogHelmholtzOff (k : ℝ) (x_s : EuclideanSpace ℝ (Fin d))
    (u_inc : EuclideanSpace ℝ (Fin d) → ℂ) : Prop :=
  SolvesHelmholtzOn {x_s}ᶜ k 0 0 u_inc

theorem solvesHomogHelmholtzOff_def (k : ℝ) (x_s : EuclideanSpace ℝ (Fin d))
    (u_inc : EuclideanSpace ℝ (Fin d) → ℂ) :
    SolvesHomogHelmholtzOff k x_s u_inc = SolvesHelmholtzOn {x_s}ᶜ k 0 0 u_inc :=
  rfl

@[simp, grind =]
theorem solvesHomogHelmholtzOff_iff (k : ℝ) (x_s : EuclideanSpace ℝ (Fin d))
    (u_inc : EuclideanSpace ℝ (Fin d) → ℂ) :
    SolvesHomogHelmholtzOff k x_s u_inc ↔
      ContDiffOn ℝ 2 u_inc {x_s}ᶜ ∧ ∀ x, x ≠ x_s → Δ u_inc x + (k : ℂ) ^ 2 * u_inc x = 0 := by
  simp [SolvesHomogHelmholtzOff]

/-- Total-field decomposition $u(x) = u^{\mathrm{inc}}(x) + u^s(x)$ into incident and scattered
wavefields. -/
def totalWavefield (u_inc u_s : EuclideanSpace ℝ (Fin d) → ℂ) :
    EuclideanSpace ℝ (Fin d) → ℂ :=
  u_inc + u_s

theorem totalWavefield_def (u_inc u_s : EuclideanSpace ℝ (Fin d) → ℂ) :
    totalWavefield u_inc u_s = u_inc + u_s :=
  rfl

@[simp, grind =]
theorem totalWavefield_apply (u_inc u_s : EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) :
    totalWavefield u_inc u_s x = u_inc x + u_s x :=
  rfl

@[simp]
theorem totalWavefield_zero_right (u_inc : EuclideanSpace ℝ (Fin d) → ℂ) :
    totalWavefield u_inc 0 = u_inc :=
  add_zero u_inc

@[simp]
theorem totalWavefield_zero_left (u_s : EuclideanSpace ℝ (Fin d) → ℂ) :
    totalWavefield 0 u_s = u_s :=
  zero_add u_s

/-- Effective contrast source $-k^2 \alpha(x) u^{\mathrm{inc}}(x)$ driving the scattered wavefield
in an inhomogeneous medium with perturbation $\alpha$. -/
noncomputable def scatteredSource (k : ℝ) (α : EuclideanSpace ℝ (Fin d) → ℝ)
    (u_inc : EuclideanSpace ℝ (Fin d) → ℂ) (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  -((k : ℂ) ^ 2 * (α x : ℂ) * u_inc x)

theorem scatteredSource_def (k : ℝ) (α : EuclideanSpace ℝ (Fin d) → ℝ)
    (u_inc : EuclideanSpace ℝ (Fin d) → ℂ) :
    scatteredSource k α u_inc = fun x ↦ -((k : ℂ) ^ 2 * (α x : ℂ) * u_inc x) :=
  rfl

@[simp, grind =]
theorem scatteredSource_apply (k : ℝ) (α : EuclideanSpace ℝ (Fin d) → ℝ)
    (u_inc : EuclideanSpace ℝ (Fin d) → ℂ) (x : EuclideanSpace ℝ (Fin d)) :
    scatteredSource k α u_inc x = -((k : ℂ) ^ 2 * (α x : ℂ) * u_inc x) :=
  rfl

@[simp]
theorem scatteredSource_zero_medium (k : ℝ) (u_inc : EuclideanSpace ℝ (Fin d) → ℂ) :
    scatteredSource k (0 : EuclideanSpace ℝ (Fin d) → ℝ) u_inc = 0 := by
  ext x
  simp

@[simp]
theorem scatteredSource_zero_inc (k : ℝ) (α : EuclideanSpace ℝ (Fin d) → ℝ) :
    scatteredSource k α (0 : EuclideanSpace ℝ (Fin d) → ℂ) = 0 := by
  ext x
  simp

/-- Classical $C^2$ solution predicate for the scattered-field Helmholtz equation
$\Delta u^s(x) + k^2 (1 + \alpha(x)) u^s(x) = -k^2 \alpha(x) u^{\mathrm{inc}}(x)$ on $\Omega$. -/
def SolvesScatteredHelmholtzOn (Ω : Set (EuclideanSpace ℝ (Fin d))) (k : ℝ)
    (α : EuclideanSpace ℝ (Fin d) → ℝ) (u_inc u_s : EuclideanSpace ℝ (Fin d) → ℂ) : Prop :=
  SolvesHelmholtzOn Ω k α (scatteredSource k α u_inc) u_s

theorem solvesScatteredHelmholtzOn_def (Ω : Set (EuclideanSpace ℝ (Fin d))) (k : ℝ)
    (α : EuclideanSpace ℝ (Fin d) → ℝ) (u_inc u_s : EuclideanSpace ℝ (Fin d) → ℂ) :
    SolvesScatteredHelmholtzOn Ω k α u_inc u_s =
      SolvesHelmholtzOn Ω k α (scatteredSource k α u_inc) u_s :=
  rfl

@[simp, grind =]
theorem solvesScatteredHelmholtzOn_iff (Ω : Set (EuclideanSpace ℝ (Fin d))) (k : ℝ)
    (α : EuclideanSpace ℝ (Fin d) → ℝ) (u_inc u_s : EuclideanSpace ℝ (Fin d) → ℂ) :
    SolvesScatteredHelmholtzOn Ω k α u_inc u_s ↔
      ContDiffOn ℝ 2 u_s Ω ∧
        ∀ x ∈ Ω, helmholtzOp k α u_s x = -((k : ℂ) ^ 2 * (α x : ℂ) * u_inc x) := by
  simp [SolvesScatteredHelmholtzOn]

/-- Pointwise algebraic-differential decomposition of the inhomogeneous Helmholtz operator applied
to the total wavefield $u^{\mathrm{inc}} + u^s$: when $u^{\mathrm{inc}}$ and $u^s$ are $C^2$ at
$x$, the inhomogeneous operator splits into the background Helmholtz operator on $u^{\mathrm{inc}}$
plus the scattered-field residual. -/
theorem helmholtzOp_totalWavefield {k : ℝ} {α : EuclideanSpace ℝ (Fin d) → ℝ}
    {u_inc u_s : EuclideanSpace ℝ (Fin d) → ℂ} {x : EuclideanSpace ℝ (Fin d)}
    (hu_inc : ContDiffAt ℝ 2 u_inc x) (hu_s : ContDiffAt ℝ 2 u_s x) :
    helmholtzOp k α (totalWavefield u_inc u_s) x =
      helmholtzOp k 0 u_inc x + (helmholtzOp k α u_s x - scatteredSource k α u_inc x) := by
  rw [totalWavefield_def, helmholtzOp_add hu_inc hu_s]
  simp only [helmholtzOp_apply, scatteredSource_apply, Pi.zero_apply, Complex.ofReal_zero]
  ring

/-- Equivalence between the inhomogeneous total-field Helmholtz equation and the scattered-field
Helmholtz equation on an open domain $\Omega$, given a background incident solution
$u^{\mathrm{inc}}$ and a $C^2$ scattered field $u^s$ on $\Omega$. -/
theorem solvesHelmholtzOn_totalWavefield_iff {Ω : Set (EuclideanSpace ℝ (Fin d))} {k : ℝ}
    {α : EuclideanSpace ℝ (Fin d) → ℝ} {f u_inc u_s : EuclideanSpace ℝ (Fin d) → ℂ}
    (hΩ : IsOpen Ω) (h_inc : SolvesHelmholtzOn Ω k 0 f u_inc)
    (hu_s : ContDiffOn ℝ 2 u_s Ω) :
    SolvesHelmholtzOn Ω k α f (totalWavefield u_inc u_s) ↔
      SolvesScatteredHelmholtzOn Ω k α u_inc u_s := by
  constructor
  · intro htot
    refine ⟨hu_s, fun x hx ↦ ?_⟩
    have hinc_at : ContDiffAt ℝ 2 u_inc x := h_inc.1.contDiffAt (hΩ.mem_nhds hx)
    have hus_at : ContDiffAt ℝ 2 u_s x := hu_s.contDiffAt (hΩ.mem_nhds hx)
    have hsplit := helmholtzOp_totalWavefield (k := k) (α := α) hinc_at hus_at
    have h1 := htot.2 x hx
    have h2 := h_inc.2 x hx
    rw [h1, h2] at hsplit
    exact eq_of_sub_eq_zero (by linear_combination -hsplit)
  · intro hscat
    refine ⟨h_inc.1.add hu_s, fun x hx ↦ ?_⟩
    have hinc_at : ContDiffAt ℝ 2 u_inc x := h_inc.1.contDiffAt (hΩ.mem_nhds hx)
    have hus_at : ContDiffAt ℝ 2 u_s x := hu_s.contDiffAt (hΩ.mem_nhds hx)
    rw [helmholtzOp_totalWavefield hinc_at hus_at, h_inc.2 x hx, hscat.2 x hx]
    ring

/-- Punctured point-source equivalence on $\Omega \setminus \{x_s\}$: for an open domain $\Omega$,
an incident wave $u^{\mathrm{inc}}$ solving the homogeneous Helmholtz equation off $x_s$, and a
$C^2$ scattered field $u^s$ on $\Omega \setminus \{x_s\}$, the total field solves the source-free
inhomogeneous Helmholtz equation on $\Omega \setminus \{x_s\}$ if and only if $u^s$ solves the
scattered Helmholtz equation on $\Omega \setminus \{x_s\}$. -/
theorem solvesHelmholtzOn_diff_singleton_totalWavefield_iff {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {k : ℝ} {α : EuclideanSpace ℝ (Fin d) → ℝ} {x_s : EuclideanSpace ℝ (Fin d)}
    {u_inc u_s : EuclideanSpace ℝ (Fin d) → ℂ}
    (hΩ : IsOpen Ω) (h_inc : SolvesHomogHelmholtzOff k x_s u_inc)
    (hu_s : ContDiffOn ℝ 2 u_s (Ω \ {x_s})) :
    SolvesHelmholtzOn (Ω \ {x_s}) k α 0 (totalWavefield u_inc u_s) ↔
      SolvesScatteredHelmholtzOn (Ω \ {x_s}) k α u_inc u_s := by
  have hΩ' : IsOpen (Ω \ {x_s}) := hΩ.sdiff isClosed_singleton
  have hsub : Ω \ {x_s} ⊆ {x_s}ᶜ := fun _ hx ↦ hx.2
  exact solvesHelmholtzOn_totalWavefield_iff hΩ' (h_inc.mono hsub) hu_s

/-- When the medium perturbation $\alpha$ vanishes throughout $\Omega$, the effective contrast
source $-k^2 \alpha u^{\mathrm{inc}}$ vanishes at every point of $\Omega$. -/
theorem scatteredSource_eq_zero_of_zero_on {Ω : Set (EuclideanSpace ℝ (Fin d))} (k : ℝ)
    {α : EuclideanSpace ℝ (Fin d) → ℝ} (u_inc : EuclideanSpace ℝ (Fin d) → ℂ)
    (hα : ∀ x ∈ Ω, α x = 0) :
    ∀ x ∈ Ω, scatteredSource k α u_inc x = 0 := by
  intro x hx
  simp [hα x hx]

/-- Zero-medium vanishing scattering: when $\alpha(x) = 0$ for all $x \in \Omega$, the identically
zero scattered field $u^s = 0$ solves the scattered Helmholtz equation on $\Omega$. -/
theorem solvesScatteredHelmholtzOn_zero_of_zero_on {Ω : Set (EuclideanSpace ℝ (Fin d))} (k : ℝ)
    {α : EuclideanSpace ℝ (Fin d) → ℝ} (u_inc : EuclideanSpace ℝ (Fin d) → ℂ)
    (hα : ∀ x ∈ Ω, α x = 0) :
    SolvesScatteredHelmholtzOn Ω k α u_inc 0 := by
  refine ⟨contDiffOn_const, fun x hx ↦ ?_⟩
  have hz : helmholtzOp k α (0 : EuclideanSpace ℝ (Fin d) → ℂ) x = 0 :=
    congrFun (helmholtzOp_zero_field k α) x
  rw [hz, scatteredSource_eq_zero_of_zero_on k u_inc hα x hx]

end HelmholtzPDE

/-! ### Sommerfeld radiation condition and 3D spherical Green's function witnesses -/

section SommerfeldAndGreen3D

/-- Outward radial directional derivative $\partial u / \partial |x| = D u(x)(|x|^{-1} x)$ of a
complex wavefield $u : \mathbb{R}^d \to \mathbb{C}$ at $x \in \mathbb{R}^d$. -/
noncomputable def radialDeriv {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  fderiv ℝ u x (‖x‖⁻¹ • x)

theorem radialDeriv_def {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℂ) :
    radialDeriv u = fun x ↦ fderiv ℝ u x (‖x‖⁻¹ • x) :=
  rfl

@[simp, grind =]
theorem radialDeriv_apply {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) :
    radialDeriv u x = fderiv ℝ u x (‖x‖⁻¹ • x) :=
  rfl

/-- At the origin $x = 0$, the radial direction vector $|0|^{-1} \cdot 0$ vanishes, so
`radialDeriv u 0 = 0`. -/
theorem radialDeriv_zero {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℂ) :
    radialDeriv u 0 = 0 := by
  simp

/-- The radial derivative of the zero wavefield vanishes everywhere. -/
theorem radialDeriv_zero_field {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    radialDeriv (0 : EuclideanSpace ℝ (Fin d) → ℂ) x = 0 := by
  simp

/-- The radial derivative of a constant wavefield vanishes everywhere. -/
theorem radialDeriv_const {d : ℕ} (c : ℂ) (x : EuclideanSpace ℝ (Fin d)) :
    radialDeriv (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) x = 0 := by
  simp

/-- Additive linearity of `radialDeriv` at a point where both wavefields are differentiable. -/
theorem radialDeriv_add {d : ℕ} {u v : EuclideanSpace ℝ (Fin d) → ℂ}
    {x : EuclideanSpace ℝ (Fin d)} (hu : DifferentiableAt ℝ u x)
    (hv : DifferentiableAt ℝ v x) :
    radialDeriv (u + v) x = radialDeriv u x + radialDeriv v x := by
  simp [fderiv_add hu hv]

/-- Complex scalar homogeneity of `radialDeriv` at a point where the wavefield is
differentiable. -/
theorem radialDeriv_smul {d : ℕ} (c : ℂ) {u : EuclideanSpace ℝ (Fin d) → ℂ}
    {x : EuclideanSpace ℝ (Fin d)} (hu : DifferentiableAt ℝ u x) :
    radialDeriv (c • u) x = c * radialDeriv u x := by
  simp only [radialDeriv_apply, fderiv_const_smul hu, smul_apply, smul_eq_mul]

/-- Pointwise $d$-dimensional Sommerfeld radiation defect
$|x|^{(d-1)/2} (\partial u^s / \partial |x| - i k u^s(x))$. -/
noncomputable def sommerfeldDefect {d : ℕ} (k : ℝ) (u_s : EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  (Real.rpow ‖x‖ (((d : ℝ) - 1) / 2) : ℂ) *
    (radialDeriv u_s x - Complex.I * (k : ℂ) * u_s x)

theorem sommerfeldDefect_def {d : ℕ} (k : ℝ) (u_s : EuclideanSpace ℝ (Fin d) → ℂ) :
    sommerfeldDefect k u_s = fun x ↦
      (Real.rpow ‖x‖ (((d : ℝ) - 1) / 2) : ℂ) *
        (radialDeriv u_s x - Complex.I * (k : ℂ) * u_s x) :=
  rfl

@[simp, grind =]
theorem sommerfeldDefect_apply {d : ℕ} (k : ℝ) (u_s : EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) :
    sommerfeldDefect k u_s x =
      (Real.rpow ‖x‖ (((d : ℝ) - 1) / 2) : ℂ) *
        (radialDeriv u_s x - Complex.I * (k : ℂ) * u_s x) :=
  rfl

@[simp]
theorem sommerfeldDefect_zero_field {d : ℕ} (k : ℝ) :
    sommerfeldDefect k (0 : EuclideanSpace ℝ (Fin d) → ℂ) = 0 := by
  ext x
  simp

/-- In three spatial dimensions ($d = 3$), the Sommerfeld prefactor $|x|^{(3-1)/2}$ simplifies to
$|x|$. -/
theorem sommerfeldDefect_three (k : ℝ) (u_s : EuclideanSpace ℝ (Fin 3) → ℂ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    sommerfeldDefect k u_s x =
      (‖x‖ : ℂ) * (radialDeriv u_s x - Complex.I * (k : ℂ) * u_s x) := by
  rw [sommerfeldDefect_apply]
  have hexp : (((3 : ℕ) : ℝ) - 1) / 2 = 1 := by norm_num
  rw [hexp]
  change ((‖x‖ ^ (1 : ℝ) : ℝ) : ℂ) * (radialDeriv u_s x - Complex.I * (k : ℂ) * u_s x) = _
  rw [Real.rpow_one]

/-- Outgoing Sommerfeld radiation condition in $\mathbb{R}^d$:
$\lim_{|x| \to \infty} |x|^{(d-1)/2} (\partial u^s / \partial |x| - i k u^s(x)) = 0$. -/
def SatisfiesSommerfeld {d : ℕ} (k : ℝ) (u_s : EuclideanSpace ℝ (Fin d) → ℂ) : Prop :=
  Filter.Tendsto (sommerfeldDefect (d := d) k u_s) (Filter.comap norm Filter.atTop) (nhds 0)

theorem satisfiesSommerfeld_def {d : ℕ} (k : ℝ) (u_s : EuclideanSpace ℝ (Fin d) → ℂ) :
    SatisfiesSommerfeld k u_s =
      Filter.Tendsto (sommerfeldDefect (d := d) k u_s) (Filter.comap norm Filter.atTop) (nhds 0) :=
  rfl

@[simp, grind =]
theorem satisfiesSommerfeld_iff {d : ℕ} (k : ℝ) (u_s : EuclideanSpace ℝ (Fin d) → ℂ) :
    SatisfiesSommerfeld k u_s ↔
      Filter.Tendsto (sommerfeldDefect (d := d) k u_s)
        (Filter.comap norm Filter.atTop) (nhds 0) :=
  Iff.rfl

/-- Because $\mathbb{R}^d$ is a proper metric space, the outgoing limit $|x| \to \infty$ coincides
with convergence along `Filter.cocompact (EuclideanSpace ℝ (Fin d))`. -/
theorem satisfiesSommerfeld_iff_cocompact {d : ℕ} (k : ℝ)
    (u_s : EuclideanSpace ℝ (Fin d) → ℂ) :
    SatisfiesSommerfeld k u_s ↔
      Filter.Tendsto (sommerfeldDefect (d := d) k u_s)
        (Filter.cocompact (EuclideanSpace ℝ (Fin d))) (nhds 0) := by
  rw [satisfiesSommerfeld_iff, comap_norm_atTop, Metric.cobounded_eq_cocompact]

/-- The identically zero wavefield satisfies the outgoing Sommerfeld radiation condition. -/
theorem satisfiesSommerfeld_zero {d : ℕ} (k : ℝ) :
    SatisfiesSommerfeld (d := d) k 0 := by
  rw [satisfiesSommerfeld_iff, sommerfeldDefect_zero_field]
  exact tendsto_const_nhds

/-- Linearity of `SatisfiesSommerfeld` under addition of wavefields that are differentiable at
large radii. -/
theorem SatisfiesSommerfeld.add {d : ℕ} {k : ℝ} {u₁ u₂ : EuclideanSpace ℝ (Fin d) → ℂ}
    (hu₁ : ∀ᶠ x in Filter.comap norm Filter.atTop, DifferentiableAt ℝ u₁ x)
    (hu₂ : ∀ᶠ x in Filter.comap norm Filter.atTop, DifferentiableAt ℝ u₂ x)
    (h₁ : SatisfiesSommerfeld k u₁) (h₂ : SatisfiesSommerfeld k u₂) :
    SatisfiesSommerfeld k (u₁ + u₂) := by
  rw [satisfiesSommerfeld_iff] at h₁ h₂ ⊢
  have heq : sommerfeldDefect (d := d) k (u₁ + u₂) =ᶠ[Filter.comap norm Filter.atTop]
      fun x ↦ sommerfeldDefect k u₁ x + sommerfeldDefect k u₂ x := by
    filter_upwards [hu₁, hu₂] with x hx₁ hx₂
    simp only [sommerfeldDefect_apply, radialDeriv_add hx₁ hx₂, Pi.add_apply]
    ring
  simpa using (h₁.add h₂).congr' heq.symm

/-- Linearity of `SatisfiesSommerfeld` under complex scalar multiplication for wavefields that are
differentiable at large radii. -/
theorem SatisfiesSommerfeld.const_smul {d : ℕ} {k : ℝ} {u : EuclideanSpace ℝ (Fin d) → ℂ}
    (c : ℂ) (hu : ∀ᶠ x in Filter.comap norm Filter.atTop, DifferentiableAt ℝ u x)
    (h : SatisfiesSommerfeld k u) :
    SatisfiesSommerfeld k (c • u) := by
  rw [satisfiesSommerfeld_iff] at h ⊢
  have heq : sommerfeldDefect (d := d) k (c • u) =ᶠ[Filter.comap norm Filter.atTop]
      fun x ↦ c * sommerfeldDefect k u x := by
    filter_upwards [hu] with x hx
    simp only [sommerfeldDefect_apply, radialDeriv_smul c hx, Pi.smul_apply, smul_eq_mul]
    ring
  simpa using (h.const_mul c).congr' heq.symm

/-- Three-dimensional outgoing spherical point-source wave (Helmholtz Green's function)
$u^{\mathrm{inc}}(x) = -\exp(i k \|x - x_s\|) / (4 \pi \|x - x_s\|)$ centered at $x_s \in
\mathbb{R}^3$. -/
noncomputable def outgoingSphericalGreen3D (k : ℝ) (x_s x : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  -Complex.exp (Complex.I * (k : ℂ) * (‖x - x_s‖ : ℂ)) / (4 * Real.pi * (‖x - x_s‖ : ℂ))

theorem outgoingSphericalGreen3D_def (k : ℝ) (x_s : EuclideanSpace ℝ (Fin 3)) :
    outgoingSphericalGreen3D k x_s = fun x ↦
      -Complex.exp (Complex.I * (k : ℂ) * (‖x - x_s‖ : ℂ)) / (4 * Real.pi * (‖x - x_s‖ : ℂ)) :=
  rfl

@[simp, grind =]
theorem outgoingSphericalGreen3D_apply (k : ℝ) (x_s x : EuclideanSpace ℝ (Fin 3)) :
    outgoingSphericalGreen3D k x_s x =
      -Complex.exp (Complex.I * (k : ℂ) * (‖x - x_s‖ : ℂ)) / (4 * Real.pi * (‖x - x_s‖ : ℂ)) :=
  rfl

/-- Three-dimensional incoming spherical point-source wave
$-\exp(-i k \|x - x_s\|) / (4 \pi \|x - x_s\|)$ centered at $x_s \in \mathbb{R}^3$. -/
noncomputable def incomingSphericalGreen3D (k : ℝ) (x_s x : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  -Complex.exp (-Complex.I * (k : ℂ) * (‖x - x_s‖ : ℂ)) / (4 * Real.pi * (‖x - x_s‖ : ℂ))

theorem incomingSphericalGreen3D_def (k : ℝ) (x_s : EuclideanSpace ℝ (Fin 3)) :
    incomingSphericalGreen3D k x_s = fun x ↦
      -Complex.exp (-Complex.I * (k : ℂ) * (‖x - x_s‖ : ℂ)) /
        (4 * Real.pi * (‖x - x_s‖ : ℂ)) :=
  rfl

@[simp, grind =]
theorem incomingSphericalGreen3D_apply (k : ℝ) (x_s x : EuclideanSpace ℝ (Fin 3)) :
    incomingSphericalGreen3D k x_s x =
      -Complex.exp (-Complex.I * (k : ℂ) * (‖x - x_s‖ : ℂ)) /
        (4 * Real.pi * (‖x - x_s‖ : ℂ)) :=
  rfl

/-- Reversing the sign of the wavenumber swaps the outgoing and incoming 3D spherical waves. -/
theorem incomingSphericalGreen3D_eq_outgoing_neg (k : ℝ) (x_s : EuclideanSpace ℝ (Fin 3)) :
    incomingSphericalGreen3D k x_s = outgoingSphericalGreen3D (-k) x_s := by
  ext x
  simp only [incomingSphericalGreen3D_apply, outgoingSphericalGreen3D_apply, Complex.ofReal_neg]
  ring_nf

/-- One-dimensional radial profile $G_k(r) = -e^{i k r} / (4 \pi r)$ of the 3D outgoing Green's
function. -/
private noncomputable def sphericalProfile (k r : ℝ) : ℂ :=
  -Complex.exp (Complex.I * (k : ℂ) * (r : ℂ)) / (4 * Real.pi * (r : ℂ))

private theorem norm_cexp_I_mul_real (k r : ℝ) :
    ‖Complex.exp (Complex.I * (k : ℂ) * (r : ℂ))‖ = 1 := by
  have h : Complex.I * (k : ℂ) * (r : ℂ) = ((k * r : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

/-- Away from $x_s$, the modulus of the 3D outgoing spherical wave is $(4 \pi \|x - x_s\|)^{-1}$. -/
theorem norm_outgoingSphericalGreen3D (k : ℝ) {x_s x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ≠ x_s) :
    ‖outgoingSphericalGreen3D k x_s x‖ = (4 * Real.pi * ‖x - x_s‖)⁻¹ := by
  have hr : 0 < ‖x - x_s‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  rw [outgoingSphericalGreen3D_apply, norm_div, norm_neg, norm_cexp_I_mul_real]
  rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
    Complex.norm_real, Real.norm_of_nonneg hr.le, one_div]

private theorem contDiffAt_sphericalProfile {k r : ℝ} (hr : r ≠ 0) {n : WithTop ℕ∞} :
    ContDiffAt ℝ n (sphericalProfile k) r := by
  have hrc : (4 * (Real.pi : ℂ) * (r : ℂ)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      (Complex.ofReal_ne_zero.mpr hr)
  have hexp : ContDiff ℝ n (fun t : ℝ ↦ -Complex.exp (Complex.I * (k : ℂ) * (t : ℂ))) :=
    ((contDiff_const.mul Complex.ofRealCLM.contDiff).cexp).neg
  have hinv : ContDiffAt ℝ n (fun t : ℝ ↦ (4 * (Real.pi : ℂ) * (t : ℂ))⁻¹) r :=
    (contDiff_const.mul Complex.ofRealCLM.contDiff).contDiffAt.inv hrc
  have heq : sphericalProfile k =
      fun t : ℝ ↦ -Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)) *
        (4 * (Real.pi : ℂ) * (t : ℂ))⁻¹ := by
    ext t
    simp [sphericalProfile, div_eq_mul_inv]
  rw [heq]
  exact hexp.contDiffAt.mul hinv

/-- The 3D outgoing spherical Green's function is $C^\infty$ on $\mathbb{R}^3 \setminus \{x_s\}$. -/
theorem contDiffOn_outgoingSphericalGreen3D (k : ℝ) (x_s : EuclideanSpace ℝ (Fin 3)) :
    ContDiffOn ℝ ⊤ (outgoingSphericalGreen3D k x_s) {x_s}ᶜ := by
  intro x hx
  have hsub : x - x_s ≠ 0 := sub_ne_zero.mpr hx
  have hnorm : ContDiffAt ℝ ⊤ (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y - x_s‖) x :=
    (contDiffAt_norm ℝ hsub).comp x (contDiff_id.sub contDiff_const).contDiffAt
  exact ((contDiffAt_sphericalProfile (norm_ne_zero_iff.mpr hsub)).comp x hnorm).contDiffWithinAt

/-- The 3D incoming spherical Green's function is $C^\infty$ on $\mathbb{R}^3 \setminus \{x_s\}$. -/
theorem contDiffOn_incomingSphericalGreen3D (k : ℝ) (x_s : EuclideanSpace ℝ (Fin 3)) :
    ContDiffOn ℝ ⊤ (incomingSphericalGreen3D k x_s) {x_s}ᶜ := by
  rw [incomingSphericalGreen3D_eq_outgoing_neg]
  exact contDiffOn_outgoingSphericalGreen3D (-k) x_s

private theorem hasDerivAt_sphericalProfile {k r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (sphericalProfile k)
      (Complex.I * (k : ℂ) * sphericalProfile k r +
        Complex.exp (Complex.I * (k : ℂ) * (r : ℂ)) / (4 * Real.pi * (r : ℂ) ^ 2)) r := by
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h_ofReal : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 r :=
    (Complex.ofRealCLM.hasFDerivAt (x := r)).hasDerivAt
  have h_exp : HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)))
      (Complex.exp (Complex.I * (k : ℂ) * (r : ℂ)) * (Complex.I * (k : ℂ))) r := by
    convert (h_ofReal.const_mul (Complex.I * (k : ℂ))).cexp using 1
    ring
  have h_inv : HasDerivAt (fun t : ℝ ↦ ((t : ℂ))⁻¹) (-(((r : ℂ) ^ 2)⁻¹)) r :=
    (hasDerivAt_inv hrc).comp_ofReal
  have h_prod := (h_exp.mul h_inv).const_mul (-(4 * (Real.pi : ℂ))⁻¹)
  dsimp only [Pi.mul_apply] at h_prod
  have hfun : (fun t : ℝ ↦ -(4 * (Real.pi : ℂ))⁻¹ *
      (Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)) * ((t : ℂ))⁻¹)) = sphericalProfile k := by
    ext t
    simp only [sphericalProfile]
    field_simp [hpi]
  rw [hfun] at h_prod
  refine h_prod.congr_deriv ?_
  simp only [sphericalProfile]
  field_simp [hrc, hpi]
  ring

private theorem hasDerivAt_deriv_sphericalProfile {k r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (deriv (sphericalProfile k))
      (-((k : ℂ) ^ 2) * sphericalProfile k r -
        2 * (deriv (sphericalProfile k) r) / (r : ℂ)) r := by
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  let g : ℝ → ℂ := fun t ↦
    Complex.I * (k : ℂ) * sphericalProfile k t +
      Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)) / (4 * Real.pi * (t : ℂ) ^ 2)
  have hev : deriv (sphericalProfile k) =ᶠ[𝓝 r] g := by
    filter_upwards [eventually_ne_nhds hr] with t ht
    exact (hasDerivAt_sphericalProfile ht).deriv
  have h_ofReal : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 r :=
    (Complex.ofRealCLM.hasFDerivAt (x := r)).hasDerivAt
  have h_exp : HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)))
      (Complex.exp (Complex.I * (k : ℂ) * (r : ℂ)) * (Complex.I * (k : ℂ))) r := by
    convert (h_ofReal.const_mul (Complex.I * (k : ℂ))).cexp using 1
    ring
  have h_sq_inv : HasDerivAt (fun t : ℝ ↦ (((t : ℂ) ^ 2))⁻¹)
      (-(2 * (r : ℂ)) / ((r : ℂ) ^ 2) ^ 2) r := by
    have hpow : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * (t : ℂ)) (1 * (r : ℂ) + (r : ℂ) * 1) r :=
      h_ofReal.mul h_ofReal
    have hpow2 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ 2) (2 * (r : ℂ)) r := by
      convert hpow using 1
      · ext t; ring
      · ring
    convert (hasDerivAt_inv (pow_ne_zero 2 hrc)).comp r hpow2 using 1
    · ext t; simp
    · ring
  have h_term2 : HasDerivAt
      (fun t : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)) / (4 * Real.pi * (t : ℂ) ^ 2))
      ((4 * (Real.pi : ℂ))⁻¹ *
        (Complex.exp (Complex.I * (k : ℂ) * (r : ℂ)) * (Complex.I * (k : ℂ)) * ((r : ℂ) ^ 2)⁻¹ +
          Complex.exp (Complex.I * (k : ℂ) * (r : ℂ)) *
            (-(2 * (r : ℂ)) / ((r : ℂ) ^ 2) ^ 2))) r := by
    have hprod := (h_exp.mul h_sq_inv).const_mul ((4 * (Real.pi : ℂ))⁻¹)
    convert hprod using 1
    ext t
    simp only [Pi.mul_apply]
    field_simp [hpi]
  have hg : HasDerivAt g
      (Complex.I * (k : ℂ) * g r +
        (4 * (Real.pi : ℂ))⁻¹ *
          (Complex.exp (Complex.I * (k : ℂ) * (r : ℂ)) * (Complex.I * (k : ℂ)) * ((r : ℂ) ^ 2)⁻¹ +
            Complex.exp (Complex.I * (k : ℂ) * (r : ℂ)) *
              (-(2 * (r : ℂ)) / ((r : ℂ) ^ 2) ^ 2))) r :=
    ((hasDerivAt_sphericalProfile hr).const_mul (Complex.I * (k : ℂ))).add h_term2
  refine (hg.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [hev.eq_of_nhds]
  simp only [g, sphericalProfile]
  field_simp [hrc, hpi]
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- Complex radial Laplacian formula away from the origin, lifted from
`ContDiffAt.laplacian_comp_norm` via continuous real linear functionals. -/
private theorem laplacian_comp_norm_complex {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {F : ℝ → ℂ} {x : E}
    (hF : ContDiffAt ℝ 2 F ‖x‖) (hx : x ≠ 0) :
    Δ (fun y : E ↦ F ‖y‖) x =
      deriv (deriv F) ‖x‖ +
        ((Module.finrank ℝ E : ℝ) - 1 : ℝ) * deriv F ‖x‖ / (‖x‖ : ℂ) := by
  refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).2 fun ℓ ↦ ?_
  have hcomp_x : ContDiffAt ℝ 2 (fun y : E ↦ F ‖y‖) x :=
    hF.comp x (contDiffAt_norm ℝ hx)
  have hℓF : ContDiffAt ℝ 2 (ℓ ∘ F) ‖x‖ := ℓ.contDiff.contDiffAt.comp ‖x‖ hF
  have hderiv1 : deriv (ℓ ∘ F) =ᶠ[𝓝 ‖x‖] ℓ ∘ deriv F := by
    filter_upwards [hF.eventually (by simp)] with t ht
    exact (ℓ.hasFDerivAt.comp_hasDerivAt t (ht.differentiableAt (by simp)).hasDerivAt).deriv
  have hderiv2 : deriv (deriv (ℓ ∘ F)) ‖x‖ = ℓ (deriv (deriv F) ‖x‖) := by
    rw [hderiv1.deriv_eq]
    have hF' : DifferentiableAt ℝ (deriv F) ‖x‖ :=
      (hF.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
    exact (ℓ.hasFDerivAt.comp_hasDerivAt ‖x‖ hF'.hasDerivAt).deriv
  have hL := hcomp_x.laplacian_CLM_comp_left (l := ℓ)
  change Δ (fun y : E ↦ (ℓ ∘ F) ‖y‖) x = ℓ (Δ (fun y : E ↦ F ‖y‖) x) at hL
  rw [← hL, hℓF.laplacian_comp_norm hx, hderiv2, hderiv1.eq_of_nhds]
  have hrhs :
      deriv (deriv F) ‖x‖ + ((Module.finrank ℝ E : ℝ) - 1 : ℝ) * deriv F ‖x‖ / (‖x‖ : ℂ) =
        deriv (deriv F) ‖x‖ + (((Module.finrank ℝ E : ℝ) - 1) / ‖x‖) • deriv F ‖x‖ := by
    rw [Complex.real_smul, Complex.ofReal_div]
    ring
  rw [hrhs, map_add, map_smul, Function.comp_apply, smul_eq_mul]
  ring

/-- The 3D outgoing spherical Green's function solves the classical homogeneous Helmholtz equation
$\Delta u(x) + k^2 u(x) = 0$ on $\mathbb{R}^3 \setminus \{x_s\}$. -/
theorem solvesHomogHelmholtzOff_outgoingSphericalGreen3D (k : ℝ)
    (x_s : EuclideanSpace ℝ (Fin 3)) :
    SolvesHomogHelmholtzOff k x_s (outgoingSphericalGreen3D k x_s) := by
  rw [solvesHomogHelmholtzOff_iff]
  refine ⟨(contDiffOn_outgoingSphericalGreen3D k x_s).of_le le_top, fun x hx ↦ ?_⟩
  let y : EuclideanSpace ℝ (Fin 3) := x - x_s
  have hy : y ≠ 0 := sub_ne_zero.mpr hx
  have hr : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  have hshift : outgoingSphericalGreen3D k x_s =
      fun z ↦ outgoingSphericalGreen3D k 0 (z + (-x_s)) := by
    ext z
    simp [sub_eq_add_neg]
  have hΔshift : Δ (outgoingSphericalGreen3D k x_s) x =
      Δ (outgoingSphericalGreen3D k 0) y := by
    rw [hshift]
    simpa [y, sub_eq_add_neg] using
      congrFun (TauCeti.laplacian_comp_add_right (outgoingSphericalGreen3D k 0) (-x_s)) x
  have hval : outgoingSphericalGreen3D k x_s x = sphericalProfile k ‖y‖ := rfl
  have h0_eq : outgoingSphericalGreen3D k 0 = fun z : EuclideanSpace ℝ (Fin 3) ↦
      sphericalProfile k ‖z‖ := by
    ext z
    change sphericalProfile k ‖z - 0‖ = sphericalProfile k ‖z‖
    rw [sub_zero]
  rw [hΔshift, h0_eq, laplacian_comp_norm_complex (contDiffAt_sphericalProfile hr) hy, hval]
  rw [finrank_euclideanSpace_fin, (hasDerivAt_deriv_sphericalProfile hr).deriv]
  push_cast
  ring

/-- The 3D incoming spherical Green's function also solves the classical homogeneous Helmholtz
equation $\Delta u(x) + k^2 u(x) = 0$ on $\mathbb{R}^3 \setminus \{x_s\}$. -/
theorem solvesHomogHelmholtzOff_incomingSphericalGreen3D (k : ℝ)
    (x_s : EuclideanSpace ℝ (Fin 3)) :
    SolvesHomogHelmholtzOff k x_s (incomingSphericalGreen3D k x_s) := by
  rw [incomingSphericalGreen3D_eq_outgoing_neg, SolvesHomogHelmholtzOff,
    ← solvesHelmholtzOn_neg_wavenumber]
  simpa [SolvesHomogHelmholtzOff] using solvesHomogHelmholtzOff_outgoingSphericalGreen3D (-k) x_s

/-- Explicit Fréchet derivative of `outgoingSphericalGreen3D k x_s` away from $x_s$. -/
private theorem hasFDerivAt_outgoingSphericalGreen3D (k : ℝ)
    {x_s x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ x_s) :
    HasFDerivAt (outgoingSphericalGreen3D k x_s)
      ((‖x - x_s‖⁻¹ • innerSL ℝ (x - x_s)).smulRight
        (Complex.I * (k : ℂ) * outgoingSphericalGreen3D k x_s x +
          Complex.exp (Complex.I * (k : ℂ) * (‖x - x_s‖ : ℂ)) /
            (4 * Real.pi * (‖x - x_s‖ : ℂ) ^ 2))) x := by
  have hy : x - x_s ≠ 0 := sub_ne_zero.mpr hx
  have hr : ‖x - x_s‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  have hsub : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) ↦ z - x_s)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) x :=
    (hasFDerivAt_id x).sub_const x_s
  have hnorm : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) ↦ ‖z - x_s‖)
      (‖x - x_s‖⁻¹ • innerSL ℝ (x - x_s)) x := by
    have hc := (TauCeti.hasFDerivAt_norm_of_ne hy).comp x hsub
    rwa [ContinuousLinearMap.comp_id] at hc
  have hprof := (hasDerivAt_sphericalProfile (k := k) hr).hasFDerivAt.comp x hnorm
  convert hprof using 1
  · ext z
    simp [outgoingSphericalGreen3D, sphericalProfile]
  · ext v
    simp [sphericalProfile]
    ring

/-- Explicit radial derivative of `outgoingSphericalGreen3D k x_s` for $x \neq 0$ and
$x \neq x_s$. -/
theorem radialDeriv_outgoingSphericalGreen3D (k : ℝ) {x_s x : EuclideanSpace ℝ (Fin 3)}
    (hx0 : x ≠ 0) (hx : x ≠ x_s) :
    radialDeriv (outgoingSphericalGreen3D k x_s) x =
      ((⟪x - x_s, x⟫_ℝ / (‖x - x_s‖ * ‖x‖) : ℝ) : ℂ) *
        (Complex.I * (k : ℂ) * outgoingSphericalGreen3D k x_s x +
          Complex.exp (Complex.I * (k : ℂ) * (‖x - x_s‖ : ℂ)) /
            (4 * Real.pi * (‖x - x_s‖ : ℂ) ^ 2)) := by
  rw [radialDeriv_apply, (hasFDerivAt_outgoingSphericalGreen3D k hx).fderiv]
  simp only [ContinuousLinearMap.smulRight_apply, smul_apply,
    innerSL_apply_apply, inner_smul_right, Complex.real_smul]
  congr 1
  simp only [smul_eq_mul]
  push_cast
  have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx0
  have hny : ‖x - x_s‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx)
  field_simp [hnx, hny]

/-- At $x_s = 0$ and $x \neq 0$, the 3D Sommerfeld defect of `outgoingSphericalGreen3D k 0`
simplifies identically to $e^{i k \|x\|} / (4 \pi \|x\|)$. -/
theorem sommerfeldDefect_outgoingSphericalGreen3D_zero (k : ℝ) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ≠ 0) :
    sommerfeldDefect k (outgoingSphericalGreen3D k 0) x =
      Complex.exp (Complex.I * (k : ℂ) * (‖x‖ : ℂ)) / (4 * Real.pi * (‖x‖ : ℂ)) := by
  have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hnxc : (‖x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnx
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [sommerfeldDefect_three, radialDeriv_outgoingSphericalGreen3D k hx hx]
  simp only [sub_zero, real_inner_self_eq_norm_sq]
  have hcos : ‖x‖ ^ 2 / (‖x‖ * ‖x‖) = 1 := by field_simp [hnx]
  rw [hcos, Complex.ofReal_one, one_mul]
  field_simp [hnxc, hpi]
  ring

/-- Asymptotic alignment bound $|\langle x - x_s, x \rangle / (\|x - x_s\| \|x\|) - 1| \le
2 \|x_s\| / \|x - x_s\|$ for $x \neq 0$ and $x \neq x_s$. -/
private theorem abs_radial_cos_sub_one_le {x_s x : EuclideanSpace ℝ (Fin 3)}
    (hx0 : x ≠ 0) (hx : x ≠ x_s) :
    |⟪x - x_s, x⟫_ℝ / (‖x - x_s‖ * ‖x‖) - 1| ≤ 2 * ‖x_s‖ / ‖x - x_s‖ := by
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hny : 0 < ‖x - x_s‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  have hident : ⟪x - x_s, x⟫_ℝ / (‖x - x_s‖ * ‖x‖) - 1 =
      (‖x‖ * (‖x‖ - ‖x - x_s‖) - ⟪x_s, x⟫_ℝ) / (‖x - x_s‖ * ‖x‖) := by
    rw [div_sub_one (mul_pos hny hnx).ne', inner_sub_left, real_inner_self_eq_norm_sq]
    congr 1
    ring
  rw [hident, abs_div, abs_of_pos (mul_pos hny hnx)]
  have htri : |‖x‖ - ‖x - x_s‖| ≤ ‖x_s‖ := by
    simpa [sub_sub_cancel] using abs_norm_sub_norm_le x (x - x_s)
  have hcs : |⟪x_s, x⟫_ℝ| ≤ ‖x_s‖ * ‖x‖ := abs_real_inner_le_norm x_s x
  have hnum : |‖x‖ * (‖x‖ - ‖x - x_s‖) - ⟪x_s, x⟫_ℝ| ≤ 2 * ‖x_s‖ * ‖x‖ := by
    calc |‖x‖ * (‖x‖ - ‖x - x_s‖) - ⟪x_s, x⟫_ℝ|
        ≤ |‖x‖ * (‖x‖ - ‖x - x_s‖)| + |⟪x_s, x⟫_ℝ| := abs_sub _ _
      _ = ‖x‖ * |‖x‖ - ‖x - x_s‖| + |⟪x_s, x⟫_ℝ| := by rw [abs_mul, abs_of_pos hnx]
      _ ≤ ‖x‖ * ‖x_s‖ + ‖x_s‖ * ‖x‖ := add_le_add (mul_le_mul_of_nonneg_left htri hnx.le) hcs
      _ = 2 * ‖x_s‖ * ‖x‖ := by ring
  calc |‖x‖ * (‖x‖ - ‖x - x_s‖) - ⟪x_s, x⟫_ℝ| / (‖x - x_s‖ * ‖x‖)
      ≤ (2 * ‖x_s‖ * ‖x‖) / (‖x - x_s‖ * ‖x‖) :=
        div_le_div_of_nonneg_right hnum (mul_pos hny hnx).le
    _ = 2 * ‖x_s‖ / ‖x - x_s‖ := by field_simp [hnx.ne', hny.ne']

/-- Quantitative far-field decay bound on the 3D Sommerfeld defect of `outgoingSphericalGreen3D`:
whenever $\|x\| \ge 2 \|x_s\| + 1$, the defect norm is bounded by
$((2 \|x_s\| |k| + 1) / \pi) \|x\|^{-1}$. -/
private theorem norm_sommerfeldDefect_outgoingSphericalGreen3D_le (k : ℝ)
    (x_s : EuclideanSpace ℝ (Fin 3)) {x : EuclideanSpace ℝ (Fin 3)}
    (hR : 2 * ‖x_s‖ + 1 ≤ ‖x‖) :
    ‖sommerfeldDefect k (outgoingSphericalGreen3D k x_s) x‖ ≤
      ((2 * ‖x_s‖ * |k| + 1) / Real.pi) * ‖x‖⁻¹ := by
  have hnx : 0 < ‖x‖ := by linarith [norm_nonneg x_s]
  have hx0 : x ≠ 0 := norm_pos_iff.mp hnx
  have half_le : ‖x‖ / 2 ≤ ‖x - x_s‖ := by
    have htri : ‖x‖ - ‖x_s‖ ≤ ‖x - x_s‖ := norm_sub_norm_le x x_s
    linarith
  have hny : 0 < ‖x - x_s‖ := lt_of_lt_of_le (by positivity) half_le
  have hx : x ≠ x_s := sub_ne_zero.mp (norm_pos_iff.mp hny)
  set μ : ℝ := ⟪x - x_s, x⟫_ℝ / (‖x - x_s‖ * ‖x‖)
  have hμ_abs : |μ| ≤ 1 := by
    rw [abs_div, abs_of_pos (mul_pos hny hnx), div_le_one (mul_pos hny hnx)]
    exact abs_real_inner_le_norm (x - x_s) x
  have hμ_diff : |μ - 1| ≤ 2 * ‖x_s‖ / ‖x - x_s‖ := abs_radial_cos_sub_one_le hx0 hx
  have hsplit : sommerfeldDefect k (outgoingSphericalGreen3D k x_s) x =
      ((μ - 1 : ℝ) : ℂ) * Complex.I * (k : ℂ) * (‖x‖ : ℂ) * outgoingSphericalGreen3D k x_s x +
        (μ : ℂ) * (‖x‖ : ℂ) *
          (Complex.exp (Complex.I * (k : ℂ) * (‖x - x_s‖ : ℂ)) /
            (4 * Real.pi * (‖x - x_s‖ : ℂ) ^ 2)) := by
    rw [sommerfeldDefect_three, radialDeriv_outgoingSphericalGreen3D k hx0 hx]
    dsimp [μ]
    push_cast
    field_simp [Real.pi_ne_zero, hny.ne', hnx.ne']
    ring
  rw [hsplit]
  have hterm1 :
      ‖((μ - 1 : ℝ) : ℂ) * Complex.I * (k : ℂ) * (‖x‖ : ℂ) *
          outgoingSphericalGreen3D k x_s x‖ ≤
        (2 * ‖x_s‖ * |k| / Real.pi) * ‖x‖⁻¹ := by
    rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, Complex.norm_real,
      Real.norm_of_nonneg hnx.le, norm_outgoingSphericalGreen3D k hx]
    have hinv : (‖x - x_s‖)⁻¹ ≤ 2 * ‖x‖⁻¹ := by
      rw [inv_le_iff_one_le_mul₀ hny]
      have : 1 ≤ 2 * ‖x‖⁻¹ * (‖x‖ / 2) := by field_simp [hnx.ne']; linarith
      exact this.trans (mul_le_mul_of_nonneg_left half_le (by positivity))
    calc |μ - 1| * |k| * ‖x‖ * (4 * Real.pi * ‖x - x_s‖)⁻¹
        ≤ (2 * ‖x_s‖ / ‖x - x_s‖) * |k| * ‖x‖ * (4 * Real.pi * ‖x - x_s‖)⁻¹ := by gcongr
      _ = (‖x_s‖ * |k| / (2 * Real.pi)) * ‖x‖ * ((‖x - x_s‖)⁻¹ * (‖x - x_s‖)⁻¹) := by
          field_simp [Real.pi_ne_zero, hny.ne']
          ring
      _ ≤ (‖x_s‖ * |k| / (2 * Real.pi)) * ‖x‖ * ((2 * ‖x‖⁻¹) * (2 * ‖x‖⁻¹)) := by gcongr
      _ = (2 * ‖x_s‖ * |k| / Real.pi) * ‖x‖⁻¹ := by
          field_simp [Real.pi_ne_zero, hnx.ne']
  have hterm2 :
      ‖(μ : ℂ) * (‖x‖ : ℂ) *
          (Complex.exp (Complex.I * (k : ℂ) * (‖x - x_s‖ : ℂ)) /
            (4 * Real.pi * (‖x - x_s‖ : ℂ) ^ 2))‖ ≤
        (1 / Real.pi) * ‖x‖⁻¹ := by
    rw [norm_mul, norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_real, Real.norm_of_nonneg hnx.le, norm_cexp_I_mul_real]
    rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hny.le]
    have hinv : (‖x - x_s‖)⁻¹ ≤ 2 * ‖x‖⁻¹ := by
      rw [inv_le_iff_one_le_mul₀ hny]
      have : 1 ≤ 2 * ‖x‖⁻¹ * (‖x‖ / 2) := by field_simp [hnx.ne']; linarith
      exact this.trans (mul_le_mul_of_nonneg_left half_le (by positivity))
    calc |μ| * ‖x‖ * (1 / (4 * Real.pi * ‖x - x_s‖ ^ 2))
        ≤ 1 * ‖x‖ * (1 / (4 * Real.pi * ‖x - x_s‖ ^ 2)) := by gcongr
      _ = (4 * Real.pi)⁻¹ * ‖x‖ * ((‖x - x_s‖)⁻¹ * (‖x - x_s‖)⁻¹) := by
          field_simp [Real.pi_ne_zero, hny.ne']
      _ ≤ (4 * Real.pi)⁻¹ * ‖x‖ * ((2 * ‖x‖⁻¹) * (2 * ‖x‖⁻¹)) := by gcongr
      _ = (1 / Real.pi) * ‖x‖⁻¹ := by
          field_simp [Real.pi_ne_zero, hnx.ne']
          norm_num
  calc ‖((μ - 1 : ℝ) : ℂ) * Complex.I * (k : ℂ) * (‖x‖ : ℂ) *
          outgoingSphericalGreen3D k x_s x +
        (μ : ℂ) * (‖x‖ : ℂ) *
          (Complex.exp (Complex.I * (k : ℂ) * (‖x - x_s‖ : ℂ)) /
            (4 * Real.pi * (‖x - x_s‖ : ℂ) ^ 2))‖
      ≤ (2 * ‖x_s‖ * |k| / Real.pi) * ‖x‖⁻¹ + (1 / Real.pi) * ‖x‖⁻¹ :=
        (norm_add_le _ _).trans (add_le_add hterm1 hterm2)
    _ = ((2 * ‖x_s‖ * |k| + 1) / Real.pi) * ‖x‖⁻¹ := by ring

/-- For every wavenumber $k \in \mathbb{R}$ and source location $x_s \in \mathbb{R}^3$, the 3D
outgoing spherical Green's function satisfies the outgoing Sommerfeld radiation condition. -/
theorem satisfiesSommerfeld_outgoingSphericalGreen3D (k : ℝ)
    (x_s : EuclideanSpace ℝ (Fin 3)) :
    SatisfiesSommerfeld k (outgoingSphericalGreen3D k x_s) := by
  rw [satisfiesSommerfeld_iff, tendsto_zero_iff_norm_tendsto_zero]
  let C : ℝ := (2 * ‖x_s‖ * |k| + 1) / Real.pi
  have htend : Tendsto (fun x : EuclideanSpace ℝ (Fin 3) ↦ C * ‖x‖⁻¹)
      (Filter.comap norm Filter.atTop) (𝓝 0) := by
    simpa [mul_zero] using
      ((tendsto_inv_atTop_zero.comp
        (tendsto_comap (f := (norm : EuclideanSpace ℝ (Fin 3) → ℝ)))).const_mul C)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ htend
  have hmem : {x : EuclideanSpace ℝ (Fin 3) | 2 * ‖x_s‖ + 1 ≤ ‖x‖} ∈
      Filter.comap norm Filter.atTop :=
    Filter.preimage_mem_comap (Filter.Ici_mem_atTop (2 * ‖x_s‖ + 1))
  filter_upwards [hmem] with x hx
  exact norm_sommerfeldDefect_outgoingSphericalGreen3D_le k x_s hx

/-- Sharpness witness for the outgoing Sommerfeld radiation condition: for every nonzero wavenumber
$k \neq 0$, the incoming 3D spherical wave centered at the origin solves the punctured homogeneous
Helmholtz equation yet violates `SatisfiesSommerfeld k`. -/
theorem not_satisfiesSommerfeld_incomingSphericalGreen3D_zero {k : ℝ} (hk : k ≠ 0) :
    ¬ SatisfiesSommerfeld k (incomingSphericalGreen3D k 0) := by
  intro h_in
  have h_out : SatisfiesSommerfeld (-k) (incomingSphericalGreen3D k 0) := by
    rw [incomingSphericalGreen3D_eq_outgoing_neg]
    exact satisfiesSommerfeld_outgoingSphericalGreen3D (-k) 0
  rw [satisfiesSommerfeld_iff] at h_in h_out
  let γ : ℝ → EuclideanSpace ℝ (Fin 3) := fun R ↦ R • EuclideanSpace.single 0 1
  have hnorm_γ : ∀ R : ℝ, 0 ≤ R → ‖γ R‖ = R := by
    intro R hR
    simp [γ, norm_smul, Real.norm_of_nonneg hR]
  have hγ_comap : Tendsto γ atTop (Filter.comap norm Filter.atTop) := by
    rw [tendsto_comap_iff]
    refine tendsto_id.congr' ?_
    filter_upwards [Filter.Ici_mem_atTop (0 : ℝ)] with R hR
    exact (hnorm_γ R hR).symm
  have hdiff_tendsto :
      Tendsto (fun R : ℝ ↦
        ‖sommerfeldDefect (-k) (incomingSphericalGreen3D k 0) (γ R) -
          sommerfeldDefect k (incomingSphericalGreen3D k 0) (γ R)‖) atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ‖(0 : ℂ) - 0‖ := by simp
    rw [h0]
    exact (h_out.sub h_in).norm.comp hγ_comap
  have hconst_pos : 0 < |k| / (2 * Real.pi) :=
    div_pos (abs_pos.mpr hk) (mul_pos zero_lt_two Real.pi_pos)
  have hconst_eq :
      (fun R : ℝ ↦
        ‖sommerfeldDefect (-k) (incomingSphericalGreen3D k 0) (γ R) -
          sommerfeldDefect k (incomingSphericalGreen3D k 0) (γ R)‖) =ᶠ[atTop]
      fun _ ↦ |k| / (2 * Real.pi) := by
    filter_upwards [Filter.Ioi_mem_atTop (0 : ℝ)] with R (hR : 0 < R)
    have hγ_ne : γ R ≠ 0 := by
      intro h0
      have := hnorm_γ R hR.le
      rw [h0, norm_zero] at this
      linarith
    have h1 : sommerfeldDefect (-k) (incomingSphericalGreen3D k 0) (γ R) -
        sommerfeldDefect k (incomingSphericalGreen3D k 0) (γ R) =
          2 * Complex.I * (k : ℂ) * (‖γ R‖ : ℂ) * incomingSphericalGreen3D k 0 (γ R) := by
      simp only [sommerfeldDefect_three, Complex.ofReal_neg]
      ring
    rw [h1, incomingSphericalGreen3D_eq_outgoing_neg, norm_mul, norm_mul, norm_mul, norm_mul,
      Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      norm_outgoingSphericalGreen3D (-k) hγ_ne, sub_zero]
    have hnR : ‖γ R‖ ≠ 0 := (hnorm_γ R hR.le).symm ▸ hR.ne'
    field_simp [Real.pi_ne_zero, hnR]
    norm_num
  have hlim_const : Tendsto (fun _ : ℝ ↦ |k| / (2 * Real.pi)) atTop (𝓝 0) :=
    hdiff_tendsto.congr' hconst_eq
  have heq : |k| / (2 * Real.pi) = 0 := tendsto_nhds_unique tendsto_const_nhds hlim_const
  linarith

end SommerfeldAndGreen3D

end Papers.arxiv_2606_08448
