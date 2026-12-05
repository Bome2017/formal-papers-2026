module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanjib Dey, Andreas Fring,
   "Quantum-classical diagnostics and Bohmian inequivalence for higher time-derivative
   Hamiltonians", arXiv:2603.15395 (v1), https://arxiv.org/abs/2603.15395, DOI:
   https://doi.org/10.3390/universe12070200. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import PaperLib.Dynamics.Hamiltonian.NoncanonicalPoisson.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Madelung Decomposition and Bohmian Guidance Law

This module formalizes Section 2 (`PUBohmian.tex:86-224`, `arXiv:2603.15395v1`) for a
generalized Schrödinger system on `EuclideanSpace ℝ (Fin n)` with constant symmetric kinetic
tensor `G` (not necessarily positive definite) and real potential `V`:

$$i\hbar \partial_t \psi = \left[-\frac{\hbar^2}{2}\partial_i(G^{ij}\partial_j) + V\right]\psi.$$

## Main declarations

* `Papers.arxiv_2603_15395.kineticDivGradR`, `kineticDivGradC`: the generalized divergence-of-
  metric-gradient operator $\partial_i(G^{ij}\partial_j \cdot)$ on real and complex fields.
* `Papers.arxiv_2603_15395.polarWavefunction`: polar (WKB) ansatz $\psi = R e^{iS/\hbar}$.
* `Papers.arxiv_2603_15395.quantumPotential`: Bohmian quantum potential
  $Q = -\frac{\hbar^2}{2R}\partial_i(G^{ij}\partial_j R)$.
* `Papers.arxiv_2603_15395.polarWavefunction_schrodinger_iff_continuity_qhj`: equivalence
  between the Schrödinger equation and the coupled continuity and quantum Hamilton--Jacobi
  equations for positive $C^2$ amplitudes $R > 0$ and $C^2$ phases $S$.
* `Papers.arxiv_2603_15395.bohmianVelocity_unique_of_equivariance` and
  `bohmianVelocity_satisfies_transport`: equivariance derivation of the Bohmian guidance law
  $\dot q = G \nabla S$.
* `Papers.arxiv_2603_15395.firstOrderReduction`: first-order coordinate reduction
  $Q = (q, \dot q)$ for higher time-derivative theories and its enlarged guidance law.

## Source correspondence

`PUBohmian.tex`, Section 2 (`\eqref{Schroedinger}`, `\eqref{WKB}`,
`\eqref{continuity}`, `\eqref{current}`, `\eqref{QHJ}`, `\eqref{Qpotential}`, `\eqref{transport}`,
`\eqref{guidance}`, `\eqref{clequm}`, and Section 2.3).

## Formalization notes

None in Section 2 (smoothness `ContDiff ℝ 2` and strict positivity `0 < R` are supplied where
`\eqref{Qpotential}` divides by `R` and second spatial derivatives are evaluated).
-/

public section

namespace Papers.arxiv_2603_15395

open Real Complex PaperLib
open scoped InnerProductSpace

section DifferentialOperators

variable {n : ℕ}

/-- Spatial partial derivative $\partial_i f(q)$ of a real-valued field on Euclidean space along
the `i`-th standard basis vector. -/
noncomputable def spatialPartial (i : Fin n) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (q : EuclideanSpace ℝ (Fin n)) : ℝ :=
  fderiv ℝ f q (EuclideanSpace.single i 1)

theorem spatialPartial_def (i : Fin n) (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    spatialPartial i f = fun q ↦ fderiv ℝ f q (EuclideanSpace.single i 1) := by rfl

@[simp]
theorem spatialPartial_apply (i : Fin n) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (q : EuclideanSpace ℝ (Fin n)) :
    spatialPartial i f q = fderiv ℝ f q (EuclideanSpace.single i 1) := by rfl

/-- Spatial partial derivative $\partial_i \psi(q)$ of a complex-valued field on Euclidean space
along the `i`-th standard basis vector. -/
noncomputable def spatialPartialC (i : Fin n) (ψ : EuclideanSpace ℝ (Fin n) → ℂ)
    (q : EuclideanSpace ℝ (Fin n)) : ℂ :=
  fderiv ℝ ψ q (EuclideanSpace.single i 1)

theorem spatialPartialC_def (i : Fin n) (ψ : EuclideanSpace ℝ (Fin n) → ℂ) :
    spatialPartialC i ψ = fun q ↦ fderiv ℝ ψ q (EuclideanSpace.single i 1) := by rfl

@[simp]
theorem spatialPartialC_apply (i : Fin n) (ψ : EuclideanSpace ℝ (Fin n) → ℂ)
    (q : EuclideanSpace ℝ (Fin n)) :
    spatialPartialC i ψ q = fderiv ℝ ψ q (EuclideanSpace.single i 1) := by rfl

/-- Time partial derivative $\partial_t f(q, t)$ of a real-valued space-time field. -/
noncomputable def timeDerivR (f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (q : EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ :=
  deriv (fun τ ↦ f q τ) t

theorem timeDerivR_def (f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) :
    timeDerivR f = fun q t ↦ deriv (fun τ ↦ f q τ) t := by rfl

@[simp]
theorem timeDerivR_apply (f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (q : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    timeDerivR f q t = deriv (fun τ ↦ f q τ) t := by rfl

/-- Time partial derivative $\partial_t \psi(q, t)$ of a complex-valued wavefunction. -/
noncomputable def timeDerivC (ψ : EuclideanSpace ℝ (Fin n) → ℝ → ℂ)
    (q : EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℂ :=
  deriv (fun τ ↦ ψ q τ) t

theorem timeDerivC_def (ψ : EuclideanSpace ℝ (Fin n) → ℝ → ℂ) :
    timeDerivC ψ = fun q t ↦ deriv (fun τ ↦ ψ q τ) t := by rfl

@[simp]
theorem timeDerivC_apply (ψ : EuclideanSpace ℝ (Fin n) → ℝ → ℂ)
    (q : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    timeDerivC ψ q t = deriv (fun τ ↦ ψ q τ) t := by rfl

/-- Spatial divergence $\nabla \cdot F(q) = \sum_i \partial_i F_i(q)$ of a Euclidean vector field.
-/
noncomputable def euclidDiv (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (q : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, spatialPartial i (fun x ↦ F x i) q

theorem euclidDiv_def (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    euclidDiv F = fun q ↦ ∑ i : Fin n, spatialPartial i (fun x ↦ F x i) q := by rfl

@[simp]
theorem euclidDiv_apply (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (q : EuclideanSpace ℝ (Fin n)) :
    euclidDiv F q = ∑ i : Fin n, spatialPartial i (fun x ↦ F x i) q := by rfl

/-- Second-order kinetic differential operator $\partial_i (G^{ij} \partial_j f)$ on real fields
for a constant kinetic matrix `G`. -/
noncomputable def kineticDivGradR (G : Matrix (Fin n) (Fin n) ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (q : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, spatialPartial i (fun x ↦ ∑ j : Fin n, G i j * spatialPartial j f x) q

theorem kineticDivGradR_def (G : Matrix (Fin n) (Fin n) ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    kineticDivGradR G f =
      fun q ↦ ∑ i : Fin n, spatialPartial i (fun x ↦ ∑ j : Fin n, G i j * spatialPartial j f x) q
    := by rfl

@[simp]
theorem kineticDivGradR_apply (G : Matrix (Fin n) (Fin n) ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (q : EuclideanSpace ℝ (Fin n)) :
    kineticDivGradR G f q =
      ∑ i : Fin n, spatialPartial i (fun x ↦ ∑ j : Fin n, G i j * spatialPartial j f x) q := by
  rfl

/-- Second-order kinetic differential operator $\partial_i (G^{ij} \partial_j \psi)$ on complex
wavefunctions for a constant real kinetic matrix `G`. -/
noncomputable def kineticDivGradC (G : Matrix (Fin n) (Fin n) ℝ)
    (ψ : EuclideanSpace ℝ (Fin n) → ℂ) (q : EuclideanSpace ℝ (Fin n)) : ℂ :=
  ∑ i : Fin n, spatialPartialC i (fun x ↦ ∑ j : Fin n, (G i j : ℂ) * spatialPartialC j ψ x) q

theorem kineticDivGradC_def (G : Matrix (Fin n) (Fin n) ℝ)
    (ψ : EuclideanSpace ℝ (Fin n) → ℂ) :
    kineticDivGradC G ψ = fun q ↦
      ∑ i : Fin n, spatialPartialC i (fun x ↦ ∑ j : Fin n, (G i j : ℂ) * spatialPartialC j ψ x) q
    := by rfl

@[simp]
theorem kineticDivGradC_apply (G : Matrix (Fin n) (Fin n) ℝ)
    (ψ : EuclideanSpace ℝ (Fin n) → ℂ) (q : EuclideanSpace ℝ (Fin n)) :
    kineticDivGradC G ψ q =
      ∑ i : Fin n, spatialPartialC i (fun x ↦ ∑ j : Fin n, (G i j : ℂ) * spatialPartialC j ψ x) q
    := by rfl

theorem spatialPartial_eq_inner_gradient {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {q : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f q) (i : Fin n) :
    spatialPartial i f q = gradient f q i := by
  rw [spatialPartial_apply, hf.hasGradientAt.fderiv_apply, EuclideanSpace.inner_single_right]
  simp

theorem euclidDiv_eq_dynamics_divergence
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (q : EuclideanSpace ℝ (Fin n)) :
    euclidDiv F q =
      Dynamics.divergence (fun x : Fin n → ℝ ↦ (F ((EuclideanSpace.equiv (Fin n) ℝ).symm x)).ofLp)
        (EuclideanSpace.equiv (Fin n) ℝ q) := by
  rw [euclidDiv_apply, Dynamics.divergence_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [spatialPartial_apply, Dynamics.partialDeriv_def]
  let e := EuclideanSpace.equiv (Fin n) ℝ
  let L : (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toFun := fun y ↦ e.symm y
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := e.symm.continuous }
  let L' : EuclideanSpace ℝ (Fin n) →L[ℝ] (Fin n → ℝ) :=
    { toFun := fun x ↦ e x
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := e.continuous }
  change fderiv ℝ (fun x ↦ F x i) q (EuclideanSpace.single i 1) =
    fderiv ℝ (fun y ↦ (fun x ↦ F x i) (L y)) (L' q) (Pi.single i 1)
  by_cases hF : DifferentiableAt ℝ (fun x ↦ F x i) q
  · have hc : HasFDerivAt (fun y : Fin n → ℝ ↦ (fun x ↦ F x i) (L y))
        ((fderiv ℝ (fun x ↦ F x i) q).comp L) (L' q) := by
      simpa only [Function.comp_def, L, L', ContinuousLinearEquiv.apply_symm_apply] using
        hF.hasFDerivAt.comp (L' q) (L.hasFDerivAt (x := L' q))
    rw [hc.fderiv]
    simp [L, e, PiLp.toLp_single]
  · have hF' : ¬ DifferentiableAt ℝ (fun y : Fin n → ℝ ↦ (fun x ↦ F x i) (L y)) (L' q) := by
      intro hd
      apply hF
      have : (fun x ↦ F x i) = fun x ↦ (fun y ↦ F (L y) i) (L' x) := by
        funext x; change (F x).ofLp i = (F (e.symm (e x))).ofLp i; rw [e.symm_apply_apply]
      rw [this]
      exact hd.comp q L'.differentiableAt
    rw [fderiv_zero_of_not_differentiableAt hF, fderiv_zero_of_not_differentiableAt hF']
    simp

theorem kineticDivGradR_eq_euclidDiv (G : Matrix (Fin n) (Fin n) ℝ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Differentiable ℝ f)
    (q : EuclideanSpace ℝ (Fin n)) :
    kineticDivGradR G f q =
      euclidDiv (fun x ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) G (gradient f x)) q := by
  rw [kineticDivGradR_apply, euclidDiv_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  funext x
  rw [Matrix.toEuclideanCLM_apply_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [spatialPartial_eq_inner_gradient (hf x) j]

end DifferentialOperators

section MadelungAndGuidance

variable {n : ℕ}

/-- Schrödinger equation (`\eqref{Schroedinger}`) for a generalized constant symmetric kinetic
matrix `G`, real potential `V`, and Planck parameter `hbar`. -/
def IsSchrodingerSol (G : Matrix (Fin n) (Fin n) ℝ)
    (V : EuclideanSpace ℝ (Fin n) → ℝ) (hbar : ℝ)
    (ψ : EuclideanSpace ℝ (Fin n) → ℝ → ℂ) : Prop :=
  ∀ q t, Complex.I * (hbar : ℂ) * timeDerivC ψ q t =
    -((hbar : ℂ) ^ 2 / 2) * kineticDivGradC G (fun x ↦ ψ x t) q + (V q : ℂ) * ψ q t

theorem isSchrodingerSol_def (G : Matrix (Fin n) (Fin n) ℝ)
    (V : EuclideanSpace ℝ (Fin n) → ℝ) (hbar : ℝ)
    (ψ : EuclideanSpace ℝ (Fin n) → ℝ → ℂ) :
    IsSchrodingerSol G V hbar ψ = (∀ q t, Complex.I * (hbar : ℂ) * timeDerivC ψ q t =
      -((hbar : ℂ) ^ 2 / 2) * kineticDivGradC G (fun x ↦ ψ x t) q + (V q : ℂ) * ψ q t) := by
  rfl

@[simp]
theorem isSchrodingerSol_iff {G : Matrix (Fin n) (Fin n) ℝ}
    {V : EuclideanSpace ℝ (Fin n) → ℝ} {hbar : ℝ}
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ → ℂ} :
    IsSchrodingerSol G V hbar ψ ↔ ∀ q t, Complex.I * (hbar : ℂ) * timeDerivC ψ q t =
      -((hbar : ℂ) ^ 2 / 2) * kineticDivGradC G (fun x ↦ ψ x t) q + (V q : ℂ) * ψ q t :=
  Iff.rfl

/-- Polar (WKB) wavefunction ansatz $\psi(q,t) = R(q,t) e^{i S(q,t)/\hbar}$ (`\eqref{WKB}`). -/
noncomputable def polarWavefunction (R S : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (hbar : ℝ)
    (q : EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℂ :=
  (R q t : ℂ) * Complex.exp (Complex.I * (S q t : ℂ) / (hbar : ℂ))

theorem polarWavefunction_def (R S : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (hbar : ℝ) :
    polarWavefunction R S hbar =
      fun q t ↦ (R q t : ℂ) * Complex.exp (Complex.I * (S q t : ℂ) / (hbar : ℂ)) := by rfl

@[simp]
theorem polarWavefunction_apply (R S : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (hbar : ℝ)
    (q : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    polarWavefunction R S hbar q t =
      (R q t : ℂ) * Complex.exp (Complex.I * (S q t : ℂ) / (hbar : ℂ)) := by rfl

/-- Probability density $\rho = |\psi|^2 = R^2$ (`\eqref{current}`). -/
def probDensity (R : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (q : EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ :=
  (R q t) ^ 2

theorem probDensity_def (R : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) :
    probDensity R = fun q t ↦ (R q t) ^ 2 := by rfl

@[simp]
theorem probDensity_apply (R : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (q : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    probDensity R q t = (R q t) ^ 2 := by rfl

theorem normSq_polarWavefunction (R S : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (hbar : ℝ)
    (q : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    ‖polarWavefunction R S hbar q t‖ ^ 2 = probDensity R q t := by
  have hexp : Complex.I * (S q t : ℂ) / (hbar : ℂ) = ↑(S q t / hbar) * Complex.I := by
    push_cast; ring
  rw [polarWavefunction_apply, norm_mul, hexp, Complex.norm_exp_ofReal_mul_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs, sq_abs, probDensity_apply]

/-- Probability current $j^i = R^2 G^{ij}\partial_j S$ (`\eqref{current}`). -/
noncomputable def probCurrent (G : Matrix (Fin n) (Fin n) ℝ)
    (R S : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (q : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  (R q t) ^ 2 • Matrix.toEuclideanCLM (𝕜 := ℝ) G (gradient (fun x ↦ S x t) q)

theorem probCurrent_def (G : Matrix (Fin n) (Fin n) ℝ)
    (R S : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) :
    probCurrent G R S =
      fun q t ↦ (R q t) ^ 2 • Matrix.toEuclideanCLM (𝕜 := ℝ) G (gradient (fun x ↦ S x t) q) := by
  rfl

@[simp]
theorem probCurrent_apply (G : Matrix (Fin n) (Fin n) ℝ)
    (R S : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (q : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    probCurrent G R S q t =
      (R q t) ^ 2 • Matrix.toEuclideanCLM (𝕜 := ℝ) G (gradient (fun x ↦ S x t) q) := by rfl

/-- Quantum potential $Q = -\frac{\hbar^2}{2R} \partial_i(G^{ij}\partial_j R)$
(`\eqref{Qpotential}`). -/
noncomputable def quantumPotential (G : Matrix (Fin n) (Fin n) ℝ) (hbar : ℝ)
    (R : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (q : EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ :=
  -(hbar ^ 2 / (2 * R q t)) * kineticDivGradR G (fun x ↦ R x t) q

theorem quantumPotential_def (G : Matrix (Fin n) (Fin n) ℝ) (hbar : ℝ)
    (R : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) :
    quantumPotential G hbar R =
      fun q t ↦ -(hbar ^ 2 / (2 * R q t)) * kineticDivGradR G (fun x ↦ R x t) q := by rfl

@[simp]
theorem quantumPotential_apply (G : Matrix (Fin n) (Fin n) ℝ) (hbar : ℝ)
    (R : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (q : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    quantumPotential G hbar R q t =
      -(hbar ^ 2 / (2 * R q t)) * kineticDivGradR G (fun x ↦ R x t) q := by rfl

/-- Continuity equation $\partial_t(R^2) + \partial_i(R^2 G^{ij}\partial_j S) = 0$
(`\eqref{continuity}`). -/
def SatisfiesContinuityEq (G : Matrix (Fin n) (Fin n) ℝ)
    (R S : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) : Prop :=
  ∀ q t, timeDerivR (probDensity R) q t + euclidDiv (fun x ↦ probCurrent G R S x t) q = 0

theorem satisfiesContinuityEq_def (G : Matrix (Fin n) (Fin n) ℝ)
    (R S : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) :
    SatisfiesContinuityEq G R S =
      (∀ q t, timeDerivR (probDensity R) q t + euclidDiv (fun x ↦ probCurrent G R S x t) q = 0) :=
  by rfl

@[simp]
theorem satisfiesContinuityEq_iff {G : Matrix (Fin n) (Fin n) ℝ}
    {R S : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} :
    SatisfiesContinuityEq G R S ↔
      ∀ q t, timeDerivR (probDensity R) q t + euclidDiv (fun x ↦ probCurrent G R S x t) q = 0 :=
  Iff.rfl

/-- Quantum Hamilton--Jacobi equation
$\partial_t S + \frac{1}{2} \partial_i S\, G^{ij}\, \partial_j S + V + Q = 0$ (`\eqref{QHJ}`). -/
def SatisfiesQHJ (G : Matrix (Fin n) (Fin n) ℝ) (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (hbar : ℝ) (R S : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) : Prop :=
  ∀ q t, timeDerivR S q t +
    (1 / 2 : ℝ) * ⟪gradient (fun x ↦ S x t) q,
      Matrix.toEuclideanCLM (𝕜 := ℝ) G (gradient (fun x ↦ S x t) q)⟫_ℝ +
    V q + quantumPotential G hbar R q t = 0

theorem satisfiesQHJ_def (G : Matrix (Fin n) (Fin n) ℝ) (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (hbar : ℝ) (R S : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) :
    SatisfiesQHJ G V hbar R S = (∀ q t, timeDerivR S q t +
      (1 / 2 : ℝ) * ⟪gradient (fun x ↦ S x t) q,
        Matrix.toEuclideanCLM (𝕜 := ℝ) G (gradient (fun x ↦ S x t) q)⟫_ℝ +
      V q + quantumPotential G hbar R q t = 0) := by rfl

@[simp]
theorem satisfiesQHJ_iff {G : Matrix (Fin n) (Fin n) ℝ} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {hbar : ℝ} {R S : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} :
    SatisfiesQHJ G V hbar R S ↔ ∀ q t, timeDerivR S q t +
      (1 / 2 : ℝ) * ⟪gradient (fun x ↦ S x t) q,
        Matrix.toEuclideanCLM (𝕜 := ℝ) G (gradient (fun x ↦ S x t) q)⟫_ℝ +
      V q + quantumPotential G hbar R q t = 0 := Iff.rfl

/-- Ensemble transport equation $\partial_t \rho + \partial_i(\rho v^i) = 0$
(`\eqref{transport}`). -/
def SatisfiesTransportEq (ρ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (v : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ q t, timeDerivR ρ q t + euclidDiv (fun x ↦ ρ x t • v x t) q = 0

theorem satisfiesTransportEq_def (ρ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (v : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)) :
    SatisfiesTransportEq ρ v =
      (∀ q t, timeDerivR ρ q t + euclidDiv (fun x ↦ ρ x t • v x t) q = 0) := by rfl

@[simp]
theorem satisfiesTransportEq_iff {ρ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {v : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)} :
    SatisfiesTransportEq ρ v ↔
      ∀ q t, timeDerivR ρ q t + euclidDiv (fun x ↦ ρ x t • v x t) q = 0 := Iff.rfl

/-- Bohmian velocity field $v(q, t) = G \nabla S(q, t)$ (`\eqref{guidance}`). -/
noncomputable def bohmianVelocity (G : Matrix (Fin n) (Fin n) ℝ)
    (S : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (q : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) G (gradient (fun x ↦ S x t) q)

theorem bohmianVelocity_def (G : Matrix (Fin n) (Fin n) ℝ)
    (S : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) :
    bohmianVelocity G S =
      fun q t ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) G (gradient (fun x ↦ S x t) q) := by rfl

@[simp]
theorem bohmianVelocity_apply (G : Matrix (Fin n) (Fin n) ℝ)
    (S : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (q : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    bohmianVelocity G S q t =
      Matrix.toEuclideanCLM (𝕜 := ℝ) G (gradient (fun x ↦ S x t) q) := by rfl

/-- Bohmian guidance ODE $\dot q(t) = G \nabla S(q(t), t)$ (`\eqref{guidance}`). -/
def IsBohmianTrajectory (G : Matrix (Fin n) (Fin n) ℝ)
    (S : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (qB : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ t, HasDerivAt qB (bohmianVelocity G S (qB t) t) t

theorem isBohmianTrajectory_def (G : Matrix (Fin n) (Fin n) ℝ)
    (S : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (qB : ℝ → EuclideanSpace ℝ (Fin n)) :
    IsBohmianTrajectory G S qB = (∀ t, HasDerivAt qB (bohmianVelocity G S (qB t) t) t) := by rfl

@[simp]
theorem isBohmianTrajectory_iff {G : Matrix (Fin n) (Fin n) ℝ}
    {S : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {qB : ℝ → EuclideanSpace ℝ (Fin n)} :
    IsBohmianTrajectory G S qB ↔ ∀ t, HasDerivAt qB (bohmianVelocity G S (qB t) t) t :=
  Iff.rfl

/-- Classical Hamilton's equations $\dot q = \partial H / \partial p$,
$\dot p = -\partial H / \partial q$ (`\eqref{clequm}`). -/
def IsClassicalHamiltonianTraj
    (H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (q p : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ t, HasDerivAt q (gradient (fun p' ↦ H (q t) p') (p t)) t ∧
       HasDerivAt p (-gradient (fun q' ↦ H q' (p t)) (q t)) t

theorem isClassicalHamiltonianTraj_def
    (H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (q p : ℝ → EuclideanSpace ℝ (Fin n)) :
    IsClassicalHamiltonianTraj H q p =
      (∀ t, HasDerivAt q (gradient (fun p' ↦ H (q t) p') (p t)) t ∧
            HasDerivAt p (-gradient (fun q' ↦ H q' (p t)) (q t)) t) := by rfl

@[simp]
theorem isClassicalHamiltonianTraj_iff
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {q p : ℝ → EuclideanSpace ℝ (Fin n)} :
    IsClassicalHamiltonianTraj H q p ↔
      ∀ t, HasDerivAt q (gradient (fun p' ↦ H (q t) p') (p t)) t ∧
           HasDerivAt p (-gradient (fun q' ↦ H q' (p t)) (q t)) t := Iff.rfl

private lemma hasDerivAt_ofReal_comp {g : ℝ → ℝ} {g' t : ℝ} (hg : HasDerivAt g g' t) :
    HasDerivAt (fun τ ↦ (g τ : ℂ)) (g' : ℂ) t :=
  Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hg

private lemma hasFDerivAt_ofReal_comp {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {f' : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ} {q : EuclideanSpace ℝ (Fin n)}
    (hf : HasFDerivAt f f' q) :
    HasFDerivAt (fun x ↦ (f x : ℂ)) (Complex.ofRealCLM.comp f') q :=
  Complex.ofRealCLM.hasFDerivAt.comp q hf

private lemma spatialPartialC_ofReal {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {q : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f q) (i : Fin n) :
    spatialPartialC i (fun x ↦ (f x : ℂ)) q = (spatialPartial i f q : ℂ) := by
  have h := (hasFDerivAt_ofReal_comp hf.hasFDerivAt).fderiv
  rw [spatialPartialC_apply, spatialPartial_apply, h]
  simp

private lemma spatialPartial_mul {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    {q : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f q) (hg : DifferentiableAt ℝ g q)
    (i : Fin n) :
    spatialPartial i (fun x ↦ f x * g x) q =
      spatialPartial i f q * g q + f q * spatialPartial i g q := by
  rw [spatialPartial_apply, fderiv_fun_mul hf hg]
  simp only [add_apply, smul_apply, smul_eq_mul, spatialPartial_apply]
  ring

private lemma spatialPartialC_mul {f g : EuclideanSpace ℝ (Fin n) → ℂ}
    {q : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f q) (hg : DifferentiableAt ℝ g q)
    (i : Fin n) :
    spatialPartialC i (fun x ↦ f x * g x) q =
      spatialPartialC i f q * g q + f q * spatialPartialC i g q := by
  rw [spatialPartialC_apply, fderiv_fun_mul hf hg]
  simp only [add_apply, smul_apply, smul_eq_mul, spatialPartialC_apply]
  ring

private lemma spatialPartial_sq {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {q : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f q) (i : Fin n) :
    spatialPartial i (fun x ↦ (f x) ^ 2) q = 2 * f q * spatialPartial i f q := by
  have heq : (fun x ↦ (f x) ^ 2) = fun x ↦ f x * f x := funext fun x ↦ sq (f x)
  rw [heq, spatialPartial_mul hf hf i]
  ring

private lemma differentiableAt_spatialPartial {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {q : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ 2 f q) (i : Fin n) :
    DifferentiableAt ℝ (spatialPartial i f) q := by
  have hf1 : DifferentiableAt ℝ (fderiv ℝ f) q :=
    (hf.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).differentiableAt.comp q hf1

private lemma differentiableAt_spatialPartialC {ψ : EuclideanSpace ℝ (Fin n) → ℂ}
    {q : EuclideanSpace ℝ (Fin n)} (hψ : ContDiffAt ℝ 2 ψ q) (i : Fin n) :
    DifferentiableAt ℝ (spatialPartialC i ψ) q := by
  have hψ1 : DifferentiableAt ℝ (fderiv ℝ ψ) q :=
    (hψ.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  exact (ContinuousLinearMap.apply ℝ ℂ (EuclideanSpace.single i 1)).differentiableAt.comp q hψ1

private lemma spatialPartialC_const_mul {c : ℂ} {ψ : EuclideanSpace ℝ (Fin n) → ℂ}
    {q : EuclideanSpace ℝ (Fin n)} (hψ : DifferentiableAt ℝ ψ q) (i : Fin n) :
    spatialPartialC i (fun x ↦ c * ψ x) q = c * spatialPartialC i ψ q := by
  have h := (hψ.hasFDerivAt.const_mul c).fderiv
  rw [spatialPartialC_apply, h]
  simp [spatialPartialC_apply]

private lemma spatialPartial_const_mul {c : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {q : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f q) (i : Fin n) :
    spatialPartial i (fun x ↦ c * f x) q = c * spatialPartial i f q := by
  have h := (hf.hasFDerivAt.const_mul c).fderiv
  rw [spatialPartial_apply, h]
  simp [spatialPartial_apply]

private lemma spatialPartialC_add {f g : EuclideanSpace ℝ (Fin n) → ℂ}
    {q : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f q) (hg : DifferentiableAt ℝ g q)
    (i : Fin n) :
    spatialPartialC i (fun x ↦ f x + g x) q =
      spatialPartialC i f q + spatialPartialC i g q := by
  rw [spatialPartialC_apply, fderiv_fun_add hf hg]
  simp only [add_apply, spatialPartialC_apply]

private lemma spatialPartial_add {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    {q : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f q) (hg : DifferentiableAt ℝ g q)
    (i : Fin n) :
    spatialPartial i (fun x ↦ f x + g x) q =
      spatialPartial i f q + spatialPartial i g q := by
  rw [spatialPartial_apply, fderiv_fun_add hf hg]
  simp only [add_apply, spatialPartial_apply]

private lemma spatialPartialC_finset_sum {ι : Type*} (s : Finset ι)
    {f : ι → EuclideanSpace ℝ (Fin n) → ℂ} {q : EuclideanSpace ℝ (Fin n)}
    (hf : ∀ k ∈ s, DifferentiableAt ℝ (f k) q) (i : Fin n) :
    spatialPartialC i (fun x ↦ ∑ k ∈ s, f k x) q = ∑ k ∈ s, spatialPartialC i (f k) q := by
  have h := (HasFDerivAt.fun_sum (fun k hk ↦ (hf k hk).hasFDerivAt)).fderiv
  rw [spatialPartialC_apply, h]
  simp [spatialPartialC_apply]

private lemma spatialPartial_finset_sum {ι : Type*} (s : Finset ι)
    {f : ι → EuclideanSpace ℝ (Fin n) → ℝ} {q : EuclideanSpace ℝ (Fin n)}
    (hf : ∀ k ∈ s, DifferentiableAt ℝ (f k) q) (i : Fin n) :
    spatialPartial i (fun x ↦ ∑ k ∈ s, f k x) q = ∑ k ∈ s, spatialPartial i (f k) q := by
  have h := (HasFDerivAt.fun_sum (fun k hk ↦ (hf k hk).hasFDerivAt)).fderiv
  rw [spatialPartial_apply, h]
  simp [spatialPartial_apply]

private lemma spatialPartialC_exp_phase {S : EuclideanSpace ℝ (Fin n) → ℝ} {hbar : ℝ}
    {q : EuclideanSpace ℝ (Fin n)} (hS : DifferentiableAt ℝ S q) (i : Fin n) :
    spatialPartialC i (fun x ↦ Complex.exp (Complex.I * (S x : ℂ) / (hbar : ℂ))) q =
      (Complex.I / (hbar : ℂ)) * (spatialPartial i S q : ℂ) *
        Complex.exp (Complex.I * (S q : ℂ) / (hbar : ℂ)) := by
  let g : EuclideanSpace ℝ (Fin n) → ℂ := fun x ↦ Complex.I * (S x : ℂ) / (hbar : ℂ)
  have hg : HasFDerivAt g
      (((Complex.I / (hbar : ℂ)) • Complex.ofRealCLM).comp (fderiv ℝ S q)) q := by
    have h1 : HasFDerivAt (fun x ↦ (S x : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ S q)) q :=
      hasFDerivAt_ofReal_comp hS.hasFDerivAt
    have h2 : HasFDerivAt (fun x ↦ (Complex.I / (hbar : ℂ)) * (S x : ℂ))
        ((Complex.I / (hbar : ℂ)) • (Complex.ofRealCLM.comp (fderiv ℝ S q))) q :=
      h1.const_mul (Complex.I / (hbar : ℂ))
    have heq : (fun x ↦ (Complex.I / (hbar : ℂ)) * (S x : ℂ)) = g := funext fun x ↦ by
      simp only [g]; ring
    rw [heq] at h2
    simpa [ContinuousLinearMap.smul_comp] using h2
  have hexp : HasFDerivAt (fun x ↦ Complex.exp (g x))
      ((Complex.exp (g q)) • (((Complex.I / (hbar : ℂ)) • Complex.ofRealCLM).comp (fderiv ℝ S q)))
      q :=
    (Complex.hasDerivAt_exp (g q)).comp_hasFDerivAt q hg
  rw [spatialPartialC_apply, hexp.fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
    smul_eq_mul, g]
  rw [spatialPartial_apply]
  ring

/-- **Madelung--Schrödinger equivalence (`PUBohmian.tex:123-164`, `\eqref{Schroedinger}`,
`\eqref{continuity}`, `\eqref{QHJ}`).**
For a constant symmetric kinetic tensor `G`, positive `C^2`-in-space / `C^1`-in-time amplitude `R`,
`C^2`-in-space / `C^1`-in-time phase `S`, real potential `V`, and `hbar ≠ 0`, the polar
wavefunction $\psi = R e^{iS/\hbar}$ solves the Schrödinger equation if and only if `(R, S)` solves
both the continuity equation `\eqref{continuity}` and the quantum Hamilton--Jacobi equation
`\eqref{QHJ}`. -/
theorem polarWavefunction_schrodinger_iff_continuity_qhj
    {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.IsSymm)
    {V : EuclideanSpace ℝ (Fin n) → ℝ} {hbar : ℝ} (hhbar : hbar ≠ 0)
    {R S : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hR_pos : ∀ q t, 0 < R q t)
    (hR_t : ∀ q t, DifferentiableAt ℝ (fun τ ↦ R q τ) t)
    (hS_t : ∀ q t, DifferentiableAt ℝ (fun τ ↦ S q τ) t)
    (hR_x : ∀ t, ContDiff ℝ 2 (fun x ↦ R x t))
    (hS_x : ∀ t, ContDiff ℝ 2 (fun x ↦ S x t)) :
    IsSchrodingerSol G V hbar (polarWavefunction R S hbar) ↔
      SatisfiesContinuityEq G R S ∧ SatisfiesQHJ G V hbar R S := by
  have hpt : ∀ q t,
      (Complex.I * (hbar : ℂ) * timeDerivC (polarWavefunction R S hbar) q t =
        -((hbar : ℂ) ^ 2 / 2) * kineticDivGradC G (fun x ↦ polarWavefunction R S hbar x t) q +
          (V q : ℂ) * polarWavefunction R S hbar q t) ↔
      (timeDerivR (probDensity R) q t + euclidDiv (fun x ↦ probCurrent G R S x t) q = 0 ∧
       timeDerivR S q t +
         (1 / 2 : ℝ) * ⟪gradient (fun x ↦ S x t) q,
           Matrix.toEuclideanCLM (𝕜 := ℝ) G (gradient (fun x ↦ S x t) q)⟫_ℝ +
         V q + quantumPotential G hbar R q t = 0) := by
    intro q t
    let Rt := fun x ↦ R x t
    let St := fun x ↦ S x t
    let E : EuclideanSpace ℝ (Fin n) → ℂ :=
      fun x ↦ Complex.exp (Complex.I * (St x : ℂ) / (hbar : ℂ))
    have hR2 : ContDiff ℝ 2 Rt := hR_x t
    have hS2 : ContDiff ℝ 2 St := hS_x t
    have hRdiff : ∀ x, DifferentiableAt ℝ Rt x :=
      fun x ↦ (hR2.differentiable (by decide)).differentiableAt
    have hSdiff : ∀ x, DifferentiableAt ℝ St x :=
      fun x ↦ (hS2.differentiable (by decide)).differentiableAt
    have hE_ne : E q ≠ 0 := Complex.exp_ne_zero _
    have hE_diff : ∀ x, DifferentiableAt ℝ E x := fun x ↦ by
      have hSc : DifferentiableAt ℝ (fun y ↦ (St y : ℂ)) x :=
        Complex.ofRealCLM.differentiableAt.comp x (hSdiff x)
      have hg : DifferentiableAt ℝ (fun y ↦ Complex.I * (St y : ℂ) / (hbar : ℂ)) x := by
        have heq : (fun y ↦ Complex.I * (St y : ℂ) / (hbar : ℂ)) =
            fun y ↦ (Complex.I / (hbar : ℂ)) * (St y : ℂ) :=
          funext fun y ↦ by ring
        rw [heq]
        exact hSc.const_mul (Complex.I / (hbar : ℂ))
      exact hg.cexp
    have hRc_diff : ∀ x, DifferentiableAt ℝ (fun y ↦ (Rt y : ℂ)) x :=
      fun x ↦ Complex.ofRealCLM.differentiableAt.comp x (hRdiff x)
    have hψ_eq : (fun x ↦ polarWavefunction R S hbar x t) = fun x ↦ (Rt x : ℂ) * E x := rfl
    have htime : timeDerivC (polarWavefunction R S hbar) q t =
        ((timeDerivR R q t : ℂ) +
          (Complex.I / (hbar : ℂ)) * (R q t : ℂ) * (timeDerivR S q t : ℂ)) * E q := by
      have hRt : HasDerivAt (fun τ ↦ (R q τ : ℂ)) (timeDerivR R q t : ℂ) t :=
        hasDerivAt_ofReal_comp (hR_t q t).hasDerivAt
      have hSt : HasDerivAt (fun τ ↦ Complex.I * (S q τ : ℂ) / (hbar : ℂ))
          ((Complex.I / (hbar : ℂ)) * (timeDerivR S q t : ℂ)) t := by
        have h0 := (hasDerivAt_ofReal_comp (hS_t q t).hasDerivAt).const_mul (Complex.I / (hbar : ℂ))
        have heq : (fun τ ↦ (Complex.I / (hbar : ℂ)) * (S q τ : ℂ)) =
            fun τ ↦ Complex.I * (S q τ : ℂ) / (hbar : ℂ) := funext fun τ ↦ by ring
        rwa [heq] at h0
      have hEt : HasDerivAt (fun τ ↦ Complex.exp (Complex.I * (S q τ : ℂ) / (hbar : ℂ)))
          ((Complex.I / (hbar : ℂ)) * (timeDerivR S q t : ℂ) * E q) t :=
        ((Complex.hasDerivAt_exp _).comp t hSt).congr_deriv (by dsimp only [E]; ring)
      have hprod := hRt.fun_mul hEt
      rw [timeDerivC_apply, show (fun τ ↦ polarWavefunction R S hbar q τ) =
        fun τ ↦ (R q τ : ℂ) * Complex.exp (Complex.I * (S q τ : ℂ) / (hbar : ℂ)) from rfl,
        hprod.deriv]
      ring
    have hfirst : ∀ j x, spatialPartialC j (fun y ↦ polarWavefunction R S hbar y t) x =
        ((spatialPartial j Rt x : ℂ) +
          (Complex.I / (hbar : ℂ)) * (Rt x : ℂ) * (spatialPartial j St x : ℂ)) * E x := by
      intro j x
      rw [hψ_eq, spatialPartialC_mul (hRc_diff x) (hE_diff x) j,
        spatialPartialC_ofReal (hRdiff x) j, spatialPartialC_exp_phase (hSdiff x) j]
      ring
    have hkinC : kineticDivGradC G (fun x ↦ polarWavefunction R S hbar x t) q =
        ((kineticDivGradR G Rt q : ℂ) +
          (Complex.I / (hbar : ℂ)) *
            ((∑ i, ∑ j, (G i j : ℂ) * (spatialPartial i Rt q : ℂ) * (spatialPartial j St q : ℂ)) +
              ((∑ i, spatialPartial i (fun x ↦ ∑ j, G i j * Rt x * spatialPartial j St x) q : ℝ) :
                ℂ)) -
          (1 / (hbar : ℂ) ^ 2) * (Rt q : ℂ) *
            ∑ i, ∑ j, (G i j : ℂ) * (spatialPartial i St q : ℂ) * (spatialPartial j St q : ℂ)) *
          E q := by
      rw [kineticDivGradC_apply]
      have hterm : ∀ i, spatialPartialC i
          (fun x ↦ ∑ j : Fin n, (G i j : ℂ) *
            spatialPartialC j (fun y ↦ polarWavefunction R S hbar y t) x) q =
          (((spatialPartial i (fun x ↦ ∑ j, G i j * spatialPartial j Rt x) q : ℂ) +
            (Complex.I / (hbar : ℂ)) *
              ((∑ j, (G i j : ℂ) * (spatialPartial j Rt q : ℂ) * (spatialPartial i St q : ℂ)) +
               (spatialPartial i (fun x ↦ ∑ j, G i j * Rt x * spatialPartial j St x) q : ℂ)) -
            (1 / (hbar : ℂ) ^ 2) * (Rt q : ℂ) *
              ∑ j, (G i j : ℂ) * (spatialPartial j St q : ℂ) * (spatialPartial i St q : ℂ))) *
            E q := by
        intro i
        have hRj_diff : ∀ j x, DifferentiableAt ℝ (spatialPartial j Rt) x :=
          fun j x ↦ differentiableAt_spatialPartial (hR2.contDiffAt) j
        have hSj_diff : ∀ j x, DifferentiableAt ℝ (spatialPartial j St) x :=
          fun j x ↦ differentiableAt_spatialPartial (hS2.contDiffAt) j
        have hsplit : (fun x ↦ ∑ j : Fin n, (G i j : ℂ) *
              spatialPartialC j (fun y ↦ polarWavefunction R S hbar y t) x) =
            fun x ↦ ((∑ j : Fin n, G i j * spatialPartial j Rt x : ℝ) : ℂ) * E x +
              (Complex.I / (hbar : ℂ)) *
                ((∑ j : Fin n, G i j * Rt x * spatialPartial j St x : ℝ) : ℂ) * E x := by
          funext x
          simp_rw [hfirst]
          push_cast
          simp only [add_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
          refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ ↦ by ring)
            (Finset.sum_congr rfl fun j _ ↦ by ring)
        let f1 : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ∑ j : Fin n, G i j * spatialPartial j Rt x
        let f2 : EuclideanSpace ℝ (Fin n) → ℝ :=
          fun x ↦ ∑ j : Fin n, G i j * Rt x * spatialPartial j St x
        have hf1_diff : DifferentiableAt ℝ f1 q := DifferentiableAt.fun_sum fun j _ ↦
          (hRj_diff j q).const_mul _
        have hf2_diff : DifferentiableAt ℝ f2 q := DifferentiableAt.fun_sum fun j _ ↦
          ((hRdiff q).const_mul _).mul (hSj_diff j q)
        have hcf1 : DifferentiableAt ℝ (fun x ↦ (f1 x : ℂ)) q :=
          Complex.ofRealCLM.differentiableAt.comp q hf1_diff
        have hcf2 : DifferentiableAt ℝ (fun x ↦ (f2 x : ℂ)) q :=
          Complex.ofRealCLM.differentiableAt.comp q hf2_diff
        have hterm1 : DifferentiableAt ℝ (fun x ↦ (f1 x : ℂ) * E x) q := hcf1.mul (hE_diff q)
        have hterm2 : DifferentiableAt ℝ
            (fun x ↦ (Complex.I / (hbar : ℂ)) * (f2 x : ℂ) * E x) q :=
          (hcf2.const_mul _).mul (hE_diff q)
        rw [hsplit, spatialPartialC_add hterm1 hterm2 i,
          spatialPartialC_mul hcf1 (hE_diff q) i,
          spatialPartialC_mul (hcf2.const_mul _) (hE_diff q) i,
          spatialPartialC_const_mul hcf2 i,
          spatialPartialC_ofReal hf1_diff i, spatialPartialC_ofReal hf2_diff i,
          spatialPartialC_exp_phase (hSdiff q) i]
        have hf1_val : f1 q = ∑ j, G i j * spatialPartial j Rt q := rfl
        have hf2_val : f2 q = ∑ j, G i j * Rt q * spatialPartial j St q := rfl
        rw [hf1_val, hf2_val]
        dsimp only [f1, f2]
        push_cast
        have hsum1 :
            (∑ j : Fin n, (G i j : ℂ) * (spatialPartial j Rt q : ℂ)) *
              (Complex.I / (hbar : ℂ) * (spatialPartial i St q : ℂ) * E q) =
            (Complex.I / (hbar : ℂ)) *
              (∑ j : Fin n, (G i j : ℂ) * (spatialPartial j Rt q : ℂ) *
                (spatialPartial i St q : ℂ)) * E q := by
          rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
        have hsum2 :
            Complex.I / (hbar : ℂ) *
              (∑ j : Fin n, (G i j : ℂ) * (Rt q : ℂ) * (spatialPartial j St q : ℂ)) *
              (Complex.I / (hbar : ℂ) * (spatialPartial i St q : ℂ) * E q) =
            -((1 / (hbar : ℂ) ^ 2) * (Rt q : ℂ) *
              (∑ j : Fin n, (G i j : ℂ) * (spatialPartial j St q : ℂ) *
                (spatialPartial i St q : ℂ))) * E q := by
          rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, neg_mul, Finset.sum_mul,
            ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          linear_combination ((G i j : ℂ) * (Rt q : ℂ) * (spatialPartial j St q : ℂ) *
            (spatialPartial i St q : ℂ) * E q / (hbar : ℂ) ^ 2) * Complex.I_sq
        rw [hsum1, hsum2]
        ring
      simp_rw [hterm]
      rw [← Finset.sum_mul, kineticDivGradR_apply]
      have hswap1 : (∑ i : Fin n, ∑ j : Fin n, (G i j : ℂ) * (spatialPartial j Rt q : ℂ) *
            (spatialPartial i St q : ℂ)) =
          ∑ i : Fin n, ∑ j : Fin n, (G i j : ℂ) * (spatialPartial i Rt q : ℂ) *
            (spatialPartial j St q : ℂ) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hG.apply i j]
      have hswap2 : (∑ i : Fin n, ∑ j : Fin n, (G i j : ℂ) * (spatialPartial j St q : ℂ) *
            (spatialPartial i St q : ℂ)) =
          ∑ i : Fin n, ∑ j : Fin n, (G i j : ℂ) * (spatialPartial i St q : ℂ) *
            (spatialPartial j St q : ℂ) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hG.apply i j]
      push_cast
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hswap1, hswap2]
    have hcont_lhs : timeDerivR (probDensity R) q t + euclidDiv (fun x ↦ probCurrent G R S x t) q =
        2 * R q t * timeDerivR R q t +
          (∑ i : Fin n, ∑ j : Fin n, G i j * spatialPartial i Rt q * spatialPartial j St q +
            ∑ i : Fin n, spatialPartial i (fun x ↦ ∑ j, G i j * Rt x * spatialPartial j St x) q) *
            R q t := by
      have htd : timeDerivR (probDensity R) q t = 2 * R q t * timeDerivR R q t := by
        have h0 := (hR_t q t).hasDerivAt.fun_mul (hR_t q t).hasDerivAt
        have heq : (fun τ ↦ probDensity R q τ) = fun τ ↦ R q τ * R q τ := funext fun τ ↦ by
          simp [probDensity_apply, sq]
        rw [timeDerivR_apply, timeDerivR_apply, heq, h0.deriv]
        ring
      have hdiv : euclidDiv (fun x ↦ probCurrent G R S x t) q =
          (∑ i : Fin n, ∑ j : Fin n, G i j * spatialPartial i Rt q * spatialPartial j St q +
            ∑ i : Fin n, spatialPartial i (fun x ↦ ∑ j, G i j * Rt x * spatialPartial j St x) q) *
            R q t := by
        rw [euclidDiv_apply]
        have hterm : ∀ i : Fin n,
            spatialPartial i (fun x ↦ probCurrent G R S x t i) q =
              (∑ j : Fin n, G i j * spatialPartial j St q * spatialPartial i Rt q +
                spatialPartial i (fun x ↦ ∑ j, G i j * Rt x * spatialPartial j St x) q) *
                R q t := by
          intro i
          have hRj_diff : ∀ j x, DifferentiableAt ℝ (spatialPartial j St) x :=
            fun j x ↦ differentiableAt_spatialPartial (hS2.contDiffAt) j
          have hcur : (fun x ↦ probCurrent G R S x t i) =
              fun x ↦ Rt x * ∑ j : Fin n, G i j * Rt x * spatialPartial j St x := by
            funext x
            rw [probCurrent_apply, PiLp.smul_apply, smul_eq_mul,
              Matrix.toEuclideanCLM_apply_apply, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [← spatialPartial_eq_inner_gradient (hSdiff x) j]
            dsimp only [Rt, St]
            ring
          have hf_diff : DifferentiableAt ℝ
              (fun x ↦ ∑ j : Fin n, G i j * Rt x * spatialPartial j St x) q :=
            DifferentiableAt.fun_sum fun j _ ↦ ((hRdiff q).const_mul _).mul (hRj_diff j q)
          rw [hcur, spatialPartial_mul (hRdiff q) hf_diff i]
          change spatialPartial i Rt q * (∑ j, G i j * R q t * spatialPartial j St q) +
              R q t * spatialPartial i (fun x ↦ ∑ j, G i j * Rt x * spatialPartial j St x) q = _
          simp only [Finset.mul_sum]
          have hs : (∑ j, spatialPartial i Rt q * (G i j * R q t * spatialPartial j St q)) =
              (∑ j, G i j * spatialPartial j St q * spatialPartial i Rt q) * R q t := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun j _ ↦ by ring
          rw [hs]; ring
        simp_rw [hterm, ← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_mul]
        have hswap : (∑ i : Fin n, ∑ j : Fin n, G i j * spatialPartial j St q *
              spatialPartial i Rt q) =
            ∑ i : Fin n, ∑ j : Fin n, G i j * spatialPartial i Rt q * spatialPartial j St q :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hswap]
      rw [htd, hdiv]
    have hgrad_quad :
        ⟪gradient St q, Matrix.toEuclideanCLM (𝕜 := ℝ) G (gradient St q)⟫_ℝ =
          ∑ i : Fin n, ∑ j : Fin n, G i j * spatialPartial i St q * spatialPartial j St q := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.toEuclideanCLM_apply_apply, RCLike.inner_apply, conj_trivial,
        ← spatialPartial_eq_inner_gradient (hSdiff q) i, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← spatialPartial_eq_inner_gradient (hSdiff q) j]
      ring
    have hRne : R q t ≠ 0 := (hR_pos q t).ne'
    have hRneC : (R q t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hRne
    have hhC : (hbar : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hhbar
    have h2R : (2 * R q t) ≠ 0 := mul_ne_zero two_ne_zero hRne
    rw [htime, hkinC, polarWavefunction_apply]
    have hE_eq : Complex.exp (Complex.I * (S q t : ℂ) / (hbar : ℂ)) = E q := rfl
    let lhsR : ℝ := timeDerivR S q t +
        (1 / 2 : ℝ) * (∑ i, ∑ j, G i j * spatialPartial i St q * spatialPartial j St q) +
        V q + quantumPotential G hbar R q t
    let lhsI : ℝ := timeDerivR (probDensity R) q t + euclidDiv (fun x ↦ probCurrent G R S x t) q
    have hdiff_eq :
        (Complex.I * (hbar : ℂ) * (((timeDerivR R q t : ℂ) +
            Complex.I / (hbar : ℂ) * (R q t : ℂ) * (timeDerivR S q t : ℂ)) * E q) -
          (-((hbar : ℂ) ^ 2 / 2) *
            (((kineticDivGradR G Rt q : ℂ) +
              Complex.I / (hbar : ℂ) *
                ((∑ i, ∑ j, (G i j : ℂ) * (spatialPartial i Rt q : ℂ) *
                    (spatialPartial j St q : ℂ)) +
                 ((∑ i, spatialPartial i
                    (fun x ↦ ∑ j, G i j * Rt x * spatialPartial j St x) q : ℝ) : ℂ)) -
              1 / (hbar : ℂ) ^ 2 * (Rt q : ℂ) *
                ∑ i, ∑ j, (G i j : ℂ) * (spatialPartial i St q : ℂ) *
                  (spatialPartial j St q : ℂ)) * E q) +
            (V q : ℂ) * ((R q t : ℂ) * E q))) =
        ((-(R q t : ℂ) * (lhsR : ℂ)) +
          Complex.I * ((hbar : ℂ) / (2 * (R q t : ℂ)) * (lhsI : ℂ))) * E q := by
      have hRt_val : (Rt q : ℂ) = (R q t : ℂ) := rfl
      have hQ_val : (quantumPotential G hbar R q t : ℂ) =
          -((hbar : ℂ) ^ 2 / (2 * (R q t : ℂ))) * (kineticDivGradR G Rt q : ℂ) := by
        rw [quantumPotential_apply]; push_cast; rfl
      dsimp only [lhsR, lhsI]
      rw [hcont_lhs]
      push_cast
      rw [hQ_val]
      field_simp [hhC, hRneC]
      ring_nf
      rw [Complex.I_sq]
      ring
    rw [hE_eq, ← sub_eq_zero, hdiff_eq, mul_eq_zero, or_iff_left hE_ne]
    constructor
    · intro h0
      have h0' : ((-(R q t * lhsR) : ℝ) : ℂ) +
          Complex.I * (((hbar / (2 * R q t) * lhsI : ℝ) : ℂ)) = 0 := by
        convert h0 using 1
        push_cast
        ring
      have hre' : -R q t * lhsR = 0 := by
        have hre := congrArg Complex.re h0'
        rw [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re] at hre
        linarith
      have him' : hbar / (2 * R q t) * lhsI = 0 := by
        have him := congrArg Complex.im h0'
        rw [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.zero_im] at him
        linarith
      have hI0 : lhsI = 0 := (mul_eq_zero.mp him').resolve_left (div_ne_zero hhbar h2R)
      have hR0 : lhsR = 0 := (mul_eq_zero.mp hre').resolve_left (neg_ne_zero.mpr hRne)
      refine ⟨hI0, ?_⟩
      change timeDerivR S q t + (1 / 2 : ℝ) *
        ⟪gradient St q, Matrix.toEuclideanCLM (𝕜 := ℝ) G (gradient St q)⟫_ℝ +
        V q + quantumPotential G hbar R q t = 0
      rwa [hgrad_quad]
    · rintro ⟨hI0, hR0⟩
      have hR0' : lhsR = 0 := by
        dsimp only [lhsR]
        rw [← hgrad_quad]
        exact hR0
      have hI0' : lhsI = 0 := hI0
      rw [hR0', hI0']
      simp
  rw [isSchrodingerSol_iff, satisfiesContinuityEq_iff, satisfiesQHJ_iff]
  simp_rw [← forall_and]
  exact forall₂_congr hpt

/-- **Equivariance guidance velocity (`PUBohmian.tex:171-197`, `\eqref{transport}`,
`\eqref{guidance}`).**
If `R(q, t) ≠ 0` and an ensemble velocity field `v` satisfies the equivariance flux identification
$\rho v = j$ with $\rho = R^2$ and $j = R^2 G \nabla S$, then $v = G \nabla S$ uniquely. -/
theorem bohmianVelocity_unique_of_equivariance
    (G : Matrix (Fin n) (Fin n) ℝ)
    {R S : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {q : EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hR : R q t ≠ 0)
    (hflux : probDensity R q t • v q = probCurrent G R S q t) :
    v q = bohmianVelocity G S q t := by
  have hρ : probDensity R q t ≠ 0 := pow_ne_zero 2 hR
  rw [probDensity_apply, probCurrent_apply] at hflux
  exact smul_right_injective (EuclideanSpace ℝ (Fin n)) hρ (by
    simpa [bohmianVelocity_apply] using hflux)

/-- Conversely, when $(R, S)$ satisfies the continuity equation `\eqref{continuity}`, the
density $\rho = R^2$ satisfies the transport equation `\eqref{transport}` for the Bohmian velocity
field $v = G \nabla S$. -/
theorem bohmianVelocity_satisfies_transport
    {G : Matrix (Fin n) (Fin n) ℝ}
    {R S : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hcont : SatisfiesContinuityEq G R S) :
    SatisfiesTransportEq (probDensity R) (bohmianVelocity G S) := by
  rw [satisfiesContinuityEq_iff] at hcont
  rw [satisfiesTransportEq_iff]
  intro q t
  simpa [probDensity_apply, probCurrent_apply, bohmianVelocity_apply] using hcont q t

/-- First-order reduction coordinate $Q(t) = (q(t), \dot q(t))$ for a second-order higher
time-derivative theory (`PUBohmian.tex:211-224`). -/
noncomputable def firstOrderReduction (q : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
  (q t, deriv q t)

theorem firstOrderReduction_def (q : ℝ → EuclideanSpace ℝ (Fin n)) :
    firstOrderReduction q = fun t ↦ (q t, deriv q t) := by rfl

@[simp]
theorem firstOrderReduction_apply (q : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    firstOrderReduction q t = (q t, deriv q t) := by rfl

/-- In the first-order reduction $Q = (q, v)$ with $v = \dot q$, an enlarged-space Bohmian
guidance trajectory guided by a reduced kinetic tensor $G_{\mathrm{red}}$ has velocity matching
$\dot q$ in its first block and $\ddot q$ in its second block. -/
theorem isBohmianTrajectory_firstOrderReduction_iff
    {Gred : Matrix (Fin (n + n)) (Fin (n + n)) ℝ}
    {S : EuclideanSpace ℝ (Fin (n + n)) → ℝ → ℝ}
    {q : ℝ → EuclideanSpace ℝ (Fin n)} (hq1 : Differentiable ℝ q)
    (hq2 : Differentiable ℝ (deriv q)) :
    let Q : ℝ → EuclideanSpace ℝ (Fin (n + n)) := fun t ↦
      (EuclideanSpace.equiv (Fin (n + n)) ℝ).symm
        (Fin.append (q t).ofLp (deriv q t).ofLp)
    IsBohmianTrajectory Gred S Q ↔
      ∀ (t : ℝ) (i : Fin (n + n)),
        ((i : ℕ) < n →
          ∃ hi : (i : ℕ) < n,
            deriv q t ⟨i, hi⟩ = bohmianVelocity Gred S (Q t) t i) ∧
        (n ≤ (i : ℕ) →
          ∃ hsub : (i : ℕ) - n < n,
            deriv (deriv q) t ⟨(i : ℕ) - n, hsub⟩ = bohmianVelocity Gred S (Q t) t i) := by
  intro Q
  let L : (Fin (n + n) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (n + n)) :=
    { toFun := fun y ↦ (EuclideanSpace.equiv (Fin (n + n)) ℝ).symm y
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := (EuclideanSpace.equiv (Fin (n + n)) ℝ).symm.continuous }
  have hQdiff : ∀ t, HasDerivAt Q
      ((EuclideanSpace.equiv (Fin (n + n)) ℝ).symm
        (Fin.append (deriv q t).ofLp (deriv (deriv q) t).ofLp)) t := by
    intro t
    have hcomp : ∀ i : Fin (n + n),
        HasDerivAt (fun τ ↦ Fin.append (q τ).ofLp (deriv q τ).ofLp i)
          (Fin.append (deriv q t).ofLp (deriv (deriv q) t).ofLp i) t := by
      intro i
      refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
      · simp only [Fin.append_left]
        exact (EuclideanSpace.proj j).hasFDerivAt.comp_hasDerivAt t (hq1 t).hasDerivAt
      · simp only [Fin.append_right]
        exact (EuclideanSpace.proj j).hasFDerivAt.comp_hasDerivAt t (hq2 t).hasDerivAt
    have hcompF : ∀ i : Fin (n + n),
        HasFDerivAt (fun τ ↦ Fin.append (q τ).ofLp (deriv q τ).ofLp i)
          (ContinuousLinearMap.toSpanSingleton ℝ
            (Fin.append (deriv q t).ofLp (deriv (deriv q) t).ofLp i)) t :=
      fun i ↦ (hcomp i).hasFDerivAt
    have hvec : HasDerivAt (fun τ ↦ Fin.append (q τ).ofLp (deriv q τ).ofLp)
        (Fin.append (deriv q t).ofLp (deriv (deriv q) t).ofLp) t := by
      convert (hasFDerivAt_pi.mpr hcompF).hasDerivAt using 1
      ext i
      simp
    exact L.hasFDerivAt.comp_hasDerivAt t hvec
  rw [isBohmianTrajectory_iff]
  constructor
  · intro h t i
    have hEq := (h t).unique (hQdiff t)
    have hAt := congrArg (fun x : EuclideanSpace ℝ (Fin (n + n)) ↦ x i) hEq
    change bohmianVelocity Gred S (Q t) t i =
      Fin.append (deriv q t).ofLp (deriv (deriv q) t).ofLp i at hAt
    constructor
    · intro hi
      refine ⟨hi, ?_⟩
      have hi_eq : i = Fin.castAdd n ⟨i.1, hi⟩ := Fin.ext rfl
      conv at hAt => rhs; rw [hi_eq, Fin.append_left]
      exact hAt.symm
    · intro hle
      have hsub : (i : ℕ) - n < n := Nat.sub_lt_left_of_lt_add hle i.2
      refine ⟨hsub, ?_⟩
      have hi_eq : i = Fin.natAdd n ⟨(i : ℕ) - n, hsub⟩ :=
        Fin.ext (Nat.add_sub_cancel' hle).symm
      conv at hAt => rhs; rw [hi_eq, Fin.append_right]
      exact hAt.symm
  · intro h t
    have hvec : (EuclideanSpace.equiv (Fin (n + n)) ℝ).symm
          (Fin.append (deriv q t).ofLp (deriv (deriv q) t).ofLp) =
        bohmianVelocity Gred S (Q t) t := by
      ext i
      change Fin.append (deriv q t).ofLp (deriv (deriv q) t).ofLp i =
        bohmianVelocity Gred S (Q t) t i
      by_cases hi : (i : ℕ) < n
      · obtain ⟨hi', hEq⟩ := (h t i).1 hi
        have hi_eq : i = Fin.castAdd n ⟨i.1, hi'⟩ := Fin.ext rfl
        conv_lhs => rw [hi_eq, Fin.append_left]
        exact hEq
      · have hle : n ≤ (i : ℕ) := Nat.le_of_not_lt hi
        obtain ⟨hsub, hEq⟩ := (h t i).2 hle
        have hi_eq : i = Fin.natAdd n ⟨(i : ℕ) - n, hsub⟩ :=
          Fin.ext (Nat.add_sub_cancel' hle).symm
        conv_lhs => rw [hi_eq, Fin.append_right]
        exact hEq
    rw [← hvec]
    exact hQdiff t

end MadelungAndGuidance

end Papers.arxiv_2603_15395
