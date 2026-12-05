module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. S. Samanta, S. Sahoo, Vijil Kumar, Rajib
   Mia, "Qualitative analysis, chaotic structure and exact solution of the nonlinear
   seventh-order Caudrey-Dodd-Gibbon-KP equation", arXiv:2608.04846,
   https://arxiv.org/abs/2608.04846. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_04846.Equation
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.LinearAlgebra.Basis.Fin

/-!
# Chaotic Structure, Sensitivity Analysis, and Diagnostics for the sCDG-KP Wave System

This module formalizes the periodically perturbed two-dimensional traveling-wave system, its
sensitivity and Picard–Lindelöf uniqueness theory, the autonomous three-dimensional extended
dynamical system with linear frequency drift, the recurrence plot matrix, and the discrete Fourier
power spectrum for the `(2 + 1)`-dimensional seventh-order Caudrey-Dodd-Gibbon-KP (sCDG-KP)
equation.

## Main declarations

* `perturbedWaveField`, `perturbedWaveHamiltonian`, `IsPerturbedWaveSolOn`: the periodically
  perturbed two-dimensional vector field, its unperturbed Hamiltonian energy, and its solution
  predicate on `I : Set ℝ`.
* `isPerturbedWaveSolOn_iff_ode`, `hasDerivAt_perturbedEnergy`,
  `hasDerivAt_perturbedWaveHamiltonian`, `hasDerivAt_unperturbedEnergy`, `unperturbedEnergy_eqOn`,
  `perturbedWaveField_spatialDivergence_eq_zero`: equivalence with the second-order forced ODE,
  energy dissipation/conservation along solutions, and zero trace of the spatial Jacobian.
* `exists_local_perturbedWaveSol`, `perturbedWaveSol_eqOn_of_eq`, `perturbedWaveSol_eqOn_of_convex`,
  `perturbedWaveSol_ne_of_ne_initial`, `isPerturbedWaveSolOn_diff_variational`: local
  Cauchy–Lipschitz existence, global interval uniqueness, trajectory separation for distinct
  initial conditions, and the forcing-free variational sensitivity equation.
* `IsExtended3DWaveSolOn`, `extended3DWaveSol_nu_eq`, `extended3DWaveSol_zero_C_iff`: the
  autonomous three-dimensional extended system, affine frequency evolution, and reduction to the
  two-dimensional system when the drift rate `C = 0`.
* `recurrenceMatrix`, `recurrenceMatrix_symm`, `recurrenceMatrix_diag`, `recurrenceMatrix_mono`,
  `recurrenceMatrix_periodic_diag`: the recurrence plot matrix and its symmetry, diagonal,
  monotonicity, and periodic recurrence properties.
* `discreteFourierCoeff`, `powerSpectrum`, `powerSpectrum_nonneg`, `powerSpectrum_zero_eq`,
  `powerSpectrum_const_signal`, `powerSpectrum_parseval`: the discrete Fourier transform, power
  spectrum, zero-frequency DC identity, constant-signal spectral peak at `k = 0`, and Parseval's
  energy identity.

## Source correspondence

* Formalized from `arXiv:2608.04846v1` (`paper3.3.tex`), covering the periodically perturbed
  two-dimensional dynamical system (Eq. (3.10)), sensitivity analysis, the extended
  three-dimensional system (Eq. (3.11)), recurrence plots, and power spectral analysis.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2608_04846

open scoped NNReal

/-! ### Periodically Perturbed Two-Dimensional System -/

/-- Vector field of the periodically perturbed two-dimensional traveling-wave dynamical system
with parameters `p0`, `p1`, `p2`, forcing amplitude `Z0`, and frequency `ν` at phase `ξ` and
state `z = (u, A)`. -/
def perturbedWaveField (p0 p1 p2 Z0 ν : ℝ) (ξ : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.2, p2 * z.1 ^ 2 + p1 * z.1 + p0 + Z0 * Real.cos (ν * ξ))

/-- Definitional unfolding of `perturbedWaveField` for `p0`, `p1`, `p2`, `Z0`, `ν`, `ξ`, `z`. -/
theorem perturbedWaveField_def (p0 p1 p2 Z0 ν ξ : ℝ) (z : ℝ × ℝ) :
    perturbedWaveField p0 p1 p2 Z0 ν ξ z =
      (z.2, p2 * z.1 ^ 2 + p1 * z.1 + p0 + Z0 * Real.cos (ν * ξ)) := rfl

/-- Evaluation of `perturbedWaveField` for `p0`, `p1`, `p2`, `Z0`, `ν`, `ξ`, `z`. -/
@[simp, grind =]
theorem perturbedWaveField_apply (p0 p1 p2 Z0 ν ξ : ℝ) (z : ℝ × ℝ) :
    perturbedWaveField p0 p1 p2 Z0 ν ξ z =
      (z.2, p2 * z.1 ^ 2 + p1 * z.1 + p0 + Z0 * Real.cos (ν * ξ)) := rfl

/-- Unperturbed Hamiltonian energy `A ^ 2 / 2 - (p2 * u ^ 3 / 3 + p1 * u ^ 2 / 2 + p0 * u)`
on state `z = (u, A)` for parameters `p0`, `p1`, `p2`. -/
def perturbedWaveHamiltonian (p0 p1 p2 : ℝ) (z : ℝ × ℝ) : ℝ :=
  z.2 ^ 2 / 2 - (p2 * z.1 ^ 3 / 3 + p1 * z.1 ^ 2 / 2 + p0 * z.1)

/-- Definitional unfolding of `perturbedWaveHamiltonian` for `p0`, `p1`, `p2`, and `z`. -/
theorem perturbedWaveHamiltonian_def (p0 p1 p2 : ℝ) (z : ℝ × ℝ) :
    perturbedWaveHamiltonian p0 p1 p2 z =
      z.2 ^ 2 / 2 - (p2 * z.1 ^ 3 / 3 + p1 * z.1 ^ 2 / 2 + p0 * z.1) := rfl

/-- Evaluation of `perturbedWaveHamiltonian` for `p0`, `p1`, `p2` at state `z`. -/
@[simp, grind =]
theorem perturbedWaveHamiltonian_apply (p0 p1 p2 : ℝ) (z : ℝ × ℝ) :
    perturbedWaveHamiltonian p0 p1 p2 z =
      z.2 ^ 2 / 2 - (p2 * z.1 ^ 3 / 3 + p1 * z.1 ^ 2 / 2 + p0 * z.1) := rfl

/-- Solution predicate for the periodically perturbed two-dimensional dynamical system with
parameters `p0`, `p1`, `p2`, `Z0`, `ν` on `I : Set ℝ` for functions `u, A : ℝ → ℝ`. -/
def IsPerturbedWaveSolOn (p0 p1 p2 Z0 ν : ℝ) (I : Set ℝ) (u A : ℝ → ℝ) : Prop :=
  ∀ ξ ∈ I, HasDerivAt u (A ξ) ξ ∧
    HasDerivAt A (p2 * u ξ ^ 2 + p1 * u ξ + p0 + Z0 * Real.cos (ν * ξ)) ξ

/-- Definitional unfolding of `IsPerturbedWaveSolOn` for `p0`, `p1`, `p2`, `Z0`, `ν`, `I`,
`u`, `A`. -/
theorem isPerturbedWaveSolOn_def (p0 p1 p2 Z0 ν : ℝ) (I : Set ℝ) (u A : ℝ → ℝ) :
    IsPerturbedWaveSolOn p0 p1 p2 Z0 ν I u A =
      (∀ ξ ∈ I, HasDerivAt u (A ξ) ξ ∧
        HasDerivAt A (p2 * u ξ ^ 2 + p1 * u ξ + p0 + Z0 * Real.cos (ν * ξ)) ξ) := rfl

/-- Characterization of `IsPerturbedWaveSolOn` for `p0`, `p1`, `p2`, `Z0`, `ν`, `I`, `u`, `A`. -/
@[simp, grind =]
theorem isPerturbedWaveSolOn_iff (p0 p1 p2 Z0 ν : ℝ) (I : Set ℝ) (u A : ℝ → ℝ) :
    IsPerturbedWaveSolOn p0 p1 p2 Z0 ν I u A ↔
      ∀ ξ ∈ I, HasDerivAt u (A ξ) ξ ∧
        HasDerivAt A (p2 * u ξ ^ 2 + p1 * u ξ + p0 + Z0 * Real.cos (ν * ξ)) ξ := Iff.rfl

/-- Monotonicity of `IsPerturbedWaveSolOn` under subset inclusion `I ⊆ J`. -/
theorem isPerturbedWaveSolOn_mono {p0 p1 p2 Z0 ν : ℝ} {I J : Set ℝ} {u A : ℝ → ℝ}
    (hIJ : I ⊆ J) (h : IsPerturbedWaveSolOn p0 p1 p2 Z0 ν J u A) :
    IsPerturbedWaveSolOn p0 p1 p2 Z0 ν I u A :=
  fun ξ hξ ↦ h ξ (hIJ hξ)

private lemma eq_of_hasDerivAt_zero_on_ordConnected {I : Set ℝ} [I.OrdConnected] {f : ℝ → ℝ}
    (hf : ∀ x ∈ I, HasDerivAt f 0 x) {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) : f x = f y := by
  wlog hxy : x ≤ y
  · exact (this hf hy hx (le_of_not_ge hxy)).symm
  have hsub : Set.Icc x y ⊆ I := Set.OrdConnected.out ‹_› hx hy
  have hcont : ContinuousOn f (Set.Icc x y) :=
    fun z hz ↦ (hf z (hsub hz)).continuousAt.continuousWithinAt
  exact (constant_of_has_deriv_right_zero hcont
    (fun z hz ↦ (hf z (hsub (Set.Ico_subset_Icc_self hz))).hasDerivWithinAt)
    y (Set.right_mem_Icc.mpr hxy)).symm

/-- Equivalence on an open set `I : Set ℝ` between `IsPerturbedWaveSolOn` and the forced
second-order ordinary differential equation `u'' = p2 * u^2 + p1 * u + p0 + Z0 * cos (ν * ξ)`
with `deriv u = A` on `I`. -/
theorem isPerturbedWaveSolOn_iff_ode (p0 p1 p2 Z0 ν : ℝ) {I : Set ℝ} (hI : IsOpen I)
    (u A : ℝ → ℝ) :
    IsPerturbedWaveSolOn p0 p1 p2 Z0 ν I u A ↔
      ∀ ξ ∈ I, deriv u ξ = A ξ ∧ HasDerivAt u (A ξ) ξ ∧
        HasDerivAt (deriv u) (p2 * u ξ ^ 2 + p1 * u ξ + p0 + Z0 * Real.cos (ν * ξ)) ξ := by
  constructor
  · intro h ξ hξ
    refine ⟨(h ξ hξ).1.deriv, (h ξ hξ).1, ?_⟩
    have hev : deriv u =ᶠ[nhds ξ] A :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨I, hI.mem_nhds hξ, fun η hη ↦ (h η hη).1.deriv⟩
    exact (h ξ hξ).2.congr_of_eventuallyEq hev
  · intro h ξ hξ
    refine ⟨(h ξ hξ).2.1, ?_⟩
    have hev : A =ᶠ[nhds ξ] deriv u :=
      Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨I, hI.mem_nhds hξ, fun η hη ↦ (h η hη).1.symm⟩
    exact (h ξ hξ).2.2.congr_of_eventuallyEq hev

/-- Rate of change of the unperturbed Hamiltonian energy along any solution `(u, A)` of
`IsPerturbedWaveSolOn p0 p1 p2 Z0 ν I u A` at `ξ ∈ I`. -/
theorem hasDerivAt_perturbedEnergy {p0 p1 p2 Z0 ν : ℝ} {I : Set ℝ} {u A : ℝ → ℝ}
    (hsol : IsPerturbedWaveSolOn p0 p1 p2 Z0 ν I u A) {ξ : ℝ} (hξ : ξ ∈ I) :
    HasDerivAt (fun s ↦ A s ^ 2 / 2 - (p2 * u s ^ 3 / 3 + p1 * u s ^ 2 / 2 + p0 * u s))
      (Z0 * A ξ * Real.cos (ν * ξ)) ξ := by
  obtain ⟨hu, hA⟩ := hsol ξ hξ
  have h1 : HasDerivAt (fun s ↦ A s ^ 2 / 2)
      (2 * A ξ ^ (2 - 1) * (p2 * u ξ ^ 2 + p1 * u ξ + p0 + Z0 * Real.cos (ν * ξ)) / 2) ξ :=
    (hA.pow 2).div_const 2
  have h2 : HasDerivAt (fun s ↦ p2 * u s ^ 3 / 3) (p2 * (3 * u ξ ^ (3 - 1) * A ξ) / 3) ξ :=
    ((hu.pow 3).const_mul p2).div_const 3
  have h3 : HasDerivAt (fun s ↦ p1 * u s ^ 2 / 2) (p1 * (2 * u ξ ^ (2 - 1) * A ξ) / 2) ξ :=
    ((hu.pow 2).const_mul p1).div_const 2
  have h4 : HasDerivAt (fun s ↦ p0 * u s) (p0 * A ξ) ξ := hu.const_mul p0
  refine (h1.sub ((h2.add h3).add h4)).congr_deriv ?_
  norm_num
  ring

/-- Rate of change of `perturbedWaveHamiltonian p0 p1 p2 (u s, A s)` along any solution `(u, A)`
of `IsPerturbedWaveSolOn p0 p1 p2 Z0 ν I u A` at `ξ ∈ I`. -/
theorem hasDerivAt_perturbedWaveHamiltonian {p0 p1 p2 Z0 ν : ℝ} {I : Set ℝ} {u A : ℝ → ℝ}
    (hsol : IsPerturbedWaveSolOn p0 p1 p2 Z0 ν I u A) {ξ : ℝ} (hξ : ξ ∈ I) :
    HasDerivAt (fun s ↦ perturbedWaveHamiltonian p0 p1 p2 (u s, A s))
      (Z0 * A ξ * Real.cos (ν * ξ)) ξ :=
  hasDerivAt_perturbedEnergy hsol hξ

/-- Exact energy derivative vanishing when the forcing amplitude `Z0 = 0`. -/
theorem hasDerivAt_unperturbedEnergy {p0 p1 p2 ν : ℝ} {I : Set ℝ} {u A : ℝ → ℝ}
    (hsol : IsPerturbedWaveSolOn p0 p1 p2 0 ν I u A) {ξ : ℝ} (hξ : ξ ∈ I) :
    HasDerivAt (fun s ↦ perturbedWaveHamiltonian p0 p1 p2 (u s, A s)) 0 ξ := by
  simpa using hasDerivAt_perturbedEnergy hsol hξ

/-- Exact conservation of `perturbedWaveHamiltonian` on any interval `I` when `Z0 = 0`. -/
theorem unperturbedEnergy_eqOn {p0 p1 p2 ν : ℝ} {I : Set ℝ} [I.OrdConnected] {u A : ℝ → ℝ}
    (hsol : IsPerturbedWaveSolOn p0 p1 p2 0 ν I u A) {ξ₀ : ℝ} (hξ₀ : ξ₀ ∈ I)
    {ξ : ℝ} (hξ : ξ ∈ I) :
    perturbedWaveHamiltonian p0 p1 p2 (u ξ, A ξ) =
      perturbedWaveHamiltonian p0 p1 p2 (u ξ₀, A ξ₀) :=
  eq_of_hasDerivAt_zero_on_ordConnected (fun _ hs ↦ hasDerivAt_unperturbedEnergy hsol hs) hξ hξ₀

/-- The spatial Fréchet derivative `fderiv ℝ (perturbedWaveField p0 p1 p2 Z0 ν ξ) z` has trace
`0` everywhere on `ℝ × ℝ` (area-preserving phase flow). -/
theorem perturbedWaveField_spatialDivergence_eq_zero (p0 p1 p2 Z0 ν ξ : ℝ) (z : ℝ × ℝ) :
    LinearMap.trace ℝ (ℝ × ℝ)
      (fderiv ℝ (perturbedWaveField p0 p1 p2 Z0 ν ξ) z).toLinearMap = 0 := by
  let L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      ((2 * p2 * z.1 + p1) • ContinuousLinearMap.fst ℝ ℝ ℝ)
  have hg : HasDerivAt (fun u : ℝ ↦ p2 * u ^ 2 + p1 * u + p0 + Z0 * Real.cos (ν * ξ))
      (2 * p2 * z.1 + p1) z.1 := by
    have h1 := ((hasDerivAt_pow 2 z.1).const_mul p2).add ((hasDerivAt_id z.1).const_mul p1)
    have h2 := (h1.add (hasDerivAt_const z.1 p0)).add
      (hasDerivAt_const z.1 (Z0 * Real.cos (ν * ξ)))
    refine h2.congr_deriv ?_
    norm_num
    ring
  have hfd : HasFDerivAt (perturbedWaveField p0 p1 p2 Z0 ν ξ) L z :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.prodMk
      (hg.comp_hasFDerivAt z (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt)
  rw [hfd.fderiv, LinearMap.trace_eq_matrix_trace ℝ (Module.Basis.finTwoProd ℝ),
    Matrix.trace, Fin.sum_univ_two]
  simp [L, LinearMap.toMatrix_apply]

/-! ### Sensitivity Analysis, Cauchy–Lipschitz Existence, and Trajectory Separation -/

/-- Local Cauchy–Lipschitz existence for the periodically perturbed two-dimensional system:
for any parameters and initial state `(u₀, A₀)` at `ξ₀`, there exist `δ > 0` and a local
solution `(u, A)` on `Metric.ball ξ₀ δ` satisfying `u ξ₀ = u₀` and `A ξ₀ = A₀`. -/
theorem exists_local_perturbedWaveSol (p0 p1 p2 Z0 ν ξ₀ u₀ A₀ : ℝ) :
    ∃ δ > (0 : ℝ), ∃ u A : ℝ → ℝ,
      IsPerturbedWaveSolOn p0 p1 p2 Z0 ν (Metric.ball ξ₀ δ) u A ∧ u ξ₀ = u₀ ∧ A ξ₀ = A₀ := by
  let F : ℝ × (ℝ × ℝ) → ℝ × (ℝ × ℝ) :=
    fun w ↦ (1, perturbedWaveField p0 p1 p2 Z0 ν w.1 w.2)
  have hF : ContDiff ℝ 1 F := by
    refine ContDiff.prodMk contDiff_const (ContDiff.prodMk contDiff_snd.snd ?_)
    have hu : ContDiff ℝ 1 (fun w : ℝ × (ℝ × ℝ) ↦ w.2.1) := contDiff_snd.fst
    have hξ : ContDiff ℝ 1 (fun w : ℝ × (ℝ × ℝ) ↦ w.1) := contDiff_fst
    exact ContDiff.add
      (ContDiff.add (ContDiff.add (contDiff_const.mul (hu.pow 2)) (contDiff_const.mul hu))
        contDiff_const)
      (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul hξ)))
  have hFat : ContDiffAt ℝ 1 F (ξ₀, (u₀, A₀)) := hF.contDiffAt
  obtain ⟨γ, hγ₀, δ, hδ, hγ⟩ :=
    hFat.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ ξ₀
  have hfst : ∀ ξ ∈ Set.Ioo (ξ₀ - δ) (ξ₀ + δ), (γ ξ).1 = ξ := by
    have hzero : ∀ ξ ∈ Set.Ioo (ξ₀ - δ) (ξ₀ + δ), HasDerivAt (fun s ↦ (γ s).1 - s) 0 ξ :=
      fun ξ hξ ↦ (((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt ξ
        (hγ ξ hξ)).sub (hasDerivAt_id ξ)).congr_deriv (sub_self 1)
    intro ξ hξ
    have heq := eq_of_hasDerivAt_zero_on_ordConnected hzero hξ
      (⟨by linarith, by linarith⟩ : ξ₀ ∈ Set.Ioo (ξ₀ - δ) (ξ₀ + δ))
    have hγ₀_fst : (γ ξ₀).1 = ξ₀ := by simp [hγ₀]
    linarith
  refine ⟨δ, hδ, fun ξ ↦ (γ ξ).2.1, fun ξ ↦ (γ ξ).2.2, ?_, ?_, ?_⟩
  · intro ξ hξ
    rw [Real.ball_eq_Ioo] at hξ
    have hsnd : HasDerivAt (fun s ↦ (γ s).2) (F (γ ξ)).2 ξ :=
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt ξ (hγ ξ hξ)
    have hu : HasDerivAt (fun s ↦ (γ s).2.1) (γ ξ).2.2 ξ :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt ξ hsnd
    have hA : HasDerivAt (fun s ↦ (γ s).2.2)
        (p2 * (γ ξ).2.1 ^ 2 + p1 * (γ ξ).2.1 + p0 + Z0 * Real.cos (ν * (γ ξ).1)) ξ :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt ξ hsnd
    rw [hfst ξ hξ] at hA
    exact ⟨hu, hA⟩
  · simp [hγ₀]
  · simp [hγ₀]

private lemma lipschitzOnWith_perturbedWaveField (p0 p1 p2 Z0 ν ξ R : ℝ) :
    ∃ K : ℝ≥0, LipschitzOnWith K (perturbedWaveField p0 p1 p2 Z0 ν ξ)
      (Metric.closedBall (0 : ℝ × ℝ) R) := by
  let R₀ : ℝ := max R 0
  have hR₀ : 0 ≤ R₀ := le_max_right R 0
  let K : ℝ≥0 := ⟨max 1 (|p2| * (2 * R₀) + |p1|), le_trans zero_le_one (le_max_left _ _)⟩
  refine ⟨K, LipschitzOnWith.of_dist_le_mul fun z hz w hw ↦ ?_⟩
  rw [mem_closedBall_zero_iff] at hz hw
  have hz1 : |z.1| ≤ R₀ := (norm_fst_le z).trans (hz.trans (le_max_left R 0))
  have hw1 : |w.1| ≤ R₀ := (norm_fst_le w).trans (hw.trans (le_max_left R 0))
  have hdist_nonneg : 0 ≤ dist z w := dist_nonneg
  have h1 : dist z.2 w.2 ≤ (K : ℝ) * dist z w := by
    have hle : dist z.2 w.2 ≤ dist z w := by
      rw [Prod.dist_eq]
      exact le_max_right _ _
    have hK1 : (1 : ℝ) ≤ K := le_max_left _ _
    nlinarith
  have h2 : dist (p2 * z.1 ^ 2 + p1 * z.1 + p0 + Z0 * Real.cos (ν * ξ))
      (p2 * w.1 ^ 2 + p1 * w.1 + p0 + Z0 * Real.cos (ν * ξ)) ≤ (K : ℝ) * dist z w := by
    have hsub : (p2 * z.1 ^ 2 + p1 * z.1 + p0 + Z0 * Real.cos (ν * ξ)) -
        (p2 * w.1 ^ 2 + p1 * w.1 + p0 + Z0 * Real.cos (ν * ξ)) =
        (p2 * (z.1 + w.1) + p1) * (z.1 - w.1) := by ring
    rw [Real.dist_eq, hsub, abs_mul]
    have hcoef : |p2 * (z.1 + w.1) + p1| ≤ (K : ℝ) := by
      calc |p2 * (z.1 + w.1) + p1|
          ≤ |p2 * (z.1 + w.1)| + |p1| := abs_add_le _ _
        _ = |p2| * |z.1 + w.1| + |p1| := by rw [abs_mul]
        _ ≤ |p2| * (|z.1| + |w.1|) + |p1| := by gcongr; exact abs_add_le _ _
        _ ≤ |p2| * (R₀ + R₀) + |p1| := by gcongr
        _ = |p2| * (2 * R₀) + |p1| := by ring
        _ ≤ K := le_max_right _ _
    have hdz : |z.1 - w.1| ≤ dist z w := by
      rw [← Real.dist_eq, Prod.dist_eq]
      exact le_max_left _ _
    exact mul_le_mul hcoef hdz (abs_nonneg _) (by positivity)
  rw [Prod.dist_eq]
  exact max_le h1 h2

/-- Global interval uniqueness for solutions of the periodically perturbed two-dimensional
system: if two solutions `(u₁, A₁)` and `(u₂, A₂)` on an interval `I` agree at some point
`ξ₀ ∈ I`, then they agree everywhere on `I`. -/
theorem perturbedWaveSol_eqOn_of_eq {p0 p1 p2 Z0 ν : ℝ} {I : Set ℝ} [I.OrdConnected]
    {u₁ A₁ u₂ A₂ : ℝ → ℝ}
    (h₁ : IsPerturbedWaveSolOn p0 p1 p2 Z0 ν I u₁ A₁)
    (h₂ : IsPerturbedWaveSolOn p0 p1 p2 Z0 ν I u₂ A₂)
    {ξ₀ : ℝ} (hξ₀ : ξ₀ ∈ I) (hu₀ : u₁ ξ₀ = u₂ ξ₀) (hA₀ : A₁ ξ₀ = A₂ ξ₀) :
    Set.EqOn u₁ u₂ I ∧ Set.EqOn A₁ A₂ I := by
  let z₁ : ℝ → ℝ × ℝ := fun s ↦ (u₁ s, A₁ s)
  let z₂ : ℝ → ℝ × ℝ := fun s ↦ (u₂ s, A₂ s)
  have hz₁ : ∀ s ∈ I, HasDerivAt z₁ (perturbedWaveField p0 p1 p2 Z0 ν s (z₁ s)) s :=
    fun s hs ↦ (h₁ s hs).1.prodMk (h₁ s hs).2
  have hz₂ : ∀ s ∈ I, HasDerivAt z₂ (perturbedWaveField p0 p1 p2 Z0 ν s (z₂ s)) s :=
    fun s hs ↦ (h₂ s hs).1.prodMk (h₂ s hs).2
  have hz_eq : ∀ ξ ∈ I, z₁ ξ = z₂ ξ := by
    intro ξ hξ
    rcases le_total ξ₀ ξ with hle | hle
    · have hsub : Set.Icc ξ₀ ξ ⊆ I := Set.OrdConnected.out ‹_› hξ₀ hξ
      have hc₁ : ContinuousOn z₁ (Set.Icc ξ₀ ξ) :=
        fun s hs ↦ (hz₁ s (hsub hs)).continuousAt.continuousWithinAt
      have hc₂ : ContinuousOn z₂ (Set.Icc ξ₀ ξ) :=
        fun s hs ↦ (hz₂ s (hsub hs)).continuousAt.continuousWithinAt
      obtain ⟨R₁, hR₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hc₁
      obtain ⟨R₂, hR₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hc₂
      let R : ℝ := max R₁ R₂
      obtain ⟨K, hK⟩ := lipschitzOnWith_perturbedWaveField p0 p1 p2 Z0 ν 0 R
      have hLip : ∀ t, LipschitzOnWith K (perturbedWaveField p0 p1 p2 Z0 ν t)
          (Metric.closedBall (0 : ℝ × ℝ) R) := by
        intro t x hx y hy
        simpa [perturbedWaveField_apply, Prod.edist_eq] using hK hx hy
      have heq_on := ODE_solution_unique_of_mem_Icc_right
        (s := fun _ ↦ Metric.closedBall (0 : ℝ × ℝ) R)
        (fun t _ ↦ hLip t) hc₁
        (fun t ht ↦ (hz₁ t (hsub (Set.Ico_subset_Icc_self ht))).hasDerivWithinAt)
        (fun t ht ↦ mem_closedBall_zero_iff.mpr
          ((hR₁ t (Set.Ico_subset_Icc_self ht)).trans (le_max_left R₁ R₂)))
        hc₂
        (fun t ht ↦ (hz₂ t (hsub (Set.Ico_subset_Icc_self ht))).hasDerivWithinAt)
        (fun t ht ↦ mem_closedBall_zero_iff.mpr
          ((hR₂ t (Set.Ico_subset_Icc_self ht)).trans (le_max_right R₁ R₂)))
        (Prod.ext hu₀ hA₀)
      exact heq_on (Set.right_mem_Icc.mpr hle)
    · have hsub : Set.Icc ξ ξ₀ ⊆ I := Set.OrdConnected.out ‹_› hξ hξ₀
      have hc₁ : ContinuousOn z₁ (Set.Icc ξ ξ₀) :=
        fun s hs ↦ (hz₁ s (hsub hs)).continuousAt.continuousWithinAt
      have hc₂ : ContinuousOn z₂ (Set.Icc ξ ξ₀) :=
        fun s hs ↦ (hz₂ s (hsub hs)).continuousAt.continuousWithinAt
      obtain ⟨R₁, hR₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hc₁
      obtain ⟨R₂, hR₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hc₂
      let R : ℝ := max R₁ R₂
      obtain ⟨K, hK⟩ := lipschitzOnWith_perturbedWaveField p0 p1 p2 Z0 ν 0 R
      have hLip : ∀ t, LipschitzOnWith K (perturbedWaveField p0 p1 p2 Z0 ν t)
          (Metric.closedBall (0 : ℝ × ℝ) R) := by
        intro t x hx y hy
        simpa [perturbedWaveField_apply, Prod.edist_eq] using hK hx hy
      have heq_on := ODE_solution_unique_of_mem_Icc_left
        (s := fun _ ↦ Metric.closedBall (0 : ℝ × ℝ) R)
        (fun t _ ↦ hLip t) hc₁
        (fun t ht ↦ (hz₁ t (hsub (Set.Ioc_subset_Icc_self ht))).hasDerivWithinAt)
        (fun t ht ↦ mem_closedBall_zero_iff.mpr
          ((hR₁ t (Set.Ioc_subset_Icc_self ht)).trans (le_max_left R₁ R₂)))
        hc₂
        (fun t ht ↦ (hz₂ t (hsub (Set.Ioc_subset_Icc_self ht))).hasDerivWithinAt)
        (fun t ht ↦ mem_closedBall_zero_iff.mpr
          ((hR₂ t (Set.Ioc_subset_Icc_self ht)).trans (le_max_right R₁ R₂)))
        (Prod.ext hu₀ hA₀)
      exact heq_on (Set.left_mem_Icc.mpr hle)
  exact ⟨fun ξ hξ ↦ congrArg Prod.fst (hz_eq ξ hξ),
    fun ξ hξ ↦ congrArg Prod.snd (hz_eq ξ hξ)⟩

/-- Convex-domain variant of `perturbedWaveSol_eqOn_of_eq` (including open balls `Metric.ball`). -/
theorem perturbedWaveSol_eqOn_of_convex {p0 p1 p2 Z0 ν : ℝ} {I : Set ℝ} (hI : Convex ℝ I)
    {u₁ A₁ u₂ A₂ : ℝ → ℝ}
    (h₁ : IsPerturbedWaveSolOn p0 p1 p2 Z0 ν I u₁ A₁)
    (h₂ : IsPerturbedWaveSolOn p0 p1 p2 Z0 ν I u₂ A₂)
    {ξ₀ : ℝ} (hξ₀ : ξ₀ ∈ I) (hu₀ : u₁ ξ₀ = u₂ ξ₀) (hA₀ : A₁ ξ₀ = A₂ ξ₀) :
    Set.EqOn u₁ u₂ I ∧ Set.EqOn A₁ A₂ I :=
  @perturbedWaveSol_eqOn_of_eq p0 p1 p2 Z0 ν I hI.ordConnected u₁ A₁ u₂ A₂ h₁ h₂ ξ₀ hξ₀ hu₀ hA₀

/-- Trajectory separation under distinct initial conditions: if `(u₁, A₁)` and `(u₂, A₂)`
solve the periodically perturbed system on an interval `I` and have distinct states at `ξ₀ ∈ I`,
then their states remain distinct at every `ξ ∈ I`. -/
theorem perturbedWaveSol_ne_of_ne_initial {p0 p1 p2 Z0 ν : ℝ} {I : Set ℝ} [I.OrdConnected]
    {u₁ A₁ u₂ A₂ : ℝ → ℝ}
    (h₁ : IsPerturbedWaveSolOn p0 p1 p2 Z0 ν I u₁ A₁)
    (h₂ : IsPerturbedWaveSolOn p0 p1 p2 Z0 ν I u₂ A₂)
    {ξ₀ : ℝ} (hξ₀ : ξ₀ ∈ I) (hne : (u₁ ξ₀, A₁ ξ₀) ≠ (u₂ ξ₀, A₂ ξ₀))
    {ξ : ℝ} (hξ : ξ ∈ I) :
    (u₁ ξ, A₁ ξ) ≠ (u₂ ξ, A₂ ξ) := by
  intro heq
  obtain ⟨hu, hA⟩ := Prod.mk.inj heq
  obtain ⟨hu₀, hA₀⟩ := perturbedWaveSol_eqOn_of_eq h₁ h₂ hξ hu hA
  exact hne (Prod.ext (hu₀ hξ₀) (hA₀ hξ₀))

/-- Linearized sensitivity (variational) identity along two solutions `(u₁, A₁)` and
`(u₂, A₂)` of the periodically perturbed system on `I`: the difference `(u₁ - u₂, A₁ - A₂)`
satisfies the forcing-free variational system at every `ξ ∈ I`. -/
theorem isPerturbedWaveSolOn_diff_variational {p0 p1 p2 Z0 ν : ℝ} {I : Set ℝ}
    {u₁ A₁ u₂ A₂ : ℝ → ℝ}
    (h₁ : IsPerturbedWaveSolOn p0 p1 p2 Z0 ν I u₁ A₁)
    (h₂ : IsPerturbedWaveSolOn p0 p1 p2 Z0 ν I u₂ A₂) :
    ∀ ξ ∈ I, HasDerivAt (fun s ↦ u₁ s - u₂ s) (A₁ ξ - A₂ ξ) ξ ∧
      HasDerivAt (fun s ↦ A₁ s - A₂ s) ((p2 * (u₁ ξ + u₂ ξ) + p1) * (u₁ ξ - u₂ ξ)) ξ := by
  intro ξ hξ
  refine ⟨(h₁ ξ hξ).1.sub (h₂ ξ hξ).1, ((h₁ ξ hξ).2.sub (h₂ ξ hξ).2).congr_deriv ?_⟩
  ring

/-! ### Autonomous Three-Dimensional Extended System -/

/-- Solution predicate for the autonomous three-dimensional extended dynamical system with
parameters `p0`, `p1`, `p2`, `Z0`, `C` on `I : Set ℝ` for functions `u, A, ν : ℝ → ℝ`. -/
def IsExtended3DWaveSolOn (p0 p1 p2 Z0 C : ℝ) (I : Set ℝ) (u A ν : ℝ → ℝ) : Prop :=
  ∀ ξ ∈ I, HasDerivAt u (A ξ) ξ ∧
    HasDerivAt A (p2 * u ξ ^ 2 + p1 * u ξ + p0 + Z0 * Real.cos (ν ξ * ξ)) ξ ∧
    HasDerivAt ν C ξ

/-- Definitional unfolding of `IsExtended3DWaveSolOn` for `p0`, `p1`, `p2`, `Z0`, `C`, `I`,
`u`, `A`, `ν`. -/
theorem isExtended3DWaveSolOn_def (p0 p1 p2 Z0 C : ℝ) (I : Set ℝ) (u A ν : ℝ → ℝ) :
    IsExtended3DWaveSolOn p0 p1 p2 Z0 C I u A ν =
      (∀ ξ ∈ I, HasDerivAt u (A ξ) ξ ∧
        HasDerivAt A (p2 * u ξ ^ 2 + p1 * u ξ + p0 + Z0 * Real.cos (ν ξ * ξ)) ξ ∧
        HasDerivAt ν C ξ) := rfl

/-- Characterization of `IsExtended3DWaveSolOn` for `p0`, `p1`, `p2`, `Z0`, `C`, `I`,
`u`, `A`, `ν`. -/
@[simp, grind =]
theorem isExtended3DWaveSolOn_iff (p0 p1 p2 Z0 C : ℝ) (I : Set ℝ) (u A ν : ℝ → ℝ) :
    IsExtended3DWaveSolOn p0 p1 p2 Z0 C I u A ν ↔
      ∀ ξ ∈ I, HasDerivAt u (A ξ) ξ ∧
        HasDerivAt A (p2 * u ξ ^ 2 + p1 * u ξ + p0 + Z0 * Real.cos (ν ξ * ξ)) ξ ∧
        HasDerivAt ν C ξ := Iff.rfl

/-- Monotonicity of `IsExtended3DWaveSolOn` under subset inclusion `I ⊆ J`. -/
theorem isExtended3DWaveSolOn_mono {p0 p1 p2 Z0 C : ℝ} {I J : Set ℝ} {u A ν : ℝ → ℝ}
    (hIJ : I ⊆ J) (h : IsExtended3DWaveSolOn p0 p1 p2 Z0 C J u A ν) :
    IsExtended3DWaveSolOn p0 p1 p2 Z0 C I u A ν :=
  fun ξ hξ ↦ h ξ (hIJ hξ)

/-- Affine frequency evolution along any solution `(u, A, ν)` of the extended 3D system on an
interval `I`: for any `ξ₀ ∈ I` and `ξ ∈ I`, `ν ξ = ν ξ₀ + C * (ξ - ξ₀)`. -/
theorem extended3DWaveSol_nu_eq {p0 p1 p2 Z0 C : ℝ} {I : Set ℝ} [I.OrdConnected]
    {u A ν : ℝ → ℝ} (hsol : IsExtended3DWaveSolOn p0 p1 p2 Z0 C I u A ν)
    {ξ₀ : ℝ} (hξ₀ : ξ₀ ∈ I) {ξ : ℝ} (hξ : ξ ∈ I) :
    ν ξ = ν ξ₀ + C * (ξ - ξ₀) := by
  have hzero : ∀ s ∈ I, HasDerivAt (fun t ↦ ν t - C * (t - ξ₀)) 0 s := by
    intro s hs
    have h1 := (hsol s hs).2.2
    have h2 : HasDerivAt (fun t ↦ C * (t - ξ₀)) C s := by
      simpa using ((hasDerivAt_id s).sub_const ξ₀).const_mul C
    convert h1.sub h2 using 1
    ring
  have heq := eq_of_hasDerivAt_zero_on_ordConnected hzero hξ hξ₀
  simp only [sub_self, mul_zero, sub_zero] at heq
  linarith

/-- Reduction of the zero-drift (`C = 0`) extended 3D system on an open interval `I` with
`ξ₀ ∈ I` to the periodically perturbed 2D system with constant frequency `ν ξ₀`. -/
theorem extended3DWaveSol_zero_C_iff {p0 p1 p2 Z0 : ℝ} {I : Set ℝ}
    (hI : IsOpen I) [I.OrdConnected] {u A ν : ℝ → ℝ} {ξ₀ : ℝ} (hξ₀ : ξ₀ ∈ I) :
    IsExtended3DWaveSolOn p0 p1 p2 Z0 0 I u A ν ↔
      (∀ ξ ∈ I, ν ξ = ν ξ₀) ∧ IsPerturbedWaveSolOn p0 p1 p2 Z0 (ν ξ₀) I u A := by
  constructor
  · intro hsol
    have hν : ∀ ξ ∈ I, ν ξ = ν ξ₀ := fun ξ hξ ↦ by
      simpa using extended3DWaveSol_nu_eq hsol hξ₀ hξ
    refine ⟨hν, fun ξ hξ ↦ ⟨(hsol ξ hξ).1, ?_⟩⟩
    simpa [hν ξ hξ] using (hsol ξ hξ).2.1
  · rintro ⟨hν, hsol⟩ ξ hξ
    refine ⟨(hsol ξ hξ).1, ?_, ?_⟩
    · simpa [hν ξ hξ] using (hsol ξ hξ).2
    · have hev : ν =ᶠ[nhds ξ] fun _ ↦ ν ξ₀ :=
        Filter.eventuallyEq_iff_exists_mem.mpr ⟨I, hI.mem_nhds hξ, hν⟩
      exact (hasDerivAt_const ξ (ν ξ₀)).congr_of_eventuallyEq hev

/-! ### Recurrence Plot Matrix and Discrete Fourier Power Spectrum -/

/-- Recurrence plot indicator matrix for a discrete 2D phase-space trajectory
`x : Fin N → EuclideanSpace ℝ (Fin 2)` and threshold `ε : ℝ`. -/
def recurrenceMatrix {N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin 2)) (ε : ℝ)
    (i j : Fin N) : ℝ :=
  if dist (x i) (x j) ≤ ε then 1 else 0

/-- Definitional unfolding of `recurrenceMatrix` for trajectory `x`, threshold `ε`, and
indices `i`, `j`. -/
theorem recurrenceMatrix_def {N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin 2)) (ε : ℝ)
    (i j : Fin N) :
    recurrenceMatrix x ε i j = if dist (x i) (x j) ≤ ε then 1 else 0 := rfl

/-- Evaluation of `recurrenceMatrix` for trajectory `x`, threshold `ε`, and indices `i`, `j`. -/
@[simp, grind =]
theorem recurrenceMatrix_apply {N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin 2)) (ε : ℝ)
    (i j : Fin N) :
    recurrenceMatrix x ε i j = if dist (x i) (x j) ≤ ε then 1 else 0 := rfl

/-- Symmetry of the recurrence matrix `recurrenceMatrix x ε i j = recurrenceMatrix x ε j i`. -/
theorem recurrenceMatrix_symm {N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin 2)) (ε : ℝ)
    (i j : Fin N) :
    recurrenceMatrix x ε i j = recurrenceMatrix x ε j i := by
  simp [recurrenceMatrix, dist_comm]

/-- Main diagonal of `recurrenceMatrix` equals `1` whenever `0 ≤ ε`. -/
theorem recurrenceMatrix_diag {N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin 2)) {ε : ℝ}
    (hε : 0 ≤ ε) (i : Fin N) :
    recurrenceMatrix x ε i i = 1 := by
  simp [recurrenceMatrix, hε]

/-- Monotonicity of `recurrenceMatrix` with respect to the threshold `ε₁ ≤ ε₂`. -/
theorem recurrenceMatrix_mono {N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin 2)) {ε₁ ε₂ : ℝ}
    (hε : ε₁ ≤ ε₂) (i j : Fin N) :
    recurrenceMatrix x ε₁ i j ≤ recurrenceMatrix x ε₂ i j := by
  simp only [recurrenceMatrix]
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact absurd (le_trans h1 hε) h2
  · norm_num
  · exact le_rfl

/-- Periodic recurrence diagonal identity: if `x` is `p`-periodic on `Fin N` and `0 ≤ ε`, then
`recurrenceMatrix x ε i ⟨i.val + p, hi⟩ = 1`. -/
theorem recurrenceMatrix_periodic_diag {N p : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin 2))
    {ε : ℝ} (hε : 0 ≤ ε)
    (hper : ∀ (i : Fin N) (hi : i.val + p < N), x ⟨i.val + p, hi⟩ = x i)
    (i : Fin N) (hi : i.val + p < N) :
    recurrenceMatrix x ε i ⟨i.val + p, hi⟩ = 1 := by
  simp [recurrenceMatrix, hper i hi, hε]

/-- Discrete Fourier transform coefficient at frequency index `k : Fin N` for a real time series
`s : Fin N → ℝ`. -/
def discreteFourierCoeff {N : ℕ} (s : Fin N → ℝ) (k : Fin N) : ℂ :=
  ∑ n : Fin N, (s n : ℂ) *
    Complex.exp (-2 * Real.pi * Complex.I * ((k.val : ℂ) * (n.val : ℂ) / (N : ℂ)))

/-- Definitional unfolding of `discreteFourierCoeff` for signal `s` and index `k`. -/
theorem discreteFourierCoeff_def {N : ℕ} (s : Fin N → ℝ) (k : Fin N) :
    discreteFourierCoeff s k =
      ∑ n : Fin N, (s n : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I * ((k.val : ℂ) * (n.val : ℂ) / (N : ℂ))) := rfl

/-- Evaluation of `discreteFourierCoeff` for signal `s` and index `k`. -/
@[simp, grind =]
theorem discreteFourierCoeff_apply {N : ℕ} (s : Fin N → ℝ) (k : Fin N) :
    discreteFourierCoeff s k =
      ∑ n : Fin N, (s n : ℂ) *
        Complex.exp (-(2 * Real.pi * Complex.I * ((k.val : ℂ) * (n.val : ℂ) / (N : ℂ)))) := by
  simp [discreteFourierCoeff]

/-- Discrete Fourier power spectrum `‖discreteFourierCoeff s k‖ ^ 2` at frequency index
`k : Fin N` for `s : Fin N → ℝ`. -/
def powerSpectrum {N : ℕ} (s : Fin N → ℝ) (k : Fin N) : ℝ :=
  ‖discreteFourierCoeff s k‖ ^ 2

/-- Definitional unfolding of `powerSpectrum` for signal `s` and frequency index `k`. -/
theorem powerSpectrum_def {N : ℕ} (s : Fin N → ℝ) (k : Fin N) :
    powerSpectrum s k = ‖discreteFourierCoeff s k‖ ^ 2 := rfl

/-- Evaluation of `powerSpectrum` for signal `s` and frequency index `k`. -/
@[simp, grind =]
theorem powerSpectrum_apply {N : ℕ} (s : Fin N → ℝ) (k : Fin N) :
    powerSpectrum s k = ‖discreteFourierCoeff s k‖ ^ 2 := rfl

/-- Nonnegativity of the discrete Fourier power spectrum. -/
theorem powerSpectrum_nonneg {N : ℕ} (s : Fin N → ℝ) (k : Fin N) :
    0 ≤ powerSpectrum s k := by
  rw [powerSpectrum_def]
  positivity

/-- Zero-frequency (DC) power spectrum identity:
`powerSpectrum s ⟨0, hN⟩ = (∑ n : Fin N, s n) ^ 2`. -/
theorem powerSpectrum_zero_eq {N : ℕ} (hN : 0 < N) (s : Fin N → ℝ) :
    powerSpectrum s ⟨0, hN⟩ = (∑ n : Fin N, s n) ^ 2 := by
  rw [powerSpectrum_def, discreteFourierCoeff_def]
  simp only [CharP.cast_eq_zero, zero_mul, zero_div, mul_zero, Complex.exp_zero, mul_one]
  rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs, sq_abs]

private lemma sum_exp_two_pi_I_mul_div_eq_zero {N : ℕ} (hN : 0 < N) {d : ℤ}
    (hd0 : d ≠ 0) (hdN : |d| < N) :
    (∑ k : Fin N, Complex.exp (2 * Real.pi * Complex.I * ((d : ℂ) * (k.val : ℂ) / (N : ℂ)))) =
      0 := by
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((d : ℂ) / (N : ℂ)))
  have hterm : ∀ k : ℕ,
      Complex.exp (2 * Real.pi * Complex.I * ((d : ℂ) * (k : ℂ) / (N : ℂ))) = ζ ^ k := by
    intro k
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  have hsum : (∑ k : Fin N,
      Complex.exp (2 * Real.pi * Complex.I * ((d : ℂ) * (k.val : ℂ) / (N : ℂ)))) =
      ∑ k ∈ Finset.range N, ζ ^ k := by
    rw [Fin.sum_univ_eq_sum_range
      (fun j : ℕ ↦ Complex.exp (2 * Real.pi * Complex.I * ((d : ℂ) * (j : ℂ) / (N : ℂ))))]
    refine Finset.sum_congr rfl fun k _ ↦ hterm k
  rw [hsum]
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hζN : ζ ^ N = 1 := by
    rw [← Complex.exp_nat_mul]
    have hexp : (N : ℂ) * (2 * Real.pi * Complex.I * ((d : ℂ) / (N : ℂ))) =
        (d : ℂ) * (2 * Real.pi * Complex.I) := by
      field_simp [hN_ne]
    rw [hexp, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]
  have hζ_ne : ζ ≠ 1 := by
    intro h1
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp h1
    have him := congrArg Complex.im hm
    have him_lhs : (2 * Real.pi * Complex.I * ((d : ℂ) / (N : ℂ))).im =
        2 * Real.pi * ((d : ℝ) / (N : ℝ)) := by
      have hre : ((d : ℂ) / (N : ℂ)) = (((d : ℝ) / (N : ℝ) : ℝ) : ℂ) := by push_cast; rfl
      rw [hre]
      simp [mul_assoc]
    have him_rhs : ((m : ℂ) * (2 * Real.pi * Complex.I)).im = (m : ℝ) * (2 * Real.pi) := by
      simp [mul_assoc]
    rw [him_lhs, him_rhs] at him
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
    have hdiv : (d : ℝ) / (N : ℝ) = (m : ℝ) := by
      apply mul_left_cancel₀ h2pi
      linarith
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hmul : (d : ℝ) = (m : ℝ) * (N : ℝ) := (div_eq_iff hN_pos.ne').mp hdiv
    have hmul_int : d = m * (N : ℤ) := by exact_mod_cast hmul
    have hlt : -(N : ℤ) < m * (N : ℤ) ∧ m * (N : ℤ) < (N : ℤ) := by
      rw [← hmul_int]
      exact abs_lt.mp hdN
    have hm_gt : -1 < m := by nlinarith
    have hm_lt : m < 1 := by nlinarith
    have hm0 : m = 0 := by omega
    rw [hm0, zero_mul] at hmul_int
    exact hd0 hmul_int
  have hgeom := geom_sum_mul ζ N
  rw [hζN, sub_self] at hgeom
  exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hζ_ne)

/-- Discrete Fourier power spectrum of a constant signal `fun _ ↦ c`: all energy concentrates at
the zero frequency `k = 0` with peak `(N : ℝ) ^ 2 * c ^ 2`. -/
theorem powerSpectrum_const_signal {N : ℕ} (c : ℝ) (k : Fin N) :
    powerSpectrum (fun _ ↦ c) k = if k.val = 0 then (N : ℝ) ^ 2 * c ^ 2 else 0 := by
  by_cases hk : k.val = 0
  · simp only [hk, ↓reduceIte]
    have hk0 : k = ⟨0, k.pos⟩ := Fin.ext hk
    rw [hk0, powerSpectrum_zero_eq k.pos]
    simp [mul_pow]
  · simp only [hk, ↓reduceIte]
    rw [powerSpectrum_def, discreteFourierCoeff_def]
    have hfactor : (∑ n : Fin N, (c : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I * ((k.val : ℂ) * (n.val : ℂ) / (N : ℂ)))) =
        (c : ℂ) * ∑ n : Fin N,
          Complex.exp (2 * Real.pi * Complex.I *
            (((-(k.val : ℤ) : ℤ) : ℂ) * (n.val : ℂ) / (N : ℂ))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      congr 2
      push_cast
      ring
    have hzero := sum_exp_two_pi_I_mul_div_eq_zero k.pos (d := -(k.val : ℤ))
      (by omega) (by rw [abs_neg, Nat.abs_cast]; exact_mod_cast k.isLt)
    rw [hfactor, hzero, mul_zero, norm_zero, sq, mul_zero]

/-- Parseval's energy identity for the discrete Fourier power spectrum:
`∑ k : Fin N, powerSpectrum s k = (N : ℝ) * ∑ n : Fin N, s n ^ 2`. -/
theorem powerSpectrum_parseval {N : ℕ} (s : Fin N → ℝ) :
    ∑ k : Fin N, powerSpectrum s k = (N : ℝ) * ∑ n : Fin N, s n ^ 2 := by
  have hcomplex : (∑ k : Fin N, (powerSpectrum s k : ℂ)) =
      (N : ℂ) * ∑ n : Fin N, (s n : ℂ) ^ 2 := by
    have hterm : ∀ k : Fin N, (powerSpectrum s k : ℂ) =
        ∑ n : Fin N, ∑ m : Fin N, (s n : ℂ) * (s m : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I *
            ((((m.val : ℤ) - (n.val : ℤ) : ℤ) : ℂ) * (k.val : ℂ) / (N : ℂ))) := by
      intro k
      rw [powerSpectrum_def, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj,
        discreteFourierCoeff_def, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
      have hconj : (starRingEnd ℂ)
          (-2 * Real.pi * Complex.I * ((k.val : ℂ) * (m.val : ℂ) / (N : ℂ))) =
          2 * Real.pi * Complex.I * ((k.val : ℂ) * (m.val : ℂ) / (N : ℂ)) := by
        simp only [map_mul, map_neg, map_div₀, map_ofNat, map_natCast, Complex.conj_ofReal,
          Complex.conj_I]
        ring
      rw [hconj]
      calc (s n : ℂ) *
            Complex.exp (-2 * Real.pi * Complex.I * ((k.val : ℂ) * (n.val : ℂ) / (N : ℂ))) *
            ((s m : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * ((k.val : ℂ) * (m.val : ℂ) / (N : ℂ))))
          = (s n : ℂ) * (s m : ℂ) *
              (Complex.exp (2 * Real.pi * Complex.I * ((k.val : ℂ) * (m.val : ℂ) / (N : ℂ))) *
              Complex.exp (-2 * Real.pi * Complex.I * ((k.val : ℂ) * (n.val : ℂ) / (N : ℂ)))) := by
            ring
        _ = (s n : ℂ) * (s m : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I *
                ((((m.val : ℤ) - (n.val : ℤ) : ℤ) : ℂ) * (k.val : ℂ) / (N : ℂ))) := by
            rw [← Complex.exp_add]
            congr 2
            push_cast
            ring
    simp_rw [hterm]
    rw [Finset.sum_comm]
    have hswap : ∀ n : Fin N, (∑ k : Fin N, ∑ m : Fin N, (s n : ℂ) * (s m : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I *
          ((((m.val : ℤ) - (n.val : ℤ) : ℤ) : ℂ) * (k.val : ℂ) / (N : ℂ)))) =
        (N : ℂ) * (s n : ℂ) ^ 2 := by
      intro n
      rw [Finset.sum_comm]
      have hinner : ∀ m : Fin N, (∑ k : Fin N, (s n : ℂ) * (s m : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I *
            ((((m.val : ℤ) - (n.val : ℤ) : ℤ) : ℂ) * (k.val : ℂ) / (N : ℂ)))) =
          if m = n then (N : ℂ) * (s n : ℂ) ^ 2 else 0 := by
        intro m
        rw [← Finset.mul_sum]
        by_cases hmn : m = n
        · subst hmn
          simp [sq, mul_comm]
        · simp only [hmn, ↓reduceIte]
          have hd0 : (m.val : ℤ) - (n.val : ℤ) ≠ 0 := by
            intro heq
            exact hmn (Fin.ext (by omega))
          have hdN : |(m.val : ℤ) - (n.val : ℤ)| < N :=
            abs_sub_lt_iff.mpr ⟨by omega, by omega⟩
          rw [sum_exp_two_pi_I_mul_div_eq_zero n.pos hd0 hdN, mul_zero]
      simp_rw [hinner]
      simp
    simp_rw [hswap, ← Finset.mul_sum]
  have hre := congrArg Complex.re hcomplex
  simp only [Complex.re_sum, ← Complex.ofReal_pow] at hre
  rw [← Complex.ofReal_sum, ← Complex.ofReal_natCast, ← Complex.ofReal_mul] at hre
  simpa only [Complex.ofReal_re] using hre

end Papers.arxiv_2608_04846
