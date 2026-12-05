module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shun Wang, Chun Liu, Wenrui Hao, "Learning
   the Energy Landscapes of Dynamical Systems via Energetic Variational Optimal Transport under
   Data Quantity--Quality Trade-offs", arXiv:2607.07919, https://arxiv.org/abs/2607.07919.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_07919.EnergeticVariational
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic

/-!
# Helmholtz Free-Energy Variation and Boltzmann Heat-Equation Recovery

This module formalizes the second half of Section 2.2 of `arXiv:2607.07919` (`v1`, lines 186--228),
deriving the Lagrangian variation of a general barotropic Helmholtz free energy `ℱ[ρ] = ∫_Ω ω(ρ)
dx`, the zero-inertia conservative-dissipative velocity balance
`u = -(1 / ρ) ∇[ω'(ρ) ρ - ω(ρ)]`, and the Boltzmann entropy specialization `ω(ρ) = λ ρ ln ρ`
recovering the classical heat equation `∂_t ρ = λ Δρ`.

## Main declarations

* `Papers.arxiv_2607_07919.helmholtzAction`, `Papers.arxiv_2607_07919.internalFreeEnergy`,
  `Papers.arxiv_2607_07919.thermodynamicPressure`, and
  `Papers.arxiv_2607_07919.evmdotConservativeForce`: Helmholtz action `∫₀ᵀ (K - F) dt`, internal
  free energy `∫_Ω ω(ρ) dy`, pressure `P(r) = ω'(r) r - ω(r)`, and force `∇_y[P(ρ)]`.
* `Papers.arxiv_2607_07919.hasDerivAt_deformed_freeEnergy_integrand`,
  `Papers.arxiv_2607_07919.lagrangian_freeEnergy_variation_eq_eulerian_div`,
  `Papers.arxiv_2607_07919.eulerian_div_variation_eq_inner_grad_pressure`,
  `Papers.arxiv_2607_07919.hasDerivAt_helmholtzFreeEnergy_eq_inner_grad_pressure`, and
  `Papers.arxiv_2607_07919.evmdotConservativeForce_add_dissipativeForce_eq_zero_iff`: complete
  derivation of `\label{eq:4}` and zero-inertia velocity law.
* `Papers.arxiv_2607_07919.boltzmannEnergyDensity`,
  `Papers.arxiv_2607_07919.IsClassicalHeatSolution`,
  `Papers.arxiv_2607_07919.isClassicalContinuitySolution_iff_heat_eq`, and
  `Papers.arxiv_2607_07919.nonvacuity_heatSpreadingDensity`: Boltzmann entropy specialization,
  heat-equation equivalence, and `d`-dimensional spreading Gaussian witness.

## Source correspondence

* Helmholtz free-energy action, force balance, and Gâteaux variation `\label{eq:4}`
  (`arXiv:2607.07919`, `ws-m3as.tex`, Section 2.2, lines 186--226): `helmholtzAction`,
  `internalFreeEnergy`, `thermodynamicPressure`, `evmdotConservativeForce`,
  `hasDerivAt_helmholtzFreeEnergy_eq_inner_grad_pressure`,
  `evmdotConservativeForce_add_dissipativeForce_eq_zero_iff`.
* Boltzmann entropy example `ω(ρ) = λ ρ ln ρ` and heat equation `∂_t ρ = λ Δρ`
  (`arXiv:2607.07919`, `ws-m3as.tex`, Section 2.2, line 227): `boltzmannEnergyDensity`,
  `thermodynamicPressure_boltzmannEnergyDensity`, `boltzmann_velocity_eq`, `boltzmann_flux_eq`,
  `IsClassicalHeatSolution`, `isClassicalContinuitySolution_iff_heat_eq`,
  `nonvacuity_heatSpreadingDensity`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_07919

open Filter MeasureTheory Set Topology
open scoped ENNReal Interval Matrix

/-! ### 5. Helmholtz Free-Energy Action, Barotropic Variation, and Heat-Equation Recovery -/

section HelmholtzAndHeatEquation

variable {d : ℕ}

/-- Mechanical action functional `𝒜 = ∫₀ᵀ (K(t) - F(t)) dt` in terms of `K` and `F`. -/
noncomputable def helmholtzAction (T : ℝ) (K F : ℝ → ℝ) : ℝ := ∫ t in 0..T, (K t - F t)

/-- Definitional expansion of `helmholtzAction`. -/
theorem helmholtzAction_def (T : ℝ) (K F : ℝ → ℝ) :
    helmholtzAction T K F = ∫ t in 0..T, (K t - F t) := by rfl

@[simp, grind =] theorem helmholtzAction_zero_kinetic (T : ℝ) (F : ℝ → ℝ) :
    helmholtzAction T 0 F = -∫ t in 0..T, F t := by
  simp [helmholtzAction_def, intervalIntegral.integral_neg]

/-- Internal Helmholtz free energy `ℱ[ρ] = ∫_Ω ω(ρ(y)) dy` with free-energy density `ω`. -/
noncomputable def internalFreeEnergy (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (ω : ℝ → ℝ) (ρ : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ := ∫ y in Ω, ω (ρ y)

/-- Definitional expansion of `internalFreeEnergy`. -/
theorem internalFreeEnergy_def (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (ω : ℝ → ℝ) (ρ : EuclideanSpace ℝ (Fin d) → ℝ) :
    internalFreeEnergy Ω ω ρ = ∫ y in Ω, ω (ρ y) := by rfl

@[simp, grind =] theorem internalFreeEnergy_zero_energy (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ) : internalFreeEnergy Ω 0 ρ = 0 := by
  simp [internalFreeEnergy_def]

/-- Thermodynamic pressure `P(r) = ω'(r) * r - ω(r)` associated with `ω`. -/
noncomputable def thermodynamicPressure (ω : ℝ → ℝ) (r : ℝ) : ℝ := deriv ω r * r - ω r

/-- Definitional expansion of `thermodynamicPressure`. -/
theorem thermodynamicPressure_def (ω : ℝ → ℝ) (r : ℝ) :
    thermodynamicPressure ω r = deriv ω r * r - ω r := by rfl

@[simp, grind =] theorem thermodynamicPressure_zero_energy (r : ℝ) :
    thermodynamicPressure 0 r = 0 := by simp [thermodynamicPressure_def]

/-- Conservative free-energy force density `∇_y [ω'(ρ(y, t)) ρ(y, t) - ω(ρ(y, t))]`. -/
noncomputable def evmdotConservativeForce (ω : ℝ → ℝ) (ρ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (y : EuclideanSpace ℝ (Fin d)) (t : ℝ) : EuclideanSpace ℝ (Fin d) :=
  gradient (fun z ↦ thermodynamicPressure ω (ρ z t)) y

/-- Definitional expansion of `evmdotConservativeForce`. -/
theorem evmdotConservativeForce_def (ω : ℝ → ℝ) (ρ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (y : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    evmdotConservativeForce ω ρ y t = gradient (fun z ↦ thermodynamicPressure ω (ρ z t)) y := by
  rfl

@[simp, grind =] theorem evmdotConservativeForce_zero_energy
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (y : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    evmdotConservativeForce 0 ρ y t = 0 := by
  simp [evmdotConservativeForce_def, thermodynamicPressure_zero_energy, gradient_fun_const']

private lemma integral_image_flowMap_eq_integral_mul_det
    {Ω₀ : Set (EuclideanSpace ℝ (Fin d))} (hΩ₀ : MeasurableSet Ω₀)
    {x : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    (g : EuclideanSpace ℝ (Fin d) → ℝ) {t : ℝ}
    (hx_deriv : ∀ X ∈ Ω₀, HasFDerivWithinAt (fun Y ↦ x Y t) (fderiv ℝ (fun Y ↦ x Y t) X) Ω₀ X)
    (hx_inj : Set.InjOn (fun X ↦ x X t) Ω₀)
    (hdet_pos : ∀ X ∈ Ω₀, 0 < (deformationGradient x X t).det) :
    ∫ y in (fun X ↦ x X t) '' Ω₀, g y =
      ∫ X in Ω₀, g (x X t) * (deformationGradient x X t).det := by
  classical
  let detAt : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun y ↦ if h : ∃ X ∈ Ω₀, x X t = y then (deformationGradient x h.choose t).det else 1
  have hdetAt_eq : ∀ X ∈ Ω₀, detAt (x X t) = (deformationGradient x X t).det := fun X hX ↦ by
    dsimp only [detAt]; split_ifs with h
    · rw [hx_inj h.choose_spec.1 hX h.choose_spec.2]
    · exact False.elim (h ⟨X, hX, rfl⟩)
  have hdetAt_ne : ∀ y, detAt y ≠ 0 := fun y ↦ by
    dsimp only [detAt]; split_ifs with h
    · exact (hdet_pos h.choose h.choose_spec.1).ne'
    · exact one_ne_zero
  let σ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ := fun y _ ↦ (1 : ℝ) / detAt y
  have hσ : ∀ X ∈ Ω₀, σ (x X t) t = (1 : ℝ) / (deformationGradient x X t).det :=
    fun X hX ↦ by dsimp only [σ]; rw [hdetAt_eq X hX]
  have hpush := integral_image_flowMap_mul_density_eq (ρ := σ) (ρ₀ := fun _ ↦ (1 : ℝ))
    hΩ₀ (fun y ↦ detAt y * g y) hx_deriv hx_inj hdet_pos hσ
  have hlhs : (fun y ↦ σ y t • (detAt y * g y)) = g := by
    ext y; dsimp only [σ]; rw [smul_eq_mul]; have hne := hdetAt_ne y; field_simp [hne]
  rw [hlhs] at hpush; rw [hpush]
  exact setIntegral_congr_fun hΩ₀ fun X hX ↦ by simp [hdetAt_eq X hX, mul_comm]

/-- **Lagrangian pullback of the internal Helmholtz free energy** under
`ρ(x(X, t), t) = ρ₀(X) / det F(X, t)` (`0 < det F(X, t)`). -/
theorem internalFreeEnergy_image_flowMap_eq
    {Ω₀ : Set (EuclideanSpace ℝ (Fin d))} (hΩ₀ : MeasurableSet Ω₀) {T : ℝ}
    {x : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {ω : ℝ → ℝ} {ρ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {ρ₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hx_deriv : ∀ t ∈ Set.uIcc 0 T, ∀ X ∈ Ω₀,
      HasFDerivWithinAt (fun Y ↦ x Y t) (fderiv ℝ (fun Y ↦ x Y t) X) Ω₀ X)
    (hx_inj : ∀ t ∈ Set.uIcc 0 T, Set.InjOn (fun X ↦ x X t) Ω₀)
    (hdet_pos : ∀ t ∈ Set.uIcc 0 T, ∀ X ∈ Ω₀, 0 < (deformationGradient x X t).det)
    (hρ : ∀ t ∈ Set.uIcc 0 T, ∀ X ∈ Ω₀, ρ (x X t) t = ρ₀ X / (deformationGradient x X t).det) :
    ∫ t in 0..T, internalFreeEnergy ((fun X ↦ x X t) '' Ω₀) ω (fun y ↦ ρ y t) =
      ∫ t in 0..T, ∫ X in Ω₀,
        ω (ρ₀ X / (deformationGradient x X t).det) * (deformationGradient x X t).det := by
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [internalFreeEnergy_def, integral_image_flowMap_eq_integral_mul_det hΩ₀ _
    (hx_deriv t ht) (hx_inj t ht) (hdet_pos t ht)]
  exact setIntegral_congr_fun hΩ₀ fun X hX ↦ by rw [hρ t ht X hX]

/-- Linearity of `deformationGradient` along perturbed trajectories `x + ε • δx`. -/
theorem deformationGradient_perturbation
    {x δx : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {X : EuclideanSpace ℝ (Fin d)} {t : ℝ} (ε : ℝ)
    (hx : DifferentiableAt ℝ (fun Y ↦ x Y t) X)
    (hδx : DifferentiableAt ℝ (fun Y ↦ δx Y t) X) :
    deformationGradient (fun Y τ ↦ x Y τ + ε • δx Y τ) X t =
      deformationGradient x X t + ε • deformationGradient δx X t := by
  have hsm : HasFDerivAt (fun Y ↦ ε • δx Y t) (ε • fderiv ℝ (fun Y ↦ δx Y t) X) X :=
    hδx.hasFDerivAt.const_smul ε
  have hfd := (hx.hasFDerivAt.fun_add hsm).fderiv
  ext i j; simp [deformationGradient_apply, hfd]

/-- Derivative of the deformed Jacobian determinant `det F(x + s • δx)` with respect to `s`. -/
theorem hasDerivAt_det_deformationGradient_perturbation
    {x δx : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {X : EuclideanSpace ℝ (Fin d)} {t ε : ℝ}
    (hx : DifferentiableAt ℝ (fun Y ↦ x Y t) X) (hδx : DifferentiableAt ℝ (fun Y ↦ δx Y t) X)
    (hdet : IsUnit (deformationGradient x X t + ε • deformationGradient δx X t).det) :
    HasDerivAt (fun s ↦ (deformationGradient (fun Y τ ↦ x Y τ + s • δx Y τ) X t).det)
      ((deformationGradient x X t + ε • deformationGradient δx X t).det *
        ((deformationGradient x X t + ε • deformationGradient δx X t)⁻¹ *
          deformationGradient δx X t).trace) ε := by
  open scoped Matrix.Norms.Operator in
  rw [funext fun s ↦ congrArg Matrix.det (deformationGradient_perturbation s hx hδx)]
  have hlin : HasDerivAt (fun s : ℝ ↦
      deformationGradient x X t + s • deformationGradient δx X t)
      (deformationGradient δx X t) ε :=
    (((hasDerivAt_id ε).smul_const (deformationGradient δx X t)).congr_deriv
      (one_smul ℝ _)).const_add (deformationGradient x X t)
  have hcomp : HasDerivAt
      (fun s : ℝ ↦ (deformationGradient x X t + s • deformationGradient δx X t).det)
      (fderiv ℝ Matrix.det (deformationGradient x X t + ε • deformationGradient δx X t)
        (deformationGradient δx X t)) ε :=
    (Matrix.differentiable_det _).hasFDerivAt.comp_hasDerivAt ε hlin
  rwa [Matrix.fderiv_det_apply hdet] at hcomp

private lemma hasDerivAt_deformed_freeEnergy_integrand_at
    {x δx : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {ω : ℝ → ℝ} {ρ₀ : EuclideanSpace ℝ (Fin d) → ℝ} {X : EuclideanSpace ℝ (Fin d)} {t ε : ℝ}
    (hx : DifferentiableAt ℝ (fun Y ↦ x Y t) X) (hδx : DifferentiableAt ℝ (fun Y ↦ δx Y t) X)
    (hdet : (deformationGradient x X t + ε • deformationGradient δx X t).det ≠ 0)
    (hω : DifferentiableAt ℝ ω
      (ρ₀ X / (deformationGradient x X t + ε • deformationGradient δx X t).det)) :
    HasDerivAt
      (fun s : ℝ ↦ ω (ρ₀ X / (deformationGradient (fun Y τ ↦ x Y τ + s • δx Y τ) X t).det) *
        (deformationGradient (fun Y τ ↦ x Y τ + s • δx Y τ) X t).det)
      ((-thermodynamicPressure ω
          (ρ₀ X / (deformationGradient x X t + ε • deformationGradient δx X t).det)) *
        (deformationGradient x X t + ε • deformationGradient δx X t).det *
        ((deformationGradient x X t + ε • deformationGradient δx X t)⁻¹ *
          deformationGradient δx X t).trace) ε := by
  let J : ℝ → ℝ := fun s ↦ (deformationGradient (fun Y τ ↦ x Y τ + s • δx Y τ) X t).det
  have hJ_eq : J ε = (deformationGradient x X t + ε • deformationGradient δx X t).det :=
    congrArg Matrix.det (deformationGradient_perturbation ε hx hδx)
  have hJ_ne : J ε ≠ 0 := hJ_eq ▸ hdet
  let trTerm := ((deformationGradient x X t + ε • deformationGradient δx X t)⁻¹ *
    deformationGradient δx X t).trace
  have hJ_deriv : HasDerivAt J (J ε * trTerm) ε := by
    rw [hJ_eq]; exact hasDerivAt_det_deformationGradient_perturbation hx hδx (IsUnit.mk0 _ hdet)
  have hquot : HasDerivAt (fun s ↦ ρ₀ X / J s) ((0 * J ε - ρ₀ X * (J ε * trTerm)) / J ε ^ 2) ε :=
    (hasDerivAt_const ε (ρ₀ X)).fun_div hJ_deriv hJ_ne
  have hω_J : DifferentiableAt ℝ ω (ρ₀ X / J ε) := hJ_eq ▸ hω
  refine ((hω_J.hasDerivAt.comp ε hquot).fun_mul hJ_deriv).congr_deriv ?_
  dsimp only [Function.comp_def, trTerm]
  rw [← hJ_eq, thermodynamicPressure_def]; field_simp [hJ_ne]; ring

/-- **Pointwise deformed-Jacobian free-energy variation at `ε = 0`** (`\label{eq:4}`, step a). -/
theorem hasDerivAt_deformed_freeEnergy_integrand
    {x δx : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {ω : ℝ → ℝ} {ρ₀ : EuclideanSpace ℝ (Fin d) → ℝ} {X : EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hx : DifferentiableAt ℝ (fun Y ↦ x Y t) X) (hδx : DifferentiableAt ℝ (fun Y ↦ δx Y t) X)
    (hdet : (deformationGradient x X t).det ≠ 0)
    (hω : DifferentiableAt ℝ ω (ρ₀ X / (deformationGradient x X t).det)) :
    HasDerivAt
      (fun ε : ℝ ↦ ω (ρ₀ X / (deformationGradient (fun Y τ ↦ x Y τ + ε • δx Y τ) X t).det) *
        (deformationGradient (fun Y τ ↦ x Y τ + ε • δx Y τ) X t).det)
      ((-thermodynamicPressure ω (ρ₀ X / (deformationGradient x X t).det)) *
        (deformationGradient x X t).det *
        ((deformationGradient x X t)⁻¹ * deformationGradient δx X t).trace) 0 := by
  simpa using hasDerivAt_deformed_freeEnergy_integrand_at (ε := 0) hx hδx (by simpa using hdet)
    (by simpa using hω)

private lemma continuous_deformationGradient_of_contDiff
    {x : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    (hx : ContDiff ℝ 1 (Function.uncurry x)) :
    Continuous (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ deformationGradient x q.1 q.2) := by
  refine continuous_matrix fun i j ↦ ?_
  have hentry : (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ deformationGradient x q.1 q.2 i j) =
      fun q ↦ (fderiv ℝ (Function.uncurry x) q (EuclideanSpace.single j 1, 0)) i := by
    ext q; simp [deformationGradient_apply, (hasFDerivAt_space_slice_of_contDiff hx q).fderiv]
  rw [hentry]
  exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
    ((hx.continuous_fderiv one_ne_zero).clm_apply continuous_const)

/-- **Integrated Lagrangian Gâteaux variation of the internal Helmholtz free energy** on
`[0, T] × euclideanBox a b` (`\label{eq:4}`, step a under the integral sign). -/
theorem hasDerivAt_lagrangian_freeEnergy {a b : Fin d → ℝ} {T : ℝ}
    {U_ω : Set ℝ} (hU_ω : IsOpen U_ω) {ω : ℝ → ℝ} (hω : ContDiffOn ℝ 1 ω U_ω)
    {x δx : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {ρ₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hx : ContDiff ℝ 1 (Function.uncurry x)) (hδx : ContDiff ℝ 1 (Function.uncurry δx))
    (hρ₀_cont : ContinuousOn ρ₀ (euclideanBox a b))
    (hdet_pos : ∀ t ∈ Set.uIcc 0 T, ∀ X ∈ euclideanBox a b, 0 < (deformationGradient x X t).det)
    (hmem_ω : ∀ t ∈ Set.uIcc 0 T, ∀ X ∈ euclideanBox a b,
      ρ₀ X / (deformationGradient x X t).det ∈ U_ω) :
    HasDerivAt
      (fun ε : ℝ ↦ ∫ t in 0..T, ∫ X in euclideanBox a b,
        ω (ρ₀ X / (deformationGradient (fun Y τ ↦ x Y τ + ε • δx Y τ) X t).det) *
          (deformationGradient (fun Y τ ↦ x Y τ + ε • δx Y τ) X t).det)
      (∫ t in 0..T, ∫ X in euclideanBox a b,
        (-thermodynamicPressure ω (ρ₀ X / (deformationGradient x X t).det)) *
          (deformationGradient x X t).det *
          ((deformationGradient x X t)⁻¹ * deformationGradient δx X t).trace) 0 := by
  let C₀ := euclideanBox a b ×ˢ Set.uIcc 0 T
  have hC₀_comp : IsCompact C₀ := (isCompact_euclideanBox a b).prod isCompact_uIcc
  let M_pert : ℝ × (EuclideanSpace ℝ (Fin d) × ℝ) → Matrix (Fin d) (Fin d) ℝ :=
    fun p ↦ deformationGradient x p.2.1 p.2.2 + p.1 • deformationGradient δx p.2.1 p.2.2
  have hM_cont : Continuous M_pert :=
    ((continuous_deformationGradient_of_contDiff hx).comp continuous_snd).add
      (continuous_fst.smul ((continuous_deformationGradient_of_contDiff hδx).comp continuous_snd))
  have hdet_cont : Continuous (fun p ↦ (M_pert p).det) := hM_cont.matrix_det
  have hρ₀_pull : ContinuousOn (fun p : ℝ × (EuclideanSpace ℝ (Fin d) × ℝ) ↦ ρ₀ p.2.1)
      ((Set.univ : Set ℝ) ×ˢ C₀) :=
    hρ₀_cont.comp (continuous_fst.comp continuous_snd).continuousOn fun _ hp ↦ hp.2.1
  have hex_nbhd : ∀ q ∈ C₀, ∃ δ > 0, ∃ V : Set (EuclideanSpace ℝ (Fin d) × ℝ),
      IsOpen V ∧ q ∈ V ∧ ∀ ε ∈ Metric.ball (0 : ℝ) δ, ∀ q' ∈ V ∩ C₀,
        0 < (M_pert (ε, q')).det ∧ ρ₀ q'.1 / (M_pert (ε, q')).det ∈ U_ω := fun q hq ↦ by
    have hpos0 : 0 < (M_pert (0, q)).det := by simpa [M_pert] using hdet_pos q.2 hq.2 q.1 hq.1
    have hmem0 : ρ₀ q.1 / (M_pert (0, q)).det ∈ U_ω := by
      simpa [M_pert] using hmem_ω q.2 hq.2 q.1 hq.1
    have hq_cont := (hρ₀_pull (0, q) ⟨trivial, hq⟩).div hdet_cont.continuousAt.continuousWithinAt
      hpos0.ne'
    obtain ⟨W, hW_open, h0q_W, hW_sub⟩ := mem_nhdsWithin.mp (Filter.inter_mem
      (hdet_cont.continuousAt.continuousWithinAt.eventually (lt_mem_nhds hpos0))
      (hq_cont.eventually (hU_ω.mem_nhds hmem0)))
    obtain ⟨U₁, U₂, hU₁_open, hU₂_open, h0_U₁, hq_U₂, hprod_W⟩ :=
      isOpen_prod_iff.mp hW_open 0 q h0q_W
    obtain ⟨δ, hδ_pos, hball_U₁⟩ := Metric.isOpen_iff.mp hU₁_open 0 h0_U₁
    exact ⟨δ, hδ_pos, U₂, hU₂_open, hq_U₂, fun ε hε q' hq' ↦
      hW_sub ⟨hprod_W ⟨hball_U₁ hε, hq'.1⟩, trivial, hq'.2⟩⟩
  classical
  choose δ_fn hδ_fn V_fn hV_open hq_V hV_prop using hex_nbhd
  obtain ⟨finS, hcover⟩ := hC₀_comp.elim_finite_subcover (fun q : ↥C₀ ↦ V_fn q.1 q.2)
    (fun q ↦ hV_open q.1 q.2) (fun q hq ↦ mem_iUnion.mpr ⟨⟨q, hq⟩, hq_V q hq⟩)
  let u : Set ℝ := ⋂ idx ∈ finS, Metric.ball (0 : ℝ) (δ_fn idx.1 idx.2)
  have hu_nhds : u ∈ 𝓝 (0 : ℝ) :=
    (Filter.biInter_finset_mem finS).mpr fun idx _ ↦ Metric.ball_mem_nhds 0 (hδ_fn idx.1 idx.2)
  have hu_prop : ∀ ε ∈ u, ∀ X ∈ euclideanBox a b, ∀ t ∈ Set.uIcc 0 T,
      0 < (M_pert (ε, (X, t))).det ∧ ρ₀ X / (M_pert (ε, (X, t))).det ∈ U_ω := by
    intro ε hε X hX t ht
    obtain ⟨idx, hidx_mem, hxt_V⟩ := mem_iUnion₂.mp (hcover (show (X, t) ∈ C₀ from ⟨hX, ht⟩))
    exact hV_prop idx.1 idx.2 ε (mem_iInter₂.mp hε idx hidx_mem) (X, t) ⟨hxt_V, hX, ht⟩
  have hx_sp : ∀ t X, DifferentiableAt ℝ (fun Y ↦ x Y t) X := fun t X ↦
    (hasFDerivAt_space_slice_of_contDiff hx (X, t)).differentiableAt
  have hδx_sp : ∀ t X, DifferentiableAt ℝ (fun Y ↦ δx Y t) X := fun t X ↦
    (hasFDerivAt_space_slice_of_contDiff hδx (X, t)).differentiableAt
  let S : Set (ℝ × EuclideanSpace ℝ (Fin d) × ℝ) := u ×ˢ C₀
  have hdet_S_ne : ∀ p ∈ S, (M_pert p).det ≠ 0 :=
    fun p hp ↦ (hu_prop p.1 hp.1 p.2.1 hp.2.1 p.2.2 hp.2.2).1.ne'
  have hquot_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) × ℝ ↦
      ρ₀ p.2.1 / (M_pert p).det) S :=
    (hρ₀_pull.mono (Set.prod_mono_left (Set.subset_univ u))).div hdet_cont.continuousOn hdet_S_ne
  have hquot_maps : Set.MapsTo (fun p : ℝ × EuclideanSpace ℝ (Fin d) × ℝ ↦
      ρ₀ p.2.1 / (M_pert p).det) S U_ω := fun p hp ↦ (hu_prop p.1 hp.1 p.2.1 hp.2.1 p.2.2 hp.2.2).2
  have hω'_cont : ContinuousOn (deriv ω) U_ω :=
    (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous.comp_continuousOn
      (ContDiffOn.continuousOn_fderiv_of_isOpen hω hU_ω le_rfl)
  have hP_cont : ContinuousOn (thermodynamicPressure ω) U_ω :=
    (hω'_cont.mul continuousOn_id).sub hω.continuousOn
  have hadj_tr_cont : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) × ℝ ↦
      ((M_pert p).adjugate * deformationGradient δx p.2.1 p.2.2).trace) :=
    (hM_cont.matrix_adjugate.mul
      ((continuous_deformationGradient_of_contDiff hδx).comp continuous_snd)).matrix_trace
  have hf_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) × ℝ ↦
      ω (ρ₀ p.2.1 / (deformationGradient (fun Y τ ↦ x Y τ + p.1 • δx Y τ) p.2.1 p.2.2).det) *
        (deformationGradient (fun Y τ ↦ x Y τ + p.1 • δx Y τ) p.2.1 p.2.2).det) S :=
    ((hω.continuousOn.comp hquot_cont hquot_maps).mul hdet_cont.continuousOn).congr fun p _ ↦ by
      dsimp only [Pi.mul_apply, Function.comp_def, M_pert]
      rw [← deformationGradient_perturbation p.1 (hx_sp p.2.2 p.2.1) (hδx_sp p.2.2 p.2.1)]
  have hf'_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) × ℝ ↦
      (-thermodynamicPressure ω (ρ₀ p.2.1 / (M_pert p).det)) *
        (M_pert p).det * ((M_pert p)⁻¹ * deformationGradient δx p.2.1 p.2.2).trace) S :=
    ((hP_cont.comp hquot_cont hquot_maps).neg.mul hadj_tr_cont.continuousOn).congr fun p hp ↦ by
      dsimp only [Pi.mul_apply, Pi.neg_apply, Function.comp_def]
      have hne := hdet_S_ne p hp
      rw [Matrix.inv_def, Ring.inverse_eq_inv', smul_mul_assoc, Matrix.trace_smul, smul_eq_mul]
      field_simp [hne]
  have hd := hasDerivAt_doubleIntegral_of_continuousOn hu_nhds hf_cont hf'_cont
    fun ε hε X hX t ht ↦ hasDerivAt_deformed_freeEnergy_integrand_at (hx_sp t X) (hδx_sp t X)
      (hu_prop ε hε X hX t ht).1.ne'
      ((hω.differentiableOn one_ne_zero).differentiableAt
        (hU_ω.mem_nhds (hu_prop ε hε X hX t ht).2))
  simpa [M_pert] using hd

/-- **Eulerian divergence representation of the Helmholtz free-energy variation**
(`\label{eq:4}`, step b) via `trace_inv_deformationGradient_mul_eq_euclideanDiv` and
`integral_image_flowMap_mul_density_eq`. -/
theorem lagrangian_freeEnergy_variation_eq_eulerian_div
    {Ω₀ : Set (EuclideanSpace ℝ (Fin d))} (hΩ₀ : MeasurableSet Ω₀) {T : ℝ}
    {ω : ℝ → ℝ} {ρ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {x δx ξ : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {ρ₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hx_diff : ∀ t ∈ Set.uIcc 0 T, ∀ X ∈ Ω₀, DifferentiableAt ℝ (fun Y ↦ x Y t) X)
    (hx_inj : ∀ t ∈ Set.uIcc 0 T, Set.InjOn (fun X ↦ x X t) Ω₀)
    (hdet_pos : ∀ t ∈ Set.uIcc 0 T, ∀ X ∈ Ω₀, 0 < (deformationGradient x X t).det)
    (hξ_diff : ∀ t ∈ Set.uIcc 0 T, ∀ X ∈ Ω₀, DifferentiableAt ℝ (fun z ↦ ξ z t) (x X t))
    (hρ : ∀ t ∈ Set.uIcc 0 T, ∀ X ∈ Ω₀, ρ (x X t) t = ρ₀ X / (deformationGradient x X t).det)
    (hδx : ∀ t ∈ Set.uIcc 0 T, ∀ Y, δx Y t = ξ (x Y t) t) :
    ∫ t in 0..T, ∫ X in Ω₀,
      (-thermodynamicPressure ω (ρ₀ X / (deformationGradient x X t).det)) *
        (deformationGradient x X t).det *
        ((deformationGradient x X t)⁻¹ * deformationGradient δx X t).trace =
      ∫ t in 0..T, ∫ y in (fun X ↦ x X t) '' Ω₀,
        (-thermodynamicPressure ω (ρ y t)) * euclideanDiv (fun z ↦ ξ z t) y := by
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [integral_image_flowMap_eq_integral_mul_det hΩ₀ _
    (fun X hX ↦ (hx_diff t ht X hX).hasFDerivAt.hasFDerivWithinAt) (hx_inj t ht) (hdet_pos t ht)]
  refine setIntegral_congr_fun hΩ₀ fun X hX ↦ ?_
  have hδF : deformationGradient δx X t =
      LinearMap.toMatrix (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
        (fderiv ℝ (fun Y ↦ ξ (x Y t) t) X).toLinearMap := by
    rw [deformationGradient_def, show (fun Y ↦ δx Y t) = fun Y ↦ ξ (x Y t) t from funext (hδx t ht)]
  rw [trace_inv_deformationGradient_mul_eq_euclideanDiv (hx_diff t ht X hX)
    (IsUnit.mk0 _ (hdet_pos t ht X hX).ne') (hξ_diff t ht X hX) hδF, ← hρ t ht X hX]
  ring

/-- **Integration-by-parts pressure-gradient representation** (`\label{eq:4}`, step c) on
`euclideanBox a b` under vanishing normal boundary perturbations `ξ y t j = 0` on every face. -/
theorem eulerian_div_variation_eq_inner_grad_pressure {a b : Fin d → ℝ} (hab : a ≤ b) {T : ℝ}
    {ω : ℝ → ℝ} {ρ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {ξ : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    (hP_c1 : ∀ t ∈ Set.uIcc 0 T, ContDiff ℝ 1 (fun z ↦ thermodynamicPressure ω (ρ z t)))
    (hξ_c1 : ∀ t ∈ Set.uIcc 0 T, ContDiff ℝ 1 (fun z ↦ ξ z t))
    (hbdy : ∀ t ∈ Set.uIcc 0 T, ∀ j : Fin d, ∀ y ∈ euclideanBox a b,
      (y j = a j ∨ y j = b j) → ξ y t j = 0) :
    ∫ t in 0..T, ∫ y in euclideanBox a b,
      (-thermodynamicPressure ω (ρ y t)) * euclideanDiv (fun z ↦ ξ z t) y =
      ∫ t in 0..T, ∫ y in euclideanBox a b,
        inner ℝ (gradient (fun z ↦ thermodynamicPressure ω (ρ z t)) y) (ξ y t) := by
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  have hibp := integral_euclideanBox_mul_euclideanDiv_eq_neg_integral_inner_grad_of_normal_zero hab
    (hP_c1 t ht) (hξ_c1 t ht) (hbdy t ht)
  simp_rw [neg_mul, integral_neg, hibp, neg_neg]

/-- **Complete three-step variational derivation of `\label{eq:4}`** on a flow-invariant box
`x(euclideanBox a b, t) = euclideanBox a b` with no-flux virtual displacements `ξ`. -/
theorem hasDerivAt_helmholtzFreeEnergy_eq_inner_grad_pressure
    {a b : Fin d → ℝ} (hab : a ≤ b) {T : ℝ} {U_ω : Set ℝ} (hU_ω : IsOpen U_ω)
    {ω : ℝ → ℝ} (hω : ContDiffOn ℝ 1 ω U_ω)
    {x δx ξ : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {ρ₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hx : ContDiff ℝ 1 (Function.uncurry x)) (hδx : ContDiff ℝ 1 (Function.uncurry δx))
    (hρ₀_cont : ContinuousOn ρ₀ (euclideanBox a b))
    (hx_inj : ∀ t ∈ Set.uIcc 0 T, Set.InjOn (fun X ↦ x X t) (euclideanBox a b))
    (himg : ∀ t ∈ Set.uIcc 0 T, (fun X ↦ x X t) '' euclideanBox a b = euclideanBox a b)
    (hdet_pos : ∀ t ∈ Set.uIcc 0 T, ∀ X ∈ euclideanBox a b, 0 < (deformationGradient x X t).det)
    (hmem_ω : ∀ t ∈ Set.uIcc 0 T, ∀ X ∈ euclideanBox a b,
      ρ₀ X / (deformationGradient x X t).det ∈ U_ω)
    (hρ : ∀ t ∈ Set.uIcc 0 T, ∀ X ∈ euclideanBox a b,
      ρ (x X t) t = ρ₀ X / (deformationGradient x X t).det)
    (hδx_eq : ∀ t ∈ Set.uIcc 0 T, ∀ Y, δx Y t = ξ (x Y t) t)
    (hP_c1 : ∀ t ∈ Set.uIcc 0 T, ContDiff ℝ 1 (fun z ↦ thermodynamicPressure ω (ρ z t)))
    (hξ_c1 : ∀ t ∈ Set.uIcc 0 T, ContDiff ℝ 1 (fun z ↦ ξ z t))
    (hbdy : ∀ t ∈ Set.uIcc 0 T, ∀ j : Fin d, ∀ y ∈ euclideanBox a b,
      (y j = a j ∨ y j = b j) → ξ y t j = 0) :
    HasDerivAt
      (fun ε : ℝ ↦ ∫ t in 0..T, ∫ X in euclideanBox a b,
        ω (ρ₀ X / (deformationGradient (fun Y τ ↦ x Y τ + ε • δx Y τ) X t).det) *
          (deformationGradient (fun Y τ ↦ x Y τ + ε • δx Y τ) X t).det)
      (∫ t in 0..T, ∫ y in euclideanBox a b,
        inner ℝ (gradient (fun z ↦ thermodynamicPressure ω (ρ z t)) y) (ξ y t)) 0 := by
  have hstep_a := hasDerivAt_lagrangian_freeEnergy hU_ω hω hx hδx hρ₀_cont hdet_pos hmem_ω
  have hstep_b := lagrangian_freeEnergy_variation_eq_eulerian_div (ω := ω) (x := x)
    (measurableSet_euclideanBox a b)
    (fun t _ X _ ↦ (hasFDerivAt_space_slice_of_contDiff hx (X, t)).differentiableAt)
    hx_inj hdet_pos (fun t ht X _ ↦ (hξ_c1 t ht).differentiable one_ne_zero (x X t)) hρ hδx_eq
  have himg_eq : (∫ t in 0..T, ∫ y in (fun X ↦ x X t) '' euclideanBox a b,
      (-thermodynamicPressure ω (ρ y t)) * euclideanDiv (fun z ↦ ξ z t) y) =
      ∫ t in 0..T, ∫ y in euclideanBox a b,
        (-thermodynamicPressure ω (ρ y t)) * euclideanDiv (fun z ↦ ξ z t) y :=
    intervalIntegral.integral_congr fun t ht ↦ by rw [himg t ht]
  rwa [hstep_b, himg_eq, eulerian_div_variation_eq_inner_grad_pressure hab hP_c1 hξ_c1 hbdy]
    at hstep_a

/-- **Zero-inertia EVMDOT force balance velocity formula** (`\label{eq:4}`, step d):
when `ρ(y, t) ≠ 0`, `force_conservative + force_dissipative = 0` holds if and only if
`u(y, t) = -(1 / ρ(y, t)) • ∇_y [ω'(ρ(y, t)) ρ(y, t) - ω(ρ(y, t))]`. -/
theorem evmdotConservativeForce_add_dissipativeForce_eq_zero_iff
    {ω : ℝ → ℝ} {ρ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {y : EuclideanSpace ℝ (Fin d)} {t : ℝ} (hρ : ρ y t ≠ 0) :
    evmdotConservativeForce ω ρ y t + evmdotDissipativeForce u ρ y t = 0 ↔
      u y t = -(1 / ρ y t) • gradient (fun z ↦ thermodynamicPressure ω (ρ z t)) y := by
  rw [evmdotConservativeForce_def, evmdotDissipativeForce_def, add_eq_zero_iff_eq_neg]
  set G := gradient (fun z ↦ thermodynamicPressure ω (ρ z t)) y
  constructor
  · intro h
    calc u y t = ((1 / ρ y t) * ρ y t) • u y t := by rw [one_div_mul_cancel hρ, one_smul]
      _ = (1 / ρ y t) • (ρ y t • u y t) := mul_smul _ _ _
      _ = (1 / ρ y t) • (-G) := by rw [h, neg_neg]
      _ = -(1 / ρ y t) • G := by rw [smul_neg, neg_smul]
  · intro h
    rw [h, smul_smul, show ρ y t * -(1 / ρ y t) = -1 by field_simp [hρ], neg_one_smul, neg_neg]

/-- Boltzmann entropy free-energy density `ω(r) = λ * r * ln r` with diffusion coefficient `λ`. -/
noncomputable def boltzmannEnergyDensity (lam r : ℝ) : ℝ := lam * r * Real.log r

/-- Definitional expansion of `boltzmannEnergyDensity`. -/
theorem boltzmannEnergyDensity_def (lam r : ℝ) :
    boltzmannEnergyDensity lam r = lam * r * Real.log r := by rfl

@[simp, grind =] theorem boltzmannEnergyDensity_zero_right (lam : ℝ) :
    boltzmannEnergyDensity lam 0 = 0 := by simp [boltzmannEnergyDensity_def]

@[simp, grind =] theorem boltzmannEnergyDensity_one (lam : ℝ) :
    boltzmannEnergyDensity lam 1 = 0 := by simp [boltzmannEnergyDensity_def]

/-- Exact derivative `ω'(r) = λ * (ln r + 1)` of `boltzmannEnergyDensity lam` for `0 < r`. -/
theorem hasDerivAt_boltzmannEnergyDensity (lam : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (boltzmannEnergyDensity lam) (lam * (Real.log r + 1)) r := by
  have hlin : HasDerivAt (fun s : ℝ ↦ lam * s) lam r := by
    simpa using (hasDerivAt_id r).const_mul lam
  refine (hlin.fun_mul (Real.hasDerivAt_log hr.ne')).congr_deriv ?_
  have hne : r ≠ 0 := hr.ne'; field_simp [hne]

/-- **Linear thermodynamic pressure of Boltzmann entropy**: `P(r) = λ * r` for `0 < r`. -/
theorem thermodynamicPressure_boltzmannEnergyDensity (lam : ℝ) {r : ℝ} (hr : 0 < r) :
    thermodynamicPressure (boltzmannEnergyDensity lam) r = lam * r := by
  rw [thermodynamicPressure_def, (hasDerivAt_boltzmannEnergyDensity lam hr).deriv,
    boltzmannEnergyDensity_def]; ring

/-- Zero-inertia EVMDOT velocity formula for Boltzmann free-energy density: when `0 < ρ` near `y`,
force balance yields `u(y, t) = -(λ / ρ(y, t)) • ∇_y ρ(y, t)`. -/
theorem boltzmann_velocity_eq {lam : ℝ} {ρ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {y : EuclideanSpace ℝ (Fin d)} {t : ℝ} (hρ_pos : ∀ᶠ z in 𝓝 y, 0 < ρ z t) :
    evmdotConservativeForce (boltzmannEnergyDensity lam) ρ y t +
        evmdotDissipativeForce u ρ y t = 0 ↔
      u y t = -(lam / ρ y t) • gradient (fun z ↦ ρ z t) y := by
  rw [evmdotConservativeForce_add_dissipativeForce_eq_zero_iff hρ_pos.self_of_nhds.ne']
  have hev : (fun z ↦ thermodynamicPressure (boltzmannEnergyDensity lam) (ρ z t)) =ᶠ[𝓝 y]
      fun z ↦ lam * ρ z t :=
    hρ_pos.mono fun _ hz ↦ thermodynamicPressure_boltzmannEnergyDensity lam hz
  have hgrad : gradient (fun z ↦ thermodynamicPressure (boltzmannEnergyDensity lam) (ρ z t)) y =
      lam • gradient (fun z ↦ ρ z t) y := by
    have hsm : fderiv ℝ (fun z ↦ lam * ρ z t) y = lam • fderiv ℝ (fun z ↦ ρ z t) y :=
      congrFun (fderiv_const_smul_field lam) y
    simp [gradient, hev.fderiv_eq, hsm]
  rw [hgrad, smul_smul, show -(1 / ρ y t) * lam = -(lam / ρ y t) by ring]

/-- Fickian probability flux `ρ(y, t) • u(y, t) = -(λ • ∇_y ρ(y, t))` under Boltzmann velocity. -/
theorem boltzmann_flux_eq {lam : ℝ} {ρ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {y : EuclideanSpace ℝ (Fin d)} {t : ℝ} (hρ_ne : ρ y t ≠ 0)
    (hu : u y t = -(lam / ρ y t) • gradient (fun z ↦ ρ z t) y) :
    ρ y t • u y t = -(lam • gradient (fun z ↦ ρ z t) y) := by
  rw [hu, smul_smul, show ρ y t * -(lam / ρ y t) = -lam by field_simp [hρ_ne], neg_smul]

/-- Classical pointwise solution of the heat equation `∂_t ρ(y, t) = λ Δ_y ρ(y, t)` on `Ω × I`. -/
def IsClassicalHeatSolution (Ω : Set (EuclideanSpace ℝ (Fin d))) (I : Set ℝ) (lam : ℝ)
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) : Prop :=
  ∀ y ∈ Ω, ∀ t ∈ I, deriv (fun s ↦ ρ y s) t = lam * euclideanLaplacian (fun z ↦ ρ z t) y

/-- Definitional expansion of `IsClassicalHeatSolution`. -/
theorem isClassicalHeatSolution_def (Ω : Set (EuclideanSpace ℝ (Fin d))) (I : Set ℝ) (lam : ℝ)
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) :
    IsClassicalHeatSolution Ω I lam ρ =
      (∀ y ∈ Ω, ∀ t ∈ I,
        deriv (fun s ↦ ρ y s) t = lam * euclideanLaplacian (fun z ↦ ρ z t) y) := by rfl

@[simp, grind =] theorem isClassicalHeatSolution_iff {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {I : Set ℝ} {lam : ℝ} {ρ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} :
    IsClassicalHeatSolution Ω I lam ρ ↔
      ∀ y ∈ Ω, ∀ t ∈ I,
        deriv (fun s ↦ ρ y s) t = lam * euclideanLaplacian (fun z ↦ ρ z t) y := by rfl

/-- **Equivalence of the continuity equation with the classical heat equation** on open `Ω` under
the EVMDOT Boltzmann velocity `u(y, t) = -(λ / ρ(y, t)) • ∇_y ρ(y, t)`. -/
theorem isClassicalContinuitySolution_iff_heat_eq
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω) {I : Set ℝ} {lam : ℝ}
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    (hρ_ne : ∀ y ∈ Ω, ∀ t ∈ I, ρ y t ≠ 0)
    (hu : ∀ y ∈ Ω, ∀ t ∈ I, u y t = -(lam / ρ y t) • gradient (fun z ↦ ρ z t) y) :
    IsClassicalContinuitySolution Ω I ρ u ↔
      ∀ y ∈ Ω, ∀ t ∈ I, deriv (fun s ↦ ρ y s) t = lam * euclideanLaplacian (fun z ↦ ρ z t) y := by
  rw [isClassicalContinuitySolution_iff]
  refine forall₂_congr fun y hy ↦ forall₂_congr fun t ht ↦ ?_
  have hev : (fun z ↦ ρ z t • u z t) =ᶠ[𝓝 y] fun z ↦ -(lam • gradient (fun w ↦ ρ w t) z) := by
    filter_upwards [hΩ.mem_nhds hy] with z hz using boltzmann_flux_eq (hρ_ne z hz t ht)
      (hu z hz t ht)
  rw [euclideanDiv_def, hev.fderiv_eq, ← euclideanDiv_def, euclideanDiv_fun_neg,
    euclideanDiv_fun_const_smul, ← euclideanLaplacian_def]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

end HelmholtzAndHeatEquation

/-! ### 6. Intended-Domain Non-Vacuity Witness: Spreading Gaussian Heat Kernel -/

section HeatKernelWitness

variable {d : ℕ}

/-- Concrete `d`-dimensional spreading Gaussian heat kernel
`ρ(y, t) = (4 π λ (t + 1))^(-d / 2) * exp(-‖y‖² / (4 λ (t + 1)))` on `t > -1`. -/
noncomputable def heatSpreadingDensity (lam : ℝ) (y : EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  (4 * Real.pi * lam * (t + 1)) ^ (-(d : ℝ) / 2) * Real.exp (-‖y‖ ^ 2 / (4 * lam * (t + 1)))

/-- Definitional expansion of `heatSpreadingDensity`. -/
theorem heatSpreadingDensity_def (lam : ℝ) (y : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    heatSpreadingDensity lam y t = (4 * Real.pi * lam * (t + 1)) ^ (-(d : ℝ) / 2) *
      Real.exp (-‖y‖ ^ 2 / (4 * lam * (t + 1))) := by rfl

/-- Self-similar Eulerian velocity field `u(y, t) = (1 / (2 * (t + 1))) • y`. -/
noncomputable def heatSpreadingVelocity (y : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    EuclideanSpace ℝ (Fin d) := (1 / (2 * (t + 1))) • y

/-- Definitional expansion of `heatSpreadingVelocity`. -/
theorem heatSpreadingVelocity_def (y : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    heatSpreadingVelocity y t = (1 / (2 * (t + 1))) • y := by rfl

@[simp, grind =] theorem heatSpreadingVelocity_zero_space (t : ℝ) :
    heatSpreadingVelocity (0 : EuclideanSpace ℝ (Fin d)) t = 0 := by
  simp [heatSpreadingVelocity_def]

/-- Strict positivity `0 < heatSpreadingDensity lam y t` for `0 < lam` and `t ∈ (-1, ∞)`. -/
theorem heatSpreadingDensity_pos {lam : ℝ} (hlam : 0 < lam)
    (y : EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht : t ∈ Set.Ioi (-1 : ℝ)) :
    0 < heatSpreadingDensity lam y t := by
  have ht1 : 0 < t + 1 := by linarith [Set.mem_Ioi.mp ht]
  rw [heatSpreadingDensity_def]
  exact mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.exp_pos _)

/-- Exact spatial gradient of `heatSpreadingDensity`:
`∇_y ρ(y, t) = -(ρ(y, t) / (2 λ (t + 1))) • y`. -/
theorem hasGradientAt_heatSpreadingDensity {lam : ℝ} (hlam : 0 < lam)
    (y : EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht : t ∈ Set.Ioi (-1 : ℝ)) :
    HasGradientAt (fun z ↦ heatSpreadingDensity lam z t)
      ((-(heatSpreadingDensity lam y t / (2 * lam * (t + 1)))) • y) y := by
  have ht1 : 0 < t + 1 := by linarith [Set.mem_Ioi.mp ht]
  rw [hasGradientAt_iff_hasFDerivAt]
  let c := -1 / (4 * lam * (t + 1))
  let C := (4 * Real.pi * lam * (t + 1)) ^ (-(d : ℝ) / 2)
  have hquad : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ c * ‖z‖ ^ 2)
      ((2 * c) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) y) y := by
    rw [show (fun z : EuclideanSpace ℝ (Fin d) ↦ c * ‖z‖ ^ 2) =
      fun z ↦ (2 * c) * evmdotHamiltonian z by ext z; rw [evmdotHamiltonian_def]; ring]
    exact (hasGradientAt_evmdotHamiltonian y).hasFDerivAt.const_mul (2 * c)
  have hexp := ((Real.hasDerivAt_exp (c * ‖y‖ ^ 2)).comp_hasFDerivAt y hquad).const_mul C
  have hfn_ρ : (fun z : EuclideanSpace ℝ (Fin d) ↦ heatSpreadingDensity lam z t) =
      fun z ↦ C * Real.exp (c * ‖z‖ ^ 2) := by
    ext z; simp only [heatSpreadingDensity_def, C, c]; ring_nf
  rw [hfn_ρ, map_smul]
  refine hexp.congr_fderiv ?_; ext w
  simp only [smul_apply, smul_eq_mul, heatSpreadingDensity_def, C, c]
  have hlam_ne : lam ≠ 0 := hlam.ne'
  have ht1_ne : t + 1 ≠ 0 := ht1.ne'
  rw [show -1 / (4 * lam * (t + 1)) * ‖y‖ ^ 2 = -‖y‖ ^ 2 / (4 * lam * (t + 1)) by ring]
  field_simp [hlam_ne, ht1_ne]; ring

/-- Spatial gradient formula for `heatSpreadingDensity`. -/
theorem gradient_heatSpreadingDensity {lam : ℝ} (hlam : 0 < lam)
    (y : EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht : t ∈ Set.Ioi (-1 : ℝ)) :
    gradient (fun z ↦ heatSpreadingDensity lam z t) y =
      (-(heatSpreadingDensity lam y t / (2 * lam * (t + 1)))) • y :=
  (hasGradientAt_heatSpreadingDensity hlam y ht).gradient

/-- `heatSpreadingVelocity` coincides with the EVMDOT Boltzmann velocity of
`heatSpreadingDensity`. -/
theorem heatSpreadingVelocity_eq_boltzmann {lam : ℝ} (hlam : 0 < lam)
    (y : EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht : t ∈ Set.Ioi (-1 : ℝ)) :
    heatSpreadingVelocity y t = -(lam / heatSpreadingDensity lam y t) •
      gradient (fun z ↦ heatSpreadingDensity lam z t) y := by
  have ht1_ne : t + 1 ≠ 0 := (by linarith [Set.mem_Ioi.mp ht] : 0 < t + 1).ne'
  have hρ_ne : heatSpreadingDensity lam y t ≠ 0 := (heatSpreadingDensity_pos hlam y ht).ne'
  have hlam_ne : lam ≠ 0 := hlam.ne'
  rw [gradient_heatSpreadingDensity hlam y ht, heatSpreadingVelocity_def, smul_smul]
  congr 1; field_simp [hρ_ne, hlam_ne, ht1_ne]

/-- Zero-inertia EVMDOT force balance holds for `heatSpreadingDensity` and
`heatSpreadingVelocity`. -/
theorem heatSpreading_force_balance {lam : ℝ} (hlam : 0 < lam)
    (y : EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht : t ∈ Set.Ioi (-1 : ℝ)) :
    evmdotConservativeForce (boltzmannEnergyDensity lam) (heatSpreadingDensity lam) y t +
      evmdotDissipativeForce heatSpreadingVelocity (heatSpreadingDensity lam) y t = 0 :=
  (boltzmann_velocity_eq (Eventually.of_forall fun z ↦ heatSpreadingDensity_pos hlam z ht)).mpr
    (heatSpreadingVelocity_eq_boltzmann hlam y ht)

private lemma euclideanDiv_id (y : EuclideanSpace ℝ (Fin d)) :
    euclideanDiv (fun z : EuclideanSpace ℝ (Fin d) ↦ z) y = (d : ℝ) := by
  rw [euclideanDiv_eq_sum_fderiv]; simp [fderiv_fun_id]

/-- Exact spatial Laplacian of `heatSpreadingDensity`. -/
theorem euclideanLaplacian_heatSpreadingDensity {lam : ℝ} (hlam : 0 < lam)
    (y : EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht : t ∈ Set.Ioi (-1 : ℝ)) :
    euclideanLaplacian (fun z ↦ heatSpreadingDensity lam z t) y =
      (-(d : ℝ) / (2 * lam * (t + 1)) + ‖y‖ ^ 2 / (4 * lam ^ 2 * (t + 1) ^ 2)) *
        heatSpreadingDensity lam y t := by
  have ht1_ne : t + 1 ≠ 0 := (by linarith [Set.mem_Ioi.mp ht] : 0 < t + 1).ne'
  have hlam_ne : lam ≠ 0 := hlam.ne'
  let k := -(1 / (2 * lam * (t + 1)))
  have hgrad_fn : gradient (fun z : EuclideanSpace ℝ (Fin d) ↦ heatSpreadingDensity lam z t) =
      fun z ↦ (k * heatSpreadingDensity lam z t) • z := by
    ext z j; rw [gradient_heatSpreadingDensity hlam z ht]
    simp only [PiLp.smul_apply, smul_eq_mul, k]; ring
  have hgrad_scaled : HasGradientAt (fun z ↦ k * heatSpreadingDensity lam z t)
      (k • gradient (fun z ↦ heatSpreadingDensity lam z t) y) y := by
    rw [hasGradientAt_iff_hasFDerivAt, map_smul, gradient_heatSpreadingDensity hlam y ht]
    exact (hasGradientAt_heatSpreadingDensity hlam y ht).hasFDerivAt.const_mul k
  rw [euclideanLaplacian_def, hgrad_fn,
    euclideanDiv_smul hgrad_scaled.differentiableAt differentiableAt_fun_id,
    euclideanDiv_id, hgrad_scaled.gradient, gradient_heatSpreadingDensity hlam y ht,
    real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  simp only [k]; field_simp [hlam_ne, ht1_ne]; ring

/-- `heatSpreadingDensity` satisfies `∂_t ρ(y, t) = λ Δ_y ρ(y, t)` on `t > -1`. -/
theorem heatSpreadingDensity_heat_eq {lam : ℝ} (hlam : 0 < lam)
    (y : EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht : t ∈ Set.Ioi (-1 : ℝ)) :
    deriv (fun s ↦ heatSpreadingDensity lam y s) t =
      lam * euclideanLaplacian (fun z ↦ heatSpreadingDensity lam z t) y := by
  have ht1 : 0 < t + 1 := by linarith [Set.mem_Ioi.mp ht]
  have hbase_pos : 0 < 4 * Real.pi * lam * (t + 1) := by positivity
  have hden_pos : 0 < 4 * lam * (t + 1) := by positivity
  let p := -(d : ℝ) / 2
  have hbase_d : HasDerivAt (fun s : ℝ ↦ 4 * Real.pi * lam * (s + 1)) (4 * Real.pi * lam) t := by
    simpa using ((hasDerivAt_id t).add_const (1 : ℝ)).const_mul (4 * Real.pi * lam)
  have hden_d : HasDerivAt (fun s : ℝ ↦ 4 * lam * (s + 1)) (4 * lam) t := by
    simpa using ((hasDerivAt_id t).add_const (1 : ℝ)).const_mul (4 * lam)
  have htot := (hbase_d.rpow_const (p := p) (Or.inl hbase_pos.ne')).fun_mul
    ((hasDerivAt_const t (-‖y‖ ^ 2)).fun_div hden_d hden_pos.ne').exp
  have hfn : (fun s : ℝ ↦ heatSpreadingDensity lam y s) =
      fun s ↦ (4 * Real.pi * lam * (s + 1)) ^ p * Real.exp (-‖y‖ ^ 2 / (4 * lam * (s + 1))) := rfl
  rw [hfn, htot.deriv, euclideanLaplacian_heatSpreadingDensity hlam y ht,
    heatSpreadingDensity_def, Real.rpow_sub_one hbase_pos.ne']
  simp only [p]
  have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hlam_ne : lam ≠ 0 := hlam.ne'
  have ht1_ne : t + 1 ≠ 0 := ht1.ne'
  field_simp [hpi_ne, hlam_ne, ht1_ne]; ring

/-- `heatSpreadingDensity` and `heatSpreadingVelocity` satisfy `IsClassicalContinuitySolution`. -/
theorem isClassicalContinuitySolution_heatSpreadingDensity {lam : ℝ} (hlam : 0 < lam) :
    IsClassicalContinuitySolution (Set.univ : Set (EuclideanSpace ℝ (Fin d))) (Set.Ioi (-1 : ℝ))
      (heatSpreadingDensity lam) heatSpreadingVelocity := by
  rw [isClassicalContinuitySolution_iff_heat_eq isOpen_univ
    (fun y _ t ht ↦ (heatSpreadingDensity_pos hlam y ht).ne')
    (fun y _ t ht ↦ heatSpreadingVelocity_eq_boltzmann hlam y ht)]
  exact fun y _ t ht ↦ heatSpreadingDensity_heat_eq hlam y ht

/-- **Intended-domain non-vacuity witness** (`1 ≤ d`, `0 < lam`): `heatSpreadingDensity` and
`heatSpreadingVelocity` jointly satisfy positivity, non-triviality, the Boltzmann velocity law,
zero-inertia force balance, `IsClassicalContinuitySolution`, and `IsClassicalHeatSolution`. -/
theorem nonvacuity_heatSpreadingDensity (hd : 1 ≤ d) {lam : ℝ} (hlam : 0 < lam) :
    (∀ y : EuclideanSpace ℝ (Fin d), ∀ t ∈ Set.Ioi (-1 : ℝ), 0 < heatSpreadingDensity lam y t) ∧
    (∃ y : EuclideanSpace ℝ (Fin d), heatSpreadingVelocity y 0 ≠ 0) ∧
    (∀ y : EuclideanSpace ℝ (Fin d), ∀ t ∈ Set.Ioi (-1 : ℝ), heatSpreadingVelocity y t =
      -(lam / heatSpreadingDensity lam y t) • gradient (fun z ↦ heatSpreadingDensity lam z t) y) ∧
    (∀ y : EuclideanSpace ℝ (Fin d), ∀ t ∈ Set.Ioi (-1 : ℝ),
      evmdotConservativeForce (boltzmannEnergyDensity lam) (heatSpreadingDensity lam) y t +
        evmdotDissipativeForce heatSpreadingVelocity (heatSpreadingDensity lam) y t = 0) ∧
    IsClassicalContinuitySolution (Set.univ : Set (EuclideanSpace ℝ (Fin d))) (Set.Ioi (-1 : ℝ))
      (heatSpreadingDensity lam) heatSpreadingVelocity ∧
    IsClassicalHeatSolution (Set.univ : Set (EuclideanSpace ℝ (Fin d))) (Set.Ioi (-1 : ℝ)) lam
      (heatSpreadingDensity lam) := by
  refine ⟨fun y t ht ↦ heatSpreadingDensity_pos hlam y ht, ?_,
    fun y t ht ↦ heatSpreadingVelocity_eq_boltzmann hlam y ht,
    fun y t ht ↦ heatSpreading_force_balance hlam y ht,
    isClassicalContinuitySolution_heatSpreadingDensity hlam,
    fun y _ t ht ↦ heatSpreadingDensity_heat_eq hlam y ht⟩
  let j₀ : Fin d := ⟨0, hd⟩
  refine ⟨EuclideanSpace.single j₀ 1, fun h0 ↦ ?_⟩
  have hj := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v j₀) h0
  simp [heatSpreadingVelocity_def] at hj

end HeatKernelWitness

end Papers.arxiv_2607_07919
