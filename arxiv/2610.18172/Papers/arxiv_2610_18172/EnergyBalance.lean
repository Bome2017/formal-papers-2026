module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Daniele A. Di Pietro, Simon Mendez,
Aurelio E. Spadotto, "Numerical simulation of biological capsules based on interface-fitted
polygonal meshes", arXiv:2610.18172 (v1), https://arxiv.org/abs/2610.18172.
Original paper copyright (c) 2026 Daniele A. Di Pietro, Simon Mendez, Aurelio E. Spadotto,
licensed under Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Papers.arxiv_2610_18172.ShearKinematics

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Viscous Dissipation, Dynamic Energy Rate Balance, and Helmholtz–Korteweg Minimum Dissipation

Formalization of the energetic analysis in Section 4.2 (`\label{subsec:test.shear}`, lines 802–849,
Figure `\label{fig:energy.balance}`) of Di Pietro, Mendez, and Spadotto, *Numerical simulation of
biological capsules based on interface-fitted polygonal meshes* (`arXiv:2610.18172v1`):
Newtonian viscous dissipation rate, capsule-free shear dissipation, elastic membrane power rate,
excess external power identity, variational and discrete HHO energy rate balances, and
Helmholtz–Korteweg enhanced viscous dissipation under zero-mean gradient perturbations.

## Main declarations

- **Power & dissipation rates**: `viscousDissipationPhysical`, `viscousDissipationPrinted`,
  `capsuleFreeShearPower`, `membraneElasticPowerRate`, `excessViscousDissipation`,
  `excessExternalPower`, `shearBenchmarkBox`, `hhoViscousBilinearSum`.
- **Shear evaluation & Figure 7 benchmark**: `frobenius_inner_spatialSymmGrad_shearVelocity`,
  `newtonian_stress_power_density_eq_of_incompressible`,
  `viscousDissipationPhysical_shearVelocity`, `viscousDissipationPrinted_shearVelocity`,
  `viscousDissipationPhysical_eq_two_mul_printed`, `volume_real_shearBenchmarkBox`,
  `viscousDissipationPhysical_shearBenchmark`,
  `viscousDissipationPrinted_shearBenchmark_ne_hundred`.
- **Variational & HHO energy rate balance**: `weak_stokes_energy_rate_balance`,
  `weak_stokes_excess_power_balance`, `hho_discrete_energy_rate_balance`,
  `hho_discrete_excess_power_balance`.
- **Helmholtz–Korteweg minimum dissipation**: `excessViscousDissipation_shearVelocity`,
  `excessExternalPower_initial_undeformed`,
  `viscousDissipationPhysical_shear_add_perturbation`,
  `excessViscousDissipation_nonneg_of_zero_mean_grad`,
  `exists_nontrivial_zero_mean_grad_perturbation_on_benchmarkBox`.

## Source correspondence

- `capsHHO.tex`, Subsection `\label{subsec:test.shear}`
  (lines 802–849), Equations `\label{eq:stress}`, and Figure `\label{fig:energy.balance}`.

## Formalization Notes

- In Subsection `\label{subsec:test.shear}`, the unnumbered viscous dissipation display
  `\mathcal{P}_{\mathrm{diss}} = \int_\Omega \mu \nabla_s v : \nabla_s v` (line 810) omits the
  factor `2` from `\sigma = 2 \mu \nabla_s v - p \mathcal{I}`. Under
  Frobenius contraction, pure shear `v = \omega y \hat{x}` has
  `\nabla_s v : \nabla_s v = \omega^2 / 2`, so
  `\int_\Omega 2 \mu \nabla_s v : \nabla_s v = \mu \omega^2 |\Omega|` reproduces both
  `\mathcal{P}_{\mathrm{diss}}^\infty = \mu \omega^2 |\Omega|` and Figure
  `\label{fig:energy.balance}` (`\mathcal{P}_{\mathrm{diss}}^\infty = 100` on `[-10, 10]^2` with
  `\mu = 1, \omega = 1 / 2`), whereas omitting factor `2` gives `50`. Both
  `viscousDissipationPhysical` and `viscousDissipationPrinted` are formalized and compared.
-/

public section

namespace Papers.arxiv_2610_18172

open MeasureTheory Set
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius

/-! ### Viscous Dissipation, Factor-of-2 Check, and Dynamic Energy Rate Balance -/

section EnergyRateBalance

/-- Physical Newtonian viscous dissipation rate `∫_{x ∈ Ω} 2 μ(x) (∇_s v(x) : ∇_s v(x))`. -/
noncomputable def viscousDissipationPhysical (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (μ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∫ x in Ω, 2 * μ x * ⟪spatialSymmGrad v x, spatialSymmGrad v x⟫_ℝ
theorem viscousDissipationPhysical_def (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (μ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) : viscousDissipationPhysical Ω μ v =
      ∫ x in Ω, 2 * μ x * ⟪spatialSymmGrad v x, spatialSymmGrad v x⟫_ℝ := by rfl

/-- Unnumbered printed formula `∫_{x ∈ Ω} μ (∇_s v(x) : ∇_s v(x))` in Section 4.2 (line 810). -/
noncomputable def viscousDissipationPrinted (Ω : Set (EuclideanSpace ℝ (Fin 2))) (μ : ℝ)
    (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∫ x in Ω, μ * ⟪spatialSymmGrad v x, spatialSymmGrad v x⟫_ℝ
theorem viscousDissipationPrinted_def (Ω : Set (EuclideanSpace ℝ (Fin 2))) (μ : ℝ)
    (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) : viscousDissipationPrinted Ω μ v =
      ∫ x in Ω, μ * ⟪spatialSymmGrad v x, spatialSymmGrad v x⟫_ℝ := by rfl

/-- Capsule-free pure-shear dissipated power `𝒫_diss^∞ = μ ω² |Ω|` (Section 4.2, line 814). -/
def capsuleFreeShearPower (μ ω areaΩ : ℝ) : ℝ := μ * ω ^ 2 * areaΩ
theorem capsuleFreeShearPower_def (μ ω areaΩ : ℝ) :
    capsuleFreeShearPower μ ω areaΩ = μ * ω ^ 2 * areaΩ := by rfl
@[simp, grind =] theorem capsuleFreeShearPower_zero_shear (μ areaΩ : ℝ) :
    capsuleFreeShearPower μ 0 areaΩ = 0 := by simp [capsuleFreeShearPower_def]

/-- Membrane elastic energy storage rate `\dot{\varepsilon}_Γ = ∫_Γ v · f_Γ dν` (line 818). -/
noncomputable def membraneElasticPowerRate {Γ : Type*} [MeasurableSpace Γ] (ν : Measure Γ)
    (v_Γ f_Γ : Γ → EuclideanSpace ℝ (Fin 2)) : ℝ := ∫ s, ⟪v_Γ s, f_Γ s⟫_ℝ ∂ν
theorem membraneElasticPowerRate_def {Γ : Type*} [MeasurableSpace Γ] (ν : Measure Γ)
    (v_Γ f_Γ : Γ → EuclideanSpace ℝ (Fin 2)) :
    membraneElasticPowerRate ν v_Γ f_Γ = ∫ s, ⟪v_Γ s, f_Γ s⟫_ℝ ∂ν := by rfl
@[simp, grind =] theorem membraneElasticPowerRate_zero_force {Γ : Type*} [MeasurableSpace Γ]
    (ν : Measure Γ) (v_Γ : Γ → EuclideanSpace ℝ (Fin 2)) :
    membraneElasticPowerRate ν v_Γ 0 = 0 := by simp [membraneElasticPowerRate_def]

/-- Excess viscous dissipation `Δ𝒫_diss = 𝒫_diss - 𝒫_diss^∞` (Section 4.2, line 824). -/
noncomputable def excessViscousDissipation (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (μ : EuclideanSpace ℝ (Fin 2) → ℝ) (μ_inf ω : ℝ)
    (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  viscousDissipationPhysical Ω μ v - capsuleFreeShearPower μ_inf ω (volume.real Ω)
theorem excessViscousDissipation_def (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (μ : EuclideanSpace ℝ (Fin 2) → ℝ) (μ_inf ω : ℝ)
    (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    excessViscousDissipation Ω μ μ_inf ω v =
      viscousDissipationPhysical Ω μ v - capsuleFreeShearPower μ_inf ω (volume.real Ω) := by rfl

/-- Total excess external power `Δ𝒫_ext = Δ𝒫_diss + \dot{\varepsilon}_Γ` (Section 4.2, line 822). -/
noncomputable def excessExternalPower {Γ : Type*} [MeasurableSpace Γ]
    (Ω : Set (EuclideanSpace ℝ (Fin 2))) (ν : Measure Γ)
    (μ : EuclideanSpace ℝ (Fin 2) → ℝ) (μ_inf ω : ℝ)
    (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (v_Γ f_Γ : Γ → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  excessViscousDissipation Ω μ μ_inf ω v + membraneElasticPowerRate ν v_Γ f_Γ
theorem excessExternalPower_def {Γ : Type*} [MeasurableSpace Γ]
    (Ω : Set (EuclideanSpace ℝ (Fin 2))) (ν : Measure Γ)
    (μ : EuclideanSpace ℝ (Fin 2) → ℝ) (μ_inf ω : ℝ)
    (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (v_Γ f_Γ : Γ → EuclideanSpace ℝ (Fin 2)) :
    excessExternalPower Ω ν μ μ_inf ω v v_Γ f_Γ =
      excessViscousDissipation Ω μ μ_inf ω v + membraneElasticPowerRate ν v_Γ f_Γ := by rfl

/-- Frobenius inner product `∇_s v : ∇_s v = ω² / 2` for planar linear shear `shearVelocity ω`. -/
theorem frobenius_inner_spatialSymmGrad_shearVelocity
    (ω : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪spatialSymmGrad (shearVelocity ω) x, spatialSymmGrad (shearVelocity ω) x⟫_ℝ = ω ^ 2 / 2 := by
  rw [spatialSymmGrad_shearVelocity, Matrix.frobenius_real_inner_eq_sum_mul,
    Fin.sum_univ_two, Fin.sum_univ_two]
  simp; ring

/-- Local Newtonian stress-power identity for incompressible `v`: `σ : ∇v = 2 μ (∇_s v : ∇_s v)`. -/
theorem newtonian_stress_power_density_eq_of_incompressible
    {μ p : EuclideanSpace ℝ (Fin 2) → ℝ}
    {v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {x : EuclideanSpace ℝ (Fin 2)}
    (hdiv : spatialDiv v x = 0) :
    ⟪newtonianStressField μ p v x, spatialGradMatrix v x⟫_ℝ =
      2 * μ x * ⟪spatialSymmGrad v x, spatialSymmGrad v x⟫_ℝ := by
  have hdecomp := Matrix.infinitesimalStrain_add_infinitesimalRotation (spatialGradMatrix v x)
  have horth := Matrix.frobenius_inner_infinitesimalStrain_infinitesimalRotation
    (spatialGradMatrix v x)
  have hone : ⟪(1 : Matrix (Fin 2) (Fin 2) ℝ), spatialGradMatrix v x⟫_ℝ = spatialDiv v x := by
    rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul, Matrix.conjTranspose_one,
      Matrix.one_mul, spatialDiv_def]
  rw [newtonianStressField_def, inner_sub_left,
    Matrix.frobenius_inner_smul_left, Matrix.frobenius_inner_smul_left,
    RCLike.conj_to_real, RCLike.conj_to_real, hone, hdiv, mul_zero, sub_zero,
    ← hdecomp, spatialSymmGrad_def, inner_add_right, horth, add_zero]

/-- Physical Newtonian viscous dissipation of `shearVelocity ω` with uniform viscosity `μ` on any
set `Ω` equals `capsuleFreeShearPower μ ω (volume.real Ω) = μ ω² |Ω|` (matching line 814). -/
theorem viscousDissipationPhysical_shearVelocity (Ω : Set (EuclideanSpace ℝ (Fin 2))) (μ ω : ℝ) :
    viscousDissipationPhysical Ω (fun _ ↦ μ) (shearVelocity ω) =
      capsuleFreeShearPower μ ω (volume.real Ω) := by
  simp only [viscousDissipationPhysical_def, frobenius_inner_spatialSymmGrad_shearVelocity,
    capsuleFreeShearPower_def]
  have hconst : (fun _ : EuclideanSpace ℝ (Fin 2) ↦ 2 * μ * (ω ^ 2 / 2)) = fun _ ↦ μ * ω ^ 2 := by
    ext x; ring
  rw [hconst, setIntegral_const, smul_eq_mul]; ring

/-- The unnumbered formula `viscousDissipationPrinted` without factor `2` evaluates on
`shearVelocity ω` to `(1 / 2) * capsuleFreeShearPower μ ω (volume.real Ω)`. -/
theorem viscousDissipationPrinted_shearVelocity (Ω : Set (EuclideanSpace ℝ (Fin 2))) (μ ω : ℝ) :
    viscousDissipationPrinted Ω μ (shearVelocity ω) =
      (1 / 2 : ℝ) * capsuleFreeShearPower μ ω (volume.real Ω) := by
  simp only [viscousDissipationPrinted_def, frobenius_inner_spatialSymmGrad_shearVelocity,
    capsuleFreeShearPower_def, setIntegral_const, smul_eq_mul]
  ring

/-- Physical viscous dissipation is twice `viscousDissipationPrinted` for uniform viscosity `μ`. -/
theorem viscousDissipationPhysical_eq_two_mul_printed (Ω : Set (EuclideanSpace ℝ (Fin 2))) (μ : ℝ)
    (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    viscousDissipationPhysical Ω (fun _ ↦ μ) v = 2 * viscousDissipationPrinted Ω μ v := by
  simp only [viscousDissipationPhysical_def, viscousDissipationPrinted_def, mul_assoc]
  exact integral_const_mul 2 _

/-- Concrete computational domain `Ω = [-10, 10]²` in `EuclideanSpace ℝ (Fin 2)`. -/
def shearBenchmarkBox : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Icc (-10 : ℝ) 10 ∧ x 1 ∈ Icc (-10 : ℝ) 10}
theorem shearBenchmarkBox_def :
    shearBenchmarkBox = {x | x 0 ∈ Icc (-10 : ℝ) 10 ∧ x 1 ∈ Icc (-10 : ℝ) 10} := by rfl
@[simp, grind =] theorem mem_shearBenchmarkBox_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ shearBenchmarkBox ↔ x 0 ∈ Icc (-10 : ℝ) 10 ∧ x 1 ∈ Icc (-10 : ℝ) 10 := Iff.rfl

private lemma shearBenchmarkBox_eq_preimage : shearBenchmarkBox =
    (@WithLp.ofLp 2 (Fin 2 → ℝ)) ⁻¹' univ.pi (fun _ : Fin 2 ↦ Icc (-10 : ℝ) 10) := by
  ext x; simp only [mem_shearBenchmarkBox_iff, mem_preimage, mem_univ_pi, Fin.forall_fin_two]

/-- `shearBenchmarkBox` is measurable in `EuclideanSpace ℝ (Fin 2)`. -/
theorem measurableSet_shearBenchmarkBox : MeasurableSet shearBenchmarkBox := by
  rw [shearBenchmarkBox_eq_preimage]
  exact (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).preimage
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.measurable

/-- Exact Lebesgue area `volume shearBenchmarkBox = 400`. -/
theorem volume_shearBenchmarkBox : volume shearBenchmarkBox = 400 := by
  rw [shearBenchmarkBox_eq_preimage,
    (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet,
    volume_pi_pi, Fin.prod_univ_two, Real.volume_Icc]
  norm_num
@[simp, grind =] theorem volume_real_shearBenchmarkBox : volume.real shearBenchmarkBox = 400 := by
  rw [Measure.real, volume_shearBenchmarkBox]; norm_num
theorem volume_shearBenchmarkBox_ne_top : volume shearBenchmarkBox ≠ ⊤ := by
  rw [volume_shearBenchmarkBox]; exact ENNReal.coe_ne_top

/-- Figure 7 benchmark check: on `Ω = [-10, 10]²` with `μ = 1` and
`ω = 1 / 2`, both `capsuleFreeShearPower` and `viscousDissipationPhysical` equal `100`. -/
theorem viscousDissipationPhysical_shearBenchmark :
    capsuleFreeShearPower 1 (1 / 2) (volume.real shearBenchmarkBox) = 100 ∧
      viscousDissipationPhysical shearBenchmarkBox (fun _ ↦ 1) (shearVelocity (1 / 2)) = 100 := by
  rw [viscousDissipationPhysical_shearVelocity, volume_real_shearBenchmarkBox,
    capsuleFreeShearPower_def]
  norm_num

/-- Factor-of-2 discrepancy witness on `shearBenchmarkBox`: `viscousDissipationPrinted` evaluates
to `50 ≠ 100` for the Figure 7 parameters `μ = 1`, `ω = 1 / 2`. -/
theorem viscousDissipationPrinted_shearBenchmark_ne_hundred :
    viscousDissipationPrinted shearBenchmarkBox 1 (shearVelocity (1 / 2)) = 50 ∧
      viscousDissipationPrinted shearBenchmarkBox 1 (shearVelocity (1 / 2)) ≠
        capsuleFreeShearPower 1 (1 / 2) (volume.real shearBenchmarkBox) := by
  rw [viscousDissipationPrinted_shearVelocity, volume_real_shearBenchmarkBox,
    capsuleFreeShearPower_def]
  norm_num

/-- **Variational Interface Stokes Energy Rate Balance** (Section 4.2, lines 808–826). -/
theorem weak_stokes_energy_rate_balance {Γ : Type*} [MeasurableSpace Γ]
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : MeasurableSet Ω) (ν : Measure Γ)
    {μ p : EuclideanSpace ℝ (Fin 2) → ℝ}
    {v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {v_Γ f_Γ : Γ → EuclideanSpace ℝ (Fin 2)}
    {P_ext : (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) → ℝ}
    (hdiv : ∀ x ∈ Ω, spatialDiv v x = 0)
    (hmom : ∀ (w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
        (w_Γ : Γ → EuclideanSpace ℝ (Fin 2)),
      (∀ x ∈ Ω, w x = v x) → w_Γ = v_Γ →
        (∫ x in Ω, 2 * μ x * ⟪spatialSymmGrad v x, spatialSymmGrad w x⟫_ℝ) -
          (∫ x in Ω, p x * spatialDiv w x) + (∫ s, ⟪w_Γ s, f_Γ s⟫_ℝ ∂ν) = P_ext w) :
    P_ext v = viscousDissipationPhysical Ω μ v + membraneElasticPowerRate ν v_Γ f_Γ := by
  have htest := hmom v v_Γ (fun _ _ ↦ rfl) rfl
  have hpzero : ∫ x in Ω, p x * spatialDiv v x = 0 := by
    rw [setIntegral_congr_fun hΩ (fun x hx ↦ by simp [hdiv x hx] : EqOn _ 0 Ω)]; simp
  rw [hpzero, sub_zero] at htest
  rw [← htest, viscousDissipationPhysical_def, membraneElasticPowerRate_def]

/-- **Variational Excess External Power Identity** (Section 4.2, lines 821–826). -/
theorem weak_stokes_excess_power_balance {Γ : Type*} [MeasurableSpace Γ]
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : MeasurableSet Ω) (ν : Measure Γ)
    {μ p : EuclideanSpace ℝ (Fin 2) → ℝ} (μ_inf ω : ℝ)
    {v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {v_Γ f_Γ : Γ → EuclideanSpace ℝ (Fin 2)}
    {P_ext : (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) → ℝ}
    (hdiv : ∀ x ∈ Ω, spatialDiv v x = 0)
    (hmom : ∀ (w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
        (w_Γ : Γ → EuclideanSpace ℝ (Fin 2)),
      (∀ x ∈ Ω, w x = v x) → w_Γ = v_Γ →
        (∫ x in Ω, 2 * μ x * ⟪spatialSymmGrad v x, spatialSymmGrad w x⟫_ℝ) -
          (∫ x in Ω, p x * spatialDiv w x) + (∫ s, ⟪w_Γ s, f_Γ s⟫_ℝ ∂ν) = P_ext w) :
    P_ext v - capsuleFreeShearPower μ_inf ω (volume.real Ω) =
      excessExternalPower Ω ν μ μ_inf ω v v_Γ f_Γ ∧
      excessExternalPower Ω ν μ μ_inf ω v v_Γ f_Γ =
        excessViscousDissipation Ω μ μ_inf ω v + membraneElasticPowerRate ν v_Γ f_Γ := by
  have hbal := weak_stokes_energy_rate_balance hΩ ν hdiv hmom
  refine ⟨?_, excessExternalPower_def Ω ν μ μ_inf ω v v_Γ f_Γ⟩
  rw [hbal, excessExternalPower_def, excessViscousDissipation_def]; ring

/-- Elementwise HHO viscous bilinear form (`\label{eq:stokes.discrete}`, line 608). -/
noncomputable def hhoViscousBilinearSum {Cell U_h : Type*} (Th : Finset Cell)
    (cellSet : Cell → Set (EuclideanSpace ℝ (Fin 2))) (μ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (recGradSymm : Cell → U_h → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
    (s_T : Cell → U_h → U_h → ℝ) (u_h w_h : U_h) : ℝ :=
  ∑ T ∈ Th,
    ((∫ x in cellSet T, 2 * μ x * ⟪recGradSymm T u_h x, recGradSymm T w_h x⟫_ℝ) + s_T T u_h w_h)
theorem hhoViscousBilinearSum_def {Cell U_h : Type*} (Th : Finset Cell)
    (cellSet : Cell → Set (EuclideanSpace ℝ (Fin 2))) (μ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (recGradSymm : Cell → U_h → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
    (s_T : Cell → U_h → U_h → ℝ) (u_h w_h : U_h) :
    hhoViscousBilinearSum Th cellSet μ recGradSymm s_T u_h w_h =
      ∑ T ∈ Th, ((∫ x in cellSet T, 2 * μ x * ⟪recGradSymm T u_h x, recGradSymm T w_h x⟫_ℝ) +
        s_T T u_h w_h) := by rfl

/-- **Discrete HHO Energy Rate Balance** (`\label{eq:stokes.discrete}`, lines 616–619 & 802–828). -/
theorem hho_discrete_energy_rate_balance {Cell EdgeGamma U_h P_h : Type*}
    (Th : Finset Cell) (E_Gamma : Finset EdgeGamma)
    (cellSet : Cell → Set (EuclideanSpace ℝ (Fin 2))) (μ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (recGradSymm : Cell → U_h → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
    (s_T : Cell → U_h → U_h → ℝ) (b_h : U_h → P_h → ℝ)
    (edgePairing : EdgeGamma → U_h → ℝ) (P_ext_h : U_h → ℝ) (v_h : U_h) (p_h : P_h)
    (hs_nonneg : ∀ T ∈ Th, 0 ≤ s_T T v_h v_h) (hdiv_h : b_h v_h p_h = 0)
    (hmom_h : hhoViscousBilinearSum Th cellSet μ recGradSymm s_T v_h v_h +
        b_h v_h p_h + (∑ E ∈ E_Gamma, edgePairing E v_h) = P_ext_h v_h) :
    P_ext_h v_h =
        (∑ T ∈ Th, ∫ x in cellSet T, 2 * μ x * ⟪recGradSymm T v_h x, recGradSymm T v_h x⟫_ℝ) +
          (∑ T ∈ Th, s_T T v_h v_h) + (∑ E ∈ E_Gamma, edgePairing E v_h) ∧
      0 ≤ ∑ T ∈ Th, s_T T v_h v_h := by
  refine ⟨?_, Finset.sum_nonneg hs_nonneg⟩
  rw [← hmom_h, hdiv_h, add_zero, hhoViscousBilinearSum_def, Finset.sum_add_distrib]

/-- **Discrete HHO Excess External Power Identity**. -/
theorem hho_discrete_excess_power_balance {Cell EdgeGamma U_h P_h : Type*}
    (Th : Finset Cell) (E_Gamma : Finset EdgeGamma)
    (cellSet : Cell → Set (EuclideanSpace ℝ (Fin 2)))
    (μ : EuclideanSpace ℝ (Fin 2) → ℝ) (μ_inf ω areaΩ : ℝ)
    (recGradSymm : Cell → U_h → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
    (s_T : Cell → U_h → U_h → ℝ) (b_h : U_h → P_h → ℝ)
    (edgePairing : EdgeGamma → U_h → ℝ) (P_ext_h : U_h → ℝ) (v_h : U_h) (p_h : P_h)
    (hs_nonneg : ∀ T ∈ Th, 0 ≤ s_T T v_h v_h) (hdiv_h : b_h v_h p_h = 0)
    (hmom_h : hhoViscousBilinearSum Th cellSet μ recGradSymm s_T v_h v_h +
        b_h v_h p_h + (∑ E ∈ E_Gamma, edgePairing E v_h) = P_ext_h v_h) :
    P_ext_h v_h - capsuleFreeShearPower μ_inf ω areaΩ =
      (hhoViscousBilinearSum Th cellSet μ recGradSymm s_T v_h v_h -
          capsuleFreeShearPower μ_inf ω areaΩ) + (∑ E ∈ E_Gamma, edgePairing E v_h) := by
  have hbal := (hho_discrete_energy_rate_balance Th E_Gamma cellSet μ recGradSymm s_T b_h
    edgePairing P_ext_h v_h p_h hs_nonneg hdiv_h hmom_h).1
  rw [hbal, hhoViscousBilinearSum_def, Finset.sum_add_distrib]; ring

/-- Initial undeformed state (`f_Γ = 0`, uniform `μ`, `v = shearVelocity ω`) has zero excess
viscous dissipation (Section 4.2, line 832). -/
@[simp, grind =]
theorem excessViscousDissipation_shearVelocity (Ω : Set (EuclideanSpace ℝ (Fin 2))) (μ ω : ℝ) :
    excessViscousDissipation Ω (fun _ ↦ μ) μ ω (shearVelocity ω) = 0 := by
  rw [excessViscousDissipation_def, viscousDissipationPhysical_shearVelocity, sub_self]
@[simp, grind =]
theorem excessExternalPower_initial_undeformed {Γ : Type*} [MeasurableSpace Γ]
    (Ω : Set (EuclideanSpace ℝ (Fin 2))) (ν : Measure Γ) (μ ω : ℝ)
    (v_Γ : Γ → EuclideanSpace ℝ (Fin 2)) :
    excessExternalPower Ω ν (fun _ ↦ μ) μ ω (shearVelocity ω) v_Γ 0 = 0 := by
  rw [excessExternalPower_def, excessViscousDissipation_shearVelocity,
    membraneElasticPowerRate_zero_force, add_zero]

private lemma frobenius_inner_spatialSymmGrad_shear_add
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {x : EuclideanSpace ℝ (Fin 2)}
    (ω : ℝ) (hu : DifferentiableAt ℝ u x) :
    ⟪spatialSymmGrad (shearVelocity ω + u) x, spatialSymmGrad (shearVelocity ω + u) x⟫_ℝ =
      ω ^ 2 / 2 + ω * (spatialGradMatrix u x 0 1 + spatialGradMatrix u x 1 0) +
        ⟪spatialSymmGrad u x, spatialSymmGrad u x⟫_ℝ := by
  rw [spatialSymmGrad_add (differentiable_shearVelocity ω x) hu,
    Matrix.frobenius_real_inner_eq_sum_mul, Matrix.frobenius_real_inner_eq_sum_mul]
  simp only [Fin.sum_univ_two, Matrix.add_apply, spatialSymmGrad_shearVelocity, Fin.isValue,
    shearSymmGrad_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, spatialSymmGrad_apply, zero_add]
  ring

/-- **Orthogonal Decomposition of Viscous Dissipation (Helmholtz–Korteweg Minimum Dissipation)**:
for any measurable domain `Ω` of finite volume, uniform viscosity `μ`, and differentiable
perturbation `u` with integrable off-diagonal gradients of zero mean on `Ω`, physical viscous
dissipation splits orthogonally. -/
theorem viscousDissipationPhysical_shear_add_perturbation
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ_meas : MeasurableSet Ω) (hΩ_fin : volume Ω ≠ ⊤)
    (μ ω : ℝ) {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hu_diff : ∀ x ∈ Ω, DifferentiableAt ℝ u x)
    (hu_int01 : IntegrableOn (fun x ↦ spatialGradMatrix u x 0 1) Ω volume)
    (hu_int10 : IntegrableOn (fun x ↦ spatialGradMatrix u x 1 0) Ω volume)
    (hu_int_sq : IntegrableOn (fun x ↦ ⟪spatialSymmGrad u x, spatialSymmGrad u x⟫_ℝ) Ω volume)
    (hmean01 : ∫ x in Ω, spatialGradMatrix u x 0 1 = 0)
    (hmean10 : ∫ x in Ω, spatialGradMatrix u x 1 0 = 0) :
    viscousDissipationPhysical Ω (fun _ ↦ μ) (shearVelocity ω + u) =
      capsuleFreeShearPower μ ω (volume.real Ω) + viscousDissipationPhysical Ω (fun _ ↦ μ) u := by
  let f_const : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 2 * μ * (ω ^ 2 / 2)
  let f_cross : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun x ↦ 2 * μ * (ω * (spatialGradMatrix u x 0 1 + spatialGradMatrix u x 1 0))
  let f_sq : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun x ↦ 2 * μ * ⟪spatialSymmGrad u x, spatialSymmGrad u x⟫_ℝ
  have hconst_int : IntegrableOn f_const Ω volume := integrableOn_const hΩ_fin
  have hcross_int : IntegrableOn f_cross Ω volume :=
    ((hu_int01.add hu_int10).const_mul ω).const_mul (2 * μ)
  have hcongr : EqOn
      (fun x ↦ 2 * μ *
        ⟪spatialSymmGrad (shearVelocity ω + u) x, spatialSymmGrad (shearVelocity ω + u) x⟫_ℝ)
      (fun x ↦ (f_const + f_cross) x + f_sq x) Ω := fun x hx ↦ by
    dsimp only [Pi.add_apply, f_const, f_cross, f_sq]
    rw [frobenius_inner_spatialSymmGrad_shear_add ω (hu_diff x hx)]; ring
  rw [viscousDissipationPhysical_def, setIntegral_congr_fun hΩ_meas hcongr,
    integral_add (hconst_int.add hcross_int) (hu_int_sq.const_mul (2 * μ))]
  simp only [Pi.add_apply]
  rw [integral_add hconst_int hcross_int]
  have hcross_zero : ∫ x in Ω, f_cross x = 0 := by
    have hsum_zero : ∫ x in Ω, (spatialGradMatrix u x 0 1 + spatialGradMatrix u x 1 0) = 0 := by
      rw [integral_add hu_int01 hu_int10, hmean01, hmean10, add_zero]
    calc ∫ x in Ω, f_cross x
        = (2 * μ * ω) * ∫ x in Ω, (spatialGradMatrix u x 0 1 + spatialGradMatrix u x 1 0) := by
          dsimp only [f_cross]; simp_rw [← mul_assoc]; exact integral_const_mul (2 * μ * ω) _
      _ = 0 := by rw [hsum_zero, mul_zero]
  have hconst_eval : ∫ x in Ω, f_const x = capsuleFreeShearPower μ ω (volume.real Ω) := by
    dsimp only [f_const]; rw [setIntegral_const, smul_eq_mul, capsuleFreeShearPower_def]; ring
  rw [hcross_zero, add_zero, hconst_eval]; rfl

/-- **Enhanced Viscous Dissipation Theorem** (Section 4.2, line 831): for `0 ≤ μ`, excess viscous
dissipation is nonnegative and total dissipation is at least `capsuleFreeShearPower`. -/
theorem excessViscousDissipation_nonneg_of_zero_mean_grad
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ_meas : MeasurableSet Ω) (hΩ_fin : volume Ω ≠ ⊤)
    {μ : ℝ} (hμ : 0 ≤ μ) (ω : ℝ) {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hu_diff : ∀ x ∈ Ω, DifferentiableAt ℝ u x)
    (hu_int01 : IntegrableOn (fun x ↦ spatialGradMatrix u x 0 1) Ω volume)
    (hu_int10 : IntegrableOn (fun x ↦ spatialGradMatrix u x 1 0) Ω volume)
    (hu_int_sq : IntegrableOn (fun x ↦ ⟪spatialSymmGrad u x, spatialSymmGrad u x⟫_ℝ) Ω volume)
    (hmean01 : ∫ x in Ω, spatialGradMatrix u x 0 1 = 0)
    (hmean10 : ∫ x in Ω, spatialGradMatrix u x 1 0 = 0) :
    excessViscousDissipation Ω (fun _ ↦ μ) μ ω (shearVelocity ω + u) =
        viscousDissipationPhysical Ω (fun _ ↦ μ) u ∧
      0 ≤ excessViscousDissipation Ω (fun _ ↦ μ) μ ω (shearVelocity ω + u) ∧
      capsuleFreeShearPower μ ω (volume.real Ω) ≤
        viscousDissipationPhysical Ω (fun _ ↦ μ) (shearVelocity ω + u) := by
  have hsplit := viscousDissipationPhysical_shear_add_perturbation hΩ_meas hΩ_fin μ ω
    hu_diff hu_int01 hu_int10 hu_int_sq hmean01 hmean10
  have hexcess : excessViscousDissipation Ω (fun _ ↦ μ) μ ω (shearVelocity ω + u) =
      viscousDissipationPhysical Ω (fun _ ↦ μ) u := by
    rw [excessViscousDissipation_def, hsplit, add_sub_cancel_left]
  have hu_nonneg : 0 ≤ viscousDissipationPhysical Ω (fun _ ↦ μ) u := by
    rw [viscousDissipationPhysical_def]
    refine setIntegral_nonneg hΩ_meas fun x _ ↦ ?_
    have hnorm : 0 ≤ ⟪spatialSymmGrad u x, spatialSymmGrad u x⟫_ℝ := real_inner_self_nonneg
    positivity
  exact ⟨hexcess, hexcess ▸ hu_nonneg, by linarith⟩

/-- Intended-domain non-vacuity witness on `shearBenchmarkBox = [-10, 10]²`: `u(x, y) = (x, -y)`
is divergence-free, has zero-mean off-diagonal gradients, and yields strictly positive excess
viscous dissipation `1600 > 0` for `μ = 1`. -/
theorem exists_nontrivial_zero_mean_grad_perturbation_on_benchmarkBox :
    ∃ u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      (∀ x, DifferentiableAt ℝ u x) ∧ (∀ x, spatialDiv u x = 0) ∧
      IntegrableOn (fun x ↦ spatialGradMatrix u x 0 1) shearBenchmarkBox volume ∧
      IntegrableOn (fun x ↦ spatialGradMatrix u x 1 0) shearBenchmarkBox volume ∧
      IntegrableOn (fun x ↦ ⟪spatialSymmGrad u x, spatialSymmGrad u x⟫_ℝ) shearBenchmarkBox volume ∧
      (∫ x in shearBenchmarkBox, spatialGradMatrix u x 0 1) = 0 ∧
      (∫ x in shearBenchmarkBox, spatialGradMatrix u x 1 0) = 0 ∧
      0 < excessViscousDissipation shearBenchmarkBox (fun _ ↦ 1) 1 (1 / 2)
        (shearVelocity (1 / 2) + u) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, -1]]
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) A
  have hu_diff : ∀ x, DifferentiableAt ℝ L x := fun _ ↦ L.differentiableAt
  have hu_grad : ∀ x, spatialGradMatrix L x = A := fun x ↦ by
    rw [spatialGradMatrix_eq_deformationMatrix (hu_diff x)]
    exact Matrix.deformationMatrix_eq_of_hasFDerivAt L.hasFDerivAt
  have hu_symm : ∀ x, spatialSymmGrad L x = A := fun x ↦ by
    rw [spatialSymmGrad_def, hu_grad x]
    ext i j; fin_cases i <;> fin_cases j <;> simp [A] <;> norm_num
  have hu_sq : ∀ x, ⟪spatialSymmGrad L x, spatialSymmGrad L x⟫_ℝ = 2 := fun x ↦ by
    rw [hu_symm x, Matrix.frobenius_real_inner_eq_sum_mul, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [A]; norm_num
  have h01 : (fun x ↦ spatialGradMatrix L x 0 1) = fun _ ↦ 0 := by
    ext x; rw [congrFun (congrFun (hu_grad x) 0) 1]; rfl
  have h10 : (fun x ↦ spatialGradMatrix L x 1 0) = fun _ ↦ 0 := by
    ext x; rw [congrFun (congrFun (hu_grad x) 1) 0]; rfl
  have hint01 : IntegrableOn (fun x ↦ spatialGradMatrix L x 0 1) shearBenchmarkBox volume := by
    rw [h01]; exact integrableOn_const volume_shearBenchmarkBox_ne_top
  have hint10 : IntegrableOn (fun x ↦ spatialGradMatrix L x 1 0) shearBenchmarkBox volume := by
    rw [h10]; exact integrableOn_const volume_shearBenchmarkBox_ne_top
  have hint_sq : IntegrableOn (fun x ↦ ⟪spatialSymmGrad L x, spatialSymmGrad L x⟫_ℝ)
      shearBenchmarkBox volume := by
    rw [funext hu_sq]; exact integrableOn_const volume_shearBenchmarkBox_ne_top
  have hm01 : (∫ x in shearBenchmarkBox, spatialGradMatrix L x 0 1) = 0 := by rw [h01]; simp
  have hm10 : (∫ x in shearBenchmarkBox, spatialGradMatrix L x 1 0) = 0 := by rw [h10]; simp
  refine ⟨L, hu_diff, fun x ↦ by simp [spatialDiv_def, hu_grad x, A, Matrix.trace_fin_two],
    hint01, hint10, hint_sq, hm01, hm10, ?_⟩
  have hex := (excessViscousDissipation_nonneg_of_zero_mean_grad measurableSet_shearBenchmarkBox
    volume_shearBenchmarkBox_ne_top zero_le_one (1 / 2) (fun x _ ↦ hu_diff x)
    hint01 hint10 hint_sq hm01 hm10).1
  rw [hex, viscousDissipationPhysical_def]
  simp only [hu_sq, setIntegral_const, volume_real_shearBenchmarkBox, smul_eq_mul]; norm_num

end EnergyRateBalance

end Papers.arxiv_2610_18172
