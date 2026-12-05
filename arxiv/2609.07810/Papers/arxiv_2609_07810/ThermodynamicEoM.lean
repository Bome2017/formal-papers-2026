module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E Aydiner, "Equation of Motion for
   Thermodynamic Systems and Their Dynamical Equivalence with Mechanical and Electrical
   Systems", arXiv:2609.07810 (v1), https://arxiv.org/abs/2609.07810. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Derivation of the Thermodynamic Equation of Motion from the First Law

This module formalizes Section 2 of E Aydiner, *Equation of Motion for Thermodynamic Systems and
Their Dynamical Equivalence with Mechanical and Electrical Systems* (`arXiv:2609.07810v1`), under
standard Lean axioms. Starting from the differential first law `dU = T dS - p dV + \mu dN` for an
open thermodynamic state function `U(S, V, N)`, the three energy-transfer channels are expanded
near equilibrium in terms of a generalized transfer coordinate `\phi(t)` and combined into the
forced damped second-order thermodynamic equation of motion
`M \ddot{\phi} + R \dot{\phi} + K \phi = \mathcal{A}(t)`.

## Main declarations

- **First law & power balance**: `entropyChannelPower`, `pvChannelPower`, `particleChannelPower`,
  `firstLawPower`, `first_law_power_balance`, `first_law_sub_product_deriv`.
- **Entropy channel & thermodynamic inertia**: `entropyDeficit`, `thermoInertia`,
  `thermoKineticPower`, `thermoKineticEnergy`, `thermoInertia_pos`,
  `entropy_deficit_eq_half_mul_sq`, `entropy_deficit_nonneg`, `hasDerivAt_entropy_deficit`,
  `entropy_deficit_power`, `hasDerivAt_thermoKineticEnergy`.
- **Pressure-volume channel & restoring coefficient**: `pvDynamicPower`, `thermoRestoring`,
  `thermoPotentialPower`, `thermoPotentialEnergy`, `thermoRestoring_nonneg`,
  `thermoRestoring_pos`, `pv_work_split`, `pv_dynamic_power_of_linear_response`,
  `pv_dynamic_power_of_mode`, `hasDerivAt_thermoPotentialEnergy`.
- **Particle-transfer channel & effective resistance**: `thermoResistance`,
  `particleDissipationPower`, `particleEntropyProduction`, `thermoResistance_pos`,
  `particle_conservation_rate`, `chemical_potential_diff_of_onsager`, `particle_transfer_power_eq`,
  `particle_dissipation_nonneg`, `second_law_particle_entropy_production`.
- **Combined power balance & equation of motion**: `combinedDynPower`, `thermoAffinity`,
  `combinedDynPower_factor`, `combinedDynPower_of_channels`, `thermodynamic_equation_of_motion`,
  `combinedDynPower_eq_affinity_mul`, `thermodynamic_equation_of_motion_from_first_law`.

## Source correspondence

- `ata.tex`, Section 2 (, lines 225–1219):
  - Fundamental first law and power balance (`eq:fundamental_first_law`,
    `eq:fundamental_power_balance`, `eq:three_thermodynamic_channels`).
  - Subsection 2.1: extended irreversible thermodynamics entropy expansion and inertial coefficient
    `M = \alpha T` (`eq:EIT_entropy_expansion`–`eq:entropy_dynamic_power`).
  - Subsection 2.2: linear mechanical stability response and restoring coefficient
    `K = \Gamma_V \lambda_V^2` (`eq:pV_deviations`–`eq:UV_Kphi`).
  - Subsection 2.3: Onsager linear particle-transfer relation and effective resistance
    `R = T / L_N` (`eq:particle_conservation`–`eq:entropy_production_R`).
  - Subsection 2.4: combined dynamical power balance and generalized equation of motion
    (`eq:combined_dynamic_power`–`eq:final_MRK_equation`).

## Formalization Notes

- In `ata.tex`, equation `eq:entropy_dynamic_power` (line 461)
  writes `\dot{U}_S^{\mathrm{dyn}} = T \dot{S} = M \dot{\phi} \ddot{\phi}`, omitting the
  equilibrium reference rate and sign from the immediately preceding derivation
  `T \frac{d}{dt}(S_{\mathrm{eq}} - S) = M \dot{\phi} \ddot{\phi}` in `eq:M_power_final`
  (line 454) and `eq:three_mapping_M` (line 1028). Here `entropy_deficit_power` formalizes the
  derived identity `T \frac{d}{dt}(S_{\mathrm{eq}} - S) = M \dot{\phi} \ddot{\phi}`.
-/

@[expose] public section

namespace Papers.arxiv_2609_07810

/-! ### First Law & Total Power Balance -/

/-- Entropy contribution `T \dot{S}` to the rate of change of internal energy. -/
def entropyChannelPower (T S' : ℝ) : ℝ := T * S'

theorem entropyChannelPower_def (T S' : ℝ) :
    entropyChannelPower T S' = T * S' := rfl

@[simp, grind =]
theorem entropyChannelPower_apply (T S' : ℝ) :
    entropyChannelPower T S' = T * S' := rfl

/-- Pressure-volume contribution `-p \dot{V}` to the rate of change of internal energy. -/
def pvChannelPower (p V' : ℝ) : ℝ := -p * V'

theorem pvChannelPower_def (p V' : ℝ) :
    pvChannelPower p V' = -p * V' := rfl

@[simp, grind =]
theorem pvChannelPower_apply (p V' : ℝ) :
    pvChannelPower p V' = -p * V' := rfl

/-- Particle-transfer contribution `\mu \dot{N}` to the rate of change of internal energy. -/
def particleChannelPower (μ N' : ℝ) : ℝ := μ * N'

theorem particleChannelPower_def (μ N' : ℝ) :
    particleChannelPower μ N' = μ * N' := rfl

@[simp, grind =]
theorem particleChannelPower_apply (μ N' : ℝ) :
    particleChannelPower μ N' = μ * N' := rfl

/-- Total first-law internal-energy rate `\dot{U} = T \dot{S} - p \dot{V} + \mu \dot{N}`
decomposed into entropy, pressure-volume, and particle-transfer channels. -/
def firstLawPower (T p μ S' V' N' : ℝ) : ℝ :=
  entropyChannelPower T S' + pvChannelPower p V' + particleChannelPower μ N'

theorem firstLawPower_def (T p μ S' V' N' : ℝ) :
    firstLawPower T p μ S' V' N' =
      entropyChannelPower T S' + pvChannelPower p V' + particleChannelPower μ N' := rfl

@[simp, grind =]
theorem firstLawPower_apply (T p μ S' V' N' : ℝ) :
    firstLawPower T p μ S' V' N' = T * S' + -p * V' + μ * N' := rfl

/-- Evaluating the total differential of the state function `U(S, V, N)` along a differentiable
trajectory `(S(t), V(t), N(t))` yields the first-law power balance
`\dot{U} = T \dot{S} - p \dot{V} + \mu \dot{N}`. -/
theorem first_law_power_balance {U : ℝ × ℝ × ℝ → ℝ} {dU : (ℝ × ℝ × ℝ) →L[ℝ] ℝ}
    {S V N S' V' N' : ℝ → ℝ} {T p μ t : ℝ}
    (hU : HasFDerivAt U dU (S t, V t, N t))
    (hdU : ∀ dS dV dN, dU (dS, dV, dN) = T * dS - p * dV + μ * dN)
    (hS : HasDerivAt S (S' t) t) (hV : HasDerivAt V (V' t) t) (hN : HasDerivAt N (N' t) t) :
    HasDerivAt (fun τ ↦ U (S τ, V τ, N τ)) (firstLawPower T p μ (S' t) (V' t) (N' t)) t := by
  have hcomp := (hU.comp t (hS.prodMk (hV.prodMk hN))).hasDerivAt
  have heq : (dU.comp ((ContinuousLinearMap.toSpanSingleton ℝ (S' t)).prod
      ((ContinuousLinearMap.toSpanSingleton ℝ (V' t)).prod
        (ContinuousLinearMap.toSpanSingleton ℝ (N' t))))) 1 =
      firstLawPower T p μ (S' t) (V' t) (N' t) := by
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.toSpanSingleton_apply, one_smul, hdU, firstLawPower_apply]
    ring
  simpa only [Function.comp_def, heq] using hcomp

/-- Subtracting the Euler-like combination `T S - p V + \mu N` from the state function `U(S, V, N)`
along a differentiable trajectory leaves only `-(\dot{T} S - \dot{p} V + \dot{\mu} N)` in the time
derivative, showing why `\dot{T} S`, `-\dot{p} V`, and `\dot{\mu} N` cancel from `\dot{U}`. -/
theorem first_law_sub_product_deriv {U : ℝ × ℝ × ℝ → ℝ} {dU : (ℝ × ℝ × ℝ) →L[ℝ] ℝ}
    {S V N S' V' N' T_fn p_fn μ_fn T' p' μ' : ℝ → ℝ} {t : ℝ}
    (hU : HasFDerivAt U dU (S t, V t, N t))
    (hdU : ∀ dS dV dN, dU (dS, dV, dN) = T_fn t * dS - p_fn t * dV + μ_fn t * dN)
    (hT : HasDerivAt T_fn (T' t) t) (hp : HasDerivAt p_fn (p' t) t)
    (hμ : HasDerivAt μ_fn (μ' t) t) (hS : HasDerivAt S (S' t) t)
    (hV : HasDerivAt V (V' t) t) (hN : HasDerivAt N (N' t) t) :
    HasDerivAt (fun τ ↦ U (S τ, V τ, N τ) - (T_fn τ * S τ - p_fn τ * V τ + μ_fn τ * N τ))
      (-(T' t * S t - p' t * V t + μ' t * N t)) t := by
  have h1 := first_law_power_balance hU hdU hS hV hN
  have h2 := ((hT.mul hS).sub (hp.mul hV)).add (hμ.mul hN)
  have heq : firstLawPower (T_fn t) (p_fn t) (μ_fn t) (S' t) (V' t) (N' t) -
      (T' t * S t + T_fn t * S' t - (p' t * V t + p_fn t * V' t) +
        (μ' t * N t + μ_fn t * N' t)) =
      -(T' t * S t - p' t * V t + μ' t * N t) := by
    simp only [firstLawPower_apply]
    ring
  convert h1.sub h2 using 1
  exact heq.symm

/-! ### Subsection 2.1: Entropy Contribution & Thermodynamic Inertia `M` -/

/-- Nonequilibrium entropy deficit `\Delta S = S_{\mathrm{eq}} - S`. -/
def entropyDeficit (Seq S : ℝ) : ℝ := Seq - S

theorem entropyDeficit_def (Seq S : ℝ) :
    entropyDeficit Seq S = Seq - S := rfl

@[simp, grind =]
theorem entropyDeficit_apply (Seq S : ℝ) :
    entropyDeficit Seq S = Seq - S := rfl

/-- Effective thermodynamic inertial coefficient `M = \alpha T`. -/
def thermoInertia (α T : ℝ) : ℝ := α * T

theorem thermoInertia_def (α T : ℝ) :
    thermoInertia α T = α * T := rfl

@[simp, grind =]
theorem thermoInertia_apply (α T : ℝ) :
    thermoInertia α T = α * T := rfl

/-- Positivity of the thermodynamic inertial coefficient `M = \alpha T` for `\alpha > 0` and
`T > 0`. -/
theorem thermoInertia_pos {α T : ℝ} (hα : 0 < α) (hT : 0 < T) :
    0 < thermoInertia α T :=
  mul_pos hα hT

/-- Inertial dynamical power `M \dot{\phi} \ddot{\phi}` associated with the generalized flux
rate. -/
def thermoKineticPower (M φ' φ'' : ℝ) : ℝ := M * φ' * φ''

theorem thermoKineticPower_def (M φ' φ'' : ℝ) :
    thermoKineticPower M φ' φ'' = M * φ' * φ'' := rfl

@[simp, grind =]
theorem thermoKineticPower_apply (M φ' φ'' : ℝ) :
    thermoKineticPower M φ' φ'' = M * φ' * φ'' := rfl

/-- Inertial energy `\frac{1}{2} M \dot{\phi}^2` stored in the dynamical transport mode. -/
noncomputable def thermoKineticEnergy (M φ' : ℝ) : ℝ := (1 / 2 : ℝ) * M * φ' ^ 2

theorem thermoKineticEnergy_def (M φ' : ℝ) :
    thermoKineticEnergy M φ' = (1 / 2 : ℝ) * M * φ' ^ 2 := rfl

@[simp, grind =]
theorem thermoKineticEnergy_apply (M φ' : ℝ) :
    thermoKineticEnergy M φ' = (1 / 2 : ℝ) * M * φ' ^ 2 := rfl

/-- Under the extended irreversible thermodynamics expansion
`S(t) = S_{\mathrm{eq}}(t) - (\alpha / 2) \dot{\phi}(t)^2`, the entropy deficit equals
`(\alpha / 2) \dot{\phi}(t)^2`. -/
theorem entropy_deficit_eq_half_mul_sq {Seq S φ' : ℝ → ℝ} {α t : ℝ}
    (hS : S t = Seq t - (α / 2) * (φ' t) ^ 2) :
    entropyDeficit (Seq t) (S t) = (α / 2) * (φ' t) ^ 2 := by
  simp only [entropyDeficit_apply, hS]
  ring

/-- Nonnegativity of the nonequilibrium entropy deficit `\Delta S \ge 0` when `\alpha \ge 0`. -/
theorem entropy_deficit_nonneg {Seq S φ' : ℝ → ℝ} {α t : ℝ} (hα : 0 ≤ α)
    (hS : S t = Seq t - (α / 2) * (φ' t) ^ 2) :
    0 ≤ entropyDeficit (Seq t) (S t) := by
  rw [entropy_deficit_eq_half_mul_sq hS]
  positivity

/-- Differentiating `\Delta S(\tau) = S_{\mathrm{eq}}(\tau) - S(\tau) =
(\alpha / 2) \dot{\phi}(\tau)^2` with respect to time yields
`\dot{\Delta S}(t) = \alpha \dot{\phi}(t) \ddot{\phi}(t)`. -/
theorem hasDerivAt_entropy_deficit {Seq S φ' φ'' : ℝ → ℝ} {α t : ℝ}
    (hS : ∀ τ, S τ = Seq τ - (α / 2) * (φ' τ) ^ 2)
    (hφ' : HasDerivAt φ' (φ'' t) t) :
    HasDerivAt (fun τ ↦ Seq τ - S τ) (α * φ' t * φ'' t) t := by
  have hfun : (fun τ ↦ Seq τ - S τ) = fun τ ↦ (α / 2) * (φ' τ) ^ 2 := by
    ext τ
    rw [hS τ]
    ring
  rw [hfun]
  have hd : HasDerivAt (fun τ ↦ (α / 2) * (φ' τ) ^ 2)
      ((α / 2) * ((2 : ℕ) * (φ' t) ^ (2 - 1) * φ'' t)) t :=
    (hφ'.pow 2).const_mul (α / 2)
  have heq : (α / 2) * ((2 : ℕ) * (φ' t) ^ (2 - 1) * φ'' t) = α * φ' t * φ'' t := by
    norm_num
    ring
  rwa [heq] at hd

/-- Multiplying the entropy-deficit rate by temperature gives the inertial power
`T (\alpha \dot{\phi} \ddot{\phi}) = M \dot{\phi} \ddot{\phi}` with `M = \alpha T`. -/
theorem entropy_deficit_power (α T v a : ℝ) :
    T * (α * v * a) = thermoInertia α T * v * a := by
  simp only [thermoInertia_apply]
  ring

/-- The time derivative of the inertial energy `\frac{1}{2} M \dot{\phi}^2` is
`M \dot{\phi} \ddot{\phi}`. -/
theorem hasDerivAt_thermoKineticEnergy (M : ℝ) {φ' φ'' : ℝ → ℝ} {t : ℝ}
    (hφ' : HasDerivAt φ' (φ'' t) t) :
    HasDerivAt (fun τ ↦ thermoKineticEnergy M (φ' τ)) (M * φ' t * φ'' t) t := by
  have hd : HasDerivAt (fun τ ↦ ((1 / 2 : ℝ) * M) * (φ' τ) ^ 2)
      (((1 / 2 : ℝ) * M) * ((2 : ℕ) * (φ' t) ^ (2 - 1) * φ'' t)) t :=
    (hφ'.pow 2).const_mul ((1 / 2 : ℝ) * M)
  have heq : ((1 / 2 : ℝ) * M) * ((2 : ℕ) * (φ' t) ^ (2 - 1) * φ'' t) =
      M * φ' t * φ'' t := by
    norm_num
    ring
  simpa only [thermoKineticEnergy_apply, heq] using hd

/-! ### Subsection 2.2: Pressure-Volume Contribution & Restoring Coefficient `K` -/

/-- Dynamical pressure-volume power `\dot{U}_V^{\mathrm{dyn}} = -\delta p\,\dot{V}` generated by
the pressure deviation `\delta p = p - p_0`. -/
def pvDynamicPower (δp V' : ℝ) : ℝ := -δp * V'

theorem pvDynamicPower_def (δp V' : ℝ) :
    pvDynamicPower δp V' = -δp * V' := rfl

@[simp, grind =]
theorem pvDynamicPower_apply (δp V' : ℝ) :
    pvDynamicPower δp V' = -δp * V' := rfl

/-- Effective thermodynamic restoring coefficient `K = \Gamma_V \lambda_V^2`. -/
def thermoRestoring (ΓV lamV : ℝ) : ℝ := ΓV * lamV ^ 2

theorem thermoRestoring_def (ΓV lamV : ℝ) :
    thermoRestoring ΓV lamV = ΓV * lamV ^ 2 := rfl

@[simp, grind =]
theorem thermoRestoring_apply (ΓV lamV : ℝ) :
    thermoRestoring ΓV lamV = ΓV * lamV ^ 2 := rfl

/-- Nonnegativity of `K = \Gamma_V \lambda_V^2` under mechanical stability `\Gamma_V \ge 0`. -/
theorem thermoRestoring_nonneg {ΓV : ℝ} (hΓ : 0 ≤ ΓV) (lamV : ℝ) :
    0 ≤ thermoRestoring ΓV lamV := by
  simp only [thermoRestoring_apply]
  positivity

/-- Strict positivity of `K = \Gamma_V \lambda_V^2` for `\Gamma_V > 0` and `\lambda_V \ne 0`. -/
theorem thermoRestoring_pos {ΓV lamV : ℝ} (hΓ : 0 < ΓV) (hlam : lamV ≠ 0) :
    0 < thermoRestoring ΓV lamV := by
  simp only [thermoRestoring_apply]
  exact mul_pos hΓ (sq_pos_of_ne_zero hlam)

/-- Restoring dynamical power `K \phi \dot{\phi}` in the pressure-volume channel. -/
def thermoPotentialPower (K φ φ' : ℝ) : ℝ := K * φ * φ'

theorem thermoPotentialPower_def (K φ φ' : ℝ) :
    thermoPotentialPower K φ φ' = K * φ * φ' := rfl

@[simp, grind =]
theorem thermoPotentialPower_apply (K φ φ' : ℝ) :
    thermoPotentialPower K φ φ' = K * φ * φ' := rfl

/-- Reversible potential energy `\frac{1}{2} K \phi^2` stored in the pressure-volume mode. -/
noncomputable def thermoPotentialEnergy (K φ : ℝ) : ℝ := (1 / 2 : ℝ) * K * φ ^ 2

theorem thermoPotentialEnergy_def (K φ : ℝ) :
    thermoPotentialEnergy K φ = (1 / 2 : ℝ) * K * φ ^ 2 := rfl

@[simp, grind =]
theorem thermoPotentialEnergy_apply (K φ : ℝ) :
    thermoPotentialEnergy K φ = (1 / 2 : ℝ) * K * φ ^ 2 := rfl

/-- Separation of total pressure-volume work rate `(p_0 + \delta p)\dot{V}` into background and
dynamical parts. -/
theorem pv_work_split (p₀ δp V' : ℝ) :
    (p₀ + δp) * V' = p₀ * V' + δp * V' := by
  ring

/-- Linear pressure response `\delta p = -\Gamma_V \delta V` transforms the dynamical
pressure-volume power into `\Gamma_V \delta V\,\dot{V}`. -/
theorem pv_dynamic_power_of_linear_response {ΓV δp δV V' : ℝ} (hδp : δp = -ΓV * δV) :
    pvDynamicPower δp V' = ΓV * δV * V' := by
  simp only [pvDynamicPower_apply, hδp]
  ring

/-- Parametrizing the volume displacement by `\delta V = \lambda_V \phi` and
`\dot{V} = \lambda_V \dot{\phi}` gives `\dot{U}_V^{\mathrm{dyn}} = K \phi \dot{\phi}` with
`K = \Gamma_V \lambda_V^2`. -/
theorem pv_dynamic_power_of_mode {ΓV lamV δp δV V' φ φ' : ℝ}
    (hδV : δV = lamV * φ) (hV' : V' = lamV * φ') (hδp : δp = -ΓV * δV) :
    pvDynamicPower δp V' = thermoRestoring ΓV lamV * φ * φ' := by
  simp only [pvDynamicPower_apply, thermoRestoring_apply, hδp, hδV, hV']
  ring

/-- The time derivative of the reversible potential energy `\frac{1}{2} K \phi^2` is
`K \phi \dot{\phi}`. -/
theorem hasDerivAt_thermoPotentialEnergy (K : ℝ) {φ φ' : ℝ → ℝ} {t : ℝ}
    (hφ : HasDerivAt φ (φ' t) t) :
    HasDerivAt (fun τ ↦ thermoPotentialEnergy K (φ τ)) (K * φ t * φ' t) t := by
  have hd : HasDerivAt (fun τ ↦ ((1 / 2 : ℝ) * K) * (φ τ) ^ 2)
      (((1 / 2 : ℝ) * K) * ((2 : ℕ) * (φ t) ^ (2 - 1) * φ' t)) t :=
    (hφ.pow 2).const_mul ((1 / 2 : ℝ) * K)
  have heq : ((1 / 2 : ℝ) * K) * ((2 : ℕ) * (φ t) ^ (2 - 1) * φ' t) =
      K * φ t * φ' t := by
    norm_num
    ring
  simpa only [thermoPotentialEnergy_apply, heq] using hd

/-! ### Subsection 2.3: Particle-Transfer Contribution & Effective Resistance `R` -/

/-- Effective thermodynamic resistance `R = T / L_N` of the particle-transfer channel. -/
noncomputable def thermoResistance (T LN : ℝ) : ℝ := T / LN

theorem thermoResistance_def (T LN : ℝ) :
    thermoResistance T LN = T / LN := rfl

@[simp, grind =]
theorem thermoResistance_apply (T LN : ℝ) :
    thermoResistance T LN = T / LN := rfl

/-- Strict positivity of `R = T / L_N` for `T > 0` and `L_N > 0`. -/
theorem thermoResistance_pos {T LN : ℝ} (hT : 0 < T) (hLN : 0 < LN) :
    0 < thermoResistance T LN :=
  div_pos hT hLN

/-- Irreversible particle-transfer dissipation power `R \dot{\phi}^2`. -/
def particleDissipationPower (R φ' : ℝ) : ℝ := R * φ' ^ 2

theorem particleDissipationPower_def (R φ' : ℝ) :
    particleDissipationPower R φ' = R * φ' ^ 2 := rfl

@[simp, grind =]
theorem particleDissipationPower_apply (R φ' : ℝ) :
    particleDissipationPower R φ' = R * φ' ^ 2 := rfl

/-- Entropy production rate `\dot{S}_i^{(N)} = (\Delta\mu / T) \dot{\phi}` due to particle
exchange between two subsystems at temperature `T`. -/
noncomputable def particleEntropyProduction (Δμ T φ' : ℝ) : ℝ := (Δμ / T) * φ'

theorem particleEntropyProduction_def (Δμ T φ' : ℝ) :
    particleEntropyProduction Δμ T φ' = (Δμ / T) * φ' := rfl

@[simp, grind =]
theorem particleEntropyProduction_apply (Δμ T φ' : ℝ) :
    particleEntropyProduction Δμ T φ' = (Δμ / T) * φ' := rfl

/-- Particle number conservation `\dot{N}_1 + \dot{N}_2 = 0` with `\dot{\phi} = \dot{N}_2`
implies `\dot{\phi} = -\dot{N}_1`. -/
theorem particle_conservation_rate {N₁' N₂' φ' : ℝ}
    (hcons : N₁' + N₂' = 0) (hφ' : φ' = N₂') :
    φ' = -N₁' := by
  linarith

/-- Inverting Onsager's linear constitutive law `\dot{\phi} = L_N (\Delta\mu / T)` expresses the
chemical-potential difference as `\Delta\mu = R \dot{\phi}` with `R = T / L_N`. -/
theorem chemical_potential_diff_of_onsager {T LN Δμ φ' : ℝ}
    (hT : T ≠ 0) (hLN : LN ≠ 0) (hons : φ' = LN * (Δμ / T)) :
    Δμ = thermoResistance T LN * φ' := by
  simp only [thermoResistance_apply, hons]
  field_simp

/-- Substituting `\Delta\mu = R \dot{\phi}` into `\dot{U}_N^{\mathrm{dyn}} = \Delta\mu\,\dot{\phi}`
yields `\dot{U}_N^{\mathrm{dyn}} = R \dot{\phi}^2`. -/
theorem particle_transfer_power_eq {T LN Δμ φ' : ℝ}
    (hT : T ≠ 0) (hLN : LN ≠ 0) (hons : φ' = LN * (Δμ / T)) :
    Δμ * φ' = thermoResistance T LN * φ' ^ 2 := by
  have hdμ := chemical_potential_diff_of_onsager hT hLN hons
  calc
    Δμ * φ' = (thermoResistance T LN * φ') * φ' := by rw [hdμ]
    _ = thermoResistance T LN * φ' ^ 2 := by ring

/-- Nonnegativity of the particle-transfer dissipation rate `R \dot{\phi}^2 \ge 0` for `T > 0`
and `L_N > 0`. -/
theorem particle_dissipation_nonneg {T LN : ℝ} (hT : 0 < T) (hLN : 0 < LN) (φ' : ℝ) :
    0 ≤ thermoResistance T LN * φ' ^ 2 := by
  have hR : 0 ≤ thermoResistance T LN := le_of_lt (thermoResistance_pos hT hLN)
  positivity

/-- Entropy production consistency with the second law:
`T \dot{S}_i^{(N)} = \Delta\mu\,\dot{\phi} = R \dot{\phi}^2`. -/
theorem second_law_particle_entropy_production {T LN Δμ φ' : ℝ}
    (hT : T ≠ 0) (hLN : LN ≠ 0) (hons : φ' = LN * (Δμ / T)) :
    T * particleEntropyProduction Δμ T φ' = thermoResistance T LN * φ' ^ 2 := by
  have h1 : T * particleEntropyProduction Δμ T φ' = Δμ * φ' := by
    simp only [particleEntropyProduction_apply]
    field_simp
  rw [h1, particle_transfer_power_eq hT hLN hons]

/-! ### Subsection 2.4: Combined Dynamical Energy Balance & Thermodynamic Equation of Motion -/

/-- Total dynamical power `M \dot{\phi} \ddot{\phi} + R \dot{\phi}^2 + K \phi \dot{\phi}`
combining inertial, dissipative, and restoring channels. -/
def combinedDynPower (M R K φ φ' φ'' : ℝ) : ℝ :=
  M * φ' * φ'' + R * φ' ^ 2 + K * φ * φ'

theorem combinedDynPower_def (M R K φ φ' φ'' : ℝ) :
    combinedDynPower M R K φ φ' φ'' = M * φ' * φ'' + R * φ' ^ 2 + K * φ * φ' := rfl

@[simp, grind =]
theorem combinedDynPower_apply (M R K φ φ' φ'' : ℝ) :
    combinedDynPower M R K φ φ' φ'' = M * φ' * φ'' + R * φ' ^ 2 + K * φ * φ' := rfl

/-- Generalized thermodynamic driving affinity
`\mathcal{A} = \dot{U}_{\mathrm{dyn}} / \dot{\phi}`. -/
noncomputable def thermoAffinity (Udyn' φ' : ℝ) : ℝ := Udyn' / φ'

theorem thermoAffinity_def (Udyn' φ' : ℝ) :
    thermoAffinity Udyn' φ' = Udyn' / φ' := rfl

@[simp, grind =]
theorem thermoAffinity_apply (Udyn' φ' : ℝ) :
    thermoAffinity Udyn' φ' = Udyn' / φ' := rfl

/-- Factoring out the common generalized flux `\dot{\phi}` from the combined dynamical power. -/
theorem combinedDynPower_factor (M R K φ φ' φ'' : ℝ) :
    combinedDynPower M R K φ φ' φ'' = φ' * (M * φ'' + R * φ' + K * φ) := by
  simp only [combinedDynPower_apply]
  ring

/-- Summing the entropy-deficit inertial power, Onsager particle-transfer power, and linear
pressure-volume restoring power yields `combinedDynPower M R K \phi \dot{\phi} \ddot{\phi}`. -/
theorem combinedDynPower_of_channels {α T LN ΓV lamV δp δV V' Δμ φ φ' φ'' : ℝ}
    (hT : T ≠ 0) (hLN : LN ≠ 0)
    (hδV : δV = lamV * φ) (hV' : V' = lamV * φ') (hδp : δp = -ΓV * δV)
    (hons : φ' = LN * (Δμ / T)) :
    T * (α * φ' * φ'') + Δμ * φ' + pvDynamicPower δp V' =
      combinedDynPower (thermoInertia α T) (thermoResistance T LN)
        (thermoRestoring ΓV lamV) φ φ' φ'' := by
  rw [entropy_deficit_power, particle_transfer_power_eq hT hLN hons,
    pv_dynamic_power_of_mode hδV hV' hδp]
  simp only [combinedDynPower_apply]

/-- Dividing the combined dynamical power balance `\dot{U}_{\mathrm{dyn}} = \dot{\phi}
(M \ddot{\phi} + R \dot{\phi} + K \phi)` by `\dot{\phi} \ne 0` yields the thermodynamic equation
of motion `M \ddot{\phi} + R \dot{\phi} + K \phi = \mathcal{A}`. -/
theorem thermodynamic_equation_of_motion {M R K φ φ' φ'' Udyn' : ℝ}
    (hφ' : φ' ≠ 0) (hUdyn : Udyn' = combinedDynPower M R K φ φ' φ'') :
    M * φ'' + R * φ' + K * φ = thermoAffinity Udyn' φ' := by
  simp only [thermoAffinity_apply, hUdyn, combinedDynPower_factor]
  field_simp

/-- Multiplying the thermodynamic equation of motion by `\dot{\phi}` recovers the combined
dynamical power balance (including at `\dot{\phi} = 0`). -/
theorem combinedDynPower_eq_affinity_mul {M R K φ φ' φ'' A : ℝ}
    (heom : M * φ'' + R * φ' + K * φ = A) :
    combinedDynPower M R K φ φ' φ'' = A * φ' := by
  rw [combinedDynPower_factor, heom, mul_comm]

/-- End-to-end derivation of the thermodynamic equation of motion along differentiable trajectories
`(φ, S, Seq, V, p, μ₁, μ₂)`: combining the extended-irreversible-thermodynamics entropy deficit,
linear pressure-volume restoring response, and Onsager particle-transfer law yields
`M \ddot{\phi}(t) + R \dot{\phi}(t) + K \phi(t) = \mathcal{A}(t)` whenever `\dot{\phi}(t) \ne 0`. -/
theorem thermodynamic_equation_of_motion_from_first_law
    {α T ΓV lamV LN V₀ p₀ t dΔS' : ℝ}
    {φ φ' φ'' S Seq V V' p μ₁ μ₂ Udyn' : ℝ → ℝ}
    (hT : T ≠ 0) (hLN : LN ≠ 0) (hφ'_ne : φ' t ≠ 0)
    (hφ : HasDerivAt φ (φ' t) t) (hφ' : HasDerivAt φ' (φ'' t) t)
    (hS_eit : ∀ τ, S τ = Seq τ - (α / 2) * (φ' τ) ^ 2)
    (hdΔS : HasDerivAt (fun τ ↦ Seq τ - S τ) dΔS' t)
    (hV_mode : ∀ τ, V τ - V₀ = lamV * φ τ)
    (hV : HasDerivAt V (V' t) t)
    (hp_resp : p t - p₀ = -ΓV * (V t - V₀))
    (hN_ons : φ' t = LN * ((μ₁ t - μ₂ t) / T))
    (hUdyn : Udyn' t = T * dΔS' + pvDynamicPower (p t - p₀) (V' t) + (μ₁ t - μ₂ t) * φ' t) :
    thermoInertia α T * φ'' t + thermoResistance T LN * φ' t +
        thermoRestoring ΓV lamV * φ t =
      thermoAffinity (Udyn' t) (φ' t) := by
  have hdΔS_eq : dΔS' = α * φ' t * φ'' t :=
    hdΔS.unique (hasDerivAt_entropy_deficit hS_eit hφ')
  have hV_sub : HasDerivAt (fun τ ↦ V τ - V₀) (V' t) t := by
    simpa using hV.sub_const V₀
  have hV_lin : HasDerivAt (fun τ ↦ V τ - V₀) (lamV * φ' t) t := by
    have hfun : (fun τ ↦ V τ - V₀) = fun τ ↦ lamV * φ τ := funext hV_mode
    rw [hfun]
    exact hφ.const_mul lamV
  have hV'_eq : V' t = lamV * φ' t := hV_sub.unique hV_lin
  have hchan := combinedDynPower_of_channels (α := α) (φ'' := φ'' t)
    hT hLN (hV_mode t) hV'_eq hp_resp hN_ons
  have hcomb : Udyn' t =
      combinedDynPower (thermoInertia α T) (thermoResistance T LN)
        (thermoRestoring ΓV lamV) (φ t) (φ' t) (φ'' t) := by
    rw [hUdyn, hdΔS_eq]
    linarith
  exact thermodynamic_equation_of_motion hφ'_ne hcomb

end Papers.arxiv_2609_07810
