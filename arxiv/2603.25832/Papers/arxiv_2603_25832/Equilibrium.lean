module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasily Ilin, Jingwei Hu, "A Neural
   Score-Based Particle Method for the Vlasov-Maxwell-Landau System", arXiv:2603.25832 (v1),
   https://arxiv.org/abs/2603.25832v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_25832.MaxwellianVML

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.Compact

/-!
# Global Steady-State Uniqueness for the VML and VPL Systems

Characterization of global steady-state solutions to the three-dimensional
Vlasov--Maxwell--Landau (VML) and electrostatic Vlasov--Poisson--Landau (VPL) systems on
$\mathbb{T}^3 \times \mathbb{R}^3$ (`UnitAddTorus (Fin 3) × EuclideanSpace ℝ (Fin 3)`):

1. **Equilibrium parameter formulas**: spatial mean equilibrium magnetic field $B_\infty$ and
   equilibrium temperature $T_\infty$ for the VML system (`vmlEquilibriumB`,
   `vmlEquilibriumTemp`), bulk drift velocity $u_\infty$ and equilibrium temperature $T_\infty$
   for the VPL system (`vplEquilibriumDrift`, `vplEquilibriumTemp`), and positivity of $T_\infty$
   from initial data via Jensen's inequality (`norm_vmlEquilibriumB_sq_le`,
   `vmlEquilibriumTemp_pos`).
2. **Global steady-state uniqueness for the VML system (`thm:equilibrium`)**: starting from the
   local Maxwellian force-balance characterization (`vml_steady_local_maxwellian_uniform`),
   Ampère's law forces $u_\infty = 0$ (Step 4), the periodic Poisson--Boltzmann maximum principle
   forces $\rho(x) \equiv \rho_{\mathrm{ion}}$ and $E(x) \equiv 0$ (Step 5), divergence-curl
   harmonicity forces $B(x) \equiv B_\infty$ (Step 6), and conservation of spatial mean magnetic
   field and total energy uniquely determine $B_\infty$ and $T_\infty > 0$ (Step 7,
   `vml_global_steady_state`).
3. **Global steady-state uniqueness for the VPL system (`thm:equilibrium_vpl`)**: in the
   electrostatic setting ($B = 0$), the Poisson--Boltzmann maximum principle still forces
   $\rho(x) \equiv \rho_{\mathrm{ion}}$ and $E(x) \equiv 0$, while Galilean momentum and energy
   conservation determine $u_\infty$ and $T_\infty > 0$ (`vpl_global_steady_state`).
4. **Converse and intended-domain non-vacuity witnesses**: every spatially uniform zero-drift
   Maxwellian with constant magnetic field $B_\infty \in \mathbb{R}^3$ solves the steady VML
   system (`isSteadyVMLSolution_globalMaxwellian`), and every spatially uniform drifting
   Maxwellian with drift $u_\infty \in \mathbb{R}^3$ solves the steady VPL system
   (`isSteadyVPLSolution_driftingMaxwellian`).

## Main declarations

- **Equilibrium parameters**: `vmlEquilibriumB`, `vmlEquilibriumB_def`, `vmlEquilibriumB_eq`,
  `vmlEquilibriumB_const`, `vmlEquilibriumTemp`, `vmlEquilibriumTemp_def`,
  `vmlEquilibriumTemp_eq`, `vmlEquilibriumTemp_maxwellian3D`, `vplEquilibriumDrift`,
  `vplEquilibriumDrift_def`, `vplEquilibriumDrift_eq`, `vplEquilibriumDrift_maxwellian3D`,
  `vplEquilibriumTemp`, `vplEquilibriumTemp_def`, `vplEquilibriumTemp_eq`,
  `vplEquilibriumTemp_maxwellian3D`, `norm_vmlEquilibriumB_sq_le`, `vmlEquilibriumTemp_pos`.
- **Global steady-state theorems**: `vml_global_steady_state`, `vpl_global_steady_state`.
- **Converse steady-state witnesses**: `isSteadyVMLSolution_globalMaxwellian`,
  `isSteadyVPLSolution_driftingMaxwellian`.

## Source correspondence

- Reference: V. Ilin and J. Hu, `arXiv:2603.25832v1`, `sections/background-method.tex` and
  `sections/appendix-proofs.tex`.
- `\eqref{eq:equilibrium}`, `\eqref{eq:T_infty_statement}`, `\eqref{eq:B_conservation}`,
  `\eqref{eq:T_infty}`: `vmlEquilibriumB`, `vmlEquilibriumTemp`, `norm_vmlEquilibriumB_sq_le`,
  `vmlEquilibriumTemp_pos`.
- `\label{thm:equilibrium}` (Steps 4--7): `vml_global_steady_state`,
  `isSteadyVMLSolution_globalMaxwellian`.
- `\eqref{eq:equilibrium_vpl}`, `\eqref{eq:u_T_vpl_statement}`: `vplEquilibriumDrift`,
  `vplEquilibriumTemp`.
- `\label{thm:equilibrium_vpl}`: `vpl_global_steady_state`,
  `isSteadyVPLSolution_driftingMaxwellian`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory
open scoped RealInnerProductSpace

namespace Papers.arxiv_2603_25832

/-! ### Section 1: Equilibrium Parameter Formulas and Jensen Positivity Bound -/

section EquilibriumFormulas

/-- Spatial mean equilibrium magnetic field
$B_\infty = \frac{1}{|\mathbb{T}^3|} \int_{\mathbb{T}^3} B_{\mathrm{init}}(x)\,dx$
for the Vlasov--Maxwell--Landau system (`\eqref{eq:equilibrium}`). -/
noncomputable def vmlEquilibriumB
    (B_init : UnitAddTorus (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  (MeasureTheory.volume.real (Set.univ : Set (UnitAddTorus (Fin 3))))⁻¹ •
    ∫ x : UnitAddTorus (Fin 3), B_init x

/-- Definitional unfolding of `vmlEquilibriumB`. -/
lemma vmlEquilibriumB_def (B_init : UnitAddTorus (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    vmlEquilibriumB B_init =
      (MeasureTheory.volume.real (Set.univ : Set (UnitAddTorus (Fin 3))))⁻¹ •
        ∫ x : UnitAddTorus (Fin 3), B_init x := rfl

/-- Simplified formula for `vmlEquilibriumB` on the unit 3-torus $|\mathbb{T}^3| = 1$. -/
lemma vmlEquilibriumB_eq (B_init : UnitAddTorus (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    vmlEquilibriumB B_init = ∫ x : UnitAddTorus (Fin 3), B_init x := by
  rw [vmlEquilibriumB_def, volume_real_unitAddTorus_three, inv_one, one_smul]

/-- Equilibrium magnetic field of a spatially uniform magnetic field $B_0$ equals $B_0$. -/
lemma vmlEquilibriumB_const (B₀ : EuclideanSpace ℝ (Fin 3)) :
    vmlEquilibriumB (fun _ : UnitAddTorus (Fin 3) ↦ B₀) = B₀ := by
  rw [vmlEquilibriumB_eq, integral_const, volume_real_unitAddTorus_three, one_smul]

/-- Equilibrium temperature
$T_\infty = \frac{2}{3\,\rho_{\mathrm{ion}}\,|\mathbb{T}^3|}
  \left(\mathcal{E}_0 - \frac{\|B_\infty\|^2}{2} |\mathbb{T}^3|\right)$
for the Vlasov--Maxwell--Landau system (`\eqref{eq:T_infty_statement}`). -/
noncomputable def vmlEquilibriumTemp (ρ_ion : ℝ)
    (f_init : UnitAddTorus (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (E_init B_init : UnitAddTorus (Fin 3) → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (2 / (3 * ρ_ion * MeasureTheory.volume.real (Set.univ : Set (UnitAddTorus (Fin 3))))) *
    (vmlTotalEnergy f_init E_init B_init -
      (‖vmlEquilibriumB B_init‖ ^ 2 / 2) *
        MeasureTheory.volume.real (Set.univ : Set (UnitAddTorus (Fin 3))))

/-- Definitional unfolding of `vmlEquilibriumTemp`. -/
lemma vmlEquilibriumTemp_def (ρ_ion : ℝ)
    (f_init : UnitAddTorus (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (E_init B_init : UnitAddTorus (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    vmlEquilibriumTemp ρ_ion f_init E_init B_init =
      (2 / (3 * ρ_ion * MeasureTheory.volume.real (Set.univ : Set (UnitAddTorus (Fin 3))))) *
        (vmlTotalEnergy f_init E_init B_init -
          (‖vmlEquilibriumB B_init‖ ^ 2 / 2) *
            MeasureTheory.volume.real (Set.univ : Set (UnitAddTorus (Fin 3)))) := rfl

/-- Simplified formula for `vmlEquilibriumTemp` on the unit 3-torus $|\mathbb{T}^3| = 1$. -/
lemma vmlEquilibriumTemp_eq (ρ_ion : ℝ)
    (f_init : UnitAddTorus (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (E_init B_init : UnitAddTorus (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    vmlEquilibriumTemp ρ_ion f_init E_init B_init =
      (2 / (3 * ρ_ion)) *
        (vmlTotalEnergy f_init E_init B_init - ‖vmlEquilibriumB B_init‖ ^ 2 / 2) := by
  rw [vmlEquilibriumTemp_def, volume_real_unitAddTorus_three, mul_one, mul_one]

/-- Evaluation of `vmlEquilibriumTemp` on a uniform zero-drift Maxwellian state. -/
lemma vmlEquilibriumTemp_maxwellian3D {ρ_ion T : ℝ} (hρ : ρ_ion ≠ 0) (hT : 0 < T)
    (B₀ : EuclideanSpace ℝ (Fin 3)) :
    vmlEquilibriumTemp ρ_ion (fun _ v ↦ maxwellian3D ρ_ion 0 T v) (fun _ ↦ 0) (fun _ ↦ B₀) =
      T := by
  rw [vmlEquilibriumTemp_eq, vmlTotalEnergy_def, kineticEnergy_maxwellian3D ρ_ion 0 hT,
    vmlEquilibriumB_const]
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add,
    integral_const, volume_real_unitAddTorus_three, one_smul]
  field_simp [hρ]
  ring

/-- Equilibrium bulk drift velocity
$u_\infty = \frac{1}{\rho_{\mathrm{ion}}\,|\mathbb{T}^3|}
  \iint_{\mathbb{T}^3 \times \mathbb{R}^3} v\,f_{\mathrm{init}}(x, v)\,dv\,dx$
for the electrostatic Vlasov--Poisson--Landau system (`\eqref{eq:u_T_vpl_statement}`). -/
noncomputable def vplEquilibriumDrift (ρ_ion : ℝ)
    (f_init : UnitAddTorus (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  (ρ_ion * MeasureTheory.volume.real (Set.univ : Set (UnitAddTorus (Fin 3))))⁻¹ •
    ∫ x : UnitAddTorus (Fin 3), macroCurrent f_init x

/-- Definitional unfolding of `vplEquilibriumDrift`. -/
lemma vplEquilibriumDrift_def (ρ_ion : ℝ)
    (f_init : UnitAddTorus (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ) :
    vplEquilibriumDrift ρ_ion f_init =
      (ρ_ion * MeasureTheory.volume.real (Set.univ : Set (UnitAddTorus (Fin 3))))⁻¹ •
        ∫ x : UnitAddTorus (Fin 3), macroCurrent f_init x := rfl

/-- Simplified formula for `vplEquilibriumDrift` on the unit 3-torus $|\mathbb{T}^3| = 1$. -/
lemma vplEquilibriumDrift_eq (ρ_ion : ℝ)
    (f_init : UnitAddTorus (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ) :
    vplEquilibriumDrift ρ_ion f_init =
      ρ_ion⁻¹ • ∫ x : UnitAddTorus (Fin 3), macroCurrent f_init x := by
  rw [vplEquilibriumDrift_def, volume_real_unitAddTorus_three, mul_one]

/-- Evaluation of `vplEquilibriumDrift` on a uniform drifting Maxwellian state. -/
lemma vplEquilibriumDrift_maxwellian3D {ρ_ion T : ℝ} (hρ : ρ_ion ≠ 0) (hT : 0 < T)
    (u₀ : EuclideanSpace ℝ (Fin 3)) :
    vplEquilibriumDrift ρ_ion (fun _ v ↦ maxwellian3D ρ_ion u₀ T v) = u₀ := by
  rw [vplEquilibriumDrift_eq]
  simp only [macroCurrent_def, integral_smul_maxwellian3D ρ_ion u₀ hT, integral_const,
    volume_real_unitAddTorus_three]
  rw [one_smul, smul_smul, inv_mul_cancel₀ hρ, one_smul]

/-- Equilibrium temperature
$T_\infty = \frac{2}{3\,\rho_{\mathrm{ion}}\,|\mathbb{T}^3|}
  \left(\mathcal{E}_0 - \frac{1}{2}\rho_{\mathrm{ion}}\,\|u_\infty\|^2\,|\mathbb{T}^3|\right)$
for the electrostatic Vlasov--Poisson--Landau system (`\eqref{eq:u_T_vpl_statement}`). -/
noncomputable def vplEquilibriumTemp (ρ_ion : ℝ)
    (f_init : UnitAddTorus (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (E_init : UnitAddTorus (Fin 3) → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (2 / (3 * ρ_ion * MeasureTheory.volume.real (Set.univ : Set (UnitAddTorus (Fin 3))))) *
    (vplTotalEnergy f_init E_init -
      (1 / 2 : ℝ) * ρ_ion * ‖vplEquilibriumDrift ρ_ion f_init‖ ^ 2 *
        MeasureTheory.volume.real (Set.univ : Set (UnitAddTorus (Fin 3))))

/-- Definitional unfolding of `vplEquilibriumTemp`. -/
lemma vplEquilibriumTemp_def (ρ_ion : ℝ)
    (f_init : UnitAddTorus (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (E_init : UnitAddTorus (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    vplEquilibriumTemp ρ_ion f_init E_init =
      (2 / (3 * ρ_ion * MeasureTheory.volume.real (Set.univ : Set (UnitAddTorus (Fin 3))))) *
        (vplTotalEnergy f_init E_init -
          (1 / 2 : ℝ) * ρ_ion * ‖vplEquilibriumDrift ρ_ion f_init‖ ^ 2 *
            MeasureTheory.volume.real (Set.univ : Set (UnitAddTorus (Fin 3)))) := rfl

/-- Simplified formula for `vplEquilibriumTemp` on the unit 3-torus $|\mathbb{T}^3| = 1$. -/
lemma vplEquilibriumTemp_eq (ρ_ion : ℝ)
    (f_init : UnitAddTorus (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (E_init : UnitAddTorus (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    vplEquilibriumTemp ρ_ion f_init E_init =
      (2 / (3 * ρ_ion)) *
        (vplTotalEnergy f_init E_init -
          (1 / 2 : ℝ) * ρ_ion * ‖vplEquilibriumDrift ρ_ion f_init‖ ^ 2) := by
  rw [vplEquilibriumTemp_def, volume_real_unitAddTorus_three, mul_one, mul_one]

/-- Evaluation of `vplEquilibriumTemp` on a uniform drifting Maxwellian state. -/
lemma vplEquilibriumTemp_maxwellian3D {ρ_ion T : ℝ} (hρ : ρ_ion ≠ 0) (hT : 0 < T)
    (u₀ : EuclideanSpace ℝ (Fin 3)) :
    vplEquilibriumTemp ρ_ion (fun _ v ↦ maxwellian3D ρ_ion u₀ T v) (fun _ ↦ 0) = T := by
  rw [vplEquilibriumTemp_eq, vplTotalEnergy_def, kineticEnergy_maxwellian3D ρ_ion u₀ hT,
    vplEquilibriumDrift_maxwellian3D hρ hT u₀]
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    integral_const, volume_real_unitAddTorus_three, one_smul]
  field_simp [hρ]
  ring

/-- Jensen's inequality bound $\|B_\infty\|^2 \le \frac{1}{|\mathbb{T}^3|}
\int_{\mathbb{T}^3} \|B_{\mathrm{init}}(x)\|^2\,dx$ for the spatial mean magnetic field
(`appendix-proofs.tex`). -/
theorem norm_vmlEquilibriumB_sq_le
    {B_init : UnitAddTorus (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hB_int : Integrable B_init) (hB_sq_int : Integrable (fun x ↦ ‖B_init x‖ ^ 2)) :
    ‖vmlEquilibriumB B_init‖ ^ 2 ≤ ∫ x : UnitAddTorus (Fin 3), ‖B_init x‖ ^ 2 := by
  rw [vmlEquilibriumB_eq]
  let m : ℝ := ∫ x : UnitAddTorus (Fin 3), ‖B_init x‖
  have hnorm_le : ‖∫ x : UnitAddTorus (Fin 3), B_init x‖ ≤ m :=
    norm_integral_le_integral_norm B_init
  have hsq1 : ‖∫ x : UnitAddTorus (Fin 3), B_init x‖ ^ 2 ≤ m ^ 2 :=
    sq_le_sq.mpr (by
      rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      exact hnorm_le)
  have hvar_nonneg : 0 ≤ ∫ x : UnitAddTorus (Fin 3), (‖B_init x‖ - m) ^ 2 :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hexp : (fun x : UnitAddTorus (Fin 3) ↦ (‖B_init x‖ - m) ^ 2) =
      fun x ↦ (‖B_init x‖ ^ 2 - 2 * m * ‖B_init x‖) + m ^ 2 := by
    ext x; ring
  have hint_sub : Integrable (fun x : UnitAddTorus (Fin 3) ↦ ‖B_init x‖ ^ 2 - 2 * m * ‖B_init x‖) :=
    hB_sq_int.sub (hB_int.norm.const_mul (2 * m))
  rw [hexp, integral_add hint_sub (integrable_const (m ^ 2)),
    integral_sub hB_sq_int (hB_int.norm.const_mul (2 * m)), integral_const_mul,
    integral_const, volume_real_unitAddTorus_three, one_smul] at hvar_nonneg
  dsimp only [m] at hvar_nonneg hsq1
  linarith

/-- Strict positivity $T_\infty > 0$ of the VML equilibrium temperature from positive initial
kinetic energy and finite magnetic energy (`\eqref{eq:T_infty_statement}`, `\eqref{eq:T_infty}`). -/
theorem vmlEquilibriumTemp_pos {ρ_ion : ℝ} (hρ : 0 < ρ_ion)
    {f_init : UnitAddTorus (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ}
    {E_init B_init : UnitAddTorus (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hinit_kin : 0 < kineticEnergy f_init)
    (hE_sq_int : Integrable (fun x ↦ ‖E_init x‖ ^ 2))
    (hB_int : Integrable B_init) (hB_sq_int : Integrable (fun x ↦ ‖B_init x‖ ^ 2)) :
    0 < vmlEquilibriumTemp ρ_ion f_init E_init B_init := by
  rw [vmlEquilibriumTemp_eq, vmlTotalEnergy_def, integral_add hE_sq_int hB_sq_int]
  have hE_nonneg : 0 ≤ ∫ x : UnitAddTorus (Fin 3), ‖E_init x‖ ^ 2 :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hB_bound := norm_vmlEquilibriumB_sq_le hB_int hB_sq_int
  refine mul_pos (div_pos two_pos (by positivity)) ?_
  linarith

end EquilibriumFormulas

/-! ### Section 2: Vlasov--Maxwell--Landau Global Steady-State Uniqueness (`thm:equilibrium`) -/

section VMLSteadyState

private lemma isTorusC1_cross_const_right {B : UnitAddTorus (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hB : IsTorusC1 B) (u : EuclideanSpace ℝ (Fin 3)) :
    IsTorusC1 (fun y ↦ cross3 (B y) u) := by
  intro x₀
  refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.contDiff.comp
    (contDiff_pi.mpr fun i ↦ ?_)
  fin_cases i
  · exact ((hB.coord 1 x₀).mul contDiff_const).sub ((hB.coord 2 x₀).mul contDiff_const)
  · exact ((hB.coord 2 x₀).mul contDiff_const).sub ((hB.coord 0 x₀).mul contDiff_const)
  · exact ((hB.coord 0 x₀).mul contDiff_const).sub ((hB.coord 1 x₀).mul contDiff_const)

private lemma integral_pos_of_pos_of_isTorusC2 {ρ : UnitAddTorus (Fin 3) → ℝ}
    (hρ_pos : ∀ x, 0 < ρ x) (hρ_c2 : IsTorusC2 ρ) :
    0 < ∫ x : UnitAddTorus (Fin 3), ρ x := by
  obtain ⟨xmin, _, hmin⟩ :=
    isCompact_univ.exists_isMinOn Set.univ_nonempty hρ_c2.continuous.continuousOn
  have hint : Integrable ρ volume :=
    hρ_c2.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hle : ∫ _ : UnitAddTorus (Fin 3), ρ xmin ≤ ∫ x : UnitAddTorus (Fin 3), ρ x :=
    integral_mono (integrable_const _) hint fun x ↦ hmin (Set.mem_univ x)
  rw [integral_const, volume_real_unitAddTorus_three, one_smul] at hle
  exact lt_of_lt_of_le (hρ_pos xmin) hle

private lemma vml_steady_drift_eq_zero {γ ν ρ_ion f_init E_init B_init f E B}
    (hsol : IsSteadyVMLSolution γ ν ρ_ion f_init E_init B_init f E B)
    {ρ : UnitAddTorus (Fin 3) → ℝ} {u_inf : EuclideanSpace ℝ (Fin 3)} {T_inf : ℝ}
    (hρ_pos : ∀ x, 0 < ρ x) (hT_pos : 0 < T_inf) (hρ_c2 : IsTorusC2 ρ)
    (hmaxw : ∀ x v, f x v = maxwellian3D (ρ x) u_inf T_inf v) :
    u_inf = 0 := by
  have hdiv_eq : ∀ x : UnitAddTorus (Fin 3),
      torusDiv (fun y ↦ cross3 (B y) u_inf) x = ρ x * ‖u_inf‖ ^ 2 := fun x ↦ by
    have h1 := torusDiv_cross_const_right hsol.B_c2.isTorusC1 u_inf x
    have hcur : macroCurrent f x = ρ x • u_inf := by
      simp only [macroCurrent_def, hmaxw, integral_smul_maxwellian3D _ _ hT_pos]
    change torusDiv (fun y ↦ cross3 (B y) u_inf) x = inner ℝ u_inf (torusCurl B x) at h1
    rw [h1, hsol.ampere_eq x, hcur, inner_smul_right, real_inner_self_eq_norm_sq]
  have hint_div : ∫ x : UnitAddTorus (Fin 3), torusDiv (fun y ↦ cross3 (B y) u_inf) x = 0 :=
    integral_torusDiv_eq_zero (isTorusC1_cross_const_right hsol.B_c2.isTorusC1 u_inf)
  simp_rw [hdiv_eq] at hint_div
  rw [integral_mul_const] at hint_div
  have hρ_int_pos : 0 < ∫ x : UnitAddTorus (Fin 3), ρ x :=
    integral_pos_of_pos_of_isTorusC2 hρ_pos hρ_c2
  have hnorm0 : ‖u_inf‖ ^ 2 = 0 := (mul_eq_zero.mp hint_div).resolve_left hρ_int_pos.ne'
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)

private lemma torusDiv_smul_unitTorusGrad_log {T_inf : ℝ} {ρ : UnitAddTorus (Fin 3) → ℝ}
    (hρ_pos : ∀ x, 0 < ρ x) (hρ_c2 : IsTorusC2 ρ) (x : UnitAddTorus (Fin 3)) :
    torusDiv (fun y ↦ T_inf • MeasureTheory.unitTorusGrad (fun z ↦ Real.log (ρ z)) y) x =
      T_inf * MeasureTheory.unitTorusLaplacian (fun z ↦ Real.log (ρ z)) x := by
  have hlog_c2 : IsTorusC2 (fun z ↦ Real.log (ρ z)) := hρ_c2.log hρ_pos
  rw [torusDiv_def, unitTorusLaplacian_eq_sum_torusPartial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hpart_c1 : IsTorusC1 (torusPartial i (fun z ↦ Real.log (ρ z))) :=
    hlog_c2.isTorusC1_torusPartial i
  have hd : HasFDerivAt
      (fun h : EuclideanSpace ℝ (Fin 3) ↦
        T_inf * torusPartial i (fun z ↦ Real.log (ρ z)) (x + toUnitAddTorus h))
      (T_inf • torusFDeriv (torusPartial i (fun z ↦ Real.log (ρ z))) x) 0 := by
    rw [torusFDeriv_def]
    exact (((hpart_c1 x).differentiable one_ne_zero 0).hasFDerivAt).const_mul T_inf
  simp only [PiLp.smul_apply, smul_eq_mul, unitTorusGrad_apply_eq_torusPartial,
    torusPartial_def, torusFDeriv_def]
  change (fderiv ℝ (fun h : EuclideanSpace ℝ (Fin 3) ↦
      T_inf * torusPartial i (fun z ↦ Real.log (ρ z)) (x + toUnitAddTorus h)) 0)
    (EuclideanSpace.single i 1) = _
  rw [hd.fderiv, smul_apply, smul_eq_mul, torusFDeriv_def]
  rfl

private lemma vml_steady_density_and_electric {γ ν ρ_ion f_init E_init B_init f E B}
    (hsol : IsSteadyVMLSolution γ ν ρ_ion f_init E_init B_init f E B)
    {ρ : UnitAddTorus (Fin 3) → ℝ} {T_inf : ℝ}
    (hρ_pos : ∀ x, 0 < ρ x) (hT_pos : 0 < T_inf) (hρ_c2 : IsTorusC2 ρ)
    (hmaxw : ∀ x v, f x v = maxwellian3D (ρ x) 0 T_inf v)
    (hforce : ∀ x, MeasureTheory.unitTorusGrad (fun y ↦ Real.log (ρ y)) x = (1 / T_inf) • E x) :
    (∀ x, ρ x = ρ_ion) ∧ (∀ x, E x = 0) := by
  have hE_eq : E = fun y ↦ T_inf • MeasureTheory.unitTorusGrad (fun z ↦ Real.log (ρ z)) y := by
    ext y
    rw [hforce y, smul_smul, mul_one_div_cancel hT_pos.ne', one_smul]
  have hpde : ∀ x, T_inf * MeasureTheory.unitTorusLaplacian (fun z ↦ Real.log (ρ z)) x =
      ρ x - ρ_ion := fun x ↦ by
    have hdiv := hsol.gauss_eq x
    rw [hE_eq, torusDiv_smul_unitTorusGrad_log hρ_pos hρ_c2 x] at hdiv
    have hdens : macroDensity f x = ρ x := by
      simp only [macroDensity_def, hmaxw, integral_maxwellian3D _ _ hT_pos]
    rw [hdens] at hdiv
    exact hdiv
  have hρ_eq : ∀ x, ρ x = ρ_ion :=
    eq_const_of_unitTorusLaplacian_log_eq_sub hT_pos hρ_pos hρ_c2 hpde
  have hE_zero : ∀ x, E x = 0 := fun x ↦ by
    have hlog_const : (fun y ↦ Real.log (ρ y)) = fun _ ↦ Real.log ρ_ion :=
      funext fun y ↦ by rw [hρ_eq y]
    have hgrad0 : MeasureTheory.unitTorusGrad (fun y ↦ Real.log (ρ y)) x = 0 := by
      rw [hlog_const]
      ext i
      simp [torusFDeriv_def]
    rw [hE_eq]
    simp [hgrad0]
  exact ⟨hρ_eq, hE_zero⟩

private lemma vml_steady_magnetic_uniform {γ ν ρ_ion f_init E_init B_init f E B}
    (hsol : IsSteadyVMLSolution γ ν ρ_ion f_init E_init B_init f E B)
    {T_inf : ℝ} (hT_pos : 0 < T_inf)
    (hmaxw : ∀ x v, f x v = maxwellian3D ρ_ion 0 T_inf v) :
    ∀ x, B x = vmlEquilibriumB B_init := by
  have hcurl0 : ∀ x, torusCurl B x = 0 := fun x ↦ by
    rw [hsol.ampere_eq x]
    simp only [macroCurrent_def, hmaxw, integral_smul_maxwellian3D _ _ hT_pos, smul_zero]
  have hB_const : ∀ x y, B x = B y :=
    eq_const_of_torusDiv_eq_zero_of_torusCurl_eq_zero hsol.B_c2 hsol.div_B_eq hcurl0
  intro x
  have hint_B : ∫ y : UnitAddTorus (Fin 3), B y = B x := by
    have hconst_fn : B = fun _ ↦ B x := funext fun y ↦ hB_const y x
    rw [hconst_fn, integral_const, volume_real_unitAddTorus_three, one_smul]
  rw [vmlEquilibriumB_eq, ← hsol.mean_B_conserved, hint_B]

private lemma vml_steady_temp_eq {γ ν ρ_ion f_init E_init B_init f E B}
    (hsol : IsSteadyVMLSolution γ ν ρ_ion f_init E_init B_init f E B)
    {T_inf : ℝ} (hT_pos : 0 < T_inf)
    (hmaxw : ∀ x v, f x v = maxwellian3D ρ_ion 0 T_inf v)
    (hE : ∀ x, E x = 0) (hB : ∀ x, B x = vmlEquilibriumB B_init) :
    T_inf = vmlEquilibriumTemp ρ_ion f_init E_init B_init := by
  have henergy : vmlTotalEnergy f E B =
      (3 / 2 : ℝ) * ρ_ion * T_inf + ‖vmlEquilibriumB B_init‖ ^ 2 / 2 := by
    have hf_eq : f = fun _ v ↦ maxwellian3D ρ_ion 0 T_inf v := by
      ext y v; exact hmaxw y v
    rw [vmlTotalEnergy_def, hf_eq, kineticEnergy_maxwellian3D ρ_ion 0 hT_pos]
    have hEB : (fun x : UnitAddTorus (Fin 3) ↦ ‖E x‖ ^ 2 + ‖B x‖ ^ 2) =
        fun _ ↦ ‖vmlEquilibriumB B_init‖ ^ 2 := by
      ext x; rw [hE x, hB x]; simp
    rw [hEB, integral_const, volume_real_unitAddTorus_three, one_smul]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    ring
  rw [vmlEquilibriumTemp_eq, ← hsol.energy_conserved, henergy]
  have hρ_ne : ρ_ion ≠ 0 := hsol.rho_ion_pos.ne'
  field_simp [hρ_ne]
  ring

/-- Global steady-state uniqueness for the 3D Vlasov--Maxwell--Landau system: every smooth
steady-state solution $(f, E, B)$ with $\nu > 0$ and
$\rho_{\mathrm{ion}} > 0$ on $\mathbb{T}^3 \times \mathbb{R}^3$ has $T_\infty > 0$ and equals
the spatially uniform, zero-drift global Maxwellian
$f(x, v) = M_{\rho_{\mathrm{ion}}, 0, T_\infty}(v)$ with vanishing electric field $E(x) = 0$ and
uniform magnetic field $B(x) = B_\infty$. -/
theorem vml_global_steady_state {γ ν ρ_ion f_init E_init B_init f E B}
    (hsol : IsSteadyVMLSolution γ ν ρ_ion f_init E_init B_init f E B) :
    0 < vmlEquilibriumTemp ρ_ion f_init E_init B_init ∧
      (∀ x v, f x v = maxwellian3D ρ_ion 0 (vmlEquilibriumTemp ρ_ion f_init E_init B_init) v) ∧
      (∀ x, E x = 0) ∧
      (∀ x, B x = vmlEquilibriumB B_init) := by
  obtain ⟨_, ρ, u_inf, T_inf, hρ_pos, hT_pos, hρ_c2, hmaxw, hforce⟩ :=
    vml_steady_local_maxwellian_uniform hsol
  have hu0 : u_inf = 0 := vml_steady_drift_eq_zero hsol hρ_pos hT_pos hρ_c2 hmaxw
  subst hu0
  have hforce0 : ∀ x, MeasureTheory.unitTorusGrad (fun y ↦ Real.log (ρ y)) x = (1 / T_inf) • E x :=
    fun x ↦ by simpa [cross3_zero_left] using hforce x
  obtain ⟨hρ_eq, hE_eq⟩ :=
    vml_steady_density_and_electric hsol hρ_pos hT_pos hρ_c2 hmaxw hforce0
  have hmaxw_ion : ∀ x v, f x v = maxwellian3D ρ_ion 0 T_inf v := fun x v ↦ by
    rw [hmaxw x v, hρ_eq x]
  have hB_eq : ∀ x, B x = vmlEquilibriumB B_init :=
    vml_steady_magnetic_uniform hsol hT_pos hmaxw_ion
  have hT_eq : T_inf = vmlEquilibriumTemp ρ_ion f_init E_init B_init :=
    vml_steady_temp_eq hsol hT_pos hmaxw_ion hE_eq hB_eq
  rw [← hT_eq]
  exact ⟨hT_pos, hmaxw_ion, hE_eq, hB_eq⟩

end VMLSteadyState

/-! ### Section 3: Electrostatic VPL Global Steady-State Uniqueness (`thm:equilibrium_vpl`) -/

section VPLSteadyState

private lemma vpl_steady_density_and_electric {γ ν ρ_ion f_init E_init f E φ}
    (hsol : IsSteadyVPLSolution γ ν ρ_ion f_init E_init f E φ)
    {ρ : UnitAddTorus (Fin 3) → ℝ} {u_inf : EuclideanSpace ℝ (Fin 3)} {T_inf : ℝ}
    (hρ_pos : ∀ x, 0 < ρ x) (hT_pos : 0 < T_inf) (hρ_c2 : IsTorusC2 ρ)
    (hmaxw : ∀ x v, f x v = maxwellian3D (ρ x) u_inf T_inf v)
    (hforce : ∀ x, MeasureTheory.unitTorusGrad (fun y ↦ Real.log (ρ y)) x = (1 / T_inf) • E x) :
    (∀ x, ρ x = ρ_ion) ∧ (∀ x, E x = 0) := by
  have hE_eq : E = fun y ↦ T_inf • MeasureTheory.unitTorusGrad (fun z ↦ Real.log (ρ z)) y := by
    ext y
    rw [hforce y, smul_smul, mul_one_div_cancel hT_pos.ne', one_smul]
  have hdivE : ∀ x, torusDiv E x = ρ x - ρ_ion := fun x ↦ by
    have hpot : E = fun y ↦ -MeasureTheory.unitTorusGrad φ y := funext hsol.potential_eq
    rw [hpot, torusDiv_def, Fin.sum_univ_three]
    simp only [PiLp.neg_apply, unitTorusGrad_apply_eq_torusPartial, torusPartial_neg]
    have hpois := hsol.poisson_eq x
    rw [unitTorusLaplacian_eq_sum_torusPartial, Fin.sum_univ_three] at hpois
    have hdens : macroDensity f x = ρ x := by
      simp only [macroDensity_def, hmaxw, integral_maxwellian3D _ _ hT_pos]
    rw [hdens] at hpois
    linarith
  have hpde : ∀ x, T_inf * MeasureTheory.unitTorusLaplacian (fun z ↦ Real.log (ρ z)) x =
      ρ x - ρ_ion := fun x ↦ by
    rw [← torusDiv_smul_unitTorusGrad_log hρ_pos hρ_c2 x, ← hE_eq, hdivE x]
  have hρ_eq : ∀ x, ρ x = ρ_ion :=
    eq_const_of_unitTorusLaplacian_log_eq_sub hT_pos hρ_pos hρ_c2 hpde
  have hE_zero : ∀ x, E x = 0 := fun x ↦ by
    have hlog_const : (fun y ↦ Real.log (ρ y)) = fun _ ↦ Real.log ρ_ion :=
      funext fun y ↦ by rw [hρ_eq y]
    have hgrad0 : MeasureTheory.unitTorusGrad (fun y ↦ Real.log (ρ y)) x = 0 := by
      rw [hlog_const]
      ext i
      simp [torusFDeriv_def]
    rw [hE_eq]
    simp [hgrad0]
  exact ⟨hρ_eq, hE_zero⟩

private lemma vpl_steady_drift_and_temp {γ ν ρ_ion f_init E_init f E φ}
    (hsol : IsSteadyVPLSolution γ ν ρ_ion f_init E_init f E φ)
    {u_inf : EuclideanSpace ℝ (Fin 3)} {T_inf : ℝ} (hT_pos : 0 < T_inf)
    (hmaxw : ∀ x v, f x v = maxwellian3D ρ_ion u_inf T_inf v)
    (hE : ∀ x, E x = 0) :
    u_inf = vplEquilibriumDrift ρ_ion f_init ∧
      T_inf = vplEquilibriumTemp ρ_ion f_init E_init := by
  have hf_eq : f = fun _ v ↦ maxwellian3D ρ_ion u_inf T_inf v := by
    ext y v; exact hmaxw y v
  have hρ_ne : ρ_ion ≠ 0 := hsol.rho_ion_pos.ne'
  have hu_eq : u_inf = vplEquilibriumDrift ρ_ion f_init := by
    have hmom := hsol.momentum_conserved
    have hcur : ∀ x : UnitAddTorus (Fin 3), macroCurrent f x = ρ_ion • u_inf := fun x ↦ by
      simp only [macroCurrent_def, hmaxw, integral_smul_maxwellian3D _ _ hT_pos]
    simp_rw [hcur] at hmom
    rw [integral_const, volume_real_unitAddTorus_three, one_smul] at hmom
    rw [vplEquilibriumDrift_eq, ← hmom, smul_smul, inv_mul_cancel₀ hρ_ne, one_smul]
  have hT_eq : T_inf = vplEquilibriumTemp ρ_ion f_init E_init := by
    have henergy : vplTotalEnergy f E = (1 / 2 : ℝ) * ρ_ion * (3 * T_inf + ‖u_inf‖ ^ 2) := by
      rw [vplTotalEnergy_def, hf_eq, kineticEnergy_maxwellian3D ρ_ion u_inf hT_pos]
      have hE0 : (fun x : UnitAddTorus (Fin 3) ↦ ‖E x‖ ^ 2) = fun _ ↦ 0 := by
        ext x; rw [hE x]; simp
      rw [hE0, integral_zero, mul_zero, add_zero]
    rw [vplEquilibriumTemp_eq, ← hsol.energy_conserved, henergy, ← hu_eq]
    field_simp [hρ_ne]
    ring
  exact ⟨hu_eq, hT_eq⟩

/-- Global steady-state uniqueness for the electrostatic 3D Vlasov--Poisson--Landau system:
every smooth steady-state solution $(f, E, \phi)$ with $\nu > 0$
and $\rho_{\mathrm{ion}} > 0$ on $\mathbb{T}^3 \times \mathbb{R}^3$ has $T_\infty > 0$ and equals
the spatially uniform, drifting global Maxwellian
$f(x, v) = M_{\rho_{\mathrm{ion}}, u_\infty, T_\infty}(v)$ with vanishing electric field
$E(x) = 0$. -/
theorem vpl_global_steady_state {γ ν ρ_ion f_init E_init f E φ}
    (hsol : IsSteadyVPLSolution γ ν ρ_ion f_init E_init f E φ) :
    0 < vplEquilibriumTemp ρ_ion f_init E_init ∧
      (∀ x v, f x v = maxwellian3D ρ_ion (vplEquilibriumDrift ρ_ion f_init)
        (vplEquilibriumTemp ρ_ion f_init E_init) v) ∧
      (∀ x, E x = 0) := by
  obtain ⟨_, ρ, u_inf, T_inf, hρ_pos, hT_pos, hρ_c2, hmaxw, hforce⟩ :=
    vpl_steady_local_maxwellian_uniform hsol
  obtain ⟨hρ_eq, hE_eq⟩ :=
    vpl_steady_density_and_electric hsol hρ_pos hT_pos hρ_c2 hmaxw hforce
  have hmaxw_ion : ∀ x v, f x v = maxwellian3D ρ_ion u_inf T_inf v := fun x v ↦ by
    rw [hmaxw x v, hρ_eq x]
  obtain ⟨hu_eq, hT_eq⟩ := vpl_steady_drift_and_temp hsol hT_pos hmaxw_ion hE_eq
  rw [← hu_eq, ← hT_eq]
  exact ⟨hT_pos, hmaxw_ion, hE_eq⟩

end VPLSteadyState

/-! ### Section 4: Converse Steady-State Witnesses and Intended-Domain Non-Vacuity -/

section ConverseWitnesses

private lemma landauScore_maxwellian3D {ρ T : ℝ} (hρ : 0 < ρ) (hT : 0 < T)
    (u v : EuclideanSpace ℝ (Fin 3)) :
    landauScore (fun _ w ↦ maxwellian3D ρ u T w) 0 v = (-(1 / T)) • (v - u) := by
  ext i
  rw [landauScore_def, velGrad_apply, velPartial_def]
  have hdiff : DifferentiableAt ℝ (maxwellian3D ρ u T) v :=
    (differentiable_maxwellian3D ρ u T) v
  have hpos : maxwellian3D ρ u T v ≠ 0 := (maxwellian3D_pos hρ hT u v).ne'
  have hlog := (Real.hasDerivAt_log hpos).comp_hasFDerivAt v hdiff.hasFDerivAt
  change (fderiv ℝ (Real.log ∘ maxwellian3D ρ u T) v) (EuclideanSpace.single i 1) = _
  rw [hlog.fderiv, smul_apply, smul_eq_mul]
  have hfderiv : fderiv ℝ (maxwellian3D ρ u T) v (EuclideanSpace.single i 1) =
      velGrad (maxwellian3D ρ u T) v i := rfl
  rw [hfderiv, velGrad_maxwellian3D]
  simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  field_simp [hT.ne']

private lemma torusPartial_const {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (c : F) (i : Fin 3) (x : UnitAddTorus (Fin 3)) :
    torusPartial i (fun _ : UnitAddTorus (Fin 3) ↦ c) x = 0 := by
  rw [torusPartial_def, torusFDeriv_def]
  simp

private lemma unitTorusGrad_const (c : ℝ) (x : UnitAddTorus (Fin 3)) :
    MeasureTheory.unitTorusGrad (fun _ : UnitAddTorus (Fin 3) ↦ c) x = 0 := by
  ext i
  rw [unitTorusGrad_apply_eq_torusPartial, torusPartial_const, PiLp.zero_apply]

private lemma torusDiv_const (c : EuclideanSpace ℝ (Fin 3)) (x : UnitAddTorus (Fin 3)) :
    torusDiv (fun _ : UnitAddTorus (Fin 3) ↦ c) x = 0 := by
  simp [torusDiv_def, torusPartial_const]

private lemma torusCurl_const (c : EuclideanSpace ℝ (Fin 3)) (x : UnitAddTorus (Fin 3)) :
    torusCurl (fun _ : UnitAddTorus (Fin 3) ↦ c) x = 0 := by
  ext i
  fin_cases i <;> simp [torusPartial_const]

/-- Converse existence and intended-domain witness for `IsSteadyVMLSolution`
(`\eqref{eq:equilibrium}`): for any $\nu > 0$, $\rho_{\mathrm{ion}} > 0$, $T_\infty > 0$, and
arbitrary uniform magnetic field $B_\infty \in \mathbb{R}^3$, the spatially uniform zero-drift
Maxwellian $M_{\rho_{\mathrm{ion}}, 0, T_\infty}$ with $E \equiv 0$ and $B \equiv B_\infty$ is a
steady-state VML solution. -/
theorem isSteadyVMLSolution_globalMaxwellian {γ ν ρ_ion T_inf : ℝ}
    (hν : 0 < ν) (hρ : 0 < ρ_ion) (hT : 0 < T_inf)
    (B_inf : EuclideanSpace ℝ (Fin 3)) :
    IsSteadyVMLSolution γ ν ρ_ion
      (fun _ v ↦ maxwellian3D ρ_ion 0 T_inf v) (fun _ ↦ 0) (fun _ ↦ B_inf)
      (fun _ v ↦ maxwellian3D ρ_ion 0 T_inf v) (fun _ ↦ 0) (fun _ ↦ B_inf) where
  nu_pos := hν
  rho_ion_pos := hρ
  f_pos _ v := maxwellian3D_pos hρ hT 0 v
  f_spatial_c2 _ _ := contDiff_const
  f_vel_diff _ := differentiable_maxwellian3D ρ_ion 0 T_inf
  f_vel_int _ := integrable_maxwellian3D ρ_ion 0 hT
  E_c2 _ := contDiff_const
  B_c2 _ := contDiff_const
  vlasov_eq x v := by
    have hgrad0 : MeasureTheory.unitTorusGrad (fun _ ↦ maxwellian3D ρ_ion 0 T_inf v) x = 0 :=
      unitTorusGrad_const _ x
    have hlor0 : inner ℝ ((0 : EuclideanSpace ℝ (Fin 3)) + cross3 v B_inf)
        (velGrad (maxwellian3D ρ_ion 0 T_inf) v) = 0 := by
      rw [zero_add, velGrad_maxwellian3D, sub_zero, inner_smul_right, real_inner_comm,
        inner_cross3_left, mul_zero]
    have hlandau0 : landauOperator γ (fun _ w ↦ maxwellian3D ρ_ion 0 T_inf w) x v = 0 :=
      landauOperator_maxwellian3D γ (fun _ ↦ ρ_ion) (fun _ ↦ 0) (fun _ ↦ T_inf) x v
    rw [hgrad0, inner_zero_right, zero_add, hlor0, hlandau0, mul_zero]
  ampere_eq x := by
    rw [torusCurl_const]
    simp only [macroCurrent_def, integral_smul_maxwellian3D _ _ hT, smul_zero]
  faraday_eq x := torusCurl_const 0 x
  gauss_eq x := by
    rw [torusDiv_const]
    simp only [macroDensity_def, integral_maxwellian3D _ _ hT, sub_self]
  div_B_eq x := torusDiv_const B_inf x
  integrable_transport_entropy := by
    have h0 : (fun p : UnitAddTorus (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
        inner ℝ p.2 (MeasureTheory.unitTorusGrad (fun _ ↦ maxwellian3D ρ_ion 0 T_inf p.2) p.1) *
          Real.log (maxwellian3D ρ_ion 0 T_inf p.2)) = fun _ ↦ 0 := by
      ext p; rw [unitTorusGrad_const, inner_zero_right, zero_mul]
    rw [h0]
    exact integrable_zero _ _ _
  integrable_lorentz_entropy := by
    have h0 : (fun p : UnitAddTorus (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
        inner ℝ ((0 : EuclideanSpace ℝ (Fin 3)) + cross3 p.2 B_inf)
          (velGrad (maxwellian3D ρ_ion 0 T_inf) p.2) *
          Real.log (maxwellian3D ρ_ion 0 T_inf p.2)) = fun _ ↦ 0 := by
      ext p
      rw [zero_add, velGrad_maxwellian3D, sub_zero, inner_smul_right, real_inner_comm,
        inner_cross3_left, mul_zero, zero_mul]
    rw [h0]
    exact integrable_zero _ _ _
  vel_ibp_entropy _ := by
    have h0 : (fun v : EuclideanSpace ℝ (Fin 3) ↦
        inner ℝ ((0 : EuclideanSpace ℝ (Fin 3)) + cross3 v B_inf)
          (velGrad (maxwellian3D ρ_ion 0 T_inf) v) *
          Real.log (maxwellian3D ρ_ion 0 T_inf v)) = fun _ ↦ 0 := by
      ext v
      rw [zero_add, velGrad_maxwellian3D, sub_zero, inner_smul_right, real_inner_comm,
        inner_cross3_left, mul_zero, zero_mul]
    rw [h0, integral_zero]
  landau_entropy_cont := by
    have h0 : (fun x : UnitAddTorus (Fin 3) ↦
        ∫ v : EuclideanSpace ℝ (Fin 3),
          landauOperator γ (fun _ w ↦ maxwellian3D ρ_ion 0 T_inf w) x v *
            Real.log (maxwellian3D ρ_ion 0 T_inf v)) = fun _ ↦ 0 := by
      ext x
      simp_rw [landauOperator_maxwellian3D γ (fun _ ↦ ρ_ion) (fun _ ↦ 0) (fun _ ↦ T_inf) x]
      simp
    rw [h0]
    exact continuous_const
  landau_entropy_nonpos x := by
    simp_rw [landauOperator_maxwellian3D γ (fun _ ↦ ρ_ion) (fun _ ↦ 0) (fun _ ↦ T_inf) x]
    simp
  landau_dissipation_eq_zero_of_entropy_eq_zero x _ v w := by
    have hsv : landauScore (fun _ z ↦ maxwellian3D ρ_ion 0 T_inf z) x v =
        (-(1 / T_inf)) • (v - 0) :=
      landauScore_maxwellian3D hρ hT 0 v
    have hsw : landauScore (fun _ z ↦ maxwellian3D ρ_ion 0 T_inf z) x w =
        (-(1 / T_inf)) • (w - 0) :=
      landauScore_maxwellian3D hρ hT 0 w
    have hdiff : landauScore (fun _ z ↦ maxwellian3D ρ_ion 0 T_inf z) x v -
        landauScore (fun _ z ↦ maxwellian3D ρ_ion 0 T_inf z) x w =
        (-(1 / T_inf)) • (v - w) := by
      rw [hsv, hsw, sub_zero, sub_zero, ← smul_sub]
    rw [hdiff, landauKernelApply_smul, landauKernelApply_self, smul_zero, inner_zero_right,
      mul_zero]
  mean_B_conserved := rfl
  energy_conserved := rfl

/-- Converse existence and intended-domain witness for `IsSteadyVPLSolution`
(`\eqref{eq:equilibrium_vpl}`): for any $\nu > 0$, $\rho_{\mathrm{ion}} > 0$, $T_\infty > 0$,
and arbitrary uniform bulk velocity $u_\infty \in \mathbb{R}^3$, the spatially uniform drifting
Maxwellian $M_{\rho_{\mathrm{ion}}, u_\infty, T_\infty}$ with $E \equiv 0$ and $\phi \equiv 0$ is
a steady-state VPL solution. -/
theorem isSteadyVPLSolution_driftingMaxwellian {γ ν ρ_ion T_inf : ℝ}
    (hν : 0 < ν) (hρ : 0 < ρ_ion) (hT : 0 < T_inf)
    (u_inf : EuclideanSpace ℝ (Fin 3)) :
    IsSteadyVPLSolution γ ν ρ_ion
      (fun _ v ↦ maxwellian3D ρ_ion u_inf T_inf v) (fun _ ↦ 0)
      (fun _ v ↦ maxwellian3D ρ_ion u_inf T_inf v) (fun _ ↦ 0) (fun _ ↦ 0) where
  nu_pos := hν
  rho_ion_pos := hρ
  f_pos _ v := maxwellian3D_pos hρ hT u_inf v
  f_spatial_c2 _ _ := contDiff_const
  f_vel_diff _ := differentiable_maxwellian3D ρ_ion u_inf T_inf
  f_vel_int _ := integrable_maxwellian3D ρ_ion u_inf hT
  E_c2 _ := contDiff_const
  phi_c2 _ := contDiff_const
  vlasov_eq x v := by
    have hgrad0 : MeasureTheory.unitTorusGrad (fun _ ↦ maxwellian3D ρ_ion u_inf T_inf v) x = 0 :=
      unitTorusGrad_const _ x
    have hlandau0 : landauOperator γ (fun _ w ↦ maxwellian3D ρ_ion u_inf T_inf w) x v = 0 :=
      landauOperator_maxwellian3D γ (fun _ ↦ ρ_ion) (fun _ ↦ u_inf) (fun _ ↦ T_inf) x v
    rw [hgrad0, inner_zero_right, inner_zero_left, zero_add, hlandau0, mul_zero]
  potential_eq x := by rw [unitTorusGrad_const, neg_zero]
  poisson_eq x := by
    rw [unitTorusLaplacian_eq_sum_torusPartial]
    simp only [macroDensity_def, integral_maxwellian3D _ _ hT, sub_self]
    have h0 (i : Fin 3) : torusPartial i (fun _ : UnitAddTorus (Fin 3) ↦ (0 : ℝ)) = fun _ ↦ 0 :=
      funext (torusPartial_const 0 i)
    simp [h0, torusPartial_const]
  integrable_transport_entropy := by
    have h0 : (fun p : UnitAddTorus (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
        inner ℝ p.2 (MeasureTheory.unitTorusGrad (fun _ ↦ maxwellian3D ρ_ion u_inf T_inf p.2) p.1) *
          Real.log (maxwellian3D ρ_ion u_inf T_inf p.2)) = fun _ ↦ 0 := by
      ext p; rw [unitTorusGrad_const, inner_zero_right, zero_mul]
    rw [h0]
    exact integrable_zero _ _ _
  integrable_electric_entropy := by
    have h0 : (fun p : UnitAddTorus (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
        inner ℝ (0 : EuclideanSpace ℝ (Fin 3)) (velGrad (maxwellian3D ρ_ion u_inf T_inf) p.2) *
          Real.log (maxwellian3D ρ_ion u_inf T_inf p.2)) = fun _ ↦ 0 := by
      ext p; rw [inner_zero_left, zero_mul]
    rw [h0]
    exact integrable_zero _ _ _
  vel_ibp_entropy _ := by
    have h0 : (fun v : EuclideanSpace ℝ (Fin 3) ↦
        inner ℝ (0 : EuclideanSpace ℝ (Fin 3)) (velGrad (maxwellian3D ρ_ion u_inf T_inf) v) *
          Real.log (maxwellian3D ρ_ion u_inf T_inf v)) = fun _ ↦ 0 := by
      ext v; rw [inner_zero_left, zero_mul]
    rw [h0, integral_zero]
  landau_entropy_cont := by
    have h0 : (fun x : UnitAddTorus (Fin 3) ↦
        ∫ v : EuclideanSpace ℝ (Fin 3),
          landauOperator γ (fun _ w ↦ maxwellian3D ρ_ion u_inf T_inf w) x v *
            Real.log (maxwellian3D ρ_ion u_inf T_inf v)) = fun _ ↦ 0 := by
      ext x
      simp_rw [landauOperator_maxwellian3D γ (fun _ ↦ ρ_ion) (fun _ ↦ u_inf) (fun _ ↦ T_inf) x]
      simp
    rw [h0]
    exact continuous_const
  landau_entropy_nonpos x := by
    simp_rw [landauOperator_maxwellian3D γ (fun _ ↦ ρ_ion) (fun _ ↦ u_inf) (fun _ ↦ T_inf) x]
    simp
  landau_dissipation_eq_zero_of_entropy_eq_zero x _ v w := by
    have hsv : landauScore (fun _ z ↦ maxwellian3D ρ_ion u_inf T_inf z) x v =
        (-(1 / T_inf)) • (v - u_inf) :=
      landauScore_maxwellian3D hρ hT u_inf v
    have hsw : landauScore (fun _ z ↦ maxwellian3D ρ_ion u_inf T_inf z) x w =
        (-(1 / T_inf)) • (w - u_inf) :=
      landauScore_maxwellian3D hρ hT u_inf w
    have hdiff : landauScore (fun _ z ↦ maxwellian3D ρ_ion u_inf T_inf z) x v -
        landauScore (fun _ z ↦ maxwellian3D ρ_ion u_inf T_inf z) x w =
        (-(1 / T_inf)) • (v - w) := by
      rw [hsv, hsw, ← smul_sub, sub_sub_sub_cancel_right]
    rw [hdiff, landauKernelApply_smul, landauKernelApply_self, smul_zero, inner_zero_right,
      mul_zero]
  momentum_conserved := rfl
  energy_conserved := rfl

end ConverseWitnesses

end Papers.arxiv_2603_25832
