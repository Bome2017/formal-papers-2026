module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yavkreet Swami and Amneet Pal Singh Bhalla, "Self-similar structure of non-isothermal
variable-density mushy Stefan problems and an improved low-Mach enthalpy method",
arXiv:2608.00960, https://arxiv.org/abs/2608.00960. Original paper copyright (c) 2026
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (Section 5; see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2608_00960.UnequalDensityPDE
public import Papers.arxiv_2608_00960.EqualDensitySimilarity

/-!
# Unequal-Density Mushy Similarity ODEs, Velocity Elimination, and Qualitative Structure

Bidirectional equivalences between the variable-density mushy mass/heat PDEs and coupled nonlinear
similarity ODEs, exact elimination of the mushy similarity velocity without dividing by
$\Theta'_{\mathrm{M}}$, integrating-factor positivity and strict monotonicity of mushy
temperature, existence and uniqueness of the melting isotherm coordinate, interfacial heat-flux
difference formula for the liquid velocity constant, equal-density specialization, and joint
non-vacuity of the mushy boundary-value problem on the aluminum solidification benchmark under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2608_00960.mushy_mass_eq_velocity_ode_iff`, `mushy_heat_eq_energy_ode_iff`
- `Papers.arxiv_2608_00960.unmatchedVelocityElim`, `unmatchedVelocityElim_def`,
  `unmatchedVelocityElim_lambdas`, `velocity_deriv_eq_of_coupled_ode`,
  `coupled_unmatched_ode_iff_reduced`, `coupled_ode_of_reduced_ode`
- `Papers.arxiv_2608_00960.exp_integral_mul_thetaM_deriv_eq`, `thetaSolidDeriv_pos`,
  `thetaM_deriv_pos_of_ode`, `strictMonoOn_thetaM_of_ode`, `existsUnique_lambdaM_of_ode`,
  `liquidVelocity_eq_flux_diff`, `liquidVelocity_pos_of_flux_diff`
- `Papers.arxiv_2608_00960.unmatchedVelocityElim_eq_zero_of_eq_density`,
  `liquidVelocity_eq_zero_of_eq_density`, `mushy_reduced_ode_eq_matched_iff_of_eq_density`
- `Papers.arxiv_2608_00960.IsUnmatchedMushyBvpSol`, `isUnmatchedMushyBvpSol_def`,
  `isUnmatchedMushyBvpSol_of_eq_density`, `aluminumEqualDensity_isUnmatchedMushyBvpSol`

## Source correspondence

Compiled source `paper.tex` (`arXiv:2608.00960`,
`subsec_unmatched_density_mushy_stefan`, `subsec_no_volume_change`):
- `\label{eqn_velocity_ode_unmatched}`, `\label{eqn_mush_energy_ode_unmatched}`:
  `mushy_mass_eq_velocity_ode_iff`, `mushy_heat_eq_energy_ode_iff`.
- `\label{eqn_VM_eta}`, `\label{eqn_mushy_reduced_ode}`:
  `unmatchedVelocityElim`, `velocity_deriv_eq_of_coupled_ode`,
  `coupled_unmatched_ode_iff_reduced`, `coupled_ode_of_reduced_ode`,
  `exp_integral_mul_thetaM_deriv_eq`, `thetaM_deriv_pos_of_ode`, `strictMonoOn_thetaM_of_ode`,
  `existsUnique_lambdaM_of_ode`.
- `\label{eqn_unmatched_mush_bcs}`,
  `\label{eqn_flux_liquidus_unmatched}`: `liquidVelocity_eq_flux_diff`,
  `liquidVelocity_pos_of_flux_diff`, equal-density specializations, `IsUnmatchedMushyBvpSol`,
  `isUnmatchedMushyBvpSol_of_eq_density`, `aluminumEqualDensity_isUnmatchedMushyBvpSol`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_00960

open Filter MeasureTheory Set TauCeti.Real
open scoped Topology

/-! ### 1. Mushy Similarity ODEs and Exact Velocity Elimination -/

/-- Bidirectional equivalence between physical mushy mass conservation
$\partial_t(\rho(\Theta^{\mathrm{M}})) + \partial_x(\rho(\Theta^{\mathrm{M}}) u^{\mathrm{M}})
= 0$ (for $t > 0$, $\Theta^{\mathrm{M}}(\eta) \in [T^{\mathrm{sol}}, T^{\mathrm{liq}}]$) and the
similarity velocity ODE $V'(\eta) = \frac{\rho_T}{\rho(\Theta^{\mathrm{M}}(\eta))}
\Theta'_{\mathrm{M}}(\eta)(\eta - V(\eta))$. -/
theorem mushy_mass_eq_velocity_ode_iff (p : ThermophysicalParams) {ΘM V : ℝ → ℝ}
    {dΘ dV x t : ℝ} (ht : 0 < t) (hΘ_mem : ΘM (similarityVar x t) ∈ Icc p.Tsol p.Tliq)
    (hΘ : HasDerivAt ΘM dΘ (similarityVar x t)) (hV : HasDerivAt V dV (similarityVar x t)) :
    (deriv (fun s ↦ p.mushyDensity (ΘM (similarityVar x s))) t +
        deriv (fun y ↦ p.mushyDensity (ΘM (similarityVar y t)) * mushyVelocityPhys V y t) x = 0) ↔
      (dV = (p.ρT / p.mushyDensity (ΘM (similarityVar x t))) * dΘ *
        (similarityVar x t - V (similarityVar x t))) := by
  have hρ_deriv : HasDerivAt (fun η ↦ p.mushyDensity (ΘM η)) (p.ρT * dΘ) (similarityVar x t) :=
    (p.hasDerivAt_mushyDensity (ΘM (similarityVar x t))).comp (similarityVar x t) hΘ
  have hdt := hasDerivAt_similarity_t ht hρ_deriv
  have hprod : HasDerivAt (fun η ↦ p.mushyDensity (ΘM η) * V η)
      (p.ρT * dΘ * V (similarityVar x t) + p.mushyDensity (ΘM (similarityVar x t)) * dV)
      (similarityVar x t) := hρ_deriv.mul hV
  have hdx := (hasDerivAt_similarity_x hprod).div_const (Real.sqrt t)
  have hcongr : (fun y ↦ p.mushyDensity (ΘM (similarityVar y t)) * mushyVelocityPhys V y t) =
      fun y ↦
        (p.mushyDensity (ΘM (similarityVar y t)) * V (similarityVar y t)) / Real.sqrt t := by
    funext y; rw [mushyVelocityPhys_def, mul_div_assoc]
  rw [hdt.deriv, hcongr, hdx.deriv]
  have hsq : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'; have ht_ne : t ≠ 0 := ht.ne'
  have htsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
  have hρ_pos : 0 < p.mushyDensity (ΘM (similarityVar x t)) :=
    p.mushyDensity_pos hΘ_mem.1 hΘ_mem.2
  have hsimp : -(similarityVar x t / (2 * t)) * (p.ρT * dΘ) +
      1 / (2 * Real.sqrt t) * (p.ρT * dΘ * V (similarityVar x t) +
        p.mushyDensity (ΘM (similarityVar x t)) * dV) / Real.sqrt t =
      (p.mushyDensity (ΘM (similarityVar x t)) / (2 * t)) *
        (dV - (p.ρT / p.mushyDensity (ΘM (similarityVar x t))) * dΘ *
          (similarityVar x t - V (similarityVar x t))) := by
    field_simp [hsq, ht_ne, hρ_pos.ne']; rw [htsq]; ring
  rw [hsimp, mul_eq_zero, or_iff_right (div_pos hρ_pos (by positivity)).ne', sub_eq_zero]

/-- Bidirectional equivalence between the physical mushy heat equation
$\Gamma(\Theta^{\mathrm{M}})(\partial_t T^{\mathrm{M}} + u^{\mathrm{M}} \partial_x
T^{\mathrm{M}}) = \kappa^{\mathrm{M}} \partial_{xx} T^{\mathrm{M}}$ and the similarity energy
ODE $\kappa^{\mathrm{M}} \Theta''_{\mathrm{M}} + 2 \Gamma(\Theta^{\mathrm{M}})(\eta - V)
\Theta'_{\mathrm{M}} = 0$ for $t > 0$. -/
theorem mushy_heat_eq_energy_ode_iff (p : ThermophysicalParams) {ΘM ΘM' V : ℝ → ℝ}
    {d2 x t : ℝ} (ht : 0 < t) (hΘ1 : ∀ᶠ η in 𝓝 (similarityVar x t), HasDerivAt ΘM (ΘM' η) η)
    (hΘ2 : HasDerivAt ΘM' d2 (similarityVar x t)) :
    (p.Γ (ΘM (similarityVar x t)) *
        (deriv (fun s ↦ ΘM (similarityVar x s)) t +
          mushyVelocityPhys V x t * deriv (fun y ↦ ΘM (similarityVar y t)) x) =
      p.κM * deriv (fun y ↦ deriv (fun z ↦ ΘM (similarityVar z t)) y) x) ↔
      (p.κM * d2 + 2 * p.Γ (ΘM (similarityVar x t)) *
        (similarityVar x t - V (similarityVar x t)) * ΘM' (similarityVar x t) = 0) := by
  rw [deriv_similarity_t ht hΘ1.self_of_nhds, deriv_similarity_x hΘ1.self_of_nhds,
    deriv_similarity_xx ht hΘ1 hΘ2, mushyVelocityPhys_def]
  have hsq : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'; have ht_ne : t ≠ 0 := ht.ne'
  have htsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
  have hconv : -(similarityVar x t / (2 * t)) * ΘM' (similarityVar x t) +
      V (similarityVar x t) / Real.sqrt t * (1 / (2 * Real.sqrt t) * ΘM' (similarityVar x t)) =
      -((similarityVar x t - V (similarityVar x t)) / (2 * t)) * ΘM' (similarityVar x t) := by
    field_simp [hsq, ht_ne]; rw [htsq]; ring
  rw [hconv]
  constructor <;> intro h
  · have hmul : p.κM * d2 + 2 * p.Γ (ΘM (similarityVar x t)) *
        (similarityVar x t - V (similarityVar x t)) * ΘM' (similarityVar x t) =
        (4 * t) * (p.κM * (1 / (4 * t) * d2) - p.Γ (ΘM (similarityVar x t)) *
          (-((similarityVar x t - V (similarityVar x t)) / (2 * t)) *
            ΘM' (similarityVar x t))) := by field_simp [ht_ne]; ring
    rw [hmul, h, sub_self, mul_zero]
  · have h4t : p.κM * (1 / (4 * t) * d2) - p.Γ (ΘM (similarityVar x t)) *
        (-((similarityVar x t - V (similarityVar x t)) / (2 * t)) * ΘM' (similarityVar x t)) =
        (1 / (4 * t)) * (p.κM * d2 + 2 * p.Γ (ΘM (similarityVar x t)) *
          (similarityVar x t - V (similarityVar x t)) * ΘM' (similarityVar x t)) := by
      field_simp [ht_ne]; ring
    linarith [show p.κM * (1 / (4 * t) * d2) - p.Γ (ΘM (similarityVar x t)) *
      (-((similarityVar x t - V (similarityVar x t)) / (2 * t)) * ΘM' (similarityVar x t)) = 0 by
      rw [h4t, h, mul_zero]]

/-- Eliminated mushy similarity velocity field:
$V(\eta) = \frac{\rho_T \kappa^{\mathrm{M}}}{2\rho^{\mathrm{L}}\rho^{\mathrm{S}} A}
\left[\Theta'_{\mathrm{M}}(\lambda_s) - \Theta'_{\mathrm{M}}(\eta)\right]$. -/
noncomputable def unmatchedVelocityElim (p : ThermophysicalParams) (lambdas : ℝ)
    (ΘM' : ℝ → ℝ) (η : ℝ) : ℝ :=
  (p.ρT * p.κM / (2 * p.ρL * p.ρS * p.effectiveHeatCap)) * (ΘM' lambdas - ΘM' η)

/-- Unfolding identity for `unmatchedVelocityElim`. -/
lemma unmatchedVelocityElim_def (p : ThermophysicalParams) (lambdas : ℝ) (ΘM' : ℝ → ℝ) (η : ℝ) :
    unmatchedVelocityElim p lambdas ΘM' η =
      (p.ρT * p.κM / (2 * p.ρL * p.ρS * p.effectiveHeatCap)) * (ΘM' lambdas - ΘM' η) := by rfl

/-- Vanishing of the eliminated mushy similarity velocity at $\eta = \lambda_s$. -/
@[simp] lemma unmatchedVelocityElim_lambdas (p : ThermophysicalParams) (lambdas : ℝ)
    (ΘM' : ℝ → ℝ) : unmatchedVelocityElim p lambdas ΘM' lambdas = 0 := by
  rw [unmatchedVelocityElim_def, sub_self, mul_zero]

/-- Exact derivative identity for the mushy similarity velocity: any solution of the coupled mushy
velocity and energy ODEs with $\Theta^{\mathrm{M}}(\eta) \in [T^{\mathrm{sol}}, T^{\mathrm{liq}}]$
satisfies $V'(\eta) = -\frac{\rho_T \kappa^{\mathrm{M}}}{2\rho^{\mathrm{L}}\rho^{\mathrm{S}} A}
\Theta''_{\mathrm{M}}(\eta)$, derived without dividing by $\Theta'_{\mathrm{M}}(\eta)$. -/
theorem velocity_deriv_eq_of_coupled_ode (p : ThermophysicalParams) {ΘM η Vη dV dΘ d2Θ : ℝ}
    (hΘ_mem : ΘM ∈ Icc p.Tsol p.Tliq)
    (hvel : dV = (p.ρT / p.mushyDensity ΘM) * dΘ * (η - Vη))
    (henergy : p.κM * d2Θ + 2 * p.Γ ΘM * (η - Vη) * dΘ = 0) :
    dV = -(p.ρT * p.κM / (2 * p.ρL * p.ρS * p.effectiveHeatCap)) * d2Θ := by
  have hρ_ne := (p.mushyDensity_pos hΘ_mem.1 hΘ_mem.2).ne'
  have hden_ne : 2 * p.ρL * p.ρS * p.effectiveHeatCap ≠ 0 :=
    (mul_pos (mul_pos (mul_pos (by norm_num) p.hρL) p.hρS) p.effectiveHeatCap_pos).ne'
  have hprod : 2 * p.ρL * p.ρS * p.effectiveHeatCap * dV =
      2 * (p.Γ ΘM * p.mushyDensity ΘM) * ((p.ρT / p.mushyDensity ΘM) * dΘ * (η - Vη)) := by
    rw [← hvel, p.Γ_mul_mushyDensity hΘ_mem.1 hΘ_mem.2]; ring
  have hmul : 2 * (p.Γ ΘM * p.mushyDensity ΘM) * ((p.ρT / p.mushyDensity ΘM) * dΘ * (η - Vη)) =
      p.ρT * (2 * p.Γ ΘM * (η - Vη) * dΘ) := by field_simp [hρ_ne]
  have hlin : 2 * p.ρL * p.ρS * p.effectiveHeatCap * dV = -(p.ρT * p.κM * d2Θ) := by
    rw [hprod, hmul, show 2 * p.Γ ΘM * (η - Vη) * dΘ = -(p.κM * d2Θ) by linarith]; ring
  rw [eq_comm, neg_mul, neg_eq_iff_eq_neg, div_mul_eq_mul_div, div_eq_iff hden_ne]; linarith

/-- Exact equivalence between the coupled mushy velocity–energy ODE system with
$V(\lambda_s) = 0$ and the velocity-eliminated reduced mushy ODE on $[\lambda_s, \lambda_l]$,
proved without dividing by $\Theta'_{\mathrm{M}}$. -/
theorem coupled_unmatched_ode_iff_reduced (p : ThermophysicalParams) {lambdas lambdal : ℝ}
    (hlam : lambdas < lambdal) {ΘM ΘM' ΘM'' V V' : ℝ → ℝ}
    (hΘ_mem : ∀ η ∈ Ioo lambdas lambdal, ΘM η ∈ Icc p.Tsol p.Tliq)
    (hV_cont : ContinuousOn V (Icc lambdas lambdal))
    (hV_deriv : ∀ η ∈ Ioo lambdas lambdal, HasDerivAt V (V' η) η)
    (hΘ'_cont : ContinuousOn ΘM' (Icc lambdas lambdal))
    (hΘ'_deriv : ∀ η ∈ Ioo lambdas lambdal, HasDerivAt ΘM' (ΘM'' η) η) :
    (V lambdas = 0 ∧
      (∀ η ∈ Ioo lambdas lambdal,
        V' η = (p.ρT / p.mushyDensity (ΘM η)) * ΘM' η * (η - V η)) ∧
      (∀ η ∈ Ioo lambdas lambdal,
        p.κM * ΘM'' η + 2 * p.Γ (ΘM η) * (η - V η) * ΘM' η = 0)) ↔
    ((∀ η ∈ Icc lambdas lambdal, V η = unmatchedVelocityElim p lambdas ΘM' η) ∧
      (∀ η ∈ Ioo lambdas lambdal, p.κM * ΘM'' η + 2 * p.Γ (ΘM η) *
        (η - unmatchedVelocityElim p lambdas ΘM' η) * ΘM' η = 0)) := by
  let c : ℝ := p.ρT * p.κM / (2 * p.ρL * p.ρS * p.effectiveHeatCap)
  have hden_ne : 2 * p.ρL * p.ρS * p.effectiveHeatCap ≠ 0 :=
    (mul_pos (mul_pos (mul_pos (by norm_num) p.hρL) p.hρS) p.effectiveHeatCap_pos).ne'
  constructor
  · rintro ⟨hV0, hvel, henergy⟩
    have hV'_eq : ∀ η ∈ Ioo lambdas lambdal, V' η = -c * ΘM'' η := fun η hη ↦
      velocity_deriv_eq_of_coupled_ode p (hΘ_mem η hη) (hvel η hη) (henergy η hη)
    let g : ℝ → ℝ := fun η ↦ V η + c * ΘM' η
    have hg_cont : ContinuousOn g (Icc lambdas lambdal) :=
      hV_cont.add (continuousOn_const.mul hΘ'_cont)
    have hg_deriv : ∀ η ∈ Ioo lambdas lambdal, HasDerivAt g 0 η := fun η hη ↦ by
      convert (hV_deriv η hη).add ((hΘ'_deriv η hη).const_mul c) using 1
      rw [hV'_eq η hη]; ring
    have hV_elim : ∀ η ∈ Icc lambdas lambdal, V η = unmatchedVelocityElim p lambdas ΘM' η := by
      intro η hη
      have hconst := eq_of_continuousOn_deriv_zero hη.1 (hg_cont.mono (Icc_subset_Icc_right hη.2))
        (fun z hz ↦
          (hg_deriv z ⟨hz.1, hz.2.trans_le hη.2⟩).differentiableAt.differentiableWithinAt)
        (fun z hz ↦ (hg_deriv z ⟨hz.1, hz.2.trans_le hη.2⟩).deriv)
      dsimp only [g] at hconst; rw [hV0, zero_add] at hconst
      rw [unmatchedVelocityElim_def]; change V η = c * (ΘM' lambdas - ΘM' η); linarith
    exact ⟨hV_elim, fun η hη ↦ hV_elim η (Ioo_subset_Icc_self hη) ▸ henergy η hη⟩
  · rintro ⟨hV_elim, hred⟩
    have hV0 : V lambdas = 0 := by
      rw [hV_elim lambdas ⟨le_rfl, hlam.le⟩, unmatchedVelocityElim_lambdas]
    have henergy : ∀ η ∈ Ioo lambdas lambdal,
        p.κM * ΘM'' η + 2 * p.Γ (ΘM η) * (η - V η) * ΘM' η = 0 := fun η hη ↦ by
      rw [hV_elim η (Ioo_subset_Icc_self hη)]; exact hred η hη
    refine ⟨hV0, fun η hη ↦ ?_, henergy⟩
    have hev : V =ᶠ[𝓝 η] unmatchedVelocityElim p lambdas ΘM' := by
      filter_upwards [Ioo_mem_nhds hη.1 hη.2] with z hz using hV_elim z (Ioo_subset_Icc_self hz)
    have hd1 : HasDerivAt (unmatchedVelocityElim p lambdas ΘM') (V' η) η :=
      (hV_deriv η hη).congr_of_eventuallyEq hev.symm
    have hd2 : HasDerivAt (unmatchedVelocityElim p lambdas ΘM') (-c * ΘM'' η) η := by
      convert ((hasDerivAt_const η (ΘM' lambdas)).sub (hΘ'_deriv η hη)).const_mul c using 1
      · funext z; exact (unmatchedVelocityElim_def p lambdas ΘM' z).symm
      · ring
    have hρ_ne := (p.mushyDensity_pos (hΘ_mem η hη).1 (hΘ_mem η hη).2).ne'
    have hκ_mul : p.κM * ΘM'' η = -(2 * p.Γ (ΘM η) * (η - V η) * ΘM' η) := by
      linarith [henergy η hη]
    rw [hd1.unique hd2]; dsimp only [c]
    rw [show -(p.ρT * p.κM / (2 * p.ρL * p.ρS * p.effectiveHeatCap)) * ΘM'' η =
      -(p.ρT / (2 * p.ρL * p.ρS * p.effectiveHeatCap)) * (p.κM * ΘM'' η) by ring, hκ_mul, p.Γ_def]
    field_simp [hden_ne, hρ_ne, p.hρL.ne', p.hρS.ne', p.effectiveHeatCap_ne_zero]

/-- Any $C^2$ solution $\Theta^{\mathrm{M}}$ of the reduced mushy ODE induces a solution
$(\Theta^{\mathrm{M}}, V)$ of the coupled mushy ODE system via $V =
\mathrm{unmatchedVelocityElim}\ p\ \lambda_s\ \Theta'_{\mathrm{M}}$. -/
theorem coupled_ode_of_reduced_ode (p : ThermophysicalParams) {lambdas lambdal : ℝ}
    (hlam : lambdas < lambdal) {ΘM ΘM' ΘM'' : ℝ → ℝ}
    (hΘ_mem : ∀ η ∈ Ioo lambdas lambdal, ΘM η ∈ Icc p.Tsol p.Tliq)
    (hΘ'_cont : ContinuousOn ΘM' (Icc lambdas lambdal))
    (hΘ'_deriv : ∀ η ∈ Ioo lambdas lambdal, HasDerivAt ΘM' (ΘM'' η) η)
    (hred : ∀ η ∈ Ioo lambdas lambdal, p.κM * ΘM'' η + 2 * p.Γ (ΘM η) *
      (η - unmatchedVelocityElim p lambdas ΘM' η) * ΘM' η = 0) :
    let V := unmatchedVelocityElim p lambdas ΘM'
    let V' := fun η ↦ -(p.ρT * p.κM / (2 * p.ρL * p.ρS * p.effectiveHeatCap)) * ΘM'' η
    V lambdas = 0 ∧ (∀ η ∈ Ioo lambdas lambdal,
      V' η = (p.ρT / p.mushyDensity (ΘM η)) * ΘM' η * (η - V η)) ∧
    (∀ η ∈ Ioo lambdas lambdal, p.κM * ΘM'' η + 2 * p.Γ (ΘM η) * (η - V η) * ΘM' η = 0) := by
  intro V V'
  have hV_cont : ContinuousOn V (Icc lambdas lambdal) := by
    rw [show V = fun η ↦ (p.ρT * p.κM / (2 * p.ρL * p.ρS * p.effectiveHeatCap)) *
      (ΘM' lambdas - ΘM' η) from funext (unmatchedVelocityElim_def p lambdas ΘM')]
    exact continuousOn_const.mul (continuousOn_const.sub hΘ'_cont)
  have hV_deriv : ∀ η ∈ Ioo lambdas lambdal, HasDerivAt V (V' η) η := fun η hη ↦ by
    convert ((hasDerivAt_const η (ΘM' lambdas)).sub (hΘ'_deriv η hη)).const_mul
      (p.ρT * p.κM / (2 * p.ρL * p.ρS * p.effectiveHeatCap)) using 1
    · funext z; exact (unmatchedVelocityElim_def p lambdas ΘM' z).symm
    · dsimp only [V']; ring
  exact (coupled_unmatched_ode_iff_reduced p hlam hΘ_mem hV_cont hV_deriv hΘ'_cont
    hΘ'_deriv).mpr ⟨fun _ _ ↦ rfl, hred⟩

/-! ### 2. Integrating-Factor Positivity, Monotonicity, and Interfacial Velocity -/

/-- Integrating-factor constancy identity for the reduced mushy ODE:
$\exp\!\left(\int_{\lambda_s}^\eta \frac{2\Gamma(\Theta^{\mathrm{M}}(\xi))}{\kappa^{\mathrm{M}}}
(\xi - V(\xi))\,\mathrm{d}\xi\right) \Theta'_{\mathrm{M}}(\eta) = \Theta'_{\mathrm{M}}(\lambda_s)$
for all $\eta \in [\lambda_s, \lambda_l]$. -/
theorem exp_integral_mul_thetaM_deriv_eq (p : ThermophysicalParams) {lambdas lambdal : ℝ}
    (hlam : lambdas < lambdal) {ΘM ΘM' ΘM'' : ℝ → ℝ}
    (hΘ_cont : ContinuousOn ΘM (Icc lambdas lambdal))
    (hΘ'_cont : ContinuousOn ΘM' (Icc lambdas lambdal))
    (hΘ'_deriv : ∀ η ∈ Ioo lambdas lambdal, HasDerivAt ΘM' (ΘM'' η) η)
    (hΘ_mem : ∀ η ∈ Icc lambdas lambdal, ΘM η ∈ Icc p.Tsol p.Tliq)
    (hred : ∀ η ∈ Ioo lambdas lambdal, p.κM * ΘM'' η + 2 * p.Γ (ΘM η) *
      (η - unmatchedVelocityElim p lambdas ΘM' η) * ΘM' η = 0) :
    ∀ η ∈ Icc lambdas lambdal,
      Real.exp (∫ ξ in lambdas..η, (2 * p.Γ (ΘM ξ) / p.κM) *
        (ξ - unmatchedVelocityElim p lambdas ΘM' ξ)) * ΘM' η = ΘM' lambdas := by
  let q : ℝ → ℝ := fun ξ ↦
    (2 * p.Γ (ΘM ξ) / p.κM) * (ξ - unmatchedVelocityElim p lambdas ΘM' ξ)
  have hρ_cont : ContinuousOn (fun ξ ↦ p.mushyDensity (ΘM ξ)) (Icc lambdas lambdal) := by
    rw [show (fun ξ ↦ p.mushyDensity (ΘM ξ)) = fun ξ ↦ p.ρS + p.ρT * (ΘM ξ - p.Tsol) from
      funext fun ξ ↦ p.mushyDensity_def (ΘM ξ)]
    exact continuousOn_const.add (continuousOn_const.mul (hΘ_cont.sub continuousOn_const))
  have hΓ_cont : ContinuousOn (fun ξ ↦ p.Γ (ΘM ξ)) (Icc lambdas lambdal) := by
    rw [show (fun ξ ↦ p.Γ (ΘM ξ)) = fun ξ ↦
      p.ρL * p.ρS * p.effectiveHeatCap / p.mushyDensity (ΘM ξ) from
      funext fun ξ ↦ p.Γ_def (ΘM ξ)]
    exact continuousOn_const.div hρ_cont fun ξ hξ ↦
      (p.mushyDensity_pos (hΘ_mem ξ hξ).1 (hΘ_mem ξ hξ).2).ne'
  have hV_cont : ContinuousOn (unmatchedVelocityElim p lambdas ΘM') (Icc lambdas lambdal) := by
    rw [show unmatchedVelocityElim p lambdas ΘM' = fun ξ ↦
      (p.ρT * p.κM / (2 * p.ρL * p.ρS * p.effectiveHeatCap)) * (ΘM' lambdas - ΘM' ξ) from
      funext (unmatchedVelocityElim_def p lambdas ΘM')]
    exact continuousOn_const.mul (continuousOn_const.sub hΘ'_cont)
  have hq_cont : ContinuousOn q (Icc lambdas lambdal) :=
    ((continuousOn_const.mul hΓ_cont).div_const p.κM).mul (continuousOn_id.sub hV_cont)
  let P : ℝ → ℝ := fun η ↦ ∫ ξ in lambdas..η, q ξ
  have hP_cont : ContinuousOn P (Icc lambdas lambdal) := by
    simpa only [uIcc_of_le hlam.le] using intervalIntegral.continuousOn_primitive_interval'
      (hq_cont.intervalIntegrable_of_Icc hlam.le) left_mem_uIcc
  have hF_cont : ContinuousOn (fun η ↦ Real.exp (P η) * ΘM' η) (Icc lambdas lambdal) :=
    (Real.continuous_exp.comp_continuousOn hP_cont).mul hΘ'_cont
  have hF_deriv : ∀ η ∈ Ioo lambdas lambdal,
      HasDerivAt (fun z ↦ Real.exp (P z) * ΘM' z) 0 η := fun η hη ↦ by
    have hP_deriv : HasDerivAt P (q η) η := intervalIntegral.integral_hasDerivAt_right
      ((hq_cont.mono (Icc_subset_Icc_right hη.2.le)).intervalIntegrable_of_Icc hη.1.le)
      ((hq_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter
        isOpen_Ioo (μ := volume) η hη)
      (hq_cont.continuousAt (Icc_mem_nhds hη.1 hη.2))
    convert hP_deriv.exp.mul (hΘ'_deriv η hη) using 1
    have hode_η : ΘM'' η + q η * ΘM' η = 0 := by
      have := hred η hη; dsimp only [q]; field_simp [p.hκM.ne'] at this ⊢; linarith
    linarith [show Real.exp (P η) * (ΘM'' η + q η * ΘM' η) = 0 by rw [hode_η, mul_zero]]
  intro η hη
  have hconst := eq_of_continuousOn_deriv_zero hη.1 (hF_cont.mono (Icc_subset_Icc_right hη.2))
    (fun z hz ↦ (hF_deriv z ⟨hz.1, hz.2.trans_le hη.2⟩).differentiableAt.differentiableWithinAt)
    (fun z hz ↦ (hF_deriv z ⟨hz.1, hz.2.trans_le hη.2⟩).deriv)
  exact hconst.trans (by dsimp only [P]; rw [intervalIntegral.integral_same, Real.exp_zero,
    one_mul])

/-- Strict positivity of `thetaSolidDeriv` everywhere on $\mathbb{R}$ when $\lambda_s > 0$. -/
theorem thetaSolidDeriv_pos (p : BoundaryTempParams) {lambdas : ℝ} (hs : 0 < lambdas) (η : ℝ) :
    0 < thetaSolidDeriv p lambdas η := by
  rw [thetaSolidDeriv_def]
  exact mul_pos (div_pos (sub_pos.mpr p.hT0) (erf_pos (div_pos hs (Real.sqrt_pos.mpr p.αS_pos))))
    (mul_pos (div_pos (by norm_num) (mul_pos (Real.sqrt_pos.mpr Real.pi_pos)
      (Real.sqrt_pos.mpr p.αS_pos))) (Real.exp_pos _))

/-- Strict positivity of $\Theta'_{\mathrm{M}}(\eta)$ everywhere on $[\lambda_s, \lambda_l]$ for
any $C^2$ solution of the reduced mushy ODE satisfying the solidus heat-flux boundary
condition. -/
theorem thetaM_deriv_pos_of_ode (p : BoundaryTempParams) {lambdas lambdal : ℝ}
    (hs : 0 < lambdas) (hlam : lambdas < lambdal) {ΘM ΘM' ΘM'' : ℝ → ℝ}
    (hΘ_cont : ContinuousOn ΘM (Icc lambdas lambdal))
    (hΘ'_cont : ContinuousOn ΘM' (Icc lambdas lambdal))
    (hΘ'_deriv : ∀ η ∈ Ioo lambdas lambdal, HasDerivAt ΘM' (ΘM'' η) η)
    (hΘ_mem : ∀ η ∈ Icc lambdas lambdal, ΘM η ∈ Icc p.Tsol p.Tliq)
    (hred : ∀ η ∈ Ioo lambdas lambdal, p.κM * ΘM'' η + 2 * p.Γ (ΘM η) *
      (η - unmatchedVelocityElim p.toThermophysicalParams lambdas ΘM' η) * ΘM' η = 0)
    (hfluxS : p.κS * thetaSolidDeriv p lambdas lambdas = p.κM * ΘM' lambdas) :
    ∀ η ∈ Icc lambdas lambdal, 0 < ΘM' η := by
  have hΘ'_pos0 : 0 < ΘM' lambdas := by
    nlinarith [p.hκM, mul_pos p.hκS (thetaSolidDeriv_pos p hs lambdas)]
  intro η hη
  have hmul := exp_integral_mul_thetaM_deriv_eq p.toThermophysicalParams hlam hΘ_cont hΘ'_cont
    hΘ'_deriv hΘ_mem hred η hη
  nlinarith [Real.exp_pos (∫ ξ in lambdas..η, (2 * p.Γ (ΘM ξ) / p.κM) *
    (ξ - unmatchedVelocityElim p.toThermophysicalParams lambdas ΘM' ξ))]

/-- Strict monotonicity of $\Theta^{\mathrm{M}}$ on $[\lambda_s, \lambda_l]$ for any $C^2$
solution of the reduced mushy ODE satisfying the solidus heat-flux boundary condition. -/
theorem strictMonoOn_thetaM_of_ode (p : BoundaryTempParams) {lambdas lambdal : ℝ}
    (hs : 0 < lambdas) (hlam : lambdas < lambdal) {ΘM ΘM' ΘM'' : ℝ → ℝ}
    (hΘ_cont : ContinuousOn ΘM (Icc lambdas lambdal))
    (hΘ_deriv : ∀ η ∈ Ioo lambdas lambdal, HasDerivAt ΘM (ΘM' η) η)
    (hΘ'_cont : ContinuousOn ΘM' (Icc lambdas lambdal))
    (hΘ'_deriv : ∀ η ∈ Ioo lambdas lambdal, HasDerivAt ΘM' (ΘM'' η) η)
    (hΘ_mem : ∀ η ∈ Icc lambdas lambdal, ΘM η ∈ Icc p.Tsol p.Tliq)
    (hred : ∀ η ∈ Ioo lambdas lambdal, p.κM * ΘM'' η + 2 * p.Γ (ΘM η) *
      (η - unmatchedVelocityElim p.toThermophysicalParams lambdas ΘM' η) * ΘM' η = 0)
    (hfluxS : p.κS * thetaSolidDeriv p lambdas lambdas = p.κM * ΘM' lambdas) :
    StrictMonoOn ΘM (Icc lambdas lambdal) := by
  have hpos := thetaM_deriv_pos_of_ode p hs hlam hΘ_cont hΘ'_cont hΘ'_deriv hΘ_mem hred hfluxS
  refine strictMonoOn_of_deriv_pos (convex_Icc lambdas lambdal) hΘ_cont fun η hη ↦ ?_
  rw [interior_Icc] at hη; rw [(hΘ_deriv η hη).deriv]; exact hpos η (Ioo_subset_Icc_self hη)

/-- Existence and uniqueness of the melting isotherm coordinate $\lambda_m \in (\lambda_s,
\lambda_l)$ solving $\Theta^{\mathrm{M}}(\lambda_m) = T_m$ for any $C^2$ solution of the reduced
mushy ODE satisfying $\Theta^{\mathrm{M}}(\lambda_s) = T^{\mathrm{sol}}$,
$\Theta^{\mathrm{M}}(\lambda_l) = T^{\mathrm{liq}}$, and the solidus flux condition. -/
theorem existsUnique_lambdaM_of_ode (p : BoundaryTempParams) {lambdas lambdal : ℝ}
    (hs : 0 < lambdas) (hlam : lambdas < lambdal) {ΘM ΘM' ΘM'' : ℝ → ℝ}
    (hΘ_cont : ContinuousOn ΘM (Icc lambdas lambdal))
    (hΘ_deriv : ∀ η ∈ Ioo lambdas lambdal, HasDerivAt ΘM (ΘM' η) η)
    (hΘ'_cont : ContinuousOn ΘM' (Icc lambdas lambdal))
    (hΘ'_deriv : ∀ η ∈ Ioo lambdas lambdal, HasDerivAt ΘM' (ΘM'' η) η)
    (hΘ_mem : ∀ η ∈ Icc lambdas lambdal, ΘM η ∈ Icc p.Tsol p.Tliq)
    (hred : ∀ η ∈ Ioo lambdas lambdal, p.κM * ΘM'' η + 2 * p.Γ (ΘM η) *
      (η - unmatchedVelocityElim p.toThermophysicalParams lambdas ΘM' η) * ΘM' η = 0)
    (hbcS : ΘM lambdas = p.Tsol) (hbcL : ΘM lambdal = p.Tliq)
    (hfluxS : p.κS * thetaSolidDeriv p lambdas lambdas = p.κM * ΘM' lambdas) :
    ∃! lambdam : ℝ, lambdam ∈ Ioo lambdas lambdal ∧ ΘM lambdam = p.Tm := by
  have hmono :=
    strictMonoOn_thetaM_of_ode p hs hlam hΘ_cont hΘ_deriv hΘ'_cont hΘ'_deriv hΘ_mem hred hfluxS
  obtain ⟨lambdam, hmem, heq⟩ := intermediate_value_Icc hlam.le hΘ_cont
    (show p.Tm ∈ Icc (ΘM lambdas) (ΘM lambdal) by
      rw [hbcS, hbcL]; exact ⟨p.hTm_lo.le, p.hTm_hi.le⟩)
  have h_ioo : lambdam ∈ Ioo lambdas lambdal :=
    ⟨lt_of_le_of_ne hmem.1 fun h ↦ by rw [← h, hbcS] at heq; linarith [p.hTm_lo],
      lt_of_le_of_ne hmem.2 fun h ↦ by rw [h, hbcL] at heq; linarith [p.hTm_hi]⟩
  exact ⟨lambdam, ⟨h_ioo, heq⟩, fun _ ⟨hη, hη_eq⟩ ↦
    hmono.injOn (Ioo_subset_Icc_self hη) hmem (hη_eq.trans heq.symm)⟩

/-- Exact formula for the liquid velocity constant $V_l$ in terms of the solidus and liquidus
heat-flux difference: $V_l = \frac{\rho_T}{2\rho^{\mathrm{L}}\rho^{\mathrm{S}} A}
\left(\kappa^{\mathrm{S}} \Theta^{\mathrm{S}}_\eta(\lambda_s) - \kappa^{\mathrm{L}}
\Theta^{\mathrm{L}}_\eta(\lambda_l)\right)$. -/
theorem liquidVelocity_eq_flux_diff (p : BoundaryTempParams) {lambdas lambdal Vl : ℝ}
    {ΘM' : ℝ → ℝ} (hVl : Vl = unmatchedVelocityElim p.toThermophysicalParams lambdas ΘM' lambdal)
    (hfluxS : p.κS * thetaSolidDeriv p lambdas lambdas = p.κM * ΘM' lambdas)
    (hfluxL : p.κL * thetaLiquidUnmatchedDeriv p lambdal Vl lambdal = p.κM * ΘM' lambdal) :
    Vl = (p.ρT / (2 * p.ρL * p.ρS * p.effectiveHeatCap)) *
      (p.κS * thetaSolidDeriv p lambdas lambdas -
        p.κL * thetaLiquidUnmatchedDeriv p lambdal Vl lambdal) := by
  calc Vl = unmatchedVelocityElim p.toThermophysicalParams lambdas ΘM' lambdal := hVl
    _ = p.ρT * p.κM / (2 * p.ρL * p.ρS * p.effectiveHeatCap) * (ΘM' lambdas - ΘM' lambdal) :=
        unmatchedVelocityElim_def _ _ _ _
    _ = p.ρT / (2 * p.ρL * p.ρS * p.effectiveHeatCap) *
        (p.κM * ΘM' lambdas - p.κM * ΘM' lambdal) := by ring
    _ = p.ρT / (2 * p.ρL * p.ρS * p.effectiveHeatCap) *
        (p.κS * thetaSolidDeriv p lambdas lambdas -
          p.κL * thetaLiquidUnmatchedDeriv p lambdal Vl lambdal) := by rw [← hfluxS, ← hfluxL]

/-- Strict positivity of $V_l$ when $\rho^{\mathrm{S}} < \rho^{\mathrm{L}}$ and the solidus heat
flux strictly exceeds the liquidus heat flux. -/
theorem liquidVelocity_pos_of_flux_diff (p : BoundaryTempParams) {lambdas lambdal Vl : ℝ}
    {ΘM' : ℝ → ℝ} (hρ : p.ρS < p.ρL)
    (hVl : Vl = unmatchedVelocityElim p.toThermophysicalParams lambdas ΘM' lambdal)
    (hfluxS : p.κS * thetaSolidDeriv p lambdas lambdas = p.κM * ΘM' lambdas)
    (hfluxL : p.κL * thetaLiquidUnmatchedDeriv p lambdal Vl lambdal = p.κM * ΘM' lambdal)
    (hgt : p.κL * thetaLiquidUnmatchedDeriv p lambdal Vl lambdal <
      p.κS * thetaSolidDeriv p lambdas lambdas) : 0 < Vl := by
  rw [liquidVelocity_eq_flux_diff p hVl hfluxS hfluxL]
  exact mul_pos (div_pos (p.ρT_pos hρ) (mul_pos (mul_pos (mul_pos (by norm_num) p.hρL) p.hρS)
    p.effectiveHeatCap_pos)) (sub_pos.mpr hgt)

/-! ### 3. Equal-Density Specialization and Mushy BVP Non-Vacuity -/

/-- Equal-density specialization: when $\rho^{\mathrm{S}} = \rho^{\mathrm{L}}$, the eliminated
mushy velocity field vanishes identically. -/
theorem unmatchedVelocityElim_eq_zero_of_eq_density (p : ThermophysicalParams) (hρ : p.ρS = p.ρL)
    (lambdas : ℝ) (ΘM' : ℝ → ℝ) (η : ℝ) : unmatchedVelocityElim p lambdas ΘM' η = 0 := by
  rw [unmatchedVelocityElim_def, p.ρT_eq_zero_iff.mpr hρ, zero_mul, zero_div, zero_mul]

/-- Equal-density specialization: when $\rho^{\mathrm{S}} = \rho^{\mathrm{L}}$, the liquid
velocity constant $V_l$ vanishes. -/
theorem liquidVelocity_eq_zero_of_eq_density (p : ThermophysicalParams) (hρ : p.ρS = p.ρL)
    {lambdas lambdal Vl : ℝ} {ΘM' : ℝ → ℝ}
    (hVl : Vl = unmatchedVelocityElim p lambdas ΘM' lambdal) : Vl = 0 := by
  rw [hVl, unmatchedVelocityElim_eq_zero_of_eq_density p hρ]

/-- Equal-density specialization: when $\rho^{\mathrm{S}} = \rho^{\mathrm{L}}$, the reduced mushy
ODE is equivalent to the equal-density mushy similarity ODE
$\alpha^{\mathrm{M}} \Theta''_{\mathrm{M}} + 2\eta \Theta'_{\mathrm{M}} = 0$. -/
theorem mushy_reduced_ode_eq_matched_iff_of_eq_density (p : ThermophysicalParams)
    (hρ : p.ρS = p.ρL) (lambdas : ℝ) (ΘM ΘM' : ℝ → ℝ) (d2 η : ℝ) :
    (p.κM * d2 + 2 * p.Γ (ΘM η) * (η - unmatchedVelocityElim p lambdas ΘM' η) * ΘM' η = 0) ↔
      (p.αM * d2 + 2 * η * ΘM' η = 0) := by
  rw [unmatchedVelocityElim_eq_zero_of_eq_density p hρ, sub_zero, p.Γ_eq_of_eq_density hρ,
    p.αM_def]
  have hc_ne : p.ρS * p.effectiveHeatCap ≠ 0 := (mul_pos p.hρS p.effectiveHeatCap_pos).ne'
  have hid : p.κM / (p.ρS * p.effectiveHeatCap) * d2 + 2 * η * ΘM' η =
      (1 / (p.ρS * p.effectiveHeatCap)) *
        (p.κM * d2 + 2 * (p.ρS * p.effectiveHeatCap) * η * ΘM' η) := by
    apply mul_left_cancel₀ hc_ne
    rw [mul_add, ← mul_assoc _ (p.κM / _), mul_div_cancel₀ _ hc_ne]
    rw [← mul_assoc (p.ρS * p.effectiveHeatCap) (1 / _), mul_div_cancel₀ _ hc_ne, one_mul]; ring
  constructor <;> intro h
  · rw [hid, h, mul_zero]
  · exact (mul_eq_zero.mp (hid.symm.trans h)).resolve_left (div_ne_zero one_ne_zero hc_ne)

/-- Complete mushy-region boundary-value problem specification on $[\lambda_s, \lambda_l]$ for
$(\lambda_s, \lambda_l, V_l, \Theta^{\mathrm{M}}, \Theta'_{\mathrm{M}})$. -/
def IsUnmatchedMushyBvpSol (p : BoundaryTempParams) (lambdas lambdal Vl : ℝ)
    (ΘM ΘM' : ℝ → ℝ) : Prop :=
  0 < lambdas ∧ lambdas < lambdal ∧
  ContinuousOn ΘM (Icc lambdas lambdal) ∧ ContinuousOn ΘM' (Icc lambdas lambdal) ∧
  (∀ η ∈ Ioo lambdas lambdal, HasDerivAt ΘM (ΘM' η) η) ∧
  (∀ η ∈ Ioo lambdas lambdal, DifferentiableAt ℝ ΘM' η) ∧
  (∀ η ∈ Icc lambdas lambdal, ΘM η ∈ Icc p.Tsol p.Tliq) ∧
  (∀ η ∈ Ioo lambdas lambdal, p.κM * deriv ΘM' η + 2 * p.Γ (ΘM η) *
    (η - unmatchedVelocityElim p.toThermophysicalParams lambdas ΘM' η) * ΘM' η = 0) ∧
  Vl = unmatchedVelocityElim p.toThermophysicalParams lambdas ΘM' lambdal ∧
  ΘM lambdas = p.Tsol ∧ ΘM lambdal = p.Tliq ∧
  p.κS * thetaSolidDeriv p lambdas lambdas = p.κM * ΘM' lambdas ∧
  p.κL * thetaLiquidUnmatchedDeriv p lambdal Vl lambdal = p.κM * ΘM' lambdal

/-- Unfolding identity for `IsUnmatchedMushyBvpSol`. -/
lemma isUnmatchedMushyBvpSol_def (p : BoundaryTempParams) (lambdas lambdal Vl : ℝ)
    (ΘM ΘM' : ℝ → ℝ) :
    IsUnmatchedMushyBvpSol p lambdas lambdal Vl ΘM ΘM' =
      (0 < lambdas ∧ lambdas < lambdal ∧
      ContinuousOn ΘM (Icc lambdas lambdal) ∧ ContinuousOn ΘM' (Icc lambdas lambdal) ∧
      (∀ η ∈ Ioo lambdas lambdal, HasDerivAt ΘM (ΘM' η) η) ∧
      (∀ η ∈ Ioo lambdas lambdal, DifferentiableAt ℝ ΘM' η) ∧
      (∀ η ∈ Icc lambdas lambdal, ΘM η ∈ Icc p.Tsol p.Tliq) ∧
      (∀ η ∈ Ioo lambdas lambdal, p.κM * deriv ΘM' η + 2 * p.Γ (ΘM η) *
        (η - unmatchedVelocityElim p.toThermophysicalParams lambdas ΘM' η) * ΘM' η = 0) ∧
      Vl = unmatchedVelocityElim p.toThermophysicalParams lambdas ΘM' lambdal ∧
      ΘM lambdas = p.Tsol ∧ ΘM lambdal = p.Tliq ∧
      p.κS * thetaSolidDeriv p lambdas lambdas = p.κM * ΘM' lambdas ∧
      p.κL * thetaLiquidUnmatchedDeriv p lambdal Vl lambdal = p.κM * ΘM' lambdal) := by rfl

/-- Any equal-density similarity root yields an inhabitant of `IsUnmatchedMushyBvpSol` with
$V_l = 0$, $\Theta^{\mathrm{M}} = \mathrm{thetaMush}$, and
$\Theta'_{\mathrm{M}} = \mathrm{thetaMushDeriv}$. -/
theorem isUnmatchedMushyBvpSol_of_eq_density (p : BoundaryTempParams) (hρ : p.ρS = p.ρL)
    {lambdas lambdal : ℝ}
    (hroot : IsMatchedTranscendentalRoot p.toThermophysicalParams p.T0 p.Ti lambdas lambdal) :
    IsUnmatchedMushyBvpSol p lambdas lambdal 0
      (thetaMush p lambdas lambdal) (thetaMushDeriv p lambdas lambdal) := by
  have hroot' := hroot; rw [isMatchedTranscendentalRoot_def] at hroot'
  have hs : 0 < lambdas := hroot'.1; have hlam : lambdas < lambdal := hroot'.2.1
  have hflux := (flux_continuity_matched_iff p hs hlam).mpr hroot
  rw [(hasDerivAt_thetaSolid p lambdas lambdas).deriv,
    (hasDerivAt_thetaMush p lambdas lambdal lambdas).deriv,
    (hasDerivAt_thetaMush p lambdas lambdal lambdal).deriv,
    (hasDerivAt_thetaLiquidEqual p lambdal lambdal).deriv] at hflux
  rw [isUnmatchedMushyBvpSol_def]
  refine ⟨hs, hlam,
    fun η _ ↦ (hasDerivAt_thetaMush p lambdas lambdal η).continuousAt.continuousWithinAt,
    fun η _ ↦ (hasDerivAt_thetaMushDeriv p lambdas lambdal η).continuousAt.continuousWithinAt,
    fun η _ ↦ hasDerivAt_thetaMush p lambdas lambdal η,
    fun η _ ↦ (hasDerivAt_thetaMushDeriv p lambdas lambdal η).differentiableAt,
    fun η hη ↦ ⟨thetaMush_lambdas p lambdas lambdal ▸ (strictMono_thetaMush p hlam).monotone hη.1,
      thetaMush_lambdal p hlam ▸ (strictMono_thetaMush p hlam).monotone hη.2⟩,
    fun η _ ↦ (mushy_reduced_ode_eq_matched_iff_of_eq_density p.toThermophysicalParams hρ
      lambdas _ _ _ _).mpr (thetaMush_satisfies_ode p lambdas lambdal η),
    (unmatchedVelocityElim_eq_zero_of_eq_density p.toThermophysicalParams hρ lambdas
      (thetaMushDeriv p lambdas lambdal) lambdal).symm,
    thetaMush_lambdas p lambdas lambdal, thetaMush_lambdal p hlam, hflux.1, ?_⟩
  rw [thetaLiquidUnmatchedDeriv_eq_zero_vel]; exact hflux.2.symm

/-- Joint non-vacuity of `IsUnmatchedMushyBvpSol` on the equal-density aluminum benchmark
`aluminumEqualDensity` for every $\Delta T \in (0, 90)$. -/
theorem aluminumEqualDensity_isUnmatchedMushyBvpSol (ΔT : ℝ) (hΔT : 0 < ΔT) (hΔT_lt : ΔT < 90) :
    ∃ lambdas lambdal : ℝ,
      IsUnmatchedMushyBvpSol (aluminumEqualDensity ΔT hΔT hΔT_lt) lambdas lambdal 0
        (thetaMush (aluminumEqualDensity ΔT hΔT hΔT_lt) lambdas lambdal)
        (thetaMushDeriv (aluminumEqualDensity ΔT hΔT hΔT_lt) lambdas lambdal) := by
  let p := aluminumEqualDensity ΔT hΔT hΔT_lt
  obtain ⟨pair, hroot, _⟩ := aluminumEqualDensity_has_unique_similarity_root ΔT hΔT hΔT_lt
  exact ⟨pair.1, pair.2,
    isUnmatchedMushyBvpSol_of_eq_density p (aluminumEqualDensity_eq_density ΔT hΔT hΔT_lt)
      hroot.1⟩

end Papers.arxiv_2608_00960
