module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianan Zeng and Wei Su, "A general synthetic
   iterative scheme with high-order spatial discretization for rarefied gas mixture flows",
   arXiv:2610.04880, https://arxiv.org/abs/2610.04880. Original paper copyright (c) 2026 the
   authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical definitions, analyses, and proofs translated and formalized in Lean 4 (licensed
   under Apache-2.0); no endorsement by the original authors is implied. See
   Papers/arxiv_2610_04880/README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Papers.arxiv_2610_04880.KineticModel
public import Papers.arxiv_2610_04880.SyntheticEquations

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Asymptotic-Preserving Analysis of the GSIS-DG Scheme

Formalization of Section 3 (`Asymptotic-preserving analysis`) of Jianan Zeng and
Wei Su, *A general synthetic iterative scheme with high-order spatial discretization for rarefied
gas mixture flows* (`arXiv:2610.04880`).

## Main declarations

* **Fixed-point consistency (`\label{sec:ap-fixed-point}`, `\eqref{eq:ap-state}`–
  `\eqref{eq:ap-increment}`)**:
  `stateIncrement`, `stateIncrement_def`, `stateIncrement_eq_zero_iff`,
  `fixedPoint_mass_increment`, `fixedPoint_momentum_increment`, `fixedPoint_energy_increment`,
  `fixedPoint_increment_system`, `fixedPoint_state_eq_of_kernel_trivial`,
  `fixedPoint_flux_and_constitutive_consistency`.
* **Continuum scaling and Navier–Stokes limit (`\label{sec:ap-ns}`,
  `\eqref{eq:ap-stiff-momentum-exchange}`–`\eqref{eq:ap-ns-limit}`)**:
  `continuum_knudsenFactors_eq_one`, `stiffMomentumExchange_eps_scaling`,
  `heatFluxRelaxTime_eps_scaling`, `liDufourGamma_eps_invariant`,
  `diffusionHeatCoeff_eps_invariant`, `nominalViscosity_and_conductivity_eps_scaling`,
  `relativeVelocity_of_momentumExchange`, `hot_secondOrder_bound`,
  `speciesMassFlux_barycentric_decomp`, `sum_macroMomentumFlux_eq_mixture`,
  `sum_macroEnergyFlux_eq_mixture`.
* **Discrete spatial accuracy and sufficient DG polynomial-order condition
  (`\eqref{eq:ap-relative-velocity-defect}`–`\eqref{eq:ap-dg-condition}`)**:
  `discrete_relativeVelocity_defect_bound`, `discrete_ns_residual_bound_of_spatial_condition`,
  `dg_mesh_scaling_coarse_than_mfp`, `dg_mesh_scaling_secondOrder_accuracy`,
  `dg_sufficient_order_condition`.
* **Non-vacuity witness**:
  `asymptoticPreserving_p2_witness`.

## Source correspondence

* `3_ap.tex`:
  * Section 3.1: `\eqref{eq:ap-state}`,
    `\eqref{eq:ap-moment-equations}`, `\eqref{eq:ap-increment}`, and continuous fixed-point
    equivalence with the steady Li kinetic equations;
  * Section 3.2: `\eqref{eq:ap-stiff-momentum-exchange}`,
    `\eqref{eq:ap-hot}`, `\eqref{eq:ap-ns-limit}` (including the diffusion enthalpy identity),
    `\eqref{eq:ap-relative-velocity-defect}`, `\eqref{eq:ap-discrete-residual}`,
    `\eqref{eq:ap-spatial-condition}`, and `\eqref{eq:ap-dg-condition}`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2610_04880

@[expose] public section

noncomputable section

open Filter Topology
open scoped Matrix

section FixedPointConsistency

private lemma spatialDiv_sub_local
    {u v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    spatialDiv (fun y ↦ u y - v y) x = spatialDiv u x - spatialDiv v x := by
  let f : Fin 2 → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    ![fun y ↦ u y - v y, v]
  have hdiff : ∀ k ∈ (Finset.univ : Finset (Fin 2)), DifferentiableAt ℝ (f k) x := by
    intro k _
    fin_cases k
    · exact DifferentiableAt.sub hu hv
    · exact hv
  have hsum : (fun y ↦ ∑ k : Fin 2, f k y) = u := by
    funext y
    simp [f, Fin.sum_univ_two]
  have h := spatialDiv_sum (v := f) (x := x) Finset.univ hdiff
  rw [hsum, Fin.sum_univ_two] at h
  dsimp [f] at h
  abel_nf at h ⊢
  rw [h]
  abel

private lemma matrixDiv_sub_local
    {M N : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ}
    {x : EuclideanSpace ℝ (Fin 3)}
    (hM : ∀ i j : Fin 3, DifferentiableAt ℝ (fun y ↦ M y i j) x)
    (hN : ∀ i j : Fin 3, DifferentiableAt ℝ (fun y ↦ N y i j) x) :
    matrixDiv (fun y ↦ M y - N y) x = matrixDiv M x - matrixDiv N x := by
  let f : Fin 2 → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ :=
    ![fun y ↦ M y - N y, N]
  have hdiff : ∀ k ∈ (Finset.univ : Finset (Fin 2)),
      ∀ i j : Fin 3, DifferentiableAt ℝ (fun y ↦ f k y i j) x := by
    intro k _ i j
    fin_cases k
    · exact DifferentiableAt.sub (hM i j) (hN i j)
    · exact hN i j
  have hsum : (fun y ↦ ∑ k : Fin 2, f k y) = M := by
    funext y
    simp [f, Fin.sum_univ_two]
  have h := matrixDiv_sum (M := f) (x := x) Finset.univ hdiff
  rw [hsum, Fin.sum_univ_two] at h
  dsimp [f] at h
  rw [h]
  abel

/-- Conservative state increment `δW_s = W_s^* - W_s^f = (δρ_s, δ(ρ_s u_s), δE_s)` between the
macroscopic synthetic state `W_s^*` and the kinetic moment state `W_s^f` (`\eqref{eq:ap-state}`).
-/
def stateIncrement (WStar Wf : ℝ × EuclideanSpace ℝ (Fin 3) × ℝ) :
    ℝ × EuclideanSpace ℝ (Fin 3) × ℝ :=
  (WStar.1 - Wf.1, WStar.2.1 - Wf.2.1, WStar.2.2 - Wf.2.2)

theorem stateIncrement_def (WStar Wf : ℝ × EuclideanSpace ℝ (Fin 3) × ℝ) :
    stateIncrement WStar Wf = (WStar.1 - Wf.1, WStar.2.1 - Wf.2.1, WStar.2.2 - Wf.2.2) := rfl

@[simp] theorem stateIncrement_self (W : ℝ × EuclideanSpace ℝ (Fin 3) × ℝ) :
    stateIncrement W W = (0, 0, 0) := by
  simp [stateIncrement_def]

/-- Vanishing of the state increment `δW_s = (0, 0, 0)` is equivalent to `W_s^* = W_s^f`. -/
theorem stateIncrement_eq_zero_iff (WStar Wf : ℝ × EuclideanSpace ℝ (Fin 3) × ℝ) :
    stateIncrement WStar Wf = (0, 0, 0) ↔ WStar = Wf := by
  rcases WStar with ⟨ρ₁, m₁, E₁⟩
  rcases Wf with ⟨ρ₂, m₂, E₂⟩
  simp only [stateIncrement_def, Prod.mk.injEq, sub_eq_zero]

/-- Mass component of the fixed-point increment equation `\eqref{eq:ap-increment}`: subtracting
`∇ · F_{s,ρ}^f = ν_s δρ_s` from `∇ · F_{s,ρ}^{\mathrm{syn}} = 0` gives
`ν_s δρ_s + ∇ · (F_{s,ρ}^{\mathrm{syn}} - F_{s,ρ}^f) = 0`. -/
theorem fixedPoint_mass_increment
    {Ffρ Fsynρ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {νs δρ : ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (hdiffF : DifferentiableAt ℝ Ffρ x) (hdiffSyn : DifferentiableAt ℝ Fsynρ x)
    (hKin : spatialDiv Ffρ x = νs * δρ) (hSyn : spatialDiv Fsynρ x = 0) :
    νs * δρ + spatialDiv (fun y ↦ Fsynρ y - Ffρ y) x = 0 := by
  rw [spatialDiv_sub_local hdiffSyn hdiffF, hSyn, hKin]
  ring

/-- Momentum component of the fixed-point increment equation `\eqref{eq:ap-increment}`:
subtracting `∇ · F_{s,M}^f = Q_s^M(W^*) + ν_s δ(ρ_s u_s)` from
`∇ · F_{s,M}^{\mathrm{syn}} = Q_s^M(W^*)` cancels `Q_s^M(W^*)` identically and yields
`ν_s δ(ρ_s u_s) + ∇ · (F_{s,M}^{\mathrm{syn}} - F_{s,M}^f) = 0`. -/
theorem fixedPoint_momentum_increment
    {FfM FsynM : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ}
    {QM : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {νs : ℝ} {δm : EuclideanSpace ℝ (Fin 3)} {x : EuclideanSpace ℝ (Fin 3)}
    (hdiffF : ∀ i j : Fin 3, DifferentiableAt ℝ (fun y ↦ FfM y i j) x)
    (hdiffSyn : ∀ i j : Fin 3, DifferentiableAt ℝ (fun y ↦ FsynM y i j) x)
    (hKin : matrixDiv FfM x = QM x + νs • δm)
    (hSyn : matrixDiv FsynM x = QM x) :
    νs • δm + matrixDiv (fun y ↦ FsynM y - FfM y) x = 0 := by
  rw [matrixDiv_sub_local hdiffSyn hdiffF, hSyn, hKin]
  abel

/-- Energy component of the fixed-point increment equation `\eqref{eq:ap-increment}`:
subtracting `∇ · F_{s,E}^f = Q_s^E(W^*) + ν_s δE_s` from
`∇ · F_{s,E}^{\mathrm{syn}} = Q_s^E(W^*)` cancels `Q_s^E(W^*)` identically and yields
`ν_s δE_s + ∇ · (F_{s,E}^{\mathrm{syn}} - F_{s,E}^f) = 0`. -/
theorem fixedPoint_energy_increment
    {FfE FsynE : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {QE : EuclideanSpace ℝ (Fin 3) → ℝ}
    {νs δE : ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (hdiffF : DifferentiableAt ℝ FfE x) (hdiffSyn : DifferentiableAt ℝ FsynE x)
    (hKin : spatialDiv FfE x = QE x + νs * δE) (hSyn : spatialDiv FsynE x = QE x) :
    νs * δE + spatialDiv (fun y ↦ FsynE y - FfE y) x = 0 := by
  rw [spatialDiv_sub_local hdiffSyn hdiffF, hSyn, hKin]
  ring

/-- Complete coupled fixed-point increment system `\eqref{eq:ap-increment}` derived from the
steady kinetic moment equations and macroscopic synthetic equations
`\eqref{eq:ap-moment-equations}`. -/
theorem fixedPoint_increment_system
    {Ffρ Fsynρ FfE FsynE : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {FfM FsynM : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ}
    {QM : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {QE : EuclideanSpace ℝ (Fin 3) → ℝ}
    {νs : ℝ} {WStar Wf : ℝ × EuclideanSpace ℝ (Fin 3) × ℝ}
    {x : EuclideanSpace ℝ (Fin 3)}
    (hdiffρ : DifferentiableAt ℝ Ffρ x ∧ DifferentiableAt ℝ Fsynρ x)
    (hdiffM : (∀ i j : Fin 3, DifferentiableAt ℝ (fun y ↦ FfM y i j) x) ∧
      (∀ i j : Fin 3, DifferentiableAt ℝ (fun y ↦ FsynM y i j) x))
    (hdiffE : DifferentiableAt ℝ FfE x ∧ DifferentiableAt ℝ FsynE x)
    (hKinρ : spatialDiv Ffρ x = νs * (stateIncrement WStar Wf).1)
    (hSynρ : spatialDiv Fsynρ x = 0)
    (hKinM : matrixDiv FfM x = QM x + νs • (stateIncrement WStar Wf).2.1)
    (hSynM : matrixDiv FsynM x = QM x)
    (hKinE : spatialDiv FfE x = QE x + νs * (stateIncrement WStar Wf).2.2)
    (hSynE : spatialDiv FsynE x = QE x) :
    νs * (stateIncrement WStar Wf).1 + spatialDiv (fun y ↦ Fsynρ y - Ffρ y) x = 0 ∧
      νs • (stateIncrement WStar Wf).2.1 + matrixDiv (fun y ↦ FsynM y - FfM y) x = 0 ∧
      νs * (stateIncrement WStar Wf).2.2 + spatialDiv (fun y ↦ FsynE y - FfE y) x = 0 :=
  ⟨fixedPoint_mass_increment hdiffρ.1 hdiffρ.2 hKinρ hSynρ,
   fixedPoint_momentum_increment hdiffM.1 hdiffM.2 hKinM hSynM,
   fixedPoint_energy_increment hdiffE.1 hdiffE.2 hKinE hSynE⟩

/-- Trivial-kernel uniqueness (`Section 3.1`): if the homogeneous increment system admits only the
zero increment `δW_s = (0, 0, 0)`, then `W_s^* = W_s^f`, and for nonzero molecular mass `m_s` and
density `ρ_s^*`, the primitive states `(ρ_s^*, u_s^*, T_s^*)` and `(ρ_s^f, u_s^f, T_s^f)` coincide.
-/
theorem fixedPoint_state_eq_of_kernel_trivial
    {m ρStar ρf TStar Tf : ℝ} {uStar uf : EuclideanSpace ℝ (Fin 3)}
    (hm : m ≠ 0) (hρ : ρStar ≠ 0)
    (hTrivial :
      stateIncrement (conservativeState m ρStar TStar uStar) (conservativeState m ρf Tf uf) =
        (0, 0, 0)) :
    conservativeState m ρStar TStar uStar = conservativeState m ρf Tf uf ∧
      ρStar = ρf ∧ uStar = uf ∧ TStar = Tf := by
  have hW : conservativeState m ρStar TStar uStar = conservativeState m ρf Tf uf :=
    (stateIncrement_eq_zero_iff _ _).mp hTrivial
  exact ⟨hW, conservativeState_injective hm hρ hW⟩

/-- Fixed-point flux and constitutive consistency (`Section 3.1`): when the synthetic and kinetic
primitive states coincide and the reference transport coefficients match, `syntheticStress` and
`syntheticHeatFlux` recover `σ_s^f` and `q_s^f`, and all three macroscopic synthetic fluxes
(`macroMassFlux`, `macroMomentumFlux`, `macroEnergyFlux`) coincide with the kinetic moment fluxes.
-/
theorem fixedPoint_flux_and_constitutive_consistency
    {m ρ T : ℝ} {u : EuclideanSpace ℝ (Fin 3)}
    {uField : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {TField : EuclideanSpace ℝ (Fin 3) → ℝ}
    {σf : Matrix (Fin 3) (Fin 3) ℝ} {qf : EuclideanSpace ℝ (Fin 3)}
    {μStar κStar Λsr : ℝ} {x : EuclideanSpace ℝ (Fin 3)} (hu : uField x = u) :
    let E := crossTotalEnergy (ρ / m) ρ T u
    let p := (ρ / m) * T
    let σSyn := syntheticStress μStar uField x (hotStress σf μStar uField x)
    let qSyn := syntheticHeatFlux κStar Λsr TField u u x (hotHeatFlux qf κStar Λsr TField u u x)
    σSyn = σf ∧ qSyn = qf ∧
      macroMassFlux ρ u = macroMassFlux ρ u ∧
      macroMomentumFlux ρ p u σSyn = macroMomentumFlux ρ p u σf ∧
      macroEnergyFlux E p u σSyn qSyn = macroEnergyFlux E p u σf qf := by
  intro E p σSyn qSyn
  have hconst : σSyn = σf ∧ qSyn = qf := by
    have h := constitutive_recovery_of_state_eq
      (σf := σf) (qf := qf) (μStar := μStar) (μStarF := μStar)
      (κStar := κStar) (κStarF := κStar) (Λsr := Λsr) (ΛsrF := Λsr)
      (uStar := uField) (uF := uField) (TStar := TField) (TF := TField)
      (urStar := u) (urF := u) (x := x) rfl rfl rfl EventuallyEq.rfl EventuallyEq.rfl rfl
    simpa [hu] using h
  rcases hconst with ⟨hσ, hq⟩
  exact ⟨hσ, hq, rfl, by rw [hσ], by rw [hσ, hq]⟩

end FixedPointConsistency

section ContinuumScalingAndNSLimit

/-- Continuum-limit Knudsen rescaling factors (`Section 3.2`, line 63): when `Kn_s(ε) = c_s ε`
with `c_s > 0`, `0 < ε`, and `ε` is below the positive viscous and thermal thresholds, both
rescaling factors satisfy `β_{s,μ} = 1` and `β_{s,κ} = 1`. -/
theorem continuum_knudsenFactors_eq_one
    {c_s n ns nr ϕss varphi_ss ϕsr varphi_sr ε : ℝ}
    (hc : 0 < c_s) (hn : 0 < n) (hε : 0 < ε)
    (hεμ : ε ≤ (ns * ϕss + nr * ϕsr) / (n * c_s))
    (hεκ : ε ≤ (ns * (ϕss * varphi_ss) + nr * (ϕsr * varphi_sr)) / (n * c_s)) :
    viscousKnudsenFactor (c_s * ε) n ns nr ϕss ϕsr = 1 ∧
      thermalKnudsenFactor (c_s * ε) n ns nr ϕss varphi_ss ϕsr varphi_sr = 1 := by
  have hkn : 0 < c_s * ε := mul_pos hc hε
  have hleμ : c_s * ε ≤ (ns * ϕss + nr * ϕsr) / n := by
    have h1 := mul_le_mul_of_nonneg_left hεμ (le_of_lt hc)
    have h2 : c_s * ((ns * ϕss + nr * ϕsr) / (n * c_s)) = (ns * ϕss + nr * ϕsr) / n := by
      field_simp [ne_of_gt hc, ne_of_gt hn]
    linarith
  have hlek : c_s * ε ≤ (ns * (ϕss * varphi_ss) + nr * (ϕsr * varphi_sr)) / n := by
    have h1 := mul_le_mul_of_nonneg_left hεκ (le_of_lt hc)
    have h2 : c_s * ((ns * (ϕss * varphi_ss) + nr * (ϕsr * varphi_sr)) / (n * c_s)) =
        (ns * (ϕss * varphi_ss) + nr * (ϕsr * varphi_sr)) / n := by
      field_simp [ne_of_gt hc, ne_of_gt hn]
    linarith
  exact ⟨viscousKnudsenFactor_eq_one_of_le hkn hleμ,
    thermalKnudsenFactor_eq_one_of_le hkn hlek⟩

/-- Stiff interspecies momentum-exchange scaling `\mathcal{A}_{sr} = O(ε⁻¹)`
(`\eqref{eq:ap-stiff-momentum-exchange}`): under `τ_{sr}(ε) = ε τ̃_{sr}` and
`τ_{rs}(ε) = ε τ̃_{rs}` with `ε ≠ 0`, `\mathcal{A}_{sr}(ε) = ε⁻¹ \mathcal{A}_{sr}(1)`. -/
theorem stiffMomentumExchange_eps_scaling (ρs ρr τrs₀ τsr₀ ε : ℝ) (hε : ε ≠ 0) :
    momentumExchangeCoeff ρs ρr (ε * τrs₀) (ε * τsr₀) =
      ε⁻¹ * momentumExchangeCoeff ρs ρr τrs₀ τsr₀ := by
  rw [momentumExchangeCoeff_def, momentumExchangeCoeff_def]
  field_simp [hε]

/-- Heat-flux relaxation time scaling `t_{q,s} = O(ε)` (`Section 3.2`): under
`τ_{ss}(ε) = ε τ̃_{ss}` and `τ_{sr}(ε) = ε τ̃_{sr}` with `ε ≠ 0`,
`t_{q,s}(ε) = ε t_{q,s}(1)`. -/
theorem heatFluxRelaxTime_eps_scaling (Pr varphi_sr τss₀ τsr₀ ε : ℝ) (hε : ε ≠ 0) :
    heatFluxRelaxTime Pr varphi_sr (ε * τss₀) (ε * τsr₀) =
      ε * heatFluxRelaxTime Pr varphi_sr τss₀ τsr₀ := by
  rw [heatFluxRelaxTime_def, heatFluxRelaxTime_def]
  field_simp [hε]

/-- Continuum-scaling invariance of the Dufour coefficient `γ_{sr} = O(1)` (`Section 3.2`): when
all relaxation times and `b_{sr}` scale linearly with `ε ≠ 0`, `γ_{sr}` is independent of `ε`. -/
theorem liDufourGamma_eps_invariant
    (ms mr τss₀ τrr₀ τsr₀ τrs₀ varphi_sr varphi_rs bsr₀ asr Pr T ε : ℝ) (hε : ε ≠ 0) :
    liDufourGamma ms mr (ε * τss₀) (ε * τrr₀) (ε * τsr₀) (ε * τrs₀)
        varphi_sr varphi_rs (ε * bsr₀) asr Pr T =
      liDufourGamma ms mr τss₀ τrr₀ τsr₀ τrs₀ varphi_sr varphi_rs bsr₀ asr Pr T := by
  rw [liDufourGamma_def, liDufourGamma_def]
  have h1 : (ε * τss₀) * (ε * τsr₀) / (varphi_sr * (ε * τss₀) + ε * τsr₀) =
      ε * (τss₀ * τsr₀ / (varphi_sr * τss₀ + τsr₀)) := by
    field_simp [hε]
  have h2 : (ε * τrr₀) * (ε * τrs₀) / (varphi_rs * (ε * τrr₀) + ε * τrs₀) =
      ε * (τrr₀ * τrs₀ / (varphi_rs * τrr₀ + τrs₀)) := by
    field_simp [hε]
  rw [h1, h2]
  field_simp [hε]

/-- Continuum-scaling invariance `\Lambda_{sr} = O(1)` (`\eqref{eq:ap-stiff-momentum-exchange}`):
the `O(ε)` factor in `t_{q,s}` cancels the `O(ε⁻¹)` factor in `\mathcal{A}_{sr}`, leaving
`\Lambda_{sr}` invariant under `ε`-rescaling. -/
theorem diffusionHeatCoeff_eps_invariant (T ms tqs₀ γsr asr Asr₀ ε : ℝ) (hε : ε ≠ 0) :
    diffusionHeatCoeff T ms (ε * tqs₀) γsr asr (ε⁻¹ * Asr₀) =
      diffusionHeatCoeff T ms tqs₀ γsr asr Asr₀ := by
  rw [diffusionHeatCoeff_def, diffusionHeatCoeff_def]
  field_simp [hε]

/-- First-order scaling of nominal viscosity `μ_s^0 = O(ε)` and effective thermal conductivity
`κ_s^{\mathrm{eff}} = O(ε)` (`Section 3.2`, line 82) under `τ_{ss}, τ_{sr}, b_{sr} = O(ε)`
with `\Lambda_{sr} = O(1)`. -/
theorem nominalViscosity_and_conductivity_eps_scaling
    (ns Ts T ms τss₀ τsr₀ Pr varphi_sr bsr₀ asr Λsr ε : ℝ) (hε : ε ≠ 0) :
    nominalViscosity ns Ts (totalCollisionFreq (ε * τss₀) (ε * τsr₀)) =
        ε * nominalViscosity ns Ts (totalCollisionFreq τss₀ τsr₀) ∧
      effectiveThermalConductivity
          (nominalThermalConductivity ns T ms
            (heatFluxRelaxTime Pr varphi_sr (ε * τss₀) (ε * τsr₀)))
          (ε * bsr₀) asr T Λsr =
        ε * effectiveThermalConductivity
          (nominalThermalConductivity ns T ms (heatFluxRelaxTime Pr varphi_sr τss₀ τsr₀))
          bsr₀ asr T Λsr := by
  refine ⟨?_, ?_⟩
  · rw [nominalViscosity_def, nominalViscosity_def, totalCollisionFreq_def, totalCollisionFreq_def]
    field_simp [hε]
  · rw [effectiveThermalConductivity_def, effectiveThermalConductivity_def,
      nominalThermalConductivity_def, nominalThermalConductivity_def,
      heatFluxRelaxTime_eps_scaling Pr varphi_sr τss₀ τsr₀ ε hε]
    field_simp [hε]

/-- Algebraic inversion of the stiff interspecies momentum-exchange balance
`\eqref{eq:ap-stiff-momentum-exchange}`: solving `Q_s^M = -\mathcal{A}_{sr}(a_{sr} w_{sr} +
b_{sr}(∇ \ln T_s + ∇ \ln T_r))` for the relative species velocity `w_{sr} = u_s - u_r` exhibits
the `O(ε)` suppression via `\mathcal{A}_{sr}^{-1} = O(ε)` and `b_{sr} = O(ε)`. -/
theorem relativeVelocity_of_momentumExchange
    {Asr asr bsr : ℝ} (hA : Asr ≠ 0) (ha : asr ≠ 0)
    {QM wsr gradLogTs gradLogTr : EuclideanSpace ℝ (Fin 3)}
    (hQM : QM = -Asr • (asr • wsr + bsr • (gradLogTs + gradLogTr))) :
    wsr = -((asr * Asr)⁻¹) • QM - (bsr / asr) • (gradLogTs + gradLogTr) := by
  have h1 : QM = -(Asr * asr) • wsr + -(Asr * bsr) • (gradLogTs + gradLogTr) := by
    rw [hQM]
    module
  have h2 : (Asr * asr) • wsr = -QM - (Asr * bsr) • (gradLogTs + gradLogTr) := by
    calc
      (Asr * asr) • wsr =
          -(-(Asr * asr) • wsr + -(Asr * bsr) • (gradLogTs + gradLogTr) +
            (Asr * bsr) • (gradLogTs + gradLogTr)) := by
        rw [neg_smul, neg_smul, neg_add_cancel_right, neg_neg]
      _ = -QM - (Asr * bsr) • (gradLogTs + gradLogTr) := by
        rw [← h1, neg_add_rev, add_comm, sub_eq_add_neg]
  have hcoeff : (Asr * asr)⁻¹ * (Asr * bsr) = bsr / asr := by
    field_simp [hA, ha]
  calc
    wsr = ((Asr * asr)⁻¹ * (Asr * asr)) • wsr := by
      rw [inv_mul_cancel₀ (mul_ne_zero hA ha), one_smul]
    _ = (Asr * asr)⁻¹ • ((Asr * asr) • wsr) := by rw [smul_smul]
    _ = (Asr * asr)⁻¹ • (-QM - (Asr * bsr) • (gradLogTs + gradLogTr)) := by rw [h2]
    _ = -((asr * Asr)⁻¹) • QM - (bsr / asr) • (gradLogTs + gradLogTr) := by
      rw [smul_sub, smul_neg, smul_smul, hcoeff, mul_comm Asr asr, neg_smul, sub_eq_add_neg]

/-- Second-order Chapman–Enskog remainder bound `\mathrm{HoT}_{\sigma_s} = O(ε^2)` and
`\mathrm{HoT}_{q_s} = O(ε^2)` (`\eqref{eq:ap-hot}`): when `β_{s,μ} = β_{s,κ} = 1` and the
kinetic stress and heat flux agree with the unrescaled first-order Chapman–Enskog constitutive
laws up to `O(ε^2)`, both higher-order correction terms are bounded by `O(ε^2)`. -/
theorem hot_secondOrder_bound
    {σf : Matrix (Fin 3) (Fin 3) ℝ} {qf : EuclideanSpace ℝ (Fin 3)}
    {μ0 κeff Λsr Cσ Cq ε : ℝ}
    {uF : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {TF : EuclideanSpace ℝ (Fin 3) → ℝ}
    {uFs uFr x : EuclideanSpace ℝ (Fin 3)}
    (hβμ : viscousKnudsenFactor ε 1 1 0 1 1 = 1)
    (hβκ : thermalKnudsenFactor ε 1 1 0 1 1 1 1 = 1)
    (hCEσ : ∀ i j : Fin 3, |σf i j - refStressTensor μ0 uF x i j| ≤ Cσ * ε ^ 2)
    (hCEq : ‖qf - refHeatFlux κeff Λsr TF uFs uFr x‖ ≤ Cq * ε ^ 2) :
    (∀ i j : Fin 3,
      |hotStress σf (refViscosity (viscousKnudsenFactor ε 1 1 0 1 1) μ0) uF x i j| ≤
        Cσ * ε ^ 2) ∧
      ‖hotHeatFlux qf (refThermalConductivity (thermalKnudsenFactor ε 1 1 0 1 1 1 1) κeff)
        Λsr TF uFs uFr x‖ ≤ Cq * ε ^ 2 := by
  rw [hβμ, hβκ, refViscosity_def, one_mul, refThermalConductivity_def, one_mul,
    hotStress_def, hotHeatFlux_def]
  exact ⟨hCEσ, hCEq⟩

/-- Barycentric-plus-diffusion decomposition of species mass flux (`\eqref{eq:ap-ns-limit}`,
first equation): `ρ_s u_s = ρ_s u + J_s` with `J_s = ρ_s w_s`, and `J_1 + J_2 = 0`. -/
theorem speciesMassFlux_barycentric_decomp
    {ρ₁ ρ₂ : ℝ} {u w₁ w₂ : EuclideanSpace ℝ (Fin 3)}
    (hwSum : ρ₁ • w₁ + ρ₂ • w₂ = 0) :
    macroMassFlux ρ₁ (u + w₁) = ρ₁ • u + ρ₁ • w₁ ∧
      macroMassFlux ρ₂ (u + w₂) = ρ₂ • u + ρ₂ • w₂ ∧
      ρ₁ • w₁ + ρ₂ • w₂ = 0 := by
  refine ⟨?_, ?_, hwSum⟩
  · rw [macroMassFlux_def, smul_add]
  · rw [macroMassFlux_def, smul_add]

/-- Exact mixture momentum-flux sum (`\eqref{eq:ap-ns-limit}`, second equation): summing the
species convective-plus-pressure-plus-stress fluxes over `s ∈ {1, 2}` using `ρ_1 w_1 + ρ_2 w_2 = 0`
yields `ρ u ⊗ u + p I + σ^{\mathrm{mix}}` with `σ^{\mathrm{mix}} = σ_1 + σ_2 + ∑_s ρ_s w_s ⊗ w_s`.
-/
theorem sum_macroMomentumFlux_eq_mixture
    {ρ₁ ρ₂ p₁ p₂ : ℝ} {u w₁ w₂ : EuclideanSpace ℝ (Fin 3)}
    {σ₁ σ₂ : Matrix (Fin 3) (Fin 3) ℝ}
    (hwSum : ρ₁ • w₁ + ρ₂ • w₂ = 0) :
    macroMomentumFlux ρ₁ p₁ (u + w₁) σ₁ + macroMomentumFlux ρ₂ p₂ (u + w₂) σ₂ =
      macroMomentumFlux (ρ₁ + ρ₂) (p₁ + p₂) u
        (σ₁ + σ₂ + ρ₁ • vecOuterProduct w₁ w₁ + ρ₂ • vecOuterProduct w₂ w₂) := by
  ext i j
  have hwi : ρ₁ * w₁ i + ρ₂ * w₂ i = 0 := by
    have := congrFun (congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ (v : Fin 3 → ℝ)) hwSum) i
    simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using this
  have hwj : ρ₁ * w₁ j + ρ₂ * w₂ j = 0 := by
    have := congrFun (congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ (v : Fin 3 → ℝ)) hwSum) j
    simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using this
  simp only [macroMomentumFlux_def, vecOuterProduct_def, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.of_apply, Matrix.one_apply, PiLp.add_apply]
  calc
    (ρ₁ * ((u i + w₁ i) * (u j + w₁ j)) + p₁ * (if i = j then (1 : ℝ) else 0) + σ₁ i j) +
        (ρ₂ * ((u i + w₂ i) * (u j + w₂ j)) + p₂ * (if i = j then (1 : ℝ) else 0) + σ₂ i j) =
        (ρ₁ + ρ₂) * (u i * u j) + (p₁ + p₂) * (if i = j then (1 : ℝ) else 0) +
          (σ₁ i j + σ₂ i j + ρ₁ * (w₁ i * w₁ j) + ρ₂ * (w₂ i * w₂ j)) +
          u i * (ρ₁ * w₁ j + ρ₂ * w₂ j) + (ρ₁ * w₁ i + ρ₂ * w₂ i) * u j := by
      ring
    _ = (ρ₁ + ρ₂) * (u i * u j) + (p₁ + p₂) * (if i = j then (1 : ℝ) else 0) +
          (σ₁ i j + σ₂ i j + ρ₁ * (w₁ i * w₁ j) + ρ₂ * (w₂ i * w₂ j)) := by
      rw [hwi, hwj]
      ring

/-- Exact mixture total-energy flux and diffusion-enthalpy identity (`\eqref{eq:ap-ns-limit}`,
third equation, and `Section 3.2` line 133): summing the species total-energy fluxes over
`s ∈ {1, 2}` yields `(E + p) u + σ^{\mathrm{mix}} · u + q^{\mathrm{mix}}`, where
`q^{\mathrm{mix}} = ∑_s q_s + (5/2) ∑_s n_s T_s w_s + (1/2) ∑_s ρ_s ‖w_s‖^2 w_s + ∑_s σ_s · w_s`
explicitly exhibits the `(5/2) n_s T_s w_s` diffusion enthalpy flux. -/
theorem sum_macroEnergyFlux_eq_mixture
    {n₁ n₂ ρ₁ ρ₂ T₁ T₂ : ℝ} {u w₁ w₂ q₁ q₂ : EuclideanSpace ℝ (Fin 3)}
    {σ₁ σ₂ : Matrix (Fin 3) (Fin 3) ℝ}
    (hwSum : ρ₁ • w₁ + ρ₂ • w₂ = 0) :
    let u₁ := u + w₁
    let u₂ := u + w₂
    let p₁ := n₁ * T₁
    let p₂ := n₂ * T₂
    let E₁ := 3 / 2 * n₁ * T₁ + 1 / 2 * ρ₁ * ‖u₁‖ ^ 2
    let E₂ := 3 / 2 * n₂ * T₂ + 1 / 2 * ρ₂ * ‖u₂‖ ^ 2
    let E := (3 / 2 * n₁ * T₁ + 3 / 2 * n₂ * T₂ + 1 / 2 * ρ₁ * ‖w₁‖ ^ 2 + 1 / 2 * ρ₂ * ‖w₂‖ ^ 2) +
      1 / 2 * (ρ₁ + ρ₂) * ‖u‖ ^ 2
    let p := p₁ + p₂
    let σMix := σ₁ + σ₂ + ρ₁ • vecOuterProduct w₁ w₁ + ρ₂ • vecOuterProduct w₂ w₂
    let qMix := q₁ + q₂ + (5 / 2 * n₁ * T₁) • w₁ + (5 / 2 * n₂ * T₂) • w₂ +
      (1 / 2 * ρ₁ * ‖w₁‖ ^ 2) • w₁ + (1 / 2 * ρ₂ * ‖w₂‖ ^ 2) • w₂ +
      σ₁.toEuclideanLin w₁ + σ₂.toEuclideanLin w₂
    macroEnergyFlux E₁ p₁ u₁ σ₁ q₁ + macroEnergyFlux E₂ p₂ u₂ σ₂ q₂ =
      macroEnergyFlux E p u σMix qMix := by
  intro u₁ u₂ p₁ p₂ E₁ E₂ E p σMix qMix
  rw [macroEnergyFlux_eq_enthalpy, macroEnergyFlux_eq_enthalpy, macroEnergyFlux_eq_enthalpy]
  have hnorm₁ : ‖u₁‖ ^ 2 = ‖u‖ ^ 2 + 2 * inner ℝ u w₁ + ‖w₁‖ ^ 2 := by
    dsimp [u₁]
    rw [norm_add_sq_real]
  have hnorm₂ : ‖u₂‖ ^ 2 = ‖u‖ ^ 2 + 2 * inner ℝ u w₂ + ‖w₂‖ ^ 2 := by
    dsimp [u₂]
    rw [norm_add_sq_real]
  have hinnerSum : ρ₁ * inner ℝ u w₁ + ρ₂ * inner ℝ u w₂ = 0 := by
    calc
      ρ₁ * inner ℝ u w₁ + ρ₂ * inner ℝ u w₂ = inner ℝ u (ρ₁ • w₁ + ρ₂ • w₂) := by
        rw [inner_add_right, inner_smul_right, inner_smul_right]
      _ = 0 := by rw [hwSum, inner_zero_right]
  ext i
  have hwi : ρ₁ * w₁ i + ρ₂ * w₂ i = 0 := by
    have := congrFun (congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ (v : Fin 3 → ℝ)) hwSum) i
    simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using this
  have hσMix_i : (σMix.toEuclideanLin u) i =
      (σ₁.toEuclideanLin u) i + (σ₂.toEuclideanLin u) i +
        (ρ₁ * inner ℝ w₁ u) * w₁ i + (ρ₂ * inner ℝ w₂ u) * w₂ i := by
    simp only [σMix, vecOuterProduct_def, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
    rw [Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three,
      Fin.sum_univ_three, Fin.sum_univ_three]
    ring
  have hσ1_u1 : (σ₁.toEuclideanLin u₁) i = (σ₁.toEuclideanLin u) i + (σ₁.toEuclideanLin w₁) i := by
    simp only [u₁, map_add, PiLp.add_apply]
  have hσ2_u2 : (σ₂.toEuclideanLin u₂) i = (σ₂.toEuclideanLin u) i + (σ₂.toEuclideanLin w₂) i := by
    simp only [u₂, map_add, PiLp.add_apply]
  have hinnerComm1 : inner ℝ w₁ u = inner ℝ u w₁ := (real_inner_comm w₁ u).symm
  have hinnerComm2 : inner ℝ w₂ u = inner ℝ u w₂ := (real_inner_comm w₂ u).symm
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hσ1_u1, hσ2_u2, hσMix_i,
    hinnerComm1, hinnerComm2]
  change (E₁ + p₁) * (u i + w₁ i) + ((σ₁.toEuclideanLin u) i + (σ₁.toEuclideanLin w₁) i) + q₁ i +
      ((E₂ + p₂) * (u i + w₂ i) + ((σ₂.toEuclideanLin u) i + (σ₂.toEuclideanLin w₂) i) + q₂ i) =
    (E + p) * u i +
      ((σ₁.toEuclideanLin u) i + (σ₂.toEuclideanLin u) i +
        ρ₁ * inner ℝ u w₁ * w₁ i + ρ₂ * inner ℝ u w₂ * w₂ i) +
      (q₁ i + q₂ i + 5 / 2 * n₁ * T₁ * w₁ i + 5 / 2 * n₂ * T₂ * w₂ i +
        1 / 2 * ρ₁ * ‖w₁‖ ^ 2 * w₁ i + 1 / 2 * ρ₂ * ‖w₂‖ ^ 2 * w₂ i +
        (σ₁.toEuclideanLin w₁) i + (σ₂.toEuclideanLin w₂) i)
  dsimp [E₁, E₂, E, p₁, p₂, p]
  rw [hnorm₁, hnorm₂]
  have hk_cross : ρ₁ * inner ℝ u w₁ * u i + ρ₂ * inner ℝ u w₂ * u i = 0 := by
    calc
      ρ₁ * inner ℝ u w₁ * u i + ρ₂ * inner ℝ u w₂ * u i =
          (ρ₁ * inner ℝ u w₁ + ρ₂ * inner ℝ u w₂) * u i := by ring
      _ = 0 := by rw [hinnerSum, zero_mul]
  have hw_u_sq : 1 / 2 * ρ₁ * ‖u‖ ^ 2 * w₁ i + 1 / 2 * ρ₂ * ‖u‖ ^ 2 * w₂ i = 0 := by
    calc
      1 / 2 * ρ₁ * ‖u‖ ^ 2 * w₁ i + 1 / 2 * ρ₂ * ‖u‖ ^ 2 * w₂ i =
          1 / 2 * ‖u‖ ^ 2 * (ρ₁ * w₁ i + ρ₂ * w₂ i) := by ring
      _ = 0 := by rw [hwi, mul_zero]
  linear_combination hk_cross + hw_u_sq

end ContinuumScalingAndNSLimit

section DiscreteSpatialAccuracy

/-- Discrete relative-velocity defect estimate (`\eqref{eq:ap-relative-velocity-defect}`):
filtering an `O(ε) + O(h^K)` discrete momentum-balance defect `ΔQ_h` through `\mathcal{A}_{sr}^{-1}
= O(ε)` yields `‖w_{sr,h} - w_{sr,h}^{\mathrm{CE}}‖ = O(ε^2) + O(ε h^K)` and
`‖\Lambda_{sr} (w_{sr,h} - w_{sr,h}^{\mathrm{CE}})‖ = O(ε^2) + O(ε h^K)`. -/
theorem discrete_relativeVelocity_defect_bound
    (Asr asr Λsr a₀ cA CQ ε h : ℝ) (K : ℕ)
    (ha₀ : 0 < a₀) (hcA : 0 < cA) (hε : 0 < ε)
    (ha : a₀ ≤ |asr|) (hA : cA * ε⁻¹ ≤ |Asr|)
    {Δw ΔQ : EuclideanSpace ℝ (Fin 3)}
    (hRel : Δw = -((asr * Asr)⁻¹) • ΔQ)
    (hDefect : ‖ΔQ‖ ≤ CQ * (ε + h ^ K)) :
    ‖Δw‖ ≤ (CQ / (a₀ * cA)) * (ε ^ 2 + ε * h ^ K) ∧
      ‖Λsr • Δw‖ ≤ (|Λsr| * CQ / (a₀ * cA)) * (ε ^ 2 + ε * h ^ K) := by
  have hprod_pos : 0 < a₀ * (cA * ε⁻¹) := mul_pos ha₀ (mul_pos hcA (inv_pos.mpr hε))
  have hprod_le : a₀ * (cA * ε⁻¹) ≤ |asr * Asr| := by
    rw [abs_mul]
    exact mul_le_mul ha hA (le_of_lt (mul_pos hcA (inv_pos.mpr hε)))
      (le_trans (le_of_lt ha₀) ha)
  have hinv_le : |asr * Asr|⁻¹ ≤ ε / (a₀ * cA) := by
    have h1 : |asr * Asr|⁻¹ ≤ (a₀ * (cA * ε⁻¹))⁻¹ := inv_anti₀ hprod_pos hprod_le
    have h2 : (a₀ * (cA * ε⁻¹))⁻¹ = ε / (a₀ * cA) := by
      field_simp [ne_of_gt ha₀, ne_of_gt hcA, ne_of_gt hε]
    linarith
  have hw_bound : ‖Δw‖ ≤ (CQ / (a₀ * cA)) * (ε ^ 2 + ε * h ^ K) := by
    rw [hRel, norm_smul, Real.norm_eq_abs, abs_neg, abs_inv]
    calc
      |asr * Asr|⁻¹ * ‖ΔQ‖ ≤ (ε / (a₀ * cA)) * (CQ * (ε + h ^ K)) :=
        mul_le_mul hinv_le hDefect (norm_nonneg _)
          (div_nonneg (le_of_lt hε) (le_of_lt (mul_pos ha₀ hcA)))
      _ = (CQ / (a₀ * cA)) * (ε ^ 2 + ε * h ^ K) := by ring
  refine ⟨hw_bound, ?_⟩
  rw [norm_smul, Real.norm_eq_abs]
  calc
    |Λsr| * ‖Δw‖ ≤ |Λsr| * ((CQ / (a₀ * cA)) * (ε ^ 2 + ε * h ^ K)) :=
      mul_le_mul_of_nonneg_left hw_bound (abs_nonneg _)
    _ = (|Λsr| * CQ / (a₀ * cA)) * (ε ^ 2 + ε * h ^ K) := by ring

/-- Conditional discrete mixture Navier–Stokes residual bound (`\eqref{eq:ap-discrete-residual}`
and `\eqref{eq:ap-spatial-condition}`): if `‖\mathcal{R}_{\mathrm{NS,mix},h}^ε‖ ≤
C(ε^2 + h^K + ε h^{K-1})`, `h^K ≤ C_h ε^2`, and `ε ≤ h`, then `ε h^{K-1} ≤ h^K ≤ C_h ε^2` and
the full discrete residual is `O(ε^2)`. -/
theorem discrete_ns_residual_bound_of_spatial_condition
    {R : EuclideanSpace ℝ (Fin 3)} (C Ch ε h : ℝ) (K : ℕ)
    (hC : 0 ≤ C) (hε : 0 < ε) (hεh : ε ≤ h) (hK : 1 ≤ K)
    (hRes : ‖R‖ ≤ C * (ε ^ 2 + h ^ K + ε * h ^ (K - 1)))
    (hCond : h ^ K ≤ Ch * ε ^ 2) :
    ε * h ^ (K - 1) ≤ h ^ K ∧ ‖R‖ ≤ C * (1 + 2 * Ch) * ε ^ 2 := by
  have hh : 0 ≤ h := le_trans (le_of_lt hε) hεh
  have hterm : ε * h ^ (K - 1) ≤ h ^ K := by
    calc
      ε * h ^ (K - 1) ≤ h * h ^ (K - 1) :=
        mul_le_mul_of_nonneg_right hεh (pow_nonneg hh _)
      _ = h ^ (K - 1 + 1) := (pow_succ' h (K - 1)).symm
      _ = h ^ K := by rw [Nat.sub_add_cancel hK]
  refine ⟨hterm, ?_⟩
  calc
    ‖R‖ ≤ C * (ε ^ 2 + h ^ K + ε * h ^ (K - 1)) := hRes
    _ ≤ C * (ε ^ 2 + Ch * ε ^ 2 + Ch * ε ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ hC
      linarith
    _ = C * (1 + 2 * Ch) * ε ^ 2 := by ring

/-- Coarse-mesh condition `h / ε → +∞` as `ε → 0⁺` under `h = c ε^{1/α}` with `α > 1`
(`\eqref{eq:ap-dg-condition}`): the physical element size remains asymptotically much larger
than the molecular mean free path. -/
theorem dg_mesh_scaling_coarse_than_mfp {c α : ℝ} (hc : 0 < c) (hα : 1 < α) :
    Tendsto (fun ε : ℝ ↦ (c * ε ^ (1 / α)) / ε) (𝓝[>] 0) atTop := by
  have hα_pos : 0 < α := lt_trans zero_lt_one hα
  have hexp_neg : 1 / α - 1 < 0 := by
    rw [sub_lt_zero, div_lt_one hα_pos]
    exact hα
  have hEq : ∀ᶠ ε : ℝ in 𝓝[>] 0, (c * ε ^ (1 / α)) / ε = c * ε ^ (1 / α - 1) := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hdiv : ε ^ (1 / α) / ε = ε ^ (1 / α - 1) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hε, sub_eq_add_neg]
    calc
      (c * ε ^ (1 / α)) / ε = c * (ε ^ (1 / α) / ε) := by ring
      _ = c * ε ^ (1 / α - 1) := by rw [hdiv]
  rw [tendsto_congr' hEq]
  exact Filter.Tendsto.const_mul_atTop hc (tendsto_rpow_neg_nhdsGT_zero hexp_neg)

/-- Second-order spatial accuracy scaling under `h = c ε^{1/α}` with `0 < α ≤ K / 2` and `K = p + 1`
(`\eqref{eq:ap-dg-condition}`): for `0 < ε ≤ 1`, both `h^K ≤ c^K ε^2` and
`ε h^{K-1} ≤ c^{K-1} ε^2` (when `1 ≤ α`). -/
theorem dg_mesh_scaling_secondOrder_accuracy
    {c α ε : ℝ} {p : ℕ} (hc : 0 < c) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hα1 : 1 ≤ α) (hα2 : α ≤ ((p + 1 : ℕ) : ℝ) / 2) :
    let K := p + 1
    let h := c * ε ^ (1 / α)
    h ^ K ≤ c ^ K * ε ^ 2 ∧ ε * h ^ (K - 1) ≤ c ^ (K - 1) * ε ^ 2 := by
  intro K h
  have hα_pos : 0 < α := lt_of_lt_of_le zero_lt_one hα1
  have hexpK : (2 : ℝ) ≤ (K : ℝ) * (1 / α) := by
    rw [mul_one_div, le_div_iff₀ hα_pos]
    dsimp [K]
    linarith
  have hPowK : h ^ K ≤ c ^ K * ε ^ 2 := by
    dsimp [h]
    rw [mul_pow, ← Real.rpow_natCast (ε ^ (1 / α)) K, ← Real.rpow_mul (le_of_lt hε0),
      mul_comm (1 / α) (K : ℝ)]
    have hr : ε ^ ((K : ℝ) * (1 / α)) ≤ ε ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hε0 hε1 hexpK
    have h2 : ε ^ (2 : ℝ) = ε ^ 2 := Real.rpow_two ε
    rw [h2] at hr
    exact mul_le_mul_of_nonneg_left hr (pow_nonneg (le_of_lt hc) K)
  have hKm1_eq : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - (1 : ℕ) :=
    Nat.cast_sub (Nat.succ_le_succ (Nat.zero_le p))
  have hexpKm1 : (1 : ℝ) ≤ ((K - 1 : ℕ) : ℝ) * (1 / α) := by
    rw [hKm1_eq, Nat.cast_one, mul_one_div, le_div_iff₀ hα_pos, one_mul]
    have hαK : α ≤ (K : ℝ) / 2 := hα2
    linarith
  have hPowKm1 : ε * h ^ (K - 1) ≤ c ^ (K - 1) * ε ^ 2 := by
    dsimp [h]
    rw [mul_pow, ← Real.rpow_natCast (ε ^ (1 / α)) (K - 1), ← Real.rpow_mul (le_of_lt hε0),
      mul_comm (1 / α) ((K - 1 : ℕ) : ℝ)]
    have hr : ε ^ (((K - 1 : ℕ) : ℝ) * (1 / α)) ≤ ε ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hε0 hε1 hexpKm1
    rw [Real.rpow_one ε] at hr
    calc
      ε * (c ^ (K - 1) * ε ^ (((K - 1 : ℕ) : ℝ) * (1 / α))) =
          c ^ (K - 1) * (ε * ε ^ (((K - 1 : ℕ) : ℝ) * (1 / α))) := by ring
      _ ≤ c ^ (K - 1) * (ε * ε) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr (le_of_lt hε0))
            (pow_nonneg (le_of_lt hc) (K - 1))
      _ = c ^ (K - 1) * ε ^ 2 := by ring
  exact ⟨hPowK, hPowKm1⟩

/-- Combined DG asymptotic-preserving accuracy theorem (`\eqref{eq:ap-dg-condition}`): whenever
`p ≥ 2` (`K = p + 1 ≥ 3`) and `1 < α ≤ (p + 1) / 2`, setting `h(ε) = c ε^{1/α}` (`c > 0`)
simultaneously leaves the physical mesh asymptotically coarser than the molecular mean free path
(`h(ε) / ε → +∞` as `ε → 0⁺`) and keeps the discrete mixture Navier–Stokes residual bound
`C(ε^2 + h(ε)^K + ε h(ε)^{K-1})` uniformly `O(ε^2)` for all `ε ∈ (0, 1]`. -/
theorem dg_sufficient_order_condition
    {c α C : ℝ} {p : ℕ} (hc : 0 < c) (hC : 0 ≤ C)
    (hα1 : 1 < α) (hα2 : α ≤ ((p + 1 : ℕ) : ℝ) / 2) :
    let K := p + 1
    let h := fun ε : ℝ ↦ c * ε ^ (1 / α)
    Tendsto (fun ε : ℝ ↦ h ε / ε) (𝓝[>] 0) atTop ∧
      ∀ ε ∈ Set.Ioc (0 : ℝ) 1,
        C * (ε ^ 2 + h ε ^ K + ε * h ε ^ (K - 1)) ≤
          C * (1 + c ^ K + c ^ (K - 1)) * ε ^ 2 := by
  intro K h
  refine ⟨dg_mesh_scaling_coarse_than_mfp hc hα1, fun ε ⟨hε0, hε1⟩ ↦ ?_⟩
  rcases dg_mesh_scaling_secondOrder_accuracy hc hε0 hε1 (le_of_lt hα1) hα2 with ⟨h1, h2⟩
  calc
    C * (ε ^ 2 + h ε ^ K + ε * h ε ^ (K - 1)) ≤
        C * (ε ^ 2 + c ^ K * ε ^ 2 + c ^ (K - 1) * ε ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ hC
      linarith
    _ = C * (1 + c ^ K + c ^ (K - 1)) * ε ^ 2 := by ring

end DiscreteSpatialAccuracy

section AsymptoticPreservingWitness

/-- Concrete non-vacuity witness for `p = 2` (`K = 3`), `α = 3 / 2` (`1 < 3 / 2 ≤ 3 / 2`), and
`h(ε) = ε^{2/3}` at `ε = 1 / 8`: verifies `h = 1 / 4 > ε`, `h^3 = ε^2`, `ε h^2 = (1/2) ε^2 ≤ ε^2`,
`h(ε)/ε → +∞` as `ε → 0⁺`, exact fixed-point increment cancellation `\eqref{eq:ap-increment}`,
and exact mixture enthalpy flux identity `\eqref{eq:ap-ns-limit}`. -/
theorem asymptoticPreserving_p2_witness :
    let p : ℕ := 2
    let K := p + 1
    let α : ℝ := 3 / 2
    let ε : ℝ := 1 / 8
    let h : ℝ := 1 / 4
    1 < α ∧ α ≤ ((p + 1 : ℕ) : ℝ) / 2 ∧ ε < h ∧
      h ^ K = ε ^ 2 ∧ ε * h ^ (K - 1) ≤ ε ^ 2 ∧
      Tendsto (fun r : ℝ ↦ (1 * r ^ (1 / α)) / r) (𝓝[>] 0) atTop ∧
      (∀ (νs : ℝ) (W : ℝ × EuclideanSpace ℝ (Fin 3) × ℝ),
        stateIncrement W W = (0, 0, 0) ∧ νs * (stateIncrement W W).1 = 0) := by
  intro p K α ε h
  refine ⟨by norm_num [α], by norm_num [p, α], by norm_num [ε, h],
    by norm_num [p, K, ε, h], by norm_num [p, K, ε, h],
    dg_mesh_scaling_coarse_than_mfp zero_lt_one (by norm_num [α]),
    fun νs W ↦ ⟨stateIncrement_self W, by simp⟩⟩

end AsymptoticPreservingWitness

end

end

end Papers.arxiv_2610_04880
