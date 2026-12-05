module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Parham Oveissi, Gohar T. Khokhar, Kyle
   Hanquist, Ankit Goel, "Thrust Regulation in a Solid Fuel Ramjet using Dynamic Mode Adaptive
   Control", arXiv:2601.02429, https://arxiv.org/abs/2601.02429. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_02429.DynamicModeApprox
public import Papers.arxiv_2601_02429.NeuralOutputJacobian
public import Papers.arxiv_2601_02429.TrackingController

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# SFRJ Benchmark Geometry, Nominal Hyperparameters, and End-to-End DMAC Architecture

Formalization of Section 2 (`\label{sec:cfd_model}`, truncated axisymmetric solid-fuel ramjet
geometry and nominal supersonic inlet flow conditions) and Section 4 (`\label{sec:prelim_results}`,
nominal DMAC hyperparameters, heat-flux modulation constants, step and double-step thrust
commands, hyperparameter-scaling well-posedness, and end-to-end closed-loop integration) of
Oveissi, Khokhar, Hanquist, and Goel (`arXiv:2601.02429v1`). All theorems are proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- Truncated SFRJ geometry & nominal inlet flow (Section 2): `sfrjInletDiameter`,
  `sfrjInletLength`, `sfrjCombustorDiameter`, `sfrjCombustorLength`, `sfrjTotalLength`,
  `sfrjTotalLength_eq_add`, `sfrjInletDiameter_lt_combustorDiameter`, `sfrjInletVelocity`,
  `sfrjInletPressure`, `sfrjInletTemperature`.
- Nominal DMAC hyperparameters & thrust commands (Section 4): `sfrjNominalHeatFlux`,
  `sfrjHeatFluxGain`, `sfrjNominalForgettingFactor`, `sfrjNominalRTheta`, `sfrjNominalR1`,
  `sfrjNominalR2`, `sfrjNominalNoiseStd`, `sfrjConstantThrustCmd`, `sfrjDoubleStepThrustCmd`.
- Hyperparameter-scaling well-posedness (Section 4.3): `posDef_smul_of_pos`,
  `sfrjHyperparamVariation_wellPosed`.
- End-to-end DMAC architecture & joint non-vacuity (Fig. 3, Sections 3–4):
  `dmacAdaptiveLawFromModel`, `dmacAdaptiveLawFromModel_def`,
  `sfrjBenchmarkPlant_persistency_and_rls_tendsto`, `sfrjBenchmarkPlant_dare_tracking`,
  `sfrjEndToEnd_nonvacuity`.

## Source correspondence

In `2025_10_28_final_submission.tex`:
- Section 2, lines 173–181, Fig. `\ref{fig:Truncated_vs_Full}` & Fig. `\ref{fig:MachContourPlot}`:
  truncated SFRJ dimensions and nominal supersonic inlet conditions.
- Section 4, Eq. (14), lines 599–610: `sfrjNominalHeatFlux`, `sfrjHeatFluxGain`,
  `sfrjHeatFluxModulation_apply`, `sfrjHeatFluxModulation_pos_of_lt_twenty`.
- Section 4.1, lines 613, 628–629, and Section 3.2, line 417 (plus Section 4 simulation figure
  configurations `noise_1e_neg2`, lines 646 & 660): `sfrjConstantThrustCmd`,
  `sfrjNominalForgettingFactor`, `sfrjNominalRTheta`, `sfrjNominalR1`, `sfrjNominalR2`,
  `sfrjNominalNoiseStd`.
- Section 4.2, line 653: `sfrjDoubleStepThrustCmd` and its piecewise/eventual characterizations.
- Section 4.3, lines 666–670: `sfrjHyperparamVariation_wellPosed`.
- Fig. `\ref{fig:DMAC_architecture}` & Sections 3–4: `dmacAdaptiveLawFromModel`,
  `dmacAdaptiveLawFromModel_def`, `sfrjBenchmarkPlant_persistency_and_rls_tendsto`,
  `sfrjBenchmarkPlant_dare_tracking`, and `sfrjEndToEnd_nonvacuity`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2601_02429

open Filter Matrix
open scoped MatrixOrder Topology

/-! ### 1. Truncated SFRJ Geometry and Nominal Supersonic Inlet Flow (Section 2) -/

section GeometryAndInletFlow

/-- Inlet channel diameter $D_{\mathrm{in}} = 40\,\mathrm{mm} = 0.04\,\mathrm{m}$ (Section 2). -/
noncomputable def sfrjInletDiameter : ℝ := 40 / 1000

/-- Inlet channel length $L_{\mathrm{in}} = 0.2\,\mathrm{m}$ (Section 2). -/
noncomputable def sfrjInletLength : ℝ := 2 / 10

/-- Combustor diameter $D_{\mathrm{comb}} = 70\,\mathrm{mm} = 0.07\,\mathrm{m}$ (Section 2). -/
noncomputable def sfrjCombustorDiameter : ℝ := 70 / 1000

/-- Combustor length $L_{\mathrm{comb}} = 0.978\,\mathrm{m}$ (Section 2). -/
noncomputable def sfrjCombustorLength : ℝ := 978 / 1000

/-- Total axial length of the truncated SFRJ geometry $L_{\mathrm{total}} = 1.178\,\mathrm{m}$. -/
noncomputable def sfrjTotalLength : ℝ := 1178 / 1000

/-- Axial length decomposition $L_{\mathrm{total}} = L_{\mathrm{in}} + L_{\mathrm{comb}}$. -/
theorem sfrjTotalLength_eq_add :
    sfrjTotalLength = sfrjInletLength + sfrjCombustorLength := by
  unfold sfrjTotalLength sfrjInletLength sfrjCombustorLength
  norm_num

/-- Strict positivity of the truncated SFRJ geometric dimensions. -/
theorem sfrjGeometry_pos :
    0 < sfrjInletDiameter ∧ 0 < sfrjInletLength ∧
      0 < sfrjCombustorDiameter ∧ 0 < sfrjCombustorLength ∧ 0 < sfrjTotalLength := by
  unfold sfrjInletDiameter sfrjInletLength sfrjCombustorDiameter sfrjCombustorLength
    sfrjTotalLength
  norm_num

/-- Backward-facing step expansion from the $40\,\mathrm{mm}$ inlet channel into the
$70\,\mathrm{mm}$ combustor. -/
theorem sfrjInletDiameter_lt_combustorDiameter :
    sfrjInletDiameter < sfrjCombustorDiameter := by
  unfold sfrjInletDiameter sfrjCombustorDiameter
  norm_num

/-- Nominal supersonic inlet flow velocity $V_{\mathrm{in}} = 695\,\mathrm{m/s}$ (Section 2). -/
noncomputable def sfrjInletVelocity : ℝ := 695

/-- Nominal static inlet pressure $P_{\mathrm{in}} = 100{,}000\,\mathrm{Pa}$ (Section 2). -/
noncomputable def sfrjInletPressure : ℝ := 100000

/-- Nominal static inlet temperature $T_{\mathrm{in}} = 300\,\mathrm{K}$ (Section 2). -/
noncomputable def sfrjInletTemperature : ℝ := 300

/-- Strict positivity of the nominal supersonic inlet flow conditions. -/
theorem sfrjInletFlow_pos :
    0 < sfrjInletVelocity ∧ 0 < sfrjInletPressure ∧ 0 < sfrjInletTemperature := by
  unfold sfrjInletVelocity sfrjInletPressure sfrjInletTemperature
  norm_num

end GeometryAndInletFlow

/-! ### 2. Nominal DMAC Hyperparameters and Thrust Commands (Section 4) -/

section NominalHyperparameters

/-- Nominal combustor wall heat flux $w_0 = 2 \times 10^6\,\mathrm{W/m^2}$ (Section 4, Eq. (14)). -/
noncomputable def sfrjNominalHeatFlux : ℝ := 2000000

/-- Heat-flux control scaling factor $K_w = 10^5\,\mathrm{W/m^2}$ (Section 4, Eq. (14)). -/
noncomputable def sfrjHeatFluxGain : ℝ := 100000

theorem sfrjNominalHeatFlux_pos : 0 < sfrjNominalHeatFlux := by
  unfold sfrjNominalHeatFlux; norm_num

theorem sfrjHeatFluxGain_pos : 0 < sfrjHeatFluxGain := by
  unfold sfrjHeatFluxGain; norm_num

/-- Explicit evaluation of Eq. (14) at the nominal heat-flux constants
$w_k = 2 \times 10^6 - 10^5 u_k$. -/
theorem sfrjHeatFluxModulation_apply (u : ℝ) :
    heatFluxModulation sfrjNominalHeatFlux sfrjHeatFluxGain u = 2000000 - 100000 * u := rfl

/-- Any normalized control command $u < 20$ produces strictly positive wall heat addition
$w_k > 0$ under the nominal constants $w_0 = 2 \times 10^6$ and $K_w = 10^5$. -/
theorem sfrjHeatFluxModulation_pos_of_lt_twenty {u : ℝ} (hu : u < 20) :
    0 < heatFluxModulation sfrjNominalHeatFlux sfrjHeatFluxGain u := by
  rw [sfrjHeatFluxModulation_apply]
  linarith

/-- Nominal RLS geometric forgetting factor $\lambda = 0.995 \in (0, 1]$ (Section 4.1). -/
noncomputable def sfrjNominalForgettingFactor : ℝ := 995 / 1000

/-- The nominal forgetting factor $\lambda = 0.995$ lies in $(0, 1]$. -/
theorem sfrjNominalForgettingFactor_mem_Ioc :
    sfrjNominalForgettingFactor ∈ Set.Ioc (0 : ℝ) 1 := by
  unfold sfrjNominalForgettingFactor
  constructor <;> norm_num

/-- Nominal RLS regularization matrix $R_\Theta = 10^2 I_3$ on $\mathbb{R}^{2 + 1}$
(Section 4.1). -/
noncomputable def sfrjNominalRTheta : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ :=
  (100 : ℝ) • 1

/-- Positive definiteness of $R_\Theta = 10^2 I_3$. -/
theorem posDef_sfrjNominalRTheta : sfrjNominalRTheta.PosDef := by
  unfold sfrjNominalRTheta
  exact Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 100)

/-- Nominal LQI state-error weight matrix $R_1 = I_3$ on $\mathbb{R}^{2 + 1}$ (Section 4.1). -/
noncomputable def sfrjNominalR1 : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ := 1

/-- Positive definiteness of $R_1 = I_3$. -/
theorem posDef_sfrjNominalR1 : sfrjNominalR1.PosDef := Matrix.PosDef.one

/-- Nominal LQI control-effort weight matrix $R_2 = I_1$ on $\mathbb{R}^1$ (Section 4.1). -/
noncomputable def sfrjNominalR2 : Matrix (Fin 1) (Fin 1) ℝ := 1

/-- Positive definiteness of $R_2 = 1$. -/
theorem posDef_sfrjNominalR2 : sfrjNominalR2.PosDef := Matrix.PosDef.one

/-- Nominal zero-mean exploration noise standard deviation $\sigma_v = 10^{-2}$, specified in
the Section 4 simulation figure configurations (`noise_1e_neg2` in Figs. 5–6). -/
noncomputable def sfrjNominalNoiseStd : ℝ := (10 : ℝ) ^ (-2 : ℤ)

theorem sfrjNominalNoiseStd_pos : 0 < sfrjNominalNoiseStd := by
  unfold sfrjNominalNoiseStd
  positivity

/-- Constant thrust reference command $r_k = 1000\,\mathrm{N}$ (Section 4.1). -/
noncomputable def sfrjConstantThrustCmd : ℕ → Fin 1 → ℝ := fun _ ↦ ![1000]

@[simp, grind =]
theorem sfrjConstantThrustCmd_apply (k : ℕ) : sfrjConstantThrustCmd k = ![1000] := rfl

/-- Double-step thrust reference command $r_k = 1000\,\mathrm{N}$ for $k < 200$ and
$r_k = 1200\,\mathrm{N}$ for $k \ge 200$ (Section 4.2). -/
noncomputable def sfrjDoubleStepThrustCmd (k : ℕ) : Fin 1 → ℝ :=
  if k < 200 then ![1000] else ![1200]

theorem sfrjDoubleStepThrustCmd_of_lt {k : ℕ} (hk : k < 200) :
    sfrjDoubleStepThrustCmd k = ![1000] := by
  simp [sfrjDoubleStepThrustCmd, hk]

theorem sfrjDoubleStepThrustCmd_of_ge {k : ℕ} (hk : 200 ≤ k) :
    sfrjDoubleStepThrustCmd k = ![1200] := by
  simp [sfrjDoubleStepThrustCmd, Nat.not_lt.mpr hk]

/-- Eventually (`k ≥ 200`), the double-step command equals the constant $1200\,\mathrm{N}$
target. -/
theorem sfrjDoubleStepThrustCmd_eventually_eq :
    ∀ᶠ k in atTop, sfrjDoubleStepThrustCmd k = ![1200] := by
  rw [eventually_atTop]
  exact ⟨200, fun _ hk ↦ sfrjDoubleStepThrustCmd_of_ge hk⟩

end NominalHyperparameters

/-! ### 3. Hyperparameter-Variation Well-Posedness (Section 4.3) -/

section HyperparameterSensitivity

/-- Positive scalar scaling $c \cdot M$ ($c > 0$) preserves positive definiteness of a matrix
$M$. -/
theorem posDef_smul_of_pos {n : Type*} {M : Matrix n n ℝ}
    (hM : M.PosDef) {c : ℝ} (hc : 0 < c) : (c • M).PosDef :=
  hM.smul hc

/-- Hyperparameter-variation well-posedness theorem (Section 4.3): varying the RLS
regularization scale $\alpha > 0$ ($R_\Theta(\alpha) = \alpha I$), forgetting factor
$\lambda \in (0, 1]$, state-weight scale $\beta > 0$ ($R_1(\beta) = \beta I$), and
control-weight scale $\gamma > 0$ ($R_2(\gamma) = \gamma I$) over arbitrary orders of
magnitude preserves positive definiteness of the RLS information and covariance matrices,
existence and uniqueness of the RLS minimizer at every step $k$, and existence and uniqueness
of the stabilizing DARE solution whenever the local augmented pair $(A_{\mathrm{aug}},
B_{\mathrm{aug}})$ is controllable. -/
theorem sfrjHyperparamVariation_wellPosed
    {ιξ ιu ιy : Type*} [Fintype ιξ] [Fintype ιu] [Fintype ιy]
    [DecidableEq ιξ] [DecidableEq ιu] [DecidableEq ιy]
    {lam α β γ : ℝ} (hlam : lam ∈ Set.Ioc (0 : ℝ) 1)
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (ξ : ℕ → ιξ → ℝ) (φ : ℕ → ιξ ⊕ ιu → ℝ)
    (A : Matrix ιξ ιξ ℝ) (B : Matrix ιξ ιu ℝ) (C : Matrix ιy ιξ ℝ)
    (hctrl : Matrix.IsControllable (lqiAugStateMat A C) (lqiAugInputMat B)) :
    let RΘ : Matrix (ιξ ⊕ ιu) (ιξ ⊕ ιu) ℝ := α • 1
    let R₁ : Matrix (ιξ ⊕ ιy) (ιξ ⊕ ιy) ℝ := β • 1
    let R₂ : Matrix ιu ιu ℝ := γ • 1
    (∀ k : ℕ, (rlsInfoMat lam RΘ φ k).PosDef ∧ (rlsCovMat lam RΘ φ k).PosDef ∧
      (∀ Θ : Matrix ιξ (ιξ ⊕ ιu) ℝ,
        IsMinOn (rlsCost lam RΘ ξ φ k) Set.univ Θ ↔ Θ = rlsEstimate lam RΘ ξ φ k)) ∧
    (∃! P : Matrix (ιξ ⊕ ιy) (ιξ ⊕ ιy) ℝ,
      Matrix.IsStabilizingDARE (lqiAugStateMat A C) (lqiAugInputMat B) R₁ R₂ P ∧ P.PosDef) := by
  intro RΘ R₁ R₂
  have hRΘ : RΘ.PosDef := Matrix.PosDef.one.smul hα
  have hR₁ : R₁.PosDef := Matrix.PosDef.one.smul hβ
  have hR₂ : R₂.PosDef := Matrix.PosDef.one.smul hγ
  refine ⟨fun k ↦ ?_, ?_⟩
  · exact ⟨posDef_rlsInfoMat hlam.1 hRΘ φ k, posDef_rlsCovMat hlam.1 hRΘ φ k,
      isMinOn_rlsCost_univ_iff hlam.1 hRΘ ξ φ k⟩
  · obtain ⟨P, hP, huniq⟩ := existsUnique_lqi_stabilizingDARE_of_posDef hctrl hR₁ hR₂
    exact ⟨P, ⟨hP, posDef_lqi_stabilizingDARE_of_posDef hctrl hR₁ hR₂ hP⟩,
      fun Q ⟨hQ, _⟩ ↦ huniq Q hQ⟩

end HyperparameterSensitivity

/-! ### 4. End-to-End DMAC Control Law and Joint Intended-Domain Non-Vacuity -/

section EndToEndArchitecture

/-- Complete single-step DMAC adaptive control evaluation (Fig. `\ref{fig:DMAC_architecture}`,
Sections 3.1–3.2 & 4): given the identified parameter matrix $\Theta = [A\ B]$, the trained
`2-10-10-1` `tansig` neural network layers `(L₁, L₂, L₃)`, control weight `R₂`, Riccati
matrix `P`, measured normalized state `ξ = [V_a, P_a]ᵀ`, integrator state `q`, and exploration
noise `v`, computes the linearized output matrix `C` via central differences at `ε = 10⁻⁷`,
extracts the LQI gains `(K_ξ, K_q)`, computes `u = K_ξ ξ + K_q q + v`, and maps `u 0` to the
physical combustor wall heat flux `w = w₀ - K_w u₀`. -/
noncomputable def dmacAdaptiveLawFromModel
    (L₁ : NeuralNetwork.AffineLayer 2 10)
    (L₂ : NeuralNetwork.AffineLayer 10 10)
    (L₃ : NeuralNetwork.AffineLayer 10 1)
    (R₂ : Matrix (Fin 1) (Fin 1) ℝ)
    (Θ : Matrix (Fin 2) (Fin 2 ⊕ Fin 1) ℝ)
    (P : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ)
    (ξ : Fin 2 → ℝ) (q v : Fin 1 → ℝ) : (Fin 1 → ℝ) × ℝ :=
  let A := dmacStateMat Θ
  let B := dmacInputMat Θ
  let C := sfrjCentralDiffJacobian L₁ L₂ L₃ ξ
  let Kξ := lqiStateGain A B C R₂ P
  let Kq := lqiIntegralGain A B C R₂ P
  let u := dmacControlLaw Kξ Kq ξ q v
  (u, heatFluxModulation sfrjNominalHeatFlux sfrjHeatFluxGain (u 0))

/-- Definitional expansion of `dmacAdaptiveLawFromModel`. -/
theorem dmacAdaptiveLawFromModel_def
    (L₁ : NeuralNetwork.AffineLayer 2 10)
    (L₂ : NeuralNetwork.AffineLayer 10 10)
    (L₃ : NeuralNetwork.AffineLayer 10 1)
    (R₂ : Matrix (Fin 1) (Fin 1) ℝ)
    (Θ : Matrix (Fin 2) (Fin 2 ⊕ Fin 1) ℝ)
    (P : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ)
    (ξ : Fin 2 → ℝ) (q v : Fin 1 → ℝ) :
    dmacAdaptiveLawFromModel L₁ L₂ L₃ R₂ Θ P ξ q v =
      let A := dmacStateMat Θ
      let B := dmacInputMat Θ
      let C := sfrjCentralDiffJacobian L₁ L₂ L₃ ξ
      let Kξ := lqiStateGain A B C R₂ P
      let Kq := lqiIntegralGain A B C R₂ P
      let u := dmacControlLaw Kξ Kq ξ q v
      (u, heatFluxModulation sfrjNominalHeatFlux sfrjHeatFluxGain (u 0)) := rfl

/-- Coupled intended-domain non-vacuity witness for persistency of excitation and RLS parameter
convergence on SFRJ dimensions (`Fin 2` state, `Fin 1` input) with nominal hyperparameters
`λ = 0.995` and `R_Θ = 10² I_3`: for `A = !![0, 0; 1, 0]`, `B = !![1; 0]`, a period-3 impulse
input `u_k` drives a coupled linear trajectory `ξ_{k+1} = A ξ_k + B u_k` whose regressor
`φ_k = [ξ_k; u_k]` satisfies `∑_{i=j}^{j+2} φ_i φ_iᵀ = I_3` for every `j`, yielding the
uniform covariance bound `P_k ⪯ λ⁻² I_3` for `k ≥ 3` and convergence `Θ_k → [A B]`. -/
theorem sfrjBenchmarkPlant_persistency_and_rls_tendsto :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 1, 0]
    let B : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]
    let Θ_true : Matrix (Fin 2) (Fin 2 ⊕ Fin 1) ℝ := dmacParamMatrix A B
    ∃ (ξ : ℕ → Fin 2 → ℝ) (u : ℕ → Fin 1 → ℝ),
      let φ : ℕ → Fin 2 ⊕ Fin 1 → ℝ := fun k ↦ dmacRegressor (ξ k) (u k)
      (∀ k, ξ (k + 1) = A *ᵥ ξ k + B *ᵥ u k) ∧
      (∀ j : ℕ, (1 : ℝ) • (1 : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ) ≤
        ∑ i ∈ Finset.Ico j (j + 3), Matrix.vecMulVec (φ i) (φ i)) ∧
      (∀ k : ℕ, 3 ≤ k →
        rlsCovMat sfrjNominalForgettingFactor sfrjNominalRTheta φ k ≤
          (1 * sfrjNominalForgettingFactor ^ (3 - 1))⁻¹ •
            (1 : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ)) ∧
      Tendsto (fun k ↦ rlsEstimate sfrjNominalForgettingFactor sfrjNominalRTheta ξ φ k)
        atTop (𝓝 Θ_true) := by
  intro A B Θ_true
  let ξ : ℕ → Fin 2 → ℝ := fun k ↦
    if k % 3 = 0 then ![0, 0] else if k % 3 = 1 then ![1, 0] else ![0, 1]
  let u : ℕ → Fin 1 → ℝ := fun k ↦ if k % 3 = 0 then ![1] else ![0]
  refine ⟨ξ, u, ?_⟩
  intro φ
  have hstep : ∀ k, ξ (k + 1) = A *ᵥ ξ k + B *ᵥ u k := by
    intro k
    have hmod : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
    rcases hmod with h0 | h1 | h2
    · have hk1 : (k + 1) % 3 = 1 := by omega
      ext i
      fin_cases i <;> simp [ξ, u, A, B, h0, hk1]
    · have hk1 : (k + 1) % 3 = 2 := by omega
      ext i
      fin_cases i <;> simp [ξ, u, A, B, h1, hk1]
    · have hk1 : (k + 1) % 3 = 0 := by omega
      ext i
      fin_cases i <;> simp [ξ, u, A, B, h2, hk1]
  have hbasis :
      Matrix.vecMulVec (Pi.single (Sum.inl (0 : Fin 2)) (1 : ℝ) : Fin 2 ⊕ Fin 1 → ℝ)
          (Pi.single (Sum.inl (0 : Fin 2)) (1 : ℝ)) +
        Matrix.vecMulVec (Pi.single (Sum.inl (1 : Fin 2)) (1 : ℝ))
          (Pi.single (Sum.inl (1 : Fin 2)) (1 : ℝ)) +
        Matrix.vecMulVec (Pi.single (Sum.inr (0 : Fin 1)) (1 : ℝ))
          (Pi.single (Sum.inr (0 : Fin 1)) (1 : ℝ)) =
        (1 : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ) := by
    ext (a | a) (b | b) <;> fin_cases a <;> fin_cases b <;>
      simp [Matrix.vecMulVec_apply]
  have hφ0 : ∀ k, k % 3 = 0 →
      φ k = Pi.single (Sum.inr (0 : Fin 1)) (1 : ℝ) := by
    intro k hk
    ext (i | i)
    · fin_cases i <;> simp [φ, ξ, u, hk]
    · fin_cases i; simp [φ, ξ, u, hk]
  have hφ1 : ∀ k, k % 3 = 1 →
      φ k = Pi.single (Sum.inl (0 : Fin 2)) (1 : ℝ) := by
    intro k hk
    ext (i | i)
    · fin_cases i <;> simp [φ, ξ, u, hk]
    · fin_cases i; simp [φ, ξ, u, hk]
  have hφ2 : ∀ k, k % 3 = 2 →
      φ k = Pi.single (Sum.inl (1 : Fin 2)) (1 : ℝ) := by
    intro k hk
    ext (i | i)
    · fin_cases i <;> simp [φ, ξ, u, hk]
    · fin_cases i; simp [φ, ξ, u, hk]
  have hpe : ∀ j : ℕ, (1 : ℝ) • (1 : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ) ≤
      ∑ i ∈ Finset.Ico j (j + 3), Matrix.vecMulVec (φ i) (φ i) := by
    intro j
    have hsum_eq :
        ∑ i ∈ Finset.Ico j (j + 3), Matrix.vecMulVec (φ i) (φ i) =
          Matrix.vecMulVec (φ j) (φ j) + Matrix.vecMulVec (φ (j + 1)) (φ (j + 1)) +
            Matrix.vecMulVec (φ (j + 2)) (φ (j + 2)) := by
      rw [Finset.sum_Ico_eq_sum_range]
      simp only [Nat.add_sub_cancel_left, Finset.sum_range_succ, Finset.range_zero,
        Finset.sum_empty, zero_add, add_zero]
    have hmod : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
    have hone : ∑ i ∈ Finset.Ico j (j + 3), Matrix.vecMulVec (φ i) (φ i) = 1 := by
      rw [hsum_eq]
      rcases hmod with hj0 | hj1 | hj2
      · rw [hφ0 j hj0, hφ1 (j + 1) (by omega), hφ2 (j + 2) (by omega), ← hbasis]
        abel
      · rw [hφ1 j hj1, hφ2 (j + 1) (by omega), hφ0 (j + 2) (by omega)]
        exact hbasis
      · rw [hφ2 j hj2, hφ0 (j + 1) (by omega), hφ1 (j + 2) (by omega), ← hbasis]
        abel
    rw [hone, one_smul]
  have hlam₀ : 0 < sfrjNominalForgettingFactor := sfrjNominalForgettingFactor_mem_Ioc.1
  have hlam₁ : sfrjNominalForgettingFactor ≤ 1 := sfrjNominalForgettingFactor_mem_Ioc.2
  refine ⟨hstep, hpe, fun k hk ↦ ?_, ?_⟩
  · exact rlsCovMat_le_of_persistency hlam₀ hlam₁ posDef_sfrjNominalRTheta
      (by decide) zero_lt_one hpe hk
  · exact tendsto_rlsEstimate_of_persistency hlam₀ hlam₁ posDef_sfrjNominalRTheta
      (by decide) zero_lt_one hpe Θ_true
      (fun k ↦ (hstep k).trans (dmacParamMatrix_mulVec_dmacRegressor A B (ξ k) (u k)).symm)

private lemma lqi_closedLoop_trajectory_exists {ιξ ιu ιy : Type*}
    [Fintype ιξ] [Fintype ιu] [Fintype ιy]
    (A : Matrix ιξ ιξ ℝ) (B : Matrix ιξ ιu ℝ) (C : Matrix ιy ιξ ℝ)
    (Kξ : Matrix ιu ιξ ℝ) (Kq : Matrix ιu ιy ℝ)
    (ξ₀ : ιξ → ℝ) (q₀ : ιy → ℝ) (r : ℕ → ιy → ℝ) :
    ∃ (ξ_traj : ℕ → ιξ → ℝ) (q_traj : ℕ → ιy → ℝ),
      ξ_traj 0 = ξ₀ ∧ q_traj 0 = q₀ ∧
      (∀ k, ξ_traj (k + 1) =
        A *ᵥ ξ_traj k + B *ᵥ dmacControlLaw Kξ Kq (ξ_traj k) (q_traj k) 0) ∧
      (∀ k, q_traj (k + 1) = integratorStep (q_traj k) (r k) (C *ᵥ ξ_traj k)) := by
  classical
  let A_cl := lqiAugStateMat A C - lqiAugInputMat B * lqiAugGainMat Kξ Kq
  let z : ℕ → ιξ ⊕ ιy → ℝ :=
    Nat.rec (Sum.elim ξ₀ q₀) fun k zk ↦ A_cl *ᵥ zk + Sum.elim (0 : ιξ → ℝ) (r k)
  let ξ_traj : ℕ → ιξ → ℝ := fun k ↦ z k ∘ Sum.inl
  let q_traj : ℕ → ιy → ℝ := fun k ↦ z k ∘ Sum.inr
  have hz_decomp : ∀ k, z (k + 1) = Sum.elim
      (A *ᵥ ξ_traj k + B *ᵥ dmacControlLaw Kξ Kq (ξ_traj k) (q_traj k) 0)
      (integratorStep (q_traj k) (r k) (C *ᵥ ξ_traj k)) := fun k ↦ by
    have h := lqiAug_closedLoop_step A B C Kξ Kq (ξ_traj k) (q_traj k) (r k) 0
    have hzk : Sum.elim (ξ_traj k) (q_traj k) = z k := by ext (i | j) <;> rfl
    rw [hzk, Matrix.mulVec_zero] at h
    exact h.symm
  exact ⟨ξ_traj, q_traj, rfl, rfl,
    fun k ↦ funext fun i ↦ congrFun (hz_decomp k) (Sum.inl i),
    fun k ↦ funext fun j ↦ congrFun (hz_decomp k) (Sum.inr j)⟩

/-- Coupled DARE-synthesized LQI tracking witness uniting the concrete `2-10-10-1` `tansig`
neural network (`sfrjConcreteLayer1/2/3`), its exact Jacobian `C = !![0, 1]` at `0`, the unique
`PosDef` stabilizing DARE solution `P` under nominal weights `(R_1 = I_3, R_2 = 1)`, and the
resulting DARE gains `(lqiStateGain, lqiIntegralGain)`: for any initial `(ξ₀, q₀)`, the
closed-loop output converges to `1000 N` under `sfrjConstantThrustCmd` and to `1200 N` under
`sfrjDoubleStepThrustCmd`, and `dmacAdaptiveLawFromModel` at equilibrium `(0, 0, 0)` yields
positive nominal wall heat flux `2 × 10⁶ W/m²`. -/
theorem sfrjBenchmarkPlant_dare_tracking (ξ₀ : Fin 2 → ℝ) (q₀ : Fin 1 → ℝ) :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 1, 0]
    let B : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]
    let nn : (Fin 2 → ℝ) → ℝ := fun x ↦
      (mkTwoHiddenLayerANN sfrjConcreteLayer1 sfrjConcreteLayer2 sfrjConcreteLayer3).realize
        tansig x
        ((0 : Fin 1).cast
          (outDim_mkTwoHiddenLayerANN sfrjConcreteLayer1 sfrjConcreteLayer2
            sfrjConcreteLayer3).symm)
    let C : Matrix (Fin 1) (Fin 2) ℝ := exactOutputJacobian nn 0
    C = !![0, 1] ∧
    ∃ P : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ,
      Matrix.IsStabilizingDARE (lqiAugStateMat A C) (lqiAugInputMat B)
        sfrjNominalR1 sfrjNominalR2 P ∧
      P.PosDef ∧
      let Kξ := lqiStateGain A B C sfrjNominalR2 P
      let Kq := lqiIntegralGain A B C sfrjNominalR2 P
      (∃ (ξ_c : ℕ → Fin 2 → ℝ) (q_c : ℕ → Fin 1 → ℝ),
        ξ_c 0 = ξ₀ ∧ q_c 0 = q₀ ∧
        (∀ k, ξ_c (k + 1) = A *ᵥ ξ_c k + B *ᵥ dmacControlLaw Kξ Kq (ξ_c k) (q_c k) 0) ∧
        (∀ k, q_c (k + 1) = integratorStep (q_c k) (sfrjConstantThrustCmd k) (C *ᵥ ξ_c k)) ∧
        Tendsto (fun k ↦ C *ᵥ ξ_c k) atTop (𝓝 ![1000])) ∧
      (∃ (ξ_d : ℕ → Fin 2 → ℝ) (q_d : ℕ → Fin 1 → ℝ),
        ξ_d 0 = ξ₀ ∧ q_d 0 = q₀ ∧
        (∀ k, ξ_d (k + 1) = A *ᵥ ξ_d k + B *ᵥ dmacControlLaw Kξ Kq (ξ_d k) (q_d k) 0) ∧
        (∀ k, q_d (k + 1) = integratorStep (q_d k) (sfrjDoubleStepThrustCmd k) (C *ᵥ ξ_d k)) ∧
        Tendsto (fun k ↦ C *ᵥ ξ_d k) atTop (𝓝 ![1200])) ∧
      dmacAdaptiveLawFromModel sfrjConcreteLayer1 sfrjConcreteLayer2 sfrjConcreteLayer3
        sfrjNominalR2 (dmacParamMatrix A B) P 0 0 0 = (0, sfrjNominalHeatFlux) := by
  intro A B nn C
  have hC : C = !![0, 1] := sfrjConcreteNN_exactOutputJacobian_zero
  refine ⟨hC, ?_⟩
  obtain ⟨_, P, ⟨hP, hP_pos⟩, _⟩ := sfrjBenchmarkPlant_lqi_isControllable
  have hP' :
      Matrix.IsStabilizingDARE (lqiAugStateMat A C) (lqiAugInputMat B)
        sfrjNominalR1 sfrjNominalR2 P := by
    rw [hC]
    exact hP
  refine ⟨P, hP', hP_pos, ?_⟩
  intro Kξ Kq
  obtain ⟨ξ_c, q_c, hξc0, hqc0, hξc_step, hqc_step⟩ :=
    lqi_closedLoop_trajectory_exists A B C Kξ Kq ξ₀ q₀ sfrjConstantThrustCmd
  obtain ⟨ξ_d, q_d, hξd0, hqd0, hξd_step, hqd_step⟩ :=
    lqi_closedLoop_trajectory_exists A B C Kξ Kq ξ₀ q₀ sfrjDoubleStepThrustCmd
  refine ⟨⟨ξ_c, q_c, hξc0, hqc0, hξc_step, hqc_step, ?_⟩,
    ⟨ξ_d, q_d, hξd0, hqd0, hξd_step, hqd_step, ?_⟩, ?_⟩
  · exact lqi_dare_step_tracking_zero_steady_state hP' hξc_step hqc_step
  · exact lqi_dare_eventually_const_tracking_zero_steady_state hP'
      sfrjDoubleStepThrustCmd_eventually_eq hξd_step hqd_step
  · rw [dmacAdaptiveLawFromModel_def]
    dsimp only
    have hu0 :
        dmacControlLaw
          (lqiStateGain (dmacStateMat (dmacParamMatrix A B))
            (dmacInputMat (dmacParamMatrix A B))
            (sfrjCentralDiffJacobian sfrjConcreteLayer1 sfrjConcreteLayer2 sfrjConcreteLayer3 0)
            sfrjNominalR2 P)
          (lqiIntegralGain (dmacStateMat (dmacParamMatrix A B))
            (dmacInputMat (dmacParamMatrix A B))
            (sfrjCentralDiffJacobian sfrjConcreteLayer1 sfrjConcreteLayer2 sfrjConcreteLayer3 0)
            sfrjNominalR2 P)
          0 0 0 = 0 := by
      simp [dmacControlLaw_def]
    rw [hu0, Pi.zero_apply, heatFluxModulation_zero]

/-- Joint intended-domain non-vacuity theorem uniting all four architectural modules on the
paper's SFRJ dimensions (`Fin 2` normalized state, `Fin 1` control input, `Fin 1` thrust output)
and nominal hyperparameters (`λ = 0.995`, `R_Θ = 10² I_3`, `R_1 = I_3`, `R_2 = 1`,
`w_0 = 2 × 10⁶`, `K_w = 10⁵`, `ε = 10⁻⁷`, `2-10-10-1` `tansig` neural network):
1. At every step `k`, the RLS information and covariance matrices are positive definite with
   `P_k = Q_k⁻¹`, and `rlsEstimate` is the unique global minimizer of `rlsCost`.
2. For any `2-10-10-1` `tansig` neural network `(L₁, L₂, L₃)`, each entry of
   `sfrjCentralDiffJacobian` approximates `exactOutputJacobian` with `O(ε²)` error as `ε → 0`.
3. On the nontrivial SFRJ benchmark linearization `(A, B, C)` with nominal weights `(R_1, R_2)`,
   the LQI augmented pair is controllable with a unique `PosDef` stabilizing DARE solution, and
   under the constant thrust command `r = 1000 N` (`sfrjConstantThrustCmd 0`), the closed-loop
   output converges to `1000 N`
   (`Tendsto (fun k ↦ C *ᵥ ξ_traj k) atTop (𝓝 (sfrjConstantThrustCmd 0))`)
   with positive modulated heat flux `w = 2 × 10⁶ W/m²` at equilibrium (`u = 0`). -/
theorem sfrjEndToEnd_nonvacuity
    (L₁ : NeuralNetwork.AffineLayer 2 10)
    (L₂ : NeuralNetwork.AffineLayer 10 10)
    (L₃ : NeuralNetwork.AffineLayer 10 1)
    (ξ_seq : ℕ → Fin 2 → ℝ) (φ_seq : ℕ → Fin 2 ⊕ Fin 1 → ℝ)
    (ξ₀ : Fin 2 → ℝ) (q₀ : Fin 1 → ℝ) :
    (∀ k : ℕ,
      (rlsInfoMat sfrjNominalForgettingFactor sfrjNominalRTheta φ_seq k).PosDef ∧
      (rlsCovMat sfrjNominalForgettingFactor sfrjNominalRTheta φ_seq k).PosDef ∧
      rlsCovMat sfrjNominalForgettingFactor sfrjNominalRTheta φ_seq k =
        (rlsInfoMat sfrjNominalForgettingFactor sfrjNominalRTheta φ_seq k)⁻¹ ∧
      (∀ Θ : Matrix (Fin 2) (Fin 2 ⊕ Fin 1) ℝ,
        IsMinOn (rlsCost sfrjNominalForgettingFactor sfrjNominalRTheta ξ_seq φ_seq k)
          Set.univ Θ ↔
        Θ = rlsEstimate sfrjNominalForgettingFactor sfrjNominalRTheta ξ_seq φ_seq k)) ∧
    (∀ j : Fin 2,
      (fun ε ↦
        centralDiffJacobian
          (fun x ↦
            (mkTwoHiddenLayerANN L₁ L₂ L₃).realize tansig x
              ((0 : Fin 1).cast (outDim_mkTwoHiddenLayerANN L₁ L₂ L₃).symm))
          ε ξ₀ 0 j -
        exactOutputJacobian
          (fun x ↦
            (mkTwoHiddenLayerANN L₁ L₂ L₃).realize tansig x
              ((0 : Fin 1).cast (outDim_mkTwoHiddenLayerANN L₁ L₂ L₃).symm))
          ξ₀ 0 j) =O[nhdsWithin 0 {0}ᶜ] fun ε ↦ ε ^ 2) ∧
    (let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 1, 0]
     let B : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]
     let C : Matrix (Fin 1) (Fin 2) ℝ := !![0, 1]
     let Kξ : Matrix (Fin 1) (Fin 2) ℝ := !![-1, -1]
     let Kq : Matrix (Fin 1) (Fin 1) ℝ := !![1]
     Matrix.IsControllable (lqiAugStateMat A C) (lqiAugInputMat (ιy := Fin 1) B) ∧
     (∃! P : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ,
       Matrix.IsStabilizingDARE (lqiAugStateMat A C) (lqiAugInputMat B)
         sfrjNominalR1 sfrjNominalR2 P ∧ P.PosDef) ∧
     ∃ (ξ_traj : ℕ → Fin 2 → ℝ) (q_traj : ℕ → Fin 1 → ℝ),
       ξ_traj 0 = ξ₀ ∧ q_traj 0 = q₀ ∧
       (∀ k, ξ_traj (k + 1) =
         A *ᵥ ξ_traj k + B *ᵥ dmacControlLaw Kξ Kq (ξ_traj k) (q_traj k) 0) ∧
       (∀ k, q_traj (k + 1) =
         integratorStep (q_traj k) (sfrjConstantThrustCmd k) (C *ᵥ ξ_traj k)) ∧
       Tendsto (fun k ↦ C *ᵥ ξ_traj k) atTop (𝓝 (sfrjConstantThrustCmd 0)) ∧
       0 < heatFluxModulation sfrjNominalHeatFlux sfrjHeatFluxGain 0) := by
  have hlam := sfrjNominalForgettingFactor_mem_Ioc.1
  have hRΘ := posDef_sfrjNominalRTheta
  refine ⟨fun k ↦ ?_, fun j ↦ sfrjNN_centralDiffJacobian_isBigO L₁ L₂ L₃ ξ₀ j, ?_⟩
  · exact ⟨posDef_rlsInfoMat hlam hRΘ φ_seq k, posDef_rlsCovMat hlam hRΘ φ_seq k,
      rlsCovMat_eq_inv_rlsInfoMat hlam hRΘ φ_seq k,
      isMinOn_rlsCost_univ_iff hlam hRΘ ξ_seq φ_seq k⟩
  · intro A B C Kξ Kq
    obtain ⟨hctrl, hDARE⟩ := sfrjBenchmarkPlant_lqi_isControllable
    obtain ⟨ξ_traj, q_traj, hξ0, hq0, hξ_step, hq_step, hlim, hw0⟩ :=
      sfrjBenchmarkPlant_deadbeat_step_tracking ξ₀ q₀ (sfrjConstantThrustCmd 0)
    refine ⟨hctrl, ?_, ξ_traj, q_traj, hξ0, hq0, hξ_step, hq_step, hlim, ?_⟩
    · simpa [sfrjNominalR1, sfrjNominalR2] using hDARE
    · unfold sfrjNominalHeatFlux sfrjHeatFluxGain
      rw [hw0]
      norm_num

end EndToEndArchitecture

end Papers.arxiv_2601_02429
