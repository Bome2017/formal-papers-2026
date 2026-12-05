module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayush Jha, Ali Jaffri, Frank Fabozzi,
   "Credit Capacity and the Propagation of Funding Shocks: Evidence from U.S. and Brazilian
   Financial Intermediaries", arXiv:2606.11566 (v1), https://arxiv.org/abs/2606.11566v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_11566.CapacityDynamics
public import Papers.arxiv_2606_11566.DiateAndCounterfactuals

/-!
# Source Discrepancy Counterexamples and Sharp Repairs

This module provides compiling mathematical counterexamples on genuine model parameters for four
formula discrepancies in Jha, Jaffri, and Fabozzi (`arXiv:2606.11566v1`, `JFS__2_.tex`), paired
with the exact repaired statements proved in `CapacityDynamics` and `DiateAndCounterfactuals`.

## Main declarations

- `paperCrisisPathFormula`: literal formula in `eq:crisis_path` (Section 3.6 and Appendix A.7)
  carrying `(1 - ρ ^ h)` in front of the discounted policy sum.
- `errata_crisis_path_counterexample`: concrete counterexample (`ρ = 1/2`, `h = 2`) showing that
  unrolling `eq:lom` gives `3/4` whereas `paperCrisisPathFormula` evaluates to `9/8`, together with
  the exact repaired identity `errata_crisis_path_repair`.
- `errata_backstop_scaling_counterexample`: concrete counterexample (`ρ = 1/2`, `h = 1`, `T = 1`)
  showing the `(1 - ρ)` factor omitted between `eq:lom` and the backstop capacity path in
  Appendix A.10 (`eq:mult`).
- `paperCostChannelFormula`, `errata_cost_channel_counterexample`: concrete counterexample showing
  that `- (θ₂ * IRF_{r^{BL}} / φ) * (∂ log L^U / ∂ ω)` in Proposition 3 (`prop:decomp`) has the
  opposite sign of the true first-order cost effect when `φ > 0`, `θ₂ > 0`, and `IRF_{r^{BL}} > 0`.
- `errata_prop_psi_slack_counterexample`: concrete counterexample showing that on the slack regime
  (`L^U < D + λ BL`), `DIATE(h)` is identically zero and invariant to `ψ`, whereas the strict
  upward shift in Proposition 5 (`prop:psi`) operates on binding institutions.

## Source correspondence

- `eq:crisis_path` (Section 3.6, Appendix A.7), `prop:decomp` (Appendix A.8),
  `eq:mult` (Appendix A.10), `prop:psi` (Appendix A.11)

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2606_11566

open MeasureTheory

/-! ### 1. Discrepancy in `eq:crisis_path` (Factor `(1 - ρ^h)` vs `(1 - ρ)`) -/

/-- Literal policy-augmented crisis path written in `eq:crisis_path` (Section 3.6 and
Appendix A.7), which places `(1 - ρ ^ h)` rather than `(1 - ρ)` before the discounted policy
sum `∑_{j=1}^h ρ^{h-j} (Ξ_j - Ξ_0)`. -/
def paperCrisisPathFormula (lamSS ρ α_lam γ_Ξ Ξ₀ : ℝ) (Ξ : ℕ → ℝ) (h : ℕ) : ℝ :=
  lamSS + ρ ^ h * α_lam +
    (1 - ρ ^ h) * γ_Ξ * ∑ j ∈ Finset.range h, ρ ^ (h - 1 - j) * (Ξ (j + 1) - Ξ₀)

/-- Concrete counterexample to the literal formula in `eq:crisis_path`: for `ρ = 1/2`, `h = 2`,
`γ_Ξ = 1`, `Ξ₀ = 0`, `Ξ₁ = Ξ₂ = 1`, `α_λ = 0`, and `lamSS = 0`, iterating the paper's AR(1) law
of motion `eq:lom` yields `3/4`, whereas `paperCrisisPathFormula` evaluates to `9/8`. -/
theorem errata_crisis_path_counterexample :
    let Ξ : ℕ → ℝ := fun _ ↦ 1
    let zeroShock : ℕ → ℝ := fun _ ↦ 0
    crisisCapacityPath 0 0 1 0 0 0 (1 / 2) 0 Ξ zeroShock 2 = 3 / 4 ∧
      paperCrisisPathFormula 0 (1 / 2) 0 1 0 Ξ 2 = 9 / 8 ∧
      crisisCapacityPath 0 0 1 0 0 0 (1 / 2) 0 Ξ zeroShock 2 ≠
        paperCrisisPathFormula 0 (1 / 2) 0 1 0 Ξ 2 := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [crisisCapacityPath_zero_shock]
    simp [steadyStateMean_apply, Finset.sum_range_succ]
    norm_num
  · simp [paperCrisisPathFormula, Finset.sum_range_succ]
    norm_num
  · rw [crisisCapacityPath_zero_shock]
    simp [steadyStateMean_apply, paperCrisisPathFormula, Finset.sum_range_succ]
    norm_num

/-- Sharp repair of `eq:crisis_path`: unrolling `eq:lom` gives `(1 - ρ) * γ_Ξ` before the
discounted policy sum `∑_{j=0}^{h-1} ρ^{h-1-j} (Ξ_{j+1} - Ξ₀)`. -/
theorem errata_crisis_path_repair (lamBar α_lam γ_Ξ Ξ₀ ψ k_SS ρ σ_lam : ℝ)
    (Ξ : ℕ → ℝ) (h : ℕ) :
    crisisCapacityPath lamBar α_lam γ_Ξ Ξ₀ ψ k_SS ρ σ_lam Ξ (fun _ ↦ 0) h =
      steadyStateMean lamBar γ_Ξ Ξ₀ ψ k_SS + ρ ^ h * α_lam +
        (1 - ρ) * γ_Ξ * ∑ j ∈ Finset.range h, ρ ^ (h - 1 - j) * (Ξ (j + 1) - Ξ₀) :=
  crisisCapacityPath_zero_shock lamBar α_lam γ_Ξ Ξ₀ ψ k_SS ρ σ_lam Ξ h

/-! ### 2. Discrepancy in Policy Backstop Path Scaling (`eq:lom` vs Appendix A.10) -/

/-- Concrete counterexample showing that iterating `eq:lom` with a one-period backstop `Ξ* = 1`
(`Ξ₀ = 0`, `ρ = 1/2`, `γ_Ξ = 1`, `h = 1`, `T = 1`) shifts capacity by `(1 - ρ) * (1 + ρ) = 3/4`
(`backstopCapacityPathScaled`), whereas the unscaled formula in Appendix A.10
(`backstopCapacityPath`) shifts capacity by `1 + ρ = 3/2`. -/
theorem errata_backstop_scaling_counterexample :
    backstopCapacityPathScaled 0 1 1 0 (1 / 2) 1 1 = 3 / 4 ∧
      backstopCapacityPath 0 1 1 0 (1 / 2) 1 1 = 3 / 2 ∧
      backstopCapacityPathScaled 0 1 1 0 (1 / 2) 1 1 ≠
        backstopCapacityPath 0 1 1 0 (1 / 2) 1 1 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [backstopCapacityPathScaled_def, backstopDiscountSum_def, Finset.sum_range_succ]
    norm_num
  · simp [backstopCapacityPath_def, backstopDiscountSum_def, Finset.sum_range_succ]
    norm_num
  · simp [backstopCapacityPathScaled_def, backstopCapacityPath_def, backstopDiscountSum_def,
      Finset.sum_range_succ]
    norm_num

/-! ### 3. Discrepancy in Proposition 3 Cost-Channel Formula (`prop:decomp`) -/

/-- Literal first-order cost-channel formula written in Proposition 3 (`prop:decomp`,
Appendix A.8): `- (θ₂ * IRF_{r^{BL}} / φ) * E[∂ log L^U / ∂ ω]`. -/
noncomputable def paperCostChannelFormula (θ₂ irfRBL φ expectedDLogLUdOmega : ℝ) : ℝ :=
  -(θ₂ * irfRBL / φ) * expectedDLogLUdOmega

/-- Concrete counterexample to the literal sign and `1/φ` factor in Proposition 3's cost-channel
expression: for `A = 10`, `χ = 1`, `φ = 2`, `ζ = 0`, `Z = 0`, `ω = 1`, `θ₂ = 1`, and a positive
wholesale-rate shock `irfRBL = 1`, unconstrained lending falls (`log L^U(2) - log L^U(1) < 0`)
and the exact chain-rule first-order effect `θ₂ * irfRBL * dLogLU` is `-1/9 < 0`, whereas
`paperCostChannelFormula` (`diateCostApprox 1 2 1 dLogLU`) is `+1/18 > 0`. -/
theorem errata_cost_channel_counterexample :
    let dLogLU := -1 / (10 - 1 * 1 + 0 * 0)
    Real.log (unconstrainedLending 10 1 2 0 0 2) -
        Real.log (unconstrainedLending 10 1 2 0 0 1) < 0 ∧
      1 * 1 * dLogLU < 0 ∧
      0 < diateCostApprox 1 2 1 dLogLU := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [unconstrainedLending_def, unconstrainedLending_def]
    norm_num
    exact Real.log_lt_log (by norm_num) (by norm_num)
  · norm_num
  · simp [diateCostApprox_def]
    norm_num

/-! ### 4. Regime Scope in Proposition 5 (`prop:psi`: Slack vs Binding Regime) -/

/-- Concrete counterexample showing that on a probability space where every institution remains
strictly in the slack regime (`L^U < D + λ BL`), `diateEvent` is identically `0` regardless of
`ψ` (no upward shift in `DIATE(h)`), whereas strict upward shifting holds on binding
institutions (`diate_mono_psi`). -/
theorem errata_prop_psi_slack_counterexample {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (E : Set Ω) (h : ℕ)
    (lamBar γ_Ξ Ξ₀ k_SS ρ α_lam ψ₁ ψ₂ A χ φ ζ Z ω D BL : ℝ)
    (hsl₁ : ∀ ω₀ ∈ E,
      unconstrainedLending A χ φ ζ Z ω ≤
        capacityBound D (noPolicyCrisisPath
          (steadyStateMean lamBar γ_Ξ Ξ₀ ψ₁ k_SS) ρ α_lam h) BL)
    (hsl₂ : ∀ ω₀ ∈ E,
      unconstrainedLending A χ φ ζ Z ω ≤
        capacityBound D (noPolicyCrisisPath
          (steadyStateMean lamBar γ_Ξ Ξ₀ ψ₂ k_SS) ρ α_lam h) BL)
    (hsl₀₁ : ∀ ω₀ ∈ E,
      unconstrainedLending A χ φ ζ Z ω ≤
        capacityBound D (steadyStateMean lamBar γ_Ξ Ξ₀ ψ₁ k_SS) BL)
    (hsl₀₂ : ∀ ω₀ ∈ E,
      unconstrainedLending A χ φ ζ Z ω ≤
        capacityBound D (steadyStateMean lamBar γ_Ξ Ξ₀ ψ₂ k_SS) BL) :
    let L1 (ψ : ℝ) (_ : Ω) :=
      equilibriumLending A χ φ ζ Z ω D
        (noPolicyCrisisPath (steadyStateMean lamBar γ_Ξ Ξ₀ ψ k_SS) ρ α_lam h) BL
    let L0 (ψ : ℝ) (_ : Ω) :=
      equilibriumLending A χ φ ζ Z ω D (steadyStateMean lamBar γ_Ξ Ξ₀ ψ k_SS) BL
    diateEvent P E (L1 ψ₁) (L0 ψ₁) = 0 ∧
      diateEvent P E (L1 ψ₂) (L0 ψ₂) = 0 := by
  dsimp only
  have heq1 : ∀ ω₀ ∈ E,
      equilibriumLending A χ φ ζ Z ω D
        (noPolicyCrisisPath (steadyStateMean lamBar γ_Ξ Ξ₀ ψ₁ k_SS) ρ α_lam h) BL =
      equilibriumLending A χ φ ζ Z ω D (steadyStateMean lamBar γ_Ξ Ξ₀ ψ₁ k_SS) BL := by
    intro ω₀ hω₀
    rw [equilibriumLending_def, equilibriumLending_def,
      min_eq_left (hsl₁ ω₀ hω₀), min_eq_left (hsl₀₁ ω₀ hω₀)]
  have heq2 : ∀ ω₀ ∈ E,
      equilibriumLending A χ φ ζ Z ω D
        (noPolicyCrisisPath (steadyStateMean lamBar γ_Ξ Ξ₀ ψ₂ k_SS) ρ α_lam h) BL =
      equilibriumLending A χ φ ζ Z ω D (steadyStateMean lamBar γ_Ξ Ξ₀ ψ₂ k_SS) BL := by
    intro ω₀ hω₀
    rw [equilibriumLending_def, equilibriumLending_def,
      min_eq_left (hsl₂ ω₀ hω₀), min_eq_left (hsl₀₂ ω₀ hω₀)]
  refine ⟨?_, ?_⟩
  · simp only [diateEvent_def, logLendingDiff_def]
    have hzero : ∫ ω₀ in E,
        (Real.log (equilibriumLending A χ φ ζ Z ω D
          (noPolicyCrisisPath (steadyStateMean lamBar γ_Ξ Ξ₀ ψ₁ k_SS) ρ α_lam h) BL) -
         Real.log (equilibriumLending A χ φ ζ Z ω D
          (steadyStateMean lamBar γ_Ξ Ξ₀ ψ₁ k_SS) BL)) ∂P = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun ω₀ hω₀ ↦ ?_
      rw [heq1 ω₀ hω₀, sub_self]
    rw [hzero, mul_zero]
  · simp only [diateEvent_def, logLendingDiff_def]
    have hzero : ∫ ω₀ in E,
        (Real.log (equilibriumLending A χ φ ζ Z ω D
          (noPolicyCrisisPath (steadyStateMean lamBar γ_Ξ Ξ₀ ψ₂ k_SS) ρ α_lam h) BL) -
         Real.log (equilibriumLending A χ φ ζ Z ω D
          (steadyStateMean lamBar γ_Ξ Ξ₀ ψ₂ k_SS) BL)) ∂P = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun ω₀ hω₀ ↦ ?_
      rw [heq2 ω₀ hω₀, sub_self]
    rw [hzero, mul_zero]

end Papers.arxiv_2606_11566
