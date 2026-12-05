module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefanos Georgiadis, "Analysis of a
   nonisothermal Maxwell--Stefan system with degenerate thermal conductivity", arXiv:2606.13235,
   https://arxiv.org/abs/2606.13235. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_13235.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Sound Algebraic Identities and Renormalized Truncation Bounds for `arXiv:2606.13235`

This module formalizes the logically independent, mathematically sound algebraic and renormalized
truncation results from `main.tex`:

1. Vanishing of the ideal-gas enthalpy-flux sum `∑_{j=1}^n (h_j / ρ_j) J_j = 0` (`L92, L108`)
   under `(A5)` (`R_j = c_j = 1`, `h_j = 2 ρ_j θ`) and `\eqref{constraint}` (`∑ J_j = 0`).
2. Pointwise heat-dissipation expansion (`L333`) and power-gradient coefficient identities
   (`L138`, `L351--353` vs `L423--425`, `L460`, `L464`) relating the formal renormalized energy
   identity `\eqref{renormenergy}` (`(α + 2)`-scaled form) to the `B_k`-normalized inequality
   `\eqref{prelim}`.
3. Truncated test antiderivative `β_k(s) = min(s^{α+1}, k)` and `B_k(s) = ∫_0^s β_k(r) dr`
   (`L360-445`, `\eqref{dom}`): nonnegativity, `0 ≤ B_k(s) ≤ k s`, monotonicity in `k`, closed-form
   upper bound `B_k(s) ≤ s^{α+2} / (α + 2)`, and convergence `B_k(s) → s^{α+2} / (α + 2)` as
   `k → ∞`.
4. Regularized initial data (`L267--273`, `L318--328`, `L557--567`), regularized conductivity
   growth bounds (`L268`, `L302`), density entropy bounds (`L527`), logarithmic growth (`L531`),
   and space-time integrability exponents (`L472--476`).

## Main declarations

* `Papers.arxiv_2606_13235.enthalpyFluxSum_eq_zero`: `∑_j (h_j / ρ_j) • J_j = 0` when
  `∑_j J_j = 0` and `ρ_j ≠ 0`.
* `Papers.arxiv_2606_13235.approxHeatDissipation_pointwise`: expansion of
  `κ^ε(s) ‖g‖² / s²` into `4/α² ‖gHalf‖² + ε ‖gLog‖² + ε ‖g‖²`.
* `Papers.arxiv_2606_13235.renormEnergy_prelim_coeff_scaling`: exact `(α + 2)` scaling factor
  relating `\eqref{prelim}` (`L423--425`) to `\eqref{renormenergy}` (`L351--353`).
* `Papers.arxiv_2606_13235.truncBeta`, `Papers.arxiv_2606_13235.truncAntideriv`:
  renormalization functions `β_k` and `B_k`.
* `Papers.arxiv_2606_13235.truncAntideriv_nonneg`,
  `Papers.arxiv_2606_13235.truncAntideriv_le_mul`,
  `Papers.arxiv_2606_13235.truncAntideriv_mono_k`,
  `Papers.arxiv_2606_13235.truncAntideriv_le_rpow_div`,
  `Papers.arxiv_2606_13235.tendsto_truncAntideriv_atTop`: truncation inequalities (`\eqref{dom}`)
  and monotone limit as `k → ∞`.
* `Papers.arxiv_2606_13235.approxInitialDensity_bounds`,
  `Papers.arxiv_2606_13235.tendsto_approxInitialDensity`,
  `Papers.arxiv_2606_13235.approxInitialTemp_mem_Icc`,
  `Papers.arxiv_2606_13235.log_approxInitialTemp_eq`,
  `Papers.arxiv_2606_13235.abs_log_approxInitialTemp_le`,
  `Papers.arxiv_2606_13235.tendsto_log_approxInitialTemp`: Section 3 initial-data truncation
  bounds and `L^1` convergence of `log θ^σ`.
* `Papers.arxiv_2606_13235.approxConductivity_bounds`,
  `Papers.arxiv_2606_13235.density_entropy_term_bounds`,
  `Papers.arxiv_2606_13235.density_entropy_integral_bounds`,
  `Papers.arxiv_2606_13235.log_le_one_add_rpow`,
  `Papers.arxiv_2606_13235.compactness_exponent_identity`: quadratic conductivity growth, density
  entropy bounds, logarithmic growth, and compactness exponent identity.

## Source correspondence

* `main.tex` lines 91--108:
  `enthalpyFluxSum_eq_zero`.
* `main.tex` lines 267--278, 302, 318--328, 555--567:
  `approxInitialDensity_bounds`, `tendsto_approxInitialDensity`, `approxInitialTemp_mem_Icc`,
  `log_approxInitialTemp_eq`, `abs_log_approxInitialTemp_le`, `tendsto_log_approxInitialTemp`,
  `approxConductivity_bounds`.
* `main.tex` lines 332--335: `approxHeatDissipation_pointwise`.
* `main.tex` lines 351--354, 418--425, 460--476: `renormEnergy_dissipation_pointwise`,
  `renormEnergy_prelim_coeff_scaling`, `approxHeatFlux_coeff_decomp`,
  `compactness_exponent_identity`.
* `main.tex` lines 359--445: `truncBeta`,
  `truncAntideriv`, and all `truncAntideriv_*` / `tendsto_truncAntideriv_atTop` lemmas.
* `main.tex` lines 527--532: `density_entropy_term_bounds`,
  `density_entropy_integral_bounds`, `log_le_one_add_rpow`.

## Formalization Notes

None for the algebraic and truncation estimates in this module (see
`README.md#formalization-notes` for the Maxwell--Stefan linear-system collapse and dual-space
pairing discrepancies).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2606_13235

/-! ### Ideal-Gas Enthalpy Flux Cancellation and Section 3 Dissipation Algebra -/

/-- Under `(A5)` (`R_j = c_j = 1`, so `h_j = 2 ρ_j θ`) and `\eqref{constraint}` (`∑_j J_j = 0`),
the enthalpy-flux sum `∑_j (h_j / ρ_j) • J_j` in `\eqref{heatflux}` (`L92, L108`) vanishes
whenever `ρ_j ≠ 0`. -/
theorem enthalpyFluxSum_eq_zero {n : ℕ} (ρ : Fin n → ℝ) (θ : ℝ) (J : Fin n → Space3)
    (hρ : ∀ j, ρ j ≠ 0) (hJ : ∑ j, J j = 0) :
    ∑ j : Fin n, (idealGasEnthalpy (ρ j) θ / ρ j) • J j = 0 := by
  have hterm : ∀ j : Fin n,
      (idealGasEnthalpy (ρ j) θ / ρ j) • J j = (2 * θ) • J j := fun j ↦ by
    rw [idealGasEnthalpy_def]
    congr 1
    field_simp [hρ j]
  simp_rw [hterm, ← Finset.smul_sum, hJ, smul_zero]

/-- Pointwise algebraic identity for the regularized heat dissipation (`L333`):
for `θ > 0`, `α ≠ 0`, and gradient `g`,
`κ^ε(θ) ‖g‖² / θ² = (4 / α²) ‖((α/2) θ^{α/2 - 1}) • g‖² + ε ‖θ⁻¹ • g‖² + ε ‖g‖²`. -/
theorem approxHeatDissipation_pointwise {α ε θ : ℝ} (hα : α ≠ 0) (hθ : 0 < θ) (g : Space3) :
    approxConductivity α ε θ * ‖g‖ ^ 2 / θ ^ 2 =
      (4 / α ^ 2) * ‖((α / 2) * θ ^ (α / 2 - 1)) • g‖ ^ 2 +
        ε * ‖θ⁻¹ • g‖ ^ 2 + ε * ‖g‖ ^ 2 := by
  have hθ0 : θ ≠ 0 := hθ.ne'
  rw [approxConductivity_of_nonneg α ε hθ.le]
  simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hsq : (θ ^ (α / 2 - 1)) ^ 2 = θ ^ (α - 2) := by
    rw [← Real.rpow_natCast (θ ^ (α / 2 - 1)) 2, ← Real.rpow_mul hθ.le]
    congr 1
    ring
  have hpow : θ ^ (α - 2) = θ ^ α / θ ^ 2 := by
    rw [sub_eq_add_neg, Real.rpow_add hθ, Real.rpow_neg hθ.le, Real.rpow_two, div_eq_mul_inv]
  rw [hsq, hpow]
  field_simp [hα, hθ0]
  ring

/-- Pointwise algebraic identity for the renormalized energy dissipation (`L418`, `\eqref{prelim}`):
for `θ > 0` and `α > 0`,
`κ^ε(θ) * (α + 1) * θ^α * ‖g‖² = (α+1)⁻¹ ‖∇(θ^{α+1})‖² + 4ε(α+1)/(α+2)² ‖∇(θ^{α/2+1})‖² +
4ε(α+1)/(α+4)² ‖∇(θ^{α/2+2})‖²`, where the gradients are expanded by the chain rule from `g = ∇θ`.
-/
theorem renormEnergy_dissipation_pointwise {α ε θ : ℝ} (hα : 0 < α) (hθ : 0 < θ) (g : Space3) :
    approxConductivity α ε θ * ((α + 1) * θ ^ α) * ‖g‖ ^ 2 =
      (α + 1)⁻¹ * ‖((α + 1) * θ ^ α) • g‖ ^ 2 +
        (4 * ε * (α + 1) / (α + 2) ^ 2) * ‖((α / 2 + 1) * θ ^ (α / 2)) • g‖ ^ 2 +
        (4 * ε * (α + 1) / (α + 4) ^ 2) * ‖((α / 2 + 2) * θ ^ (α / 2 + 1)) • g‖ ^ 2 := by
  have hα1 : α + 1 ≠ 0 := by linarith
  have hα2 : α + 2 ≠ 0 := by linarith
  have hα4 : α + 4 ≠ 0 := by linarith
  rw [approxConductivity_of_nonneg α ε hθ.le]
  simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have h1 : (θ ^ α) ^ 2 = θ ^ (2 * α) := by
    rw [← Real.rpow_natCast (θ ^ α) 2, ← Real.rpow_mul hθ.le]; congr 1; ring
  have h2 : (θ ^ (α / 2)) ^ 2 = θ ^ α := by
    rw [← Real.rpow_natCast (θ ^ (α / 2)) 2, ← Real.rpow_mul hθ.le]; congr 1; ring
  have h3 : (θ ^ (α / 2 + 1)) ^ 2 = θ ^ (α + 2) := by
    rw [← Real.rpow_natCast (θ ^ (α / 2 + 1)) 2, ← Real.rpow_mul hθ.le]; congr 1; ring
  have h2a : θ ^ (2 * α) = θ ^ α * θ ^ α := by
    rw [show 2 * α = α + α by ring, Real.rpow_add hθ]
  have ha2 : θ ^ (α + 2) = θ ^ α * θ ^ 2 := by
    rw [Real.rpow_add hθ, Real.rpow_two]
  rw [h1, h2, h3, h2a, ha2]
  field_simp [hα1, hα2, hα4]
  ring

/-- Exact `(α + 2)` normalization scaling between `\eqref{prelim}` (`L423--425`, coming from
`B_k(s) → s^{α + 2} / (α + 2)`) and `\eqref{renormenergy}` (`L351--353`, where both sides are
multiplied uniformly by `α + 2`): multiplying the three dissipation coefficients of `\eqref{prelim}`
by `α + 2` yields the corresponding coefficients in `\eqref{renormenergy}`. -/
theorem renormEnergy_prelim_coeff_scaling {α ε : ℝ} (hα : 0 < α) :
    (α + 2) * (α + 1)⁻¹ = (α + 2) / (α + 1) ∧
      (α + 2) * (4 * ε * (α + 1) / (α + 2) ^ 2) = 4 * ε * (α + 1) / (α + 2) ∧
      (α + 2) * (4 * ε * (α + 1) / (α + 4) ^ 2) =
        4 * ε * (α + 1) * (α + 2) / (α + 4) ^ 2 := by
  have hα2 : α + 2 ≠ 0 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · exact (div_eq_mul_inv (α + 2) (α + 1)).symm
  · field_simp [hα2]
  · ring

/-- Exact algebraic decomposition of the regularized heat-flux term `κ^ε(θ) g` (`L460`, `L464`):
`κ^ε(θ) • g = (α + 1)⁻¹ • ((α + 1) θ^α • g) + ε • g +
(2 * √ε / (α + 4)) θ^{1 - α/2} • (√ε * (α/2 + 2) θ^{α/2 + 1} • g)`. -/
theorem approxHeatFlux_coeff_decomp {α ε θ : ℝ} (hα : 0 < α) (hε : 0 < ε) (hθ : 0 < θ)
    (g : Space3) :
    approxConductivity α ε θ • g =
      (α + 1)⁻¹ • (((α + 1) * θ ^ α) • g) + ε • g +
        ((2 * Real.sqrt ε / (α + 4)) * θ ^ (1 - α / 2)) •
          ((Real.sqrt ε * (α / 2 + 2) * θ ^ (α / 2 + 1)) • g) := by
  have hα1 : α + 1 ≠ 0 := by linarith
  have hα4 : α + 4 ≠ 0 := by linarith
  have hpow : θ ^ (1 - α / 2) * θ ^ (α / 2 + 1) = θ ^ 2 := by
    rw [← Real.rpow_add hθ, show (1 - α / 2) + (α / 2 + 1) = (2 : ℝ) by ring, Real.rpow_two]
  rw [approxConductivity_of_nonneg α ε hθ.le, mul_add, add_smul, add_smul, ← add_assoc]
  simp only [smul_smul, mul_one]
  congr 1
  · congr 1
    congr 1
    field_simp [hα1]
  · congr 1
    calc
      ε * θ ^ 2
        = ε * 1 * θ ^ 2 := by ring
      _ = (Real.sqrt ε * Real.sqrt ε) * ((2 * (α / 2 + 2)) / (α + 4)) *
            (θ ^ (1 - α / 2) * θ ^ (α / 2 + 1)) := by
          rw [Real.mul_self_sqrt hε.le, hpow]
          congr 1
          field_simp [hα4]; ring
      _ = (2 * Real.sqrt ε / (α + 4)) * θ ^ (1 - α / 2) *
          (Real.sqrt ε * (α / 2 + 2) * θ ^ (α / 2 + 1)) := by ring

/-! ### Renormalized Truncations `β_k` and `B_k` (`L360--445`) -/

/-- Truncated renormalization nonlinearity `β_k(s) = min(s^{α+1}, k)` for `s ≥ 0` (`L360`). -/
def truncBeta (α k s : ℝ) : ℝ :=
  min (if 0 ≤ s then s ^ (α + 1) else 0) k

/-- Definitional unfolding of `truncBeta`. -/
theorem truncBeta_def (α k s : ℝ) :
    truncBeta α k s = min (if 0 ≤ s then s ^ (α + 1) else 0) k := by
  rw [truncBeta]

@[simp, grind =]
theorem truncBeta_of_nonneg (α k : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    truncBeta α k s = min (s ^ (α + 1)) k := by
  rw [truncBeta_def, ite_eq_left_iff.mpr (fun h ↦ absurd hs h)]

/-- Continuity of `truncBeta α k` for `α > 0`. -/
theorem continuous_truncBeta {α : ℝ} (hα : 0 < α) (k : ℝ) :
    Continuous (truncBeta α k) := by
  have hp : (fun s : ℝ ↦ if 0 ≤ s then s ^ (α + 1) else 0) =
      fun s : ℝ ↦ (max s 0) ^ (α + 1) := by
    funext s
    by_cases hs : 0 ≤ s
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hs h), max_eq_left hs]
    · have hs0 : s ≤ 0 := le_of_not_ge hs
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hs), max_eq_right hs0,
        Real.zero_rpow (by linarith)]
  have hcont : Continuous (fun s : ℝ ↦ if 0 ≤ s then s ^ (α + 1) else 0) := by
    rw [hp]
    exact (continuous_id.max continuous_const).rpow_const (fun _ ↦ Or.inr (by linarith))
  exact hcont.min continuous_const

/-- Nonnegativity of `truncBeta α k s` for `k ≥ 0`. -/
theorem truncBeta_nonneg {α k : ℝ} (hk : 0 ≤ k) (s : ℝ) :
    0 ≤ truncBeta α k s := by
  rw [truncBeta_def]
  refine le_min ?_ hk
  split_ifs with hs
  · positivity
  · exact le_rfl

/-- Upper bound `truncBeta α k s ≤ k`. -/
theorem truncBeta_le_k (α k s : ℝ) :
    truncBeta α k s ≤ k :=
  min_le_right _ _

/-- Upper bound `truncBeta α k s ≤ s^{α + 1}` for `s ≥ 0`. -/
theorem truncBeta_le_rpow {α : ℝ} (k : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    truncBeta α k s ≤ s ^ (α + 1) := by
  rw [truncBeta_of_nonneg α k hs]
  exact min_le_left _ _

/-- Monotonicity of `truncBeta α k` in the truncation level `k`. -/
theorem truncBeta_mono_k (α : ℝ) {k₁ k₂ : ℝ} (hk : k₁ ≤ k₂) (s : ℝ) :
    truncBeta α k₁ s ≤ truncBeta α k₂ s := by
  rw [truncBeta_def, truncBeta_def]
  exact min_le_min le_rfl hk

/-- Monotonicity of `truncBeta α k` in the state variable `s` for `α > 0`. -/
theorem truncBeta_mono_s {α : ℝ} (hα : 0 < α) (k : ℝ) :
    Monotone (truncBeta α k) := by
  intro s₁ s₂ hs
  rw [truncBeta_def, truncBeta_def]
  refine min_le_min ?_ le_rfl
  by_cases h1 : 0 ≤ s₁
  · have h2 : 0 ≤ s₂ := h1.trans hs
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h), ite_eq_left_iff.mpr (fun h ↦ absurd h2 h)]
    exact Real.rpow_le_rpow h1 hs (by linarith)
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1)]
    split_ifs with h2
    · positivity
    · exact le_rfl

/-- Truncated renormalization antiderivative `B_k(s) = ∫_0^s β_k(r) dr` (`L360`). -/
def truncAntideriv (α k s : ℝ) : ℝ :=
  ∫ r in (0 : ℝ)..s, truncBeta α k r

/-- Definitional unfolding of `truncAntideriv`. -/
theorem truncAntideriv_def (α k s : ℝ) :
    truncAntideriv α k s = ∫ r in (0 : ℝ)..s, truncBeta α k r := by
  rw [truncAntideriv]

@[simp]
theorem truncAntideriv_zero (α k : ℝ) : truncAntideriv α k 0 = 0 := by
  rw [truncAntideriv_def, intervalIntegral.integral_same]

/-- Nonnegativity `0 ≤ B_k(s)` for `k ≥ 0` and `s ≥ 0` (`L364`). -/
theorem truncAntideriv_nonneg {α k s : ℝ} (hk : 0 ≤ k) (hs : 0 ≤ s) :
    0 ≤ truncAntideriv α k s := by
  rw [truncAntideriv_def]
  exact intervalIntegral.integral_nonneg hs (fun r _ ↦ truncBeta_nonneg hk r)

/-- Linear growth bound `B_k(s) ≤ k s` for `s ≥ 0` (`L364`). -/
theorem truncAntideriv_le_mul {α : ℝ} (hα : 0 < α) (k : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    truncAntideriv α k s ≤ k * s := by
  rw [truncAntideriv_def]
  calc
    ∫ r in (0 : ℝ)..s, truncBeta α k r
      ≤ ∫ _r in (0 : ℝ)..s, k :=
        intervalIntegral.integral_mono_on hs
          ((continuous_truncBeta hα k).intervalIntegrable 0 s)
          intervalIntegrable_const
          (fun r _ ↦ truncBeta_le_k α k r)
    _ = k * s := by simp [mul_comm]

/-- Monotonicity `B_{k₁}(s) ≤ B_{k₂}(s)` for `k₁ ≤ k₂` and `s ≥ 0` (`\eqref{dom}`, `L430`). -/
theorem truncAntideriv_mono_k {α k₁ k₂ s : ℝ} (hα : 0 < α) (hk : k₁ ≤ k₂) (hs : 0 ≤ s) :
    truncAntideriv α k₁ s ≤ truncAntideriv α k₂ s := by
  rw [truncAntideriv_def, truncAntideriv_def]
  exact intervalIntegral.integral_mono_on hs
    ((continuous_truncBeta hα k₁).intervalIntegrable 0 s)
    ((continuous_truncBeta hα k₂).intervalIntegrable 0 s)
    (fun r _ ↦ truncBeta_mono_k α hk r)

/-- Power-law upper bound `B_k(s) ≤ s^{α + 2} / (α + 2)` for `s ≥ 0`, `α > 0` (`\eqref{dom}`,
`L430`). -/
theorem truncAntideriv_le_rpow_div {α k s : ℝ} (hα : 0 < α) (hs : 0 ≤ s) :
    truncAntideriv α k s ≤ s ^ (α + 2) / (α + 2) := by
  have hint_beta : IntervalIntegrable (truncBeta α k) volume 0 s :=
    (continuous_truncBeta hα k).intervalIntegrable 0 s
  have hint_rpow : IntervalIntegrable (fun r : ℝ ↦ r ^ (α + 1)) volume 0 s :=
    (continuous_id.rpow_const (fun _ ↦ Or.inr (by linarith))).intervalIntegrable 0 s
  have hmono : (∫ r in (0 : ℝ)..s, truncBeta α k r) ≤ ∫ r in (0 : ℝ)..s, r ^ (α + 1) :=
    intervalIntegral.integral_mono_on hs hint_beta hint_rpow
      (fun r hr ↦ truncBeta_le_rpow k hr.1)
  have hval : ∫ r in (0 : ℝ)..s, r ^ (α + 1) = s ^ (α + 2) / (α + 2) := by
    rw [integral_rpow (Or.inl (by linarith)),
      Real.zero_rpow (by linarith), sub_zero]
    rw [show (α + 1) + 1 = α + 2 by ring]
  rw [truncAntideriv_def]
  exact hmono.trans_eq hval

/-- Monotone limit `B_k(s) → s^{α + 2} / (α + 2)` as `k → ∞` (`L439`). In fact, equality holds
identically once `s^{α + 1} ≤ k`. -/
theorem tendsto_truncAntideriv_atTop {α s : ℝ} (hα : 0 < α) (hs : 0 ≤ s) :
    Tendsto (fun k : ℝ ↦ truncAntideriv α k s) atTop (𝓝 (s ^ (α + 2) / (α + 2))) := by
  have hval : ∫ r in (0 : ℝ)..s, r ^ (α + 1) = s ^ (α + 2) / (α + 2) := by
    rw [integral_rpow (Or.inl (by linarith)),
      Real.zero_rpow (by linarith), sub_zero]
    rw [show (α + 1) + 1 = α + 2 by ring]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (s ^ (α + 1))] with k hk
  rw [hval.symm, truncAntideriv_def, intervalIntegral.integral_of_le hs,
    intervalIntegral.integral_of_le hs]
  refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
  have hr0 : 0 ≤ r := hr.1.le
  have hrpow : r ^ (α + 1) ≤ s ^ (α + 1) :=
    Real.rpow_le_rpow hr0 hr.2 (by linarith)
  rw [truncBeta_of_nonneg α k hr0, min_eq_left (hrpow.trans hk)]

/-! ### Section 3 Regularized Initial Data, Conductivity Growth, and Entropy Bounds -/

/-- Bounds `0 ≤ ρ_i^σ(x, 0) ≤ 1` (`L318`) and total sum `∑_i ρ_i^σ(x, 0) = 1` (`L273`) for the
regularized initial mass fractions. -/
theorem approxInitialDensity_bounds {n : ℕ} (σ : ℝ) (hσ : 0 < σ)
    (ρ₀ : Fin n → Space3 → ℝ) {x : Space3}
    (hnonneg : ∀ i, 0 ≤ ρ₀ i x) (hsum : ∑ i : Fin n, ρ₀ i x = 1) :
    (∀ i, 0 ≤ approxInitialDensity n (ρ₀ i) σ x ∧
      approxInitialDensity n (ρ₀ i) σ x ≤ 1) ∧
      ∑ i : Fin n, approxInitialDensity n (ρ₀ i) σ x = 1 := by
  have hden : 0 < 1 + (n : ℝ) * σ := by positivity
  refine ⟨fun i ↦ ?_, ?_⟩
  · rw [approxInitialDensity_def]
    have hle : ρ₀ i x ≤ 1 := by
      rw [← hsum]
      exact Finset.single_le_sum (fun j _ ↦ hnonneg j) (Finset.mem_univ i)
    refine ⟨div_nonneg (add_nonneg (hnonneg i) hσ.le) hden.le,
      (div_le_one hden).mpr ?_⟩
    by_cases hn : n = 0
    · subst hn
      simp at hsum
    · have h1n : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hn)
      nlinarith
  · simp_rw [approxInitialDensity_def, ← Finset.sum_div, Finset.sum_add_distrib, hsum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact div_self hden.ne'

/-- Pointwise convergence `ρ_i^σ(x, 0) → ρ_i^0(x)` as `σ → 0^+` (`L328`, `L567`). -/
theorem tendsto_approxInitialDensity (n : ℕ) (ρ₀ : Space3 → ℝ) (x : Space3) :
    Tendsto (fun σ : ℝ ↦ approxInitialDensity n ρ₀ σ x) (𝓝[>] 0) (𝓝 (ρ₀ x)) := by
  simp_rw [approxInitialDensity_def]
  have hid : Tendsto (fun σ : ℝ ↦ σ) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hnum : Tendsto (fun σ : ℝ ↦ ρ₀ x + σ) (𝓝[>] 0) (𝓝 (ρ₀ x + 0)) :=
    tendsto_const_nhds.add hid
  have hden : Tendsto (fun σ : ℝ ↦ 1 + (n : ℝ) * σ) (𝓝[>] 0) (𝓝 (1 + (n : ℝ) * 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul hid)
  simpa [Pi.div_def] using Tendsto.div hnum hden (by norm_num)

/-- Boundedness away from zero and infinity: `σ ≤ θ^σ(x, 0) ≤ σ⁻¹` whenever `0 < σ ≤ 1`
(`L267, L273`). -/
theorem approxInitialTemp_mem_Icc (θ₀ : Space3 → ℝ) {σ : ℝ} (hσ_pos : 0 < σ) (hσ_le : σ ≤ 1)
    (x : Space3) :
    approxInitialTemp θ₀ σ x ∈ Set.Icc σ σ⁻¹ := by
  have hσ_inv : σ ≤ σ⁻¹ := (le_div_iff₀ hσ_pos).mpr (by nlinarith) |>.trans_eq (one_div σ)
  rw [approxInitialTemp_def, Set.mem_Icc]
  exact ⟨le_min (le_max_right _ _) hσ_inv, min_le_right _ _⟩

/-- Logarithmic truncation identity `log θ^σ(x) = min (max (log θ^0(x)) (log σ)) (-log σ)`
for `θ^0(x) > 0` and `0 < σ ≤ 1` (`L557`). -/
theorem log_approxInitialTemp_eq {θ₀ : Space3 → ℝ} {σ : ℝ} (hσ_pos : 0 < σ) (hσ_le : σ ≤ 1)
    {x : Space3} (hθ : 0 < θ₀ x) :
    Real.log (approxInitialTemp θ₀ σ x) =
      min (max (Real.log (θ₀ x)) (Real.log σ)) (-Real.log σ) := by
  have hσ_inv : σ ≤ σ⁻¹ := (le_div_iff₀ hσ_pos).mpr (by nlinarith) |>.trans_eq (one_div σ)
  have hlogσ_nonpos : Real.log σ ≤ 0 := Real.log_nonpos hσ_pos.le hσ_le
  rw [approxInitialTemp_def]
  by_cases h1 : θ₀ x ≤ σ
  · have hmax : max (θ₀ x) σ = σ := max_eq_right h1
    have hmin : min σ σ⁻¹ = σ := min_eq_left hσ_inv
    have hlog1 : Real.log (θ₀ x) ≤ Real.log σ := Real.log_le_log hθ h1
    have hlog2 : Real.log σ ≤ -Real.log σ := by linarith
    rw [hmax, hmin, max_eq_right hlog1, min_eq_left hlog2]
  · have h1' : σ < θ₀ x := lt_of_not_ge h1
    have hmax : max (θ₀ x) σ = θ₀ x := max_eq_left h1'.le
    have hlog1 : Real.log σ ≤ Real.log (θ₀ x) := Real.log_le_log hσ_pos h1'.le
    rw [hmax, max_eq_left hlog1]
    by_cases h2 : θ₀ x ≤ σ⁻¹
    · have hlog2 : Real.log (θ₀ x) ≤ -Real.log σ := by
        rw [← Real.log_inv]
        exact Real.log_le_log hθ h2
      rw [min_eq_left h2, min_eq_left hlog2]
    · have h2' : σ⁻¹ < θ₀ x := lt_of_not_ge h2
      have hlog2 : -Real.log σ ≤ Real.log (θ₀ x) := by
        rw [← Real.log_inv]
        exact Real.log_le_log (inv_pos.mpr hσ_pos) h2'.le
      rw [min_eq_right h2'.le, min_eq_right hlog2, Real.log_inv]

/-- Uniform domination bound `|log θ^σ(x)| ≤ |log θ^0(x)|` for `0 < σ ≤ 1` and `θ^0(x) > 0`
(`L320`). -/
theorem abs_log_approxInitialTemp_le {θ₀ : Space3 → ℝ} {σ : ℝ} (hσ_pos : 0 < σ) (hσ_le : σ ≤ 1)
    {x : Space3} (hθ : 0 < θ₀ x) :
    |Real.log (approxInitialTemp θ₀ σ x)| ≤ |Real.log (θ₀ x)| := by
  rw [log_approxInitialTemp_eq hσ_pos hσ_le hθ]
  have hlogσ_nonpos : Real.log σ ≤ 0 := Real.log_nonpos hσ_pos.le hσ_le
  set y := Real.log (θ₀ x)
  set l := Real.log σ
  by_cases hyl : y ≤ l
  · have hl_neg : l ≤ -l := by linarith
    rw [max_eq_right hyl, min_eq_left hl_neg, abs_of_nonpos hlogσ_nonpos,
      abs_of_nonpos (hyl.trans hlogσ_nonpos)]
    linarith
  · have hly : l ≤ y := le_of_not_ge hyl
    rw [max_eq_left hly]
    by_cases hyn : y ≤ -l
    · rw [min_eq_left hyn]
    · have hny : -l ≤ y := le_of_not_ge hyn
      rw [min_eq_right hny, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      exact hny

/-- Convergence in `L^1(Ω)` of the truncated initial-temperature logarithm:
`∫_Ω |log θ^σ - log θ^0| dx → 0` and `∫_Ω (-log θ^σ) dx → ∫_Ω (-log θ^0) dx` as `σ → 0^+`
(`L561, L565`). -/
theorem tendsto_log_approxInitialTemp (A : SystemAssumptions) :
    Tendsto (fun σ : ℝ ↦
        ∫ x in (A.Ω : Set Space3), |Real.log (approxInitialTemp A.θ₀ σ x) - Real.log (A.θ₀ x)|)
        (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun σ : ℝ ↦
        ∫ x in (A.Ω : Set Space3), -Real.log (approxInitialTemp A.θ₀ σ x))
        (𝓝[>] 0) (𝓝 (∫ x in (A.Ω : Set Space3), -Real.log (A.θ₀ x))) := by
  have hIoo : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT zero_lt_one
  have hmeas_σ : ∀ σ ∈ Set.Ioo (0 : ℝ) 1,
      AEStronglyMeasurable (fun x ↦ Real.log (approxInitialTemp A.θ₀ σ x)) (spaceMeasure A.Ω) := by
    intro σ hσ
    have hcont : Continuous (fun s : ℝ ↦ Real.log (min (max s σ) σ⁻¹)) := by
      refine Continuous.log ((continuous_id.max continuous_const).min continuous_const) fun s ↦ ?_
      have hσ_inv : σ ≤ σ⁻¹ := (le_div_iff₀ hσ.1).mpr (by nlinarith [hσ.1, hσ.2]) |>.trans_eq
        (one_div σ)
      exact (lt_min (lt_of_lt_of_le hσ.1 (le_max_right s σ)) (lt_of_lt_of_le hσ.1 hσ_inv)).ne'
    have heq : (fun x ↦ Real.log (approxInitialTemp A.θ₀ σ x)) =
        (fun s : ℝ ↦ Real.log (min (max s σ) σ⁻¹)) ∘ A.θ₀ := by
      funext x
      simp [approxInitialTemp_def]
    rw [heq]
    exact hcont.comp_aestronglyMeasurable A.hθ₀_memLp.aestronglyMeasurable
  have hlim_ae : ∀ᵐ x ∂spaceMeasure A.Ω,
      Tendsto (fun σ : ℝ ↦ Real.log (approxInitialTemp A.θ₀ σ x))
        (𝓝[>] 0) (𝓝 (Real.log (A.θ₀ x))) := by
    filter_upwards [A.hθ₀_pos] with x hx
    refine tendsto_const_nhds.congr' ?_
    have hm : 0 < min (A.θ₀ x) (A.θ₀ x)⁻¹ := lt_min hx (inv_pos.mpr hx)
    filter_upwards [Ioo_mem_nhdsGT hm] with σ hσ
    have hlo : σ ≤ A.θ₀ x := (hσ.2.trans_le (min_le_left _ _)).le
    have hlt_inv : σ < (A.θ₀ x)⁻¹ := hσ.2.trans_le (min_le_right _ _)
    have hhi : A.θ₀ x ≤ σ⁻¹ := (le_inv_comm₀ hσ.1 hx).mp hlt_inv.le
    rw [approxInitialTemp_def, max_eq_left hlo, min_eq_left hhi]
  have hint_abs : Integrable (fun x ↦ |Real.log (A.θ₀ x)|) (spaceMeasure A.Ω) := by
    simpa [Real.norm_eq_abs] using A.hθ₀_log.norm
  refine ⟨?_, ?_⟩
  · have hlim_zero :
        Tendsto (fun σ : ℝ ↦
            ∫ x, |Real.log (approxInitialTemp A.θ₀ σ x) - Real.log (A.θ₀ x)| ∂spaceMeasure A.Ω)
          (𝓝[>] 0) (𝓝 (∫ _x, (0 : ℝ) ∂spaceMeasure A.Ω)) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (fun x ↦ 2 * |Real.log (A.θ₀ x)|) ?_ ?_ (hint_abs.const_mul 2) ?_
      · filter_upwards [hIoo] with σ hσ
        exact continuous_abs.comp_aestronglyMeasurable
          ((hmeas_σ σ hσ).sub A.hθ₀_log.aestronglyMeasurable)
      · filter_upwards [hIoo] with σ hσ
        filter_upwards [A.hθ₀_pos] with x hx
        rw [Real.norm_eq_abs, abs_abs]
        calc
          |Real.log (approxInitialTemp A.θ₀ σ x) - Real.log (A.θ₀ x)|
            ≤ |Real.log (approxInitialTemp A.θ₀ σ x)| + |Real.log (A.θ₀ x)| := abs_sub _ _
          _ ≤ |Real.log (A.θ₀ x)| + |Real.log (A.θ₀ x)| :=
              add_le_add (abs_log_approxInitialTemp_le hσ.1 hσ.2.le hx) le_rfl
          _ = 2 * |Real.log (A.θ₀ x)| := by ring
      · filter_upwards [hlim_ae] with x hx
        simpa using (hx.sub (tendsto_const_nhds (x := Real.log (A.θ₀ x)))).abs
    simpa [spaceMeasure_def] using hlim_zero
  · simp_rw [← spaceMeasure_def]
    refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ |Real.log (A.θ₀ x)|) ?_ ?_
      hint_abs ?_
    · filter_upwards [hIoo] with σ hσ
      exact (hmeas_σ σ hσ).neg
    · filter_upwards [hIoo] with σ hσ
      filter_upwards [A.hθ₀_pos] with x hx
      rw [Real.norm_eq_abs, abs_neg]
      exact abs_log_approxInitialTemp_le hσ.1 hσ.2.le hx
    · filter_upwards [hlim_ae] with x hx
      exact hx.neg

/-- Quadratic growth bounds `ε (1 + θ^2) ≤ κ^ε(θ) ≤ (1 + ε) (1 + θ^2)` for `0 < α ≤ 2`
and `0 ≤ θ` (`L268, L277, L302`). -/
theorem approxConductivity_bounds {α θ : ℝ} (ε : ℝ) (hα_pos : 0 < α) (hα_le : α ≤ 2)
    (hθ : 0 ≤ θ) :
    ε * (1 + θ ^ 2) ≤ approxConductivity α ε θ ∧
      approxConductivity α ε θ ≤ (1 + ε) * (1 + θ ^ 2) := by
  rw [approxConductivity_of_nonneg α ε hθ]
  have hrpow_nonneg : 0 ≤ θ ^ α := Real.rpow_nonneg hθ α
  have hrpow_le : θ ^ α ≤ 1 + θ ^ 2 := by
    by_cases h1 : θ ≤ 1
    · exact (Real.rpow_le_one hθ h1 hα_pos.le).trans (le_add_of_nonneg_right (sq_nonneg θ))
    · have h1lt : 1 ≤ θ := (lt_of_not_ge h1).le
      have h2 : θ ^ α ≤ θ ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1lt hα_le
      rw [Real.rpow_two] at h2
      exact h2.trans (le_add_of_nonneg_left zero_le_one)
  refine ⟨le_add_of_nonneg_left hrpow_nonneg, ?_⟩
  linarith

/-- Pointwise ideal-gas density entropy bounds `-1 ≤ ρ (log ρ - 1) ≤ 0` for `0 ≤ ρ ≤ 1`,
yielding `-n |Ω| ≤ ∫_Ω ∑_i ρ_i (log ρ_i - 1) dx ≤ 0` (`L527`). -/
theorem density_entropy_term_bounds {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    -1 ≤ ρ * (Real.log ρ - 1) ∧ ρ * (Real.log ρ - 1) ≤ 0 := by
  rcases hρ0.eq_or_lt with rfl | hpos
  · norm_num
  · have hlog_nonpos : Real.log ρ ≤ 0 := Real.log_nonpos hpos.le hρ1
    have hlog_inv : Real.log ρ⁻¹ ≤ ρ⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
    rw [Real.log_inv] at hlog_inv
    have hmul : ρ * (-Real.log ρ) ≤ ρ * (ρ⁻¹ - 1) := mul_le_mul_of_nonneg_left hlog_inv hpos.le
    rw [mul_sub, mul_inv_cancel₀ hpos.ne', mul_one, mul_neg] at hmul
    refine ⟨by linarith, ?_⟩
    exact mul_nonpos_of_nonneg_of_nonpos hpos.le (by linarith)

/-- Integrated density-entropy bounds `-n |Ω| ≤ ∫_Ω ∑_i ρ_i (log ρ_i - 1) dx ≤ 0` (`L527`). -/
theorem density_entropy_integral_bounds {n : ℕ} (Ω : TopologicalSpace.Opens Space3)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set Space3))
    (ρ : Fin n → Space3 → ℝ)
    (hρ_meas : ∀ i, AEStronglyMeasurable (ρ i) (spaceMeasure Ω))
    (hρ_bounds : ∀ i, ∀ᵐ x ∂spaceMeasure Ω, 0 ≤ ρ i x ∧ ρ i x ≤ 1) :
    -(n : ℝ) * volume.real (Ω : Set Space3) ≤
        (∫ x in (Ω : Set Space3), ∑ i : Fin n, ρ i x * (Real.log (ρ i x) - 1)) ∧
      (∫ x in (Ω : Set Space3), ∑ i : Fin n, ρ i x * (Real.log (ρ i x) - 1)) ≤ 0 := by
  have _ : IsFiniteMeasure (volume.restrict (Ω : Set Space3)) := by
    exact isFiniteMeasure_restrict.mpr ((isBoundedLipschitzDomain_iff.mp hΩ).1.measure_lt_top.ne)
  have hint : Integrable (fun x ↦ ∑ i : Fin n, ρ i x * (Real.log (ρ i x) - 1))
      (volume.restrict (Ω : Set Space3)) := by
    refine integrable_finsetSum _ fun i _ ↦ ?_
    have hterm_meas : AEStronglyMeasurable (fun x ↦ ρ i x * (Real.log (ρ i x) - 1))
        (volume.restrict (Ω : Set Space3)) := by
      rw [← spaceMeasure_def]
      exact (hρ_meas i).mul
        (((Real.measurable_log.comp_aemeasurable (hρ_meas i).aemeasurable).aestronglyMeasurable).sub
          aestronglyMeasurable_const)
    refine Integrable.of_bound hterm_meas 1 ?_
    rw [← spaceMeasure_def]
    filter_upwards [hρ_bounds i] with x hx
    have hb := density_entropy_term_bounds hx.1 hx.2
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨hb.1, hb.2.trans zero_le_one⟩
  have hall : ∀ᵐ x ∂volume.restrict (Ω : Set Space3), ∀ i : Fin n, 0 ≤ ρ i x ∧ ρ i x ≤ 1 := by
    rw [← spaceMeasure_def]
    exact ae_all_iff.mpr hρ_bounds
  have hlo : ∀ᵐ x ∂volume.restrict (Ω : Set Space3),
      -(n : ℝ) ≤ ∑ i : Fin n, ρ i x * (Real.log (ρ i x) - 1) := by
    filter_upwards [hall] with x hx
    have hsum : ∑ _i : Fin n, (-1 : ℝ) ≤ ∑ i : Fin n, ρ i x * (Real.log (ρ i x) - 1) :=
      Finset.sum_le_sum fun i _ ↦ (density_entropy_term_bounds (hx i).1 (hx i).2).1
    simpa using hsum
  have hhi : ∀ᵐ x ∂volume.restrict (Ω : Set Space3),
      ∑ i : Fin n, ρ i x * (Real.log (ρ i x) - 1) ≤ (0 : ℝ) := by
    filter_upwards [hall] with x hx
    exact Finset.sum_nonpos fun i _ ↦ (density_entropy_term_bounds (hx i).1 (hx i).2).2
  refine ⟨?_, ?_⟩
  · have hleft : ∫ _x in (Ω : Set Space3), -(n : ℝ) = -(n : ℝ) * volume.real (Ω : Set Space3) := by
      rw [setIntegral_const, smul_eq_mul, mul_comm]
    rw [← hleft]
    exact integral_mono_ae (integrable_const (-(n : ℝ))) hint hlo
  · have hright : (∫ _x in (Ω : Set Space3), (0 : ℝ)) = 0 := by simp
    rw [← hright]
    exact integral_mono_ae hint (integrable_const (0 : ℝ)) hhi

/-- Logarithmic growth control `log s ≤ (α + 2)⁻¹ * (1 + s^{α + 2})` for `s ≥ 0` and `α > 0`
(`L531`). -/
theorem log_le_one_add_rpow {α s : ℝ} (hα : 0 < α) (hs : 0 ≤ s) :
    Real.log s ≤ (α + 2)⁻¹ * (1 + s ^ (α + 2)) := by
  have hα2 : 0 < α + 2 := by linarith
  rcases hs.eq_or_lt with rfl | hpos
  · rw [Real.log_zero, Real.zero_rpow hα2.ne', add_zero, mul_one]
    positivity
  · have hpow_pos : 0 < s ^ (α + 2) := Real.rpow_pos_of_pos hpos _
    have hlog := Real.log_le_sub_one_of_pos hpow_pos
    rw [Real.log_rpow hpos] at hlog
    have hmul : (α + 2) * Real.log s ≤ 1 + s ^ (α + 2) := by linarith
    exact (le_inv_mul_iff₀ hα2).mpr hmul

/-- Space-time integrability exponent identity `1 / 2 + (1 - α / 2) / (α + 2) = (α / 2 + 1)⁻¹`
and `1 < α / 2 + 1 ≤ 2` for `0 < α ≤ 2` (`L472--476`). -/
theorem compactness_exponent_identity {α : ℝ} (hα_pos : 0 < α) (hα_le : α ≤ 2) :
    (2 : ℝ)⁻¹ + (1 - α / 2) / (α + 2) = (α / 2 + 1)⁻¹ ∧
      1 < α / 2 + 1 ∧ α / 2 + 1 ≤ 2 := by
  have hα2 : α + 2 ≠ 0 := by linarith
  have hr : α / 2 + 1 ≠ 0 := by linarith
  refine ⟨?_, by linarith, by linarith⟩
  field_simp [hα2, hr]
  ring

end Papers.arxiv_2606_13235
