module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Vajahat Karim Khan, Vijendra Kumar Varshney, and Md. Kalimuddin
Ahmad, "Fixed-Time Convergence of Time-Varying Neurodynamic Systems for Mixed
Variational Inequalities", arXiv:2605.00002 (v1),
https://arxiv.org/abs/2605.00002. Original paper copyright (c) 2026 Vajahat Karim
Khan, Vijendra Kumar Varshney, and Md. Kalimuddin Ahmad, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Analysis.ODE.FixedTimeLyapunov
public import Papers.arxiv_2605_00002.Prelims

import Mathlib.Analysis.MeanInequalities

/-!
# Time-Varying Proximal Neurodynamic Models and Fixed-Time Convergence

Main convergence and robustness theory for the Time-Varying Proximal Neurodynamic Model (TVPNM),
its specialized projection dynamical system (`FXT-PDM`), and its disturbed variant (`PNM-D`) on a
real Hilbert space `H` (`arXiv:2605.00002v1`, Section 3):

1. **Fixed-point and equilibrium characterizations**: equivalence between MVI solutions,
   fixed points of `Papers.arxiv_2605_00002.mviOperator`
   (`isMixedVariationalInequalitySol_iff_eq_mviOperator`,
   `isMixedVariationalInequalitySol_iff_mviResidual_eq_zero`), equilibria of
   `Papers.arxiv_2605_00002.tvpnmField`
   (`isMixedVariationalInequalitySol_iff_tvpnmField_eq_zero`),
   equilibria of `Papers.arxiv_2605_00002.fxtPdmField`
   (`Papers.arxiv_2605_00002.isVariationalInequalitySol_iff_fxtPdmField_eq_zero`), and equilibria
   of the
   disturbed system `Papers.arxiv_2605_00002.tvpnmDisturbedField`
   (`Papers.arxiv_2605_00002.tvpnmDisturbedField_sol_eq_zero`).
2. **Exact Lyapunov inequality and fixed-time convergence of TVPNM**:
`Papers.arxiv_2605_00002.tvpnm_inner_le`
   and `Papers.arxiv_2605_00002.tvpnm_fixedTime_convergence` (together with the existential
   settling-time
   form `Papers.arxiv_2605_00002.exists_settlingTime_of_tvpnm`), establishing fixed-time
   convergence with exact
   gains `Θ₁ = 2 ^ p₁ * (1 - Ξ)` and `Θ₂ = 2 ^ p₂ * (1 - Ξ) ^ ρ₂` (`pᵢ = (1 + ρᵢ) / 2`) via an
   exact quadratic/Young polarization estimate that avoids the invalid third-term inequality in the
   source proof.
3. **Constant-gain projection specialization (`FXT-PDM`)**:
   `Papers.arxiv_2605_00002.fxtPdm_fixedTime_convergence`, proving fixed-time convergence of
   `FXT-PDM` with the
   explicit settling-time bound `t₀ + 1 / (N₁ * (1 - p₁)) + 1 / (N₂ * (p₂ - 1))` at
   `N₁ = 2 ^ p₁ * β₁ * (1 - Ξ) * ((4ζ - μL²) / (4ζ)) ^ (1 - ρ₁)` and the sound lower endpoint
   `N₂ = 2 ^ p₂ * (1 - Ξ) ^ ρ₂ * β₂` (as well as the tighter bound using `2 ^ p₁ * (1 - Ξ) * β₁`).
4. **Disturbance robustness (`PNM-D`)**:
`Papers.arxiv_2605_00002.tvpnmDisturbed_fixedTime_convergence`,
   establishing fixed-time convergence under `‖D w‖ ≤ q * ‖w - wStar‖` and the repaired gain
   dominance conditions `(1 - Ξ) * u₁(t) / Λ ^ (1 - ρ₁) > q` and `(1 - Ξ) ^ ρ₂ * u₂(t) > q` with
   divergent net-gain weights.

## Main declarations

* `Papers.arxiv_2605_00002.isMixedVariationalInequalitySol_iff_eq_mviOperator`,
  `Papers.arxiv_2605_00002.isMixedVariationalInequalitySol_iff_mviResidual_eq_zero`,
  `Papers.arxiv_2605_00002.isMixedVariationalInequalitySol_iff_mem_fix_mviOperator`.
* `Papers.arxiv_2605_00002.tvpnmGain`, `Papers.arxiv_2605_00002.tvpnmField`,
  `Papers.arxiv_2605_00002.tvpnmDisturbedField`,
  `Papers.arxiv_2605_00002.fxtPdmResidual`, `Papers.arxiv_2605_00002.fxtPdmField`,
  `Papers.arxiv_2605_00002.fxtPdmField_eq_tvpnmField_zero`,
  `Papers.arxiv_2605_00002.fxtPdmField_eq_tvpnmField_charIndicator`.
* `Papers.arxiv_2605_00002.isMixedVariationalInequalitySol_iff_tvpnmField_eq_zero`,
  `Papers.arxiv_2605_00002.isVariationalInequalitySol_iff_fxtPdmField_eq_zero`,
  `Papers.arxiv_2605_00002.tvpnmDisturbedField_sol_eq_zero`.
* `Papers.arxiv_2605_00002.tvpnm_inner_le`,
  `Papers.arxiv_2605_00002.tvpnm_fixedTime_convergence`,
  `Papers.arxiv_2605_00002.exists_settlingTime_of_tvpnm`.
* `Papers.arxiv_2605_00002.fxtPdm_fixedTime_convergence`,
  `Papers.arxiv_2605_00002.fxtPdm_fixedTime_convergence_sharp`.
* `Papers.arxiv_2605_00002.tvpnmDisturbed_fixedTime_convergence`.

## Source correspondence

* `main.tex` (`arXiv:2605.00002v1`, Section 3):
  - Theorem `\ref{ThE1}`:
    `Papers.arxiv_2605_00002.isMixedVariationalInequalitySol_iff_eq_mviOperator`,
    `Papers.arxiv_2605_00002.isMixedVariationalInequalitySol_iff_mviResidual_eq_zero`.
  - System `\eqref{OD3}`, `\eqref{seqODE2}`, and `\eqref{OD3-D}`:
    `Papers.arxiv_2605_00002.tvpnmGain`,
    `Papers.arxiv_2605_00002.tvpnmField`, `Papers.arxiv_2605_00002.fxtPdmField`,
    `Papers.arxiv_2605_00002.tvpnmDisturbedField`.
  - Lemma `\ref{Cor5.1}`:
    `Papers.arxiv_2605_00002.isMixedVariationalInequalitySol_iff_tvpnmField_eq_zero`.
  - Theorem `\ref{thmFT}`: `Papers.arxiv_2605_00002.tvpnm_fixedTime_convergence`,
    `Papers.arxiv_2605_00002.exists_settlingTime_of_tvpnm`.
  - Corollary `\ref{croFT}`: `Papers.arxiv_2605_00002.fxtPdm_fixedTime_convergence` (repaired at
    the lower
    endpoint `N₂ = 2 ^ p₂ * (1 - Ξ) ^ ρ₂ * β₂`).
  - Theorem `\ref{thmFT-robust}`: `Papers.arxiv_2605_00002.tvpnmDisturbed_fixedTime_convergence`
    (repaired
    with explicit `(1 - Ξ)` / `(1 - Ξ) ^ ρ₂` gain dominance factors).

## Formalization Notes

* In `arXiv:2605.00002v1`, the proof of Theorem `\ref{thmFT}` replaces the nonpositive third term
  `-(1 - Ξ) * Υ₃(t) * ‖w - w*‖^2 / ‖φ(w)‖ ≤ 0` with the invalid bound
  `-(1 - Ξ)^ρ₂ * Υ₃(t) * ‖φ(w)‖^ρ₂ * ‖w - w*‖^(1 + ρ₂)`, which induces the overstated upper
  `N₂`-interval in Corollary `\ref{croFT}` and the unguarded `u₃(t) * ‖φ(w)‖^ρ₂` / omitted
  `(1 - Ξ)^ρ₂` gain in Theorem `\ref{thmFT-robust}`. Theorem `\ref{thmFT}` itself holds as stated;
  Corollary `\ref{croFT}` and Theorem `\ref{thmFT-robust}` are formalized in repaired form above,
  with counterexamples to the un-repaired versions in `ErrataCounterexamples.lean`.
-/

@[expose] public section

open Filter MeasureTheory PaperLib Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2605_00002

/-! ### 1. Fixed-Point Characterization (`ThE1`) and Dynamical Fields -/

section VectorFieldDefs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Time-varying gain `e(w, t)` of the proximal neurodynamic model `\eqref{OD3}`, vanishing
when `mviResidual Ω Ψ Υ μ w = 0`. -/
noncomputable def tvpnmGain (Ω : Set H) (Ψ : H → EReal) (Υ : H → H) (μ ρ₁ ρ₂ : ℝ)
    (u₁ u₂ u₃ : ℝ → ℝ) (t : ℝ) (w : H) : ℝ := by
  classical
  exact
    let φ := mviResidual Ω Ψ Υ μ w
    if φ = 0 then 0
    else u₁ t / ‖φ‖ ^ (1 - ρ₁) + u₂ t / ‖φ‖ ^ (1 - ρ₂) + u₃ t / ‖φ‖

/-- Definitional unfolding of `Papers.arxiv_2605_00002.tvpnmGain`. -/
lemma tvpnmGain_def (Ω : Set H) (Ψ : H → EReal) (Υ : H → H) (μ ρ₁ ρ₂ : ℝ)
    (u₁ u₂ u₃ : ℝ → ℝ) (t : ℝ) (w : H) :
    tvpnmGain Ω Ψ Υ μ ρ₁ ρ₂ u₁ u₂ u₃ t w = by
      classical
      exact
        let φ := mviResidual Ω Ψ Υ μ w
        if φ = 0 then 0
        else u₁ t / ‖φ‖ ^ (1 - ρ₁) + u₂ t / ‖φ‖ ^ (1 - ρ₂) + u₃ t / ‖φ‖ :=
  rfl

/-- At a zero of `Papers.arxiv_2605_00002.mviResidual`, `Papers.arxiv_2605_00002.tvpnmGain`
vanishes. -/
@[simp, grind =]
theorem tvpnmGain_of_mviResidual_eq_zero {Ω : Set H} {Ψ : H → EReal} {Υ : H → H}
    {μ ρ₁ ρ₂ : ℝ} {u₁ u₂ u₃ : ℝ → ℝ} {t : ℝ} {w : H} (hφ : mviResidual Ω Ψ Υ μ w = 0) :
    tvpnmGain Ω Ψ Υ μ ρ₁ ρ₂ u₁ u₂ u₃ t w = 0 := by
  classical
  rw [tvpnmGain_def]
  simp [hφ]

/-- Off the zero locus of `Papers.arxiv_2605_00002.mviResidual`,
`Papers.arxiv_2605_00002.tvpnmGain` evaluates to the
three-term power gain sum. -/
theorem tvpnmGain_of_mviResidual_ne_zero {Ω : Set H} {Ψ : H → EReal} {Υ : H → H}
    {μ ρ₁ ρ₂ : ℝ} {u₁ u₂ u₃ : ℝ → ℝ} {t : ℝ} {w : H} (hφ : mviResidual Ω Ψ Υ μ w ≠ 0) :
    tvpnmGain Ω Ψ Υ μ ρ₁ ρ₂ u₁ u₂ u₃ t w =
      u₁ t / ‖mviResidual Ω Ψ Υ μ w‖ ^ (1 - ρ₁) +
        u₂ t / ‖mviResidual Ω Ψ Υ μ w‖ ^ (1 - ρ₂) + u₃ t / ‖mviResidual Ω Ψ Υ μ w‖ := by
  classical
  rw [tvpnmGain_def]
  simp [hφ]

/-- Right-hand side vector field `-e(w, t) • φ(w)` of TVPNM `\eqref{OD3}`. -/
noncomputable def tvpnmField (Ω : Set H) (Ψ : H → EReal) (Υ : H → H) (μ ρ₁ ρ₂ : ℝ)
    (u₁ u₂ u₃ : ℝ → ℝ) (t : ℝ) (w : H) : H :=
  -(tvpnmGain Ω Ψ Υ μ ρ₁ ρ₂ u₁ u₂ u₃ t w) • mviResidual Ω Ψ Υ μ w

/-- Definitional unfolding of `Papers.arxiv_2605_00002.tvpnmField`. -/
lemma tvpnmField_def (Ω : Set H) (Ψ : H → EReal) (Υ : H → H) (μ ρ₁ ρ₂ : ℝ)
    (u₁ u₂ u₃ : ℝ → ℝ) (t : ℝ) (w : H) :
    tvpnmField Ω Ψ Υ μ ρ₁ ρ₂ u₁ u₂ u₃ t w =
      -(tvpnmGain Ω Ψ Υ μ ρ₁ ρ₂ u₁ u₂ u₃ t w) • mviResidual Ω Ψ Υ μ w :=
  rfl

/-- At a zero of `Papers.arxiv_2605_00002.mviResidual`, `Papers.arxiv_2605_00002.tvpnmField`
vanishes. -/
@[simp, grind =]
theorem tvpnmField_of_mviResidual_eq_zero {Ω : Set H} {Ψ : H → EReal} {Υ : H → H}
    {μ ρ₁ ρ₂ : ℝ} {u₁ u₂ u₃ : ℝ → ℝ} {t : ℝ} {w : H} (hφ : mviResidual Ω Ψ Υ μ w = 0) :
    tvpnmField Ω Ψ Υ μ ρ₁ ρ₂ u₁ u₂ u₃ t w = 0 := by
  simp [tvpnmField_def, hφ]

/-- Expanded component formula for `Papers.arxiv_2605_00002.tvpnmField` when `mviResidual ≠ 0`. -/
theorem tvpnmField_of_mviResidual_ne_zero {Ω : Set H} {Ψ : H → EReal} {Υ : H → H}
    {μ ρ₁ ρ₂ : ℝ} {u₁ u₂ u₃ : ℝ → ℝ} {t : ℝ} {w : H} (hφ : mviResidual Ω Ψ Υ μ w ≠ 0) :
    let φ := mviResidual Ω Ψ Υ μ w
    tvpnmField Ω Ψ Υ μ ρ₁ ρ₂ u₁ u₂ u₃ t w =
      -(u₁ t / ‖φ‖ ^ (1 - ρ₁)) • φ - (u₂ t / ‖φ‖ ^ (1 - ρ₂)) • φ - (u₃ t / ‖φ‖) • φ := by
  rw [tvpnmField_def, tvpnmGain_of_mviResidual_ne_zero hφ]
  simp only [neg_add, add_smul, neg_smul, sub_eq_add_neg]

/-- Disturbed TVPNM vector field `-e(w, t) • φ(w) + D(w)` of `(PNM-D)` `\eqref{OD3-D}`. -/
noncomputable def tvpnmDisturbedField (Ω : Set H) (Ψ : H → EReal) (Υ : H → H) (μ ρ₁ ρ₂ : ℝ)
    (u₁ u₂ u₃ : ℝ → ℝ) (D : H → H) (t : ℝ) (w : H) : H :=
  tvpnmField Ω Ψ Υ μ ρ₁ ρ₂ u₁ u₂ u₃ t w + D w

/-- Definitional unfolding of `Papers.arxiv_2605_00002.tvpnmDisturbedField`. -/
lemma tvpnmDisturbedField_def (Ω : Set H) (Ψ : H → EReal) (Υ : H → H) (μ ρ₁ ρ₂ : ℝ)
    (u₁ u₂ u₃ : ℝ → ℝ) (D : H → H) (t : ℝ) (w : H) :
    tvpnmDisturbedField Ω Ψ Υ μ ρ₁ ρ₂ u₁ u₂ u₃ D t w =
      tvpnmField Ω Ψ Υ μ ρ₁ ρ₂ u₁ u₂ u₃ t w + D w :=
  rfl

/-- Zero-disturbance specialization of `Papers.arxiv_2605_00002.tvpnmDisturbedField`. -/
@[simp]
theorem tvpnmDisturbedField_zero (Ω : Set H) (Ψ : H → EReal) (Υ : H → H) (μ ρ₁ ρ₂ : ℝ)
    (u₁ u₂ u₃ : ℝ → ℝ) (t : ℝ) (w : H) :
    tvpnmDisturbedField Ω Ψ Υ μ ρ₁ ρ₂ u₁ u₂ u₃ 0 t w =
      tvpnmField Ω Ψ Υ μ ρ₁ ρ₂ u₁ u₂ u₃ t w := by
  simp [tvpnmDisturbedField_def]

/-- Projected-gradient residual `φ(w) = w - P_Ω(w - μ • Υ w)` for variational inequalities
(`Ψ = 0` or `charIndicator Ω`). -/
noncomputable def fxtPdmResidual (Ω : Set H) (hne : Ω.Nonempty) (hcomp : IsComplete Ω)
    (hconv : Convex ℝ Ω) (Υ : H → H) (μ : ℝ) (w : H) : H :=
  w - GameTheory.hilbertProjection Ω hne hcomp hconv (w - μ • Υ w)

/-- Definitional unfolding of `Papers.arxiv_2605_00002.fxtPdmResidual`. -/
lemma fxtPdmResidual_def (Ω : Set H) (hne : Ω.Nonempty) (hcomp : IsComplete Ω)
    (hconv : Convex ℝ Ω) (Υ : H → H) (μ : ℝ) (w : H) :
    fxtPdmResidual Ω hne hcomp hconv Υ μ w =
      w - GameTheory.hilbertProjection Ω hne hcomp hconv (w - μ • Υ w) :=
  rfl

/-- Right-hand side vector field of the constant-gain Fixed-Time Projection Dynamical Model
(`FXT-PDM`, `\eqref{seqODE2}`). -/
noncomputable def fxtPdmField (Ω : Set H) (hne : Ω.Nonempty) (hcomp : IsComplete Ω)
    (hconv : Convex ℝ Ω) (Υ : H → H) (μ ρ₁ ρ₂ β₁ β₂ β₃ : ℝ) (w : H) : H := by
  classical
  exact
    let φ := fxtPdmResidual Ω hne hcomp hconv Υ μ w
    if φ = 0 then 0
    else -(β₁ / ‖φ‖ ^ (1 - ρ₁)) • φ - (β₂ / ‖φ‖ ^ (1 - ρ₂)) • φ - (β₃ / ‖φ‖) • φ

/-- Definitional unfolding of `Papers.arxiv_2605_00002.fxtPdmField`. -/
lemma fxtPdmField_def (Ω : Set H) (hne : Ω.Nonempty) (hcomp : IsComplete Ω)
    (hconv : Convex ℝ Ω) (Υ : H → H) (μ ρ₁ ρ₂ β₁ β₂ β₃ : ℝ) (w : H) :
    fxtPdmField Ω hne hcomp hconv Υ μ ρ₁ ρ₂ β₁ β₂ β₃ w = by
      classical
      exact
        let φ := fxtPdmResidual Ω hne hcomp hconv Υ μ w
        if φ = 0 then 0
        else -(β₁ / ‖φ‖ ^ (1 - ρ₁)) • φ - (β₂ / ‖φ‖ ^ (1 - ρ₂)) • φ - (β₃ / ‖φ‖) • φ :=
  rfl

end VectorFieldDefs

section FixedPointAndEquilibria

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Theorem (`\ref{ThE1}`): for any `μ > 0`, `w` solves `MVIP(Υ, Ω, Ψ)` iff
`w = Papers.arxiv_2605_00002.mviOperator Ω Ψ Υ μ w`. -/
theorem isMixedVariationalInequalitySol_iff_eq_mviOperator
    {Ω : Set H} {Υ : H → H} {Ψ : H → EReal} {μ : ℝ}
    (hΩ_cl : IsClosed Ω) (hΩ_conv : Convex ℝ Ω) (hΨ_bot : ∀ x, Ψ x ≠ ⊥)
    (hdom : ∃ x₀ ∈ Ω, Ψ x₀ ≠ ⊤) (hΨ_conv : Convex ℝ {p : H × ℝ | Ψ p.1 ≤ (p.2 : EReal)})
    (hΨ_lsc : LowerSemicontinuous Ψ) (hμ : 0 < μ) {w : H} :
    IsMixedVariationalInequalitySol Ω Υ Ψ w ↔ w = mviOperator Ω Ψ Υ μ w := by
  rw [mviOperator_def, eq_mviProx_iff hΩ_cl hΩ_conv hΨ_bot hdom hΨ_conv hΨ_lsc hμ,
    isMixedVariationalInequalitySol_iff]
  have hinner : ∀ y : H, μ⁻¹ * ⟪w - (w - μ • Υ w), y - w⟫ = ⟪Υ w, y - w⟫ := fun y ↦ by
    rw [sub_sub_cancel, real_inner_smul_left, ← mul_assoc, inv_mul_cancel₀ hμ.ne', one_mul]
  constructor
  · rintro ⟨hw, _, htop, hle⟩
    refine ⟨hw, htop, fun y hy ↦ ?_⟩
    rw [hinner y]
    exact hle y hy
  · rintro ⟨hw, htop, hle⟩
    refine ⟨hw, hΨ_bot w, htop, fun y hy ↦ ?_⟩
    have hwy := hle y hy
    rwa [hinner y] at hwy

/-- Equivalent residual-zero formulation of Theorem `\ref{ThE1}`:
`IsMixedVariationalInequalitySol Ω Υ Ψ w ↔ Papers.arxiv_2605_00002.mviResidual Ω Ψ Υ μ w = 0`. -/
theorem isMixedVariationalInequalitySol_iff_mviResidual_eq_zero
    {Ω : Set H} {Υ : H → H} {Ψ : H → EReal} {μ : ℝ}
    (hΩ_cl : IsClosed Ω) (hΩ_conv : Convex ℝ Ω) (hΨ_bot : ∀ x, Ψ x ≠ ⊥)
    (hdom : ∃ x₀ ∈ Ω, Ψ x₀ ≠ ⊤) (hΨ_conv : Convex ℝ {p : H × ℝ | Ψ p.1 ≤ (p.2 : EReal)})
    (hΨ_lsc : LowerSemicontinuous Ψ) (hμ : 0 < μ) {w : H} :
    IsMixedVariationalInequalitySol Ω Υ Ψ w ↔ mviResidual Ω Ψ Υ μ w = 0 := by
  rw [mviResidual_eq_zero_iff]
  exact isMixedVariationalInequalitySol_iff_eq_mviOperator
    hΩ_cl hΩ_conv hΨ_bot hdom hΨ_conv hΨ_lsc hμ

/-- Fixed-point set formulation of Theorem `\ref{ThE1}`:
`IsMixedVariationalInequalitySol Ω Υ Ψ w ↔ w ∈ Function.fixedPoints (mviOperator Ω Ψ Υ μ)`. -/
theorem isMixedVariationalInequalitySol_iff_mem_fix_mviOperator
    {Ω : Set H} {Υ : H → H} {Ψ : H → EReal} {μ : ℝ}
    (hΩ_cl : IsClosed Ω) (hΩ_conv : Convex ℝ Ω) (hΨ_bot : ∀ x, Ψ x ≠ ⊥)
    (hdom : ∃ x₀ ∈ Ω, Ψ x₀ ≠ ⊤) (hΨ_conv : Convex ℝ {p : H × ℝ | Ψ p.1 ≤ (p.2 : EReal)})
    (hΨ_lsc : LowerSemicontinuous Ψ) (hμ : 0 < μ) {w : H} :
    IsMixedVariationalInequalitySol Ω Υ Ψ w ↔
      w ∈ Function.fixedPoints (mviOperator Ω Ψ Υ μ) := by
  rw [Function.mem_fixedPoints_iff, eq_comm]
  exact isMixedVariationalInequalitySol_iff_eq_mviOperator
    hΩ_cl hΩ_conv hΨ_bot hdom hΨ_conv hΨ_lsc hμ

/-- Identification of `Papers.arxiv_2605_00002.fxtPdmResidual` with
`Papers.arxiv_2605_00002.mviResidual` for `Ψ = 0`. -/
theorem fxtPdmResidual_eq_mviResidual_zero {Ω : Set H} (hne : Ω.Nonempty) (hΩ_cl : IsClosed Ω)
    (hΩ_conv : Convex ℝ Ω) {μ : ℝ} (hμ : 0 < μ) (Υ : H → H) (w : H) :
    fxtPdmResidual Ω hne hΩ_cl.isComplete hΩ_conv Υ μ w =
      mviResidual Ω (0 : H → EReal) Υ μ w := by
  rw [fxtPdmResidual_def, mviResidual_def, mviOperator_def,
    mviProx_zero_eq_hilbertProjection hne hΩ_cl hΩ_conv hμ]

/-- Identification of `Papers.arxiv_2605_00002.fxtPdmResidual` with
`Papers.arxiv_2605_00002.mviResidual` for
`Ψ = charIndicator Ω`. -/
theorem fxtPdmResidual_eq_mviResidual_charIndicator {Ω : Set H} (hne : Ω.Nonempty)
    (hΩ_cl : IsClosed Ω) (hΩ_conv : Convex ℝ Ω) {μ : ℝ} (hμ : 0 < μ) (Υ : H → H) (w : H) :
    fxtPdmResidual Ω hne hΩ_cl.isComplete hΩ_conv Υ μ w =
      mviResidual Ω (VariationalAnalysis.charIndicator Ω) Υ μ w := by
  rw [fxtPdmResidual_def, mviResidual_def, mviOperator_def,
    mviProx_charIndicator_eq_hilbertProjection hne hΩ_cl hΩ_conv hμ]

/-- Exact equality `Papers.arxiv_2605_00002.fxtPdmField = Papers.arxiv_2605_00002.tvpnmField`
with `Ψ = 0` and
constant gains `β₁, β₂, β₃`. -/
theorem fxtPdmField_eq_tvpnmField_zero {Ω : Set H} (hne : Ω.Nonempty) (hΩ_cl : IsClosed Ω)
    (hΩ_conv : Convex ℝ Ω) {μ : ℝ} (hμ : 0 < μ) (Υ : H → H)
    (ρ₁ ρ₂ β₁ β₂ β₃ t : ℝ) (w : H) :
    fxtPdmField Ω hne hΩ_cl.isComplete hΩ_conv Υ μ ρ₁ ρ₂ β₁ β₂ β₃ w =
      tvpnmField Ω (0 : H → EReal) Υ μ ρ₁ ρ₂ (fun _ ↦ β₁) (fun _ ↦ β₂) (fun _ ↦ β₃) t w := by
  classical
  rw [fxtPdmField_def, fxtPdmResidual_eq_mviResidual_zero hne hΩ_cl hΩ_conv hμ]
  dsimp only
  by_cases hφ : mviResidual Ω (0 : H → EReal) Υ μ w = 0
  · simp [hφ]
  · rw [ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hφ), tvpnmField_of_mviResidual_ne_zero hφ]

/-- Exact equality `Papers.arxiv_2605_00002.fxtPdmField = Papers.arxiv_2605_00002.tvpnmField`
with
`Ψ = charIndicator Ω` and constant gains `β₁, β₂, β₃`. -/
theorem fxtPdmField_eq_tvpnmField_charIndicator {Ω : Set H} (hne : Ω.Nonempty)
    (hΩ_cl : IsClosed Ω) (hΩ_conv : Convex ℝ Ω) {μ : ℝ} (hμ : 0 < μ) (Υ : H → H)
    (ρ₁ ρ₂ β₁ β₂ β₃ t : ℝ) (w : H) :
    fxtPdmField Ω hne hΩ_cl.isComplete hΩ_conv Υ μ ρ₁ ρ₂ β₁ β₂ β₃ w =
      tvpnmField Ω (VariationalAnalysis.charIndicator Ω) Υ μ ρ₁ ρ₂
        (fun _ ↦ β₁) (fun _ ↦ β₂) (fun _ ↦ β₃) t w := by
  classical
  rw [fxtPdmField_def, fxtPdmResidual_eq_mviResidual_charIndicator hne hΩ_cl hΩ_conv hμ]
  dsimp only
  by_cases hφ : mviResidual Ω (VariationalAnalysis.charIndicator Ω) Υ μ w = 0
  · simp [hφ]
  · rw [ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hφ), tvpnmField_of_mviResidual_ne_zero hφ]

/-- Lemma (`\ref{Cor5.1}`): for `0 ≤ u₁ t`, `0 ≤ u₂ t`, `0 ≤ u₃ t` with
`0 < u₁ t + u₂ t + u₃ t`, `w` solves `MVIP(Υ, Ω, Ψ)` iff `w` is an equilibrium point of
TVPNM `\eqref{OD3}` at time `t`. -/
theorem isMixedVariationalInequalitySol_iff_tvpnmField_eq_zero
    {Ω : Set H} {Υ : H → H} {Ψ : H → EReal} {μ ρ₁ ρ₂ : ℝ} {u₁ u₂ u₃ : ℝ → ℝ} {t : ℝ}
    (hΩ_cl : IsClosed Ω) (hΩ_conv : Convex ℝ Ω) (hΨ_bot : ∀ x, Ψ x ≠ ⊥)
    (hdom : ∃ x₀ ∈ Ω, Ψ x₀ ≠ ⊤) (hΨ_conv : Convex ℝ {p : H × ℝ | Ψ p.1 ≤ (p.2 : EReal)})
    (hΨ_lsc : LowerSemicontinuous Ψ) (hμ : 0 < μ)
    (hu₁ : 0 ≤ u₁ t) (hu₂ : 0 ≤ u₂ t) (hu₃ : 0 ≤ u₃ t)
    (hsum : 0 < u₁ t + u₂ t + u₃ t) {w : H} :
    IsMixedVariationalInequalitySol Ω Υ Ψ w ↔
      tvpnmField Ω Ψ Υ μ ρ₁ ρ₂ u₁ u₂ u₃ t w = 0 := by
  rw [isMixedVariationalInequalitySol_iff_mviResidual_eq_zero
    hΩ_cl hΩ_conv hΨ_bot hdom hΨ_conv hΨ_lsc hμ]
  constructor
  · intro hφ
    exact tvpnmField_of_mviResidual_eq_zero hφ
  · intro heq
    by_contra hφ
    have hnorm : 0 < ‖mviResidual Ω Ψ Υ μ w‖ := norm_pos_iff.mpr hφ
    have hp1 : 0 < ‖mviResidual Ω Ψ Υ μ w‖ ^ (1 - ρ₁) := Real.rpow_pos_of_pos hnorm _
    have hp2 : 0 < ‖mviResidual Ω Ψ Υ μ w‖ ^ (1 - ρ₂) := Real.rpow_pos_of_pos hnorm _
    have hgain : 0 < tvpnmGain Ω Ψ Υ μ ρ₁ ρ₂ u₁ u₂ u₃ t w := by
      rw [tvpnmGain_of_mviResidual_ne_zero hφ]
      rcases lt_or_eq_of_le hu₁ with h1 | h1
      · have : 0 < u₁ t / ‖mviResidual Ω Ψ Υ μ w‖ ^ (1 - ρ₁) := div_pos h1 hp1
        have : 0 ≤ u₂ t / ‖mviResidual Ω Ψ Υ μ w‖ ^ (1 - ρ₂) := div_nonneg hu₂ hp2.le
        have : 0 ≤ u₃ t / ‖mviResidual Ω Ψ Υ μ w‖ := div_nonneg hu₃ hnorm.le
        linarith
      · rcases lt_or_eq_of_le hu₂ with h2 | h2
        · have : 0 ≤ u₁ t / ‖mviResidual Ω Ψ Υ μ w‖ ^ (1 - ρ₁) := div_nonneg hu₁ hp1.le
          have : 0 < u₂ t / ‖mviResidual Ω Ψ Υ μ w‖ ^ (1 - ρ₂) := div_pos h2 hp2
          have : 0 ≤ u₃ t / ‖mviResidual Ω Ψ Υ μ w‖ := div_nonneg hu₃ hnorm.le
          linarith
        · have h3 : 0 < u₃ t := by linarith
          have : 0 ≤ u₁ t / ‖mviResidual Ω Ψ Υ μ w‖ ^ (1 - ρ₁) := div_nonneg hu₁ hp1.le
          have : 0 ≤ u₂ t / ‖mviResidual Ω Ψ Υ μ w‖ ^ (1 - ρ₂) := div_nonneg hu₂ hp2.le
          have : 0 < u₃ t / ‖mviResidual Ω Ψ Υ μ w‖ := div_pos h3 hnorm
          linarith
    rw [tvpnmField_def, smul_eq_zero, neg_eq_zero] at heq
    exact heq.elim (fun hg ↦ hgain.ne' hg) hφ

/-- Equilibrium equivalence for `FXT-PDM` `\eqref{seqODE2}`: `w` solves `VI(Ω, Υ)` iff
`Papers.arxiv_2605_00002.fxtPdmField ... w = 0`. -/
theorem isVariationalInequalitySol_iff_fxtPdmField_eq_zero
    {Ω : Set H} (hne : Ω.Nonempty) (hΩ_cl : IsClosed Ω) (hΩ_conv : Convex ℝ Ω)
    {Υ : H → H} {μ ρ₁ ρ₂ β₁ β₂ β₃ : ℝ} (hμ : 0 < μ)
    (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (hβ₃ : 0 ≤ β₃) (hsum : 0 < β₁ + β₂ + β₃) {w : H} :
    GameTheory.IsVariationalInequalitySol Ω Υ w ↔
      fxtPdmField Ω hne hΩ_cl.isComplete hΩ_conv Υ μ ρ₁ ρ₂ β₁ β₂ β₃ w = 0 := by
  let x₀ := hne.some
  have hx₀ : x₀ ∈ Ω := hne.some_mem
  have hconv0 : Convex ℝ {p : H × ℝ | (0 : H → EReal) p.1 ≤ (p.2 : EReal)} := by
    intro p hp q hq a b ha hb _
    simp only [mem_ofPred_eq, Pi.zero_apply, EReal.coe_nonneg, Prod.snd_add, Prod.smul_snd,
      smul_eq_mul] at hp hq ⊢
    exact add_nonneg (mul_nonneg ha hp) (mul_nonneg hb hq)
  rw [← isMixedVariationalInequalitySol_zero_iff,
    fxtPdmField_eq_tvpnmField_zero hne hΩ_cl hΩ_conv hμ (t := 0)]
  exact isMixedVariationalInequalitySol_iff_tvpnmField_eq_zero hΩ_cl hΩ_conv
    (fun _ ↦ EReal.zero_ne_bot) ⟨x₀, hx₀, EReal.zero_ne_top⟩ hconv0
    continuous_const.lowerSemicontinuous hμ hβ₁ hβ₂ hβ₃ hsum

/-- Any MVI solution `wStar` is an equilibrium point of the disturbed system `(PNM-D)`
`\eqref{OD3-D}` under Assumption `(A*)`. -/
theorem tvpnmDisturbedField_sol_eq_zero
    {Ω : Set H} {Υ : H → H} {Ψ : H → EReal} {μ ρ₁ ρ₂ q : ℝ}
    {u₁ u₂ u₃ : ℝ → ℝ} {D : H → H} {wStar : H}
    (hΩ_cl : IsClosed Ω) (hΩ_conv : Convex ℝ Ω) (hΨ_bot : ∀ x, Ψ x ≠ ⊥)
    (hdom : ∃ x₀ ∈ Ω, Ψ x₀ ≠ ⊤) (hΨ_conv : Convex ℝ {p : H × ℝ | Ψ p.1 ≤ (p.2 : EReal)})
    (hΨ_lsc : LowerSemicontinuous Ψ) (hμ : 0 < μ)
    (hwStar : IsMixedVariationalInequalitySol Ω Υ Ψ wStar)
    (hD : ∀ w : H, ‖D w‖ ≤ q * ‖w - wStar‖) (t : ℝ) :
    tvpnmDisturbedField Ω Ψ Υ μ ρ₁ ρ₂ u₁ u₂ u₃ D t wStar = 0 := by
  have hres : mviResidual Ω Ψ Υ μ wStar = 0 :=
    (isMixedVariationalInequalitySol_iff_mviResidual_eq_zero
      hΩ_cl hΩ_conv hΨ_bot hdom hΨ_conv hΨ_lsc hμ).mp hwStar
  have hDw : D wStar = 0 := by
    have hle := hD wStar
    rw [sub_self, norm_zero, mul_zero] at hle
    exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
  rw [tvpnmDisturbedField_def, tvpnmField_of_mviResidual_eq_zero hres, hDw, add_zero]

end FixedPointAndEquilibria

/-! ### 2. Fixed-Time Lyapunov Bound and Convergence of TVPNM (`thmFT`) -/

section TVPNMConvergence

private lemma tvpnm_term1_ineq {Ξ ρ₁ a b c iv : ℝ}
    (hΞ₀ : 0 ≤ Ξ) (hΞ₁ : Ξ < 1) (hρ₁₀ : 0 ≤ ρ₁) (hρ₁₁ : ρ₁ ≤ 1)
    (hc : 0 < c) (ha₀ : 0 ≤ a) (ha : a ≤ Ξ * c) (hb : (1 - Ξ) * c ≤ b)
    (hpol : c ^ 2 + b ^ 2 - a ^ 2 ≤ 2 * iv) :
    (1 - Ξ) * c ^ (1 + ρ₁) ≤ iv / b ^ (1 - ρ₁) := by
  have h1Ξ : 0 < 1 - Ξ := sub_pos.mpr hΞ₁
  have hb_pos : 0 < b := lt_of_lt_of_le (mul_pos h1Ξ hc) hb
  set u := b / c
  have hu_ge : 1 - Ξ ≤ u := (le_div_iff₀ hc).mpr hb
  have hu_nn : 0 ≤ u := le_trans h1Ξ.le hu_ge
  have hyoung : u ^ (1 - ρ₁) ≤ ρ₁ + (1 - ρ₁) * u := by
    have hgm := Real.geom_mean_le_arith_mean2_weighted
      (w₁ := ρ₁) (w₂ := 1 - ρ₁) (p₁ := 1) (p₂ := u) hρ₁₀ (sub_nonneg.mpr hρ₁₁) zero_le_one hu_nn
      (by ring)
    simpa [Real.one_rpow, one_mul, mul_one] using hgm
  have hpoly : 2 * (1 - Ξ) * (ρ₁ + (1 - ρ₁) * u) ≤ 1 - Ξ ^ 2 + u ^ 2 := by
    have hid : (1 - Ξ ^ 2 + u ^ 2) - 2 * (1 - Ξ) * (ρ₁ + (1 - ρ₁) * u) =
        (u - (1 - Ξ)) ^ 2 + 2 * (1 - Ξ) * ρ₁ * (u - (1 - Ξ)) +
          2 * Ξ * (1 - Ξ) * (1 - ρ₁) := by ring
    have h1 : 0 ≤ (u - (1 - Ξ)) ^ 2 := sq_nonneg _
    have h2 : 0 ≤ 2 * (1 - Ξ) * ρ₁ * (u - (1 - Ξ)) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by positivity) h1Ξ.le) hρ₁₀) (sub_nonneg.mpr hu_ge)
    have h3 : 0 ≤ 2 * Ξ * (1 - Ξ) * (1 - ρ₁) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hΞ₀) h1Ξ.le) (sub_nonneg.mpr hρ₁₁)
    linarith
  have hu_bound : 2 * (1 - Ξ) * u ^ (1 - ρ₁) ≤ 1 - Ξ ^ 2 + u ^ 2 :=
    (mul_le_mul_of_nonneg_left hyoung (by positivity)).trans hpoly
  have hasq : a ^ 2 ≤ Ξ ^ 2 * c ^ 2 := by
    have ha' : a ^ 2 ≤ (Ξ * c) ^ 2 := sq_le_sq' (by linarith [mul_nonneg hΞ₀ hc.le]) ha
    linarith [show (Ξ * c) ^ 2 = Ξ ^ 2 * c ^ 2 by ring]
  have hb_eq : b = u * c := (div_mul_cancel₀ b hc.ne').symm
  have hmul_c : (1 - Ξ ^ 2 + u ^ 2) * c ^ 2 ≤ 2 * iv := by
    have hrew : (1 - Ξ ^ 2 + u ^ 2) * c ^ 2 = c ^ 2 + b ^ 2 - Ξ ^ 2 * c ^ 2 := by
      rw [hb_eq]; ring
    linarith
  have h1 : 2 * (1 - Ξ) * u ^ (1 - ρ₁) * c ^ 2 ≤ 2 * iv :=
    (mul_le_mul_of_nonneg_right hu_bound (sq_nonneg c)).trans hmul_c
  have hbpow : b ^ (1 - ρ₁) = u ^ (1 - ρ₁) * c ^ (1 - ρ₁) := by
    rw [hb_eq, Real.mul_rpow hu_nn hc.le]
  have hcpow : c ^ (1 + ρ₁) * c ^ (1 - ρ₁) = c ^ 2 := by
    rw [← Real.rpow_add hc, show (1 + ρ₁) + (1 - ρ₁) = (2 : ℝ) by ring, Real.rpow_two]
  have hbp_pos : 0 < b ^ (1 - ρ₁) := Real.rpow_pos_of_pos hb_pos _
  rw [le_div_iff₀ hbp_pos, hbpow]
  have h2 : (1 - Ξ) * c ^ (1 + ρ₁) * (u ^ (1 - ρ₁) * c ^ (1 - ρ₁)) =
      (1 - Ξ) * u ^ (1 - ρ₁) * c ^ 2 := by
    calc (1 - Ξ) * c ^ (1 + ρ₁) * (u ^ (1 - ρ₁) * c ^ (1 - ρ₁))
        = (1 - Ξ) * u ^ (1 - ρ₁) * (c ^ (1 + ρ₁) * c ^ (1 - ρ₁)) := by ring
      _ = (1 - Ξ) * u ^ (1 - ρ₁) * c ^ 2 := by rw [hcpow]
  linarith

private lemma half_norm_sq_rpow {H : Type*} [NormedAddCommGroup H] {x : H}
    (hx : 0 < ‖x‖) (ρ : ℝ) :
    (2 : ℝ) ^ ((1 + ρ) / 2) * ((1 / 2 : ℝ) * ‖x‖ ^ 2) ^ ((1 + ρ) / 2) = ‖x‖ ^ (1 + ρ) := by
  have hhalf : (1 / 2 : ℝ) * ‖x‖ ^ 2 = (2 : ℝ)⁻¹ * ‖x‖ ^ (2 : ℝ) := by norm_num
  rw [hhalf, Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow (by positivity),
    ← Real.rpow_mul hx.le, show (2 : ℝ) * ((1 + ρ) / 2) = 1 + ρ by ring]
  have h2pos : (2 : ℝ) ^ ((1 + ρ) / 2) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
  field_simp

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Exact Lyapunov inner-product estimate for `Papers.arxiv_2605_00002.tvpnmField` at every `w ≠
wStar`:
`⟪w - wStar, tvpnmField ... t w⟫ ≤`
`-Θ₁ * u₁(t) * (‖w - wStar‖^2 / 2)^p₁ - Θ₂ * u₂(t) * (‖w - wStar‖^2 / 2)^p₂`,
where `Θ₁ = 2 ^ p₁ * (1 - Ξ)` and `Θ₂ = 2 ^ p₂ * (1 - Ξ) ^ ρ₂`. -/
theorem tvpnm_inner_le
    {Ω : Set H} {ζ L μ ρ₁ ρ₂ : ℝ} {Υ : H → H} {Ψ : H → EReal}
    {u₁ u₂ u₃ : ℝ → ℝ} {wStar : H}
    (hΩ_cl : IsClosed Ω) (hΩ_conv : Convex ℝ Ω) (hΨ_bot : ∀ x, Ψ x ≠ ⊥)
    (hdom : ∃ x₀ ∈ Ω, Ψ x₀ ≠ ⊤) (hΨ_conv : Convex ℝ {p : H × ℝ | Ψ p.1 ≤ (p.2 : EReal)})
    (hΨ_lsc : LowerSemicontinuous Ψ) (hμ : 0 < μ) (hζ : 0 < ζ) (hL : 0 ≤ L)
    (hA1 : IsPsiStronglyPseudomonotoneOn Ω ζ Υ Ψ)
    (hA2 : ∀ x y : H, ‖Υ x - Υ y‖ ≤ L * ‖x - y‖)
    (hA3 : μ * L ^ 2 < 2 * ζ)
    (hwStar : IsMixedVariationalInequalitySol Ω Υ Ψ wStar)
    (hρ₁₀ : 0 ≤ ρ₁) (hρ₁₁ : ρ₁ ≤ 1) (hρ₂ : 1 < ρ₂)
    {t : ℝ} (hu₁ : 0 ≤ u₁ t) (hu₂ : 0 ≤ u₂ t) (hu₃ : 0 ≤ u₃ t)
    {w : H} (hw : w ≠ wStar) :
    ⟪w - wStar, tvpnmField Ω Ψ Υ μ ρ₁ ρ₂ u₁ u₂ u₃ t w⟫ ≤
      -((2 : ℝ) ^ ((1 + ρ₁) / 2) * (1 - xiModulus μ ζ L)) * u₁ t *
          ((1 / 2 : ℝ) * ‖w - wStar‖ ^ 2) ^ ((1 + ρ₁) / 2) -
        ((2 : ℝ) ^ ((1 + ρ₂) / 2) * (1 - xiModulus μ ζ L) ^ ρ₂) * u₂ t *
          ((1 / 2 : ℝ) * ‖w - wStar‖ ^ 2) ^ ((1 + ρ₂) / 2) := by
  set Ξ := xiModulus μ ζ L
  have hΞ₀ : 0 < Ξ := xiModulus_pos hμ hA3
  have hΞ₁ : Ξ < 1 := xiModulus_lt_one hμ hA3
  have h1Ξ : 0 < 1 - Ξ := sub_pos.mpr hΞ₁
  have hc : 0 < ‖w - wStar‖ := norm_sub_pos_iff.mpr hw
  set φ := mviResidual Ω Ψ Υ μ w
  have ha : ‖mviOperator Ω Ψ Υ μ w - wStar‖ ≤ Ξ * ‖w - wStar‖ :=
    mviOperator_sub_norm_le hΩ_cl hΩ_conv hΨ_bot hdom hΨ_conv hΨ_lsc hμ hζ hL hA1 hA2 hA3 hwStar w
  have hiv : (1 - Ξ) * ‖w - wStar‖ ^ 2 ≤ ⟪w - wStar, φ⟫ :=
    inner_sub_sol_mviResidual_ge hΩ_cl hΩ_conv hΨ_bot hdom hΨ_conv hΨ_lsc hμ hζ hL hA1 hA2 hA3
      hwStar w
  have hb : (1 - Ξ) * ‖w - wStar‖ ≤ ‖φ‖ :=
    norm_mviResidual_ge hΩ_cl hΩ_conv hΨ_bot hdom hΨ_conv hΨ_lsc hμ hζ hL hA1 hA2 hA3 hwStar w
  have hb_pos : 0 < ‖φ‖ := lt_of_lt_of_le (mul_pos h1Ξ hc) hb
  have hφ_ne : φ ≠ 0 := norm_pos_iff.mp hb_pos
  have hiv_pos : 0 < ⟪w - wStar, φ⟫ := lt_of_lt_of_le (mul_pos h1Ξ (sq_pos_of_pos hc)) hiv
  have hpol : ‖w - wStar‖ ^ 2 + ‖φ‖ ^ 2 - ‖mviOperator Ω Ψ Υ μ w - wStar‖ ^ 2 ≤
      2 * ⟪w - wStar, φ⟫ := by
    have hpy := pythagoras_inner_eq wStar w (mviOperator Ω Ψ Υ μ w)
    have hsub1 : wStar - w = -(w - wStar) := by abel
    have hsub2 : mviOperator Ω Ψ Υ μ w - w = -φ := by
      rw [show φ = mviResidual Ω Ψ Υ μ w from rfl, mviResidual_def]
      abel
    have hsub3 : wStar - mviOperator Ω Ψ Υ μ w = -(mviOperator Ω Ψ Υ μ w - wStar) := by abel
    rw [hsub1, hsub2, hsub3, inner_neg_left, inner_neg_right, neg_neg, norm_neg, norm_neg,
      norm_neg] at hpy
    exact hpy.symm.le
  have hterm1 : (1 - Ξ) * ‖w - wStar‖ ^ (1 + ρ₁) ≤ ⟪w - wStar, φ⟫ / ‖φ‖ ^ (1 - ρ₁) :=
    tvpnm_term1_ineq hΞ₀.le hΞ₁ hρ₁₀ hρ₁₁ hc (norm_nonneg _) ha hb hpol
  have hterm2 : (1 - Ξ) ^ ρ₂ * ‖w - wStar‖ ^ (1 + ρ₂) ≤ ⟪w - wStar, φ⟫ / ‖φ‖ ^ (1 - ρ₂) := by
    have hρ₂_sub : 0 < ρ₂ - 1 := sub_pos.mpr hρ₂
    have hrpow_b : ((1 - Ξ) * ‖w - wStar‖) ^ (ρ₂ - 1) ≤ ‖φ‖ ^ (ρ₂ - 1) :=
      Real.rpow_le_rpow (mul_nonneg h1Ξ.le hc.le) hb hρ₂_sub.le
    rw [Real.mul_rpow h1Ξ.le hc.le] at hrpow_b
    have hbinv : ‖φ‖ ^ (ρ₂ - 1) = (‖φ‖ ^ (1 - ρ₂))⁻¹ := by
      rw [show ρ₂ - 1 = -(1 - ρ₂) by ring, Real.rpow_neg hb_pos.le]
    have hmul : (1 - Ξ) ^ (ρ₂ - 1) * ‖w - wStar‖ ^ (ρ₂ - 1) * ((1 - Ξ) * ‖w - wStar‖ ^ 2) ≤
        ‖φ‖ ^ (ρ₂ - 1) * ⟪w - wStar, φ⟫ :=
      mul_le_mul hrpow_b hiv (mul_nonneg h1Ξ.le (sq_nonneg _)) (Real.rpow_nonneg hb_pos.le _)
    have hlhs : (1 - Ξ) ^ (ρ₂ - 1) * ‖w - wStar‖ ^ (ρ₂ - 1) * ((1 - Ξ) * ‖w - wStar‖ ^ 2) =
        (1 - Ξ) ^ ρ₂ * ‖w - wStar‖ ^ (1 + ρ₂) := by
      have h1 : (1 - Ξ) ^ (ρ₂ - 1) * (1 - Ξ) = (1 - Ξ) ^ ρ₂ := by
        calc (1 - Ξ) ^ (ρ₂ - 1) * (1 - Ξ)
            = (1 - Ξ) ^ (ρ₂ - 1) * (1 - Ξ) ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = (1 - Ξ) ^ ((ρ₂ - 1) + 1) := (Real.rpow_add h1Ξ _ _).symm
          _ = (1 - Ξ) ^ ρ₂ := by ring_nf
      have h2 : ‖w - wStar‖ ^ (ρ₂ - 1) * ‖w - wStar‖ ^ 2 = ‖w - wStar‖ ^ (1 + ρ₂) := by
        calc ‖w - wStar‖ ^ (ρ₂ - 1) * ‖w - wStar‖ ^ 2
            = ‖w - wStar‖ ^ (ρ₂ - 1) * ‖w - wStar‖ ^ (2 : ℝ) := by norm_cast
          _ = ‖w - wStar‖ ^ ((ρ₂ - 1) + 2) := (Real.rpow_add hc _ _).symm
          _ = ‖w - wStar‖ ^ (1 + ρ₂) := by ring_nf
      calc (1 - Ξ) ^ (ρ₂ - 1) * ‖w - wStar‖ ^ (ρ₂ - 1) * ((1 - Ξ) * ‖w - wStar‖ ^ 2)
          = ((1 - Ξ) ^ (ρ₂ - 1) * (1 - Ξ)) * (‖w - wStar‖ ^ (ρ₂ - 1) * ‖w - wStar‖ ^ 2) := by
              ring
        _ = (1 - Ξ) ^ ρ₂ * ‖w - wStar‖ ^ (1 + ρ₂) := by rw [h1, h2]
    rw [hbinv, inv_mul_eq_div] at hmul
    exact hlhs.ge.trans hmul
  have hterm3 : 0 ≤ u₃ t / ‖φ‖ * ⟪w - wStar, φ⟫ :=
    mul_nonneg (div_nonneg hu₃ hb_pos.le) hiv_pos.le
  have hinner_eq : ⟪w - wStar, tvpnmField Ω Ψ Υ μ ρ₁ ρ₂ u₁ u₂ u₃ t w⟫ =
      -(u₁ t * (⟪w - wStar, φ⟫ / ‖φ‖ ^ (1 - ρ₁)) +
        u₂ t * (⟪w - wStar, φ⟫ / ‖φ‖ ^ (1 - ρ₂)) +
        u₃ t / ‖φ‖ * ⟪w - wStar, φ⟫) := by
    rw [tvpnmField_def, tvpnmGain_of_mviResidual_ne_zero hφ_ne, neg_smul, inner_neg_right,
      real_inner_smul_right]
    ring
  have hleft1 : ((2 : ℝ) ^ ((1 + ρ₁) / 2) * (1 - Ξ)) * u₁ t *
      ((1 / 2 : ℝ) * ‖w - wStar‖ ^ 2) ^ ((1 + ρ₁) / 2) =
      u₁ t * ((1 - Ξ) * ‖w - wStar‖ ^ (1 + ρ₁)) := by
    calc ((2 : ℝ) ^ ((1 + ρ₁) / 2) * (1 - Ξ)) * u₁ t *
          ((1 / 2 : ℝ) * ‖w - wStar‖ ^ 2) ^ ((1 + ρ₁) / 2)
        = u₁ t * ((1 - Ξ) * ((2 : ℝ) ^ ((1 + ρ₁) / 2) *
            ((1 / 2 : ℝ) * ‖w - wStar‖ ^ 2) ^ ((1 + ρ₁) / 2))) := by ring
      _ = u₁ t * ((1 - Ξ) * ‖w - wStar‖ ^ (1 + ρ₁)) := by rw [half_norm_sq_rpow hc ρ₁]
  have hleft2 : ((2 : ℝ) ^ ((1 + ρ₂) / 2) * (1 - Ξ) ^ ρ₂) * u₂ t *
      ((1 / 2 : ℝ) * ‖w - wStar‖ ^ 2) ^ ((1 + ρ₂) / 2) =
      u₂ t * ((1 - Ξ) ^ ρ₂ * ‖w - wStar‖ ^ (1 + ρ₂)) := by
    calc ((2 : ℝ) ^ ((1 + ρ₂) / 2) * (1 - Ξ) ^ ρ₂) * u₂ t *
          ((1 / 2 : ℝ) * ‖w - wStar‖ ^ 2) ^ ((1 + ρ₂) / 2)
        = u₂ t * ((1 - Ξ) ^ ρ₂ * ((2 : ℝ) ^ ((1 + ρ₂) / 2) *
            ((1 / 2 : ℝ) * ‖w - wStar‖ ^ 2) ^ ((1 + ρ₂) / 2))) := by ring
      _ = u₂ t * ((1 - Ξ) ^ ρ₂ * ‖w - wStar‖ ^ (1 + ρ₂)) := by rw [half_norm_sq_rpow hc ρ₂]
  have hmul1 : u₁ t * ((1 - Ξ) * ‖w - wStar‖ ^ (1 + ρ₁)) ≤
      u₁ t * (⟪w - wStar, φ⟫ / ‖φ‖ ^ (1 - ρ₁)) :=
    mul_le_mul_of_nonneg_left hterm1 hu₁
  have hmul2 : u₂ t * ((1 - Ξ) ^ ρ₂ * ‖w - wStar‖ ^ (1 + ρ₂)) ≤
      u₂ t * (⟪w - wStar, φ⟫ / ‖φ‖ ^ (1 - ρ₂)) :=
    mul_le_mul_of_nonneg_left hterm2 hu₂
  rw [hinner_eq]
  linarith

/-- **Theorem (`\ref{thmFT}`)**: under `(A1)` on `Ω`, global `(A2)` on `H`, `(A3)`,
`0 < ρ₁ < 1 < ρ₂`, continuous positive gains `u₁, u₂` and continuous nonnegative gain `u₃` on
`[t₀, +∞)` satisfying the improper-integral threshold conditions, every trajectory
`w : ℝ → H` of TVPNM `\eqref{OD3}` satisfies `t ↦ ‖w t - wStar‖` is antitone on `[t₀, +∞)` and
`w t = wStar` for all `t ≥ ODE.fixedTimeSettlingBound t₀ Θ₁ Θ₂ p₁ p₂ u₁ u₂` (`\eqref{eqtime}`). -/
theorem tvpnm_fixedTime_convergence
    {Ω : Set H} {ζ L μ ρ₁ ρ₂ t₀ : ℝ} {Υ : H → H} {Ψ : H → EReal}
    {u₁ u₂ u₃ : ℝ → ℝ} {w : ℝ → H} {wStar : H}
    (hΩ_cl : IsClosed Ω) (hΩ_conv : Convex ℝ Ω) (hΨ_bot : ∀ x, Ψ x ≠ ⊥)
    (hdom : ∃ x₀ ∈ Ω, Ψ x₀ ≠ ⊤) (hΨ_conv : Convex ℝ {p : H × ℝ | Ψ p.1 ≤ (p.2 : EReal)})
    (hΨ_lsc : LowerSemicontinuous Ψ) (hμ : 0 < μ) (hζ : 0 < ζ) (hL : 0 ≤ L)
    (hA1 : IsPsiStronglyPseudomonotoneOn Ω ζ Υ Ψ)
    (hA2 : ∀ x y : H, ‖Υ x - Υ y‖ ≤ L * ‖x - y‖)
    (hA3 : μ * L ^ 2 < 2 * ζ)
    (hwStar : IsMixedVariationalInequalitySol Ω Υ Ψ wStar)
    (hρ₁₀ : 0 ≤ ρ₁) (hρ₁₁ : ρ₁ < 1) (hρ₂ : 1 < ρ₂)
    (hu₁_cont : ContinuousOn u₁ (Ici t₀)) (hu₁_pos : ∀ s ∈ Ici t₀, 0 < u₁ s)
    (hu₂_cont : ContinuousOn u₂ (Ici t₀)) (hu₂_pos : ∀ s ∈ Ici t₀, 0 < u₂ s)
    (hu₃_nn : ∀ s ∈ Ici t₀, 0 ≤ u₃ s)
    (hI₂ : ENNReal.ofReal (1 / (((2 : ℝ) ^ ((1 + ρ₂) / 2) * (1 - xiModulus μ ζ L) ^ ρ₂) *
        (((1 + ρ₂) / 2) - 1))) < ODE.improperWeight t₀ u₂)
    (hI₁ : ENNReal.ofReal (ODE.cumulativeWeight t₀ u₁
        (ODE.cumulativeWeightInv t₀ u₂
          (1 / (((2 : ℝ) ^ ((1 + ρ₂) / 2) * (1 - xiModulus μ ζ L) ^ ρ₂) *
            (((1 + ρ₂) / 2) - 1)))) +
        1 / (((2 : ℝ) ^ ((1 + ρ₁) / 2) * (1 - xiModulus μ ζ L)) *
          (1 - (1 + ρ₁) / 2))) <
      ODE.improperWeight t₀ u₁)
    (hw_cont : ContinuousOn w (Ici t₀))
    (hw_ode : ∀ t ∈ Ici t₀, w t ≠ wStar →
      HasDerivWithinAt w (tvpnmField Ω Ψ Υ μ ρ₁ ρ₂ u₁ u₂ u₃ t (w t)) (Ici t) t) :
    AntitoneOn (fun t ↦ ‖w t - wStar‖) (Ici t₀) ∧
      ∀ t, ODE.fixedTimeSettlingBound t₀ ((2 : ℝ) ^ ((1 + ρ₁) / 2) * (1 - xiModulus μ ζ L))
          ((2 : ℝ) ^ ((1 + ρ₂) / 2) * (1 - xiModulus μ ζ L) ^ ρ₂)
          ((1 + ρ₁) / 2) ((1 + ρ₂) / 2) u₁ u₂ ≤ t → w t = wStar := by
  have h1Ξ : 0 < 1 - xiModulus μ ζ L := sub_pos.mpr (xiModulus_lt_one hμ hA3)
  have hΘ₁ : 0 < (2 : ℝ) ^ ((1 + ρ₁) / 2) * (1 - xiModulus μ ζ L) :=
    mul_pos (Real.rpow_pos_of_pos two_pos _) h1Ξ
  have hΘ₂ : 0 < (2 : ℝ) ^ ((1 + ρ₂) / 2) * (1 - xiModulus μ ζ L) ^ ρ₂ :=
    mul_pos (Real.rpow_pos_of_pos two_pos _) (Real.rpow_pos_of_pos h1Ξ _)
  have hp₁ : (1 + ρ₁) / 2 < 1 := by linarith
  have hp₂ : 1 < (1 + ρ₂) / 2 := by linarith
  refine ODE.hilbert_fixedTime_convergence hΘ₁ hΘ₂ hp₁ hp₂ hu₁_cont hu₁_pos hu₂_cont hu₂_pos
    hI₂ hI₁ hw_cont hw_ode fun t ht hne ↦ ?_
  exact tvpnm_inner_le hΩ_cl hΩ_conv hΨ_bot hdom hΨ_conv hΨ_lsc hμ hζ hL hA1 hA2 hA3 hwStar
    hρ₁₀ hρ₁₁.le hρ₂ (hu₁_pos t ht).le (hu₂_pos t ht).le (hu₃_nn t ht) hne

/-- Existential settling-time form of Theorem `\ref{thmFT}`: there exists a settling time
`T > t₀` bounded above by `\eqref{eqtime}` after which `w t = wStar`. -/
theorem exists_settlingTime_of_tvpnm
    {Ω : Set H} {ζ L μ ρ₁ ρ₂ t₀ : ℝ} {Υ : H → H} {Ψ : H → EReal}
    {u₁ u₂ u₃ : ℝ → ℝ} {w : ℝ → H} {wStar : H}
    (hΩ_cl : IsClosed Ω) (hΩ_conv : Convex ℝ Ω) (hΨ_bot : ∀ x, Ψ x ≠ ⊥)
    (hdom : ∃ x₀ ∈ Ω, Ψ x₀ ≠ ⊤) (hΨ_conv : Convex ℝ {p : H × ℝ | Ψ p.1 ≤ (p.2 : EReal)})
    (hΨ_lsc : LowerSemicontinuous Ψ) (hμ : 0 < μ) (hζ : 0 < ζ) (hL : 0 ≤ L)
    (hA1 : IsPsiStronglyPseudomonotoneOn Ω ζ Υ Ψ)
    (hA2 : ∀ x y : H, ‖Υ x - Υ y‖ ≤ L * ‖x - y‖)
    (hA3 : μ * L ^ 2 < 2 * ζ)
    (hwStar : IsMixedVariationalInequalitySol Ω Υ Ψ wStar)
    (hρ₁₀ : 0 ≤ ρ₁) (hρ₁₁ : ρ₁ < 1) (hρ₂ : 1 < ρ₂)
    (hu₁_cont : ContinuousOn u₁ (Ici t₀)) (hu₁_pos : ∀ s ∈ Ici t₀, 0 < u₁ s)
    (hu₂_cont : ContinuousOn u₂ (Ici t₀)) (hu₂_pos : ∀ s ∈ Ici t₀, 0 < u₂ s)
    (hu₃_nn : ∀ s ∈ Ici t₀, 0 ≤ u₃ s)
    (hI₂ : ENNReal.ofReal (1 / (((2 : ℝ) ^ ((1 + ρ₂) / 2) * (1 - xiModulus μ ζ L) ^ ρ₂) *
        (((1 + ρ₂) / 2) - 1))) < ODE.improperWeight t₀ u₂)
    (hI₁ : ENNReal.ofReal (ODE.cumulativeWeight t₀ u₁
        (ODE.cumulativeWeightInv t₀ u₂
          (1 / (((2 : ℝ) ^ ((1 + ρ₂) / 2) * (1 - xiModulus μ ζ L) ^ ρ₂) *
            (((1 + ρ₂) / 2) - 1)))) +
        1 / (((2 : ℝ) ^ ((1 + ρ₁) / 2) * (1 - xiModulus μ ζ L)) *
          (1 - (1 + ρ₁) / 2))) <
      ODE.improperWeight t₀ u₁)
    (hw_cont : ContinuousOn w (Ici t₀))
    (hw_ode : ∀ t ∈ Ici t₀, w t ≠ wStar →
      HasDerivWithinAt w (tvpnmField Ω Ψ Υ μ ρ₁ ρ₂ u₁ u₂ u₃ t (w t)) (Ici t) t) :
    ∃ T > t₀, T ≤ ODE.fixedTimeSettlingBound t₀
        ((2 : ℝ) ^ ((1 + ρ₁) / 2) * (1 - xiModulus μ ζ L))
        ((2 : ℝ) ^ ((1 + ρ₂) / 2) * (1 - xiModulus μ ζ L) ^ ρ₂)
        ((1 + ρ₁) / 2) ((1 + ρ₂) / 2) u₁ u₂ ∧
      ∀ t ≥ T, w t = wStar := by
  have h1Ξ : 0 < 1 - xiModulus μ ζ L := sub_pos.mpr (xiModulus_lt_one hμ hA3)
  have hΘ₁ : 0 < (2 : ℝ) ^ ((1 + ρ₁) / 2) * (1 - xiModulus μ ζ L) :=
    mul_pos (Real.rpow_pos_of_pos two_pos _) h1Ξ
  have hΘ₂ : 0 < (2 : ℝ) ^ ((1 + ρ₂) / 2) * (1 - xiModulus μ ζ L) ^ ρ₂ :=
    mul_pos (Real.rpow_pos_of_pos two_pos _) (Real.rpow_pos_of_pos h1Ξ _)
  obtain ⟨ht₂, hT⟩ := ODE.lt_fixedTimeSettlingBound hΘ₁ hΘ₂ (by linarith : (1 + ρ₁) / 2 < 1)
    (by linarith : 1 < (1 + ρ₂) / 2) hu₁_cont hu₁_pos hu₂_cont hu₂_pos hI₂ hI₁
  obtain ⟨_, hzero⟩ := tvpnm_fixedTime_convergence hΩ_cl hΩ_conv hΨ_bot hdom hΨ_conv hΨ_lsc hμ hζ
    hL hA1 hA2 hA3 hwStar hρ₁₀ hρ₁₁ hρ₂ hu₁_cont hu₁_pos hu₂_cont hu₂_pos hu₃_nn hI₂ hI₁
    hw_cont hw_ode
  exact ⟨_, ht₂.trans hT, le_rfl, hzero⟩

end TVPNMConvergence

/-! ### 3. Special Case `FXT-PDM` (`croFT`) and Robustness (`thmFT-robust`) -/

section SpecialCaseAndRobustness

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Sharp constant-gain fixed-time convergence for `FXT-PDM` (`\eqref{seqODE2}`):
any trajectory of `Papers.arxiv_2605_00002.fxtPdmField` settles to `wStar` by
`t₀ + 1 / (2 ^ p₁ * (1 - Ξ) * β₁ * (1 - p₁)) + 1 / (2 ^ p₂ * (1 - Ξ) ^ ρ₂ * β₂ * (p₂ - 1))`. -/
theorem fxtPdm_fixedTime_convergence_sharp
    {Ω : Set H} (hne : Ω.Nonempty) (hΩ_cl : IsClosed Ω) (hΩ_conv : Convex ℝ Ω)
    {ζ L μ ρ₁ ρ₂ β₁ β₂ β₃ t₀ : ℝ} {Υ : H → H} {w : ℝ → H} {wStar : H}
    (hμ : 0 < μ) (hζ : 0 < ζ) (hL : 0 ≤ L)
    (hA1 : IsPsiStronglyPseudomonotoneOn Ω ζ Υ (0 : H → EReal))
    (hA2 : ∀ x y : H, ‖Υ x - Υ y‖ ≤ L * ‖x - y‖)
    (hA3 : μ * L ^ 2 < 2 * ζ)
    (hwStar : GameTheory.IsVariationalInequalitySol Ω Υ wStar)
    (hρ₁₀ : 0 ≤ ρ₁) (hρ₁₁ : ρ₁ < 1) (hρ₂ : 1 < ρ₂)
    (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hβ₃ : 0 ≤ β₃)
    (hw_cont : ContinuousOn w (Ici t₀))
    (hw_ode : ∀ t ∈ Ici t₀, w t ≠ wStar →
      HasDerivWithinAt w
        (fxtPdmField Ω hne hΩ_cl.isComplete hΩ_conv Υ μ ρ₁ ρ₂ β₁ β₂ β₃ (w t)) (Ici t) t) :
    AntitoneOn (fun t ↦ ‖w t - wStar‖) (Ici t₀) ∧
      ∀ t, t₀ + 1 / (((2 : ℝ) ^ ((1 + ρ₂) / 2) * (1 - xiModulus μ ζ L) ^ ρ₂) * β₂ *
            ((1 + ρ₂) / 2 - 1)) +
          1 / (((2 : ℝ) ^ ((1 + ρ₁) / 2) * (1 - xiModulus μ ζ L)) * β₁ *
            (1 - (1 + ρ₁) / 2)) ≤ t →
        w t = wStar := by
  let x₀ := hne.some
  have hx₀ : x₀ ∈ Ω := hne.some_mem
  have hconv0 : Convex ℝ {p : H × ℝ | (0 : H → EReal) p.1 ≤ (p.2 : EReal)} := by
    intro p hp q hq a b ha hb _
    simp only [mem_ofPred_eq, Pi.zero_apply, EReal.coe_nonneg, Prod.snd_add, Prod.smul_snd,
      smul_eq_mul] at hp hq ⊢
    exact add_nonneg (mul_nonneg ha hp) (mul_nonneg hb hq)
  set Ξ := xiModulus μ ζ L
  have h1Ξ : 0 < 1 - Ξ := sub_pos.mpr (xiModulus_lt_one hμ hA3)
  have hΘ₁ : 0 < (2 : ℝ) ^ ((1 + ρ₁) / 2) * (1 - Ξ) :=
    mul_pos (Real.rpow_pos_of_pos two_pos _) h1Ξ
  have hΘ₂ : 0 < (2 : ℝ) ^ ((1 + ρ₂) / 2) * (1 - Ξ) ^ ρ₂ :=
    mul_pos (Real.rpow_pos_of_pos two_pos _) (Real.rpow_pos_of_pos h1Ξ _)
  have hp₁ : (1 + ρ₁) / 2 < 1 := by linarith
  have hp₂ : 1 < (1 + ρ₂) / 2 := by linarith
  have hI₂ : ENNReal.ofReal (1 / (((2 : ℝ) ^ ((1 + ρ₂) / 2) * (1 - Ξ) ^ ρ₂) *
      ((1 + ρ₂) / 2 - 1))) < ODE.improperWeight t₀ (fun _ ↦ β₂) := by
    rw [ODE.improperWeight_const hβ₂]
    exact ENNReal.ofReal_lt_top
  have hI₁ : ENNReal.ofReal (ODE.cumulativeWeight t₀ (fun _ ↦ β₁)
      (ODE.cumulativeWeightInv t₀ (fun _ ↦ β₂)
        (1 / (((2 : ℝ) ^ ((1 + ρ₂) / 2) * (1 - Ξ) ^ ρ₂) * ((1 + ρ₂) / 2 - 1)))) +
      1 / (((2 : ℝ) ^ ((1 + ρ₁) / 2) * (1 - Ξ)) * (1 - (1 + ρ₁) / 2))) <
      ODE.improperWeight t₀ (fun _ ↦ β₁) := by
    rw [ODE.improperWeight_const hβ₁]
    exact ENNReal.ofReal_lt_top
  have hw_tvpnm : ∀ t ∈ Ici t₀, w t ≠ wStar →
      HasDerivWithinAt w (tvpnmField Ω (0 : H → EReal) Υ μ ρ₁ ρ₂
        (fun _ ↦ β₁) (fun _ ↦ β₂) (fun _ ↦ β₃) t (w t)) (Ici t) t := by
    intro t ht hne_w
    rw [← fxtPdmField_eq_tvpnmField_zero hne hΩ_cl hΩ_conv hμ (t := t)]
    exact hw_ode t ht hne_w
  obtain ⟨hanti, hzero⟩ := tvpnm_fixedTime_convergence hΩ_cl hΩ_conv (fun _ ↦ EReal.zero_ne_bot)
    ⟨x₀, hx₀, EReal.zero_ne_top⟩ hconv0 continuous_const.lowerSemicontinuous hμ hζ hL hA1 hA2 hA3
    (isMixedVariationalInequalitySol_zero_iff.mpr hwStar) hρ₁₀ hρ₁₁ hρ₂
    continuousOn_const (fun _ _ ↦ hβ₁) continuousOn_const (fun _ _ ↦ hβ₂) (fun _ _ ↦ hβ₃)
    hI₂ hI₁ hw_cont hw_tvpnm
  refine ⟨hanti, fun t ht ↦ hzero t ?_⟩
  rwa [ODE.fixedTimeSettlingBound_const hΘ₁ hΘ₂ hp₁ hp₂ hβ₁ hβ₂]

/-- Repaired Corollary (`\ref{croFT}`): fixed-time convergence of `FXT-PDM` (`\eqref{seqODE2}`)
with settling time bounded by `t₀ + 1 / (N₁ * (1 - p₁)) + 1 / (N₂ * (p₂ - 1))`, where
`N₁ = 2 ^ p₁ * β₁ * (1 - Ξ) * ((4ζ - μL²) / (4ζ)) ^ (1 - ρ₁)` (`\eqref{OD3eq3}`) and `N₂` is
the sound lower endpoint `2 ^ p₂ * (1 - Ξ) ^ ρ₂ * β₂` of `\eqref{OD3eq4}`. -/
theorem fxtPdm_fixedTime_convergence
    {Ω : Set H} (hne : Ω.Nonempty) (hΩ_cl : IsClosed Ω) (hΩ_conv : Convex ℝ Ω)
    {ζ L μ ρ₁ ρ₂ β₁ β₂ β₃ t₀ : ℝ} {Υ : H → H} {w : ℝ → H} {wStar : H}
    (hμ : 0 < μ) (hζ : 0 < ζ) (hL : 0 ≤ L)
    (hA1 : IsPsiStronglyPseudomonotoneOn Ω ζ Υ (0 : H → EReal))
    (hA2 : ∀ x y : H, ‖Υ x - Υ y‖ ≤ L * ‖x - y‖)
    (hA3 : μ * L ^ 2 < 2 * ζ)
    (hwStar : GameTheory.IsVariationalInequalitySol Ω Υ wStar)
    (hρ₁₀ : 0 ≤ ρ₁) (hρ₁₁ : ρ₁ < 1) (hρ₂ : 1 < ρ₂)
    (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hβ₃ : 0 ≤ β₃)
    (hw_cont : ContinuousOn w (Ici t₀))
    (hw_ode : ∀ t ∈ Ici t₀, w t ≠ wStar →
      HasDerivWithinAt w
        (fxtPdmField Ω hne hΩ_cl.isComplete hΩ_conv Υ μ ρ₁ ρ₂ β₁ β₂ β₃ (w t)) (Ici t) t) :
    AntitoneOn (fun t ↦ ‖w t - wStar‖) (Ici t₀) ∧
      ∀ t, t₀ + 1 / (((2 : ℝ) ^ ((1 + ρ₁) / 2) * β₁ * (1 - xiModulus μ ζ L) *
            ((4 * ζ - μ * L ^ 2) / (4 * ζ)) ^ (1 - ρ₁)) * (1 - (1 + ρ₁) / 2)) +
          1 / (((2 : ℝ) ^ ((1 + ρ₂) / 2) * (1 - xiModulus μ ζ L) ^ ρ₂ * β₂) *
            ((1 + ρ₂) / 2 - 1)) ≤ t →
        w t = wStar := by
  obtain ⟨hanti, hzero⟩ := fxtPdm_fixedTime_convergence_sharp hne hΩ_cl hΩ_conv hμ hζ hL
    hA1 hA2 hA3 hwStar hρ₁₀ hρ₁₁ hρ₂ hβ₁ hβ₂ hβ₃ hw_cont hw_ode
  refine ⟨hanti, fun t ht ↦ hzero t ?_⟩
  set Ξ := xiModulus μ ζ L
  set p₁ := (1 + ρ₁) / 2
  set p₂ := (1 + ρ₂) / 2
  set N₁ := (2 : ℝ) ^ p₁ * β₁ * (1 - Ξ) * ((4 * ζ - μ * L ^ 2) / (4 * ζ)) ^ (1 - ρ₁)
  set N₂ := (2 : ℝ) ^ p₂ * (1 - Ξ) ^ ρ₂ * β₂
  have h1Ξ : 0 < 1 - Ξ := sub_pos.mpr (xiModulus_lt_one hμ hA3)
  have hp₁ : 0 < 1 - p₁ := by dsimp only [p₁]; linarith
  have hratio_pos : 0 < (4 * ζ - μ * L ^ 2) / (4 * ζ) := by
    have hnum : 0 < 4 * ζ - μ * L ^ 2 := by nlinarith [mul_nonneg hμ.le (sq_nonneg L)]
    exact div_pos hnum (by linarith)
  have hratio_le : (4 * ζ - μ * L ^ 2) / (4 * ζ) ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith [mul_nonneg hμ.le (sq_nonneg L)]
  have hpow_le : ((4 * ζ - μ * L ^ 2) / (4 * ζ)) ^ (1 - ρ₁) ≤ 1 :=
    Real.rpow_le_one hratio_pos.le hratio_le (sub_nonneg.mpr hρ₁₁.le)
  have hpow_pos : 0 < ((4 * ζ - μ * L ^ 2) / (4 * ζ)) ^ (1 - ρ₁) :=
    Real.rpow_pos_of_pos hratio_pos _
  have hN₁_pos : 0 < N₁ := by
    dsimp only [N₁]
    positivity [Real.rpow_pos_of_pos two_pos p₁, h1Ξ, hpow_pos]
  have hN₁_le : N₁ ≤ ((2 : ℝ) ^ p₁ * (1 - Ξ)) * β₁ := by
    dsimp only [N₁]
    have hprod : (2 : ℝ) ^ p₁ * (1 - Ξ) * β₁ * ((4 * ζ - μ * L ^ 2) / (4 * ζ)) ^ (1 - ρ₁) ≤
        (2 : ℝ) ^ p₁ * (1 - Ξ) * β₁ * 1 :=
      mul_le_mul_of_nonneg_left hpow_le (by positivity [Real.rpow_pos_of_pos two_pos p₁, h1Ξ])
    linarith
  have hdiv_le : 1 / (((2 : ℝ) ^ p₁ * (1 - Ξ)) * β₁ * (1 - p₁)) ≤ 1 / (N₁ * (1 - p₁)) :=
    one_div_le_one_div_of_le (mul_pos hN₁_pos hp₁) (mul_le_mul_of_nonneg_right hN₁_le hp₁.le)
  have hN₂_eq : ((2 : ℝ) ^ p₂ * (1 - Ξ) ^ ρ₂) * β₂ * (p₂ - 1) = N₂ * (p₂ - 1) := by
    dsimp only [N₂]
  rw [hN₂_eq]
  linarith

/-- Repaired Robustness Theorem (`\ref{thmFT-robust}`): for the disturbed system `(PNM-D)`
`\eqref{OD3-D}` under `(A1)–(A3)`, disturbance bound `(A*)` (`‖D w‖ ≤ q * ‖w - wStar‖`), and
strict gain dominance `(1 - Ξ) * u₁(t) / Λ ^ (1 - ρ₁) > q` and `(1 - Ξ) ^ ρ₂ * u₂(t) > q`
with divergent net-gain improper integrals, `w` converges to `wStar` in fixed time bounded by
`ODE.fixedTimeSettlingBound t₀ (2 ^ p₁) (2 ^ p₂) p₁ p₂ g₁ g₂`. -/
theorem tvpnmDisturbed_fixedTime_convergence
    {Ω : Set H} {ζ L μ ρ₁ ρ₂ q t₀ : ℝ} {Υ : H → H} {Ψ : H → EReal}
    {u₁ u₂ u₃ : ℝ → ℝ} {D : H → H} {w : ℝ → H} {wStar : H}
    (hΩ_cl : IsClosed Ω) (hΩ_conv : Convex ℝ Ω) (hΨ_bot : ∀ x, Ψ x ≠ ⊥)
    (hdom : ∃ x₀ ∈ Ω, Ψ x₀ ≠ ⊤) (hΨ_conv : Convex ℝ {p : H × ℝ | Ψ p.1 ≤ (p.2 : EReal)})
    (hΨ_lsc : LowerSemicontinuous Ψ) (hμ : 0 < μ) (hζ : 0 < ζ) (hL : 0 ≤ L)
    (hA1 : IsPsiStronglyPseudomonotoneOn Ω ζ Υ Ψ)
    (hA2 : ∀ x y : H, ‖Υ x - Υ y‖ ≤ L * ‖x - y‖)
    (hA3 : μ * L ^ 2 < 2 * ζ)
    (hwStar : IsMixedVariationalInequalitySol Ω Υ Ψ wStar)
    (hq : 0 ≤ q) (hD : ∀ x : H, ‖D x‖ ≤ q * ‖x - wStar‖)
    (hρ₁₀ : 0 ≤ ρ₁) (hρ₁₁ : ρ₁ < 1) (hρ₂ : 1 < ρ₂)
    (hu₁_cont : ContinuousOn u₁ (Ici t₀)) (hu₂_cont : ContinuousOn u₂ (Ici t₀))
    (hu₃_nn : ∀ s ∈ Ici t₀, 0 ≤ u₃ s)
    (hdom₁ : ∀ s ∈ Ici t₀,
      q < (1 - xiModulus μ ζ L) * u₁ s / lambdaModulus μ ζ L ^ (1 - ρ₁))
    (hdom₂ : ∀ s ∈ Ici t₀, q < (1 - xiModulus μ ζ L) ^ ρ₂ * u₂ s)
    (hI₂ : ENNReal.ofReal (1 / ((2 : ℝ) ^ ((1 + ρ₂) / 2) * (((1 + ρ₂) / 2) - 1))) <
      ODE.improperWeight t₀ (fun s ↦ (1 - xiModulus μ ζ L) ^ ρ₂ * u₂ s - q))
    (hI₁ : ENNReal.ofReal (ODE.cumulativeWeight t₀
        (fun s ↦ (1 - xiModulus μ ζ L) * u₁ s / lambdaModulus μ ζ L ^ (1 - ρ₁) - q)
        (ODE.cumulativeWeightInv t₀ (fun s ↦ (1 - xiModulus μ ζ L) ^ ρ₂ * u₂ s - q)
          (1 / ((2 : ℝ) ^ ((1 + ρ₂) / 2) * (((1 + ρ₂) / 2) - 1)))) +
        1 / ((2 : ℝ) ^ ((1 + ρ₁) / 2) * (1 - (1 + ρ₁) / 2))) <
      ODE.improperWeight t₀
        (fun s ↦ (1 - xiModulus μ ζ L) * u₁ s / lambdaModulus μ ζ L ^ (1 - ρ₁) - q))
    (hw_cont : ContinuousOn w (Ici t₀))
    (hw_ode : ∀ t ∈ Ici t₀, w t ≠ wStar →
      HasDerivWithinAt w (tvpnmDisturbedField Ω Ψ Υ μ ρ₁ ρ₂ u₁ u₂ u₃ D t (w t)) (Ici t) t) :
    AntitoneOn (fun t ↦ ‖w t - wStar‖) (Ici t₀) ∧
      ∀ t, ODE.fixedTimeSettlingBound t₀ ((2 : ℝ) ^ ((1 + ρ₁) / 2)) ((2 : ℝ) ^ ((1 + ρ₂) / 2))
          ((1 + ρ₁) / 2) ((1 + ρ₂) / 2)
          (fun s ↦ (1 - xiModulus μ ζ L) * u₁ s / lambdaModulus μ ζ L ^ (1 - ρ₁) - q)
          (fun s ↦ (1 - xiModulus μ ζ L) ^ ρ₂ * u₂ s - q) ≤ t →
        w t = wStar := by
  set Ξ := xiModulus μ ζ L
  set Λ := lambdaModulus μ ζ L
  set p₁ := (1 + ρ₁) / 2
  set p₂ := (1 + ρ₂) / 2
  let g₁ : ℝ → ℝ := fun s ↦ (1 - Ξ) * u₁ s / Λ ^ (1 - ρ₁) - q
  let g₂ : ℝ → ℝ := fun s ↦ (1 - Ξ) ^ ρ₂ * u₂ s - q
  have h1Ξ : 0 < 1 - Ξ := sub_pos.mpr (xiModulus_lt_one hμ hA3)
  have hΛ : 1 ≤ Λ := one_le_lambdaModulus hμ.le hA3
  have hΛpow : 1 ≤ Λ ^ (1 - ρ₁) := Real.one_le_rpow hΛ (sub_nonneg.mpr hρ₁₁.le)
  have hp₁ : p₁ < 1 := by dsimp only [p₁]; linarith
  have hp₂ : 1 < p₂ := by dsimp only [p₂]; linarith
  have hΘ₁ : (0 : ℝ) < 2 ^ p₁ := Real.rpow_pos_of_pos two_pos _
  have hΘ₂ : (0 : ℝ) < 2 ^ p₂ := Real.rpow_pos_of_pos two_pos _
  have hg₁_cont : ContinuousOn g₁ (Ici t₀) :=
    ((continuousOn_const.mul hu₁_cont).div_const _).sub continuousOn_const
  have hg₂_cont : ContinuousOn g₂ (Ici t₀) :=
    (continuousOn_const.mul hu₂_cont).sub continuousOn_const
  have hg₁_pos : ∀ s ∈ Ici t₀, 0 < g₁ s := fun s hs ↦ sub_pos.mpr (hdom₁ s hs)
  have hg₂_pos : ∀ s ∈ Ici t₀, 0 < g₂ s := fun s hs ↦ sub_pos.mpr (hdom₂ s hs)
  refine ODE.hilbert_fixedTime_convergence hΘ₁ hΘ₂ hp₁ hp₂ hg₁_cont hg₁_pos hg₂_cont hg₂_pos
    hI₂ hI₁ hw_cont hw_ode fun t ht hne ↦ ?_
  have hu₁_nn : 0 ≤ u₁ t := by
    have hgt : 0 < (1 - Ξ) * u₁ t / Λ ^ (1 - ρ₁) := lt_of_le_of_lt hq (hdom₁ t ht)
    have hden : 0 < Λ ^ (1 - ρ₁) := by positivity
    have hmul : 0 < (1 - Ξ) * u₁ t := (div_pos_iff_of_pos_right hden).mp hgt
    exact (pos_of_mul_pos_right hmul h1Ξ.le).le
  have hu₂_nn : 0 ≤ u₂ t := by
    have hgt : 0 < (1 - Ξ) ^ ρ₂ * u₂ t := lt_of_le_of_lt hq (hdom₂ t ht)
    exact (pos_of_mul_pos_right hgt (Real.rpow_pos_of_pos h1Ξ _).le).le
  have hinner_f := tvpnm_inner_le hΩ_cl hΩ_conv hΨ_bot hdom hΨ_conv hΨ_lsc hμ hζ hL hA1 hA2 hA3
    hwStar hρ₁₀ hρ₁₁.le hρ₂ hu₁_nn hu₂_nn (hu₃_nn t ht) hne
  change ⟪w t - wStar, tvpnmField Ω Ψ Υ μ ρ₁ ρ₂ u₁ u₂ u₃ t (w t)⟫ ≤
    -((2 : ℝ) ^ p₁ * (1 - Ξ)) * u₁ t * ((1 / 2 : ℝ) * ‖w t - wStar‖ ^ 2) ^ p₁ -
      ((2 : ℝ) ^ p₂ * (1 - Ξ) ^ ρ₂) * u₂ t * ((1 / 2 : ℝ) * ‖w t - wStar‖ ^ 2) ^ p₂ at hinner_f
  have hD_cs : ⟪w t - wStar, D (w t)⟫ ≤ q * ‖w t - wStar‖ ^ 2 := by
    calc ⟪w t - wStar, D (w t)⟫
        ≤ ‖w t - wStar‖ * ‖D (w t)‖ := real_inner_le_norm _ _
      _ ≤ ‖w t - wStar‖ * (q * ‖w t - wStar‖) :=
          mul_le_mul_of_nonneg_left (hD (w t)) (norm_nonneg _)
      _ = q * ‖w t - wStar‖ ^ 2 := by ring
  have hsplit : ⟪w t - wStar, tvpnmDisturbedField Ω Ψ Υ μ ρ₁ ρ₂ u₁ u₂ u₃ D t (w t)⟫ =
      ⟪w t - wStar, tvpnmField Ω Ψ Υ μ ρ₁ ρ₂ u₁ u₂ u₃ t (w t)⟫ + ⟪w t - wStar, D (w t)⟫ := by
    rw [tvpnmDisturbedField_def, inner_add_right]
  have hwt_pos : 0 < ‖w t - wStar‖ := norm_sub_pos_iff.mpr hne
  have hpow1_eq : (2 : ℝ) ^ p₁ * ((1 / 2 : ℝ) * ‖w t - wStar‖ ^ 2) ^ p₁ =
      ‖w t - wStar‖ ^ (1 + ρ₁) :=
    half_norm_sq_rpow hwt_pos ρ₁
  have hpow2_eq : (2 : ℝ) ^ p₂ * ((1 / 2 : ℝ) * ‖w t - wStar‖ ^ 2) ^ p₂ =
      ‖w t - wStar‖ ^ (1 + ρ₂) :=
    half_norm_sq_rpow hwt_pos ρ₂
  have hrew1 : -((2 : ℝ) ^ p₁ * (1 - Ξ)) * u₁ t * ((1 / 2 : ℝ) * ‖w t - wStar‖ ^ 2) ^ p₁ =
      -((1 - Ξ) * u₁ t * ‖w t - wStar‖ ^ (1 + ρ₁)) := by
    calc -((2 : ℝ) ^ p₁ * (1 - Ξ)) * u₁ t * ((1 / 2 : ℝ) * ‖w t - wStar‖ ^ 2) ^ p₁
        = -((1 - Ξ) * u₁ t * ((2 : ℝ) ^ p₁ * ((1 / 2 : ℝ) * ‖w t - wStar‖ ^ 2) ^ p₁)) := by ring
      _ = -((1 - Ξ) * u₁ t * ‖w t - wStar‖ ^ (1 + ρ₁)) := by rw [hpow1_eq]
  have hrew2 : ((2 : ℝ) ^ p₂ * (1 - Ξ) ^ ρ₂) * u₂ t * ((1 / 2 : ℝ) * ‖w t - wStar‖ ^ 2) ^ p₂ =
      (1 - Ξ) ^ ρ₂ * u₂ t * ‖w t - wStar‖ ^ (1 + ρ₂) := by
    calc ((2 : ℝ) ^ p₂ * (1 - Ξ) ^ ρ₂) * u₂ t * ((1 / 2 : ℝ) * ‖w t - wStar‖ ^ 2) ^ p₂
        = (1 - Ξ) ^ ρ₂ * u₂ t * ((2 : ℝ) ^ p₂ * ((1 / 2 : ℝ) * ‖w t - wStar‖ ^ 2) ^ p₂) := by
            ring
      _ = (1 - Ξ) ^ ρ₂ * u₂ t * ‖w t - wStar‖ ^ (1 + ρ₂) := by rw [hpow2_eq]
  have hgoal1 : -((2 : ℝ) ^ p₁) * g₁ t * ((1 / 2 : ℝ) * ‖w t - wStar‖ ^ 2) ^ p₁ =
      -(g₁ t * ‖w t - wStar‖ ^ (1 + ρ₁)) := by
    calc -((2 : ℝ) ^ p₁) * g₁ t * ((1 / 2 : ℝ) * ‖w t - wStar‖ ^ 2) ^ p₁
        = -(g₁ t * ((2 : ℝ) ^ p₁ * ((1 / 2 : ℝ) * ‖w t - wStar‖ ^ 2) ^ p₁)) := by ring
      _ = -(g₁ t * ‖w t - wStar‖ ^ (1 + ρ₁)) := by rw [hpow1_eq]
  have hgoal2 : (2 : ℝ) ^ p₂ * g₂ t * ((1 / 2 : ℝ) * ‖w t - wStar‖ ^ 2) ^ p₂ =
      g₂ t * ‖w t - wStar‖ ^ (1 + ρ₂) := by
    calc (2 : ℝ) ^ p₂ * g₂ t * ((1 / 2 : ℝ) * ‖w t - wStar‖ ^ 2) ^ p₂
        = g₂ t * ((2 : ℝ) ^ p₂ * ((1 / 2 : ℝ) * ‖w t - wStar‖ ^ 2) ^ p₂) := by ring
      _ = g₂ t * ‖w t - wStar‖ ^ (1 + ρ₂) := by rw [hpow2_eq]
  have hdiv_le : (1 - Ξ) * u₁ t / Λ ^ (1 - ρ₁) ≤ (1 - Ξ) * u₁ t :=
    div_le_self (mul_nonneg h1Ξ.le hu₁_nn) hΛpow
  have hle_pow : -(1 - Ξ) * u₁ t * ‖w t - wStar‖ ^ (1 + ρ₁) ≤
      -((1 - Ξ) * u₁ t / Λ ^ (1 - ρ₁)) * ‖w t - wStar‖ ^ (1 + ρ₁) := by
    have hmul := mul_le_mul_of_nonneg_right hdiv_le (Real.rpow_nonneg hwt_pos.le (1 + ρ₁))
    linarith
  have hbase : ⟪w t - wStar, tvpnmDisturbedField Ω Ψ Υ μ ρ₁ ρ₂ u₁ u₂ u₃ D t (w t)⟫ ≤
      -((1 - Ξ) * u₁ t / Λ ^ (1 - ρ₁)) * ‖w t - wStar‖ ^ (1 + ρ₁) -
        (1 - Ξ) ^ ρ₂ * u₂ t * ‖w t - wStar‖ ^ (1 + ρ₂) + q * ‖w t - wStar‖ ^ 2 := by
    rw [hrew1, hrew2] at hinner_f
    linarith
  have hcase_bound : -((1 - Ξ) * u₁ t / Λ ^ (1 - ρ₁)) * ‖w t - wStar‖ ^ (1 + ρ₁) -
      (1 - Ξ) ^ ρ₂ * u₂ t * ‖w t - wStar‖ ^ (1 + ρ₂) + q * ‖w t - wStar‖ ^ 2 ≤
      -g₁ t * ‖w t - wStar‖ ^ (1 + ρ₁) - g₂ t * ‖w t - wStar‖ ^ (1 + ρ₂) := by
    dsimp only [g₁, g₂]
    by_cases hnorm1 : ‖w t - wStar‖ ≤ 1
    · have hpow_le1 : ‖w t - wStar‖ ^ 2 ≤ ‖w t - wStar‖ ^ (1 + ρ₁) := by
        rw [← Real.rpow_two]
        exact Real.rpow_le_rpow_of_exponent_ge hwt_pos hnorm1 (by linarith)
      have hq1 : q * ‖w t - wStar‖ ^ 2 ≤ q * ‖w t - wStar‖ ^ (1 + ρ₁) :=
        mul_le_mul_of_nonneg_left hpow_le1 hq
      have hq2 : 0 ≤ q * ‖w t - wStar‖ ^ (1 + ρ₂) :=
        mul_nonneg hq (Real.rpow_nonneg (norm_nonneg _) _)
      linarith
    · push Not at hnorm1
      have hpow_le2 : ‖w t - wStar‖ ^ 2 ≤ ‖w t - wStar‖ ^ (1 + ρ₂) := by
        rw [← Real.rpow_two]
        exact Real.rpow_le_rpow_of_exponent_le hnorm1.le (by linarith)
      have hq2 : q * ‖w t - wStar‖ ^ 2 ≤ q * ‖w t - wStar‖ ^ (1 + ρ₂) :=
        mul_le_mul_of_nonneg_left hpow_le2 hq
      have hq1 : 0 ≤ q * ‖w t - wStar‖ ^ (1 + ρ₁) :=
        mul_nonneg hq (Real.rpow_nonneg (norm_nonneg _) _)
      linarith
  rw [hgoal1, hgoal2]
  linarith

end SpecialCaseAndRobustness

end Papers.arxiv_2605_00002
