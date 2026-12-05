module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nam Van Tran, "Third-Order Dynamical
   Systems for Generalized Inverse Mixed Variational Inequality Problems", arXiv:2602.11817 (v1),
   https://arxiv.org/abs/2602.11817. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_11817.Preliminaries

/-!
# Discrete-Time Third-Order Scheme for GIMVIPs

Formalization of Section 4 (discrete-time third-order scheme and linear convergence analysis) of
Nam Van Tran, *Third-Order Dynamical Systems for Generalized Inverse Mixed Variational Inequality
Problems* (`arXiv:2602.11817v1`). All results are proved under standard Lean axioms.

## Main declarations

* `discB2`, `discB1`, `discB0`, `discD1`, `discD0`, `discE0`, `IsDiscreteCoeffCond`,
  `discE0_pos`, `discD1_pos`, `discB2_pos`, `lt_three_of_isDiscreteCoeffCond`.
* `gammaBar`, `gammaUnder`, `lt_gammaBar_of_gimviC_pos`, `gimviC_pos_iff_gamma_between`,
  `gimviC_pos_iff_lt_gammaBar`, `not_gimviC_pos_of_lt_gammaBar_example`,
  `not_lt_printed_gammaBar_of_gimviC_pos`.
* `gimviC1_mul_gimviC_lt_one_ninth`, `xi_lt_one_of_isDiscreteCoeffCond`,
  `xi_lt_one_of_c1_c_lt`, `xi_lt_one_of_nontrivial`.
* `linear_convergence_discreteThirdOrderSol`, `linear_convergence_discreteTrajectory`.
* `exists_xi_of_small_a0_discrete`, `linear_convergence_of_small_a0_discrete`,
  `common_param_selection`.
* `discrete_intended_domain_witness`.

## Source correspondence

Read against `third-order_GIMVIPs_-_v3.tex` (Section 4,
lines 823–1067):

* Lines 825–849 (eqs. `(50)–(54)`, Assumption 2 `\label{a4.1}`):
  `discB2`, `discB1`, `discB0`, `discD1`, `discD0`, `discE0`, `IsDiscreteCoeffCond`, `discE0_pos`,
  `discD1_pos`, `discB2_pos`, `lt_three_of_isDiscreteCoeffCond`.
* Remark 4.1 (lines 851–857): `gammaBar`, `gammaUnder`, `lt_gammaBar_of_gimviC_pos`,
  `gimviC_pos_iff_gamma_between`, `gimviC_pos_iff_lt_gammaBar`,
  `not_gimviC_pos_of_lt_gammaBar_example`, `not_lt_printed_gammaBar_of_gimviC_pos`.
* Theorem 4.2 (`\label{dl4.2}`, lines 859–1016): `xi_lt_one_of_isDiscreteCoeffCond`,
  `xi_lt_one_of_nontrivial`, `linear_convergence_discreteThirdOrderSol`,
  `linear_convergence_discreteTrajectory`.
* Corollary 4.3 (`\label{hq4.3}`, lines 1026–1056): `exists_xi_of_small_a0_discrete`,
  `linear_convergence_of_small_a0_discrete`.
* Remark 4.4 (lines 1057–1067): `common_param_selection`.

## Formalization Notes

* Remark 4.1 (line 855) writes `c` instead of `ζ` and `β` instead of `β^2` in `\bar{\gamma}`, so
  its printed necessity bound `γ < (c + √(c^2 + β (2 λ - η^2 - 1))) / β` fails even when
  `2 λ - η^2 - 1 = 0` (`not_lt_printed_gammaBar_of_gimviC_pos`, on `EuclideanSpace ℝ (Fin 2)` under
  both `c = gimviC` and `cPaper`, with positive radicands). With the sharp `gammaBar` (`ζ`, `β^2`),
  necessity `0 < gimviC → γ < gammaBar` holds unconditionally (`lt_gammaBar_of_gimviC_pos`).
  Separately, for the converse (`gimviC_pos_iff_gamma_between`), whenever `2 λ - η^2 - 1 < 0`
  (which on nontrivial `H` holds unless `λ = η = 1`), `0 < gimviC` is a two-sided interval
  `gammaUnder < γ < gammaBar`, so `0 < γ < gammaBar` alone does not suffice
  (`not_gimviC_pos_of_lt_gammaBar_example`; cf. `gimviC_pos_iff_lt_gammaBar` for
  `0 ≤ 2 λ - η^2 - 1`).
* Theorem 4.2 (line 966, eq. `(62)` `\label{pt4.16}` in the proof) prints `\varepsilon^3` instead
  of `l^3` (corrected to `l^3` at line 978).
-/

@[expose] public section

namespace Papers.arxiv_2602_11817

open Filter Set Topology
open scoped InnerProductSpace

/-! ### Discrete Parameters, Coefficient Condition, and Sharp Stepsize Bounds -/

section DiscreteParams

/-- Discrete Lyapunov parameter `B₂ = c₁ a₁ / a₀ - 3`. -/
noncomputable def discB2 (c₁ a₀ a₁ : ℝ) : ℝ := c₁ * a₁ / a₀ - 3

/-- Definitional equality for `discB2`. -/
theorem discB2_def (c₁ a₀ a₁ : ℝ) : discB2 c₁ a₀ a₁ = c₁ * a₁ / a₀ - 3 := rfl

/-- Discrete Lyapunov parameter `B₁ = c₁ a₂ a₁ / a₀ - 2 a₂ - 3`. -/
noncomputable def discB1 (c₁ a₀ a₁ a₂ : ℝ) : ℝ := c₁ * a₂ * a₁ / a₀ - 2 * a₂ - 3

/-- Definitional equality for `discB1`. -/
theorem discB1_def (c₁ a₀ a₁ a₂ : ℝ) :
    discB1 c₁ a₀ a₁ a₂ = c₁ * a₂ * a₁ / a₀ - 2 * a₂ - 3 := rfl

/-- Discrete Lyapunov parameter `B₀ = c₁ a₁^2 / a₀ - 2 a₂ - a₁`. -/
noncomputable def discB0 (c₁ a₀ a₁ a₂ : ℝ) : ℝ := c₁ * a₁ ^ 2 / a₀ - 2 * a₂ - a₁

/-- Definitional equality for `discB0`. -/
theorem discB0_def (c₁ a₀ a₁ a₂ : ℝ) :
    discB0 c₁ a₀ a₁ a₂ = c₁ * a₁ ^ 2 / a₀ - 2 * a₂ - a₁ := rfl

/-- Discrete Lyapunov parameter `D₁ = (c₁ / a₀) (a₂ - 2 a₁) + 3`. -/
noncomputable def discD1 (c₁ a₀ a₁ a₂ : ℝ) : ℝ := c₁ / a₀ * (a₂ - 2 * a₁) + 3

/-- Definitional equality for `discD1`. -/
theorem discD1_def (c₁ a₀ a₁ a₂ : ℝ) :
    discD1 c₁ a₀ a₁ a₂ = c₁ / a₀ * (a₂ - 2 * a₁) + 3 := rfl

/-- Discrete Lyapunov parameter `D₀ = (c₁ / a₀) (a₂^2 - 2 a₁ - a₂ a₁) + a₂ + 3`. -/
noncomputable def discD0 (c₁ a₀ a₁ a₂ : ℝ) : ℝ :=
  c₁ / a₀ * (a₂ ^ 2 - 2 * a₁ - a₂ * a₁) + a₂ + 3

/-- Definitional equality for `discD0`. -/
theorem discD0_def (c₁ a₀ a₁ a₂ : ℝ) :
    discD0 c₁ a₀ a₁ a₂ = c₁ / a₀ * (a₂ ^ 2 - 2 * a₁ - a₂ * a₁) + a₂ + 3 := rfl

/-- Discrete Lyapunov parameter `E₀ = (c₁ / a₀) (1 - a₂ + a₁) - 1`. -/
noncomputable def discE0 (c₁ a₀ a₁ a₂ : ℝ) : ℝ := c₁ / a₀ * (1 - a₂ + a₁) - 1

/-- Definitional equality for `discE0`. -/
theorem discE0_def (c₁ a₀ a₁ a₂ : ℝ) :
    discE0 c₁ a₀ a₁ a₂ = c₁ / a₀ * (1 - a₂ + a₁) - 1 := rfl

/-- Supplementary coefficient condition for the discrete third-order GIMVI scheme. -/
def IsDiscreteCoeffCond (c₁ a₀ a₁ a₂ : ℝ) : Prop :=
  1 < c₁ / a₀ * (1 - a₂ + a₁) ∧ c₁ / a₀ * (2 * a₁ - a₂) < 3 ∧ 3 < c₁ * a₁ / a₀

/-- Definitional equality for `IsDiscreteCoeffCond`. -/
theorem isDiscreteCoeffCond_def (c₁ a₀ a₁ a₂ : ℝ) :
    IsDiscreteCoeffCond c₁ a₀ a₁ a₂ =
      (1 < c₁ / a₀ * (1 - a₂ + a₁) ∧ c₁ / a₀ * (2 * a₁ - a₂) < 3 ∧ 3 < c₁ * a₁ / a₀) := rfl

/-- Logical equivalence unfolding `IsDiscreteCoeffCond`. -/
@[simp, grind =] theorem isDiscreteCoeffCond_iff {c₁ a₀ a₁ a₂ : ℝ} :
    IsDiscreteCoeffCond c₁ a₀ a₁ a₂ ↔
      1 < c₁ / a₀ * (1 - a₂ + a₁) ∧ c₁ / a₀ * (2 * a₁ - a₂) < 3 ∧ 3 < c₁ * a₁ / a₀ :=
  Iff.rfl

/-- Positivity of `discE0` under `IsDiscreteCoeffCond`. -/
theorem discE0_pos {c₁ a₀ a₁ a₂ : ℝ} (hcond : IsDiscreteCoeffCond c₁ a₀ a₁ a₂) :
    0 < discE0 c₁ a₀ a₁ a₂ := by
  rw [discE0_def]; linarith [hcond.1]

/-- Positivity of `discD1` under `IsDiscreteCoeffCond`. -/
theorem discD1_pos {c₁ a₀ a₁ a₂ : ℝ} (hcond : IsDiscreteCoeffCond c₁ a₀ a₁ a₂) :
    0 < discD1 c₁ a₀ a₁ a₂ := by
  rw [discD1_def]
  have h2 := hcond.2.1
  have heq : c₁ / a₀ * (a₂ - 2 * a₁) + 3 = 3 - c₁ / a₀ * (2 * a₁ - a₂) := by ring
  linarith

/-- Positivity of `discB2` under `IsDiscreteCoeffCond`. -/
theorem discB2_pos {c₁ a₀ a₁ a₂ : ℝ} (hcond : IsDiscreteCoeffCond c₁ a₀ a₁ a₂) :
    0 < discB2 c₁ a₀ a₁ := by
  rw [discB2_def]; linarith [hcond.2.2]

/-- `IsDiscreteCoeffCond` with `0 < c₁` and `0 < a₀` forces `a₂ < 3`. -/
theorem lt_three_of_isDiscreteCoeffCond {c₁ a₀ a₁ a₂ : ℝ} (hc₁ : 0 < c₁) (ha₀ : 0 < a₀)
    (hcond : IsDiscreteCoeffCond c₁ a₀ a₁ a₂) : a₂ < 3 := by
  set K := c₁ / a₀
  have hKpos : 0 < K := div_pos hc₁ ha₀
  have h1 : 1 < K * (1 - a₂ + a₁) := hcond.1
  have h2 : K * (2 * a₁ - a₂) < 3 := hcond.2.1
  have h3 : 3 < K * a₁ := by
    have heq : K * a₁ = c₁ * a₁ / a₀ := by simp only [K]; ring
    linarith [hcond.2.2]
  have hKa₂ : 3 < K * a₂ := by
    have heq : K * a₂ = 2 * (K * a₁) - K * (2 * a₁ - a₂) := by ring
    linarith
  have hKa₂_sub : K * (a₂ - 2) < 1 := by
    have heq : K * (a₂ - 2) = K * (2 * a₁ - a₂) - 2 * (K * (1 - a₂ + a₁)) := by ring
    linarith
  have hK_gt_one : 1 < K := by
    have heq : 2 * K = K * a₂ - K * (a₂ - 2) := by ring
    linarith
  have hdiff : 0 < K * (3 - a₂) := by
    have heq : K * (3 - a₂) = (K - 1) + (1 - K * (a₂ - 2)) := by ring
    linarith
  have h3sub : 0 < 3 - a₂ := pos_of_mul_pos_right hdiff hKpos.le
  linarith

/-- Sharp upper stepsize threshold `\bar{\gamma}` ensuring `0 < gimviC lam η ζ β γ`. -/
noncomputable def gammaBar (lam η ζ β : ℝ) : ℝ :=
  (ζ + Real.sqrt (ζ ^ 2 + β ^ 2 * (2 * lam - η ^ 2 - 1))) / β ^ 2

/-- Definitional equality for `gammaBar`. -/
theorem gammaBar_def (lam η ζ β : ℝ) :
    gammaBar lam η ζ β = (ζ + Real.sqrt (ζ ^ 2 + β ^ 2 * (2 * lam - η ^ 2 - 1))) / β ^ 2 :=
  rfl

/-- Sharp lower stepsize threshold ensuring `0 < gimviC lam η ζ β γ` when
`2 * lam - η ^ 2 - 1 < 0`. -/
noncomputable def gammaUnder (lam η ζ β : ℝ) : ℝ :=
  (ζ - Real.sqrt (ζ ^ 2 + β ^ 2 * (2 * lam - η ^ 2 - 1))) / β ^ 2

/-- Definitional equality for `gammaUnder`. -/
theorem gammaUnder_def (lam η ζ β : ℝ) :
    gammaUnder lam η ζ β = (ζ - Real.sqrt (ζ ^ 2 + β ^ 2 * (2 * lam - η ^ 2 - 1))) / β ^ 2 :=
  rfl

/-- Necessary upper bound `γ < gammaBar lam η ζ β` whenever `0 < gimviC lam η ζ β γ` and
`0 < β`. -/
theorem lt_gammaBar_of_gimviC_pos {lam η ζ β γ : ℝ} (hβ : 0 < β)
    (hc : 0 < gimviC lam η ζ β γ) : γ < gammaBar lam η ζ β := by
  rw [gimviC_def] at hc
  set Δ := ζ ^ 2 + β ^ 2 * (2 * lam - η ^ 2 - 1)
  have hsq : (β ^ 2 * γ - ζ) ^ 2 < Δ := by
    have heq : Δ - (β ^ 2 * γ - ζ) ^ 2 =
        2 * β ^ 2 * (lam + γ * ζ - η ^ 2 / 2 - γ ^ 2 * β ^ 2 / 2 - 1 / 2) := by ring
    have hpos : 0 < 2 * β ^ 2 * (lam + γ * ζ - η ^ 2 / 2 - γ ^ 2 * β ^ 2 / 2 - 1 / 2) := by
      positivity
    linarith
  have hΔ : 0 < Δ := (sq_nonneg _).trans_lt hsq
  have hlt_sqrt : β ^ 2 * γ - ζ < Real.sqrt Δ := by
    have hlt_sq : (β ^ 2 * γ - ζ) ^ 2 < (Real.sqrt Δ) ^ 2 := by
      rwa [Real.sq_sqrt hΔ.le]
    nlinarith [Real.sqrt_nonneg Δ]
  rw [gammaBar_def, lt_div_iff₀ (sq_pos_of_pos hβ)]
  linarith

/-- Full two-sided quadratic characterization of `0 < gimviC lam η ζ β γ` for `0 < β`. -/
theorem gimviC_pos_iff_gamma_between {lam η ζ β γ : ℝ} (hβ : 0 < β) :
    0 < gimviC lam η ζ β γ ↔
      0 < ζ ^ 2 + β ^ 2 * (2 * lam - η ^ 2 - 1) ∧
        gammaUnder lam η ζ β < γ ∧ γ < gammaBar lam η ζ β := by
  set Δ := ζ ^ 2 + β ^ 2 * (2 * lam - η ^ 2 - 1)
  have hβ2 : 0 < β ^ 2 := sq_pos_of_pos hβ
  constructor
  · intro hc
    rw [gimviC_def] at hc
    have hsq : (β ^ 2 * γ - ζ) ^ 2 < Δ := by
      have heq : Δ - (β ^ 2 * γ - ζ) ^ 2 =
          2 * β ^ 2 * (lam + γ * ζ - η ^ 2 / 2 - γ ^ 2 * β ^ 2 / 2 - 1 / 2) := by ring
      have hpos : 0 < 2 * β ^ 2 * (lam + γ * ζ - η ^ 2 / 2 - γ ^ 2 * β ^ 2 / 2 - 1 / 2) := by
        positivity
      linarith
    have hΔ : 0 < Δ := (sq_nonneg _).trans_lt hsq
    have hlt_sq : (β ^ 2 * γ - ζ) ^ 2 < (Real.sqrt Δ) ^ 2 := by
      rwa [Real.sq_sqrt hΔ.le]
    have h1 : -(Real.sqrt Δ) < β ^ 2 * γ - ζ := by nlinarith [Real.sqrt_nonneg Δ]
    have h2 : β ^ 2 * γ - ζ < Real.sqrt Δ := by nlinarith [Real.sqrt_nonneg Δ]
    refine ⟨hΔ, ?_, ?_⟩
    · rw [gammaUnder_def, div_lt_iff₀ hβ2]; linarith
    · rw [gammaBar_def, lt_div_iff₀ hβ2]; linarith
  · rintro ⟨hΔ, hlo, hhi⟩
    rw [gammaUnder_def, div_lt_iff₀ hβ2] at hlo
    rw [gammaBar_def, lt_div_iff₀ hβ2] at hhi
    have hfact : 2 * β ^ 2 * gimviC lam η ζ β γ =
        (Real.sqrt Δ - (β ^ 2 * γ - ζ)) * (Real.sqrt Δ + (β ^ 2 * γ - ζ)) := by
      rw [gimviC_def]
      calc 2 * β ^ 2 * (lam + γ * ζ - η ^ 2 / 2 - γ ^ 2 * β ^ 2 / 2 - 1 / 2)
          = Δ - (β ^ 2 * γ - ζ) ^ 2 := by ring
        _ = (Real.sqrt Δ) ^ 2 - (β ^ 2 * γ - ζ) ^ 2 := by rw [Real.sq_sqrt hΔ.le]
        _ = (Real.sqrt Δ - (β ^ 2 * γ - ζ)) * (Real.sqrt Δ + (β ^ 2 * γ - ζ)) := by ring
    have hpos_prod : 0 < 2 * β ^ 2 * gimviC lam η ζ β γ := by
      rw [hfact]; exact mul_pos (by linarith) (by linarith)
    exact pos_of_mul_pos_right hpos_prod (by positivity)

/-- Sharp one-sided stepsize equivalence `0 < gimviC lam η ζ β γ ↔ γ < gammaBar lam η ζ β` for
`0 < β`, `0 < γ`, and `0 ≤ 2 * lam - η ^ 2 - 1`. -/
theorem gimviC_pos_iff_lt_gammaBar {lam η ζ β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    (hdisc : 0 ≤ 2 * lam - η ^ 2 - 1) :
    0 < gimviC lam η ζ β γ ↔ γ < gammaBar lam η ζ β := by
  refine ⟨lt_gammaBar_of_gimviC_pos hβ, fun hlt ↦ ?_⟩
  set Δ := ζ ^ 2 + β ^ 2 * (2 * lam - η ^ 2 - 1)
  have hβ2 : 0 < β ^ 2 := sq_pos_of_pos hβ
  have hΔ_ge : ζ ^ 2 ≤ Δ := by
    have : 0 ≤ β ^ 2 * (2 * lam - η ^ 2 - 1) := mul_nonneg hβ2.le hdisc
    linarith
  have hΔ_nn : 0 ≤ Δ := (sq_nonneg ζ).trans hΔ_ge
  have hsqrt_ge_abs : |ζ| ≤ Real.sqrt Δ := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hΔ_ge
  have hsqrt_ge_ζ : ζ ≤ Real.sqrt Δ := (le_abs_self ζ).trans hsqrt_ge_abs
  rw [gammaBar_def, lt_div_iff₀ hβ2] at hlt
  have hpos1 : 0 < ζ + Real.sqrt Δ - β ^ 2 * γ := by linarith
  have hpos2 : 0 < β ^ 2 * γ - ζ + Real.sqrt Δ := by
    have h1 : 0 < β ^ 2 * γ := mul_pos hβ2 hγ
    linarith
  have hfact : 2 * β ^ 2 * gimviC lam η ζ β γ =
      (ζ + Real.sqrt Δ - β ^ 2 * γ) * (β ^ 2 * γ - ζ + Real.sqrt Δ) := by
    rw [gimviC_def]
    calc 2 * β ^ 2 * (lam + γ * ζ - η ^ 2 / 2 - γ ^ 2 * β ^ 2 / 2 - 1 / 2)
        = Δ - (β ^ 2 * γ - ζ) ^ 2 := by ring
      _ = (Real.sqrt Δ) ^ 2 - (β ^ 2 * γ - ζ) ^ 2 := by rw [Real.sq_sqrt hΔ_nn]
      _ = (ζ + Real.sqrt Δ - β ^ 2 * γ) * (β ^ 2 * γ - ζ + Real.sqrt Δ) := by ring
  have hpos_prod : 0 < 2 * β ^ 2 * gimviC lam η ζ β γ := by
    rw [hfact]; exact mul_pos hpos1 hpos2
  exact pos_of_mul_pos_right hpos_prod (by positivity)

/-- Example illustrating that when `2 * lam - η ^ 2 - 1 < 0`, the lower bound `gammaUnder < γ`
in `gimviC_pos_iff_gamma_between` is needed for sufficiency of `0 < gimviC` (whereas necessity
`0 < gimviC → γ < gammaBar` holds unconditionally by `lt_gammaBar_of_gimviC_pos`). -/
theorem not_gimviC_pos_of_lt_gammaBar_example :
    let lam : ℝ := 1
    let η : ℝ := 3
    let ζ : ℝ := 6
    let β : ℝ := 2
    let γ : ℝ := 1 / 2
    lam ≤ η ∧ ζ ≤ η * β ∧ 0 < β ∧ 0 < γ ∧ 0 < gimviC lam η ζ β (3 / 2) ∧
      2 * lam - η ^ 2 - 1 < 0 ∧ γ < gammaBar lam η ζ β ∧ gimviC lam η ζ β γ < 0 := by
  intro lam η ζ β γ
  have hsqrt : Real.sqrt (ζ ^ 2 + β ^ 2 * (2 * lam - η ^ 2 - 1)) = 2 := by
    have heq : ζ ^ 2 + β ^ 2 * (2 * lam - η ^ 2 - 1) = 2 ^ 2 := by norm_num [lam, η, ζ, β]
    rw [heq, Real.sqrt_sq (by norm_num)]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, by norm_num, ?_, ?_⟩
  · rw [gimviC_def]; norm_num [lam, η, ζ, β]
  · rw [gammaBar_def, hsqrt]; norm_num [ζ, β, γ]
  · rw [gimviC_def]; norm_num [lam, η, ζ, β, γ]

/-- Counterexample on `EuclideanSpace ℝ (Fin 2)` refuting the printed upper stepsize bound
`γ < (c + Real.sqrt (c ^ 2 + β * (2 * lam - η ^ 2 - 1))) / β` under both `c = gimviC`
and the un-squared paper modulus `cPaper` (with strictly positive radicands), while satisfying
the sharp bound `γ < gammaBar`. -/
theorem not_lt_printed_gammaBar_of_gimviC_pos :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 0 = 0}
    let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := id
    let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ !₂[x 0 - (3 / 4 : ℝ) * x 1, (3 / 4 : ℝ) * x 0 + x 1]
    let h : EuclideanSpace ℝ (Fin 2) → EReal := fun x ↦ ((x 1 ^ 2 : ℝ) : EReal)
    let lam : ℝ := 1
    let η : ℝ := 1
    let ζ : ℝ := 1
    let β : ℝ := 5 / 4
    let γ : ℝ := 6 / 5
    let cSharp : ℝ := gimviC lam η ζ β γ
    let cPaper : ℝ := lam + γ * ζ - η ^ 2 / 2 - γ ^ 2 * β / 2 - 1 / 2
    Ω.Nonempty ∧ IsClosed Ω ∧ Convex ℝ Ω ∧ TauCeti.IsProper (constrainedCost Ω h) ∧
      Convex ℝ {p : EuclideanSpace ℝ (Fin 2) × ℝ | constrainedCost Ω h p.1 ≤ p.2} ∧
      LowerSemicontinuous (constrainedCost Ω h) ∧
      (∀ u v, ‖F u - F v‖ ≤ η * ‖u - v‖) ∧ IsStronglyMonotoneOperator lam F ∧
      (∀ u v, ‖g u - g v‖ ≤ β * ‖u - v‖) ∧ IsStronglyCoupledMonotone ζ F g ∧
      (∃! w', IsGimviSol Ω F g h w') ∧ IsGimviSol Ω F g h 0 ∧
      0 < γ ∧ 0 < cSharp ∧ 0 < cPaper ∧
      0 < cSharp ^ 2 + β * (2 * lam - η ^ 2 - 1) ∧
      0 < cPaper ^ 2 + β * (2 * lam - η ^ 2 - 1) ∧
      (cSharp + Real.sqrt (cSharp ^ 2 + β * (2 * lam - η ^ 2 - 1))) / β < γ ∧
      (cPaper + Real.sqrt (cPaper ^ 2 + β * (2 * lam - η ^ 2 - 1))) / β < γ ∧
      γ < gammaBar lam η ζ β := by
  intro Ω F g h lam η ζ β γ cSharp cPaper
  have hne : Ω.Nonempty := ⟨0, rfl⟩
  have hclosed : IsClosed Ω :=
    isClosed_eq (EuclideanSpace.proj (ι := Fin 2) 0).continuous continuous_const
  have hconvΩ : Convex ℝ Ω := fun x hx y hy a b _ _ _ ↦ by
    simp only [Ω, Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
    rw [hx, hy]; ring
  have hφ : TauCeti.IsProper (constrainedCost Ω h) :=
    isProper_constrainedCost_coe hne (fun x ↦ x 1 ^ 2)
  have hconv : Convex ℝ {p : EuclideanSpace ℝ (Fin 2) × ℝ | constrainedCost Ω h p.1 ≤ p.2} :=
    convex_epigraph_constrainedCost_coe ⟨hconvΩ, fun x _ y _ a b ha hb _ ↦ by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      nlinarith [mul_nonneg ha hb, sq_nonneg (x 1 - y 1)]⟩
  have hlsc : LowerSemicontinuous (constrainedCost Ω h) :=
    lowerSemicontinuous_constrainedCost_coe_of_continuousOn hclosed
      ((EuclideanSpace.proj (ι := Fin 2) 1).continuous.pow 2).continuousOn
  have hg_sub (u v : EuclideanSpace ℝ (Fin 2)) : g u - g v = g (u - v) := by
    ext i; fin_cases i <;> simp [g] <;> ring
  have hg_lip : ∀ u v, ‖g u - g v‖ ≤ β * ‖u - v‖ := fun u v ↦ by
    have hsq : ‖g u - g v‖ ^ 2 ≤ (β * ‖u - v‖) ^ 2 := by
      rw [hg_sub, mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
        Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [g, β, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact le_of_eq (by ring)
    have hβ_nn : 0 ≤ β := by norm_num [β]
    nlinarith [norm_nonneg (g u - g v), mul_nonneg hβ_nn (norm_nonneg (u - v))]
  have hcoupl : IsStronglyCoupledMonotone ζ F g := fun u v ↦ by
    rw [hg_sub, PiLp.inner_apply, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
      Fin.sum_univ_two]
    simp only [F, id_eq, g, ζ, Fin.isValue, PiLp.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]
    exact le_of_eq (by ring)
  have hsol_iff (w' : EuclideanSpace ℝ (Fin 2)) : IsGimviSol Ω F g h w' ↔ w' = 0 := by
    rw [isGimviSol_coe_iff]
    refine ⟨fun ⟨hw0, hvi⟩ ↦ ?_, fun h0 ↦ by
      subst h0; exact ⟨rfl, fun v _ ↦ by
        have hg0 : g 0 = 0 := by ext i; fin_cases i <;> simp [g]
        simp only [F, id_eq, hg0, inner_zero_left, PiLp.zero_apply, ne_eq,
          OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, zero_add]
        exact sq_nonneg (v 1)⟩⟩
    have hw0' : w' 0 = 0 := hw0
    have h0 := hvi 0 rfl
    rw [PiLp.inner_apply, Fin.sum_univ_two] at h0
    simp only [F, id_eq, g, hw0', mul_zero, zero_sub, add_zero, Fin.isValue,
      PiLp.zero_apply, PiLp.neg_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      RCLike.inner_apply, conj_trivial, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow] at h0
    have hw1 : w' 1 = 0 := by nlinarith
    ext i; fin_cases i <;> assumption
  have hcSharp_eq : cSharp = 3 / 40 := by
    dsimp only [cSharp]; rw [gimviC_def]; norm_num [lam, η, ζ, β, γ]
  have hcPaper_eq : cPaper = 3 / 10 := by
    dsimp only [cPaper]; norm_num [lam, η, ζ, β, γ]
  have hdisc0 : 2 * lam - η ^ 2 - 1 = 0 := by norm_num [lam, η]
  have hbar_eq : gammaBar lam η ζ β = 32 / 25 := by
    rw [gammaBar_def, hdisc0, mul_zero, add_zero, Real.sqrt_sq (by norm_num [ζ])]
    norm_num [ζ, β]
  refine ⟨hne, hclosed, hconvΩ, hφ, hconv, hlsc,
    fun _ _ ↦ by simp [F, η], fun _ _ ↦ by simp [F, lam], hg_lip, hcoupl,
    ⟨0, (hsol_iff 0).mpr rfl, fun y hy ↦ (hsol_iff y).mp hy⟩, (hsol_iff 0).mpr rfl,
    by norm_num [γ], by rw [hcSharp_eq]; norm_num, by rw [hcPaper_eq]; norm_num,
    by rw [hcSharp_eq, hdisc0]; norm_num, by rw [hcPaper_eq, hdisc0]; norm_num, ?_, ?_, ?_⟩
  · rw [hcSharp_eq, hdisc0, mul_zero, add_zero, Real.sqrt_sq (by norm_num)]
    norm_num [β, γ]
  · rw [hcPaper_eq, hdisc0, mul_zero, add_zero, Real.sqrt_sq (by norm_num)]
    norm_num [β, γ]
  · rw [hbar_eq]; norm_num [γ]

end DiscreteParams

/-! ### Key Contraction Parameter Bounds (`ξ < 1`) -/

section XiBounds

/-- On any nontrivial inner product space, `0 < gimviC` forces `0 < gimviC1` and
`gimviC1 * gimviC < 1 / 9`. -/
theorem gimviC1_mul_gimviC_lt_one_ninth {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [Nontrivial H] {F g : H → H} {lam η ζ β γ : ℝ}
    (hF_lip : ∀ w v : H, ‖F w - F v‖ ≤ η * ‖w - v‖)
    (hF_mon : IsStronglyMonotoneOperator lam F)
    (hg_lip : ∀ w v : H, ‖g w - g v‖ ≤ β * ‖w - v‖)
    (hcoupl : IsStronglyCoupledMonotone ζ F g)
    (hγ : 0 < γ) (hc : 0 < gimviC lam η ζ β γ) :
    0 < gimviC1 lam η ζ β γ ∧ gimviC1 lam η ζ β γ * gimviC lam η ζ β γ < 1 / 9 := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne H
  have hpos : 0 < ‖x - y‖ := norm_sub_pos_iff.mpr hxy
  have hη_nn : 0 ≤ η := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hF_lip x y)) hpos
  have hβ_nn : 0 ≤ β := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hg_lip x y)) hpos
  have hlam : lam ≤ η := le_of_isStronglyMonotoneOperator_of_norm_sub_le hF_mon hF_lip
  have hζ : ζ ≤ η * β := le_mul_of_isStronglyCoupledMonotone hF_lip hg_lip hcoupl
  have hL_pos : 0 < 2 * η + γ * β := by
    by_contra hle; push Not at hle
    have hη0 : η = 0 := by nlinarith
    have hlam0 : lam ≤ 0 := by linarith
    have hζ0 : ζ ≤ 0 := by nlinarith
    have hγζ0 : γ * ζ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hγ.le hζ0
    rw [gimviC_def, hη0] at hc
    nlinarith [sq_nonneg γ, sq_nonneg β]
  have hc_le : gimviC lam η ζ β γ ≤
      η + γ * (η * β) - η ^ 2 / 2 - (γ * β) ^ 2 / 2 - 1 / 2 := by
    rw [gimviC_def]
    nlinarith [mul_le_mul_of_nonneg_left hζ hγ.le]
  have hid : 2 * ((2 * η + γ * β) -
      3 * (η + γ * (η * β) - η ^ 2 / 2 - (γ * β) ^ 2 / 2 - 1 / 2)) =
      3 * (η - γ * β - 1 / 3) ^ 2 + 8 / 3 := by ring
  have h3c : 3 * gimviC lam η ζ β γ < 2 * η + γ * β := by
    linarith [sq_nonneg (η - γ * β - 1 / 3)]
  have hc1_pos : 0 < gimviC1 lam η ζ β γ := by
    rw [gimviC1_def]; exact div_pos hc (sq_pos_of_pos hL_pos)
  have hprod : gimviC1 lam η ζ β γ * gimviC lam η ζ β γ =
      (gimviC lam η ζ β γ / (2 * η + γ * β)) ^ 2 := by
    rw [gimviC1_def, div_pow]; ring
  have hfrac_pos : 0 < gimviC lam η ζ β γ / (2 * η + γ * β) := div_pos hc hL_pos
  have hfrac_lt : gimviC lam η ζ β γ / (2 * η + γ * β) < 1 / 3 := by
    rw [div_lt_div_iff₀ hL_pos (by norm_num : (0 : ℝ) < 3)]; linarith
  refine ⟨hc1_pos, ?_⟩
  rw [hprod, show (1 / 9 : ℝ) = (1 / 3) ^ 2 by norm_num]
  exact pow_lt_pow_left₀ hfrac_lt hfrac_pos.le (by decide)

/-- Under `IsDiscreteCoeffCond`, `3 * ξ < a₂` implies `ξ < 1`. -/
theorem xi_lt_one_of_isDiscreteCoeffCond {c₁ a₀ a₁ a₂ ξ : ℝ} (hc₁ : 0 < c₁) (ha₀ : 0 < a₀)
    (hcond : IsDiscreteCoeffCond c₁ a₀ a₁ a₂) (hξ_ub : 3 * ξ < a₂) : ξ < 1 := by
  have ha₂ := lt_three_of_isDiscreteCoeffCond hc₁ ha₀ hcond
  linarith

/-- Purely algebraic deduction that `ξ < 1` whenever `0 < c`, `0 < c₁`, `c₁ * c < 1 / 9`,
`0 < a₀`, `0 < ξ`, and the discrete rate inequalities hold (without assuming
`IsDiscreteCoeffCond`). -/
theorem xi_lt_one_of_c1_c_lt {c c₁ a₀ a₁ a₂ ξ : ℝ} (hc : 0 < c) (hc₁ : 0 < c₁)
    (hc1c : c₁ * c < 1 / 9) (ha₀ : 0 < a₀) (hξ : 0 < ξ)
    (h47 : 0 ≤ -ξ ^ 3 + a₂ * ξ ^ 2 - a₁ * ξ + c₁ * c ^ 2 * a₀)
    (h48 : 0 ≤ discB2 c₁ a₀ a₁ * ξ ^ 2 - discB1 c₁ a₀ a₁ a₂ * ξ + discB0 c₁ a₀ a₁ a₂)
    (h49 : 0 ≤ 3 * ξ ^ 2 - 2 * a₂ * ξ + a₁)
    (h412 : 3 * ξ < a₂) : ξ < 1 := by
  have ha₁_pos : 0 < a₁ := by nlinarith
  have hpoly_pos : 0 < 3 * ξ ^ 2 - (2 * a₂ + 3) * ξ + 2 * a₂ + a₁ := by
    have heq : 3 * ξ ^ 2 - (2 * a₂ + 3) * ξ + 2 * a₂ + a₁ =
        (3 * ξ ^ 2 - 2 * a₂ * ξ + a₁) + (2 * a₂ - 3 * ξ) := by ring
    linarith
  have h48_rw : discB2 c₁ a₀ a₁ * ξ ^ 2 - discB1 c₁ a₀ a₁ a₂ * ξ + discB0 c₁ a₀ a₁ a₂ =
      (c₁ * a₁ / a₀) * (ξ ^ 2 - a₂ * ξ + a₁) -
        (3 * ξ ^ 2 - (2 * a₂ + 3) * ξ + 2 * a₂ + a₁) := by
    rw [discB2_def, discB1_def, discB0_def]; ring
  have hquad_pos : 0 < ξ ^ 2 - a₂ * ξ + a₁ := by
    have hmul_pos : 0 < (c₁ * a₁ / a₀) * (ξ ^ 2 - a₂ * ξ + a₁) := by linarith
    exact pos_of_mul_pos_right hmul_pos (div_pos (mul_pos hc₁ ha₁_pos) ha₀).le
  by_contra hge; push Not at hge
  have hrhs_ge : a₁ ≤ ξ * (3 * ξ ^ 2 - (2 * a₂ + 3) * ξ + 2 * a₂ + a₁) := by
    have heq : ξ * (3 * ξ ^ 2 - (2 * a₂ + 3) * ξ + 2 * a₂ + a₁) - a₁ =
        (ξ - 1) * (3 * ξ ^ 2 - 2 * a₂ * ξ + a₁) := by ring
    linarith [mul_nonneg (sub_nonneg.mpr hge) h49]
  have h1 : ξ * (ξ ^ 2 - a₂ * ξ + a₁) ≤ c₁ * c ^ 2 * a₀ := by linarith
  have h2 : 3 * ξ ^ 2 - (2 * a₂ + 3) * ξ + 2 * a₂ + a₁ ≤
      (c₁ * a₁ / a₀) * (ξ ^ 2 - a₂ * ξ + a₁) := by linarith
  have hmul := mul_le_mul h1 h2 hpoly_pos.le (mul_pos (mul_pos hc₁ (sq_pos_of_pos hc)) ha₀).le
  have hlhs_eq : (ξ * (ξ ^ 2 - a₂ * ξ + a₁)) *
      (3 * ξ ^ 2 - (2 * a₂ + 3) * ξ + 2 * a₂ + a₁) =
      (ξ * (3 * ξ ^ 2 - (2 * a₂ + 3) * ξ + 2 * a₂ + a₁)) * (ξ ^ 2 - a₂ * ξ + a₁) := by ring
  have hrhs_eq : (c₁ * c ^ 2 * a₀) * ((c₁ * a₁ / a₀) * (ξ ^ 2 - a₂ * ξ + a₁)) =
      (c₁ ^ 2 * c ^ 2) * (a₁ * (ξ ^ 2 - a₂ * ξ + a₁)) := by field_simp [ha₀.ne']
  rw [hlhs_eq, hrhs_eq] at hmul
  have hle_a1 : a₁ * (ξ ^ 2 - a₂ * ξ + a₁) ≤
      (c₁ ^ 2 * c ^ 2) * (a₁ * (ξ ^ 2 - a₂ * ξ + a₁)) := by
    nlinarith [mul_le_mul_of_nonneg_right hrhs_ge hquad_pos.le]
  have hsq_ge : 1 ≤ c₁ ^ 2 * c ^ 2 := by
    nlinarith [mul_pos ha₁_pos hquad_pos]
  have hsq_lt : c₁ ^ 2 * c ^ 2 < (1 / 9 : ℝ) ^ 2 := by
    have : c₁ ^ 2 * c ^ 2 = (c₁ * c) ^ 2 := by ring
    rw [this]
    exact pow_lt_pow_left₀ hc1c (mul_pos hc₁ hc).le (by decide)
  linarith

/-- Even without `IsDiscreteCoeffCond`, on any `[Nontrivial H]` under the operator Lipschitz,
strong monotonicity, coupled monotonicity, and `0 < gimviC` assumptions, `0 < ξ`, `0 < a₀`, and
the four key discrete rate inequalities force `ξ < 1`. -/
theorem xi_lt_one_of_nontrivial {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [Nontrivial H] {F g : H → H} {lam η ζ β γ a₀ a₁ a₂ ξ : ℝ}
    (hF_lip : ∀ w v : H, ‖F w - F v‖ ≤ η * ‖w - v‖)
    (hF_mon : IsStronglyMonotoneOperator lam F)
    (hg_lip : ∀ w v : H, ‖g w - g v‖ ≤ β * ‖w - v‖)
    (hcoupl : IsStronglyCoupledMonotone ζ F g)
    (hγ : 0 < γ) (hc : 0 < gimviC lam η ζ β γ) (ha₀ : 0 < a₀) (hξ : 0 < ξ)
    (h47 : 0 ≤ -ξ ^ 3 + a₂ * ξ ^ 2 - a₁ * ξ + gimviC1 lam η ζ β γ * gimviC lam η ζ β γ ^ 2 * a₀)
    (h48 : 0 ≤ discB2 (gimviC1 lam η ζ β γ) a₀ a₁ * ξ ^ 2 -
      discB1 (gimviC1 lam η ζ β γ) a₀ a₁ a₂ * ξ + discB0 (gimviC1 lam η ζ β γ) a₀ a₁ a₂)
    (h49 : 0 ≤ 3 * ξ ^ 2 - 2 * a₂ * ξ + a₁) (h412 : 3 * ξ < a₂) : ξ < 1 := by
  obtain ⟨hc1_pos, hc1c⟩ :=
    gimviC1_mul_gimviC_lt_one_ninth hF_lip hF_mon hg_lip hcoupl hγ hc
  exact xi_lt_one_of_c1_c_lt hc hc1_pos hc1c ha₀ hξ h47 h48 h49 h412

end XiBounds

/-! ### Global Linear Convergence of the Discrete Scheme -/

section LinearConvergence

section FwdDiffIdentities

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

omit [InnerProductSpace ℝ H] in
private lemma fwdDiff_sub_const_one (w : ℕ → H) (z : H) :
    fwdDiff 1 (fun k ↦ w k - z) = fwdDiff 1 w := by
  ext k; simp only [fwdDiff_one_apply]; abel

private lemma fwdDiff_norm_sq_relations (w : ℕ → H) (wStar : H) (k : ℕ) :
    let x : ℕ → ℝ := fun j ↦ ‖w j - wStar‖ ^ 2
    let y : ℕ → ℕ → ℝ := fun p j ↦ ‖fwdDiff p w j‖ ^ 2
    2 * ⟪fwdDiff 1 w k, w k - wStar⟫_ℝ = fwdDiff 1 x k - y 1 k ∧
      2 * ⟪fwdDiff 2 w k, fwdDiff 1 w k⟫_ℝ = fwdDiff 1 (y 1) k - y 2 k ∧
      2 * ⟪fwdDiff 3 w k, fwdDiff 2 w k⟫_ℝ = fwdDiff 1 (y 2) k - y 3 k ∧
      2 * ⟪fwdDiff 3 w k, fwdDiff 1 w k⟫_ℝ =
        fwdDiff 2 (y 1) k - 2 * fwdDiff 1 (y 2) k - 2 * y 2 k + y 3 k ∧
      2 * ⟪fwdDiff 2 w k, w k - wStar⟫_ℝ =
        fwdDiff 2 x k - 2 * fwdDiff 1 (y 1) k - 2 * y 1 k + y 2 k ∧
      2 * ⟪fwdDiff 3 w k, w k - wStar⟫_ℝ =
        fwdDiff 3 x k - 3 * fwdDiff 2 (y 1) k - 3 * fwdDiff 1 (y 1) k +
          3 * fwdDiff 1 (y 2) k + 3 * y 2 k - y 3 k := by
  intro x y
  have hx1 : ∀ j, fwdDiff 1 x j = y 1 j + 2 * ⟪fwdDiff 1 w j, w j - wStar⟫_ℝ := fun j ↦ by
    have h := fwdDiff_one_norm_sq (fun i ↦ w i - wStar) j
    rwa [fwdDiff_sub_const_one] at h
  have hy1 : ∀ j, fwdDiff 1 (y 1) j = y 2 j + 2 * ⟪fwdDiff 2 w j, fwdDiff 1 w j⟫_ℝ := fun j ↦
    fwdDiff_one_norm_sq (fwdDiff 1 w) j
  have hy2 : ∀ j, fwdDiff 1 (y 2) j = y 3 j + 2 * ⟪fwdDiff 3 w j, fwdDiff 2 w j⟫_ℝ := fun j ↦
    fwdDiff_one_norm_sq (fwdDiff 2 w) j
  have hc1 : 2 * ⟪fwdDiff 1 w k, w k - wStar⟫_ℝ = fwdDiff 1 x k - y 1 k := by linarith [hx1 k]
  have hc2 : 2 * ⟪fwdDiff 2 w k, fwdDiff 1 w k⟫_ℝ = fwdDiff 1 (y 1) k - y 2 k := by
    linarith [hy1 k]
  have hc3 : 2 * ⟪fwdDiff 3 w k, fwdDiff 2 w k⟫_ℝ = fwdDiff 1 (y 2) k - y 3 k := by
    linarith [hy2 k]
  have hinner21 : 2 * ⟪fwdDiff 3 w k, fwdDiff 1 w k⟫_ℝ =
      fwdDiff 2 (y 1) k - 2 * fwdDiff 1 (y 2) k - 2 * y 2 k + y 3 k := by
    have hf := fwdDiff_one_inner (fwdDiff 2 w) (fwdDiff 1 w) k
    have heq : fwdDiff 1 (fun j ↦ ⟪fwdDiff 2 w j, fwdDiff 1 w j⟫_ℝ) k =
        (fwdDiff 2 (y 1) k - fwdDiff 1 (y 2) k) / 2 := by
      have h2y1 : fwdDiff 2 (y 1) k = fwdDiff 1 (y 1) (k + 1) - fwdDiff 1 (y 1) k := rfl
      have h1y2 : fwdDiff 1 (y 2) k = y 2 (k + 1) - y 2 k := rfl
      have h1in : fwdDiff 1 (fun j ↦ ⟪fwdDiff 2 w j, fwdDiff 1 w j⟫_ℝ) k =
          ⟪fwdDiff 2 w (k + 1), fwdDiff 1 w (k + 1)⟫_ℝ - ⟪fwdDiff 2 w k, fwdDiff 1 w k⟫_ℝ := rfl
      linarith [hy1 k, hy1 (k + 1)]
    have hyy : ⟪fwdDiff 2 w k, fwdDiff 2 w k⟫_ℝ = y 2 k := real_inner_self_eq_norm_sq _
    change fwdDiff 1 (fun j ↦ ⟪fwdDiff 2 w j, fwdDiff 1 w j⟫_ℝ) k =
      ⟪fwdDiff 3 w k, fwdDiff 2 w k⟫_ℝ + ⟪fwdDiff 3 w k, fwdDiff 1 w k⟫_ℝ +
        ⟪fwdDiff 2 w k, fwdDiff 2 w k⟫_ℝ at hf
    linarith
  have hinner20 : ∀ j, 2 * ⟪fwdDiff 2 w j, w j - wStar⟫_ℝ =
      fwdDiff 2 x j - 2 * fwdDiff 1 (y 1) j - 2 * y 1 j + y 2 j := fun j ↦ by
    have hf := fwdDiff_one_inner (fwdDiff 1 w) (fun i ↦ w i - wStar) j
    rw [fwdDiff_sub_const_one] at hf
    have heq : fwdDiff 1 (fun i ↦ ⟪fwdDiff 1 w i, w i - wStar⟫_ℝ) j =
        (fwdDiff 2 x j - fwdDiff 1 (y 1) j) / 2 := by
      have h2x : fwdDiff 2 x j = fwdDiff 1 x (j + 1) - fwdDiff 1 x j := rfl
      have h1y1 : fwdDiff 1 (y 1) j = y 1 (j + 1) - y 1 j := rfl
      have h1in : fwdDiff 1 (fun i ↦ ⟪fwdDiff 1 w i, w i - wStar⟫_ℝ) j =
          ⟪fwdDiff 1 w (j + 1), w (j + 1) - wStar⟫_ℝ - ⟪fwdDiff 1 w j, w j - wStar⟫_ℝ := rfl
      linarith [hx1 j, hx1 (j + 1)]
    have hyy : ⟪fwdDiff 1 w j, fwdDiff 1 w j⟫_ℝ = y 1 j := real_inner_self_eq_norm_sq _
    have hc2j : 2 * ⟪fwdDiff 2 w j, fwdDiff 1 w j⟫_ℝ = fwdDiff 1 (y 1) j - y 2 j := by
      linarith [hy1 j]
    change fwdDiff 1 (fun i ↦ ⟪fwdDiff 1 w i, w i - wStar⟫_ℝ) j =
      ⟪fwdDiff 2 w j, fwdDiff 1 w j⟫_ℝ + ⟪fwdDiff 2 w j, w j - wStar⟫_ℝ +
        ⟪fwdDiff 1 w j, fwdDiff 1 w j⟫_ℝ at hf
    linarith
  have hinner30 : 2 * ⟪fwdDiff 3 w k, w k - wStar⟫_ℝ =
      fwdDiff 3 x k - 3 * fwdDiff 2 (y 1) k - 3 * fwdDiff 1 (y 1) k +
        3 * fwdDiff 1 (y 2) k + 3 * y 2 k - y 3 k := by
    have hf := fwdDiff_one_inner (fwdDiff 2 w) (fun j ↦ w j - wStar) k
    rw [fwdDiff_sub_const_one] at hf
    have hdiff20 : fwdDiff 1 (fun j ↦ ⟪fwdDiff 2 w j, w j - wStar⟫_ℝ) k =
        (fwdDiff 3 x k - 2 * fwdDiff 2 (y 1) k - 2 * fwdDiff 1 (y 1) k +
          fwdDiff 1 (y 2) k) / 2 := by
      have h3x : fwdDiff 3 x k = fwdDiff 2 x (k + 1) - fwdDiff 2 x k := rfl
      have h2y1 : fwdDiff 2 (y 1) k = fwdDiff 1 (y 1) (k + 1) - fwdDiff 1 (y 1) k := rfl
      have h1y1 : fwdDiff 1 (y 1) k = y 1 (k + 1) - y 1 k := rfl
      have h1y2 : fwdDiff 1 (y 2) k = y 2 (k + 1) - y 2 k := rfl
      have h1in : fwdDiff 1 (fun j ↦ ⟪fwdDiff 2 w j, w j - wStar⟫_ℝ) k =
          ⟪fwdDiff 2 w (k + 1), w (k + 1) - wStar⟫_ℝ - ⟪fwdDiff 2 w k, w k - wStar⟫_ℝ := rfl
      linarith [hinner20 k, hinner20 (k + 1)]
    have hyy : ⟪fwdDiff 2 w k, fwdDiff 1 w k⟫_ℝ = (fwdDiff 1 (y 1) k - y 2 k) / 2 := by linarith
    change fwdDiff 1 (fun j ↦ ⟪fwdDiff 2 w j, w j - wStar⟫_ℝ) k =
      ⟪fwdDiff 3 w k, fwdDiff 1 w k⟫_ℝ + ⟪fwdDiff 3 w k, w k - wStar⟫_ℝ +
        ⟪fwdDiff 2 w k, fwdDiff 1 w k⟫_ℝ at hf
    linarith
  exact ⟨hc1, hc2, hc3, hinner21, hinner20 k, hinner30⟩

private lemma norm_sq_discrete_combo (w : ℕ → H) (a₁ a₂ : ℝ) (k : ℕ) :
    let y : ℕ → ℕ → ℝ := fun p j ↦ ‖fwdDiff p w j‖ ^ 2
    ‖fwdDiff 3 w k + a₂ • fwdDiff 2 w k + a₁ • fwdDiff 1 w k‖ ^ 2 =
      a₁ * fwdDiff 2 (y 1) k + a₂ * a₁ * fwdDiff 1 (y 1) k + a₁ ^ 2 * y 1 k +
        (a₂ - 2 * a₁) * fwdDiff 1 (y 2) k +
        (a₂ ^ 2 - 2 * a₁ - a₂ * a₁) * y 2 k + (1 - a₂ + a₁) * y 3 k := by
  intro y
  obtain ⟨_, hc2, hc3, hinner21, _, _⟩ := fwdDiff_norm_sq_relations w 0 k
  set z₁ := fwdDiff 1 w k
  set z₂ := fwdDiff 2 w k
  set z₃ := fwdDiff 3 w k
  have hnorm : ‖z₃ + a₂ • z₂ + a₁ • z₁‖ ^ 2 =
      ‖z₃‖ ^ 2 + a₂ ^ 2 * ‖z₂‖ ^ 2 + a₁ ^ 2 * ‖z₁‖ ^ 2 +
        a₂ * (2 * ⟪z₃, z₂⟫_ℝ) + a₁ * (2 * ⟪z₃, z₁⟫_ℝ) +
        (a₁ * a₂) * (2 * ⟪z₂, z₁⟫_ℝ) := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      conj_trivial, real_inner_self_eq_norm_sq, real_inner_comm z₂ z₃, real_inner_comm z₁ z₃,
      real_inner_comm z₁ z₂]
    ring
  rw [hnorm, hc2, hc3, hinner21]
  change y 3 k + a₂ ^ 2 * y 2 k + a₁ ^ 2 * y 1 k +
      a₂ * (fwdDiff 1 (y 2) k - y 3 k) +
      a₁ * (fwdDiff 2 (y 1) k - 2 * fwdDiff 1 (y 2) k - 2 * y 2 k + y 3 k) +
      a₁ * a₂ * (fwdDiff 1 (y 1) k - y 2 k) = _
  ring

private lemma discrete_lyapunov_step_ineq [CompleteSpace H] {Ω : Set H} {F g : H → H}
    {h : H → EReal} (hφ : TauCeti.IsProper (constrainedCost Ω h))
    (hconv : Convex ℝ {p : H × ℝ | constrainedCost Ω h p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous (constrainedCost Ω h))
    {lam η ζ β γ a₀ a₁ a₂ : ℝ}
    (hF_lip : ∀ w v : H, ‖F w - F v‖ ≤ η * ‖w - v‖)
    (hF_mon : IsStronglyMonotoneOperator lam F)
    (hg_lip : ∀ w v : H, ‖g w - g v‖ ≤ β * ‖w - v‖)
    (hcoupl : IsStronglyCoupledMonotone ζ F g)
    (hγ : 0 < γ) (hc : 0 < gimviC lam η ζ β γ)
    {wStar : H} (hwStar : IsGimviSol Ω F g h wStar)
    (ha₀ : 0 < a₀) (ha₁ : 0 < a₁)
    (hcond : IsDiscreteCoeffCond (gimviC1 lam η ζ β γ) a₀ a₁ a₂)
    {w : ℕ → H} (hw : IsDiscreteThirdOrderSol Ω F g h γ a₀ a₁ a₂ w) (k : ℕ) :
    let c := gimviC lam η ζ β γ
    let c₁ := gimviC1 lam η ζ β γ
    let x : ℕ → ℝ := fun j ↦ ‖w j - wStar‖ ^ 2
    let y : ℕ → ℕ → ℝ := fun p j ↦ ‖fwdDiff p w j‖ ^ 2
    fwdDiff 3 x k + a₂ * fwdDiff 2 x k + a₁ * fwdDiff 1 x k + c₁ * c ^ 2 * a₀ * x k +
      discB2 c₁ a₀ a₁ * fwdDiff 2 (y 1) k + discB1 c₁ a₀ a₁ a₂ * fwdDiff 1 (y 1) k +
      discB0 c₁ a₀ a₁ a₂ * y 1 k + discD1 c₁ a₀ a₁ a₂ * fwdDiff 1 (y 2) k +
      discD0 c₁ a₀ a₁ a₂ * y 2 k ≤ 0 := by
  intro c c₁ x y
  have hc₁_pos : 0 < c₁ := by
    by_contra hle; push Not at hle
    have hmul : c₁ * a₁ / a₀ ≤ 0 := div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg hle ha₁.le) ha₀.le
    linarith [hcond.2.2]
  have hE₀ : 0 < discE0 c₁ a₀ a₁ a₂ := discE0_pos hcond
  have hy3_nn : 0 ≤ y 3 k := sq_nonneg _
  obtain ⟨hc1, _, _, _, hinner20, hinner30⟩ := fwdDiff_norm_sq_relations w wStar k
  have hsol_k := hw k
  have hcombo : fwdDiff 3 w k + a₂ • fwdDiff 2 w k + a₁ • fwdDiff 1 w k =
      -a₀ • gimviResidual Ω F g h γ (w k) := by
    rw [← sub_eq_zero]
    rw [show fwdDiff 3 w k + a₂ • fwdDiff 2 w k + a₁ • fwdDiff 1 w k -
        (-a₀ • gimviResidual Ω F g h γ (w k)) =
        fwdDiff 3 w k + a₂ • fwdDiff 2 w k + a₁ • fwdDiff 1 w k +
        a₀ • gimviResidual Ω F g h γ (w k) by module]
    exact hsol_k
  have hinner_id : 2 * ⟪fwdDiff 3 w k + a₂ • fwdDiff 2 w k + a₁ • fwdDiff 1 w k,
      w k - wStar⟫_ℝ = -2 * a₀ * ⟪gimviResidual Ω F g h γ (w k), w k - wStar⟫_ℝ := by
    rw [hcombo, neg_smul, inner_neg_left, inner_smul_left, conj_trivial]; ring
  have hinner_lhs : 2 * ⟪fwdDiff 3 w k + a₂ • fwdDiff 2 w k + a₁ • fwdDiff 1 w k,
      w k - wStar⟫_ℝ =
      fwdDiff 3 x k + a₂ * fwdDiff 2 x k + a₁ * fwdDiff 1 x k -
        3 * fwdDiff 2 (y 1) k - (2 * a₂ + 3) * fwdDiff 1 (y 1) k -
        (2 * a₂ + a₁) * y 1 k + 3 * fwdDiff 1 (y 2) k + (a₂ + 3) * y 2 k - y 3 k := by
    simp only [inner_add_left, inner_smul_left, conj_trivial]
    rw [show 2 * (⟪fwdDiff 3 w k, w k - wStar⟫_ℝ +
          a₂ * ⟪fwdDiff 2 w k, w k - wStar⟫_ℝ + a₁ * ⟪fwdDiff 1 w k, w k - wStar⟫_ℝ) =
        2 * ⟪fwdDiff 3 w k, w k - wStar⟫_ℝ + a₂ * (2 * ⟪fwdDiff 2 w k, w k - wStar⟫_ℝ) +
          a₁ * (2 * ⟪fwdDiff 1 w k, w k - wStar⟫_ℝ) by ring,
      hinner30, hinner20, hc1]
    ring
  obtain ⟨hcoco, hnorm_ge, _⟩ :=
    gimviResidual_estimates hφ hconv hlsc hF_lip hF_mon hg_lip hcoupl hγ hc hwStar (w k)
  have hc_sq : c ^ 2 * x k ≤ ‖gimviResidual Ω F g h γ (w k)‖ ^ 2 := by
    have := pow_le_pow_left₀ (mul_nonneg hc.le (norm_nonneg (w k - wStar))) hnorm_ge 2
    simpa only [mul_pow, x] using this
  have hres_norm : ‖fwdDiff 3 w k + a₂ • fwdDiff 2 w k + a₁ • fwdDiff 1 w k‖ ^ 2 =
      a₀ ^ 2 * ‖gimviResidual Ω F g h γ (w k)‖ ^ 2 := by
    rw [hcombo, neg_smul, norm_neg, norm_smul, Real.norm_of_nonneg ha₀.le, mul_pow]
  have hinner_bound :
      c₁ * c ^ 2 * a₀ * x k +
          (c₁ / a₀) * ‖fwdDiff 3 w k + a₂ • fwdDiff 2 w k + a₁ • fwdDiff 1 w k‖ ^ 2 ≤
        2 * a₀ * ⟪gimviResidual Ω F g h γ (w k), w k - wStar⟫_ℝ := by
    rw [hres_norm, show (c₁ / a₀) * (a₀ ^ 2 * ‖gimviResidual Ω F g h γ (w k)‖ ^ 2) =
        a₀ * (c₁ * ‖gimviResidual Ω F g h γ (w k)‖ ^ 2) by field_simp [ha₀.ne']]
    rw [real_inner_comm] at hcoco
    have h1 := mul_le_mul_of_nonneg_left hc_sq (mul_nonneg ha₀.le hc₁_pos.le)
    have h2 : a₀ * (c₁ * c ^ 2 * x k) ≤ a₀ * (c₁ * ‖gimviResidual Ω F g h γ (w k)‖ ^ 2) := by
      nlinarith
    have h3 : 2 * a₀ * (c₁ * ‖gimviResidual Ω F g h γ (w k)‖ ^ 2) ≤
        2 * a₀ * ⟪gimviResidual Ω F g h γ (w k), w k - wStar⟫_ℝ :=
      mul_le_mul_of_nonneg_left hcoco (by positivity)
    linarith
  have hcomb_eq := norm_sq_discrete_combo w a₁ a₂ k
  change ‖fwdDiff 3 w k + a₂ • fwdDiff 2 w k + a₁ • fwdDiff 1 w k‖ ^ 2 =
    a₁ * fwdDiff 2 (y 1) k + a₂ * a₁ * fwdDiff 1 (y 1) k + a₁ ^ 2 * y 1 k +
      (a₂ - 2 * a₁) * fwdDiff 1 (y 2) k +
      (a₂ ^ 2 - 2 * a₁ - a₂ * a₁) * y 2 k + (1 - a₂ + a₁) * y 3 k at hcomb_eq
  have hfull : fwdDiff 3 x k + a₂ * fwdDiff 2 x k + a₁ * fwdDiff 1 x k + c₁ * c ^ 2 * a₀ * x k +
      discB2 c₁ a₀ a₁ * fwdDiff 2 (y 1) k + discB1 c₁ a₀ a₁ a₂ * fwdDiff 1 (y 1) k +
      discB0 c₁ a₀ a₁ a₂ * y 1 k + discD1 c₁ a₀ a₁ a₂ * fwdDiff 1 (y 2) k +
      discD0 c₁ a₀ a₁ a₂ * y 2 k + discE0 c₁ a₀ a₁ a₂ * y 3 k ≤ 0 := by
    rw [discB2_def, discB1_def, discB0_def, discD1_def, discD0_def, discE0_def]
    have hsum :
        fwdDiff 3 x k + a₂ * fwdDiff 2 x k + a₁ * fwdDiff 1 x k + c₁ * c ^ 2 * a₀ * x k +
          (c₁ * a₁ / a₀ - 3) * fwdDiff 2 (y 1) k +
          (c₁ * a₂ * a₁ / a₀ - 2 * a₂ - 3) * fwdDiff 1 (y 1) k +
          (c₁ * a₁ ^ 2 / a₀ - 2 * a₂ - a₁) * y 1 k +
          (c₁ / a₀ * (a₂ - 2 * a₁) + 3) * fwdDiff 1 (y 2) k +
          (c₁ / a₀ * (a₂ ^ 2 - 2 * a₁ - a₂ * a₁) + a₂ + 3) * y 2 k +
          (c₁ / a₀ * (1 - a₂ + a₁) - 1) * y 3 k =
        (fwdDiff 3 x k + a₂ * fwdDiff 2 x k + a₁ * fwdDiff 1 x k -
          3 * fwdDiff 2 (y 1) k - (2 * a₂ + 3) * fwdDiff 1 (y 1) k -
          (2 * a₂ + a₁) * y 1 k + 3 * fwdDiff 1 (y 2) k + (a₂ + 3) * y 2 k - y 3 k) +
          (c₁ * c ^ 2 * a₀ * x k +
            (c₁ / a₀) * (a₁ * fwdDiff 2 (y 1) k + a₂ * a₁ * fwdDiff 1 (y 1) k +
              a₁ ^ 2 * y 1 k + (a₂ - 2 * a₁) * fwdDiff 1 (y 2) k +
              (a₂ ^ 2 - 2 * a₁ - a₂ * a₁) * y 2 k + (1 - a₂ + a₁) * y 3 k)) := by ring
    rw [hsum, ← hcomb_eq, ← hinner_lhs, hinner_id]
    linarith
  nlinarith [mul_nonneg hE₀.le hy3_nn]

end FwdDiffIdentities

private lemma discrete_step1_bound (l c c₁ a₀ a₁ a₂ : ℝ) (hl_pos : 0 < l)
    (h416 : 0 ≤ c₁ * c ^ 2 * a₀ * l ^ 3 + a₁ * l ^ 2 * (1 - l) +
      (a₂ * l + 1 - l) * (1 - l) ^ 2)
    (h417 : 0 ≤ discB0 c₁ a₀ a₁ a₂ * l ^ 2 + discB1 c₁ a₀ a₁ a₂ * (1 - l) * l +
      discB2 c₁ a₀ a₁ * (1 - l) ^ 2)
    (h420 : 0 ≤ discD0 c₁ a₀ a₁ a₂ * l + discD1 c₁ a₀ a₁ a₂ * (1 - l))
    (x y₁ y₂ : ℕ → ℝ) (hx_nn : ∀ j, 0 ≤ x j) (hy1_nn : ∀ j, 0 ≤ y₁ j)
    (hy2_nn : ∀ j, 0 ≤ y₂ j)
    (hstep : ∀ k : ℕ, fwdDiff 3 x k + a₂ * fwdDiff 2 x k + a₁ * fwdDiff 1 x k +
      c₁ * c ^ 2 * a₀ * x k + discB2 c₁ a₀ a₁ * fwdDiff 2 y₁ k +
      discB1 c₁ a₀ a₁ a₂ * fwdDiff 1 y₁ k + discB0 c₁ a₀ a₁ a₂ * y₁ k +
      discD1 c₁ a₀ a₁ a₂ * fwdDiff 1 y₂ k + discD0 c₁ a₀ a₁ a₂ * y₂ k ≤ 0) (n : ℕ) :
    let F1 : ℕ → ℝ := fun j ↦
      l ^ (j + 2) * fwdDiff 2 x j + (a₂ * l + 1 - l) * (l ^ (j + 1) * fwdDiff 1 x j) +
        (a₁ * l ^ 2 + (a₂ * l + 1 - l) * (1 - l)) * (l ^ j * x j) +
        discB2 c₁ a₀ a₁ * (l ^ (j + 2) * fwdDiff 1 y₁ j) +
        (discB1 c₁ a₀ a₁ a₂ * l - discB2 c₁ a₀ a₁ * (l - 1)) * (l ^ (j + 1) * y₁ j) +
        discD1 c₁ a₀ a₁ a₂ * (l ^ (j + 2) * y₂ j)
    F1 n ≤ F1 0 := by
  intro F1
  have hd : ∀ k : ℕ, fwdDiff 1 F1 k ≤ 0 := fun k ↦ by
    have hmul : l ^ (k + 3) * (fwdDiff 3 x k + a₂ * fwdDiff 2 x k + a₁ * fwdDiff 1 x k +
        c₁ * c ^ 2 * a₀ * x k + discB2 c₁ a₀ a₁ * fwdDiff 2 y₁ k +
        discB1 c₁ a₀ a₁ a₂ * fwdDiff 1 y₁ k + discB0 c₁ a₀ a₁ a₂ * y₁ k +
        discD1 c₁ a₀ a₁ a₂ * fwdDiff 1 y₂ k + discD0 c₁ a₀ a₁ a₂ * y₂ k) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hl_pos.le _) (hstep k)
    have h2x : fwdDiff 2 x (k + 1) - fwdDiff 2 x k = fwdDiff 3 x k := rfl
    have h1y : fwdDiff 1 y₁ (k + 1) - y₁ (k + 1) = fwdDiff 1 y₁ (k + 1) - y₁ (k + 1) := rfl
    have hF1_id : fwdDiff 1 F1 k +
        (c₁ * c ^ 2 * a₀ * l ^ 3 + a₁ * l ^ 2 * (1 - l) +
          (a₂ * l + 1 - l) * (1 - l) ^ 2) * (l ^ k * x k) +
        (discB0 c₁ a₀ a₁ a₂ * l ^ 2 + discB1 c₁ a₀ a₁ a₂ * (1 - l) * l +
          discB2 c₁ a₀ a₁ * (1 - l) ^ 2) * (l ^ (k + 1) * y₁ k) +
        (discD0 c₁ a₀ a₁ a₂ * l + discD1 c₁ a₀ a₁ a₂ * (1 - l)) *
          (l ^ (k + 2) * y₂ k) =
        l ^ (k + 3) * (fwdDiff 3 x k + a₂ * fwdDiff 2 x k + a₁ * fwdDiff 1 x k +
          c₁ * c ^ 2 * a₀ * x k + discB2 c₁ a₀ a₁ * fwdDiff 2 y₁ k +
          discB1 c₁ a₀ a₁ a₂ * fwdDiff 1 y₁ k + discB0 c₁ a₀ a₁ a₂ * y₁ k +
          discD1 c₁ a₀ a₁ a₂ * fwdDiff 1 y₂ k + discD0 c₁ a₀ a₁ a₂ * y₂ k) := by
      have hfd3x : fwdDiff 3 x k = fwdDiff 2 x (k + 1) - fwdDiff 2 x k := rfl
      have hfd2x : fwdDiff 2 x k = fwdDiff 1 x (k + 1) - fwdDiff 1 x k := rfl
      have hfd1x : fwdDiff 1 x k = x (k + 1) - x k := rfl
      have hfd2y : fwdDiff 2 y₁ k = fwdDiff 1 y₁ (k + 1) - fwdDiff 1 y₁ k := rfl
      have hfd1y : fwdDiff 1 y₁ k = y₁ (k + 1) - y₁ k := rfl
      have hfd1y2 : fwdDiff 1 y₂ k = y₂ (k + 1) - y₂ k := rfl
      have hfd1F : fwdDiff 1 F1 k = F1 (k + 1) - F1 k := rfl
      dsimp only [F1] at hfd1F
      rw [hfd1F, hfd3x, hfd2x, hfd1x, hfd2y, hfd1y, hfd1y2]
      simp only [pow_add]
      ring
    have hdrop1 : 0 ≤ (c₁ * c ^ 2 * a₀ * l ^ 3 + a₁ * l ^ 2 * (1 - l) +
        (a₂ * l + 1 - l) * (1 - l) ^ 2) * (l ^ k * x k) :=
      mul_nonneg h416 (mul_nonneg (pow_nonneg hl_pos.le k) (hx_nn k))
    have hdrop2 : 0 ≤ (discB0 c₁ a₀ a₁ a₂ * l ^ 2 + discB1 c₁ a₀ a₁ a₂ * (1 - l) * l +
        discB2 c₁ a₀ a₁ * (1 - l) ^ 2) * (l ^ (k + 1) * y₁ k) :=
      mul_nonneg h417 (mul_nonneg (pow_nonneg hl_pos.le (k + 1)) (hy1_nn k))
    have hdrop3 : 0 ≤ (discD0 c₁ a₀ a₁ a₂ * l + discD1 c₁ a₀ a₁ a₂ * (1 - l)) *
        (l ^ (k + 2) * y₂ k) :=
      mul_nonneg h420 (mul_nonneg (pow_nonneg hl_pos.le (k + 2)) (hy2_nn k))
    linarith
  have hsum : ∑ k ∈ Finset.range n, fwdDiff 1 F1 k ≤ 0 :=
    Finset.sum_nonpos fun k _ ↦ hd k
  rw [sum_range_fwdDiff_one] at hsum
  linarith

private lemma discrete_step2_bound (l c₁ a₀ a₁ a₂ Q₁ : ℝ) (hl_pos : 0 < l)
    (hD₁_pos : 0 < discD1 c₁ a₀ a₁ a₂)
    (h418 : 0 ≤ a₁ * l ^ 2 + 2 * a₂ * l * (1 - l) + 3 * (1 - l) ^ 2)
    (h419 : 0 ≤ discB1 c₁ a₀ a₁ a₂ * l + 2 * discB2 c₁ a₀ a₁ * (1 - l))
    (x y₁ y₂ : ℕ → ℝ) (hx_nn : ∀ j, 0 ≤ x j) (hy1_nn : ∀ j, 0 ≤ y₁ j)
    (hy2_nn : ∀ j, 0 ≤ y₂ j)
    (hF1_le : ∀ n : ℕ,
      l ^ (n + 2) * fwdDiff 2 x n + (a₂ * l + 1 - l) * (l ^ (n + 1) * fwdDiff 1 x n) +
        (a₁ * l ^ 2 + (a₂ * l + 1 - l) * (1 - l)) * (l ^ n * x n) +
        discB2 c₁ a₀ a₁ * (l ^ (n + 2) * fwdDiff 1 y₁ n) +
        (discB1 c₁ a₀ a₁ a₂ * l - discB2 c₁ a₀ a₁ * (l - 1)) * (l ^ (n + 1) * y₁ n) +
        discD1 c₁ a₀ a₁ a₂ * (l ^ (n + 2) * y₂ n) ≤ Q₁)
    (m : ℕ) :
    let F2 : ℕ → ℝ := fun j ↦
      l ^ (j + 1) * fwdDiff 1 x j + (a₂ * l + 2 * (1 - l)) * (l ^ j * x j) +
        discB2 c₁ a₀ a₁ * (l ^ (j + 1) * y₁ j)
    F2 m ≤ (m : ℝ) * Q₁ + F2 0 := by
  intro F2
  have hd : ∀ n : ℕ, fwdDiff 1 F2 n ≤ Q₁ := fun n ↦ by
    have hn := hF1_le n
    have hF2_id : fwdDiff 1 F2 n +
        (a₁ * l ^ 2 + 2 * a₂ * l * (1 - l) + 3 * (1 - l) ^ 2) * (l ^ n * x n) +
        (discB1 c₁ a₀ a₁ a₂ * l + 2 * discB2 c₁ a₀ a₁ * (1 - l)) * (l ^ (n + 1) * y₁ n) +
        discD1 c₁ a₀ a₁ a₂ * (l ^ (n + 2) * y₂ n) =
        l ^ (n + 2) * fwdDiff 2 x n + (a₂ * l + 1 - l) * (l ^ (n + 1) * fwdDiff 1 x n) +
          (a₁ * l ^ 2 + (a₂ * l + 1 - l) * (1 - l)) * (l ^ n * x n) +
          discB2 c₁ a₀ a₁ * (l ^ (n + 2) * fwdDiff 1 y₁ n) +
          (discB1 c₁ a₀ a₁ a₂ * l - discB2 c₁ a₀ a₁ * (l - 1)) * (l ^ (n + 1) * y₁ n) +
          discD1 c₁ a₀ a₁ a₂ * (l ^ (n + 2) * y₂ n) := by
      have hfd2x : fwdDiff 2 x n = fwdDiff 1 x (n + 1) - fwdDiff 1 x n := rfl
      have hfd1x : fwdDiff 1 x n = x (n + 1) - x n := rfl
      have hfd1y : fwdDiff 1 y₁ n = y₁ (n + 1) - y₁ n := rfl
      have hfd1F : fwdDiff 1 F2 n = F2 (n + 1) - F2 n := rfl
      dsimp only [F2] at hfd1F
      rw [hfd1F, hfd2x, hfd1x, hfd1y]
      simp only [pow_add]
      ring
    have hdrop1 : 0 ≤ (a₁ * l ^ 2 + 2 * a₂ * l * (1 - l) + 3 * (1 - l) ^ 2) * (l ^ n * x n) :=
      mul_nonneg h418 (mul_nonneg (pow_nonneg hl_pos.le n) (hx_nn n))
    have hdrop2 : 0 ≤ (discB1 c₁ a₀ a₁ a₂ * l + 2 * discB2 c₁ a₀ a₁ * (1 - l)) *
        (l ^ (n + 1) * y₁ n) :=
      mul_nonneg h419 (mul_nonneg (pow_nonneg hl_pos.le (n + 1)) (hy1_nn n))
    have hdrop3 : 0 ≤ discD1 c₁ a₀ a₁ a₂ * (l ^ (n + 2) * y₂ n) :=
      mul_nonneg hD₁_pos.le (mul_nonneg (pow_nonneg hl_pos.le _) (hy2_nn n))
    linarith
  have hsum : ∑ n ∈ Finset.range m, fwdDiff 1 F2 n ≤ ∑ _n ∈ Finset.range m, Q₁ :=
    Finset.sum_le_sum fun n _ ↦ hd n
  rw [sum_range_fwdDiff_one, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  linarith

private lemma discrete_step3_bound (l B₂ a₂ Q₁ Q₂ : ℝ) (hl_pos : 0 < l) (hB₂_pos : 0 < B₂)
    (h421 : 0 < l * a₂ + 3 * (1 - l))
    (x y₁ : ℕ → ℝ) (hx_nn : ∀ j, 0 ≤ x j) (hy1_nn : ∀ j, 0 ≤ y₁ j)
    (hF2_le : ∀ m : ℕ,
      l ^ (m + 1) * fwdDiff 1 x m + (a₂ * l + 2 * (1 - l)) * (l ^ m * x m) +
        B₂ * (l ^ (m + 1) * y₁ m) ≤ (m : ℝ) * Q₁ + Q₂)
    (k : ℕ) :
    l ^ k * x k ≤ (max Q₁ 0 + max Q₂ 0 + x 0 + 1) * (k + 1 : ℝ) ^ 2 := by
  set M₁ := max Q₁ 0
  set M₂ := max Q₂ 0
  have hM₁_nn : 0 ≤ M₁ := le_max_right _ _
  have hM₂_nn : 0 ≤ M₂ := le_max_right _ _
  set F3 : ℕ → ℝ := fun j ↦ l ^ j * x j
  have hd : ∀ m : ℕ, fwdDiff 1 F3 m ≤ (m : ℝ) * M₁ + M₂ := fun m ↦ by
    have hm := hF2_le m
    have hF3_id : fwdDiff 1 F3 m + (l * a₂ + 3 * (1 - l)) * (l ^ m * x m) +
        B₂ * (l ^ (m + 1) * y₁ m) =
        l ^ (m + 1) * fwdDiff 1 x m + (a₂ * l + 2 * (1 - l)) * (l ^ m * x m) +
          B₂ * (l ^ (m + 1) * y₁ m) := by
      have hfd1F : fwdDiff 1 F3 m = F3 (m + 1) - F3 m := rfl
      have hfd1x : fwdDiff 1 x m = x (m + 1) - x m := rfl
      dsimp only [F3] at hfd1F
      rw [hfd1F, hfd1x]
      simp only [pow_add]
      ring
    have hdrop1 : 0 ≤ (l * a₂ + 3 * (1 - l)) * (l ^ m * x m) :=
      mul_nonneg h421.le (mul_nonneg (pow_nonneg hl_pos.le m) (hx_nn m))
    have hdrop2 : 0 ≤ B₂ * (l ^ (m + 1) * y₁ m) :=
      mul_nonneg hB₂_pos.le (mul_nonneg (pow_nonneg hl_pos.le (m + 1)) (hy1_nn m))
    have hm_le : (m : ℝ) * Q₁ + Q₂ ≤ (m : ℝ) * M₁ + M₂ :=
      add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (Nat.cast_nonneg m))
        (le_max_left _ _)
    linarith
  have hsum : ∑ m ∈ Finset.range k, fwdDiff 1 F3 m ≤
      ∑ m ∈ Finset.range k, ((m : ℝ) * M₁ + M₂) :=
    Finset.sum_le_sum fun m _ ↦ hd m
  rw [sum_range_fwdDiff_one] at hsum
  have hsum_ub : ∑ m ∈ Finset.range k, ((m : ℝ) * M₁ + M₂) ≤
      ∑ _m ∈ Finset.range k, ((k : ℝ) * M₁ + M₂) :=
    Finset.sum_le_sum fun m hm ↦ add_le_add
      (mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.mem_range.mp hm).le) hM₁_nn) le_rfl
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_ub
  have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hk1_sq : (1 : ℝ) ≤ (k + 1 : ℝ) ^ 2 := by nlinarith
  have h1 : (k : ℝ) * ((k : ℝ) * M₁ + M₂) ≤ (k + 1 : ℝ) ^ 2 * (M₁ + M₂) := by
    have hk_sq : (k : ℝ) ^ 2 ≤ (k + 1 : ℝ) ^ 2 := by nlinarith
    have hk_le : (k : ℝ) ≤ (k + 1 : ℝ) ^ 2 := by nlinarith
    have ha := mul_le_mul_of_nonneg_right hk_sq hM₁_nn
    have hb := mul_le_mul_of_nonneg_right hk_le hM₂_nn
    linarith
  have h2 : x 0 ≤ (k + 1 : ℝ) ^ 2 * (x 0 + 1) := by
    nlinarith [hx_nn 0]
  have hF3_0 : F3 0 = x 0 := by simp [F3]
  have hF3_k : F3 k = l ^ k * x k := rfl
  linarith

private lemma sq_add_one_le_mul_pow {q₀ : ℝ} (hq₀ : 1 < q₀) (k : ℕ) :
    (k + 1 : ℝ) ^ 2 ≤ (2 * q₀ ^ 2 / (q₀ - 1) ^ 2) * q₀ ^ k := by
  set δ : ℝ := q₀ - 1
  have hδ_pos : 0 < δ := sub_pos.mpr hq₀
  have hpow : (((k + 2).choose 2 : ℕ) : ℝ) * δ ^ 2 ≤ (1 + δ) ^ (k + 2) := by
    have hterm : (((k + 2).choose 2 : ℕ) : ℝ) * δ ^ 2 =
        ((fun j ↦ δ ^ j * (1 : ℝ) ^ (k + 2 - j) * ((k + 2).choose j : ℝ)) 2) := by
      simp; ring
    rw [add_comm 1 δ, add_pow, hterm]
    exact Finset.single_le_sum (f := fun j ↦ δ ^ j * (1 : ℝ) ^ (k + 2 - j) *
        ((k + 2).choose j : ℝ))
      (fun j _ ↦ by positivity) (Finset.mem_range.mpr (by omega : 2 < k + 2 + 1))
  have hch : (((k + 2).choose 2 : ℕ) : ℝ) = ((k + 2 : ℝ) * (k + 1 : ℝ)) / 2 := by
    rw [Nat.choose_two_right]
    have hdiv : 2 ∣ (k + 2) * (k + 2 - 1) := Nat.even_mul_pred_self (k + 2) |>.two_dvd
    rw [Nat.cast_div hdiv (by norm_num)]
    push_cast; ring
  have h1δ : 1 + δ = q₀ := by dsimp only [δ]; ring
  rw [h1δ, hch] at hpow
  have hk_sq_le : (k + 1 : ℝ) ^ 2 / 2 * δ ^ 2 ≤ q₀ ^ (k + 2) := by
    have hlt_k : (k + 1 : ℝ) ^ 2 / 2 ≤ ((k + 2 : ℝ) * (k + 1 : ℝ)) / 2 := by
      nlinarith [show (0 : ℝ) ≤ k by positivity]
    exact (mul_le_mul_of_nonneg_right hlt_k (sq_nonneg δ)).trans hpow
  have hmul2 := mul_le_mul_of_nonneg_left hk_sq_le (by positivity : (0 : ℝ) ≤ 2 / δ ^ 2)
  have hlhs : 2 / δ ^ 2 * ((k + 1 : ℝ) ^ 2 / 2 * δ ^ 2) = (k + 1 : ℝ) ^ 2 := by
    field_simp [hδ_pos.ne']
  have hrhs : 2 / δ ^ 2 * q₀ ^ (k + 2) = (2 * q₀ ^ 2 / δ ^ 2) * q₀ ^ k := by
    rw [pow_add]; ring
  linarith

/-- **Global linear convergence of discrete third-order GIMVI trajectories**:
under strong monotonicity, Lipschitz continuity, coupled monotonicity, positive residual
coercivity, the discrete coefficient condition `IsDiscreteCoeffCond`, and the existence of a
parameter `ξ > 0, ξ ≠ 1` satisfying the six algebraic polynomial/linear inequalities, any
solution `w : ℕ → H` of `IsDiscreteThirdOrderSol Ω F g h γ a₀ a₁ a₂ w` converges linearly to
`wStar`. -/
theorem linear_convergence_discreteThirdOrderSol {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {Ω : Set H} {F g : H → H} {h : H → EReal}
    (hφ : TauCeti.IsProper (constrainedCost Ω h))
    (hconv : Convex ℝ {p : H × ℝ | constrainedCost Ω h p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous (constrainedCost Ω h))
    {lam η ζ β γ a₀ a₁ a₂ : ℝ}
    (hF_lip : ∀ w v : H, ‖F w - F v‖ ≤ η * ‖w - v‖)
    (hF_mon : IsStronglyMonotoneOperator lam F)
    (hg_lip : ∀ w v : H, ‖g w - g v‖ ≤ β * ‖w - v‖)
    (hcoupl : IsStronglyCoupledMonotone ζ F g)
    (hγ : 0 < γ) (hc : 0 < gimviC lam η ζ β γ)
    {wStar : H} (hwStar : IsGimviSol Ω F g h wStar)
    (ha₀ : 0 < a₀) (ha₁ : 0 < a₁)
    (hcond : IsDiscreteCoeffCond (gimviC1 lam η ζ β γ) a₀ a₁ a₂)
    (hξ_ex : ∃ ξ : ℝ, 0 < ξ ∧ ξ ≠ 1 ∧
      0 ≤ -ξ ^ 3 + a₂ * ξ ^ 2 - a₁ * ξ + gimviC1 lam η ζ β γ * gimviC lam η ζ β γ ^ 2 * a₀ ∧
      0 ≤ discB2 (gimviC1 lam η ζ β γ) a₀ a₁ * ξ ^ 2 -
        discB1 (gimviC1 lam η ζ β γ) a₀ a₁ a₂ * ξ + discB0 (gimviC1 lam η ζ β γ) a₀ a₁ a₂ ∧
      0 ≤ 3 * ξ ^ 2 - 2 * a₂ * ξ + a₁ ∧
      0 ≤ -2 * discB2 (gimviC1 lam η ζ β γ) a₀ a₁ * ξ + discB1 (gimviC1 lam η ζ β γ) a₀ a₁ a₂ ∧
      0 ≤ -discD1 (gimviC1 lam η ζ β γ) a₀ a₁ a₂ * ξ + discD0 (gimviC1 lam η ζ β γ) a₀ a₁ a₂ ∧
      3 * ξ < a₂)
    {w : ℕ → H} (hw : IsDiscreteThirdOrderSol Ω F g h γ a₀ a₁ a₂ w) :
    ∃ Q > 0, ∃ q : ℝ, 0 < q ∧ q < 1 ∧ ∀ k : ℕ, ‖w k - wStar‖ ≤ Q * q ^ k := by
  set c := gimviC lam η ζ β γ
  set c₁ := gimviC1 lam η ζ β γ
  set B₂ := discB2 c₁ a₀ a₁
  set B₁ := discB1 c₁ a₀ a₁ a₂
  set B₀ := discB0 c₁ a₀ a₁ a₂
  set D₁ := discD1 c₁ a₀ a₁ a₂
  set D₀ := discD0 c₁ a₀ a₁ a₂
  have hc₁_pos : 0 < c₁ := by
    by_contra hle; push Not at hle
    have hmul : c₁ * a₁ / a₀ ≤ 0 := div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg hle ha₁.le) ha₀.le
    linarith [hcond.2.2]
  obtain ⟨ξ, hξ_pos, -, h47, h48, h49, h410, h411, h412⟩ := hξ_ex
  have hξ_lt : ξ < 1 := xi_lt_one_of_isDiscreteCoeffCond hc₁_pos ha₀ hcond h412
  set l : ℝ := 1 / (1 - ξ)
  have hl_gt_one : 1 < l := by
    rw [one_lt_div (by linarith : 0 < 1 - ξ)]; linarith
  have hl_pos : 0 < l := lt_trans zero_lt_one hl_gt_one
  have hξ_eq : ξ = (l - 1) / l := by
    simp only [l]; field_simp [show (1 - ξ) ≠ 0 by linarith]; ring
  have h416 : 0 ≤ c₁ * c ^ 2 * a₀ * l ^ 3 + a₁ * l ^ 2 * (1 - l) +
      (a₂ * l + 1 - l) * (1 - l) ^ 2 := by
    have heq : c₁ * c ^ 2 * a₀ * l ^ 3 + a₁ * l ^ 2 * (1 - l) +
        (a₂ * l + 1 - l) * (1 - l) ^ 2 =
        l ^ 3 * (-ξ ^ 3 + a₂ * ξ ^ 2 - a₁ * ξ + c₁ * c ^ 2 * a₀) := by
      rw [hξ_eq]; field_simp [hl_pos.ne']; ring
    rw [heq]; exact mul_nonneg (pow_nonneg hl_pos.le 3) h47
  have h417 : 0 ≤ B₀ * l ^ 2 + B₁ * (1 - l) * l + B₂ * (1 - l) ^ 2 := by
    have heq : B₀ * l ^ 2 + B₁ * (1 - l) * l + B₂ * (1 - l) ^ 2 =
        l ^ 2 * (B₂ * ξ ^ 2 - B₁ * ξ + B₀) := by
      rw [hξ_eq]; field_simp [hl_pos.ne']; ring
    rw [heq]; exact mul_nonneg (pow_nonneg hl_pos.le 2) h48
  have h418 : 0 ≤ a₁ * l ^ 2 + 2 * a₂ * l * (1 - l) + 3 * (1 - l) ^ 2 := by
    have heq : a₁ * l ^ 2 + 2 * a₂ * l * (1 - l) + 3 * (1 - l) ^ 2 =
        l ^ 2 * (3 * ξ ^ 2 - 2 * a₂ * ξ + a₁) := by
      rw [hξ_eq]; field_simp [hl_pos.ne']; ring
    rw [heq]; exact mul_nonneg (pow_nonneg hl_pos.le 2) h49
  have h419 : 0 ≤ B₁ * l + 2 * B₂ * (1 - l) := by
    have heq : B₁ * l + 2 * B₂ * (1 - l) = l * (-2 * B₂ * ξ + B₁) := by
      rw [hξ_eq]; field_simp [hl_pos.ne']; ring
    rw [heq]; exact mul_nonneg hl_pos.le h410
  have h420 : 0 ≤ D₀ * l + D₁ * (1 - l) := by
    have heq : D₀ * l + D₁ * (1 - l) = l * (-D₁ * ξ + D₀) := by
      rw [hξ_eq]; field_simp [hl_pos.ne']; ring
    rw [heq]; exact mul_nonneg hl_pos.le h411
  have h421 : 0 < l * a₂ + 3 * (1 - l) := by
    have heq : l * a₂ + 3 * (1 - l) = l * (a₂ - 3 * ξ) := by
      rw [hξ_eq]; field_simp [hl_pos.ne']; ring
    rw [heq]; exact mul_pos hl_pos (sub_pos.mpr h412)
  set x : ℕ → ℝ := fun j ↦ ‖w j - wStar‖ ^ 2
  set y₁ : ℕ → ℝ := fun j ↦ ‖fwdDiff 1 w j‖ ^ 2
  set y₂ : ℕ → ℝ := fun j ↦ ‖fwdDiff 2 w j‖ ^ 2
  have hstep : ∀ k : ℕ, fwdDiff 3 x k + a₂ * fwdDiff 2 x k + a₁ * fwdDiff 1 x k +
      c₁ * c ^ 2 * a₀ * x k + B₂ * fwdDiff 2 y₁ k + B₁ * fwdDiff 1 y₁ k + B₀ * y₁ k +
      D₁ * fwdDiff 1 y₂ k + D₀ * y₂ k ≤ 0 := fun k ↦
    discrete_lyapunov_step_ineq hφ hconv hlsc hF_lip hF_mon hg_lip hcoupl hγ hc hwStar
      ha₀ ha₁ hcond hw k
  have hF1_le := discrete_step1_bound l c c₁ a₀ a₁ a₂ hl_pos h416 h417 h420 x y₁ y₂
    (fun _ ↦ sq_nonneg _) (fun _ ↦ sq_nonneg _) (fun _ ↦ sq_nonneg _) hstep
  set Q₁ : ℝ := l ^ (0 + 2) * fwdDiff 2 x 0 + (a₂ * l + 1 - l) * (l ^ (0 + 1) * fwdDiff 1 x 0) +
    (a₁ * l ^ 2 + (a₂ * l + 1 - l) * (1 - l)) * (l ^ 0 * x 0) +
    B₂ * (l ^ (0 + 2) * fwdDiff 1 y₁ 0) +
    (B₁ * l - B₂ * (l - 1)) * (l ^ (0 + 1) * y₁ 0) + D₁ * (l ^ (0 + 2) * y₂ 0)
  have hF2_le := discrete_step2_bound l c₁ a₀ a₁ a₂ Q₁ hl_pos (discD1_pos hcond) h418 h419
    x y₁ y₂ (fun _ ↦ sq_nonneg _) (fun _ ↦ sq_nonneg _) (fun _ ↦ sq_nonneg _) hF1_le
  set Q₂ : ℝ := l ^ (0 + 1) * fwdDiff 1 x 0 + (a₂ * l + 2 * (1 - l)) * (l ^ 0 * x 0) +
    B₂ * (l ^ (0 + 1) * y₁ 0)
  have hF3_le := discrete_step3_bound l B₂ a₂ Q₁ Q₂ hl_pos (discB2_pos hcond) h421
    x y₁ (fun _ ↦ sq_nonneg _) (fun _ ↦ sq_nonneg _) hF2_le
  set C_poly := max Q₁ 0 + max Q₂ 0 + x 0 + 1
  have hC_poly_pos : 0 < C_poly := by
    have : 0 ≤ max Q₁ 0 := le_max_right _ _
    have : 0 ≤ max Q₂ 0 := le_max_right _ _
    have : 0 ≤ x 0 := sq_nonneg _
    linarith
  set q₀ : ℝ := (1 + l) / 2
  have hq₀_gt_one : 1 < q₀ := by dsimp only [q₀]; linarith
  have hq₀_lt_l : q₀ < l := by dsimp only [q₀]; linarith
  have hq₀_pos : 0 < q₀ := lt_trans zero_lt_one hq₀_gt_one
  set M := C_poly * (2 * q₀ ^ 2 / (q₀ - 1) ^ 2)
  have hM_pos : 0 < M := mul_pos hC_poly_pos (div_pos (mul_pos two_pos (sq_pos_of_pos hq₀_pos))
    (sq_pos_of_pos (sub_pos.mpr hq₀_gt_one)))
  set Q := Real.sqrt M
  set q := Real.sqrt (q₀ / l)
  have hQ_pos : 0 < Q := Real.sqrt_pos.mpr hM_pos
  have hq_pos : 0 < q := Real.sqrt_pos.mpr (div_pos hq₀_pos hl_pos)
  have hq_lt_one : q < 1 := by
    rw [Real.sqrt_lt' one_pos, one_pow, div_lt_one hl_pos]; exact hq₀_lt_l
  refine ⟨Q, hQ_pos, q, hq_pos, hq_lt_one, fun k ↦ ?_⟩
  have hxk_le : x k ≤ M * (q₀ / l) ^ k := by
    have h1 := hF3_le k
    have h2 := mul_le_mul_of_nonneg_left (sq_add_one_le_mul_pow hq₀_gt_one k) hC_poly_pos.le
    have hdiv := div_le_div_of_nonneg_right (h1.trans h2) (pow_pos hl_pos k).le
    have hlhs : l ^ k * x k / l ^ k = x k := by field_simp [(pow_pos hl_pos k).ne']
    have hrhs : C_poly * ((2 * q₀ ^ 2 / (q₀ - 1) ^ 2) * q₀ ^ k) / l ^ k = M * (q₀ / l) ^ k := by
      have hM : M = C_poly * (2 * q₀ ^ 2 / (q₀ - 1) ^ 2) := rfl
      rw [← mul_assoc, ← hM, mul_div_assoc, ← div_pow]
    rwa [hlhs, hrhs] at hdiv
  have hsq_bound : ‖w k - wStar‖ ^ 2 ≤ (Q * q ^ k) ^ 2 := by
    rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul, Real.sq_sqrt hM_pos.le,
      Real.sq_sqrt (div_pos hq₀_pos hl_pos).le]
    exact hxk_le
  nlinarith [norm_nonneg (w k - wStar), mul_nonneg hQ_pos.le (pow_nonneg hq_pos.le k)]

/-- Specialization of `linear_convergence_discreteThirdOrderSol` to `discreteTrajectory`. -/
theorem linear_convergence_discreteTrajectory {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {Ω : Set H} {F g : H → H} {h : H → EReal}
    (hφ : TauCeti.IsProper (constrainedCost Ω h))
    (hconv : Convex ℝ {p : H × ℝ | constrainedCost Ω h p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous (constrainedCost Ω h))
    {lam η ζ β γ a₀ a₁ a₂ : ℝ}
    (hF_lip : ∀ w v : H, ‖F w - F v‖ ≤ η * ‖w - v‖)
    (hF_mon : IsStronglyMonotoneOperator lam F)
    (hg_lip : ∀ w v : H, ‖g w - g v‖ ≤ β * ‖w - v‖)
    (hcoupl : IsStronglyCoupledMonotone ζ F g)
    (hγ : 0 < γ) (hc : 0 < gimviC lam η ζ β γ)
    {wStar : H} (hwStar : IsGimviSol Ω F g h wStar)
    (ha₀ : 0 < a₀) (ha₁ : 0 < a₁)
    (hcond : IsDiscreteCoeffCond (gimviC1 lam η ζ β γ) a₀ a₁ a₂)
    (hξ_ex : ∃ ξ : ℝ, 0 < ξ ∧ ξ ≠ 1 ∧
      0 ≤ -ξ ^ 3 + a₂ * ξ ^ 2 - a₁ * ξ + gimviC1 lam η ζ β γ * gimviC lam η ζ β γ ^ 2 * a₀ ∧
      0 ≤ discB2 (gimviC1 lam η ζ β γ) a₀ a₁ * ξ ^ 2 -
        discB1 (gimviC1 lam η ζ β γ) a₀ a₁ a₂ * ξ + discB0 (gimviC1 lam η ζ β γ) a₀ a₁ a₂ ∧
      0 ≤ 3 * ξ ^ 2 - 2 * a₂ * ξ + a₁ ∧
      0 ≤ -2 * discB2 (gimviC1 lam η ζ β γ) a₀ a₁ * ξ + discB1 (gimviC1 lam η ζ β γ) a₀ a₁ a₂ ∧
      0 ≤ -discD1 (gimviC1 lam η ζ β γ) a₀ a₁ a₂ * ξ + discD0 (gimviC1 lam η ζ β γ) a₀ a₁ a₂ ∧
      3 * ξ < a₂)
    (w₀ w₁ w₂ : H) :
    ∃ Q > 0, ∃ q : ℝ, 0 < q ∧ q < 1 ∧
      ∀ k : ℕ, ‖discreteTrajectory Ω F g h γ a₀ a₁ a₂ w₀ w₁ w₂ k - wStar‖ ≤ Q * q ^ k :=
  linear_convergence_discreteThirdOrderSol hφ hconv hlsc hF_lip hF_mon hg_lip hcoupl hγ hc
    hwStar ha₀ ha₁ hcond hξ_ex
    (isDiscreteThirdOrderSol_discreteTrajectory Ω F g h γ a₀ a₁ a₂ w₀ w₁ w₂)

end LinearConvergence

/-! ### Parameter Selection and Common Continuous/Discrete Conditions -/

section ParameterSelection

/-- Algebraic parameter region ensuring `IsDiscreteCoeffCond`, positivity of `discB0`, `discB1`,
`discD0`, and existence of `ξ ∈ Set.Ioo 0 1` satisfying the linear-convergence conditions. -/
theorem exists_xi_of_small_a0_discrete {c c₁ a₀ a₁ a₂ : ℝ} (hc : 0 < c)
    (ha₀ : 0 < a₀) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (ha₂_lt : a₂ < 2) (ha₁_gt : max 0 (a₂ - 1) < a₁)
    (ha₁_lt : a₁ < a₂ ^ 2 / (a₂ + 2))
    (ha₀_lt : a₀ < c₁ * min (a₁ ^ 2 / (a₁ + 2 * a₂)) (1 - a₂ + a₁)) :
    IsDiscreteCoeffCond c₁ a₀ a₁ a₂ ∧ 0 < discB0 c₁ a₀ a₁ a₂ ∧
      0 < discB1 c₁ a₀ a₁ a₂ ∧ 0 < discD0 c₁ a₀ a₁ a₂ ∧
      ∃ ξ ∈ Set.Ioo (0 : ℝ) 1,
        0 ≤ -ξ ^ 3 + a₂ * ξ ^ 2 - a₁ * ξ + c₁ * c ^ 2 * a₀ ∧
        0 ≤ discB2 c₁ a₀ a₁ * ξ ^ 2 - discB1 c₁ a₀ a₁ a₂ * ξ + discB0 c₁ a₀ a₁ a₂ ∧
        0 ≤ 3 * ξ ^ 2 - 2 * a₂ * ξ + a₁ ∧
        0 ≤ -2 * discB2 c₁ a₀ a₁ * ξ + discB1 c₁ a₀ a₁ a₂ ∧
        0 ≤ -discD1 c₁ a₀ a₁ a₂ * ξ + discD0 c₁ a₀ a₁ a₂ ∧
        3 * ξ < a₂ := by
  have ha₁_sub : 0 < 1 - a₂ + a₁ := by linarith [le_max_right (0 : ℝ) (a₂ - 1)]
  have hden_pos : 0 < a₁ + 2 * a₂ := by positivity
  have hmin_pos : 0 < min (a₁ ^ 2 / (a₁ + 2 * a₂)) (1 - a₂ + a₁) :=
    lt_min (div_pos (sq_pos_of_pos ha₁) hden_pos) ha₁_sub
  have hc₁_pos : 0 < c₁ := by
    by_contra hle; push Not at hle
    linarith [mul_nonpos_of_nonpos_of_nonneg hle hmin_pos.le]
  have ha₀_1 : a₀ < c₁ * (1 - a₂ + a₁) :=
    ha₀_lt.trans_le (mul_le_mul_of_nonneg_left (min_le_right _ _) hc₁_pos.le)
  have ha₀_2 : a₀ < c₁ * (a₁ ^ 2 / (a₁ + 2 * a₂)) :=
    ha₀_lt.trans_le (mul_le_mul_of_nonneg_left (min_le_left _ _) hc₁_pos.le)
  have h41 : 1 < c₁ / a₀ * (1 - a₂ + a₁) := by
    rw [div_mul_eq_mul_div, one_lt_div ha₀]; exact ha₀_1
  have ha₁_lt_half : a₁ < a₂ / 2 := by
    have h1 : a₂ ^ 2 / (a₂ + 2) < a₂ / 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
      nlinarith
    exact ha₁_lt.trans h1
  have h42 : c₁ / a₀ * (2 * a₁ - a₂) < 3 := by
    have hneg : c₁ / a₀ * (2 * a₁ - a₂) < 0 :=
      mul_neg_of_pos_of_neg (div_pos hc₁_pos ha₀) (by linarith)
    linarith
  have ha₁_lt_a₂ : a₁ < a₂ := by linarith
  have ha₀_3 : a₀ < c₁ * a₁ / 3 := by
    have hcmp : a₁ ^ 2 / (a₁ + 2 * a₂) < a₁ / 3 := by
      rw [div_lt_div_iff₀ hden_pos (by norm_num : (0 : ℝ) < 3)]
      nlinarith
    have hmul := mul_lt_mul_of_pos_left hcmp hc₁_pos
    linarith [show c₁ * (a₁ / 3) = c₁ * a₁ / 3 by ring]
  have h43 : 3 < c₁ * a₁ / a₀ := by
    rw [lt_div_iff₀ ha₀]; linarith
  have hcond : IsDiscreteCoeffCond c₁ a₀ a₁ a₂ := ⟨h41, h42, h43⟩
  have hB₀ : 0 < discB0 c₁ a₀ a₁ a₂ := by
    rw [discB0_def]
    have hdiv : a₁ + 2 * a₂ < c₁ * a₁ ^ 2 / a₀ := by
      rw [lt_div_iff₀ ha₀]
      have ha₀_div : a₀ / c₁ < a₁ ^ 2 / (a₁ + 2 * a₂) := (div_lt_iff₀' hc₁_pos).mpr ha₀_2
      have hmul := (lt_div_iff₀ hden_pos).mp ha₀_div
      have hmul_c : a₀ * (a₁ + 2 * a₂) < c₁ * a₁ ^ 2 := by
        have := mul_lt_mul_of_pos_right hmul hc₁_pos
        have hleft : a₀ / c₁ * (a₁ + 2 * a₂) * c₁ = a₀ * (a₁ + 2 * a₂) := by
          field_simp [hc₁_pos.ne']
        linarith
      nlinarith
    linarith
  have hB₁ : 0 < discB1 c₁ a₀ a₁ a₂ := by
    rw [discB1_def]
    have hlt1 : a₂ ^ 2 / (a₂ + 2) < 2 * a₂ ^ 2 / (a₂ + 3) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have ha₁_lt2 : a₁ < 2 * a₂ ^ 2 / (a₂ + 3) := ha₁_lt.trans hlt1
    have hcmp : a₁ ^ 2 / (a₁ + 2 * a₂) < a₁ * a₂ / (2 * a₂ + 3) := by
      rw [div_lt_div_iff₀ hden_pos (by positivity)]
      have h2 := (lt_div_iff₀ (by positivity : 0 < a₂ + 3)).mp ha₁_lt2
      nlinarith
    have hdiv : 2 * a₂ + 3 < c₁ * a₂ * a₁ / a₀ := by
      rw [lt_div_iff₀ ha₀]
      have hlt_a₀ : a₀ < c₁ * (a₁ * a₂ / (2 * a₂ + 3)) :=
        ha₀_2.trans (mul_lt_mul_of_pos_left hcmp hc₁_pos)
      have ha₀_div : a₀ / c₁ < a₁ * a₂ / (2 * a₂ + 3) := (div_lt_iff₀' hc₁_pos).mpr hlt_a₀
      have hmul2 := (lt_div_iff₀ (by positivity : 0 < 2 * a₂ + 3)).mp ha₀_div
      have hmul_c : a₀ * (2 * a₂ + 3) < c₁ * (a₁ * a₂) := by
        have := mul_lt_mul_of_pos_right hmul2 hc₁_pos
        have hleft : a₀ / c₁ * (2 * a₂ + 3) * c₁ = a₀ * (2 * a₂ + 3) := by
          field_simp [hc₁_pos.ne']
        linarith
      nlinarith
    linarith
  have hD₀ : 0 < discD0 c₁ a₀ a₁ a₂ := by
    rw [discD0_def]
    have hnum : 0 < a₂ ^ 2 - 2 * a₁ - a₂ * a₁ := by
      have hmul := (lt_div_iff₀ (by positivity : 0 < a₂ + 2)).mp ha₁_lt
      nlinarith
    have hmul : 0 < c₁ / a₀ * (a₂ ^ 2 - 2 * a₁ - a₂ * a₁) :=
      mul_pos (div_pos hc₁_pos ha₀) hnum
    linarith
  have hp1 : ∀ᶠ ξ in 𝓝[>] (0 : ℝ), 0 ≤ -ξ ^ 3 + a₂ * ξ ^ 2 - a₁ * ξ + c₁ * c ^ 2 * a₀ := by
    have hc0 : ContinuousAt (fun ξ : ℝ ↦ -ξ ^ 3 + a₂ * ξ ^ 2 - a₁ * ξ + c₁ * c ^ 2 * a₀) 0 := by
      fun_prop
    have hv : (0 : ℝ) < -(0 : ℝ) ^ 3 + a₂ * 0 ^ 2 - a₁ * 0 + c₁ * c ^ 2 * a₀ := by
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, mul_zero,
        add_zero, sub_zero, zero_add]
      positivity
    exact (eventually_nhdsWithin_of_eventually_nhds (hc0 (Ioi_mem_nhds hv))).mono fun _ h ↦ h.le
  have hp2 : ∀ᶠ ξ in 𝓝[>] (0 : ℝ),
      0 ≤ discB2 c₁ a₀ a₁ * ξ ^ 2 - discB1 c₁ a₀ a₁ a₂ * ξ + discB0 c₁ a₀ a₁ a₂ := by
    have hc0 : ContinuousAt
        (fun ξ : ℝ ↦ discB2 c₁ a₀ a₁ * ξ ^ 2 - discB1 c₁ a₀ a₁ a₂ * ξ + discB0 c₁ a₀ a₁ a₂) 0 := by
      fun_prop
    have hv : (0 : ℝ) <
        discB2 c₁ a₀ a₁ * 0 ^ 2 - discB1 c₁ a₀ a₁ a₂ * 0 + discB0 c₁ a₀ a₁ a₂ := by
      simpa using hB₀
    exact (eventually_nhdsWithin_of_eventually_nhds (hc0 (Ioi_mem_nhds hv))).mono fun _ h ↦ h.le
  have hp3 : ∀ᶠ ξ in 𝓝[>] (0 : ℝ), 0 ≤ 3 * ξ ^ 2 - 2 * a₂ * ξ + a₁ := by
    have hc0 : ContinuousAt (fun ξ : ℝ ↦ 3 * ξ ^ 2 - 2 * a₂ * ξ + a₁) 0 := by fun_prop
    have hv : (0 : ℝ) < 3 * (0 : ℝ) ^ 2 - 2 * a₂ * 0 + a₁ := by simpa using ha₁
    exact (eventually_nhdsWithin_of_eventually_nhds (hc0 (Ioi_mem_nhds hv))).mono fun _ h ↦ h.le
  have hp4 : ∀ᶠ ξ in 𝓝[>] (0 : ℝ),
      0 ≤ -2 * discB2 c₁ a₀ a₁ * ξ + discB1 c₁ a₀ a₁ a₂ := by
    have hc0 : ContinuousAt (fun ξ : ℝ ↦ -2 * discB2 c₁ a₀ a₁ * ξ + discB1 c₁ a₀ a₁ a₂) 0 := by
      fun_prop
    have hv : (0 : ℝ) < -2 * discB2 c₁ a₀ a₁ * 0 + discB1 c₁ a₀ a₁ a₂ := by simpa using hB₁
    exact (eventually_nhdsWithin_of_eventually_nhds (hc0 (Ioi_mem_nhds hv))).mono fun _ h ↦ h.le
  have hp5 : ∀ᶠ ξ in 𝓝[>] (0 : ℝ),
      0 ≤ -discD1 c₁ a₀ a₁ a₂ * ξ + discD0 c₁ a₀ a₁ a₂ := by
    have hc0 : ContinuousAt (fun ξ : ℝ ↦ -discD1 c₁ a₀ a₁ a₂ * ξ + discD0 c₁ a₀ a₁ a₂) 0 := by
      fun_prop
    have hv : (0 : ℝ) < -discD1 c₁ a₀ a₁ a₂ * 0 + discD0 c₁ a₀ a₁ a₂ := by simpa using hD₀
    exact (eventually_nhdsWithin_of_eventually_nhds (hc0 (Ioi_mem_nhds hv))).mono fun _ h ↦ h.le
  have hp6 : ∀ᶠ ξ in 𝓝[>] (0 : ℝ), 3 * ξ < a₂ := by
    have hc0 : ContinuousAt (fun ξ : ℝ ↦ a₂ - 3 * ξ) 0 := by fun_prop
    have hv : (0 : ℝ) < a₂ - 3 * 0 := by simpa using ha₂
    exact (eventually_nhdsWithin_of_eventually_nhds (hc0 (Ioi_mem_nhds hv))).mono
      fun _ h ↦ sub_pos.mp h
  have hIoo : ∀ᶠ ξ in 𝓝[>] (0 : ℝ), ξ ∈ Set.Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT one_pos
  have hall := hIoo.and (hp1.and (hp2.and (hp3.and (hp4.and (hp5.and hp6)))))
  exact ⟨hcond, hB₀, hB₁, hD₀, hall.exists⟩

/-- Small-`a₀` linear convergence criterion for the discrete third-order GIMVI scheme. -/
theorem linear_convergence_of_small_a0_discrete {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {Ω : Set H} {F g : H → H} {h : H → EReal}
    (hφ : TauCeti.IsProper (constrainedCost Ω h))
    (hconv : Convex ℝ {p : H × ℝ | constrainedCost Ω h p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous (constrainedCost Ω h))
    {lam η ζ β γ a₀ a₁ a₂ : ℝ}
    (hF_lip : ∀ w v : H, ‖F w - F v‖ ≤ η * ‖w - v‖)
    (hF_mon : IsStronglyMonotoneOperator lam F)
    (hg_lip : ∀ w v : H, ‖g w - g v‖ ≤ β * ‖w - v‖)
    (hcoupl : IsStronglyCoupledMonotone ζ F g)
    (hγ : 0 < γ) (hc : 0 < gimviC lam η ζ β γ)
    {wStar : H} (hwStar : IsGimviSol Ω F g h wStar)
    (ha₀ : 0 < a₀) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (ha₂_lt : a₂ < 2) (ha₁_gt : max 0 (a₂ - 1) < a₁)
    (ha₁_lt : a₁ < a₂ ^ 2 / (a₂ + 2))
    (ha₀_lt : a₀ < gimviC1 lam η ζ β γ * min (a₁ ^ 2 / (a₁ + 2 * a₂)) (1 - a₂ + a₁))
    {w : ℕ → H} (hw : IsDiscreteThirdOrderSol Ω F g h γ a₀ a₁ a₂ w) :
    ∃ Q > 0, ∃ q : ℝ, 0 < q ∧ q < 1 ∧ ∀ k : ℕ, ‖w k - wStar‖ ≤ Q * q ^ k := by
  obtain ⟨hcond, _, _, _, ξ, hξIoo, h47, h48, h49, h410, h411, h412⟩ :=
    exists_xi_of_small_a0_discrete hc ha₀ ha₁ ha₂ ha₂_lt ha₁_gt ha₁_lt ha₀_lt
  exact linear_convergence_discreteThirdOrderSol hφ hconv hlsc hF_lip hF_mon hg_lip hcoupl hγ hc
    hwStar ha₀ ha₁ hcond
    ⟨ξ, hξIoo.1, hξIoo.2.ne, h47, h48, h49, h410, h411, h412⟩ hw

/-- Common parameter selection satisfying both the small-`a₀` continuous conditions and the
small-`a₀` discrete conditions (together with `IsDiscreteCoeffCond`), and guaranteeing linear
convergence of `discreteTrajectory`. -/
theorem common_param_selection {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {Ω : Set H} {F g : H → H} {h : H → EReal}
    (hφ : TauCeti.IsProper (constrainedCost Ω h))
    (hconv : Convex ℝ {p : H × ℝ | constrainedCost Ω h p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous (constrainedCost Ω h))
    {lam η ζ β γ a₀ a₁ a₂ : ℝ}
    (hF_lip : ∀ w v : H, ‖F w - F v‖ ≤ η * ‖w - v‖)
    (hF_mon : IsStronglyMonotoneOperator lam F)
    (hg_lip : ∀ w v : H, ‖g w - g v‖ ≤ β * ‖w - v‖)
    (hcoupl : IsStronglyCoupledMonotone ζ F g)
    (hγ : 0 < γ) (hc : 0 < gimviC lam η ζ β γ)
    {wStar : H} (hwStar : IsGimviSol Ω F g h wStar)
    (ha₂ : 0 < a₂) (ha₂_lt : a₂ < 1)
    (ha₁ : 0 < a₁) (ha₁_lt : a₁ < a₂ ^ 2 / (a₂ + 2))
    (ha₀ : 0 < a₀)
    (ha₀_lt : a₀ < gimviC1 lam η ζ β γ * min (1 / 3 * a₁ * a₂) (a₁ ^ 2 / (a₁ + 2 * a₂)))
    (w₀ w₁ w₂ : H) :
    (a₁ < a₂ ^ 2 / 2 ∧
      a₀ < gimviC1 lam η ζ β γ * min (a₁ * a₂ / 3) (a₁ ^ 2 / (2 * a₂))) ∧
    (a₂ < 2 ∧ max 0 (a₂ - 1) < a₁ ∧ a₁ < a₂ ^ 2 / (a₂ + 2) ∧
      a₀ < gimviC1 lam η ζ β γ * min (a₁ ^ 2 / (a₁ + 2 * a₂)) (1 - a₂ + a₁) ∧
      IsDiscreteCoeffCond (gimviC1 lam η ζ β γ) a₀ a₁ a₂) ∧
    (∃ Q > 0, ∃ q : ℝ, 0 < q ∧ q < 1 ∧
      ∀ k : ℕ, ‖discreteTrajectory Ω F g h γ a₀ a₁ a₂ w₀ w₁ w₂ k - wStar‖ ≤ Q * q ^ k) := by
  set c₁ := gimviC1 lam η ζ β γ
  have hden_pos : 0 < a₁ + 2 * a₂ := by positivity
  have hmin_pos : 0 < min (1 / 3 * a₁ * a₂) (a₁ ^ 2 / (a₁ + 2 * a₂)) :=
    lt_min (by positivity) (div_pos (sq_pos_of_pos ha₁) hden_pos)
  have hc₁_pos : 0 < c₁ := by
    by_contra hle; push Not at hle
    linarith [mul_nonpos_of_nonpos_of_nonneg hle hmin_pos.le]
  have ha₁_cont : a₁ < a₂ ^ 2 / 2 := by
    have hlt : a₂ ^ 2 / (a₂ + 2) < a₂ ^ 2 / 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
      nlinarith [sq_pos_of_pos ha₂]
    exact ha₁_lt.trans hlt
  have ha₀_cont : a₀ < c₁ * min (a₁ * a₂ / 3) (a₁ ^ 2 / (2 * a₂)) := by
    have hcmp1 : 1 / 3 * a₁ * a₂ ≤ a₁ * a₂ / 3 := by linarith
    have hcmp2 : a₁ ^ 2 / (a₁ + 2 * a₂) ≤ a₁ ^ 2 / (2 * a₂) := by
      rw [div_le_div_iff₀ hden_pos (by positivity)]
      nlinarith [sq_pos_of_pos ha₁]
    have hmin_le := min_le_min hcmp1 hcmp2
    exact ha₀_lt.trans_le (mul_le_mul_of_nonneg_left hmin_le hc₁_pos.le)
  have ha₂_disc : a₂ < 2 := by linarith
  have ha₁_gt_disc : max 0 (a₂ - 1) < a₁ := by
    rw [max_lt_iff]; exact ⟨ha₁, by linarith⟩
  have ha₀_disc : a₀ < c₁ * min (a₁ ^ 2 / (a₁ + 2 * a₂)) (1 - a₂ + a₁) := by
    have h1 : a₁ ^ 2 / (a₁ + 2 * a₂) ≤ a₁ := by
      rw [div_le_iff₀ hden_pos]; nlinarith
    have h2 : a₁ ^ 2 / (a₁ + 2 * a₂) ≤ 1 - a₂ + a₁ := by linarith
    have hle : min (1 / 3 * a₁ * a₂) (a₁ ^ 2 / (a₁ + 2 * a₂)) ≤
        min (a₁ ^ 2 / (a₁ + 2 * a₂)) (1 - a₂ + a₁) :=
      le_min (min_le_right _ _) ((min_le_right _ _).trans h2)
    exact ha₀_lt.trans_le (mul_le_mul_of_nonneg_left hle hc₁_pos.le)
  obtain ⟨hcond, _, _, _, _⟩ :=
    exists_xi_of_small_a0_discrete hc ha₀ ha₁ ha₂ ha₂_disc ha₁_gt_disc ha₁_lt ha₀_disc
  have hconv_lin := linear_convergence_of_small_a0_discrete hφ hconv hlsc hF_lip hF_mon hg_lip
    hcoupl hγ hc hwStar ha₀ ha₁ ha₂ ha₂_disc ha₁_gt_disc ha₁_lt ha₀_disc
    (isDiscreteThirdOrderSol_discreteTrajectory Ω F g h γ a₀ a₁ a₂ w₀ w₁ w₂)
  exact ⟨⟨ha₁_cont, ha₀_cont⟩, ⟨ha₂_disc, ha₁_gt_disc, ha₁_lt, ha₀_disc, hcond⟩, hconv_lin⟩

end ParameterSelection

/-! ### Joint Intended-Domain Non-Vacuity Witness -/

section NonVacuity

private lemma lineZero_closed_convex_nonempty :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 0 = 0}
    Ω.Nonempty ∧ IsClosed Ω ∧ Convex ℝ Ω := by
  refine ⟨⟨0, rfl⟩, isClosed_eq (EuclideanSpace.proj (ι := Fin 2) 0).continuous continuous_const,
    fun x hx y hy a b _ _ _ ↦ ?_⟩
  simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
  rw [hx, hy]; ring

/-- Joint intended-domain non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` with
`Ω = {x | x 0 = 0}`, non-identity rotation-scaling `F`, `g`, non-constant quadratic `h`, and
explicit parameters satisfying the common continuous/discrete selection, small-`a₀` criterion,
and general linear-convergence hypotheses (with explicit `ξ ∈ Set.Ioo 0 1`) together with linear
convergence of a nontrivial `discreteTrajectory`. -/
theorem discrete_intended_domain_witness :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 0 = 0}
    let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ !₂[(4 / 5 : ℝ) * x 0 - (3 / 5 : ℝ) * x 1, (3 / 5 : ℝ) * x 0 + (4 / 5 : ℝ) * x 1]
    let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ (3 : ℝ) • x
    let h : EuclideanSpace ℝ (Fin 2) → EReal := fun x ↦ ((x 1 ^ 2 : ℝ) : EReal)
    let lam : ℝ := 4 / 5
    let η : ℝ := 1
    let ζ : ℝ := 12 / 5
    let β : ℝ := 3
    let γ : ℝ := 1 / 3
    let a₂ : ℝ := 1 / 2
    let a₁ : ℝ := 1 / 20
    let a₀ : ℝ := 1 / 40000
    let ξ : ℝ := 1 / 1000000000
    let w₀ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    TauCeti.IsProper (constrainedCost Ω h) ∧
      Convex ℝ {p : EuclideanSpace ℝ (Fin 2) × ℝ | constrainedCost Ω h p.1 ≤ p.2} ∧
      LowerSemicontinuous (constrainedCost Ω h) ∧
      (∀ u v, ‖F u - F v‖ ≤ η * ‖u - v‖) ∧ IsStronglyMonotoneOperator lam F ∧
      (∀ u v, ‖g u - g v‖ ≤ β * ‖u - v‖) ∧ IsStronglyCoupledMonotone ζ F g ∧
      0 < γ ∧ 0 < gimviC lam η ζ β γ ∧ IsGimviSol Ω F g h 0 ∧
      a₂ < 1 ∧ a₁ < a₂ ^ 2 / (a₂ + 2) ∧
      a₀ < gimviC1 lam η ζ β γ * min (1 / 3 * a₁ * a₂) (a₁ ^ 2 / (a₁ + 2 * a₂)) ∧
      IsDiscreteCoeffCond (gimviC1 lam η ζ β γ) a₀ a₁ a₂ ∧
      ξ ∈ Set.Ioo (0 : ℝ) 1 ∧
      0 ≤ -ξ ^ 3 + a₂ * ξ ^ 2 - a₁ * ξ + gimviC1 lam η ζ β γ * gimviC lam η ζ β γ ^ 2 * a₀ ∧
      0 ≤ discB2 (gimviC1 lam η ζ β γ) a₀ a₁ * ξ ^ 2 -
        discB1 (gimviC1 lam η ζ β γ) a₀ a₁ a₂ * ξ + discB0 (gimviC1 lam η ζ β γ) a₀ a₁ a₂ ∧
      0 ≤ 3 * ξ ^ 2 - 2 * a₂ * ξ + a₁ ∧
      0 ≤ -2 * discB2 (gimviC1 lam η ζ β γ) a₀ a₁ * ξ +
        discB1 (gimviC1 lam η ζ β γ) a₀ a₁ a₂ ∧
      0 ≤ -discD1 (gimviC1 lam η ζ β γ) a₀ a₁ a₂ * ξ +
        discD0 (gimviC1 lam η ζ β γ) a₀ a₁ a₂ ∧
      3 * ξ < a₂ ∧
      w₀ ≠ 0 ∧
      ∃ Q > 0, ∃ q : ℝ, 0 < q ∧ q < 1 ∧
        ∀ k : ℕ, ‖discreteTrajectory Ω F g h γ a₀ a₁ a₂ w₀ w₀ w₀ k - 0‖ ≤ Q * q ^ k := by
  intro Ω F g h lam η ζ β γ a₂ a₁ a₀ ξ w₀
  obtain ⟨hne, hclosed, hconvΩ⟩ := lineZero_closed_convex_nonempty
  have hφ : TauCeti.IsProper (constrainedCost Ω h) :=
    isProper_constrainedCost_coe hne (fun x ↦ x 1 ^ 2)
  have hh₀_conv : ConvexOn ℝ Ω (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1 ^ 2) := by
    refine ⟨hconvΩ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have heq : ((a • x + b • y) 1) ^ 2 = (a * x 1 + b * y 1) ^ 2 := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    dsimp only; rw [heq, smul_eq_mul, smul_eq_mul]
    nlinarith [mul_nonneg ha hb, sq_nonneg (x 1 - y 1)]
  have hconv : Convex ℝ {p : EuclideanSpace ℝ (Fin 2) × ℝ | constrainedCost Ω h p.1 ≤ p.2} :=
    convex_epigraph_constrainedCost_coe hh₀_conv
  have hh₀_cont : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1 ^ 2) :=
    ((EuclideanSpace.proj (ι := Fin 2) 1).continuous).pow 2
  have hlsc : LowerSemicontinuous (constrainedCost Ω h) :=
    lowerSemicontinuous_constrainedCost_coe_of_continuousOn hclosed hh₀_cont.continuousOn
  have hF_sub (u v : EuclideanSpace ℝ (Fin 2)) : F u - F v = F (u - v) := by
    ext i; fin_cases i <;> simp [F] <;> ring
  have hF_norm (u : EuclideanSpace ℝ (Fin 2)) : ‖F u‖ = ‖u‖ := by
    have hsq : ‖F u‖ ^ 2 = ‖u‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
        Fin.sum_univ_two, Fin.sum_univ_two]
      simp [F]; ring
    nlinarith [norm_nonneg (F u), norm_nonneg u]
  have hF_lip : ∀ u v, ‖F u - F v‖ ≤ η * ‖u - v‖ := fun u v ↦ by
    rw [hF_sub, hF_norm, one_mul]
  have hF_mon : IsStronglyMonotoneOperator lam F := fun u v ↦ by
    rw [hF_sub, PiLp.inner_apply, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
      Fin.sum_univ_two]
    simp only [F, Fin.isValue, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      RCLike.inner_apply, conj_trivial]
    dsimp only [lam]; ring_nf; rfl
  have hg_sub (u v : EuclideanSpace ℝ (Fin 2)) : g u - g v = (3 : ℝ) • (u - v) := by
    simp [g, smul_sub]
  have hg_lip : ∀ u v, ‖g u - g v‖ ≤ β * ‖u - v‖ := fun u v ↦ by
    rw [hg_sub, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
  have hcoupl : IsStronglyCoupledMonotone ζ F g := fun u v ↦ by
    rw [hF_sub, hg_sub, inner_smul_right, PiLp.inner_apply, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [F, Fin.isValue, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      RCLike.inner_apply, conj_trivial]
    dsimp only [ζ]; ring_nf; rfl
  have hc : 0 < gimviC lam η ζ β γ := by
    rw [gimviC_def]; norm_num [lam, η, ζ, β, γ]
  have hsol0 : IsGimviSol Ω F g h 0 := by
    rw [isGimviSol_coe_iff]
    refine ⟨by simp [Ω, F], fun v _ ↦ ?_⟩
    have hg0 : g 0 = 0 := by simp [g]
    have hF0 : F 0 = 0 := by ext i; fin_cases i <;> simp [F]
    rw [hg0, hF0, inner_zero_left]
    simpa [PiLp.zero_apply] using sq_nonneg (v 1)
  have hc_val : gimviC lam η ζ β γ = 1 / 10 := by rw [gimviC_def]; norm_num [lam, η, ζ, β, γ]
  have hc₁_val : gimviC1 lam η ζ β γ = 1 / 90 := by
    rw [gimviC1_def, hc_val]; norm_num [η, γ, β]
  have hcond : IsDiscreteCoeffCond (gimviC1 lam η ζ β γ) a₀ a₁ a₂ := by
    rw [isDiscreteCoeffCond_iff, hc₁_val]; norm_num [a₀, a₁, a₂]
  have ha₀_common :
      a₀ < gimviC1 lam η ζ β γ * min (1 / 3 * a₁ * a₂) (a₁ ^ 2 / (a₁ + 2 * a₂)) := by
    rw [hc₁_val]; norm_num [a₀, a₁, a₂]
  have hw0_ne : w₀ ≠ 0 := fun heq ↦ by
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) heq
    simp [w₀] at h0
  obtain ⟨_, _, hconv_lin⟩ := common_param_selection hφ hconv hlsc hF_lip hF_mon hg_lip hcoupl
    (by norm_num : 0 < γ) hc hsol0 (by norm_num : 0 < a₂) (by norm_num : a₂ < 1)
    (by norm_num : 0 < a₁) (by norm_num : a₁ < a₂ ^ 2 / (a₂ + 2))
    (by norm_num : 0 < a₀) ha₀_common w₀ w₀ w₀
  refine ⟨hφ, hconv, hlsc, hF_lip, hF_mon, hg_lip, hcoupl, by norm_num, hc, hsol0,
    by norm_num, by norm_num, ha₀_common, hcond, ⟨by norm_num, by norm_num⟩, ?_, ?_, ?_, ?_, ?_,
    by norm_num, hw0_ne, hconv_lin⟩
  · rw [hc₁_val, hc_val]; norm_num [a₀, a₁, a₂, ξ]
  · rw [hc₁_val, discB2_def, discB1_def, discB0_def]; norm_num [a₀, a₁, a₂, ξ]
  · norm_num [a₁, a₂, ξ]
  · rw [hc₁_val, discB2_def, discB1_def]; norm_num [a₀, a₁, a₂, ξ]
  · rw [hc₁_val, discD1_def, discD0_def]; norm_num [a₀, a₁, a₂, ξ]

end NonVacuity

end Papers.arxiv_2602_11817
