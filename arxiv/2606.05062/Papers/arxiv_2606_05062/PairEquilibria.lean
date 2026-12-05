module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaume Llabrés, Maxi San Miguel, Raúl Toral,
   "Partisan voter model on complex networks: Dynamics of local ordering", arXiv:2606.05062
   (v2), https://arxiv.org/abs/2606.05062, DOI: https://doi.org/10.1016/j.chaos.2026.118987.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_05062.MeanField
public import Papers.arxiv_2606_05062.ReducedPA

/-!
# Partisan Voter Model on Complex Networks: Pair-Approximation Equilibria

Formalizes the stationary-state analysis of Section 3 and Appendix A of Jaume Llabrés, Maxi
San Miguel, and Raúl Toral, *Partisan voter model on complex networks: Dynamics of local ordering*
(`arXiv:2606.05062v2`), including the coexistence fixed point, conservation of total active-link
density `ρ_st = ξ` across partisan bias `ε`, reduction to the standard voter manifold at `ε = 0`,
dense-network convergence to the mean-field limit as `μ → ∞`, and a counterexample to the printed
`1 ± Δ` denominators in Appendix A, Equations (A10c)–(A10f). All results are proved under standard
Lean axioms.

## Main declarations

- `fullPaDeltaRhs`, `fullPaSigmaRhs`, `IsFullPAFixedPoint`: closed 6-variable pair-approximation
  ODE system (Appendix A, Equations (A10a)–(A10f) with exact `1 ± 2Δ` group denominators).
- `paCoexistenceXi`: stationary total active-link density `ξ = (μ - 2) / (2(μ - 1))`
  (Equation (22)).
- `isFullPAFixedPoint_coexistence`, `fullPa_coexistence_total_rho`: exact coexistence fixed point
  and independence of `ρ_st = ξ` from `ε` (Equations (20)–(23)).
- `fullPa_coexistence_monotone`: increasing `ε ∈ [0, 1]` enhances `ρ^s_st` while suppressing
  `ρ^+_st`, `ρ^-_st`, and `ρ^u_st`.
- `isFullPAFixedPoint_voter_manifold`: at `ε = 0`, the continuous family `ρ = ξ(1 - m^2)` is
  stationary.
- `tendsto_paCoexistenceXi`, `tendsto_fullPa_coexistence_meanField`: dense-network limit `μ → ∞`
  recovering the mean-field active-link densities (Equation (14)).
- `printedFullPaRhoPlusRhs`, `fullPaRhoPlusRhs_ne_printed_counterexample`: concrete counterexample
  showing the printed `1 ± Δ` denominators in Equations (A10c)–(A10f) differ from the exact
  master-equation drift whenever `Δ ≠ 0` (see `README.md ## Formalization Notes`).

## Source correspondence

- `main_v3_arXiv.tex`, Section 3 (Equations (20)–(23)) and Appendix A (Equations (A10a)–(A10f)).
-/

public section

namespace Papers.arxiv_2606_05062

open Filter

section CoexistenceEquilibrium

/-- Right-hand side `dΔ/dt = (ε / 2)(ρ^+ - ρ^-)` of the 6-variable pair-approximation ODE for
imbalance `Δ` (`main_v3_arXiv.tex`, Appendix A, Eq. (A10a)). -/
@[expose] noncomputable def fullPaDeltaRhs (ε rp rm : ℝ) : ℝ :=
  ε / 2 * (rp - rm)

theorem fullPaDeltaRhs_def (ε rp rm : ℝ) :
    fullPaDeltaRhs ε rp rm = ε / 2 * (rp - rm) := rfl

/-- Right-hand side `dΣ/dt = (1 / 2)[ε(ρ^+ + ρ^-) + (1 + ε)ρ^u - (1 - ε)ρ^s]` of the 6-variable
pair-approximation ODE for satisfied-agent density `Σ` (`main_v3_arXiv.tex`, Appendix A, Eq.
(A10b)). -/
@[expose] noncomputable def fullPaSigmaRhs (ε rp rm rs ru : ℝ) : ℝ :=
  1 / 2 * (ε * (rp + rm) + (1 + ε) * ru - (1 - ε) * rs)

theorem fullPaSigmaRhs_def (ε rp rm rs ru : ℝ) :
    fullPaSigmaRhs ε rp rm rs ru =
      1 / 2 * (ε * (rp + rm) + (1 + ε) * ru - (1 - ε) * rs) := rfl

/-- Stationary-point predicate for the closed 6-variable pair-approximation ODE system
(Appendix A, Equations (A10a)–(A10f) with exact `1 ± 2Δ` denominators). -/
@[expose] def IsFullPAFixedPoint (μ ε Δ S rp rm rs ru : ℝ) : Prop :=
  fullPaDeltaRhs ε rp rm = 0 ∧
  fullPaSigmaRhs ε rp rm rs ru = 0 ∧
  fullPaRhoPlusRhs μ ε Δ S rp rs ru = 0 ∧
  fullPaRhoMinusRhs μ ε Δ S rm rs ru = 0 ∧
  fullPaRhoSatRhs μ ε Δ S rp rm rs ru = 0 ∧
  fullPaRhoUnsatRhs μ ε Δ S rp rm rs ru = 0

@[simp]
theorem isFullPAFixedPoint_iff (μ ε Δ S rp rm rs ru : ℝ) :
    IsFullPAFixedPoint μ ε Δ S rp rm rs ru ↔
      fullPaDeltaRhs ε rp rm = 0 ∧
      fullPaSigmaRhs ε rp rm rs ru = 0 ∧
      fullPaRhoPlusRhs μ ε Δ S rp rs ru = 0 ∧
      fullPaRhoMinusRhs μ ε Δ S rm rs ru = 0 ∧
      fullPaRhoSatRhs μ ε Δ S rp rm rs ru = 0 ∧
      fullPaRhoUnsatRhs μ ε Δ S rp rm rs ru = 0 := Iff.rfl

/-- Stationary total density of active links `ξ = (μ - 2) / (2(μ - 1))` in the pair
approximation (`main_v3_arXiv.tex`, Eq. (22)). -/
@[expose] noncomputable def paCoexistenceXi (μ : ℝ) : ℝ :=
  (μ - 2) / (2 * (μ - 1))

theorem paCoexistenceXi_def (μ : ℝ) :
    paCoexistenceXi μ = (μ - 2) / (2 * (μ - 1)) := rfl

/-- Absorbing all-`+1` consensus fixed point
`(Δ_st, Σ_st, ρ^+_st, ρ^-_st, ρ^s_st, ρ^u_st) = (1/2, 1/2, 0, 0, 0, 0)` of the 6-variable pair
approximation (`main_v3_arXiv.tex`, Eq. (20)). -/
theorem isFullPAFixedPoint_consensus_plus (μ ε : ℝ) :
    IsFullPAFixedPoint μ ε (1 / 2) (1 / 2) 0 0 0 0 := by
  simp [isFullPAFixedPoint_iff, fullPaDeltaRhs_def, fullPaSigmaRhs_def,
    fullPaRhoPlusRhs_def, fullPaRhoMinusRhs_def, fullPaRhoSatRhs_def, fullPaRhoUnsatRhs_def]

/-- Absorbing all-`-1` consensus fixed point
`(Δ_st, Σ_st, ρ^+_st, ρ^-_st, ρ^s_st, ρ^u_st) = (-1/2, 1/2, 0, 0, 0, 0)` of the 6-variable pair
approximation (`main_v3_arXiv.tex`, Eq. (20)). -/
theorem isFullPAFixedPoint_consensus_minus (μ ε : ℝ) :
    IsFullPAFixedPoint μ ε (-(1 / 2)) (1 / 2) 0 0 0 0 := by
  simp [isFullPAFixedPoint_iff, fullPaDeltaRhs_def, fullPaSigmaRhs_def,
    fullPaRhoPlusRhs_def, fullPaRhoMinusRhs_def, fullPaRhoSatRhs_def, fullPaRhoUnsatRhs_def]

/-- Coexistence stationary state
`(Δ_st, Σ_st, ρ^+_st, ρ^-_st, ρ^s_st, ρ^u_st) = (0, (1+ε)/2, ξ(1-ε^2)/4, ..., ξ(1-ε)^2/4)`
of the 6-variable pair approximation (`main_v3_arXiv.tex`, Eq. (21)). -/
theorem isFullPAFixedPoint_coexistence {μ ε : ℝ} (hμ0 : μ ≠ 0) (hμ1 : μ ≠ 1)
    (hεp : 1 + ε ≠ 0) (hεm : 1 - ε ≠ 0) :
    let ξ := paCoexistenceXi μ
    IsFullPAFixedPoint μ ε 0 ((1 + ε) / 2)
      (ξ / 4 * (1 - ε ^ 2)) (ξ / 4 * (1 - ε ^ 2))
      (ξ / 4 * (1 + ε) ^ 2) (ξ / 4 * (1 - ε) ^ 2) := by
  intro ξ
  have hm1 : μ - 1 ≠ 0 := sub_ne_zero.mpr hμ1
  have h1 : (1 + ε) / 2 + (0 : ℝ) = (1 + ε) / 2 := add_zero _
  have h2 : (1 + ε) / 2 - (0 : ℝ) = (1 + ε) / 2 := sub_zero _
  have h3 : 1 - (1 + ε) / 2 - (0 : ℝ) = (1 - ε) / 2 := by ring
  have h4 : 1 - (1 + ε) / 2 + (0 : ℝ) = (1 - ε) / 2 := by ring
  rw [isFullPAFixedPoint_iff, fullPaDeltaRhs_def, fullPaSigmaRhs_def,
    fullPaRhoPlusRhs_def, fullPaRhoMinusRhs_def, fullPaRhoSatRhs_def, fullPaRhoUnsatRhs_def,
    h1, h2, h3, h4]
  have hξ : ξ = (μ - 2) / (2 * (μ - 1)) := rfl
  refine ⟨by ring, by ring, ?_, ?_, ?_, ?_⟩
  · rw [hξ]
    field_simp [hμ0, hm1, hεp, hεm]
    ring
  · rw [hξ]
    field_simp [hμ0, hm1, hεp, hεm]
    ring
  · rw [hξ]
    field_simp [hμ0, hm1, hεp, hεm]
    ring
  · rw [hξ]
    field_simp [hμ0, hm1, hεp, hεm]
    ring

/-- The total stationary density of active links `ρ_st = ρ^+_st + ρ^-_st + ρ^s_st + ρ^u_st`
equals `ξ = (μ - 2) / (2(μ - 1))`, independent of `ε` (`main_v3_arXiv.tex`, Eq. (23)). -/
theorem fullPa_coexistence_total_rho (μ ε : ℝ) :
    let ξ := paCoexistenceXi μ
    ξ / 4 * (1 - ε ^ 2) + ξ / 4 * (1 - ε ^ 2) +
      ξ / 4 * (1 + ε) ^ 2 + ξ / 4 * (1 - ε) ^ 2 = ξ := by
  intro ξ
  ring

/-- Increasing `ε ∈ [0, 1]` on a network with `μ > 2` (`ξ > 0`) enhances `ρ^s_st` while
reducing `ρ^+_st`, `ρ^-_st`, and `ρ^u_st` (`main_v3_arXiv.tex`, Section 3). -/
theorem fullPa_coexistence_monotone {μ ε₁ ε₂ : ℝ} (hμ : 2 < μ)
    (hε1 : 0 ≤ ε₁) (hε12 : ε₁ < ε₂) (hε2 : ε₂ ≤ 1) :
    let ξ := paCoexistenceXi μ
    ξ / 4 * (1 + ε₁) ^ 2 < ξ / 4 * (1 + ε₂) ^ 2 ∧
    ξ / 4 * (1 - ε₂ ^ 2) < ξ / 4 * (1 - ε₁ ^ 2) ∧
    ξ / 4 * (1 - ε₂) ^ 2 < ξ / 4 * (1 - ε₁) ^ 2 := by
  intro ξ
  have hξpos : 0 < ξ := by
    change 0 < (μ - 2) / (2 * (μ - 1))
    have hnum : 0 < μ - 2 := by linarith
    have hden : 0 < 2 * (μ - 1) := by linarith
    exact div_pos hnum hden
  refine ⟨?_, ?_, ?_⟩
  · have hsq : (1 + ε₁) ^ 2 < (1 + ε₂) ^ 2 := by nlinarith
    nlinarith
  · have hsq : ε₁ ^ 2 < ε₂ ^ 2 := by nlinarith
    nlinarith
  · have hsq : (1 - ε₂) ^ 2 < (1 - ε₁) ^ 2 := by nlinarith
    nlinarith

/-- In the standard voter limit `ε = 0`, any magnetization `m = 2Δ` (`Δ ∈ (-1/2, 1/2)`) with
`Σ = 1/2` and total active-link density `ρ = ξ (1 - m^2) = ξ (1 - 4Δ^2)` defines a stationary
point of the 6-variable pair approximation (`main_v3_arXiv.tex`, Section 3). -/
theorem isFullPAFixedPoint_voter_manifold {μ Δ : ℝ} (hμ0 : μ ≠ 0) (hμ1 : μ ≠ 1)
    (hΔ : Δ ∈ Set.Ioo (-1 / 2) (1 / 2)) :
    let ξ := paCoexistenceXi μ
    let ρ := ξ * (1 - 4 * Δ ^ 2)
    IsFullPAFixedPoint μ 0 Δ (1 / 2)
      (reducedAnsatzPlus Δ (1 / 2) ρ) (reducedAnsatzMinus Δ (1 / 2) ρ)
      (reducedAnsatzSat Δ (1 / 2) ρ) (reducedAnsatzUnsat Δ (1 / 2) ρ) := by
  intro ξ ρ
  have hm1 : μ - 1 ≠ 0 := sub_ne_zero.mpr hμ1
  have h1p : 1 + 2 * Δ ≠ 0 := by linarith [hΔ.1]
  have h1m : 1 - 2 * Δ ≠ 0 := by linarith [hΔ.2]
  have hsq : 1 - 4 * Δ ^ 2 = (1 + 2 * Δ) * (1 - 2 * Δ) := by ring
  have hredPlus : reducedAnsatzPlus Δ (1 / 2) ρ = ξ * (1 + 2 * Δ) * (1 - 2 * Δ) / 4 := by
    change (1 / 2 + Δ) * (1 - 1 / 2 - Δ) * (ξ * (1 - 4 * Δ ^ 2)) / (1 - 4 * Δ ^ 2) = _
    rw [hsq]
    field_simp [h1p, h1m]
    ring
  have hredMinus : reducedAnsatzMinus Δ (1 / 2) ρ = ξ * (1 + 2 * Δ) * (1 - 2 * Δ) / 4 := by
    change (1 - 1 / 2 + Δ) * (1 / 2 - Δ) * (ξ * (1 - 4 * Δ ^ 2)) / (1 - 4 * Δ ^ 2) = _
    rw [hsq]
    field_simp [h1p, h1m]
    ring
  have hredSat : reducedAnsatzSat Δ (1 / 2) ρ = ξ * (1 + 2 * Δ) * (1 - 2 * Δ) / 4 := by
    change (1 / 2 + Δ) * (1 / 2 - Δ) * (ξ * (1 - 4 * Δ ^ 2)) / (1 - 4 * Δ ^ 2) = _
    rw [hsq]
    field_simp [h1p, h1m]
    ring
  have hredUnsat : reducedAnsatzUnsat Δ (1 / 2) ρ = ξ * (1 + 2 * Δ) * (1 - 2 * Δ) / 4 := by
    change (1 - 1 / 2 + Δ) * (1 - 1 / 2 - Δ) * (ξ * (1 - 4 * Δ ^ 2)) / (1 - 4 * Δ ^ 2) = _
    rw [hsq]
    field_simp [h1p, h1m]
    ring
  have hd1 : (1 / 2 : ℝ) + Δ = (1 + 2 * Δ) / 2 := by ring
  have hd2 : 1 - (1 / 2 : ℝ) - Δ = (1 - 2 * Δ) / 2 := by ring
  have hd3 : (1 / 2 : ℝ) - Δ = (1 - 2 * Δ) / 2 := by ring
  have hd4 : 1 - (1 / 2 : ℝ) + Δ = (1 + 2 * Δ) / 2 := by ring
  have hξ : ξ = (μ - 2) / (2 * (μ - 1)) := rfl
  rw [isFullPAFixedPoint_iff, fullPaDeltaRhs_def, fullPaSigmaRhs_def,
    fullPaRhoPlusRhs_def, fullPaRhoMinusRhs_def, fullPaRhoSatRhs_def, fullPaRhoUnsatRhs_def,
    hredPlus, hredMinus, hredSat, hredUnsat, hd1, hd2, hd3, hd4]
  refine ⟨by ring, by ring, ?_, ?_, ?_, ?_⟩
  · rw [hξ]
    field_simp [hμ0, hm1, h1p, h1m]
    ring
  · rw [hξ]
    field_simp [hμ0, hm1, h1p, h1m]
    ring
  · rw [hξ]
    field_simp [hμ0, hm1, h1p, h1m]
    ring
  · rw [hξ]
    field_simp [hμ0, hm1, h1p, h1m]
    ring

/-- Dense-network limit `ξ(μ) → 1 / 2` as `μ → ∞` (`main_v3_arXiv.tex`, Section 3). -/
theorem tendsto_paCoexistenceXi :
    Tendsto paCoexistenceXi atTop (nhds (1 / 2)) := by
  have h1 : Tendsto (fun μ : ℝ ↦ μ - 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop (-1) tendsto_id
  have h2 : Tendsto (fun μ : ℝ ↦ 1 / 2 - 1 / (2 * (μ - 1))) atTop (nhds (1 / 2 - 0)) :=
    tendsto_const_nhds.sub
      (tendsto_const_nhds.div_atTop (h1.const_mul_atTop (by norm_num : (0 : ℝ) < 2)))
  rw [sub_zero] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with μ hμ
  have hm1 : μ - 1 ≠ 0 := sub_ne_zero.mpr hμ.ne'
  rw [paCoexistenceXi_def]
  field_simp [hm1]
  ring

/-- In the dense-network limit `μ → ∞`, the pair-approximation coexistence densities converge to
the mean-field coexistence values of Equation (14) (`main_v3_arXiv.tex`, Section 3). -/
theorem tendsto_fullPa_coexistence_meanField (ε : ℝ) :
    Tendsto (fun μ : ℝ ↦ paCoexistenceXi μ / 4 * (1 - ε ^ 2)) atTop
      (nhds ((1 - ε ^ 2) / 8)) ∧
    Tendsto (fun μ : ℝ ↦ paCoexistenceXi μ / 4 * (1 + ε) ^ 2) atTop
      (nhds ((1 + ε) ^ 2 / 8)) ∧
    Tendsto (fun μ : ℝ ↦ paCoexistenceXi μ / 4 * (1 - ε) ^ 2) atTop
      (nhds ((1 - ε) ^ 2 / 8)) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := (tendsto_paCoexistenceXi.div_const 4).mul_const (1 - ε ^ 2)
    convert h using 2
    ring
  · have h := (tendsto_paCoexistenceXi.div_const 4).mul_const ((1 + ε) ^ 2)
    convert h using 2
    ring
  · have h := (tendsto_paCoexistenceXi.div_const 4).mul_const ((1 - ε) ^ 2)
    convert h using 2
    ring

end CoexistenceEquilibrium

section PrintedEquationDiscrepancy

/-- As-printed right-hand side of Appendix A, Equation (A10c) in `main_v3_arXiv.tex`, which
prints denominators `1 ± Δ` instead of `2 x_± = 1 ± 2Δ`. -/
@[expose] noncomputable def printedFullPaRhoPlusRhs (μ ε Δ S rp rs ru : ℝ) : ℝ :=
  -rp / μ +
    (μ - 1) / (2 * μ) * (1 - ε) * (rp + rs) *
      ((S + Δ - rp - rs) / (1 + Δ) - rp / (S + Δ)) +
    (μ - 1) / (2 * μ) * (1 + ε) * (rp + ru) *
      ((1 - S - Δ - rp - ru) / (1 - Δ) - rp / (1 - S - Δ))

theorem printedFullPaRhoPlusRhs_def (μ ε Δ S rp rs ru : ℝ) :
    printedFullPaRhoPlusRhs μ ε Δ S rp rs ru =
      -rp / μ +
        (μ - 1) / (2 * μ) * (1 - ε) * (rp + rs) *
          ((S + Δ - rp - rs) / (1 + Δ) - rp / (S + Δ)) +
        (μ - 1) / (2 * μ) * (1 + ε) * (rp + ru) *
          ((1 - S - Δ - rp - ru) / (1 - Δ) - rp / (1 - S - Δ)) := rfl

/-- Counterexample showing that at the interior state `(μ, ε, Δ, Σ, ρ^+, ρ^s, ρ^u) =
(4, 1/2, 1/4, 1/2, 1/8, 1/8, 1/8)`, the exact master-equation drift `fullPaRhoPlusRhs` equals
`-3 / 32`, whereas the printed formula `printedFullPaRhoPlusRhs` with `1 ± Δ` denominators equals
`-29 / 320 ≠ -3 / 32` (`main_v3_arXiv.tex`, Appendix A, Eq. (A10c)). -/
theorem fullPaRhoPlusRhs_ne_printed_counterexample :
    fullPaRhoPlusRhs 4 (1 / 2) (1 / 4) (1 / 2) (1 / 8) (1 / 8) (1 / 8) = -3 / 32 ∧
    printedFullPaRhoPlusRhs 4 (1 / 2) (1 / 4) (1 / 2) (1 / 8) (1 / 8) (1 / 8) = -29 / 320 ∧
    fullPaRhoPlusRhs 4 (1 / 2) (1 / 4) (1 / 2) (1 / 8) (1 / 8) (1 / 8) ≠
      printedFullPaRhoPlusRhs 4 (1 / 2) (1 / 4) (1 / 2) (1 / 8) (1 / 8) (1 / 8) := by
  rw [fullPaRhoPlusRhs_def, printedFullPaRhoPlusRhs_def]
  refine ⟨by norm_num, by norm_num, by norm_num⟩

end PrintedEquationDiscrepancy

end Papers.arxiv_2606_05062
