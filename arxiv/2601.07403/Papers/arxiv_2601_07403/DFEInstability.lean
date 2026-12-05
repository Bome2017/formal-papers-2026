module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Burcu Gürbüz, Aytül Gökçe, Joseph Páez Chávez, Thomas Götz, "Modeling and analysis of a novel
   two-strain dengue epidemics model considering secondary infections with increased mortality",
   arXiv:2601.07403, https://arxiv.org/abs/2601.07403. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.ODE.ControlBarrier
public import Papers.arxiv_2601_07403.DFELyapunovEstimate
public import Papers.arxiv_2601_07403.GlobalWellPosedness

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Analysis.ODE.ScalarComparison

/-!
# Nonlinear Lyapunov Instability of the DFE for $\mathcal{R}_0 > 1$
(`arXiv:2601.07403`, Section 3.2)

This module proves the nonlinear instability half of the Section 3.2 Theorem (`twostrainbg.tex`,
lines 546–552): whenever `1 < p.R0`, the disease-free equilibrium `p.dfe` of the 14-compartment
dengue host–vector ODE `vectorField p` is nonlinearly Lyapunov unstable on `admissibleSet`, both
via explicit escaping admissible trajectories (`dfe_unstable_of_one_lt_R0`) and via the canonical
negation `¬ ODE.IsLyapunovStableOn (vectorField p) admissibleSet p.dfe`.

## Main declarations

- `Papers.arxiv_2601_07403.dfe_unstable_of_one_lt_R0`: existence of an isolation radius
  $\varepsilon_0 > 0$ such that arbitrarily close admissible perturbations of `p.dfe` admit global
  admissible trajectories exiting the $\varepsilon_0$-ball around `p.dfe`.
- `Papers.arxiv_2601_07403.not_isLyapunovStableOn_dfe_of_one_lt_R0`: canonical
  `¬ ODE.IsLyapunovStableOn (vectorField p) admissibleSet p.dfe` instability theorem.

## Source correspondence

Corresponds to the $\mathcal{R}_0 > 1$ instability half of the Theorem in
`twostrainbg.tex` (`\label{Subsec:R0}`, lines 546–552).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_07403

open Filter Set Topology

private lemma coeff_V_lower_bound {α S U ε rV surV : ℝ} (hα : 0 < α) (hS : 0 < S) (hU : 0 < U)
    (hε : 0 < ε) (hsurV : 0 < surV)
    (hrV : rV = surV * U ^ 2 / (2 * α * (U + 4 * S))) (hεrV : ε ≤ rV) :
    α * S / U - surV / 2 ≤ α * (S - ε) / (U + 4 * ε) := by
  have hden_pos : 0 < U + 4 * ε := by positivity
  have hK_pos : 0 < α * (U + 4 * S) := by positivity
  have hdiff : α * S / U - α * (S - ε) / (U + 4 * ε) =
      (α * (U + 4 * S) * ε) / (U * (U + 4 * ε)) := by
    field_simp [hU.ne', hden_pos.ne']; ring
  have hden_ge : U ^ 2 ≤ U * (U + 4 * ε) := by nlinarith
  have hnum_pos : 0 < α * (U + 4 * S) * ε := mul_pos hK_pos hε
  have hquot : (α * (U + 4 * S) * ε) / (U * (U + 4 * ε)) ≤
      (α * (U + 4 * S) * rV) / U ^ 2 := by
    have h1 : (α * (U + 4 * S) * ε) / (U * (U + 4 * ε)) ≤
        (α * (U + 4 * S) * ε) / U ^ 2 :=
      div_le_div_of_nonneg_left hnum_pos.le (sq_pos_of_pos hU) hden_ge
    have h2 : (α * (U + 4 * S) * ε) / U ^ 2 ≤ (α * (U + 4 * S) * rV) / U ^ 2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hεrV hK_pos.le) (sq_nonneg U)
    exact h1.trans h2
  have hrV_eval : (α * (U + 4 * S) * rV) / U ^ 2 = surV / 2 := by
    rw [hrV]; field_simp [hU.ne', hK_pos.ne']
  linarith

private lemma coeff_I_lower_bound {c β S U ε rI surI : ℝ} (hc : 0 < c) (hβ : 0 < β)
    (hS : 0 < S) (hU : 0 < U) (hε : 0 < ε) (hsurI : 0 < surI)
    (hrI : rI = surI * S ^ 2 / (2 * c * β * (S + 10 * U))) (hεrI : ε ≤ rI) :
    c * β * U / S - surI / 2 ≤ c * (β * (U - ε) / (S + 10 * ε)) := by
  have hden_pos : 0 < S + 10 * ε := by positivity
  have hK_pos : 0 < c * β * (S + 10 * U) := by positivity
  have hdiff : c * β * U / S - c * (β * (U - ε) / (S + 10 * ε)) =
      (c * β * (S + 10 * U) * ε) / (S * (S + 10 * ε)) := by
    field_simp [hS.ne', hden_pos.ne']; ring
  have hden_ge : S ^ 2 ≤ S * (S + 10 * ε) := by nlinarith
  have hnum_pos : 0 < c * β * (S + 10 * U) * ε := mul_pos hK_pos hε
  have hquot : (c * β * (S + 10 * U) * ε) / (S * (S + 10 * ε)) ≤
      (c * β * (S + 10 * U) * rI) / S ^ 2 := by
    have h1 : (c * β * (S + 10 * U) * ε) / (S * (S + 10 * ε)) ≤
        (c * β * (S + 10 * U) * ε) / S ^ 2 :=
      div_le_div_of_nonneg_left hnum_pos.le (sq_pos_of_pos hS) hden_ge
    have h2 : (c * β * (S + 10 * U) * ε) / S ^ 2 ≤ (c * β * (S + 10 * U) * rI) / S ^ 2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hεrI hK_pos.le) (sq_nonneg S)
    exact h1.trans h2
  have hrI_eval : (c * β * (S + 10 * U) * rI) / S ^ 2 = surI / 2 := by
    rw [hrI]; field_simp [hS.ne', hK_pos.ne']
  linarith

/-- **Nonlinear Lyapunov instability of `p.dfe` for $\mathcal{R}_0 > 1$ (`Subsec:R0` Theorem)**:
When `1 < p.R0`, there exists $\varepsilon_0 > 0$ such that for every $\delta > 0$, there exist
an admissible initial state $x_0$ with `‖x₀ - p.dfe‖ < δ` and a global admissible solution
$\gamma : [0, \infty) \to \mathrm{DengueState}$ with $\gamma(0) = x_0$ that exits the
$\varepsilon_0$-ball around `p.dfe` at some finite time $t \ge 0$ (`ε₀ ≤ ‖γ t - p.dfe‖`). -/
theorem dfe_unstable_of_one_lt_R0 (p : ModelParams) (hR0 : 1 < p.R0) :
    ∃ ε₀ > 0, ∀ δ > 0, ∃ (x₀ : DengueState) (γ : ℝ → DengueState),
      IsAdmissibleState x₀ ∧ ‖x₀ - p.dfe‖ < δ ∧ γ 0 = x₀ ∧
      (∀ t ≥ 0, HasDerivAt γ (vectorField p (γ t)) t) ∧
      (∀ t ≥ 0, IsAdmissibleState (γ t)) ∧
      ∃ t ≥ 0, ε₀ ≤ ‖γ t - p.dfe‖ := by
  have hab : p.κ * p.γbar < p.α * p.β := p.one_lt_R0_iff.1 hR0
  have hS_pos := p.dfeS_pos; have hU_pos := p.dfeU_pos
  have hα_pos := p.α_pos; have hβ_pos := p.β_pos
  have hκ_pos := p.κ_pos; have hγb_pos := p.γbar_pos
  let c : ℝ := (p.dfeS / (2 * p.dfeU)) * (p.α / p.κ + p.γbar / p.β)
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  have hc_gt_I : p.γbar * p.dfeS / (p.β * p.dfeU) < c := by
    dsimp only [c]; rw [div_lt_iff₀ (mul_pos hβ_pos hU_pos)]
    have h1 : p.dfeS / (2 * p.dfeU) * (p.α / p.κ + p.γbar / p.β) * (p.β * p.dfeU) =
        p.dfeS * (p.α * p.β + p.κ * p.γbar) / (2 * p.κ) := by
      field_simp [hU_pos.ne', hκ_pos.ne', hβ_pos.ne']
    rw [h1, lt_div_iff₀ (by positivity)]; nlinarith
  have hc_lt_V : c < p.α * p.dfeS / (p.κ * p.dfeU) := by
    dsimp only [c]; rw [lt_div_iff₀ (mul_pos hκ_pos hU_pos)]
    have h1 : p.dfeS / (2 * p.dfeU) * (p.α / p.κ + p.γbar / p.β) * (p.κ * p.dfeU) =
        p.dfeS * (p.α * p.β + p.κ * p.γbar) / (2 * p.β) := by
      field_simp [hU_pos.ne', hκ_pos.ne', hβ_pos.ne']
    rw [h1, div_lt_iff₀ (by positivity)]; nlinarith
  let surI : ℝ := c * p.β * p.dfeU / p.dfeS - p.γbar
  let surV : ℝ := p.α * p.dfeS / p.dfeU - c * p.κ
  have hsurI : 0 < surI := by
    have h1 := (div_lt_iff₀ (mul_pos hβ_pos hU_pos)).1 hc_gt_I
    dsimp only [surI]; rw [sub_pos, lt_div_iff₀ hS_pos]; linarith
  have hsurV : 0 < surV := by
    have h1 := (lt_div_iff₀ (mul_pos hκ_pos hU_pos)).1 hc_lt_V
    dsimp only [surV]; rw [sub_pos, lt_div_iff₀ hU_pos]; linarith
  let rI : ℝ := surI * p.dfeS ^ 2 / (2 * c * p.β * (p.dfeS + 10 * p.dfeU))
  let rV : ℝ := surV * p.dfeU ^ 2 / (2 * p.α * (p.dfeU + 4 * p.dfeS))
  let ε₀ : ℝ := min (min (p.dfeS / 2) (p.dfeU / 2)) (min rI rV)
  have hε₀_pos : 0 < ε₀ :=
    lt_min (lt_min (by positivity) (by positivity))
      (lt_min (by dsimp only [rI]; positivity) (by dsimp only [rV]; positivity))
  refine ⟨ε₀, hε₀_pos, fun δ hδ ↦ ?_⟩
  let r₀ : ℝ := min (δ / 2) (ε₀ / 2)
  have hr₀_pos : 0 < r₀ := lt_min (by positivity) (by positivity)
  let x₀ : DengueState := stateVec p.dfeS r₀ 0 0 0 0 0 0 0 0 p.dfeU 0 0 0
  have hx₀_nonneg : IsNonnegState x₀ := fun i ↦ by
    fin_cases i <;> simp [x₀, hS_pos.le, hU_pos.le, hr₀_pos.le]
  have hx₀_adm : IsAdmissibleState x₀ :=
    ⟨hx₀_nonneg, by simp only [x₀, humanPop_stateVec]; positivity,
      by simp only [x₀, vectorPop_stateVec]; positivity⟩
  have hx₀_dist : ‖x₀ - p.dfe‖ < δ := by
    have hdiff : x₀ - p.dfe = ofPi ![0, r₀, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
      ext i; fin_cases i <;> simp [x₀]
    have hnorm : ‖x₀ - p.dfe‖ = r₀ := by
      rw [hdiff, PiLp.norm_eq_of_L2]
      have hsum : (∑ i : Fin 14,
          ‖ofPi ![0, r₀, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] i‖ ^ 2) = r₀ ^ 2 := by
        rw [Finset.sum_eq_multiset_sum]
        have hu : (Finset.univ : Finset (Fin 14)).val =
            {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13} := rfl
        rw [hu]; simp
      rw [hsum, Real.sqrt_sq hr₀_pos.le]
    rw [hnorm]
    exact (min_le_left _ _).trans_lt (by linarith)
  obtain ⟨γ, hγ0, hγ_deriv, hγ_adm⟩ := exists_nonneg_global_solution p hx₀_adm
  refine ⟨x₀, γ, hx₀_adm, hx₀_dist, hγ0, hγ_deriv, hγ_adm, ?_⟩
  by_contra hstay
  push Not at hstay
  let Wp : DengueState → ℝ := fun x ↦ (x 1 + x 2) + c * (x 11 + x 12 + 2 * x 13)
  let ηp : ℝ := min (surI / 2) (surV / (2 * c))
  have hηp_pos : 0 < ηp := lt_min (by positivity) (by positivity)
  have hWp_deriv : ∀ s ≥ 0, HasDerivAt (fun t ↦ Wp (γ t))
      ((vectorField p (γ s) 1 + vectorField p (γ s) 2) +
        c * (vectorField p (γ s) 11 + vectorField p (γ s) 12 +
          2 * vectorField p (γ s) 13)) s := fun s hs ↦ by
    have hc_i : ∀ j : Fin 14, HasDerivAt (fun t ↦ γ t j) (vectorField p (γ s) j) s := fun j ↦ by
      simpa [Function.comp_def] using
        (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt s (hγ_deriv s hs)
    exact ((hc_i 1).add (hc_i 2)).add
      (((hc_i 11).add (hc_i 12)).add ((hc_i 13).const_mul 2) |>.const_mul c)
  have hWp_ineq : ∀ s ≥ 0,
      ηp * Wp (γ s) ≤ (vectorField p (γ s) 1 + vectorField p (γ s) 2) +
        c * (vectorField p (γ s) 11 + vectorField p (γ s) 12 +
          2 * vectorField p (γ s) 13) := by
    intro s hs
    have hball := (hstay s hs).le
    have hcoord : ∀ i : Fin 14, |γ s i - p.dfe i| ≤ ε₀ := fun i ↦
      (dist_dfe_ge_coord p (γ s) i).trans hball
    have hnn := (hγ_adm s hs).1
    have hεS : ε₀ ≤ p.dfeS / 2 := (min_le_left _ _).trans (min_le_left _ _)
    have hεU : ε₀ ≤ p.dfeU / 2 := (min_le_left _ _).trans (min_le_right _ _)
    have hεrI : ε₀ ≤ rI := (min_le_right _ _).trans (min_le_left _ _)
    have hεrV : ε₀ ≤ rV := (min_le_right _ _).trans (min_le_right _ _)
    have h0_ge : p.dfeS - ε₀ ≤ γ s 0 := by
      have h1 := (abs_le.1 (hcoord 0)).1; simp only [ModelParams.dfe_0] at h1; linarith
    have h10_ge : p.dfeU - ε₀ ≤ γ s 10 := by
      have h1 := (abs_le.1 (hcoord 10)).1; simp only [ModelParams.dfe_10] at h1; linarith
    have hN_le : humanPop (γ s) ≤ p.dfeS + 10 * ε₀ := by
      have heq : humanPop (γ s) - p.dfeS =
          (γ s 0 - p.dfe 0) + (γ s 1 - p.dfe 1) + (γ s 2 - p.dfe 2) + (γ s 3 - p.dfe 3) +
          (γ s 4 - p.dfe 4) + (γ s 5 - p.dfe 5) + (γ s 6 - p.dfe 6) + (γ s 7 - p.dfe 7) +
          (γ s 8 - p.dfe 8) + (γ s 9 - p.dfe 9) := by
        rw [humanPop_def]; simp only [ModelParams.dfe_0, ModelParams.dfe_1, ModelParams.dfe_2,
          ModelParams.dfe_3, ModelParams.dfe_4, ModelParams.dfe_5, ModelParams.dfe_6,
          ModelParams.dfe_7, ModelParams.dfe_8, ModelParams.dfe_9]; ring
      linarith [(abs_le.1 (hcoord 0)).2, (abs_le.1 (hcoord 1)).2, (abs_le.1 (hcoord 2)).2,
        (abs_le.1 (hcoord 3)).2, (abs_le.1 (hcoord 4)).2, (abs_le.1 (hcoord 5)).2,
        (abs_le.1 (hcoord 6)).2, (abs_le.1 (hcoord 7)).2, (abs_le.1 (hcoord 8)).2,
        (abs_le.1 (hcoord 9)).2]
    have hM_le : vectorPop (γ s) ≤ p.dfeU + 4 * ε₀ := by
      have heq : vectorPop (γ s) - p.dfeU =
          (γ s 10 - p.dfe 10) + (γ s 11 - p.dfe 11) +
          (γ s 12 - p.dfe 12) + (γ s 13 - p.dfe 13) := by
        rw [vectorPop_def]; simp only [ModelParams.dfe_10, ModelParams.dfe_11,
          ModelParams.dfe_12, ModelParams.dfe_13]; ring
      linarith [(abs_le.1 (hcoord 10)).2, (abs_le.1 (hcoord 11)).2,
        (abs_le.1 (hcoord 12)).2, (abs_le.1 (hcoord 13)).2]
    have hNs_pos := (hγ_adm s hs).2.1; have hMs_pos := (hγ_adm s hs).2.2
    let IP : ℝ := γ s 1 + γ s 2
    let VH : ℝ := γ s 11 + γ s 12 + 2 * γ s 13
    have hIP_nonneg : 0 ≤ IP := add_nonneg (hnn 1) (hnn 2)
    have hVH_nonneg : 0 ≤ VH := by dsimp only [VH]; linarith [hnn 11, hnn 12, hnn 13]
    have hH_low : (p.α * (p.dfeS - ε₀) / (p.dfeU + 4 * ε₀)) * VH - p.γbar * IP ≤
        vectorField p (γ s) 1 + vectorField p (γ s) 2 := by
      simp only [vectorField_1, vectorField_2]
      have hident : (p.α / vectorPop (γ s)) * γ s 0 * (γ s 11 + γ s 13) +
          (p.α / vectorPop (γ s)) * γ s 0 * (γ s 12 + γ s 13) =
          (p.α * γ s 0 * VH) / vectorPop (γ s) := by dsimp only [VH]; ring
      have hnum : p.α * (p.dfeS - ε₀) * VH ≤ p.α * γ s 0 * VH :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h0_ge hα_pos.le) hVH_nonneg
      have hdiv : (p.α * (p.dfeS - ε₀) / (p.dfeU + 4 * ε₀)) * VH ≤
          (p.α * γ s 0 * VH) / vectorPop (γ s) := by
        rw [div_mul_eq_mul_div]
        have hpos0 : 0 ≤ p.α * (p.dfeS - ε₀) * VH :=
          mul_nonneg (mul_nonneg hα_pos.le (by linarith)) hVH_nonneg
        have h1 : (p.α * (p.dfeS - ε₀) * VH) / (p.dfeU + 4 * ε₀) ≤
            (p.α * (p.dfeS - ε₀) * VH) / vectorPop (γ s) := by
          rcases eq_or_lt_of_le hpos0 with heq0 | hgt0
          · rw [← heq0]; simp
          · exact div_le_div_of_nonneg_left hgt0.le hMs_pos hM_le
        exact h1.trans (div_le_div_of_nonneg_right hnum hMs_pos.le)
      dsimp only [IP]; linarith
    have hV_low : (p.β * (p.dfeU - ε₀) / (p.dfeS + 10 * ε₀)) * IP - p.κ * VH ≤
        vectorField p (γ s) 11 + vectorField p (γ s) 12 + 2 * vectorField p (γ s) 13 := by
      simp only [vectorField_11, vectorField_12, vectorField_13]
      have hident : ((p.β / humanPop (γ s)) * γ s 10 * (γ s 1 + γ s 8) -
          (p.β / humanPop (γ s)) * γ s 11 * (γ s 2 + γ s 7) - p.κ * γ s 11) +
        ((p.β / humanPop (γ s)) * γ s 10 * (γ s 2 + γ s 7) -
          (p.β / humanPop (γ s)) * γ s 12 * (γ s 1 + γ s 8) - p.κ * γ s 12) +
        2 * ((p.β / humanPop (γ s)) * γ s 11 * (γ s 2 + γ s 7) +
          (p.β / humanPop (γ s)) * γ s 12 * (γ s 1 + γ s 8) - p.κ * γ s 13) =
        (p.β * ((γ s 10 + γ s 12) * (γ s 1 + γ s 8) +
          (γ s 10 + γ s 11) * (γ s 2 + γ s 7))) / humanPop (γ s) - p.κ * VH := by
        dsimp only [VH]; ring
      rw [hident]
      have hnum : p.β * (p.dfeU - ε₀) * IP ≤
          p.β * ((γ s 10 + γ s 12) * (γ s 1 + γ s 8) +
            (γ s 10 + γ s 11) * (γ s 2 + γ s 7)) := by
        dsimp only [IP]
        have h1 := hnn 1; have h2 := hnn 2; have h7 := hnn 7; have h8 := hnn 8
        have h11 := hnn 11; have h12 := hnn 12
        have ht1 : (p.dfeU - ε₀) * γ s 1 ≤ (γ s 10 + γ s 12) * (γ s 1 + γ s 8) :=
          (mul_le_mul_of_nonneg_right (by linarith) h1).trans
            (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
        have ht2 : (p.dfeU - ε₀) * γ s 2 ≤ (γ s 10 + γ s 11) * (γ s 2 + γ s 7) :=
          (mul_le_mul_of_nonneg_right (by linarith) h2).trans
            (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
        calc p.β * (p.dfeU - ε₀) * (γ s 1 + γ s 2)
            = p.β * ((p.dfeU - ε₀) * (γ s 1 + γ s 2)) := by ring
          _ ≤ p.β * ((γ s 10 + γ s 12) * (γ s 1 + γ s 8) +
                (γ s 10 + γ s 11) * (γ s 2 + γ s 7)) :=
              mul_le_mul_of_nonneg_left (by linarith) hβ_pos.le
      have hdiv : (p.β * (p.dfeU - ε₀) / (p.dfeS + 10 * ε₀)) * IP ≤
          (p.β * ((γ s 10 + γ s 12) * (γ s 1 + γ s 8) +
            (γ s 10 + γ s 11) * (γ s 2 + γ s 7))) / humanPop (γ s) := by
        rw [div_mul_eq_mul_div]
        have hpos0 : 0 ≤ p.β * (p.dfeU - ε₀) * IP :=
          mul_nonneg (mul_nonneg hβ_pos.le (by linarith)) hIP_nonneg
        have h1 : (p.β * (p.dfeU - ε₀) * IP) / (p.dfeS + 10 * ε₀) ≤
            (p.β * (p.dfeU - ε₀) * IP) / humanPop (γ s) := by
          rcases eq_or_lt_of_le hpos0 with heq0 | hgt0
          · rw [← heq0]; simp
          · exact div_le_div_of_nonneg_left hgt0.le hNs_pos hN_le
        exact h1.trans (div_le_div_of_nonneg_right hnum hNs_pos.le)
      linarith
    have hcoeff_V := coeff_V_lower_bound hα_pos hS_pos hU_pos hε₀_pos hsurV rfl hεrV
    have hcoeff_I := coeff_I_lower_bound hc_pos hβ_pos hS_pos hU_pos hε₀_pos hsurI rfl hεrI
    have hηI : ηp ≤ surI / 2 := min_le_left _ _
    have hηV : c * ηp ≤ surV / 2 := by
      have h2 := mul_le_mul_of_nonneg_left (min_le_right (surI / 2) (surV / (2 * c))) hc_pos.le
      have h3 : c * (surV / (2 * c)) = surV / 2 := by field_simp [hc_pos.ne']
      linarith
    have hV_scaled := mul_le_mul_of_nonneg_left hV_low hc_pos.le
    have hIP_mul := mul_le_mul_of_nonneg_right hcoeff_I hIP_nonneg
    have hVH_mul := mul_le_mul_of_nonneg_right hcoeff_V hVH_nonneg
    have hηI_mul : ηp * IP ≤ (surI / 2) * IP := mul_le_mul_of_nonneg_right hηI hIP_nonneg
    have hηV_mul : (c * ηp) * VH ≤ (surV / 2) * VH := mul_le_mul_of_nonneg_right hηV hVH_nonneg
    change ηp * (IP + c * VH) ≤ (vectorField p (γ s) 1 + vectorField p (γ s) 2) +
        c * (vectorField p (γ s) 11 + vectorField p (γ s) 12 + 2 * vectorField p (γ s) 13)
    dsimp only [surI, surV] at hIP_mul hVH_mul hηI_mul hηV_mul
    linarith
  have hWp_grow : ∀ t ≥ 0, r₀ * Real.exp (ηp * t) ≤ Wp (γ t) := fun t ht ↦ by
    have hWp_cont : ContinuousOn (fun s ↦ Wp (γ s)) (Icc 0 t) := fun s hs ↦
      (hWp_deriv s hs.1).continuousAt.continuousWithinAt
    have hlow := TauCeti.mul_exp_neg_integral_le_of_deriv_add_mul_nonneg (q := fun _ ↦ -ηp) ht
      hWp_cont continuousOn_const intervalIntegrable_const
      (fun s hs ↦ hWp_deriv s hs.1.le) (fun s hs ↦ by have h := hWp_ineq s hs.1.le; linarith)
    have hint : -(∫ _ in (0 : ℝ)..t, (-ηp)) = ηp * t := by
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring
    have hWp0 : Wp (γ 0) = r₀ := by rw [hγ0]; simp [Wp, x₀]
    rw [hint, hWp0] at hlow
    exact hlow
  have hWp_upper : ∀ t ≥ 0, Wp (γ t) ≤ (2 + 4 * c) * ε₀ := fun t ht ↦ by
    have hball := (hstay t ht).le
    have h1 := (abs_le.1 ((dist_dfe_ge_coord p (γ t) 1).trans hball)).2
    have h2 := (abs_le.1 ((dist_dfe_ge_coord p (γ t) 2).trans hball)).2
    have h11 := (abs_le.1 ((dist_dfe_ge_coord p (γ t) 11).trans hball)).2
    have h12 := (abs_le.1 ((dist_dfe_ge_coord p (γ t) 12).trans hball)).2
    have h13 := (abs_le.1 ((dist_dfe_ge_coord p (γ t) 13).trans hball)).2
    simp only [ModelParams.dfe_1, ModelParams.dfe_2, ModelParams.dfe_11, ModelParams.dfe_12,
      ModelParams.dfe_13, sub_zero] at h1 h2 h11 h12 h13
    dsimp only [Wp]
    have hvc : c * (γ t 11 + γ t 12 + 2 * γ t 13) ≤ c * (4 * ε₀) :=
      mul_le_mul_of_nonneg_left (by linarith) hc_pos.le
    linarith
  let tBig : ℝ := (Real.log (((2 + 4 * c) * ε₀ + 1) / r₀) + 1) / ηp
  have hBig_ge1 : 1 ≤ ((2 + 4 * c) * ε₀ + 1) / r₀ := by
    rw [one_le_div hr₀_pos]
    have hr₀_le : r₀ ≤ ε₀ / 2 := min_le_right _ _
    have hcε : 0 ≤ 4 * c * ε₀ := by positivity
    linarith
  have htBig_pos : 0 ≤ tBig :=
    div_nonneg (by linarith [Real.log_nonneg hBig_ge1]) hηp_pos.le
  have hexp_gt : (2 + 4 * c) * ε₀ < r₀ * Real.exp (ηp * tBig) := by
    have hprod : ηp * tBig = Real.log (((2 + 4 * c) * ε₀ + 1) / r₀) + 1 :=
      mul_div_cancel₀ _ hηp_pos.ne'
    rw [hprod, Real.exp_add, Real.exp_log (by positivity)]
    have hmul : r₀ * ((((2 + 4 * c) * ε₀ + 1) / r₀) * Real.exp 1) =
        ((2 + 4 * c) * ε₀ + 1) * Real.exp 1 := by field_simp [hr₀_pos.ne']
    rw [hmul]
    have hpos_base : 0 < (2 + 4 * c) * ε₀ + 1 := by positivity
    have hge : (2 + 4 * c) * ε₀ + 1 ≤ ((2 + 4 * c) * ε₀ + 1) * Real.exp 1 := by
      simpa using mul_le_mul_of_nonneg_left (Real.one_le_exp zero_le_one) hpos_base.le
    linarith
  linarith [hWp_grow tBig htBig_pos, hWp_upper tBig htBig_pos]

/-- **Canonical `¬ ODE.IsLyapunovStableOn` instability of `p.dfe` (`Subsec:R0` Theorem)**:
when `1 < p.R0`, `p.dfe` is not Lyapunov stable on `admissibleSet`. -/
theorem not_isLyapunovStableOn_dfe_of_one_lt_R0 (p : ModelParams) (hR0 : 1 < p.R0) :
    ¬ ODE.IsLyapunovStableOn (vectorField p) admissibleSet p.dfe := by
  intro hstab
  rw [ODE.isLyapunovStableOn_iff] at hstab
  obtain ⟨ε₀, hε₀_pos, hexit⟩ := dfe_unstable_of_one_lt_R0 p hR0
  obtain ⟨δ, hδ_pos, hδ⟩ := hstab ε₀ hε₀_pos
  obtain ⟨x₀, γ, hx₀_adm, hx₀_dist, hγ0, hγ_deriv, hγ_adm, t, ht, hge⟩ := hexit δ hδ_pos
  have hsol : ODE.IsGlobalForwardODESol (vectorField p) admissibleSet x₀ γ :=
    ⟨hγ0, fun s hs ↦ hγ_adm s hs, fun s hs ↦ (hγ_deriv s hs).hasDerivWithinAt⟩
  have hlt := hδ x₀ hx₀_adm (by rwa [dist_eq_norm]) γ hsol t ht
  rw [dist_eq_norm] at hlt
  exact hlt.not_ge hge

end Papers.arxiv_2601_07403
