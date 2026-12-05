/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haihua Liang, Jianfeng Huang, "Bifurcation
   of limit cycles in a class of piecewise smooth generalized Abel equations with two asymmetric
   zones", arXiv:2603.25149, https://arxiv.org/abs/2603.25149. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_25149.MainTheorems

import PaperLib.Analysis.Approximation.DiscreteWronskian
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Second-Order Lower Bounds and Limit-Cycle Realizations (`thm1-1`, Table 1 Row `Z₂`)

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of all
second-order (`M₂`) sharp lower bounds and `(equa1)` isolated periodic limit-cycle realizations
in `Theorem \ref{thm1-1}` (`arXiv:2603.25149`) inside `namespace Papers.arxiv_2603_25149`.

## Main declarations

* `thm1_1_M2_lower_split`: `7 * m - 3` simple zeros and isolated limit cycles for
  `θ₁ ∈ (0, π) ∪ (π, 2π)` (with `zoneMeanDrift = 0` and `IsQtildeOddShift`).
* `thm1_1_M2_lower_pi`: `4 * m + 1` simple zeros and isolated limit cycles for `θ₁ = π` under
  `AssumptionH`.
* `thm1_1_M2_lower_pi_zero_drift`: `4 * m` simple zeros and isolated limit cycles for `θ₁ = π`
  under `AssumptionH` with `zoneMeanDrift = 0` and `IsQtildeOddShift`.
* `thm1_1_M2_lower_two_pi`: sharp `2 * m` simple zeros and isolated limit cycles for `θ₁ = 2π`
  with smooth `ZonesAgree m` matching.
* `thm1_1_M2_lower_two_pi_strong`: `2 * m - 1` simple zeros and isolated limit cycles for `θ₁ = 2π`
  with smooth `ZonesAgree m`, `zoneMeanDrift = 0`, `Q₁.bP 0 = 0`, `Q₂.bP 0 ≠ 0`, and
  `IsQtildeOddShift`.

## Source correspondence

* `LiangHuang-PiecewiseAbelEqu-ANS-accept.tex` (`arXiv:2603.25149`),
  lines 299–316 and 1618–1659 (`\label{thm1-1}`, Table 1).

## Formalization Notes

* `thm1_1_M2_lower_two_pi` realizes `2 * m` simple zeros and limit cycles on a single connected
  component (`thm1_1_M2_upper_two_pi` gives `≤ 2 * m`), sharpening Table 1's `2m - 1`.
-/

public section

noncomputable section

open Filter intervalIntegral MeasureTheory Metric Real Set Topology

namespace Papers.arxiv_2603_25149

section Theorem11SecondOrderLower

private lemma unscale_M2_coeffs {p q : ℤ} (hval : ValidExponents p q) {C : Set ℝ}
    (hC : IsReducedComponent p C) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {θ₁ : ℝ}
    (hθ₁ : θ₁ ∈ Ioc 0 (2 * π)) (m : ℕ) (P₁ P₂ Qtilde₁ Qtilde₂ : TwoZoneTrigCoeffs)
    (hM1 : ∀ ρ ∈ reducedNegComponent ∪ reducedPosComponent,
      abelM1 θ₁ m P₁ Qtilde₁ (alpha p q) ρ = 0)
    (hag : θ₁ = 2 * π → Qtilde₁.ZonesAgree m) :
    let Q₁ : TwoZoneTrigCoeffs := Qtilde₁.withZeroA0.scale (branchScale p q σ)⁻¹
    let Q₂ : TwoZoneTrigCoeffs := Qtilde₂.scale (branchScale p q σ)⁻¹
    Q₁.scale (branchScale p q σ) = Qtilde₁.withZeroA0 ∧
      Q₂.scale (branchScale p q σ) = Qtilde₂ ∧
      (∀ ρ ∈ C, abelM1 θ₁ m P₁ (Q₁.scale (branchScale p q σ)) (alpha p q) ρ = 0) ∧
      IsQtildeOddShift m θ₁ (Q₁.scale (branchScale p q σ)) ∧
      ∀ ρ ∈ C, abelM2 θ₁ m P₁ P₂ (Q₁.scale (branchScale p q σ))
          (Q₂.scale (branchScale p q σ)) (alpha p q) ρ =
        abelM2 θ₁ m P₁ P₂ Qtilde₁ Qtilde₂ (alpha p q) ρ := by
  have hp1 : p ≠ 1 := (validExponents_iff.mp hval).2.1
  let Q₁ : TwoZoneTrigCoeffs := Qtilde₁.withZeroA0.scale (branchScale p q σ)⁻¹
  let Q₂ : TwoZoneTrigCoeffs := Qtilde₂.scale (branchScale p q σ)⁻¹
  have hQ1 : Q₁.scale (branchScale p q σ) = Qtilde₁.withZeroA0 :=
    TwoZoneTrigCoeffs.scale_scale_inv (branchScale_ne_zero hp1 hσ) Qtilde₁.withZeroA0
  have hQ2 : Q₂.scale (branchScale p q σ) = Qtilde₂ :=
    TwoZoneTrigCoeffs.scale_scale_inv (branchScale_ne_zero hp1 hσ) Qtilde₂
  refine ⟨hQ1, hQ2, fun ρ hρ ↦ ?_, ?_, fun ρ _ ↦ ?_⟩
  · rw [hQ1, abelM1_withZeroA0]
    exact hM1 ρ (component_subset_union hC hρ)
  · rw [hQ1]
    exact isQtildeOddShift_withZeroA0_of_M1_zero (component_cases hC) hθ₁ hval.alpha_ne_nat
      (fun ρ hρ ↦ hM1 ρ (component_subset_union hC hρ)) hag
  · rw [hQ1, hQ2, abelM2_withZeroA0]

/-- Second-order lower bound (`7 * m - 3`) and `(equa1)` limit-cycle realization for
`θ₁ ∈ (0, π) ∪ (π, 2π)` and `1 ≤ m`, additionally ensuring `zoneMeanDrift θ₁ m P₂ = 0` and
`IsQtildeOddShift m θ₁ (Q₁.scale (branchScale p q σ))`. -/
theorem thm1_1_M2_lower_split {p q : ℤ} (hval : ValidExponents p q) {C : Set ℝ}
    (hC : IsReducedComponent p C) {θ₁ : ℝ} (hθ₁ : θ₁ ∈ Ioo 0 π ∪ Ioo π (2 * π)) {m : ℕ}
    (hm : 1 ≤ m) :
    ∃ (σ : ℝ) (P₁ P₂ Q₁ Q₂ : TwoZoneTrigCoeffs) (z : Fin (7 * m - 3) → ℝ),
      (σ = 1 ∨ σ = -1) ∧ reducedComponentOfBranch p σ = C ∧
      StrictMono z ∧ (∀ i, z i ∈ C) ∧
      (∀ ρ ∈ C, abelM1 θ₁ m P₁ (Q₁.scale (branchScale p q σ)) (alpha p q) ρ = 0) ∧
      (∀ i, abelM2 θ₁ m P₁ P₂ (Q₁.scale (branchScale p q σ)) (Q₂.scale (branchScale p q σ))
        (alpha p q) (z i) = 0) ∧
      (∀ i, deriv (abelM2 θ₁ m P₁ P₂ (Q₁.scale (branchScale p q σ))
        (Q₂.scale (branchScale p q σ)) (alpha p q)) (z i) ≠ 0) ∧
      IsQtildeOddShift m θ₁ (Q₁.scale (branchScale p q σ)) ∧
      zoneMeanDrift θ₁ m P₂ = 0 ∧
      ∃ (δ : ℝ) (x₀ : Fin (7 * m - 3) → ℝ → ℝ), 0 < δ ∧
        (∀ i, x₀ i 0 = reducedToAbel p σ (z i) ∧ x₀ i 0 ∈ abelAnnulus p ∧
          0 < σ * x₀ i 0 ∧ ContinuousAt (x₀ i) 0) ∧
        ∀ ε ∈ Ioo (-δ) δ, ε ≠ 0 →
          Pairwise (fun i j ↦ x₀ i ε ≠ x₀ j ε) ∧
          ∀ i, x₀ i ε ∈ abelAnnulus p ∧ 0 < σ * x₀ i ε ∧
            ODE.IsPiecewiseIsolatedLimitCycle θ₁ (2 * π)
              (abelZonePlus m p q P₁ P₂ Q₁ Q₂ ε)
              (abelZoneMinus m p q P₁ P₂ Q₁ Q₂ ε) (x₀ i ε) ∧
            ∃ x : ℝ → ℝ, ODE.IsPiecewisePeriodicClosedOrbit θ₁ (2 * π)
              (abelZonePlus m p q P₁ P₂ Q₁ Q₂ ε)
              (abelZoneMinus m p q P₁ P₂ Q₁ Q₂ ε) x ∧
              x 0 = x₀ i ε ∧ ∀ θ ∈ Icc 0 (2 * π), 0 < σ * x θ := by
  have hp1 : p ≠ 1 := (validExponents_iff.mp hval).2.1
  obtain ⟨σ, hσ, hCσ⟩ := exists_sigma_of_isReducedComponent hp1 hC
  let ϑ : ℝ := foldedSplitAngle θ₁
  obtain ⟨hϑ0, hϑπ⟩ := foldedSplitAngle_pos_lt_pi hθ₁
  obtain ⟨a, b, hab, hsub⟩ := component_exists_Ioo hC
  have hnw := (prop3_5_ii hϑ0 hϑπ hm (by omega : m ≤ 2 * m - 1)
    hval.alpha_ne_nat (component_cases hC)).mono hsub
  obtain ⟨d, hd_ne, z₀, hz0_mono, hz0_oo, hz0_zero, hz0_deriv, -⟩ :=
    Real.exists_simple_zeros_all_coeff_ne_zero_of_hasNonvanishingWronskiansOn
      (n := m + 3 * (2 * m - 1) + 1) (by omega) hab hnw
  let c : Fin (m + 3 * (2 * m - 1) + 2) → ℝ := Fin.cons 0 d
  let η : ℕ → ℝ := fun k ↦ if h : 1 ≤ k ∧ k ≤ m - 1 then c ⟨3 * k + 1, by omega⟩ else 0
  let lam : ℕ → ℝ := fun k ↦
    if h : 1 ≤ k ∧ k ≤ m - 1 then c ⟨3 * k, by omega⟩
    else if h2 : m ≤ k ∧ k ≤ 2 * m - 1 then c ⟨6 * m - 2 - k, by omega⟩
    else 0
  let μ₁ : ℕ → ℝ := fun k ↦
    if k = 0 then c 1
    else if h : 1 ≤ k ∧ k ≤ m - 1 then c ⟨3 * k - 1, by omega⟩
    else if h2 : m ≤ k ∧ k ≤ 2 * m - 1 then c ⟨2 * m - 1 + k, by omega⟩
    else 0
  let μ₂ : ℕ → ℝ := fun k ↦ if h : k ≤ 2 * m - 1 then c ⟨5 * m - 1 + k, by omega⟩ else 0
  have hη_top : 2 ≤ m → η (m - 1) ≠ 0 := fun hm2 ↦ by
    dsimp only [η]
    rw [dite_eq_left (by omega : 1 ≤ m - 1 ∧ m - 1 ≤ m - 1)]
    have hsucc : (⟨3 * (m - 1) + 1, by omega⟩ : Fin (m + 3 * (2 * m - 1) + 2)) =
        (⟨3 * (m - 1), by omega⟩ : Fin (m + 3 * (2 * m - 1) + 1)).succ := Fin.ext rfl
    rw [hsucc]
    exact hd_ne _
  obtain ⟨P₁, P₂, Qtilde₁, Qtilde₂, hM1_surj, hM2_surj⟩ :=
    prop5_surjective hθ₁ hm 0 1 0 η lam μ₁ μ₂ hη_top
  let Q₁ : TwoZoneTrigCoeffs := Qtilde₁.withZeroA0.scale (branchScale p q σ)⁻¹
  let Q₂ : TwoZoneTrigCoeffs := Qtilde₂.scale (branchScale p q σ)⁻¹
  have hθ₁_ioc := splitAngle_mem_Ioc hθ₁
  obtain ⟨-, -, hM1_C, hodd, hM2_unsc⟩ := unscale_M2_coeffs hval hC hσ hθ₁_ioc m P₁ P₂
    Qtilde₁ Qtilde₂ (hM1_surj (alpha p q))
    fun h ↦ absurd h (by rcases hθ₁ with h' | h' <;> linarith [h'.2, Real.pi_pos])
  have hM2_eval : ∀ ρ ∈ C,
      abelM2 θ₁ m P₁ P₂ (Q₁.scale (branchScale p q σ)) (Q₂.scale (branchScale p q σ))
          (alpha p q) ρ =
        ∑ j : Fin (m + 3 * (2 * m - 1) + 1),
          d j * prop35TupleII ϑ m (2 * m - 1) (alpha p q) j ρ := by
    intro ρ hρ
    have hϑ : (if θ₁ < π then θ₁ else 2 * π - θ₁) = ϑ := (foldedSplitAngle_def θ₁).symm
    have h2 := prop5TupleEval_eq_sum_tupleII ϑ hm (alpha p q) ρ c
    change prop5TupleEval ϑ m (alpha p q) 0 1 0 η lam μ₁ μ₂ ρ =
      ∑ i : Fin (m + 3 * (2 * m - 1) + 2), c i * Fin.cons (α := fun _ ↦ ℝ → ℝ)
        (fun _ ↦ 1) (prop35TupleII ϑ m (2 * m - 1) (alpha p q)) i ρ at h2
    rw [hM2_unsc ρ hρ, hM2_surj hval.alpha_ne_nat ρ (component_subset_union hC hρ), hϑ, h2,
      Fin.sum_univ_succ]
    simp [c]
  let csec : ℕ → ℝ := fun k ↦ prop3C m Qtilde₁.aP (k + 1)
  let aP' : ℕ → ℝ := fun k ↦
    if k ≤ m then Qtilde₂.aP k - rQuotLowA m Qtilde₁.aP (f1PlusConst m P₁) P₁.aP P₁.bP k
    else -highCrossCoeff m Qtilde₁.aP P₁.aP k
  let bP' : ℕ → ℝ := fun k ↦
    if k ≤ m then Qtilde₂.bP k - rQuotLowB m Qtilde₁.aP P₁.aP P₁.bP k
    else -highCrossCoeff m Qtilde₁.aP P₁.bP k
  let aM' : ℕ → ℝ := fun k ↦
    if k ≤ m then Qtilde₂.aM k - rQuotLowA m Qtilde₁.aP (f1MinusConst θ₁ m P₁) P₁.aM P₁.bM k
    else -highCrossCoeff m Qtilde₁.aP P₁.aM k
  let bM' : ℕ → ℝ := fun k ↦
    if k ≤ m then Qtilde₂.bM k - rQuotLowB m Qtilde₁.aP P₁.aM P₁.bM k
    else -highCrossCoeff m Qtilde₁.aP P₁.bM k
  let β₁' : ℝ := 2 * P₁.bP 0 + 2 * P₁.bM 0
  let β₂' : ℝ := if θ₁ < π then 4 * P₁.bM 0 else 4 * P₁.bP 0
  let lam' : ℕ → ℝ := fun k ↦
    if k ≤ m - 1 then aP' k - aM' k - 2 * π * (2 * P₁.bM 0) * csec k else aP' k - aM' k
  let μ₁' : ℕ → ℝ := fun k ↦ bP' k + bM' k
  let μ₂' : ℕ → ℝ := fun k ↦ if θ₁ < π then 2 * bM' k else 2 * bP' k
  obtain ⟨cA, hcA0, hcA⟩ := prop5TupleEval_eq_sum_tupleIII_p20 ϑ hm (alpha p q)
    (zoneMeanDrift θ₁ m P₂) β₁' β₂' csec lam' μ₁' μ₂'
  obtain ⟨cB, hcB0, hcB⟩ := prop5TupleEval_eq_sum_tupleIII_p20 ϑ hm (alpha p q)
    0 1 0 η lam μ₁ μ₂
  have hdrift2 : zoneMeanDrift θ₁ m P₂ = 0 := by
    have hli := linearIndependent_on_component_int hC
      (prop3_5_iii_cons_one hϑ0 hϑπ hm (by omega : m ≤ 2 * m - 1) hval.alpha_ne_nat
        (component_cases hC)) (c := fun i ↦ cA i - cB i) fun ρ hρ ↦ by
      have hϑ : (if θ₁ < π then θ₁ else 2 * π - θ₁) = ϑ := (foldedSplitAngle_def θ₁).symm
      have h1 := prop5_formula (component_cases hC) hθ₁ hm P₁ P₂ (Qtilde₂ := Qtilde₂)
        hval.alpha_ne_nat
        (fun ρ' hρ' ↦ hM1_surj (alpha p q) ρ' (component_subset_union hC hρ'))
        (component_subset_union hC hρ)
      have h1' : abelM2 θ₁ m P₁ P₂ Qtilde₁ Qtilde₂ (alpha p q) ρ = prop5TupleEval ϑ m (alpha p q)
          (zoneMeanDrift θ₁ m P₂) β₁' β₂' csec lam' μ₁' μ₂' ρ := by
        rw [← hϑ]
        exact h1
      have h2 := hM2_surj hval.alpha_ne_nat ρ (component_subset_union hC hρ)
      have h2' : abelM2 θ₁ m P₁ P₂ Qtilde₁ Qtilde₂ (alpha p q) ρ =
          prop5TupleEval ϑ m (alpha p q) 0 1 0 η lam μ₁ μ₂ ρ := by
        rw [← hϑ]
        exact h2
      have heq := (hcA ρ).symm.trans (h1'.symm.trans (h2'.trans (hcB ρ)))
      change ∑ i, (cA i - cB i) * Fin.cons (α := fun _ ↦ ℝ → ℝ) (fun _ ↦ 1)
        (prop35TupleIII ϑ m (2 * m - 1) (alpha p q)) i ρ = 0
      simp_rw [sub_mul, Finset.sum_sub_distrib, heq, sub_self]
    have h0 := hli 0
    rw [hcA0, hcB0] at h0
    linarith
  have hN : 7 * m - 3 = m + 3 * (2 * m - 1) + 1 - 1 := by omega
  let z : Fin (7 * m - 3) → ℝ := fun i ↦ z₀ (Fin.cast hN i)
  have hz_mono : StrictMono z := fun i j hij ↦ hz0_mono (Fin.mk_lt_mk.mpr (Fin.lt_def.mp hij))
  have hz_C : ∀ i, z i ∈ C := fun i ↦ hsub (hz0_oo _)
  obtain ⟨hM2_z, hM2_d⟩ := zeros_transfer_on_component hC d hM2_eval hz_C
    (fun i ↦ hz0_zero _) (fun i ↦ hz0_deriv _)
  refine ⟨σ, P₁, P₂, Q₁, Q₂, z, hσ, hCσ, hz_mono, hz_C, hM1_C, hM2_z, hM2_d, hodd, hdrift2, ?_⟩
  exact abel_limit_cycles_of_simple_M2_zeros hp1 hσ hθ₁_ioc m P₁ P₂ Q₁ Q₂ hz_mono.injective
    (fun i ↦ hCσ.symm ▸ hz_C i) (fun ρ hρ ↦ hM1_C ρ (hCσ ▸ hρ)) hM2_z hM2_d

/-- Second-order lower bound (`4 * m + 1`) and `(equa1)` limit-cycle realization for `θ₁ = π`
under Assumption `(H)` (`AssumptionH m P₁`). -/
theorem thm1_1_M2_lower_pi {p q : ℤ} (hval : ValidExponents p q) {C : Set ℝ}
    (hC : IsReducedComponent p C) {m : ℕ} (hm : 1 ≤ m) :
    ∃ (σ : ℝ) (P₁ P₂ Q₁ Q₂ : TwoZoneTrigCoeffs) (z : Fin (4 * m + 1) → ℝ),
      (σ = 1 ∨ σ = -1) ∧ reducedComponentOfBranch p σ = C ∧
      AssumptionH m P₁ ∧
      StrictMono z ∧ (∀ i, z i ∈ C) ∧
      (∀ ρ ∈ C, abelM1 π m P₁ (Q₁.scale (branchScale p q σ)) (alpha p q) ρ = 0) ∧
      (∀ i, abelM2 π m P₁ P₂ (Q₁.scale (branchScale p q σ)) (Q₂.scale (branchScale p q σ))
        (alpha p q) (z i) = 0) ∧
      (∀ i, deriv (abelM2 π m P₁ P₂ (Q₁.scale (branchScale p q σ))
        (Q₂.scale (branchScale p q σ)) (alpha p q)) (z i) ≠ 0) ∧
      IsQtildeOddShift m π (Q₁.scale (branchScale p q σ)) ∧
      ∃ (δ : ℝ) (x₀ : Fin (4 * m + 1) → ℝ → ℝ), 0 < δ ∧
        (∀ i, x₀ i 0 = reducedToAbel p σ (z i) ∧ x₀ i 0 ∈ abelAnnulus p ∧
          0 < σ * x₀ i 0 ∧ ContinuousAt (x₀ i) 0) ∧
        ∀ ε ∈ Ioo (-δ) δ, ε ≠ 0 →
          Pairwise (fun i j ↦ x₀ i ε ≠ x₀ j ε) ∧
          ∀ i, x₀ i ε ∈ abelAnnulus p ∧ 0 < σ * x₀ i ε ∧
            ODE.IsPiecewiseIsolatedLimitCycle π (2 * π)
              (abelZonePlus m p q P₁ P₂ Q₁ Q₂ ε)
              (abelZoneMinus m p q P₁ P₂ Q₁ Q₂ ε) (x₀ i ε) ∧
            ∃ x : ℝ → ℝ, ODE.IsPiecewisePeriodicClosedOrbit π (2 * π)
              (abelZonePlus m p q P₁ P₂ Q₁ Q₂ ε)
              (abelZoneMinus m p q P₁ P₂ Q₁ Q₂ ε) x ∧
              x 0 = x₀ i ε ∧ ∀ θ ∈ Icc 0 (2 * π), 0 < σ * x θ := by
  have hp1 : p ≠ 1 := (validExponents_iff.mp hval).2.1
  obtain ⟨σ, hσ, hCσ⟩ := exists_sigma_of_isReducedComponent hp1 hC
  obtain ⟨a, b, hab, hsub⟩ := component_exists_Ioo hC
  have hnw := (prop3_7_hasNonvanishingWronskiansOn hm hval.alpha_ne_nat
    (component_cases hC)).mono hsub
  obtain ⟨c0, δ0, hδ0, hball⟩ := Real.exists_simple_zeros_ball_of_hasNonvanishingWronskiansOn
    (n := 4 * m + 2) (by omega) hab hnw
  obtain ⟨-, z₀, hz0_mono, hz0_oo, hz0_zero, hz0_deriv, -⟩ := hball c0 (Metric.mem_ball_self hδ0)
  obtain ⟨P₁, P₂, Qtilde₁, Qtilde₂, hH, hM1_surj, hM2_surj⟩ := cor1_surjective hm c0
  let Q₁ : TwoZoneTrigCoeffs := Qtilde₁.withZeroA0.scale (branchScale p q σ)⁻¹
  let Q₂ : TwoZoneTrigCoeffs := Qtilde₂.scale (branchScale p q σ)⁻¹
  obtain ⟨-, -, hM1_C, hodd, hM2_unsc⟩ := unscale_M2_coeffs hval hC hσ
    ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩ m P₁ P₂ Qtilde₁ Qtilde₂ (hM1_surj (alpha p q))
    fun h ↦ absurd h (by linarith [Real.pi_pos])
  have hM2_eval : ∀ ρ ∈ C,
      abelM2 π m P₁ P₂ (Q₁.scale (branchScale p q σ)) (Q₂.scale (branchScale p q σ))
          (alpha p q) ρ =
        ∑ i : Fin (4 * m + 2), c0 i * prop37Tuple m (alpha p q) i ρ := fun ρ hρ ↦ by
    rw [hM2_unsc ρ hρ, hM2_surj hval.alpha_ne_nat ρ (component_subset_union hC hρ)]
  let z : Fin (4 * m + 1) → ℝ := fun i ↦ z₀ (Fin.cast (by omega) i)
  have hz_mono : StrictMono z := fun i j hij ↦ hz0_mono (Fin.mk_lt_mk.mpr (Fin.lt_def.mp hij))
  have hz_C : ∀ i, z i ∈ C := fun i ↦ hsub (hz0_oo _)
  obtain ⟨hM2_z, hM2_d⟩ := zeros_transfer_on_component hC c0 hM2_eval hz_C
    (fun i ↦ hz0_zero _) (fun i ↦ hz0_deriv _)
  refine ⟨σ, P₁, P₂, Q₁, Q₂, z, hσ, hCσ, hH, hz_mono, hz_C, hM1_C, hM2_z, hM2_d, hodd, ?_⟩
  exact abel_limit_cycles_of_simple_M2_zeros hp1 hσ ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩ m
    P₁ P₂ Q₁ Q₂ hz_mono.injective (fun i ↦ hCσ.symm ▸ hz_C i)
    (fun ρ hρ ↦ hM1_C ρ (hCσ ▸ hρ)) hM2_z hM2_d

/-- Zero-drift second-order realization (`4 * m` simple zeros and isolated limit cycles) for
`θ₁ = π` under `AssumptionH m P₁`, additionally ensuring `zoneMeanDrift π m P₂ = 0` and
`IsQtildeOddShift m π (Q₁.scale (branchScale p q σ))`. -/
theorem thm1_1_M2_lower_pi_zero_drift {p q : ℤ} (hval : ValidExponents p q) {C : Set ℝ}
    (hC : IsReducedComponent p C) {m : ℕ} (hm : 1 ≤ m) :
    ∃ (σ : ℝ) (P₁ P₂ Q₁ Q₂ : TwoZoneTrigCoeffs) (z : Fin (4 * m) → ℝ),
      (σ = 1 ∨ σ = -1) ∧ reducedComponentOfBranch p σ = C ∧
      AssumptionH m P₁ ∧
      StrictMono z ∧ (∀ i, z i ∈ C) ∧
      (∀ ρ ∈ C, abelM1 π m P₁ (Q₁.scale (branchScale p q σ)) (alpha p q) ρ = 0) ∧
      (∀ i, abelM2 π m P₁ P₂ (Q₁.scale (branchScale p q σ)) (Q₂.scale (branchScale p q σ))
        (alpha p q) (z i) = 0) ∧
      (∀ i, deriv (abelM2 π m P₁ P₂ (Q₁.scale (branchScale p q σ))
        (Q₂.scale (branchScale p q σ)) (alpha p q)) (z i) ≠ 0) ∧
      IsQtildeOddShift m π (Q₁.scale (branchScale p q σ)) ∧
      zoneMeanDrift π m P₂ = 0 ∧
      ∃ (δ : ℝ) (x₀ : Fin (4 * m) → ℝ → ℝ), 0 < δ ∧
        (∀ i, x₀ i 0 = reducedToAbel p σ (z i) ∧ x₀ i 0 ∈ abelAnnulus p ∧
          0 < σ * x₀ i 0 ∧ ContinuousAt (x₀ i) 0) ∧
        ∀ ε ∈ Ioo (-δ) δ, ε ≠ 0 →
          Pairwise (fun i j ↦ x₀ i ε ≠ x₀ j ε) ∧
          ∀ i, x₀ i ε ∈ abelAnnulus p ∧ 0 < σ * x₀ i ε ∧
            ODE.IsPiecewiseIsolatedLimitCycle π (2 * π)
              (abelZonePlus m p q P₁ P₂ Q₁ Q₂ ε)
              (abelZoneMinus m p q P₁ P₂ Q₁ Q₂ ε) (x₀ i ε) ∧
            ∃ x : ℝ → ℝ, ODE.IsPiecewisePeriodicClosedOrbit π (2 * π)
              (abelZonePlus m p q P₁ P₂ Q₁ Q₂ ε)
              (abelZoneMinus m p q P₁ P₂ Q₁ Q₂ ε) x ∧
              x 0 = x₀ i ε ∧ ∀ θ ∈ Icc 0 (2 * π), 0 < σ * x θ := by
  have hp1 : p ≠ 1 := (validExponents_iff.mp hval).2.1
  obtain ⟨σ, hσ, hCσ⟩ := exists_sigma_of_isReducedComponent hp1 hC
  obtain ⟨a, b, hab, hsub⟩ := component_exists_Ioo hC
  have hnw := (prop3_7_tail_hasNonvanishingWronskiansOn hm hval.alpha_ne_nat
    (component_cases hC)).mono hsub
  obtain ⟨d0, δ0, hδ0, hball⟩ := Real.exists_simple_zeros_ball_of_hasNonvanishingWronskiansOn
    (n := 4 * m + 1) (by omega) hab hnw
  obtain ⟨-, z₀, hz0_mono, hz0_oo, hz0_zero, hz0_deriv, -⟩ := hball d0 (Metric.mem_ball_self hδ0)
  let c0 : Fin (4 * m + 2) → ℝ := Fin.cons 0 d0
  obtain ⟨P₁, P₂, Qtilde₁, Qtilde₂, hH, hM1_surj, hM2_surj⟩ := cor1_surjective hm c0
  let Q₁ : TwoZoneTrigCoeffs := Qtilde₁.withZeroA0.scale (branchScale p q σ)⁻¹
  let Q₂ : TwoZoneTrigCoeffs := Qtilde₂.scale (branchScale p q σ)⁻¹
  obtain ⟨-, -, hM1_C, hodd, hM2_unsc⟩ := unscale_M2_coeffs hval hC hσ
    ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩ m P₁ P₂ Qtilde₁ Qtilde₂ (hM1_surj (alpha p q))
    fun h ↦ absurd h (by linarith [Real.pi_pos])
  have hM2_eval : ∀ ρ ∈ C,
      abelM2 π m P₁ P₂ (Q₁.scale (branchScale p q σ)) (Q₂.scale (branchScale p q σ))
          (alpha p q) ρ =
        ∑ j : Fin (4 * m + 1), d0 j * Fin.tail (prop37Tuple m (alpha p q)) j ρ := by
    intro ρ hρ
    rw [hM2_unsc ρ hρ, hM2_surj hval.alpha_ne_nat ρ (component_subset_union hC hρ),
      Fin.sum_univ_succ]
    simp [c0, Fin.tail]
  let s : ℕ → ℝ := fun k ↦ (P₁.bP k + P₁.bM k) / (k : ℝ)
  let A : ℕ → ℝ := piQuotTrigA m s Qtilde₁.aP
  let B : ℕ → ℝ := piQuotTrigB m s Qtilde₁.bP
  let varpi₁ : ℝ := -piQuotPoly m s Qtilde₁.aP Qtilde₁.bP 0
  let varpi₂ : ℝ := piQuotPoly m s Qtilde₁.aP Qtilde₁.bP π
  let lam : ℕ → ℝ := fun k ↦ (if k ≤ m then Qtilde₂.aP k - Qtilde₂.aM k else 0) + (k : ℝ) * B k
  let μ : ℕ → ℝ := fun k ↦ (if k ≤ m then Qtilde₂.bP k + Qtilde₂.bM k else 0) - (k : ℝ) * A k
  let coeffA : Fin (4 * m + 2) → ℝ := fun i ↦
    if i.1 = 0 then zoneMeanDrift π m P₂
    else if i.1 = 1 then varpi₁
    else if i.1 = 2 then varpi₂
    else if i.1 ≤ 2 * m + 2 then μ (i.1 - 3)
    else lam (4 * m + 2 - i.1)
  have hdrift2 : zoneMeanDrift π m P₂ = 0 := by
    have hli := linearIndependent_on_component_int hC
      (prop3_7_hasNonvanishingWronskiansOn hm hval.alpha_ne_nat (component_cases hC))
      (c := fun i ↦ coeffA i - c0 i) fun ρ hρ ↦ by
      have h1 := cor1_formula (component_cases hC) hm P₁ P₂ (Qtilde₂ := Qtilde₂)
        hval.alpha_ne_nat (fun ρ' hρ' ↦ hM1_surj (alpha p q) ρ' (component_subset_union hC hρ'))
        hH (component_subset_union hC hρ)
      have h1' : abelM2 π m P₁ P₂ Qtilde₁ Qtilde₂ (alpha p q) ρ =
          zoneMeanDrift π m P₂ + varpi₁ * |ρ| ^ alpha p q + varpi₂ * |ρ + 2| ^ alpha p q +
            ∑ k ∈ Finset.Icc 1 (2 * m - 1), lam k * integSin k 0 π ρ (alpha p q) +
            ∑ k ∈ Finset.range (2 * m), μ k * integCos k 0 π ρ (alpha p q) := h1
      rw [← sum_prop37Tuple hm (alpha p q) ρ (zoneMeanDrift π m P₂) varpi₁ varpi₂ lam μ] at h1'
      change abelM2 π m P₁ P₂ Qtilde₁ Qtilde₂ (alpha p q) ρ =
        ∑ i : Fin (4 * m + 2), coeffA i * prop37Tuple m (alpha p q) i ρ at h1'
      have h2 := hM2_surj hval.alpha_ne_nat ρ (component_subset_union hC hρ)
      simp_rw [sub_mul, Finset.sum_sub_distrib, ← h1', h2, sub_self]
    have h0 := hli 0
    have hcA0 : coeffA 0 = zoneMeanDrift π m P₂ := rfl
    have hc00 : c0 0 = 0 := rfl
    rw [hcA0, hc00] at h0
    linarith
  let z : Fin (4 * m) → ℝ := fun i ↦ z₀ (Fin.cast (by omega) i)
  have hz_mono : StrictMono z := fun i j hij ↦ hz0_mono (Fin.mk_lt_mk.mpr (Fin.lt_def.mp hij))
  have hz_C : ∀ i, z i ∈ C := fun i ↦ hsub (hz0_oo _)
  obtain ⟨hM2_z, hM2_d⟩ := zeros_transfer_on_component hC d0 hM2_eval hz_C
    (fun i ↦ hz0_zero _) (fun i ↦ hz0_deriv _)
  refine ⟨σ, P₁, P₂, Q₁, Q₂, z, hσ, hCσ, hH, hz_mono, hz_C, hM1_C, hM2_z, hM2_d, hodd, hdrift2,
    ?_⟩
  exact abel_limit_cycles_of_simple_M2_zeros hp1 hσ ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩ m
    P₁ P₂ Q₁ Q₂ hz_mono.injective (fun i ↦ hCσ.symm ▸ hz_C i)
    (fun ρ hρ ↦ hM1_C ρ (hCσ ▸ hρ)) hM2_z hM2_d

/-- Sharp second-order lower bound (`2 * m`) and `(equa1)` limit-cycle realization for `θ₁ = 2π`
with smooth `ZonesAgree m` matching on all four coefficient polynomials (sharpening Table 1's
`2m - 1`). -/
theorem thm1_1_M2_lower_two_pi {p q : ℤ} (hval : ValidExponents p q) {C : Set ℝ}
    (hC : IsReducedComponent p C) {m : ℕ} (hm : 1 ≤ m) :
    ∃ (σ : ℝ) (P₁ P₂ Q₁ Q₂ : TwoZoneTrigCoeffs) (z : Fin (2 * m) → ℝ),
      (σ = 1 ∨ σ = -1) ∧ reducedComponentOfBranch p σ = C ∧
      P₁.ZonesAgree m ∧ P₂.ZonesAgree m ∧ Q₁.ZonesAgree m ∧ Q₂.ZonesAgree m ∧
      StrictMono z ∧ (∀ i, z i ∈ C) ∧
      (∀ ρ ∈ C, abelM1 (2 * π) m P₁ (Q₁.scale (branchScale p q σ)) (alpha p q) ρ = 0) ∧
      (∀ i, abelM2 (2 * π) m P₁ P₂ (Q₁.scale (branchScale p q σ)) (Q₂.scale (branchScale p q σ))
        (alpha p q) (z i) = 0) ∧
      (∀ i, deriv (abelM2 (2 * π) m P₁ P₂ (Q₁.scale (branchScale p q σ))
        (Q₂.scale (branchScale p q σ)) (alpha p q)) (z i) ≠ 0) ∧
      IsQtildeOddShift m (2 * π) (Q₁.scale (branchScale p q σ)) ∧
      ∃ (δ : ℝ) (x₀ : Fin (2 * m) → ℝ → ℝ), 0 < δ ∧
        (∀ i, x₀ i 0 = reducedToAbel p σ (z i) ∧ x₀ i 0 ∈ abelAnnulus p ∧
          0 < σ * x₀ i 0 ∧ ContinuousAt (x₀ i) 0) ∧
        ∀ ε ∈ Ioo (-δ) δ, ε ≠ 0 →
          Pairwise (fun i j ↦ x₀ i ε ≠ x₀ j ε) ∧
          ∀ i, x₀ i ε ∈ abelAnnulus p ∧ 0 < σ * x₀ i ε ∧
            ODE.IsPiecewiseIsolatedLimitCycle (2 * π) (2 * π)
              (abelZonePlus m p q P₁ P₂ Q₁ Q₂ ε)
              (abelZoneMinus m p q P₁ P₂ Q₁ Q₂ ε) (x₀ i ε) ∧
            ∃ x : ℝ → ℝ, ODE.IsPiecewisePeriodicClosedOrbit (2 * π) (2 * π)
              (abelZonePlus m p q P₁ P₂ Q₁ Q₂ ε)
              (abelZoneMinus m p q P₁ P₂ Q₁ Q₂ ε) x ∧
              x 0 = x₀ i ε ∧ ∀ θ ∈ Icc 0 (2 * π), 0 < σ * x θ := by
  have hp1 : p ≠ 1 := (validExponents_iff.mp hval).2.1
  obtain ⟨σ, hσ, hCσ⟩ := exists_sigma_of_isReducedComponent hp1 hC
  obtain ⟨a, b, hab, hsub⟩ := component_exists_Ioo hC
  have hnw := (prop3_5_i_cos_cons_one (2 * m - 1) hval.alpha_ne_nat
    (component_cases hC)).mono hsub
  obtain ⟨c0, δ0, hδ0, hball⟩ := Real.exists_simple_zeros_ball_of_hasNonvanishingWronskiansOn
    (n := (2 * m - 1) + 2) (by omega) hab hnw
  obtain ⟨-, z₀, hz0_mono, hz0_oo, hz0_zero, hz0_deriv, -⟩ := hball c0 (Metric.mem_ball_self hδ0)
  obtain ⟨P₁, P₂, Qtilde₁, Qtilde₂, hP1_ag, hP2_ag, hQtilde1_ag, hQtilde2_ag, hM1_surj,
    hM2_surj⟩ := pro5cor_surjective hm c0
  let Q₁ : TwoZoneTrigCoeffs := Qtilde₁.withZeroA0.scale (branchScale p q σ)⁻¹
  let Q₂ : TwoZoneTrigCoeffs := Qtilde₂.scale (branchScale p q σ)⁻¹
  have hQ1_ag : Q₁.ZonesAgree m :=
    (twoZoneTrigCoeffs_zonesAgree_withZeroA0 hQtilde1_ag).scale (branchScale p q σ)⁻¹
  have hQ2_ag : Q₂.ZonesAgree m := hQtilde2_ag.scale (branchScale p q σ)⁻¹
  obtain ⟨-, -, hM1_C, hodd, hM2_unsc⟩ := unscale_M2_coeffs hval hC hσ
    ⟨by positivity, le_rfl⟩ m P₁ P₂ Qtilde₁ Qtilde₂ (hM1_surj (alpha p q))
    fun _ ↦ hQtilde1_ag
  have hM2_eval : ∀ ρ ∈ C,
      abelM2 (2 * π) m P₁ P₂ (Q₁.scale (branchScale p q σ)) (Q₂.scale (branchScale p q σ))
          (alpha p q) ρ =
        ∑ i : Fin ((2 * m - 1) + 2), c0 i * Fin.cons (α := fun _ ↦ ℝ → ℝ)
          (fun _ ↦ 1) (prop35TupleCos (2 * m - 1) (alpha p q)) i ρ := fun ρ hρ ↦ by
    rw [hM2_unsc ρ hρ, hM2_surj hval.alpha_ne_nat ρ (component_subset_union hC hρ)]
  let z : Fin (2 * m) → ℝ := fun i ↦ z₀ (Fin.cast (by omega) i)
  have hz_mono : StrictMono z := fun i j hij ↦ hz0_mono (Fin.mk_lt_mk.mpr (Fin.lt_def.mp hij))
  have hz_C : ∀ i, z i ∈ C := fun i ↦ hsub (hz0_oo _)
  obtain ⟨hM2_z, hM2_d⟩ := zeros_transfer_on_component hC c0 hM2_eval hz_C
    (fun i ↦ hz0_zero _) (fun i ↦ hz0_deriv _)
  refine ⟨σ, P₁, P₂, Q₁, Q₂, z, hσ, hCσ, hP1_ag, hP2_ag, hQ1_ag, hQ2_ag, hz_mono, hz_C,
    hM1_C, hM2_z, hM2_d, hodd, ?_⟩
  exact abel_limit_cycles_of_simple_M2_zeros hp1 hσ ⟨by positivity, le_rfl⟩ m P₁ P₂ Q₁ Q₂
    hz_mono.injective (fun i ↦ hCσ.symm ▸ hz_C i) (fun ρ hρ ↦ hM1_C ρ (hCσ ▸ hρ)) hM2_z hM2_d

/-- Zero-drift `2 * m - 1` second-order realization for `θ₁ = 2π` with smooth `ZonesAgree m`
matching, `P₂.bP 0 = 0`, `zoneMeanDrift (2 * π) m P₂ = 0`, `Q₁.bP 0 = 0`, `Q₂.bP 0 ≠ 0`, and
`IsQtildeOddShift m (2 * π) (Q₁.scale (branchScale p q σ))` (used for odd-`p`, odd-`(q - p)`
doubling and Remark 1 on `(3, 2)`). -/
theorem thm1_1_M2_lower_two_pi_strong {p q : ℤ} (hval : ValidExponents p q) {C : Set ℝ}
    (hC : IsReducedComponent p C) {m : ℕ} (hm : 1 ≤ m) :
    ∃ (σ : ℝ) (P₁ P₂ Q₁ Q₂ : TwoZoneTrigCoeffs) (z : Fin (2 * m - 1) → ℝ),
      (σ = 1 ∨ σ = -1) ∧ reducedComponentOfBranch p σ = C ∧
      P₁.ZonesAgree m ∧ P₂.ZonesAgree m ∧ Q₁.ZonesAgree m ∧ Q₂.ZonesAgree m ∧
      P₂.bP 0 = 0 ∧ zoneMeanDrift (2 * π) m P₂ = 0 ∧ Q₁.bP 0 = 0 ∧ Q₂.bP 0 ≠ 0 ∧
      StrictMono z ∧ (∀ i, z i ∈ C) ∧
      (∀ ρ ∈ C, abelM1 (2 * π) m P₁ (Q₁.scale (branchScale p q σ)) (alpha p q) ρ = 0) ∧
      (∀ i, abelM2 (2 * π) m P₁ P₂ (Q₁.scale (branchScale p q σ)) (Q₂.scale (branchScale p q σ))
        (alpha p q) (z i) = 0) ∧
      (∀ i, deriv (abelM2 (2 * π) m P₁ P₂ (Q₁.scale (branchScale p q σ))
        (Q₂.scale (branchScale p q σ)) (alpha p q)) (z i) ≠ 0) ∧
      IsQtildeOddShift m (2 * π) (Q₁.scale (branchScale p q σ)) ∧
      ∃ (δ : ℝ) (x₀ : Fin (2 * m - 1) → ℝ → ℝ), 0 < δ ∧
        (∀ i, x₀ i 0 = reducedToAbel p σ (z i) ∧ x₀ i 0 ∈ abelAnnulus p ∧
          0 < σ * x₀ i 0 ∧ ContinuousAt (x₀ i) 0) ∧
        ∀ ε ∈ Ioo (-δ) δ, ε ≠ 0 →
          Pairwise (fun i j ↦ x₀ i ε ≠ x₀ j ε) ∧
          ∀ i, x₀ i ε ∈ abelAnnulus p ∧ 0 < σ * x₀ i ε ∧
            ODE.IsPiecewiseIsolatedLimitCycle (2 * π) (2 * π)
              (abelZonePlus m p q P₁ P₂ Q₁ Q₂ ε)
              (abelZoneMinus m p q P₁ P₂ Q₁ Q₂ ε) (x₀ i ε) ∧
            ∃ x : ℝ → ℝ, ODE.IsPiecewisePeriodicClosedOrbit (2 * π) (2 * π)
              (abelZonePlus m p q P₁ P₂ Q₁ Q₂ ε)
              (abelZoneMinus m p q P₁ P₂ Q₁ Q₂ ε) x ∧
              x 0 = x₀ i ε ∧ ∀ θ ∈ Icc 0 (2 * π), 0 < σ * x θ := by
  have hp1 : p ≠ 1 := (validExponents_iff.mp hval).2.1
  obtain ⟨σ, hσ, hCσ⟩ := exists_sigma_of_isReducedComponent hp1 hC
  obtain ⟨a, b, hab, hsub⟩ := component_exists_Ioo hC
  have hnw := (prop3_5_i_cos (2 * m - 1) hval.alpha_ne_nat (component_cases hC)).mono hsub
  obtain ⟨d₀, δ₀, hδ₀, hball⟩ := Real.exists_simple_zeros_ball_of_hasNonvanishingWronskiansOn
    (n := (2 * m - 1) + 1) (by omega) hab hnw
  let c0 : Fin ((2 * m - 1) + 2) → ℝ := Fin.cons 0 d₀
  obtain ⟨P₁, P₂, Qtilde₁, Qtilde₂, hP1_ag, hP2_ag, hQtilde1_ag, hQtilde2_ag, hM1_surj,
    hM2_surj⟩ := pro5cor_surjective hm c0
  let t : ℝ := if Qtilde₂.bP 0 = 0 then δ₀ / 4 else 0
  let Qtilde₂' : TwoZoneTrigCoeffs :=
    { aP := Qtilde₂.aP
      aM := Qtilde₂.aM
      bP := fun k ↦ if k = 0 then Qtilde₂.bP 0 + t else Qtilde₂.bP k
      bM := fun k ↦ if k = 0 then Qtilde₂.bM 0 + t else Qtilde₂.bM k }
  have hQtilde2'_ag : Qtilde₂'.ZonesAgree m := by
    rw [TwoZoneTrigCoeffs.zonesAgree_iff] at hQtilde2_ag ⊢
    intro k hk
    by_cases hk0 : k = 0
    · subst hk0
      exact ⟨(hQtilde2_ag 0 hk).1, by simp [Qtilde₂', (hQtilde2_ag 0 hk).2]⟩
    · simpa [Qtilde₂', hk0] using hQtilde2_ag k hk
  have hQtilde2'_b0 : Qtilde₂'.bP 0 ≠ 0 := by
    change (if (0 : ℕ) = 0 then Qtilde₂.bP 0 + t else Qtilde₂.bP 0) ≠ 0
    rw [ite_eq_left rfl]
    dsimp only [t]
    by_cases h0 : Qtilde₂.bP 0 = 0
    · rw [ite_eq_left h0, h0, zero_add]
      positivity
    · rw [ite_eq_right h0, add_zero]
      exact h0
  let Q₁ : TwoZoneTrigCoeffs := Qtilde₁.withZeroA0.scale (branchScale p q σ)⁻¹
  let Q₂ : TwoZoneTrigCoeffs := Qtilde₂'.scale (branchScale p q σ)⁻¹
  have hQ1_ag : Q₁.ZonesAgree m :=
    (twoZoneTrigCoeffs_zonesAgree_withZeroA0 hQtilde1_ag).scale (branchScale p q σ)⁻¹
  have hQ2_ag : Q₂.ZonesAgree m := hQtilde2'_ag.scale (branchScale p q σ)⁻¹
  obtain ⟨-, -, hM1_C, hodd, hM2_unsc⟩ := unscale_M2_coeffs hval hC hσ
    ⟨by positivity, le_rfl⟩ m P₁ P₂ Qtilde₁ Qtilde₂' (hM1_surj (alpha p q))
    fun _ ↦ hQtilde1_ag
  have hQ1_b0 : Q₁.bP 0 = 0 := by
    have h1 := (prop1_add_one (component_cases hC) ⟨by positivity, le_rfl⟩ hval.alpha_ne_nat
      (fun ρ hρ ↦ hM1_surj (alpha p q) ρ (component_subset_union hC hρ))
      (fun _ ↦ hQtilde1_ag)).2.2.1 (by linarith [Real.pi_pos]) 0 (Nat.zero_le m)
    simp [Q₁, h1.1]
  have hQ2_b0 : Q₂.bP 0 ≠ 0 := by
    simp only [Q₂, TwoZoneTrigCoeffs.scale_bP]
    exact mul_ne_zero (inv_ne_zero (branchScale_ne_zero hp1 hσ)) hQtilde2'_b0
  have hP2_b0 : P₂.bP 0 = 0 := by
    let μ₀ : ℕ → ℝ := fun k ↦
      if k ≤ m then 2 * (Qtilde₂.bP k - rQuotLowB m Qtilde₁.aP P₁.aP P₁.bP k)
      else 2 * (-highCrossCoeff m Qtilde₁.aP P₁.bP k)
    let coeffA : Fin ((2 * m - 1) + 2) → ℝ := fun i ↦
      if i.1 = 0 then 2 * π * P₂.bP 0 else μ₀ (i.1 - 1)
    have hli := linearIndependent_on_component_int hC
      (prop3_5_i_cos_cons_one (2 * m - 1) hval.alpha_ne_nat (component_cases hC))
      (c := fun i ↦ coeffA i - c0 i) fun ρ hρ ↦ by
      have h1 := pro5cor_formula (component_cases hC) hm P₁ P₂ (Qtilde₂ := Qtilde₂)
        hQtilde1_ag hval.alpha_ne_nat
        (fun ρ' hρ' ↦ hM1_surj (alpha p q) ρ' (component_subset_union hC hρ'))
        (component_subset_union hC hρ)
      have h1' : abelM2 (2 * π) m P₁ P₂ Qtilde₁ Qtilde₂ (alpha p q) ρ =
          2 * π * P₂.bP 0 + ∑ k ∈ Finset.range (2 * m), μ₀ k * integCos k 0 π ρ (alpha p q) := h1
      have hsc : (∑ i : Fin ((2 * m - 1) + 2), coeffA i * Fin.cons (α := fun _ ↦ ℝ → ℝ)
            (fun _ ↦ 1) (prop35TupleCos (2 * m - 1) (alpha p q)) i ρ) =
          abelM2 (2 * π) m P₁ P₂ Qtilde₁ Qtilde₂ (alpha p q) ρ := by
        have hs0 := sum_cons_prop35TupleCos (2 * m - 1) (alpha p q) ρ (2 * π * P₂.bP 0) μ₀
        rw [show Finset.range ((2 * m - 1) + 1) = Finset.range (2 * m) from
          congrArg Finset.range (by omega)] at hs0
        change (∑ i : Fin ((2 * m - 1) + 2), coeffA i * Fin.cons (α := fun _ ↦ ℝ → ℝ)
            (fun _ ↦ 1) (prop35TupleCos (2 * m - 1) (alpha p q)) i ρ) = _ at hs0
        exact hs0.trans h1'.symm
      have h2 := hM2_surj hval.alpha_ne_nat ρ (component_subset_union hC hρ)
      simp_rw [sub_mul, Finset.sum_sub_distrib, hsc, h2, sub_self]
    have h0 := hli 0
    have hcA0 : coeffA 0 = 2 * π * P₂.bP 0 := rfl
    have hc00 : c0 0 = 0 := rfl
    rw [hcA0, hc00, sub_zero, mul_eq_zero] at h0
    exact h0.resolve_left (by positivity)
  have hdrift2 : zoneMeanDrift (2 * π) m P₂ = 0 := by
    rw [zoneMeanDrift_eq_two_pi_b0_of_zonesAgree hP2_ag, hP2_b0, mul_zero]
  let d : Fin ((2 * m - 1) + 1) → ℝ := fun j ↦ if j.1 = 0 then d₀ 0 + 2 * t else d₀ j
  have hd_ball : d ∈ Metric.ball d₀ δ₀ := by
    rw [Metric.mem_ball, dist_pi_lt_iff hδ₀]
    intro j
    dsimp only [d]
    split_ifs with hj0
    · have hj_eq : j = 0 := Fin.ext hj0
      rw [hj_eq, Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_pos two_pos]
      dsimp only [t]
      split_ifs
      · rw [abs_of_pos (by positivity)]; linarith
      · rw [abs_zero, mul_zero]; exact hδ₀
    · rw [dist_self]; exact hδ₀
  obtain ⟨-, z₀, hz0_mono, hz0_oo, hz0_zero, hz0_deriv, -⟩ := hball d hd_ball
  have hM2_eval : ∀ ρ ∈ C,
      abelM2 (2 * π) m P₁ P₂ (Q₁.scale (branchScale p q σ)) (Q₂.scale (branchScale p q σ))
          (alpha p q) ρ =
        ∑ j : Fin ((2 * m - 1) + 1), d j * prop35TupleCos (2 * m - 1) (alpha p q) j ρ := by
    intro ρ hρ
    rw [hM2_unsc ρ hρ]
    have h1 := pro5cor_formula (component_cases hC) hm P₁ P₂ (Qtilde₂ := Qtilde₂)
      hQtilde1_ag hval.alpha_ne_nat
      (fun ρ' hρ' ↦ hM1_surj (alpha p q) ρ' (component_subset_union hC hρ'))
      (component_subset_union hC hρ)
    have h1' : abelM2 (2 * π) m P₁ P₂ Qtilde₁ Qtilde₂ (alpha p q) ρ = 2 * π * P₂.bP 0 +
        ∑ k ∈ Finset.range (2 * m),
          (if k ≤ m then 2 * (Qtilde₂.bP k - rQuotLowB m Qtilde₁.aP P₁.aP P₁.bP k)
            else 2 * (-highCrossCoeff m Qtilde₁.aP P₁.bP k)) *
            integCos k 0 π ρ (alpha p q) := h1
    have h2 := pro5cor_formula (component_cases hC) hm P₁ P₂ (Qtilde₂ := Qtilde₂')
      hQtilde1_ag hval.alpha_ne_nat
      (fun ρ' hρ' ↦ hM1_surj (alpha p q) ρ' (component_subset_union hC hρ'))
      (component_subset_union hC hρ)
    have h2' : abelM2 (2 * π) m P₁ P₂ Qtilde₁ Qtilde₂' (alpha p q) ρ = 2 * π * P₂.bP 0 +
        ∑ k ∈ Finset.range (2 * m),
          (if k ≤ m then 2 * (Qtilde₂'.bP k - rQuotLowB m Qtilde₁.aP P₁.aP P₁.bP k)
            else 2 * (-highCrossCoeff m Qtilde₁.aP P₁.bP k)) *
            integCos k 0 π ρ (alpha p q) := h2
    have hdiff : (∑ k ∈ Finset.range (2 * m),
          (if k ≤ m then 2 * (Qtilde₂'.bP k - rQuotLowB m Qtilde₁.aP P₁.aP P₁.bP k)
            else 2 * (-highCrossCoeff m Qtilde₁.aP P₁.bP k)) * integCos k 0 π ρ (alpha p q)) -
        (∑ k ∈ Finset.range (2 * m),
          (if k ≤ m then 2 * (Qtilde₂.bP k - rQuotLowB m Qtilde₁.aP P₁.aP P₁.bP k)
            else 2 * (-highCrossCoeff m Qtilde₁.aP P₁.bP k)) * integCos k 0 π ρ (alpha p q)) =
        (2 * t) * integCos 0 0 π ρ (alpha p q) := by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single 0]
      · simp [Qtilde₂']; ring
      · intro k _ hk0
        dsimp only [Qtilde₂']
        rw [ite_eq_right hk0, sub_self]
      · intro h0_not; exfalso; exact h0_not (Finset.mem_range.mpr (by omega))
    have hsurj := hM2_surj hval.alpha_ne_nat ρ (component_subset_union hC hρ)
    have hsum0 : (∑ i : Fin ((2 * m - 1) + 2), c0 i * Fin.cons (α := fun _ ↦ ℝ → ℝ)
          (fun _ ↦ 1) (prop35TupleCos (2 * m - 1) (alpha p q)) i ρ) =
        ∑ j : Fin ((2 * m - 1) + 1), d₀ j * prop35TupleCos (2 * m - 1) (alpha p q) j ρ := by
      rw [Fin.sum_univ_succ]; simp [c0]
    have hsum_d : (∑ j : Fin ((2 * m - 1) + 1), d j * prop35TupleCos (2 * m - 1) (alpha p q) j ρ) =
        (∑ j : Fin ((2 * m - 1) + 1), d₀ j * prop35TupleCos (2 * m - 1) (alpha p q) j ρ) +
          (2 * t) * integCos 0 0 π ρ (alpha p q) := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      have h0d : d 0 = d₀ 0 + 2 * t := rfl
      have h0p : prop35TupleCos (2 * m - 1) (alpha p q) 0 ρ = integCos 0 0 π ρ (alpha p q) := by
        rw [prop35TupleCos_apply]; rfl
      have htail : (∑ j : Fin (2 * m - 1), d j.succ *
            prop35TupleCos (2 * m - 1) (alpha p q) j.succ ρ) =
          ∑ j : Fin (2 * m - 1), d₀ j.succ *
            prop35TupleCos (2 * m - 1) (alpha p q) j.succ ρ :=
        Finset.sum_congr rfl fun j _ ↦ by
          dsimp only [d]; rw [Fin.val_succ, ite_eq_right (Nat.succ_ne_zero _)]
      rw [htail, h0d, h0p]; ring
    rw [hsum_d, ← hsum0, ← hsurj]
    linarith
  let z : Fin (2 * m - 1) → ℝ := fun i ↦ z₀ (Fin.cast (by omega) i)
  have hz_mono : StrictMono z := fun i j hij ↦ hz0_mono (Fin.mk_lt_mk.mpr (Fin.lt_def.mp hij))
  have hz_C : ∀ i, z i ∈ C := fun i ↦ hsub (hz0_oo _)
  obtain ⟨hM2_z, hM2_d⟩ := zeros_transfer_on_component hC d hM2_eval hz_C
    (fun i ↦ hz0_zero _) (fun i ↦ hz0_deriv _)
  refine ⟨σ, P₁, P₂, Q₁, Q₂, z, hσ, hCσ, hP1_ag, hP2_ag, hQ1_ag, hQ2_ag, hP2_b0, hdrift2,
    hQ1_b0, hQ2_b0, hz_mono, hz_C, hM1_C, hM2_z, hM2_d, hodd, ?_⟩
  exact abel_limit_cycles_of_simple_M2_zeros hp1 hσ ⟨by positivity, le_rfl⟩ m P₁ P₂ Q₁ Q₂
    hz_mono.injective (fun i ↦ hCσ.symm ▸ hz_C i) (fun ρ hρ ↦ hM1_C ρ (hCσ ▸ hρ)) hM2_z hM2_d

end Theorem11SecondOrderLower

end Papers.arxiv_2603_25149
