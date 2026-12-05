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

public import Papers.arxiv_2603_25149.MainTheoremsM2Lower
public import Papers.arxiv_2603_25149.ErrataParity

import PaperLib.Analysis.Approximation.DiscreteWronskian
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.ODE.Gronwall.TwoSided

/-!
# Limit-Cycle Lower Bounds for `(equa1)` (`Theorem1-3`, Table 2, and Remark 1)

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of
`Theorem \ref{Theorem1-3}` (Table 2), Remark 1 (`(p, q) = (3, 2)` smooth classical Abel equation),
the sharp parity-doubling obstruction at `θ₁ = π` for odd `p` and even `q`, and joint non-vacuity
witnesses (`(3, 2)`, `(2, 3)`, `(3, 5)`) inside `namespace Papers.arxiv_2603_25149`.

## Main declarations

* Even-`p` row of Table 2: `theorem1_3_even_split` (`7m - 3`), `theorem1_3_even_pi` (`4m + 1`),
  and `theorem1_3_even_two_pi` (`2m`, sharpening Table 2's `2m - 1`).
* Odd-`p` row of Table 2: `theorem1_3_odd_split` (`14m - 6`, for all valid `q`),
  `theorem1_3_odd_even_sub_pi` (`8m + 2`), `theorem1_3_odd_even_sub_two_pi` (`4m`, sharpening
  Table 2's `4m - 2`), `theorem1_3_odd_two_pi` (`4m - 2`, for all valid `q`),
  `theorem1_3_odd_pi_eight_m` (`8m`, for all valid `q`), and
  `theorem1_3_odd_odd_sub_pi_obstruction` (`≤ 8m + 1 < 8m + 2` for `Odd p, Even q` under `(H)`).
* `remark1_classical_abel_two_pi`: `4m - 1` isolated limit cycles for `(p, q) = (3, 2)` at
  `θ₁ = 2π` (`4m - 2` nonzero cycles plus `x ≡ 0`).
* `joint_nonvacuity_witnesses`: explicit joint verification on `(3, 2)`, `(2, 3)`, `(3, 5)`.

## Source correspondence

* `LiangHuang-PiecewiseAbelEqu-ANS-accept.tex` (`arXiv:2603.25149`),
  lines 319–346 (`\label{Theorem1-3}`, Table 2, Remark 1).
-/

public section

noncomputable section

open Filter intervalIntegral MeasureTheory Metric Real Set Topology

namespace Papers.arxiv_2603_25149

/-! ### 1. Odd-`p` Component Uniqueness and Parity-Doubling Lifting Helper -/

section ParityDoublingHelpers

private lemma isReducedComponent_one_of_odd {p : ℤ} (hp1 : p ≠ 1) (hp_odd : Odd p)
    {C : Set ℝ} (hC : IsReducedComponent p C) :
    C = reducedComponentOfBranch p 1 := by
  have h1 := isReducedComponent_branch hp1 (Or.inl rfl : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1)
  have hev1p : Even (1 - p) := by obtain ⟨k, rfl⟩ := hp_odd; exact ⟨-k, by omega⟩
  rw [isReducedComponent_iff] at hC
  rcases hC with ⟨hCsub, rfl | rfl⟩
  · have hpos_not : reducedPosComponent ≠ reducedNegComponent := by
      intro h
      have h1_mem : (1 : ℝ) ∈ reducedNegComponent := h ▸ (by rw [reducedPosComponent_def]; norm_num)
      rw [reducedNegComponent_def, mem_Iio] at h1_mem
      norm_num at h1_mem
    rcases component_cases h1 with h | h
    · exact h.symm
    · exfalso
      have h1p : 0 < (1 - (p : ℝ)) * (1 : ℝ) ^ (1 - p) := by
        rw [reducedComponentOfBranch_def] at h
        split_ifs at h with hp
        · exact hp
        · exact absurd h hpos_not.symm
      rw [one_zpow, mul_one] at h1p
      have hp_lt : p < 1 := by exact_mod_cast sub_pos.mp h1p
      have hm3 : (-3 : ℝ) ∈ reducedPosComponent := by
        have ha : reducedAnnulus p = reducedPosComponent := by
          rw [reducedAnnulus_def, ite_eq_right (not_lt.mpr hp_lt.le), ite_eq_left hp_lt,
            ite_eq_left hp_odd]
        exact ha ▸ hCsub (by rw [reducedNegComponent_def, mem_Iio]; norm_num)
      rw [reducedPosComponent_def, mem_Ioi] at hm3
      norm_num at hm3
  · have hneg_not : reducedNegComponent ≠ reducedPosComponent := by
      intro h
      have hm3_mem : (-3 : ℝ) ∈ reducedPosComponent :=
        h ▸ (by rw [reducedNegComponent_def]; norm_num)
      rw [reducedPosComponent_def, mem_Ioi] at hm3_mem
      norm_num at hm3_mem
    rcases component_cases h1 with h | h
    · exfalso
      have h1p : ¬ 0 < (1 - (p : ℝ)) * (1 : ℝ) ^ (1 - p) := by
        rw [reducedComponentOfBranch_def] at h
        split_ifs at h with hp
        · exact absurd h hneg_not.symm
        · exact hp
      rw [one_zpow, mul_one] at h1p
      have hp_gt : 1 < p := by
        have h1p' : 1 - (p : ℝ) ≤ 0 := not_lt.mp h1p
        have h1p_ne : (1 : ℝ) - p ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hp1.symm)
        exact_mod_cast sub_neg.mp (lt_of_le_of_ne h1p' h1p_ne)
      have h1_mem : (1 : ℝ) ∈ reducedNegComponent := by
        have ha : reducedAnnulus p = reducedNegComponent := by
          rw [reducedAnnulus_def, ite_eq_left hp_gt, ite_eq_left hp_odd]
        exact ha ▸ hCsub (by rw [reducedPosComponent_def, mem_Ioi]; norm_num)
      rw [reducedNegComponent_def, mem_Iio] at h1_mem
      norm_num at h1_mem
    · exact h.symm

private lemma twoZoneTrigCoeffs_ext {x y : TwoZoneTrigCoeffs}
    (haP : ∀ k, x.aP k = y.aP k) (haM : ∀ k, x.aM k = y.aM k)
    (hbP : ∀ k, x.bP k = y.bP k) (hbM : ∀ k, x.bM k = y.bM k) : x = y := by
  cases x; cases y
  have haP' : _ = _ := funext haP
  have haM' : _ = _ := funext haM
  have hbP' : _ = _ := funext hbP
  have hbM' : _ = _ := funext hbM
  subst haP' haM' hbP' hbM'
  rfl

private lemma scale_scale_neg_one (c : TwoZoneTrigCoeffs) (r : ℝ) :
    (c.scale (-1)).scale r = c.scale (-r) :=
  twoZoneTrigCoeffs_ext
    (fun k ↦ by simp only [TwoZoneTrigCoeffs.scale_aP]; ring)
    (fun k ↦ by simp only [TwoZoneTrigCoeffs.scale_aM]; ring)
    (fun k ↦ by simp only [TwoZoneTrigCoeffs.scale_bP]; ring)
    (fun k ↦ by simp only [TwoZoneTrigCoeffs.scale_bM]; ring)

private lemma isQtildeOddShift_scale_neg_one {m : ℕ} {θ₁ : ℝ} {Q : TwoZoneTrigCoeffs}
    (h : IsQtildeOddShift m θ₁ Q) : IsQtildeOddShift m θ₁ (Q.scale (-1)) := by
  rw [isQtildeOddShift_iff] at h ⊢
  rcases h with ⟨h2pi, ha⟩ | ⟨hpi, h⟩
  · left; refine ⟨h2pi, fun k hk ↦ ?_⟩
    obtain ⟨hbP, hbM, ha_eq⟩ := ha k hk
    simp [hbP, hbM, ha_eq]
  · right; refine ⟨hpi, fun k hk ↦ ?_⟩
    obtain ⟨hb_eq, ha_eq⟩ := h k hk
    simp [hb_eq, ha_eq]

private lemma double_cycles_of_odd_p {p q : ℤ} (hval : ValidExponents p q) (hp_odd : Odd p)
    {θ₁ : ℝ} (hθ₁ : θ₁ ∈ Ioc 0 (2 * π)) {m : ℕ} {σ₀ : ℝ} (hσ₀ : σ₀ = 1 ∨ σ₀ = -1)
    (P₁ P₂ Q₁ Q₂ : TwoZoneTrigCoeffs) {k : ℕ} {z : Fin k → ℝ}
    (hz_mono : StrictMono z) (hz_mem : ∀ i, z i ∈ reducedComponentOfBranch p σ₀)
    (hM1 : ∀ ρ ∈ reducedComponentOfBranch p σ₀,
      abelM1 θ₁ m P₁ (Q₁.scale (branchScale p q σ₀)) (alpha p q) ρ = 0)
    (hM2_z : ∀ i, abelM2 θ₁ m P₁ P₂ (Q₁.scale (branchScale p q σ₀))
      (Q₂.scale (branchScale p q σ₀)) (alpha p q) (z i) = 0)
    (hM2_d : ∀ i, deriv (abelM2 θ₁ m P₁ P₂ (Q₁.scale (branchScale p q σ₀))
      (Q₂.scale (branchScale p q σ₀)) (alpha p q)) (z i) ≠ 0)
    (hodd : IsQtildeOddShift m θ₁ (Q₁.scale (branchScale p q σ₀)))
    (hparity : Even (q - p) ∨ zoneMeanDrift θ₁ m P₂ = 0) :
    let Q₁' := if σ₀ = 1 ∨ Even (q - p) then Q₁ else Q₁.scale (-1)
    let Q₂' := if σ₀ = 1 ∨ Even (q - p) then Q₂ else Q₂.scale (-1)
    ∃ (δ : ℝ) (x₀ : Fin (2 * k) → ℝ → ℝ), 0 < δ ∧
      (∀ i, x₀ i 0 ∈ abelAnnulus p ∧ ContinuousAt (x₀ i) 0) ∧
      ∀ ε ∈ Ioo (-δ) δ, ε ≠ 0 →
        Pairwise (fun i j ↦ x₀ i ε ≠ x₀ j ε) ∧
        ∀ i, x₀ i ε ∈ abelAnnulus p ∧
          ODE.IsPiecewiseIsolatedLimitCycle θ₁ (2 * π)
            (abelZonePlus m p q P₁ P₂ Q₁' Q₂' ε)
            (abelZoneMinus m p q P₁ P₂ Q₁' Q₂' ε) (x₀ i ε) ∧
          ∃ x : ℝ → ℝ, ODE.IsPiecewisePeriodicClosedOrbit θ₁ (2 * π)
            (abelZonePlus m p q P₁ P₂ Q₁' Q₂' ε)
            (abelZoneMinus m p q P₁ P₂ Q₁' Q₂' ε) x ∧
            x 0 = x₀ i ε := by
  classical
  intro Q₁' Q₂'
  have hp1 : p ≠ 1 := (validExponents_iff.mp hval).2.1
  have hC1 : IsReducedComponent p (reducedComponentOfBranch p 1) :=
    isReducedComponent_branch hp1 (Or.inl rfl)
  have hCσ : IsReducedComponent p (reducedComponentOfBranch p σ₀) :=
    isReducedComponent_branch hp1 hσ₀
  have hC_eq : reducedComponentOfBranch p σ₀ = reducedComponentOfBranch p 1 :=
    isReducedComponent_one_of_odd hp1 hp_odd hCσ
  have hsc_Q1 : Q₁'.scale (branchScale p q 1) = Q₁.scale (branchScale p q σ₀) := by
    rcases hσ₀ with rfl | rfl
    · simp [Q₁']
    · by_cases hev : Even (q - p)
      · rw [show Q₁' = Q₁ from ite_eq_left (Or.inr hev), branchScale_neg_of_even_sub hev]
      · have hodd_qp : Odd (q - p) := Int.not_even_iff_odd.mp hev
        have hnorm : ¬ ((-1 : ℝ) = 1 ∨ Even (q - p)) :=
          fun h ↦ h.elim (fun h1 ↦ by norm_num at h1) hev
        have hQ1' : Q₁' = Q₁.scale (-1) := ite_eq_right hnorm
        rw [hQ1', scale_scale_neg_one]
        congr 1
        rw [branchScale_apply, branchScale_apply, hodd_qp.neg_one_zpow, one_zpow]
        ring
  have hsc_Q2 : Q₂'.scale (branchScale p q 1) = Q₂.scale (branchScale p q σ₀) := by
    rcases hσ₀ with rfl | rfl
    · simp [Q₂']
    · by_cases hev : Even (q - p)
      · rw [show Q₂' = Q₂ from ite_eq_left (Or.inr hev), branchScale_neg_of_even_sub hev]
      · have hodd_qp : Odd (q - p) := Int.not_even_iff_odd.mp hev
        have hnorm : ¬ ((-1 : ℝ) = 1 ∨ Even (q - p)) :=
          fun h ↦ h.elim (fun h1 ↦ by norm_num at h1) hev
        have hQ2' : Q₂' = Q₂.scale (-1) := ite_eq_right hnorm
        rw [hQ2', scale_scale_neg_one]
        congr 1
        rw [branchScale_apply, branchScale_apply, hodd_qp.neg_one_zpow, one_zpow]
        ring
  have hz_mem1 : ∀ i, z i ∈ reducedComponentOfBranch p 1 := fun i ↦ hC_eq ▸ hz_mem i
  have hM1_P : ∀ ρ ∈ reducedComponentOfBranch p 1,
      abelM1 θ₁ m P₁ (Q₁'.scale (branchScale p q 1)) (alpha p q) ρ = 0 := fun ρ hρ ↦ by
    rw [hsc_Q1]; exact hM1 ρ (hC_eq ▸ hρ)
  have hM2_zP : ∀ i, abelM2 θ₁ m P₁ P₂ (Q₁'.scale (branchScale p q 1))
      (Q₂'.scale (branchScale p q 1)) (alpha p q) (z i) = 0 := fun i ↦ by
    rw [hsc_Q1, hsc_Q2]; exact hM2_z i
  have hM2_dP : ∀ i, deriv (abelM2 θ₁ m P₁ P₂ (Q₁'.scale (branchScale p q 1))
      (Q₂'.scale (branchScale p q 1)) (alpha p q)) (z i) ≠ 0 := fun i ↦ by
    rw [hsc_Q1, hsc_Q2]; exact hM2_d i
  have hoddP : IsQtildeOddShift m θ₁ (Q₁'.scale (branchScale p q 1)) := by
    rw [hsc_Q1]; exact hodd
  have hagP : θ₁ = 2 * π → (Q₁'.scale (branchScale p q 1)).ZonesAgree m := fun h2pi ↦ by
    rw [TwoZoneTrigCoeffs.zonesAgree_iff]
    have hodd' := isQtildeOddShift_iff.mp hoddP
    rcases hodd' with ⟨_, h⟩ | ⟨hpi, _⟩
    · intro j hj; exact ⟨(h j hj).2.2, by rw [(h j hj).1, (h j hj).2.1]⟩
    · exfalso; linarith [h2pi ▸ hpi, Real.pi_pos]
  have hdrift1 : zoneMeanDrift θ₁ m P₁ = 0 :=
    (prop1_add_one (component_cases hC1) hθ₁ hval.alpha_ne_nat hM1_P hagP).1
  obtain ⟨hcompM, hrep1, hrep2⟩ := errata_parity_doubling_repair hp1 hp_odd hθ₁ m P₁ P₂ Q₁' Q₂'
  have h1_cond : Even (q - p) ∨ (Odd (q - p) ∧ zoneMeanDrift θ₁ m P₁ = 0) :=
    (Int.even_or_odd (q - p)).imp_right fun ho ↦ ⟨ho, hdrift1⟩
  have h2_cond : Even (q - p) ∨ (Odd (q - p) ∧
      IsQtildeOddShift m θ₁ (Q₁'.scale (branchScale p q 1)) ∧ zoneMeanDrift θ₁ m P₂ = 0) := by
    rcases Int.even_or_odd (q - p) with he | ho
    · exact Or.inl he
    · rcases hparity with he | hd
      · exact absurd he (Int.not_even_iff_odd.mpr ho)
      · exact Or.inr ⟨ho, hoddP, hd⟩
  obtain ⟨_, _, hrep1_rw⟩ := hrep1 h1_cond
  obtain ⟨_, _, hrep2_rw⟩ := hrep2 h2_cond
  have hM1_M : ∀ ρ ∈ reducedComponentOfBranch p (-1),
      abelM1 θ₁ m P₁ (Q₁'.scale (branchScale p q (-1))) (alpha p q) ρ = 0 := fun ρ hρ ↦ by
    have hρ1 : ρ ∈ reducedComponentOfBranch p 1 := hcompM ▸ hρ
    exact (hrep1_rw ρ hρ1).2.1.mpr (hM1_P ρ hρ1)
  have hM2_zM : ∀ i, abelM2 θ₁ m P₁ P₂ (Q₁'.scale (branchScale p q (-1)))
      (Q₂'.scale (branchScale p q (-1))) (alpha p q) (z i) = 0 := fun i ↦
    (hrep2_rw (z i) (hz_mem1 i)).2.1.mpr (hM2_zP i)
  have hM2_dM : ∀ i, deriv (abelM2 θ₁ m P₁ P₂ (Q₁'.scale (branchScale p q (-1)))
      (Q₂'.scale (branchScale p q (-1))) (alpha p q)) (z i) ≠ 0 := fun i ↦
    mt (hrep2_rw (z i) (hz_mem1 i)).2.2.mp (hM2_dP i)
  obtain ⟨δP, xP, hδP, hxP0, hxP⟩ := abel_limit_cycles_of_simple_M2_zeros hp1 (Or.inl rfl) hθ₁ m
    P₁ P₂ Q₁' Q₂' hz_mono.injective hz_mem1 hM1_P hM2_zP hM2_dP
  obtain ⟨δM, xM, hδM, hxM0, hxM⟩ := abel_limit_cycles_of_simple_M2_zeros hp1 (Or.inr rfl) hθ₁ m
    P₁ P₂ Q₁' Q₂' hz_mono.injective (fun i ↦ hcompM ▸ hz_mem1 i) hM1_M hM2_zM hM2_dM
  let δ : ℝ := min δP δM
  let x₀ : Fin (2 * k) → ℝ → ℝ := fun i ↦
    if h : i.1 < k then xP ⟨i.1, h⟩ else xM ⟨i.1 - k, by omega⟩
  refine ⟨δ, x₀, lt_min hδP hδM, fun i ↦ ?_, fun ε hε hε0 ↦ ?_⟩
  · dsimp only [x₀]; split_ifs
    · exact ⟨(hxP0 _).2.1, (hxP0 _).2.2.2⟩
    · exact ⟨(hxM0 _).2.1, (hxM0 _).2.2.2⟩
  · have hεP : ε ∈ Ioo (-δP) δP :=
      ⟨by linarith [hε.1, min_le_left δP δM], by linarith [hε.2, min_le_left δP δM]⟩
    have hεM : ε ∈ Ioo (-δM) δM :=
      ⟨by linarith [hε.1, min_le_right δP δM], by linarith [hε.2, min_le_right δP δM]⟩
    obtain ⟨hpairP, hresP⟩ := hxP ε hεP hε0
    obtain ⟨hpairM, hresM⟩ := hxM ε hεM hε0
    refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · dsimp only [x₀]
      split_ifs with hi hj hj
      · exact hpairP fun h ↦ hij (Fin.ext (by simpa using congrArg Fin.val h))
      · have hp := (hresP ⟨i.1, hi⟩).2.1
        have hm := (hresM ⟨j.1 - k, by omega⟩).2.1
        linarith
      · have hm := (hresM ⟨i.1 - k, by omega⟩).2.1
        have hp := (hresP ⟨j.1, hj⟩).2.1
        linarith
      · exact hpairM fun h ↦ hij (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
    · dsimp only [x₀]; split_ifs
      · obtain ⟨hann, _, hiso, x, horb, hx0, _⟩ := hresP _
        exact ⟨hann, hiso, x, horb, hx0⟩
      · obtain ⟨hann, _, hiso, x, horb, hx0, _⟩ := hresM _
        exact ⟨hann, hiso, x, horb, hx0⟩

end ParityDoublingHelpers

/-! ### 2. `Theorem1-3` Table 2 Lower Bounds -/

section Table2Theorems

/-- `Theorem1-3` Table 2 (`Even p`, `θ₁ ∈ (0, π) ∪ (π, 2π)`): on either reduced component
`C ∈ {(-∞, -2), (0, +∞)}`, equation `(equa1)` has at least `7 * m - 3` isolated limit cycles. -/
theorem theorem1_3_even_split {p q : ℤ} (hval : ValidExponents p q) (hp_even : Even p)
    {θ₁ : ℝ} (hθ₁ : θ₁ ∈ Ioo 0 π ∪ Ioo π (2 * π)) {m : ℕ} (hm : 1 ≤ m)
    {C : Set ℝ} (hC : C = reducedNegComponent ∨ C = reducedPosComponent) :
    ∃ (P₁ P₂ Q₁ Q₂ : TwoZoneTrigCoeffs) (δ : ℝ) (x₀ : Fin (7 * m - 3) → ℝ → ℝ), 0 < δ ∧
      (∀ i, x₀ i 0 ∈ abelAnnulus p ∧ ContinuousAt (x₀ i) 0) ∧
      ∀ ε ∈ Ioo (-δ) δ, ε ≠ 0 →
        Pairwise (fun i j ↦ x₀ i ε ≠ x₀ j ε) ∧
        ∀ i, x₀ i ε ∈ abelAnnulus p ∧
          ODE.IsPiecewiseIsolatedLimitCycle θ₁ (2 * π)
            (abelZonePlus m p q P₁ P₂ Q₁ Q₂ ε)
            (abelZoneMinus m p q P₁ P₂ Q₁ Q₂ ε) (x₀ i ε) ∧
          ∃ x : ℝ → ℝ, ODE.IsPiecewisePeriodicClosedOrbit θ₁ (2 * π)
            (abelZonePlus m p q P₁ P₂ Q₁ Q₂ ε)
            (abelZoneMinus m p q P₁ P₂ Q₁ Q₂ ε) x ∧ x 0 = x₀ i ε := by
  have hp1 : p ≠ 1 := (validExponents_iff.mp hval).2.1
  have hC' : IsReducedComponent p C := isReducedComponent_of_even hp1 hp_even hC
  obtain ⟨_, P₁, P₂, Q₁, Q₂, _, _, _, _, _, _, _, _, _, _, δ, x₀, hδ, hx0, hx⟩ :=
    thm1_1_M2_lower_split hval hC' hθ₁ hm
  refine ⟨P₁, P₂, Q₁, Q₂, δ, x₀, hδ, fun i ↦ ⟨(hx0 i).2.1, (hx0 i).2.2.2⟩, fun ε hε hε0 ↦
    ⟨(hx ε hε hε0).1, fun i ↦ ?_⟩⟩
  obtain ⟨hann, -, hiso, x, hx_orb, hx0', -⟩ := (hx ε hε hε0).2 i
  exact ⟨hann, hiso, x, hx_orb, hx0'⟩

/-- `Theorem1-3` Table 2 (`Even p`, `θ₁ = π` under Assumption `(H)`): on either reduced component
`C ∈ {(-∞, -2), (0, +∞)}`, equation `(equa1)` has at least `4 * m + 1` isolated limit cycles. -/
theorem theorem1_3_even_pi {p q : ℤ} (hval : ValidExponents p q) (hp_even : Even p) {m : ℕ}
    (hm : 1 ≤ m) {C : Set ℝ} (hC : C = reducedNegComponent ∨ C = reducedPosComponent) :
    ∃ (P₁ P₂ Q₁ Q₂ : TwoZoneTrigCoeffs) (δ : ℝ) (x₀ : Fin (4 * m + 1) → ℝ → ℝ),
      AssumptionH m P₁ ∧ 0 < δ ∧
      (∀ i, x₀ i 0 ∈ abelAnnulus p ∧ ContinuousAt (x₀ i) 0) ∧
      ∀ ε ∈ Ioo (-δ) δ, ε ≠ 0 →
        Pairwise (fun i j ↦ x₀ i ε ≠ x₀ j ε) ∧
        ∀ i, x₀ i ε ∈ abelAnnulus p ∧
          ODE.IsPiecewiseIsolatedLimitCycle π (2 * π)
            (abelZonePlus m p q P₁ P₂ Q₁ Q₂ ε)
            (abelZoneMinus m p q P₁ P₂ Q₁ Q₂ ε) (x₀ i ε) ∧
          ∃ x : ℝ → ℝ, ODE.IsPiecewisePeriodicClosedOrbit π (2 * π)
            (abelZonePlus m p q P₁ P₂ Q₁ Q₂ ε)
            (abelZoneMinus m p q P₁ P₂ Q₁ Q₂ ε) x ∧ x 0 = x₀ i ε := by
  have hp1 : p ≠ 1 := (validExponents_iff.mp hval).2.1
  have hC' : IsReducedComponent p C := isReducedComponent_of_even hp1 hp_even hC
  obtain ⟨_, P₁, P₂, Q₁, Q₂, _, _, _, hH, _, _, _, _, _, _, δ, x₀, hδ, hx0, hx⟩ :=
    thm1_1_M2_lower_pi hval hC' hm
  refine ⟨P₁, P₂, Q₁, Q₂, δ, x₀, hH, hδ, fun i ↦ ⟨(hx0 i).2.1, (hx0 i).2.2.2⟩, fun ε hε hε0 ↦
    ⟨(hx ε hε hε0).1, fun i ↦ ?_⟩⟩
  obtain ⟨hann, -, hiso, x, hx_orb, hx0', -⟩ := (hx ε hε hε0).2 i
  exact ⟨hann, hiso, x, hx_orb, hx0'⟩

/-- `Theorem1-3` Table 2 (`Even p`, `θ₁ = 2π` with smooth `ZonesAgree m`): on either reduced
component `C ∈ {(-∞, -2), (0, +∞)}`, sharp `2 * m` isolated limit cycles (strengthening Table 2's
`≥ 2 * m - 1`). -/
theorem theorem1_3_even_two_pi {p q : ℤ} (hval : ValidExponents p q) (hp_even : Even p) {m : ℕ}
    (hm : 1 ≤ m) {C : Set ℝ} (hC : C = reducedNegComponent ∨ C = reducedPosComponent) :
    ∃ (P₁ P₂ Q₁ Q₂ : TwoZoneTrigCoeffs) (δ : ℝ) (x₀ : Fin (2 * m) → ℝ → ℝ),
      P₁.ZonesAgree m ∧ P₂.ZonesAgree m ∧ Q₁.ZonesAgree m ∧ Q₂.ZonesAgree m ∧ 0 < δ ∧
      (∀ i, x₀ i 0 ∈ abelAnnulus p ∧ ContinuousAt (x₀ i) 0) ∧
      ∀ ε ∈ Ioo (-δ) δ, ε ≠ 0 →
        Pairwise (fun i j ↦ x₀ i ε ≠ x₀ j ε) ∧
        ∀ i, x₀ i ε ∈ abelAnnulus p ∧
          ODE.IsPiecewiseIsolatedLimitCycle (2 * π) (2 * π)
            (abelZonePlus m p q P₁ P₂ Q₁ Q₂ ε)
            (abelZoneMinus m p q P₁ P₂ Q₁ Q₂ ε) (x₀ i ε) ∧
          ∃ x : ℝ → ℝ, ODE.IsPiecewisePeriodicClosedOrbit (2 * π) (2 * π)
            (abelZonePlus m p q P₁ P₂ Q₁ Q₂ ε)
            (abelZoneMinus m p q P₁ P₂ Q₁ Q₂ ε) x ∧ x 0 = x₀ i ε := by
  have hp1 : p ≠ 1 := (validExponents_iff.mp hval).2.1
  have hC' : IsReducedComponent p C := isReducedComponent_of_even hp1 hp_even hC
  obtain ⟨_, P₁, P₂, Q₁, Q₂, _, _, _, hP1, hP2, hQ1, hQ2, _, _, _, _, _, _, δ, x₀, hδ, hx0, hx⟩ :=
    thm1_1_M2_lower_two_pi hval hC' hm
  refine ⟨P₁, P₂, Q₁, Q₂, δ, x₀, hP1, hP2, hQ1, hQ2, hδ, fun i ↦ ⟨(hx0 i).2.1, (hx0 i).2.2.2⟩,
    fun ε hε hε0 ↦ ⟨(hx ε hε hε0).1, fun i ↦ ?_⟩⟩
  obtain ⟨hann, -, hiso, x, hx_orb, hx0', -⟩ := (hx ε hε hε0).2 i
  exact ⟨hann, hiso, x, hx_orb, hx0'⟩

/-- `Theorem1-3` Table 2 (`Odd p`, `θ₁ ∈ (0, π) ∪ (π, 2π)`): `14 * m - 6` isolated limit cycles
(`7m - 3` positive and `7m - 3` negative) for all valid `q` via zero-drift parity doubling. -/
theorem theorem1_3_odd_split {p q : ℤ} (hval : ValidExponents p q) (hp_odd : Odd p)
    {θ₁ : ℝ} (hθ₁ : θ₁ ∈ Ioo 0 π ∪ Ioo π (2 * π)) {m : ℕ} (hm : 1 ≤ m) :
    ∃ (P₁ P₂ Q₁ Q₂ : TwoZoneTrigCoeffs) (δ : ℝ) (x₀ : Fin (14 * m - 6) → ℝ → ℝ), 0 < δ ∧
      (∀ i, x₀ i 0 ∈ abelAnnulus p ∧ ContinuousAt (x₀ i) 0) ∧
      ∀ ε ∈ Ioo (-δ) δ, ε ≠ 0 →
        Pairwise (fun i j ↦ x₀ i ε ≠ x₀ j ε) ∧
        ∀ i, x₀ i ε ∈ abelAnnulus p ∧
          ODE.IsPiecewiseIsolatedLimitCycle θ₁ (2 * π)
            (abelZonePlus m p q P₁ P₂ Q₁ Q₂ ε)
            (abelZoneMinus m p q P₁ P₂ Q₁ Q₂ ε) (x₀ i ε) ∧
          ∃ x : ℝ → ℝ, ODE.IsPiecewisePeriodicClosedOrbit θ₁ (2 * π)
            (abelZonePlus m p q P₁ P₂ Q₁ Q₂ ε)
            (abelZoneMinus m p q P₁ P₂ Q₁ Q₂ ε) x ∧ x 0 = x₀ i ε := by
  have hp1 : p ≠ 1 := (validExponents_iff.mp hval).2.1
  obtain ⟨C, hC⟩ := exists_isReducedComponent hp1
  obtain ⟨σ₀, P₁, P₂, Q₁, Q₂, z, hσ₀, hCσ₀, hz_m, hz_C, hM1, hM2_z, hM2_d, hodd, hdrift2, _⟩ :=
    thm1_1_M2_lower_split hval hC hθ₁ hm
  let Q₁' := if σ₀ = 1 ∨ Even (q - p) then Q₁ else Q₁.scale (-1)
  let Q₂' := if σ₀ = 1 ∨ Even (q - p) then Q₂ else Q₂.scale (-1)
  obtain ⟨δ, x₀, hδ, hx0, hx⟩ := double_cycles_of_odd_p hval hp_odd (splitAngle_mem_Ioc hθ₁)
    hσ₀ P₁ P₂ Q₁ Q₂ hz_m (fun i ↦ hCσ₀.symm ▸ hz_C i) (fun ρ hρ ↦ hM1 ρ (hCσ₀ ▸ hρ))
    hM2_z hM2_d hodd (Or.inr hdrift2)
  have heq : 14 * m - 6 = 2 * (7 * m - 3) := by omega
  refine ⟨P₁, P₂, Q₁', Q₂', δ, fun i ↦ x₀ (Fin.cast heq i), hδ, fun i ↦ hx0 _,
    fun ε hε hε0 ↦ ?_⟩
  obtain ⟨hpair, hres⟩ := hx ε hε hε0
  exact ⟨fun i j hij ↦ hpair (Fin.cast_injective heq |>.ne hij), fun i ↦ hres _⟩

/-- `Theorem1-3` Table 2 (`Odd p`, `Even (q - p)`, `θ₁ = π` under Assumption `(H)`): `8 * m + 2`
isolated limit cycles (`4m + 1` positive and `4m + 1` negative). -/
theorem theorem1_3_odd_even_sub_pi {p q : ℤ} (hval : ValidExponents p q) (hp_odd : Odd p)
    (hq_sub : Even (q - p)) {m : ℕ} (hm : 1 ≤ m) :
    ∃ (P₁ P₂ Q₁ Q₂ : TwoZoneTrigCoeffs) (δ : ℝ) (x₀ : Fin (8 * m + 2) → ℝ → ℝ),
      AssumptionH m P₁ ∧ 0 < δ ∧
      (∀ i, x₀ i 0 ∈ abelAnnulus p ∧ ContinuousAt (x₀ i) 0) ∧
      ∀ ε ∈ Ioo (-δ) δ, ε ≠ 0 →
        Pairwise (fun i j ↦ x₀ i ε ≠ x₀ j ε) ∧
        ∀ i, x₀ i ε ∈ abelAnnulus p ∧
          ODE.IsPiecewiseIsolatedLimitCycle π (2 * π)
            (abelZonePlus m p q P₁ P₂ Q₁ Q₂ ε)
            (abelZoneMinus m p q P₁ P₂ Q₁ Q₂ ε) (x₀ i ε) ∧
          ∃ x : ℝ → ℝ, ODE.IsPiecewisePeriodicClosedOrbit π (2 * π)
            (abelZonePlus m p q P₁ P₂ Q₁ Q₂ ε)
            (abelZoneMinus m p q P₁ P₂ Q₁ Q₂ ε) x ∧ x 0 = x₀ i ε := by
  have hp1 : p ≠ 1 := (validExponents_iff.mp hval).2.1
  obtain ⟨C, hC⟩ := exists_isReducedComponent hp1
  obtain ⟨σ₀, P₁, P₂, Q₁, Q₂, z, hσ₀, hCσ₀, hH, hz_m, hz_C, hM1, hM2_z, hM2_d, hodd, _⟩ :=
    thm1_1_M2_lower_pi hval hC hm
  let Q₁' := if σ₀ = 1 ∨ Even (q - p) then Q₁ else Q₁.scale (-1)
  let Q₂' := if σ₀ = 1 ∨ Even (q - p) then Q₂ else Q₂.scale (-1)
  obtain ⟨δ, x₀, hδ, hx0, hx⟩ := double_cycles_of_odd_p hval hp_odd
    ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩ hσ₀ P₁ P₂ Q₁ Q₂ hz_m (fun i ↦ hCσ₀.symm ▸ hz_C i)
    (fun ρ hρ ↦ hM1 ρ (hCσ₀ ▸ hρ)) hM2_z hM2_d hodd (Or.inl hq_sub)
  have heq : 8 * m + 2 = 2 * (4 * m + 1) := by omega
  refine ⟨P₁, P₂, Q₁', Q₂', δ, fun i ↦ x₀ (Fin.cast heq i), hH, hδ, fun i ↦ hx0 _,
    fun ε hε hε0 ↦ ?_⟩
  obtain ⟨hpair, hres⟩ := hx ε hε hε0
  exact ⟨fun i j hij ↦ hpair (Fin.cast_injective heq |>.ne hij), fun i ↦ hres _⟩

/-- `Theorem1-3` Table 2 (`Odd p`, `Even (q - p)`, `θ₁ = 2π` with smooth `ZonesAgree m`): sharp
`4 * m` isolated limit cycles (`2m` positive and `2m` negative, sharpening Table 2's `4m - 2`). -/
theorem theorem1_3_odd_even_sub_two_pi {p q : ℤ} (hval : ValidExponents p q) (hp_odd : Odd p)
    (hq_sub : Even (q - p)) {m : ℕ} (hm : 1 ≤ m) :
    ∃ (P₁ P₂ Q₁ Q₂ : TwoZoneTrigCoeffs) (δ : ℝ) (x₀ : Fin (4 * m) → ℝ → ℝ),
      P₁.ZonesAgree m ∧ P₂.ZonesAgree m ∧ Q₁.ZonesAgree m ∧ Q₂.ZonesAgree m ∧ 0 < δ ∧
      (∀ i, x₀ i 0 ∈ abelAnnulus p ∧ ContinuousAt (x₀ i) 0) ∧
      ∀ ε ∈ Ioo (-δ) δ, ε ≠ 0 →
        Pairwise (fun i j ↦ x₀ i ε ≠ x₀ j ε) ∧
        ∀ i, x₀ i ε ∈ abelAnnulus p ∧
          ODE.IsPiecewiseIsolatedLimitCycle (2 * π) (2 * π)
            (abelZonePlus m p q P₁ P₂ Q₁ Q₂ ε)
            (abelZoneMinus m p q P₁ P₂ Q₁ Q₂ ε) (x₀ i ε) ∧
          ∃ x : ℝ → ℝ, ODE.IsPiecewisePeriodicClosedOrbit (2 * π) (2 * π)
            (abelZonePlus m p q P₁ P₂ Q₁ Q₂ ε)
            (abelZoneMinus m p q P₁ P₂ Q₁ Q₂ ε) x ∧ x 0 = x₀ i ε := by
  have hp1 : p ≠ 1 := (validExponents_iff.mp hval).2.1
  obtain ⟨C, hC⟩ := exists_isReducedComponent hp1
  obtain ⟨σ₀, P₁, P₂, Q₁, Q₂, z, hσ₀, hCσ₀, hP1, hP2, hQ1, hQ2, hz_m, hz_C, hM1, hM2_z, hM2_d,
    hodd, _⟩ := thm1_1_M2_lower_two_pi hval hC hm
  let Q₁' := if σ₀ = 1 ∨ Even (q - p) then Q₁ else Q₁.scale (-1)
  let Q₂' := if σ₀ = 1 ∨ Even (q - p) then Q₂ else Q₂.scale (-1)
  obtain ⟨δ, x₀, hδ, hx0, hx⟩ := double_cycles_of_odd_p hval hp_odd ⟨by positivity, le_rfl⟩ hσ₀
    P₁ P₂ Q₁ Q₂ hz_m (fun i ↦ hCσ₀.symm ▸ hz_C i) (fun ρ hρ ↦ hM1 ρ (hCσ₀ ▸ hρ))
    hM2_z hM2_d hodd (Or.inl hq_sub)
  have hQ1' : Q₁'.ZonesAgree m := by
    dsimp only [Q₁']; split_ifs <;> [exact hQ1; exact hQ1.scale (-1)]
  have hQ2' : Q₂'.ZonesAgree m := by
    dsimp only [Q₂']; split_ifs <;> [exact hQ2; exact hQ2.scale (-1)]
  have heq : 4 * m = 2 * (2 * m) := by omega
  refine ⟨P₁, P₂, Q₁', Q₂', δ, fun i ↦ x₀ (Fin.cast heq i), hP1, hP2, hQ1', hQ2', hδ,
    fun i ↦ hx0 _, fun ε hε hε0 ↦ ?_⟩
  obtain ⟨hpair, hres⟩ := hx ε hε hε0
  exact ⟨fun i j hij ↦ hpair (Fin.cast_injective heq |>.ne hij), fun i ↦ hres _⟩

/-- `Theorem1-3` Table 2 (`Odd p`, `θ₁ = 2π` with smooth `ZonesAgree m`): `4 * m - 2` isolated
limit cycles for all valid `q` (including `Even q`) via the zero-drift realization (`P₂.bP 0 = 0`,
`Q₁.bP 0 = 0`, `Q₂.bP 0 ≠ 0`). -/
theorem theorem1_3_odd_two_pi {p q : ℤ} (hval : ValidExponents p q) (hp_odd : Odd p)
    {m : ℕ} (hm : 1 ≤ m) :
    ∃ (P₁ P₂ Q₁ Q₂ : TwoZoneTrigCoeffs) (δ : ℝ) (x₀ : Fin (4 * m - 2) → ℝ → ℝ),
      P₁.ZonesAgree m ∧ P₂.ZonesAgree m ∧ Q₁.ZonesAgree m ∧ Q₂.ZonesAgree m ∧
      Q₁.bP 0 = 0 ∧ Q₂.bP 0 ≠ 0 ∧ 0 < δ ∧
      (∀ i, x₀ i 0 ∈ abelAnnulus p ∧ ContinuousAt (x₀ i) 0) ∧
      ∀ ε ∈ Ioo (-δ) δ, ε ≠ 0 →
        Pairwise (fun i j ↦ x₀ i ε ≠ x₀ j ε) ∧
        ∀ i, x₀ i ε ∈ abelAnnulus p ∧
          ODE.IsPiecewiseIsolatedLimitCycle (2 * π) (2 * π)
            (abelZonePlus m p q P₁ P₂ Q₁ Q₂ ε)
            (abelZoneMinus m p q P₁ P₂ Q₁ Q₂ ε) (x₀ i ε) ∧
          ∃ x : ℝ → ℝ, ODE.IsPiecewisePeriodicClosedOrbit (2 * π) (2 * π)
            (abelZonePlus m p q P₁ P₂ Q₁ Q₂ ε)
            (abelZoneMinus m p q P₁ P₂ Q₁ Q₂ ε) x ∧ x 0 = x₀ i ε := by
  have hp1 : p ≠ 1 := (validExponents_iff.mp hval).2.1
  obtain ⟨C, hC⟩ := exists_isReducedComponent hp1
  obtain ⟨σ₀, P₁, P₂, Q₁, Q₂, z, hσ₀, hCσ₀, hP1, hP2, hQ1, hQ2, _, hdrift2, hQ1_b0, hQ2_b0,
    hz_m, hz_C, hM1, hM2_z, hM2_d, hodd, _⟩ := thm1_1_M2_lower_two_pi_strong hval hC hm
  let Q₁' := if σ₀ = 1 ∨ Even (q - p) then Q₁ else Q₁.scale (-1)
  let Q₂' := if σ₀ = 1 ∨ Even (q - p) then Q₂ else Q₂.scale (-1)
  obtain ⟨δ, x₀, hδ, hx0, hx⟩ := double_cycles_of_odd_p hval hp_odd ⟨by positivity, le_rfl⟩ hσ₀
    P₁ P₂ Q₁ Q₂ hz_m (fun i ↦ hCσ₀.symm ▸ hz_C i) (fun ρ hρ ↦ hM1 ρ (hCσ₀ ▸ hρ))
    hM2_z hM2_d hodd (Or.inr hdrift2)
  have hQ1' : Q₁'.ZonesAgree m := by
    dsimp only [Q₁']; split_ifs <;> [exact hQ1; exact hQ1.scale (-1)]
  have hQ2' : Q₂'.ZonesAgree m := by
    dsimp only [Q₂']; split_ifs <;> [exact hQ2; exact hQ2.scale (-1)]
  have hQ1'_b0 : Q₁'.bP 0 = 0 := by
    dsimp only [Q₁']; split_ifs <;> simp [hQ1_b0]
  have hQ2'_b0 : Q₂'.bP 0 ≠ 0 := by
    dsimp only [Q₂']; split_ifs
    · exact hQ2_b0
    · simpa [TwoZoneTrigCoeffs.scale_bP] using hQ2_b0
  have heq : 4 * m - 2 = 2 * (2 * m - 1) := by omega
  refine ⟨P₁, P₂, Q₁', Q₂', δ, fun i ↦ x₀ (Fin.cast heq i), hP1, hP2, hQ1', hQ2', hQ1'_b0,
    hQ2'_b0, hδ, fun i ↦ hx0 _, fun ε hε hε0 ↦ ?_⟩
  obtain ⟨hpair, hres⟩ := hx ε hε hε0
  exact ⟨fun i j hij ↦ hpair (Fin.cast_injective heq |>.ne hij), fun i ↦ hres _⟩

/-- `Theorem1-3` Table 2 repaired bound (`Odd p`, `θ₁ = π` under Assumption `(H)`): with
`zoneMeanDrift π m P₂ = 0`, at least `8 * m` isolated limit cycles (`4m` positive and `4m` negative)
bifurcate cleanly for all valid `q` (including `Even q`). -/
theorem theorem1_3_odd_pi_eight_m {p q : ℤ} (hval : ValidExponents p q) (hp_odd : Odd p)
    {m : ℕ} (hm : 1 ≤ m) :
    ∃ (P₁ P₂ Q₁ Q₂ : TwoZoneTrigCoeffs) (δ : ℝ) (x₀ : Fin (8 * m) → ℝ → ℝ),
      AssumptionH m P₁ ∧ 0 < δ ∧
      (∀ i, x₀ i 0 ∈ abelAnnulus p ∧ ContinuousAt (x₀ i) 0) ∧
      ∀ ε ∈ Ioo (-δ) δ, ε ≠ 0 →
        Pairwise (fun i j ↦ x₀ i ε ≠ x₀ j ε) ∧
        ∀ i, x₀ i ε ∈ abelAnnulus p ∧
          ODE.IsPiecewiseIsolatedLimitCycle π (2 * π)
            (abelZonePlus m p q P₁ P₂ Q₁ Q₂ ε)
            (abelZoneMinus m p q P₁ P₂ Q₁ Q₂ ε) (x₀ i ε) ∧
          ∃ x : ℝ → ℝ, ODE.IsPiecewisePeriodicClosedOrbit π (2 * π)
            (abelZonePlus m p q P₁ P₂ Q₁ Q₂ ε)
            (abelZoneMinus m p q P₁ P₂ Q₁ Q₂ ε) x ∧ x 0 = x₀ i ε := by
  have hp1 : p ≠ 1 := (validExponents_iff.mp hval).2.1
  obtain ⟨C, hC⟩ := exists_isReducedComponent hp1
  obtain ⟨σ₀, P₁, P₂, Q₁, Q₂, z, hσ₀, hCσ₀, hH, hz_m, hz_C, hM1, hM2_z, hM2_d, hodd, hdrift2, _⟩ :=
    thm1_1_M2_lower_pi_zero_drift hval hC hm
  let Q₁' := if σ₀ = 1 ∨ Even (q - p) then Q₁ else Q₁.scale (-1)
  let Q₂' := if σ₀ = 1 ∨ Even (q - p) then Q₂ else Q₂.scale (-1)
  obtain ⟨δ, x₀, hδ, hx0, hx⟩ := double_cycles_of_odd_p hval hp_odd
    ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩ hσ₀ P₁ P₂ Q₁ Q₂ hz_m (fun i ↦ hCσ₀.symm ▸ hz_C i)
    (fun ρ hρ ↦ hM1 ρ (hCσ₀ ▸ hρ)) hM2_z hM2_d hodd (Or.inr hdrift2)
  have heq : 8 * m = 2 * (4 * m) := by omega
  refine ⟨P₁, P₂, Q₁', Q₂', δ, fun i ↦ x₀ (Fin.cast heq i), hH, hδ, fun i ↦ hx0 _,
    fun ε hε hε0 ↦ ?_⟩
  obtain ⟨hpair, hres⟩ := hx ε hε hε0
  exact ⟨fun i j hij ↦ hpair (Fin.cast_injective heq |>.ne hij), fun i ↦ hres _⟩

end Table2Theorems

/-! ### 3. Parity Obstruction at `θ₁ = π` for `Odd p`, `Even q` (`8m + 2` Impossible) -/

section ParityObstructionPi

/-- **Obstruction to Table 2's `≥ 8m + 2` for `Odd p`, `Even q` at `θ₁ = π` under Assumption
`(H)`**: whenever `Odd p`, `Odd (q - p)`, `AssumptionH m P₁`, `M₁⁺ ≡ 0` on
`reducedComponentOfBranch p 1` and `M₁⁻ ≡ 0` on `reducedComponentOfBranch p (-1)`, and `M₂⁺` is
not identically zero, any finite zero sets `Zpos, Zneg` of `M₂⁺` and `M₂⁻` on those branches
satisfy `Zpos.card + Zneg.card ≤ 8 * m + 1 < 8 * m + 2`. -/
theorem theorem1_3_odd_odd_sub_pi_obstruction {p q : ℤ} (hval : ValidExponents p q)
    (hp_odd : Odd p) (hq_sub : Odd (q - p)) {m : ℕ} (hm : 1 ≤ m)
    (P₁ P₂ Q₁ Q₂ : TwoZoneTrigCoeffs) (hH : AssumptionH m P₁)
    (hM1P : ∀ ρ ∈ reducedComponentOfBranch p 1,
      abelM1 π m P₁ (Q₁.scale (branchScale p q 1)) (alpha p q) ρ = 0)
    (hM1M : ∀ ρ ∈ reducedComponentOfBranch p (-1),
      abelM1 π m P₁ (Q₁.scale (branchScale p q (-1))) (alpha p q) ρ = 0)
    (hntP : ∃ ρ₀ ∈ reducedComponentOfBranch p 1,
      abelM2 π m P₁ P₂ (Q₁.scale (branchScale p q 1)) (Q₂.scale (branchScale p q 1))
        (alpha p q) ρ₀ ≠ 0)
    (Zpos Zneg : Finset ℝ)
    (hZpos_sub : (↑Zpos : Set ℝ) ⊆ reducedComponentOfBranch p 1)
    (hZneg_sub : (↑Zneg : Set ℝ) ⊆ reducedComponentOfBranch p (-1))
    (hZpos : ∀ ρ ∈ Zpos,
      abelM2 π m P₁ P₂ (Q₁.scale (branchScale p q 1)) (Q₂.scale (branchScale p q 1))
        (alpha p q) ρ = 0)
    (hZneg : ∀ ρ ∈ Zneg,
      abelM2 π m P₁ P₂ (Q₁.scale (branchScale p q (-1))) (Q₂.scale (branchScale p q (-1)))
        (alpha p q) ρ = 0) :
    Zpos.card + Zneg.card ≤ 8 * m + 1 := by
  have hp1 : p ≠ 1 := (validExponents_iff.mp hval).2.1
  let C : Set ℝ := reducedComponentOfBranch p 1
  have hC : IsReducedComponent p C := isReducedComponent_branch hp1 (Or.inl rfl)
  have hCM : reducedComponentOfBranch p (-1) = C :=
    isReducedComponent_one_of_odd hp1 hp_odd (isReducedComponent_branch hp1 (Or.inr rfl))
  have hM1M' : ∀ ρ ∈ C,
      abelM1 π m P₁ (Q₁.scale (branchScale p q (-1))) (alpha p q) ρ = 0 :=
    fun ρ hρ ↦ hM1M ρ (hCM.symm ▸ hρ)
  have hZneg_sub' : (↑Zneg : Set ℝ) ⊆ C := hCM ▸ hZneg_sub
  let Qtilde₁P := Q₁.scale (branchScale p q 1)
  let Qtilde₁M := Q₁.scale (branchScale p q (-1))
  let Qtilde₂P := Q₂.scale (branchScale p q 1)
  let Qtilde₂M := Q₂.scale (branchScale p q (-1))
  have hQ1_neg : Qtilde₁M = Qtilde₁P.scale (-1) := by
    have hsc : branchScale p q (-1) = -branchScale p q 1 := by
      rw [branchScale_apply, branchScale_apply, hq_sub.neg_one_zpow, one_zpow]; ring
    exact twoZoneTrigCoeffs_ext
      (fun k ↦ by
        dsimp only [Qtilde₁M, Qtilde₁P]
        simp only [TwoZoneTrigCoeffs.scale_aP, hsc]; ring)
      (fun k ↦ by
        dsimp only [Qtilde₁M, Qtilde₁P]
        simp only [TwoZoneTrigCoeffs.scale_aM, hsc]; ring)
      (fun k ↦ by
        dsimp only [Qtilde₁M, Qtilde₁P]
        simp only [TwoZoneTrigCoeffs.scale_bP, hsc]; ring)
      (fun k ↦ by
        dsimp only [Qtilde₁M, Qtilde₁P]
        simp only [TwoZoneTrigCoeffs.scale_bM, hsc]; ring)
  have hQ2_neg : Qtilde₂M = Qtilde₂P.scale (-1) := by
    have hsc : branchScale p q (-1) = -branchScale p q 1 := by
      rw [branchScale_apply, branchScale_apply, hq_sub.neg_one_zpow, one_zpow]; ring
    exact twoZoneTrigCoeffs_ext
      (fun k ↦ by
        dsimp only [Qtilde₂M, Qtilde₂P]
        simp only [TwoZoneTrigCoeffs.scale_aP, hsc]; ring)
      (fun k ↦ by
        dsimp only [Qtilde₂M, Qtilde₂P]
        simp only [TwoZoneTrigCoeffs.scale_aM, hsc]; ring)
      (fun k ↦ by
        dsimp only [Qtilde₂M, Qtilde₂P]
        simp only [TwoZoneTrigCoeffs.scale_bP, hsc]; ring)
      (fun k ↦ by
        dsimp only [Qtilde₂M, Qtilde₂P]
        simp only [TwoZoneTrigCoeffs.scale_bM, hsc]; ring)
  let p₂₀ : ℝ := zoneMeanDrift π m P₂
  let s : ℕ → ℝ := fun k ↦ (P₁.bP k + P₁.bM k) / (k : ℝ)
  let A : ℕ → ℝ := piQuotTrigA m s Qtilde₁P.aP
  let B : ℕ → ℝ := piQuotTrigB m s Qtilde₁P.bP
  let varpi₁ : ℝ := -piQuotPoly m s Qtilde₁P.aP Qtilde₁P.bP 0
  let varpi₂ : ℝ := piQuotPoly m s Qtilde₁P.aP Qtilde₁P.bP π
  let lam : ℕ → ℝ := fun k ↦ (if k ≤ m then Qtilde₂P.aP k - Qtilde₂P.aM k else 0) + (k : ℝ) * B k
  let μ : ℕ → ℝ := fun k ↦ (if k ≤ m then Qtilde₂P.bP k + Qtilde₂P.bM k else 0) - (k : ℝ) * A k
  let coeff : Fin (4 * m + 2) → ℝ := fun i ↦
    if i.1 = 0 then p₂₀
    else if i.1 = 1 then varpi₁
    else if i.1 = 2 then varpi₂
    else if i.1 ≤ 2 * m + 2 then μ (i.1 - 3)
    else lam (4 * m + 2 - i.1)
  let d : Fin (4 * m + 1) → ℝ := Fin.tail coeff
  let G : ℝ → ℝ := fun ρ ↦ ∑ j : Fin (4 * m + 1), d j * Fin.tail (prop37Tuple m (alpha p q)) j ρ
  have hM2P_eq : ∀ ρ ∈ C,
      abelM2 π m P₁ P₂ Qtilde₁P Qtilde₂P (alpha p q) ρ = p₂₀ + G ρ := fun ρ hρ ↦ by
    have h1 := cor1_formula (component_cases hC) hm P₁ P₂ (Qtilde₂ := Qtilde₂P)
      hval.alpha_ne_nat hM1P hH (component_subset_union hC hρ)
    have h1' : abelM2 π m P₁ P₂ Qtilde₁P Qtilde₂P (alpha p q) ρ =
        p₂₀ + varpi₁ * |ρ| ^ alpha p q + varpi₂ * |ρ + 2| ^ alpha p q +
          ∑ k ∈ Finset.Icc 1 (2 * m - 1), lam k * integSin k 0 π ρ (alpha p q) +
          ∑ k ∈ Finset.range (2 * m), μ k * integCos k 0 π ρ (alpha p q) := h1
    rw [← sum_prop37Tuple hm (alpha p q) ρ p₂₀ varpi₁ varpi₂ lam μ] at h1'
    change abelM2 π m P₁ P₂ Qtilde₁P Qtilde₂P (alpha p q) ρ =
      ∑ i : Fin (4 * m + 2), coeff i * prop37Tuple m (alpha p q) i ρ at h1'
    rw [h1', Fin.sum_univ_succ]
    have hc0 : coeff 0 = p₂₀ := rfl
    rw [hc0, prop37Tuple_zero, mul_one]
    rfl
  have hM2M_eq : ∀ ρ ∈ C,
      abelM2 π m P₁ P₂ Qtilde₁M Qtilde₂M (alpha p q) ρ = p₂₀ - G ρ := fun ρ hρ ↦ by
    have hθpi : (π : ℝ) ∈ Ioc 0 (2 * π) := ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩
    have hag : (π : ℝ) = 2 * π → Qtilde₁P.ZonesAgree m :=
      fun h ↦ absurd h (by linarith [Real.pi_pos])
    have hagM : (π : ℝ) = 2 * π → Qtilde₁M.ZonesAgree m :=
      fun h ↦ absurd h (by linarith [Real.pi_pos])
    have hρu := component_subset_union hC hρ
    have hP := abelM2_eq_drift_add_signedI_of_M1_zero (component_cases hC) hθpi P₁ P₂
      (Qtilde₂ := Qtilde₂P) hval.alpha_ne_nat hM1P hag hρu
    have hM := abelM2_eq_drift_add_signedI_of_M1_zero (component_cases hC) hθpi P₁ P₂
      (Qtilde₂ := Qtilde₂M) hval.alpha_ne_nat hM1M' hagM hρu
    have he1 : (∫ θ in (0 : ℝ)..π, Qtilde₂M.evalPlus m θ * |1 + ρ - cos θ| ^ alpha p q) =
        -(∫ θ in (0 : ℝ)..π, Qtilde₂P.evalPlus m θ * |1 + ρ - cos θ| ^ alpha p q) := by
      simp_rw [hQ2_neg, TwoZoneTrigCoeffs.scale_evalPlus, neg_one_mul, neg_mul]
      exact intervalIntegral.integral_neg
    have he2 : (∫ θ in π..(2 * π), Qtilde₂M.evalMinus m θ * |1 + ρ - cos θ| ^ alpha p q) =
        -(∫ θ in π..(2 * π), Qtilde₂P.evalMinus m θ * |1 + ρ - cos θ| ^ alpha p q) := by
      simp_rw [hQ2_neg, TwoZoneTrigCoeffs.scale_evalMinus, neg_one_mul, neg_mul]
      exact intervalIntegral.integral_neg
    have hI : signedSecondOrderI π m P₁ Qtilde₁M (alpha p q) ρ =
        -signedSecondOrderI π m P₁ Qtilde₁P (alpha p q) ρ := by
      have hQ1_eval : ∀ θ : ℝ, Qtilde₁M.eval m π θ = -Qtilde₁P.eval m π θ := fun θ ↦ by
        rw [hQ1_neg, TwoZoneTrigCoeffs.eval_apply, TwoZoneTrigCoeffs.eval_apply,
          TwoZoneTrigCoeffs.scale_evalPlus, TwoZoneTrigCoeffs.scale_evalMinus]
        split_ifs <;> ring
      simp only [signedSecondOrderI_apply, hQ1_eval, neg_mul]
      exact intervalIntegral.integral_neg
    have hsum_neg : abelM2 π m P₁ P₂ Qtilde₁M Qtilde₂M (alpha p q) ρ +
        abelM2 π m P₁ P₂ Qtilde₁P Qtilde₂P (alpha p q) ρ = 2 * p₂₀ := by
      rw [hP, hM, he1, he2, hI]
      dsimp only [p₂₀, Qtilde₁P]
      ring
    linarith only [hsum_neg, hM2P_eq ρ hρ]
  have hnw_full := prop3_7_hasNonvanishingWronskiansOn hm hval.alpha_ne_nat (component_cases hC)
  have hnw_tail :=
    prop3_7_tail_hasNonvanishingWronskiansOn hm hval.alpha_ne_nat (component_cases hC)
  have hcons_eq : Fin.cons (fun _ : ℝ ↦ (1 : ℝ)) (Fin.tail (prop37Tuple m (alpha p q))) =
      prop37Tuple m (alpha p q) := by
    ext i ρ
    cases i using Fin.cases with
    | zero => simp
    | succ j => rfl
  have hcd_tail : ∀ (j : Fin (4 * m + 1)) (x : ℝ), x ∈ C →
      ContDiffAt ℝ (4 * m + 1 : ℕ) (Fin.tail (prop37Tuple m (alpha p q)) j) x := by
    intro j x hx
    exact hnw_full.1 j.succ x hx
  have hnw_deriv : Real.HasNonvanishingWronskiansOn
      (fun j : Fin (4 * m + 1) ↦ deriv (Fin.tail (prop37Tuple m (alpha p q)) j)) C := by
    rw [← Real.hasNonvanishingWronskiansOn_cons_one_iff hcd_tail, hcons_eq]
    exact hnw_full
  have hG_diff : ∀ x ∈ C, DifferentiableAt ℝ G x := fun x hx ↦
    DifferentiableAt.fun_sum fun j _ ↦
      ((hcd_tail j x hx).differentiableAt (by positivity)).const_mul (d j)
  have hG_deriv : ∀ x ∈ C,
      deriv G x = ∑ j : Fin (4 * m + 1),
        d j * deriv (Fin.tail (prop37Tuple m (alpha p q)) j) x := fun x hx ↦ by
    have hfun : G = ∑ j : Fin (4 * m + 1),
        fun ρ ↦ d j * Fin.tail (prop37Tuple m (alpha p q)) j ρ := by
      ext ρ; simp [G]
    rw [hfun, deriv_sum (fun j _ ↦
      ((hcd_tail j x hx).differentiableAt (by positivity)).const_mul (d j))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact deriv_const_mul (d j) ((hcd_tail j x hx).differentiableAt (by positivity))
  have hC_ord : C.OrdConnected := by
    rcases component_cases hC with h | h <;> rw [h]
    · rw [reducedNegComponent_def]; exact ordConnected_Iio
    · rw [reducedPosComponent_def]; exact ordConnected_Ioi
  by_cases hp0 : p₂₀ = 0
  · have hG_nt : ∃ ρ₀ ∈ C, G ρ₀ ≠ 0 := by
      obtain ⟨ρ₀, hρ₀, hne⟩ := hntP
      refine ⟨ρ₀, hρ₀, ?_⟩
      rwa [hM2P_eq ρ₀ hρ₀, hp0, zero_add] at hne
    have hd_ne : d ≠ 0 := by
      intro hd0
      obtain ⟨ρ₀, _, hne⟩ := hG_nt
      apply hne
      simp [G, hd0]
    obtain ⟨a, b, -, hZpos_oo, hab_sub⟩ := component_exists_Ioo_superset hC Zpos hZpos_sub
    have hTpos :=
      ((hnw_tail.mono hab_sub).isCTSystemOn_of_convex isOpen_Ioo (convex_Ioo a b)).isTSystemOn
    have hltPos : Zpos.card < 4 * m + 1 :=
      (Real.isTSystemOn_iff.mp hTpos) d hd_ne Zpos (fun x hx ↦ hZpos_oo hx) fun x hx ↦ by
        have hxC := hZpos_sub hx
        have h0 := hZpos x hx
        rw [hM2P_eq x hxC, hp0, zero_add] at h0
        exact h0
    obtain ⟨a', b', -, hZneg_oo, ha'b'_sub⟩ :=
      component_exists_Ioo_superset hC Zneg hZneg_sub'
    have hTneg :=
      ((hnw_tail.mono ha'b'_sub).isCTSystemOn_of_convex isOpen_Ioo (convex_Ioo a' b')).isTSystemOn
    have hltNeg : Zneg.card < 4 * m + 1 :=
      (Real.isTSystemOn_iff.mp hTneg) d hd_ne Zneg (fun x hx ↦ hZneg_oo hx) fun x hx ↦ by
        have hxC := hZneg_sub' hx
        have h0 := hZneg x hx
        rw [hM2M_eq x hxC, hp0, zero_sub, neg_eq_zero] at h0
        exact h0
    omega
  · have hdisj : Disjoint Zpos Zneg := Finset.disjoint_left.mpr fun ρ h1 h2 ↦ by
      have hρC := hZpos_sub h1
      have hP0 := hZpos ρ h1
      have hM0 := hZneg ρ h2
      rw [hM2P_eq ρ hρC] at hP0
      rw [hM2M_eq ρ hρC] at hM0
      apply hp0
      linarith only [hP0, hM0]
    by_cases hd0 : d = 0
    · have hZpos_e : Zpos = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun ρ hρ ↦ by
        have hP0 := hZpos ρ hρ
        rw [hM2P_eq ρ (hZpos_sub hρ)] at hP0
        simp [G, hd0, hp0] at hP0
      have hZneg_e : Zneg = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun ρ hρ ↦ by
        have hM0 := hZneg ρ hρ
        rw [hM2M_eq ρ (hZneg_sub' hρ)] at hM0
        simp [G, hd0, hp0] at hM0
      rw [hZpos_e, hZneg_e]; simp
    · let Z : Finset ℝ := Zpos ∪ Zneg
      have hZ_card : Z.card = Zpos.card + Zneg.card := Finset.card_union_of_disjoint hdisj
      rw [← hZ_card]
      by_cases hZ2 : Z.card ≤ 1
      · omega
      · have hZ_sub : (↑Z : Set ℝ) ⊆ C := by
          rw [Finset.coe_union]; exact Set.union_subset hZpos_sub hZneg_sub'
        let w : Fin Z.card → ℝ := Z.orderEmbOfFin rfl
        have hw_mono : StrictMono w := (Z.orderEmbOfFin rfl).strictMono
        have hw_mem : ∀ i, w i ∈ Z := fun i ↦ Z.orderEmbOfFin_mem rfl i
        have hG_sign : ∀ x ∈ Z, (x ∈ Zpos ∧ G x = -p₂₀) ∨ (x ∈ Zneg ∧ G x = p₂₀) := fun x hx ↦ by
          rcases Finset.mem_union.mp hx with hxP | hxM
          · left; refine ⟨hxP, ?_⟩
            have h0 := hZpos x hxP
            rw [hM2P_eq x (hZpos_sub hxP)] at h0
            linarith only [h0]
          · right; refine ⟨hxM, ?_⟩
            have h0 := hZneg x hxM
            rw [hM2M_eq x (hZneg_sub' hxM)] at h0
            linarith only [h0]
        have hmid : ∀ i : Fin (Z.card - 1),
            ∃ ξ ∈ Ioo (w ⟨i.1, by omega⟩) (w ⟨i.1 + 1, by omega⟩),
              G ξ = 0 ∨ deriv G ξ = 0 := fun i ↦ by
          let a := w ⟨i.1, by omega⟩
          let b := w ⟨i.1 + 1, by omega⟩
          have hab : a < b := hw_mono (Fin.mk_lt_mk.mpr (by omega))
          have haZ : a ∈ Z := hw_mem _
          have hbZ : b ∈ Z := hw_mem _
          have hIcc_C : Icc a b ⊆ C := hC_ord.out (hZ_sub haZ) (hZ_sub hbZ)
          have hG_cont : ContinuousOn G (Icc a b) :=
            fun x hx ↦ (hG_diff x (hIcc_C hx)).continuousAt.continuousWithinAt
          rcases hG_sign a haZ with ⟨_, hGa⟩ | ⟨_, hGa⟩ <;>
            rcases hG_sign b hbZ with ⟨_, hGb⟩ | ⟨_, hGb⟩
          · obtain ⟨ξ, hξ, hdrv⟩ := exists_deriv_eq_zero hab hG_cont (by rw [hGa, hGb])
            exact ⟨ξ, hξ, Or.inr hdrv⟩
          · have h0 : (0 : ℝ) ∈ Ioo (-p₂₀) p₂₀ ∨ (0 : ℝ) ∈ Ioo p₂₀ (-p₂₀) := by
              rcases lt_or_gt_of_ne hp0 with hlt | hgt
              · right; exact ⟨hlt, by linarith only [hlt]⟩
              · left; exact ⟨by linarith only [hgt], hgt⟩
            rcases h0 with h | h
            · obtain ⟨ξ, hξ, hG0⟩ :=
                intermediate_value_Ioo hab.le hG_cont (by rw [hGa, hGb]; exact h)
              exact ⟨ξ, hξ, Or.inl hG0⟩
            · obtain ⟨ξ, hξ, hG0⟩ :=
                intermediate_value_Ioo' hab.le hG_cont (by rw [hGa, hGb]; exact h)
              exact ⟨ξ, hξ, Or.inl hG0⟩
          · have h0 : (0 : ℝ) ∈ Ioo (-p₂₀) p₂₀ ∨ (0 : ℝ) ∈ Ioo p₂₀ (-p₂₀) := by
              rcases lt_or_gt_of_ne hp0 with hlt | hgt
              · right; exact ⟨hlt, by linarith only [hlt]⟩
              · left; exact ⟨by linarith only [hgt], hgt⟩
            rcases h0 with h | h
            · obtain ⟨ξ, hξ, hG0⟩ :=
                intermediate_value_Ioo' hab.le hG_cont (by rw [hGa, hGb]; exact h)
              exact ⟨ξ, hξ, Or.inl hG0⟩
            · obtain ⟨ξ, hξ, hG0⟩ :=
                intermediate_value_Ioo hab.le hG_cont (by rw [hGa, hGb]; exact h)
              exact ⟨ξ, hξ, Or.inl hG0⟩
          · obtain ⟨ξ, hξ, hdrv⟩ := exists_deriv_eq_zero hab hG_cont (by rw [hGa, hGb])
            exact ⟨ξ, hξ, Or.inr hdrv⟩
        choose ξ hξ_oo hξ_zero using hmid
        have hξ_mono : StrictMono ξ := fun i j hij ↦ by
          have hle : w ⟨i.1 + 1, by omega⟩ ≤ w ⟨j.1, by omega⟩ :=
            hw_mono.monotone (Fin.mk_le_mk.mpr (Nat.succ_le_of_lt (Fin.lt_def.mp hij)))
          linarith only [(hξ_oo i).2, hle, (hξ_oo j).1]
        have hξ_C : ∀ i, ξ i ∈ C := fun i ↦
          hC_ord.out (hZ_sub (hw_mem _)) (hZ_sub (hw_mem _)) (Ioo_subset_Icc_self (hξ_oo i))
        let S₀ : Finset (Fin (Z.card - 1)) := Finset.univ.filter fun i ↦ G (ξ i) = 0
        let S₁ : Finset (Fin (Z.card - 1)) := Finset.univ.filter fun i ↦ deriv G (ξ i) = 0
        have hcov : Finset.univ ⊆ S₀ ∪ S₁ := fun i _ ↦ by
          rcases hξ_zero i with h | h
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        let Z₀ : Finset ℝ := S₀.image ξ
        let Z₁ : Finset ℝ := S₁.image ξ
        have hZ₀_sub : (↑Z₀ : Set ℝ) ⊆ C := fun x hx ↦ by
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
          exact hξ_C i
        have hZ₁_sub : (↑Z₁ : Set ℝ) ⊆ C := fun x hx ↦ by
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
          exact hξ_C i
        obtain ⟨a₀, b₀, -, hZ₀_oo, hsub₀⟩ := component_exists_Ioo_superset hC Z₀ hZ₀_sub
        have hT₀ :=
          ((hnw_tail.mono hsub₀).isCTSystemOn_of_convex isOpen_Ioo (convex_Ioo a₀ b₀)).isTSystemOn
        have hlt₀ : Z₀.card < 4 * m + 1 :=
          (Real.isTSystemOn_iff.mp hT₀) d hd0 Z₀ hZ₀_oo fun x hx ↦ by
            obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
            exact (Finset.mem_filter.mp hi).2
        obtain ⟨a₁, b₁, -, hZ₁_oo, hsub₁⟩ := component_exists_Ioo_superset hC Z₁ hZ₁_sub
        have hT₁ :=
          ((hnw_deriv.mono hsub₁).isCTSystemOn_of_convex isOpen_Ioo (convex_Ioo a₁ b₁)).isTSystemOn
        have hlt₁ : Z₁.card < 4 * m + 1 :=
          (Real.isTSystemOn_iff.mp hT₁) d hd0 Z₁ hZ₁_oo fun x hx ↦ by
            obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
            rw [← hG_deriv (ξ i) (hξ_C i)]
            exact (Finset.mem_filter.mp hi).2
        have hS₀_card : S₀.card = Z₀.card :=
          (Finset.card_image_of_injective S₀ hξ_mono.injective).symm
        have hS₁_card : S₁.card = Z₁.card :=
          (Finset.card_image_of_injective S₁ hξ_mono.injective).symm
        have hcard_bd : Z.card - 1 ≤ S₀.card + S₁.card := by
          calc Z.card - 1
              = (Finset.univ : Finset (Fin (Z.card - 1))).card := (Finset.card_fin _).symm
            _ ≤ (S₀ ∪ S₁).card := Finset.card_le_card hcov
            _ ≤ S₀.card + S₁.card := Finset.card_union_le S₀ S₁
        omega

end ParityObstructionPi

/-! ### 4. Remark 1 (`(p, q) = (3, 2)`, `θ₁ = 2π`) and Joint Non-Vacuity Witnesses -/

section Remark1AndNonvacuity

private lemma abel32_two_pi_zero_isolated {m : ℕ} (P₁ P₂ Q₁ Q₂ : TwoZoneTrigCoeffs)
    (hQ1_ag : Q₁.ZonesAgree m) (hQ2_ag : Q₂.ZonesAgree m)
    (hQ1_b0 : Q₁.bP 0 = 0) (hQ2_b0 : Q₂.bP 0 ≠ 0) {ε : ℝ} (hε0 : ε ≠ 0) :
    ODE.IsPiecewiseIsolatedLimitCycle (2 * π) (2 * π)
      (abelZonePlus m 3 2 P₁ P₂ Q₁ Q₂ ε)
      (abelZoneMinus m 3 2 P₁ P₂ Q₁ Q₂ ε) 0 := by
  let fP := abelZonePlus m 3 2 P₁ P₂ Q₁ Q₂ ε
  let fM := abelZoneMinus m 3 2 P₁ P₂ Q₁ Q₂ ε
  have hzero_orb : ODE.IsPiecewisePeriodicClosedOrbit (2 * π) (2 * π) fP fM (fun _ ↦ 0) := by
    rw [ODE.isPiecewisePeriodicClosedOrbit_iff, ODE.isPiecewiseScalarODESolOn_iff]
    refine ⟨⟨continuousOn_const, fun t _ ↦ ?_, fun t _ ↦ ?_⟩, rfl⟩
    · refine (hasDerivAt_const t (0 : ℝ)).hasDerivWithinAt.congr_deriv ?_
      simp [fP, abelZonePlus_apply]
    · refine (hasDerivAt_const t (0 : ℝ)).hasDerivWithinAt.congr_deriv ?_
      simp [fM, abelZoneMinus_apply]
  rw [ODE.isPiecewiseIsolatedLimitCycle_iff]
  refine ⟨⟨fun _ ↦ 0, hzero_orb, rfl⟩, ?_⟩
  let boundCoeff : TwoZoneTrigCoeffs → ℝ := fun c ↦
    ∑ k ∈ Finset.range (m + 1), (|c.aP k| + |c.bP k|)
  have htp_bd : ∀ c : TwoZoneTrigCoeffs, ∀ t : ℝ, |c.evalPlus m t| ≤ boundCoeff c := fun c t ↦ by
    rw [TwoZoneTrigCoeffs.evalPlus_apply, trigPoly_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    exact (abs_add_le _ _).trans (add_le_add
      (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _))
      (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)))
  let A : ℝ → ℝ := fun t ↦ sin t + ε * P₁.evalPlus m t + ε ^ 2 * P₂.evalPlus m t
  let B : ℝ → ℝ := fun t ↦ ε * Q₁.evalPlus m t + ε ^ 2 * Q₂.evalPlus m t
  let M_A : ℝ := 1 + |ε| * boundCoeff P₁ + ε ^ 2 * boundCoeff P₂
  let M_B : ℝ := |ε| * boundCoeff Q₁ + ε ^ 2 * boundCoeff Q₂
  have hM_A : 0 ≤ M_A := by
    have : 0 ≤ boundCoeff P₁ := Finset.sum_nonneg fun _ _ ↦ by positivity
    have : 0 ≤ boundCoeff P₂ := Finset.sum_nonneg fun _ _ ↦ by positivity
    positivity
  have hM_B : 0 ≤ M_B := by
    have : 0 ≤ boundCoeff Q₁ := Finset.sum_nonneg fun _ _ ↦ by positivity
    have : 0 ≤ boundCoeff Q₂ := Finset.sum_nonneg fun _ _ ↦ by positivity
    positivity
  have hA_bd : ∀ t : ℝ, |A t| ≤ M_A := fun t ↦ by
    calc |sin t + ε * P₁.evalPlus m t + ε ^ 2 * P₂.evalPlus m t|
        ≤ |sin t + ε * P₁.evalPlus m t| + |ε ^ 2 * P₂.evalPlus m t| := abs_add_le _ _
      _ ≤ (|sin t| + |ε * P₁.evalPlus m t|) + |ε ^ 2 * P₂.evalPlus m t| :=
          add_le_add (abs_add_le _ _) le_rfl
      _ = |sin t| + |ε| * |P₁.evalPlus m t| + ε ^ 2 * |P₂.evalPlus m t| := by
          rw [abs_mul, abs_mul, abs_sq]
      _ ≤ M_A := add_le_add (add_le_add (abs_sin_le_one t)
          (mul_le_mul_of_nonneg_left (htp_bd P₁ t) (abs_nonneg _)))
          (mul_le_mul_of_nonneg_left (htp_bd P₂ t) (sq_nonneg _))
  have hB_bd : ∀ t : ℝ, |B t| ≤ M_B := fun t ↦ by
    calc |ε * Q₁.evalPlus m t + ε ^ 2 * Q₂.evalPlus m t|
        ≤ |ε * Q₁.evalPlus m t| + |ε ^ 2 * Q₂.evalPlus m t| := abs_add_le _ _
      _ = |ε| * |Q₁.evalPlus m t| + ε ^ 2 * |Q₂.evalPlus m t| := by
          rw [abs_mul, abs_mul, abs_sq]
      _ ≤ M_B := add_le_add (mul_le_mul_of_nonneg_left (htp_bd Q₁ t) (abs_nonneg _))
          (mul_le_mul_of_nonneg_left (htp_bd Q₂ t) (sq_nonneg _))
  let K : ℝ := 3 * M_A + 2 * M_B + 1
  have hK0 : 0 ≤ K := by positivity
  have hlip : ∀ t u v : ℝ, |u| ≤ 1 → |v| ≤ 1 → |fP t u - fP t v| ≤ K * |u - v| := by
    intro t u v hu hv
    have hf_eq : ∀ z : ℝ, fP t z = A t * z ^ 3 + B t * z ^ 2 := fun z ↦ by
      simp [fP, A, B, abelZonePlus_apply]
    rw [hf_eq u, hf_eq v,
      show (A t * u ^ 3 + B t * u ^ 2) - (A t * v ^ 3 + B t * v ^ 2) =
        (A t * (u ^ 2 + u * v + v ^ 2) + B t * (u + v)) * (u - v) by ring,
      abs_mul]
    have h3 : |u ^ 2 + u * v + v ^ 2| ≤ 3 := by
      calc |u ^ 2 + u * v + v ^ 2| ≤ |u ^ 2 + u * v| + |v ^ 2| := abs_add_le _ _
        _ ≤ |u ^ 2| + |u * v| + |v ^ 2| := add_le_add (abs_add_le _ _) le_rfl
        _ = |u| ^ 2 + |u| * |v| + |v| ^ 2 := by rw [abs_pow, abs_mul, abs_pow]
        _ ≤ 1 ^ 2 + 1 * 1 + 1 ^ 2 := by nlinarith [abs_nonneg u, abs_nonneg v]
        _ = 3 := by norm_num
    have h2 : |u + v| ≤ 2 := by linarith [abs_add_le u v]
    have hcoeff : |A t * (u ^ 2 + u * v + v ^ 2) + B t * (u + v)| ≤ K := by
      calc |A t * (u ^ 2 + u * v + v ^ 2) + B t * (u + v)|
          ≤ |A t * (u ^ 2 + u * v + v ^ 2)| + |B t * (u + v)| := abs_add_le _ _
        _ = |A t| * |u ^ 2 + u * v + v ^ 2| + |B t| * |u + v| := by rw [abs_mul, abs_mul]
        _ ≤ M_A * 3 + M_B * 2 :=
            add_le_add (mul_le_mul (hA_bd t) h3 (abs_nonneg _) hM_A)
              (mul_le_mul (hB_bd t) h2 (abs_nonneg _) hM_B)
        _ ≤ K := by dsimp [K]; linarith
    exact mul_le_mul_of_nonneg_right hcoeff (abs_nonneg _)
  let c₀ : ℝ := 2 * π * ε ^ 2 * |Q₂.bP 0|
  have hc₀ : 0 < c₀ := by positivity
  let r₁ : ℝ := (1 / 4 : ℝ) * Real.exp (-K * (2 * π))
  let r₂ : ℝ := c₀ / (2 * (2 * π * M_A * Real.exp (K * (2 * π)) + 1))
  let r : ℝ := min r₁ r₂
  have hr₁ : 0 < r₁ := by positivity
  have hr₂ : 0 < r₂ := by positivity
  refine ⟨r, lt_min hr₁ hr₂, fun z₀ hz₀ ⟨z, hz_orb, hz0⟩ ↦ ?_⟩
  rw [ODE.isPiecewisePeriodicClosedOrbit_iff, ODE.isPiecewiseScalarODESolOn_iff] at hz_orb
  have hz_abs0 : |z₀| < r := abs_lt.mpr ⟨by linarith [hz₀.1], by linarith [hz₀.2]⟩
  have hr₁_le : r₁ ≤ 1 / 4 := by
    have : Real.exp (-K * (2 * π)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos])
    exact mul_le_of_le_one_right (by positivity) this
  have hS_empty : ∀ θ ∈ Icc 0 (2 * π), |z θ| < 1 / 2 := by
    let S : Set ℝ := {θ ∈ Icc 0 (2 * π) | 1 / 2 ≤ |z θ|}
    by_contra hnot
    push Not at hnot
    obtain ⟨θb, hθb_mem, hθb_ge⟩ := hnot
    have hdiff_cont : ContinuousOn (fun θ ↦ |z θ|) (Icc 0 (2 * π)) := hz_orb.1.1.abs
    have hS_cl : IsClosed S := by
      rw [← isSeqClosed_iff_isClosed]
      intro u t hu ht
      have htI : t ∈ Icc 0 (2 * π) := isClosed_Icc.isSeqClosed (fun n ↦ (hu n).1) ht
      exact ⟨htI, ge_of_tendsto ((hdiff_cont.continuousWithinAt htI).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u ht
          (Eventually.of_forall fun n ↦ (hu n).1)))
        (Eventually.of_forall fun n ↦ (hu n).2)⟩
    have hS_bdd : BddBelow S := ⟨0, fun _ h ↦ h.1.1⟩
    have hS_inf : sInf S ∈ S := hS_cl.csInf_mem ⟨θb, hθb_mem, hθb_ge⟩ hS_bdd
    let θs : ℝ := sInf S
    have hθs_0 : 0 < θs := lt_of_le_of_ne hS_inf.1.1 fun h0 ↦ by
      have h0' := hS_inf.2
      change 1 / 2 ≤ |z θs| at h0'
      rw [← h0, hz0] at h0'
      linarith [hz_abs0.le, min_le_left r₁ r₂, hr₁_le]
    have hbd_on : ∀ t ∈ Icc 0 θs, |z t| ≤ 1 / 2 := fun t ht ↦ by
      rcases eq_or_lt_of_le ht.2 with rfl | hlt
      · let u : ℕ → ℝ := fun n ↦ θs - θs / ((n : ℝ) + 2)
        have hu_mem : ∀ n : ℕ, u n ∈ Ioo 0 θs := fun n ↦ by
          have hn : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith only [Nat.cast_nonneg (α := ℝ) n]
          have hd1 : θs / ((n : ℝ) + 2) ≤ θs / 2 :=
            div_le_div_of_nonneg_left hθs_0.le (by positivity) hn
          have hd0 : 0 < θs / ((n : ℝ) + 2) := by positivity
          exact ⟨by dsimp only [u]; linarith only [hθs_0, hd1],
            by dsimp only [u]; linarith only [hd0]⟩
        have hu_tend : Tendsto u atTop (𝓝[Icc 0 (2 * π)] θs) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨?_, Eventually.of_forall fun n ↦
            ⟨(hu_mem n).1.le, (hu_mem n).2.le.trans hS_inf.1.2⟩⟩
          have hdiv : Tendsto (fun n : ℕ ↦ θs / ((n : ℝ) + 2)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          simpa only [u, sub_zero] using tendsto_const_nhds.sub hdiv
        have hfu : Tendsto (fun n : ℕ ↦ |z (u n)|) atTop (𝓝 |z θs|) :=
          (hdiff_cont.continuousWithinAt hS_inf.1).tendsto.comp hu_tend
        refine le_of_tendsto hfu (Eventually.of_forall fun n ↦ ?_)
        have hnotS : u n ∉ S := fun h ↦ absurd (csInf_le hS_bdd h) (not_le.mpr (hu_mem n).2)
        exact (not_le.mp fun h ↦ hnotS ⟨⟨(hu_mem n).1.le,
          (hu_mem n).2.le.trans hS_inf.1.2⟩, h⟩).le
      · have hnotS : t ∉ S := fun h ↦ absurd (csInf_le hS_bdd h) (not_le.mpr hlt)
        have ht_icc : t ∈ Icc 0 (2 * π) := ⟨ht.1, hlt.le.trans hS_inf.1.2⟩
        exact (not_le.mp fun h ↦ hnotS ⟨ht_icc, h⟩).le
    have hsub1 : Icc 0 θs ⊆ Icc 0 (2 * π) := Icc_subset_Icc_right hS_inf.1.2
    have hgr := TauCeti.norm_le_gronwallBound_of_norm_derivWithin_le
      (f := z) (f' := fun t ↦ fP t (z t))
      (a := 0) (b := θs) (t₀ := 0) (δ := |z₀|) (K := K) (ε := 0)
      ⟨le_rfl, hθs_0.le⟩
      (fun t ht ↦ (hz_orb.1.2.1 t (hsub1 ht)).mono hsub1)
      (by rw [Real.norm_eq_abs, hz0])
      (fun t ht ↦ by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, add_zero]
        have hf0 : fP t 0 = 0 := by simp [fP, abelZonePlus_apply]
        have hle := hbd_on t ht
        simpa [hf0, sub_zero] using hlip t (z t) 0 (by linarith) (by norm_num))
      θs ⟨hθs_0.le, le_rfl⟩
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos hθs_0, gronwallBound_ε0] at hgr
    have hlt_exp : Real.exp (K * θs) ≤ Real.exp (K * (2 * π)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hS_inf.1.2 hK0)
    have hprod : |z₀| * Real.exp (K * θs) ≤ r₁ * Real.exp (K * (2 * π)) :=
      mul_le_mul (hz_abs0.le.trans (min_le_left r₁ r₂)) hlt_exp (Real.exp_pos _).le hr₁.le
    have heq_r : r₁ * Real.exp (K * (2 * π)) = 1 / 4 := by
      dsimp only [r₁]
      rw [mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one]
    have hbad := hS_inf.2
    change 1 / 2 ≤ |z θs| at hbad
    linarith [hgr.trans (hprod.trans_eq heq_r)]
  have hz_gron : ∀ θ ∈ Icc 0 (2 * π), |z θ| ≤ |z₀| * Real.exp (K * (2 * π)) := fun θ hθ ↦ by
    have hgr := TauCeti.norm_le_gronwallBound_of_norm_derivWithin_le
      (f := z) (f' := fun t ↦ fP t (z t))
      (a := 0) (b := 2 * π) (t₀ := 0) (δ := |z₀|) (K := K) (ε := 0)
      ⟨le_rfl, by positivity⟩ hz_orb.1.2.1 (by rw [Real.norm_eq_abs, hz0])
      (fun t ht ↦ by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, add_zero]
        have hf0 : fP t 0 = 0 := by simp [fP, abelZonePlus_apply]
        have hlt := hS_empty t ht
        simpa [hf0, sub_zero] using hlip t (z t) 0 (by linarith) (by norm_num))
      θ hθ
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hθ.1, gronwallBound_ε0] at hgr
    exact hgr.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hθ.2 hK0)) (abs_nonneg _))
  by_contra hz0_ne
  have hz_ne : ∀ θ ∈ Icc 0 (2 * π), z θ ≠ 0 := fun θ hθ hzθ ↦ by
    have hgr := TauCeti.norm_le_gronwallBound_of_norm_derivWithin_le
      (f := z) (f' := fun t ↦ fP t (z t))
      (a := 0) (b := 2 * π) (t₀ := θ) (δ := 0) (K := K) (ε := 0)
      hθ hz_orb.1.2.1 (by rw [Real.norm_eq_abs, hzθ, abs_zero])
      (fun t ht ↦ by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, add_zero]
        have hf0 : fP t 0 = 0 := by simp [fP, abelZonePlus_apply]
        have hlt := hS_empty t ht
        simpa [hf0, sub_zero] using hlip t (z t) 0 (by linarith) (by norm_num))
      0 ⟨le_rfl, by positivity⟩
    rw [Real.norm_eq_abs, hz0, gronwallBound_ε0, zero_mul, abs_nonpos_iff] at hgr
    exact hz0_ne hgr
  let w : ℝ → ℝ := fun θ ↦ -(z θ)⁻¹
  have hw_cont : ContinuousOn w (Icc 0 (2 * π)) :=
    (hz_orb.1.1.inv₀ hz_ne).neg
  have hw_deriv : ∀ θ ∈ Ioo 0 (2 * π), HasDerivAt w (A θ * z θ + B θ) θ := fun θ hθ ↦ by
    have hθ_icc : θ ∈ Icc 0 (2 * π) := Ioo_subset_Icc_self hθ
    have hzd := (hz_orb.1.2.1 θ hθ_icc).hasDerivAt (Icc_mem_nhds hθ.1 hθ.2)
    have hne := hz_ne θ hθ_icc
    have hwd := (hzd.inv hne).neg
    refine hwd.congr_deriv ?_
    have hf_eq : abelZonePlus m 3 2 P₁ P₂ Q₁ Q₂ ε θ (z θ) = A θ * z θ ^ 3 + B θ * z θ ^ 2 := by
      simp [A, B, abelZonePlus_apply]
    rw [hf_eq]
    field_simp [hne]
  have hA_cont : Continuous A := by
    have hp1 : Continuous (P₁.evalPlus m) :=
      (contDiff_trigPoly m P₁.aP P₁.bP (n := 0)).continuous.congr
        fun θ ↦ (TwoZoneTrigCoeffs.evalPlus_apply m P₁ θ).symm
    have hp2 : Continuous (P₂.evalPlus m) :=
      (contDiff_trigPoly m P₂.aP P₂.bP (n := 0)).continuous.congr
        fun θ ↦ (TwoZoneTrigCoeffs.evalPlus_apply m P₂ θ).symm
    exact (continuous_sin.add (continuous_const.mul hp1)).add (continuous_const.mul hp2)
  have hB_cont : Continuous B := by
    have hq1 : Continuous (Q₁.evalPlus m) :=
      (contDiff_trigPoly m Q₁.aP Q₁.bP (n := 0)).continuous.congr
        fun θ ↦ (TwoZoneTrigCoeffs.evalPlus_apply m Q₁ θ).symm
    have hq2 : Continuous (Q₂.evalPlus m) :=
      (contDiff_trigPoly m Q₂.aP Q₂.bP (n := 0)).continuous.congr
        fun θ ↦ (TwoZoneTrigCoeffs.evalPlus_apply m Q₂ θ).symm
    exact (continuous_const.mul hq1).add (continuous_const.mul hq2)
  have hint_Az : IntervalIntegrable (fun θ ↦ A θ * z θ) volume 0 (2 * π) :=
    ((hA_cont.continuousOn.mul hz_orb.1.1).intervalIntegrable_of_Icc (by positivity))
  have hint_B : IntervalIntegrable B volume 0 (2 * π) :=
    hB_cont.intervalIntegrable 0 (2 * π)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by positivity) hw_cont hw_deriv
    (hint_Az.add hint_B)
  have hw_per : w (2 * π) - w 0 = 0 := by dsimp [w]; rw [hz_orb.2, sub_self]
  rw [hw_per, intervalIntegral.integral_add hint_Az hint_B] at hftc
  have hQ1_int : (∫ θ in (0 : ℝ)..(2 * π), Q₁.evalPlus m θ) = 0 := by
    have h1 := zoneMeanDrift_apply (2 * π) m Q₁
    rw [intervalIntegral.integral_same, add_zero] at h1
    rw [← h1, zoneMeanDrift_eq_two_pi_b0_of_zonesAgree hQ1_ag, hQ1_b0, mul_zero]
  have hQ2_int : (∫ θ in (0 : ℝ)..(2 * π), Q₂.evalPlus m θ) = 2 * π * Q₂.bP 0 := by
    have h1 := zoneMeanDrift_apply (2 * π) m Q₂
    rw [intervalIntegral.integral_same, add_zero] at h1
    rw [← h1, zoneMeanDrift_eq_two_pi_b0_of_zonesAgree hQ2_ag]
  have hB_int : (∫ θ in (0 : ℝ)..(2 * π), B θ) = 2 * π * ε ^ 2 * Q₂.bP 0 := by
    have hq1 : IntervalIntegrable (Q₁.evalPlus m) volume 0 (2 * π) :=
      ((contDiff_trigPoly m Q₁.aP Q₁.bP (n := 0)).continuous.congr
        fun θ ↦ (TwoZoneTrigCoeffs.evalPlus_apply m Q₁ θ).symm).intervalIntegrable 0 (2 * π)
    have hq2 : IntervalIntegrable (Q₂.evalPlus m) volume 0 (2 * π) :=
      ((contDiff_trigPoly m Q₂.aP Q₂.bP (n := 0)).continuous.congr
        fun θ ↦ (TwoZoneTrigCoeffs.evalPlus_apply m Q₂ θ).symm).intervalIntegrable 0 (2 * π)
    change (∫ θ in (0 : ℝ)..(2 * π), ε * Q₁.evalPlus m θ + ε ^ 2 * Q₂.evalPlus m θ) = _
    rw [intervalIntegral.integral_add (hq1.const_mul _) (hq2.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      hQ1_int, hQ2_int]
    ring
  have hAz_norm : |∫ θ in (0 : ℝ)..(2 * π), A θ * z θ| ≤
      2 * π * (M_A * (|z₀| * Real.exp (K * (2 * π)))) := by
    have hni := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 2 * π)
      (C := M_A * (|z₀| * Real.exp (K * (2 * π)))) fun θ hθ ↦ by
        rw [uIoc_of_le (by positivity)] at hθ
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hA_bd θ) (hz_gron θ ⟨hθ.1.le, hθ.2⟩) (abs_nonneg _) hM_A
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)] at hni
    exact hni.trans_eq (mul_comm _ _)
  have hAz_lt : |∫ θ in (0 : ℝ)..(2 * π), A θ * z θ| < c₀ / 2 := by
    have h1 : 2 * π * (M_A * (|z₀| * Real.exp (K * (2 * π)))) ≤
        (2 * π * M_A * Real.exp (K * (2 * π)) + 1) * |z₀| := by
      have hfac : 2 * π * (M_A * (|z₀| * Real.exp (K * (2 * π)))) =
          (2 * π * M_A * Real.exp (K * (2 * π))) * |z₀| := by ring
      rw [hfac]
      exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    have h2 : (2 * π * M_A * Real.exp (K * (2 * π)) + 1) * |z₀| <
        (2 * π * M_A * Real.exp (K * (2 * π)) + 1) * r₂ :=
      mul_lt_mul_of_pos_left (lt_of_lt_of_le hz_abs0 (min_le_right r₁ r₂)) (by positivity)
    have h3 : (2 * π * M_A * Real.exp (K * (2 * π)) + 1) * r₂ = c₀ / 2 := by
      dsimp only [r₂]
      have hpos : (2 * π * M_A * Real.exp (K * (2 * π)) + 1) ≠ 0 := by positivity
      field_simp [hpos]
    linarith [hAz_norm.trans (h1.trans h2.le)]
  have hsum0 : |∫ θ in (0 : ℝ)..(2 * π), B θ| = |∫ θ in (0 : ℝ)..(2 * π), A θ * z θ| := by
    rw [show (∫ θ in (0 : ℝ)..(2 * π), B θ) = -(∫ θ in (0 : ℝ)..(2 * π), A θ * z θ) by linarith,
      abs_neg]
  have hB_abs : |∫ θ in (0 : ℝ)..(2 * π), B θ| = c₀ := by
    rw [hB_int, abs_mul, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos Real.pi_pos, abs_sq]
  linarith

/-- **Remark 1** (`(p, q) = (3, 2)`, `θ₁ = 2π`, smooth classical Abel equation): at least
`4 * m - 1` pairwise distinct isolated periodic limit cycles (`4m - 2` nonzero cycles in
`abelAnnulus 3` plus the isolated trivial cycle `x ≡ 0`) coexist for all sufficiently small
`ε ≠ 0`. -/
theorem remark1_classical_abel_two_pi {m : ℕ} (hm : 1 ≤ m) :
    ∃ (P₁ P₂ Q₁ Q₂ : TwoZoneTrigCoeffs) (δ : ℝ) (x₀ : Fin (4 * m - 1) → ℝ → ℝ),
      P₁.ZonesAgree m ∧ P₂.ZonesAgree m ∧ Q₁.ZonesAgree m ∧ Q₂.ZonesAgree m ∧ 0 < δ ∧
      (∀ i, ContinuousAt (x₀ i) 0) ∧
      ∀ ε ∈ Ioo (-δ) δ, ε ≠ 0 →
        Pairwise (fun i j ↦ x₀ i ε ≠ x₀ j ε) ∧
        ∀ i,
          ODE.IsPiecewiseIsolatedLimitCycle (2 * π) (2 * π)
            (abelZonePlus m 3 2 P₁ P₂ Q₁ Q₂ ε)
            (abelZoneMinus m 3 2 P₁ P₂ Q₁ Q₂ ε) (x₀ i ε) ∧
          ∃ x : ℝ → ℝ, ODE.IsPiecewisePeriodicClosedOrbit (2 * π) (2 * π)
            (abelZonePlus m 3 2 P₁ P₂ Q₁ Q₂ ε)
            (abelZoneMinus m 3 2 P₁ P₂ Q₁ Q₂ ε) x ∧ x 0 = x₀ i ε := by
  have hval : ValidExponents 3 2 := by
    rw [validExponents_iff]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, fun k hk heq ↦ ?_⟩
    have h1 : (((2 : ℤ) : ℝ) - 1) / (((3 : ℤ) : ℝ) - 1) = 1 / 2 := by norm_num
    rw [h1] at heq
    have h2 : (1 : ℝ) = 2 * (k : ℝ) := by linarith
    have h2z : (1 : ℤ) = 2 * k := by exact_mod_cast h2
    omega
  have hp_odd : Odd (3 : ℤ) := ⟨1, by norm_num⟩
  obtain ⟨P₁, P₂, Q₁, Q₂, δ, y₀, hP1, hP2, hQ1, hQ2, hQ1_b0, hQ2_b0, hδ, hy0, hy⟩ :=
    theorem1_3_odd_two_pi hval hp_odd hm
  let x₀ : Fin (4 * m - 1) → ℝ → ℝ := fun i ↦
    if h : i.1 < 4 * m - 2 then y₀ ⟨i.1, h⟩ else fun _ ↦ 0
  refine ⟨P₁, P₂, Q₁, Q₂, δ, x₀, hP1, hP2, hQ1, hQ2, hδ, fun i ↦ ?_, fun ε hε hε0 ↦ ?_⟩
  · dsimp only [x₀]; split_ifs
    · exact (hy0 _).2
    · exact continuousAt_const
  · obtain ⟨hpair, hres⟩ := hy ε hε hε0
    refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · dsimp only [x₀]
      split_ifs with hi hj hj
      · exact hpair fun h ↦ hij (Fin.ext (by simpa using congrArg Fin.val h))
      · exact mem_abelAnnulus_ne_zero (hres ⟨i.1, hi⟩).1
      · exact (mem_abelAnnulus_ne_zero (hres ⟨j.1, hj⟩).1).symm
      · exfalso; apply hij; exact Fin.ext (by omega)
    · dsimp only [x₀]; split_ifs
      · exact ⟨(hres _).2.1, (hres _).2.2⟩
      · refine ⟨abel32_two_pi_zero_isolated P₁ P₂ Q₁ Q₂ hQ1 hQ2 hQ1_b0 hQ2_b0 hε0,
          fun _ ↦ 0, ?_, rfl⟩
        rw [ODE.isPiecewisePeriodicClosedOrbit_iff, ODE.isPiecewiseScalarODESolOn_iff]
        refine ⟨⟨continuousOn_const, fun t _ ↦ ?_, fun t _ ↦ ?_⟩, rfl⟩
        · exact (hasDerivAt_const t (0 : ℝ)).hasDerivWithinAt.congr_deriv
            (by simp [abelZonePlus_apply])
        · exact (hasDerivAt_const t (0 : ℝ)).hasDerivWithinAt.congr_deriv
            (by simp [abelZoneMinus_apply])

/-- Joint non-vacuity verification on the three concrete exponent pairs `(3, 2)` (`Odd p, Even q`),
`(2, 3)` (`Even p, Odd q`), and `(3, 5)` (`Odd p, Odd q`) for `m = 1` and `m = 2`. -/
theorem joint_nonvacuity_witnesses :
    ValidExponents 3 2 ∧ Odd (3 : ℤ) ∧ Odd ((2 : ℤ) - 3) ∧
      ValidExponents 2 3 ∧ Even (2 : ℤ) ∧
      ValidExponents 3 5 ∧ Odd (3 : ℤ) ∧ Even ((5 : ℤ) - 3) ∧
      (∀ θ₁ ∈ Ioo 0 π ∪ Ioo π (2 * π),
        ∃ (P₁ P₂ Q₁ Q₂ : TwoZoneTrigCoeffs) (δ : ℝ) (x₀ : Fin 8 → ℝ → ℝ), 0 < δ ∧
          ∀ ε ∈ Ioo (-δ) δ, ε ≠ 0 →
            Pairwise (fun i j : Fin 8 ↦ x₀ i ε ≠ x₀ j ε) ∧
            ∀ i : Fin 8, ODE.IsPiecewiseIsolatedLimitCycle θ₁ (2 * π)
              (abelZonePlus 1 3 2 P₁ P₂ Q₁ Q₂ ε) (abelZoneMinus 1 3 2 P₁ P₂ Q₁ Q₂ ε) (x₀ i ε)) ∧
      (∃ (P₁ P₂ Q₁ Q₂ : TwoZoneTrigCoeffs) (δ : ℝ) (x₀ : Fin 4 → ℝ → ℝ), 0 < δ ∧
        ∀ ε ∈ Ioo (-δ) δ, ε ≠ 0 →
          Pairwise (fun i j : Fin 4 ↦ x₀ i ε ≠ x₀ j ε) ∧
          ∀ i : Fin 4, ODE.IsPiecewiseIsolatedLimitCycle (2 * π) (2 * π)
            (abelZonePlus 2 2 3 P₁ P₂ Q₁ Q₂ ε) (abelZoneMinus 2 2 3 P₁ P₂ Q₁ Q₂ ε) (x₀ i ε)) ∧
      (∃ (P₁ P₂ Q₁ Q₂ : TwoZoneTrigCoeffs) (δ : ℝ) (x₀ : Fin 18 → ℝ → ℝ),
        AssumptionH 2 P₁ ∧ 0 < δ ∧
        ∀ ε ∈ Ioo (-δ) δ, ε ≠ 0 →
          Pairwise (fun i j : Fin 18 ↦ x₀ i ε ≠ x₀ j ε) ∧
          ∀ i : Fin 18, ODE.IsPiecewiseIsolatedLimitCycle π (2 * π)
            (abelZonePlus 2 3 5 P₁ P₂ Q₁ Q₂ ε) (abelZoneMinus 2 3 5 P₁ P₂ Q₁ Q₂ ε) (x₀ i ε)) ∧
      (∃ (P₁ P₂ Q₁ Q₂ : TwoZoneTrigCoeffs) (δ : ℝ) (x₀ : Fin 7 → ℝ → ℝ), 0 < δ ∧
        ∀ ε ∈ Ioo (-δ) δ, ε ≠ 0 →
          Pairwise (fun i j : Fin 7 ↦ x₀ i ε ≠ x₀ j ε) ∧
          ∀ i : Fin 7, ODE.IsPiecewiseIsolatedLimitCycle (2 * π) (2 * π)
            (abelZonePlus 2 3 2 P₁ P₂ Q₁ Q₂ ε) (abelZoneMinus 2 3 2 P₁ P₂ Q₁ Q₂ ε) (x₀ i ε)) := by
  have hv32 : ValidExponents 3 2 := by
    rw [validExponents_iff]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, fun k hk h ↦ ?_⟩
    have h1 : (((2 : ℤ) : ℝ) - 1) / (((3 : ℤ) : ℝ) - 1) = 1 / 2 := by norm_num
    rw [h1] at h
    have h2 : (1 : ℝ) = 2 * (k : ℝ) := by linarith
    have h2z : (1 : ℤ) = 2 * k := by exact_mod_cast h2
    omega
  have hv23 : ValidExponents 2 3 := validExponents_two_mul_sub_one (by norm_num) (by norm_num)
  have hv35 : ValidExponents 3 5 := validExponents_two_mul_sub_one (by norm_num) (by norm_num)
  have ho3 : Odd (3 : ℤ) := ⟨1, by norm_num⟩
  have ho_sub : Odd ((2 : ℤ) - 3) := ⟨-1, by norm_num⟩
  have he2 : Even (2 : ℤ) := ⟨1, by norm_num⟩
  have he_sub : Even ((5 : ℤ) - 3) := ⟨1, by norm_num⟩
  refine ⟨hv32, ho3, ho_sub, hv23, he2, hv35, ho3, he_sub, fun θ₁ hθ₁ ↦ ?_, ?_, ?_, ?_⟩
  · obtain ⟨P₁, P₂, Q₁, Q₂, δ, x₀, hδ, _, hx⟩ :=
      theorem1_3_odd_split hv32 ho3 hθ₁ (m := 1) le_rfl
    exact ⟨P₁, P₂, Q₁, Q₂, δ, x₀, hδ, fun ε hε hε0 ↦
      ⟨(hx ε hε hε0).1, fun i ↦ ((hx ε hε hε0).2 i).2.1⟩⟩
  · obtain ⟨P₁, P₂, Q₁, Q₂, δ, x₀, _, _, _, _, hδ, _, hx⟩ :=
      theorem1_3_even_two_pi hv23 he2 (m := 2) (by norm_num) (Or.inr rfl)
    exact ⟨P₁, P₂, Q₁, Q₂, δ, x₀, hδ, fun ε hε hε0 ↦
      ⟨(hx ε hε hε0).1, fun i ↦ ((hx ε hε hε0).2 i).2.1⟩⟩
  · obtain ⟨P₁, P₂, Q₁, Q₂, δ, x₀, hH, hδ, _, hx⟩ :=
      theorem1_3_odd_even_sub_pi hv35 ho3 he_sub (m := 2) (by norm_num)
    exact ⟨P₁, P₂, Q₁, Q₂, δ, x₀, hH, hδ, fun ε hε hε0 ↦
      ⟨(hx ε hε hε0).1, fun i ↦ ((hx ε hε hε0).2 i).2.1⟩⟩
  · obtain ⟨P₁, P₂, Q₁, Q₂, δ, x₀, _, _, _, _, hδ, _, hx⟩ :=
      remark1_classical_abel_two_pi (m := 2) (by norm_num)
    exact ⟨P₁, P₂, Q₁, Q₂, δ, x₀, hδ, fun ε hε hε0 ↦
      ⟨(hx ε hε hε0).1, fun i ↦ ((hx ε hε hε0).2 i).1⟩⟩

end Remark1AndNonvacuity

end Papers.arxiv_2603_25149
