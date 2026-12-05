module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Chuanrui Jiang and Andrew Clark, "Verification Framework for the Union of Control Barrier
Functions", arXiv:2606.07892, https://arxiv.org/abs/2606.07892. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2606_07892.SwitchingStrategyI

import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Switching Strategy II, Strategy Comparison, and Planar Witnesses

This module formalizes Switching Strategy II (`\label{sec:switching_policy_ii}`, lines 78–112 of
`CBF_Union_Conditions.tex`) and the
horizontal-drift circle-plus-halfplane separation benchmark from Section VI-B
(`\label{sec:experiments}`, line 103 of `experiments.tex`) of Jiang and Clark,
*"Verification Framework for the Union of Control Barrier Functions"* (`arXiv:2606.07892v1`).

## Main declarations

* `SatisfiesC2`, `IsStrategyIISwitchValid`, `FollowsStrategyII`,
  `FollowsStrategyII.le_of_mem_jumpTimes`, `strategyII_dwell_time_ge`,
  `strategyII_satisfies_p1_1_of_admissible`, `strategyII_satisfies_p1_1`,
  `strategyII_satisfies_p1_2_and_forwardInvariant`, `thm_union_cbf_switching2`,
  `thm_union_cbf_switching2_mvPolynomial`
* `satisfiesC1_of_satisfiesC2`, `SatisfiesC2.isLinearCBF`,
  `exists_satisfiesC1_not_satisfiesC2_drift_circle_halfplane`,
  `exists_planar_strategyI_witness`, `exists_planar_strategyII_witness`

## Source correspondence

* `\label{sec:switching_policy_ii}` and `\label{thm:union-CBF-switching 2}`
  (`CBF_Union_Conditions.tex`, lines 78–110): `SatisfiesC2`, `IsStrategyIISwitchValid`,
  `FollowsStrategyII`, `strategyII_dwell_time_ge`, `strategyII_satisfies_p1_1`,
  `strategyII_satisfies_p1_2_and_forwardInvariant`, `thm_union_cbf_switching2`,
  `thm_union_cbf_switching2_mvPolynomial`.
* Section IV-B Remark (`CBF_Union_Conditions.tex`, line 112) and Section VI-B separation example
  (`experiments.tex`, line 103): `satisfiesC1_of_satisfiesC2`,
  `exists_satisfiesC1_not_satisfiesC2_drift_circle_halfplane`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Matrix Metric Set
open scoped NNReal Topology BigOperators

namespace Papers.arxiv_2606_07892

/-! ## 3. Switching Strategy II: Unconditional P1-1, P1-2, and Forward Invariance -/

section StrategyII

/-- **Union-CBF Condition C2 (`C2-1`)**: for every barrier index `p : Fin N_h` and every state
`x ∈ cbfSuperlevelSet (h p)`, there exists an interior control input
`u ∈ interior (polyhedralControlSet A c)` satisfying
`ε_cbf ≤ L_f h_p(x) + L_G h_p(x) ⬝ᵥ u + κ * h p x`. -/
def SatisfiesC2 {m n_x n_u N_h : ℕ}
    (f : (Fin n_x → ℝ) → (Fin n_x → ℝ)) (G : (Fin n_x → ℝ) → Matrix (Fin n_x) (Fin n_u) ℝ)
    (A : Matrix (Fin m) (Fin n_u) ℝ) (c : Fin m → ℝ)
    (h : Fin N_h → (Fin n_x → ℝ) → ℝ) (κ ε_cbf : ℝ) : Prop :=
  ∀ p : Fin N_h, ∀ x ∈ cbfSuperlevelSet (h p), ∃ u ∈ interior (polyhedralControlSet A c),
    ε_cbf ≤ lieDerivDrift f (h p) x + lieDerivControl G (h p) x ⬝ᵥ u + κ * h p x

theorem satisfiesC2_def {m n_x n_u N_h : ℕ}
    (f : (Fin n_x → ℝ) → (Fin n_x → ℝ)) (G : (Fin n_x → ℝ) → Matrix (Fin n_x) (Fin n_u) ℝ)
    (A : Matrix (Fin m) (Fin n_u) ℝ) (c : Fin m → ℝ)
    (h : Fin N_h → (Fin n_x → ℝ) → ℝ) (κ ε_cbf : ℝ) :
    SatisfiesC2 f G A c h κ ε_cbf =
      (∀ p : Fin N_h, ∀ x ∈ cbfSuperlevelSet (h p), ∃ u ∈ interior (polyhedralControlSet A c),
        ε_cbf ≤ lieDerivDrift f (h p) x + lieDerivControl G (h p) x ⬝ᵥ u + κ * h p x) := rfl

@[simp, grind =]
theorem satisfiesC2_iff {m n_x n_u N_h : ℕ}
    {f : (Fin n_x → ℝ) → (Fin n_x → ℝ)} {G : (Fin n_x → ℝ) → Matrix (Fin n_x) (Fin n_u) ℝ}
    {A : Matrix (Fin m) (Fin n_u) ℝ} {c : Fin m → ℝ}
    {h : Fin N_h → (Fin n_x → ℝ) → ℝ} {κ ε_cbf : ℝ} :
    SatisfiesC2 f G A c h κ ε_cbf ↔
      ∀ p : Fin N_h, ∀ x ∈ cbfSuperlevelSet (h p), ∃ u ∈ interior (polyhedralControlSet A c),
        ε_cbf ≤ lieDerivDrift f (h p) x + lieDerivControl G (h p) x ⬝ᵥ u + κ * h p x :=
  Iff.rfl

/-- Pointwise switching condition for Switching Strategy II at state `z` from outgoing mode `p` to
incoming mode `p'`: `h p z ≤ η_l ∧ η_h ≤ h p' z`. -/
def IsStrategyIISwitchValid {n_x N_h : ℕ}
    (h : Fin N_h → (Fin n_x → ℝ) → ℝ) (η_l η_h : ℝ)
    (p p' : Fin N_h) (z : Fin n_x → ℝ) : Prop :=
  h p z ≤ η_l ∧ η_h ≤ h p' z

theorem isStrategyIISwitchValid_def {n_x N_h : ℕ}
    (h : Fin N_h → (Fin n_x → ℝ) → ℝ) (η_l η_h : ℝ)
    (p p' : Fin N_h) (z : Fin n_x → ℝ) :
    IsStrategyIISwitchValid h η_l η_h p p' z = (h p z ≤ η_l ∧ η_h ≤ h p' z) := rfl

@[simp, grind =]
theorem isStrategyIISwitchValid_iff {n_x N_h : ℕ}
    {h : Fin N_h → (Fin n_x → ℝ) → ℝ} {η_l η_h : ℝ}
    {p p' : Fin N_h} {z : Fin n_x → ℝ} :
    IsStrategyIISwitchValid h η_l η_h p p' z ↔ h p z ≤ η_l ∧ η_h ≤ h p' z := Iff.rfl

/-- **Switching Strategy II (`FollowsStrategyII`)**: `σ` is right-continuous on `[0, ∞)`, starts
with `0 ≤ h (σ 0) (x 0)`, remains constant equal to `σ 0` across `[0, τ)`, and satisfies
`IsStrategyIISwitchValid h η_l η_h p p' (x t)` at every mode switch `IsModeSwitch σ t p p'`. -/
def FollowsStrategyII {n_x N_h : ℕ}
    (h : Fin N_h → (Fin n_x → ℝ) → ℝ) (η_l η_h τ : ℝ)
    (σ : ℝ → Fin N_h) (x : ℝ → Fin n_x → ℝ) : Prop :=
  (∀ t ≥ (0 : ℝ), ContinuousWithinAt σ (Ici t) t) ∧
    0 ≤ h (σ 0) (x 0) ∧
    (∀ t ∈ Ico 0 τ, σ t = σ 0) ∧
    ∀ t p p', IsModeSwitch σ t p p' →
      IsStrategyIISwitchValid h η_l η_h p p' (x t)

theorem followsStrategyII_def {n_x N_h : ℕ}
    (h : Fin N_h → (Fin n_x → ℝ) → ℝ) (η_l η_h τ : ℝ)
    (σ : ℝ → Fin N_h) (x : ℝ → Fin n_x → ℝ) :
    FollowsStrategyII h η_l η_h τ σ x =
      ((∀ t ≥ (0 : ℝ), ContinuousWithinAt σ (Ici t) t) ∧
        0 ≤ h (σ 0) (x 0) ∧
        (∀ t ∈ Ico 0 τ, σ t = σ 0) ∧
        ∀ t p p', IsModeSwitch σ t p p' →
          IsStrategyIISwitchValid h η_l η_h p p' (x t)) := rfl

@[simp, grind =]
theorem followsStrategyII_iff {n_x N_h : ℕ}
    {h : Fin N_h → (Fin n_x → ℝ) → ℝ} {η_l η_h τ : ℝ}
    {σ : ℝ → Fin N_h} {x : ℝ → Fin n_x → ℝ} :
    FollowsStrategyII h η_l η_h τ σ x ↔
      (∀ t ≥ (0 : ℝ), ContinuousWithinAt σ (Ici t) t) ∧
        0 ≤ h (σ 0) (x 0) ∧
        (∀ t ∈ Ico 0 τ, σ t = σ 0) ∧
        ∀ t p p', IsModeSwitch σ t p p' →
          IsStrategyIISwitchValid h η_l η_h p p' (x t) := Iff.rfl

/-- Under `FollowsStrategyII`, no jump time occurs strictly before `τ`: `∀ t ∈ jumpTimes σ, τ ≤ t`.
-/
theorem FollowsStrategyII.le_of_mem_jumpTimes {n_x N_h : ℕ}
    {h : Fin N_h → (Fin n_x → ℝ) → ℝ} {η_l η_h τ : ℝ}
    {σ : ℝ → Fin N_h} {x : ℝ → Fin n_x → ℝ}
    (hstrat : FollowsStrategyII h η_l η_h τ σ x) {t : ℝ} (ht : t ∈ jumpTimes σ) :
    τ ≤ t := by
  by_contra hlt; push Not at hlt
  have ht_pos : 0 < t := (mem_jumpTimes_iff.mp ht).1
  exact (notMem_jumpTimes_iff_of_pos ht_pos).mpr ⟨t, ht_pos, fun s hs ↦ by
    rw [hstrat.2.2.1 s ⟨by linarith [hs.1], hs.2.trans hlt⟩,
      hstrat.2.2.1 t ⟨ht_pos.le, hlt⟩]⟩ ht

private lemma continuousOn_margin_along {n_x n_u : ℕ}
    {f : (Fin n_x → ℝ) → (Fin n_x → ℝ)} {G : (Fin n_x → ℝ) → Matrix (Fin n_x) (Fin n_u) ℝ}
    {h : (Fin n_x → ℝ) → ℝ} {κ a b : ℝ} {R : Set (Fin n_x → ℝ)} {x : ℝ → Fin n_x → ℝ}
    (hh : ContDiff ℝ 1 h) (hf : ContinuousOn f R)
    (hG : ∀ j : Fin n_u, ContinuousOn (fun z i ↦ G z i j) R)
    (hx_cont : ContinuousOn x (Icc a b)) (hxR : MapsTo x (Icc a b) R)
    (u₀ : Fin n_u → ℝ) :
    ContinuousOn (fun t ↦ strategyIMargin f G h κ (x t) u₀) (Icc a b) := by
  have hdf : ContinuousOn (fun t ↦ fderiv ℝ h (x t)) (Icc a b) :=
    (hh.continuous_fderiv one_ne_zero).comp_continuousOn hx_cont
  have hctrl : ContinuousOn (fun t ↦ lieDerivControl G h (x t) ⬝ᵥ u₀) (Icc a b) := by
    change ContinuousOn (fun t ↦ ∑ j : Fin n_u, lieDerivControl G h (x t) j * u₀ j) (Icc a b)
    exact continuousOn_finsetSum Finset.univ fun j _ ↦
      (hdf.clm_apply ((hG j).comp hx_cont hxR)).mul continuousOn_const
  exact ((hdf.clm_apply (hf.comp hx_cont hxR)).add hctrl).add
    (continuousOn_const.mul (hh.continuous.comp_continuousOn hx_cont))

private lemma nonneg_on_Icc_of_satisfiesC2 {m n_x n_u N_h : ℕ}
    {f : (Fin n_x → ℝ) → (Fin n_x → ℝ)} {G : (Fin n_x → ℝ) → Matrix (Fin n_x) (Fin n_u) ℝ}
    {H : (Fin n_x → ℝ) → Matrix (Fin n_u) (Fin n_u) ℝ} {cObj : (Fin n_x → ℝ) → (Fin n_u → ℝ)}
    {A : Matrix (Fin m) (Fin n_u) ℝ} {c : Fin m → ℝ}
    {h : Fin N_h → (Fin n_x → ℝ) → ℝ} {κ ε_cbf a b : ℝ} {p : Fin N_h}
    {R : Set (Fin n_x → ℝ)} {x : ℝ → Fin n_x → ℝ}
    (hε : 0 < ε_cbf) (hh : ContDiff ℝ 1 (h p))
    (hf : ContinuousOn f R) (hG : ∀ j : Fin n_u, ContinuousOn (fun z i ↦ G z i j) R)
    (hc2 : SatisfiesC2 f G A c h κ ε_cbf)
    (hx_cont : ContinuousOn x (Icc a b)) (hxR : MapsTo x (Icc a b) R)
    (hH : ∀ t ∈ Ioo a b, (H (x t)).PosDef)
    (hx_deriv : ∀ t ∈ Ioo a b,
      HasDerivAt x (controlAffineRHS f G (x t) (cbfQPController f G H cObj A c (h p) κ (x t))) t)
    (h0 : 0 ≤ h p (x a)) :
    ∀ t ∈ Icc a b, 0 ≤ h p (x t) := by
  intro t₁ ht₁
  by_contra hlt₁; push Not at hlt₁
  let S : Set ℝ := {t ∈ Icc a b | h p (x t) < 0}
  have hS_ne : S.Nonempty := ⟨t₁, ht₁, hlt₁⟩
  have hS_bdd : BddBelow S := ⟨a, fun _ ht ↦ ht.1.1⟩
  let sStar : ℝ := sInf S
  have ha_le : a ≤ sStar := le_csInf hS_ne fun _ ht ↦ ht.1.1
  have hs_le_b : sStar ≤ b := (csInf_le hS_bdd ⟨ht₁, hlt₁⟩).trans ht₁.2
  have hs_mem : sStar ∈ Icc a b := ⟨ha_le, hs_le_b⟩
  have hbefore : ∀ t ∈ Ico a sStar, 0 ≤ h p (x t) := fun t ht ↦ by
    by_contra hneg; push Not at hneg
    linarith [csInf_le hS_bdd ⟨⟨ht.1, ht.2.le.trans hs_le_b⟩, hneg⟩, ht.2]
  have hs_nonneg : 0 ≤ h p (x sStar) := by
    rcases eq_or_lt_of_le ha_le with ha_eq | ha_lt
    · rw [← ha_eq]; exact h0
    · by_contra hneg; push Not at hneg
      obtain ⟨δ₀, hδ₀, hball₀⟩ := Metric.continuousWithinAt_iff.mp
        ((hh.continuous.comp_continuousOn hx_cont) sStar hs_mem) (-(h p (x sStar)) / 2)
        (by linarith)
      let t₀ : ℝ := max a (sStar - δ₀ / 2)
      have ht₀_lt : t₀ < sStar := max_lt ha_lt (by linarith)
      have ht₀_dist : dist t₀ sStar < δ₀ := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht₀_lt)]
        linarith [le_max_right a (sStar - δ₀ / 2)]
      have hdist_val := hball₀ ⟨le_max_left _ _, ht₀_lt.le.trans hs_le_b⟩ ht₀_dist
      rw [Real.dist_eq] at hdist_val
      change |h p (x t₀) - h p (x sStar)| < -h p (x sStar) / 2 at hdist_val
      exact not_lt_of_ge (hbefore t₀ ⟨le_max_left _ _, ht₀_lt⟩)
        (by linarith [(abs_lt.mp hdist_val).2])
  have hs_lt_b : sStar < b := lt_of_le_of_ne hs_le_b fun h_eq_b ↦ by
    obtain ⟨t₀, ht₀_Icc, ht₀_neg⟩ := hS_ne
    have ht₀_ne : t₀ ≠ sStar := fun heq ↦ not_lt_of_ge hs_nonneg (heq ▸ ht₀_neg)
    exact not_lt_of_ge (hbefore t₀ ⟨ht₀_Icc.1, lt_of_le_of_ne (h_eq_b ▸ ht₀_Icc.2) ht₀_ne⟩)
      ht₀_neg
  obtain ⟨u₀, hu₀_int, hu₀_ge⟩ := hc2 p (x sStar) (mem_cbfSuperlevelSet_iff.mpr hs_nonneg)
  have hφ_cont := continuousOn_margin_along (κ := κ) hh hf hG hx_cont hxR u₀ sStar hs_mem
  obtain ⟨δ₁, hδ₁, hball⟩ := Metric.continuousWithinAt_iff.mp hφ_cont
    (strategyIMargin f G (h p) κ (x sStar) u₀ / 2) (half_pos (hε.trans_le hu₀_ge))
  let δ : ℝ := min (δ₁ / 2) (b - sStar)
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₁) (sub_pos.mpr hs_lt_b)
  have hsδ_le : sStar + δ ≤ b := by linarith [min_le_right (δ₁ / 2) (b - sStar)]
  have hcbf_sub : ∀ t ∈ Ioo sStar (sStar + δ),
      -κ * h p (x t) ≤ lieDerivDrift f (h p) (x t) +
        lieDerivControl G (h p) (x t) ⬝ᵥ cbfQPController f G H cObj A c (h p) κ (x t) := by
    intro t ht
    have ht_Ioo : t ∈ Ioo a b := ⟨ha_le.trans_lt ht.1, ht.2.trans_le hsδ_le⟩
    have ht_dist : dist t sStar < δ₁ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht.1)]
      linarith [ht.2, min_le_left (δ₁ / 2) (b - sStar)]
    have hdist_φ := hball ⟨ht_Ioo.1.le, ht_Ioo.2.le⟩ ht_dist
    rw [Real.dist_eq] at hdist_φ
    have hpos_t : 0 < strategyIMargin f G (h p) κ (x t) u₀ := by
      rw [← strategyIMargin_apply] at hu₀_ge
      linarith [(abs_lt.mp hdist_φ).1, hε.trans_le hu₀_ge]
    have hu₀_feas : IsCBFQPFeasible f G A c (h p) κ (x t) u₀ :=
      isCBFQPFeasible_iff.mpr ⟨interior_subset hu₀_int, by
        rw [strategyIMargin_apply] at hpos_t; linarith⟩
    exact (isCBFQPFeasible_iff.mp
      (cbfQPController_spec (H := H) (cObj := cObj) (hH t ht_Ioo) ⟨u₀, hu₀_feas⟩).feasible).2
  have hnonneg_after : ∀ t ∈ Icc sStar (sStar + δ), 0 ≤ h p (x t) :=
    fun t ht ↦ mem_cbfSuperlevelSet_iff.mp <|
      mem_cbfSuperlevelSet_on_Icc_of_cbf_constraint hh (hx_cont.mono (Icc_subset_Icc ha_le hsδ_le))
        (fun s hs ↦ hx_deriv s ⟨ha_le.trans_lt hs.1, hs.2.trans_le hsδ_le⟩)
        hs_nonneg hcbf_sub t ht
  have hlb : sStar + δ ≤ sStar := le_csInf hS_ne fun t ht ↦ by
    by_contra hlt_δ; push Not at hlt_δ
    exact not_lt_of_ge (hnonneg_after t ⟨csInf_le hS_bdd ht, hlt_δ.le⟩) ht.2
  linarith

/-- **Quantitative inter-switch spatial and dwell-time lower bounds for Strategy II**: if `σ`
entered mode `p` at `t₁` with `η_h ≤ h p (x t₁)`, exits mode `p` at `t₂ ≥ t₁` with
`h p (x t₂) ≤ η_l`, `x t₁, x t₂ ∈ R`, `h p` is `L_h`-Lipschitz on `R` (`0 < L_h`), and `x` has
velocity bounded by `D > 0` on `(t₁, t₂)`, then `(η_h - η_l) / L_h ≤ ‖x t₂ - x t₁‖` and
`(η_h - η_l) / (D * L_h) ≤ t₂ - t₁`. -/
theorem strategyII_dwell_time_ge {n_x N_h : ℕ}
    {h : Fin N_h → (Fin n_x → ℝ) → ℝ} {η_l η_h D : ℝ} {L_h : ℝ≥0}
    {R : Set (Fin n_x → ℝ)} {x : ℝ → Fin n_x → ℝ} {p : Fin N_h} {t₁ t₂ : ℝ}
    (ht : t₁ ≤ t₂) (hL : 0 < (L_h : ℝ)) (hD : 0 < D)
    (hLip : LipschitzOnWith L_h (h p) R) (hx₁ : x t₁ ∈ R) (hx₂ : x t₂ ∈ R)
    (hx_cont : ContinuousOn x (Icc t₁ t₂))
    (hx_deriv : ∀ t ∈ Ioo t₁ t₂, ∃ v, HasDerivAt x v t ∧ ‖v‖ ≤ D)
    (h_in : η_h ≤ h p (x t₁)) (h_out : h p (x t₂) ≤ η_l) :
    (η_h - η_l) / (L_h : ℝ) ≤ ‖x t₂ - x t₁‖ ∧
      (η_h - η_l) / (D * (L_h : ℝ)) ≤ t₂ - t₁ := by
  have hdist : (η_h - η_l) / (L_h : ℝ) ≤ ‖x t₂ - x t₁‖ :=
    div_le_norm_sub_of_lipschitzOnWith hLip hL hx₁ hx₂ h_in h_out
  have hdwell : ((η_h - η_l) / (L_h : ℝ)) / D ≤ t₂ - t₁ :=
    dwell_time_ge_of_norm_sub_ge ∅ ht hD hx_cont (fun t ht_mem ↦ hx_deriv t ht_mem.1) hdist
  rw [div_div, mul_comm (L_h : ℝ) D] at hdwell
  exact ⟨hdist, hdwell⟩

/-- **Condition P1-1 under Switching Strategy II (general admissible-control form)**: for
`η_l < η_h`, compact `R` and `polyhedralControlSet A c`, continuous `f` and `G` on `R`, and `C^1`
barriers `h p`, any continuous trajectory `x` in `R` driven away from `jumpTimes σ` by admissible
controls `u t ∈ polyhedralControlSet A c` whose switching signal `σ` follows `FollowsStrategyII`
satisfies `IsRightContinuousPiecewiseConstFiniteSwitches σ`. -/
theorem strategyII_satisfies_p1_1_of_admissible {m n_x n_u N_h : ℕ}
    {f : (Fin n_x → ℝ) → (Fin n_x → ℝ)} {G : (Fin n_x → ℝ) → Matrix (Fin n_x) (Fin n_u) ℝ}
    {A : Matrix (Fin m) (Fin n_u) ℝ} {c : Fin m → ℝ}
    {h : Fin N_h → (Fin n_x → ℝ) → ℝ} {η_l η_h τ : ℝ}
    {R : Set (Fin n_x → ℝ)} {σ : ℝ → Fin N_h} {x : ℝ → Fin n_x → ℝ}
    (hη : η_l < η_h) (hR : IsCompact R) (hU : IsCompact (polyhedralControlSet A c))
    (hf : ContinuousOn f R) (hG : ∀ j : Fin n_u, ContinuousOn (fun z i ↦ G z i j) R)
    (hh : ∀ p, ContDiff ℝ 1 (h p))
    (hx_cont : ContinuousOn x (Ici 0)) (hxR : ∀ t ≥ (0 : ℝ), x t ∈ R)
    (hdyn : ∃ u : ℝ → Fin n_u → ℝ, ∀ t > (0 : ℝ), t ∉ jumpTimes σ →
      u t ∈ polyhedralControlSet A c ∧ HasDerivAt x (controlAffineRHS f G (x t) (u t)) t)
    (hstrat : FollowsStrategyII h η_l η_h τ σ x) :
    IsRightContinuousPiecewiseConstFiniteSwitches σ := by
  obtain ⟨L_h, hL_pos, hLip⟩ := exists_family_lipschitzOnWith_of_contDiff hR hh
  obtain ⟨D, hD_pos, hvel⟩ := exists_velocity_bound_on_compact hR hU hf hG
  refine p1_1_of_admissible_dwell hη hL_pos hD_pos hstrat.1 hxR hvel hdyn ?_
  intro t₁ t₂ ht₁ ht₁₂ ⟨p₀, hsw₁⟩ hconst hne₂ hderiv
  exact (strategyII_dwell_time_ge ht₁₂.le hL_pos hD_pos (hLip (σ t₁))
    (hxR t₁ ht₁.le) (hxR t₂ (ht₁.trans ht₁₂).le)
    (hx_cont.mono fun s hs ↦ ht₁.le.trans hs.1) hderiv
    (hstrat.2.2.2 t₁ p₀ (σ t₁) hsw₁).2
    (hstrat.2.2.2 t₂ (σ t₁) (σ t₂) (isModeSwitch_of_const_Ico ht₁.le ht₁₂ hconst hne₂)).1).2

/-- **Condition P1-1 under Switching Strategy II (closed-loop CBF-QP form)**: under `0 < η_l`,
`η_l < η_h`, `0 < ε_cbf`, `SatisfiesC2`, compact `R` and `polyhedralControlSet A c`, continuous `f`
and `G` on `R`, `C^1` barriers `h p`, and positive-definite `H (x t)`, any switched closed-loop
trajectory `x` in `R` following `FollowsStrategyII` satisfies
`IsRightContinuousPiecewiseConstFiniteSwitches σ`. -/
theorem strategyII_satisfies_p1_1 {m n_x n_u N_h : ℕ}
    {f : (Fin n_x → ℝ) → (Fin n_x → ℝ)} {G : (Fin n_x → ℝ) → Matrix (Fin n_x) (Fin n_u) ℝ}
    {H : (Fin n_x → ℝ) → Matrix (Fin n_u) (Fin n_u) ℝ} {cObj : (Fin n_x → ℝ) → (Fin n_u → ℝ)}
    {A : Matrix (Fin m) (Fin n_u) ℝ} {c : Fin m → ℝ}
    {h : Fin N_h → (Fin n_x → ℝ) → ℝ} {κ ε_cbf η_l η_h τ : ℝ}
    {R : Set (Fin n_x → ℝ)} {σ : ℝ → Fin N_h} {x : ℝ → Fin n_x → ℝ}
    (hη_l : 0 < η_l) (hη : η_l < η_h) (hε : 0 < ε_cbf)
    (hR : IsCompact R) (hU : IsCompact (polyhedralControlSet A c))
    (hf : ContinuousOn f R) (hG : ∀ j : Fin n_u, ContinuousOn (fun z i ↦ G z i j) R)
    (hh : ∀ p, ContDiff ℝ 1 (h p)) (hH : ∀ t ≥ (0 : ℝ), (H (x t)).PosDef)
    (hxR : ∀ t ≥ (0 : ℝ), x t ∈ R)
    (hc2 : SatisfiesC2 f G A c h κ ε_cbf)
    (hstrat : FollowsStrategyII h η_l η_h τ σ x)
    (hsol : IsSwitchedClosedLoopSol f G H cObj A c h κ σ x) :
    IsRightContinuousPiecewiseConstFiniteSwitches σ := by
  obtain ⟨L_h, hL_pos, hLip⟩ := exists_family_lipschitzOnWith_of_contDiff hR hh
  obtain ⟨D, hD_pos, hvel⟩ := exists_velocity_bound_on_compact hR hU hf hG
  refine isRightContinuousPiecewiseConstFiniteSwitches_of_dwell
    (div_pos (sub_pos.mpr hη) (mul_pos hD_pos hL_pos)) hstrat.1 ?_
  intro t₁ t₂ ht₁ ht₁₂ ⟨p₀, hsw₁⟩ hconst hne₂
  have h_in : η_h ≤ h (σ t₁) (x t₁) := (hstrat.2.2.2 t₁ p₀ (σ t₁) hsw₁).2
  have h_out : h (σ t₁) (x t₂) ≤ η_l :=
    (hstrat.2.2.2 t₂ (σ t₁) (σ t₂) (isModeSwitch_of_const_Ico ht₁.le ht₁₂ hconst hne₂)).1
  have hnonneg : ∀ t ∈ Icc t₁ t₂, 0 ≤ h (σ t₁) (x t) :=
    nonneg_on_Icc_of_satisfiesC2 hε (hh (σ t₁)) hf hG hc2
      (hsol.continuousOn.mono fun s hs ↦ ht₁.le.trans hs.1)
      (fun s hs ↦ hxR s (ht₁.le.trans hs.1)) (fun s hs ↦ hH s (ht₁.le.trans hs.1.le))
      (fun s hs ↦ hsol.hasDerivAt_on_const_Ico ht₁.le hconst hs) ((hη_l.trans hη).le.trans h_in)
  have hderiv : ∀ t ∈ Ioo t₁ t₂, ∃ v, HasDerivAt x v t ∧ ‖v‖ ≤ D := fun t ht ↦ by
    have ht_nonneg : 0 ≤ t := ht₁.le.trans ht.1.le
    obtain ⟨u_s, hu_int, hmargin⟩ :=
      hc2 (σ t₁) (x t) (mem_cbfSuperlevelSet_iff.mpr (hnonneg t ⟨ht.1.le, ht.2.le⟩))
    have hu_feas : IsCBFQPFeasible f G A c (h (σ t₁)) κ (x t) u_s :=
      isCBFQPFeasible_iff.mpr ⟨interior_subset hu_int, by linarith⟩
    have hu_U : cbfQPController f G H cObj A c (h (σ t₁)) κ (x t) ∈ polyhedralControlSet A c :=
      (isCBFQPFeasible_iff.mp
        (cbfQPController_spec (H := H) (cObj := cObj) (hH t ht_nonneg) ⟨u_s, hu_feas⟩).feasible).1
    exact ⟨controlAffineRHS f G (x t) (cbfQPController f G H cObj A c (h (σ t₁)) κ (x t)),
      hsol.hasDerivAt_on_const_Ico ht₁.le hconst ht, hvel (x t) (hxR t ht_nonneg) _ hu_U⟩
  exact (strategyII_dwell_time_ge ht₁₂.le hL_pos hD_pos (hLip (σ t₁))
    (hxR t₁ ht₁.le) (hxR t₂ (ht₁.trans ht₁₂).le)
    (hsol.continuousOn.mono fun s hs ↦ ht₁.le.trans hs.1) hderiv h_in h_out).2

/-- **Condition P1-2 and forward invariance under Switching Strategy II**: once `P1-1` holds,
`SatisfiesC2` (`0 < ε_cbf`) and `FollowsStrategyII` (`0 < η_h`) imply `SatisfiesP1ActiveSafety`
(`P1-2`) and `∀ t ≥ 0, x t ∈ unionSafeSet h` along any switched closed-loop trajectory. -/
theorem strategyII_satisfies_p1_2_and_forwardInvariant {m n_x n_u N_h : ℕ}
    {f : (Fin n_x → ℝ) → (Fin n_x → ℝ)} {G : (Fin n_x → ℝ) → Matrix (Fin n_x) (Fin n_u) ℝ}
    {H : (Fin n_x → ℝ) → Matrix (Fin n_u) (Fin n_u) ℝ} {cObj : (Fin n_x → ℝ) → (Fin n_u → ℝ)}
    {A : Matrix (Fin m) (Fin n_u) ℝ} {c : Fin m → ℝ}
    {h : Fin N_h → (Fin n_x → ℝ) → ℝ} {κ ε_cbf η_l η_h τ : ℝ}
    {R : Set (Fin n_x → ℝ)} {σ : ℝ → Fin N_h} {x : ℝ → Fin n_x → ℝ}
    (hη_h : 0 < η_h) (hε : 0 < ε_cbf)
    (hf : ContinuousOn f R) (hG : ∀ j : Fin n_u, ContinuousOn (fun z i ↦ G z i j) R)
    (hh : ∀ p, ContDiff ℝ 1 (h p)) (hH : ∀ t ≥ (0 : ℝ), (H (x t)).PosDef)
    (hxR : ∀ t ≥ (0 : ℝ), x t ∈ R)
    (hc2 : SatisfiesC2 f G A c h κ ε_cbf)
    (hp11 : IsRightContinuousPiecewiseConstFiniteSwitches σ)
    (hstrat : FollowsStrategyII h η_l η_h τ σ x)
    (hsol : IsSwitchedClosedLoopSol f G H cObj A c h κ σ x) :
    SatisfiesP1ActiveSafety f G A c h κ σ x ∧
      ∀ t ≥ (0 : ℝ), x t ∈ unionSafeSet h := by
  have hactive : ∀ t₀ ≥ (0 : ℝ), 0 ≤ h (σ t₀) (x t₀) := by
    intro t₀ ht₀
    obtain ⟨K, pts, h0, hlast, hmono, hconst⟩ :=
      isRightContinuousPiecewiseConstFiniteSwitches_iff.mp hp11 (t₀ + 1) (by linarith)
    have hpts_nonneg : ∀ i : Fin (K + 2), 0 ≤ pts i := fun i ↦
      h0 ▸ hmono.monotone (Fin.zero_le i)
    have hinterval : ∀ k : Fin (K + 1), 0 ≤ h (σ (pts k.castSucc)) (x (pts k.castSucc)) →
        ∀ s ∈ Icc (pts k.castSucc) (pts k.succ), 0 ≤ h (σ (pts k.castSucc)) (x s) :=
      fun k hk_init ↦ nonneg_on_Icc_of_satisfiesC2 hε (hh (σ (pts k.castSucc))) hf hG hc2
        (hsol.continuousOn.mono fun r hr ↦ (hpts_nonneg k.castSucc).trans hr.1)
        (fun r hr ↦ hxR r ((hpts_nonneg k.castSucc).trans hr.1))
        (fun r hr ↦ hH r ((hpts_nonneg k.castSucc).trans hr.1.le))
        (fun r hr ↦ hsol.hasDerivAt_on_const_Ico (hpts_nonneg k.castSucc) (hconst k) hr) hk_init
    have hstep : ∀ k : ℕ, (hk : k < K + 1) →
        ∀ s ∈ Icc (pts ⟨k, Nat.lt_succ_of_lt hk⟩) (pts ⟨k + 1, Nat.succ_lt_succ hk⟩),
          0 ≤ h (σ (pts ⟨k, Nat.lt_succ_of_lt hk⟩)) (x s) := fun k ↦ by
      induction k with
      | zero => exact fun hk ↦ hinterval ⟨0, hk⟩ (by simpa [Fin.castSucc_zero, h0] using hstrat.2.1)
      | succ k ih =>
        intro hk
        have hk_lt : k < K + 1 := Nat.lt_of_succ_lt hk
        let kIdx : Fin (K + 1) := ⟨k, hk_lt⟩
        let k1Idx : Fin (K + 1) := ⟨k + 1, hk⟩
        have hsucc_eq : kIdx.succ = k1Idx.castSucc := Fin.ext rfl
        have hk_lt_k1 : pts kIdx.castSucc < pts k1Idx.castSucc :=
          hmono (hsucc_eq ▸ kIdx.castSucc_lt_succ)
        have hprev : 0 ≤ h (σ (pts kIdx.castSucc)) (x (pts k1Idx.castSucc)) :=
          ih hk_lt (pts k1Idx.castSucc) ⟨hk_lt_k1.le, le_rfl⟩
        refine hinterval k1Idx ?_
        by_cases heq : σ (pts k1Idx.castSucc) = σ (pts kIdx.castSucc)
        · rwa [heq]
        · exact hη_h.le.trans (hstrat.2.2.2 _ _ _ (isModeSwitch_of_const_Ico
            (hpts_nonneg kIdx.castSucc) hk_lt_k1 (hsucc_eq ▸ hconst kIdx) heq)).2
    classical
    let S_idx : Finset (Fin (K + 1)) := Finset.univ.filter fun k ↦ pts k.castSucc ≤ t₀
    have h0_mem : (0 : Fin (K + 1)) ∈ S_idx := by simp [S_idx, Fin.castSucc_zero, h0, ht₀]
    let k : Fin (K + 1) := S_idx.max' ⟨0, h0_mem⟩
    have hk_le : pts k.castSucc ≤ t₀ := (Finset.mem_filter.mp (S_idx.max'_mem ⟨0, h0_mem⟩)).2
    have ht_lt : t₀ < pts k.succ := by
      by_cases hk_last : k = Fin.last K
      · rw [hk_last, Fin.succ_last, hlast]; linarith
      · have hk_val : k.val < K :=
          Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp k.isLt) fun heq ↦ hk_last (Fin.ext heq)
        let k' : Fin (K + 1) := ⟨k.val + 1, by omega⟩
        have hk'_not : k' ∉ S_idx :=
          fun hm ↦ not_le_of_gt (Nat.lt_succ_self k.val) (S_idx.le_max' k' hm)
        rw [show k.succ = k'.castSucc from Fin.ext rfl]
        by_contra hge; push Not at hge
        exact hk'_not (Finset.mem_filter.mpr ⟨Finset.mem_univ k', hge⟩)
    have hval := hstep k.val k.isLt t₀ ⟨hk_le, ht_lt.le⟩
    rwa [hconst k t₀ ⟨hk_le, ht_lt⟩]
  have hp12 : SatisfiesP1ActiveSafety f G A c h κ σ x := satisfiesP1ActiveSafety_iff.mpr fun t ht ↦
    ⟨hactive t ht, let ⟨u, hu_int, hm⟩ := hc2 (σ t) (x t) (mem_cbfSuperlevelSet_iff.mpr
      (hactive t ht)); ⟨u, hu_int, by linarith⟩⟩
  exact ⟨hp12, fun t ht ↦ hp12.mem_unionSafeSet ht⟩

/-- **Union-CBF forward invariance under Switching Strategy II**: for `0 < η_l < η_h`, `0 <
ε_cbf`, compact `R` and
`polyhedralControlSet A c`, continuous `f` and `G` on `R`, `C^1` barriers `h p`, and
positive-definite `H (x t)`, if `SatisfiesC2 f G A c h κ ε_cbf` holds, then every switched
closed-loop trajectory `x` in `R` following `FollowsStrategyII` satisfies `P1-1`, `P1-2`, and
`∀ t ≥ 0, x t ∈ unionSafeSet h`. -/
theorem thm_union_cbf_switching2 {m n_x n_u N_h : ℕ}
    {f : (Fin n_x → ℝ) → (Fin n_x → ℝ)} {G : (Fin n_x → ℝ) → Matrix (Fin n_x) (Fin n_u) ℝ}
    {H : (Fin n_x → ℝ) → Matrix (Fin n_u) (Fin n_u) ℝ} {cObj : (Fin n_x → ℝ) → (Fin n_u → ℝ)}
    {A : Matrix (Fin m) (Fin n_u) ℝ} {c : Fin m → ℝ}
    {h : Fin N_h → (Fin n_x → ℝ) → ℝ} {κ ε_cbf η_l η_h τ : ℝ}
    {R : Set (Fin n_x → ℝ)} {σ : ℝ → Fin N_h} {x : ℝ → Fin n_x → ℝ}
    (hη_l : 0 < η_l) (hη : η_l < η_h) (hε : 0 < ε_cbf)
    (hR : IsCompact R) (hU : IsCompact (polyhedralControlSet A c))
    (hf : ContinuousOn f R) (hG : ∀ j : Fin n_u, ContinuousOn (fun z i ↦ G z i j) R)
    (hh : ∀ p, ContDiff ℝ 1 (h p)) (hH : ∀ t ≥ (0 : ℝ), (H (x t)).PosDef)
    (hxR : ∀ t ≥ (0 : ℝ), x t ∈ R)
    (hc2 : SatisfiesC2 f G A c h κ ε_cbf)
    (hstrat : FollowsStrategyII h η_l η_h τ σ x)
    (hsol : IsSwitchedClosedLoopSol f G H cObj A c h κ σ x) :
    IsRightContinuousPiecewiseConstFiniteSwitches σ ∧
      SatisfiesP1ActiveSafety f G A c h κ σ x ∧
      ∀ t ≥ (0 : ℝ), x t ∈ unionSafeSet h := by
  have hp11 := strategyII_satisfies_p1_1 hη_l hη hε hR hU hf hG hh hH hxR hc2 hstrat hsol
  obtain ⟨hp12, hinv⟩ := strategyII_satisfies_p1_2_and_forwardInvariant (hη_l.trans hη) hε hf hG hh
    hH hxR hc2 hp11 hstrat hsol
  exact ⟨hp11, hp12, hinv⟩

/-- Polynomial specialization of `thm_union_cbf_switching2` for barrier families
`hPoly : Fin N_h → MvPolynomial (Fin n_x) ℝ`. -/
theorem thm_union_cbf_switching2_mvPolynomial {m n_x n_u N_h : ℕ}
    {f : (Fin n_x → ℝ) → (Fin n_x → ℝ)} {G : (Fin n_x → ℝ) → Matrix (Fin n_x) (Fin n_u) ℝ}
    {H : (Fin n_x → ℝ) → Matrix (Fin n_u) (Fin n_u) ℝ} {cObj : (Fin n_x → ℝ) → (Fin n_u → ℝ)}
    {A : Matrix (Fin m) (Fin n_u) ℝ} {c : Fin m → ℝ}
    {hPoly : Fin N_h → MvPolynomial (Fin n_x) ℝ} {κ ε_cbf η_l η_h τ : ℝ}
    {R : Set (Fin n_x → ℝ)} {σ : ℝ → Fin N_h} {x : ℝ → Fin n_x → ℝ}
    (hη_l : 0 < η_l) (hη : η_l < η_h) (hε : 0 < ε_cbf)
    (hR : IsCompact R) (hU : IsCompact (polyhedralControlSet A c))
    (hf : ContinuousOn f R) (hG : ∀ j : Fin n_u, ContinuousOn (fun z i ↦ G z i j) R)
    (hH : ∀ t ≥ (0 : ℝ), (H (x t)).PosDef) (hxR : ∀ t ≥ (0 : ℝ), x t ∈ R)
    (hc2 : SatisfiesC2 f G A c (fun p z ↦ MvPolynomial.eval z (hPoly p)) κ ε_cbf)
    (hstrat : FollowsStrategyII (fun p z ↦ MvPolynomial.eval z (hPoly p)) η_l η_h τ σ x)
    (hsol : IsSwitchedClosedLoopSol f G H cObj A c (fun p z ↦ MvPolynomial.eval z (hPoly p))
      κ σ x) :
    IsRightContinuousPiecewiseConstFiniteSwitches σ ∧
      SatisfiesP1ActiveSafety f G A c (fun p z ↦ MvPolynomial.eval z (hPoly p)) κ σ x ∧
      ∀ t ≥ (0 : ℝ), x t ∈ unionSafeSet (fun p z ↦ MvPolynomial.eval z (hPoly p)) :=
  thm_union_cbf_switching2 hη_l hη hε hR hU hf hG
    (fun p ↦ (AnalyticOnNhd.eval_mvPolynomial (hPoly p)).contDiff) hH hxR hc2 hstrat hsol

end StrategyII

/-! ## 4. Comparison Between C1 and C2, Separation Example, and Planar Witnesses -/

section ComparisonAndWitnesses

/-- **Section IV-B Remark**: the per-barrier strict feasibility condition `SatisfiesC2` implies
the union strict feasibility condition `SatisfiesC1` with the same gain `κ` and margin `ε_cbf`. -/
theorem satisfiesC1_of_satisfiesC2 {m n_x n_u N_h : ℕ}
    {f : (Fin n_x → ℝ) → (Fin n_x → ℝ)} {G : (Fin n_x → ℝ) → Matrix (Fin n_x) (Fin n_u) ℝ}
    {A : Matrix (Fin m) (Fin n_u) ℝ} {c : Fin m → ℝ}
    {h : Fin N_h → (Fin n_x → ℝ) → ℝ} {κ ε_cbf : ℝ}
    (hc2 : SatisfiesC2 f G A c h κ ε_cbf) :
    SatisfiesC1 f G A c h κ ε_cbf := fun x hx ↦
  let ⟨p, hp⟩ := mem_unionSafeSet_iff.mp hx
  let ⟨u, hu_int, hmargin⟩ := hc2 p x (mem_cbfSuperlevelSet_iff.mpr hp)
  ⟨p, u, hu_int, hp, hmargin⟩

/-- Under `SatisfiesC2` with `0 < κ` and `0 ≤ ε_cbf`, every `C^1` barrier function `h p` is an
individual linear CBF (`IsLinearCBF`) on `polyhedralControlSet A c`. -/
theorem SatisfiesC2.isLinearCBF {m n_x n_u N_h : ℕ}
    {f : (Fin n_x → ℝ) → (Fin n_x → ℝ)} {G : (Fin n_x → ℝ) → Matrix (Fin n_x) (Fin n_u) ℝ}
    {A : Matrix (Fin m) (Fin n_u) ℝ} {c : Fin m → ℝ}
    {h : Fin N_h → (Fin n_x → ℝ) → ℝ} {κ ε_cbf : ℝ}
    (hκ : 0 < κ) (hε : 0 ≤ ε_cbf) (hh : ∀ p, ContDiff ℝ 1 (h p))
    (hc2 : SatisfiesC2 f G A c h κ ε_cbf) :
    ∀ p : Fin N_h, IsLinearCBF f G (polyhedralControlSet A c) (h p) κ := fun p ↦
  isLinearCBF_iff.mpr ⟨hκ, hh p, fun x hx ↦
    let ⟨u, hu_int, hmargin⟩ := hc2 p x hx
    ⟨u, interior_subset hu_int, by linarith⟩⟩

/-- **Section VI-B Verif-I vs Verif-II separation benchmark (`experiments.tex`, line 103)**:
for the 2D single integrator with constant horizontal drift $\dot{x} = [1, u]^T$,
$u \in [-3/2, 3/2]$, circular barrier $h_0(x) = 8 - (x_0 + 2)^2 - (x_1 + 2)^2$, and half-plane
barrier $h_1(x) = x_0 - x_1$, the union condition `SatisfiesC1 f G A c h 1 (1 / 4)` holds across
`unionSafeSet h`, whereas `SatisfiesC2 f G A c h κ ε_cbf` fails for every `κ > 0` and
`ε_cbf > 0` (witnessed at $x = (-2 + 2\sqrt{2}, -2)$ on the right boundary of $\mathcal{X}_0$). -/
theorem exists_satisfiesC1_not_satisfiesC2_drift_circle_halfplane :
    let A : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![-1]]
    let c : Fin 2 → ℝ := ![3 / 2, 3 / 2]
    let f : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun _ ↦ ![1, 0]
    let G : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 1) ℝ := fun _ ↦ Matrix.of ![![0], ![1]]
    let h : Fin 2 → (Fin 2 → ℝ) → ℝ := fun p z ↦
      if p = 0 then 8 - (z 0 + 2) ^ 2 - (z 1 + 2) ^ 2 else z 0 - z 1
    IsCompact (polyhedralControlSet A c) ∧
      (∀ p, ContDiff ℝ ⊤ (h p)) ∧
      SatisfiesC1 f G A c h 1 (1 / 4) ∧
      ∀ κ ε_cbf : ℝ, 0 < κ → 0 < ε_cbf → ¬ SatisfiesC2 f G A c h κ ε_cbf := by
  intro A c f G h
  have hU_eq : polyhedralControlSet A c = Icc (fun _ : Fin 1 ↦ -(3 / 2 : ℝ)) (fun _ ↦ 3 / 2) := by
    ext u; rw [mem_polyhedralControlSet_iff, mem_Icc]; simp_rw [Pi.le_def]
    constructor
    · intro hAu
      have h0 := hAu 0; have h1 := hAu 1
      simp only [Matrix.mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, A, c, Matrix.of_apply] at h0 h1
      norm_num at h0 h1
      refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;> fin_cases i
      · change -(3 / 2 : ℝ) ≤ u 0; linarith
      · change u 0 ≤ (3 / 2 : ℝ); linarith
    · rintro ⟨h0, h1⟩ i
      have h0' : -(3 / 2 : ℝ) ≤ u 0 := h0 0; have h1' : u 0 ≤ 3 / 2 := h1 0
      fin_cases i
      · change (A *ᵥ u) 0 ≤ c 0
        simp only [Matrix.mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
          Finset.sum_singleton, A, c, Matrix.of_apply]
        norm_num; linarith
      · change (A *ᵥ u) 1 ≤ c 1
        simp only [Matrix.mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
          Finset.sum_singleton, A, c, Matrix.of_apply]
        norm_num; linarith
  have hh_smooth : ∀ p : Fin 2, ContDiff ℝ ⊤ (h p) := fun p ↦ by
    fin_cases p
    · change ContDiff ℝ ⊤ (fun z : Fin 2 → ℝ ↦ (8 - (z 0 + 2) ^ 2) - (z 1 + 2) ^ 2)
      exact (contDiff_const.sub (((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).add
        contDiff_const).pow 2)).sub (((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1).add
        contDiff_const).pow 2)
    · change ContDiff ℝ ⊤ (fun z : Fin 2 → ℝ ↦ z 0 - z 1)
      exact (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).sub (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1)
  have hfderiv_h0 : ∀ (z v : Fin 2 → ℝ),
      fderiv ℝ (h 0) z v = -(2 * (z 0 + 2) * v 0) - 2 * (z 1 + 2) * v 1 := fun z v ↦ by
    have hh0 : h 0 =
        (((fun _ : Fin 2 → ℝ ↦ (8 : ℝ)) - fun y ↦ (y 0 + 2) ^ 2) - fun y ↦ (y 1 + 2) ^ 2) := by
      ext y; simp [h]
    have ha0 : HasFDerivAt (fun y : Fin 2 → ℝ ↦ y 0 + 2)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0) z :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt
        (x := z)).add_const (2 : ℝ)
    have ha1 : HasFDerivAt (fun y : Fin 2 → ℝ ↦ y 1 + 2)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) z :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt
        (x := z)).add_const (2 : ℝ)
    rw [hh0, (((hasFDerivAt_const (8 : ℝ) z).sub (ha0.pow 2)).sub (ha1.pow 2)).fderiv]
    simp only [sub_apply, zero_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
      nsmul_eq_mul, Nat.cast_ofNat]; ring
  have hfderiv_h1 : ∀ (z v : Fin 2 → ℝ), fderiv ℝ (h 1) z v = v 0 - v 1 := fun z v ↦ by
    have hh1 : h 1 = (fun y : Fin 2 → ℝ ↦ y 0) - fun y ↦ y 1 := by ext y; simp [h]
    have hd0 : HasFDerivAt (fun y : Fin 2 → ℝ ↦ y 0)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0) z :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt (x := z)
    have hd1 : HasFDerivAt (fun y : Fin 2 → ℝ ↦ y 1)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) z :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt (x := z)
    rw [hh1, (hd0.sub hd1).fderiv]; simp only [sub_apply, ContinuousLinearMap.proj_apply]
  have hint_u : ∀ r : ℝ, |r| < 3 / 2 →
      (fun _ : Fin 1 ↦ r) ∈ interior (polyhedralControlSet A c) := fun r hr ↦ by
    obtain ⟨_, _⟩ := abs_lt.mp hr
    refine strict_mem_interior_polyhedralControlSet fun i ↦ ?_
    fin_cases i
    · change (A *ᵥ (fun _ : Fin 1 ↦ r)) 0 < c 0
      simp only [Matrix.mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, A, c, Matrix.of_apply]; norm_num; linarith
    · change (A *ᵥ (fun _ : Fin 1 ↦ r)) 1 < c 1
      simp only [Matrix.mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, A, c, Matrix.of_apply]; norm_num; linarith
  have hc1 : SatisfiesC1 f G A c h 1 (1 / 4) := fun z hz ↦ by
    by_cases hz1 : 0 ≤ h 1 z
    · refine ⟨1, fun _ ↦ -1, hint_u (-1) (by norm_num), hz1, ?_⟩
      have hd1 : lieDerivDrift f (h 1) z = 1 := by rw [lieDerivDrift_apply, hfderiv_h1]; simp [f]
      have hc10 : lieDerivControl G (h 1) z 0 = -1 := by
        rw [lieDerivControl_apply, hfderiv_h1]; simp [G]
      rw [hd1, dotProduct, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hc10]
      simp only [h, Fin.isValue, one_ne_zero, ↓reduceIte] at hz1 ⊢; linarith
    · push Not at hz1
      have hz0 : 0 ≤ h 0 z := by
        rcases mem_unionSafeSet_iff.mp hz with ⟨p, hp⟩
        fin_cases p <;> [exact hp; exact False.elim (not_lt_of_ge hp hz1)]
      have hz_lt : z 0 < z 1 := by
        simp only [h, Fin.isValue, one_ne_zero, ↓reduceIte] at hz1; linarith
      have hcirc : (z 0 + 2) ^ 2 + (z 1 + 2) ^ 2 ≤ 8 := by
        simp only [h, ↓reduceIte] at hz0; linarith
      have hd0 : lieDerivDrift f (h 0) z = -2 * (z 0 + 2) := by
        rw [lieDerivDrift_apply, hfderiv_h0]; simp [f]
      have hc00 : lieDerivControl G (h 0) z 0 = -2 * (z 1 + 2) := by
        rw [lieDerivControl_apply, hfderiv_h0]; simp [G]
      by_cases hb : z 1 + 2 ≤ 1 / 2
      · refine ⟨0, fun _ ↦ 0, hint_u 0 (by norm_num), hz0, ?_⟩
        rw [hd0, dotProduct, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hc00]
        simp only [h, ↓reduceIte]
        by_cases ha : z 0 + 2 ≤ -(1 / 2 : ℝ)
        · linarith
        · push Not at ha
          have ha_sq : (z 0 + 2) ^ 2 ≤ 1 / 4 := by nlinarith
          have hb_sq : (z 1 + 2) ^ 2 ≤ 1 / 4 := by nlinarith
          linarith
      · push Not at hb
        refine ⟨0, fun _ ↦ -(5 / 4 : ℝ), hint_u (-(5 / 4)) (by norm_num), hz0, ?_⟩
        rw [hd0, dotProduct, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hc00]
        simp only [h, ↓reduceIte]; linarith
  have hnot_c2 : ∀ κ ε_cbf : ℝ, 0 < κ → 0 < ε_cbf → ¬ SatisfiesC2 f G A c h κ ε_cbf := by
    intro κ ε_cbf _ hε hc2
    let xStar : Fin 2 → ℝ := ![-2 + 2 * Real.sqrt 2, -2]
    have hsq : (2 * Real.sqrt 2) ^ 2 = 8 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hh0_zero : h 0 xStar = 0 := by
      simp only [h, ↓reduceIte, xStar, Matrix.cons_val_zero, Matrix.cons_val_one]; linarith
    obtain ⟨u, _, hmargin⟩ := hc2 0 xStar (mem_cbfSuperlevelSet_iff.mpr hh0_zero.ge)
    have hd0 : lieDerivDrift f (h 0) xStar = -4 * Real.sqrt 2 := by
      rw [lieDerivDrift_apply, hfderiv_h0]; simp [f, xStar]; ring
    have hc00 : lieDerivControl G (h 0) xStar 0 = 0 := by
      rw [lieDerivControl_apply, hfderiv_h0]; simp [G, xStar]
    rw [hd0, dotProduct, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hc00,
      hh0_zero] at hmargin
    linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
  exact ⟨hU_eq ▸ isCompact_Icc, hh_smooth, hc1, hnot_c2⟩

private def unitDiskBoxA : Matrix (Fin 4) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then 1
    else if i = 1 ∧ j = 0 then -1
    else if i = 2 ∧ j = 1 then 1
    else if i = 3 ∧ j = 1 then -1
    else 0

private lemma polyhedralControlSet_unitDiskBoxA :
    polyhedralControlSet unitDiskBoxA (fun _ : Fin 4 ↦ 1) = Icc (-1 : Fin 2 → ℝ) 1 := by
  ext u
  rw [mem_polyhedralControlSet_iff, mem_Icc]
  simp_rw [Pi.le_def]
  simp only [Fin.forall_fin_succ, Fin.isValue, IsEmpty.forall_iff, and_true, Matrix.mulVec,
    dotProduct, Fin.sum_univ_two, unitDiskBoxA, Matrix.of_apply, Pi.neg_apply, Pi.one_apply]
  norm_num
  exact ⟨fun ⟨h0, h1, h2, h3⟩ ↦ ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
    fun ⟨⟨h0, h1⟩, ⟨h2, h3⟩⟩ ↦ ⟨by linarith, by linarith, by linarith, by linarith⟩⟩

private lemma unitDiskBoxA_ne_zero (i : Fin 4) : unitDiskBoxA i ≠ 0 := by
  intro hi
  fin_cases i
  · have h0 := congr_fun hi 0; simp [unitDiskBoxA] at h0
  · have h0 := congr_fun hi 0; simp [unitDiskBoxA] at h0
  · have h1 := congr_fun hi 1; simp [unitDiskBoxA] at h1
  · have h1 := congr_fun hi 1; simp [unitDiskBoxA] at h1

private lemma posDef_one_fin2 : Matrix.PosDef (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos Matrix.isHermitian_one fun v hv ↦ ?_
  simp only [Matrix.one_mulVec, dotProduct, Fin.sum_univ_two, Pi.star_apply, star_trivial]
  have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    by_contra h0; push Not at h0
    exact hv (funext fun i ↦ by fin_cases i <;> simp [h0.1, h0.2])
  rcases hne with h0 | h1
  · exact add_pos_of_pos_of_nonneg (mul_self_pos.mpr h0) (mul_self_nonneg (v 1))
  · exact add_pos_of_nonneg_of_pos (mul_self_nonneg (v 0)) (mul_self_pos.mpr h1)

private noncomputable def unitDiskPair (p : Fin 2) (z : Fin 2 → ℝ) : ℝ :=
  if p = 0 then 1 - (z 0 + 1 / 2) ^ 2 - z 1 ^ 2 else 1 - (z 0 - 1 / 2) ^ 2 - z 1 ^ 2

private lemma contDiff_unitDiskPair (p : Fin 2) : ContDiff ℝ ⊤ (unitDiskPair p) := by
  fin_cases p
  · change ContDiff ℝ ⊤ (fun z : Fin 2 → ℝ ↦ (1 - (z 0 + 1 / 2) ^ 2) - z 1 ^ 2)
    exact (contDiff_const.sub (((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).add
      contDiff_const).pow 2)).sub ((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1).pow 2)
  · change ContDiff ℝ ⊤ (fun z : Fin 2 → ℝ ↦ (1 - (z 0 - 1 / 2) ^ 2) - z 1 ^ 2)
    exact (contDiff_const.sub (((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).sub
      contDiff_const).pow 2)).sub ((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1).pow 2)

private lemma fderiv_unitDiskPair_zero (z v : Fin 2 → ℝ) :
    fderiv ℝ (unitDiskPair 0) z v = -(2 * (z 0 + 1 / 2) * v 0) - 2 * z 1 * v 1 := by
  have hh0 : unitDiskPair 0 =
      (((fun _ : Fin 2 → ℝ ↦ (1 : ℝ)) - fun y ↦ (y 0 + 1 / 2) ^ 2) - fun y ↦ y 1 ^ 2) := by
    ext y; simp [unitDiskPair]
  have ha : HasFDerivAt (fun y : Fin 2 → ℝ ↦ y 0 + 1 / 2)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0) z :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt
      (x := z)).add_const (1 / 2 : ℝ)
  have hd1 : HasFDerivAt (fun y : Fin 2 → ℝ ↦ y 1 ^ 2)
      ((2 * z 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) z := by
    simpa [sq] using
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt (x := z)).pow 2
  rw [hh0, (((hasFDerivAt_const (1 : ℝ) z).sub (ha.pow 2)).sub hd1).fderiv]
  simp only [sub_apply, zero_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    nsmul_eq_mul, Nat.cast_ofNat]; ring

private lemma fderiv_unitDiskPair_one (z v : Fin 2 → ℝ) :
    fderiv ℝ (unitDiskPair 1) z v = -(2 * (z 0 - 1 / 2) * v 0) - 2 * z 1 * v 1 := by
  have hh1 : unitDiskPair 1 =
      (((fun _ : Fin 2 → ℝ ↦ (1 : ℝ)) - fun y ↦ (y 0 - 1 / 2) ^ 2) - fun y ↦ y 1 ^ 2) := by
    ext y; simp [unitDiskPair]
  have ha : HasFDerivAt (fun y : Fin 2 → ℝ ↦ y 0 - 1 / 2)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0) z :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt
      (x := z)).sub_const (1 / 2 : ℝ)
  have hd1 : HasFDerivAt (fun y : Fin 2 → ℝ ↦ y 1 ^ 2)
      ((2 * z 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) z := by
    simpa [sq] using
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt (x := z)).pow 2
  rw [hh1, (((hasFDerivAt_const (1 : ℝ) z).sub (ha.pow 2)).sub hd1).fderiv]
  simp only [sub_apply, zero_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    nsmul_eq_mul, Nat.cast_ofNat]; ring

private lemma exp_neg_half_bounds :
    (3 / 5 : ℝ) < Real.exp (-(1 / 2 : ℝ)) ∧ Real.exp (-(1 / 2 : ℝ)) < 2 / 3 := by
  constructor
  · have hlt_exp1 : Real.exp (1 / 2 : ℝ) < 5 / 3 := by
      have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
      have hsq : Real.exp (1 / 2 : ℝ) ^ 2 < (5 / 3 : ℝ) ^ 2 := by
        calc Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp (1 / 2 + 1 / 2) := by rw [sq, ← Real.exp_add]
          _ = Real.exp 1 := by norm_num
          _ < (5 / 3 : ℝ) ^ 2 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      nlinarith
    rw [Real.exp_neg]
    calc (3 / 5 : ℝ) = (5 / 3 : ℝ)⁻¹ := by norm_num
      _ < (Real.exp (1 / 2 : ℝ))⁻¹ := inv_strictAnti₀ (Real.exp_pos _) hlt_exp1
  · have hgt : (3 / 2 : ℝ) < Real.exp (1 / 2 : ℝ) := by
      linarith [Real.add_one_lt_exp (by norm_num : (1 / 2 : ℝ) ≠ 0)]
    rw [Real.exp_neg]
    calc (Real.exp (1 / 2 : ℝ))⁻¹ < (3 / 2 : ℝ)⁻¹ := inv_strictAnti₀ (by norm_num) hgt
      _ = 2 / 3 := by norm_num

private lemma exp_neg_one_bounds :
    (1 / 3 : ℝ) < Real.exp (-1) ∧ Real.exp (-1) < 10 / 27 := by
  constructor
  · rw [Real.exp_neg]
    calc (1 / 3 : ℝ) = (3 : ℝ)⁻¹ := by norm_num
      _ < (Real.exp 1)⁻¹ :=
        inv_strictAnti₀ (Real.exp_pos _) (Real.exp_one_lt_d9.trans (by norm_num))
  · have hgt : (27 / 10 : ℝ) < Real.exp 1 := by
      linarith [Real.exp_one_gt_d9]
    rw [Real.exp_neg]
    calc (Real.exp 1)⁻¹ < (27 / 10 : ℝ)⁻¹ := inv_strictAnti₀ (by norm_num) hgt
      _ = 10 / 27 := by norm_num

private lemma exp_neg_two_bounds :
    (1 / 9 : ℝ) < Real.exp (-2) ∧ Real.exp (-2) < 4 / 25 := by
  obtain ⟨h1_lo, h1_hi⟩ := exp_neg_one_bounds
  have he2 : Real.exp (-2) = Real.exp (-1) ^ 2 := by
    rw [sq, ← Real.exp_add]; norm_num
  rw [he2]
  constructor
  · have hsq : (1 / 3 : ℝ) ^ 2 < Real.exp (-1) ^ 2 :=
      pow_lt_pow_left₀ h1_lo (by norm_num) (by norm_num)
    norm_num at hsq; linarith
  · nlinarith [Real.exp_pos (-1)]

private lemma unitDiskWitness_switch_at (T₀ : ℝ) (hT₀ : 0 < T₀) {t₀ : ℝ} {p p' : Fin 2}
    (hsw : IsModeSwitch (fun s : ℝ ↦ if s < T₀ then (0 : Fin 2) else 1) t₀ p p') :
    t₀ = T₀ ∧ p = 0 ∧ p' = 1 := by
  let σ : ℝ → Fin 2 := fun s ↦ if s < T₀ then 0 else 1
  have ht0 : t₀ = T₀ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rcases hsw with ⟨ht_pos, hp_ne, hσt, δ, hδ, hleft⟩
      have hs_mem : t₀ - min δ (t₀ / 2) / 2 ∈ Ioo (t₀ - δ) t₀ :=
        ⟨by linarith [min_le_left δ (t₀ / 2), lt_min hδ (half_pos ht_pos)],
          by linarith [lt_min hδ (half_pos ht_pos)]⟩
      have hs_lt : t₀ - min δ (t₀ / 2) / 2 < T₀ := by linarith [lt_min hδ (half_pos ht_pos)]
      exact hp_ne ((hleft _ hs_mem).symm.trans (by simpa [σ, hs_lt, hlt] using hσt))
    · rcases hsw with ⟨ht_pos, hp_ne, hσt, δ, hδ, hleft⟩
      have hs_mem : t₀ - min δ ((t₀ - T₀) / 2) / 2 ∈ Ioo (t₀ - δ) t₀ :=
        ⟨by linarith [min_le_left δ ((t₀ - T₀) / 2), lt_min hδ (half_pos (sub_pos.mpr hgt))],
          by linarith [lt_min hδ (half_pos (sub_pos.mpr hgt))]⟩
      have hs_gt : T₀ ≤ t₀ - min δ ((t₀ - T₀) / 2) / 2 := by
        linarith [min_le_right δ ((t₀ - T₀) / 2)]
      exact hp_ne ((hleft _ hs_mem).symm.trans
        (by simpa [σ, not_lt.mpr hs_gt, not_lt.mpr hgt.le] using hσt))
  subst t₀
  have hp'1 : p' = 1 := hsw.2.2.1.symm.trans (by simp)
  have hp0 : p = 0 := by
    rcases hsw with ⟨_, _, _, δ, hδ, hleft⟩
    have hs_mem : T₀ - min δ (T₀ / 2) / 2 ∈ Ioo (T₀ - δ) T₀ :=
      ⟨by linarith [min_le_left δ (T₀ / 2), lt_min hδ (half_pos hT₀)],
        by linarith [lt_min hδ (half_pos hT₀)]⟩
    have hs_lt : T₀ - min δ (T₀ / 2) / 2 < T₀ := by
      linarith [lt_min hδ (half_pos hT₀)]
    exact (hleft _ hs_mem).symm.trans (ite_eq_left hs_lt)
  exact ⟨rfl, hp0, hp'1⟩

private noncomputable def unitDiskTraj (t : ℝ) : Fin 2 → ℝ :=
  ![1 / 2 - (5 / 4 : ℝ) * Real.exp (-t / 2), 0]

private noncomputable def unitDiskCtrl (t : ℝ) : Fin 2 → ℝ :=
  ![((5 / 8 : ℝ) * Real.exp (-t / 2)), 0]

private lemma unitDiskTraj_mem_closedBall (t : ℝ) (ht : 0 ≤ t) :
    unitDiskTraj t ∈ Metric.closedBall 0 2 := by
  have hexp_pos : 0 < Real.exp (-t / 2) := Real.exp_pos _
  have hexp_le : Real.exp (-t / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  rw [Metric.mem_closedBall, dist_zero_right]
  refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i ↦ ?_
  fin_cases i
  · change |1 / 2 - (5 / 4 : ℝ) * Real.exp (-t / 2)| ≤ 2; rw [abs_le]; constructor <;> linarith
  · simp [unitDiskTraj]

private lemma unitDiskCtrl_mem_interior (t : ℝ) (ht : 0 ≤ t) :
    unitDiskCtrl t ∈ interior (polyhedralControlSet unitDiskBoxA (fun _ : Fin 4 ↦ 1)) := by
  have hexp_pos : 0 < Real.exp (-t / 2) := Real.exp_pos _
  have hexp_le : Real.exp (-t / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  refine (mem_interior_polyhedralControlSet_iff unitDiskBoxA_ne_zero).mpr fun i ↦ ?_
  fin_cases i <;>
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, unitDiskBoxA, Matrix.of_apply,
      unitDiskCtrl, Matrix.cons_val_zero, Matrix.cons_val_one] <;> norm_num <;> linarith

private lemma unitDiskWitness_jump_at (T₀ : ℝ) (hT₀ : 0 < T₀) :
    T₀ ∈ jumpTimes (fun t : ℝ ↦ if t < T₀ then (0 : Fin 2) else 1) := by
  refine mem_jumpTimes_iff.mpr ⟨hT₀, fun δ hδ ↦ ⟨T₀ - min δ T₀ / 2,
    ⟨by linarith [min_le_left δ T₀], by linarith [lt_min hδ hT₀]⟩, ?_⟩⟩
  have hlt : T₀ - min δ T₀ / 2 < T₀ := by linarith [lt_min hδ hT₀]
  simp [hlt]

private noncomputable def stratITraj (t : ℝ) : Fin 2 → ℝ :=
  if t < 1 then ![-1 + t / 2, 0] else ![1 / 2 - Real.exp (-(t - 1) / 2), 0]

private noncomputable def stratICtrl (t : ℝ) : Fin 2 → ℝ :=
  if t < 1 then ![1 / 2, 0] else ![(1 / 2 : ℝ) * Real.exp (-(t - 1) / 2), 0]

private lemma stratITraj_mem_closedBall (t : ℝ) (ht : 0 ≤ t) :
    stratITraj t ∈ Metric.closedBall 0 2 := by
  rw [Metric.mem_closedBall, dist_zero_right]
  refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i ↦ ?_
  by_cases hlt : t < 1
  · simp only [stratITraj, hlt, ↓reduceIte]
    fin_cases i
    · change |-1 + t / 2| ≤ 2; rw [abs_le]; constructor <;> linarith
    · simp
  · have hge : 1 ≤ t := not_lt.mp hlt
    have hexp_pos : 0 < Real.exp (-(t - 1) / 2) := Real.exp_pos _
    have hexp_le : Real.exp (-(t - 1) / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    simp only [stratITraj, hlt, ↓reduceIte]
    fin_cases i
    · change |1 / 2 - Real.exp (-(t - 1) / 2)| ≤ 2; rw [abs_le]; constructor <;> linarith
    · simp

private lemma stratICtrl_mem_interior (t : ℝ) (_ht : 0 ≤ t) :
    stratICtrl t ∈ interior (polyhedralControlSet unitDiskBoxA (fun _ : Fin 4 ↦ 1)) := by
  refine (mem_interior_polyhedralControlSet_iff unitDiskBoxA_ne_zero).mpr fun i ↦ ?_
  by_cases hlt : t < 1
  · fin_cases i <;>
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, unitDiskBoxA, Matrix.of_apply,
        stratICtrl, hlt, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one] <;> norm_num
  · have hge : 1 ≤ t := not_lt.mp hlt
    have hexp_pos : 0 < Real.exp ((1 - t) / 2) := Real.exp_pos _
    have hexp_le : Real.exp ((1 - t) / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    fin_cases i <;>
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, unitDiskBoxA, Matrix.of_apply,
        stratICtrl, hlt, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
      norm_num <;> linarith

private lemma stratITraj_active_margin (t : ℝ) (ht : 0 ≤ t) :
    (1 : ℝ) ≤ lieDerivDrift (fun _ : Fin 2 → ℝ ↦ 0)
        (unitDiskPair (if t < 1 then 0 else 1)) (stratITraj t) +
      lieDerivControl (fun _ : Fin 2 → ℝ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ))
        (unitDiskPair (if t < 1 then 0 else 1)) (stratITraj t) ⬝ᵥ stratICtrl t +
      (1 : ℝ) * unitDiskPair (if t < 1 then 0 else 1) (stratITraj t) := by
  by_cases hlt : t < 1
  · simp only [hlt, ↓reduceIte]
    have hdrift : lieDerivDrift (fun _ : Fin 2 → ℝ ↦ 0) (unitDiskPair 0) (stratITraj t) = 0 := by
      simp [lieDerivDrift_apply]
    have hctrl0 : lieDerivControl (fun _ : Fin 2 → ℝ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ))
        (unitDiskPair 0) (stratITraj t) 0 = -(2 * (stratITraj t 0 + 1 / 2)) := by
      rw [lieDerivControl_apply, fderiv_unitDiskPair_zero]; simp
    have hctrl1 : lieDerivControl (fun _ : Fin 2 → ℝ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ))
        (unitDiskPair 0) (stratITraj t) 1 = 0 := by
      rw [lieDerivControl_apply, fderiv_unitDiskPair_zero]; simp [stratITraj, hlt]
    rw [hdrift, dotProduct, Fin.sum_univ_two, hctrl0, hctrl1]
    simp only [stratICtrl, stratITraj, hlt, ↓reduceIte, Matrix.cons_val_zero,
      Matrix.cons_val_one, unitDiskPair]
    nlinarith [sq_nonneg (1 - t), ht]
  · simp only [hlt, ↓reduceIte]
    have hdrift : lieDerivDrift (fun _ : Fin 2 → ℝ ↦ 0) (unitDiskPair 1) (stratITraj t) = 0 := by
      simp [lieDerivDrift_apply]
    have hctrl0 : lieDerivControl (fun _ : Fin 2 → ℝ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ))
        (unitDiskPair 1) (stratITraj t) 0 = -(2 * (stratITraj t 0 - 1 / 2)) := by
      rw [lieDerivControl_apply, fderiv_unitDiskPair_one]; simp
    have hctrl1 : lieDerivControl (fun _ : Fin 2 → ℝ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ))
        (unitDiskPair 1) (stratITraj t) 1 = 0 := by
      rw [lieDerivControl_apply, fderiv_unitDiskPair_one]; simp [stratITraj, hlt]
    rw [hdrift, dotProduct, Fin.sum_univ_two, hctrl0, hctrl1]
    simp only [stratICtrl, stratITraj, hlt, ↓reduceIte, Matrix.cons_val_zero,
      Matrix.cons_val_one, unitDiskPair, Fin.isValue, one_ne_zero]
    ring_nf; exact le_rfl

private lemma stratITraj_hasDerivAt (t : ℝ) : HasDerivAt stratITraj (stratICtrl t) t := by
  have hd_left : HasDerivAt (fun s : ℝ ↦ -1 + s / 2) (1 / 2 : ℝ) t := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id t).mul_const (1 / 2 : ℝ)).const_add (-1 : ℝ)
  have hd_exp : HasDerivAt (fun s : ℝ ↦ Real.exp (-(s - 1) / 2))
      (Real.exp (-(t - 1) / 2) * (-1 / 2 : ℝ)) t :=
    ((((hasDerivAt_id t).sub_const (1 : ℝ)).neg).div_const (2 : ℝ)).exp
  have hd_right : HasDerivAt (fun s : ℝ ↦ 1 / 2 - Real.exp (-(s - 1) / 2))
      ((1 / 2 : ℝ) * Real.exp (-(t - 1) / 2)) t := by
    convert (hasDerivAt_const t (1 / 2 : ℝ)).sub hd_exp using 1; ring
  rw [hasDerivAt_pi]; intro i
  fin_cases i
  · by_cases hlt : t < 1
    · have hev : (fun s ↦ stratITraj s 0) =ᶠ[𝓝 t] fun s ↦ -1 + s / 2 :=
        Filter.eventuallyEq_of_mem (Iio_mem_nhds hlt) fun s (hs : s < 1) ↦ by
          simp [stratITraj, hs]
      simpa [stratICtrl, hlt] using hd_left.congr_of_eventuallyEq hev
    · rcases eq_or_lt_of_le (not_lt.mp hlt) with rfl | hgt
      · refine hasDerivAt_iff_tendsto.mpr ?_
        have h_eq : ∀ s : ℝ, (stratITraj s 0 - stratITraj 1 0) =
            if s < 1 then (s - 1) / 2 else 1 - Real.exp (-(s - 1) / 2) := fun s ↦ by
          by_cases hs : s < 1
          · simp [stratITraj, hs]; ring
          · simp [stratITraj, hs]
        have hlim_l : Tendsto (fun s : ℝ ↦ ‖s - 1‖⁻¹ * ‖(s - 1) / 2 - (s - 1) * (1 / 2)‖)
            (𝓝[<] 1) (𝓝 0) := by
          have hz : (fun s : ℝ ↦ ‖s - 1‖⁻¹ * ‖(s - 1) / 2 - (s - 1) * (1 / 2)‖) = fun _ ↦ 0 := by
            ext s; ring_nf; simp
          rw [hz]; exact tendsto_const_nhds
        have hlim_r : Tendsto (fun s : ℝ ↦ ‖s - 1‖⁻¹ * ‖(1 - Real.exp (-(s - 1) / 2)) -
            (s - 1) * (1 / 2)‖) (𝓝[>] 1) (𝓝 0) := by
          have hr := hasDerivAt_iff_tendsto.mp (by simpa using hd_right)
          simpa [stratITraj, stratICtrl] using hr.mono_left nhdsWithin_le_nhds
        have hlim_ne : Tendsto (fun s : ℝ ↦ ‖s - 1‖⁻¹ * ‖stratITraj s 0 - stratITraj 1 0 -
            (s - 1) • stratICtrl 1 0‖) (𝓝[≠] 1) (𝓝 0) := by
          rw [← Iio_union_Ioi, nhdsWithin_union, tendsto_sup]
          refine ⟨?_, ?_⟩
          · refine hlim_l.congr'
              (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun s (hs : s < 1) ↦ ?_)
            simp [h_eq s, hs, stratICtrl, smul_eq_mul]
          · refine hlim_r.congr'
              (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun s (hs : 1 < s) ↦ ?_)
            have hs' : ¬ s < 1 := not_lt.mpr hs.le
            simp [h_eq s, hs', stratICtrl, smul_eq_mul]
        have h_univ : (Iio (1 : ℝ) ∪ Ioi 1) ∪ {1} = Set.univ := by
          ext s; simp only [Set.mem_union, Set.mem_Iio, Set.mem_Ioi, Set.mem_singleton_iff,
            Set.mem_univ, iff_true]; exact lt_trichotomy s 1 |> fun h ↦ by tauto
        rw [← nhdsWithin_univ, ← h_univ, nhdsWithin_union, tendsto_sup]
        refine ⟨by simpa [← Iio_union_Ioi] using hlim_ne, ?_⟩
        refine tendsto_const_nhds.congr'
          (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun s (hs : s = 1) ↦ by simp [hs])
      · have hev : (fun s ↦ stratITraj s 0) =ᶠ[𝓝 t] fun s ↦ 1 / 2 - Real.exp (-(s - 1) / 2) :=
          Filter.eventuallyEq_of_mem (Ioi_mem_nhds hgt) fun s (hs : 1 < s) ↦ by
            simp [stratITraj, not_lt.mpr hs.le]
        simpa [stratICtrl, hlt] using hd_right.congr_of_eventuallyEq hev
  · have h_eq1 : ∀ s : ℝ, stratITraj s 1 = 0 := fun s ↦ by
      by_cases hs : s < 1 <;> simp [stratITraj, hs]
    have hcz : stratICtrl t 1 = 0 := by by_cases ht : t < 1 <;> simp [stratICtrl, ht]
    simpa [h_eq1, hcz] using hasDerivAt_const t (0 : ℝ)

private lemma stratITraj_isSwitchedClosedLoopSol :
    IsSwitchedClosedLoopSol (fun _ : Fin 2 → ℝ ↦ 0) (fun _ : Fin 2 → ℝ ↦ 1)
      (fun _ : Fin 2 → ℝ ↦ 1)
      (fun z : Fin 2 → ℝ ↦ if z 0 < -1 / 2 then ![-1 / 2, z 1] else ![(z 0 - 1 / 2) / 2, z 1])
      unitDiskBoxA (fun _ : Fin 4 ↦ 1) unitDiskPair 1
      (fun t ↦ if t < 1 then 0 else 1) stratITraj := by
  let f : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun _ ↦ 0
  let G : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
  let H : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
  let cObj : (Fin 2 → ℝ) → (Fin 2 → ℝ) :=
    fun z ↦ if z 0 < -1 / 2 then ![-1 / 2, z 1] else ![(z 0 - 1 / 2) / 2, z 1]
  let c : Fin 4 → ℝ := fun _ ↦ 1
  let σ : ℝ → Fin 2 := fun t ↦ if t < 1 then 0 else 1
  have hctrl_eq : ∀ t ≥ (0 : ℝ),
      switchingCBFQPController f G H cObj unitDiskBoxA c unitDiskPair 1 σ t (stratITraj t) =
        stratICtrl t := fun t ht ↦ by
    rw [switchingCBFQPController_apply]; symm
    refine eq_cbfQPController_of_isCBFQPSol posDef_one_fin2
      (isCBFQPSol_iff.mpr ⟨isCBFQPFeasible_iff.mpr
        ⟨interior_subset (stratICtrl_mem_interior t ht),
          by linarith [stratITraj_active_margin t ht]⟩, fun v _ ↦ ?_⟩)
    by_cases hlt : t < 1
    · have hz0 : stratITraj t 0 < -1 / 2 := by simp [stratITraj, hlt]; linarith
      have hcObj_eq : cObj (stratITraj t) = ![-1 / 2, stratITraj t 1] := ite_eq_left hz0
      rw [hcObj_eq]
      simp only [Optimization.qpObj_def, H, Matrix.one_mulVec, dotProduct, Fin.sum_univ_two,
        stratICtrl, hlt, ↓reduceIte, stratITraj, Matrix.cons_val_zero, Matrix.cons_val_one]
      linarith [sq_nonneg (v 0 - 1 / 2), sq_nonneg (v 1)]
    · have hge : 1 ≤ t := not_lt.mp hlt
      have hexp_le : Real.exp (-(t - 1) / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have hz0 : ¬ stratITraj t 0 < -1 / 2 := by
        simp only [stratITraj, hlt, ↓reduceIte, Matrix.cons_val_zero]; linarith
      have hcObj_eq : cObj (stratITraj t) = ![(stratITraj t 0 - 1 / 2) / 2, stratITraj t 1] :=
        ite_eq_right hz0
      rw [hcObj_eq]
      simp only [Optimization.qpObj_def, H, Matrix.one_mulVec, dotProduct, Fin.sum_univ_two,
        stratICtrl, hlt, ↓reduceIte, stratITraj, Matrix.cons_val_zero, Matrix.cons_val_one]
      linarith [sq_nonneg (v 0 - (1 / 2 : ℝ) * Real.exp (-(t - 1) / 2)), sq_nonneg (v 1)]
  refine ⟨(continuous_iff_continuousAt.2 fun t ↦
      (stratITraj_hasDerivAt t).continuousAt).continuousOn,
    fun t ht _ ↦ ?_⟩
  rw [hctrl_eq t ht.le]
  simpa [controlAffineRHS_def, f, G, Matrix.one_mulVec] using stratITraj_hasDerivAt t

/-- **Non-degenerate planar Strategy I closed-loop switching witness (`N_h = 2`)**: on `[-1, 1]^2`
with overlapping unit disks $h_0(z) = 1 - (z_0 + 1/2)^2 - z_1^2$ and
$h_1(z) = 1 - (z_0 - 1/2)^2 - z_1^2$, the trajectory switching from mode `0` to mode `1` at
`(-1/2, 0)` at time `t = 1` obeys `FollowsActiveStrategyI` inside `Metric.closedBall 0 2` with
`0 < η_l < η_h` (`κ = 1`, `η_l = 1`, `η_h = 5/4`), and satisfies all conclusions of
`thm_union_cbf_switching1_repaired`. -/
theorem exists_planar_strategyI_witness :
    ∃ (A : Matrix (Fin 4) (Fin 2) ℝ) (c : Fin 4 → ℝ)
      (f : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (G : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
      (H : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) (cObj : (Fin 2 → ℝ) → (Fin 2 → ℝ))
      (h : Fin 2 → (Fin 2 → ℝ) → ℝ) (κ η_l η_h : ℝ)
      (σ : ℝ → Fin 2) (x : ℝ → Fin 2 → ℝ),
      0 < κ ∧ 0 < η_l ∧ η_l < η_h ∧
      IsCompact (polyhedralControlSet A c) ∧
      (1 : ℝ) ∈ jumpTimes σ ∧
      (∀ p, ContDiff ℝ 1 (h p)) ∧
      (∀ t ≥ (0 : ℝ), (H (x t)).PosDef) ∧
      (∀ t ≥ (0 : ℝ), x t ∈ Metric.closedBall 0 2) ∧
      FollowsActiveStrategyI f G A c h κ η_l η_h σ x ∧
      IsSwitchedClosedLoopSol f G H cObj A c h κ σ x ∧
      IsRightContinuousPiecewiseConstFiniteSwitches σ ∧
      SatisfiesP1ActiveSafety f G A c h κ σ x ∧
      ∀ t ≥ (0 : ℝ), x t ∈ unionSafeSet h := by
  let A := unitDiskBoxA; let c : Fin 4 → ℝ := fun _ ↦ 1
  let f : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun _ ↦ 0
  let G : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
  let H : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
  let cObj : (Fin 2 → ℝ) → (Fin 2 → ℝ) :=
    fun z ↦ if z 0 < -1 / 2 then ![-1 / 2, z 1] else ![(z 0 - 1 / 2) / 2, z 1]
  let h := unitDiskPair
  let κ : ℝ := 1; let η_l : ℝ := 1; let η_h : ℝ := 5 / 4
  let σ : ℝ → Fin 2 := fun t ↦ if t < 1 then 0 else 1; let x := stratITraj
  have hU_compact : IsCompact (polyhedralControlSet A c) :=
    polyhedralControlSet_unitDiskBoxA ▸ isCompact_Icc
  have hinit : 0 ≤ h (σ 0) (x 0) := by
    simp only [σ, zero_lt_one, ↓reduceIte, h, unitDiskPair, x, stratITraj]; norm_num
  have hstrat_I : FollowsStrategyI f G A c h κ η_l η_h σ x := by
    refine followsStrategyI_iff.mpr ⟨fun _ ht ↦
        (isRightContinuousPiecewiseConstFiniteSwitches_ite_lt 1 0 1).continuousWithinAt_Ici ht,
      hinit, fun t p p' hsw ↦ ?_⟩
    obtain ⟨rfl, rfl, rfl⟩ := unitDiskWitness_switch_at 1 zero_lt_one hsw
    have hx1_eq : x 1 = ![-1 / 2, 0] := by
      ext i; fin_cases i
      · simp [x, stratITraj]; norm_num
      · simp [x, stratITraj]
    refine ⟨⟨by simp [hx1_eq, h, unitDiskPair]; norm_num,
        by simp [hx1_eq, h, unitDiskPair]; norm_num⟩,
      fun u _ ↦ ?_, ?_⟩
    · have hdrift0 : lieDerivDrift f (h 0) (x 1) = 0 := by simp [lieDerivDrift_apply, f]
      have hctrl00 : lieDerivControl G (h 0) (x 1) 0 = 0 := by
        rw [lieDerivControl_apply, fderiv_unitDiskPair_zero]; simp [G, hx1_eq]; norm_num
      have hctrl01 : lieDerivControl G (h 0) (x 1) 1 = 0 := by
        rw [lieDerivControl_apply, fderiv_unitDiskPair_zero]; simp [G, hx1_eq]
      rw [hdrift0, dotProduct, Fin.sum_univ_two, hctrl00, hctrl01]
      simp [hx1_eq, h, unitDiskPair, κ, η_l]; norm_num
    · let u_in : Fin 2 → ℝ := ![3 / 4, 0]
      have hu_in : u_in ∈ interior (polyhedralControlSet A c) :=
        (mem_interior_polyhedralControlSet_iff unitDiskBoxA_ne_zero).mpr fun i ↦ by
          fin_cases i <;> simp [Matrix.mulVec, dotProduct, unitDiskBoxA, c, u_in] <;> norm_num
      refine ⟨u_in, hu_in, ?_⟩
      have hdrift1 : lieDerivDrift f (h 1) (x 1) = 0 := by simp [lieDerivDrift_apply, f]
      have hctrl10 : lieDerivControl G (h 1) (x 1) 0 = 2 := by
        rw [lieDerivControl_apply, fderiv_unitDiskPair_one]; simp [G, hx1_eq]; norm_num
      have hctrl11 : lieDerivControl G (h 1) (x 1) 1 = 0 := by
        rw [lieDerivControl_apply, fderiv_unitDiskPair_one]; simp [G, hx1_eq]
      rw [hdrift1, dotProduct, Fin.sum_univ_two, hctrl10, hctrl11]
      simp [u_in, hx1_eq, h, unitDiskPair, κ, η_h]; norm_num
  have hstrat_act : FollowsActiveStrategyI f G A c h κ η_l η_h σ x :=
    followsActiveStrategyI_iff.mpr ⟨hstrat_I, fun t ht ↦
      ⟨stratICtrl t, stratICtrl_mem_interior t ht, stratITraj_active_margin t ht⟩⟩
  have hsol : IsSwitchedClosedLoopSol f G H cObj A c h κ σ x := stratITraj_isSwitchedClosedLoopSol
  have hmain := thm_union_cbf_switching1_repaired (by norm_num : 0 < η_l)
    (by norm_num : η_l < η_h) (isCompact_closedBall (0 : Fin 2 → ℝ) 2) hU_compact
    (LocallyLipschitz.const _).locallyLipschitzOn
    (fun j ↦ (LocallyLipschitz.const (fun i : Fin 2 ↦ G 0 i j)).locallyLipschitzOn)
    (fun p ↦ (contDiff_unitDiskPair p).of_le le_top)
    (fun p ↦
      ((contDiff_unitDiskPair p).fderiv_right (by norm_num)).locallyLipschitz.locallyLipschitzOn)
    (fun _ _ ↦ posDef_one_fin2) stratITraj_mem_closedBall hstrat_act hsol
  exact ⟨A, c, f, G, H, cObj, h, κ, η_l, η_h, σ, x,
    by norm_num, by norm_num, by norm_num, hU_compact, unitDiskWitness_jump_at 1 zero_lt_one,
    fun p ↦ (contDiff_unitDiskPair p).of_le le_top, fun _ _ ↦ posDef_one_fin2,
    stratITraj_mem_closedBall, hstrat_act, hsol, hmain.1, hmain.2.1, hmain.2.2⟩

private lemma unitDiskTraj_active_margin_stratII (t : ℝ) (ht : 0 ≤ t) :
    (1 / 2 : ℝ) ≤ lieDerivDrift (fun _ : Fin 2 → ℝ ↦ 0)
        (unitDiskPair (if t < 2 then 0 else 1)) (unitDiskTraj t) +
      lieDerivControl (fun _ : Fin 2 → ℝ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ))
        (unitDiskPair (if t < 2 then 0 else 1)) (unitDiskTraj t) ⬝ᵥ unitDiskCtrl t +
      (2 : ℝ) * unitDiskPair (if t < 2 then 0 else 1) (unitDiskTraj t) := by
  have hexp_pos : 0 < Real.exp (-t / 2) := Real.exp_pos _
  have hexp_le : Real.exp (-t / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  obtain ⟨he1_lo, he1_hi⟩ := exp_neg_one_bounds
  by_cases hlt : t < 2
  · simp only [hlt, ↓reduceIte]
    have hexp_gt : (1 / 3 : ℝ) < Real.exp (-t / 2) :=
      he1_lo.trans (Real.exp_lt_exp.mpr (by linarith))
    have hdrift : lieDerivDrift (fun _ : Fin 2 → ℝ ↦ 0) (unitDiskPair 0) (unitDiskTraj t) = 0 := by
      simp [lieDerivDrift_apply]
    have hctrl0 : lieDerivControl (fun _ : Fin 2 → ℝ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ))
        (unitDiskPair 0) (unitDiskTraj t) 0 = -(2 * (unitDiskTraj t 0 + 1 / 2)) := by
      rw [lieDerivControl_apply, fderiv_unitDiskPair_zero]; simp
    have hctrl1 : lieDerivControl (fun _ : Fin 2 → ℝ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ))
        (unitDiskPair 0) (unitDiskTraj t) 1 = 0 := by
      rw [lieDerivControl_apply, fderiv_unitDiskPair_zero]; simp [unitDiskTraj]
    rw [hdrift, dotProduct, Fin.sum_univ_two, hctrl0, hctrl1]
    simp only [unitDiskCtrl, Matrix.cons_val_zero, Matrix.cons_val_one, unitDiskPair, ↓reduceIte,
      unitDiskTraj]
    set e : ℝ := Real.exp (-t / 2)
    have hfactor :
        (1 / 3 : ℝ) * (15 / 4 - (25 / 16 : ℝ) * 1) ≤ e * (15 / 4 - (25 / 16 : ℝ) * e) :=
      mul_le_mul hexp_gt.le (by linarith) (by norm_num) hexp_pos.le
    have hid : -(2 * (1 / 2 - 5 / 4 * e + 1 / 2)) * (5 / 8 * e) +
        2 * (1 - (1 / 2 - 5 / 4 * e + 1 / 2) ^ 2 - 0 ^ 2) =
        e * (15 / 4 - (25 / 16 : ℝ) * e) := by ring
    linarith
  · simp only [hlt, ↓reduceIte]
    have hge : 2 ≤ t := not_lt.mp hlt
    have hexp_lt : Real.exp (-t / 2) < 10 / 27 :=
      (Real.exp_le_exp.mpr (by linarith)).trans_lt he1_hi
    have hdrift : lieDerivDrift (fun _ : Fin 2 → ℝ ↦ 0) (unitDiskPair 1) (unitDiskTraj t) = 0 := by
      simp [lieDerivDrift_apply]
    have hctrl0 : lieDerivControl (fun _ : Fin 2 → ℝ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ))
        (unitDiskPair 1) (unitDiskTraj t) 0 = -(2 * (unitDiskTraj t 0 - 1 / 2)) := by
      rw [lieDerivControl_apply, fderiv_unitDiskPair_one]; simp
    have hctrl1 : lieDerivControl (fun _ : Fin 2 → ℝ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ))
        (unitDiskPair 1) (unitDiskTraj t) 1 = 0 := by
      rw [lieDerivControl_apply, fderiv_unitDiskPair_one]; simp [unitDiskTraj]
    rw [hdrift, dotProduct, Fin.sum_univ_two, hctrl0, hctrl1]
    simp only [unitDiskCtrl, Matrix.cons_val_zero, Matrix.cons_val_one, unitDiskPair, Fin.isValue,
      one_ne_zero, ↓reduceIte, unitDiskTraj]
    set e : ℝ := Real.exp (-t / 2)
    have hid : -(2 * (1 / 2 - 5 / 4 * e - 1 / 2)) * (5 / 8 * e) +
        2 * (1 - (1 / 2 - 5 / 4 * e - 1 / 2) ^ 2 - 0 ^ 2) =
        2 - (25 / 16 : ℝ) * e ^ 2 := by ring
    nlinarith

private lemma unitDiskTraj_isSwitchedClosedLoopSol_stratII :
    IsSwitchedClosedLoopSol (fun _ : Fin 2 → ℝ ↦ 0) (fun _ : Fin 2 → ℝ ↦ 1)
      (fun _ : Fin 2 → ℝ ↦ 1) (fun z : Fin 2 → ℝ ↦ ![(z 0 - 1 / 2) / 2, z 1 / 2])
      unitDiskBoxA (fun _ : Fin 4 ↦ 1) unitDiskPair 2
      (fun t ↦ if t < 2 then 0 else 1) unitDiskTraj := by
  let f : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun _ ↦ 0
  let G : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
  let H : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
  let cObj : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun z ↦ ![(z 0 - 1 / 2) / 2, z 1 / 2]
  let c : Fin 4 → ℝ := fun _ ↦ 1
  let σ : ℝ → Fin 2 := fun t ↦ if t < 2 then 0 else 1
  have hctrl_eq : ∀ t ≥ (0 : ℝ),
      switchingCBFQPController f G H cObj unitDiskBoxA c unitDiskPair 2 σ t (unitDiskTraj t) =
        unitDiskCtrl t := fun t ht ↦ by
    rw [switchingCBFQPController_apply]; symm
    refine eq_cbfQPController_of_isCBFQPSol posDef_one_fin2
      (isCBFQPSol_iff.mpr ⟨isCBFQPFeasible_iff.mpr
        ⟨interior_subset (unitDiskCtrl_mem_interior t ht),
          by linarith [unitDiskTraj_active_margin_stratII t ht]⟩, fun v _ ↦ ?_⟩)
    simp only [Optimization.qpObj_def, H, cObj, Matrix.one_mulVec, dotProduct, Fin.sum_univ_two,
      unitDiskCtrl, unitDiskTraj, Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith [sq_nonneg (v 0 - 5 / 8 * Real.exp (-t / 2)), sq_nonneg (v 1)]
  refine ⟨continuousOn_pi.mpr fun i ↦ ?_, fun t ht _ ↦ ?_⟩
  · fin_cases i
    · exact (continuous_const.sub (continuous_const.mul
        (Real.continuous_exp.comp (continuous_neg.div_const (2 : ℝ))))).continuousOn
    · exact continuousOn_const
  · rw [hctrl_eq t ht.le]
    have hd_exp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s / 2))
        (Real.exp (-t / 2) * (-1 / 2 : ℝ)) t :=
      (((hasDerivAt_id t).neg).div_const (2 : ℝ)).exp
    have hd0 : HasDerivAt (fun s : ℝ ↦ 1 / 2 - (5 / 4 : ℝ) * Real.exp (-s / 2))
        ((5 / 8 : ℝ) * Real.exp (-t / 2)) t := by
      convert (hasDerivAt_const t (1 / 2 : ℝ)).sub (hd_exp.const_mul (5 / 4 : ℝ)) using 1; ring
    have hvec : HasDerivAt unitDiskTraj (unitDiskCtrl t) t := by
      rw [hasDerivAt_pi]; intro i
      fin_cases i <;>
        [simpa [unitDiskTraj, unitDiskCtrl] using hd0;
          simpa [unitDiskTraj, unitDiskCtrl] using hasDerivAt_const t (0 : ℝ)]
    simpa [controlAffineRHS_def, f, G, Matrix.one_mulVec] using hvec

/-- **Non-degenerate planar Strategy II closed-loop switching witness (`N_h = 2`)**: on `[-1, 1]^2`
with overlapping unit disks $h_0(z) = 1 - (z_0 + 1/2)^2 - z_1^2$ and
$h_1(z) = 1 - (z_0 - 1/2)^2 - z_1^2$ (`SatisfiesC2` with `κ = 2`, `ε_cbf = 1/2`), the trajectory
$x(t) = (1/2 - (5/4) e^{-t/2}, 0)$ switches from mode `0` to mode `1` at `t = 2` with `τ = 1`,
obeys `FollowsStrategyII` (`η_l = 73/100`, `η_h = 77/100`), and satisfies all conclusions of
`thm_union_cbf_switching2`. -/
theorem exists_planar_strategyII_witness :
    ∃ (A : Matrix (Fin 4) (Fin 2) ℝ) (c : Fin 4 → ℝ)
      (f : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (G : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
      (H : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) (cObj : (Fin 2 → ℝ) → (Fin 2 → ℝ))
      (h : Fin 2 → (Fin 2 → ℝ) → ℝ) (κ ε_cbf η_l η_h τ : ℝ)
      (σ : ℝ → Fin 2) (x : ℝ → Fin 2 → ℝ),
      0 < κ ∧ 0 < ε_cbf ∧ 0 < η_l ∧ η_l < η_h ∧ 0 < τ ∧
      IsCompact (polyhedralControlSet A c) ∧
      (2 : ℝ) ∈ jumpTimes σ ∧
      (∀ p, ContDiff ℝ 1 (h p)) ∧
      (∀ t ≥ (0 : ℝ), (H (x t)).PosDef) ∧
      (∀ t ≥ (0 : ℝ), x t ∈ Metric.closedBall 0 2) ∧
      SatisfiesC2 f G A c h κ ε_cbf ∧
      FollowsStrategyII h η_l η_h τ σ x ∧
      IsSwitchedClosedLoopSol f G H cObj A c h κ σ x ∧
      IsRightContinuousPiecewiseConstFiniteSwitches σ ∧
      SatisfiesP1ActiveSafety f G A c h κ σ x ∧
      ∀ t ≥ (0 : ℝ), x t ∈ unionSafeSet h := by
  let A := unitDiskBoxA; let c : Fin 4 → ℝ := fun _ ↦ 1
  let f : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun _ ↦ 0
  let G : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
  let H : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
  let cObj : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun z ↦ ![(z 0 - 1 / 2) / 2, z 1 / 2]
  let h := unitDiskPair
  let κ : ℝ := 2; let ε_cbf : ℝ := 1 / 2
  let η_l : ℝ := 73 / 100; let η_h : ℝ := 77 / 100; let τ : ℝ := 1
  let σ : ℝ → Fin 2 := fun t ↦ if t < 2 then 0 else 1; let x := unitDiskTraj
  have hU_compact : IsCompact (polyhedralControlSet A c) :=
    polyhedralControlSet_unitDiskBoxA ▸ isCompact_Icc
  have hh_diff : ∀ p : Fin 2, ContDiff ℝ 1 (h p) := fun p ↦ (contDiff_unitDiskPair p).of_le le_top
  have hc2 : SatisfiesC2 f G A c h κ ε_cbf := fun p z hz ↦ by
    rw [mem_cbfSuperlevelSet_iff] at hz
    fin_cases p
    · have hz_sq : (z 0 + 1 / 2) ^ 2 + z 1 ^ 2 ≤ 1 := by
        have hz0 : 0 ≤ 1 - (z 0 + 1 / 2) ^ 2 - z 1 ^ 2 := by simpa [h, unitDiskPair] using hz
        linarith
      have hx_bd : -(1 : ℝ) ≤ z 0 + 1 / 2 ∧ z 0 + 1 / 2 ≤ 1 :=
        ⟨by nlinarith [sq_nonneg (z 1)], by nlinarith [sq_nonneg (z 1)]⟩
      have hy_bd : -(1 : ℝ) ≤ z 1 ∧ z 1 ≤ 1 :=
        ⟨by nlinarith [sq_nonneg (z 0 + 1 / 2)], by nlinarith [sq_nonneg (z 0 + 1 / 2)]⟩
      let u : Fin 2 → ℝ := ![-(3 / 4 : ℝ) * (z 0 + 1 / 2), -(3 / 4 : ℝ) * z 1]
      refine ⟨u, (mem_interior_polyhedralControlSet_iff unitDiskBoxA_ne_zero).mpr fun i ↦ ?_, ?_⟩
      · fin_cases i <;> simp [Matrix.mulVec, dotProduct, unitDiskBoxA, c, u] <;>
          norm_num <;> linarith [hx_bd.1, hx_bd.2, hy_bd.1, hy_bd.2]
      · have hdrift0 : lieDerivDrift f (h 0) z = 0 := by simp [lieDerivDrift_apply, f]
        have hctrl00 : lieDerivControl G (h 0) z 0 = -(2 * (z 0 + 1 / 2)) := by
          rw [lieDerivControl_apply, fderiv_unitDiskPair_zero]; simp [G]
        have hctrl01 : lieDerivControl G (h 0) z 1 = -2 * z 1 := by
          rw [lieDerivControl_apply, fderiv_unitDiskPair_zero]; simp [G]
        change ε_cbf ≤ lieDerivDrift f (h 0) z + lieDerivControl G (h 0) z ⬝ᵥ u + κ * h 0 z
        rw [hdrift0, dotProduct, Fin.sum_univ_two, hctrl00, hctrl01]
        simp only [u, Matrix.cons_val_zero, Matrix.cons_val_one, h, unitDiskPair, ↓reduceIte, κ,
          ε_cbf]
        nlinarith
    · have hz_sq : (z 0 - 1 / 2) ^ 2 + z 1 ^ 2 ≤ 1 := by
        have hz1 : 0 ≤ 1 - (z 0 - 1 / 2) ^ 2 - z 1 ^ 2 := by simpa [h, unitDiskPair] using hz
        linarith
      have hx_bd : -(1 : ℝ) ≤ z 0 - 1 / 2 ∧ z 0 - 1 / 2 ≤ 1 :=
        ⟨by nlinarith [sq_nonneg (z 1)], by nlinarith [sq_nonneg (z 1)]⟩
      have hy_bd : -(1 : ℝ) ≤ z 1 ∧ z 1 ≤ 1 :=
        ⟨by nlinarith [sq_nonneg (z 0 - 1 / 2)], by nlinarith [sq_nonneg (z 0 - 1 / 2)]⟩
      let u : Fin 2 → ℝ := ![-(3 / 4 : ℝ) * (z 0 - 1 / 2), -(3 / 4 : ℝ) * z 1]
      refine ⟨u, (mem_interior_polyhedralControlSet_iff unitDiskBoxA_ne_zero).mpr fun i ↦ ?_, ?_⟩
      · fin_cases i <;> simp [Matrix.mulVec, dotProduct, unitDiskBoxA, c, u] <;>
          norm_num <;> linarith [hx_bd.1, hx_bd.2, hy_bd.1, hy_bd.2]
      · have hdrift1 : lieDerivDrift f (h 1) z = 0 := by simp [lieDerivDrift_apply, f]
        have hctrl10 : lieDerivControl G (h 1) z 0 = -(2 * (z 0 - 1 / 2)) := by
          rw [lieDerivControl_apply, fderiv_unitDiskPair_one]; simp [G]
        have hctrl11 : lieDerivControl G (h 1) z 1 = -2 * z 1 := by
          rw [lieDerivControl_apply, fderiv_unitDiskPair_one]; simp [G]
        change ε_cbf ≤ lieDerivDrift f (h 1) z + lieDerivControl G (h 1) z ⬝ᵥ u + κ * h 1 z
        rw [hdrift1, dotProduct, Fin.sum_univ_two, hctrl10, hctrl11]
        simp only [u, Matrix.cons_val_zero, Matrix.cons_val_one, h, unitDiskPair, Fin.isValue,
          one_ne_zero, ↓reduceIte, κ, ε_cbf]
        nlinarith
  obtain ⟨he1_lo, he1_hi⟩ := exp_neg_one_bounds
  have h02 : (0 : ℝ) < 2 := by norm_num
  have hinit2 : 0 ≤ h (σ 0) (x 0) := by
    simp only [σ, h02, ↓reduceIte, h, unitDiskPair, x, unitDiskTraj]; norm_num
  have hstrat : FollowsStrategyII h η_l η_h τ σ x := by
    refine followsStrategyII_iff.mpr
      ⟨fun _ ht ↦
        (isRightContinuousPiecewiseConstFiniteSwitches_ite_lt 2 0 1).continuousWithinAt_Ici ht,
        hinit2, fun t ht ↦ by simp [σ, ht.2.trans (by norm_num : τ < 2)], fun t p p' hsw ↦ ?_⟩
    obtain ⟨rfl, rfl, rfl⟩ := unitDiskWitness_switch_at 2 h02 hsw
    have hx2_eq : unitDiskTraj 2 0 = 1 / 2 - (5 / 4 : ℝ) * Real.exp (-1) := by
      simp [unitDiskTraj]
    have hx2_lo : (1 / 27 : ℝ) < unitDiskTraj 2 0 := by linarith
    have hx2_hi : unitDiskTraj 2 0 < 1 / 12 := by linarith
    have hx2_y : unitDiskTraj 2 1 = 0 := by simp [unitDiskTraj]
    refine isStrategyIISwitchValid_iff.mpr ⟨?_, ?_⟩
    · simp only [h, unitDiskPair, ↓reduceIte, x, hx2_y, η_l]
      have hsq0 : (29 / 54 : ℝ) ^ 2 < (unitDiskTraj 2 0 + 1 / 2) ^ 2 := by nlinarith
      linarith
    · simp only [h, unitDiskPair, Fin.isValue, one_ne_zero, ↓reduceIte, x, hx2_y, η_h]
      have hsq1 : (unitDiskTraj 2 0 - 1 / 2) ^ 2 < (25 / 54 : ℝ) ^ 2 := by nlinarith
      linarith
  have hsol := unitDiskTraj_isSwitchedClosedLoopSol_stratII
  have hmain := thm_union_cbf_switching2 (by norm_num : 0 < η_l)
    (by norm_num : η_l < η_h) (by norm_num : 0 < ε_cbf)
    (isCompact_closedBall (0 : Fin 2 → ℝ) 2) hU_compact
    continuousOn_const
    (fun j ↦ (continuousOn_const :
      ContinuousOn (fun _ : Fin 2 → ℝ ↦ fun i : Fin 2 ↦ G 0 i j) _))
    hh_diff (fun _ _ ↦ posDef_one_fin2) unitDiskTraj_mem_closedBall hc2 hstrat hsol
  exact ⟨A, c, f, G, H, cObj, h, κ, ε_cbf, η_l, η_h, τ, σ, x,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    hU_compact, unitDiskWitness_jump_at 2 h02, hh_diff, fun _ _ ↦ posDef_one_fin2,
    unitDiskTraj_mem_closedBall, hc2, hstrat, hsol, hmain.1, hmain.2.1, hmain.2.2⟩

end ComparisonAndWitnesses

end Papers.arxiv_2606_07892
