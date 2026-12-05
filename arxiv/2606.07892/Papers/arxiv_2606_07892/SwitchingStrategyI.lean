module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Chuanrui Jiang and Andrew Clark, "Verification Framework for the Union of Control Barrier
Functions", arXiv:2606.07892, https://arxiv.org/abs/2606.07892. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2606_07892.ForwardInvariance
public import Papers.arxiv_2606_07892.SwitchingDistance

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz

/-!
# Switching Strategy I: Dwell-Time Bounds, Repaired Theorem, and Counterexample

This module formalizes mode-switch transitions, the quantitative dwell-time engine, and
Switching Strategy I (`\label{sec:switching_policy_i}`,
lines 24–75 of `CBF_Union_Conditions.tex`) of Jiang and Clark,
*"Verification Framework for the Union of Control Barrier Functions"* (`arXiv:2606.07892v1`).

## Main declarations

* `IsModeSwitch`, `strategyIMargin`, `csSup_strategyIMargin_interior_le_iff`
* `isRightContinuousPiecewiseConstFiniteSwitches_of_dwell`, `exists_velocity_bound_on_compact`,
  `exists_family_lipschitzOnWith_of_contDiff`, `p1_1_of_admissible_dwell`
* `SatisfiesC1`, `IsStrategyISwitchValid`, `FollowsStrategyI`, `FollowsActiveStrategyI`,
  `exists_strategyISwitchValid_of_satisfiesC1`, `strategyI_dwell_time_ge`,
  `strategyI_satisfies_p1_1`, `thm_union_cbf_switching1_repaired`,
  `thm_union_cbf_switching1_counterexample`

## Source correspondence

* `\label{sec:switching_policy_i}` and `\label{thm:union-CBF-switching 1}`
  (`CBF_Union_Conditions.tex`, lines 24–75): `SatisfiesC1`, `IsStrategyISwitchValid`,
  `FollowsStrategyI`, `FollowsActiveStrategyI`, `exists_strategyISwitchValid_of_satisfiesC1`,
  `strategyI_dwell_time_ge`, `strategyI_satisfies_p1_1`, `thm_union_cbf_switching1_repaired`,
  `thm_union_cbf_switching1_counterexample`.

## Formalization Notes

* In `arXiv:2606.07892v1`, Section IV-A, `\label{thm:union-CBF-switching 1}`
  (`CBF_Union_Conditions.tex`, lines 40–48), the parameter assumption `0 < ε_cbf ≤ η_l < η_h`
  together with `C1-1`–`C1-2` and permissive Switching Strategy I (`S1-1`–`S1-3`) guarantees
  `P1-1` (`strategyI_satisfies_p1_1`), whereas `P1-2` need not hold because `C1-2` only provides
  a barrier with margin at least `ε_cbf ≤ η_l < η_h` (insufficient to trigger `S1-3`) and
  `S1-1`–`S1-3` alone do not prevent remaining in a mode whose margin drops to `0`.
  `thm_union_cbf_switching1_counterexample` exhibits a smooth two-dimensional polynomial
  counterexample satisfying all standing assumptions, while
  `exists_strategyISwitchValid_of_satisfiesC1` and `thm_union_cbf_switching1_repaired`
  establish target existence under `0 < η_l < η_h ≤ ε_cbf` and full `P1-1`, `P1-2`, and union
  forward invariance under active hysteresis (`FollowsActiveStrategyI`).
-/

@[expose] public section

open Filter Matrix Metric Set
open scoped NNReal Topology BigOperators

namespace Papers.arxiv_2606_07892

/-! ## 1. Mode Switches, Strategy Margins, and Dwell-Time Engine -/

section ModeSwitchAndMargin

/-- Mode switch of a switching signal `σ : ℝ → Fin N_h` at time `t > 0` from previous mode `p` to
new mode `p'`: `p ≠ p'`, `σ t = p'`, and `σ` equals `p` on some left open interval `(t - δ, t)`
with `δ > 0`. -/
def IsModeSwitch {N_h : ℕ} (σ : ℝ → Fin N_h) (t : ℝ) (p p' : Fin N_h) : Prop :=
  0 < t ∧ p ≠ p' ∧ σ t = p' ∧ ∃ δ > 0, ∀ s ∈ Ioo (t - δ) t, σ s = p

theorem isModeSwitch_def {N_h : ℕ} (σ : ℝ → Fin N_h) (t : ℝ) (p p' : Fin N_h) :
    IsModeSwitch σ t p p' =
      (0 < t ∧ p ≠ p' ∧ σ t = p' ∧ ∃ δ > 0, ∀ s ∈ Ioo (t - δ) t, σ s = p) := rfl

@[simp, grind =]
theorem isModeSwitch_iff {N_h : ℕ} {σ : ℝ → Fin N_h} {t : ℝ} {p p' : Fin N_h} :
    IsModeSwitch σ t p p' ↔
      0 < t ∧ p ≠ p' ∧ σ t = p' ∧ ∃ δ > 0, ∀ s ∈ Ioo (t - δ) t, σ s = p := Iff.rfl

/-- Every `IsModeSwitch` instant belongs to `jumpTimes σ`. -/
theorem IsModeSwitch.mem_jumpTimes {N_h : ℕ} {σ : ℝ → Fin N_h} {t : ℝ} {p p' : Fin N_h}
    (hsw : IsModeSwitch σ t p p') : t ∈ jumpTimes σ := by
  rcases hsw with ⟨ht_pos, hp_ne, hσt, δ₀, hδ₀, hleft⟩
  refine mem_jumpTimes_iff.mpr ⟨ht_pos, fun δ hδ ↦ ?_⟩
  let r : ℝ := min δ₀ δ
  have hr : 0 < r := lt_min hδ₀ hδ
  refine ⟨t - r / 2, ⟨by linarith [min_le_right δ₀ δ], by linarith⟩, ?_⟩
  rw [hleft _ ⟨by linarith [min_le_left δ₀ δ], by linarith⟩, hσt]
  exact hp_ne

/-- Uniqueness of the outgoing and incoming modes `(p, p')` at a mode switch `t`. -/
theorem IsModeSwitch.eq_of_isModeSwitch {N_h : ℕ} {σ : ℝ → Fin N_h} {t : ℝ}
    {p₁ p₁' p₂ p₂' : Fin N_h} (h₁ : IsModeSwitch σ t p₁ p₁') (h₂ : IsModeSwitch σ t p₂ p₂') :
    p₁ = p₂ ∧ p₁' = p₂' := by
  rcases h₁ with ⟨_, _, hσ₁, δ₁, hδ₁, hl₁⟩
  rcases h₂ with ⟨_, _, hσ₂, δ₂, hδ₂, hl₂⟩
  refine ⟨?_, hσ₁.symm.trans hσ₂⟩
  let r : ℝ := min δ₁ δ₂
  have hr : 0 < r := lt_min hδ₁ hδ₂
  exact (hl₁ (s := t - r / 2) ⟨by linarith [min_le_left δ₁ δ₂], by linarith⟩).symm.trans
    (hl₂ (s := t - r / 2) ⟨by linarith [min_le_right δ₁ δ₂], by linarith⟩)

/-- If `σ` takes the constant value `p` on `[a, t)` (`0 ≤ a < t`) and `σ t ≠ p`, then `σ` undergoes
a mode switch `IsModeSwitch σ t p (σ t)` at `t`. -/
theorem isModeSwitch_of_const_Ico {N_h : ℕ} {σ : ℝ → Fin N_h} {a t : ℝ} {p : Fin N_h}
    (ha : 0 ≤ a) (hat : a < t) (hconst : ∀ s ∈ Ico a t, σ s = p) (hne : σ t ≠ p) :
    IsModeSwitch σ t p (σ t) :=
  ⟨ha.trans_lt hat, hne.symm, rfl, t - a, sub_pos.mpr hat, fun s hs ↦
    hconst s ⟨by linarith [hs.1], hs.2⟩⟩

/-- Under `IsRightContinuousPiecewiseConstFiniteSwitches σ`, every `t ∈ jumpTimes σ` admits a
previous mode `p` satisfying `IsModeSwitch σ t p (σ t)`. -/
theorem IsRightContinuousPiecewiseConstFiniteSwitches.exists_isModeSwitch {N_h : ℕ}
    {σ : ℝ → Fin N_h} (hp11 : IsRightContinuousPiecewiseConstFiniteSwitches σ) {t : ℝ}
    (ht : t ∈ jumpTimes σ) : ∃ p : Fin N_h, IsModeSwitch σ t p (σ t) := by
  classical
  have ht_pos : 0 < t := (mem_jumpTimes_iff.mp ht).1
  obtain ⟨K, pts, h0, hlast, hmono, hconst⟩ :=
    isRightContinuousPiecewiseConstFiniteSwitches_iff.mp hp11 (t + 1) (by linarith)
  let S : Finset (Fin (K + 1)) := Finset.univ.filter fun k ↦ pts k.castSucc < t
  have h0_mem : (0 : Fin (K + 1)) ∈ S := by simp [S, Fin.castSucc_zero, h0, ht_pos]
  let k : Fin (K + 1) := S.max' ⟨0, h0_mem⟩
  have hk_lt : pts k.castSucc < t := (Finset.mem_filter.mp (S.max'_mem ⟨0, h0_mem⟩)).2
  have ht_le_succ : t ≤ pts k.succ := by
    by_cases hk_last : k = Fin.last K
    · rw [hk_last, Fin.succ_last, hlast]; linarith
    · have hk_val : k.val < K :=
        Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp k.isLt) fun heq ↦ hk_last (Fin.ext heq)
      let k' : Fin (K + 1) := ⟨k.val + 1, by omega⟩
      have hk'_not : k' ∉ S := fun hm ↦ not_le_of_gt (Nat.lt_succ_self k.val) (S.le_max' k' hm)
      rw [show k.succ = k'.castSucc from Fin.ext rfl]
      by_contra hgt; push Not at hgt
      exact hk'_not (Finset.mem_filter.mpr ⟨Finset.mem_univ k', hgt⟩)
  have hk_nonneg : 0 ≤ pts k.castSucc := h0 ▸ hmono.monotone (Fin.zero_le k.castSucc)
  rcases eq_or_lt_of_le ht_le_succ with heq_succ | hlt_succ
  · have hne : σ t ≠ σ (pts k.castSucc) := fun heq ↦
      (notMem_jumpTimes_iff_of_pos ht_pos).mpr
        ⟨t - pts k.castSucc, sub_pos.mpr hk_lt, fun s hs ↦ by
          rw [hconst k s ⟨by linarith [hs.1], heq_succ ▸ hs.2⟩, heq]⟩ ht
    exact ⟨σ (pts k.castSucc), isModeSwitch_of_const_Ico hk_nonneg hk_lt
      (fun s hs ↦ hconst k s ⟨hs.1, heq_succ ▸ hs.2⟩) hne⟩
  · exact False.elim ((notMem_jumpTimes_iff_of_pos ht_pos).mpr
      ⟨t - pts k.castSucc, sub_pos.mpr hk_lt, fun s hs ↦ by
        rw [hconst k s ⟨by linarith [hs.1], hs.2.trans hlt_succ⟩,
          hconst k t ⟨hk_lt.le, hlt_succ⟩]⟩ ht)

/-- Affine CBF safety margin $L_f h(x) + L_G h(x) \cdot u + \kappa h(x)$ at state `x` and control
input `u`. -/
noncomputable def strategyIMargin {n_x n_u : ℕ} (f : (Fin n_x → ℝ) → (Fin n_x → ℝ))
    (G : (Fin n_x → ℝ) → Matrix (Fin n_x) (Fin n_u) ℝ)
    (h : (Fin n_x → ℝ) → ℝ) (κ : ℝ) (x : Fin n_x → ℝ) (u : Fin n_u → ℝ) : ℝ :=
  lieDerivDrift f h x + lieDerivControl G h x ⬝ᵥ u + κ * h x

theorem strategyIMargin_def {n_x n_u : ℕ} (f : (Fin n_x → ℝ) → (Fin n_x → ℝ))
    (G : (Fin n_x → ℝ) → Matrix (Fin n_x) (Fin n_u) ℝ)
    (h : (Fin n_x → ℝ) → ℝ) (κ : ℝ) (x : Fin n_x → ℝ) (u : Fin n_u → ℝ) :
    strategyIMargin f G h κ x u =
      lieDerivDrift f h x + lieDerivControl G h x ⬝ᵥ u + κ * h x := rfl

@[simp, grind =]
theorem strategyIMargin_apply {n_x n_u : ℕ} (f : (Fin n_x → ℝ) → (Fin n_x → ℝ))
    (G : (Fin n_x → ℝ) → Matrix (Fin n_x) (Fin n_u) ℝ)
    (h : (Fin n_x → ℝ) → ℝ) (κ : ℝ) (x : Fin n_x → ℝ) (u : Fin n_u → ℝ) :
    strategyIMargin f G h κ x u =
      lieDerivDrift f h x + lieDerivControl G h x ⬝ᵥ u + κ * h x := rfl

/-- When `polyhedralControlSet A c` is bounded and has nonempty interior, the supremum formulation
$\sup_{u \in \mathrm{Int}(\mathcal{U})} (L_f h(x) + L_G h(x) \cdot u + \kappa h(x)) \le \eta_l$ is
equivalent to the universal bound across `interior (polyhedralControlSet A c)`. -/
theorem csSup_strategyIMargin_interior_le_iff {m n_x n_u : ℕ}
    {f : (Fin n_x → ℝ) → (Fin n_x → ℝ)} {G : (Fin n_x → ℝ) → Matrix (Fin n_x) (Fin n_u) ℝ}
    {A : Matrix (Fin m) (Fin n_u) ℝ} {c : Fin m → ℝ} {h : (Fin n_x → ℝ) → ℝ}
    {κ η_l : ℝ} {x : Fin n_x → ℝ}
    (hU_bdd : Bornology.IsBounded (polyhedralControlSet A c))
    (hU_int : (interior (polyhedralControlSet A c)).Nonempty) :
    sSup (strategyIMargin f G h κ x '' interior (polyhedralControlSet A c)) ≤ η_l ↔
      ∀ u ∈ interior (polyhedralControlSet A c), strategyIMargin f G h κ x u ≤ η_l := by
  obtain ⟨R, hsub⟩ := hU_bdd.subset_closedBall (0 : Fin n_u → ℝ)
  have hcont : Continuous (strategyIMargin f G h κ x) := by
    change Continuous fun u : Fin n_u → ℝ ↦
      lieDerivDrift f h x + (∑ j : Fin n_u, lieDerivControl G h x j * u j) + κ * h x
    exact (continuous_const.add
      (continuous_finsetSum _ fun j _ ↦ continuous_const.mul (continuous_apply j))).add
      continuous_const
  have hbdd : BddAbove (strategyIMargin f G h κ x '' interior (polyhedralControlSet A c)) :=
    ((isCompact_closedBall (0 : Fin n_u → ℝ) R).bddAbove_image hcont.continuousOn).mono
      (image_mono (interior_subset.trans hsub))
  rw [csSup_le_iff hbdd (hU_int.image _)]
  simp only [mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]

private lemma sInf_changeSet_props {N_h : ℕ} {σ : ℝ → Fin N_h} {a : ℝ} (ha : 0 ≤ a)
    (hrc : ∀ t ≥ (0 : ℝ), ContinuousWithinAt σ (Ici t) t)
    (hne : ({s : ℝ | a < s ∧ σ s ≠ σ a}).Nonempty) :
    let b := sInf {s : ℝ | a < s ∧ σ s ≠ σ a}
    a < b ∧ (∀ s ∈ Ico a b, σ s = σ a) ∧ σ b ≠ σ a ∧ IsModeSwitch σ b (σ a) (σ b) := by
  intro b
  have hbdd : BddBelow {s : ℝ | a < s ∧ σ s ≠ σ a} := ⟨a, fun _ hs ↦ hs.1.le⟩
  obtain ⟨δ₁, hδ₁, hconst_a⟩ := continuousWithinAt_Ici_iff_const_Ico.mp (hrc a ha)
  have hab : a < b := by
    have hle : a + δ₁ ≤ b := le_csInf hne fun s hs ↦ by
      by_contra hlt; push Not at hlt; exact hs.2 (hconst_a s ⟨hs.1.le, hlt⟩)
    linarith
  have hconst_ab : ∀ s ∈ Ico a b, σ s = σ a := fun s hs ↦ by
    rcases eq_or_lt_of_le hs.1 with rfl | hgt
    · rfl
    · by_contra hneq; linarith [csInf_le hbdd ⟨hgt, hneq⟩, hs.2]
  have hne_b : σ b ≠ σ a := fun heq ↦ by
    obtain ⟨δ₂, hδ₂, hconst_b⟩ := continuousWithinAt_Ici_iff_const_Ico.mp (hrc b (ha.trans hab.le))
    have hle : b + δ₂ ≤ b := le_csInf hne fun s hs ↦ by
      by_contra hlt; push Not at hlt
      exact hs.2 ((hconst_b s ⟨csInf_le hbdd hs, hlt⟩).trans heq)
    linarith
  exact ⟨hab, hconst_ab, hne_b, isModeSwitch_of_const_Ico ha hab hconst_ab hne_b⟩

/-- Right-continuous switching signals with uniform positive dwell time between mode switches
have finitely many switches on every compact horizon `[0, T]`. -/
theorem isRightContinuousPiecewiseConstFiniteSwitches_of_dwell {N_h : ℕ}
    {σ : ℝ → Fin N_h} {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hrc : ∀ t ≥ (0 : ℝ), ContinuousWithinAt σ (Ici t) t)
    (hdwell : ∀ t₁ t₂ : ℝ, 0 < t₁ → t₁ < t₂ →
      (∃ p₀, IsModeSwitch σ t₁ p₀ (σ t₁)) →
      (∀ s ∈ Ico t₁ t₂, σ s = σ t₁) → σ t₂ ≠ σ t₁ → δ₀ ≤ t₂ - t₁) :
    IsRightContinuousPiecewiseConstFiniteSwitches σ := by
  classical
  let E : ℝ → Set ℝ := fun a ↦ {s : ℝ | a < s ∧ σ s ≠ σ a}
  let step : ℝ → ℝ := fun a ↦ if (E a).Nonempty then sInf (E a) else a + max 1 δ₀
  have hstep : ∀ a ≥ (0 : ℝ), a < step a ∧ ∀ s ∈ Ico a (step a), σ s = σ a := by
    intro a ha
    by_cases hne : (E a).Nonempty
    · have hp := sInf_changeSet_props ha hrc hne
      simpa [step, hne] using
        (show a < sInf (E a) ∧ ∀ s ∈ Ico a (sInf (E a)), σ s = σ a from ⟨hp.1, hp.2.1⟩)
    · simp only [step, hne, ↓reduceIte]
      refine ⟨by linarith [le_max_left (1 : ℝ) δ₀], fun s hs ↦ ?_⟩
      rcases eq_or_lt_of_le hs.1 with rfl | hgt
      · rfl
      · by_contra hneq; exact hne ⟨s, hgt, hneq⟩
  let seq : ℕ → ℝ := fun n ↦ Nat.rec 0 (fun _ a ↦ step a) n
  have hseq_nonneg : ∀ n, 0 ≤ seq n := fun n ↦ by
    induction n with
    | zero => exact le_rfl
    | succ n ih => exact ih.trans (hstep (seq n) ih).1.le
  have hseq_lt : ∀ n, seq n < seq (n + 1) := fun n ↦ (hstep (seq n) (hseq_nonneg n)).1
  have hseq_const : ∀ n, ∀ s ∈ Ico (seq n) (seq (n + 1)), σ s = σ (seq n) :=
    fun n ↦ (hstep (seq n) (hseq_nonneg n)).2
  have hgrow : ∀ k : ℕ, δ₀ ≤ seq (k + 2) - seq (k + 1) := fun k ↦ by
    by_cases hne1 : (E (seq (k + 1))).Nonempty
    · have hp1 := sInf_changeSet_props (hseq_nonneg (k + 1)) hrc hne1
      have h_eq2 : seq (k + 2) = sInf (E (seq (k + 1))) := by simp [seq, step, hne1]
      rw [h_eq2]
      have hne0 : (E (seq k)).Nonempty := by
        by_contra hempty
        have hconst_all : ∀ r > seq k, σ r = σ (seq k) := fun r hr ↦ by
          by_contra hneq; exact hempty ⟨r, hr, hneq⟩
        exact hp1.2.2.1 ((hconst_all _ ((hseq_lt k).trans hp1.1)).trans
          (hconst_all _ (hseq_lt k)).symm)
      have hp0 := sInf_changeSet_props (hseq_nonneg k) hrc hne0
      have h_eq1 : seq (k + 1) = sInf (E (seq k)) := by simp [seq, step, hne0]
      exact hdwell (seq (k + 1)) (sInf (E (seq (k + 1)))) ((hseq_nonneg k).trans_lt (hseq_lt k))
        hp1.1 ⟨σ (seq k), h_eq1 ▸ hp0.2.2.2⟩ hp1.2.1 hp1.2.2.1
    · have h_eq2 : seq (k + 2) = seq (k + 1) + max 1 δ₀ := by simp [seq, step, hne1]
      rw [h_eq2]; linarith [le_max_right (1 : ℝ) δ₀]
  have hseq_lb : ∀ k : ℕ, seq 1 + (k : ℝ) * δ₀ ≤ seq (k + 1) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => have hg := hgrow k; push_cast; linarith
  refine isRightContinuousPiecewiseConstFiniteSwitches_of_finite_jumpSet hrc fun T hT ↦ ?_
  let N : ℕ := ⌊T / δ₀⌋₊ + 1
  have hT_lt : T < seq (N + 1) := by
    have h1_pos : 0 < seq 1 := hseq_lt 0
    have hfloor : T / δ₀ < (N : ℝ) := by dsimp only [N]; push_cast; exact Nat.lt_floor_add_one _
    have hN_gt : T < (N : ℝ) * δ₀ := (div_lt_iff₀ hδ₀).mp hfloor
    linarith [hseq_lb N]
  refine ((Finset.range (N + 1)).image seq).finite_toSet.subset ?_
  rintro t ⟨ht_jump, ht_pos, ht_lt_T⟩
  have hex_idx : ∀ m ≤ N, t < seq (m + 1) → ∃ k ≤ m, seq k ≤ t ∧ t < seq (k + 1) := by
    intro m
    induction m with
    | zero => intro _ h1; exact ⟨0, le_rfl, ht_pos.le, h1⟩
    | succ m ih =>
      intro hm h2
      by_cases hle : seq (m + 1) ≤ t
      · exact ⟨m + 1, le_rfl, hle, h2⟩
      · obtain ⟨k, hk_le_m, hsk, hsk1⟩ := ih (Nat.le_of_succ_le hm) (not_le.mp hle)
        exact ⟨k, hk_le_m.trans (Nat.le_succ m), hsk, hsk1⟩
  obtain ⟨k, hk_le_N, hk_le, ht_lt_succ⟩ := hex_idx N le_rfl (ht_lt_T.trans hT_lt)
  have hk_range : k < N + 1 := Nat.lt_succ_of_le hk_le_N
  rcases eq_or_lt_of_le hk_le with heq | hgt
  · subst heq
    exact Finset.mem_coe.mpr (Finset.mem_image_of_mem seq (Finset.mem_range.mpr hk_range))
  · exact False.elim ((notMem_jumpTimes_iff_of_pos ht_pos).mpr
      ⟨t - seq k, sub_pos.mpr hgt, fun s hs ↦ by
        rw [hseq_const k s ⟨by linarith [hs.1], hs.2.trans ht_lt_succ⟩,
          hseq_const k t ⟨hgt.le, ht_lt_succ⟩]⟩ ht_jump)

private lemma exists_bound_on_compact {E F : Type*} [PseudoMetricSpace E]
    [SeminormedAddCommGroup F] {R : Set E} {g : E → F}
    (hR : IsCompact R) (hg : ContinuousOn g R) :
    ∃ M : ℝ≥0, ∀ x ∈ R, ‖g x‖ ≤ M := by
  obtain ⟨C, hC⟩ := hR.bddAbove_image hg.norm
  exact ⟨⟨max C 0, le_max_right _ _⟩, fun x hx ↦
    (hC (mem_image_of_mem _ hx)).trans (le_max_left _ _)⟩

/-- Uniform norm bound on `controlAffineRHS f G x u` over compact sets `R` and `U`. -/
theorem exists_velocity_bound_on_compact {n_x n_u : ℕ}
    {f : (Fin n_x → ℝ) → (Fin n_x → ℝ)} {G : (Fin n_x → ℝ) → Matrix (Fin n_x) (Fin n_u) ℝ}
    {R : Set (Fin n_x → ℝ)} {U : Set (Fin n_u → ℝ)}
    (hR : IsCompact R) (hU : IsCompact U) (hf : ContinuousOn f R)
    (hG : ∀ j : Fin n_u, ContinuousOn (fun z i ↦ G z i j) R) :
    ∃ D : ℝ, 0 < D ∧ ∀ x ∈ R, ∀ u ∈ U, ‖controlAffineRHS f G x u‖ ≤ D := by
  obtain ⟨Mf, hMf⟩ := exists_bound_on_compact hR hf
  obtain ⟨Mu, hMu⟩ := exists_bound_on_compact hU continuousOn_id
  choose MG hMG using fun j ↦ exists_bound_on_compact hR (hG j)
  let D : ℝ := (Mf : ℝ) + (∑ j : Fin n_u, (MG j : ℝ) * (Mu : ℝ)) + 1
  refine ⟨D, by positivity, fun x hx u hu ↦ ?_⟩
  have hGu : G x *ᵥ u = ∑ j : Fin n_u, u j • (fun i ↦ G x i j) := by
    ext i; simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      mul_comm]
  rw [controlAffineRHS_def, hGu]
  calc ‖f x + ∑ j : Fin n_u, u j • (fun i ↦ G x i j)‖
      ≤ ‖f x‖ + ∑ j : Fin n_u, ‖u j • (fun i ↦ G x i j)‖ :=
        (norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
    _ ≤ (Mf : ℝ) + ∑ j : Fin n_u, (MG j : ℝ) * (Mu : ℝ) := by
        refine add_le_add (hMf x hx) (Finset.sum_le_sum fun j _ ↦ ?_)
        rw [norm_smul, Real.norm_eq_abs, mul_comm]
        exact mul_le_mul (hMG j x hx) ((norm_le_pi_norm u j).trans (hMu u hu))
          (abs_nonneg _) (by positivity)
    _ ≤ D := by dsimp only [D]; linarith

private lemma lipschitzOnWith_clm_apply {E F G : Type*} [SeminormedAddCommGroup E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {R : Set E} {L : E → F →L[ℝ] G} {v : E → F} {KL Kv ML Mv : ℝ≥0}
    (hL : LipschitzOnWith KL L R) (hv : LipschitzOnWith Kv v R)
    (hML : ∀ x ∈ R, ‖L x‖ ≤ ML) (hMv : ∀ x ∈ R, ‖v x‖ ≤ Mv) :
    LipschitzOnWith (ML * Kv + KL * Mv) (fun x ↦ L x (v x)) R := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  rw [dist_eq_norm]
  have hdecomp : L x (v x) - L y (v y) = L x (v x - v y) + (L x - L y) (v y) := by simp [map_sub]
  calc ‖L x (v x) - L y (v y)‖
      ≤ ‖L x‖ * ‖v x - v y‖ + ‖L x - L y‖ * ‖v y‖ :=
        (hdecomp ▸ norm_add_le _ _).trans
          (add_le_add (ContinuousLinearMap.le_opNorm _ _) (ContinuousLinearMap.le_opNorm _ _))
    _ ≤ (ML : ℝ) * ((Kv : ℝ) * dist x y) + ((KL : ℝ) * dist x y) * (Mv : ℝ) := by
        gcongr
        · exact hML x hx
        · simpa [dist_eq_norm] using hv.dist_le_mul x hx y hy
        · simpa [dist_eq_norm] using hL.dist_le_mul x hx y hy
        · exact hMv y hy
    _ = ↑(ML * Kv + KL * Mv) * dist x y := by push_cast; ring

private lemma exists_strategyIMargin_lipschitzOnWith {n_x n_u N_h : ℕ}
    {f : (Fin n_x → ℝ) → (Fin n_x → ℝ)} {G : (Fin n_x → ℝ) → Matrix (Fin n_x) (Fin n_u) ℝ}
    {h : Fin N_h → (Fin n_x → ℝ) → ℝ} {κ : ℝ}
    {R : Set (Fin n_x → ℝ)} {U : Set (Fin n_u → ℝ)}
    (hR : IsCompact R) (hU : IsCompact U)
    (hf : LocallyLipschitzOn R f) (hG : ∀ j : Fin n_u, LocallyLipschitzOn R (fun z i ↦ G z i j))
    (hh : ∀ p, ContDiff ℝ 1 (h p)) (hdh : ∀ p, LocallyLipschitzOn R (fderiv ℝ (h p))) :
    ∃ L : ℝ≥0, 0 < (L : ℝ) ∧ ∀ (p : Fin N_h) (u : Fin n_u → ℝ), u ∈ U →
      LipschitzOnWith L (fun z ↦ strategyIMargin f G (h p) κ z u) R := by
  obtain ⟨Kf, hKf⟩ := hf.exists_lipschitzOnWith_of_compact hR
  obtain ⟨Mf, hMf⟩ := exists_bound_on_compact hR hf.continuousOn
  obtain ⟨Mu, hMu⟩ := exists_bound_on_compact hU continuousOn_id
  choose KG hKG using fun j ↦ (hG j).exists_lipschitzOnWith_of_compact hR
  choose MG hMG using fun j ↦ exists_bound_on_compact hR (hG j).continuousOn
  choose Kh hKh using fun p ↦
    ((hh p).locallyLipschitz.locallyLipschitzOn (s := R)).exists_lipschitzOnWith_of_compact hR
  choose Kdh hKdh using fun p ↦ (hdh p).exists_lipschitzOnWith_of_compact hR
  choose Mdh hMdh using fun p ↦ exists_bound_on_compact hR (hdh p).continuousOn
  let Kκ : ℝ≥0 := ⟨|κ|, abs_nonneg κ⟩
  let Lp : Fin N_h → ℝ≥0 := fun p ↦
    (Mdh p * Kf + Kdh p * Mf) + (∑ j : Fin n_u, (Mdh p * KG j + Kdh p * MG j) * Mu) + Kκ * Kh p
  let L : ℝ≥0 := Finset.univ.sup Lp + 1
  refine ⟨L, by positivity, fun p u hu ↦ LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  have hdrift_lip := lipschitzOnWith_clm_apply (hKdh p) hKf (hMdh p) hMf
  have hctrl_lip := fun j ↦ lipschitzOnWith_clm_apply (hKdh p) (hKG j) (hMdh p) (hMG j)
  rw [Real.dist_eq, strategyIMargin_apply, strategyIMargin_apply]
  have hsplit : (lieDerivDrift f (h p) x + lieDerivControl G (h p) x ⬝ᵥ u + κ * h p x) -
      (lieDerivDrift f (h p) y + lieDerivControl G (h p) y ⬝ᵥ u + κ * h p y) =
      (lieDerivDrift f (h p) x - lieDerivDrift f (h p) y) +
        (∑ j : Fin n_u, (lieDerivControl G (h p) x j - lieDerivControl G (h p) y j) * u j) +
        κ * (h p x - h p y) := by
    simp only [dotProduct, sub_mul, Finset.sum_sub_distrib]; ring
  rw [hsplit]
  have h1 : |lieDerivDrift f (h p) x - lieDerivDrift f (h p) y| ≤
      ↑(Mdh p * Kf + Kdh p * Mf) * dist x y := by
    simpa [Real.dist_eq] using hdrift_lip.dist_le_mul x hx y hy
  have h2 : |∑ j : Fin n_u, (lieDerivControl G (h p) x j - lieDerivControl G (h p) y j) * u j| ≤
      (∑ j : Fin n_u, ↑((Mdh p * KG j + Kdh p * MG j) * Mu)) * dist x y := by
    calc |∑ j : Fin n_u, (lieDerivControl G (h p) x j - lieDerivControl G (h p) y j) * u j|
        ≤ ∑ j : Fin n_u, |(lieDerivControl G (h p) x j - lieDerivControl G (h p) y j) * u j| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin n_u, (↑(Mdh p * KG j + Kdh p * MG j) * dist x y) * (Mu : ℝ) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [abs_mul]
          exact mul_le_mul (by simpa [Real.dist_eq] using (hctrl_lip j).dist_le_mul x hx y hy)
            ((norm_le_pi_norm u j).trans (hMu u hu)) (abs_nonneg _) (by positivity)
      _ = (∑ j : Fin n_u, ↑((Mdh p * KG j + Kdh p * MG j) * Mu)) * dist x y := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_; push_cast; ring
  have h3 : |κ * (h p x - h p y)| ≤ ↑(Kκ * Kh p) * dist x y := by
    rw [abs_mul, NNReal.coe_mul, show |κ| = (Kκ : ℝ) from rfl, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by simpa [Real.dist_eq] using (hKh p).dist_le_mul x hx y hy)
      Kκ.2
  have hLp_le : (Lp p : ℝ) ≤ (L : ℝ) :=
    mod_cast (Finset.le_sup (Finset.mem_univ p)).trans le_self_add
  calc |(lieDerivDrift f (h p) x - lieDerivDrift f (h p) y) +
          (∑ j : Fin n_u, (lieDerivControl G (h p) x j - lieDerivControl G (h p) y j) * u j) +
          κ * (h p x - h p y)|
      ≤ |lieDerivDrift f (h p) x - lieDerivDrift f (h p) y| +
          |∑ j : Fin n_u, (lieDerivControl G (h p) x j - lieDerivControl G (h p) y j) * u j| +
          |κ * (h p x - h p y)| := (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ (Lp p : ℝ) * dist x y :=
        (add_le_add (add_le_add h1 h2) h3).trans_eq (by dsimp only [Lp]; push_cast; ring)
    _ ≤ (L : ℝ) * dist x y := mul_le_mul_of_nonneg_right hLp_le dist_nonneg

/-- Uniform Lipschitz constant on a compact set `R` for a finite family of `C^1` barriers. -/
theorem exists_family_lipschitzOnWith_of_contDiff {n_x N_h : ℕ}
    {h : Fin N_h → (Fin n_x → ℝ) → ℝ} {R : Set (Fin n_x → ℝ)}
    (hR : IsCompact R) (hh : ∀ p, ContDiff ℝ 1 (h p)) :
    ∃ L_h : ℝ≥0, 0 < (L_h : ℝ) ∧ ∀ p : Fin N_h, LipschitzOnWith L_h (h p) R := by
  choose Kh hKh using fun p ↦
    ((hh p).locallyLipschitz.locallyLipschitzOn (s := R)).exists_lipschitzOnWith_of_compact hR
  let L_h : ℝ≥0 := Finset.univ.sup Kh + 1
  exact ⟨L_h, by positivity, fun p ↦ (hKh p).weaken
    ((Finset.le_sup (Finset.mem_univ p)).trans (le_add_of_nonneg_right zero_le_one))⟩

/-- General dwell-time bridge establishing `IsRightContinuousPiecewiseConstFiniteSwitches σ`. -/
theorem p1_1_of_admissible_dwell {m n_x n_u N_h : ℕ}
    {f : (Fin n_x → ℝ) → (Fin n_x → ℝ)} {G : (Fin n_x → ℝ) → Matrix (Fin n_x) (Fin n_u) ℝ}
    {A : Matrix (Fin m) (Fin n_u) ℝ} {c : Fin m → ℝ}
    {R : Set (Fin n_x → ℝ)} {σ : ℝ → Fin N_h} {x : ℝ → Fin n_x → ℝ} {η_l η_h D : ℝ}
    {L : ℝ≥0} (hη : η_l < η_h) (hL_pos : 0 < (L : ℝ)) (hD_pos : 0 < D)
    (hrc : ∀ t ≥ (0 : ℝ), ContinuousWithinAt σ (Ici t) t)
    (hxR : ∀ t ≥ (0 : ℝ), x t ∈ R)
    (hvel : ∀ z ∈ R, ∀ u ∈ polyhedralControlSet A c, ‖controlAffineRHS f G z u‖ ≤ D)
    (hdyn : ∃ u : ℝ → Fin n_u → ℝ, ∀ t > (0 : ℝ), t ∉ jumpTimes σ →
      u t ∈ polyhedralControlSet A c ∧ HasDerivAt x (controlAffineRHS f G (x t) (u t)) t)
    (hgap : ∀ t₁ t₂ : ℝ, 0 < t₁ → t₁ < t₂ →
      (∃ p₀, IsModeSwitch σ t₁ p₀ (σ t₁)) →
      (∀ s ∈ Ico t₁ t₂, σ s = σ t₁) → σ t₂ ≠ σ t₁ →
      (∀ t ∈ Ioo t₁ t₂, ∃ v, HasDerivAt x v t ∧ ‖v‖ ≤ D) →
      (η_h - η_l) / (D * (L : ℝ)) ≤ t₂ - t₁) :
    IsRightContinuousPiecewiseConstFiniteSwitches σ := by
  obtain ⟨u, hu⟩ := hdyn
  refine isRightContinuousPiecewiseConstFiniteSwitches_of_dwell
    (div_pos (sub_pos.mpr hη) (mul_pos hD_pos hL_pos)) hrc fun t₁ t₂ ht₁ ht₁₂ hsw hconst hne₂ ↦
    hgap t₁ t₂ ht₁ ht₁₂ hsw hconst hne₂ fun t ht ↦ ?_
  have ht_pos : 0 < t := ht₁.trans ht.1
  have hnj : t ∉ jumpTimes σ := (notMem_jumpTimes_iff_of_pos ht_pos).mpr
    ⟨t - t₁, sub_pos.mpr ht.1, fun s hs ↦ by
      rw [hconst s ⟨by linarith [hs.1], hs.2.trans ht.2⟩, hconst t ⟨ht.1.le, ht.2⟩]⟩
  obtain ⟨hut, hdt⟩ := hu t ht_pos hnj
  exact ⟨controlAffineRHS f G (x t) (u t), hdt, hvel (x t) (hxR t ht_pos.le) (u t) hut⟩

end ModeSwitchAndMargin

/-! ## 2. Switching Strategy I: Dwell Time, Repaired Theorem, and Counterexample -/

section StrategyI

/-- **Union-CBF Condition C1 (`C1-1` and `C1-2`)**: at every `x ∈ unionSafeSet h`, there exist a
barrier index `p : Fin N_h` and an interior control input
`u ∈ interior (polyhedralControlSet A c)` satisfying `0 ≤ h p x` and
`ε_cbf ≤ L_f h_p(x) + L_G h_p(x) ⬝ᵥ u + κ * h p x`. -/
def SatisfiesC1 {m n_x n_u N_h : ℕ}
    (f : (Fin n_x → ℝ) → (Fin n_x → ℝ)) (G : (Fin n_x → ℝ) → Matrix (Fin n_x) (Fin n_u) ℝ)
    (A : Matrix (Fin m) (Fin n_u) ℝ) (c : Fin m → ℝ)
    (h : Fin N_h → (Fin n_x → ℝ) → ℝ) (κ ε_cbf : ℝ) : Prop :=
  ∀ x ∈ unionSafeSet h, ∃ p : Fin N_h, ∃ u ∈ interior (polyhedralControlSet A c),
    0 ≤ h p x ∧
      ε_cbf ≤ lieDerivDrift f (h p) x + lieDerivControl G (h p) x ⬝ᵥ u + κ * h p x

theorem satisfiesC1_def {m n_x n_u N_h : ℕ}
    (f : (Fin n_x → ℝ) → (Fin n_x → ℝ)) (G : (Fin n_x → ℝ) → Matrix (Fin n_x) (Fin n_u) ℝ)
    (A : Matrix (Fin m) (Fin n_u) ℝ) (c : Fin m → ℝ)
    (h : Fin N_h → (Fin n_x → ℝ) → ℝ) (κ ε_cbf : ℝ) :
    SatisfiesC1 f G A c h κ ε_cbf =
      (∀ x ∈ unionSafeSet h, ∃ p : Fin N_h, ∃ u ∈ interior (polyhedralControlSet A c),
        0 ≤ h p x ∧
          ε_cbf ≤ lieDerivDrift f (h p) x + lieDerivControl G (h p) x ⬝ᵥ u + κ * h p x) := rfl

@[simp, grind =]
theorem satisfiesC1_iff {m n_x n_u N_h : ℕ}
    {f : (Fin n_x → ℝ) → (Fin n_x → ℝ)} {G : (Fin n_x → ℝ) → Matrix (Fin n_x) (Fin n_u) ℝ}
    {A : Matrix (Fin m) (Fin n_u) ℝ} {c : Fin m → ℝ}
    {h : Fin N_h → (Fin n_x → ℝ) → ℝ} {κ ε_cbf : ℝ} :
    SatisfiesC1 f G A c h κ ε_cbf ↔
      ∀ x ∈ unionSafeSet h, ∃ p : Fin N_h, ∃ u ∈ interior (polyhedralControlSet A c),
        0 ≤ h p x ∧
          ε_cbf ≤ lieDerivDrift f (h p) x + lieDerivControl G (h p) x ⬝ᵥ u + κ * h p x :=
  Iff.rfl

/-- Pointwise switching conditions `S1-1`, `S1-2`, and `S1-3` for Switching Strategy I at state `z`
from outgoing mode `p` to incoming mode `p'`. -/
def IsStrategyISwitchValid {m n_x n_u N_h : ℕ}
    (f : (Fin n_x → ℝ) → (Fin n_x → ℝ)) (G : (Fin n_x → ℝ) → Matrix (Fin n_x) (Fin n_u) ℝ)
    (A : Matrix (Fin m) (Fin n_u) ℝ) (c : Fin m → ℝ)
    (h : Fin N_h → (Fin n_x → ℝ) → ℝ) (κ η_l η_h : ℝ)
    (p p' : Fin N_h) (z : Fin n_x → ℝ) : Prop :=
  (0 ≤ h p z ∧ 0 ≤ h p' z) ∧
    (∀ u ∈ interior (polyhedralControlSet A c),
      lieDerivDrift f (h p) z + lieDerivControl G (h p) z ⬝ᵥ u + κ * h p z ≤ η_l) ∧
    (∃ u ∈ interior (polyhedralControlSet A c),
      η_h ≤ lieDerivDrift f (h p') z + lieDerivControl G (h p') z ⬝ᵥ u + κ * h p' z)

theorem isStrategyISwitchValid_def {m n_x n_u N_h : ℕ}
    (f : (Fin n_x → ℝ) → (Fin n_x → ℝ)) (G : (Fin n_x → ℝ) → Matrix (Fin n_x) (Fin n_u) ℝ)
    (A : Matrix (Fin m) (Fin n_u) ℝ) (c : Fin m → ℝ)
    (h : Fin N_h → (Fin n_x → ℝ) → ℝ) (κ η_l η_h : ℝ)
    (p p' : Fin N_h) (z : Fin n_x → ℝ) :
    IsStrategyISwitchValid f G A c h κ η_l η_h p p' z =
      ((0 ≤ h p z ∧ 0 ≤ h p' z) ∧
        (∀ u ∈ interior (polyhedralControlSet A c),
          lieDerivDrift f (h p) z + lieDerivControl G (h p) z ⬝ᵥ u + κ * h p z ≤ η_l) ∧
        (∃ u ∈ interior (polyhedralControlSet A c),
          η_h ≤ lieDerivDrift f (h p') z + lieDerivControl G (h p') z ⬝ᵥ u + κ * h p' z)) := rfl

@[simp, grind =]
theorem isStrategyISwitchValid_iff {m n_x n_u N_h : ℕ}
    {f : (Fin n_x → ℝ) → (Fin n_x → ℝ)} {G : (Fin n_x → ℝ) → Matrix (Fin n_x) (Fin n_u) ℝ}
    {A : Matrix (Fin m) (Fin n_u) ℝ} {c : Fin m → ℝ}
    {h : Fin N_h → (Fin n_x → ℝ) → ℝ} {κ η_l η_h : ℝ}
    {p p' : Fin N_h} {z : Fin n_x → ℝ} :
    IsStrategyISwitchValid f G A c h κ η_l η_h p p' z ↔
      (0 ≤ h p z ∧ 0 ≤ h p' z) ∧
        (∀ u ∈ interior (polyhedralControlSet A c),
          lieDerivDrift f (h p) z + lieDerivControl G (h p) z ⬝ᵥ u + κ * h p z ≤ η_l) ∧
        (∃ u ∈ interior (polyhedralControlSet A c),
          η_h ≤ lieDerivDrift f (h p') z + lieDerivControl G (h p') z ⬝ᵥ u + κ * h p' z) :=
  Iff.rfl

/-- Characterization of `IsStrategyISwitchValid` via `sSup` on bounded admissible control sets with
nonempty interior, matching the displayed supremum in `S1-2`. -/
theorem isStrategyISwitchValid_iff_csSup {m n_x n_u N_h : ℕ}
    {f : (Fin n_x → ℝ) → (Fin n_x → ℝ)} {G : (Fin n_x → ℝ) → Matrix (Fin n_x) (Fin n_u) ℝ}
    {A : Matrix (Fin m) (Fin n_u) ℝ} {c : Fin m → ℝ}
    {h : Fin N_h → (Fin n_x → ℝ) → ℝ} {κ η_l η_h : ℝ}
    {p p' : Fin N_h} {z : Fin n_x → ℝ}
    (hU_bdd : Bornology.IsBounded (polyhedralControlSet A c))
    (hU_int : (interior (polyhedralControlSet A c)).Nonempty) :
    IsStrategyISwitchValid f G A c h κ η_l η_h p p' z ↔
      (0 ≤ h p z ∧ 0 ≤ h p' z) ∧
        sSup (strategyIMargin f G (h p) κ z '' interior (polyhedralControlSet A c)) ≤ η_l ∧
        (∃ u ∈ interior (polyhedralControlSet A c),
          η_h ≤ strategyIMargin f G (h p') κ z u) := by
  rw [isStrategyISwitchValid_iff, csSup_strategyIMargin_interior_le_iff hU_bdd hU_int]
  rfl

/-- **Switching Strategy I (`FollowsStrategyI`)**: `σ` is right-continuous on `[0, ∞)`, starts in
the zero-superlevel set `0 ≤ h (σ 0) (x 0)`, and obeys `S1-1`–`S1-3`
(`IsStrategyISwitchValid`) at every mode switch `IsModeSwitch σ t p p'`. -/
def FollowsStrategyI {m n_x n_u N_h : ℕ}
    (f : (Fin n_x → ℝ) → (Fin n_x → ℝ)) (G : (Fin n_x → ℝ) → Matrix (Fin n_x) (Fin n_u) ℝ)
    (A : Matrix (Fin m) (Fin n_u) ℝ) (c : Fin m → ℝ)
    (h : Fin N_h → (Fin n_x → ℝ) → ℝ) (κ η_l η_h : ℝ)
    (σ : ℝ → Fin N_h) (x : ℝ → Fin n_x → ℝ) : Prop :=
  (∀ t ≥ (0 : ℝ), ContinuousWithinAt σ (Ici t) t) ∧
    0 ≤ h (σ 0) (x 0) ∧
    ∀ t p p', IsModeSwitch σ t p p' →
      IsStrategyISwitchValid f G A c h κ η_l η_h p p' (x t)

theorem followsStrategyI_def {m n_x n_u N_h : ℕ}
    (f : (Fin n_x → ℝ) → (Fin n_x → ℝ)) (G : (Fin n_x → ℝ) → Matrix (Fin n_x) (Fin n_u) ℝ)
    (A : Matrix (Fin m) (Fin n_u) ℝ) (c : Fin m → ℝ)
    (h : Fin N_h → (Fin n_x → ℝ) → ℝ) (κ η_l η_h : ℝ)
    (σ : ℝ → Fin N_h) (x : ℝ → Fin n_x → ℝ) :
    FollowsStrategyI f G A c h κ η_l η_h σ x =
      ((∀ t ≥ (0 : ℝ), ContinuousWithinAt σ (Ici t) t) ∧
        0 ≤ h (σ 0) (x 0) ∧
        ∀ t p p', IsModeSwitch σ t p p' →
          IsStrategyISwitchValid f G A c h κ η_l η_h p p' (x t)) := rfl

@[simp, grind =]
theorem followsStrategyI_iff {m n_x n_u N_h : ℕ}
    {f : (Fin n_x → ℝ) → (Fin n_x → ℝ)} {G : (Fin n_x → ℝ) → Matrix (Fin n_x) (Fin n_u) ℝ}
    {A : Matrix (Fin m) (Fin n_u) ℝ} {c : Fin m → ℝ}
    {h : Fin N_h → (Fin n_x → ℝ) → ℝ} {κ η_l η_h : ℝ}
    {σ : ℝ → Fin N_h} {x : ℝ → Fin n_x → ℝ} :
    FollowsStrategyI f G A c h κ η_l η_h σ x ↔
      (∀ t ≥ (0 : ℝ), ContinuousWithinAt σ (Ici t) t) ∧
        0 ≤ h (σ 0) (x 0) ∧
        ∀ t p p', IsModeSwitch σ t p p' →
          IsStrategyISwitchValid f G A c h κ η_l η_h p p' (x t) := Iff.rfl

/-- **Active-hysteresis Switching Strategy I (`FollowsActiveStrategyI`)**: `σ` follows
`FollowsStrategyI` and switches before the active barrier's interior safety margin drops below
`η_l`, maintaining an interior control input with margin at least `η_l` at all `t ≥ 0`. -/
def FollowsActiveStrategyI {m n_x n_u N_h : ℕ}
    (f : (Fin n_x → ℝ) → (Fin n_x → ℝ)) (G : (Fin n_x → ℝ) → Matrix (Fin n_x) (Fin n_u) ℝ)
    (A : Matrix (Fin m) (Fin n_u) ℝ) (c : Fin m → ℝ)
    (h : Fin N_h → (Fin n_x → ℝ) → ℝ) (κ η_l η_h : ℝ)
    (σ : ℝ → Fin N_h) (x : ℝ → Fin n_x → ℝ) : Prop :=
  FollowsStrategyI f G A c h κ η_l η_h σ x ∧
    ∀ t ≥ (0 : ℝ), ∃ u ∈ interior (polyhedralControlSet A c),
      η_l ≤ lieDerivDrift f (h (σ t)) (x t) + lieDerivControl G (h (σ t)) (x t) ⬝ᵥ u +
        κ * h (σ t) (x t)

theorem followsActiveStrategyI_def {m n_x n_u N_h : ℕ}
    (f : (Fin n_x → ℝ) → (Fin n_x → ℝ)) (G : (Fin n_x → ℝ) → Matrix (Fin n_x) (Fin n_u) ℝ)
    (A : Matrix (Fin m) (Fin n_u) ℝ) (c : Fin m → ℝ)
    (h : Fin N_h → (Fin n_x → ℝ) → ℝ) (κ η_l η_h : ℝ)
    (σ : ℝ → Fin N_h) (x : ℝ → Fin n_x → ℝ) :
    FollowsActiveStrategyI f G A c h κ η_l η_h σ x =
      (FollowsStrategyI f G A c h κ η_l η_h σ x ∧
        ∀ t ≥ (0 : ℝ), ∃ u ∈ interior (polyhedralControlSet A c),
          η_l ≤ lieDerivDrift f (h (σ t)) (x t) + lieDerivControl G (h (σ t)) (x t) ⬝ᵥ u +
            κ * h (σ t) (x t)) := rfl

@[simp, grind =]
theorem followsActiveStrategyI_iff {m n_x n_u N_h : ℕ}
    {f : (Fin n_x → ℝ) → (Fin n_x → ℝ)} {G : (Fin n_x → ℝ) → Matrix (Fin n_x) (Fin n_u) ℝ}
    {A : Matrix (Fin m) (Fin n_u) ℝ} {c : Fin m → ℝ}
    {h : Fin N_h → (Fin n_x → ℝ) → ℝ} {κ η_l η_h : ℝ}
    {σ : ℝ → Fin N_h} {x : ℝ → Fin n_x → ℝ} :
    FollowsActiveStrategyI f G A c h κ η_l η_h σ x ↔
      FollowsStrategyI f G A c h κ η_l η_h σ x ∧
        ∀ t ≥ (0 : ℝ), ∃ u ∈ interior (polyhedralControlSet A c),
          η_l ≤ lieDerivDrift f (h (σ t)) (x t) + lieDerivControl G (h (σ t)) (x t) ⬝ᵥ u +
            κ * h (σ t) (x t) := Iff.rfl

/-- **Repaired threshold ordering for Strategy I target existence**: when `η_l < η_h ≤ ε_cbf` and
`SatisfiesC1 f G A c h κ ε_cbf` holds, any state `z` with `0 ≤ h p z` whose current mode `p` hits
the switching trigger `S1-2` admits a distinct mode `p' ≠ p` satisfying all switching conditions
`S1-1`–`S1-3` (`IsStrategyISwitchValid`). -/
theorem exists_strategyISwitchValid_of_satisfiesC1 {m n_x n_u N_h : ℕ}
    {f : (Fin n_x → ℝ) → (Fin n_x → ℝ)} {G : (Fin n_x → ℝ) → Matrix (Fin n_x) (Fin n_u) ℝ}
    {A : Matrix (Fin m) (Fin n_u) ℝ} {c : Fin m → ℝ}
    {h : Fin N_h → (Fin n_x → ℝ) → ℝ} {κ η_l η_h ε_cbf : ℝ} {p : Fin N_h} {z : Fin n_x → ℝ}
    (hη : η_l < η_h) (hε : η_h ≤ ε_cbf) (hc1 : SatisfiesC1 f G A c h κ ε_cbf)
    (hp : 0 ≤ h p z)
    (hs12 : ∀ u ∈ interior (polyhedralControlSet A c),
      lieDerivDrift f (h p) z + lieDerivControl G (h p) z ⬝ᵥ u + κ * h p z ≤ η_l) :
    ∃ p' : Fin N_h, p ≠ p' ∧ IsStrategyISwitchValid f G A c h κ η_l η_h p p' z := by
  obtain ⟨p', u, hu_int, hp', hmargin⟩ := hc1 z (mem_unionSafeSet_iff.mpr ⟨p, hp⟩)
  have hne : p ≠ p' := by rintro rfl; linarith [hs12 u hu_int]
  exact ⟨p', hne, ⟨hp, hp'⟩, hs12, ⟨u, hu_int, hε.trans hmargin⟩⟩

/-- **Quantitative inter-switch spatial and dwell-time lower bounds for Strategy I**: if `σ`
entered mode `p` at `t₁` satisfying `S1-3` (`η_h ≤ margin`), exits mode `p` at `t₂ > t₁`
satisfying `S1-2` (`margin ≤ η_l`), `x t₁, x t₂ ∈ R`, `strategyIMargin f G (h p) κ · u` is
`L`-Lipschitz on `R` (`0 < L`) for interior controls `u`, and `x` has velocity bounded by `D > 0`
on `(t₁, t₂)`, then `(η_h - η_l) / L ≤ ‖x t₂ - x t₁‖` and `(η_h - η_l) / (D * L) ≤ t₂ - t₁`. -/
theorem strategyI_dwell_time_ge {m n_x n_u N_h : ℕ}
    {f : (Fin n_x → ℝ) → (Fin n_x → ℝ)} {G : (Fin n_x → ℝ) → Matrix (Fin n_x) (Fin n_u) ℝ}
    {A : Matrix (Fin m) (Fin n_u) ℝ} {c : Fin m → ℝ}
    {h : Fin N_h → (Fin n_x → ℝ) → ℝ} {κ η_l η_h D : ℝ} {L : ℝ≥0}
    {R : Set (Fin n_x → ℝ)} {x : ℝ → Fin n_x → ℝ} {p : Fin N_h} {t₁ t₂ : ℝ}
    (ht : t₁ ≤ t₂) (hL : 0 < (L : ℝ)) (hD : 0 < D)
    (hLip : ∀ u ∈ interior (polyhedralControlSet A c),
      LipschitzOnWith L (fun z ↦ strategyIMargin f G (h p) κ z u) R)
    (hx₁ : x t₁ ∈ R) (hx₂ : x t₂ ∈ R)
    (hx_cont : ContinuousOn x (Icc t₁ t₂))
    (hx_deriv : ∀ t ∈ Ioo t₁ t₂, ∃ v, HasDerivAt x v t ∧ ‖v‖ ≤ D)
    (hs13 : ∃ u ∈ interior (polyhedralControlSet A c),
      η_h ≤ lieDerivDrift f (h p) (x t₁) + lieDerivControl G (h p) (x t₁) ⬝ᵥ u + κ * h p (x t₁))
    (hs12 : ∀ u ∈ interior (polyhedralControlSet A c),
      lieDerivDrift f (h p) (x t₂) + lieDerivControl G (h p) (x t₂) ⬝ᵥ u + κ * h p (x t₂) ≤ η_l) :
    (η_h - η_l) / (L : ℝ) ≤ ‖x t₂ - x t₁‖ ∧
      (η_h - η_l) / (D * (L : ℝ)) ≤ t₂ - t₁ := by
  obtain ⟨u₀, hu₀_int, hu₀_ge⟩ := hs13
  have hdist : (η_h - η_l) / (L : ℝ) ≤ ‖x t₂ - x t₁‖ :=
    div_le_norm_sub_of_lipschitzOnWith (hLip u₀ hu₀_int) hL hx₁ hx₂ hu₀_ge (hs12 u₀ hu₀_int)
  have hdwell : ((η_h - η_l) / (L : ℝ)) / D ≤ t₂ - t₁ :=
    dwell_time_ge_of_norm_sub_ge ∅ ht hD hx_cont (fun t ht_mem ↦ hx_deriv t ht_mem.1) hdist
  rw [div_div, mul_comm (L : ℝ) D] at hdwell
  exact ⟨hdist, hdwell⟩

/-- **Condition P1-1 under Switching Strategy I**: for any `η_l < η_h`, compact state region `R`
and compact polyhedral input set `polyhedralControlSet A c`, locally Lipschitz `f`, `G`, and
`fderiv ℝ (h p)` on `R` (with `h p` `C^1`), any continuous trajectory `x` in `R` driven away from
`jumpTimes σ` by admissible controls `u t ∈ polyhedralControlSet A c` whose switching signal `σ`
follows `FollowsStrategyI` satisfies `IsRightContinuousPiecewiseConstFiniteSwitches σ`. -/
theorem strategyI_satisfies_p1_1 {m n_x n_u N_h : ℕ}
    {f : (Fin n_x → ℝ) → (Fin n_x → ℝ)} {G : (Fin n_x → ℝ) → Matrix (Fin n_x) (Fin n_u) ℝ}
    {A : Matrix (Fin m) (Fin n_u) ℝ} {c : Fin m → ℝ}
    {h : Fin N_h → (Fin n_x → ℝ) → ℝ} {κ η_l η_h : ℝ}
    {R : Set (Fin n_x → ℝ)} {σ : ℝ → Fin N_h} {x : ℝ → Fin n_x → ℝ}
    (hη : η_l < η_h) (hR : IsCompact R) (hU : IsCompact (polyhedralControlSet A c))
    (hf : LocallyLipschitzOn R f)
    (hG : ∀ j : Fin n_u, LocallyLipschitzOn R (fun z i ↦ G z i j))
    (hh : ∀ p, ContDiff ℝ 1 (h p)) (hdh : ∀ p, LocallyLipschitzOn R (fderiv ℝ (h p)))
    (hx_cont : ContinuousOn x (Ici 0)) (hxR : ∀ t ≥ (0 : ℝ), x t ∈ R)
    (hdyn : ∃ u : ℝ → Fin n_u → ℝ, ∀ t > (0 : ℝ), t ∉ jumpTimes σ →
      u t ∈ polyhedralControlSet A c ∧ HasDerivAt x (controlAffineRHS f G (x t) (u t)) t)
    (hstrat : FollowsStrategyI f G A c h κ η_l η_h σ x) :
    IsRightContinuousPiecewiseConstFiniteSwitches σ := by
  obtain ⟨L, hL_pos, hLip⟩ :=
    exists_strategyIMargin_lipschitzOnWith (κ := κ) hR hU hf hG hh hdh
  obtain ⟨D, hD_pos, hvel⟩ :=
    exists_velocity_bound_on_compact hR hU hf.continuousOn (fun j ↦ (hG j).continuousOn)
  refine p1_1_of_admissible_dwell hη hL_pos hD_pos hstrat.1 hxR hvel hdyn ?_
  intro t₁ t₂ ht₁ ht₁₂ ⟨p₀, hsw₁⟩ hconst hne₂ hderiv
  exact (strategyI_dwell_time_ge ht₁₂.le hL_pos hD_pos
    (fun v hv ↦ hLip (σ t₁) v (interior_subset hv))
    (hxR t₁ ht₁.le) (hxR t₂ (ht₁.trans ht₁₂).le)
    (hx_cont.mono fun s hs ↦ ht₁.le.trans hs.1) hderiv
    (hstrat.2.2 t₁ p₀ (σ t₁) hsw₁).2.2
    (hstrat.2.2 t₂ (σ t₁) (σ t₂) (isModeSwitch_of_const_Ico ht₁.le ht₁₂ hconst hne₂)).2.1).2

/-- **Repaired forward-invariance theorem under Switching Strategy I**: for `0 < η_l < η_h`,
compact `R` and
`polyhedralControlSet A c`, locally Lipschitz `f`, `G`, and `fderiv ℝ (h p)` on `R` (`h p` `C^1`),
and positive-definite quadratic weights `H (x t)`, any switched closed-loop trajectory `x` in `R`
following `FollowsActiveStrategyI` satisfies `P1-1`, `P1-2`, and union-set forward invariance
`∀ t ≥ 0, x t ∈ unionSafeSet h`. -/
theorem thm_union_cbf_switching1_repaired {m n_x n_u N_h : ℕ}
    {f : (Fin n_x → ℝ) → (Fin n_x → ℝ)} {G : (Fin n_x → ℝ) → Matrix (Fin n_x) (Fin n_u) ℝ}
    {H : (Fin n_x → ℝ) → Matrix (Fin n_u) (Fin n_u) ℝ} {cObj : (Fin n_x → ℝ) → (Fin n_u → ℝ)}
    {A : Matrix (Fin m) (Fin n_u) ℝ} {c : Fin m → ℝ}
    {h : Fin N_h → (Fin n_x → ℝ) → ℝ} {κ η_l η_h : ℝ}
    {R : Set (Fin n_x → ℝ)} {σ : ℝ → Fin N_h} {x : ℝ → Fin n_x → ℝ}
    (hη_l : 0 < η_l) (hη : η_l < η_h)
    (hR : IsCompact R) (hU : IsCompact (polyhedralControlSet A c))
    (hf : LocallyLipschitzOn R f)
    (hG : ∀ j : Fin n_u, LocallyLipschitzOn R (fun z i ↦ G z i j))
    (hh : ∀ p, ContDiff ℝ 1 (h p)) (hdh : ∀ p, LocallyLipschitzOn R (fderiv ℝ (h p)))
    (hH : ∀ t ≥ (0 : ℝ), (H (x t)).PosDef) (hxR : ∀ t ≥ (0 : ℝ), x t ∈ R)
    (hstrat : FollowsActiveStrategyI f G A c h κ η_l η_h σ x)
    (hsol : IsSwitchedClosedLoopSol f G H cObj A c h κ σ x) :
    IsRightContinuousPiecewiseConstFiniteSwitches σ ∧
      SatisfiesP1ActiveSafety f G A c h κ σ x ∧
      ∀ t ≥ (0 : ℝ), x t ∈ unionSafeSet h := by
  have hdyn : ∃ u : ℝ → Fin n_u → ℝ, ∀ t > (0 : ℝ), t ∉ jumpTimes σ →
      u t ∈ polyhedralControlSet A c ∧ HasDerivAt x (controlAffineRHS f G (x t) (u t)) t := by
    refine ⟨fun t ↦ switchingCBFQPController f G H cObj A c h κ σ t (x t), fun t ht hnj ↦ ?_⟩
    obtain ⟨u_s, hu_int, hmargin⟩ := hstrat.2 t ht.le
    have hu_feas : IsCBFQPFeasible f G A c (h (σ t)) κ (x t) u_s :=
      isCBFQPFeasible_iff.mpr ⟨interior_subset hu_int, by linarith⟩
    have hsol_qp := cbfQPController_spec (H := H) (cObj := cObj) (hH t ht.le) ⟨u_s, hu_feas⟩
    change switchingCBFQPController f G H cObj A c h κ σ t (x t) ∈ polyhedralControlSet A c ∧
      HasDerivAt x (controlAffineRHS f G (x t)
        (switchingCBFQPController f G H cObj A c h κ σ t (x t))) t
    rw [switchingCBFQPController_apply]
    exact ⟨(isCBFQPFeasible_iff.mp hsol_qp.feasible).1,
      by simpa only [switchingCBFQPController_apply] using
        hsol.hasDerivAt_of_notMem_jumpTimes ht hnj⟩
  have hp11 : IsRightContinuousPiecewiseConstFiniteSwitches σ :=
    strategyI_satisfies_p1_1 hη hR hU hf hG hh hdh hsol.continuousOn hxR hdyn hstrat.1
  have hp12_sw : SatisfiesP1AtSwitches f G A c h κ σ x := by
    refine satisfiesP1AtSwitches_iff.mpr ⟨hstrat.1.2.1, fun t ht_jump ↦ ?_, fun t ht ↦ ?_⟩
    · obtain ⟨p, hsw⟩ := hp11.exists_isModeSwitch ht_jump
      exact (hstrat.1.2.2 t p (σ t) hsw).1.2
    · obtain ⟨u_s, hu_int, hmargin⟩ := hstrat.2 t ht
      exact ⟨u_s, hu_int, by linarith⟩
  exact ⟨hp11, satisfiesP1ActiveSafety_of_at_switches hh hH hp11 hp12_sw hsol,
    unionSafeSet_forwardInvariant_of_p1 hh hH hp11 hp12_sw hsol⟩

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

/-- **Counterexample to literal `P1-2` in `\label{thm:union-CBF-switching 1}` under
`0 < ε_cbf ≤ η_l < η_h`**: on `ℝ^2` with compact input box `[-1, 1]^2`, polynomial dynamics
`f(z) = ![1/2, 0]`, invertible polynomial actuation `G(z) = diag(z_0^2 + 1/2, 1)`, overlapping
compact disk barriers `h_0(z) = -z_0 - z_0^2 - z_1^2` and `h_1(z) = 1 - z_0^2 - z_1^2`, `κ = 1`,
`ε_cbf = 1/4`, `η_l = 1/2`, and `η_h = 10`, all standing assumptions and `SatisfiesC1` hold, the
equilibrium trajectory `x(t) = 0` with `σ(t) = 0` solves `IsSwitchedClosedLoopSol` inside
`Metric.closedBall 0 1` and satisfies `FollowsStrategyI` (with no valid `IsStrategyISwitchValid`
target existing at any `t ≥ 0`), yet `SatisfiesP1ActiveSafety` (`P1-2`) fails. -/
theorem thm_union_cbf_switching1_counterexample :
    ∃ (A : Matrix (Fin 4) (Fin 2) ℝ) (c : Fin 4 → ℝ)
      (f : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (G : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
      (H : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) (cObj : (Fin 2 → ℝ) → (Fin 2 → ℝ))
      (h : Fin 2 → (Fin 2 → ℝ) → ℝ) (κ ε_cbf η_l η_h : ℝ)
      (σ : ℝ → Fin 2) (x : ℝ → Fin 2 → ℝ),
      0 < κ ∧ 0 < ε_cbf ∧ ε_cbf ≤ η_l ∧ η_l < η_h ∧
      IsCompact (polyhedralControlSet A c) ∧
      (interior (polyhedralControlSet A c)).Nonempty ∧
      (∀ p, ContDiff ℝ ⊤ (h p)) ∧
      LocallyLipschitz f ∧
      (∀ j, LocallyLipschitz (fun z i ↦ G z i j)) ∧
      (∀ p, LocallyLipschitz (fderiv ℝ (h p))) ∧
      (∀ t ≥ (0 : ℝ), x t ∈ Metric.closedBall 0 1) ∧
      (∀ t ≥ (0 : ℝ), (H (x t)).PosDef) ∧
      SatisfiesC1 f G A c h κ ε_cbf ∧
      FollowsStrategyI f G A c h κ η_l η_h σ x ∧
      (∀ t ≥ (0 : ℝ), ¬ ∃ p', IsStrategyISwitchValid f G A c h κ η_l η_h (σ t) p' (x t)) ∧
      IsSwitchedClosedLoopSol f G H cObj A c h κ σ x ∧
      ¬ SatisfiesP1ActiveSafety f G A c h κ σ x := by
  let A := unitDiskBoxA
  let c : Fin 4 → ℝ := fun _ ↦ 1
  let f : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun _ ↦ ![1 / 2, 0]
  let G : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ := fun z ↦
    Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then z 0 ^ 2 + 1 / 2 else if i = 1 ∧ j = 1 then 1 else 0
  let H : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
  let cObj : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun _ ↦ 0
  let h : Fin 2 → (Fin 2 → ℝ) → ℝ := fun p z ↦
    if p = 0 then -z 0 - z 0 ^ 2 - z 1 ^ 2 else 1 - z 0 ^ 2 - z 1 ^ 2
  let σ : ℝ → Fin 2 := fun _ ↦ 0
  let x : ℝ → Fin 2 → ℝ := fun _ ↦ 0
  have hu0_int : (0 : Fin 2 → ℝ) ∈ interior (polyhedralControlSet A c) :=
    strict_mem_interior_polyhedralControlSet fun i ↦ by
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, A, unitDiskBoxA, c]
  have hh_smooth : ∀ p : Fin 2, ContDiff ℝ ⊤ (h p) := fun p ↦ by
    fin_cases p
    · change ContDiff ℝ ⊤ (fun z : Fin 2 → ℝ ↦ (-z 0 - z 0 ^ 2) - z 1 ^ 2)
      exact ((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).neg.sub
        ((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).pow 2)).sub
        ((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1).pow 2)
    · change ContDiff ℝ ⊤ (fun z : Fin 2 → ℝ ↦ (1 - z 0 ^ 2) - z 1 ^ 2)
      exact (contDiff_const.sub ((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).pow 2)).sub
        ((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1).pow 2)
  have hfderiv_h0 : ∀ (z v : Fin 2 → ℝ),
      fderiv ℝ (h 0) z v = (-1 - 2 * z 0) * v 0 - 2 * z 1 * v 1 := fun z v ↦ by
    have hh0 : h 0 = (((fun y : Fin 2 → ℝ ↦ -y 0) - fun y ↦ y 0 ^ 2) - fun y ↦ y 1 ^ 2) := by
      ext y; simp [h]
    have hd0 : HasFDerivAt (fun y : Fin 2 → ℝ ↦ -y 0)
        (-ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0) z :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt (x := z)).neg
    have hsq0 : HasFDerivAt (fun y : Fin 2 → ℝ ↦ y 0 ^ 2)
        ((2 * z 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0) z := by
      simpa [sq] using
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt (x := z)).pow 2
    have hsq1 : HasFDerivAt (fun y : Fin 2 → ℝ ↦ y 1 ^ 2)
        ((2 * z 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) z := by
      simpa [sq] using
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt (x := z)).pow 2
    rw [hh0, ((hd0.sub hsq0).sub hsq1).fderiv]
    simp only [sub_apply, neg_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]; ring
  have hfderiv_h1 : ∀ (z v : Fin 2 → ℝ),
      fderiv ℝ (h 1) z v = -(2 * z 0 * v 0) - 2 * z 1 * v 1 := fun z v ↦ by
    have hh1 : h 1 = (((fun _ : Fin 2 → ℝ ↦ (1 : ℝ)) - fun y ↦ y 0 ^ 2) - fun y ↦ y 1 ^ 2) := by
      ext y; simp [h]
    have hsq0 : HasFDerivAt (fun y : Fin 2 → ℝ ↦ y 0 ^ 2)
        ((2 * z 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0) z := by
      simpa [sq] using
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt (x := z)).pow 2
    have hsq1 : HasFDerivAt (fun y : Fin 2 → ℝ ↦ y 1 ^ 2)
        ((2 * z 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) z := by
      simpa [sq] using
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt (x := z)).pow 2
    rw [hh1, (((hasFDerivAt_const (1 : ℝ) z).sub hsq0).sub hsq1).fderiv]
    simp only [sub_apply, zero_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]; ring
  have hG_lip : ∀ j : Fin 2, LocallyLipschitz (fun z i ↦ G z i j) := fun j ↦ by
    have hcont : ContDiff ℝ ⊤ (fun z : Fin 2 → ℝ ↦ fun i : Fin 2 ↦ G z i j) := by
      refine contDiff_pi.2 fun i ↦ ?_
      fin_cases i <;> fin_cases j
      · change ContDiff ℝ ⊤ (fun z : Fin 2 → ℝ ↦ z 0 ^ 2 + 1 / 2)
        exact ((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).pow 2).add contDiff_const
      · change ContDiff ℝ ⊤ (fun _ : Fin 2 → ℝ ↦ (0 : ℝ)); exact contDiff_const
      · change ContDiff ℝ ⊤ (fun _ : Fin 2 → ℝ ↦ (0 : ℝ)); exact contDiff_const
      · change ContDiff ℝ ⊤ (fun _ : Fin 2 → ℝ ↦ (1 : ℝ)); exact contDiff_const
    exact (hcont.of_le le_top).locallyLipschitz
  have hc1 : SatisfiesC1 f G A c h 1 (1 / 4) := fun z hz ↦ by
    have hz_h1 : 0 ≤ h 1 z := by
      rcases mem_unionSafeSet_iff.mp hz with ⟨p, hp⟩
      fin_cases p
      · have hp' : 0 ≤ -z 0 - z 0 ^ 2 - z 1 ^ 2 := by simpa [h] using hp
        change 0 ≤ 1 - z 0 ^ 2 - z 1 ^ 2; nlinarith [sq_nonneg (z 0 + 1 / 2)]
      · exact hp
    have hz_h1' : 0 ≤ 1 - z 0 ^ 2 - z 1 ^ 2 := by simpa [h] using hz_h1
    have hz0_abs : -1 ≤ z 0 ∧ z 0 ≤ 1 :=
      ⟨by nlinarith [sq_nonneg (z 1)], by nlinarith [sq_nonneg (z 1)]⟩
    have hz1_abs : -1 ≤ z 1 ∧ z 1 ≤ 1 :=
      ⟨by nlinarith [sq_nonneg (z 0)], by nlinarith [sq_nonneg (z 0)]⟩
    have hdrift1 : lieDerivDrift f (h 1) z = -z 0 := by
      rw [lieDerivDrift_apply, hfderiv_h1]; simp [f]; ring
    have hctrl1_0 : lieDerivControl G (h 1) z 0 = -2 * z 0 * (z 0 ^ 2 + 1 / 2) := by
      rw [lieDerivControl_apply, hfderiv_h1]; simp [G]
    have hctrl1_1 : lieDerivControl G (h 1) z 1 = -2 * z 1 := by
      rw [lieDerivControl_apply, hfderiv_h1]; simp [G]
    by_cases hz0_le : z 0 ≤ 1 / 4
    · let u : Fin 2 → ℝ := ![0, -(1 / 2) * z 1]
      refine ⟨1, u, (mem_interior_polyhedralControlSet_iff unitDiskBoxA_ne_zero).mpr fun i ↦ ?_,
        hz_h1, ?_⟩
      · fin_cases i <;> simp [Matrix.mulVec, dotProduct, unitDiskBoxA, c, u] <;>
          norm_num <;> linarith [hz1_abs.1, hz1_abs.2]
      · rw [hdrift1, dotProduct, Fin.sum_univ_two, hctrl1_0, hctrl1_1]
        simp only [u, Matrix.cons_val_zero, Matrix.cons_val_one, h, Fin.isValue, one_ne_zero,
          ↓reduceIte]
        nlinarith [sq_nonneg (z 0 + 1 / 2)]
    · push Not at hz0_le
      let u : Fin 2 → ℝ := ![-7 / 8, -(1 / 2) * z 1]
      refine ⟨1, u, (mem_interior_polyhedralControlSet_iff unitDiskBoxA_ne_zero).mpr fun i ↦ ?_,
        hz_h1, ?_⟩
      · fin_cases i <;> simp [Matrix.mulVec, dotProduct, unitDiskBoxA, c, u] <;>
          norm_num <;> linarith [hz1_abs.1, hz1_abs.2]
      · rw [hdrift1, dotProduct, Fin.sum_univ_two, hctrl1_0, hctrl1_1]
        simp only [u, Matrix.cons_val_zero, Matrix.cons_val_one, h, Fin.isValue, one_ne_zero,
          ↓reduceIte]
        by_cases hz0_mid : z 0 ≤ 3 / 4
        · have hcube : 0 < z 0 ^ 3 := pow_pos (by linarith) 3; nlinarith
        · push Not at hz0_mid
          have hdom : 0 ≤ z 0 ^ 2 * ((7 / 4 : ℝ) * z 0 - 1) :=
            mul_nonneg (sq_nonneg _) (by linarith)
          nlinarith [hz0_abs.2]
  have hstrat : FollowsStrategyI f G A c h 1 (1 / 2) 10 σ x :=
    followsStrategyI_iff.mpr
      ⟨fun _ _ ↦ continuousWithinAt_const, by simp [σ, x, h], fun t p p' hsw ↦
        let ⟨_, hp_ne, hσt, δ, _, hleft⟩ := hsw
        False.elim (hp_ne ((hleft (t - δ / 2) ⟨by linarith, by linarith⟩).symm.trans hσt))⟩
  have hd0_at0 : lieDerivDrift f (h 0) 0 = -1 / 2 := by
    rw [lieDerivDrift_apply, hfderiv_h0]; simp [f]; norm_num
  have hc00_at0 : lieDerivControl G (h 0) 0 0 = -1 / 2 := by
    rw [lieDerivControl_apply, hfderiv_h0]; simp [G]; norm_num
  have hc01_at0 : lieDerivControl G (h 0) 0 1 = 0 := by
    rw [lieDerivControl_apply, hfderiv_h0]; simp [G]
  have hd1_at0 : lieDerivDrift f (h 1) 0 = 0 := by rw [lieDerivDrift_apply, hfderiv_h1]; simp [f]
  have hc10_at0 : lieDerivControl G (h 1) 0 0 = 0 := by
    rw [lieDerivControl_apply, hfderiv_h1]; simp [G]
  have hc11_at0 : lieDerivControl G (h 1) 0 1 = 0 := by
    rw [lieDerivControl_apply, hfderiv_h1]; simp [G]
  have hno_sw : ∀ t ≥ (0 : ℝ),
      ¬ ∃ p', IsStrategyISwitchValid f G A c h 1 (1 / 2) 10 (σ t) p' (x t) := by
    rintro t _ ⟨p', _, _, u, hu_int, hge⟩
    have hu_mem : u ∈ Icc (-1 : Fin 2 → ℝ) 1 :=
      polyhedralControlSet_unitDiskBoxA ▸ interior_subset hu_int
    have hu0 : -1 ≤ u 0 ∧ u 0 ≤ 1 := ⟨hu_mem.1 0, hu_mem.2 0⟩
    fin_cases p'
    · change 10 ≤ lieDerivDrift f (h 0) 0 + lieDerivControl G (h 0) 0 ⬝ᵥ u + 1 * h 0 0 at hge
      rw [dotProduct, Fin.sum_univ_two, hd0_at0, hc00_at0, hc01_at0, show h 0 0 = 0 by simp [h]]
        at hge
      linarith [hu0.1]
    · change 10 ≤ lieDerivDrift f (h 1) 0 + lieDerivControl G (h 1) 0 ⬝ᵥ u + 1 * h 1 0 at hge
      rw [dotProduct, Fin.sum_univ_two, hd1_at0, hc10_at0, hc11_at0, show h 1 0 = 1 by simp [h]]
        at hge
      linarith
  have hctrl0 : cbfQPController f G H cObj A c (h 0) 1 0 = ![-1, 0] := by
    symm
    refine eq_cbfQPController_of_isCBFQPSol posDef_one_fin2 ?_
    have hu_U : (![-1, 0] : Fin 2 → ℝ) ∈ polyhedralControlSet A c := by
      rw [polyhedralControlSet_unitDiskBoxA, mem_Icc]
      refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;> fin_cases i <;> simp
    have hh0_zero : h 0 0 = 0 := by simp [h]
    refine isCBFQPSol_iff.mpr ⟨isCBFQPFeasible_iff.mpr ⟨hu_U, ?_⟩, fun v hv ↦ ?_⟩
    · rw [hh0_zero, dotProduct, Fin.sum_univ_two, hd0_at0, hc00_at0, hc01_at0]; norm_num
    · obtain ⟨_, hv_cbf⟩ := isCBFQPFeasible_iff.mp hv
      rw [hh0_zero, dotProduct, Fin.sum_univ_two, hd0_at0, hc00_at0, hc01_at0] at hv_cbf
      simp only [Optimization.qpObj_def, H, cObj, Matrix.one_mulVec, dotProduct, Fin.sum_univ_two,
        Pi.zero_apply, zero_mul, add_zero, Matrix.cons_val_zero, Matrix.cons_val_one]
      nlinarith [sq_nonneg (v 1), sq_nonneg (v 0 + 1)]
  have hsol : IsSwitchedClosedLoopSol f G H cObj A c h 1 σ x := ⟨continuousOn_const, fun t _ _ ↦ by
    simp only [switchingCBFQPController_apply, σ, x, hctrl0]
    have hrhs : controlAffineRHS f G 0 ![-1, 0] = 0 := by
      ext i; fin_cases i <;> simp [f, G, Matrix.mulVec, dotProduct]
    rw [hrhs]; exact hasDerivAt_const t (0 : Fin 2 → ℝ)⟩
  have hnot_p12 : ¬ SatisfiesP1ActiveSafety f G A c h 1 σ x := by
    intro hp12
    obtain ⟨u, hu_int, hstrict⟩ := (hp12 0 le_rfl).2
    have hu_lt := (mem_interior_polyhedralControlSet_iff unitDiskBoxA_ne_zero).mp hu_int 1
    have hu0_gt : -1 < u 0 := by
      have hA1 : A 1 = ![-1, 0] := by ext j; fin_cases j <;> simp [A, unitDiskBoxA]
      change (A *ᵥ u) 1 < c 1 at hu_lt
      rw [Matrix.mulVec, hA1, dotProduct, Fin.sum_univ_two] at hu_lt
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, c] at hu_lt; linarith
    change -1 * h 0 0 < lieDerivDrift f (h 0) 0 + lieDerivControl G (h 0) 0 ⬝ᵥ u at hstrict
    rw [show h 0 0 = 0 by simp [h], dotProduct, Fin.sum_univ_two, hd0_at0, hc00_at0, hc01_at0]
      at hstrict
    linarith
  exact ⟨A, c, f, G, H, cObj, h, 1, 1 / 4, 1 / 2, 10, σ, x,
    by norm_num, by norm_num, by norm_num, by norm_num,
    polyhedralControlSet_unitDiskBoxA ▸ isCompact_Icc, ⟨0, hu0_int⟩, hh_smooth,
    LocallyLipschitz.const _, hG_lip,
    fun p ↦ ContDiff.locallyLipschitz ((hh_smooth p).fderiv_right (by norm_num)),
    fun _ _ ↦ by simp [x], fun _ _ ↦ posDef_one_fin2, hc1, hstrat, hno_sw, hsol, hnot_p12⟩

end StrategyI
end Papers.arxiv_2606_07892
