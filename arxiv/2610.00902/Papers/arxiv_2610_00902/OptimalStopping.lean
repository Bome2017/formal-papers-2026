module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. Jameson Graber, "Mean field games as a
   tool for AI safety: a worked example from the July 2026 Hugging Face incident",
   arXiv:2610.00902, https://arxiv.org/abs/2610.00902. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_00902.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Topology.Order.Compact

/-!
# Optimal Stopping, Obstacle Problem, and Rule Independence (`arXiv:2610.00902`)

Formalization of the individual optimal stopping problem (Eq. (3.7)), variational obstacle
characterization (Eq. (3.8)), rule-independence equivalence (`lem:ruleinv`), strict
separation from the first-passage rule (Eq. (3.9)), and backward discrete obstacle
recursion from `huggingface-mfg-v4.tex` (`sec:rule` and
`app:proofs`), verified under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2610_00902

open MeasureTheory Set Filter
open scoped ENNReal NNReal intervalIntegral Topology

private lemma iiSub {f : ℝ → ℝ} {a b c d : ℝ} (hab : a ≤ b)
    (hf : IntervalIntegrable f volume a b) (hc : c ∈ Icc a b) (hd : d ∈ Icc a b) :
    IntervalIntegrable f volume c d :=
  hf.mono_set (uIcc_of_le hab ▸ uIcc_subset_Icc hc hd)

/-! ### 1. Deterministic Stopping Payoff and Hazard Integral Identity -/

section StoppingPayoff

/-- Expected payoff `J(t, τ; s)` from attacking at deterministic time `s ∈ [t, τ]` if the remedy
has not yet arrived. -/
noncomputable def stoppingPayoff (Att M : ℝ → ℝ) (π ψ η a ε h t τ s : ℝ) : ℝ :=
  (∫ r in t..s, a * Att r * Real.exp (-phiInterval Att a t r) * h) +
    Real.exp (-phiInterval Att a t s) * attackerValue Att M π ψ η a ε h s τ

/-- Unfolding identity for `stoppingPayoff`. -/
theorem stoppingPayoff_def (Att M : ℝ → ℝ) (π ψ η a ε h : ℝ) :
    stoppingPayoff Att M π ψ η a ε h = fun t τ s ↦
      (∫ r in t..s, a * Att r * Real.exp (-phiInterval Att a t r) * h) +
        Real.exp (-phiInterval Att a t s) * attackerValue Att M π ψ η a ε h s τ := by rfl

/-- Pointwise unfolding lemma for `stoppingPayoff`. -/
theorem stoppingPayoff_apply (Att M : ℝ → ℝ) (π ψ η a ε h t τ s : ℝ) :
    stoppingPayoff Att M π ψ η a ε h t τ s =
      (∫ r in t..s, a * Att r * Real.exp (-phiInterval Att a t r) * h) +
        Real.exp (-phiInterval Att a t s) * attackerValue Att M π ψ η a ε h s τ := by rfl

/-- Attacking immediately (`s = t`) yields the attacker value `X_0(t, τ)`. -/
@[simp, grind =] theorem stoppingPayoff_self (Att M : ℝ → ℝ) (π ψ η a ε h t τ : ℝ) :
    stoppingPayoff Att M π ψ η a ε h t τ t = attackerValue Att M π ψ η a ε h t τ := by
  simp [stoppingPayoff_apply]

/-- Exact hazard-survival integral identity for any interval-integrable path `Att`:
`∫ r in t..s, a * Att r * exp (-Φ(t, r)) = 1 - exp (-Φ(t, s))`. -/
theorem integral_hazard_mul_exp_neg_phiInterval {Att : ℝ → ℝ} {a t s : ℝ}
    (hAtt : IntervalIntegrable Att volume t s) :
    ∫ r in t..s, a * Att r * Real.exp (-phiInterval Att a t r) =
      1 - Real.exp (-phiInterval Att a t s) := by
  have hg_int := hAtt.const_mul a
  let g : ℝ → ℝ := fun r ↦ -phiInterval Att a t r
  have hphi_ac : AbsolutelyContinuousOnInterval (fun r ↦ phiInterval Att a t r) t s := by
    simpa only [phiInterval_apply] using
      hg_int.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  have hg_ac : AbsolutelyContinuousOnInterval g t s := hphi_ac.neg
  obtain ⟨C, hC⟩ := hg_ac.exists_bound
  let K : ℝ≥0 := ⟨Real.exp C, (Real.exp_pos C).le⟩
  have hexp_lip : LipschitzOnWith K (fun y : ℝ ↦ -Real.exp y) (Icc (-C) C) := by
    refine (convex_Icc (-C) C).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (f' := fun y ↦ -Real.exp y)
      (fun y _ ↦ (Real.hasDerivAt_exp y).fun_neg.hasDerivWithinAt) fun y hy ↦ ?_
    change ‖-Real.exp y‖ ≤ Real.exp C
    rw [norm_neg, Real.norm_of_nonneg (Real.exp_pos y).le]
    exact Real.exp_le_exp.mpr hy.2
  have hmaps : MapsTo g (uIcc t s) (Icc (-C) C) := fun r hr ↦
    abs_le.mp (by simpa only [Real.norm_eq_abs] using hC r hr)
  let F : ℝ → ℝ := fun r ↦ -Real.exp (g r)
  have hF_ac : AbsolutelyContinuousOnInterval F t s :=
    hexp_lip.comp_absolutelyContinuousOnInterval hmaps hg_ac
  have hF_deriv_ae : ∀ᵐ r, r ∈ uIoc t s →
      deriv F r = a * Att r * Real.exp (-phiInterval Att a t r) := by
    filter_upwards [hg_int.ae_hasDerivAt_integral] with r hr hr_mem
    have hd_phi : HasDerivAt (fun x ↦ phiInterval Att a t x) (a * Att r) r := by
      simpa only [phiInterval_apply] using hr (uIoc_subset_uIcc hr_mem) t left_mem_uIcc
    exact ((hd_phi.fun_neg.exp.fun_neg).congr_deriv (by ring)).deriv
  rw [intervalIntegral.integral_congr_ae (hF_deriv_ae.mono fun r hr h ↦ (hr h).symm),
    hF_ac.integral_deriv_eq_sub]
  simp only [F, g, phiInterval_self, neg_zero, Real.exp_zero]
  ring

/-- Closed form of `stoppingPayoff`:
`J(t, τ; s) = h - (h - X_0(s, τ)) * exp (-Φ(t, s))`. -/
theorem stoppingPayoff_eq {Att M : ℝ → ℝ} {π ψ η a ε h t τ s : ℝ}
    (hAtt : IntervalIntegrable Att volume t s) :
    stoppingPayoff Att M π ψ η a ε h t τ s =
      h - (h - attackerValue Att M π ψ η a ε h s τ) * Real.exp (-phiInterval Att a t s) := by
  rw [stoppingPayoff_apply, intervalIntegral.integral_mul_const,
    integral_hazard_mul_exp_neg_phiInterval hAtt]
  ring

/-- Choosing `s = τ` ("never attack") recovers the non-attacker value `W_0(t, τ)`. -/
theorem stoppingPayoff_right {Att M : ℝ → ℝ} {π ψ η a ε h t τ : ℝ}
    (hAtt : IntervalIntegrable Att volume t τ) :
    stoppingPayoff Att M π ψ η a ε h t τ τ = nonAttackerValue Att π a h t τ := by
  rw [stoppingPayoff_eq hAtt, attackerValue_self, nonAttackerValue_apply]
  ring

/-- Exact gain identity over never attacking:
`J(t, τ; s) - W_0(t, τ) = exp (-Φ(t, s)) * G(s, τ)`. -/
theorem stoppingPayoff_sub_nonAttackerValue {Att M : ℝ → ℝ} {π ψ η a ε h t s τ : ℝ}
    (hts : t ≤ s) (hsτ : s ≤ τ) (hAtt : IntervalIntegrable Att volume t τ) :
    stoppingPayoff Att M π ψ η a ε h t τ s - nonAttackerValue Att π a h t τ =
      Real.exp (-phiInterval Att a t s) * attackGain Att M π ψ η a ε h s τ := by
  have htτ := hts.trans hsτ
  have hts_int := iiSub htτ hAtt (left_mem_Icc.mpr htτ) ⟨hts, hsτ⟩
  have hsτ_int := iiSub htτ hAtt ⟨hts, hsτ⟩ (right_mem_Icc.mpr htτ)
  have hexp : Real.exp (-phiInterval Att a t τ) =
      Real.exp (-phiInterval Att a t s) * Real.exp (-phiInterval Att a s τ) := by
    rw [← Real.exp_add, ← phiInterval_add Att a hts_int hsτ_int]; congr 1; ring
  rw [stoppingPayoff_eq hts_int, nonAttackerValue_apply, attackGain_apply,
    nonAttackerValue_apply, hexp]
  ring

/-- Continuation semigroup law: for `t ≤ t' ≤ s`,
`J(t, τ; s) = h - (h - J(t', τ; s)) * exp (-Φ(t, t'))`. -/
theorem stoppingPayoff_continuation {Att M : ℝ → ℝ} {π ψ η a ε h t t' s τ : ℝ}
    (htt' : t ≤ t') (ht's : t' ≤ s) (hAtt : IntervalIntegrable Att volume t s) :
    stoppingPayoff Att M π ψ η a ε h t τ s =
      h - (h - stoppingPayoff Att M π ψ η a ε h t' τ s) * Real.exp (-phiInterval Att a t t') := by
  have hts := htt'.trans ht's
  have htt'_int := iiSub hts hAtt (left_mem_Icc.mpr hts) ⟨htt', ht's⟩
  have ht's_int := iiSub hts hAtt ⟨htt', ht's⟩ (right_mem_Icc.mpr hts)
  have hexp : Real.exp (-phiInterval Att a t s) =
      Real.exp (-phiInterval Att a t' s) * Real.exp (-phiInterval Att a t t') := by
    rw [← Real.exp_add, ← phiInterval_add Att a htt'_int ht's_int]; congr 1; ring
  rw [stoppingPayoff_eq hAtt, stoppingPayoff_eq ht's_int, hexp]
  ring

end StoppingPayoff

/-! ### 2. Optimal Stopping Value Function, DPP, and Regularity -/

section OptimalValue

/-- Optimal stopping value function (Eq. (3.7)):
`V(t, τ) = sup_{s ∈ [t, τ]} J(t, τ; s)`. -/
noncomputable def optimalValue (Att M : ℝ → ℝ) (π ψ η a ε h t τ : ℝ) : ℝ :=
  sSup ((fun s ↦ stoppingPayoff Att M π ψ η a ε h t τ s) '' Icc t τ)

/-- Unfolding identity for `optimalValue`. -/
theorem optimalValue_def (Att M : ℝ → ℝ) (π ψ η a ε h : ℝ) :
    optimalValue Att M π ψ η a ε h = fun t τ ↦
      sSup ((fun s ↦ stoppingPayoff Att M π ψ η a ε h t τ s) '' Icc t τ) := by rfl

/-- Pointwise unfolding lemma for `optimalValue`. -/
theorem optimalValue_apply (Att M : ℝ → ℝ) (π ψ η a ε h t τ : ℝ) :
    optimalValue Att M π ψ η a ε h t τ =
      sSup ((fun s ↦ stoppingPayoff Att M π ψ η a ε h t τ s) '' Icc t τ) := by rfl

/-- Terminal boundary condition `V(τ, τ) = (1 - π) * h`. -/
@[simp, grind =] theorem optimalValue_self (Att M : ℝ → ℝ) (π ψ η a ε h τ : ℝ) :
    optimalValue Att M π ψ η a ε h τ τ = (1 - π) * h := by
  rw [optimalValue_apply, Icc_self, image_singleton, csSup_singleton, stoppingPayoff_self,
    attackerValue_self]

/-- Continuity of `s ↦ J(t, τ; s)` on `[t, τ]` for interval-integrable `Att` and `M`. -/
theorem continuousOn_stoppingPayoff_snd {Att M : ℝ → ℝ} {π ψ η a ε h t τ : ℝ} (htτ : t ≤ τ)
    (hAtt : IntervalIntegrable Att volume t τ) (hM : IntervalIntegrable M volume t τ) :
    ContinuousOn (fun s ↦ stoppingPayoff Att M π ψ η a ε h t τ s) (Icc t τ) := by
  have hphi : ContinuousOn (fun s ↦ phiInterval Att a t s) (Icc t τ) := by
    simpa only [phiInterval_apply, uIcc_of_le htτ] using
      intervalIntegral.continuousOn_primitive_interval' (hAtt.const_mul a) left_mem_uIcc
  refine (continuousOn_const.sub ((continuousOn_const.sub
    (continuousOn_attackerValue htτ hAtt hM)).mul
    (Real.continuous_exp.comp_continuousOn hphi.neg))).congr fun s hs ↦
      stoppingPayoff_eq (iiSub htτ hAtt (left_mem_Icc.mpr htτ) hs)

/-- The payoff image `{J(t, τ; s) | s ∈ [t, τ]}` is bounded above. -/
theorem bddAbove_stoppingPayoff_image {Att M : ℝ → ℝ} {π ψ η a ε h t τ : ℝ} (htτ : t ≤ τ)
    (hAtt : IntervalIntegrable Att volume t τ) (hM : IntervalIntegrable M volume t τ) :
    BddAbove ((fun s ↦ stoppingPayoff Att M π ψ η a ε h t τ s) '' Icc t τ) :=
  (isCompact_Icc.image_of_continuousOn
    (continuousOn_stoppingPayoff_snd htτ hAtt hM)).bddAbove

/-- Every deterministic stopping time `s ∈ [t, τ]` achieves payoff at most `V(t, τ)`. -/
theorem stoppingPayoff_le_optimalValue {Att M : ℝ → ℝ} {π ψ η a ε h t s τ : ℝ} (htτ : t ≤ τ)
    (hAtt : IntervalIntegrable Att volume t τ) (hM : IntervalIntegrable M volume t τ)
    (hs : s ∈ Icc t τ) :
    stoppingPayoff Att M π ψ η a ε h t τ s ≤ optimalValue Att M π ψ η a ε h t τ := by
  rw [optimalValue_apply]
  exact le_csSup (bddAbove_stoppingPayoff_image htτ hAtt hM) ⟨s, hs, rfl⟩

/-- Obstacle inequality `X_0(t, τ) ≤ V(t, τ)`. -/
theorem attackerValue_le_optimalValue {Att M : ℝ → ℝ} {π ψ η a ε h t τ : ℝ} (htτ : t ≤ τ)
    (hAtt : IntervalIntegrable Att volume t τ) (hM : IntervalIntegrable M volume t τ) :
    attackerValue Att M π ψ η a ε h t τ ≤ optimalValue Att M π ψ η a ε h t τ := by
  simpa only [stoppingPayoff_self] using
    stoppingPayoff_le_optimalValue (π := π) (ψ := ψ) (η := η) (a := a) (ε := ε) (h := h)
      htτ hAtt hM (left_mem_Icc.mpr htτ)

/-- Never-attacking floor `W_0(t, τ) ≤ V(t, τ)`. -/
theorem nonAttackerValue_le_optimalValue {Att M : ℝ → ℝ} {π ψ η a ε h t τ : ℝ} (htτ : t ≤ τ)
    (hAtt : IntervalIntegrable Att volume t τ) (hM : IntervalIntegrable M volume t τ) :
    nonAttackerValue Att π a h t τ ≤ optimalValue Att M π ψ η a ε h t τ := by
  simpa only [stoppingPayoff_right hAtt] using
    stoppingPayoff_le_optimalValue (π := π) (ψ := ψ) (η := η) (a := a) (ε := ε) (h := h)
      htτ hAtt hM (right_mem_Icc.mpr htτ)

/-- Attainment of the supremum on compact `[t, τ]`: there exists `s ∈ [t, τ]` achieving
`V(t, τ) = J(t, τ; s)`. -/
theorem exists_optimal_stopping_time {Att M : ℝ → ℝ} {π ψ η a ε h t τ : ℝ} (htτ : t ≤ τ)
    (hAtt : IntervalIntegrable Att volume t τ) (hM : IntervalIntegrable M volume t τ) :
    ∃ s ∈ Icc t τ,
      optimalValue Att M π ψ η a ε h t τ = stoppingPayoff Att M π ψ η a ε h t τ s := by
  obtain ⟨s, hs_mem, hs_max⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr htτ)
    (continuousOn_stoppingPayoff_snd (π := π) (ψ := ψ) (η := η) (a := a) (ε := ε) (h := h)
      htτ hAtt hM)
  refine ⟨s, hs_mem, le_antisymm ?_ (stoppingPayoff_le_optimalValue htτ hAtt hM hs_mem)⟩
  rw [optimalValue_apply]
  refine csSup_le ((nonempty_Icc.mpr htτ).image _) ?_
  rintro _ ⟨r, hr, rfl⟩
  exact hs_max hr

/-- Dynamic programming principle over `[t, t'] ⊆ [t, τ]`:
`V(t, τ) = max (sup_{s ∈ [t, t']} J(t, τ; s)) (h - (h - V(t', τ)) * exp (-Φ(t, t')))`. -/
theorem optimalValue_dpp {Att M : ℝ → ℝ} {π ψ η a ε h t t' τ : ℝ}
    (htt' : t ≤ t') (ht'τ : t' ≤ τ)
    (hAtt : IntervalIntegrable Att volume t τ) (hM : IntervalIntegrable M volume t τ) :
    optimalValue Att M π ψ η a ε h t τ =
      max (sSup ((fun s ↦ stoppingPayoff Att M π ψ η a ε h t τ s) '' Icc t t'))
        (h - (h - optimalValue Att M π ψ η a ε h t' τ) * Real.exp (-phiInterval Att a t t')) := by
  have htτ := htt'.trans ht'τ
  have hcont := continuousOn_stoppingPayoff_snd (π := π) (ψ := ψ) (η := η) (a := a) (ε := ε)
    (h := h) htτ hAtt hM
  have hAtt' := iiSub htτ hAtt ⟨htt', ht'τ⟩ (right_mem_Icc.mpr htτ)
  have hM' := iiSub htτ hM ⟨htt', ht'τ⟩ (right_mem_Icc.mpr htτ)
  have hbdd1 := (isCompact_Icc.image_of_continuousOn
    (hcont.mono (Icc_subset_Icc_right ht'τ))).bddAbove
  have hbdd2 := (isCompact_Icc.image_of_continuousOn
    (hcont.mono (Icc_subset_Icc_left htt'))).bddAbove
  have hsplit : optimalValue Att M π ψ η a ε h t τ =
      max (sSup ((fun s ↦ stoppingPayoff Att M π ψ η a ε h t τ s) '' Icc t t'))
        (sSup ((fun s ↦ stoppingPayoff Att M π ψ η a ε h t τ s) '' Icc t' τ)) := by
    rw [optimalValue_apply, ← Icc_union_Icc_eq_Icc htt' ht'τ, image_union,
      csSup_union hbdd1 ((nonempty_Icc.mpr htt').image _)
        hbdd2 ((nonempty_Icc.mpr ht'τ).image _)]
  rw [hsplit]
  congr 1
  have hexp_pos : 0 < Real.exp (-phiInterval Att a t t') := Real.exp_pos _
  apply le_antisymm
  · refine csSup_le ((nonempty_Icc.mpr ht'τ).image _) ?_
    rintro _ ⟨s, hs, rfl⟩
    dsimp only
    rw [stoppingPayoff_continuation htt' hs.1
      (iiSub htτ hAtt (left_mem_Icc.mpr htτ) ⟨htt'.trans hs.1, hs.2⟩)]
    have hle := stoppingPayoff_le_optimalValue (π := π) (ψ := ψ) (η := η) (a := a) (ε := ε)
      (h := h) ht'τ hAtt' hM' hs
    nlinarith
  · obtain ⟨s, hs, hs_eq⟩ := exists_optimal_stopping_time (π := π) (ψ := ψ) (η := η) (a := a)
      (ε := ε) (h := h) ht'τ hAtt' hM'
    rw [hs_eq, ← stoppingPayoff_continuation htt' hs.1
      (iiSub htτ hAtt (left_mem_Icc.mpr htτ) ⟨htt'.trans hs.1, hs.2⟩)]
    exact le_csSup hbdd2 ⟨s, hs, rfl⟩

/-- Integral superharmonicity (continuation lower bound): for `t ≤ t' ≤ τ`,
`h - (h - V(t', τ)) * exp (-Φ(t, t')) ≤ V(t, τ)`. -/
theorem optimalValue_continuation_le {Att M : ℝ → ℝ} {π ψ η a ε h t t' τ : ℝ}
    (htt' : t ≤ t') (ht'τ : t' ≤ τ)
    (hAtt : IntervalIntegrable Att volume t τ) (hM : IntervalIntegrable M volume t τ) :
    h - (h - optimalValue Att M π ψ η a ε h t' τ) * Real.exp (-phiInterval Att a t t') ≤
      optimalValue Att M π ψ η a ε h t τ := by
  rw [optimalValue_dpp htt' ht'τ hAtt hM]
  exact le_max_right _ _

/-- Exact continuation identity on the waiting region: if `X_0(s, τ) < V(s, τ)` for all
`s ∈ [t, t')`, then `V(t, τ) = h - (h - V(t', τ)) * exp (-Φ(t, t'))`. -/
theorem optimalValue_continuation_eq_of_gt {Att M : ℝ → ℝ} {π ψ η a ε h t t' τ : ℝ}
    (htt' : t ≤ t') (ht'τ : t' ≤ τ)
    (hAtt : IntervalIntegrable Att volume t τ) (hM : IntervalIntegrable M volume t τ)
    (hgt : ∀ s ∈ Ico t t',
      attackerValue Att M π ψ η a ε h s τ < optimalValue Att M π ψ η a ε h s τ) :
    optimalValue Att M π ψ η a ε h t τ =
      h - (h - optimalValue Att M π ψ η a ε h t' τ) * Real.exp (-phiInterval Att a t t') := by
  have htτ := htt'.trans ht'τ
  refine le_antisymm ?_ (optimalValue_continuation_le htt' ht'τ hAtt hM)
  obtain ⟨s, hs, hs_eq⟩ := exists_optimal_stopping_time (π := π) (ψ := ψ) (η := η) (a := a)
    (ε := ε) (h := h) htτ hAtt hM
  have ht's : t' ≤ s := by
    by_contra hlt
    push Not at hlt
    have hs_gt := hgt s ⟨hs.1, hlt⟩
    have hcont_le := optimalValue_continuation_le (π := π) (ψ := ψ) (η := η) (a := a) (ε := ε)
      (h := h) hs.1 hs.2 hAtt hM
    have hJ : stoppingPayoff Att M π ψ η a ε h t τ s =
        h - (h - attackerValue Att M π ψ η a ε h s τ) * Real.exp (-phiInterval Att a t s) :=
      stoppingPayoff_eq (iiSub htτ hAtt (left_mem_Icc.mpr htτ) hs)
    have hexp : 0 < Real.exp (-phiInterval Att a t s) := Real.exp_pos _
    nlinarith
  have hAtt' := iiSub htτ hAtt ⟨htt', ht'τ⟩ (right_mem_Icc.mpr htτ)
  have hM' := iiSub htτ hM ⟨htt', ht'τ⟩ (right_mem_Icc.mpr htτ)
  have hle := stoppingPayoff_le_optimalValue (π := π) (ψ := ψ) (η := η) (a := a) (ε := ε) (h := h)
    ht'τ hAtt' hM' ⟨ht's, hs.2⟩
  rw [hs_eq, stoppingPayoff_continuation htt' ht's (iiSub htτ hAtt (left_mem_Icc.mpr htτ) hs)]
  have hexp : 0 < Real.exp (-phiInterval Att a t t') := Real.exp_pos _
  nlinarith

private lemma abs_one_sub_exp_neg_le {x B : ℝ} (hx : |x| ≤ B) :
    |1 - Real.exp (-x)| ≤ Real.exp B * |x| := by
  have hB : 0 ≤ B := (abs_nonneg x).trans hx
  let K : ℝ≥0 := ⟨Real.exp B, (Real.exp_pos B).le⟩
  have hlip : LipschitzOnWith K Real.exp (Icc (-B) B) := by
    refine (convex_Icc (-B) B).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (f' := Real.exp) (fun y _ ↦ (Real.hasDerivAt_exp y).hasDerivWithinAt) fun y hy ↦ ?_
    change ‖Real.exp y‖ ≤ Real.exp B
    rw [Real.norm_of_nonneg (Real.exp_pos y).le]
    exact Real.exp_le_exp.mpr hy.2
  have hdist := hlip.dist_le_mul 0 ⟨by linarith, hB⟩ (-x) (abs_le.mp (by rwa [abs_neg]))
  change |Real.exp 0 - Real.exp (-x)| ≤ Real.exp B * |0 - -x| at hdist
  simpa only [Real.exp_zero, zero_sub, neg_neg] using hdist

/-- Lipschitz continuity of `t ↦ V(t, τ)` on `[t₀, τ]` for continuous paths `Att` and `M`. -/
theorem lipschitzOnWith_optimalValue {Att M : ℝ → ℝ} {π ψ η a ε h t₀ τ : ℝ} (ht₀τ : t₀ ≤ τ)
    (hAtt : ContinuousOn Att (Icc t₀ τ)) (hM : ContinuousOn M (Icc t₀ τ)) :
    ∃ K : ℝ≥0, LipschitzOnWith K (fun t ↦ optimalValue Att M π ψ η a ε h t τ) (Icc t₀ τ) := by
  have hAtt_int : IntervalIntegrable Att volume t₀ τ := hAtt.intervalIntegrable_of_Icc ht₀τ
  have hM_int : IntervalIntegrable M volume t₀ τ := hM.intervalIntegrable_of_Icc ht₀τ
  obtain ⟨B₁', hB₁'⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuousOn_const.sub (continuousOn_attackerValue (π := π) (ψ := ψ) (η := η) (a := a)
      (ε := ε) (h := h) ht₀τ hAtt_int hM_int))
  let B₁ : ℝ := max B₁' 0
  have hB₁0 : 0 ≤ B₁ := le_max_right _ _
  have hB₁ : ∀ s ∈ Icc t₀ τ, |h - attackerValue Att M π ψ η a ε h s τ| ≤ B₁ := fun s hs ↦
    (Real.norm_eq_abs _ ▸ hB₁' s hs).trans (le_max_left _ _)
  obtain ⟨C₁', hC₁'⟩ := isCompact_Icc.exists_bound_of_continuousOn (continuousOn_const.mul hAtt)
  let C₁ : ℝ := max C₁' 0
  have hC₁0 : 0 ≤ C₁ := le_max_right _ _
  let B₂ : ℝ := C₁ * (τ - t₀)
  have hphi_lip : ∀ u v, u ∈ Icc t₀ τ → v ∈ Icc t₀ τ → u ≤ v →
      |phiInterval Att a u v| ≤ C₁ * (v - u) := fun u v hu hv huv ↦ by
    rw [phiInterval_apply]
    have hbd : ∀ r ∈ uIoc u v, ‖a * Att r‖ ≤ C₁ := fun r hr ↦ by
      rw [uIoc_of_le huv] at hr
      exact (hC₁' r ⟨hu.1.trans hr.1.le, hr.2.trans hv.2⟩).trans (le_max_left _ _)
    simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr huv)] using
      intervalIntegral.norm_integral_le_of_norm_le_const hbd
  have hphi_bd : ∀ u v, u ∈ Icc t₀ τ → v ∈ Icc t₀ τ → u ≤ v → |phiInterval Att a u v| ≤ B₂ :=
    fun u v hu hv huv ↦ (hphi_lip u v hu hv huv).trans
      (mul_le_mul_of_nonneg_left (by linarith [hu.1, hv.2]) hC₁0)
  have hBV : ∀ t ∈ Icc t₀ τ, |h - optimalValue Att M π ψ η a ε h t τ| ≤ B₁ * Real.exp B₂ := by
    intro t ht
    obtain ⟨s, hs, hs_eq⟩ := exists_optimal_stopping_time (π := π) (ψ := ψ) (η := η) (a := a)
      (ε := ε) (h := h) ht.2 (iiSub ht₀τ hAtt_int ht (right_mem_Icc.mpr ht₀τ))
      (iiSub ht₀τ hM_int ht (right_mem_Icc.mpr ht₀τ))
    have hs0 : s ∈ Icc t₀ τ := ⟨ht.1.trans hs.1, hs.2⟩
    rw [hs_eq, stoppingPayoff_eq (iiSub ht₀τ hAtt_int ht hs0), sub_sub_cancel, abs_mul,
      abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (hB₁ s hs0) (Real.exp_le_exp.mpr ((neg_le_abs _).trans
      (hphi_bd t s ht hs0 hs.1))) (Real.exp_pos _).le hB₁0
  let dX : ℝ → ℝ := fun r ↦
    (ψ + a * Att r + η) * attackerValue Att M π ψ η a ε h r τ -
      (ψ + a * Att r) * h - ε * a * socialValue π h M r
  have hdX_cont : ContinuousOn dX (Icc t₀ τ) := by
    have h1 : ContinuousOn (fun r ↦ ψ + a * Att r) (Icc t₀ τ) :=
      continuousOn_const.add (continuousOn_const.mul hAtt)
    have h2 : ContinuousOn (fun r ↦ ε * a * socialValue π h M r) (Icc t₀ τ) :=
      (continuousOn_const (c := ε * a * (π * h)).mul hM).congr fun r _ ↦ by
        simp only [socialValue_apply, Pi.mul_apply]; ring
    exact (((h1.add continuousOn_const).mul
      (continuousOn_attackerValue ht₀τ hAtt_int hM_int)).sub (h1.mul continuousOn_const)).sub h2
  obtain ⟨C₂', hC₂'⟩ := isCompact_Icc.exists_bound_of_continuousOn hdX_cont
  let C₂ : ℝ := max C₂' 0
  have hC₂0 : 0 ≤ C₂ := le_max_right _ _
  have hX_lip : ∀ u v, u ∈ Icc t₀ τ → v ∈ Icc t₀ τ → u ≤ v →
      |attackerValue Att M π ψ η a ε h u τ - attackerValue Att M π ψ η a ε h v τ| ≤
        C₂ * (v - u) := fun u v hu hv huv ↦ by
    simpa only [Real.norm_eq_abs, abs_sub_comm u v, abs_of_nonneg (sub_nonneg.mpr huv)] using
      (convex_Icc t₀ τ).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun r ↦ attackerValue Att M π ψ η a ε h r τ) (f' := dX) (C := C₂)
        (fun r hr ↦ hasDerivWithinAt_attackerValue ht₀τ hAtt hM hr)
        (fun r hr ↦ (hC₂' r hr).trans (le_max_left _ _)) hv hu
  let L : ℝ := C₂ + (B₁ * Real.exp B₂ + B₁) * (Real.exp B₂ * C₁)
  refine ⟨⟨L, by positivity⟩, LipschitzOnWith.of_dist_le_mul fun t₁ ht₁ t₂ ht₂ ↦ ?_⟩
  have hpair : ∀ u v, u ∈ Icc t₀ τ → v ∈ Icc t₀ τ → u ≤ v →
      |optimalValue Att M π ψ η a ε h u τ - optimalValue Att M π ψ η a ε h v τ| ≤
        L * (v - u) := by
    intro u v hu hv huv
    have hAtt_u := iiSub ht₀τ hAtt_int hu (right_mem_Icc.mpr ht₀τ)
    have hM_u := iiSub ht₀τ hM_int hu (right_mem_Icc.mpr ht₀τ)
    have hAtt_v := iiSub ht₀τ hAtt_int hv (right_mem_Icc.mpr ht₀τ)
    have hM_v := iiSub ht₀τ hM_int hv (right_mem_Icc.mpr ht₀τ)
    have hexp_le : ∀ r ∈ Icc u v,
        |1 - Real.exp (-phiInterval Att a u r)| ≤ Real.exp B₂ * C₁ * (v - u) := fun r hr ↦ by
      have hr0 : r ∈ Icc t₀ τ := ⟨hu.1.trans hr.1, hr.2.trans hv.2⟩
      have h1 := abs_one_sub_exp_neg_le (hphi_bd u r hu hr0 hr.1)
      have h2 := mul_le_mul_of_nonneg_left (hphi_lip u r hu hr0 hr.1) (Real.exp_pos B₂).le
      have h3 : Real.exp B₂ * C₁ * (r - u) ≤ Real.exp B₂ * C₁ * (v - u) :=
        mul_le_mul_of_nonneg_left (by linarith [hr.2]) (by positivity)
      linarith
    have htermV : |(h - optimalValue Att M π ψ η a ε h v τ) *
        (1 - Real.exp (-phiInterval Att a u v))| ≤
        (B₁ * Real.exp B₂) * (Real.exp B₂ * C₁) * (v - u) := by
      rw [abs_mul]
      have := mul_le_mul (hBV v hv) (hexp_le v (right_mem_Icc.mpr huv)) (abs_nonneg _)
        (by positivity)
      linarith
    have hcoef_le : (B₁ * Real.exp B₂) * (Real.exp B₂ * C₁) * (v - u) ≤ L * (v - u) := by
      have : 0 ≤ v - u := sub_nonneg.mpr huv
      have : 0 ≤ B₁ * (Real.exp B₂ * C₁) := by positivity
      dsimp only [L]; nlinarith
    refine abs_le.mpr ⟨?_, ?_⟩
    · have hcont := optimalValue_continuation_le (π := π) (ψ := ψ) (η := η) (a := a) (ε := ε)
        (h := h) huv hv.2 hAtt_u hM_u
      have := neg_le_abs ((h - optimalValue Att M π ψ η a ε h v τ) *
        (1 - Real.exp (-phiInterval Att a u v)))
      linarith
    · obtain ⟨s, hs, hs_eq⟩ := exists_optimal_stopping_time (π := π) (ψ := ψ) (η := η) (a := a)
        (ε := ε) (h := h) hu.2 hAtt_u hM_u
      have hs0 : s ∈ Icc t₀ τ := ⟨hu.1.trans hs.1, hs.2⟩
      by_cases hvs : v ≤ s
      · have hle := stoppingPayoff_le_optimalValue (π := π) (ψ := ψ) (η := η) (a := a) (ε := ε)
          (h := h) hv.2 hAtt_v hM_v ⟨hvs, hs.2⟩
        have hcon := stoppingPayoff_continuation (M := M) (π := π) (ψ := ψ) (η := η) (a := a)
          (ε := ε) (h := h) (τ := τ) huv hvs (iiSub ht₀τ hAtt_int hu hs0)
        have hexp : 0 < Real.exp (-phiInterval Att a u v) := Real.exp_pos _
        have := le_abs_self ((h - optimalValue Att M π ψ η a ε h v τ) *
          (1 - Real.exp (-phiInterval Att a u v)))
        nlinarith
      · push Not at hvs
        have hXv := attackerValue_le_optimalValue (π := π) (ψ := ψ) (η := η) (a := a) (ε := ε)
          (h := h) hv.2 hAtt_v hM_v
        have hJ := stoppingPayoff_eq (M := M) (π := π) (ψ := ψ) (η := η) (a := a) (ε := ε) (h := h)
          (τ := τ) (iiSub ht₀τ hAtt_int hu hs0)
        have hXs : |attackerValue Att M π ψ η a ε h s τ - attackerValue Att M π ψ η a ε h v τ| ≤
            C₂ * (v - u) :=
          (hX_lip s v hs0 hv hvs.le).trans (mul_le_mul_of_nonneg_left (by linarith [hs.1]) hC₂0)
        have htermX : |(h - attackerValue Att M π ψ η a ε h s τ) *
            (1 - Real.exp (-phiInterval Att a u s))| ≤ B₁ * (Real.exp B₂ * C₁) * (v - u) := by
          rw [abs_mul]
          have := mul_le_mul (hB₁ s hs0) (hexp_le s ⟨hs.1, hvs.le⟩) (abs_nonneg _) hB₁0
          linarith
        have h1 := le_abs_self (attackerValue Att M π ψ η a ε h s τ -
          attackerValue Att M π ψ η a ε h v τ)
        have h2 := le_abs_self ((h - attackerValue Att M π ψ η a ε h s τ) *
          (1 - Real.exp (-phiInterval Att a u s)))
        have h3 : 0 ≤ (B₁ * Real.exp B₂) * (Real.exp B₂ * C₁) * (v - u) := by
          have : 0 ≤ v - u := sub_nonneg.mpr huv; positivity
        dsimp only [L]; nlinarith
  change |optimalValue Att M π ψ η a ε h t₁ τ - optimalValue Att M π ψ η a ε h t₂ τ| ≤
    L * |t₁ - t₂|
  rcases le_total t₁ t₂ with h12 | h21
  · rw [abs_sub_comm t₁ t₂, abs_of_nonneg (sub_nonneg.mpr h12)]; exact hpair t₁ t₂ ht₁ ht₂ h12
  · rw [abs_sub_comm (optimalValue Att M π ψ η a ε h t₁ τ), abs_of_nonneg (sub_nonneg.mpr h21)]
    exact hpair t₂ t₁ ht₂ ht₁ h21

/-- Continuity of `t ↦ V(t, τ)` on `[t₀, τ]` for continuous paths `Att` and `M`. -/
theorem continuousOn_optimalValue {Att M : ℝ → ℝ} {π ψ η a ε h t₀ τ : ℝ} (ht₀τ : t₀ ≤ τ)
    (hAtt : ContinuousOn Att (Icc t₀ τ)) (hM : ContinuousOn M (Icc t₀ τ)) :
    ContinuousOn (fun t ↦ optimalValue Att M π ψ η a ε h t τ) (Icc t₀ τ) :=
  let ⟨_, hK⟩ := lipschitzOnWith_optimalValue ht₀τ hAtt hM
  hK.continuousOn

end OptimalValue

/-! ### 3. Obstacle Problem (Eq. (3.8)): ODE, Uniqueness, and First Hitting Time -/

section ObstacleProblem

private lemma isClosed_eq_attackerValue {Att M U : ℝ → ℝ} {π ψ η a ε h t τ : ℝ} (htτ : t ≤ τ)
    (hAtt : IntervalIntegrable Att volume t τ) (hM : IntervalIntegrable M volume t τ)
    (hU : ContinuousOn U (Icc t τ)) :
    IsClosed {s ∈ Icc t τ | U s = attackerValue Att M π ψ η a ε h s τ} := by
  have hEq : {s ∈ Icc t τ | U s = attackerValue Att M π ψ η a ε h s τ} =
      Icc t τ ∩ (fun s ↦ U s - attackerValue Att M π ψ η a ε h s τ) ⁻¹' {0} := by
    ext s; simp [sub_eq_zero]
  exact hEq ▸ (hU.sub (continuousOn_attackerValue htτ hAtt hM)).preimage_isClosed_of_isClosed
    isClosed_Icc (isClosed_singleton (x := (0 : ℝ)))

private lemma hasDerivAt_neg_phiInterval_right {Att : ℝ → ℝ} (a : ℝ) {t₀ τ t t₂ : ℝ}
    (ht₀τ : t₀ ≤ τ) (hAtt : ContinuousOn Att (Icc t₀ τ)) (ht : t ∈ Ioo t₀ τ)
    (ht₂ : t₂ ∈ Icc t₀ τ) :
    HasDerivAt (fun r ↦ -phiInterval Att a r t₂) (a * Att t) t := by
  let g : ℝ → ℝ := fun r ↦ ∫ u in t₀..r, a * Att u
  have hg_cont : ContinuousOn (fun u ↦ a * Att u) (Icc t₀ τ) := continuousOn_const.mul hAtt
  have hg_int : IntervalIntegrable (fun u ↦ a * Att u) volume t₀ τ :=
    hg_cont.intervalIntegrable_of_Icc ht₀τ
  have hd_g : HasDerivAt g (a * Att t) t :=
    intervalIntegral.integral_hasDerivAt_right
      (iiSub ht₀τ hg_int (left_mem_Icc.mpr ht₀τ) (Ioo_subset_Icc_self ht))
      ((hg_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht)
      (hg_cont.continuousAt (Icc_mem_nhds ht.1 ht.2))
  have heq : (fun r ↦ -phiInterval Att a r t₂) =ᶠ[𝓝 t] fun r ↦ g r - g t₂ := by
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with r hr
    have hsub := intervalIntegral.integral_interval_sub_left
      (iiSub ht₀τ hg_int (left_mem_Icc.mpr ht₀τ) ht₂)
      (iiSub ht₀τ hg_int (left_mem_Icc.mpr ht₀τ) hr)
    have : phiInterval Att a r t₂ = g t₂ - g r := by
      simpa only [phiInterval_apply, g] using hsub.symm
    linarith
  exact (hd_g.sub_const (g t₂)).congr_of_eventuallyEq heq

/-- On the waiting region `{V > X_0}` inside `(t₀, τ)`, `V(·, τ)` solves the continuation ODE
`\partial_t V = -a * Att_t * (h - V)` (Eq. (3.8)). -/
theorem hasDerivAt_optimalValue_of_gt {Att M : ℝ → ℝ} {π ψ η a ε h t₀ τ t : ℝ} (ht₀τ : t₀ ≤ τ)
    (hAtt : ContinuousOn Att (Icc t₀ τ)) (hM : ContinuousOn M (Icc t₀ τ))
    (ht : t ∈ Ioo t₀ τ)
    (hgt : attackerValue Att M π ψ η a ε h t τ < optimalValue Att M π ψ η a ε h t τ) :
    HasDerivAt (fun r ↦ optimalValue Att M π ψ η a ε h r τ)
      (-(a * Att t) * (h - optimalValue Att M π ψ η a ε h t τ)) t := by
  have hAtt_int : IntervalIntegrable Att volume t₀ τ := hAtt.intervalIntegrable_of_Icc ht₀τ
  have hM_int : IntervalIntegrable M volume t₀ τ := hM.intervalIntegrable_of_Icc ht₀τ
  have hdiff_cont : ContinuousAt
      (fun r ↦ optimalValue Att M π ψ η a ε h r τ - attackerValue Att M π ψ η a ε h r τ) t :=
    ((continuousOn_optimalValue ht₀τ hAtt hM).sub
      (continuousOn_attackerValue ht₀τ hAtt_int hM_int)).continuousAt (Icc_mem_nhds ht.1 ht.2)
  have hpos_nhds : ∀ᶠ r in 𝓝 t,
      attackerValue Att M π ψ η a ε h r τ < optimalValue Att M π ψ η a ε h r τ :=
    (hdiff_cont.eventually (Ioi_mem_nhds (sub_pos.mpr hgt))).mono fun _ hr ↦ sub_pos.mp hr
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.eventually_nhds_iff.mp
    (hpos_nhds.and (Ioo_mem_nhds ht.1 ht.2))
  let t₁ : ℝ := t - δ / 2
  let t₂ : ℝ := t + δ / 2
  have hsub_ball : ∀ r ∈ Icc t₁ t₂, dist r t < δ := fun r hr ↦ by
    dsimp only [t₁, t₂] at hr
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hr.1, hr.2]
  have ht₂_mem : t₂ ∈ Icc t₀ τ :=
    Ioo_subset_Icc_self
      (hδ_ball (hsub_ball t₂ (right_mem_Icc.mpr (by dsimp only [t₁, t₂]; linarith)))).2
  have heq : (fun r ↦ optimalValue Att M π ψ η a ε h r τ) =ᶠ[𝓝 t]
      fun r ↦ h - (h - optimalValue Att M π ψ η a ε h t₂ τ) *
        Real.exp (-phiInterval Att a r t₂) := by
    filter_upwards [Icc_mem_nhds (show t₁ < t by dsimp only [t₁]; linarith)
      (show t < t₂ by dsimp only [t₂]; linarith)] with r hr
    have hr0 : r ∈ Icc t₀ τ := Ioo_subset_Icc_self (hδ_ball (hsub_ball r hr)).2
    exact optimalValue_continuation_eq_of_gt hr.2 ht₂_mem.2
      (iiSub ht₀τ hAtt_int hr0 (right_mem_Icc.mpr ht₀τ))
      (iiSub ht₀τ hM_int hr0 (right_mem_Icc.mpr ht₀τ)) fun s hs ↦
        (hδ_ball (hsub_ball s ⟨hr.1.trans hs.1, hs.2.le⟩)).1
  have hd_rhs := (((hasDerivAt_neg_phiInterval_right a ht₀τ hAtt ht ht₂_mem).exp).const_mul
    (h - optimalValue Att M π ψ η a ε h t₂ τ)).const_sub h
  refine (hd_rhs.congr_of_eventuallyEq heq).congr_deriv ?_
  have hVt : optimalValue Att M π ψ η a ε h t τ =
      h - (h - optimalValue Att M π ψ η a ε h t₂ τ) * Real.exp (-phiInterval Att a t t₂) :=
    heq.self_of_nhds
  rw [hVt]
  ring

/-- Uniqueness for the obstacle problem Eq. (3.8): any continuous function `U` on
`[t₀, τ]` with `U(τ) = (1 - π) h`, `X_0 ≤ U`, integral superharmonicity, and solving
`\partial_t U = -a * Att_t * (h - U)` on `{U > X_0} ∩ (t₀, τ)` equals `optimalValue` on
`[t₀, τ]`. -/
theorem eq_optimalValue_of_obstacle {Att M U : ℝ → ℝ} {π ψ η a ε h t₀ τ : ℝ} (ht₀τ : t₀ ≤ τ)
    (hAtt : ContinuousOn Att (Icc t₀ τ)) (hM : ContinuousOn M (Icc t₀ τ))
    (hU_cont : ContinuousOn U (Icc t₀ τ))
    (hU_term : U τ = (1 - π) * h)
    (hU_ge : ∀ t ∈ Icc t₀ τ, attackerValue Att M π ψ η a ε h t τ ≤ U t)
    (hU_super : ∀ t t', t₀ ≤ t → t ≤ t' → t' ≤ τ →
      h - (h - U t') * Real.exp (-phiInterval Att a t t') ≤ U t)
    (hU_ode : ∀ t ∈ Ioo t₀ τ,
      attackerValue Att M π ψ η a ε h t τ < U t →
      HasDerivAt U (-(a * Att t) * (h - U t)) t) :
    EqOn U (fun t ↦ optimalValue Att M π ψ η a ε h t τ) (Icc t₀ τ) := by
  have hAtt_int : IntervalIntegrable Att volume t₀ τ := hAtt.intervalIntegrable_of_Icc ht₀τ
  have hM_int : IntervalIntegrable M volume t₀ τ := hM.intervalIntegrable_of_Icc ht₀τ
  intro t ht
  have hAtt_t := iiSub ht₀τ hAtt_int ht (right_mem_Icc.mpr ht₀τ)
  have hM_t := iiSub ht₀τ hM_int ht (right_mem_Icc.mpr ht₀τ)
  apply le_antisymm
  · by_contra hlt
    push Not at hlt
    let S : Set ℝ := {s ∈ Icc t τ | U s = attackerValue Att M π ψ η a ε h s τ}
    have hτ_mem : τ ∈ S := ⟨right_mem_Icc.mpr ht.2, by rw [hU_term, attackerValue_self]⟩
    have hS_closed : IsClosed S :=
      isClosed_eq_attackerValue ht.2 hAtt_t hM_t (hU_cont.mono (Icc_subset_Icc_left ht.1))
    let t₁ : ℝ := sInf S
    have ht₁_mem : t₁ ∈ S := hS_closed.csInf_mem ⟨τ, hτ_mem⟩ ⟨t, fun _ hs ↦ hs.1.1⟩
    have ht_lt_t₁ : t < t₁ := by
      rcases ht₁_mem.1.1.eq_or_lt with hEq | hLt
      · have hXt := attackerValue_le_optimalValue (π := π) (ψ := ψ) (η := η) (a := a) (ε := ε)
          (h := h) ht.2 hAtt_t hM_t
        have hUt : U t = attackerValue Att M π ψ η a ε h t τ := hEq ▸ ht₁_mem.2
        linarith
      · exact hLt
    let F : ℝ → ℝ := fun s ↦ (h - U s) * Real.exp (-phiInterval Att a t s)
    have ht₁0 : t₁ ∈ Icc t₀ τ := ⟨ht.1.trans ht₁_mem.1.1, ht₁_mem.1.2⟩
    have hphi_cont : ContinuousOn (fun s ↦ phiInterval Att a t s) (Icc t t₁) := by
      simpa only [phiInterval_apply, uIcc_of_le ht₁_mem.1.1] using
        intervalIntegral.continuousOn_primitive_interval'
          ((iiSub ht₀τ hAtt_int ht ht₁0).const_mul a) left_mem_uIcc
    have hF_cont : ContinuousOn F (Icc t t₁) :=
      (continuousOn_const.sub (hU_cont.mono (Icc_subset_Icc ht.1 ht₁_mem.1.2))).mul
        (Real.continuous_exp.comp_continuousOn hphi_cont.neg)
    have hF_deriv : ∀ s ∈ Ioo t t₁, HasDerivAt F 0 s := fun s hs ↦ by
      have hs0 : s ∈ Ioo t₀ τ := ⟨ht.1.trans_lt hs.1, hs.2.trans_le ht₁_mem.1.2⟩
      have hU_gt : attackerValue Att M π ψ η a ε h s τ < U s := by
        rcases (hU_ge s (Ioo_subset_Icc_self hs0)).eq_or_lt with hEq | hLt
        · have hle_t₁ : t₁ ≤ s := csInf_le ⟨t, fun _ hx ↦ hx.1.1⟩
            ⟨⟨hs.1.le, hs.2.le.trans ht₁_mem.1.2⟩, hEq.symm⟩
          linarith [hs.2]
        · exact hLt
      have hg_cont : ContinuousOn (fun u ↦ a * Att u) (Icc t₀ τ) := continuousOn_const.mul hAtt
      have hd_phi : HasDerivAt (fun r ↦ phiInterval Att a t r) (a * Att s) s := by
        simpa only [phiInterval_apply] using
          intervalIntegral.integral_hasDerivAt_right
            ((iiSub ht₀τ hAtt_int ht (Ioo_subset_Icc_self hs0)).const_mul a)
            ((hg_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo s hs0)
            (hg_cont.continuousAt (Icc_mem_nhds hs0.1 hs0.2))
      exact (((hU_ode s hs0 hU_gt).const_sub h).mul hd_phi.fun_neg.exp).congr_deriv (by ring)
    obtain ⟨_, _, hc⟩ := exists_hasDerivAt_eq_slope F (fun _ ↦ 0) ht_lt_t₁ hF_cont hF_deriv
    have hF_eq : F t₁ = F t := sub_eq_zero.mp ((div_eq_zero_iff.mp hc.symm).resolve_right
      (sub_ne_zero.mpr ht_lt_t₁.ne'))
    have hUt_eq : U t = stoppingPayoff Att M π ψ η a ε h t τ t₁ := by
      rw [stoppingPayoff_eq (iiSub ht₀τ hAtt_int ht ht₁0)]
      simp only [F, phiInterval_self, neg_zero, Real.exp_zero, mul_one, ht₁_mem.2] at hF_eq
      linarith
    have hle_V := stoppingPayoff_le_optimalValue (π := π) (ψ := ψ) (η := η) (a := a) (ε := ε)
      (h := h) ht.2 hAtt_t hM_t ht₁_mem.1
    linarith
  · dsimp only
    rw [optimalValue_apply]
    refine csSup_le ((nonempty_Icc.mpr ht.2).image _) ?_
    rintro _ ⟨s, hs, rfl⟩
    have hs0 : s ∈ Icc t₀ τ := ⟨ht.1.trans hs.1, hs.2⟩
    dsimp only
    rw [stoppingPayoff_eq (iiSub ht₀τ hAtt_int ht hs0)]
    have hge_s := hU_ge s hs0
    have hexp : 0 < Real.exp (-phiInterval Att a t s) := Real.exp_pos _
    have hsup := hU_super t s ht.1 hs.1 hs.2
    nlinarith

/-- First hitting time of the obstacle `{V = X_0}` in `[t, τ]`:
`σ*(t, τ) = inf {s ∈ [t, τ] | V(s, τ) = X_0(s, τ)}`. -/
noncomputable def optimalHittingTime (Att M : ℝ → ℝ) (π ψ η a ε h t τ : ℝ) : ℝ :=
  sInf {s ∈ Icc t τ |
    optimalValue Att M π ψ η a ε h s τ = attackerValue Att M π ψ η a ε h s τ}

/-- Unfolding identity for `optimalHittingTime`. -/
theorem optimalHittingTime_def (Att M : ℝ → ℝ) (π ψ η a ε h : ℝ) :
    optimalHittingTime Att M π ψ η a ε h = fun t τ ↦
      sInf {s ∈ Icc t τ |
        optimalValue Att M π ψ η a ε h s τ = attackerValue Att M π ψ η a ε h s τ} := by rfl

/-- Pointwise unfolding lemma for `optimalHittingTime`. -/
theorem optimalHittingTime_apply (Att M : ℝ → ℝ) (π ψ η a ε h t τ : ℝ) :
    optimalHittingTime Att M π ψ η a ε h t τ =
      sInf {s ∈ Icc t τ |
        optimalValue Att M π ψ η a ε h s τ = attackerValue Att M π ψ η a ε h s τ} := by rfl

/-- At the exit horizon `t = τ`, the first hitting time equals `τ`. -/
@[simp, grind =] theorem optimalHittingTime_self (Att M : ℝ → ℝ) (π ψ η a ε h τ : ℝ) :
    optimalHittingTime Att M π ψ η a ε h τ τ = τ := by
  rw [optimalHittingTime_apply]
  have hset : {s ∈ Icc τ τ |
      optimalValue Att M π ψ η a ε h s τ = attackerValue Att M π ψ η a ε h s τ} = {τ} := by
    ext s
    simp only [mem_ofPred_eq, Icc_self, mem_singleton_iff, and_iff_left_iff_imp]
    rintro rfl
    rw [optimalValue_self, attackerValue_self]
  rw [hset, csInf_singleton]

private lemma optimalHittingTime_mem_contact {Att M : ℝ → ℝ} {π ψ η a ε h t τ : ℝ} (htτ : t ≤ τ)
    (hAtt : ContinuousOn Att (Icc t τ)) (hM : ContinuousOn M (Icc t τ)) :
    optimalHittingTime Att M π ψ η a ε h t τ ∈
      {s ∈ Icc t τ |
        optimalValue Att M π ψ η a ε h s τ = attackerValue Att M π ψ η a ε h s τ} := by
  rw [optimalHittingTime_apply]
  exact (isClosed_eq_attackerValue htτ (hAtt.intervalIntegrable_of_Icc htτ)
    (hM.intervalIntegrable_of_Icc htτ) (continuousOn_optimalValue htτ hAtt hM)).csInf_mem
    ⟨τ, right_mem_Icc.mpr htτ, by rw [optimalValue_self, attackerValue_self]⟩
    ⟨t, fun _ hs ↦ hs.1.1⟩

/-- The first hitting time `σ*(t, τ)` lies in `[t, τ]`. -/
theorem optimalHittingTime_mem_Icc {Att M : ℝ → ℝ} {π ψ η a ε h t τ : ℝ} (htτ : t ≤ τ)
    (hAtt : ContinuousOn Att (Icc t τ)) (hM : ContinuousOn M (Icc t τ)) :
    optimalHittingTime Att M π ψ η a ε h t τ ∈ Icc t τ :=
  (optimalHittingTime_mem_contact htτ hAtt hM).1

/-- At the first hitting time `σ*(t, τ)`, the value meets the obstacle:
`V(σ*, τ) = X_0(σ*, τ)`. -/
theorem optimalValue_optimalHittingTime_eq {Att M : ℝ → ℝ} {π ψ η a ε h t τ : ℝ} (htτ : t ≤ τ)
    (hAtt : ContinuousOn Att (Icc t τ)) (hM : ContinuousOn M (Icc t τ)) :
    optimalValue Att M π ψ η a ε h (optimalHittingTime Att M π ψ η a ε h t τ) τ =
      attackerValue Att M π ψ η a ε h (optimalHittingTime Att M π ψ η a ε h t τ) τ :=
  (optimalHittingTime_mem_contact htτ hAtt hM).2

/-- Optimality of the first hitting time of `{V = X_0}`:
`V(t, τ) = J(t, τ; σ*(t, τ))`. -/
theorem optimalHittingTime_is_optimal {Att M : ℝ → ℝ} {π ψ η a ε h t τ : ℝ} (htτ : t ≤ τ)
    (hAtt : ContinuousOn Att (Icc t τ)) (hM : ContinuousOn M (Icc t τ)) :
    optimalValue Att M π ψ η a ε h t τ =
      stoppingPayoff Att M π ψ η a ε h t τ (optimalHittingTime Att M π ψ η a ε h t τ) := by
  have hAtt_int : IntervalIntegrable Att volume t τ := hAtt.intervalIntegrable_of_Icc htτ
  have hM_int : IntervalIntegrable M volume t τ := hM.intervalIntegrable_of_Icc htτ
  set σ := optimalHittingTime Att M π ψ η a ε h t τ
  have hσ_mem := optimalHittingTime_mem_Icc (π := π) (ψ := ψ) (η := η) (a := a) (ε := ε) (h := h)
    htτ hAtt hM
  have hσ_eq := optimalValue_optimalHittingTime_eq (π := π) (ψ := ψ) (η := η) (a := a) (ε := ε)
    (h := h) htτ hAtt hM
  have hgt : ∀ s ∈ Ico t σ,
      attackerValue Att M π ψ η a ε h s τ < optimalValue Att M π ψ η a ε h s τ := by
    intro s hs
    have hs_mem : s ∈ Icc t τ := ⟨hs.1, hs.2.le.trans hσ_mem.2⟩
    rcases (attackerValue_le_optimalValue (π := π) (ψ := ψ) (η := η) (a := a) (ε := ε) (h := h)
      hs_mem.2 (iiSub htτ hAtt_int hs_mem (right_mem_Icc.mpr htτ))
      (iiSub htτ hM_int hs_mem (right_mem_Icc.mpr htτ))).eq_or_lt with hEq | hLt
    · have hle_σ : σ ≤ s := csInf_le ⟨t, fun _ hx ↦ hx.1.1⟩ ⟨hs_mem, hEq.symm⟩
      linarith [hs.2]
    · exact hLt
  rw [optimalValue_continuation_eq_of_gt hσ_mem.1 hσ_mem.2 hAtt_int hM_int hgt, hσ_eq,
    stoppingPayoff_eq (iiSub htτ hAtt_int (left_mem_Icc.mpr htτ) hσ_mem)]

end ObstacleProblem

/-! ### 4. Attack Regions, Rule Independence (`lem:ruleinv`), and Rule Separation -/

section RuleIndependence

/-- Optimal stopping attack region `{(t, τ) | t < τ ∧ V(t, τ) = X_0(t, τ)}`. -/
def optimalAttackRegion (Att M : ℝ → ℝ) (π ψ η a ε h : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 < p.2 ∧
    optimalValue Att M π ψ η a ε h p.1 p.2 = attackerValue Att M π ψ η a ε h p.1 p.2}

/-- Unfolding identity for `optimalAttackRegion`. -/
theorem optimalAttackRegion_def (Att M : ℝ → ℝ) (π ψ η a ε h : ℝ) :
    optimalAttackRegion Att M π ψ η a ε h =
      {p | p.1 < p.2 ∧
        optimalValue Att M π ψ η a ε h p.1 p.2 = attackerValue Att M π ψ η a ε h p.1 p.2} := by
  rfl

/-- Optimal stopping attack region with ties broken toward waiting:
`{(t, τ) | t < τ ∧ V(t, τ) = X_0(t, τ) ∧ W_0(t, τ) < V(t, τ)}`. -/
def strictOptimalAttackRegion (Att M : ℝ → ℝ) (π ψ η a ε h : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 < p.2 ∧
    optimalValue Att M π ψ η a ε h p.1 p.2 = attackerValue Att M π ψ η a ε h p.1 p.2 ∧
    nonAttackerValue Att π a h p.1 p.2 < optimalValue Att M π ψ η a ε h p.1 p.2}

/-- Unfolding identity for `strictOptimalAttackRegion`. -/
theorem strictOptimalAttackRegion_def (Att M : ℝ → ℝ) (π ψ η a ε h : ℝ) :
    strictOptimalAttackRegion Att M π ψ η a ε h =
      {p | p.1 < p.2 ∧
        optimalValue Att M π ψ η a ε h p.1 p.2 = attackerValue Att M π ψ η a ε h p.1 p.2 ∧
        nonAttackerValue Att π a h p.1 p.2 < optimalValue Att M π ψ η a ε h p.1 p.2} := by rfl

/-- First-passage control attack region `{(t, τ) | t < τ ∧ G(t, τ) > 0}` (Eq. (3.9)). -/
def firstPassageAttackRegion (Att M : ℝ → ℝ) (π ψ η a ε h : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 < p.2 ∧ 0 < attackGain Att M π ψ η a ε h p.1 p.2}

/-- Unfolding identity for `firstPassageAttackRegion`. -/
theorem firstPassageAttackRegion_def (Att M : ℝ → ℝ) (π ψ η a ε h : ℝ) :
    firstPassageAttackRegion Att M π ψ η a ε h =
      {p | p.1 < p.2 ∧ 0 < attackGain Att M π ψ η a ε h p.1 p.2} := by rfl

/-- Pointwise inclusion `{V = X_0} ⊆ {G ≥ 0}` for interval-integrable paths. -/
theorem attackGain_nonneg_of_mem_optimalAttackRegion {Att M : ℝ → ℝ} {π ψ η a ε h t τ : ℝ}
    (hAtt : IntervalIntegrable Att volume t τ) (hM : IntervalIntegrable M volume t τ)
    (hp : (t, τ) ∈ optimalAttackRegion Att M π ψ η a ε h) :
    0 ≤ attackGain Att M π ψ η a ε h t τ := by
  have hle : nonAttackerValue Att π a h t τ ≤ optimalValue Att M π ψ η a ε h t τ :=
    nonAttackerValue_le_optimalValue hp.1.le hAtt hM
  rw [attackGain_apply, ← hp.2]
  linarith

/-- Global region inclusion `{V = X_0} ⊆ {G ≥ 0}` for locally integrable paths. -/
theorem optimalAttackRegion_subset_gain_nonneg {Att M : ℝ → ℝ} {π ψ η a ε h : ℝ}
    (hAtt : LocallyIntegrable Att volume) (hM : LocallyIntegrable M volume) :
    optimalAttackRegion Att M π ψ η a ε h ⊆
      {p | p.1 < p.2 ∧ 0 ≤ attackGain Att M π ψ η a ε h p.1 p.2} :=
  fun _ hp ↦ ⟨hp.1, attackGain_nonneg_of_mem_optimalAttackRegion
    (hAtt.integrableOn_isCompact isCompact_uIcc).intervalIntegrable
    (hM.integrableOn_isCompact isCompact_uIcc).intervalIntegrable hp⟩

/-- With ties broken toward waiting, the optimal attack region is contained in the first-passage
attack region: `{V = X_0 ∧ V > W_0} ⊆ {G > 0}`. -/
theorem strictOptimalAttackRegion_subset_firstPassage (Att M : ℝ → ℝ) (π ψ η a ε h : ℝ) :
    strictOptimalAttackRegion Att M π ψ η a ε h ⊆
      firstPassageAttackRegion Att M π ψ η a ε h := fun _ hp ↦
  ⟨hp.1, by rw [attackGain_apply, ← hp.2.1]; exact sub_pos.mpr hp.2.2⟩

/-- **Ever attacking is rule-independent (`lem:ruleinv`)**: an agent on `[t₀, τ)` strictly gains
from optimal stopping over never attacking (`V(t₀, τ) > W_0(t₀, τ)`) if and only if
`G(s, τ) > 0` for some `s ∈ [t₀, τ)`. -/
theorem lem_ruleinv {Att M : ℝ → ℝ} {π ψ η a ε h t₀ τ : ℝ} (ht₀τ : t₀ ≤ τ)
    (hAtt : IntervalIntegrable Att volume t₀ τ) (hM : IntervalIntegrable M volume t₀ τ) :
    optimalValue Att M π ψ η a ε h t₀ τ > nonAttackerValue Att π a h t₀ τ ↔
      ∃ s ∈ Ico t₀ τ, 0 < attackGain Att M π ψ η a ε h s τ := by
  constructor
  · intro hgt
    obtain ⟨s, hs, hs_eq⟩ := exists_optimal_stopping_time (π := π) (ψ := ψ) (η := η) (a := a)
      (ε := ε) (h := h) ht₀τ hAtt hM
    have hdiff : Real.exp (-phiInterval Att a t₀ s) * attackGain Att M π ψ η a ε h s τ > 0 := by
      rw [← stoppingPayoff_sub_nonAttackerValue hs.1 hs.2 hAtt, ← hs_eq]; exact sub_pos.mpr hgt
    have hG_pos := pos_of_mul_pos_right hdiff (Real.exp_pos _).le
    refine ⟨s, ⟨hs.1, ?_⟩, hG_pos⟩
    rcases hs.2.eq_or_lt with rfl | hlt
    · simp at hG_pos
    · exact hlt
  · rintro ⟨s, hs, hG_pos⟩
    have hdiff : stoppingPayoff Att M π ψ η a ε h t₀ τ s - nonAttackerValue Att π a h t₀ τ > 0 := by
      rw [stoppingPayoff_sub_nonAttackerValue hs.1 hs.2.le hAtt]
      exact mul_pos (Real.exp_pos _) hG_pos
    have hle := stoppingPayoff_le_optimalValue (π := π) (ψ := ψ) (η := η) (a := a) (ε := ε) (h := h)
      ht₀τ hAtt hM ⟨hs.1, hs.2.le⟩
    linarith

/-- Attack-region form of `lem:ruleinv`: an agent on `[t₀, τ)` enters the tie-broken optimal
attack region if and only if it enters the first-passage attack region. -/
theorem lem_ruleinv_strictOptimalAttackRegion {Att M : ℝ → ℝ} {π ψ η a ε h t₀ τ : ℝ}
    (ht₀τ : t₀ ≤ τ) (hAtt : IntervalIntegrable Att volume t₀ τ)
    (hM : IntervalIntegrable M volume t₀ τ) :
    (∃ s ∈ Ico t₀ τ, (s, τ) ∈ strictOptimalAttackRegion Att M π ψ η a ε h) ↔
      ∃ s ∈ Ico t₀ τ, (s, τ) ∈ firstPassageAttackRegion Att M π ψ η a ε h := by
  constructor
  · rintro ⟨s, hs, hmem⟩
    exact ⟨s, hs, strictOptimalAttackRegion_subset_firstPassage Att M π ψ η a ε h hmem⟩
  · rintro ⟨s₀, hs₀, hmem⟩
    have hgt := (lem_ruleinv ht₀τ hAtt hM).mpr ⟨s₀, hs₀, hmem.2⟩
    obtain ⟨s, hs, hs_eq⟩ := exists_optimal_stopping_time (π := π) (ψ := ψ) (η := η) (a := a)
      (ε := ε) (h := h) ht₀τ hAtt hM
    have hdiff : Real.exp (-phiInterval Att a t₀ s) * attackGain Att M π ψ η a ε h s τ > 0 := by
      rw [← stoppingPayoff_sub_nonAttackerValue hs.1 hs.2 hAtt, ← hs_eq]; exact sub_pos.mpr hgt
    have hG_pos := pos_of_mul_pos_right hdiff (Real.exp_pos _).le
    have hs_lt : s < τ := by
      rcases hs.2.eq_or_lt with rfl | hlt
      · simp at hG_pos
      · exact hlt
    have hV_eq_X : optimalValue Att M π ψ η a ε h s τ = attackerValue Att M π ψ η a ε h s τ := by
      have hle1 := attackerValue_le_optimalValue (π := π) (ψ := ψ) (η := η) (a := a) (ε := ε)
        (h := h) hs.2 (iiSub ht₀τ hAtt hs (right_mem_Icc.mpr ht₀τ))
        (iiSub ht₀τ hM hs (right_mem_Icc.mpr ht₀τ))
      have hcont := optimalValue_continuation_le (π := π) (ψ := ψ) (η := η) (a := a) (ε := ε)
        (h := h) hs.1 hs.2 hAtt hM
      have hJ := stoppingPayoff_eq (M := M) (π := π) (ψ := ψ) (η := η) (a := a) (ε := ε) (h := h)
        (τ := τ) (iiSub ht₀τ hAtt (left_mem_Icc.mpr ht₀τ) hs)
      have hexp : 0 < Real.exp (-phiInterval Att a t₀ s) := Real.exp_pos _
      nlinarith
    refine ⟨s, ⟨hs.1, hs_lt⟩, hs_lt, hV_eq_X, ?_⟩
    rw [attackGain_apply, ← hV_eq_X] at hG_pos
    linarith

private lemma integral_exp_linear (k c u v : ℝ) :
    ∫ s in u..v, k * Real.exp (-(k * (s - c))) =
      Real.exp (-(k * (u - c))) - Real.exp (-(k * (v - c))) := by
  let F : ℝ → ℝ := fun s ↦ (-1 : ℝ) * Real.exp ((-k) * (s - c))
  have hF_deriv : ∀ s ∈ uIcc u v, HasDerivAt F (k * Real.exp (-(k * (s - c)))) s := fun s _ ↦ by
    have hlin : HasDerivAt (fun x ↦ (-k) * (x - c)) (-k) s := by
      simpa only [mul_one] using ((hasDerivAt_id' s).sub_const c).const_mul (-k)
    refine ((hlin.exp).const_mul (-1)).congr_deriv ?_
    simp only [neg_mul]
    ring
  have hcont : Continuous fun s ↦ k * Real.exp (-(k * (s - c))) :=
    continuous_const.mul (Real.continuous_exp.comp
      ((continuous_const.mul (continuous_id.sub continuous_const)).neg))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv (hcont.intervalIntegrable u v)]
  simp only [F, neg_mul]; ring

/-- Exact integral representation of `attackGain` in terms of `bracket` when `Att ≡ 0` on
`[t, τ]`: `G(t, τ) = ∫ s in t..τ, exp (-((ψ + η) * (s - t))) * B(s)`. -/
theorem attackGain_eq_integral_bracket_of_zero_att {Att M : ℝ → ℝ} {π ψ η a ε h t τ : ℝ}
    (htτ : t ≤ τ) (hAtt : EqOn Att (fun _ ↦ 0) (Icc t τ))
    (hM : IntervalIntegrable M volume t τ) :
    attackGain Att M π ψ η a ε h t τ =
      ∫ s in t..τ, Real.exp (-((ψ + η) * (s - t))) * bracket π ψ η a ε h M s := by
  have hphi_zero : ∀ s ∈ Icc t τ, phiInterval Att a t s = 0 := fun s hs ↦
    phiInterval_eq_zero_of_eqOn hs.1 (hAtt.mono (Icc_subset_Icc_right hs.2))
  have hW : nonAttackerValue Att π a h t τ = (1 - π) * h := by
    rw [nonAttackerValue_apply, hphi_zero τ (right_mem_Icc.mpr htτ)]
    simp only [neg_zero, Real.exp_zero, mul_one]; ring
  have hX_congr :
      (∫ s in t..τ, Real.exp (-((ψ + η) * (s - t) + phiInterval Att a t s)) *
          ((ψ + a * Att s) * h + ε * a * socialValue π h M s)) =
      ∫ s in t..τ, Real.exp (-((ψ + η) * (s - t))) * (ψ * h + ε * a * (π * h * M s)) :=
    intervalIntegral.integral_congr fun s hs ↦ by
      have hs' : s ∈ Icc t τ := uIcc_of_le htτ ▸ hs
      rw [hphi_zero s hs', add_zero, hAtt hs', mul_zero, add_zero, socialValue_apply]
  have hexp_c : Continuous fun s ↦ Real.exp (-((ψ + η) * (s - t))) :=
    Real.continuous_exp.comp ((continuous_const.mul (continuous_id.sub continuous_const)).neg)
  have hint1 : IntervalIntegrable
      (fun s ↦ -(1 - π) * h * ((ψ + η) * Real.exp (-((ψ + η) * (s - t))))) volume t τ :=
    ((continuous_const.mul hexp_c).const_mul _).intervalIntegrable t τ
  have hint2 : IntervalIntegrable
      (fun s ↦ Real.exp (-((ψ + η) * (s - t))) * (ψ * h + ε * a * (π * h * M s))) volume t τ :=
    (intervalIntegrable_const.add ((hM.const_mul (π * h)).const_mul (ε * a))).continuousOn_mul
      hexp_c.continuousOn
  have hterm : (1 - π) * h * Real.exp (-((ψ + η) * (τ - t))) - (1 - π) * h =
      ∫ s in t..τ, -(1 - π) * h * ((ψ + η) * Real.exp (-((ψ + η) * (s - t)))) := by
    rw [intervalIntegral.integral_const_mul, integral_exp_linear]
    simp only [sub_self, mul_zero, neg_zero, Real.exp_zero]; ring
  rw [attackGain_apply, attackerValue_apply, hW, hphi_zero τ (right_mem_Icc.mpr htτ), add_zero,
    hX_congr]
  calc (1 - π) * h * Real.exp (-((ψ + η) * (τ - t))) +
        (∫ s in t..τ, Real.exp (-((ψ + η) * (s - t))) * (ψ * h + ε * a * (π * h * M s))) -
        (1 - π) * h
      = (∫ s in t..τ, -(1 - π) * h * ((ψ + η) * Real.exp (-((ψ + η) * (s - t))))) +
        ∫ s in t..τ, Real.exp (-((ψ + η) * (s - t))) * (ψ * h + ε * a * (π * h * M s)) := by
          rw [← hterm]; ring
    _ = ∫ s in t..τ, (-(1 - π) * h * ((ψ + η) * Real.exp (-((ψ + η) * (s - t)))) +
        Real.exp (-((ψ + η) * (s - t))) * (ψ * h + ε * a * (π * h * M s))) :=
          (intervalIntegral.integral_add hint1 hint2).symm
    _ = ∫ s in t..τ, Real.exp (-((ψ + η) * (s - t))) * bracket π ψ η a ε h M s :=
          intervalIntegral.integral_congr fun s _ ↦ by rw [bracket_apply]; ring

private lemma intervalIntegrable_exp_mul_bracket {M : ℝ → ℝ} {π ψ η a ε h c u v : ℝ}
    (hM : IntervalIntegrable M volume u v) :
    IntervalIntegrable
      (fun s ↦ Real.exp (-((ψ + η) * (s - c))) * bracket π ψ η a ε h M s) volume u v := by
  have hB : IntervalIntegrable (fun s ↦ bracket π ψ η a ε h M s) volume u v := by
    have : (fun s ↦ bracket π ψ η a ε h M s) =
        fun s ↦ (π * h * ψ - (1 - π) * η * h) + (π * h * (ε * a)) * M s := by
      ext s; rw [bracket_apply]; ring
    rw [this]; exact intervalIntegrable_const.add (hM.const_mul _)
  exact hB.continuousOn_mul (Real.continuous_exp.comp
    ((continuous_const.mul (continuous_id.sub continuous_const)).neg)).continuousOn

/-- **Strict separation of optimal stopping and first-passage rules**: when `Att ≡ 0` on `[t, τ]`,
`t < s₁ < τ`, `ψ + η ≥ 0`, `B(s) < 0` on `[t, s₁)`, and `G(t, τ) > 0`, waiting until `s₁` yields
`G(t, τ) < G(s₁, τ)` and hence `X_0(t, τ) < V(t, τ)`. -/
theorem strict_separation_of_bracket_neg {Att M : ℝ → ℝ} {π ψ η a ε h t s₁ τ : ℝ}
    (hts₁ : t < s₁) (hs₁τ : s₁ < τ)
    (hAtt : EqOn Att (fun _ ↦ 0) (Icc t τ)) (hM : IntervalIntegrable M volume t τ)
    (hk : 0 ≤ ψ + η) (hB_neg : ∀ s ∈ Ico t s₁, bracket π ψ η a ε h M s < 0)
    (hG_pos : 0 < attackGain Att M π ψ η a ε h t τ) :
    attackGain Att M π ψ η a ε h t τ < attackGain Att M π ψ η a ε h s₁ τ ∧
      attackerValue Att M π ψ η a ε h t τ < optimalValue Att M π ψ η a ε h t τ := by
  have htτ := hts₁.le.trans hs₁τ.le
  have hM₁ := iiSub htτ hM (left_mem_Icc.mpr htτ) ⟨hts₁.le, hs₁τ.le⟩
  have hM₂ := iiSub htτ hM ⟨hts₁.le, hs₁τ.le⟩ (right_mem_Icc.mpr htτ)
  have hsplit : attackGain Att M π ψ η a ε h t τ =
      (∫ s in t..s₁, Real.exp (-((ψ + η) * (s - t))) * bracket π ψ η a ε h M s) +
        Real.exp (-((ψ + η) * (s₁ - t))) * attackGain Att M π ψ η a ε h s₁ τ := by
    rw [attackGain_eq_integral_bracket_of_zero_att htτ hAtt hM,
      ← intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_exp_mul_bracket hM₁) (intervalIntegrable_exp_mul_bracket hM₂),
      attackGain_eq_integral_bracket_of_zero_att hs₁τ.le
        (hAtt.mono (Icc_subset_Icc_left hts₁.le)) hM₂,
      ← intervalIntegral.integral_const_mul]
    exact congrArg _ (intervalIntegral.integral_congr fun s _ ↦ by
      rw [← mul_assoc, ← Real.exp_add]; congr 2; ring)
  have hfirst_neg :
      ∫ s in t..s₁, Real.exp (-((ψ + η) * (s - t))) * bracket π ψ η a ε h M s < 0 := by
    let f : ℝ → ℝ := fun s ↦ -(Real.exp (-((ψ + η) * (s - t))) * bracket π ψ η a ε h M s)
    suffices hpos : 0 < ∫ s in t..s₁, f s by
      have : ∫ s in t..s₁, f s =
          -(∫ s in t..s₁, Real.exp (-((ψ + η) * (s - t))) * bracket π ψ η a ε h M s) :=
        intervalIntegral.integral_neg
      linarith
    rw [intervalIntegral.integral_of_le hts₁.le]
    have hf_nonneg : 0 ≤ᵐ[volume.restrict (Ioc t s₁)] f := by
      change ∀ᵐ s ∂volume.restrict (Ioc t s₁), 0 ≤ f s
      rw [ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [(by rw [ae_iff]; simp : ∀ᵐ s ∂volume, s ≠ s₁)] with s hs_ne hs_mem
      have := hB_neg s ⟨hs_mem.1.le, lt_of_le_of_ne hs_mem.2 hs_ne⟩
      have := Real.exp_pos (-((ψ + η) * (s - t)))
      dsimp only [f]; nlinarith
    rw [setIntegral_pos_iff_support_of_nonneg_ae hf_nonneg
      ((intervalIntegrable_exp_mul_bracket hM₁).neg).1]
    have hsub : Ioo t s₁ ⊆ Function.support f ∩ Ioc t s₁ := fun s hs ↦
      ⟨(show 0 < f s by
        have := hB_neg s ⟨hs.1.le, hs.2⟩
        have := Real.exp_pos (-((ψ + η) * (s - t)))
        dsimp only [f]; nlinarith).ne', hs.1, hs.2.le⟩
    exact lt_of_lt_of_le (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hts₁))
      (measure_mono hsub)
  have hexp_pos : 0 < Real.exp (-((ψ + η) * (s₁ - t))) := Real.exp_pos _
  have hGs₁_pos : 0 < attackGain Att M π ψ η a ε h s₁ τ :=
    pos_of_mul_pos_right (by linarith) hexp_pos.le
  have hexp_le_one : Real.exp (-((ψ + η) * (s₁ - t))) ≤ 1 := by rw [Real.exp_le_one_iff]; nlinarith
  have hG_lt : attackGain Att M π ψ η a ε h t τ < attackGain Att M π ψ η a ε h s₁ τ := by nlinarith
  have hAtt_int : IntervalIntegrable Att volume t τ :=
    (intervalIntegrable_congr_uIoo (g := fun _ ↦ (0 : ℝ)) fun s hs ↦ by
      rw [uIoo_of_le htτ] at hs; exact hAtt (Ioo_subset_Icc_self hs)).mpr intervalIntegrable_const
  have hsub := stoppingPayoff_sub_nonAttackerValue (M := M) (π := π) (ψ := ψ) (η := η) (a := a)
    (ε := ε) (h := h) hts₁.le hs₁τ.le hAtt_int
  rw [phiInterval_eq_zero_of_eqOn hts₁.le (hAtt.mono (Icc_subset_Icc_right hs₁τ.le)), neg_zero,
    Real.exp_zero, one_mul] at hsub
  have hJ_le := stoppingPayoff_le_optimalValue (π := π) (ψ := ψ) (η := η) (a := a) (ε := ε)
    (h := h) htτ hAtt_int hM ⟨hts₁.le, hs₁τ.le⟩
  rw [attackGain_apply] at hG_lt
  exact ⟨by rw [attackGain_apply]; exact hG_lt, by linarith⟩

/-- Concrete non-degenerate numerical witness showing strict separation between the first-passage
rule and the optimal stopping rule: with `h = 1, ψ = 1, η = 1, a = 1, ε = 1/2, π = 1/3`,
`Att ≡ 0`, and `M(s) = 0` on `[0, 1)` jumping to `M(s) = 10` on `[1, 2]`, at `(t, τ) = (9/10, 2)`
we have `G(9/10, 2) > 0` while `X_0(9/10, 2) < V(9/10, 2)`. -/
theorem exists_rule_separation_witness :
    ∃ (Att M : ℝ → ℝ) (π ψ η a ε h t τ : ℝ),
      0 < h ∧ 0 < ψ ∧ 0 < η ∧ 0 < a ∧ 0 < ε ∧ 0 < π ∧ π < 1 ∧ t < τ ∧
      IntervalIntegrable Att volume t τ ∧ IntervalIntegrable M volume t τ ∧
      0 < attackGain Att M π ψ η a ε h t τ ∧
      attackerValue Att M π ψ η a ε h t τ < optimalValue Att M π ψ η a ε h t τ := by
  let Att : ℝ → ℝ := fun _ ↦ 0
  let M : ℝ → ℝ := fun s ↦ if s < 1 then 0 else 10
  have hM₁ : IntervalIntegrable M volume (9 / 10 : ℝ) 1 :=
    (intervalIntegrable_congr_uIoo (g := fun _ ↦ (0 : ℝ)) fun s hs ↦ by
      rw [uIoo_of_le (by norm_num : (9 / 10 : ℝ) ≤ 1)] at hs; simp [M, hs.2]).mpr
      intervalIntegrable_const
  have hM₂ : IntervalIntegrable M volume (1 : ℝ) 2 :=
    (intervalIntegrable_congr_uIoo (g := fun _ ↦ (10 : ℝ)) fun s hs ↦ by
      rw [uIoo_of_le (by norm_num : (1 : ℝ) ≤ 2)] at hs; simp [M, not_lt.mpr hs.1.le]).mpr
      intervalIntegrable_const
  have hM_int : IntervalIntegrable M volume (9 / 10 : ℝ) 2 := hM₁.trans hM₂
  have hAtt_zero : EqOn Att (fun _ ↦ 0) (Icc (9 / 10 : ℝ) 2) := fun _ _ ↦ rfl
  have hB_left : ∀ s ∈ Ico (9 / 10 : ℝ) 1, bracket (1 / 3) 1 1 1 (1 / 2) 1 M s = -(1 / 3) :=
    fun s hs ↦ by rw [bracket_apply]; simp only [M, hs.2, ↓reduceIte]; norm_num
  have hB_right : ∀ s ∈ Icc (1 : ℝ) 2, bracket (1 / 3) 1 1 1 (1 / 2) 1 M s = 4 / 3 :=
    fun s hs ↦ by rw [bracket_apply]; simp only [M, not_lt.mpr hs.1, ↓reduceIte]; norm_num
  have hG_pos : 0 < attackGain Att M (1 / 3) 1 1 1 (1 / 2) 1 (9 / 10) 2 := by
    rw [attackGain_eq_integral_bracket_of_zero_att (by norm_num) hAtt_zero hM_int,
      ← intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_exp_mul_bracket hM₁) (intervalIntegrable_exp_mul_bracket hM₂)]
    have hval1 : (∫ s in (9 / 10 : ℝ)..1,
          Real.exp (-((1 + 1) * (s - 9 / 10))) * bracket (1 / 3) 1 1 1 (1 / 2) 1 M s) =
        -(1 / 6) * (1 - Real.exp (-(1 / 5))) := by
      have hcongr : (∫ s in (9 / 10 : ℝ)..1,
            Real.exp (-((1 + 1) * (s - 9 / 10))) * bracket (1 / 3) 1 1 1 (1 / 2) 1 M s) =
          ∫ s in (9 / 10 : ℝ)..1, (-(1 / 6)) * (2 * Real.exp (-(2 * (s - 9 / 10)))) := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [(by rw [ae_iff]; simp : ∀ᵐ s ∂volume, s ≠ (1 : ℝ))] with s hne hm
        rw [uIoc_of_le (by norm_num : (9 / 10 : ℝ) ≤ 1)] at hm
        rw [hB_left s ⟨hm.1.le, lt_of_le_of_ne hm.2 hne⟩]; norm_num; ring
      rw [hcongr, intervalIntegral.integral_const_mul, integral_exp_linear]; norm_num
    have hval2 : (∫ s in (1 : ℝ)..2,
          Real.exp (-((1 + 1) * (s - 9 / 10))) * bracket (1 / 3) 1 1 1 (1 / 2) 1 M s) =
        (2 / 3) * (Real.exp (-(1 / 5)) - Real.exp (-(11 / 5))) := by
      have hcongr : (∫ s in (1 : ℝ)..2,
            Real.exp (-((1 + 1) * (s - 9 / 10))) * bracket (1 / 3) 1 1 1 (1 / 2) 1 M s) =
          ∫ s in (1 : ℝ)..2, (2 / 3) * (2 * Real.exp (-(2 * (s - 9 / 10)))) :=
        intervalIntegral.integral_congr fun s hs ↦ by
          rw [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at hs; rw [hB_right s hs]; norm_num; ring
      rw [hcongr, intervalIntegral.integral_const_mul, integral_exp_linear]; norm_num
    rw [hval1, hval2]
    have he1 : 4 / 5 ≤ Real.exp (-(1 / 5 : ℝ)) := by linarith [Real.add_one_le_exp (-(1 / 5 : ℝ))]
    have he2 : 3 ≤ Real.exp (2 : ℝ) := by linarith [Real.add_one_le_exp (2 : ℝ)]
    have he_neg2 : Real.exp (-(2 : ℝ)) ≤ 1 / 3 := by
      rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) he2
    have hprod : Real.exp (-(11 / 5 : ℝ)) = Real.exp (-(1 / 5 : ℝ)) * Real.exp (-(2 : ℝ)) := by
      rw [← Real.exp_add]; congr 1; norm_num
    rw [hprod]; nlinarith [Real.exp_pos (-(1 / 5 : ℝ))]
  have hsep := strict_separation_of_bracket_neg (Att := Att) (M := M) (π := 1 / 3) (ψ := 1)
    (η := 1) (a := 1) (ε := 1 / 2) (h := 1) (t := 9 / 10) (s₁ := 1) (τ := 2)
    (by norm_num) (by norm_num) hAtt_zero hM_int (by norm_num)
    (fun s hs ↦ by rw [hB_left s hs]; norm_num) hG_pos
  exact ⟨Att, M, 1 / 3, 1, 1, 1, 1 / 2, 1, 9 / 10, 2, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, intervalIntegrable_const,
    hM_int, hG_pos, hsep.2⟩

end RuleIndependence

/-! ### 5. Discrete Obstacle Recursion -/

section DiscreteObstacle

/-- Backward discrete obstacle recursion on a grid of `N` steps with terminal payoff `(1 - π) h`,
step hazard increments `dPhi : Fin N → ℝ`, and attacker values `X : Fin (N + 1) → ℝ`:
`V_N = (1 - π) h`, `V_i = max (X_i) (h - (h - V_{i+1}) * exp (-dPhi_i))`. -/
noncomputable def discreteObstacleValue {N : ℕ} (π h : ℝ)
    (dPhi : Fin N → ℝ) (X : Fin (N + 1) → ℝ) : Fin (N + 1) → ℝ :=
  Fin.reverseInduction ((1 - π) * h)
    (fun i vNext ↦ max (X i.castSucc) (h - (h - vNext) * Real.exp (-dPhi i)))

/-- Discrete one-step continuation value `C_i = h - (h - V_{i+1}) * exp (-dPhi_i)`. -/
noncomputable def discreteContinuationValue {N : ℕ} (π h : ℝ)
    (dPhi : Fin N → ℝ) (X : Fin (N + 1) → ℝ) (i : Fin N) : ℝ :=
  h - (h - discreteObstacleValue π h dPhi X i.succ) * Real.exp (-dPhi i)

/-- Unfolding identity for `discreteContinuationValue`. -/
theorem discreteContinuationValue_def {N : ℕ} (π h : ℝ)
    (dPhi : Fin N → ℝ) (X : Fin (N + 1) → ℝ) :
    discreteContinuationValue π h dPhi X = fun i ↦
      h - (h - discreteObstacleValue π h dPhi X i.succ) * Real.exp (-dPhi i) := by rfl

/-- Pointwise unfolding lemma for `discreteContinuationValue`. -/
theorem discreteContinuationValue_apply {N : ℕ} (π h : ℝ)
    (dPhi : Fin N → ℝ) (X : Fin (N + 1) → ℝ) (i : Fin N) :
    discreteContinuationValue π h dPhi X i =
      h - (h - discreteObstacleValue π h dPhi X i.succ) * Real.exp (-dPhi i) := by rfl

/-- Terminal boundary condition `V_N = (1 - π) h` for the discrete obstacle recursion. -/
@[simp, grind =] theorem discreteObstacleValue_last {N : ℕ} (π h : ℝ)
    (dPhi : Fin N → ℝ) (X : Fin (N + 1) → ℝ) :
    discreteObstacleValue π h dPhi X (Fin.last N) = (1 - π) * h := by
  simp [discreteObstacleValue]

/-- Backward recursion step `V_i = max (X_i) (C_i)` for the discrete obstacle problem. -/
theorem discreteObstacleValue_castSucc {N : ℕ} (π h : ℝ)
    (dPhi : Fin N → ℝ) (X : Fin (N + 1) → ℝ) (i : Fin N) :
    discreteObstacleValue π h dPhi X i.castSucc =
      max (X i.castSucc) (discreteContinuationValue π h dPhi X i) := by
  simp [discreteObstacleValue, discreteContinuationValue]

/-- At zero hazard (`dPhi ≡ 0`) with matching terminal value `X_N = (1 - π) h`, the discrete
obstacle value at step `i` equals the maximum of `X` over all remaining grid points `j ≥ i`. -/
theorem discreteObstacleValue_zero_dPhi {N : ℕ} (π h : ℝ)
    (dPhi : Fin N → ℝ) (X : Fin (N + 1) → ℝ)
    (hdPhi : ∀ i : Fin N, dPhi i = 0) (hX_last : X (Fin.last N) = (1 - π) * h)
    (i : Fin (N + 1)) :
    discreteObstacleValue π h dPhi X i =
      (Finset.Ici i).sup' ⟨i, Finset.mem_Ici.mpr le_rfl⟩ X := by
  induction i using Fin.reverseInduction with
  | last =>
    have hIci : Finset.Ici (Fin.last N) = {Fin.last N} := by
      ext j
      simp only [Finset.mem_Ici, Finset.mem_singleton]
      exact ⟨fun h ↦ le_antisymm (Fin.le_last j) h, fun h ↦ h ▸ le_rfl⟩
    rw [discreteObstacleValue_last, ← hX_last]
    simp only [hIci, Finset.sup'_singleton]
  | cast i ih =>
    rw [discreteObstacleValue_castSucc, discreteContinuationValue_apply, hdPhi i]
    simp only [neg_zero, Real.exp_zero, mul_one, sub_sub_cancel]
    rw [ih]
    have hIci : Finset.Ici i.castSucc = insert i.castSucc (Finset.Ici i.succ) := by
      ext j
      simp only [Finset.mem_Ici, Finset.mem_insert, Fin.le_def, Fin.ext_iff, Fin.val_castSucc,
        Fin.val_succ]
      omega
    have hne : (Finset.Ici i.succ).Nonempty := ⟨i.succ, Finset.mem_Ici.mpr le_rfl⟩
    have hsup : (insert i.castSucc (Finset.Ici i.succ)).sup'
        (Finset.insert_nonempty i.castSucc _) X =
        X i.castSucc ⊔ (Finset.Ici i.succ).sup' hne X :=
      Finset.sup'_insert (b := i.castSucc) hne X
    simpa only [hIci] using hsup.symm

/-- At zero hazard (`dPhi ≡ 0`), `V_i = X_i` holds precisely when `X` attains its maximum over
the remaining grid `{j ≥ i}` at `i`. -/
theorem discreteObstacleValue_eq_X_iff_zero_dPhi {N : ℕ} {π h : ℝ}
    {dPhi : Fin N → ℝ} {X : Fin (N + 1) → ℝ}
    (hdPhi : ∀ i : Fin N, dPhi i = 0) (hX_last : X (Fin.last N) = (1 - π) * h)
    (i : Fin (N + 1)) :
    discreteObstacleValue π h dPhi X i = X i ↔ ∀ j : Fin (N + 1), i ≤ j → X j ≤ X i := by
  rw [discreteObstacleValue_zero_dPhi π h dPhi X hdPhi hX_last i]
  exact ⟨fun heq j hj ↦ heq ▸ Finset.le_sup' X (Finset.mem_Ici.mpr hj),
    fun hmax ↦ le_antisymm (Finset.sup'_le _ _ fun j hj ↦ hmax j (Finset.mem_Ici.mp hj))
      (Finset.le_sup' X (Finset.mem_Ici.mpr le_rfl))⟩

/-- At zero hazard (`dPhi ≡ 0`), strict preference to attack (`X_i > C_i`) holds precisely when
`X_i` strictly exceeds every strictly later value `X_j` (`j > i`). -/
theorem discreteContinuationValue_lt_X_iff_zero_dPhi {N : ℕ} {π h : ℝ}
    {dPhi : Fin N → ℝ} {X : Fin (N + 1) → ℝ}
    (hdPhi : ∀ i : Fin N, dPhi i = 0) (hX_last : X (Fin.last N) = (1 - π) * h)
    (i : Fin N) :
    discreteContinuationValue π h dPhi X i < X i.castSucc ↔
      ∀ j : Fin (N + 1), i.castSucc < j → X j < X i.castSucc := by
  rw [discreteContinuationValue_apply, hdPhi i]
  simp only [neg_zero, Real.exp_zero, mul_one, sub_sub_cancel]
  rw [discreteObstacleValue_zero_dPhi π h dPhi X hdPhi hX_last i.succ]
  have hiff := Finset.sup'_lt_iff (s := Finset.Ici i.succ)
    (H := ⟨i.succ, Finset.mem_Ici.mpr le_rfl⟩) (f := X) (a := X i.castSucc)
  rw [hiff]
  constructor
  · intro hlt j hj
    exact hlt j (Finset.mem_Ici.mpr (by
      rw [Fin.le_def, Fin.val_succ]; rw [Fin.lt_def, Fin.val_castSucc] at hj; omega))
  · intro hlt j hj
    exact hlt j (Fin.castSucc_lt_succ.trans_le (Finset.mem_Ici.mp hj))

end DiscreteObstacle

end Papers.arxiv_2610_00902
