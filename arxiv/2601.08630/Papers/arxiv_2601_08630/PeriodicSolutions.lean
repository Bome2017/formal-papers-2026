module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grégoire Nadin, David Nahmani, Nicolas
   Vauchelet, "Optimal Dirac controls for time-periodic bistable ODEs, application to population
   replacement", arXiv:2601.08630, https://arxiv.org/abs/2601.08630. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_08630.PoincareODE

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Periodic Solutions and Basins of Attraction for the Uncontrolled ODE

Proves the existence of at least one `T`-periodic solution strictly between `0` and `1`
(Contri Lemma 5.1 / Proposition `existence_periodic`), constructs the maximal and minimal
`T`-periodic solutions `p^T_M` and `p^T_m` in `(0, 1)` (Proposition
`solutions_maximale_minimale`), proves the basins-of-attraction dichotomy (Proposition
`basins_attraction`) together with the invariance remark between `p^T_m` and `p^T_M`, and
establishes the exact equivalence `p(t) → 1 ↔ p(t̄) > p^T_M(t̄)`.

## Main declarations

* `Papers.arxiv_2601_08630.poincareDisp_continuousOn`,
  `shiftedPoincareDisp_continuousOn`.
* `Papers.arxiv_2601_08630.exists_isPeriodicOdefSol_Ioo`: Proposition `existence_periodic`.
* `Papers.arxiv_2601_08630.maximalPeriodicSol`, `minimalPeriodicSol`,
  `maximalPeriodicSol_spec`, `minimalPeriodicSol_spec`,
  `proposition_solutions_maximale_minimale`.
* `Papers.arxiv_2601_08630.shiftedPoincareDisp_neg_of_lt_minimal`,
  `shiftedPoincareDisp_pos_of_gt_maximal`.
* `Papers.arxiv_2601_08630.tendsto_one_of_gt_maximalPeriodicSol`,
  `tendsto_zero_of_lt_minimalPeriodicSol`, `proposition_basins_attraction`,
  `odefFlow_mem_periodic_band`, `tendsto_one_iff_gt_maximalPeriodicSol`.

## Source correspondence

* `main_results.tex`: Propositions `existence_periodic`,
  `solutions_maximale_minimale`, `basins_attraction`, and the comparison remark on
  `p^T_m ≤ p ≤ p^T_M`.
* `proofs_wo_control.tex`: Proofs of Propositions
  `solutions_maximale_minimale` and `basins_attraction`.
* `proofs_ocp.tex`: Basin equivalence `p(t) → 1 ↔ p(t₀) > p^T_M(t₀)`.

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped ContDiff Interval NNReal

namespace Papers.arxiv_2601_08630

private lemma period_pos' {f : ℝ → ℝ → ℝ} {T : ℝ} (hf : HasBistableODEHyps f T) : 0 < T :=
  (isTimePeriodic_iff.mp (hasBistableODEHyps_iff.mp hf).2.1).1

/-- Continuity of the Poincaré displacement `poincareDisp f T` on `[0, 1]`. -/
theorem poincareDisp_continuousOn {f : ℝ → ℝ → ℝ} {T : ℝ} (hf : HasBistableODEHyps f T) :
    ContinuousOn (poincareDisp f T) (Icc (0 : ℝ) 1) := by
  have heq : (fun x ↦ poincareMap f T x - x) = poincareDisp f T :=
    funext fun x ↦ (poincareDisp_def f T x).symm
  rw [← heq]
  exact (poincareMap_continuousOn hf).sub continuousOn_id

/-- Continuity of the shifted Poincaré displacement `shiftedPoincareDisp f tbar T` on `[0, 1]`. -/
theorem shiftedPoincareDisp_continuousOn {f : ℝ → ℝ → ℝ} {T tbar : ℝ}
    (hf : HasBistableODEHyps f T) (htbar : 0 ≤ tbar) :
    ContinuousOn (shiftedPoincareDisp f tbar T) (Icc (0 : ℝ) 1) :=
  (poincareDisp_continuousOn (hf.shift htbar)).congr fun _ hx ↦
    shiftedPoincareDisp_eq_poincareDisp_shift hf htbar hx

private lemma exists_poincareDisp_neg_near_zero {f : ℝ → ℝ → ℝ} {T : ℝ}
    (hf : HasBistableODEHyps f T) :
    ∃ b ∈ Ioo (0 : ℝ) 1, ∀ x ∈ Ioc (0 : ℝ) b, poincareDisp f T x < 0 := by
  set d := derivWithin (poincareDisp f T) (Icc (0 : ℝ) 1) 0
  have hd_neg : d < 0 := derivWithin_poincareDisp_zero_neg hf
  have hderiv : HasDerivWithinAt (poincareDisp f T) d (Icc (0 : ℝ) 1) 0 := by
    have h1 := (hasDerivWithinAt_poincareMap hf (left_mem_Icc.mpr zero_le_one)).sub
      (hasDerivWithinAt_id (0 : ℝ) (Icc (0 : ℝ) 1))
    have h2 : HasDerivWithinAt (poincareDisp f T)
        (Real.exp (∫ s in (0 : ℝ)..T, partialP f s (odefFlow f 0 0 s)) - 1) (Icc (0 : ℝ) 1) 0 :=
      h1.congr (fun x _ ↦ poincareDisp_def f T x) (poincareDisp_def f T 0)
    have hd_eq : d = Real.exp (∫ s in (0 : ℝ)..T, partialP f s (odefFlow f 0 0 s)) - 1 :=
      derivWithin_poincareDisp hf (left_mem_Icc.mpr zero_le_one)
    rw [hd_eq]
    exact h2
  rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds] at hderiv
  obtain ⟨δ, hδ_pos, hδ⟩ := hderiv (-d / 2) (by linarith)
  refine ⟨min (δ / 2) (1 / 2),
    ⟨lt_min (by linarith) (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩, ?_⟩
  · intro x hx
    have hxIcc : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2.trans ((min_le_right _ _).trans (by norm_num))⟩
    have hx_ne : x ≠ 0 := hx.1.ne'
    have hdist : dist x 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hx.1]
      exact hx.2.trans_lt ((min_le_left _ _).trans_lt (by linarith))
    have hsl := hδ ⟨hxIcc, hx_ne⟩ hdist
    rw [Real.dist_eq, slope_def_field, sub_zero, poincareDisp_zero hf, sub_zero] at hsl
    have hdiv_neg : poincareDisp f T x / x < 0 := by linarith [(abs_lt.mp hsl).2]
    exact (div_neg_iff.mp hdiv_neg).elim (fun h ↦ absurd hx.1 h.2.not_gt) (fun h ↦ h.1)

private lemma exists_poincareDisp_pos_near_one {f : ℝ → ℝ → ℝ} {T : ℝ}
    (hf : HasBistableODEHyps f T) :
    ∃ c ∈ Ioo (0 : ℝ) 1, ∀ x ∈ Ico c 1, 0 < poincareDisp f T x := by
  set d := derivWithin (poincareDisp f T) (Icc (0 : ℝ) 1) 1
  have hd_neg : d < 0 := derivWithin_poincareDisp_one_neg hf
  have hderiv : HasDerivWithinAt (poincareDisp f T) d (Icc (0 : ℝ) 1) 1 := by
    have h1 := (hasDerivWithinAt_poincareMap hf (right_mem_Icc.mpr zero_le_one)).sub
      (hasDerivWithinAt_id (1 : ℝ) (Icc (0 : ℝ) 1))
    have h2 : HasDerivWithinAt (poincareDisp f T)
        (Real.exp (∫ s in (0 : ℝ)..T, partialP f s (odefFlow f 0 1 s)) - 1) (Icc (0 : ℝ) 1) 1 :=
      h1.congr (fun x _ ↦ poincareDisp_def f T x) (poincareDisp_def f T 1)
    have hd_eq : d = Real.exp (∫ s in (0 : ℝ)..T, partialP f s (odefFlow f 0 1 s)) - 1 :=
      derivWithin_poincareDisp hf (right_mem_Icc.mpr zero_le_one)
    rw [hd_eq]
    exact h2
  rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds] at hderiv
  obtain ⟨δ, hδ_pos, hδ⟩ := hderiv (-d / 2) (by linarith)
  refine ⟨max (1 - δ / 2) (1 / 2), ⟨(le_max_right _ _).trans_lt' (by norm_num), ?_⟩, ?_⟩
  · exact max_lt (by linarith) (by norm_num)
  · intro x hx
    have hxIcc : x ∈ Icc (0 : ℝ) 1 :=
      ⟨((le_max_right (1 - δ / 2) (1 / 2 : ℝ)).trans hx.1).trans' (by norm_num), hx.2.le⟩
    have hx_ne : x ≠ 1 := hx.2.ne
    have hdist : dist x 1 < δ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hx.2), neg_sub]
      linarith [le_max_left (1 - δ / 2) (1 / 2 : ℝ), hx.1]
    have hsl := hδ ⟨hxIcc, hx_ne⟩ hdist
    rw [Real.dist_eq, slope_def_field, poincareDisp_one hf, sub_zero] at hsl
    have hdiv_neg : poincareDisp f T x / (x - 1) < 0 := by linarith [(abs_lt.mp hsl).2]
    have hxm1 : x - 1 < 0 := sub_neg.mpr hx.2
    exact (div_neg_iff.mp hdiv_neg).elim (fun h ↦ h.1) (fun h ↦ absurd hxm1 h.2.not_gt)

private lemma exists_poincareDisp_neg_pos_bounds {f : ℝ → ℝ → ℝ} {T : ℝ}
    (hf : HasBistableODEHyps f T) :
    ∃ b c : ℝ, 0 < b ∧ b < c ∧ c < 1 ∧
      (∀ x ∈ Ioc (0 : ℝ) b, poincareDisp f T x < 0) ∧
      (∀ x ∈ Ico c 1, 0 < poincareDisp f T x) := by
  obtain ⟨b₀, hb₀, hb_neg⟩ := exists_poincareDisp_neg_near_zero hf
  obtain ⟨c₀, hc₀, hc_pos⟩ := exists_poincareDisp_pos_near_one hf
  set b := min b₀ (1 / 3)
  set c := max c₀ (2 / 3)
  have hb_pos : 0 < b := lt_min hb₀.1 (by norm_num)
  have hbc : b < c :=
    (min_le_right b₀ (1 / 3 : ℝ)).trans_lt (lt_of_lt_of_le (by norm_num) (le_max_right c₀ (2 / 3)))
  have hc_lt : c < 1 := max_lt hc₀.2 (by norm_num)
  refine ⟨b, c, hb_pos, hbc, hc_lt, ?_, ?_⟩
  · exact fun x hx ↦ hb_neg x ⟨hx.1, hx.2.trans (min_le_left _ _)⟩
  · exact fun x hx ↦ hc_pos x ⟨(le_max_left _ _).trans hx.1, hx.2⟩

/-- **Proposition `existence_periodic` (Contri Lemma 5.1)**: under `(H1')`–`(H4)`, the ODE
`\eqref{ODE}` admits at least one `T`-periodic solution taking values strictly in `(0, 1)`. -/
theorem exists_isPeriodicOdefSol_Ioo {f : ℝ → ℝ → ℝ} {T : ℝ} (hf : HasBistableODEHyps f T) :
    ∃ pT : ℝ → ℝ, IsPeriodicOdefSol f T pT ∧ ∀ t ∈ Ici (0 : ℝ), pT t ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨b, c, hb_pos, hbc, hc_lt, hb_neg, hc_pos⟩ := exists_poincareDisp_neg_pos_bounds hf
  have hfb : poincareDisp f T b < 0 := hb_neg b ⟨hb_pos, le_rfl⟩
  have hfc : 0 < poincareDisp f T c := hc_pos c ⟨le_rfl, hc_lt⟩
  have hiv := intermediate_value_Icc hbc.le
    ((poincareDisp_continuousOn hf).mono (Icc_subset_Icc hb_pos.le hc_lt.le))
    ⟨hfb.le, hfc.le⟩
  obtain ⟨x, hx_mem, hx_zero⟩ := hiv
  have hx_Ioo : x ∈ Ioo (0 : ℝ) 1 := ⟨hb_pos.trans_le hx_mem.1, hx_mem.2.trans_lt hc_lt⟩
  have hfix : poincareMap f T x = x := by
    have hdisp := poincareDisp_def f T x
    linarith
  have hper := (isPeriodicOdefSol_iff_poincareMap_fixed hf (Ioo_subset_Icc_self hx_Ioo)).mp hfix
  obtain ⟨hsol, _⟩ := isPeriodicOdefSol_iff.mp hper
  exact ⟨odefFlow f 0 x, hper, isOdefSol_mem_Ioo hf le_rfl hsol
    (by rw [(isOdefSolFrom_iff.mp (odefFlow_spec hf le_rfl (Ioo_subset_Icc_self hx_Ioo))).2];
        exact hx_Ioo)⟩

/-! ### Maximal and minimal `T`-periodic solutions in `(0, 1)` -/

/-- Fixed points of the Poincaré map `P(x) = x` strictly in `(0, 1)`. -/
noncomputable def periodicFixedSet (f : ℝ → ℝ → ℝ) (T : ℝ) : Set ℝ :=
  {x ∈ Ioo (0 : ℝ) 1 | poincareDisp f T x = 0}

theorem periodicFixedSet_def (f : ℝ → ℝ → ℝ) (T : ℝ) :
    periodicFixedSet f T = {x ∈ Ioo (0 : ℝ) 1 | poincareDisp f T x = 0} := by rfl

private lemma periodicFixedSet_eq_Icc {f : ℝ → ℝ → ℝ} {T b c : ℝ}
    (hb_pos : 0 < b) (hc_lt : c < 1)
    (hb_neg : ∀ x ∈ Ioc (0 : ℝ) b, poincareDisp f T x < 0)
    (hc_pos : ∀ x ∈ Ico c 1, 0 < poincareDisp f T x) :
    periodicFixedSet f T = {x ∈ Icc b c | poincareDisp f T x = 0} := by
  ext x
  refine ⟨fun ⟨hx, hzero⟩ ↦ ⟨⟨?_, ?_⟩, hzero⟩,
    fun ⟨hx, hzero⟩ ↦ ⟨⟨hb_pos.trans_le hx.1, hx.2.trans_lt hc_lt⟩, hzero⟩⟩
  · by_contra hlt
    push Not at hlt
    exact (hb_neg x ⟨hx.1, hlt.le⟩).ne hzero
  · by_contra hgt
    push Not at hgt
    exact (hc_pos x ⟨hgt.le, hx.2⟩).ne' hzero

private lemma periodicFixedSet_nonempty_compact {f : ℝ → ℝ → ℝ} {T : ℝ}
    (hf : HasBistableODEHyps f T) :
    (periodicFixedSet f T).Nonempty ∧ IsCompact (periodicFixedSet f T) := by
  obtain ⟨b, c, hb_pos, hbc, hc_lt, hb_neg, hc_pos⟩ := exists_poincareDisp_neg_pos_bounds hf
  have hsub : Icc b c ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hb_pos.le hc_lt.le
  have hclosed : IsClosed {x ∈ Icc b c | poincareDisp f T x = 0} :=
    ((poincareDisp_continuousOn hf).mono hsub).preimage_isClosed_of_isClosed isClosed_Icc
      isClosed_singleton
  have hcompact : IsCompact (periodicFixedSet f T) := by
    rw [periodicFixedSet_eq_Icc hb_pos hc_lt hb_neg hc_pos]
    exact isCompact_Icc.of_isClosed_subset hclosed
      (show {x ∈ Icc b c | poincareDisp f T x = 0} ⊆ Icc b c from fun _ hx ↦ hx.1)
  obtain ⟨pT, hpT, hpT_Ioo⟩ := exists_isPeriodicOdefSol_Ioo hf
  have hp0 : pT 0 ∈ periodicFixedSet f T := by
    refine ⟨hpT_Ioo 0 le_rfl, ?_⟩
    rw [poincareDisp_def, hpT.poincareMap_fixed hf, sub_self]
  exact ⟨⟨pT 0, hp0⟩, hcompact⟩

/-- Maximal `T`-periodic solution `p^T_M` of `\eqref{ODE}` taking values in `(0, 1)`. -/
noncomputable def maximalPeriodicSol (f : ℝ → ℝ → ℝ) (T : ℝ) : ℝ → ℝ :=
  odefFlow f 0 (sSup (periodicFixedSet f T))

theorem maximalPeriodicSol_def (f : ℝ → ℝ → ℝ) (T : ℝ) :
    maximalPeriodicSol f T = odefFlow f 0 (sSup (periodicFixedSet f T)) := by rfl

/-- Minimal `T`-periodic solution `p^T_m` of `\eqref{ODE}` taking values in `(0, 1)`. -/
noncomputable def minimalPeriodicSol (f : ℝ → ℝ → ℝ) (T : ℝ) : ℝ → ℝ :=
  odefFlow f 0 (sInf (periodicFixedSet f T))

theorem minimalPeriodicSol_def (f : ℝ → ℝ → ℝ) (T : ℝ) :
    minimalPeriodicSol f T = odefFlow f 0 (sInf (periodicFixedSet f T)) := by rfl

private lemma sSup_periodicFixedSet_mem {f : ℝ → ℝ → ℝ} {T : ℝ} (hf : HasBistableODEHyps f T) :
    sSup (periodicFixedSet f T) ∈ periodicFixedSet f T := by
  obtain ⟨hne, hcomp⟩ := periodicFixedSet_nonempty_compact hf
  exact hcomp.isClosed.csSup_mem hne hcomp.bddAbove

private lemma sInf_periodicFixedSet_mem {f : ℝ → ℝ → ℝ} {T : ℝ} (hf : HasBistableODEHyps f T) :
    sInf (periodicFixedSet f T) ∈ periodicFixedSet f T := by
  obtain ⟨hne, hcomp⟩ := periodicFixedSet_nonempty_compact hf
  exact hcomp.isClosed.csInf_mem hne hcomp.bddBelow

/-- Properties of `maximalPeriodicSol f T`: it is `T`-periodic, lies strictly in `(0, 1)`,
and dominates every `T`-periodic solution in `(0, 1)`. -/
theorem maximalPeriodicSol_spec {f : ℝ → ℝ → ℝ} {T : ℝ} (hf : HasBistableODEHyps f T) :
    IsPeriodicOdefSol f T (maximalPeriodicSol f T) ∧
    (∀ t ∈ Ici (0 : ℝ), maximalPeriodicSol f T t ∈ Ioo (0 : ℝ) 1) ∧
    ∀ p, IsPeriodicOdefSol f T p → (∀ t ∈ Ici (0 : ℝ), p t ∈ Ioo (0 : ℝ) 1) →
      ∀ t ∈ Ici (0 : ℝ), p t ≤ maximalPeriodicSol f T t := by
  have hxM := sSup_periodicFixedSet_mem hf
  have hfix : poincareMap f T (sSup (periodicFixedSet f T)) = sSup (periodicFixedSet f T) := by
    have hdisp := poincareDisp_def f T (sSup (periodicFixedSet f T))
    linarith [hxM.2]
  have hper : IsPeriodicOdefSol f T (maximalPeriodicSol f T) := by
    rw [maximalPeriodicSol_def]
    exact (isPeriodicOdefSol_iff_poincareMap_fixed hf (Ioo_subset_Icc_self hxM.1)).mp hfix
  obtain ⟨hM_sol, _⟩ := isPeriodicOdefSol_iff.mp hper
  have hM_init : maximalPeriodicSol f T 0 = sSup (periodicFixedSet f T) := by
    rw [maximalPeriodicSol_def]
    exact (isOdefSolFrom_iff.mp (odefFlow_spec hf le_rfl (Ioo_subset_Icc_self hxM.1))).2
  have hM_Ioo : ∀ t ∈ Ici (0 : ℝ), maximalPeriodicSol f T t ∈ Ioo (0 : ℝ) 1 :=
    isOdefSol_mem_Ioo hf le_rfl hM_sol (by rw [hM_init]; exact hxM.1)
  refine ⟨hper, hM_Ioo, fun p hp hp_Ioo t ht ↦ ?_⟩
  obtain ⟨_, hcomp⟩ := periodicFixedSet_nonempty_compact hf
  have hp0_mem : p 0 ∈ periodicFixedSet f T := by
    refine ⟨hp_Ioo 0 le_rfl, ?_⟩
    rw [poincareDisp_def, hp.poincareMap_fixed hf, sub_self]
  have hp0_le : p 0 ≤ maximalPeriodicSol f T 0 := by
    rw [hM_init]
    exact le_csSup hcomp.bddAbove hp0_mem
  exact isOdefSol_le_of_le hf le_rfl (isPeriodicOdefSol_iff.mp hp).1 hM_sol hp0_le t ht

/-- Properties of `minimalPeriodicSol f T`: it is `T`-periodic, lies strictly in `(0, 1)`,
and lies below every `T`-periodic solution in `(0, 1)`. -/
theorem minimalPeriodicSol_spec {f : ℝ → ℝ → ℝ} {T : ℝ} (hf : HasBistableODEHyps f T) :
    IsPeriodicOdefSol f T (minimalPeriodicSol f T) ∧
    (∀ t ∈ Ici (0 : ℝ), minimalPeriodicSol f T t ∈ Ioo (0 : ℝ) 1) ∧
    ∀ p, IsPeriodicOdefSol f T p → (∀ t ∈ Ici (0 : ℝ), p t ∈ Ioo (0 : ℝ) 1) →
      ∀ t ∈ Ici (0 : ℝ), minimalPeriodicSol f T t ≤ p t := by
  have hxm := sInf_periodicFixedSet_mem hf
  have hfix : poincareMap f T (sInf (periodicFixedSet f T)) = sInf (periodicFixedSet f T) := by
    have hdisp := poincareDisp_def f T (sInf (periodicFixedSet f T))
    linarith [hxm.2]
  have hper : IsPeriodicOdefSol f T (minimalPeriodicSol f T) := by
    rw [minimalPeriodicSol_def]
    exact (isPeriodicOdefSol_iff_poincareMap_fixed hf (Ioo_subset_Icc_self hxm.1)).mp hfix
  obtain ⟨hm_sol, _⟩ := isPeriodicOdefSol_iff.mp hper
  have hm_init : minimalPeriodicSol f T 0 = sInf (periodicFixedSet f T) := by
    rw [minimalPeriodicSol_def]
    exact (isOdefSolFrom_iff.mp (odefFlow_spec hf le_rfl (Ioo_subset_Icc_self hxm.1))).2
  have hm_Ioo : ∀ t ∈ Ici (0 : ℝ), minimalPeriodicSol f T t ∈ Ioo (0 : ℝ) 1 :=
    isOdefSol_mem_Ioo hf le_rfl hm_sol (by rw [hm_init]; exact hxm.1)
  refine ⟨hper, hm_Ioo, fun p hp hp_Ioo t ht ↦ ?_⟩
  obtain ⟨_, hcomp⟩ := periodicFixedSet_nonempty_compact hf
  have hp0_mem : p 0 ∈ periodicFixedSet f T := by
    refine ⟨hp_Ioo 0 le_rfl, ?_⟩
    rw [poincareDisp_def, hp.poincareMap_fixed hf, sub_self]
  have hm0_le : minimalPeriodicSol f T 0 ≤ p 0 := by
    rw [hm_init]
    exact csInf_le hcomp.bddBelow hp0_mem
  exact isOdefSol_le_of_le hf le_rfl hm_sol (isPeriodicOdefSol_iff.mp hp).1 hm0_le t ht

/-- Continuity of `maximalPeriodicSol f T` on `ℝ₊`. -/
theorem maximalPeriodicSol_continuousOn {f : ℝ → ℝ → ℝ} {T : ℝ}
    (hf : HasBistableODEHyps f T) : ContinuousOn (maximalPeriodicSol f T) (Ici (0 : ℝ)) := by
  obtain ⟨hper, _, _⟩ := maximalPeriodicSol_spec hf
  have hderiv := (isOdefSol_iff.mp (isPeriodicOdefSol_iff.mp hper).1).2
  exact fun t ht ↦ (hderiv t ht).continuousWithinAt

/-- Continuity of `minimalPeriodicSol f T` on `ℝ₊`. -/
theorem minimalPeriodicSol_continuousOn {f : ℝ → ℝ → ℝ} {T : ℝ}
    (hf : HasBistableODEHyps f T) : ContinuousOn (minimalPeriodicSol f T) (Ici (0 : ℝ)) := by
  obtain ⟨hper, _, _⟩ := minimalPeriodicSol_spec hf
  have hderiv := (isOdefSol_iff.mp (isPeriodicOdefSol_iff.mp hper).1).2
  exact fun t ht ↦ (hderiv t ht).continuousWithinAt

/-- Strict global upper bound `max_{t ∈ [0, +∞)} p^T_M(t) < 1`. -/
theorem exists_maximalPeriodicSol_le_lt_one {f : ℝ → ℝ → ℝ} {T : ℝ}
    (hf : HasBistableODEHyps f T) :
    ∃ Mmax < (1 : ℝ), ∀ t ∈ Ici (0 : ℝ), maximalPeriodicSol f T t ≤ Mmax := by
  have hT := period_pos' hf
  obtain ⟨hper, hIoo, _⟩ := maximalPeriodicSol_spec hf
  have hTper := (isPeriodicOdefSol_iff.mp hper).2
  obtain ⟨t₀, ht₀, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hT.le)
    ((maximalPeriodicSol_continuousOn hf).mono Icc_subset_Ici_self)
  refine ⟨maximalPeriodicSol f T t₀, (hIoo t₀ (Icc_subset_Ici_self ht₀)).2, fun t ht ↦ ?_⟩
  have hper_nat : ∀ n : ℕ, ∀ s ∈ Ici (0 : ℝ),
      maximalPeriodicSol f T (s + (n : ℝ) * T) = maximalPeriodicSol f T s := fun n ↦ by
    induction n with
    | zero => intro _ _; simp
    | succ n ih =>
        intro s hs
        rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc,
          hTper _ (add_nonneg hs (mul_nonneg n.cast_nonneg hT.le)), ih s hs]
  let k : ℕ := Nat.floor (t / T)
  have hr0 : 0 ≤ t - (k : ℝ) * T := by
    linarith [(le_div_iff₀ hT).mp (Nat.floor_le (div_nonneg (mem_Ici.mp ht) hT.le))]
  have hrT : t - (k : ℝ) * T < T := by
    linarith [(div_lt_iff₀ hT).mp (Nat.lt_floor_add_one (t / T))]
  have heq := hper_nat k (t - (k : ℝ) * T) hr0
  rw [sub_add_cancel] at heq
  rw [heq]
  exact hmax ⟨hr0, hrT.le⟩

/-- **Proposition `solutions_maximale_minimale`**: there exist a maximal `T`-periodic solution
`p^T_M` and a minimal `T`-periodic solution `p^T_m` of `\eqref{ODE}` in `(0, 1)`. -/
theorem proposition_solutions_maximale_minimale {f : ℝ → ℝ → ℝ} {T : ℝ}
    (hf : HasBistableODEHyps f T) :
    ∃ pM pm : ℝ → ℝ,
      IsPeriodicOdefSol f T pM ∧ (∀ t ∈ Ici (0 : ℝ), pM t ∈ Ioo (0 : ℝ) 1) ∧
      IsPeriodicOdefSol f T pm ∧ (∀ t ∈ Ici (0 : ℝ), pm t ∈ Ioo (0 : ℝ) 1) ∧
      ∀ p, IsPeriodicOdefSol f T p → (∀ t ∈ Ici (0 : ℝ), p t ∈ Ioo (0 : ℝ) 1) →
        ∀ t ∈ Ici (0 : ℝ), pm t ≤ p t ∧ p t ≤ pM t := by
  obtain ⟨hM_per, hM_Ioo, hM_max⟩ := maximalPeriodicSol_spec hf
  obtain ⟨hm_per, hm_Ioo, hm_min⟩ := minimalPeriodicSol_spec hf
  exact ⟨maximalPeriodicSol f T, minimalPeriodicSol f T, hM_per, hM_Ioo, hm_per, hm_Ioo,
    fun p hp hpI t ht ↦ ⟨hm_min p hp hpI t ht, hM_max p hp hpI t ht⟩⟩

/-- Every solution of `\eqref{ODE}` starting in `[p^T_m(t̄), p^T_M(t̄)]` remains trapped in
`[p^T_m(t), p^T_M(t)]` for all `t ≥ t̄` (Remark after Proposition `basins_attraction`). -/
theorem odefFlow_mem_periodic_band {f : ℝ → ℝ → ℝ} {T tbar : ℝ} {p : ℝ → ℝ}
    (hf : HasBistableODEHyps f T) (htbar : 0 ≤ tbar) (hp : IsOdefSol f tbar p)
    (hlo : minimalPeriodicSol f T tbar ≤ p tbar)
    (hhi : p tbar ≤ maximalPeriodicSol f T tbar) :
    ∀ t ∈ Ici tbar, minimalPeriodicSol f T t ≤ p t ∧ p t ≤ maximalPeriodicSol f T t := by
  obtain ⟨hM_per, _, _⟩ := maximalPeriodicSol_spec hf
  obtain ⟨hm_per, _, _⟩ := minimalPeriodicSol_spec hf
  have hsub : Ici tbar ⊆ Ici (0 : ℝ) := Ici_subset_Ici.mpr htbar
  have hM_sol : IsOdefSol f tbar (maximalPeriodicSol f T) :=
    isOdefSol_iff.mpr ⟨fun s hs ↦ (isOdefSol_iff.mp (isPeriodicOdefSol_iff.mp hM_per).1).1 s
        (hsub hs),
      fun s hs ↦ ((isOdefSol_iff.mp (isPeriodicOdefSol_iff.mp hM_per).1).2 s (hsub hs)).mono hsub⟩
  have hm_sol : IsOdefSol f tbar (minimalPeriodicSol f T) :=
    isOdefSol_iff.mpr ⟨fun s hs ↦ (isOdefSol_iff.mp (isPeriodicOdefSol_iff.mp hm_per).1).1 s
        (hsub hs),
      fun s hs ↦ ((isOdefSol_iff.mp (isPeriodicOdefSol_iff.mp hm_per).1).2 s (hsub hs)).mono hsub⟩
  exact fun t ht ↦ ⟨isOdefSol_le_of_le hf htbar hm_sol hp hlo t ht,
    isOdefSol_le_of_le hf htbar hp hM_sol hhi t ht⟩

/-! ### Sign of the shifted Poincaré displacement and basins of attraction -/

/-- Below `p^T_m(t̄)`, the shifted Poincaré displacement is strictly negative:
`Φ̄(x) < 0` on `(0, p^T_m(t̄))`. -/
theorem shiftedPoincareDisp_neg_of_lt_minimal {f : ℝ → ℝ → ℝ} {T tbar x : ℝ}
    (hf : HasBistableODEHyps f T) (htbar : 0 ≤ tbar)
    (hx : x ∈ Ioo (0 : ℝ) (minimalPeriodicSol f T tbar)) :
    shiftedPoincareDisp f tbar T x < 0 := by
  obtain ⟨_, hm_Ioo, hm_min⟩ := minimalPeriodicSol_spec hf
  have hm_mem := hm_Ioo tbar htbar
  have hno_zero : ∀ y ∈ Ioo (0 : ℝ) (minimalPeriodicSol f T tbar),
      shiftedPoincareDisp f tbar T y ≠ 0 := by
    intro y hy hzero
    have hfix : shiftedPoincareMap f tbar T y = y := by
      have hdisp := shiftedPoincareDisp_def f tbar T y
      linarith
    have hyIoo : y ∈ Ioo (0 : ℝ) 1 := ⟨hy.1, hy.2.trans hm_mem.2⟩
    obtain ⟨pT, hpT, hptbar, hpT_Ioo⟩ :=
      exists_isPeriodicOdefSol_Ioo_of_shifted_fixed hf htbar hyIoo hfix
    have hle := hm_min pT hpT hpT_Ioo tbar htbar
    linarith [hy.2, hptbar]
  obtain ⟨b₀, hb₀, hb_neg⟩ := exists_poincareDisp_neg_near_zero (hf.shift htbar)
  set x₁ := min (b₀ / 2) (x / 2)
  have hx₁_pos : 0 < x₁ := lt_min (by linarith [hb₀.1]) (by linarith [hx.1])
  have hx₁_lt_x : x₁ < x := (min_le_right _ _).trans_lt (by linarith [hx.1])
  have hx₁_neg : shiftedPoincareDisp f tbar T x₁ < 0 := by
    have hx₁_Icc : x₁ ∈ Icc (0 : ℝ) 1 :=
      ⟨hx₁_pos.le, (min_le_left _ _).trans (show b₀ / 2 ≤ 1 by linarith [hb₀.2])⟩
    rw [shiftedPoincareDisp_eq_poincareDisp_shift hf htbar hx₁_Icc]
    exact hb_neg x₁ ⟨hx₁_pos, (min_le_left _ _).trans (by linarith [hb₀.1])⟩
  by_contra hge
  push Not at hge
  have hsub : Icc x₁ x ⊆ Icc (0 : ℝ) 1 :=
    Icc_subset_Icc hx₁_pos.le (hx.2.le.trans hm_mem.2.le)
  obtain ⟨y, hy, hy0⟩ := intermediate_value_Icc hx₁_lt_x.le
    ((shiftedPoincareDisp_continuousOn hf htbar).mono hsub) ⟨hx₁_neg.le, hge⟩
  exact hno_zero y ⟨hx₁_pos.trans_le hy.1, hy.2.trans_lt hx.2⟩ hy0

/-- Above `p^T_M(t̄)`, the shifted Poincaré displacement is strictly positive:
`Φ̄(x) > 0` on `(p^T_M(t̄), 1)`. -/
theorem shiftedPoincareDisp_pos_of_gt_maximal {f : ℝ → ℝ → ℝ} {T tbar x : ℝ}
    (hf : HasBistableODEHyps f T) (htbar : 0 ≤ tbar)
    (hx : x ∈ Ioo (maximalPeriodicSol f T tbar) 1) :
    0 < shiftedPoincareDisp f tbar T x := by
  obtain ⟨_, hM_Ioo, hM_max⟩ := maximalPeriodicSol_spec hf
  have hM_mem := hM_Ioo tbar htbar
  have hno_zero : ∀ y ∈ Ioo (maximalPeriodicSol f T tbar) 1,
      shiftedPoincareDisp f tbar T y ≠ 0 := by
    intro y hy hzero
    have hfix : shiftedPoincareMap f tbar T y = y := by
      have hdisp := shiftedPoincareDisp_def f tbar T y
      linarith
    have hyIoo : y ∈ Ioo (0 : ℝ) 1 := ⟨hM_mem.1.trans hy.1, hy.2⟩
    obtain ⟨pT, hpT, hptbar, hpT_Ioo⟩ :=
      exists_isPeriodicOdefSol_Ioo_of_shifted_fixed hf htbar hyIoo hfix
    have hle := hM_max pT hpT hpT_Ioo tbar htbar
    linarith [hy.1, hptbar]
  obtain ⟨c₀, hc₀, hc_pos⟩ := exists_poincareDisp_pos_near_one (hf.shift htbar)
  set x₂ := max ((c₀ + 1) / 2) ((x + 1) / 2)
  have hx₂_lt_1 : x₂ < 1 := max_lt (by linarith [hc₀.2]) (by linarith [hx.2])
  have hx_lt_x₂ : x < x₂ := (le_max_right _ _).trans_lt' (by linarith [hx.2])
  have hx₂_pos : 0 < shiftedPoincareDisp f tbar T x₂ := by
    have hx₂_Icc : x₂ ∈ Icc (0 : ℝ) 1 :=
      ⟨(le_max_left _ _).trans' (show (0 : ℝ) ≤ (c₀ + 1) / 2 by linarith [hc₀.1]), hx₂_lt_1.le⟩
    rw [shiftedPoincareDisp_eq_poincareDisp_shift hf htbar hx₂_Icc]
    exact hc_pos x₂ ⟨(le_max_left _ _).trans' (by linarith [hc₀.2]), hx₂_lt_1⟩
  by_contra hle
  push Not at hle
  have hsub : Icc x x₂ ⊆ Icc (0 : ℝ) 1 :=
    Icc_subset_Icc (hM_mem.1.le.trans hx.1.le) hx₂_lt_1.le
  obtain ⟨y, hy, hy0⟩ := intermediate_value_Icc hx_lt_x₂.le
    ((shiftedPoincareDisp_continuousOn hf htbar).mono hsub) ⟨hle, hx₂_pos.le⟩
  exact hno_zero y ⟨hx.1.trans_le hy.1, hy.2.trans_lt hx₂_lt_1⟩ hy0

private lemma isOdefSol_lipschitz_after {f : ℝ → ℝ → ℝ} {tbar Mf : ℝ} {p : ℝ → ℝ}
    (hMf : ∀ t ∈ Ici (0 : ℝ), ∀ q ∈ Icc (0 : ℝ) 1, |f t q| ≤ Mf)
    (htbar : 0 ≤ tbar) (hp : IsOdefSol f tbar p) :
    ∀ s₁ ∈ Ici tbar, ∀ s₂ ∈ Ici tbar, |p s₁ - p s₂| ≤ Mf * |s₁ - s₂| := by
  obtain ⟨hmem, hderiv⟩ := isOdefSol_iff.mp hp
  have hMf_nn : 0 ≤ Mf := (abs_nonneg _).trans (hMf tbar htbar (p tbar) (hmem tbar le_rfl))
  have hlip : LipschitzOnWith (Real.toNNReal Mf) p (Ici tbar) :=
    (convex_Ici tbar).lipschitzOnWith_of_nnNorm_hasDerivWithin_le (f' := fun t ↦ f t (p t)) hderiv
      fun t ht ↦ by
        have h1 : ‖f t (p t)‖ ≤ Mf := by
          rw [Real.norm_eq_abs]; exact hMf t (htbar.trans ht) (p t) (hmem t ht)
        rw [← coe_nnNorm] at h1
        exact NNReal.coe_le_coe.mp (h1.trans (Real.le_coe_toNNReal Mf))
  intro s₁ hs₁ s₂ hs₂
  have hd := hlip.dist_le_mul s₁ hs₁ s₂ hs₂
  simpa only [Real.dist_eq, Real.coe_toNNReal Mf hMf_nn] using hd

private lemma tendsto_stroboscopic_one_of_gt_maximal {f : ℝ → ℝ → ℝ} {T s : ℝ} {p : ℝ → ℝ}
    (hf : HasBistableODEHyps f T) (hs : 0 ≤ s) (hp : IsOdefSol f s p)
    (hgt : maximalPeriodicSol f T s < p s) :
    Tendsto (fun n : ℕ ↦ p (s + (n : ℝ) * T)) atTop (𝓝 1) := by
  have hp_mem := (isOdefSol_iff.mp hp).1
  have hps_Icc : p s ∈ Icc (0 : ℝ) 1 := hp_mem s le_rfl
  have hpeq : ∀ t ∈ Ici s, p t = odefFlow f s (p s) t :=
    isOdefSolFrom_eq_odefFlow hf hs (isOdefSolFrom_iff.mpr ⟨hp, rfl⟩)
  rcases eq_or_lt_of_le hps_Icc.2 with hps1 | hps_lt1
  · refine tendsto_const_nhds.congr fun n ↦ ?_
    have hnT : s + (n : ℝ) * T ∈ Ici s :=
      mem_Ici.mpr (le_add_of_nonneg_right (mul_nonneg n.cast_nonneg (period_pos' hf).le))
    rw [hpeq (s + (n : ℝ) * T) hnT, hps1, odefFlow_one hf hs _ hnT]
  · let a : ℕ → ℝ := fun n ↦ (shiftedPoincareMap f s T)^[n] (p s)
    have ha_eq : ∀ n : ℕ, p (s + (n : ℝ) * T) = a n := fun n ↦ by
      rw [hpeq _ (mem_Ici.mpr (by linarith [mul_nonneg n.cast_nonneg (period_pos' hf).le])),
        shiftedPoincareMap_iterate hf hs hps_Icc n]
    have ha_Ioo : ∀ n : ℕ, a n ∈ Ioo (maximalPeriodicSol f T s) 1 := fun n ↦ by
      induction n with
      | zero => exact ⟨hgt, hps_lt1⟩
      | succ n ih =>
          dsimp only [a]
          rw [iterate_succ_apply']
          have hM_fix := (maximalPeriodicSol_spec hf).1.shiftedPoincareMap_fixed hf hs
          have hM_mem := (maximalPeriodicSol_spec hf).2.1 s hs
          refine ⟨?_, ?_⟩
          · rw [← hM_fix]
            exact shiftedPoincareMap_strictMonoOn hf hs (Ioo_subset_Icc_self hM_mem)
              ⟨hM_mem.1.le.trans ih.1.le, ih.2.le⟩ ih.1
          · have h1_fix : shiftedPoincareMap f s T 1 = 1 := by
              rw [shiftedPoincareMap_def]
              exact odefFlow_one hf hs (s + T) (le_add_of_nonneg_right (period_pos' hf).le)
            rw [← h1_fix]
            exact shiftedPoincareMap_strictMonoOn hf hs
              ⟨hM_mem.1.le.trans ih.1.le, ih.2.le⟩ (right_mem_Icc.mpr zero_le_one) ih.2
    have ha_step : ∀ n : ℕ, a n < a (n + 1) := fun n ↦ by
      dsimp only [a]
      rw [iterate_succ_apply']
      have hpos := shiftedPoincareDisp_pos_of_gt_maximal hf hs (ha_Ioo n)
      have hdisp := shiftedPoincareDisp_def f s T (a n)
      linarith
    have ha_strict : StrictMono a := strictMono_nat_of_lt_succ ha_step
    have ha_bdd : BddAbove (range a) := ⟨1, by rintro _ ⟨n, rfl⟩; exact (ha_Ioo n).2.le⟩
    have ha_tend : Tendsto a atTop (𝓝 (⨆ n, a n)) := tendsto_atTop_ciSup ha_strict.monotone ha_bdd
    have hsup_eq : (⨆ n, a n) = 1 := by
      set L := ⨆ n, a n
      have hL_ge : maximalPeriodicSol f T s < L :=
        hgt.trans_le (le_ciSup ha_bdd 0)
      have hL_le : L ≤ 1 := ciSup_le fun n ↦ (ha_Ioo n).2.le
      have hM_mem := (maximalPeriodicSol_spec hf).2.1 s hs
      have hL_Icc : L ∈ Icc (0 : ℝ) 1 := ⟨(hM_mem.1.trans hL_ge).le, hL_le⟩
      have hL_fix : shiftedPoincareMap f s T L = L := by
        have ha_mem_Icc : ∀ n, a n ∈ Icc (0 : ℝ) 1 := fun n ↦
          ⟨(hM_mem.1.trans (ha_Ioo n).1).le, (ha_Ioo n).2.le⟩
        have hcomp : Tendsto (fun n ↦ shiftedPoincareMap f s T (a n)) atTop
            (𝓝 (shiftedPoincareMap f s T L)) :=
          ((poincareMap_continuousOn (hf.shift hs)).congr
            (fun x hx ↦ shiftedPoincareMap_eq_poincareMap_shift hf hs hx)
            L hL_Icc).tendsto.comp
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ha_tend
              (Filter.Eventually.of_forall ha_mem_Icc))
        have hshift : Tendsto (fun n ↦ a (n + 1)) atTop (𝓝 L) :=
          ha_tend.comp (tendsto_add_atTop_nat 1)
        have heq_seq : (fun n ↦ shiftedPoincareMap f s T (a n)) = fun n ↦ a (n + 1) := by
          ext n; dsimp only [a]; rw [iterate_succ_apply']
        rw [heq_seq] at hcomp
        exact tendsto_nhds_unique hcomp hshift
      rcases eq_or_lt_of_le hL_le with hL1 | hL_lt1
      · exact hL1
      · exfalso
        have hpos := shiftedPoincareDisp_pos_of_gt_maximal hf hs ⟨hL_ge, hL_lt1⟩
        have hdisp := shiftedPoincareDisp_def f s T L
        linarith
    rw [hsup_eq] at ha_tend
    exact ha_tend.congr fun n ↦ (ha_eq n).symm

private lemma tendsto_stroboscopic_zero_of_lt_minimal {f : ℝ → ℝ → ℝ} {T s : ℝ} {p : ℝ → ℝ}
    (hf : HasBistableODEHyps f T) (hs : 0 ≤ s) (hp : IsOdefSol f s p)
    (hlt : p s < minimalPeriodicSol f T s) :
    Tendsto (fun n : ℕ ↦ p (s + (n : ℝ) * T)) atTop (𝓝 0) := by
  have hp_mem := (isOdefSol_iff.mp hp).1
  have hps_Icc : p s ∈ Icc (0 : ℝ) 1 := hp_mem s le_rfl
  have hpeq : ∀ t ∈ Ici s, p t = odefFlow f s (p s) t :=
    isOdefSolFrom_eq_odefFlow hf hs (isOdefSolFrom_iff.mpr ⟨hp, rfl⟩)
  rcases eq_or_lt_of_le hps_Icc.1 with hps0 | hps_pos
  · refine tendsto_const_nhds.congr fun n ↦ ?_
    have hnT : s + (n : ℝ) * T ∈ Ici s :=
      mem_Ici.mpr (le_add_of_nonneg_right (mul_nonneg n.cast_nonneg (period_pos' hf).le))
    rw [hpeq (s + (n : ℝ) * T) hnT, ← hps0, odefFlow_zero hf hs _ hnT]
  · let a : ℕ → ℝ := fun n ↦ (shiftedPoincareMap f s T)^[n] (p s)
    have ha_eq : ∀ n : ℕ, p (s + (n : ℝ) * T) = a n := fun n ↦ by
      rw [hpeq _ (mem_Ici.mpr (by linarith [mul_nonneg n.cast_nonneg (period_pos' hf).le])),
        shiftedPoincareMap_iterate hf hs hps_Icc n]
    have ha_Ioo : ∀ n : ℕ, a n ∈ Ioo 0 (minimalPeriodicSol f T s) := fun n ↦ by
      induction n with
      | zero => exact ⟨hps_pos, hlt⟩
      | succ n ih =>
          dsimp only [a]
          rw [iterate_succ_apply']
          have hm_fix := (minimalPeriodicSol_spec hf).1.shiftedPoincareMap_fixed hf hs
          have hm_mem := (minimalPeriodicSol_spec hf).2.1 s hs
          refine ⟨?_, ?_⟩
          · have h0_fix : shiftedPoincareMap f s T 0 = 0 := by
              rw [shiftedPoincareMap_def]
              exact odefFlow_zero hf hs (s + T) (le_add_of_nonneg_right (period_pos' hf).le)
            rw [← h0_fix]
            exact shiftedPoincareMap_strictMonoOn hf hs (left_mem_Icc.mpr zero_le_one)
              ⟨ih.1.le, ih.2.le.trans hm_mem.2.le⟩ ih.1
          · rw [← hm_fix]
            exact shiftedPoincareMap_strictMonoOn hf hs
              ⟨ih.1.le, ih.2.le.trans hm_mem.2.le⟩ (Ioo_subset_Icc_self hm_mem) ih.2
    have ha_step : ∀ n : ℕ, a (n + 1) < a n := fun n ↦ by
      dsimp only [a]
      rw [iterate_succ_apply']
      have hneg := shiftedPoincareDisp_neg_of_lt_minimal hf hs (ha_Ioo n)
      have hdisp := shiftedPoincareDisp_def f s T (a n)
      linarith
    have ha_strict : StrictAnti a := strictAnti_nat_of_succ_lt ha_step
    have ha_bdd : BddBelow (range a) := ⟨0, by rintro _ ⟨n, rfl⟩; exact (ha_Ioo n).1.le⟩
    have ha_tend : Tendsto a atTop (𝓝 (⨅ n, a n)) := tendsto_atTop_ciInf ha_strict.antitone ha_bdd
    have hinf_eq : (⨅ n, a n) = 0 := by
      set L := ⨅ n, a n
      have hL_ge : 0 ≤ L := le_ciInf fun n ↦ (ha_Ioo n).1.le
      have hL_lt : L < minimalPeriodicSol f T s :=
        (ciInf_le ha_bdd 0).trans_lt hlt
      have hm_mem := (minimalPeriodicSol_spec hf).2.1 s hs
      have hL_Icc : L ∈ Icc (0 : ℝ) 1 := ⟨hL_ge, (hL_lt.trans hm_mem.2).le⟩
      have hL_fix : shiftedPoincareMap f s T L = L := by
        have ha_mem_Icc : ∀ n, a n ∈ Icc (0 : ℝ) 1 := fun n ↦
          ⟨(ha_Ioo n).1.le, ((ha_Ioo n).2.trans hm_mem.2).le⟩
        have hcomp : Tendsto (fun n ↦ shiftedPoincareMap f s T (a n)) atTop
            (𝓝 (shiftedPoincareMap f s T L)) :=
          ((poincareMap_continuousOn (hf.shift hs)).congr
            (fun x hx ↦ shiftedPoincareMap_eq_poincareMap_shift hf hs hx)
            L hL_Icc).tendsto.comp
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ha_tend
              (Filter.Eventually.of_forall ha_mem_Icc))
        have hshift : Tendsto (fun n ↦ a (n + 1)) atTop (𝓝 L) :=
          ha_tend.comp (tendsto_add_atTop_nat 1)
        have heq_seq : (fun n ↦ shiftedPoincareMap f s T (a n)) = fun n ↦ a (n + 1) := by
          ext n; dsimp only [a]; rw [iterate_succ_apply']
        rw [heq_seq] at hcomp
        exact tendsto_nhds_unique hcomp hshift
      rcases eq_or_lt_of_le hL_ge with hL0 | hL_pos
      · exact hL0.symm
      · exfalso
        have hneg := shiftedPoincareDisp_neg_of_lt_minimal hf hs ⟨hL_pos, hL_lt⟩
        have hdisp := shiftedPoincareDisp_def f s T L
        linarith
    rw [hinf_eq] at ha_tend
    exact ha_tend.congr fun n ↦ (ha_eq n).symm

/-- **Proposition `basins_attraction` (i)**: if `p` solves `\eqref{ODE}` on `[t̄, +∞)` with
`p(t̄) > p^T_M(t̄)`, then `p(t) → 1` as `t → +∞`. -/
theorem tendsto_one_of_gt_maximalPeriodicSol {f : ℝ → ℝ → ℝ} {T tbar : ℝ} {p : ℝ → ℝ}
    (hf : HasBistableODEHyps f T) (htbar : 0 ≤ tbar) (hp : IsOdefSol f tbar p)
    (hgt : maximalPeriodicSol f T tbar < p tbar) :
    Tendsto p atTop (𝓝 1) := by
  have hT := period_pos' hf
  obtain ⟨Mf, hMf_pos, hMf⟩ := hf.exists_abs_le
  obtain ⟨hM_per, _, _⟩ := maximalPeriodicSol_spec hf
  have hsub_0 : Ici tbar ⊆ Ici (0 : ℝ) := Ici_subset_Ici.mpr htbar
  have hM_sol_tbar : IsOdefSol f tbar (maximalPeriodicSol f T) :=
    isOdefSol_iff.mpr ⟨fun s hs ↦ (isOdefSol_iff.mp (isPeriodicOdefSol_iff.mp hM_per).1).1 s
        (hsub_0 hs),
      fun s hs ↦ ((isOdefSol_iff.mp (isPeriodicOdefSol_iff.mp hM_per).1).2 s
        (hsub_0 hs)).mono hsub_0⟩
  have hgt_all : ∀ s ∈ Ici tbar, maximalPeriodicSol f T s < p s :=
    isOdefSol_lt_of_lt hf htbar hM_sol_tbar hp hgt
  have hp_lip := isOdefSol_lipschitz_after hMf htbar hp
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨m, hm_pos, hm⟩ : ∃ m : ℕ, 0 < m ∧ T / (m : ℝ) < ε / (2 * Mf) := by
    obtain ⟨m, hm⟩ := exists_nat_gt (T / (ε / (2 * Mf)))
    have hm1 : 0 < m := by
      by_contra h0
      have hm0 : m = 0 := Nat.eq_zero_of_not_pos h0
      subst hm0
      have : 0 < T / (ε / (2 * Mf)) := by positivity
      linarith
    refine ⟨m, hm1, ?_⟩
    exact (div_lt_iff₀ (Nat.cast_pos.mpr hm1)).mpr
      ((div_lt_iff₀ (by positivity : 0 < ε / (2 * Mf))).mp hm |>.trans_eq (mul_comm _ _))
  set l : ℝ := T / (m : ℝ)
  have hl_pos : 0 < l := div_pos hT (Nat.cast_pos.mpr hm_pos)
  have hgrid : ∀ i : Fin (m + 1),
      ∃ N : ℕ, ∀ n ≥ N, 1 - p (tbar + (i : ℝ) * l + (n : ℝ) * T) < ε / 2 := fun i ↦ by
    set s := tbar + (i : ℝ) * l
    have hs : tbar ≤ s := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hl_pos.le)
    have hsub_s : Ici s ⊆ Ici tbar := Ici_subset_Ici.mpr hs
    have hp_s : IsOdefSol f s p :=
      isOdefSol_iff.mpr ⟨fun r hr ↦ (isOdefSol_iff.mp hp).1 r (hsub_s hr),
        fun r hr ↦ ((isOdefSol_iff.mp hp).2 r (hsub_s hr)).mono hsub_s⟩
    have htend :=
      tendsto_stroboscopic_one_of_gt_maximal hf (htbar.trans hs) hp_s (hgt_all s hs)
    have hev := (Metric.tendsto_atTop.mp htend) (ε / 2) (by linarith)
    obtain ⟨N, hN⟩ := hev
    refine ⟨N, fun n hn ↦ ?_⟩
    have hd := hN n hn
    rw [Real.dist_eq, abs_sub_comm] at hd
    exact (le_abs_self _).trans_lt hd
  choose N hN using hgrid
  set Nmax : ℕ := Finset.univ.sup N
  refine ⟨tbar + (Nmax : ℝ) * T, fun t ht ↦ ?_⟩
  have ht_tbar : tbar ≤ t :=
    ht.trans' (le_add_of_nonneg_right (mul_nonneg Nmax.cast_nonneg hT.le))
  let n : ℕ := Nat.floor ((t - tbar) / T)
  have hn_ge : Nmax ≤ n := by
    apply Nat.le_floor
    rw [le_div_iff₀ hT]
    linarith
  have hn_le : (n : ℝ) * T ≤ t - tbar := by
    linarith [(le_div_iff₀ hT).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr ht_tbar) hT.le))]
  have ht_lt : t - tbar < ((n : ℝ) + 1) * T := by
    linarith [(div_lt_iff₀ hT).mp (Nat.lt_floor_add_one ((t - tbar) / T))]
  set r : ℝ := t - tbar - (n : ℝ) * T
  have hr_ge : 0 ≤ r := by linarith
  have hr_lt : r < T := by linarith
  let idx : ℕ := Nat.floor (r / l)
  have hidx_le : (idx : ℝ) ≤ r / l := Nat.floor_le (div_nonneg hr_ge hl_pos.le)
  have hidx_lt_add : r / l < (idx : ℝ) + 1 := Nat.lt_floor_add_one (r / l)
  have hidx_lt_m : idx < m + 1 := by
    have hlt_m : r / l < (m : ℝ) := by
      rw [div_lt_iff₀ hl_pos]
      calc r < T := hr_lt
        _ = (m : ℝ) * l := by simp only [l]; field_simp [(Nat.cast_pos.mpr hm_pos).ne']
    have hle_m : (idx : ℝ) < (m : ℝ) := hidx_le.trans_lt hlt_m
    have : idx < m := by exact_mod_cast hle_m
    omega
  let i : Fin (m + 1) := ⟨idx, hidx_lt_m⟩
  set s_i : ℝ := tbar + (i : ℝ) * l + (n : ℝ) * T
  have hs_i_ge : tbar ≤ s_i := by
    dsimp only [s_i]; linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) i.1) hl_pos.le,
      mul_nonneg n.cast_nonneg hT.le]
  have hs_i_le_t : s_i ≤ t := by
    have h1 := (le_div_iff₀ hl_pos).mp hidx_le
    dsimp only [s_i, i, r] at h1 ⊢
    linarith
  have ht_sub_s : t - s_i < l := by
    have h1 := (div_lt_iff₀ hl_pos).mp hidx_lt_add
    dsimp only [s_i, i, r] at h1 ⊢
    linarith
  have hclose : 1 - p s_i < ε / 2 := hN i n ((Finset.le_sup (Finset.mem_univ i)).trans hn_ge)
  have hdiff : |p t - p s_i| < ε / 2 := by
    have h1 := hp_lip t ht_tbar s_i hs_i_ge
    rw [abs_of_nonneg (sub_nonneg.mpr hs_i_le_t)] at h1
    calc |p t - p s_i| ≤ Mf * (t - s_i) := h1
      _ < Mf * l := mul_lt_mul_of_pos_left ht_sub_s hMf_pos
      _ < Mf * (ε / (2 * Mf)) := mul_lt_mul_of_pos_left hm hMf_pos
      _ = ε / 2 := by field_simp [hMf_pos.ne']
  have hp_le1 : p t ≤ 1 := ((isOdefSol_iff.mp hp).1 t ht_tbar).2
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hp_le1), neg_sub]
  linarith [(neg_lt.mp (abs_lt.mp hdiff).1)]

/-- **Proposition `basins_attraction` (ii)**: if `p` solves `\eqref{ODE}` on `[t̄, +∞)` with
`p(t̄) < p^T_m(t̄)`, then `p(t) → 0` as `t → +∞`. -/
theorem tendsto_zero_of_lt_minimalPeriodicSol {f : ℝ → ℝ → ℝ} {T tbar : ℝ} {p : ℝ → ℝ}
    (hf : HasBistableODEHyps f T) (htbar : 0 ≤ tbar) (hp : IsOdefSol f tbar p)
    (hlt : p tbar < minimalPeriodicSol f T tbar) :
    Tendsto p atTop (𝓝 0) := by
  have hT := period_pos' hf
  obtain ⟨Mf, hMf_pos, hMf⟩ := hf.exists_abs_le
  obtain ⟨hm_per, _, _⟩ := minimalPeriodicSol_spec hf
  have hsub_0 : Ici tbar ⊆ Ici (0 : ℝ) := Ici_subset_Ici.mpr htbar
  have hm_sol_tbar : IsOdefSol f tbar (minimalPeriodicSol f T) :=
    isOdefSol_iff.mpr ⟨fun s hs ↦ (isOdefSol_iff.mp (isPeriodicOdefSol_iff.mp hm_per).1).1 s
        (hsub_0 hs),
      fun s hs ↦ ((isOdefSol_iff.mp (isPeriodicOdefSol_iff.mp hm_per).1).2 s
        (hsub_0 hs)).mono hsub_0⟩
  have hlt_all : ∀ s ∈ Ici tbar, p s < minimalPeriodicSol f T s :=
    isOdefSol_lt_of_lt hf htbar hp hm_sol_tbar hlt
  have hp_lip := isOdefSol_lipschitz_after hMf htbar hp
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨m, hm_pos, hm⟩ : ∃ m : ℕ, 0 < m ∧ T / (m : ℝ) < ε / (2 * Mf) := by
    obtain ⟨m, hm⟩ := exists_nat_gt (T / (ε / (2 * Mf)))
    have hm1 : 0 < m := by
      by_contra h0
      have hm0 : m = 0 := Nat.eq_zero_of_not_pos h0
      subst hm0
      have : 0 < T / (ε / (2 * Mf)) := by positivity
      linarith
    refine ⟨m, hm1, ?_⟩
    exact (div_lt_iff₀ (Nat.cast_pos.mpr hm1)).mpr
      ((div_lt_iff₀ (by positivity : 0 < ε / (2 * Mf))).mp hm |>.trans_eq (mul_comm _ _))
  set l : ℝ := T / (m : ℝ)
  have hl_pos : 0 < l := div_pos hT (Nat.cast_pos.mpr hm_pos)
  have hgrid : ∀ i : Fin (m + 1),
      ∃ N : ℕ, ∀ n ≥ N, p (tbar + (i : ℝ) * l + (n : ℝ) * T) < ε / 2 := fun i ↦ by
    set s := tbar + (i : ℝ) * l
    have hs : tbar ≤ s := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hl_pos.le)
    have hsub_s : Ici s ⊆ Ici tbar := Ici_subset_Ici.mpr hs
    have hp_s : IsOdefSol f s p :=
      isOdefSol_iff.mpr ⟨fun r hr ↦ (isOdefSol_iff.mp hp).1 r (hsub_s hr),
        fun r hr ↦ ((isOdefSol_iff.mp hp).2 r (hsub_s hr)).mono hsub_s⟩
    have htend := tendsto_stroboscopic_zero_of_lt_minimal hf (htbar.trans hs) hp_s (hlt_all s hs)
    have hev := (Metric.tendsto_atTop.mp htend) (ε / 2) (by linarith)
    obtain ⟨N, hN⟩ := hev
    refine ⟨N, fun n hn ↦ ?_⟩
    have hd := hN n hn
    rw [Real.dist_eq, sub_zero] at hd
    exact (le_abs_self _).trans_lt hd
  choose N hN using hgrid
  set Nmax : ℕ := Finset.univ.sup N
  refine ⟨tbar + (Nmax : ℝ) * T, fun t ht ↦ ?_⟩
  have ht_tbar : tbar ≤ t :=
    ht.trans' (le_add_of_nonneg_right (mul_nonneg Nmax.cast_nonneg hT.le))
  let n : ℕ := Nat.floor ((t - tbar) / T)
  have hn_ge : Nmax ≤ n := by
    apply Nat.le_floor
    rw [le_div_iff₀ hT]
    linarith
  have hn_le : (n : ℝ) * T ≤ t - tbar := by
    linarith [(le_div_iff₀ hT).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr ht_tbar) hT.le))]
  have ht_lt : t - tbar < ((n : ℝ) + 1) * T := by
    linarith [(div_lt_iff₀ hT).mp (Nat.lt_floor_add_one ((t - tbar) / T))]
  set r : ℝ := t - tbar - (n : ℝ) * T
  have hr_ge : 0 ≤ r := by linarith
  have hr_lt : r < T := by linarith
  let idx : ℕ := Nat.floor (r / l)
  have hidx_le : (idx : ℝ) ≤ r / l := Nat.floor_le (div_nonneg hr_ge hl_pos.le)
  have hidx_lt_add : r / l < (idx : ℝ) + 1 := Nat.lt_floor_add_one (r / l)
  have hidx_lt_m : idx < m + 1 := by
    have hlt_m : r / l < (m : ℝ) := by
      rw [div_lt_iff₀ hl_pos]
      calc r < T := hr_lt
        _ = (m : ℝ) * l := by simp only [l]; field_simp [(Nat.cast_pos.mpr hm_pos).ne']
    have hle_m : (idx : ℝ) < (m : ℝ) := hidx_le.trans_lt hlt_m
    have : idx < m := by exact_mod_cast hle_m
    omega
  let i : Fin (m + 1) := ⟨idx, hidx_lt_m⟩
  set s_i : ℝ := tbar + (i : ℝ) * l + (n : ℝ) * T
  have hs_i_ge : tbar ≤ s_i := by
    dsimp only [s_i]; linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) i.1) hl_pos.le,
      mul_nonneg n.cast_nonneg hT.le]
  have hs_i_le_t : s_i ≤ t := by
    have h1 := (le_div_iff₀ hl_pos).mp hidx_le
    dsimp only [s_i, i, r] at h1 ⊢
    linarith
  have ht_sub_s : t - s_i < l := by
    have h1 := (div_lt_iff₀ hl_pos).mp hidx_lt_add
    dsimp only [s_i, i, r] at h1 ⊢
    linarith
  have hclose : p s_i < ε / 2 := hN i n ((Finset.le_sup (Finset.mem_univ i)).trans hn_ge)
  have hdiff : |p t - p s_i| < ε / 2 := by
    have h1 := hp_lip t ht_tbar s_i hs_i_ge
    rw [abs_of_nonneg (sub_nonneg.mpr hs_i_le_t)] at h1
    calc |p t - p s_i| ≤ Mf * (t - s_i) := h1
      _ < Mf * l := mul_lt_mul_of_pos_left ht_sub_s hMf_pos
      _ < Mf * (ε / (2 * Mf)) := mul_lt_mul_of_pos_left hm hMf_pos
      _ = ε / 2 := by field_simp [hMf_pos.ne']
  have hp_ge0 : 0 ≤ p t := ((isOdefSol_iff.mp hp).1 t ht_tbar).1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hp_ge0]
  linarith [(abs_lt.mp hdiff).2]

/-- **Proposition `basins_attraction`**: full basin-of-attraction dichotomy for `\eqref{ODE}`
starting from `p(t̄) = p₀`. -/
theorem proposition_basins_attraction {f : ℝ → ℝ → ℝ} {T tbar p₀ : ℝ} {p : ℝ → ℝ}
    (hf : HasBistableODEHyps f T) (htbar : 0 ≤ tbar) (hp : IsOdefSolFrom f tbar p₀ p) :
    (maximalPeriodicSol f T tbar < p₀ → Tendsto p atTop (𝓝 1)) ∧
    (p₀ < minimalPeriodicSol f T tbar → Tendsto p atTop (𝓝 0)) := by
  obtain ⟨hsol, hinit⟩ := isOdefSolFrom_iff.mp hp
  refine ⟨fun hgt ↦ tendsto_one_of_gt_maximalPeriodicSol hf htbar hsol (hinit.symm ▸ hgt),
    fun hlt ↦ tendsto_zero_of_lt_minimalPeriodicSol hf htbar hsol (hinit.symm ▸ hlt)⟩

/-- Exact threshold characterization of convergence to `1` for `\eqref{ODE}` on `[t̄, +∞)`. -/
theorem tendsto_one_iff_gt_maximalPeriodicSol {f : ℝ → ℝ → ℝ} {T tbar : ℝ} {p : ℝ → ℝ}
    (hf : HasBistableODEHyps f T) (htbar : 0 ≤ tbar) (hp : IsOdefSol f tbar p) :
    Tendsto p atTop (𝓝 1) ↔ maximalPeriodicSol f T tbar < p tbar := by
  refine ⟨fun htend ↦ ?_, fun hgt ↦ tendsto_one_of_gt_maximalPeriodicSol hf htbar hp hgt⟩
  by_contra hle
  push Not at hle
  obtain ⟨hM_per, _, _⟩ := maximalPeriodicSol_spec hf
  have hsub : Ici tbar ⊆ Ici (0 : ℝ) := Ici_subset_Ici.mpr htbar
  have hM_sol : IsOdefSol f tbar (maximalPeriodicSol f T) :=
    isOdefSol_iff.mpr ⟨fun s hs ↦ (isOdefSol_iff.mp (isPeriodicOdefSol_iff.mp hM_per).1).1 s
        (hsub hs),
      fun s hs ↦ ((isOdefSol_iff.mp (isPeriodicOdefSol_iff.mp hM_per).1).2 s
        (hsub hs)).mono hsub⟩
  have hp_le := isOdefSol_le_of_le hf htbar hp hM_sol hle
  obtain ⟨Mmax, hMmax_lt, hMmax⟩ := exists_maximalPeriodicSol_le_lt_one hf
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend ((1 - Mmax) / 2) (by linarith)
  set t := max tbar N
  have ht_tbar : tbar ≤ t := le_max_left _ _
  have ht_N : N ≤ t := le_max_right _ _
  have h1 := hN t ht_N
  rw [Real.dist_eq, abs_lt] at h1
  have h2 := (hp_le t ht_tbar).trans (hMmax t (htbar.trans ht_tbar))
  linarith

end Papers.arxiv_2601_08630
