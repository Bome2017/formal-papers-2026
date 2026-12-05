module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rohan Hore, Rina Foygel Barber,
   "Distribution-free certificate of similarity between distributions with blurred total
   variation distance", arXiv:2602.05862 (v3), https://arxiv.org/abs/2602.05862. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_05862.ConfidenceBounds
public import Papers.arxiv_2602_05862.TVProperties

import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.Order.Monotone
import Papers.arxiv_2602_05862.AdaptiveConcentration
import Papers.arxiv_2602_05862.MonteCarloExpectations

/-!
# Uniform-in-Bandwidth and Bandwidth-Adaptive Confidence Bounds

This module formalizes the remaining confidence bound theorems of `arXiv:2602.05862v3`:

1. Finite-grid uniform warm-up (`finite_grid_naive_ucb`, `finite_grid_naive_lcb`).
2. Extremal level-crossing bandwidth lemmas (`exists_max_bandwidth_eq`,
   `exists_min_bandwidth_ge_eq`).
3. Monotonized envelope chain (`monotonizedUp_le_probTvDist`, `monotonized_envelope_chain`) and
   uniform-in-bandwidth confidence bounds (`thm_ucb_uniform`, `thm_lcb_uniform`,
   `thm_uniform_confidence_bounds`).
4. Bandwidth-adaptive fixed-bandwidth confidence bounds (`thm_ucb_bandwidth_adaptive`,
   `thm_lcb_bandwidth_adaptive_raw`, `thm_lcb_bandwidth_adaptive`, `thm_bandwidth_adaptive`).
5. Combined Monte Carlo, bandwidth-adaptive, and uniform-in-bandwidth UCB
   (`thm_UCB_and_LCB_monotonized_TV`).

## Main declarations

- `Papers.«arxiv-2602.05862».finite_grid_naive_ucb`,
  `Papers.«arxiv-2602.05862».finite_grid_naive_lcb`
- `Papers.«arxiv-2602.05862».exists_max_bandwidth_eq`,
  `Papers.«arxiv-2602.05862».exists_min_bandwidth_ge_eq`
- `Papers.«arxiv-2602.05862».monotonizedUp_le_probTvDist`,
  `Papers.«arxiv-2602.05862».monotonized_envelope_chain`
- `Papers.«arxiv-2602.05862».thm_ucb_uniform`,
  `Papers.«arxiv-2602.05862».thm_lcb_uniform`,
  `Papers.«arxiv-2602.05862».thm_uniform_confidence_bounds`
- `Papers.«arxiv-2602.05862».thm_ucb_bandwidth_adaptive`,
  `Papers.«arxiv-2602.05862».thm_lcb_bandwidth_adaptive_raw`,
  `Papers.«arxiv-2602.05862».thm_lcb_bandwidth_adaptive`,
  `Papers.«arxiv-2602.05862».thm_bandwidth_adaptive`
- `Papers.«arxiv-2602.05862».thm_UCB_and_LCB_monotonized_TV`

## Source correspondence

- `main.tex` (`arXiv:2602.05862v3`):
  - Section~\ref{sec:uniform_confidence_bounds} (`main.tex:433-455`): `finite_grid_naive_ucb`,
    `finite_grid_naive_lcb`, `monotonizedUp_le_probTvDist`, `monotonized_envelope_chain`.
  - `\label{thm:ucb_uniform}` (`main.tex:452-455`, extended version `main.tex:1363-1377`):
    `thm_ucb_uniform`, `thm_lcb_uniform`, `thm_uniform_confidence_bounds`.
  - `\label{thm:ucb_bandwidth_adaptive}` (`main.tex:468-476`, extended version
    `main.tex:1432-1453`): `thm_ucb_bandwidth_adaptive`, `thm_lcb_bandwidth_adaptive_raw`,
    `thm_lcb_bandwidth_adaptive`, `thm_bandwidth_adaptive`.
  - `\label{thm:UCB_and_LCB_monotonized_TV}` (`main.tex:2049-2059`):
    `thm_UCB_and_LCB_monotonized_TV`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set unitInterval
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2602_05862

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### 1. Finite-Grid Uniform Confidence Bounds (Section 3.2 Warm-Up) -/

section FiniteGrid

/-- Finite-grid uniform `DF-UCB` via union bound applied to `thm_naive_confidence_bounds_ucb`
at confidence level `α / H.card`. -/
theorem finite_grid_naive_ucb {d n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : IsKernel d ψ) {H : Finset ℝ}
    (hH_ne : H.Nonempty) (hH_pos : ∀ h ∈ H, 0 < h) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    IsUniformDFUCB (n := n) (m := m) (fun h P Q ↦ blurredTvDist P Q ψ h) (H : Set ℝ) α
      (fun h z ↦ naiveUCB ψ h (α / (H.card : ℝ)) z.1.1 z.1.2) := by
  refine (isUniformDFUCB_iff _ _ _ _).2 fun P Q _ _ ↦ ?_
  have hcard_pos : (0 : ℝ) < H.card := Nat.cast_pos.2 hH_ne.card_pos
  have hcard_ge : (1 : ℝ) ≤ H.card := Nat.one_le_cast.2 hH_ne.card_pos
  have hα'_pos : 0 < α / (H.card : ℝ) := div_pos hα0 hcard_pos
  have hα'_lt : α / (H.card : ℝ) < 1 :=
    (div_le_self hα0.le hcard_ge).trans_lt hα1
  let E : ℝ → Set (((Fin n → Euc d) × (Fin m → Euc d)) × I) := fun h ↦
    {z | blurredTvDist P Q ψ h ≤ naiveUCB ψ h (α / (H.card : ℝ)) z.1.1 z.1.2}
  have hE_meas : ∀ h ∈ H, MeasurableSet (E h) := fun h hh ↦ by
    have hEq : E h = {z | blurredTvDist P Q ψ h ≤
        blurredTvDist (empMeasure z.1.1) (empMeasure z.1.2) ψ h +
          epsTerm n m (α / (H.card : ℝ))} := by
      ext z; simp only [E, naiveUCB_def, Set.mem_ofPred_eq]
    rw [hEq]
    exact measurableSet_le measurable_const
      (((measurable_blurredTvDist_emp hn hm hψ (hH_pos h hh)).comp measurable_fst).add
        measurable_const)
  have hE_compl_le : ∀ h ∈ H,
      (randomizedSampleLaw n m P Q).real (E h)ᶜ ≤ α / (H.card : ℝ) := fun h hh ↦ by
    have hcov := (isDFUCB_iff _ _ _).1
      (thm_naive_confidence_bounds_ucb hn hm hψ (hH_pos h hh) hα'_pos hα'_lt) P Q
    rw [measureReal_compl (hE_meas h hh), probReal_univ]
    linarith
  let Good : Set (((Fin n → Euc d) × (Fin m → Euc d)) × I) :=
    (⋃ h ∈ H, (E h)ᶜ)ᶜ
  have hGood_meas : MeasurableSet Good :=
    (Finset.measurableSet_biUnion H fun h hh ↦ (hE_meas h hh).compl).compl
  have hBad_le : (randomizedSampleLaw n m P Q).real (⋃ h ∈ H, (E h)ᶜ) ≤ α := by
    calc (randomizedSampleLaw n m P Q).real (⋃ h ∈ H, (E h)ᶜ)
        ≤ ∑ h ∈ H, (randomizedSampleLaw n m P Q).real (E h)ᶜ :=
          measureReal_biUnion_finset_le H fun h ↦ (E h)ᶜ
      _ ≤ ∑ _h ∈ H, α / (H.card : ℝ) := Finset.sum_le_sum hE_compl_le
      _ = α := by rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hcard_pos.ne']
  have hGood_ge : 1 - α ≤ (randomizedSampleLaw n m P Q).real Good := by
    have hcomp := measureReal_compl (μ := randomizedSampleLaw n m P Q)
      (Finset.measurableSet_biUnion H fun h hh ↦ (hE_meas h hh).compl)
    rw [probReal_univ] at hcomp
    change 1 - α ≤ (randomizedSampleLaw n m P Q).real Good
    linarith
  refine hGood_ge.trans (measureReal_mono fun z hz ↦ ?_)
  intro h hh
  by_contra hnot
  exact hz (Set.mem_biUnion hh hnot)

/-- Finite-grid uniform `DF-LCB` via union bound applied to `thm_naive_confidence_bounds_lcb`
at confidence level `α / H.card`. -/
theorem finite_grid_naive_lcb {d n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : IsKernel d ψ) {H : Finset ℝ}
    (hH_ne : H.Nonempty) (hH_pos : ∀ h ∈ H, 0 < h) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    IsUniformDFLCB (n := n) (m := m) (fun h P Q ↦ blurredTvDist P Q ψ h) (H : Set ℝ) α
      (fun h z ↦ naiveLCB ψ h (α / (H.card : ℝ)) z.1.1 z.1.2) := by
  refine (isUniformDFLCB_iff _ _ _ _).2 fun P Q _ _ ↦ ?_
  have hcard_pos : (0 : ℝ) < H.card := Nat.cast_pos.2 hH_ne.card_pos
  have hcard_ge : (1 : ℝ) ≤ H.card := Nat.one_le_cast.2 hH_ne.card_pos
  have hα'_pos : 0 < α / (H.card : ℝ) := div_pos hα0 hcard_pos
  have hα'_lt : α / (H.card : ℝ) < 1 :=
    (div_le_self hα0.le hcard_ge).trans_lt hα1
  let E : ℝ → Set (((Fin n → Euc d) × (Fin m → Euc d)) × I) := fun h ↦
    {z | naiveLCB ψ h (α / (H.card : ℝ)) z.1.1 z.1.2 ≤ blurredTvDist P Q ψ h}
  have hE_meas : ∀ h ∈ H, MeasurableSet (E h) := fun h hh ↦ by
    by_cases h2 : 2 ≤ n ∧ 2 ≤ m
    · have hEq : E h = {z | max (blurredTvDist (empMeasure z.1.1) (empMeasure z.1.2) ψ h -
          blurredTvDist (splitEmpMeasure1 z.1.1) (splitEmpMeasure2 z.1.1) ψ h -
          blurredTvDist (splitEmpMeasure1 z.1.2) (splitEmpMeasure2 z.1.2) ψ h -
          3 * epsTerm (n - 1) (m - 1) (α / (H.card : ℝ))) 0 ≤ blurredTvDist P Q ψ h} := by
        ext z; simp only [E, naiveLCB_def, h2.1, h2.2, and_self, ↓reduceIte, Set.mem_ofPred_eq]
      rw [hEq]
      have hfst : Measurable (Prod.fst :
          ((Fin n → Euc d) × (Fin m → Euc d)) × I → (Fin n → Euc d) × (Fin m → Euc d)) :=
        measurable_fst
      have hm1 := (measurable_blurredTvDist_emp hn hm hψ (hH_pos h hh)).comp hfst
      have hm2 := (measurable_blurredTvDist_splitEmp h2.1 hψ (hH_pos h hh)).comp
        (measurable_fst.comp hfst)
      have hm3 := (measurable_blurredTvDist_splitEmp h2.2 hψ (hH_pos h hh)).comp
        (measurable_snd.comp hfst)
      exact measurableSet_le
        ((((hm1.sub hm2).sub hm3).sub measurable_const).max measurable_const)
        measurable_const
    · have hEq : E h = Set.univ := by
        ext z
        simp only [E, naiveLCB_def, h2, ↓reduceIte, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        exact blurredTvDist_nonneg
      rw [hEq]; exact MeasurableSet.univ
  have hE_compl_le : ∀ h ∈ H,
      (randomizedSampleLaw n m P Q).real (E h)ᶜ ≤ α / (H.card : ℝ) := fun h hh ↦ by
    have hcov := (isDFLCB_iff _ _ _).1
      (thm_naive_confidence_bounds_lcb hn hm hψ (hH_pos h hh) hα'_pos hα'_lt) P Q
    rw [measureReal_compl (hE_meas h hh), probReal_univ]
    linarith
  let Good : Set (((Fin n → Euc d) × (Fin m → Euc d)) × I) :=
    (⋃ h ∈ H, (E h)ᶜ)ᶜ
  have hBad_le : (randomizedSampleLaw n m P Q).real (⋃ h ∈ H, (E h)ᶜ) ≤ α := by
    calc (randomizedSampleLaw n m P Q).real (⋃ h ∈ H, (E h)ᶜ)
        ≤ ∑ h ∈ H, (randomizedSampleLaw n m P Q).real (E h)ᶜ :=
          measureReal_biUnion_finset_le H fun h ↦ (E h)ᶜ
      _ ≤ ∑ _h ∈ H, α / (H.card : ℝ) := Finset.sum_le_sum hE_compl_le
      _ = α := by rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hcard_pos.ne']
  have hGood_ge : 1 - α ≤ (randomizedSampleLaw n m P Q).real Good := by
    have hcomp := measureReal_compl (μ := randomizedSampleLaw n m P Q)
      (Finset.measurableSet_biUnion H fun h hh ↦ (hE_meas h hh).compl)
    rw [probReal_univ] at hcomp
    change 1 - α ≤ (randomizedSampleLaw n m P Q).real Good
    linarith
  refine hGood_ge.trans (measureReal_mono fun z hz ↦ ?_)
  intro h hh
  by_contra hnot
  exact hz (Set.mem_biUnion hh hnot)

end FiniteGrid

/-! ### 2. Level-Crossing Bandwidth Selection and Uniform Confidence Bounds -/

section UniformBounds

/-- For any `0 < r < probTvDist P Q`, there exists a largest bandwidth `hstar > 0` where
`blurredTvDist P Q ψ hstar = r`, and `h ≤ hstar` for every `h ≥ 0` with
`r ≤ blurredTvDist P Q ψ h`. -/
theorem exists_max_bandwidth_eq {d : ℕ} (P Q : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : IsKernel d ψ) {r : ℝ}
    (hr0 : 0 < r) (hrP : r < probTvDist P Q) :
    ∃ hstar : ℝ, 0 < hstar ∧ blurredTvDist P Q ψ hstar = r ∧
      ∀ h, 0 ≤ h → r ≤ blurredTvDist P Q ψ h → h ≤ hstar := by
  let S : Set ℝ := Ici 0 ∩ (fun h ↦ blurredTvDist P Q ψ h) ⁻¹' Ici r
  have hS_ne : S.Nonempty := ⟨0, le_rfl, by simpa [blurredTvDist_zero] using hrP.le⟩
  have hS_closed : IsClosed S :=
    (continuousOn_blurredTvDist P Q hψ).preimage_isClosed_of_isClosed isClosed_Ici isClosed_Ici
  have hS_bdd : BddAbove S := by
    obtain ⟨H₀, hH₀⟩ :=
      eventually_atTop.1 ((tendsto_blurredTvDist_atTop P Q hψ).eventually (gt_mem_nhds hr0))
    refine ⟨H₀, fun h hh ↦ le_of_not_gt fun hgt ↦ ?_⟩
    exact not_le_of_gt (hH₀ h hgt.le) hh.2
  let hstar : ℝ := sSup S
  have hhstar_mem : hstar ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  have hle_r : blurredTvDist P Q ψ hstar ≤ r := by
    by_contra hgt
    push Not at hgt
    have hc := (continuousOn_blurredTvDist P Q hψ) hstar hhstar_mem.1
    rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds] at hc
    obtain ⟨δ, hδ, hball⟩ := hc (blurredTvDist P Q ψ hstar - r) (sub_pos.2 hgt)
    have hmem : hstar + δ / 2 ∈ S := by
      have hh_ge0 : 0 ≤ hstar + δ / 2 := by
        have h0 : 0 ≤ hstar := Set.mem_Ici.1 hhstar_mem.1
        linarith
      refine ⟨Set.mem_Ici.2 hh_ge0, ?_⟩
      have hdist : dist (hstar + δ / 2) hstar < δ := by
        rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ)]
        linarith
      have hlt := hball (Set.mem_Ici.2 hh_ge0) hdist
      rw [Real.dist_eq, abs_sub_lt_iff] at hlt
      exact Set.mem_preimage.2 (Set.mem_Ici.2 (by linarith [hlt.2]))
    have hle := le_csSup hS_bdd hmem
    linarith
  have heq : blurredTvDist P Q ψ hstar = r := le_antisymm hle_r hhstar_mem.2
  have hne0 : hstar ≠ 0 := by
    intro h0
    rw [h0, blurredTvDist_zero] at heq
    linarith
  exact ⟨hstar, lt_of_le_of_ne hhstar_mem.1 hne0.symm, heq,
    fun h hh hr ↦ le_csSup hS_bdd ⟨hh, hr⟩⟩

/-- For any `h₀ ≥ 0` and `0 < r < blurredTvDist P Q ψ h₀`, there exists a smallest bandwidth
`hstar > h₀` where `blurredTvDist P Q ψ hstar = r`, and `hstar ≤ h` for every `h ≥ h₀` with
`blurredTvDist P Q ψ h ≤ r`. -/
theorem exists_min_bandwidth_ge_eq {d : ℕ} (P Q : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : IsKernel d ψ) {h₀ r : ℝ}
    (hh₀ : 0 ≤ h₀) (hr0 : 0 < r) (hrh₀ : r < blurredTvDist P Q ψ h₀) :
    ∃ hstar : ℝ, h₀ < hstar ∧ blurredTvDist P Q ψ hstar = r ∧
      ∀ h, h₀ ≤ h → blurredTvDist P Q ψ h ≤ r → hstar ≤ h := by
  let T : Set ℝ := Ici h₀ ∩ (fun h ↦ blurredTvDist P Q ψ h) ⁻¹' Iic r
  have hT_ne : T.Nonempty := by
    obtain ⟨H₀, hH₀⟩ :=
      eventually_atTop.1 ((tendsto_blurredTvDist_atTop P Q hψ).eventually (gt_mem_nhds hr0))
    exact ⟨max h₀ H₀, le_max_left _ _, (hH₀ _ (le_max_right _ _)).le⟩
  have hT_closed : IsClosed T :=
    ((continuousOn_blurredTvDist P Q hψ).mono (Ici_subset_Ici.2 hh₀)).preimage_isClosed_of_isClosed
      isClosed_Ici isClosed_Iic
  have hT_bdd : BddBelow T := ⟨h₀, fun _ ht ↦ ht.1⟩
  let hstar : ℝ := sInf T
  have hhstar_mem : hstar ∈ T := hT_closed.csInf_mem hT_ne hT_bdd
  have hhstar_ne : hstar ≠ h₀ := by
    intro h0
    have hle : blurredTvDist P Q ψ hstar ≤ r := hhstar_mem.2
    rw [h0] at hle
    linarith
  have hhstar_gt : h₀ < hstar := lt_of_le_of_ne hhstar_mem.1 hhstar_ne.symm
  have hge_r : r ≤ blurredTvDist P Q ψ hstar := by
    by_contra hlt
    push Not at hlt
    have hc := (continuousOn_blurredTvDist P Q hψ) hstar (hh₀.trans hhstar_gt.le)
    rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds] at hc
    obtain ⟨δ, hδ, hball⟩ := hc (r - blurredTvDist P Q ψ hstar) (sub_pos.2 hlt)
    let h1 : ℝ := max h₀ (hstar - δ / 2)
    have hh1_ge : h₀ ≤ h1 := le_max_left _ _
    have hh1_lt : h1 < hstar := max_lt hhstar_gt (by linarith)
    have hdist : dist h1 hstar < δ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.2 hh1_lt), neg_sub]
      have h1_ge2 : hstar - δ / 2 ≤ h1 := le_max_right _ _
      linarith
    have hval := hball (hh₀.trans hh1_ge) hdist
    rw [Real.dist_eq] at hval
    have hle_r : blurredTvDist P Q ψ h1 ≤ r := by
      have hle_abs := le_abs_self (blurredTvDist P Q ψ h1 - blurredTvDist P Q ψ hstar)
      linarith
    have hle := csInf_le hT_bdd ⟨hh1_ge, hle_r⟩
    linarith
  exact ⟨hstar, hhstar_gt, le_antisymm hhstar_mem.2 hge_r,
    fun h hh hr ↦ csInf_le hT_bdd ⟨hh, hr⟩⟩

/-- Upper bound `\dtv^{h, \mathrm{up}}(P, Q) \le \dtv(P, Q)` (`main.tex:448`). -/
theorem monotonizedUp_le_probTvDist {d : ℕ} (P Q : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : IsKernel d ψ) (h : ℝ) :
    monotonizedUp P Q ψ h ≤ probTvDist P Q := by
  rw [monotonizedUp_def]
  refine csSup_le ⟨blurredTvDist P Q ψ h, h, le_rfl, rfl⟩ ?_
  rintro _ ⟨h1, _, rfl⟩
  exact blurredTvDist_le_probTvDist P Q hψ h1

/-- Monotonized envelope chain
`\dtv^{h, \mathrm{lo}}(P, Q) \le \dtv^h(P, Q) \le \dtv^{h, \mathrm{up}}(P, Q) \le \dtv(P, Q)`
(`main.tex:447-448`). -/
theorem monotonized_envelope_chain {d : ℕ} (P Q : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : IsKernel d ψ) {h : ℝ} (hh : 0 < h) :
    monotonizedLo P Q ψ h ≤ blurredTvDist P Q ψ h ∧
      blurredTvDist P Q ψ h ≤ monotonizedUp P Q ψ h ∧
      monotonizedUp P Q ψ h ≤ probTvDist P Q :=
  ⟨monotonizedLo_le_blurredTvDist P Q ψ hh.le le_rfl,
   blurredTvDist_le_monotonizedUp P Q hψ le_rfl,
   monotonizedUp_le_probTvDist P Q hψ h⟩

private lemma uniform_ucb_grid_reduction {d n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (P Q : Measure (Euc d)) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {ψ : Euc d → ℝ} (hψ : IsKernel d ψ) {α : ℝ} (hα0 : 0 < α)
    (U : ℝ → ((Fin n → Euc d) × (Fin m → Euc d)) × I → ℝ)
    (hU_lower : ∀ h > 0, ∀ z, ((min n m : ℕ) : ℝ)⁻¹ ≤ U h z)
    (hU_point : ∀ h' > 0, ∃ E : Set (((Fin n → Euc d) × (Fin m → Euc d)) × I),
      MeasurableSet E ∧ 1 - α / ((min n m : ℕ) : ℝ) ≤ (randomizedSampleLaw n m P Q).real E ∧
      ∀ z ∈ E, ∀ h ∈ Ioc 0 h', blurredTvDist P Q ψ h' + ((min n m : ℕ) : ℝ)⁻¹ ≤ U h z) :
    1 - α ≤ (randomizedSampleLaw n m P Q).real
      {z | ∀ h ∈ Ioi (0 : ℝ), blurredTvDist P Q ψ h ≤ U h z} := by
  let M : ℕ := min n m
  have hM_pos_nat : 1 ≤ M := le_min hn hm
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.2 hM_pos_nat
  by_cases htv_le : probTvDist P Q ≤ (M : ℝ)⁻¹
  · have huniv : {z : ((Fin n → Euc d) × (Fin m → Euc d)) × I |
        ∀ h ∈ Ioi (0 : ℝ), blurredTvDist P Q ψ h ≤ U h z} = Set.univ := by
      ext z; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      intro h hh
      exact (blurredTvDist_le_probTvDist P Q hψ h).trans (htv_le.trans (hU_lower h hh z))
    rw [huniv, probReal_univ]; linarith
  push Not at htv_le
  let I_set : Finset ℕ := (Finset.Ico 1 M).filter fun i ↦ (i : ℝ) / (M : ℝ) < probTvDist P Q
  have h1_lt_M : 1 < M := by
    by_contra hle
    have hM1 : M = 1 := by omega
    rw [hM1, Nat.cast_one, inv_one] at htv_le
    linarith [probTvDist_le_one P Q]
  have h1_mem : 1 ∈ I_set :=
    Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨le_rfl, h1_lt_M⟩, by simpa [one_div] using htv_le⟩
  have hI_ne : I_set.Nonempty := ⟨1, h1_mem⟩
  have hI_card : (I_set.card : ℝ) ≤ M := by
    have hsub : I_set ⊆ Finset.Ico 1 M := Finset.filter_subset _ _
    have hle := (Finset.card_le_card hsub).trans (by rw [Nat.card_Ico]; omega :
      (Finset.Ico 1 M).card ≤ M)
    exact_mod_cast hle
  have hspec : ∀ i ∈ I_set, ∃ hstar : ℝ, 0 < hstar ∧
      blurredTvDist P Q ψ hstar = (i : ℝ) / (M : ℝ) ∧
      ∀ h, 0 ≤ h → (i : ℝ) / (M : ℝ) ≤ blurredTvDist P Q ψ h → h ≤ hstar := by
    intro i hi
    rw [Finset.mem_filter, Finset.mem_Ico] at hi
    exact exists_max_bandwidth_eq P Q hψ (div_pos (Nat.cast_pos.2 hi.1.1) hM_pos) hi.2
  classical
  let hfun : ℕ → ℝ := fun i ↦ if hi : i ∈ I_set then Classical.choose (hspec i hi) else 1
  have hhfun_pos : ∀ i ∈ I_set, 0 < hfun i := fun i hi ↦ by
    dsimp only [hfun]; rw [dite_eq_left hi]; exact (Classical.choose_spec (hspec i hi)).1
  have hhfun_eq : ∀ i ∈ I_set, blurredTvDist P Q ψ (hfun i) = (i : ℝ) / (M : ℝ) := fun i hi ↦ by
    dsimp only [hfun]; rw [dite_eq_left hi]
    exact (Classical.choose_spec (hspec i hi)).2.1
  have hhfun_max : ∀ i ∈ I_set, ∀ h,
      0 ≤ h → (i : ℝ) / (M : ℝ) ≤ blurredTvDist P Q ψ h → h ≤ hfun i := fun i hi ↦ by
    dsimp only [hfun]; rw [dite_eq_left hi]
    exact (Classical.choose_spec (hspec i hi)).2.2
  have hEspec : ∀ i ∈ I_set, ∃ E : Set (((Fin n → Euc d) × (Fin m → Euc d)) × I),
      MeasurableSet E ∧ 1 - α / (M : ℝ) ≤ (randomizedSampleLaw n m P Q).real E ∧
      ∀ z ∈ E, ∀ h ∈ Ioc 0 (hfun i),
        blurredTvDist P Q ψ (hfun i) + (M : ℝ)⁻¹ ≤ U h z :=
    fun i hi ↦ hU_point (hfun i) (hhfun_pos i hi)
  let Efun : ℕ → Set (((Fin n → Euc d) × (Fin m → Euc d)) × I) := fun i ↦
    if hi : i ∈ I_set then Classical.choose (hEspec i hi) else Set.univ
  have hE_meas : ∀ i ∈ I_set, MeasurableSet (Efun i) := fun i hi ↦ by
    dsimp only [Efun]; rw [dite_eq_left hi]
    exact (Classical.choose_spec (hEspec i hi)).1
  have hE_compl : ∀ i ∈ I_set, (randomizedSampleLaw n m P Q).real (Efun i)ᶜ ≤ α / (M : ℝ) :=
    fun i hi ↦ by
      dsimp only [Efun]; rw [dite_eq_left hi]
      rw [measureReal_compl (Classical.choose_spec (hEspec i hi)).1, probReal_univ]
      linarith [(Classical.choose_spec (hEspec i hi)).2.1]
  have hE_cov : ∀ i ∈ I_set, ∀ z ∈ Efun i, ∀ h ∈ Ioc 0 (hfun i),
      blurredTvDist P Q ψ (hfun i) + (M : ℝ)⁻¹ ≤ U h z := fun i hi ↦ by
    dsimp only [Efun]; rw [dite_eq_left hi]
    exact (Classical.choose_spec (hEspec i hi)).2.2
  let Good : Set (((Fin n → Euc d) × (Fin m → Euc d)) × I) := (⋃ i ∈ I_set, (Efun i)ᶜ)ᶜ
  have hBad_le : (randomizedSampleLaw n m P Q).real (⋃ i ∈ I_set, (Efun i)ᶜ) ≤ α := by
    calc (randomizedSampleLaw n m P Q).real (⋃ i ∈ I_set, (Efun i)ᶜ)
        ≤ ∑ i ∈ I_set, (randomizedSampleLaw n m P Q).real (Efun i)ᶜ :=
          measureReal_biUnion_finset_le I_set fun i ↦ (Efun i)ᶜ
      _ ≤ ∑ _i ∈ I_set, α / (M : ℝ) := Finset.sum_le_sum hE_compl
      _ = (I_set.card : ℝ) * (α / (M : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (M : ℝ) * (α / (M : ℝ)) :=
          mul_le_mul_of_nonneg_right hI_card (div_nonneg hα0.le hM_pos.le)
      _ = α := mul_div_cancel₀ _ hM_pos.ne'
  have hGood_ge : 1 - α ≤ (randomizedSampleLaw n m P Q).real Good := by
    have hcomp := measureReal_compl (μ := randomizedSampleLaw n m P Q)
      (Finset.measurableSet_biUnion I_set fun i hi ↦ (hE_meas i hi).compl)
    rw [probReal_univ] at hcomp
    change 1 - α ≤ (randomizedSampleLaw n m P Q).real Good
    linarith
  refine hGood_ge.trans (measureReal_mono fun z hz ↦ ?_)
  intro h hh
  by_cases hsmall : blurredTvDist P Q ψ h < (M : ℝ)⁻¹
  · exact hsmall.le.trans (hU_lower h hh z)
  push Not at hsmall
  let k : ℕ := I_set.max' hI_ne
  let j : ℕ := Nat.floor ((M : ℝ) * blurredTvDist P Q ψ h)
  let i : ℕ := min k j
  have hk_mem : k ∈ I_set := Finset.max'_mem I_set hI_ne
  have hk_ico : k ∈ Finset.Ico 1 M ∧ (k : ℝ) / (M : ℝ) < probTvDist P Q :=
    Finset.mem_filter.1 hk_mem
  have hj_ge1 : 1 ≤ j := Nat.le_floor (by
    rw [Nat.cast_one, ← mul_inv_cancel₀ hM_pos.ne']
    exact mul_le_mul_of_nonneg_left hsmall hM_pos.le)
  have hi_ge1 : 1 ≤ i := le_min (Finset.mem_Ico.1 hk_ico.1).1 hj_ge1
  have hi_lt_M : i < M := lt_of_le_of_lt (min_le_left _ _) (Finset.mem_Ico.1 hk_ico.1).2
  have hi_lt_tv : (i : ℝ) / (M : ℝ) < probTvDist P Q := by
    have hik : (i : ℝ) ≤ (k : ℝ) := Nat.cast_le.2 (min_le_left _ _)
    exact (div_le_div_of_nonneg_right hik hM_pos.le).trans_lt hk_ico.2
  have hi_mem : i ∈ I_set := Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨hi_ge1, hi_lt_M⟩, hi_lt_tv⟩
  have hi_le_dtv : (i : ℝ) / (M : ℝ) ≤ blurredTvDist P Q ψ h := by
    have hij : (i : ℝ) ≤ j := Nat.cast_le.2 (min_le_right _ _)
    have hj_le : (j : ℝ) ≤ (M : ℝ) * blurredTvDist P Q ψ h :=
      Nat.floor_le (mul_nonneg hM_pos.le blurredTvDist_nonneg)
    exact (div_le_iff₀ hM_pos).2 (by linarith)
  have hh_le_hi : h ≤ hfun i := hhfun_max i hi_mem h hh.le hi_le_dtv
  have hdtv_le_step : blurredTvDist P Q ψ h ≤ (i : ℝ) / (M : ℝ) + (M : ℝ)⁻¹ := by
    by_cases hjk : j ≤ k
    · have hij : i = j := min_eq_right hjk
      have hj_lt := Nat.lt_floor_add_one ((M : ℝ) * blurredTvDist P Q ψ h)
      have hdiv : blurredTvDist P Q ψ h < ((j : ℝ) + 1) / (M : ℝ) :=
        (lt_div_iff₀ hM_pos).2 (by linarith)
      rw [hij]
      linarith [show ((j : ℝ) + 1) / (M : ℝ) = (j : ℝ) / (M : ℝ) + (M : ℝ)⁻¹ by
        rw [add_div, one_div]]
    · push Not at hjk
      have hik : i = k := min_eq_left hjk.le
      have htv_le_k1 : probTvDist P Q ≤ ((k : ℝ) + 1) / (M : ℝ) := by
        by_cases hk1 : k + 1 < M
        · by_contra hgt
          push Not at hgt
          have hk1_mem : k + 1 ∈ I_set := Finset.mem_filter.2
            ⟨Finset.mem_Ico.2 ⟨by omega, hk1⟩, by push_cast; exact hgt⟩
          have hle := Finset.le_max' I_set (k + 1) hk1_mem
          change k + 1 ≤ k at hle
          omega
        · have hk1_eq : k + 1 = M := by have := (Finset.mem_Ico.1 hk_ico.1).2; omega
          have hcast : ((k : ℝ) + 1) / (M : ℝ) = 1 := by
            have h' : (k : ℝ) + 1 = (M : ℝ) := by exact_mod_cast hk1_eq
            rw [h', div_self hM_pos.ne']
          rw [hcast]
          exact probTvDist_le_one P Q
      rw [hik]
      calc blurredTvDist P Q ψ h ≤ probTvDist P Q := blurredTvDist_le_probTvDist P Q hψ h
        _ ≤ ((k : ℝ) + 1) / (M : ℝ) := htv_le_k1
        _ = (k : ℝ) / (M : ℝ) + (M : ℝ)⁻¹ := by rw [add_div, one_div]
  have hz_mem : z ∈ Efun i := by
    by_contra hnot
    exact hz (Set.mem_biUnion hi_mem hnot)
  have hcov := hE_cov i hi_mem z hz_mem h ⟨hh, hh_le_hi⟩
  rw [hhfun_eq i hi_mem] at hcov
  linarith

/-- **Theorem (`thm:ucb_uniform`, UCB part)**: `uniformUCB` is a `DF-UCB` uniformly over all
`h ∈ (0, ∞)` at level `1 - α`. -/
theorem thm_ucb_uniform {d n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : IsKernel d ψ) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    IsUniformDFUCB (n := n) (m := m) (fun h P Q ↦ blurredTvDist P Q ψ h) (Ioi 0) α
      (fun h z ↦ uniformUCB ψ h α z.1.1 z.1.2) := by
  refine (isUniformDFUCB_iff _ _ _ _).2 fun P Q _ _ ↦ ?_
  let M : ℕ := min n m
  have hM_cast : ((min n m : ℕ) : ℝ) = min (n : ℝ) (m : ℝ) := Nat.cast_min n m
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.2 (le_min hn hm)
  have hM_ge1 : (1 : ℝ) ≤ M := Nat.one_le_cast.2 (le_min hn hm)
  have hα'_pos : 0 < α / min (n : ℝ) m := by rw [← hM_cast]; exact div_pos hα0 hM_pos
  have hα'_lt : α / min (n : ℝ) m < 1 := by
    rw [← hM_cast]; exact (div_le_self hα0.le hM_ge1).trans_lt hα1
  refine uniform_ucb_grid_reduction hn hm P Q hψ hα0 _ (fun h hh z ↦ ?_) (fun h' hh' ↦ ?_)
  · have := isProbabilityMeasure_empMeasure hn z.1.1
    have := isProbabilityMeasure_empMeasure hm z.1.2
    have hmon_nn : 0 ≤ monotonizedUp (empMeasure z.1.1) (empMeasure z.1.2) ψ h :=
      blurredTvDist_nonneg.trans (blurredTvDist_le_monotonizedUp _ _ hψ le_rfl)
    rw [uniformUCB_def, hM_cast]
    linarith [epsTerm_nonneg n m (α / min (n : ℝ) m)]
  · refine ⟨{z | blurredTvDist P Q ψ h' ≤
        blurredTvDist (empMeasure z.1.1) (empMeasure z.1.2) ψ h' +
          epsTerm n m (α / min (n : ℝ) m)},
      ?_, ?_, ?_⟩
    · exact measurableSet_le measurable_const
        (((measurable_blurredTvDist_emp hn hm hψ hh').comp measurable_fst).add measurable_const)
    · have hcov := (isDFUCB_iff _ _ _).1
        (thm_naive_confidence_bounds_ucb hn hm hψ hh' hα'_pos hα'_lt) P Q
      rw [hM_cast]
      simpa [naiveUCB_def] using hcov
    · intro z hz h hh
      have := isProbabilityMeasure_empMeasure hn z.1.1
      have := isProbabilityMeasure_empMeasure hm z.1.2
      have hmon := blurredTvDist_le_monotonizedUp (empMeasure z.1.1) (empMeasure z.1.2) hψ hh.2
      change blurredTvDist P Q ψ h' ≤
        blurredTvDist (empMeasure z.1.1) (empMeasure z.1.2) ψ h' +
          epsTerm n m (α / min (n : ℝ) m) at hz
      rw [uniformUCB_def, hM_cast]
      linarith

/-- **Theorem (`thm:ucb_uniform`, LCB part)**: for any `h₀ > 0`, `uniformLCB` is a `DF-LCB`
uniformly over all `h ∈ [h₀, ∞)` at level `1 - α`. -/
theorem thm_lcb_uniform {d n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : IsKernel d ψ) {h₀ α : ℝ} (hh₀ : 0 < h₀)
    (hα0 : 0 < α) (hα1 : α < 1) :
    IsUniformDFLCB (n := n) (m := m) (fun h P Q ↦ blurredTvDist P Q ψ h) (Ici h₀) α
      (fun h z ↦ uniformLCB ψ h₀ h α z.1.1 z.1.2) := by
  refine (isUniformDFLCB_iff _ _ _ _).2 fun P Q _ _ ↦ ?_
  by_cases h2 : 2 ≤ n ∧ 2 ≤ m
  swap
  · have huniv : {z : ((Fin n → Euc d) × (Fin m → Euc d)) × I |
        ∀ h ∈ Ici h₀, uniformLCB ψ h₀ h α z.1.1 z.1.2 ≤ blurredTvDist P Q ψ h} = Set.univ := by
      ext z; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      intro h _
      rw [uniformLCB_def]
      simp only [h2, ↓reduceIte]
      exact blurredTvDist_nonneg
    rw [huniv, probReal_univ]; linarith
  rcases h2 with ⟨hn2, hm2⟩
  let M : ℕ := min n m
  have hM_cast : (M : ℝ) = min (n : ℝ) (m : ℝ) := Nat.cast_min n m
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.2 (le_min hn hm)
  have hM_ge1 : (1 : ℝ) ≤ M := Nat.one_le_cast.2 (le_min hn hm)
  have hα'_pos : 0 < α / (M : ℝ) := div_pos hα0 hM_pos
  have hα'_lt : α / (M : ℝ) < 1 := (div_le_self hα0.le hM_ge1).trans_lt hα1
  let r₀ : ℝ := blurredTvDist P Q ψ h₀
  let I_set : Finset ℕ :=
    insert 0 ((Finset.Ico 1 M).filter fun i ↦ (i : ℝ) / (M : ℝ) < r₀)
  have hI_ne : I_set.Nonempty := ⟨0, Finset.mem_insert_self 0 _⟩
  have hI_card : (I_set.card : ℝ) ≤ M := by
    have hsub : I_set ⊆ Finset.Ico 0 M := by
      intro i hi
      rcases Finset.mem_insert.1 hi with rfl | hi'
      · exact Finset.mem_Ico.2 ⟨le_rfl, le_min hn hm⟩
      · have h1 := (Finset.mem_filter.1 hi').1
        exact Finset.mem_Ico.2 ⟨Nat.zero_le _, (Finset.mem_Ico.1 h1).2⟩
    have hle := (Finset.card_le_card hsub).trans (by rw [Nat.card_Ico]; omega :
      (Finset.Ico 0 M).card ≤ M)
    exact_mod_cast hle
  have hspec : ∀ i ∈ I_set, ∃ hstar : ℝ, h₀ ≤ hstar ∧
      blurredTvDist P Q ψ hstar = r₀ - (i : ℝ) / (M : ℝ) ∧
      ∀ h, h₀ ≤ h → blurredTvDist P Q ψ h ≤ r₀ - (i : ℝ) / (M : ℝ) → hstar ≤ h := by
    intro i hi
    rcases Finset.mem_insert.1 hi with rfl | hi'
    · exact ⟨h₀, le_rfl, by simp [r₀], fun h hh _ ↦ hh⟩
    · have hi_ico := (Finset.mem_filter.1 hi').1
      have hi_lt := (Finset.mem_filter.1 hi').2
      obtain ⟨hstar, hh_gt, heq, hmin⟩ := exists_min_bandwidth_ge_eq P Q hψ hh₀.le
        (sub_pos.2 hi_lt) (sub_lt_self r₀ (div_pos (Nat.cast_pos.2 (Finset.mem_Ico.1 hi_ico).1)
          hM_pos))
      exact ⟨hstar, hh_gt.le, heq, hmin⟩
  classical
  let hfun : ℕ → ℝ := fun i ↦ if hi : i ∈ I_set then Classical.choose (hspec i hi) else h₀
  have hhfun_ge : ∀ i ∈ I_set, h₀ ≤ hfun i := fun i hi ↦ by
    dsimp only [hfun]; rw [dite_eq_left hi]
    exact (Classical.choose_spec (hspec i hi)).1
  have hhfun_pos : ∀ i ∈ I_set, 0 < hfun i := fun i hi ↦ hh₀.trans_le (hhfun_ge i hi)
  have hhfun_eq : ∀ i ∈ I_set, blurredTvDist P Q ψ (hfun i) = r₀ - (i : ℝ) / (M : ℝ) :=
    fun i hi ↦ by
      dsimp only [hfun]; rw [dite_eq_left hi]
      exact (Classical.choose_spec (hspec i hi)).2.1
  have hhfun_min : ∀ i ∈ I_set, ∀ h,
      h₀ ≤ h → blurredTvDist P Q ψ h ≤ r₀ - (i : ℝ) / (M : ℝ) → hfun i ≤ h := fun i hi ↦ by
    dsimp only [hfun]; rw [dite_eq_left hi]
    exact (Classical.choose_spec (hspec i hi)).2.2
  let Gfun : ℝ → ((Fin n → Euc d) × (Fin m → Euc d)) → ℝ := fun h p ↦
    blurredTvDist (empMeasure p.1) (empMeasure p.2) ψ h -
      blurredTvDist (splitEmpMeasure1 p.1) (splitEmpMeasure2 p.1) ψ h -
      blurredTvDist (splitEmpMeasure1 p.2) (splitEmpMeasure2 p.2) ψ h
  let Efun : ℕ → Set (((Fin n → Euc d) × (Fin m → Euc d)) × I) := fun i ↦
    {z | Gfun (hfun i) z.1 - 3 * epsTerm (n - 1) (m - 1) (α / (M : ℝ)) ≤
      blurredTvDist P Q ψ (hfun i)}
  have hE_meas : ∀ i ∈ I_set, MeasurableSet (Efun i) := fun i hi ↦ by
    have hhi := hhfun_pos i hi
    have hfst : Measurable (Prod.fst :
        ((Fin n → Euc d) × (Fin m → Euc d)) × I → (Fin n → Euc d) × (Fin m → Euc d)) :=
      measurable_fst
    have hm_emp := (measurable_blurredTvDist_emp hn hm hψ hhi).comp hfst
    have hm_sp1 := (measurable_blurredTvDist_splitEmp hn2 hψ hhi).comp
      (measurable_fst.comp hfst)
    have hm_sp2 := (measurable_blurredTvDist_splitEmp hm2 hψ hhi).comp
      (measurable_snd.comp hfst)
    dsimp only [Efun, Gfun]
    exact measurableSet_le
      (((hm_emp.sub hm_sp1).sub hm_sp2).sub measurable_const) measurable_const
  have hE_compl : ∀ i ∈ I_set, (randomizedSampleLaw n m P Q).real (Efun i)ᶜ ≤ α / (M : ℝ) :=
    fun i hi ↦ by
      have hcov := (isDFLCB_iff _ _ _).1
        (thm_naive_confidence_bounds_lcb hn hm hψ (hhfun_pos i hi) hα'_pos hα'_lt) P Q
      have hsub : {z : ((Fin n → Euc d) × (Fin m → Euc d)) × I |
          naiveLCB ψ (hfun i) (α / (M : ℝ)) z.1.1 z.1.2 ≤ blurredTvDist P Q ψ (hfun i)} =
          Efun i := by
        ext z
        simp only [naiveLCB_def, hn2, hm2, and_self, ↓reduceIte, Efun, Gfun, Set.mem_ofPred_eq,
          max_le_iff, and_iff_left_iff_imp]
        intro _; exact blurredTvDist_nonneg
      rw [hsub] at hcov
      rw [measureReal_compl (hE_meas i hi), probReal_univ]
      linarith
  let Good : Set (((Fin n → Euc d) × (Fin m → Euc d)) × I) := (⋃ i ∈ I_set, (Efun i)ᶜ)ᶜ
  have hBad_le : (randomizedSampleLaw n m P Q).real (⋃ i ∈ I_set, (Efun i)ᶜ) ≤ α := by
    calc (randomizedSampleLaw n m P Q).real (⋃ i ∈ I_set, (Efun i)ᶜ)
        ≤ ∑ i ∈ I_set, (randomizedSampleLaw n m P Q).real (Efun i)ᶜ :=
          measureReal_biUnion_finset_le I_set fun i ↦ (Efun i)ᶜ
      _ ≤ ∑ _i ∈ I_set, α / (M : ℝ) := Finset.sum_le_sum hE_compl
      _ = (I_set.card : ℝ) * (α / (M : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (M : ℝ) * (α / (M : ℝ)) :=
          mul_le_mul_of_nonneg_right hI_card (div_nonneg hα0.le hM_pos.le)
      _ = α := mul_div_cancel₀ _ hM_pos.ne'
  have hGood_ge : 1 - α ≤ (randomizedSampleLaw n m P Q).real Good := by
    have hcomp := measureReal_compl (μ := randomizedSampleLaw n m P Q)
      (Finset.measurableSet_biUnion I_set fun i hi ↦ (hE_meas i hi).compl)
    rw [probReal_univ] at hcomp
    change 1 - α ≤ (randomizedSampleLaw n m P Q).real Good
    linarith
  refine hGood_ge.trans (measureReal_mono fun z hz ↦ ?_)
  intro h hh
  have hh_mem : h₀ ≤ h := hh
  let S_inf : Set ℝ := { r : ℝ | ∃ h1 : ℝ, h₀ ≤ h1 ∧ h1 ≤ h ∧ r = Gfun h1 z.1 }
  have hS_bdd : BddBelow S_inf := by
    refine ⟨-2, ?_⟩
    rintro _ ⟨h1, _, _, rfl⟩
    have := isProbabilityMeasure_empMeasure hn z.1.1
    have := isProbabilityMeasure_empMeasure hm z.1.2
    have := isProbabilityMeasure_splitEmpMeasure1 hn2 z.1.1
    have := isProbabilityMeasure_splitEmpMeasure2 hn2 z.1.1
    have := isProbabilityMeasure_splitEmpMeasure1 hm2 z.1.2
    have := isProbabilityMeasure_splitEmpMeasure2 hm2 z.1.2
    dsimp only [Gfun]
    linarith [blurredTvDist_nonneg (P := empMeasure z.1.1) (Q := empMeasure z.1.2)
      (ψ := ψ) (h := h1),
      blurredTvDist_le_one (splitEmpMeasure1 z.1.1) (splitEmpMeasure2 z.1.1) hψ h1,
      blurredTvDist_le_one (splitEmpMeasure1 z.1.2) (splitEmpMeasure2 z.1.2) hψ h1]
  have hstep : ∀ i ∈ I_set, hfun i ≤ h →
      r₀ - (i : ℝ) / (M : ℝ) ≤ blurredTvDist P Q ψ h + (M : ℝ)⁻¹ →
      uniformLCB ψ h₀ h α z.1.1 z.1.2 ≤ blurredTvDist P Q ψ h := by
    intro i hi hle_h hbound
    have hz_mem : z ∈ Efun i := by
      by_contra hnot; exact hz (Set.mem_biUnion hi hnot)
    have hinf_le : sInf S_inf ≤ Gfun (hfun i) z.1 :=
      csInf_le hS_bdd ⟨hfun i, hhfun_ge i hi, hle_h, rfl⟩
    change Gfun (hfun i) z.1 - 3 * epsTerm (n - 1) (m - 1) (α / (M : ℝ)) ≤
      blurredTvDist P Q ψ (hfun i) at hz_mem
    rw [hhfun_eq i hi] at hz_mem
    rw [uniformLCB_def]
    simp only [hn2, hm2, and_self, ↓reduceIte, max_le_iff]
    refine ⟨?_, blurredTvDist_nonneg⟩
    rw [← hM_cast]
    change sInf S_inf - 3 * epsTerm (n - 1) (m - 1) (α / (M : ℝ)) - (M : ℝ)⁻¹ ≤
      blurredTvDist P Q ψ h
    linarith
  by_cases hgt : r₀ ≤ blurredTvDist P Q ψ h
  · exact hstep 0 (Finset.mem_insert_self 0 _) (by
      have heq0 : hfun 0 = h₀ := le_antisymm
        (hhfun_min 0 (Finset.mem_insert_self 0 _) h₀ le_rfl (by simp [r₀]))
        (hhfun_ge 0 (Finset.mem_insert_self 0 _))
      rw [heq0]; exact hh_mem)
      (by simp only [Nat.cast_zero, zero_div, sub_zero]; linarith [(inv_pos.2 hM_pos).le])
  push Not at hgt
  let diff : ℝ := r₀ - blurredTvDist P Q ψ h
  have hdiff_pos : 0 < diff := sub_pos.2 hgt
  let k : ℕ := I_set.max' hI_ne
  let j : ℕ := Nat.floor ((M : ℝ) * diff)
  let i : ℕ := min k j
  have hk_mem : k ∈ I_set := Finset.max'_mem I_set hI_ne
  have hi_mem : i ∈ I_set := by
    by_cases hi0 : i = 0
    · rw [hi0]; exact Finset.mem_insert_self 0 _
    · have hk0 : k ≠ 0 := fun h ↦ hi0 (Nat.le_zero.1 (h ▸ min_le_left k j))
      have hk_f := Finset.mem_filter.1 ((Finset.mem_insert.1 hk_mem).resolve_left hk0)
      refine Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨by omega, ?_⟩, ?_⟩)
      · exact lt_of_le_of_lt (min_le_left _ _) (Finset.mem_Ico.1 hk_f.1).2
      · exact (div_le_div_of_nonneg_right (Nat.cast_le.2 (min_le_left _ _)) hM_pos.le).trans_lt
          hk_f.2
  have hi_le_diff : (i : ℝ) / (M : ℝ) ≤ diff := by
    have hij : (i : ℝ) ≤ j := Nat.cast_le.2 (min_le_right _ _)
    have hj_le : (j : ℝ) ≤ (M : ℝ) * diff := Nat.floor_le (mul_nonneg hM_pos.le hdiff_pos.le)
    exact (div_le_iff₀ hM_pos).2 (by linarith)
  have hhi_le : hfun i ≤ h :=
    hhfun_min i hi_mem h hh_mem (by dsimp only [diff] at hi_le_diff; linarith)
  have hbound : r₀ - (i : ℝ) / (M : ℝ) ≤ blurredTvDist P Q ψ h + (M : ℝ)⁻¹ := by
    by_cases hjk : j ≤ k
    · have hij : i = j := min_eq_right hjk
      have hj_lt := Nat.lt_floor_add_one ((M : ℝ) * diff)
      have hdiv : diff < ((j : ℝ) + 1) / (M : ℝ) := (lt_div_iff₀ hM_pos).2 (by linarith)
      rw [hij]
      have : ((j : ℝ) + 1) / (M : ℝ) = (j : ℝ) / (M : ℝ) + (M : ℝ)⁻¹ := by rw [add_div, one_div]
      dsimp only [diff] at hdiv; linarith
    · push Not at hjk
      have hik : i = k := min_eq_left hjk.le
      have hk_lt_M : k < M := by
        rcases Finset.mem_insert.1 hk_mem with h0 | hk_f
        · rw [h0]; exact le_min hn hm
        · exact (Finset.mem_Ico.1 (Finset.mem_filter.1 hk_f).1).2
      have hr₀_le : r₀ ≤ ((k : ℝ) + 1) / (M : ℝ) := by
        by_cases hk1 : k + 1 < M
        · by_contra hgt_r
          push Not at hgt_r
          have hk1_mem : k + 1 ∈ I_set := Finset.mem_insert_of_mem (Finset.mem_filter.2
            ⟨Finset.mem_Ico.2 ⟨by omega, hk1⟩, by push_cast; exact hgt_r⟩)
          have hle := Finset.le_max' I_set (k + 1) hk1_mem
          change k + 1 ≤ k at hle
          omega
        · have hk1_eq : k + 1 = M := by omega
          have hcast : ((k : ℝ) + 1) / (M : ℝ) = 1 := by
            have h' : (k : ℝ) + 1 = (M : ℝ) := by exact_mod_cast hk1_eq
            rw [h', div_self hM_pos.ne']
          rw [hcast]
          exact blurredTvDist_le_one P Q hψ h₀
      rw [hik]
      have : ((k : ℝ) + 1) / (M : ℝ) = (k : ℝ) / (M : ℝ) + (M : ℝ)⁻¹ := by rw [add_div, one_div]
      linarith [blurredTvDist_nonneg (P := P) (Q := Q) (ψ := ψ) (h := h)]
  exact hstep i hi_mem hhi_le hbound

/-- **Theorem (`thm:ucb_uniform`, combined)**: `uniformUCB` is uniformly valid over `(0, ∞)` and
`uniformLCB` is uniformly valid over `[h₀, ∞)` for every `h₀ > 0`. -/
theorem thm_uniform_confidence_bounds {d n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : IsKernel d ψ) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    IsUniformDFUCB (n := n) (m := m) (fun h P Q ↦ blurredTvDist P Q ψ h) (Ioi 0) α
        (fun h z ↦ uniformUCB ψ h α z.1.1 z.1.2) ∧
      ∀ h₀ > 0, IsUniformDFLCB (n := n) (m := m) (fun h P Q ↦ blurredTvDist P Q ψ h) (Ici h₀) α
        (fun h z ↦ uniformLCB ψ h₀ h α z.1.1 z.1.2) :=
  ⟨thm_ucb_uniform hn hm hψ hα0 hα1, fun _ hh₀ ↦ thm_lcb_uniform hn hm hψ hh₀ hα0 hα1⟩

end UniformBounds

/-! ### 3. Bandwidth-Adaptive Confidence Bounds (`thm:ucb_bandwidth_adaptive`) -/

section AdaptiveBounds

private lemma twoSample_integral_G_le {d n m : ℕ} (hn2 : 2 ≤ n) (hm2 : 2 ≤ m)
    (P Q : Measure (Euc d)) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {ψ : Euc d → ℝ} (hψ : IsKernel d ψ) {h : ℝ} (hh : 0 < h) :
    (∫ q : (Fin n → Euc d) × (Fin m → Euc d),
        (blurredTvDist (empMeasure q.1) (empMeasure q.2) ψ h -
          blurredTvDist (splitEmpMeasure1 q.1) (splitEmpMeasure2 q.1) ψ h -
          blurredTvDist (splitEmpMeasure1 q.2) (splitEmpMeasure2 q.2) ψ h)
        ∂twoSampleLaw n m P Q) ≤ blurredTvDist P Q ψ h := by
  have hn1 : 1 ≤ n := by omega
  have hm1 : 1 ≤ m := by omega
  have h0 : Integrable (fun p : (Fin n → Euc d) × (Fin m → Euc d) ↦
      blurredTvDist (empMeasure p.1) (empMeasure p.2) ψ h) (twoSampleLaw n m P Q) :=
    Integrable.of_bound (measurable_blurredTvDist_emp hn1 hm1 hψ hh).aestronglyMeasurable 1
      (Eventually.of_forall fun p ↦ by
        have := isProbabilityMeasure_empMeasure hn1 p.1
        have := isProbabilityMeasure_empMeasure hm1 p.2
        rw [Real.norm_eq_abs, abs_of_nonneg blurredTvDist_nonneg]
        exact blurredTvDist_le_one _ _ hψ h)
  have h1 : Integrable (fun p : (Fin n → Euc d) × (Fin m → Euc d) ↦
      blurredTvDist (splitEmpMeasure1 p.1) (splitEmpMeasure2 p.1) ψ h) (twoSampleLaw n m P Q) :=
    Integrable.of_bound
      ((measurable_blurredTvDist_splitEmp hn2 hψ hh).comp measurable_fst).aestronglyMeasurable 1
      (Eventually.of_forall fun p ↦ by
        have := isProbabilityMeasure_splitEmpMeasure1 hn2 p.1
        have := isProbabilityMeasure_splitEmpMeasure2 hn2 p.1
        rw [Real.norm_eq_abs, abs_of_nonneg blurredTvDist_nonneg]
        exact blurredTvDist_le_one _ _ hψ h)
  have h2 : Integrable (fun p : (Fin n → Euc d) × (Fin m → Euc d) ↦
      blurredTvDist (splitEmpMeasure1 p.2) (splitEmpMeasure2 p.2) ψ h) (twoSampleLaw n m P Q) :=
    Integrable.of_bound
      ((measurable_blurredTvDist_splitEmp hm2 hψ hh).comp measurable_snd).aestronglyMeasurable 1
      (Eventually.of_forall fun p ↦ by
        have := isProbabilityMeasure_splitEmpMeasure1 hm2 p.2
        have := isProbabilityMeasure_splitEmpMeasure2 hm2 p.2
        rw [Real.norm_eq_abs, abs_of_nonneg blurredTvDist_nonneg]
        exact blurredTvDist_le_one _ _ hψ h)
  have hm1' : MeasurePreserving Prod.fst (twoSampleLaw n m P Q) (iidLaw n P) :=
    ⟨measurable_fst, by simp [twoSampleLaw_def]⟩
  have hm2' : MeasurePreserving Prod.snd (twoSampleLaw n m P Q) (iidLaw m Q) :=
    ⟨measurable_snd, by simp [twoSampleLaw_def]⟩
  have hsp : (∫ q : (Fin n → Euc d) × (Fin m → Euc d),
        (blurredTvDist (empMeasure q.1) (empMeasure q.2) ψ h -
          blurredTvDist (splitEmpMeasure1 q.1) (splitEmpMeasure2 q.1) ψ h -
          blurredTvDist (splitEmpMeasure1 q.2) (splitEmpMeasure2 q.2) ψ h)
        ∂twoSampleLaw n m P Q) =
      (∫ q : (Fin n → Euc d) × (Fin m → Euc d),
        blurredTvDist (empMeasure q.1) (empMeasure q.2) ψ h ∂twoSampleLaw n m P Q) -
      ((∫ x : Fin n → Euc d,
          blurredTvDist (splitEmpMeasure1 x) (splitEmpMeasure2 x) ψ h ∂iidLaw n P) +
       (∫ y : Fin m → Euc d,
          blurredTvDist (splitEmpMeasure1 y) (splitEmpMeasure2 y) ψ h ∂iidLaw m Q)) := by
    have hs1 := integral_sub (h0.sub h1) h2
    have hs2 := integral_sub h0 h1
    have hi1 : ∫ q : (Fin n → Euc d) × (Fin m → Euc d),
        blurredTvDist (splitEmpMeasure1 q.1) (splitEmpMeasure2 q.1) ψ h
        ∂twoSampleLaw n m P Q =
        ∫ x : Fin n → Euc d,
          blurredTvDist (splitEmpMeasure1 x) (splitEmpMeasure2 x) ψ h ∂iidLaw n P := by
      rw [← hm1'.map_eq, integral_map hm1'.measurable.aemeasurable
        (measurable_blurredTvDist_splitEmp hn2 hψ hh).aestronglyMeasurable]
    have hi2 : ∫ q : (Fin n → Euc d) × (Fin m → Euc d),
        blurredTvDist (splitEmpMeasure1 q.2) (splitEmpMeasure2 q.2) ψ h
        ∂twoSampleLaw n m P Q =
        ∫ y : Fin m → Euc d,
          blurredTvDist (splitEmpMeasure1 y) (splitEmpMeasure2 y) ψ h ∂iidLaw m Q := by
      rw [← hm2'.map_eq, integral_map hm2'.measurable.aemeasurable
        (measurable_blurredTvDist_splitEmp hm2 hψ hh).aestronglyMeasurable]
    dsimp only [Pi.sub_apply] at hs1 hs2
    rw [hs1, hs2, hi1, hi2]
    ring
  rw [hsp]
  linarith [integral_blurredTvDist_emp_le_add_split_of_two_le hn2 hm2 P Q hψ hh]

/-- **Theorem (`thm:ucb_bandwidth_adaptive`, UCB part)**: `adaptiveUCB` is a fixed-bandwidth
`DF-UCB` at level `1 - α` for all `n, m ≥ 1`, `h > 0`, `α ∈ (0, 1)`. -/
theorem thm_ucb_bandwidth_adaptive {d n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : IsKernel d ψ) {h α : ℝ} (hh : 0 < h)
    (hα0 : 0 < α) (hα1 : α < 1) :
    IsDFUCB (n := n) (m := m) (fun P Q ↦ blurredTvDist P Q ψ h) α
      (fun z ↦ adaptiveUCB ψ h α z.1.1 z.1.2) := by
  refine isDFUCB_of_deterministic (n := n) (m := m) (fun P Q ↦ blurredTvDist P Q ψ h) α
    (fun p ↦ adaptiveUCB ψ h α p.1 p.2) fun P Q _ _ ↦ ?_
  let A : Set ((Fin n → Euc d) × (Fin m → Euc d)) :=
    {p | (∫ q, blurredTvDist (empMeasure q.1) (empMeasure q.2) ψ h ∂twoSampleLaw n m P Q) -
        (√(popSigma P Q ψ h n m) * r1Const α + r1Const α ^ 2 / (3 * (min n m : ℝ))) ≤
      blurredTvDist (empMeasure p.1) (empMeasure p.2) ψ h}
  let B : Set ((Fin n → Euc d) × (Fin m → Euc d)) :=
    {p | √(popSigma P Q ψ h n m) ≤
      √(empSigma ψ h p.1 p.2) + 2 * √5 / (min n m : ℝ) * r2Const α}
  have hA : 1 - α / 2 ≤ (twoSampleLaw n m P Q).real A :=
    lem_Bernstein_upper hn hm P Q hψ hh hα0 hα1
  have hB : 1 - α / 2 ≤ (twoSampleLaw n m P Q).real B :=
    lem_Sigma_concentration hn hm P Q hψ hh hα0 hα1
  have hA_meas : MeasurableSet A :=
    measurableSet_le measurable_const (measurable_blurredTvDist_emp hn hm hψ hh)
  have hB_meas : MeasurableSet B :=
    measurableSet_le measurable_const ((measurable_empSigma hψ h).sqrt.add measurable_const)
  have hAB_sub : A ∩ B ⊆ {p | blurredTvDist P Q ψ h ≤ adaptiveUCB ψ h α p.1 p.2} := by
    intro p ⟨hpA, hpB⟩
    simp only [A, B, Set.mem_ofPred_eq] at hpA hpB ⊢
    have hE := blurredTvDist_le_integral_emp hn hm P Q hψ hh
    have hr1 : 0 ≤ r1Const α := r1Const_nonneg α
    have hmin_pos : (0 : ℝ) < min n m := Nat.cast_pos.2 (le_min hn hm)
    have hmul : √(popSigma P Q ψ h n m) * r1Const α ≤
        (√(empSigma ψ h p.1 p.2) + 2 * √5 / (min n m : ℝ) * r2Const α) * r1Const α :=
      mul_le_mul_of_nonneg_right hpB hr1
    rw [adaptiveUCB_def, adaptiveConst_def]
    have halg : (min n m : ℝ)⁻¹ * (r1Const α ^ 2 / 3 + 2 * √5 * r1Const α * r2Const α) =
        r1Const α ^ 2 / (3 * (min n m : ℝ)) + 2 * √5 / (min n m : ℝ) * r2Const α * r1Const α := by
      ring
    linarith
  have hcompl_le : (twoSampleLaw n m P Q).real (A ∩ B)ᶜ ≤ α := by
    rw [Set.compl_inter]
    calc (twoSampleLaw n m P Q).real (Aᶜ ∪ Bᶜ)
        ≤ (twoSampleLaw n m P Q).real Aᶜ + (twoSampleLaw n m P Q).real Bᶜ :=
          measureReal_union_le _ _
      _ = (1 - (twoSampleLaw n m P Q).real A) + (1 - (twoSampleLaw n m P Q).real B) := by
          rw [measureReal_compl hA_meas, measureReal_compl hB_meas, probReal_univ]
      _ ≤ α / 2 + α / 2 := add_le_add (by linarith) (by linarith)
      _ = α := by ring
  have hAB_ge : 1 - α ≤ (twoSampleLaw n m P Q).real (A ∩ B) := by
    rw [measureReal_compl (hA_meas.inter hB_meas), probReal_univ] at hcompl_le
    linarith
  exact hAB_ge.trans (measureReal_mono hAB_sub)

/-- **Theorem (`thm:ucb_bandwidth_adaptive`, raw LCB part)**: `adaptiveLCBRaw` is a
fixed-bandwidth `DF-LCB` at level `1 - α` for all `n, m ≥ 1`, `h > 0`, `α ∈ (0, 1)`. -/
theorem thm_lcb_bandwidth_adaptive_raw {d n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : IsKernel d ψ) {h α : ℝ} (hh : 0 < h)
    (hα0 : 0 < α) (hα1 : α < 1) :
    IsDFLCB (n := n) (m := m) (fun P Q ↦ blurredTvDist P Q ψ h) α
      (fun z ↦ adaptiveLCBRaw ψ h α z.1.1 z.1.2) := by
  refine isDFLCB_of_deterministic (n := n) (m := m) (fun P Q ↦ blurredTvDist P Q ψ h) α
    (fun p ↦ adaptiveLCBRaw ψ h α p.1 p.2) fun P Q _ _ ↦ ?_
  by_cases h2 : 2 ≤ n ∧ 2 ≤ m
  swap
  · have huniv : {p : (Fin n → Euc d) × (Fin m → Euc d) |
        adaptiveLCBRaw ψ h α p.1 p.2 ≤ blurredTvDist P Q ψ h} = Set.univ := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, adaptiveLCBRaw_def, h2, ↓reduceIte]
      exact blurredTvDist_nonneg
    rw [huniv, probReal_univ]; linarith
  rcases h2 with ⟨hn2, hm2⟩
  let G : (Fin n → Euc d) × (Fin m → Euc d) → ℝ := fun p ↦
    blurredTvDist (empMeasure p.1) (empMeasure p.2) ψ h -
      blurredTvDist (splitEmpMeasure1 p.1) (splitEmpMeasure2 p.1) ψ h -
      blurredTvDist (splitEmpMeasure1 p.2) (splitEmpMeasure2 p.2) ψ h
  have hG_meas : Measurable G :=
    ((measurable_blurredTvDist_emp hn hm hψ hh).sub
      ((measurable_blurredTvDist_splitEmp hn2 hψ hh).comp measurable_fst)).sub
      ((measurable_blurredTvDist_splitEmp hm2 hψ hh).comp measurable_snd)
  let A : Set ((Fin n → Euc d) × (Fin m → Euc d)) :=
    {p | G p ≤ (∫ q, G q ∂twoSampleLaw n m P Q) +
      (6 * √(popSigma P Q ψ h n m) * r1Const α + 2 * r1Const α ^ 2 / (min n m : ℝ))}
  let B : Set ((Fin n → Euc d) × (Fin m → Euc d)) :=
    {p | √(popSigma P Q ψ h n m) ≤
      √(empSigma ψ h p.1 p.2) + 2 * √5 / (min n m : ℝ) * r2Const α}
  have hA : 1 - α / 2 ≤ (twoSampleLaw n m P Q).real A :=
    lem_Bernstein_lower hn2 hm2 P Q hψ hh hα0 hα1
  have hB : 1 - α / 2 ≤ (twoSampleLaw n m P Q).real B :=
    lem_Sigma_concentration hn hm P Q hψ hh hα0 hα1
  have hA_meas : MeasurableSet A := measurableSet_le hG_meas measurable_const
  have hB_meas : MeasurableSet B :=
    measurableSet_le measurable_const ((measurable_empSigma hψ h).sqrt.add measurable_const)
  have hAB_sub : A ∩ B ⊆ {p | adaptiveLCBRaw ψ h α p.1 p.2 ≤ blurredTvDist P Q ψ h} := by
    intro p ⟨hpA, hpB⟩
    simp only [A, B, G, Set.mem_ofPred_eq] at hpA hpB ⊢
    have hE := twoSample_integral_G_le hn2 hm2 P Q hψ hh
    have hr1 : 0 ≤ r1Const α := r1Const_nonneg α
    have hmul : 6 * √(popSigma P Q ψ h n m) * r1Const α ≤
        6 * (√(empSigma ψ h p.1 p.2) + 2 * √5 / (min n m : ℝ) * r2Const α) * r1Const α :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpB (by norm_num)) hr1
    rw [adaptiveLCBRaw_def]; simp only [hn2, hm2, and_self, ↓reduceIte]
    have halg : (min n m : ℝ)⁻¹ * (2 * r1Const α ^ 2 + 12 * √5 * r1Const α * r2Const α) =
        2 * r1Const α ^ 2 / (min n m : ℝ) +
          6 * (2 * √5 / (min n m : ℝ) * r2Const α) * r1Const α := by
      ring
    linarith
  have hcompl_le : (twoSampleLaw n m P Q).real (A ∩ B)ᶜ ≤ α := by
    rw [Set.compl_inter]
    calc (twoSampleLaw n m P Q).real (Aᶜ ∪ Bᶜ)
        ≤ (twoSampleLaw n m P Q).real Aᶜ + (twoSampleLaw n m P Q).real Bᶜ :=
          measureReal_union_le _ _
      _ = (1 - (twoSampleLaw n m P Q).real A) + (1 - (twoSampleLaw n m P Q).real B) := by
          rw [measureReal_compl hA_meas, measureReal_compl hB_meas, probReal_univ]
      _ ≤ α / 2 + α / 2 := add_le_add (by linarith) (by linarith)
      _ = α := by ring
  have hAB_ge : 1 - α ≤ (twoSampleLaw n m P Q).real (A ∩ B) := by
    rw [measureReal_compl (hA_meas.inter hB_meas), probReal_univ] at hcompl_le
    linarith
  exact hAB_ge.trans (measureReal_mono hAB_sub)

/-- **Theorem (`thm:ucb_bandwidth_adaptive`, nonnegative LCB part)**: `adaptiveLCB` is a
fixed-bandwidth `DF-LCB` at level `1 - α`. -/
theorem thm_lcb_bandwidth_adaptive {d n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : IsKernel d ψ) {h α : ℝ} (hh : 0 < h)
    (hα0 : 0 < α) (hα1 : α < 1) :
    IsDFLCB (n := n) (m := m) (fun P Q ↦ blurredTvDist P Q ψ h) α
      (fun z ↦ adaptiveLCB ψ h α z.1.1 z.1.2) := by
  refine (isDFLCB_iff _ _ _).2 fun P Q _ _ ↦ ?_
  have heq : {z : ((Fin n → Euc d) × (Fin m → Euc d)) × I |
      adaptiveLCB ψ h α z.1.1 z.1.2 ≤ blurredTvDist P Q ψ h} =
      {z : ((Fin n → Euc d) × (Fin m → Euc d)) × I |
        adaptiveLCBRaw ψ h α z.1.1 z.1.2 ≤ blurredTvDist P Q ψ h} := by
    ext z
    simp only [Set.mem_ofPred_eq, adaptiveLCB_def, max_le_iff, and_iff_left_iff_imp]
    intro _; exact blurredTvDist_nonneg
  rw [heq]
  exact (isDFLCB_iff _ _ _).1 (thm_lcb_bandwidth_adaptive_raw hn hm hψ hh hα0 hα1) P Q

/-- **Theorem (`thm:ucb_bandwidth_adaptive`, combined)**: `adaptiveUCB` is a `DF-UCB` and
`adaptiveLCBRaw` / `adaptiveLCB` are `DF-LCB`s for `blurredTvDist` at level `1 - α`. -/
theorem thm_bandwidth_adaptive {d n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : IsKernel d ψ) {h α : ℝ} (hh : 0 < h)
    (hα0 : 0 < α) (hα1 : α < 1) :
    IsDFUCB (n := n) (m := m) (fun P Q ↦ blurredTvDist P Q ψ h) α
        (fun z ↦ adaptiveUCB ψ h α z.1.1 z.1.2) ∧
      IsDFLCB (n := n) (m := m) (fun P Q ↦ blurredTvDist P Q ψ h) α
        (fun z ↦ adaptiveLCBRaw ψ h α z.1.1 z.1.2) ∧
      IsDFLCB (n := n) (m := m) (fun P Q ↦ blurredTvDist P Q ψ h) α
        (fun z ↦ adaptiveLCB ψ h α z.1.1 z.1.2) :=
  ⟨thm_ucb_bandwidth_adaptive hn hm hψ hh hα0 hα1,
   thm_lcb_bandwidth_adaptive_raw hn hm hψ hh hα0 hα1,
   thm_lcb_bandwidth_adaptive hn hm hψ hh hα0 hα1⟩

end AdaptiveBounds

/-! ### 4. Combined Monte Carlo, Adaptive, and Uniform UCB (`thm:UCB_and_LCB_monotonized_TV`) -/

section MonotonizedAdaptiveMC

private lemma mcEstEmp_nonneg_of_pos {d n m B : ℕ} {ψ : Euc d → ℝ} (hψ : IsKernel d ψ)
    {h : ℝ} (hh : 0 < h) (x : Fin n → Euc d) (y : Fin m → Euc d) (u : McBlockU n m B d) :
    0 ≤ mcEstEmp ψ h x y u := by
  rw [mcEstEmp_def]
  exact (mcPairDist_bounds (empMeasure x) (empMeasure y) hψ hh _ _).1

private lemma mcEstEmp_le_mcMonotonizedUp {d n m B : ℕ} {ψ : Euc d → ℝ} (hψ : IsKernel d ψ)
    {h h1 : ℝ} (hh : 0 < h) (hh1 : h ≤ h1) (x : Fin n → Euc d) (y : Fin m → Euc d)
    (u : McBlockU n m B d) :
    mcEstEmp ψ h1 x y u ≤ mcMonotonizedUp ψ h x y u := by
  rw [mcMonotonizedUp_def]
  refine le_csSup ⟨1, ?_⟩ ⟨h1, hh1, rfl⟩
  rintro _ ⟨h2, hh2, rfl⟩
  rw [mcEstEmp_def]
  exact (mcPairDist_bounds (empMeasure x) (empMeasure y) hψ (hh.trans_le hh2) _ _).2

/-- **Theorem (`thm:UCB_and_LCB_monotonized_TV`)**: `monotonizedAdaptiveUCB` is a Monte Carlo,
bandwidth-adaptive `DF-UCB` uniformly valid over all `h ∈ (0, ∞)` at level `1 - α`. -/
theorem thm_UCB_and_LCB_monotonized_TV {d n m B : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hB : 1 ≤ B)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : IsKernel d ψ) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    IsUniformDFUCB (n := n) (m := m) (fun h P Q ↦ blurredTvDist P Q ψ h) (Ioi 0) α
      (fun h z ↦ monotonizedAdaptiveUCB (B := B) hn hm hψ h α z) := by
  refine (isUniformDFUCB_iff _ _ _ _).2 fun P Q _ _ ↦ ?_
  let M : ℕ := min n m
  have hM_cast : (M : ℝ) = min (n : ℝ) (m : ℝ) := Nat.cast_min n m
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.2 (le_min hn hm)
  have hM_ge1 : (1 : ℝ) ≤ M := Nat.one_le_cast.2 (le_min hn hm)
  let α' : ℝ := α / (2 * (M : ℝ))
  have hα'_pos : 0 < α' := div_pos hα0 (by positivity)
  have hα'_lt : α' < 1 := (div_le_self hα0.le (by linarith)).trans_lt hα1
  refine uniform_ucb_grid_reduction hn hm P Q hψ hα0 _ (fun h hh z ↦ ?_) (fun h' hh' ↦ ?_)
  · have hmc_nn : 0 ≤ mcMonotonizedUp ψ h z.1.1 z.1.2 (mcSeedDecode n m B hn hm hψ z.2).1 :=
      (mcEstEmp_nonneg_of_pos hψ hh z.1.1 z.1.2 _).trans
        (mcEstEmp_le_mcMonotonizedUp hψ hh le_rfl z.1.1 z.1.2 _)
    rw [monotonizedAdaptiveUCB_def]
    dsimp only
    have hr1 : 0 ≤ r1Const α' := r1Const_nonneg α'
    have had : 0 ≤ adaptiveConst α' := adaptiveConst_nonneg α'
    have hmc_eps : 0 ≤ mcEpsTerm B α' := mcEpsTerm_nonneg B α'
    have hsqrt_nn : 0 ≤ √(monotonizedEmpSigma ψ h z.1.1 z.1.2) := Real.sqrt_nonneg _
    have hterm1 : 0 ≤ √(monotonizedEmpSigma ψ h z.1.1 z.1.2) * r1Const α' :=
      mul_nonneg hsqrt_nn hr1
    have hterm2 : 0 ≤ (M : ℝ)⁻¹ * adaptiveConst α' :=
      mul_nonneg (inv_nonneg.2 hM_pos.le) had
    rw [← hM_cast]
    change ((M : ℝ))⁻¹ ≤ _
    linarith
  · let C1 : Set (((Fin n → Euc d) × (Fin m → Euc d)) × I) :=
      {z | blurredTvDist P Q ψ h' ≤ adaptiveUCB ψ h' α' z.1.1 z.1.2}
    let C2 : Set (((Fin n → Euc d) × (Fin m → Euc d)) × I) :=
      {z | blurredTvDist (empMeasure z.1.1) (empMeasure z.1.2) ψ h' ≤
        mcEstEmp ψ h' z.1.1 z.1.2 (mcSeedDecode n m B hn hm hψ z.2).1 + mcEpsTerm B α'}
    have hC1_eq : C1 = {z | blurredTvDist P Q ψ h' ≤
        blurredTvDist (empMeasure z.1.1) (empMeasure z.1.2) ψ h' +
          √(empSigma ψ h' z.1.1 z.1.2) * r1Const α' + (min n m : ℝ)⁻¹ * adaptiveConst α'} := by
      ext z; simp only [C1, adaptiveUCB_def, Set.mem_ofPred_eq]
    have hC1_meas : MeasurableSet C1 := by
      rw [hC1_eq]
      exact measurableSet_le measurable_const
        ((((measurable_blurredTvDist_emp hn hm hψ hh').comp measurable_fst).add
          (((measurable_empSigma hψ h').sqrt.comp measurable_fst).mul measurable_const)).add
          measurable_const)
    have hmc_meas : Measurable fun z : ((Fin n → Euc d) × (Fin m → Euc d)) × I ↦
        mcEstEmp ψ h' z.1.1 z.1.2 (mcSeedDecode n m B hn hm hψ z.2).1 :=
      (measurable_mcEstEmp_pair hψ hh').comp
        (measurable_fst.prodMk (measurable_fst.comp
          ((measurable_mcSeedDecode n m B hn hm hψ).comp measurable_snd)))
    have hC2_meas : MeasurableSet C2 := measurableSet_le
      ((measurable_blurredTvDist_emp hn hm hψ hh').comp measurable_fst)
      (hmc_meas.add measurable_const)
    have hC1_ge : 1 - α' ≤ (randomizedSampleLaw n m P Q).real C1 :=
      (isDFUCB_iff _ _ _).1
        (thm_ucb_bandwidth_adaptive hn hm hψ hh' hα'_pos hα'_lt) P Q
    have hC2_ge : 1 - α' ≤ (randomizedSampleLaw n m P Q).real C2 :=
      randomizedSampleLaw_mcEstEmp_upper_tail hn hm hB P Q hψ hh' hα'_pos hα'_lt
    have hcompl_le : (randomizedSampleLaw n m P Q).real (C1 ∩ C2)ᶜ ≤ α / (M : ℝ) := by
      rw [Set.compl_inter]
      calc (randomizedSampleLaw n m P Q).real (C1ᶜ ∪ C2ᶜ)
          ≤ (randomizedSampleLaw n m P Q).real C1ᶜ +
              (randomizedSampleLaw n m P Q).real C2ᶜ := measureReal_union_le _ _
        _ = (1 - (randomizedSampleLaw n m P Q).real C1) +
              (1 - (randomizedSampleLaw n m P Q).real C2) := by
            rw [measureReal_compl hC1_meas, measureReal_compl hC2_meas, probReal_univ]
        _ ≤ α' + α' := add_le_add (by linarith) (by linarith)
        _ = α / (M : ℝ) := by dsimp only [α']; ring
    have hE_ge : 1 - α / (M : ℝ) ≤ (randomizedSampleLaw n m P Q).real (C1 ∩ C2) := by
      rw [measureReal_compl (hC1_meas.inter hC2_meas), probReal_univ] at hcompl_le
      linarith
    refine ⟨C1 ∩ C2, hC1_meas.inter hC2_meas, hE_ge, fun z ⟨hz1, hz2⟩ h hh ↦ ?_⟩
    simp only [C1, C2, adaptiveUCB_def, Set.mem_ofPred_eq] at hz1 hz2
    have hmc_le := mcEstEmp_le_mcMonotonizedUp hψ hh.1 hh.2 z.1.1 z.1.2
      (mcSeedDecode n m B hn hm hψ z.2).1
    have hsig_le : √(empSigma ψ h' z.1.1 z.1.2) ≤ √(monotonizedEmpSigma ψ h z.1.1 z.1.2) :=
      Real.sqrt_le_sqrt (empSigma_le_monotonizedEmpSigma hψ hh.2 z.1.1 z.1.2)
    have hsig_mul := mul_le_mul_of_nonneg_right hsig_le (r1Const_nonneg α')
    rw [← hM_cast] at hz1
    rw [monotonizedAdaptiveUCB_def]
    dsimp only
    rw [← hM_cast]
    have hα'_eq : α / (2 * (M : ℝ)) = α' := rfl
    rw [hα'_eq]
    change blurredTvDist P Q ψ h' + (M : ℝ)⁻¹ ≤ _
    linarith

end MonotonizedAdaptiveMC

end Papers.arxiv_2602_05862
