module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Itai Benjamini, Eric Shellef, "The Pile
   Process on a Cycle", arXiv:2606.08581, https://arxiv.org/abs/2606.08581v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2606_08581/README.md.
-/

public import PaperLib.Probability.CoveringHittingTimes.MeanHitting
public import Papers.arxiv_2606_08581.HighDrift
public import Papers.arxiv_2606_08581.OneHoleWalk

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cubic Upper Bound on the Stabilization Time

Formalizes Theorem `\label{thm:upper}` (`Pile2.tex`, lines 450–491)
under standard Lean axioms:

* `totalLyapunov`: the composite `ℝ≥0∞`-valued superharmonic Lyapunov function combining the
  multi-hole potential `n^2 + 6 (81 n^3 - G(η))` (`M_0(η) ≥ 2`) and the single-hole cycle-distance
  Lyapunov function `oneHoleLyapunov n η` (`M_0(η) = 1`), vanishing on invalid states and at
  `uniformOne n`.
* `totalLyapunov_superharmonic`: proves `1 + ∫⁻ η', totalLyapunov n η' ∂(cyclePileKernel n η) ≤
  totalLyapunov n η` outside `{η | ¬ IsValidPileState n η ∨ η = uniformOne n}` by combining the
  multi-hole Drift Lemma (`integral_potentialG_step_sub_ge`) with the single-hole birth-death
  drift estimate (`oneHole_lintegral_step_le`).
* `stabilizationTime_lintegral_le` and `cubic_upper_bound`: applies the minimal superharmonic
  hitting-time bound (`ProbabilityTheory.Kernel.meanSetHittingTime_le_of_superharmonic`) and
  almost-sure path validity (`ae_isValidCyclePath_markovChainLaw`) to obtain
  `𝔼_o[τ_n] ≤ 1255 n^3` for all `n` and starting vertices `o : Fin n`.

## Main declarations

* `Papers.arxiv_2606_08581.totalLyapunov`: composite `ℝ≥0∞`-valued Lyapunov potential.
* `Papers.arxiv_2606_08581.totalLyapunov_def`,
  `Papers.arxiv_2606_08581.totalLyapunov_uniformOne`,
  `Papers.arxiv_2606_08581.totalLyapunov_of_not_isValidPileState`: evaluation and boundary
  identities for `totalLyapunov`.
* `Papers.arxiv_2606_08581.totalLyapunov_superharmonic`: one-step superharmonic inequality for
  `totalLyapunov`.
* `Papers.arxiv_2606_08581.stabilizationTime_lintegral_le`: `ℝ≥0∞`-valued `1255 n^3` upper
  bound on `𝔼_o[τ_n]`.
* `Papers.arxiv_2606_08581.cubic_upper_bound`: Theorem `\label{thm:upper}` (`∃ C > 0`,
  `𝔼_o[τ_n] ≤ C n^3`).

## Source correspondence

* `\label{thm:upper}` (`Pile2.tex`, lines 450–491,
  `arXiv:2606.08581`): cubic upper bound `𝔼_o τ_n ≤ C n^3` via optional stopping on the
  submartingale `G(t ∧ σ) - γ (t ∧ σ)` up to `σ = inf {t : M_0(t) ≤ 1}` followed by the `O(n^2)`
  single-hole birth-death absorption bound.

## Formalization Notes

None.
-/

public section

open Finset MeasureTheory ProbabilityTheory SimpleGraph TauCeti.Probability
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2606_08581

section CompositeLyapunov

/-- Composite `ℝ≥0∞`-valued Lyapunov function combining the multi-hole potential
`n^2 + 6 (81 n^3 - G(η))` (`M_0(η) ≥ 2`) and the single-hole cycle-distance Lyapunov function
`oneHoleLyapunov n η` (`M_0(η) = 1`), vanishing on invalid states and at `uniformOne n`. -/
noncomputable def totalLyapunov (n : ℕ) (η : Fin n → ℕ) : ℝ≥0∞ :=
  let _ := Classical.propDecidable
  if ¬ IsValidPileState n η ∨ η = uniformOne n then 0
  else if holeCount η = 1 then ENNReal.ofReal (oneHoleLyapunov n η)
  else ENNReal.ofReal ((n : ℝ) ^ 2 + 6 * (81 * (n : ℝ) ^ 3 - potentialG n η))

/-- Definitional unfolding of `totalLyapunov`. -/
theorem totalLyapunov_def (n : ℕ) (η : Fin n → ℕ) :
    totalLyapunov n η =
      let _ := Classical.propDecidable
      if ¬ IsValidPileState n η ∨ η = uniformOne n then 0
      else if holeCount η = 1 then ENNReal.ofReal (oneHoleLyapunov n η)
      else ENNReal.ofReal ((n : ℝ) ^ 2 + 6 * (81 * (n : ℝ) ^ 3 - potentialG n η)) := by
  dsimp only [totalLyapunov]

/-- `totalLyapunov n` vanishes at the absorbing state `uniformOne n`. -/
@[simp]
theorem totalLyapunov_uniformOne (n : ℕ) :
    totalLyapunov n (uniformOne n) = 0 := by
  have hcond : ¬ IsValidPileState n (uniformOne n) ∨ uniformOne n = uniformOne n := Or.inr rfl
  rw [totalLyapunov_def]
  split_ifs
  rfl

/-- `totalLyapunov n` vanishes outside `IsValidPileState n`. -/
theorem totalLyapunov_of_not_isValidPileState {n : ℕ} {η : Fin n → ℕ}
    (h : ¬ IsValidPileState n η) :
    totalLyapunov n η = 0 := by
  have hcond : ¬ IsValidPileState n η ∨ η = uniformOne n := Or.inl h
  rw [totalLyapunov_def]
  split_ifs
  rfl

private lemma totalLyapunov_eq_oneHole {n : ℕ} {η : Fin n → ℕ}
    (hvalid : IsValidPileState n η) (hne : η ≠ uniformOne n) (hhole : holeCount η = 1) :
    totalLyapunov n η = ENNReal.ofReal (oneHoleLyapunov n η) := by
  have hnot : ¬ (¬ IsValidPileState n η ∨ η = uniformOne n) :=
    not_or.mpr ⟨not_not.mpr hvalid, hne⟩
  rw [totalLyapunov_def]
  split_ifs
  rfl

private lemma totalLyapunov_eq_multiHole {n : ℕ} {η : Fin n → ℕ}
    (hvalid : IsValidPileState n η) (hne : η ≠ uniformOne n) (hhole : holeCount η ≠ 1) :
    totalLyapunov n η =
      ENNReal.ofReal ((n : ℝ) ^ 2 + 6 * (81 * (n : ℝ) ^ 3 - potentialG n η)) := by
  have hnot : ¬ (¬ IsValidPileState n η ∨ η = uniformOne n) :=
    not_or.mpr ⟨not_not.mpr hvalid, hne⟩
  rw [totalLyapunov_def]
  split_ifs
  rfl

private lemma totalLyapunov_le_oneHole_of_holeCount_le_one {n : ℕ} {η : Fin n → ℕ}
    (hhole : holeCount η ≤ 1) :
    totalLyapunov n η ≤ ENNReal.ofReal (oneHoleLyapunov n η) := by
  rw [totalLyapunov_def]
  split_ifs with h1 h2
  · exact bot_le
  · exact le_rfl
  · exfalso
    push Not at h1
    have hmass : totalParticles η = n := ((isValidPileState_def n η).mp h1.1).1
    have h0 : holeCount η ≠ 0 := (holeCount_eq_zero_iff hmass).not.mpr h1.2
    omega

private lemma totalLyapunov_le_multiHole_of_isValidPileState {n : ℕ} {η : Fin n → ℕ}
    (hvalid : IsValidPileState n η) :
    totalLyapunov n η ≤
      ENNReal.ofReal ((n : ℝ) ^ 2 + 6 * (81 * (n : ℝ) ^ 3 - potentialG n η)) := by
  rw [totalLyapunov_def]
  split_ifs with h1 h2
  · exact bot_le
  · refine ENNReal.ofReal_le_ofReal ?_
    have hsq := oneHoleLyapunov_le_sq n η
    have hG := potentialG_le_of_isValidPileState hvalid
    linarith
  · exact le_rfl

private lemma totalLyapunov_initialPile_le {n : ℕ} (o : Fin n) :
    totalLyapunov n (initialPile o) ≤ ENNReal.ofReal (1255 * (n : ℝ) ^ 3) := by
  have hn_pos : 0 < n := Nat.zero_lt_of_lt o.isLt
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
  have hn_sq_le_cube : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 := by nlinarith
  rw [totalLyapunov_def]
  split_ifs with h1 h2
  · exact bot_le
  · refine ENNReal.ofReal_le_ofReal ?_
    have hsq := oneHoleLyapunov_le_sq n (initialPile o)
    have hn_cube_nn : (0 : ℝ) ≤ (n : ℝ) ^ 3 := by positivity
    linarith
  · refine ENNReal.ofReal_le_ofReal ?_
    have hG := potentialG_ge (initialPile o)
    linarith

end CompositeLyapunov

section SupportAndIntegrability

private lemma isValidPileState_of_isValidCycleStep {n : ℕ} {η η' : Fin n → ℕ}
    (hvalid : IsValidPileState n η) (hstep : IsValidCycleStep n η η') :
    IsValidPileState n η' := by
  rcases hstep with rfl | ⟨_, hx, _, hy, rfl⟩
  · exact hvalid
  · exact isValidPileState_step hvalid hx hy

private lemma ae_isValidCycleStep_cyclePileKernel (n : ℕ) (η : Fin n → ℕ) :
    ∀ᵐ η' ∂(cyclePileKernel n η), IsValidCycleStep n η η' := by
  rw [ae_iff, cyclePileKernel_def, pileKernel_def, Kernel.ofPMF_apply,
    PMF.toMeasure_apply_eq_zero_iff _ ((Set.to_countable _).measurableSet), Set.disjoint_left]
  intro η' hsupp hη'
  change ¬ IsValidCycleStep n η η' at hη'
  rw [isValidCycleStep_def] at hη'
  push Not at hη'
  by_cases hne : (freeVertices (SimpleGraph.cycleGraph n) η).Nonempty
  · rw [PMF.mem_support_iff, pilePMF_apply] at hsupp
    apply hsupp
    suffices h0 : pileStepWeight (SimpleGraph.cycleGraph n) η η' = 0 by simp [h0]
    rw [pileStepWeight_def, ite_eq_left_iff.mpr fun h ↦ False.elim (h hne)]
    refine Finset.sum_eq_zero fun x hx ↦ Finset.sum_eq_zero fun y hy ↦ ?_
    exact ite_eq_right_iff.mpr fun hstep ↦ False.elim (hη'.2 x hx y hy hstep.symm)
  · rw [pilePMF_eq_pure_of_not_nonempty (SimpleGraph.cycleGraph n) hne, PMF.support_pure,
      Set.mem_singleton_iff] at hsupp
    exact hη'.1 hsupp

private lemma holeCount_le_one_of_holeCount_eq_one_of_step {n : ℕ} {η η' : Fin n → ℕ}
    (hvalid : IsValidPileState n η) (hhole : holeCount η = 1)
    (hstep : IsValidCycleStep n η η') :
    holeCount η' ≤ 1 := by
  rcases hstep with rfl | ⟨x, hx, y, hy, rfl⟩
  · omega
  · have hmass : totalParticles η = n := ((isValidPileState_def n η).mp hvalid).1
    obtain ⟨u, v, huv, hu0, hv2, hrest⟩ :=
      exists_unique_hole_and_two_of_holeCount_eq_one hmass hhole
    have hpos_of_ne_u : ∀ w : Fin n, w ≠ u → 1 ≤ η w := by
      intro w hwu
      by_cases hwv : w = v
      · rw [hwv, hv2]; omega
      · rw [hrest w hwu hwv]
    obtain ⟨hzlt, hxy⟩ := lt_of_mem_minNeighbors (SimpleGraph.cycleGraph n) hx hy
    have hxpos : 0 < η x := pos_of_mem_freeVertices (SimpleGraph.cycleGraph n) hx
    rcases Nat.eq_or_lt_of_le hxpos with hx1 | hx2
    · have hy0 : η y = 0 := by omega
      have hyu : y = u := by
        by_contra hyu
        have := hpos_of_ne_u y hyu
        omega
      have hsub : (Finset.univ.filter fun w : Fin n ↦ stepConfig η x y w = 0) ⊆ {x} := by
        intro w hw
        have hw0 : stepConfig η x y w = 0 := (Finset.mem_filter.mp hw).2
        rw [Finset.mem_singleton]
        by_contra hwx
        by_cases hwy : w = y
        · rw [hwy, stepConfig_apply_right_of_ne hxy] at hw0
          omega
        · rw [stepConfig_apply_of_ne hwx hwy] at hw0
          have hwu : w ≠ u := hyu ▸ hwy
          have := hpos_of_ne_u w hwu
          omega
      rw [holeCount_def]
      exact (Finset.card_le_card hsub).trans (by simp)
    · have hsub : (Finset.univ.filter fun w : Fin n ↦ stepConfig η x y w = 0) ⊆ {u} := by
        intro w hw
        have hw0 : stepConfig η x y w = 0 := (Finset.mem_filter.mp hw).2
        rw [Finset.mem_singleton]
        by_contra hwu
        by_cases hwx : w = x
        · rw [hwx, stepConfig_apply_left hxy] at hw0
          omega
        · by_cases hwy : w = y
          · rw [hwy, stepConfig_apply_right_of_ne hxy] at hw0
            omega
          · rw [stepConfig_apply_of_ne hwx hwy] at hw0
            have := hpos_of_ne_u w hwu
            omega
      rw [holeCount_def]
      exact (Finset.card_le_card hsub).trans (by simp)

private lemma integrableOn_finset_of_finite {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsFiniteMeasure μ]
    (S : Finset α) (f : α → ℝ) :
    IntegrableOn f (S : Set α) μ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x s _ ih =>
    rw [Finset.coe_insert, Set.insert_eq]
    exact IntegrableOn.union integrableOn_singleton ih

private lemma integrable_cyclePileKernel_fn (n : ℕ) (η : Fin n → ℕ)
    (f : (Fin n → ℕ) → ℝ) :
    Integrable f (cyclePileKernel n η) := by
  let Gc := SimpleGraph.cycleGraph n
  let S : Finset (Fin n → ℕ) := (pileStepWeight_support_finite Gc η).toFinset
  have hsupp : ∀ η' ∉ S, pilePMF Gc η η' = 0 := by
    intro η' hnot
    have hw : pileStepWeight Gc η η' = 0 := by
      by_contra hne
      exact hnot ((pileStepWeight_support_finite Gc η).mem_toFinset.mpr hne)
    simp [pilePMF_apply, hw]
  rw [cyclePileKernel_def, pileKernel_def, Kernel.ofPMF_apply]
  have hzero : (pilePMF Gc η).toMeasure (S : Set (Fin n → ℕ))ᶜ = 0 := by
    rw [PMF.toMeasure_apply_eq_zero_iff _ (S.measurableSet.compl), Set.disjoint_left]
    intro a ha hmem
    rw [PMF.mem_support_iff] at ha
    exact ha (hsupp a (Finset.mem_coe.not.mp hmem))
  have hae : (S : Set (Fin n → ℕ)) =ᵐ[(pilePMF Gc η).toMeasure] Set.univ :=
    ae_eq_univ.mpr hzero
  rw [← integrableOn_univ]
  exact (integrableOn_congr_set_ae hae).mp
    (integrableOn_finset_of_finite (pilePMF Gc η).toMeasure S f)

end SupportAndIntegrability

section SuperharmonicAndUpperBound

/-- Target set `{η | ¬ IsValidPileState n η ∨ η = uniformOne n}` for the superharmonic bound. -/
private def targetSet (n : ℕ) : Set (Fin n → ℕ) :=
  {η | ¬ IsValidPileState n η ∨ η = uniformOne n}

/-- First-step superharmonic inequality for `totalLyapunov n` outside the target set
`{η | ¬ IsValidPileState n η ∨ η = uniformOne n}` (`\label{thm:upper}`, lines 458–491). -/
theorem totalLyapunov_superharmonic (n : ℕ) {η : Fin n → ℕ}
    (hη : η ∉ ({η' | ¬ IsValidPileState n η' ∨ η' = uniformOne n} : Set (Fin n → ℕ))) :
    1 + ∫⁻ η', totalLyapunov n η' ∂(cyclePileKernel n η) ≤ totalLyapunov n η := by
  simp only [Set.mem_ofPred_eq, not_or, not_not] at hη
  obtain ⟨hvalid, hne_unif⟩ := hη
  have hmass : totalParticles η = n := ((isValidPileState_def n η).mp hvalid).1
  have hhole_ne0 : holeCount η ≠ 0 := (holeCount_eq_zero_iff hmass).not.mpr hne_unif
  rcases Nat.eq_or_lt_of_le (Nat.pos_of_ne_zero hhole_ne0) with hhole1 | hhole_gt1
  · -- Case 1: `holeCount η = 1` (single-hole birth-death regime)
    have hae_le :
        (fun η' ↦ totalLyapunov n η') ≤ᵐ[cyclePileKernel n η]
          fun η' ↦ ENNReal.ofReal (oneHoleLyapunov n η') := by
      filter_upwards [ae_isValidCycleStep_cyclePileKernel n η] with η' hstep
      exact totalLyapunov_le_oneHole_of_holeCount_le_one
        (holeCount_le_one_of_holeCount_eq_one_of_step hvalid hhole1.symm hstep)
    calc 1 + ∫⁻ η', totalLyapunov n η' ∂(cyclePileKernel n η)
        ≤ 1 + ∫⁻ η', ENNReal.ofReal (oneHoleLyapunov n η') ∂(cyclePileKernel n η) :=
          add_le_add_right (lintegral_mono_ae hae_le) 1
      _ ≤ ENNReal.ofReal (oneHoleLyapunov n η) :=
          oneHole_lintegral_step_le hvalid hhole1.symm
      _ = totalLyapunov n η :=
          (totalLyapunov_eq_oneHole hvalid hne_unif hhole1.symm).symm
  · -- Case 2: `1 < holeCount η` (multi-hole Drift Lemma regime)
    let f : (Fin n → ℕ) → ℝ :=
      fun η' ↦ (n : ℝ) ^ 2 + 6 * (81 * (n : ℝ) ^ 3 - potentialG n η')
    have hae_le :
        (fun η' ↦ totalLyapunov n η') ≤ᵐ[cyclePileKernel n η]
          fun η' ↦ ENNReal.ofReal (f η') := by
      filter_upwards [ae_isValidCycleStep_cyclePileKernel n η] with η' hstep
      exact totalLyapunov_le_multiHole_of_isValidPileState
        (isValidPileState_of_isValidCycleStep hvalid hstep)
    have hae_nn : 0 ≤ᵐ[cyclePileKernel n η] f := by
      filter_upwards [ae_isValidCycleStep_cyclePileKernel n η] with η' hstep
      have hvalid' := isValidPileState_of_isValidCycleStep hvalid hstep
      have hG := potentialG_le_of_isValidPileState hvalid'
      have hn_nn : (0 : ℝ) ≤ (n : ℝ) ^ 2 := sq_nonneg _
      change 0 ≤ f η'
      dsimp only [f]
      linarith
    have hint_f : Integrable f (cyclePileKernel n η) :=
      integrable_cyclePileKernel_fn n η f
    have hint_G : Integrable (potentialG n) (cyclePileKernel n η) :=
      integrable_cyclePileKernel_fn n η (potentialG n)
    have hint_f_eq :
        ∫ η', f η' ∂(cyclePileKernel n η) =
          (n : ℝ) ^ 2 + 6 * (81 * (n : ℝ) ^ 3 - ∫ η', potentialG n η' ∂(cyclePileKernel n η)) := by
      let c : ℝ := (n : ℝ) ^ 2 + 6 * (81 * (n : ℝ) ^ 3)
      have hc : (fun η' : Fin n → ℕ ↦ f η') =
          fun η' ↦ c - 6 * potentialG n η' := by
        ext η'
        dsimp only [f, c]
        ring
      change ∫ η', f η' ∂(cyclePileKernel n η) = _
      rw [hc, integral_sub (integrable_const c) (hint_G.const_mul 6),
        integral_const, probReal_univ, one_smul, integral_const_mul]
      dsimp only [c]
      ring
    have hdrift := integral_potentialG_step_sub_ge hvalid hhole_gt1
    have hstep_real : 1 + ∫ η', f η' ∂(cyclePileKernel n η) ≤ f η := by
      rw [hint_f_eq]
      dsimp only [f]
      linarith
    have hint_f_nn : 0 ≤ ∫ η', f η' ∂(cyclePileKernel n η) :=
      integral_nonneg_of_ae hae_nn
    calc 1 + ∫⁻ η', totalLyapunov n η' ∂(cyclePileKernel n η)
        ≤ 1 + ∫⁻ η', ENNReal.ofReal (f η') ∂(cyclePileKernel n η) :=
          add_le_add_right (lintegral_mono_ae hae_le) 1
      _ = 1 + ENNReal.ofReal (∫ η', f η' ∂(cyclePileKernel n η)) := by
          rw [← ofReal_integral_eq_lintegral_ofReal hint_f hae_nn]
      _ = ENNReal.ofReal (1 + ∫ η', f η' ∂(cyclePileKernel n η)) := by
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hint_f_nn]
      _ ≤ ENNReal.ofReal (f η) := ENNReal.ofReal_le_ofReal hstep_real
      _ = totalLyapunov n η :=
          (totalLyapunov_eq_multiHole hvalid hne_unif (by omega)).symm

private lemma isValidPileState_forall_of_validPath {n : ℕ} {o : Fin n} {ω : ℕ → Fin n → ℕ}
    (h0 : ω 0 = initialPile o) (hstep : ∀ t, IsValidCycleStep n (ω t) (ω (t + 1))) (t : ℕ) :
    IsValidPileState n (ω t) := by
  induction t with
  | zero =>
    rw [h0]
    exact isValidPileState_initialPile o
  | succ t ih =>
    exact isValidPileState_of_isValidCycleStep ih (hstep t)

private lemma hittingAfter_targetSet_eq_stabilizationTime {n : ℕ} {ω : ℕ → Fin n → ℕ}
    (hvalid : ∀ t, IsValidPileState n (ω t)) :
    hittingAfter (fun t ω ↦ ω t) (targetSet n) 0 ω = stabilizationTime n ω := by
  rw [stabilizationTime_def]
  apply WithTop.eq_of_forall_le_coe_iff
  intro m
  rw [hittingAfter_le_iff (i := m), hittingAfter_le_iff (i := m)]
  refine ⟨?_, ?_⟩
  · rintro ⟨j, hj, hjA⟩
    rcases hjA with hinv | hunif
    · exact False.elim (hinv (hvalid j))
    · exact ⟨j, hj, hunif⟩
  · rintro ⟨j, hj, hunif⟩
    exact ⟨j, hj, Or.inr hunif⟩

/-- `ℝ≥0∞`-valued cubic upper bound on the expected stabilization time `𝔼_o[τ_n]` for the pile
process on `C_n` started from `initialPile o = n δ_o` (`\label{thm:upper}`, lines 450–491). -/
theorem stabilizationTime_lintegral_le (n : ℕ) (o : Fin n) :
    ∫⁻ ω, ENat.toENNReal (stabilizationTime n ω)
      ∂markovChainLaw (Measure.dirac (initialPile o)) (cyclePileKernel n) ≤
      ENNReal.ofReal (1255 * (n : ℝ) ^ 3) := by
  let μ := markovChainLaw (Measure.dirac (initialPile o)) (cyclePileKernel n)
  have hae_eq :
      (fun ω ↦ ENat.toENNReal (stabilizationTime n ω)) =ᵐ[μ]
        fun ω ↦ ENat.toENNReal (hittingAfter (fun t ω ↦ ω t) (targetSet n) 0 ω) := by
    filter_upwards [ae_isValidCyclePath_markovChainLaw o] with ω ⟨h0, hstep⟩
    exact congrArg ENat.toENNReal
      (hittingAfter_targetSet_eq_stabilizationTime
        (isValidPileState_forall_of_validPath h0 hstep)).symm
  have hsuper :
      (cyclePileKernel n).meanSetHittingTime (targetSet n) (initialPile o) ≤
        totalLyapunov n (initialPile o) :=
    (cyclePileKernel n).meanSetHittingTime_le_of_superharmonic
      (Set.to_countable _).measurableSet (measurable_of_countable _)
      (fun η hη ↦ totalLyapunov_superharmonic n hη) (initialPile o)
  calc ∫⁻ ω, ENat.toENNReal (stabilizationTime n ω) ∂μ
      = ∫⁻ ω, ENat.toENNReal (hittingAfter (fun t ω ↦ ω t) (targetSet n) 0 ω) ∂μ :=
        lintegral_congr_ae hae_eq
    _ = (cyclePileKernel n).meanSetHittingTime (targetSet n) (initialPile o) :=
        ((cyclePileKernel n).meanSetHittingTime_def (targetSet n) (initialPile o)).symm
    _ ≤ totalLyapunov n (initialPile o) := hsuper
    _ ≤ ENNReal.ofReal (1255 * (n : ℝ) ^ 3) := totalLyapunov_initialPile_le o

private lemma measurable_stabilizationTime_ennreal (n : ℕ) :
    Measurable fun ω : ℕ → Fin n → ℕ ↦ ENat.toENNReal (stabilizationTime n ω) :=
  (measurable_of_countable (fun t : WithTop ℕ ↦ ENat.toENNReal t)).comp
    (Filtration.adapted_piLE.isStoppingTime_hittingAfter (n := 0)
      (measurableSet_singleton (uniformOne n))).measurable'

/-- Almost-sure finiteness `τ_n < ∞` under the cycle pile chain started from `initialPile o`. -/
theorem stabilizationTime_ae_lt_top (n : ℕ) (o : Fin n) :
    ∀ᵐ ω ∂markovChainLaw (Measure.dirac (initialPile o)) (cyclePileKernel n),
      stabilizationTime n ω < ⊤ := by
  have hlint_lt_top :
      ∫⁻ ω, ENat.toENNReal (stabilizationTime n ω)
        ∂markovChainLaw (Measure.dirac (initialPile o)) (cyclePileKernel n) < ⊤ :=
    lt_of_le_of_lt (stabilizationTime_lintegral_le n o) ENNReal.ofReal_lt_top
  filter_upwards [ae_lt_top (measurable_stabilizationTime_ennreal n) hlint_lt_top.ne] with ω hω
  exact ENat.toENNReal_lt_top.mp hω

private lemma integral_stabilizationTime_eq_toReal_lintegral (n : ℕ) (o : Fin n) :
    (∫ ω, (ENat.toENNReal (stabilizationTime n ω)).toReal
        ∂markovChainLaw (Measure.dirac (initialPile o)) (cyclePileKernel n)) =
      (∫⁻ ω, ENat.toENNReal (stabilizationTime n ω)
        ∂markovChainLaw (Measure.dirac (initialPile o)) (cyclePileKernel n)).toReal := by
  have hmeas := measurable_stabilizationTime_ennreal n
  have hae :
      ∀ᵐ ω ∂markovChainLaw (Measure.dirac (initialPile o)) (cyclePileKernel n),
        ENat.toENNReal (stabilizationTime n ω) < ∞ := by
    filter_upwards [stabilizationTime_ae_lt_top n o] with ω hω
    exact ENat.toENNReal_lt_top.mpr hω
  exact MeasureTheory.integral_toReal hmeas.aemeasurable hae

/-- **Theorem (`\label{thm:upper}`, cubic upper bound)**: there exists an absolute constant
`0 < C < ∞` (`C = 1255`) such that `𝔼_o[τ_n] ≤ C n^3` for the pile process on `C_n` started
from `n δ_o`. -/
theorem cubic_upper_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (o : Fin n),
      ∫ ω, (ENat.toENNReal (stabilizationTime n ω)).toReal
        ∂markovChainLaw (Measure.dirac (initialPile o)) (cyclePileKernel n) ≤ C * (n : ℝ) ^ 3 := by
  refine ⟨1255, by norm_num, fun n o ↦ ?_⟩
  rw [integral_stabilizationTime_eq_toReal_lintegral]
  have hconst_nn : 0 ≤ 1255 * (n : ℝ) ^ 3 := by positivity
  calc (∫⁻ ω, ENat.toENNReal (stabilizationTime n ω)
          ∂markovChainLaw (Measure.dirac (initialPile o)) (cyclePileKernel n)).toReal
      ≤ (ENNReal.ofReal (1255 * (n : ℝ) ^ 3)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top (stabilizationTime_lintegral_le n o)
    _ = 1255 * (n : ℝ) ^ 3 := ENNReal.toReal_ofReal hconst_nn

/-- Real-valued expected transportation lower bound (`\label{thm:lower}`, line 502):
`⌊n^2 / 4⌋ ≤ 𝔼_o[τ_n]` for all `n` and `o : Fin n`. -/
theorem transport_lower_bound_integral (n : ℕ) (o : Fin n) :
    ((n ^ 2 / 4 : ℕ) : ℝ) ≤
      ∫ ω, (ENat.toENNReal (stabilizationTime n ω)).toReal
        ∂markovChainLaw (Measure.dirac (initialPile o)) (cyclePileKernel n) := by
  rw [integral_stabilizationTime_eq_toReal_lintegral]
  have hlint_lt_top :
      ∫⁻ ω, ENat.toENNReal (stabilizationTime n ω)
        ∂markovChainLaw (Measure.dirac (initialPile o)) (cyclePileKernel n) < ⊤ :=
    lt_of_le_of_lt (stabilizationTime_lintegral_le n o) ENNReal.ofReal_lt_top
  have hcast : ((n ^ 2 / 4 : ℕ) : ℝ) = (((n ^ 2 / 4 : ℕ) : ℝ≥0∞)).toReal := by simp
  rw [hcast]
  exact ENNReal.toReal_mono hlint_lt_top.ne (transport_lower_bound_lintegral o)

/-- **Theorem (`\label{thm:lower}`, asymptotic form)**: `𝔼_o[τ_n] = Ω(n^2)` with explicit
universal constant `c = 2 / 9 > 0` for all `n ≥ 2` and `o : Fin n`. -/
theorem transport_lower_bound_omega :
    ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (o : Fin n), 2 ≤ n →
      c * (n : ℝ) ^ 2 ≤
        ∫ ω, (ENat.toENNReal (stabilizationTime n ω)).toReal
          ∂markovChainLaw (Measure.dirac (initialPile o)) (cyclePileKernel n) := by
  refine ⟨2 / 9, by norm_num, fun n o hn2 ↦ ?_⟩
  have hnat_bound : 2 * n ^ 2 ≤ 9 * (n ^ 2 / 4) := by
    rcases Nat.eq_or_lt_of_le hn2 with rfl | hn3
    · norm_num
    · rcases Nat.eq_or_lt_of_le hn3 with rfl | hn4
      · norm_num
      · rcases Nat.eq_or_lt_of_le hn4 with rfl | hn5
        · norm_num
        · rcases Nat.eq_or_lt_of_le hn5 with rfl | hn6
          · norm_num
          · have hsq : 36 ≤ n ^ 2 := by nlinarith
            omega
  have hreal_bound : (2 / 9 : ℝ) * (n : ℝ) ^ 2 ≤ ((n ^ 2 / 4 : ℕ) : ℝ) := by
    have hcast : ((2 * n ^ 2 : ℕ) : ℝ) ≤ ((9 * (n ^ 2 / 4) : ℕ) : ℝ) :=
      Nat.cast_le.mpr hnat_bound
    push_cast at hcast
    linarith
  exact hreal_bound.trans (transport_lower_bound_integral n o)

/-- Real-valued expectation specialization of the conditional cubic lower bound
(`Pile2.tex`, lines 536–550) for the cycle pile chain started from `initialPile o`:
if `ℙ_o(K_{T_2} ≥ a n) ≥ p` and `𝔼_o[τ_n - T_2 | ℱ_{T_2}] ≥ c K_{T_2}^3` a.s. on
`{K_{T_2} ≥ a n}`, then `𝔼_o[τ_n] ≥ c p a^3 n^3`. -/
theorem cycle_conditional_cubic_lower_bound (n : ℕ) (o : Fin n)
    {a p c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hprob : ENNReal.ofReal p ≤
      markovChainLaw (Measure.dirac (initialPile o)) (cyclePileKernel n)
        {ω | a * (n : ℝ) ≤ (holeCountAtMaxHeightTwo n ω : ℝ)})
    (hcond : ∀ᵐ ω ∂markovChainLaw (Measure.dirac (initialPile o)) (cyclePileKernel n),
      ω ∈ {ω | a * (n : ℝ) ≤ (holeCountAtMaxHeightTwo n ω : ℝ)} →
        c * (holeCountAtMaxHeightTwo n ω : ℝ) ^ 3 ≤
          condExp (isStoppingTime_maxHeightTwoTime n).measurableSpace
            (markovChainLaw (Measure.dirac (initialPile o)) (cyclePileKernel n))
            (fun ω' ↦ (ENat.toENNReal (stabilizationTime n ω') -
              ENat.toENNReal (maxHeightTwoTime n ω')).toReal) ω) :
    c * p * a ^ 3 * (n : ℝ) ^ 3 ≤
      ∫ ω, (ENat.toENNReal (stabilizationTime n ω)).toReal
        ∂markovChainLaw (Measure.dirac (initialPile o)) (cyclePileKernel n) := by
  rw [integral_stabilizationTime_eq_toReal_lintegral]
  have hlint_lt_top :
      ∫⁻ ω, ENat.toENNReal (stabilizationTime n ω)
        ∂markovChainLaw (Measure.dirac (initialPile o)) (cyclePileKernel n) < ⊤ :=
    lt_of_le_of_lt (stabilizationTime_lintegral_le n o) ENNReal.ofReal_lt_top
  have hlb := conditional_cubic_lower_bound _ ha hc hprob hcond
  have htoReal := ENNReal.toReal_mono hlint_lt_top.ne hlb
  rcases le_or_gt (c * p * a ^ 3 * (n : ℝ) ^ 3) 0 with hnonpos | hpos
  · exact hnonpos.trans ENNReal.toReal_nonneg
  · rwa [ENNReal.toReal_ofReal hpos.le] at htoReal

end SuperharmonicAndUpperBound

end Papers.arxiv_2606_08581
