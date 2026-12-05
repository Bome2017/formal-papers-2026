module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Trevor Vaughn, "A Simple Las Vegas
   Algorithm for Sparse Nonnegative Convolution", arXiv:2608.16123,
   https://arxiv.org/abs/2608.16123. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_16123.IsolatedRecovery

import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Pass Stages and Lemma `lem:stage_progress`

Stage execution and progress analysis from Section 5 (`sec:recovery_trial`, Lemma
`lem:stage_progress`) of Trevor Vaughn,
"A Simple Las Vegas Algorithm for Sparse Nonnegative Convolution" (`arXiv:2608.16123`).

## Main definitions

- `runStagePMF`: $k$ independent passes of `recoveryPassM` with a fixed prime.
- `runStageCappedPMF`: capped stage execution aborting immediately when $|\mathcal{R}| > r_0$.

## Main results

- `runStagePMF_sound`, `term_survival_prob_le`: soundness and single-term survival probability
  at most $(r / p)^k$.
- `stage_progress_prob_le` (`lem:stage_progress`): a stage of $k$ independent passes with prime
  $p \ge 64 r$ leaves strictly more than $r / 2$ unrecovered terms with probability at most
  $2 \cdot 64^{-k}$.
-/

public section

namespace Papers.arxiv_2608_16123

open Cslib.Algorithms.Lean
open scoped ENNReal

/-! ### Stage execution and Lemma `lem:stage_progress` -/

/-- Run `k` independent recovery passes with prime `p` starting from recovered list `R`. -/
noncomputable def runStagePMF (β d p : ℕ) (hp : 0 < p) [NeZero p]
    (A_sp B_sp : SparseVec) : ℕ → RecoveredList β d → PMF (TimeM ℕ (RecoveredList β d))
  | 0, R => PMF.pure (pure R)
  | k + 1, R =>
    (Cslib.Probability.PMF.uniformOfFintype (Fin d → ZMod p)).bind fun α ↦
      let pass := recoveryPassM β d p hp α A_sp B_sp R
      (runStagePMF β d p hp A_sp B_sp k (pass.ret ++ R)).map fun res ↦
        ⟨res.ret, pass.time + res.time⟩

/-- Capped stage execution matching Algorithm 2 (`alg:lifted_trial`): aborts with `none`
immediately if `|R'| > r₀` after any pass. -/
noncomputable def runStageCappedPMF (β d p : ℕ) (hp : 0 < p) [NeZero p]
    (A_sp B_sp : SparseVec) (r₀ : ℕ) :
    ℕ → RecoveredList β d → PMF (TimeM ℕ (Option (RecoveredList β d)))
  | 0, R => PMF.pure (pure (some R))
  | k + 1, R =>
    (Cslib.Probability.PMF.uniformOfFintype (Fin d → ZMod p)).bind fun α ↦
      let pass := recoveryPassM β d p hp α A_sp B_sp R
      let R' := pass.ret ++ R
      if R'.length > r₀ then
        PMF.pure ⟨none, pass.time + 1⟩
      else
        (runStageCappedPMF β d p hp A_sp B_sp r₀ k R').map fun res ↦
          ⟨res.ret, pass.time + 1 + res.time⟩

/-- Every outcome in `runStagePMF`'s support preserves `ValidRecovered` and extends `R`. -/
theorem runStagePMF_sound {β d n p : ℕ} (hp : 0 < p) [NeZero p]
    (hβ : 0 < β) (hn : n ≤ β ^ d) {A_sp B_sp : SparseVec} {A B : Fin n → ℕ}
    (hA : Represents A_sp A) (hB : Represents B_sp B) (k : ℕ) {R : RecoveredList β d}
    (hR : ValidRecovered (liftedConv β d A B) R) :
    ∀ res ∈ (runStagePMF β d p hp A_sp B_sp k R).support,
      ValidRecovered (liftedConv β d A B) res.ret ∧
      liftedSupp (residualVec (liftedConv β d A B) res.ret) ⊆
        liftedSupp (residualVec (liftedConv β d A B) R) := by
  induction k generalizing R with
  | zero =>
    intro res hres
    simp only [runStagePMF, PMF.support_pure, Set.mem_singleton_iff] at hres
    subst hres
    exact ⟨hR, Finset.Subset.refl _⟩
  | succ k ih =>
    intro res hres
    simp only [runStagePMF, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hres
    obtain ⟨α, _, res', hres', rfl⟩ := hres
    have hsound := recoveryPassM_sound (β := β) hp hβ hn hA hB α hR
    have ⟨hv, hsub⟩ := ih hsound.2.2 res' hres'
    refine ⟨hv, hsub.trans fun u hu ↦ ?_⟩
    rw [mem_liftedSupp_residualVec_iff] at hu ⊢
    exact ⟨hu.1, fun hmem ↦ hu.2 (by rw [List.map_append]; exact List.mem_append_right _ hmem)⟩

/-- Probability that a single residual term `u` survives `k` independent passes with prime `p`:
at most `(r / p) ^ k` when at most `r` residual terms remain initially. -/
theorem term_survival_prob_le {β d n p : ℕ} [Fact p.Prime] (hp2β : 2 * β < p)
    (hβ : 0 < β) (hn : n ≤ β ^ d) {A_sp B_sp : SparseVec} {A B : Fin n → ℕ}
    (hA : Represents A_sp A) (hB : Represents B_sp B) (k : ℕ) {R : RecoveredList β d}
    (hR : ValidRecovered (liftedConv β d A B) R) {r : ℝ}
    (hcard : ((liftedSupp (residualVec (liftedConv β d A B) R)).card : ℝ) ≤ r)
    {u : LiftedBox β d} (hu : u ∈ liftedSupp (residualVec (liftedConv β d A B) R)) :
    (runStagePMF β d p (Fact.out : p.Prime).pos A_sp B_sp k R).toOuterMeasure
      {res | u ∈ liftedSupp (residualVec (liftedConv β d A B) res.ret)} ≤
      (ENNReal.ofReal r * (p : ℝ≥0∞)⁻¹) ^ k := by
  classical
  set D := liftedConv β d A B
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  induction k generalizing R with
  | zero =>
    simp only [pow_zero]
    exact Cslib.Probability.PMF.toOuterMeasure_le_one _ _
  | succ k ih =>
    unfold runStagePMF
    let U := liftedSupp (residualVec D R)
    let collide : Set (Fin d → ZMod p) :=
      {α | ∃ v ∈ U.erase u, linearHash α (liftedBoxVal v) = linearHash α (liftedBoxVal u)}
    set μ := Cslib.Probability.PMF.uniformOfFintype (Fin d → ZMod p)
    have hcoll_prob : μ.toOuterMeasure collide ≤ ENNReal.ofReal r * (p : ℝ≥0∞)⁻¹ := by
      have hcov : collide ⊆ ⋃ v ∈ U.erase u,
          {α | linearHash α (liftedBoxVal v) = linearHash α (liftedBoxVal u)} := by
        intro α ⟨v, hv, heq⟩
        exact Set.mem_biUnion hv heq
      calc μ.toOuterMeasure collide
          ≤ μ.toOuterMeasure
              (⋃ v ∈ U.erase u,
                {α | linearHash α (liftedBoxVal v) = linearHash α (liftedBoxVal u)}) :=
            MeasureTheory.measure_mono hcov
        _ ≤ ∑ v ∈ U.erase u, μ.toOuterMeasure
              {α | linearHash α (liftedBoxVal v) = linearHash α (liftedBoxVal u)} :=
            MeasureTheory.measure_biUnion_finset_le _ _
        _ = ∑ _v ∈ U.erase u, (p : ℝ≥0∞)⁻¹ := by
            refine Finset.sum_congr rfl fun v hv ↦ ?_
            exact linearHash_collision_prob hp2β (Finset.mem_erase.mp hv).1
        _ = ((U.erase u).card : ℝ≥0∞) * (p : ℝ≥0∞)⁻¹ := by simp
        _ ≤ ENNReal.ofReal r * (p : ℝ≥0∞)⁻¹ := by
            gcongr
            have hle : ((U.erase u).card : ℝ) ≤ r :=
              le_trans (Nat.cast_le.mpr (Finset.card_erase_le)) hcard
            calc ((U.erase u).card : ℝ≥0∞) = ENNReal.ofReal ((U.erase u).card : ℝ) := by simp
              _ ≤ ENNReal.ofReal r := ENNReal.ofReal_le_ofReal hle
    have hstep_bind :
        (μ.bind fun α ↦
          let pass := recoveryPassM β d p hp_pos α A_sp B_sp R
          PMF.map (fun res : TimeM ℕ (RecoveredList β d) ↦
            (⟨res.ret, pass.time + res.time⟩ : TimeM ℕ (RecoveredList β d)))
            (runStagePMF β d p hp_pos A_sp B_sp k (pass.ret ++ R))).toOuterMeasure
          {res | u ∈ liftedSupp (residualVec D res.ret)} ≤
        (ENNReal.ofReal r * (p : ℝ≥0∞)⁻¹) * (ENNReal.ofReal r * (p : ℝ≥0∞)⁻¹) ^ k := by
      rw [PMF.toOuterMeasure_bind_apply]
      calc ∑' α, μ α *
              (PMF.map (fun res : TimeM ℕ (RecoveredList β d) ↦
                (⟨res.ret, (recoveryPassM β d p hp_pos α A_sp B_sp R).time +
                  res.time⟩ : TimeM ℕ (RecoveredList β d)))
                (runStagePMF β d p hp_pos A_sp B_sp k
                  ((recoveryPassM β d p hp_pos α A_sp B_sp R).ret ++ R))).toOuterMeasure
                {res | u ∈ liftedSupp (residualVec D res.ret)}
          ≤ ∑' α, μ α *
              (collide.indicator 1 α * (ENNReal.ofReal r * (p : ℝ≥0∞)⁻¹) ^ k) := by
            refine tsum_le_tsum fun α ↦ ?_
            gcongr
            set pass := recoveryPassM β d p hp_pos α A_sp B_sp R
            have hmap : (PMF.map (fun res : TimeM ℕ (RecoveredList β d) ↦
                (⟨res.ret, pass.time + res.time⟩ : TimeM ℕ (RecoveredList β d)))
                (runStagePMF β d p hp_pos A_sp B_sp k (pass.ret ++ R))).toOuterMeasure
                  {res | u ∈ liftedSupp (residualVec D res.ret)} =
                (runStagePMF β d p hp_pos A_sp B_sp k (pass.ret ++ R)).toOuterMeasure
                  {res | u ∈ liftedSupp (residualVec D res.ret)} := by
              rw [Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator,
                Cslib.Probability.PMF.tsum_map_mul,
                Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator]
              rfl
            rw [hmap]
            by_cases hα : α ∈ collide
            · simp only [Set.indicator_of_mem hα, Pi.one_apply, one_mul]
              have hsound := recoveryPassM_sound (β := β) hp_pos hβ hn hA hB α hR
              by_cases hu' : u ∈ liftedSupp (residualVec D (pass.ret ++ R))
              · have hsub : liftedSupp (residualVec D (pass.ret ++ R)) ⊆ U := by
                  intro v hv
                  rw [mem_liftedSupp_residualVec_iff] at hv ⊢
                  exact ⟨hv.1, fun hmem ↦
                    hv.2 (by rw [List.map_append]; exact List.mem_append_right _ hmem)⟩
                have hcard' : ((liftedSupp (residualVec D (pass.ret ++ R))).card : ℝ) ≤ r :=
                  le_trans (Nat.cast_le.mpr (Finset.card_le_card hsub)) hcard
                exact ih hsound.2.2 hcard' hu'
              · have hzero : (runStagePMF β d p hp_pos A_sp B_sp k (pass.ret ++ R)).toOuterMeasure
                    {res | u ∈ liftedSupp (residualVec D res.ret)} = 0 := by
                  rw [Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator]
                  refine tsum_eq_zero_iff.mpr fun res ↦ ?_
                  by_cases hsupp :
                      res ∈ (runStagePMF β d p hp_pos A_sp B_sp k (pass.ret ++ R)).support
                  · have hsub := (runStagePMF_sound hp_pos hβ hn hA hB k hsound.2.2 res hsupp).2
                    have hnot : res ∉ {res' | u ∈ liftedSupp (residualVec D res'.ret)} :=
                      fun hmem ↦ hu' (hsub hmem)
                    rw [Set.indicator_of_notMem hnot, mul_zero]
                  · rw [PMF.mem_support_iff, not_not] at hsupp
                    simp [hsupp]
                rw [hzero]; exact zero_le
            · simp only [Set.indicator_of_notMem hα, zero_mul]
              have hiso : ∀ v ∈ U,
                  linearHash α (liftedBoxVal v) = linearHash α (liftedBoxVal u) → v = u := by
                intro v hv heq
                by_contra hne
                exact hα ⟨v, Finset.mem_erase.mpr ⟨hne, hv⟩, heq⟩
              have hrec := recoveryPassM_recovers_isolated (β := β) hp_pos hβ hn hA hB α hR hu hiso
              have hu_in : u ∈ (pass.ret ++ R).map Prod.fst := by
                rw [List.map_append]
                exact List.mem_append_left _ (List.mem_map.mpr ⟨(u, D u), hrec, rfl⟩)
              have hu_not : u ∉ liftedSupp (residualVec D (pass.ret ++ R)) := fun hmem ↦
                (mem_liftedSupp_residualVec_iff.mp hmem).2 hu_in
              have hsound := recoveryPassM_sound (β := β) hp_pos hβ hn hA hB α hR
              rw [Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator]
              have hzero : (∑' res, (runStagePMF β d p hp_pos A_sp B_sp k (pass.ret ++ R)) res *
                  Set.indicator {res | u ∈ liftedSupp (residualVec D res.ret)} 1 res) = 0 := by
                refine tsum_eq_zero_iff.mpr fun res ↦ ?_
                by_cases hsupp :
                    res ∈ (runStagePMF β d p hp_pos A_sp B_sp k (pass.ret ++ R)).support
                · have hsub := (runStagePMF_sound hp_pos hβ hn hA hB k hsound.2.2 res hsupp).2
                  have hnot : res ∉ {res' | u ∈ liftedSupp (residualVec D res'.ret)} :=
                    fun hmem ↦ hu_not (hsub hmem)
                  rw [Set.indicator_of_notMem hnot, mul_zero]
                · rw [PMF.mem_support_iff, not_not] at hsupp
                  simp [hsupp]
              rw [hzero]
        _ = (∑' α, μ α * collide.indicator 1 α) *
              (ENNReal.ofReal r * (p : ℝ≥0∞)⁻¹) ^ k := by
            simp_rw [← mul_assoc]
            rw [ENNReal.tsum_mul_right]
        _ = μ.toOuterMeasure collide *
              (ENNReal.ofReal r * (p : ℝ≥0∞)⁻¹) ^ k := by
            rw [Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator]
        _ ≤ (ENNReal.ofReal r * (p : ℝ≥0∞)⁻¹) * (ENNReal.ofReal r * (p : ℝ≥0∞)⁻¹) ^ k := by
            gcongr
    simpa [pow_succ'] using hstep_bind

/-- **Lemma `lem:stage_progress` (Progress in one stage, Vaughn `main.tex:540-560`)**:
Consider a stage starting from a valid recovered list `R` with at most `r` unrecovered terms
and consisting of `k` independent recovery passes using a prime `p > 2 * β` with `p ≥ 64 * r`.
The probability that strictly more than `r / 2` terms remain unrecovered is at most
`2 * 64 ^ (-k)`. -/
theorem stage_progress_prob_le {β d n p : ℕ} [Fact p.Prime] (hp2β : 2 * β < p)
    (hβ : 0 < β) (hn : n ≤ β ^ d) {A_sp B_sp : SparseVec} {A B : Fin n → ℕ}
    (hA : Represents A_sp A) (hB : Represents B_sp B) (k : ℕ) {R : RecoveredList β d}
    (hR : ValidRecovered (liftedConv β d A B) R) {r : ℝ} (hr0 : 0 ≤ r)
    (hcard : ((liftedSupp (residualVec (liftedConv β d A B) R)).card : ℝ) ≤ r)
    (hpr : 64 * r ≤ (p : ℝ)) :
    (runStagePMF β d p (Fact.out : p.Prime).pos A_sp B_sp k R).toOuterMeasure
      {res | r / 2 < ((liftedSupp (residualVec (liftedConv β d A B) res.ret)).card : ℝ)} ≤
      2 * (64 : ℝ≥0∞)⁻¹ ^ k := by
  classical
  set D := liftedConv β d A B
  set hp_pos : 0 < p := (Fact.out : p.Prime).pos
  set μ := runStagePMF β d p hp_pos A_sp B_sp k R
  set U₀ := liftedSupp (residualVec D R)
  by_cases hr_zero : r = 0
  · subst hr_zero
    have hU0 : U₀ = ∅ := by
      rw [← Finset.card_eq_zero]
      have : (U₀.card : ℝ) ≤ 0 := hcard
      exact Nat.eq_zero_of_le_zero (by exact_mod_cast this)
    have hzero : μ.toOuterMeasure
        {res | (0 : ℝ) / 2 < ((liftedSupp (residualVec D res.ret)).card : ℝ)} = 0 := by
      rw [Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator]
      refine tsum_eq_zero_iff.mpr fun res ↦ ?_
      by_cases hsupp : res ∈ μ.support
      · have hsub := (runStagePMF_sound hp_pos hβ hn hA hB k hR res hsupp).2
        have hempty : liftedSupp (residualVec D res.ret) = ∅ :=
          Finset.subset_empty.mp (hU0 ▸ hsub)
        have hnot : res ∉ {res' | (0 : ℝ) / 2 < ((liftedSupp (residualVec D res'.ret)).card : ℝ)}
          := by
          simp [hempty]
        rw [Set.indicator_of_notMem hnot, mul_zero]
      · rw [PMF.mem_support_iff, not_not] at hsupp
        simp [hsupp]
    rw [hzero]; exact zero_le
  · have hr_pos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr_zero)
    have hrat_le : ENNReal.ofReal r * (p : ℝ≥0∞)⁻¹ ≤ (64 : ℝ≥0∞)⁻¹ := by
      have hp_ne0 : (p : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hp_pos.ne'
      have hp_ne_top : (p : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top p
      rw [ENNReal.mul_inv_le_iff hp_ne0 hp_ne_top]
      rw [show (64 : ℝ≥0∞)⁻¹ * (p : ℝ≥0∞) = (p : ℝ≥0∞) / 64 by rw [mul_comm, div_eq_mul_inv],
        ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num)),
        mul_comm _ (64 : ℝ≥0∞), show (64 : ℝ≥0∞) = ENNReal.ofReal 64 by norm_num]
      calc ENNReal.ofReal 64 * ENNReal.ofReal r = ENNReal.ofReal (64 * r) :=
            (ENNReal.ofReal_mul (by norm_num)).symm
        _ ≤ ENNReal.ofReal (p : ℝ) := ENNReal.ofReal_le_ofReal hpr
        _ = (p : ℝ≥0∞) := ENNReal.ofReal_natCast p
    have hexp : (∑' res, μ res * ((liftedSupp (residualVec D res.ret)).card : ℝ≥0∞)) ≤
        ENNReal.ofReal r * (64 : ℝ≥0∞)⁻¹ ^ k := by
      have hcard_eq : ∀ res ∈ μ.support,
          ((liftedSupp (residualVec D res.ret)).card : ℝ≥0∞) =
          ∑ u ∈ U₀, Set.indicator {res' | u ∈ liftedSupp (residualVec D res'.ret)}
            (1 : TimeM ℕ (RecoveredList β d) → ℝ≥0∞) res := by
        intro res hsupp
        have hsub := (runStagePMF_sound hp_pos hβ hn hA hB k hR res hsupp).2
        have hsum : (∑ u ∈ U₀,
            Set.indicator {res' | u ∈ liftedSupp (residualVec D res'.ret)}
              (1 : TimeM ℕ (RecoveredList β d) → ℝ≥0∞) res) =
            ∑ u ∈ U₀, if u ∈ liftedSupp (residualVec D res.ret) then (1 : ℝ≥0∞) else 0 := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          by_cases hmem : u ∈ liftedSupp (residualVec D res.ret) <;>
            simp only [Set.indicator, Set.mem_ofPred_eq, hmem, ↓reduceIte, Pi.one_apply]
        rw [hsum, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub]
      have hrewrite : (∑' res, μ res * ((liftedSupp (residualVec D res.ret)).card : ℝ≥0∞)) =
          ∑' res, ∑ u ∈ U₀, μ res *
            Set.indicator {res' | u ∈ liftedSupp (residualVec D res'.ret)}
              (1 : TimeM ℕ (RecoveredList β d) → ℝ≥0∞) res := by
        refine tsum_congr fun res ↦ ?_
        by_cases hsupp : res ∈ μ.support
        · rw [hcard_eq res hsupp, Finset.mul_sum]
        · rw [PMF.mem_support_iff, not_not] at hsupp
          simp [hsupp]
      have hswap : (∑' res, ∑ u ∈ U₀, μ res *
            Set.indicator {res' | u ∈ liftedSupp (residualVec D res'.ret)}
              (1 : TimeM ℕ (RecoveredList β d) → ℝ≥0∞) res) =
          ∑ u ∈ U₀, ∑' res, μ res *
            Set.indicator {res' | u ∈ liftedSupp (residualVec D res'.ret)}
              (1 : TimeM ℕ (RecoveredList β d) → ℝ≥0∞) res := by
        induction U₀ using Finset.induction_on with
        | empty => simp
        | @insert a s ha ihs =>
          simp_rw [Finset.sum_insert ha]
          rw [tsum_add, ihs]
      rw [hrewrite, hswap]
      calc ∑ u ∈ U₀, ∑' res, μ res *
              Set.indicator {res' | u ∈ liftedSupp (residualVec D res'.ret)}
                (1 : TimeM ℕ (RecoveredList β d) → ℝ≥0∞) res
          = ∑ u ∈ U₀, μ.toOuterMeasure {res' | u ∈ liftedSupp (residualVec D res'.ret)} := by
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator]
        _ ≤ ∑ _u ∈ U₀, (64 : ℝ≥0∞)⁻¹ ^ k := by
            refine Finset.sum_le_sum fun u hu ↦ ?_
            exact (term_survival_prob_le hp2β hβ hn hA hB k hR hcard hu).trans
              (pow_le_pow_left' hrat_le k)
        _ = (U₀.card : ℝ≥0∞) * (64 : ℝ≥0∞)⁻¹ ^ k := by simp
        _ ≤ ENNReal.ofReal r * (64 : ℝ≥0∞)⁻¹ ^ k := by
            gcongr
            calc (U₀.card : ℝ≥0∞) = ENNReal.ofReal (U₀.card : ℝ) := by simp
              _ ≤ ENNReal.ofReal r := ENNReal.ofReal_le_ofReal hcard
    -- Markov's inequality
    set E : Set (TimeM ℕ (RecoveredList β d)) :=
      {res | r / 2 < ((liftedSupp (residualVec D res.ret)).card : ℝ)}
    have hmarkov : ENNReal.ofReal (r / 2) * μ.toOuterMeasure E ≤
        ∑' res, μ res * ((liftedSupp (residualVec D res.ret)).card : ℝ≥0∞) := by
      rw [Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator, ← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun res ↦ ?_
      by_cases hmem : res ∈ E
      · simp only [Set.indicator_of_mem hmem, Pi.one_apply, mul_one]
        rw [mul_comm (ENNReal.ofReal (r / 2)) (μ res)]
        gcongr
        have hlt : r / 2 < ((liftedSupp (residualVec D res.ret)).card : ℝ) := hmem
        calc ENNReal.ofReal (r / 2)
            ≤ ENNReal.ofReal ((liftedSupp (residualVec D res.ret)).card : ℝ) :=
              ENNReal.ofReal_le_ofReal (le_of_lt hlt)
          _ = ((liftedSupp (residualVec D res.ret)).card : ℝ≥0∞) := by simp
      · simp [hmem]
    have hhalf_ne0 : ENNReal.ofReal (r / 2) ≠ 0 := by
      simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]
      linarith
    have hhalf_ne_top : ENNReal.ofReal (r / 2) ≠ ⊤ := ENNReal.ofReal_ne_top
    have htwo : ENNReal.ofReal r = 2 * ENNReal.ofReal (r / 2) := by
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
        ← ENNReal.ofReal_mul (by norm_num)]
      congr 1; ring
    have hmul_le : ENNReal.ofReal (r / 2) * μ.toOuterMeasure E ≤
        ENNReal.ofReal (r / 2) * (2 * (64 : ℝ≥0∞)⁻¹ ^ k) := by
      calc ENNReal.ofReal (r / 2) * μ.toOuterMeasure E
          ≤ ENNReal.ofReal r * (64 : ℝ≥0∞)⁻¹ ^ k := hmarkov.trans hexp
        _ = ENNReal.ofReal (r / 2) * (2 * (64 : ℝ≥0∞)⁻¹ ^ k) := by rw [htwo]; ring
    calc μ.toOuterMeasure E
        = (ENNReal.ofReal (r / 2))⁻¹ * (ENNReal.ofReal (r / 2) * μ.toOuterMeasure E) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hhalf_ne0 hhalf_ne_top, one_mul]
      _ ≤ (ENNReal.ofReal (r / 2))⁻¹ * (ENNReal.ofReal (r / 2) * (2 * (64 : ℝ≥0∞)⁻¹ ^ k)) := by
          gcongr
      _ = 2 * (64 : ℝ≥0∞)⁻¹ ^ k := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hhalf_ne0 hhalf_ne_top, one_mul]

/-- A valid recovered list has length at most `|liftedSupp D|`. -/
theorem validRecovered_length_le {β d : ℕ} {D : LiftedBox β d → ℕ} {R : RecoveredList β d}
    (hR : ValidRecovered D R) : R.length ≤ (liftedSupp D).card := by
  have hsub : (R.map Prod.fst).toFinset ⊆ liftedSupp D := by
    intro u hu
    obtain ⟨kv, hkv, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hu)
    have ⟨heq, hpos⟩ := hR.mem hkv
    rw [mem_liftedSupp_iff, ← heq]; omega
  calc R.length = (R.map Prod.fst).length := (List.length_map _).symm
    _ = (R.map Prod.fst).toFinset.card := (List.toFinset_card_of_nodup hR.nodup).symm
    _ ≤ (liftedSupp D).card := Finset.card_le_card hsub

/-- Soundness and length bound of `runStageCappedPMF`. -/
theorem runStageCappedPMF_sound {β d n p : ℕ} (hp : 0 < p) [NeZero p]
    (hβ : 0 < β) (hn : n ≤ β ^ d) {A_sp B_sp : SparseVec} {A B : Fin n → ℕ}
    (hA : Represents A_sp A) (hB : Represents B_sp B) (r₀ k : ℕ) {R : RecoveredList β d}
    (hR : ValidRecovered (liftedConv β d A B) R) (hRlen : R.length ≤ r₀) :
    ∀ res ∈ (runStageCappedPMF β d p hp A_sp B_sp r₀ k R).support,
      ∀ R', res.ret = some R' → ValidRecovered (liftedConv β d A B) R' ∧ R'.length ≤ r₀ := by
  induction k generalizing R with
  | zero =>
    intro res hres R' hret
    simp only [runStageCappedPMF, PMF.support_pure, Set.mem_singleton_iff] at hres
    subst hres
    have hEq : R = R' := Option.some.inj hret
    subst hEq
    exact ⟨hR, hRlen⟩
  | succ k ih =>
    intro res hres R' hret
    simp only [runStageCappedPMF, PMF.mem_support_bind_iff] at hres
    obtain ⟨α, _, hres⟩ := hres
    split_ifs at hres with hgt
    · simp only [PMF.support_pure, Set.mem_singleton_iff] at hres
      subst hres; simp at hret
    · simp only [PMF.mem_support_map_iff] at hres
      obtain ⟨res', hres', rfl⟩ := hres
      have hsound := recoveryPassM_sound (β := β) hp hβ hn hA hB α hR
      exact ih hsound.2.2 (by omega) res' hres' R' hret

/-- Operation count bound of `runStageCappedPMF`. -/
theorem runStageCappedPMF_time_le {β d p : ℕ} (hp : 0 < p) [NeZero p] (hd : 1 ≤ d)
    (A_sp B_sp : SparseVec) (r₀ k : ℕ) {R : RecoveredList β d} (hRlen : R.length ≤ r₀) :
    ∀ res ∈ (runStageCappedPMF β d p hp A_sp B_sp r₀ k R).support,
      res.time ≤ k * (8 * d * (A_sp.length + B_sp.length + r₀) +
        585 * d * p * Nat.log 2 (p + 2) + 1) := by
  set B := 8 * d * (A_sp.length + B_sp.length + r₀) + 585 * d * p * Nat.log 2 (p + 2) + 1
  induction k generalizing R with
  | zero =>
    intro res hres
    simp only [runStageCappedPMF, PMF.support_pure, Set.mem_singleton_iff] at hres
    subst hres; simp
  | succ k ih =>
    intro res hres
    simp only [runStageCappedPMF, PMF.mem_support_bind_iff] at hres
    obtain ⟨α, _, hres⟩ := hres
    have hpass : (recoveryPassM β d p hp α A_sp B_sp R).time + 1 ≤ B := by
      have h1 := recoveryPassM_time_le (β := β) hp hd α A_sp B_sp R
      have h2 : 8 * d * (A_sp.length + B_sp.length + R.length) ≤
          8 * d * (A_sp.length + B_sp.length + r₀) := by nlinarith
      omega
    split_ifs at hres with hgt
    · simp only [PMF.support_pure, Set.mem_singleton_iff] at hres
      subst hres
      calc (recoveryPassM β d p hp α A_sp B_sp R).time + 1
          ≤ B := hpass
        _ = 1 * B := (one_mul B).symm
        _ ≤ (k + 1) * B := Nat.mul_le_mul_right B (by omega)
    · simp only [PMF.mem_support_map_iff] at hres
      obtain ⟨res', hres', rfl⟩ := hres
      have htail := ih (by omega) res' hres'
      have hmul : (k + 1) * B = B + k * B := by ring
      dsimp only
      omega

/-- When `|supp D| ≤ r₀`, the cap in `runStageCappedPMF` never triggers, so it agrees with
`runStagePMF` up to adding `k` cap-check ticks. -/
theorem runStageCappedPMF_eq_of_supp_le {β d n p : ℕ} (hp : 0 < p) [NeZero p]
    (hβ : 0 < β) (hn : n ≤ β ^ d) {A_sp B_sp : SparseVec} {A B : Fin n → ℕ}
    (hA : Represents A_sp A) (hB : Represents B_sp B) {r₀ : ℕ}
    (hsupp : (liftedSupp (liftedConv β d A B)).card ≤ r₀) (k : ℕ) {R : RecoveredList β d}
    (hR : ValidRecovered (liftedConv β d A B) R) :
    runStageCappedPMF β d p hp A_sp B_sp r₀ k R =
      (runStagePMF β d p hp A_sp B_sp k R).map fun res ↦ ⟨some res.ret, res.time + k⟩ := by
  induction k generalizing R with
  | zero =>
    unfold runStageCappedPMF runStagePMF
    have hpure : (pure (some R) : TimeM ℕ (Option (RecoveredList β d))) = ⟨some R, 0⟩ := by
      ext <;> simp
    ext x
    simp [PMF.pure_apply, hpure]
  | succ k ih =>
    unfold runStageCappedPMF runStagePMF
    rw [PMF.map_bind]
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun α _ ↦ ?_
    have hsound := recoveryPassM_sound (β := β) hp hβ hn hA hB α hR
    have hlen : ((recoveryPassM β d p hp α A_sp B_sp R).ret ++ R).length ≤ r₀ :=
      (validRecovered_length_le hsound.2.2).trans hsupp
    have hnot : ¬((recoveryPassM β d p hp α A_sp B_sp R).ret ++ R).length > r₀ := by omega
    simp only [hnot, ↓reduceIte, ih hsound.2.2, PMF.map_comp]
    congr 1
    funext res
    ext
    · rfl
    · dsimp; omega

/-- Length invariant of `runStageCappedPMF`: any returned `some R'` has `R'.length ≤ r₀`. -/
theorem runStageCappedPMF_length_le {β d p : ℕ} (hp : 0 < p) [NeZero p]
    (A_sp B_sp : SparseVec) (r₀ k : ℕ) {R : RecoveredList β d} (hRlen : R.length ≤ r₀) :
    ∀ res ∈ (runStageCappedPMF β d p hp A_sp B_sp r₀ k R).support,
      ∀ R', res.ret = some R' → R'.length ≤ r₀ := by
  induction k generalizing R with
  | zero =>
    intro res hres R' hret
    simp only [runStageCappedPMF, PMF.support_pure, Set.mem_singleton_iff] at hres
    subst hres; exact (Option.some.inj hret) ▸ hRlen
  | succ k ih =>
    intro res hres R' hret
    simp only [runStageCappedPMF, PMF.mem_support_bind_iff] at hres
    obtain ⟨α, _, hres⟩ := hres
    split_ifs at hres with hgt
    · simp only [PMF.support_pure, Set.mem_singleton_iff] at hres
      subst hres; simp at hret
    · simp only [PMF.mem_support_map_iff] at hres
      obtain ⟨y, hy, rfl⟩ := hres
      exact ih (by omega) y hy R' hret

end Papers.arxiv_2608_16123
