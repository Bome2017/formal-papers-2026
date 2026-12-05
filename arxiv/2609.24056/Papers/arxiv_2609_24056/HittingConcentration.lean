module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timothy Sudijono, "A Linear Variance Bound
   for Ballistic Deposition", arXiv:2609.24056, https://arxiv.org/abs/2609.24056. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_24056.HittingTimes

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration

/-!
# Exponential Supermartingales and Concentration of Hitting Times

Formalizes `prop:exponential_concentration_hitting_times` (`main.tex` L279–349) for
`hittingTime Λ n f` under `unifClockMeasure ↥Λ`.

## Main declarations

* `Papers.«arxiv-2609.24056».expSupermartingale`
* `Papers.«arxiv-2609.24056».integral_expIncrement_le_one`
* `Papers.«arxiv-2609.24056».supermartingale_expSupermartingale`
* `Papers.«arxiv-2609.24056».measureReal_hittingTime_ge_mean_add_le`
* `Papers.«arxiv-2609.24056».measureReal_hittingTime_le_mean_sub_le`
* `Papers.«arxiv-2609.24056».exponential_concentration_hitting_times`
-/

public section

namespace Papers.arxiv_2609_24056

open Filter MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal Topology

private def capVal {V : Type*} {n : ℕ} (c : CapState V n) : V → WithBot ℕ := c.1

private theorem capVal_toCapState {V : Type*} (n : ℕ) (f : V → WithBot ℕ) :
    capVal (toCapState n f) = capProfile n f :=
  toCapState_coe n f

/-! ### Exponential functional `expSupermartingale` and measurability -/

section ExpFunctional

/-- Exponential transformation `exp (α * M_t - c * (t ∧ T_n))` of the remaining-time
martingale `M_t` and stopped hitting time `t ∧ T_n`. -/
noncomputable def expSupermartingale {d : ℕ} (Λ : Finset (Fin d → ℤ)) [Nonempty ↥Λ] (n : ℕ)
    (f : ↥Λ → WithBot ℕ) (α c : ℝ) (t : ℝ≥0) (u : UnifSample ↥Λ) : ℝ :=
  Real.exp (α * remainingTimeMartingale Λ n f t u - c * stoppedHittingTime Λ n f t u)

/-- Definitional expansion of `expSupermartingale`. -/
theorem expSupermartingale_def {d : ℕ} (Λ : Finset (Fin d → ℤ)) [Nonempty ↥Λ] (n : ℕ)
    (f : ↥Λ → WithBot ℕ) (α c : ℝ) (t : ℝ≥0) :
    expSupermartingale Λ n f α c t = fun u ↦
      Real.exp (α * remainingTimeMartingale Λ n f t u - c * stoppedHittingTime Λ n f t u) := by
  rfl

/-- Pointwise evaluation of `expSupermartingale`. -/
@[simp]
theorem expSupermartingale_apply {d : ℕ} (Λ : Finset (Fin d → ℤ)) [Nonempty ↥Λ] (n : ℕ)
    (f : ↥Λ → WithBot ℕ) (α c : ℝ) (t : ℝ≥0) (u : UnifSample ↥Λ) :
    expSupermartingale Λ n f α c t u =
      Real.exp (α * remainingTimeMartingale Λ n f t u - c * stoppedHittingTime Λ n f t u) := by
  rfl

private theorem expSupermartingale_eq_exp_increment {d : ℕ} (Λ : Finset (Fin d → ℤ))
    [Nonempty ↥Λ] (n : ℕ) (f : ↥Λ → WithBot ℕ) (α c : ℝ) (t : ℝ≥0) (u : UnifSample ↥Λ) :
    expSupermartingale Λ n f α c t u =
      Real.exp (α * (meanHittingTime Λ n (naUnifState Λ f (stoppedTimeNN Λ n f t u) u) -
          meanHittingTime Λ n f) + (α - c) * stoppedHittingTime Λ n f t u) := by
  rw [expSupermartingale_apply, remainingTimeMartingale_def, condRemainingTime_def]; congr 1; ring

private theorem expSupermartingale_unifTruncateAtTime {d : ℕ} (Λ : Finset (Fin d → ℤ))
    [Nonempty ↥Λ] (n : ℕ) (f : ↥Λ → WithBot ℕ) (α c : ℝ) (t : ℝ≥0) (u : UnifSample ↥Λ) :
    expSupermartingale Λ n f α c t (unifTruncateAtTime t u) =
      expSupermartingale Λ n f α c t u := by
  rw [expSupermartingale_apply, expSupermartingale_apply, remainingTimeMartingale_def,
    remainingTimeMartingale_def, condRemainingTime_unifTruncateAtTime, stoppedHittingTime_def,
    stoppedHittingTime_def, stoppedTimeNN_unifTruncateAtTime]

private theorem stronglyMeasurable_stoppedHittingTime_filtration {d : ℕ}
    (Λ : Finset (Fin d → ℤ)) [Nonempty ↥Λ] (n : ℕ) (f : ↥Λ → WithBot ℕ) (t : ℝ≥0) :
    StronglyMeasurable[clockFiltration ↥Λ t] (stoppedHittingTime Λ n f t) := by
  refine Measurable.stronglyMeasurable fun s hs ↦ ?_
  rw [show stoppedHittingTime Λ n f t ⁻¹' s = unifTruncateAtTime t ⁻¹'
      (stoppedHittingTime Λ n f t ⁻¹' s) from by
    ext u; simp [stoppedHittingTime_def, stoppedTimeNN_unifTruncateAtTime], clockFiltration_apply]
  exact ⟨_, measurable_stoppedHittingTime Λ n f t hs, rfl⟩

private theorem stronglyAdapted_expSupermartingale {d : ℕ} (Λ : Finset (Fin d → ℤ))
    [Nonempty ↥Λ] (n : ℕ) (f : ↥Λ → WithBot ℕ) (α c : ℝ) :
    StronglyAdapted (clockFiltration ↥Λ) (expSupermartingale Λ n f α c) := fun t ↦ by
  rw [expSupermartingale_def]
  exact Real.continuous_exp.comp_stronglyMeasurable
    (((stronglyAdapted_remainingTimeMartingale Λ n f t).const_mul α).sub
      ((stronglyMeasurable_stoppedHittingTime_filtration Λ n f t).const_mul c))

private theorem integrable_expSupermartingale {d : ℕ} (Λ : Finset (Fin d → ℤ)) [Nonempty ↥Λ]
    (n : ℕ) {f : ↥Λ → WithBot ℕ} (hf : NonemptySupport f) (α c : ℝ) (t : ℝ≥0) :
    Integrable (expSupermartingale Λ n f α c t) (unifClockMeasure ↥Λ) := by
  have hsm := (stronglyAdapted_expSupermartingale Λ n f α c t).mono ((clockFiltration ↥Λ).le t)
  refine Integrable.of_bound hsm.aestronglyMeasurable
    (Real.exp (|α| * ((t : ℝ) + (n : ℝ)) + |c| * (t : ℝ))) (Eventually.of_forall fun u ↦ ?_)
  have hstop : |stoppedHittingTime Λ n f t u| ≤ (t : ℝ) := by
    rw [stoppedHittingTime_def, abs_of_nonneg (NNReal.coe_nonneg _)]
    exact_mod_cast stoppedTimeNN_le Λ n f t u
  have hsup : NonemptySupport (naUnifState Λ f (stoppedTimeNN Λ n f t u) u) := by
    rw [naUnifState_def]; exact nonemptySupport_applyUpdates (subBoxAdj Λ) _ hf
  have hM : |remainingTimeMartingale Λ n f t u| ≤ (t : ℝ) + (n : ℝ) := by
    rw [remainingTimeMartingale_def, condRemainingTime_def, abs_le]; have h0 := abs_le.mp hstop
    constructor <;> linarith [meanHittingTime_nonneg Λ n (naUnifState Λ f
      (stoppedTimeNN Λ n f t u) u), meanHittingTime_le Λ n hsup,
      meanHittingTime_nonneg Λ n f, meanHittingTime_le Λ n hf]
  rw [expSupermartingale_apply, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_exp.mpr
    ((le_abs_self _).trans ((abs_sub _ _).trans (by rw [abs_mul, abs_mul]; gcongr)))

end ExpFunctional

/-! ### Finite ring-count truncation and single-increment expectation bound -/

section IncrementBound

private noncomputable def truncStep {d : ℕ} (Λ : Finset (Fin d → ℤ)) (n : ℕ) :
    ℕ → ℝ≥0 → (↥Λ → WithBot ℕ) → UnifSample ↥Λ → ℝ≥0 × (↥Λ → WithBot ℕ)
  | 0, _, η, _ => (0, η)
  | K + 1, Δ, η, v =>
    if (n : WithBot ℕ) ≤ Finset.univ.sup η then (0, η)
    else if Δ < unifWaitNN 0 v then (Δ, η)
    else let w₀ := unifWaitNN 0 v
      let r := truncStep Λ n K (Δ - w₀) (naUpdate (subBoxAdj Λ) (v 0).2 η) (shiftUnif 1 v)
      (w₀ + r.1, r.2)

private theorem truncStep_fst_le {d : ℕ} (Λ : Finset (Fin d → ℤ)) (n : ℕ) :
    ∀ (K : ℕ) (Δ : ℝ≥0) (η : ↥Λ → WithBot ℕ) (v : UnifSample ↥Λ), (truncStep Λ n K Δ η v).1 ≤ Δ
  | 0, _, _, _ => bot_le
  | K + 1, Δ, η, v => by
    dsimp only [truncStep]; split_ifs with _ hlt
    exacts [bot_le, le_rfl, (add_le_add_right (truncStep_fst_le Λ n K _ _ _) _).trans_eq
      (add_tsub_cancel_of_le (not_lt.mp hlt))]

private theorem truncStep_nonemptySupport {d : ℕ} (Λ : Finset (Fin d → ℤ)) (n : ℕ) :
    ∀ (K : ℕ) (Δ : ℝ≥0) {η : ↥Λ → WithBot ℕ}, NonemptySupport η → ∀ v : UnifSample ↥Λ,
      NonemptySupport (truncStep Λ n K Δ η v).2
  | 0, _, _, hη, _ => hη
  | K + 1, _, _, hη, _ => by
    dsimp only [truncStep]; split_ifs; exacts [hη, hη,
      truncStep_nonemptySupport Λ n K _ (nonemptySupport_naUpdate (subBoxAdj Λ) _ hη) _]

private theorem unifCount_eq_zero_of_lt_firstWait {V : Type*} {u : UnifSample V}
    (ht : Tendsto (fun m ↦ arrival unifWaitNN m u) atTop atTop) {r : ℝ≥0}
    (hr : r < unifWaitNN 0 u) : unifCount r u = 0 := by
  rw [unifCount_def, renewalCountNat_eq_iff ht, arrival_zero, arrival_succ, arrival_zero,
    zero_add]; exact ⟨bot_le, hr⟩

private theorem naUnifState_zero_of_pos {d : ℕ} (Λ : Finset (Fin d → ℤ)) (η : ↥Λ → WithBot ℕ)
    {v : UnifSample ↥Λ} (hv : 0 < (v 0).1)
    (ht : Tendsto (fun m ↦ arrival unifWaitNN m v) atTop atTop) : naUnifState Λ η 0 v = η := by
  rw [naUnifState_def, unifMarkList_def, unifCount_eq_zero_of_lt_firstWait ht
    (by rw [unifWaitNN_apply]; exact Real.toNNReal_pos.mpr hv), List.ofFn_zero, applyUpdates_nil]

private theorem arrival_succ_eq_first_add_shift {V : Type*} (k : ℕ) (u : UnifSample V) :
    arrival unifWaitNN (k + 1) u = unifWaitNN 0 u + arrival unifWaitNN k (shiftUnif 1 u) := by
  have hsh : arrival unifWaitNN k (shiftUnif 1 u) = arrival (fun i ↦ unifWaitNN (1 + i)) k u := by
    induction k with
    | zero => simp [arrival_zero]
    | succ m ih =>
      rw [arrival_succ, arrival_succ, ih, unifWaitNN_apply, unifWaitNN_apply, shiftUnif_apply]
  rw [Nat.add_comm k 1, arrival_add unifWaitNN 1 k u, arrival_succ, arrival_zero, zero_add, hsh]

private theorem tendsto_arrival_shiftUnif_one {V : Type*} {u : UnifSample V}
    (ht : Tendsto (fun m ↦ arrival unifWaitNN m u) atTop atTop) :
    Tendsto (fun m ↦ arrival unifWaitNN m (shiftUnif 1 u)) atTop atTop := by
  rw [tendsto_atTop_atTop] at ht ⊢; intro b; obtain ⟨N, hN⟩ := ht (unifWaitNN 0 u + b)
  exact ⟨N, fun k hk ↦ le_of_add_le_add_left
    ((arrival_succ_eq_first_add_shift k u).symm ▸ hN (k + 1) (by omega))⟩

private theorem unifMarkList_firstWait_add_local {V : Type*} {u : UnifSample V}
    (ht : Tendsto (fun m ↦ arrival unifWaitNN m u) atTop atTop) (s : ℝ≥0) :
    unifMarkList (unifWaitNN 0 u + s) u = (u 0).2 :: unifMarkList s (shiftUnif 1 u) := by
  have ht' := tendsto_arrival_shiftUnif_one ht
  have hcnt : unifCount (unifWaitNN 0 u + s) u = unifCount s (shiftUnif 1 u) + 1 := by
    rw [unifCount_def, unifCount_def, renewalCountNat_eq_iff ht,
      arrival_succ_eq_first_add_shift _ u, arrival_succ_eq_first_add_shift _ u]
    exact ⟨add_le_add_right (arrival_renewalCountNat_le ht' s) _,
      add_lt_add_right (lt_arrival_renewalCountNat_succ ht' s) _⟩
  refine List.ext_getElem (by simp only [length_unifMarkList, List.length_cons, hcnt])
    fun i hi1 hi2 ↦ by cases i with
    | zero => simp [unifMarkList_def]
    | succ j => rw [getElem_unifMarkList _ _ _ hi1, List.getElem_cons_succ,
        getElem_unifMarkList _ _ _ (by simp only [List.length_cons] at hi2; omega),
        shiftUnif_apply, Nat.add_comm 1 j]

private theorem truncStep_eq_stopped {d : ℕ} (Λ : Finset (Fin d → ℤ)) (n : ℕ) :
    ∀ (K : ℕ) (Δ : ℝ≥0) (η : ↥Λ → WithBot ℕ) {v : UnifSample ↥Λ},
      (∀ j : ℕ, 0 < (v j).1) → Tendsto (fun m ↦ arrival unifWaitNN m v) atTop atTop →
      Δ < arrival unifWaitNN K v → truncStep Λ n K Δ η v =
        (stoppedTimeNN Λ n η Δ v, naUnifState Λ η (stoppedTimeNN Λ n η Δ v) v)
  | 0, _, _, _, _, _, hΔ => absurd hΔ (by rw [arrival_zero]; exact not_lt_of_ge bot_le)
  | K + 1, Δ, η, v, hpos, ht, hΔ => by
    dsimp only [truncStep]; by_cases hsup : (n : WithBot ℕ) ≤ Finset.univ.sup η
    · simp only [hsup, ↓reduceIte]
      rw [show stoppedTimeNN Λ n η Δ v = 0 by rw [stoppedTimeNN_def,
        hittingTimeENN_eq_zero_of_le_sup Λ hsup v, min_zero, ENNReal.toNNReal_zero],
        naUnifState_zero_of_pos Λ η (hpos 0) ht]
    · simp only [hsup, ↓reduceIte]
      have hfst := hittingTimeENN_eq_first_add_shift Λ (lt_of_not_ge hsup) ht
      by_cases hwait : Δ < unifWaitNN 0 v
      · have hstop : stoppedTimeNN Λ n η Δ v = Δ := by
          rw [stoppedTimeNN_def, min_eq_left (hfst ▸ (ENNReal.coe_le_coe.mpr hwait.le).trans
            le_self_add), ENNReal.toNNReal_coe]
        simp only [hwait, ↓reduceIte, hstop]; rw [naUnifState_def, unifMarkList_def,
          unifCount_eq_zero_of_lt_firstWait ht hwait, List.ofFn_zero, applyUpdates_nil]
      · simp only [hwait, ↓reduceIte]; have hge : unifWaitNN 0 v ≤ Δ := not_lt.mp hwait
        rw [truncStep_eq_stopped Λ n K _ _ (fun j ↦ shiftUnif_apply 1 v j ▸ hpos (1 + j))
          (tendsto_arrival_shiftUnif_one ht)
          ((tsub_lt_iff_left hge).mpr (arrival_succ_eq_first_add_shift K v ▸ hΔ))]
        have hstop_eq : stoppedTimeNN Λ n η Δ v = unifWaitNN 0 v + stoppedTimeNN Λ n
            (naUpdate (subBoxAdj Λ) (v 0).2 η) (Δ - unifWaitNN 0 v) (shiftUnif 1 v) := by
          rw [stoppedTimeNN_def, hfst, show (Δ : ℝ≥0∞) = (unifWaitNN 0 v : ℝ≥0∞) +
              ((Δ - unifWaitNN 0 v : ℝ≥0) : ℝ≥0∞) from
              by rw [← ENNReal.coe_add, add_tsub_cancel_of_le hge],
            min_add_add_left, ENNReal.toNNReal_add ENNReal.coe_ne_top
              (ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_left _ _)),
            ENNReal.toNNReal_coe, ← stoppedTimeNN_def]
        dsimp only; rw [hstop_eq]; congr 1
        rw [naUnifState_def, naUnifState_def, unifMarkList_firstWait_add_local ht,
          applyUpdates_cons]

private theorem truncStep_prod_measurable {d : ℕ} (Λ : Finset (Fin d → ℤ)) (n : ℕ) :
    ∀ (K : ℕ) (η : ↥Λ → WithBot ℕ),
      Measurable (fun q : ℝ≥0 × UnifSample ↥Λ ↦ (truncStep Λ n K q.1 η q.2).1) ∧
      ∀ c : CapState ↥Λ n, MeasurableSet
        {q : ℝ≥0 × UnifSample ↥Λ | toCapState n (truncStep Λ n K q.1 η q.2).2 = c}
  | 0, η =>
    ⟨measurable_const, fun c ↦ by by_cases hc : toCapState n η = c <;> simp [truncStep, hc]⟩
  | K + 1, η => by
    by_cases hsup : (n : WithBot ℕ) ≤ Finset.univ.sup η
    · have htr (q : ℝ≥0 × UnifSample ↥Λ) : truncStep Λ n (K + 1) q.1 η q.2 = (0, η) := by
        dsimp only [truncStep]; simp only [hsup, ↓reduceIte]
      exact ⟨by simp_rw [htr]; exact measurable_const,
        fun c ↦ by simp_rw [htr]; by_cases hc : toCapState n η = c <;> simp [hc]⟩
    · have hih := fun x : ↥Λ ↦ truncStep_prod_measurable Λ n K (naUpdate (subBoxAdj Λ) x η)
      let φ : ℝ≥0 × UnifSample ↥Λ → ℝ≥0 × UnifSample ↥Λ :=
        fun q ↦ (q.1 - unifWaitNN 0 q.2, shiftUnif 1 q.2)
      have hφ : Measurable φ := (continuous_sub.measurable.comp
        (measurable_fst.prodMk ((measurable_unifWaitNN 0).comp measurable_snd))).prodMk
        ((measurable_shiftUnif 1).comp measurable_snd)
      let E : Set (ℝ≥0 × UnifSample ↥Λ) := {q | q.1 < unifWaitNN 0 q.2}
      let M (x : ↥Λ) : Set (ℝ≥0 × UnifSample ↥Λ) := {q | (q.2 0).2 = x}
      have hE : MeasurableSet E :=
        measurableSet_lt measurable_fst ((measurable_unifWaitNN 0).comp measurable_snd)
      have hM (x : ↥Λ) : MeasurableSet (M x) :=
        (measurable_snd.comp ((measurable_pi_apply 0).comp measurable_snd))
          (measurableSet_singleton x)
      refine ⟨?_, fun c ↦ ?_⟩
      · rw [show (fun q : ℝ≥0 × UnifSample ↥Λ ↦ (truncStep Λ n (K + 1) q.1 η q.2).1) = fun q ↦
            if q.1 < unifWaitNN 0 q.2 then q.1 else unifWaitNN 0 q.2 + ∑ x : ↥Λ,
              if (q.2 0).2 = x then (truncStep Λ n K (φ q).1 (naUpdate (subBoxAdj Λ) x η)
                (φ q).2).1 else 0 from funext fun q ↦ by
            dsimp only [truncStep]; simp only [hsup, ↓reduceIte]; split_ifs with hlt
            exacts [rfl, by rw [Finset.sum_ite_eq Finset.univ (q.2 0).2]; simp [φ]]]
        exact Measurable.ite hE measurable_fst
          (((measurable_unifWaitNN 0).comp measurable_snd).add (Finset.measurable_sum Finset.univ
            fun x _ ↦ Measurable.ite (hM x) ((hih x).1.comp hφ) measurable_const))
      · rw [show {q : ℝ≥0 × UnifSample ↥Λ | toCapState n (truncStep Λ n (K + 1) q.1 η q.2).2 = c}
            = (E ∩ {q | toCapState n η = c}) ∪ (Eᶜ ∩ ⋃ x : ↥Λ, M x ∩ φ ⁻¹' {q' |
              toCapState n (truncStep Λ n K q'.1 (naUpdate (subBoxAdj Λ) x η) q'.2).2 = c})
          from by
            ext q; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff,
              Set.mem_compl_iff, Set.mem_iUnion, Set.mem_preimage, E, M]
            dsimp only [truncStep]; simp only [hsup, ↓reduceIte]
            by_cases hlt : q.1 < unifWaitNN 0 q.2
            · simp only [hlt, ↓reduceIte, true_and, not_true_eq_false, false_and, or_false]
            · simp only [hlt, ↓reduceIte, false_and, not_false_eq_true, true_and, false_or]
              exact ⟨fun hq ↦ ⟨(q.2 0).2, rfl, hq⟩, fun ⟨_, h, hq⟩ ↦ h ▸ hq⟩]
        exact (hE.inter (by by_cases hc : toCapState n η = c <;> simp [hc])).union
          (hE.compl.inter (MeasurableSet.iUnion fun x ↦ (hM x).inter (hφ ((hih x).2 c))))

private noncomputable def psiK {d : ℕ} (Λ : Finset (Fin d → ℤ)) [Nonempty ↥Λ] (n : ℕ)
    (α c : ℝ) (K : ℕ) (Δ : ℝ≥0) (η : ↥Λ → WithBot ℕ) (v : UnifSample ↥Λ) : ℝ :=
  Real.exp (α * (meanHittingTime Λ n (truncStep Λ n K Δ η v).2 - meanHittingTime Λ n η) +
    (α - c) * ((truncStep Λ n K Δ η v).1 : ℝ))

private theorem measurable_psiK {d : ℕ} (Λ : Finset (Fin d → ℤ)) [Nonempty ↥Λ] (n : ℕ)
    (α c : ℝ) (K : ℕ) (η : ↥Λ → WithBot ℕ) :
    Measurable fun q : ℝ≥0 × UnifSample ↥Λ ↦ psiK Λ n α c K q.1 η q.2 := by
  classical
  have hmeas := truncStep_prod_measurable Λ n K η
  have hmean : Measurable fun q : ℝ≥0 × UnifSample ↥Λ ↦
      meanHittingTime Λ n (truncStep Λ n K q.1 η q.2).2 := by
    rw [show (fun q : ℝ≥0 × UnifSample ↥Λ ↦ meanHittingTime Λ n (truncStep Λ n K q.1 η q.2).2) =
        fun q ↦ ∑ s : CapState ↥Λ n, if toCapState n (truncStep Λ n K q.1 η q.2).2 = s then
          meanHittingTime Λ n (capVal s) else 0 from funext fun q ↦ by
      rw [Finset.sum_ite_eq Finset.univ (toCapState n (truncStep Λ n K q.1 η q.2).2)]
      simp [capVal, toCapState_coe, meanHittingTime_capProfile]]
    exact Finset.measurable_sum Finset.univ fun s _ ↦
      Measurable.ite (hmeas.2 s) measurable_const measurable_const
  exact Real.continuous_exp.measurable.comp ((measurable_const.mul
    (hmean.sub measurable_const)).add (measurable_const.mul hmeas.1.coe_nnreal_real))

private theorem exp_incr_le_bound {d : ℕ} (Λ : Finset (Fin d → ℤ)) [Nonempty ↥Λ] (n : ℕ)
    (α c : ℝ) {η g : ↥Λ → WithBot ℕ} (hη : NonemptySupport η) (hg : NonemptySupport g)
    {r Δ : ℝ} (hr0 : 0 ≤ r) (hrΔ : r ≤ Δ) :
    Real.exp (α * (meanHittingTime Λ n g - meanHittingTime Λ n η) + (α - c) * r) ≤
      Real.exp (|α| * (n : ℝ) + |α - c| * Δ) := by
  have hdiff : |meanHittingTime Λ n g - meanHittingTime Λ n η| ≤ (n : ℝ) := abs_le.mpr
    ⟨by linarith [meanHittingTime_nonneg Λ n g, meanHittingTime_le Λ n hη],
      by linarith [meanHittingTime_nonneg Λ n η, meanHittingTime_le Λ n hg]⟩
  exact Real.exp_le_exp.mpr ((le_abs_self _).trans ((abs_add_le _ _).trans
    (by rw [abs_mul, abs_mul, abs_of_nonneg hr0]; gcongr)))

private theorem psiK_le_bound {d : ℕ} (Λ : Finset (Fin d → ℤ)) [Nonempty ↥Λ] (n : ℕ)
    (α c : ℝ) (K : ℕ) (Δ : ℝ≥0) {η : ↥Λ → WithBot ℕ} (hη : NonemptySupport η)
    (v : UnifSample ↥Λ) : psiK Λ n α c K Δ η v ≤ Real.exp (|α| * (n : ℝ) + |α - c| * (Δ : ℝ)) :=
  exp_incr_le_bound Λ n α c hη (truncStep_nonemptySupport Λ n K Δ hη v)
    (NNReal.coe_nonneg _) (NNReal.coe_le_coe.mpr (truncStep_fst_le Λ n K Δ η v))

private theorem measurePreserving_first_shift {V : Type*} [Fintype V] [Nonempty V]
    [MeasurableSpace V] :
    MeasurePreserving (fun v : UnifSample V ↦ (v 0, shiftUnif 1 v)) (unifClockMeasure V)
      ((unifStepMeasure V (Fintype.card V : ℝ)).prod (unifClockMeasure V)) := by
  let _ := isProbabilityMeasure_unifStepMeasure V (r := (Fintype.card V : ℝ))
    (Nat.cast_pos.mpr Fintype.card_pos)
  have h0 : Measurable (fun v : UnifSample V ↦ v 0) := measurable_pi_apply 0
  have h1 : Measurable (shiftUnif (V := V) 1) := measurable_shiftUnif 1
  refine ⟨h0.prodMk h1, ?_⟩
  rw [(indepFun_iff_map_prod_eq_prod_map_map h0.aemeasurable h1.aemeasurable).mp
      ((indepFun_prefix_shiftUnif V 1).comp (measurable_pi_apply (0 : Fin 1)) measurable_id),
    unifClockMeasure_def, Measure.infinitePi_map_eval, ← unifClockMeasure_def,
    (measurePreserving_shiftUnif V 1).map_eq]

private theorem integral_expMeasure_step_bound {N β : ℝ} (hN_pos : 0 < N) (Δ : ℝ≥0)
    {H : ℝ → ℝ} (hH_int : Integrable H (expMeasure N))
    (hH_gt : ∀ s ∈ Set.Ioi (Δ : ℝ), H s = Real.exp ((N - β) * (Δ : ℝ)))
    (hH_le : ∀ s ∈ Set.Ioc (0 : ℝ) (Δ : ℝ), H s ≤ Real.exp ((N - β) * s) * (β / N)) :
    ∫ s, H s ∂(expMeasure N) ≤ 1 := by
  let _ : IsProbabilityMeasure (expMeasure N) := isProbabilityMeasure_expMeasure hN_pos
  have hIoi : ∫ s in Set.Ioi (Δ : ℝ), H s ∂(expMeasure N) = Real.exp (-(β * (Δ : ℝ))) := by
    rw [setIntegral_congr_fun measurableSet_Ioi hH_gt, setIntegral_const, smul_eq_mul,
      measureReal_Ioi_expMeasure hN_pos (Δ : ℝ),
      ite_eq_left_of_eq_true _ _ (eq_true (NNReal.coe_nonneg Δ)), ← Real.exp_add]; congr 1; ring
  have hdens : ∫ s in Set.Iic (Δ : ℝ), H s ∂(expMeasure N) =
      ∫ s in Set.Ioc (0 : ℝ) (Δ : ℝ), N * Real.exp (-(N * s)) * H s := by
    rw [← integral_indicator measurableSet_Iic, integral_expMeasure_eq_integral_Ioi hN_pos,
      show (fun s : ℝ ↦ (N * Real.exp (-(N * s))) • (Set.Iic (Δ : ℝ)).indicator H s) =
        (Set.Iic (Δ : ℝ)).indicator (fun s ↦ N * Real.exp (-(N * s)) * H s) from funext fun s ↦
          by by_cases hs : s ∈ Set.Iic (Δ : ℝ) <;> simp [hs, smul_eq_mul],
      setIntegral_indicator measurableSet_Iic, Set.Ioi_inter_Iic]
  have hcont : Continuous fun s : ℝ ↦ β * Real.exp (-(β * s)) :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg)
  have hint_ioi := (integrable_expMeasure_iff_integrableOn_Ioi hN_pos H).mp hH_int
  simp only [smul_eq_mul] at hint_ioi
  have hmono : ∫ s in Set.Ioc (0 : ℝ) (Δ : ℝ), N * Real.exp (-(N * s)) * H s ≤
      ∫ s in Set.Ioc (0 : ℝ) (Δ : ℝ), β * Real.exp (-(β * s)) :=
    setIntegral_mono_on (hint_ioi.mono_set Set.Ioc_subset_Ioi_self)
      (hcont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self) measurableSet_Ioc
      fun s hs ↦ (mul_le_mul_of_nonneg_left (hH_le s hs) (by positivity)).trans_eq (by
        have hN_ne := hN_pos.ne'; field_simp
        rw [mul_right_comm _ β, ← Real.exp_add, mul_comm _ β]; congr 2; ring)
  have hftc : ∫ s in Set.Ioc (0 : ℝ) (Δ : ℝ), β * Real.exp (-(β * s)) =
      1 - Real.exp (-(β * (Δ : ℝ))) := by
    rw [← intervalIntegral.integral_of_le (NNReal.coe_nonneg Δ),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ ((Real.hasDerivAt_exp _).comp s
        ((hasDerivAt_id' s).const_mul β).fun_neg).fun_neg.congr_deriv (by ring))
        (hcont.intervalIntegrable 0 (Δ : ℝ))]
    simp only [Function.comp_apply, mul_zero, neg_zero, Real.exp_zero]; ring
  rw [← setIntegral_univ (f := H) (μ := expMeasure N), ← Set.Iic_union_Ioi (a := (Δ : ℝ)),
    setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hH_int.integrableOn hH_int.integrableOn, hIoi, hdens]
  linarith [hmono.trans_eq hftc]

private theorem integral_psiK_le_one {d : ℕ} (Λ : Finset (Fin d → ℤ)) [Nonempty ↥Λ] (n : ℕ)
    {α c : ℝ}
    (hgen : ∀ η : ↥Λ → WithBot ℕ, NonemptySupport η → Finset.univ.sup η < (n : WithBot ℕ) →
      ∑ x : ↥Λ, (Real.exp (-α * jumpDelta Λ n η x) - 1) ≤ -(α - c)) :
    ∀ (K : ℕ) (Δ : ℝ≥0) (η : ↥Λ → WithBot ℕ), NonemptySupport η →
      ∫ v, psiK Λ n α c K Δ η v ∂(unifClockMeasure ↥Λ) ≤ 1
  | 0, Δ, η, _ => by
    rw [show (fun v : UnifSample ↥Λ ↦ psiK Λ n α c 0 Δ η v) = fun _ ↦ 1 from
      funext fun _ ↦ by simp [psiK, truncStep]]
    simp [integral_const, probReal_univ]
  | K + 1, Δ, η, hη => by
    by_cases hsup : (n : WithBot ℕ) ≤ Finset.univ.sup η
    · rw [show (fun v : UnifSample ↥Λ ↦ psiK Λ n α c (K + 1) Δ η v) = fun _ ↦ 1 from
        funext fun _ ↦ (by dsimp only [psiK, truncStep]
                           rw [ite_eq_left_of_eq_true _ _ (eq_true hsup)]; simp)]
      simp [integral_const, probReal_univ]
    · have hlt_sup : Finset.univ.sup η < (n : WithBot ℕ) := lt_of_not_ge hsup
      let N : ℝ := (Fintype.card ↥Λ : ℝ); have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
      let _ := isProbabilityMeasure_unifStepMeasure ↥Λ hN_pos
      let _ : IsProbabilityMeasure (expMeasure N) := isProbabilityMeasure_expMeasure hN_pos
      let δ (x : ↥Λ) (w : ℝ≥0) : ℝ := α * (meanHittingTime Λ n
        (naUpdate (subBoxAdj Λ) x η) - meanHittingTime Λ n η) + (α - c) * (w : ℝ)
      let stepPsi : (ℝ × ↥Λ) × UnifSample ↥Λ → ℝ := fun z ↦
        if Δ < Real.toNNReal z.1.1 then Real.exp ((α - c) * (Δ : ℝ))
        else Real.exp (δ z.1.2 (Real.toNNReal z.1.1)) *
          psiK Λ n α c K (Δ - Real.toNNReal z.1.1) (naUpdate (subBoxAdj Λ) z.1.2 η) z.2
      have hcomp_eq (v : UnifSample ↥Λ) :
          psiK Λ n α c (K + 1) Δ η v = stepPsi (v 0, shiftUnif 1 v) := by
        dsimp only [psiK, truncStep, stepPsi, δ]; simp only [hsup, ↓reduceIte]
        by_cases hlt : Δ < unifWaitNN 0 v
        · rw [unifWaitNN_apply] at hlt; simp [hlt]
        · simp only [show ¬ Δ < Real.toNNReal (v 0).1 from unifWaitNN_apply 0 v ▸ hlt,
            ↓reduceIte, unifWaitNN_apply, NNReal.coe_add, ← Real.exp_add]; congr 1; ring
      have hstep_meas : Measurable stepPsi := by
        have hw : Measurable fun z : (ℝ × ↥Λ) × UnifSample ↥Λ ↦ Real.toNNReal z.1.1 :=
          (measurable_fst.comp measurable_fst).real_toNNReal
        rw [show stepPsi = fun z ↦ if Δ < Real.toNNReal z.1.1 then Real.exp ((α - c) * (Δ : ℝ))
            else ∑ x : ↥Λ, if z.1.2 = x then Real.exp (δ x (Real.toNNReal z.1.1)) * psiK Λ n α c
              K (Δ - Real.toNNReal z.1.1) (naUpdate (subBoxAdj Λ) x η) z.2 else 0 from
          funext fun z ↦ by
            dsimp only [stepPsi]; split_ifs
            exacts [rfl, by rw [Finset.sum_ite_eq Finset.univ z.1.2]; simp]]
        exact Measurable.ite (measurableSet_lt measurable_const hw) measurable_const
          (Finset.measurable_sum Finset.univ fun x _ ↦ Measurable.ite
            ((measurable_snd.comp measurable_fst) (measurableSet_singleton x))
            ((Real.continuous_exp.measurable.comp (measurable_const.add
              (measurable_const.mul hw.coe_nnreal_real))).mul ((measurable_psiK Λ n α c K
                (naUpdate (subBoxAdj Λ) x η)).comp ((continuous_sub.measurable.comp
                  (measurable_const.prodMk hw)).prodMk measurable_snd))) measurable_const)
      have hstep_int :
          Integrable stepPsi ((unifStepMeasure ↥Λ N).prod (unifClockMeasure ↥Λ)) := by
        refine Integrable.of_bound hstep_meas.aestronglyMeasurable
          (Real.exp (2 * (|α| * (n : ℝ) + |α - c| * (Δ : ℝ)))) (Eventually.of_forall fun z ↦ ?_)
        rw [Real.norm_of_nonneg (by dsimp only [stepPsi, psiK]; split_ifs <;> positivity)]
        dsimp only [stepPsi]; split_ifs with hlt
        · refine Real.exp_le_exp.mpr ?_
          linarith [(le_abs_self ((α - c) * (Δ : ℝ))).trans_eq
            (by rw [abs_mul, abs_of_nonneg (NNReal.coe_nonneg Δ)]),
            show (0 : ℝ) ≤ |α| * (n : ℝ) by positivity,
            show (0 : ℝ) ≤ |α - c| * (Δ : ℝ) by positivity]
        · have hηx := nonemptySupport_naUpdate (subBoxAdj Λ) z.1.2 hη
          have h1 := exp_incr_le_bound Λ n α c hη hηx (NNReal.coe_nonneg _)
            (NNReal.coe_le_coe.mpr (not_lt.mp hlt))
          have h2 := (psiK_le_bound Λ n α c K (Δ - Real.toNNReal z.1.1) hηx z.2).trans
            (Real.exp_le_exp.mpr (add_le_add le_rfl (mul_le_mul_of_nonneg_left
              (NNReal.coe_le_coe.mpr tsub_le_self) (abs_nonneg _))))
          exact (mul_le_mul h1 h2 (by dsimp only [psiK]; positivity)
            (Real.exp_pos _).le).trans_eq (by rw [← Real.exp_add, two_mul])
      let H : ℝ → ℝ := fun s ↦ ∫ x : ↥Λ,
        (∫ v', stepPsi ((s, x), v') ∂(unifClockMeasure ↥Λ)) ∂(PMF.uniformFintype ↥Λ).toMeasure
      have hstep_int' : Integrable stepPsi (((expMeasure N).prod
          (PMF.uniformFintype ↥Λ).toMeasure).prod (unifClockMeasure ↥Λ)) := by
        rwa [← unifStepMeasure_def]
      have hint_eq : ∫ v, psiK Λ n α c (K + 1) Δ η v ∂(unifClockMeasure ↥Λ) =
          ∫ s, H s ∂(expMeasure N) := by
        simp_rw [hcomp_eq]; rw [← integral_map_of_stronglyMeasurable
          (measurePreserving_first_shift (V := ↥Λ)).measurable hstep_meas.stronglyMeasurable,
          (measurePreserving_first_shift (V := ↥Λ)).map_eq, show (Fintype.card ↥Λ : ℝ) = N from
          rfl, integral_prod _ hstep_int, unifStepMeasure_def,
          integral_prod _ hstep_int'.integral_prod_left]
      have hH_formula (s : ℝ) : H s =
          N⁻¹ * ∑ x : ↥Λ, ∫ v', stepPsi ((s, x), v') ∂(unifClockMeasure ↥Λ) := by
        dsimp only [H]; rw [integral_fintype Integrable.of_finite]
        simp_rw [smul_eq_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_; congr 1
        rw [Measure.real_def, PMF.toMeasure_apply_singleton _ x (measurableSet_singleton x),
          PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
      let β : ℝ := N - (α - c)
      have hH_gt : ∀ s ∈ Set.Ioi (Δ : ℝ), H s = Real.exp ((N - β) * (Δ : ℝ)) := fun s hs ↦ by
        have hlt := Real.lt_toNNReal_iff_coe_lt.mpr hs; rw [hH_formula s]
        simp_rw [show ∀ x : ↥Λ, ∫ v', stepPsi ((s, x), v') ∂(unifClockMeasure ↥Λ) =
          Real.exp ((α - c) * (Δ : ℝ)) from fun x ↦ by simp [stepPsi, hlt, integral_const,
            probReal_univ], Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have hN_ne := hN_pos.ne'; rw [show N - β = α - c by dsimp only [β]; ring]
        change N⁻¹ * (N * Real.exp ((α - c) * (Δ : ℝ))) = _; field_simp
      have hgen_sum : ∑ x : ↥Λ, Real.exp (-α * jumpDelta Λ n η x) ≤ β := by
        have hg := hgen η hη hlt_sup
        simp_rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          mul_one] at hg
        dsimp only [β]; linarith
      have hH_le : ∀ s ∈ Set.Ioc (0 : ℝ) (Δ : ℝ),
          H s ≤ Real.exp ((N - β) * s) * (β / N) := fun s ⟨hs0, hsΔ⟩ ↦ by
        have hnot : ¬ Δ < Real.toNNReal s := not_lt.mpr (Real.toNNReal_le_iff_le_coe.mpr hsΔ)
        have hcoe : (Real.toNNReal s : ℝ) = s := Real.coe_toNNReal s hs0.le; rw [hH_formula s]
        have hterm (x : ↥Λ) : ∫ v', stepPsi ((s, x), v') ∂(unifClockMeasure ↥Λ) ≤
            Real.exp ((α - c) * s) * Real.exp (-α * jumpDelta Λ n η x) := by
          rw [show (fun v' ↦ stepPsi ((s, x), v')) = fun v' ↦
              Real.exp ((α - c) * s - α * jumpDelta Λ n η x) *
                psiK Λ n α c K (Δ - Real.toNNReal s) (naUpdate (subBoxAdj Λ) x η) v' from
            funext fun v' ↦ by
              dsimp only [stepPsi, δ]; simp only [hnot, ↓reduceIte, hcoe, jumpDelta_def]
              congr 2; ring, integral_const_mul]
          simpa [sub_eq_add_neg, Real.exp_add, neg_mul] using mul_le_mul_of_nonneg_left
            (integral_psiK_le_one Λ n hgen K (Δ - Real.toNNReal s) (naUpdate (subBoxAdj Λ) x η)
              (nonemptySupport_naUpdate (subBoxAdj Λ) x hη))
            (Real.exp_pos ((α - c) * s - α * jumpDelta Λ n η x)).le
        refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ ↦ hterm x)
          (by positivity)).trans ?_
        rw [← Finset.mul_sum, mul_left_comm, div_eq_inv_mul,
          show α - c = N - β by dsimp only [β]; ring]; gcongr
      exact hint_eq.symm ▸ integral_expMeasure_step_bound hN_pos Δ
        hstep_int'.integral_prod_left.integral_prod_left hH_gt hH_le

/-- **Single-interval exponential increment bound**: if `α, c` satisfy the generator drift
inequality on every nonempty-support profile with maximum height `< n`, then for any
nonempty-support profile `η` and any time increment `Δ : ℝ≥0`, the expected exponential
increment over `[0, Δ ∧ T_n(η)]` is at most `1`. -/
theorem integral_expIncrement_le_one {d : ℕ} (Λ : Finset (Fin d → ℤ)) [Nonempty ↥Λ] (n : ℕ)
    {α c : ℝ}
    (hgen : ∀ η : ↥Λ → WithBot ℕ, NonemptySupport η → Finset.univ.sup η < (n : WithBot ℕ) →
      ∑ x : ↥Λ, (Real.exp (-α * jumpDelta Λ n η x) - 1) ≤ -(α - c))
    {η : ↥Λ → WithBot ℕ} (hη : NonemptySupport η) (Δ : ℝ≥0) :
    ∫ v, Real.exp (α * (meanHittingTime Λ n (naUnifState Λ η (stoppedTimeNN Λ n η Δ v) v) -
        meanHittingTime Λ n η) + (α - c) * stoppedHittingTime Λ n η Δ v)
      ∂(unifClockMeasure ↥Λ) ≤ 1 := by
  let g : UnifSample ↥Λ → ℝ := fun v ↦
    Real.exp (α * (meanHittingTime Λ n (naUnifState Λ η (stoppedTimeNN Λ n η Δ v) v) -
      meanHittingTime Λ n η) + (α - c) * stoppedHittingTime Λ n η Δ v)
  have hae_lim : ∀ᵐ v ∂(unifClockMeasure ↥Λ),
      Tendsto (fun K ↦ psiK Λ n α c K Δ η v) atTop (𝓝 (g v)) := by
    filter_upwards [ae_pos_unifClockMeasure ↥Λ, ae_tendsto_unifArrival ↥Λ] with v hpos ht
    refine tendsto_const_nhds.congr'
      (Eventually.mono ((tendsto_atTop.mp ht) (Δ + 1)) fun K hK ↦ ?_)
    dsimp only [psiK, g]
    rw [truncStep_eq_stopped Λ n K Δ η hpos ht (lt_of_lt_of_le (lt_add_one Δ) hK),
      stoppedHittingTime_def]
  exact le_of_tendsto (tendsto_integral_of_dominated_convergence
    (fun _ ↦ Real.exp (|α| * (n : ℝ) + |α - c| * (Δ : ℝ)))
    (fun K ↦ ((measurable_psiK Λ n α c K η).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable) (integrable_const _)
    (fun K ↦ Eventually.of_forall fun v ↦ by
      rw [Real.norm_of_nonneg (by exact (Real.exp_pos _).le)]
      exact psiK_le_bound Λ n α c K Δ hη v) hae_lim)
    (Eventually.of_forall fun K ↦ integral_psiK_le_one Λ n hgen K Δ η hη)

end IncrementBound

/-! ### Supermartingale property and algebraic specializations -/

section SupermartingaleSection

private theorem stoppedTimeNN_add_of_lt {d : ℕ} (Λ : Finset (Fin d → ℤ)) [Nonempty ↥Λ] (n : ℕ)
    (f : ↥Λ → WithBot ℕ) {s Δ : ℝ≥0} {u : UnifSample ↥Λ}
    (ht : Tendsto (fun m ↦ arrival unifWaitNN m u) atTop atTop)
    (hs_lt : (s : ℝ≥0∞) < hittingTimeENN Λ n f u) :
    stoppedTimeNN Λ n f (s + Δ) u =
      s + stoppedTimeNN Λ n (capVal (toCapState n (naUnifState Λ f s u))) Δ
        (unifShiftAtTime s u) := by
  let c₀ := toCapState n (naUnifState Λ f s u); let u' := unifShiftAtTime s u
  have hiff (r : ℝ≥0) : hittingTimeENN Λ n f u ≤ ((s + r : ℝ≥0) : ℝ≥0∞) ↔
      hittingTimeENN Λ n (capVal c₀) u' ≤ (r : ℝ≥0∞) := by
    rw [hittingTimeENN_le_iff, hittingTimeENN_le_iff, naUnifState_def, unifMarkList_add_eq ht,
      applyUpdates_append, ← le_sup_capProfile_iff n Finset.univ_nonempty,
      capProfile_applyUpdates, show capProfile n (applyUpdates (subBoxAdj Λ)
        (unifMarkList s u) f) = capVal c₀ by rw [← naUnifState_def, capVal_toCapState],
      ← naUnifState_def, le_sup_capProfile_iff n Finset.univ_nonempty]
  have hchar (r : ℝ≥0) :
      stoppedTimeNN Λ n f (s + Δ) u ≤ s + r ↔ stoppedTimeNN Λ n (capVal c₀) Δ u' ≤ r := by
    rw [stoppedTimeNN_def, stoppedTimeNN_def, ← ENNReal.coe_le_coe, ENNReal.coe_toNNReal
        (ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_left _ _)), ← ENNReal.coe_le_coe,
      ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_left _ _)), min_le_iff,
      min_le_iff, ENNReal.coe_le_coe, ENNReal.coe_le_coe, add_le_add_iff_left, hiff r]
  have hs_le : s ≤ stoppedTimeNN Λ n f (s + Δ) u := by
    rw [stoppedTimeNN_def, ← ENNReal.toNNReal_coe s]
    exact ENNReal.toNNReal_mono (ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_left _ _))
      (le_min (ENNReal.coe_le_coe.mpr le_self_add) hs_lt.le)
  exact le_antisymm ((hchar _).mpr le_rfl)
    ((le_tsub_iff_left hs_le).mp ((hchar _).mp (by rw [add_tsub_cancel_of_le hs_le])))

/-- **Exponential supermartingale property**: under the generator drift inequality on all
nonempty-support profiles below height `n`, `expSupermartingale Λ n f α c` is a supermartingale
with respect to `clockFiltration ↥Λ`. -/
theorem supermartingale_expSupermartingale {d : ℕ} (Λ : Finset (Fin d → ℤ)) [Nonempty ↥Λ]
    (n : ℕ) {f : ↥Λ → WithBot ℕ} (hf : NonemptySupport f) {α c : ℝ}
    (hgen : ∀ η : ↥Λ → WithBot ℕ, NonemptySupport η → Finset.univ.sup η < (n : WithBot ℕ) →
      ∑ x : ↥Λ, (Real.exp (-α * jumpDelta Λ n η x) - 1) ≤ -(α - c)) :
    Supermartingale (expSupermartingale Λ n f α c) (clockFiltration ↥Λ)
      (unifClockMeasure ↥Λ) := by
  classical
  let μ := unifClockMeasure ↥Λ; let ℱ := clockFiltration ↥Λ
  have hadp := stronglyAdapted_expSupermartingale Λ n f α c
  have hint (t : ℝ≥0) : Integrable (expSupermartingale Λ n f α c t) μ :=
    integrable_expSupermartingale Λ n hf α c t
  have hset_le : ∀ s t : ℝ≥0, s ≤ t → ∀ A : Set (UnifSample ↥Λ), MeasurableSet[ℱ s] A →
      ∫ u in A, expSupermartingale Λ n f α c t u ∂μ ≤
        ∫ u in A, expSupermartingale Λ n f α c s u ∂μ := by
    intro s t hst A hA
    have hA_amb : MeasurableSet A := ℱ.le s A hA
    rw [clockFiltration_apply] at hA; obtain ⟨A₀, hA₀_meas, hA_eq⟩ := hA
    let Δ : ℝ≥0 := t - s; have ht_eq : t = s + Δ := (add_tsub_cancel_of_le hst).symm
    let B : Set (UnifSample ↥Λ) := {u | hittingTimeENN Λ n f u ≤ (s : ℝ≥0∞)}
    let D : CapState ↥Λ n → Set (UnifSample ↥Λ) := fun c₀ ↦
      {u | (s : ℝ≥0∞) < hittingTimeENN Λ n f u} ∩ {u | toCapState n (naUnifState Λ f s u) = c₀}
    have hB_amb : MeasurableSet B := by
      rw [show B = {u | naUnifState Λ f s u ∈ {g | (n : WithBot ℕ) ≤ Finset.univ.sup g}} by
        ext u; simp [B, hittingTimeENN_le_iff]]
      exact measurableSet_naUnifState Λ f s _
    have hD_trunc (c₀ : CapState ↥Λ n) : unifTruncateAtTime s ⁻¹' D c₀ = D c₀ := by
      ext u; simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq, D]
      simp_rw [← not_le, hittingTimeENN_le_iff, naUnifState_def,
        unifMarkList_unifTruncateAtTime_of_le le_rfl]
    have hD_amb (c₀ : CapState ↥Λ n) : MeasurableSet (D c₀) :=
      ((measurable_hittingTimeENN Λ n f) measurableSet_Ioi).inter
        (measurableSet_naUnifState Λ f s {g | toCapState n g = c₀})
    have hpart_split (g : UnifSample ↥Λ → ℝ) (hg : Integrable g μ) : ∫ u in A, g u ∂μ =
        (∫ u in A ∩ B, g u ∂μ) + ∑ c₀ : CapState ↥Λ n, ∫ u in A ∩ D c₀, g u ∂μ := by
      have hind_eq (u : UnifSample ↥Λ) : A.indicator g u =
          (A ∩ B).indicator g u + ∑ c₀ : CapState ↥Λ n, (A ∩ D c₀).indicator g u := by
        by_cases huA : u ∈ A
        · by_cases huB : u ∈ B
          · have hnotD : ∀ c₀, u ∉ A ∩ D c₀ := fun c₀ ⟨_, huD⟩ ↦
              not_lt.mpr (show hittingTimeENN Λ n f u ≤ s from huB) huD.1
            simp [huA, huB, hnotD]
          · have hs_lt : (s : ℝ≥0∞) < hittingTimeENN Λ n f u := lt_of_not_ge huB
            rw [Set.indicator_of_mem huA, Set.indicator_of_notMem (fun h : u ∈ A ∩ B ↦ huB h.2),
              zero_add, Finset.sum_eq_single (toCapState n (naUnifState Λ f s u))]
            · exact (Set.indicator_of_mem (⟨huA, hs_lt, rfl⟩ : u ∈ A ∩ D _) g).symm
            · intro c₀ _ hne; rw [Set.indicator_of_notMem]; rintro ⟨_, huD⟩; exact hne huD.2.symm
            · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem
        · simp [huA]
      rw [← integral_indicator hA_amb, integral_congr_ae (Eventually.of_forall hind_eq),
        integral_add (hg.indicator (hA_amb.inter hB_amb))
          (integrable_finsetSum Finset.univ fun c₀ _ ↦ hg.indicator (hA_amb.inter (hD_amb c₀))),
        integral_finsetSum Finset.univ fun c₀ _ ↦ hg.indicator (hA_amb.inter (hD_amb c₀)),
        integral_indicator (hA_amb.inter hB_amb)]
      congr 1; exact Finset.sum_congr rfl fun c₀ _ ↦ integral_indicator (hA_amb.inter (hD_amb c₀))
    have hB_eq : ∫ u in A ∩ B, expSupermartingale Λ n f α c t u ∂μ =
        ∫ u in A ∩ B, expSupermartingale Λ n f α c s u ∂μ := by
      refine setIntegral_congr_fun (hA_amb.inter hB_amb) fun u ⟨_, huB⟩ ↦ ?_
      rw [expSupermartingale_apply, expSupermartingale_apply, remainingTimeMartingale_def,
        remainingTimeMartingale_def, condRemainingTime_def, condRemainingTime_def,
        stoppedHittingTime_def, stoppedHittingTime_def, show stoppedTimeNN Λ n f t u =
          stoppedTimeNN Λ n f s u by rw [stoppedTimeNN_def, stoppedTimeNN_def,
            min_eq_right (huB.trans (ENNReal.coe_le_coe.mpr hst)), min_eq_right huB]]
    have hD_le (c₀ : CapState ↥Λ n) :
        ∫ u in A ∩ D c₀, expSupermartingale Λ n f α c t u ∂μ ≤
          ∫ u in A ∩ D c₀, expSupermartingale Λ n f α c s u ∂μ := by
      by_cases hne : (D c₀).Nonempty
      · obtain ⟨u₀, _, hu₀c⟩ := hne
        have hc₀ : NonemptySupport (capVal c₀) := by
          rw [← hu₀c, capVal_toCapState, nonemptySupport_capProfile, naUnifState_def]
          exact nonemptySupport_applyUpdates (subBoxAdj Λ) _ hf
        let Y := expSupermartingale Λ n (capVal c₀) α c Δ
        have hY_meas : Measurable Y := ((stronglyAdapted_expSupermartingale Λ n (capVal c₀)
          α c Δ).mono ((clockFiltration ↥Λ).le Δ)).measurable
        have hX_eq_trunc : (A ∩ D c₀).indicator (expSupermartingale Λ n f α c s) =
            ((A₀ ∩ D c₀).indicator (expSupermartingale Λ n f α c s)) ∘
              unifTruncateAtTime s := funext fun u ↦ by
          have hmem : u ∈ A ∩ D c₀ ↔ unifTruncateAtTime s u ∈ A₀ ∩ D c₀ := by
            nth_rw 1 [← hA_eq, ← hD_trunc c₀]; simp only [Set.mem_inter_iff, Set.mem_preimage]
          by_cases hu : u ∈ A ∩ D c₀
          · rw [Set.indicator_of_mem hu, Function.comp_apply, Set.indicator_of_mem (hmem.mp hu),
              expSupermartingale_unifTruncateAtTime]
          · rw [Set.indicator_of_notMem hu, Function.comp_apply,
              Set.indicator_of_notMem (fun h ↦ hu (hmem.mpr h))]
        have hg1_meas : Measurable ((A₀ ∩ D c₀).indicator (expSupermartingale Λ n f α c s)) :=
          ((stronglyAdapted_expSupermartingale Λ n f α c s).mono
            ((clockFiltration ↥Λ).le s)).measurable.indicator (hA₀_meas.inter (hD_amb c₀))
        have hmul_eq := (hX_eq_trunc.symm ▸ (indepFun_unifTruncate_shift ↥Λ s).comp hg1_meas
          hY_meas).integral_fun_mul_eq_mul_integral
          ((hint s).indicator (hA_amb.inter (hD_amb c₀))).aestronglyMeasurable
          (((measurePreserving_unifShiftAtTime ↥Λ s).integrable_comp hY_meas.aestronglyMeasurable
            ).mpr (integrable_expSupermartingale Λ n hc₀ α c Δ)).aestronglyMeasurable
        dsimp only [Function.comp_apply] at hmul_eq
        have hY_le : ∫ u, Y (unifShiftAtTime s u) ∂μ ≤ 1 := by
          have hmp := measurePreserving_unifShiftAtTime ↥Λ s; dsimp only [μ]
          rw [← integral_map_of_stronglyMeasurable hmp.measurable hY_meas.stronglyMeasurable,
            hmp.map_eq]; simp_rw [Y, expSupermartingale_eq_exp_increment]
          exact integral_expIncrement_le_one Λ n hgen hc₀ Δ
        have hprod_le := (mul_le_mul_of_nonneg_left hY_le (setIntegral_nonneg (μ := μ)
          (f := expSupermartingale Λ n f α c s) (hA_amb.inter (hD_amb c₀)) fun _ _ ↦
            (Real.exp_pos _).le)).trans_eq (mul_one _)
        nth_rw 1 [← integral_indicator (hA_amb.inter (hD_amb c₀))] at hprod_le
        rw [← hmul_eq] at hprod_le
        refine le_trans (le_of_eq ?_) hprod_le
        rw [← integral_indicator (hA_amb.inter (hD_amb c₀))]; refine integral_congr_ae ?_
        filter_upwards [ae_tendsto_unifArrival ↥Λ] with u ht
        by_cases hu : u ∈ A ∩ D c₀
        · have ⟨_, hs_lt, hcap_eq⟩ := hu
          let u' := unifShiftAtTime s u; let τ' := stoppedTimeNN Λ n (capVal c₀) Δ u'
          have hstop_s : stoppedTimeNN Λ n f s u = s := by
            rw [stoppedTimeNN_def, min_eq_left hs_lt.le, ENNReal.toNNReal_coe]
          have hstop_t : stoppedTimeNN Λ n f t u = s + τ' := by
            rw [ht_eq, stoppedTimeNN_add_of_lt Λ n f ht hs_lt, hcap_eq]
          have hmean_t : meanHittingTime Λ n (naUnifState Λ f (stoppedTimeNN Λ n f t u) u) =
              meanHittingTime Λ n (naUnifState Λ (capVal c₀) τ' u') := by
            rw [← meanHittingTime_capProfile Λ n, hstop_t, naUnifState_def,
              unifMarkList_add_eq ht, applyUpdates_append, capProfile_applyUpdates,
              show capProfile n (applyUpdates (subBoxAdj Λ) (unifMarkList s u) f) = capVal c₀ by
                rw [← naUnifState_def, ← capVal_toCapState n, hcap_eq],
              ← naUnifState_def, meanHittingTime_capProfile]
          have hmean_s : meanHittingTime Λ n (naUnifState Λ f (stoppedTimeNN Λ n f s u) u) =
              meanHittingTime Λ n (capVal c₀) := by
            rw [hstop_s, ← meanHittingTime_capProfile Λ n, ← capVal_toCapState n, hcap_eq]
          dsimp only [Y]; rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu,
            expSupermartingale_eq_exp_increment, expSupermartingale_eq_exp_increment,
            expSupermartingale_eq_exp_increment, ← Real.exp_add]; congr 1
          rw [hmean_t, hmean_s, stoppedHittingTime_def, hstop_t, NNReal.coe_add,
            stoppedHittingTime_def, hstop_s, stoppedHittingTime_def]; ring
        · rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem hu, zero_mul]
      · simp_rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.inter_empty, setIntegral_empty, le_rfl]
    rw [hpart_split _ (hint t), hpart_split _ (hint s), hB_eq]
    exact add_le_add_right (Finset.sum_le_sum fun c₀ _ ↦ hD_le c₀) _
  simpa only [neg_neg] using (submartingale_of_setIntegral_le hadp.neg (fun t ↦ (hint t).neg)
    fun s t hst A hA ↦ by
      simpa only [Pi.neg_apply, integral_neg, neg_le_neg_iff] using hset_le s t hst A hA).neg

private theorem integral_expSupermartingale_le_one {d : ℕ} (Λ : Finset (Fin d → ℤ)) [Nonempty ↥Λ]
    (n : ℕ) {f : ↥Λ → WithBot ℕ} (hf : NonemptySupport f) {α c : ℝ}
    (hgen : ∀ η : ↥Λ → WithBot ℕ, NonemptySupport η → Finset.univ.sup η < (n : WithBot ℕ) →
      ∑ x : ↥Λ, (Real.exp (-α * jumpDelta Λ n η x) - 1) ≤ -(α - c)) (t : ℝ≥0) :
    ∫ u, expSupermartingale Λ n f α c t u ∂(unifClockMeasure ↥Λ) ≤ 1 := by
  have hle := (supermartingale_expSupermartingale Λ n hf hgen).setIntegral_le (zero_le (a := t))
    MeasurableSet.univ
  rw [setIntegral_univ, setIntegral_univ] at hle
  have hae : expSupermartingale Λ n f α c 0 =ᵐ[unifClockMeasure ↥Λ] fun _ ↦ 1 := by
    filter_upwards [ae_pos_unifClockMeasure ↥Λ, ae_tendsto_unifArrival ↥Λ] with u hpos ht
    rw [expSupermartingale_apply, remainingTimeMartingale_def, condRemainingTime_def,
      stoppedHittingTime_def, nonpos_iff_eq_zero.mp (stoppedTimeNN_le Λ n f 0 u),
      naUnifState_zero_of_pos Λ f (hpos 0) ht]; simp
  exact hle.trans_eq (by rw [integral_congr_ae hae, integral_const, probReal_univ]; simp)

private theorem exp_neg_sub_one_add_le_sq_div_two {y : ℝ} (hy : 0 ≤ y) :
    Real.exp (-y) - 1 + y ≤ y ^ 2 / 2 := by
  let φ : ℝ → ℝ := fun x ↦ x ^ 2 / 2 + 1 - x - Real.exp (-x)
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) y, HasDerivAt φ (x - 1 + Real.exp (-x)) x := fun x _ ↦
    (((((hasDerivAt_pow 2 x).div_const 2).add_const 1).fun_sub (hasDerivAt_id x)).fun_sub
      ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_id x).fun_neg)).congr_deriv (by ring)
  have hnonneg : 0 ≤ ∫ x in (0 : ℝ)..y, (x - 1 + Real.exp (-x)) :=
    intervalIntegral.integral_nonneg hy fun x _ ↦ by linarith [Real.add_one_le_exp (-x)]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (((continuous_id.sub
    continuous_const).add (Real.continuous_exp.comp continuous_neg)).intervalIntegrable 0 y),
    show φ 0 = 0 by norm_num [φ], sub_zero] at hnonneg
  dsimp only [φ] at hnonneg; linarith

private theorem hgen_upper {d : ℕ} (Λ : Finset (Fin d → ℤ)) [Nonempty ↥Λ] (n : ℕ)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    ∀ η : ↥Λ → WithBot ℕ, NonemptySupport η → Finset.univ.sup η < (n : WithBot ℕ) →
      ∑ x : ↥Λ, (Real.exp (-lam * jumpDelta Λ n η x) - 1) ≤ -(lam - lam ^ 2 / 2) := by
  intro η hη hsup
  have hterm (x : ↥Λ) : Real.exp (-lam * jumpDelta Λ n η x) - 1 ≤
      -lam * jumpDelta Λ n η x + (lam ^ 2 / 2) * (jumpDelta Λ n η x) ^ 2 := by
    have hle := exp_neg_sub_one_add_le_sq_div_two (mul_nonneg hlam (jumpDelta_nonneg Λ n hη x))
    rw [← neg_mul] at hle; linarith [show (lam * jumpDelta Λ n η x) ^ 2 / 2 =
      (lam ^ 2 / 2) * (jumpDelta Λ n η x) ^ 2 by ring]
  have hsum_sq : ∑ x : ↥Λ, (jumpDelta Λ n η x) ^ 2 ≤ 1 :=
    (Finset.sum_le_sum fun x _ ↦ by
      obtain ⟨h0, h1⟩ := jumpDelta_mem_Icc Λ hη hsup x; nlinarith).trans_eq
        (sum_jumpDelta_eq_one Λ hη hsup)
  refine (Finset.sum_le_sum fun x _ ↦ hterm x).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_jumpDelta_eq_one Λ hη hsup]
  nlinarith [sq_nonneg lam]

private theorem hgen_lower {d : ℕ} (Λ : Finset (Fin d → ℤ)) [Nonempty ↥Λ] (n : ℕ) (theta : ℝ) :
    ∀ η : ↥Λ → WithBot ℕ, NonemptySupport η → Finset.univ.sup η < (n : WithBot ℕ) →
      ∑ x : ↥Λ, (Real.exp (-(-theta) * jumpDelta Λ n η x) - 1) ≤
        -(-theta - (Real.exp theta - 1 - theta)) := by
  intro η hη hsup
  have hterm (x : ↥Λ) : Real.exp (theta * jumpDelta Λ n η x) - 1 ≤
      jumpDelta Λ n η x * (Real.exp theta - 1) := by
    obtain ⟨h0, h1⟩ := jumpDelta_mem_Icc Λ hη hsup x
    have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ theta)
      (sub_nonneg.mpr h1) h0 (by ring)
    rw [show (1 - jumpDelta Λ n η x) • (0 : ℝ) + jumpDelta Λ n η x • theta =
      theta * jumpDelta Λ n η x by simp [smul_eq_mul, mul_comm], smul_eq_mul, smul_eq_mul,
      Real.exp_zero, mul_one] at hconv; linarith
  rw [show (∑ x : ↥Λ, (Real.exp (-(-theta) * jumpDelta Λ n η x) - 1)) =
    ∑ x : ↥Λ, (Real.exp (theta * jumpDelta Λ n η x) - 1) by simp]
  refine (Finset.sum_le_sum fun x _ ↦ hterm x).trans_eq ?_
  rw [← Finset.sum_mul, sum_jumpDelta_eq_one Λ hη hsup]; ring

end SupermartingaleSection

/-! ### Chernoff tail bounds (`prop:exponential_concentration_hitting_times`) -/

section ConcentrationBounds

private theorem markov_expSupermartingale {d : ℕ} (Λ : Finset (Fin d → ℤ)) [Nonempty ↥Λ]
    (n : ℕ) {f : ↥Λ → WithBot ℕ} (hf : NonemptySupport f) {α c : ℝ}
    (hgen : ∀ η : ↥Λ → WithBot ℕ, NonemptySupport η → Finset.univ.sup η < (n : WithBot ℕ) →
      ∑ x : ↥Λ, (Real.exp (-α * jumpDelta Λ n η x) - 1) ≤ -(α - c))
    (t : ℝ≥0) {S : Set (UnifSample ↥Λ)} {k : ℝ}
    (hsub : S ⊆ {u | Real.exp k ≤ expSupermartingale Λ n f α c t u}) :
    (unifClockMeasure ↥Λ).real S ≤ Real.exp (-k) := by
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun _ ↦
    (Real.exp_pos _).le) (integrable_expSupermartingale Λ n hf α c t) (Real.exp k)
  simpa [one_div, Real.exp_neg] using (le_div_iff₀' (Real.exp_pos k)).mpr
    ((mul_le_mul_of_nonneg_left (measureReal_mono hsub) (Real.exp_pos _).le).trans
      (hmarkov.trans (integral_expSupermartingale_le_one Λ n hf hgen t)))

/-- **Upper tail concentration (`eq:hitting_time_concentration_upper_tail`)**:
for all `r ≥ 0`, `P(T_n(f) ≥ μ_n(f) + r) ≤ exp(-r^2 / (2(μ_n(f) + r)))`. -/
theorem measureReal_hittingTime_ge_mean_add_le {d : ℕ} (Λ : Finset (Fin d → ℤ))
    [Nonempty ↥Λ] (n : ℕ) {f : ↥Λ → WithBot ℕ} (hf : NonemptySupport f)
    {r : ℝ} (hr : 0 ≤ r) :
    (unifClockMeasure ↥Λ).real {u | meanHittingTime Λ n f + r ≤ hittingTime Λ n f u} ≤
      Real.exp (-(r ^ 2 / (2 * (meanHittingTime Λ n f + r)))) := by
  by_cases hr0 : r = 0
  · subst hr0; simp only [zero_pow (by norm_num : 2 ≠ 0), zero_div, neg_zero, Real.exp_zero]
    exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  · let t_val : ℝ := meanHittingTime Λ n f + r; let t : ℝ≥0 := Real.toNNReal t_val
    have ht_pos : 0 < t_val := add_pos_of_nonneg_of_pos (meanHittingTime_nonneg Λ n f)
      (lt_of_le_of_ne hr (Ne.symm hr0))
    let lam : ℝ := r / t_val; have hlam_nn : 0 ≤ lam := div_nonneg hr ht_pos.le
    refine markov_expSupermartingale Λ n hf (hgen_upper Λ n hlam_nn) t fun u hu ↦ ?_
    rw [Set.mem_ofPred_eq] at hu ⊢
    have hfin : hittingTimeENN Λ n f u ≠ ⊤ := fun htop ↦ by
      rw [hittingTime_def, htop, ENNReal.toReal_top] at hu; linarith
    have hnn_eq : (hittingTimeNN Λ n f u : ℝ≥0∞) = hittingTimeENN Λ n f u := by
      rw [hittingTimeNN_def, ENNReal.coe_toNNReal hfin]
    have hle_enn : (t : ℝ≥0∞) ≤ hittingTimeENN Λ n f u := by
      rw [← hnn_eq]; refine ENNReal.coe_le_coe.mpr (Real.toNNReal_le_iff_le_coe.mpr ?_)
      rwa [hittingTime_def, ← hnn_eq, ENNReal.coe_toReal] at hu
    have hstop_real : stoppedHittingTime Λ n f t u = t_val := by
      rw [stoppedHittingTime_def, stoppedTimeNN_def, min_eq_left hle_enn, ENNReal.toNNReal_coe,
        Real.coe_toNNReal t_val ht_pos.le]
    have hM_ge : r ≤ remainingTimeMartingale Λ n f t u := by
      rw [remainingTimeMartingale_def, condRemainingTime_def, hstop_real]
      linarith [meanHittingTime_nonneg Λ n (naUnifState Λ f (stoppedTimeNN Λ n f t u) u)]
    have hid : lam * r - lam ^ 2 / 2 * t_val = r ^ 2 / (2 * t_val) := by
      dsimp only [lam]; have := ht_pos.ne'; field_simp; ring
    rw [expSupermartingale_apply]; exact Real.exp_le_exp.mpr (by
      rw [hstop_real]; linarith [mul_le_mul_of_nonneg_left hM_ge hlam_nn])

/-- **Lower tail concentration (`eq:hitting_time_concentration_lower_tail`)**:
for `0 ≤ r ≤ μ_n(f)`, `P(T_n(f) ≤ μ_n(f) - r) ≤ exp(-r^2 / (4 μ_n(f)))`. -/
theorem measureReal_hittingTime_le_mean_sub_le {d : ℕ} (Λ : Finset (Fin d → ℤ))
    [Nonempty ↥Λ] (n : ℕ) {f : ↥Λ → WithBot ℕ} (hf : NonemptySupport f)
    {r : ℝ} (hr0 : 0 ≤ r) (hrμ : r ≤ meanHittingTime Λ n f) :
    (unifClockMeasure ↥Λ).real {u | hittingTime Λ n f u ≤ meanHittingTime Λ n f - r} ≤
      Real.exp (-(r ^ 2 / (4 * meanHittingTime Λ n f))) := by
  by_cases hr0' : r = 0
  · subst hr0'; simp only [zero_pow (by norm_num : 2 ≠ 0), zero_div, neg_zero, Real.exp_zero]
    exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  · let μn : ℝ := meanHittingTime Λ n f; let t : ℝ≥0 := Real.toNNReal μn
    have hμ_pos : 0 < μn := (lt_of_le_of_ne hr0 (Ne.symm hr0')).trans_le hrμ
    have ht_coe : (t : ℝ) = μn := Real.coe_toNNReal μn hμ_pos.le
    let theta : ℝ := r / (2 * μn); let c : ℝ := Real.exp theta - 1 - theta
    have htheta_nn : 0 ≤ theta := div_nonneg hr0 (by positivity)
    have htheta_le : theta ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    have hc_nn : 0 ≤ c := by linarith [Real.add_one_le_exp theta]
    have hc_le : c ≤ theta ^ 2 := by
      have hb := Real.exp_bound' htheta_nn htheta_le (n := 2) (by norm_num)
      norm_num [Finset.sum_range_succ, Nat.factorial] at hb
      dsimp only [c]; linarith [sq_nonneg theta]
    have hcongr : (unifClockMeasure ↥Λ).real {u | hittingTime Λ n f u ≤ μn - r} =
        (unifClockMeasure ↥Λ).real
          {u | hittingTime Λ n f u ≤ μn - r ∧ hittingTimeENN Λ n f u < ⊤} := by
      rw [Measure.real_def, Measure.real_def]; congr 1; refine measure_congr ?_
      filter_upwards [ae_hittingTimeENN_lt_top Λ n hf] with u hu; simp [hu]
    rw [hcongr]
    refine markov_expSupermartingale Λ n hf (hgen_lower Λ n theta) t fun u ⟨hu_le, hu_lt⟩ ↦ ?_
    rw [Set.mem_ofPred_eq]
    have hnn_eq : (hittingTimeNN Λ n f u : ℝ≥0∞) = hittingTimeENN Λ n f u := by
      rw [hittingTimeNN_def, ENNReal.coe_toNNReal hu_lt.ne]
    have hnn_real : (hittingTimeNN Λ n f u : ℝ) = hittingTime Λ n f u := by
      rw [hittingTime_def, ← hnn_eq, ENNReal.coe_toReal]
    have hstop_eq : stoppedTimeNN Λ n f t u = hittingTimeNN Λ n f u := by
      have henn_le_t : hittingTimeENN Λ n f u ≤ (t : ℝ≥0∞) := by
        rw [← hnn_eq]; exact ENNReal.coe_le_coe.mpr (NNReal.coe_le_coe.mp
          (by rw [hnn_real, ht_coe]; exact hu_le.trans (by linarith)))
      rw [stoppedTimeNN_def, min_eq_right henn_le_t, ← hittingTimeNN_def]
    have hsup_reach : (n : WithBot ℕ) ≤
        Finset.univ.sup (naUnifState Λ f (stoppedTimeNN Λ n f t u) u) := by
      rw [← hittingTimeENN_le_iff Λ n f u (stoppedTimeNN Λ n f t u), hstop_eq, hnn_eq]
    have hM_le : remainingTimeMartingale Λ n f t u ≤ -r := by
      rw [remainingTimeMartingale_def, condRemainingTime_def, meanHittingTime_eq_zero_of_le_sup
        Λ hsup_reach, stoppedHittingTime_def, hstop_eq, hnn_real]
      dsimp only [μn] at hu_le ⊢; linarith
    have hstop_le_μ : stoppedHittingTime Λ n f t u ≤ μn := by
      rw [stoppedHittingTime_def, ← ht_coe]; exact_mod_cast stoppedTimeNN_le Λ n f t u
    have hid : theta * r - theta ^ 2 * μn = r ^ 2 / (4 * μn) := by
      dsimp only [theta]; have := hμ_pos.ne'; field_simp; ring
    rw [expSupermartingale_apply]; exact Real.exp_le_exp.mpr (by
      linarith [mul_le_mul_of_nonneg_left hM_le htheta_nn, (mul_le_mul_of_nonneg_left
        hstop_le_μ hc_nn).trans (mul_le_mul_of_nonneg_right hc_le hμ_pos.le)])

/-- **Exponential concentration of hitting times**
(`prop:exponential_concentration_hitting_times`): simultaneous upper and lower Chernoff tail
bounds for `hittingTime Λ n f` around `meanHittingTime Λ n f`. -/
theorem exponential_concentration_hitting_times {d : ℕ} (Λ : Finset (Fin d → ℤ))
    [Nonempty ↥Λ] (n : ℕ) {f : ↥Λ → WithBot ℕ} (hf : NonemptySupport f) :
    (∀ r : ℝ, 0 ≤ r →
      (unifClockMeasure ↥Λ).real {u | meanHittingTime Λ n f + r ≤ hittingTime Λ n f u} ≤
        Real.exp (-(r ^ 2 / (2 * (meanHittingTime Λ n f + r))))) ∧
    (∀ r : ℝ, 0 ≤ r → r ≤ meanHittingTime Λ n f →
      (unifClockMeasure ↥Λ).real {u | hittingTime Λ n f u ≤ meanHittingTime Λ n f - r} ≤
        Real.exp (-(r ^ 2 / (4 * meanHittingTime Λ n f)))) :=
  ⟨fun _ ↦ measureReal_hittingTime_ge_mean_add_le Λ n hf,
   fun _ ↦ measureReal_hittingTime_le_mean_sub_le Λ n hf⟩

end ConcentrationBounds

end Papers.arxiv_2609_24056
