module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dan Han, Vicki Modisette, Ting Li, Akidul
   Haque, "Empirical-Bayes Elastic-Net Computation for Exponential Random Graph Models",
   arXiv:2608.25280 (v1), https://arxiv.org/abs/2608.25280. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_25280.GaussianAndAuxKernel

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Coordinate-Marginal Identities and ERGM Bounds for Proposition 2 Counterexamples

This module develops the coordinate-marginal sweep identities and the concrete $3$-vertex
edge-count ERGM acceptance-probability bounds needed to refute the unscaled $H$-chain bound in
**Proposition 2** (`\label{prop:auxiliary-perturbation}`, Section 3, p. 11) of Han, Modisette,
Li, and Haque (`arXiv:2608.25280v1`).

## Main declarations

* `sequentialPopKernel_map_eval_of_notMem`, `sequentialPopKernel_first_coord_apply`,
  `popExchangeGibbsKernel_head_apply`, `idealPopExchangeGibbsKernel_head_apply`:
  coordinate-marginal transition identities for sequential population sweeps.
* `stayAllEvent`, `sequentialPopKernel_stayAllEvent`, `popChainSliceKernel_zero_stay_prob`:
  exact stay-at-zero probabilities across a sequential $H$-chain sweep.
* `triEdgeStat`, `diagSigmaMat`, `posDef_diagSigmaMat`, `accept_prob_upper_bound`,
  `accept_prob_window_lower_bound`: analytic bounds for the 3-vertex edge-count ERGM
  (`SimpleGraph (Fin 3)`) used in `PerturbationSharpness.lean`.

## Source correspondence

* `main.tex` (`\label{sec:algorithms}`, Section 3, p. 11): see `Papers/arxiv_2608_25280/README.md`
  (`## Formalization Notes`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2608_25280

/-! ### 1. Coordinate-Marginal Lemmas for Sequential Population Sweeps -/

/-- Updating coordinates in `L` under `sequentialPopKernel` leaves the marginal distribution of
any coordinate `k ∉ L` equal to `Measure.dirac (z k)`. -/
theorem sequentialPopKernel_map_eval_of_notMem {H : ℕ} {E : Type*} [MeasurableSpace E]
    (κs : ∀ _ : Fin H, (Fin H → E) → Kernel E E) [∀ h z, IsMarkovKernel (κs h z)]
    (hκs : ∀ h : Fin H, Measurable (fun z : Fin H → E ↦ κs h z (z h))) :
    ∀ {L : List (Fin H)} {k : Fin H} (_ : k ∉ L) (z : Fin H → E),
      (sequentialPopKernel κs hκs L z).map (fun w ↦ w k) = Measure.dirac (z k)
  | [], k, _, z => by
      rw [sequentialPopKernel_nil, Kernel.id_apply, Measure.map_dirac' (measurable_pi_apply k)]
  | j :: js, k, hk, z => by
      have hkj : k ≠ j := fun h ↦ hk (h ▸ List.mem_cons_self)
      have hkjs : k ∉ js := fun h ↦ hk (List.mem_cons_of_mem j h)
      have := isMarkovKernel_coordUpdateKernel j (κs j) (hκs j)
      have := isMarkovKernel_sequentialPopKernel κs hκs js
      have hmeas_upd : Measurable (Function.update z j) := measurable_pi_iff.mpr fun i ↦ by
        by_cases hi : i = j
        · subst hi; simp only [Function.update_self]; exact measurable_id
        · simp only [Function.update_of_ne hi]; exact measurable_const
      ext S hS
      rw [sequentialPopKernel_cons, Kernel.comp_apply,
        Measure.map_apply (measurable_pi_apply k) hS,
        Measure.bind_apply ((measurable_pi_apply k) hS)
          (sequentialPopKernel κs hκs js).aemeasurable,
        coordUpdateKernel_apply,
        lintegral_map ((sequentialPopKernel κs hκs js).measurable_coe ((measurable_pi_apply k) hS))
          hmeas_upd]
      have hpt : ∀ x : E,
          sequentialPopKernel κs hκs js (Function.update z j x)
            ((fun w : Fin H → E ↦ w k) ⁻¹' S) = Measure.dirac (z k) S := fun x ↦ by
        rw [← Measure.map_apply (measurable_pi_apply k) hS,
          sequentialPopKernel_map_eval_of_notMem κs hκs hkjs (Function.update z j x),
          Function.update_of_ne hkj]
      simp_rw [hpt]
      rw [lintegral_const, measure_univ, mul_one]

/-- When coordinate `k` appears only at the head of `k :: hs`, the marginal law of `w k` under
`sequentialPopKernel κs hκs (k :: hs) z` reduces directly to `κs k z (z k)`. -/
theorem sequentialPopKernel_first_coord_apply {H : ℕ} {E : Type*} [MeasurableSpace E]
    (κs : ∀ _ : Fin H, (Fin H → E) → Kernel E E) [∀ h z, IsMarkovKernel (κs h z)]
    (hκs : ∀ h : Fin H, Measurable (fun z : Fin H → E ↦ κs h z (z h)))
    {k : Fin H} {hs : List (Fin H)} (hk : k ∉ hs) (z : Fin H → E)
    {A : Set E} (hA : MeasurableSet A) :
    sequentialPopKernel κs hκs (k :: hs) z {w : Fin H → E | w k ∈ A} = κs k z (z k) A := by
  have := isMarkovKernel_sequentialPopKernel κs hκs hs
  have hmeas_upd : Measurable (Function.update z k) := measurable_pi_iff.mpr fun i ↦ by
    by_cases hi : i = k
    · subst hi; simp only [Function.update_self]; exact measurable_id
    · simp only [Function.update_of_ne hi]; exact measurable_const
  have hmeas_ev : MeasurableSet {w : Fin H → E | w k ∈ A} := hA.preimage (measurable_pi_apply k)
  rw [sequentialPopKernel_cons, Kernel.comp_apply,
    Measure.bind_apply hmeas_ev (sequentialPopKernel κs hκs hs).aemeasurable,
    coordUpdateKernel_apply,
    lintegral_map ((sequentialPopKernel κs hκs hs).measurable_coe hmeas_ev) hmeas_upd]
  have hpt : ∀ x : E,
      sequentialPopKernel κs hκs hs (Function.update z k x) {w : Fin H → E | w k ∈ A} =
        A.indicator (1 : E → ℝ≥0∞) x := fun x ↦ by
    change sequentialPopKernel κs hκs hs (Function.update z k x)
      ((fun w : Fin H → E ↦ w k) ⁻¹' A) = _
    rw [← Measure.map_apply (measurable_pi_apply k) hA,
      sequentialPopKernel_map_eval_of_notMem κs hκs hk (Function.update z k x),
      Function.update_self, Measure.dirac_apply' _ hA]
  simp_rw [hpt]
  rw [lintegral_indicator hA]
  change (∫⁻ _ in A, (1 : ℝ≥0∞) ∂κs k z (z k)) = _
  rw [setLIntegral_one]

private lemma finRange_eq_head_cons {H : ℕ} (hH : 0 < H) :
    List.finRange H = ⟨0, hH⟩ :: (List.finRange H).tail ∧
      ⟨0, hH⟩ ∉ (List.finRange H).tail := by
  have h0 : (List.finRange H)[0]? = some ⟨0, hH⟩ := by simp [hH]
  cases hfr : List.finRange H with
  | nil => simp [hfr] at h0
  | cons a as =>
      rw [hfr, List.getElem?_cons_zero, Option.some.injEq] at h0
      have hnd := List.nodup_finRange H
      rw [hfr, h0, List.nodup_cons] at hnd
      exact ⟨by simp [h0], hnd.1⟩

/-- Marginal transition probability of chain `0`'s parameter `(w ⟨0, _⟩).1 ∈ S` under the concrete
Algorithm 1 kernel `popExchangeGibbsKernel`. -/
theorem popExchangeGibbsKernel_head_apply {𝒴 : Type*} [Fintype 𝒴] {p H : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) {lam1 lam2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    (hH : 3 ≤ H) (γ : ℝ) {φ : (Fin p → ℝ) → ℝ} (hφ_meas : Measurable φ) (hφ_nn : ∀ u, 0 ≤ φ u)
    (hφ_int : Integrable φ) (hφ_one : ∫ u : Fin p → ℝ, φ u = 1)
    {μ_aux : (Fin p → ℝ) → 𝒴 → ℝ} (hμ_meas : ∀ y', Measurable (fun θ' ↦ μ_aux θ' y'))
    (hμ_nn : ∀ θ' y', 0 ≤ μ_aux θ' y') (hμ_sum : ∀ θ', ∑ y' : 𝒴, μ_aux θ' y' = 1)
    (z : Fin H → ChainState p) {S : Set (Fin p → ℝ)} (hS : MeasurableSet S) :
    popExchangeGibbsKernel s y hlam1 hlam2 hH γ hφ_meas hφ_nn hφ_int hφ_one
        hμ_meas hμ_nn hμ_sum z {w | (w ⟨0, by omega⟩).1 ∈ S} =
      popStageOneCondKernel s y lam2 γ φ μ_aux ⟨0, by omega⟩ z
        (z ⟨0, by omega⟩).2 (z ⟨0, by omega⟩).1 S := by
  have : ∀ h z, IsMarkovKernel (popChainSliceKernel s y hlam1 hlam2 hH γ hφ_meas hφ_nn
      hφ_int hφ_one hμ_meas hμ_nn hμ_sum h z) :=
    isMarkovKernel_popChainSliceKernel s y hlam1 hlam2 hH γ hφ_meas hφ_nn hφ_int hφ_one
      hμ_meas hμ_nn hμ_sum
  obtain ⟨hcons, hnot⟩ := finRange_eq_head_cons (by omega : 0 < H)
  rw [popExchangeGibbsKernel_def, hcons]
  have hev : {w : Fin H → ChainState p | (w ⟨0, by omega⟩).1 ∈ S} =
      {w : Fin H → ChainState p | w ⟨0, by omega⟩ ∈ (Prod.fst ⁻¹' S)} := rfl
  rw [hev, sequentialPopKernel_first_coord_apply _ _ hnot z (hS.preimage measurable_fst),
    ← Measure.map_apply measurable_fst hS, popChainSliceKernel_map_fst]

/-- Marginal transition probability of chain `0`'s parameter `(w ⟨0, _⟩).1 ∈ S` under the ideal
Algorithm 1 kernel `idealPopExchangeGibbsKernel`. -/
theorem idealPopExchangeGibbsKernel_head_apply {𝒴 : Type*} [Fintype 𝒴] [Nonempty 𝒴] {p H : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) {lam1 lam2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    (hH : 3 ≤ H) (γ : ℝ) {φ : (Fin p → ℝ) → ℝ} (hφ_meas : Measurable φ) (hφ_nn : ∀ u, 0 ≤ φ u)
    (hφ_int : Integrable φ) (hφ_one : ∫ u : Fin p → ℝ, φ u = 1)
    (z : Fin H → ChainState p) {S : Set (Fin p → ℝ)} (hS : MeasurableSet S) :
    idealPopExchangeGibbsKernel s y hlam1 hlam2 hH γ hφ_meas hφ_nn hφ_int hφ_one
        z {w | (w ⟨0, by omega⟩).1 ∈ S} =
      popStageOneCondKernel s y lam2 γ φ (fun θ' y' ↦ ergmProb s θ' y')
        ⟨0, by omega⟩ z (z ⟨0, by omega⟩).2 (z ⟨0, by omega⟩).1 S := by
  rw [idealPopExchangeGibbsKernel_def]
  exact popExchangeGibbsKernel_head_apply s y hlam1 hlam2 hH γ hφ_meas hφ_nn hφ_int hφ_one
    (fun y' ↦ (continuous_ergmProb s y').measurable)
    (fun θ' y' ↦ (ergmProb_pos s θ' y').le) (fun θ' ↦ sum_ergmProb s θ') z hS

/-- Event that all chains indexed by `L` end the sweep with parameter vector `0`. -/
def stayAllEvent {H p : ℕ} : List (Fin H) → Set (Fin H → ChainState p)
  | [] => univ
  | h :: hs => stayAllEvent hs ∩ {w | (w h).1 = 0}

/-- Measurability of `stayAllEvent L`. -/
theorem measurableSet_stayAllEvent {H p : ℕ} :
    ∀ L : List (Fin H), MeasurableSet (stayAllEvent (p := p) L)
  | [] => MeasurableSet.univ
  | h :: hs => (measurableSet_stayAllEvent hs).inter
      ((measurableSet_singleton 0).preimage (measurable_fst.comp (measurable_pi_apply h)))

/-- Along any duplicate-free list `L`, if every chain in `L` starts at `(0, t₀)` and stays at
`(·).1 = 0` with constant conditional probability `r`, then the sequential sweep keeps all chains in
`L` at `0` with probability `r ^ L.length`. -/
theorem sequentialPopKernel_stayAllEvent {H p : ℕ}
    (κs : ∀ _ : Fin H, (Fin H → ChainState p) → Kernel (ChainState p) (ChainState p))
    [∀ h z, IsMarkovKernel (κs h z)]
    (hκs : ∀ h : Fin H, Measurable (fun z : Fin H → ChainState p ↦ κs h z (z h)))
    (t₀ : Fin p → ℝ) {r : ℝ} (hr0 : 0 ≤ r)
    (hstay : ∀ (h : Fin H) (z : Fin H → ChainState p),
      z h = (0, t₀) → (∀ i, (z i).1 = 0) →
      κs h z (z h) {q : ChainState p | q.1 = 0} = ENNReal.ofReal r) :
    ∀ {L : List (Fin H)}, L.Nodup →
      ∀ z : Fin H → ChainState p, (∀ i ∈ L, z i = (0, t₀)) → (∀ i, (z i).1 = 0) →
      sequentialPopKernel κs hκs L z (stayAllEvent L) = ENNReal.ofReal (r ^ L.length)
  | [], _, z, _, _ => by
      simp [sequentialPopKernel_nil, stayAllEvent]
  | h :: hs, hnodup, z, hzL, hz0 => by
      rw [List.nodup_cons] at hnodup
      have hh_not : h ∉ hs := hnodup.1
      have hhs_nd : hs.Nodup := hnodup.2
      have := isMarkovKernel_sequentialPopKernel κs hκs hs
      have hmeas_upd : Measurable (Function.update z h) := measurable_pi_iff.mpr fun i ↦ by
        by_cases hi : i = h
        · subst hi; simp only [Function.update_self]; exact measurable_id
        · simp only [Function.update_of_ne hi]; exact measurable_const
      have hmeas_stay : MeasurableSet (stayAllEvent (p := p) (h :: hs)) :=
        measurableSet_stayAllEvent (h :: hs)
      rw [sequentialPopKernel_cons, Kernel.comp_apply,
        Measure.bind_apply hmeas_stay (sequentialPopKernel κs hκs hs).aemeasurable,
        coordUpdateKernel_apply,
        lintegral_map ((sequentialPopKernel κs hκs hs).measurable_coe hmeas_stay) hmeas_upd]
      have hpt : ∀ x : ChainState p,
          sequentialPopKernel κs hκs hs (Function.update z h x) (stayAllEvent (h :: hs)) =
            ({q : ChainState p | q.1 = 0}).indicator
              (fun _ ↦ ENNReal.ofReal (r ^ hs.length)) x := fun x ↦ by
        let z' := Function.update z h x
        have hmap_h : (sequentialPopKernel κs hκs hs z').map (fun w ↦ w h) = Measure.dirac x := by
          rw [sequentialPopKernel_map_eval_of_notMem κs hκs hh_not z']
          dsimp only [z']
          rw [Function.update_self]
        by_cases hx : x.1 = 0
        · rw [indicator_of_mem (show x ∈ {q : ChainState p | q.1 = 0} from hx)]
          have hnull : sequentialPopKernel κs hκs hs z' {w : Fin H → ChainState p | (w h).1 ≠ 0} =
              0 := by
            have hpre : {w : Fin H → ChainState p | (w h).1 ≠ 0} =
                (fun w : Fin H → ChainState p ↦ w h) ⁻¹' {q : ChainState p | q.1 ≠ 0} := rfl
            have hq_meas : MeasurableSet {q : ChainState p | q.1 ≠ 0} :=
              ((measurableSet_singleton 0).preimage measurable_fst).compl
            rw [hpre, ← Measure.map_apply (measurable_pi_apply h) hq_meas, hmap_h,
              Measure.dirac_apply' _ hq_meas, indicator_of_notMem (by simp [hx])]
          have hsub : stayAllEvent (p := p) (h :: hs) ⊆ stayAllEvent hs := inter_subset_left
          have hsub_compl : stayAllEvent (p := p) hs \ stayAllEvent (h :: hs) ⊆
              {w : Fin H → ChainState p | (w h).1 ≠ 0} := by
            rintro w ⟨hw1, hw2⟩ hwh
            exact hw2 ⟨hw1, hwh⟩
          have hdiff0 : sequentialPopKernel κs hκs hs z'
              (stayAllEvent (p := p) hs \ stayAllEvent (h :: hs)) = 0 :=
            measure_mono_null hsub_compl hnull
          have heq_m : sequentialPopKernel κs hκs hs z' (stayAllEvent (h :: hs)) =
              sequentialPopKernel κs hκs hs z' (stayAllEvent hs) := by
            refine le_antisymm (measure_mono hsub) ?_
            have := measure_sdiff_add_inter (stayAllEvent (p := p) hs)
              (measurableSet_stayAllEvent (p := p) (h :: hs))
              (μ := sequentialPopKernel κs hκs hs z')
            rw [hdiff0, zero_add, inter_eq_right.mpr hsub] at this
            exact this.ge
          have hz'hs : ∀ i ∈ hs, z' i = (0, t₀) := fun i hi ↦ by
            dsimp only [z']
            rw [Function.update_of_ne (fun heq ↦ by subst heq; exact hh_not hi)]
            exact hzL i (List.mem_cons_of_mem h hi)
          have hz'0 : ∀ i, (z' i).1 = 0 := fun i ↦ by
            dsimp only [z']
            by_cases hi : i = h
            · subst hi; simp [hx]
            · rw [Function.update_of_ne hi]; exact hz0 i
          rw [heq_m]
          exact sequentialPopKernel_stayAllEvent κs hκs t₀ hr0 hstay hhs_nd z' hz'hs hz'0
        · rw [indicator_of_notMem (show x ∉ {q : ChainState p | q.1 = 0} from hx)]
          have hnull : sequentialPopKernel κs hκs hs z' {w : Fin H → ChainState p | (w h).1 = 0} =
              0 := by
            have hpre : {w : Fin H → ChainState p | (w h).1 = 0} =
                (fun w : Fin H → ChainState p ↦ w h) ⁻¹' {q : ChainState p | q.1 = 0} := rfl
            have hq_meas : MeasurableSet {q : ChainState p | q.1 = 0} :=
              (measurableSet_singleton 0).preimage measurable_fst
            rw [hpre, ← Measure.map_apply (measurable_pi_apply h) hq_meas, hmap_h,
              Measure.dirac_apply' _ hq_meas, indicator_of_notMem (by simp [hx])]
          exact measure_mono_null inter_subset_right hnull
      simp_rw [hpt]
      have hq0_meas : MeasurableSet {q : ChainState p | q.1 = 0} :=
        (measurableSet_singleton 0).preimage measurable_fst
      rw [lintegral_indicator_const hq0_meas,
        hstay h z (hzL h List.mem_cons_self) hz0,
        ← ENNReal.ofReal_mul (pow_nonneg hr0 hs.length), List.length_cons, pow_succ]

/-- When all population chains have parameter `0`, the DE proposal collapses to `φ (θ' - θ)`. -/
theorem popDEProposalDensity_of_all_zero {H p : ℕ} (hH : 3 ≤ H) (γ : ℝ)
    (φ : (Fin p → ℝ) → ℝ) {θpop : Fin H → Fin p → ℝ} (hzero : ∀ i, θpop i = 0)
    (h : Fin H) (θ θ' : Fin p → ℝ) :
    popDEProposalDensity γ φ θpop h θ θ' = φ (θ' - θ) := by
  rw [popDEProposalDensity_def]
  have hsum : ∑ q ∈ admissiblePairs H h, φ (θ' - θ - γ • (θpop q.1 - θpop q.2)) =
      ((admissiblePairs H h).card : ℝ) * φ (θ' - θ) := by
    have hconst : ∀ q ∈ admissiblePairs H h,
        φ (θ' - θ - γ • (θpop q.1 - θpop q.2)) = φ (θ' - θ) := fun q _ ↦ by
      simp [hzero q.1, hzero q.2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  rw [hsum, ← mul_assoc, inv_mul_cancel₀
    (Nat.cast_ne_zero.mpr (Finset.card_pos.mpr (admissiblePairs_nonempty hH h)).ne'), one_mul]

/-- Exact probability that updating chain `h` from `z h = (0, t₀)` keeps `(·).1 = 0` when all
chains start at `0`. -/
theorem popChainSliceKernel_zero_stay_prob {𝒴 : Type*} [Fintype 𝒴] {p H : ℕ}
    (hp : 1 ≤ p) (s : 𝒴 → Fin p → ℝ) (y : 𝒴) {lam1 lam2 : ℝ}
    (hlam1 : 0 < lam1) (hlam2 : 0 < lam2) (hH : 3 ≤ H) (γ : ℝ)
    {φ : (Fin p → ℝ) → ℝ} (hφ_meas : Measurable φ) (hφ_nn : ∀ u, 0 ≤ φ u)
    (hφ_int : Integrable φ) (hφ_one : ∫ u : Fin p → ℝ, φ u = 1)
    {μ_aux : (Fin p → ℝ) → 𝒴 → ℝ} (hμ_meas : ∀ y', Measurable (fun θ' ↦ μ_aux θ' y'))
    (hμ_nn : ∀ θ' y', 0 ≤ μ_aux θ' y') (hμ_sum : ∀ θ', ∑ y' : 𝒴, μ_aux θ' y' = 1)
    (t₀ : Fin p → ℝ) (h : Fin H) (z : Fin H → ChainState p)
    (hzh : z h = (0, t₀)) (hz0 : ∀ i, (z i).1 = 0) :
    popChainSliceKernel s y hlam1 hlam2 hH γ hφ_meas hφ_nn hφ_int hφ_one
        hμ_meas hμ_nn hμ_sum h z (z h) {q : ChainState p | q.1 = 0} =
      ENNReal.ofReal (1 - ∫ u : Fin p → ℝ, φ u *
        genAuxExpectedAcceptProb s y (condGaussPrior lam2 t₀)
          (popDEProposalDensity γ φ (fun i ↦ (z i).1) h) μ_aux 0 u) := by
  have hpre : {q : ChainState p | q.1 = 0} = Prod.fst ⁻¹' ({(0 : Fin p → ℝ)} : Set (Fin p → ℝ)) :=
    rfl
  rw [hpre, ← Measure.map_apply measurable_fst (measurableSet_singleton (0 : Fin p → ℝ)),
    popChainSliceKernel_map_fst, hzh, popStageOneCondKernel_def, genExchangeMCMCKernel_def]
  let q_z := popDEProposalDensity γ φ (fun i ↦ (z i).1) h
  let α := fun θ θ' ↦ ENNReal.ofReal
    (genAuxExpectedAcceptProb s y (condGaussPrior lam2 t₀) q_z μ_aux θ θ')
  have hq_meas : Measurable (Function.uncurry q_z) := by
    change Measurable fun r : (Fin p → ℝ) × (Fin p → ℝ) ↦
      popDEProposalDensity γ φ (fun i ↦ (z i).1) h r.1 r.2
    simp_rw [popDEProposalDensity_of_all_zero hH γ φ hz0 h]
    exact hφ_meas.comp (measurable_snd.sub measurable_fst)
  have hq_nn : ∀ θ θ', 0 ≤ q_z θ θ' := popDEProposalDensity_nonneg γ hφ_nn _ h
  have hq_int : ∀ θ, Integrable (q_z θ) := fun θ ↦ by
    change Integrable fun θ' ↦ q_z θ θ'
    simp_rw [q_z, popDEProposalDensity_of_all_zero hH γ φ hz0 h]
    exact hφ_int.comp_sub_right θ
  have hq_one : ∀ θ, ∫ θ', q_z θ θ' = 1 :=
    integral_popDEProposalDensity_eq_one hH γ hφ_int hφ_one _ h
  have : IsMarkovKernel (exchangeMCMCProposalKernel q_z) :=
    isMarkovKernel_exchangeMCMCProposalKernel hq_meas hq_nn hq_int hq_one
  have hα_meas : Measurable (Function.uncurry α) :=
    ENNReal.measurable_ofReal.comp
      (measurable_genAuxExpectedAcceptProb s y (continuous_condGaussPrior lam2 t₀).measurable
        hq_meas hμ_meas)
  have hm_q : Measurable (Function.uncurry fun a b ↦ ENNReal.ofReal (q_z a b)) :=
    ENNReal.measurable_ofReal.comp hq_meas
  rw [acceptRejectKernel_apply' _ hα_meas (0 : Fin p → ℝ)
      (measurableSet_singleton (0 : Fin p → ℝ)),
    indicator_of_mem (mem_singleton (0 : Fin p → ℝ)), Pi.one_apply, one_mul]
  have hvol0 : (volume : Measure (Fin p → ℝ)) {(0 : Fin p → ℝ)} = 0 := by
    rw [volume_pi, Measure.pi_singleton]
    exact Finset.prod_eq_zero (Finset.mem_univ (⟨0, hp⟩ : Fin p)) Real.volume_singleton
  have hprop0 : exchangeMCMCProposalKernel q_z (0 : Fin p → ℝ) {(0 : Fin p → ℝ)} = 0 := by
    rw [exchangeMCMCProposalKernel_def, proposalDensityKernel_apply volume hm_q (0 : Fin p → ℝ),
      withDensity_apply _ (measurableSet_singleton (0 : Fin p → ℝ))]
    exact setLIntegral_measure_zero {(0 : Fin p → ℝ)} _ hvol0
  have hacc0 :
      ∫⁻ θ' in ({0} : Set (Fin p → ℝ)), α 0 θ' ∂exchangeMCMCProposalKernel q_z 0 = 0 :=
    setLIntegral_measure_zero ({0} : Set (Fin p → ℝ)) _ hprop0
  rw [hacc0, zero_add]
  have hprop_rew : exchangeMCMCProposalKernel q_z (0 : Fin p → ℝ) =
      volume.withDensity (fun u ↦ ENNReal.ofReal (φ u)) := by
    rw [exchangeMCMCProposalKernel_def, proposalDensityKernel_apply volume hm_q (0 : Fin p → ℝ)]
    refine withDensity_congr_ae (ae_of_all _ fun u ↦ ?_)
    dsimp only [q_z]
    rw [popDEProposalDensity_of_all_zero hH γ φ hz0 h, sub_zero]
  have hf_enn_meas : Measurable fun u : Fin p → ℝ ↦ ENNReal.ofReal (φ u) :=
    ENNReal.measurable_ofReal.comp hφ_meas
  have hg_enn_meas : Measurable fun θ' : Fin p → ℝ ↦ 1 - α 0 θ' :=
    measurable_const.sub hα_meas.of_uncurry_left
  rw [hprop_rew, lintegral_withDensity_eq_lintegral_mul volume hf_enn_meas hg_enn_meas]
  have hacc_bd : ∀ u, 0 ≤ genAuxExpectedAcceptProb s y (condGaussPrior lam2 t₀) q_z μ_aux 0 u ∧
      genAuxExpectedAcceptProb s y (condGaussPrior lam2 t₀) q_z μ_aux 0 u ≤ 1 := fun u ↦
    ⟨genAuxExpectedAcceptProb_nonneg s y (condGaussPrior_pos hlam2 t₀) hq_nn hμ_nn 0 u,
     genAuxExpectedAcceptProb_le_one s y (condGaussPrior lam2 t₀) q_z hμ_nn hμ_sum 0 u⟩
  have hpt_enn : ∀ u : Fin p → ℝ,
      ENNReal.ofReal (φ u) * (1 - α 0 u) =
        ENNReal.ofReal (φ u * (1 - genAuxExpectedAcceptProb s y (condGaussPrior lam2 t₀)
          q_z μ_aux 0 u)) := fun u ↦ by
    dsimp only [α]
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (hacc_bd u).1,
      ← ENNReal.ofReal_mul (hφ_nn u)]
  rw [show (∫⁻ a : Fin p → ℝ, ((fun u ↦ ENNReal.ofReal (φ u)) * fun θ' ↦ 1 - α 0 θ') a) =
      ∫⁻ u : Fin p → ℝ, ENNReal.ofReal (φ u * (1 - genAuxExpectedAcceptProb s y
        (condGaussPrior lam2 t₀) q_z μ_aux 0 u)) from
    lintegral_congr fun u ↦ by dsimp only [Pi.mul_apply]; exact hpt_enn u]
  have hint_prod : Integrable fun u : Fin p → ℝ ↦
      φ u * genAuxExpectedAcceptProb s y (condGaussPrior lam2 t₀) q_z μ_aux 0 u := by
    refine hφ_int.mono' (hφ_meas.mul
      ((measurable_genAuxExpectedAcceptProb s y (continuous_condGaussPrior lam2 t₀).measurable
        hq_meas hμ_meas).of_uncurry_left)).aestronglyMeasurable ?_
    filter_upwards with u
    rw [Real.norm_of_nonneg (mul_nonneg (hφ_nn u) (hacc_bd u).1)]
    exact mul_le_of_le_one_right (hφ_nn u) (hacc_bd u).2
  have hrew_sub : (fun u : Fin p → ℝ ↦ φ u * (1 - genAuxExpectedAcceptProb s y
        (condGaussPrior lam2 t₀) q_z μ_aux 0 u)) =
      fun u ↦ φ u - φ u * genAuxExpectedAcceptProb s y (condGaussPrior lam2 t₀)
        q_z μ_aux 0 u := by
    ext u; ring
  have hint_diff : Integrable (fun u : Fin p → ℝ ↦ φ u * (1 - genAuxExpectedAcceptProb s y
        (condGaussPrior lam2 t₀) q_z μ_aux 0 u)) :=
    (hφ_int.sub hint_prod).congr (Eventually.of_forall fun u ↦ by dsimp only [Pi.sub_apply]; ring)
  rw [← ofReal_integral_eq_lintegral_ofReal hint_diff
      (Eventually.of_forall fun u ↦ mul_nonneg (hφ_nn u) (sub_nonneg.mpr (hacc_bd u).2)),
    hrew_sub, integral_sub hφ_int hint_prod, hφ_one]

/-! ### 2. Analytic Bounds on the 3-Vertex Edge-Count ERGM -/

/-- Upper bound `Fintype.card (SimpleGraph (Fin 3)) ≤ 8` on the 3-vertex simple-graph sample
space. -/
theorem simpleGraph3_card_le : Fintype.card (SimpleGraph (Fin 3)) ≤ 8 := by
  classical
  let f : SimpleGraph (Fin 3) → Bool × Bool × Bool :=
    fun G ↦ (decide (G.Adj 0 1), decide (G.Adj 0 2), decide (G.Adj 1 2))
  have hinj : Function.Injective f := by
    intro G₁ G₂ heq
    dsimp only [f] at heq
    rcases Prod.mk.inj heq with ⟨h01, hrest⟩
    rcases Prod.mk.inj hrest with ⟨h02, h12⟩
    have h01' : G₁.Adj 0 1 ↔ G₂.Adj 0 1 := by simpa using congrArg (· = true) h01
    have h02' : G₁.Adj 0 2 ↔ G₂.Adj 0 2 := by simpa using congrArg (· = true) h02
    have h12' : G₁.Adj 1 2 ↔ G₂.Adj 1 2 := by simpa using congrArg (· = true) h12
    ext u v
    fin_cases u <;> fin_cases v
    · simp
    · exact h01'
    · exact h02'
    · exact (G₁.adj_comm 1 0).trans (h01'.trans (G₂.adj_comm 0 1))
    · simp
    · exact h12'
    · exact (G₁.adj_comm 2 0).trans (h02'.trans (G₂.adj_comm 0 2))
    · exact (G₁.adj_comm 2 1).trans (h12'.trans (G₂.adj_comm 1 2))
    · simp
  exact (Fintype.card_le_of_injective f hinj).trans_eq (by decide)

/-- Edge-count sufficient statistic $s(G) \in \mathbb{R}^1$ on `SimpleGraph (Fin 3)`. -/
def triEdgeStat (G : SimpleGraph (Fin 3)) : Fin 1 → ℝ := fun _ ↦ edgeCountSimpleGraph G

/-- Nonnegativity of `triEdgeStat`. -/
theorem triEdgeStat_nonneg (G : SimpleGraph (Fin 3)) : 0 ≤ triEdgeStat G 0 :=
  edgeCountSimpleGraph_nonneg G

/-- Edge count on the empty graph `⊥ : SimpleGraph (Fin 3)` vanishes. -/
theorem triEdgeStat_bot : triEdgeStat (⊥ : SimpleGraph (Fin 3)) 0 = 0 := by
  simp [triEdgeStat, edgeCountSimpleGraph_def]

/-- Edge count on the complete graph `⊤ : SimpleGraph (Fin 3)` equals `3`. -/
theorem triEdgeStat_top : triEdgeStat (⊤ : SimpleGraph (Fin 3)) 0 = 3 := by
  classical
  rw [triEdgeStat, edgeCountSimpleGraph_def]
  have hcard : (undirectedDyads (Fin 3)).card = 3 := by decide
  have h1 : ∀ e ∈ undirectedDyads (Fin 3),
      @ite ℝ ((⊤ : SimpleGraph (Fin 3)).Adj e.1 e.2) (Classical.propDecidable _) 1 0 = 1 :=
    fun e he ↦ by simp [(mem_undirectedDyads.mp he).ne]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, hcard, mul_one]
  norm_num

/-- Isotropic $1 \times 1$ covariance matrix $S = \sigma^2 I_1$. -/
def diagSigmaMat (σ : ℝ) : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal fun _ ↦ σ ^ 2

/-- Positive definiteness of `diagSigmaMat σ` for `0 < σ`. -/
theorem posDef_diagSigmaMat {σ : ℝ} (hσ : 0 < σ) : (diagSigmaMat σ).PosDef :=
  Matrix.PosDef.diagonal fun _ ↦ sq_pos_of_pos hσ

private lemma gaussianInnovationDensity_diagSigmaMat {σ : ℝ} (hσ : 0 < σ) (u : Fin 1 → ℝ) :
    gaussianInnovationDensity (diagSigmaMat σ) u =
      (Real.sqrt (2 * Real.pi))⁻¹ * σ⁻¹ * Real.exp (-(u 0) ^ 2 / (2 * σ ^ 2)) := by
  let x := MeasurableEquiv.toLp 2 (Fin 1 → ℝ) u
  have hdet : (diagSigmaMat σ).det = σ ^ 2 := by
    rw [diagSigmaMat, Matrix.det_diagonal, Fin.prod_univ_one]
  have hdet_rpow : (diagSigmaMat σ).det ^ (-(1 : ℝ) / 2) = σ⁻¹ := by
    rw [hdet, show -(1 : ℝ) / 2 = -(1 / 2 : ℝ) by norm_num,
      Real.rpow_neg (sq_nonneg σ), ← Real.sqrt_eq_rpow, Real.sqrt_sq hσ.le]
  have hpi_rpow : (2 * Real.pi) ^ (-(Fintype.card (Fin 1) : ℝ) / 2) =
      (Real.sqrt (2 * Real.pi))⁻¹ := by
    rw [Fintype.card_fin, Nat.cast_one, show -(1 : ℝ) / 2 = -(1 / 2 : ℝ) by norm_num,
      Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow]
  have hinv : (diagSigmaMat σ)⁻¹ = Matrix.diagonal fun _ : Fin 1 ↦ (σ ^ 2)⁻¹ :=
    Matrix.inv_eq_right_inv (by
      ext i j; fin_cases i; fin_cases j
      simp [diagSigmaMat, Matrix.mul_apply, hσ.ne'])
  have hinner : inner ℝ x (Matrix.toEuclideanLin (diagSigmaMat σ)⁻¹ x) = (u 0) ^ 2 / σ ^ 2 := by
    rw [PiLp.inner_apply, Fin.sum_univ_one]
    change inner ℝ (u 0) (((Matrix.toLpLin 2 2 (diagSigmaMat σ)⁻¹) x).ofLp 0) = _
    have hmul : ((Matrix.toLpLin 2 2 (diagSigmaMat σ)⁻¹) x).ofLp 0 =
        Matrix.mulVec (diagSigmaMat σ)⁻¹ x.ofLp 0 := rfl
    rw [hmul, hinv, Matrix.mulVec_diagonal]
    change ((σ ^ 2)⁻¹ * u 0) * u 0 = _
    ring
  rw [gaussianInnovationDensity_def, TauCeti.Probability.multivariateGaussianPDFReal_def]
  dsimp only
  simp only [sub_zero]
  rw [hpi_rpow, hdet_rpow, hinner]
  ring_nf

private lemma condGaussPrior_two_ratio {lam2 : ℝ} (hlam2 : 0 < lam2) (u : Fin 1 → ℝ) :
    condGaussPrior lam2 (fun _ : Fin 1 ↦ (2 : ℝ)) u /
        condGaussPrior lam2 (fun _ : Fin 1 ↦ (2 : ℝ)) (0 : Fin 1 → ℝ) =
      Real.exp (-(2 * lam2) * (u 0) ^ 2) := by
  have h2 : (1 : ℝ) < 2 := by norm_num
  have hpos : 0 < Real.sqrt ((2 * lam2) / (Real.pi * (2 - 1))) :=
    Real.sqrt_pos.mpr (by positivity)
  rw [condGaussPrior_def, condGaussPrior_def, Fin.prod_univ_one, Fin.prod_univ_one]
  simp only [Pi.zero_apply]
  rw [condGaussPrior1D_of_one_lt lam2 h2 (u 0), condGaussPrior1D_of_one_lt lam2 h2 0]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    Real.exp_zero, mul_one]
  rw [mul_div_cancel_left₀ _ hpos.ne']
  congr 1; ring

private lemma volume_preserving_fun1 :
    MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) ℝ) volume volume :=
  MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ

private lemma integral_Iic_zero_exp_three_le :
    IntegrableOn (fun x : ℝ ↦ Real.exp (3 * x)) (Iic 0) ∧
      ∫ x in Iic (0 : ℝ), Real.exp (3 * x) ≤ 1 := by
  have hmp : MeasurePreserving (Neg.neg : ℝ → ℝ) volume volume :=
    Measure.measurePreserving_neg volume
  let negEmb : MeasurableEmbedding (Neg.neg : ℝ → ℝ) :=
    (MeasurableEquiv.neg ℝ).measurableEmbedding
  have hint_neg : IntegrableOn (fun x : ℝ ↦ Real.exp (-x)) (Ioi 0) := by
    have h1 := Real.integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos
      (by norm_num : (0 : ℝ) < 1) zero_lt_one le_rfl
    exact h1.congr_fun (fun x _ ↦ by simp) measurableSet_Ioi
  have hint_Iio : IntegrableOn (fun x : ℝ ↦ Real.exp x) (Iio 0) := by
    have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Ioi (0 : ℝ) = Iio 0 := by ext x; simp
    have hcomp := (hmp.integrableOn_comp_preimage (f := fun x : ℝ ↦ Real.exp (-x)) negEmb).mpr
      hint_neg
    rw [hpre] at hcomp
    exact hcomp.congr_fun (fun x _ ↦ by simp) measurableSet_Iio
  have hint_Iic : IntegrableOn (fun x : ℝ ↦ Real.exp x) (Iic 0) :=
    hint_Iio.congr_set_ae Iio_ae_eq_Iic.symm
  have hint_three : IntegrableOn (fun x : ℝ ↦ Real.exp (3 * x)) (Iic 0) := by
    refine hint_Iic.mono'
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx
    simp_rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr (by linarith [mem_Iic.mp hx])
  refine ⟨hint_three, ?_⟩
  have hle : ∫ x in Iic (0 : ℝ), Real.exp (3 * x) ≤ ∫ x in Iic (0 : ℝ), Real.exp x :=
    setIntegral_mono_on hint_three hint_Iic measurableSet_Iic fun x hx ↦
      Real.exp_le_exp.mpr (by linarith [mem_Iic.mp hx])
  have heq_Iio : ∫ x in Iic (0 : ℝ), Real.exp x = ∫ x in Iio (0 : ℝ), Real.exp x :=
    setIntegral_congr_set Iio_ae_eq_Iic.symm
  have heq_Ioi : ∫ x in Iio (0 : ℝ), Real.exp x = ∫ x in Ioi (0 : ℝ), Real.exp (-x) := by
    have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Ioi (0 : ℝ) = Iio 0 := by ext x; simp
    have heq_fn : (fun x : ℝ ↦ Real.exp x) = fun x ↦ Real.exp (- -x) := by ext x; simp
    rw [← hpre]
    conv_lhs => rw [heq_fn]
    exact hmp.setIntegral_preimage_emb negEmb (fun x ↦ Real.exp (-x)) (Ioi 0)
  rw [heq_Iio, heq_Ioi, integral_exp_neg_Ioi 0, neg_zero, Real.exp_zero] at hle
  exact hle

/-- Upper bound `< 0.003` on the ideal expected acceptance probability integrated against the
broad $N_1(0, 10^{12})$ innovation on `SimpleGraph (Fin 3)` with `y = ⊤` and `t₀ = 2`. -/
theorem accept_prob_upper_bound :
    let s := triEdgeStat
    let y : SimpleGraph (Fin 3) := ⊤
    let lam2 : ℝ := 1 / 2000000
    let σ : ℝ := 10 ^ 6
    let φ := gaussianInnovationDensity (diagSigmaMat σ)
    let q : (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ := fun θ θ' ↦ φ (θ' - θ)
    ∫ u : Fin 1 → ℝ, φ u *
      genAuxExpectedAcceptProb s y (condGaussPrior lam2 (fun _ ↦ 2))
        q (fun θ' y' ↦ ergmProb s θ' y') 0 u < 0.003 := by
  intro s y lam2 σ φ q
  have hσ : 0 < σ := by positivity
  have hlam2 : 0 < lam2 := by positivity
  have hS : (diagSigmaMat σ).PosDef := posDef_diagSigmaMat hσ
  have hφ_symm := gaussianInnovationDensity_symm (diagSigmaMat σ)
  have hφ_pos := gaussianInnovationDensity_pos hS
  let c : ℝ := (Real.sqrt (2 * Real.pi))⁻¹ * σ⁻¹
  have hc : 0 < c := by positivity
  let bound : ℝ → ℝ := fun x ↦
    if x ≤ 0 then (8 * c) * Real.exp (3 * x) else (8 * c) * Real.exp (-(1 / 10 ^ 6 : ℝ) * x ^ 2)
  have hpt_le : ∀ u : Fin 1 → ℝ,
      φ u * genAuxExpectedAcceptProb s y (condGaussPrior lam2 (fun _ ↦ 2))
        q (fun θ' y' ↦ ergmProb s θ' y') 0 u ≤ bound (u 0) := fun u ↦ by
    have hq_symm : q u 0 / q 0 u = 1 := by
      dsimp only [q, φ]; rw [sub_zero, zero_sub, hφ_symm u, div_self (hφ_pos u).ne']
    have hterm : ∀ y' : SimpleGraph (Fin 3),
        ergmProb s u y' *
          exchangeAcceptProb s y y' (condGaussPrior lam2 (fun _ ↦ 2)) q 0 u ≤
        Real.exp (3 * u 0 - (1 / 10 ^ 6 : ℝ) * (u 0) ^ 2) / ergmPartition s u := fun y' ↦ by
      rw [ergmProb_def, exchangeAcceptProb_def, exchangeRatio_def, hq_symm, mul_one]
      have hdot : dotProduct (0 - u) (s y' - s y) = (3 - s y' 0) * u 0 := by
        dsimp only [s, y]
        simp only [dotProduct, Fin.sum_univ_one, Pi.sub_apply, Pi.zero_apply, triEdgeStat_top]
        ring
      have hpr : condGaussPrior lam2 (fun _ : Fin 1 ↦ (2 : ℝ)) u /
          condGaussPrior lam2 (fun _ : Fin 1 ↦ (2 : ℝ)) (0 : Fin 1 → ℝ) =
          Real.exp (-(1 / 10 ^ 6 : ℝ) * (u 0) ^ 2) := by
        rw [condGaussPrior_two_ratio hlam2 u]; congr 2; norm_num [lam2]
      have hmin : min 1 (Real.exp ((3 - s y' 0) * u 0) *
            Real.exp (-(1 / 10 ^ 6 : ℝ) * (u 0) ^ 2)) ≤
          Real.exp ((3 - s y' 0) * u 0 - (1 / 10 ^ 6 : ℝ) * (u 0) ^ 2) := by
        refine (min_le_right _ _).trans_eq ?_
        rw [← Real.exp_add]
        congr 1; ring
      calc (Real.exp (dotProduct u (s y')) / ergmPartition s u) *
            min 1 (Real.exp (dotProduct (0 - u) (s y' - s y)) *
              (condGaussPrior lam2 (fun _ ↦ 2) u / condGaussPrior lam2 (fun _ ↦ 2) 0))
        _ ≤ (Real.exp (s y' 0 * u 0) / ergmPartition s u) *
              Real.exp ((3 - s y' 0) * u 0 - (1 / 10 ^ 6 : ℝ) * (u 0) ^ 2) := by
            rw [hdot, hpr, show dotProduct u (s y') = s y' 0 * u 0 by simp [dotProduct, mul_comm]]
            exact mul_le_mul_of_nonneg_left hmin (div_nonneg (Real.exp_pos _).le
              (ergmPartition_pos s u).le)
        _ = Real.exp (3 * u 0 - (1 / 10 ^ 6 : ℝ) * (u 0) ^ 2) / ergmPartition s u := by
            rw [div_mul_eq_mul_div, ← Real.exp_add]
            congr 2; ring
    have hsum_le : genAuxExpectedAcceptProb s y (condGaussPrior lam2 (fun _ ↦ 2))
        q (fun θ' y' ↦ ergmProb s θ' y') 0 u ≤
        8 * (Real.exp (3 * u 0 - (1 / 10 ^ 6 : ℝ) * (u 0) ^ 2) / ergmPartition s u) := by
      rw [genAuxExpectedAcceptProb_def]
      calc ∑ y' : SimpleGraph (Fin 3), ergmProb s u y' *
            exchangeAcceptProb s y y' (condGaussPrior lam2 (fun _ ↦ 2)) q 0 u
        _ ≤ ∑ _y' : SimpleGraph (Fin 3),
              (Real.exp (3 * u 0 - (1 / 10 ^ 6 : ℝ) * (u 0) ^ 2) / ergmPartition s u) :=
            Finset.sum_le_sum fun y' _ ↦ hterm y'
        _ = (Fintype.card (SimpleGraph (Fin 3)) : ℝ) *
              (Real.exp (3 * u 0 - (1 / 10 ^ 6 : ℝ) * (u 0) ^ 2) / ergmPartition s u) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 8 * (Real.exp (3 * u 0 - (1 / 10 ^ 6 : ℝ) * (u 0) ^ 2) / ergmPartition s u) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast simpleGraph3_card_le)
              (div_nonneg (Real.exp_pos _).le (ergmPartition_pos s u).le)
    have hφ_le : φ u ≤ c := by
      dsimp only [φ]
      rw [gaussianInnovationDensity_diagSigmaMat hσ u]
      exact mul_le_of_le_one_right hc.le
        (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
          (by positivity)))
    have hratio_bd : Real.exp (3 * u 0 - (1 / 10 ^ 6 : ℝ) * (u 0) ^ 2) / ergmPartition s u ≤
        if u 0 ≤ 0 then Real.exp (3 * u 0) else Real.exp (-(1 / 10 ^ 6 : ℝ) * (u 0) ^ 2) := by
      split_ifs with hu0
      · have hZ1 : (1 : ℝ) ≤ ergmPartition s u := by
          have hbot := exp_dotProduct_le_ergmPartition s u ⊥
          simpa [s, dotProduct, triEdgeStat_bot] using hbot
        have hexp : Real.exp (3 * u 0 - (1 / 10 ^ 6 : ℝ) * (u 0) ^ 2) ≤ Real.exp (3 * u 0) :=
          Real.exp_le_exp.mpr (by linarith [show 0 ≤ (1 / 10 ^ 6 : ℝ) * (u 0) ^ 2 by positivity])
        exact (div_le_self (Real.exp_pos _).le hZ1).trans hexp
      · have hZ3 : Real.exp (3 * u 0) ≤ ergmPartition s u := by
          have htop := exp_dotProduct_le_ergmPartition s u ⊤
          simpa [s, dotProduct, triEdgeStat_top, mul_comm] using htop
        rw [sub_eq_add_neg, Real.exp_add, div_le_iff₀ (ergmPartition_pos s u)]
        calc Real.exp (3 * u 0) * Real.exp (-((1 / 10 ^ 6 : ℝ) * (u 0) ^ 2))
          _ ≤ ergmPartition s u * Real.exp (-((1 / 10 ^ 6 : ℝ) * (u 0) ^ 2)) :=
              mul_le_mul_of_nonneg_right hZ3 (Real.exp_pos _).le
          _ = Real.exp (-(1 / 10 ^ 6 : ℝ) * (u 0) ^ 2) * ergmPartition s u := by ring
    have hacc_nn : 0 ≤ genAuxExpectedAcceptProb s y (condGaussPrior lam2 (fun _ ↦ 2))
        q (fun θ' y' ↦ ergmProb s θ' y') 0 u :=
      genAuxExpectedAcceptProb_nonneg s y (condGaussPrior_pos hlam2 _)
        (fun a b ↦ (hφ_pos _).le) (fun a b ↦ (ergmProb_pos s a b).le) 0 u
    calc φ u * genAuxExpectedAcceptProb s y (condGaussPrior lam2 (fun _ ↦ 2))
          q (fun θ' y' ↦ ergmProb s θ' y') 0 u
      _ ≤ c * (8 * (Real.exp (3 * u 0 - (1 / 10 ^ 6 : ℝ) * (u 0) ^ 2) / ergmPartition s u)) :=
          mul_le_mul hφ_le hsum_le hacc_nn hc.le
      _ = (8 * c) * (Real.exp (3 * u 0 - (1 / 10 ^ 6 : ℝ) * (u 0) ^ 2) / ergmPartition s u) := by
          ring
      _ ≤ bound (u 0) := by
          dsimp only [bound]
          split_ifs with hu0
          · simp only [hu0, ↓reduceIte] at hratio_bd
            exact mul_le_mul_of_nonneg_left hratio_bd (by positivity)
          · simp only [hu0, ↓reduceIte] at hratio_bd
            exact mul_le_mul_of_nonneg_left hratio_bd (by positivity)
  have hq_meas : Measurable (Function.uncurry q) := by
    dsimp only [q, φ]
    exact (measurable_gaussianInnovationDensity (diagSigmaMat σ)).comp
      (measurable_snd.sub measurable_fst)
  have hint_lhs : Integrable fun u : Fin 1 → ℝ ↦
      φ u * genAuxExpectedAcceptProb s y (condGaussPrior lam2 (fun _ ↦ 2))
        q (fun θ' y' ↦ ergmProb s θ' y') 0 u := by
    refine (integrable_gaussianInnovationDensity hS).mono' ?_ ?_
    · refine ((measurable_gaussianInnovationDensity (diagSigmaMat σ)).mul
        ((measurable_genAuxExpectedAcceptProb s y (continuous_condGaussPrior lam2 _).measurable
          hq_meas (fun y' ↦ (continuous_ergmProb s y').measurable)).comp
          (measurable_const.prodMk measurable_id))).aestronglyMeasurable
    · filter_upwards with u
      have hnn := genAuxExpectedAcceptProb_nonneg s y (condGaussPrior_pos hlam2 (fun _ ↦ 2))
        (fun a b ↦ (hφ_pos (b - a)).le) (fun a b ↦ (ergmProb_pos s a b).le) 0 u
      have h1 := genAuxExpectedAcceptProb_le_one s y (condGaussPrior lam2 (fun _ ↦ 2)) q
        (fun a b ↦ (ergmProb_pos s a b).le) (fun a ↦ sum_ergmProb s a) 0 u
      rw [Real.norm_of_nonneg (mul_nonneg (hφ_pos u).le hnn)]
      exact mul_le_of_le_one_right (hφ_pos u).le h1
  have hint_left : IntegrableOn bound (Iic 0) :=
    IntegrableOn.congr_fun (integral_Iic_zero_exp_three_le.1.const_mul (8 * c))
      (fun x hx ↦ by simp [bound, mem_Iic.mp hx]) measurableSet_Iic
  have hint_right : IntegrableOn bound (Ioi 0) :=
    IntegrableOn.congr_fun
      ((integrable_exp_neg_mul_sq (by positivity : (0 : ℝ) < 1 / 10 ^ 6)).integrableOn.const_mul
        (8 * c))
      (fun x hx ↦ by simp [bound, not_le.mpr (mem_Ioi.mp hx)]) measurableSet_Ioi
  have hint_bound : Integrable bound := by
    rw [← integrableOn_univ, ← Set.union_compl_self (Iic (0 : ℝ)), Set.compl_Iic]
    exact hint_left.union hint_right
  have hint_bound_1 : Integrable (fun u : Fin 1 → ℝ ↦ bound (u 0)) :=
    (volume_preserving_fun1.integrable_comp_emb
      (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding).mpr hint_bound
  have hle_int : (∫ u : Fin 1 → ℝ, φ u *
        genAuxExpectedAcceptProb s y (condGaussPrior lam2 (fun _ ↦ 2))
          q (fun θ' y' ↦ ergmProb s θ' y') 0 u) ≤
      ∫ x : ℝ, bound x := by
    calc (∫ u : Fin 1 → ℝ, φ u *
          genAuxExpectedAcceptProb s y (condGaussPrior lam2 (fun _ ↦ 2))
            q (fun θ' y' ↦ ergmProb s θ' y') 0 u)
      _ ≤ ∫ u : Fin 1 → ℝ, bound (u 0) := integral_mono hint_lhs hint_bound_1 hpt_le
      _ = ∫ x : ℝ, bound x := volume_preserving_fun1.integral_comp' (g := bound)
  have hsplit : ∫ x : ℝ, bound x = (∫ x in Iic (0 : ℝ), bound x) + ∫ x in Ioi (0 : ℝ), bound x := by
    rw [← Set.compl_Iic]
    exact (integral_add_compl measurableSet_Iic hint_bound).symm
  have hleft_val : ∫ x in Iic (0 : ℝ), bound x ≤ 8 * c := by
    have hcongr : ∫ x in Iic (0 : ℝ), bound x = (8 * c) * ∫ x in Iic (0 : ℝ), Real.exp (3 * x) := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Iic fun x hx ↦ by simp [bound, mem_Iic.mp hx]
    rw [hcongr]
    exact mul_le_of_le_one_right (by positivity) integral_Iic_zero_exp_three_le.2
  have hright_val : ∫ x in Ioi (0 : ℝ), bound x = 8 * c * (10 ^ 3 * Real.sqrt Real.pi / 2) := by
    have hcongr : ∫ x in Ioi (0 : ℝ), bound x =
        (8 * c) * ∫ x in Ioi (0 : ℝ), Real.exp (-(1 / 10 ^ 6 : ℝ) * x ^ 2) := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by
        simp [bound, not_le.mpr (mem_Ioi.mp hx)]
    rw [hcongr, integral_gaussian_Ioi (1 / 10 ^ 6 : ℝ)]
    have hsq : Real.sqrt (Real.pi / (1 / 10 ^ 6 : ℝ)) = 10 ^ 3 * Real.sqrt Real.pi := by
      rw [div_div_eq_mul_div, div_one, mul_comm,
        show (10 : ℝ) ^ 6 = (10 ^ 3) ^ 2 by norm_num,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num)]
    rw [hsq]
  have hsqrt2_gt : (7 / 5 : ℝ) < Real.sqrt 2 :=
    Real.lt_sqrt_of_sq_lt (by norm_num)
  have hsqrt2pi_gt : (2 : ℝ) < Real.sqrt (2 * Real.pi) :=
    Real.lt_sqrt_of_sq_lt (by linarith [Real.pi_gt_three])
  have hc_lt : c < (2 : ℝ)⁻¹ * σ⁻¹ := by
    dsimp only [c]
    exact mul_lt_mul_of_pos_right (inv_strictAnti₀ (by positivity) hsqrt2pi_gt) (by positivity)
  have hright_lt : 8 * c * (10 ^ 3 * Real.sqrt Real.pi / 2) < 0.0029 := by
    have hsimp : 8 * c * (10 ^ 3 * Real.sqrt Real.pi / 2) = 4 / (10 ^ 3 * Real.sqrt 2) := by
      dsimp only [c, σ]
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
      have h2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      field_simp [hpi.ne', h2.ne']
      norm_num
    rw [hsimp, div_lt_iff₀ (by positivity)]
    linarith
  have hleft_lt : 8 * c < 0.0001 := by
    have : 8 * ((2 : ℝ)⁻¹ * σ⁻¹) = 4 / 10 ^ 6 := by simp [σ]; ring
    linarith [mul_lt_mul_of_pos_left hc_lt (by norm_num : (0 : ℝ) < 8)]
  linarith

/-- Lower bound `0.186 < ...` on the expected acceptance probability when the auxiliary network is
`⊥` on `SimpleGraph (Fin 3)` with `y = ⊤` and `t₀ = 2`. -/
theorem accept_prob_window_lower_bound :
    let s := triEdgeStat
    let y : SimpleGraph (Fin 3) := ⊤
    let lam2 : ℝ := 1 / 2000000
    let σ : ℝ := 10 ^ 6
    let φ := gaussianInnovationDensity (diagSigmaMat σ)
    let q : (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ := fun θ θ' ↦ φ (θ' - θ)
    0.186 < ∫ u : Fin 1 → ℝ, φ u *
      exchangeAcceptProb s y ⊥ (condGaussPrior lam2 (fun _ ↦ 2)) q 0 u := by
  intro s y lam2 σ φ q
  have hσ : 0 < σ := by positivity
  have hlam2 : 0 < lam2 := by positivity
  have hS : (diagSigmaMat σ).PosDef := posDef_diagSigmaMat hσ
  have hφ_symm := gaussianInnovationDensity_symm (diagSigmaMat σ)
  have hφ_pos := gaussianInnovationDensity_pos hS
  let W : Set ℝ := Icc ((10 : ℝ) ^ 5) ((10 : ℝ) ^ 6)
  let c : ℝ := (Real.sqrt (2 * Real.pi))⁻¹ * σ⁻¹
  have hc : 0 < c := by positivity
  let f : ℝ → ℝ := fun x ↦
    c * Real.exp (-x ^ 2 / (2 * σ ^ 2)) * min 1 (Real.exp (3 * x - (1 / 10 ^ 6 : ℝ) * x ^ 2))
  have hf_eq : (fun u : Fin 1 → ℝ ↦
      φ u * exchangeAcceptProb s y ⊥ (condGaussPrior lam2 (fun _ ↦ 2)) q 0 u) =
      fun u ↦ f (u 0) := by
    ext u
    have hq_symm : q u 0 / q 0 u = 1 := by
      dsimp only [q, φ]; rw [sub_zero, zero_sub, hφ_symm u, div_self (hφ_pos u).ne']
    have hdot : dotProduct (0 - u) (s ⊥ - s y) = 3 * u 0 := by
      dsimp only [s, y]
      simp only [dotProduct, Fin.sum_univ_one, Pi.sub_apply, Pi.zero_apply,
        triEdgeStat_bot, triEdgeStat_top]
      ring
    have hpr : condGaussPrior lam2 (fun _ : Fin 1 ↦ (2 : ℝ)) u /
        condGaussPrior lam2 (fun _ : Fin 1 ↦ (2 : ℝ)) (0 : Fin 1 → ℝ) =
        Real.exp (-(1 / 10 ^ 6 : ℝ) * (u 0) ^ 2) := by
      rw [condGaussPrior_two_ratio hlam2 u]; congr 2; norm_num [lam2]
    dsimp only [φ, f, c]
    rw [gaussianInnovationDensity_diagSigmaMat hσ u, exchangeAcceptProb_def, exchangeRatio_def,
      hq_symm, hdot, hpr, mul_one, ← Real.exp_add,
      show 3 * u 0 + -(1 / 10 ^ 6 : ℝ) * u 0 ^ 2 = 3 * u 0 - (1 / 10 ^ 6 : ℝ) * u 0 ^ 2 by ring]
  have hf_int1 : Integrable (fun u : Fin 1 → ℝ ↦ f (u 0)) := by
    rw [← hf_eq]
    refine (integrable_gaussianInnovationDensity hS).mono' ?_ ?_
    · refine ((measurable_gaussianInnovationDensity (diagSigmaMat σ)).mul ?_).aestronglyMeasurable
      have hex : Measurable fun u : Fin 1 → ℝ ↦
          exchangeAcceptProb s y ⊥ (condGaussPrior lam2 (fun _ ↦ 2)) q 0 u := by
        simp only [exchangeAcceptProb_def, exchangeRatio_def, dotProduct, Fin.sum_univ_one]
        refine measurable_const.min (((Real.continuous_exp.measurable.comp (by fun_prop)).mul
          (((continuous_condGaussPrior lam2 _).measurable).div measurable_const)).mul
          (((measurable_gaussianInnovationDensity (diagSigmaMat σ)).comp
            (measurable_const.sub measurable_id)).div
            ((measurable_gaussianInnovationDensity (diagSigmaMat σ)).comp
              (measurable_id.sub measurable_const))))
      exact hex
    · filter_upwards with u
      have hq_nn : ∀ a b, 0 ≤ q a b := fun a b ↦ (hφ_pos (b - a)).le
      have hnn := exchangeAcceptProb_nonneg s y ⊥ (condGaussPrior_pos hlam2 (fun _ ↦ 2) 0).le
        (condGaussPrior_pos hlam2 (fun _ ↦ 2) u).le (hq_nn _ _) (hq_nn _ _)
      have h1 := exchangeAcceptProb_le_one s y ⊥ (condGaussPrior lam2 (fun _ ↦ 2)) q 0 u
      rw [Real.norm_of_nonneg (mul_nonneg (hφ_pos u).le hnn)]
      exact mul_le_of_le_one_right (hφ_pos u).le h1
  have hf_int : Integrable f :=
    (volume_preserving_fun1.integrable_comp_emb
      (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding).mp hf_int1
  have hf_rew : (∫ u : Fin 1 → ℝ, φ u *
      exchangeAcceptProb s y ⊥ (condGaussPrior lam2 (fun _ ↦ 2)) q 0 u) = ∫ x : ℝ, f x := by
    rw [hf_eq]; exact volume_preserving_fun1.integral_comp' (g := f)
  have hf_nn : ∀ x : ℝ, 0 ≤ f x := fun x ↦ by
    dsimp only [f]
    exact mul_nonneg (mul_nonneg hc.le (Real.exp_pos _).le)
      (le_min zero_le_one (Real.exp_pos _).le)
  have hf_ge : ∫ x in W, f x ≤ ∫ x : ℝ, f x :=
    setIntegral_le_integral hf_int (Eventually.of_forall hf_nn)
  have hwindow_lb : ∀ x ∈ W, c * Real.exp (-(1 / 2 : ℝ)) ≤ f x := fun x hx ↦ by
    obtain ⟨hx1, hx2⟩ := mem_Icc.mp hx
    have hacc1 : 1 ≤ Real.exp (3 * x - (1 / 10 ^ 6 : ℝ) * x ^ 2) :=
      Real.one_le_exp (by nlinarith [show (10 : ℝ) ^ 5 ≤ x from hx1, show x ≤ 10 ^ 6 from hx2])
    have hexp_ge : Real.exp (-(1 / 2 : ℝ)) ≤ Real.exp (-x ^ 2 / (2 * σ ^ 2)) := by
      refine Real.exp_le_exp.mpr ?_
      have hxsq : x ^ 2 ≤ σ ^ 2 := by nlinarith [show x ≤ σ from hx2, show (0 : ℝ) ≤ x by linarith]
      rw [neg_div, le_neg, neg_neg, div_le_iff₀ (by positivity)]
      linarith
    dsimp only [f]
    rw [min_eq_left hacc1, mul_one]
    exact mul_le_mul_of_nonneg_left hexp_ge hc.le
  have hconst_int : IntegrableOn (fun _ : ℝ ↦ c * Real.exp (-(1 / 2 : ℝ))) W :=
    integrableOn_const (hs := measure_Icc_lt_top.ne)
  have hW_int : IntegrableOn f W := hf_int.integrableOn
  have hconst_le : (volume.real W) * (c * Real.exp (-(1 / 2 : ℝ))) ≤ ∫ x in W, f x := by
    rw [← smul_eq_mul, ← setIntegral_const]
    exact setIntegral_mono_on hconst_int hW_int measurableSet_Icc hwindow_lb
  have hvolW : volume.real W = 9 * 10 ^ 5 := by
    rw [measureReal_def, Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  have hexp_lb : (7 / 8 : ℝ) ^ 4 ≤ Real.exp (-(1 / 2 : ℝ)) := by
    have h1 : (7 / 8 : ℝ) ≤ Real.exp (-(1 / 8 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 8 : ℝ))]
    calc (7 / 8 : ℝ) ^ 4
      _ ≤ (Real.exp (-(1 / 8 : ℝ))) ^ 4 := pow_le_pow_left₀ (by norm_num) h1 4
      _ = Real.exp (-(1 / 2 : ℝ)) := by rw [← Real.exp_nat_mul]; norm_num
  have hsqrt2pi_lt : Real.sqrt (2 * Real.pi) < 283 / 100 :=
    Real.sqrt_lt' (by norm_num) |>.mpr (by linarith [Real.pi_lt_four])
  have hc_lb : (100 / 283 : ℝ) * σ⁻¹ < c := by
    dsimp only [c]
    have hinv_eq : (283 / 100 : ℝ)⁻¹ = 100 / 283 := by norm_num
    rw [← hinv_eq]
    exact mul_lt_mul_of_pos_right (inv_strictAnti₀ (Real.sqrt_pos.mpr (by positivity)) hsqrt2pi_lt)
      (by positivity)
  have hprod1 : (100 / 283 : ℝ) * σ⁻¹ * (7 / 8 : ℝ) ^ 4 < c * Real.exp (-(1 / 2 : ℝ)) := by
    calc (100 / 283 : ℝ) * σ⁻¹ * (7 / 8 : ℝ) ^ 4
      _ < c * (7 / 8 : ℝ) ^ 4 := mul_lt_mul_of_pos_right hc_lb (by positivity)
      _ ≤ c * Real.exp (-(1 / 2 : ℝ)) := mul_le_mul_of_nonneg_left hexp_lb hc.le
  have hprod_gt : (0.186 : ℝ) < (9 * 10 ^ 5) * (c * Real.exp (-(1 / 2 : ℝ))) := by
    calc (0.186 : ℝ)
      _ < (9 * 10 ^ 5) * ((100 / 283 : ℝ) * σ⁻¹ * (7 / 8 : ℝ) ^ 4) := by norm_num [σ]
      _ < (9 * 10 ^ 5) * (c * Real.exp (-(1 / 2 : ℝ))) :=
          mul_lt_mul_of_pos_left hprod1 (by positivity)
  rw [hf_rew]
  linarith [hvolW ▸ hconst_le]

end Papers.arxiv_2608_25280

end
