module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chon Wai Ho, Sumeetpal S. Singh, Jiaqi Guo,
   "Bayesian learning for the stochastic shortest path problem", arXiv:2606.04845 (v1),
   https://arxiv.org/abs/2606.04845. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_04845.GaussianMixturePosterior

import TauCeti.Probability.MarkovChain.MarkovProperty

/-!
# Non-Goal Recurrent States, Maximum Reachability Vector `u`, and Likelihood Invariance

Formalization of Appendix Section `apd:nondecaylkhproof` and Section 4.1 (`lem:loopthm`) of
`arXiv:2606.04845v1` under standard Lean axioms:

- Lemma 7 (`\label{lem:nongoalrecurstate}`): equivalence between existence of improper policies
  and existence of recurrent non-goal states, with `markovChainLaw` hitting equivalence.
- Non-stationary deterministic policies `\widetilde{M}`, maximum reachability vector `u`
  (Equation `\label{eqn:maxprob_u}`), stationary policy attainment via discounted limits, and
  Bellman equation at recurrent `s^r`.
- Reachable ancestor set `\mathcal{C}^r`, greedy cone `\mathcal{O}`, and Lemma 8
  (`\label{lem:theta_plus_c_u}`): max-linearity on `θ + c u` (`c \geq 0`).
- Lemma 1 (`\label{lem:loopthm}`) and Remark 4: translation invariance of both the Gaussian-kernel
  approximate likelihood `\hat{L}_\epsilon(\theta | \mathcal{D}_\tau)` and the noisy-Gaussian
  observation likelihood along `θ + c u` on `\mathcal{O}^\phi` (`c > 0`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology TauCeti.Probability
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2606_04845

private lemma tendsto_sum_finset {ι : Type*} (t : Finset ι) {f : ι → ℕ → ℝ} {l : ι → ℝ}
    (hf : ∀ i ∈ t, Tendsto (f i) atTop (𝓝 (l i))) :
    Tendsto (fun n ↦ ∑ i ∈ t, f i n) atTop (𝓝 (∑ i ∈ t, l i)) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

section NonStationaryReachability

/-- Non-stationary deterministic policy `(μ_t)_{t ≥ 0} ∈ \widetilde{M}` (`appendix.tex:401`). -/
abbrev NonStatDetPolicy (S A : Type*) : Type _ := ℕ → S → A

namespace FiniteMDP

variable {S : Type*} {A : Type*} [Fintype S] [Fintype A] (M : FiniteMDP S A)

private lemma sum_trans_toReal_eq_one (s : S) (a : A) :
    ∑ s' : S, (M.trans s a s').toReal = 1 := by
  have htot : ∑ s' : S, M.trans s a s' = 1 := by
    have h := (M.trans s a).tsum_coe
    rwa [tsum_fintype] at h
  rw [← ENNReal.toReal_sum (fun _ _ ↦ PMF.apply_ne_top _ _), htot, ENNReal.toReal_one]

/-- Admissibility of a non-stationary deterministic policy `μ' : ℕ → S → A`. -/
def IsAdmissibleNonStatDetPolicy (μ' : NonStatDetPolicy S A) : Prop :=
  ∀ (t : ℕ) (s : S), μ' t s ∈ M.admissible s

lemma isAdmissibleNonStatDetPolicy_const {μ : S → A} :
    M.IsAdmissibleNonStatDetPolicy (fun _ ↦ μ) ↔ M.IsAdmissibleDetPolicy μ :=
  ⟨fun h s ↦ h 0 s, fun h _ s ↦ h s⟩

/-- Finite-horizon state-to-`sr` hitting probability
`p^{μ'}(∃ u ∈ [t₀, t₀ + k), S_u = sr | S_{t₀} = s)` for non-stationary policies `μ'`. -/
def stateHitWithin [DecidableEq S] (sr : S) (μ' : NonStatDetPolicy S A) (t₀ : ℕ) :
    ℕ → S → ℝ
  | 0, _ => 0
  | k + 1, s =>
    if s = sr then 1
    else ∑ s' : S, (M.trans s (μ' t₀ s) s').toReal * stateHitWithin sr μ' (t₀ + 1) k s'

lemma stateHitWithin_zero [DecidableEq S] (sr : S) (μ' : NonStatDetPolicy S A)
    (t₀ : ℕ) (s : S) : M.stateHitWithin sr μ' t₀ 0 s = 0 := rfl

lemma stateHitWithin_succ [DecidableEq S] (sr : S) (μ' : NonStatDetPolicy S A)
    (t₀ k : ℕ) (s : S) :
    M.stateHitWithin sr μ' t₀ (k + 1) s =
      if s = sr then 1
      else ∑ s' : S, (M.trans s (μ' t₀ s) s').toReal * M.stateHitWithin sr μ' (t₀ + 1) k s' :=
  rfl

lemma stateHitWithin_nonneg [DecidableEq S] (sr : S) (μ' : NonStatDetPolicy S A) :
    ∀ (k t₀ : ℕ) (s : S), 0 ≤ M.stateHitWithin sr μ' t₀ k s
  | 0, _, _ => le_rfl
  | k + 1, t₀, s => by
    rw [stateHitWithin_succ]
    split_ifs
    · positivity
    · exact Finset.sum_nonneg fun s' _ ↦
        mul_nonneg ENNReal.toReal_nonneg (stateHitWithin_nonneg sr μ' k (t₀ + 1) s')

lemma stateHitWithin_le_one [DecidableEq S] (sr : S) (μ' : NonStatDetPolicy S A) :
    ∀ (k t₀ : ℕ) (s : S), M.stateHitWithin sr μ' t₀ k s ≤ 1
  | 0, _, _ => by simp [stateHitWithin_zero]
  | k + 1, t₀, s => by
    rw [stateHitWithin_succ]
    split_ifs
    · exact le_rfl
    · calc ∑ s' : S, (M.trans s (μ' t₀ s) s').toReal * M.stateHitWithin sr μ' (t₀ + 1) k s'
          ≤ ∑ s' : S, (M.trans s (μ' t₀ s) s').toReal * 1 := by
            refine Finset.sum_le_sum fun s' _ ↦
              mul_le_mul_of_nonneg_left (stateHitWithin_le_one sr μ' k (t₀ + 1) s')
                ENNReal.toReal_nonneg
        _ = 1 := by
            simp only [mul_one, M.sum_trans_toReal_eq_one]

lemma stateHitWithin_mono [DecidableEq S] (sr : S) (μ' : NonStatDetPolicy S A) :
    ∀ {k₁ k₂ : ℕ}, k₁ ≤ k₂ → ∀ (t₀ : ℕ) (s : S),
      M.stateHitWithin sr μ' t₀ k₁ s ≤ M.stateHitWithin sr μ' t₀ k₂ s := by
  have hstep : ∀ (k t₀ : ℕ) (s : S),
      M.stateHitWithin sr μ' t₀ k s ≤ M.stateHitWithin sr μ' t₀ (k + 1) s := by
    intro k
    induction k with
    | zero =>
      intro t₀ s
      exact M.stateHitWithin_nonneg sr μ' 1 t₀ s
    | succ k ih =>
      intro t₀ s
      rw [stateHitWithin_succ, stateHitWithin_succ]
      split_ifs
      · exact le_rfl
      · exact Finset.sum_le_sum fun s' _ ↦
          mul_le_mul_of_nonneg_left (ih (t₀ + 1) s') ENNReal.toReal_nonneg
  intro k₁ k₂ hk t₀ s
  induction hk with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (hstep _ t₀ s)

lemma stateHitWithin_const [DecidableEq S] (sr : S) (μ : S → A) :
    ∀ (k t₀ t₁ : ℕ) (s : S),
      M.stateHitWithin sr (fun _ ↦ μ) t₀ k s = M.stateHitWithin sr (fun _ ↦ μ) t₁ k s
  | 0, _, _, _ => rfl
  | k + 1, t₀, t₁, s => by
    simp only [stateHitWithin_succ]
    split_ifs
    · rfl
    · refine Finset.sum_congr rfl fun s' _ ↦ ?_
      rw [stateHitWithin_const sr μ k (t₀ + 1) (t₁ + 1) s']

/-- Infinite-horizon state-to-`sr` hitting probability starting from state `s` at time `t₀`. -/
def stateHitProb [DecidableEq S] (sr : S) (μ' : NonStatDetPolicy S A) (t₀ : ℕ) (s : S) : ℝ :=
  ⨆ k : ℕ, M.stateHitWithin sr μ' t₀ k s

/-- Finite-horizon hitting probability `p^{μ'}(∃ t ∈ [1, k], S_t = sr | S_0 = s, A_0 = a)`. -/
def saHitWithin [DecidableEq S] (sr : S) (μ' : NonStatDetPolicy S A) (k : ℕ) (s : S) (a : A) :
    ℝ :=
  ∑ s' : S, (M.trans s a s').toReal * M.stateHitWithin sr μ' 1 k s'

lemma saHitWithin_def [DecidableEq S] (sr : S) (μ' : NonStatDetPolicy S A) (k : ℕ) (s : S)
    (a : A) :
    M.saHitWithin sr μ' k s a = ∑ s' : S, (M.trans s a s').toReal * M.stateHitWithin sr μ' 1 k s' :=
  rfl

lemma saHitWithin_nonneg [DecidableEq S] (sr : S) (μ' : NonStatDetPolicy S A) (k : ℕ) (s : S)
    (a : A) : 0 ≤ M.saHitWithin sr μ' k s a :=
  Finset.sum_nonneg fun s' _ ↦
    mul_nonneg ENNReal.toReal_nonneg (M.stateHitWithin_nonneg sr μ' k 1 s')

lemma saHitWithin_le_one [DecidableEq S] (sr : S) (μ' : NonStatDetPolicy S A) (k : ℕ) (s : S)
    (a : A) : M.saHitWithin sr μ' k s a ≤ 1 := by
  calc M.saHitWithin sr μ' k s a
      ≤ ∑ s' : S, (M.trans s a s').toReal * 1 :=
        Finset.sum_le_sum fun s' _ ↦
          mul_le_mul_of_nonneg_left (M.stateHitWithin_le_one sr μ' k 1 s') ENNReal.toReal_nonneg
    _ = 1 := by
        simp only [mul_one, M.sum_trans_toReal_eq_one]

lemma saHitWithin_mono [DecidableEq S] (sr : S) (μ' : NonStatDetPolicy S A) {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) (s : S) (a : A) :
    M.saHitWithin sr μ' k₁ s a ≤ M.saHitWithin sr μ' k₂ s a :=
  Finset.sum_le_sum fun s' _ ↦
    mul_le_mul_of_nonneg_left (M.stateHitWithin_mono sr μ' hk 1 s') ENNReal.toReal_nonneg

/-- Hitting probability `p^{μ'}(S_t = sr for some t ≥ 1 | S_0 = s, A_0 = a)` (`eqn:maxprob_u`). -/
def saHitProb [DecidableEq S] (sr : S) (μ' : NonStatDetPolicy S A) (s : S) (a : A) : ℝ :=
  ⨆ k : ℕ, M.saHitWithin sr μ' (k + 1) s a

lemma saHitProb_eq_sum_stateHitProb [DecidableEq S] (sr : S) (μ' : NonStatDetPolicy S A)
    (s : S) (a : A) :
    M.saHitProb sr μ' s a = ∑ s' : S, (M.trans s a s').toReal * M.stateHitProb sr μ' 1 s' := by
  have hb_state : ∀ s' : S, BddAbove (Set.range fun k : ℕ ↦ M.stateHitWithin sr μ' 1 k s') :=
    fun s' ↦ ⟨1, Set.forall_mem_range.2 fun k ↦ M.stateHitWithin_le_one sr μ' k 1 s'⟩
  have ht_sum : Tendsto (fun k : ℕ ↦ M.saHitWithin sr μ' k s a) atTop
      (𝓝 (∑ s' : S, (M.trans s a s').toReal * M.stateHitProb sr μ' 1 s')) := by
    simp only [saHitWithin_def, stateHitProb]
    refine tendsto_sum_finset Finset.univ fun s' _ ↦ ?_
    exact tendsto_const_nhds.mul (tendsto_atTop_ciSup (fun _ _ h ↦
      M.stateHitWithin_mono sr μ' h 1 s') (hb_state s'))
  have ht_shift : Tendsto (fun k : ℕ ↦ M.saHitWithin sr μ' (k + 1) s a) atTop
      (𝓝 (∑ s' : S, (M.trans s a s').toReal * M.stateHitProb sr μ' 1 s')) :=
    ht_sum.comp (tendsto_add_atTop_nat 1)
  have ht_sup : Tendsto (fun k : ℕ ↦ M.saHitWithin sr μ' (k + 1) s a) atTop
      (𝓝 (M.saHitProb sr μ' s a)) :=
    tendsto_atTop_ciSup (fun _ _ h ↦ M.saHitWithin_mono sr μ' (Nat.succ_le_succ h) s a)
      ⟨1, Set.forall_mem_range.2 fun k ↦ M.saHitWithin_le_one sr μ' (k + 1) s a⟩
  exact tendsto_nhds_unique ht_sup ht_shift

lemma stateHitProb_nonneg [DecidableEq S] (sr : S) (μ' : NonStatDetPolicy S A) (t₀ : ℕ)
    (s : S) : 0 ≤ M.stateHitProb sr μ' t₀ s :=
  (M.stateHitWithin_nonneg sr μ' 0 t₀ s).trans
    (le_ciSup ⟨1, Set.forall_mem_range.2 fun k ↦ M.stateHitWithin_le_one sr μ' k t₀ s⟩ 0)

lemma stateHitProb_le_one [DecidableEq S] (sr : S) (μ' : NonStatDetPolicy S A) (t₀ : ℕ)
    (s : S) : M.stateHitProb sr μ' t₀ s ≤ 1 :=
  ciSup_le fun k ↦ M.stateHitWithin_le_one sr μ' k t₀ s

lemma saHitProb_nonneg [DecidableEq S] (sr : S) (μ' : NonStatDetPolicy S A) (s : S) (a : A) :
    0 ≤ M.saHitProb sr μ' s a := by
  rw [saHitProb_eq_sum_stateHitProb]
  exact Finset.sum_nonneg fun s' _ ↦
    mul_nonneg ENNReal.toReal_nonneg (M.stateHitProb_nonneg sr μ' 1 s')

lemma saHitProb_le_one [DecidableEq S] (sr : S) (μ' : NonStatDetPolicy S A) (s : S) (a : A) :
    M.saHitProb sr μ' s a ≤ 1 :=
  ciSup_le fun k ↦ M.saHitWithin_le_one sr μ' (k + 1) s a

lemma stateHitWithin_stationary_eq_markovChainLaw [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S] (sr : S) (μ : S → A) :
    ∀ (k : ℕ) (s : S),
      M.stateHitWithin sr (fun _ ↦ μ) 0 k s =
        (markovChainLaw (Measure.dirac s) (M.stateKernel (detPolicy μ))
          {ω : ℕ → S | ∃ j < k, ω j = sr}).toReal
  | 0, s => by simp [stateHitWithin_zero]
  | k + 1, s => by
    let κ := M.stateKernel (detPolicy μ)
    rw [stateHitWithin_succ]
    have hmeas_lt : ∀ (m : ℕ) (target : S),
        MeasurableSet {ω : ℕ → S | ∃ j < m, ω j = target} := fun m target ↦ by
      rw [show {ω : ℕ → S | ∃ j < m, ω j = target} =
          ⋃ j : Fin m, (fun ω : ℕ → S ↦ ω j.1) ⁻¹' {target} by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_preimage, Set.mem_singleton_iff]
        exact ⟨fun ⟨j, hj, h⟩ ↦ ⟨⟨j, hj⟩, h⟩, fun ⟨j, h⟩ ↦ ⟨j.1, j.2, h⟩⟩]
      exact MeasurableSet.iUnion fun j ↦ (measurable_pi_apply j.1) (measurableSet_singleton target)
    by_cases hs : s = sr
    · subst hs
      have hae : ∀ᵐ ω ∂markovChainLaw (Measure.dirac s) κ, ω 0 = s :=
        TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero κ s
      have hmeas := hmeas_lt (k + 1) s
      have hprob : markovChainLaw (Measure.dirac s) κ {ω : ℕ → S | ∃ j < k + 1, ω j = s} = 1 := by
        rw [← prob_compl_eq_zero_iff hmeas]
        refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.1 hae)
        intro h0
        exact hω ⟨0, Nat.zero_lt_succ k, h0⟩
      rw [ite_eq_left rfl, hprob, ENNReal.toReal_one]
    · rw [ite_eq_right hs]
      have hae : ∀ᵐ ω ∂markovChainLaw (Measure.dirac s) κ, ω 0 = s :=
        TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero κ s
      let E : Set (ℕ → S) := {ω : ℕ → S | ∃ j < k, ω j = sr}
      have hE_meas : MeasurableSet E := hmeas_lt k sr
      have hset_ae :
          ({ω : ℕ → S | ∃ j < k + 1, ω j = sr} : Set (ℕ → S)) =ᵐ[markovChainLaw (Measure.dirac s) κ]
            ((TauCeti.Probability.shift S)^[1] ⁻¹' E) := by
        filter_upwards [hae] with ω hω0
        simp only [Set.mem_ofPred_eq, Set.mem_preimage, E, TauCeti.Probability.shift_iterate_apply]
        constructor
        · rintro ⟨j, hj, hωj⟩
          rcases j with _ | j
          · exact False.elim (hs (hω0.symm.trans hωj))
          · exact ⟨j, Nat.lt_of_succ_lt_succ hj, hωj⟩
        · rintro ⟨j, hj, hωj⟩
          exact ⟨j + 1, Nat.succ_lt_succ hj, hωj⟩
      have hbind_dirac : (κ ^ 1 : Kernel S S) ∘ₘ Measure.dirac s = κ s := by
        ext T hT
        rw [Measure.bind_apply hT (Kernel.measurable _).aemeasurable, lintegral_dirac, pow_one]
      have hm_eq :
          markovChainLaw (Measure.dirac s) κ {ω : ℕ → S | ∃ j < k + 1, ω j = sr} =
            markovChainLaw (κ s) κ E := by
        rw [measure_congr hset_ae,
          ← Measure.map_apply (TauCeti.Probability.measurable_shift_iterate 1) hE_meas,
          Measure.markovChainLaw_map_shift_iterate, hbind_dirac]
      have hcomp_eq :
          markovChainLaw (κ s) κ E =
            ∑ s' : S, M.trans s (μ s) s' * markovChainLaw (Measure.dirac s') κ E := by
        rw [Measure.markovChainLaw_eq_comp,
          Measure.bind_apply hE_meas (Kernel.measurable _).aemeasurable, lintegral_fintype]
        refine Finset.sum_congr rfl fun s' _ ↦ ?_
        have hdir : κ.markovChainKernel s' E = markovChainLaw (Measure.dirac s') κ E := by
          rw [Measure.markovChainLaw_eq_comp,
            Measure.bind_apply hE_meas (Kernel.measurable _).aemeasurable, lintegral_dirac]
        rw [M.stateKernel_detPolicy_apply_singleton μ s s', mul_comm, hdir]
      rw [hm_eq, hcomp_eq, ENNReal.toReal_sum
        (fun s' _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (measure_ne_top _ _))]
      refine Finset.sum_congr rfl fun s' _ ↦ ?_
      rw [ENNReal.toReal_mul, M.stateHitWithin_const sr μ k 1 0 s',
        stateHitWithin_stationary_eq_markovChainLaw sr μ k s']

lemma isRecurrent_iff_saHitProb_eq_one [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S] (μ : S → A) (sr : S) :
    (M.stateKernel (detPolicy μ)).IsRecurrent sr ↔
      M.saHitProb sr (fun _ ↦ μ) sr (μ sr) = 1 := by
  let κ := M.stateKernel (detPolicy μ)
  rw [Kernel.isRecurrent_iff]
  have hhit : {ω : ℕ → S | hittingAfter (fun n ω ↦ ω n) {sr} 1 ω ≠ ⊤} =
      ⋃ k : ℕ, {ω : ℕ → S | ∃ t : ℕ, 1 ≤ t ∧ t ≤ k + 1 ∧ ω t = sr} := by
    ext ω
    simp only [Set.mem_ofPred_eq, ne_eq, hittingAfter_eq_top_iff, not_forall, not_not,
      Set.mem_iUnion, Set.mem_singleton_iff]
    constructor
    · rintro ⟨t, ht1, hωt⟩
      exact ⟨t, t, ht1, by omega, hωt⟩
    · rintro ⟨_, t, ht1, _, hωt⟩
      exact ⟨t, ht1, hωt⟩
  have hmono_set : Monotone (fun k : ℕ ↦ {ω : ℕ → S | ∃ t : ℕ, 1 ≤ t ∧ t ≤ k + 1 ∧ ω t = sr}) :=
    fun k₁ k₂ hk ω ⟨t, ht1, htk, hωt⟩ ↦ ⟨t, ht1, htk.trans (Nat.succ_le_succ hk), hωt⟩
  have hmeas_union : markovChainLaw (Measure.dirac sr) κ
      {ω : ℕ → S | hittingAfter (fun n ω ↦ ω n) {sr} 1 ω ≠ ⊤} =
      ⨆ k : ℕ, markovChainLaw (Measure.dirac sr) κ
        {ω : ℕ → S | ∃ t : ℕ, 1 ≤ t ∧ t ≤ k + 1 ∧ ω t = sr} := by
    rw [hhit]
    exact hmono_set.measure_iUnion
  have hterm : ∀ k : ℕ,
      (markovChainLaw (Measure.dirac sr) κ
        {ω : ℕ → S | ∃ t : ℕ, 1 ≤ t ∧ t ≤ k + 1 ∧ ω t = sr}).toReal =
        M.saHitWithin sr (fun _ ↦ μ) (k + 1) sr (μ sr) := by
    intro k
    let E : Set (ℕ → S) := {ω : ℕ → S | ∃ j < k + 1, ω j = sr}
    have hE_meas : MeasurableSet E := by
      rw [show E = ⋃ j : Fin (k + 1), (fun ω : ℕ → S ↦ ω j.1) ⁻¹' {sr} by
        ext ω
        simp only [E, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_preimage, Set.mem_singleton_iff]
        exact ⟨fun ⟨j, hj, h⟩ ↦ ⟨⟨j, hj⟩, h⟩, fun ⟨j, h⟩ ↦ ⟨j.1, j.2, h⟩⟩]
      exact MeasurableSet.iUnion fun j ↦ (measurable_pi_apply j.1) (measurableSet_singleton sr)
    have hpre : {ω : ℕ → S | ∃ t : ℕ, 1 ≤ t ∧ t ≤ k + 1 ∧ ω t = sr} =
        (TauCeti.Probability.shift S)^[1] ⁻¹' E := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, E, TauCeti.Probability.shift_iterate_apply]
      constructor
      · rintro ⟨t, ht1, htk, hωt⟩
        refine ⟨t - 1, by omega, ?_⟩
        simpa [Nat.sub_add_cancel ht1] using hωt
      · rintro ⟨j, hj, hωj⟩
        exact ⟨j + 1, by omega, by omega, hωj⟩
    have hbind_dirac : (κ ^ 1 : Kernel S S) ∘ₘ Measure.dirac sr = κ sr := by
      ext T hT
      rw [Measure.bind_apply hT (Kernel.measurable _).aemeasurable, lintegral_dirac, pow_one]
    have hm_eq :
        markovChainLaw (Measure.dirac sr) κ {ω : ℕ → S | ∃ t : ℕ, 1 ≤ t ∧ t ≤ k + 1 ∧ ω t = sr} =
          ∑ s' : S, M.trans sr (μ sr) s' * markovChainLaw (Measure.dirac s') κ E := by
      rw [hpre, ← Measure.map_apply (TauCeti.Probability.measurable_shift_iterate 1) hE_meas,
        Measure.markovChainLaw_map_shift_iterate, hbind_dirac, Measure.markovChainLaw_eq_comp,
        Measure.bind_apply hE_meas (Kernel.measurable _).aemeasurable, lintegral_fintype]
      refine Finset.sum_congr rfl fun s' _ ↦ ?_
      have hdir : κ.markovChainKernel s' E = markovChainLaw (Measure.dirac s') κ E := by
        rw [Measure.markovChainLaw_eq_comp,
          Measure.bind_apply hE_meas (Kernel.measurable _).aemeasurable, lintegral_dirac]
      rw [M.stateKernel_detPolicy_apply_singleton μ sr s', mul_comm, hdir]
    rw [hm_eq, ENNReal.toReal_sum
      (fun s' _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (measure_ne_top _ _)),
      saHitWithin_def]
    refine Finset.sum_congr rfl fun s' _ ↦ ?_
    rw [ENNReal.toReal_mul, M.stateHitWithin_const sr μ (k + 1) 1 0 s',
      M.stateHitWithin_stationary_eq_markovChainLaw sr μ (k + 1) s']
  have hle1 : markovChainLaw (Measure.dirac sr) κ
      {ω : ℕ → S | hittingAfter (fun n ω ↦ ω n) {sr} 1 ω ≠ ⊤} ≤ 1 := prob_le_one
  have hne_top : markovChainLaw (Measure.dirac sr) κ
      {ω : ℕ → S | hittingAfter (fun n ω ↦ ω n) {sr} 1 ω ≠ ⊤} ≠ ⊤ :=
    (hle1.trans_lt ENNReal.one_lt_top).ne
  have htoReal :
      (markovChainLaw (Measure.dirac sr) κ
        {ω : ℕ → S | hittingAfter (fun n ω ↦ ω n) {sr} 1 ω ≠ ⊤}).toReal =
        M.saHitProb sr (fun _ ↦ μ) sr (μ sr) := by
    have ht1 : Tendsto (fun k : ℕ ↦
        (markovChainLaw (Measure.dirac sr) κ
          {ω : ℕ → S | ∃ t : ℕ, 1 ≤ t ∧ t ≤ k + 1 ∧ ω t = sr}).toReal) atTop
        (𝓝 (markovChainLaw (Measure.dirac sr) κ
          {ω : ℕ → S | hittingAfter (fun n ω ↦ ω n) {sr} 1 ω ≠ ⊤}).toReal) := by
      refine (ENNReal.tendsto_toReal hne_top).comp ?_
      rw [hmeas_union]
      exact tendsto_atTop_iSup fun _ _ hle ↦ measure_mono (hmono_set hle)
    have ht2 : Tendsto (fun k : ℕ ↦ M.saHitWithin sr (fun _ ↦ μ) (k + 1) sr (μ sr)) atTop
        (𝓝 (M.saHitProb sr (fun _ ↦ μ) sr (μ sr))) :=
      tendsto_atTop_ciSup (fun _ _ hle ↦ M.saHitWithin_mono sr (fun _ ↦ μ)
        (Nat.succ_le_succ hle) sr (μ sr))
        ⟨1, Set.forall_mem_range.2 fun k ↦ M.saHitWithin_le_one sr (fun _ ↦ μ) (k + 1) sr (μ sr)⟩
    simp_rw [hterm] at ht1
    exact tendsto_nhds_unique ht1 ht2
  constructor
  · intro h
    rw [← htoReal, h, ENNReal.toReal_one]
  · intro h
    rw [← htoReal] at h
    exact (ENNReal.toReal_eq_one_iff _).1 h

/-- **Lemma 7 (`\label{lem:nongoalrecurstate}`, `appendix.tex:387-397`)**:
under Assumption 1, non-goal recurrent states exist iff improper deterministic stationary
policies exist. -/
theorem exists_improper_detPolicy_iff_exists_recurrent_ne_goal [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S] {sg : S} {ag : A} (hSSP : M.IsSSP sg ag) :
    (∃ μ : S → A, M.IsImproperDetPolicy sg μ) ↔
      ∃ (μ : S → A) (sr : S), M.IsAdmissibleDetPolicy μ ∧ sr ≠ sg ∧
        M.saHitProb sr (fun _ ↦ μ) sr (μ sr) = 1 := by
  constructor
  · rintro ⟨μ, hμ⟩
    obtain ⟨hadm, sr, hsr, hrec⟩ :=
      (M.improper_detPolicy_iff_exists_recurrent_ne_goal hSSP μ).1 hμ
    exact ⟨μ, sr, hadm, hsr, (M.isRecurrent_iff_saHitProb_eq_one μ sr).1 hrec⟩
  · rintro ⟨μ, sr, hadm, hsr, hhit⟩
    exact ⟨μ, (M.improper_detPolicy_iff_exists_recurrent_ne_goal hSSP μ).2
      ⟨hadm, sr, hsr, (M.isRecurrent_iff_saHitProb_eq_one μ sr).2 hhit⟩⟩

end FiniteMDP

end NonStationaryReachability

section MaxReachabilityDPAndAttainment

namespace FiniteMDP

variable {S : Type*} {A : Type*} [Fintype S] [Fintype A] (M : FiniteMDP S A)

/-- Finite-horizon Bellman-optimal reachability probability of `sr` within `< k` steps. -/
def optStateHitWithin [DecidableEq S] (sr : S) : ℕ → S → ℝ
  | 0, _ => 0
  | k + 1, s =>
    if s = sr then 1
    else finsetMax (M.admissible s) (M.nonempty_admissible s)
      fun a ↦ ∑ s' : S, (M.trans s a s').toReal * optStateHitWithin sr k s'

lemma optStateHitWithin_zero [DecidableEq S] (sr : S) (s : S) :
    M.optStateHitWithin sr 0 s = 0 := rfl

lemma optStateHitWithin_succ [DecidableEq S] (sr : S) (k : ℕ) (s : S) :
    M.optStateHitWithin sr (k + 1) s =
      if s = sr then 1
      else finsetMax (M.admissible s) (M.nonempty_admissible s)
        fun a ↦ ∑ s' : S, (M.trans s a s').toReal * M.optStateHitWithin sr k s' :=
  rfl

lemma optStateHitWithin_nonneg [DecidableEq S] (sr : S) :
    ∀ (k : ℕ) (s : S), 0 ≤ M.optStateHitWithin sr k s
  | 0, _ => le_rfl
  | k + 1, s => by
    rw [optStateHitWithin_succ]
    split_ifs
    · positivity
    · obtain ⟨a₀, ha₀⟩ := M.nonempty_admissible s
      refine le_trans ?_ (le_finsetMax_iff (M.nonempty_admissible s) ha₀)
      exact Finset.sum_nonneg fun s' _ ↦
        mul_nonneg ENNReal.toReal_nonneg (optStateHitWithin_nonneg sr k s')

lemma optStateHitWithin_le_one [DecidableEq S] (sr : S) :
    ∀ (k : ℕ) (s : S), M.optStateHitWithin sr k s ≤ 1
  | 0, _ => by simp [optStateHitWithin_zero]
  | k + 1, s => by
    rw [optStateHitWithin_succ]
    split_ifs
    · exact le_rfl
    · refine (finsetMax_le_iff _).2 fun a _ ↦ ?_
      calc ∑ s' : S, (M.trans s a s').toReal * M.optStateHitWithin sr k s'
          ≤ ∑ s' : S, (M.trans s a s').toReal * 1 :=
            Finset.sum_le_sum fun s' _ ↦
              mul_le_mul_of_nonneg_left (optStateHitWithin_le_one sr k s') ENNReal.toReal_nonneg
        _ = 1 := by
            simp only [mul_one, M.sum_trans_toReal_eq_one]

lemma optStateHitWithin_mono [DecidableEq S] (sr : S) :
    ∀ {k₁ k₂ : ℕ}, k₁ ≤ k₂ → ∀ s : S,
      M.optStateHitWithin sr k₁ s ≤ M.optStateHitWithin sr k₂ s := by
  have hstep : ∀ (k : ℕ) (s : S),
      M.optStateHitWithin sr k s ≤ M.optStateHitWithin sr (k + 1) s := by
    intro k
    induction k with
    | zero =>
      intro s
      exact M.optStateHitWithin_nonneg sr 1 s
    | succ k ih =>
      intro s
      rw [optStateHitWithin_succ, optStateHitWithin_succ]
      split_ifs
      · exact le_rfl
      · refine (finsetMax_le_iff _).2 fun a ha ↦ ?_
        refine le_trans ?_ (le_finsetMax_iff (M.nonempty_admissible s) ha)
        exact Finset.sum_le_sum fun s' _ ↦
          mul_le_mul_of_nonneg_left (ih s') ENNReal.toReal_nonneg
  intro k₁ k₂ hk s
  induction hk with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (hstep _ s)

lemma stateHitWithin_le_optStateHitWithin [DecidableEq S] (sr : S) {μ' : NonStatDetPolicy S A}
    (hμ' : M.IsAdmissibleNonStatDetPolicy μ') :
    ∀ (k t₀ : ℕ) (s : S), M.stateHitWithin sr μ' t₀ k s ≤ M.optStateHitWithin sr k s
  | 0, _, _ => le_rfl
  | k + 1, t₀, s => by
    rw [stateHitWithin_succ, optStateHitWithin_succ]
    split_ifs
    · exact le_rfl
    · refine le_trans ?_ (le_finsetMax_iff (M.nonempty_admissible s) (hμ' t₀ s))
      exact Finset.sum_le_sum fun s' _ ↦
        mul_le_mul_of_nonneg_left
          (stateHitWithin_le_optStateHitWithin sr hμ' k (t₀ + 1) s') ENNReal.toReal_nonneg

private lemma exists_witnessNonStat_optStateHitWithin [DecidableEq S] (sr : S) (K : ℕ) :
    ∃ μ' : NonStatDetPolicy S A, M.IsAdmissibleNonStatDetPolicy μ' ∧
      ∀ (t₀ k : ℕ) (s : S), t₀ + k = K + 1 →
        M.stateHitWithin sr μ' t₀ k s = M.optStateHitWithin sr k s := by
  classical
  let μ' : NonStatDetPolicy S A := fun t s ↦
    (finsetArgmax_nonempty (M.nonempty_admissible s)
      (fun a ↦ ∑ s' : S, (M.trans s a s').toReal * M.optStateHitWithin sr (K - t) s')).some
  have hμ' : M.IsAdmissibleNonStatDetPolicy μ' := fun t s ↦
    ((finsetArgmax_nonempty (M.nonempty_admissible s)
      (fun a ↦ ∑ s' : S, (M.trans s a s').toReal * M.optStateHitWithin sr (K - t) s')).some_mem).1
  refine ⟨μ', hμ', fun t₀ k ↦ ?_⟩
  induction k generalizing t₀ with
  | zero =>
    intro s _
    rfl
  | succ k ih =>
    intro s hsum
    rw [stateHitWithin_succ, optStateHitWithin_succ]
    split_ifs with hs
    · rfl
    · have hKt : K - t₀ = k := by omega
      have hmax : ∑ s' : S, (M.trans s (μ' t₀ s) s').toReal * M.optStateHitWithin sr k s' =
          finsetMax (M.admissible s) (M.nonempty_admissible s)
            (fun a ↦ ∑ s' : S, (M.trans s a s').toReal * M.optStateHitWithin sr k s') := by
        have hmem := (finsetArgmax_nonempty (M.nonempty_admissible s)
          (fun a ↦ ∑ s' : S, (M.trans s a s').toReal * M.optStateHitWithin sr (K - t₀) s')).some_mem
        have heq := ((mem_finsetArgmax_iff_eq_finsetMax (M.nonempty_admissible s)).1 hmem).2
        simpa [hKt, μ'] using heq
      rw [← hmax]
      refine Finset.sum_congr rfl fun s' _ ↦ ?_
      rw [ih (t₀ + 1) s' (by omega)]

/-- Maximum probability of reaching `sr` from state `s`: `⨆ k, optStateHitWithin sr k s`. -/
def maxReachState [DecidableEq S] (sr : S) (s : S) : ℝ :=
  ⨆ k : ℕ, M.optStateHitWithin sr k s

lemma maxReachState_nonneg [DecidableEq S] (sr : S) (s : S) : 0 ≤ M.maxReachState sr s :=
  (M.optStateHitWithin_nonneg sr 0 s).trans
    (le_ciSup ⟨1, Set.forall_mem_range.2 fun k ↦ M.optStateHitWithin_le_one sr k s⟩ 0)

lemma maxReachState_le_one [DecidableEq S] (sr : S) (s : S) : M.maxReachState sr s ≤ 1 :=
  ciSup_le fun k ↦ M.optStateHitWithin_le_one sr k s

/-- State-action maximum reachability `u_{ν(s, a)}` (`eqn:maxprob_u`):
`∑ s', p^S(s' | s, a) * maxReachState sr s'`. -/
def maxReachSA [DecidableEq S] (sr : S) (s : S) (a : A) : ℝ :=
  ∑ s' : S, (M.trans s a s').toReal * M.maxReachState sr s'

lemma maxReachSA_nonneg [DecidableEq S] (sr : S) (s : S) (a : A) :
    0 ≤ M.maxReachSA sr s a :=
  Finset.sum_nonneg fun s' _ ↦
    mul_nonneg ENNReal.toReal_nonneg (M.maxReachState_nonneg sr s')

lemma maxReachSA_le_one [DecidableEq S] (sr : S) (s : S) (a : A) :
    M.maxReachSA sr s a ≤ 1 := by
  calc M.maxReachSA sr s a
      ≤ ∑ s' : S, (M.trans s a s').toReal * 1 :=
        Finset.sum_le_sum fun s' _ ↦
          mul_le_mul_of_nonneg_left (M.maxReachState_le_one sr s') ENNReal.toReal_nonneg
    _ = 1 := by
        simp only [mul_one, M.sum_trans_toReal_eq_one]

lemma saHitProb_le_maxReachSA [DecidableEq S] (sr : S) {μ' : NonStatDetPolicy S A}
    (hμ' : M.IsAdmissibleNonStatDetPolicy μ') (s : S) (a : A) :
    M.saHitProb sr μ' s a ≤ M.maxReachSA sr s a := by
  rw [saHitProb_eq_sum_stateHitProb]
  refine Finset.sum_le_sum fun s' _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  exact ciSup_le fun k ↦ (M.stateHitWithin_le_optStateHitWithin sr hμ' k 1 s').trans
    (le_ciSup ⟨1, Set.forall_mem_range.2 fun m ↦ M.optStateHitWithin_le_one sr m s'⟩ k)

lemma maxReachState_bellman_eq [DecidableEq S] (sr : S) (s : S) :
    M.maxReachState sr s =
      if s = sr then 1
      else finsetMax (M.admissible s) (M.nonempty_admissible s) (M.maxReachSA sr s) := by
  by_cases hs : s = sr
  · subst hs
    rw [ite_eq_left rfl]
    refine le_antisymm (M.maxReachState_le_one s s) ?_
    have h1 : M.optStateHitWithin s 1 s = 1 := by simp [optStateHitWithin_succ]
    rw [← h1]
    exact le_ciSup ⟨1, Set.forall_mem_range.2 fun m ↦ M.optStateHitWithin_le_one s m s⟩ 1
  · rw [ite_eq_right hs]
    have hb_state : ∀ s' : S, BddAbove (Set.range fun k : ℕ ↦ M.optStateHitWithin sr k s') :=
      fun s' ↦ ⟨1, Set.forall_mem_range.2 fun k ↦ M.optStateHitWithin_le_one sr k s'⟩
    have hb_sa : ∀ a : A, BddAbove (Set.range fun k : ℕ ↦
        ∑ s' : S, (M.trans s a s').toReal * M.optStateHitWithin sr k s') :=
      fun a ↦ ⟨1, Set.forall_mem_range.2 fun k ↦ by
        calc ∑ s' : S, (M.trans s a s').toReal * M.optStateHitWithin sr k s'
            ≤ ∑ s' : S, (M.trans s a s').toReal * 1 :=
              Finset.sum_le_sum fun s' _ ↦
                mul_le_mul_of_nonneg_left (M.optStateHitWithin_le_one sr k s') ENNReal.toReal_nonneg
          _ = 1 := by
              simp only [mul_one, M.sum_trans_toReal_eq_one]⟩
    have hsup_sa : ∀ a : A, M.maxReachSA sr s a =
        ⨆ k : ℕ, ∑ s' : S, (M.trans s a s').toReal * M.optStateHitWithin sr k s' := by
      intro a
      have ht1 : Tendsto (fun k : ℕ ↦
            ∑ s' : S, (M.trans s a s').toReal * M.optStateHitWithin sr k s') atTop
          (𝓝 (M.maxReachSA sr s a)) := by
        simp only [maxReachSA, maxReachState]
        refine tendsto_sum_finset Finset.univ fun s' _ ↦ ?_
        exact tendsto_const_nhds.mul
          (tendsto_atTop_ciSup (fun _ _ hle ↦ M.optStateHitWithin_mono sr hle s') (hb_state s'))
      have ht2 : Tendsto (fun k : ℕ ↦
            ∑ s' : S, (M.trans s a s').toReal * M.optStateHitWithin sr k s') atTop
          (𝓝 (⨆ k : ℕ, ∑ s' : S, (M.trans s a s').toReal * M.optStateHitWithin sr k s')) :=
        tendsto_atTop_ciSup (fun _ _ hle ↦ Finset.sum_le_sum fun s' _ ↦
          mul_le_mul_of_nonneg_left (M.optStateHitWithin_mono sr hle s') ENNReal.toReal_nonneg)
          (hb_sa a)
      exact tendsto_nhds_unique ht1 ht2
    have hmax_sup : finsetMax (M.admissible s) (M.nonempty_admissible s) (M.maxReachSA sr s) =
        ⨆ k : ℕ, finsetMax (M.admissible s) (M.nonempty_admissible s)
          (fun a ↦ ∑ s' : S, (M.trans s a s').toReal * M.optStateHitWithin sr k s') := by
      refine le_antisymm ?_ ?_
      · refine (finsetMax_le_iff _).2 fun a ha ↦ ?_
        rw [hsup_sa a]
        exact ciSup_mono ⟨1, Set.forall_mem_range.2 fun k ↦ by
            have := M.optStateHitWithin_le_one sr (k + 1) s
            simpa [optStateHitWithin_succ, hs] using this⟩
          fun k ↦ le_finsetMax_iff (M.nonempty_admissible s)
            (f := fun a ↦ ∑ s' : S, (M.trans s a s').toReal * M.optStateHitWithin sr k s') ha
      · refine ciSup_le fun k ↦ (finsetMax_le_iff _).2 fun a ha ↦ ?_
        refine le_trans ?_ (le_finsetMax_iff (M.nonempty_admissible s) ha)
        rw [hsup_sa a]
        exact le_ciSup (hb_sa a) k
    have hshift : M.maxReachState sr s =
        ⨆ k : ℕ, M.optStateHitWithin sr (k + 1) s := by
      have ht1 : Tendsto (fun k : ℕ ↦ M.optStateHitWithin sr k s) atTop
          (𝓝 (M.maxReachState sr s)) :=
        tendsto_atTop_ciSup (fun _ _ hle ↦ M.optStateHitWithin_mono sr hle s) (hb_state s)
      have ht2 : Tendsto (fun k : ℕ ↦ M.optStateHitWithin sr (k + 1) s) atTop
          (𝓝 (M.maxReachState sr s)) := ht1.comp (tendsto_add_atTop_nat 1)
      have ht3 : Tendsto (fun k : ℕ ↦ M.optStateHitWithin sr (k + 1) s) atTop
          (𝓝 (⨆ k : ℕ, M.optStateHitWithin sr (k + 1) s)) :=
        tendsto_atTop_ciSup (fun _ _ hle ↦
          M.optStateHitWithin_mono sr (Nat.succ_le_succ hle) s)
          ⟨1, Set.forall_mem_range.2 fun k ↦ M.optStateHitWithin_le_one sr (k + 1) s⟩
      exact tendsto_nhds_unique ht2 ht3
    rw [hshift, hmax_sup]
    congr 1
    funext k
    simp [optStateHitWithin_succ, hs]

private def reachBellmanOp [DecidableEq S] (sr : S) (γ : ℝ) (V : S → ℝ) (s : S) : ℝ :=
  if s = sr then 1
  else γ * finsetMax (M.admissible s) (M.nonempty_admissible s)
    fun a ↦ ∑ s' : S, (M.trans s a s').toReal * V s'

private def reachPolicyOp [DecidableEq S] (sr : S) (γ : ℝ) (μ : S → A) (V : S → ℝ) (s : S) : ℝ :=
  if s = sr then 1
  else γ * ∑ s' : S, (M.trans s (μ s) s').toReal * V s'

private lemma reachBellmanOp_mono [DecidableEq S] (sr : S) {γ : ℝ} (hγ : 0 ≤ γ) :
    Monotone (M.reachBellmanOp sr γ) := by
  intro V W hVW s
  simp only [reachBellmanOp]
  split_ifs
  · exact le_rfl
  · refine mul_le_mul_of_nonneg_left ((finsetMax_le_iff _).2 fun a ha ↦ ?_) hγ
    refine le_trans ?_ (le_finsetMax_iff (M.nonempty_admissible s) ha)
    exact Finset.sum_le_sum fun s' _ ↦ mul_le_mul_of_nonneg_left (hVW s') ENNReal.toReal_nonneg

private lemma reachBellmanOp_iterate_mono [DecidableEq S] (sr : S) {γ : ℝ} (hγ : 0 ≤ γ) :
    ∀ {k₁ k₂ : ℕ}, k₁ ≤ k₂ → (M.reachBellmanOp sr γ)^[k₁] 0 ≤ (M.reachBellmanOp sr γ)^[k₂] 0 := by
  have hstep : ∀ k : ℕ, (M.reachBellmanOp sr γ)^[k] 0 ≤ (M.reachBellmanOp sr γ)^[k + 1] 0 := by
    intro k
    induction k with
    | zero =>
      intro s
      rw [Function.iterate_zero_apply, Function.iterate_one, reachBellmanOp]
      change (0 : ℝ) ≤ _
      split_ifs
      · positivity
      · obtain ⟨a₀, ha₀⟩ := M.nonempty_admissible s
        refine mul_nonneg hγ (le_trans ?_ (le_finsetMax_iff (M.nonempty_admissible s) ha₀))
        simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact M.reachBellmanOp_mono sr hγ ih
  intro k₁ k₂ hk
  induction hk with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (hstep _)

private lemma reachBellmanOp_contracting [DecidableEq S] (sr : S) (γ : ℝ≥0) (hγ : γ < 1) :
    ContractingWith γ (M.reachBellmanOp sr γ) := by
  refine ⟨hγ, LipschitzWith.of_dist_le_mul fun V W ↦ ?_⟩
  refine (dist_pi_le_iff (mul_nonneg γ.2 dist_nonneg)).2 fun s ↦ ?_
  simp only [reachBellmanOp, Real.dist_eq]
  by_cases hs : s = sr
  · rw [ite_eq_left hs, ite_eq_left hs, sub_self, abs_zero]
    exact mul_nonneg γ.2 dist_nonneg
  · have hγ0 : 0 ≤ (γ : ℝ) := γ.2
    rw [ite_eq_right hs, ite_eq_right hs, ← mul_sub, abs_mul, abs_of_nonneg hγ0]
    refine mul_le_mul_of_nonneg_left ?_ hγ0
    have hmax_le : ∀ (X Y : S → ℝ),
        finsetMax (M.admissible s) (M.nonempty_admissible s)
            (fun a ↦ ∑ s' : S, (M.trans s a s').toReal * X s') -
          finsetMax (M.admissible s) (M.nonempty_admissible s)
            (fun a ↦ ∑ s' : S, (M.trans s a s').toReal * Y s') ≤
          dist X Y := by
      intro X Y
      obtain ⟨a, ha, hfa⟩ := exists_mem_eq_finsetMax (M.admissible s) (M.nonempty_admissible s)
        (fun a ↦ ∑ s' : S, (M.trans s a s').toReal * X s')
      rw [← hfa]
      have hle := le_finsetMax_iff (M.nonempty_admissible s)
        (f := fun a ↦ ∑ s' : S, (M.trans s a s').toReal * Y s') ha
      calc ∑ s' : S, (M.trans s a s').toReal * X s' -
            finsetMax (M.admissible s) (M.nonempty_admissible s)
              (fun a ↦ ∑ s' : S, (M.trans s a s').toReal * Y s')
          ≤ ∑ s' : S, (M.trans s a s').toReal * X s' -
              ∑ s' : S, (M.trans s a s').toReal * Y s' := by linarith
        _ = ∑ s' : S, (M.trans s a s').toReal * (X s' - Y s') := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun s' _ ↦ by ring
        _ ≤ ∑ s' : S, (M.trans s a s').toReal * dist X Y :=
            Finset.sum_le_sum fun s' _ ↦ mul_le_mul_of_nonneg_left
              (le_trans (le_abs_self _) (by rw [← Real.dist_eq]; exact dist_le_pi_dist X Y s'))
              ENNReal.toReal_nonneg
        _ = dist X Y := by
            rw [← Finset.sum_mul, M.sum_trans_toReal_eq_one, one_mul]
    exact abs_sub_le_iff.2 ⟨hmax_le V W, by rw [dist_comm]; exact hmax_le W V⟩

private lemma reachPolicyOp_contracting [DecidableEq S] (sr : S) (γ : ℝ≥0) (hγ : γ < 1)
    (μ : S → A) : ContractingWith γ (M.reachPolicyOp sr γ μ) := by
  refine ⟨hγ, LipschitzWith.of_dist_le_mul fun V W ↦ ?_⟩
  refine (dist_pi_le_iff (mul_nonneg γ.2 dist_nonneg)).2 fun s ↦ ?_
  simp only [reachPolicyOp, Real.dist_eq]
  by_cases hs : s = sr
  · rw [ite_eq_left hs, ite_eq_left hs, sub_self, abs_zero]
    exact mul_nonneg γ.2 dist_nonneg
  · have hγ0 : 0 ≤ (γ : ℝ) := γ.2
    rw [ite_eq_right hs, ite_eq_right hs, ← mul_sub, abs_mul, abs_of_nonneg hγ0]
    refine mul_le_mul_of_nonneg_left ?_ hγ0
    calc |∑ s' : S, (M.trans s (μ s) s').toReal * V s' -
            ∑ s' : S, (M.trans s (μ s) s').toReal * W s'|
        = |∑ s' : S, (M.trans s (μ s) s').toReal * (V s' - W s')| := by
            congr 1; rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun s' _ ↦ by ring
      _ ≤ ∑ s' : S, |(M.trans s (μ s) s').toReal * (V s' - W s')| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ s' : S, (M.trans s (μ s) s').toReal * dist V W := by
            refine Finset.sum_le_sum fun s' _ ↦ ?_
            rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
            exact mul_le_mul_of_nonneg_left
              (by rw [← Real.dist_eq]; exact dist_le_pi_dist V W s') ENNReal.toReal_nonneg
      _ = dist V W := by
            rw [← Finset.sum_mul, M.sum_trans_toReal_eq_one, one_mul]

private def stateDiscHit [DecidableEq S] (sr : S) (μ' : NonStatDetPolicy S A) (γ : ℝ)
    (t₀ : ℕ) : ℕ → S → ℝ
  | 0, _ => 0
  | k + 1, s =>
    if s = sr then 1
    else γ * ∑ s' : S, (M.trans s (μ' t₀ s) s').toReal * stateDiscHit sr μ' γ (t₀ + 1) k s'

private lemma stateDiscHit_nonneg [DecidableEq S] (sr : S) (μ' : NonStatDetPolicy S A)
    {γ : ℝ} (hγ : 0 ≤ γ) :
    ∀ (k t₀ : ℕ) (s : S), 0 ≤ M.stateDiscHit sr μ' γ t₀ k s
  | 0, _, _ => le_rfl
  | k + 1, t₀, s => by
    rw [stateDiscHit]
    split_ifs
    · positivity
    · exact mul_nonneg hγ (Finset.sum_nonneg fun s' _ ↦
        mul_nonneg ENNReal.toReal_nonneg (stateDiscHit_nonneg sr μ' hγ k (t₀ + 1) s'))

private lemma pow_stateHitWithin_le_stateDiscHit [DecidableEq S] (sr : S)
    (μ' : NonStatDetPolicy S A) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) :
    ∀ (k t₀ : ℕ) (s : S),
      γ ^ k * M.stateHitWithin sr μ' t₀ k s ≤ M.stateDiscHit sr μ' γ t₀ k s
  | 0, _, _ => by simp [stateHitWithin_zero, stateDiscHit]
  | k + 1, t₀, s => by
    rw [stateHitWithin_succ, stateDiscHit]
    split_ifs
    · simpa using pow_le_one₀ hγ₀ hγ₁
    · rw [pow_succ', mul_assoc, Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s' _ ↦ ?_) hγ₀
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left
        (pow_stateHitWithin_le_stateDiscHit sr μ' hγ₀ hγ₁ k (t₀ + 1) s') ENNReal.toReal_nonneg

private lemma stateDiscHit_le_iterate_reachBellmanOp [DecidableEq S] (sr : S)
    {μ' : NonStatDetPolicy S A} (hμ' : M.IsAdmissibleNonStatDetPolicy μ') {γ : ℝ} (hγ₀ : 0 ≤ γ) :
    ∀ (k t₀ : ℕ) (s : S),
      M.stateDiscHit sr μ' γ t₀ k s ≤ (M.reachBellmanOp sr γ)^[k] 0 s
  | 0, _, _ => le_rfl
  | k + 1, t₀, s => by
    rw [stateDiscHit, Function.iterate_succ_apply', reachBellmanOp]
    split_ifs
    · exact le_rfl
    · refine mul_le_mul_of_nonneg_left ?_ hγ₀
      refine le_trans ?_ (le_finsetMax_iff (M.nonempty_admissible s) (hμ' t₀ s))
      exact Finset.sum_le_sum fun s' _ ↦ mul_le_mul_of_nonneg_left
        (stateDiscHit_le_iterate_reachBellmanOp sr hμ' hγ₀ k (t₀ + 1) s') ENNReal.toReal_nonneg

private lemma iterate_reachPolicyOp_eq_stateDiscHit [DecidableEq S] (sr : S) (γ : ℝ)
    (ψ : S → A) :
    ∀ (k t₀ : ℕ) (s : S),
      (M.reachPolicyOp sr γ ψ)^[k] 0 s = M.stateDiscHit sr (fun _ ↦ ψ) γ t₀ k s
  | 0, _, _ => rfl
  | k + 1, t₀, s => by
    rw [Function.iterate_succ_apply', reachPolicyOp, stateDiscHit]
    split_ifs
    · rfl
    · congr 1
      refine Finset.sum_congr rfl fun s' _ ↦ ?_
      rw [iterate_reachPolicyOp_eq_stateDiscHit sr γ ψ k (t₀ + 1) s']

private lemma stateDiscHit_const_le_stateHitWithin [DecidableEq S] (sr : S) (ψ : S → A)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) :
    ∀ (k t₀ : ℕ) (s : S),
      M.stateDiscHit sr (fun _ ↦ ψ) γ t₀ k s ≤ M.stateHitWithin sr (fun _ ↦ ψ) t₀ k s
  | 0, _, _ => le_rfl
  | k + 1, t₀, s => by
    rw [stateDiscHit, stateHitWithin_succ]
    split_ifs
    · exact le_rfl
    · have hsum_nn : 0 ≤ ∑ s' : S, (M.trans s (ψ s) s').toReal *
          M.stateDiscHit sr (fun _ ↦ ψ) γ (t₀ + 1) k s' :=
        Finset.sum_nonneg fun s' _ ↦
          mul_nonneg ENNReal.toReal_nonneg (M.stateDiscHit_nonneg sr _ hγ₀ k (t₀ + 1) s')
      calc γ * ∑ s' : S, (M.trans s (ψ s) s').toReal *
              M.stateDiscHit sr (fun _ ↦ ψ) γ (t₀ + 1) k s'
          ≤ 1 * ∑ s' : S, (M.trans s (ψ s) s').toReal *
              M.stateDiscHit sr (fun _ ↦ ψ) γ (t₀ + 1) k s' :=
            mul_le_mul_of_nonneg_right hγ₁ hsum_nn
        _ ≤ ∑ s' : S, (M.trans s (ψ s) s').toReal *
              M.stateHitWithin sr (fun _ ↦ ψ) (t₀ + 1) k s' := by
            rw [one_mul]
            exact Finset.sum_le_sum fun s' _ ↦ mul_le_mul_of_nonneg_left
              (stateDiscHit_const_le_stateHitWithin sr ψ hγ₀ hγ₁ k (t₀ + 1) s')
              ENNReal.toReal_nonneg

/-- **Stationary attainment of `u` (`eqn:maxprob_u`)**: there exists an admissible stationary
deterministic policy `ψ` simultaneously attaining `maxReachState sr s` and `maxReachSA sr s a`
over all non-stationary deterministic policies `μ' ∈ \widetilde{M}`. -/
theorem exists_stationary_attaining_maxReach [DecidableEq S] (sr : S) :
    ∃ ψ : S → A, M.IsAdmissibleDetPolicy ψ ∧
      (∀ s : S, M.stateHitProb sr (fun _ ↦ ψ) 0 s = M.maxReachState sr s) ∧
      (∀ (s : S) (a : A), M.saHitProb sr (fun _ ↦ ψ) s a = M.maxReachSA sr s a) := by
  classical
  let γn : ℕ → ℝ≥0 := fun n ↦ (n + 1 : ℝ≥0) / (n + 2 : ℝ≥0)
  have hγn_lt : ∀ n : ℕ, γn n < 1 := fun n ↦ by
    have hpos : (0 : ℝ≥0) < (n + 2 : ℝ≥0) := by positivity
    rw [div_lt_one hpos]
    norm_cast
    omega
  have hγn_tend : Tendsto (fun n : ℕ ↦ (γn n : ℝ)) atTop (𝓝 1) := by
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hfun : (fun n : ℕ ↦ (γn n : ℝ)) = fun n : ℕ ↦ 1 - ((n : ℝ) + 2)⁻¹ := by
      funext n
      simp only [γn, NNReal.coe_div, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one]
      have h2 : ((2 : ℝ≥0) : ℝ) = 2 := rfl
      rw [h2]
      have hne : (n : ℝ) + 2 ≠ 0 := by positivity
      field_simp [hne]
      ring
    rw [hfun]
    simpa using tendsto_const_nhds.sub hinv
  let AdmPol := {ψ : S → A // M.IsAdmissibleDetPolicy ψ}
  have hfin : Finite AdmPol :=
    Finite.of_injective (fun p ↦ p.1) fun _ _ h ↦ Subtype.ext h
  let optPol : ℕ → AdmPol := fun n ↦ by
    let hc := M.reachBellmanOp_contracting sr (γn n) (hγn_lt n)
    let V := hc.fixedPoint (M.reachBellmanOp sr (γn n))
    let f : S → A := fun s ↦
      (finsetArgmax_nonempty (M.nonempty_admissible s)
        (fun a ↦ ∑ s' : S, (M.trans s a s').toReal * V s')).some
    have hf_adm : M.IsAdmissibleDetPolicy f := fun s ↦
      ((finsetArgmax_nonempty (M.nonempty_admissible s)
        (fun a ↦ ∑ s' : S, (M.trans s a s').toReal * V s')).some_mem).1
    exact ⟨f, hf_adm⟩
  obtain ⟨ψ₀, hψ₀_inf⟩ := @Finite.exists_infinite_fiber ℕ AdmPol inferInstance hfin optPol
  have hψ₀_set : Set.Infinite {n : ℕ | optPol n = ψ₀} := Set.infinite_coe_iff.1 hψ₀_inf
  let φ : ℕ → ℕ := Nat.nth (fun n ↦ optPol n = ψ₀)
  have hφ_mem : ∀ k : ℕ, optPol (φ k) = ψ₀ := fun k ↦ Nat.nth_mem_of_infinite hψ₀_set k
  have hφ_strict : StrictMono φ := Nat.nth_strictMono hψ₀_set
  have hφ_tend : Tendsto φ atTop atTop := hφ_strict.tendsto_atTop
  have hval_bound : ∀ (n k : ℕ) {μ' : NonStatDetPolicy S A}
      (hμ' : M.IsAdmissibleNonStatDetPolicy μ') (s : S),
      (γn n : ℝ) ^ k * M.stateHitWithin sr μ' 1 k s ≤
        M.stateHitProb sr (fun _ ↦ (optPol n).1) 0 s := by
    intro n k μ' hμ' s
    let hc := M.reachBellmanOp_contracting sr (γn n) (hγn_lt n)
    let V := hc.fixedPoint (M.reachBellmanOp sr (γn n))
    let ψ := (optPol n).1
    let hcp := M.reachPolicyOp_contracting sr (γn n) (hγn_lt n) ψ
    have hV_fp : M.reachBellmanOp sr (γn n) V = V := hc.fixedPoint_isFixedPt
    have hV_pol : M.reachPolicyOp sr (γn n) ψ V = V := by
      funext s'
      simp only [reachPolicyOp]
      by_cases hs' : s' = sr
      · have h0 := congrFun hV_fp s'
        simpa [reachBellmanOp, hs'] using h0
      · have hmax : finsetMax (M.admissible s') (M.nonempty_admissible s')
            (fun a ↦ ∑ s'' : S, (M.trans s' a s'').toReal * V s'') =
            ∑ s'' : S, (M.trans s' (ψ s') s'').toReal * V s'' := by
          have hmem := (finsetArgmax_nonempty (M.nonempty_admissible s')
            (fun a ↦ ∑ s'' : S, (M.trans s' a s'').toReal * V s'')).some_mem
          exact ((mem_finsetArgmax_iff_eq_finsetMax (M.nonempty_admissible s')).1 hmem).2.symm
        have h0 := congrFun hV_fp s'
        simp only [reachBellmanOp, ite_eq_right hs'] at h0
        simpa [ite_eq_right hs', hmax] using h0
    have hpol_eq : hcp.fixedPoint (M.reachPolicyOp sr (γn n) ψ) = V :=
      (hcp.fixedPoint_unique hV_pol).symm
    have hlim_V : Tendsto (fun m : ℕ ↦ (M.reachBellmanOp sr (γn n))^[m] 0 s) atTop (𝓝 (V s)) :=
      (continuous_apply s).continuousAt.tendsto.comp (hc.tendsto_iterate_fixedPoint 0)
    have hlim_pol : Tendsto (fun m : ℕ ↦ (M.reachPolicyOp sr (γn n) ψ)^[m] 0 s)
        atTop (𝓝 (V s)) := by
      rw [← hpol_eq]
      exact (continuous_apply s).continuousAt.tendsto.comp (hcp.tendsto_iterate_fixedPoint 0)
    have h1 : (γn n : ℝ) ^ k * M.stateHitWithin sr μ' 1 k s ≤ V s := by
      have hk_le : (γn n : ℝ) ^ k * M.stateHitWithin sr μ' 1 k s ≤
          (M.reachBellmanOp sr (γn n))^[k] 0 s :=
        (M.pow_stateHitWithin_le_stateDiscHit sr μ' (γn n).2 (hγn_lt n).le k 1 s).trans
          (M.stateDiscHit_le_iterate_reachBellmanOp sr hμ' (γn n).2 k 1 s)
      exact le_of_tendsto_of_tendsto tendsto_const_nhds hlim_V
        (eventually_atTop.2 ⟨k, fun m hm ↦ hk_le.trans
          (M.reachBellmanOp_iterate_mono sr (γn n).2 hm s)⟩)
    have h2 : V s ≤ M.stateHitProb sr (fun _ ↦ ψ) 0 s := by
      refine le_of_tendsto_of_tendsto' hlim_pol tendsto_const_nhds fun m ↦ ?_
      rw [M.iterate_reachPolicyOp_eq_stateDiscHit sr (γn n) ψ m 0 s]
      exact (M.stateDiscHit_const_le_stateHitWithin sr ψ (γn n).2 (hγn_lt n).le m 0 s).trans
        (le_ciSup ⟨1, Set.forall_mem_range.2 fun r ↦ M.stateHitWithin_le_one sr _ r 0 s⟩ m)
    exact h1.trans h2
  refine ⟨ψ₀.1, ψ₀.2, fun s ↦ ?_, fun s a ↦ ?_⟩
  · refine le_antisymm ?_ ?_
    · refine ciSup_le fun k ↦ ?_
      exact (M.stateHitWithin_le_optStateHitWithin sr
        ((M.isAdmissibleNonStatDetPolicy_const).2 ψ₀.2) k 0 s).trans
        (le_ciSup ⟨1, Set.forall_mem_range.2 fun m ↦ M.optStateHitWithin_le_one sr m s⟩ k)
    · refine ciSup_le fun k ↦ ?_
      rcases k with _ | m
      · exact M.stateHitProb_nonneg sr (fun _ ↦ ψ₀.1) 0 s
      · obtain ⟨μ', hμ'_adm, hμ'_eq⟩ := M.exists_witnessNonStat_optStateHitWithin sr (m + 1)
        have hEq : M.stateHitWithin sr μ' 1 (m + 1) s = M.optStateHitWithin sr (m + 1) s :=
          hμ'_eq 1 (m + 1) s (Nat.add_comm 1 (m + 1))
        have hlim : Tendsto (fun j : ℕ ↦
              (γn (φ j) : ℝ) ^ (m + 1) * M.optStateHitWithin sr (m + 1) s) atTop
            (𝓝 (M.optStateHitWithin sr (m + 1) s)) := by
          simpa using ((hγn_tend.comp hφ_tend).pow (m + 1)).mul tendsto_const_nhds
        refine le_of_tendsto hlim (Eventually.of_forall fun j ↦ ?_)
        have hvb := hval_bound (φ j) (m + 1) hμ'_adm s
        rwa [hEq, hφ_mem j] at hvb
  · have hstate : ∀ s' : S, M.stateHitProb sr (fun _ ↦ ψ₀.1) 1 s' = M.maxReachState sr s' := by
      intro s'
      have h0 : M.stateHitProb sr (fun _ ↦ ψ₀.1) 1 s' = M.stateHitProb sr (fun _ ↦ ψ₀.1) 0 s' := by
        simp only [stateHitProb]
        congr 1
        funext k
        exact M.stateHitWithin_const sr ψ₀.1 k 1 0 s'
      rw [h0]
      refine le_antisymm ?_ ?_
      · refine ciSup_le fun k ↦ ?_
        exact (M.stateHitWithin_le_optStateHitWithin sr
          ((M.isAdmissibleNonStatDetPolicy_const).2 ψ₀.2) k 0 s').trans
          (le_ciSup ⟨1, Set.forall_mem_range.2 fun m ↦ M.optStateHitWithin_le_one sr m s'⟩ k)
      · refine ciSup_le fun k ↦ ?_
        rcases k with _ | m
        · exact M.stateHitProb_nonneg sr (fun _ ↦ ψ₀.1) 0 s'
        · obtain ⟨μ', hμ'_adm, hμ'_eq⟩ := M.exists_witnessNonStat_optStateHitWithin sr (m + 1)
          have hEq : M.stateHitWithin sr μ' 1 (m + 1) s' = M.optStateHitWithin sr (m + 1) s' :=
            hμ'_eq 1 (m + 1) s' (Nat.add_comm 1 (m + 1))
          have hlim : Tendsto (fun j : ℕ ↦
                (γn (φ j) : ℝ) ^ (m + 1) * M.optStateHitWithin sr (m + 1) s') atTop
              (𝓝 (M.optStateHitWithin sr (m + 1) s')) := by
            simpa using ((hγn_tend.comp hφ_tend).pow (m + 1)).mul tendsto_const_nhds
          refine le_of_tendsto hlim (Eventually.of_forall fun j ↦ ?_)
          have hvb := hval_bound (φ j) (m + 1) hμ'_adm s'
          rwa [hEq, hφ_mem j] at hvb
    rw [M.saHitProb_eq_sum_stateHitProb sr (fun _ ↦ ψ₀.1) s a, maxReachSA]
    refine Finset.sum_congr rfl fun s' _ ↦ ?_
    rw [hstate s']

private lemma optStateHitWithin_goal [DecidableEq S] {sg : S} {ag : A} (hSSP : M.IsSSP sg ag)
    {sr : S} (hsr : sr ≠ sg) : ∀ k : ℕ, M.optStateHitWithin sr k sg = 0
  | 0 => rfl
  | k + 1 => by
    rw [optStateHitWithin_succ, ite_eq_right hsr.symm]
    have hsum_zero : ∀ a ∈ M.admissible sg,
        ∑ s' : S, (M.trans sg a s').toReal * M.optStateHitWithin sr k s' = 0 := by
      intro a ha
      rw [hSSP.admissible_goal, Finset.mem_singleton] at ha
      subst ha
      rw [Finset.sum_eq_single sg (fun s' _ hs' ↦ by simp [hSSP.trans_goal, PMF.pure_apply, hs'])
        (fun h ↦ absurd (Finset.mem_univ sg) h)]
      simp [optStateHitWithin_goal hSSP hsr k]
    refine le_antisymm ((finsetMax_le_iff _).2 fun a ha ↦ (hsum_zero a ha).le) ?_
    obtain ⟨a₀, ha₀⟩ := M.nonempty_admissible sg
    exact le_trans (hsum_zero a₀ ha₀).ge (le_finsetMax_iff (M.nonempty_admissible sg)
      (f := fun a ↦ ∑ s' : S, (M.trans sg a s').toReal * M.optStateHitWithin sr k s') ha₀)

lemma maxReachState_goal [DecidableEq S] {sg : S} {ag : A} (hSSP : M.IsSSP sg ag)
    {sr : S} (hsr : sr ≠ sg) : M.maxReachState sr sg = 0 := by
  simp [maxReachState, M.optStateHitWithin_goal hSSP hsr]

lemma maxReachSA_goal [DecidableEq S] {sg : S} {ag : A} (hSSP : M.IsSSP sg ag)
    {sr : S} (hsr : sr ≠ sg) {a : A} (ha : a ∈ M.admissible sg) :
    M.maxReachSA sr sg a = 0 := by
  rw [hSSP.admissible_goal, Finset.mem_singleton] at ha
  subst ha
  rw [maxReachSA, Finset.sum_eq_single sg
    (fun s' _ hs' ↦ by simp [hSSP.trans_goal, PMF.pure_apply, hs'])
    (fun h ↦ absurd (Finset.mem_univ sg) h)]
  simp [M.maxReachState_goal hSSP hsr]

lemma maxReachSA_recurrent_eq_one [DecidableEq S] {sr : S} {μ : S → A}
    (hμ : M.IsAdmissibleDetPolicy μ) (hrec : M.saHitProb sr (fun _ ↦ μ) sr (μ sr) = 1) :
    M.maxReachSA sr sr (μ sr) = 1 ∧
      finsetMax (M.admissible sr) (M.nonempty_admissible sr) (M.maxReachSA sr sr) = 1 := by
  have hle1 : M.saHitProb sr (fun _ ↦ μ) sr (μ sr) ≤ M.maxReachSA sr sr (μ sr) :=
    M.saHitProb_le_maxReachSA sr ((M.isAdmissibleNonStatDetPolicy_const).2 hμ) sr (μ sr)
  rw [hrec] at hle1
  have hmax1 : M.maxReachSA sr sr (μ sr) = 1 := le_antisymm (M.maxReachSA_le_one sr sr (μ sr)) hle1
  have hle_fin : 1 ≤ finsetMax (M.admissible sr) (M.nonempty_admissible sr) (M.maxReachSA sr sr) :=
    hmax1 ▸ le_finsetMax_iff (M.nonempty_admissible sr) (hμ sr)
  have hfin_le : finsetMax (M.admissible sr) (M.nonempty_admissible sr) (M.maxReachSA sr sr) ≤ 1 :=
    (finsetMax_le_iff _).2 fun a _ ↦ M.maxReachSA_le_one sr sr a
  exact ⟨hmax1, le_antisymm hfin_le hle_fin⟩

/-- Bellman fixed-point identity for `u` at every `(s, a)` when `sr` is recurrent
(`appendix.tex:456-465`). -/
lemma maxReachSA_bellman_of_recurrent [DecidableEq S] {sr : S} {μ : S → A}
    (hμ : M.IsAdmissibleDetPolicy μ) (hrec : M.saHitProb sr (fun _ ↦ μ) sr (μ sr) = 1)
    (s : S) (a : A) :
    M.maxReachSA sr s a = ∑ s' : S, (M.trans s a s').toReal *
      finsetMax (M.admissible s') (M.nonempty_admissible s') (M.maxReachSA sr s') := by
  have hmax_sr := (M.maxReachSA_recurrent_eq_one hμ hrec).2
  rw [maxReachSA]
  refine Finset.sum_congr rfl fun s' _ ↦ ?_
  congr 1
  rw [M.maxReachState_bellman_eq sr s']
  split_ifs with hs'
  · subst hs'; exact hmax_sr.symm
  · rfl

/-- Ancestor set `\mathcal{C}^r` of states from which `sr` is reachable with positive probability
(`appendix.tex:407-408`). -/
def reachSource [DecidableEq S] (sr : S) : Set S :=
  {s : S | ∃ a ∈ M.admissible s, 0 < M.maxReachSA sr s a}

lemma mem_reachSource_iff [DecidableEq S] (sr : S) (s : S) :
    s ∈ M.reachSource sr ↔
      ∃ a ∈ M.admissible s, ∃ μ' : NonStatDetPolicy S A,
        M.IsAdmissibleNonStatDetPolicy μ' ∧ 0 < M.saHitProb sr μ' s a := by
  constructor
  · rintro ⟨a, ha, hpos⟩
    obtain ⟨ψ, hψ_adm, _, hψ_sa⟩ := M.exists_stationary_attaining_maxReach sr
    refine ⟨a, ha, fun _ ↦ ψ, (M.isAdmissibleNonStatDetPolicy_const).2 hψ_adm, ?_⟩
    rwa [hψ_sa s a]
  · rintro ⟨a, ha, μ', hμ'_adm, hpos⟩
    exact ⟨a, ha, hpos.trans_le (M.saHitProb_le_maxReachSA sr hμ'_adm s a)⟩

lemma maxReachSA_eq_zero_of_not_mem_reachSource [DecidableEq S] {sr s : S}
    (hs : s ∉ M.reachSource sr) {a : A} (ha : a ∈ M.admissible s) :
    M.maxReachSA sr s a = 0 := by
  by_contra hne
  exact hs ⟨a, ha, lt_of_le_of_ne (M.maxReachSA_nonneg sr s a) (Ne.symm hne)⟩

lemma ne_goal_of_mem_reachSource [DecidableEq S] {sg : S} {ag : A} (hSSP : M.IsSSP sg ag)
    {sr : S} (hsr : sr ≠ sg) {s : S} (hs : s ∈ M.reachSource sr) : s ≠ sg := by
  rintro rfl
  obtain ⟨a, ha, hpos⟩ := hs
  rw [M.maxReachSA_goal hSSP hsr ha] at hpos
  exact lt_irrefl _ hpos

end FiniteMDP

end MaxReachabilityDPAndAttainment

section TabularLikelihoodInvariance

namespace FiniteMDP

namespace TabularQ

variable {S : Type*} {A : Type*} [Fintype S] [Fintype A] {M : FiniteMDP S A}
variable {sg : S} {ag : A} {dΘ : ℕ} (T : M.TabularQ sg ag dΘ)

lemma qVal_add [DecidableEq S] [DecidableEq A] (θ₁ θ₂ : EuclideanSpace ℝ (Fin dΘ))
    (s : S) (a : A) : T.qVal (θ₁ + θ₂) s a = T.qVal θ₁ s a + T.qVal θ₂ s a := by
  simp only [qVal_def]
  split_ifs
  · rfl
  · simp

lemma qVal_smul [DecidableEq S] [DecidableEq A] (c : ℝ) (θ : EuclideanSpace ℝ (Fin dΘ))
    (s : S) (a : A) : T.qVal (c • θ) s a = c * T.qVal θ s a := by
  simp only [qVal_def]
  split_ifs
  · rfl
  · simp

/-- Maximum reachability vector `u ∈ [0, 1]^{d_\Theta}` (`eqn:maxprob_u`, `appendix.tex:412`) for
a target recurrent non-goal state `sr`. -/
def maxReachVec [DecidableEq S] (hSSP : M.IsSSP sg ag) (sr : S) :
    EuclideanSpace ℝ (Fin dΘ) :=
  WithLp.toLp 2 fun j : Fin dΘ ↦
    let p := T.invIdx hSSP j
    M.maxReachSA sr p.1.1.1 p.1.1.2

lemma maxReachVec_apply_nonneg [DecidableEq S] (hSSP : M.IsSSP sg ag) (sr : S)
    (j : Fin dΘ) : 0 ≤ T.maxReachVec hSSP sr j :=
  M.maxReachSA_nonneg sr _ _

lemma maxReachVec_apply_le_one [DecidableEq S] (hSSP : M.IsSSP sg ag) (sr : S)
    (j : Fin dΘ) : T.maxReachVec hSSP sr j ≤ 1 :=
  M.maxReachSA_le_one sr _ _

lemma qVal_maxReachVec_of_ne [DecidableEq S] [DecidableEq A] (hSSP : M.IsSSP sg ag) (sr : S)
    {s : S} {a : A} (hs : s ≠ sg) (ha : a ∈ M.admissible s) :
    T.qVal (T.maxReachVec hSSP sr) s a = M.maxReachSA sr s a := by
  rw [T.qVal_of_ne _ hs ha]
  change M.maxReachSA sr (T.invIdx hSSP (T.idx hs ha)).1.1.1
    (T.invIdx hSSP (T.idx hs ha)).1.1.2 = M.maxReachSA sr s a
  rw [T.invIdx_idx hSSP hs ha]

lemma qVal_maxReachVec [DecidableEq S] [DecidableEq A] (hSSP : M.IsSSP sg ag) {sr : S}
    (hsr : sr ≠ sg) {s : S} {a : A} (ha : a ∈ M.admissible s) :
    T.qVal (T.maxReachVec hSSP sr) s a = M.maxReachSA sr s a := by
  by_cases hs : s = sg
  · subst hs
    rw [T.qVal_goal, M.maxReachSA_goal hSSP hsr ha]
  · exact T.qVal_maxReachVec_of_ne hSSP sr hs ha

lemma finsetMax_qVal_maxReachVec_recurrent [DecidableEq S] [DecidableEq A] (hSSP : M.IsSSP sg ag)
    {sr : S} (hsr : sr ≠ sg) {μ : S → A} (hμ : M.IsAdmissibleDetPolicy μ)
    (hrec : M.saHitProb sr (fun _ ↦ μ) sr (μ sr) = 1) :
    finsetMax (M.admissible sr) (M.nonempty_admissible sr)
      (T.qVal (T.maxReachVec hSSP sr) sr) = 1 := by
  have hcongr : finsetMax (M.admissible sr) (M.nonempty_admissible sr)
        (T.qVal (T.maxReachVec hSSP sr) sr) =
      finsetMax (M.admissible sr) (M.nonempty_admissible sr) (M.maxReachSA sr sr) := by
    refine le_antisymm ((finsetMax_le_iff _).2 fun a ha ↦ ?_) ((finsetMax_le_iff _).2 fun a ha ↦ ?_)
    · rw [T.qVal_maxReachVec hSSP hsr ha]
      exact le_finsetMax_iff (M.nonempty_admissible sr) ha
    · rw [← T.qVal_maxReachVec hSSP hsr ha]
      exact le_finsetMax_iff (M.nonempty_admissible sr) ha
  rw [hcongr]
  exact (M.maxReachSA_recurrent_eq_one hμ hrec).2

/-- Greedy parameter cone `\mathcal{O}` (`appendix.tex:414`): parameters `θ` sharing at least one
maximising action with `u = maxReachVec` at every state `s ∈ \mathcal{C}^r`. -/
def uGreedyCone [DecidableEq S] [DecidableEq A] (hSSP : M.IsSSP sg ag) (sr : S) :
    Set (EuclideanSpace ℝ (Fin dΘ)) :=
  {θ : EuclideanSpace ℝ (Fin dΘ) |
    ∀ s ∈ M.reachSource sr,
      (finsetArgmax (M.admissible s) (T.qVal θ s) ∩
        finsetArgmax (M.admissible s) (T.qVal (T.maxReachVec hSSP sr) s)).Nonempty}

lemma mem_greedyParamSet_qVal_iff [DecidableEq S] [DecidableEq A] {ϕ : S → A}
    (hϕ_adm : ∀ s : S, ϕ s ∈ M.admissible s) (θ : EuclideanSpace ℝ (Fin dΘ)) :
    θ ∈ M.greedyParamSet T.qVal ϕ ↔
      ∀ s : S, ∀ a ∈ M.admissible s, T.qVal θ s a ≤ T.qVal θ s (ϕ s) := by
  constructor
  · intro h s a ha
    exact (h s).2 a ha
  · intro h s
    exact ⟨hϕ_adm s, fun a ha ↦ h s a ha⟩

lemma greedyParamSet_qVal_subset_uGreedyCone [DecidableEq S] [DecidableEq A]
    (hSSP : M.IsSSP sg ag) (sr : S) {ϕ : S → A}
    (hϕ : ∀ s : S, ϕ s ∈ finsetArgmax (M.admissible s) (T.qVal (T.maxReachVec hSSP sr) s)) :
    M.greedyParamSet T.qVal ϕ ⊆ T.uGreedyCone hSSP sr := by
  intro θ hθ s _
  exact ⟨ϕ s, hθ s, hϕ s⟩

lemma uGreedyCone_add_smul [DecidableEq S] [DecidableEq A] (hSSP : M.IsSSP sg ag) (sr : S)
    {θ : EuclideanSpace ℝ (Fin dΘ)} (hθ : θ ∈ T.uGreedyCone hSSP sr) {c : ℝ} (hc : 0 ≤ c) :
    θ + c • T.maxReachVec hSSP sr ∈ T.uGreedyCone hSSP sr := by
  intro s hs
  obtain ⟨a, ha_θ, ha_u⟩ := hθ s hs
  refine ⟨a, ⟨ha_θ.1, fun a' ha' ↦ ?_⟩, ha_u⟩
  rw [T.qVal_add, T.qVal_add, T.qVal_smul, T.qVal_smul]
  exact add_le_add (ha_θ.2 a' ha') (mul_le_mul_of_nonneg_left (ha_u.2 a' ha') hc)

lemma greedyParamSet_qVal_add_smul [DecidableEq S] [DecidableEq A] (hSSP : M.IsSSP sg ag)
    (sr : S) {ϕ : S → A}
    (hϕ : ∀ s : S, ϕ s ∈ finsetArgmax (M.admissible s) (T.qVal (T.maxReachVec hSSP sr) s))
    {θ : EuclideanSpace ℝ (Fin dΘ)} (hθ : θ ∈ M.greedyParamSet T.qVal ϕ) {c : ℝ} (hc : 0 ≤ c) :
    θ + c • T.maxReachVec hSSP sr ∈ M.greedyParamSet T.qVal ϕ := by
  intro s
  refine ⟨(hθ s).1, fun a ha ↦ ?_⟩
  rw [T.qVal_add, T.qVal_add, T.qVal_smul, T.qVal_smul]
  exact add_le_add ((hθ s).2 a ha) (mul_le_mul_of_nonneg_left ((hϕ s).2 a ha) hc)

/-- **Lemma 8 (`\label{lem:theta_plus_c_u}`, Eq. `\label{eqn:lem:step1}`, `appendix.tex:418-438`)**:
on `\mathcal{O}`, the max operator commutes with adding `c u` for every `s ∈ \mathcal{S}` and
`c ≥ 0`. -/
theorem finsetMax_qVal_add_smul_maxReachVec [DecidableEq S] [DecidableEq A] (hSSP : M.IsSSP sg ag)
    (sr : S) {θ : EuclideanSpace ℝ (Fin dΘ)} (hθ : θ ∈ T.uGreedyCone hSSP sr) {c : ℝ} (hc : 0 ≤ c)
    (s : S) :
    finsetMax (M.admissible s) (M.nonempty_admissible s)
        (T.qVal (θ + c • T.maxReachVec hSSP sr) s) =
      finsetMax (M.admissible s) (M.nonempty_admissible s) (T.qVal θ s) +
        c * finsetMax (M.admissible s) (M.nonempty_admissible s)
          (T.qVal (T.maxReachVec hSSP sr) s) := by
  let u := T.maxReachVec hSSP sr
  by_cases hs_src : s ∈ M.reachSource sr
  · obtain ⟨a, ha_θ, ha_u⟩ := hθ s hs_src
    have ha_sum : a ∈ finsetArgmax (M.admissible s) (T.qVal (θ + c • u) s) := by
      refine ⟨ha_θ.1, fun a' ha' ↦ ?_⟩
      rw [T.qVal_add, T.qVal_add, T.qVal_smul, T.qVal_smul]
      exact add_le_add (ha_θ.2 a' ha') (mul_le_mul_of_nonneg_left (ha_u.2 a' ha') hc)
    have h1 := ((mem_finsetArgmax_iff_eq_finsetMax (M.nonempty_admissible s)).1 ha_sum).2
    have h2 := ((mem_finsetArgmax_iff_eq_finsetMax (M.nonempty_admissible s)).1 ha_θ).2
    have h3 := ((mem_finsetArgmax_iff_eq_finsetMax (M.nonempty_admissible s)).1 ha_u).2
    change finsetMax (M.admissible s) (M.nonempty_admissible s) (T.qVal (θ + c • u) s) = _
    rw [← h1, ← h2, ← h3, T.qVal_add, T.qVal_smul]
  · have hu_zero : ∀ a ∈ M.admissible s, T.qVal u s a = 0 := by
      intro a ha
      by_cases hs : s = sg
      · subst hs; simp
      · rw [T.qVal_maxReachVec_of_ne hSSP sr hs ha]
        exact M.maxReachSA_eq_zero_of_not_mem_reachSource hs_src ha
    have hmax_sum : finsetMax (M.admissible s) (M.nonempty_admissible s) (T.qVal (θ + c • u) s) =
        finsetMax (M.admissible s) (M.nonempty_admissible s) (T.qVal θ s) := by
      refine le_antisymm ((finsetMax_le_iff _).2 fun a ha ↦ ?_)
        ((finsetMax_le_iff _).2 fun a ha ↦ ?_)
      · rw [T.qVal_add, T.qVal_smul, hu_zero a ha, mul_zero, add_zero]
        exact le_finsetMax_iff (M.nonempty_admissible s) ha
      · have hle := le_finsetMax_iff (M.nonempty_admissible s)
          (f := T.qVal (θ + c • u) s) ha
        rwa [T.qVal_add, T.qVal_smul, hu_zero a ha, mul_zero, add_zero] at hle
    have hmax_u : finsetMax (M.admissible s) (M.nonempty_admissible s) (T.qVal u s) = 0 := by
      refine le_antisymm ((finsetMax_le_iff _).2 fun a ha ↦ (hu_zero a ha).le) ?_
      obtain ⟨a₀, ha₀⟩ := M.nonempty_admissible s
      exact (hu_zero a₀ ha₀).ge.trans (le_finsetMax_iff (M.nonempty_admissible s) ha₀)
    rw [hmax_sum, hmax_u, mul_zero, add_zero]

/-- **Bellman residual translation invariance (`eqn:lemma:loopthm_alg_2`, `appendix.tex:445-465`)**:
on `\mathcal{O}`, shifting `θ ↦ θ + c u` leaves every admissible Bellman residual
`g_{s, a}(θ)` unchanged (`c ≥ 0`). -/
theorem bellmanResidual_add_smul_maxReachVec [DecidableEq S] [DecidableEq A]
    (hSSP : M.IsSSP sg ag) {sr : S} (hsr : sr ≠ sg) {μ : S → A} (hμ : M.IsAdmissibleDetPolicy μ)
    (hrec : M.saHitProb sr (fun _ ↦ μ) sr (μ sr) = 1)
    {θ : EuclideanSpace ℝ (Fin dΘ)} (hθ : θ ∈ T.uGreedyCone hSSP sr) {c : ℝ} (hc : 0 ≤ c)
    {s : S} {a : A} (ha : a ∈ M.admissible s) :
    M.bellmanResidual T.qVal (θ + c • T.maxReachVec hSSP sr) s a =
      M.bellmanResidual T.qVal θ s a := by
  let u := T.maxReachVec hSSP sr
  have hbell_u : M.maxReachSA sr s a = ∑ s' : S, (M.trans s a s').toReal *
      finsetMax (M.admissible s') (M.nonempty_admissible s') (T.qVal u s') := by
    rw [M.maxReachSA_bellman_of_recurrent hμ hrec s a]
    refine Finset.sum_congr rfl fun s' _ ↦ ?_
    congr 1
    refine le_antisymm ((finsetMax_le_iff _).2 fun a' ha' ↦ ?_)
      ((finsetMax_le_iff _).2 fun a' ha' ↦ ?_)
    · rw [← T.qVal_maxReachVec hSSP hsr ha']
      exact le_finsetMax_iff (M.nonempty_admissible s') ha'
    · rw [T.qVal_maxReachVec hSSP hsr ha']
      exact le_finsetMax_iff (M.nonempty_admissible s') ha'
  rw [M.bellmanResidual_def, M.bellmanResidual_def, T.qVal_add, T.qVal_smul,
    T.qVal_maxReachVec hSSP hsr ha]
  have hsum : (∑ s' : S, (M.trans s a s').toReal *
        finsetMax (M.admissible s') (M.nonempty_admissible s') (T.qVal (θ + c • u) s')) =
      (∑ s' : S, (M.trans s a s').toReal *
        finsetMax (M.admissible s') (M.nonempty_admissible s') (T.qVal θ s')) +
      c * M.maxReachSA sr s a := by
    calc (∑ s' : S, (M.trans s a s').toReal *
          finsetMax (M.admissible s') (M.nonempty_admissible s') (T.qVal (θ + c • u) s'))
        = ∑ s' : S, ((M.trans s a s').toReal *
            finsetMax (M.admissible s') (M.nonempty_admissible s') (T.qVal θ s') +
            c * ((M.trans s a s').toReal *
              finsetMax (M.admissible s') (M.nonempty_admissible s') (T.qVal u s'))) := by
            refine Finset.sum_congr rfl fun s' _ ↦ ?_
            rw [T.finsetMax_qVal_add_smul_maxReachVec hSSP sr hθ hc s']
            ring
      _ = (∑ s' : S, (M.trans s a s').toReal *
            finsetMax (M.admissible s') (M.nonempty_admissible s') (T.qVal θ s')) +
            c * M.maxReachSA sr s a := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← hbell_u]
  rw [hsum]
  ring

/-- Approximate likelihood invariance on the full greedy cone `\mathcal{O}` (`c ≥ 0`). -/
theorem gaussianApproxLikelihood_add_smul_maxReachVec_of_uGreedyCone
    [DecidableEq S] [DecidableEq A] (hSSP : M.IsSSP sg ag) {sr : S} (hsr : sr ≠ sg)
    {μ : S → A} (hμ : M.IsAdmissibleDetPolicy μ)
    (hrec : M.saHitProb sr (fun _ ↦ μ) sr (μ sr) = 1)
    {θ : EuclideanSpace ℝ (Fin dΘ)} (hθ : θ ∈ T.uGreedyCone hSSP sr) {c : ℝ} (hc : 0 ≤ c)
    {n : ℕ} (D : M.UniqueDataset sg n) (ε : ℝ) :
    M.gaussianApproxLikelihood D T.qVal ε (θ + c • T.maxReachVec hSSP sr) =
      M.gaussianApproxLikelihood D T.qVal ε θ := by
  simp only [gaussianApproxLikelihood_def, approxLikelihood_def]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [T.bellmanResidual_add_smul_maxReachVec hSSP hsr hμ hrec hθ hc (D.admissible i)]

/-- **Lemma 1 (`\label{lem:loopthm}`, `sections/theoretical_results.tex:154-160`)**: for any
recurrent non-goal state `sr` of an improper deterministic policy `μ` and maximising policy
`ϕ(s) ∈ argmax_{a ∈ A_s} u_{ν(s, a)}`, the Gaussian-kernel approximate likelihood is invariant
under `θ ↦ θ + c u` on `\mathcal{O}^\phi` for all `ε > 0`, `c > 0`, and datasets `D_τ`. -/
theorem gaussianApproxLikelihood_add_smul_maxReachVec [DecidableEq S] [DecidableEq A]
    [MeasurableSpace S] [MeasurableSingletonClass S] (hSSP : M.IsSSP sg ag) {sr : S}
    (hsr : sr ≠ sg) {μ : S → A} (hμ : M.IsAdmissibleDetPolicy μ)
    (hrec : (M.stateKernel (detPolicy μ)).IsRecurrent sr) {ϕ : S → A}
    (hϕ : ∀ s : S, ϕ s ∈ finsetArgmax (M.admissible s) (T.qVal (T.maxReachVec hSSP sr) s))
    {θ : EuclideanSpace ℝ (Fin dΘ)} (hθ : θ ∈ M.greedyParamSet T.qVal ϕ)
    {ε c : ℝ} (_ : 0 < ε) (hc : 0 < c) {n : ℕ} (D : M.UniqueDataset sg n) :
    M.gaussianApproxLikelihood D T.qVal ε (θ + c • T.maxReachVec hSSP sr) =
      M.gaussianApproxLikelihood D T.qVal ε θ :=
  T.gaussianApproxLikelihood_add_smul_maxReachVec_of_uGreedyCone hSSP hsr hμ
    ((M.isRecurrent_iff_saHitProb_eq_one μ sr).1 hrec)
    (T.greedyParamSet_qVal_subset_uGreedyCone hSSP sr hϕ hθ) hc.le D ε

/-- **Remark 4 (Noisy Gaussian-reward likelihood invariance on `\mathcal{O}`)**: the same shift
`θ ↦ θ + c u` (`c ≥ 0`) leaves `obsGaussianLikelihood` invariant over any dataset/trajectory
`obs : Fin m → S × A × ℝ` with admissible actions. -/
theorem obsGaussianLikelihood_add_smul_maxReachVec_of_uGreedyCone [DecidableEq S] [DecidableEq A]
    (hSSP : M.IsSSP sg ag) {sr : S} (hsr : sr ≠ sg) {μ : S → A}
    (hμ : M.IsAdmissibleDetPolicy μ) (hrec : M.saHitProb sr (fun _ ↦ μ) sr (μ sr) = 1)
    {θ : EuclideanSpace ℝ (Fin dΘ)} (hθ : θ ∈ T.uGreedyCone hSSP sr) {c : ℝ} (hc : 0 ≤ c)
    {m : ℕ} (obs : Fin m → S × A × ℝ) (hobs_adm : ∀ t : Fin m, (obs t).2.1 ∈ M.admissible (obs t).1)
    (η : ℝ) :
    M.obsGaussianLikelihood T.qVal obs η (θ + c • T.maxReachVec hSSP sr) =
      M.obsGaussianLikelihood T.qVal obs η θ := by
  simp only [obsGaussianLikelihood_def]
  refine Finset.prod_congr rfl fun t _ ↦ ?_
  rw [T.bellmanResidual_add_smul_maxReachVec hSSP hsr hμ hrec hθ hc (hobs_adm t)]

/-- **Remark 4 (`\label{lem:loopthm}` noisy-Gaussian form on `\mathcal{O}^\phi`)**: for noisy
Gaussian rewards (`obs`), `obsGaussianLikelihood` is invariant under `θ ↦ θ + c u` on
`\mathcal{O}^\phi` for all `η > 0` and `c > 0`. -/
theorem obsGaussianLikelihood_add_smul_maxReachVec [DecidableEq S] [DecidableEq A]
    [MeasurableSpace S] [MeasurableSingletonClass S] (hSSP : M.IsSSP sg ag) {sr : S}
    (hsr : sr ≠ sg) {μ : S → A} (hμ : M.IsAdmissibleDetPolicy μ)
    (hrec : (M.stateKernel (detPolicy μ)).IsRecurrent sr) {ϕ : S → A}
    (hϕ : ∀ s : S, ϕ s ∈ finsetArgmax (M.admissible s) (T.qVal (T.maxReachVec hSSP sr) s))
    {θ : EuclideanSpace ℝ (Fin dΘ)} (hθ : θ ∈ M.greedyParamSet T.qVal ϕ)
    {η c : ℝ} (_ : 0 < η) (hc : 0 < c) {m : ℕ} (obs : Fin m → S × A × ℝ)
    (hobs_adm : ∀ t : Fin m, (obs t).2.1 ∈ M.admissible (obs t).1) :
    M.obsGaussianLikelihood T.qVal obs η (θ + c • T.maxReachVec hSSP sr) =
      M.obsGaussianLikelihood T.qVal obs η θ :=
  T.obsGaussianLikelihood_add_smul_maxReachVec_of_uGreedyCone hSSP hsr hμ
    ((M.isRecurrent_iff_saHitProb_eq_one μ sr).1 hrec)
    (T.greedyParamSet_qVal_subset_uGreedyCone hSSP sr hϕ hθ) hc.le obs hobs_adm η

end TabularQ

end FiniteMDP

end TabularLikelihoodInvariance

end Papers.arxiv_2606_04845

end
end
