module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Vincent Lubenia, Taposh Banerjee,
   "Robust Quickest Change Detection with Cost-Efficient Experiment Design and Unknown
   Post-Change Model", arXiv:2610.16055 (v1), https://arxiv.org/abs/2610.16055. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_16055.ProblemFormulation
public import PaperLib.Statistics.Sequential.CusumAsymptotics

import PaperLib.Probability.CoveringHittingTimes.MeanHitting
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Martingale.OptionalStopping
import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.Independence.InfinitePi

/-!
# Universal Asymptotic Detection Delay Lower Bound

This module formalizes the universal minimax detection-delay lower bound of Lubenia and Banerjee,
*Robust Quickest Change Detection with Cost-Efficient Experiment Design and Unknown Post-Change
Model* (`arXiv:2610.16055v1`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2610.16055».RobustQCDModel.mem_pi_lfl`,
  `Papers.«arxiv-2610.16055».RobustQCDModel.wadd_lfl_le_iSup` — membership of the least favorable
  law profile `M.Gbar` in `Set.pi Set.univ M.𝒢` and comparison with worst-case WADD.
* `Papers.«arxiv-2610.16055».RobustQCDModel.integrable_llr_sq` — automatic finite second moment of
  each LFL log-likelihood ratio `llr (M.Gbar i) (M.F i)` under `M.Gbar i` from Assumption 2.
* `Papers.«arxiv-2610.16055».le_wadd_lfl_of_arlfa_ge` — universal asymptotic lower bound
  `ENNReal.ofReal ((1 - ε) * Real.log γ / M.klReal ⟨m - 1, _⟩) ≤ wadd M.F M.Gbar ψ` for all
  policies satisfying `ENNReal.ofReal γ ≤ arlfa M.F ψ`.
* `Papers.«arxiv-2610.16055».thm_lower_bound_of_arlfa_ge`,
  `Papers.«arxiv-2610.16055».thm_lower_bound` — worst-case minimax WADD lower bound over
  `G ∈ Set.pi Set.univ M.𝒢`.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators

namespace Papers.arxiv_2610_16055

/-! ### Least Favorable Profile Membership and Second Moments -/

/-- Under Assumption 1, the coordinatewise least favorable law profile `M.Gbar` belongs to the
product post-change uncertainty family `Set.pi Set.univ M.𝒢`. -/
theorem RobustQCDModel.mem_pi_lfl {m : ℕ} {𝓧 : Fin m → Type*} [∀ i, MeasurableSpace (𝓧 i)]
    (M : RobustQCDModel m 𝓧) :
    M.Gbar ∈ Set.pi Set.univ M.𝒢 :=
  fun i _ ↦ (M.hasLFL i).mem

/-- Lorden's WADD at `M.Gbar` lower-bounds the worst-case WADD across `Set.pi Set.univ M.𝒢`. -/
theorem RobustQCDModel.wadd_lfl_le_iSup {m : ℕ} {𝓧 : Fin m → Type*} [∀ i, MeasurableSpace (𝓧 i)]
    (M : RobustQCDModel m 𝓧) (ψ : Policy m 𝓧) :
    wadd M.F M.Gbar ψ ≤ ⨆ G ∈ Set.pi Set.univ M.𝒢, wadd M.F G ψ :=
  le_iSup₂ (f := fun G (_ : G ∈ Set.pi Set.univ M.𝒢) ↦ wadd M.F G ψ) M.Gbar M.mem_pi_lfl

private lemma mul_exp_le_two (u : ℝ) (hu : u ≤ 0) : u ^ 2 * Real.exp u ≤ 2 := by
  have hexp_ge : (-u) ^ 2 / 2 ≤ Real.exp (-u) := by
    have := Real.quadratic_le_exp_of_nonneg (by linarith : 0 ≤ -u); linarith
  have hprod : ((-u) ^ 2 / 2) * Real.exp u ≤ 1 := by
    calc ((-u) ^ 2 / 2) * Real.exp u
        ≤ Real.exp (-u) * Real.exp u := mul_le_mul_of_nonneg_right hexp_ge (Real.exp_pos u).le
      _ = 1 := by rw [← Real.exp_add]; simp
  linarith

/-- Under Assumption 2 (finite second moment of the positive part `(llr (M.Gbar i) (M.F i))^+`),
the full squared log-likelihood ratio `(llr (M.Gbar i) (M.F i))^2` is integrable under
`M.Gbar i`. -/
theorem RobustQCDModel.integrable_llr_sq {m : ℕ} {𝓧 : Fin m → Type*}
    [∀ i, MeasurableSpace (𝓧 i)] (M : RobustQCDModel m 𝓧) (i : Fin m) :
    Integrable (fun x ↦ (MeasureTheory.llr (M.Gbar i) (M.F i) x) ^ 2) (M.Gbar i) := by
  let Z := MeasureTheory.llr (M.Gbar i) (M.F i)
  have hZ_meas : Measurable Z := MeasureTheory.measurable_llr (M.Gbar i) (M.F i)
  have hneg_F : Integrable (fun x ↦ ((M.Gbar i).rnDeriv (M.F i) x).toReal * (min (Z x) 0) ^ 2)
      (M.F i) := by
    refine Integrable.of_bound
      ((Measure.measurable_rnDeriv (M.Gbar i) (M.F i)).ennreal_toReal.mul
        ((hZ_meas.min measurable_const).pow_const 2)).aestronglyMeasurable 2 ?_
    filter_upwards [MeasureTheory.exp_llr_of_ac' (M.Gbar i) (M.F i) (M.ac_pre i)] with x hexp
    rw [Real.norm_of_nonneg (mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)), ← hexp]
    by_cases hx : Z x ≤ 0
    · rw [min_eq_left hx, mul_comm]; exact mul_exp_le_two (Z x) hx
    · push Not at hx; simp [min_eq_right hx.le]
  have hneg_Gbar : Integrable (fun x ↦ (min (Z x) 0) ^ 2) (M.Gbar i) :=
    (MeasureTheory.integrable_rnDeriv_smul_iff (M.ac_lfl i)).mp
      (by simpa only [smul_eq_mul] using hneg_F)
  have hsplit : (fun x ↦ (Z x) ^ 2) = fun x ↦ (max (Z x) 0) ^ 2 + (min (Z x) 0) ^ 2 := by
    ext x
    by_cases hx : 0 ≤ Z x
    · simp [max_eq_left hx, min_eq_right hx]
    · push Not at hx; simp [max_eq_right hx.le, min_eq_left hx.le]
  change Integrable (fun x ↦ (Z x) ^ 2) (M.Gbar i)
  rw [hsplit]; exact (M.posSecondMoment i).add hneg_Gbar

/-! ### Step 1: Pre-Change False-Alarm Window Existence -/

private def falseAlarmWindow {m : ℕ} {𝓧 : Fin m → Type*} [∀ i, MeasurableSpace (𝓧 i)]
    (ψ : Policy m 𝓧) (K ν : ℕ) : Set (ExpSample m 𝓧) :=
  {ω | (ν : WithTop ℕ) ≤ ψ.stopTime ω ∧ ψ.stopTime ω < ((ν + K : ℕ) : WithTop ℕ)}

private lemma measurableSet_falseAlarmWindow {m : ℕ} {𝓧 : Fin m → Type*}
    [∀ i, MeasurableSpace (𝓧 i)] (ψ : Policy m 𝓧) (K ν : ℕ) :
    MeasurableSet (falseAlarmWindow ψ K ν) :=
  (measurableSet_Ici.preimage ψ.isStoppingTime.measurable').inter
    (measurableSet_Iio.preimage ψ.isStoppingTime.measurable')

private lemma tsum_indicator_falseAlarmWindow_le {m : ℕ} {𝓧 : Fin m → Type*}
    [∀ i, MeasurableSpace (𝓧 i)] (ψ : Policy m 𝓧) (K : ℕ) (ω : ExpSample m 𝓧) :
    (∑' k : ℕ, (falseAlarmWindow ψ K (k + 1)).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω) ≤ (K : ℝ≥0∞) := by
  cases hτ : ψ.stopTime ω with
  | top =>
    have h0 : ∀ k : ℕ, (falseAlarmWindow ψ K (k + 1)).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω = 0 :=
      fun k ↦ Set.indicator_of_notMem (fun h ↦ by simp [falseAlarmWindow, hτ] at h) _
    simp [h0]
  | coe t =>
    have hsub : ∀ k : ℕ, k ∉ Finset.Ico (t - K) t →
        (falseAlarmWindow ψ K (k + 1)).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω = 0 := by
      intro k hk
      refine Set.indicator_of_notMem (fun h ↦ hk ?_) _
      simp only [falseAlarmWindow, Set.mem_ofPred_eq, hτ] at h
      have h1 : k + 1 ≤ t := Nat.cast_le.mp h.1
      have h2 : t < k + 1 + K := Nat.cast_lt.mp h.2
      exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    rw [tsum_eq_sum hsub]
    calc ∑ k ∈ Finset.Ico (t - K) t,
          (falseAlarmWindow ψ K (k + 1)).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω
        ≤ ∑ _ ∈ Finset.Ico (t - K) t, (1 : ℝ≥0∞) :=
          Finset.sum_le_sum fun k _ ↦ by
            by_cases hm : ω ∈ falseAlarmWindow ψ K (k + 1) <;> simp [hm]
      _ = ((t - (t - K) : ℕ) : ℝ≥0∞) := by simp
      _ ≤ (K : ℝ≥0∞) := Nat.cast_le.mpr (by omega)

private lemma tsum_measure_falseAlarmWindow_le {m : ℕ} {𝓧 : Fin m → Type*}
    [∀ i, MeasurableSpace (𝓧 i)] (F : ∀ i : Fin m, Measure (𝓧 i))
    [∀ i, IsProbabilityMeasure (F i)] (ψ : Policy m 𝓧) (K : ℕ) :
    (∑' k : ℕ, preLaw F (falseAlarmWindow ψ K (k + 1))) ≤ (K : ℝ≥0∞) := by
  have h1 : ∀ k : ℕ, preLaw F (falseAlarmWindow ψ K (k + 1)) =
      ∫⁻ ω, (falseAlarmWindow ψ K (k + 1)).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω ∂(preLaw F) :=
    fun k ↦ (lintegral_indicator_one (measurableSet_falseAlarmWindow ψ K (k + 1))).symm
  simp_rw [h1]
  rw [← lintegral_tsum fun k ↦ (measurable_const.indicator
    (measurableSet_falseAlarmWindow ψ K (k + 1))).aemeasurable]
  calc ∫⁻ ω, ∑' k : ℕ, (falseAlarmWindow ψ K (k + 1)).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω ∂(preLaw F)
      ≤ ∫⁻ _ : ExpSample m 𝓧, (K : ℝ≥0∞) ∂(preLaw F) :=
        lintegral_mono (tsum_indicator_falseAlarmWindow_le ψ K)
    _ = (K : ℝ≥0∞) := by simp

private lemma exists_prechange_time_of_arlfa_ge {m : ℕ} {𝓧 : Fin m → Type*}
    [∀ i, MeasurableSpace (𝓧 i)] (F : ∀ i : Fin m, Measure (𝓧 i))
    [∀ i, IsProbabilityMeasure (F i)] (ψ : Policy m 𝓧)
    {γ : ℝ} (hγ_pos : 0 < γ) (K : ℕ) (harl : ENNReal.ofReal γ ≤ arlfa F ψ) :
    ∃ ν : ℕ, 1 ≤ ν ∧
      0 < preLaw F {ω | (ν : WithTop ℕ) ≤ ψ.stopTime ω} ∧
      preLaw F (falseAlarmWindow ψ K ν) ≤
        ENNReal.ofReal (((K : ℝ) + 1) / γ) * preLaw F {ω | (ν : WithTop ℕ) ≤ ψ.stopTime ω} := by
  by_contra! hall
  have hle_each : ∀ k : ℕ,
      ENNReal.ofReal (((K : ℝ) + 1) / γ) *
        preLaw F {ω | ((k + 1 : ℕ) : WithTop ℕ) ≤ ψ.stopTime ω} ≤
        preLaw F (falseAlarmWindow ψ K (k + 1)) := fun k ↦ by
    by_cases hpos : 0 < preLaw F {ω | ((k + 1 : ℕ) : WithTop ℕ) ≤ ψ.stopTime ω}
    · exact (hall (k + 1) (Nat.succ_pos k) hpos).le
    · rw [nonpos_iff_eq_zero.mp (not_lt.mp hpos), mul_zero]; exact zero_le
  have hsum_arl : ∑' k : ℕ, preLaw F {ω | ((k + 1 : ℕ) : WithTop ℕ) ≤ ψ.stopTime ω} =
      arlfa F ψ := by
    rw [arlfa_apply]
    exact (MeasureTheory.lintegral_toENNReal_eq_tsum_measure_ge_succ
      (preLaw F) ψ.isStoppingTime.measurable').symm
  have hK1_pos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  have hineq : ENNReal.ofReal ((K : ℝ) + 1) ≤ (K : ℝ≥0∞) := by
    calc ENNReal.ofReal ((K : ℝ) + 1)
        = ENNReal.ofReal (((K : ℝ) + 1) / γ) * ENNReal.ofReal γ := by
          rw [← ENNReal.ofReal_mul (div_nonneg hK1_pos.le hγ_pos.le),
            div_mul_cancel₀ _ hγ_pos.ne']
      _ ≤ ENNReal.ofReal (((K : ℝ) + 1) / γ) * arlfa F ψ := mul_le_mul_right harl _
      _ = ∑' k : ℕ, ENNReal.ofReal (((K : ℝ) + 1) / γ) *
            preLaw F {ω | ((k + 1 : ℕ) : WithTop ℕ) ≤ ψ.stopTime ω} := by
          rw [← hsum_arl, ENNReal.tsum_mul_left]
      _ ≤ ∑' k : ℕ, preLaw F (falseAlarmWindow ψ K (k + 1)) := tsum_le_tsum hle_each
      _ ≤ (K : ℝ≥0∞) := tsum_measure_falseAlarmWindow_le F ψ K
  have hlt : (K : ℝ≥0∞) < ENNReal.ofReal ((K : ℝ) + 1) := by
    rw [← ENNReal.ofReal_natCast]
    exact (ENNReal.ofReal_lt_ofReal_iff hK1_pos).mpr (lt_add_one (K : ℝ))
  exact (hlt.trans_le hineq).false

/-! ### Step 2: Change of Measure on Post-Change Causal Trajectories -/

private noncomputable def stepLLR {m : ℕ} {𝓧 : Fin m → Type*} [∀ i, MeasurableSpace (𝓧 i)]
    (M : RobustQCDModel m 𝓧) (ψ : Policy m 𝓧) (k : ℕ) (ω : ExpSample m 𝓧) : ℝ :=
  match ψ.act k ω with
  | none => 0
  | some i => MeasureTheory.llr (M.Gbar i) (M.F i) (ω k i)

private noncomputable def stepRN {m : ℕ} {𝓧 : Fin m → Type*} [∀ i, MeasurableSpace (𝓧 i)]
    (M : RobustQCDModel m 𝓧) (ψ : Policy m 𝓧) (k : ℕ) (ω : ExpSample m 𝓧) : ℝ≥0∞ :=
  match ψ.act k ω with
  | none => 1
  | some i => (M.Gbar i).rnDeriv (M.F i) (ω k i)

private noncomputable def cumLLR {m : ℕ} {𝓧 : Fin m → Type*} [∀ i, MeasurableSpace (𝓧 i)]
    (M : RobustQCDModel m 𝓧) (ψ : Policy m 𝓧) (ν t : ℕ) (ω : ExpSample m 𝓧) : ℝ :=
  ∑ s ∈ Finset.range t, stepLLR M ψ (ν - 1 + s) ω

private noncomputable def cumRN {m : ℕ} {𝓧 : Fin m → Type*} [∀ i, MeasurableSpace (𝓧 i)]
    (M : RobustQCDModel m 𝓧) (ψ : Policy m 𝓧) (ν t : ℕ) (ω : ExpSample m 𝓧) : ℝ≥0∞ :=
  ∏ s ∈ Finset.range t, stepRN M ψ (ν - 1 + s) ω

private lemma measurable_sigma_elim {m : ℕ} {𝓧 : Fin m → Type*} [∀ i, MeasurableSpace (𝓧 i)]
    {β : Type*} [MeasurableSpace β] {g : ∀ i : Fin m, 𝓧 i → β} (hg : ∀ i, Measurable (g i)) :
    Measurable (fun p : (i : Fin m) × 𝓧 i ↦ g p.1 p.2) := by
  refine Measurable.of_comap_le (le_iInf fun i ↦ ?_)
  rw [MeasurableSpace.comap_le_iff_le_map, MeasurableSpace.map_comp]
  exact (hg i).le_map

private lemma measurable_stepLLR {m : ℕ} {𝓧 : Fin m → Type*} [∀ i, MeasurableSpace (𝓧 i)]
    (M : RobustQCDModel m 𝓧) (ψ : Policy m 𝓧) (k : ℕ) :
    Measurable[ψ.infoFiltration (k + 1)] (stepLLR M ψ k) := by
  let φ : Option ((i : Fin m) × 𝓧 i) → ℝ := fun o ↦
    match o with
    | none => 0
    | some ⟨i, x⟩ => MeasureTheory.llr (M.Gbar i) (M.F i) x
  have hφ : Measurable φ := Option.measurable_iff.mpr <|
    measurable_sigma_elim fun i ↦ MeasureTheory.measurable_llr (M.Gbar i) (M.F i)
  have hcomp : stepLLR M ψ k = φ ∘ obsAt ψ.act k := by
    ext ω; simp only [Function.comp_apply, stepLLR, obsAt_apply]; cases ψ.act k ω <;> rfl
  rw [hcomp, Policy.infoFiltration_apply, infoFiltrationSeq_succ]
  exact hφ.comp (Measurable.of_comap_le le_sup_right)

private lemma measurable_stepRN {m : ℕ} {𝓧 : Fin m → Type*} [∀ i, MeasurableSpace (𝓧 i)]
    (M : RobustQCDModel m 𝓧) (ψ : Policy m 𝓧) (k : ℕ) :
    Measurable[ψ.infoFiltration (k + 1)] (stepRN M ψ k) := by
  let φ : Option ((i : Fin m) × 𝓧 i) → ℝ≥0∞ := fun o ↦
    match o with
    | none => 1
    | some ⟨i, x⟩ => (M.Gbar i).rnDeriv (M.F i) x
  have hφ : Measurable φ := Option.measurable_iff.mpr <|
    measurable_sigma_elim fun i ↦ Measure.measurable_rnDeriv (M.Gbar i) (M.F i)
  have hcomp : stepRN M ψ k = φ ∘ obsAt ψ.act k := by
    ext ω; simp only [Function.comp_apply, stepRN, obsAt_apply]; cases ψ.act k ω <;> rfl
  rw [hcomp, Policy.infoFiltration_apply, infoFiltrationSeq_succ]
  exact hφ.comp (Measurable.of_comap_le le_sup_right)

private lemma measurable_cumRN {m : ℕ} {𝓧 : Fin m → Type*} [∀ i, MeasurableSpace (𝓧 i)]
    (M : RobustQCDModel m 𝓧) (ψ : Policy m 𝓧) (ν t : ℕ) :
    Measurable[ψ.infoFiltration (ν - 1 + t)] (cumRN M ψ ν t) :=
  Finset.measurable_prod (Finset.range t) fun s hs ↦
    (measurable_stepRN M ψ (ν - 1 + s)).mono
      (ψ.infoFiltration.mono (by have := Finset.mem_range.mp hs; omega)) le_rfl

private lemma measurable_cumLLR {m : ℕ} {𝓧 : Fin m → Type*} [∀ i, MeasurableSpace (𝓧 i)]
    (M : RobustQCDModel m 𝓧) (ψ : Policy m 𝓧) (ν t : ℕ) :
    Measurable[ψ.infoFiltration (ν - 1 + t)] (cumLLR M ψ ν t) :=
  Finset.measurable_sum (Finset.range t) fun s hs ↦
    (measurable_stepLLR M ψ (ν - 1 + s)).mono
      (ψ.infoFiltration.mono (by have := Finset.mem_range.mp hs; omega)) le_rfl

private lemma indep_coord_infoFiltration {m : ℕ} {𝓧 : Fin m → Type*}
    [∀ i, MeasurableSpace (𝓧 i)]
    (P : ℕ → Measure (∀ i : Fin m, 𝓧 i)) [∀ k, IsProbabilityMeasure (P k)]
    (ψ : Policy m 𝓧) (k : ℕ) :
    ProbabilityTheory.Indep (ψ.infoFiltration k)
      (MeasurableSpace.comap (fun ω : ExpSample m 𝓧 ↦ ω k) inferInstance)
      (Measure.infinitePi P) := by
  let Z : ℕ → ExpSample m 𝓧 → ∀ i : Fin m, 𝓧 i := fun j ω ↦ ω j
  have hind_block := TauCeti.Probability.indep_blockSigma_of_disjoint
    (TauCeti.Probability.iIndepFun_eval_infinitePi P) (fun j ↦ measurable_pi_apply j)
    (by simp : Disjoint (Set.Iio k) ({k} : Set ℕ))
  have hleft : ψ.infoFiltration k ≤ TauCeti.Probability.blockSigma Z (Set.Iio k) :=
    (ψ.infoFiltration_le_prefix k).trans <| iSup₂_le fun j hj ↦
      (TauCeti.Probability.measurable_blockSigma_of_mem (Z := Z) (Set.mem_Iio.mpr hj)).comap_le
  have hright : MeasurableSpace.comap (fun ω : ExpSample m 𝓧 ↦ ω k) inferInstance ≤
      TauCeti.Probability.blockSigma Z ({k} : Set ℕ) :=
    (TauCeti.Probability.measurable_blockSigma_of_mem (Z := Z) (Set.mem_singleton k)).comap_le
  exact ProbabilityTheory.indep_of_indep_of_le_left
    (ProbabilityTheory.indep_of_indep_of_le_right hind_block hright) hleft

private lemma sup_comap_eq_generateFrom_piSystem {Ω β : Type*} [MeasurableSpace β]
    (m₁ : MeasurableSpace Ω) (f : Ω → β) :
    m₁ ⊔ MeasurableSpace.comap f inferInstance =
      MeasurableSpace.generateFrom
        {E : Set Ω | ∃ A : Set Ω, ∃ S : Set β,
          MeasurableSet[m₁] A ∧ MeasurableSet S ∧ E = A ∩ f ⁻¹' S} ∧
    IsPiSystem {E : Set Ω | ∃ A : Set Ω, ∃ S : Set β,
      MeasurableSet[m₁] A ∧ MeasurableSet S ∧ E = A ∩ f ⁻¹' S} := by
  refine ⟨le_antisymm ?_ ?_, ?_⟩
  · refine sup_le ?_ ?_
    · conv_lhs => rw [← @MeasurableSpace.generateFrom_measurableSet Ω m₁]
      exact MeasurableSpace.generateFrom_mono fun A (hA : MeasurableSet[m₁] A) ↦
        ⟨A, Set.univ, hA, MeasurableSet.univ, by simp⟩
    · rw [MeasurableSpace.comap_eq_generateFrom]
      refine MeasurableSpace.generateFrom_mono ?_
      rintro _ ⟨S, hS, rfl⟩; exact ⟨Set.univ, S, @MeasurableSet.univ Ω m₁, hS, by simp⟩
  · refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨A, S, hA, hS, rfl⟩
    exact MeasurableSet.inter ((le_sup_left : m₁ ≤ _) A hA)
      ((le_sup_right : MeasurableSpace.comap f inferInstance ≤ _) (f ⁻¹' S) ⟨S, hS, rfl⟩)
  · rintro _ ⟨A₁, S₁, hA₁, hS₁, rfl⟩ _ ⟨A₂, S₂, hA₂, hS₂, rfl⟩ _
    exact ⟨A₁ ∩ A₂, S₁ ∩ S₂, @MeasurableSet.inter Ω m₁ _ _ hA₁ hA₂, hS₁.inter hS₂, by
      ext ω; simp [and_left_comm, and_assoc]⟩

private lemma preLaw_coord_map {m : ℕ} {𝓧 : Fin m → Type*} [∀ i, MeasurableSpace (𝓧 i)]
    (F : ∀ i : Fin m, Measure (𝓧 i)) [∀ i, IsProbabilityMeasure (F i)] (k : ℕ) (i : Fin m) :
    (preLaw F).map (fun ω : ExpSample m 𝓧 ↦ ω k i) = F i := by
  have h1 : (preLaw F).map (fun ω : ExpSample m 𝓧 ↦ ω k) = Measure.pi F := by
    rw [preLaw_def, Measure.infinitePi_map_eval, preStepMeasure_def]
  have h2 : (Measure.pi F).map (Function.eval i) = F i :=
    (MeasureTheory.measurePreserving_eval (μ := F) i).map_eq
  rw [show (fun ω : ExpSample m 𝓧 ↦ ω k i) =
    Function.eval i ∘ (fun ω : ExpSample m 𝓧 ↦ ω k) from rfl,
    ← Measure.map_map (measurable_pi_apply i) (measurable_pi_apply k), h1, h2]

private lemma changeLaw_post_coord_map {m : ℕ} {𝓧 : Fin m → Type*} [∀ i, MeasurableSpace (𝓧 i)]
    (F G : ∀ i : Fin m, Measure (𝓧 i))
    [∀ i, IsProbabilityMeasure (F i)] [∀ i, IsProbabilityMeasure (G i)]
    {ν k : ℕ} (hk : ν ≤ k + 1) (i : Fin m) :
    (changeLaw F G ν).map (fun ω : ExpSample m 𝓧 ↦ ω k i) = G i := by
  have hk_ge : ¬ (k + 1 < ν) := by omega
  have h1 : (changeLaw F G ν).map (fun ω : ExpSample m 𝓧 ↦ ω k) = Measure.pi G := by
    rw [changeLaw_def]
    let _ : ∀ j, IsProbabilityMeasure (preStepMeasure (if j + 1 < ν then F else G)) :=
      fun j ↦ by split_ifs <;> infer_instance
    rw [Measure.infinitePi_map_eval]
    simp [hk_ge]
  have h2 : (Measure.pi G).map (Function.eval i) = G i :=
    (MeasureTheory.measurePreserving_eval (μ := G) i).map_eq
  rw [show (fun ω : ExpSample m 𝓧 ↦ ω k i) =
    Function.eval i ∘ (fun ω : ExpSample m 𝓧 ↦ ω k) from rfl,
    ← Measure.map_map (measurable_pi_apply i) (measurable_pi_apply k), h1, h2]

private lemma setLIntegral_cumRN_eq_changeLaw {m : ℕ} {𝓧 : Fin m → Type*}
    [∀ i, MeasurableSpace (𝓧 i)]
    (M : RobustQCDModel m 𝓧) (ψ : Policy m 𝓧) {ν : ℕ} (hν : 1 ≤ ν) :
    ∀ t : ℕ, ∀ E : Set (ExpSample m 𝓧), MeasurableSet[ψ.infoFiltration (ν - 1 + t)] E →
      ∫⁻ ω in E, cumRN M ψ ν t ω ∂(preLaw M.F) = changeLaw M.F M.Gbar ν E
  | 0, E, hE => by
    have hE0 : MeasurableSet[ψ.infoFiltration (ν - 1)] E := by simpa using hE
    have h1 : ∀ ω, cumRN M ψ ν 0 ω = 1 := fun _ ↦ by simp [cumRN]
    simp_rw [h1]
    rw [setLIntegral_one, changeLaw_trim_eq_preLaw M.F M.Gbar ψ hν hE0]
  | t + 1, E, hE => by
    classical
    let k := ν - 1 + t
    have hk_eq : ν - 1 + (t + 1) = k + 1 := by omega
    rw [hk_eq] at hE
    let μ₁ : Measure (ExpSample m 𝓧) := (preLaw M.F).withDensity (cumRN M ψ ν (t + 1))
    let μ₂ : Measure (ExpSample m 𝓧) := changeLaw M.F M.Gbar ν
    have hcum_meas : Measurable (cumRN M ψ ν (t + 1)) :=
      (measurable_cumRN M ψ ν (t + 1)).mono (ψ.infoFiltration.le (ν - 1 + (t + 1))) le_rfl
    have hstep_basic : ∀ (A : Set (ExpSample m 𝓧)) (S : Set (Option ((i : Fin m) × 𝓧 i))),
        MeasurableSet[ψ.infoFiltration k] A → MeasurableSet S →
        μ₁ (A ∩ obsAt ψ.act k ⁻¹' S) = μ₂ (A ∩ obsAt ψ.act k ⁻¹' S) := by
      intro A S hA hS
      have hAS_k1 : MeasurableSet[ψ.infoFiltration (k + 1)] (A ∩ obsAt ψ.act k ⁻¹' S) := by
        rw [Policy.infoFiltration_apply, infoFiltrationSeq_succ]
        have hA' : MeasurableSet[infoFiltrationSeq ψ.act k] A := by
          rwa [← Policy.infoFiltration_apply]
        exact MeasurableSet.inter
          ((le_sup_left : infoFiltrationSeq ψ.act k ≤ _) A hA')
          ((le_sup_right : MeasurableSpace.comap (obsAt ψ.act k) inferInstance ≤ _)
            (obsAt ψ.act k ⁻¹' S) ⟨S, hS, rfl⟩)
      have hAS_amb : MeasurableSet (A ∩ obsAt ψ.act k ⁻¹' S) :=
        ψ.infoFiltration.le (k + 1) _ hAS_k1
      rw [withDensity_apply _ hAS_amb]
      have hnone_set : MeasurableSet[ψ.infoFiltration k] (A ∩ {ω | ψ.act k ω = none}) := by
        refine hA.inter ?_
        rw [Policy.infoFiltration_apply]
        exact ψ.act_measurable k Option.measurableSet_none
      have hsome_set : ∀ i : Fin m,
          MeasurableSet[ψ.infoFiltration k] (A ∩ {ω | ψ.act k ω = some i}) := fun i ↦ by
        have hsi : MeasurableSet ({some i} : Set (ExpAction m)) := by
          simpa using
            Option.measurableEmbedding_some.measurableSet_image.mpr (measurableSet_singleton i)
        refine hA.inter ?_
        rw [Policy.infoFiltration_apply]
        exact ψ.act_measurable k hsi
      let Si : ∀ i : Fin m, Set (𝓧 i) :=
        fun i ↦ (fun x : 𝓧 i ↦ (some ⟨i, x⟩ : Option ((j : Fin m) × 𝓧 j))) ⁻¹' S
      have hSi : ∀ i : Fin m, MeasurableSet (Si i) := fun i ↦ by
        have hmk : Measurable (Sigma.mk i : 𝓧 i → (j : Fin m) × 𝓧 j) :=
          Measurable.of_le_map
            (iInf_le (fun j : Fin m ↦ MeasurableSpace.map (Sigma.mk j) inferInstance) i)
        exact (Option.measurable_some.comp hmk) hS
      let Bnone : Set (ExpSample m 𝓧) :=
        if none ∈ S then A ∩ {ω | ψ.act k ω = none} else ∅
      let Bsome : Fin m → Set (ExpSample m 𝓧) :=
        fun i ↦ (A ∩ {ω | ψ.act k ω = some i}) ∩ {ω | ω k i ∈ Si i}
      have hdecomp : A ∩ obsAt ψ.act k ⁻¹' S = Bnone ∪ ⋃ i : Fin m, Bsome i := by
        ext ω
        simp only [Bnone, Bsome, Si, Set.mem_inter_iff, Set.mem_preimage, obsAt_apply,
          Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq]
        cases hact : ψ.act k ω with
        | none => by_cases hn : none ∈ S <;> simp [hn, hact]
        | some i => by_cases hn : none ∈ S <;> simp [hn, hact]
      have hBnone_meas : MeasurableSet Bnone := by
        dsimp only [Bnone]
        split_ifs
        · exact ψ.infoFiltration.le k _ hnone_set
        · exact MeasurableSet.empty
      have hBsome_meas : ∀ i : Fin m, MeasurableSet (Bsome i) := fun i ↦
        (ψ.infoFiltration.le k _ (hsome_set i)).inter
          (((measurable_pi_apply i).comp (measurable_pi_apply k)) (hSi i))
      have hdisj_some : Pairwise (Function.onFun Disjoint Bsome) := fun i j hij ↦
        Set.disjoint_left.mpr fun ω hi hj ↦
          hij (Option.some_injective _ (hi.1.2.symm.trans hj.1.2))
      have hdisj_top : Disjoint Bnone (⋃ i : Fin m, Bsome i) := by
        rw [Set.disjoint_left]
        intro ω hbn hbs
        rcases Set.mem_iUnion.mp hbs with ⟨i, hi⟩
        dsimp only [Bnone] at hbn
        split_ifs at hbn with hn
        · exact absurd (hbn.2.symm.trans hi.1.2) (by simp)
        · exact hbn
      have hlhs_none : ∫⁻ ω in Bnone, cumRN M ψ ν (t + 1) ω ∂(preLaw M.F) = μ₂ Bnone := by
        dsimp only [Bnone]
        split_ifs with hn
        · have hcongr : EqOn (cumRN M ψ ν (t + 1)) (cumRN M ψ ν t)
              (A ∩ {ω | ψ.act k ω = none}) := fun ω hω ↦ by
            have hact_none : ψ.act (ν - 1 + t) ω = none := hω.2
            simp [cumRN, Finset.prod_range_succ, stepRN, hact_none]
          rw [setLIntegral_congr_fun (ψ.infoFiltration.le k _ hnone_set) hcongr]
          exact setLIntegral_cumRN_eq_changeLaw M ψ hν t _ hnone_set
        · simp
      have hlhs_some : ∀ i : Fin m,
          ∫⁻ ω in Bsome i, cumRN M ψ ν (t + 1) ω ∂(preLaw M.F) = μ₂ (Bsome i) := by
        intro i
        let Ai := A ∩ {ω | ψ.act k ω = some i}
        have hAi_amb : MeasurableSet Ai := ψ.infoFiltration.le k _ (hsome_set i)
        have hcongr : EqOn (cumRN M ψ ν (t + 1))
            (fun ω ↦ cumRN M ψ ν t ω * (M.Gbar i).rnDeriv (M.F i) (ω k i)) (Bsome i) :=
          fun ω hω ↦ by
            have hact_some : ψ.act (ν - 1 + t) ω = some i := hω.1.2
            simp [cumRN, Finset.prod_range_succ, stepRN, hact_some, k]
        rw [setLIntegral_congr_fun (hBsome_meas i) hcongr, ← lintegral_indicator (hBsome_meas i)]
        have hind_eq : ∀ ω, (Bsome i).indicator
              (fun ω' ↦ cumRN M ψ ν t ω' * (M.Gbar i).rnDeriv (M.F i) (ω' k i)) ω =
            (Ai.indicator (cumRN M ψ ν t) ω) *
              ({ω' : ExpSample m 𝓧 | ω' k i ∈ Si i}.indicator
                (fun ω' ↦ (M.Gbar i).rnDeriv (M.F i) (ω' k i)) ω) := by
          intro ω
          by_cases h1 : ω ∈ Ai <;> by_cases h2 : ω k i ∈ Si i
          · have hm : ω ∈ Bsome i := ⟨h1, h2⟩; simp [Bsome, Ai, hm, h1, h2]
          · have hm : ω ∉ Bsome i := fun h ↦ h2 h.2; simp [Bsome, Ai, hm, h1, h2]
          · have hm : ω ∉ Bsome i := fun h ↦ h1 h.1; simp [Bsome, Ai, hm, h1, h2]
          · have hm : ω ∉ Bsome i := fun h ↦ h1 h.1; simp [Bsome, Ai, hm, h1, h2]
        simp_rw [hind_eq]
        have hind_F : ProbabilityTheory.Indep (ψ.infoFiltration k)
            (MeasurableSpace.comap (fun ω : ExpSample m 𝓧 ↦ ω k) inferInstance) (preLaw M.F) := by
          rw [preLaw_def]
          exact indep_coord_infoFiltration (fun _ ↦ preStepMeasure M.F) ψ k
        have hf_meas : Measurable[ψ.infoFiltration k] (Ai.indicator (cumRN M ψ ν t)) :=
          (measurable_cumRN M ψ ν t).indicator (hsome_set i)
        let gF : (∀ j : Fin m, 𝓧 j) → ℝ≥0∞ :=
          fun y ↦ (Si i).indicator ((M.Gbar i).rnDeriv (M.F i)) (y i)
        have hgF_meas : Measurable gF :=
          ((Measure.measurable_rnDeriv (M.Gbar i) (M.F i)).indicator (hSi i)).comp
            (measurable_pi_apply i)
        have hg_meas : Measurable[MeasurableSpace.comap (fun ω : ExpSample m 𝓧 ↦ ω k) inferInstance]
            (fun ω : ExpSample m 𝓧 ↦
              {ω' : ExpSample m 𝓧 | ω' k i ∈ Si i}.indicator
                (fun ω' ↦ (M.Gbar i).rnDeriv (M.F i) (ω' k i)) ω) := by
          have heq_g : (fun ω : ExpSample m 𝓧 ↦
              {ω' : ExpSample m 𝓧 | ω' k i ∈ Si i}.indicator
                (fun ω' ↦ (M.Gbar i).rnDeriv (M.F i) (ω' k i)) ω) =
              gF ∘ (fun ω : ExpSample m 𝓧 ↦ ω k) := by
            ext ω; by_cases h2 : ω k i ∈ Si i <;> simp [gF, h2]
          rw [heq_g]
          exact hgF_meas.comp (comap_measurable _)
        rw [
          ProbabilityTheory.lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace
            (ψ.infoFiltration.le k) (measurable_pi_apply k).comap_le hind_F hf_meas hg_meas,
          lintegral_indicator hAi_amb, setLIntegral_cumRN_eq_changeLaw M ψ hν t Ai (hsome_set i)]
        have hint_rn : ∫⁻ ω : ExpSample m 𝓧,
            {ω' : ExpSample m 𝓧 | ω' k i ∈ Si i}.indicator
              (fun ω' ↦ (M.Gbar i).rnDeriv (M.F i) (ω' k i)) ω ∂(preLaw M.F) =
            M.Gbar i (Si i) := by
          have hm_eval : Measurable (fun ω : ExpSample m 𝓧 ↦ ω k i) :=
            (measurable_pi_apply i).comp (measurable_pi_apply k)
          have hmap_int := lintegral_map (μ := preLaw M.F)
            ((Measure.measurable_rnDeriv (M.Gbar i) (M.F i)).indicator (hSi i)) hm_eval
          rw [preLaw_coord_map M.F k i, lintegral_indicator (hSi i),
            Measure.setLIntegral_rnDeriv (M.ac_lfl i)] at hmap_int
          exact hmap_int.symm
        rw [hint_rn]
        let Pstep : ℕ → Measure (∀ j : Fin m, 𝓧 j) :=
          fun j ↦ preStepMeasure (if j + 1 < ν then M.F else M.Gbar)
        let _ : ∀ j, IsProbabilityMeasure (Pstep j) := fun j ↦ by
          dsimp [Pstep]; split_ifs <;> infer_instance
        have hind_G : ProbabilityTheory.Indep (ψ.infoFiltration k)
            (MeasurableSpace.comap (fun ω : ExpSample m 𝓧 ↦ ω k) inferInstance) μ₂ := by
          dsimp [μ₂]; rw [changeLaw_def]; exact indep_coord_infoFiltration Pstep ψ k
        have hright_meas : MeasurableSet[MeasurableSpace.comap
            (fun ω : ExpSample m 𝓧 ↦ ω k) inferInstance]
            {ω : ExpSample m 𝓧 | ω k i ∈ Si i} :=
          ⟨(Function.eval i) ⁻¹' (Si i), measurable_pi_apply i (hSi i), rfl⟩
        have hprod_G : μ₂ (Bsome i) = μ₂ Ai * μ₂ {ω : ExpSample m 𝓧 | ω k i ∈ Si i} :=
          (ProbabilityTheory.Indep_iff _ _ _).mp hind_G Ai _ (hsome_set i) hright_meas
        have hmarg_G : μ₂ {ω : ExpSample m 𝓧 | ω k i ∈ Si i} = M.Gbar i (Si i) := by
          have hm_eval : Measurable (fun ω : ExpSample m 𝓧 ↦ ω k i) :=
            (measurable_pi_apply i).comp (measurable_pi_apply k)
          have hmap_app := Measure.map_apply hm_eval (hSi i) (μ := μ₂)
          rw [changeLaw_post_coord_map M.F M.Gbar (by omega : ν ≤ k + 1) i] at hmap_app
          exact hmap_app.symm
        rw [hprod_G, hmarg_G]
      rw [hdecomp, lintegral_union (MeasurableSet.iUnion hBsome_meas) hdisj_top,
        lintegral_iUnion hBsome_meas hdisj_some, hlhs_none,
        measure_union hdisj_top (MeasurableSet.iUnion hBsome_meas),
        measure_iUnion hdisj_some hBsome_meas]
      congr 1
      exact tsum_congr hlhs_some
    have huniv : μ₁ Set.univ = μ₂ Set.univ := by
      simpa using hstep_basic Set.univ Set.univ
        (@MeasurableSet.univ _ (ψ.infoFiltration k)) MeasurableSet.univ
    have hfin₁ : IsFiniteMeasure μ₁ := ⟨by rw [huniv]; exact measure_lt_top μ₂ Set.univ⟩
    obtain ⟨hgen, hpi⟩ := sup_comap_eq_generateFrom_piSystem
      (ψ.infoFiltration k) (obsAt ψ.act k)
    have hm_eq : ψ.infoFiltration (k + 1) =
        MeasurableSpace.generateFrom
          {S₀ : Set (ExpSample m 𝓧) | ∃ A : Set (ExpSample m 𝓧),
            ∃ S : Set (Option ((i : Fin m) × 𝓧 i)),
            MeasurableSet[ψ.infoFiltration k] A ∧ MeasurableSet S ∧
              S₀ = A ∩ obsAt ψ.act k ⁻¹' S} := by
      rw [Policy.infoFiltration_apply, infoFiltrationSeq_succ, ← Policy.infoFiltration_apply]
      exact hgen
    have heq_E : μ₁ E = μ₂ E :=
      MeasureTheory.ext_on_measurableSpace_of_generate_finite
        (inferInstance : MeasurableSpace (ExpSample m 𝓧)) _
        (by rintro _ ⟨A, S, hA, hS, rfl⟩; exact hstep_basic A S hA hS)
        (ψ.infoFiltration.le (k + 1)) hm_eq hpi huniv hE
    rw [← withDensity_apply _ (ψ.infoFiltration.le (k + 1) E hE)]
    exact heq_E

private lemma ae_exp_stepLLR_eq_stepRN {m : ℕ} {𝓧 : Fin m → Type*}
    [∀ i, MeasurableSpace (𝓧 i)]
    (M : RobustQCDModel m 𝓧) (ψ : Policy m 𝓧) (k : ℕ) :
    ∀ᵐ ω ∂(preLaw M.F),
      ENNReal.ofReal (Real.exp (stepLLR M ψ k ω)) = stepRN M ψ k ω := by
  have hcoord : ∀ i : Fin m,
      ∀ᵐ ω ∂(preLaw M.F),
        ENNReal.ofReal (Real.exp (MeasureTheory.llr (M.Gbar i) (M.F i) (ω k i))) =
          (M.Gbar i).rnDeriv (M.F i) (ω k i) := by
    intro i
    have hm_eval : Measurable (fun ω : ExpSample m 𝓧 ↦ ω k i) :=
      (measurable_pi_apply i).comp (measurable_pi_apply k)
    have hae_x : ∀ᵐ x ∂((preLaw M.F).map (fun ω : ExpSample m 𝓧 ↦ ω k i)),
        ENNReal.ofReal (Real.exp (MeasureTheory.llr (M.Gbar i) (M.F i) x)) =
          (M.Gbar i).rnDeriv (M.F i) x := by
      rw [preLaw_coord_map M.F k i]
      filter_upwards [MeasureTheory.exp_llr_of_ac' (M.Gbar i) (M.F i) (M.ac_pre i),
        Measure.rnDeriv_lt_top (M.Gbar i) (M.F i)] with x hx htop
      rw [hx, ENNReal.ofReal_toReal htop.ne]
    exact ae_of_ae_map hm_eval.aemeasurable hae_x
  filter_upwards [ae_all_iff.mpr hcoord] with ω hω
  cases hact : ψ.act k ω with
  | none => simp [stepLLR, stepRN, hact]
  | some i => simpa [stepLLR, stepRN, hact] using hω i

private lemma ae_exp_cumLLR_eq_cumRN {m : ℕ} {𝓧 : Fin m → Type*}
    [∀ i, MeasurableSpace (𝓧 i)]
    (M : RobustQCDModel m 𝓧) (ψ : Policy m 𝓧) (ν t : ℕ) :
    ∀ᵐ ω ∂(preLaw M.F),
      ENNReal.ofReal (Real.exp (cumLLR M ψ ν t ω)) = cumRN M ψ ν t ω := by
  have hall : ∀ s : ℕ, ∀ᵐ ω ∂(preLaw M.F),
      ENNReal.ofReal (Real.exp (stepLLR M ψ (ν - 1 + s) ω)) = stepRN M ψ (ν - 1 + s) ω :=
    fun s ↦ ae_exp_stepLLR_eq_stepRN M ψ (ν - 1 + s)
  filter_upwards [ae_all_iff.mpr hall] with ω hω
  simp only [cumLLR, cumRN, Real.exp_sum]
  rw [ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ (Real.exp_pos _).le)]
  exact Finset.prod_congr rfl fun s _ ↦ hω s

private lemma changeLaw_window_le_of_cumLLR_le {m : ℕ} {𝓧 : Fin m → Type*}
    [∀ i, MeasurableSpace (𝓧 i)]
    (M : RobustQCDModel m 𝓧) (ψ : Policy m 𝓧) {ν : ℕ} (hν : 1 ≤ ν) (K : ℕ) (c : ℝ) :
    changeLaw M.F M.Gbar ν
        (falseAlarmWindow ψ K ν ∩ {ω | ∀ t ≤ K, cumLLR M ψ ν t ω ≤ c}) ≤
      ENNReal.ofReal (Real.exp c) * preLaw M.F (falseAlarmWindow ψ K ν) := by
  let W := falseAlarmWindow ψ K ν ∩ {ω | ∀ t ≤ K, cumLLR M ψ ν t ω ≤ c}
  let A : ℕ → Set (ExpSample m 𝓧) :=
    fun t ↦ {ω | ψ.stopTime ω = ((ν + t : ℕ) : WithTop ℕ)} ∩
      {ω | ∀ s ≤ K, cumLLR M ψ ν s ω ≤ c}
  have hW_sub : W ⊆ ⋃ t ∈ Finset.range K, A t := by
    intro ω ⟨⟨h1, h2⟩, hbd⟩
    cases hτ : ψ.stopTime ω with
    | top =>
      rw [hτ] at h2
      exact absurd h2 (not_lt_of_ge le_top)
    | coe n =>
      rw [hτ] at h1 h2
      have h1' : ν ≤ n := Nat.cast_le.mp h1
      have h2' : n < ν + K := Nat.cast_lt.mp h2
      refine Set.mem_iUnion.mpr ⟨n - ν, Set.mem_iUnion.mpr
        ⟨Finset.mem_range.mpr (by omega), ⟨?_, hbd⟩⟩⟩
      change ψ.stopTime ω = ((ν + (n - ν) : ℕ) : WithTop ℕ)
      rw [hτ, Nat.add_sub_of_le h1']
      rfl
  have hA_step : ∀ t : ℕ, t < K →
      changeLaw M.F M.Gbar ν (A t) ≤
        ENNReal.ofReal (Real.exp c) *
          preLaw M.F {ω | ψ.stopTime ω = ((ν + t : ℕ) : WithTop ℕ)} := by
    intro t ht
    let Et : Set (ExpSample m 𝓧) :=
      {ω | ψ.stopTime ω = ((ν + t : ℕ) : WithTop ℕ)} ∩ {ω | cumLLR M ψ ν (t + 1) ω ≤ c}
    have hAt_sub : A t ⊆ Et := fun ω ⟨h1, h2⟩ ↦ ⟨h1, h2 (t + 1) (by omega)⟩
    have hstop_meas : MeasurableSet[ψ.infoFiltration (ν - 1 + (t + 1))]
        {ω | ψ.stopTime ω = ((ν + t : ℕ) : WithTop ℕ)} := by
      have hidx : ν - 1 + (t + 1) = ν + t := by omega
      rw [hidx]
      exact ψ.isStoppingTime_infoFiltration.measurableSet_eq (ν + t)
    have hcum_meas : MeasurableSet[ψ.infoFiltration (ν - 1 + (t + 1))]
        {ω | cumLLR M ψ ν (t + 1) ω ≤ c} :=
      measurable_cumLLR M ψ ν (t + 1) measurableSet_Iic
    have hEt_meas : MeasurableSet[ψ.infoFiltration (ν - 1 + (t + 1))] Et :=
      hstop_meas.inter hcum_meas
    have hEt_amb : MeasurableSet Et := ψ.infoFiltration.le (ν - 1 + (t + 1)) _ hEt_meas
    have hRN_eq := setLIntegral_cumRN_eq_changeLaw M ψ hν (t + 1) Et hEt_meas
    have hle_exp : ∫⁻ ω in Et, cumRN M ψ ν (t + 1) ω ∂(preLaw M.F) ≤
        ENNReal.ofReal (Real.exp c) * preLaw M.F Et := by
      have hae : ∀ᵐ ω ∂((preLaw M.F).restrict Et),
          cumRN M ψ ν (t + 1) ω ≤ ENNReal.ofReal (Real.exp c) := by
        filter_upwards [ae_restrict_of_ae (ae_exp_cumLLR_eq_cumRN M ψ ν (t + 1)),
          ae_restrict_mem hEt_amb] with ω hω hmem
        rw [← hω]
        exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hmem.2)
      calc ∫⁻ ω in Et, cumRN M ψ ν (t + 1) ω ∂(preLaw M.F)
          ≤ ∫⁻ _ in Et, ENNReal.ofReal (Real.exp c) ∂(preLaw M.F) := lintegral_mono_ae hae
        _ = ENNReal.ofReal (Real.exp c) * preLaw M.F Et := setLIntegral_const Et _
    have hEt_sub : Et ⊆ {ω | ψ.stopTime ω = ((ν + t : ℕ) : WithTop ℕ)} := fun _ h ↦ h.1
    calc changeLaw M.F M.Gbar ν (A t)
        ≤ changeLaw M.F M.Gbar ν Et := measure_mono hAt_sub
      _ = ∫⁻ ω in Et, cumRN M ψ ν (t + 1) ω ∂(preLaw M.F) := hRN_eq.symm
      _ ≤ ENNReal.ofReal (Real.exp c) * preLaw M.F Et := hle_exp
      _ ≤ ENNReal.ofReal (Real.exp c) *
            preLaw M.F {ω | ψ.stopTime ω = ((ν + t : ℕ) : WithTop ℕ)} :=
          mul_le_mul_right (measure_mono hEt_sub) _
  have hsum_pre : ∑ t ∈ Finset.range K,
      preLaw M.F {ω | ψ.stopTime ω = ((ν + t : ℕ) : WithTop ℕ)} =
      preLaw M.F (falseAlarmWindow ψ K ν) := by
    have hdisj : PairwiseDisjoint (Finset.range K : Set ℕ)
        (fun t ↦ {ω : ExpSample m 𝓧 | ψ.stopTime ω = ((ν + t : ℕ) : WithTop ℕ)}) := by
      intro s _ t _ hst
      change Disjoint _ _
      rw [Set.disjoint_left]
      intro ω h1 h2
      simp only [Set.mem_ofPred_eq] at h1 h2
      rw [h1] at h2
      have heq : ν + s = ν + t := Nat.cast_inj.mp h2
      exact hst (by omega)
    have hmeas_t : ∀ t ∈ Finset.range K,
        MeasurableSet {ω : ExpSample m 𝓧 | ψ.stopTime ω = ((ν + t : ℕ) : WithTop ℕ)} :=
      fun t _ ↦ ψ.isStoppingTime.measurable' (measurableSet_singleton _)
    have hunion : (⋃ t ∈ Finset.range K,
        {ω : ExpSample m 𝓧 | ψ.stopTime ω = ((ν + t : ℕ) : WithTop ℕ)}) =
        falseAlarmWindow ψ K ν := by
      ext ω
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Finset.mem_range, falseAlarmWindow]
      cases hτ : ψ.stopTime ω with
      | top =>
        exact ⟨fun ⟨_, _, h⟩ ↦ False.elim (WithTop.top_ne_coe h),
          fun ⟨_, h⟩ ↦ False.elim (not_top_lt h)⟩
      | coe n =>
        refine ⟨fun ⟨t, ht, heq⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
        · have heq' : n = ν + t := Nat.cast_inj.mp heq
          exact ⟨Nat.cast_le.mpr (by omega), Nat.cast_lt.mpr (by omega)⟩
        · have h1' : ν ≤ n := Nat.cast_le.mp h1
          have h2' : n < ν + K := Nat.cast_lt.mp h2
          exact ⟨n - ν, by omega, congrArg Nat.cast (by omega)⟩
    rw [← hunion, measure_biUnion_finset hdisj hmeas_t]
  calc changeLaw M.F M.Gbar ν W
      ≤ changeLaw M.F M.Gbar ν (⋃ t ∈ Finset.range K, A t) := measure_mono hW_sub
    _ ≤ ∑ t ∈ Finset.range K, changeLaw M.F M.Gbar ν (A t) := measure_biUnion_finset_le _ _
    _ ≤ ∑ t ∈ Finset.range K, ENNReal.ofReal (Real.exp c) *
          preLaw M.F {ω | ψ.stopTime ω = ((ν + t : ℕ) : WithTop ℕ)} :=
        Finset.sum_le_sum fun t ht ↦ hA_step t (Finset.mem_range.mp ht)
    _ = ENNReal.ofReal (Real.exp c) * ∑ t ∈ Finset.range K,
          preLaw M.F {ω | ψ.stopTime ω = ((ν + t : ℕ) : WithTop ℕ)} := (Finset.mul_sum _ _ _).symm
    _ = ENNReal.ofReal (Real.exp c) * preLaw M.F (falseAlarmWindow ψ K ν) := by rw [hsum_pre]

/-! ### Step 3: Martingale `L²` Maximal Bound Under `changeLaw M.F M.Gbar ν` -/

private def shiftedFiltration {m : ℕ} {𝓧 : Fin m → Type*} [∀ i, MeasurableSpace (𝓧 i)]
    (ψ : Policy m 𝓧) (k₀ : ℕ) :
    Filtration ℕ (inferInstance : MeasurableSpace (ExpSample m 𝓧)) where
  seq t := ψ.infoFiltration (k₀ + t)
  mono' := monotone_nat_of_le_succ fun t ↦ ψ.infoFiltration.mono (by omega)
  le' t := ψ.infoFiltration.le (k₀ + t)

private noncomputable def stepDrift {m : ℕ} {𝓧 : Fin m → Type*} [∀ i, MeasurableSpace (𝓧 i)]
    (M : RobustQCDModel m 𝓧) (ψ : Policy m 𝓧) (k : ℕ) (ω : ExpSample m 𝓧) : ℝ :=
  match ψ.act k ω with
  | none => 0
  | some i => M.klReal i

private noncomputable def stepNoise {m : ℕ} {𝓧 : Fin m → Type*} [∀ i, MeasurableSpace (𝓧 i)]
    (M : RobustQCDModel m 𝓧) (ψ : Policy m 𝓧) (k : ℕ) (ω : ExpSample m 𝓧) : ℝ :=
  stepLLR M ψ k ω - stepDrift M ψ k ω

private lemma measurable_stepDrift {m : ℕ} {𝓧 : Fin m → Type*} [∀ i, MeasurableSpace (𝓧 i)]
    (M : RobustQCDModel m 𝓧) (ψ : Policy m 𝓧) (k : ℕ) :
    Measurable[ψ.infoFiltration k] (stepDrift M ψ k) := by
  let φ : ExpAction m → ℝ := fun a ↦
    match a with
    | none => 0
    | some i => M.klReal i
  have hφ : Measurable φ := Option.measurable_iff.mpr (measurable_of_countable _)
  have hcomp : stepDrift M ψ k = φ ∘ ψ.act k := by
    ext ω; simp only [Function.comp_apply, stepDrift]; cases ψ.act k ω <;> rfl
  rw [hcomp, Policy.infoFiltration_apply]
  exact hφ.comp (ψ.act_measurable k)

private lemma measurable_stepNoise {m : ℕ} {𝓧 : Fin m → Type*} [∀ i, MeasurableSpace (𝓧 i)]
    (M : RobustQCDModel m 𝓧) (ψ : Policy m 𝓧) (k : ℕ) :
    Measurable[ψ.infoFiltration (k + 1)] (stepNoise M ψ k) :=
  (measurable_stepLLR M ψ k).sub
    ((measurable_stepDrift M ψ k).mono (ψ.infoFiltration.mono (Nat.le_succ k)) le_rfl)

private lemma integrable_coord_llr_sub_kl_sq {m : ℕ} {𝓧 : Fin m → Type*}
    [∀ i, MeasurableSpace (𝓧 i)]
    (M : RobustQCDModel m 𝓧) {ν : ℕ} (hν : 1 ≤ ν) {k : ℕ} (hk : ν - 1 ≤ k) (i : Fin m) :
    Integrable (fun ω : ExpSample m 𝓧 ↦
      (MeasureTheory.llr (M.Gbar i) (M.F i) (ω k i) - M.klReal i) ^ 2)
      (changeLaw M.F M.Gbar ν) ∧
    ∫ ω : ExpSample m 𝓧,
      (MeasureTheory.llr (M.Gbar i) (M.F i) (ω k i) - M.klReal i) ^ 2
        ∂(changeLaw M.F M.Gbar ν) ≤
      2 * (∫ x, (MeasureTheory.llr (M.Gbar i) (M.F i) x) ^ 2 ∂(M.Gbar i) + (M.klReal i) ^ 2) := by
  let μ := changeLaw M.F M.Gbar ν
  have hmap_coord : μ.map (fun ω : ExpSample m 𝓧 ↦ ω k i) = M.Gbar i :=
    changeLaw_post_coord_map M.F M.Gbar (by omega : ν ≤ k + 1) i
  have hm_eval : Measurable (fun ω : ExpSample m 𝓧 ↦ ω k i) :=
    (measurable_pi_apply i).comp (measurable_pi_apply k)
  have hint_x : Integrable (fun x ↦ (MeasureTheory.llr (M.Gbar i) (M.F i) x - M.klReal i) ^ 2)
      (M.Gbar i) := by
    have hdom : ∀ x : 𝓧 i,
        (MeasureTheory.llr (M.Gbar i) (M.F i) x - M.klReal i) ^ 2 ≤
          2 * (MeasureTheory.llr (M.Gbar i) (M.F i) x) ^ 2 + 2 * (M.klReal i) ^ 2 := fun x ↦ by
      nlinarith [sq_nonneg (MeasureTheory.llr (M.Gbar i) (M.F i) x + M.klReal i)]
    refine ((M.integrable_llr_sq i |>.const_mul 2).add (integrable_const _)).mono'
      (((MeasureTheory.measurable_llr (M.Gbar i) (M.F i)).sub
        measurable_const).pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact hdom x)
  have hint_x_map : Integrable
      (fun x ↦ (MeasureTheory.llr (M.Gbar i) (M.F i) x - M.klReal i) ^ 2)
      (μ.map (fun ω : ExpSample m 𝓧 ↦ ω k i)) := by rwa [hmap_coord]
  refine ⟨(integrable_map_measure hint_x_map.aestronglyMeasurable hm_eval.aemeasurable).mp
    hint_x_map, ?_⟩
  have hint_eq := integral_map (μ := μ) hm_eval.aemeasurable hint_x_map.aestronglyMeasurable
  rw [hmap_coord] at hint_eq
  rw [← hint_eq]
  calc ∫ y, (MeasureTheory.llr (M.Gbar i) (M.F i) y - M.klReal i) ^ 2 ∂(M.Gbar i)
      ≤ ∫ x, 2 * ((MeasureTheory.llr (M.Gbar i) (M.F i) x) ^ 2 + (M.klReal i) ^ 2)
          ∂(M.Gbar i) :=
        integral_mono hint_x ((M.integrable_llr_sq i |>.add (integrable_const _)).const_mul 2)
          fun x ↦ by nlinarith [sq_nonneg (MeasureTheory.llr (M.Gbar i) (M.F i) x + M.klReal i)]
    _ = 2 * (∫ x, (MeasureTheory.llr (M.Gbar i) (M.F i) x) ^ 2 ∂(M.Gbar i) +
          (M.klReal i) ^ 2) := by
        rw [integral_const_mul, integral_add (M.integrable_llr_sq i) (integrable_const _)]
        simp [integral_const]

private lemma integrable_stepNoise_sq {m : ℕ} {𝓧 : Fin m → Type*}
    [∀ i, MeasurableSpace (𝓧 i)]
    (M : RobustQCDModel m 𝓧) (ψ : Policy m 𝓧) {ν : ℕ} (hν : 1 ≤ ν) {k : ℕ}
    (hk : ν - 1 ≤ k) :
    Integrable (fun ω ↦ (stepNoise M ψ k ω) ^ 2) (changeLaw M.F M.Gbar ν) := by
  let μ := changeLaw M.F M.Gbar ν
  have hpt : ∀ ω : ExpSample m 𝓧,
      (stepNoise M ψ k ω) ^ 2 ≤
        ∑ i : Fin m, (MeasureTheory.llr (M.Gbar i) (M.F i) (ω k i) - M.klReal i) ^ 2 := by
    intro ω
    cases hact : ψ.act k ω with
    | none =>
      simp only [stepNoise, stepLLR, stepDrift, hact, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow]
      exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    | some j =>
      simp only [stepNoise, stepLLR, stepDrift, hact]
      exact Finset.single_le_sum
        (f := fun i : Fin m ↦ (MeasureTheory.llr (M.Gbar i) (M.F i) (ω k i) - M.klReal i) ^ 2)
        (fun i _ ↦ sq_nonneg _) (Finset.mem_univ j)
  have hsum_int : Integrable (fun ω : ExpSample m 𝓧 ↦
      ∑ i : Fin m, (MeasureTheory.llr (M.Gbar i) (M.F i) (ω k i) - M.klReal i) ^ 2) μ :=
    MeasureTheory.integrable_finsetSum _ fun i _ ↦ (integrable_coord_llr_sub_kl_sq M hν hk i).1
  have hmeas_sq : Measurable (fun ω ↦ (stepNoise M ψ k ω) ^ 2) :=
    ((measurable_stepNoise M ψ k).mono (ψ.infoFiltration.le (k + 1)) le_rfl).pow_const 2
  refine hsum_int.mono' hmeas_sq.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact hpt ω

private lemma integrable_stepNoise {m : ℕ} {𝓧 : Fin m → Type*}
    [∀ i, MeasurableSpace (𝓧 i)]
    (M : RobustQCDModel m 𝓧) (ψ : Policy m 𝓧) {ν : ℕ} (hν : 1 ≤ ν) {k : ℕ}
    (hk : ν - 1 ≤ k) :
    Integrable (stepNoise M ψ k) (changeLaw M.F M.Gbar ν) := by
  have hsq := integrable_stepNoise_sq M ψ hν hk
  have hmeas : Measurable (stepNoise M ψ k) :=
    (measurable_stepNoise M ψ k).mono (ψ.infoFiltration.le (k + 1)) le_rfl
  refine (hsq.add (integrable_const 1)).mono' hmeas.aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  simp only [Real.norm_eq_abs, Pi.add_apply]
  nlinarith [sq_nonneg (|stepNoise M ψ k ω| - 1), sq_abs (stepNoise M ψ k ω)]

private lemma condExp_finset_sum' {Ω ι : Type*} {m₀ : MeasurableSpace Ω}
    {μ : Measure Ω} (m : MeasurableSpace Ω) (s : Finset ι) (f : ι → Ω → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    μ[∑ i ∈ s, f i | m] =ᵐ[μ] ∑ i ∈ s, μ[f i | m] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [condExp_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have ha_int : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have hs_int : ∀ i ∈ s, Integrable (f i) μ := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum_int : Integrable (∑ i ∈ s, f i) μ := by
      convert MeasureTheory.integrable_finsetSum s hs_int using 1
      ext ω; simp [Finset.sum_apply]
    filter_upwards [condExp_add ha_int hsum_int m, ih hs_int] with ω h1 h2
    simp only [Pi.add_apply] at h1 h2 ⊢
    rw [h1, h2]

private lemma condExp_stepNoise_ae_zero {m : ℕ} {𝓧 : Fin m → Type*}
    [∀ i, MeasurableSpace (𝓧 i)]
    (M : RobustQCDModel m 𝓧) (ψ : Policy m 𝓧) {ν : ℕ} (hν : 1 ≤ ν) {k : ℕ}
    (hk : ν - 1 ≤ k) :
    (changeLaw M.F M.Gbar ν)[stepNoise M ψ k | ψ.infoFiltration k] =ᵐ[changeLaw M.F M.Gbar ν]
      0 := by
  let μ := changeLaw M.F M.Gbar ν
  have hmap_coord : ∀ i : Fin m, μ.map (fun ω : ExpSample m 𝓧 ↦ ω k i) = M.Gbar i :=
    fun i ↦ changeLaw_post_coord_map M.F M.Gbar (by omega : ν ≤ k + 1) i
  have h_decomp : stepNoise M ψ k =
      fun ω ↦ ∑ i : Fin m, indicatorAt ψ k i ω *
        (MeasureTheory.llr (M.Gbar i) (M.F i) (ω k i) - M.klReal i) := by
    ext ω
    cases hact : ψ.act k ω <;> simp [stepNoise, stepLLR, stepDrift, hact, indicatorAt_apply]
  have hind : ProbabilityTheory.Indep (ψ.infoFiltration k)
      (MeasurableSpace.comap (fun ω : ExpSample m 𝓧 ↦ ω k) inferInstance) μ := by
    dsimp [μ]
    rw [changeLaw_def]
    let _ : ∀ j, IsProbabilityMeasure (preStepMeasure (if j + 1 < ν then M.F else M.Gbar)) :=
      fun j ↦ by split_ifs <;> infer_instance
    exact indep_coord_infoFiltration
      (fun j ↦ preStepMeasure (if j + 1 < ν then M.F else M.Gbar)) ψ k
  have hterm_int : ∀ i : Fin m,
      Integrable (fun ω : ExpSample m 𝓧 ↦
        MeasureTheory.llr (M.Gbar i) (M.F i) (ω k i) - M.klReal i) μ := fun i ↦ by
    have hm_eval : Measurable (fun ω : ExpSample m 𝓧 ↦ ω k i) :=
      (measurable_pi_apply i).comp (measurable_pi_apply k)
    have hint_x : Integrable (fun x ↦ MeasureTheory.llr (M.Gbar i) (M.F i) x - M.klReal i)
        (μ.map (fun ω : ExpSample m 𝓧 ↦ ω k i)) := by
      rw [hmap_coord i]
      exact (M.integrable_llr i).sub (integrable_const _)
    exact (integrable_map_measure hint_x.aestronglyMeasurable hm_eval.aemeasurable).mp hint_x
  have hterm_mul_int : ∀ i : Fin m,
      Integrable (fun ω : ExpSample m 𝓧 ↦
        indicatorAt ψ k i ω *
          (MeasureTheory.llr (M.Gbar i) (M.F i) (ω k i) - M.klReal i)) μ := fun i ↦
    (hterm_int i).bdd_mul
      ((measurable_indicatorAt ψ k i).mono (ψ.infoFiltration.le k) le_rfl).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (indicatorAt_nonneg ψ k i ω)]
        exact indicatorAt_le_one ψ k i ω)
  have hcond_sum : μ[stepNoise M ψ k | ψ.infoFiltration k] =ᵐ[μ]
      ∑ i : Fin m, μ[fun ω ↦ indicatorAt ψ k i ω *
        (MeasureTheory.llr (M.Gbar i) (M.F i) (ω k i) - M.klReal i) | ψ.infoFiltration k] := by
    have heq_sum : stepNoise M ψ k =
        ∑ i : Fin m, fun ω ↦ indicatorAt ψ k i ω *
          (MeasureTheory.llr (M.Gbar i) (M.F i) (ω k i) - M.klReal i) := by
      ext ω; simpa [Finset.sum_apply] using congrFun h_decomp ω
    rw [heq_sum]
    exact condExp_finset_sum' (ψ.infoFiltration k) Finset.univ _ (fun i _ ↦ hterm_mul_int i)
  have h_each_zero : ∀ i : Fin m,
      μ[fun ω ↦ indicatorAt ψ k i ω *
        (MeasureTheory.llr (M.Gbar i) (M.F i) (ω k i) - M.klReal i) | ψ.infoFiltration k] =ᵐ[μ]
        0 := by
    intro i
    have hsm_ind : StronglyMeasurable[ψ.infoFiltration k] (indicatorAt ψ k i) :=
      (measurable_indicatorAt ψ k i).stronglyMeasurable
    have hpull := MeasureTheory.condExp_mul_of_stronglyMeasurable_left hsm_ind
      (hterm_mul_int i) (hterm_int i)
    have hm_y : Measurable (fun y : (∀ j : Fin m, 𝓧 j) ↦
        MeasureTheory.llr (M.Gbar i) (M.F i) (y i) - M.klReal i) :=
      ((MeasureTheory.measurable_llr (M.Gbar i) (M.F i)).comp (measurable_pi_apply i)).sub
        measurable_const
    have hcond_indep := MeasureTheory.condExp_indep_eq
      (measurable_pi_apply k).comap_le (ψ.infoFiltration.le k)
      (hm_y.comp (comap_measurable _)).stronglyMeasurable hind.symm
    have hint_zero :
        ∫ ω, (MeasureTheory.llr (M.Gbar i) (M.F i) (ω k i) - M.klReal i) ∂μ = 0 := by
      have hm_eval : Measurable (fun ω : ExpSample m 𝓧 ↦ ω k i) :=
        (measurable_pi_apply i).comp (measurable_pi_apply k)
      have hint_x : Integrable (fun x ↦ MeasureTheory.llr (M.Gbar i) (M.F i) x - M.klReal i)
          (μ.map (fun ω : ExpSample m 𝓧 ↦ ω k i)) :=
        hmap_coord i ▸ (M.integrable_llr i).sub (integrable_const _)
      have hint_eq := integral_map (μ := μ) hm_eval.aemeasurable hint_x.aestronglyMeasurable
      rw [hmap_coord i] at hint_eq
      rw [← hint_eq, integral_sub (M.integrable_llr i) (integrable_const _),
        M.integral_llr_eq_klReal i]
      simp
    filter_upwards [hpull, hcond_indep] with ω h1 h2
    have h1' : μ[fun ω' ↦ indicatorAt ψ k i ω' *
        (MeasureTheory.llr (M.Gbar i) (M.F i) (ω' k i) - M.klReal i) | ψ.infoFiltration k] ω =
        indicatorAt ψ k i ω *
          μ[fun ω' ↦ MeasureTheory.llr (M.Gbar i) (M.F i) (ω' k i) - M.klReal i |
            ψ.infoFiltration k] ω := h1
    have h2' : μ[fun ω' ↦ MeasureTheory.llr (M.Gbar i) (M.F i) (ω' k i) - M.klReal i |
        ψ.infoFiltration k] ω =
        ∫ ω', (MeasureTheory.llr (M.Gbar i) (M.F i) (ω' k i) - M.klReal i) ∂μ := h2
    rw [h1', h2', hint_zero, mul_zero]; rfl
  filter_upwards [hcond_sum, ae_all_iff.mpr h_each_zero] with ω hcs hez
  have hsum0 : (∑ i : Fin m, μ[fun ω' ↦ indicatorAt ψ k i ω' *
      (MeasureTheory.llr (M.Gbar i) (M.F i) (ω' k i) - M.klReal i) |
      ψ.infoFiltration k]) ω = 0 := by
    rw [Finset.sum_apply]; exact Finset.sum_eq_zero fun i _ ↦ hez i
  rw [hcs, hsum0]; rfl

/-! ### Main Theorem -/

private lemma exists_gamma_threshold {m : ℕ} {𝓧 : Fin m → Type*} [∀ i, MeasurableSpace (𝓧 i)]
    (M : RobustQCDModel m 𝓧) {ε : ℝ} (hε_pos : 0 < ε) (hε_lt : ε < 1) :
    ∀ᶠ γ : ℝ in Filter.atTop,
      1 < γ ∧
      0 < (1 - ε / 2) * Real.log γ / M.klReal ⟨m - 1, by have := M.hm; omega⟩ ∧
      Real.exp ((1 - ε / 4) * Real.log γ) *
        (((Nat.floor ((1 - ε / 2) * Real.log γ /
          M.klReal ⟨m - 1, by have := M.hm; omega⟩) : ℕ) : ℝ) + 1) / γ < ε / 8 ∧
      ((Nat.floor ((1 - ε / 2) * Real.log γ /
          M.klReal ⟨m - 1, by have := M.hm; omega⟩) : ℕ) : ℝ) *
        (2 * ∑ i : Fin m,
          (∫ x, (MeasureTheory.llr (M.Gbar i) (M.F i) x) ^ 2 ∂(M.Gbar i) + (M.klReal i) ^ 2)) /
        ((1 - ε / 4) * Real.log γ -
          ((Nat.floor ((1 - ε / 2) * Real.log γ /
            M.klReal ⟨m - 1, by have := M.hm; omega⟩) : ℕ) : ℝ) *
            M.klReal ⟨m - 1, by have := M.hm; omega⟩) ^ 2 < ε / 8 ∧
      (1 - ε) * Real.log γ / M.klReal ⟨m - 1, by have := M.hm; omega⟩ ≤
        (1 - ε / 4) *
          ((Nat.floor ((1 - ε / 2) * Real.log γ /
            M.klReal ⟨m - 1, by have := M.hm; omega⟩) : ℕ) : ℝ) := by
  let Imax := M.klReal ⟨m - 1, by have := M.hm; omega⟩
  have hI_pos : 0 < Imax := M.klReal_pos ⟨m - 1, by have := M.hm; omega⟩
  let V : ℝ := 2 * ∑ i : Fin m,
    (∫ x, (MeasureTheory.llr (M.Gbar i) (M.F i) x) ^ 2 ∂(M.Gbar i) + (M.klReal i) ^ 2)
  have hV_nonneg : 0 ≤ V := mul_nonneg (by norm_num) <|
    Finset.sum_nonneg fun i _ ↦ add_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (sq_nonneg _)
  have h1e2_pos : 0 < 1 - ε / 2 := by linarith
  have h1e4_pos : 0 < 1 - ε / 4 := by linarith
  have h_log_top : Tendsto Real.log Filter.atTop Filter.atTop := Real.tendsto_log_atTop
  have h1 : ∀ᶠ γ : ℝ in Filter.atTop, 1 < γ := eventually_gt_atTop 1
  have h2 : ∀ᶠ γ : ℝ in Filter.atTop, 0 < (1 - ε / 2) * Real.log γ / Imax :=
    ((tendsto_atTop.mp h_log_top 1).mono fun γ hγ ↦ lt_of_lt_of_le zero_lt_one hγ).mono
      fun γ hγ ↦ div_pos (mul_pos h1e2_pos hγ) hI_pos
  have h3 : ∀ᶠ γ : ℝ in Filter.atTop,
      Real.exp ((1 - ε / 4) * Real.log γ) *
        (((Nat.floor ((1 - ε / 2) * Real.log γ / Imax) : ℕ) : ℝ) + 1) / γ < ε / 8 := by
    have h_o := (isLittleO_log_rpow_atTop (r := ε / 8) (by linarith)).tendsto_div_nhds_zero
    have h_rpow : Tendsto (fun γ : ℝ ↦ γ ^ (-(ε / 8))) Filter.atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop (by linarith)
    have h_zero : Tendsto (fun γ : ℝ ↦
        γ ^ (-(ε / 8)) * ((1 - ε / 2) / Imax * (Real.log γ / γ ^ (ε / 8)) + γ ^ (-(ε / 8))))
        Filter.atTop (𝓝 0) := by
      simpa using h_rpow.mul (((h_o.const_mul ((1 - ε / 2) / Imax)).add h_rpow))
    filter_upwards [eventually_gt_atTop 1,
      (tendsto_order.mp h_zero).2 (ε / 8) (by linarith)] with γ hγ1 hlt
    have hγ_pos : 0 < γ := zero_lt_one.trans hγ1
    have hfloor : ((Nat.floor ((1 - ε / 2) * Real.log γ / Imax) : ℕ) : ℝ) + 1 ≤
        (1 - ε / 2) / Imax * Real.log γ + 1 := by
      have hf :=
        Nat.floor_le (div_nonneg (mul_nonneg h1e2_pos.le (Real.log_pos hγ1).le) hI_pos.le)
      linarith [show (1 - ε / 2) * Real.log γ / Imax = (1 - ε / 2) / Imax * Real.log γ by ring]
    have hexp_eq : Real.exp ((1 - ε / 4) * Real.log γ) / γ = γ ^ (-(ε / 4)) := by
      rw [mul_comm, Real.exp_mul, Real.exp_log hγ_pos]
      conv_lhs => rhs; rw [← Real.rpow_one γ]
      rw [← Real.rpow_sub hγ_pos]; congr 1; ring
    have hpow_split : γ ^ (-(ε / 4)) = γ ^ (-(ε / 8)) * γ ^ (-(ε / 8)) := by
      rw [← Real.rpow_add hγ_pos]; congr 1; ring
    have h_inv : γ ^ (-(ε / 8)) * Real.log γ = Real.log γ / γ ^ (ε / 8) := by
      rw [Real.rpow_neg hγ_pos.le, inv_mul_eq_div]
    calc Real.exp ((1 - ε / 4) * Real.log γ) *
          (((Nat.floor ((1 - ε / 2) * Real.log γ / Imax) : ℕ) : ℝ) + 1) / γ
        = (Real.exp ((1 - ε / 4) * Real.log γ) / γ) *
            (((Nat.floor ((1 - ε / 2) * Real.log γ / Imax) : ℕ) : ℝ) + 1) := by ring
      _ ≤ (Real.exp ((1 - ε / 4) * Real.log γ) / γ) * ((1 - ε / 2) / Imax * Real.log γ + 1) :=
          mul_le_mul_of_nonneg_left hfloor (div_nonneg (Real.exp_pos _).le hγ_pos.le)
      _ = γ ^ (-(ε / 8)) * ((1 - ε / 2) / Imax * (Real.log γ / γ ^ (ε / 8)) + γ ^ (-(ε / 8))) := by
          rw [hexp_eq, hpow_split, ← h_inv]; ring
      _ < ε / 8 := hlt
  have h4 : ∀ᶠ γ : ℝ in Filter.atTop,
      ((Nat.floor ((1 - ε / 2) * Real.log γ / Imax) : ℕ) : ℝ) * V /
        ((1 - ε / 4) * Real.log γ -
          ((Nat.floor ((1 - ε / 2) * Real.log γ / Imax) : ℕ) : ℝ) * Imax) ^ 2 < ε / 8 := by
    have hL : ∀ᶠ γ : ℝ in Filter.atTop,
        max 1 ((8 / ε) * ((1 - ε / 2) / Imax * V) / (ε / 4) ^ 2 + 1) ≤ Real.log γ :=
      tendsto_atTop.mp h_log_top _
    filter_upwards [eventually_gt_atTop 1, hL] with γ hγ1 hlog
    have hlog_pos : 0 < Real.log γ := Real.log_pos hγ1
    have hfloor : ((Nat.floor ((1 - ε / 2) * Real.log γ / Imax) : ℕ) : ℝ) ≤
        (1 - ε / 2) * Real.log γ / Imax :=
      Nat.floor_le (div_nonneg (mul_nonneg h1e2_pos.le hlog_pos.le) hI_pos.le)
    have hnum_le : ((Nat.floor ((1 - ε / 2) * Real.log γ / Imax) : ℕ) : ℝ) * V ≤
        ((1 - ε / 2) / Imax * V) * Real.log γ := by
      have h := mul_le_mul_of_nonneg_right hfloor hV_nonneg
      linarith [show (1 - ε / 2) * Real.log γ / Imax * V = ((1 - ε / 2) / Imax * V) * Real.log γ by
        ring]
    have hgap_ge : (ε / 4) * Real.log γ ≤
        (1 - ε / 4) * Real.log γ -
          ((Nat.floor ((1 - ε / 2) * Real.log γ / Imax) : ℕ) : ℝ) * Imax := by
      have h1 : ((Nat.floor ((1 - ε / 2) * Real.log γ / Imax) : ℕ) : ℝ) * Imax ≤
          (1 - ε / 2) * Real.log γ :=
        (mul_le_mul_of_nonneg_right hfloor hI_pos.le).trans_eq (div_mul_cancel₀ _ hI_pos.ne')
      linarith
    have hden_ge : ((ε / 4) * Real.log γ) ^ 2 ≤
        ((1 - ε / 4) * Real.log γ -
          ((Nat.floor ((1 - ε / 2) * Real.log γ / Imax) : ℕ) : ℝ) * Imax) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (by linarith) hlog_pos.le) hgap_ge 2
    have hlog_ge2 : (8 / ε) * ((1 - ε / 2) / Imax * V) / (ε / 4) ^ 2 < Real.log γ :=
      lt_of_lt_of_le (lt_add_one _) ((le_max_right _ _).trans hlog)
    calc ((Nat.floor ((1 - ε / 2) * Real.log γ / Imax) : ℕ) : ℝ) * V /
          ((1 - ε / 4) * Real.log γ -
            ((Nat.floor ((1 - ε / 2) * Real.log γ / Imax) : ℕ) : ℝ) * Imax) ^ 2
        ≤ ((1 - ε / 2) / Imax * V) * Real.log γ / ((ε / 4) * Real.log γ) ^ 2 :=
          div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
      _ = ((1 - ε / 2) / Imax * V) / ((ε / 4) ^ 2 * Real.log γ) := by field_simp [hlog_pos.ne']
      _ < ε / 8 := by
          rw [div_lt_div_iff₀ (mul_pos (sq_pos_of_pos (by linarith)) hlog_pos) (by norm_num)]
          have h4_lt : (8 / ε) * ((1 - ε / 2) / Imax * V) < (ε / 4) ^ 2 * Real.log γ :=
            (div_lt_iff₀' (sq_pos_of_pos (by linarith))).mp hlog_ge2
          have h := mul_lt_mul_of_pos_left h4_lt hε_pos
          have hcancel : ε * (8 / ε * ((1 - ε / 2) / Imax * V)) =
              8 * ((1 - ε / 2) / Imax * V) := by field_simp [hε_pos.ne']
          linarith
  have h5 : ∀ᶠ γ : ℝ in Filter.atTop,
      (1 - ε) * Real.log γ / Imax ≤
        (1 - ε / 4) * ((Nat.floor ((1 - ε / 2) * Real.log γ / Imax) : ℕ) : ℝ) := by
    let α : ℝ := (1 - ε / 4) * (1 - ε / 2) - (1 - ε)
    have hα_pos : 0 < α := by dsimp [α]; nlinarith
    filter_upwards [eventually_gt_atTop 1,
      tendsto_atTop.mp h_log_top ((1 - ε / 4) * Imax / α)] with γ hγ1 hlog
    have hsub_1 : (1 - ε / 2) * Real.log γ / Imax - 1 <
        ((Nat.floor ((1 - ε / 2) * Real.log γ / Imax) : ℕ) : ℝ) := Nat.sub_one_lt_floor _
    have h1 : 1 - ε / 4 ≤ α * Real.log γ / Imax := by
      rw [le_div_iff₀ hI_pos]; exact (div_le_iff₀' hα_pos).mp hlog
    have hident : (1 - ε / 4) * ((1 - ε / 2) * Real.log γ / Imax - 1) -
        (1 - ε) * Real.log γ / Imax = α * Real.log γ / Imax - (1 - ε / 4) := by
      dsimp [α]; field_simp [hI_pos.ne']; ring
    have hmul := mul_le_mul_of_nonneg_left hsub_1.le h1e4_pos.le
    linarith
  exact (h1.and (h2.and (h3.and (h4.and h5)))).mono fun γ ⟨a, b, c, d, e⟩ ↦ ⟨a, b, c, d, e⟩

private lemma sq_sum_range_le (t : ℕ) (f : ℕ → ℝ) :
    (∑ s ∈ Finset.range t, f s) ^ 2 ≤ (t : ℝ) * ∑ s ∈ Finset.range t, (f s) ^ 2 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    set A := ∑ s ∈ Finset.range t, f s
    set S := ∑ s ∈ Finset.range t, (f s) ^ 2
    set B := f t
    cases Nat.eq_zero_or_pos t with
    | inl ht0 => subst ht0; simp [A, S, B]
    | inr ht_pos =>
      have ht_pos' : (0 : ℝ) < t := Nat.cast_pos.mpr ht_pos
      have hcs : (t : ℝ) * (S - 2 * A * B + (t : ℝ) * B ^ 2) =
          ((t : ℝ) * S - A ^ 2) + ((t : ℝ) * B - A) ^ 2 := by ring
      have hcs_nn : 0 ≤ S - 2 * A * B + (t : ℝ) * B ^ 2 := by
        nlinarith [sq_nonneg ((t : ℝ) * B - A)]
      have hdiff : ((t + 1 : ℕ) : ℝ) * (S + B ^ 2) - (A + B) ^ 2 =
          ((t : ℝ) * S - A ^ 2) + (S - 2 * A * B + (t : ℝ) * B ^ 2) := by push_cast; ring
      linarith

/-- Universal asymptotic WADD lower bound against the LFL profile `M.Gbar`: for any `ε > 0`
and all sufficiently large `γ`, every policy with `ENNReal.ofReal γ ≤ arlfa M.F ψ` has
`wadd M.F M.Gbar ψ ≥ ENNReal.ofReal ((1 - ε) * Real.log γ / M.klReal ⟨m - 1, _⟩)`. -/
theorem le_wadd_lfl_of_arlfa_ge {m : ℕ} {𝓧 : Fin m → Type*} [∀ i, MeasurableSpace (𝓧 i)]
    (M : RobustQCDModel m 𝓧) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ γ : ℝ in Filter.atTop,
      ∀ ψ : Policy m 𝓧, ENNReal.ofReal γ ≤ arlfa M.F ψ →
        ENNReal.ofReal ((1 - ε) * Real.log γ / M.klReal ⟨m - 1, by have := M.hm; omega⟩) ≤
          wadd M.F M.Gbar ψ := by
  by_cases hε1 : 1 ≤ ε
  · filter_upwards [eventually_ge_atTop 1] with γ hγ ψ _
    have hnonpos : (1 - ε) * Real.log γ / M.klReal ⟨m - 1, by have := M.hm; omega⟩ ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.log_nonneg hγ)) (M.klReal_pos _).le
    rw [ENNReal.ofReal_of_nonpos hnonpos]; exact bot_le
  push Not at hε1
  let Imax := M.klReal ⟨m - 1, by have := M.hm; omega⟩
  let V : ℝ := 2 * ∑ i : Fin m,
    (∫ x, (MeasureTheory.llr (M.Gbar i) (M.F i) x) ^ 2 ∂(M.Gbar i) + (M.klReal i) ^ 2)
  filter_upwards [exists_gamma_threshold M hε hε1] with
    γ ⟨hγ1, harg_pos, hexp_bound, hmart_bound, h_lower_bound⟩ ψ harl
  have hγ_pos : 0 < γ := zero_lt_one.trans hγ1
  have hI_pos : 0 < Imax := M.klReal_pos _
  let K : ℕ := Nat.floor ((1 - ε / 2) * Real.log γ / Imax)
  let c : ℝ := (1 - ε / 4) * Real.log γ
  obtain ⟨ν, hν1, hν_pos, hν_win⟩ := exists_prechange_time_of_arlfa_ge M.F ψ hγ_pos K harl
  let E₀ : Set (ExpSample m 𝓧) := {ω | (ν : WithTop ℕ) ≤ ψ.stopTime ω}
  have hE₀_meas : MeasurableSet[ψ.infoFiltration (ν - 1)] E₀ := by
    have heq : E₀ = ({ω | ψ.stopTime ω ≤ ((ν - 1 : ℕ) : WithTop ℕ)})ᶜ := by
      ext ω
      simp only [E₀, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
      cases hτ : ψ.stopTime ω with
      | top => simp
      | coe n =>
        exact ⟨fun h ↦ Nat.cast_lt.mpr (by have := Nat.cast_le.mp h; omega),
          fun h ↦ Nat.cast_le.mpr (by have := Nat.cast_lt.mp h; omega)⟩
    rw [heq]; exact (ψ.isStoppingTime_infoFiltration (ν - 1)).compl
  have hE₀_amb : MeasurableSet E₀ := ψ.infoFiltration.le (ν - 1) _ hE₀_meas
  have hE₀_eq : changeLaw M.F M.Gbar ν E₀ = preLaw M.F E₀ :=
    changeLaw_trim_eq_preLaw M.F M.Gbar ψ hν1 hE₀_meas
  have hE₀_pos : 0 < changeLaw M.F M.Gbar ν E₀ := hE₀_eq ▸ hν_pos
  have hE₀_ne_top : changeLaw M.F M.Gbar ν E₀ ≠ ⊤ := measure_ne_top _ _
  have h_win_bound : changeLaw M.F M.Gbar ν
      (falseAlarmWindow ψ K ν ∩ {ω | ∀ t ≤ K, cumLLR M ψ ν t ω ≤ c}) ≤
      ENNReal.ofReal (ε / 8) * changeLaw M.F M.Gbar ν E₀ := by
    have h3 : ENNReal.ofReal (Real.exp c) * ENNReal.ofReal (((K : ℝ) + 1) / γ) ≤
        ENNReal.ofReal (ε / 8) := by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← mul_div_assoc]
      exact ENNReal.ofReal_le_ofReal hexp_bound.le
    calc changeLaw M.F M.Gbar ν
          (falseAlarmWindow ψ K ν ∩ {ω | ∀ t ≤ K, cumLLR M ψ ν t ω ≤ c})
        ≤ ENNReal.ofReal (Real.exp c) * preLaw M.F (falseAlarmWindow ψ K ν) :=
          changeLaw_window_le_of_cumLLR_le M ψ hν1 K c
      _ ≤ ENNReal.ofReal (Real.exp c) *
            (ENNReal.ofReal (((K : ℝ) + 1) / γ) * preLaw M.F E₀) := mul_le_mul_right hν_win _
      _ = (ENNReal.ofReal (Real.exp c) * ENNReal.ofReal (((K : ℝ) + 1) / γ)) *
            changeLaw M.F M.Gbar ν E₀ := by rw [← hE₀_eq, mul_assoc]
      _ ≤ ENNReal.ofReal (ε / 8) * changeLaw M.F M.Gbar ν E₀ := mul_le_mul_left h3 _
  have hK_Imax_lt : (K : ℝ) * Imax < c := by
    have h1 : (K : ℝ) * Imax ≤ (1 - ε / 2) * Real.log γ :=
      (le_div_iff₀ hI_pos).mp (Nat.floor_le harg_pos.le)
    have hlog_pos : 0 < Real.log γ := Real.log_pos hγ1
    have h2 : (1 - ε / 2) * Real.log γ < c := by dsimp only [c]; nlinarith
    exact h1.trans_lt h2
  have h_mart_indep : changeLaw M.F M.Gbar ν (E₀ ∩ {ω | ∃ t ≤ K, c < cumLLR M ψ ν t ω}) ≤
      ENNReal.ofReal (ε / 8) * changeLaw M.F M.Gbar ν E₀ := by
    let μ := changeLaw M.F M.Gbar ν
    let ℱ := shiftedFiltration ψ (ν - 1)
    let D₀ : ℕ → ExpSample m 𝓧 → ℝ := fun s ω ↦ E₀.indicator (stepNoise M ψ (ν - 1 + s)) ω
    let M₀ : ℕ → ExpSample m 𝓧 → ℝ := fun t ω ↦ ∑ s ∈ Finset.range t, D₀ s ω
    have hD₀_meas : ∀ s : ℕ, Measurable[ℱ (s + 1)] (D₀ s) := fun s ↦
      ((measurable_stepNoise M ψ (ν - 1 + s)).mono
        (ψ.infoFiltration.mono (show ν - 1 + s + 1 ≤ ν - 1 + (s + 1) by omega)) le_rfl).indicator
        (ψ.infoFiltration.mono (show ν - 1 ≤ ν - 1 + (s + 1) by omega) _ hE₀_meas)
    have hD₀_int : ∀ s : ℕ, Integrable (D₀ s) μ := fun s ↦
      (integrable_stepNoise M ψ hν1 (Nat.le_add_right (ν - 1) s)).indicator hE₀_amb
    have hD₀_sq_int : ∀ s : ℕ, Integrable (fun ω ↦ (D₀ s ω) ^ 2) μ := fun s ↦ by
      have heq : (fun ω ↦ (D₀ s ω) ^ 2) =
          E₀.indicator (fun ω ↦ (stepNoise M ψ (ν - 1 + s) ω) ^ 2) := by
        ext ω; by_cases hω : ω ∈ E₀ <;> simp [D₀, hω]
      rw [heq]
      exact (integrable_stepNoise_sq M ψ hν1 (Nat.le_add_right (ν - 1) s)).indicator hE₀_amb
    have hD₀_cond : ∀ s : ℕ, μ[D₀ s | ℱ s] =ᵐ[μ] 0 := fun s ↦ by
      have hE₀_s : MeasurableSet[ℱ s] E₀ :=
        ψ.infoFiltration.mono (show ν - 1 ≤ ν - 1 + s by omega) _ hE₀_meas
      filter_upwards [condExp_indicator (integrable_stepNoise M ψ hν1 (Nat.le_add_right (ν - 1) s))
        hE₀_s, condExp_stepNoise_ae_zero M ψ hν1 (Nat.le_add_right (ν - 1) s)] with ω h1 h2
      change μ[D₀ s | ℱ s] ω = 0
      rw [h1, Set.indicator_apply]
      split_ifs
      · exact h2
      · rfl
    have hM₀_mart : Martingale M₀ ℱ μ := by
      have hadp : StronglyAdapted ℱ M₀ := fun t ↦ by
        have heq : M₀ t = ∑ s ∈ Finset.range t, D₀ s := by ext ω; simp [M₀]
        rw [heq]
        exact Finset.stronglyMeasurable_sum (Finset.range t) fun s hs ↦
          ((hD₀_meas s).mono (ℱ.mono (Nat.succ_le_of_lt (Finset.mem_range.mp hs)))
            le_rfl).stronglyMeasurable
      refine MeasureTheory.martingale_nat hadp
        (fun t ↦ MeasureTheory.integrable_finsetSum _ fun s _ ↦ hD₀_int s) fun t ↦ ?_
      have hsucc : M₀ (t + 1) = M₀ t + D₀ t := by ext ω; simp [M₀, Finset.sum_range_succ]
      rw [hsucc]
      filter_upwards [condExp_add (MeasureTheory.integrable_finsetSum _ fun s _ ↦ hD₀_int s)
        (hD₀_int t) (ℱ t),
        (condExp_of_stronglyMeasurable (ℱ.le t) (hadp t)
          (MeasureTheory.integrable_finsetSum _ fun s _ ↦ hD₀_int s)).eventuallyEq,
        hD₀_cond t] with ω ha hs h0
      rw [ha, Pi.add_apply, hs, h0, Pi.zero_apply, add_zero]
    have hM₀_sq_sub : Submartingale (fun t ω ↦ (M₀ t ω) ^ 2) ℱ μ := by
      have hadp : StronglyAdapted ℱ (fun t ω ↦ (M₀ t ω) ^ 2) := fun t ↦
        (hM₀_mart.stronglyAdapted t).pow 2
      have hint : ∀ t : ℕ, Integrable (fun ω ↦ (M₀ t ω) ^ 2) μ := fun t ↦
        ((MeasureTheory.integrable_finsetSum _ fun s _ ↦ hD₀_sq_int s).const_mul (t : ℝ)).mono'
          ((hadp t).mono (ℱ.le t)).aestronglyMeasurable
          (Eventually.of_forall fun ω ↦ by
            rw [Real.norm_of_nonneg (sq_nonneg _)]; exact sq_sum_range_le t fun s ↦ D₀ s ω)
      refine MeasureTheory.submartingale_nat hadp hint fun t ↦ ?_
      let X := M₀ t
      let D := D₀ t
      have hsucc_sq : Integrable (fun ω ↦ (X ω + D ω) ^ 2) μ := by
        simpa [X, D, M₀, Finset.sum_range_succ] using hint (t + 1)
      have hXD2 : Integrable (fun ω ↦ 2 * (X ω * D ω)) μ := by
        have heq : (fun ω ↦ 2 * (X ω * D ω)) =
            fun ω ↦ (X ω + D ω) ^ 2 - (X ω) ^ 2 - (D ω) ^ 2 := by ext ω; ring
        rw [heq]; exact (hsucc_sq.sub (hint t)).sub (hD₀_sq_int t)
      have hXD : Integrable (fun ω ↦ X ω * D ω) μ := by
        simpa [mul_assoc] using hXD2.const_mul (1 / 2 : ℝ)
      have h2_eq : (fun ω' ↦ 2 * (X ω' * D ω')) = (2 : ℝ) • (fun ω' ↦ X ω' * D ω') := by
        ext ω'; simp
      have hsucc_eq : (fun ω ↦ (M₀ (t + 1) ω) ^ 2) =
          (fun ω ↦ (X ω) ^ 2) + (fun ω ↦ 2 * (X ω * D ω)) + (fun ω ↦ (D ω) ^ 2) := by
        ext ω; simp [X, D, M₀, Finset.sum_range_succ]; ring
      rw [hsucc_eq]
      filter_upwards [condExp_add ((hint t).add hXD2) (hD₀_sq_int t) (ℱ t),
        condExp_add (hint t) hXD2 (ℱ t),
        (condExp_of_stronglyMeasurable (ℱ.le t) (hadp t) (hint t)).eventuallyEq,
        condExp_smul (2 : ℝ) (fun ω' ↦ X ω' * D ω') (ℱ t),
        MeasureTheory.condExp_mul_of_stronglyMeasurable_left
          (hM₀_mart.stronglyAdapted t) hXD (hD₀_int t),
        hD₀_cond t,
        condExp_nonneg (m := ℱ t) (Eventually.of_forall fun ω ↦ sq_nonneg (D ω))] with
        ω ha1 ha2 hx2 h2xd hxd hd hd2
      have hxd' : μ[fun ω'' ↦ X ω'' * D ω'' | ℱ t] ω = X ω * μ[D | ℱ t] ω := hxd
      change (X ω) ^ 2 ≤ μ[(fun ω' ↦ (X ω') ^ 2) + (fun ω' ↦ 2 * (X ω' * D ω')) +
        (fun ω' ↦ (D ω') ^ 2) | ℱ t] ω
      rw [ha1, Pi.add_apply, ha2, Pi.add_apply, hx2, h2_eq, h2xd, Pi.smul_apply, smul_eq_mul,
        hxd', hd]
      simp only [Pi.zero_apply, mul_zero, add_zero] at hd2 ⊢
      linarith
    have hD₀_sq_bound : ∀ s : ℕ, ∫ ω, (D₀ s ω) ^ 2 ∂μ ≤ V * μ.real E₀ := fun s ↦ by
      have heq_ind : (fun ω ↦ (D₀ s ω) ^ 2) =
          E₀.indicator (fun ω ↦ (stepNoise M ψ (ν - 1 + s) ω) ^ 2) := by
        ext ω; by_cases hω : ω ∈ E₀ <;> simp [D₀, hω]
      rw [heq_ind, integral_indicator hE₀_amb]
      have hE₀_s : MeasurableSet[ψ.infoFiltration (ν - 1 + s)] E₀ :=
        ψ.infoFiltration.mono (by omega) _ hE₀_meas
      have hind_s : ProbabilityTheory.Indep (ψ.infoFiltration (ν - 1 + s))
          (MeasurableSpace.comap (fun ω : ExpSample m 𝓧 ↦ ω (ν - 1 + s)) inferInstance) μ := by
        dsimp [μ]; rw [changeLaw_def]
        let _ : ∀ j, IsProbabilityMeasure (preStepMeasure (if j + 1 < ν then M.F else M.Gbar)) :=
          fun j ↦ by split_ifs <;> infer_instance
        exact indep_coord_infoFiltration
          (fun j ↦ preStepMeasure (if j + 1 < ν then M.F else M.Gbar)) ψ (ν - 1 + s)
      have hpt_le : ∀ ω, (stepNoise M ψ (ν - 1 + s) ω) ^ 2 ≤
          ∑ i : Fin m,
            (MeasureTheory.llr (M.Gbar i) (M.F i) (ω (ν - 1 + s) i) - M.klReal i) ^ 2 := by
        intro ω
        cases hact : ψ.act (ν - 1 + s) ω with
        | none =>
          simp only [stepNoise, stepLLR, stepDrift, hact, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
            not_false_eq_true, zero_pow]
          exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _
        | some j =>
          simp only [stepNoise, stepLLR, stepDrift, hact]
          exact Finset.single_le_sum
            (f := fun i : Fin m ↦
              (MeasureTheory.llr (M.Gbar i) (M.F i) (ω (ν - 1 + s) i) - M.klReal i) ^ 2)
            (fun i _ ↦ sq_nonneg _) (Finset.mem_univ j)
      have hi_pair := fun i : Fin m ↦
        integrable_coord_llr_sub_kl_sq M hν1 (Nat.le_add_right (ν - 1) s) i
      have h_indep_i : ∀ i : Fin m,
          ∫ ω in E₀,
            (MeasureTheory.llr (M.Gbar i) (M.F i) (ω (ν - 1 + s) i) - M.klReal i) ^ 2 ∂μ ≤
            (2 * (∫ x, (MeasureTheory.llr (M.Gbar i) (M.F i) x) ^ 2 ∂(M.Gbar i) +
              (M.klReal i) ^ 2)) * μ.real E₀ := fun i ↦ by
        let Y_i : ExpSample m 𝓧 → ℝ := fun ω ↦
          (MeasureTheory.llr (M.Gbar i) (M.F i) (ω (ν - 1 + s) i) - M.klReal i) ^ 2
        have hY_meas : Measurable[MeasurableSpace.comap
            (fun ω : ExpSample m 𝓧 ↦ ω (ν - 1 + s)) inferInstance] Y_i :=
          ((((MeasureTheory.measurable_llr (M.Gbar i) (M.F i)).comp
            (measurable_pi_apply i)).sub measurable_const).pow_const 2).comp (comap_measurable _)
        have hcond_Y := MeasureTheory.condExp_indep_eq
          (measurable_pi_apply (ν - 1 + s)).comap_le (ψ.infoFiltration.le (ν - 1 + s))
          hY_meas.stronglyMeasurable hind_s.symm
        have h_set_eq : ∫ ω in E₀, Y_i ω ∂μ = μ.real E₀ * ∫ ω, Y_i ω ∂μ := by
          rw [← MeasureTheory.setIntegral_condExp
            (ψ.infoFiltration.le (ν - 1 + s)) (hi_pair i).1 hE₀_s,
            setIntegral_congr_ae hE₀_amb (hcond_Y.mono fun _ h _ ↦ h),
            setIntegral_const, smul_eq_mul]
        rw [h_set_eq, mul_comm]
        exact mul_le_mul_of_nonneg_right (hi_pair i).2 ENNReal.toReal_nonneg
      calc ∫ ω in E₀, (stepNoise M ψ (ν - 1 + s) ω) ^ 2 ∂μ
          ≤ ∫ ω in E₀, ∑ i : Fin m,
              (MeasureTheory.llr (M.Gbar i) (M.F i) (ω (ν - 1 + s) i) - M.klReal i) ^ 2 ∂μ :=
            setIntegral_mono_on
              (integrable_stepNoise_sq M ψ hν1 (Nat.le_add_right (ν - 1) s)).integrableOn
              (MeasureTheory.integrable_finsetSum _ fun i _ ↦ (hi_pair i).1.integrableOn)
              hE₀_amb fun ω _ ↦ hpt_le ω
        _ = ∑ i : Fin m, ∫ ω in E₀,
              (MeasureTheory.llr (M.Gbar i) (M.F i) (ω (ν - 1 + s) i) - M.klReal i) ^ 2 ∂μ :=
            integral_finsetSum _ fun i _ ↦ (hi_pair i).1.integrableOn
        _ ≤ ∑ i : Fin m,
              (2 * (∫ x, (MeasureTheory.llr (M.Gbar i) (M.F i) x) ^ 2 ∂(M.Gbar i) +
                (M.klReal i) ^ 2)) * μ.real E₀ :=
            Finset.sum_le_sum fun i _ ↦ h_indep_i i
        _ = V * μ.real E₀ := by
            dsimp only [V]; rw [← Finset.sum_mul, ← Finset.mul_sum, mul_assoc]
    have hM₀_sq_bound : ∀ t : ℕ, ∫ ω, (M₀ t ω) ^ 2 ∂μ ≤ (t : ℝ) * (V * μ.real E₀) := by
      intro t
      induction t with
      | zero => simp [M₀]
      | succ t ih =>
        let X := M₀ t
        let D := D₀ t
        have hX2_int : Integrable (fun ω ↦ (X ω) ^ 2) μ := hM₀_sq_sub.integrable t
        have hD2_int : Integrable (fun ω ↦ (D ω) ^ 2) μ := hD₀_sq_int t
        have hsucc_sq : Integrable (fun ω ↦ (X ω + D ω) ^ 2) μ := by
          simpa [X, D, M₀, Finset.sum_range_succ] using hM₀_sq_sub.integrable (t + 1)
        have hXD2 : Integrable (fun ω ↦ 2 * (X ω * D ω)) μ := by
          have heq : (fun ω ↦ 2 * (X ω * D ω)) =
              fun ω ↦ (X ω + D ω) ^ 2 - (X ω) ^ 2 - (D ω) ^ 2 := by ext ω; ring
          rw [heq]; exact (hsucc_sq.sub hX2_int).sub hD2_int
        have hXD : Integrable (fun ω ↦ X ω * D ω) μ := by
          simpa [mul_assoc] using hXD2.const_mul (1 / 2 : ℝ)
        have hint_XD_zero : ∫ ω, X ω * D ω ∂μ = 0 := by
          rw [← integral_condExp (ℱ.le t)]
          refine integral_eq_zero_of_ae ?_
          filter_upwards [MeasureTheory.condExp_mul_of_stronglyMeasurable_left
            (hM₀_mart.stronglyAdapted t) hXD (hD₀_int t), hD₀_cond t] with ω h1 h2
          simp only [Pi.zero_apply] at h2
          have h1' : μ[fun ω' ↦ X ω' * D ω' | ℱ t] ω = X ω * μ[D | ℱ t] ω := h1
          have h2' : μ[D | ℱ t] ω = 0 := h2
          rw [h1', h2', mul_zero]; rfl
        have hsucc_expand : (fun ω ↦ (M₀ (t + 1) ω) ^ 2) =
            (fun ω ↦ ((X ω) ^ 2 + 2 * (X ω * D ω)) + (D ω) ^ 2) := by
          ext ω; simp [X, D, M₀, Finset.sum_range_succ]; ring
        have hX2_XD2 : Integrable (fun ω ↦ (X ω) ^ 2 + 2 * (X ω * D ω)) μ := hX2_int.add hXD2
        rw [hsucc_expand, integral_add hX2_XD2 hD2_int, integral_add hX2_int hXD2,
          integral_const_mul, hint_XD_zero, mul_zero, add_zero]
        calc ∫ ω, (X ω) ^ 2 ∂μ + ∫ ω, (D ω) ^ 2 ∂μ
            ≤ (t : ℝ) * (V * μ.real E₀) + V * μ.real E₀ := add_le_add ih (hD₀_sq_bound t)
          _ = ((t + 1 : ℕ) : ℝ) * (V * μ.real E₀) := by push_cast; ring
    let b : ℝ := c - (K : ℝ) * Imax
    have hb_pos : 0 < b := sub_pos.mpr hK_Imax_lt
    have hsub_ev : E₀ ∩ {ω | ∃ t ≤ K, c < cumLLR M ψ ν t ω} ⊆
        {ω | b ^ 2 ≤
          (Finset.range (K + 1)).sup' Finset.nonempty_range_add_one (fun t ↦ (M₀ t ω) ^ 2)} := by
      rintro ω ⟨hE₀ω, t, htK, htc⟩
      have hM₀_eq : M₀ t ω =
          cumLLR M ψ ν t ω - ∑ s ∈ Finset.range t, stepDrift M ψ (ν - 1 + s) ω := by
        simp [M₀, D₀, Set.indicator_of_mem hE₀ω, cumLLR, stepNoise, Finset.sum_sub_distrib]
      have hdrift_le : ∑ s ∈ Finset.range t, stepDrift M ψ (ν - 1 + s) ω ≤ (K : ℝ) * Imax := by
        calc ∑ s ∈ Finset.range t, stepDrift M ψ (ν - 1 + s) ω
            ≤ ∑ _ ∈ Finset.range t, Imax := by
              refine Finset.sum_le_sum fun s _ ↦ ?_
              cases hact : ψ.act (ν - 1 + s) ω with
              | none => simp only [stepDrift, hact]; exact hI_pos.le
              | some i =>
                simp only [stepDrift, hact]
                exact M.klReal_mono (Fin.le_def.mpr (by dsimp; have := i.isLt; omega))
          _ = (t : ℝ) * Imax := by simp
          _ ≤ (K : ℝ) * Imax := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr htK) hI_pos.le
      have hnoise_gt : b < M₀ t ω := by rw [hM₀_eq]; linarith
      exact (by nlinarith : b ^ 2 ≤ (M₀ t ω) ^ 2).trans
        (Finset.le_sup' (fun k ↦ (M₀ k ω) ^ 2) (Finset.mem_range.mpr (Nat.lt_succ_of_le htK)))
    let ε₀ : ℝ≥0 := ⟨b ^ 2, sq_nonneg b⟩
    have hε₀_pos : (0 : ℝ≥0) < ε₀ := sq_pos_of_pos hb_pos
    have hV_nonneg : 0 ≤ V := by
      dsimp only [V]
      exact mul_nonneg (by norm_num)
        (Finset.sum_nonneg fun i _ ↦
          add_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (sq_nonneg _))
    have h_lhs_le : (ε₀ : ℝ≥0∞) * μ (E₀ ∩ {ω | ∃ t ≤ K, c < cumLLR M ψ ν t ω}) ≤
        ENNReal.ofReal ((K : ℝ) * V) * μ E₀ := by
      let S : ExpSample m 𝓧 → ℝ := fun ω ↦
        (Finset.range (K + 1)).sup' Finset.nonempty_range_add_one fun k ↦ (M₀ k ω) ^ 2
      have hmax_ineq : (ε₀ : ℝ≥0∞) * μ {ω | (ε₀ : ℝ) ≤ S ω} ≤
          ENNReal.ofReal (∫ ω in {ω | (ε₀ : ℝ) ≤ S ω}, (M₀ K ω) ^ 2 ∂μ) :=
        MeasureTheory.maximal_ineq hM₀_sq_sub (fun _ _ ↦ sq_nonneg _) (ε := ε₀) K
      calc (ε₀ : ℝ≥0∞) * μ (E₀ ∩ {ω | ∃ t ≤ K, c < cumLLR M ψ ν t ω})
          ≤ (ε₀ : ℝ≥0∞) * μ {ω | (ε₀ : ℝ) ≤ S ω} := mul_le_mul_right (measure_mono hsub_ev) _
        _ ≤ ENNReal.ofReal (∫ ω in {ω | (ε₀ : ℝ) ≤ S ω}, (M₀ K ω) ^ 2 ∂μ) := hmax_ineq
        _ ≤ ENNReal.ofReal (∫ ω, (M₀ K ω) ^ 2 ∂μ) := ENNReal.ofReal_le_ofReal
            (setIntegral_le_integral (hM₀_sq_sub.integrable K)
              (Eventually.of_forall fun _ ↦ sq_nonneg _))
        _ ≤ ENNReal.ofReal ((K : ℝ) * (V * μ.real E₀)) := ENNReal.ofReal_le_ofReal (hM₀_sq_bound K)
        _ = ENNReal.ofReal ((K : ℝ) * V) * μ E₀ := by
            rw [← mul_assoc, ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg K) hV_nonneg),
              measureReal_def, ENNReal.ofReal_toReal hE₀_ne_top]
    have hdiv_le : μ (E₀ ∩ {ω | ∃ t ≤ K, c < cumLLR M ψ ν t ω}) ≤
        ENNReal.ofReal ((K : ℝ) * V / b ^ 2) * μ E₀ := by
      have hmul : μ (E₀ ∩ {ω | ∃ t ≤ K, c < cumLLR M ψ ν t ω}) ≤
          (ε₀ : ℝ≥0∞)⁻¹ * (ENNReal.ofReal ((K : ℝ) * V) * μ E₀) := by
        simpa [← mul_assoc,
          ENNReal.inv_mul_cancel (ENNReal.coe_ne_zero.mpr hε₀_pos.ne') ENNReal.coe_ne_top]
          using mul_le_mul_right h_lhs_le (ε₀ : ℝ≥0∞)⁻¹
      have hcoef : (ε₀ : ℝ≥0∞)⁻¹ * ENNReal.ofReal ((K : ℝ) * V) =
          ENNReal.ofReal ((K : ℝ) * V / b ^ 2) := by
        rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_inv_of_pos (by exact_mod_cast hε₀_pos),
          ← ENNReal.ofReal_mul (inv_nonneg.mpr ε₀.coe_nonneg)]
        congr 1; change (b ^ 2)⁻¹ * ((K : ℝ) * V) = (K : ℝ) * V / b ^ 2; ring
      exact hmul.trans_eq (by rw [← mul_assoc, hcoef])
    have hmart_le : (K : ℝ) * V / b ^ 2 ≤ ε / 8 := by
      dsimp only [K, V, b, c, Imax]; exact hmart_bound.le
    exact hdiv_le.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hmart_le) (μ E₀))
  let E_good : Set (ExpSample m 𝓧) :=
    E₀ ∩ {ω | ((ν + K : ℕ) : WithTop ℕ) ≤ ψ.stopTime ω}
  have hE₀_cov : E₀ ⊆
      (falseAlarmWindow ψ K ν ∩ {ω | ∀ t ≤ K, cumLLR M ψ ν t ω ≤ c}) ∪
        (E₀ ∩ {ω | ∃ t ≤ K, c < cumLLR M ψ ν t ω}) ∪ E_good := by
    intro ω hE₀ω
    by_cases hgood : ((ν + K : ℕ) : WithTop ℕ) ≤ ψ.stopTime ω
    · exact Or.inr ⟨hE₀ω, hgood⟩
    · push Not at hgood
      by_cases hllr : ∀ t ≤ K, cumLLR M ψ ν t ω ≤ c
      · exact Or.inl (Or.inl ⟨⟨hE₀ω, hgood⟩, hllr⟩)
      · push Not at hllr; exact Or.inl (Or.inr ⟨hE₀ω, hllr⟩)
  have h_sum_le : changeLaw M.F M.Gbar ν E₀ ≤
      ENNReal.ofReal (ε / 4) * changeLaw M.F M.Gbar ν E₀ +
        changeLaw M.F M.Gbar ν E_good := by
    have h_two : ENNReal.ofReal (ε / 8) + ENNReal.ofReal (ε / 8) = ENNReal.ofReal (ε / 4) := by
      rw [← ENNReal.ofReal_add (by linarith) (by linarith)]; congr 1; ring
    calc changeLaw M.F M.Gbar ν E₀
        ≤ changeLaw M.F M.Gbar ν
            ((falseAlarmWindow ψ K ν ∩ {ω | ∀ t ≤ K, cumLLR M ψ ν t ω ≤ c}) ∪
              (E₀ ∩ {ω | ∃ t ≤ K, c < cumLLR M ψ ν t ω}) ∪ E_good) := measure_mono hE₀_cov
      _ ≤ changeLaw M.F M.Gbar ν
            (falseAlarmWindow ψ K ν ∩ {ω | ∀ t ≤ K, cumLLR M ψ ν t ω ≤ c}) +
            changeLaw M.F M.Gbar ν (E₀ ∩ {ω | ∃ t ≤ K, c < cumLLR M ψ ν t ω}) +
            changeLaw M.F M.Gbar ν E_good :=
          (measure_union_le _ _).trans (add_le_add_left (measure_union_le _ _) _)
      _ ≤ (ENNReal.ofReal (ε / 8) + ENNReal.ofReal (ε / 8)) * changeLaw M.F M.Gbar ν E₀ +
            changeLaw M.F M.Gbar ν E_good := by
          rw [add_mul]; exact add_le_add_left (add_le_add h_win_bound h_mart_indep) _
      _ = ENNReal.ofReal (ε / 4) * changeLaw M.F M.Gbar ν E₀ +
            changeLaw M.F M.Gbar ν E_good := by rw [h_two]
  have hE_good_ge : ENNReal.ofReal (1 - ε / 4) * changeLaw M.F M.Gbar ν E₀ ≤
      changeLaw M.F M.Gbar ν E_good := by
    have h_split : changeLaw M.F M.Gbar ν E₀ =
        ENNReal.ofReal (ε / 4) * changeLaw M.F M.Gbar ν E₀ +
          ENNReal.ofReal (1 - ε / 4) * changeLaw M.F M.Gbar ν E₀ := by
      rw [← add_mul, ← ENNReal.ofReal_add (by linarith) (by linarith),
        show ε / 4 + (1 - ε / 4) = 1 by ring, ENNReal.ofReal_one, one_mul]
    conv_lhs at h_sum_le => rw [h_split]
    exact (ENNReal.add_le_add_iff_left
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hE₀_ne_top)).mp h_sum_le
  have hdelay_ge : ∀ ω ∈ E_good, (K : ℝ≥0∞) ≤ delayAt ψ ν ω := by
    rintro ω ⟨_, hge⟩
    rw [delayAt_apply]
    rcases eq_or_ne (ψ.stopTime ω) ⊤ with hτ | hτ
    · have hsub : (ψ.stopTime ω - ((ν - 1 : ℕ) : WithTop ℕ) : ℕ∞) = (⊤ : ℕ∞) := by
        change (ψ.stopTime ω : WithTop ℕ) - ((ν - 1 : ℕ) : WithTop ℕ) = (⊤ : WithTop ℕ)
        rw [hτ]; exact WithTop.top_sub_coe
      rw [hsub, ENat.toENNReal_top]; exact le_top
    · obtain ⟨n, hn_eq⟩ :=
        WithTop.ne_top_iff_exists.mp (show (ψ.stopTime ω : WithTop ℕ) ≠ ⊤ from hτ)
      have hn : ν + K ≤ n := WithTop.coe_le_coe.mp (hn_eq ▸ hge)
      have hsub : ψ.stopTime ω - ((ν - 1 : ℕ) : WithTop ℕ) = WithTop.some (n - (ν - 1)) := by
        rw [← hn_eq, ← ENat.some_eq_natCast]; exact (WithTop.coe_sub).symm
      rw [hsub]
      exact (ENat.toENNReal_coe (n - (ν - 1))).le.trans' (Nat.cast_le.mpr (by omega))
  have hE_good_meas : MeasurableSet E_good :=
    hE₀_amb.inter (measurableSet_Ici.preimage ψ.isStoppingTime.measurable')
  have hess_ge : ENNReal.ofReal ((1 - ε / 4) * (K : ℝ)) ≤
      essSupCondLIntegral (changeLaw M.F M.Gbar ν) (ψ.infoFiltration (ν - 1)) (delayAt ψ ν) := by
    refine le_essSupCondLIntegral_of_setLIntegral hE₀_meas hE₀_pos.ne' hE₀_ne_top ?_
    rw [ENNReal.ofReal_mul (by linarith), ENNReal.ofReal_natCast, mul_comm (ENNReal.ofReal _),
      mul_assoc]
    calc (K : ℝ≥0∞) * (ENNReal.ofReal (1 - ε / 4) * changeLaw M.F M.Gbar ν E₀)
        ≤ (K : ℝ≥0∞) * changeLaw M.F M.Gbar ν E_good := mul_le_mul_right hE_good_ge _
      _ = ∫⁻ _ in E_good, (K : ℝ≥0∞) ∂(changeLaw M.F M.Gbar ν) := (setLIntegral_const E_good _).symm
      _ ≤ ∫⁻ ω in E_good, delayAt ψ ν ω ∂(changeLaw M.F M.Gbar ν) :=
          setLIntegral_mono' hE_good_meas hdelay_ge
      _ ≤ ∫⁻ ω in E₀, delayAt ψ ν ω ∂(changeLaw M.F M.Gbar ν) := lintegral_mono_set fun _ h ↦ h.1
  exact (ENNReal.ofReal_le_ofReal h_lower_bound).trans (hess_ge.trans (le_wadd M.F M.Gbar ψ hν1))

/-- **Universal Minimax Lower Bound (ARLFA-valid form)**: for every `ε > 0` and sufficiently
large `γ`, any policy `ψ` with `ARLFA(ψ) ≥ γ` satisfies
`sup_{G ∈ 𝒢} WADD_G(ψ) ≥ (1 - ε) * log γ / D(Gbar_{m-1} ‖ F_{m-1})`. -/
theorem thm_lower_bound_of_arlfa_ge {m : ℕ} {𝓧 : Fin m → Type*} [∀ i, MeasurableSpace (𝓧 i)]
    (M : RobustQCDModel m 𝓧) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ γ : ℝ in Filter.atTop, ∀ ψ : Policy m 𝓧, ENNReal.ofReal γ ≤ arlfa M.F ψ →
      ENNReal.ofReal ((1 - ε) * Real.log γ / M.klReal ⟨m - 1, by have := M.hm; omega⟩) ≤
        ⨆ G ∈ Set.pi Set.univ M.𝒢, wadd M.F G ψ := by
  filter_upwards [le_wadd_lfl_of_arlfa_ge M hε] with γ hγ ψ harl
  exact (hγ ψ harl).trans (M.wadd_lfl_le_iSup ψ)

/-- **Universal Minimax Lower Bound**: for every `ε > 0` and sufficiently large `γ`, any
admissible policy `ψ` (`IsAdmissible M.F γ β ψ`) satisfies
`sup_{G ∈ 𝒢} WADD_G(ψ) ≥ (1 - ε) * log γ / D(Gbar_{m-1} ‖ F_{m-1})`. -/
theorem thm_lower_bound {m : ℕ} {𝓧 : Fin m → Type*} [∀ i, MeasurableSpace (𝓧 i)]
    (M : RobustQCDModel m 𝓧) (β : Fin m → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ γ : ℝ in Filter.atTop, ∀ ψ : Policy m 𝓧, IsAdmissible M.F (ENNReal.ofReal γ) β ψ →
      ENNReal.ofReal ((1 - ε) * Real.log γ / M.klReal ⟨m - 1, by have := M.hm; omega⟩) ≤
        ⨆ G ∈ Set.pi Set.univ M.𝒢, wadd M.F G ψ := by
  filter_upwards [thm_lower_bound_of_arlfa_ge M hε] with γ hγ ψ hadm
  exact hγ ψ ((isAdmissible_iff _ _ _ _).mp hadm).1
end Papers.arxiv_2610_16055
