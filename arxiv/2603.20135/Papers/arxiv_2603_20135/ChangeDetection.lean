module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chia-Yu Hsu, Shubhanshu Shekhar,
   "Classifier-Based Nonparametric Sequential Hypothesis Testing", arXiv:2603.20135 (v1),
   https://arxiv.org/abs/2603.20135v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_20135.LordenOptimality
public import Papers.arxiv_2603_20135.SequentialTest

import PaperLib.Probability.CoveringHittingTimes.MeanHitting
import PaperLib.Statistics.CoinBetting.MixtureMartingale
import PaperLib.Statistics.Sequential.ConfidenceSequence
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Martingale.OptionalStopping
import TauCeti.Probability.Independence.InfinitePi

/-!
# Sequential Change-Point Detection Guarantees and Tight Lorden Rate
Shiryaev–Roberts average run length (ARL) control (`≥ 1 / α`) for maximum e-detectors, null
e-process properties of restarted local and global candidate wealth processes, worst-case
conditional post-change detection delay bounds for the classifier-based sequential change-point
detection (SCD) rule, and matching upper and lower Lorden scaling rates on `lordenOptimalityTuple`
under standard Lean axioms from Section 4.2 (Theorem 4.2 and Proposition 4.3) and Appendix G of
Chia-Yu Hsu and Shubhanshu Shekhar, *Classifier-Based Nonparametric Sequential Hypothesis Testing*
(`arXiv:2603.20135v1`).
## Main declarations
* Stream shifts & restarted stopping rule: `shiftStream`, `measurable_shiftStream`,
  `candidateLocalStoppingTime`.
* Shiryaev–Roberts ARL & null candidate e-processes:
  `lintegral_wealthStoppingTime_scdEDetector_ge_one_div`,
  `isTestSupermartingale_candidateLocalWealthProcess`, `isEProcess_candidateLocalWealthProcess`,
  `isTestSupermartingale_candidateGlobalWealthProcess`, `isEProcess_candidateGlobalWealthProcess`,
  `arl_scdLocalStoppingTime_ge`, `arl_scdGlobalStoppingTime_ge`.
* Post-change delay, independence & main guarantees:
  `scdLocalStoppingTime_le_add_candidateLocalStoppingTime`,
  `postChangeDelay_scdLocalStoppingTime_le`, `map_shiftStream_changePointMeasure`,
  `indep_onlineFiltration_shiftStream`, `essSup_condPostChangeDelay_scdLocalStoppingTime_le`,
  `lordenDetectionDelay_scdLocalStoppingTime_le`,
  `exists_lordenDetectionDelay_scdLocalStoppingTime_le`, `theorem_4_2_scd_guarantees`,
  `lordenOptimalityTuple_scdLocalStoppingTime_tight_rate`.

## Source correspondence

* Section 4.2, Theorem 4.2, Proposition 4.3, and Appendix G:
  `lintegral_wealthStoppingTime_scdEDetector_ge_one_div`,
  `arl_scdLocalStoppingTime_ge`, `arl_scdGlobalStoppingTime_ge`,
  `essSup_condPostChangeDelay_scdLocalStoppingTime_le`,
  `lordenDetectionDelay_scdLocalStoppingTime_le`, `theorem_4_2_scd_guarantees`,
  `lordenOptimalityTuple_scdLocalStoppingTime_tight_rate`.

## Formalization Notes

* In Section 4.2 (`arXiv:2603.20135v1`), the display for $W_n^{(k)}$ uses the full-stream plug-in
  estimator $\hat{j}_t$ (`scdGlobalStoppingTime`, which satisfies ARL $\ge 1/\alpha$ here via
  `arl_scdGlobalStoppingTime_ge` but has infinite Lorden detection delay as shown in
  `Papers/arxiv_2603_20135/ErrataAndWitnesses.lean`), whereas the prose on line 452 and Appendix G
  restart the candidate estimator at step $k$ (`scdLocalStoppingTime`, which satisfies both ARL
  $\ge 1/\alpha$ and the uniform Lorden detection delay bound of Theorem 4.2).
-/

@[expose] public section

namespace Papers.arxiv_2603_20135

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

/-! ### Part 1: Post-change stream shift and restarted candidate stopping time -/

section StreamShift
/-- Suffix stream `(X_k, X_{k+1}, \dots)` obtained by dropping the first `k` observations. -/
def shiftStream {𝒳 : Type*} (k : ℕ) (X : ℕ → 𝒳) : ℕ → 𝒳 := fun s ↦ X (k + s)
theorem shiftStream_def {𝒳 : Type*} (k : ℕ) (X : ℕ → 𝒳) : shiftStream k X = fun s ↦ X (k + s) := rfl
@[simp, grind =] theorem shiftStream_apply {𝒳 : Type*} (k : ℕ) (X : ℕ → 𝒳) (s : ℕ) :
    shiftStream k X s = X (k + s) := rfl
@[simp, grind =] theorem shiftStream_zero {𝒳 : Type*} (X : ℕ → 𝒳) : shiftStream 0 X = X := by
  ext s; simp
/-- `shiftStream k` is measurable with respect to the product $\sigma$-algebra on `ℕ → 𝒳`. -/
theorem measurable_shiftStream {𝒳 : Type*} [MeasurableSpace 𝒳] (k : ℕ) :
    Measurable (shiftStream (𝒳 := 𝒳) k) := Measurable.of_eval fun s ↦ measurable_pi_apply (k + s)
/-- Run length $\tau^{(k)}$ of the restarted candidate sequential test initialized at step `k`. -/
noncomputable def candidateLocalStoppingTime {𝒳 : Type*} {L : ℕ} (g : 𝒳 → Fin (L + 1)) (k : ℕ)
    (α : ℝ) (X : ℕ → 𝒳) : WithTop ℕ := classifierStoppingTime g α (shiftStream k X)
theorem candidateLocalStoppingTime_def {𝒳 : Type*} {L : ℕ} (g : 𝒳 → Fin (L + 1)) (k : ℕ) (α : ℝ)
    (X : ℕ → 𝒳) :
    candidateLocalStoppingTime g k α X = classifierStoppingTime g α (shiftStream k X) := rfl
@[simp, grind =] theorem candidateLocalStoppingTime_zero {𝒳 : Type*} {L : ℕ} (g : 𝒳 → Fin (L + 1))
    (α : ℝ) (X : ℕ → 𝒳) : candidateLocalStoppingTime g 0 α X = classifierStoppingTime g α X := by
  simp [candidateLocalStoppingTime_def]
end StreamShift

/-! ### Part 2: Shiryaev–Roberts ARL control and null candidate e-processes -/

section ShiryaevRobertsARL
/-- **General Shiryaev–Roberts ARL lower bound**: if each active candidate process `Wcand k` is
nonnegative, strongly adapted, initialized at `Wcand k k = 1`, integrable for `k ≤ n`, and
satisfies the one-step supermartingale inequality for `k ≤ n`, then the `1 / α`-crossing time of
`scdEDetector Wcand` has expectation at least `1 / α`. -/
theorem lintegral_wealthStoppingTime_scdEDetector_ge_one_div {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {Wcand : ℕ → ℕ → Ω → ℝ}
    (hadp : ∀ k, StronglyAdapted ℱ (Wcand k)) (hnn : ∀ k n ω, 0 ≤ Wcand k n ω)
    (hdiag : ∀ k ω, Wcand k k ω = 1) (hint : ∀ k n, k ≤ n → Integrable (Wcand k n) μ)
    (hstep : ∀ k n, k ≤ n → μ[Wcand k (n + 1) | ℱ n] ≤ᵐ[μ] Wcand k n) (α : ℝ) :
    ENNReal.ofReal (1 / α) ≤
      ∫⁻ ω, ENat.toENNReal (wealthStoppingTime (scdEDetector Wcand) α ω) ∂μ := by
  let τ : Ω → WithTop ℕ := wealthStoppingTime (scdEDetector Wcand) α
  have hτ : IsStoppingTime ℱ τ := isStoppingTime_wealthStoppingTime (stronglyAdapted_scdEDetector
    hadp) α
  by_cases htop : ∫⁻ ω, ENat.toENNReal (τ ω) ∂μ = ⊤
  · rw [htop]; exact le_top
  let SR : ℕ → Ω → ℝ := fun n ω ↦ ∑ k ∈ Finset.range n, Wcand k n ω
  let M : ℕ → Ω → ℝ := fun n ω ↦ SR n ω - (n : ℝ)
  have hadp_SR : StronglyAdapted ℱ SR := fun n ↦
    Finset.stronglyMeasurable_fun_sum (Finset.range n) fun k _ ↦ hadp k n
  have hint_SR (n : ℕ) : Integrable (SR n) μ :=
    integrable_finsetSum (Finset.range n) fun k hk ↦ hint k n (Finset.mem_range.mp hk).le
  have hM : Supermartingale M ℱ μ := by
    refine supermartingale_nat (fun n ↦ (hadp_SR n).sub stronglyMeasurable_const)
      (fun n ↦ (hint_SR n).sub (integrable_const (n : ℝ))) fun n ↦ ?_
    let S₁ : Ω → ℝ := ∑ k ∈ Finset.range n, Wcand k (n + 1)
    have hint_S₁ : Integrable S₁ μ := by
      rw [show S₁ = fun ω ↦ ∑ k ∈ Finset.range n, Wcand k (n + 1) ω by ext; simp [S₁]]
      exact integrable_finsetSum (Finset.range n) fun k hk ↦
        hint k (n + 1) ((Finset.mem_range.mp hk).le.trans (Nat.le_succ n))
    have hint_last : Integrable (Wcand n (n + 1)) μ := hint n (n + 1) (Nat.le_succ n)
    rw [show M (n + 1) = (S₁ + Wcand n (n + 1)) - fun _ ↦ ((n + 1 : ℕ) : ℝ) by
      ext ω; simp [M, SR, S₁, Finset.sum_range_succ]]
    have hce_sum : μ[S₁ | ℱ n] ≤ᵐ[μ] SR n := by
      refine (condExp_finsetSum (fun k hk ↦ hint k (n + 1)
        ((Finset.mem_range.mp hk).le.trans (Nat.le_succ n))) (ℱ n)).le.trans ?_
      filter_upwards [(Finset.range n).eventually_all.mpr fun k hk ↦
        hstep k n (Finset.mem_range.mp hk).le] with ω hω
      simpa only [Finset.sum_apply, SR] using Finset.sum_le_sum hω
    filter_upwards [condExp_sub (hint_S₁.add hint_last) (integrable_const ((n + 1 : ℕ) : ℝ)) (ℱ n),
      condExp_add hint_S₁ hint_last (ℱ n), hce_sum, hstep n n le_rfl] with ω h1 h2 h3 h4
    rw [h1, Pi.sub_apply, h2, Pi.add_apply, condExp_const (ℱ.le n), hdiag n ω] at *
    dsimp [M] at *; push_cast; linarith
  let τN (N : ℕ) : Ω → WithTop ℕ := fun ω ↦ min (τ ω) (N : WithTop ℕ)
  let A (N : ℕ) : Set Ω := {ω | τ ω ≤ (N : WithTop ℕ)}
  have hbound (N : ℕ) : (1 / α) * μ.real (A N) ≤ (∫⁻ ω, ENat.toENNReal (τ ω) ∂μ).toReal := by
    have hτN : IsStoppingTime ℱ (τN N) := hτ.min_const N
    have hbdd : ∀ ω, τN N ω ≤ N := fun _ ↦ min_le_right _ _
    have host : 0 ≤ ∫ ω, stoppedValue (-M) (τN N) ω ∂μ :=
      (by simp [stoppedValue, M, SR] :
        0 = ∫ ω, stoppedValue (-M) (fun _ : Ω ↦ WithTop.some 0) ω ∂μ).trans_le
        (hM.neg.expected_stoppedValue_mono (isStoppingTime_const ℱ (0 : ℕ)) hτN
          (fun _ ↦ bot_le) hbdd)
    obtain ⟨hcast_int, hcast_eq⟩ := hτN.integral_untopA_eq_toReal_lintegral_of_le (P := μ) hbdd
    have hSR_int : Integrable (stoppedValue SR (τN N)) μ :=
      integrable_stoppedValue ℕ hτN hint_SR hbdd
    rw [show stoppedValue (-M) (τN N) = fun ω ↦ ((τN N ω).untopA : ℝ) - stoppedValue SR (τN N) ω by
      ext ω; simp [stoppedValue, M], integral_sub hcast_int hSR_int, hcast_eq] at host
    have hSR_le : ∫ ω, stoppedValue SR (τN N) ω ∂μ ≤ (∫⁻ ω, ENat.toENNReal (τ ω) ∂μ).toReal :=
      (sub_nonneg.mp host).trans (ENNReal.toReal_mono htop
        (lintegral_mono fun ω ↦ ENat.toENNReal_mono (min_le_left _ _)))
    have hA_meas : MeasurableSet (A N) := ℱ.le N _ (hτ.measurableSet_le N)
    have hind_le (ω : Ω) : (A N).indicator (fun _ ↦ 1 / α) ω ≤ stoppedValue SR (τN N) ω := by
      by_cases hω : ω ∈ A N
      · simp only [hω, Set.indicator_of_mem]
        lift τ ω to ℕ using ne_top_of_le_ne_top WithTop.coe_ne_top hω with m hm
        obtain ⟨_, hw⟩ := wealth_ge_of_wealthStoppingTime_eq_coe hm.symm
        have hmin : τN N ω = WithTop.some m := (min_eq_left hω).trans hm.symm
        change 1 / α ≤ SR (τN N ω).untopA ω
        rw [hmin]; exact hw.trans (scdEDetector_le_sum Wcand fun k _ ↦ hnn k m ω)
      · simp only [hω, Set.indicator_of_notMem, not_false_eq_true]
        exact Finset.sum_nonneg fun k _ ↦ hnn k _ ω
    refine (le_of_eq ?_).trans ((integral_mono ((integrable_const (1 / α)).indicator hA_meas)
      hSR_int hind_le).trans hSR_le)
    rw [integral_indicator_const _ hA_meas, smul_eq_mul, mul_comm]
  have hA_mono : Monotone A := fun _ _ hmn _ hω ↦ hω.trans (WithTop.coe_le_coe.mpr hmn)
  have hUnion : (⋃ N : ℕ, A N) = {ω | τ ω ≠ ⊤} := by
    ext ω; simp only [Set.mem_iUnion, A, Set.mem_ofPred_eq]
    refine ⟨fun ⟨N, hN⟩ ↦ ne_top_of_le_ne_top WithTop.coe_ne_top hN, fun hne ↦ ?_⟩
    lift τ ω to ℕ using hne with m; exact ⟨m, le_rfl⟩
  have hprob1 : μ {ω | τ ω ≠ ⊤} = 1 :=
    (mem_ae_iff_prob_eq_one ((measurableSet_singleton (⊤ : WithTop ℕ)).compl.preimage
      hτ.measurable')).mp (hτ.ae_ne_top_of_lintegral_toENNReal_ne_top htop)
  have htend_A : Tendsto (fun N : ℕ ↦ μ.real (A N)) atTop (𝓝 1) := by
    simp_rw [measureReal_def]; rw [← ENNReal.toReal_one, ← hprob1, ← hUnion]
    exact (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp (tendsto_measure_iUnion_atTop hA_mono)
  have hle_real : 1 / α ≤ (∫⁻ ω, ENat.toENNReal (τ ω) ∂μ).toReal :=
    le_of_tendsto (by simpa only [mul_one] using htend_A.const_mul (1 / α))
      (Eventually.of_forall hbound)
  exact (ENNReal.ofReal_le_ofReal hle_real).trans_eq (ENNReal.ofReal_toReal htop)

section CandidateNullProcesses
variable {𝒳 : Type*} [MeasurableSpace 𝒳] {L : ℕ}

private lemma clampIccNegOneZero_mem (lam : ℝ) : max (-1 : ℝ) (min 0 lam) ∈ Set.Icc (-1 : ℝ) 0 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

private lemma isTestSupermartingale_maskedMixture (P : Fin (L + 1) → Measure 𝒳)
    [IsProbabilityMeasure (P 0)] {g : 𝒳 → Fin (L + 1)} (hg : Measurable g)
    (h0 : ∀ m, confusionProb P g 0 m ≤ confusionProb P g 0 0) (k : ℕ)
    (sel : ℕ → (ℕ → 𝒳) → Fin (L + 1)) (hsel : ∀ s, Measurable[classifierFiltration g hg s] (sel s))
    {ℱ : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → 𝒳))}
    (hℱ_ge : classifierFiltration g hg ≤ ℱ)
    (hind : ∀ s, Indep (ℱ s) (MeasurableSpace.comap (fun X : ℕ → 𝒳 ↦ X s) inferInstance)
      (onlineMeasure P 0)) :
    IsTestSupermartingale (fun n X ↦ ∫ lam in (-1 : ℝ)..0, ∏ s ∈ Finset.range n,
      (1 + lam * (if k ≤ s then (if g (X s) = 0 then (1 : ℝ) else 0) -
        (if g (X s) = sel s X then 1 else 0) else 0))) ℱ (onlineMeasure P 0) := by
  let μ := onlineMeasure P 0
  let pay (s : ℕ) (X : ℕ → 𝒳) : ℝ :=
    if k ≤ s then (if g (X s) = 0 then (1 : ℝ) else 0) - (if g (X s) = sel s X then 1 else 0)
    else 0
  have hpay_Icc (s : ℕ) (X : ℕ → 𝒳) : pay s X ∈ Set.Icc (-1 : ℝ) 1 := by
    simp only [pay, Set.mem_Icc]; split_ifs <;> constructor <;> norm_num
  have hpay_sm (s : ℕ) : StronglyMeasurable[classifierFiltration g hg (s + 1)] (pay s) := by
    by_cases hks : k ≤ s
    · simp only [pay, ite_eq_left_iff.mpr fun h ↦ (h hks).elim]
      have hg_m : Measurable[classifierFiltration g hg (s + 1)] (fun X : ℕ → 𝒳 ↦ g (X s)) :=
        measurable_prefixFiltration_succ (fun r (ω : ℕ → 𝒳) ↦ g (ω r))
          (fun r ↦ hg.comp (measurable_pi_apply r)) s
      have hsel_m := (hsel s).mono ((classifierFiltration g hg).mono (Nat.le_succ s)) le_rfl
      exact ((Measurable.ite (hg_m (measurableSet_singleton 0)) measurable_const
        measurable_const).sub ((Measurable.of_discrete (f := fun p : Fin (L + 1) × Fin (L + 1) ↦
          if p.1 = p.2 then (1 : ℝ) else 0)).comp (hg_m.prodMk hsel_m))).stronglyMeasurable
    · simp only [pay, ite_eq_right_iff.mpr fun h ↦ (hks h).elim]; exact stronglyMeasurable_const
  have hpay_ce (s : ℕ) : (0 : (ℕ → 𝒳) → ℝ) ≤ᵐ[μ] μ[pay s | ℱ s] := by
    by_cases hks : k ≤ s
    · let indC (m : Fin (L + 1)) (X : ℕ → 𝒳) : ℝ := if g (X s) = m then 1 else 0
      let indS (m : Fin (L + 1)) (X : ℕ → 𝒳) : ℝ := if sel s X = m then 1 else 0
      have hC_sm (m : Fin (L + 1)) :
          StronglyMeasurable[MeasurableSpace.comap (fun X : ℕ → 𝒳 ↦ X s) inferInstance] (indC m) :=
        (Measurable.ite (hg (measurableSet_singleton m)) measurable_const measurable_const)
          |>.stronglyMeasurable.comp_measurable (comap_measurable _)
      have hC_int (m : Fin (L + 1)) : Integrable (indC m) μ :=
        Integrable.of_bound ((hC_sm m).mono (measurable_pi_apply s).comap_le).aestronglyMeasurable 1
          (Eventually.of_forall fun _ ↦ by dsimp [indC]; split_ifs <;> norm_num)
      have hC_ce (m : Fin (L + 1)) : μ[indC m | ℱ s] =ᵐ[μ] fun _ ↦ confusionProb P g 0 m :=
        (condExp_indep_eq (measurable_pi_apply s).comap_le (ℱ.le s) (hC_sm m) (hind s).symm).trans
          (Eventually.of_forall fun _ ↦ integral_indicator_onlineStream_eq_confusionProb P hg 0 s m)
      have hS_sm (m : Fin (L + 1)) : StronglyMeasurable[ℱ s] (indS m) :=
        ((Measurable.of_discrete (f := fun j : Fin (L + 1) ↦ if j = m then (1 : ℝ) else 0))
          |>.stronglyMeasurable.comp_measurable (hsel s)).mono (hℱ_ge s)
      have hSC_int (m : Fin (L + 1)) : Integrable (indS m * indC m) μ :=
        Integrable.of_bound (((hS_sm m).mono (ℱ.le s)).aestronglyMeasurable.mul
          (hC_int m).aestronglyMeasurable) 1 (Eventually.of_forall fun _ ↦ by
            simp only [Pi.mul_apply, indS, indC]; split_ifs <;> norm_num)
      have hterm (m : Fin (L + 1)) :
          μ[indS m * indC m | ℱ s] =ᵐ[μ] fun X ↦ indS m X * confusionProb P g 0 m := by
        filter_upwards [condExp_mul_of_stronglyMeasurable_left (hS_sm m) (hSC_int m) (hC_int m),
          hC_ce m] with X h1 h2; rw [h1, Pi.mul_apply, h2]
      have hsum_eq : (fun X ↦ if g (X s) = sel s X then (1 : ℝ) else 0) =
          ∑ m : Fin (L + 1), indS m * indC m := by
        ext X; simp only [Finset.sum_apply, Pi.mul_apply, indS, indC]
        rw [Finset.sum_eq_single (sel s X) (fun m _ hm ↦ by simp [hm.symm])
          (fun h ↦ False.elim (h (Finset.mem_univ _)))]; simp
      have hsel_int : Integrable (fun X ↦ if g (X s) = sel s X then (1 : ℝ) else 0) μ := by
        rw [show (fun X ↦ if g (X s) = sel s X then (1 : ℝ) else 0) =
          fun X ↦ ∑ m : Fin (L + 1), (indS m * indC m) X by rw [hsum_eq]; ext; simp]
        exact integrable_finsetSum _ fun m _ ↦ hSC_int m
      have hsum_ce : μ[fun X ↦ if g (X s) = sel s X then (1 : ℝ) else 0 | ℱ s] =ᵐ[μ]
          fun X ↦ confusionProb P g 0 (sel s X) := by
        rw [hsum_eq]; refine (condExp_finsetSum (fun m _ ↦ hSC_int m) (ℱ s)).trans ?_
        filter_upwards [ae_all_iff.mpr hterm] with X hX
        simp only [Finset.sum_apply, hX, indS]
        rw [Finset.sum_eq_single (sel s X) (fun m _ hm ↦ by simp [hm.symm])
          (fun h ↦ False.elim (h (Finset.mem_univ _)))]; simp
      rw [show pay s = indC 0 - fun X ↦ if g (X s) = sel s X then (1 : ℝ) else 0 from
        funext fun _ ↦ ite_eq_left_iff.mpr fun h ↦ (h hks).elim]
      filter_upwards [condExp_sub (hC_int 0) hsel_int (ℱ s), hC_ce 0, hsum_ce] with X h1 h2 h3
      rw [Pi.zero_apply, h1, Pi.sub_apply, h2, h3]; linarith [h0 (sel s X)]
    · rw [show pay s = 0 from funext fun _ ↦ ite_eq_right_iff.mpr fun h ↦ (hks h).elim,
        condExp_zero]
  let F (lam : ℝ) (n : ℕ) (X : ℕ → 𝒳) : ℝ := ∏ s ∈ Finset.range n, (1 + lam * pay s X)
  have hF_super (lam : ℝ) (hlam : lam ∈ Set.Icc (-1 : ℝ) 0) :
      IsTestSupermartingale (F lam) ℱ μ := by
    have heq : F lam = bettingWealthProcess (fun s X ↦ -pay s X) (fun _ _ ↦ -lam) 0 := by
      ext n X; induction n with
      | zero => simp [F]
      | succ n ih =>
        rw [show F lam (n + 1) X = F lam n X * (1 + lam * pay n X) from Finset.prod_range_succ _ n,
          bettingWealthProcess_succ, ih]; ring
    rw [heq]
    have hY_m (s : ℕ) : StronglyMeasurable[ℱ (s + 1)] (fun X ↦ -pay s X) :=
      ((hpay_sm s).mono (hℱ_ge (s + 1))).neg
    have hY_int (s : ℕ) : Integrable (fun X ↦ -pay s X) μ :=
      Integrable.of_bound ((hY_m s).mono (ℱ.le (s + 1))).aestronglyMeasurable 1
        (Eventually.of_forall fun X ↦ by
          obtain ⟨h1, h2⟩ := hpay_Icc s X
          rw [Real.norm_eq_abs, abs_neg]; exact abs_le.mpr ⟨h1, h2⟩)
    refine isTestSupermartingale_bettingWealthProcess hY_m hY_int (fun _ ↦ stronglyMeasurable_const)
      (fun s ↦ Eventually.of_forall fun X ↦ by
        obtain ⟨h1, h2⟩ := hpay_Icc s X; simp only [Pi.zero_apply, sub_zero]
        nlinarith [hlam.1, hlam.2])
      (fun _ ↦ Eventually.of_forall fun _ ↦ by simp only [Pi.zero_apply]; linarith [hlam.2])
      fun s ↦ ?_
    rw [show (fun X ↦ -pay s X) = -pay s from rfl]
    filter_upwards [condExp_neg (pay s) (ℱ s), hpay_ce s] with X hneg hc
    rw [hneg, Pi.neg_apply]; simp only [Pi.zero_apply] at hc ⊢; linarith [hc]
  have hmix_eq : (fun n X ↦ ∫ lam in (-1 : ℝ)..0, F lam n X) =
      mixtureProcess (uniformIccMeasure (-1 : ℝ) 0) (fun lam ↦ F (max (-1) (min 0 lam))) := by
    ext n X
    have hunif : uniformIccMeasure (-1 : ℝ) 0 = volume.restrict (Set.Icc (-1 : ℝ) 0) := by
      rw [uniformIccMeasure_of_lt (by norm_num)]; simp
    have hclamp : EqOn (fun lam ↦ F (max (-1) (min 0 lam)) n X) (fun lam ↦ F lam n X)
        (Set.Icc (-1 : ℝ) 0) := fun lam hlam ↦ by
      dsimp only; rw [min_eq_right hlam.2, max_eq_right hlam.1]
    have hcont : Continuous (fun lam ↦ F lam n X) := by dsimp [F]; fun_prop
    have hint : Integrable (fun lam ↦ F (max (-1) (min 0 lam)) n X)
        (volume.restrict (Set.Icc (-1 : ℝ) 0)) :=
      hcont.continuousOn.integrableOn_Icc.congr_fun hclamp.symm measurableSet_Icc
    have hnn : 0 ≤ᵐ[volume.restrict (Set.Icc (-1 : ℝ) 0)]
        fun lam ↦ F (max (-1) (min 0 lam)) n X :=
      Eventually.of_forall fun lam ↦ Finset.prod_nonneg fun s _ ↦ by
        obtain ⟨h1, h2⟩ := hpay_Icc s X; obtain ⟨c1, c2⟩ := clampIccNegOneZero_mem lam; nlinarith
    rw [mixtureProcess_apply, mixtureLProcess_apply, hunif,
      ← ofReal_integral_eq_lintegral_ofReal hint hnn, ENNReal.toReal_ofReal (integral_nonneg_of_ae
        hnn), setIntegral_congr_fun measurableSet_Icc hclamp,
      intervalIntegral.integral_of_le (by norm_num), restrict_Ioc_eq_restrict_Icc]
  have hmeas (n : ℕ) : Measurable[(inferInstance : MeasurableSpace ℝ).prod (ℱ n)]
      (Function.uncurry fun (lam : ℝ) (X : ℕ → 𝒳) ↦ F (max (-1) (min 0 lam)) n X) := by
    have hclamp_m : Measurable[(inferInstance : MeasurableSpace ℝ).prod (ℱ n)]
        (fun p : ℝ × (ℕ → 𝒳) ↦ max (-1 : ℝ) (min 0 p.1)) :=
      measurable_const.max (measurable_const.min measurable_fst)
    have hp_m (s : ℕ) (hs : s ∈ Finset.range n) :
        Measurable[(inferInstance : MeasurableSpace ℝ).prod (ℱ n)]
          (fun p : ℝ × (ℕ → 𝒳) ↦ pay s p.2) :=
      (((hpay_sm s).mono ((classifierFiltration g hg).mono
        (Nat.succ_le_of_lt (Finset.mem_range.mp hs)))).mono (hℱ_ge n)).measurable.comp
          measurable_snd
    rw [show (Function.uncurry fun (lam : ℝ) (X : ℕ → 𝒳) ↦ F (max (-1) (min 0 lam)) n X) =
      fun p : ℝ × (ℕ → 𝒳) ↦
        ∏ s ∈ Finset.range n, (1 + max (-1 : ℝ) (min 0 p.1) * pay s p.2) by ext ⟨lam, X⟩; rfl]
    exact Finset.measurable_prod (Finset.range n) fun s hs ↦
      measurable_const.add (hclamp_m.mul (hp_m s hs))
  rw [hmix_eq]
  exact isTestSupermartingale_mixtureProcess hmeas fun lam ↦ hF_super _ (clampIccNegOneZero_mem lam)
omit [MeasurableSpace 𝒳] in
private lemma candidateLocalWealthProcess_eq_maskedIntegral (g : 𝒳 → Fin (L + 1)) (k n : ℕ)
    (X : ℕ → 𝒳) :
    candidateLocalWealthProcess g k n X = ∫ lam in (-1 : ℝ)..0, ∏ s ∈ Finset.range n,
      (1 + lam * (if k ≤ s then (if g (X s) = 0 then (1 : ℝ) else 0) -
        (if g (X s) = empiricalArgmax g (shiftStream k X) (s - k) then 1 else 0) else 0)) := by
  let u (lam : ℝ) (s : ℕ) : ℝ := 1 + lam * (if k ≤ s then (if g (X s) = 0 then (1 : ℝ) else 0) -
    (if g (X s) = empiricalArgmax g (shiftStream k X) (s - k) then 1 else 0) else 0)
  change candidateLocalWealthProcess g k n X = ∫ lam in (-1 : ℝ)..0, ∏ s ∈ Finset.range n, u lam s
  rcases le_or_gt n k with hnk | hkn
  · rw [candidateLocalWealthProcess_of_le g hnk X]
    have hp (lam : ℝ) : (∏ s ∈ Finset.range n, u lam s) = 1 := Finset.prod_eq_one fun s hs ↦ by
      simp [u, not_le_of_gt ((Finset.mem_range.mp hs).trans_le hnk)]
    simp_rw [hp]; simp
  · rw [candidateLocalWealthProcess_def, classifierWealthProcess_eq_integral]
    refine intervalIntegral.integral_congr fun lam _ ↦ ?_
    rw [fixedBetWealth_def, fixedLabelWealth_def]
    conv_rhs => rw [show n = k + (n - k) by omega, Finset.prod_range_add]
    have hpre : (∏ s ∈ Finset.range k, u lam s) = 1 := Finset.prod_eq_one fun s hs ↦ by
      simp [u, not_le_of_gt (Finset.mem_range.mp hs)]
    rw [hpre, one_mul]
    exact Finset.prod_congr rfl fun r _ ↦ by
      simp [u, Nat.le_add_right k r, labelBetPayoff_def, empiricalArgmax_def, shiftStream_def]
omit [MeasurableSpace 𝒳] in
private lemma candidateGlobalWealthProcess_eq_maskedIntegral (g : 𝒳 → Fin (L + 1)) (k n : ℕ)
    (X : ℕ → 𝒳) :
    candidateGlobalWealthProcess g k n X = ∫ lam in (-1 : ℝ)..0, ∏ s ∈ Finset.range n,
      (1 + lam * (if k ≤ s then (if g (X s) = 0 then (1 : ℝ) else 0) -
        (if g (X s) = empiricalArgmax g X s then 1 else 0) else 0)) := by
  let u (lam : ℝ) (s : ℕ) : ℝ := 1 + lam * (if k ≤ s then (if g (X s) = 0 then (1 : ℝ) else 0) -
    (if g (X s) = empiricalArgmax g X s then 1 else 0) else 0)
  change candidateGlobalWealthProcess g k n X = ∫ lam in (-1 : ℝ)..0, ∏ s ∈ Finset.range n, u lam s
  rcases le_or_gt n k with hnk | hkn
  · rw [candidateGlobalWealthProcess_of_le g hnk X]
    have hp (lam : ℝ) : (∏ s ∈ Finset.range n, u lam s) = 1 := Finset.prod_eq_one fun s hs ↦ by
      simp [u, not_le_of_gt ((Finset.mem_range.mp hs).trans_le hnk)]
    simp_rw [hp]; simp
  · rw [candidateGlobalWealthProcess_def]
    refine intervalIntegral.integral_congr fun lam _ ↦ ?_
    have hu : Finset.range k ∪ Finset.Ico k n = Finset.range n := by
      ext s; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
    have hpre : (∏ s ∈ Finset.range k, u lam s) = 1 := Finset.prod_eq_one fun s hs ↦ by
      simp [u, not_le_of_gt (Finset.mem_range.mp hs)]
    rw [← hu, Finset.prod_union (Finset.disjoint_left.mpr fun s hs1 hs2 ↦
      not_le_of_gt (Finset.mem_range.mp hs1) (Finset.mem_Ico.mp hs2).1), hpre, one_mul]
    refine Finset.prod_congr rfl fun s hs ↦ ?_
    have hks : k ≤ s := (Finset.mem_Ico.mp hs).1
    simp only [u, ite_eq_left_iff.mpr fun h ↦ (h hks).elim, classifierBetPayoff_def,
      labelBetPayoff_def, empiricalArgmax_def]; rfl
private lemma measurable_shiftedEmpiricalArgmax {g : 𝒳 → Fin (L + 1)} (hg : Measurable g)
    (k s : ℕ) : Measurable[classifierFiltration g hg s]
      (fun X : ℕ → 𝒳 ↦ empiricalArgmax g (shiftStream k X) (s - k)) := by
  let extFin : (Fin s → Fin (L + 1)) → (ℕ → Fin (L + 1)) :=
    fun v r ↦ if hr : r < s then v ⟨r, hr⟩ else 0
  let proj : (ℕ → 𝒳) → (Fin s → Fin (L + 1)) := fun ω i ↦ g (ω i)
  have heq : (fun X : ℕ → 𝒳 ↦ empiricalArgmax g (shiftStream k X) (s - k)) =
      (fun v ↦ empiricalLabelArgmax (fun r ↦ extFin v (k + r)) (s - k)) ∘ proj := by
    funext X; rw [empiricalArgmax_def]; dsimp only [Function.comp_apply]
    exact empiricalLabelArgmax_congr fun r hr ↦ by
      have hlt : k + r < s := by omega
      simp only [extFin, proj, shiftStream_apply, hlt, ↓reduceDIte]
  have hproj : Measurable[classifierFiltration g hg s] proj :=
    (@measurable_pi_iff (ℕ → 𝒳) (Fin s) _ (classifierFiltration g hg s) _ proj).mpr fun i ↦
      measurable_prefixFiltration_of_lt (fun r (ω : ℕ → 𝒳) ↦ g (ω r))
        (fun r ↦ hg.comp (measurable_pi_apply r)) i.isLt
  rw [heq]
  exact (Measurable.of_discrete (f := fun v : Fin s → Fin (L + 1) ↦
    empiricalLabelArgmax (fun r ↦ extFin v (k + r)) (s - k))).comp hproj
/-- Each local candidate `candidateLocalWealthProcess g k` is a test supermartingale on
`classifierFiltration g hg` under `onlineMeasure P 0` when `0` is the modal label under `P 0`. -/
theorem isTestSupermartingale_candidateLocalWealthProcess_classifierFiltration
    (P : Fin (L + 1) → Measure 𝒳) [IsProbabilityMeasure (P 0)] {g : 𝒳 → Fin (L + 1)}
    (hg : Measurable g) (h0 : ∀ m, confusionProb P g 0 m ≤ confusionProb P g 0 0) (k : ℕ) :
    IsTestSupermartingale (candidateLocalWealthProcess g k) (classifierFiltration g hg)
      (onlineMeasure P 0) := by
  rw [show candidateLocalWealthProcess g k = _ from
    funext₂ (candidateLocalWealthProcess_eq_maskedIntegral g k)]
  exact isTestSupermartingale_maskedMixture P hg h0 k
    (fun s X ↦ empiricalArgmax g (shiftStream k X) (s - k))
    (measurable_shiftedEmpiricalArgmax hg k) le_rfl (indep_classifierFiltration_coord P hg 0)
/-- Each local candidate `candidateLocalWealthProcess g k` is a test supermartingale on
`onlineFiltration 𝒳` under `onlineMeasure P 0` when `0` is the modal label under `P 0`. -/
theorem isTestSupermartingale_candidateLocalWealthProcess (P : Fin (L + 1) → Measure 𝒳)
    [IsProbabilityMeasure (P 0)] {g : 𝒳 → Fin (L + 1)} (hg : Measurable g)
    (h0 : ∀ m, confusionProb P g 0 m ≤ confusionProb P g 0 0) (k : ℕ) :
    IsTestSupermartingale (candidateLocalWealthProcess g k) (onlineFiltration 𝒳)
      (onlineMeasure P 0) := by
  rw [show candidateLocalWealthProcess g k = _ from
    funext₂ (candidateLocalWealthProcess_eq_maskedIntegral g k)]
  exact isTestSupermartingale_maskedMixture P hg h0 k
    (fun s X ↦ empiricalArgmax g (shiftStream k X) (s - k))
    (measurable_shiftedEmpiricalArgmax hg k)
    (classifierFiltration_le_onlineFiltration g hg) (indep_onlineFiltration_coord P 0)
/-- Each local candidate `candidateLocalWealthProcess g k` is an e-process under `P 0`. -/
theorem isEProcess_candidateLocalWealthProcess (P : Fin (L + 1) → Measure 𝒳)
    [IsProbabilityMeasure (P 0)] {g : 𝒳 → Fin (L + 1)} (hg : Measurable g)
    (h0 : ∀ m, confusionProb P g 0 m ≤ confusionProb P g 0 0) (k : ℕ) :
    IsEProcess (candidateLocalWealthProcess g k) (onlineFiltration 𝒳) (onlineMeasure P 0) :=
  (isTestSupermartingale_candidateLocalWealthProcess P hg h0 k).isEProcess
/-- Each global candidate `candidateGlobalWealthProcess g k` is a test supermartingale on
`classifierFiltration g hg` under `onlineMeasure P 0` when `0` is the modal label under `P 0`. -/
theorem isTestSupermartingale_candidateGlobalWealthProcess_classifierFiltration
    (P : Fin (L + 1) → Measure 𝒳) [IsProbabilityMeasure (P 0)] {g : 𝒳 → Fin (L + 1)}
    (hg : Measurable g) (h0 : ∀ m, confusionProb P g 0 m ≤ confusionProb P g 0 0) (k : ℕ) :
    IsTestSupermartingale (candidateGlobalWealthProcess g k) (classifierFiltration g hg)
      (onlineMeasure P 0) := by
  rw [show candidateGlobalWealthProcess g k = _ from
    funext₂ (candidateGlobalWealthProcess_eq_maskedIntegral g k)]
  exact isTestSupermartingale_maskedMixture P hg h0 k (fun s X ↦ empiricalArgmax g X s)
    (fun s ↦ by simpa using measurable_shiftedEmpiricalArgmax hg 0 s) le_rfl
    (indep_classifierFiltration_coord P hg 0)
/-- Each global candidate `candidateGlobalWealthProcess g k` is a test supermartingale on
`onlineFiltration 𝒳` under `onlineMeasure P 0` when `0` is the modal label under `P 0`. -/
theorem isTestSupermartingale_candidateGlobalWealthProcess (P : Fin (L + 1) → Measure 𝒳)
    [IsProbabilityMeasure (P 0)] {g : 𝒳 → Fin (L + 1)} (hg : Measurable g)
    (h0 : ∀ m, confusionProb P g 0 m ≤ confusionProb P g 0 0) (k : ℕ) :
    IsTestSupermartingale (candidateGlobalWealthProcess g k) (onlineFiltration 𝒳)
      (onlineMeasure P 0) := by
  rw [show candidateGlobalWealthProcess g k = _ from
    funext₂ (candidateGlobalWealthProcess_eq_maskedIntegral g k)]
  exact isTestSupermartingale_maskedMixture P hg h0 k (fun s X ↦ empiricalArgmax g X s)
    (fun s ↦ by simpa using measurable_shiftedEmpiricalArgmax hg 0 s)
    (classifierFiltration_le_onlineFiltration g hg) (indep_onlineFiltration_coord P 0)
/-- Each global candidate `candidateGlobalWealthProcess g k` is an e-process under `P 0`. -/
theorem isEProcess_candidateGlobalWealthProcess (P : Fin (L + 1) → Measure 𝒳)
    [IsProbabilityMeasure (P 0)] {g : 𝒳 → Fin (L + 1)} (hg : Measurable g)
    (h0 : ∀ m, confusionProb P g 0 m ≤ confusionProb P g 0 0) (k : ℕ) :
    IsEProcess (candidateGlobalWealthProcess g k) (onlineFiltration 𝒳) (onlineMeasure P 0) :=
  (isTestSupermartingale_candidateGlobalWealthProcess P hg h0 k).isEProcess
/-- Null expectation lower bound `≥ 1 / α` for `scdLocalStoppingTime g α` under `onlineMeasure P 0`.
-/
theorem lintegral_scdLocalStoppingTime_onlineMeasure_zero_ge (P : Fin (L + 1) → Measure 𝒳)
    [IsProbabilityMeasure (P 0)] {g : 𝒳 → Fin (L + 1)} (hg : Measurable g)
    (hsep : IsSeparableClassifier P g) (α : ℝ) :
    ENNReal.ofReal (1 / α) ≤
      ∫⁻ X, ENat.toENNReal (scdLocalStoppingTime g α X) ∂(onlineMeasure P 0) := by
  have hsm (k : ℕ) := (isTestSupermartingale_candidateLocalWealthProcess P hg
    hsep.confusionProb_zero_le k).supermartingale
  exact lintegral_wealthStoppingTime_scdEDetector_ge_one_div
    (stronglyAdapted_candidateLocalWealthProcess hg) (candidateLocalWealthProcess_nonneg g)
    (fun k X ↦ candidateLocalWealthProcess_of_le g le_rfl X) (fun k n _ ↦ (hsm k).integrable n)
    (fun k n _ ↦ (hsm k).2.1 n (n + 1) (Nat.le_succ n)) α
/-- Average run length (ARL) lower bound `≥ 1 / α` for `scdLocalStoppingTime` in the no-change
regime `changePointMeasure P ⊤ θ`. -/
theorem arl_scdLocalStoppingTime_ge (P : Fin (L + 1) → Measure 𝒳) [IsProbabilityMeasure (P 0)]
    {g : 𝒳 → Fin (L + 1)} (hg : Measurable g) (hsep : IsSeparableClassifier P g)
    (θ : Fin (L + 1)) (α : ℝ) :
    ENNReal.ofReal (1 / α) ≤
      ∫⁻ X, ENat.toENNReal (scdLocalStoppingTime g α X) ∂(changePointMeasure P ⊤ θ) := by
  rw [changePointMeasure_top]
  exact lintegral_scdLocalStoppingTime_onlineMeasure_zero_ge P hg hsep α
/-- Null expectation lower bound `≥ 1 / α` for `scdGlobalStoppingTime g α` under
`onlineMeasure P 0`. -/
theorem lintegral_scdGlobalStoppingTime_onlineMeasure_zero_ge (P : Fin (L + 1) → Measure 𝒳)
    [IsProbabilityMeasure (P 0)] {g : 𝒳 → Fin (L + 1)} (hg : Measurable g)
    (hsep : IsSeparableClassifier P g) (α : ℝ) :
    ENNReal.ofReal (1 / α) ≤
      ∫⁻ X, ENat.toENNReal (scdGlobalStoppingTime g α X) ∂(onlineMeasure P 0) := by
  have hsm (k : ℕ) := (isTestSupermartingale_candidateGlobalWealthProcess P hg
    hsep.confusionProb_zero_le k).supermartingale
  exact lintegral_wealthStoppingTime_scdEDetector_ge_one_div
    (stronglyAdapted_candidateGlobalWealthProcess hg) (candidateGlobalWealthProcess_nonneg g)
    (fun k X ↦ candidateGlobalWealthProcess_of_le g le_rfl X) (fun k n _ ↦ (hsm k).integrable n)
    (fun k n _ ↦ (hsm k).2.1 n (n + 1) (Nat.le_succ n)) α
/-- Average run length (ARL) lower bound `≥ 1 / α` for `scdGlobalStoppingTime` in the no-change
regime `changePointMeasure P ⊤ θ`. -/
theorem arl_scdGlobalStoppingTime_ge (P : Fin (L + 1) → Measure 𝒳) [IsProbabilityMeasure (P 0)]
    {g : 𝒳 → Fin (L + 1)} (hg : Measurable g) (hsep : IsSeparableClassifier P g)
    (θ : Fin (L + 1)) (α : ℝ) :
    ENNReal.ofReal (1 / α) ≤
      ∫⁻ X, ENat.toENNReal (scdGlobalStoppingTime g α X) ∂(changePointMeasure P ⊤ θ) := by
  rw [changePointMeasure_top]
  exact lintegral_scdGlobalStoppingTime_onlineMeasure_zero_ge P hg hsep α
end CandidateNullProcesses
end ShiryaevRobertsARL

/-! ### Part 3: Post-change pathwise dominance, stream independence, and conditional delay -/

section PostChangeDelayBound
/-- Pointwise dominance: `scdLocalStoppingTime g α X` never exceeds `k` plus the run length
`candidateLocalStoppingTime g k α X` of the candidate test started at `k`. -/
theorem scdLocalStoppingTime_le_add_candidateLocalStoppingTime {𝒳 : Type*} {L : ℕ}
    (g : 𝒳 → Fin (L + 1)) (k : ℕ) (α : ℝ) (X : ℕ → 𝒳) :
    scdLocalStoppingTime g α X ≤ (k : WithTop ℕ) + candidateLocalStoppingTime g k α X := by
  cases h : candidateLocalStoppingTime g k α X with
  | top => simp
  | coe m =>
    rw [candidateLocalStoppingTime_def, classifierStoppingTime_def] at h
    obtain ⟨hm1, hw⟩ := wealth_ge_of_wealthStoppingTime_eq_coe h
    have hcand : classifierWealthProcess g m (shiftStream k X) =
        candidateLocalWealthProcess g k (k + m) X := by
      simp [candidateLocalWealthProcess_def, shiftStream_def]
    have hdet : 1 / α ≤ scdEDetector (candidateLocalWealthProcess g) (k + m) X :=
      (hcand ▸ hw).trans (le_scdEDetector_of_lt (candidateLocalWealthProcess g) (by omega) X)
    have hle_coe : scdLocalStoppingTime g α X ≤ ((k + m : ℕ) : WithTop ℕ) := by
      rw [scdLocalStoppingTime_def, wealthStoppingTime_def]
      exact sInf_le ⟨k + m, ⟨by omega, hdet⟩, rfl⟩
    exact hle_coe.trans_eq (by norm_cast)
/-- Pathwise post-change delay inequality $(\tau(X) - T)^+ \le \tau^{(T)}(X)$. -/
theorem postChangeDelay_scdLocalStoppingTime_le {𝒳 : Type*} {L : ℕ} (g : 𝒳 → Fin (L + 1))
    (T : ℕ) (α : ℝ) (X : ℕ → 𝒳) :
    postChangeDelay (scdLocalStoppingTime g α) T X ≤
      ENat.toENNReal (candidateLocalStoppingTime g T α X) := by
  have hle := scdLocalStoppingTime_le_add_candidateLocalStoppingTime g T α X
  cases hcand : candidateLocalStoppingTime g T α X with
  | top => change _ ≤ ENat.toENNReal (⊤ : ℕ∞); rw [ENat.toENNReal_top]; exact le_top
  | coe m =>
    have hsum : (T : WithTop ℕ) + WithTop.some m = WithTop.some (T + m) := by norm_cast
    rw [hcand, hsum] at hle
    cases hτ : scdLocalStoppingTime g α X with
    | top => rw [hτ] at hle; exact absurd hle (not_le_of_gt (WithTop.coe_lt_top (T + m)))
    | coe n =>
      rw [hτ] at hle; have hnm : n ≤ T + m := WithTop.coe_le_coe.mp hle
      change postChangeDelay (scdLocalStoppingTime g α) T X ≤ ENat.toENNReal (m : ℕ∞)
      rw [postChangeDelay_of_eq_coe hτ, ENat.toENNReal_coe]; exact Nat.cast_le.mpr (by omega)
variable {𝒳 : Type*} [MeasurableSpace 𝒳] {L : ℕ}
private lemma measurable_toENNReal_classifierStoppingTime {g : 𝒳 → Fin (L + 1)} (hg : Measurable g)
    (α : ℝ) : Measurable (fun Y : ℕ → 𝒳 ↦ ENat.toENNReal (classifierStoppingTime g α Y)) :=
  (measurable_of_countable (fun t : WithTop ℕ ↦ ENat.toENNReal t)).comp
    (isStoppingTime_classifierStoppingTime hg α).measurable'
/-- Under `changePointMeasure P T θ`, the post-change stream `shiftStream T` has law
`onlineMeasure P θ`. -/
theorem map_shiftStream_changePointMeasure (P : Fin (L + 1) → Measure 𝒳) (T : ℕ)
    (θ : Fin (L + 1)) [IsProbabilityMeasure (P 0)] [IsProbabilityMeasure (P θ)] :
    (changePointMeasure P T θ).map (shiftStream T) = onlineMeasure P θ := by
  have : ∀ s : ℕ, IsProbabilityMeasure (if (s : WithTop ℕ) < (T : WithTop ℕ) then P 0 else P θ) :=
    fun _ ↦ by split_ifs <;> infer_instance
  rw [changePointMeasure_def, onlineMeasure_def,
    show shiftStream T = fun (X : ℕ → 𝒳) (s : ℕ) ↦ X (T + s) from rfl,
    Measure.map_infinitePi_infinitePi_of_inj (fun _ _ h ↦ Nat.add_left_cancel h)]
  congr 1; funext s
  exact ite_eq_right_iff.mpr fun h ↦
    absurd (WithTop.coe_lt_coe.mp h) (not_lt_of_ge (Nat.le_add_right T s))
/-- Under `changePointMeasure P T θ`, the pre-change filtration `onlineFiltration 𝒳 T` is
independent of the post-change suffix `shiftStream T`. -/
theorem indep_onlineFiltration_shiftStream (P : Fin (L + 1) → Measure 𝒳) (T : ℕ)
    (θ : Fin (L + 1)) [IsProbabilityMeasure (P 0)] [IsProbabilityMeasure (P θ)] :
    Indep (onlineFiltration 𝒳 T) (MeasurableSpace.comap (shiftStream T) inferInstance)
      (changePointMeasure P T θ) := by
  let Q : ℕ → Measure 𝒳 := fun s ↦ if (s : WithTop ℕ) < (T : WithTop ℕ) then P 0 else P θ
  have : ∀ s : ℕ, IsProbabilityMeasure (Q s) := fun _ ↦ by dsimp [Q]; split_ifs <;> infer_instance
  have hfil : onlineFiltration 𝒳 T =
      MeasurableSpace.comap (fun (X : ℕ → 𝒳) (i : Fin T) ↦ X i) inferInstance := by
    rw [onlineFiltration_def, prefixFiltration_def, MeasurableSpace.comap_process_pi]
    exact le_antisymm (iSup₂_le fun k hk ↦ le_iSup_of_le ⟨k, hk⟩ le_rfl)
      (iSup_le fun i ↦ le_iSup₂_of_le (i : ℕ) i.2 le_rfl)
  let S : Set ℕ := {k : ℕ | k < T}
  let R : Set ℕ := Set.range (fun s : ℕ ↦ T + s)
  have hdisj : Disjoint S R := Set.disjoint_left.mpr fun k hk ⟨s, hs⟩ ↦ by
    simp only [S, Set.mem_ofPred_eq] at hk; dsimp only at hs; omega
  have hφ : Measurable (fun (y : S → 𝒳) (i : Fin T) ↦ y ⟨i, i.2⟩) :=
    Measurable.of_eval fun _ ↦ measurable_pi_apply _
  have hψ : Measurable (fun (y : R → 𝒳) (s : ℕ) ↦ y ⟨T + s, s, rfl⟩) :=
    Measurable.of_eval fun _ ↦ measurable_pi_apply _
  have hind : IndepFun (fun (X : ℕ → 𝒳) (i : Fin T) ↦ X i) (shiftStream T)
      (changePointMeasure P T θ) := by
    change IndepFun _ (fun (X : ℕ → 𝒳) (s : ℕ) ↦ X (T + s)) (Measure.infinitePi Q)
    exact (TauCeti.Probability.indepFun_domRestrict_infinitePi Q hdisj).comp hφ hψ
  rw [hfil, ← IndepFun_iff_Indep]; exact hind
/-- Under `changePointMeasure P T θ`, the pre-change classifier filtration
`classifierFiltration g hg T` is independent of `shiftStream T`. -/
theorem indep_classifierFiltration_shiftStream (P : Fin (L + 1) → Measure 𝒳) {g : 𝒳 → Fin (L + 1)}
    (hg : Measurable g) (T : ℕ) (θ : Fin (L + 1)) [IsProbabilityMeasure (P 0)]
    [IsProbabilityMeasure (P θ)] :
    Indep (classifierFiltration g hg T) (MeasurableSpace.comap (shiftStream T) inferInstance)
      (changePointMeasure P T θ) :=
  indep_of_indep_of_le_left (indep_onlineFiltration_shiftStream P T θ)
    (classifierFiltration_le_onlineFiltration g hg T)

private lemma truncatedClassifierStoppingTime_props (P : Fin (L + 1) → Measure 𝒳)
    {g : 𝒳 → Fin (L + 1)} (hg : Measurable g) {θ : Fin (L + 1)} [IsProbabilityMeasure (P 0)]
    [IsProbabilityMeasure (P θ)] (T M : ℕ) (α : ℝ) :
    let h_M : (ℕ → 𝒳) → ℝ := fun Y ↦
      (min (ENat.toENNReal (classifierStoppingTime g α Y)) (M : ℝ≥0∞)).toReal
    Measurable h_M ∧ Integrable (h_M ∘ shiftStream T) (changePointMeasure P T θ) ∧
      (∀ X, truncatedPostChangeDelay (scdLocalStoppingTime g α) T M X ≤ (h_M ∘ shiftStream T) X) ∧
      ∫ X, (h_M ∘ shiftStream T) X ∂(changePointMeasure P T θ) =
        ∫ Y, h_M Y ∂(onlineMeasure P θ) ∧
      ENNReal.ofReal (∫ Y, h_M Y ∂(onlineMeasure P θ)) ≤
        ∫⁻ Y, ENat.toENNReal (classifierStoppingTime g α Y) ∂(onlineMeasure P θ) := by
  intro h_M
  have hh_meas : Measurable h_M :=
    ((measurable_toENNReal_classifierStoppingTime hg α).min measurable_const).ennreal_toReal
  have hh_le (Y : ℕ → 𝒳) : h_M Y ≤ M :=
    (ENNReal.toReal_mono (ENNReal.natCast_ne_top M) (min_le_right _ _)).trans_eq
      (ENNReal.toReal_natCast M)
  have hh_int_θ : Integrable h_M (onlineMeasure P θ) :=
    Integrable.of_bound hh_meas.aestronglyMeasurable M (Eventually.of_forall fun Y ↦ by
      rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]; exact hh_le Y)
  have hh_comp_int : Integrable (h_M ∘ shiftStream T) (changePointMeasure P T θ) :=
    Integrable.of_bound (hh_meas.comp (measurable_shiftStream T)).aestronglyMeasurable M
      (Eventually.of_forall fun X ↦ by
        dsimp only [Function.comp_apply, h_M]
        rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]; exact hh_le (shiftStream T X))
  have hpt (X : ℕ → 𝒳) :
      truncatedPostChangeDelay (scdLocalStoppingTime g α) T M X ≤ (h_M ∘ shiftStream T) X :=
    ENNReal.toReal_mono (ne_top_of_le_ne_top (ENNReal.natCast_ne_top M) (min_le_right _ _))
      (min_le_min_right _ (postChangeDelay_scdLocalStoppingTime_le g T α X))
  have hint_eq : ∫ X, (h_M ∘ shiftStream T) X ∂(changePointMeasure P T θ) =
      ∫ Y, h_M Y ∂(onlineMeasure P θ) := by
    rw [Function.comp_def, ← integral_map (measurable_shiftStream T).aemeasurable
      hh_meas.aestronglyMeasurable, map_shiftStream_changePointMeasure]
  refine ⟨hh_meas, hh_comp_int, hpt, hint_eq, ?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal hh_int_θ
    (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)]
  refine lintegral_mono fun Y ↦ ?_
  rw [ENNReal.ofReal_toReal (ne_top_of_le_ne_top (ENNReal.natCast_ne_top M) (min_le_right _ _))]
  exact min_le_left _ _

/-- For every pre-change sub-$\sigma$-algebra `m ≤ onlineFiltration 𝒳 T`, the essential supremum of
`condPostChangeDelay` of `scdLocalStoppingTime g α` at change point `T` is bounded above by the
expected stopping time of `classifierStoppingTime g α` under `onlineMeasure P θ`. -/
theorem essSup_condPostChangeDelay_scdLocalStoppingTime_le (P : Fin (L + 1) → Measure 𝒳)
    {g : 𝒳 → Fin (L + 1)} (hg : Measurable g) {θ : Fin (L + 1)} [IsProbabilityMeasure (P 0)]
    [IsProbabilityMeasure (P θ)] {T : ℕ} {m : MeasurableSpace (ℕ → 𝒳)}
    (hm : m ≤ onlineFiltration 𝒳 T) (α : ℝ) :
    essSup (condPostChangeDelay (changePointMeasure P T θ) m (scdLocalStoppingTime g α) T)
        (changePointMeasure P T θ) ≤
      ∫⁻ X, ENat.toENNReal (classifierStoppingTime g α X) ∂(onlineMeasure P θ) := by
  let μT := changePointMeasure P T θ
  have : @IsProbabilityMeasure (ℕ → 𝒳) MeasurableSpace.pi μT :=
    instIsProbabilityMeasureChangePointMeasure P T θ
  have hind_m : Indep m (MeasurableSpace.comap (shiftStream T) MeasurableSpace.pi) μT :=
    indep_of_indep_of_le_left (indep_onlineFiltration_shiftStream P T θ) hm
  rw [essSup_condPostChangeDelay_eq_iSup]
  refine iSup_le fun M ↦ ?_
  obtain ⟨hh_meas, hh_comp_int, hpt, hint_eq, hconst_le⟩ :=
    truncatedClassifierStoppingTime_props P hg (θ := θ) T M α
  have htrunc_int : Integrable (truncatedPostChangeDelay (scdLocalStoppingTime g α) T M) μT :=
    integrable_truncatedPostChangeDelay (μ := μT) (isStoppingTime_scdLocalStoppingTime hg α
      |>.measurable') T M
  let h_M : (ℕ → 𝒳) → ℝ := fun Y ↦
    (min (ENat.toENNReal (classifierStoppingTime g α Y)) (M : ℝ≥0∞)).toReal
  have hce_indep : μT[h_M ∘ shiftStream T | m] =ᵐ[μT] fun _ ↦ ∫ Y, h_M Y ∂(onlineMeasure P θ) :=
    (condExp_indep_eq (μ := μT) (m₁ := MeasurableSpace.comap (shiftStream T) MeasurableSpace.pi)
      (m₂ := m) (m := MeasurableSpace.pi) (measurable_shiftStream T).comap_le
      (hm.trans ((onlineFiltration 𝒳).le T)) (hh_meas.stronglyMeasurable.comp_measurable
        (@Measurable.of_comap_le _ _ (MeasurableSpace.comap (shiftStream T) MeasurableSpace.pi)
          MeasurableSpace.pi (shiftStream T) le_rfl)) hind_m.symm).trans
      (Eventually.of_forall fun _ ↦ hint_eq)
  refine essSup_le_of_ae_le _ ?_
  filter_upwards [condExp_mono (m := m) (m₀ := MeasurableSpace.pi) htrunc_int hh_comp_int
    (Eventually.of_forall hpt), hce_indep] with X hle heq
  exact (ENNReal.ofReal_le_ofReal (hle.trans_eq heq)).trans hconst_le

/-- For any filtration `ℱ ≤ onlineFiltration 𝒳`, `lordenDetectionDelay` of
`scdLocalStoppingTime g α` never exceeds the post-change expected stopping time of
`classifierStoppingTime g α`. -/
theorem lordenDetectionDelay_scdLocalStoppingTime_le_lintegral (P : Fin (L + 1) → Measure 𝒳)
    {g : 𝒳 → Fin (L + 1)} (hg : Measurable g) {θ : Fin (L + 1)} [IsProbabilityMeasure (P 0)]
    [IsProbabilityMeasure (P θ)]
    {ℱ : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → 𝒳))} (hℱ : ℱ ≤ onlineFiltration 𝒳)
    (α : ℝ) :
    lordenDetectionDelay P ℱ θ (scdLocalStoppingTime g α) ≤
      ∫⁻ X, ENat.toENNReal (classifierStoppingTime g α X) ∂(onlineMeasure P θ) := by
  rw [lordenDetectionDelay_def]
  exact iSup_le fun T ↦ essSup_condPostChangeDelay_scdLocalStoppingTime_le P hg (hℱ T) α
/-- Under `changePointMeasure P T θ` (`θ ≠ 0`), `scdLocalStoppingTime g α` has finite Lebesgue
expectation for `α ∈ (0, 1)`. -/
theorem lintegral_scdLocalStoppingTime_changePointMeasure_ne_top (P : Fin (L + 1) → Measure 𝒳)
    {g : 𝒳 → Fin (L + 1)} (hg : Measurable g) (hsep : IsSeparableClassifier P g)
    {θ : Fin (L + 1)} (hθ : θ ≠ 0) [IsProbabilityMeasure (P 0)] [IsProbabilityMeasure (P θ)]
    (T : ℕ) {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    ∫⁻ X, ENat.toENNReal (scdLocalStoppingTime g α X) ∂(changePointMeasure P T θ) ≠ ⊤ := by
  have hcand_lint : ∫⁻ X, ENat.toENNReal (candidateLocalStoppingTime g T α X)
      ∂(changePointMeasure P T θ) =
      ∫⁻ Y, ENat.toENNReal (classifierStoppingTime g α Y) ∂(onlineMeasure P θ) := by
    simp_rw [candidateLocalStoppingTime_def]
    rw [← lintegral_map (measurable_toENNReal_classifierStoppingTime hg α)
      (measurable_shiftStream T), map_shiftStream_changePointMeasure]
  have hpt (X : ℕ → 𝒳) : ENat.toENNReal (scdLocalStoppingTime g α X) ≤
      (T : ℝ≥0∞) + ENat.toENNReal (candidateLocalStoppingTime g T α X) := by
    refine (ENat.toENNReal_mono
      (scdLocalStoppingTime_le_add_candidateLocalStoppingTime g T α X)).trans_eq ?_
    cases candidateLocalStoppingTime g T α X with
    | top => change ENat.toENNReal ((T : ℕ∞) + ⊤) = (T : ℝ≥0∞) + ENat.toENNReal (⊤ : ℕ∞); simp
    | coe m =>
      rw [show (T : WithTop ℕ) + WithTop.some m = ((T + m : ℕ) : WithTop ℕ) by norm_cast]
      change ENat.toENNReal ((T + m : ℕ) : ℕ∞) = (T : ℝ≥0∞) + ENat.toENNReal (m : ℕ∞)
      rw [ENat.toENNReal_coe, ENat.toENNReal_coe, Nat.cast_add]
  have hle : ∫⁻ X, ENat.toENNReal (scdLocalStoppingTime g α X) ∂(changePointMeasure P T θ) ≤
      (T : ℝ≥0∞) + ∫⁻ Y, ENat.toENNReal (classifierStoppingTime g α Y) ∂(onlineMeasure P θ) := by
    refine (lintegral_mono hpt).trans ?_
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one, hcand_lint]
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top T,
    lintegral_classifierStoppingTime_ne_top P hg hsep hθ hα⟩) hle
/-- Under `changePointMeasure P T θ` (`θ ≠ 0`), `scdLocalStoppingTime g α < ⊤` almost surely for
`α ∈ (0, 1)`. -/
theorem ae_scdLocalStoppingTime_lt_top_changePointMeasure (P : Fin (L + 1) → Measure 𝒳)
    {g : 𝒳 → Fin (L + 1)} (hg : Measurable g) (hsep : IsSeparableClassifier P g)
    {θ : Fin (L + 1)} (hθ : θ ≠ 0) [IsProbabilityMeasure (P 0)] [IsProbabilityMeasure (P θ)]
    (T : ℕ) {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    ∀ᵐ X ∂(changePointMeasure P T θ), scdLocalStoppingTime g α X < ⊤ :=
  ((isStoppingTime_scdLocalStoppingTime hg α).ae_ne_top_of_lintegral_toENNReal_ne_top
    (lintegral_scdLocalStoppingTime_changePointMeasure_ne_top P hg hsep hθ T hα)).mono
    fun _ h ↦ lt_top_iff_ne_top.mpr h
/-- Under `changePointMeasure P T θ` (`θ ≠ 0`), the real post-change delay
`(postChangeDelay (scdLocalStoppingTime g α) T ·).toReal` is integrable for `α ∈ (0, 1)`. -/
theorem integrable_toReal_postChangeDelay_scdLocalStoppingTime (P : Fin (L + 1) → Measure 𝒳)
    {g : 𝒳 → Fin (L + 1)} (hg : Measurable g) (hsep : IsSeparableClassifier P g)
    {θ : Fin (L + 1)} (hθ : θ ≠ 0) [IsProbabilityMeasure (P 0)] [IsProbabilityMeasure (P θ)]
    (T : ℕ) {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    Integrable (fun X ↦ (postChangeDelay (scdLocalStoppingTime g α) T X).toReal)
      (changePointMeasure P T θ) := by
  let f : WithTop ℕ → ℝ≥0∞ := fun t ↦ match t with | ⊤ => ⊤ | (n : ℕ) => ((n - T : ℕ) : ℝ≥0∞)
  have hm_post : Measurable (postChangeDelay (scdLocalStoppingTime g α) T) :=
    (measurable_of_countable f).comp (isStoppingTime_scdLocalStoppingTime hg α).measurable'
  have hle : ∫⁻ X, postChangeDelay (scdLocalStoppingTime g α) T X ∂(changePointMeasure P T θ) ≤
      ∫⁻ Y, ENat.toENNReal (classifierStoppingTime g α Y) ∂(onlineMeasure P θ) := by
    refine (lintegral_mono (postChangeDelay_scdLocalStoppingTime_le g T α)).trans_eq ?_
    simp_rw [candidateLocalStoppingTime_def]
    rw [← lintegral_map (measurable_toENNReal_classifierStoppingTime hg α)
      (measurable_shiftStream T), map_shiftStream_changePointMeasure]
  exact integrable_toReal_of_lintegral_ne_top hm_post.aemeasurable
    (ne_top_of_le_ne_top (lintegral_classifierStoppingTime_ne_top P hg hsep hθ hα) hle)
/-- Under `changePointMeasure P T θ` (`θ ≠ 0`, `α ∈ (0, 1)`), `essSup` of `condPostChangeDelay` for
`scdLocalStoppingTime g α` coincides with `essSup` of the real conditional expectation of
`(postChangeDelay (scdLocalStoppingTime g α) T ·).toReal`. -/
theorem essSup_condPostChangeDelay_scdLocalStoppingTime_eq_condExp (P : Fin (L + 1) → Measure 𝒳)
    {g : 𝒳 → Fin (L + 1)} (hg : Measurable g) (hsep : IsSeparableClassifier P g)
    {θ : Fin (L + 1)} (hθ : θ ≠ 0) [IsProbabilityMeasure (P 0)] [IsProbabilityMeasure (P θ)]
    (T : ℕ) {α : ℝ} (hα : α ∈ Set.Ioo 0 1) (m : MeasurableSpace (ℕ → 𝒳)) :
    essSup (condPostChangeDelay (changePointMeasure P T θ) m (scdLocalStoppingTime g α) T)
        (changePointMeasure P T θ) =
      essSup (fun X ↦ ENNReal.ofReal (((changePointMeasure P T θ)[fun Y ↦
        (postChangeDelay (scdLocalStoppingTime g α) T Y).toReal | m]) X))
        (changePointMeasure P T θ) :=
  essSup_condPostChangeDelay_eq_of_integrable
    (hτ := (isStoppingTime_scdLocalStoppingTime hg α).measurable')
    (ae_scdLocalStoppingTime_lt_top_changePointMeasure P hg hsep hθ T hα)
    (integrable_toReal_postChangeDelay_scdLocalStoppingTime P hg hsep hθ T hα)
end PostChangeDelayBound

/-! ### Part 4: Non-asymptotic Lorden delay bounds and tight rate on `lordenOptimalityTuple` -/

section MainSCDGuarantees
variable {𝒳 : Type*} [MeasurableSpace 𝒳] {L : ℕ}
/-- Explicit non-asymptotic Lorden detection delay bound for `scdLocalStoppingTime g α` with
respect to any filtration `ℱ ≤ onlineFiltration 𝒳`. -/
theorem lordenDetectionDelay_scdLocalStoppingTime_le (P : Fin (L + 1) → Measure 𝒳)
    {g : 𝒳 → Fin (L + 1)} (hg : Measurable g) (hsep : IsSeparableClassifier P g)
    {θ : Fin (L + 1)} (hθ : θ ≠ 0) [IsProbabilityMeasure (P 0)] [IsProbabilityMeasure (P θ)]
    {ℱ : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → 𝒳))} (hℱ : ℱ ≤ onlineFiltration 𝒳)
    {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    lordenDetectionDelay P ℱ θ (scdLocalStoppingTime g α) ≤
      ENNReal.ofReal (4324 * (Real.log (2 / (α * confusionNullGap P g θ)) /
        confusionNullGap P g θ ^ 2) + ((L : ℝ) + 2) * Real.pi ^ 2 / 6) :=
  (lordenDetectionDelay_scdLocalStoppingTime_le_lintegral P hg hℱ α).trans
    ((ENNReal.ofReal_toReal (lintegral_classifierStoppingTime_ne_top P hg hsep hθ hα)).symm.trans_le
      (ENNReal.ofReal_le_ofReal
        (toReal_lintegral_classifierStoppingTime_le_log_add P hg hsep hθ hα)))
/-- Explicit non-asymptotic Lorden delay bound on `classifierFiltration g hg`. -/
theorem lordenDetectionDelay_classifierFiltration_scdLocalStoppingTime_le
    (P : Fin (L + 1) → Measure 𝒳) {g : 𝒳 → Fin (L + 1)} (hg : Measurable g)
    (hsep : IsSeparableClassifier P g) {θ : Fin (L + 1)} (hθ : θ ≠ 0)
    [IsProbabilityMeasure (P 0)] [IsProbabilityMeasure (P θ)] {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    lordenDetectionDelay P (classifierFiltration g hg) θ (scdLocalStoppingTime g α) ≤
      ENNReal.ofReal (4324 * (Real.log (2 / (α * confusionNullGap P g θ)) /
        confusionNullGap P g θ ^ 2) + ((L : ℝ) + 2) * Real.pi ^ 2 / 6) :=
  lordenDetectionDelay_scdLocalStoppingTime_le P hg hsep hθ
    (classifierFiltration_le_onlineFiltration g hg) hα
/-- Explicit non-asymptotic Lorden delay bound on `onlineFiltration 𝒳`. -/
theorem lordenDetectionDelay_onlineFiltration_scdLocalStoppingTime_le
    (P : Fin (L + 1) → Measure 𝒳) {g : 𝒳 → Fin (L + 1)} (hg : Measurable g)
    (hsep : IsSeparableClassifier P g) {θ : Fin (L + 1)} (hθ : θ ≠ 0)
    [IsProbabilityMeasure (P 0)] [IsProbabilityMeasure (P θ)] {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    lordenDetectionDelay P (onlineFiltration 𝒳) θ (scdLocalStoppingTime g α) ≤
      ENNReal.ofReal (4324 * (Real.log (2 / (α * confusionNullGap P g θ)) /
        confusionNullGap P g θ ^ 2) + ((L : ℝ) + 2) * Real.pi ^ 2 / 6) :=
  lordenDetectionDelay_scdLocalStoppingTime_le P hg hsep hθ le_rfl hα
/-- Existence of `C > 0` bounding `lordenDetectionDelay` of `scdLocalStoppingTime g α` by
`C * (log(2 / (α Δ_θ)) / Δ_θ^2)` on `(0, 1)` and `C * (log(1 / (α Δ_θ)) / Δ_θ^2)` on `(0, 1 / 2]`
for every `ℱ ≤ onlineFiltration 𝒳`. -/
theorem exists_lordenDetectionDelay_scdLocalStoppingTime_le (P : Fin (L + 1) → Measure 𝒳)
    {g : 𝒳 → Fin (L + 1)} (hg : Measurable g) (hsep : IsSeparableClassifier P g)
    {θ : Fin (L + 1)} (hθ : θ ≠ 0) [IsProbabilityMeasure (P 0)] [IsProbabilityMeasure (P θ)] :
    ∃ C > 0, (∀ (ℱ : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → 𝒳))),
        ℱ ≤ onlineFiltration 𝒳 → ∀ α ∈ Set.Ioo 0 1,
          lordenDetectionDelay P ℱ θ (scdLocalStoppingTime g α) ≤
            ENNReal.ofReal (C * (Real.log (2 / (α * confusionNullGap P g θ)) /
              confusionNullGap P g θ ^ 2))) ∧
      (∀ (ℱ : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → 𝒳))),
        ℱ ≤ onlineFiltration 𝒳 → ∀ α ∈ Set.Ioc 0 (1 / 2),
          lordenDetectionDelay P ℱ θ (scdLocalStoppingTime g α) ≤
            ENNReal.ofReal (C * (Real.log (1 / (α * confusionNullGap P g θ)) /
              confusionNullGap P g θ ^ 2))) := by
  obtain ⟨C, hC, h1, h2⟩ := exists_toReal_lintegral_classifierStoppingTime_le P hg hsep hθ
  refine ⟨C, hC, fun ℱ hℱ α hα ↦ ?_, fun ℱ hℱ α hα ↦ ?_⟩
  · exact (lordenDetectionDelay_scdLocalStoppingTime_le_lintegral P hg hℱ α).trans
      ((ENNReal.ofReal_toReal (lintegral_classifierStoppingTime_ne_top P hg hsep hθ hα)).symm
        |>.trans_le (ENNReal.ofReal_le_ofReal (h1 α hα)))
  · have hα01 : α ∈ Set.Ioo (0 : ℝ) 1 := ⟨hα.1, hα.2.trans_lt (by norm_num)⟩
    exact (lordenDetectionDelay_scdLocalStoppingTime_le_lintegral P hg hℱ α).trans
      ((ENNReal.ofReal_toReal (lintegral_classifierStoppingTime_ne_top P hg hsep hθ hα01)).symm
        |>.trans_le (ENNReal.ofReal_le_ofReal (h2 α hα)))
/-- **Sequential change-point detection ARL and worst-case delay guarantees**: for any separable
classifier `g` and post-change index `θ ≠ 0`, `scdLocalStoppingTime g α` achieves ARL `≥ 1 / α`
under `changePointMeasure P ⊤ θ` for all `α ∈ (0, 1)`, satisfies the explicit non-asymptotic Lorden
delay bound on both `classifierFiltration g hg` and `onlineFiltration 𝒳`, and achieves
`O(log(1 / (α Δ_θ)) / Δ_θ^2)` worst-case conditional delay across `α ∈ (0, 1 / 2]`. -/
theorem theorem_4_2_scd_guarantees (P : Fin (L + 1) → Measure 𝒳) [∀ m, IsProbabilityMeasure (P m)]
    {g : 𝒳 → Fin (L + 1)} (hg : Measurable g) (hsep : IsSeparableClassifier P g)
    {θ : Fin (L + 1)} (hθ : θ ≠ 0) :
    (∀ α ∈ Set.Ioo (0 : ℝ) 1,
      ENNReal.ofReal (1 / α) ≤
        ∫⁻ X, ENat.toENNReal (scdLocalStoppingTime g α X) ∂(changePointMeasure P ⊤ θ) ∧
      lordenDetectionDelay P (classifierFiltration g hg) θ (scdLocalStoppingTime g α) ≤
        ENNReal.ofReal (4324 * (Real.log (2 / (α * confusionNullGap P g θ)) /
          confusionNullGap P g θ ^ 2) + ((L : ℝ) + 2) * Real.pi ^ 2 / 6) ∧
      lordenDetectionDelay P (onlineFiltration 𝒳) θ (scdLocalStoppingTime g α) ≤
        ENNReal.ofReal (4324 * (Real.log (2 / (α * confusionNullGap P g θ)) /
          confusionNullGap P g θ ^ 2) + ((L : ℝ) + 2) * Real.pi ^ 2 / 6)) ∧
    ∃ C > 0, ∀ α ∈ Set.Ioc (0 : ℝ) (1 / 2),
      lordenDetectionDelay P (classifierFiltration g hg) θ (scdLocalStoppingTime g α) ≤
        ENNReal.ofReal (C * (Real.log (1 / (α * confusionNullGap P g θ)) /
          confusionNullGap P g θ ^ 2)) ∧
      lordenDetectionDelay P (onlineFiltration 𝒳) θ (scdLocalStoppingTime g α) ≤
        ENNReal.ofReal (C * (Real.log (1 / (α * confusionNullGap P g θ)) /
          confusionNullGap P g θ ^ 2)) := by
  obtain ⟨C, hC, _, h2⟩ := exists_lordenDetectionDelay_scdLocalStoppingTime_le P hg hsep hθ
  exact ⟨fun α hα ↦ ⟨arl_scdLocalStoppingTime_ge P hg hsep θ α,
      lordenDetectionDelay_classifierFiltration_scdLocalStoppingTime_le P hg hsep hθ hα,
      lordenDetectionDelay_onlineFiltration_scdLocalStoppingTime_le P hg hsep hθ hα⟩,
    C, hC, fun α hα ↦ ⟨h2 _ (classifierFiltration_le_onlineFiltration g hg) α hα,
      h2 _ le_rfl α hα⟩⟩

/-- **Tight asymptotic Lorden scaling rate on `lordenOptimalityTuple`**: for the concrete binary
instance `lordenOptimalityTuple` (`g = id`, `θ = 1`), `scdLocalStoppingTime id α` achieves ARL
`≥ 1 / α` on `(0, 1)` and matching two-sided `Θ(log(1 / α) / Δ_1^2)` Lorden detection delay as
`α → 0⁺`. -/
theorem lordenOptimalityTuple_scdLocalStoppingTime_tight_rate :
    ∃ c > (0 : ℝ), ∃ C ≥ c,
      (∀ α ∈ Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (1 / α) ≤
        ∫⁻ X, ENat.toENNReal (scdLocalStoppingTime (id : Fin 2 → Fin 2) α X)
          ∂(changePointMeasure lordenOptimalityTuple ⊤ 1)) ∧
      ∀ᶠ α in 𝓝[>] (0 : ℝ),
        ENNReal.ofReal (c * (Real.log (1 / α) / confusionNullGap lordenOptimalityTuple id 1 ^ 2)) ≤
          lordenDetectionDelay lordenOptimalityTuple (onlineFiltration (Fin 2)) 1
            (scdLocalStoppingTime id α) ∧
        lordenDetectionDelay lordenOptimalityTuple (onlineFiltration (Fin 2)) 1
            (scdLocalStoppingTime id α) ≤
          ENNReal.ofReal
            (C * (Real.log (1 / α) / confusionNullGap lordenOptimalityTuple id 1 ^ 2)) := by
  have harl : ∀ α ∈ Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (1 / α) ≤
      ∫⁻ X, ENat.toENNReal (scdLocalStoppingTime (id : Fin 2 → Fin 2) α X)
        ∂(changePointMeasure lordenOptimalityTuple ⊤ 1) := fun α _ ↦
    arl_scdLocalStoppingTime_ge lordenOptimalityTuple measurable_id
      isSeparableClassifier_lordenOptimalityTuple 1 α
  obtain ⟨c, hc_pos, hev_lo⟩ := proposition_4_3_lorden_optimality
    (fun α _ ↦ isStoppingTime_scdLocalStoppingTime (𝒳 := Fin 2) measurable_id α) harl
  obtain ⟨C₀, hC₀_pos, _, hC₀_hi⟩ := exists_lordenDetectionDelay_scdLocalStoppingTime_le
    lordenOptimalityTuple measurable_id isSeparableClassifier_lordenOptimalityTuple
    (by decide : (1 : Fin 2) ≠ 0)
  refine ⟨c, hc_pos, max c (2 * C₀), le_max_left _ _, harl, ?_⟩
  filter_upwards [hev_lo, Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with α hlo hα
  refine ⟨hlo, (hC₀_hi (onlineFiltration (Fin 2)) le_rfl α ⟨hα.1, hα.2.le⟩).trans
    (ENNReal.ofReal_le_ofReal ?_)⟩
  set Δ₁ := confusionNullGap lordenOptimalityTuple id 1
  have hΔ₁ : Δ₁ = 4 / 5 := confusionNullGap_lordenOptimalityTuple_one
  have hΔ₁_pos : 0 < Δ₁ := by rw [hΔ₁]; norm_num
  have hsq : 1 / (α * Δ₁) ≤ (1 / α) ^ 2 := by
    rw [one_div_pow, div_le_div_iff₀ (mul_pos hα.1 hΔ₁_pos) (sq_pos_of_pos hα.1)]
    nlinarith [hα.1, hα.2, hΔ₁]
  have hlog_le : Real.log (1 / (α * Δ₁)) ≤ 2 * Real.log (1 / α) :=
    (Real.log_le_log (div_pos zero_lt_one (mul_pos hα.1 hΔ₁_pos)) hsq).trans_eq
      (by rw [Real.log_pow]; norm_num)
  have hlog_nn : 0 ≤ Real.log (1 / α) :=
    Real.log_nonneg ((one_le_div hα.1).mpr (by linarith [hα.2]))
  calc C₀ * (Real.log (1 / (α * Δ₁)) / Δ₁ ^ 2)
      ≤ C₀ * (2 * Real.log (1 / α) / Δ₁ ^ 2) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlog_le (sq_nonneg Δ₁)) hC₀_pos.le
    _ = (2 * C₀) * (Real.log (1 / α) / Δ₁ ^ 2) := by ring
    _ ≤ max c (2 * C₀) * (Real.log (1 / α) / Δ₁ ^ 2) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (div_nonneg hlog_nn (sq_nonneg Δ₁))
end MainSCDGuarantees

end Papers.arxiv_2603_20135
