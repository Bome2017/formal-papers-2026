module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Enoch Hyunwook Kang, "Demystifying the
   Unreasonable Effectiveness of Greedy Alignment Methods", arXiv:2604.17207,
   https://arxiv.org/abs/2604.17207. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import Papers.arxiv_2604_17207.MainTheorems

import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.Probability.Kernel.MeasurableLIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Ionescu–Tulcea Construction of the Greedy Online RLHF Process (`arXiv:2604.17207`)

This module constructs the canonical infinite-horizon probability space `(Ω, H_t, P_p)` for the
greedy online RLHF / online DPO loop (`main.tex:401-428`) from any jointly measurable ERM
selection rule via Mathlib's Ionescu–Tulcea theorem (`ProbabilityTheory.Kernel.trajMeasure`),
and proves that the resulting family of processes satisfies `IsGreedyOnlineRLHF`.

## Main definitions

* `TrajCoord`: coordinate type `Unit` at time `0` (empty history `H_0`) and `RoundObs X A K` at
  time `n + 1` (round `n + 1`).
* `HistoryPrefix`: finite history prefix `Π i : Finset.Iic t, TrajCoord X A K i`.
* `rlhfStepKernel`: the Markov transition kernel from `HistoryPrefix X A K s` to `RoundObs X A K`
  drawing `X ∼ d₀`, `A ∼ (π_{R̂_s(h)})^{\otimes K}`, and `Y ∼ P_{R_p}(· | X, A)`.
* `buildOnlineRLHFProcess`: the resulting `OnlinePreferenceProcess π₀ K` on
  `Π n, TrajCoord X A K n`.

## Main results

* `isGreedyOnlineRLHF_build`: every jointly measurable exact ERM rule induces a canonical
  infinite-horizon probability space satisfying `IsGreedyOnlineRLHF`.
-/

public section

namespace Papers.arxiv_2604_17207

open MeasureTheory ProbabilityTheory Finset Set Filter TopologicalSpace
open PaperLib.InformationTheory PaperLib.MeasureTheory
open scoped ENNReal NNReal Topology

universe u₁ u₂

/-- Coordinate types of the online trajectory space: `PUnit` at time `0` (`H_0 = ∅`) and
`RoundObs X A K` at time `n + 1` (round `n + 1`). -/
abbrev TrajCoord (X : Type u₁) (A : Type u₂) (K : ℕ) (n : ℕ) : Type (max u₁ u₂) :=
  Nat.casesOn n PUnit (fun _ ↦ RoundObs X A K)

instance instMeasurableSpaceTrajCoord {X : Type u₁} {A : Type u₂}
    [MeasurableSpace X] [MeasurableSpace A] (K : ℕ) :
    ∀ n : ℕ, MeasurableSpace (TrajCoord X A K n)
  | 0 => inferInstanceAs (MeasurableSpace PUnit)
  | _ + 1 => inferInstanceAs (MeasurableSpace (RoundObs X A K))

/-- History prefix through time `t` (containing rounds `1, ..., t`). -/
abbrev HistoryPrefix (X : Type u₁) (A : Type u₂) (K : ℕ) (t : ℕ) :=
  Π i : Finset.Iic t, TrajCoord X A K i

section IonescuTulceaConstruction

variable {X : Type u₁} {A : Type u₂} {P_idx : Type*} [MeasurableSpace X] [MetricSpace A]
  [SeparableSpace A] [MeasurableSpace A] [BorelSpace A]

/-- Extract the context sequence from a history prefix `h` of length `t` (defaulting to `x₀`
beyond `t`). -/
def prefixXs {K t : ℕ} (h : HistoryPrefix X A K t) (s : ℕ) (x₀ : X) : X :=
  if hs : s + 1 ≤ t then (h ⟨s + 1, Finset.mem_Iic.mpr hs⟩).1 else x₀

/-- Extract the slate sequence from a history prefix `h` of length `t`. -/
def prefixAs {K t : ℕ} (h : HistoryPrefix X A K t) (s : ℕ) (a₀ : Fin K → A) : Fin K → A :=
  if hs : s + 1 ≤ t then (h ⟨s + 1, Finset.mem_Iic.mpr hs⟩).2.1 else a₀

/-- Extract the preference-label sequence from a history prefix `h` of length `t`. -/
def prefixYs {K t : ℕ} (h : HistoryPrefix X A K t) (s : ℕ) (y₀ : Fin K) : Fin K :=
  if hs : s + 1 ≤ t then (h ⟨s + 1, Finset.mem_Iic.mpr hs⟩).2.2 else y₀

omit [MeasurableSpace X] [MetricSpace A] [SeparableSpace A] [MeasurableSpace A] [BorelSpace A] in
theorem prefixXs_of_le {K t s : ℕ} (h : HistoryPrefix X A K t) (x₀ : X) (hs : s + 1 ≤ t) :
    prefixXs h s x₀ = (h ⟨s + 1, Finset.mem_Iic.mpr hs⟩).1 := by
  simp [prefixXs, hs]

omit [MeasurableSpace X] [MetricSpace A] [SeparableSpace A] [MeasurableSpace A] [BorelSpace A] in
theorem prefixAs_of_le {K t s : ℕ} (h : HistoryPrefix X A K t) (a₀ : Fin K → A)
    (hs : s + 1 ≤ t) :
    prefixAs h s a₀ = (h ⟨s + 1, Finset.mem_Iic.mpr hs⟩).2.1 := by
  simp [prefixAs, hs]

omit [MeasurableSpace X] [MetricSpace A] [SeparableSpace A] [MeasurableSpace A] [BorelSpace A] in
theorem prefixYs_of_le {K t s : ℕ} (h : HistoryPrefix X A K t) (y₀ : Fin K) (hs : s + 1 ≤ t) :
    prefixYs h s y₀ = (h ⟨s + 1, Finset.mem_Iic.mpr hs⟩).2.2 := by
  simp [prefixYs, hs]

/-- Helper: Markov kernel for MNL feedback `P_{Rstar}(· | x, a)` from `X × (Fin K → A)` to
`Fin K`. -/
noncomputable def mnlChoiceKernel {K : ℕ} {π₀ : Kernel X A}
    (Rstar : BoundedReward π₀) : Kernel (X × (Fin K → A)) (Fin K) :=
  ⟨fun p ↦ mnlChoiceMeasure Rstar p.1 p.2, Measure.measurable_of_measurable_coe _ (by
    intro s _
    have hEq : (fun p : X × (Fin K → A) ↦ mnlChoiceMeasure Rstar p.1 p.2 s) =
        fun p ↦ ∑ k : Fin K,
          s.indicator (fun j ↦ ENNReal.ofReal (mnlProb (mnlVec Rstar p.1 p.2) j)) k := by
      funext p
      rw [mnlChoiceMeasure_eq, mnlMeasure_apply]
    rw [hEq]
    refine Finset.measurable_sum _ fun k _ ↦ ?_
    by_cases hks : k ∈ s
    · simp only [Set.indicator_of_mem hks]
      exact ENNReal.measurable_ofReal.comp
        ((continuous_mnlProb k).measurable.comp (measurable_mnlVec Rstar))
    · simp only [Set.indicator_of_notMem hks]
      exact measurable_const)⟩

instance instIsMarkovKernelMnlChoiceKernel {K : ℕ} [NeZero K] {π₀ : Kernel X A}
    (Rstar : BoundedReward π₀) : IsMarkovKernel (mnlChoiceKernel (K := K) Rstar) :=
  ⟨fun p ↦ by
    change IsProbabilityMeasure (mnlChoiceMeasure (K := K) Rstar p.1 p.2)
    rw [mnlChoiceMeasure_eq (K := K)]
    infer_instance⟩

/-- Helper: Markov kernel `(h, x) ↦ klTiltPolicy π₀ η (erm h) x` given a jointly measurable
reward estimator `erm : H → BoundedReward π₀`. -/
noncomputable def historyTiltKernel {H : Type*} [MeasurableSpace H]
    (π₀ : Kernel X A) [IsMarkovKernel π₀] (η : ℝ)
    (erm : H → BoundedReward π₀)
    (herm_meas : Measurable (fun p : (H × X) × A ↦ erm p.1.1 (p.1.2, p.2))) :
    Kernel (H × X) A :=
  let Z : H × X → ℝ := fun q ↦ ∫ a', Real.exp (η * erm q.1 (q.2, a')) ∂(π₀ q.2)
  have hZ_meas : Measurable Z := by
    have h1 : Measurable (fun p : (H × X) × A ↦ Real.exp (η * erm p.1.1 (p.1.2, p.2))) :=
      Real.continuous_exp.measurable.comp (measurable_const.mul herm_meas)
    have hcomp : Measurable (fun q : H × X ↦
        ∫ a', Real.exp (η * erm q.1 (q.2, a')) ∂((π₀.comap Prod.snd measurable_snd) q)) :=
      h1.stronglyMeasurable.integral_kernel_prod_right'.measurable
    simpa [Kernel.comap_apply] using hcomp
  let dens : (H × X) → A → ℝ≥0∞ := fun q a ↦
    ENNReal.ofReal (Real.exp (η * erm q.1 (q.2, a)) / Z q)
  have hdens_meas : Measurable (Function.uncurry dens) :=
    ENNReal.measurable_ofReal.comp
      ((Real.continuous_exp.measurable.comp (measurable_const.mul herm_meas)).div
        (hZ_meas.comp measurable_fst))
  ⟨fun q ↦ (π₀ q.2).withDensity (dens q),
    Measure.measurable_of_measurable_coe _ fun t ht ↦ by
      have hind : Measurable (fun p : (H × X) × A ↦
          Set.indicator t (fun a ↦ dens p.1 a) p.2) :=
        hdens_meas.indicator (measurable_snd ht)
      let π₀' : Kernel (H × X) A := π₀.comap Prod.snd measurable_snd
      have hl := hind.lintegral_kernel_prod_right' (κ := π₀')
      convert hl using 1
      funext q
      rw [withDensity_apply _ ht, ← lintegral_indicator ht, Kernel.comap_apply]⟩

omit [SeparableSpace A] [BorelSpace A] in
theorem historyTiltKernel_apply {H : Type*} [MeasurableSpace H]
    (π₀ : Kernel X A) [IsMarkovKernel π₀] (η : ℝ)
    (erm : H → BoundedReward π₀)
    (herm_meas : Measurable (fun p : (H × X) × A ↦ erm p.1.1 (p.1.2, p.2)))
    (h : H) (x : X) :
    historyTiltKernel π₀ η erm herm_meas (h, x) = klTiltPolicy π₀ η (erm h) x := by
  ext t ht
  change ((π₀ x).withDensity _) t = klTiltPolicy π₀ η (erm h) x t
  rw [withDensity_apply _ ht, klTiltPolicy_eq_tilted, tilted_apply' _ _ ht]

instance instIsMarkovKernelHistoryTiltKernel {H : Type*} [MeasurableSpace H]
    (π₀ : Kernel X A) [IsMarkovKernel π₀] (η : ℝ)
    (erm : H → BoundedReward π₀)
    (herm_meas : Measurable (fun p : (H × X) × A ↦ erm p.1.1 (p.1.2, p.2))) :
    IsMarkovKernel (historyTiltKernel π₀ η erm herm_meas) :=
  ⟨fun ⟨h, x⟩ ↦ by
    rw [historyTiltKernel_apply]
    exact isProbabilityMeasure_klTiltPolicy (erm h) η x⟩

/-- One-step RLHF transition kernel from `HistoryPrefix X A K s` to `RoundObs X A K`,
sampling `X ∼ d₀`, `A ∼ (π_{R̂_s(h)})^{\otimes K}`, and `Y ∼ P_{Rstar}(· | X, A)`. -/
noncomputable def rlhfStepKernel {K : ℕ}
    (d₀ : Measure X) (π₀ : Kernel X A) [IsMarkovKernel π₀]
    (η : ℝ) (Rstar : BoundedReward π₀)
    (erm : ∀ s : ℕ, HistoryPrefix X A K s → BoundedReward π₀)
    (herm_meas : ∀ s : ℕ,
      Measurable (fun p : (HistoryPrefix X A K s × X) × A ↦ erm s p.1.1 (p.1.2, p.2)))
    (s : ℕ) : Kernel (HistoryPrefix X A K s) (TrajCoord X A K (s + 1)) :=
  let slateK : Kernel (HistoryPrefix X A K s × X) (Fin K → A) :=
    slateKernel K (historyTiltKernel π₀ η (erm s) (herm_meas s))
  let mnlK : Kernel ((HistoryPrefix X A K s × X) × (Fin K → A)) (Fin K) :=
    (mnlChoiceKernel Rstar).comap (fun q ↦ (q.1.2, q.2))
      (measurable_snd.comp measurable_fst |>.prodMk measurable_snd)
  let jointK : Kernel (HistoryPrefix X A K s) (X × (Fin K → A) × Fin K) :=
    (Kernel.const (HistoryPrefix X A K s) d₀ ⊗ₖ (slateK ⊗ₖ mnlK)).map
      (fun q ↦ (q.1, q.2.1, q.2.2))
  jointK

instance instIsMarkovKernelRlhfStepKernel {K : ℕ} [NeZero K]
    (d₀ : Measure X) [IsProbabilityMeasure d₀] (π₀ : Kernel X A) [IsMarkovKernel π₀]
    (η : ℝ) (Rstar : BoundedReward π₀)
    (erm : ∀ s : ℕ, HistoryPrefix X A K s → BoundedReward π₀)
    (herm_meas : ∀ s : ℕ,
      Measurable (fun p : (HistoryPrefix X A K s × X) × A ↦ erm s p.1.1 (p.1.2, p.2)))
    (s : ℕ) : IsMarkovKernel (rlhfStepKernel d₀ π₀ η Rstar erm herm_meas s) := by
  dsimp only [rlhfStepKernel]
  exact Kernel.IsMarkovKernel.map _ (by fun_prop)

/-- Almost-sure support membership of slates drawn from `rlhfStepKernel`. -/
theorem rlhfStepKernel_ae_in_support {K : ℕ} [NeZero K]
    (d₀ : Measure X) [IsProbabilityMeasure d₀] (π₀ : Kernel X A) [IsMarkovKernel π₀]
    (η : ℝ) (Rstar : BoundedReward π₀)
    (erm : ∀ s : ℕ, HistoryPrefix X A K s → BoundedReward π₀)
    (herm_meas : ∀ s : ℕ,
      Measurable (fun p : (HistoryPrefix X A K s × X) × A ↦ erm s p.1.1 (p.1.2, p.2)))
    (s : ℕ) (h : HistoryPrefix X A K s) :
    ∀ᵐ z ∂(rlhfStepKernel d₀ π₀ η Rstar erm herm_meas s h),
      ∀ k : Fin K, z.2.1 k ∈ supportAt π₀ z.1 := by
  let S_obs : Set (RoundObs X A K) := {z | ∀ k : Fin K, z.2.1 k ∈ supportAt π₀ z.1}
  have hS_meas : MeasurableSet S_obs := by
    have hEq : S_obs = ⋂ k : Fin K,
        (fun z : RoundObs X A K ↦ (z.1, z.2.1 k)) ⁻¹' supportGraph π₀ := by
      ext z; simp [S_obs, mem_supportGraph_iff]
    rw [hEq]
    refine MeasurableSet.iInter fun k ↦ ?_
    exact (measurable_fst.prodMk ((measurable_pi_apply k).comp
      (measurable_fst.comp measurable_snd))) (measurableSet_supportGraph π₀)
  let slateK : Kernel (HistoryPrefix X A K s × X) (Fin K → A) :=
    slateKernel K (historyTiltKernel π₀ η (erm s) (herm_meas s))
  let mnlK : Kernel ((HistoryPrefix X A K s × X) × (Fin K → A)) (Fin K) :=
    (mnlChoiceKernel Rstar).comap (fun q ↦ (q.1.2, q.2))
      (measurable_snd.comp measurable_fst |>.prodMk measurable_snd)
  let φ : X × (Fin K → A) × Fin K → RoundObs X A K := fun q ↦ (q.1, q.2.1, q.2.2)
  have hφ : Measurable φ := by fun_prop
  have hcomp_eq : rlhfStepKernel d₀ π₀ η Rstar erm herm_meas s h =
      Measure.map φ (d₀ ⊗ₘ (slateK ⊗ₖ mnlK).sectR h) := by
    dsimp only [rlhfStepKernel]
    rw [Kernel.map_apply _ hφ, Kernel.compProd_apply_eq_compProd_sectR, Kernel.const_apply]
  rw [hcomp_eq]
  refine (ae_map_iff hφ.aemeasurable hS_meas).mpr ?_
  refine Measure.ae_compProd_of_ae_ae (hS_meas.preimage hφ) (ae_of_all _ fun x ↦ ?_)
  have hsect : (slateK ⊗ₖ mnlK).sectR h x =
      (slateMeasure K (klTiltPolicy π₀ η (erm s h) x)) ⊗ₘ (Kernel.sectR mnlK (h, x)) := by
    rw [Kernel.sectR_apply, Kernel.compProd_apply_eq_compProd_sectR, slateKernel_apply,
      historyTiltKernel_apply]
  rw [hsect]
  have := isProbabilityMeasure_klTiltPolicy (erm s h) η x
  have hset : MeasurableSet
      {p : (Fin K → A) × Fin K | ∀ k : Fin K, p.1 k ∈ supportAt π₀ x} := by
    have hEq : {p : (Fin K → A) × Fin K | ∀ k : Fin K, p.1 k ∈ supportAt π₀ x} =
        ⋂ k : Fin K, (fun p : (Fin K → A) × Fin K ↦ (x, p.1 k)) ⁻¹' supportGraph π₀ := by
      ext p; simp [mem_supportGraph_iff]
    rw [hEq]
    refine MeasurableSet.iInter fun k ↦ ?_
    exact (measurable_const.prodMk ((measurable_pi_apply k).comp measurable_fst))
      (measurableSet_supportGraph π₀)
  refine Measure.ae_compProd_of_ae_ae hset ?_
  have hae_slate : ∀ᵐ a ∂(slateMeasure K (klTiltPolicy π₀ η (erm s h) x)),
      ∀ k : Fin K, a k ∈ supportAt π₀ x := by
    rw [slateMeasure_eq_pi, ae_all_iff]
    intro k
    have heval := MeasureTheory.measurePreserving_eval
      (fun _ : Fin K ↦ klTiltPolicy π₀ η (erm s h) x) k
    refine heval.quasiMeasurePreserving.ae ?_
    rw [klTiltPolicy_eq_tilted]
    exact tilted_absolutelyContinuous (π₀ x) _ (supportAt_mem_ae π₀ x)
  filter_upwards [hae_slate] with a ha
  exact ae_of_all _ fun _ ↦ ha

/-- Integral against `rlhfStepKernel` unpacks to the iterated `d₀`, tilted slate, and MNL sum. -/
theorem integral_rlhfStepKernel {K : ℕ} [NeZero K]
    (d₀ : Measure X) [IsProbabilityMeasure d₀] (π₀ : Kernel X A) [IsMarkovKernel π₀]
    (η : ℝ) (Rstar : BoundedReward π₀)
    (erm : ∀ s : ℕ, HistoryPrefix X A K s → BoundedReward π₀)
    (herm_meas : ∀ s : ℕ,
      Measurable (fun p : (HistoryPrefix X A K s × X) × A ↦ erm s p.1.1 (p.1.2, p.2)))
    (s : ℕ) (h : HistoryPrefix X A K s) (R' : BoundedReward π₀) :
    ∫ z, mnlLoss (mnlVec R' z.1 z.2.1) z.2.2
      ∂(rlhfStepKernel d₀ π₀ η Rstar erm herm_meas s h) =
    ∫ x, (∫ a, expectedMnlLoss (K := K) Rstar R' x a
      ∂(slateMeasure K (klTiltPolicy π₀ η (erm s h) x))) ∂d₀ := by
  let slateK := slateKernel K (historyTiltKernel π₀ η (erm s) (herm_meas s))
  let mnlK : Kernel ((HistoryPrefix X A K s × X) × (Fin K → A)) (Fin K) :=
    (mnlChoiceKernel Rstar).comap (fun q ↦ (q.1.2, q.2))
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  let f : RoundObs X A K → ℝ := fun z ↦ mnlLoss (mnlVec R' z.1 z.2.1) z.2.2
  have hf_meas : Measurable f := by
    have hvec : Measurable (fun z : RoundObs X A K ↦ mnlVec R' z.1 z.2.1) :=
      (measurable_mnlVec R').comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
    have heval : Measurable (fun p : (Fin K → ℝ) × Fin K ↦ mnlLoss p.1 p.2) :=
      measurable_from_prod_countable_left fun k ↦ (continuous_mnlLoss k).measurable
    exact heval.comp (hvec.prodMk (measurable_snd.comp measurable_snd))
  have hf_int : Integrable f (rlhfStepKernel d₀ π₀ η Rstar erm herm_meas s h) := by
    refine Integrable.of_bound hf_meas.aestronglyMeasurable (Real.log K + 2 * suppNorm R') ?_
    filter_upwards [rlhfStepKernel_ae_in_support d₀ π₀ η Rstar erm herm_meas s h] with z hz
    have hnn := mnlLoss_nonneg (mnlVec R' z.1 z.2.1) z.2.2
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    refine mnlLoss_le_of_osc_le (fun j l ↦ ?_) _
    have hj := abs_apply_le_suppNorm R' (hz j)
    have hl := abs_apply_le_suppNorm R' (hz l)
    simp only [mnlVec_apply]
    linarith [(abs_le.mp hj).2, (abs_le.mp hl).1]
  have hcomp_eq : rlhfStepKernel d₀ π₀ η Rstar erm herm_meas s h =
      ((d₀ ⊗ₘ (Kernel.sectR (slateK ⊗ₖ mnlK) h)).map (fun q ↦ (q.1, q.2.1, q.2.2))) := by
    dsimp only [rlhfStepKernel]
    rw [Kernel.map_apply _ (by fun_prop), Kernel.compProd_apply_eq_compProd_sectR,
      Kernel.const_apply]
  have hf_int' : Integrable (fun q : X × (Fin K → A) × Fin K ↦ f (q.1, q.2.1, q.2.2))
      (d₀ ⊗ₘ (Kernel.sectR (slateK ⊗ₖ mnlK) h)) := by
    rw [hcomp_eq] at hf_int
    exact (integrable_map_measure hf_int.1 (by fun_prop)).mp hf_int
  rw [hcomp_eq, integral_map (by fun_prop) (by rw [← hcomp_eq]; exact hf_int.1),
    Measure.integral_compProd hf_int']
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  have hsect : Kernel.sectR (slateK ⊗ₖ mnlK) h x =
      (slateMeasure K (klTiltPolicy π₀ η (erm s h) x)) ⊗ₘ (Kernel.sectR mnlK (h, x)) := by
    rw [Kernel.sectR_apply, Kernel.compProd_apply_eq_compProd_sectR, slateKernel_apply,
      historyTiltKernel_apply]
  rw [hsect]
  have := isProbabilityMeasure_klTiltPolicy (erm s h) η x
  have hinner_int : Integrable (fun p : (Fin K → A) × Fin K ↦ f (x, p.1, p.2))
      ((slateMeasure K (klTiltPolicy π₀ η (erm s h) x)) ⊗ₘ (Kernel.sectR mnlK (h, x))) := by
    refine Integrable.of_bound
      (hf_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (Real.log K + 2 * suppNorm R') ?_
    have hae_slate : ∀ᵐ a ∂(slateMeasure K (klTiltPolicy π₀ η (erm s h) x)),
        ∀ k : Fin K, a k ∈ supportAt π₀ x := by
      rw [slateMeasure_eq_pi, ae_all_iff]
      intro k
      have heval := MeasureTheory.measurePreserving_eval
        (fun _ : Fin K ↦ klTiltPolicy π₀ η (erm s h) x) k
      refine heval.quasiMeasurePreserving.ae ?_
      rw [klTiltPolicy_eq_tilted]
      exact tilted_absolutelyContinuous (π₀ x) _ (supportAt_mem_ae π₀ x)
    have hae_prod : ∀ᵐ p ∂((slateMeasure K (klTiltPolicy π₀ η (erm s h) x)) ⊗ₘ
        (Kernel.sectR mnlK (h, x))), ∀ k : Fin K, p.1 k ∈ supportAt π₀ x := by
      have hset : MeasurableSet
          {p : (Fin K → A) × Fin K | ∀ k : Fin K, p.1 k ∈ supportAt π₀ x} := by
        have hEq : {p : (Fin K → A) × Fin K | ∀ k : Fin K, p.1 k ∈ supportAt π₀ x} =
            ⋂ k : Fin K, (fun p : (Fin K → A) × Fin K ↦ (x, p.1 k)) ⁻¹' supportGraph π₀ := by
          ext p; simp [mem_supportGraph_iff]
        rw [hEq]
        refine MeasurableSet.iInter fun k ↦ ?_
        exact (measurable_const.prodMk ((measurable_pi_apply k).comp measurable_fst))
          (measurableSet_supportGraph π₀)
      refine Measure.ae_compProd_of_ae_ae hset ?_
      filter_upwards [hae_slate] with a ha
      exact ae_of_all _ fun _ ↦ ha
    filter_upwards [hae_prod] with p hp
    have hnn := mnlLoss_nonneg (mnlVec R' x p.1) p.2
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    refine mnlLoss_le_of_osc_le (fun j l ↦ ?_) _
    have hj := abs_apply_le_suppNorm R' (hp j)
    have hl := abs_apply_le_suppNorm R' (hp l)
    simp only [mnlVec_apply]
    linarith [(abs_le.mp hj).2, (abs_le.mp hl).1]
  rw [Measure.integral_compProd hinner_int]
  refine integral_congr_ae (ae_of_all _ fun a ↦ ?_)
  dsimp only
  have hmnl : Kernel.sectR mnlK (h, x) a = mnlChoiceMeasure Rstar x a := by
    simp [mnlK, Kernel.sectR_apply, Kernel.comap_apply, mnlChoiceKernel]
  have : IsProbabilityMeasure (mnlChoiceMeasure Rstar x a) := by
    rw [mnlChoiceMeasure_eq]; infer_instance
  rw [hmnl, integral_fintype Integrable.of_finite, expectedMnlLoss_eq_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Measure.real, mnlChoiceMeasure_eq, mnlMeasure_singleton,
    ENNReal.toReal_ofReal (mnlProb_pos _ k).le, smul_eq_mul]

/-- Auxiliary: almost-sure support membership of round `s + 1` under the Ionescu–Tulcea measure. -/
theorem trajMeasure_ae_in_support {K : ℕ} [NeZero K]
    (d₀ : Measure X) [IsProbabilityMeasure d₀] (π₀ : Kernel X A) [IsMarkovKernel π₀]
    (η : ℝ) (Rstar : BoundedReward π₀)
    (erm : ∀ s : ℕ, HistoryPrefix X A K s → BoundedReward π₀)
    (herm_meas : ∀ s : ℕ,
      Measurable (fun p : (HistoryPrefix X A K s × X) × A ↦ erm s p.1.1 (p.1.2, p.2)))
    (s : ℕ) :
    let κ := rlhfStepKernel d₀ π₀ η Rstar erm herm_meas
    have : ∀ n, IsMarkovKernel (κ n) := fun _ ↦ inferInstance
    ∀ᵐ ω ∂(Kernel.trajMeasure (Measure.dirac (PUnit.unit : TrajCoord X A K 0)) κ),
      ∀ k : Fin K, (ω (s + 1)).2.1 k ∈ supportAt π₀ (ω (s + 1)).1 := by
  intro κ _
  let S_obs : Set (RoundObs X A K) := {z | ∀ k : Fin K, z.2.1 k ∈ supportAt π₀ z.1}
  have hS_meas : MeasurableSet S_obs := by
    have hEq : S_obs = ⋂ k : Fin K,
        (fun z : RoundObs X A K ↦ (z.1, z.2.1 k)) ⁻¹' supportGraph π₀ := by
      ext z; simp [S_obs, mem_supportGraph_iff]
    rw [hEq]
    refine MeasurableSet.iInter fun k ↦ ?_
    exact (measurable_fst.prodMk ((measurable_pi_apply k).comp
      (measurable_fst.comp measurable_snd))) (measurableSet_supportGraph π₀)
  rw [ae_iff]
  have hmap := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
    (μ₀ := Measure.dirac (PUnit.unit : TrajCoord X A K 0)) (κ := κ) (a := s)
  have hmeas_snd_pre :
      MeasurableSet ((Set.univ : Set (HistoryPrefix X A K s)) ×ˢ S_obsᶜ) :=
    MeasurableSet.univ.prod hS_meas.compl
  have h0 : Kernel.trajMeasure (Measure.dirac (PUnit.unit : TrajCoord X A K 0)) κ
      {ω | ¬∀ k : Fin K, (ω (s + 1)).2.1 k ∈ supportAt π₀ (ω (s + 1)).1} =
      ((Kernel.trajMeasure (Measure.dirac (PUnit.unit : TrajCoord X A K 0)) κ).map
        (Preorder.frestrictLe s) ⊗ₘ κ s)
        ((Set.univ : Set (HistoryPrefix X A K s)) ×ˢ S_obsᶜ) := by
    rw [hmap, Measure.map_apply (by fun_prop) hmeas_snd_pre]
    congr 1; ext ω; simp [S_obs]
  rw [h0, Measure.compProd_apply hmeas_snd_pre]
  refine (lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hmeas_snd_pre)).mpr
    (ae_of_all _ fun u ↦ ?_)
  dsimp only
  have hpre : Prod.mk u ⁻¹' ((Set.univ : Set (HistoryPrefix X A K s)) ×ˢ S_obsᶜ) = S_obsᶜ := by
    ext z; simp
  rw [hpre]
  exact ae_iff.mp (rlhfStepKernel_ae_in_support d₀ π₀ η Rstar erm herm_meas s u)

/-- Exact Ionescu–Tulcea `OnlinePreferenceProcess` built from `rlhfStepKernel`. -/
@[expose]
noncomputable def buildOnlineRLHFProcess {K : ℕ} [NeZero K]
    (d₀ : Measure X) [IsProbabilityMeasure d₀] (π₀ : Kernel X A) [IsMarkovKernel π₀]
    (η : ℝ) (Rstar : BoundedReward π₀)
    (erm : ∀ s : ℕ, HistoryPrefix X A K s → BoundedReward π₀)
    (herm_meas : ∀ s : ℕ,
      Measurable (fun p : (HistoryPrefix X A K s × X) × A ↦ erm s p.1.1 (p.1.2, p.2))) :
    OnlinePreferenceProcess π₀ K where
  Ω := Π n : ℕ, TrajCoord X A K n
  mΩ := inferInstance
  P :=
    have : ∀ n, IsMarkovKernel (rlhfStepKernel d₀ π₀ η Rstar erm herm_meas n) :=
      fun _ ↦ inferInstance
    Kernel.trajMeasure (Measure.dirac (PUnit.unit : TrajCoord X A K 0))
      (rlhfStepKernel d₀ π₀ η Rstar erm herm_meas)
  isProb :=
    have : ∀ n, IsMarkovKernel (rlhfStepKernel d₀ π₀ η Rstar erm herm_meas n) :=
      fun _ ↦ inferInstance
    inferInstance
  ℱ := Filtration.piLE (X := TrajCoord X A K)
  xs s ω := (ω (s + 1)).1
  as s ω := (ω (s + 1)).2.1
  ys s ω := (ω (s + 1)).2.2
  condLaw s ω := rlhfStepKernel d₀ π₀ η Rstar erm herm_meas s (Preorder.frestrictLe s ω)
  isProb_condLaw s ω := inferInstance
  adapted_obs s := by
    rw [Filtration.piLE_eq_comap_frestrictLe]
    change Measurable[MeasurableSpace.comap (Preorder.frestrictLe (s + 1)) MeasurableSpace.pi]
      (fun ω : Π n, TrajCoord X A K n ↦ ω (s + 1))
    exact (measurable_pi_apply (⟨s + 1, Finset.mem_Iic.mpr le_rfl⟩ : Finset.Iic (s + 1))).comp
      (Measurable.of_comap_le (f := Preorder.frestrictLe (s + 1)) le_rfl)
  condExp_eq s f hf hbdd := by
    let κ := rlhfStepKernel d₀ π₀ η Rstar erm herm_meas
    have : ∀ n, IsMarkovKernel (κ n) := fun _ ↦ inferInstance
    let u₀ : HistoryPrefix X A K 0 :=
      (MeasurableEquiv.piUnique (fun i : Finset.Iic 0 ↦ TrajCoord X A K i.1)).symm PUnit.unit
    have hP_eq : Kernel.trajMeasure (Measure.dirac (PUnit.unit : TrajCoord X A K 0)) κ =
        Kernel.traj κ 0 u₀ := by
      rw [Kernel.trajMeasure, Measure.map_dirac' (MeasurableEquiv.measurable _) PUnit.unit]
      ext t ht
      rw [Measure.bind_apply ht (Kernel.aemeasurable _),
        lintegral_dirac' _ (Kernel.measurable_coe _ ht)]
    have hae_step := trajMeasure_ae_in_support d₀ π₀ η Rstar erm herm_meas s
    obtain ⟨C, hC⟩ := hbdd
    have hf_int : Integrable (fun ω : Π n, TrajCoord X A K n ↦ f (ω (s + 1)))
        (Kernel.traj κ 0 u₀) := by
      rw [← hP_eq]
      refine Integrable.of_bound (hf.comp (measurable_pi_apply (s + 1))).aestronglyMeasurable
        (max C 0) ?_
      filter_upwards [hae_step] with ω hω
      rw [Real.norm_eq_abs]
      exact (hC (ω (s + 1)) hω).trans (le_max_left _ _)
    rw [hP_eq]
    filter_upwards [Kernel.condExp_traj (Nat.zero_le s) hf_int] with ω hω
    rw [hω]
    have hmap_succ : (Kernel.traj κ s (Preorder.frestrictLe s ω)).map (fun y ↦ y (s + 1)) =
        κ s (Preorder.frestrictLe s ω) := by
      rw [← Kernel.map_apply _ (measurable_pi_apply (s + 1)), Kernel.map_traj_succ_self]
    rw [← hmap_succ, integral_map (measurable_pi_apply (s + 1)).aemeasurable]
    rw [hmap_succ]
    exact hf.aestronglyMeasurable
  ae_in_support s := trajMeasure_ae_in_support d₀ π₀ η Rstar erm herm_meas s
  condLaw_ae_in_support s :=
    ae_of_all _ fun ω ↦
      rlhfStepKernel_ae_in_support d₀ π₀ η Rstar erm herm_meas s (Preorder.frestrictLe s ω)

/-- Any jointly measurable exact ERM selection rule induces a canonical infinite-horizon
trajectory probability space satisfying `IsGreedyOnlineRLHF`. -/
theorem isGreedyOnlineRLHF_build {K : ℕ} [NeZero K]
    (d₀ : Measure X) [IsProbabilityMeasure d₀] (π₀ : Kernel X A) [IsMarkovKernel π₀]
    (η : ℝ) (sel : (X × A → ℝ) → X → A) (P : Set P_idx) (R : P_idx → BoundedReward π₀)
    (erm : ∀ s : ℕ, HistoryPrefix X A K s → BoundedReward π₀)
    (herm_meas : ∀ s : ℕ,
      Measurable (fun p : (HistoryPrefix X A K s × X) × A ↦ erm s p.1.1 (p.1.2, p.2)))
    (herm_zero : ∀ h : HistoryPrefix X A K 0, erm 0 h = zeroBoundedReward π₀)
    (herm_fit : ∀ (t : ℕ), 1 ≤ t → ∀ (ω : Π n, TrajCoord X A K n),
      IsERMMinimizer (R '' P) t (fun s ↦ (ω (s + 1)).1) (fun s ↦ (ω (s + 1)).2.1)
        (fun s ↦ (ω (s + 1)).2.2) (erm t (Preorder.frestrictLe t ω)))
    (hreg_meas : ∀ (p : P_idx) (_hp : p ∈ P) (t : ℕ),
      Measurable (fun h : HistoryPrefix X A K t ↦ oneStepRegret d₀ sel (R p) (erm t h))) :
    IsGreedyOnlineRLHF K d₀ π₀ η sel P R
      (fun p _ ↦ buildOnlineRLHFProcess d₀ π₀ η (R p) erm herm_meas)
      (fun _ _ t ω ↦ erm t (Preorder.frestrictLe t ω)) where
  init_zero _ _ ω := herm_zero (Preorder.frestrictLe 0 ω)
  is_erm _ _ t ht ω := herm_fit t ht ω
  condMnlLoss_eq p _ s ω R' := by
    rw [condMnlLoss_eq]
    exact integral_rlhfStepKernel d₀ π₀ η (R p) erm herm_meas s (Preorder.frestrictLe s ω) R'
  measurable_regret p hp t :=
    (hreg_meas p hp t).comp (Preorder.measurable_frestrictLe t)

end IonescuTulceaConstruction

end Papers.arxiv_2604_17207
