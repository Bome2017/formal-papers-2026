module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Imon Banerjee, Jiaqi Lei, Sanjay Mehrotra,
   "Nonparametric Multi Change Point Detection for Markov Chains via Adaptive Clustering",
   arXiv:2607.12369 (v1), https://arxiv.org/abs/2607.12369. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2607_12369.Counterexamples
public import Papers.arxiv_2607_12369.Optimization
public import Papers.arxiv_2607_12369.RiskMasterBounds

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.Probability.Independence.InfinitePi

/-!
# Genuine-Carrier Counterexamples for Multi-Change-Point Consistency and Binary Optimization

Continuous-CDF `[0, 1]` piecewise-stationary probability models satisfying all standing assumptions
plus finite-sample optimization instances for Counterexamples E3, E4a, E4b, and E5
(`arXiv:2607.12369v1`, `Papers/arxiv_2607_12369/README.md`).
-/
@[expose] public section
noncomputable section
namespace Papers.arxiv_2607_12369
open Asymptotics Filter Finset MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped BigOperators ENNReal NNReal Topology
/-! ### 1. Multi-Stream Product Probability Models and Standing Assumptions -/
private lemma sum_measure_apply {ι α : Type*} [MeasurableSpace α] (s : Finset ι) (μ : ι → Measure α)
    (B : Set α) : (∑ i ∈ s, μ i) B = ∑ i ∈ s, μ i B := by
  classical induction s using Finset.induction_on with
  | empty => simp | insert a s ha ih => simp [Finset.sum_insert ha, add_apply, ih]
private lemma probReal_le_one {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (s : Set Ω) :
    P.real s ≤ 1 := (measureReal_mono (Set.subset_univ s)).trans_eq probReal_univ
/-- Sample space `(Fin (K₀ + 1) × ℕ) → ℝ` of `K₀ + 1` independent i.i.d. coordinate streams. -/
abbrev MultiSegmentSample (K₀ : ℕ) : Type := (Fin (K₀ + 1) × ℕ) → ℝ
/-- Product probability measure `∏_{(m, k)} μ m` on `MultiSegmentSample K₀`. -/
def multiSegmentMeasure {K₀ : ℕ} (μ : Fin (K₀ + 1) → Measure ℝ) :
    Measure (MultiSegmentSample K₀) := Measure.infinitePi fun p ↦ μ p.1
lemma multiSegmentMeasure_def {K₀ : ℕ} (μ : Fin (K₀ + 1) → Measure ℝ) :
    multiSegmentMeasure μ = Measure.infinitePi fun p ↦ μ p.1 := rfl
instance instIsProbabilityMeasureMultiSegment {K₀ : ℕ} (μ : Fin (K₀ + 1) → Measure ℝ)
    [∀ m, IsProbabilityMeasure (μ m)] : IsProbabilityMeasure (multiSegmentMeasure μ) := by
  rw [multiSegmentMeasure_def]; infer_instance
/-- Segment index `m ∈ Fin (K₀ + 1)` counting interior change points `τ r ≤ k`. -/
def segmentIndex {K₀ : ℕ} (τ : Fin K₀ → ℕ) (k : ℕ) : Fin (K₀ + 1) :=
  ⟨(Finset.univ.filter fun r : Fin K₀ ↦ τ r ≤ k).card, Nat.lt_succ_of_le
    (by simpa using Finset.card_filter_le (Finset.univ : Finset (Fin K₀)) _)⟩
/-- Observation `X_{n, i}(ω)` reading from stream `segmentIndex (τ n) i` at offset `i - τ_m`. -/
def multiSegmentObs {K₀ : ℕ} (τ : ℕ → Fin K₀ → ℕ) (n : ℕ) (i : Fin n) (ω : MultiSegmentSample K₀) :
    ℝ := let m := segmentIndex (τ n) i.1; ω (m, i.1 - extendEndpoints n (τ n) m.castSucc)
lemma multiSegmentObs_def {K₀ : ℕ} (τ : ℕ → Fin K₀ → ℕ) (n : ℕ) (i : Fin n)
    (ω : MultiSegmentSample K₀) : multiSegmentObs τ n i ω = ω (segmentIndex (τ n) i.1,
    i.1 - extendEndpoints n (τ n) (segmentIndex (τ n) i.1).castSucc) := rfl
private lemma segIdx_eq {n K₀ : ℕ} {τ : Fin K₀ →
    ℕ} (hτ : τ ∈ strictChangePointFinset n K₀) {m : Fin (K₀ + 1)} {k : ℕ}
    (hk1 : extendEndpoints n τ m.castSucc ≤
      k) (hk2 : k < extendEndpoints n τ m.succ) : segmentIndex τ k = m := by
  have hm := monotone_extendEndpoints_of_monotone (n := n) (mem_strictChangePointFinset_iff.mp
    hτ).1.monotone fun i ↦ ((mem_strictChangePointFinset_iff.mp hτ).2 i).2.le
  have hf : (Finset.univ.filter fun r : Fin K₀ ↦ τ r ≤ k) = Finset.univ.filter fun r : Fin K₀ ↦
      r.1 < m.1 := by
    ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun _ ↦ by_contra fun _ ↦ by
      have h := hm (Fin.le_def.mpr (by dsimp; omega) : m.succ ≤ r.castSucc.succ)
      rw [extendEndpoints_castSucc_succ] at h; omega, fun _ ↦ by
      have h := hm (Fin.le_def.mpr (by dsimp; omega) : r.castSucc.succ ≤ m.castSucc)
      rw [extendEndpoints_castSucc_succ] at h; omega⟩
  ext; dsimp [segmentIndex]; rw [hf, Finset.card_bij (fun (r : Fin K₀) _ ↦ r.1) (fun _ hr ↦
    Finset.mem_range.mpr (Finset.mem_filter.mp hr).2) (fun _ _ _ _ h ↦ Fin.ext h) (fun j hj ↦ ⟨⟨j,
    (Finset.mem_range.mp hj).trans_le (Nat.le_of_lt_succ m.2)⟩, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, Finset.mem_range.mp hj⟩, rfl⟩), Finset.card_range]
private lemma obs_eq_of_mem {n K₀ : ℕ} {τ : ℕ → Fin K₀ →
    ℕ} (hτ : τ n ∈ strictChangePointFinset n K₀)
    {m : Fin (K₀ + 1)} {i : Fin n} (h1 : extendEndpoints n (τ n) m.castSucc ≤
      i.1) (h2 : i.1 < extendEndpoints n (τ n) m.succ)
    (ω : MultiSegmentSample K₀) : multiSegmentObs τ n i ω =
      ω (m, i.1 - extendEndpoints n (τ n) m.castSucc) :=
  (by rw [multiSegmentObs_def, segIdx_eq hτ h1 h2])
private lemma coordMap_inj {n K₀ : ℕ} {τ : Fin K₀ →
    ℕ} (hτ : τ ∈ strictChangePointFinset n K₀) : Function.Injective fun
    i : Fin n ↦ (segmentIndex τ i.1, i.1 - extendEndpoints n τ (segmentIndex τ i.1).castSucc) := by
  have hmem (i : Fin n) : extendEndpoints n τ (segmentIndex τ i.1).castSucc ≤ i.1 ∧
    i.1 < extendEndpoints n τ (segmentIndex τ
      i.1).succ := by
    let S := Finset.univ.filter fun k : Fin (K₀ + 2) ↦ extendEndpoints n τ k ≤ i.1
    set kmax := S.max' ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
    have hk_le : extendEndpoints n τ kmax ≤ i.1 := (Finset.mem_filter.mp (Finset.max'_mem S _)).2
    have hk_lt : kmax < Fin.last (K₀ + 1) := lt_of_le_of_ne (Fin.le_last _) fun e ↦
      Nat.not_lt_of_ge (by rwa [e, extendEndpoints_last] at hk_le) i.2
    let m₀ : Fin (K₀ + 1) := ⟨kmax.1, hk_lt⟩; have hcs : m₀.castSucc = kmax := Fin.ext rfl
    have hlt : i.1 < extendEndpoints n τ m₀.succ := by_contra fun hge ↦ by
      have hle : m₀.succ ≤ kmax := Finset.le_max' S m₀.succ (Finset.mem_filter.mpr ⟨Finset.mem_univ
        _, Nat.le_of_not_lt hge⟩); exact Fin.castSucc_lt_succ.not_ge (hcs.symm ▸ hle)
    rw [segIdx_eq hτ (hcs ▸ hk_le) hlt]; exact ⟨hcs ▸ hk_le, hlt⟩
  intro i₁ i₂ heq; have h1 := hmem i₁; have h2 := hmem i₂
  have hm := congrArg Prod.fst heq; have hoff := congrArg Prod.snd heq
  dsimp only at hm hoff; rw [hm] at h1 hoff; exact Fin.ext (by omega)
/-- Row-wise mutual independence of `multiSegmentObs τ n` under `multiSegmentMeasure μ`. -/
theorem iIndepFun_multiSegmentObs {K₀ : ℕ} (μ : Fin (K₀ + 1) → Measure ℝ)
    [∀ m, IsProbabilityMeasure (μ m)] {τ : ℕ → Fin K₀ → ℕ} {n : ℕ}
    (hτ : τ n ∈ strictChangePointFinset n K₀) :
    iIndepFun (fun i : Fin n ↦ multiSegmentObs τ n i) (multiSegmentMeasure μ) :=
  multiSegmentMeasure_def μ ▸ (TauCeti.Probability.iIndepFun_eval_infinitePi (fun p : Fin (K₀ + 1) ×
    ℕ ↦ μ p.1)).precomp (g := fun i : Fin n ↦ (segmentIndex (τ n) i.1, i.1 - extendEndpoints n (τ n)
    (segmentIndex (τ n) i.1).castSucc)) (coordMap_inj hτ)
private lemma subblock_obs {n K₀ : ℕ} {τ : ℕ → Fin K₀ →
    ℕ} (hτ : τ n ∈ strictChangePointFinset n K₀) (m : Fin (K₀ + 1))
    (ω : MultiSegmentSample K₀) : subblockSample (fun i ↦ multiSegmentObs τ n i ω)
      (extendEndpoints n (τ n) m.castSucc) (extendEndpoints n (τ n) m.succ)
    (extendEndpoints_le_of_mem_strictChangePointFinset hτ m.succ) = fun j ↦ ω (m, j.1) := by
  ext j; rw [subblockSample_apply, obs_eq_of_mem hτ (Nat.le_add_right _ j.1)
    (by have := j.2; dsimp; omega), Nat.add_sub_cancel_left]
private lemma infPi_eq_mcConst (ν : Measure ℝ) [IsProbabilityMeasure ν]
    : (Measure.infinitePi fun _ : ℕ ↦ ν) =
    markovChainLaw ν (Kernel.const ℝ ν) := by
  refine Measure.eq_markovChainLaw ν _ (Measure.infinitePi_map_eval (fun _ : ℕ ↦ ν) 0) fun k ↦ ?_
  let P_inf : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ ν
  have hpair := TauCeti.Probability.infinitePi_map_pair_comp (fun _ : ℕ ↦ ν) (e := (Fin.val : Fin (k
    + 1) → ℕ)) (g := fun _ : Unit ↦ k + 1) (Function.injective_of_subsingleton _)
    (Set.disjoint_left.mpr fun _ ⟨i, hi⟩ ⟨_, hu⟩ ↦ by dsimp at hi hu; omega)
  have hlhs : P_inf.map (fun x : ℕ → ℝ ↦ ((fun i : Fin (k + 1) ↦ x i.1), x (k + 1))) = (P_inf.map
    (fun x ↦ (fun i : Fin (k + 1) ↦ x i.1, fun _ : Unit ↦ x (k + 1)))).map (Prod.map id fun f ↦
    f ()) := (by rw [Measure.map_map (measurable_id.prodMap (measurable_pi_apply ()))
      (by fun_prop)]; rfl)
  have hco : (Kernel.const ℝ ν).comap (fun w : Fin (k + 1) → ℝ ↦ w (Fin.last k))
      (measurable_pi_apply (Fin.last k)) = Kernel.const (Fin (k + 1) → ℝ) ν := by ext; simp
  rw [hlhs, hpair, ← Measure.map_prod_map _ _ measurable_id (measurable_pi_apply ()),
    Measure.map_id, Measure.infinitePi_map_eval (fun _ : Unit ↦ ν) (), hco, Measure.compProd_const]
/-- Multi-stream i.i.d. models satisfy `IsMultiChangeRegenerative` with parameters `(1, exp 1)`. -/
theorem isMultiChangeRegenerative_multiSegmentObs {K₀ : ℕ} (μ : Fin (K₀ + 1) → Measure ℝ)
    [∀ m, IsProbabilityMeasure (μ m)] {τ : ℕ → Fin K₀ → ℕ}
    (hτ_mem : ∀ n, K₀ < n → τ n ∈ strictChangePointFinset n K₀) :
    IsMultiChangeRegenerative (multiSegmentMeasure μ) (fun _ ↦ K₀) τ (multiSegmentObs τ)
      (fun _ m ↦ Kernel.const ℝ (μ m)) (fun _ m ↦ μ m) 1 (Real.exp 1) := by
  refine ⟨inferInstance, zero_lt_one, fun n i ↦ measurable_pi_apply _, hτ_mem, fun n hτ m ↦ ?_⟩
  dsimp only; let ν := μ m
  have hmin : IsSmallSetDoeblinMinorized (Kernel.const ℝ ν) Set.univ 1 ν :=
    isSmallSetDoeblinMinorized_iff.mpr ⟨zero_le_one, inferInstance, fun _ _ _ _ ↦ by simp⟩
  have hacc : IsAccessibleSmallSetMinorized (Kernel.const ℝ ν) 1 Set.univ 1 ν :=
    isAccessibleSmallSetMinorized_iff.mpr ⟨zero_lt_one, zero_lt_one, MeasurableSet.univ,
      by simpa only [pow_one] using hmin, fun _ ↦ ⟨1, by simp⟩⟩
  have _ := isMarkovKernel_nummelinSplitKernel (Kernel.const ℝ ν) MeasurableSet.univ hmin le_rfl
  have _ := isProbabilityMeasure_nummelinLiftMeasure ν MeasurableSet.univ zero_le_one le_rfl
  let Patom := splitAtomLaw (Kernel.const ℝ ν) MeasurableSet.univ 1 le_rfl ν hmin
  have _ : IsProbabilityMeasure Patom :=
    (by change IsProbabilityMeasure (markovChainLaw _ _); infer_instance)
  have hatom : Patom {ω | (ω 0).2 = true} = 1 := by
    rw [show {ω : ℕ → ℝ × Bool | (ω 0).2 = true} = (fun ω : ℕ → ℝ × Bool ↦ ω 0) ⁻¹' (Set.univ ×ˢ
        ({true} : Set Bool)) by ext ω; simp, show Patom = markovChainLaw (nummelinLiftMeasure ν
        MeasurableSet.univ 1) _ from rfl, ← Measure.map_apply (measurable_pi_apply (X := fun _ : ℕ ↦
        ℝ × Bool) 0) (MeasurableSet.univ.prod (measurableSet_singleton true)),
      markovChainLaw_map_eval_zero, nummelinLiftMeasure_atom, ENNReal.ofReal_one, measure_univ,
      mul_one]
  have hhit0 (ω : ℕ → ℝ × Bool) (hω : (ω 0).2 = true) : splitRegenTime ω = 1 := by
    have hh : hittingAfter (fun m (w : ℕ → ℝ × Bool) ↦ (w m).2) {true} 0 ω = 0 :=
      le_antisymm (hittingAfter_le_iff.mpr ⟨0, ⟨le_rfl, le_rfl⟩, hω⟩) bot_le
    rw [splitRegenTime_def, hh, zero_add]
  have hae : (fun ω ↦ Real.exp (1 * regenCycleReal ω)) =ᵐ[Patom] fun _ ↦ Real.exp 1 :=
    (ae_iff.mpr ((prob_compl_eq_zero_iff (((measurableSet_singleton true).preimage
      measurable_snd).preimage (measurable_pi_apply 0))).mpr hatom)).mono fun ω hω ↦ by
      dsimp only; rw [regenCycleReal_def, hhit0 ω hω]
      change Real.exp (1 * (ENat.toENNReal (1 : ℕ∞)).toReal) = Real.exp 1; simp
  have hint : ∫ ω, Real.exp (1 * regenCycleReal ω) ∂Patom = Real.exp 1 :=
    (by rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul])
  refine ⟨inferInstance, inferInstance, Set.univ, MeasurableSet.univ, 1, le_rfl, ν, hmin, 1, ?_,
    by ext B hB; rw [Measure.bind_apply hB (Kernel.const ℝ ν).aemeasurable]; simp [ν], ⟨hacc,
    zero_lt_one, le_antisymm prob_le_one (hatom.symm.trans_le (measure_mono fun ω hω ↦ by
      rw [Set.mem_ofPred_eq, hhit0 ω hω]; exact WithTop.one_ne_top)), (integrable_const _).congr
    hae.symm, by rw [regenKappaLambda_def, div_one, hint]; linarith [Real.add_one_le_exp 1]⟩,
    le_rfl, hint.le⟩
  rw [show (fun ω : MultiSegmentSample K₀ ↦ subblockSample (fun i ↦ multiSegmentObs τ n i ω)
    (extendEndpoints n (τ n) m.castSucc) (extendEndpoints n (τ
    n) m.succ) (extendEndpoints_le_of_mem_strictChangePointFinset hτ m.succ)) =
      fun ω j ↦ ω (m, j.1) from funext fun ω ↦ subblock_obs hτ m ω,
    multiSegmentMeasure_def, Measure.map_infinitePi_infinitePi_of_inj (fun _ _ h ↦ Fin.ext
    (Prod.mk.inj h).2), ← infPi_eq_mcConst ν, Measure.map_infinitePi_infinitePi_of_inj
    Fin.val_injective]
private lemma meas_ks_seq (Q : Measure ℝ) (k : ℕ) : Measurable (fun x : ℕ →
    ℝ ↦ kolmogorovSmirnovDist
    (empiricalMeasure x k : Measure ℝ) Q) := by
  have heq : (fun x : ℕ →
    ℝ ↦ kolmogorovSmirnovDist (empiricalMeasure x k : Measure ℝ) Q) = (fun w : Fin (k + 1) → ℝ ↦
      kolmogorovSmirnovDist (empiricalMeasureOfFintype w : Measure ℝ) Q) ∘ (fun x (i : Fin (k +
        1)) ↦ x i.1) := by
    ext x; dsimp only [Function.comp_apply]; congr 1; rw [empiricalMeasure_toMeasure,
      empiricalMeasureOfFintype_toMeasure, Fintype.card_fin, ← Finset.smul_sum, ← Finset.smul_sum]
    exact congrArg _ (Fin.sum_univ_eq_sum_range _ (k + 1)).symm
  rw [heq]; exact (measurable_kolmogorovSmirnovDist_empiricalMeasureOfFintype Q).comp
    (Measurable.of_eval fun i ↦ measurable_pi_apply i.1)
private lemma ae_tendsto_ks {K₀ : ℕ} (μ : Fin (K₀ + 1) →
    Measure ℝ) [∀ m, IsProbabilityMeasure (μ m)] (m : Fin (K₀ +
    1)) : ∀ᵐ ω ∂multiSegmentMeasure μ,
      Tendsto (fun k : ℕ ↦ kolmogorovSmirnovDist (empiricalMeasure (fun r ↦ ω (m, r)) k : Measure ℝ)
    (μ m)) atTop (𝓝 0) := by
  let proj : MultiSegmentSample K₀ → (ℕ → ℝ) := fun ω r ↦ ω (m, r)
  have hproj : Measurable proj := Measurable.of_eval fun r ↦ measurable_pi_apply (m, r)
  have hae := tendsto_kolmogorovSmirnovDist_infinitePi_ae (μ m)
  rw [← (show (multiSegmentMeasure μ).map proj = Measure.infinitePi fun _ : ℕ ↦ μ m by
    rw [multiSegmentMeasure_def]
    exact Measure.map_infinitePi_infinitePi_of_inj fun _ _ h ↦ (Prod.mk.inj h).2)] at hae
  exact (ae_map_iff hproj.aemeasurable (measurableSet_tendsto (𝓝 0) (meas_ks_seq (μ m)))).mp hae
private lemma iSup_seg_eq_ks {n K₀ : ℕ} {τ : ℕ → Fin K₀ →
    ℕ} (hτ : τ n ∈ strictChangePointFinset n K₀) (m : Fin (K₀ +
    1)) (Q : Measure ℝ) (ω : MultiSegmentSample K₀) (hlen : 1 ≤
      extendEndpoints n (τ n) m.succ - extendEndpoints n (τ n) m.castSucc) :
    (⨆ u : ℝ, |segmentEmpiricalCdf (fun i ↦ multiSegmentObs τ n i ω)
      (extendEndpoints n (τ n) m.castSucc) (extendEndpoints n (τ n) m.succ) u - cdf Q u|)
      = kolmogorovSmirnovDist (empiricalMeasure (fun r ↦ ω (m, r)) (extendEndpoints n (τ n) m.succ -
        extendEndpoints n (τ n) m.castSucc - 1) :
        Measure ℝ) Q := by
  set a := extendEndpoints n (τ n) m.castSucc; set b := extendEndpoints n (τ n) m.succ
  have hb : b ≤ n :=
    extendEndpoints_le_of_mem_strictChangePointFinset hτ m.succ; have _ : NeZero (b - a) :=
      ⟨by omega⟩
  rw [iSup_abs_segmentEmpiricalCdf_sub_cdf_eq_kolmogorovSmirnovDist _ hb Q]; congr 1
  rw [subblock_obs hτ m ω, empiricalMeasure_toMeasure, empiricalMeasureOfFintype_toMeasure,
    Fintype.card_fin, ← Finset.smul_sum, ← Finset.smul_sum, show b - a - 1 + 1 = b - a by omega]
  exact congrArg _ (Fin.sum_univ_eq_sum_range (fun r ↦ Measure.dirac (ω (m, r))) (b - a))
private lemma sum_mul_segCdf {n M : ℕ} (x : Fin n → ℝ) {t : Fin (M + 1) → ℕ} {a b : ℕ} (ht :
    Monotone t) (h0 : t 0 = a) (hlast : t (Fin.last M) = b) (u : ℝ) : (∑ j : Fin M, ((t j.succ -
    t j.castSucc : ℕ) : ℝ) * segmentEmpiricalCdf x (t j.castSucc) (t j.succ) u) =
      ((b - a : ℕ) : ℝ) * segmentEmpiricalCdf x a b
    u := by
  induction M generalizing b with | zero => simp [h0.symm.trans hlast] | succ M ih =>
    rw [Fin.sum_univ_castSucc]; simp_rw [show ∀ j : Fin M, j.castSucc.succ = j.succ.castSucc from
      fun _ ↦ rfl]; rw [ih (fun _ _ h ↦ ht (Fin.castSucc_le_castSucc_iff.mpr h)) h0 rfl, show
      (Fin.last M).succ =
        Fin.last (M + 1) from Fin.ext (by simp), hlast, ← mul_segmentEmpiricalCdf_split x (h0 ▸ ht
      (Fin.zero_le _)) (hlast ▸ ht (Fin.le_last _)) u]
private lemma bddAbove_segCdf {n : ℕ} (x : Fin n → ℝ) (a : ℕ) {b : ℕ} (hb : b ≤ n) (Q : Measure ℝ) :
    BddAbove (Set.range fun u : ℝ ↦ |segmentEmpiricalCdf x a b u - cdf Q u|) :=
  ⟨2, fun _ ⟨u, hu⟩ ↦ hu ▸ abs_sub_le_iff.mpr
    ⟨(by linarith [segmentEmpiricalCdf_le_one x (k := a) hb u, cdf_nonneg Q u]),
     (by linarith [segmentEmpiricalCdf_nonneg x a b u, cdf_le_one Q u])⟩⟩
private lemma cdf_finsetSum_smul {ι : Type*} [Fintype ι] (w : ι → ℝ) (hw0 : ∀ i, 0 ≤ w i) (μ : ι →
    Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] [IsProbabilityMeasure (∑ i : ι,
      ENNReal.ofReal (w i) • μ i)] (u : ℝ) : cdf (∑ i : ι,
    ENNReal.ofReal (w i) • μ i) u = ∑ i : ι, w i * cdf (μ i) u := by
  rw [cdf_eq_real, measureReal_def, sum_measure_apply, ENNReal.toReal_sum fun i _ ↦ by
    rw [_root_.smul_apply]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top (μ i) _)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [_root_.smul_apply, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (hw0 i), ← measureReal_def, ← cdf_eq_real]
private lemma unitUnif_eq : unitUniformMeasure = intervalUniform 0 1 :=
  (by rw [unitUniformMeasure_def, intervalUniform_def]; norm_num)
private lemma cdf_half_add {a b : ℝ} (hab : a < b) (u : ℝ) :
    cdf (ENNReal.ofReal (1 / 2) • intervalUniform a b +
      ENNReal.ofReal (1 / 2) • unitUniformMeasure) u =
      (1 / 2) * min 1 (max 0 ((u - a) / (b - a))) + (1 / 2) * min 1 (max 0 u) := by
  have _ := isProbabilityMeasure_intervalUniform hab
  have _ : IsProbabilityMeasure (ENNReal.ofReal (1 / 2) • intervalUniform a b +
    ENNReal.ofReal (1 / 2) • unitUniformMeasure) := ⟨by
    rw [add_apply, _root_.smul_apply, _root_.smul_apply, measure_univ, measure_univ]
    simp only [smul_eq_mul, mul_one, ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2)]; norm_num⟩
  simp only [cdf_eq_real, measureReal_def, add_apply, _root_.smul_apply, smul_eq_mul]
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)), ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num), ← measureReal_def, ← measureReal_def,
    ← cdf_eq_real, ← cdf_eq_real, cdf_intervalUniform hab, unitUnif_eq, cdf_intervalUniform
    zero_lt_one]; congr 2; congr 2; ring
/-- General `IsConsistentChangeGrid` verification for `multiSegmentObs` with weights `w`. -/
theorem isConsistentChangeGrid_multiSegmentObs {K₀ : ℕ} (μ : Fin (K₀ + 1) → Measure ℝ)
    [∀ m, IsProbabilityMeasure (μ m)] {τ : ℕ → Fin K₀ → ℕ} {w : Fin (K₀ + 1) → ℝ}
    (hw0 : ∀ m, 0 ≤ w m) (hw_sum : ∑ m : Fin (K₀ + 1), w m = 1)
    (hτ_mem : ∀ n, K₀ < n → τ n ∈ strictChangePointFinset n K₀)
    (hgap : Tendsto (fun n ↦ minSegmentGap n (τ n)) atTop atTop)
    (hw_lim : ∀ m : Fin (K₀ + 1), Tendsto (fun n : ℕ ↦ ((extendEndpoints n (τ n) m.succ -
      extendEndpoints n (τ n) m.castSucc : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 (w m))) :
    IsConsistentChangeGrid (multiSegmentMeasure μ) (fun _ ↦ K₀) τ (multiSegmentObs τ)
      (fun _ m ↦ μ m) (∑ m : Fin (K₀ + 1), ENNReal.ofReal (w m) • μ m) := by
  let F : Measure ℝ := ∑ m : Fin (K₀ + 1), ENNReal.ofReal (w m) • μ m
  have _ : IsProbabilityMeasure F :=
    ⟨by dsimp [F]; rw [sum_measure_apply]; simp only [_root_.smul_apply,
    smul_eq_mul, measure_univ, mul_one]; rw [← ENNReal.ofReal_sum_of_nonneg fun m _ ↦ hw0 m, hw_sum,
    ENNReal.ofReal_one]⟩; refine ⟨inferInstance, hgap, ?_, ⟨0, fun _ _ ↦ ?_⟩⟩
  · filter_upwards [ae_all_iff.mpr fun m ↦ ae_tendsto_ks μ m] with ω hω_s
    have hω (m : Fin (K₀ +
      1)) : Tendsto (fun n : ℕ ↦ ⨆ u : ℝ,
        |segmentEmpiricalCdf (fun i ↦ multiSegmentObs τ n i ω) (extendEndpoints n (τ
        n) m.castSucc) (extendEndpoints n (τ n) m.succ) u - cdf (μ m) u|) atTop (𝓝 0) :=
      ((hω_s m).comp (f :=
        fun n ↦ extendEndpoints n (τ n) m.succ - extendEndpoints n (τ n) m.castSucc -
          1) (tendsto_atTop.mpr
        fun B ↦ (tendsto_atTop.mp hgap (B + 1)).mono fun n hn ↦ by
          have := minSegmentGap_le_sub n (τ n) m; omega)).congr' (by
        filter_upwards [eventually_gt_atTop K₀, tendsto_atTop.mp hgap 1] with n hnK hngap
        exact (iSup_seg_eq_ks (hτ_mem n hnK) m (μ m) ω (hngap.trans (minSegmentGap_le_sub n (τ n)
          m))).symm); rw [Metric.tendstoUniformly_iff]; intro ε hε
    let δ : ℝ := ε / (2 * ((K₀ + 1 : ℕ) : ℝ)); have hδ : 0 < δ := div_pos hε (by positivity)
    filter_upwards [eventually_gt_atTop K₀, tendsto_atTop.mp hgap 1, eventually_all.mpr fun m ↦ (hω
      m).eventually (Iio_mem_nhds hδ), eventually_all.mpr fun m ↦ ((hw_lim m).eventually
      (Metric.ball_mem_nhds (w m) hδ)).mono fun _ hn ↦ by simpa [Real.dist_eq] using hn] with n hnK
      hngap hks hw_n u
    have hτ := hτ_mem n hnK; have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hfull : segmentEmpiricalCdf (fun i ↦ multiSegmentObs τ n i ω) 0 n u =
      ∑ m : Fin (K₀ + 1), (((extendEndpoints n (τ n) m.succ - extendEndpoints n
        (τ n) m.castSucc : ℕ) : ℝ) / n) * segmentEmpiricalCdf (fun i ↦ multiSegmentObs τ n i ω)
          (extendEndpoints n (τ n) m.castSucc) (extendEndpoints n
        (τ n) m.succ) u := by
      have hsp := sum_mul_segCdf (fun i ↦ multiSegmentObs τ n i ω)
        (mem_strictChangePointFinset_of_one_le_minSegmentGap hngap).2.1.monotone
        (extendEndpoints_zero n (τ n)) (extendEndpoints_last n (τ n)) u
      rw [Nat.sub_zero] at hsp; apply mul_left_cancel₀ hn_pos.ne'; rw [← hsp, Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ ↦ by rw [← mul_assoc, mul_div_cancel₀ _ hn_pos.ne']
    rw [Real.dist_eq, abs_sub_comm, hfull, cdf_finsetSum_smul w hw0 μ u, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans_lt ((Finset.sum_lt_sum_of_nonempty
      Finset.univ_nonempty fun m _ ↦ ?_ : _ < ∑ _m : Fin (K₀ + 1), 2 * δ).trans_eq ?_)
    · set r_m := ((extendEndpoints n (τ n) m.succ - extendEndpoints n (τ n) m.castSucc : ℕ) : ℝ) / n
      have hr0 : 0 ≤ r_m := div_nonneg (Nat.cast_nonneg _) hn_pos.le
      have hr1 : r_m ≤ 1 := (div_le_one hn_pos).mpr (by have :=
        extendEndpoints_le_of_mem_strictChangePointFinset hτ m.succ; exact_mod_cast
        (by omega))
      have hF := abs_lt.mp ((le_ciSup (bddAbove_segCdf _ _
        (extendEndpoints_le_of_mem_strictChangePointFinset hτ m.succ) (μ m)) u).trans_lt
        (hks m)); have hw := abs_lt.mp (hw_n m)
      exact abs_lt.mpr ⟨(by nlinarith [cdf_nonneg (μ m) u, cdf_le_one (μ m) u]),
        (by nlinarith [cdf_nonneg (μ m) u, cdf_le_one (μ m) u])⟩
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      dsimp [δ]; field_simp
  · rw [← (show (Finset.univ : Finset (Fin (K₀ + 1))).centerMass w (fun m : Fin (K₀ + 1) ↦ (cdf (μ
        m) : ℝ → ℝ)) = (cdf F : ℝ → ℝ) by
      ext u; rw [Finset.centerMass, hw_sum, inv_one, one_smul, Finset.sum_apply]
      simp only [Pi.smul_apply, smul_eq_mul]; exact (cdf_finsetSum_smul w hw0 μ u).symm)]
    exact Finset.centerMass_mem_convexHull (Finset.univ : Finset (Fin (K₀ + 1))) (w := w) (fun m _ ↦
      hw0 m) (by rw [hw_sum]; exact zero_lt_one) fun m _ ↦ Set.mem_range_self m
/-! ### 2. Concrete 2-Change-Point and 1-Change-Point Continuous-CDF Models -/
private lemma half_add_one {μ₁ μ₂ : Measure ℝ} {s : Set ℝ} (h1 : μ₁ s = 1) (h2 : μ₂ s = 1) :
    (ENNReal.ofReal (1 / 2) • μ₁ + ENNReal.ofReal (1 / 2) • μ₂) s = 1 := by
  rw [add_apply, _root_.smul_apply, _root_.smul_apply, h1, h2]; simp only [smul_eq_mul, mul_one, ←
    ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)]; norm_num
private lemma fin3_third_one {μ : Fin 3 → Measure ℝ} {s : Set ℝ} (h : ∀ m, μ m s = 1) : (∑ m : Fin
    3, ENNReal.ofReal (1 / 3) • μ m) s = 1 := by
  rw [sum_measure_apply]; simp only [_root_.smul_apply, smul_eq_mul, h, mul_one, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin]
  rw [show (3 : ℕ) • ENNReal.ofReal (1 / 3) = ENNReal.ofReal ((3 : ℕ) * (1 / 3 : ℝ)) by
    rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by norm_num)]]; norm_num
private lemma tendsto_prop_div {a : ℕ → ℕ} {d c : ℝ} (hd : 0 < d) (hbnd : ∀ n : ℕ, 1 ≤ n → |(a n :
    ℝ) - (n : ℝ) / d| ≤ c) : Tendsto (fun n : ℕ ↦ (a n : ℝ) / (n : ℝ)) atTop (𝓝 (1 / d)) := by
  rw [Metric.tendsto_atTop]; intro ε hε; obtain ⟨N, hN⟩ := exists_nat_gt ((c + 1) / ε)
  refine ⟨max 1 N, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := (le_max_left 1 N).trans hn; have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  rw [Real.dist_eq, show (a n : ℝ) / n - 1 / d = ((a n : ℝ) - n / d) / n by
    field_simp [hn_pos.ne', hd.ne'], abs_div, abs_of_pos hn_pos]
  have hNn : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_max_right 1 N).trans hn
  exact (div_le_div_of_nonneg_right (hbnd n hn1) hn_pos.le).trans_lt
    ((div_lt_iff₀ hn_pos).mpr (by linarith [(div_lt_iff₀ hε).mp (hN.trans_le hNn)]))
private lemma hw_lim_of_bounds {K : ℕ} {τ : ℕ → Fin K → ℕ} (d : ℕ) (hd : 0 < d)
    (hb : ∀ n (m : Fin (K + 1)), n / d ≤
      extendEndpoints n (τ n) m.succ - extendEndpoints n (τ n) m.castSucc ∧
      extendEndpoints n (τ n) m.succ - extendEndpoints n (τ n) m.castSucc ≤
        n / d + d) (m : Fin (K + 1)) :
    Tendsto (fun n : ℕ ↦ ((extendEndpoints n (τ n) m.succ -
      extendEndpoints n (τ n) m.castSucc : ℕ) : ℝ) / (n : ℝ)) atTop
      (𝓝 (1 / (d : ℝ))) := tendsto_prop_div (by exact_mod_cast hd) (c := d) fun n _ ↦ by
  have hlt : n ≤ d * (n / d) + d := (by have := Nat.mod_lt n hd; have := Nat.div_add_mod n d; omega)
  have h1a : (d : ℝ) * ((n / d : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.mul_div_le n d
  have h1b : (n : ℝ) ≤ (d : ℝ) * ((n / d : ℕ) : ℝ) + d := by exact_mod_cast hlt
  have h2 : ((n / d : ℕ) : ℝ) ≤
    ((extendEndpoints n (τ n) m.succ - extendEndpoints n (τ n) m.castSucc : ℕ) : ℝ) ∧
      ((extendEndpoints n (τ n) m.succ - extendEndpoints n (τ n) m.castSucc : ℕ) : ℝ) ≤
        ((n / d : ℕ) : ℝ) + d :=
    ⟨by exact_mod_cast (hb n m).1, by exact_mod_cast (hb n m).2⟩
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hnd := div_mul_cancel₀ (n : ℝ) (by linarith : (d : ℝ) ≠ 0)
  have hlo : (n : ℝ) / (d : ℝ) - d ≤ ((n / d : ℕ) : ℝ) :=
    (by rw [sub_le_iff_le_add, div_le_iff₀ (by linarith)]; nlinarith)
  have hhi : ((n / d : ℕ) : ℝ) ≤ (n : ℝ) / (d : ℝ) := by rw [le_div_iff₀ (by linarith)]; linarith
  exact abs_sub_le_iff.mpr ⟨(by linarith), (by linarith)⟩
private lemma adjDist_ge_mid {μ₁ μ₂ F : Measure ℝ} [IsProbabilityMeasure F]
    (hcont₁ : Continuous (cdf μ₁)) (hcont₂ :
    Continuous (cdf μ₂)) {c d : ℝ} (hc : 0 ≤ c) (hpt : ∀ u ∈ Set.Icc (1 / 4 : ℝ) (3 / 4), c ≤ (cdf
    μ₁ u - cdf μ₂ u) ^ 2) (hmass : d ≤ cdf F (3 / 4) - cdf F (1 / 4)) : c * d ≤ adjacentCdfSqDist μ₁
    μ₂ F := by
  rw [adjacentCdfSqDist_def]; have hsub : Set.Icc (1 / 4 : ℝ) (3 / 4) ⊆ Set.Icc (0 : ℝ) 1 :=
    Set.Icc_subset_Icc (by norm_num) (by norm_num)
  have hint : IntegrableOn (fun u ↦ (cdf μ₁ u - cdf μ₂ u) ^ 2) (Set.Icc (0 : ℝ) 1) F := ((hcont₁.sub
    hcont₂).pow 2).continuousOn.integrableOn_compact isCompact_Icc
  have h1 := setIntegral_mono_on (integrableOn_const (measure_ne_top _ _)) (hint.mono_set hsub)
    measurableSet_Icc hpt
  have h2 := setIntegral_mono_set hint (ae_of_all _ fun _ ↦ sq_nonneg _) hsub.eventuallySubset
  have hIcc : cdf F (3 / 4) - cdf F (1 / 4) ≤ F.real (Set.Icc (1 / 4) (3 / 4)) := by
    have hle := (measureReal_mono (μ := F) (show Set.Iic (3 / 4 : ℝ) ⊆ Set.Iic (1 / 4) ∪
      Set.Icc (1 / 4) (3 / 4) from fun x hx ↦ (le_total x (1 / 4)).imp id fun h ↦ ⟨h, hx⟩)).trans
      (measureReal_union_le _ _); rw [← cdf_eq_real, ← cdf_eq_real] at hle; linarith
  rw [setIntegral_const, smul_eq_mul] at h1
  nlinarith [mul_le_mul_of_nonneg_left (hmass.trans hIcc) hc]
private lemma clamp_diff_mid {u : ℝ} (hu : u ∈ Set.Icc (1 / 4 : ℝ) (3 / 4)) : 1 / 2 ≤ min 1 (max 0
    (2 * u)) - min 1 (max 0 (2 * u - 1)) := by
  simp only [min_def, max_def]; split_ifs <;> linarith [hu.1, hu.2]
private lemma unitUnif_Icc : unitUniformMeasure (Set.Icc (0 : ℝ) 1) = 1 :=
  (by rw [unitUniformMeasure_def, Measure.restrict_apply measurableSet_Icc, Set.inter_self,
    Real.volume_Icc]; norm_num)
/-- Segment laws `μ_0 = μ_2 = ½ U[0, ½] + ½ U[0, 1]`, `μ_1 = ½ U[½, 1] + ½ U[0, 1]`. -/
def twoChangeMu (m : Fin 3) : Measure ℝ :=
  if m.1 = 1 then ENNReal.ofReal (1 / 2) • intervalUniform (1 / 2) 1 +
    ENNReal.ofReal (1 / 2) • unitUniformMeasure
  else ENNReal.ofReal (1 / 2) • intervalUniform 0 (1 / 2) +
    ENNReal.ofReal (1 / 2) • unitUniformMeasure
instance instIsProbabilityMeasureTwoChangeMu (m : Fin 3) : IsProbabilityMeasure (twoChangeMu m) :=
  by have _ := isProbabilityMeasure_intervalUniform (by norm_num : (0 : ℝ) < 1 / 2)
     have _ := isProbabilityMeasure_intervalUniform (by norm_num : (1 / 2 : ℝ) < 1)
     refine ⟨?_⟩; dsimp [twoChangeMu]; split_ifs <;> exact half_add_one measure_univ measure_univ
/-- Limiting mixture distribution `F := ∑_{m : Fin 3} (1/3) μ_m` of the 2-change-point model. -/
def twoChangeF : Measure ℝ := ∑ m : Fin 3, ENNReal.ofReal (1 / 3) • twoChangeMu m
instance instIsProbabilityMeasureTwoChangeF : IsProbabilityMeasure twoChangeF :=
  ⟨fin3_third_one fun _ ↦ measure_univ⟩
/-- True change-point sequence `τ(n) := ![n / 3, 2 * (n / 3)]` for the 2-change-point model. -/
def twoChangePoints (n : ℕ) : Fin 2 → ℕ := ![n / 3, 2 * (n / 3)]
/-- Triangular-array observations `X_{n, i}` of the 2-change-point model. -/
def twoChangeObs : ∀ n, Fin n → MultiSegmentSample 2 → ℝ := multiSegmentObs twoChangePoints
/-- Underlying probability measure on `MultiSegmentSample 2` for the 2-change-point model. -/
def twoChangeMeasure : Measure (MultiSegmentSample 2) := multiSegmentMeasure twoChangeMu
instance instIsProbabilityMeasureTwoChange : IsProbabilityMeasure twoChangeMeasure :=
  (by dsimp [twoChangeMeasure]; infer_instance)
/-- Segment probability laws `(μ_0, μ_1) = (U[0, 1/2], U[1/2, 1])` for the 1-change-point model. -/
def oneChangeMu (m : Fin 2) : Measure ℝ :=
    if m.1 = 0 then intervalUniform 0 (1 / 2) else intervalUniform (1 / 2) 1
instance instIsProbabilityMeasureOneChangeMu (m : Fin 2) : IsProbabilityMeasure (oneChangeMu m) :=
  by dsimp [oneChangeMu]; split_ifs <;> exact isProbabilityMeasure_intervalUniform (by norm_num)
/-- True change-point sequence `τ(n) := ![n / 2]` for the 1-change-point model. -/
def oneChangePoints (n : ℕ) : Fin 1 → ℕ := ![n / 2]
/-- Triangular-array observations `X_{n, i}` of the 1-change-point model. -/
def oneChangeObs : ∀ n, Fin n → MultiSegmentSample 1 → ℝ := multiSegmentObs oneChangePoints
/-- Underlying probability measure on `MultiSegmentSample 1` for the 1-change-point model. -/
def oneChangeMeasure : Measure (MultiSegmentSample 1) := multiSegmentMeasure oneChangeMu
instance instIsProbabilityMeasureOneChange : IsProbabilityMeasure oneChangeMeasure :=
  (by dsimp [oneChangeMeasure]; infer_instance)
private lemma cdf_two0 (u : ℝ) : cdf (twoChangeMu 0) u = (1 / 2) * min 1 (max 0 (2 * u)) + (1 / 2) *
    min 1 (max 0 u) := by
  simpa [twoChangeMu, show (2 : ℝ) * u = (u - 0) / (1 / 2 - 0) by ring] using
    cdf_half_add (by norm_num : (0 : ℝ) < 1 / 2) u
private lemma cdf_two1 (u : ℝ) : cdf (twoChangeMu 1) u =
    (1 / 2) * min 1 (max 0 (2 * u - 1)) + (1 / 2) *
    min 1 (max 0 u) := by
  simpa [twoChangeMu, show 2 * u - 1 = (u - 1 / 2) / (1 - 1 / 2) by ring] using
    cdf_half_add (by norm_num : (1 / 2 : ℝ) < 1) u
private lemma twoPts_mem (n : ℕ) (hn : 2 < n)
    : twoChangePoints n ∈ strictChangePointFinset n 2 := by
  refine mem_strictChangePointFinset_iff.mpr ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [twoChangePoints] at hij ⊢; omega
  · fin_cases i <;> simp [twoChangePoints] <;> omega
private lemma two_seg_bounds (n : ℕ) (m : Fin 3) :
    let d := extendEndpoints n (twoChangePoints n) m.succ -
      extendEndpoints n (twoChangePoints n) m.castSucc; n / 3 ≤ d ∧ d ≤ n / 3 + 3 := by
  fin_cases m <;> [change n / 3 ≤ n / 3 - 0 ∧ n / 3 - 0 ≤ n / 3 + 3;
    change n / 3 ≤ 2 * (n / 3) - n / 3 ∧ 2 * (n / 3) - n / 3 ≤ n / 3 + 3;
    (change n / 3 ≤ extendEndpoints n (twoChangePoints n) (Fin.last 3) - 2 * (n / 3) ∧
      extendEndpoints n (twoChangePoints n) (Fin.last 3) -
      2 * (n / 3) ≤ n / 3 + 3; rw [extendEndpoints_last])] <;> omega
private lemma tendsto_gap_two : Tendsto (fun n ↦ minSegmentGap n (twoChangePoints n)) atTop atTop :=
  tendsto_atTop.mpr fun B ↦ (eventually_ge_atTop (3 * B)).mono fun n hn ↦ le_trans (by omega : B ≤
    n / 3) (by rw [minSegmentGap_def, Finset.le_inf'_iff]; exact fun m _ ↦ (two_seg_bounds n m).1)
private lemma tendsto_two_div_gap :
    Tendsto (fun n : ℕ ↦ (2 : ℝ) / (minSegmentGap n (twoChangePoints n) : ℝ)) atTop
    (𝓝 0) := by
  simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := (2 : ℝ))).mul
    (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp tendsto_gap_two))
/-- Standing assumptions and row-wise mutual independence for the 2-change-point model. -/
theorem twoChangeModel_assumptions :
    (∀ n, 2 < n → iIndepFun (fun i : Fin n ↦ twoChangeObs n i) twoChangeMeasure) ∧
    IsMultiChangeRegenerative twoChangeMeasure (fun _ ↦ 2) twoChangePoints twoChangeObs
      (fun _ m ↦ Kernel.const ℝ (twoChangeMu m)) (fun _ m ↦ twoChangeMu m) 1 (Real.exp 1) ∧
    IsConsistentChangeGrid twoChangeMeasure (fun _ ↦ 2) twoChangePoints twoChangeObs
      (fun _ m ↦ twoChangeMu m) twoChangeF ∧
    IsIdentifiableChangeDist (fun _ ↦ 2) (fun _ m ↦ twoChangeMu m) twoChangeF (1 / 64) := by
  have hsupp (m : Fin 3) : twoChangeMu m (Set.Icc (0 : ℝ) 1) = 1 := by
    dsimp [twoChangeMu]; split_ifs <;> [exact half_add_one (intervalUniform_Icc_unit (by norm_num)
      (by norm_num) le_rfl) unitUnif_Icc; exact half_add_one (intervalUniform_Icc_unit le_rfl
      (by norm_num) (by norm_num)) unitUnif_Icc]
  have hcont (m : Fin 3) : Continuous (cdf (twoChangeMu m)) := by
    fin_cases m <;> [change Continuous (cdf (twoChangeMu 0));
      change Continuous (cdf (twoChangeMu 1));
      change Continuous (cdf (twoChangeMu 0))] <;> [rw [funext cdf_two0]; rw [funext cdf_two1];
      rw [funext cdf_two0]] <;> fun_prop
  have hadj : 1 / 64 ≤ adjacentCdfSqDist (twoChangeMu 0) (twoChangeMu 1) twoChangeF := by
    refine le_trans (by norm_num : (1 / 64 : ℝ) ≤ (1 / 16) * (1 / 4))
      (adjDist_ge_mid (hcont 0) (hcont 1) (by norm_num) (fun u hu ↦ ?_) ?_)
    · rw [cdf_two0, cdf_two1]; nlinarith [clamp_diff_mid hu]
    · have hF (u : ℝ) : cdf twoChangeF u =
      (2 / 3) * cdf (twoChangeMu 0) u + (1 / 3) * cdf (twoChangeMu 1) u := by
        have _ : IsProbabilityMeasure (∑ m : Fin 3, ENNReal.ofReal (1 / 3) • twoChangeMu m) :=
          instIsProbabilityMeasureTwoChangeF
        change cdf (∑ m : Fin 3, ENNReal.ofReal (1 / 3) • twoChangeMu m) u = _
        rw [cdf_finsetSum_smul (fun _ : Fin 3 ↦ (1 / 3 : ℝ)) (fun _ ↦ by norm_num) twoChangeMu u,
          Fin.sum_univ_three, show twoChangeMu 2 = twoChangeMu 0 from rfl]; ring
      rw [hF, hF, cdf_two0, cdf_two1, cdf_two0, cdf_two1]; norm_num
  have hne01 : cdf (twoChangeMu 0) ≠ cdf (twoChangeMu 1) := fun h ↦ by
    have hv := congrArg (fun f : StieltjesFunction ℝ ↦ f (1 / 2)) h; rw [cdf_two0, cdf_two1] at hv
    norm_num at hv
  refine ⟨fun n hn ↦ iIndepFun_multiSegmentObs twoChangeMu (twoPts_mem n hn),
    isMultiChangeRegenerative_multiSegmentObs twoChangeMu twoPts_mem,
    isConsistentChangeGrid_multiSegmentObs twoChangeMu (w := fun _ ↦ 1 / 3) (fun _ ↦ by norm_num)
      (by norm_num [Fin.sum_univ_three]) twoPts_mem tendsto_gap_two
      (fun m ↦ by simpa using hw_lim_of_bounds 3 (by omega) two_seg_bounds m),
    by norm_num, fin3_third_one hsupp, fun _ m ↦ ⟨hcont m, hsupp m⟩, fun _ r ↦ by
      fin_cases r; exacts [hne01, hne01.symm], fun _ r ↦ by
      fin_cases r; · exact hadj
      · change 1 / 64 ≤ adjacentCdfSqDist (twoChangeMu 1) (twoChangeMu 0) twoChangeF
        rw [adjacentCdfSqDist_def, setIntegral_congr_fun measurableSet_Icc fun u _ ↦ show
          (cdf (twoChangeMu 1) u - cdf (twoChangeMu 0) u) ^ 2 =
            (cdf (twoChangeMu 0) u - cdf (twoChangeMu 1) u) ^ 2 by ring,
          ← adjacentCdfSqDist_def]; exact hadj⟩
private lemma cdf_one0 (u : ℝ) : cdf (oneChangeMu 0) u = min 1 (max 0 (2 * u)) :=
  (by change cdf (intervalUniform 0 (1 / 2)) u =
    _; rw [cdf_intervalUniform (by norm_num)]; congr 2; ring)
private lemma cdf_one1 (u : ℝ) : cdf (oneChangeMu 1) u = min 1 (max 0 (2 * u - 1)) :=
  (by change cdf (intervalUniform (1 / 2) 1) u =
    _; rw [cdf_intervalUniform (by norm_num)]; congr 2; ring)
private lemma onePts_mem (n : ℕ) (hn : 1 < n) : oneChangePoints n ∈ strictChangePointFinset n 1 :=
  mem_strictChangePointFinset_iff.mpr ⟨fun i j h ↦ by fin_cases i; fin_cases j; simp at h,
    fun i ↦ by fin_cases i; simp [oneChangePoints]; omega⟩
private lemma one_seg_bounds (n : ℕ) (m : Fin 2) :
    let d := extendEndpoints n (oneChangePoints n) m.succ -
      extendEndpoints n (oneChangePoints n) m.castSucc; n / 2 ≤ d ∧ d ≤ n / 2 + 2 := by
  fin_cases m <;> [change n / 2 ≤ n / 2 - 0 ∧ n / 2 - 0 ≤ n / 2 + 2;
    (change n / 2 ≤ extendEndpoints n (oneChangePoints n) (Fin.last 2) - n / 2 ∧
      extendEndpoints n (oneChangePoints n) (Fin.last 2) - n / 2 ≤
      n / 2 + 2; rw [extendEndpoints_last])] <;> omega
private lemma tendsto_gap_one : Tendsto (fun n ↦ minSegmentGap n (oneChangePoints n)) atTop atTop :=
  tendsto_atTop.mpr fun B ↦ (eventually_ge_atTop (2 * B)).mono fun n hn ↦ le_trans (by omega : B ≤
    n / 2) (by rw [minSegmentGap_def, Finset.le_inf'_iff]; exact fun m _ ↦ (one_seg_bounds n m).1)
private lemma half_oneChangeMu_eq : (∑ m : Fin 2, ENNReal.ofReal (1 / 2) • oneChangeMu m) =
    unitUniformMeasure := by
  have _ : IsProbabilityMeasure (∑ m : Fin 2, ENNReal.ofReal (1 / 2) • oneChangeMu m) :=
    ⟨by rw [Fin.sum_univ_two]; exact half_add_one measure_univ measure_univ⟩
  apply Measure.eq_of_cdf; ext u; rw [cdf_finsetSum_smul (fun _ : Fin 2 ↦ (1 / 2 : ℝ))
    (fun _ ↦ by norm_num) oneChangeMu u, Fin.sum_univ_two, cdf_one0, cdf_one1, unitUnif_eq,
    cdf_intervalUniform zero_lt_one, show (u - 0) / (1 - 0) = u by ring]
  simp only [min_def, max_def]; split_ifs <;> linarith
/-- Standing assumptions and row-wise mutual independence for the 1-change-point model. -/
theorem oneChangeModel_assumptions :
    (∀ n, 1 < n → iIndepFun (fun i : Fin n ↦ oneChangeObs n i) oneChangeMeasure) ∧
    IsMultiChangeRegenerative oneChangeMeasure (fun _ ↦ 1) oneChangePoints oneChangeObs
      (fun _ m ↦ Kernel.const ℝ (oneChangeMu m)) (fun _ m ↦ oneChangeMu m) 1 (Real.exp 1) ∧
    IsConsistentChangeGrid oneChangeMeasure (fun _ ↦ 1) oneChangePoints oneChangeObs
      (fun _ m ↦ oneChangeMu m) unitUniformMeasure ∧
    IsIdentifiableChangeDist (fun _ ↦ 1) (fun _ m ↦ oneChangeMu m) unitUniformMeasure (1 / 32) := by
  have hcont (m : Fin 2) : Continuous (cdf (oneChangeMu m)) := by
    fin_cases m <;> exact continuous_cdf_intervalUniform (by norm_num)
  have hsupp (m : Fin 2) : oneChangeMu m (Set.Icc (0 : ℝ) 1) = 1 := by
    fin_cases m <;> exact intervalUniform_Icc_unit (by norm_num) (by norm_num) (by norm_num)
  have hadj : 1 / 32 ≤ adjacentCdfSqDist (oneChangeMu 0) (oneChangeMu 1) unitUniformMeasure := by
    refine le_trans (by norm_num : (1 / 32 : ℝ) ≤ (1 / 4) * (1 / 2))
      (adjDist_ge_mid (hcont 0) (hcont 1) (by norm_num) (fun u hu ↦ ?_) ?_)
    · rw [cdf_one0, cdf_one1]; nlinarith [clamp_diff_mid hu]
    · rw [unitUnif_eq, cdf_intervalUniform zero_lt_one, cdf_intervalUniform zero_lt_one]; norm_num
  have hne01 : cdf (oneChangeMu 0) ≠ cdf (oneChangeMu 1) := fun h ↦ by
    have hv := congrArg (fun f : StieltjesFunction ℝ ↦ f (1 / 2)) h; rw [cdf_one0, cdf_one1] at hv
    norm_num at hv
  refine ⟨fun n hn ↦ iIndepFun_multiSegmentObs oneChangeMu (onePts_mem n hn),
    isMultiChangeRegenerative_multiSegmentObs oneChangeMu onePts_mem,
    half_oneChangeMu_eq ▸ isConsistentChangeGrid_multiSegmentObs oneChangeMu (w := fun _ ↦ 1 / 2)
      (fun _ ↦ by norm_num) (by norm_num [Fin.sum_univ_two]) onePts_mem tendsto_gap_one
      (fun m ↦ by simpa using hw_lim_of_bounds 2 (by omega) one_seg_bounds m),
    by norm_num, unitUnif_Icc, fun _ m ↦ ⟨hcont m, hsupp m⟩, fun _ r ↦ by fin_cases r; exact hne01,
    fun _ r ↦ by fin_cases r; exact hadj⟩
/-! ### 3. Counterexample E5: Missing `n⁻¹` Factor and Minimum Segment Length `3` -/
private lemma eq_three_minLen {τ : Fin 1 → ℕ} (hτ : IsMinLenChangePoints 6 1 3 τ) : τ = ![3] := by
  have h0 : 3 ≤ τ 0 - 0 := hτ.2 0; have h1 : 3 ≤ extendEndpoints 6 τ (Fin.last 2) - τ 0 := hτ.2 1
  rw [extendEndpoints_last] at h1; ext i; fin_cases i; simp; omega
private lemma mem_strict1 {n t : ℕ} (ht0 : 0 < t) (htn : t < n) : (![t] : Fin 1 →
    ℕ) ∈ strictChangePointFinset n 1 :=
  mem_strictChangePointFinset_iff.mpr ⟨fun i j h ↦ by fin_cases i; fin_cases j; simp at h,
    fun i ↦ by fin_cases i; exact ⟨ht0, htn⟩⟩
private lemma mem_strict2 {n t₁ t₂ : ℕ} (ht₁ : 0 < t₁) (ht₁₂ : t₁ < t₂) (ht₂ : t₂ < n) :
    (![t₁, t₂] : Fin 2 → ℕ) ∈ strictChangePointFinset n 2 := by
  refine mem_strictChangePointFinset_iff.mpr ⟨fun i j hij ↦ ?_, fun i ↦ by
    fin_cases i <;> simp <;> omega⟩
  fin_cases i <;> fin_cases j <;> first | exact ht₁₂ | exact absurd hij (by decide)
private lemma risk_one {n : ℕ} (x : Fin n → ℝ) (t : ℕ) :
    clusterVarRisk x (![t] : Fin 1 → ℕ) = singleSegmentVar x 0 t + singleSegmentVar x t n := by
  rw [clusterVarRisk_def, betweenClusterVar_def, Fin.sum_univ_two,
    show extendEndpoints n ![t] (0 : Fin 2).castSucc = 0 from rfl,
    show extendEndpoints n ![t] (0 : Fin 2).succ = t from extendEndpoints_castSucc_succ n ![t] 0,
    show extendEndpoints n ![t] (1 : Fin 2).castSucc =
      t from extendEndpoints_castSucc_succ n ![t] 0,
    show extendEndpoints n ![t] (1 : Fin 2).succ = n from extendEndpoints_last n ![t]]
private lemma risk_two {n : ℕ} (x : Fin n → ℝ) (t₁ t₂ : ℕ) :
    clusterVarRisk x (![t₁, t₂] : Fin 2 →
      ℕ) = singleSegmentVar x 0 t₁ + singleSegmentVar x t₁ t₂ + singleSegmentVar x t₂ n := by
  rw [clusterVarRisk_def, betweenClusterVar_def, Fin.sum_univ_three,
    show extendEndpoints n ![t₁, t₂] (0 : Fin 3).castSucc = 0 from rfl,
    show extendEndpoints n ![t₁, t₂] (0 : Fin 3).succ =
      t₁ from extendEndpoints_castSucc_succ n ![t₁, t₂] 0,
    show extendEndpoints n ![t₁, t₂] (1 : Fin 3).castSucc =
      t₁ from extendEndpoints_castSucc_succ n ![t₁, t₂] 0,
    show extendEndpoints n ![t₁, t₂] (1 : Fin 3).succ =
      t₂ from extendEndpoints_castSucc_succ n ![t₁, t₂] 1,
    show extendEndpoints n ![t₁, t₂] (2 : Fin 3).castSucc =
      t₂ from extendEndpoints_castSucc_succ n ![t₁, t₂] 1,
    show extendEndpoints n ![t₁, t₂] (2 : Fin 3).succ = n from extendEndpoints_last n ![t₁, t₂]]
private lemma minLen_three_six : IsMinLenChangePoints 6 1 3 ![3] :=
  ⟨mem_strict1 (by omega) (by omega), fun l ↦ by
    fin_cases l
    · change 3 ≤ 3 - 0; omega
    · change 3 ≤ extendEndpoints 6 ![3] (Fin.last 2) - 3
      rw [extendEndpoints_last]⟩
private lemma optAssign_three_six (x : Fin 6 → ℝ) :
    IsOptimalAssignment 3 x (assignmentOfChangePoints ![3]) :=
  ((isOptimalMinLenChangePoints_iff_assignment x (by omega : 1 ≤ 3)).mp ⟨minLen_three_six, fun τ'
    hτ' ↦ by rw [eq_three_minLen hτ']⟩).2
/-- **Counterexample E5a** (`preprint.tex:548–562`): `nonlinearObj` omits the `n⁻¹` factor. -/
theorem counterexample_optimization_missing_inv_n : let x : Fin 6 → ℝ := ![0, 1, 1, 2, 2, 3]
    let z : Fin 6 → Fin 2 → ℕ := assignmentOfChangePoints ![3]
    IsFeasibleAssignment 6 1 3 z ∧ IsOptimalAssignment 3 x z ∧
    0 < clusterVarRisk x (inducedChangePoints z) ∧
    nonlinearObj x z = 6 * clusterVarRisk x (inducedChangePoints z) ∧
    nonlinearObj x z ≠ clusterVarRisk x (inducedChangePoints z) := by
  dsimp only; set x : Fin 6 → ℝ := ![0, 1, 1, 2, 2, 3]; set z := assignmentOfChangePoints ![3]
  have hz := isFeasibleAssignment_assignmentOfChangePoints minLen_three_six
  have hvar_pos : 0 < clusterVarRisk x ![3] := by rw [risk_one]; simp_rw [singleSegmentVar_def,
    segmentEmpiricalCdf_def, Finset.sum_filter, Fin.sum_univ_six]; norm_num [x]
  have hscale : nonlinearObj x z = 6 * clusterVarRisk x (inducedChangePoints z) := by
    simpa using nonlinearObj_eq_mul_clusterVarRisk x (by omega : 1 ≤ 3) hz
  rw [inducedChangePoints_assignmentOfChangePoints minLen_three_six.1] at hscale ⊢
  exact ⟨hz, optAssign_three_six x, hvar_pos, hscale, by linarith⟩
/-- **Counterexample E5b** (`preprint.tex:548–562`): minimum length `3` excludes `![1]`. -/
theorem counterexample_optimization_minLenThree_strict : let x : Fin 6 → ℝ := ![0, 1, 1, 1, 1, 1]
    ![1] ∈ strictChangePointFinset 6 1 ∧ clusterVarRisk x ![1] = 0 ∧ IsOptimalChangePoints x ![1] ∧
    IsOptimalAssignment 3 x (assignmentOfChangePoints ![3]) ∧ (∀ z : Fin 6 → Fin 2 → ℕ,
      IsFeasibleAssignment 6 1 3 z → 0 < clusterVarRisk x (inducedChangePoints z) ∧
        ¬ IsOptimalChangePoints x (inducedChangePoints z)) := by
  dsimp only; set x : Fin 6 → ℝ := ![0, 1, 1, 1, 1, 1]
  have h1_mem := mem_strict1 (n := 6) (t := 1) (by omega) (by omega)
  have h1_risk : clusterVarRisk x ![1] = 0 := by rw [risk_one]; simp_rw [singleSegmentVar_def,
    segmentEmpiricalCdf_def, Finset.sum_filter, Fin.sum_univ_six]; norm_num [x]
  have h1_opt : IsOptimalChangePoints x ![1] := isOptimalChangePoints_iff.mpr ⟨h1_mem, fun τ' hτ' ↦
    by rw [h1_risk, clusterVarRisk_def, betweenClusterVar_def]; exact Finset.sum_nonneg fun l _ ↦
      mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦
        mul_nonneg (segmentEmpiricalCdf_nonneg x _ _ _)
          (sub_nonneg.mpr (segmentEmpiricalCdf_le_one x
            (extendEndpoints_le_of_mem_strictChangePointFinset hτ' l.succ) _))))⟩
  have h3_pos : 0 < clusterVarRisk x ![3] := by rw [risk_one]; simp_rw [singleSegmentVar_def,
    segmentEmpiricalCdf_def, Finset.sum_filter, Fin.sum_univ_six]; norm_num [x]
  refine ⟨h1_mem, h1_risk, h1_opt, optAssign_three_six x, fun z hz ↦ ?_⟩
  rw [eq_three_minLen (isMinLenChangePoints_inducedChangePoints (by omega) hz)]
  exact ⟨h3_pos, fun hopt ↦ by linarith [(isOptimalChangePoints_iff.mp hopt).2 ![1] h1_mem]⟩
/-! ### 4. Shared Probabilistic and Empirical-CDF Perturbation Helpers -/
private lemma ks_pt_lt_of_not_err {n K₀ : ℕ} {μ : Fin (K₀ + 1) → Measure ℝ} {τ : ℕ → Fin K₀ → ℕ}
    (hτ : τ n ∈ strictChangePointFinset n K₀) {ε : ℝ} {ω : MultiSegmentSample K₀}
      (herr : ¬ ∃ m : Fin (K₀ + 1), ε ≤ ⨆ u : ℝ,
      |segmentEmpiricalCdf (fun i ↦ multiSegmentObs τ n i ω) (extendEndpoints n (τ n) m.castSucc)
        (extendEndpoints n (τ n) m.succ) u - cdf (μ m) u|)
    (m : Fin (K₀ + 1)) (u : ℝ) :
    |segmentEmpiricalCdf (fun i ↦ multiSegmentObs τ n i ω) (extendEndpoints n (τ n) m.castSucc)
      (extendEndpoints n (τ n) m.succ) u - cdf (μ m) u| < ε :=
  (le_ciSup (bddAbove_segCdf _ _ (extendEndpoints_le_of_mem_strictChangePointFinset hτ m.succ)
    (μ m)) u).trans_lt (not_le.mp fun h ↦ herr ⟨m, h⟩)
private lemma tendsto_prob_ks_ge {K₀ : ℕ} (μ : Fin (K₀ + 1) →
    Measure ℝ) [∀ m, IsProbabilityMeasure (μ m)] {τ : ℕ →
    Fin K₀ → ℕ} (hτ_mem : ∀ n, K₀ < n →
      τ n ∈ strictChangePointFinset n K₀) (hgap : Tendsto (fun n ↦ minSegmentGap n (τ n)) atTop
    atTop) {ε : ℝ} (hε : 0 < ε)
      : Tendsto (fun n : ℕ ↦ (multiSegmentMeasure μ).real {ω | ∃ m : Fin (K₀ + 1), ε ≤
    ⨆ u : ℝ, |segmentEmpiricalCdf (fun i ↦ multiSegmentObs τ n i ω)
      (extendEndpoints n (τ n) m.castSucc) (extendEndpoints n (τ n) m.succ) u -
      cdf (μ m) u|}) atTop (𝓝 0) := by
  have hseg (m : Fin (K₀ + 1)) : Tendsto (fun n : ℕ ↦ (multiSegmentMeasure μ).real {ω | ε ≤
    ⨆ u : ℝ, |segmentEmpiricalCdf (fun i ↦
      multiSegmentObs τ n i ω) (extendEndpoints n (τ n) m.castSucc)
        (extendEndpoints n (τ n) m.succ) u - cdf (μ m) u|}) atTop (𝓝 0) := by
    let kFn (n : ℕ) := extendEndpoints n (τ n) m.succ - extendEndpoints n (τ n) m.castSucc - 1
    refine (tendstoInMeasure_iff_measureReal_norm.mp (tendstoInMeasure_of_tendsto_ae (fun n ↦
      ((meas_ks_seq (μ m) (kFn n)).comp (Measurable.of_eval fun r ↦ measurable_pi_apply (m,
      r))).aestronglyMeasurable) ((ae_tendsto_ks μ m).mono fun ω hω ↦ hω.comp (f := kFn)
      (tendsto_atTop.mpr fun B ↦ (tendsto_atTop.mp hgap (B + 1)).mono fun n hn ↦ by
        have := minSegmentGap_le_sub n (τ n) m; dsimp [kFn]; omega))) ε hε).congr' ?_
    filter_upwards [eventually_gt_atTop K₀, tendsto_atTop.mp hgap 1] with n hnK hngap
    congr 1; ext ω; simp only [Set.mem_ofPred_eq, sub_zero, Real.norm_eq_abs, Function.comp_apply]
    rw [abs_of_nonneg (kolmogorovSmirnovDist_nonneg _ _), ← iSup_seg_eq_ks (hτ_mem n hnK) m (μ m) ω
      (hngap.trans (minSegmentGap_le_sub n (τ n) m))]
  have hsum (s : Finset (Fin (K₀ +
    1))) : Tendsto (fun n ↦ ∑ m ∈ s, (multiSegmentMeasure μ).real {ω | ε ≤ ⨆ u : ℝ,
      |segmentEmpiricalCdf (fun i ↦ multiSegmentObs τ n i ω) (extendEndpoints n (τ n) m.castSucc)
        (extendEndpoints n (τ n) m.succ) u - cdf (μ m) u|})
      atTop (𝓝 0) := by
    induction s using Finset.induction_on with | empty => simp | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]; simpa using (hseg a).add ih
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) (hsum Finset.univ)
  rw [show {ω : MultiSegmentSample K₀ | ∃ m : Fin (K₀ + 1), ε ≤
    ⨆ u : ℝ, |segmentEmpiricalCdf (fun i ↦ multiSegmentObs τ n i ω) (extendEndpoints n (τ n)
      m.castSucc) (extendEndpoints n (τ n) m.succ) u - cdf (μ m) u|} =
        ⋃ m : Fin (K₀ + 1), {ω | ε ≤ ⨆ u : ℝ,
      |segmentEmpiricalCdf (fun i ↦ multiSegmentObs τ n i ω) (extendEndpoints n (τ n) m.castSucc)
        (extendEndpoints n (τ n) m.succ) u - cdf (μ m) u|} by
    ext ω; simp]; exact measureReal_iUnion_fintype_le _
private lemma prob_no_block {K₀ : ℕ} (μ : Fin (K₀ + 1) →
    Measure ℝ) [∀ m, IsProbabilityMeasure (μ m)] (m₀ : Fin (K₀ +
    1)) (B m : ℕ) (A : Set ℝ) (hA : MeasurableSet A)
      : MeasurableSet {ω : MultiSegmentSample K₀ | ∀ b : Fin B, ¬ ∀
    j : Fin m, ω (m₀, b.1 * m + j.1) ∈ A} ∧
      (multiSegmentMeasure μ).real {ω : MultiSegmentSample K₀ | ∀ b : Fin B, ¬ ∀ j : Fin m,
    ω (m₀, b.1 * m + j.1) ∈ A} = (1 - (μ m₀).real A ^ m) ^ B := by
  let sel : MultiSegmentSample K₀ → (Fin B × Fin m → ℝ) := fun ω p ↦ ω (m₀, p.1.1 * m + p.2.1)
  have hsel_inj : Function.Injective (fun p : Fin B × Fin m ↦ (m₀, p.1.1 * m + p.2.1)) := by
    intro p₁ p₂ h; have heq : p₁.1.1 * m + p₁.2.1 = p₂.1.1 * m + p₂.2.1 := (Prod.mk.inj h).2
    have hb : p₁.1.1 = p₂.1.1 := by_contra fun hne ↦ by
      rcases lt_or_gt_of_ne hne with hlt | hgt <;> [have := p₁.2.2; have := p₂.2.2] <;>
        nlinarith [Nat.mul_le_mul_right m (Nat.succ_le_of_lt (by omega : _ < _))]
    rw [hb] at heq; exact Prod.ext (Fin.ext hb) (Fin.ext (Nat.add_left_cancel heq))
  let φ := (MeasurableEquiv.curry (Fin B) (Fin m) ℝ) ∘ sel
  have hsel_m : Measurable sel := Measurable.of_eval fun _ ↦ measurable_pi_apply _
  have hφ_m : Measurable φ := (MeasurableEquiv.curry (Fin B) (Fin m) ℝ).measurable.comp hsel_m
  have hmap : (multiSegmentMeasure μ).map φ =
    Measure.infinitePi fun _ : Fin B ↦ Measure.infinitePi fun _ : Fin m ↦
      μ m₀ := by
    rw [show φ = (MeasurableEquiv.curry (Fin B) (Fin m) ℝ) ∘ sel from rfl, ← Measure.map_map
      (MeasurableEquiv.curry (Fin B) (Fin m) ℝ).measurable hsel_m, multiSegmentMeasure_def,
      Measure.map_infinitePi_infinitePi_of_inj (P := fun q : Fin (K₀ + 1) × ℕ ↦ μ q.1) hsel_inj]
    exact Measure.infinitePi_map_curry fun (_ : Fin B) (_ : Fin m) ↦ μ m₀
  let T : Set (Fin m → ℝ) := ((Finset.univ : Finset (Fin m)) : Set (Fin m)).pi fun _ ↦ A
  let U : Set (Fin B → Fin m → ℝ) := ((Finset.univ : Finset (Fin B)) : Set (Fin B)).pi fun _ ↦ Tᶜ
  have hTm : MeasurableSet T := MeasurableSet.pi (Finset.countable_toSet _) fun _ _ ↦ hA
  have hUm : MeasurableSet U := MeasurableSet.pi (Finset.countable_toSet _) fun _ _ ↦ hTm.compl
  have hpre : {ω : MultiSegmentSample K₀ | ∀ b : Fin B, ¬ ∀ j : Fin m, ω (m₀, b.1 * m + j.1) ∈ A} =
    φ ⁻¹' U :=
    (by ext ω; simp [U, T, φ, sel]); refine ⟨hpre ▸ hUm.preimage hφ_m, ?_⟩
  rw [hpre, measureReal_def, ← Measure.map_apply hφ_m hUm, hmap, Measure.infinitePi_pi _ fun _ _ ↦
    hTm.compl]; simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ENNReal.toReal_pow]; congr 1
  rw [← measureReal_def, probReal_compl_eq_one_sub hTm, measureReal_def,
    Measure.infinitePi_pi _ fun _ _ ↦ hA]
  simp [Finset.prod_const, ENNReal.toReal_pow, measureReal_def]
private lemma prob_pi_finset {K₀ : ℕ} (μ : Fin (K₀ + 1) →
    Measure ℝ) [∀ m, IsProbabilityMeasure (μ m)] (S : Finset
    (Fin (K₀ + 1) × ℕ)) (A : (Fin (K₀ + 1) × ℕ) → Set ℝ) (hA : ∀ p ∈ S, MeasurableSet (A p)) :
    MeasurableSet ((S : Set (Fin (K₀ + 1) × ℕ)).pi A) ∧
      (multiSegmentMeasure μ).real ((S : Set (Fin (K₀ + 1) ×
    ℕ)).pi A) = ∏ p ∈ S, (μ p.1).real (A p) :=
  ⟨MeasurableSet.pi S.countable_toSet hA, by rw [measureReal_def, multiSegmentMeasure_def,
    Measure.infinitePi_pi _ hA, ENNReal.toReal_prod]; rfl⟩
private lemma not_tendsto_one_of_bad {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {Good
    Bad Err : ℕ → Set Ω} {c : ℝ} (hc : 0 < c) (hBm : ∀ᶠ n in atTop, MeasurableSet (Bad n)) (hBp : ∀ᶠ
    n in atTop, c ≤ P.real (Bad n)) (hEp : Tendsto (fun n ↦ P.real (Err n)) atTop (𝓝 0)) (hdisj : ∀ᶠ
    n in atTop, ∀ ω, ω ∈ Bad n → ω ∉ Err n → ω ∉ Good n) : ¬ Tendsto (fun n ↦ P.real (Good n)) atTop
    (𝓝 1) := by
  intro hgood; obtain ⟨n, ⟨⟨⟨⟨hm, hp⟩, he⟩, hg⟩, hd⟩⟩ :=
    ((((hBm.and hBp).and (hEp.eventually (Iio_mem_nhds (by linarith : 0 < c / 2)))).and
    (hgood.eventually (Ioi_mem_nhds (by linarith : 1 - c / 2 < 1)))).and hdisj).exists
  have hle := (measureReal_mono (μ := P) (show Good n ⊆ (Bad n)ᶜ ∪ Err n from fun ω hG ↦
    (Classical.em (ω ∈ Err n)).symm.imp (fun hE hB ↦ hd ω hB hE hG) id)).trans
    (measureReal_union_le (Bad n)ᶜ (Err n))
  rw [probReal_compl_eq_one_sub hm] at hle; linarith [Set.mem_Iio.mp he, Set.mem_Ioi.mp hg]
private lemma segCdf_mono {n k l : ℕ} (x : Fin n → ℝ) {u₁ u₂ : ℝ} (h : u₁ ≤ u₂) :
    segmentEmpiricalCdf x k l u₁ ≤ segmentEmpiricalCdf x k l u₂ := by
  rw [segmentEmpiricalCdf_def, segmentEmpiricalCdf_def]; exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> linarith) (inv_nonneg.mpr (Nat.cast_nonneg _))
private lemma segCdf_one {n k l : ℕ} {x : Fin n → ℝ} {u : ℝ} (hkl : k < l) (hl : l ≤ n) (h : ∀ i :
    Fin n, k ≤ i.1 → i.1 < l → x i ≤ u) : segmentEmpiricalCdf x k l u = 1 := by
  apply mul_left_cancel₀ (by exact_mod_cast (Nat.sub_pos_of_lt hkl).ne' : ((l - k : ℕ) : ℝ) ≠ 0)
  rw [mul_one, mul_segmentEmpiricalCdf_eq_sum x hkl.le u,
    Finset.sum_congr rfl fun i hi ↦ show (if x i ≤ u then (1 : ℝ) else
      0) = 1 by simp [h i (Finset.mem_filter.mp hi).2.1 (Finset.mem_filter.mp hi).2.2],
    Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_bij (fun (i : Fin n) _ ↦ i.1) (fun _ hi ↦
      Finset.mem_Ico.mpr (Finset.mem_filter.mp hi).2) (fun _ _ _ _ e ↦ Fin.ext e) (fun m hm ↦ ⟨⟨m,
      (Finset.mem_Ico.mp hm).2.trans_le hl⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Finset.mem_Ico.mp hm⟩, rfl⟩), Nat.card_Ico]
private lemma segCdf_zero {n k l : ℕ} {x : Fin n → ℝ} {u : ℝ} (h : ∀ i : Fin n, k ≤ i.1 → i.1 < l →
    u < x i) : segmentEmpiricalCdf x k l u = 0 := by
  rw [segmentEmpiricalCdf_def, Finset.sum_eq_zero fun i hi ↦ by
    simp [not_le.mpr (h i (Finset.mem_filter.mp hi).2.1 (Finset.mem_filter.mp hi).2.2)], mul_zero]
private lemma sum_Ioc_ge {n : ℕ} (x : Fin n → ℝ) {a b : ℕ} (hab : a ≤ b) {u₁ u₂ : ℝ} : ((b - a : ℕ)
    : ℝ) * (segmentEmpiricalCdf x a b u₂ - segmentEmpiricalCdf x a b u₁) ≤
      ∑ j : Fin n, if u₁ < x j ∧ x j ≤ u₂ then (1 : ℝ) else 0
    := by
  rw [mul_sub, mul_segmentEmpiricalCdf_eq_sum x hab u₂, mul_segmentEmpiricalCdf_eq_sum x hab u₁,
    ← Finset.sum_sub_distrib]
  refine (Finset.sum_le_sum fun j _ ↦ ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset _ _) fun _ _ _ ↦ by split_ifs <;> norm_num)
  by_cases h1 : x j ≤ u₁ <;> by_cases h2 : x j ≤ u₂ <;> simp [h1, h2, not_lt.mpr, lt_of_not_ge]
private lemma cnt_Ioc_of_ks {n a b : ℕ} (x : Fin n → ℝ) (hab : a ≤ b) {F : ℝ → ℝ} {u₁ u₂ ε M : ℝ}
    (h1 : |segmentEmpiricalCdf x a b u₁ - F u₁| < ε) (h2 : |segmentEmpiricalCdf x a b u₂ -
      F u₂| < ε)
    (hM : M ≤ ((b - a : ℕ) : ℝ) * (F u₂ - F u₁ - 2 * ε)) :
    M ≤ ∑ j : Fin n, if u₁ < x j ∧ x j ≤ u₂ then (1 : ℝ) else 0 :=
  (hM.trans (mul_le_mul_of_nonneg_left (by linarith [(abs_lt.mp h1).2, (abs_lt.mp h2).1])
    (Nat.cast_nonneg _))).trans (sum_Ioc_ge x hab)
private lemma sum_sq_Ioc {n : ℕ} (x : Fin n → ℝ) {f g : ℝ → ℝ} {u₁ u₂ c M : ℝ} (hc : 0 ≤ c) (hcnt :
    M ≤ ∑ j : Fin n, if u₁ < x j ∧ x j ≤ u₂ then (1 : ℝ) else 0) (hpt : ∀ u, u₁ < u → u ≤ u₂ → c ≤
    (f u - g u) ^ 2) : c * M ≤ ∑ j : Fin n, (f (x j) - g (x j)) ^ 2 :=
  (mul_le_mul_of_nonneg_left hcnt hc).trans ((Finset.mul_sum _ _ _).trans_le (Finset.sum_le_sum
    fun j _ ↦ by split_ifs with hj <;> [simpa using hpt (x j) hj.1 hj.2; simp [sq_nonneg]]))
private lemma segCdf_sub_of_sub {n a c d b : ℕ} (x : Fin n → ℝ) (hac : a ≤ c) (hcd : c < d)
    (hdb : d ≤ b) (hb : b ≤ n) (u : ℝ) :
    |segmentEmpiricalCdf x a b u - segmentEmpiricalCdf x c d u| ≤
      ((c - a + (b - d) : ℕ) : ℝ) / ((d - c : ℕ) : ℝ) := by
  have hpos : (0 : ℝ) < ((d - c : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hcd
  have hba : (0 : ℝ) < ((b - a : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < b - a)
  have hsp1 := mul_segmentEmpiricalCdf_split x hac hcd.le u; have hsp2 :=
    mul_segmentEmpiricalCdf_split x (hac.trans hcd.le) hdb u
  have hlen : ((b - a : ℕ) : ℝ) = ((c - a : ℕ) : ℝ) + ((d - c : ℕ) : ℝ) + ((b - d : ℕ) : ℝ) :=
    (by exact_mod_cast (by omega : b - a = (c - a) + (d - c) + (b - d)))
  have hid : ((b - a : ℕ) : ℝ) * (segmentEmpiricalCdf x a b u - segmentEmpiricalCdf x c d u) =
    ((c - a : ℕ) : ℝ) * (segmentEmpiricalCdf x a c u
    - segmentEmpiricalCdf x c d u) +
      ((b - d : ℕ) : ℝ) * (segmentEmpiricalCdf x d b u - segmentEmpiricalCdf x c d u) :=
    (by rw [mul_sub, hsp2, hsp1, hlen]; ring)
  have hbnd (m k₁ k₂ : ℕ) (hk₂ : k₂ ≤
    n) : |(m : ℝ) * (segmentEmpiricalCdf x k₁ k₂ u - segmentEmpiricalCdf x c d u)| ≤ m := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg m)]
    exact mul_le_of_le_one_right (Nat.cast_nonneg m) (abs_sub_le_iff.mpr
      ⟨(by linarith [segmentEmpiricalCdf_le_one x (k :=
        k₁) hk₂ u, segmentEmpiricalCdf_nonneg x c d u]),
       (by linarith [segmentEmpiricalCdf_le_one x (k :=
         c) (hdb.trans hb) u, segmentEmpiricalCdf_nonneg x k₁ k₂ u])⟩)
  have htri := (abs_add_le _ _).trans (add_le_add (hbnd (c - a) a c ((hcd.le.trans hdb).trans hb))
    (hbnd (b - d) d b hb))
  rw [← hid, abs_mul, abs_of_pos hba, hlen, add_mul, add_mul] at htri; rw [le_div_iff₀ hpos,
    Nat.cast_add]; linarith [mul_nonneg (Nat.cast_nonneg (c -
      a)) (abs_nonneg (segmentEmpiricalCdf x a b u - segmentEmpiricalCdf
    x c d u)), mul_nonneg (Nat.cast_nonneg (b - d)) (abs_nonneg (segmentEmpiricalCdf x a b u -
      segmentEmpiricalCdf x c d u))]
private lemma segCdf_close_of_inter {n : ℕ} (a₁ b₁ a₂ b₂ m d : ℕ) (x : Fin n → ℝ) (hb1 : b₁ ≤ n)
    (hb2 : b₂ ≤ n) (hm : 0 < m) (hlen : m ≤ min b₁ b₂ - max a₁ a₂)
    (herr : (max a₁ a₂ - a₁ + (b₁ - min b₁ b₂)) + (max a₁ a₂ - a₂ + (b₂ - min b₁ b₂)) ≤ d)
    (u : ℝ) : |segmentEmpiricalCdf x a₁ b₁ u - segmentEmpiricalCdf x a₂ b₂ u| ≤
      (d : ℝ) / (m : ℝ) := by
  have h1 := segCdf_sub_of_sub x (le_max_left a₁ a₂) (by omega) (min_le_left b₁ b₂) hb1 u
  have h2 := segCdf_sub_of_sub x (le_max_right a₁ a₂) (by omega) (min_le_right b₁ b₂) hb2 u
  rw [abs_sub_comm (segmentEmpiricalCdf x a₂ b₂ u)] at h2
  refine (abs_sub_le _ _ _).trans ((add_le_add h1 h2).trans ?_)
  rw [← add_div, div_le_div_iff₀ (by exact_mod_cast (by omega : 0 < min b₁ b₂ - max a₁ a₂))
    (by exact_mod_cast hm)]
  have he : ((max a₁ a₂ - a₁ + (b₁ - min b₁ b₂) : ℕ) : ℝ) +
      ((max a₁ a₂ - a₂ + (b₂ - min b₁ b₂) : ℕ) : ℝ) ≤ d := by exact_mod_cast herr
  have hl : (m : ℝ) ≤ ((min b₁ b₂ - max a₁ a₂ : ℕ) : ℝ) := by exact_mod_cast hlen
  nlinarith
/-! ### 5. Counterexample E3: Full-Segment Window Supremum Rate in `segmentCdfDeviation` -/
private lemma le_fold_max {α : Type*} {s : Finset α} {f : α → ℝ} {a : α} (ha : a ∈ s) :
    f a ≤ s.fold max 0 f := by
  classical induction s using Finset.induction_on with | empty => simp at ha | insert b s h ih =>
    rw [Finset.fold_insert h]; exact (Finset.mem_insert.mp ha).elim (· ▸ le_max_left _ _)
      fun m ↦ (ih m).trans (le_max_right _ _)
private lemma fold_max_le {α : Type*} (s : Finset α) (f : α → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ a ∈ s, f a ≤ B) : s.fold max 0 f ≤ B := by
  classical induction s using Finset.induction_on with
  | empty => simpa using hB | insert a s h ih =>
    rw [Finset.fold_insert h]
    exact max_le (hf a (Finset.mem_insert_self a s)) (ih fun b ↦ hf b ∘ Finset.mem_insert_of_mem)
/-- Full-segment supremum `sup_{a ≤ k < l ≤ b} ξ_m(k, l)` of `segmentCdfDeviation x Fm k l`. -/
def segmentWindowSup {n : ℕ} (x : Fin n → ℝ) (Fm : ℝ → ℝ) (a b : ℕ) : ℝ :=
  (((Finset.Icc a b) ×ˢ (Finset.Icc a b)).filter fun p : ℕ × ℕ ↦ p.1 < p.2).fold max 0
    fun p ↦ segmentCdfDeviation x Fm p.1 p.2
lemma segmentWindowSup_def {n : ℕ} (x : Fin n → ℝ) (Fm : ℝ → ℝ) (a b : ℕ) :
    segmentWindowSup x Fm a b = (((Finset.Icc a b) ×ˢ (Finset.Icc a b)).filter fun p : ℕ × ℕ ↦
      p.1 < p.2).fold max 0 fun p ↦ segmentCdfDeviation x Fm p.1 p.2 := rfl
/-- Any valid sub-window `[k, l) ⊆ [a, b)` has `segmentCdfDeviation ≤ segmentWindowSup`. -/
theorem segmentCdfDeviation_le_segmentWindowSup {n : ℕ} (x : Fin n → ℝ) (Fm : ℝ → ℝ) {a b k l : ℕ}
    (hak : a ≤ k) (hkl : k < l) (hlb : l ≤ b) :
    segmentCdfDeviation x Fm k l ≤ segmentWindowSup x Fm a b :=
  le_fold_max (a := (k, l)) (f := fun p : ℕ × ℕ ↦ segmentCdfDeviation x Fm p.1 p.2)
    (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hak, hkl.le.trans hlb⟩,
      Finset.mem_Icc.mpr ⟨hak.trans hkl.le, hlb⟩⟩, hkl⟩)
/-- Each segment's `segmentWindowSup` is bounded above by `maxSegmentDeviation`. -/
theorem segmentWindowSup_le_maxSegmentDeviation {n K : ℕ} (x : Fin n → ℝ) (τ : Fin K → ℕ)
    (F_seg : Fin (K + 1) → ℝ → ℝ) (m : Fin (K + 1)) :
    segmentWindowSup x (F_seg m) (extendEndpoints n τ m.castSucc) (extendEndpoints n τ m.succ) ≤
      maxSegmentDeviation x τ F_seg :=
  fold_max_le _ _ (maxSegmentDeviation_nonneg x τ F_seg) fun p hp ↦ by
    obtain ⟨hprod, hlt⟩ := Finset.mem_filter.mp hp; obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hprod
    exact segmentCdfDeviation_le_maxSegmentDeviation x τ F_seg m (Finset.mem_Icc.mp hp1).1 hlt.le
      (Finset.mem_Icc.mp hp2).2
/-- **Counterexample E3** (`preprint.tex:856`): full-segment `segmentWindowSup` fails `O_P`. -/
theorem counterexample_lemma3_full_segment_window_rate :
    let u : ℕ → ℝ := fun _ ↦ 8 * Real.log ((2 : ℝ) * (2 : ℝ) ^ 2) * Real.log (2 : ℝ)
    let Z₀ : ℕ → MultiSegmentSample 2 → ℝ := fun n ω ↦
      segmentWindowSup (fun i ↦ twoChangeObs n i ω) (cdf (twoChangeMu 0)) 0 (twoChangePoints n 0)
    let Zmax : ℕ → MultiSegmentSample 2 → ℝ := fun n ω ↦ maxSegmentDeviation
      (fun i ↦ twoChangeObs n i ω) (twoChangePoints n) (fun m ↦ cdf (twoChangeMu m))
    IsMultiChangeRegenerative twoChangeMeasure (fun _ ↦ 2) twoChangePoints twoChangeObs
      (fun _ m ↦ Kernel.const ℝ (twoChangeMu m)) (fun _ m ↦ twoChangeMu m) 1 (Real.exp 1) ∧
    IsConsistentChangeGrid twoChangeMeasure (fun _ ↦ 2) twoChangePoints twoChangeObs
      (fun _ m ↦ twoChangeMu m) twoChangeF ∧
    IsIdentifiableChangeDist (fun _ ↦ 2) (fun _ m ↦ twoChangeMu m) twoChangeF (1 / 64) ∧
    ((fun _ : ℕ ↦ (2 : ℝ) ^ 3 * Real.log 2 ^ 2 * Real.log 2 ^ 2 / 2) =O[atTop] fun _ ↦ (1 : ℝ)) ∧
    Tendsto (fun n : ℕ ↦ (2 : ℝ) / (minSegmentGap n (twoChangePoints n) : ℝ)) atTop (𝓝 0) ∧
    (∀ κd > 0, Tendsto (fun n ↦ twoChangeMeasure.real {ω | κd * u n < Z₀ n ω}) atTop (𝓝 1)) ∧
    (∀ κd > 0, Tendsto (fun n ↦ twoChangeMeasure.real {ω | κd * u n < Zmax n ω}) atTop (𝓝 1)) ∧
    ¬ IsOrderInProb (fun _ ↦ twoChangeMeasure) Z₀ u (fun _ ↦ 2) ∧
    ¬ IsOrderInProb (fun _ ↦ twoChangeMeasure) Zmax u (fun _ ↦ 2) := by
  intro u Z₀ Zmax; set u₀ : ℝ := 8 * Real.log ((2 : ℝ) * (2 : ℝ) ^ 2) * Real.log (2 : ℝ)
  have ⟨_, hreg, hcons, hident⟩ := twoChangeModel_assumptions
  have hZ₀_prob (κd : ℝ) (hκd : 0 < κd) : Tendsto (fun n ↦ twoChangeMeasure.real {ω | κd * u₀ < Z₀ n
      ω}) atTop (𝓝 1) := by
    have hu₀ : 0 < u₀ := by positivity
    let m : ℕ := Nat.ceil (256 * κd * u₀ : ℝ) + 1; have hm_pos : 1 ≤ m := Nat.le_add_left 1 _
    have hm_gt : 256 * κd * u₀ < (m : ℝ) := (Nat.le_ceil _).trans_lt (by push_cast [m]; linarith)
    let B (n : ℕ) := (n / 3) / m; let Eblk (n : ℕ) :=
      {ω : MultiSegmentSample 2 | ∀ b : Fin (B n), ¬ ∀ j : Fin m,
      ω (0, b.1 * m + j.1) ∈ Set.Iic (1 / 8 : ℝ)}ᶜ
    let Err (n : ℕ) : Set (MultiSegmentSample 2) :=
      {ω | ∃ m' : Fin 3, (1 / 16 : ℝ) ≤ ⨆ v : ℝ, |segmentEmpiricalCdf (fun i ↦
      twoChangeObs n i ω) (extendEndpoints n (twoChangePoints n) m'.castSucc)
        (extendEndpoints n (twoChangePoints n) m'.succ) v - cdf (twoChangeMu m') v|}
    have hBadC (n : ℕ) :=
      prob_no_block twoChangeMu 0 (B n) m (Set.Iic (1 / 8 : ℝ)) measurableSet_Iic
    have hBadC_lim : Tendsto (fun n ↦ twoChangeMeasure.real (Eblk n)ᶜ) atTop (𝓝 0) :=
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr (pow_le_one₀ (by norm_num)
        (by norm_num))) (sub_lt_self 1 (by positivity : (0 : ℝ) < (3 / 16 : ℝ) ^ m))).comp (f := B)
        (tendsto_atTop.mpr fun M ↦ (eventually_ge_atTop (3 * (M * m))).mono fun n hn ↦
          (Nat.le_div_iff_mul_le hm_pos).mpr (by omega))).congr fun n ↦ by
        dsimp only [Function.comp_apply, twoChangeMeasure, Eblk]
        rw [compl_compl, (hBadC n).2, ← cdf_eq_real, cdf_two0]; norm_num
    have hEblk_lim : Tendsto (fun n ↦ twoChangeMeasure.real (Eblk n)) atTop (𝓝 1) :=
      (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hBadC_lim : Tendsto (fun n ↦ 1 -
        twoChangeMeasure.real (Eblk n)ᶜ) atTop (𝓝 1)).congr fun n ↦ by
        rw [show twoChangeMeasure.real (Eblk n) = 1 - twoChangeMeasure.real (Eblk n)ᶜ by
          rw [probReal_compl_eq_one_sub (hBadC n).1.compl]; ring]
    have hErr_lim : Tendsto (fun n ↦ twoChangeMeasure.real (Err n)) atTop (𝓝 0) :=
      tendsto_prob_ks_ge twoChangeMu twoPts_mem tendsto_gap_two (by norm_num)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hEblk_lim.sub hErr_lim)
      tendsto_const_nhds ?_ (Eventually.of_forall fun _ ↦ probReal_le_one _ _)
    filter_upwards [eventually_ge_atTop 12] with n hn
    have hsub_good : Eblk n \ Err n ⊆ {ω | κd * u₀ < Z₀ n ω} := by
      rintro ω ⟨hblk, herr⟩
      obtain ⟨b, hb⟩ : ∃ b : Fin (B n), ∀ j : Fin m, ω (0, b.1 * m + j.1) ∈ Set.Iic (1 / 8 : ℝ) :=
        by_contra fun hno ↦ hblk fun b hb ↦ hno ⟨b, hb⟩
      let x : Fin n → ℝ := fun i ↦ twoChangeObs n i ω; let k := b.1 * m; let l := b.1 * m + m
      have hl_le : l ≤ twoChangePoints n 0 := by
        have h1 : (b.1 + 1) * m ≤ B n * m := Nat.mul_le_mul_right m b.2
        simp only [twoChangePoints, Matrix.cons_val_zero]; dsimp [l, B] at h1 ⊢
        nlinarith [Nat.div_mul_le_self (n / 3) m]
      have hτ_mem := twoPts_mem n (by omega)
      have hFkl_one {v : ℝ} (hv : 1 / 8 < v) : segmentEmpiricalCdf x k l v = 1 :=
        segCdf_one (by dsimp [k, l]; omega) (hl_le.trans (by simp [twoChangePoints]; omega))
          fun i hik hil ↦ (by
            rw [show x i = ω (0, b.1 * m + (i.1 - k)) by
              dsimp [x, twoChangeObs]; rw [obs_eq_of_mem hτ_mem (m := 0) (by simp)
                (hil.trans_le hl_le)]; exact congrArg (fun r ↦ ω (0, r)) (by simp; omega)]
            exact (hb ⟨i.1 - k, by dsimp [k, l] at hil; omega⟩).trans hv.le)
      have hks2 (v : ℝ) : |segmentEmpiricalCdf x (2 * (n / 3)) n v -
        cdf (twoChangeMu 0) v| < 1 / 16 := by
        have h := ks_pt_lt_of_not_err hτ_mem herr 2 v
        rwa [show extendEndpoints n (twoChangePoints n) (2 : Fin 3).succ =
          n from extendEndpoints_last n _] at h
      have hlen2 : (n : ℝ) ≤ 4 * ((n - 2 * (n / 3) : ℕ) : ℝ) := by exact_mod_cast (by omega)
      have hcnt : (n : ℝ) / 16 ≤ ∑ j : Fin n, if 1 / 8 < x j ∧ x j ≤ 1 / 2 then (1 : ℝ) else 0 :=
        cnt_Ioc_of_ks x (by omega) (hks2 (1 / 8)) (hks2 (1 / 2))
          (by rw [cdf_two0, cdf_two0]; norm_num; linarith)
      have hsum_sq : (n : ℝ) / 256 ≤
        ∑ j : Fin n, (segmentEmpiricalCdf x k l (x j) - cdf (twoChangeMu 0) (x j)) ^ 2 :=
        le_trans (by linarith) (sum_sq_Ioc x (by norm_num : (0 : ℝ) ≤ 1 / 16) hcnt fun u h1 h2 ↦ by
          rw [hFkl_one h1]; have := (cdf (twoChangeMu 0)).mono h2
          have hv0 : cdf (twoChangeMu 0) (1 / 2) = 3 / 4 := by rw [cdf_two0]; norm_num
          nlinarith)
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hdev : κd * u₀ < segmentCdfDeviation x (cdf (twoChangeMu 0)) k l := by
        rw [segmentCdfDeviation_def, show l - k = m by dsimp [k, l]; omega]
        linarith [(show (m : ℝ) / 256 = (m : ℝ) * ((n : ℝ)⁻¹ * ((n : ℝ) / 256)) by
          field_simp [hn_pos.ne']).trans_le (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            hsum_sq (inv_nonneg.mpr hn_pos.le)) (Nat.cast_nonneg m))]
      exact hdev.trans_le (segmentCdfDeviation_le_segmentWindowSup x _ (Nat.zero_le k)
        (by dsimp [k, l]; omega) hl_le)
    have h1 := (measureReal_mono (μ := twoChangeMeasure) (show Eblk n ⊆ (Eblk n \ Err n) ∪ Err n
      from fun ω hE ↦ (Classical.em (ω ∈ Err n)).symm.imp (fun h ↦ ⟨hE, h⟩) id)).trans
      (measureReal_union_le _ _); linarith [measureReal_mono (μ := twoChangeMeasure) hsub_good]
  have hZmax_prob (κd : ℝ) (hκd : 0 < κd) : Tendsto (fun n ↦ twoChangeMeasure.real {ω | κd * u₀ <
      Zmax n ω}) atTop (𝓝 1) := tendsto_of_tendsto_of_tendsto_of_le_of_le' (hZ₀_prob κd hκd)
    tendsto_const_nhds (Eventually.of_forall fun n ↦ measureReal_mono (μ := twoChangeMeasure) fun ω
    hω ↦ lt_of_lt_of_le hω (segmentWindowSup_le_maxSegmentDeviation _ (twoChangePoints n) _ 0))
    (Eventually.of_forall fun _ ↦ probReal_le_one _ _)
  have hnot_op {Z : ℕ → MultiSegmentSample 2 →
    ℝ} (hprob : ∀ κd > 0, Tendsto (fun n ↦ twoChangeMeasure.real {ω | κd
      * u₀ < Z n ω}) atTop (𝓝 1)) : ¬ IsOrderInProb (fun _ ↦ twoChangeMeasure) Z (fun _ ↦ u₀) (fun _
      ↦ 2) := fun hop ↦ by
    obtain ⟨κd, hκd, hev⟩ := hop 1 zero_lt_one; obtain ⟨n, h1, h2⟩ := (hev.and ((hprob κd
      hκd).eventually (Ioi_mem_nhds (by norm_num : (3 / 4 : ℝ) < 1)))).exists
    have hmono := measureReal_mono (μ := twoChangeMeasure) (s₁ := {ω | κd * u₀ < Z n ω}) (s₂ := {ω |
      κd * u₀ < |Z n ω|}) fun ω (h : κd * u₀ < Z n ω) ↦ lt_of_lt_of_le h (le_abs_self _)
    dsimp at h1 h2; linarith
  exact ⟨hreg, hcons, hident, Asymptotics.isBigO_const_one ℝ _ atTop, tendsto_two_div_gap, hZ₀_prob,
    hZmax_prob, hnot_op hZ₀_prob, hnot_op hZmax_prob⟩
/-! ### 6. Counterexample E4a: Localization Failure at Constant `δ_n = 2` -/
private lemma e4a_sq_diff {a b f0 f1 : ℝ} (ha : |a - f0| < 1 / 1024) (hb : |b - f1| < 1 / 1024)
    (hf00 : 0 ≤ f0) (hf01 : f0 ≤ 1) (hf10 : 0 ≤ f1) (hf11 : f1 ≤ 1) (hf10' : f1 ≤ f0) : -1 / 128 ≤
    (1 - b) ^ 2 - (a - 1) ^ 2 ∧ (1 / 4 ≤ f0 - f1 → f0 + f1 ≤ 1 → 1 / 4 - 1 / 128 ≤ (1 - b) ^ 2 - (a
    - 1) ^ 2) := by
  have ha' := abs_lt.mp ha; have hb' := abs_lt.mp hb; exact ⟨by nlinarith, fun _ _ ↦ by nlinarith⟩
private lemma nat_abs_sub_le {a b k : ℕ} (h : |(a : ℝ) - (b : ℝ)| ≤ (k : ℝ)) :
    b - k ≤ a ∧ a ≤ b + k := by
  have ⟨h1, h2⟩ := abs_le.mp h
  refine ⟨?_, by exact_mod_cast (by push_cast; linarith : (a : ℝ) ≤ ((b + k : ℕ) : ℝ))⟩
  by_cases hbk : k ≤ b <;> [exact_mod_cast (by rw [Nat.cast_sub hbk]; linarith :
    ((b - k : ℕ) : ℝ) ≤ a); omega]
private lemma e4a_det_drop {n t₁ t₂ : ℕ} (hn : 90000 ≤ n) (x : Fin n → ℝ) (ht₁ : n / 3 - 2 ≤ t₁ ∧ t₁
    ≤ n / 3 + 2) (ht₂ : 2 * (n / 3) - 2 ≤ t₂ ∧ t₂ ≤ 2 * (n / 3) + 2) (hF_mid : ∀ {u : ℝ}, 1 / 100 <
    u → segmentEmpiricalCdf x t₁ (n / 3 + 3) u =
      1) (hks0 : ∀ u, |segmentEmpiricalCdf x 0 (n / 3) u - cdf (twoChangeMu 0) u| < 1 / 4096)
    (hks1 : ∀ u, |segmentEmpiricalCdf x (n / 3) (2 * (n / 3)) u -
      cdf (twoChangeMu 1) u| < 1 / 4096) (hks2 : ∀ u, |segmentEmpiricalCdf x
    (2 * (n / 3)) n u - cdf (twoChangeMu 0) u| < 1 / 4096) : clusterVarRisk x ![n / 3 +
      3, t₂] < clusterVarRisk x ![t₁, t₂] := by
  set τ₀ := n / 3; set τ₁ := 2 * (n / 3)
  have hF_L (u : ℝ) : |segmentEmpiricalCdf x 0 t₁ u - cdf (twoChangeMu 0) u| < 1 / 1024 := (by
    have h := segCdf_close_of_inter 0 t₁ 0 τ₀ 29998 4 x (by omega) (by omega) (by omega) (by omega)
      (by omega) u; norm_num at h
    linarith [abs_sub_le (segmentEmpiricalCdf x 0 t₁ u) (segmentEmpiricalCdf x 0 τ₀ u)
      (cdf (twoChangeMu 0) u), hks0 u])
  have hF_R (u : ℝ) : |segmentEmpiricalCdf x (τ₀ + 3) t₂ u - cdf (twoChangeMu 1) u| < 1 / 1024 :=
    (by
    have h := segCdf_close_of_inter (τ₀ + 3) t₂ τ₀ τ₁ 29995 7 x (by omega) (by omega) (by omega)
      (by omega) (by omega) u; norm_num at h
    linarith [abs_sub_le (segmentEmpiricalCdf x (τ₀ +
      3) t₂ u) (segmentEmpiricalCdf x τ₀ τ₁ u) (cdf (twoChangeMu 1) u), hks1 u])
  set J_R := (n : ℝ)⁻¹ * ∑ j : Fin n, (segmentEmpiricalCdf x t₁ (τ₀ +
    3) (x j) - segmentEmpiricalCdf x (τ₀ + 3) t₂ (x j)) ^ 2
  set J_L := (n : ℝ)⁻¹ * ∑ j : Fin n, (segmentEmpiricalCdf x 0 t₁ (x j) -
    segmentEmpiricalCdf x t₁ (τ₀ + 3) (x j)) ^ 2
  have hdiff_id : clusterVarRisk x ![t₁, t₂] - clusterVarRisk x ![τ₀ + 3, t₂] =
    ((τ₀ + 3 - t₁ : ℕ) : ℝ) * ((((t₂ - (τ₀ +
    3) : ℕ) : ℝ) / ((t₂ - t₁ : ℕ) : ℝ)) * J_R - (((t₁ - 0 : ℕ) : ℝ) / ((τ₀ + 3 - 0 : ℕ) : ℝ)) * J_L)
    := (by rw [risk_two, risk_two, show (singleSegmentVar x 0 t₁ + singleSegmentVar x t₁ t₂ +
      singleSegmentVar x t₂ n) - (singleSegmentVar x 0 (τ₀ + 3)
      + singleSegmentVar x (τ₀ + 3) t₂ + singleSegmentVar x t₂ n) =
        (singleSegmentVar x t₁ t₂ - (singleSegmentVar x t₁ (τ₀ + 3) + singleSegmentVar x (τ₀ +
          3) t₂)) -
      (singleSegmentVar x 0 (τ₀ + 3) - (singleSegmentVar x 0 t₁ + singleSegmentVar x t₁ (τ₀ +
        3))) by ring, singleSegmentVar_sub_add_eq x (by omega) (by omega),
      singleSegmentVar_sub_add_eq x (by omega) (by omega)]; ring)
  have hpt_j (j : Fin n) : (1 / 4 : ℝ) * (if 1 / 4 < x j ∧ x j ≤ 1 / 2 then (1 : ℝ) else 0) - 1 /
    128 - (if x j ≤ 1 / 100 then (1 : ℝ) else 0) ≤
      (segmentEmpiricalCdf x t₁ (τ₀ + 3) (x j) - segmentEmpiricalCdf x (τ₀ + 3) t₂ (x
    j)) ^ 2 - (segmentEmpiricalCdf x 0 t₁ (x j) - segmentEmpiricalCdf x t₁ (τ₀ + 3) (x j)) ^ 2 := by
    by_cases hsm : x j ≤ 1 / 100
    · simp only [hsm, show ¬ (1 / 4 < x j ∧ x j ≤ 1 / 2) from fun h ↦ by linarith [h.1], ↓reduceIte,
        mul_zero, zero_sub]
      nlinarith [segmentEmpiricalCdf_nonneg x 0 t₁ (x j), segmentEmpiricalCdf_le_one x (k :=
        0) (by omega : t₁ ≤ n) (x j), segmentEmpiricalCdf_nonneg x t₁ (τ₀ + 3) (x
        j), segmentEmpiricalCdf_le_one x (k :=
          t₁) (by omega : τ₀ + 3 ≤ n) (x j), sq_nonneg (segmentEmpiricalCdf x t₁ (τ₀ + 3) (x j) -
        segmentEmpiricalCdf x (τ₀ + 3) t₂ (x j))]
    · simp only [hsm, ↓reduceIte, sub_zero]; rw [hF_mid (lt_of_not_ge hsm)]
      have hF10 : cdf (twoChangeMu 1) (x j) ≤ cdf (twoChangeMu 0) (x j) := by
        rw [cdf_two0, cdf_two1]
        linarith [min_le_min_left 1 (max_le_max_left 0 (by linarith : 2 * x j - 1 ≤ 2 * x j))]
      have hkey := e4a_sq_diff (hF_L (x j)) (hF_R (x j)) (cdf_nonneg _ _) (cdf_le_one _ _)
        (cdf_nonneg _ _) (cdf_le_one _ _) hF10; split_ifs with hmid
      · have h0 := (cdf (twoChangeMu 0)).mono hmid.2; have h1 := (cdf (twoChangeMu 1)).mono hmid.2
        have hv : cdf (twoChangeMu 0) (1 / 2) = 3 / 4 ∧ cdf (twoChangeMu 1) (1 / 2) = 1 / 4 :=
          (by rw [cdf_two0, cdf_two1]; norm_num)
        linarith [hkey.2 (by rw [cdf_two0, cdf_two1]; linarith [clamp_diff_mid ⟨hmid.1.le,
          hmid.2.trans (by norm_num)⟩]) (by linarith [hv.1, hv.2])]
      · linarith [hkey.1]
  have hcnt_mid : (n : ℝ) / 10 ≤ ∑ j : Fin n, if 1 / 4 < x j ∧ x j ≤ 1 / 2 then (1 : ℝ) else 0 :=
    (by have hlen : (n : ℝ) * 3 ≤ 10 * (τ₀ : ℝ) := by exact_mod_cast (by omega)
        exact cnt_Ioc_of_ks x (Nat.zero_le τ₀) (hks0 (1 / 4)) (hks0 (1 / 2))
          (by rw [cdf_two0, cdf_two0]; norm_num; linarith))
  have hcnt_sm : (∑ j : Fin n, if x j ≤ 1 / 100 then (1 : ℝ) else 0) ≤ (n : ℝ) / 60 := by
    have hsp1 := mul_segmentEmpiricalCdf_split x (Nat.zero_le τ₀) (by omega : τ₀ ≤ τ₁) (1 / 100)
    have hsp2 := mul_segmentEmpiricalCdf_split x (Nat.zero_le τ₁) (by omega : τ₁ ≤ n) (1 / 100)
    rw [mul_segmentEmpiricalCdf_eq_sum x (Nat.zero_le n) (1 / 100),
      Finset.filter_true_of_mem fun i _ ↦ ⟨Nat.zero_le _,
      i.2⟩] at hsp2; have h0 := hks0 (1 / 100); have h1 := hks1 (1 / 100); have h2 := hks2 (1 / 100)
    rw [cdf_two0] at h0 h2; rw [cdf_two1] at h1; norm_num at h0 h1 h2
    have hnsum : ((τ₀ - 0 : ℕ) : ℝ) + ((τ₁ - τ₀ : ℕ) : ℝ) + ((n - τ₁ : ℕ) : ℝ) = n :=
      (by exact_mod_cast (by omega : (τ₀ - 0) + (τ₁ - τ₀) + (n - τ₁) = n))
    linarith [mul_le_mul_of_nonneg_left (by linarith [(abs_lt.mp h0).2] :
      segmentEmpiricalCdf x 0 τ₀ (1 / 100) ≤
      1 / 60) (Nat.cast_nonneg (τ₀ - 0)), mul_le_mul_of_nonneg_left (by linarith [(abs_lt.mp h1).2]
      : segmentEmpiricalCdf x τ₀ τ₁ (1 / 100) ≤
        1 / 60) (Nat.cast_nonneg (τ₁ - τ₀)), mul_le_mul_of_nonneg_left
      (by linarith [(abs_lt.mp h2).2] : segmentEmpiricalCdf x τ₁ n (1 / 100) ≤
        1 / 60) (Nat.cast_nonneg (n - τ₁))]
  have h0_mem : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hJR_sub_JL : 1 / 2000 ≤ J_R - J_L := (by
    have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hpt_j j
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at hsum
    dsimp only [J_R, J_L]; rw [← mul_sub, le_inv_mul_iff₀ h0_mem]; linarith)
  have hJR_le : J_R ≤ 1 := (by
    dsimp only [J_R]; rw [inv_mul_le_iff₀ h0_mem, mul_one]
    exact (Finset.sum_le_sum fun j _ ↦ by
      nlinarith [segmentEmpiricalCdf_nonneg x t₁ (τ₀ + 3) (x j), segmentEmpiricalCdf_le_one x (k :=
        t₁) (by omega : τ₀ + 3 ≤ n) (x j), segmentEmpiricalCdf_nonneg x
        (τ₀ + 3) t₂ (x j), segmentEmpiricalCdf_le_one x (k := τ₀ + 3) (by omega : t₂ ≤ n) (x j)] :
      _ ≤ ∑ _j : Fin n, (1 : ℝ)).trans_eq (by simp))
  have hJL_nn : 0 ≤ J_L := mul_nonneg (inv_nonneg.mpr h0_mem.le) (Finset.sum_nonneg fun _ _ ↦
    sq_nonneg _)
  have hcR : 1 - 1 / 4000 ≤ ((t₂ - (τ₀ + 3) : ℕ) : ℝ) / ((t₂ - t₁ : ℕ) : ℝ) := (by
    rw [le_div_iff₀ (by exact_mod_cast (by omega : 0 < t₂ - t₁))]
    linarith [show (3999 : ℝ) * ((t₂ - t₁ : ℕ) : ℝ) ≤ 4000 * ((t₂ - (τ₀ + 3) : ℕ) : ℝ) by
      exact_mod_cast (by omega : 3999 * (t₂ - t₁) ≤ 4000 * (t₂ - (τ₀ + 3)))])
  have hcL : ((t₁ - 0 : ℕ) : ℝ) / ((τ₀ + 3 - 0 : ℕ) : ℝ) ≤ 1 :=
    (div_le_one (by exact_mod_cast (by omega : 0 < τ₀ + 3 - 0))).mpr (by exact_mod_cast (by omega))
  have hpos_len : (0 : ℝ) < ((τ₀ + 3 - t₁ : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < τ₀ + 3 -
    t₁)
  linarith [mul_pos hpos_len (by nlinarith : 0 < (((t₂ - (τ₀ + 3) : ℕ) : ℝ) / ((t₂ - t₁ : ℕ) : ℝ))
    * J_R - (((t₁ - 0 : ℕ) : ℝ) / ((τ₀ + 3 - 0 : ℕ) : ℝ)) * J_L)]
/-- **Counterexample E4a** (`preprint.tex:459–480`): localization fails at constant `δ_n = 2`. -/
theorem counterexample_theorem2_constant_delta_localization_fails :
    (∀ n, 2 < n → iIndepFun (fun i : Fin n ↦ twoChangeObs n i) twoChangeMeasure) ∧
    IsMultiChangeRegenerative twoChangeMeasure (fun _ ↦ 2) twoChangePoints twoChangeObs
      (fun _ m ↦ Kernel.const ℝ (twoChangeMu m)) (fun _ m ↦ twoChangeMu m) 1 (Real.exp 1) ∧
    IsConsistentChangeGrid twoChangeMeasure (fun _ ↦ 2) twoChangePoints twoChangeObs
      (fun _ m ↦ twoChangeMu m) twoChangeF ∧
    IsIdentifiableChangeDist (fun _ ↦ 2) (fun _ m ↦ twoChangeMu m) twoChangeF (1 / 64) ∧
    ((fun _ : ℕ ↦ (2 : ℝ) ^ 3 * Real.log 2 ^ 2 * Real.log 2 ^ 2 / 2) =O[atTop] fun _ ↦ (1 : ℝ)) ∧
    Tendsto (fun n : ℕ ↦ (2 : ℝ) / (minSegmentGap n (twoChangePoints n) : ℝ)) atTop (𝓝 0) ∧
    ¬ Tendsto (fun n ↦ twoChangeMeasure.real {ω | optimalChangePoints (fun i ↦
      twoChangeObs n i ω) 2 ∈ changePointBall n (twoChangePoints n) 2}) atTop (𝓝 1) := by
  have ⟨hind, hreg, hcons, hident⟩ := twoChangeModel_assumptions; refine ⟨hind, hreg, hcons, hident,
    Asymptotics.isBigO_const_one ℝ _ atTop, tendsto_two_div_gap, ?_⟩
  let S (n : ℕ) : Finset (Fin 3 × ℕ) := {(0, n / 3 - 2), (0, n / 3 - 1), (1, 0), (1, 1), (1, 2)}
  let Bad (n : ℕ) : Set (MultiSegmentSample 2) :=
    (S n : Set (Fin 3 × ℕ)).pi fun _ ↦ Set.Iic (1 / 100 : ℝ)
  let Err (n : ℕ) : Set (MultiSegmentSample 2) :=
    {ω | ∃ m : Fin 3, (1 / 4096 : ℝ) ≤ ⨆ u : ℝ, |segmentEmpiricalCdf (fun i ↦
    twoChangeObs n i ω) (extendEndpoints n (twoChangePoints n) m.castSucc)
      (extendEndpoints n (twoChangePoints n) m.succ) u - cdf (twoChangeMu m) u|}
  refine not_tendsto_one_of_bad twoChangeMeasure (Bad := Bad) (Err := Err) (c := (1 / 200 : ℝ) ^ 5)
    (by positivity) (Eventually.of_forall fun n ↦ (prob_pi_finset twoChangeMu (S n) _ (fun _ _ ↦
    measurableSet_Iic)).1) (Eventually.of_forall fun n ↦ ?_)
    (tendsto_prob_ks_ge twoChangeMu twoPts_mem tendsto_gap_two (by norm_num)) ?_
  · rw [show twoChangeMeasure.real (Bad n) = ∏ p ∈ S n, (twoChangeMu p.1).real (Set.Iic (1 / 100))
      from (prob_pi_finset twoChangeMu (S n) _ (fun _ _ ↦ measurableSet_Iic)).2]
    have hcard : (S n).card ≤ 5 := (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
      ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
      (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))))))
    refine (pow_le_pow_of_le_one (by norm_num) (by norm_num) hcard).trans ?_
    rw [← Finset.prod_const]; exact Finset.prod_le_prod₀ (fun _ _ ↦ by norm_num) fun ⟨m, _⟩ _ ↦ by
      rw [← cdf_eq_real]; fin_cases m <;> [change 1 / 200 ≤ cdf (twoChangeMu 0) (1 / 100);
        change 1 / 200 ≤ cdf (twoChangeMu 1) (1 / 100); change 1 / 200 ≤
          cdf (twoChangeMu 0) (1 / 100)] <;>
        [rw [cdf_two0]; rw [cdf_two1]; rw [cdf_two0]] <;> norm_num
  · filter_upwards [eventually_ge_atTop 90000] with n hn ω hBad hErr hGood
    let x : Fin n → ℝ := fun i ↦ twoChangeObs n i ω; set τ₀ := n / 3; set τ₁ := 2 * (n / 3)
    have hτ_mem := twoPts_mem n (by omega); let t := optimalChangePoints x 2
    set t₁ := t 0; set t₂ := t 1; have ht_eq : t = ![t₁, t₂] := by ext i; fin_cases i <;> rfl
    have hbnd := (mem_changePointBall_iff.mp hGood).2
    have ht₁ := nat_abs_sub_le (show |(t₁ : ℝ) - (τ₀ : ℝ)| ≤ ((2 : ℕ) : ℝ) by
      have := hbnd 0; dsimp [twoChangePoints] at this; exact_mod_cast this)
    have ht₂ := nat_abs_sub_le (show |(t₂ : ℝ) - (τ₁ : ℝ)| ≤ ((2 : ℕ) : ℝ) by
      have := hbnd 1; dsimp [twoChangePoints] at this; exact_mod_cast this)
    have hle_opt : clusterVarRisk x ![t₁, t₂] ≤ clusterVarRisk x ![τ₀ + 3, t₂] := ht_eq ▸
      (optimalChangePoints_spec x (by omega : 2 < n)).2 ![τ₀ + 3, t₂]
      (mem_strict2 (by omega) (by omega) (by omega))
    have hF_mid {u : ℝ} (hu : 1 / 100 < u) : segmentEmpiricalCdf x t₁ (τ₀ + 3) u = 1 :=
      segCdf_one (by omega) (by omega) fun i hi1 hi2 ↦ by
        dsimp [x, twoChangeObs]; rcases lt_or_ge i.1 τ₀ with hlt | hge
        · rw [obs_eq_of_mem hτ_mem (m := 0) (by simp) hlt, Fin.castSucc_zero, extendEndpoints_zero,
            Nat.sub_zero]; exact (hBad (0, i.1) (by
            rcases (by omega : i.1 = τ₀ - 2 ∨ i.1 = τ₀ - 1) with e | e <;> simp [S, e, τ₀])).trans
            hu.le
        · rw [obs_eq_of_mem hτ_mem (m := 1) hge (by change i.1 < τ₁; omega)]
          exact (hBad (1, i.1 - τ₀) (by
            rcases (by omega : i.1 - τ₀ = 0 ∨ i.1 - τ₀ = 1 ∨ i.1 - τ₀ = 2) with e | e | e <;>
              simp [S, e])).trans hu.le
    have hks2 (u : ℝ) : |segmentEmpiricalCdf x τ₁ n u - cdf (twoChangeMu 0) u| < 1 / 4096 := by
      have h := ks_pt_lt_of_not_err hτ_mem hErr 2 u
      rwa [show extendEndpoints n (twoChangePoints n) (2 : Fin 3).succ =
        n from extendEndpoints_last n _] at h
    exact (e4a_det_drop hn x ht₁ ht₂ hF_mid (ks_pt_lt_of_not_err hτ_mem hErr 0)
      (ks_pt_lt_of_not_err hτ_mem hErr 1) hks2).not_ge hle_opt
/-! ### 7. Counterexample E4b: Overestimation Under Any Vanishing BIC Penalty -/
private lemma e4b_drop_finish {n t : ℕ} (a m b : ℕ) {x : Fin n → ℝ} {τ₂ : Fin 2 → ℕ} (hn : 0 < n)
    (ham : a < m) (hmb : m < b) (h2 : τ₂ ∈ strictChangePointFinset n 2)
      (hd : clusterVarRisk x ![t] - clusterVarRisk x τ₂ = singleSegmentVar x a b - (singleSegmentVar
    x a m + singleSegmentVar x m b)) (hw : (1 / 2 : ℝ) ≤
      ((m - a : ℕ) : ℝ) * ((b - m : ℕ) : ℝ) / ((b - a : ℕ) :
    ℝ)) (hsq : (n : ℝ) / 400 ≤
      ∑ j : Fin n, (segmentEmpiricalCdf x a m (x j) - segmentEmpiricalCdf x m b (x j)) ^ 2) :
    1 / 2048 ≤ clusterVarRisk x ![t] - minClusterVarRisk x 2 := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hinv : (1 / 400 : ℝ) ≤
    (n : ℝ)⁻¹ * ∑ j : Fin n, (segmentEmpiricalCdf x a m (x j) -
      segmentEmpiricalCdf x m b (x j)) ^ 2 :=
    (le_inv_mul_iff₀ hn_pos).mpr (by linarith)
  have hdrop : (1 / 2 : ℝ) * (1 / 400) ≤ clusterVarRisk x ![t] - clusterVarRisk x τ₂ := by
    rw [hd, singleSegmentVar_sub_add_eq x ham hmb]
    exact mul_le_mul hw hinv (by norm_num) (by linarith)
  linarith [minClusterVarRisk_le x h2, show (1 / 2048 : ℝ) ≤ (1 / 2) * (1 / 400) by norm_num]
private lemma e4b_drop_ge {n t : ℕ} (hn : 64 ≤ n) (x : Fin n → ℝ) (hge : n / 2 ≤ t) (htn : t < n)
    (hx0 : x ⟨0, by omega⟩ ≤
      1 / 8) (hks0 : ∀ u, |segmentEmpiricalCdf x 0 (n / 2) u - cdf (oneChangeMu 0) u| < 1 / 64)
    (hks1 : ∀ u, |segmentEmpiricalCdf x (n / 2) n u - cdf (oneChangeMu 1) u| < 1 / 64) :
    1 / 2048 ≤ clusterVarRisk x ![t] - minClusterVarRisk x 2 := by
  set h := n / 2; have hF01 {u : ℝ} (hu : 1 / 8 < u) : segmentEmpiricalCdf x 0 1 u = 1 :=
    segCdf_one one_pos (by omega) fun (i : Fin n) _ hi ↦ by
      rw [show i = ⟨0, by omega⟩ from Fin.ext (Nat.lt_one_iff.mp hi)]; exact hx0.trans hu.le
  have hF1t {u : ℝ} (hu : u ≤ 1 / 4) : segmentEmpiricalCdf x 1 t u ≤ 3 / 4 := by
    have h0 := hks0 (1 / 4); have h1 := hks1 (1 / 4); rw [cdf_one0] at h0; rw [cdf_one1] at h1
    norm_num at h0 h1; have hsp0 :=
      mul_segmentEmpiricalCdf_split x (Nat.zero_le 1) (by omega : 1 ≤ h) u
    have hsp1 := mul_segmentEmpiricalCdf_split x (by omega : 1 ≤ h) hge u; have hsp2 :=
      mul_segmentEmpiricalCdf_split x hge htn.le u
    have h0u : segmentEmpiricalCdf x 0 h u ≤ 33 / 64 :=
      (segCdf_mono x hu).trans (by linarith [(abs_lt.mp h0).2])
    have h1u : segmentEmpiricalCdf x h n u ≤ 1 / 64 :=
      (segCdf_mono x hu).trans (by linarith [(abs_lt.mp h1).2])
    have hnh : ((n - h : ℕ) : ℝ) ≤ ((h - 0 : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega)
    have ht1 : ((h - 1 : ℕ) : ℝ) ≤ ((t - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega)
    have hh_ge : (32 : ℝ) ≤ ((h - 0 : ℕ) : ℝ) := by exact_mod_cast (by omega)
    have hhm1 : ((h - 1 : ℕ) : ℝ) + 1 = ((h - 0 : ℕ) : ℝ) := by exact_mod_cast (by omega)
    have ht1_pos : (0 : ℝ) < ((t - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < t - 1)
    nlinarith [mul_nonneg (Nat.cast_nonneg (1 - 0)) (segmentEmpiricalCdf_nonneg x 0 1 u),
      mul_nonneg (Nat.cast_nonneg (n -
        t)) (segmentEmpiricalCdf_nonneg x t n u), segmentEmpiricalCdf_nonneg x h n u,
      mul_le_mul_of_nonneg_left h0u (Nat.cast_nonneg (h - 0))]
  have hcnt : (n : ℝ) / 16 ≤ ∑ j : Fin n, if 1 / 8 < x j ∧ x j ≤ 1 / 4 then (1 : ℝ) else 0 :=
    (by have hlen : (n : ℝ) * 3 ≤ 7 * (h : ℝ) := by exact_mod_cast (by omega)
        exact cnt_Ioc_of_ks x (Nat.zero_le h) (hks0 (1 / 8)) (hks0 (1 / 4))
          (by rw [cdf_one0, cdf_one0]; norm_num; linarith))
  refine e4b_drop_finish 0 1 t (τ₂ := ![1, t]) (by omega) one_pos (by omega)
    (mem_strict2 one_pos (by omega) htn) (by rw [risk_one, risk_two]; ring) ?_ ?_
  · rw [le_div_iff₀ (by exact_mod_cast (by omega : 0 < t - 0)),
      show ((1 - 0 : ℕ) : ℝ) = 1 by norm_num, one_mul]
    linarith [show ((t - 0 : ℕ) : ℝ) ≤ 2 * ((t - 1 : ℕ) : ℝ) by exact_mod_cast (by omega)]
  · have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    exact le_trans (by linarith) (sum_sq_Ioc x (by norm_num : (0 : ℝ) ≤ 1 / 16) hcnt
      fun u h1 h2 ↦ by rw [hF01 h1]; nlinarith [hF1t h2])
private lemma e4b_drop_lt {n t : ℕ} (hn : 64 ≤ n) (x : Fin n → ℝ) (ht0 : 0 < t) (hlt : t < n / 2)
    (hxn : 7 / 8 < x ⟨n - 1, by omega⟩) (hks1 : ∀ u, |segmentEmpiricalCdf x (n / 2) n u -
      cdf (oneChangeMu 1) u| < 1 / 64)
    : 1 / 2048 ≤ clusterVarRisk x ![t] - minClusterVarRisk x 2 := by
  set h := n / 2; have hFn1 {u : ℝ} (hu : u ≤ 7 / 8) : segmentEmpiricalCdf x (n - 1) n u = 0 :=
    segCdf_zero fun i
      hi1 hi2 ↦ hu.trans_lt (by rwa [show i = ⟨n - 1, by omega⟩ from
    Fin.ext (le_antisymm (Nat.le_sub_one_of_lt hi2) hi1)])
  have hFtn {u : ℝ} (hu : 3 / 4 < u) : 1 / 5 ≤ segmentEmpiricalCdf x t (n - 1) u := by
    have h1 := hks1 (3 / 4); rw [cdf_one1] at h1; norm_num at h1
    have hsp_a := mul_segmentEmpiricalCdf_split x hlt.le (by omega : h ≤ n - 1) u
    have hsp_b := mul_segmentEmpiricalCdf_split x (by omega : h ≤ n - 1) (by omega : n - 1 ≤ n) u
    have hge_hn : 31 / 64 ≤ segmentEmpiricalCdf x h n u :=
      (by linarith [(abs_lt.mp h1).1] : (31 / 64 : ℝ) ≤ segmentEmpiricalCdf x
      h n (3 / 4)).trans (segCdf_mono x hu.le)
    rw [show ((n - (n - 1) : ℕ) : ℝ) = 1 by exact_mod_cast (by omega : n - (n - 1) = 1), one_mul]
      at hsp_b
    have hlen_hi : ((n - 1 - t : ℕ) : ℝ) ≤ 2 * ((n - h : ℕ) : ℝ) := by exact_mod_cast (by omega)
    have hnh_ge : (32 : ℝ) ≤ ((n - h : ℕ) : ℝ) := by exact_mod_cast (by omega)
    have hlen1 : ((n - 1 - h : ℕ) : ℝ) + 1 = ((n - h : ℕ) : ℝ) := by exact_mod_cast (by omega)
    have hprod : ((n - 1 - t : ℕ) : ℝ) * (1 / 5) ≤
      ((n - 1 - t : ℕ) : ℝ) * segmentEmpiricalCdf x t (n - 1) u := by
      nlinarith [segmentEmpiricalCdf_le_one x (k :=
        n - 1) le_rfl u, mul_le_mul_of_nonneg_left hge_hn (Nat.cast_nonneg
        (n - h)), mul_nonneg (Nat.cast_nonneg (h - t)) (segmentEmpiricalCdf_nonneg x t h u)]
    exact le_of_mul_le_mul_left hprod (by exact_mod_cast (by omega : 0 < n - 1 - t))
  have hcnt : (n : ℝ) / 16 ≤ ∑ j : Fin n, if 3 / 4 < x j ∧ x j ≤ 7 / 8 then (1 : ℝ) else 0 :=
    (by have hlen : (n : ℝ) * 3 ≤ 7 * ((n - h : ℕ) : ℝ) := by exact_mod_cast (by omega)
        exact cnt_Ioc_of_ks x (by omega) (hks1 (3 / 4)) (hks1 (7 / 8))
          (by rw [cdf_one1, cdf_one1]; norm_num; linarith))
  refine e4b_drop_finish t (n - 1) n (τ₂ := ![t, n - 1]) (by omega) (by omega) (by omega)
    (mem_strict2 ht0 (by omega) (by omega)) (by rw [risk_one, risk_two]; ring) ?_ ?_
  · rw [le_div_iff₀ (by exact_mod_cast (by omega : 0 < n - t)),
      show ((n - (n - 1) : ℕ) : ℝ) = 1 by exact_mod_cast (by omega : n - (n - 1) = 1), mul_one]
    linarith [show ((n - t : ℕ) : ℝ) ≤ 2 * ((n - 1 - t : ℕ) : ℝ) by exact_mod_cast (by omega)]
  · exact le_trans (by linarith) (sum_sq_Ioc x (by norm_num : (0 : ℝ) ≤ 1 / 25) hcnt
      fun u h1 h2 ↦ by rw [hFn1 h2]; nlinarith [hFtn h1])
/-- **Counterexample E4b** (`preprint.tex:463–485`): BIC overestimates under any `ζ_n → 0`. -/
theorem counterexample_theorem2_bic_penalty_overestimates :
    (∀ n, 1 < n → iIndepFun (fun i : Fin n ↦ oneChangeObs n i) oneChangeMeasure) ∧
    IsMultiChangeRegenerative oneChangeMeasure (fun _ ↦ 1) oneChangePoints oneChangeObs
      (fun _ m ↦ Kernel.const ℝ (oneChangeMu m)) (fun _ m ↦ oneChangeMu m) 1 (Real.exp 1) ∧
    IsConsistentChangeGrid oneChangeMeasure (fun _ ↦ 1) oneChangePoints oneChangeObs
      (fun _ m ↦ oneChangeMu m) unitUniformMeasure ∧
    IsIdentifiableChangeDist (fun _ ↦ 1) (fun _ m ↦ oneChangeMu m) unitUniformMeasure (1 / 32) ∧
    (∀ ζ : ℕ → ℝ, Tendsto ζ atTop (𝓝 0) → ¬ Tendsto (fun n : ℕ ↦ oneChangeMeasure.real {ω |
      optimalChangeCount (fun i ↦ oneChangeObs n i ω) (ζ n) 2 = 1}) atTop (𝓝 1)) ∧
    (∀ κ₀ : ℝ, let ζ_paper : ℕ → ℝ := fun n ↦ κ₀ * (2 : ℝ) ^ 3 * Real.log 2 ^ 2 *
        Real.log (minSegmentGap n (oneChangePoints n) : ℝ) ^ 2 /
        (minSegmentGap n (oneChangePoints n) : ℝ)
      Tendsto ζ_paper atTop (𝓝 0) ∧ ¬ Tendsto (fun n ↦ oneChangeMeasure.real {ω |
        optimalChangeCount (fun i ↦ oneChangeObs n i ω) (ζ_paper n) 2 = 1}) atTop (𝓝 1)) := by
  have ⟨hind, hreg, hcons, hident⟩ := oneChangeModel_assumptions
  have hmain (ζ : ℕ → ℝ) (hζ : Tendsto ζ atTop (𝓝 0)) : ¬ Tendsto (fun n : ℕ ↦ oneChangeMeasure.real
      {ω | optimalChangeCount (fun i ↦ oneChangeObs n i ω) (ζ n) 2 = 1}) atTop (𝓝 1) := by
    let S (n : ℕ) : Finset (Fin 2 × ℕ) := {(0, 0), (1, n - 1 - n / 2)}
    let A : Fin 2 × ℕ → Set ℝ := fun p ↦ if p.1 = 0 then Set.Iic (1 / 8 : ℝ) else Set.Ioi (7 / 8)
    let Bad (n : ℕ) : Set (MultiSegmentSample 1) := (S n : Set (Fin 2 × ℕ)).pi A
    let Err (n : ℕ) : Set (MultiSegmentSample 1) :=
      {ω | ∃ m : Fin 2, (1 / 64 : ℝ) ≤ ⨆ u : ℝ, |segmentEmpiricalCdf (fun i ↦
      oneChangeObs n i ω) (extendEndpoints n (oneChangePoints n) m.castSucc)
        (extendEndpoints n (oneChangePoints n) m.succ) u - cdf (oneChangeMu m) u|}
    refine not_tendsto_one_of_bad oneChangeMeasure (Bad := Bad) (Err := Err) (c := 1 / 16)
      (by norm_num) (Eventually.of_forall fun n ↦ (prob_pi_finset oneChangeMu (S n) A fun p _ ↦ by
        dsimp [A]; split_ifs <;> [exact measurableSet_Iic; exact measurableSet_Ioi]).1)
      (Eventually.of_forall fun n ↦ ?_) (tendsto_prob_ks_ge oneChangeMu onePts_mem tendsto_gap_one
        (by norm_num)) ?_
    · rw [show oneChangeMeasure.real (Bad n) =
      ∏ p ∈ S n, (oneChangeMu p.1).real (A p) from (prob_pi_finset
          oneChangeMu (S n) A fun p _ ↦ by dsimp [A]; split_ifs <;> [exact measurableSet_Iic; exact
            measurableSet_Ioi]).2, show S n = insert ((0 : Fin 2), 0) {((1 : Fin 2), n - 1 - n / 2)}
          from rfl, Finset.prod_insert (by simp), Finset.prod_singleton]
      have h0 : (oneChangeMu 0).real (A (0, 0)) = 1 / 4 := (by
        change (oneChangeMu 0).real (Set.Iic (1 / 8 : ℝ)) =
          1 / 4; rw [← cdf_eq_real, cdf_one0]; norm_num)
      have h1 : (oneChangeMu 1).real (A (1, n - 1 - n / 2)) = 1 / 4 := (by
        change (oneChangeMu 1).real (Set.Ioi (7 / 8 : ℝ)) = 1 / 4
        rw [← Set.compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, ← cdf_eq_real,
          cdf_one1]; norm_num)
      rw [h0, h1]; norm_num
    · filter_upwards [eventually_ge_atTop 64, hζ.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) <
        1 / 2048))] with n hn hζ_lt ω hBad hErr hGood
      let x : Fin n → ℝ := fun i ↦ oneChangeObs n i ω; set h := n / 2; have hτ_mem := onePts_mem n
        (by omega)
      have hks1 (u : ℝ) : |segmentEmpiricalCdf x h n u - cdf (oneChangeMu 1) u| < 1 / 64 := by
        have hp := ks_pt_lt_of_not_err hτ_mem hErr 1 u
        rwa [show extendEndpoints n (oneChangePoints n) (1 : Fin 2).succ =
          n from extendEndpoints_last n _] at hp
      have hx0 : x ⟨0, by omega⟩ ≤ 1 / 8 := by
        rw [show x ⟨0, by omega⟩ = ω (0, 0) from obs_eq_of_mem hτ_mem (m := 0) (i := ⟨0, by omega⟩)
          (by simp) (by change 0 < h; omega) ω]; simpa [A] using hBad (0, 0) (by simp [S])
      have hxn : 7 / 8 < x ⟨n - 1, by omega⟩ := by
        rw [show x ⟨n - 1, by omega⟩ = ω (1, n - 1 - h) from obs_eq_of_mem hτ_mem (m := 1)
          (i := ⟨n - 1, by omega⟩) (by change h ≤ n - 1; omega)
          (by rw [show extendEndpoints n (oneChangePoints n) (1 : Fin 2).succ =
            n from extendEndpoints_last n _]; omega) ω]
        simpa [A] using hBad (1, n - 1 - h) (by simp [S, h])
      let t_vec := optimalChangePoints x 1; set t := t_vec 0
      have ht_eq : optimalChangePoints x 1 = ![t] := by ext i; fin_cases i; rfl
      have ht_bnd := (mem_strictChangePointFinset_iff.mp
        (optimalChangePoints_spec x (by omega : 1 < n)).1).2 0
      have hdrop : 1 / 2048 ≤ minClusterVarRisk x 1 - minClusterVarRisk x 2 := by
        rw [← clusterVarRisk_optimalChangePoints x (by omega), ht_eq]
        rcases le_or_gt h t with hge | hlt
        · exact e4b_drop_ge hn x hge ht_bnd.2 hx0 (ks_pt_lt_of_not_err hτ_mem hErr 0) hks1
        · exact e4b_drop_lt hn x ht_bnd.1 hlt hxn hks1
      have hbic := (optimalChangeCount_spec x (ζ n) 2).2 2 (by simp)
      rw [(hGood : optimalChangeCount x (ζ n) 2 = 1), bicObjective_def, bicObjective_def] at hbic
      have : ζ n < 1 / 2048 := Set.mem_Iio.mp hζ_lt; norm_num at hbic; linarith
  refine ⟨hind, hreg, hcons, hident, hmain, fun κ₀ ↦ ?_⟩
  have hlim : Tendsto (fun n : ℕ ↦ κ₀ * (2 : ℝ) ^ 3 * Real.log 2 ^ 2 * Real.log (minSegmentGap n
      (oneChangePoints n) : ℝ) ^ 2 / (minSegmentGap n (oneChangePoints n) : ℝ)) atTop (𝓝 0) := by
    have hlog : Tendsto (fun x : ℝ ↦ Real.log x ^ 2 / x) atTop (𝓝 0) :=
      (by simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero)
    simpa [mul_div_assoc] using (tendsto_const_nhds (x := κ₀ * (2 : ℝ) ^ 3 * Real.log 2 ^ 2)).mul
      (hlog.comp (tendsto_natCast_atTop_atTop.comp tendsto_gap_one))
  exact ⟨hlim, hmain _ hlim⟩
end Papers.arxiv_2607_12369
