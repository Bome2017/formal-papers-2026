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

public import Papers.arxiv_2610_16055.UpperBoundMeasurability

import TauCeti.Probability.Independence.InfinitePi

/-!
# Worst-Case Detection Delay Upper Bound for `m`E-RCUSUM

This module formalizes Theorem 4 (`\label{thm:upper-bound}`) of Lubenia and Banerjee,
*Robust Quickest Change Detection with Cost-Efficient Experiment Design and Unknown Post-Change
Model* (`arXiv:2610.16055v1`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2610.16055».lintegral_mercStopTimeFrom_le_cusum_add_const` — geometric
  renewal-cycle upper bound comparing `mercStopTimeFrom` with the top-experiment CUSUM stopping
  time under `preLaw G`.
* `Papers.«arxiv-2610.16055».wadd_mercPolicyOfModel_le` — uniform worst-case change-point
  reduction `wadd M.F G (mercPolicyOfModel M p) ≤ E_{Gbar}[τ_{RC}^m] + K_{m-1} / q + K_{m-1}`.
* `Papers.«arxiv-2610.16055».thm_upper_bound` — asymptotic upper bound
  `⨆ G ∈ Set.pi Set.univ M.𝒢, wadd M.F G ψ ≤ ENNReal.ofReal ((1 + ε) * A / M.klReal ⟨m - 1, _⟩)`
  for all sufficiently large `A` (`\label{thm:upper-bound}`).
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators

namespace Papers.arxiv_2610_16055

/-! ### Geometric Renewal-Cycle Upper Bound -/

section RenewalBound

private lemma cusumStoppingTime_comp {α : Type*} (f : ℕ → α → ℝ) (A : ℝ) (x : ℕ → α) :
    cusumStoppingTime (fun k y ↦ f k (y k)) A x =
      cusumStoppingTime (fun k (y : ℕ → ℝ) ↦ y k) A (fun k ↦ f k (x k)) := by
  have hproc : ∀ n : ℕ,
      cusumProcess (fun k y ↦ f k (y k)) n x =
        cusumProcess (fun k (y : ℕ → ℝ) ↦ y k) n (fun k ↦ f k (x k)) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => simp only [cusumProcess_succ, ih]
  simp only [cusumStoppingTime_def, hproc]

private lemma measurable_toENNReal_cusumStoppingTime_coord (A : ℝ) :
    Measurable (fun x : ℕ → ℝ ↦
      ENat.toENNReal (cusumStoppingTime (fun k (y : ℕ → ℝ) ↦ y k) A x)) := by
  refine (measurable_of_countable (fun t : WithTop ℕ ↦ ENat.toENNReal t)).comp ?_
  refine measurable_withTop_nat_of_le fun n ↦ ?_
  have heq :
      {x : ℕ → ℝ | cusumStoppingTime (fun k (y : ℕ → ℝ) ↦ y k) A x ≤ (n : WithTop ℕ)} =
        ⋃ k ∈ Finset.range (n + 1),
          {x : ℕ → ℝ | A ≤ cusumProcess (fun j (y : ℕ → ℝ) ↦ y j) k x} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range, exists_prop, Nat.lt_succ_iff]
    exact cusumStoppingTime_le_iff
  rw [heq]
  refine Finset.measurableSet_biUnion _ fun k _ ↦ ?_
  have hproc : ∀ j : ℕ,
      Measurable (fun x : ℕ → ℝ ↦ cusumProcess (fun r (y : ℕ → ℝ) ↦ y r) j x) := by
    intro j
    induction j with
    | zero => simp [measurable_const]
    | succ j ih =>
      simp only [cusumProcess_succ]
      exact (ih.add (measurable_pi_apply j)).max measurable_const
  exact measurableSet_le measurable_const (hproc k)

private lemma measurableSet_forall_nonneg_partialSum_coord :
    MeasurableSet
      {x : ℕ → ℝ | ∀ n : ℕ, 0 ≤ partialSumProcess (fun k (y : ℕ → ℝ) ↦ y k) n x} := by
  have heq :
      {x : ℕ → ℝ | ∀ n : ℕ, 0 ≤ partialSumProcess (fun k (y : ℕ → ℝ) ↦ y k) n x} =
        ⋂ n : ℕ, {x : ℕ → ℝ | 0 ≤ partialSumProcess (fun k (y : ℕ → ℝ) ↦ y k) n x} := by
    ext x; simp
  rw [heq]
  refine MeasurableSet.iInter fun n ↦ measurableSet_le measurable_const ?_
  rw [partialSumProcess_def]
  exact Finset.measurable_sum _ fun k _ ↦ measurable_pi_apply k

private lemma preLaw_map_ZTop {m : ℕ} {𝓧 : Fin m → Type*} [∀ i, MeasurableSpace (𝓧 i)]
    (hm : 2 ≤ m) (G : ∀ i : Fin m, Measure (𝓧 i)) [∀ i, IsProbabilityMeasure (G i)]
    {llrFn : ∀ i : Fin m, 𝓧 i → ℝ} (hllr : ∀ i : Fin m, Measurable (llrFn i)) :
    (preLaw G).map (fun (ω : ExpSample m 𝓧) (k : ℕ) ↦ ZTop hm llrFn k ω) =
      Measure.infinitePi fun _ : ℕ ↦ (G ⟨m - 1, by omega⟩).map (llrFn ⟨m - 1, by omega⟩) := by
  let iTop : Fin m := ⟨m - 1, by omega⟩
  have hZ_eq : (fun (ω : ExpSample m 𝓧) (k : ℕ) ↦ ZTop hm llrFn k ω) =
      fun ω k ↦ llrFn iTop (ω k iTop) := by
    funext ω k; rw [ZTop_apply]
  have hmeas_step :
      ∀ _ : ℕ, Measurable (fun x : ∀ i : Fin m, 𝓧 i ↦ llrFn iTop (x iTop)) :=
    fun _ ↦ (hllr iTop).comp (measurable_pi_apply iTop)
  rw [hZ_eq, preLaw_def, Measure.infinitePi_map_pi (fun _ : ℕ ↦ preStepMeasure G) hmeas_step]
  congr 1
  funext k
  have hcomp_step :
      (fun x : ∀ i : Fin m, 𝓧 i ↦ llrFn iTop (x iTop)) =
        (llrFn iTop) ∘ fun f : ∀ i : Fin m, 𝓧 i ↦ f iTop := rfl
  rw [hcomp_step, ← Measure.map_map (hllr iTop) (measurable_pi_apply iTop), preStepMeasure_apply,
    Measure.pi_map_eval]
  simp only [measure_univ, Finset.prod_const_one, one_smul]
  rfl

private lemma lintegral_cusumStoppingTime_preLaw_le {m : ℕ} {𝓧 : Fin m → Type*}
    [∀ i, MeasurableSpace (𝓧 i)] (M : RobustQCDModel m 𝓧) (p : MERCUSUMParams m)
    {G : ∀ i : Fin m, Measure (𝓧 i)} (hG : G ∈ Set.pi Set.univ M.𝒢) :
    let llrFn : ∀ i : Fin m, 𝓧 i → ℝ := fun i ↦ MeasureTheory.llr (M.Gbar i) (M.F i)
    ∫⁻ ω, ENat.toENNReal (cusumStoppingTime (ZTop M.hm llrFn) p.A ω) ∂(preLaw G) ≤
      ∫⁻ ω, ENat.toENNReal (cusumStoppingTime (ZTop M.hm llrFn) p.A ω) ∂(preLaw M.Gbar) := by
  dsimp only
  let iTop : Fin m := ⟨m - 1, by have := M.hm; omega⟩
  let llrFn : ∀ i : Fin m, 𝓧 i → ℝ := fun i ↦ MeasureTheory.llr (M.Gbar i) (M.F i)
  have hllr : ∀ i : Fin m, Measurable (llrFn i) := fun i ↦ MeasureTheory.measurable_llr _ _
  have hG_prob : ∀ i, IsProbabilityMeasure (G i) :=
    fun i ↦ (M.hasLFL i).isProbabilityMeasure_mem (hG i (Set.mem_univ i))
  let _ := hG_prob
  have hZ_meas : Measurable (fun (ω : ExpSample m 𝓧) (k : ℕ) ↦ ZTop M.hm llrFn k ω) :=
    Measurable.of_eval fun k ↦ by
      simp only [ZTop_apply]
      exact (hllr iTop).comp ((measurable_pi_apply iTop).comp (measurable_pi_apply k))
  have hcomp_pt : ∀ ω : ExpSample m 𝓧,
      ENat.toENNReal (cusumStoppingTime (ZTop M.hm llrFn) p.A ω) =
        ENat.toENNReal (cusumStoppingTime (fun k (y : ℕ → ℝ) ↦ y k) p.A
          (fun k ↦ ZTop M.hm llrFn k ω)) := by
    intro ω
    refine congrArg ENat.toENNReal ?_
    simp_rw [ZTop_def]
    exact cusumStoppingTime_comp (fun _ (y : ∀ i : Fin m, 𝓧 i) ↦ llrFn iTop (y iTop)) p.A ω
  have hlint_congr : ∀ μ : Measure (ExpSample m 𝓧),
      (∫⁻ ω, ENat.toENNReal (cusumStoppingTime (ZTop M.hm llrFn) p.A ω) ∂μ) =
        ∫⁻ ω, ENat.toENNReal (cusumStoppingTime (fun k (y : ℕ → ℝ) ↦ y k) p.A
          (fun k ↦ ZTop M.hm llrFn k ω)) ∂μ :=
    fun μ ↦ lintegral_congr hcomp_pt
  rw [hlint_congr (preLaw G), hlint_congr (preLaw M.Gbar)]
  rw [← lintegral_map (measurable_toENNReal_cusumStoppingTime_coord p.A) hZ_meas,
    ← lintegral_map (measurable_toENNReal_cusumStoppingTime_coord p.A) hZ_meas,
    preLaw_map_ZTop M.hm G hllr, preLaw_map_ZTop M.hm M.Gbar hllr]
  have hdom :
      IsStochasticallyDominated ((M.Gbar iTop).map (llrFn iTop)) ((G iTop).map (llrFn iTop)) :=
    (M.hasLFL iTop).isStochasticallyDominated (hG iTop (Set.mem_univ iTop))
  have _ : IsProbabilityMeasure ((M.Gbar iTop).map (llrFn iTop)) :=
    ⟨by rw [Measure.map_apply (hllr iTop) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  exact ProbabilityTheory.lintegral_cusumStoppingTime_le_of_isStochasticallyDominated hdom p.A

private lemma lfl_ZTop_iid_kl {m : ℕ} {𝓧 : Fin m → Type*} [∀ i, MeasurableSpace (𝓧 i)]
    (M : RobustQCDModel m 𝓧) :
    let iTop : Fin m := ⟨m - 1, by have := M.hm; omega⟩
    let llrFn : ∀ i : Fin m, 𝓧 i → ℝ := fun i ↦ MeasureTheory.llr (M.Gbar i) (M.F i)
    let ZT : ℕ → ExpSample m 𝓧 → ℝ := ZTop M.hm llrFn
    (∀ k, Measurable (ZT k)) ∧
      iIndepFun ZT (preLaw M.Gbar) ∧
      (∀ k, IdentDistrib (ZT k) (ZT 0) (preLaw M.Gbar) (preLaw M.Gbar)) ∧
      Integrable (ZT 0) (preLaw M.Gbar) ∧
      ∫ ω, ZT 0 ω ∂(preLaw M.Gbar) = M.klReal iTop := by
  let iTop : Fin m := ⟨m - 1, by have := M.hm; omega⟩
  let llrFn : ∀ i : Fin m, 𝓧 i → ℝ := fun i ↦ MeasureTheory.llr (M.Gbar i) (M.F i)
  let ZT : ℕ → ExpSample m 𝓧 → ℝ := ZTop M.hm llrFn
  have hllr : ∀ i : Fin m, Measurable (llrFn i) := fun i ↦ MeasureTheory.measurable_llr _ _
  have hZT_eq : ZT = fun k ω ↦ llrFn iTop (ω k iTop) := ZTop_def M.hm llrFn
  have hmeas : ∀ k, Measurable (ZT k) := fun k ↦ by
    rw [hZT_eq]
    exact (hllr iTop).comp ((measurable_pi_apply iTop).comp (measurable_pi_apply k))
  have hindep : iIndepFun ZT (preLaw M.Gbar) := by
    rw [hZT_eq, preLaw_def]
    exact (TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ ↦ preStepMeasure M.Gbar)).comp
      (fun _ x ↦ llrFn iTop (x iTop)) (fun _ ↦ (hllr iTop).comp (measurable_pi_apply iTop))
  have hident : ∀ k, IdentDistrib (ZT k) (ZT 0) (preLaw M.Gbar) (preLaw M.Gbar) := fun k ↦ by
    rw [hZT_eq, preLaw_def]
    exact (Measure.identDistrib_eval_infinitePi (preStepMeasure M.Gbar) k 0).comp
      ((hllr iTop).comp (measurable_pi_apply iTop))
  have hcoord0 : (preLaw M.Gbar).map (fun ω : ExpSample m 𝓧 ↦ ω 0 iTop) = M.Gbar iTop := by
    have hcomp_coord :
        (fun ω : ExpSample m 𝓧 ↦ ω 0 iTop) = Function.eval iTop ∘ Function.eval 0 := rfl
    rw [hcomp_coord, ← Measure.map_map (measurable_pi_apply iTop) (measurable_pi_apply 0),
      preLaw_def, Measure.infinitePi_map_eval, preStepMeasure_apply, Measure.pi_map_eval]
    simp
  have h0_meas : Measurable (fun ω : ExpSample m 𝓧 ↦ ω 0 iTop) :=
    (measurable_pi_apply iTop).comp (measurable_pi_apply 0)
  have hint : Integrable (ZT 0) (preLaw M.Gbar) := by
    rw [hZT_eq]
    exact (integrable_map_measure (hllr iTop).aestronglyMeasurable h0_meas.aemeasurable).mp
      (hcoord0.symm ▸ M.integrable_llr iTop)
  have hmean : ∫ ω, ZT 0 ω ∂(preLaw M.Gbar) = M.klReal iTop := by
    rw [hZT_eq]
    change ∫ ω, llrFn iTop (ω 0 iTop) ∂(preLaw M.Gbar) = M.klReal iTop
    rw [← integral_map h0_meas.aemeasurable (hllr iTop).aestronglyMeasurable, hcoord0,
      M.integral_llr_eq_klReal iTop]
  exact ⟨hmeas, hindep, hident, hint, hmean⟩

private lemma pos_q_lfl {m : ℕ} {𝓧 : Fin m → Type*} [∀ i, MeasurableSpace (𝓧 i)]
    (M : RobustQCDModel m 𝓧) :
    let llrFn : ∀ i : Fin m, 𝓧 i → ℝ := fun i ↦ MeasureTheory.llr (M.Gbar i) (M.F i)
    let q : ℝ :=
      ((preLaw M.Gbar) {ω | ∀ n : ℕ, 0 ≤ partialSumProcess (ZTop M.hm llrFn) n ω}).toReal
    0 < q ∧ q ≤ 1 := by
  let iTop : Fin m := ⟨m - 1, by have := M.hm; omega⟩
  let llrFn : ∀ i : Fin m, 𝓧 i → ℝ := fun i ↦ MeasureTheory.llr (M.Gbar i) (M.F i)
  let ZT := ZTop M.hm llrFn
  obtain ⟨hmeas, hindep, hident, hint, hmean⟩ := lfl_ZTop_iid_kl M
  have hμ_pos : 0 < ∫ ω, ZT 0 ω ∂(preLaw M.Gbar) := hmean ▸ M.klReal_pos iTop
  have hpos := ProbabilityTheory.pos_measure_forall_nonneg_partialSumProcess
    hmeas hindep hident hint hμ_pos
  have hle_one : (preLaw M.Gbar) {ω | ∀ n : ℕ, 0 ≤ partialSumProcess ZT n ω} ≤ 1 :=
    (measure_mono (Set.subset_univ _)).trans (by simp)
  have hne_top : (preLaw M.Gbar) {ω | ∀ n : ℕ, 0 ≤ partialSumProcess ZT n ω} ≠ ⊤ :=
    measure_ne_top _ _
  refine ⟨ENNReal.toReal_pos hpos.ne' hne_top, ?_⟩
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (ENNReal.ofReal_one ▸ hle_one)

private lemma preLaw_firstDropTime_ne_top_le {m : ℕ} {𝓧 : Fin m → Type*}
    [∀ i, MeasurableSpace (𝓧 i)] (M : RobustQCDModel m 𝓧) (p : MERCUSUMParams m)
    {G : ∀ i : Fin m, Measure (𝓧 i)} (hG : G ∈ Set.pi Set.univ M.𝒢)
    {s₀ : MERCUSUMState m} (hs₀_lvl : s₀.lvl = m) (hs₀_stat : 0 ≤ s₀.stat) :
    let llrFn : ∀ i : Fin m, 𝓧 i → ℝ := fun i ↦ MeasureTheory.llr (M.Gbar i) (M.F i)
    let q : ℝ :=
      ((preLaw M.Gbar) {ω | ∀ n : ℕ, 0 ≤ partialSumProcess (ZTop M.hm llrFn) n ω}).toReal
    (preLaw G) {ω | firstDropTime M.hm p llrFn s₀ ω ≠ ⊤} ≤ ENNReal.ofReal (1 - q) := by
  let iTop : Fin m := ⟨m - 1, by have := M.hm; omega⟩
  let llrFn : ∀ i : Fin m, 𝓧 i → ℝ := fun i ↦ MeasureTheory.llr (M.Gbar i) (M.F i)
  let ZT := ZTop M.hm llrFn
  have hllr : ∀ i : Fin m, Measurable (llrFn i) := fun i ↦ MeasureTheory.measurable_llr _ _
  have hG_prob : ∀ i, IsProbabilityMeasure (G i) :=
    fun i ↦ (M.hasLFL i).isProbabilityMeasure_mem (hG i (Set.mem_univ i))
  let _ := hG_prob
  let SG : Set (ExpSample m 𝓧) := {ω | ∀ n : ℕ, 0 ≤ partialSumProcess ZT n ω}
  have hsub : {ω | firstDropTime M.hm p llrFn s₀ ω ≠ ⊤} ⊆ SGᶜ := by
    intro ω hne hmem
    simp only [SG, Set.mem_ofPred_eq, ZT, ZTop_def] at hmem
    exact hne (firstDropTime_eq_top_of_forall_nonneg_partialSum M.hm p llrFn hs₀_lvl hs₀_stat hmem)
  have hSG_meas : MeasurableSet SG := by
    have heq : SG = ⋂ n : ℕ, {ω | 0 ≤ partialSumProcess ZT n ω} := by ext ω; simp [SG]
    rw [heq]
    refine MeasurableSet.iInter fun n ↦ measurableSet_le measurable_const ?_
    simp only [partialSumProcess_def, ZT, ZTop_apply]
    exact Finset.measurable_sum _ fun k _ ↦
      (hllr iTop).comp ((measurable_pi_apply iTop).comp (measurable_pi_apply k))
  have hZ_meas : Measurable (fun (ω : ExpSample m 𝓧) (k : ℕ) ↦ ZT k ω) :=
    Measurable.of_eval fun k ↦ by
      simp only [ZT, ZTop_apply]
      exact (hllr iTop).comp ((measurable_pi_apply iTop).comp (measurable_pi_apply k))
  have hpre_SG : SG = (fun (ω : ExpSample m 𝓧) (k : ℕ) ↦ ZT k ω) ⁻¹'
      {x : ℕ → ℝ | ∀ n : ℕ, 0 ≤ partialSumProcess (fun k (y : ℕ → ℝ) ↦ y k) n x} := by
    ext ω
    simp only [SG, Set.mem_ofPred_eq, Set.mem_preimage]
    have hps : ∀ n : ℕ,
        partialSumProcess ZT n ω =
          partialSumProcess (fun k (y : ℕ → ℝ) ↦ y k) n (fun k ↦ ZT k ω) := by
      intro n
      simp only [partialSumProcess_def]
    simp_rw [hps]
  have hdom :
      IsStochasticallyDominated ((M.Gbar iTop).map (llrFn iTop)) ((G iTop).map (llrFn iTop)) :=
    (M.hasLFL iTop).isStochasticallyDominated (hG iTop (Set.mem_univ iTop))
  have _ : IsProbabilityMeasure ((M.Gbar iTop).map (llrFn iTop)) :=
    ⟨by rw [Measure.map_apply (hllr iTop) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hle_SG : (preLaw M.Gbar) SG ≤ (preLaw G) SG := by
    rw [hpre_SG, ← Measure.map_apply hZ_meas measurableSet_forall_nonneg_partialSum_coord,
      ← Measure.map_apply hZ_meas measurableSet_forall_nonneg_partialSum_coord,
      preLaw_map_ZTop M.hm M.Gbar hllr, preLaw_map_ZTop M.hm G hllr]
    exact ProbabilityTheory.measure_forall_nonneg_partialSum_le_of_isStochasticallyDominated hdom
  have hcompl : (preLaw G) SGᶜ = 1 - (preLaw G) SG := prob_compl_eq_one_sub hSG_meas
  have hq_eq : ENNReal.ofReal ((preLaw M.Gbar) SG).toReal = (preLaw M.Gbar) SG :=
    ENNReal.ofReal_toReal (measure_ne_top _ _)
  calc (preLaw G) {ω | firstDropTime M.hm p llrFn s₀ ω ≠ ⊤}
      ≤ (preLaw G) SGᶜ := measure_mono hsub
    _ = 1 - (preLaw G) SG := hcompl
    _ ≤ 1 - (preLaw M.Gbar) SG := tsub_le_tsub_left hle_SG 1
    _ = ENNReal.ofReal 1 - ENNReal.ofReal ((preLaw M.Gbar) SG).toReal := by
        rw [ENNReal.ofReal_one, hq_eq]
    _ = ENNReal.ofReal (1 - ((preLaw M.Gbar) SG).toReal) := by
        rw [ENNReal.ofReal_sub _ ENNReal.toReal_nonneg]

private lemma lintegral_split_drop {m : ℕ} {𝓧 : Fin m → Type*} [∀ i, MeasurableSpace (𝓧 i)]
    (hm : 2 ≤ m) (p : MERCUSUMParams m) {llrFn : ∀ i : Fin m, 𝓧 i → ℝ}
    (hllr : ∀ i : Fin m, Measurable (llrFn i)) (s₀ : MERCUSUMState m)
    (μ : Measure (ExpSample m 𝓧)) {f : ExpSample m 𝓧 → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, f ω ∂μ =
      (∫⁻ ω in goodDropSet hm p llrFn s₀, f ω ∂μ) +
        ∑' r₁ : ℕ, if 1 ≤ r₁ then ∫⁻ ω in dropSet hm p llrFn s₀ r₁, f ω ∂μ else 0 := by
  have hpt : ∀ ω : ExpSample m 𝓧,
      f ω = (goodDropSet hm p llrFn s₀).indicator f ω +
        ∑' r₁ : ℕ, if 1 ≤ r₁ then (dropSet hm p llrFn s₀ r₁).indicator f ω else 0 := by
    intro ω
    cases hdrop : firstDropTime hm p llrFn s₀ ω with
    | top =>
      have hgood : ω ∈ goodDropSet hm p llrFn s₀ :=
        (mem_goodDropSet_iff ..).mpr (Or.inl hdrop)
      have hnot : ∀ r₁, ω ∉ dropSet hm p llrFn s₀ r₁ := fun r₁ h ↦
        Set.disjoint_left.mp (disjoint_goodDropSet_dropSet hm p llrFn s₀ r₁) hgood h
      simp [Set.indicator_of_mem hgood, Set.indicator_of_notMem, hnot]
    | coe r₁ =>
      have hr₁_pos : 1 ≤ r₁ := ((firstDropTime_eq_coe_iff hm p llrFn s₀ r₁ ω).mp hdrop).1.1
      by_cases hlt : cusumFromStopTime s₀.stat (ZTop hm llrFn) p.A ω < (r₁ : WithTop ℕ)
      · have hgood : ω ∈ goodDropSet hm p llrFn s₀ :=
          (mem_goodDropSet_iff ..).mpr (Or.inr ⟨r₁, hr₁_pos, hdrop, hlt⟩)
        have hnot : ∀ r', ω ∉ dropSet hm p llrFn s₀ r' := fun r' h ↦
          Set.disjoint_left.mp (disjoint_goodDropSet_dropSet hm p llrFn s₀ r') hgood h
        simp [Set.indicator_of_mem hgood, Set.indicator_of_notMem, hnot]
      · have hdrop_mem : ω ∈ dropSet hm p llrFn s₀ r₁ :=
          (mem_dropSet_iff ..).mpr ⟨hdrop, hlt⟩
        have hnot_good : ω ∉ goodDropSet hm p llrFn s₀ := fun hgood ↦
          Set.disjoint_left.mp (disjoint_goodDropSet_dropSet hm p llrFn s₀ r₁) hgood hdrop_mem
        rw [Set.indicator_of_notMem hnot_good, zero_add]
        rw [tsum_eq_single r₁ fun r' hr' ↦ by
          by_cases h1 : 1 ≤ r'
          · have hnot : ω ∉ dropSet hm p llrFn s₀ r' := fun h ↦
              Set.disjoint_left.mp (pairwiseDisjoint_dropSet hm p llrFn s₀ hr'.symm) hdrop_mem h
            simp only [h1, ↓reduceIte, Set.indicator_of_notMem hnot]
          · simp only [h1, ↓reduceIte]]
        simp only [hr₁_pos, ↓reduceIte, Set.indicator_of_mem hdrop_mem]
  have hfun : f = fun ω ↦ (goodDropSet hm p llrFn s₀).indicator f ω +
      ∑' r₁ : ℕ, if 1 ≤ r₁ then (dropSet hm p llrFn s₀ r₁).indicator f ω else 0 :=
    funext hpt
  have hgood_meas : MeasurableSet (goodDropSet hm p llrFn s₀) :=
    measurableSet_goodDropSet hm p hllr s₀
  have hterm_meas : ∀ r₁ : ℕ, Measurable (fun ω ↦
      if 1 ≤ r₁ then (dropSet hm p llrFn s₀ r₁).indicator f ω else 0) := fun r₁ ↦ by
    by_cases hr₁ : 1 ≤ r₁
    · simp only [hr₁, ↓reduceIte]
      have hset : MeasurableSet (dropSet hm p llrFn s₀ r₁) :=
        (TauCeti.Probability.blockSigma_le _ fun _ _ ↦ measurable_pi_apply _) _
          (measurableSet_dropSet_blockSigma hm p hllr s₀ hr₁)
      exact hf.indicator hset
    · simp only [hr₁, ↓reduceIte]
      exact measurable_const
  conv_lhs => rw [hfun]
  rw [lintegral_add_left (hf.indicator hgood_meas), lintegral_indicator hgood_meas,
    lintegral_tsum fun r₁ ↦ (hterm_meas r₁).aemeasurable]
  congr 1
  refine tsum_congr fun r₁ ↦ ?_
  by_cases hr₁ : 1 ≤ r₁
  · simp only [hr₁, ↓reduceIte]
    have hset : MeasurableSet (dropSet hm p llrFn s₀ r₁) :=
      (TauCeti.Probability.blockSigma_le _ fun _ _ ↦ measurable_pi_apply _) _
        (measurableSet_dropSet_blockSigma hm p hllr s₀ hr₁)
    rw [lintegral_indicator hset]
  · simp [hr₁]

private noncomputable def headCycle {m : ℕ} {𝓧 : Fin m → Type*}
    [∀ i, MeasurableSpace (𝓧 i)] (M : RobustQCDModel m 𝓧) (p : MERCUSUMParams m)
    (G : ∀ i : Fin m, Measure (𝓧 i)) (s₀ : MERCUSUMState m) : ℝ≥0∞ :=
  let llrFn : ∀ i : Fin m, 𝓧 i → ℝ := fun i ↦ MeasureTheory.llr (M.Gbar i) (M.F i)
  let ZT := ZTop M.hm llrFn
  (∫⁻ ω in goodDropSet M.hm p llrFn s₀,
    ENat.toENNReal (cusumFromStopTime s₀.stat ZT p.A ω) ∂(preLaw G)) +
  ∑' r₁ : ℕ, if 1 ≤ r₁ then ∫⁻ _ in dropSet M.hm p llrFn s₀ r₁, (r₁ : ℝ≥0∞) ∂(preLaw G) else 0

private noncomputable def pDrop {m : ℕ} {𝓧 : Fin m → Type*}
    [∀ i, MeasurableSpace (𝓧 i)] (M : RobustQCDModel m 𝓧) (p : MERCUSUMParams m)
    (G : ∀ i : Fin m, Measure (𝓧 i)) (s₀ : MERCUSUMState m) : ℝ≥0∞ :=
  let llrFn : ∀ i : Fin m, 𝓧 i → ℝ := fun i ↦ MeasureTheory.llr (M.Gbar i) (M.F i)
  ∑' r₁ : ℕ, if 1 ≤ r₁ then (preLaw G) (dropSet M.hm p llrFn s₀ r₁) else 0

private lemma cycle_ineq_cusum {m : ℕ} {𝓧 : Fin m → Type*} [∀ i, MeasurableSpace (𝓧 i)]
    (M : RobustQCDModel m 𝓧) (p : MERCUSUMParams m)
    {G : ∀ i : Fin m, Measure (𝓧 i)} (hG : G ∈ Set.pi Set.univ M.𝒢)
    {s₀ : MERCUSUMState m} (hs₀_valid : ValidSubState p s₀) (hs₀_lvl : s₀.lvl = m)
    (hs₀_stat : 0 ≤ s₀.stat) :
    let llrFn : ∀ i : Fin m, 𝓧 i → ℝ := fun i ↦ MeasureTheory.llr (M.Gbar i) (M.F i)
    let ZT := ZTop M.hm llrFn
    let P := preLaw G
    let E_C := ∫⁻ ω, ENat.toENNReal (cusumStoppingTime ZT p.A ω) ∂P
    headCycle M p G s₀ + pDrop M p G s₀ * E_C ≤ E_C := by
  dsimp only
  rw [headCycle, pDrop]
  let llrFn : ∀ i : Fin m, 𝓧 i → ℝ := fun i ↦ MeasureTheory.llr (M.Gbar i) (M.F i)
  let ZT := ZTop M.hm llrFn
  let P := preLaw G
  let iTop : Fin m := ⟨m - 1, by have := M.hm; omega⟩
  have hllr : ∀ i : Fin m, Measurable (llrFn i) := fun i ↦ MeasureTheory.measurable_llr _ _
  have hG_prob : ∀ i, IsProbabilityMeasure (G i) :=
    fun i ↦ (M.hasLFL i).isProbabilityMeasure_mem (hG i (Set.mem_univ i))
  let _ := hG_prob
  let f : ExpSample m 𝓧 → ℝ≥0∞ := fun ω ↦ ENat.toENNReal (cusumStoppingTime ZT p.A ω)
  have hf_meas : Measurable f := by
    have hcomp : f = fun ω ↦
        ENat.toENNReal
          (cusumStoppingTime (fun k (y : ℕ → ℝ) ↦ y k) p.A (fun k ↦ ZT k ω)) := by
      funext ω
      refine congrArg ENat.toENNReal ?_
      simp_rw [ZT, ZTop_def]
      exact cusumStoppingTime_comp (fun _ (y : ∀ i : Fin m, 𝓧 i) ↦ llrFn iTop (y iTop)) p.A ω
    rw [hcomp]
    refine (measurable_toENNReal_cusumStoppingTime_coord p.A).comp (Measurable.of_eval fun k ↦ ?_)
    simp only [ZT, ZTop_apply]
    exact (hllr iTop).comp ((measurable_pi_apply iTop).comp (measurable_pi_apply k))
  have hsplit := lintegral_split_drop M.hm p hllr s₀ P hf_meas
  have hgood_le :
      ∫⁻ ω in goodDropSet M.hm p llrFn s₀,
          ENat.toENNReal (cusumFromStopTime s₀.stat ZT p.A ω) ∂P ≤
        ∫⁻ ω in goodDropSet M.hm p llrFn s₀, f ω ∂P :=
    setLIntegral_mono_ae hf_meas.aemeasurable (Eventually.of_forall fun ω _ ↦
      ENat.toENNReal_mono (cusumFromStopTime_le_cusumStoppingTime hs₀_stat ZT p.hA ω))
  have hdrop_eq : ∀ r₁ : ℕ, 1 ≤ r₁ →
      ∫⁻ ω in dropSet M.hm p llrFn s₀ r₁, f ω ∂P =
        (∫⁻ _ in dropSet M.hm p llrFn s₀ r₁, (r₁ : ℝ≥0∞) ∂P) +
          P (dropSet M.hm p llrFn s₀ r₁) * ∫⁻ ω, f ω ∂P := by
    intro r₁ hr₁
    have hset_block :
        MeasurableSet[TauCeti.Probability.blockSigma (fun k (ω : ExpSample m 𝓧) ↦ ω k)
          (Set.Iio r₁)] (dropSet M.hm p llrFn s₀ r₁) :=
      measurableSet_dropSet_blockSigma M.hm p hllr s₀ hr₁
    have hpt_eq : ∀ ω ∈ dropSet M.hm p llrFn s₀ r₁,
        f ω = (r₁ : ℝ≥0∞) + f (fun k ↦ ω (r₁ + k)) := by
      intro ω hω
      rw [mem_dropSet_iff] at hω
      obtain ⟨hdrop, hnotlt⟩ := hω
      have hle_from : (r₁ : WithTop ℕ) ≤ cusumFromStopTime s₀.stat ZT p.A ω := not_lt.mp hnotlt
      have hle_stop : (r₁ : WithTop ℕ) ≤ cusumStoppingTime ZT p.A ω :=
        hle_from.trans (cusumFromStopTime_le_cusumStoppingTime hs₀_stat ZT p.hA ω)
      have hzero :=
        (cusumFrom_eq_zero_at_firstDropTime M.hm p llrFn hs₀_valid hs₀_lvl hs₀_stat hdrop).2
      rw [← ZTop_def M.hm llrFn] at hzero
      have hcusum0 : cusumFrom 0 ZT r₁ ω = 0 := by
        simpa only [cusumFrom_zero_eq_cusumProcess] using hzero
      have hadd := cusumFromStopTime_eq_add_of_zero p.hA hcusum0
        (by rwa [cusumFromStopTime_zero_eq ZT p.hA ω])
      rw [cusumFromStopTime_zero_eq ZT p.hA ω] at hadd
      have hshift_fn : (fun k (x : ExpSample m 𝓧) ↦ ZT (r₁ + k) x) =
          fun k x ↦ ZT k (fun j ↦ x (r₁ + j)) := by
        funext k x; simp only [ZT, ZTop_apply]
      dsimp only [f]
      let b : ℕ∞ := cusumStoppingTime (fun k x ↦ ZT (r₁ + k) x) p.A ω
      have hadd_enn :
          ENat.toENNReal (cusumStoppingTime ZT p.A ω) = (r₁ : ℝ≥0∞) + ENat.toENNReal b := by
        have hadd' : (cusumStoppingTime ZT p.A ω : ℕ∞) = (r₁ : ℕ∞) + b := hadd
        calc ENat.toENNReal (cusumStoppingTime ZT p.A ω)
            = ENat.toENNReal ((r₁ : ℕ∞) + b) := congrArg ENat.toENNReal hadd'
          _ = ENat.toENNReal (r₁ : ℕ∞) + ENat.toENNReal b := ENat.toENNReal_add _ _
          _ = (r₁ : ℝ≥0∞) + ENat.toENNReal b := by rw [ENat.toENNReal_coe]
      rw [hadd_enn]
      dsimp only [b]
      rw [hshift_fn]
      congr 1
      have hcusum_shift :
          cusumStoppingTime (fun k (x : ExpSample m 𝓧) ↦ ZT k (fun j ↦ x (r₁ + j))) p.A ω =
            cusumStoppingTime ZT p.A (fun j ↦ ω (r₁ + j)) := by
        have hproc : ∀ n : ℕ,
            cusumProcess (fun k (x : ExpSample m 𝓧) ↦ ZT k (fun j ↦ x (r₁ + j))) n ω =
              cusumProcess ZT n (fun j ↦ ω (r₁ + j)) := by
          intro n
          induction n with
          | zero => rfl
          | succ n ih => simp only [cusumProcess_succ, ih]
        simp only [cusumStoppingTime_def, hproc]
      rw [hcusum_shift]
    have hcongr :
        ∫⁻ ω in dropSet M.hm p llrFn s₀ r₁, f ω ∂P =
          ∫⁻ ω in dropSet M.hm p llrFn s₀ r₁, ((r₁ : ℝ≥0∞) + f (fun k ↦ ω (r₁ + k))) ∂P :=
      setLIntegral_congr_fun
        ((TauCeti.Probability.blockSigma_le _ fun _ _ ↦ measurable_pi_apply _) _ hset_block) hpt_eq
    rw [hcongr,
      lintegral_add_left (measurable_const : Measurable fun _ : ExpSample m 𝓧 ↦ (r₁ : ℝ≥0∞))
        (fun ω : ExpSample m 𝓧 ↦ f (fun k ↦ ω (r₁ + k))),
      setLIntegral_shift_preLaw G hset_block hf_meas]
  have htsum_eq :
      (∑' r₁ : ℕ, if 1 ≤ r₁ then ∫⁻ ω in dropSet M.hm p llrFn s₀ r₁, f ω ∂P else 0) =
        (∑' r₁ : ℕ, if 1 ≤ r₁ then ∫⁻ _ in dropSet M.hm p llrFn s₀ r₁, (r₁ : ℝ≥0∞) ∂P else 0) +
          (∑' r₁ : ℕ, if 1 ≤ r₁ then P (dropSet M.hm p llrFn s₀ r₁) else 0) * ∫⁻ ω, f ω ∂P := by
    rw [← ENNReal.tsum_mul_right, ← tsum_add]
    refine tsum_congr fun r₁ ↦ ?_
    by_cases hr₁ : 1 ≤ r₁
    · simp only [hr₁, ↓reduceIte, hdrop_eq r₁ hr₁]
    · simp [hr₁]
  calc (∫⁻ ω in goodDropSet M.hm p llrFn s₀,
          ENat.toENNReal (cusumFromStopTime s₀.stat ZT p.A ω) ∂P) +
        (∑' r₁ : ℕ, if 1 ≤ r₁ then ∫⁻ _ in dropSet M.hm p llrFn s₀ r₁, (r₁ : ℝ≥0∞) ∂P else 0) +
        (∑' r₁ : ℕ, if 1 ≤ r₁ then P (dropSet M.hm p llrFn s₀ r₁) else 0) * ∫⁻ ω, f ω ∂P
      = (∫⁻ ω in goodDropSet M.hm p llrFn s₀,
          ENat.toENNReal (cusumFromStopTime s₀.stat ZT p.A ω) ∂P) +
        ((∑' r₁ : ℕ, if 1 ≤ r₁ then ∫⁻ _ in dropSet M.hm p llrFn s₀ r₁, (r₁ : ℝ≥0∞) ∂P else 0) +
          (∑' r₁ : ℕ, if 1 ≤ r₁ then P (dropSet M.hm p llrFn s₀ r₁) else 0) * ∫⁻ ω, f ω ∂P) := by
          rw [add_assoc]
    _ ≤ (∫⁻ ω in goodDropSet M.hm p llrFn s₀, f ω ∂P) +
        ∑' r₁ : ℕ, if 1 ≤ r₁ then ∫⁻ ω in dropSet M.hm p llrFn s₀ r₁, f ω ∂P else 0 := by
          rw [← htsum_eq]; gcongr
    _ = ∫⁻ ω, f ω ∂P := hsplit.symm

private lemma cycle_eq_remStopTrunc_succ {m : ℕ} {𝓧 : Fin m → Type*}
    [∀ i, MeasurableSpace (𝓧 i)] (M : RobustQCDModel m 𝓧) (p : MERCUSUMParams m)
    {G : ∀ i : Fin m, Measure (𝓧 i)} (hG : G ∈ Set.pi Set.univ M.𝒢)
    {s₀ : MERCUSUMState m} (hs₀_valid : ValidSubState p s₀) (n : ℕ) :
    let llrFn : ∀ i : Fin m, 𝓧 i → ℝ := fun i ↦ MeasureTheory.llr (M.Gbar i) (M.F i)
    let K := sojournBound p.N (m - 1)
    ∫⁻ ω, remStopTrunc M.hm p llrFn (n + 1) s₀ ω ∂(preLaw G) =
      headCycle M p G s₀ +
        pDrop M p G s₀ *
          ((K : ℝ≥0∞) + ∫⁻ ω, remStopTrunc M.hm p llrFn n (mercInitState m) ω ∂(preLaw G)) := by
  dsimp only
  rw [headCycle, pDrop]
  let llrFn : ∀ i : Fin m, 𝓧 i → ℝ := fun i ↦ MeasureTheory.llr (M.Gbar i) (M.F i)
  let ZT := ZTop M.hm llrFn
  let P := preLaw G
  let K := sojournBound p.N (m - 1)
  have hllr : ∀ i : Fin m, Measurable (llrFn i) := fun i ↦ MeasureTheory.measurable_llr _ _
  have hG_prob : ∀ i, IsProbabilityMeasure (G i) :=
    fun i ↦ (M.hasLFL i).isProbabilityMeasure_mem (hG i (Set.mem_univ i))
  let _ := hG_prob
  have hfun : remStopTrunc M.hm p llrFn (n + 1) s₀ = fun ω ↦
      (goodDropSet M.hm p llrFn s₀).indicator
        (fun ω ↦ ENat.toENNReal (cusumFromStopTime s₀.stat ZT p.A ω)) ω +
      ∑' r₁ : ℕ, ∑ d ∈ Finset.Icc 1 K,
        (dropResetSet M.hm p llrFn s₀ r₁ d).indicator
          (fun ω ↦ if 1 ≤ r₁ then (r₁ : ℝ≥0∞) + (K : ℝ≥0∞) +
            remStopTrunc M.hm p llrFn n (mercInitState m) (fun k ↦ ω (r₁ + d + k)) else 0) ω :=
    funext fun ω ↦ remStopTrunc_succ_eq_piecewise M.hm p llrFn hs₀_valid n ω
  have hgood_meas : MeasurableSet (goodDropSet M.hm p llrFn s₀) :=
    measurableSet_goodDropSet M.hm p hllr s₀
  have hcusum_meas := measurable_cusumFromStopTime M.hm hllr s₀.stat p.A
  have htrunc_meas := measurable_remStopTrunc M.hm p hllr n (validSubState_mercInitState p)
  have hterm_d_meas : ∀ r₁ d, d ∈ Finset.Icc 1 K → Measurable (fun ω : ExpSample m 𝓧 ↦
      (dropResetSet M.hm p llrFn s₀ r₁ d).indicator
        (fun ω ↦ if 1 ≤ r₁ then (r₁ : ℝ≥0∞) + (K : ℝ≥0∞) +
          remStopTrunc M.hm p llrFn n (mercInitState m) (fun k ↦ ω (r₁ + d + k)) else 0) ω) := by
    intro r₁ d hd
    by_cases hr₁ : 1 ≤ r₁
    · have hset := (TauCeti.Probability.blockSigma_le _ fun _ _ ↦ measurable_pi_apply _) _
        (measurableSet_dropResetSet_blockSigma M.hm p hllr s₀ hr₁ (Finset.mem_Icc.mp hd).1)
      have hsh : Measurable (fun (ω : ExpSample m 𝓧) (k : ℕ) ↦ ω (r₁ + d + k)) :=
        Measurable.of_eval fun k ↦ measurable_pi_apply (r₁ + d + k)
      have hinner : Measurable (fun ω : ExpSample m 𝓧 ↦
          if 1 ≤ r₁ then (r₁ : ℝ≥0∞) + (K : ℝ≥0∞) +
            remStopTrunc M.hm p llrFn n (mercInitState m) (fun k ↦ ω (r₁ + d + k)) else 0) := by
        simp only [hr₁, ↓reduceIte]
        exact measurable_const.add (htrunc_meas.comp hsh)
      exact hinner.indicator hset
    · have hzero : (dropResetSet M.hm p llrFn s₀ r₁ d).indicator
          (fun ω : ExpSample m 𝓧 ↦ if 1 ≤ r₁ then (r₁ : ℝ≥0∞) + (K : ℝ≥0∞) +
            remStopTrunc M.hm p llrFn n (mercInitState m) (fun k ↦ ω (r₁ + d + k)) else 0) =
          fun _ ↦ 0 := by
        funext ω
        by_cases hmem : ω ∈ dropResetSet M.hm p llrFn s₀ r₁ d <;> simp [hmem, hr₁]
      rw [hzero]
      exact measurable_const
  rw [hfun, lintegral_add_left (hcusum_meas.indicator hgood_meas), lintegral_indicator hgood_meas,
    lintegral_tsum fun r₁ ↦ (Finset.measurable_sum _ (hterm_d_meas r₁)).aemeasurable]
  have htail_r₁ : ∀ r₁ : ℕ,
      (∫⁻ ω, ∑ d ∈ Finset.Icc 1 K,
        (dropResetSet M.hm p llrFn s₀ r₁ d).indicator
          (fun ω ↦ if 1 ≤ r₁ then (r₁ : ℝ≥0∞) + (K : ℝ≥0∞) +
            remStopTrunc M.hm p llrFn n (mercInitState m) (fun k ↦ ω (r₁ + d + k))
            else 0) ω ∂P) =
      if 1 ≤ r₁ then
        (∫⁻ _ in dropSet M.hm p llrFn s₀ r₁, (r₁ : ℝ≥0∞) ∂P) +
          P (dropSet M.hm p llrFn s₀ r₁) *
            ((K : ℝ≥0∞) + ∫⁻ ω, remStopTrunc M.hm p llrFn n (mercInitState m) ω ∂P)
      else 0 := by
    intro r₁
    rw [MeasureTheory.lintegral_finsetSum _ fun d hd ↦ hterm_d_meas r₁ d hd]
    by_cases hr₁ : 1 ≤ r₁
    · simp only [hr₁, ↓reduceIte]
      have hd_term : ∀ d ∈ Finset.Icc 1 K,
          (∫⁻ ω, (dropResetSet M.hm p llrFn s₀ r₁ d).indicator
            (fun ω ↦ (r₁ : ℝ≥0∞) + (K : ℝ≥0∞) +
              remStopTrunc M.hm p llrFn n (mercInitState m) (fun k ↦ ω (r₁ + d + k))) ω ∂P) =
          (r₁ : ℝ≥0∞) * P (dropResetSet M.hm p llrFn s₀ r₁ d) +
            P (dropResetSet M.hm p llrFn s₀ r₁ d) *
              ((K : ℝ≥0∞) + ∫⁻ ω, remStopTrunc M.hm p llrFn n (mercInitState m) ω ∂P) := by
        intro d hd
        have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
        have hblock := measurableSet_dropResetSet_blockSigma M.hm p hllr s₀ hr₁ hd1
        have hset := (TauCeti.Probability.blockSigma_le _ fun _ _ ↦ measurable_pi_apply _) _ hblock
        rw [lintegral_indicator hset]
        have hsh_eq :
            ∫⁻ ω in dropResetSet M.hm p llrFn s₀ r₁ d,
              ((r₁ : ℝ≥0∞) + (K : ℝ≥0∞) +
                remStopTrunc M.hm p llrFn n (mercInitState m) (fun k ↦ ω (r₁ + d + k))) ∂P =
            P (dropResetSet M.hm p llrFn s₀ r₁ d) *
              ∫⁻ y, ((r₁ : ℝ≥0∞) + (K : ℝ≥0∞) +
                remStopTrunc M.hm p llrFn n (mercInitState m) y) ∂P :=
          setLIntegral_shift_preLaw G hblock
            ((measurable_const (a := (r₁ : ℝ≥0∞) + (K : ℝ≥0∞))).add htrunc_meas)
        rw [hsh_eq, lintegral_add_left (measurable_const (a := (r₁ : ℝ≥0∞) + (K : ℝ≥0∞)))
          (fun y ↦ remStopTrunc M.hm p llrFn n (mercInitState m) y),
          lintegral_const, measure_univ, mul_one, add_assoc, mul_add, mul_add,
          mul_comm (P _) (r₁ : ℝ≥0∞)]
      rw [Finset.sum_congr rfl hd_term, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      have hdisj : (↑(Finset.Icc 1 K) : Set ℕ).PairwiseDisjoint
          (dropResetSet M.hm p llrFn s₀ r₁) := fun d₁ _ d₂ _ hne ↦
        pairwiseDisjoint_dropResetSet M.hm p llrFn s₀ r₁ hne
      have hmeas_d : ∀ d ∈ Finset.Icc 1 K, MeasurableSet (dropResetSet M.hm p llrFn s₀ r₁ d) :=
        fun d hd ↦ (TauCeti.Probability.blockSigma_le _ fun _ _ ↦ measurable_pi_apply _) _
          (measurableSet_dropResetSet_blockSigma M.hm p hllr s₀ hr₁ (Finset.mem_Icc.mp hd).1)
      rw [← measure_biUnion_finset hdisj hmeas_d, biUnion_dropResetSet_eq_dropSet M.hm p llrFn
        hs₀_valid r₁, setLIntegral_const]
    · simp only [hr₁, ↓reduceIte]
      exact Finset.sum_eq_zero fun d _ ↦ by simp [Set.indicator_zero]
  rw [tsum_congr htail_r₁]
  have htsum_eq :
      (∑' r₁ : ℕ, if 1 ≤ r₁ then
        (∫⁻ _ in dropSet M.hm p llrFn s₀ r₁, (r₁ : ℝ≥0∞) ∂P) +
          P (dropSet M.hm p llrFn s₀ r₁) *
            ((K : ℝ≥0∞) + ∫⁻ ω, remStopTrunc M.hm p llrFn n (mercInitState m) ω ∂P) else 0) =
      (∑' r₁ : ℕ, if 1 ≤ r₁ then ∫⁻ _ in dropSet M.hm p llrFn s₀ r₁, (r₁ : ℝ≥0∞) ∂P else 0) +
        (∑' r₁ : ℕ, if 1 ≤ r₁ then P (dropSet M.hm p llrFn s₀ r₁) else 0) *
          ((K : ℝ≥0∞) + ∫⁻ ω, remStopTrunc M.hm p llrFn n (mercInitState m) ω ∂P) := by
    rw [← ENNReal.tsum_mul_right, ← tsum_add]
    refine tsum_congr fun r₁ ↦ ?_
    by_cases hr₁ : 1 ≤ r₁
    · simp only [hr₁, ↓reduceIte]
    · simp [hr₁]
  rw [htsum_eq, add_assoc]

private lemma pDrop_le_ofReal_one_sub {m : ℕ} {𝓧 : Fin m → Type*}
    [∀ i, MeasurableSpace (𝓧 i)] (M : RobustQCDModel m 𝓧) (p : MERCUSUMParams m)
    {G : ∀ i : Fin m, Measure (𝓧 i)} (hG : G ∈ Set.pi Set.univ M.𝒢)
    {s₀ : MERCUSUMState m} (hs₀_lvl : s₀.lvl = m) (hs₀_stat : 0 ≤ s₀.stat) :
    let llrFn : ∀ i : Fin m, 𝓧 i → ℝ := fun i ↦ MeasureTheory.llr (M.Gbar i) (M.F i)
    let q : ℝ :=
      ((preLaw M.Gbar) {ω | ∀ n : ℕ, 0 ≤ partialSumProcess (ZTop M.hm llrFn) n ω}).toReal
    pDrop M p G s₀ ≤ ENNReal.ofReal (1 - q) := by
  dsimp only
  rw [pDrop]
  let llrFn : ∀ i : Fin m, 𝓧 i → ℝ := fun i ↦ MeasureTheory.llr (M.Gbar i) (M.F i)
  have hllr : ∀ i : Fin m, Measurable (llrFn i) := fun i ↦ MeasureTheory.measurable_llr _ _
  have hG_prob : ∀ i, IsProbabilityMeasure (G i) :=
    fun i ↦ (M.hasLFL i).isProbabilityMeasure_mem (hG i (Set.mem_univ i))
  let _ := hG_prob
  let f : ℕ → Set (ExpSample m 𝓧) :=
    fun r₁ ↦ if 1 ≤ r₁ then dropSet M.hm p llrFn s₀ r₁ else ∅
  have hf_disj : Pairwise (Function.onFun Disjoint f) := fun r₁ r₂ hne ↦ by
    change Disjoint _ _
    by_cases h1 : 1 ≤ r₁ <;> by_cases h2 : 1 ≤ r₂
    · simp only [f, h1, h2, ↓reduceIte]
      exact pairwiseDisjoint_dropSet M.hm p llrFn s₀ hne
    · simp [f, h2]
    · simp [f, h1]
    · simp [f, h1]
  have hf_meas : ∀ r₁, MeasurableSet (f r₁) := fun r₁ ↦ by
    by_cases h1 : 1 ≤ r₁
    · simp only [f, h1, ↓reduceIte]
      exact (TauCeti.Probability.blockSigma_le _ fun _ _ ↦ measurable_pi_apply _) _
        (measurableSet_dropSet_blockSigma M.hm p hllr s₀ h1)
    · simp only [f, h1, ↓reduceIte, MeasurableSet.empty]
  have hsum_eq :
      (∑' r₁ : ℕ, if 1 ≤ r₁ then (preLaw G) (dropSet M.hm p llrFn s₀ r₁) else 0) =
        (preLaw G) (⋃ r₁ : ℕ, f r₁) := by
    rw [measure_iUnion hf_disj hf_meas]
    refine tsum_congr fun r₁ ↦ ?_
    by_cases h1 : 1 ≤ r₁
    · simp [f, h1]
    · simp [f, h1]
  have hsub : (⋃ r₁ : ℕ, f r₁) ⊆ {ω | firstDropTime M.hm p llrFn s₀ ω ≠ ⊤} := by
    intro ω hω
    simp only [Set.mem_iUnion] at hω
    rcases hω with ⟨r₁, hr₁⟩
    by_cases h1 : 1 ≤ r₁
    · simp only [f, h1, ↓reduceIte] at hr₁
      rw [mem_dropSet_iff] at hr₁
      rw [Set.mem_ofPred_eq, hr₁.1]
      exact WithTop.coe_ne_top
    · simp only [f, h1, ↓reduceIte, Set.mem_empty_iff_false] at hr₁
  rw [hsum_eq]
  exact (measure_mono hsub).trans (preLaw_firstDropTime_ne_top_le M p hG hs₀_lvl hs₀_stat)

private lemma cycle_step_bound {m : ℕ} {𝓧 : Fin m → Type*} [∀ i, MeasurableSpace (𝓧 i)]
    (M : RobustQCDModel m 𝓧) (p : MERCUSUMParams m)
    {G : ∀ i : Fin m, Measure (𝓧 i)} (hG : G ∈ Set.pi Set.univ M.𝒢)
    {s₀ : MERCUSUMState m} (hs₀_valid : ValidSubState p s₀) (hs₀_lvl : s₀.lvl = m)
    (hs₀_stat : 0 ≤ s₀.stat) {n : ℕ}
    (hIH :
      let llrFn : ∀ i : Fin m, 𝓧 i → ℝ := fun i ↦ MeasureTheory.llr (M.Gbar i) (M.F i)
      let ZT := ZTop M.hm llrFn
      let q : ℝ := ((preLaw M.Gbar) {ω | ∀ n : ℕ, 0 ≤ partialSumProcess ZT n ω}).toReal
      ∫⁻ ω, remStopTrunc M.hm p llrFn n (mercInitState m) ω ∂(preLaw G) ≤
        (∫⁻ ω, ENat.toENNReal (cusumStoppingTime ZT p.A ω) ∂(preLaw G)) +
          ENNReal.ofReal ((sojournBound p.N (m - 1) : ℝ) / q)) :
    let llrFn : ∀ i : Fin m, 𝓧 i → ℝ := fun i ↦ MeasureTheory.llr (M.Gbar i) (M.F i)
    let ZT := ZTop M.hm llrFn
    let q : ℝ := ((preLaw M.Gbar) {ω | ∀ n : ℕ, 0 ≤ partialSumProcess ZT n ω}).toReal
    ∫⁻ ω, remStopTrunc M.hm p llrFn (n + 1) s₀ ω ∂(preLaw G) ≤
      (∫⁻ ω, ENat.toENNReal (cusumStoppingTime ZT p.A ω) ∂(preLaw G)) +
        ENNReal.ofReal ((sojournBound p.N (m - 1) : ℝ) / q) := by
  dsimp only
  let llrFn : ∀ i : Fin m, 𝓧 i → ℝ := fun i ↦ MeasureTheory.llr (M.Gbar i) (M.F i)
  let ZT := ZTop M.hm llrFn
  let P := preLaw G
  let K := sojournBound p.N (m - 1)
  let q : ℝ := ((preLaw M.Gbar) {ω | ∀ k : ℕ, 0 ≤ partialSumProcess ZT k ω}).toReal
  let E_C := ∫⁻ ω, ENat.toENNReal (cusumStoppingTime ZT p.A ω) ∂P
  obtain ⟨hq_pos, hq_le⟩ := pos_q_lfl M
  have h1q_nn : 0 ≤ 1 - q := sub_nonneg.mpr hq_le
  have hK_nn : 0 ≤ (K : ℝ) := Nat.cast_nonneg K
  have hKq_nn : 0 ≤ (K : ℝ) / q := div_nonneg hK_nn hq_pos.le
  have hmul_real : (1 - q) * ((K : ℝ) + (K : ℝ) / q) ≤ (K : ℝ) / q := by
    have heq : (1 - q) * ((K : ℝ) + (K : ℝ) / q) = (K : ℝ) / q - q * (K : ℝ) :=
      calc (1 - q) * ((K : ℝ) + (K : ℝ) / q)
          = (K : ℝ) + (K : ℝ) / q - q * (K : ℝ) - q * ((K : ℝ) / q) := by ring
        _ = (K : ℝ) / q - q * (K : ℝ) := by rw [mul_div_cancel₀ _ hq_pos.ne']; ring
    rw [heq]
    linarith [mul_nonneg hq_pos.le hK_nn]
  have hmul_enn : pDrop M p G s₀ * ((K : ℝ≥0∞) + ENNReal.ofReal ((K : ℝ) / q)) ≤
      ENNReal.ofReal ((K : ℝ) / q) := by
    calc pDrop M p G s₀ * ((K : ℝ≥0∞) + ENNReal.ofReal ((K : ℝ) / q))
        ≤ ENNReal.ofReal (1 - q) * (ENNReal.ofReal (K : ℝ) + ENNReal.ofReal ((K : ℝ) / q)) := by
          gcongr
          · exact pDrop_le_ofReal_one_sub M p hG hs₀_lvl hs₀_stat
          · rw [ENNReal.ofReal_natCast]
      _ = ENNReal.ofReal ((1 - q) * ((K : ℝ) + (K : ℝ) / q)) := by
          rw [← ENNReal.ofReal_add hK_nn hKq_nn, ← ENNReal.ofReal_mul h1q_nn]
      _ ≤ ENNReal.ofReal ((K : ℝ) / q) := ENNReal.ofReal_le_ofReal hmul_real
  have hineq1 := cycle_ineq_cusum M p hG hs₀_valid hs₀_lvl hs₀_stat
  have heq_rec := cycle_eq_remStopTrunc_succ M p hG hs₀_valid n
  calc ∫⁻ ω, remStopTrunc M.hm p llrFn (n + 1) s₀ ω ∂P
      = headCycle M p G s₀ + pDrop M p G s₀ * ((K : ℝ≥0∞) +
          ∫⁻ ω, remStopTrunc M.hm p llrFn n (mercInitState m) ω ∂P) := heq_rec
    _ ≤ headCycle M p G s₀ +
          pDrop M p G s₀ * ((K : ℝ≥0∞) + (E_C + ENNReal.ofReal ((K : ℝ) / q))) := by
        gcongr
    _ = (headCycle M p G s₀ + pDrop M p G s₀ * E_C) +
          pDrop M p G s₀ * ((K : ℝ≥0∞) + ENNReal.ofReal ((K : ℝ) / q)) := by
        simp only [mul_add, add_assoc]
        rw [add_left_comm (pDrop M p G s₀ * (K : ℝ≥0∞)) (pDrop M p G s₀ * E_C)]
    _ ≤ E_C + ENNReal.ofReal ((K : ℝ) / q) := add_le_add hineq1 hmul_enn

/-- **Geometric renewal-cycle upper bound** (`\label{thm:upper-bound}` core inequality): starting
from any valid top-level state `s₀`, the expected `m`E-RCUSUM stopping time under `preLaw G` is
bounded above by the expected top-experiment CUSUM stopping time under the LFL `preLaw M.Gbar`
plus the excursion constant `K_{m-1} / q`. -/
theorem lintegral_mercStopTimeFrom_le_cusum_add_const {m : ℕ} {𝓧 : Fin m → Type*}
    [∀ i, MeasurableSpace (𝓧 i)] (M : RobustQCDModel m 𝓧) (p : MERCUSUMParams m)
    {G : ∀ i : Fin m, Measure (𝓧 i)} (hG : G ∈ Set.pi Set.univ M.𝒢)
    {s₀ : MERCUSUMState m} (hs₀_valid : ValidSubState p s₀) (hs₀_lvl : s₀.lvl = m)
    (hs₀_stat : 0 ≤ s₀.stat) (hs₀_zero : s₀.zeroLvl m = 0) :
    let iTop : Fin m := ⟨m - 1, by have := M.hm; omega⟩
    let llrFn : ∀ i : Fin m, 𝓧 i → ℝ := fun i ↦ MeasureTheory.llr (M.Gbar i) (M.F i)
    let ZTopFn : ℕ → ExpSample m 𝓧 → ℝ := fun k x ↦ llrFn iTop (x k iTop)
    let q : ℝ := ((preLaw M.Gbar) {ω | ∀ n : ℕ, 0 ≤ partialSumProcess ZTopFn n ω}).toReal
    ∫⁻ ω, ENat.toENNReal (mercStopTimeFrom M.hm p llrFn s₀ ω) ∂(preLaw G) ≤
      ∫⁻ ω, ENat.toENNReal (cusumStoppingTime ZTopFn p.A ω) ∂(preLaw M.Gbar) +
        ENNReal.ofReal ((sojournBound p.N (m - 1) : ℝ) / q) := by
  dsimp only
  let iTop : Fin m := ⟨m - 1, by have := M.hm; omega⟩
  let llrFn : ∀ i : Fin m, 𝓧 i → ℝ := fun i ↦ MeasureTheory.llr (M.Gbar i) (M.F i)
  let ZT := ZTop M.hm llrFn
  let q : ℝ := ((preLaw M.Gbar) {ω | ∀ n : ℕ, 0 ≤ partialSumProcess ZT n ω}).toReal
  have hllr : ∀ i : Fin m, Measurable (llrFn i) := fun i ↦ MeasureTheory.measurable_llr _ _
  have hinit_bound : ∀ n : ℕ,
      ∫⁻ ω, remStopTrunc M.hm p llrFn n (mercInitState m) ω ∂(preLaw G) ≤
        (∫⁻ ω, ENat.toENNReal (cusumStoppingTime ZT p.A ω) ∂(preLaw G)) +
          ENNReal.ofReal ((sojournBound p.N (m - 1) : ℝ) / q) := by
    intro n
    induction n with
    | zero =>
      simp only [remStopTrunc_zero, lintegral_zero, zero_le]
    | succ n ih =>
      exact cycle_step_bound M p hG (validSubState_mercInitState p)
        (mercInitState_lvl m) (le_of_eq (mercInitState_stat m).symm) ih
  have hs₀_bound : ∀ n : ℕ,
      ∫⁻ ω, remStopTrunc M.hm p llrFn n s₀ ω ∂(preLaw G) ≤
        (∫⁻ ω, ENat.toENNReal (cusumStoppingTime ZT p.A ω) ∂(preLaw G)) +
          ENNReal.ofReal ((sojournBound p.N (m - 1) : ℝ) / q) := by
    intro n
    cases n with
    | zero => simp only [remStopTrunc_zero, lintegral_zero, zero_le]
    | succ n =>
      exact cycle_step_bound M p hG hs₀_valid hs₀_lvl hs₀_stat (hinit_bound n)
  have hmono_fn : Monotone (fun n ω ↦ remStopTrunc M.hm p llrFn n s₀ ω) :=
    fun _ _ h ω ↦ remStopTrunc_mono M.hm p llrFn h s₀ ω
  have hmeas_fn : ∀ n, Measurable (fun ω ↦ remStopTrunc M.hm p llrFn n s₀ ω) :=
    fun n ↦ measurable_remStopTrunc M.hm p hllr n hs₀_valid
  have hle_ZT :
      ∫⁻ ω, ENat.toENNReal (mercStopTimeFrom M.hm p llrFn s₀ ω) ∂(preLaw G) ≤
        ∫⁻ ω, ENat.toENNReal (cusumStoppingTime ZT p.A ω) ∂(preLaw M.Gbar) +
          ENNReal.ofReal ((sojournBound p.N (m - 1) : ℝ) / q) :=
    calc ∫⁻ ω, ENat.toENNReal (mercStopTimeFrom M.hm p llrFn s₀ ω) ∂(preLaw G)
        ≤ ∫⁻ ω, ⨆ n : ℕ, remStopTrunc M.hm p llrFn n s₀ ω ∂(preLaw G) :=
          lintegral_mono fun ω ↦
            toENNReal_mercStopTimeFrom_le_iSup_remStopTrunc M.hm p llrFn hs₀_valid hs₀_lvl
              hs₀_stat hs₀_zero ω
      _ = ⨆ n : ℕ, ∫⁻ ω, remStopTrunc M.hm p llrFn n s₀ ω ∂(preLaw G) :=
          lintegral_iSup hmeas_fn hmono_fn
      _ ≤ (∫⁻ ω, ENat.toENNReal (cusumStoppingTime ZT p.A ω) ∂(preLaw G)) +
            ENNReal.ofReal ((sojournBound p.N (m - 1) : ℝ) / q) :=
          iSup_le hs₀_bound
      _ ≤ (∫⁻ ω, ENat.toENNReal (cusumStoppingTime ZT p.A ω) ∂(preLaw M.Gbar)) +
            ENNReal.ofReal ((sojournBound p.N (m - 1) : ℝ) / q) :=
          add_le_add_left (lintegral_cusumStoppingTime_preLaw_le M p hG) _
  have hZT_eq : ZT = fun k x ↦ llrFn iTop (x k iTop) := ZTop_def M.hm llrFn
  dsimp only [q] at hle_ZT
  rw [hZT_eq] at hle_ZT
  dsimp only [iTop, llrFn] at hle_ZT
  exact hle_ZT

end RenewalBound

/-! ### Worst-Case Delay Reduction and Asymptotic Upper Bound -/

section MainTheorem

private lemma shift_mercStopTimeFrom_le {m : ℕ} {𝓧 : Fin m → Type*} (hm : 2 ≤ m)
    (p : MERCUSUMParams m) (llrFn : ∀ i : Fin m, 𝓧 i → ℝ) (t : ℕ) (ω : ExpSample m 𝓧) :
    mercStopTimeFrom hm p llrFn (mercInitState m) ω ≤
      (t : WithTop ℕ) +
        mercStopTimeFrom hm p llrFn (mercStateFrom hm p llrFn (mercInitState m) ω t)
          (fun k ↦ ω (t + k)) := by
  let s_t := mercStateFrom hm p llrFn (mercInitState m) ω t
  cases htail : mercStopTimeFrom hm p llrFn s_t (fun k ↦ ω (t + k)) with
  | top => exact le_top
  | coe k₀ =>
    obtain ⟨k, hkk₀, hk1, hkA⟩ :=
      (mercStopTimeFrom_le_iff hm p llrFn s_t k₀ (fun j ↦ ω (t + j))).mp (le_of_eq htail)
    have hshift :
        mercStateFrom hm p llrFn (mercInitState m) ω (t + k) =
          mercStateFrom hm p llrFn s_t (fun j ↦ ω (t + j)) k :=
      mercStateFrom_add hm p llrFn (mercInitState m) ω t k
    have hle : mercStopTimeFrom hm p llrFn (mercInitState m) ω ≤ ((t + k : ℕ) : WithTop ℕ) :=
      (mercStopTimeFrom_le_iff hm p llrFn (mercInitState m) (t + k) ω).mpr
        ⟨t + k, le_rfl, by omega, hshift ▸ hkA⟩
    exact hle.trans (by rw [Nat.cast_add]; exact add_le_add_right (Nat.cast_le.mpr hkk₀) _)

/-- **Uniform worst-case change-point reduction**: for every candidate post-change law `G ∈ 𝒢`,
Lorden's `wadd M.F G (mercPolicyOfModel M p)` is bounded uniformly by the LFL CUSUM expectation
plus `K_{m-1} / q + K_{m-1}`. -/
theorem wadd_mercPolicyOfModel_le {m : ℕ} {𝓧 : Fin m → Type*} [∀ i, MeasurableSpace (𝓧 i)]
    (M : RobustQCDModel m 𝓧) (p : MERCUSUMParams m)
    {G : ∀ i : Fin m, Measure (𝓧 i)} (hG : G ∈ Set.pi Set.univ M.𝒢) :
    let iTop : Fin m := ⟨m - 1, by have := M.hm; omega⟩
    let llrFn : ∀ i : Fin m, 𝓧 i → ℝ := fun i ↦ MeasureTheory.llr (M.Gbar i) (M.F i)
    let ZTopFn : ℕ → ExpSample m 𝓧 → ℝ := fun k x ↦ llrFn iTop (x k iTop)
    let q : ℝ := ((preLaw M.Gbar) {ω | ∀ n : ℕ, 0 ≤ partialSumProcess ZTopFn n ω}).toReal
    let K : ℕ := sojournBound p.N (m - 1)
    wadd M.F G (mercPolicyOfModel M p) ≤
      ∫⁻ ω, ENat.toENNReal (cusumStoppingTime ZTopFn p.A ω) ∂(preLaw M.Gbar) +
        ENNReal.ofReal ((K : ℝ) / q) + (K : ℝ≥0∞) := by
  dsimp only
  let iTop : Fin m := ⟨m - 1, by have := M.hm; omega⟩
  let llrFn : ∀ i : Fin m, 𝓧 i → ℝ := fun i ↦ MeasureTheory.llr (M.Gbar i) (M.F i)
  let ZT := ZTop M.hm llrFn
  let q : ℝ := ((preLaw M.Gbar) {ω | ∀ n : ℕ, 0 ≤ partialSumProcess ZT n ω}).toReal
  let K : ℕ := sojournBound p.N (m - 1)
  let ψ := mercPolicyOfModel M p
  let C₀ : ℝ≥0∞ :=
    ∫⁻ ω, ENat.toENNReal (cusumStoppingTime ZT p.A ω) ∂(preLaw M.Gbar) +
      ENNReal.ofReal ((K : ℝ) / q)
  let C : ℝ≥0∞ := C₀ + (K : ℝ≥0∞)
  have hZT_eq : ZT = fun k x ↦ llrFn iTop (x k iTop) := ZTop_def M.hm llrFn
  have hZT_eq' : ZT = fun k x ↦ MeasureTheory.llr (M.Gbar ⟨m - 1, by have := M.hm; omega⟩)
      (M.F ⟨m - 1, by have := M.hm; omega⟩) (x k ⟨m - 1, by have := M.hm; omega⟩) := hZT_eq
  rw [← hZT_eq']
  have hllr : ∀ i : Fin m, Measurable (llrFn i) := fun i ↦ MeasureTheory.measurable_llr _ _
  have hG_prob : ∀ i, IsProbabilityMeasure (G i) :=
    fun i ↦ (M.hasLFL i).isProbabilityMeasure_mem (hG i (Set.mem_univ i))
  let _ := hG_prob
  have _ : ∀ i, IsProbabilityMeasure (M.F i) := M.isProb_F
  change wadd M.F G ψ ≤ C
  rw [wadd_le_iff]
  intro ν hν
  rw [essSupCondLIntegral_le_iff]
  intro E hE_filt
  let ν₀ := ν - 1
  let X : ℕ → ExpSample m 𝓧 → ∀ i : Fin m, 𝓧 i := fun k ω ↦ ω k
  have hE_block : MeasurableSet[TauCeti.Probability.blockSigma X (Set.Iio ν₀)] E := by
    have hle : ψ.infoFiltration ν₀ ≤ TauCeti.Probability.blockSigma X (Set.Iio ν₀) :=
      (ψ.infoFiltration_le_prefix ν₀).trans <| iSup₂_le fun k hk ↦
        (TauCeti.Probability.measurable_blockSigma_of_mem (Z := X) (Set.mem_Iio.mpr hk)).comap_le
    exact hle E hE_filt
  have hblock_le :
      TauCeti.Probability.blockSigma X (Set.Iio ν₀) ≤
        (inferInstance : MeasurableSpace (ExpSample m 𝓧)) :=
    TauCeti.Probability.blockSigma_le _ fun _ _ ↦ measurable_pi_apply _
  have hstat_block : Measurable[TauCeti.Probability.blockSigma X (Set.Iio ν₀)]
      (fun ω : ExpSample m 𝓧 ↦ (mercStateFrom M.hm p llrFn (mercInitState m) ω ν₀).stat) :=
    measurable_mercStateFrom_stat_blockSigma M.hm p hllr (mercInitState m) ν₀
  have hlvl_block : Measurable[TauCeti.Probability.blockSigma X (Set.Iio ν₀)]
      (fun ω : ExpSample m 𝓧 ↦ (mercStateFrom M.hm p llrFn (mercInitState m) ω ν₀).lvl) :=
    measurable_mercStateFrom_lvl_blockSigma M.hm p hllr (mercInitState m) ν₀
  let E₀ : Set (ExpSample m 𝓧) :=
    E ∩ {ω | (mercStateFrom M.hm p llrFn (mercInitState m) ω ν₀).lvl = m}
  let E_lt : Set (ExpSample m 𝓧) :=
    E ∩ {ω | (mercStateFrom M.hm p llrFn (mercInitState m) ω ν₀).lvl < m}
  let E_d : ℕ → Set (ExpSample m 𝓧) := fun d ↦
    E_lt ∩ {ω | firstResetTime M.hm p llrFn
      (mercStateFrom M.hm p llrFn (mercInitState m) ω ν₀) (fun k ↦ ω (ν₀ + k)) = d}
  have hE₀_block : MeasurableSet[TauCeti.Probability.blockSigma X (Set.Iio ν₀)] E₀ :=
    hE_block.inter (hlvl_block (measurableSet_singleton m))
  have hE₀_amb : MeasurableSet E₀ := hblock_le _ hE₀_block
  have hE_lt_block : MeasurableSet[TauCeti.Probability.blockSigma X (Set.Iio ν₀)] E_lt :=
    hE_block.inter (hlvl_block measurableSet_Iio)
  have hE_d_block : ∀ d ∈ Finset.Icc 1 K,
      MeasurableSet[TauCeti.Probability.blockSigma X (Set.Iio (ν₀ + d))] (E_d d) := fun d hd ↦
    (TauCeti.Probability.blockSigma_mono (Set.Iio_subset_Iio (Nat.le_add_right ν₀ d)) _
      hE_lt_block).inter
      (measurableSet_firstResetTime_eq_blockSigma M.hm p hllr (mercInitState m) ν₀
        (Finset.mem_Icc.mp hd).1)
  have hE_d_amb : ∀ d ∈ Finset.Icc 1 K, MeasurableSet (E_d d) := fun d hd ↦
    (TauCeti.Probability.blockSigma_le _ fun _ _ ↦ measurable_pi_apply _) _ (hE_d_block d hd)
  let g : ℝ × ExpSample m 𝓧 → ℝ≥0∞ := fun q ↦
    ENat.toENNReal (mercStopTimeFrom M.hm p llrFn (topState m (max 0 q.1)) q.2)
  have hg_meas : Measurable g := measurable_toENNReal_mercStopTimeFrom_topState M.hm p hllr
  let P := changeLaw M.F G ν
  have hstop_eq : ∀ ω : ExpSample m 𝓧,
      ψ.stopTime ω = mercStopTimeFrom M.hm p llrFn (mercInitState m) ω := fun ω ↦ by
    simp only [ψ, mercPolicyOfModel_apply, mercPolicy_stopTime]
    exact (mercStopTimeFrom_mercInitState M.hm p llrFn ω).symm
  have hE₀_bound : ∫⁻ ω in E₀, delayAt ψ ν ω ∂P ≤ C * P E₀ := by
    let φ₁ : ExpSample m 𝓧 → ℝ := fun ω ↦
      (mercStateFrom M.hm p llrFn (mercInitState m) ω ν₀).stat
    let sh : ExpSample m 𝓧 → ExpSample m 𝓧 := fun ω k ↦ ω (ν₀ + k)
    have hφ₁_amb : Measurable φ₁ := hstat_block.mono hblock_le le_rfl
    have hsh_amb : Measurable sh := Measurable.of_eval fun k ↦ measurable_pi_apply (ν₀ + k)
    have hpair_amb : Measurable (fun ω ↦ (φ₁ ω, sh ω)) := hφ₁_amb.prodMk hsh_amb
    have hdelay_E₀ : ∀ ω ∈ E₀, delayAt ψ ν ω ≤ g (φ₁ ω, sh ω) := by
      intro ω hω
      have hl_top : (mercStateFrom M.hm p llrFn (mercInitState m) ω ν₀).lvl = m := hω.2
      have hstat_nn : 0 ≤ φ₁ ω :=
        mercStateFrom_stat_nonneg_of_lvl_eq_top M.hm p llrFn (validSubState_mercInitState p)
          (fun _ ↦ le_of_eq (mercInitState_stat m).symm) ω ν₀ hl_top
      have hzero_m : (mercStateFrom M.hm p llrFn (mercInitState m) ω ν₀).zeroLvl m = 0 :=
        mercStateFrom_zeroLvl_top M.hm p llrFn (validSubState_mercInitState p)
          (mercInitState_zeroLvl m m) ω ν₀
      have hstop_top :
          mercStopTimeFrom M.hm p llrFn
              (mercStateFrom M.hm p llrFn (mercInitState m) ω ν₀) (sh ω) =
            mercStopTimeFrom M.hm p llrFn (topState m (max 0 (φ₁ ω))) (sh ω) :=
        mercStopTimeFrom_eq_of_top_stat_eq M.hm p llrFn hl_top (topState_lvl m _)
          ((max_eq_right hstat_nn).symm.trans (topState_stat m (max 0 (φ₁ ω))).symm)
          hzero_m (topState_zeroLvl m _ m) (sh ω)
      have hle_sum : ψ.stopTime ω ≤
          (ν₀ : WithTop ℕ) + mercStopTimeFrom M.hm p llrFn (topState m (max 0 (φ₁ ω))) (sh ω) := by
        rw [hstop_eq ω, ← hstop_top]
        exact shift_mercStopTimeFrom_le M.hm p llrFn ν₀ ω
      have hsub_le : ψ.stopTime ω - (ν₀ : WithTop ℕ) ≤
          mercStopTimeFrom M.hm p llrFn (topState m (max 0 (φ₁ ω))) (sh ω) :=
        tsub_le_iff_right.mpr (hle_sum.trans_eq (add_comm _ _))
      rw [delayAt_apply]
      exact ENat.toENNReal_mono hsub_le
    calc ∫⁻ ω in E₀, delayAt ψ ν ω ∂P
        ≤ ∫⁻ ω in E₀, g (φ₁ ω, sh ω) ∂P :=
          setLIntegral_mono_ae (hg_meas.comp hpair_amb).aemeasurable
            (Eventually.of_forall hdelay_E₀)
      _ = ∫⁻ z, g z ∂((P.restrict E₀).map (fun ω ↦ (φ₁ ω, sh ω))) :=
          (lintegral_map hg_meas hpair_amb).symm
      _ = ∫⁻ z, g z ∂(((P.restrict E₀).map φ₁).prod (preLaw G)) := by
          rw [map_pair_restrict_changeLaw M.F G hν hE₀_block hstat_block]
      _ = ∫⁻ x, (∫⁻ y, g (x, y) ∂(preLaw G)) ∂((P.restrict E₀).map φ₁) :=
          lintegral_prod g hg_meas.aemeasurable
      _ ≤ ∫⁻ _, C₀ ∂((P.restrict E₀).map φ₁) := by
          refine lintegral_mono fun x ↦ ?_
          have hvalid : ValidSubState p (topState m (max 0 x)) :=
            (validSubState_def p _).mpr ⟨by rw [topState_lvl], fun hl ↦
              False.elim (lt_irrefl m (by rwa [topState_lvl] at hl))⟩
          have hbound := lintegral_mercStopTimeFrom_le_cusum_add_const M p hG hvalid
            (topState_lvl m _) ((le_max_left 0 x).trans_eq (topState_stat m (max 0 x)).symm)
            (topState_zeroLvl m _ m)
          dsimp only at hbound
          rwa [← hZT_eq'] at hbound
      _ = C₀ * (((P.restrict E₀).map φ₁) Set.univ) := by rw [lintegral_const]
      _ = C₀ * P E₀ := by
          rw [Measure.map_apply hφ₁_amb MeasurableSet.univ, Set.preimage_univ,
            Measure.restrict_apply_univ]
      _ ≤ C * P E₀ := by
          gcongr; exact le_self_add
  have hE_d_bound : ∀ d ∈ Finset.Icc 1 K, ∫⁻ ω in E_d d, delayAt ψ ν ω ∂P ≤ C * P (E_d d) := by
    intro d hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hdK : d ≤ K := (Finset.mem_Icc.mp hd).2
    let sh2 : ExpSample m 𝓧 → ExpSample m 𝓧 := fun ω k ↦ ω (ν₀ + d + k)
    have hsh2_amb : Measurable sh2 := Measurable.of_eval fun k ↦ measurable_pi_apply (ν₀ + d + k)
    have hinit_meas :
        Measurable (fun y : ExpSample m 𝓧 ↦
          ENat.toENNReal (mercStopTimeFrom M.hm p llrFn (mercInitState m) y)) := by
      have hfun : (fun y : ExpSample m 𝓧 ↦
            ENat.toENNReal (mercStopTimeFrom M.hm p llrFn (mercInitState m) y)) =
          fun y ↦ g (0, y) := by
        funext y
        dsimp only [g]
        have heq : topState m (max 0 0) = mercInitState m := by
          ext <;> simp
        rw [heq]
      rw [hfun]
      exact hg_meas.comp (measurable_const.prodMk measurable_id)
    have hdelay_Ed : ∀ ω ∈ E_d d,
        delayAt ψ ν ω ≤ (K : ℝ≥0∞) +
          ENat.toENNReal (mercStopTimeFrom M.hm p llrFn (mercInitState m) (sh2 ω)) := by
      intro ω hω
      let s₁ := mercStateFrom M.hm p llrFn (mercInitState m) ω ν₀
      have hs₁_valid : ValidSubState p s₁ :=
        validSubState_mercStateFrom M.hm p llrFn (validSubState_mercInitState p) ω ν₀
      have hs₁_lt : s₁.lvl < m := hω.1.2
      have hs₁_zero : s₁.zeroLvl m = 0 :=
        mercStateFrom_zeroLvl_top M.hm p llrFn (validSubState_mercInitState p)
          (mercInitState_zeroLvl m m) ω ν₀
      have hreset_eq : firstResetTime M.hm p llrFn s₁ (fun k ↦ ω (ν₀ + k)) = d := hω.2
      obtain ⟨_, _, hs₂_lvl, hs₂_stat⟩ :=
        hreset_eq ▸ firstResetTime_props M.hm p llrFn hs₁_valid hs₁_lt (fun k ↦ ω (ν₀ + k))
      let s₂ := mercStateFrom M.hm p llrFn s₁ (fun k ↦ ω (ν₀ + k)) d
      have hs₂_zero : s₂.zeroLvl m = 0 :=
        mercStateFrom_zeroLvl_top M.hm p llrFn hs₁_valid hs₁_zero (fun k ↦ ω (ν₀ + k)) d
      have hs₂_eq : s₂ = mercStateFrom M.hm p llrFn (mercInitState m) ω (ν₀ + d) :=
        (mercStateFrom_add M.hm p llrFn (mercInitState m) ω ν₀ d).symm
      have hstop_zero :
          mercStopTimeFrom M.hm p llrFn s₂ (sh2 ω) =
            mercStopTimeFrom M.hm p llrFn (mercInitState m) (sh2 ω) :=
        mercStopTimeFrom_eq_of_top_zero M.hm p llrFn hs₂_lvl hs₂_stat hs₂_zero (sh2 ω)
      have hle_sum : ψ.stopTime ω ≤
          (ν₀ : WithTop ℕ) +
            ((d : WithTop ℕ) + mercStopTimeFrom M.hm p llrFn (mercInitState m) (sh2 ω)) := by
        rw [hstop_eq ω, ← hstop_zero, hs₂_eq, ← add_assoc, ← Nat.cast_add ν₀ d]
        exact shift_mercStopTimeFrom_le M.hm p llrFn (ν₀ + d) ω
      have hsub_le : ψ.stopTime ω - (ν₀ : WithTop ℕ) ≤
          (d : WithTop ℕ) + mercStopTimeFrom M.hm p llrFn (mercInitState m) (sh2 ω) :=
        tsub_le_iff_right.mpr (hle_sum.trans_eq (add_comm _ _))
      let b : ℕ∞ := mercStopTimeFrom M.hm p llrFn (mercInitState m) (sh2 ω)
      have henn_le : ENat.toENNReal (ψ.stopTime ω - (ν₀ : WithTop ℕ)) ≤
          (d : ℝ≥0∞) + ENat.toENNReal b := by
        calc ENat.toENNReal (ψ.stopTime ω - (ν₀ : WithTop ℕ))
            ≤ ENat.toENNReal ((d : ℕ∞) + b) := ENat.toENNReal_mono hsub_le
          _ = ENat.toENNReal (d : ℕ∞) + ENat.toENNReal b := ENat.toENNReal_add _ _
          _ = (d : ℝ≥0∞) + ENat.toENNReal b := by rw [ENat.toENNReal_coe]
      rw [delayAt_apply]
      exact henn_le.trans (by gcongr)
    calc ∫⁻ ω in E_d d, delayAt ψ ν ω ∂P
        ≤ ∫⁻ ω in E_d d,
            ((K : ℝ≥0∞) +
              ENat.toENNReal (mercStopTimeFrom M.hm p llrFn (mercInitState m) (sh2 ω))) ∂P :=
          setLIntegral_mono_ae ((measurable_const.add hinit_meas).comp hsh2_amb).aemeasurable
            (Eventually.of_forall hdelay_Ed)
      _ = P (E_d d) *
            ∫⁻ y, ((K : ℝ≥0∞) +
              ENat.toENNReal (mercStopTimeFrom M.hm p llrFn (mercInitState m) y)) ∂(preLaw G) :=
          setLIntegral_shift_changeLaw M.F G hν (Nat.le_add_right ν₀ d) (hE_d_block d hd)
            (measurable_const.add hinit_meas)
      _ = P (E_d d) * ((K : ℝ≥0∞) +
            ∫⁻ y, ENat.toENNReal (mercStopTimeFrom M.hm p llrFn (mercInitState m) y)
              ∂(preLaw G)) := by
          rw [lintegral_add_left measurable_const
            (fun y ↦ ENat.toENNReal (mercStopTimeFrom M.hm p llrFn (mercInitState m) y)),
            lintegral_const, measure_univ, mul_one]
      _ ≤ P (E_d d) * ((K : ℝ≥0∞) + C₀) := by
          gcongr
          have hbound := lintegral_mercStopTimeFrom_le_cusum_add_const M p hG
            (validSubState_mercInitState p) (mercInitState_lvl m)
            (le_of_eq (mercInitState_stat m).symm) (mercInitState_zeroLvl m m)
          dsimp only at hbound
          rwa [← hZT_eq'] at hbound
      _ = C * P (E_d d) := by
          rw [mul_comm, add_comm (K : ℝ≥0∞) C₀]
  have hE_part : E = E₀ ∪ ⋃ d ∈ Finset.Icc 1 K, E_d d := by
    ext ω
    simp only [E₀, E_lt, E_d, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion,
      Finset.mem_Icc, exists_prop]
    constructor
    · intro hω
      have hvalid := validSubState_mercStateFrom M.hm p llrFn (validSubState_mercInitState p) ω ν₀
      by_cases htop : (mercStateFrom M.hm p llrFn (mercInitState m) ω ν₀).lvl = m
      · exact Or.inl ⟨hω, htop⟩
      · right
        have hlt : (mercStateFrom M.hm p llrFn (mercInitState m) ω ν₀).lvl < m :=
          lt_of_le_of_ne hvalid.lvl_le htop
        obtain ⟨hd1, hdK, _, _⟩ :=
          firstResetTime_props M.hm p llrFn hvalid hlt (fun k ↦ ω (ν₀ + k))
        exact ⟨_, ⟨hd1, hdK⟩, ⟨hω, hlt⟩, rfl⟩
    · rintro (⟨hω, _⟩ | ⟨_, _, ⟨hω, _⟩, _⟩) <;> exact hω
  have hdisj_union : Disjoint E₀ (⋃ d ∈ Finset.Icc 1 K, E_d d) := by
    rw [Set.disjoint_left]
    intro ω h0 hU
    simp only [Set.mem_iUnion, Finset.mem_Icc, exists_prop] at hU
    rcases hU with ⟨_, _, hlt, _⟩
    exact absurd h0.2 (ne_of_lt hlt.2)
  have hdisj_d : (↑(Finset.Icc 1 K) : Set ℕ).PairwiseDisjoint E_d := fun d₁ _ d₂ _ hne ↦ by
    change Disjoint (E_d d₁) (E_d d₂)
    rw [Set.disjoint_left]
    intro ω h₁ h₂
    exact hne (h₁.2.symm.trans h₂.2)
  have hU_meas : MeasurableSet (⋃ d ∈ Finset.Icc 1 K, E_d d) :=
    Finset.measurableSet_biUnion _ hE_d_amb
  have hP_split : P E = P E₀ + ∑ d ∈ Finset.Icc 1 K, P (E_d d) := by
    conv_lhs => rw [hE_part]
    rw [measure_union hdisj_union hU_meas, measure_biUnion_finset hdisj_d hE_d_amb]
  have hint_split :
      ∫⁻ ω in E, delayAt ψ ν ω ∂P =
        (∫⁻ ω in E₀, delayAt ψ ν ω ∂P) + ∑ d ∈ Finset.Icc 1 K, ∫⁻ ω in E_d d, delayAt ψ ν ω ∂P := by
    conv_lhs => rw [hE_part]
    rw [lintegral_union hU_meas hdisj_union]
    congr 1
    rw [← lintegral_indicator hU_meas]
    have hpt : (⋃ d ∈ Finset.Icc 1 K, E_d d).indicator (delayAt ψ ν) =
        fun ω ↦ ∑ d ∈ Finset.Icc 1 K, (E_d d).indicator (delayAt ψ ν) ω := by
      funext ω
      by_cases hmem : ∃ d ∈ Finset.Icc 1 K, ω ∈ E_d d
      · rcases hmem with ⟨d₀, hd₀, hω⟩
        have hmemU : ω ∈ ⋃ d ∈ Finset.Icc 1 K, E_d d :=
          Set.mem_iUnion₂.mpr ⟨d₀, hd₀, hω⟩
        rw [Set.indicator_of_mem hmemU, Finset.sum_eq_single d₀
          (fun d hd hne ↦ by
            have hnot : ω ∉ E_d d := fun h ↦
              Set.disjoint_left.mp (hdisj_d hd₀ hd hne.symm) hω h
            simp [Set.indicator_of_notMem hnot])
          (fun h ↦ absurd hd₀ h), Set.indicator_of_mem hω]
      · have hnotU : ω ∉ ⋃ d ∈ Finset.Icc 1 K, E_d d := by
          simpa only [Set.mem_iUnion, exists_prop] using hmem
        push Not at hmem
        rw [Set.indicator_of_notMem hnotU, Finset.sum_eq_zero fun d hd ↦
          Set.indicator_of_notMem (hmem d hd) (delayAt ψ ν)]
    have hdelay_meas : Measurable (delayAt ψ ν) := by
      have hstop_meas : Measurable ψ.stopTime := by
        refine measurable_withTop_nat_of_le fun n ↦ ?_
        exact (ψ.infoFiltration.le n) _ (ψ.isStoppingTime_infoFiltration n)
      have hfun : delayAt ψ ν = fun ω ↦ ENat.toENNReal (ψ.stopTime ω - (ν₀ : WithTop ℕ)) :=
        funext fun ω ↦ delayAt_def ψ ν ω
      rw [hfun]
      exact (measurable_of_countable (fun t : WithTop ℕ ↦ ENat.toENNReal t)).comp
        ((measurable_of_countable (fun t : WithTop ℕ ↦ t - (ν₀ : WithTop ℕ))).comp hstop_meas)
    rw [hpt, MeasureTheory.lintegral_finsetSum _ fun d hd ↦ hdelay_meas.indicator (hE_d_amb d hd)]
    exact Finset.sum_congr rfl fun d hd ↦ lintegral_indicator (hE_d_amb d hd) (delayAt ψ ν)
  calc ∫⁻ ω in E, delayAt ψ ν ω ∂P
      = (∫⁻ ω in E₀, delayAt ψ ν ω ∂P) +
          ∑ d ∈ Finset.Icc 1 K, ∫⁻ ω in E_d d, delayAt ψ ν ω ∂P := hint_split
    _ ≤ C * P E₀ + ∑ d ∈ Finset.Icc 1 K, C * P (E_d d) :=
        add_le_add hE₀_bound (Finset.sum_le_sum hE_d_bound)
    _ = C * (P E₀ + ∑ d ∈ Finset.Icc 1 K, P (E_d d)) := by
        rw [← Finset.mul_sum, ← mul_add]
    _ = C * P E := by rw [← hP_split]

/-- **Theorem 4 (`\label{thm:upper-bound}`)**: Asymptotic first-order worst-case detection delay
upper bound for `m`E-RCUSUM. For every `ε > 0`, for all sufficiently large thresholds `A`,
`sup_{G ∈ 𝒢} WADD_G(ψ_{mRC}) ≤ (1 + ε) * A / D(Gbar_{m-1} ‖ F_{m-1})`. -/
theorem thm_upper_bound {m : ℕ} {𝓧 : Fin m → Type*} [∀ i, MeasurableSpace (𝓧 i)]
    (M : RobustQCDModel m 𝓧) (a : Fin m → ℝ) (ha : ∀ i : Fin m, 0 < a i)
    (N : Fin m → ℕ) (hN : ∀ j : Fin m, 1 ≤ N j) (μ : ℝ) (hμ : 0 < μ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ A : ℝ in Filter.atTop, ∀ (hA : 0 < A),
      ⨆ G ∈ Set.pi Set.univ M.𝒢,
        wadd M.F G (mercPolicyOfModel M
          { A := A, hA := hA, a := a, ha := ha, N := N, hN := hN, μ := μ, hμ := hμ }) ≤
        ENNReal.ofReal ((1 + ε) * A / M.klReal ⟨m - 1, by have := M.hm; omega⟩) := by
  let iTop : Fin m := ⟨m - 1, by have := M.hm; omega⟩
  let llrFn : ∀ i : Fin m, 𝓧 i → ℝ := fun i ↦ MeasureTheory.llr (M.Gbar i) (M.F i)
  let ZT := ZTop M.hm llrFn
  let kl := M.klReal iTop
  have hkl_pos : 0 < kl := M.klReal_pos iTop
  let q : ℝ := ((preLaw M.Gbar) {ω | ∀ n : ℕ, 0 ≤ partialSumProcess ZT n ω}).toReal
  let K : ℕ := sojournBound N (m - 1)
  let C_const : ℝ := (K : ℝ) / q + (K : ℝ)
  obtain ⟨hq_pos, _⟩ := pos_q_lfl M
  obtain ⟨hZ_meas, hZ_indep, hZ_ident, hZ0_int, hZ0_mean⟩ := lfl_ZTop_iid_kl M
  have hμ_pos : 0 < ∫ ω, ZT 0 ω ∂(preLaw M.Gbar) := hZ0_mean ▸ hkl_pos
  obtain ⟨M₀, _, hM₀⟩ := ProbabilityTheory.exists_bound_lintegral_cusumStoppingTime_of_integrable
    hZ_meas hZ_indep hZ_ident hZ0_int (half_pos hμ_pos) (half_lt_self hμ_pos)
  have hdiv_ev := ProbabilityTheory.eventually_toReal_lintegral_cusumStoppingTime_div_le
    hZ_meas hZ_indep hZ_ident hZ0_int hμ_pos (ε / (2 * kl)) (by positivity)
  have hA_large : ∀ᶠ A : ℝ in Filter.atTop, max 1 (2 * C_const * kl / ε) ≤ A :=
    eventually_ge_atTop (max 1 (2 * C_const * kl / ε))
  filter_upwards [hdiv_ev, hA_large] with A hdiv hA_ge hA
  have hA_bound : 2 * C_const * kl / ε ≤ A := (le_max_right _ _).trans hA_ge
  have hC_term : C_const ≤ (ε / 2) * A / kl := by
    rw [le_div_iff₀ hkl_pos]
    rw [div_le_iff₀ hε] at hA_bound
    linarith
  have hEC_ne_top :
      ∫⁻ ω, ENat.toENNReal (cusumStoppingTime ZT A ω) ∂(preLaw M.Gbar) ≠ ⊤ :=
    ((hM₀ A hA).trans_lt ENNReal.ofReal_lt_top).ne
  have hdiv' :
      (∫⁻ ω, ENat.toENNReal (cusumStoppingTime ZT A ω) ∂(preLaw M.Gbar)).toReal / A ≤
        1 / kl + ε / (2 * kl) := by
    rwa [hZ0_mean] at hdiv
  have hEC_real :
      (∫⁻ ω, ENat.toENNReal (cusumStoppingTime ZT A ω) ∂(preLaw M.Gbar)).toReal ≤
        (1 + ε / 2) * A / kl := by
    have hmul := (div_le_iff₀ hA).mp hdiv'
    calc (∫⁻ ω, ENat.toENNReal (cusumStoppingTime ZT A ω) ∂(preLaw M.Gbar)).toReal
        ≤ (1 / kl + ε / (2 * kl)) * A := hmul
      _ = (1 + ε / 2) * A / kl := by ring
  have htotal_real :
      (∫⁻ ω, ENat.toENNReal (cusumStoppingTime ZT A ω) ∂(preLaw M.Gbar)).toReal + C_const ≤
        (1 + ε) * A / kl := by
    have hadd := add_le_add hEC_real hC_term
    have heq : (1 + ε / 2) * A / kl + (ε / 2) * A / kl = (1 + ε) * A / kl := by ring
    linarith
  have hEC_enn :
      ∫⁻ ω, ENat.toENNReal (cusumStoppingTime ZT A ω) ∂(preLaw M.Gbar) +
          ENNReal.ofReal ((K : ℝ) / q) + (K : ℝ≥0∞) ≤
        ENNReal.ofReal ((1 + ε) * A / kl) := by
    calc ∫⁻ ω, ENat.toENNReal (cusumStoppingTime ZT A ω) ∂(preLaw M.Gbar) +
          ENNReal.ofReal ((K : ℝ) / q) + (K : ℝ≥0∞)
        = ENNReal.ofReal
            ((∫⁻ ω, ENat.toENNReal (cusumStoppingTime ZT A ω) ∂(preLaw M.Gbar)).toReal) +
          ENNReal.ofReal ((K : ℝ) / q) + ENNReal.ofReal (K : ℝ) := by
          rw [ENNReal.ofReal_toReal hEC_ne_top, ENNReal.ofReal_natCast]
      _ = ENNReal.ofReal
            ((∫⁻ ω, ENat.toENNReal (cusumStoppingTime ZT A ω) ∂(preLaw M.Gbar)).toReal +
              C_const) := by
          have hKq_nn : 0 ≤ (K : ℝ) / q := div_nonneg (Nat.cast_nonneg K) hq_pos.le
          rw [← ENNReal.ofReal_add ENNReal.toReal_nonneg hKq_nn,
            ← ENNReal.ofReal_add (add_nonneg ENNReal.toReal_nonneg hKq_nn) (Nat.cast_nonneg K),
            add_assoc]
      _ ≤ ENNReal.ofReal ((1 + ε) * A / kl) := ENNReal.ofReal_le_ofReal htotal_real
  have hZT_eq : ZT = fun k x ↦ llrFn iTop (x k iTop) := ZTop_def M.hm llrFn
  have hZT_eq' : ZT = fun k x ↦ MeasureTheory.llr (M.Gbar ⟨m - 1, by have := M.hm; omega⟩)
      (M.F ⟨m - 1, by have := M.hm; omega⟩) (x k ⟨m - 1, by have := M.hm; omega⟩) := hZT_eq
  refine iSup₂_le fun G hG ↦ ?_
  let p : MERCUSUMParams m :=
    { A := A, hA := hA, a := a, ha := ha, N := N, hN := hN, μ := μ, hμ := hμ }
  have hbound := wadd_mercPolicyOfModel_le M p hG
  dsimp only at hbound
  rw [← hZT_eq'] at hbound
  exact hbound.trans hEC_enn

end MainTheorem

end Papers.arxiv_2610_16055
