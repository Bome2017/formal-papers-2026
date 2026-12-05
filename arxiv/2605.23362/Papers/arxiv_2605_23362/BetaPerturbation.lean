module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junghyun Lee, Sanghwa Kim, Yassir Jedra,
   Alexandre Proutière, Se-Young Yun, "Instance-Optimal Estimation with Multiple LLM Judges on a
   Budget", arXiv:2605.23362 (v1), https://arxiv.org/abs/2605.23362v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.Beta
public import PaperLib.Statistics.Sequential.InformationBound
public import Papers.arxiv_2605_23362.Defs

import Mathlib.InformationTheory.KullbackLeibler.ChainRule
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.Probability.Distributions.Bernoulli
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.Probability.Distributions.Affine

/-!
# Beta Perturbation Construction, Bandit KL Decomposition, and Data Processing

Information-theoretic lower-bound foundations for `arXiv:2605.23362v1`:
1. **Bandit KL decomposition & expected budget** (`903Proof-Lower-whp.tex:15-18, 41-45`):
   `klDiv_trajPrefixMeasure_eq_sum`, `klDiv_trajMeasure_eq_sum`, `klDiv_runMeasure_eq_sum`,
   `toReal_klDiv_runMeasure_eq_sum`, `expected_pullCount_cost_le_of_ae_runMeasure`.
2. **Garivier–Ménard–Stoltz Bernoulli KL data processing** (`\label{lem:data-processing}`,
   `903Proof-Lower-whp.tex:71-79`): `binaryKLDiv_event_le_toReal_klDiv`,
   `ofReal_binaryKLDiv_integral_le_klDiv`, `binaryKLDiv_integral_le_toReal_klDiv`,
   `iSup_ofReal_binaryKLDiv_integral_le_klDiv`.
3. **Four-parameter Beta perturbation family**
   (`903Proof-Lower-whp.tex:22-31`, `905BetaConstruction.tex`): `betaPerturbEnv`,
   `isBoundedScoreEnv_betaPerturbEnv`, `prop_beta_construction` (covering `|Δ k| ≤ R_k / 2` with
   `betaKLConst1 = 81`, `betaKLConst2 = 144` and `|Δ k| ≤ R_k / 4` with `71485 / 3528`,
   `10880 / 441`).

## Formalization notes
None.
-/

public section

namespace Papers.arxiv_2605_23362

open Filter InformationTheory MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ENNReal NNReal

/-! ### 1. Bandit KL divergence decomposition and expected budget bound -/

/-- Measurable equivalence splitting a `(t + 1)`-round history via `Fin.snoc`. -/
def snocHistEquiv (K J t : ℕ) : (Hist K J t × (QueryAct K J × ℝ)) ≃ᵐ Hist K J (t + 1) where
  toFun := snocHist
  invFun h := (Fin.init h, h (Fin.last t))
  left_inv := fun ⟨_, _⟩ ↦
    Prod.ext (funext fun _ ↦ by simp [snocHist_apply]) (by simp [snocHist_apply])
  right_inv h := by rw [snocHist_apply]; exact Fin.snoc_init_self h
  measurable_toFun := measurable_snocHist
  measurable_invFun := Measurable.prodMk
    (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.castSucc)
    (measurable_pi_apply (Fin.last t))

@[simp] lemma coe_snocHistEquiv (K J t : ℕ) :
    (snocHistEquiv K J t : Hist K J t × (QueryAct K J × ℝ) → Hist K J (t + 1)) = snocHist := by rfl

/-- Pull counts over `t` rounds never exceed `t`. -/
lemma pullCount_le {K J t : ℕ} (h : Hist K J t) (k : Fin K) (j : Fin J) : pullCount h k j ≤ t := by
  simpa [pullCount_def] using
    Finset.card_filter_le (Finset.univ : Finset (Fin t)) (fun i ↦ (h i).1 = QueryAct.query k j)

/-- Real-valued pull counts are integrable under any finite measure on `Hist K J t`. -/
lemma integrable_pullCount {K J t : ℕ} (μ : Measure (Hist K J t)) [IsFiniteMeasure μ]
    (k : Fin K) (j : Fin J) : Integrable (fun h ↦ (pullCount h k j : ℝ)) μ :=
  Integrable.of_bound ((measurable_from_top.comp (measurable_pullCount k j)).aestronglyMeasurable)
    (t : ℝ) (Eventually.of_forall fun h ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
      exact Nat.cast_le.mpr (pullCount_le h k j))

/-- Lebesgue integral finiteness for `(pullCount h k j : ℝ≥0∞)` under any finite measure. -/
lemma lintegral_pullCount_ne_top {K J t : ℕ} (μ : Measure (Hist K J t)) [IsFiniteMeasure μ]
    (k : Fin K) (j : Fin J) : ∫⁻ h, (pullCount h k j : ℝ≥0∞) ∂μ ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top t) (measure_ne_top μ univ))
    ((lintegral_mono fun h ↦ Nat.cast_le.mpr (pullCount_le h k j)).trans_eq
      (lintegral_const (t : ℝ≥0∞)))

/-- Compatibility between Bochner and Lebesgue integrals of `pullCount` (`ℝ≥0∞` form). -/
lemma ofReal_integral_pullCount {K J t : ℕ} (μ : Measure (Hist K J t)) [IsFiniteMeasure μ]
    (k : Fin K) (j : Fin J) :
    ENNReal.ofReal (∫ h, (pullCount h k j : ℝ) ∂μ) = ∫⁻ h, (pullCount h k j : ℝ≥0∞) ∂μ := by
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)
      ((measurable_from_top.comp (measurable_pullCount k j)).aestronglyMeasurable),
    show (fun h : Hist K J t ↦ ENNReal.ofReal (pullCount h k j : ℝ)) =
      fun h ↦ (pullCount h k j : ℝ≥0∞) from funext fun _ ↦ ENNReal.ofReal_natCast _,
    ENNReal.ofReal_toReal (lintegral_pullCount_ne_top μ k j)]

/-- Compatibility between Lebesgue and Bochner integrals of `pullCount` (`ℝ` form). -/
lemma toReal_lintegral_pullCount {K J t : ℕ} (μ : Measure (Hist K J t)) [IsFiniteMeasure μ]
    (k : Fin K) (j : Fin J) :
    (∫⁻ h, (pullCount h k j : ℝ≥0∞) ∂μ).toReal = ∫ h, (pullCount h k j : ℝ) ∂μ := by
  rw [← ofReal_integral_pullCount μ k j,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ Nat.cast_nonneg _)]

/-- Expected pull counts are nonnegative. -/
lemma integral_pullCount_nonneg {K J t : ℕ} (μ : Measure (Hist K J t)) (k : Fin K) (j : Fin J) :
    0 ≤ ∫ h, (pullCount h k j : ℝ) ∂μ := integral_nonneg fun _ ↦ Nat.cast_nonneg _

private lemma klDiv_obsKernel_eq_sum {K J : ℕ} (ν₁ ν₂ : Fin K → Fin J → Measure ℝ)
    (a : QueryAct K J) : klDiv (obsKernel ν₁ a) (obsKernel ν₂ a) = ∑ k : Fin K, ∑ j : Fin J,
      ({QueryAct.query k j} : Set (QueryAct K J)).indicator
        (fun _ ↦ klDiv (ν₁ k j) (ν₂ k j)) a := by
  cases a with
  | abstain => simp [obsKernel_abstain]
  | query k₀ j₀ =>
      rw [obsKernel_query, obsKernel_query, Finset.sum_eq_single k₀, Finset.sum_eq_single j₀]
      · simp
      · intro _ _ hj; simp [hj.symm]
      · intro h; exact absurd (Finset.mem_univ j₀) h
      · intro _ _ hk; exact Finset.sum_eq_zero fun _ _ ↦ by simp [hk.symm]
      · intro h; exact absurd (Finset.mem_univ k₀) h

private lemma klDiv_stepKernel_eq_sum {K J T : ℕ} (alg : SequentialAlgorithm K J T)
    (ν₁ ν₂ : Fin K → Fin J → Measure ℝ) [∀ k j, IsProbabilityMeasure (ν₁ k j)]
    [∀ k j, IsProbabilityMeasure (ν₂ k j)] (s : Fin T) (h : Hist K J s) :
    klDiv (stepKernel alg ν₁ s h) (stepKernel alg ν₂ s h) = ∑ k : Fin K, ∑ j : Fin J,
      (alg.policy s h) {QueryAct.query k j} * klDiv (ν₁ k j) (ν₂ k j) := by
  rw [stepKernel_apply, stepKernel_apply, TauCeti.klDiv_compProd_right,
    funext (klDiv_obsKernel_eq_sum ν₁ ν₂),
    lintegral_finsetSum _ fun _ _ ↦ Finset.measurable_sum _ fun _ _ ↦ Measurable.of_discrete]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [lintegral_finsetSum _ fun _ _ ↦ Measurable.of_discrete]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [lintegral_indicator_const (MeasurableSet.singleton (QueryAct.query k j)), mul_comm]

private lemma lintegral_pullCount_trajPrefixMeasure_succ {K J T : ℕ}
    (alg : SequentialAlgorithm K J T) (ν : Fin K → Fin J → Measure ℝ)
    [∀ k j, IsProbabilityMeasure (ν k j)] (t : ℕ) (ht : t + 1 ≤ T) (k : Fin K) (j : Fin J) :
    ∫⁻ h', (pullCount h' k j : ℝ≥0∞) ∂(trajPrefixMeasure alg ν (t + 1) ht) =
      (∫⁻ h, (pullCount h k j : ℝ≥0∞) ∂(trajPrefixMeasure alg ν t (Nat.le_of_succ_le ht))) +
        ∫⁻ h, (alg.policy ⟨t, ht⟩ h) {QueryAct.query k j}
          ∂(trajPrefixMeasure alg ν t (Nat.le_of_succ_le ht)) := by
  have hmk : IsMarkovKernel (stepKernel alg ν ⟨t, ht⟩ : Kernel (Hist K J t) (QueryAct K J × ℝ)) :=
    instIsMarkovKernelStepKernel alg ν ⟨t, ht⟩
  have hm_pc : Measurable fun h' : Hist K J (t + 1) ↦ (pullCount h' k j : ℝ≥0∞) :=
    measurable_from_top.comp (measurable_pullCount k j)
  have hm_fst : Measurable fun p : Hist K J t × (QueryAct K J × ℝ) ↦ (pullCount p.1 k j : ℝ≥0∞) :=
    (measurable_from_top.comp (measurable_pullCount k j)).comp measurable_fst
  have hm_ind : Measurable fun p : Hist K J t × (QueryAct K J × ℝ) ↦
      if p.2.1 = QueryAct.query k j then (1 : ℝ≥0∞) else 0 :=
    Measurable.ite ((measurable_fst.comp measurable_snd)
      (MeasurableSet.singleton (QueryAct.query k j))) measurable_const measurable_const
  rw [trajPrefixMeasure_succ, lintegral_map hm_pc measurable_snocHist,
    show (fun p : Hist K J t × (QueryAct K J × ℝ) ↦ (pullCount (snocHist p) k j : ℝ≥0∞)) =
      fun p ↦ (pullCount p.1 k j : ℝ≥0∞) + if p.2.1 = QueryAct.query k j then (1 : ℝ≥0∞) else 0
      from funext fun ⟨_, _⟩ ↦ by rw [pullCount_snocHist]; split_ifs <;> simp,
    lintegral_add_left hm_fst, Measure.lintegral_compProd hm_fst, Measure.lintegral_compProd hm_ind]
  congr 1
  · refine lintegral_congr fun h ↦ ?_
    have _ : IsProbabilityMeasure (stepKernel alg ν ⟨t, ht⟩ h) := hmk.isProbabilityMeasure h
    simp
  · refine lintegral_congr fun h ↦ ?_
    have hm_step : Measurable fun step : QueryAct K J × ℝ ↦
        if step.1 = QueryAct.query k j then (1 : ℝ≥0∞) else 0 :=
      Measurable.ite (measurable_fst (MeasurableSet.singleton (QueryAct.query k j)))
        measurable_const measurable_const
    rw [stepKernel_apply alg ν ⟨t, ht⟩ h, Measure.lintegral_compProd hm_step,
      show (fun a : QueryAct K J ↦ ∫⁻ _, (if a = QueryAct.query k j then (1 : ℝ≥0∞) else 0)
        ∂(obsKernel ν a)) = ({QueryAct.query k j} : Set (QueryAct K J)).indicator 1 from
        funext fun a ↦ by by_cases ha : a = QueryAct.query k j <;> simp [ha],
      lintegral_indicator_one (MeasurableSet.singleton (QueryAct.query k j))]

private lemma klDiv_map_measurableEquiv {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (e : X ≃ᵐ Y) :
    klDiv (μ.map e) (ν.map e) = klDiv μ ν := by
  refine le_antisymm (klDiv_map_le μ ν e.measurable) ?_
  have h := klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable
  rwa [MeasurableEquiv.map_symm_map, MeasurableEquiv.map_symm_map] at h

/-- **Bandit KL Divergence Decomposition (prefix form, Lemma 15.1 of Lattimore–Szepesvári).** -/
theorem klDiv_trajPrefixMeasure_eq_sum {K J T : ℕ} (alg : SequentialAlgorithm K J T)
    (ν₁ ν₂ : Fin K → Fin J → Measure ℝ) [∀ k j, IsProbabilityMeasure (ν₁ k j)]
    [∀ k j, IsProbabilityMeasure (ν₂ k j)] : ∀ (t : ℕ) (ht : t ≤ T),
      klDiv (trajPrefixMeasure alg ν₁ t ht) (trajPrefixMeasure alg ν₂ t ht) =
        ∑ k : Fin K, ∑ j : Fin J,
          (∫⁻ h, (pullCount h k j : ℝ≥0∞) ∂(trajPrefixMeasure alg ν₁ t ht)) *
            klDiv (ν₁ k j) (ν₂ k j)
  | 0, _ => by simp [trajPrefixMeasure_zero]
  | t + 1, ht => by
      have _ : IsMarkovKernel (stepKernel alg ν₁ ⟨t, ht⟩ :
          Kernel (Hist K J t) (QueryAct K J × ℝ)) := instIsMarkovKernelStepKernel alg ν₁ ⟨t, ht⟩
      have _ : IsMarkovKernel (stepKernel alg ν₂ ⟨t, ht⟩ :
          Kernel (Hist K J t) (QueryAct K J × ℝ)) := instIsMarkovKernelStepKernel alg ν₂ ⟨t, ht⟩
      conv_lhs =>
        rw [trajPrefixMeasure_succ, trajPrefixMeasure_succ, ← coe_snocHistEquiv K J t,
          klDiv_map_measurableEquiv _ _ (snocHistEquiv K J t)]
      rw [TauCeti.klDiv_compProd_eq_add_lintegral,
        klDiv_trajPrefixMeasure_eq_sum alg ν₁ ν₂ t (Nat.le_of_succ_le ht)]
      have hm_pol : ∀ k j, Measurable fun h : Hist K J t ↦
          (alg.policy ⟨t, ht⟩ h) {QueryAct.query k j} * klDiv (ν₁ k j) (ν₂ k j) :=
        fun k j ↦ ((alg.policy ⟨t, ht⟩).measurable_coe
          (MeasurableSet.singleton (QueryAct.query k j))).mul_const _
      rw [funext (klDiv_stepKernel_eq_sum alg ν₁ ν₂ ⟨t, ht⟩),
        lintegral_finsetSum _ fun k _ ↦ Finset.measurable_sum _ fun j _ ↦ hm_pol k j,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [lintegral_finsetSum _ fun j _ ↦ hm_pol k j, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [lintegral_mul_const _ ((alg.policy ⟨t, ht⟩).measurable_coe
            (MeasurableSet.singleton (QueryAct.query k j))),
          ← add_mul, lintegral_pullCount_trajPrefixMeasure_succ alg ν₁ t ht k j]

section BanditKL
variable {K J T : ℕ} (alg : SequentialAlgorithm K J T) (ν₁ ν₂ : Fin K → Fin J → Measure ℝ)
  [∀ k j, IsProbabilityMeasure (ν₁ k j)] [∀ k j, IsProbabilityMeasure (ν₂ k j)]

/-- **Bandit KL Divergence Decomposition (full trajectory form, `903Proof-Lower-whp.tex:43`).** -/
theorem klDiv_trajMeasure_eq_sum :
    klDiv (trajMeasure alg ν₁) (trajMeasure alg ν₂) = ∑ k : Fin K, ∑ j : Fin J,
      (∫⁻ h, (pullCount h k j : ℝ≥0∞) ∂(trajMeasure alg ν₁)) * klDiv (ν₁ k j) (ν₂ k j) := by
  rw [trajMeasure_def, trajMeasure_def]; exact klDiv_trajPrefixMeasure_eq_sum alg ν₁ ν₂ T le_rfl

/-- Appending the algorithm's shared randomized estimator `alg.estimator` preserves `klDiv`. -/
theorem klDiv_runMeasure_eq_klDiv_trajMeasure :
    klDiv (runMeasure alg ν₁) (runMeasure alg ν₂) =
      klDiv (trajMeasure alg ν₁) (trajMeasure alg ν₂) := by
  rw [runMeasure_def, runMeasure_def, TauCeti.klDiv_compProd_eq_add_lintegral]; simp

/-- **Bandit KL Divergence Decomposition (joint `(history, estimate)` run measure form).** -/
theorem klDiv_runMeasure_eq_sum :
    klDiv (runMeasure alg ν₁) (runMeasure alg ν₂) = ∑ k : Fin K, ∑ j : Fin J,
      (∫⁻ h, (pullCount h k j : ℝ≥0∞) ∂(trajMeasure alg ν₁)) * klDiv (ν₁ k j) (ν₂ k j) := by
  rw [klDiv_runMeasure_eq_klDiv_trajMeasure, klDiv_trajMeasure_eq_sum]
end BanditKL

section FiniteBanditKL
variable {K J T : ℕ} (alg : SequentialAlgorithm K J T) {ν₁ ν₂ : Fin K → Fin J → Measure ℝ}
  [∀ k j, IsProbabilityMeasure (ν₁ k j)] [∀ k j, IsProbabilityMeasure (ν₂ k j)]

/-- Finiteness of `klDiv (trajMeasure alg ν₁) (trajMeasure alg ν₂)` under finite coordinate KLs. -/
theorem klDiv_trajMeasure_ne_top (hkl : ∀ k j, klDiv (ν₁ k j) (ν₂ k j) ≠ ⊤) :
    klDiv (trajMeasure alg ν₁) (trajMeasure alg ν₂) ≠ ⊤ := by
  rw [klDiv_trajMeasure_eq_sum]
  exact ne_of_lt (ENNReal.sum_lt_top.mpr fun k _ ↦ ENNReal.sum_lt_top.mpr fun j _ ↦
    (ENNReal.mul_ne_top (lintegral_pullCount_ne_top (trajMeasure alg ν₁) k j) (hkl k j)).lt_top)

/-- Finiteness of `klDiv (runMeasure alg ν₁) (runMeasure alg ν₂)` under finite coordinate KLs. -/
theorem klDiv_runMeasure_ne_top (hkl : ∀ k j, klDiv (ν₁ k j) (ν₂ k j) ≠ ⊤) :
    klDiv (runMeasure alg ν₁) (runMeasure alg ν₂) ≠ ⊤ :=
  klDiv_runMeasure_eq_klDiv_trajMeasure alg ν₁ ν₂ ▸ klDiv_trajMeasure_ne_top alg hkl

/-- Real-valued bandit KL divergence decomposition for `trajMeasure`. -/
theorem toReal_klDiv_trajMeasure_eq_sum (hkl : ∀ k j, klDiv (ν₁ k j) (ν₂ k j) ≠ ⊤) :
    (klDiv (trajMeasure alg ν₁) (trajMeasure alg ν₂)).toReal = ∑ k : Fin K, ∑ j : Fin J,
      (∫ h, (pullCount h k j : ℝ) ∂(trajMeasure alg ν₁)) * (klDiv (ν₁ k j) (ν₂ k j)).toReal := by
  rw [klDiv_trajMeasure_eq_sum, ENNReal.toReal_sum fun k _ ↦ ne_of_lt
    (ENNReal.sum_lt_top.mpr fun j _ ↦
      (ENNReal.mul_ne_top (lintegral_pullCount_ne_top _ k j) (hkl k j)).lt_top)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [ENNReal.toReal_sum fun j _ ↦ ENNReal.mul_ne_top (lintegral_pullCount_ne_top _ k j) (hkl k j)]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [ENNReal.toReal_mul, toReal_lintegral_pullCount]

/-- **Real-valued Bandit KL Divergence Decomposition (`runMeasure` form,
`903Proof-Lower-whp.tex:43`).** -/
theorem toReal_klDiv_runMeasure_eq_sum (hkl : ∀ k j, klDiv (ν₁ k j) (ν₂ k j) ≠ ⊤) :
    (klDiv (runMeasure alg ν₁) (runMeasure alg ν₂)).toReal = ∑ k : Fin K, ∑ j : Fin J,
      (∫ h, (pullCount h k j : ℝ) ∂(trajMeasure alg ν₁)) * (klDiv (ν₁ k j) (ν₂ k j)).toReal := by
  rw [klDiv_runMeasure_eq_klDiv_trajMeasure, toReal_klDiv_trajMeasure_eq_sum alg hkl]

/-- Quadratic run-measure KL bound from coordinatewise quadratic KL bounds
(`903Proof-Lower-whp.tex:44`). -/
theorem toReal_klDiv_runMeasure_le_of_coord_le {σ : Fin K → Fin J → ℝ} {Δ : Fin K → ℝ} {C : ℝ}
    (hkl : ∀ k j, klDiv (ν₁ k j) (ν₂ k j) ≠ ⊤)
    (hle : ∀ k j, (klDiv (ν₁ k j) (ν₂ k j)).toReal ≤ C * (Δ k) ^ 2 / (σ k j) ^ 2) :
    (klDiv (runMeasure alg ν₁) (runMeasure alg ν₂)).toReal ≤ C * ∑ k : Fin K,
      (∑ j : Fin J, (∫ h, (pullCount h k j : ℝ) ∂(trajMeasure alg ν₁)) / (σ k j) ^ 2) *
        (Δ k) ^ 2 := by
  rw [toReal_klDiv_runMeasure_eq_sum alg hkl, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ ↦
    (mul_le_mul_of_nonneg_left (hle k j) (integral_pullCount_nonneg _ k j)).trans_eq (by ring)
end FiniteBanditKL

/-- Marginalizing `pullCount` from `runMeasure` recovers its expectation under `trajMeasure`. -/
lemma integral_pullCount_runMeasure {K J T : ℕ} (alg : SequentialAlgorithm K J T)
    (ν : Fin K → Fin J → Measure ℝ) [∀ k j, IsProbabilityMeasure (ν k j)] (k : Fin K) (j : Fin J) :
    ∫ ω, (pullCount ω.1 k j : ℝ) ∂(runMeasure alg ν) =
      ∫ h, (pullCount h k j : ℝ) ∂(trajMeasure alg ν) := by
  have hmap : Measure.map Prod.fst (runMeasure alg ν) = trajMeasure alg ν := fst_runMeasure alg ν
  rw [← hmap]
  exact (integral_map measurable_fst.aemeasurable
    (measurable_from_top.comp (measurable_pullCount k j)).aestronglyMeasurable).symm

/-- **Expected budget bound (`903Proof-Lower-whp.tex:17`)**: `totalCost c ω.1 ≤ B` a.e. under
`runMeasure alg ν` implies the expected pull-count budget bound under `trajMeasure alg ν`. -/
theorem expected_pullCount_cost_le_of_ae_runMeasure {K J T : ℕ}
    {alg : SequentialAlgorithm K J T} {ν : Fin K → Fin J → Measure ℝ}
    [∀ k j, IsProbabilityMeasure (ν k j)] {c : Fin J → ℝ} {B : ℝ}
    (hB : ∀ᵐ ω ∂(runMeasure alg ν), totalCost c ω.1 ≤ B) :
    ∑ j : Fin J, c j * ∑ k : Fin K, (∫ h, (pullCount h k j : ℝ) ∂(trajMeasure alg ν)) ≤ B := by
  have hmap_eq : Measure.map Prod.fst (runMeasure alg ν) = trajMeasure alg ν := fst_runMeasure alg ν
  have hint_traj : Integrable (totalCost c) (trajMeasure alg ν) := by
    rw [funext (totalCost_def c)]
    exact integrable_finsetSum _ fun j _ ↦
      (integrable_finsetSum _ fun k _ ↦ integrable_pullCount (trajMeasure alg ν) k j).const_mul _
  have hint_run : Integrable (fun ω : Hist K J T × (Fin K → ℝ) ↦ totalCost c ω.1)
      (runMeasure alg ν) := (integrable_map_measure (measurable_totalCost c).aestronglyMeasurable
    measurable_fst.aemeasurable).mp (hmap_eq.symm ▸ hint_traj)
  have hle : ∫ ω, totalCost c ω.1 ∂(runMeasure alg ν) ≤ B :=
    (integral_mono_ae hint_run (integrable_const B) hB).trans_eq (by simp)
  have hmap : ∫ h, totalCost c h ∂(trajMeasure alg ν) =
      ∫ ω, totalCost c ω.1 ∂(runMeasure alg ν) := by
    rw [← hmap_eq]
    exact integral_map measurable_fst.aemeasurable (measurable_totalCost c).aestronglyMeasurable
  have heq : ∫ h, totalCost c h ∂(trajMeasure alg ν) =
      ∑ j : Fin J, c j * ∑ k : Fin K, (∫ h, (pullCount h k j : ℝ) ∂(trajMeasure alg ν)) := by
    rw [funext (totalCost_def c), integral_finsetSum _ fun j _ ↦
      (integrable_finsetSum _ fun k _ ↦ integrable_pullCount _ k j).const_mul _]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_const_mul, integral_finsetSum _ fun k _ ↦ integrable_pullCount _ k j]
  linarith

/-- Pair-indexed form of `expected_pullCount_cost_le_of_ae_runMeasure`. -/
theorem expected_pullCount_cost_pairs_le_of_ae_runMeasure {K J T : ℕ}
    {alg : SequentialAlgorithm K J T} {ν : Fin K → Fin J → Measure ℝ}
    [∀ k j, IsProbabilityMeasure (ν k j)] {c : Fin J → ℝ} {B : ℝ}
    (hB : ∀ᵐ ω ∂(runMeasure alg ν), totalCost c ω.1 ≤ B) :
    ∑ k : Fin K, ∑ j : Fin J, c j * (∫ h, (pullCount h k j : ℝ) ∂(trajMeasure alg ν)) ≤ B := by
  refine (?_ : _ = ∑ j : Fin J, c j * ∑ k : Fin K, _).trans_le
    (expected_pullCount_cost_le_of_ae_runMeasure hB)
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm

/-! ### 2. Garivier–Ménard–Stoltz Bernoulli KL data processing -/

private noncomputable def bernoulliRoundingKernel {Ω : Type*} [MeasurableSpace Ω]
    (Z : Ω → ℝ) (hZ : Measurable Z) (hZ_mem : ∀ ω, Z ω ∈ Icc (0 : ℝ) 1) : Kernel Ω Bool where
  toFun ω := bernoulliMeasure true false ⟨Z ω, hZ_mem ω⟩
  measurable' := Measure.measurable_of_measurable_coe _ fun s hs ↦ by
    classical
    rw [show (fun ω : Ω ↦ bernoulliMeasure true false ⟨Z ω, hZ_mem ω⟩ s) =
      fun ω ↦ if true ∈ s then if false ∈ s then (1 : ℝ≥0∞) else ENNReal.ofReal (Z ω)
        else if false ∈ s then ENNReal.ofReal (1 - Z ω) else 0 from funext fun ω ↦ by
          rw [bernoulliMeasure_apply ⟨Z ω, hZ_mem ω⟩ hs, ENNReal.ofReal_eq_coe_nnreal (hZ_mem ω).1,
            ENNReal.ofReal_eq_coe_nnreal (sub_nonneg.mpr (hZ_mem ω).2)]; rfl]
    by_cases ht : true ∈ s <;> by_cases hf : false ∈ s <;> simp only [ht, hf, ↓reduceIte]
    · exact measurable_const
    · exact ENNReal.measurable_ofReal.comp hZ
    · exact ENNReal.measurable_ofReal.comp (measurable_const.sub hZ)
    · exact measurable_const

private instance instIsMarkovKernelBernoulliRounding {Ω : Type*} [MeasurableSpace Ω]
    (Z : Ω → ℝ) (hZ : Measurable Z) (hZ_mem : ∀ ω, Z ω ∈ Icc (0 : ℝ) 1) :
    IsMarkovKernel (bernoulliRoundingKernel Z hZ hZ_mem) where
  isProbabilityMeasure _ := by dsimp [bernoulliRoundingKernel]; infer_instance

private lemma measureReal_compProd_bernoulliRounding_true {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ : Measurable Z)
    (hZ_mem : ∀ ω, Z ω ∈ Icc (0 : ℝ) 1) :
    (P ⊗ₘ bernoulliRoundingKernel Z hZ hZ_mem).real (univ ×ˢ ({true} : Set Bool)) =
      ∫ ω, Z ω ∂P := by
  let κ := bernoulliRoundingKernel Z hZ hZ_mem
  rw [measureReal_def, Measure.compProd_apply_prod MeasurableSet.univ
      (MeasurableSet.singleton true), Measure.restrict_univ,
    show (fun ω : Ω ↦ κ ω {true}) = fun ω ↦ ENNReal.ofReal (Z ω) from funext fun ω ↦ by
      dsimp [κ, bernoulliRoundingKernel]
      rw [bernoulliMeasure_apply_of_mem_of_notMem ⟨Z ω, hZ_mem ω⟩ (MeasurableSet.singleton true)
        (mem_singleton true) (by simp), ENNReal.ofReal_eq_coe_nnreal (hZ_mem ω).1]; rfl,
    ← integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun ω ↦ (hZ_mem ω).1)
      hZ.aestronglyMeasurable]

/-- The expectation of any measurable `Z : Ω → [0, 1]` under a probability measure lies in `[0, 1]`.
-/
lemma integral_mem_Icc_of_mem_Icc {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ : Measurable Z) (hZ_mem : ∀ ω, Z ω ∈ Icc (0 : ℝ) 1) :
    (∫ ω, Z ω ∂P) ∈ Icc (0 : ℝ) 1 := by
  have hint : Integrable Z P := Integrable.of_bound hZ.aestronglyMeasurable 1
    (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hZ_mem ω).1]; exact (hZ_mem ω).2)
  exact ⟨integral_nonneg fun ω ↦ (hZ_mem ω).1, (integral_mono_ae hint (integrable_const 1)
    (Eventually.of_forall fun ω ↦ (hZ_mem ω).2)).trans_eq (by simp)⟩

/-- **Garivier–Ménard–Stoltz Data Processing Inequality for events (`ℝ` form).** -/
theorem binaryKLDiv_event_le_toReal_klDiv {Ω : Type*} [MeasurableSpace Ω]
    {P₁ P₂ : Measure Ω} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂] {E : Set Ω}
    (hE : MeasurableSet E) (hq : P₂.real E ∈ Ioo 0 1) (hkl : klDiv P₁ P₂ ≠ ⊤) :
    binaryKLDiv (P₁.real E) (P₂.real E) ≤ (klDiv P₁ P₂).toReal :=
  binaryKLDiv_measureReal_le_toReal_klDiv hE hq hkl

/-- **Garivier–Ménard–Stoltz Data Processing Inequality (`\label{lem:data-processing}`, `ℝ≥0∞`
form).** Holds unconditionally for all measurable `Z : Ω → [0, 1]`. -/
theorem ofReal_binaryKLDiv_integral_le_klDiv {Ω : Type*} [MeasurableSpace Ω]
    {P₁ P₂ : Measure Ω} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂] {Z : Ω → ℝ}
    (hZ : Measurable Z) (hZ_mem : ∀ ω, Z ω ∈ Icc (0 : ℝ) 1) :
    ENNReal.ofReal (binaryKLDiv (∫ ω, Z ω ∂P₁) (∫ ω, Z ω ∂P₂)) ≤ klDiv P₁ P₂ := by
  have hp := integral_mem_Icc_of_mem_Icc P₁ hZ hZ_mem
  have hq := integral_mem_Icc_of_mem_Icc P₂ hZ hZ_mem
  have hzero : ∀ x ∈ Icc (0 : ℝ) 1, binaryKLDiv x 0 ≤ 0 := fun x hx ↦ by
    simpa [binaryKLDiv_def] using mul_nonpos_of_nonneg_of_nonpos
      (sub_nonneg.mpr hx.2) (Real.log_nonpos (sub_nonneg.mpr hx.2) (by linarith [hx.1]))
  by_cases hq0 : (∫ ω, Z ω ∂P₂) = 0
  · simp [hq0, ENNReal.ofReal_eq_zero.mpr (hzero _ hp)]
  · by_cases hq1 : (∫ ω, Z ω ∂P₂) = 1
    · have hle : binaryKLDiv (∫ ω, Z ω ∂P₁) 1 ≤ 0 := by
        rw [← binaryKLDiv_one_sub, sub_self]
        exact hzero _ ⟨sub_nonneg.mpr hp.2, by linarith [hp.1]⟩
      simp [hq1, ENNReal.ofReal_eq_zero.mpr hle]
    · let κ := bernoulliRoundingKernel Z hZ hZ_mem
      have h1 := measureReal_compProd_bernoulliRounding_true P₁ hZ hZ_mem
      have h2 := measureReal_compProd_bernoulliRounding_true P₂ hZ hZ_mem
      rw [← h1, ← h2, show klDiv P₁ P₂ = klDiv (P₁ ⊗ₘ κ) (P₂ ⊗ₘ κ) by
        rw [TauCeti.klDiv_compProd_eq_add_lintegral]; simp]
      exact ofReal_binaryKLDiv_measureReal_le_klDiv
        (MeasurableSet.univ.prod (MeasurableSet.singleton true))
        (h2.symm ▸ ⟨lt_of_le_of_ne hq.1 (Ne.symm hq0), lt_of_le_of_ne hq.2 hq1⟩)

/-- **Garivier–Ménard–Stoltz Data Processing Inequality (`\label{lem:data-processing}`, `ℝ` form,
`903Proof-Lower-whp.tex:71-79`).** -/
theorem binaryKLDiv_integral_le_toReal_klDiv {Ω : Type*} [MeasurableSpace Ω]
    {P₁ P₂ : Measure Ω} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂] {Z : Ω → ℝ}
    (hZ : Measurable Z) (hZ_mem : ∀ ω, Z ω ∈ Icc (0 : ℝ) 1) (hkl : klDiv P₁ P₂ ≠ ⊤) :
    binaryKLDiv (∫ ω, Z ω ∂P₁) (∫ ω, Z ω ∂P₂) ≤ (klDiv P₁ P₂).toReal :=
  (ENNReal.ofReal_le_iff_le_toReal hkl).mp (ofReal_binaryKLDiv_integral_le_klDiv hZ hZ_mem)

/-- Supremum form of `\label{lem:data-processing}` over all measurable `Z : Ω → [0, 1]`. -/
theorem iSup_ofReal_binaryKLDiv_integral_le_klDiv {Ω : Type*} [MeasurableSpace Ω]
    (P₁ P₂ : Measure Ω) [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂] :
    (⨆ (Z : Ω → ℝ) (_ : Measurable Z) (_ : ∀ ω, Z ω ∈ Icc (0 : ℝ) 1),
      ENNReal.ofReal (binaryKLDiv (∫ ω, Z ω ∂P₁) (∫ ω, Z ω ∂P₂))) ≤ klDiv P₁ P₂ :=
  iSup_le fun _ ↦ iSup_le fun hZ ↦ iSup_le fun hZ_mem ↦
    ofReal_binaryKLDiv_integral_le_klDiv hZ hZ_mem

/-! ### 3. Proposition C.1: Four-parameter Beta perturbation construction -/

/-- Boundary margin `R_k = min (s₀ k) (R - s₀ k)` (`905BetaConstruction.tex:16`). -/
def betaRadius {K : ℕ} (R : ℝ) (s₀ : Fin K → ℝ) (k : Fin K) : ℝ := min (s₀ k) (R - s₀ k)
lemma betaRadius_def {K : ℕ} (R : ℝ) (s₀ : Fin K → ℝ) (k : Fin K) :
    betaRadius R s₀ k = min (s₀ k) (R - s₀ k) := by rfl
@[simp] lemma betaRadius_apply {K : ℕ} (R : ℝ) (s₀ : Fin K → ℝ) (k : Fin K) :
    betaRadius R s₀ k = min (s₀ k) (R - s₀ k) := by rfl
lemma betaRadius_pos_iff {K : ℕ} {R : ℝ} {s₀ : Fin K → ℝ} {k : Fin K} :
    0 < betaRadius R s₀ k ↔ s₀ k ∈ Ioo 0 R := by
  simp only [betaRadius_def, lt_min_iff, mem_Ioo, sub_pos]

/-- Normalized variance `q_{k,j} = (σ k j)^2 / (4 * R_k^2)` (`905BetaConstruction.tex:21`). -/
noncomputable def betaNormVar {K J : ℕ} (R : ℝ) (s₀ : Fin K → ℝ) (σ : Fin K → Fin J → ℝ)
    (k : Fin K) (j : Fin J) : ℝ := (σ k j) ^ 2 / (4 * (betaRadius R s₀ k) ^ 2)
lemma betaNormVar_def {K J : ℕ} (R : ℝ) (s₀ : Fin K → ℝ) (σ : Fin K → Fin J → ℝ)
    (k : Fin K) (j : Fin J) :
    betaNormVar R s₀ σ k j = (σ k j) ^ 2 / (4 * (betaRadius R s₀ k) ^ 2) := by rfl

/-- Normalized mean shift `d_k(Δ) = Δ k / (2 * R_k)` (`905BetaConstruction.tex:21`). -/
noncomputable def betaNormShift {K : ℕ} (R : ℝ) (s₀ Δ : Fin K → ℝ) (k : Fin K) : ℝ :=
  Δ k / (2 * betaRadius R s₀ k)
lemma betaNormShift_def {K : ℕ} (R : ℝ) (s₀ Δ : Fin K → ℝ) (k : Fin K) :
    betaNormShift R s₀ Δ k = Δ k / (2 * betaRadius R s₀ k) := by rfl

/-- First Beta shape parameter `α_{k,j}(Δ)` (`905BetaConstruction.tex:25`). -/
noncomputable def betaAlpha {K J : ℕ} (R : ℝ) (s₀ : Fin K → ℝ) (σ : Fin K → Fin J → ℝ)
    (Δ : Fin K → ℝ) (k : Fin K) (j : Fin J) : ℝ :=
  (1 - 4 * (betaNormShift R s₀ Δ k) ^ 2 - 4 * betaNormVar R s₀ σ k j) /
    (8 * betaNormVar R s₀ σ k j) * (1 + 2 * betaNormShift R s₀ Δ k)
lemma betaAlpha_def {K J : ℕ} (R : ℝ) (s₀ : Fin K → ℝ) (σ : Fin K → Fin J → ℝ)
    (Δ : Fin K → ℝ) (k : Fin K) (j : Fin J) : betaAlpha R s₀ σ Δ k j =
      (1 - 4 * (betaNormShift R s₀ Δ k) ^ 2 - 4 * betaNormVar R s₀ σ k j) /
        (8 * betaNormVar R s₀ σ k j) * (1 + 2 * betaNormShift R s₀ Δ k) := by rfl

/-- Second Beta shape parameter `β_{k,j}(Δ)` (`905BetaConstruction.tex:26`). -/
noncomputable def betaBeta {K J : ℕ} (R : ℝ) (s₀ : Fin K → ℝ) (σ : Fin K → Fin J → ℝ)
    (Δ : Fin K → ℝ) (k : Fin K) (j : Fin J) : ℝ :=
  (1 - 4 * (betaNormShift R s₀ Δ k) ^ 2 - 4 * betaNormVar R s₀ σ k j) /
    (8 * betaNormVar R s₀ σ k j) * (1 - 2 * betaNormShift R s₀ Δ k)
lemma betaBeta_def {K J : ℕ} (R : ℝ) (s₀ : Fin K → ℝ) (σ : Fin K → Fin J → ℝ)
    (Δ : Fin K → ℝ) (k : Fin K) (j : Fin J) : betaBeta R s₀ σ Δ k j =
      (1 - 4 * (betaNormShift R s₀ Δ k) ^ 2 - 4 * betaNormVar R s₀ σ k j) /
        (8 * betaNormVar R s₀ σ k j) * (1 - 2 * betaNormShift R s₀ Δ k) := by rfl

/-- Perturbed bounded score environment `ℙ_{s₀ + Δ, k, j}`. -/
noncomputable def betaPerturbEnv {K J : ℕ} (R : ℝ) (s₀ : Fin K → ℝ) (σ : Fin K → Fin J → ℝ)
    (Δ : Fin K → ℝ) (k : Fin K) (j : Fin J) : Measure ℝ :=
  (betaMeasure (betaAlpha R s₀ σ Δ k j) (betaBeta R s₀ σ Δ k j)).map
    (fun x ↦ (s₀ k - betaRadius R s₀ k) + (2 * betaRadius R s₀ k) * x)
lemma betaPerturbEnv_def {K J : ℕ} (R : ℝ) (s₀ : Fin K → ℝ) (σ : Fin K → Fin J → ℝ)
    (Δ : Fin K → ℝ) (k : Fin K) (j : Fin J) :
    betaPerturbEnv R s₀ σ Δ k j =
      (betaMeasure (betaAlpha R s₀ σ Δ k j) (betaBeta R s₀ σ Δ k j)).map
        (fun x ↦ (s₀ k - betaRadius R s₀ k) + (2 * betaRadius R s₀ k) * x) := by rfl
@[simp] lemma betaPerturbEnv_apply {K J : ℕ} (R : ℝ) (s₀ : Fin K → ℝ) (σ : Fin K → Fin J → ℝ)
    (Δ : Fin K → ℝ) (k : Fin K) (j : Fin J) :
    betaPerturbEnv R s₀ σ Δ k j =
      (betaMeasure (betaAlpha R s₀ σ Δ k j) (betaBeta R s₀ σ Δ k j)).map
        (fun x ↦ (s₀ k - betaRadius R s₀ k) + (2 * betaRadius R s₀ k) * x) := by rfl

/-- Coordinate locality: `betaPerturbEnv R s₀ σ Δ k j` depends on `Δ` only through `Δ k`. -/
lemma betaPerturbEnv_congr_coord {K J : ℕ} {R : ℝ} {s₀ : Fin K → ℝ} {σ : Fin K → Fin J → ℝ}
    {Δ₁ Δ₂ : Fin K → ℝ} {k : Fin K} (h : Δ₁ k = Δ₂ k) (j : Fin J) :
    betaPerturbEnv R s₀ σ Δ₁ k j = betaPerturbEnv R s₀ σ Δ₂ k j := by
  simp only [betaPerturbEnv_def, betaAlpha_def, betaBeta_def, betaNormShift_def, h]

/-- Universal constant `C_1 = 81 > 0` in Proposition C.1 `(ii)` for `|Δ k| ≤ R_k / 2`. -/
def betaKLConst1 : ℝ := 81
lemma betaKLConst1_def : betaKLConst1 = 81 := by rfl
lemma betaKLConst1_pos : 0 < betaKLConst1 := by norm_num [betaKLConst1]

/-- Universal constant `C_2 = 144 > 0` in Proposition C.1 `(iii)` for `|Δ k| ≤ R_k / 2`. -/
def betaKLConst2 : ℝ := 144
lemma betaKLConst2_def : betaKLConst2 = 144 := by rfl
lemma betaKLConst2_pos : 0 < betaKLConst2 := by norm_num [betaKLConst2]

section PrivateBetaHelpers
private noncomputable def alphaScalar (q d : ℝ) : ℝ :=
  (1 - 4 * d ^ 2 - 4 * q) / (8 * q) * (1 + 2 * d)
private noncomputable def betaScalar (q d : ℝ) : ℝ :=
  (1 - 4 * d ^ 2 - 4 * q) / (8 * q) * (1 - 2 * d)
private lemma betaScalar_eq_alphaScalar_neg (q d : ℝ) : betaScalar q d = alphaScalar q (-d) := by
  dsimp [alphaScalar, betaScalar]; ring

private lemma alphaScalar_ge_of_abs_le {q d r : ℝ} (hq0 : 0 < q) (hq : q ≤ 1 / 8)
    (hr : r ≤ 1 / 4) (hd : |d| ≤ r) :
    ((1 - 4 * r ^ 2 - 1 / 2) * (1 - 2 * r) / 8) / q ≤ alphaScalar q d := by
  have hdr := abs_le.mp hd
  have hd2 : d ^ 2 ≤ r ^ 2 := by nlinarith [abs_nonneg r]
  dsimp [alphaScalar]; rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < 8 * q)]
  have hprod : (1 - 4 * r ^ 2 - 1 / 2) * (1 - 2 * r) ≤ (1 - 4 * d ^ 2 - 4 * q) * (1 + 2 * d) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by nlinarith [abs_nonneg r])
  have hlhs : ((1 - 4 * r ^ 2 - 1 / 2) * (1 - 2 * r) / 8) / q * (8 * q) =
      (1 - 4 * r ^ 2 - 1 / 2) * (1 - 2 * r) := by field_simp [hq0.ne']
  linarith

private lemma alphaScalar_ge_half {q d : ℝ} (hq0 : 0 < q) (hq : q ≤ 1 / 8) (hd : |d| ≤ 1 / 4) :
    (1 / 64) / q ≤ alphaScalar q d :=
  (by norm_num : (1 / 64 : ℝ) = (1 - 4 * (1 / 4) ^ 2 - 1 / 2) * (1 - 2 * (1 / 4)) / 8) ▸
    alphaScalar_ge_of_abs_le hq0 hq le_rfl hd
private lemma betaScalar_ge_half {q d : ℝ} (hq0 : 0 < q) (hq : q ≤ 1 / 8) (hd : |d| ≤ 1 / 4) :
    (1 / 64) / q ≤ betaScalar q d :=
  betaScalar_eq_alphaScalar_neg q d ▸ alphaScalar_ge_half hq0 hq (by simpa using hd)
private lemma alphaScalar_ge_quarter {q d : ℝ} (hq0 : 0 < q) (hq : q ≤ 1 / 8) (hd : |d| ≤ 1 / 8) :
    (21 / 512) / q ≤ alphaScalar q d :=
  (by norm_num : (21 / 512 : ℝ) = (1 - 4 * (1 / 8) ^ 2 - 1 / 2) * (1 - 2 * (1 / 8)) / 8) ▸
    alphaScalar_ge_of_abs_le hq0 hq (by norm_num) hd
private lemma betaScalar_ge_quarter {q d : ℝ} (hq0 : 0 < q) (hq : q ≤ 1 / 8) (hd : |d| ≤ 1 / 8) :
    (21 / 512) / q ≤ betaScalar q d :=
  betaScalar_eq_alphaScalar_neg q d ▸ alphaScalar_ge_quarter hq0 hq (by simpa using hd)

private lemma alphaScalar_moments {q d : ℝ} (hq0 : 0 < q) (hq : q ≤ 1 / 8) (hd : |d| ≤ 1 / 4) :
    alphaScalar q d / (alphaScalar q d + betaScalar q d) = (1 + 2 * d) / 2 ∧
      alphaScalar q d * betaScalar q d /
        ((alphaScalar q d + betaScalar q d) ^ 2 * (alphaScalar q d + betaScalar q d + 1)) = q := by
  have hdr := abs_le.mp hd
  have hnum_pos : 0 < 1 - 4 * d ^ 2 - 4 * q := by nlinarith
  have hsum : alphaScalar q d + betaScalar q d = (1 - 4 * d ^ 2 - 4 * q) / (4 * q) := by
    dsimp [alphaScalar, betaScalar]; field_simp [hq0.ne']; ring
  have hsum_pos : 0 < alphaScalar q d + betaScalar q d := hsum ▸ by positivity
  refine ⟨by rw [hsum]; dsimp [alphaScalar]; field_simp [hq0.ne', hnum_pos.ne']; ring, ?_⟩
  rw [div_eq_iff (by positivity), hsum]; dsimp [alphaScalar, betaScalar]; field_simp [hq0.ne']; ring

private lemma sq_dist_scalar_zero_of_poly_le {q d B : ℝ} (hq0 : 0 < q)
    (hp1 : (1 - 2 * d - 4 * d ^ 2 - 4 * q) ^ 2 ≤ B)
    (hp2 : (1 + 2 * d - 4 * d ^ 2 - 4 * q) ^ 2 ≤ B) :
    (alphaScalar q d - alphaScalar q 0) ^ 2 + (betaScalar q d - betaScalar q 0) ^ 2 ≤
      (B / 8) * d ^ 2 / q ^ 2 := by
  have hd1 : alphaScalar q d - alphaScalar q 0 = (d / (4 * q)) * (1 - 2 * d - 4 * d ^ 2 - 4 * q) :=
    by dsimp [alphaScalar]; field_simp [hq0.ne']; ring
  have hd2 : betaScalar q d - betaScalar q 0 = -(d / (4 * q)) * (1 + 2 * d - 4 * d ^ 2 - 4 * q) :=
    by dsimp [betaScalar]; field_simp [hq0.ne']; ring
  rw [hd1, hd2, mul_pow, mul_pow, neg_sq, div_pow]
  have hnn : 0 ≤ d ^ 2 / (4 * q) ^ 2 := by positivity
  exact (by nlinarith : d ^ 2 / (4 * q) ^ 2 * (1 - 2 * d - 4 * d ^ 2 - 4 * q) ^ 2 +
    d ^ 2 / (4 * q) ^ 2 * (1 + 2 * d - 4 * d ^ 2 - 4 * q) ^ 2 ≤
    d ^ 2 / (4 * q) ^ 2 * (2 * B)).trans_eq (by field_simp [hq0.ne']; ring)

private lemma sq_dist_scalar_neg_le {q d : ℝ} (hq0 : 0 < q) (hq : q ≤ 1 / 8) (hd : |d| ≤ 1 / 4) :
    (alphaScalar q d - alphaScalar q (-d)) ^ 2 + (betaScalar q d - betaScalar q (-d)) ^ 2 ≤
      (1 / 2) * d ^ 2 / q ^ 2 := by
  have hdr := abs_le.mp hd
  have hd2 : d ^ 2 ≤ 1 / 16 := by nlinarith
  have hd1 : alphaScalar q d - alphaScalar q (-d) = (d / (2 * q)) * (1 - 4 * d ^ 2 - 4 * q) := by
    dsimp [alphaScalar]; field_simp [hq0.ne']; ring
  have hd2' : betaScalar q d - betaScalar q (-d) = -(d / (2 * q)) * (1 - 4 * d ^ 2 - 4 * q) := by
    dsimp [betaScalar]; field_simp [hq0.ne']; ring
  have hp : (1 - 4 * d ^ 2 - 4 * q) ^ 2 ≤ 1 := by nlinarith [sq_nonneg d]
  rw [hd1, hd2', mul_pow, mul_pow, neg_sq, div_pow]
  have hnn : 0 ≤ d ^ 2 / (2 * q) ^ 2 := by positivity
  exact (by nlinarith : d ^ 2 / (2 * q) ^ 2 * (1 - 4 * d ^ 2 - 4 * q) ^ 2 +
    d ^ 2 / (2 * q) ^ 2 * (1 - 4 * d ^ 2 - 4 * q) ^ 2 ≤ d ^ 2 / (2 * q) ^ 2 * 2).trans_eq
    (by field_simp [hq0.ne'])

private lemma kl_scalar_le {q d₁ d₂ a b cmin M d : ℝ} (hab : a < b) (hq0 : 0 < q) (hq : q ≤ 1 / 8)
    (hcmin : 0 < cmin) (hM : 0 ≤ M) (hα₁ : cmin / q ≤ alphaScalar q d₁)
    (hβ₁ : cmin / q ≤ betaScalar q d₁) (hα₂ : cmin / q ≤ alphaScalar q d₂)
    (hβ₂ : cmin / q ≤ betaScalar q d₂)
    (hdist : (alphaScalar q d₁ - alphaScalar q d₂) ^ 2 +
      (betaScalar q d₁ - betaScalar q d₂) ^ 2 ≤ M * d ^ 2 / q ^ 2) :
    (klDiv ((betaMeasure (alphaScalar q d₁) (betaScalar q d₁)).map (fun x ↦ a + (b - a) * x))
        ((betaMeasure (alphaScalar q d₂) (betaScalar q d₂)).map
          (fun x ↦ a + (b - a) * x))).toReal ≤
      ((1 / 2) * M * (1 / cmin + 1 / (8 * cmin ^ 2))) * (d ^ 2 / q) := by
  have htrig : 1 / (cmin / q) + 1 / (cmin / q) ^ 2 ≤ (1 / cmin + 1 / (8 * cmin ^ 2)) * q := by
    rw [show 1 / (cmin / q) + 1 / (cmin / q) ^ 2 = (1 / cmin + q / cmin ^ 2) * q by
      field_simp [hq0.ne', hcmin.ne']]
    refine mul_le_mul_of_nonneg_right ?_ hq0.le
    have hq_div : q / cmin ^ 2 ≤ 1 / (8 * cmin ^ 2) := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hcmin) (by positivity)]; nlinarith [sq_pos_of_pos hcmin]
    linarith
  have hrhs : (1 / 2) * (M * d ^ 2 / q ^ 2) * ((1 / cmin + 1 / (8 * cmin ^ 2)) * q) =
      ((1 / 2) * M * (1 / cmin + 1 / (8 * cmin ^ 2))) * (d ^ 2 / q) := by
    field_simp [hq0.ne', hcmin.ne']
  exact (toReal_klDiv_map_affine_betaMeasure_le_mul_one_div_add_sq (div_pos hcmin hq0)
    hα₁ hβ₁ hα₂ hβ₂ hab).trans ((mul_le_mul (mul_le_mul_of_nonneg_left hdist (by norm_num))
      htrig (by positivity) (by positivity)).trans_eq hrhs)

private lemma max_kl_scalar_le {q d₁ d₂ a b cmin M d : ℝ} (hab : a < b) (hq0 : 0 < q)
    (hq : q ≤ 1 / 8) (hcmin : 0 < cmin) (hM : 0 ≤ M) (hα₁ : cmin / q ≤ alphaScalar q d₁)
    (hβ₁ : cmin / q ≤ betaScalar q d₁) (hα₂ : cmin / q ≤ alphaScalar q d₂)
    (hβ₂ : cmin / q ≤ betaScalar q d₂)
    (hdist : (alphaScalar q d₁ - alphaScalar q d₂) ^ 2 +
      (betaScalar q d₁ - betaScalar q d₂) ^ 2 ≤ M * d ^ 2 / q ^ 2) :
    max (klDiv ((betaMeasure (alphaScalar q d₁) (betaScalar q d₁)).map (fun x ↦ a + (b - a) * x))
          ((betaMeasure (alphaScalar q d₂) (betaScalar q d₂)).map
            (fun x ↦ a + (b - a) * x))).toReal
        (klDiv ((betaMeasure (alphaScalar q d₂) (betaScalar q d₂)).map (fun x ↦ a + (b - a) * x))
          ((betaMeasure (alphaScalar q d₁) (betaScalar q d₁)).map
            (fun x ↦ a + (b - a) * x))).toReal ≤
      ((1 / 2) * M * (1 / cmin + 1 / (8 * cmin ^ 2))) * (d ^ 2 / q) :=
  max_le (kl_scalar_le hab hq0 hq hcmin hM hα₁ hβ₁ hα₂ hβ₂ hdist)
    (kl_scalar_le hab hq0 hq hcmin hM hα₂ hβ₂ hα₁ hβ₁
      (by rwa [sub_sq_comm, sub_sq_comm (betaScalar q d₂)]))

variable {K J : ℕ} {R : ℝ} {s₀ : Fin K → ℝ} {σ : Fin K → Fin J → ℝ}
private lemma betaAlpha_eq (Δ : Fin K → ℝ) (k : Fin K) (j : Fin J) :
    betaAlpha R s₀ σ Δ k j = alphaScalar (betaNormVar R s₀ σ k j) (betaNormShift R s₀ Δ k) := rfl
private lemma betaBeta_eq (Δ : Fin K → ℝ) (k : Fin K) (j : Fin J) :
    betaBeta R s₀ σ Δ k j = betaScalar (betaNormVar R s₀ σ k j) (betaNormShift R s₀ Δ k) := rfl
private lemma sub_betaRadius_nonneg (k : Fin K) : 0 ≤ s₀ k - betaRadius R s₀ k := by
  rw [betaRadius_def]; linarith [min_le_left (s₀ k) (R - s₀ k)]
private lemma add_betaRadius_le (k : Fin K) : s₀ k + betaRadius R s₀ k ≤ R := by
  rw [betaRadius_def]; linarith [min_le_right (s₀ k) (R - s₀ k)]

private lemma normVar_pos_and_le {k : Fin K} {j : Fin J} (hs₀ : s₀ k ∈ Ioo 0 R)
    (hσ_pos : 0 < σ k j) (hσ_le : (σ k j) ^ 2 ≤ (betaRadius R s₀ k) ^ 2 / 2) :
    0 < betaNormVar R s₀ σ k j ∧ betaNormVar R s₀ σ k j ≤ 1 / 8 := by
  have hr : 0 < betaRadius R s₀ k := betaRadius_pos_iff.mpr hs₀
  rw [betaNormVar_def]
  exact ⟨by positivity, (div_le_iff₀ (by positivity : 0 < 4 * (betaRadius R s₀ k) ^ 2)).mpr
    (by linarith)⟩

private lemma abs_normShift_le_of_div {Δ : Fin K → ℝ} {k : Fin K} {m : ℝ} (hm : 0 < m)
    (hs₀ : s₀ k ∈ Ioo 0 R) (hΔ : |Δ k| ≤ betaRadius R s₀ k / m) :
    |betaNormShift R s₀ Δ k| ≤ 1 / (2 * m) := by
  have hr : 0 < betaRadius R s₀ k := betaRadius_pos_iff.mpr hs₀
  rw [betaNormShift_def, abs_div, abs_of_pos (by positivity : 0 < 2 * betaRadius R s₀ k),
    div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 := (le_div_iff₀ hm).mp hΔ; nlinarith

private lemma d_sq_div_q_eq {Δ : Fin K → ℝ} {k : Fin K} {j : Fin J} (hs₀ : s₀ k ∈ Ioo 0 R)
    (hσ_pos : 0 < σ k j) :
    (betaNormShift R s₀ Δ k) ^ 2 / betaNormVar R s₀ σ k j = (Δ k) ^ 2 / (σ k j) ^ 2 := by
  have hr : 0 < betaRadius R s₀ k := betaRadius_pos_iff.mpr hs₀
  rw [betaNormShift_def, betaNormVar_def]; field_simp [hr.ne', hσ_pos.ne']; ring
end PrivateBetaHelpers

section BetaCoordProps
variable {K J : ℕ} {R : ℝ} {s₀ : Fin K → ℝ} {σ : Fin K → Fin J → ℝ} {Δ : Fin K → ℝ}
  {k : Fin K} {j : Fin J}

/-- Strict positivity of `betaAlpha R s₀ σ Δ k j` whenever `|Δ k| ≤ betaRadius R s₀ k / 2`. -/
theorem betaAlpha_pos (hs₀ : s₀ k ∈ Ioo 0 R) (hσ_pos : 0 < σ k j)
    (hσ_le : (σ k j) ^ 2 ≤ (betaRadius R s₀ k) ^ 2 / 2) (hΔ : |Δ k| ≤ betaRadius R s₀ k / 2) :
    0 < betaAlpha R s₀ σ Δ k j := by
  obtain ⟨hq0, hq⟩ := normVar_pos_and_le hs₀ hσ_pos hσ_le
  exact lt_of_lt_of_le (by positivity) (alphaScalar_ge_half hq0 hq
    ((by norm_num : (1 : ℝ) / (2 * 2) = 1 / 4) ▸ abs_normShift_le_of_div (by norm_num) hs₀ hΔ))

/-- Strict positivity of `betaBeta R s₀ σ Δ k j` whenever `|Δ k| ≤ betaRadius R s₀ k / 2`. -/
theorem betaBeta_pos (hs₀ : s₀ k ∈ Ioo 0 R) (hσ_pos : 0 < σ k j)
    (hσ_le : (σ k j) ^ 2 ≤ (betaRadius R s₀ k) ^ 2 / 2) (hΔ : |Δ k| ≤ betaRadius R s₀ k / 2) :
    0 < betaBeta R s₀ σ Δ k j := by
  obtain ⟨hq0, hq⟩ := normVar_pos_and_le hs₀ hσ_pos hσ_le
  exact lt_of_lt_of_le (by positivity) (betaScalar_ge_half hq0 hq
    ((by norm_num : (1 : ℝ) / (2 * 2) = 1 / 4) ▸ abs_normShift_le_of_div (by norm_num) hs₀ hΔ))

/-- `betaPerturbEnv R s₀ σ Δ k j` is a probability measure for `|Δ k| ≤ betaRadius R s₀ k / 2`. -/
theorem isProbabilityMeasure_betaPerturbEnv (hs₀ : s₀ k ∈ Ioo 0 R) (hσ_pos : 0 < σ k j)
    (hσ_le : (σ k j) ^ 2 ≤ (betaRadius R s₀ k) ^ 2 / 2) (hΔ : |Δ k| ≤ betaRadius R s₀ k / 2) :
    IsProbabilityMeasure (betaPerturbEnv R s₀ σ Δ k j) := by
  have hprob : IsProbabilityMeasure
      (betaMeasure (betaAlpha R s₀ σ Δ k j) (betaBeta R s₀ σ Δ k j)) :=
    isProbabilityMeasureBeta (betaAlpha_pos hs₀ hσ_pos hσ_le hΔ) (betaBeta_pos hs₀ hσ_pos hσ_le hΔ)
  rw [betaPerturbEnv_def]
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr hprob

/-- Topological support of `betaPerturbEnv R s₀ σ Δ k j` lies inside `[0, R]`. -/
theorem support_betaPerturbEnv_subset_Icc (hs₀ : s₀ k ∈ Ioo 0 R) (hσ_pos : 0 < σ k j)
    (hσ_le : (σ k j) ^ 2 ≤ (betaRadius R s₀ k) ^ 2 / 2) (hΔ : |Δ k| ≤ betaRadius R s₀ k / 2) :
    (betaPerturbEnv R s₀ σ Δ k j).support ⊆ Icc 0 R := by
  have hr : 0 < betaRadius R s₀ k := betaRadius_pos_iff.mpr hs₀
  rw [betaPerturbEnv_def, support_map_affine,
    support_betaMeasure (betaAlpha_pos hs₀ hσ_pos hσ_le hΔ) (betaBeta_pos hs₀ hσ_pos hσ_le hΔ)]
  rintro _ ⟨x, hx, rfl⟩
  dsimp only
  have hlo : 0 ≤ s₀ k - betaRadius R s₀ k := sub_betaRadius_nonneg k
  have hhi : s₀ k + betaRadius R s₀ k ≤ R := add_betaRadius_le k
  exact ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩

/-- `betaPerturbEnv R s₀ σ Δ k j` is supported almost surely in `[0, R]`. -/
theorem ae_mem_Icc_betaPerturbEnv (hs₀ : s₀ k ∈ Ioo 0 R) :
    ∀ᵐ x ∂(betaPerturbEnv R s₀ σ Δ k j), x ∈ Icc 0 R := by
  have hr : 0 < betaRadius R s₀ k := betaRadius_pos_iff.mpr hs₀
  rw [betaPerturbEnv_def, ae_map_iff (p := (· ∈ Icc 0 R)) (by fun_prop) measurableSet_Icc]
  filter_upwards [ae_mem_Icc_betaMeasure (betaAlpha R s₀ σ Δ k j) (betaBeta R s₀ σ Δ k j)]
    with x hx
  have hlo : 0 ≤ s₀ k - betaRadius R s₀ k := sub_betaRadius_nonneg k
  have hhi : s₀ k + betaRadius R s₀ k ≤ R := add_betaRadius_le k
  exact ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩

/-- Exact mean `∫ x, x ∂(betaPerturbEnv R s₀ σ Δ k j) = s₀ k + Δ k`. -/
theorem integral_id_betaPerturbEnv (hs₀ : s₀ k ∈ Ioo 0 R) (hσ_pos : 0 < σ k j)
    (hσ_le : (σ k j) ^ 2 ≤ (betaRadius R s₀ k) ^ 2 / 2) (hΔ : |Δ k| ≤ betaRadius R s₀ k / 2) :
    ∫ x, x ∂(betaPerturbEnv R s₀ σ Δ k j) = s₀ k + Δ k := by
  have hr : 0 < betaRadius R s₀ k := betaRadius_pos_iff.mpr hs₀
  have hα := betaAlpha_pos hs₀ hσ_pos hσ_le hΔ
  have hβ := betaBeta_pos hs₀ hσ_pos hσ_le hΔ
  have _ : IsProbabilityMeasure
      (betaMeasure (betaAlpha R s₀ σ Δ k j) (betaBeta R s₀ σ Δ k j)) :=
    isProbabilityMeasureBeta hα hβ
  have hint : Integrable id (betaMeasure (betaAlpha R s₀ σ Δ k j) (betaBeta R s₀ σ Δ k j)) := by
    rw [Function.id_def]
    simpa only [pow_one] using integrable_pow_betaMeasure hα hβ 1
  obtain ⟨hq0, hq⟩ := normVar_pos_and_le hs₀ hσ_pos hσ_le
  have hd : |betaNormShift R s₀ Δ k| ≤ 1 / 4 :=
    (by norm_num : (1 : ℝ) / (2 * 2) = 1 / 4) ▸ abs_normShift_le_of_div (by norm_num) hs₀ hΔ
  rw [betaPerturbEnv_def, integral_id_map_affine hint, integral_id_betaMeasure hα hβ,
    betaAlpha_eq, betaBeta_eq, (alphaScalar_moments hq0 hq hd).1, betaNormShift_def]
  field_simp [hr.ne']; ring

/-- Exact variance `variance id (betaPerturbEnv R s₀ σ Δ k j) = (σ k j) ^ 2`. -/
theorem variance_id_betaPerturbEnv (hs₀ : s₀ k ∈ Ioo 0 R) (hσ_pos : 0 < σ k j)
    (hσ_le : (σ k j) ^ 2 ≤ (betaRadius R s₀ k) ^ 2 / 2) (hΔ : |Δ k| ≤ betaRadius R s₀ k / 2) :
    variance id (betaPerturbEnv R s₀ σ Δ k j) = (σ k j) ^ 2 := by
  have hr : 0 < betaRadius R s₀ k := betaRadius_pos_iff.mpr hs₀
  have hα := betaAlpha_pos hs₀ hσ_pos hσ_le hΔ
  have hβ := betaBeta_pos hs₀ hσ_pos hσ_le hΔ
  have _ : IsProbabilityMeasure
      (betaMeasure (betaAlpha R s₀ σ Δ k j) (betaBeta R s₀ σ Δ k j)) :=
    isProbabilityMeasureBeta hα hβ
  obtain ⟨hq0, hq⟩ := normVar_pos_and_le hs₀ hσ_pos hσ_le
  have hd : |betaNormShift R s₀ Δ k| ≤ 1 / 4 :=
    (by norm_num : (1 : ℝ) / (2 * 2) = 1 / 4) ▸ abs_normShift_le_of_div (by norm_num) hs₀ hΔ
  rw [betaPerturbEnv_def, variance_id_map_affine, variance_id_betaMeasure hα hβ,
    betaAlpha_eq, betaBeta_eq, (alphaScalar_moments hq0 hq hd).2, betaNormVar_def]
  field_simp [hr.ne']; ring

/-- Finiteness of `klDiv (betaPerturbEnv R s₀ σ Δ₁ k j) (betaPerturbEnv R s₀ σ Δ₂ k j)`. -/
theorem klDiv_betaPerturbEnv_ne_top {Δ₁ Δ₂ : Fin K → ℝ} (hs₀ : s₀ k ∈ Ioo 0 R)
    (hσ_pos : 0 < σ k j) (hσ_le : (σ k j) ^ 2 ≤ (betaRadius R s₀ k) ^ 2 / 2)
    (hΔ₁ : |Δ₁ k| ≤ betaRadius R s₀ k / 2) (hΔ₂ : |Δ₂ k| ≤ betaRadius R s₀ k / 2) :
    klDiv (betaPerturbEnv R s₀ σ Δ₁ k j) (betaPerturbEnv R s₀ σ Δ₂ k j) ≠ ⊤ := by
  have hr : 0 < betaRadius R s₀ k := betaRadius_pos_iff.mpr hs₀
  have hwidth : 2 * betaRadius R s₀ k =
      (s₀ k + betaRadius R s₀ k) - (s₀ k - betaRadius R s₀ k) := by ring
  rw [betaPerturbEnv_def, betaPerturbEnv_def, hwidth]
  exact klDiv_map_affine_betaMeasure_ne_top
    (betaAlpha_pos hs₀ hσ_pos hσ_le hΔ₁) (betaBeta_pos hs₀ hσ_pos hσ_le hΔ₁)
    (betaAlpha_pos hs₀ hσ_pos hσ_le hΔ₂) (betaBeta_pos hs₀ hσ_pos hσ_le hΔ₂) (by linarith)

/-- Finiteness of `klDiv (betaPerturbEnv R s₀ σ 0 k j) (betaPerturbEnv R s₀ σ Δ k j)`. -/
theorem klDiv_betaPerturbEnv_zero_left_ne_top (hs₀ : s₀ k ∈ Ioo 0 R) (hσ_pos : 0 < σ k j)
    (hσ_le : (σ k j) ^ 2 ≤ (betaRadius R s₀ k) ^ 2 / 2) (hΔ : |Δ k| ≤ betaRadius R s₀ k / 2) :
    klDiv (betaPerturbEnv R s₀ σ 0 k j) (betaPerturbEnv R s₀ σ Δ k j) ≠ ⊤ := by
  have hr : 0 < betaRadius R s₀ k := betaRadius_pos_iff.mpr hs₀
  exact klDiv_betaPerturbEnv_ne_top hs₀ hσ_pos hσ_le
    (by simp only [Pi.zero_apply, abs_zero]; positivity) hΔ

/-- Finiteness of `klDiv (betaPerturbEnv R s₀ σ Δ k j) (betaPerturbEnv R s₀ σ 0 k j)`. -/
theorem klDiv_betaPerturbEnv_zero_right_ne_top (hs₀ : s₀ k ∈ Ioo 0 R) (hσ_pos : 0 < σ k j)
    (hσ_le : (σ k j) ^ 2 ≤ (betaRadius R s₀ k) ^ 2 / 2) (hΔ : |Δ k| ≤ betaRadius R s₀ k / 2) :
    klDiv (betaPerturbEnv R s₀ σ Δ k j) (betaPerturbEnv R s₀ σ 0 k j) ≠ ⊤ := by
  have hr : 0 < betaRadius R s₀ k := betaRadius_pos_iff.mpr hs₀
  exact klDiv_betaPerturbEnv_ne_top hs₀ hσ_pos hσ_le hΔ
    (by simp only [Pi.zero_apply, abs_zero]; positivity)

/-- Finiteness of `klDiv (betaPerturbEnv R s₀ σ Δ k j) (betaPerturbEnv R s₀ σ (-Δ) k j)`. -/
theorem klDiv_betaPerturbEnv_neg_right_ne_top (hs₀ : s₀ k ∈ Ioo 0 R) (hσ_pos : 0 < σ k j)
    (hσ_le : (σ k j) ^ 2 ≤ (betaRadius R s₀ k) ^ 2 / 2) (hΔ : |Δ k| ≤ betaRadius R s₀ k / 2) :
    klDiv (betaPerturbEnv R s₀ σ Δ k j) (betaPerturbEnv R s₀ σ (-Δ) k j) ≠ ⊤ :=
  klDiv_betaPerturbEnv_ne_top hs₀ hσ_pos hσ_le hΔ (by simpa using hΔ)

/-- Finiteness of `klDiv (betaPerturbEnv R s₀ σ (-Δ) k j) (betaPerturbEnv R s₀ σ Δ k j)`. -/
theorem klDiv_betaPerturbEnv_neg_left_ne_top (hs₀ : s₀ k ∈ Ioo 0 R) (hσ_pos : 0 < σ k j)
    (hσ_le : (σ k j) ^ 2 ≤ (betaRadius R s₀ k) ^ 2 / 2) (hΔ : |Δ k| ≤ betaRadius R s₀ k / 2) :
    klDiv (betaPerturbEnv R s₀ σ (-Δ) k j) (betaPerturbEnv R s₀ σ Δ k j) ≠ ⊤ :=
  klDiv_betaPerturbEnv_ne_top hs₀ hσ_pos hσ_le (by simpa using hΔ) hΔ

private lemma max_kl_zero_of_bounds {cmin B : ℝ} (hcmin : 0 < cmin) (hB : 0 ≤ B)
    (hs₀ : s₀ k ∈ Ioo 0 R) (hσ_pos : 0 < σ k j)
    (hσ_le : (σ k j) ^ 2 ≤ (betaRadius R s₀ k) ^ 2 / 2)
    (hα0 : ∀ {q}, 0 < q → q ≤ 1 / 8 → cmin / q ≤ alphaScalar q 0 ∧ cmin / q ≤ betaScalar q 0)
    (hαd : ∀ {q}, 0 < q → q ≤ 1 / 8 →
      cmin / q ≤ alphaScalar q (betaNormShift R s₀ Δ k) ∧
        cmin / q ≤ betaScalar q (betaNormShift R s₀ Δ k))
    (hp : ∀ {q}, 0 < q → q ≤ 1 / 8 →
      (1 - 2 * betaNormShift R s₀ Δ k - 4 * (betaNormShift R s₀ Δ k) ^ 2 - 4 * q) ^ 2 ≤ B ∧
        (1 + 2 * betaNormShift R s₀ Δ k - 4 * (betaNormShift R s₀ Δ k) ^ 2 - 4 * q) ^ 2 ≤ B) :
    max (klDiv (betaPerturbEnv R s₀ σ 0 k j) (betaPerturbEnv R s₀ σ Δ k j)).toReal
        (klDiv (betaPerturbEnv R s₀ σ Δ k j) (betaPerturbEnv R s₀ σ 0 k j)).toReal ≤
      ((1 / 2) * (B / 8) * (1 / cmin + 1 / (8 * cmin ^ 2))) * ((Δ k) ^ 2 / (σ k j) ^ 2) := by
  have hr : 0 < betaRadius R s₀ k := betaRadius_pos_iff.mpr hs₀
  obtain ⟨hq0, hq⟩ := normVar_pos_and_le hs₀ hσ_pos hσ_le
  have hs0 : betaNormShift R s₀ 0 k = 0 := by rw [betaNormShift_def, Pi.zero_apply, zero_div]
  have hwidth : (s₀ k + betaRadius R s₀ k) - (s₀ k - betaRadius R s₀ k) =
      2 * betaRadius R s₀ k := by ring
  have hle := max_kl_scalar_le (a := s₀ k - betaRadius R s₀ k) (b := s₀ k + betaRadius R s₀ k)
    (cmin := cmin) (M := B / 8) (d := betaNormShift R s₀ Δ k) (by linarith) hq0 hq hcmin
    (by positivity) (hs0.symm ▸ (hα0 hq0 hq).1) (hs0.symm ▸ (hα0 hq0 hq).2)
    (hαd hq0 hq).1 (hαd hq0 hq).2
    (by rw [hs0, sub_sq_comm, sub_sq_comm (betaScalar _ 0)]
        exact sq_dist_scalar_zero_of_poly_le hq0 (hp hq0 hq).1 (hp hq0 hq).2)
  rw [hwidth] at hle
  exact d_sq_div_q_eq hs₀ hσ_pos ▸ hle

/-- Symmetric `max` form of Proposition C.1 `(ii)` for `|Δ k| ≤ R_k / 2`. -/
theorem max_toReal_klDiv_betaPerturbEnv_zero_le (hs₀ : s₀ k ∈ Ioo 0 R) (hσ_pos : 0 < σ k j)
    (hσ_le : (σ k j) ^ 2 ≤ (betaRadius R s₀ k) ^ 2 / 2) (hΔ : |Δ k| ≤ betaRadius R s₀ k / 2) :
    max (klDiv (betaPerturbEnv R s₀ σ 0 k j) (betaPerturbEnv R s₀ σ Δ k j)).toReal
        (klDiv (betaPerturbEnv R s₀ σ Δ k j) (betaPerturbEnv R s₀ σ 0 k j)).toReal ≤
      betaKLConst1 * (Δ k) ^ 2 / (σ k j) ^ 2 := by
  have hd : |betaNormShift R s₀ Δ k| ≤ 1 / 4 :=
    (by norm_num : (1 : ℝ) / (2 * 2) = 1 / 4) ▸ abs_normShift_le_of_div (by norm_num) hs₀ hΔ
  have hdr := abs_le.mp hd
  have hd2 : (betaNormShift R s₀ Δ k) ^ 2 ≤ 1 / 16 := by nlinarith
  exact (max_kl_zero_of_bounds (cmin := 1 / 64) (B := 9 / 4) (by norm_num) (by norm_num)
    hs₀ hσ_pos hσ_le
    (fun hq0 hq ↦ ⟨alphaScalar_ge_half hq0 hq (by norm_num),
      betaScalar_ge_half hq0 hq (by norm_num)⟩)
    (fun hq0 hq ↦ ⟨alphaScalar_ge_half hq0 hq hd, betaScalar_ge_half hq0 hq hd⟩)
    (fun _ _ ↦ ⟨by nlinarith [sq_nonneg (betaNormShift R s₀ Δ k)],
      by nlinarith [sq_nonneg (betaNormShift R s₀ Δ k)]⟩)).trans_eq (by rw [betaKLConst1_def]; ring)

/-- **Proposition C.1 `(ii)` (forward KL, `|Δ k| ≤ R_k / 2`)**. -/
theorem toReal_klDiv_betaPerturbEnv_zero_left_le (hs₀ : s₀ k ∈ Ioo 0 R) (hσ_pos : 0 < σ k j)
    (hσ_le : (σ k j) ^ 2 ≤ (betaRadius R s₀ k) ^ 2 / 2) (hΔ : |Δ k| ≤ betaRadius R s₀ k / 2) :
    (klDiv (betaPerturbEnv R s₀ σ 0 k j) (betaPerturbEnv R s₀ σ Δ k j)).toReal ≤
      betaKLConst1 * (Δ k) ^ 2 / (σ k j) ^ 2 :=
  (le_max_left _ _).trans (max_toReal_klDiv_betaPerturbEnv_zero_le hs₀ hσ_pos hσ_le hΔ)

/-- **Proposition C.1 `(ii)` (reverse KL, `|Δ k| ≤ R_k / 2`)**. -/
theorem toReal_klDiv_betaPerturbEnv_zero_right_le (hs₀ : s₀ k ∈ Ioo 0 R) (hσ_pos : 0 < σ k j)
    (hσ_le : (σ k j) ^ 2 ≤ (betaRadius R s₀ k) ^ 2 / 2) (hΔ : |Δ k| ≤ betaRadius R s₀ k / 2) :
    (klDiv (betaPerturbEnv R s₀ σ Δ k j) (betaPerturbEnv R s₀ σ 0 k j)).toReal ≤
      betaKLConst1 * (Δ k) ^ 2 / (σ k j) ^ 2 :=
  (le_max_right _ _).trans (max_toReal_klDiv_betaPerturbEnv_zero_le hs₀ hσ_pos hσ_le hΔ)

/-- Sharp `71485 / 3528` bound (`905BetaConstruction.tex:139`) for `|Δ k| ≤ R_k / 4`. -/
theorem max_toReal_klDiv_betaPerturbEnv_zero_le_quarter (hs₀ : s₀ k ∈ Ioo 0 R)
    (hσ_pos : 0 < σ k j) (hσ_le : (σ k j) ^ 2 ≤ (betaRadius R s₀ k) ^ 2 / 2)
    (hΔ : |Δ k| ≤ betaRadius R s₀ k / 4) :
    max (klDiv (betaPerturbEnv R s₀ σ 0 k j) (betaPerturbEnv R s₀ σ Δ k j)).toReal
        (klDiv (betaPerturbEnv R s₀ σ Δ k j) (betaPerturbEnv R s₀ σ 0 k j)).toReal ≤
      (71485 / 3528) * (Δ k) ^ 2 / (σ k j) ^ 2 := by
  have hd : |betaNormShift R s₀ Δ k| ≤ 1 / 8 :=
    (by norm_num : (1 : ℝ) / (2 * 4) = 1 / 8) ▸ abs_normShift_le_of_div (by norm_num) hs₀ hΔ
  have hdr := abs_le.mp hd
  have hd2 : (betaNormShift R s₀ Δ k) ^ 2 ≤ 1 / 64 := by nlinarith
  exact (max_kl_zero_of_bounds (cmin := 21 / 512) (B := (29 / 16) ^ 2) (by norm_num) (by norm_num)
    hs₀ hσ_pos hσ_le
    (fun hq0 hq ↦ ⟨alphaScalar_ge_quarter hq0 hq (by norm_num),
      betaScalar_ge_quarter hq0 hq (by norm_num)⟩)
    (fun hq0 hq ↦ ⟨alphaScalar_ge_quarter hq0 hq hd, betaScalar_ge_quarter hq0 hq hd⟩)
    (fun _ _ ↦ ⟨by nlinarith [sq_nonneg (betaNormShift R s₀ Δ k)],
      by nlinarith [sq_nonneg (betaNormShift R s₀ Δ k)]⟩)).trans_eq (by ring)

/-- Symmetric `max` form of Proposition C.1 `(iii)` for `|Δ k| ≤ R_k / 2`. -/
theorem max_toReal_klDiv_betaPerturbEnv_neg_le (hs₀ : s₀ k ∈ Ioo 0 R) (hσ_pos : 0 < σ k j)
    (hσ_le : (σ k j) ^ 2 ≤ (betaRadius R s₀ k) ^ 2 / 2) (hΔ : |Δ k| ≤ betaRadius R s₀ k / 2) :
    max (klDiv (betaPerturbEnv R s₀ σ Δ k j) (betaPerturbEnv R s₀ σ (-Δ) k j)).toReal
        (klDiv (betaPerturbEnv R s₀ σ (-Δ) k j) (betaPerturbEnv R s₀ σ Δ k j)).toReal ≤
      betaKLConst2 * (Δ k) ^ 2 / (σ k j) ^ 2 := by
  have hr : 0 < betaRadius R s₀ k := betaRadius_pos_iff.mpr hs₀
  obtain ⟨hq0, hq⟩ := normVar_pos_and_le hs₀ hσ_pos hσ_le
  have hd : |betaNormShift R s₀ Δ k| ≤ 1 / 4 :=
    (by norm_num : (1 : ℝ) / (2 * 2) = 1 / 4) ▸ abs_normShift_le_of_div (by norm_num) hs₀ hΔ
  have hsn : betaNormShift R s₀ (-Δ) k = -betaNormShift R s₀ Δ k := by
    simp only [betaNormShift_def, Pi.neg_apply, neg_div]
  have hdn : |betaNormShift R s₀ (-Δ) k| ≤ 1 / 4 := by rw [hsn, abs_neg]; exact hd
  have hwidth : (s₀ k + betaRadius R s₀ k) - (s₀ k - betaRadius R s₀ k) =
      2 * betaRadius R s₀ k := by ring
  have hle := max_kl_scalar_le (a := s₀ k - betaRadius R s₀ k) (b := s₀ k + betaRadius R s₀ k)
    (cmin := 1 / 64) (M := 1 / 2) (d := betaNormShift R s₀ Δ k) (by linarith) hq0 hq
    (by norm_num) (by norm_num) (alphaScalar_ge_half hq0 hq hd) (betaScalar_ge_half hq0 hq hd)
    (alphaScalar_ge_half hq0 hq hdn) (betaScalar_ge_half hq0 hq hdn)
    (by rw [hsn]; exact sq_dist_scalar_neg_le hq0 hq hd)
  rw [hwidth] at hle
  exact (d_sq_div_q_eq hs₀ hσ_pos ▸ hle).trans_eq (by rw [betaKLConst2_def]; ring)

/-- **Proposition C.1 `(iii)` (`Δ` vs `-Δ`, `|Δ k| ≤ R_k / 2`)**. -/
theorem toReal_klDiv_betaPerturbEnv_neg_right_le (hs₀ : s₀ k ∈ Ioo 0 R) (hσ_pos : 0 < σ k j)
    (hσ_le : (σ k j) ^ 2 ≤ (betaRadius R s₀ k) ^ 2 / 2) (hΔ : |Δ k| ≤ betaRadius R s₀ k / 2) :
    (klDiv (betaPerturbEnv R s₀ σ Δ k j) (betaPerturbEnv R s₀ σ (-Δ) k j)).toReal ≤
      betaKLConst2 * (Δ k) ^ 2 / (σ k j) ^ 2 :=
  (le_max_left _ _).trans (max_toReal_klDiv_betaPerturbEnv_neg_le hs₀ hσ_pos hσ_le hΔ)

/-- **Proposition C.1 `(iii)` (`-Δ` vs `Δ`, `|Δ k| ≤ R_k / 2`)**. -/
theorem toReal_klDiv_betaPerturbEnv_neg_left_le (hs₀ : s₀ k ∈ Ioo 0 R) (hσ_pos : 0 < σ k j)
    (hσ_le : (σ k j) ^ 2 ≤ (betaRadius R s₀ k) ^ 2 / 2) (hΔ : |Δ k| ≤ betaRadius R s₀ k / 2) :
    (klDiv (betaPerturbEnv R s₀ σ (-Δ) k j) (betaPerturbEnv R s₀ σ Δ k j)).toReal ≤
      betaKLConst2 * (Δ k) ^ 2 / (σ k j) ^ 2 :=
  (le_max_right _ _).trans (max_toReal_klDiv_betaPerturbEnv_neg_le hs₀ hσ_pos hσ_le hΔ)

/-- Sharp `10880 / 441` bound (`905BetaConstruction.tex:171`) for `|Δ k| ≤ R_k / 4`. -/
theorem max_toReal_klDiv_betaPerturbEnv_neg_le_quarter (hs₀ : s₀ k ∈ Ioo 0 R)
    (hσ_pos : 0 < σ k j) (hσ_le : (σ k j) ^ 2 ≤ (betaRadius R s₀ k) ^ 2 / 2)
    (hΔ : |Δ k| ≤ betaRadius R s₀ k / 4) :
    max (klDiv (betaPerturbEnv R s₀ σ Δ k j) (betaPerturbEnv R s₀ σ (-Δ) k j)).toReal
        (klDiv (betaPerturbEnv R s₀ σ (-Δ) k j) (betaPerturbEnv R s₀ σ Δ k j)).toReal ≤
      (10880 / 441) * (Δ k) ^ 2 / (σ k j) ^ 2 := by
  have hr : 0 < betaRadius R s₀ k := betaRadius_pos_iff.mpr hs₀
  obtain ⟨hq0, hq⟩ := normVar_pos_and_le hs₀ hσ_pos hσ_le
  have hd : |betaNormShift R s₀ Δ k| ≤ 1 / 8 :=
    (by norm_num : (1 : ℝ) / (2 * 4) = 1 / 8) ▸ abs_normShift_le_of_div (by norm_num) hs₀ hΔ
  have hsn : betaNormShift R s₀ (-Δ) k = -betaNormShift R s₀ Δ k := by
    simp only [betaNormShift_def, Pi.neg_apply, neg_div]
  have hdn : |betaNormShift R s₀ (-Δ) k| ≤ 1 / 8 := by rw [hsn, abs_neg]; exact hd
  have hwidth : (s₀ k + betaRadius R s₀ k) - (s₀ k - betaRadius R s₀ k) =
      2 * betaRadius R s₀ k := by ring
  have hle := max_kl_scalar_le (a := s₀ k - betaRadius R s₀ k) (b := s₀ k + betaRadius R s₀ k)
    (cmin := 21 / 512) (M := 1 / 2) (d := betaNormShift R s₀ Δ k) (by linarith) hq0 hq
    (by norm_num) (by norm_num) (alphaScalar_ge_quarter hq0 hq hd) (betaScalar_ge_quarter hq0 hq hd)
    (alphaScalar_ge_quarter hq0 hq hdn) (betaScalar_ge_quarter hq0 hq hdn)
    (by rw [hsn]; exact sq_dist_scalar_neg_le hq0 hq (hd.trans (by norm_num)))
  rw [hwidth] at hle
  exact (d_sq_div_q_eq hs₀ hσ_pos ▸ hle).trans_eq (by ring)
end BetaCoordProps

section BetaEnvProps
variable {K J T : ℕ} {R : ℝ} {s₀ : Fin K → ℝ} {σ : Fin K → Fin J → ℝ} {Δ : Fin K → ℝ}

/-- **Proposition C.1 `(i)`**: `betaPerturbEnv R s₀ σ Δ` is a
valid `[0, R]`-bounded score environment with mean `s₀ + Δ` and standard-deviation profile `σ`. -/
theorem isBoundedScoreEnv_betaPerturbEnv (hs₀ : ∀ k, s₀ k ∈ Ioo 0 R)
    (hσ_pos : ∀ k j, 0 < σ k j) (hσ_le : ∀ k j, (σ k j) ^ 2 ≤ (betaRadius R s₀ k) ^ 2 / 2)
    (hΔ : ∀ k, |Δ k| ≤ betaRadius R s₀ k / 2) :
    IsBoundedScoreEnv R (s₀ + Δ) σ (betaPerturbEnv R s₀ σ Δ) := by
  rw [isBoundedScoreEnv_iff]
  exact ⟨fun k j ↦ isProbabilityMeasure_betaPerturbEnv (hs₀ k) (hσ_pos k j) (hσ_le k j) (hΔ k),
    fun k _ ↦ ae_mem_Icc_betaPerturbEnv (hs₀ k),
    fun k j ↦ integral_id_betaPerturbEnv (hs₀ k) (hσ_pos k j) (hσ_le k j) (hΔ k),
    fun k j ↦ variance_id_betaPerturbEnv (hs₀ k) (hσ_pos k j) (hσ_le k j) (hΔ k)⟩

/-- Special case `Δ = 0` of `isBoundedScoreEnv_betaPerturbEnv`. -/
theorem isBoundedScoreEnv_betaPerturbEnv_zero (hs₀ : ∀ k, s₀ k ∈ Ioo 0 R)
    (hσ_pos : ∀ k j, 0 < σ k j) (hσ_le : ∀ k j, (σ k j) ^ 2 ≤ (betaRadius R s₀ k) ^ 2 / 2) :
    IsBoundedScoreEnv R s₀ σ (betaPerturbEnv R s₀ σ 0) := by
  have h0 : ∀ k, |(0 : Fin K → ℝ) k| ≤ betaRadius R s₀ k / 2 := fun k ↦ by
    have hr : 0 < betaRadius R s₀ k := betaRadius_pos_iff.mpr (hs₀ k)
    simp only [Pi.zero_apply, abs_zero]; positivity
  simpa using isBoundedScoreEnv_betaPerturbEnv hs₀ hσ_pos hσ_le h0

/-- **Proposition C.1 (`\label{prop:beta-construction}`, `903Proof-Lower-whp.tex:22-31`,
`905BetaConstruction.tex`)**: complete bundled statement of `(i)`, `(ii)`, and `(iii)` with
explicit constants `C_1 = 71485 / 3528` and `C_2 = 10880 / 441` for `∀ k, |Δ k| ≤ R_k / 4`. -/
theorem prop_beta_construction (hs₀ : ∀ k, s₀ k ∈ Ioo 0 R) (hσ_pos : ∀ k j, 0 < σ k j)
    (hσ_le : ∀ k j, (σ k j) ^ 2 ≤ (betaRadius R s₀ k) ^ 2 / 2)
    (hΔ : ∀ k, |Δ k| ≤ betaRadius R s₀ k / 4) :
    IsBoundedScoreEnv R (s₀ + Δ) σ (betaPerturbEnv R s₀ σ Δ) ∧
      (∀ k j, (betaPerturbEnv R s₀ σ Δ k j).support ⊆ Icc 0 R) ∧
      (∀ k j, max (klDiv (betaPerturbEnv R s₀ σ 0 k j) (betaPerturbEnv R s₀ σ Δ k j)).toReal
          (klDiv (betaPerturbEnv R s₀ σ Δ k j) (betaPerturbEnv R s₀ σ 0 k j)).toReal ≤
        (71485 / 3528) * (Δ k) ^ 2 / (σ k j) ^ 2) ∧
      (∀ k j, max (klDiv (betaPerturbEnv R s₀ σ Δ k j) (betaPerturbEnv R s₀ σ (-Δ) k j)).toReal
          (klDiv (betaPerturbEnv R s₀ σ (-Δ) k j) (betaPerturbEnv R s₀ σ Δ k j)).toReal ≤
        (10880 / 441) * (Δ k) ^ 2 / (σ k j) ^ 2) := by
  have hΔ2 : ∀ k, |Δ k| ≤ betaRadius R s₀ k / 2 := fun k ↦ by
    have hr : 0 < betaRadius R s₀ k := betaRadius_pos_iff.mpr (hs₀ k); linarith [hΔ k]
  exact ⟨isBoundedScoreEnv_betaPerturbEnv hs₀ hσ_pos hσ_le hΔ2,
    fun k j ↦ support_betaPerturbEnv_subset_Icc (hs₀ k) (hσ_pos k j) (hσ_le k j) (hΔ2 k),
    fun k j ↦ max_toReal_klDiv_betaPerturbEnv_zero_le_quarter (hs₀ k) (hσ_pos k j)
      (hσ_le k j) (hΔ k),
    fun k j ↦ max_toReal_klDiv_betaPerturbEnv_neg_le_quarter (hs₀ k) (hσ_pos k j)
      (hσ_le k j) (hΔ k)⟩

/-- **Quadratic run-measure KL bound (`903Proof-Lower-whp.tex:44`, `0` vs `Δ`)**. -/
theorem toReal_klDiv_runMeasure_betaPerturbEnv_zero_left_le (alg : SequentialAlgorithm K J T)
    (hs₀ : ∀ k, s₀ k ∈ Ioo 0 R) (hσ_pos : ∀ k j, 0 < σ k j)
    (hσ_le : ∀ k j, (σ k j) ^ 2 ≤ (betaRadius R s₀ k) ^ 2 / 2)
    (hΔ : ∀ k, |Δ k| ≤ betaRadius R s₀ k / 2) :
    (klDiv (runMeasure alg (betaPerturbEnv R s₀ σ 0))
        (runMeasure alg (betaPerturbEnv R s₀ σ Δ))).toReal ≤
      betaKLConst1 * ∑ k : Fin K,
        (∑ j : Fin J,
          (∫ h, (pullCount h k j : ℝ) ∂(trajMeasure alg (betaPerturbEnv R s₀ σ 0))) /
            (σ k j) ^ 2) * (Δ k) ^ 2 := by
  have _ := (isBoundedScoreEnv_betaPerturbEnv_zero hs₀ hσ_pos hσ_le).isProbabilityMeasure
  have _ := (isBoundedScoreEnv_betaPerturbEnv hs₀ hσ_pos hσ_le hΔ).isProbabilityMeasure
  exact toReal_klDiv_runMeasure_le_of_coord_le alg
    (fun k j ↦ klDiv_betaPerturbEnv_zero_left_ne_top (hs₀ k) (hσ_pos k j) (hσ_le k j) (hΔ k))
    (fun k j ↦ toReal_klDiv_betaPerturbEnv_zero_left_le (hs₀ k) (hσ_pos k j) (hσ_le k j) (hΔ k))

/-- Reverse-direction (`Δ` vs `0`) counterpart of
`toReal_klDiv_runMeasure_betaPerturbEnv_zero_left_le`. -/
theorem toReal_klDiv_runMeasure_betaPerturbEnv_zero_right_le (alg : SequentialAlgorithm K J T)
    (hs₀ : ∀ k, s₀ k ∈ Ioo 0 R) (hσ_pos : ∀ k j, 0 < σ k j)
    (hσ_le : ∀ k j, (σ k j) ^ 2 ≤ (betaRadius R s₀ k) ^ 2 / 2)
    (hΔ : ∀ k, |Δ k| ≤ betaRadius R s₀ k / 2) :
    (klDiv (runMeasure alg (betaPerturbEnv R s₀ σ Δ))
        (runMeasure alg (betaPerturbEnv R s₀ σ 0))).toReal ≤
      betaKLConst1 * ∑ k : Fin K,
        (∑ j : Fin J,
          (∫ h, (pullCount h k j : ℝ) ∂(trajMeasure alg (betaPerturbEnv R s₀ σ Δ))) /
            (σ k j) ^ 2) * (Δ k) ^ 2 := by
  have _ := (isBoundedScoreEnv_betaPerturbEnv hs₀ hσ_pos hσ_le hΔ).isProbabilityMeasure
  have _ := (isBoundedScoreEnv_betaPerturbEnv_zero hs₀ hσ_pos hσ_le).isProbabilityMeasure
  exact toReal_klDiv_runMeasure_le_of_coord_le alg
    (fun k j ↦ klDiv_betaPerturbEnv_zero_right_ne_top (hs₀ k) (hσ_pos k j) (hσ_le k j) (hΔ k))
    (fun k j ↦ toReal_klDiv_betaPerturbEnv_zero_right_le (hs₀ k) (hσ_pos k j) (hσ_le k j) (hΔ k))
end BetaEnvProps

end Papers.arxiv_2605_23362
