module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaixuan Ji, Qingyue Zhao, Heyang Zhao,
   Qiwei Di, Quanquan Gu, "Near-Optimal Regret for KL-Regularized Multi-Armed Bandits",
   arXiv:2603.02155 (v1), https://arxiv.org/abs/2603.02155. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.Gaussian
public import Mathlib.Probability.Process.Filtration
public import Papers.arxiv_2603_02155.BanditModel
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import TauCeti.InformationTheory.KullbackLeibler.ChainRule

/-!
# Bandit Trajectory Divergence Decomposition and Interaction Filtration

This module establishes the shared measure-theoretic properties of online bandit trajectories for
`arXiv:2603.02155v1`:
- the two-instance midpoint partition-function suboptimality bound,
- uniform integrability and horizon monotonicity of expected KL-regularized regret,
- the bandit KL divergence decomposition (Lattimore–Szepesvári Lemma 15.1) in terms of expected arm
  pull counts, and
- the natural interaction filtration $\mathcal{F}_t = \sigma(a_1, r_1, \dots, a_t, r_t)$ together
  with its one-step conditional expectation formula.

## Main declarations

- `Papers.arxiv_2603_02155.add_subOptGap_ge_log_gibbsPartition`: midpoint Gibbs lower bound on
  $\mathrm{SubOpt}_{r_1}(\pi) + \mathrm{SubOpt}_{r_2}(\pi)$.
- `Papers.arxiv_2603_02155.expectedRegret_eq_sum_step`,
  `Papers.arxiv_2603_02155.expectedRegret_mono_T`: per-round decomposition and horizon
  monotonicity of expected regret.
- `Papers.arxiv_2603_02155.integral_stepKernel`,
  `Papers.arxiv_2603_02155.integral_stepKernel_fst`: closed-form one-step kernel expectations.
- `Papers.arxiv_2603_02155.klDiv_trajMeasure_eq_sum_pullCount`,
  `Papers.arxiv_2603_02155.toReal_klDiv_trajMeasure_gaussian`: bandit trajectory KL divergence
  decomposition.
- `Papers.arxiv_2603_02155.trajFiltration`,
  `Papers.arxiv_2603_02155.condExp_trajFiltration_step`: natural filtration and one-step
  conditional expectation formula.

## Source correspondence

- Filtration definition (`\label{sec:missing-proof-of-upper-bounds}`, `main.tex:721`):
  `trajFiltration`, `condExp_trajFiltration_step`.
- Two-instance midpoint separation and trajectory KL divergence decomposition (Appendices B.1–B.2,
  `main.tex:853-862, 875-878, 906-910, 965-969`): `add_subOptGap_ge_log_gibbsPartition`,
  `klDiv_trajMeasure_eq_sum_pullCount`, `toReal_klDiv_trajMeasure_gaussian`,
  `expectedRegret_mono_T`.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2603_02155

private lemma measurable_of_finite_dom' {A β : Type*} [Finite A] [MeasurableSpace A]
    [MeasurableSingletonClass A] [MeasurableSpace β] (f : A → β) : Measurable f :=
  fun _ _ ↦ (Set.toFinite _).measurableSet

/-! ### Two-instance geometric-mean suboptimality lower bound -/

/-- For any reference policy $\pi^{\mathrm{ref}} \in \Delta(A)$, $\eta > 0$, reward functions
$r_1, r_2 : A \to \mathbb{R}$, and policy $\pi \in \Delta(A)$ with
$\mathrm{supp}(\pi) \subseteq \mathrm{supp}(\pi^{\mathrm{ref}})$, the sum of suboptimality gaps
is bounded below by the midpoint partition-function value achieved at
$\hat{\pi}(a) \propto \sqrt{\pi^*_1(a)\pi^*_2(a)}$:
$\mathrm{SubOpt}_{r_1}(\pi) + \mathrm{SubOpt}_{r_2}(\pi) \ge \eta^{-1}(\log Z_{r_1} + \log Z_{r_2} -
2 \log Z_{(r_1 + r_2)/2})$. -/
theorem add_subOptGap_ge_log_gibbsPartition {A : Type*} [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] {r₁ r₂ : A → ℝ} {η : ℝ} (hη : 0 < η) {πref π : PMF A}
    (hsub : π.support ⊆ πref.support) :
    η⁻¹ * (Real.log (gibbsPartition πref η r₁) + Real.log (gibbsPartition πref η r₂) -
        2 * Real.log (gibbsPartition πref η (fun a ↦ (r₁ a + r₂ a) / 2))) ≤
      subOptGap r₁ η πref π + subOptGap r₂ η πref π := by
  let rMid : A → ℝ := fun a ↦ (r₁ a + r₂ a) / 2
  have hmid_eq : klObjective r₁ η πref π + klObjective r₂ η πref π =
      2 * klObjective rMid η πref π := by
    rw [klObjective_def, klObjective_def, klObjective_def]
    have hsum : (∑ a : A, (π a).toReal * r₁ a) + (∑ a : A, (π a).toReal * r₂ a) =
        2 * ∑ a : A, (π a).toReal * rMid a := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      dsimp [rMid]; ring
    linarith
  have hmid_le : klObjective rMid η πref π ≤ η⁻¹ * Real.log (gibbsPartition πref η rMid) :=
    (klObjective_le_gibbsPolicy rMid hη hsub).trans_eq (klObjective_gibbsPolicy rMid hη πref)
  rw [subOptGap_def, subOptGap_def, klObjective_gibbsPolicy r₁ hη πref,
    klObjective_gibbsPolicy r₂ hη πref]
  linarith

/-! ### Boundedness, measurability, and time-monotonicity of expected regret -/

section RegretRegularity

variable {A : Type*} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]

private lemma toReal_klDiv_pmf_le_sum_abs_log (π πref : PMF A) :
    (klDiv π.toMeasure πref.toMeasure).toReal ≤ ∑ a : A, |Real.log (πref a).toReal| := by
  by_cases hsub : π.support ⊆ πref.support
  · rw [toReal_klDiv_pmf_eq_sum hsub]
    refine Finset.sum_le_sum fun a _ ↦ ?_
    by_cases hpa : π a = 0
    · simp [hpa]
    · have hp_pos : 0 < (π a).toReal := ENNReal.toReal_pos hpa (π.apply_ne_top a)
      have hp_le1 : (π a).toReal ≤ 1 := by
        have h1 := sum_toReal_pmf π
        have hle : (π a).toReal ≤ ∑ b : A, (π b).toReal :=
          Finset.single_le_sum (fun b _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ a)
        linarith
      have hqa : πref a ≠ 0 := hsub hpa
      have hq_pos : 0 < (πref a).toReal := ENNReal.toReal_pos hqa (πref.apply_ne_top a)
      have hlog_le : Real.log ((π a).toReal / (πref a).toReal) ≤ |Real.log (πref a).toReal| := by
        rw [Real.log_div hp_pos.ne' hq_pos.ne']
        have hlogp : Real.log (π a).toReal ≤ 0 := Real.log_nonpos hp_pos.le hp_le1
        linarith [neg_le_abs (Real.log (πref a).toReal)]
      calc (π a).toReal * Real.log ((π a).toReal / (πref a).toReal)
          ≤ (π a).toReal * |Real.log (πref a).toReal| :=
            mul_le_mul_of_nonneg_left hlog_le hp_pos.le
        _ ≤ 1 * |Real.log (πref a).toReal| :=
            mul_le_mul_of_nonneg_right hp_le1 (abs_nonneg _)
        _ = |Real.log (πref a).toReal| := one_mul _
  · have htop : klDiv π.toMeasure πref.toMeasure = ⊤ :=
      not_ne_iff.mp ((klDiv_pmf_ne_top_iff π πref).not.mpr hsub)
    rw [htop, ENNReal.toReal_top]
    exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

private lemma abs_subOptGap_le (r : A → ℝ) (η : ℝ) (πref π : PMF A) :
    |subOptGap r η πref π| ≤
      |klObjective r η πref (gibbsPolicy πref η r)| +
        (∑ a : A, |r a|) + |η⁻¹| * (∑ a : A, |Real.log (πref a).toReal|) := by
  rw [subOptGap_def]
  have hrew : |∑ a : A, (π a).toReal * r a| ≤ ∑ a : A, |r a| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
    rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    have hp_le1 : (π a).toReal ≤ 1 := by
      have h1 := sum_toReal_pmf π
      have hle : (π a).toReal ≤ ∑ b : A, (π b).toReal :=
        Finset.single_le_sum (fun b _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ a)
      linarith
    calc (π a).toReal * |r a| ≤ 1 * |r a| := mul_le_mul_of_nonneg_right hp_le1 (abs_nonneg _)
      _ = |r a| := one_mul _
  have hkl : |η⁻¹ * (klDiv π.toMeasure πref.toMeasure).toReal| ≤
      |η⁻¹| * ∑ a : A, |Real.log (πref a).toReal| := by
    rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_mul_of_nonneg_left (toReal_klDiv_pmf_le_sum_abs_log π πref) (abs_nonneg _)
  have hobj : |klObjective r η πref π| ≤
      (∑ a : A, |r a|) + |η⁻¹| * ∑ a : A, |Real.log (πref a).toReal| := by
    rw [klObjective_def]
    exact (abs_sub _ _).trans (add_le_add hrew hkl)
  exact (abs_sub _ _).trans (by linarith)

/-- Measurability of the step suboptimality gap $h_t \mapsto \mathrm{SubOpt}_r(\pi_{t+1}(h_t))$
for any measurable bandit algorithm. -/
theorem measurable_subOptGap_policy (r : A → ℝ) (η : ℝ) (πref : PMF A) (alg : BanditAlg A)
    (t : ℕ) :
    Measurable (fun h : Hist A t ↦ subOptGap r η πref (alg.policy t h)) := by
  have hm_toReal : ∀ a : A, Measurable (fun h : Hist A t ↦ (alg.policy t h a).toReal) :=
    fun a ↦ ENNReal.measurable_toReal.comp (alg.measurable_policy t a)
  have hm_rew : Measurable (fun h : Hist A t ↦ ∑ a : A, (alg.policy t h a).toReal * r a) :=
    Finset.measurable_sum Finset.univ fun a _ ↦ (hm_toReal a).mul measurable_const
  let S : Set (Hist A t) :=
    ⋂ a : A, if πref a = 0 then {h : Hist A t | alg.policy t h a = 0} else Set.univ
  have hS_meas : MeasurableSet S := by
    refine MeasurableSet.iInter fun a ↦ ?_
    split_ifs
    · exact alg.measurable_policy t a (measurableSet_singleton 0)
    · exact MeasurableSet.univ
  have hS_iff : ∀ h : Hist A t, h ∈ S ↔ (alg.policy t h).support ⊆ πref.support := by
    intro h
    simp only [S, Set.mem_iInter, Set.subset_def, PMF.mem_support_iff]
    refine forall_congr' fun a ↦ ?_
    by_cases href : πref a = 0 <;> by_cases hpol : alg.policy t h a = 0 <;> simp [href, hpol]
  have hm_sum : Measurable (fun h : Hist A t ↦ ∑ a : A, (alg.policy t h a).toReal *
      Real.log ((alg.policy t h a).toReal / (πref a).toReal)) :=
    Finset.measurable_sum Finset.univ fun a _ ↦
      (hm_toReal a).mul (Real.measurable_log.comp ((hm_toReal a).div measurable_const))
  have hm_kl : Measurable (fun h : Hist A t ↦
      (klDiv (alg.policy t h).toMeasure πref.toMeasure).toReal) := by
    have hcongr : (fun h : Hist A t ↦
        (klDiv (alg.policy t h).toMeasure πref.toMeasure).toReal) =
        S.indicator (fun h ↦ ∑ a : A, (alg.policy t h a).toReal *
          Real.log ((alg.policy t h a).toReal / (πref a).toReal)) := by
      funext h
      by_cases hh : h ∈ S
      · rw [Set.indicator_of_mem hh, toReal_klDiv_pmf_eq_sum ((hS_iff h).mp hh)]
      · rw [Set.indicator_of_notMem hh]
        have htop : klDiv (alg.policy t h).toMeasure πref.toMeasure = ⊤ :=
          not_ne_iff.mp ((klDiv_pmf_ne_top_iff _ _).not.mpr (mt (hS_iff h).mpr hh))
        simp [htop]
    rw [hcongr]
    exact hm_sum.indicator hS_meas
  simp_rw [subOptGap_def, klObjective_def]
  exact measurable_const.sub (hm_rew.sub (measurable_const.mul hm_kl))

/-- Uniform integrability of the step suboptimality gap under any finite measure on `Hist A t`. -/
theorem integrable_subOptGap_policy (r : A → ℝ) (η : ℝ) (πref : PMF A) (alg : BanditAlg A)
    (t : ℕ) (μ : Measure (Hist A t)) [IsFiniteMeasure μ] :
    Integrable (fun h : Hist A t ↦ subOptGap r η πref (alg.policy t h)) μ := by
  refine Integrable.of_bound
    (measurable_subOptGap_policy r η πref alg t).aestronglyMeasurable
    (|klObjective r η πref (gibbsPolicy πref η r)| +
      (∑ a : A, |r a|) + |η⁻¹| * (∑ a : A, |Real.log (πref a).toReal|)) ?_
  exact ae_of_all _ fun h ↦ by
    simpa [Real.norm_eq_abs] using abs_subOptGap_le r η πref (alg.policy t h)

/-- Integrability of `cumulativeRegret` under any finite measure on `Hist A T`. -/
theorem integrable_cumulativeRegret (r : A → ℝ) (η : ℝ) (πref : PMF A) (alg : BanditAlg A)
    (T : ℕ) (μ : Measure (Hist A T)) [IsFiniteMeasure μ] :
    Integrable (cumulativeRegret r η πref alg T) μ := by
  have hfun : cumulativeRegret r η πref alg T =
      fun ω ↦ ∑ t : Fin T, subOptGap r η πref (alg.policy t.1 (prefixHist t.1 t.2.le ω)) :=
    funext (cumulativeRegret_def r η πref alg T)
  rw [hfun]
  refine integrable_finsetSum Finset.univ fun t _ ↦ ?_
  have hm := (measurable_subOptGap_policy r η πref alg t.1).comp (measurable_prefixHist t.2.le)
  refine Integrable.of_bound hm.aestronglyMeasurable
    (|klObjective r η πref (gibbsPolicy πref η r)| +
      (∑ a : A, |r a|) + |η⁻¹| * (∑ a : A, |Real.log (πref a).toReal|)) ?_
  exact ae_of_all _ fun ω ↦ by
    simpa [Real.norm_eq_abs] using
      abs_subOptGap_le r η πref (alg.policy t.1 (prefixHist t.1 t.2.le ω))

/-- Decomposition of expected cumulative regret into the sum of per-step expected suboptimality
gaps under the $t$-step trajectory measures `trajMeasure env alg t`. -/
theorem expectedRegret_eq_sum_step (env : BanditEnv A) (η : ℝ) (πref : PMF A)
    (alg : BanditAlg A) (T : ℕ) :
    expectedRegret env η πref alg T =
      ∑ t ∈ Finset.range T,
        ∫ h, subOptGap env.mean η πref (alg.policy t h) ∂(trajMeasure env alg t) := by
  rw [expectedRegret_def]
  simp_rw [cumulativeRegret_def]
  rw [integral_finsetSum Finset.univ]
  · rw [← Fin.sum_univ_eq_sum_range
      (fun t ↦ ∫ h, subOptGap env.mean η πref (alg.policy t h) ∂(trajMeasure env alg t))]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hmap := trajMeasure_map_prefixHist env alg t.2.le
    rw [← hmap, integral_map (measurable_prefixHist t.2.le).aemeasurable
      (measurable_subOptGap_policy env.mean η πref alg t.1).aestronglyMeasurable]
  · intro t _
    have hmap := trajMeasure_map_prefixHist env alg t.2.le
    have hint := integrable_subOptGap_policy env.mean η πref alg t.1 (trajMeasure env alg t.1)
    rw [← hmap] at hint
    exact hint.comp_measurable (measurable_prefixHist t.2.le)

/-- Monotonicity of expected KL-regularized regret in the horizon $T$ whenever $\eta > 0$ and
$\mathrm{supp}(\pi^{\mathrm{ref}}) = A$. -/
theorem expectedRegret_mono_T (env : BanditEnv A) {η : ℝ} (hη : 0 < η) {πref : PMF A}
    (hsupp : πref.support = Set.univ) (alg : BanditAlg A) {T₁ T₂ : ℕ} (hT : T₁ ≤ T₂) :
    expectedRegret env η πref alg T₁ ≤ expectedRegret env η πref alg T₂ := by
  rw [expectedRegret_eq_sum_step, expectedRegret_eq_sum_step]
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hT) fun t _ _ ↦ ?_
  refine integral_nonneg fun h ↦ subOptGap_nonneg env.mean hη ?_
  rw [hsupp]; exact Set.subset_univ _

end RegretRegularity

/-! ### One-step kernel expectation and bandit KL divergence decomposition -/

section BanditDivergence

private lemma klDiv_map_measurableEquiv {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (e : X ≃ᵐ Y) (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    klDiv (μ.map e) (ν.map e) = klDiv μ ν := by
  have : IsFiniteMeasure (μ.map e) :=
    ⟨by rw [Measure.map_apply e.measurable .univ]; exact measure_lt_top μ _⟩
  have : IsFiniteMeasure (ν.map e) :=
    ⟨by rw [Measure.map_apply e.measurable .univ]; exact measure_lt_top ν _⟩
  refine le_antisymm (klDiv_map_le μ ν e.measurable) ?_
  have hμ : (μ.map e).map e.symm = μ := by
    rw [Measure.map_map e.symm.measurable e.measurable]; simp
  have hν : (ν.map e).map e.symm = ν := by
    rw [Measure.map_map e.symm.measurable e.measurable]; simp
  calc klDiv μ ν = klDiv ((μ.map e).map e.symm) ((ν.map e).map e.symm) := by rw [hμ, hν]
    _ ≤ klDiv (μ.map e) (ν.map e) := klDiv_map_le _ _ e.symm.measurable

private lemma measurable_cast_pullCountHist {A : Type*} [DecidableEq A] [MeasurableSpace A]
    [MeasurableSingletonClass A] {t : ℕ} (a : A) :
    Measurable (fun h : Hist A t ↦ (pullCountHist a h : ℝ)) := by
  simp_rw [pullCountHist_def]
  refine (measurable_of_countable (Nat.cast : ℕ → ℝ)).comp
    (Finset.measurable_sum Finset.univ fun i _ ↦ ?_)
  exact Measurable.ite (measurable_fst.comp (measurable_pi_apply i) (measurableSet_singleton a))
    measurable_const measurable_const

private lemma integrable_pullCountHist {A : Type*} [DecidableEq A] [MeasurableSpace A]
    [MeasurableSingletonClass A] {t : ℕ} (a : A) (μ : Measure (Hist A t)) [IsFiniteMeasure μ] :
    Integrable (fun h : Hist A t ↦ (pullCountHist a h : ℝ)) μ := by
  refine Integrable.of_bound (measurable_cast_pullCountHist a).aestronglyMeasurable t
    (ae_of_all _ fun h ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
  exact Nat.cast_le.mpr (pullCountHist_le a h)

variable {A : Type*} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]

/-- Closed-form integral against `stepKernel env alg t h` as a weighted sum over actions. -/
theorem integral_stepKernel (env : BanditEnv A) (alg : BanditAlg A) (t : ℕ) (h : Hist A t)
    {u : A × ℝ → ℝ} (hu_meas : Measurable u)
    (hu_int : ∀ a : A, Integrable (fun r : ℝ ↦ u (a, r)) (env.rewardLaw a)) :
    ∫ z, u z ∂(stepKernel env alg t h) =
      ∑ a : A, (alg.policy t h a).toReal * ∫ r, u (a, r) ∂(env.rewardLaw a) := by
  have : IsProbabilityMeasure (alg.policy t h).toMeasure := PMF.toMeasure.isProbabilityMeasure _
  have hint : Integrable u ((alg.policy t h).toMeasure ⊗ₘ rewardKernel env) := by
    rw [Measure.integrable_compProd_iff hu_meas.aestronglyMeasurable]
    exact ⟨ae_of_all _ fun a ↦ by simpa [rewardKernel_apply] using hu_int a, Integrable.of_finite⟩
  rw [stepKernel_apply, Measure.integral_compProd hint, integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Measure.real, (alg.policy t h).toMeasure_apply_singleton a (measurableSet_singleton a),
    rewardKernel_apply, smul_eq_mul]

/-- Closed-form integral against `stepKernel env alg t h` for functions depending only on the
selected action $a_{t+1}$. -/
theorem integral_stepKernel_fst (env : BanditEnv A) (alg : BanditAlg A) (t : ℕ) (h : Hist A t)
    (v : A → ℝ) :
    ∫ z, v z.1 ∂(stepKernel env alg t h) = ∑ a : A, (alg.policy t h a).toReal * v a := by
  rw [integral_stepKernel env alg t h (u := fun z : A × ℝ ↦ v z.1)
    ((measurable_of_finite_dom' v).comp measurable_fst) (fun a ↦ integrable_const (v a))]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  dsimp only
  rw [integral_const, probReal_univ, one_smul]

private lemma integral_pullCountHist_succ [DecidableEq A] (env : BanditEnv A) (alg : BanditAlg A)
    (t : ℕ) (a : A) :
    ∫ ω, (pullCountHist a ω : ℝ) ∂(trajMeasure env alg (t + 1)) =
      (∫ h, (pullCountHist a h : ℝ) ∂(trajMeasure env alg t)) +
        ∫ h, (alg.policy t h a).toReal ∂(trajMeasure env alg t) := by
  have hm_next : Measurable (fun ω : Hist A (t + 1) ↦ (pullCountHist a ω : ℝ)) :=
    measurable_cast_pullCountHist a
  rw [trajMeasure_succ, integral_map (histSnocEquiv A t).measurable.aemeasurable
    hm_next.aestronglyMeasurable]
  let F : Hist A t × (A × ℝ) → ℝ := fun p ↦ (pullCountHist a (histSnocEquiv A t p) : ℝ)
  have hF_meas : Measurable F := hm_next.comp (histSnocEquiv A t).measurable
  have hF_int : Integrable F ((trajMeasure env alg t) ⊗ₘ (stepKernel env alg t)) := by
    refine Integrable.of_bound hF_meas.aestronglyMeasurable (t + 1) (ae_of_all _ fun p ↦ ?_)
    have hle : (pullCountHist a (histSnocEquiv A t p) : ℝ) ≤ (t : ℝ) + 1 := by
      exact_mod_cast pullCountHist_le a (histSnocEquiv A t p)
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
    exact hle
  change ∫ p, F p ∂((trajMeasure env alg t) ⊗ₘ (stepKernel env alg t)) = _
  rw [Measure.integral_compProd hF_int]
  have hinner : ∀ h : Hist A t, ∫ z, F (h, z) ∂(stepKernel env alg t h) =
      (pullCountHist a h : ℝ) + (alg.policy t h a).toReal := by
    intro h
    have hrew : (fun z : A × ℝ ↦ F (h, z)) =
        fun z ↦ (pullCountHist a h : ℝ) + if z.1 = a then (1 : ℝ) else 0 := by
      funext z
      simp only [F, histSnocEquiv_apply]
      rw [pullCountHist_snoc, Nat.cast_add]
      split_ifs <;> simp
    rw [hrew, integral_stepKernel_fst env alg t h
      (fun b ↦ (pullCountHist a h : ℝ) + if b = a then 1 else 0)]
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sum_toReal_pmf, one_mul]
    simp
  simp_rw [hinner]
  refine integral_add (integrable_pullCountHist a _) ?_
  refine Integrable.of_bound
    (ENNReal.measurable_toReal.comp (alg.measurable_policy t a)).aestronglyMeasurable 1
    (ae_of_all _ fun h ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
  have h1 := sum_toReal_pmf (alg.policy t h)
  have hle : (alg.policy t h a).toReal ≤ ∑ b : A, (alg.policy t h b).toReal :=
    Finset.single_le_sum (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ a)
  linarith

private lemma lintegral_sum_finset {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (s : Finset ι) {f : ι → Ω → ℝ≥0∞} (hf : ∀ i ∈ s, Measurable (f i)) :
    ∫⁻ ω, (∑ i ∈ s, f i ω) ∂μ = ∑ i ∈ s, ∫⁻ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j t hjt ih =>
    have hj : Measurable (f j) := hf j (Finset.mem_insert_self j t)
    have ht : ∀ i ∈ t, Measurable (f i) := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert hjt]
    rw [lintegral_add_left hj, ih ht]

/-- **Bandit KL Divergence Decomposition** (Lattimore–Szepesvári Lemma 15.1): for any online bandit
algorithm `alg` and bandit environments `env₁, env₂`,
$\mathrm{KL}(\mathbb{P}_1^{(T)} \| \mathbb{P}_2^{(T)}) = \sum_{a \in A}
\mathbb{E}_1[N_T(a)] \cdot \mathrm{KL}(P_1(\cdot \mid a) \| P_2(\cdot \mid a))$. -/
theorem klDiv_trajMeasure_eq_sum_pullCount [DecidableEq A] (env₁ env₂ : BanditEnv A)
    (alg : BanditAlg A) (T : ℕ) :
    klDiv (trajMeasure env₁ alg T) (trajMeasure env₂ alg T) =
      ∑ a : A, ENNReal.ofReal (∫ ω, (pullCountHist a ω : ℝ) ∂(trajMeasure env₁ alg T)) *
        klDiv (env₁.rewardLaw a) (env₂.rewardLaw a) := by
  induction T with
  | zero =>
    rw [trajMeasure_zero, trajMeasure_zero, klDiv_self]
    simp
  | succ t ih =>
    rw [trajMeasure_succ, trajMeasure_succ, klDiv_map_measurableEquiv (histSnocEquiv A t),
      TauCeti.klDiv_compProd_eq_add_lintegral, ih]
    have hstep : ∀ h : Hist A t, klDiv (stepKernel env₁ alg t h) (stepKernel env₂ alg t h) =
        ∑ a : A, alg.policy t h a * klDiv (env₁.rewardLaw a) (env₂.rewardLaw a) := by
      intro h
      have : IsProbabilityMeasure (alg.policy t h).toMeasure := PMF.toMeasure.isProbabilityMeasure _
      rw [stepKernel_apply, stepKernel_apply, TauCeti.klDiv_compProd_right, lintegral_fintype]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [(alg.policy t h).toMeasure_apply_singleton a (measurableSet_singleton a),
        rewardKernel_apply, rewardKernel_apply, mul_comm]
    simp_rw [hstep]
    rw [lintegral_sum_finset _ Finset.univ (fun a _ ↦ (alg.measurable_policy t a).mul_const _),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [lintegral_mul_const _ (alg.measurable_policy t a)]
    have hlint : ∫⁻ h, alg.policy t h a ∂(trajMeasure env₁ alg t) =
        ENNReal.ofReal (∫ h, (alg.policy t h a).toReal ∂(trajMeasure env₁ alg t)) := by
      have hint_pol : Integrable (fun h : Hist A t ↦ (alg.policy t h a).toReal)
          (trajMeasure env₁ alg t) := by
        refine Integrable.of_bound
          (ENNReal.measurable_toReal.comp (alg.measurable_policy t a)).aestronglyMeasurable 1
          (ae_of_all _ fun h ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
        have h1 := sum_toReal_pmf (alg.policy t h)
        have hle := Finset.single_le_sum (f := fun b ↦ (alg.policy t h b).toReal)
          (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ a)
        linarith
      rw [ofReal_integral_eq_lintegral_ofReal hint_pol (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg)]
      refine lintegral_congr fun h ↦ ?_
      rw [ENNReal.ofReal_toReal ((alg.policy t h).apply_ne_top a)]
    rw [hlint, ← trajMeasure_succ, integral_pullCountHist_succ env₁ alg t a,
      ENNReal.ofReal_add (integral_nonneg fun _ ↦ Nat.cast_nonneg _)
        (integral_nonneg fun _ ↦ ENNReal.toReal_nonneg), add_mul]

/-- Finiteness of trajectory KL divergence between any two unit-variance Gaussian bandits. -/
theorem klDiv_trajMeasure_gaussian_ne_top (r₁ r₂ : A → ℝ) (alg : BanditAlg A) (T : ℕ) :
    klDiv (trajMeasure (gaussianBanditEnv r₁) alg T)
      (trajMeasure (gaussianBanditEnv r₂) alg T) ≠ ⊤ := by
  classical
  rw [klDiv_trajMeasure_eq_sum_pullCount]
  refine (ENNReal.sum_lt_top.mpr fun a _ ↦ ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_).ne
  simp only [gaussianBanditEnv_rewardLaw]
  exact (InformationTheory.klDiv_gaussianReal_ne_top one_ne_zero one_ne_zero).lt_top

/-- Real-valued bandit KL divergence decomposition for unit-variance Gaussian bandits:
$(\mathrm{KL}(\mathbb{P}_{r_1}^{(T)} \| \mathbb{P}_{r_2}^{(T)})).\mathrm{toReal} =
\sum_{a \in A} \mathbb{E}_{r_1}[N_T(a)] \cdot \frac{(r_1(a) - r_2(a))^2}{2}$. -/
theorem toReal_klDiv_trajMeasure_gaussian [DecidableEq A] (r₁ r₂ : A → ℝ) (alg : BanditAlg A)
    (T : ℕ) :
    (klDiv (trajMeasure (gaussianBanditEnv r₁) alg T)
      (trajMeasure (gaussianBanditEnv r₂) alg T)).toReal =
      ∑ a : A, (∫ ω, (pullCountHist a ω : ℝ) ∂(trajMeasure (gaussianBanditEnv r₁) alg T)) *
        ((r₁ a - r₂ a) ^ 2 / 2) := by
  rw [klDiv_trajMeasure_eq_sum_pullCount, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ Nat.cast_nonneg _),
      gaussianBanditEnv_rewardLaw, gaussianBanditEnv_rewardLaw,
      InformationTheory.toReal_klDiv_gaussianReal_same_var (r₁ a) (r₂ a) one_ne_zero]
    push_cast; ring
  · intro a _
    refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
    simp only [gaussianBanditEnv_rewardLaw]
    exact InformationTheory.klDiv_gaussianReal_ne_top one_ne_zero one_ne_zero

end BanditDivergence

/-! ### Natural trajectory filtration and one-step conditional expectation -/

section TrajectoryFiltration

/-- Natural interaction filtration $\mathcal{F}_n = \sigma(a_1, r_1, \dots, a_{\min(n, T)},
r_{\min(n, T)})$ on `Hist A T`. -/
def trajFiltration (A : Type*) [MeasurableSpace A] (T : ℕ) :
    Filtration ℕ (inferInstance : MeasurableSpace (Hist A T)) where
  seq n := if hn : n ≤ T then
      MeasurableSpace.comap (prefixHist (A := A) n hn) inferInstance
    else inferInstance
  mono' m n hmn := by
    dsimp only
    split_ifs with hm hn hn
    · have hcomp : prefixHist (A := A) m hm = prefixHist m hmn ∘ prefixHist n hn := by
        funext ω; exact (prefixHist_comp hmn hn ω).symm
      rw [hcomp, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (measurable_prefixHist hmn).comap_le
    · exact (measurable_prefixHist hm).comap_le
    · exact absurd (hmn.trans hn) hm
    · exact le_rfl
  le' n := by
    split_ifs with hn
    · exact (measurable_prefixHist hn).comap_le
    · exact le_rfl

lemma trajFiltration_of_le {A : Type*} [MeasurableSpace A] {n T : ℕ} (hn : n ≤ T) :
    trajFiltration A T n = MeasurableSpace.comap (prefixHist (A := A) n hn) inferInstance := by
  change (if h : n ≤ T then MeasurableSpace.comap (prefixHist n h) inferInstance
    else inferInstance) = _
  split_ifs; rfl

/-- Any measurable function of the length-$n$ prefix ($n \le T$) is strongly measurable with
respect to `trajFiltration A T n`. -/
theorem stronglyMeasurable_trajFiltration_of_prefixHist {A : Type*} [MeasurableSpace A]
    {n T : ℕ} (hn : n ≤ T) {g : Hist A n → ℝ} (hg : Measurable g) :
    StronglyMeasurable[trajFiltration A T n] (fun ω : Hist A T ↦ g (prefixHist n hn ω)) := by
  rw [trajFiltration_of_le hn]
  exact (hg.comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable

/-- One-step conditional expectation formula along `trajFiltration`: for $t + 1 \le T$, the
conditional expectation of $g(\mathrm{prefix}_{t+1}(\omega))$ given $\mathcal{F}_t$ equals
$\int g(h_t, z) \, \mathrm{stepKernel}_t(h_t, \mathrm{d}z)$ evaluated at $h_t =
\mathrm{prefix}_t(\omega)$. -/
theorem condExp_trajFiltration_step {A : Type*} [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] (env : BanditEnv A) (alg : BanditAlg A) {t T : ℕ}
    (ht1 : t + 1 ≤ T) {g : Hist A (t + 1) → ℝ} {f : Hist A t → ℝ}
    (hg_meas : Measurable g) (hg_int : Integrable g (trajMeasure env alg (t + 1)))
    (hf_meas : Measurable f)
    (hf_eq : ∀ h : Hist A t, ∫ z, g (histSnocEquiv A t (h, z)) ∂(stepKernel env alg t h) = f h) :
    (trajMeasure env alg T)[fun ω ↦ g (prefixHist (t + 1) ht1 ω) | trajFiltration A T t]
      =ᵐ[trajMeasure env alg T]
      fun ω ↦ f (prefixHist t (Nat.le_of_succ_le ht1) ω) := by
  have ht : t ≤ T := Nat.le_of_succ_le ht1
  let μ := trajMeasure env alg T
  have hg_int_T : Integrable (fun ω ↦ g (prefixHist (t + 1) ht1 ω)) μ := by
    have hmap := trajMeasure_map_prefixHist env alg ht1
    rw [← hmap] at hg_int
    exact hg_int.comp_measurable (measurable_prefixHist ht1)
  have hgp_int : Integrable (fun p : Hist A t × (A × ℝ) ↦ g (histSnocEquiv A t p))
      ((trajMeasure env alg t) ⊗ₘ (stepKernel env alg t)) := by
    have h := hg_int
    rw [trajMeasure_succ] at h
    exact h.comp_measurable (histSnocEquiv A t).measurable
  have hf_int_t : Integrable f (trajMeasure env alg t) := by
    have h1 := Integrable.integral_norm_compProd (κ := Kernel.const Unit (trajMeasure env alg t))
      (η := Kernel.prodMkLeft Unit (stepKernel env alg t)) (a := ())
      (f := fun p ↦ g (histSnocEquiv A t p)) (by simpa [Measure.compProd] using hgp_int)
    simp only [Kernel.const_apply, Kernel.prodMkLeft_apply] at h1
    refine Integrable.mono h1 hf_meas.aestronglyMeasurable (ae_of_all _ fun h ↦ ?_)
    rw [← hf_eq h]
    exact (norm_integral_le_integral_norm _).trans_eq
      (Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)).symm
  have hf_int_T : Integrable (fun ω ↦ f (prefixHist t ht ω)) μ := by
    have hmap := trajMeasure_map_prefixHist env alg ht
    rw [← hmap] at hf_int_t
    exact hf_int_t.comp_measurable (measurable_prefixHist ht)
  refine (ae_eq_condExp_of_forall_setIntegral_eq ((trajFiltration A T).le t) hg_int_T
    (fun S hS _ ↦ hf_int_T.integrableOn) ?_
    (stronglyMeasurable_trajFiltration_of_prefixHist ht hf_meas).aestronglyMeasurable).symm
  intro S hS _
  rw [trajFiltration_of_le ht] at hS
  rcases hS with ⟨B, hB, rfl⟩
  have hpre1 : prefixHist t ht =
      (Prod.fst ∘ (histSnocEquiv A t).symm) ∘ prefixHist (t + 1) ht1 := by
    funext ω i
    simp only [Function.comp_apply, histSnocEquiv_symm_apply, Fin.init, prefixHist_apply]
    rfl
  have hlhs : ∫ ω in prefixHist t ht ⁻¹' B, f (prefixHist t ht ω) ∂μ =
      ∫ h in B, f h ∂(trajMeasure env alg t) := by
    rw [← setIntegral_map hB hf_meas.aestronglyMeasurable (measurable_prefixHist ht).aemeasurable,
      trajMeasure_map_prefixHist env alg ht]
  have hrhs : ∫ ω in prefixHist t ht ⁻¹' B, g (prefixHist (t + 1) ht1 ω) ∂μ =
      ∫ h in B, f h ∂(trajMeasure env alg t) := by
    have hset : prefixHist t ht ⁻¹' B =
        prefixHist (t + 1) ht1 ⁻¹' ((histSnocEquiv A t).symm ⁻¹' (B ×ˢ Set.univ)) := by
      ext ω
      simp [hpre1]
    have hmeasB' : MeasurableSet ((histSnocEquiv A t).symm ⁻¹' (B ×ˢ Set.univ)) :=
      (hB.prod MeasurableSet.univ).preimage (histSnocEquiv A t).symm.measurable
    rw [hset, ← setIntegral_map hmeasB' hg_meas.aestronglyMeasurable
      (measurable_prefixHist ht1).aemeasurable, trajMeasure_map_prefixHist env alg ht1,
      trajMeasure_succ,
      setIntegral_map hmeasB' hg_meas.aestronglyMeasurable
        (histSnocEquiv A t).measurable.aemeasurable]
    have hpre_eq : (histSnocEquiv A t) ⁻¹' ((histSnocEquiv A t).symm ⁻¹' (B ×ˢ Set.univ)) =
        B ×ˢ Set.univ := by
      ext p; simp
    rw [hpre_eq, Measure.setIntegral_compProd hB MeasurableSet.univ hgp_int.integrableOn]
    refine setIntegral_congr_ae hB (ae_of_all _ fun h _ ↦ ?_)
    rw [Measure.restrict_univ, hf_eq h]
  rw [hlhs, hrhs]

end TrajectoryFiltration

end Papers.arxiv_2603_02155
