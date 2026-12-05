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

public import Papers.arxiv_2603_02155.TrajectoryTheory
import PaperLib.InformationTheory.Entropy.Shannon
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Papers.arxiv_2603_02155.AuxiliaryLemmas

/-!
# High-Probability Optimistic Concentration Event (Section 4.1 & Appendix A.1)

This module formalizes Lemma 4.1 of `arXiv:2603.02155v1`:
- the empirical-mean concentration event $\mathcal{E}(\delta)$ across all prefixes $0 \le t \le T$
  and arms $a \in A$,
- optimism $\hat{r}_t(a) \ge r(a)$ and width $\hat{r}_t(a) - r(a) \le 2 b_t(a)$ on
  $\mathcal{E}(\delta)$,
- an explicit $[0, 1]$-bounded $1$-sub-Gaussian counterexample at $K = 1, T = 1, \delta = 3/4$
  showing that the two-sided event $\mathcal{E}(\delta)$ with bonus $\sqrt{2\log(TK/\delta)/(N_t
  \vee 1)}$ can have probability strictly less than $1 - \delta$, and
- the sharp optional-skipping exponential supermartingale bound
  $\mathbb{P}(\mathcal{E}(\delta)) \ge 1 - 2\delta$ (equivalently
  $\mathbb{P}(\mathcal{E}(\delta/2)) \ge 1 - \delta$).

## Main declarations

- `Papers.arxiv_2603_02155.optimisticEvent`: high-probability concentration event
  $\mathcal{E}(\delta)$.
- `Papers.arxiv_2603_02155.measurableSet_optimisticEvent`: measurability of
  `optimisticEvent env T δ`.
- `Papers.arxiv_2603_02155.optimistic_on_optimisticEvent`,
  `Papers.arxiv_2603_02155.sub_le_two_mul_ucbBonus_on_optimisticEvent`: pointwise optimism and
  estimation-error width on $\mathcal{E}(\delta)$.
- `Papers.arxiv_2603_02155.exists_counterexample_optimistic_lemma`: explicit one-arm
  counterexample to the unadjusted $1 - \delta$ bound.
- `Papers.arxiv_2603_02155.measureReal_optimisticEvent_ge_one_sub_two_delta`,
  `Papers.arxiv_2603_02155.measureReal_optimisticEvent_half_ge_one_sub_delta`: sharp
  $1 - 2\delta$ and $\delta/2$-calibrated $1 - \delta$ concentration bounds for $\mathcal{E}$.

## Source correspondence

- High-probability optimistic event (`\label{lem:optimistic}`, Lemma 4.1, `main.tex:322-329,
  651-659`): `optimisticEvent`, `measurableSet_optimisticEvent`, `optimistic_on_optimisticEvent`,
  `sub_le_two_mul_ucbBonus_on_optimisticEvent`, `exists_counterexample_optimistic_lemma`,
  `measureReal_optimisticEvent_ge_one_sub_two_delta`,
  `measureReal_optimisticEvent_half_ge_one_sub_delta`.

## Formalization Notes

- Lemma 4.1 defines $\mathcal{E}(\delta)$ with the two-sided absolute
  deviation $|\bar{r}_t(a) - r(a)| \le \sqrt{2\log(TK/\delta)/(N_t(a)\vee 1)}$, whose bonus uses
  the one-sided threshold $TK/\delta$ rather than $2TK/\delta$. Under $1$-sub-Gaussian noise this
  event holds with probability at least $1 - 2\delta$
  (`measureReal_optimisticEvent_ge_one_sub_two_delta`), whereas $1 - \delta$ can fail
  (`exists_counterexample_optimistic_lemma`); calibrating with $\delta/2$ restores $1 - \delta$
  (`measureReal_optimisticEvent_half_ge_one_sub_delta`). See `README.md#formalization-notes`.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2603_02155

private lemma exp_half_le_two : Real.exp (1 / 2 : ℝ) ≤ 2 := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  have hprod : Real.exp (1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ)) = 1 := by
    rw [← Real.exp_add]; norm_num
  have hmul : Real.exp (1 / 2 : ℝ) * (1 / 2 : ℝ) ≤ 1 := by
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  linarith

/-! ### High-probability optimistic event (`\label{lem:optimistic}`, Lemma 4.1) -/

/-- High-probability concentration event $\mathcal{E}(\delta)$ (`\label{lem:optimistic}`,
Lemma 4.1) on which every arm's empirical mean lies within its UCB exploration bonus $b_t(a)$
across all prefixes $0 \le t \le T$. -/
def optimisticEvent {A : Type*} [Fintype A] [DecidableEq A] (env : BanditEnv A) (T : ℕ)
    (δ : ℝ) : Set (Hist A T) :=
  {ω | ∀ (t : ℕ) (ht : t ≤ T) (a : A),
    |empiricalMeanHist a (prefixHist t ht ω) - env.mean a| ≤
      ucbBonusHist T δ a (prefixHist t ht ω)}

lemma optimisticEvent_def {A : Type*} [Fintype A] [DecidableEq A] (env : BanditEnv A) (T : ℕ)
    (δ : ℝ) :
    optimisticEvent env T δ =
      {ω | ∀ (t : ℕ) (ht : t ≤ T) (a : A),
        |empiricalMeanHist a (prefixHist t ht ω) - env.mean a| ≤
          ucbBonusHist T δ a (prefixHist t ht ω)} := by rfl

@[simp]
lemma mem_optimisticEvent_iff {A : Type*} [Fintype A] [DecidableEq A] (env : BanditEnv A) (T : ℕ)
    (δ : ℝ) (ω : Hist A T) :
    ω ∈ optimisticEvent env T δ ↔ ∀ (t : ℕ) (ht : t ≤ T) (a : A),
      |empiricalMeanHist a (prefixHist t ht ω) - env.mean a| ≤
        ucbBonusHist T δ a (prefixHist t ht ω) := Iff.rfl

private lemma measurable_pullCountHist_local {A : Type*} [DecidableEq A] [MeasurableSpace A]
    [MeasurableSingletonClass A] {t : ℕ} (a : A) :
    Measurable (pullCountHist a : Hist A t → ℕ) := by
  rw [show (pullCountHist a : Hist A t → ℕ) =
      fun h ↦ ∑ i : Fin t, if (h i).1 = a then 1 else 0 from funext (pullCountHist_def a)]
  refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
  exact Measurable.ite (measurable_fst.comp (measurable_pi_apply i) (measurableSet_singleton a))
    measurable_const measurable_const

private lemma measurable_rewardSumHist_local {A : Type*} [DecidableEq A] [MeasurableSpace A]
    [MeasurableSingletonClass A] {t : ℕ} (a : A) :
    Measurable (rewardSumHist a : Hist A t → ℝ) := by
  rw [show (rewardSumHist a : Hist A t → ℝ) =
      fun h ↦ ∑ i : Fin t, if (h i).1 = a then (h i).2 else 0 from funext (rewardSumHist_def a)]
  refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
  exact Measurable.ite (measurable_fst.comp (measurable_pi_apply i) (measurableSet_singleton a))
    (measurable_snd.comp (measurable_pi_apply i)) measurable_const

/-- Measurability of `optimisticEvent env T δ` on `Hist A T`. -/
theorem measurableSet_optimisticEvent {A : Type*} [Fintype A] [DecidableEq A] [MeasurableSpace A]
    [MeasurableSingletonClass A] (env : BanditEnv A) (T : ℕ) (δ : ℝ) :
    MeasurableSet (optimisticEvent env T δ) := by
  have heq : optimisticEvent env T δ =
      ⋂ (t : Fin (T + 1)), ⋂ (a : A),
        {ω : Hist A T |
          |empiricalMeanHist a (prefixHist t.1 (Nat.lt_succ_iff.mp t.2) ω) - env.mean a| ≤
            ucbBonusHist T δ a (prefixHist t.1 (Nat.lt_succ_iff.mp t.2) ω)} := by
    ext ω
    simp only [optimisticEvent_def, Set.mem_ofPred_eq, Set.mem_iInter]
    exact ⟨fun h t a ↦ h t.1 (Nat.lt_succ_iff.mp t.2) a,
      fun h t ht a ↦ h ⟨t, Nat.lt_succ_of_le ht⟩ a⟩
  rw [heq]
  refine MeasurableSet.iInter fun t ↦ MeasurableSet.iInter fun a ↦ ?_
  let ht : t.1 ≤ T := Nat.lt_succ_iff.mp t.2
  have hm_cnt : Measurable (fun h : Hist A t.1 ↦ ((max (pullCountHist a h) 1 : ℕ) : ℝ)) :=
    (measurable_of_countable (fun n : ℕ ↦ ((max n 1 : ℕ) : ℝ))).comp
      (measurable_pullCountHist_local a)
  have hm_emp : Measurable (empiricalMeanHist a : Hist A t.1 → ℝ) := by
    rw [show (empiricalMeanHist a : Hist A t.1 → ℝ) =
        fun h ↦ rewardSumHist a h / (max (pullCountHist a h) 1 : ℕ) from
      funext (empiricalMeanHist_def a)]
    exact (measurable_rewardSumHist_local a).div hm_cnt
  have hm_bon : Measurable (ucbBonusHist T δ a : Hist A t.1 → ℝ) := by
    rw [show (ucbBonusHist T δ a : Hist A t.1 → ℝ) =
        fun h ↦ Real.sqrt (2 * Real.log ((T : ℝ) * Fintype.card A / δ) /
          (max (pullCountHist a h) 1 : ℕ)) from funext (ucbBonusHist_def T δ a)]
    exact Real.continuous_sqrt.measurable.comp (measurable_const.div hm_cnt)
  exact measurableSet_le
    (continuous_abs.measurable.comp ((hm_emp.sub measurable_const).comp (measurable_prefixHist ht)))
    (hm_bon.comp (measurable_prefixHist ht))

/-- Optimism on `optimisticEvent`: for any $[0, 1]$-bounded environment, if $\omega \in
\mathcal{E}(\delta)$, then $r(a) \le \hat{r}_t(a)$ for every $t \le T$ and $a \in A$. -/
theorem optimistic_on_optimisticEvent {A : Type*} [Fintype A] [DecidableEq A]
    {env : BanditEnv A} (hbdd : env.IsBounded) {T : ℕ} {δ : ℝ} {ω : Hist A T}
    (hω : ω ∈ optimisticEvent env T δ) {t : ℕ} (ht : t ≤ T) (a : A) :
    env.mean a ≤ klUcbOptimisticReward T δ (prefixHist t ht ω) a := by
  rw [klUcbOptimisticReward_def]
  have habs := hω t ht a
  refine le_clampUnit_of_mem_Icc (env.isBounded_def.mp hbdd a) ?_
  linarith [(abs_le.mp habs).1]

/-- Estimation-error width bound on `optimisticEvent`: for any $[0, 1]$-bounded environment, if
$\omega \in \mathcal{E}(\delta)$, then $\hat{r}_t(a) - r(a) \le 2 b_t(a)$ for every $t \le T$ and
$a \in A$. -/
theorem sub_le_two_mul_ucbBonus_on_optimisticEvent {A : Type*} [Fintype A] [DecidableEq A]
    {env : BanditEnv A} (hbdd : env.IsBounded) {T : ℕ} {δ : ℝ} {ω : Hist A T}
    (hω : ω ∈ optimisticEvent env T δ) {t : ℕ} (ht : t ≤ T) (a : A) :
    klUcbOptimisticReward T δ (prefixHist t ht ω) a - env.mean a ≤
      2 * ucbBonusHist T δ a (prefixHist t ht ω) := by
  rw [klUcbOptimisticReward_def]
  have habs := abs_le.mp (hω t ht a)
  have hopt : env.mean a ≤
      empiricalMeanHist a (prefixHist t ht ω) + ucbBonusHist T δ a (prefixHist t ht ω) := by
    linarith [habs.1]
  have hclamp := clampUnit_sub_le_of_mem_Icc (env.isBounded_def.mp hbdd a) hopt
  linarith [habs.2]

/-! ### Counterexample to the unadjusted $1 - \delta$ bound in Lemma 4.1 -/

/-- Explicit one-arm counterexample (`A = Fin 1`, `T = 1`, `δ = 3/4`) with $[0, 1]$-bounded mean
$r(0) = 1/2$ and symmetric Rademacher $1$-sub-Gaussian noise $r_1 = 1/2 \pm 1$ showing that the
two-sided event $\{|\bar{r}_t(a) - r(a)| \le b_t(a)\}$ (both over $1 \le t \le T$ and over
$0 \le t \le T$) can have probability $0 < 1 - \delta$. -/
theorem exists_counterexample_optimistic_lemma :
    ∃ (env : BanditEnv (Fin 1)) (alg : BanditAlg (Fin 1)) (δ : ℝ),
      env.IsBounded ∧ δ ∈ Set.Ioo (0 : ℝ) 1 ∧
      (trajMeasure env alg 1).real
        {ω | ∀ (t : ℕ) (ht : 1 ≤ t ∧ t ≤ 1) (a : Fin 1),
          |empiricalMeanHist a (prefixHist t ht.2 ω) - env.mean a| ≤
            ucbBonusHist 1 δ a (prefixHist t ht.2 ω)} < 1 - δ ∧
      (trajMeasure env alg 1).real (optimisticEvent env 1 δ) < 1 - δ := by
  let g : Bool → ℝ := fun b ↦ if b then 3 / 2 else -1 / 2
  have hg_meas : Measurable g := measurable_of_countable g
  let μ0 : Measure Bool := (PMF.uniformFintype Bool).toMeasure
  have : IsProbabilityMeasure μ0 := PMF.toMeasure.isProbabilityMeasure _
  let ν : Measure ℝ := μ0.map g
  have : IsProbabilityMeasure ν :=
    ⟨by rw [Measure.map_apply hg_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hsubG : HasSubgaussianMGF (fun x : ℝ ↦ x - 1 / 2) 1 ν := by
    have hm_sub : Measurable (fun x : ℝ ↦ x - (1 / 2 : ℝ)) := measurable_id.sub measurable_const
    have hm : AEMeasurable (fun x : ℝ ↦ x - 1 / 2) ν := hm_sub.aemeasurable
    have hb : ∀ᵐ x ∂ν, x - 1 / 2 ∈ Set.Icc (-1 : ℝ) 1 := by
      rw [ae_iff]
      have hset : {x : ℝ | x - 1 / 2 ∉ Set.Icc (-1 : ℝ) 1} =
          ((fun x : ℝ ↦ x - 1 / 2) ⁻¹' Set.Icc (-1 : ℝ) 1)ᶜ := by rfl
      rw [hset, Measure.map_apply hg_meas (hm_sub measurableSet_Icc).compl]
      have hempty : g ⁻¹' ((fun x : ℝ ↦ x - 1 / 2) ⁻¹' Set.Icc (-1 : ℝ) 1)ᶜ = ∅ := by
        ext b; cases b <;> simp [g] <;> norm_num
      rw [hempty, measure_empty]
    have hc : ∫ x, (x - 1 / 2) ∂ν = 0 := by
      rw [integral_map hg_meas.aemeasurable hm_sub.aestronglyMeasurable,
        integral_fintype Integrable.of_finite]
      have htrue : μ0.real {true} = 1 / 2 := by
        rw [Measure.real, (PMF.uniformFintype Bool).toMeasure_apply_singleton true
          (measurableSet_singleton true), PMF.uniformFintype_apply]
        norm_num
      have hfalse : μ0.real {false} = 1 / 2 := by
        rw [Measure.real, (PMF.uniformFintype Bool).toMeasure_apply_singleton false
          (measurableSet_singleton false), PMF.uniformFintype_apply]
        norm_num
      rw [Fintype.sum_bool, htrue, hfalse]
      simp [g]
      norm_num
    have hsg := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero hm hb hc
    have hnorm : ((‖(1 : ℝ) - (-1 : ℝ)‖₊ / 2) ^ 2 : ℝ≥0) = 1 := by
      ext; push_cast; norm_num
    rwa [hnorm] at hsg
  let env : BanditEnv (Fin 1) :=
    { mean := fun _ ↦ 1 / 2
      rewardLaw := fun _ ↦ ν
      isProb := fun _ ↦ inferInstance
      subgaussian := fun _ ↦ hsubG }
  let alg : BanditAlg (Fin 1) := constBanditAlg (PMF.uniformFintype (Fin 1))
  let δ : ℝ := 3 / 4
  have hbonus_lt : ∀ ω : Hist (Fin 1) 1, ucbBonusHist 1 δ 0 ω < 1 := by
    intro ω
    have hp : pullCountHist (0 : Fin 1) ω = 1 := by
      rw [pullCountHist_def, Fin.sum_univ_one]
      have h0 : (ω 0).1 = 0 := Subsingleton.elim _ _
      simp [h0]
    rw [ucbBonusHist_def, hp]
    have h43 : (4 / 3 : ℝ) < Real.exp (1 / 2) := by
      have h32 : (3 / 2 : ℝ) ≤ Real.exp (1 / 2) := by
        linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
      linarith
    have hlog_pos : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
    have hlog : Real.log (4 / 3 : ℝ) < 1 / 2 :=
      (Real.log_lt_log (by norm_num) h43).trans_eq (Real.log_exp _)
    have harg :
        (2 * Real.log (((1 : ℕ) : ℝ) * Fintype.card (Fin 1) / δ) / (max 1 1 : ℕ)) < 1 := by
      simp only [Fintype.card_fin, Nat.cast_one, mul_one, max_self, div_one, δ]
      have hrew : (1 : ℝ) / (3 / 4 : ℝ) = 4 / 3 := by norm_num
      rw [hrew]
      linarith
    have harg_pos :
        0 < (2 * Real.log (((1 : ℕ) : ℝ) * Fintype.card (Fin 1) / δ) / (max 1 1 : ℕ)) := by
      simp only [Fintype.card_fin, Nat.cast_one, mul_one, max_self, div_one, δ]
      have hrew : (1 : ℝ) / (3 / 4 : ℝ) = 4 / 3 := by norm_num
      rw [hrew]
      linarith
    exact (Real.sqrt_lt_sqrt harg_pos.le harg).trans_eq Real.sqrt_one
  let E₁ : Set (Hist (Fin 1) 1) :=
    {ω | ∀ (t : ℕ) (ht : 1 ≤ t ∧ t ≤ 1) (a : Fin 1),
      |empiricalMeanHist a (prefixHist t ht.2 ω) - env.mean a| ≤
        ucbBonusHist 1 δ a (prefixHist t ht.2 ω)}
  let Bad : Set (Hist (Fin 1) 1) := {ω | |(ω 0).2 - 1 / 2| < 1}
  have hsub1 : E₁ ⊆ Bad := by
    intro ω hω
    have h1 := hω 1 ⟨le_rfl, le_rfl⟩ 0
    rw [prefixHist_rfl] at h1
    have hp : pullCountHist (0 : Fin 1) ω = 1 := by
      rw [pullCountHist_def, Fin.sum_univ_one]
      have h0 : (ω 0).1 = 0 := Subsingleton.elim _ _
      simp [h0]
    have hr : rewardSumHist (0 : Fin 1) ω = (ω 0).2 := by
      rw [rewardSumHist_def, Fin.sum_univ_one]
      have h0 : (ω 0).1 = 0 := Subsingleton.elim _ _
      simp [h0]
    rw [empiricalMeanHist_def, hp, hr] at h1
    simp only [max_self, Nat.cast_one, div_one, env] at h1
    exact h1.trans_lt (hbonus_lt ω)
  have hBad_zero : (trajMeasure env alg 1) Bad = 0 := by
    have hBad_meas : MeasurableSet Bad :=
      measurableSet_lt
        (continuous_abs.measurable.comp
          ((measurable_snd.comp (measurable_pi_apply 0)).sub measurable_const))
        measurable_const
    rw [trajMeasure_succ, Measure.map_apply (histSnocEquiv (Fin 1) 0).measurable hBad_meas]
    let S : Set ℝ := {r : ℝ | |r - 1 / 2| < 1}
    have hS_meas : MeasurableSet S :=
      measurableSet_lt (continuous_abs.measurable.comp (measurable_id.sub measurable_const))
        measurable_const
    have hpre : (histSnocEquiv (Fin 1) 0) ⁻¹' Bad = Set.univ ×ˢ (Set.univ ×ˢ S) := by
      ext p
      rcases p with ⟨h, a, r⟩
      have hsnoc : @Fin.snoc 0 (fun _ ↦ Fin 1 × ℝ) h (a, r) 0 = (a, r) :=
        @Fin.snoc_last 0 (fun _ ↦ Fin 1 × ℝ) (a, r) h
      simp [Bad, S, hsnoc]
    rw [hpre, Measure.compProd_apply (MeasurableSet.univ.prod (MeasurableSet.univ.prod hS_meas))]
    have hνS : ν S = 0 := by
      rw [Measure.map_apply hg_meas hS_meas]
      have hempty : g ⁻¹' S = ∅ := by
        ext b; cases b <;> simp [g, S] <;> norm_num
      simp [hempty]
    have hkern0 : ∀ h : Hist (Fin 1) 0, stepKernel env alg 0 h (Set.univ ×ˢ S) = 0 := by
      intro h
      rw [stepKernel_apply, Measure.compProd_apply (MeasurableSet.univ.prod hS_meas)]
      simp [rewardKernel_apply, env, hνS]
    simp [hkern0]
  have hE1_zero : (trajMeasure env alg 1).real E₁ = 0 := by
    rw [Measure.real, measure_mono_null hsub1 hBad_zero, ENNReal.toReal_zero]
  have hsub0 : optimisticEvent env 1 δ ⊆ E₁ := fun ω hω t ht a ↦ hω t ht.2 a
  have hopt_zero : (trajMeasure env alg 1).real (optimisticEvent env 1 δ) = 0 := by
    rw [Measure.real, measure_mono_null (hsub0.trans hsub1) hBad_zero, ENNReal.toReal_zero]
  refine ⟨env, alg, δ, env.isBounded_def.mpr fun _ ↦ by dsimp [env]; constructor <;> norm_num,
    by dsimp [δ]; constructor <;> norm_num, ?_, ?_⟩
  · change (trajMeasure env alg 1).real E₁ < 1 - δ
    rw [hE1_zero]; dsimp [δ]; norm_num
  · rw [hopt_zero]; dsimp [δ]; norm_num

/-! ### Sharp $1 - 2\delta$ concentration bound for `optimisticEvent` -/

section OptimisticConcentration

private noncomputable def expTiltHist {A : Type*} [DecidableEq A] (env : BanditEnv A) (a : A)
    (s : ℕ) (lam : ℝ) : ∀ {m : ℕ}, Hist A m → ℝ
  | 0, _ => 1
  | m + 1, ω =>
      let h : Hist A m := @Fin.init m (fun _ ↦ A × ℝ) ω
      let z : A × ℝ := ω (Fin.last m)
      expTiltHist env a s lam h *
        if z.1 = a ∧ pullCountHist a h < s then
          Real.exp (lam * (z.2 - env.mean a) - lam ^ 2 / 2)
        else 1

private lemma expTiltHist_nonneg {A : Type*} [DecidableEq A] (env : BanditEnv A) (a : A)
    (s : ℕ) (lam : ℝ) : ∀ {m : ℕ} (ω : Hist A m), 0 ≤ expTiltHist env a s lam ω
  | 0, _ => zero_le_one
  | m + 1, ω => by
      simp only [expTiltHist]
      refine mul_nonneg (expTiltHist_nonneg env a s lam _) ?_
      split_ifs
      · exact Real.exp_nonneg _
      · exact zero_le_one

private lemma expTiltHist_snoc {A : Type*} [DecidableEq A] (env : BanditEnv A) (a : A)
    (s : ℕ) (lam : ℝ) {m : ℕ} (h : Hist A m) (z : A × ℝ) :
    expTiltHist env a s lam (@Fin.snoc m (fun _ ↦ A × ℝ) h z) =
      expTiltHist env a s lam h *
        if z.1 = a ∧ pullCountHist a h < s then
          Real.exp (lam * (z.2 - env.mean a) - lam ^ 2 / 2)
        else 1 := by
  simp only [expTiltHist, @Fin.init_snoc m (fun _ ↦ A × ℝ) z h,
    @Fin.snoc_last m (fun _ ↦ A × ℝ) z h]

private lemma measurable_expTiltHist {A : Type*} [DecidableEq A] [MeasurableSpace A]
    [MeasurableSingletonClass A] (env : BanditEnv A) (a : A) (s : ℕ) (lam : ℝ) :
    ∀ {m : ℕ}, Measurable (expTiltHist env a s lam : Hist A m → ℝ)
  | 0 => measurable_const
  | m + 1 => by
      simp only [expTiltHist]
      have hm_init : Measurable (fun ω : Hist A (m + 1) ↦ @Fin.init m (fun _ ↦ A × ℝ) ω) :=
        Measurable.of_eval fun j ↦ measurable_pi_apply j.castSucc
      have hm_last : Measurable (fun ω : Hist A (m + 1) ↦ ω (Fin.last m)) :=
        measurable_pi_apply (Fin.last m)
      have hm_cond : MeasurableSet {ω : Hist A (m + 1) |
          (ω (Fin.last m)).1 = a ∧ pullCountHist a (@Fin.init m (fun _ ↦ A × ℝ) ω) < s} := by
        have h1 : MeasurableSet {ω : Hist A (m + 1) | (ω (Fin.last m)).1 = a} := by
          change MeasurableSet ((fun ω : Hist A (m + 1) ↦ (ω (Fin.last m)).1) ⁻¹' {a})
          exact (measurable_fst.comp hm_last) (measurableSet_singleton a)
        exact h1.inter (measurableSet_lt ((measurable_pullCountHist_local a).comp hm_init)
          measurable_const)
      have hm_exp : Measurable (fun ω : Hist A (m + 1) ↦
          Real.exp (lam * ((ω (Fin.last m)).2 - env.mean a) - lam ^ 2 / 2)) :=
        Real.continuous_exp.measurable.comp
          ((measurable_const.mul ((measurable_snd.comp hm_last).sub measurable_const)).sub
            measurable_const)
      exact ((measurable_expTiltHist env a s lam).comp hm_init).mul
        (Measurable.ite hm_cond hm_exp measurable_const)

private lemma pullCountHist_prefixHist_mono {A : Type*} [DecidableEq A] (a : A) :
    ∀ {m : ℕ} {t : ℕ} (ht : t ≤ m) (ω : Hist A m),
      pullCountHist a (prefixHist t ht ω) ≤ pullCountHist a ω
  | 0, t, ht, ω => by
      obtain rfl : t = 0 := Nat.eq_zero_of_le_zero ht
      simp
  | m + 1, t, ht, ω => by
      rcases Nat.of_le_succ ht with htm | rfl
      · have hsnoc := (@Fin.snoc_init_self m (fun _ ↦ A × ℝ) ω).symm
        have hpre : prefixHist t ht ω =
            prefixHist t htm (@Fin.init m (fun _ ↦ A × ℝ) ω) := by
          funext i
          rw [prefixHist_apply, prefixHist_apply]
          exact (@Fin.snoc_castSucc m (fun _ ↦ A × ℝ) (ω (Fin.last m))
            (@Fin.init m (fun _ ↦ A × ℝ) ω) (Fin.castLE htm i)).symm.trans (by rw [← hsnoc]; rfl)
        rw [hpre]
        refine (pullCountHist_prefixHist_mono a htm _).trans ?_
        conv_rhs => rw [hsnoc, pullCountHist_snoc]
        exact Nat.le_add_right _ _
      · rw [prefixHist_rfl]

private lemma expTiltHist_of_pullCount_le {A : Type*} [DecidableEq A] (env : BanditEnv A)
    (a : A) (s : ℕ) (lam : ℝ) :
    ∀ {m : ℕ} (ω : Hist A m), pullCountHist a ω ≤ s →
      expTiltHist env a s lam ω =
        Real.exp (lam * (rewardSumHist a ω - (pullCountHist a ω : ℝ) * env.mean a) -
          (pullCountHist a ω : ℝ) * (lam ^ 2 / 2))
  | 0, ω, _ => by simp [expTiltHist]
  | m + 1, ω, hle => by
      let h : Hist A m := @Fin.init m (fun _ ↦ A × ℝ) ω
      let z : A × ℝ := ω (Fin.last m)
      have hω : ω = @Fin.snoc m (fun _ ↦ A × ℝ) h z :=
        (@Fin.snoc_init_self m (fun _ ↦ A × ℝ) ω).symm
      have hp_eq : pullCountHist a ω = pullCountHist a h + if z.1 = a then 1 else 0 := by
        conv_lhs => rw [hω]
        exact pullCountHist_snoc a h z
      have hr_eq : rewardSumHist a ω = rewardSumHist a h + if z.1 = a then z.2 else 0 := by
        conv_lhs => rw [hω]
        exact rewardSumHist_snoc a h z
      have hh_le : pullCountHist a h ≤ s := by omega
      have ih := expTiltHist_of_pullCount_le env a s lam h hh_le
      conv_lhs => rw [hω]
      rw [expTiltHist_snoc, ih, hp_eq, hr_eq]
      by_cases hza : z.1 = a
      · have hlt : pullCountHist a h < s := by
          simp only [hza, ↓reduceIte] at hp_eq
          omega
        simp only [hza, hlt, and_self, ↓reduceIte, Nat.cast_add, Nat.cast_one, ← Real.exp_add]
        congr 1; ring
      · simp [hza]

private lemma expTiltHist_eq_prefix_of_ge {A : Type*} [DecidableEq A] (env : BanditEnv A)
    (a : A) (s : ℕ) (lam : ℝ) :
    ∀ {m t : ℕ} (ht : t ≤ m) (ω : Hist A m),
      s ≤ pullCountHist a (prefixHist t ht ω) →
      expTiltHist env a s lam ω = expTiltHist env a s lam (prefixHist t ht ω)
  | m, t, ht, ω, hge => by
      induction m with
      | zero =>
        obtain rfl : t = 0 := Nat.eq_zero_of_le_zero ht
        rw [prefixHist_rfl]
      | succ k ih =>
        rcases Nat.of_le_succ ht with htk | rfl
        · let h : Hist A k := @Fin.init k (fun _ ↦ A × ℝ) ω
          let z : A × ℝ := ω (Fin.last k)
          have hω : ω = @Fin.snoc k (fun _ ↦ A × ℝ) h z :=
            (@Fin.snoc_init_self k (fun _ ↦ A × ℝ) ω).symm
          have hpre : prefixHist t ht ω = prefixHist t htk h := by
            conv_lhs => rw [hω]
            exact prefixHist_snoc htk h z
          rw [hpre] at hge ⊢
          have hs_le_h : s ≤ pullCountHist a h :=
            hge.trans (pullCountHist_prefixHist_mono a htk h)
          have hnot_lt : ¬ pullCountHist a h < s := not_lt_of_ge hs_le_h
          conv_lhs => rw [hω]
          rw [expTiltHist_snoc]
          simp only [hnot_lt, and_false, ↓reduceIte, mul_one]
          exact ih htk h hge
        · rw [prefixHist_rfl]

private lemma lintegral_ofReal_expTiltHist_le_one {A : Type*} [Fintype A] [DecidableEq A]
    [MeasurableSpace A] [MeasurableSingletonClass A] (env : BanditEnv A) (alg : BanditAlg A)
    (a : A) (s : ℕ) (lam : ℝ) :
    ∀ m : ℕ, ∫⁻ ω, ENNReal.ofReal (expTiltHist env a s lam ω) ∂(trajMeasure env alg m) ≤ 1
  | 0 => by simp [expTiltHist]
  | m + 1 => by
      have hm_next : Measurable (fun ω : Hist A (m + 1) ↦
          ENNReal.ofReal (expTiltHist env a s lam ω)) :=
        ENNReal.measurable_ofReal.comp (measurable_expTiltHist env a s lam (m := m + 1))
      rw [trajMeasure_succ,
        lintegral_map hm_next (histSnocEquiv A m).measurable,
        Measure.lintegral_compProd
          (f := fun p ↦ ENNReal.ofReal (expTiltHist env a s lam (histSnocEquiv A m p)))
          (hm_next.comp (histSnocEquiv A m).measurable)]
      have hstep : ∀ h : Hist A m,
          ∫⁻ z, ENNReal.ofReal (expTiltHist env a s lam (histSnocEquiv A m (h, z)))
            ∂(stepKernel env alg m h) ≤
            ENNReal.ofReal (expTiltHist env a s lam h) := by
        intro h
        let u : A × ℝ → ℝ := fun z ↦
          if z.1 = a ∧ pullCountHist a h < s then
            Real.exp (lam * (z.2 - env.mean a) - lam ^ 2 / 2)
          else 1
        have hu_nn : ∀ z, 0 ≤ u z := fun z ↦ by
          dsimp [u]; split_ifs
          · exact Real.exp_nonneg _
          · exact zero_le_one
        have hu_meas : Measurable u := by
          by_cases hlt : pullCountHist a h < s
          · have hrew_u : u = fun z : A × ℝ ↦
                if z.1 = a then Real.exp (lam * (z.2 - env.mean a) - lam ^ 2 / 2) else 1 := by
              funext z; simp [u, hlt]
            rw [hrew_u]
            have h1 : MeasurableSet {z : A × ℝ | z.1 = a} := by
              change MeasurableSet (Prod.fst ⁻¹' {a})
              exact measurable_fst (measurableSet_singleton a)
            refine Measurable.ite h1 ?_ measurable_const
            exact Real.continuous_exp.measurable.comp
              ((measurable_const.mul (measurable_snd.sub measurable_const)).sub measurable_const)
          · have hrew_u : u = fun _ ↦ 1 := by funext z; simp [u, hlt]
            rw [hrew_u]; exact measurable_const
        have hu_int_arm : ∀ b : A, Integrable (fun r : ℝ ↦ u (b, r)) (env.rewardLaw b) := by
          intro b
          dsimp [u]
          by_cases hcond : b = a ∧ pullCountHist a h < s
          · simp only [hcond, and_self, ↓reduceIte]
            rcases hcond with ⟨rfl, _⟩
            have hrew : (fun r : ℝ ↦ Real.exp (lam * (r - env.mean b) - lam ^ 2 / 2)) =
                fun r ↦ Real.exp (lam * (r - env.mean b)) * Real.exp (-(lam ^ 2 / 2)) := by
              funext r; rw [← Real.exp_add]; congr 1
            rw [hrew]
            exact ((env.subgaussian b).integrable_exp_mul lam).mul_const _
          · simp only [hcond, ↓reduceIte]
            exact integrable_const 1
        have : IsProbabilityMeasure (alg.policy m h).toMeasure :=
          PMF.toMeasure.isProbabilityMeasure _
        have hu_int_kern : Integrable u (stepKernel env alg m h) := by
          rw [stepKernel_apply, Measure.integrable_compProd_iff hu_meas.aestronglyMeasurable]
          exact ⟨ae_of_all _ fun b ↦ by simpa [rewardKernel_apply] using hu_int_arm b,
            Integrable.of_finite⟩
        have hrew : ∀ z : A × ℝ,
            ENNReal.ofReal (expTiltHist env a s lam (histSnocEquiv A m (h, z))) =
              ENNReal.ofReal (expTiltHist env a s lam h) * ENNReal.ofReal (u z) := by
          intro z
          rw [histSnocEquiv_apply, expTiltHist_snoc,
            ENNReal.ofReal_mul (expTiltHist_nonneg env a s lam h)]
        simp_rw [hrew]
        rw [lintegral_const_mul (f := fun z ↦ ENNReal.ofReal (u z)) _
            (ENNReal.measurable_ofReal.comp hu_meas),
          ← ofReal_integral_eq_lintegral_ofReal hu_int_kern (ae_of_all _ hu_nn)]
        have hint_le : ∫ z, u z ∂(stepKernel env alg m h) ≤ 1 := by
          rw [integral_stepKernel env alg m h hu_meas hu_int_arm]
          calc ∑ b : A, (alg.policy m h b).toReal * ∫ r, u (b, r) ∂(env.rewardLaw b)
              ≤ ∑ b : A, (alg.policy m h b).toReal * 1 := by
                refine Finset.sum_le_sum fun b _ ↦
                  mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
                dsimp [u]
                by_cases hcond : b = a ∧ pullCountHist a h < s
                · simp only [hcond, and_self, ↓reduceIte]
                  rcases hcond with ⟨rfl, _⟩
                  have hexp_rew :
                      (fun r : ℝ ↦ Real.exp (lam * (r - env.mean b) - lam ^ 2 / 2)) =
                      fun r ↦ Real.exp (lam * (r - env.mean b)) * Real.exp (-(lam ^ 2 / 2)) := by
                    funext r; rw [← Real.exp_add]; congr 1
                  rw [hexp_rew, integral_mul_const, ← mgf]
                  calc mgf (fun r ↦ r - env.mean b) (env.rewardLaw b) lam *
                          Real.exp (-(lam ^ 2 / 2))
                      ≤ Real.exp ((1 : ℝ≥0) * lam ^ 2 / 2) * Real.exp (-(lam ^ 2 / 2)) :=
                        mul_le_mul_of_nonneg_right ((env.subgaussian b).mgf_le lam)
                          (Real.exp_nonneg _)
                    _ = 1 := by
                        rw [← Real.exp_add]; push_cast
                        rw [show 1 * lam ^ 2 / 2 + -(lam ^ 2 / 2) = 0 by ring, Real.exp_zero]
                · simp [hcond]
            _ = 1 := by simp [sum_toReal_pmf]
        calc ENNReal.ofReal (expTiltHist env a s lam h) *
                ENNReal.ofReal (∫ z, u z ∂(stepKernel env alg m h))
            ≤ ENNReal.ofReal (expTiltHist env a s lam h) * ENNReal.ofReal 1 :=
              mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hint_le) zero_le
          _ = ENNReal.ofReal (expTiltHist env a s lam h) := by simp
      exact (lintegral_mono hstep).trans (lintegral_ofReal_expTiltHist_le_one env alg a s lam m)

private lemma rewardSumHist_eq_zero_of_pullCountHist_eq_zero {A : Type*} [DecidableEq A] {t : ℕ}
    {a : A} {h : Hist A t} (hp : pullCountHist a h = 0) :
    rewardSumHist a h = 0 := by
  rw [pullCountHist_def] at hp
  have hall : ∀ i ∈ (Finset.univ : Finset (Fin t)), (if (h i).1 = a then 1 else 0) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ Nat.zero_le _).mp hp
  rw [rewardSumHist_def]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hi0 := hall i hi
  by_cases hia : (h i).1 = a <;> simp_all

/-- **Sharp Lemma 4.1**: for every $[0, 1]$-bounded $1$-sub-Gaussian
bandit environment `env`, measurable algorithm `alg`, horizon $T \ge 1$, and $\delta > 0$,
$\mathbb{P}_{r, \mathrm{Alg}}(\mathcal{E}(\delta)) \ge 1 - 2\delta$. -/
theorem measureReal_optimisticEvent_ge_one_sub_two_delta {A : Type*} [Fintype A] [DecidableEq A]
    [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A] (env : BanditEnv A)
    (hbdd : env.IsBounded) (alg : BanditAlg A) {T : ℕ} (hT : 1 ≤ T) {δ : ℝ} (hδ : 0 < δ) :
    1 - 2 * δ ≤ (trajMeasure env alg T).real (optimisticEvent env T δ) := by
  by_cases hδ_half : 1 / 2 ≤ δ
  · linarith [measureReal_nonneg (μ := trajMeasure env alg T) (s := optimisticEvent env T δ)]
  have hδ_lt : δ < 1 / 2 := lt_of_not_ge hδ_half
  let K : ℕ := Fintype.card A
  have hK_pos : 0 < K := Fintype.card_pos
  have hTK_ge1 : (1 : ℝ) ≤ (T : ℝ) * K := by
    have hT1 : (1 : ℝ) ≤ T := Nat.one_le_cast.mpr hT
    have hK1 : (1 : ℝ) ≤ K := Nat.one_le_cast.mpr hK_pos
    nlinarith
  let M_thr : ℝ := (T : ℝ) * K / δ
  have hM_gt2 : 2 < M_thr := by
    dsimp [M_thr]
    rw [lt_div_iff₀ hδ]
    linarith
  have hM_pos : 0 < M_thr := by linarith
  let L : ℝ := Real.log M_thr
  have hL_gt_half : 1 / 2 < L := by
    dsimp [L]
    exact (Real.log_exp (1 / 2)).symm.trans_lt
      (Real.log_lt_log (Real.exp_pos _) (exp_half_le_two.trans_lt hM_gt2))
  have hL_pos : 0 < L := by linarith
  let μ := trajMeasure env alg T
  let lamOf : ℕ → Bool → ℝ := fun s σ ↦
    (if σ then (1 : ℝ) else -1) * Real.sqrt (2 * L / (s : ℝ))
  let badSet : A → ℕ → Bool → Set (Hist A T) := fun a s σ ↦
    {ω | M_thr ≤ expTiltHist env a s (lamOf s σ) ω}
  have hbad_prob : ∀ (a : A) (s : ℕ) (σ : Bool), μ.real (badSet a s σ) ≤ δ / ((T : ℝ) * K) := by
    intro a s σ
    have hset_eq : badSet a s σ =
        {ω : Hist A T | ENNReal.ofReal M_thr ≤
          ENNReal.ofReal (expTiltHist env a s (lamOf s σ) ω)} := by
      ext ω
      simp only [badSet, Set.mem_ofPred_eq]
      exact (ENNReal.ofReal_le_ofReal_iff (expTiltHist_nonneg env a s (lamOf s σ) ω)).symm
    have hmarkov := mul_meas_ge_le_lintegral (μ := μ)
      (ENNReal.measurable_ofReal.comp (measurable_expTiltHist env a s (lamOf s σ) (m := T)))
      (ENNReal.ofReal M_thr)
    dsimp only [Function.comp_def] at hmarkov
    rw [← hset_eq] at hmarkov
    have hle1 : ENNReal.ofReal M_thr * μ (badSet a s σ) ≤ 1 :=
      hmarkov.trans (lintegral_ofReal_expTiltHist_le_one env alg a s (lamOf s σ) T)
    have hreal := ENNReal.toReal_mono ENNReal.one_ne_top hle1
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM_pos.le, ENNReal.toReal_one,
      ← Measure.real] at hreal
    have hdiv : μ.real (badSet a s σ) ≤ 1 / M_thr := by
      rw [le_div_iff₀ hM_pos, mul_comm]
      exact hreal
    refine hdiv.trans_eq ?_
    dsimp [M_thr]
    field_simp [hδ.ne', (show (0 : ℝ) < (T : ℝ) * K by linarith).ne']
  have hcompl_sub : (optimisticEvent env T δ)ᶜ ⊆
      ⋃ a : A, ⋃ s ∈ Finset.Icc 1 T, ⋃ σ : Bool, badSet a s σ := by
    intro ω hω
    simp only [optimisticEvent_def, Set.mem_compl_iff, Set.mem_ofPred_eq] at hω
    rcases not_forall.mp hω with ⟨t, ht1⟩
    rcases not_forall.mp ht1 with ⟨ht, ht2⟩
    rcases not_forall.mp ht2 with ⟨a, hnot_le⟩
    have hgt : ucbBonusHist T δ a (prefixHist t ht ω) <
        |empiricalMeanHist a (prefixHist t ht ω) - env.mean a| := lt_of_not_ge hnot_le
    let h := prefixHist t ht ω
    let s := pullCountHist a h
    rcases Nat.eq_zero_or_pos s with hs0 | hs_pos
    · exfalso
      have ha_Icc := env.isBounded_def.mp hbdd a
      have hr0 : rewardSumHist a h = 0 := rewardSumHist_eq_zero_of_pullCountHist_eq_zero hs0
      have hemp0 : empiricalMeanHist a h = 0 := by simp [empiricalMeanHist_def, hr0]
      have habs_le1 : |empiricalMeanHist a h - env.mean a| ≤ 1 := by
        rw [hemp0, zero_sub, abs_neg, abs_of_nonneg ha_Icc.1]
        exact ha_Icc.2
      have hbon_gt1 : 1 < ucbBonusHist T δ a h := by
        rw [ucbBonusHist_def]
        change 1 < Real.sqrt (2 * L / (max s 1 : ℕ))
        rw [hs0]
        simp only [Nat.zero_max, Nat.cast_one, div_one]
        exact Real.sqrt_one.symm.trans_lt (Real.sqrt_lt_sqrt zero_le_one (by linarith))
      linarith
    · have hs_le_T : s ≤ T := (pullCountHist_le a h).trans ht
      have hs_mem : s ∈ Finset.Icc 1 T := Finset.mem_Icc.mpr ⟨hs_pos, hs_le_T⟩
      have hs_real_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs_pos
      have hmax_eq : max s 1 = s := max_eq_left hs_pos
      let D : ℝ := rewardSumHist a h - (s : ℝ) * env.mean a
      have hemp_diff : empiricalMeanHist a h - env.mean a = D / (s : ℝ) := by
        rw [empiricalMeanHist_def]
        change rewardSumHist a h / (max s 1 : ℕ) - env.mean a = D / (s : ℝ)
        rw [hmax_eq]
        dsimp [D]
        field_simp [hs_real_pos.ne']
      have hbon_eq : ucbBonusHist T δ a h = Real.sqrt (2 * L / (s : ℝ)) := by
        rw [ucbBonusHist_def]
        change Real.sqrt (2 * L / (max s 1 : ℕ)) = _
        rw [hmax_eq]
      rw [hemp_diff, hbon_eq, abs_div, abs_of_pos hs_real_pos, lt_div_iff₀ hs_real_pos] at hgt
      let σ : Bool := decide (0 ≤ D)
      have hsign_D : (if σ then (1 : ℝ) else -1) * D = |D| := by
        by_cases hD : 0 ≤ D
        · simp [σ, hD, abs_of_nonneg hD]
        · have hD' : D < 0 := lt_of_not_ge hD
          simp [σ, hD, abs_of_neg hD']
      have hsign_sq : (if σ then (1 : ℝ) else -1) ^ 2 = 1 := by
        cases σ <;> norm_num
      let lam := lamOf s σ
      have hlam_sq : (s : ℝ) * (lam ^ 2 / 2) = L := by
        dsimp [lam, lamOf]
        rw [mul_pow, hsign_sq, one_mul, Real.sq_sqrt (by positivity)]
        field_simp [hs_real_pos.ne']
      have hlam_D : 2 * L ≤ lam * D := by
        have h1 : lam * D = Real.sqrt (2 * L / (s : ℝ)) * |D| := by
          dsimp [lam, lamOf]
          rw [← hsign_D]; ring
        rw [h1]
        calc 2 * L = Real.sqrt (2 * L / (s : ℝ)) * (Real.sqrt (2 * L / (s : ℝ)) * (s : ℝ)) := by
              have hsq : Real.sqrt (2 * L / (s : ℝ)) * Real.sqrt (2 * L / (s : ℝ)) =
                  2 * L / (s : ℝ) := Real.mul_self_sqrt (by positivity)
              calc 2 * L = (2 * L / (s : ℝ)) * (s : ℝ) := by field_simp [hs_real_pos.ne']
                _ = Real.sqrt (2 * L / (s : ℝ)) * (Real.sqrt (2 * L / (s : ℝ)) * (s : ℝ)) := by
                    rw [← mul_assoc, hsq]
          _ ≤ Real.sqrt (2 * L / (s : ℝ)) * |D| :=
              mul_le_mul_of_nonneg_left hgt.le (Real.sqrt_nonneg _)
      have hZ_eq : expTiltHist env a s lam ω = Real.exp (lam * D - (s : ℝ) * (lam ^ 2 / 2)) := by
        rw [expTiltHist_eq_prefix_of_ge env a s lam ht ω (le_of_eq rfl),
          expTiltHist_of_pullCount_le env a s lam h le_rfl]
      simp only [Set.mem_iUnion, exists_prop]
      refine ⟨a, s, hs_mem, σ, ?_⟩
      change M_thr ≤ expTiltHist env a s lam ω
      rw [hZ_eq]
      calc M_thr = Real.exp L := (Real.exp_log hM_pos).symm
        _ ≤ Real.exp (lam * D - (s : ℝ) * (lam ^ 2 / 2)) :=
            Real.exp_le_exp.mpr (by linarith)
  have hunion : μ.real ((optimisticEvent env T δ)ᶜ) ≤ 2 * δ := by
    calc μ.real ((optimisticEvent env T δ)ᶜ)
        ≤ μ.real (⋃ a : A, ⋃ s ∈ Finset.Icc 1 T, ⋃ σ : Bool, badSet a s σ) :=
          measureReal_mono hcompl_sub
      _ ≤ ∑ a : A, μ.real (⋃ s ∈ Finset.Icc 1 T, ⋃ σ : Bool, badSet a s σ) :=
          measureReal_iUnion_fintype_le _
      _ ≤ ∑ a : A, ∑ s ∈ Finset.Icc 1 T, ∑ σ : Bool, μ.real (badSet a s σ) := by
          refine Finset.sum_le_sum fun a _ ↦ ?_
          exact (measureReal_biUnion_finset_le _ _).trans
            (Finset.sum_le_sum fun s _ ↦ measureReal_iUnion_fintype_le _)
      _ ≤ ∑ _a : A, ∑ _s ∈ Finset.Icc 1 T, ∑ _σ : Bool, (δ / ((T : ℝ) * K)) :=
          Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun s _ ↦
            Finset.sum_le_sum fun σ _ ↦ hbad_prob a s σ
      _ = 2 * δ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_bool, Nat.card_Icc,
            nsmul_eq_mul]
          have hcard : T + 1 - 1 = T := Nat.add_sub_cancel T 1
          rw [hcard]
          change (K : ℝ) * ((T : ℝ) * ((2 : ℕ) * (δ / ((T : ℝ) * K)))) = 2 * δ
          push_cast
          field_simp [(show (0 : ℝ) < (T : ℝ) * K by linarith).ne']
  rw [probReal_compl_eq_one_sub (measurableSet_optimisticEvent env T δ)] at hunion
  linarith

/-- Calibrated $1 - \delta$ bound for $\mathcal{E}(\delta / 2)$: for every $[0, 1]$-bounded
$1$-sub-Gaussian bandit environment `env`, algorithm `alg`, $T \ge 1$, and $\delta > 0$,
$\mathbb{P}_{r, \mathrm{Alg}}(\mathcal{E}(\delta / 2)) \ge 1 - \delta$. -/
theorem measureReal_optimisticEvent_half_ge_one_sub_delta {A : Type*} [Fintype A] [DecidableEq A]
    [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A] (env : BanditEnv A)
    (hbdd : env.IsBounded) (alg : BanditAlg A) {T : ℕ} (hT : 1 ≤ T) {δ : ℝ} (hδ : 0 < δ) :
    1 - δ ≤ (trajMeasure env alg T).real (optimisticEvent env T (δ / 2)) := by
  have h := measureReal_optimisticEvent_ge_one_sub_two_delta env hbdd alg hT (half_pos hδ)
  linarith

/-- Positive-round specialization of Lemma 4.1 (`\label{lem:optimistic}`, `main.tex:326`) over
$1 \le t \le T$: $\mathbb{P}(\forall t \in [1, T], \forall a, |\bar{r}_t(a) - r(a)| \le b_t(a)) \ge
1 - 2\delta$. -/
theorem measureReal_optimisticEvent_pos_ge_one_sub_two_delta {A : Type*} [Fintype A] [DecidableEq A]
    [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A] (env : BanditEnv A)
    (hbdd : env.IsBounded) (alg : BanditAlg A) {T : ℕ} (hT : 1 ≤ T) {δ : ℝ} (hδ : 0 < δ) :
    1 - 2 * δ ≤ (trajMeasure env alg T).real
      {ω | ∀ (t : ℕ) (ht : 1 ≤ t ∧ t ≤ T) (a : A),
        |empiricalMeanHist a (prefixHist t ht.2 ω) - env.mean a| ≤
          ucbBonusHist T δ a (prefixHist t ht.2 ω)} :=
  (measureReal_optimisticEvent_ge_one_sub_two_delta env hbdd alg hT hδ).trans
    (measureReal_mono fun _ hω t ht a ↦ hω t ht.2 a)

/-- One-sided lower empirical-mean event (`main.tex:656`) ensuring $\hat{r}_t(a) \ge r(a)$ for the
unmodified bonus $b_t(a) = \sqrt{2\log(T|A|/\delta)/(N_t(a)\vee 1)}$ of Algorithm 1. -/
def lowerOptimisticEvent {A : Type*} [Fintype A] [DecidableEq A] (env : BanditEnv A) (T : ℕ)
    (δ : ℝ) : Set (Hist A T) :=
  {ω | ∀ (t : ℕ) (ht : t ≤ T) (a : A),
    env.mean a - empiricalMeanHist a (prefixHist t ht ω) ≤
      ucbBonusHist T δ a (prefixHist t ht ω)}

@[simp]
lemma mem_lowerOptimisticEvent_iff {A : Type*} [Fintype A] [DecidableEq A] (env : BanditEnv A)
    (T : ℕ) (δ : ℝ) (ω : Hist A T) :
    ω ∈ lowerOptimisticEvent env T δ ↔ ∀ (t : ℕ) (ht : t ≤ T) (a : A),
      env.mean a - empiricalMeanHist a (prefixHist t ht ω) ≤
        ucbBonusHist T δ a (prefixHist t ht ω) := Iff.rfl

/-- One-sided upper empirical-mean event bounding $\bar{r}_t(a) - r(a)$ by `ucbBonusHist T δ a`. -/
def upperEmpiricalEvent {A : Type*} [Fintype A] [DecidableEq A] (env : BanditEnv A) (T : ℕ)
    (δ : ℝ) : Set (Hist A T) :=
  {ω | ∀ (t : ℕ) (ht : t ≤ T) (a : A),
    empiricalMeanHist a (prefixHist t ht ω) - env.mean a ≤
      ucbBonusHist T δ a (prefixHist t ht ω)}

@[simp]
lemma mem_upperEmpiricalEvent_iff {A : Type*} [Fintype A] [DecidableEq A] (env : BanditEnv A)
    (T : ℕ) (δ : ℝ) (ω : Hist A T) :
    ω ∈ upperEmpiricalEvent env T δ ↔ ∀ (t : ℕ) (ht : t ≤ T) (a : A),
      empiricalMeanHist a (prefixHist t ht ω) - env.mean a ≤
        ucbBonusHist T δ a (prefixHist t ht ω) := Iff.rfl

/-- Measurability of `lowerOptimisticEvent env T δ` and `upperEmpiricalEvent env T δ`. -/
theorem measurableSet_lower_and_upperEmpiricalEvent {A : Type*} [Fintype A] [DecidableEq A]
    [MeasurableSpace A] [MeasurableSingletonClass A] (env : BanditEnv A) (T : ℕ) (δ : ℝ) :
    MeasurableSet (lowerOptimisticEvent env T δ) ∧ MeasurableSet (upperEmpiricalEvent env T δ) := by
  have hm_step : ∀ t : Fin (T + 1), ∀ a : A,
      Measurable (fun ω : Hist A T ↦
        empiricalMeanHist a (prefixHist t.1 (Nat.lt_succ_iff.mp t.2) ω)) ∧
      Measurable (fun ω : Hist A T ↦
        ucbBonusHist T δ a (prefixHist t.1 (Nat.lt_succ_iff.mp t.2) ω)) := fun t a ↦ by
    let ht : t.1 ≤ T := Nat.lt_succ_iff.mp t.2
    have hm_cnt : Measurable (fun h : Hist A t.1 ↦ ((max (pullCountHist a h) 1 : ℕ) : ℝ)) :=
      (measurable_of_countable (fun n : ℕ ↦ ((max n 1 : ℕ) : ℝ))).comp
        (measurable_pullCountHist_local a)
    have hm_emp : Measurable (empiricalMeanHist a : Hist A t.1 → ℝ) := by
      rw [show (empiricalMeanHist a : Hist A t.1 → ℝ) =
        fun h ↦ rewardSumHist a h / (max (pullCountHist a h) 1 : ℕ) from
          funext (empiricalMeanHist_def a)]
      exact (measurable_rewardSumHist_local a).div hm_cnt
    have hm_bon : Measurable (ucbBonusHist T δ a : Hist A t.1 → ℝ) := by
      rw [show (ucbBonusHist T δ a : Hist A t.1 → ℝ) =
        fun h ↦ Real.sqrt (2 * Real.log ((T : ℝ) * Fintype.card A / δ) /
          (max (pullCountHist a h) 1 : ℕ)) from funext (ucbBonusHist_def T δ a)]
      exact Real.continuous_sqrt.measurable.comp (measurable_const.div hm_cnt)
    exact ⟨hm_emp.comp (measurable_prefixHist ht), hm_bon.comp (measurable_prefixHist ht)⟩
  constructor
  · rw [show lowerOptimisticEvent env T δ = ⋂ (t : Fin (T + 1)), ⋂ (a : A),
      {ω : Hist A T | env.mean a -
        empiricalMeanHist a (prefixHist t.1 (Nat.lt_succ_iff.mp t.2) ω) ≤
          ucbBonusHist T δ a (prefixHist t.1 (Nat.lt_succ_iff.mp t.2) ω)} by
      ext ω; simp only [lowerOptimisticEvent, Set.mem_ofPred_eq, Set.mem_iInter]
      exact ⟨fun h t a ↦ h t.1 (Nat.lt_succ_iff.mp t.2) a,
        fun h t ht a ↦ h ⟨t, Nat.lt_succ_of_le ht⟩ a⟩]
    exact MeasurableSet.iInter fun t ↦ MeasurableSet.iInter fun a ↦
      measurableSet_le (measurable_const.sub (hm_step t a).1) (hm_step t a).2
  · rw [show upperEmpiricalEvent env T δ = ⋂ (t : Fin (T + 1)), ⋂ (a : A),
      {ω : Hist A T | empiricalMeanHist a (prefixHist t.1 (Nat.lt_succ_iff.mp t.2) ω) -
        env.mean a ≤ ucbBonusHist T δ a (prefixHist t.1 (Nat.lt_succ_iff.mp t.2) ω)} by
      ext ω; simp only [upperEmpiricalEvent, Set.mem_ofPred_eq, Set.mem_iInter]
      exact ⟨fun h t a ↦ h t.1 (Nat.lt_succ_iff.mp t.2) a,
        fun h t ht a ↦ h ⟨t, Nat.lt_succ_of_le ht⟩ a⟩]
    exact MeasurableSet.iInter fun t ↦ MeasurableSet.iInter fun a ↦
      measurableSet_le ((hm_step t a).1.sub measurable_const) (hm_step t a).2

/-- Optimism and width bound on `lowerOptimisticEvent env T δ ∩ upperEmpiricalEvent env T δ_u`
($0 < \delta_u \le \delta$): for the unmodified `klUcbOptimisticReward T δ`, $r(a) \le \hat{r}_t(a)$
and $\hat{r}_t(a) - r(a) \le 2 \, \mathrm{ucbBonusHist}(T, \delta_u, a)$. -/
theorem optimistic_and_width_on_asymmetric_events {A : Type*} [Fintype A] [DecidableEq A]
    [Nonempty A] {env : BanditEnv A} (hbdd : env.IsBounded) {T : ℕ} (hT : 1 ≤ T) {δ δ_u : ℝ}
    (hδ_u : 0 < δ_u) (hle : δ_u ≤ δ) {ω : Hist A T}
    (hlow : ω ∈ lowerOptimisticEvent env T δ) (hup : ω ∈ upperEmpiricalEvent env T δ_u)
    {t : ℕ} (ht : t ≤ T) (a : A) :
    env.mean a ≤ klUcbOptimisticReward T δ (prefixHist t ht ω) a ∧
      klUcbOptimisticReward T δ (prefixHist t ht ω) a - env.mean a ≤
        2 * ucbBonusHist T δ_u a (prefixHist t ht ω) := by
  let h := prefixHist t ht ω
  have hl := hlow t ht a
  have hu := hup t ht a
  have hopt_raw : env.mean a ≤ empiricalMeanHist a h + ucbBonusHist T δ a h := by linarith
  constructor
  · rw [klUcbOptimisticReward_def]
    exact le_clampUnit_of_mem_Icc (env.isBounded_def.mp hbdd a) hopt_raw
  · rw [klUcbOptimisticReward_def]
    have hclamp := clampUnit_sub_le_of_mem_Icc (env.isBounded_def.mp hbdd a) hopt_raw
    have hδ : 0 < δ := hδ_u.trans_le hle
    have hbon_le : ucbBonusHist T δ a h ≤ ucbBonusHist T δ_u a h := by
      by_cases hlog : (T : ℝ) * Fintype.card A / δ ≤ 1
      · have h1 : ucbBonusHist T δ a h = 0 := by
          rw [ucbBonusHist_def]
          exact Real.sqrt_eq_zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonneg_of_nonpos zero_le_two
              (Real.log_nonpos (by positivity) hlog)) (Nat.cast_nonneg _))
        rw [h1, ucbBonusHist_def]; exact Real.sqrt_nonneg _
      · push Not at hlog
        rw [ucbBonusHist_def, ucbBonusHist_def]
        have hTK_pos : (0 : ℝ) < (T : ℝ) * Fintype.card A :=
          mul_pos (Nat.cast_pos.mpr hT) (Nat.cast_pos.mpr Fintype.card_pos)
        exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity)
            (div_le_div_of_nonneg_left hTK_pos.le hδ_u hle)) zero_le_two) (Nat.cast_nonneg _))
    linarith

private lemma measureReal_iUnion_expTiltHist_le {A : Type*} [Fintype A] [DecidableEq A]
    [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A] (env : BanditEnv A)
    (alg : BanditAlg A) {T : ℕ} (hT : 1 ≤ T) {δ : ℝ} (hδ : 0 < δ) (lamOf : ℕ → ℝ) :
    (trajMeasure env alg T).real (⋃ a : A, ⋃ s ∈ Finset.Icc 1 T,
      {ω | (T : ℝ) * Fintype.card A / δ ≤ expTiltHist env a s (lamOf s) ω}) ≤ δ := by
  let K : ℕ := Fintype.card A
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr Fintype.card_pos
  let M_thr : ℝ := (T : ℝ) * K / δ
  have hM_pos : 0 < M_thr := by dsimp [M_thr]; positivity
  let μ := trajMeasure env alg T
  let badSet : A → ℕ → Set (Hist A T) := fun a s ↦
    {ω | M_thr ≤ expTiltHist env a s (lamOf s) ω}
  have hbad_prob : ∀ (a : A) (s : ℕ), μ.real (badSet a s) ≤ δ / ((T : ℝ) * K) := fun a s ↦ by
    have hset_eq : badSet a s = {ω : Hist A T | ENNReal.ofReal M_thr ≤
        ENNReal.ofReal (expTiltHist env a s (lamOf s) ω)} := by
      ext ω; simp only [badSet, Set.mem_ofPred_eq]
      exact (ENNReal.ofReal_le_ofReal_iff (expTiltHist_nonneg env a s (lamOf s) ω)).symm
    have hmarkov := mul_meas_ge_le_lintegral (μ := μ)
      (ENNReal.measurable_ofReal.comp (measurable_expTiltHist env a s (lamOf s) (m := T)))
      (ENNReal.ofReal M_thr)
    dsimp only [Function.comp_def] at hmarkov; rw [← hset_eq] at hmarkov
    have hreal := ENNReal.toReal_mono ENNReal.one_ne_top
      (hmarkov.trans (lintegral_ofReal_expTiltHist_le_one env alg a s (lamOf s) T))
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM_pos.le, ENNReal.toReal_one,
      ← Measure.real] at hreal
    have hdiv : μ.real (badSet a s) ≤ 1 / M_thr := by
      rw [le_div_iff₀ hM_pos]; linarith
    refine hdiv.trans_eq ?_
    dsimp [M_thr]; field_simp [hδ.ne', hT_pos.ne', hK_pos.ne']
  refine (measureReal_iUnion_fintype_le _).trans
    ((Finset.sum_le_sum fun a _ ↦ (measureReal_biUnion_finset_le _ _).trans
      (Finset.sum_le_sum fun s _ ↦ hbad_prob a s)).trans_eq ?_)
  simp only [Finset.sum_const, Finset.card_univ, Nat.card_Icc, nsmul_eq_mul,
    Nat.add_sub_cancel]
  change (K : ℝ) * ((T : ℝ) * (δ / ((T : ℝ) * K))) = δ
  field_simp [hT_pos.ne', hK_pos.ne']

/-- One-sided lower concentration (`main.tex:656`): when $0 < \delta < 1 / 2$ and $T \ge 1$,
$\mathbb{P}(\mathrm{lowerOptimisticEvent}\;\mathrm{env}\;T\;\delta) \ge 1 - \delta$. -/
theorem measureReal_lowerOptimisticEvent_ge_one_sub_delta {A : Type*} [Fintype A] [DecidableEq A]
    [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A] (env : BanditEnv A)
    (hbdd : env.IsBounded) (alg : BanditAlg A) {T : ℕ} (hT : 1 ≤ T) {δ : ℝ}
    (hδ : 0 < δ) (hδ_lt : δ < 1 / 2) :
    1 - δ ≤ (trajMeasure env alg T).real (lowerOptimisticEvent env T δ) := by
  let K : ℕ := Fintype.card A
  have hTK_ge1 : (1 : ℝ) ≤ (T : ℝ) * K := by
    nlinarith [Nat.one_le_cast (α := ℝ).mpr hT,
      Nat.one_le_cast (α := ℝ).mpr (Fintype.card_pos (α := A))]
  let M_thr : ℝ := (T : ℝ) * K / δ
  have hM_gt2 : 2 < M_thr := by dsimp [M_thr]; rw [lt_div_iff₀ hδ]; linarith
  have hM_pos : 0 < M_thr := by linarith
  let L : ℝ := Real.log M_thr
  have hL_gt_half : 1 / 2 < L := (Real.log_exp (1 / 2)).symm.trans_lt
    (Real.log_lt_log (Real.exp_pos _) (exp_half_le_two.trans_lt hM_gt2))
  let lamOf : ℕ → ℝ := fun s ↦ -Real.sqrt (2 * L / (s : ℝ))
  have hcompl_sub : (lowerOptimisticEvent env T δ)ᶜ ⊆
      ⋃ a : A, ⋃ s ∈ Finset.Icc 1 T,
        {ω | M_thr ≤ expTiltHist env a s (lamOf s) ω} := by
    intro ω hω
    simp only [lowerOptimisticEvent, Set.mem_compl_iff, Set.mem_ofPred_eq] at hω
    rcases not_forall.mp hω with ⟨t, ht1⟩
    rcases not_forall.mp ht1 with ⟨ht, ht2⟩
    rcases not_forall.mp ht2 with ⟨a, hnot_le⟩
    have hgt := lt_of_not_ge hnot_le
    let h := prefixHist t ht ω
    let s := pullCountHist a h
    rcases Nat.eq_zero_or_pos s with hs0 | hs_pos
    · exfalso
      have ha_Icc := env.isBounded_def.mp hbdd a
      have hemp0 : empiricalMeanHist a h = 0 := by
        simp [empiricalMeanHist_def, rewardSumHist_eq_zero_of_pullCountHist_eq_zero hs0]
      have hbon_gt1 : 1 < ucbBonusHist T δ a h := by
        rw [ucbBonusHist_def]; change 1 < Real.sqrt (2 * L / (max s 1 : ℕ))
        rw [hs0]; simp only [Nat.zero_max, Nat.cast_one, div_one]
        exact Real.sqrt_one.symm.trans_lt (Real.sqrt_lt_sqrt zero_le_one (by linarith))
      linarith [ha_Icc.2]
    · have hs_mem : s ∈ Finset.Icc 1 T :=
        Finset.mem_Icc.mpr ⟨hs_pos, (pullCountHist_le a h).trans ht⟩
      have hs_real_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs_pos
      have hmax_eq : max s 1 = s := max_eq_left hs_pos
      let D : ℝ := rewardSumHist a h - (s : ℝ) * env.mean a
      have hdiff : env.mean a - empiricalMeanHist a h = -D / (s : ℝ) := by
        rw [empiricalMeanHist_def]
        change env.mean a - rewardSumHist a h / (max s 1 : ℕ) = -D / (s : ℝ)
        rw [hmax_eq]; dsimp [D]; field_simp [hs_real_pos.ne']; ring
      have hbon_eq : ucbBonusHist T δ a h = Real.sqrt (2 * L / (s : ℝ)) := by
        rw [ucbBonusHist_def]; change Real.sqrt (2 * L / (max s 1 : ℕ)) = _; rw [hmax_eq]
      rw [hdiff, hbon_eq, lt_div_iff₀ hs_real_pos] at hgt
      have hlam_sq : (s : ℝ) * (lamOf s ^ 2 / 2) = L := by
        dsimp [lamOf]; rw [neg_sq, Real.sq_sqrt (by positivity)]; field_simp [hs_real_pos.ne']
      have hlam_D : 2 * L ≤ lamOf s * D := by
        have h1 : lamOf s * D = Real.sqrt (2 * L / (s : ℝ)) * (-D) := by dsimp [lamOf]; ring
        rw [h1]
        have hsq := Real.mul_self_sqrt (show 0 ≤ 2 * L / (s : ℝ) by positivity)
        calc 2 * L = (2 * L / (s : ℝ)) * (s : ℝ) := by field_simp [hs_real_pos.ne']
          _ = Real.sqrt (2 * L / (s : ℝ)) * (Real.sqrt (2 * L / (s : ℝ)) * (s : ℝ)) := by
              rw [← mul_assoc, hsq]
          _ ≤ Real.sqrt (2 * L / (s : ℝ)) * (-D) :=
              mul_le_mul_of_nonneg_left hgt.le (Real.sqrt_nonneg _)
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
      refine ⟨a, s, hs_mem, ?_⟩
      rw [expTiltHist_eq_prefix_of_ge env a s (lamOf s) ht ω le_rfl,
        expTiltHist_of_pullCount_le env a s (lamOf s) h le_rfl]
      exact (Real.exp_log hM_pos).symm.trans_le (Real.exp_le_exp.mpr (by linarith))
  have hunion := (measureReal_mono hcompl_sub).trans
    (measureReal_iUnion_expTiltHist_le env alg hT hδ lamOf)
  rw [probReal_compl_eq_one_sub (measurableSet_lower_and_upperEmpiricalEvent env T δ).1] at hunion
  linarith

/-- One-sided upper concentration: for every $[0, 1]$-bounded $1$-sub-Gaussian bandit environment,
$T \ge 1$, and $\delta > 0$,
$\mathbb{P}(\mathrm{upperEmpiricalEvent}\;\mathrm{env}\;T\;\delta) \ge 1 - \delta$. -/
theorem measureReal_upperEmpiricalEvent_ge_one_sub_delta {A : Type*} [Fintype A] [DecidableEq A]
    [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A] (env : BanditEnv A)
    (hbdd : env.IsBounded) (alg : BanditAlg A) {T : ℕ} (hT : 1 ≤ T) {δ : ℝ} (hδ : 0 < δ) :
    1 - δ ≤ (trajMeasure env alg T).real (upperEmpiricalEvent env T δ) := by
  by_cases hδ1 : 1 ≤ δ
  · exact (by linarith : 1 - δ ≤ (0 : ℝ)).trans measureReal_nonneg
  have hδ_lt1 : δ < 1 := lt_of_not_ge hδ1
  let K : ℕ := Fintype.card A
  have hTK_ge1 : (1 : ℝ) ≤ (T : ℝ) * K := by
    nlinarith [Nat.one_le_cast (α := ℝ).mpr hT,
      Nat.one_le_cast (α := ℝ).mpr (Fintype.card_pos (α := A))]
  let M_thr : ℝ := (T : ℝ) * K / δ
  have hM_gt1 : 1 < M_thr := by dsimp [M_thr]; rw [one_lt_div hδ]; linarith
  have hM_pos : 0 < M_thr := by linarith
  let L : ℝ := Real.log M_thr
  have hL_pos : 0 < L := Real.log_pos hM_gt1
  let lamOf : ℕ → ℝ := fun s ↦ Real.sqrt (2 * L / (s : ℝ))
  have hcompl_sub : (upperEmpiricalEvent env T δ)ᶜ ⊆
      ⋃ a : A, ⋃ s ∈ Finset.Icc 1 T,
        {ω | M_thr ≤ expTiltHist env a s (lamOf s) ω} := by
    intro ω hω
    simp only [upperEmpiricalEvent, Set.mem_compl_iff, Set.mem_ofPred_eq] at hω
    rcases not_forall.mp hω with ⟨t, ht1⟩
    rcases not_forall.mp ht1 with ⟨ht, ht2⟩
    rcases not_forall.mp ht2 with ⟨a, hnot_le⟩
    have hgt := lt_of_not_ge hnot_le
    let h := prefixHist t ht ω
    let s := pullCountHist a h
    rcases Nat.eq_zero_or_pos s with hs0 | hs_pos
    · exfalso
      have ha_Icc := env.isBounded_def.mp hbdd a
      have hemp0 : empiricalMeanHist a h = 0 := by
        simp [empiricalMeanHist_def, rewardSumHist_eq_zero_of_pullCountHist_eq_zero hs0]
      have hbon_nn : 0 ≤ ucbBonusHist T δ a h := by rw [ucbBonusHist_def]; exact Real.sqrt_nonneg _
      linarith [ha_Icc.1]
    · have hs_mem : s ∈ Finset.Icc 1 T :=
        Finset.mem_Icc.mpr ⟨hs_pos, (pullCountHist_le a h).trans ht⟩
      have hs_real_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs_pos
      have hmax_eq : max s 1 = s := max_eq_left hs_pos
      let D : ℝ := rewardSumHist a h - (s : ℝ) * env.mean a
      have hdiff : empiricalMeanHist a h - env.mean a = D / (s : ℝ) := by
        rw [empiricalMeanHist_def]
        change rewardSumHist a h / (max s 1 : ℕ) - env.mean a = D / (s : ℝ)
        rw [hmax_eq]; dsimp [D]; field_simp [hs_real_pos.ne']
      have hbon_eq : ucbBonusHist T δ a h = Real.sqrt (2 * L / (s : ℝ)) := by
        rw [ucbBonusHist_def]; change Real.sqrt (2 * L / (max s 1 : ℕ)) = _; rw [hmax_eq]
      rw [hdiff, hbon_eq, lt_div_iff₀ hs_real_pos] at hgt
      have hlam_sq : (s : ℝ) * (lamOf s ^ 2 / 2) = L := by
        dsimp [lamOf]; rw [Real.sq_sqrt (by positivity)]; field_simp [hs_real_pos.ne']
      have hlam_D : 2 * L ≤ lamOf s * D := by
        dsimp [lamOf]
        have hsq := Real.mul_self_sqrt (show 0 ≤ 2 * L / (s : ℝ) by positivity)
        calc 2 * L = (2 * L / (s : ℝ)) * (s : ℝ) := by field_simp [hs_real_pos.ne']
          _ = Real.sqrt (2 * L / (s : ℝ)) * (Real.sqrt (2 * L / (s : ℝ)) * (s : ℝ)) := by
              rw [← mul_assoc, hsq]
          _ ≤ Real.sqrt (2 * L / (s : ℝ)) * D :=
              mul_le_mul_of_nonneg_left hgt.le (Real.sqrt_nonneg _)
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
      refine ⟨a, s, hs_mem, ?_⟩
      rw [expTiltHist_eq_prefix_of_ge env a s (lamOf s) ht ω le_rfl,
        expTiltHist_of_pullCount_le env a s (lamOf s) h le_rfl]
      exact (Real.exp_log hM_pos).symm.trans_le (Real.exp_le_exp.mpr (by linarith))
  have hunion := (measureReal_mono hcompl_sub).trans
    (measureReal_iUnion_expTiltHist_le env alg hT hδ lamOf)
  rw [probReal_compl_eq_one_sub (measurableSet_lower_and_upperEmpiricalEvent env T δ).2] at hunion
  linarith

end OptimisticConcentration

end Papers.arxiv_2603_02155
