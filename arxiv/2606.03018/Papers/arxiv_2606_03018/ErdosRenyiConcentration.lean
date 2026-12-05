module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongju Park, Zhenyao Ye, Shuo Chen, "A Fast
   Screening Approach for High-dimensional Outcomes and High-dimensional Predictors",
   arXiv:2606.03018 (v1), https://arxiv.org/abs/2606.03018. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_03018.BipartiteDensity
public import PaperLib.Statistics.Sequential.InformationBound
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Moments.Basic
public import Mathlib.Probability.Moments.Variance

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic

/-!
# Bipartite Erdős–Rényi Subgraph Concentration and Sample Correlation Bounds

Probabilistic concentration inequalities and hypothesis-testing bounds for the Graph
Independence Dual Screening (GIDS) screening procedure from *A Fast Screening Approach for
High-dimensional Outcomes and High-dimensional Predictors* (`arXiv:2606.03018v1`), formalized
under standard Lean axioms.

## Main declarations & Source correspondence

* Section 2.3 & Section 5.2 (Lemma 5.3) / Section 6.9 ↔
  `bernoulliKL`, `subgraphSignificanceBound`,
  `chernoffTilt`, `binomial_tail_le_exp_neg_bernoulliKL`, `inducedEdgeCount`,
  `IsBipartiteErdosRenyi`, `isBipartiteErdosRenyi_nonvacuous`, `pow_le_factorial_mul_exp_pow`,
  `choose_le_exp_mul_log_div`, `lemma_one_bipartite_erdos_renyi_max_density`,
  `lemma_one_nonvacuous`, `type_one_error_of_subgraphSignificanceBound_lt`.
* Section 5.1 ↔ `HasSubgaussianCorrelationConcentration`,
  `prob_lt_truncCorr_le`, `integral_sq_truncCorr_le_prob`, `variance_truncCorr_le`,
  `exp_mul_sub_truncCorr_le`, `mgf_sub_truncCorr_le`.
* Section 6.6 ↔ `integral_Icc_pow_mul_exp_neg_sq_le`,
  `abs_pow_even_integral_le_of_exp_tail`, `quad_mgf_le_of_exp_tail`,
  `sample_corr_mgf_bound_of_subgaussian_centered`, `sample_corr_mgf_bound_of_subgaussian`,
  `subgaussian_tail_of_mgf_bound`, `subgaussian_tail_lt_of_mgf_bound`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Finset Real
open scoped ENNReal

namespace Papers.arxiv_2606_03018

/-! ### Binary Kullback–Leibler divergence and bipartite Erdős–Rényi significance bound -/

/-- Binary Kullback–Leibler divergence $D(a \| b)$, reusing `binaryBernoulliKL`. -/
noncomputable abbrev bernoulliKL (a b : ℝ) : ℝ := binaryBernoulliKL a b

theorem bernoulliKL_def (a b : ℝ) :
    bernoulliKL a b = a * Real.log (a / b) + (1 - a) * Real.log ((1 - a) / (1 - b)) := by rfl

/-- Binary KL divergence vanishes when both parameters coincide. -/
theorem bernoulliKL_self (a : ℝ) : bernoulliKL a a = 0 := binaryBernoulliKL_self a

theorem bernoulliKL_nonneg {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1) :
    0 ≤ bernoulliKL a b := binaryBernoulliKL_nonneg ha0 ha1 hb0 hb1

/-- The dense subgraph significance test statistic $h(U_c, V_c)$. -/
noncomputable def subgraphSignificanceBound (p q p_c q_c : ℕ) (γ γ₀ : ℝ) : ℝ :=
  Real.exp (-(p_c : ℝ) * (q_c : ℝ) *
    (bernoulliKL γ γ₀ - Real.log ((p : ℝ) * Real.exp 1 / (p_c : ℝ)) / (q_c : ℝ) -
      Real.log ((q : ℝ) * Real.exp 1 / (q_c : ℝ)) / (p_c : ℝ)))

theorem subgraphSignificanceBound_def (p q p_c q_c : ℕ) (γ γ₀ : ℝ) :
    subgraphSignificanceBound p q p_c q_c γ γ₀ =
      Real.exp (-(p_c : ℝ) * (q_c : ℝ) *
        (bernoulliKL γ γ₀ - Real.log ((p : ℝ) * Real.exp 1 / (p_c : ℝ)) / (q_c : ℝ) -
          Real.log ((q : ℝ) * Real.exp 1 / (q_c : ℝ)) / (p_c : ℝ))) := by rfl

theorem subgraphSignificanceBound_pos (p q p_c q_c : ℕ) (γ γ₀ : ℝ) :
    0 < subgraphSignificanceBound p q p_c q_c γ γ₀ := Real.exp_pos _

theorem exp_combinatorial_kl_eq_subgraphSignificanceBound {p q p_c q_c : ℕ} (hpc : 0 < p_c)
    (hqc : 0 < q_c) (γ γ₀ : ℝ) :
    Real.exp ((p_c : ℝ) * Real.log ((p : ℝ) * Real.exp 1 / (p_c : ℝ)) +
      (q_c : ℝ) * Real.log ((q : ℝ) * Real.exp 1 / (q_c : ℝ)) -
      bernoulliKL γ γ₀ * ((p_c : ℝ) * (q_c : ℝ))) =
    subgraphSignificanceBound p q p_c q_c γ γ₀ := by
  unfold subgraphSignificanceBound; congr 1
  field_simp [Nat.cast_ne_zero.mpr hpc.ne', Nat.cast_ne_zero.mpr hqc.ne']; ring

/-- Optimal Chernoff tilting parameter $\log(\gamma(1-\gamma_0)/(\gamma_0(1-\gamma)))$. -/
noncomputable def chernoffTilt (γ γ₀ : ℝ) : ℝ := Real.log (γ * (1 - γ₀) / (γ₀ * (1 - γ)))

theorem chernoffTilt_def (γ γ₀ : ℝ) :
    chernoffTilt γ γ₀ = Real.log (γ * (1 - γ₀) / (γ₀ * (1 - γ))) := by rfl

theorem chernoffTilt_nonneg {γ γ₀ : ℝ} (hγ₀ : 0 < γ₀) (hle : γ₀ ≤ γ) (hγ1 : γ < 1) :
    0 ≤ chernoffTilt γ γ₀ := by
  unfold chernoffTilt; apply Real.log_nonneg
  rw [one_le_div (mul_pos hγ₀ (sub_pos.mpr hγ1))]; linarith

theorem exp_neg_chernoffTilt_mul_bernoulli_mgf {γ γ₀ : ℝ} (hγ₀ : 0 < γ₀) (hle : γ₀ ≤ γ)
    (hγ1 : γ < 1) :
    Real.exp (-chernoffTilt γ γ₀ * γ) * (1 - γ₀ + γ₀ * Real.exp (chernoffTilt γ γ₀)) =
      Real.exp (-bernoulliKL γ γ₀) := by
  have hγ : 0 < γ := hγ₀.trans_le hle
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have h1γ₀ : 0 < 1 - γ₀ := sub_pos.mpr (hle.trans_lt hγ1)
  have hexp_t : Real.exp (chernoffTilt γ γ₀) = γ * (1 - γ₀) / (γ₀ * (1 - γ)) :=
    Real.exp_log (div_pos (mul_pos hγ h1γ₀) (mul_pos hγ₀ h1γ))
  have hmgf : 1 - γ₀ + γ₀ * Real.exp (chernoffTilt γ γ₀) = (1 - γ₀) / (1 - γ) := by
    rw [hexp_t]; field_simp [hγ₀.ne', h1γ.ne']; ring
  have hmgf_pos : 0 < (1 - γ₀) / (1 - γ) := div_pos h1γ₀ h1γ
  rw [hmgf, ← Real.exp_log hmgf_pos, ← Real.exp_add]; congr 1
  rw [chernoffTilt_def, bernoulliKL_def]
  have hlog_split : Real.log (γ * (1 - γ₀) / (γ₀ * (1 - γ))) =
      Real.log (γ / γ₀) + Real.log ((1 - γ₀) / (1 - γ)) := by
    rw [← Real.log_mul (div_pos hγ hγ₀).ne' hmgf_pos.ne']; congr 1; field_simp [hγ₀.ne', h1γ.ne']
  rw [hlog_split, show Real.log ((1 - γ) / (1 - γ₀)) = -Real.log ((1 - γ₀) / (1 - γ)) by
    rw [← Real.log_inv, inv_div]]; ring

/-! ### Binomial PMF Chernoff bound and induced subgraph concentration -/

theorem binomial_tail_le_exp_neg_bernoulliKL (m : ℕ) {γ γ₀ : ℝ} (hγ₀ : 0 < γ₀) (hle : γ₀ ≤ γ)
    (hγ1 : γ < 1) :
    ∑ l ∈ (Finset.range (m + 1)).filter (fun l : ℕ ↦ γ * (m : ℝ) < (l : ℝ)),
      (m.choose l : ℝ) * γ₀ ^ l * (1 - γ₀) ^ (m - l) ≤ Real.exp (-bernoulliKL γ γ₀ * (m : ℝ)) := by
  let t := chernoffTilt γ γ₀
  let pmf (l : ℕ) : ℝ := (m.choose l : ℝ) * γ₀ ^ l * (1 - γ₀) ^ (m - l)
  let tilt (l : ℕ) : ℝ := Real.exp (-t * γ * (m : ℝ)) * (Real.exp t) ^ l
  have ht : 0 ≤ t := chernoffTilt_nonneg hγ₀ hle hγ1
  have h1γ₀ : 0 ≤ 1 - γ₀ := (sub_pos.mpr (hle.trans_lt hγ1)).le
  have hfilter_le :
      ∑ l ∈ (Finset.range (m + 1)).filter (fun l : ℕ ↦ γ * (m : ℝ) < (l : ℝ)), pmf l ≤
      ∑ l ∈ (Finset.range (m + 1)).filter (fun l : ℕ ↦ γ * (m : ℝ) < (l : ℝ)),
        pmf l * tilt l := by
    refine Finset.sum_le_sum fun l hl ↦ ?_; simp only [Finset.mem_filter] at hl
    refine le_mul_of_one_le_right (by dsimp [pmf]; positivity) ?_
    dsimp [tilt]; rw [← Real.exp_nat_mul, ← Real.exp_add]
    exact Real.one_le_exp (by nlinarith [mul_nonneg ht (sub_nonneg.mpr hl.2.le)])
  have hsubset_le :
      ∑ l ∈ (Finset.range (m + 1)).filter (fun l : ℕ ↦ γ * (m : ℝ) < (l : ℝ)), pmf l * tilt l ≤
      ∑ l ∈ Finset.range (m + 1), pmf l * tilt l :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun l _ _ ↦ by dsimp [pmf, tilt]; positivity)
  have hbinom :
      ∑ l ∈ Finset.range (m + 1), pmf l * tilt l = Real.exp (-bernoulliKL γ γ₀ * (m : ℝ)) := by
    calc ∑ l ∈ Finset.range (m + 1), pmf l * tilt l
        = Real.exp (-t * γ * (m : ℝ)) * ∑ l ∈ Finset.range (m + 1),
            (γ₀ * Real.exp t) ^ l * (1 - γ₀) ^ (m - l) * (m.choose l : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_
          dsimp [pmf, tilt]; rw [mul_pow]; ring
      _ = Real.exp (-t * γ * (m : ℝ)) * (γ₀ * Real.exp t + (1 - γ₀)) ^ m := by rw [← add_pow]
      _ = (Real.exp (-t * γ) * (1 - γ₀ + γ₀ * Real.exp t)) ^ m := by
          rw [mul_pow, ← Real.exp_nat_mul]; congr 2 <;> ring
      _ = Real.exp (-bernoulliKL γ γ₀ * (m : ℝ)) := by
          rw [exp_neg_chernoffTilt_mul_bernoulli_mgf hγ₀ hle hγ1, ← Real.exp_nat_mul]; ring_nf
  exact (hfilter_le.trans hsubset_le).trans_eq hbinom

/-- Induced edge count $|E_c| = \sum_{e \in U_c \times V_c} Z_e(\omega)$ on $U_c \times V_c$. -/
noncomputable def inducedEdgeCount {Ω : Type*} {p q : ℕ} (Z : Fin p × Fin q → Ω → ℝ)
    (U_c : Finset (Fin p)) (V_c : Finset (Fin q)) (ω : Ω) : ℝ :=
  ∑ e ∈ U_c ×ˢ V_c, Z e ω

theorem inducedEdgeCount_def {Ω : Type*} {p q : ℕ} (Z : Fin p × Fin q → Ω → ℝ)
    (U_c : Finset (Fin p)) (V_c : Finset (Fin q)) (ω : Ω) :
    inducedEdgeCount Z U_c V_c ω = ∑ e ∈ U_c ×ˢ V_c, Z e ω := by rfl

/-- Bipartite Erdős–Rényi random graph with independent Bernoulli($\gamma_0$) edge indicators. -/
structure IsBipartiteErdosRenyi {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {p q : ℕ} (Z : Fin p × Fin q → Ω → ℝ) (γ₀ : ℝ) : Prop where
  indep : ProbabilityTheory.iIndepFun Z P
  measurable : ∀ e, Measurable (Z e)
  mem_zero_one : ∀ e ω, Z e ω = 0 ∨ Z e ω = 1
  prob_one : ∀ e, P.real {ω | Z e ω = 1} = γ₀

theorem isBipartiteErdosRenyi_zero {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (p q : ℕ) :
    IsBipartiteErdosRenyi P (fun (_ : Fin p × Fin q) (_ : Ω) ↦ (0 : ℝ)) 0 where
  indep := by
    rw [ProbabilityTheory.iIndepFun_iff_measure_inter_preimage_eq_mul]; intro S sets hsets
    induction S using Finset.induction_on with
    | empty => simp
    | insert e S he ih =>
      rw [Finset.prod_insert he, ← ih fun i hi ↦ hsets i (Finset.mem_insert_of_mem hi),
        Finset.set_biInter_insert]
      by_cases h0 : (0 : ℝ) ∈ sets e
      · have hpre : (fun (_ : Ω) ↦ (0 : ℝ)) ⁻¹' sets e = Set.univ :=
          Set.eq_univ_of_forall fun _ ↦ h0
        simp [hpre]
      · have hpre : (fun (_ : Ω) ↦ (0 : ℝ)) ⁻¹' sets e = ∅ :=
          Set.eq_empty_of_forall_notMem fun _ ↦ h0
        simp [hpre]
  measurable := fun _ ↦ measurable_const
  mem_zero_one := fun _ _ ↦ Or.inl rfl
  prob_one := fun _ ↦ by simp

/-- Non-degenerate product Bernoulli($1/2$) witness for `IsBipartiteErdosRenyi` on $2 \times 2$. -/
theorem isBipartiteErdosRenyi_nonvacuous :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Z : Fin 2 × Fin 2 → Ω → ℝ) (γ₀ : ℝ),
      0 < γ₀ ∧ γ₀ < 1 ∧ IsBipartiteErdosRenyi P Z γ₀ := by
  let μ : Fin 2 × Fin 2 → Measure Bool := fun _ ↦
    ENNReal.ofReal (1 / 2) • Measure.dirac true + ENNReal.ofReal (1 / 2) • Measure.dirac false
  have hprob_μ : ∀ i, IsProbabilityMeasure (μ i) := fun _ ↦ ⟨by
    simp only [μ, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num⟩
  let P : Measure (Fin 2 × Fin 2 → Bool) := Measure.pi μ
  have hP : IsProbabilityMeasure P := @Measure.pi.instIsProbabilityMeasure _ _ _ _ μ hprob_μ
  let g : Bool → ℝ := fun b ↦ if b then 1 else 0
  have hg : Measurable g :=
    Measurable.ite (measurableSet_singleton true) measurable_const measurable_const
  let Z : Fin 2 × Fin 2 → (Fin 2 × Fin 2 → Bool) → ℝ := fun e ω ↦ g (ω e)
  have hindep_coord :
      iIndepFun (fun (e : Fin 2 × Fin 2) (ω : Fin 2 × Fin 2 → Bool) ↦ ω e) P :=
    @ProbabilityTheory.iIndepFun_pi _ _ _ _ μ hprob_μ _ _
      (fun _ ↦ id) (fun _ ↦ measurable_id.aemeasurable)
  refine ⟨Fin 2 × Fin 2 → Bool, inferInstance, P, hP, Z, 1 / 2, by norm_num, by norm_num,
    { indep := hindep_coord.comp (fun _ ↦ g) (fun _ ↦ hg)
      measurable := fun e ↦ hg.comp (measurable_pi_apply e)
      mem_zero_one := fun e ω ↦ by dsimp [Z, g]; split_ifs <;> simp
      prob_one := fun e ↦ ?_ }⟩
  have heq : {ω : Fin 2 × Fin 2 → Bool | Z e ω = 1} = (fun ω ↦ ω e) ⁻¹' {true} := by
    ext ω; simp [Z, g]
  rw [heq, Measure.real, ← Measure.map_apply (measurable_pi_apply e) (measurableSet_singleton true),
    (@MeasureTheory.measurePreserving_eval _ _ _ _ μ hprob_μ e).map_eq]
  simp only [μ, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    Measure.dirac_apply' _ (measurableSet_singleton true),
    Set.indicator_of_mem (Set.mem_singleton true),
    Set.indicator_of_notMem (by decide : false ∉ ({true} : Set Bool)),
    smul_eq_mul, mul_zero, add_zero]
  norm_num

theorem IsBipartiteErdosRenyi.mem_Icc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p q : ℕ}
    {Z : Fin p × Fin q → Ω → ℝ} {γ₀ : ℝ} (hER : IsBipartiteErdosRenyi P Z γ₀)
    (e : Fin p × Fin q) (ω : Ω) : Z e ω ∈ Set.Icc (0 : ℝ) 1 := by
  rcases hER.mem_zero_one e ω with h | h <;> simp [h]

theorem IsBipartiteErdosRenyi.integrable_edge {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {p q : ℕ} {Z : Fin p × Fin q → Ω → ℝ} {γ₀ : ℝ}
    (hER : IsBipartiteErdosRenyi P Z γ₀) (e : Fin p × Fin q) : Integrable (Z e) P :=
  Integrable.of_mem_Icc 0 1 (hER.measurable e).aemeasurable
    (Filter.Eventually.of_forall (hER.mem_Icc e))

theorem IsBipartiteErdosRenyi.integral_edge {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p q : ℕ} {Z : Fin p × Fin q → Ω → ℝ} {γ₀ : ℝ} (hER : IsBipartiteErdosRenyi P Z γ₀)
    (e : Fin p × Fin q) : ∫ ω, Z e ω ∂P = γ₀ := by
  have hind : Z e = {ω | Z e ω = 1}.indicator (fun _ ↦ (1 : ℝ)) := by
    ext ω; by_cases h1 : Z e ω = 1
    · simp [h1]
    · rcases hER.mem_zero_one e ω with h0 | h1' <;> [simp [h0]; exact False.elim (h1 h1')]
  have hmeas : MeasurableSet {ω | Z e ω = 1} := (hER.measurable e) (measurableSet_singleton 1)
  rw [hind, MeasureTheory.integral_indicator_const (1 : ℝ) hmeas]; simp [hER.prob_one e]

theorem IsBipartiteErdosRenyi.mgf_edge {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p q : ℕ} {Z : Fin p × Fin q → Ω → ℝ} {γ₀ : ℝ}
    (hER : IsBipartiteErdosRenyi P Z γ₀) (e : Fin p × Fin q) (t : ℝ) :
    ProbabilityTheory.mgf (Z e) P t = 1 - γ₀ + γ₀ * Real.exp t := by
  unfold ProbabilityTheory.mgf
  have hlin : (fun ω ↦ Real.exp (t * Z e ω)) = fun ω ↦ (1 : ℝ) + (Real.exp t - 1) * Z e ω := by
    ext ω; rcases hER.mem_zero_one e ω with h | h <;> simp [h]
  rw [hlin, integral_add (integrable_const 1) ((hER.integrable_edge e).const_mul _),
    integral_const, integral_const_mul, hER.integral_edge e]
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]; ring

theorem IsBipartiteErdosRenyi.mgf_inducedEdgeCount {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p q : ℕ} {Z : Fin p × Fin q → Ω → ℝ} {γ₀ : ℝ}
    (hER : IsBipartiteErdosRenyi P Z γ₀) (U_c : Finset (Fin p)) (V_c : Finset (Fin q)) (t : ℝ) :
    ProbabilityTheory.mgf (inducedEdgeCount Z U_c V_c) P t =
      (1 - γ₀ + γ₀ * Real.exp t) ^ (U_c.card * V_c.card) := by
  have h : inducedEdgeCount Z U_c V_c = ∑ e ∈ U_c ×ˢ V_c, Z e := by ext ω; simp [inducedEdgeCount]
  rw [h, hER.indep.mgf_sum hER.measurable (U_c ×ˢ V_c)]; simp [hER.mgf_edge, Finset.card_product]

theorem IsBipartiteErdosRenyi.induced_density_tail_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {p q p_c q_c : ℕ} {Z : Fin p × Fin q → Ω → ℝ}
    {γ γ₀ : ℝ} (hER : IsBipartiteErdosRenyi P Z γ₀) {U_c : Finset (Fin p)}
    {V_c : Finset (Fin q)} (hU : U_c.card = p_c) (hV : V_c.card = q_c) (hpc : 0 < p_c)
    (hqc : 0 < q_c) (hγ₀ : 0 < γ₀) (hle : γ₀ ≤ γ) (hγ1 : γ < 1) :
    P.real {ω | γ < inducedEdgeCount Z U_c V_c ω / ((p_c : ℝ) * (q_c : ℝ))} ≤
      Real.exp (-bernoulliKL γ γ₀ * ((p_c : ℝ) * (q_c : ℝ))) := by
  let t := chernoffTilt γ γ₀
  have ht : 0 ≤ t := chernoffTilt_nonneg hγ₀ hle hγ1
  have hm_pos : 0 < (p_c : ℝ) * (q_c : ℝ) := by positivity
  have hsub : {ω | γ < inducedEdgeCount Z U_c V_c ω / ((p_c : ℝ) * (q_c : ℝ))} ⊆
      {ω | γ * ((p_c : ℝ) * (q_c : ℝ)) ≤ inducedEdgeCount Z U_c V_c ω} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq] at hω ⊢; exact ((lt_div_iff₀ hm_pos).mp hω).le
  have hint : Integrable (fun ω ↦ Real.exp (t * inducedEdgeCount Z U_c V_c ω)) P := by
    have hfun : (fun ω ↦ Real.exp (t * inducedEdgeCount Z U_c V_c ω)) =
        fun ω ↦ Real.exp (t * (∑ e ∈ U_c ×ˢ V_c, Z e) ω) := by ext ω; simp [inducedEdgeCount]
    rw [hfun]; refine hER.indep.integrable_exp_mul_sum hER.measurable fun e _ ↦
      ProbabilityTheory.integrable_exp_mul_of_mem_Icc (hER.measurable e).aemeasurable
        (Filter.Eventually.of_forall (hER.mem_Icc e))
  have hchernoff :=
    ProbabilityTheory.measure_ge_le_exp_mul_mgf (γ * ((p_c : ℝ) * (q_c : ℝ))) ht hint
  rw [hER.mgf_inducedEdgeCount U_c V_c t, hU, hV] at hchernoff
  have hrhs : Real.exp (-t * (γ * ((p_c : ℝ) * (q_c : ℝ)))) * (1 - γ₀ + γ₀ * Real.exp t) ^ (p_c *
      q_c) = Real.exp (-bernoulliKL γ γ₀ * ((p_c : ℝ) * (q_c : ℝ))) := by
    calc Real.exp (-t * (γ * ((p_c : ℝ) * (q_c : ℝ)))) * (1 - γ₀ + γ₀ * Real.exp t) ^ (p_c * q_c)
        = (Real.exp (-t * γ) * (1 - γ₀ + γ₀ * Real.exp t)) ^ (p_c * q_c) := by
          rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
      _ = Real.exp (-bernoulliKL γ γ₀ * ((p_c : ℝ) * (q_c : ℝ))) := by
          rw [exp_neg_chernoffTilt_mul_bernoulli_mgf hγ₀ hle hγ1, ← Real.exp_nat_mul]
          push_cast; ring_nf
  exact (MeasureTheory.measureReal_mono hsub (measure_ne_top P _)).trans (hchernoff.trans_eq hrhs)

/-! ### Stirling-type binomial coefficient bound and maximum subgraph density theorem -/

theorem pow_le_factorial_mul_exp_pow (k : ℕ) : (k : ℝ) ^ k ≤
    (k.factorial : ℝ) * (Real.exp 1) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk
    · simp only [Nat.reduceAdd, Nat.cast_one, Nat.factorial_one, pow_one, one_mul]
      exact Real.one_le_exp zero_le_one
    · have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
      have hstep : ((k : ℝ) + 1) ^ k ≤ (k : ℝ) ^ k * Real.exp 1 := by
        have hpow : (((k : ℝ) + 1) / (k : ℝ)) ^ k ≤ Real.exp 1 := by
          rw [add_div, div_self hk_pos.ne', one_div]; exact Real.one_add_inv_pow_le_exp
        rw [div_pow] at hpow; exact (div_le_iff₀' (pow_pos hk_pos k)).mp hpow
      calc ((k + 1 : ℕ) : ℝ) ^ (k + 1) = ((k : ℝ) + 1) * ((k : ℝ) + 1) ^ k := by push_cast; ring
        _ ≤ ((k : ℝ) + 1) * ((k : ℝ) ^ k * Real.exp 1) :=
          mul_le_mul_of_nonneg_left hstep (by positivity)
        _ ≤ ((k : ℝ) + 1) * ((k.factorial : ℝ) * (Real.exp 1) ^ k * Real.exp 1) := by gcongr
        _ = ((k + 1).factorial : ℝ) * (Real.exp 1) ^ (k + 1) := by
          rw [Nat.factorial_succ, pow_succ]; push_cast; ring

theorem choose_le_exp_mul_log_div {p p_c : ℕ} (hpc : 0 < p_c) (hle : p_c ≤ p) :
    (p.choose p_c : ℝ) ≤ Real.exp ((p_c : ℝ) * Real.log ((p : ℝ) * Real.exp 1 / (p_c : ℝ))) := by
  have hpc_pos : 0 < (p_c : ℝ) := Nat.cast_pos.mpr hpc
  have hp_pos : 0 < (p : ℝ) := Nat.cast_pos.mpr (hpc.trans_le hle)
  have hfac_pos : 0 < (p_c.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos p_c)
  have hdesc : (p.choose p_c : ℝ) * (p_c.factorial : ℝ) ≤ (p : ℝ) ^ p_c := by
    exact_mod_cast (show p.choose p_c * p_c.factorial ≤ p ^ p_c by
      rw [mul_comm,
        ← Nat.descFactorial_eq_factorial_mul_choose]; exact Nat.descFactorial_le_pow p p_c)
  have hcomb : (p.choose p_c : ℝ) * ((p_c.factorial : ℝ) * (p_c : ℝ) ^ p_c) ≤
      ((p : ℝ) ^ p_c * (Real.exp 1) ^ p_c) * (p_c.factorial : ℝ) := by
    calc (p.choose p_c : ℝ) * ((p_c.factorial : ℝ) * (p_c : ℝ) ^ p_c)
        = ((p.choose p_c : ℝ) * (p_c.factorial : ℝ)) * (p_c : ℝ) ^ p_c := by ring
      _ ≤ (p : ℝ) ^ p_c * ((p_c.factorial : ℝ) * (Real.exp 1) ^ p_c) :=
        mul_le_mul hdesc (pow_le_factorial_mul_exp_pow p_c) (by positivity) (by positivity)
      _ = ((p : ℝ) ^ p_c * (Real.exp 1) ^ p_c) * (p_c.factorial : ℝ) := by ring
  have hpow_le : (p.choose p_c : ℝ) ≤ ((p : ℝ) * Real.exp 1 / (p_c : ℝ)) ^ p_c := by
    rw [div_pow, mul_pow, le_div_iff₀ (pow_pos hpc_pos p_c)]
    exact le_of_mul_le_mul_right (by linarith) hfac_pos
  exact hpow_le.trans_eq (by
    rw [mul_comm (p_c : ℝ), Real.exp_mul, Real.exp_log (by positivity), Real.rpow_natCast])

theorem choose_mul_choose_le_exp {p q p_c q_c : ℕ} (hpc : 0 < p_c) (hp : p_c ≤ p) (hqc : 0 < q_c)
    (hq : q_c ≤ q) :
    (p.choose p_c : ℝ) * (q.choose q_c : ℝ) ≤
      Real.exp ((p_c : ℝ) * Real.log ((p : ℝ) * Real.exp 1 / (p_c : ℝ)) +
        (q_c : ℝ) * Real.log ((q : ℝ) * Real.exp 1 / (q_c : ℝ))) := by
  rw [Real.exp_add]; exact mul_le_mul (choose_le_exp_mul_log_div hpc hp)
    (choose_le_exp_mul_log_div hqc hq) (Nat.cast_nonneg _) (Real.exp_nonneg _)

/-- Upper tail bound on the maximum edge density over $(p_c, q_c)$-subgraphs. -/
theorem lemma_one_bipartite_erdos_renyi_max_density {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {p q p_c q_c : ℕ} {Z : Fin p × Fin q → Ω → ℝ}
    {γ γ₀ : ℝ} (hER : IsBipartiteErdosRenyi P Z γ₀) (hpc : 0 < p_c) (hp : p_c ≤ p)
    (hqc : 0 < q_c) (hq : q_c ≤ q) (hγ₀ : 0 < γ₀) (hle : γ₀ ≤ γ) (hγ1 : γ < 1) :
    P.real {ω | ∃ U_c : Finset (Fin p), ∃ V_c : Finset (Fin q), U_c.card = p_c ∧
      V_c.card = q_c ∧ γ < inducedEdgeCount Z U_c V_c ω / ((p_c : ℝ) * (q_c : ℝ))} ≤
      subgraphSignificanceBound p q p_c q_c γ γ₀ := by
  let S : Finset (Finset (Fin p) × Finset (Fin q)) :=
    (Finset.powersetCard p_c (Finset.univ : Finset (Fin p))) ×ˢ
      (Finset.powersetCard q_c (Finset.univ : Finset (Fin q)))
  have hsub : {ω | ∃ U_c : Finset (Fin p), ∃ V_c : Finset (Fin q), U_c.card = p_c ∧
      V_c.card = q_c ∧ γ < inducedEdgeCount Z U_c V_c ω / ((p_c : ℝ) * (q_c : ℝ))} ⊆
      ⋃ x ∈ S, {ω | γ < inducedEdgeCount Z x.1 x.2 ω / ((p_c : ℝ) * (q_c : ℝ))} := by
    rintro ω ⟨U_c, V_c, hU, hV, hdens⟩; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Prod.exists]
    exact ⟨U_c, V_c, by simp [S, Finset.mem_product, Finset.mem_powersetCard, hU, hV], hdens⟩
  have hsum_le : ∑ x ∈ S, P.real {ω | γ < inducedEdgeCount Z x.1 x.2 ω / ((p_c : ℝ) * (q_c : ℝ))}
      ≤ ∑ _x ∈ S, Real.exp (-bernoulliKL γ γ₀ * ((p_c : ℝ) * (q_c : ℝ))) := by
    refine sum_le_sum fun x hx ↦ ?_; simp only [S, mem_product, mem_powersetCard] at hx
    exact hER.induced_density_tail_le hx.1.2 hx.2.2 hpc hqc hγ₀ hle hγ1
  have hconst_sum : ∑ _x ∈ S, Real.exp (-bernoulliKL γ γ₀ * ((p_c : ℝ) * (q_c : ℝ))) =
      ((p.choose p_c : ℝ) * (q.choose q_c : ℝ)) *
        Real.exp (-bernoulliKL γ γ₀ * ((p_c : ℝ) * (q_c : ℝ))) := by
    rw [Finset.sum_const, nsmul_eq_mul,
      show S.card = p.choose p_c * q.choose q_c by simp [S, Finset.card_product,
        Finset.card_powersetCard],
      Nat.cast_mul]
  have hcomb : ((p.choose p_c : ℝ) * (q.choose q_c : ℝ)) *
      Real.exp (-bernoulliKL γ γ₀ * ((p_c : ℝ) * (q_c : ℝ))) ≤
      subgraphSignificanceBound p q p_c q_c γ γ₀ := by
    calc ((p.choose p_c : ℝ) * (q.choose q_c : ℝ)) *
          Real.exp (-bernoulliKL γ γ₀ * ((p_c : ℝ) * (q_c : ℝ)))
        ≤ Real.exp ((p_c : ℝ) * Real.log ((p : ℝ) * Real.exp 1 / (p_c : ℝ)) +
            (q_c : ℝ) * Real.log ((q : ℝ) * Real.exp 1 / (q_c : ℝ))) *
          Real.exp (-bernoulliKL γ γ₀ * ((p_c : ℝ) * (q_c : ℝ))) :=
        mul_le_mul_of_nonneg_right (choose_mul_choose_le_exp hpc hp hqc hq) (Real.exp_nonneg _)
      _ = Real.exp ((p_c : ℝ) * Real.log ((p : ℝ) * Real.exp 1 / (p_c : ℝ)) +
            (q_c : ℝ) * Real.log ((q : ℝ) * Real.exp 1 / (q_c : ℝ)) -
            bernoulliKL γ γ₀ * ((p_c : ℝ) * (q_c : ℝ))) := by rw [← Real.exp_add]; congr 1; ring
      _ = subgraphSignificanceBound p q p_c q_c γ γ₀ :=
        exp_combinatorial_kl_eq_subgraphSignificanceBound hpc hqc γ γ₀
  exact (MeasureTheory.measureReal_mono hsub (measure_ne_top P _)).trans
    ((MeasureTheory.measureReal_biUnion_finset_le S _).trans
      (hsum_le.trans (hconst_sum.le.trans hcomb)))

/-- Non-degenerate instantiation of `lemma_one_bipartite_erdos_renyi_max_density` with
$p = q = 2$, $p_c = q_c = 1$, $\gamma_0 = 1/2$, and $\gamma = 3/4$. -/
theorem lemma_one_nonvacuous :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (p q p_c q_c : ℕ) (Z : Fin p × Fin q → Ω → ℝ) (γ γ₀ : ℝ),
      0 < p_c ∧ p_c ≤ p ∧ 0 < q_c ∧ q_c ≤ q ∧ 0 < γ₀ ∧ γ₀ < γ ∧ γ < 1 ∧
      IsBipartiteErdosRenyi P Z γ₀ ∧
      P.real {ω | ∃ U_c : Finset (Fin p), ∃ V_c : Finset (Fin q), U_c.card = p_c ∧
        V_c.card = q_c ∧ γ < inducedEdgeCount Z U_c V_c ω / ((p_c : ℝ) * (q_c : ℝ))} ≤
        subgraphSignificanceBound p q p_c q_c γ γ₀ := by
  obtain ⟨Ω, mΩ, P, hP, Z, γ₀, hγ₀0, hγ₀1, hER⟩ := isBipartiteErdosRenyi_nonvacuous
  refine ⟨Ω, mΩ, P, hP, 2, 2, 1, 1, Z, (γ₀ + 1) / 2, γ₀, by norm_num, by norm_num, by norm_num,
    by norm_num, hγ₀0, by linarith, by linarith, hER, lemma_one_bipartite_erdos_renyi_max_density
    hER (by norm_num) (by norm_num) (by norm_num) (by norm_num) hγ₀0 (by linarith) (by linarith)⟩

theorem type_one_error_of_subgraphSignificanceBound_lt {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {p q p_c q_c : ℕ} {Z : Fin p × Fin q → Ω → ℝ}
    {γ γ₀ δ : ℝ} (hER : IsBipartiteErdosRenyi P Z γ₀) (hpc : 0 < p_c) (hp : p_c ≤ p)
    (hqc : 0 < q_c) (hq : q_c ≤ q) (hγ₀ : 0 < γ₀) (hle : γ₀ ≤ γ) (hγ1 : γ < 1)
    (hδ : subgraphSignificanceBound p q p_c q_c γ γ₀ < δ) :
    P.real {ω | ∃ U_c : Finset (Fin p), ∃ V_c : Finset (Fin q), U_c.card = p_c ∧
      V_c.card = q_c ∧ γ < inducedEdgeCount Z U_c V_c ω / ((p_c : ℝ) * (q_c : ℝ))} < δ :=
  (lemma_one_bipartite_erdos_renyi_max_density hER hpc hp hqc hq hγ₀ hle hγ1).trans_lt hδ

/-! ### Sub-Gaussian sample correlation concentration and truncated correlation bounds -/

/-- Sub-Gaussian concentration of sample correlation coefficients. -/
structure HasSubgaussianCorrelationConcentration {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {p q : ℕ} (R : Fin p → Fin q → Ω → ℝ)
    (ρ : Fin p → Fin q → ℝ) (n : ℕ) (s₁ : ℝ) : Prop where
  three_lt_n : 3 < n
  s₁_pos : 0 < s₁
  rho_abs_lt_one : ∀ i j, |ρ i j| < 1
  tail_bound : ∀ i j (a : ℝ), 0 < a →
    P.real {ω | a < |R i j ω - ρ i j|} ≤ 2 * Real.exp (-(n : ℝ) * a ^ 2 / (2 * s₁ ^ 2))

theorem HasSubgaussianCorrelationConcentration.tail_bound_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {p q n : ℕ} {R : Fin p → Fin q → Ω → ℝ}
    {ρ : Fin p → Fin q → ℝ} {s₁ : ℝ}
    (hSub : HasSubgaussianCorrelationConcentration P R ρ n s₁)
    (i : Fin p) (j : Fin q) (a : ℝ) (ha : 0 < a) :
    P.real {ω | a ≤ |R i j ω - ρ i j|} ≤ 2 * Real.exp (-(n : ℝ) * a ^ 2 / (2 * s₁ ^ 2)) := by
  let δ : ℕ → ℝ := fun k ↦ a / ((k : ℝ) + 2)
  have hδ_pos : ∀ k : ℕ, 0 < δ k := fun k ↦ div_pos ha (by positivity)
  have hδ_lt : ∀ k : ℕ, δ k < a := fun k ↦ by
    dsimp [δ]; rw [div_lt_iff₀ (by positivity)]
    have : (1 : ℝ) < (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    nlinarith
  have hδ_tendsto : Filter.Tendsto δ Filter.atTop (nhds 0) := by
    have hcomp := (tendsto_const_div_atTop_nhds_zero_nat a).comp (Filter.tendsto_add_atTop_nat 2)
    refine hcomp.congr fun k ↦ ?_
    simp [δ, Nat.cast_add]
  have hsub_bound : ∀ k : ℕ,
      P.real {ω | a ≤ |R i j ω - ρ i j|} ≤
        2 * Real.exp (-(n : ℝ) * (a - δ k) ^ 2 / (2 * s₁ ^ 2)) := fun k ↦ by
    have hsub : {ω | a ≤ |R i j ω - ρ i j|} ⊆ {ω | a - δ k < |R i j ω - ρ i j|} :=
      fun ω hω ↦ by simp only [Set.mem_ofPred_eq] at hω ⊢; linarith [hδ_pos k]
    exact (MeasureTheory.measureReal_mono hsub (measure_ne_top P _)).trans
      (hSub.tail_bound i j (a - δ k) (sub_pos.mpr (hδ_lt k)))
  let g : ℝ → ℝ := fun x ↦ 2 * Real.exp (-(n : ℝ) * (a - x) ^ 2 / (2 * s₁ ^ 2))
  have hg_cont : Continuous g := by dsimp [g]; continuity
  have hg_tendsto : Filter.Tendsto (fun k ↦ g (δ k)) Filter.atTop
      (nhds (2 * Real.exp (-(n : ℝ) * a ^ 2 / (2 * s₁ ^ 2)))) := by
    have hlim : Filter.Tendsto (fun k ↦ g (δ k)) Filter.atTop (nhds (g 0)) :=
      (hg_cont.tendsto 0).comp hδ_tendsto
    simpa [g] using hlim
  exact ge_of_tendsto hg_tendsto (Filter.Eventually.of_forall hsub_bound)

theorem hasSubgaussianCorrelationConcentration_const {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {p q : ℕ} (ρ : Fin p → Fin q → ℝ) (hρ : ∀ i j, |ρ i j| < 1)
    {n : ℕ} (hn : 3 < n) {s₁ : ℝ} (hs₁ : 0 < s₁) :
    HasSubgaussianCorrelationConcentration P (fun i j _ ↦ ρ i j) ρ n s₁ where
  three_lt_n := hn; s₁_pos := hs₁; rho_abs_lt_one := hρ
  tail_bound := fun i j a ha ↦ by
    rw [show {ω : Ω | a < |ρ i j - ρ i j|} = ∅ by ext; simp [ha.not_gt],
      MeasureTheory.measureReal_empty]; positivity

private lemma abs_truncCorr (ε r : ℝ) : |truncCorr ε r| = truncCorr ε r :=
  abs_of_nonneg (truncCorr_nonneg ε r)

private lemma lt_truncCorr_iff {ε r : ℝ} (hε : 0 ≤ ε) : ε < truncCorr ε r ↔ ε < |r| := by
  by_cases h : ε < |r|
  · simp [h]
  · simp [truncCorr_of_le (not_lt.mp h), h, hε.not_gt]

theorem prob_lt_truncCorr_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p q : ℕ}
    {R : Fin p → Fin q → Ω → ℝ} {ρ : Fin p → Fin q → ℝ} {n : ℕ} {s₁ : ℝ}
    (hSub : HasSubgaussianCorrelationConcentration P R ρ n s₁) {i : Fin p} {j : Fin q}
    (hρ0 : ρ i j = 0) {ε : ℝ} (hε : 0 < ε) :
    P.real {ω | ε < |truncCorr ε (R i j ω)|} ≤ 2 * Real.exp (-(n : ℝ) * ε ^ 2 / (2 * s₁ ^ 2)) := by
  rw [show {ω | ε < |truncCorr ε (R i j ω)|} = {ω | ε < |R i j ω - ρ i j|} by
    ext ω; simp [abs_truncCorr, lt_truncCorr_iff hε.le, hρ0]]
  exact hSub.tail_bound i j ε hε

theorem integral_sq_truncCorr_le_prob {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} (hf_meas : Measurable f) (hf_le : ∀ ω, |f ω| ≤ 1)
    {ε : ℝ} (hε : 0 ≤ ε) :
    ∫ ω, (truncCorr ε (f ω)) ^ 2 ∂P ≤ P.real {ω | ε < |truncCorr ε (f ω)|} := by
  have hmeas_set : MeasurableSet {ω | ε < |f ω|} :=
    measurableSet_lt measurable_const (_root_.continuous_abs.measurable.comp hf_meas)
  have hint_sq : Integrable (fun ω ↦ (truncCorr ε (f ω)) ^ 2) P := by
    refine Integrable.of_mem_Icc 0 1 (((measurable_truncCorr ε hf_meas).pow_const 2).aemeasurable)
      (Filter.Eventually.of_forall fun ω ↦ ⟨sq_nonneg _, ?_⟩)
    nlinarith [truncCorr_le_one ε (hf_le ω), truncCorr_nonneg ε (f ω)]
  have hle_pt : ∀ ω, (truncCorr ε (f ω)) ^ 2 ≤ {ω | ε < |f ω|}.indicator (fun _ ↦ (1 : ℝ)) ω := by
    intro ω; rw [Set.indicator_apply]; by_cases h : ε < |f ω|
    · simp only [Set.mem_ofPred_eq, truncCorr_of_gt h, h, ↓reduceIte]
      nlinarith [abs_nonneg (f ω), hf_le ω]
    · simp [truncCorr_of_le (not_lt.mp h), h]
  calc ∫ ω, (truncCorr ε (f ω)) ^ 2 ∂P
      ≤ ∫ ω, {ω | ε < |f ω|}.indicator (fun _ ↦ (1 : ℝ)) ω ∂P :=
        integral_mono hint_sq ((integrable_const (1 : ℝ)).indicator hmeas_set) hle_pt
    _ = P.real {ω | ε < |truncCorr ε (f ω)|} := by
        rw [MeasureTheory.integral_indicator_const (1 : ℝ) hmeas_set,
          show {ω | ε < |truncCorr ε (f ω)|} = {ω | ε < |f ω|} by
            ext ω; simp [abs_truncCorr, lt_truncCorr_iff hε]]; simp

theorem variance_truncCorr_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p q : ℕ} {R : Fin p → Fin q → Ω → ℝ} {ρ : Fin p → Fin q → ℝ}
    {n : ℕ} {s₁ : ℝ} (hSub : HasSubgaussianCorrelationConcentration P R ρ n s₁) {i : Fin p}
    {j : Fin q} (hR_meas : Measurable (R i j)) (hR_le : ∀ ω, |R i j ω| ≤ 1) (hρ0 : ρ i j = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ProbabilityTheory.variance (fun ω ↦ truncCorr ε (R i j ω)) P ≤
      2 * Real.exp (-(n : ℝ) * ε ^ 2 / (2 * s₁ ^ 2)) :=
  (ProbabilityTheory.variance_le_expectation_sq
    (measurable_truncCorr ε hR_meas).aestronglyMeasurable).trans
    ((integral_sq_truncCorr_le_prob hR_meas hR_le hε.le).trans (prob_lt_truncCorr_le hSub hρ0 hε))

theorem exp_mul_sub_truncCorr_le (a ε r₁ r₂ : ℝ) (hr₁ : |r₁| ≤ 1) (hr₂ : |r₂| ≤ 1) :
    Real.exp (a * (truncCorr ε r₁ - truncCorr ε r₂)) ≤
      1 + (if ε < |r₁| then Real.exp |a| else 0) + (if ε < |r₂| then Real.exp |a| else 0) := by
  have hexp : Real.exp (a * (truncCorr ε r₁ - truncCorr ε r₂)) ≤ Real.exp |a| := by
    apply Real.exp_le_exp.mpr
    have hdiff : |truncCorr ε r₁ - truncCorr ε r₂| ≤ 1 := by
      rw [abs_le]; constructor <;>
        linarith [truncCorr_nonneg ε r₁, truncCorr_le_one ε hr₁,
          truncCorr_nonneg ε r₂, truncCorr_le_one ε hr₂]
    calc a * (truncCorr ε r₁ - truncCorr ε r₂)
        ≤ |a * (truncCorr ε r₁ - truncCorr ε r₂)| := le_abs_self _
      _ = |a| * |truncCorr ε r₁ - truncCorr ε r₂| := abs_mul _ _
      _ ≤ |a| := by simpa using mul_le_mul_of_nonneg_left hdiff (abs_nonneg a)
  by_cases h1 : ε < |r₁|
  · have h2_nonneg : 0 ≤ (if ε < |r₂| then Real.exp |a| else 0) := by split_ifs <;> positivity
    simp only [h1, ↓reduceIte]; linarith
  · by_cases h2 : ε < |r₂|
    · simp only [h1, h2, ↓reduceIte]; linarith
    · simp [truncCorr_of_le (not_lt.mp h1), truncCorr_of_le (not_lt.mp h2), h1, h2]

theorem mgf_sub_truncCorr_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p q : ℕ} {R : Fin p → Fin q → Ω → ℝ} {ρ : Fin p → Fin q → ℝ}
    {n : ℕ} {s₁ : ℝ} (hSub : HasSubgaussianCorrelationConcentration P R ρ n s₁) {i : Fin p}
    {j j' : Fin q} (hR_meas : Measurable (R i j)) (hR'_meas : Measurable (R i j'))
    (hR_le : ∀ ω, |R i j ω| ≤ 1) (hR'_le : ∀ ω, |R i j' ω| ≤ 1) (hρ : ρ i j = 0)
    (hρ' : ρ i j' = 0) {ε : ℝ} (hε : 0 < ε) (a : ℝ) :
    ∫ ω, Real.exp (a * (truncCorr ε (R i j ω) - truncCorr ε (R i j' ω))) ∂P ≤
      1 + 4 * Real.exp (-(n : ℝ) * ε ^ 2 / (2 * s₁ ^ 2) + |a|) := by
  let A : Set Ω := {ω | ε < |R i j ω|}
  let B : Set Ω := {ω | ε < |R i j' ω|}
  let indA : Ω → ℝ := A.indicator (fun _ ↦ Real.exp |a|)
  let indB : Ω → ℝ := B.indicator (fun _ ↦ Real.exp |a|)
  have hA_meas : MeasurableSet A :=
    measurableSet_lt measurable_const (_root_.continuous_abs.measurable.comp hR_meas)
  have hB_meas : MeasurableSet B :=
    measurableSet_lt measurable_const (_root_.continuous_abs.measurable.comp hR'_meas)
  have hint_lhs : Integrable (fun ω ↦ Real.exp (a * (truncCorr ε (R i j ω) - truncCorr ε (R i j'
      ω)))) P := by
    refine ProbabilityTheory.integrable_exp_mul_of_mem_Icc (a := -1) (b := 1)
      ((measurable_truncCorr ε hR_meas).sub (measurable_truncCorr ε hR'_meas)).aemeasurable
      (Filter.Eventually.of_forall fun ω ↦ ⟨?_, ?_⟩)
    · linarith [truncCorr_nonneg ε (R i j ω), truncCorr_le_one ε (hR'_le ω)]
    · linarith [truncCorr_le_one ε (hR_le ω), truncCorr_nonneg ε (R i j' ω)]
  have hint_1 : Integrable (fun _ : Ω ↦ (1 : ℝ)) P := integrable_const (1 : ℝ)
  have hint_A : Integrable indA P := (integrable_const (Real.exp |a|)).indicator hA_meas
  have hint_B : Integrable indB P := (integrable_const (Real.exp |a|)).indicator hB_meas
  have hA_prob : P.real A ≤ 2 * Real.exp (-(n : ℝ) * ε ^ 2 / (2 * s₁ ^ 2)) := by
    rw [show A = {ω | ε < |R i j ω - ρ i j|} by ext ω; simp [A, hρ]]; exact hSub.tail_bound i j ε hε
  have hB_prob : P.real B ≤ 2 * Real.exp (-(n : ℝ) * ε ^ 2 / (2 * s₁ ^ 2)) := by
    rw [show B = {ω | ε < |R i j' ω - ρ i j'|} by ext ω; simp [B, hρ']]
    exact hSub.tail_bound i j' ε hε
  calc ∫ ω, Real.exp (a * (truncCorr ε (R i j ω) - truncCorr ε (R i j' ω))) ∂P
      ≤ ∫ ω, ((1 : ℝ) + indA ω + indB ω) ∂P :=
        integral_mono hint_lhs ((hint_1.add hint_A).add hint_B) fun ω ↦ by
          simpa [indA, indB, A, B, Set.indicator_apply] using
            exp_mul_sub_truncCorr_le a ε (R i j ω) (R i j' ω) (hR_le ω) (hR'_le ω)
    _ = (∫ ω, ((1 : ℝ) + indA ω) ∂P) + ∫ ω, indB ω ∂P := integral_add (hint_1.add hint_A) hint_B
    _ = (∫ _ω, (1 : ℝ) ∂P) + (∫ ω, indA ω ∂P) + ∫ ω, indB ω ∂P := by rw [integral_add hint_1 hint_A]
    _ = 1 + P.real A * Real.exp |a| + P.real B * Real.exp |a| := by
        dsimp [indA, indB]; rw [integral_const, MeasureTheory.integral_indicator_const _ hA_meas,
          MeasureTheory.integral_indicator_const _ hB_meas]; simp [Measure.real, smul_eq_mul]
    _ ≤ 1 + (2 * Real.exp (-(n : ℝ) * ε ^ 2 / (2 * s₁ ^ 2))) * Real.exp |a| +
          (2 * Real.exp (-(n : ℝ) * ε ^ 2 / (2 * s₁ ^ 2))) * Real.exp |a| := by gcongr
    _ = 1 + 4 * Real.exp (-(n : ℝ) * ε ^ 2 / (2 * s₁ ^ 2) + |a|) := by rw [Real.exp_add]; ring

/-! ### Section 6.6: Equivalence between sub-Gaussian tail concentration and MGF bounds -/

private lemma integral_two_mul_pow_odd_mul_exp_neg_sq_le (m : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    ∫ t in (0 : ℝ)..R, 2 * t ^ (2 * m + 1) * Real.exp (-t ^ 2) ≤ (m.factorial : ℝ) := by
  induction m with
  | zero =>
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) R,
        HasDerivAt (fun x : ℝ ↦ -Real.exp (-x ^ 2)) (2 * t ^ 1 * Real.exp (-t ^ 2)) t := by
      intro t _
      convert ((hasDerivAt_pow 2 t).neg.exp).neg using 1; dsimp; simp only [pow_one]; ring
    have hint : IntervalIntegrable (fun t : ℝ ↦ 2 * t ^ 1 * Real.exp (-t ^ 2)) volume 0 R :=
      (by continuity : Continuous fun t : ℝ ↦ 2 * t ^ 1 * Real.exp (-t ^ 2)).intervalIntegrable 0 R
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp only [Nat.factorial_zero, Nat.cast_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, neg_zero, Real.exp_zero, sub_neg_eq_add]
    linarith [Real.exp_pos (-R ^ 2)]
  | succ m ih =>
    let F : ℝ → ℝ := fun x ↦ -(x ^ (2 * m + 2)) * Real.exp (-x ^ 2)
    let F' : ℝ → ℝ := fun x ↦ 2 * x ^ (2 * (m + 1) + 1) * Real.exp (-x ^ 2) -
      ((m : ℝ) + 1) * (2 * x ^ (2 * m + 1) * Real.exp (-x ^ 2))
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) R, HasDerivAt F (F' t) t := by
      intro t _; convert ((hasDerivAt_pow (2 * m + 2) t).neg.mul ((hasDerivAt_pow 2 t).neg.exp))
        using 1
      dsimp [F']; push_cast; rw [show 2 * (m + 1) + 1 = (2 * m + 2) + 1 by omega, pow_succ]; ring
    have h1 : IntervalIntegrable (fun x : ℝ ↦ 2 * x ^ (2 * (m + 1) + 1) * Real.exp (-x ^ 2))
        volume 0 R :=
      (by continuity : Continuous fun x : ℝ ↦
        2 * x ^ (2 * (m + 1) + 1) * Real.exp (-x ^ 2)).intervalIntegrable 0 R
    have h2 : IntervalIntegrable
        (fun x : ℝ ↦ ((m : ℝ) + 1) * (2 * x ^ (2 * m + 1) * Real.exp (-x ^ 2))) volume 0 R :=
      (by continuity : Continuous fun x : ℝ ↦
        ((m : ℝ) + 1) * (2 * x ^ (2 * m + 1) * Real.exp (-x ^ 2))).intervalIntegrable 0 R
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (h1.sub h2)
    rw [intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul] at hftc
    have hF0 : F 0 = 0 := by dsimp [F]; rw [zero_pow (by omega)]; ring
    have hFR : F R ≤ 0 := by
      dsimp [F]; have : 0 ≤ R ^ (2 * m + 2) * Real.exp (-R ^ 2) := by positivity
      linarith
    calc ∫ x in (0 : ℝ)..R, 2 * x ^ (2 * (m + 1) + 1) * Real.exp (-x ^ 2)
        ≤ ((m : ℝ) + 1) * ∫ x in (0 : ℝ)..R, 2 * x ^ (2 * m + 1) * Real.exp (-x ^ 2) := by linarith
      _ ≤ ((m : ℝ) + 1) * (m.factorial : ℝ) := mul_le_mul_of_nonneg_left ih (by positivity)
      _ = ((m + 1).factorial : ℝ) := by rw [Nat.factorial_succ]; push_cast; ring

theorem integral_Icc_pow_mul_exp_neg_sq_le {k : ℕ} (hk : 1 ≤ k) {R : ℝ} (hR : 0 ≤ R) :
    ∫ t in (0 : ℝ)..R, (2 * k : ℝ) * t ^ (2 * k - 1) * Real.exp (-t ^ 2) ≤ (k.factorial : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hfun : (fun t : ℝ ↦ (2 * (m + 1 : ℕ) : ℝ) * t ^ (2 * (m + 1) - 1) * Real.exp (-t ^ 2)) =
      fun t : ℝ ↦ ((m : ℝ) + 1) * (2 * t ^ (2 * m + 1) * Real.exp (-t ^ 2)) := by
    ext t; rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega]; push_cast; ring
  rw [hfun, intervalIntegral.integral_const_mul]
  calc ((m : ℝ) + 1) * ∫ t in (0 : ℝ)..R, 2 * t ^ (2 * m + 1) * Real.exp (-t ^ 2)
      ≤ ((m : ℝ) + 1) * (m.factorial : ℝ) :=
        mul_le_mul_of_nonneg_left (integral_two_mul_pow_odd_mul_exp_neg_sq_le m hR) (by positivity)
    _ = ((m + 1).factorial : ℝ) := by rw [Nat.factorial_succ]; push_cast; ring

theorem abs_pow_even_integral_le_of_exp_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX_meas : Measurable X) {C : ℝ} (hC : 0 ≤ C)
    (htail : ∀ t : ℝ, 0 < t → P.real {ω | t ≤ |X ω|} ≤ C * Real.exp (-t ^ 2))
    {k : ℕ} (hk : 1 ≤ k) :
    Integrable (fun ω ↦ X ω ^ (2 * k)) P ∧
      ∫ ω, X ω ^ (2 * k) ∂P ≤ C * (k.factorial : ℝ) ∧
      ∫ ω, X ω ^ (2 * k) ∂P ≤ C * (k : ℝ) ^ k := by
  have hp_pos : 0 < 2 * (k : ℝ) := by positivity
  have hlc := MeasureTheory.lintegral_rpow_eq_lintegral_meas_le_mul (μ := P)
    (Filter.Eventually.of_forall fun ω ↦ abs_nonneg (X ω))
    (_root_.continuous_abs.measurable.comp hX_meas).aemeasurable hp_pos
  have hpow_eq : ∀ ω, |X ω| ^ (2 * (k : ℝ)) = X ω ^ (2 * k) := fun ω ↦ by
    rw [show 2 * (k : ℝ) = ((2 * k : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast, pow_mul, sq_abs, ← pow_mul]
  simp_rw [hpow_eq] at hlc
  let g : ℝ → ℝ := fun t ↦ C * ((2 * k : ℝ) * t ^ (2 * k - 1) * Real.exp (-t ^ 2))
  have hmeas_le : ∀ t ∈ Set.Ioi (0 : ℝ),
      ENNReal.ofReal (2 * (k : ℝ)) * (P {ω | t ≤ |X ω|} * ENNReal.ofReal (t ^ (2 * (k : ℝ) - 1))) ≤
        ENNReal.ofReal (g t) := by
    rintro t (ht : 0 < t)
    have hrpow : t ^ (2 * (k : ℝ) - 1) = t ^ (2 * k - 1) := by
      rw [show 2 * (k : ℝ) - 1 = ((2 * k - 1 : ℕ) : ℝ) by
        rw [Nat.cast_sub (by omega)]; push_cast; ring, Real.rpow_natCast]
    rw [← ENNReal.ofReal_toReal (measure_ne_top P _), hrpow,
      ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hmul := mul_le_mul_of_nonneg_left (htail t ht) (by positivity : 0 ≤ (2 * k : ℝ))
    have hmul2 := mul_le_mul_of_nonneg_right hmul (pow_nonneg ht.le (2 * k - 1))
    dsimp [Measure.real, g] at *; linarith
  have hioi_le : ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (g t) ≤
      ENNReal.ofReal (C * (k.factorial : ℝ)) := by
    let sN : ℕ → ℝ → ℝ≥0∞ := fun N ↦ (Set.Ioc (0 : ℝ) (N : ℝ)).indicator (ENNReal.ofReal ∘ g)
    have hsup_eq : (fun t ↦ ENNReal.ofReal (g t)) =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
        fun t ↦ ⨆ N : ℕ, sN N t := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      obtain ⟨N, hN⟩ := exists_nat_gt t
      exact le_antisymm (le_iSup_of_le N (by simp [sN, ht, hN.le]))
        (iSup_le fun _ ↦ Set.indicator_le_self _ _ t)
    rw [lintegral_congr_ae hsup_eq, lintegral_iSup
      (fun N ↦ (ENNReal.measurable_ofReal.comp (by continuity : Continuous g).measurable).indicator
        measurableSet_Ioc)
      (fun _ _ hN t ↦ Set.indicator_le_indicator_of_subset
        (Set.Ioc_subset_Ioc_right (Nat.cast_le.mpr hN)) (fun _ ↦ zero_le) t)]
    refine iSup_le fun N ↦ ?_
    rw [lintegral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
      Set.inter_eq_left.mpr Set.Ioc_subset_Ioi_self]
    simp only [Function.comp_apply]
    rw [← ofReal_integral_eq_lintegral_ofReal
        ((by continuity : Continuous g).intervalIntegrable 0 (N : ℝ)).1
        (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht; dsimp [g]
            have : 0 ≤ t := ht.1.le; positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← intervalIntegral.integral_of_le (Nat.cast_nonneg N)]
    dsimp [g]; rw [intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left (integral_Icc_pow_mul_exp_neg_sq_le hk (Nat.cast_nonneg N)) hC
  have hlint_le : ∫⁻ ω, ENNReal.ofReal (X ω ^ (2 * k)) ∂P ≤
      ENNReal.ofReal (C * (k.factorial : ℝ)) := by
    rw [hlc, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact (setLIntegral_mono' measurableSet_Ioi hmeas_le).trans hioi_le
  have hX2k_nn : ∀ ω, 0 ≤ X ω ^ (2 * k) := fun ω ↦ by
    rw [pow_mul]; exact pow_nonneg (sq_nonneg _) k
  have hint : Integrable (fun ω ↦ X ω ^ (2 * k)) P :=
    (MeasureTheory.lintegral_ofReal_ne_top_iff_integrable
      (hX_meas.pow_const (2 * k)).aestronglyMeasurable (Filter.Eventually.of_forall hX2k_nn)).mp
      (lt_of_le_of_lt hlint_le ENNReal.ofReal_lt_top).ne
  have hbound_fac : ∫ ω, X ω ^ (2 * k) ∂P ≤ C * (k.factorial : ℝ) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall hX2k_nn)] at hlint_le
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hlint_le
  exact ⟨hint, hbound_fac, hbound_fac.trans
    (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.factorial_le_pow k) hC)⟩

theorem quad_mgf_le_of_exp_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX_meas : Measurable X) {C : ℝ} (hC : 0 ≤ C)
    (htail : ∀ t : ℝ, 0 < t → P.real {ω | t ≤ |X ω|} ≤ C * Real.exp (-t ^ 2))
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1 / 2) :
    Integrable (fun ω ↦ Real.exp (c * X ω ^ 2)) P ∧
      ∫ ω, Real.exp (c * X ω ^ 2) ∂P ≤ 1 + C * (c / (1 - c)) := by
  let term : ℕ → Ω → ℝ := fun k ω ↦ c ^ k * X ω ^ (2 * k) / (k.factorial : ℝ)
  have hterm_nn : ∀ k ω, 0 ≤ term k ω := fun k ω ↦ by
    dsimp [term]; have : 0 ≤ X ω ^ (2 * k) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) k
    positivity
  have hofReal_tsum : ∀ ω, ENNReal.ofReal (Real.exp (c * X ω ^ 2)) =
      ∑' k : ℕ, ENNReal.ofReal (term k ω) := fun ω ↦ by
    rw [show Real.exp (c * X ω ^ 2) = ∑' k : ℕ, term k ω by
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
      refine tsum_congr fun k ↦ ?_; dsimp [term]; rw [mul_pow, ← pow_mul]]
    refine ENNReal.ofReal_tsum_of_nonneg (fun k ↦ hterm_nn k ω) ?_
    refine (NormedSpace.expSeries_div_summable (c * X ω ^ 2)).congr fun k ↦ ?_
    dsimp [term]; rw [mul_pow, ← pow_mul]
  have hlint_eq : ∫⁻ ω, ENNReal.ofReal (Real.exp (c * X ω ^ 2)) ∂P =
      ∑' k : ℕ, ∫⁻ ω, ENNReal.ofReal (term k ω) ∂P := by
    simp_rw [hofReal_tsum]
    exact MeasureTheory.lintegral_tsum fun k ↦ (ENNReal.measurable_ofReal.comp
      (((hX_meas.pow_const (2 * k)).const_mul (c ^ k)).div_const _)).aemeasurable
  have h0 : ∫⁻ ω, ENNReal.ofReal (term 0 ω) ∂P = ENNReal.ofReal 1 := by
    rw [show (fun ω ↦ ENNReal.ofReal (term 0 ω)) = fun _ ↦ (1 : ℝ≥0∞) by ext ω; simp [term],
      lintegral_const, measure_univ, mul_one, ENNReal.ofReal_one]
  have hsucc : ∀ m : ℕ,
      ∫⁻ ω, ENNReal.ofReal (term (m + 1) ω) ∂P ≤ ENNReal.ofReal (C * c ^ (m + 1)) := fun m ↦ by
    obtain ⟨hint_m, hbound_m, _⟩ :=
      abs_pow_even_integral_le_of_exp_tail hX_meas hC htail (by omega : 1 ≤ m + 1)
    rw [← ofReal_integral_eq_lintegral_ofReal ((hint_m.const_mul (c ^ (m + 1))).div_const _)
      (Filter.Eventually.of_forall (hterm_nn (m + 1)))]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [integral_div, integral_const_mul, div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos _))]
    calc c ^ (m + 1) * ∫ ω, X ω ^ (2 * (m + 1)) ∂P
        ≤ c ^ (m + 1) * (C * ((m + 1).factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left hbound_m (pow_nonneg hc0 _)
      _ = C * c ^ (m + 1) * ((m + 1).factorial : ℝ) := by ring
  have hb_sum : Summable (fun k : ℕ ↦ if k = 0 then (0 : ℝ) else C * c ^ k) :=
    ((summable_geometric_of_lt_one hc0 (by linarith)).mul_left C).congr_atTop
      (Filter.eventually_atTop.mpr ⟨1, fun k hk ↦ by simp [Nat.ne_of_gt hk]⟩)
  have hgeom_ite : ∑' k : ℕ, ENNReal.ofReal (if k = 0 then (0 : ℝ) else C * c ^ k) =
      ENNReal.ofReal (C * (c / (1 - c))) := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by split_ifs <;> positivity) hb_sum]; congr 1
    have hsplit_r := hb_sum.tsum_eq_zero_add
    simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, zero_add] at hsplit_r
    rw [hsplit_r, show (fun m : ℕ ↦ C * c ^ (m + 1)) = fun m : ℕ ↦ (C * c) * c ^ m by
      ext m; rw [pow_succ]; ring, tsum_mul_left, tsum_geometric_of_lt_one hc0 (by linarith),
      div_eq_mul_inv]; ring
  have h1c : 0 < 1 - c := by linarith
  have hlint_total : ∫⁻ ω, ENNReal.ofReal (Real.exp (c * X ω ^ 2)) ∂P ≤
      ENNReal.ofReal (1 + C * (c / (1 - c))) := by
    rw [hlint_eq, tsum_eq_add_tsum_ite (0 : ℕ), h0, ENNReal.ofReal_add zero_le_one (by positivity)]
    refine add_le_add le_rfl ((tsum_le_tsum fun k ↦ ?_).trans_eq hgeom_ite)
    cases k with | zero => simp | succ m => simpa using hsucc m
  have hint_exp : Integrable (fun ω ↦ Real.exp (c * X ω ^ 2)) P :=
    (MeasureTheory.lintegral_ofReal_ne_top_iff_integrable
      ((hX_meas.pow_const 2).const_mul c).exp.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ (Real.exp_pos _).le)).mp
      (lt_of_le_of_lt hlint_total ENNReal.ofReal_lt_top).ne
  have hbound : ∫ ω, Real.exp (c * X ω ^ 2) ∂P ≤ 1 + C * (c / (1 - c)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint_exp
      (Filter.Eventually.of_forall fun ω ↦ (Real.exp_pos _).le)] at hlint_total
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hlint_total
  exact ⟨hint_exp, hbound⟩

private lemma standardized_corr_tail_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {p q : ℕ} {R : Fin p → Fin q → Ω → ℝ} {ρ : Fin p → Fin q → ℝ}
    {n : ℕ} {s₁ : ℝ} (hSub : HasSubgaussianCorrelationConcentration P R ρ n s₁) (i : Fin p)
    (j : Fin q) {t : ℝ} (ht : 0 < t) :
    P.real {ω | t ≤ |Real.sqrt (n : ℝ) * (R i j ω - ρ i j) / (Real.sqrt 2 * s₁)|} ≤
      2 * Real.exp (-t ^ 2) := by
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (by have := hSub.three_lt_n; omega)
  have hs₁_pos : 0 < s₁ := hSub.s₁_pos
  have hsqrt_n : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hden_pos : 0 < Real.sqrt 2 * s₁ := mul_pos (Real.sqrt_pos.mpr two_pos) hs₁_pos
  let a : ℝ := t * (Real.sqrt 2 * s₁) / Real.sqrt (n : ℝ)
  have hset : {ω | t ≤ |Real.sqrt (n : ℝ) * (R i j ω - ρ i j) / (Real.sqrt 2 * s₁)|} =
      {ω | a ≤ |R i j ω - ρ i j|} := by
    ext ω; simp only [Set.mem_ofPred_eq, abs_div, abs_mul,
      abs_of_pos hsqrt_n, abs_of_pos hden_pos, a]
    rw [le_div_iff₀ hden_pos, div_le_iff₀ hsqrt_n]; ring_nf
  have hexp : -(n : ℝ) * a ^ 2 / (2 * s₁ ^ 2) = -t ^ 2 := by
    dsimp [a]; simp only [div_pow, mul_pow, Real.sq_sqrt two_pos.le, Real.sq_sqrt hn_pos.le]
    field_simp [hn_pos.ne', hs₁_pos.ne']
  rw [hset, ← hexp]; exact hSub.tail_bound_le i j a (by positivity)

private lemma sample_corr_mgf_le_quarter {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p q : ℕ} {R : Fin p → Fin q → Ω → ℝ} {ρ : Fin p → Fin q → ℝ}
    {n : ℕ} {s₁ : ℝ} (hSub : HasSubgaussianCorrelationConcentration P R ρ n s₁) {i : Fin p}
    {j : Fin q} (hR_meas : Measurable (R i j)) (lam : ℝ) :
    let μ := lam * (Real.sqrt 2 * s₁) / Real.sqrt (n : ℝ)
    Integrable (fun ω ↦ Real.exp (lam * (R i j ω - ρ i j))) P ∧
      ∫ ω, Real.exp (lam * (R i j ω - ρ i j)) ∂P ≤
        Real.exp (μ ^ 2) * ∫ ω, Real.exp ((1 / 4 : ℝ) *
          (Real.sqrt (n : ℝ) * (R i j ω - ρ i j) / (Real.sqrt 2 * s₁)) ^ 2) ∂P ∧
      ∫ ω, Real.exp ((1 / 4 : ℝ) *
        (Real.sqrt (n : ℝ) * (R i j ω - ρ i j) / (Real.sqrt 2 * s₁)) ^ 2) ∂P ≤
        1 + 2 * ((1 / 4 : ℝ) / (1 - 1 / 4)) := by
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (by have := hSub.three_lt_n; omega)
  have hs₁_pos : 0 < s₁ := hSub.s₁_pos
  have hsqrt_n : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hsqrt_2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  let X : Ω → ℝ := fun ω ↦ Real.sqrt (n : ℝ) * (R i j ω - ρ i j) / (Real.sqrt 2 * s₁)
  have hX_meas : Measurable X := ((hR_meas.sub measurable_const).const_mul _).div_const _
  let μ : ℝ := lam * (Real.sqrt 2 * s₁) / Real.sqrt (n : ℝ)
  have hfun : (fun ω ↦ Real.exp (lam * (R i j ω - ρ i j))) = fun ω ↦ Real.exp (μ * X ω) := by
    ext ω; congr 1; dsimp [μ, X]; field_simp [hsqrt_n.ne', hsqrt_2.ne', hs₁_pos.ne']
  obtain ⟨hint_q, hbound_q⟩ := quad_mgf_le_of_exp_tail hX_meas zero_le_two
    (fun t ht ↦ standardized_corr_tail_le hSub i j ht) (by norm_num) (by norm_num : (1 / 4 : ℝ) ≤
      1 / 2)
  have hpt : ∀ ω, Real.exp (μ * X ω) ≤ Real.exp (μ ^ 2) * Real.exp ((1 / 4 : ℝ) * X ω ^ 2) :=
    fun ω ↦ by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (μ -
      X ω / 2)])
  have hint_mu : Integrable (fun ω ↦ Real.exp (μ * X ω)) P := by
    refine Integrable.mono' (hint_q.const_mul (Real.exp (μ ^ 2)))
      ((hX_meas.const_mul μ).exp.aestronglyMeasurable) (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact hpt ω
  exact ⟨hfun ▸ hint_mu,
    (by
      rw [hfun, ← integral_const_mul]
      exact integral_mono hint_mu (hint_q.const_mul _) hpt),
    hbound_q⟩

/-- Linear MGF bound for a centered sub-Gaussian sample correlation, proved
directly from `HasSubgaussianCorrelationConcentration` without unproved bridge hypotheses. -/
theorem sample_corr_mgf_bound_of_subgaussian_centered {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {p q : ℕ} {R : Fin p → Fin q → Ω → ℝ}
    {ρ : Fin p → Fin q → ℝ} {n : ℕ} {s₁ : ℝ}
    (hSub : HasSubgaussianCorrelationConcentration P R ρ n s₁) {i : Fin p} {j : Fin q}
    (hR_meas : Measurable (R i j)) (h_zero : ∫ ω, (R i j ω - ρ i j) ∂P = 0) (lam : ℝ) :
    ∫ ω, Real.exp (lam * (R i j ω - ρ i j)) ∂P ≤
      Real.exp (8 * Real.exp 1 * s₁ ^ 2 * lam ^ 2 / (n : ℝ)) := by
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (by have := hSub.three_lt_n; omega)
  have hs₁_pos : 0 < s₁ := hSub.s₁_pos
  have hsqrt_n : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hsqrt_2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  let X : Ω → ℝ := fun ω ↦ Real.sqrt (n : ℝ) * (R i j ω - ρ i j) / (Real.sqrt 2 * s₁)
  have hX_meas : Measurable X := ((hR_meas.sub measurable_const).const_mul _).div_const _
  have htail_X : ∀ t : ℝ, 0 < t → P.real {ω | t ≤ |X ω|} ≤ 2 * Real.exp (-t ^ 2) :=
    fun t ht ↦ standardized_corr_tail_le hSub i j ht
  let μ : ℝ := lam * (Real.sqrt 2 * s₁) / Real.sqrt (n : ℝ)
  have hfun : (fun ω ↦ Real.exp (lam * (R i j ω - ρ i j))) = fun ω ↦ Real.exp (μ * X ω) := by
    ext ω; congr 1; dsimp [μ, X]; field_simp [hsqrt_n.ne', hsqrt_2.ne', hs₁_pos.ne']
  have hμ_sq : 4 * Real.exp 1 * μ ^ 2 = 8 * Real.exp 1 * s₁ ^ 2 * lam ^ 2 / (n : ℝ) := by
    dsimp [μ]; simp only [div_pow, mul_pow, Real.sq_sqrt two_pos.le, Real.sq_sqrt hn_pos.le]; ring
  rw [← hμ_sq]
  by_cases hμ : μ ^ 2 ≤ 1 / 2
  · obtain ⟨hint_X2, _, _⟩ :=
      abs_pow_even_integral_le_of_exp_tail hX_meas zero_le_two htail_X le_rfl
    have hX_int : Integrable X P := by
      refine Integrable.mono' ((integrable_const (1 : ℝ)).add hint_X2) hX_meas.aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω ↦ ?_)
      simp only [Pi.add_apply, mul_one, Real.norm_eq_abs]
      nlinarith [sq_nonneg (|X ω| - 1), sq_abs (X ω)]
    have hX_zero : ∫ ω, X ω ∂P = 0 := by
      dsimp [X]; simp_rw [div_eq_inv_mul, ← mul_assoc]; rw [integral_const_mul, h_zero, mul_zero]
    obtain ⟨hint_q, hbound_q⟩ :=
      quad_mgf_le_of_exp_tail hX_meas zero_le_two htail_X (sq_nonneg μ) hμ
    have hpt : ∀ ω, Real.exp (μ * X ω) ≤ μ * X ω + Real.exp (μ ^ 2 * X ω ^ 2) := fun ω ↦ by
      have h1 := Real.add_one_le_exp (μ ^ 2 * X ω ^ 2)
      by_cases habs : |μ * X ω| ≤ 1
      · linarith [(abs_le.mp (Real.abs_exp_sub_one_sub_id_le habs)).2]
      · push Not at habs; rw [lt_abs] at habs; rcases habs with hgt | hlt
        · linarith [Real.exp_le_exp.mpr (show μ * X ω ≤
            μ ^ 2 * X ω ^ 2 by rw [← mul_pow]; nlinarith)]
        · have hexp : Real.exp (μ * X ω) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
          have hsq : -(μ * X ω) ≤ μ ^ 2 * X ω ^ 2 := by rw [← mul_pow]; nlinarith
          linarith
    rw [hfun]
    calc ∫ ω, Real.exp (μ * X ω) ∂P
        ≤ ∫ ω, (μ * X ω + Real.exp (μ ^ 2 * X ω ^ 2)) ∂P :=
          integral_mono (hfun ▸ (sample_corr_mgf_le_quarter hSub hR_meas lam).1)
            ((hX_int.const_mul μ).add hint_q) hpt
      _ = ∫ ω, Real.exp (μ ^ 2 * X ω ^ 2) ∂P := by
          rw [integral_add (hX_int.const_mul μ) hint_q, integral_const_mul, hX_zero, mul_zero,
            zero_add]
      _ ≤ 1 + 2 * (μ ^ 2 / (1 - μ ^ 2)) := hbound_q
      _ ≤ 1 + 4 * μ ^ 2 := by
          have : μ ^ 2 / (1 - μ ^ 2) ≤ 2 * μ ^ 2 := by
            rw [div_le_iff₀ (by linarith)]; nlinarith [sq_nonneg μ]
          linarith
      _ ≤ Real.exp (4 * μ ^ 2) := by linarith [Real.add_one_le_exp (4 * μ ^ 2)]
      _ ≤ Real.exp (4 * Real.exp 1 * μ ^ 2) :=
          Real.exp_le_exp.mpr (by nlinarith [Real.one_le_exp zero_le_one, sq_nonneg μ])
  · push Not at hμ
    obtain ⟨_, hstep1, hstep2⟩ := sample_corr_mgf_le_quarter hSub hR_meas lam
    have hq_exp1 : ∫ ω, Real.exp ((1 / 4 : ℝ) * X ω ^ 2) ∂P ≤ Real.exp 1 :=
      hstep2.trans ((by norm_num : (1 : ℝ) + 2 * ((1 / 4 : ℝ) / (1 - 1 / 4)) ≤ 1 + 1).trans
        (by linarith [Real.add_one_le_exp 1]))
    calc ∫ ω, Real.exp (lam * (R i j ω - ρ i j)) ∂P
        ≤ Real.exp (μ ^ 2) * ∫ ω, Real.exp ((1 / 4 : ℝ) * X ω ^ 2) ∂P := hstep1
      _ ≤ Real.exp (μ ^ 2) * Real.exp 1 := mul_le_mul_of_nonneg_left hq_exp1 (Real.exp_nonneg _)
      _ = Real.exp (μ ^ 2 + 1) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (4 * Real.exp 1 * μ ^ 2) :=
          Real.exp_le_exp.mpr (by nlinarith [Real.one_le_exp zero_le_one])

theorem sample_corr_mgf_bound_of_subgaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p q : ℕ} {R : Fin p → Fin q → Ω → ℝ} {ρ : Fin p → Fin q → ℝ}
    {n : ℕ} {s₁ : ℝ} (hSub : HasSubgaussianCorrelationConcentration P R ρ n s₁) {i : Fin p}
    {j : Fin q} (hR_meas : Measurable (R i j)) (lam : ℝ) :
    ∫ ω, Real.exp (lam * (R i j ω - ρ i j)) ∂P ≤
      2 * Real.exp (4 * s₁ ^ 2 * lam ^ 2 / (n : ℝ)) := by
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (by have := hSub.three_lt_n; omega)
  let μ : ℝ := lam * (Real.sqrt 2 * s₁) / Real.sqrt (n : ℝ)
  obtain ⟨_, hstep1, hstep2⟩ := sample_corr_mgf_le_quarter hSub hR_meas lam
  have hμ_sq_le : μ ^ 2 ≤ 4 * s₁ ^ 2 * lam ^ 2 / (n : ℝ) := by
    have hμ_eq : μ ^ 2 = 2 * s₁ ^ 2 * lam ^ 2 / (n : ℝ) := by
      dsimp [μ]; simp only [div_pow, mul_pow, Real.sq_sqrt two_pos.le, Real.sq_sqrt hn_pos.le]; ring
    rw [hμ_eq]
    exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg s₁, sq_nonneg lam]) hn_pos.le
  calc ∫ ω, Real.exp (lam * (R i j ω - ρ i j)) ∂P
      ≤ Real.exp (μ ^ 2) * _ := hstep1
    _ ≤ Real.exp (μ ^ 2) * 2 :=
        mul_le_mul_of_nonneg_left (hstep2.trans (by norm_num)) (Real.exp_nonneg _)
    _ = 2 * Real.exp (μ ^ 2) := by ring
    _ ≤ 2 * Real.exp (4 * s₁ ^ 2 * lam ^ 2 / (n : ℝ)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hμ_sq_le) zero_le_two

theorem subgaussian_tail_of_mgf_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {R_ij : Ω → ℝ} {θ_ij s₃ s₄ : ℝ} {n : ℕ} (hn : 0 < n) (hs₄ : 0 < s₄)
    (h_int : ∀ lam : ℝ, Integrable (fun ω ↦ Real.exp (lam * (R_ij ω - θ_ij))) P)
    (h_mgf : ∀ lam : ℝ, ∫ ω, Real.exp (lam * (R_ij ω - θ_ij)) ∂P ≤
      s₃ * Real.exp (s₄ ^ 2 * lam ^ 2 / (n : ℝ))) {t : ℝ} (ht : 0 < t) :
    P.real {ω | t ≤ |R_ij ω - θ_ij|} ≤ 2 * s₃ * Real.exp (-(n : ℝ) * t ^ 2 / (4 * s₄ ^ 2)) := by
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hs₄_sq : 0 < s₄ ^ 2 := sq_pos_of_pos hs₄
  let lam₀ : ℝ := (n : ℝ) * t / (2 * s₄ ^ 2)
  have hlam₀ : 0 ≤ lam₀ := by positivity
  have hexp_ident : -lam₀ * t + s₄ ^ 2 * lam₀ ^ 2 / (n : ℝ) = -(n : ℝ) * t ^ 2 / (4 * s₄ ^ 2) := by
    dsimp [lam₀]; field_simp [hn_pos.ne', hs₄_sq.ne']; ring
  have hupper : P.real {ω | t ≤ R_ij ω - θ_ij} ≤
      s₃ * Real.exp (-(n : ℝ) * t ^ 2 / (4 * s₄ ^ 2)) := by
    have hch := ProbabilityTheory.measure_ge_le_exp_mul_mgf (X := fun ω ↦ R_ij ω - θ_ij) t hlam₀
      (h_int lam₀)
    unfold ProbabilityTheory.mgf at hch
    calc P.real {ω | t ≤ R_ij ω - θ_ij}
        ≤ Real.exp (-lam₀ * t) * (s₃ * Real.exp (s₄ ^ 2 * lam₀ ^ 2 / (n : ℝ))) :=
          hch.trans (mul_le_mul_of_nonneg_left (h_mgf lam₀) (Real.exp_nonneg _))
      _ = s₃ * Real.exp (-(n : ℝ) * t ^ 2 / (4 * s₄ ^ 2)) := by
          rw [← hexp_ident, Real.exp_add]; ring
  have hlower : P.real {ω | R_ij ω - θ_ij ≤ -t} ≤
      s₃ * Real.exp (-(n : ℝ) * t ^ 2 / (4 * s₄ ^ 2)) := by
    have hch := ProbabilityTheory.measure_le_le_exp_mul_mgf (X := fun ω ↦ R_ij ω - θ_ij) (-t)
      (neg_nonpos.mpr hlam₀) (h_int (-lam₀))
    unfold ProbabilityTheory.mgf at hch
    rw [show -(-lam₀) * (-t) = -lam₀ * t by ring] at hch
    calc P.real {ω | R_ij ω - θ_ij ≤ -t}
        ≤ Real.exp (-lam₀ * t) * (s₃ * Real.exp (s₄ ^ 2 * (-lam₀) ^ 2 / (n : ℝ))) :=
          hch.trans (mul_le_mul_of_nonneg_left (h_mgf (-lam₀)) (Real.exp_nonneg _))
      _ = s₃ * Real.exp (-(n : ℝ) * t ^ 2 / (4 * s₄ ^ 2)) := by
          rw [← hexp_ident, neg_sq, Real.exp_add]; ring
  have hsub : {ω | t ≤ |R_ij ω - θ_ij|} ⊆ {ω | t ≤ R_ij ω - θ_ij} ∪ {ω | R_ij ω - θ_ij ≤ -t} :=
    fun _ hω ↦ (le_abs.mp hω).elim Or.inl fun h2 ↦ Or.inr (le_neg.mp h2)
  calc P.real {ω | t ≤ |R_ij ω - θ_ij|}
      ≤ P.real {ω | t ≤ R_ij ω - θ_ij} + P.real {ω | R_ij ω - θ_ij ≤ -t} :=
        (MeasureTheory.measureReal_mono hsub (measure_ne_top P _)).trans
          (MeasureTheory.measureReal_union_le _ _)
    _ ≤ 2 * s₃ * Real.exp (-(n : ℝ) * t ^ 2 / (4 * s₄ ^ 2)) := by linarith

theorem subgaussian_tail_lt_of_mgf_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {R_ij : Ω → ℝ} {θ_ij s₃ s₄ : ℝ} {n : ℕ} (hn : 0 < n) (hs₄ : 0 < s₄)
    (h_int : ∀ lam : ℝ, Integrable (fun ω ↦ Real.exp (lam * (R_ij ω - θ_ij))) P)
    (h_mgf : ∀ lam : ℝ, ∫ ω, Real.exp (lam * (R_ij ω - θ_ij)) ∂P ≤
      s₃ * Real.exp (s₄ ^ 2 * lam ^ 2 / (n : ℝ))) {t : ℝ} (ht : 0 < t) :
    P.real {ω | t < |R_ij ω - θ_ij|} ≤ 2 * s₃ * Real.exp (-(n : ℝ) * t ^ 2 / (4 * s₄ ^ 2)) :=
  (MeasureTheory.measureReal_mono
    (Set.ofPred_subset_ofPred.mpr fun _ hω ↦ le_of_lt hω)
    (measure_ne_top P _)).trans
    (subgaussian_tail_of_mgf_bound hn hs₄ h_int h_mgf ht)

end Papers.arxiv_2606_03018
