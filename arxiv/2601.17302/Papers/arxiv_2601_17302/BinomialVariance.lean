module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John H. J. Einmahl, Yi He, "Tighter
   confidence intervals for quantiles of heterogeneous data", arXiv:2601.17302,
   https://arxiv.org/abs/2601.17302. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_17302.VarianceEstimator

import Mathlib.Probability.Independence.Integration

/-!
# Binomial Falling Factorial Moments and Consistency of the Oracle Variance Estimator

Formalizes the binomial falling factorial moment formula of Iyer (1958), the resulting first four
raw moments of the within-group sublevel count $M_j(q)$, the exact variance and upper bound for
$M_j(m_j - M_j)$, the variance bound $\mathrm{var}(\widetilde{V}(\tau) / V_n(\tau)) \le
(n V_n(\tau))^{-1}$, and convergence in probability $\widetilde{V}(\tau) / V_n(\tau) \to_p 1$
(Equation (2), ) from Section 4 of Einmahl and He
(`arXiv:2601.17302v1`).

## Main declarations

- `Papers.arxiv_2601_17302.integral_fallingFact_groupSublevelCount`:
  binomial falling factorial moments $E[(M_I)_r] = (|I|)_r p^r$ (Iyer 1958).
- `Papers.arxiv_2601_17302.integral_groupSublevelCount`,
  `Papers.arxiv_2601_17302.integral_groupSublevelCount_sq`,
  `Papers.arxiv_2601_17302.integral_groupSublevelCount_cube`,
  `Papers.arxiv_2601_17302.integral_groupSublevelCount_pow_four`:
  first four raw moments of the within-group binomial count $M_I$.
- `Papers.arxiv_2601_17302.variance_groupSublevelCount_mul_sub`,
  `Papers.arxiv_2601_17302.variance_groupSublevelCount_mul_sub_le`:
  exact variance of $M_I(|I| - M_I)$ and upper bound for $|I| \ge 2$.
- `Papers.arxiv_2601_17302.variance_oracleQuantileVar_div_le`:
  variance bound $\mathrm{var}(\widetilde{V}(\tau) / V_n(\tau)) \le (n V_n(\tau))^{-1}$.
- `Papers.arxiv_2601_17302.tendsto_prob_abs_oracleQuantileVar_div_sub_one`:
  Equation (2), $\widetilde{V}(\tau) / V_n(\tau) \xrightarrow{p} 1$
  under Assumptions 1 and 2.
-/

public section

noncomputable section

namespace Papers.arxiv_2601_17302

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

/-! ### 1. Binomial Falling Factorial Moments and First Four Raw Moments -/

section BinomialHelpers

variable {Ω : Type*} {n : ℕ} (X : Fin n → Ω → ℝ)

private theorem fallingFact_add_zero_or_one (x y : ℝ) (hy : y = 0 ∨ y = 1) (r : ℕ) :
    (∏ k ∈ Finset.range (r + 1), (x + y - (k : ℝ))) =
      (∏ k ∈ Finset.range (r + 1), (x - (k : ℝ))) +
        ((r + 1 : ℕ) : ℝ) * (∏ k ∈ Finset.range r, (x - (k : ℝ))) * y := by
  rcases hy with rfl | rfl
  · simp
  · rw [Finset.prod_range_succ', Finset.prod_range_succ]
    have hshift :
        (∏ k ∈ Finset.range r, (x + 1 - ((k + 1 : ℕ) : ℝ))) =
          ∏ k ∈ Finset.range r, (x - (k : ℝ)) := by
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      push_cast
      ring
    rw [hshift]
    push_cast
    ring

private theorem groupSublevelCount_nonneg (I : Finset (Fin n)) (q : ℝ) (ω : Ω) :
    0 ≤ groupSublevelCount I X q ω := by
  rw [groupSublevelCount_def]
  exact Finset.sum_nonneg fun l _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _

private theorem groupSublevelCount_le_card (I : Finset (Fin n)) (q : ℝ) (ω : Ω) :
    groupSublevelCount I X q ω ≤ (I.card : ℝ) := by
  rw [groupSublevelCount_def]
  calc
    ∑ l ∈ I, (Set.Iic q).indicator (1 : ℝ → ℝ) (X l ω)
        ≤ ∑ _l ∈ I, (1 : ℝ) := by
          refine Finset.sum_le_sum fun l _ ↦ ?_
          by_cases h : X l ω ≤ q <;> simp [h]
    _ = (I.card : ℝ) := by simp

private theorem norm_groupSublevelCount_le (I : Finset (Fin n)) (q : ℝ) (ω : Ω) :
    ‖groupSublevelCount I X q ω‖ ≤ (I.card : ℝ) := by
  rw [Real.norm_of_nonneg (groupSublevelCount_nonneg X I q ω)]
  exact groupSublevelCount_le_card X I q ω

private theorem groupSublevelCount_eq_comp_restrict (I : Finset (Fin n)) (q : ℝ) :
    groupSublevelCount I X q =
      (fun v : I → ℝ ↦ ∑ l : I, (Set.Iic q).indicator (1 : ℝ → ℝ) (v l)) ∘
        (fun ω (l : I) ↦ X l.1 ω) := by
  ext ω
  simp only [Function.comp_apply, groupSublevelCount_def]
  exact (Finset.sum_attach I fun l ↦ (Set.Iic q).indicator (1 : ℝ → ℝ) (X l ω)).symm

private theorem measurable_finsetCount_pi (I : Finset (Fin n)) (q : ℝ) :
    Measurable (fun v : I → ℝ ↦ ∑ l : I, (Set.Iic q).indicator (1 : ℝ → ℝ) (v l)) := by
  exact Finset.measurable_sum Finset.univ fun l _ ↦
    (measurable_const.indicator measurableSet_Iic).comp (measurable_pi_apply l)

private theorem norm_fallingFact_groupSublevelCount_le (I : Finset (Fin n)) (q : ℝ) (r : ℕ)
    (ω : Ω) :
    ‖∏ k ∈ Finset.range r, (groupSublevelCount I X q ω - (k : ℝ))‖ ≤
      ∏ k ∈ Finset.range r, ((I.card : ℝ) + (k : ℝ)) := by
  rw [norm_prod]
  gcongr with k _
  calc
    ‖groupSublevelCount I X q ω - (k : ℝ)‖
        ≤ ‖groupSublevelCount I X q ω‖ + ‖(k : ℝ)‖ := norm_sub_le _ _
    _ ≤ (I.card : ℝ) + (k : ℝ) := by
          gcongr
          · exact norm_groupSublevelCount_le X I q ω
          · rw [Real.norm_of_nonneg (Nat.cast_nonneg k)]

end BinomialHelpers

section BinomialMoments

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n : ℕ} (X : Fin n → Ω → ℝ)

private theorem measurable_groupSublevelCount (I : Finset (Fin n))
    (hX : ∀ i, Measurable (X i)) (q : ℝ) :
    Measurable (groupSublevelCount I X q) := by
  have hfun : groupSublevelCount I X q =
      fun ω ↦ ∑ l ∈ I, (Set.Iic q).indicator (1 : ℝ → ℝ) (X l ω) := by
    ext ω; exact groupSublevelCount_def I X q ω
  rw [hfun]
  exact Finset.measurable_sum I fun l _ ↦
    (measurable_const.indicator measurableSet_Iic).comp (hX l)

private theorem integrable_fallingFact_groupSublevelCount [IsProbabilityMeasure P]
    (hX : ∀ i, Measurable (X i)) (q : ℝ) (I : Finset (Fin n)) (r : ℕ) :
    Integrable (fun ω ↦ ∏ k ∈ Finset.range r, (groupSublevelCount I X q ω - (k : ℝ))) P := by
  have hmeas : Measurable
      (fun ω ↦ ∏ k ∈ Finset.range r, (groupSublevelCount I X q ω - (k : ℝ))) :=
    Finset.measurable_prod (Finset.range r) fun k _ ↦
      (measurable_groupSublevelCount X I hX q).sub measurable_const
  exact Integrable.of_bound hmeas.aestronglyMeasurable
    (∏ k ∈ Finset.range r, ((I.card : ℝ) + (k : ℝ)))
    (ae_of_all _ fun ω ↦ norm_fallingFact_groupSublevelCount_le X I q r ω)

private theorem integrable_groupSublevelCount_pow [IsProbabilityMeasure P]
    (hX : ∀ i, Measurable (X i)) (q : ℝ) (I : Finset (Fin n)) (k : ℕ) :
    Integrable (fun ω ↦ groupSublevelCount I X q ω ^ k) P := by
  refine Integrable.of_bound
    ((measurable_groupSublevelCount X I hX q).pow_const k).aestronglyMeasurable
    ((I.card : ℝ) ^ k) (ae_of_all _ fun ω ↦ ?_)
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_groupSublevelCount_le X I q ω) k

private theorem integral_indicator_Iic_eq_marginalCdf [IsProbabilityMeasure P]
    {i : Fin n} (hXi : Measurable (X i)) (q : ℝ) :
    ∫ ω, (Set.Iic q).indicator (1 : ℝ → ℝ) (X i ω) ∂P = marginalCdf P X i q := by
  rw [marginalCdf_eq_measureReal P X hXi.aemeasurable q]
  have hpre : (fun ω ↦ (Set.Iic q).indicator (1 : ℝ → ℝ) (X i ω)) =
      {ω | X i ω ≤ q}.indicator (1 : Ω → ℝ) := by
    ext ω; by_cases h : X i ω ≤ q <;> simp [h]
  rw [hpre, integral_indicator_one (measurableSet_le hXi measurable_const)]

/-- **Binomial falling factorial moments** (Iyer 1958): for mutually independent observations
$X_1, \dots, X_n$ with common marginal probability $F_i(q) = p$ across $i \in I$, the $r$-th
falling factorial moment of $M_I = \sum_{i \in I} \mathbf{1}\{X_i \le q\}$ is
$E[(M_I)_r] = (|I|)_r p^r$. -/
theorem integral_fallingFact_groupSublevelCount [IsProbabilityMeasure P]
    (hX : ∀ i, Measurable (X i)) (hindep : iIndepFun X P) (q : ℝ) (I : Finset (Fin n))
    {p : ℝ} (hprob : ∀ i ∈ I, marginalCdf P X i q = p) (r : ℕ) :
    ∫ ω, (∏ k ∈ Finset.range r, (groupSublevelCount I X q ω - (k : ℝ))) ∂P =
      (∏ k ∈ Finset.range r, ((I.card : ℝ) - (k : ℝ))) * p ^ r := by
  classical
  induction I using Finset.induction_on generalizing r with
  | empty =>
    cases r with
    | zero => simp
    | succ r' =>
      have hzero : ∀ ω, (∏ k ∈ Finset.range (r' + 1),
          (groupSublevelCount (∅ : Finset (Fin n)) X q ω - (k : ℝ))) = 0 := fun ω ↦ by
        rw [Finset.prod_range_succ', groupSublevelCount_def]
        simp
      simp_rw [hzero, integral_zero]
      rw [Finset.prod_range_succ']
      simp
  | @insert a s ha ih =>
    have hprob_s : ∀ i ∈ s, marginalCdf P X i q = p := fun i hi ↦
      hprob i (Finset.mem_insert_of_mem hi)
    have hprob_a : marginalCdf P X a q = p := hprob a (Finset.mem_insert_self a s)
    cases r with
    | zero => simp
    | succ r' =>
      let Y : Ω → ℝ := fun ω ↦ (Set.Iic q).indicator (1 : ℝ → ℝ) (X a ω)
      let F : Ω → ℝ := fun ω ↦ ∏ k ∈ Finset.range r', (groupSublevelCount s X q ω - (k : ℝ))
      let G : Ω → ℝ := fun ω ↦ ∏ k ∈ Finset.range (r' + 1), (groupSublevelCount s X q ω - (k : ℝ))
      have hY_meas : Measurable Y := (measurable_const.indicator measurableSet_Iic).comp (hX a)
      have hF_meas : Measurable F := Finset.measurable_prod (Finset.range r') fun k _ ↦
        (measurable_groupSublevelCount X s hX q).sub measurable_const
      have hG_int : Integrable G P := integrable_fallingFact_groupSublevelCount P X hX q s (r' + 1)
      have hsplit : ∀ ω,
          (∏ k ∈ Finset.range (r' + 1),
              (groupSublevelCount (insert a s) X q ω - (k : ℝ))) =
            G ω + ((r' + 1 : ℕ) : ℝ) * (F ω * Y ω) := fun ω ↦ by
        have hadd : groupSublevelCount (insert a s) X q ω =
            groupSublevelCount s X q ω + Y ω := by
          simp only [groupSublevelCount_def, Y, Finset.sum_insert ha, add_comm]
        have hY01 : Y ω = 0 ∨ Y ω = 1 := by
          dsimp [Y]; by_cases h : X a ω ≤ q <;> simp [h]
        rw [hadd, fallingFact_add_zero_or_one _ _ hY01 r']
        dsimp [F, G]
        ring
      have hFY_indep : F ⟂ᵢ[P] Y := by
        have hdisj : Disjoint s {a} := Finset.disjoint_singleton_right.mpr ha
        have hind_fin := hindep.indepFun_finset s {a} hdisj hX
        let g₁ : (s → ℝ) → ℝ := fun v ↦
          ∏ k ∈ Finset.range r', ((∑ l : s, (Set.Iic q).indicator (1 : ℝ → ℝ) (v l)) - (k : ℝ))
        let a_mem : ({a} : Finset (Fin n)) := ⟨a, Finset.mem_singleton_self a⟩
        let g₂ : (({a} : Finset (Fin n)) → ℝ) → ℝ := fun v ↦
          (Set.Iic q).indicator (1 : ℝ → ℝ) (v a_mem)
        have hg₁ : Measurable g₁ := Finset.measurable_prod (Finset.range r') fun k _ ↦
          (measurable_finsetCount_pi s q).sub measurable_const
        have hg₂ : Measurable g₂ :=
          (measurable_const.indicator measurableSet_Iic).comp (measurable_pi_apply a_mem)
        have hF_eq : F = g₁ ∘ (fun ω (l : s) ↦ X l.1 ω) := by
          ext ω
          dsimp [F, g₁]
          refine Finset.prod_congr rfl fun k _ ↦ ?_
          rw [groupSublevelCount_eq_comp_restrict X s q]
          rfl
        have hY_eq : Y = g₂ ∘ (fun ω (l : ({a} : Finset (Fin n))) ↦ X l.1 ω) := by
          ext ω; rfl
        rw [hF_eq, hY_eq]
        exact hind_fin.comp hg₁ hg₂
      have hFY_int : Integrable (fun ω ↦ F ω * Y ω) P := by
        refine Integrable.of_bound (hF_meas.mul hY_meas).aestronglyMeasurable
          (∏ k ∈ Finset.range r', ((s.card : ℝ) + (k : ℝ))) (ae_of_all _ fun ω ↦ ?_)
        rw [norm_mul]
        have hY_norm : ‖Y ω‖ ≤ 1 := by
          dsimp [Y]; by_cases h : X a ω ≤ q <;> simp [h]
        calc
          ‖F ω‖ * ‖Y ω‖
              ≤ (∏ k ∈ Finset.range r', ((s.card : ℝ) + (k : ℝ))) * 1 :=
                mul_le_mul (norm_fallingFact_groupSublevelCount_le X s q r' ω) hY_norm
                  (norm_nonneg _)
                  (Finset.prod_nonneg fun k _ ↦ add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
          _ = ∏ k ∈ Finset.range r', ((s.card : ℝ) + (k : ℝ)) := mul_one _
      have hFY_eq : ∫ ω, F ω * Y ω ∂P = (∫ ω, F ω ∂P) * ∫ ω, Y ω ∂P :=
        hFY_indep.integral_fun_mul_eq_mul_integral hF_meas.aestronglyMeasurable
          hY_meas.aestronglyMeasurable
      have hY_val : ∫ ω, Y ω ∂P = p := by
        rw [← hprob_a]
        exact integral_indicator_Iic_eq_marginalCdf P X (hX a) q
      simp_rw [hsplit]
      rw [integral_add hG_int (hFY_int.const_mul _), integral_const_mul, hFY_eq, hY_val]
      have ih1 : ∫ ω, G ω ∂P =
          (∏ k ∈ Finset.range (r' + 1), ((s.card : ℝ) - (k : ℝ))) * p ^ (r' + 1) :=
        ih hprob_s (r' + 1)
      have ih0 : ∫ ω, F ω ∂P =
          (∏ k ∈ Finset.range r', ((s.card : ℝ) - (k : ℝ))) * p ^ r' :=
        ih hprob_s r'
      rw [ih1, ih0, Finset.card_insert_of_notMem ha]
      simp_rw [Nat.cast_add, Nat.cast_one]
      have halg := fallingFact_add_zero_or_one (s.card : ℝ) 1 (Or.inr rfl) r'
      rw [halg]
      push_cast
      ring

/-- First raw moment (mean) of the binomial sublevel count $M_I$: $E[M_I] = |I| p$. -/
theorem integral_groupSublevelCount [IsProbabilityMeasure P]
    (hX : ∀ i, Measurable (X i)) (hindep : iIndepFun X P) (q : ℝ) (I : Finset (Fin n))
    {p : ℝ} (hprob : ∀ i ∈ I, marginalCdf P X i q = p) :
    ∫ ω, groupSublevelCount I X q ω ∂P = (I.card : ℝ) * p := by
  have h1 := integral_fallingFact_groupSublevelCount P X hX hindep q I hprob 1
  simpa [Finset.prod_range_succ] using h1

/-- Second raw moment of the binomial sublevel count $M_I$:
$E[M_I^2] = |I| p (1 - p) + |I|^2 p^2$. -/
theorem integral_groupSublevelCount_sq [IsProbabilityMeasure P]
    (hX : ∀ i, Measurable (X i)) (hindep : iIndepFun X P) (q : ℝ) (I : Finset (Fin n))
    {p : ℝ} (hprob : ∀ i ∈ I, marginalCdf P X i q = p) :
    ∫ ω, groupSublevelCount I X q ω ^ 2 ∂P =
      (I.card : ℝ) * p * (1 - p) + (I.card : ℝ) ^ 2 * p ^ 2 := by
  have h1 := integral_fallingFact_groupSublevelCount P X hX hindep q I hprob 1
  have h2 := integral_fallingFact_groupSublevelCount P X hX hindep q I hprob 2
  have hi1 := integrable_fallingFact_groupSublevelCount P X hX q I 1
  have hi2 := integrable_fallingFact_groupSublevelCount P X hX q I 2
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, Nat.cast_zero, sub_zero,
    Nat.cast_one, pow_one] at h1 h2 hi1 hi2
  have hpt : ∀ ω, groupSublevelCount I X q ω ^ 2 =
      groupSublevelCount I X q ω * (groupSublevelCount I X q ω - 1) +
        groupSublevelCount I X q ω := fun ω ↦ by ring
  simp_rw [hpt]
  rw [integral_add hi2 hi1, h2, h1]
  ring

/-- Third raw moment of the binomial sublevel count $M_I$:
$E[M_I^3] = |I|(|I| - 1)(|I| - 2) p^3 + 3 |I|(|I| - 1) p^2 + |I| p$. -/
theorem integral_groupSublevelCount_cube [IsProbabilityMeasure P]
    (hX : ∀ i, Measurable (X i)) (hindep : iIndepFun X P) (q : ℝ) (I : Finset (Fin n))
    {p : ℝ} (hprob : ∀ i ∈ I, marginalCdf P X i q = p) :
    ∫ ω, groupSublevelCount I X q ω ^ 3 ∂P =
      (I.card : ℝ) * ((I.card : ℝ) - 1) * ((I.card : ℝ) - 2) * p ^ 3 +
        3 * (I.card : ℝ) * ((I.card : ℝ) - 1) * p ^ 2 + (I.card : ℝ) * p := by
  have h1 := integral_fallingFact_groupSublevelCount P X hX hindep q I hprob 1
  have h2 := integral_fallingFact_groupSublevelCount P X hX hindep q I hprob 2
  have h3 := integral_fallingFact_groupSublevelCount P X hX hindep q I hprob 3
  have hi1 := integrable_fallingFact_groupSublevelCount P X hX q I 1
  have hi2 := integrable_fallingFact_groupSublevelCount P X hX q I 2
  have hi3 := integrable_fallingFact_groupSublevelCount P X hX q I 3
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, Nat.cast_zero, sub_zero,
    Nat.cast_one, Nat.cast_ofNat, pow_one] at h1 h2 h3 hi1 hi2 hi3
  have hpt : ∀ ω, groupSublevelCount I X q ω ^ 3 =
      groupSublevelCount I X q ω * (groupSublevelCount I X q ω - 1) *
          (groupSublevelCount I X q ω - 2) +
        3 * (groupSublevelCount I X q ω * (groupSublevelCount I X q ω - 1)) +
        groupSublevelCount I X q ω := fun ω ↦ by ring
  have hi32 : Integrable
      (fun ω ↦ groupSublevelCount I X q ω * (groupSublevelCount I X q ω - 1) *
          (groupSublevelCount I X q ω - 2) +
        3 * (groupSublevelCount I X q ω * (groupSublevelCount I X q ω - 1))) P :=
    hi3.add (hi2.const_mul 3)
  simp_rw [hpt]
  rw [integral_add hi32 hi1, integral_add hi3 (hi2.const_mul 3), integral_const_mul, h3, h2, h1]
  ring

/-- Fourth raw moment of the binomial sublevel count $M_I$:
$E[M_I^4] = |I|(|I| - 1)(|I| - 2)(|I| - 3) p^4 + 6 |I|(|I| - 1)(|I| - 2) p^3
+ 7 |I|(|I| - 1) p^2 + |I| p$. -/
theorem integral_groupSublevelCount_pow_four [IsProbabilityMeasure P]
    (hX : ∀ i, Measurable (X i)) (hindep : iIndepFun X P) (q : ℝ) (I : Finset (Fin n))
    {p : ℝ} (hprob : ∀ i ∈ I, marginalCdf P X i q = p) :
    ∫ ω, groupSublevelCount I X q ω ^ 4 ∂P =
      (I.card : ℝ) * ((I.card : ℝ) - 1) * ((I.card : ℝ) - 2) * ((I.card : ℝ) - 3) * p ^ 4 +
        6 * (I.card : ℝ) * ((I.card : ℝ) - 1) * ((I.card : ℝ) - 2) * p ^ 3 +
        7 * (I.card : ℝ) * ((I.card : ℝ) - 1) * p ^ 2 + (I.card : ℝ) * p := by
  have h1 := integral_fallingFact_groupSublevelCount P X hX hindep q I hprob 1
  have h2 := integral_fallingFact_groupSublevelCount P X hX hindep q I hprob 2
  have h3 := integral_fallingFact_groupSublevelCount P X hX hindep q I hprob 3
  have h4 := integral_fallingFact_groupSublevelCount P X hX hindep q I hprob 4
  have hi1 := integrable_fallingFact_groupSublevelCount P X hX q I 1
  have hi2 := integrable_fallingFact_groupSublevelCount P X hX q I 2
  have hi3 := integrable_fallingFact_groupSublevelCount P X hX q I 3
  have hi4 := integrable_fallingFact_groupSublevelCount P X hX q I 4
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, Nat.cast_zero, sub_zero,
    Nat.cast_one, Nat.cast_ofNat, pow_one] at h1 h2 h3 h4 hi1 hi2 hi3 hi4
  have hpt : ∀ ω, groupSublevelCount I X q ω ^ 4 =
      groupSublevelCount I X q ω * (groupSublevelCount I X q ω - 1) *
          (groupSublevelCount I X q ω - 2) * (groupSublevelCount I X q ω - 3) +
        6 * (groupSublevelCount I X q ω * (groupSublevelCount I X q ω - 1) *
          (groupSublevelCount I X q ω - 2)) +
        7 * (groupSublevelCount I X q ω * (groupSublevelCount I X q ω - 1)) +
        groupSublevelCount I X q ω := fun ω ↦ by ring
  have hi43 : Integrable
      (fun ω ↦ groupSublevelCount I X q ω * (groupSublevelCount I X q ω - 1) *
          (groupSublevelCount I X q ω - 2) * (groupSublevelCount I X q ω - 3) +
        6 * (groupSublevelCount I X q ω * (groupSublevelCount I X q ω - 1) *
          (groupSublevelCount I X q ω - 2))) P :=
    hi4.add (hi3.const_mul 6)
  have hi432 : Integrable
      (fun ω ↦ groupSublevelCount I X q ω * (groupSublevelCount I X q ω - 1) *
          (groupSublevelCount I X q ω - 2) * (groupSublevelCount I X q ω - 3) +
        6 * (groupSublevelCount I X q ω * (groupSublevelCount I X q ω - 1) *
          (groupSublevelCount I X q ω - 2)) +
        7 * (groupSublevelCount I X q ω * (groupSublevelCount I X q ω - 1))) P :=
    hi43.add (hi2.const_mul 7)
  simp_rw [hpt]
  rw [integral_add hi432 hi1, integral_add hi43 (hi2.const_mul 7),
    integral_add hi4 (hi3.const_mul 6), integral_const_mul, integral_const_mul,
    h4, h3, h2, h1]
  ring

/-! ### 2. Exact Variance of $M_I(|I| - M_I)$ and Upper Bound -/

private theorem memLp_groupSublevelCount_mul_sub [IsProbabilityMeasure P]
    (hX : ∀ i, Measurable (X i)) (q : ℝ) (I : Finset (Fin n)) :
    MemLp (fun ω ↦ groupSublevelCount I X q ω * ((I.card : ℝ) - groupSublevelCount I X q ω))
      2 P := by
  have hmeas : Measurable
      (fun ω ↦ groupSublevelCount I X q ω * ((I.card : ℝ) - groupSublevelCount I X q ω)) :=
    (measurable_groupSublevelCount X I hX q).mul
      (measurable_const.sub (measurable_groupSublevelCount X I hX q))
  refine MemLp.of_bound hmeas.aestronglyMeasurable ((I.card : ℝ) ^ 2) (ae_of_all _ fun ω ↦ ?_)
  have h0 : 0 ≤ groupSublevelCount I X q ω := groupSublevelCount_nonneg X I q ω
  have hle : groupSublevelCount I X q ω ≤ (I.card : ℝ) := groupSublevelCount_le_card X I q ω
  rw [Real.norm_of_nonneg (mul_nonneg h0 (sub_nonneg.mpr hle))]
  nlinarith

/-- Exact variance of the within-group discordant-pair count $M_I(|I| - M_I)$:
$$\mathrm{var}\bigl(M_I(|I| - M_I)\bigr)
= |I|(|I| - 1) p(1 - p)\bigl(|I| - 1 - 2(2|I| - 3)p(1 - p)\bigr).$$ -/
theorem variance_groupSublevelCount_mul_sub [IsProbabilityMeasure P]
    (hX : ∀ i, Measurable (X i)) (hindep : iIndepFun X P) (q : ℝ) (I : Finset (Fin n))
    {p : ℝ} (hprob : ∀ i ∈ I, marginalCdf P X i q = p) :
    Var[fun ω ↦ groupSublevelCount I X q ω * ((I.card : ℝ) - groupSublevelCount I X q ω); P] =
      (I.card : ℝ) * ((I.card : ℝ) - 1) * p * (1 - p) *
        ((I.card : ℝ) - 1 - 2 * (2 * (I.card : ℝ) - 3) * p * (1 - p)) := by
  rw [variance_eq_sub (memLp_groupSublevelCount_mul_sub P X hX q I)]
  have hi1 := integrable_groupSublevelCount_pow P X hX q I 1
  have hi2 := integrable_groupSublevelCount_pow P X hX q I 2
  have hi3 := integrable_groupSublevelCount_pow P X hX q I 3
  have hi4 := integrable_groupSublevelCount_pow P X hX q I 4
  have h1 := integral_groupSublevelCount P X hX hindep q I hprob
  have h2 := integral_groupSublevelCount_sq P X hX hindep q I hprob
  have h3 := integral_groupSublevelCount_cube P X hX hindep q I hprob
  have h4 := integral_groupSublevelCount_pow_four P X hX hindep q I hprob
  have hmean :
      ∫ ω, groupSublevelCount I X q ω * ((I.card : ℝ) - groupSublevelCount I X q ω) ∂P =
        (I.card : ℝ) * (∫ ω, groupSublevelCount I X q ω ∂P) -
          ∫ ω, groupSublevelCount I X q ω ^ 2 ∂P := by
    have hpt : ∀ ω,
        groupSublevelCount I X q ω * ((I.card : ℝ) - groupSublevelCount I X q ω) =
          (I.card : ℝ) * groupSublevelCount I X q ω ^ 1 - groupSublevelCount I X q ω ^ 2 :=
      fun ω ↦ by ring
    simp_rw [hpt]
    rw [integral_sub (hi1.const_mul _) hi2, integral_const_mul]
    simp only [pow_one]
  have hsq :
      ∫ ω, ((fun ω' ↦ groupSublevelCount I X q ω' *
          ((I.card : ℝ) - groupSublevelCount I X q ω')) ^ 2) ω ∂P =
        (I.card : ℝ) ^ 2 * (∫ ω, groupSublevelCount I X q ω ^ 2 ∂P) -
          2 * (I.card : ℝ) * (∫ ω, groupSublevelCount I X q ω ^ 3 ∂P) +
          ∫ ω, groupSublevelCount I X q ω ^ 4 ∂P := by
    have hpt : ∀ ω,
        ((fun ω' ↦ groupSublevelCount I X q ω' *
            ((I.card : ℝ) - groupSublevelCount I X q ω')) ^ 2) ω =
          (I.card : ℝ) ^ 2 * groupSublevelCount I X q ω ^ 2 -
            2 * (I.card : ℝ) * groupSublevelCount I X q ω ^ 3 +
            groupSublevelCount I X q ω ^ 4 := fun ω ↦ by
      simp only [Pi.pow_apply]; ring
    have hi23 : Integrable
        (fun ω ↦ (I.card : ℝ) ^ 2 * groupSublevelCount I X q ω ^ 2 -
          2 * (I.card : ℝ) * groupSublevelCount I X q ω ^ 3) P :=
      (hi2.const_mul _).sub (hi3.const_mul _)
    simp_rw [hpt]
    rw [integral_add hi23 hi4, integral_sub (hi2.const_mul _) (hi3.const_mul _),
      integral_const_mul, integral_const_mul]
  rw [hsq, hmean, h1, h2, h3, h4]
  ring

/-- Upper bound on the variance of $M_I(|I| - M_I)$ when $|I| \ge 2$:
$$\mathrm{var}\bigl(M_I(|I| - M_I)\bigr)
\le (|I| - 1)^2 \sum_{i \in I} F_i(q)\bigl(1 - F_i(q)\bigr).$$ -/
theorem variance_groupSublevelCount_mul_sub_le [IsProbabilityMeasure P]
    (hX : ∀ i, Measurable (X i)) (hindep : iIndepFun X P) (q : ℝ) (I : Finset (Fin n))
    (hm : 2 ≤ I.card) {p : ℝ} (hprob : ∀ i ∈ I, marginalCdf P X i q = p) :
    Var[fun ω ↦ groupSublevelCount I X q ω * ((I.card : ℝ) - groupSublevelCount I X q ω); P] ≤
      ((I.card : ℝ) - 1) ^ 2 *
        ∑ i ∈ I, marginalCdf P X i q * (1 - marginalCdf P X i q) := by
  rw [variance_groupSublevelCount_mul_sub P X hX hindep q I hprob]
  obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (by omega : 0 < I.card)
  have hp0 : 0 ≤ p := by
    rw [← hprob i₀ hi₀]
    exact marginalCdf_nonneg P X i₀ q
  have hp1 : p ≤ 1 := by
    rw [← hprob i₀ hi₀]
    exact marginalCdf_le_one P X i₀ q
  have hm_real : (2 : ℝ) ≤ (I.card : ℝ) := by exact_mod_cast hm
  have hsum : ∑ i ∈ I, marginalCdf P X i q * (1 - marginalCdf P X i q) =
      (I.card : ℝ) * (p * (1 - p)) := by
    have hterm : ∀ i ∈ I, marginalCdf P X i q * (1 - marginalCdf P X i q) = p * (1 - p) :=
      fun i hi ↦ by rw [hprob i hi]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  rw [hsum]
  have hpp : 0 ≤ p * (1 - p) := mul_nonneg hp0 (sub_nonneg.mpr hp1)
  have h2m3 : 0 ≤ 2 * (I.card : ℝ) - 3 := by linarith
  have hcoeff : 0 ≤ (I.card : ℝ) * ((I.card : ℝ) - 1) * (p * (1 - p)) := by
    refine mul_nonneg (mul_nonneg (by linarith) (by linarith)) hpp
  have hdiff : (I.card : ℝ) - 1 - 2 * (2 * (I.card : ℝ) - 3) * p * (1 - p) ≤ (I.card : ℝ) - 1 := by
    nlinarith [mul_nonneg h2m3 hpp]
  have hbound := mul_le_mul_of_nonneg_left hdiff hcoeff
  linarith [show (I.card : ℝ) * ((I.card : ℝ) - 1) * (p * (1 - p)) *
      ((I.card : ℝ) - 1 - 2 * (2 * (I.card : ℝ) - 3) * p * (1 - p)) =
      (I.card : ℝ) * ((I.card : ℝ) - 1) * p * (1 - p) *
        ((I.card : ℝ) - 1 - 2 * (2 * (I.card : ℝ) - 3) * p * (1 - p)) by ring,
    show (I.card : ℝ) * ((I.card : ℝ) - 1) * (p * (1 - p)) * ((I.card : ℝ) - 1) =
      ((I.card : ℝ) - 1) ^ 2 * ((I.card : ℝ) * (p * (1 - p))) by ring]

end BinomialMoments

/-! ### 3. Variance of $\widetilde{V}(\tau) / V_n(\tau)$ and Consistency (Equation (2)) -/

section OracleConsistency

/-- Variance bound for the normalized oracle variance estimator $\widetilde{V}(\tau) / V_n(\tau)$:
under Assumption 1 and mutual independence with $n \ge 1$ and
$V_n(\tau) > 0$,
$$\mathrm{var}\!\left(\frac{\widetilde{V}(\tau)}{V_n(\tau)}\right)
\le \bigl(n V_n(\tau)\bigr)^{-1}.$$ -/
theorem variance_oracleQuantileVar_div_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n) (X : Fin n → Ω → ℝ)
    {ℐ : Finpartition (Finset.univ : Finset (Fin n))}
    (hpair : IsPairedHeterogeneousPartition P X ℐ) (hX : ∀ i, Measurable (X i))
    (hindep : iIndepFun X P) {τ : ℝ} (hV : 0 < heterogeneousQuantileVar P X τ) :
    Var[fun ω ↦ oracleQuantileVar P ℐ X τ ω / heterogeneousQuantileVar P X τ; P] ≤
      ((n : ℝ) * heterogeneousQuantileVar P X τ)⁻¹ := by
  let q : ℝ := averageQuantile P X τ
  let V : ℝ := heterogeneousQuantileVar P X τ
  let G : Finset (Fin n) → Ω → ℝ := fun I ω ↦
    ((I.card : ℝ) - 1)⁻¹ *
      (groupSublevelCount I X q ω * ((I.card : ℝ) - groupSublevelCount I X q ω))
  have hrew : (fun ω ↦ oracleQuantileVar P ℐ X τ ω / V) =
      fun ω ↦ ((n : ℝ) * V)⁻¹ * (∑ I ∈ ℐ.parts, G I) ω := by
    ext ω
    rw [oracleQuantileVar_eq_sum_groupSublevelCount P ℐ X τ ω, Finset.sum_apply]
    dsimp [G, q, V]
    rw [div_eq_mul_inv, mul_inv]
    ring
  have hG_mem : ∀ I ∈ ℐ.parts, MemLp (G I) 2 P := fun I _ ↦
    (memLp_groupSublevelCount_mul_sub P X hX q I).const_mul _
  have hG_indep : Set.Pairwise (ℐ.parts : Set (Finset (Fin n))) fun I₁ I₂ ↦ G I₁ ⟂ᵢ[P] G I₂ := by
    intro I₁ hI₁ I₂ hI₂ hne
    have hdisj : Disjoint I₁ I₂ := ℐ.supIndep.pairwiseDisjoint hI₁ hI₂ hne
    have hind_fin := hindep.indepFun_finset I₁ I₂ hdisj hX
    let g : ∀ I : Finset (Fin n), (I → ℝ) → ℝ := fun I v ↦
      ((I.card : ℝ) - 1)⁻¹ *
        ((∑ l : I, (Set.Iic q).indicator (1 : ℝ → ℝ) (v l)) *
          ((I.card : ℝ) - ∑ l : I, (Set.Iic q).indicator (1 : ℝ → ℝ) (v l)))
    have hg_meas : ∀ I : Finset (Fin n), Measurable (g I) := fun I ↦
      measurable_const.mul
        ((measurable_finsetCount_pi I q).mul (measurable_const.sub (measurable_finsetCount_pi I q)))
    have hG_eq : ∀ I : Finset (Fin n), G I = g I ∘ (fun ω (l : I) ↦ X l.1 ω) := fun I ↦ by
      ext ω
      dsimp [G, g]
      rw [groupSublevelCount_eq_comp_restrict X I q]
      rfl
    rw [hG_eq I₁, hG_eq I₂]
    exact hind_fin.comp (hg_meas I₁) (hg_meas I₂)
  rw [hrew, variance_const_mul, IndepFun.variance_sum hG_mem hG_indep]
  have hpart_le : ∀ I ∈ ℐ.parts,
      Var[G I; P] ≤ ∑ i ∈ I, marginalCdf P X i q * (1 - marginalCdf P X i q) := fun I hI ↦ by
    have hm : 2 ≤ I.card := hpair.two_le_card I hI
    obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (by omega : 0 < I.card)
    have hprob : ∀ i ∈ I, marginalCdf P X i q = marginalCdf P X i₀ q := fun i hi ↦
      congr_fun (hpair.ident_cdf I hI i hi i₀ hi₀) q
    have hG_var : Var[G I; P] =
        (((I.card : ℝ) - 1)⁻¹) ^ 2 *
          Var[fun ω ↦ groupSublevelCount I X q ω *
            ((I.card : ℝ) - groupSublevelCount I X q ω); P] := by
      exact variance_const_mul (((I.card : ℝ) - 1)⁻¹) _ P
    rw [hG_var]
    have hbound := variance_groupSublevelCount_mul_sub_le P X hX hindep q I hm hprob
    have hm1_ne : (I.card : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (I.card : ℝ) := by exact_mod_cast hm
      linarith
    calc
      (((I.card : ℝ) - 1)⁻¹) ^ 2 *
          Var[fun ω ↦ groupSublevelCount I X q ω *
            ((I.card : ℝ) - groupSublevelCount I X q ω); P]
          ≤ (((I.card : ℝ) - 1)⁻¹) ^ 2 *
              (((I.card : ℝ) - 1) ^ 2 *
                ∑ i ∈ I, marginalCdf P X i q * (1 - marginalCdf P X i q)) :=
            mul_le_mul_of_nonneg_left hbound (sq_nonneg _)
      _ = ∑ i ∈ I, marginalCdf P X i q * (1 - marginalCdf P X i q) := by
            rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hm1_ne, one_pow, one_mul]
  have hsum_eq :
      ∑ I ∈ ℐ.parts, ∑ i ∈ I, marginalCdf P X i q * (1 - marginalCdf P X i q) =
        (n : ℝ) * V := by
    have hparts := heterogeneousQuantileVar_eq_sum_parts P X ℐ τ
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    dsimp [V, q]
    rw [hparts, mul_inv_cancel_left₀ hn0]
  have hnV_pos : 0 < (n : ℝ) * V := mul_pos (Nat.cast_pos.mpr hn) hV
  calc
    (((n : ℝ) * V)⁻¹) ^ 2 * ∑ I ∈ ℐ.parts, Var[G I; P]
        ≤ (((n : ℝ) * V)⁻¹) ^ 2 *
            ∑ I ∈ ℐ.parts, ∑ i ∈ I, marginalCdf P X i q * (1 - marginalCdf P X i q) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpart_le) (sq_nonneg _)
    _ = (((n : ℝ) * V)⁻¹) ^ 2 * ((n : ℝ) * V) := by rw [hsum_eq]
    _ = ((n : ℝ) * V)⁻¹ := by
          rw [sq, mul_assoc, inv_mul_cancel₀ hnV_pos.ne', mul_one]

private theorem memLp_oracleQuantileVar_div {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {n : ℕ} (X : Fin n → Ω → ℝ)
    (ℐ : Finpartition (Finset.univ : Finset (Fin n))) (hX : ∀ i, Measurable (X i)) (τ : ℝ) :
    MemLp (fun ω ↦ oracleQuantileVar P ℐ X τ ω / heterogeneousQuantileVar P X τ) 2 P := by
  classical
  let q : ℝ := averageQuantile P X τ
  let G : Finset (Fin n) → Ω → ℝ := fun I ω ↦
    ((I.card : ℝ) - 1)⁻¹ *
      (groupSublevelCount I X q ω * ((I.card : ℝ) - groupSublevelCount I X q ω))
  have hG_mem : ∀ I : Finset (Fin n), MemLp (G I) 2 P := fun I ↦
    (memLp_groupSublevelCount_mul_sub P X hX q I).const_mul _
  have hsum_mem : ∀ s : Finset (Finset (Fin n)), MemLp (∑ I ∈ s, G I) 2 P := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert I s hI ih =>
      rw [Finset.sum_insert hI]
      exact (hG_mem I).add ih
  have hrew : (fun ω ↦ oracleQuantileVar P ℐ X τ ω / heterogeneousQuantileVar P X τ) =
      fun ω ↦ ((n : ℝ)⁻¹ / heterogeneousQuantileVar P X τ) * (∑ I ∈ ℐ.parts, G I) ω := by
    ext ω
    rw [oracleQuantileVar_eq_sum_groupSublevelCount P ℐ X τ ω, Finset.sum_apply]
    dsimp [G, q]
    ring
  rw [hrew]
  exact (hsum_mem ℐ.parts).const_mul _

/-- **Equation (2)**: under Assumptions 1 and 2 and mutual independence
of the observations in each row, the oracle variance estimator is ratio-consistent:
$\widetilde{V}(\tau) / V_n(\tau) \xrightarrow{p} 1$ as $n \to \infty$. -/
theorem tendsto_prob_abs_oracleQuantileVar_div_sub_one
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (X : ∀ n, Fin n → Ω n → ℝ)
    (ℐ : ∀ n, Finpartition (Finset.univ : Finset (Fin n)))
    (hX : ∀ n i, Measurable (X n i)) (hindep : ∀ n, iIndepFun (X n) (P n))
    (hpair : ∀ n, 2 ≤ n → IsPairedHeterogeneousPartition (P n) (X n) (ℐ n))
    {τ : ℝ} (hL : SatisfiesLindebergVarianceDivergence P X τ) :
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ (P n).real {ω | ε ≤
        |oracleQuantileVar (P n) (ℐ n) (X n) τ ω /
          heterogeneousQuantileVar (P n) (X n) τ - 1|})
        atTop (𝓝 0) := by
  intro ε hε
  have hlim : Tendsto
      (fun n : ℕ ↦ ((n : ℝ) * heterogeneousQuantileVar (P n) (X n) τ)⁻¹ / ε ^ 2)
      atTop (𝓝 0) := by
    have hinv : Tendsto
        (fun n : ℕ ↦ ((n : ℝ) * heterogeneousQuantileVar (P n) (X n) τ)⁻¹)
        atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp ((satisfiesLindebergVarianceDivergence_iff P X τ).mp hL)
    simpa [zero_div] using hinv.div_const (ε ^ 2)
  refine squeeze_zero' (Filter.Eventually.of_forall fun n ↦ measureReal_nonneg) ?_ hlim
  have hpos_ev : ∀ᶠ (n : ℕ) in atTop, 0 < (n : ℝ) * heterogeneousQuantileVar (P n) (X n) τ :=
    ((satisfiesLindebergVarianceDivergence_iff P X τ).mp hL).eventually (eventually_gt_atTop 0)
  filter_upwards [eventually_ge_atTop 2, hpos_ev] with n hn2 hpos
  have hn_pos : 0 < n := by omega
  have hV_pos : 0 < heterogeneousQuantileVar (P n) (X n) τ := by
    have hn_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    nlinarith
  let Y : Ω n → ℝ := fun ω ↦
    oracleQuantileVar (P n) (ℐ n) (X n) τ ω / heterogeneousQuantileVar (P n) (X n) τ
  have hY_mem : MemLp Y 2 (P n) := memLp_oracleQuantileVar_div (P n) (X n) (ℐ n) (hX n) τ
  have hY_mean : ∫ ω, Y ω ∂(P n) = 1 :=
    integral_oracleQuantileVar_div_heterogeneousQuantileVar (P n) (X n) (hpair n hn2) (hX n)
      (hindep n) hV_pos.ne'
  have hcheb := ProbabilityTheory.meas_ge_le_variance_div_sq hY_mem hε
  rw [hY_mean] at hcheb
  have hcheb_real :
      (P n).real {ω | ε ≤ |Y ω - 1|} ≤ Var[Y; P n] / ε ^ 2 := by
    rw [measureReal_def]
    calc
      ((P n) {ω | ε ≤ |Y ω - 1|}).toReal
          ≤ (ENNReal.ofReal (Var[Y; P n] / ε ^ 2)).toReal :=
            ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb
      _ = Var[Y; P n] / ε ^ 2 :=
            ENNReal.toReal_ofReal (div_nonneg (variance_nonneg Y (P n)) (sq_nonneg ε))
  have hvar := variance_oracleQuantileVar_div_le (P n) hn_pos (X n) (hpair n hn2) (hX n)
    (hindep n) hV_pos
  exact hcheb_real.trans (div_le_div_of_nonneg_right hvar (sq_nonneg ε))

end OracleConsistency

end Papers.arxiv_2601_17302
