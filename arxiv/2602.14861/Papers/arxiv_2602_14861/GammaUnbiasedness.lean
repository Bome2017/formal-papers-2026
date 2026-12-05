module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Vila, Helton Saulo, "Bias analysis
   of a linear order-statistic inequality index estimator: Unbiasedness under gamma
   populations", arXiv:2602.14861, https://arxiv.org/abs/2602.14861. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_14861.AsymptoticUnbiasedness
public import Papers.arxiv_2602_14861.BiasDecomposition
public import TauCeti.Probability.Distributions.Dirichlet.Factorization

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gamma.Basic

/-!
# Asymptotic Unbiasedness of `\hat{I}_m` and Exact Unbiasedness under Gamma Populations

This module completes the main results of Sections 5 and 6 of `arXiv:2602.14861`:

1. **Asymptotic unbiasedness (Section 5, Proposition 5.1)**: Combining the bias decomposition
   (`linearOrderStatBias_eq_sum_biasRankFactor`) with the asymptotic vanishing of the rank
   factors `\Delta_{n,r}` (`tendsto_biasRankFactor_atTop`), we establish
   `\lim_{n \to \infty} \mathrm{Bias}(\hat{I}_m, I_m) = 0` under finite `p`-th moments (`p > 1`)
   of the sample maxima `X_{r:r}`, `r = 1, ..., m`.
2. **Exact unbiasedness in gamma populations (Section 6, `\eqref{bias=0}`)**: Using the
   Gamma–Dirichlet independence theorem
   (`TauCeti.Probability.indepFun_dirichletNormalize_sum_of_hasLaw_gammaMeasure`) and the
   positive homogeneity of the prefix maximum `X_{r:r}`, we prove `\Delta_{n,r} = 0` for all
   `1 \le r \le n` and hence `\mathrm{Bias}(\hat{I}_m, I_m) = 0` for all sample sizes
   `n \ge m \ge 2` under `Gamma(\alpha, \lambda)` populations (`\alpha > 0, \lambda > 0`).
3. **Specializations & non-vacuity checks**: Specializes exact gamma unbiasedness to
   the classical Gini, `m`-th Gini, extended `m`-th Gini, and S-Gini indices (Remark 2),
   verifies joint satisfiability of all hypotheses on a concrete non-degenerate `Gamma(2, 1)`
   model, and records the zero-sum check `not_isZeroSumWeights_printed_sGini_m2_d2`.

## Main declarations

- `Papers.«arxiv-2602.14861».tendsto_linearOrderStatBias_atTop`: asymptotic unbiasedness
  `\lim_{n \to \infty} \mathrm{Bias}(\hat{I}_m, I_m) = 0` (Section 5).
- `Papers.«arxiv-2602.14861».prefixMax_eq_sum_mul_dirichletNormalize`: positive homogeneity
  decomposition `X_{r:r} = (\sum_{i=1}^n X_i) \cdot \max_{1 \le i \le r} (X_i / \sum_{j=1}^n X_j)`.
- `Papers.«arxiv-2602.14861».biasRankFactor_gammaMeasure_eq_zero`: vanishing of `\Delta_{n,r}`
  under i.i.d. `Gamma(\alpha, \lambda)` samples (Section 6).
- `Papers.«arxiv-2602.14861».linearOrderStatBias_gammaMeasure_eq_zero`: exact finite-sample
  unbiasedness `\mathrm{Bias}(\hat{I}_m, I_m) = 0` for all `n \ge m \ge 2` under
  `Gamma(\alpha, \lambda)` populations (`\eqref{bias=0}`).
- `Papers.«arxiv-2602.14861».linearOrderStatBias_classicalGini_gammaMeasure`,
  `Papers.«arxiv-2602.14861».linearOrderStatBias_mthGini_gammaMeasure`,
  `Papers.«arxiv-2602.14861».linearOrderStatBias_extMthGini_gammaMeasure`,
  `Papers.«arxiv-2602.14861».linearOrderStatBias_sGiniNat_gammaMeasure`: Remark 2
  specializations.
- `Papers.«arxiv-2602.14861».gamma_unbiasedness_nonvacuous_witness`: non-vacuity sanity check
  on `Gamma(2, 1)`.
- `Papers.«arxiv-2602.14861».not_isZeroSumWeights_printed_sGini_m2_d2`: witness showing the
  `arXiv:2602.14861v1` S-Gini formula at `m = 2, ν = 2` has sum `2 ≠ 0`.

## Source correspondence

From `29-04-26-A_Linear_Order-Statistic_Inequality_Index.tex`
(`arXiv:2602.14861v2`):

- Section 5 (`\label{Asymptotic unbiasedness}`):
  `tendsto_linearOrderStatBias_atTop`.
- Section 6 (`\label{Unbiasedness_gamma}`, eq. `\eqref{bias=0}`):
  `prefixMax_eq_sum_mul_dirichletNormalize`, `biasRankFactor_gammaMeasure_eq_zero`,
  `linearOrderStatBias_gammaMeasure_eq_zero`, and Remark 2 corollaries.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators

namespace Papers.arxiv_2602_14861

/-! ### Section 5: Asymptotic Unbiasedness of `\hat{I}_m` -/

private theorem tendsto_finset_sum_zero {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ)
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n ↦ ∑ i ∈ s, f i n) Filter.atTop (nhds 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    have h0 : (0 : ℝ) + 0 = 0 := add_zero 0
    rw [← h0]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- **Section 5 Proposition** (`\label{Asymptotic unbiasedness}`): if `X_1, X_2, \ldots` are i.i.d.
non-negative random variables with finite positive mean and `\mathbb{E}[X_{r:r}^p] < \infty`
for some `p > 1` and each `r \in \{1, \ldots, m\}`, then for any `m \ge 2`,
`\lim_{n \to \infty} \mathrm{Bias}(\hat{I}_m, I_m) = 0`. -/
theorem tendsto_linearOrderStatBias_atTop {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ} (hm : 2 ≤ m) (a : Fin m → ℝ) {X : ℕ → Ω → ℝ} {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (hnonneg : ∀ᵐ x ∂ν, 0 ≤ x)
    (hmean_pos : 0 < ∫ x, x ∂ν) (hint : Integrable id ν)
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) ν P)
    {p : ℝ} (hp : 1 < p)
    (hmom : ∀ r ∈ Finset.Icc 1 m,
      Integrable (fun ω ↦ (prefixMax r (fun i : Fin r ↦ X i.1 ω)) ^ p) P) :
    Filter.Tendsto (fun n ↦ linearOrderStatBias a P (fun i : Fin n ↦ X i.1) ν)
      Filter.atTop (nhds 0) := by
  have hterm : ∀ k : Fin m, ∀ r ∈ Finset.Icc (k.1 + 1) m,
      Filter.Tendsto
        (fun n ↦ (Nat.choose m r : ℝ) * (-1 : ℝ) ^ (r - (k.1 + 1)) *
          (Nat.choose (r - 1) k.1 : ℝ) *
          biasRankFactor n r P (fun i : Fin n ↦ X i.1) ν)
        Filter.atTop (nhds 0) := by
    intro k r hr
    have hr_mem : r ∈ Finset.Icc 1 m := by
      rw [Finset.mem_Icc] at hr ⊢
      omega
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr_mem).1
    have ht :=
      tendsto_biasRankFactor_atTop hr1 hp hindep hlaw hnonneg hint hmean_pos (hmom r hr_mem)
    simpa using ht.const_mul
      ((Nat.choose m r : ℝ) * (-1 : ℝ) ^ (r - (k.1 + 1)) * (Nat.choose (r - 1) k.1 : ℝ))
  have hsum_tendsto :
      Filter.Tendsto
        (fun n ↦ (1 / (m : ℝ)) * ∑ k : Fin m, a k *
          ∑ r ∈ Finset.Icc (k.1 + 1) m,
            (Nat.choose m r : ℝ) * (-1 : ℝ) ^ (r - (k.1 + 1)) *
              (Nat.choose (r - 1) k.1 : ℝ) *
              biasRankFactor n r P (fun i : Fin n ↦ X i.1) ν)
        Filter.atTop (nhds 0) := by
    have houter : Filter.Tendsto
        (fun n ↦ ∑ k : Fin m, a k *
          ∑ r ∈ Finset.Icc (k.1 + 1) m,
            (Nat.choose m r : ℝ) * (-1 : ℝ) ^ (r - (k.1 + 1)) *
              (Nat.choose (r - 1) k.1 : ℝ) *
              biasRankFactor n r P (fun i : Fin n ↦ X i.1) ν)
        Filter.atTop (nhds 0) := by
      refine tendsto_finset_sum_zero Finset.univ _ fun k _ ↦ ?_
      have hinner : Filter.Tendsto
          (fun n ↦ ∑ r ∈ Finset.Icc (k.1 + 1) m,
            (Nat.choose m r : ℝ) * (-1 : ℝ) ^ (r - (k.1 + 1)) *
              (Nat.choose (r - 1) k.1 : ℝ) *
              biasRankFactor n r P (fun i : Fin n ↦ X i.1) ν)
          Filter.atTop (nhds 0) :=
        tendsto_finset_sum_zero (Finset.Icc (k.1 + 1) m) _ fun r hr ↦ hterm k r hr
      simpa only [mul_zero] using hinner.const_mul (a k)
    simpa only [mul_zero] using houter.const_mul (1 / (m : ℝ))
  refine hsum_tendsto.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop m] with n hmn
  exact (linearOrderStatBias_eq_sum_biasRankFactor hm hmn a hnonneg hmean_pos hint
    (hindep.precomp Fin.val_injective) (fun i : Fin n ↦ hlaw i.1)).symm

/-! ### Section 6: Exact Unbiasedness in Gamma Populations -/

/-- Positive homogeneity of the prefix maximum `X_{r:r}` (`1 \le r \le n`): for any vector
`x : Fin n → ℝ` with strictly positive total sum `0 < \sum_{i=0}^{n-1} x_i`,
`prefixMax r x = (\sum_{i=0}^{n-1} x_i) * prefixMax r (dirichletNormalize x)`. -/
theorem prefixMax_eq_sum_mul_dirichletNormalize {n r : ℕ} (hr0 : 0 < r) (hrn : r ≤ n)
    {x : Fin n → ℝ} (hpos : 0 < ∑ i : Fin n, x i) :
    prefixMax r x =
      (∑ i : Fin n, x i) *
        prefixMax r (fun i : Fin n ↦ TauCeti.Probability.dirichletNormalize x i) := by
  rw [prefixMax_eq_sup' hr0 hrn, prefixMax_eq_sup' hr0 hrn]
  have hcomp :
      (fun i : Fin r ↦ x ⟨i.1, Nat.lt_of_lt_of_le i.2 hrn⟩) =
      fun i : Fin r ↦ (∑ j : Fin n, x j) *
        TauCeti.Probability.dirichletNormalize x ⟨i.1, Nat.lt_of_lt_of_le i.2 hrn⟩ := by
    ext i
    rw [TauCeti.Probability.dirichletNormalize_apply x ⟨i.1, Nat.lt_of_lt_of_le i.2 hrn⟩,
      mul_div_cancel₀ _ hpos.ne']
  rw [hcomp]
  let s : Finset (Fin r) := Finset.univ
  have hs : s.Nonempty := ⟨⟨0, hr0⟩, Finset.mem_univ _⟩
  change s.sup' hs (fun i : Fin r ↦ (∑ j : Fin n, x j) *
      TauCeti.Probability.dirichletNormalize x ⟨i.1, Nat.lt_of_lt_of_le i.2 hrn⟩) =
    (∑ j : Fin n, x j) *
      s.sup' hs (fun i : Fin r ↦
        TauCeti.Probability.dirichletNormalize x ⟨i.1, Nat.lt_of_lt_of_le i.2 hrn⟩)
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le hs _ fun i _ ↦ ?_
    exact mul_le_mul_of_nonneg_left
      (Finset.le_sup'_of_le _ (Finset.mem_univ i) le_rfl) hpos.le
  · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' hs
      (fun i : Fin r ↦
        TauCeti.Probability.dirichletNormalize x ⟨i.1, Nat.lt_of_lt_of_le i.2 hrn⟩)
    rw [hi₀]
    exact Finset.le_sup'_of_le _ (Finset.mem_univ i₀) le_rfl

/-- Under an i.i.d. `Gamma(\alpha, \lambda)` sample (`\alpha > 0, \lambda > 0`, `n \ge 1`), the
normalized prefix maximum `g(X_1 / S_n, \ldots, X_n / S_n)` is independent of the sample sum
`S_n = \sum_{i=1}^n X_i` (Mosimann 1962, Theorem 2.1). -/
theorem indepFun_prefixMax_dirichletNormalize_sum_gammaMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n r : ℕ} (hn : 1 ≤ n) {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    {X : Fin n → Ω → ℝ} (hindep : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) (gammaMeasure α lam) P) :
    IndepFun
      (fun ω ↦ prefixMax r (fun i : Fin n ↦
        TauCeti.Probability.dirichletNormalize (fun j ↦ X j ω) i))
      (fun ω ↦ ∑ i : Fin n, X i ω) P := by
  have _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hdir := TauCeti.Probability.indepFun_dirichletNormalize_sum_of_hasLaw_gammaMeasure
    (fun _ : Fin n ↦ hα) hlam hindep hX
  have hmeas : Measurable (fun v : EuclideanSpace ℝ (Fin n) ↦
      prefixMax r (fun i : Fin n ↦ v i)) :=
    (measurable_prefixMax r).comp
      (Measurable.of_eval fun i ↦
        (continuous_apply i).measurable.comp (EuclideanSpace.equiv (Fin n) ℝ).continuous.measurable)
  exact hdir.comp hmeas measurable_id

/-- **Section 6 rank factor vanishing**: for `1 \le r \le n` and an i.i.d. sample
`X_1, \ldots, X_n` from `Gamma(\alpha, \lambda)` (`\alpha > 0, \lambda > 0`),
`\Delta_{n,r} = 0`. -/
theorem biasRankFactor_gammaMeasure_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n r : ℕ} (hr1 : 1 ≤ r) (hrn : r ≤ n) {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    {X : Fin n → Ω → ℝ} (hindep : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) (gammaMeasure α lam) P) :
    biasRankFactor n r P X (gammaMeasure α lam) = 0 := by
  have hn : 0 < n := Nat.lt_of_lt_of_le hr1 hrn
  have _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have _ : IsProbabilityMeasure (gammaMeasure α lam) := isProbabilityMeasure_gammaMeasure hα hlam
  have _ : IsProbabilityMeasure P := (hX ⟨0, hn⟩).isProbabilityMeasure
  have hall_pos : ∀ᵐ ω ∂P, ∀ i : Fin n, 0 < X i ω := by
    rw [ae_all_iff]
    intro i
    exact ((hX i).ae_iff (measurable_const.lt measurable_id)).mpr
      (TauCeti.Probability.ae_pos_gammaMeasure α lam)
  have hsum_pos : ∀ᵐ ω ∂P, 0 < ∑ i : Fin n, X i ω := by
    filter_upwards [hall_pos] with ω hω
    exact Finset.sum_pos (fun i _ ↦ hω i) Finset.univ_nonempty
  set g : Ω → ℝ := fun ω ↦ prefixMax r (fun i : Fin n ↦
    TauCeti.Probability.dirichletNormalize (fun j ↦ X j ω) i)
  set S : Ω → ℝ := fun ω ↦ ∑ i : Fin n, X i ω
  have hprod_ae : (fun ω ↦ prefixMax r (fun i ↦ X i ω)) =ᵐ[P] fun ω ↦ g ω * S ω := by
    filter_upwards [hsum_pos] with ω hs
    rw [prefixMax_eq_sum_mul_dirichletNormalize (by omega) hrn hs, mul_comm]
  have hratio_ae :
      (fun ω ↦ prefixMax r (fun i ↦ X i ω) / sampleMean (fun i ↦ X i ω)) =ᵐ[P]
        fun ω ↦ (n : ℝ) * g ω := by
    filter_upwards [hsum_pos] with ω hs
    rw [prefixMax_eq_sum_mul_dirichletNormalize (by omega) hrn hs, sampleMean_apply]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hs_ne : ∑ i : Fin n, X i ω ≠ 0 := hs.ne'
    dsimp [g]
    field_simp [hn_ne, hs_ne]
  have hg_aemeas : AEMeasurable g P :=
    (measurable_prefixMax r).comp_aemeasurable
      (AEMeasurable.of_eval fun i ↦
        ((continuous_apply i).measurable.comp
          (EuclideanSpace.equiv (Fin n) ℝ).continuous.measurable).comp_aemeasurable
          (TauCeti.Probability.measurable_dirichletNormalize.comp_aemeasurable
            (AEMeasurable.of_eval fun j ↦ (hX j).aemeasurable)))
  have hS_aemeas : AEMeasurable S P :=
    Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦ (hX i).aemeasurable
  have hind : IndepFun g S P :=
    indepFun_prefixMax_dirichletNormalize_sum_gammaMeasure (by omega) hα hlam hindep hX
  have hmul_int : (∫ ω, g ω * S ω ∂P) = (∫ ω, g ω ∂P) * (∫ ω, S ω ∂P) :=
    hind.integral_mul_eq_mul_integral hg_aemeas.aestronglyMeasurable hS_aemeas.aestronglyMeasurable
  have hint_id : Integrable id (gammaMeasure α lam) :=
    (TauCeti.Probability.integrable_pow_gammaMeasure hα hlam 1).congr
      (.of_forall fun x ↦ by simp)
  have hX_int : ∀ i : Fin n, Integrable (X i) P := fun i ↦ (hX i).integrable_comp hint_id
  have hS_int : ∫ ω, S ω ∂P = (n : ℝ) * ∫ x, x ∂gammaMeasure α lam := by
    rw [integral_finsetSum Finset.univ fun i _ ↦ hX_int i]
    have hi : ∀ i : Fin n, ∫ ω, X i ω ∂P = ∫ x, x ∂gammaMeasure α lam := fun i ↦ by
      rw [← (hX i).map_eq]
      exact (integral_map (hX i).aemeasurable measurable_id.aestronglyMeasurable).symm
    simp_rw [hi, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hpi := hindep.hasLaw_pi hX
  have hmax_eq :
      (∫ y : Fin n → ℝ, prefixMax r y ∂(Measure.pi fun _ : Fin n ↦ gammaMeasure α lam)) =
        ∫ ω, prefixMax r (fun i ↦ X i ω) ∂P := by
    rw [← hpi.map_eq, integral_map hpi.aemeasurable (measurable_prefixMax r).aestronglyMeasurable]
  have hmean_pos : 0 < ∫ x, x ∂gammaMeasure α lam := by
    rw [TauCeti.Probability.integral_id_gammaMeasure hα hlam]
    exact div_pos hα hlam
  rw [biasRankFactor_apply, integral_congr_ae hratio_ae, integral_const_mul,
    hmax_eq, integral_congr_ae hprod_ae, hmul_int, hS_int]
  have hmu_ne : (∫ x, x ∂gammaMeasure α lam) ≠ 0 := hmean_pos.ne'
  field_simp [hmu_ne]
  ring

/-- **Main Theorem (Section 6, `\eqref{bias=0}`)**: for any `m \ge 2`, any sample size
`n \ge m`, any weight vector `a : Fin m → ℝ`, and any i.i.d. sample `X_1, \ldots, X_n` from
`Gamma(\alpha, \lambda)` (`\alpha > 0, \lambda > 0`), the linear order-statistic inequality
index estimator `\hat{I}_m` is **exactly unbiased**:
`\mathrm{Bias}(\hat{I}_m, I_m) = 0`. -/
theorem linearOrderStatBias_gammaMeasure_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n m : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) (a : Fin m → ℝ) {α lam : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) {X : Fin n → Ω → ℝ}
    (hindep : iIndepFun X P) (hX : ∀ i, HasLaw (X i) (gammaMeasure α lam) P) :
    linearOrderStatBias a P X (gammaMeasure α lam) = 0 := by
  have _ : IsProbabilityMeasure (gammaMeasure α lam) := isProbabilityMeasure_gammaMeasure hα hlam
  have hnonneg : ∀ᵐ x ∂gammaMeasure α lam, 0 ≤ x := by
    filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure α lam] with x hx
    exact hx.le
  have hint : Integrable id (gammaMeasure α lam) :=
    (TauCeti.Probability.integrable_pow_gammaMeasure hα hlam 1).congr
      (.of_forall fun x ↦ by simp)
  have hmean_pos : 0 < ∫ x, x ∂gammaMeasure α lam := by
    rw [TauCeti.Probability.integral_id_gammaMeasure hα hlam]
    exact div_pos hα hlam
  rw [linearOrderStatBias_eq_sum_biasRankFactor hm hmn a hnonneg hmean_pos hint hindep hX]
  have hzero : ∀ k : Fin m, ∀ r ∈ Finset.Icc (k.1 + 1) m,
      biasRankFactor n r P X (gammaMeasure α lam) = 0 := by
    intro k r hr
    have hr_bounds := Finset.mem_Icc.mp hr
    exact biasRankFactor_gammaMeasure_eq_zero (by omega) (by omega) hα hlam hindep hX
  have hinner : ∀ k ∈ (Finset.univ : Finset (Fin m)),
      a k * ∑ r ∈ Finset.Icc (k.1 + 1) m,
        (Nat.choose m r : ℝ) * (-1 : ℝ) ^ (r - (k.1 + 1)) *
          (Nat.choose (r - 1) k.1 : ℝ) *
          biasRankFactor n r P X (gammaMeasure α lam) = 0 := by
    intro k _
    have hs : ∑ r ∈ Finset.Icc (k.1 + 1) m,
        (Nat.choose m r : ℝ) * (-1 : ℝ) ^ (r - (k.1 + 1)) *
          (Nat.choose (r - 1) k.1 : ℝ) *
          biasRankFactor n r P X (gammaMeasure α lam) = 0 :=
      Finset.sum_eq_zero fun r hr ↦ by rw [hzero k r hr, mul_zero]
    rw [hs, mul_zero]
  rw [Finset.sum_eq_zero hinner, mul_zero]

/-! ### Remark 2: Specializations to Classical, `m`-th, Extended `m`-th, and S-Gini Estimators -/

/-- Remark 2: Exact unbiasedness of the classical Gini estimator (`m = 2`) under
`Gamma(\alpha, \lambda)` populations for all `n \ge 2` (Deltas 2003; Baydil et al. 2025). -/
theorem linearOrderStatBias_classicalGini_gammaMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} (hn : 2 ≤ n) {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    {X : Fin n → Ω → ℝ} (hindep : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) (gammaMeasure α lam) P) :
    linearOrderStatBias classicalGiniWeights P X (gammaMeasure α lam) = 0 :=
  linearOrderStatBias_gammaMeasure_eq_zero le_rfl hn classicalGiniWeights hα hlam hindep hX

/-- Remark 2: Exact unbiasedness of the `m`-th Gini estimator (`m \ge 2`) under
`Gamma(\alpha, \lambda)` populations for all `n \ge m` (Vila and Saulo 2025). -/
theorem linearOrderStatBias_mthGini_gammaMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n m : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) {α lam : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) {X : Fin n → Ω → ℝ} (hindep : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) (gammaMeasure α lam) P) :
    linearOrderStatBias (mthGiniWeights m) P X (gammaMeasure α lam) = 0 :=
  linearOrderStatBias_gammaMeasure_eq_zero hm hmn (mthGiniWeights m) hα hlam hindep hX

/-- Remark 2: Exact unbiasedness of the extended `m`-th Gini estimator `IG_m(j, k)` under
`Gamma(\alpha, \lambda)` populations for all `n \ge m \ge 2` (Vila and Saulo 2026). -/
theorem linearOrderStatBias_extMthGini_gammaMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n m : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) (j k : Fin m) {α lam : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) {X : Fin n → Ω → ℝ} (hindep : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) (gammaMeasure α lam) P) :
    linearOrderStatBias (extMthGiniWeights m j k) P X (gammaMeasure α lam) = 0 :=
  linearOrderStatBias_gammaMeasure_eq_zero hm hmn (extMthGiniWeights m j k) hα hlam hindep hX

/-- Remark 2: Exact unbiasedness of the integer-order S-Gini estimator under
`Gamma(\alpha, \lambda)` populations for all `n \ge m \ge 2` and `d \ge 1`. -/
theorem linearOrderStatBias_sGiniNat_gammaMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n m : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) (d : ℕ) {α lam : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) {X : Fin n → Ω → ℝ} (hindep : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) (gammaMeasure α lam) P) :
    linearOrderStatBias (sGiniNatWeights m d) P X (gammaMeasure α lam) = 0 :=
  linearOrderStatBias_gammaMeasure_eq_zero hm hmn (sGiniNatWeights m d) hα hlam hindep hX

/-! ### Non-Vacuity Witness and Source Discrepancy Counterexample -/

/-- Non-vacuity check on `Gamma(2, 1)` (`n = 3, m = 2`): all hypotheses of
`linearOrderStatBias_gammaMeasure_eq_zero` are jointly satisfied by coordinate projections on
`Measure.pi (fun _ : Fin 3 ↦ gammaMeasure 2 1)`, yielding `Bias = 0` while the population mean
equals `2 > 0`. -/
theorem gamma_unbiasedness_nonvacuous_witness :
    let ν := gammaMeasure 2 1
    let P := Measure.pi fun _ : Fin 3 ↦ ν
    let X : Fin 3 → (Fin 3 → ℝ) → ℝ := fun i x ↦ x i
    (∫ x, x ∂ν = 2) ∧
      linearOrderStatBias classicalGiniWeights P X ν = 0 := by
  intro ν P X
  have _ : IsProbabilityMeasure ν := isProbabilityMeasure_gammaMeasure two_pos one_pos
  have hindep : iIndepFun X P := iIndepFun_pi fun _ ↦ aemeasurable_id
  have hX : ∀ i : Fin 3, HasLaw (X i) ν P := fun i ↦
    ⟨(measurable_pi_apply i).aemeasurable,
      (measurePreserving_eval (fun _ : Fin 3 ↦ ν) i).map_eq⟩
  refine ⟨?_, linearOrderStatBias_gammaMeasure_eq_zero le_rfl (by omega)
    classicalGiniWeights two_pos one_pos hindep hX⟩
  rw [TauCeti.Probability.integral_id_gammaMeasure two_pos one_pos]
  norm_num

/-- Counterexample witness for Table 1 (`\label{Table-1}`, row 5): for `m = 2` and `\nu = 2`,
the printed weight formula `a_k = \nu [1 - \binom{m - k + \nu - 1}{m - k} / \binom{m + \nu - 1}{m}]`
evaluates to `(2/3, 4/3)`, whose sum is `2 ≠ 0`. -/
theorem not_isZeroSumWeights_printed_sGini_m2_d2 :
    let aPrinted : Fin 2 → ℝ := fun k ↦
      (2 : ℝ) * (1 - (Nat.choose (2 - (k.1 + 1) + 2 - 1) (2 - (k.1 + 1)) : ℝ) /
        (Nat.choose (2 + 2 - 1) 2 : ℝ))
    ¬ IsZeroSumWeights aPrinted := by
  intro aPrinted hsum
  rw [isZeroSumWeights_iff, Fin.sum_univ_two] at hsum
  dsimp [aPrinted] at hsum
  norm_num at hsum

end Papers.arxiv_2602_14861
