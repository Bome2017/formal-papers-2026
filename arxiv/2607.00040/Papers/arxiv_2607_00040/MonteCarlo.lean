module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raffaele Sarno, "Quantum Amplitude
   Estimation in Gradient-Based Stochastic Optimization", arXiv:2607.00040,
   https://arxiv.org/abs/2607.00040. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.Moments.Covariance

/-!
# Monte Carlo Sample Mean and Bernoulli Cramér–Rao Optimality

This module formalizes Section 2 ("Monte Carlo Method") of Raffaele Sarno,
*Quantum Amplitude Estimation in Gradient-Based Stochastic Optimization* (`arXiv:2607.00040`):

* The arithmetic mean estimator `sampleMean` of `M` independent random variables, its unbiasedness,
  exact variance `σ² / M`, and `O(M^{-1/2})` standard deviation convergence rate
  (`main.tex:101-125`).
* Remark 2.1 (`rem:mc_opt`, `main.tex:127-139`): the finite-sample Bernoulli Cramér–Rao lower bound
  `Var[T] ≥ (M · I(a))⁻¹ = a(1-a)/M` with Fisher information `I(a) = (a(1-a))⁻¹`, and exact
  attainment of the bound by the Monte Carlo sample mean.

## Main definitions

* `Papers.arxiv_2607_00040.sampleMean`: arithmetic mean of `M` real-valued random variables.
* `Papers.arxiv_2607_00040.stdDev`: standard deviation `√(Var[X; μ])`.
* `Papers.arxiv_2607_00040.bernoulliFisherInfo`: Fisher information `(a(1-a))⁻¹` of a
  `Bernoulli(a)` trial.
* `Papers.arxiv_2607_00040.bernoulliProdMeasure`: product measure of `M` i.i.d. `Bernoulli(a)`
  trials on `Fin M → Bool`.
* `Papers.arxiv_2607_00040.bernoulliSampleMean`: Monte Carlo estimator on `Fin M → Bool`.

## Main results

* `Papers.arxiv_2607_00040.integral_sampleMean`: unbiasedness of the sample mean.
* `Papers.arxiv_2607_00040.variance_sampleMean`: `Var[sampleMean X; μ] = σ² / M`.
* `Papers.arxiv_2607_00040.stdDev_sampleMean`: `stdDev (sampleMean X) μ = σ / √M`.
* `Papers.arxiv_2607_00040.isBigO_stdDev_sampleMean`: `O(M^{-1/2})` standard-deviation scaling.
* `Papers.arxiv_2607_00040.cramer_rao_bernoulli`: Remark 2.1 Cramér–Rao lower bound for any
  unbiased estimator on `M` i.i.d. `Bernoulli(a)` samples.
* `Papers.arxiv_2607_00040.mc_bernoulli_achieves_cramer_rao`: exact attainment by the MC mean.
-/

public section

namespace Papers.arxiv_2607_00040

open MeasureTheory ProbabilityTheory Finset Filter Asymptotics

section SampleMean

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Arithmetic mean estimator `(1 / M) ∑ i, X i` of `M` real-valued random variables
(`main.tex:109`). -/
noncomputable def sampleMean {M : ℕ} (X : Fin M → Ω → ℝ) (ω : Ω) : ℝ :=
  (M : ℝ)⁻¹ * ∑ i : Fin M, X i ω

theorem aestronglyMeasurable_sampleMean {M : ℕ} {μ : Measure Ω} {X : Fin M → Ω → ℝ}
    (hMeas : ∀ i, AEStronglyMeasurable (X i) μ) :
    AEStronglyMeasurable (sampleMean X) μ := by
  have hEq : sampleMean X = fun ω => (M : ℝ)⁻¹ * (∑ i : Fin M, X i) ω := by
    ext ω; simp [sampleMean]
  rw [hEq]
  exact (Finset.aestronglyMeasurable_sum univ fun i _ => hMeas i).const_mul _

/-- Standard deviation `√(Var[X; μ])` of a real-valued random variable (`main.tex:122`). -/
noncomputable def stdDev (X : Ω → ℝ) (μ : Measure Ω) : ℝ :=
  Real.sqrt (variance X μ)

/-- Unbiasedness of the Monte Carlo sample mean: if each `X i` is integrable with mean `θ` and
`M ≥ 1`, then `E[sampleMean X] = θ` (`main.tex:111-112`). -/
theorem integral_sampleMean {M : ℕ} (hM : 0 < M) {μ : Measure Ω} {X : Fin M → Ω → ℝ} {θ : ℝ}
    (hInt : ∀ i, Integrable (X i) μ) (hMean : ∀ i, ∫ ω, X i ω ∂μ = θ) :
    ∫ ω, sampleMean X ω ∂μ = θ := by
  unfold sampleMean
  rw [integral_const_mul, integral_finsetSum _ (fun i _ => hInt i)]
  simp only [hMean, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  field_simp [hM0]

/-- Variance of the sample mean of mutually independent square-integrable random variables equals
`(1 / M²) ∑ i, Var[X i]` (`main.tex:116-117`). -/
theorem variance_sampleMean_eq_sum {M : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Fin M → Ω → ℝ} (hIndep : iIndepFun X μ) (hMem : ∀ i, MemLp (X i) 2 μ) :
    variance (sampleMean X) μ = ((M : ℝ) ^ 2)⁻¹ * ∑ i : Fin M, variance (X i) μ := by
  have hmean : sampleMean X = fun ω => (M : ℝ)⁻¹ * (∑ i : Fin M, X i) ω := by
    ext ω; simp [sampleMean]
  rw [hmean, variance_const_mul, inv_pow, variance_sum hMem]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · exact covariance_self (hMem i).aestronglyMeasurable.aemeasurable
  · intro j _ hji
    exact (hIndep.indepFun hji.symm).covariance_eq_zero (hMem i) (hMem j)
  · intro hi; exact absurd (mem_univ i) hi

/-- Variance of the sample mean of `M ≥ 1` independent random variables with common variance `σ²`
equals `σ² / M` (`main.tex:114-119`). -/
theorem variance_sampleMean {M : ℕ} (hM : 0 < M) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Fin M → Ω → ℝ} {σ : ℝ} (hIndep : iIndepFun X μ) (hMem : ∀ i, MemLp (X i) 2 μ)
    (hVar : ∀ i, variance (X i) μ = σ ^ 2) :
    variance (sampleMean X) μ = σ ^ 2 / M := by
  rw [variance_sampleMean_eq_sum hIndep hMem]
  simp only [hVar, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  field_simp [hM0]

/-- Mean squared error equals variance for an unbiased Monte Carlo sample mean (`main.tex:115`). -/
theorem variance_sampleMean_eq_integral_sq {M : ℕ} (hM : 0 < M) {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Fin M → Ω → ℝ} {θ : ℝ}
    (hMem : ∀ i, MemLp (X i) 2 μ) (hMean : ∀ i, ∫ ω, X i ω ∂μ = θ) :
    variance (sampleMean X) μ = ∫ ω, (sampleMean X ω - θ) ^ 2 ∂μ := by
  have hInt : ∀ i, Integrable (X i) μ := fun i => (hMem i).integrable one_le_two
  have hMeas : AEMeasurable (sampleMean X) μ := by
    have hEq : sampleMean X = fun ω => (M : ℝ)⁻¹ * (∑ i : Fin M, X i) ω := by
      ext ω; simp [sampleMean]
    rw [hEq]
    exact (Finset.aemeasurable_sum univ fun i _ =>
      (hMem i).aestronglyMeasurable.aemeasurable).const_mul _
  rw [variance_eq_integral hMeas, integral_sampleMean hM hInt hMean]

/-- Standard deviation of the sample mean of `M ≥ 1` independent random variables with common
variance `σ²` (`σ ≥ 0`) equals `σ / √M` (`main.tex:122`). -/
theorem stdDev_sampleMean {M : ℕ} (hM : 0 < M) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Fin M → Ω → ℝ} {σ : ℝ} (hσ : 0 ≤ σ) (hIndep : iIndepFun X μ)
    (hMem : ∀ i, MemLp (X i) 2 μ) (hVar : ∀ i, variance (X i) μ = σ ^ 2) :
    stdDev (sampleMean X) μ = σ / Real.sqrt M := by
  unfold stdDev
  rw [variance_sampleMean hM hIndep hMem hVar, Real.sqrt_div (sq_nonneg σ), Real.sqrt_sq hσ]

/-- Asymptotic `O(M^{-1/2})` convergence rate of the Monte Carlo standard deviation
(`main.tex:124`). -/
theorem isBigO_stdDev_sampleMean {Ω_seq : ℕ → Type*} [∀ M, MeasurableSpace (Ω_seq M)]
    {μ : ∀ M, Measure (Ω_seq M)} [∀ M, IsProbabilityMeasure (μ M)]
    {X : ∀ M, Fin M → Ω_seq M → ℝ} {σ : ℝ} (hσ : 0 ≤ σ)
    (hIndep : ∀ M, 0 < M → iIndepFun (X M) (μ M))
    (hMem : ∀ M, 0 < M → ∀ i, MemLp (X M i) 2 (μ M))
    (hVar : ∀ M, 0 < M → ∀ i, variance (X M i) (μ M) = σ ^ 2) :
    (fun M : ℕ => stdDev (sampleMean (X M)) (μ M)) =O[atTop]
      (fun M : ℕ => (M : ℝ) ^ (-(1 / 2 : ℝ))) := by
  refine IsBigO.of_bound σ ?_
  filter_upwards [eventually_ge_atTop 1] with M hM
  have hMpos : 0 < M := Nat.succ_le_iff.mp hM
  rw [stdDev_sampleMean hMpos hσ (hIndep M hMpos) (hMem M hMpos) (hVar M hMpos)]
  have hMreal : (0 : ℝ) < M := Nat.cast_pos.mpr hMpos
  have hpow : (M : ℝ) ^ (-(1 / 2 : ℝ)) = (Real.sqrt M)⁻¹ := by
    rw [Real.rpow_neg hMreal.le, ← Real.sqrt_eq_rpow]
  rw [hpow, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    abs_of_nonneg (by positivity), div_eq_mul_inv]

end SampleMean

section BernoulliCramerRao

open scoped unitInterval

/-- Fisher information `I(a) = (a(1 - a))⁻¹` of a single `Bernoulli(a)` trial
(`main.tex:134`). -/
noncomputable def bernoulliFisherInfo (a : ℝ) : ℝ :=
  (a * (1 - a))⁻¹

/-- Real probability mass of an outcome `x : Fin M → Bool` under `M` i.i.d. `Bernoulli(a)`
trials. -/
def bernoulliJointProb (M : ℕ) (a : ℝ) (x : Fin M → Bool) : ℝ :=
  ∏ i : Fin M, if x i then a else 1 - a

/-- Number of `true` entries in a sample `x : Fin M → Bool`. -/
def boolCount {M : ℕ} (x : Fin M → Bool) : ℕ :=
  (univ.filter fun i : Fin M => x i = true).card

/-- Product probability measure of `M` i.i.d. `Bernoulli(p)` trials on `Fin M → Bool`. -/
noncomputable def bernoulliProdMeasure (M : ℕ) (p : I) : Measure (Fin M → Bool) :=
  Measure.pi fun _ : Fin M => bernoulliMeasure true false p

instance instIsProbabilityMeasure_bernoulliProdMeasure (M : ℕ) (p : I) :
    IsProbabilityMeasure (bernoulliProdMeasure M p) := by
  unfold bernoulliProdMeasure
  infer_instance

/-- Monte Carlo arithmetic-mean estimator on `M` Bernoulli trials. -/
noncomputable def bernoulliSampleMean (M : ℕ) (x : Fin M → Bool) : ℝ :=
  sampleMean (fun i (y : Fin M → Bool) => if y i then (1 : ℝ) else 0) x

private lemma bernoulliJointProb_nonneg (M : ℕ) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (x : Fin M → Bool) : 0 ≤ bernoulliJointProb M a x := by
  unfold bernoulliJointProb
  refine Finset.prod_nonneg fun i _ => ?_
  split_ifs <;> linarith

private lemma bernoulliJointProb_eq_pow (M : ℕ) (a : ℝ) (x : Fin M → Bool) :
    bernoulliJointProb M a x = a ^ boolCount x * (1 - a) ^ (M - boolCount x) := by
  unfold bernoulliJointProb boolCount
  rw [← Finset.prod_filter_mul_prod_filter_not univ (fun i : Fin M => x i = true)]
  have h1 : ∏ i ∈ univ.filter (fun i : Fin M => x i = true), (if x i then a else 1 - a) =
      a ^ (univ.filter (fun i : Fin M => x i = true)).card := by
    calc ∏ i ∈ univ.filter (fun i : Fin M => x i = true), (if x i then a else 1 - a)
        = ∏ _i ∈ univ.filter (fun i : Fin M => x i = true), a :=
          Finset.prod_congr rfl fun i hi => by simp [(mem_filter.mp hi).2]
      _ = a ^ (univ.filter (fun i : Fin M => x i = true)).card := Finset.prod_const a
  have h2 : ∏ i ∈ univ.filter (fun i : Fin M => ¬ x i = true), (if x i then a else 1 - a) =
      (1 - a) ^ (M - (univ.filter (fun i : Fin M => x i = true)).card) := by
    calc ∏ i ∈ univ.filter (fun i : Fin M => ¬ x i = true), (if x i then a else 1 - a)
        = ∏ _i ∈ univ.filter (fun i : Fin M => ¬ x i = true), (1 - a) :=
          Finset.prod_congr rfl fun i hi => by
            have hni : x i = false := Bool.eq_false_iff.mpr (mem_filter.mp hi).2
            simp [hni]
      _ = (1 - a) ^ (univ.filter (fun i : Fin M => ¬ x i = true)).card := Finset.prod_const _
      _ = (1 - a) ^ (M - (univ.filter (fun i : Fin M => x i = true)).card) := by
          congr 1
          have hcard := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin M)))
            (p := fun i => x i = true)
          simp only [card_univ, Fintype.card_fin] at hcard
          omega
  rw [h1, h2]

private lemma sum_bernoulliJointProb (M : ℕ) (a : ℝ) :
    ∑ x : Fin M → Bool, bernoulliJointProb M a x = 1 := by
  unfold bernoulliJointProb
  rw [← Fintype.prod_sum (fun (_ : Fin M) (b : Bool) => if b then a else 1 - a)]
  simp

private lemma bernoulliProdMeasure_singleton (M : ℕ) (p : I) (x : Fin M → Bool) :
    bernoulliProdMeasure M p {x} = ENNReal.ofReal (bernoulliJointProb M p x) := by
  have hset : ({x} : Set (Fin M → Bool)) = Set.univ.pi fun i => {x i} := by
    ext y; simp [funext_iff]
  rw [hset, bernoulliProdMeasure, Measure.pi_pi]
  have hprod : ∏ i : Fin M, bernoulliMeasure true false p {x i} =
      ∏ i : Fin M, ENNReal.ofReal (if x i then (p : ℝ) else 1 - p) := by
    refine Finset.prod_congr rfl fun i _ => ?_
    cases hxi : x i
    · rw [bernoulliMeasure_apply_of_notMem_of_mem p (measurableSet_singleton false)
        (by simp) (by simp)]
      simp [ENNReal.ofReal_eq_coe_nnreal (sub_nonneg.mpr p.2.2)]
      rfl
    · rw [bernoulliMeasure_apply_of_mem_of_notMem p (measurableSet_singleton true)
        (by simp) (by simp)]
      simp [ENNReal.ofReal_eq_coe_nnreal p.2.1]
      rfl
  rw [hprod, bernoulliJointProb, ENNReal.ofReal_prod_of_nonneg]
  intro i _
  split_ifs
  · exact p.2.1
  · exact sub_nonneg.mpr p.2.2

private lemma integral_bernoulliProdMeasure (M : ℕ) (p : I) (f : (Fin M → Bool) → ℝ) :
    ∫ x, f x ∂bernoulliProdMeasure M p = ∑ x : Fin M → Bool, bernoulliJointProb M p x * f x := by
  rw [integral_fintype (Integrable.of_finite)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Measure.real, bernoulliProdMeasure_singleton,
    ENNReal.toReal_ofReal (bernoulliJointProb_nonneg M p.2.1 p.2.2 x), smul_eq_mul]

private lemma variance_bernoulliProdMeasure (M : ℕ) (p : I) (f : (Fin M → Bool) → ℝ) :
    variance f (bernoulliProdMeasure M p) =
      ∑ x : Fin M → Bool,
        bernoulliJointProb M p x * (f x - ∫ y, f y ∂bernoulliProdMeasure M p) ^ 2 := by
  rw [variance_eq_integral (Measurable.of_discrete.aemeasurable), integral_bernoulliProdMeasure]

private lemma hasDerivAt_pow_mul_one_sub_pow (M k : ℕ) (hk : k ≤ M) {a : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) :
    HasDerivAt (fun t : ℝ => t ^ k * (1 - t) ^ (M - k))
      ((((k : ℝ) - M * a) / (a * (1 - a))) * (a ^ k * (1 - a) ^ (M - k))) a := by
  have h1 : HasDerivAt (fun t : ℝ => t ^ k) ((k : ℝ) * a ^ (k - 1)) a := hasDerivAt_pow k a
  have hsub : HasDerivAt (fun t : ℝ => 1 - t) (-1) a := by
    simpa using (hasDerivAt_id a).const_sub (1 : ℝ)
  have h2 : HasDerivAt (fun t : ℝ => (1 - t) ^ (M - k))
      ((↑(M - k) : ℝ) * (1 - a) ^ (M - k - 1) * (-1)) a :=
    (hasDerivAt_pow (M - k) (1 - a)).comp a hsub
  convert h1.mul h2 using 1
  have hden : a * (1 - a) ≠ 0 := mul_ne_zero ha0.ne' (sub_pos.mpr ha1).ne'
  have hcast : (↑(M - k) : ℝ) = (M : ℝ) - k := Nat.cast_sub hk
  rw [hcast]
  have hk_eq : a * (k * a ^ (k - 1)) = k * a ^ k := by
    cases k with
    | zero => simp
    | succ k' =>
      simp only [Nat.add_sub_cancel]
      ring
  have hmk_eq : (1 - a) * (((M : ℝ) - k) * (1 - a) ^ (M - k - 1)) =
      ((M : ℝ) - k) * (1 - a) ^ (M - k) := by
    cases h : M - k with
    | zero =>
      have : (M : ℝ) = k := by exact_mod_cast (show M = k by omega)
      simp [this]
    | succ m' =>
      simp only [Nat.add_sub_cancel]
      ring
  have hmul : a * (1 - a) *
      ((k : ℝ) * a ^ (k - 1) * (1 - a) ^ (M - k) +
        a ^ k * (((M : ℝ) - k) * (1 - a) ^ (M - k - 1) * -1)) =
      ((k : ℝ) - M * a) * (a ^ k * (1 - a) ^ (M - k)) := by
    calc a * (1 - a) *
          ((k : ℝ) * a ^ (k - 1) * (1 - a) ^ (M - k) +
            a ^ k * (((M : ℝ) - k) * (1 - a) ^ (M - k - 1) * -1))
        = (1 - a) * (a * (k * a ^ (k - 1))) * (1 - a) ^ (M - k) -
            a * a ^ k * ((1 - a) * (((M : ℝ) - k) * (1 - a) ^ (M - k - 1))) := by ring
      _ = (1 - a) * (k * a ^ k) * (1 - a) ^ (M - k) -
            a * a ^ k * (((M : ℝ) - k) * (1 - a) ^ (M - k)) := by rw [hk_eq, hmk_eq]
      _ = ((k : ℝ) - M * a) * (a ^ k * (1 - a) ^ (M - k)) := by ring
  symm
  calc (k : ℝ) * a ^ (k - 1) * (1 - a) ^ (M - k) +
        a ^ k * (((M : ℝ) - k) * (1 - a) ^ (M - k - 1) * -1)
      = (a * (1 - a) * ((k : ℝ) * a ^ (k - 1) * (1 - a) ^ (M - k) +
          a ^ k * (((M : ℝ) - k) * (1 - a) ^ (M - k - 1) * -1))) / (a * (1 - a)) := by
        rw [mul_div_cancel_left₀ _ hden]
    _ = (((k : ℝ) - M * a) * (a ^ k * (1 - a) ^ (M - k))) / (a * (1 - a)) := by rw [hmul]
    _ = ((k : ℝ) - M * a) / (a * (1 - a)) * (a ^ k * (1 - a) ^ (M - k)) := by ring

private lemma boolCount_le {M : ℕ} (x : Fin M → Bool) : boolCount x ≤ M := by
  unfold boolCount
  exact (Finset.card_filter_le _ _).trans (by simp)

private lemma boolCount_eq_sum {M : ℕ} (x : Fin M → Bool) :
    (boolCount x : ℝ) = ∑ i : Fin M, if x i then (1 : ℝ) else 0 := by
  unfold boolCount
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul, mul_one]

private lemma integral_bernoulliCoord (p : I) :
    ∫ b : Bool, (if b then (1 : ℝ) else 0) ∂bernoulliMeasure true false p = p := by
  rw [integral_bernoulliMeasure]
  simp

private lemma variance_bernoulliCoord (p : I) :
    variance (fun b : Bool => if b then (1 : ℝ) else 0) (bernoulliMeasure true false p) =
      (p : ℝ) * (1 - p) := by
  rw [variance_eq_integral Measurable.of_discrete.aemeasurable, integral_bernoulliCoord,
    integral_bernoulliMeasure]
  simp only [↓reduceIte, Bool.false_eq_true, smul_eq_mul]
  ring

private lemma variance_boolCount (M : ℕ) (p : I) :
    variance (fun x : Fin M → Bool => (boolCount x : ℝ)) (bernoulliProdMeasure M p) =
      M * ((p : ℝ) * (1 - p)) := by
  have hfun : (fun x : Fin M → Bool => (boolCount x : ℝ)) =
      ∑ i : Fin M, fun x : Fin M → Bool => (if x i then (1 : ℝ) else 0) := by
    ext x; simp [boolCount_eq_sum]
  rw [hfun, bernoulliProdMeasure,
    variance_sum_pi (X := fun (_ : Fin M) (b : Bool) => if b then (1 : ℝ) else 0)
      (fun _ => MemLp.of_discrete)]
  simp [variance_bernoulliCoord]

private lemma integral_boolCount (M : ℕ) (p : I) :
    ∫ x : Fin M → Bool, (boolCount x : ℝ) ∂bernoulliProdMeasure M p = M * (p : ℝ) := by
  have hfun : (fun x : Fin M → Bool => (boolCount x : ℝ)) =
      fun x => ∑ i : Fin M, if x i then (1 : ℝ) else 0 := by
    ext x; exact boolCount_eq_sum x
  rw [hfun, integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
  have hi : ∀ i : Fin M,
      ∫ x : Fin M → Bool, (if x i then (1 : ℝ) else 0) ∂bernoulliProdMeasure M p = p := by
    intro i
    have hmp : MeasurePreserving (Function.eval i) (bernoulliProdMeasure M p)
        (bernoulliMeasure true false p) :=
      measurePreserving_eval (fun _ : Fin M => bernoulliMeasure true false p) i
    have hcomp : ∫ x : Fin M → Bool, (if Function.eval i x then (1 : ℝ) else 0)
          ∂bernoulliProdMeasure M p =
        ∫ b : Bool, (if b then (1 : ℝ) else 0) ∂bernoulliMeasure true false p := by
      rw [← hmp.map_eq, integral_map Measurable.of_discrete.aemeasurable
        Measurable.of_discrete.aestronglyMeasurable]
    simpa [integral_bernoulliCoord p] using hcomp
  simp [hi]

/-- Exact mean of the Monte Carlo sample mean on `M ≥ 1` i.i.d. `Bernoulli(p)` trials. -/
theorem integral_bernoulliSampleMean {M : ℕ} (hM : 0 < M) (p : I) :
    ∫ x, bernoulliSampleMean M x ∂bernoulliProdMeasure M p = p := by
  have hfun : bernoulliSampleMean M = fun x => (M : ℝ)⁻¹ * (boolCount x : ℝ) := by
    ext x; simp [bernoulliSampleMean, sampleMean, boolCount_eq_sum]
  rw [hfun, integral_const_mul, integral_boolCount]
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  field_simp [hM0]

/-- Exact variance of the Monte Carlo sample mean on `M ≥ 1` i.i.d. `Bernoulli(p)` trials:
`Var[X̄] = p(1 - p) / M = (M · I(p))⁻¹`. -/
theorem variance_bernoulliSampleMean {M : ℕ} (hM : 0 < M) (p : I) :
    variance (bernoulliSampleMean M) (bernoulliProdMeasure M p) = (p : ℝ) * (1 - p) / M := by
  have hfun : bernoulliSampleMean M = fun x => (M : ℝ)⁻¹ * (boolCount x : ℝ) := by
    ext x; simp [bernoulliSampleMean, sampleMean, boolCount_eq_sum]
  rw [hfun, variance_const_mul, variance_boolCount]
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  field_simp [hM0]

/-- **Remark 2.1 (Classical optimality — Cramér–Rao lower bound)** (`rem:mc_opt`,
`main.tex:127-139`): for any unbiased estimator `T` based on `M ≥ 1` i.i.d. `Bernoulli(p)` trials
with `p ∈ (0, 1)`, `Var[T] ≥ (M · I(p))⁻¹ = p(1 - p) / M`. -/
theorem cramer_rao_bernoulli {M : ℕ} (hM : 0 < M) (T : (Fin M → Bool) → ℝ)
    (hUnbiased : ∀ q : I, 0 < (q : ℝ) → (q : ℝ) < 1 →
      ∫ x, T x ∂bernoulliProdMeasure M q = q)
    (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    (M * bernoulliFisherInfo p)⁻¹ ≤ variance T (bernoulliProdMeasure M p) := by
  set a : ℝ := (p : ℝ)
  have hden_pos : 0 < a * (1 - a) := mul_pos hp0 (sub_pos.mpr hp1)
  have hden_ne : a * (1 - a) ≠ 0 := hden_pos.ne'
  set score : (Fin M → Bool) → ℝ := fun x => ((boolCount x : ℝ) - M * a) / (a * (1 - a))
  have hDerivProb : ∀ x : Fin M → Bool,
      HasDerivAt (fun t => bernoulliJointProb M t x) (score x * bernoulliJointProb M a x) a := by
    intro x
    have hfun : (fun t => bernoulliJointProb M t x) =
        fun t => t ^ boolCount x * (1 - t) ^ (M - boolCount x) := by
      ext t; exact bernoulliJointProb_eq_pow M t x
    rw [hfun, bernoulliJointProb_eq_pow]
    exact hasDerivAt_pow_mul_one_sub_pow M (boolCount x) (boolCount_le x) hp0 hp1
  have hSumScore : ∑ x : Fin M → Bool, score x * bernoulliJointProb M a x = 0 := by
    have hD1 : HasDerivAt (fun t => ∑ x : Fin M → Bool, bernoulliJointProb M t x)
        (∑ x : Fin M → Bool, score x * bernoulliJointProb M a x) a :=
      HasDerivAt.fun_sum fun x _ => hDerivProb x
    have hD2 : HasDerivAt (fun t => ∑ x : Fin M → Bool, bernoulliJointProb M t x) 0 a := by
      have : (fun t => ∑ x : Fin M → Bool, bernoulliJointProb M t x) = fun _ => (1 : ℝ) := by
        ext t; exact sum_bernoulliJointProb M t
      rw [this]
      exact hasDerivAt_const a (1 : ℝ)
    exact hD1.unique hD2
  have hDerivExp : ∑ x : Fin M → Bool, T x * (score x * bernoulliJointProb M a x) = 1 := by
    have hD1 : HasDerivAt (fun t => ∑ x : Fin M → Bool, T x * bernoulliJointProb M t x)
        (∑ x : Fin M → Bool, T x * (score x * bernoulliJointProb M a x)) a :=
      HasDerivAt.fun_sum fun x _ => (hDerivProb x).const_mul (T x)
    have hEq : (fun t => ∑ x : Fin M → Bool, T x * bernoulliJointProb M t x) =ᶠ[nhds a]
        (fun t => t) := by
      have hopen : IsOpen (Set.Ioo (0 : ℝ) 1) := isOpen_Ioo
      filter_upwards [hopen.mem_nhds ⟨hp0, hp1⟩] with t ht
      let q : I := ⟨t, ht.1.le, ht.2.le⟩
      have hq := hUnbiased q ht.1 ht.2
      rw [integral_bernoulliProdMeasure] at hq
      simpa [mul_comm] using hq
    have hD2 : HasDerivAt (fun t => ∑ x : Fin M → Bool, T x * bernoulliJointProb M t x) 1 a :=
      (hasDerivAt_id a).congr_of_eventuallyEq hEq
    exact hD1.unique hD2
  have hCov : ∑ x : Fin M → Bool, (T x - a) * score x * bernoulliJointProb M a x = 1 := by
    calc ∑ x : Fin M → Bool, (T x - a) * score x * bernoulliJointProb M a x
        = ∑ x : Fin M → Bool,
            (T x * (score x * bernoulliJointProb M a x) -
              a * (score x * bernoulliJointProb M a x)) := by
          refine Finset.sum_congr rfl fun x _ => by ring
      _ = (∑ x : Fin M → Bool, T x * (score x * bernoulliJointProb M a x)) -
            a * (∑ x : Fin M → Bool, score x * bernoulliJointProb M a x) := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      _ = 1 := by rw [hDerivExp, hSumScore, mul_zero, sub_zero]
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin M → Bool))
    (fun x => Real.sqrt (bernoulliJointProb M a x) * (T x - a))
    (fun x => Real.sqrt (bernoulliJointProb M a x) * score x)
  have hLHS : ∑ x : Fin M → Bool,
      (Real.sqrt (bernoulliJointProb M a x) * (T x - a)) *
        (Real.sqrt (bernoulliJointProb M a x) * score x) = 1 := by
    rw [← hCov]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hnn := bernoulliJointProb_nonneg M hp0.le hp1.le x
    calc Real.sqrt (bernoulliJointProb M a x) * (T x - a) *
            (Real.sqrt (bernoulliJointProb M a x) * score x)
        = (Real.sqrt (bernoulliJointProb M a x) * Real.sqrt (bernoulliJointProb M a x)) *
            ((T x - a) * score x) := by ring
      _ = bernoulliJointProb M a x * ((T x - a) * score x) := by rw [Real.mul_self_sqrt hnn]
      _ = (T x - a) * score x * bernoulliJointProb M a x := by ring
  have hVarT : ∑ x : Fin M → Bool,
      (Real.sqrt (bernoulliJointProb M a x) * (T x - a)) ^ 2 =
      variance T (bernoulliProdMeasure M p) := by
    rw [variance_bernoulliProdMeasure, hUnbiased p hp0 hp1]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hnn := bernoulliJointProb_nonneg M hp0.le hp1.le x
    rw [mul_pow, Real.sq_sqrt hnn]
  have hFisher : ∑ x : Fin M → Bool,
      (Real.sqrt (bernoulliJointProb M a x) * score x) ^ 2 =
      M * bernoulliFisherInfo a := by
    have hvc := variance_boolCount M p
    rw [variance_bernoulliProdMeasure, integral_boolCount] at hvc
    calc ∑ x : Fin M → Bool, (Real.sqrt (bernoulliJointProb M a x) * score x) ^ 2
        = ((a * (1 - a)) ^ 2)⁻¹ *
            ∑ x : Fin M → Bool,
              bernoulliJointProb M a x * ((boolCount x : ℝ) - M * a) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          have hnn := bernoulliJointProb_nonneg M hp0.le hp1.le x
          rw [mul_pow, Real.sq_sqrt hnn]
          simp only [score, div_pow]
          ring
      _ = ((a * (1 - a)) ^ 2)⁻¹ * (M * (a * (1 - a))) := by rw [hvc]
      _ = M * bernoulliFisherInfo a := by
          unfold bernoulliFisherInfo
          field_simp [hden_ne]
  rw [hLHS, hVarT, hFisher, one_pow] at hCS
  have hFpos : 0 < M * bernoulliFisherInfo a := by
    unfold bernoulliFisherInfo
    exact mul_pos (Nat.cast_pos.mpr hM) (inv_pos.mpr hden_pos)
  exact (inv_le_iff_one_le_mul₀ hFpos).mpr (by linarith)

/-- Standard-deviation form of Remark 2.1 (`rem:mc_opt`, `main.tex:136`):
`STD[T] ≥ √(p(1 - p) / M)`. -/
theorem cramer_rao_bernoulli_stdDev {M : ℕ} (hM : 0 < M) (T : (Fin M → Bool) → ℝ)
    (hUnbiased : ∀ q : I, 0 < (q : ℝ) → (q : ℝ) < 1 →
      ∫ x, T x ∂bernoulliProdMeasure M q = q)
    (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    Real.sqrt ((p : ℝ) * (1 - p) / M) ≤ stdDev T (bernoulliProdMeasure M p) := by
  have hcr := cramer_rao_bernoulli hM T hUnbiased p hp0 hp1
  have hinv : ((M : ℝ) * bernoulliFisherInfo p)⁻¹ = (p : ℝ) * (1 - p) / M := by
    unfold bernoulliFisherInfo
    have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
    have hden : (p : ℝ) * (1 - p) ≠ 0 := mul_ne_zero hp0.ne' (sub_pos.mpr hp1).ne'
    field_simp [hM0, hden]
  rw [hinv] at hcr
  exact Real.sqrt_le_sqrt hcr

/-- Exact attainment of the Cramér–Rao lower bound by the Monte Carlo sample mean
(`rem:mc_opt`, `main.tex:137-138`). -/
theorem mc_bernoulli_achieves_cramer_rao {M : ℕ} (hM : 0 < M) (p : I) :
    variance (bernoulliSampleMean M) (bernoulliProdMeasure M p) =
        (M * bernoulliFisherInfo p)⁻¹ ∧
      stdDev (bernoulliSampleMean M) (bernoulliProdMeasure M p) =
        Real.sqrt ((p : ℝ) * (1 - p) / M) := by
  have hvar := variance_bernoulliSampleMean hM p
  have hinv : ((M : ℝ) * bernoulliFisherInfo p)⁻¹ = (p : ℝ) * (1 - p) / M := by
    unfold bernoulliFisherInfo
    have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
    by_cases hden : (p : ℝ) * (1 - p) = 0
    · simp [hden]
    · field_simp [hM0, hden]
  refine ⟨by rw [hvar, hinv], by unfold stdDev; rw [hvar]⟩

end BernoulliCramerRao

end Papers.arxiv_2607_00040
