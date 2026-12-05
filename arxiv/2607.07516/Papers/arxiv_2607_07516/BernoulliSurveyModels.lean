module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eitan Greenshtein, Ya'acov Ritov,
   "Empirical Bayes Estimation of the Mean of a Function of the Latent Variable with
   Applications to the Treatment of Nonresponse", arXiv:2607.07516v1,
   https://arxiv.org/abs/2607.07516v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_07516.CensoredTruncated

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import TauCeti.Probability.Density

/-!
# Bernoulli, Callback, Strata, and Super-Population Empirical Bayes Models

Formalization of the concrete empirical Bayes survey and observational mixture models in
Greenshtein and Ritov (`arXiv:2607.07516`): the Bernoulli mixture model (Example 1 and Section 2.2),
the multi-attempt callback survey model (Example 2), the binomial and Poisson small-area strata
models (Example 3), and the super-population Poisson stratum-size model (Section 5).

## Main declarations

- **Bernoulli mixture model & partial identifiability (Example 1, Section 2.2)**:
  `Papers.«arxiv-2607.07516».bernoulliKernel`,
  `Papers.«arxiv-2607.07516».bernoulliMeasure`,
  `Papers.«arxiv-2607.07516».mixtureDensity_bernoulliKernel_true`,
  `Papers.«arxiv-2607.07516».mixtureDensity_bernoulliKernel_false`,
  `Papers.«arxiv-2607.07516».bernoulli_isSPMLE_iff_latentMean_eq_sampleMean`,
  `Papers.«arxiv-2607.07516».bernoulli_latentMean_id_eq_sampleMean_of_isSPMLE`,
  `Papers.«arxiv-2607.07516».ae_tendsto_bernoulli_sampleMean`,
  `Papers.«arxiv-2607.07516».posteriorMean_bernoulliKernel_id_true`,
  `Papers.«arxiv-2607.07516».bernoulli_sq_nonidentifiable`.
- **Multi-attempt callback survey model (Example 2)**:
  `Papers.«arxiv-2607.07516».callbackSurveyKernel`,
  `Papers.«arxiv-2607.07516».callbackSurveyKernel_nonneg`,
  `Papers.«arxiv-2607.07516».sum_callbackSurveyKernel_eq_one`,
  `Papers.«arxiv-2607.07516».mixtureDensity_callbackSurveyKernel_some`,
  `Papers.«arxiv-2607.07516».mixtureDensity_callbackSurveyKernel_none`.
- **Binomial and Poisson strata models (Example 3)**:
  `Papers.«arxiv-2607.07516».binomialStrataKernel`,
  `Papers.«arxiv-2607.07516».binomialStrataKernel_nonneg`,
  `Papers.«arxiv-2607.07516».sum_binomialStrataKernel_eq_one`,
  `Papers.«arxiv-2607.07516».tsum_binomialStrataKernel_eq_one`,
  `Papers.«arxiv-2607.07516».sum_div_mul_binomialStrataKernel`,
  `Papers.«arxiv-2607.07516».poissonStrataKernel`,
  `Papers.«arxiv-2607.07516».poissonStrataKernel_nonneg`,
  `Papers.«arxiv-2607.07516».tsum_poissonStrataKernel_eq_one`,
  `Papers.«arxiv-2607.07516».sum_div_mul_poissonStrataKernel`.
- **Super-population Poisson covariates (Section 5)**:
  `Papers.«arxiv-2607.07516».superPopStrataKernel`,
  `Papers.«arxiv-2607.07516».superPopMeasure`,
  `Papers.«arxiv-2607.07516».tsum_superPopStrataKernel_eq_one`,
  `Papers.«arxiv-2607.07516».tsum_natCast_mul_superPopStrataKernel`,
  `Papers.«arxiv-2607.07516».integral_natCast_superPopMeasure_bind`,
  `Papers.«arxiv-2607.07516».superPop_weighted_ratio_eq_div_integral`,
  `Papers.«arxiv-2607.07516».superPop_weighted_ratio_eq_div_tsum`.

## Source correspondence

From `ConsistentVerII2.tex`:
- **Section 1, Example 1** (`\label{ex:first}`, lines 117–120): Bernoulli SPMLE characterization
  `bernoulli_isSPMLE_iff_latentMean_eq_sampleMean`, consistency of $\mathbb{E}_{\hat G}[\theta]$,
  and non-identifiability of $\mathbb{E}_G[\theta^2]$ (`bernoulli_sq_nonidentifiable`).
- **Section 2.2** (lines 221–223): posterior expectation ambiguity
  $\mathbb{E}_{\hat G}[\theta \mid Y = 1] = \int \theta^2\, d\hat G(\theta) / \bar Y_n$
  (`posteriorMean_bernoulliKernel_id_true` and `bernoulli_sq_nonidentifiable`).
- **Section 3, Example 2** (`\label{ex:GI}`, lines 273–289): Greenshtein–Itskov callback survey
  kernel (`callbackSurveyKernel`) on $\kappa S + 1$ outcomes (`Option (Fin S × Fin κ)`).
- **Section 3, Example 3** (`\label{ex:GR}`, lines 294–322): Greenshtein–Ritov binomial and
  Poisson small-area strata kernels (`binomialStrataKernel`, `poissonStrataKernel`) and
  positive-response stratum-mean identities.
- **Section 5** (`\label{sec:weighted}`, lines 837–861): super-population Poisson stratum-size
  extension (`superPopStrataKernel`) and size-weighted population ratio identity
  (`superPop_weighted_ratio_eq_div_integral`, `superPop_weighted_ratio_eq_div_tsum`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2607_07516

/-! ### Section 1 & 2.2: Bernoulli mixture model, SPMLE characterization, and ambiguity -/

section BernoulliModel

/-- Bernoulli component probability mass function $f_\theta(y) = \theta^y (1 - \theta)^{1 - y}$
for $\theta \in [0, 1]$ and $y \in \{\mathrm{false}, \mathrm{true}\}$. -/
@[expose] def bernoulliKernel (θ : ℝ) (y : Bool) : ℝ := if y then θ else 1 - θ

/-- Explicit equational unfolding of `bernoulliKernel`. -/
lemma bernoulliKernel_def (θ : ℝ) : bernoulliKernel θ = fun y ↦ if y then θ else 1 - θ := rfl

lemma bernoulliKernel_apply (θ : ℝ) (y : Bool) :
    bernoulliKernel θ y = if y then θ else 1 - θ := rfl

@[simp, grind =] lemma bernoulliKernel_true (θ : ℝ) : bernoulliKernel θ true = θ := rfl

@[simp, grind =] lemma bernoulliKernel_false (θ : ℝ) : bernoulliKernel θ false = 1 - θ := rfl

/-- Pointwise nonnegativity of `bernoulliKernel` for `θ ∈ [0, 1]`. -/
lemma bernoulliKernel_nonneg {θ : ℝ} (h₀ : 0 ≤ θ) (h₁ : θ ≤ 1) (y : Bool) :
    0 ≤ bernoulliKernel θ y := by
  cases y <;> simp <;> linarith

/-- The two outcome probabilities of `bernoulliKernel` sum to `1`. -/
lemma sum_bernoulliKernel_eq_one (θ : ℝ) :
    bernoulliKernel θ true + bernoulliKernel θ false = 1 := by simp

/-- Conditional Bernoulli probability measure on `Bool` for parameter `θ : ℝ`. -/
@[expose] def bernoulliMeasure (θ : ℝ) : Measure Bool :=
  Measure.count.withDensity fun y ↦ ENNReal.ofReal (bernoulliKernel θ y)

/-- Explicit equational unfolding of `bernoulliMeasure`. -/
lemma bernoulliMeasure_def (θ : ℝ) :
    bernoulliMeasure θ = Measure.count.withDensity fun y ↦ ENNReal.ofReal (bernoulliKernel θ y) :=
  rfl

private lemma ae_mem_Icc_of_compl_eq_zero {G : Measure ℝ} (hsupp : G (Set.Icc (0 : ℝ) 1)ᶜ = 0) :
    ∀ᵐ θ ∂G, θ ∈ Set.Icc (0 : ℝ) 1 := ae_iff.mpr hsupp

private lemma integrable_id_of_supported_Icc {G : Measure ℝ} [IsFiniteMeasure G]
    (hsupp : G (Set.Icc (0 : ℝ) 1)ᶜ = 0) : Integrable (fun θ : ℝ ↦ θ) G := by
  refine Integrable.of_bound measurable_id.aestronglyMeasurable 1 ?_
  filter_upwards [ae_mem_Icc_of_compl_eq_zero hsupp] with θ hθ
  rw [Real.norm_eq_abs, abs_of_nonneg hθ.1]; exact hθ.2

private lemma integrable_sq_of_supported_Icc {G : Measure ℝ} [IsFiniteMeasure G]
    (hsupp : G (Set.Icc (0 : ℝ) 1)ᶜ = 0) : Integrable (fun θ : ℝ ↦ θ ^ 2) G := by
  refine Integrable.of_bound (measurable_id.pow_const 2).aestronglyMeasurable 1 ?_
  filter_upwards [ae_mem_Icc_of_compl_eq_zero hsupp] with θ hθ
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg θ)]; nlinarith [hθ.1, hθ.2]

private lemma latentMean_id_mem_Icc {G : Measure ℝ} [IsProbabilityMeasure G]
    (hsupp : G (Set.Icc (0 : ℝ) 1)ᶜ = 0) :
    latentMean (fun θ : ℝ ↦ θ) G ∈ Set.Icc (0 : ℝ) 1 := by
  have hae := ae_mem_Icc_of_compl_eq_zero hsupp
  refine ⟨integral_nonneg_of_ae (hae.mono fun _ h ↦ h.1), ?_⟩
  calc latentMean (fun θ : ℝ ↦ θ) G = ∫ θ, θ ∂G := latentMean_apply _ _
    _ ≤ ∫ _ : ℝ, (1 : ℝ) ∂G :=
        integral_mono_ae (integrable_id_of_supported_Icc hsupp) (integrable_const 1)
          (hae.mono fun _ h ↦ h.2)
    _ = 1 := by simp

/-- Marginal Bernoulli mixture density at `true` equals the latent mean $\mathbb{E}_G[\theta]$. -/
theorem mixtureDensity_bernoulliKernel_true (G : Measure ℝ) :
    mixtureDensity bernoulliKernel G true = latentMean (fun θ ↦ θ) G := rfl

/-- Marginal Bernoulli mixture density at `false` equals $1 - \mathbb{E}_G[\theta]$ for any
probability measure `G` supported on `[0, 1]`. -/
theorem mixtureDensity_bernoulliKernel_false (G : Measure ℝ) [IsProbabilityMeasure G]
    (hsupp : G (Set.Icc (0 : ℝ) 1)ᶜ = 0) :
    mixtureDensity bernoulliKernel G false = 1 - latentMean (fun θ ↦ θ) G := by
  rw [mixtureDensity_apply, latentMean_apply]
  simp only [bernoulliKernel_false]
  rw [integral_sub (integrable_const (1 : ℝ)) (integrable_id_of_supported_Icc hsupp),
    integral_const, probReal_univ, one_smul]

private lemma sampleLik_bernoulliKernel_eq {n : ℕ} (Y : Fin n → Bool) (G : Measure ℝ) :
    sampleLik bernoulliKernel Y G =
      (mixtureDensity bernoulliKernel G true) ^
        (Finset.univ.filter fun i : Fin n ↦ Y i = true).card *
      (mixtureDensity bernoulliKernel G false) ^
        (Finset.univ.filter fun i : Fin n ↦ Y i = false).card := by
  rw [sampleLik_apply, ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i ↦ Y i = true)]
  have hF_set : (Finset.univ.filter fun i : Fin n ↦ ¬ Y i = true) =
      (Finset.univ.filter fun i : Fin n ↦ Y i = false) := by ext i; simp
  rw [hF_set, ← Finset.prod_const, ← Finset.prod_const]
  congr 1 <;> exact Finset.prod_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]

private lemma log_lt_sub_one_of_pos_ne_one {x : ℝ} (hx : 0 < x) (hx1 : x ≠ 1) :
    Real.log x < x - 1 := by
  have hlog_ne : Real.log x ≠ 0 := by
    rw [ne_eq, Real.log_eq_zero]; push Not
    exact ⟨hx.ne', hx1, by linarith⟩
  have hexp := Real.add_one_lt_exp hlog_ne
  rw [Real.exp_log hx] at hexp
  linarith

private lemma bernoulli_bin_lik_le {k₁ k₀ n : ℕ} (hn : 0 < n) (hsum : k₁ + k₀ = n)
    {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    let q : ℝ := (k₁ : ℝ) / (n : ℝ)
    p ^ k₁ * (1 - p) ^ k₀ ≤ q ^ k₁ * (1 - q) ^ k₀ ∧
      (p ^ k₁ * (1 - p) ^ k₀ = q ^ k₁ * (1 - q) ^ k₀ ↔ p = q) := by
  intro q
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsum_r : (k₁ : ℝ) + (k₀ : ℝ) = (n : ℝ) := by exact_mod_cast hsum
  have h1q : 1 - q = (k₀ : ℝ) / (n : ℝ) := by
    dsimp only [q]; rw [one_sub_div hn_pos.ne', ← hsum_r]; ring
  rcases Nat.eq_zero_or_pos k₁ with rfl | hk₁
  · have hk₀ : k₀ = n := by omega
    subst hk₀
    have hq0 : q = 0 := by simp [q]
    simp only [hq0, pow_zero, one_mul, sub_zero, one_pow]
    refine ⟨pow_le_one₀ (by linarith) (by linarith), ?_⟩
    rw [pow_eq_one_iff_of_nonneg (by linarith) hn.ne']
    constructor <;> intro h <;> linarith
  · rcases Nat.eq_zero_or_pos k₀ with rfl | hk₀
    · have hk₁n : k₁ = n := by omega
      subst hk₁n
      have hq1 : q = 1 := div_self hn_pos.ne'
      simp only [hq1, pow_zero, mul_one, one_pow]
      exact ⟨pow_le_one₀ hp₀ hp₁, pow_eq_one_iff_of_nonneg hp₀ hn.ne'⟩
    · have hq_pos : 0 < q := div_pos (Nat.cast_pos.mpr hk₁) hn_pos
      have h1q_pos : 0 < 1 - q := by rw [h1q]; exact div_pos (Nat.cast_pos.mpr hk₀) hn_pos
      have hrhs_pos : 0 < q ^ k₁ * (1 - q) ^ k₀ :=
        mul_pos (pow_pos hq_pos k₁) (pow_pos h1q_pos k₀)
      have hstrict : p ≠ q → p ^ k₁ * (1 - p) ^ k₀ < q ^ k₁ * (1 - q) ^ k₀ := by
        intro hpq
        rcases eq_or_lt_of_le hp₀ with rfl | hp_pos
        · rw [zero_pow hk₁.ne', zero_mul]; exact hrhs_pos
        · rcases eq_or_lt_of_le hp₁ with rfl | hp_lt1
          · rw [sub_self, zero_pow hk₀.ne', mul_zero]; exact hrhs_pos
          · have h1p_pos : 0 < 1 - p := sub_pos.mpr hp_lt1
            have hlhs_pos : 0 < p ^ k₁ * (1 - p) ^ k₀ :=
              mul_pos (pow_pos hp_pos k₁) (pow_pos h1p_pos k₀)
            rw [← Real.log_lt_log_iff hlhs_pos hrhs_pos,
              Real.log_mul (pow_pos hp_pos k₁).ne' (pow_pos h1p_pos k₀).ne',
              Real.log_mul (pow_pos hq_pos k₁).ne' (pow_pos h1q_pos k₀).ne',
              Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]
            have hlog1 := log_lt_sub_one_of_pos_ne_one (div_pos hp_pos hq_pos)
              (by rwa [ne_eq, div_eq_one_iff_eq hq_pos.ne'])
            have hlog2 := log_lt_sub_one_of_pos_ne_one (div_pos h1p_pos h1q_pos)
              (by rw [ne_eq, div_eq_one_iff_eq h1q_pos.ne']; intro h; exact hpq (by linarith))
            have hmul1 :
                (k₁ : ℝ) * (Real.log p - Real.log q) < (n : ℝ) * p - (k₁ : ℝ) := by
              rw [← Real.log_div hp_pos.ne' hq_pos.ne']
              calc (k₁ : ℝ) * Real.log (p / q) < (k₁ : ℝ) * (p / q - 1) :=
                    mul_lt_mul_of_pos_left hlog1 (Nat.cast_pos.mpr hk₁)
                _ = (n : ℝ) * p - (k₁ : ℝ) := by dsimp only [q]; field_simp [hn_pos.ne']
            have hmul2 :
                (k₀ : ℝ) * (Real.log (1 - p) - Real.log (1 - q)) <
                  (n : ℝ) * (1 - p) - (k₀ : ℝ) := by
              rw [← Real.log_div h1p_pos.ne' h1q_pos.ne']
              calc (k₀ : ℝ) * Real.log ((1 - p) / (1 - q)) <
                    (k₀ : ℝ) * ((1 - p) / (1 - q) - 1) :=
                    mul_lt_mul_of_pos_left hlog2 (Nat.cast_pos.mpr hk₀)
                _ = (n : ℝ) * (1 - p) - (k₀ : ℝ) := by rw [h1q]; field_simp [hn_pos.ne']
            linarith
      by_cases hpq : p = q
      · subst hpq; exact ⟨le_rfl, by simp⟩
      · exact ⟨(hstrict hpq).le,
          ⟨fun h ↦ False.elim ((hstrict hpq).ne h), fun h ↦ False.elim (hpq h)⟩⟩

private lemma dirac_compl_Icc_eq_zero {m : ℝ} (hm₀ : 0 ≤ m) (hm₁ : m ≤ 1) :
    (Measure.dirac m) (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
  simp [Measure.dirac_apply', hm₀, hm₁]

/-- **Example 1 (`\label{ex:first}`) SPMLE characterization**: for $n \ge 1$ Bernoulli observations
$Y_1, \dots, Y_n$, a probability measure $\hat G$ supported on $[0, 1]$ is a semiparametric maximum
likelihood estimator if and only if $\mathbb{E}_{\hat G}[\theta] = \bar Y_n$. -/
theorem bernoulli_isSPMLE_iff_latentMean_eq_sampleMean {n : ℕ} (hn : 0 < n) (Y : Fin n → Bool)
    (Ghat : Measure ℝ) [IsProbabilityMeasure Ghat] (hGhat : Ghat (Set.Icc (0 : ℝ) 1)ᶜ = 0) :
    IsSPMLE {G : Measure ℝ | IsProbabilityMeasure G ∧ G (Set.Icc (0 : ℝ) 1)ᶜ = 0}
      bernoulliKernel Y Ghat ↔
      latentMean (fun θ ↦ θ) Ghat = (n : ℝ)⁻¹ * ∑ i : Fin n, if Y i then 1 else 0 := by
  let k₁ : ℕ := (Finset.univ.filter fun i : Fin n ↦ Y i = true).card
  let k₀ : ℕ := (Finset.univ.filter fun i : Fin n ↦ Y i = false).card
  have hsum_k : k₁ + k₀ = n := by
    have h1 : (k₁ : ℕ) = ∑ i : Fin n, if Y i = true then 1 else 0 := by simp [k₁, Finset.sum_boole]
    have h0 : (k₀ : ℕ) = ∑ i : Fin n, if Y i = false then 1 else 0 := by simp [k₀, Finset.sum_boole]
    rw [h1, h0, ← Finset.sum_add_distrib]
    have hterm : ∀ i : Fin n,
        (if Y i = true then 1 else 0) + (if Y i = false then 1 else 0) = 1 := fun i ↦ by
      cases Y i <;> simp
    simp [hterm]
  have hmean_eq : ((n : ℝ)⁻¹ * ∑ i : Fin n, if Y i then (1 : ℝ) else 0) = (k₁ : ℝ) / (n : ℝ) := by
    have hsum_ite : (∑ i : Fin n, if Y i then (1 : ℝ) else 0) = (k₁ : ℝ) := by
      simp [k₁, Finset.sum_boole]
    rw [hsum_ite, div_eq_inv_mul, mul_comm]
  have hlik_eq : ∀ (G : Measure ℝ) [IsProbabilityMeasure G],
      G (Set.Icc (0 : ℝ) 1)ᶜ = 0 →
      sampleLik bernoulliKernel Y G =
        (latentMean (fun θ ↦ θ) G) ^ k₁ * (1 - latentMean (fun θ ↦ θ) G) ^ k₀ := fun G _ hs ↦ by
    rw [sampleLik_bernoulliKernel_eq, mixtureDensity_bernoulliKernel_true,
      mixtureDensity_bernoulliKernel_false G hs]
  have hq_mem : (k₁ : ℝ) / (n : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (Nat.cast_nonneg k₁) (Nat.cast_nonneg n),
      (div_le_one (Nat.cast_pos.mpr hn)).mpr (Nat.cast_le.mpr (by omega))⟩
  rw [hmean_eq, isSPMLE_iff]
  constructor
  · rintro ⟨_, _, hmax⟩
    have hdirac_supp := dirac_compl_Icc_eq_zero hq_mem.1 hq_mem.2
    have hle := hmax (Measure.dirac ((k₁ : ℝ) / (n : ℝ))) ⟨inferInstance, hdirac_supp⟩ fun i ↦ by
      rw [mixtureDensity_dirac]; exact bernoulliKernel_nonneg hq_mem.1 hq_mem.2 (Y i)
    rw [hlik_eq _ hGhat, hlik_eq _ hdirac_supp, latentMean_dirac] at hle
    have hp_mem := latentMean_id_mem_Icc hGhat
    have hbin := bernoulli_bin_lik_le hn hsum_k hp_mem.1 hp_mem.2
    exact hbin.2.mp (le_antisymm hbin.1 hle)
  · intro hmean
    have hp_mem := latentMean_id_mem_Icc hGhat
    refine ⟨⟨inferInstance, hGhat⟩, fun i ↦ ?_, fun G ⟨hG_prob, hG_supp⟩ _ ↦ ?_⟩
    · cases Y i with
      | true => rw [mixtureDensity_bernoulliKernel_true]; exact hp_mem.1
      | false => rw [mixtureDensity_bernoulliKernel_false Ghat hGhat]; linarith [hp_mem.2]
    · have : IsProbabilityMeasure G := hG_prob
      have hGp_mem := latentMean_id_mem_Icc hG_supp
      rw [hlik_eq G hG_supp, hlik_eq Ghat hGhat, hmean]
      exact (bernoulli_bin_lik_le hn hsum_k hGp_mem.1 hGp_mem.2).1

/-- Corollary of `bernoulli_isSPMLE_iff_latentMean_eq_sampleMean`: any Bernoulli SPMLE `Ghat`
satisfies $\mathbb{E}_{\hat G}[\theta] = \bar Y_n$. -/
theorem bernoulli_latentMean_id_eq_sampleMean_of_isSPMLE {n : ℕ} (hn : 0 < n) (Y : Fin n → Bool)
    (Ghat : Measure ℝ) [IsProbabilityMeasure Ghat] (hGhat : Ghat (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    (hspmle : IsSPMLE {G : Measure ℝ | IsProbabilityMeasure G ∧ G (Set.Icc (0 : ℝ) 1)ᶜ = 0}
      bernoulliKernel Y Ghat) :
    latentMean (fun θ ↦ θ) Ghat = (n : ℝ)⁻¹ * ∑ i : Fin n, if Y i then 1 else 0 :=
  (bernoulli_isSPMLE_iff_latentMean_eq_sampleMean hn Y Ghat hGhat).mp hspmle

/-- Strong law of large numbers for i.i.d. Bernoulli mixture observations `Y : ℕ → Ω → Bool`
drawn from `G.bind bernoulliMeasure`: the empirical mean $\bar Y_n$ converges almost surely to
$\mathbb{E}_G[\theta]$. -/
theorem ae_tendsto_bernoulli_sampleMean {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {G : Measure ℝ} [IsProbabilityMeasure G] (hsupp : G (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    {Y : ℕ → Ω → Bool} (hY_ind : iIndepFun Y P)
    (hY_law : ∀ i, HasLaw (Y i) (G.bind bernoulliMeasure) P) :
    ∀ᵐ ω ∂P, Tendsto
      (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, if Y i ω then (1 : ℝ) else 0)
      atTop (𝓝 (latentMean (fun θ ↦ θ) G)) := by
  have hK_meas : Measurable bernoulliMeasure := by
    refine Measure.measurable_of_measurable_coe _ fun s _ ↦ ?_
    simp only [bernoulliMeasure_def, withDensity_apply _ MeasurableSet.of_discrete]
    have hsum : (fun θ : ℝ ↦ ∫⁻ y in s, ENNReal.ofReal (bernoulliKernel θ y) ∂Measure.count) =
        fun θ : ℝ ↦
          s.indicator (fun y ↦ ENNReal.ofReal (bernoulliKernel θ y)) true +
          s.indicator (fun y ↦ ENNReal.ofReal (bernoulliKernel θ y)) false := by
      ext θ
      rw [← lintegral_indicator MeasurableSet.of_discrete, lintegral_fintype, Fintype.sum_bool]
      simp
    rw [hsum]
    by_cases ht : true ∈ s <;> by_cases hf : false ∈ s
    · simp only [ht, hf, Set.indicator_of_mem, bernoulliKernel_true, bernoulliKernel_false]
      fun_prop
    · simp only [ht, hf, Set.indicator_of_mem, Set.indicator_of_notMem, not_false_eq_true,
        bernoulliKernel_true, add_zero]
      fun_prop
    · simp only [ht, hf, Set.indicator_of_mem, Set.indicator_of_notMem, not_false_eq_true,
        bernoulliKernel_false, zero_add]
      fun_prop
    · simp only [ht, hf, Set.indicator_of_notMem, not_false_eq_true, add_zero]
      exact measurable_const
  have hη : ∀ᵐ θ ∂G, θ = ∫ y : Bool, (if y then (1 : ℝ) else 0) ∂(bernoulliMeasure θ) := by
    filter_upwards [ae_mem_Icc_of_compl_eq_zero hsupp] with θ hθ
    rw [bernoulliMeasure_def, TauCeti.Probability.integral_withDensity_ofReal
      Measurable.of_discrete.aemeasurable
      (ae_of_all _ fun y ↦ bernoulliKernel_nonneg hθ.1 hθ.2 y),
      integral_fintype Integrable.of_finite, Fintype.sum_bool]
    simp [bernoulliKernel, Measure.real]
  have hprob_bind : IsProbabilityMeasure (G.bind bernoulliMeasure) := by
    refine ⟨?_⟩
    rw [Measure.bind_apply MeasurableSet.univ hK_meas.aemeasurable]
    have hae_one : (fun θ ↦ bernoulliMeasure θ Set.univ) =ᵐ[G] fun _ ↦ (1 : ℝ≥0∞) := by
      filter_upwards [ae_mem_Icc_of_compl_eq_zero hsupp] with θ hθ
      rw [bernoulliMeasure_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
        lintegral_fintype, Fintype.sum_bool]
      simp only [bernoulliKernel_true, bernoulliKernel_false, Measure.count_singleton, mul_one]
      rw [← ENNReal.ofReal_add hθ.1 (sub_nonneg.mpr hθ.2), add_sub_cancel, ENNReal.ofReal_one]
    rw [lintegral_congr_ae hae_one, lintegral_const, measure_univ, one_mul]
  have hh_int : Integrable (fun y : Bool ↦ if y then (1 : ℝ) else 0) (G.bind bernoulliMeasure) :=
    Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable 1
      (ae_of_all _ fun y ↦ by cases y <;> simp)
  exact ae_tendsto_sampleMean_real_latentMean hK_meas.aemeasurable hη hh_int hY_ind hY_law

/-- **Section 2.2 posterior expectation formula**: in the Bernoulli mixture model, the posterior
mean of $\theta$ given $Y = \mathrm{true}$ under $\hat G$ is
$\mathbb{E}_{\hat G}[\theta \mid Y = \mathrm{true}] = \int \theta^2\, d\hat G(\theta) /
\mathbb{E}_{\hat G}[\theta]$. -/
theorem posteriorMean_bernoulliKernel_id_true (Ghat : Measure ℝ) :
    posteriorMean bernoulliKernel (fun θ ↦ θ) Ghat true =
      (∫ θ, θ ^ 2 ∂Ghat) / latentMean (fun θ ↦ θ) Ghat := by
  rw [posteriorMean_apply, mixtureDensity_bernoulliKernel_true]
  congr 1
  exact integral_congr_ae (ae_of_all _ fun θ ↦ by simp [sq])

/-- **Example 1 (`\label{ex:first}`) & Section 2.2 non-identifiability**: whenever the sample
mean $m = \bar Y_n$ satisfies $0 < m < 1$, both $\delta_m$ and $(1 - m)\delta_0 + m\delta_1$ are
Bernoulli SPMLEs with identical mixture densities, yet their second-moment estimates
$\mathbb{E}_{\hat G}[\theta^2]$ ($m^2$ vs $m$) and posterior expectations
$\mathbb{E}_{\hat G}[\theta \mid Y = \mathrm{true}]$ ($m$ vs $1$) disagree. -/
theorem bernoulli_sq_nonidentifiable {n : ℕ} (hn : 0 < n) (Y : Fin n → Bool)
    (hm₀ : 0 < (n : ℝ)⁻¹ * ∑ i : Fin n, if Y i then (1 : ℝ) else 0)
    (hm₁ : ((n : ℝ)⁻¹ * ∑ i : Fin n, if Y i then (1 : ℝ) else 0) < 1) :
    let m : ℝ := (n : ℝ)⁻¹ * ∑ i : Fin n, if Y i then 1 else 0
    let G₁ : Measure ℝ := Measure.dirac m
    let G₂ : Measure ℝ :=
      ENNReal.ofReal (1 - m) • Measure.dirac 0 + ENNReal.ofReal m • Measure.dirac 1
    let 𝒢 : Set (Measure ℝ) := {G : Measure ℝ | IsProbabilityMeasure G ∧ G (Set.Icc 0 1)ᶜ = 0}
    IsSPMLE 𝒢 bernoulliKernel Y G₁ ∧
      IsSPMLE 𝒢 bernoulliKernel Y G₂ ∧
      (∀ y : Bool, mixtureDensity bernoulliKernel G₁ y = mixtureDensity bernoulliKernel G₂ y) ∧
      latentMean (fun θ ↦ θ ^ 2) G₁ = m ^ 2 ∧
      latentMean (fun θ ↦ θ ^ 2) G₂ = m ∧
      latentMean (fun θ ↦ θ ^ 2) G₁ ≠ latentMean (fun θ ↦ θ ^ 2) G₂ ∧
      posteriorMean bernoulliKernel (fun θ ↦ θ) G₁ true = m ∧
      posteriorMean bernoulliKernel (fun θ ↦ θ) G₂ true = 1 ∧
      posteriorMean bernoulliKernel (fun θ ↦ θ) G₁ true ≠
        posteriorMean bernoulliKernel (fun θ ↦ θ) G₂ true := by
  intro m G₁ G₂ 𝒢
  have hG₁_supp : G₁ (Set.Icc (0 : ℝ) 1)ᶜ = 0 := dirac_compl_Icc_eq_zero hm₀.le hm₁.le
  have hG₂_prob : IsProbabilityMeasure G₂ := by
    refine ⟨?_⟩
    simp only [G₂, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr hm₁.le) hm₀.le, sub_add_cancel, ENNReal.ofReal_one]
  have hG₂_supp : G₂ (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
    simp [G₂, dirac_compl_Icc_eq_zero (le_refl (0 : ℝ)) zero_le_one,
      dirac_compl_Icc_eq_zero zero_le_one (le_refl (1 : ℝ))]
  have hmean₁ : latentMean (fun θ ↦ θ) G₁ = m := latentMean_dirac (fun θ ↦ θ) m
  have hmean₂ : latentMean (fun θ ↦ θ) G₂ = m := by
    have hint0 :=
      integrable_id_of_supported_Icc (dirac_compl_Icc_eq_zero (le_refl (0 : ℝ)) zero_le_one)
    have hint1 :=
      integrable_id_of_supported_Icc (dirac_compl_Icc_eq_zero zero_le_one (le_refl (1 : ℝ)))
    dsimp only [G₂]
    rw [latentMean_add (hint0.smul_measure ENNReal.ofReal_ne_top)
      (hint1.smul_measure ENNReal.ofReal_ne_top),
      latentMean_ofReal_smul _ (sub_nonneg.mpr hm₁.le), latentMean_ofReal_smul _ hm₀.le,
      latentMean_dirac, latentMean_dirac]; ring
  have hspmle₁ := (bernoulli_isSPMLE_iff_latentMean_eq_sampleMean hn Y G₁ hG₁_supp).mpr hmean₁
  have hspmle₂ := (bernoulli_isSPMLE_iff_latentMean_eq_sampleMean hn Y G₂ hG₂_supp).mpr hmean₂
  have hdens : ∀ y : Bool,
      mixtureDensity bernoulliKernel G₁ y = mixtureDensity bernoulliKernel G₂ y := fun y ↦ by
    cases y with
    | true => rw [mixtureDensity_bernoulliKernel_true, mixtureDensity_bernoulliKernel_true,
        hmean₁, hmean₂]
    | false => rw [mixtureDensity_bernoulliKernel_false G₁ hG₁_supp,
        mixtureDensity_bernoulliKernel_false G₂ hG₂_supp, hmean₁, hmean₂]
  have hsq₁ : latentMean (fun θ ↦ θ ^ 2) G₁ = m ^ 2 := latentMean_dirac (fun θ ↦ θ ^ 2) m
  have hsq₂ : latentMean (fun θ ↦ θ ^ 2) G₂ = m := by
    have hint0 :=
      integrable_sq_of_supported_Icc (dirac_compl_Icc_eq_zero (le_refl (0 : ℝ)) zero_le_one)
    have hint1 :=
      integrable_sq_of_supported_Icc (dirac_compl_Icc_eq_zero zero_le_one (le_refl (1 : ℝ)))
    dsimp only [G₂]
    rw [latentMean_add (hint0.smul_measure ENNReal.ofReal_ne_top)
      (hint1.smul_measure ENNReal.ofReal_ne_top),
      latentMean_ofReal_smul _ (sub_nonneg.mpr hm₁.le), latentMean_ofReal_smul _ hm₀.le,
      latentMean_dirac, latentMean_dirac]; ring
  have hpost₁ : posteriorMean bernoulliKernel (fun θ ↦ θ) G₁ true = m := by
    rw [posteriorMean_bernoulliKernel_id_true, ← latentMean_apply, hsq₁, hmean₁, sq,
      mul_div_cancel_right₀ m hm₀.ne']
  have hpost₂ : posteriorMean bernoulliKernel (fun θ ↦ θ) G₂ true = 1 := by
    rw [posteriorMean_bernoulliKernel_id_true, ← latentMean_apply, hsq₂, hmean₂, div_self hm₀.ne']
  exact ⟨hspmle₁, hspmle₂, hdens, hsq₁, hsq₂, by rw [hsq₁, hsq₂]; nlinarith,
    hpost₁, hpost₂, by rw [hpost₁, hpost₂]; exact hm₁.ne⟩

end BernoulliModel

/-! ### Section 3, Example 2: Multi-attempt callback survey model -/

section CallbackSurvey

/-- Component probability mass function for the Greenshtein–Itskov callback survey model
(Example 2, `\label{ex:GI}`): up to `κ` contact attempts with geometric response parameter
`θ.1 = π` and categorical response probabilities `θ.2 = (p_1, …, p_S)` on `Option (Fin S × Fin κ)`.
-/
@[expose] def callbackSurveyKernel (κ S : ℕ) (θ : ℝ × (Fin S → ℝ)) : Option (Fin S × Fin κ) → ℝ
  | some (s, k) => θ.2 s * θ.1 * (1 - θ.1) ^ (k : ℕ)
  | none => (1 - θ.1) ^ κ

/-- Explicit equational unfolding of `callbackSurveyKernel`. -/
lemma callbackSurveyKernel_def (κ S : ℕ) (θ : ℝ × (Fin S → ℝ)) :
    callbackSurveyKernel κ S θ = fun y ↦ match y with
      | some (s, k) => θ.2 s * θ.1 * (1 - θ.1) ^ (k : ℕ)
      | none => (1 - θ.1) ^ κ := rfl

@[simp, grind =]
lemma callbackSurveyKernel_some (κ S : ℕ) (θ : ℝ × (Fin S → ℝ)) (s : Fin S) (k : Fin κ) :
    callbackSurveyKernel κ S θ (some (s, k)) = θ.2 s * θ.1 * (1 - θ.1) ^ (k : ℕ) := rfl

@[simp, grind =]
lemma callbackSurveyKernel_none (κ S : ℕ) (θ : ℝ × (Fin S → ℝ)) :
    callbackSurveyKernel κ S θ none = (1 - θ.1) ^ κ := rfl

/-- Pointwise nonnegativity of `callbackSurveyKernel` when `π ∈ [0, 1]` and `p s ≥ 0`. -/
lemma callbackSurveyKernel_nonneg (κ S : ℕ) {θ : ℝ × (Fin S → ℝ)}
    (hπ₀ : 0 ≤ θ.1) (hπ₁ : θ.1 ≤ 1) (hp : ∀ s, 0 ≤ θ.2 s) (y : Option (Fin S × Fin κ)) :
    0 ≤ callbackSurveyKernel κ S θ y := by
  rcases y with _ | ⟨s, k⟩
  · exact pow_nonneg (by linarith) κ
  · exact mul_nonneg (mul_nonneg (hp s) hπ₀) (pow_nonneg (by linarith) (k : ℕ))

/-- Total probability mass of `callbackSurveyKernel` over all $\kappa S + 1$ outcomes equals `1`
whenever $\sum_{s=1}^S p_s = 1$. -/
theorem sum_callbackSurveyKernel_eq_one (κ S : ℕ) {θ : ℝ × (Fin S → ℝ)}
    (hp_sum : ∑ s : Fin S, θ.2 s = 1) :
    (∑ y : Option (Fin S × Fin κ), callbackSurveyKernel κ S θ y) = 1 := by
  rw [Fintype.sum_option, callbackSurveyKernel_none, Fintype.sum_prod_type]
  simp only [callbackSurveyKernel_some]
  have hinner : ∀ s : Fin S,
      (∑ k : Fin κ, θ.2 s * θ.1 * (1 - θ.1) ^ (k : ℕ)) =
        θ.2 s * (1 - (1 - θ.1) ^ κ) := fun s ↦ by
    have hgeom := geom_sum_mul_neg (1 - θ.1) κ
    have hsub : 1 - (1 - θ.1) = θ.1 := by ring
    rw [hsub, ← Fin.sum_univ_eq_sum_range] at hgeom
    have hfac : (∑ k : Fin κ, θ.2 s * θ.1 * (1 - θ.1) ^ (k : ℕ)) =
        θ.2 s * ((∑ k : Fin κ, (1 - θ.1) ^ (k : ℕ)) * θ.1) := by
      rw [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hfac, hgeom]
  simp only [hinner, ← Finset.sum_mul, hp_sum, one_mul]
  ring

/-- Marginal callback survey mixture density at an observed response `some (s, k)`. -/
theorem mixtureDensity_callbackSurveyKernel_some (κ S : ℕ) (G : Measure (ℝ × (Fin S → ℝ)))
    (s : Fin S) (k : Fin κ) :
    mixtureDensity (callbackSurveyKernel κ S) G (some (s, k)) =
      ∫ θ, θ.2 s * θ.1 * (1 - θ.1) ^ (k : ℕ) ∂G := rfl

/-- Marginal callback survey mixture density at nonresponse `none`. -/
theorem mixtureDensity_callbackSurveyKernel_none (κ S : ℕ) (G : Measure (ℝ × (Fin S → ℝ))) :
    mixtureDensity (callbackSurveyKernel κ S) G none = ∫ θ, (1 - θ.1) ^ κ ∂G := rfl

end CallbackSurvey

/-! ### Section 3, Example 3: Binomial and Poisson small-area strata models -/

section StrataModels

private lemma sum_choose_mul_pow_mul_sub_pow (k : ℕ) (p : ℝ) :
    (∑ x ∈ Finset.range (k + 1), (Nat.choose k x : ℝ) * p ^ x * (1 - p) ^ (k - x)) = 1 := by
  calc (∑ x ∈ Finset.range (k + 1), (Nat.choose k x : ℝ) * p ^ x * (1 - p) ^ (k - x)) =
        ∑ x ∈ Finset.range (k + 1), p ^ x * (1 - p) ^ (k - x) * (Nat.choose k x : ℝ) :=
          Finset.sum_congr rfl fun x _ ↦ by ring
    _ = (p + (1 - p)) ^ k := (add_pow p (1 - p) k).symm
    _ = 1 := by simp

private lemma succ_mul_choose_eq : ∀ m j : ℕ,
    (m + 1) * Nat.choose m j = Nat.choose (m + 1) (j + 1) * (j + 1)
  | 0, 0 => rfl
  | 0, j + 1 => by simp [Nat.choose_eq_zero_of_lt]
  | m + 1, 0 => by simp
  | m + 1, j + 1 => by
      calc (m + 1 + 1) * Nat.choose (m + 1) (j + 1)
          = (m + 1) * Nat.choose (m + 1) (j + 1) + Nat.choose (m + 1) (j + 1) := by ring
        _ = (m + 1) * (Nat.choose m j + Nat.choose m (j + 1)) +
              Nat.choose (m + 1) (j + 1) := by rw [Nat.choose_succ_succ m j]
        _ = (m + 1) * Nat.choose m j + (m + 1) * Nat.choose m (j + 1) +
              Nat.choose (m + 1) (j + 1) := by ring
        _ = Nat.choose (m + 1) (j + 1) * (j + 1) + Nat.choose (m + 1) (j + 2) * (j + 2) +
              Nat.choose (m + 1) (j + 1) := by
            rw [succ_mul_choose_eq m j, succ_mul_choose_eq m (j + 1)]
        _ = (Nat.choose (m + 1) (j + 1) + Nat.choose (m + 1) (j + 2)) * (j + 2) := by ring
        _ = Nat.choose (m + 1 + 1) (j + 1 + 1) * (j + 1 + 1) := by
            rw [Nat.choose_succ_succ (m + 1) (j + 1)]

private lemma sum_natCast_mul_choose_mul_pow (k : ℕ) (p : ℝ) :
    (∑ x ∈ Finset.range (k + 1),
      (x : ℝ) * (Nat.choose k x : ℝ) * p ^ x * (1 - p) ^ (k - x)) = (k : ℝ) * p := by
  cases k with
  | zero => simp
  | succ m =>
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, add_zero]
      have hterm : ∀ j ∈ Finset.range (m + 1),
          ((j + 1 : ℕ) : ℝ) * (Nat.choose (m + 1) (j + 1) : ℝ) *
            p ^ (j + 1) * (1 - p) ^ ((m + 1) - (j + 1)) =
            ((m + 1 : ℕ) : ℝ) * p * ((Nat.choose m j : ℝ) * p ^ j * (1 - p) ^ (m - j)) := by
        intro j _
        have hch_r : ((m + 1 : ℕ) : ℝ) * (Nat.choose m j : ℝ) =
            ((j + 1 : ℕ) : ℝ) * (Nat.choose (m + 1) (j + 1) : ℝ) := by
          exact_mod_cast (succ_mul_choose_eq m j).trans (Nat.mul_comm _ _)
        rw [Nat.succ_sub_succ, pow_succ', ← hch_r]; ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_choose_mul_pow_mul_sub_pow, mul_one]

/-- Component probability mass function for the binomial small-area strata model
(Example 3, `\label{ex:GR}`): for $\theta = (\pi, p)$ and $y = (x, k)$ with $x \le k \le \kappa$,
$f_\theta(x, k) = \binom{\kappa}{k}\pi^k(1-\pi)^{\kappa-k}\binom{k}{x}p^x(1-p)^{k-x}$. -/
@[expose] def binomialStrataKernel (κ : ℕ) (θ : ℝ × ℝ) (y : ℕ × ℕ) : ℝ :=
  if y.1 ≤ y.2 ∧ y.2 ≤ κ then
    (Nat.choose κ y.2 : ℝ) * θ.1 ^ y.2 * (1 - θ.1) ^ (κ - y.2) *
      ((Nat.choose y.2 y.1 : ℝ) * θ.2 ^ y.1 * (1 - θ.2) ^ (y.2 - y.1))
  else 0

/-- Explicit equational unfolding of `binomialStrataKernel`. -/
lemma binomialStrataKernel_def (κ : ℕ) (θ : ℝ × ℝ) :
    binomialStrataKernel κ θ = fun y ↦ if y.1 ≤ y.2 ∧ y.2 ≤ κ then
      (Nat.choose κ y.2 : ℝ) * θ.1 ^ y.2 * (1 - θ.1) ^ (κ - y.2) *
        ((Nat.choose y.2 y.1 : ℝ) * θ.2 ^ y.1 * (1 - θ.2) ^ (y.2 - y.1))
    else 0 := rfl

lemma binomialStrataKernel_apply (κ : ℕ) (θ : ℝ × ℝ) (y : ℕ × ℕ) :
    binomialStrataKernel κ θ y = if y.1 ≤ y.2 ∧ y.2 ≤ κ then
      (Nat.choose κ y.2 : ℝ) * θ.1 ^ y.2 * (1 - θ.1) ^ (κ - y.2) *
        ((Nat.choose y.2 y.1 : ℝ) * θ.2 ^ y.1 * (1 - θ.2) ^ (y.2 - y.1))
    else 0 := rfl

@[simp]
lemma binomialStrataKernel_of_le {κ : ℕ} {θ : ℝ × ℝ} {x k : ℕ} (hxk : x ≤ k) (hkκ : k ≤ κ) :
    binomialStrataKernel κ θ (x, k) =
      (Nat.choose κ k : ℝ) * θ.1 ^ k * (1 - θ.1) ^ (κ - k) *
        ((Nat.choose k x : ℝ) * θ.2 ^ x * (1 - θ.2) ^ (k - x)) :=
  ite_eq_left_iff.mpr fun h ↦ False.elim (h ⟨hxk, hkκ⟩)

@[simp]
lemma binomialStrataKernel_of_not_le {κ : ℕ} {θ : ℝ × ℝ} {x k : ℕ} (h : ¬ (x ≤ k ∧ k ≤ κ)) :
    binomialStrataKernel κ θ (x, k) = 0 :=
  ite_eq_right_iff.mpr fun h' ↦ False.elim (h h')

/-- Pointwise nonnegativity of `binomialStrataKernel` on `[0, 1] × [0, 1]`. -/
lemma binomialStrataKernel_nonneg (κ : ℕ) {θ : ℝ × ℝ}
    (hπ₀ : 0 ≤ θ.1) (hπ₁ : θ.1 ≤ 1) (hp₀ : 0 ≤ θ.2) (hp₁ : θ.2 ≤ 1) (y : ℕ × ℕ) :
    0 ≤ binomialStrataKernel κ θ y := by
  rcases y with ⟨x, k⟩
  by_cases h : x ≤ k ∧ k ≤ κ
  · rw [binomialStrataKernel_of_le h.1 h.2]
    exact mul_nonneg
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hπ₀ k))
        (pow_nonneg (by linarith) (κ - k)))
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp₀ x))
        (pow_nonneg (by linarith) (k - x)))
  · rw [binomialStrataKernel_of_not_le h]

/-- Total probability mass of `binomialStrataKernel` over the triangular support
$\{(x, k) : 0 \le k \le \kappa,\; 0 \le x \le k\}$ equals `1`. -/
theorem sum_binomialStrataKernel_eq_one (κ : ℕ) (θ : ℝ × ℝ) :
    (∑ u ∈ (Finset.range (κ + 1)).sigma (fun k ↦ Finset.range (k + 1)),
      binomialStrataKernel κ θ (u.2, u.1)) = 1 := by
  rw [Finset.sum_sigma]
  have hinner : ∀ k ∈ Finset.range (κ + 1),
      (∑ x ∈ Finset.range (k + 1), binomialStrataKernel κ θ (x, k)) =
        (Nat.choose κ k : ℝ) * θ.1 ^ k * (1 - θ.1) ^ (κ - k) := fun k hk ↦ by
    have hkκ : k ≤ κ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hcongr : ∀ x ∈ Finset.range (k + 1),
        binomialStrataKernel κ θ (x, k) =
          ((Nat.choose κ k : ℝ) * θ.1 ^ k * (1 - θ.1) ^ (κ - k)) *
            ((Nat.choose k x : ℝ) * θ.2 ^ x * (1 - θ.2) ^ (k - x)) := fun x hx ↦
      binomialStrataKernel_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)) hkκ
    rw [Finset.sum_congr rfl hcongr, ← Finset.mul_sum, sum_choose_mul_pow_mul_sub_pow, mul_one]
  rw [Finset.sum_congr rfl hinner, sum_choose_mul_pow_mul_sub_pow]

/-- Infinite sum of `binomialStrataKernel` over all `(x, k) : ℕ × ℕ` equals `1`. -/
theorem tsum_binomialStrataKernel_eq_one (κ : ℕ) (θ : ℝ × ℝ) :
    (∑' y : ℕ × ℕ, binomialStrataKernel κ θ y) = 1 := by
  let S : Finset (ℕ × ℕ) :=
    ((Finset.range (κ + 1)).sigma (fun k ↦ Finset.range (k + 1))).map
      ⟨fun u ↦ (u.2, u.1), fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h ↦ by cases h; rfl⟩
  rw [tsum_eq_sum (s := S)]
  · rw [Finset.sum_map]; exact sum_binomialStrataKernel_eq_one κ θ
  · rintro ⟨x, k⟩ hy
    refine binomialStrataKernel_of_not_le fun ⟨hxk, hkκ⟩ ↦ hy ?_
    simp only [S, Finset.mem_map, Finset.mem_sigma, Finset.mem_range]
    exact ⟨⟨k, x⟩, ⟨Nat.lt_succ_of_le hkκ, Nat.lt_succ_of_le hxk⟩, rfl⟩

/-- Conditional positive-stratum identity for `binomialStrataKernel`: for $1 \le k \le \kappa$,
$\sum_{x=0}^k \frac{x}{k} f_\theta(x, k) = p \binom{\kappa}{k}\pi^k(1-\pi)^{\kappa-k}$. -/
theorem sum_div_mul_binomialStrataKernel {κ : ℕ} (θ : ℝ × ℝ) {k : ℕ} (hk : 1 ≤ k) (hkκ : k ≤ κ) :
    (∑ x ∈ Finset.range (k + 1), ((x : ℝ) / (k : ℝ)) * binomialStrataKernel κ θ (x, k)) =
      θ.2 * ((Nat.choose κ k : ℝ) * θ.1 ^ k * (1 - θ.1) ^ (κ - k)) := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcongr : ∀ x ∈ Finset.range (k + 1),
      ((x : ℝ) / (k : ℝ)) * binomialStrataKernel κ θ (x, k) =
        ((Nat.choose κ k : ℝ) * θ.1 ^ k * (1 - θ.1) ^ (κ - k) / (k : ℝ)) *
          ((x : ℝ) * (Nat.choose k x : ℝ) * θ.2 ^ x * (1 - θ.2) ^ (k - x)) := fun x hx ↦ by
    rw [binomialStrataKernel_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)) hkκ]; ring
  rw [Finset.sum_congr rfl hcongr, ← Finset.mul_sum, sum_natCast_mul_choose_mul_pow]
  field_simp [hk_ne]

private def poissonPMF (lam : ℝ) (k : ℕ) : ℝ :=
  Real.exp (-lam) * lam ^ k / (k.factorial : ℝ)

private lemma summable_poissonPMF (lam : ℝ) : Summable (poissonPMF lam) := by
  have h : poissonPMF lam = fun k ↦ Real.exp (-lam) * (lam ^ k / (k.factorial : ℝ)) := by
    ext k; simp [poissonPMF, mul_div_assoc]
  rw [h]
  exact (Real.summable_pow_div_factorial lam).mul_left (Real.exp (-lam))

private lemma tsum_poissonPMF_eq_one (lam : ℝ) : (∑' k : ℕ, poissonPMF lam k) = 1 := by
  have hexp : (∑' k : ℕ, lam ^ k / (k.factorial : ℝ)) = Real.exp lam := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  simp only [poissonPMF, mul_div_assoc]
  rw [tsum_mul_left, hexp, ← Real.exp_add, neg_add_cancel, Real.exp_zero]

/-- Component probability mass function for the Poisson small-area strata model
(Example 3, `\label{ex:GR}`): for $\theta = (\lambda, p)$ and $y = (x, k)$ with $x \le k$,
$f_\theta(x, k) = e^{-\lambda} \frac{\lambda^k}{k!} \binom{k}{x} p^x (1 - p)^{k - x}$. -/
@[expose] def poissonStrataKernel (θ : ℝ × ℝ) (y : ℕ × ℕ) : ℝ :=
  if y.1 ≤ y.2 then
    Real.exp (-θ.1) * θ.1 ^ y.2 / (y.2.factorial : ℝ) *
      ((Nat.choose y.2 y.1 : ℝ) * θ.2 ^ y.1 * (1 - θ.2) ^ (y.2 - y.1))
  else 0

/-- Explicit equational unfolding of `poissonStrataKernel`. -/
lemma poissonStrataKernel_def (θ : ℝ × ℝ) :
    poissonStrataKernel θ = fun y ↦ if y.1 ≤ y.2 then
      Real.exp (-θ.1) * θ.1 ^ y.2 / (y.2.factorial : ℝ) *
        ((Nat.choose y.2 y.1 : ℝ) * θ.2 ^ y.1 * (1 - θ.2) ^ (y.2 - y.1))
    else 0 := rfl

lemma poissonStrataKernel_apply (θ : ℝ × ℝ) (y : ℕ × ℕ) :
    poissonStrataKernel θ y = if y.1 ≤ y.2 then
      Real.exp (-θ.1) * θ.1 ^ y.2 / (y.2.factorial : ℝ) *
        ((Nat.choose y.2 y.1 : ℝ) * θ.2 ^ y.1 * (1 - θ.2) ^ (y.2 - y.1))
    else 0 := rfl

@[simp]
lemma poissonStrataKernel_of_le {θ : ℝ × ℝ} {x k : ℕ} (hxk : x ≤ k) :
    poissonStrataKernel θ (x, k) =
      Real.exp (-θ.1) * θ.1 ^ k / (k.factorial : ℝ) *
        ((Nat.choose k x : ℝ) * θ.2 ^ x * (1 - θ.2) ^ (k - x)) :=
  ite_eq_left_iff.mpr fun h ↦ False.elim (h hxk)

@[simp]
lemma poissonStrataKernel_of_not_le {θ : ℝ × ℝ} {x k : ℕ} (h : ¬ x ≤ k) :
    poissonStrataKernel θ (x, k) = 0 :=
  ite_eq_right_iff.mpr fun h' ↦ False.elim (h h')

/-- Pointwise nonnegativity of `poissonStrataKernel` on `[0, ∞) × [0, 1]`. -/
lemma poissonStrataKernel_nonneg {θ : ℝ × ℝ} (hlam : 0 ≤ θ.1) (hp₀ : 0 ≤ θ.2) (hp₁ : θ.2 ≤ 1)
    (y : ℕ × ℕ) : 0 ≤ poissonStrataKernel θ y := by
  rcases y with ⟨x, k⟩
  by_cases hxk : x ≤ k
  · rw [poissonStrataKernel_of_le hxk]
    exact mul_nonneg
      (div_nonneg (mul_nonneg (Real.exp_nonneg _) (pow_nonneg hlam k)) (Nat.cast_nonneg _))
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp₀ x))
        (pow_nonneg (by linarith) (k - x)))
  · rw [poissonStrataKernel_of_not_le hxk]

/-- Absolute summability of `poissonStrataKernel θ` over `ℕ × ℕ`. -/
theorem summable_norm_poissonStrataKernel (θ : ℝ × ℝ) :
    Summable fun y : ℕ × ℕ ↦ ‖poissonStrataKernel θ y‖ := by
  let g : ℕ × ℕ → ℝ := fun p ↦ ‖poissonStrataKernel θ (p.2, p.1)‖
  have hrow : ∀ k : ℕ, Summable fun x : ℕ ↦ g (k, x) := fun k ↦
    summable_of_ne_finset_zero (s := Finset.range (k + 1)) fun x hx ↦ by
      have hnot : ¬ x ≤ k := fun hle ↦ hx (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
      simp [g, poissonStrataKernel_of_not_le hnot]
  have hcol : Summable fun k : ℕ ↦ ∑' x : ℕ, g (k, x) := by
    refine Summable.of_nonneg_of_le (fun k ↦ tsum_nonneg fun x ↦ norm_nonneg _) (fun k ↦ ?_)
      ((Real.summable_pow_div_factorial (|θ.1| * (|θ.2| + |1 - θ.2|))).mul_left (Real.exp (-θ.1)))
    rw [tsum_eq_sum (s := Finset.range (k + 1)) fun x hx ↦ by
      have hnot : ¬ x ≤ k := fun hle ↦ hx (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
      simp [g, poissonStrataKernel_of_not_le hnot]]
    have hbin : (∑ x ∈ Finset.range (k + 1),
        (Nat.choose k x : ℝ) * |θ.2| ^ x * |1 - θ.2| ^ (k - x)) = (|θ.2| + |1 - θ.2|) ^ k := by
      rw [add_pow |θ.2| |1 - θ.2| k]; exact Finset.sum_congr rfl fun x _ ↦ by ring
    calc ∑ x ∈ Finset.range (k + 1), g (k, x) =
          Real.exp (-θ.1) * (|θ.1| ^ k / (k.factorial : ℝ)) *
            ∑ x ∈ Finset.range (k + 1),
              (Nat.choose k x : ℝ) * |θ.2| ^ x * |1 - θ.2| ^ (k - x) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x hx ↦ ?_
            simp only [g, poissonStrataKernel_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)),
              Real.norm_eq_abs, abs_mul, abs_div, abs_pow, Nat.abs_cast,
              abs_of_pos (Real.exp_pos (-θ.1))]; ring
      _ ≤ Real.exp (-θ.1) * ((|θ.1| * (|θ.2| + |1 - θ.2|)) ^ k / (k.factorial : ℝ)) := by
            rw [hbin, mul_pow]; ring_nf; exact le_rfl
  exact (Equiv.prodComm ℕ ℕ).summable_iff.mp
    ((summable_prod_of_nonneg fun _ ↦ norm_nonneg _).mpr ⟨hrow, hcol⟩)

/-- Total probability mass of `poissonStrataKernel θ` over `ℕ × ℕ` equals `1`. -/
theorem tsum_poissonStrataKernel_eq_one (θ : ℝ × ℝ) :
    (∑' y : ℕ × ℕ, poissonStrataKernel θ y) = 1 := by
  let f : ℕ × ℕ → ℝ := fun p ↦ poissonStrataKernel θ (p.2, p.1)
  have hf_sum : Summable f := (Equiv.prodComm ℕ ℕ).summable_iff.mpr
    (summable_norm_poissonStrataKernel θ).of_norm
  rw [← (Equiv.prodComm ℕ ℕ).tsum_eq (poissonStrataKernel θ)]
  change (∑' p : ℕ × ℕ, f p) = 1
  rw [hf_sum.tsum_prod' fun k ↦
    summable_of_ne_finset_zero (s := Finset.range (k + 1)) fun x hx ↦
      poissonStrataKernel_of_not_le (fun hle ↦ hx (Finset.mem_range.mpr (Nat.lt_succ_of_le hle)))]
  have hinner : ∀ k : ℕ, (∑' x : ℕ, f (k, x)) = poissonPMF θ.1 k := fun k ↦ by
    rw [tsum_eq_sum (s := Finset.range (k + 1)) fun x hx ↦
      poissonStrataKernel_of_not_le (fun hle ↦ hx (Finset.mem_range.mpr (Nat.lt_succ_of_le hle)))]
    have hcongr : ∀ x ∈ Finset.range (k + 1),
        f (k, x) = poissonPMF θ.1 k * ((Nat.choose k x : ℝ) * θ.2 ^ x * (1 - θ.2) ^ (k - x)) :=
      fun x hx ↦ poissonStrataKernel_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hx))
    rw [Finset.sum_congr rfl hcongr, ← Finset.mul_sum, sum_choose_mul_pow_mul_sub_pow, mul_one]
  simp only [hinner]
  exact tsum_poissonPMF_eq_one θ.1

/-- Conditional positive-stratum identity for `poissonStrataKernel`: for $k \ge 1$,
$\sum_{x=0}^k \frac{x}{k} f_\theta(x, k) = p e^{-\lambda} \lambda^k / k!$. -/
theorem sum_div_mul_poissonStrataKernel (θ : ℝ × ℝ) {k : ℕ} (hk : 1 ≤ k) :
    (∑ x ∈ Finset.range (k + 1), ((x : ℝ) / (k : ℝ)) * poissonStrataKernel θ (x, k)) =
      θ.2 * (Real.exp (-θ.1) * θ.1 ^ k / (k.factorial : ℝ)) := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcongr : ∀ x ∈ Finset.range (k + 1),
      ((x : ℝ) / (k : ℝ)) * poissonStrataKernel θ (x, k) =
        ((Real.exp (-θ.1) * θ.1 ^ k / (k.factorial : ℝ)) / (k : ℝ)) *
          ((x : ℝ) * (Nat.choose k x : ℝ) * θ.2 ^ x * (1 - θ.2) ^ (k - x)) := fun x hx ↦ by
    rw [poissonStrataKernel_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hx))]; ring
  rw [Finset.sum_congr rfl hcongr, ← Finset.mul_sum, sum_natCast_mul_choose_mul_pow]
  field_simp [hk_ne]

end StrataModels

/-! ### Section 5: Super-population Poisson covariates and weighted averages -/

section SuperPopulation

private lemma summable_norm_poissonPMF (lam : ℝ) : Summable fun n : ℕ ↦ ‖poissonPMF lam n‖ := by
  have h : (fun n : ℕ ↦ ‖poissonPMF lam n‖) =
      fun n : ℕ ↦ Real.exp (-lam) * (|lam| ^ n / (n.factorial : ℝ)) := by
    ext n; simp only [poissonPMF, Real.norm_eq_abs, abs_div, abs_mul, abs_pow, Nat.abs_cast,
      abs_of_pos (Real.exp_pos (-lam))]; ring
  rw [h]
  exact (Real.summable_pow_div_factorial |lam|).mul_left (Real.exp (-lam))

private lemma summable_natCast_mul_poissonPMF (lam : ℝ) :
    Summable fun n : ℕ ↦ (n : ℝ) * poissonPMF lam n := by
  rw [← summable_nat_add_iff 1]
  have hshift : (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * poissonPMF lam (n + 1)) =
      fun n : ℕ ↦ lam * poissonPMF lam n := by
    ext n; simp only [poissonPMF, Nat.factorial_succ, Nat.cast_mul, pow_succ']
    have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    field_simp [hn1]
  rw [hshift]
  exact (summable_poissonPMF lam).mul_left lam

private lemma tsum_natCast_mul_poissonPMF (lam : ℝ) :
    (∑' n : ℕ, (n : ℝ) * poissonPMF lam n) = lam := by
  rw [(summable_natCast_mul_poissonPMF lam).tsum_eq_zero_add]
  have hshift : (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * poissonPMF lam (n + 1)) =
      fun n : ℕ ↦ lam * poissonPMF lam n := by
    ext n; simp only [poissonPMF, Nat.factorial_succ, Nat.cast_mul, pow_succ']
    have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    field_simp [hn1]
  simp only [Nat.cast_zero, zero_mul, zero_add, hshift]
  rw [tsum_mul_left, tsum_poissonPMF_eq_one, mul_one]

/-- Component probability mass function on `(x, k, N) : ℕ × ℕ × ℕ` in the Section 5
super-population model (`\label{sec:weighted}`), where $\theta = (\pi, p, \lambda)$,
$(X, K) \mid \theta$ follows `binomialStrataKernel κ (π, p)`, and the stratum size
$N \mid \theta \sim \mathrm{Po}(\lambda)$ is conditionally independent of $(X, K)$. -/
@[expose] def superPopStrataKernel (κ : ℕ) (θ : ℝ × ℝ × ℝ) (y : ℕ × ℕ × ℕ) : ℝ :=
  binomialStrataKernel κ (θ.1, θ.2.1) (y.1, y.2.1) *
    (Real.exp (-θ.2.2) * θ.2.2 ^ y.2.2 / (y.2.2.factorial : ℝ))

/-- Explicit equational unfolding of `superPopStrataKernel`. -/
lemma superPopStrataKernel_def (κ : ℕ) (θ : ℝ × ℝ × ℝ) :
    superPopStrataKernel κ θ = fun y ↦
      binomialStrataKernel κ (θ.1, θ.2.1) (y.1, y.2.1) *
        (Real.exp (-θ.2.2) * θ.2.2 ^ y.2.2 / (y.2.2.factorial : ℝ)) := rfl

@[simp, grind =]
lemma superPopStrataKernel_apply (κ : ℕ) (θ : ℝ × ℝ × ℝ) (y : ℕ × ℕ × ℕ) :
    superPopStrataKernel κ θ y =
      binomialStrataKernel κ (θ.1, θ.2.1) (y.1, y.2.1) *
        (Real.exp (-θ.2.2) * θ.2.2 ^ y.2.2 / (y.2.2.factorial : ℝ)) := rfl

/-- Conditional probability measure on `ℕ × ℕ × ℕ` induced by `superPopStrataKernel`. -/
@[expose] def superPopMeasure (κ : ℕ) (θ : ℝ × ℝ × ℝ) : Measure (ℕ × ℕ × ℕ) :=
  Measure.count.withDensity fun y ↦ ENNReal.ofReal (superPopStrataKernel κ θ y)

/-- Explicit equational unfolding of `superPopMeasure`. -/
lemma superPopMeasure_def (κ : ℕ) (θ : ℝ × ℝ × ℝ) :
    superPopMeasure κ θ =
      Measure.count.withDensity fun y ↦ ENNReal.ofReal (superPopStrataKernel κ θ y) := rfl

/-- Pointwise nonnegativity of `superPopStrataKernel` on `[0, 1] × [0, 1] × [0, ∞)`. -/
lemma superPopStrataKernel_nonneg (κ : ℕ) {θ : ℝ × ℝ × ℝ}
    (hπ₀ : 0 ≤ θ.1) (hπ₁ : θ.1 ≤ 1) (hp₀ : 0 ≤ θ.2.1) (hp₁ : θ.2.1 ≤ 1) (hlam : 0 ≤ θ.2.2)
    (y : ℕ × ℕ × ℕ) : 0 ≤ superPopStrataKernel κ θ y :=
  mul_nonneg (binomialStrataKernel_nonneg κ hπ₀ hπ₁ hp₀ hp₁ (y.1, y.2.1))
    (div_nonneg (mul_nonneg (Real.exp_nonneg _) (pow_nonneg hlam y.2.2)) (Nat.cast_nonneg _))

private lemma summable_norm_binomialStrataKernel (κ : ℕ) (θ : ℝ × ℝ) :
    Summable fun q : ℕ × ℕ ↦ ‖binomialStrataKernel κ θ q‖ := by
  let S : Finset (ℕ × ℕ) :=
    ((Finset.range (κ + 1)).sigma (fun k ↦ Finset.range (k + 1))).map
      ⟨fun u ↦ (u.2, u.1), fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h ↦ by cases h; rfl⟩
  refine summable_of_ne_finset_zero (s := S) fun ⟨x, k⟩ hy ↦ ?_
  have hnot : ¬ (x ≤ k ∧ k ≤ κ) := fun ⟨hxk, hkκ⟩ ↦ hy <| by
    simp only [S, Finset.mem_map, Finset.mem_sigma, Finset.mem_range]
    exact ⟨⟨k, x⟩, ⟨Nat.lt_succ_of_le hkκ, Nat.lt_succ_of_le hxk⟩, rfl⟩
  simp [binomialStrataKernel_of_not_le hnot]

/-- Total probability mass of `superPopStrataKernel κ θ` over `ℕ × ℕ × ℕ` equals `1`. -/
theorem tsum_superPopStrataKernel_eq_one (κ : ℕ) (θ : ℝ × ℝ × ℝ) :
    (∑' y : ℕ × ℕ × ℕ, superPopStrataKernel κ θ y) = 1 := by
  rw [← (Equiv.prodAssoc ℕ ℕ ℕ).tsum_eq (superPopStrataKernel κ θ)]
  have hcomp : ∀ p : (ℕ × ℕ) × ℕ,
      superPopStrataKernel κ θ (Equiv.prodAssoc ℕ ℕ ℕ p) =
        binomialStrataKernel κ (θ.1, θ.2.1) p.1 * poissonPMF θ.2.2 p.2 := fun ⟨⟨x, k⟩, N⟩ ↦ rfl
  simp_rw [hcomp]
  rw [← tsum_mul_tsum_of_summable_norm (summable_norm_binomialStrataKernel κ (θ.1, θ.2.1))
    (summable_norm_poissonPMF θ.2.2), tsum_binomialStrataKernel_eq_one, tsum_poissonPMF_eq_one,
    mul_one]

/-- Componentwise expectation of the super-population stratum size $N$ equals $\lambda = \theta_3$.
-/
theorem tsum_natCast_mul_superPopStrataKernel (κ : ℕ) (θ : ℝ × ℝ × ℝ) :
    (∑' y : ℕ × ℕ × ℕ, (y.2.2 : ℝ) * superPopStrataKernel κ θ y) = θ.2.2 := by
  rw [← (Equiv.prodAssoc ℕ ℕ ℕ).tsum_eq
    (fun y : ℕ × ℕ × ℕ ↦ (y.2.2 : ℝ) * superPopStrataKernel κ θ y)]
  have hcomp : ∀ p : (ℕ × ℕ) × ℕ,
      ((Equiv.prodAssoc ℕ ℕ ℕ p).2.2 : ℝ) * superPopStrataKernel κ θ (Equiv.prodAssoc ℕ ℕ ℕ p) =
        binomialStrataKernel κ (θ.1, θ.2.1) p.1 * ((p.2 : ℝ) * poissonPMF θ.2.2 p.2) :=
    fun ⟨⟨x, k⟩, N⟩ ↦ by
      simp only [Equiv.prodAssoc_apply, superPopStrataKernel_apply, poissonPMF]; ring
  have hnorm_N : Summable fun N : ℕ ↦ ‖(N : ℝ) * poissonPMF θ.2.2 N‖ := by
    have heq : (fun N : ℕ ↦ ‖(N : ℝ) * poissonPMF θ.2.2 N‖) =
        fun N : ℕ ↦ (Real.exp (-θ.2.2 + |θ.2.2|)) * ((N : ℝ) * poissonPMF |θ.2.2| N) := by
      ext N
      simp only [poissonPMF, Real.norm_eq_abs, abs_mul, abs_div, abs_pow, Nat.abs_cast,
        abs_of_pos (Real.exp_pos _), Real.exp_add]
      have hexp : Real.exp |θ.2.2| * Real.exp (-|θ.2.2|) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      rw [← mul_one ((N : ℝ) * (Real.exp (-θ.2.2) * |θ.2.2| ^ N / (N.factorial : ℝ))),
        ← hexp]
      ring
    rw [heq]
    exact (summable_natCast_mul_poissonPMF |θ.2.2|).mul_left _
  simp_rw [hcomp]
  rw [← tsum_mul_tsum_of_summable_norm (summable_norm_binomialStrataKernel κ (θ.1, θ.2.1))
    hnorm_N, tsum_binomialStrataKernel_eq_one, tsum_natCast_mul_poissonPMF, one_mul]

/-- Marginal expectation of the observed stratum size $N$ under `G.bind (superPopMeasure κ)`
equals $\mathbb{E}_G[\lambda]$. -/
theorem integral_natCast_superPopMeasure_bind (κ : ℕ) {G : Measure (ℝ × ℝ × ℝ)}
    (hG : ∀ᵐ θ ∂G, (0 ≤ θ.1 ∧ θ.1 ≤ 1) ∧ (0 ≤ θ.2.1 ∧ θ.2.1 ≤ 1) ∧ 0 ≤ θ.2.2)
    (hint : Integrable (fun y : ℕ × ℕ × ℕ ↦ (y.2.2 : ℝ)) (G.bind (superPopMeasure κ))) :
    ∫ y, (y.2.2 : ℝ) ∂(G.bind (superPopMeasure κ)) = latentMean (fun θ ↦ θ.2.2) G := by
  have hK_meas : Measurable (superPopMeasure κ) := by
    refine Measure.measurable_of_measurable_coe _ fun s _ ↦ ?_
    simp only [superPopMeasure_def, withDensity_apply _ MeasurableSet.of_discrete]
    have hsum : (fun θ : ℝ × ℝ × ℝ ↦
        ∫⁻ y in s, ENNReal.ofReal (superPopStrataKernel κ θ y) ∂Measure.count) =
        fun θ : ℝ × ℝ × ℝ ↦ ∑' y : ℕ × ℕ × ℕ,
          s.indicator (fun z ↦ ENNReal.ofReal (superPopStrataKernel κ θ z)) y := by
      ext θ; rw [← lintegral_indicator MeasurableSet.of_discrete, lintegral_count]
    rw [hsum]
    refine Measurable.tsum fun y ↦ ?_
    by_cases hy : y ∈ s
    · simp only [Set.indicator_of_mem hy]
      refine ENNReal.measurable_ofReal.comp ?_
      simp only [superPopStrataKernel_apply, binomialStrataKernel_apply]
      split_ifs <;> fun_prop
    · simp [Set.indicator_of_notMem hy]
  have hη : ∀ᵐ θ ∂G, θ.2.2 = ∫ y : ℕ × ℕ × ℕ, (y.2.2 : ℝ) ∂(superPopMeasure κ θ) := by
    filter_upwards [hG] with θ ⟨⟨hπ₀, hπ₁⟩, ⟨hp₀, hp₁⟩, hlam⟩
    rw [superPopMeasure_def, TauCeti.Probability.integral_withDensity_ofReal
      Measurable.of_discrete.aemeasurable
      (ae_of_all _ fun y ↦ superPopStrataKernel_nonneg κ hπ₀ hπ₁ hp₀ hp₁ hlam y)]
    have hnn_y : ∀ y : ℕ × ℕ × ℕ, 0 ≤ superPopStrataKernel κ θ y * (y.2.2 : ℝ) := fun y ↦
      mul_nonneg (superPopStrataKernel_nonneg κ hπ₀ hπ₁ hp₀ hp₁ hlam y) (Nat.cast_nonneg _)
    have hsumm : Summable fun y : ℕ × ℕ × ℕ ↦ superPopStrataKernel κ θ y * (y.2.2 : ℝ) := by
      rw [← (Equiv.prodAssoc ℕ ℕ ℕ).summable_iff]
      refine (Summable.mul_of_nonneg (summable_norm_binomialStrataKernel κ (θ.1, θ.2.1)).of_norm
        (summable_natCast_mul_poissonPMF θ.2.2)
        (fun _ ↦ binomialStrataKernel_nonneg κ hπ₀ hπ₁ hp₀ hp₁ _)
        (fun N ↦ mul_nonneg (Nat.cast_nonneg N)
          (div_nonneg (mul_nonneg (Real.exp_nonneg _) (pow_nonneg hlam N))
            (Nat.cast_nonneg _)))).congr fun ⟨⟨x, k⟩, N⟩ ↦ ?_
      simp only [Function.comp_apply, Equiv.prodAssoc_apply, superPopStrataKernel_apply, poissonPMF]
      ring
    have hint_y : Integrable (fun y : ℕ × ℕ × ℕ ↦ superPopStrataKernel κ θ y * (y.2.2 : ℝ))
        Measure.count := integrable_count_iff.mpr <| by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (hnn_y _)] using hsumm
    have hofReal :
        ENNReal.ofReal (∫ y : ℕ × ℕ × ℕ, superPopStrataKernel κ θ y * (y.2.2 : ℝ) ∂Measure.count) =
          ENNReal.ofReal θ.2.2 := by
      rw [ofReal_integral_eq_lintegral_ofReal hint_y (ae_of_all _ hnn_y), lintegral_count,
        ← ENNReal.ofReal_tsum_of_nonneg hnn_y hsumm]
      congr 1
      simpa only [mul_comm] using tsum_natCast_mul_superPopStrataKernel κ θ
    simpa only [smul_eq_mul] using
      ((ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hnn_y) hlam).mp hofReal).symm
  exact (latentMean_eq_integral_bind hK_meas.aemeasurable hη hint).symm

/-- **Section 5 (`\label{sec:weighted}`) size-weighted population ratio identity (measure form)**:
for $\eta(\theta) = p\lambda$, the size-weighted population proportion
$\mathbb{E}_G[p\lambda] / \mathbb{E}_G[\lambda]$ equals
$\mathbb{E}_G[p\lambda] / \mathbb{E}_G[N]$. -/
theorem superPop_weighted_ratio_eq_div_integral (κ : ℕ) {G : Measure (ℝ × ℝ × ℝ)}
    (hG : ∀ᵐ θ ∂G, (0 ≤ θ.1 ∧ θ.1 ≤ 1) ∧ (0 ≤ θ.2.1 ∧ θ.2.1 ≤ 1) ∧ 0 ≤ θ.2.2)
    (hint : Integrable (fun y : ℕ × ℕ × ℕ ↦ (y.2.2 : ℝ)) (G.bind (superPopMeasure κ))) :
    latentMean (fun θ : ℝ × ℝ × ℝ ↦ θ.2.1 * θ.2.2) G /
        latentMean (fun θ : ℝ × ℝ × ℝ ↦ θ.2.2) G =
      latentMean (fun θ : ℝ × ℝ × ℝ ↦ θ.2.1 * θ.2.2) G /
        ∫ y, (y.2.2 : ℝ) ∂(G.bind (superPopMeasure κ)) := by
  rw [integral_natCast_superPopMeasure_bind κ hG hint]

/-- **Section 5 (`\label{sec:weighted}`) size-weighted population ratio identity (density form)**:
for $\eta(\theta) = p\lambda$, $\mathbb{E}_G[p\lambda] / \mathbb{E}_G[\lambda]$ equals
$\mathbb{E}_G[p\lambda] / \sum_{x, k, N} N\, f_G(x, k, N)$. -/
theorem superPop_weighted_ratio_eq_div_tsum (κ : ℕ) {G : Measure (ℝ × ℝ × ℝ)}
    (hG : ∀ᵐ θ ∂G, (0 ≤ θ.1 ∧ θ.1 ≤ 1) ∧ (0 ≤ θ.2.1 ∧ θ.2.1 ≤ 1) ∧ 0 ≤ θ.2.2)
    (hint : Integrable (fun θ : ℝ × ℝ × ℝ ↦ θ.2.2) G) :
    latentMean (fun θ : ℝ × ℝ × ℝ ↦ θ.2.1 * θ.2.2) G /
        latentMean (fun θ : ℝ × ℝ × ℝ ↦ θ.2.2) G =
      latentMean (fun θ : ℝ × ℝ × ℝ ↦ θ.2.1 * θ.2.2) G /
        ∑' y : ℕ × ℕ × ℕ, (y.2.2 : ℝ) * mixtureDensity (superPopStrataKernel κ) G y := by
  have htsum_eq :
      (∑' y : ℕ × ℕ × ℕ, (y.2.2 : ℝ) * mixtureDensity (superPopStrataKernel κ) G y) =
        latentMean (fun θ : ℝ × ℝ × ℝ ↦ θ.2.2) G := by
    have hsumm_θ : ∀ᵐ θ ∂G,
        Summable fun y : ℕ × ℕ × ℕ ↦ (y.2.2 : ℝ) * superPopStrataKernel κ θ y := by
      filter_upwards [hG] with θ ⟨⟨hπ₀, hπ₁⟩, ⟨hp₀, hp₁⟩, hlam⟩
      rw [← (Equiv.prodAssoc ℕ ℕ ℕ).summable_iff]
      refine (Summable.mul_of_nonneg (summable_norm_binomialStrataKernel κ (θ.1, θ.2.1)).of_norm
        (summable_natCast_mul_poissonPMF θ.2.2)
        (fun _ ↦ binomialStrataKernel_nonneg κ hπ₀ hπ₁ hp₀ hp₁ _)
        (fun N ↦ mul_nonneg (Nat.cast_nonneg N)
          (div_nonneg (mul_nonneg (Real.exp_nonneg _) (pow_nonneg hlam N))
            (Nat.cast_nonneg _)))).congr fun ⟨⟨x, k⟩, N⟩ ↦ ?_
      simp only [Function.comp_apply, Equiv.prodAssoc_apply, superPopStrataKernel_apply, poissonPMF]
      ring
    have hmeas_y : ∀ y : ℕ × ℕ × ℕ,
        Measurable fun θ : ℝ × ℝ × ℝ ↦ (y.2.2 : ℝ) * superPopStrataKernel κ θ y := fun y ↦ by
      simp only [superPopStrataKernel_apply, binomialStrataKernel_apply]; split_ifs <;> fun_prop
    have hint_y : ∀ y : ℕ × ℕ × ℕ,
        Integrable (fun θ : ℝ × ℝ × ℝ ↦ (y.2.2 : ℝ) * superPopStrataKernel κ θ y) G := fun y ↦ by
      refine Integrable.mono' (hint.const_mul (y.2.2 : ℝ)) (hmeas_y y).aestronglyMeasurable ?_
      filter_upwards [hG, hsumm_θ] with θ ⟨⟨hπ₀, hπ₁⟩, ⟨hp₀, hp₁⟩, hlam⟩ hs
      have hnn := superPopStrataKernel_nonneg κ hπ₀ hπ₁ hp₀ hp₁ hlam y
      have hle_lam : (y.2.2 : ℝ) * superPopStrataKernel κ θ y ≤ θ.2.2 := by
        calc (y.2.2 : ℝ) * superPopStrataKernel κ θ y ≤
              ∑' z : ℕ × ℕ × ℕ, (z.2.2 : ℝ) * superPopStrataKernel κ θ z :=
              hs.le_tsum y fun z _ ↦ mul_nonneg (Nat.cast_nonneg _)
                (superPopStrataKernel_nonneg κ hπ₀ hπ₁ hp₀ hp₁ hlam z)
          _ = θ.2.2 := tsum_natCast_mul_superPopStrataKernel κ θ
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hnn)]
      rcases Nat.eq_zero_or_pos y.2.2 with hy0 | hy1
      · simp [hy0]
      · have hy_ge1 : (1 : ℝ) ≤ y.2.2 := Nat.one_le_cast.mpr hy1
        calc (y.2.2 : ℝ) * superPopStrataKernel κ θ y
            = 1 * ((y.2.2 : ℝ) * superPopStrataKernel κ θ y) := (one_mul _).symm
          _ ≤ (y.2.2 : ℝ) * ((y.2.2 : ℝ) * superPopStrataKernel κ θ y) :=
              mul_le_mul_of_nonneg_right hy_ge1 (mul_nonneg (Nat.cast_nonneg _) hnn)
          _ ≤ (y.2.2 : ℝ) * θ.2.2 := mul_le_mul_of_nonneg_left hle_lam (Nat.cast_nonneg _)
    have hterm_nonneg : ∀ y : ℕ × ℕ × ℕ,
        0 ≤ (y.2.2 : ℝ) * mixtureDensity (superPopStrataKernel κ) G y := fun y ↦
      mul_nonneg (Nat.cast_nonneg _) (integral_nonneg_of_ae
        (hG.mono fun _ ⟨⟨hπ₀, hπ₁⟩, ⟨hp₀, hp₁⟩, hlam⟩ ↦
          superPopStrataKernel_nonneg κ hπ₀ hπ₁ hp₀ hp₁ hlam y))
    have hlint_lhs :
        (∫⁻ θ, ∑' y : ℕ × ℕ × ℕ,
          ENNReal.ofReal ((y.2.2 : ℝ) * superPopStrataKernel κ θ y) ∂G) =
          ENNReal.ofReal (latentMean (fun θ : ℝ × ℝ × ℝ ↦ θ.2.2) G) := by
      have hae : (fun θ : ℝ × ℝ × ℝ ↦
          ∑' y : ℕ × ℕ × ℕ, ENNReal.ofReal ((y.2.2 : ℝ) * superPopStrataKernel κ θ y)) =ᵐ[G]
          fun θ : ℝ × ℝ × ℝ ↦ ENNReal.ofReal θ.2.2 := by
        filter_upwards [hG, hsumm_θ] with θ ⟨⟨hπ₀, hπ₁⟩, ⟨hp₀, hp₁⟩, hlam⟩ hs
        rw [← ENNReal.ofReal_tsum_of_nonneg
          (fun y ↦ mul_nonneg (Nat.cast_nonneg _)
            (superPopStrataKernel_nonneg κ hπ₀ hπ₁ hp₀ hp₁ hlam y)) hs,
          tsum_natCast_mul_superPopStrataKernel]
      rw [lintegral_congr_ae hae,
        ← ofReal_integral_eq_lintegral_ofReal hint (hG.mono fun _ h ↦ h.2.2), latentMean_apply]
    have hlint_rhs :
        (∑' y : ℕ × ℕ × ℕ,
          ∫⁻ θ, ENNReal.ofReal ((y.2.2 : ℝ) * superPopStrataKernel κ θ y) ∂G) =
          ∑' y : ℕ × ℕ × ℕ,
            ENNReal.ofReal ((y.2.2 : ℝ) * mixtureDensity (superPopStrataKernel κ) G y) := by
      refine tsum_congr fun y ↦ ?_
      have hnn_y : 0 ≤ᵐ[G] fun θ : ℝ × ℝ × ℝ ↦ (y.2.2 : ℝ) * superPopStrataKernel κ θ y :=
        hG.mono fun _ ⟨⟨hπ₀, hπ₁⟩, ⟨hp₀, hp₁⟩, hlam⟩ ↦
          mul_nonneg (Nat.cast_nonneg _) (superPopStrataKernel_nonneg κ hπ₀ hπ₁ hp₀ hp₁ hlam y)
      rw [← ofReal_integral_eq_lintegral_ofReal (hint_y y) hnn_y, integral_const_mul]; rfl
    have htonelli := lintegral_tsum (μ := G) fun y : ℕ × ℕ × ℕ ↦
      ENNReal.measurable_ofReal.comp_aemeasurable ((hmeas_y y).aemeasurable (μ := G))
    dsimp only [Function.comp_apply] at htonelli
    rw [hlint_lhs, hlint_rhs] at htonelli
    have hlt_top :
        (∑' y : ℕ × ℕ × ℕ,
          ENNReal.ofReal ((y.2.2 : ℝ) * mixtureDensity (superPopStrataKernel κ) G y)) < ⊤ := by
      rw [← htonelli]; exact ENNReal.ofReal_lt_top
    have hint_cnt : Integrable
        (fun y : ℕ × ℕ × ℕ ↦ (y.2.2 : ℝ) * mixtureDensity (superPopStrataKernel κ) G y)
        Measure.count := by
      refine ⟨Measurable.of_discrete.aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral, lintegral_count]
      simpa only [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hterm_nonneg _)] using hlt_top
    have hofReal_eq :
        ENNReal.ofReal (∑' y : ℕ × ℕ × ℕ,
          (y.2.2 : ℝ) * mixtureDensity (superPopStrataKernel κ) G y) =
          ENNReal.ofReal (latentMean (fun θ : ℝ × ℝ × ℝ ↦ θ.2.2) G) := by
      rw [ENNReal.ofReal_tsum_of_nonneg hterm_nonneg (integrable_count_iff.mp hint_cnt).of_norm,
        ← htonelli]
    exact (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg hterm_nonneg)
      (integral_nonneg_of_ae (hG.mono fun _ h ↦ h.2.2))).mp hofReal_eq
  rw [htsum_eq]

end SuperPopulation

end Papers.arxiv_2607_07516
