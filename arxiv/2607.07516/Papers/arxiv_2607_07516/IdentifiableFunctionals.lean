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

public import Papers.arxiv_2607_07516.BernoulliSurveyModels
public import PaperLib.Analysis.OrthogonalPolynomials.Laguerre.HilbertBasis

import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.MetricSpace.Basic
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.PDF

/-!
# Identifiable Functionals, Discrete Mixture Examples, and Laguerre Approximation

Section 4.4 (`\label{sec:ident}`, L551–686) of Greenshtein & Ritov (`arXiv:2607.07516`):
- **Assumption 1 & Theorem 2 (`\label{ass:hfun}`, `\label{th:funct}`, L554–570)**:
  `UniformIdentifiableFunctional`, `tendsto_inProbability_functional_of_tendsto_finiteDim`,
  `tendsto_inProbability_functional_of_tendsto_coord`.
- **Example 5 (Binomial & Truncated, L575–592)**: `binomialKernel`, `latentMoment`,
  `mixtureDensity_binomialKernel_eq_sum_latentMoment`,
  `latentMoment_eq_sum_mixtureDensity_binomialKernel`,
  `uniformIdentifiableFunctional_binomial_latentMoment_one`, `binomial_spmle_characterization`,
  `binomial_k3_moment23_eq_of_isSPMLE`, `binomial_k3_same_lik_23_diff_mean`,
  `truncated_binomial_density_eq`, `truncated_binomial_moment_ratio_eq`.
- **Examples 6 & 7 (Poisson & Truncated, `\label{ex:pois}`, L596–624)**: `poissonPmf`,
  `poisson_moment_eq_factorial_mul`, `poisson_spmle_characterization`, `truncatedPoissonDensity`,
  `truncatedPoisson_moment_eq`, `truncatedPoisson_ratio_eq`, `truncatedPoisson_zero_prob_recovery`,
  `exists_poly_approx_one_exp_neg`, `truncatedPoisson_approx_zero_odds`.
- **Examples 8 & 9 (Employment & Truncated, `\label{ex:poest}`, `\label{etatrunc}`, L627–686)**:
  `weightedMarginal`, `weightedMarginal_eq_integral`, `tsum_weightedMarginal_eq`,
  `sum_weightedMarginal_eq_integral_poly`, `laguerreTruncatedPoly`,
  `tendsto_laguerreTruncatedPoly_L2`, `employmentDampedTarget`, `memLp_employmentDampedTarget`,
  `tendsto_integral_employmentDampedTarget`, `exists_weightedMarginal_approx_latentMean`,
  `employmentZeroOddsTarget`, `truncatedStrataMarginal`, `truncatedWeightedMarginal`,
  `truncated_employment_functional_recovery`, `exists_truncatedStrataMarginal_approx_zero_odds`,
  `exists_truncated_employment_approx_latentMean`.

## Formalization notes

- **Zero-truncated Binomial sign typo (Ex. 5, L589)**: $1 - f_G(0) = \sum_{m=1}^K (-1)^{m-1}
  \binom{K}{m} \mu_G(m)$, not $(-1)^m$ (`truncated_binomial_density_eq`).
- **Near-zero cutoff for damped target (Ex. 8, L644)**: cutting off on $(\gamma, \infty)$ via
  $\mathbf{1}_{\lambda > \gamma} \lambda^{-1} e^{\lambda - \gamma\lambda - \gamma\lambda^2}$ fixes
  the $L^2(e^{-\lambda}\,d\lambda)$ pole at $0$ (`memLp_employmentDampedTarget`,
  `tendsto_integral_employmentDampedTarget`), and `exists_weightedMarginal_approx_latentMean`
  unconditionally recovers $\eta_G = \int p\,dG$ for any probability measure $G$ on
  $(0, \infty) \times [0, 1]$.
- **Product-vs-quotient typo (Ex. 9, L683)**: dividing (not multiplying)
  $\sum \alpha_{mk} \tilde f_G(k) \to \eta_G/(1 - p_0)$ by
  $1 + \sum \alpha^*_{mk} \sum_{x=0}^k f_G(x, k) \to 1/(1 - p_0)$ recovers $\eta_G$
  (`truncated_employment_functional_recovery`, `exists_truncatedStrataMarginal_approx_zero_odds`,
  `exists_truncated_employment_approx_latentMean`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2607_07516

/-! ### Section 4.4, Assumption 1 & Theorem 2: Identifiable functionals -/

section UniformIdentifiable

/-- **Assumption 1 (`\label{ass:hfun}`)**: a functional `η : Measure Θ → ℝ` is uniformly
identifiable along a sequence `yseq : ℕ → 𝒴` over a class `𝒢 : Set (Measure Θ)` if
1. `η G' = h (fun j ↦ mixtureDensity f G' (yseq j))` for every `G' ∈ 𝒢`,
2. each finite-dimensional approximant `hm m : (Fin m → ℝ) → ℝ` is continuous, and
3. `hm m (f_{G'}(y_0), …, f_{G'}(y_{m-1}))` converges to `h (f_{G'}(y))` uniformly over
   `G' ∈ 𝒢` as `m → ∞`. -/
@[expose] def UniformIdentifiableFunctional {Θ 𝒴 : Type*} [MeasurableSpace Θ]
    (𝒢 : Set (Measure Θ)) (f : Θ → 𝒴 → ℝ) (yseq : ℕ → 𝒴)
    (η : Measure Θ → ℝ) (h : (ℕ → ℝ) → ℝ) (hm : ∀ m : ℕ, (Fin m → ℝ) → ℝ) : Prop :=
  (∀ G' ∈ 𝒢, η G' = h (fun j ↦ mixtureDensity f G' (yseq j))) ∧
  (∀ m : ℕ, Continuous (hm m)) ∧
  (∀ ε > 0, ∃ M : ℕ, ∀ m ≥ M, ∀ G' ∈ 𝒢,
    |hm m (fun i : Fin m ↦ mixtureDensity f G' (yseq i)) -
      h (fun j ↦ mixtureDensity f G' (yseq j))| < ε)

/-- Explicit equational unfolding of `UniformIdentifiableFunctional`. -/
lemma uniformIdentifiableFunctional_def {Θ 𝒴 : Type*} [MeasurableSpace Θ]
    (𝒢 : Set (Measure Θ)) (f : Θ → 𝒴 → ℝ) (yseq : ℕ → 𝒴)
    (η : Measure Θ → ℝ) (h : (ℕ → ℝ) → ℝ) (hm : ∀ m : ℕ, (Fin m → ℝ) → ℝ) :
    UniformIdentifiableFunctional 𝒢 f yseq η h hm =
      ((∀ G' ∈ 𝒢, η G' = h (fun j ↦ mixtureDensity f G' (yseq j))) ∧
       (∀ m : ℕ, Continuous (hm m)) ∧
       (∀ ε > 0, ∃ M : ℕ, ∀ m ≥ M, ∀ G' ∈ 𝒢,
         |hm m (fun i : Fin m ↦ mixtureDensity f G' (yseq i)) -
           h (fun j ↦ mixtureDensity f G' (yseq j))| < ε)) := rfl

@[simp]
lemma uniformIdentifiableFunctional_iff {Θ 𝒴 : Type*} [MeasurableSpace Θ]
    (𝒢 : Set (Measure Θ)) (f : Θ → 𝒴 → ℝ) (yseq : ℕ → 𝒴)
    (η : Measure Θ → ℝ) (h : (ℕ → ℝ) → ℝ) (hm : ∀ m : ℕ, (Fin m → ℝ) → ℝ) :
    UniformIdentifiableFunctional 𝒢 f yseq η h hm ↔
      ((∀ G' ∈ 𝒢, η G' = h (fun j ↦ mixtureDensity f G' (yseq j))) ∧
       (∀ m : ℕ, Continuous (hm m)) ∧
       (∀ ε > 0, ∃ M : ℕ, ∀ m ≥ M, ∀ G' ∈ 𝒢,
         |hm m (fun i : Fin m ↦ mixtureDensity f G' (yseq i)) -
           h (fun j ↦ mixtureDensity f G' (yseq j))| < ε)) := Iff.rfl

/-- **Theorem 2 (`\label{th:funct}`, finite-dimensional form)**: under Assumption 1, if
`(f_{\hat G_n}(y_0), …, f_{\hat G_n}(y_{m-1}))` converges in probability to
`(f_G(y_0), …, f_G(y_{m-1}))` for every `m`, then `η(\hat G_n)` converges in probability to
`η(G)`. -/
theorem tendsto_inProbability_functional_of_tendsto_finiteDim
    {Θ 𝒴 Ω : Type*} [MeasurableSpace Θ] [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {𝒢 : Set (Measure Θ)} {f : Θ → 𝒴 → ℝ} {yseq : ℕ → 𝒴}
    {η : Measure Θ → ℝ} {h : (ℕ → ℝ) → ℝ} {hm : ∀ m : ℕ, (Fin m → ℝ) → ℝ}
    (hident : UniformIdentifiableFunctional 𝒢 f yseq η h hm)
    {G : Measure Θ} (hG : G ∈ 𝒢) {Ghat : ℕ → Ω → Measure Θ} (hGhat : ∀ n ω, Ghat n ω ∈ 𝒢)
    (hfin : ∀ (m : ℕ) {δ : ℝ}, 0 < δ →
      Tendsto (fun n : ℕ ↦ P.real {ω | δ ≤
        ‖(fun i : Fin m ↦ mixtureDensity f (Ghat n ω) (yseq i)) -
          (fun i : Fin m ↦ mixtureDensity f G (yseq i))‖}) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ P.real {ω | ε ≤ |η (Ghat n ω) - η G|}) atTop (𝓝 0) := by
  rcases hident with ⟨heval, hcont, hunif⟩
  rcases hunif (ε / 3) (by linarith) with ⟨M, hM⟩
  let v₀ : Fin M → ℝ := fun i ↦ mixtureDensity f G (yseq i)
  rcases Metric.continuousAt_iff.mp (hcont M).continuousAt (ε / 3) (by linarith) with ⟨δ, hδ, hδ_m⟩
  have hsub (n : ℕ) : {ω | ε ≤ |η (Ghat n ω) - η G|} ⊆
      {ω | δ ≤ ‖(fun i : Fin M ↦ mixtureDensity f (Ghat n ω) (yseq i)) - v₀‖} := by
    intro ω hω; rw [Set.mem_ofPred_eq] at hω
    change δ ≤ ‖(fun i : Fin M ↦ mixtureDensity f (Ghat n ω) (yseq i)) - v₀‖
    by_contra hlt; push Not at hlt
    have hhm_lt : |hm M (fun i : Fin M ↦ mixtureDensity f (Ghat n ω) (yseq i)) - hm M v₀| <
        ε / 3 := by simpa [Real.dist_eq] using hδ_m (by rwa [dist_eq_norm])
    have happ1 := hM M le_rfl (Ghat n ω) (hGhat n ω); rw [abs_sub_comm] at happ1
    have happ2 := hM M le_rfl G hG; rw [heval (Ghat n ω) (hGhat n ω), heval G hG] at hω
    have h1 := abs_sub_le (h (fun j ↦ mixtureDensity f (Ghat n ω) (yseq j)))
      (hm M (fun i : Fin M ↦ mixtureDensity f (Ghat n ω) (yseq i)))
      (h (fun j ↦ mixtureDensity f G (yseq j)))
    have h2 := abs_sub_le (hm M (fun i : Fin M ↦ mixtureDensity f (Ghat n ω) (yseq i)))
      (hm M v₀) (h (fun j ↦ mixtureDensity f G (yseq j)))
    linarith [show ε ≤ |h (fun j ↦ mixtureDensity f (Ghat n ω) (yseq j)) -
      h (fun j ↦ mixtureDensity f G (yseq j))| from hω]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hfin M hδ)
    (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono (hsub n))

/-- **Theorem 2 (`\label{th:funct}`, coordinatewise form)**: if
`f_{\hat G_n}(y_j) \xrightarrow{P} f_G(y_j)` for every `j : ℕ`, then
`η(\hat G_n) \xrightarrow{P} η(G)`. -/
theorem tendsto_inProbability_functional_of_tendsto_coord
    {Θ 𝒴 Ω : Type*} [MeasurableSpace Θ] [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {𝒢 : Set (Measure Θ)} {f : Θ → 𝒴 → ℝ} {yseq : ℕ → 𝒴}
    {η : Measure Θ → ℝ} {h : (ℕ → ℝ) → ℝ} {hm : ∀ m : ℕ, (Fin m → ℝ) → ℝ}
    (hident : UniformIdentifiableFunctional 𝒢 f yseq η h hm)
    {G : Measure Θ} (hG : G ∈ 𝒢) {Ghat : ℕ → Ω → Measure Θ} (hGhat : ∀ n ω, Ghat n ω ∈ 𝒢)
    (hcoord : ∀ (j : ℕ) {δ : ℝ}, 0 < δ →
      Tendsto (fun n : ℕ ↦ P.real {ω | δ ≤
        |mixtureDensity f (Ghat n ω) (yseq j) - mixtureDensity f G (yseq j)|}) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ P.real {ω | ε ≤ |η (Ghat n ω) - η G|}) atTop (𝓝 0) := by
  refine tendsto_inProbability_functional_of_tendsto_finiteDim hident hG hGhat (fun m δ hδ ↦ ?_) hε
  have hsub (n : ℕ) : {ω | δ ≤ ‖(fun i : Fin m ↦ mixtureDensity f (Ghat n ω) (yseq i)) -
        (fun i : Fin m ↦ mixtureDensity f G (yseq i))‖} ⊆ ⋃ i : Fin m, {ω | δ ≤
        |mixtureDensity f (Ghat n ω) (yseq i) - mixtureDensity f G (yseq i)|} := by
    intro ω hω; by_contra hnot; rw [Set.mem_iUnion, not_exists] at hnot
    exact not_le_of_gt ((pi_norm_lt_iff hδ).mpr fun i ↦ by
      simpa [Real.norm_eq_abs] using lt_of_not_ge (hnot i)) hω
  have hsum_t : ∀ s : Finset (Fin m), Tendsto (fun n : ℕ ↦ ∑ i ∈ s, P.real {ω | δ ≤
      |mixtureDensity f (Ghat n ω) (yseq i) - mixtureDensity f G (yseq i)|}) atTop (𝓝 0) := by
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simpa [Finset.sum_insert ha] using (hcoord a hδ).add ih
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hsum_t Finset.univ)
    (fun _ ↦ measureReal_nonneg) fun n ↦
      (measureReal_mono (hsub n)).trans (measureReal_iUnion_fintype_le _)
end UniformIdentifiable

/-! ### Section 4.4, Example 5: Binomial and zero-truncated Binomial mixtures -/

section BinomialIdentifiability

/-- Binomial probability mass function $\binom{K}{j} p^j (1 - p)^{K - j}$ for $0 \le j \le K$
and $0$ for $j > K$. -/
@[expose] def binomialKernel (K : ℕ) (p : ℝ) (j : ℕ) : ℝ :=
  if j ≤ K then (Nat.choose K j : ℝ) * p ^ j * (1 - p) ^ (K - j) else 0
lemma binomialKernel_def (K : ℕ) (p : ℝ) : binomialKernel K p =
    fun j ↦ if j ≤ K then (Nat.choose K j : ℝ) * p ^ j * (1 - p) ^ (K - j) else 0 := rfl
@[simp] lemma binomialKernel_apply (K : ℕ) (p : ℝ) (j : ℕ) : binomialKernel K p j =
    if j ≤ K then (Nat.choose K j : ℝ) * p ^ j * (1 - p) ^ (K - j) else 0 := rfl
lemma binomialKernel_of_le {K j : ℕ} (hjK : j ≤ K) (p : ℝ) :
    binomialKernel K p j = (Nat.choose K j : ℝ) * p ^ j * (1 - p) ^ (K - j) :=
  ite_eq_left_iff.mpr fun h ↦ False.elim (h hjK)
lemma binomialKernel_of_not_le {K j : ℕ} (h : ¬ j ≤ K) (p : ℝ) :
    binomialKernel K p j = 0 := ite_eq_right_iff.mpr fun h' ↦ False.elim (h h')
/-- Pointwise nonnegativity of `binomialKernel K p j` for `p ∈ [0, 1]`. -/
lemma binomialKernel_nonneg (K : ℕ) {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (j : ℕ) :
    0 ≤ binomialKernel K p j := by
  by_cases hjK : j ≤ K
  · rw [binomialKernel_of_le hjK]
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp₀ j))
      (pow_nonneg (by linarith) (K - j))
  · rw [binomialKernel_of_not_le hjK]
/-- Total probability mass of `binomialKernel K p` over `j ∈ {0, …, K}` equals `1`. -/
theorem sum_binomialKernel_eq_one (K : ℕ) (p : ℝ) :
    (∑ j ∈ Finset.range (K + 1), binomialKernel K p j) = 1 := by
  calc ∑ j ∈ Finset.range (K + 1), binomialKernel K p j
      = ∑ j ∈ Finset.range (K + 1), p ^ j * (1 - p) ^ (K - j) * (Nat.choose K j : ℝ) :=
          Finset.sum_congr rfl fun j hj ↦ by
            rw [binomialKernel_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]; ring
    _ = (p + (1 - p)) ^ K := (add_pow p (1 - p) K).symm
    _ = 1 := by simp

/-- The `m`-th latent moment $\mu_m(G) = \int p^m\, dG(p)$ of a mixing measure `G` on `ℝ`. -/
@[expose] def latentMoment (m : ℕ) (G : Measure ℝ) : ℝ := ∫ p, p ^ m ∂G
lemma latentMoment_def (m : ℕ) (G : Measure ℝ) : latentMoment m G = ∫ p, p ^ m ∂G := rfl
@[simp] lemma latentMoment_apply (m : ℕ) (G : Measure ℝ) : latentMoment m G = ∫ p, p ^ m ∂G := rfl
lemma latentMoment_dirac (m : ℕ) (p₀ : ℝ) : latentMoment m (Measure.dirac p₀) = p₀ ^ m := by
  simp [latentMoment_apply]
lemma latentMoment_add (m : ℕ) {G₀ G₁ : Measure ℝ}
    (h₀ : Integrable (fun p : ℝ ↦ p ^ m) G₀) (h₁ : Integrable (fun p : ℝ ↦ p ^ m) G₁) :
    latentMoment m (G₀ + G₁) = latentMoment m G₀ + latentMoment m G₁ := integral_add_measure h₀ h₁
lemma latentMoment_ofReal_smul (m : ℕ) {c : ℝ} (hc : 0 ≤ c) (G : Measure ℝ) :
    latentMoment m (ENNReal.ofReal c • G) = c * latentMoment m G := by
  simp [latentMoment_apply, integral_smul_measure, ENNReal.toReal_ofReal hc, smul_eq_mul]
private lemma integrable_pow_of_supported_Icc {G : Measure ℝ} [IsFiniteMeasure G]
    (hsupp : G (Set.Icc (0 : ℝ) 1)ᶜ = 0) (m : ℕ) : Integrable (fun p : ℝ ↦ p ^ m) G :=
  Integrable.of_bound (measurable_id.pow_const m).aestronglyMeasurable 1
    ((ae_iff.mpr hsupp).mono fun p hp ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hp.1 m)]; exact pow_le_one₀ hp.1 hp.2)

private lemma binomialKernel_eq_sum_pow {K j : ℕ} (hjK : j ≤ K) (p : ℝ) :
    binomialKernel K p j = (Nat.choose K j : ℝ) * ∑ m ∈ Finset.Icc j K,
      (Nat.choose (K - j) (m - j) : ℝ) * (-1 : ℝ) ^ (m - j) * p ^ m := by
  rw [binomialKernel_of_le hjK]
  have h1p : (1 - p) ^ (K - j) = ∑ r ∈ Finset.range (K - j + 1),
      (Nat.choose (K - j) r : ℝ) * (-1 : ℝ) ^ r * p ^ r := by
    calc (1 - p) ^ (K - j) = (-p + 1) ^ (K - j) := by ring_nf
      _ = ∑ r ∈ Finset.range (K - j + 1),
            (-p) ^ r * (1 : ℝ) ^ (K - j - r) * (Nat.choose (K - j) r : ℝ) := add_pow _ _ _
      _ = ∑ r ∈ Finset.range (K - j + 1), (Nat.choose (K - j) r : ℝ) * (-1 : ℝ) ^ r * p ^ r :=
          Finset.sum_congr rfl fun r _ ↦ by rw [neg_pow, one_pow, mul_one]; ring
  rw [h1p, mul_assoc, Finset.mul_sum]; congr 1
  refine Finset.sum_bij (fun r _ ↦ j + r)
    (fun r hr ↦ Finset.mem_Icc.mpr ⟨Nat.le_add_right j r, by have := Finset.mem_range.mp hr; omega⟩)
    (fun _ _ _ _ h ↦ Nat.add_left_cancel h)
    (fun m hm ↦ ⟨m - j, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hm; omega),
      Nat.add_sub_of_le (Finset.mem_Icc.mp hm).1⟩)
    (fun r _ ↦ by rw [Nat.add_sub_cancel_left, pow_add]; ring)

/-- **Example 5 (line 576) Binomial mixture density moment expansion**: for $0 \le j \le K$ and any
finite mixing measure `G` supported on `[0, 1]`,
$$f_G(j) = \binom{K}{j} \sum_{m=j}^K \binom{K-j}{m-j} (-1)^{m-j} \mu_m(G).$$ -/
theorem mixtureDensity_binomialKernel_eq_sum_latentMoment {K j : ℕ} (hjK : j ≤ K)
    (G : Measure ℝ) [IsFiniteMeasure G] (hsupp : G (Set.Icc (0 : ℝ) 1)ᶜ = 0) :
    mixtureDensity (binomialKernel K) G j =
      (Nat.choose K j : ℝ) * ∑ m ∈ Finset.Icc j K,
        (Nat.choose (K - j) (m - j) : ℝ) * (-1 : ℝ) ^ (m - j) * latentMoment m G := by
  rw [mixtureDensity_apply]
  simp_rw [binomialKernel_eq_sum_pow hjK]
  rw [integral_const_mul, integral_finsetSum _ fun m _ ↦
    (integrable_pow_of_supported_Icc hsupp m).const_mul _]
  congr 1; refine Finset.sum_congr rfl fun m _ ↦ by rw [integral_const_mul, latentMoment_apply]

private lemma binomial_inversion_pointwise {K m : ℕ} (hmK : m ≤ K) (p : ℝ) :
    (Nat.choose K m : ℝ) * p ^ m =
      ∑ j ∈ Finset.Icc m K, (Nat.choose j m : ℝ) * binomialKernel K p j := by
  have hsum : ∑ j ∈ Finset.Icc m K, (Nat.choose j m : ℝ) * binomialKernel K p j =
      (Nat.choose K m : ℝ) * p ^ m * ∑ r ∈ Finset.range (K - m + 1),
        p ^ r * (1 - p) ^ (K - m - r) * (Nat.choose (K - m) r : ℝ) := by
    rw [Finset.mul_sum]; symm
    refine Finset.sum_bij (fun r _ ↦ m + r)
      (fun r hr ↦ Finset.mem_Icc.mpr ⟨Nat.le_add_right m r,
        by have := Finset.mem_range.mp hr; omega⟩)
      (fun _ _ _ _ h ↦ Nat.add_left_cancel h)
      (fun j hj ↦ ⟨j - m, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega),
        Nat.add_sub_of_le (Finset.mem_Icc.mp hj).1⟩) (fun r hr ↦ ?_)
    have hmr : m + r ≤ K := by have := Finset.mem_range.mp hr; omega
    have hch : (Nat.choose K (m + r) : ℝ) * (Nat.choose (m + r) m : ℝ) =
        (Nat.choose K m : ℝ) * (Nat.choose (K - m) r : ℝ) := by
      exact_mod_cast show Nat.choose K (m + r) * Nat.choose (m + r) m =
          Nat.choose K m * Nat.choose (K - m) r by
        simpa [Nat.add_sub_cancel_left] using Nat.choose_mul (n := K) (Nat.le_add_right m r)
    rw [binomialKernel_of_le hmr, show K - (m + r) = K - m - r by omega, pow_add]
    linear_combination -(p ^ m * p ^ r * (1 - p) ^ (K - m - r)) * hch
  rw [hsum, ← add_pow p (1 - p) (K - m)]; simp

/-- **Example 5 (line 576) Binomial moment inversion**: for $0 \le m \le K$ and any finite
mixing measure `G` supported on `[0, 1]`,
$$\mu_m(G) = \sum_{j=m}^K \frac{\binom{j}{m}}{\binom{K}{m}} f_G(j).$$ -/
theorem latentMoment_eq_sum_mixtureDensity_binomialKernel {K m : ℕ} (hmK : m ≤ K)
    (G : Measure ℝ) [IsFiniteMeasure G] (hsupp : G (Set.Icc (0 : ℝ) 1)ᶜ = 0) :
    latentMoment m G = ∑ j ∈ Finset.Icc m K,
      ((Nat.choose j m : ℝ) / (Nat.choose K m : ℝ)) * mixtureDensity (binomialKernel K) G j := by
  have hch_pos : (0 : ℝ) < Nat.choose K m := Nat.cast_pos.mpr (Nat.choose_pos hmK)
  have hint_j : ∀ j ∈ Finset.Icc m K,
      Integrable (fun p : ℝ ↦ (Nat.choose j m : ℝ) * binomialKernel K p j) G := fun j hj ↦ by
    have hjK := (Finset.mem_Icc.mp hj).2
    refine Integrable.of_bound (by simp only [binomialKernel_of_le hjK]; fun_prop :
        Measurable fun p : ℝ ↦ (Nat.choose j m : ℝ) * binomialKernel K p j).aestronglyMeasurable
      ((Nat.choose j m : ℝ) * (Nat.choose K j : ℝ)) ((ae_iff.mpr hsupp).mono fun p hp ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (binomialKernel_nonneg K hp.1 hp.2 j)), binomialKernel_of_le hjK]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have hprod : p ^ j * (1 - p) ^ (K - j) ≤ 1 :=
      (mul_le_mul (pow_le_one₀ hp.1 hp.2) (pow_le_one₀ (by linarith [hp.2]) (by linarith [hp.1]))
        (pow_nonneg (by linarith [hp.2]) _) zero_le_one).trans_eq (mul_one _)
    nlinarith [show (0 : ℝ) ≤ (Nat.choose K j : ℝ) by positivity]
  have hmul : (Nat.choose K m : ℝ) * latentMoment m G =
      ∑ j ∈ Finset.Icc m K, (Nat.choose j m : ℝ) * mixtureDensity (binomialKernel K) G j := by
    rw [latentMoment_apply, ← integral_const_mul,
      integral_congr_ae (ae_of_all _ fun p ↦ binomial_inversion_pointwise hmK p),
      integral_finsetSum _ hint_j]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [integral_const_mul, mixtureDensity_apply]
  refine mul_left_cancel₀ hch_pos.ne' (hmul.trans ?_)
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by field_simp [hch_pos.ne']

/-- Non-degenerate witness instantiating `UniformIdentifiableFunctional` for the Binomial(`K`)
mixture latent mean `latentMoment 1` (`K ≥ 1`) over all probability measures on `[0, 1]`. -/
theorem uniformIdentifiableFunctional_binomial_latentMoment_one {K : ℕ} (hK : 1 ≤ K) :
    ∃ (h : (ℕ → ℝ) → ℝ) (hm : ∀ m : ℕ, (Fin m → ℝ) → ℝ),
      UniformIdentifiableFunctional
        {G : Measure ℝ | IsProbabilityMeasure G ∧ G (Set.Icc (0 : ℝ) 1)ᶜ = 0}
        (binomialKernel K) id (latentMoment 1) h hm := by
  let h : (ℕ → ℝ) → ℝ := fun p ↦ ∑ j ∈ Finset.range (K + 1), ((j : ℝ) / (K : ℝ)) * p j
  let hm : ∀ m : ℕ, (Fin m → ℝ) → ℝ := fun m v ↦
    ∑ j : Fin m, if j.val ≤ K then ((j.val : ℝ) / (K : ℝ)) * v j else 0
  refine ⟨h, hm, ?_, fun m ↦ ?_, fun ε hε ↦ ⟨K + 1, fun m hmK G _ ↦ ?_⟩⟩
  · intro G ⟨_, hsupp⟩
    rw [latentMoment_eq_sum_mixtureDensity_binomialKernel hK G hsupp]
    have hsplit : Finset.range (K + 1) = insert 0 (Finset.Icc 1 K) := by
      ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    have h0 : (0 : ℕ) ∉ Finset.Icc 1 K := by simp
    simp only [h, hsplit, Finset.sum_insert h0, Nat.cast_zero, zero_div, zero_mul, zero_add, id_eq]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [Nat.choose_one_right]
  · refine continuous_finsetSum _ fun j _ ↦ ?_
    split_ifs
    · exact continuous_const.mul (continuous_apply j)
    · exact continuous_const
  · have heq : hm m (fun i : Fin m ↦ mixtureDensity (binomialKernel K) G (id i)) =
        h (fun j ↦ mixtureDensity (binomialKernel K) G (id j)) := by
      simp only [hm, h, id_eq]; rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun j _ ↦ j.val)
        (fun j hj ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hj).2))
        (fun _ _ _ _ hab ↦ Fin.ext hab)
        (fun j hj ↦ have hjK := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj);
          ⟨⟨j, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjK⟩, rfl⟩)
        (fun _ _ ↦ rfl)
    rw [heq, sub_self, abs_zero]; exact hε

/-- **Example 5 (`\eqref{580}`) Binomial SPMLE characterization**: if `Ghat` is an SPMLE over a
class `𝒢` for `binomialKernel K` and observations `Y : Fin n → ℕ` with `∀ i, Y i ≤ K`, then any
`G ∈ 𝒢` satisfying $\mathbb{E}_G[p^{Y_i}(1 - p)^{K - Y_i}] =
\mathbb{E}_{\hat G}[p^{Y_i}(1 - p)^{K - Y_i}]$ for all `i` is also an SPMLE. -/
theorem binomial_spmle_characterization {K n : ℕ} {𝒢 : Set (Measure ℝ)} {Y : Fin n → ℕ}
    (hY : ∀ i, Y i ≤ K) {Ghat G : Measure ℝ}
    (hspmle : IsSPMLE 𝒢 (binomialKernel K) Y Ghat) (hG : G ∈ 𝒢)
    (hmom : ∀ i : Fin n, ∫ p, p ^ (Y i) * (1 - p) ^ (K - Y i) ∂G =
      ∫ p, p ^ (Y i) * (1 - p) ^ (K - Y i) ∂Ghat) :
    IsSPMLE 𝒢 (binomialKernel K) Y G := by
  have hdens : ∀ i : Fin n,
      mixtureDensity (binomialKernel K) G (Y i) = mixtureDensity (binomialKernel K) Ghat (Y i) := by
    intro i; simp only [mixtureDensity_apply, binomialKernel_of_le (hY i)]
    have hmul : ∀ H : Measure ℝ,
        ∫ p, (Nat.choose K (Y i) : ℝ) * p ^ (Y i) * (1 - p) ^ (K - Y i) ∂H =
          (Nat.choose K (Y i) : ℝ) * ∫ p, p ^ (Y i) * (1 - p) ^ (K - Y i) ∂H := fun H ↦ by
      rw [← integral_const_mul]; exact integral_congr_ae (ae_of_all _ fun p ↦ by ring)
    rw [hmul G, hmul Ghat, hmom i]
  rcases hspmle with ⟨_, hnn, hmax⟩
  refine ⟨hG, fun i ↦ by rw [hdens i]; exact hnn i, fun G' hG' hG'nn ↦ ?_⟩
  have hlik_eq : sampleLik (binomialKernel K) Y G = sampleLik (binomialKernel K) Y Ghat := by
    simp only [sampleLik_apply, hdens]
  rw [hlik_eq]; exact hmax G' hG' hG'nn

/-- **Example 5 (line 585, first half)**: for $K = 3$, if both $2$ and $3$ appear among the
observations `Y : Fin n → ℕ` and `G₁, G₂` are positive-likelihood SPMLEs over the probability
measures supported on `[0, 1]`, then $\mu_2(G_1) = \mu_2(G_2)$ and $\mu_3(G_1) = \mu_3(G_2)$. -/
theorem binomial_k3_moment23_eq_of_isSPMLE {n : ℕ} {Y : Fin n → ℕ}
    (h2 : ∃ i : Fin n, Y i = 2) (h3 : ∃ i : Fin n, Y i = 3)
    {G₁ G₂ : Measure ℝ}
    (hspmle₁ : IsSPMLE {G : Measure ℝ | IsProbabilityMeasure G ∧ G (Set.Icc 0 1)ᶜ = 0}
      (binomialKernel 3) Y G₁)
    (hspmle₂ : IsSPMLE {G : Measure ℝ | IsProbabilityMeasure G ∧ G (Set.Icc 0 1)ᶜ = 0}
      (binomialKernel 3) Y G₂)
    (hpos : 0 < sampleLik (binomialKernel 3) Y G₁) :
    latentMoment 2 G₁ = latentMoment 2 G₂ ∧ latentMoment 3 G₁ = latentMoment 3 G₂ := by
  let 𝒢 : Set (Measure ℝ) := {G : Measure ℝ | IsProbabilityMeasure G ∧ G (Set.Icc 0 1)ᶜ = 0}
  have hconv : IsMeasureConvex 𝒢 := fun G₀ G₁' hG₀ hG₁' a b hab ↦
    ⟨isMeasureConvex_setOf_isProbabilityMeasure hG₀.1 hG₁'.1 hab, by simp [hG₀.2, hG₁'.2]⟩
  have hint_binom : ∀ (G : Measure ℝ) [IsFiniteMeasure G], G (Set.Icc (0 : ℝ) 1)ᶜ = 0 →
      ∀ j : ℕ, Integrable (fun p : ℝ ↦ binomialKernel 3 p j) G := by
    intro G _ hG_supp j; by_cases hj : j ≤ 3
    · refine Integrable.of_bound (by
        simp only [binomialKernel_of_le hj]; fun_prop : Measurable fun p ↦
          binomialKernel 3 p j).aestronglyMeasurable (Nat.choose 3 j : ℝ) ?_
      filter_upwards [ae_iff.mpr hG_supp] with p hp
      rw [Real.norm_eq_abs, abs_of_nonneg (binomialKernel_nonneg 3 hp.1 hp.2 j),
        binomialKernel_of_le hj]
      have hprod : p ^ j * (1 - p) ^ (3 - j) ≤ 1 :=
        (mul_le_mul (pow_le_one₀ hp.1 hp.2) (pow_le_one₀ (by linarith [hp.2]) (by linarith [hp.1]))
          (pow_nonneg (by linarith [hp.2]) _) zero_le_one).trans_eq (mul_one _)
      nlinarith [show (0 : ℝ) ≤ (Nat.choose 3 j : ℝ) by positivity]
    · simp [hj]
  have := hspmle₁.1.1; have := hspmle₂.1.1
  have heq_obs := mixtureDensity_eq_of_isSPMLE hconv hspmle₁ hspmle₂ hpos
    (fun i ↦ hint_binom G₁ hspmle₁.1.2 (Y i)) (fun i ↦ hint_binom G₂ hspmle₂.1.2 (Y i))
  rcases h2 with ⟨i₂, hi₂⟩; rcases h3 with ⟨i₃, hi₃⟩
  have hf2 : mixtureDensity (binomialKernel 3) G₁ 2 = mixtureDensity (binomialKernel 3) G₂ 2 := by
    simpa [hi₂] using heq_obs i₂
  have hf3 : mixtureDensity (binomialKernel 3) G₁ 3 = mixtureDensity (binomialKernel 3) G₂ 3 := by
    simpa [hi₃] using heq_obs i₃
  rw [latentMoment_eq_sum_mixtureDensity_binomialKernel (by decide : 2 ≤ 3) G₁ hspmle₁.1.2,
    latentMoment_eq_sum_mixtureDensity_binomialKernel (by decide : 2 ≤ 3) G₂ hspmle₂.1.2,
    latentMoment_eq_sum_mixtureDensity_binomialKernel (by decide : 3 ≤ 3) G₁ hspmle₁.1.2,
    latentMoment_eq_sum_mixtureDensity_binomialKernel (by decide : 3 ≤ 3) G₂ hspmle₂.1.2]
  simp only [show Finset.Icc 2 3 = {2, 3} by decide, Finset.Icc_self,
    Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3} : Finset ℕ)), Finset.sum_singleton, hf2, hf3,
    and_self]

private lemma latentMoment_two_dirac {w₁ w₂ : ℝ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂)
    (p₁ p₂ : ℝ) (m : ℕ) :
    latentMoment m (ENNReal.ofReal w₁ • Measure.dirac p₁ + ENNReal.ofReal w₂ • Measure.dirac p₂) =
      w₁ * p₁ ^ m + w₂ * p₂ ^ m := by
  have hi : ∀ w p, Integrable (fun x : ℝ ↦ x ^ m) (ENNReal.ofReal w • Measure.dirac p) :=
    fun _ _ ↦ (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
  rw [latentMoment_add m (hi w₁ p₁) (hi w₂ p₂), latentMoment_ofReal_smul m hw₁,
    latentMoment_ofReal_smul m hw₂, latentMoment_dirac, latentMoment_dirac]
private lemma latentMoment_four_dirac {w₁ w₂ w₃ w₄ : ℝ}
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw₃ : 0 ≤ w₃) (hw₄ : 0 ≤ w₄)
    (p₁ p₂ p₃ p₄ : ℝ) (m : ℕ) :
    latentMoment m
      (ENNReal.ofReal w₁ • Measure.dirac p₁ + ENNReal.ofReal w₂ • Measure.dirac p₂ +
       ENNReal.ofReal w₃ • Measure.dirac p₃ + ENNReal.ofReal w₄ • Measure.dirac p₄) =
      w₁ * p₁ ^ m + w₂ * p₂ ^ m + w₃ * p₃ ^ m + w₄ * p₄ ^ m := by
  have hi : ∀ w p, Integrable (fun x : ℝ ↦ x ^ m) (ENNReal.ofReal w • Measure.dirac p) :=
    fun _ _ ↦ (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
  rw [latentMoment_add m (((hi w₁ p₁).add_measure (hi w₂ p₂)).add_measure (hi w₃ p₃)) (hi w₄ p₄),
    latentMoment_add m ((hi w₁ p₁).add_measure (hi w₂ p₂)) (hi w₃ p₃),
    latentMoment_two_dirac hw₁ hw₂ p₁ p₂ m, latentMoment_ofReal_smul m hw₃,
    latentMoment_ofReal_smul m hw₄, latentMoment_dirac, latentMoment_dirac]

/-- First two-point mixing distribution $G_1 = \frac{1}{2}\delta_0 + \frac{1}{2}\delta_{2/3}$
for the $K = 3$ Binomial non-identifiability counterexample (Example 5, line 585). -/
@[expose] def binomialK3WitnessG1 : Measure ℝ :=
  ENNReal.ofReal (1 / 2) • Measure.dirac 0 + ENNReal.ofReal (1 / 2) • Measure.dirac (2 / 3)
/-- Second four-point mixing distribution
$G_2 = \frac{8}{27}\delta_0 + \frac{1}{3}\delta_{1/3} + \frac{1}{3}\delta_{2/3} +
\frac{1}{27}\delta_1$ for the $K = 3$ Binomial non-identifiability counterexample (Example 5,
line 585). -/
@[expose] def binomialK3WitnessG2 : Measure ℝ :=
  ENNReal.ofReal (8 / 27) • Measure.dirac 0 + ENNReal.ofReal (1 / 3) • Measure.dirac (1 / 3) +
  ENNReal.ofReal (1 / 3) • Measure.dirac (2 / 3) + ENNReal.ofReal (1 / 27) • Measure.dirac 1

/-- **Example 5 (line 585, second half)**: for $K = 3$, the explicit probability measures
$G_1 = \frac{1}{2}\delta_0 + \frac{1}{2}\delta_{2/3}$ and
$G_2 = \frac{8}{27}\delta_0 + \frac{1}{3}\delta_{1/3} + \frac{1}{3}\delta_{2/3} +
\frac{1}{27}\delta_1$ on `[0, 1]` have identical mixture densities on `{2, 3}` (and hence equal
likelihoods and shared SPMLE status on any sample supported on `{2, 3}`) and equal second and
third moments ($\mu_2 = 2/9$, $\mu_3 = 4/27$), yet distinct means
$\mu_1(G_1) = 1/3 \ne 10/27 = \mu_1(G_2)$. -/
theorem binomial_k3_same_lik_23_diff_mean :
    let G₁ : Measure ℝ := binomialK3WitnessG1
    let G₂ : Measure ℝ := binomialK3WitnessG2
    IsProbabilityMeasure G₁ ∧ G₁ (Set.Icc 0 1)ᶜ = 0 ∧
    IsProbabilityMeasure G₂ ∧ G₂ (Set.Icc 0 1)ᶜ = 0 ∧
    (∀ y ∈ ({2, 3} : Set ℕ),
      mixtureDensity (binomialKernel 3) G₁ y = mixtureDensity (binomialKernel 3) G₂ y) ∧
    latentMoment 2 G₁ = latentMoment 2 G₂ ∧
    latentMoment 3 G₁ = latentMoment 3 G₂ ∧
    latentMoment 1 G₁ ≠ latentMoment 1 G₂ := by
  dsimp only
  have hds : ∀ {p : ℝ}, 0 ≤ p → p ≤ 1 → (Measure.dirac p) (Set.Icc (0 : ℝ) 1)ᶜ = 0 :=
    fun hp₀ hp₁ ↦ by simp [Measure.dirac_apply', hp₀, hp₁]
  have hG₁_prob : IsProbabilityMeasure binomialK3WitnessG1 := ⟨by
    simp only [binomialK3WitnessG1, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num), show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num,
      ENNReal.ofReal_one]⟩
  have hG₁_supp : binomialK3WitnessG1 (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
    simp [binomialK3WitnessG1, @hds 0 le_rfl zero_le_one, @hds (2 / 3) (by norm_num) (by norm_num)]
  have hG₂_prob : IsProbabilityMeasure binomialK3WitnessG2 := ⟨by
    simp only [binomialK3WitnessG2, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num),
      show (8 / 27 : ℝ) + 1 / 3 + 1 / 3 + 1 / 27 = 1 by norm_num, ENNReal.ofReal_one]⟩
  have hG₂_supp : binomialK3WitnessG2 (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
    simp only [binomialK3WitnessG2, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul, @hds 0 le_rfl zero_le_one, @hds (1 / 3) (by norm_num) (by norm_num),
      @hds (2 / 3) (by norm_num) (by norm_num), @hds 1 zero_le_one le_rfl, mul_zero, add_zero]
  have hmom₁ (m : ℕ) := latentMoment_two_dirac (w₁ := 1 / 2) (w₂ := 1 / 2)
    (by norm_num) (by norm_num) 0 (2 / 3) m
  have hmom₂ (m : ℕ) := latentMoment_four_dirac (w₁ := 8 / 27) (w₂ := 1 / 3) (w₃ := 1 / 3)
    (w₄ := 1 / 27) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 0 (1 / 3) (2 / 3) 1 m
  have hm2 : latentMoment 2 binomialK3WitnessG1 = latentMoment 2 binomialK3WitnessG2 := by
    rw [binomialK3WitnessG1, binomialK3WitnessG2, hmom₁ 2, hmom₂ 2]; norm_num
  have hm3 : latentMoment 3 binomialK3WitnessG1 = latentMoment 3 binomialK3WitnessG2 := by
    rw [binomialK3WitnessG1, binomialK3WitnessG2, hmom₁ 3, hmom₂ 3]; norm_num
  have hdens : ∀ y ∈ ({2, 3} : Set ℕ),
      mixtureDensity (binomialKernel 3) binomialK3WitnessG1 y =
        mixtureDensity (binomialKernel 3) binomialK3WitnessG2 y := by
    rintro y (rfl | rfl)
    · rw [mixtureDensity_binomialKernel_eq_sum_latentMoment (by decide : 2 ≤ 3) _ hG₁_supp,
        mixtureDensity_binomialKernel_eq_sum_latentMoment (by decide : 2 ≤ 3) _ hG₂_supp,
        show Finset.Icc 2 3 = {2, 3} by decide, Finset.sum_insert (by decide), Finset.sum_singleton,
        Finset.sum_insert (by decide), Finset.sum_singleton, hm2, hm3]
    · rw [mixtureDensity_binomialKernel_eq_sum_latentMoment (by decide : 3 ≤ 3) _ hG₁_supp,
        mixtureDensity_binomialKernel_eq_sum_latentMoment (by decide : 3 ≤ 3) _ hG₂_supp,
        show Finset.Icc 3 3 = {3} by decide, Finset.sum_singleton, Finset.sum_singleton, hm3]
  exact ⟨hG₁_prob, hG₁_supp, hG₂_prob, hG₂_supp, hdens, hm2, hm3,
    by rw [binomialK3WitnessG1, binomialK3WitnessG2, hmom₁ 1, hmom₂ 1]; norm_num⟩

/-- **Example 5 (`\eqref{589}`) zero-truncated Binomial conditional density**: for $1 \le j \le K$
and any probability measure `G` supported on `[0, 1]`,
$$\frac{f_G(j)}{1 - f_G(0)} =
\frac{\binom{K}{j} \sum_{m=j}^K \binom{K-j}{m-j} (-1)^{m-j} \mu_m(G)}
{\sum_{m=1}^K (-1)^{m-1} \binom{K}{m} \mu_m(G)}.$$ -/
theorem truncated_binomial_density_eq {K j : ℕ} (hj : 1 ≤ j) (hjK : j ≤ K)
    (G : Measure ℝ) [IsProbabilityMeasure G] (hsupp : G (Set.Icc (0 : ℝ) 1)ᶜ = 0) :
    mixtureDensity (binomialKernel K) G j / (1 - mixtureDensity (binomialKernel K) G 0) =
      ((Nat.choose K j : ℝ) * ∑ m ∈ Finset.Icc j K,
        (Nat.choose (K - j) (m - j) : ℝ) * (-1 : ℝ) ^ (m - j) * latentMoment m G) /
      (∑ m ∈ Finset.Icc 1 K, (-1 : ℝ) ^ (m - 1) * (Nat.choose K m : ℝ) * latentMoment m G) := by
  have hf0 : mixtureDensity (binomialKernel K) G 0 =
      1 - ∑ m ∈ Finset.Icc 1 K, (-1 : ℝ) ^ (m - 1) * (Nat.choose K m : ℝ) * latentMoment m G := by
    rw [mixtureDensity_binomialKernel_eq_sum_latentMoment (Nat.zero_le K) G hsupp,
      show Finset.Icc 0 K = insert 0 (Finset.Icc 1 K) by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega, Finset.sum_insert (by simp)]
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, pow_zero, mul_one,
      show latentMoment 0 G = 1 by simp [latentMoment_apply]]
    have hneg : ∀ m ∈ Finset.Icc 1 K, (Nat.choose K m : ℝ) * (-1 : ℝ) ^ m * latentMoment m G =
        -((-1 : ℝ) ^ (m - 1) * (Nat.choose K m : ℝ) * latentMoment m G) := fun m hm ↦ by
      have hm1 := (Finset.mem_Icc.mp hm).1
      rw [show (-1 : ℝ) ^ m = -((-1 : ℝ) ^ (m - 1)) by
        conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]; ring]; ring
    rw [Finset.sum_congr rfl hneg, Finset.sum_neg_distrib]; ring
  rw [mixtureDensity_binomialKernel_eq_sum_latentMoment hjK G hsupp, hf0]; ring

/-- **Example 5 (line 591) zero-truncated Binomial moment-ratio recovery**: for $1 \le m \le K$,
the normalized moment ratio $\mu_m(G) / \mu_1(G)$ is expressed directly in terms of the
zero-truncated Binomial probabilities $f_G(j) / (1 - f_G(0))$ ($1 \le j \le K$). -/
theorem truncated_binomial_moment_ratio_eq {K m : ℕ} (hm : 1 ≤ m) (hmK : m ≤ K)
    (G : Measure ℝ) [IsProbabilityMeasure G] (hsupp : G (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    (h1 : 1 - mixtureDensity (binomialKernel K) G 0 ≠ 0) :
    latentMoment m G / latentMoment 1 G =
      (∑ j ∈ Finset.Icc m K, ((Nat.choose j m : ℝ) / (Nat.choose K m : ℝ)) *
        (mixtureDensity (binomialKernel K) G j / (1 - mixtureDensity (binomialKernel K) G 0))) /
      (∑ j ∈ Finset.Icc 1 K, ((j : ℝ) / (K : ℝ)) *
        (mixtureDensity (binomialKernel K) G j / (1 - mixtureDensity (binomialKernel K) G 0))) := by
  have hnum : (∑ j ∈ Finset.Icc m K, ((Nat.choose j m : ℝ) / (Nat.choose K m : ℝ)) *
      (mixtureDensity (binomialKernel K) G j / (1 - mixtureDensity (binomialKernel K) G 0))) =
      latentMoment m G / (1 - mixtureDensity (binomialKernel K) G 0) := by
    rw [latentMoment_eq_sum_mixtureDensity_binomialKernel hmK G hsupp, Finset.sum_div]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hden : (∑ j ∈ Finset.Icc 1 K, ((j : ℝ) / (K : ℝ)) *
      (mixtureDensity (binomialKernel K) G j / (1 - mixtureDensity (binomialKernel K) G 0))) =
      latentMoment 1 G / (1 - mixtureDensity (binomialKernel K) G 0) := by
    rw [latentMoment_eq_sum_mixtureDensity_binomialKernel (hm.trans hmK) G hsupp, Finset.sum_div]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp only [Nat.choose_one_right]; ring
  rw [hnum, hden, div_div_div_cancel_right₀ h1]
end BinomialIdentifiability

/-! ### Section 4.4, Examples 6 & 7: Poisson and zero-truncated Poisson mixtures -/

section PoissonIdentifiability

/-- Poisson probability mass function $e^{-\lambda} \lambda^j / j!$ for `lam : ℝ` and `j : ℕ`. -/
@[expose] def poissonPmf (lam : ℝ) (j : ℕ) : ℝ := Real.exp (-lam) * lam ^ j / (j.factorial : ℝ)
lemma poissonPmf_def (lam : ℝ) :
    poissonPmf lam = fun j ↦ Real.exp (-lam) * lam ^ j / (j.factorial : ℝ) := rfl
@[simp] lemma poissonPmf_apply (lam : ℝ) (j : ℕ) :
    poissonPmf lam j = Real.exp (-lam) * lam ^ j / (j.factorial : ℝ) := rfl
lemma poissonPmf_nonneg {lam : ℝ} (hlam : 0 ≤ lam) (j : ℕ) : 0 ≤ poissonPmf lam j :=
  div_nonneg (mul_nonneg (Real.exp_nonneg _) (pow_nonneg hlam j)) (Nat.cast_nonneg _)

/-- **Example 6 (line 603) Poisson factorial moment identity**:
$j!\, f_G(j) = \int \lambda^j e^{-\lambda}\, dG(\lambda)$. -/
theorem poisson_moment_eq_factorial_mul (G : Measure ℝ) (j : ℕ) :
    (j.factorial : ℝ) * mixtureDensity poissonPmf G j = ∫ lam, lam ^ j * Real.exp (-lam) ∂G := by
  rw [mixtureDensity_apply, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun _ ↦ ?_)
  have hj_ne : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  simp only [poissonPmf_apply]; field_simp [hj_ne]

/-- **Example 6 (`\eqref{599}`) Poisson SPMLE characterization**: if `Ghat` is an SPMLE over a
class `𝒢` for `poissonPmf` and observations `Y : Fin n → ℕ`, then any `G ∈ 𝒢` matching
$\int \lambda^{Y_i} e^{-\lambda}\, dG(\lambda) = \int \lambda^{Y_i} e^{-\lambda}\, d\hat G(\lambda)$
for all `i` is also an SPMLE. -/
theorem poisson_spmle_characterization {n : ℕ} {𝒢 : Set (Measure ℝ)} {Y : Fin n → ℕ}
    {Ghat G : Measure ℝ} (hspmle : IsSPMLE 𝒢 poissonPmf Y Ghat) (hG : G ∈ 𝒢)
    (hmom : ∀ i : Fin n, ∫ lam, lam ^ (Y i) * Real.exp (-lam) ∂G =
      ∫ lam, lam ^ (Y i) * Real.exp (-lam) ∂Ghat) : IsSPMLE 𝒢 poissonPmf Y G := by
  have hdens : ∀ i : Fin n, mixtureDensity poissonPmf G (Y i) =
      mixtureDensity poissonPmf Ghat (Y i) := fun i ↦ by
    have h1 := poisson_moment_eq_factorial_mul G (Y i)
    rw [hmom i, ← poisson_moment_eq_factorial_mul Ghat (Y i)] at h1
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) h1
  rcases hspmle with ⟨_, hnn, hmax⟩
  refine ⟨hG, fun i ↦ by rw [hdens i]; exact hnn i, fun G' hG' hG'nn ↦ ?_⟩
  rw [show sampleLik poissonPmf Y G = sampleLik poissonPmf Y Ghat by
    simp only [sampleLik_apply, hdens]]; exact hmax G' hG' hG'nn

/-- Zero-truncated Poisson conditional probability mass function $f_G(j) / (1 - f_G(0))$. -/
@[expose] def truncatedPoissonDensity (G : Measure ℝ) (j : ℕ) : ℝ :=
  mixtureDensity poissonPmf G j / (1 - mixtureDensity poissonPmf G 0)
lemma truncatedPoissonDensity_def (G : Measure ℝ) : truncatedPoissonDensity G =
    fun j ↦ mixtureDensity poissonPmf G j / (1 - mixtureDensity poissonPmf G 0) := rfl
@[simp] lemma truncatedPoissonDensity_apply (G : Measure ℝ) (j : ℕ) : truncatedPoissonDensity G j =
    mixtureDensity poissonPmf G j / (1 - mixtureDensity poissonPmf G 0) := rfl
/-- Directly estimable zero-truncated Poisson moment functional
$h_j(G) = \int \lambda^j e^{-\lambda}\, dG(\lambda) / (1 - \int e^{-\lambda}\, dG(\lambda))$
(line 612). -/
@[expose] def truncatedPoissonMomentRatio (G : Measure ℝ) (j : ℕ) : ℝ :=
  (∫ lam, lam ^ j * Real.exp (-lam) ∂G) / (1 - ∫ lam, Real.exp (-lam) ∂G)
lemma truncatedPoissonMomentRatio_def (G : Measure ℝ) : truncatedPoissonMomentRatio G =
    fun j ↦ (∫ lam, lam ^ j * Real.exp (-lam) ∂G) / (1 - ∫ lam, Real.exp (-lam) ∂G) := rfl
@[simp] lemma truncatedPoissonMomentRatio_apply (G : Measure ℝ) (j : ℕ) :
    truncatedPoissonMomentRatio G j =
      (∫ lam, lam ^ j * Real.exp (-lam) ∂G) / (1 - ∫ lam, Real.exp (-lam) ∂G) := rfl

/-- **Example 7 (`\eqref{609}` & line 612)**: zero-truncated Poisson density and moment ratio
identities $f_G^+(j) = \frac{\int \lambda^j e^{-\lambda}\, dG(\lambda)}{j!(1 - \int e^{-\lambda}\,
dG(\lambda))}$ and $h_j(G) = j!\, f_G^+(j)$. -/
theorem truncatedPoisson_moment_eq (G : Measure ℝ) (j : ℕ) :
    truncatedPoissonDensity G j =
      (∫ lam, lam ^ j * Real.exp (-lam) ∂G) /
        ((j.factorial : ℝ) * (1 - ∫ lam, Real.exp (-lam) ∂G)) ∧
    truncatedPoissonMomentRatio G j = (j.factorial : ℝ) * truncatedPoissonDensity G j := by
  have hj_ne : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hf0 : mixtureDensity poissonPmf G 0 = ∫ lam, Real.exp (-lam) ∂G := by
    simp [mixtureDensity_apply, poissonPmf_apply]
  have hfj : mixtureDensity poissonPmf G j =
      (∫ lam, lam ^ j * Real.exp (-lam) ∂G) / (j.factorial : ℝ) := by
    rw [eq_div_iff hj_ne, mul_comm, poisson_moment_eq_factorial_mul]
  exact ⟨by rw [truncatedPoissonDensity_apply, hfj, hf0, div_div],
    by rw [truncatedPoissonMomentRatio_apply, truncatedPoissonDensity_apply, hfj, hf0]
       field_simp [hj_ne]⟩

/-- **Example 7 (`\eqref{615}`)**: zero-probability odds identity
$\frac{\int e^{-\lambda}\, dG(\lambda)}{1 - \int e^{-\lambda}\, dG(\lambda)} =
\frac{f_G(0)}{1 - f_G(0)}$. -/
theorem truncatedPoisson_ratio_eq (G : Measure ℝ) :
    (∫ lam, Real.exp (-lam) ∂G) / (1 - ∫ lam, Real.exp (-lam) ∂G) =
      mixtureDensity poissonPmf G 0 / (1 - mixtureDensity poissonPmf G 0) := by
  simp [mixtureDensity_apply, poissonPmf_apply]
/-- **Example 7 (`\eqref{619}`)**: exact recovery of $f_G(0)$ from the odds ratio
$R = f_G(0) / (1 - f_G(0))$ via $R / (1 + R) = f_G(0)$. -/
theorem truncatedPoisson_zero_prob_recovery {p₀ : ℝ} (h1 : 1 - p₀ ≠ 0) :
    (p₀ / (1 - p₀)) / (1 + p₀ / (1 - p₀)) = p₀ := by
  rw [show 1 + p₀ / (1 - p₀) = 1 / (1 - p₀) by field_simp [h1]; ring]; field_simp [h1]
end PoissonIdentifiability

/-! ### Section 4.4, Examples 8 & 9: Employment model & Laguerre Hilbert-basis approximation -/

section LaguerreEmploymentModel

/-- Size-weighted positive-stratum marginal $\tilde f_G(k) = \sum_{x=0}^k \frac{x}{k} f_G(x, k)$
in the Poisson–Binomial employment model (`\label{ex:poest}`, line 632). -/
@[expose] def weightedMarginal (G : Measure (ℝ × ℝ)) (k : ℕ) : ℝ :=
  ∑ x ∈ Finset.range (k + 1), ((x : ℝ) / (k : ℝ)) * mixtureDensity poissonStrataKernel G (x, k)
lemma weightedMarginal_def (G : Measure (ℝ × ℝ)) : weightedMarginal G = fun k ↦
    ∑ x ∈ Finset.range (k + 1), ((x : ℝ) / (k : ℝ)) * mixtureDensity poissonStrataKernel G (x, k) :=
  rfl
@[simp] lemma weightedMarginal_apply (G : Measure (ℝ × ℝ)) (k : ℕ) : weightedMarginal G k =
    ∑ x ∈ Finset.range (k + 1), ((x : ℝ) / (k : ℝ)) * mixtureDensity poissonStrataKernel G (x, k) :=
  rfl
/-- **Example 8 (`\eqref{634}`)**: for $k \ge 1$,
$\tilde f_G(k) = \int p \frac{\lambda^k}{k!} e^{-\lambda}\, dG(\lambda, p)$. -/
theorem weightedMarginal_eq_integral (G : Measure (ℝ × ℝ)) {k : ℕ} (hk : 1 ≤ k)
    (hint : ∀ x ∈ Finset.range (k + 1),
      Integrable (fun θ : ℝ × ℝ ↦ poissonStrataKernel θ (x, k)) G) :
    weightedMarginal G k =
      ∫ θ : ℝ × ℝ, θ.2 * (θ.1 ^ k / (k.factorial : ℝ)) * Real.exp (-θ.1) ∂G := by
  simp_rw [weightedMarginal_apply, mixtureDensity_apply, ← integral_const_mul]
  rw [← integral_finsetSum _ fun x hx ↦ (hint x hx).const_mul ((x : ℝ) / (k : ℝ))]
  refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_); dsimp only
  rw [sum_div_mul_poissonStrataKernel θ hk]; ring
private lemma pow_mul_exp_neg_le_factorial {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    x ^ k * Real.exp (-x) ≤ (k.factorial : ℝ) := by
  have hk_pos : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have h2 : x ^ k ≤ (k.factorial : ℝ) * Real.exp x := by
    linarith [(div_le_iff₀ hk_pos).mp (Real.pow_div_factorial_le_exp x hx k),
      mul_comm (Real.exp x) (k.factorial : ℝ)]
  exact (mul_le_mul_of_nonneg_right h2 (Real.exp_nonneg _)).trans_eq
    (by rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one])
private lemma summable_ite_poisson_weighted (θ : ℝ × ℝ) :
    Summable fun k : ℕ ↦
      if 1 ≤ k then θ.2 * (θ.1 ^ k / (k.factorial : ℝ)) * Real.exp (-θ.1) else 0 := by
  have hsumm0 : Summable fun k : ℕ ↦ θ.2 * (θ.1 ^ k / (k.factorial : ℝ)) * Real.exp (-θ.1) := by
    simpa [mul_assoc, mul_left_comm, mul_comm] using
      (Real.summable_pow_div_factorial θ.1).mul_left (θ.2 * Real.exp (-θ.1))
  refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    hsumm0.norm)
  split_ifs
  · exact le_rfl
  · rw [norm_zero, Real.norm_eq_abs]; positivity

private lemma hasSum_weightedMarginal (G : Measure (ℝ × ℝ)) [IsProbabilityMeasure G]
    (hsupp : G {θ : ℝ × ℝ | 0 ≤ θ.1 ∧ 0 ≤ θ.2 ∧ θ.2 ≤ 1}ᶜ = 0)
    (hint_all : ∀ k : ℕ, 1 ≤ k → ∀ x ∈ Finset.range (k + 1),
      Integrable (fun θ : ℝ × ℝ ↦ poissonStrataKernel θ (x, k)) G) :
    HasSum (fun k : ℕ ↦ if 1 ≤ k then weightedMarginal G k else 0)
      ((∫ θ : ℝ × ℝ, θ.2 ∂G) - ∫ θ : ℝ × ℝ, θ.2 * Real.exp (-θ.1) ∂G) := by
  have hae_supp : ∀ᵐ θ ∂G, 0 ≤ θ.1 ∧ 0 ≤ θ.2 ∧ θ.2 ≤ 1 := ae_iff.mpr hsupp
  have hint_p : Integrable (fun θ : ℝ × ℝ ↦ θ.2) G :=
    Integrable.of_bound measurable_snd.aestronglyMeasurable 1 (hae_supp.mono fun θ hθ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg hθ.2.1]; exact hθ.2.2)
  have hint_pe : Integrable (fun θ : ℝ × ℝ ↦ θ.2 * Real.exp (-θ.1)) G :=
    Integrable.of_bound (measurable_snd.mul
      (Real.measurable_exp.comp measurable_fst.neg)).aestronglyMeasurable 1
      (hae_supp.mono fun θ hθ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hθ.2.1 (Real.exp_nonneg _))]
        have hexp1 : Real.exp (-θ.1) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hθ.1])
        nlinarith [hθ.2.1, hθ.2.2, Real.exp_nonneg (-θ.1)])
  let f_term : ℕ → ℝ × ℝ → ℝ := fun k θ ↦
    if 1 ≤ k then θ.2 * (θ.1 ^ k / (k.factorial : ℝ)) * Real.exp (-θ.1) else 0
  have hterm_eq : (fun k : ℕ ↦ if 1 ≤ k then weightedMarginal G k else 0) =
      fun k ↦ ∫ θ : ℝ × ℝ, f_term k θ ∂G := funext fun k ↦ by
    dsimp only [f_term]; split_ifs with hk
    · exact weightedMarginal_eq_integral G hk (hint_all k hk)
    · simp
  have hnn : ∀ k : ℕ, 0 ≤ᵐ[G] f_term k := fun k ↦ hae_supp.mono fun θ hθ ↦ by
    dsimp only [f_term]; split_ifs
    · exact mul_nonneg (mul_nonneg hθ.2.1 (div_nonneg (pow_nonneg hθ.1 k)
        (Nat.cast_nonneg k.factorial))) (Real.exp_nonneg _)
    · exact le_rfl
  have hint_k : ∀ k : ℕ, Integrable (f_term k) G := fun k ↦ by
    by_cases hk : 1 ≤ k
    · have heq : f_term k = fun θ ↦ θ.2 * (θ.1 ^ k / (k.factorial : ℝ)) * Real.exp (-θ.1) :=
        funext fun θ ↦ by simp [f_term, hk]
      rw [heq]; refine Integrable.of_bound
        ((measurable_snd.mul ((measurable_fst.pow_const k).div_const _)).mul
          (Real.measurable_exp.comp measurable_fst.neg)).aestronglyMeasurable 1
        (hae_supp.mono fun θ hθ ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg hθ.2.1
            (div_nonneg (pow_nonneg hθ.1 k) (Nat.cast_nonneg k.factorial))) (Real.exp_nonneg _))]
          have hprod_le : (θ.1 ^ k / (k.factorial : ℝ)) * Real.exp (-θ.1) ≤ 1 :=
            (mul_le_mul_of_nonneg_right (Real.pow_div_factorial_le_exp θ.1 hθ.1 k)
              (Real.exp_nonneg _)).trans_eq (by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero])
          nlinarith [hθ.2.1, hθ.2.2, div_nonneg (pow_nonneg hθ.1 k) (Nat.cast_nonneg k.factorial),
            Real.exp_nonneg (-θ.1)])
    · simp [f_term, hk]
  have hpt : ∀ᵐ θ ∂G, (∑' k : ℕ, f_term k θ) = θ.2 - θ.2 * Real.exp (-θ.1) := by
    filter_upwards [hae_supp] with θ _
    have hfac : (fun k : ℕ ↦ θ.2 * (θ.1 ^ k / (k.factorial : ℝ)) * Real.exp (-θ.1)) =
        fun k ↦ (θ.2 * Real.exp (-θ.1)) * (θ.1 ^ k / (k.factorial : ℝ)) := funext fun _ ↦ by ring
    have hsumm0 : Summable fun k : ℕ ↦ θ.2 * (θ.1 ^ k / (k.factorial : ℝ)) * Real.exp (-θ.1) := by
      rw [hfac]; exact (Real.summable_pow_div_factorial θ.1).mul_left _
    have h0 : (∑' k : ℕ, θ.2 * (θ.1 ^ k / (k.factorial : ℝ)) * Real.exp (-θ.1)) = θ.2 := by
      rw [hfac, tsum_mul_left, show (∑' k : ℕ, θ.1 ^ k / (k.factorial : ℝ)) = Real.exp θ.1 by
        rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div],
        mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    have hsplit := hsumm0.tsum_eq_zero_add
    have htail := (summable_ite_poisson_weighted θ).tsum_eq_zero_add
    simp only [not_le.mpr zero_lt_one, ↓reduceIte, zero_add, Nat.le_add_left] at htail
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one] at hsplit
    dsimp only [f_term]; rw [htail]; linarith [h0, hsplit]
  have htonelli : (∫⁻ θ : ℝ × ℝ, ∑' k : ℕ, ENNReal.ofReal (f_term k θ) ∂G) =
      ∑' k : ℕ, ∫⁻ θ : ℝ × ℝ, ENNReal.ofReal (f_term k θ) ∂G := by
    simpa [f_term] using lintegral_tsum (μ := G) fun k ↦
      ENNReal.measurable_ofReal.comp_aemeasurable (hint_k k).aemeasurable
  have hrhs_lt_top : (∑' k : ℕ, ∫⁻ θ : ℝ × ℝ, ENNReal.ofReal (f_term k θ) ∂G) < ⊤ := by
    rw [← htonelli]
    have hae_lint : (fun θ : ℝ × ℝ ↦ ∑' k : ℕ, ENNReal.ofReal (f_term k θ)) =ᵐ[G]
        fun θ : ℝ × ℝ ↦ ENNReal.ofReal (θ.2 - θ.2 * Real.exp (-θ.1)) := by
      filter_upwards [hae_supp, hpt] with θ hθ hts
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by
        split_ifs
        · exact mul_nonneg (mul_nonneg hθ.2.1 (div_nonneg (pow_nonneg hθ.1 k)
            (Nat.cast_nonneg k.factorial))) (Real.exp_nonneg _)
        · exact le_rfl) (summable_ite_poisson_weighted θ), hts]
    rw [lintegral_congr_ae hae_lint]
    exact (lintegral_mono_ae (g := fun _ ↦ (1 : ℝ≥0∞)) (hae_supp.mono fun θ hθ ↦ by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by nlinarith [hθ.2.1, hθ.2.2, Real.exp_pos (-θ.1)]))).trans_lt
      (by simp)
  have hsum_norm : Summable fun k : ℕ ↦ ∫ θ : ℝ × ℝ, ‖f_term k θ‖ ∂G := by
    refine (ENNReal.summable_toReal hrhs_lt_top.ne).congr fun k ↦ ?_
    have h2 : ∫ θ : ℝ × ℝ, ‖f_term k θ‖ ∂G = ∫ θ : ℝ × ℝ, f_term k θ ∂G :=
      integral_congr_ae ((hnn k).mono fun _ hθ ↦ by
        dsimp only; rw [Real.norm_eq_abs, abs_of_nonneg hθ])
    rw [h2, ← ofReal_integral_eq_lintegral_ofReal (hint_k k) (hnn k),
      ENNReal.toReal_ofReal (integral_nonneg_of_ae (hnn k))]
  rw [hterm_eq]
  have hsumm : Summable fun k : ℕ ↦ ∫ θ : ℝ × ℝ, f_term k θ ∂G :=
    hsum_norm.of_norm_bounded fun k ↦ norm_integral_le_integral_norm _
  have hts : (∑' k : ℕ, ∫ θ : ℝ × ℝ, f_term k θ ∂G) =
      (∫ θ : ℝ × ℝ, θ.2 ∂G) - ∫ θ : ℝ × ℝ, θ.2 * Real.exp (-θ.1) ∂G := by
    rw [MeasureTheory.integral_tsum_of_summable_integral_norm hint_k hsum_norm,
      integral_congr_ae hpt, integral_sub hint_p hint_pe]
  rw [← hts]; exact hsumm.hasSum

/-- **Example 8 (line 636)**: summing $\tilde f_G(k)$ over $k \ge 1$ yields
$\sum_{k=1}^\infty \tilde f_G(k) = \int p\, dG(\lambda, p) - \int p e^{-\lambda}\, dG(\lambda, p)$.
-/
theorem tsum_weightedMarginal_eq (G : Measure (ℝ × ℝ)) [IsProbabilityMeasure G]
    (hsupp : G {θ : ℝ × ℝ | 0 ≤ θ.1 ∧ 0 ≤ θ.2 ∧ θ.2 ≤ 1}ᶜ = 0)
    (hint_all : ∀ k : ℕ, 1 ≤ k → ∀ x ∈ Finset.range (k + 1),
      Integrable (fun θ : ℝ × ℝ ↦ poissonStrataKernel θ (x, k)) G) :
    (∑' k : ℕ, if 1 ≤ k then weightedMarginal G k else 0) =
      (∫ θ : ℝ × ℝ, θ.2 ∂G) - ∫ θ : ℝ × ℝ, θ.2 * Real.exp (-θ.1) ∂G :=
  (hasSum_weightedMarginal G hsupp hint_all).tsum_eq

/-- **Example 8 (`\eqref{638}`–`\eqref{640}`)**: any finite linear combination
$\sum_{k=1}^{m+1} \alpha_k \tilde f_G(k)$ equals
$\int p \lambda e^{-\lambda} Q_m(\lambda)\, dG(\lambda, p)$ for the polynomial
$Q_m(\lambda) = \sum_{j=0}^m \frac{\alpha_{j+1}}{(j+1)!} \lambda^j$. -/
theorem sum_weightedMarginal_eq_integral_poly (G : Measure (ℝ × ℝ)) (m : ℕ) (α : ℕ → ℝ)
    (hint_all : ∀ k ∈ Finset.Icc 1 (m + 1), ∀ x ∈ Finset.range (k + 1),
      Integrable (fun θ : ℝ × ℝ ↦ poissonStrataKernel θ (x, k)) G)
    (hint_poly : ∀ j ∈ Finset.range (m + 1), Integrable (fun θ : ℝ × ℝ ↦
      θ.2 * θ.1 * Real.exp (-θ.1) * ((α (j + 1) / ((j + 1).factorial : ℝ)) * θ.1 ^ j)) G) :
    let Q : Polynomial ℝ := ∑ j ∈ Finset.range (m + 1),
      Polynomial.monomial j (α (j + 1) / ((j + 1).factorial : ℝ))
    (∑ k ∈ Finset.Icc 1 (m + 1), α k * weightedMarginal G k) =
      ∫ θ : ℝ × ℝ, θ.2 * θ.1 * Real.exp (-θ.1) * Q.eval θ.1 ∂G := by
  intro Q
  have hint_lhs : ∀ k ∈ Finset.Icc 1 (m + 1),
      Integrable (fun θ : ℝ × ℝ ↦ α k * (θ.2 * (θ.1 ^ k / (k.factorial : ℝ)) * Real.exp (-θ.1)))
        G := fun k hk ↦ by
    have hk_b := Finset.mem_Icc.mp hk
    refine (hint_poly (k - 1) (Finset.mem_range.mpr (by omega))).congr (ae_of_all _ fun θ ↦ ?_)
    dsimp only; have hk_eq : (k - 1) + 1 = k := by omega
    rw [hk_eq, show θ.1 ^ k = θ.1 * θ.1 ^ (k - 1) by conv_lhs => rw [← hk_eq, pow_succ']]; ring
  rw [Finset.sum_congr rfl (g := fun k ↦ ∫ θ : ℝ × ℝ,
      α k * (θ.2 * (θ.1 ^ k / (k.factorial : ℝ)) * Real.exp (-θ.1)) ∂G) fun k hk ↦ by
        rw [weightedMarginal_eq_integral G (Finset.mem_Icc.mp hk).1 (hint_all k hk),
          integral_const_mul], ← integral_finsetSum _ hint_lhs]
  refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_); dsimp only
  simp only [Q, Polynomial.eval_finsetSum, Polynomial.eval_monomial, Finset.mul_sum]; symm
  exact Finset.sum_bij (fun j _ ↦ j + 1)
    (fun j hj ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩)
    (fun _ _ _ _ h ↦ Nat.add_right_cancel h)
    (fun k hk ↦ ⟨k - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega),
      by have := Finset.mem_Icc.mp hk; omega⟩)
    (fun j _ ↦ by rw [pow_succ']; ring)

/-- The `m`-th partial Laguerre polynomial approximant of `u : Lp ℝ 2 (gammaMeasure 1 1)` using
`Polynomial.laguerreHilbertBasis ℝ zero_lt_one zero_lt_one`. -/
@[expose] def laguerreTruncatedPoly (u : Lp ℝ 2 (gammaMeasure 1 1)) (m : ℕ) : Polynomial ℝ :=
  ∑ k ∈ Finset.range (m + 1),
    (Polynomial.laguerreHilbertBasis ℝ zero_lt_one zero_lt_one).repr u k •
      Polynomial.orthonormalLaguerrePoly 1 1 k
lemma laguerreTruncatedPoly_def (u : Lp ℝ 2 (gammaMeasure 1 1)) (m : ℕ) :
    laguerreTruncatedPoly u m = ∑ k ∈ Finset.range (m + 1),
      (Polynomial.laguerreHilbertBasis ℝ zero_lt_one zero_lt_one).repr u k •
        Polynomial.orthonormalLaguerrePoly 1 1 k := rfl
private lemma exp_moment_gammaMeasure_one :
    ∃ a : ℝ, 0 < a ∧ Integrable (fun x : ℝ ↦ Real.exp (a * |x|)) (gammaMeasure 1 1) :=
  ⟨1 / 2, by norm_num, (TauCeti.Probability.integrable_exp_mul_id_gammaMeasure
    zero_lt_one zero_lt_one (by norm_num : (1 / 2 : ℝ) < 1)).congr
    ((TauCeti.Probability.ae_pos_gammaMeasure 1 1).mono fun _ hx ↦ by
      dsimp only; rw [abs_of_pos hx])⟩
lemma memLp_laguerreTruncatedPoly (u : Lp ℝ 2 (gammaMeasure 1 1)) (m : ℕ) :
    MemLp (fun x : ℝ ↦ (laguerreTruncatedPoly u m).eval x) 2 (gammaMeasure 1 1) :=
  TauCeti.memLp_two_algebraMap_eval (𝕜 := ℝ) exp_moment_gammaMeasure_one (laguerreTruncatedPoly u m)
private lemma lp_norm_sq_eq_integral_sq {ν : Measure ℝ} (u : Lp ℝ 2 ν) :
    ‖u‖ ^ 2 = ∫ x, (u x) ^ 2 ∂ν := by
  have hmem := Lp.memLp u
  have h2 : eLpNorm (u : ℝ → ℝ) 2 ν = (∫⁻ x, ENNReal.ofReal ((u x) ^ 2) ∂ν) ^ (1 / 2 : ℝ) := by
    have h := MeasureTheory.eLpNorm_eq_lintegral_rpow_eNorm_toReal
      (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ∞) hmem.aestronglyMeasurable
    simp only [ENNReal.toReal_ofNat] at h; rw [h]; congr 1
    exact lintegral_congr fun x ↦ by
      rw [← Real.rpow_natCast, Real.eNorm_eq_ofReal_abs]; norm_cast
      rw [← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  rw [Lp.norm_def u, h2, ← ENNReal.toReal_rpow, ← Real.rpow_natCast,
    ← Real.rpow_mul ENNReal.toReal_nonneg]; norm_num
  rw [← ofReal_integral_eq_lintegral_ofReal hmem.integrable_sq (ae_of_all _ fun _ ↦ sq_nonneg _),
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)]
private lemma integral_sub_sq_le_of_dist_lt {ν : Measure ℝ} {f g : ℝ → ℝ}
    (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) {r : ℝ} (hr : 0 < r)
    (hdist : dist (hf.toLp f) (hg.toLp g) < r) : ∫ x, (f x - g x) ^ 2 ∂ν ≤ r ^ 2 := by
  have hLp_eq : ∫ x, (f x - g x) ^ 2 ∂ν = ‖hf.toLp f - hg.toLp g‖ ^ 2 := by
    rw [lp_norm_sq_eq_integral_sq]; refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (hf.toLp f) (hg.toLp g), hf.coeFn_toLp, hg.coeFn_toLp]
      with _ h1 h2 h3; rw [h1, Pi.sub_apply, h2, h3]
  rw [hLp_eq, ← dist_eq_norm]
  exact sq_le_sq.mpr (by rw [abs_of_nonneg dist_nonneg, abs_of_pos hr]; exact hdist.le)

/-- **Example 8 (`\eqref{646}`) Laguerre Hilbert-basis convergence**: the partial Laguerre
polynomial approximants `laguerreTruncatedPoly u m` converge to `u` in `Lp ℝ 2 (gammaMeasure 1 1)`
as `m → ∞`. -/
theorem tendsto_laguerreTruncatedPoly_L2 (u : Lp ℝ 2 (gammaMeasure 1 1)) :
    Tendsto (fun m : ℕ ↦ (memLp_laguerreTruncatedPoly u m).toLp
      (fun x : ℝ ↦ (laguerreTruncatedPoly u m).eval x)) atTop (𝓝 u) := by
  let b := Polynomial.laguerreHilbertBasis ℝ zero_lt_one zero_lt_one
  have hsum := (b.hasSum_repr u).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have heq : ∀ m : ℕ, (memLp_laguerreTruncatedPoly u m).toLp
      (fun x : ℝ ↦ (laguerreTruncatedPoly u m).eval x) =
      ∑ k ∈ Finset.range (m + 1), b.repr u k • b k := fun m ↦ by
    ext1
    have hcoeff (k : ℕ) : (b.repr u k • b k : Lp ℝ 2 (gammaMeasure 1 1)) =ᵐ[gammaMeasure 1 1]
        fun x : ℝ ↦ b.repr u k * (Polynomial.orthonormalLaguerrePoly 1 1 k).eval x := by
      filter_upwards [Lp.coeFn_smul (b.repr u k) (b k),
        Polynomial.coeFn_laguerreHilbertBasis ℝ zero_lt_one zero_lt_one k] with _ hx1 hx2
      dsimp only [b] at hx1 ⊢; simp [hx1, hx2]
    have hae_sum : ∀ s : Finset ℕ,
        (∑ k ∈ s, b.repr u k • b k : Lp ℝ 2 (gammaMeasure 1 1)) =ᵐ[gammaMeasure 1 1]
          fun x : ℝ ↦ ∑ k ∈ s, b.repr u k * (Polynomial.orthonormalLaguerrePoly 1 1 k).eval x := by
      intro s; induction s using Finset.induction_on with
      | empty => filter_upwards [Lp.coeFn_zero ℝ 2 (gammaMeasure 1 1)] with _ hx; simpa using hx
      | insert a s ha ih =>
          filter_upwards [Lp.coeFn_add (b.repr u a • b a) (∑ k ∈ s, b.repr u k • b k),
            hcoeff a, ih] with _ hx_add hx_a hx_s
          rw [Finset.sum_insert ha, hx_add, Pi.add_apply, hx_a, hx_s, Finset.sum_insert ha]
    filter_upwards [(memLp_laguerreTruncatedPoly u m).coeFn_toLp,
      hae_sum (Finset.range (m + 1))] with _ hx1 hx2
    rw [hx1, hx2]
    simp [b, laguerreTruncatedPoly_def, Polynomial.eval_finsetSum, Polynomial.eval_smul,
      smul_eq_mul]
  simpa [heq, Function.comp_def] using hsum

private def polyPrimitive (q : Polynomial ℝ) : Polynomial ℝ :=
  ∑ k ∈ Finset.range (q.natDegree + 1),
    Polynomial.monomial (k + 1) (q.coeff k / ((k + 1 : ℕ) : ℝ))
private lemma polyPrimitive_eval_zero (q : Polynomial ℝ) : (polyPrimitive q).eval 0 = 0 := by
  simp [polyPrimitive, Polynomial.eval_finsetSum, Polynomial.eval_monomial]
private lemma hasDerivAt_polyPrimitive (q : Polynomial ℝ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (polyPrimitive q).eval t) (q.eval x) x := by
  rw [show (fun t : ℝ ↦ (polyPrimitive q).eval t) =
    fun t : ℝ ↦ ∑ k ∈ Finset.range (q.natDegree + 1),
      (q.coeff k / ((k + 1 : ℕ) : ℝ)) * t ^ (k + 1) from funext fun _ ↦ by
      simp [polyPrimitive, Polynomial.eval_finsetSum, Polynomial.eval_monomial],
    Polynomial.eval_eq_sum_range]
  refine HasDerivAt.fun_sum fun k _ ↦ ((hasDerivAt_pow (k + 1) x).const_mul _).congr_deriv ?_
  have hk_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  simp; field_simp [hk_ne]
private lemma exists_poly_approx_one_exp_neg_global {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ P : Polynomial ℝ, P.eval 0 = 0 ∧
      (∀ lam : ℝ, ε < lam → |P.eval lam - 1| * Real.exp (-lam) < δ) ∧
      (∀ lam : ℝ, 0 ≤ lam → lam ≤ ε → |P.eval lam - 1| * Real.exp (-lam) < δ + 1) := by
  have := ProbabilityTheory.isProbabilityMeasure_gammaMeasure zero_lt_one zero_lt_one
  let φ : ℝ → ℝ := fun u ↦ if 0 < u ∧ u < ε then ε⁻¹ else 0
  have hφ_m : Measurable φ :=
    Measurable.ite (measurableSet_Ioi.inter measurableSet_Iio) measurable_const measurable_const
  have hφ_norm (u : ℝ) : ‖φ u‖ ≤ ε⁻¹ := by
    simp only [φ]; split_ifs <;> simp [Real.norm_eq_abs, abs_of_pos hε, (inv_pos.mpr hε).le]
  have hφ_memLp : MemLp φ 2 (gammaMeasure 1 1) :=
    (memLp_top_of_bound hφ_m.aestronglyMeasurable ε⁻¹ (ae_of_all _ hφ_norm)).mono_exponent
      (by norm_num)
  let uφ := hφ_memLp.toLp φ
  rcases Metric.tendsto_atTop.mp (tendsto_laguerreTruncatedPoly_L2 uφ) (δ / 2) (half_pos hδ) with
    ⟨m, hm⟩
  let q := laguerreTruncatedPoly uφ m; let P := polyPrimitive q
  have hbound : ∀ lam : ℝ, 0 < lam → |P.eval lam - min (lam / ε) 1| * Real.exp (-lam) < δ := by
    intro lam hlam_pos
    have hint_q := q.continuous.intervalIntegrable (μ := volume) 0 lam
    have hP_int : P.eval lam = ∫ u in (0 : ℝ)..lam, q.eval u := by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun u _ ↦ hasDerivAt_polyPrimitive q u) hint_q
      rw [polyPrimitive_eval_zero] at hftc; linarith
    have hφ_int : ∫ u in (0 : ℝ)..lam, φ u = min (lam / ε) 1 := by
      rw [intervalIntegral.integral_of_le hlam_pos.le, setIntegral_congr_fun measurableSet_Ioc
        (g := (Set.Ioo (0 : ℝ) ε).indicator (fun _ ↦ ε⁻¹)) (fun u hu ↦ by
          by_cases huε : u < ε
          · simp [φ, hu.1, huε, show u ∈ Set.Ioo (0 : ℝ) ε from ⟨hu.1, huε⟩]
          · simp [φ, huε, show u ∉ Set.Ioo (0 : ℝ) ε from fun h ↦ huε h.2]),
        setIntegral_indicator measurableSet_Ioo]
      by_cases hle : ε ≤ lam
      · rw [show Set.Ioc (0 : ℝ) lam ∩ Set.Ioo 0 ε = Set.Ioo 0 ε by
            ext x; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ioo]
            exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨h.1, h.2.le.trans hle⟩, h⟩⟩,
          setIntegral_const, Measure.real, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hε.le,
          smul_eq_mul, mul_inv_cancel₀ hε.ne', min_eq_right ((one_le_div hε).mpr hle)]
      · push Not at hle
        rw [show Set.Ioc (0 : ℝ) lam ∩ Set.Ioo 0 ε = Set.Ioc 0 lam by
            ext x; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ioo]
            exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, ⟨h.1, h.2.trans_lt hle⟩⟩⟩,
          setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
          ENNReal.toReal_ofReal hlam_pos.le, smul_eq_mul, ← div_eq_mul_inv,
          min_eq_left ((div_le_one hε).mpr hle.le)]
    have hdiff_int : P.eval lam - min (lam / ε) 1 =
        ∫ u in Set.Ioc (0 : ℝ) lam, (q.eval u - φ u) := by
      rw [hP_int, ← hφ_int, ← intervalIntegral.integral_sub hint_q
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hlam_pos.le).mpr
          (Integrable.of_bound hφ_m.aestronglyMeasurable ε⁻¹ (ae_of_all _ hφ_norm))),
        intervalIntegral.integral_of_le hlam_pos.le]
    let μ := volume.restrict (Set.Ioc (0 : ℝ) lam)
    let f₁ (u : ℝ) := (q.eval u - φ u) * Real.exp (-u / 2); let f₂ (u : ℝ) := Real.exp (u / 2)
    have hf₁_memLp : MemLp f₁ 2 μ := by
      rcases IsCompact.exists_bound_of_continuousOn isCompact_Icc q.continuous.continuousOn with
        ⟨Cq, hCq⟩
      refine (memLp_top_of_bound ((q.continuous.measurable.sub hφ_m).mul
        (by fun_prop)).aestronglyMeasurable (max Cq 0 + ε⁻¹) ?_).mono_exponent (by norm_num)
      rw [ae_restrict_iff' measurableSet_Ioc]; filter_upwards with u hu
      have hq_le : |q.eval u| ≤ max Cq 0 := (hCq u ⟨hu.1.le, hu.2⟩).trans (le_max_left _ _)
      have hφ_le : |φ u| ≤ ε⁻¹ := by simpa [Real.norm_eq_abs] using hφ_norm u
      rw [Real.norm_eq_abs, Pi.mul_apply, Pi.sub_apply, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact ((mul_le_mul (abs_sub _ _) (Real.exp_le_one_iff.mpr (by linarith [hu.1]))
        (Real.exp_nonneg _) (by positivity)).trans_eq (mul_one _)).trans (by linarith)
    have hf₂_memLp : MemLp f₂ 2 μ :=
      (memLp_top_of_bound (by fun_prop : Measurable f₂).aestronglyMeasurable (Real.exp (lam / 2))
        (by rw [ae_restrict_iff' measurableSet_Ioc]; filter_upwards with u hu
            rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
            exact Real.exp_le_exp.mpr (by linarith [hu.2]))).mono_exponent (by norm_num)
    have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hf₁_memLp hf₂_memLp
    have hprod_eq : (∫ u, f₁ u * f₂ u ∂μ) = P.eval lam - min (lam / ε) 1 := by
      rw [hdiff_int]; refine integral_congr_ae (ae_of_all _ fun u ↦ ?_); dsimp only [f₁, f₂]
      rw [mul_assoc, ← Real.exp_add, neg_div, neg_add_cancel, Real.exp_zero, mul_one]
    have hf₂_sq : ∫ u, f₂ u ^ 2 ∂μ ≤ Real.exp lam := by
      have hftc2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := lam)
        (fun u _ ↦ Real.hasDerivAt_exp u) (Real.continuous_exp.intervalIntegrable 0 lam)
      rw [Real.exp_zero, intervalIntegral.integral_of_le hlam_pos.le] at hftc2
      rw [show (∫ u, f₂ u ^ 2 ∂μ) = ∫ u in Set.Ioc (0 : ℝ) lam, Real.exp u from
        integral_congr_ae (ae_of_all _ fun _ ↦ by
          dsimp only [f₂]; rw [← Real.exp_nat_mul]; ring_nf), hftc2]; linarith
    have hf₁_sq : ∫ u, f₁ u ^ 2 ∂μ ≤ (δ / 2) ^ 2 := by
      have hLp_le := integral_sub_sq_le_of_dist_lt (memLp_laguerreTruncatedPoly uφ m) hφ_memLp
        (half_pos hδ) (hm m le_rfl)
      have hgamma_eq : ∫ x, (q.eval x - φ x) ^ 2 ∂(gammaMeasure 1 1) =
          ∫ x in Set.Ioi (0 : ℝ), (q.eval x - φ x) ^ 2 * Real.exp (-x) := by
        rw [TauCeti.Probability.integral_gammaMeasure_eq_integral_Ioi zero_lt_one zero_lt_one]
        exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by simp [smul_eq_mul, mul_comm]
      have hint_ioi : IntegrableOn (fun x : ℝ ↦ (q.eval x - φ x) ^ 2 * Real.exp (-x))
          (Set.Ioi (0 : ℝ)) volume := by
        have hint_g := ((memLp_laguerreTruncatedPoly uφ m).sub hφ_memLp).integrable_sq
        rw [TauCeti.Probability.gammaMeasure_eq_withDensity_ofReal,
          TauCeti.Probability.integrable_withDensity_ofReal_iff
            (ProbabilityTheory.measurable_gammaPDFReal 1 1).aemeasurable
            (ae_of_all _ fun x ↦ ProbabilityTheory.gammaPDFReal_nonneg zero_lt_one zero_lt_one x)]
          at hint_g
        refine hint_g.integrableOn.congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
        dsimp only; rw [TauCeti.Probability.gammaPDFReal_of_nonneg (le_of_lt hx)]
        simp [q, smul_eq_mul, mul_comm]
      have hset_le : ∫ u in Set.Ioc (0 : ℝ) lam, f₁ u ^ 2 ≤
          ∫ x in Set.Ioi (0 : ℝ), (q.eval x - φ x) ^ 2 * Real.exp (-x) := by
        rw [setIntegral_congr_fun measurableSet_Ioc
          (g := fun u ↦ (q.eval u - φ u) ^ 2 * Real.exp (-u)) fun u _ ↦ by
            dsimp only [f₁]; rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring]
        exact setIntegral_mono_set hint_ioi
          (ae_of_all _ fun _ ↦ mul_nonneg (sq_nonneg _) (Real.exp_nonneg _))
          (Filter.Eventually.of_forall Set.Ioc_subset_Ioi_self)
      change ∫ u in Set.Ioc (0 : ℝ) lam, f₁ u ^ 2 ≤ (δ / 2) ^ 2
      linarith [hset_le, hgamma_eq, hLp_le]
    have hsq_bound : (|P.eval lam - min (lam / ε) 1| * Real.exp (-lam)) ^ 2 ≤ (δ / 2) ^ 2 := by
      rw [mul_pow, sq_abs, ← hprod_eq]
      calc (∫ u, f₁ u * f₂ u ∂μ) ^ 2 * Real.exp (-lam) ^ 2
          ≤ ((δ / 2) ^ 2 * Real.exp lam) * Real.exp (-lam) ^ 2 :=
            mul_le_mul_of_nonneg_right (hcs.trans (mul_le_mul hf₁_sq hf₂_sq
              (integral_nonneg fun _ ↦ sq_nonneg _) (sq_nonneg _))) (sq_nonneg _)
        _ = (δ / 2) ^ 2 * Real.exp (-lam) := by
            rw [show ((δ / 2) ^ 2 * Real.exp lam) * Real.exp (-lam) ^ 2 =
              (δ / 2) ^ 2 * ((Real.exp lam * Real.exp (-lam)) * Real.exp (-lam)) by ring,
              ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
        _ ≤ (δ / 2) ^ 2 := (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by linarith))
            (sq_nonneg _)).trans_eq (mul_one _)
    nlinarith [abs_nonneg (P.eval lam - min (lam / ε) 1), Real.exp_pos (-lam), half_pos hδ]
  refine ⟨P, polyPrimitive_eval_zero q, fun lam hlam ↦ ?_, fun lam hlam0 hlamε ↦ ?_⟩
  · simpa [min_eq_right ((one_le_div hε).mpr hlam.le)] using hbound lam (hε.trans hlam)
  · rcases eq_or_lt_of_le hlam0 with rfl | hlam_pos
    · rw [polyPrimitive_eval_zero]; norm_num; linarith
    · have hb := hbound lam hlam_pos; rw [min_eq_left ((div_le_one hε).mpr hlamε)] at hb
      have hdiv_pos := div_pos hlam_pos hε; have hdiv_le := (div_le_one hε).mpr hlamε
      have h1 : |lam / ε - 1| ≤ 1 := by rw [abs_of_nonpos (by linarith)]; linarith
      have h2 : |lam / ε - 1| * Real.exp (-lam) ≤ 1 :=
        (mul_le_mul h1 (Real.exp_le_one_iff.mpr (by linarith)) (Real.exp_nonneg _)
          zero_le_one).trans_eq (mul_one _)
      have hmul := mul_le_mul_of_nonneg_right (abs_sub_le (P.eval lam) (lam / ε) 1)
        (Real.exp_nonneg (-lam))
      rw [add_mul] at hmul; linarith

/-- **Example 7 (line 613) weighted polynomial approximation**: for any `ε > 0` and `δ > 0`,
there exists a polynomial `P : Polynomial ℝ` with `P.eval 0 = 0` such that
`|P.eval lam - 1| * Real.exp (-lam) < δ` for all `lam > ε`. -/
theorem exists_poly_approx_one_exp_neg {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ P : Polynomial ℝ, P.eval 0 = 0 ∧ ∀ lam : ℝ, ε < lam →
      |P.eval lam - 1| * Real.exp (-lam) < δ :=
  let ⟨P, hP0, hP_gt, _⟩ := exists_poly_approx_one_exp_neg_global hε hδ; ⟨P, hP0, hP_gt⟩

/-- **Example 7 (`\eqref{615}`–`\eqref{619}`)**: if a probability measure `G` on `ℝ` is supported
on `(ε, ∞)` for some `ε > 0`, then for every `δ > 0` there exist `M : ℕ` and weights `α : ℕ → ℝ`
such that $\sum_{j=1}^M \alpha_j h_j(G)$ approximates $f_G(0) / (1 - f_G(0))$ within `δ`. -/
theorem truncatedPoisson_approx_zero_odds {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (G : Measure ℝ) [IsProbabilityMeasure G] (hsupp : G (Set.Ioi ε)ᶜ = 0)
    (hden : 0 < 1 - ∫ lam, Real.exp (-lam) ∂G) :
    ∃ (M : ℕ) (α : ℕ → ℝ),
      |(∑ j ∈ Finset.Icc 1 M, α j * truncatedPoissonMomentRatio G j) -
        mixtureDensity poissonPmf G 0 / (1 - mixtureDensity poissonPmf G 0)| < δ := by
  let δ' : ℝ := (δ / 2) * (1 - ∫ lam, Real.exp (-lam) ∂G)
  rcases exists_poly_approx_one_exp_neg hε (mul_pos (half_pos hδ) hden) with ⟨P, hP0, hP_approx⟩
  refine ⟨P.natDegree, fun j ↦ P.coeff j, ?_⟩
  have hP_eval (lam : ℝ) : P.eval lam = ∑ j ∈ Finset.Icc 1 P.natDegree, P.coeff j * lam ^ j := by
    rw [Polynomial.eval_eq_sum_range]
    have hc0 : P.coeff 0 = 0 := by rw [Polynomial.coeff_zero_eq_eval_zero]; exact hP0
    by_cases hdeg : P.natDegree = 0
    · simp [hdeg, hc0]
    · rw [show Finset.range (P.natDegree + 1) = insert 0 (Finset.Icc 1 P.natDegree) by
        ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega,
        Finset.sum_insert (by simp)]; simp [hc0]
  have hint_j : ∀ j ∈ Finset.Icc 1 P.natDegree,
      Integrable (fun lam : ℝ ↦ P.coeff j * (lam ^ j * Real.exp (-lam))) G := fun j _ ↦
    Integrable.of_bound
      (((measurable_id.pow_const j).mul (Real.measurable_exp.comp measurable_neg)).const_mul
        (P.coeff j)).aestronglyMeasurable (|P.coeff j| * (j.factorial : ℝ))
      ((ae_iff.mpr hsupp).mono fun lam hlam ↦ by
        rw [Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (mul_nonneg (pow_nonneg (hε.trans hlam).le j) (Real.exp_nonneg _))]
        exact mul_le_mul_of_nonneg_left (pow_mul_exp_neg_le_factorial (hε.trans hlam).le j)
          (abs_nonneg _))
  have hint_exp : Integrable (fun lam : ℝ ↦ Real.exp (-lam)) G :=
    Integrable.of_bound (Real.measurable_exp.comp measurable_neg).aestronglyMeasurable 1
      ((ae_iff.mpr hsupp).mono fun lam hlam ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_one_iff.mpr (by linarith [hε.trans hlam]))
  have hpt_eq (lam : ℝ) : (∑ j ∈ Finset.Icc 1 P.natDegree,
      P.coeff j * (lam ^ j * Real.exp (-lam))) - Real.exp (-lam) =
      (P.eval lam - 1) * Real.exp (-lam) := by
    rw [hP_eval lam, sub_mul, Finset.sum_mul, one_mul]; congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hsum_eq : (∑ j ∈ Finset.Icc 1 P.natDegree, P.coeff j * truncatedPoissonMomentRatio G j) -
      mixtureDensity poissonPmf G 0 / (1 - mixtureDensity poissonPmf G 0) =
      (∫ lam, (P.eval lam - 1) * Real.exp (-lam) ∂G) / (1 - ∫ lam, Real.exp (-lam) ∂G) := by
    rw [← truncatedPoisson_ratio_eq]; simp_rw [truncatedPoissonMomentRatio_apply, ← mul_div_assoc]
    rw [← Finset.sum_div, ← sub_div]; congr 1; simp_rw [← integral_const_mul]
    rw [← integral_finsetSum _ hint_j, ← integral_sub (integrable_finsetSum _ hint_j) hint_exp]
    exact integral_congr_ae (ae_of_all _ hpt_eq)
  rw [hsum_eq, abs_div, abs_of_pos hden, div_lt_iff₀ hden]
  calc |∫ lam, (P.eval lam - 1) * Real.exp (-lam) ∂G|
      ≤ ∫ lam, |(P.eval lam - 1) * Real.exp (-lam)| ∂G := abs_integral_le_integral_abs
    _ ≤ ∫ _ : ℝ, δ' ∂G := integral_mono_ae
        (((integrable_finsetSum _ hint_j).sub hint_exp).congr (ae_of_all _ hpt_eq)).abs
        (integrable_const δ') ((ae_iff.mpr hsupp).mono fun lam hlam ↦ by
          dsimp only; rw [abs_mul, abs_of_pos (Real.exp_pos _)]; exact (hP_approx lam hlam).le)
    _ = δ' := by simp
    _ < δ * (1 - ∫ lam, Real.exp (-lam) ∂G) := mul_lt_mul_of_pos_right (half_lt_self hδ) hden

/-- Damped cutoff target in Example 8 (line 644). -/
@[expose] def employmentDampedTarget (γ lam : ℝ) : ℝ :=
  if γ < lam then lam⁻¹ * Real.exp (lam - γ * lam - γ * lam ^ 2) else 0
lemma employmentDampedTarget_def (γ : ℝ) : employmentDampedTarget γ = fun lam ↦
    if γ < lam then lam⁻¹ * Real.exp (lam - γ * lam - γ * lam ^ 2) else 0 := rfl
@[simp] lemma employmentDampedTarget_of_gt {γ lam : ℝ} (hlam : γ < lam) :
    employmentDampedTarget γ lam = lam⁻¹ * Real.exp (lam - γ * lam - γ * lam ^ 2) :=
  ite_eq_left_iff.mpr fun h ↦ False.elim (h hlam)
/-- Zero-exponent cutoff target in Example 9 (line 677). -/
@[expose] def employmentZeroOddsTarget (γ lam : ℝ) : ℝ :=
  if γ < lam then lam⁻¹ * Real.exp (-γ * lam - γ * lam ^ 2) else 0
lemma employmentZeroOddsTarget_def (γ : ℝ) : employmentZeroOddsTarget γ = fun lam ↦
    if γ < lam then lam⁻¹ * Real.exp (-γ * lam - γ * lam ^ 2) else 0 := rfl
@[simp] lemma employmentZeroOddsTarget_of_gt {γ lam : ℝ} (hlam : γ < lam) :
    employmentZeroOddsTarget γ lam = lam⁻¹ * Real.exp (-γ * lam - γ * lam ^ 2) :=
  ite_eq_left_iff.mpr fun h ↦ False.elim (h hlam)
/-- **Example 8 (line 644)**: `employmentDampedTarget γ` lies in `L²(gammaMeasure 1 1)`. -/
theorem memLp_employmentDampedTarget {γ : ℝ} (hγ : 0 < γ) :
    MemLp (employmentDampedTarget γ) 2 (gammaMeasure 1 1) := by
  have := ProbabilityTheory.isProbabilityMeasure_gammaMeasure zero_lt_one zero_lt_one
  refine (memLp_top_of_bound (Measurable.ite measurableSet_Ioi (by fun_prop)
    measurable_const).aestronglyMeasurable (γ⁻¹ * Real.exp ((1 - γ) ^ 2 / (4 * γ)))
    (ae_of_all _ fun lam ↦ ?_)).mono_exponent (by norm_num)
  split_ifs with hlam
  · have hlam0 := hγ.trans hlam
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hlam0.le) (Real.exp_nonneg _))]
    refine mul_le_mul ((inv_le_inv₀ hlam0 hγ).mpr hlam.le) (Real.exp_le_exp.mpr ?_)
      (Real.exp_nonneg _) (inv_nonneg.mpr hγ.le)
    have hid : (1 - γ) ^ 2 / (4 * γ) - (lam - γ * lam - γ * lam ^ 2) =
        γ * (lam - (1 - γ) / (2 * γ)) ^ 2 := by field_simp [hγ.ne']; ring
    linarith [mul_nonneg hγ.le (sq_nonneg (lam - (1 - γ) / (2 * γ)))]
  · rw [norm_zero]; exact mul_nonneg (inv_nonneg.mpr hγ.le) (Real.exp_nonneg _)

/-- **Example 8 (line 644)**: as $\gamma \to 0^+$,
$\int p \lambda e^{-\lambda} u_\gamma(\lambda)\, dG(\lambda, p) \to \int p\, dG(\lambda, p)$. -/
theorem tendsto_integral_employmentDampedTarget (G : Measure (ℝ × ℝ)) [IsProbabilityMeasure G]
    (hsupp : G {θ : ℝ × ℝ | 0 < θ.1 ∧ 0 ≤ θ.2 ∧ θ.2 ≤ 1}ᶜ = 0) :
    Tendsto (fun γ : ℝ ↦
      ∫ θ : ℝ × ℝ, θ.2 * θ.1 * Real.exp (-θ.1) * employmentDampedTarget γ θ.1 ∂G)
      (𝓝[>] 0) (𝓝 (∫ θ : ℝ × ℝ, θ.2 ∂G)) := by
  have hae : ∀ᵐ θ ∂G, 0 < θ.1 ∧ 0 ≤ θ.2 ∧ θ.2 ≤ 1 := ae_iff.mpr hsupp
  have hpt (γ : ℝ) (θ : ℝ × ℝ) (h1 : 0 < θ.1) :
      θ.2 * θ.1 * Real.exp (-θ.1) * employmentDampedTarget γ θ.1 =
        if γ < θ.1 then θ.2 * Real.exp (-γ * θ.1 - γ * θ.1 ^ 2) else 0 := by
    simp only [employmentDampedTarget]; split_ifs
    · rw [mul_assoc (θ.2 * θ.1), mul_left_comm (Real.exp _), ← mul_assoc (θ.2 * θ.1),
        mul_assoc θ.2, mul_inv_cancel₀ h1.ne', mul_one, ← Real.exp_add]; congr 2; ring
    · ring
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    (Filter.Eventually.of_forall fun γ ↦ ((measurable_snd.mul measurable_fst).mul (by fun_prop)
      |>.mul (Measurable.ite (measurableSet_Ioi.preimage measurable_fst) (by fun_prop)
        measurable_const)).aestronglyMeasurable)
    (eventually_nhdsWithin_of_forall fun γ (hγ : 0 < γ) ↦ ?_) (integrable_const (1 : ℝ)) ?_
  · filter_upwards [hae] with θ hθ; rw [hpt γ θ hθ.1]; split_ifs
    · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hθ.2.1 (Real.exp_nonneg _))]
      exact (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr
        (by nlinarith [hγ, hθ.1, sq_nonneg θ.1])) hθ.2.1).trans (by linarith [hθ.2.2])
    · simp
  · filter_upwards [hae] with θ hθ
    have hcont : Tendsto (fun γ : ℝ ↦ θ.2 * Real.exp (-γ * θ.1 - γ * θ.1 ^ 2))
        (𝓝[>] 0) (𝓝 θ.2) := by
      simpa using (Continuous.tendsto (by fun_prop : Continuous fun γ : ℝ ↦
        θ.2 * Real.exp (-γ * θ.1 - γ * θ.1 ^ 2)) 0).mono_left
        (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
    exact hcont.congr' (Filter.Eventually.mono (nhdsWithin_le_nhds (Iio_mem_nhds hθ.1))
      fun γ (hγ : γ < θ.1) ↦ by dsimp only; rw [hpt γ θ hθ.1]; simp [hγ])

private lemma integrable_poissonStrataKernel (G : Measure (ℝ × ℝ)) [IsProbabilityMeasure G]
    (hsupp : G {θ : ℝ × ℝ | 0 < θ.1 ∧ 0 ≤ θ.2 ∧ θ.2 ≤ 1}ᶜ = 0) (x k : ℕ) :
    Integrable (fun θ : ℝ × ℝ ↦ poissonStrataKernel θ (x, k)) G :=
  Integrable.of_bound (by
    by_cases h : x ≤ k
    · simp only [poissonStrataKernel_of_le h]; fun_prop
    · simp only [poissonStrataKernel_of_not_le h]; exact measurable_const :
      Measurable _).aestronglyMeasurable 1 ((ae_iff.mpr hsupp).mono fun θ hθ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (poissonStrataKernel_nonneg hθ.1.le hθ.2.1 hθ.2.2 _)]
      exact ((summable_norm_poissonStrataKernel θ).of_norm.le_tsum (x, k)
        fun y _ ↦ poissonStrataKernel_nonneg hθ.1.le hθ.2.1 hθ.2.2 y).trans_eq
        (tsum_poissonStrataKernel_eq_one θ))

private lemma eval_eq_sum_Icc_of_eval_zero {P : Polynomial ℝ} (hP0 : P.eval 0 = 0)
    {m : ℕ} (hm : P.natDegree ≤ m + 1) (x : ℝ) :
    P.eval x = ∑ k ∈ Finset.Icc 1 (m + 1), P.coeff k * x ^ k := by
  rw [Polynomial.eval_eq_sum_range' (by omega : P.natDegree < m + 2)]
  have hsplit : Finset.range (m + 2) = insert 0 (Finset.Icc 1 (m + 1)) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hsplit, Finset.sum_insert (by simp), Polynomial.coeff_zero_eq_eval_zero, hP0, zero_mul,
    zero_add]

private lemma exists_poly_approx_weighted_exp_neg (G : Measure (ℝ × ℝ)) [IsProbabilityMeasure G]
    (hsupp : G {θ : ℝ × ℝ | 0 < θ.1 ∧ 0 ≤ θ.2 ∧ θ.2 ≤ 1}ᶜ = 0) {w : ℝ × ℝ → ℝ}
    (hw_m : Measurable w)
    (hw_b : ∀ θ : ℝ × ℝ, 0 < θ.1 → 0 ≤ θ.2 → θ.2 ≤ 1 → 0 ≤ w θ ∧ w θ ≤ 1)
    {η : ℝ} (hη : 0 < η) :
    ∃ P : Polynomial ℝ, P.eval 0 = 0 ∧
      |∫ θ : ℝ × ℝ, w θ * (P.eval θ.1 - 1) * Real.exp (-θ.1) ∂G| < η := by
  let S : ℕ → Set (ℝ × ℝ) := fun n ↦ {θ : ℝ × ℝ | θ.1 ≤ ((n : ℝ) + 1)⁻¹}
  have hS_m (n : ℕ) : MeasurableSet (S n) := measurableSet_le measurable_fst measurable_const
  have hS_anti : Antitone S := fun m n hmn θ hθ ↦ le_trans hθ <|
    (inv_le_inv₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)
      (by positivity : (0 : ℝ) < (m : ℝ) + 1)).mpr (by exact_mod_cast Nat.add_le_add_right hmn 1)
  have hS_zero : G (⋂ n : ℕ, S n) = 0 := by
    rw [show (⋂ n : ℕ, S n) = {θ : ℝ × ℝ | θ.1 ≤ 0} by
      ext θ; simp only [Set.mem_iInter, Set.mem_ofPred_eq, S]
      exact ⟨fun h ↦ by by_contra hlt; push Not at hlt
                        rcases exists_nat_one_div_lt hlt with ⟨N, hN⟩
                        rw [one_div] at hN; linarith [h N],
        fun h n ↦ h.trans (inv_nonneg.mpr (by positivity))⟩]
    exact measure_mono_null (show {θ : ℝ × ℝ | θ.1 ≤ 0} ⊆
      {θ : ℝ × ℝ | 0 < θ.1 ∧ 0 ≤ θ.2 ∧ θ.2 ≤ 1}ᶜ from fun _ hθ hm ↦ not_lt.mpr hθ hm.1) hsupp
  have hS_tend : Tendsto (fun n : ℕ ↦ G.real (S n)) atTop (𝓝 0) := by
    have ht := MeasureTheory.tendsto_measure_iInter_atTop
      (fun n ↦ (hS_m n).nullMeasurableSet) hS_anti ⟨0, measure_ne_top G _⟩
    rw [hS_zero] at ht
    simpa [Measure.real, Function.comp_def] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
  rcases (Metric.tendsto_atTop.mp hS_tend) (η / 2) (half_pos hη) with ⟨N, hN⟩
  have hSN_lt : G.real (S N) < η / 2 := by
    have h := hN N le_rfl; rwa [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at h
  let δ₀ : ℝ := ((N : ℝ) + 1)⁻¹
  rcases exists_poly_approx_one_exp_neg_global (inv_pos.mpr (by positivity) : 0 < δ₀) (half_pos hη)
    with ⟨P, hP0, hP_gt, hP_le⟩
  refine ⟨P, hP0, ?_⟩
  let f : ℝ × ℝ → ℝ := fun θ ↦ w θ * (P.eval θ.1 - 1) * Real.exp (-θ.1)
  have hf_m : Measurable f := (hw_m.mul ((P.continuous.measurable.comp measurable_fst).sub
    measurable_const)).mul (Real.measurable_exp.comp measurable_fst.neg)
  have hf_le : ∀ᵐ θ ∂G, |f θ| ≤ η / 2 + (S N).indicator (1 : ℝ × ℝ → ℝ) θ := by
    filter_upwards [ae_iff.mpr hsupp] with θ hθ
    have hwb := hw_b θ hθ.1 hθ.2.1 hθ.2.2
    have hfw : |f θ| ≤ |P.eval θ.1 - 1| * Real.exp (-θ.1) := by
      dsimp only [f]
      rw [mul_assoc, abs_mul, abs_mul, abs_of_nonneg hwb.1, abs_of_pos (Real.exp_pos _)]
      exact (mul_le_mul_of_nonneg_right hwb.2 (mul_nonneg (abs_nonneg _)
        (Real.exp_nonneg _))).trans_eq (one_mul _)
    by_cases hθN : θ.1 ≤ δ₀
    · rw [Set.indicator_of_mem hθN, Pi.one_apply]; exact hfw.trans (hP_le θ.1 hθ.1.le hθN).le
    · push Not at hθN
      rw [Set.indicator_of_notMem (fun h ↦ not_lt.mpr h hθN), add_zero]
      exact hfw.trans (hP_gt θ.1 hθN).le
  have hf_int : Integrable (fun θ : ℝ × ℝ ↦ |f θ|) G :=
    Integrable.of_bound (continuous_abs.measurable.comp hf_m).aestronglyMeasurable (η / 2 + 1)
      (hf_le.mono fun θ hθ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]
        have hind : (S N).indicator (1 : ℝ × ℝ → ℝ) θ ≤ 1 := by
          by_cases h : θ ∈ S N <;> simp [h]
        linarith)
  have hind1 : Integrable ((S N).indicator (1 : ℝ × ℝ → ℝ)) G :=
    (integrable_const (1 : ℝ)).indicator (hS_m N)
  calc |∫ θ : ℝ × ℝ, f θ ∂G|
      ≤ ∫ θ : ℝ × ℝ, |f θ| ∂G := abs_integral_le_integral_abs
    _ ≤ ∫ θ : ℝ × ℝ, (η / 2 + (S N).indicator (1 : ℝ × ℝ → ℝ) θ) ∂G :=
        integral_mono_ae hf_int ((integrable_const _).add hind1) hf_le
    _ = η / 2 + G.real (S N) := by
        rw [integral_add (integrable_const _) hind1, integral_const, probReal_univ, one_smul,
          integral_indicator_one (hS_m N)]
    _ < η := by linarith

/-- **Example 8 (`\eqref{650}`–`\eqref{654}`)**: finite linear combinations
$\sum_{k=1}^{m+1} \alpha_k \tilde f_G(k)$ approximate $\eta_G = \int p\, dG(\lambda, p)$. -/
theorem exists_weightedMarginal_approx_latentMean (G : Measure (ℝ × ℝ)) [IsProbabilityMeasure G]
    (hsupp : G {θ : ℝ × ℝ | 0 < θ.1 ∧ 0 ≤ θ.2 ∧ θ.2 ≤ 1}ᶜ = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (α : ℕ → ℝ),
      |(∑ k ∈ Finset.Icc 1 (m + 1), α k * weightedMarginal G k) -
        (∫ θ : ℝ × ℝ, θ.2 ∂G)| < ε := by
  have hsupp0 : G {θ : ℝ × ℝ | 0 ≤ θ.1 ∧ 0 ≤ θ.2 ∧ θ.2 ≤ 1}ᶜ = 0 :=
    measure_mono_null (show {θ : ℝ × ℝ | 0 ≤ θ.1 ∧ 0 ≤ θ.2 ∧ θ.2 ≤ 1}ᶜ ⊆
      {θ : ℝ × ℝ | 0 < θ.1 ∧ 0 ≤ θ.2 ∧ θ.2 ≤ 1}ᶜ from fun _ h h' ↦ h ⟨h'.1.le, h'.2⟩) hsupp
  have hint_all : ∀ k : ℕ, 1 ≤ k → ∀ x ∈ Finset.range (k + 1),
      Integrable (fun θ : ℝ × ℝ ↦ poissonStrataKernel θ (x, k)) G :=
    fun k _ x _ ↦ integrable_poissonStrataKernel G hsupp x k
  rcases Metric.tendsto_atTop.mp (hasSum_weightedMarginal G hsupp0 hint_all).tendsto_sum_nat
    (ε / 2) (half_pos hε) with ⟨N, hN⟩
  have htail : |(∑ k ∈ Finset.Icc 1 (N + 1), weightedMarginal G k) -
      ((∫ θ : ℝ × ℝ, θ.2 ∂G) - ∫ θ : ℝ × ℝ, θ.2 * Real.exp (-θ.1) ∂G)| < ε / 2 := by
    have h := hN (N + 2) (by omega); rw [Real.dist_eq] at h
    have hsum_eq : (∑ k ∈ Finset.range (N + 2), if 1 ≤ k then weightedMarginal G k else 0) =
        ∑ k ∈ Finset.Icc 1 (N + 1), weightedMarginal G k := by
      rw [show Finset.range (N + 2) = insert 0 (Finset.Icc 1 (N + 1)) by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega,
        Finset.sum_insert (by simp)]
      simp only [not_le.mpr zero_lt_one, ↓reduceIte, zero_add]
      exact Finset.sum_congr rfl fun k hk ↦ by simp [(Finset.mem_Icc.mp hk).1]
    rwa [hsum_eq] at h
  rcases exists_poly_approx_weighted_exp_neg G hsupp measurable_snd
    (fun _ _ h2 h3 ↦ ⟨h2, h3⟩) (half_pos hε) with ⟨P, hP0, hP_lt⟩
  let m : ℕ := max N P.natDegree
  let α : ℕ → ℝ := fun k ↦ (if k ≤ N + 1 then 1 else 0) + P.coeff k * (k.factorial : ℝ)
  refine ⟨m, α, ?_⟩
  have hsum1 : (∑ k ∈ Finset.Icc 1 (m + 1), (if k ≤ N + 1 then (1 : ℝ) else 0) *
      weightedMarginal G k) = ∑ k ∈ Finset.Icc 1 (N + 1), weightedMarginal G k := by
    rw [← Finset.sum_subset (Finset.Icc_subset_Icc_right (by omega : N + 1 ≤ m + 1))]
    · exact Finset.sum_congr rfl fun k hk ↦ by simp [(Finset.mem_Icc.mp hk).2]
    · intro k hk hkn; simp only [Finset.mem_Icc] at hk hkn
      simp [show ¬ k ≤ N + 1 from fun h ↦ hkn ⟨hk.1, h⟩]
  have hint_Pt : ∀ k ∈ Finset.Icc 1 (m + 1), Integrable (fun θ : ℝ × ℝ ↦
      θ.2 * (P.coeff k * θ.1 ^ k) * Real.exp (-θ.1)) G := fun k hk ↦ by
    have hk1 := (Finset.mem_Icc.mp hk).1
    have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    refine ((integrable_finsetSum _ fun x _ ↦ (integrable_poissonStrataKernel G hsupp x k).const_mul
      ((x : ℝ) / (k : ℝ))).const_mul (P.coeff k * (k.factorial : ℝ))).congr (ae_of_all _ fun θ ↦ by
        dsimp only; rw [sum_div_mul_poissonStrataKernel θ hk1]; field_simp [hfac])
  have hpt_P (θ : ℝ × ℝ) : (∑ k ∈ Finset.Icc 1 (m + 1),
      θ.2 * (P.coeff k * θ.1 ^ k) * Real.exp (-θ.1)) = θ.2 * P.eval θ.1 * Real.exp (-θ.1) := by
    rw [eval_eq_sum_Icc_of_eval_zero hP0 (by omega : P.natDegree ≤ m + 1), Finset.mul_sum,
      Finset.sum_mul]
  have hsum2 : (∑ k ∈ Finset.Icc 1 (m + 1),
      (P.coeff k * (k.factorial : ℝ)) * weightedMarginal G k) =
      ∫ θ : ℝ × ℝ, θ.2 * P.eval θ.1 * Real.exp (-θ.1) ∂G := by
    have hcongr : ∀ k ∈ Finset.Icc 1 (m + 1),
        (P.coeff k * (k.factorial : ℝ)) * weightedMarginal G k =
          ∫ θ : ℝ × ℝ, θ.2 * (P.coeff k * θ.1 ^ k) * Real.exp (-θ.1) ∂G := fun k hk ↦ by
      have hk1 := (Finset.mem_Icc.mp hk).1
      rw [weightedMarginal_eq_integral G hk1 (hint_all k hk1), ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
      have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      field_simp [hfac]
    rw [Finset.sum_congr rfl hcongr, ← integral_finsetSum _ hint_Pt]
    exact integral_congr_ae (ae_of_all _ hpt_P)
  have hint_pe : Integrable (fun θ : ℝ × ℝ ↦ θ.2 * Real.exp (-θ.1)) G :=
    Integrable.of_bound (measurable_snd.mul
      (Real.measurable_exp.comp measurable_fst.neg)).aestronglyMeasurable 1
      ((ae_iff.mpr hsupp).mono fun θ hθ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hθ.2.1 (Real.exp_nonneg _))]
        exact (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by linarith [hθ.1]))
          hθ.2.1).trans (by linarith [hθ.2.2]))
  have hpoly_diff : (∫ θ : ℝ × ℝ, θ.2 * P.eval θ.1 * Real.exp (-θ.1) ∂G) -
      ∫ θ : ℝ × ℝ, θ.2 * Real.exp (-θ.1) ∂G =
      ∫ θ : ℝ × ℝ, θ.2 * (P.eval θ.1 - 1) * Real.exp (-θ.1) ∂G := by
    rw [← integral_sub ((integrable_finsetSum _ hint_Pt).congr (ae_of_all _ hpt_P)) hint_pe]
    exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)
  rw [show (∑ k ∈ Finset.Icc 1 (m + 1), α k * weightedMarginal G k) =
      (∑ k ∈ Finset.Icc 1 (N + 1), weightedMarginal G k) +
      ∫ θ : ℝ × ℝ, θ.2 * P.eval θ.1 * Real.exp (-θ.1) ∂G by
      simp_rw [α, add_mul]; rw [Finset.sum_add_distrib, hsum1, hsum2],
    show ((∑ k ∈ Finset.Icc 1 (N + 1), weightedMarginal G k) +
      ∫ θ : ℝ × ℝ, θ.2 * P.eval θ.1 * Real.exp (-θ.1) ∂G) - ∫ θ : ℝ × ℝ, θ.2 ∂G =
      ((∑ k ∈ Finset.Icc 1 (N + 1), weightedMarginal G k) -
        ((∫ θ : ℝ × ℝ, θ.2 ∂G) - ∫ θ : ℝ × ℝ, θ.2 * Real.exp (-θ.1) ∂G)) +
      ((∫ θ : ℝ × ℝ, θ.2 * P.eval θ.1 * Real.exp (-θ.1) ∂G) -
        ∫ θ : ℝ × ℝ, θ.2 * Real.exp (-θ.1) ∂G) by ring, hpoly_diff]
  exact (abs_add_le _ _).trans_lt ((add_lt_add htail hP_lt).trans_eq (add_halves ε))

/-- Zero-truncated stratum marginal density $\sum_{x=0}^k f_G(x, k) / (1 - f_G(0, 0))$. -/
@[expose] def truncatedStrataMarginal (G : Measure (ℝ × ℝ)) (k : ℕ) : ℝ :=
  (∑ x ∈ Finset.range (k + 1), mixtureDensity poissonStrataKernel G (x, k)) /
    (1 - mixtureDensity poissonStrataKernel G (0, 0))
/-- Zero-truncated size-weighted employment marginal $\tilde f_G(k) / (1 - f_G(0, 0))$. -/
@[expose] def truncatedWeightedMarginal (G : Measure (ℝ × ℝ)) (k : ℕ) : ℝ :=
  weightedMarginal G k / (1 - mixtureDensity poissonStrataKernel G (0, 0))
/-- **Example 9 (`\label{etatrunc}`, lines 675–684)**: if `A_m → η_G / (1 - p₀)` and
`B_m → p₀ / (1 - p₀)` with `1 - p₀ ≠ 0`, then `A_m / (1 + B_m) → η_G`. -/
theorem truncated_employment_functional_recovery {ηG p₀ : ℝ} (hp₀ : 1 - p₀ ≠ 0)
    {A B : ℕ → ℝ} (hA : Tendsto A atTop (𝓝 (ηG / (1 - p₀))))
    (hB : Tendsto B atTop (𝓝 (p₀ / (1 - p₀)))) :
    Tendsto (fun m : ℕ ↦ A m / (1 + B m)) atTop (𝓝 ηG) := by
  have hsum : 1 + p₀ / (1 - p₀) = 1 / (1 - p₀) := by field_simp [hp₀]; ring
  have hlim := hA.div (tendsto_const_nhds.add hB) (by rw [hsum]; exact one_div_ne_zero hp₀)
  rwa [show (ηG / (1 - p₀)) / (1 + p₀ / (1 - p₀)) = ηG by rw [hsum]; field_simp [hp₀]] at hlim

/-- **Example 9 (`\eqref{679}`)**: finite linear combinations of `truncatedStrataMarginal G k`
approximate $f_G(0, 0) / (1 - f_G(0, 0))$ arbitrarily closely. -/
theorem exists_truncatedStrataMarginal_approx_zero_odds (G : Measure (ℝ × ℝ))
    [IsProbabilityMeasure G] (hsupp : G {θ : ℝ × ℝ | 0 < θ.1 ∧ 0 ≤ θ.2 ∧ θ.2 ≤ 1}ᶜ = 0)
    (hden : 1 - mixtureDensity poissonStrataKernel G (0, 0) ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (α : ℕ → ℝ),
      |(∑ k ∈ Finset.Icc 1 (m + 1), α k * truncatedStrataMarginal G k) -
        mixtureDensity poissonStrataKernel G (0, 0) /
          (1 - mixtureDensity poissonStrataKernel G (0, 0))| < ε := by
  let d := 1 - mixtureDensity poissonStrataKernel G (0, 0); have hd_pos := abs_pos.mpr hden
  rcases exists_poly_approx_weighted_exp_neg G hsupp (w := fun _ ↦ (1 : ℝ)) measurable_const
    (fun _ _ _ _ ↦ ⟨zero_le_one, le_rfl⟩) (mul_pos hε hd_pos) with ⟨P, hP0, hP_lt⟩
  let m := P.natDegree; let α (k : ℕ) := P.coeff k * (k.factorial : ℝ)
  refine ⟨m, α, ?_⟩
  have hpt (θ : ℝ × ℝ) : (∑ k ∈ Finset.Icc 1 (m + 1),
      α k * ∑ x ∈ Finset.range (k + 1), poissonStrataKernel θ (x, k)) =
      P.eval θ.1 * Real.exp (-θ.1) := by
    have hst (k : ℕ) : (∑ x ∈ Finset.range (k + 1), poissonStrataKernel θ (x, k)) =
        Real.exp (-θ.1) * θ.1 ^ k / (k.factorial : ℝ) := by
      have h := add_pow θ.2 (1 - θ.2) k; rw [add_sub_cancel, one_pow] at h
      rw [← mul_one (Real.exp (-θ.1) * θ.1 ^ k / (k.factorial : ℝ)), h, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x hx ↦ by
        rw [poissonStrataKernel_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hx))]; ring
    simp_rw [hst]; rw [eval_eq_sum_Icc_of_eval_zero hP0 (Nat.le_succ m), Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    dsimp only [α]; field_simp [hfac]
  have hint_sum : Integrable (fun θ : ℝ × ℝ ↦ ∑ k ∈ Finset.Icc 1 (m + 1),
      α k * ∑ x ∈ Finset.range (k + 1), poissonStrataKernel θ (x, k)) G :=
    integrable_finsetSum _ fun k _ ↦
      (integrable_finsetSum _ fun x _ ↦ integrable_poissonStrataKernel G hsupp x k).const_mul (α k)
  have hsum_num : (∑ k ∈ Finset.Icc 1 (m + 1),
      α k * ∑ x ∈ Finset.range (k + 1), mixtureDensity poissonStrataKernel G (x, k)) =
      ∫ θ : ℝ × ℝ, P.eval θ.1 * Real.exp (-θ.1) ∂G := by
    simp_rw [mixtureDensity_apply, ← integral_finsetSum _ fun x _ ↦
      integrable_poissonStrataKernel G hsupp x _, ← integral_const_mul]
    rw [← integral_finsetSum _ fun k _ ↦
      (integrable_finsetSum _ fun x _ ↦ integrable_poissonStrataKernel G hsupp x k).const_mul _]
    exact integral_congr_ae (ae_of_all _ hpt)
  have hint_exp : Integrable (fun θ : ℝ × ℝ ↦ Real.exp (-θ.1)) G :=
    Integrable.of_bound (Real.measurable_exp.comp measurable_fst.neg).aestronglyMeasurable 1
      ((ae_iff.mpr hsupp).mono fun θ hθ ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_one_iff.mpr (by linarith [hθ.1]))
  rw [show (∑ k ∈ Finset.Icc 1 (m + 1), α k * truncatedStrataMarginal G k) =
      (∫ θ : ℝ × ℝ, P.eval θ.1 * Real.exp (-θ.1) ∂G) / d by
      simp_rw [truncatedStrataMarginal, ← mul_div_assoc]; rw [← Finset.sum_div, hsum_num],
    show mixtureDensity poissonStrataKernel G (0, 0) / d = (∫ θ : ℝ × ℝ, Real.exp (-θ.1) ∂G) / d by
      congr 1; simp [mixtureDensity_apply, poissonStrataKernel_of_le le_rfl],
    ← sub_div, abs_div, div_lt_iff₀ hd_pos, ← integral_sub (hint_sum.congr (ae_of_all _ hpt))
      hint_exp]
  simpa only [one_mul, sub_mul] using hP_lt

/-- **Example 9 (`\label{etatrunc}`, lines 674–684)**: ratios of finite linear combinations of
`truncatedWeightedMarginal` and `truncatedStrataMarginal` converge to $\eta_G = \int p\, dG$. -/
theorem exists_truncated_employment_approx_latentMean (G : Measure (ℝ × ℝ)) [IsProbabilityMeasure G]
    (hsupp : G {θ : ℝ × ℝ | 0 < θ.1 ∧ 0 ≤ θ.2 ∧ θ.2 ≤ 1}ᶜ = 0)
    (hden : 1 - mixtureDensity poissonStrataKernel G (0, 0) ≠ 0) :
    ∃ (m₁ m₂ : ℕ → ℕ) (α₁ α₂ : ℕ → ℕ → ℝ), Tendsto (fun r : ℕ ↦
      (∑ k ∈ Finset.Icc 1 (m₁ r + 1), α₁ r k * truncatedWeightedMarginal G k) /
        (1 + ∑ k ∈ Finset.Icc 1 (m₂ r + 1), α₂ r k * truncatedStrataMarginal G k))
      atTop (𝓝 (∫ θ : ℝ × ℝ, θ.2 ∂G)) := by
  let d := 1 - mixtureDensity poissonStrataKernel G (0, 0); have hd_pos := abs_pos.mpr hden
  choose m₁ α₁ hA using fun r : ℕ ↦ show ∃ (m : ℕ) (α : ℕ → ℝ),
      |(∑ k ∈ Finset.Icc 1 (m + 1), α k * truncatedWeightedMarginal G k) -
        (∫ θ : ℝ × ℝ, θ.2 ∂G) / d| < ((r : ℝ) + 1)⁻¹ by
    rcases exists_weightedMarginal_approx_latentMean G hsupp
      (mul_pos (inv_pos.mpr (by positivity : (0 : ℝ) < (r : ℝ) + 1)) hd_pos) with ⟨m, α, hm⟩
    exact ⟨m, α, by
      rw [show (∑ k ∈ Finset.Icc 1 (m + 1), α k * truncatedWeightedMarginal G k) =
          (∑ k ∈ Finset.Icc 1 (m + 1), α k * weightedMarginal G k) / d by
          simp_rw [truncatedWeightedMarginal, ← mul_div_assoc]; rw [← Finset.sum_div],
        ← sub_div, abs_div, div_lt_iff₀ hd_pos]; exact hm⟩
  choose m₂ α₂ hB using fun r : ℕ ↦ exists_truncatedStrataMarginal_approx_zero_odds G hsupp hden
    (inv_pos.mpr (by positivity : (0 : ℝ) < (r : ℝ) + 1))
  have hlim : ∀ {f : ℕ → ℝ} {L : ℝ}, (∀ r, |f r - L| < ((r : ℝ) + 1)⁻¹) →
      Tendsto f atTop (𝓝 L) := fun hf ↦ Metric.tendsto_atTop.mpr fun ε hε ↦
    let ⟨N, hN⟩ := exists_nat_one_div_lt hε; ⟨N, fun r hr ↦ by
      rw [Real.dist_eq]; exact (hf r).trans (((inv_le_inv₀ (by positivity : (0 : ℝ) < (r : ℝ) + 1)
        (by positivity : (0 : ℝ) < (N : ℝ) + 1)).mpr (by exact_mod_cast Nat.add_le_add_right hr 1)
        ).trans_lt (by simpa [one_div] using hN))⟩
  exact ⟨m₁, m₂, α₁, α₂, truncated_employment_functional_recovery hden (hlim hA) (hlim hB)⟩
end LaguerreEmploymentModel
end Papers.arxiv_2607_07516
