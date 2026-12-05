module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hyun-Young Park, Si-Hyeon Lee, "Optimal
   Regret Exponents for Bayesian Statistical Decision Problems", arXiv:2606.08895 (v1),
   https://arxiv.org/abs/2606.08895, DOI: https://doi.org/10.1109/LSP.2026.3715442. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_08895.ChernoffContinuity

import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Multivariate Chernoff Error Exponent for Hypothesis Exclusion

This module proves the exact asymptotic error exponent for Bayesian Hypothesis Exclusion
(Section III-C, Equation (7), , `main.tex:165`; Mishra, Nussbaum, and Wilde
2024, Theorem 6) and its subset-restricted pointwise minimum integral counterpart used in Section V
(Equations (35)–(37), `main.tex:342–354`).

## Main declarations

- `Papers.arxiv_2606_08895.tendsto_integral_prodFn_abs_empiricalMean_zero`: $L^1$ Weak Law of
  Large Numbers for weighted product integrals $\int q^{\otimes n}(x^n) |\frac{1}{n} \sum_i Y(x_i)|
  \, d\mu^{\otimes n} \to 0$.
- `Papers.arxiv_2606_08895.tendsto_rpow_integral_sInf_jointDensity`,
  `Papers.arxiv_2606_08895.tendsto_neg_div_log_integral_sInf_jointDensity`:
  $\lim_{n \to \infty} (\int \min_{h \in T} p(h, x^n)\, d\mu^{\otimes n})^{1/n} =
  \mathrm{chernoffAffinity}\, P\, T$ and
  $\lim_{n \to \infty} -\frac{1}{n} \log \int \min_{h \in T} p(h, x^n)\, d\mu^{\otimes n} =
  C(P|_T)$.
- `Papers.arxiv_2606_08895.optBayesRisk_heLoss_eq_integral_sInf_jointDensity`,
  `Papers.arxiv_2606_08895.integral_sInf_jointDensity_eq_sum_mul_optBayesRisk_heLoss`:
  integral and subset-restriction identities (Equations (35)–(36), `main.tex:342–349`).
- `Papers.arxiv_2606_08895.tendsto_rpow_optBayesRisk_heLoss`,
  `Papers.arxiv_2606_08895.tendsto_neg_div_log_optBayesRisk_heLoss`:
  **Equation (7) (, `main.tex:165`)**:
  $\lim_{n \to \infty} -\frac{1}{n} \log R_n(P, \eta, \ell_{\mathrm{HE}(\mathcal{H})}) = C(P)$.
-/

@[expose] public section

namespace Papers.arxiv_2606_08895

open MeasureTheory Real Set Filter
open scoped ENNReal NNReal BigOperators Topology

/-! ### $L^1$ Weak Law of Large Numbers for Weighted Product Integrals -/

section WeightedProductWLLN

variable {X : Type*} [MeasurableSpace X]

/-- Single-coordinate marginal integral under a probability density $q$ on $\mu^{\otimes n}$:
$\int_{\mathcal{X}^n} q^{\otimes n}(x^n) f(x_i)\, d\mu^{\otimes n}(x^n) = \int_{\mathcal{X}} q(y)
f(y)\, d\mu(y)$. -/
theorem integral_prodFn_mul_coord {μ : Measure X} [SigmaFinite μ]
    {q : X → ℝ} (hq_int : Integrable q μ) (hq_one : ∫ y, q y ∂μ = 1)
    {f : X → ℝ} (hf_int : Integrable (fun y ↦ q y * f y) μ) {n : ℕ} (i : Fin n) :
    Integrable (fun x : Fin n → X ↦ prodFn n q x * f (x i)) (Measure.pi fun _ : Fin n ↦ μ) ∧
      (∫ x : Fin n → X, prodFn n q x * f (x i) ∂Measure.pi fun _ : Fin n ↦ μ) =
        ∫ y : X, q y * f y ∂μ := by
  let F : Fin n → X → ℝ := fun j y ↦ if j = i then q y * f y else q y
  have hF_int (j : Fin n) : Integrable (F j) μ := by dsimp [F]; split_ifs; exacts [hf_int, hq_int]
  have hF_prod (x : Fin n → X) : (∏ j : Fin n, F j (x j)) = prodFn n q x * f (x i) := by
    have hfactor (j : Fin n) : F j (x j) = q (x j) * (if j = i then f (x j) else 1) := by
      dsimp [F]; split_ifs <;> ring
    simp_rw [hfactor, Finset.prod_mul_distrib, prodFn_def, Finset.prod_ite_eq',
      Finset.mem_univ, ite_true]
  obtain ⟨hint, heq⟩ := integral_prod_pi μ n F hF_int
  simp_rw [hF_prod] at hint heq; refine ⟨hint, heq.trans ?_⟩
  have hterm (j : Fin n) : (∫ y : X, F j y ∂μ) = if j = i then ∫ y : X, q y * f y ∂μ else 1 := by
    dsimp [F]; split_ifs; exacts [rfl, hq_one]
  simp_rw [hterm, Finset.prod_ite_eq', Finset.mem_univ, ite_true]

/-- Pairwise coordinate integral under a probability density $q$ on $\mu^{\otimes n}$ for a
bounded centered function $B$: vanishes for $i \neq k$ and equals $\int q(y) B(y)^2\, d\mu(y)$
for $i = k$. -/
private lemma integral_prodFn_mul_coord_pair {μ : Measure X} [SigmaFinite μ]
    {q : X → ℝ} (hq_nn : ∀ y, 0 ≤ q y) (hq_int : Integrable q μ) (hq_one : ∫ y, q y ∂μ = 1)
    {B : X → ℝ} (hB_meas : Measurable B) {M : ℝ} (hM : 0 ≤ M) (hB_bdd : ∀ y, |B y| ≤ M)
    (hB_zero : ∫ y, q y * B y ∂μ = 0) {n : ℕ} (i k : Fin n) :
    Integrable (fun x : Fin n → X ↦ prodFn n q x * (B (x i) * B (x k)))
        (Measure.pi fun _ : Fin n ↦ μ) ∧
      (∫ x : Fin n → X, prodFn n q x * (B (x i) * B (x k)) ∂Measure.pi fun _ : Fin n ↦ μ) =
        if i = k then ∫ y : X, q y * (B y * B y) ∂μ else 0 := by
  have hqB_int : Integrable (fun y ↦ q y * B y) μ :=
    (hq_int.mul_const M).mono' (hq_int.1.mul hB_meas.aestronglyMeasurable)
      (Eventually.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hq_nn y)]
        exact mul_le_mul_of_nonneg_left (hB_bdd y) (hq_nn y))
  have hqB2_int : Integrable (fun y ↦ q y * (B y * B y)) μ :=
    (hq_int.mul_const (M * M)).mono' (hq_int.1.mul (hB_meas.mul hB_meas).aestronglyMeasurable)
      (Eventually.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hq_nn y)]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (hB_bdd y) (hB_bdd y) (abs_nonneg _) hM) (hq_nn y))
  let F : Fin n → X → ℝ := fun j y ↦ q y * (if j = i then B y else 1) * (if j = k then B y else 1)
  have hF_int (j : Fin n) : Integrable (F j) μ := by
    dsimp [F]; split_ifs
    · simpa [mul_assoc] using hqB2_int
    · simpa using hqB_int
    · simpa using hqB_int
    · simpa using hq_int
  have hF_prod (x : Fin n → X) : (∏ j : Fin n, F j (x j)) = prodFn n q x * (B (x i) * B (x k)) := by
    dsimp [F]; simp_rw [Finset.prod_mul_distrib, prodFn_def, Finset.prod_ite_eq',
      Finset.mem_univ, ite_true, mul_assoc]
  obtain ⟨hint, heq⟩ := integral_prod_pi μ n F hF_int
  simp_rw [hF_prod] at hint heq; refine ⟨hint, heq.trans ?_⟩
  by_cases hik : i = k
  · subst hik; rw [ite_eq_left rfl]
    have hterm (j : Fin n) :
        (∫ y : X, F j y ∂μ) = if j = i then ∫ y : X, q y * (B y * B y) ∂μ else 1 := by
      dsimp [F]; by_cases hji : j = i <;> simp [hji, mul_assoc, hq_one]
    simp_rw [hterm, Finset.prod_ite_eq', Finset.mem_univ, ite_true]
  · rw [ite_eq_right hik]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_; dsimp [F]; simp [hik, hB_zero]

/-- Second-moment bound for the empirical mean of a bounded centered function $B$ under
$q^{\otimes n}$:
$\int_{\mathcal{X}^n} q^{\otimes n}(x^n) \left(\frac{1}{n} \sum_{i=0}^{n-1} B(x_i)\right)^2
d\mu^{\otimes n}(x^n) \le \frac{M^2}{n}$. -/
private lemma integral_prodFn_mul_sq_empiricalMean_le {μ : Measure X} [SigmaFinite μ]
    {q : X → ℝ} (hq_nn : ∀ y, 0 ≤ q y) (hq_int : Integrable q μ) (hq_one : ∫ y, q y ∂μ = 1)
    {B : X → ℝ} (hB_meas : Measurable B) {M : ℝ} (hM : 0 ≤ M) (hB_bdd : ∀ y, |B y| ≤ M)
    (hB_zero : ∫ y, q y * B y ∂μ = 0) {n : ℕ} (hn : 0 < n) :
    Integrable (fun x : Fin n → X ↦ prodFn n q x * ((1 / (n : ℝ)) * ∑ i : Fin n, B (x i)) ^ 2)
        (Measure.pi fun _ : Fin n ↦ μ) ∧
      (∫ x : Fin n → X, prodFn n q x * ((1 / (n : ℝ)) * ∑ i : Fin n, B (x i)) ^ 2
        ∂Measure.pi fun _ : Fin n ↦ μ) ≤ M ^ 2 / (n : ℝ) := by
  have hpair :=
    integral_prodFn_mul_coord_pair hq_nn hq_int hq_one hB_meas hM hB_bdd hB_zero (n := n)
  have hexp (x : Fin n → X) : prodFn n q x * ((1 / (n : ℝ)) * ∑ i : Fin n, B (x i)) ^ 2 =
      (1 / (n : ℝ) ^ 2) * ∑ i : Fin n, ∑ k : Fin n, prodFn n q x * (B (x i) * B (x k)) := by
    rw [mul_pow, one_div_pow, sq (∑ i : Fin n, B (x i)), Finset.sum_mul]
    simp_rw [Finset.mul_sum]; ring_nf
  have hint_sum : Integrable
      (fun x : Fin n → X ↦ ∑ i : Fin n, ∑ k : Fin n, prodFn n q x * (B (x i) * B (x k)))
      (Measure.pi fun _ : Fin n ↦ μ) :=
    integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun k _ ↦ (hpair i k).1
  refine ⟨by simp_rw [hexp]; exact hint_sum.const_mul _, ?_⟩
  simp_rw [hexp]
  rw [integral_const_mul, integral_finsetSum _ fun i _ ↦
    integrable_finsetSum _ fun k _ ↦ (hpair i k).1]
  have hinner (i : Fin n) : (∫ x : Fin n → X, (∑ k : Fin n, prodFn n q x * (B (x i) * B (x k)))
      ∂Measure.pi fun _ : Fin n ↦ μ) = ∫ y : X, q y * (B y * B y) ∂μ := by
    rw [integral_finsetSum _ fun k _ ↦ (hpair i k).1]
    simp_rw [(hpair i _).2, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hB2_le : (∫ y : X, q y * (B y * B y) ∂μ) ≤ M ^ 2 := by
    refine (integral_mono ?_ (hq_int.mul_const (M ^ 2)) fun y ↦ ?_).trans (le_of_eq ?_)
    · refine (hq_int.mul_const (M ^ 2)).mono'
        (hq_int.1.mul (hB_meas.mul hB_meas).aestronglyMeasurable) (Eventually.of_forall fun y ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hq_nn y), sq]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (hB_bdd y) (hB_bdd y) (abs_nonneg _) hM) (hq_nn y)
    · refine mul_le_mul_of_nonneg_left ?_ (hq_nn y)
      rw [← abs_mul_abs_self (B y), sq]
      exact mul_le_mul (hB_bdd y) (hB_bdd y) (abs_nonneg _) hM
    · rw [integral_mul_const, hq_one, one_mul]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hB2_le hn_pos.le) (by positivity)).trans (le_of_eq ?_)
  field_simp

/-- Elementary quadratic upper bound on $|u|$: for any $\eta > 0$ and $u \in \mathbb{R}$,
$|u| \le \eta + u^2 / \eta$. -/
private lemma abs_le_add_sq_div (u : ℝ) {η : ℝ} (hη : 0 < η) : |u| ≤ η + u ^ 2 / η := by
  have h1 : |u| * η ≤ η ^ 2 + u ^ 2 := by
    nlinarith [sq_nonneg (|u| - η), abs_nonneg u, sq_abs u]
  have h2 : (η ^ 2 + u ^ 2) / η = η + u ^ 2 / η := by field_simp
  rwa [← h2, le_div_iff₀ hη]

/-- Integrability of $x^n \mapsto q^{\otimes n}(x^n)
\left|\frac{1}{n} \sum_{i=0}^{n-1} Y(x_i)\right|$ under $\mu^{\otimes n}$ whenever $q \cdot Y$ is
$\mu$-integrable. -/
theorem integrable_prodFn_mul_abs_empiricalMean {μ : Measure X} [SigmaFinite μ]
    {q : X → ℝ} (hq_meas : Measurable q) (hq_nn : ∀ y, 0 ≤ q y)
    (hq_int : Integrable q μ) (hq_one : ∫ y, q y ∂μ = 1)
    {Y : X → ℝ} (hY_meas : Measurable Y) (hY_int : Integrable (fun y ↦ q y * Y y) μ) (n : ℕ) :
    Integrable (fun x : Fin n → X ↦ prodFn n q x * |(1 / (n : ℝ)) * ∑ i : Fin n, Y (x i)|)
      (Measure.pi fun _ : Fin n ↦ μ) := by
  have hY_abs_int : Integrable (fun y ↦ q y * |Y y|) μ := by
    have heq : (fun y ↦ q y * |Y y|) = fun y ↦ |q y * Y y| := by
      ext y; rw [abs_mul, abs_of_nonneg (hq_nn y)]
    rw [heq]; exact hY_int.abs
  have hsum_int : Integrable
      (fun x : Fin n → X ↦ (1 / (n : ℝ)) * ∑ i : Fin n, prodFn n q x * |Y (x i)|)
      (Measure.pi fun _ : Fin n ↦ μ) :=
    (integrable_finsetSum _ fun i _ ↦
      (integral_prodFn_mul_coord hq_int hq_one hY_abs_int i).1).const_mul _
  have hmeas : Measurable
      (fun x : Fin n → X ↦ prodFn n q x * |(1 / (n : ℝ)) * ∑ i : Fin n, Y (x i)|) :=
    (measurable_prodFn hq_meas).mul (continuous_abs.measurable.comp
      (measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
        hY_meas.comp (measurable_pi_apply i))))
  refine hsum_int.mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
  have hprod_nn : 0 ≤ prodFn n q x := prodFn_nonneg hq_nn x
  rw [Real.norm_of_nonneg (mul_nonneg hprod_nn (abs_nonneg _)), abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ 1 / (n : ℝ)), ← mul_left_comm, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hprod_nn) (by positivity)

/-- **$L^1$ Weak Law of Large Numbers for weighted product integrals.** If $q \ge 0$ is a
measurable probability density with respect to $\mu$ ($\int q\, d\mu = 1$) and $Y : \mathcal{X} \to
\mathbb{R}$ is measurable with $q \cdot Y$ $\mu$-integrable and $\int q(y) Y(y)\, d\mu(y) = 0$,
then $\lim_{n \to \infty} \int_{\mathcal{X}^n} q^{\otimes n}(x^n)
\left|\frac{1}{n} \sum_{i=0}^{n-1} Y(x_i)\right| d\mu^{\otimes n}(x^n) = 0$. -/
theorem tendsto_integral_prodFn_abs_empiricalMean_zero {μ : Measure X} [SigmaFinite μ]
    {q : X → ℝ} (hq_meas : Measurable q) (hq_nn : ∀ y, 0 ≤ q y)
    (hq_int : Integrable q μ) (hq_one : ∫ y, q y ∂μ = 1)
    {Y : X → ℝ} (hY_meas : Measurable Y) (hY_int : Integrable (fun y ↦ q y * Y y) μ)
    (hY_zero : ∫ y, q y * Y y ∂μ = 0) :
    Tendsto (fun n : ℕ ↦ ∫ x : Fin n → X,
        prodFn n q x * |(1 / (n : ℝ)) * ∑ i : Fin n, Y (x i)|
        ∂Measure.pi fun _ : Fin n ↦ μ) atTop (𝓝 0) := by
  have hY_abs_int : Integrable (fun y ↦ q y * |Y y|) μ := by
    have heq : (fun y ↦ q y * |Y y|) = fun y ↦ |q y * Y y| := by
      ext y; rw [abs_mul, abs_of_nonneg (hq_nn y)]
    rw [heq]; exact hY_int.abs
  let B : ℕ → X → ℝ := fun k ↦ {y : X | |Y y| ≤ (k : ℝ)}.indicator Y
  let R : ℕ → X → ℝ := fun k y ↦ Y y - B k y
  have hB_meas (k : ℕ) : Measurable (B k) :=
    hY_meas.indicator (measurableSet_le (continuous_abs.measurable.comp hY_meas) measurable_const)
  have hR_meas (k : ℕ) : Measurable (R k) := hY_meas.sub (hB_meas k)
  have hB_bdd (k : ℕ) (y : X) : |B k y| ≤ (k : ℝ) := by
    dsimp [B]; by_cases hy : y ∈ {y' : X | |Y y'| ≤ (k : ℝ)}
    · rw [Set.indicator_of_mem hy]; exact hy
    · rw [Set.indicator_of_notMem hy, abs_zero]; positivity
  have hR_le (k : ℕ) (y : X) : |R k y| ≤ |Y y| := by
    dsimp [R, B]; by_cases hy : y ∈ {y' : X | |Y y'| ≤ (k : ℝ)}
    · rw [Set.indicator_of_mem hy, sub_self, abs_zero]; exact abs_nonneg _
    · rw [Set.indicator_of_notMem hy, sub_zero]
  have hqR_int (k : ℕ) : Integrable (fun y ↦ q y * |R k y|) μ :=
    hY_abs_int.mono'
      (hq_meas.mul (continuous_abs.measurable.comp (hR_meas k))).aestronglyMeasurable
      (Eventually.of_forall fun y ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (hq_nn y) (abs_nonneg _))]
        exact mul_le_mul_of_nonneg_left (hR_le k y) (hq_nn y))
  have hqR_lim : Tendsto (fun k : ℕ ↦ ∫ y, q y * |R k y| ∂μ) atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∫ _y : X, (0 : ℝ) ∂μ := by simp
    rw [h0]
    refine tendsto_integral_of_dominated_convergence (fun y ↦ q y * |Y y|)
      (fun k ↦ (hq_meas.mul (continuous_abs.measurable.comp (hR_meas k))).aestronglyMeasurable)
      hY_abs_int (fun k ↦ Eventually.of_forall fun y ↦ ?_) (Eventually.of_forall fun y ↦ ?_)
    · rw [Real.norm_of_nonneg (mul_nonneg (hq_nn y) (abs_nonneg _))]
      exact mul_le_mul_of_nonneg_left (hR_le k y) (hq_nn y)
    · refine tendsto_nhds_of_eventually_eq ?_
      obtain ⟨K, hK⟩ := exists_nat_gt |Y y|
      filter_upwards [eventually_ge_atTop K] with k hk
      have hy : y ∈ {y' : X | |Y y'| ≤ (k : ℝ)} := hK.le.trans (Nat.cast_le.mpr hk)
      dsimp [R, B]; rw [Set.indicator_of_mem hy, sub_self, abs_zero, mul_zero]
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hqR_lim) (ε / 4) (by positivity)
  have hRK_lt : ∫ y, q y * |R K y| ∂μ < ε / 4 := by
    have := hK K le_rfl
    rwa [Real.dist_eq, sub_zero,
      abs_of_nonneg (integral_nonneg fun y ↦ mul_nonneg (hq_nn y) (abs_nonneg _))] at this
  have hqBK_int : Integrable (fun y ↦ q y * B K y) μ :=
    (hq_int.mul_const (K : ℝ)).mono' (hq_meas.mul (hB_meas K)).aestronglyMeasurable
      (Eventually.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hq_nn y)]
        exact mul_le_mul_of_nonneg_left (hB_bdd K y) (hq_nn y))
  have hqRK_int : Integrable (fun y ↦ q y * R K y) μ := by
    have : (fun y ↦ q y * R K y) = fun y ↦ q y * Y y - q y * B K y := by ext y; dsimp [R]; ring
    rw [this]; exact hY_int.sub hqBK_int
  let mK := ∫ y, q y * B K y ∂μ
  have hmK_eq : mK = -∫ y, q y * R K y ∂μ := by
    have hsum : (∫ y, q y * B K y ∂μ) + ∫ y, q y * R K y ∂μ = 0 := by
      rw [← integral_add hqBK_int hqRK_int]
      have : (fun y ↦ q y * B K y + q y * R K y) = fun y ↦ q y * Y y := by ext y; dsimp [R]; ring
      rw [this, hY_zero]
    linarith
  have hmK_lt : |mK| < ε / 4 := by
    rw [hmK_eq, abs_neg]
    refine abs_integral_le_integral_abs.trans_lt (lt_of_eq_of_lt ?_ hRK_lt)
    exact integral_congr_ae (Eventually.of_forall fun y ↦ by
      dsimp only; rw [abs_mul, abs_of_nonneg (hq_nn y)])
  let Btilde : X → ℝ := fun y ↦ B K y - mK
  let Rtilde : X → ℝ := fun y ↦ R K y + mK
  let M : ℝ := (K : ℝ) + |mK|
  have hM_nn : 0 ≤ M := by positivity
  have hBt_meas : Measurable Btilde := (hB_meas K).sub measurable_const
  have hRt_meas : Measurable Rtilde := (hR_meas K).add measurable_const
  have hBt_bdd (y : X) : |Btilde y| ≤ M :=
    (abs_sub (B K y) mK).trans (add_le_add (hB_bdd K y) le_rfl)
  have hBt_zero : ∫ y, q y * Btilde y ∂μ = 0 := by
    have : (fun y ↦ q y * Btilde y) = fun y ↦ q y * B K y - q y * mK := by
      ext y; dsimp [Btilde]; ring
    rw [this, integral_sub hqBK_int (hq_int.mul_const mK), integral_mul_const, hq_one, one_mul,
      sub_self]
  have hqRt_int : Integrable (fun y ↦ q y * |Rtilde y|) μ :=
    ((hqR_int K).add (hq_int.mul_const |mK|)).mono'
      (hq_meas.mul (continuous_abs.measurable.comp hRt_meas)).aestronglyMeasurable
      (Eventually.of_forall fun y ↦ by
        dsimp only [Pi.add_apply]
        rw [Real.norm_of_nonneg (mul_nonneg (hq_nn y) (abs_nonneg _)), ← mul_add]
        exact mul_le_mul_of_nonneg_left (abs_add_le (R K y) mK) (hq_nn y))
  have hqRt_lt : ∫ y, q y * |Rtilde y| ∂μ < ε / 2 := by
    calc
      (∫ y, q y * |Rtilde y| ∂μ) ≤ ∫ y, (q y * |R K y| + q y * |mK|) ∂μ :=
        integral_mono hqRt_int ((hqR_int K).add (hq_int.mul_const |mK|)) fun y ↦ by
          dsimp only [Pi.add_apply]; rw [← mul_add]
          exact mul_le_mul_of_nonneg_left (abs_add_le (R K y) mK) (hq_nn y)
      _ = (∫ y, q y * |R K y| ∂μ) + |mK| := by
        rw [integral_add (hqR_int K) (hq_int.mul_const |mK|), integral_mul_const, hq_one, one_mul]
      _ < ε / 4 + ε / 4 := add_lt_add hRK_lt hmK_lt
      _ = ε / 2 := by ring
  obtain ⟨N, hN⟩ := exists_nat_gt (16 * M ^ 2 / ε ^ 2 + 1)
  refine ⟨N + 1, fun n hn ↦ ?_⟩
  have hn_pos : 0 < n := Nat.lt_of_lt_of_le (Nat.succ_pos N) hn
  have hn_gt : 16 * M ^ 2 / ε ^ 2 + 1 < (n : ℝ) :=
    hN.trans_le (Nat.cast_le.mpr (le_trans (Nat.le_succ N) hn))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg
    (integral_nonneg fun x ↦ mul_nonneg (prodFn_nonneg hq_nn x) (abs_nonneg _))]
  obtain ⟨hint_sq, hle_sq⟩ := integral_prodFn_mul_sq_empiricalMean_le
    hq_nn hq_int hq_one hBt_meas hM_nn hBt_bdd hBt_zero hn_pos
  let f1 : (Fin n → X) → ℝ := fun x ↦ prodFn n q x * (ε / 4)
  let f2 : (Fin n → X) → ℝ := fun x ↦
    (4 / ε) * (prodFn n q x * ((1 / (n : ℝ)) * ∑ i : Fin n, Btilde (x i)) ^ 2)
  let f3 : (Fin n → X) → ℝ := fun x ↦ (1 / (n : ℝ)) * ∑ i : Fin n, prodFn n q x * |Rtilde (x i)|
  have hint_f1 : Integrable f1 (Measure.pi fun _ : Fin n ↦ μ) :=
    ((integral_prodFn_pi μ n hq_int).1).mul_const (ε / 4)
  have hint_f2 : Integrable f2 (Measure.pi fun _ : Fin n ↦ μ) := hint_sq.const_mul (4 / ε)
  have hint_f3 : Integrable f3 (Measure.pi fun _ : Fin n ↦ μ) :=
    (integrable_finsetSum _ fun i _ ↦
      (integral_prodFn_mul_coord hq_int hq_one hqRt_int i).1).const_mul _
  have hpt (x : Fin n → X) :
      prodFn n q x * |(1 / (n : ℝ)) * ∑ i : Fin n, Y (x i)| ≤ f1 x + f2 x + f3 x := by
    dsimp [f1, f2, f3]
    have hsplit : ((1 / (n : ℝ)) * ∑ i : Fin n, Y (x i)) =
        ((1 / (n : ℝ)) * ∑ i : Fin n, Btilde (x i)) +
          ((1 / (n : ℝ)) * ∑ i : Fin n, Rtilde (x i)) := by
      rw [← mul_add, ← Finset.sum_add_distrib]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; dsimp [Btilde, Rtilde, R]; ring
    have h1 : |(1 / (n : ℝ)) * ∑ i : Fin n, Y (x i)| ≤
        |(1 / (n : ℝ)) * ∑ i : Fin n, Btilde (x i)| +
          (1 / (n : ℝ)) * ∑ i : Fin n, |Rtilde (x i)| := by
      rw [hsplit]; refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / (n : ℝ))]
      exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    have h2 : |(1 / (n : ℝ)) * ∑ i : Fin n, Btilde (x i)| ≤
        ε / 4 + ((1 / (n : ℝ)) * ∑ i : Fin n, Btilde (x i)) ^ 2 / (ε / 4) :=
      abs_le_add_sq_div _ (by positivity)
    have hsum_R : prodFn n q x * ((1 / (n : ℝ)) * ∑ i : Fin n, |Rtilde (x i)|) =
        (1 / (n : ℝ)) * ∑ i : Fin n, prodFn n q x * |Rtilde (x i)| := by
      rw [mul_left_comm (prodFn n q x), Finset.mul_sum]
    calc
      prodFn n q x * |(1 / (n : ℝ)) * ∑ i : Fin n, Y (x i)| ≤
          prodFn n q x * ((ε / 4 + ((1 / (n : ℝ)) * ∑ i : Fin n, Btilde (x i)) ^ 2 / (ε / 4)) +
            (1 / (n : ℝ)) * ∑ i : Fin n, |Rtilde (x i)|) :=
        mul_le_mul_of_nonneg_left (h1.trans (add_le_add h2 le_rfl)) (prodFn_nonneg hq_nn x)
      _ = prodFn n q x * (ε / 4) +
            (4 / ε) * (prodFn n q x * ((1 / (n : ℝ)) * ∑ i : Fin n, Btilde (x i)) ^ 2) +
            (1 / (n : ℝ)) * ∑ i : Fin n, prodFn n q x * |Rtilde (x i)| := by
        rw [← hsum_R]; ring
  have hf1_int_eq : ∫ x, f1 x ∂(Measure.pi fun _ : Fin n ↦ μ) = ε / 4 := by
    dsimp [f1]; rw [integral_mul_const, (integral_prodFn_pi μ n hq_int).2, hq_one, one_pow, one_mul]
  have hf3_int_eq : ∫ x, f3 x ∂(Measure.pi fun _ : Fin n ↦ μ) = ∫ y, q y * |Rtilde y| ∂μ := by
    dsimp [f3]
    rw [integral_const_mul,
      integral_finsetSum _ fun i _ ↦ (integral_prodFn_mul_coord hq_int hq_one hqRt_int i).1]
    simp_rw [(integral_prodFn_mul_coord hq_int hq_one hqRt_int _).2,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_assoc, one_div_mul_cancel (Nat.cast_ne_zero.mpr hn_pos.ne'), one_mul]
  have hf2_le : ∫ x, f2 x ∂(Measure.pi fun _ : Fin n ↦ μ) ≤ (4 / ε) * (M ^ 2 / (n : ℝ)) := by
    dsimp [f2]; rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hle_sq (by positivity)
  have hf2_lt : (4 / ε) * (M ^ 2 / (n : ℝ)) < ε / 4 := by
    have hn_pos_r : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
    have h2 : 16 * M ^ 2 < (n : ℝ) * ε ^ 2 := (div_lt_iff₀ (sq_pos_of_pos hε)).mp (by linarith)
    rw [div_mul_div_comm, div_lt_div_iff₀ (mul_pos hε hn_pos_r) (by norm_num : (0 : ℝ) < 4)]
    nlinarith
  calc
    (∫ x : Fin n → X, prodFn n q x * |(1 / (n : ℝ)) * ∑ i : Fin n, Y (x i)|
        ∂Measure.pi fun _ : Fin n ↦ μ) ≤
        ∫ x : Fin n → X, (f1 x + f2 x + f3 x) ∂Measure.pi fun _ : Fin n ↦ μ :=
      integral_mono
        (integrable_prodFn_mul_abs_empiricalMean hq_meas hq_nn hq_int hq_one hY_meas hY_int n)
        ((hint_f1.add hint_f2).add hint_f3) hpt
    _ = (∫ x, f1 x ∂Measure.pi fun _ : Fin n ↦ μ) + (∫ x, f2 x ∂Measure.pi fun _ : Fin n ↦ μ) +
          (∫ x, f3 x ∂Measure.pi fun _ : Fin n ↦ μ) := by
      change (∫ x, ((f1 + f2) x + f3 x) ∂Measure.pi fun _ : Fin n ↦ μ) = _
      rw [integral_add (hint_f1.add hint_f2) hint_f3]
      change (∫ x, (f1 x + f2 x) ∂Measure.pi fun _ : Fin n ↦ μ) + _ = _
      rw [integral_add hint_f1 hint_f2]
    _ ≤ ε / 4 + (4 / ε) * (M ^ 2 / (n : ℝ)) + ∫ y, q y * |Rtilde y| ∂μ := by
      rw [hf1_int_eq, hf3_int_eq]; exact add_le_add (add_le_add le_rfl hf2_le) le_rfl
    _ < ε / 4 + ε / 4 + ε / 2 := add_lt_add (add_lt_add_of_le_of_lt le_rfl hf2_lt) hqRt_lt
    _ = ε := by ring

end WeightedProductWLLN

/-! ### Asymptotic Multivariate Chernoff Rate of $\int \min_{h \in T} p(h, x^n)\,
d\mu^{\otimes n}$ -/

section AsymptoticChernoffIntegral

variable {H X : Type*} [MeasurableSpace X]

/-- Pointwise linear-exponential lower bound: for any $a \ge 0$, $u \ge 0$, and $\varepsilon > 0$,
$\exp(-a \varepsilon) (1 - u / \varepsilon) \le \exp(-a u)$. -/
private lemma exp_neg_mul_ge_mul_one_sub {a u ε : ℝ} (ha : 0 ≤ a) (hu : 0 ≤ u) (hε : 0 < ε) :
    Real.exp (-a * ε) * (1 - u / ε) ≤ Real.exp (-a * u) := by
  by_cases hle : u ≤ ε
  · exact (mul_le_mul_of_nonneg_left (by linarith [div_nonneg hu hε.le]) (Real.exp_nonneg _)).trans
      ((mul_one _).le.trans (Real.exp_le_exp.mpr (by nlinarith)))
  · push Not at hle
    have hneg : 1 - u / ε < 0 := by rw [sub_lt_zero, lt_div_iff₀ hε, one_mul]; exact hle
    exact (mul_neg_of_pos_of_neg (Real.exp_pos _) hneg).le.trans (Real.exp_nonneg _)

/-- For any $c > 0$, $\lim_{n \to \infty} c^{1/n} = 1$. -/
private lemma tendsto_rpow_one_div_nat {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ c ^ (1 / (n : ℝ))) atTop (𝓝 1) := by
  have hexp : Tendsto (fun n : ℕ ↦ Real.exp (Real.log c / (n : ℝ))) atTop (𝓝 (Real.exp 0)) :=
    (Real.continuous_exp.tendsto 0).comp
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  rw [Real.exp_zero] at hexp
  exact hexp.congr fun n ↦ by rw [Real.rpow_def_of_pos hc, div_eq_mul_one_div]

private lemma tendsto_finset_sum_zero {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ ∑ i ∈ s, f i n) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    simp_rw [Finset.sum_insert hat]
    simpa using (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Pointwise lower bound on $\min_{h \in T} p(h, x^n)$ via the tilted density $q^* = g(\cdot, s^*)
/ \alpha$ and centered log-likelihood ratios $Y_h = Z_h - m_h$. -/
private lemma sInf_jointDensity_ge_tilted
    (P : H → Measure X) (μ : Measure X) {T : Finset H} (hT : T.Nonempty)
    {η : H → ℝ} (hη : ∀ h ∈ T, 0 < η h) {sStar : H → ℝ}
    {m : H → ℝ} (hm : ∀ h ∈ T, 0 ≤ m h) {α : ℝ} (hα : 0 < α)
    {ε : ℝ} (hε : 0 < ε) {n : ℕ} (hn : 0 < n) (x : Fin n → X) :
    sInf (η '' (T : Set H)) * α ^ n * Real.exp (-(n : ℝ) * ε) *
        (prodFn n (fun y ↦ chernoffIntegrand P μ T sStar y / α) x *
          (1 - (1 / ε) * ∑ h ∈ T,
            |(1 / (n : ℝ)) * ∑ i : Fin n, (chernoffLogRatio P μ T sStar h (x i) - m h)|)) ≤
      sInf ((fun h ↦ jointDensity P μ η n h x) '' (T : Set H)) := by
  let q : X → ℝ := fun y ↦ chernoffIntegrand P μ T sStar y / α
  let U : ℝ := ∑ h ∈ T, |(1 / (n : ℝ)) * ∑ i : Fin n, (chernoffLogRatio P μ T sStar h (x i) - m h)|
  have hU_nn : 0 ≤ U := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hq_nn (y : X) : 0 ≤ q y := div_nonneg (chernoffIntegrand_nonneg P μ T sStar y) hα.le
  have hinf_nn : 0 ≤ sInf (η '' (T : Set H)) :=
    Real.sInf_nonneg (by rintro _ ⟨h, hh, rfl⟩; exact (hη h hh).le)
  refine le_csInf ((Finset.coe_nonempty.mpr hT).image _) ?_
  rintro _ ⟨h, hh_coe, rfl⟩
  have hh : h ∈ T := Finset.mem_coe.mp hh_coe
  dsimp only
  by_cases hpos_all : ∀ i : Fin n, x i ∈ posSupport P μ T
  · have hprod_p : prodFn n (rnDensity (P h) μ) x =
        α ^ n * prodFn n q x * Real.exp (∑ i : Fin n, chernoffLogRatio P μ T sStar h (x i)) := by
      have hfactor (i : Fin n) : rnDensity (P h) μ (x i) =
          α * q (x i) * Real.exp (chernoffLogRatio P μ T sStar h (x i)) := by
        dsimp [q]
        rw [mul_div_cancel₀ _ hα.ne',
          chernoffIntegrand_mul_exp_chernoffLogRatio sStar (hpos_all i) hh]
      rw [prodFn_def, Finset.prod_congr rfl fun i _ ↦ hfactor i, Finset.prod_mul_distrib,
        Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← prodFn_def, ← Real.exp_sum]
    have hsum_ge : -(n : ℝ) * U ≤ ∑ i : Fin n, chernoffLogRatio P μ T sStar h (x i) := by
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      have hdecomp : (∑ i : Fin n, chernoffLogRatio P μ T sStar h (x i)) =
          (n : ℝ) * m h + (n : ℝ) * ((1 / (n : ℝ)) *
            ∑ i : Fin n, (chernoffLogRatio P μ T sStar h (x i) - m h)) := by
        rw [← mul_assoc, mul_one_div_cancel hn_ne, one_mul, Finset.sum_sub_distrib,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      have hterm_le : |(1 / (n : ℝ)) *
          ∑ i : Fin n, (chernoffLogRatio P μ T sStar h (x i) - m h)| ≤ U :=
        Finset.single_le_sum (f := fun h' ↦ |(1 / (n : ℝ)) *
          ∑ i : Fin n, (chernoffLogRatio P μ T sStar h' (x i) - m h')|)
          (fun _ _ ↦ abs_nonneg _) hh
      nlinarith [(neg_le_neg hterm_le).trans (neg_abs_le _),
        mul_nonneg (Nat.cast_nonneg n) (hm h hh)]
    have hexp_ge : Real.exp (-(n : ℝ) * ε) * (1 - (1 / ε) * U) ≤
        Real.exp (∑ i : Fin n, chernoffLogRatio P μ T sStar h (x i)) := by
      have h1 := exp_neg_mul_ge_mul_one_sub (Nat.cast_nonneg n) hU_nn hε
      rw [div_eq_inv_mul, ← one_div] at h1; exact h1.trans (Real.exp_le_exp.mpr hsum_ge)
    have hη_ge : sInf (η '' (T : Set H)) ≤ η h :=
      csInf_le (T.finite_toSet.image η).bddBelow ⟨h, hh, rfl⟩
    have hprod_nn : 0 ≤ α ^ n * prodFn n q x :=
      mul_nonneg (pow_nonneg hα.le n) (prodFn_nonneg hq_nn x)
    rw [jointDensity_def, hprod_p]
    refine (le_of_eq (by ring)).trans ((mul_le_mul_of_nonneg_left hexp_ge
      (mul_nonneg hinf_nn hprod_nn)).trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hη_ge hprod_nn) (Real.exp_nonneg _)).trans (le_of_eq (by ring))))
  · push Not at hpos_all; obtain ⟨i₀, hi₀⟩ := hpos_all
    have hq_zero : prodFn n q x = 0 := by
      rw [prodFn_def]; refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
      dsimp [q]; rw [chernoffIntegrand_eq_indicator_exp, Set.indicator_of_notMem hi₀, zero_div]
    rw [hq_zero, zero_mul, mul_zero]; exact jointDensity_nonneg P μ (hη h hh).le n x

/-- **Asymptotic $n$-th root of the pointwise minimum joint-density integral.** For any finite
state space $\mathcal{H}$, any $\sigma$-finite measure $\mu$ dominating $P|_T$ on a nonempty
subset $T \subseteq \mathcal{H}$, and any weights $\eta$ with $\eta(h) > 0$ for all $h \in T$,
$\lim_{n \to \infty} (\int_{\mathcal{X}^n} \min_{h \in T} p(h, x^n)\, d\mu^{\otimes n})^{1/n} =
\mathrm{chernoffAffinity}\, P\, T$. -/
theorem tendsto_rpow_integral_sInf_jointDensity [Finite H]
    (P : H → Measure X) [∀ h, IsProbabilityMeasure (P h)]
    (μ : Measure X) [SigmaFinite μ] {T : Finset H} (hT : T.Nonempty)
    (hdom : ∀ h ∈ T, P h ≪ μ) {η : H → ℝ} (hη : ∀ h ∈ T, 0 < η h) :
    Tendsto (fun n : ℕ ↦
        (∫ x : Fin n → X, sInf ((fun h ↦ jointDensity P μ η n h x) '' (T : Set H))
          ∂Measure.pi fun _ : Fin n ↦ μ) ^ (1 / (n : ℝ)))
      atTop (𝓝 (chernoffAffinity P T)) := by
  let In : ℕ → ℝ := fun n ↦
    ∫ x : Fin n → X, sInf ((fun h ↦ jointDensity P μ η n h x) '' (T : Set H))
      ∂Measure.pi fun _ : Fin n ↦ μ
  let α := chernoffAffinity P T
  have hη_nn : ∀ h ∈ T, 0 ≤ η h := fun h hh ↦ (hη h hh).le
  have hIn_nn (n : ℕ) : 0 ≤ In n := integral_nonneg fun x ↦ sInf_jointDensity_nonneg P μ hη_nn n x
  rcases hT with ⟨h₀, hh₀⟩
  have hT_ne : T.Nonempty := ⟨h₀, hh₀⟩
  have hsup_pos : 0 < sSup (η '' (T : Set H)) :=
    lt_of_lt_of_le (hη h₀ hh₀) (le_csSup (T.finite_toSet.image η).bddAbove ⟨h₀, hh₀, rfl⟩)
  have hinf_pos : 0 < sInf (η '' (T : Set H)) := by
    rcases Set.Nonempty.csInf_mem
      ((Finset.coe_nonempty.mpr hT_ne).image η) (T.finite_toSet.image η) with ⟨h, hh, heq⟩
    rw [← heq]; exact hη h hh
  have hα_nn : 0 ≤ α := chernoffAffinity_nonneg P T
  change Tendsto (fun n : ℕ ↦ (In n) ^ (1 / (n : ℝ))) atTop (𝓝 α)
  rcases hα_nn.eq_or_lt with hα_zero | hα_pos
  · rw [← hα_zero]; refine tendsto_nhds_of_eventually_eq ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hIn_le : In n ≤ sSup (η '' (T : Set H)) * α ^ n :=
      integral_sInf_jointDensity_le_sup_mul_chernoffAffinity_pow P μ hT_ne hdom hη_nn n
    rw [← hα_zero, zero_pow (Nat.pos_of_ne_zero (by omega)).ne', mul_zero] at hIn_le
    have hn_pos : (0 : ℝ) < 1 / (n : ℝ) := by positivity
    rw [le_antisymm hIn_le (hIn_nn n), Real.zero_rpow hn_pos.ne']
  · obtain ⟨sStar, hsStar, hmin, hsStar_eq⟩ :=
      exists_mem_simplexOn_isMinOn_chernoffIntegralWith P μ hT_ne hdom
    let q : X → ℝ := fun y ↦ chernoffIntegrand P μ T sStar y / α
    have hq_meas : Measurable q := (measurable_chernoffIntegrand P μ T sStar).div_const α
    have hq_nn (y : X) : 0 ≤ q y := div_nonneg (chernoffIntegrand_nonneg P μ T sStar y) hα_pos.le
    have hq_int : Integrable q μ := (integrable_chernoffIntegrand P μ hsStar).div_const α
    have hq_one : ∫ y, q y ∂μ = 1 := by
      dsimp [q]; rw [integral_div]
      change chernoffIntegralWith P μ T sStar / α = 1; rw [hsStar_eq, div_self hα_pos.ne']
    let m : H → ℝ := fun h ↦ ∫ y, q y * chernoffLogRatio P μ T sStar h y ∂μ
    have hm_int_nn (h : H) (hh : h ∈ T) :
        Integrable (fun y ↦ q y * chernoffLogRatio P μ T sStar h y) μ ∧ 0 ≤ m h := by
      obtain ⟨hint, hnn⟩ := integrable_and_integral_chernoffLogRatio_nonneg P μ hsStar hmin hh
      have heq : (fun y ↦ q y * chernoffLogRatio P μ T sStar h y) =
          fun y ↦ (chernoffIntegrand P μ T sStar y * chernoffLogRatio P μ T sStar h y) / α := by
        ext y; dsimp [q]; ring
      rw [heq]; refine ⟨hint.div_const α, ?_⟩
      dsimp [m]; rw [heq, integral_div]; exact div_nonneg hnn hα_pos.le
    let Y : H → X → ℝ := fun h y ↦ chernoffLogRatio P μ T sStar h y - m h
    have hY_meas (h : H) : Measurable (Y h) :=
      (measurable_chernoffLogRatio P μ T sStar h).sub measurable_const
    have hqY_eq (h : H) : (fun y ↦ q y * Y h y) =
        fun y ↦ q y * chernoffLogRatio P μ T sStar h y - q y * m h := by ext y; dsimp [Y]; ring
    have hqY_int (h : H) (hh : h ∈ T) : Integrable (fun y ↦ q y * Y h y) μ := by
      rw [hqY_eq h]; exact (hm_int_nn h hh).1.sub (hq_int.mul_const (m h))
    have hqY_zero (h : H) (hh : h ∈ T) : ∫ y, q y * Y h y ∂μ = 0 := by
      rw [hqY_eq h, integral_sub (hm_int_nn h hh).1 (hq_int.mul_const (m h)),
        integral_mul_const, hq_one, one_mul, sub_self]
    have hwlln_sum : Tendsto (fun n : ℕ ↦ ∑ h ∈ T, ∫ x : Fin n → X,
        prodFn n q x * |(1 / (n : ℝ)) * ∑ i : Fin n, Y h (x i)|
        ∂Measure.pi fun _ : Fin n ↦ μ) atTop (𝓝 0) :=
      tendsto_finset_sum_zero T fun h hh ↦
        tendsto_integral_prodFn_abs_empiricalMean_zero hq_meas hq_nn hq_int hq_one
          (hY_meas h) (hqY_int h hh) (hqY_zero h hh)
    have hupper_lim : Tendsto (fun n : ℕ ↦ (sSup (η '' (T : Set H))) ^ (1 / (n : ℝ)) * α)
        atTop (𝓝 α) := by
      simpa using (tendsto_rpow_one_div_nat hsup_pos).mul tendsto_const_nhds
    have hupper_ev : ∀ᶠ n : ℕ in atTop,
        (In n) ^ (1 / (n : ℝ)) ≤ (sSup (η '' (T : Set H))) ^ (1 / (n : ℝ)) * α := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : 0 < n := hn
      have hle := integral_sInf_jointDensity_le_sup_mul_chernoffAffinity_pow P μ hT_ne hdom hη_nn n
      refine (Real.rpow_le_rpow (hIn_nn n) hle (by positivity)).trans (le_of_eq ?_)
      rw [Real.mul_rpow hsup_pos.le (pow_nonneg hα_pos.le n), ← Real.rpow_natCast α n,
        ← Real.rpow_mul hα_pos.le, mul_one_div_cancel (Nat.cast_ne_zero.mpr hn_pos.ne'),
        Real.rpow_one]
    have hlower_eps {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop,
        ((sInf (η '' (T : Set H)) / 2) ^ (1 / (n : ℝ)) *
          (α * Real.exp (-ε))) ≤ (In n) ^ (1 / (n : ℝ)) := by
      have hev_wlln : ∀ᶠ n : ℕ in atTop, (∑ h ∈ T, ∫ x : Fin n → X,
          prodFn n q x * |(1 / (n : ℝ)) * ∑ i : Fin n, Y h (x i)|
          ∂Measure.pi fun _ : Fin n ↦ μ) < ε / 2 :=
        hwlln_sum.eventually (gt_mem_nhds (by positivity))
      filter_upwards [eventually_ge_atTop 1, hev_wlln] with n hn hsum_lt
      have hn_pos : 0 < n := hn
      have hint_q : Integrable (prodFn n q) (Measure.pi fun _ : Fin n ↦ μ) :=
        (integral_prodFn_pi μ n hq_int).1
      have hint_Y (h : H) (hh : h ∈ T) : Integrable
          (fun x : Fin n → X ↦ prodFn n q x * |(1 / (n : ℝ)) * ∑ i : Fin n, Y h (x i)|)
          (Measure.pi fun _ : Fin n ↦ μ) :=
        integrable_prodFn_mul_abs_empiricalMean hq_meas hq_nn hq_int hq_one
          (hY_meas h) (hqY_int h hh) n
      let c_n := sInf (η '' (T : Set H)) * α ^ n * Real.exp (-(n : ℝ) * ε)
      have hc_n_pos : 0 < c_n := by positivity
      have heq_inner : (fun x : Fin n → X ↦ prodFn n q x * (1 - (1 / ε) * ∑ h ∈ T,
          |(1 / (n : ℝ)) * ∑ i : Fin n, Y h (x i)|)) =
          fun x ↦ prodFn n q x - (1 / ε) * ∑ h ∈ T,
            prodFn n q x * |(1 / (n : ℝ)) * ∑ i : Fin n, Y h (x i)| := by
        ext x; rw [mul_sub, mul_one, mul_left_comm (prodFn n q x), Finset.mul_sum]
      have hint_inner : Integrable (fun x : Fin n → X ↦ prodFn n q x * (1 - (1 / ε) * ∑ h ∈ T,
          |(1 / (n : ℝ)) * ∑ i : Fin n, Y h (x i)|)) (Measure.pi fun _ : Fin n ↦ μ) := by
        rw [heq_inner]; exact hint_q.sub ((integrable_finsetSum T hint_Y).const_mul (1 / ε))
      have hIn_ge : (sInf (η '' (T : Set H)) / 2) * (α * Real.exp (-ε)) ^ n ≤ In n := by
        have h1 : (∫ x : Fin n → X, c_n * (prodFn n q x * (1 - (1 / ε) * ∑ h ∈ T,
            |(1 / (n : ℝ)) * ∑ i : Fin n, Y h (x i)|)) ∂Measure.pi fun _ : Fin n ↦ μ) ≤ In n :=
          integral_mono (hint_inner.const_mul c_n)
            (integrable_sInf_jointDensity P μ hT_ne hη_nn n) fun x ↦
            sInf_jointDensity_ge_tilted P μ hT_ne hη (fun h hh ↦ (hm_int_nn h hh).2)
              hα_pos hε hn_pos x
        have h2 : (∫ x : Fin n → X, c_n * (prodFn n q x * (1 - (1 / ε) * ∑ h ∈ T,
            |(1 / (n : ℝ)) * ∑ i : Fin n, Y h (x i)|)) ∂Measure.pi fun _ : Fin n ↦ μ) =
            c_n * (1 - (1 / ε) * ∑ h ∈ T, ∫ x : Fin n → X,
              prodFn n q x * |(1 / (n : ℝ)) * ∑ i : Fin n, Y h (x i)|
              ∂Measure.pi fun _ : Fin n ↦ μ) := by
          rw [integral_const_mul, heq_inner,
            integral_sub hint_q ((integrable_finsetSum T hint_Y).const_mul (1 / ε)),
            (integral_prodFn_pi μ n hq_int).2, hq_one, one_pow,
            integral_const_mul, integral_finsetSum T hint_Y]
        have h3 : 1 / 2 ≤ 1 - (1 / ε) * ∑ h ∈ T, ∫ x : Fin n → X,
            prodFn n q x * |(1 / (n : ℝ)) * ∑ i : Fin n, Y h (x i)|
            ∂Measure.pi fun _ : Fin n ↦ μ := by
          have := mul_lt_mul_of_pos_left hsum_lt (by positivity : 0 < 1 / ε)
          have hcancel : (1 / ε) * (ε / 2) = 1 / 2 := by field_simp
          linarith
        have hc_eq : c_n * (1 / 2) =
            (sInf (η '' (T : Set H)) / 2) * (α * Real.exp (-ε)) ^ n := by
          dsimp [c_n]; rw [mul_pow, ← Real.exp_nat_mul, mul_neg, ← neg_mul]; ring
        exact (hc_eq.symm.le.trans (mul_le_mul_of_nonneg_left h3 hc_n_pos.le)).trans (h2 ▸ h1)
      have hbase_nn : 0 ≤ α * Real.exp (-ε) := by positivity
      refine (le_of_eq ?_).trans (Real.rpow_le_rpow (by positivity) hIn_ge (by positivity))
      rw [Real.mul_rpow (by positivity) (pow_nonneg hbase_nn n),
        ← Real.rpow_natCast (α * Real.exp (-ε)) n, ← Real.rpow_mul hbase_nn,
        mul_one_div_cancel (Nat.cast_ne_zero.mpr hn_pos.ne'), Real.rpow_one]
    rw [Metric.tendsto_nhds]; intro δ hδ
    have hup_δ : ∀ᶠ n : ℕ in atTop, (In n) ^ (1 / (n : ℝ)) < α + δ := by
      filter_upwards [hupper_ev, hupper_lim.eventually (gt_mem_nhds (lt_add_of_pos_right α hδ))]
        with n hle hlt; exact lt_of_le_of_lt hle hlt
    let ε := δ / (2 * α)
    have hε_pos : 0 < ε := div_pos hδ (by positivity)
    have hα_exp : α - δ < α * Real.exp (-ε) := by
      have h1 : 1 - ε ≤ Real.exp (-ε) := by linarith [Real.add_one_le_exp (-ε)]
      have h2 : α * (1 - ε) = α - δ / 2 := by dsimp [ε]; field_simp
      linarith [h2 ▸ mul_le_mul_of_nonneg_left h1 hα_pos.le]
    have hlow_lim : Tendsto (fun n : ℕ ↦
        (sInf (η '' (T : Set H)) / 2) ^ (1 / (n : ℝ)) * (α * Real.exp (-ε)))
        atTop (𝓝 (α * Real.exp (-ε))) := by
      simpa using (tendsto_rpow_one_div_nat (half_pos hinf_pos)).mul tendsto_const_nhds
    have hlow_δ : ∀ᶠ n : ℕ in atTop, α - δ < (In n) ^ (1 / (n : ℝ)) := by
      filter_upwards [hlower_eps hε_pos, hlow_lim.eventually (lt_mem_nhds hα_exp)]
        with n hge hgt; exact lt_of_lt_of_le hgt hge
    filter_upwards [hup_δ, hlow_δ] with n hup hlow
    rw [Real.dist_eq, abs_sub_lt_iff]; exact ⟨by linarith, by linarith⟩

/-- Converts an $n$-th root limit $a_n^{1/n} \to \alpha$ ($a_n \ge 0$) into the unconditional
extended-real exponential decay rate $-\frac{1}{n} \log a_n \to -\log \alpha$ in
$\overline{\mathbb{R}}$, covering both the finite-exponent ($\alpha > 0$) and
infinite-exponent ($\alpha = 0$) regimes without extra assumptions. -/
theorem tendsto_neg_div_log_of_tendsto_rpow {a : ℕ → ℝ} {α : ℝ}
    (ha_nn : ∀ n, 0 ≤ a n)
    (hlim : Tendsto (fun n : ℕ ↦ (a n) ^ (1 / (n : ℝ))) atTop (𝓝 α)) :
    Tendsto (fun n : ℕ ↦
        -(((1 / (n : ℝ) : ℝ) : EReal) * ENNReal.log (ENNReal.ofReal (a n))))
      atTop (𝓝 (-ENNReal.log (ENNReal.ofReal α))) := by
  have hcont : Continuous (fun r : ℝ ↦ -ENNReal.log (ENNReal.ofReal r)) :=
    continuous_neg.comp (ENNReal.continuous_log.comp ENNReal.continuous_ofReal)
  refine ((hcont.tendsto α).comp hlim).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < 1 / (n : ℝ) := by positivity
  simp only [Function.comp_apply]
  rw [← ENNReal.ofReal_rpow_of_nonneg (ha_nn n) hn_pos.le, ENNReal.log_rpow]

/-- Converts an $n$-th root limit $a_n^{1/n} \to \alpha$ with $\alpha > 0$ and $a_n \ge 0$ into
the real-valued exponential decay rate $-\frac{1}{n} \log a_n \to -\log \alpha$ in $\mathbb{R}$. -/
theorem tendsto_neg_div_log_real_of_tendsto_rpow {a : ℕ → ℝ} {α : ℝ}
    (ha_nn : ∀ n, 0 ≤ a n) (hα : 0 < α)
    (hlim : Tendsto (fun n : ℕ ↦ (a n) ^ (1 / (n : ℝ))) atTop (𝓝 α)) :
    Tendsto (fun n : ℕ ↦ -(1 / (n : ℝ)) * Real.log (a n)) atTop (𝓝 (-Real.log α)) := by
  have hlog : Tendsto (fun n : ℕ ↦ -Real.log ((a n) ^ (1 / (n : ℝ))))
      atTop (𝓝 (-Real.log α)) :=
    ((Real.continuousAt_log hα.ne').tendsto.comp hlim).neg
  refine hlog.congr' ?_
  filter_upwards [eventually_ge_atTop 1, hlim.eventually (lt_mem_nhds hα)] with n hn hpos
  have ha_pos : 0 < a n := by
    rcases (ha_nn n).eq_or_lt with h0 | hlt
    · exfalso
      have hn_pos : (0 : ℝ) < 1 / (n : ℝ) := by positivity
      change 0 < (a n) ^ (1 / (n : ℝ)) at hpos
      rw [← h0, Real.zero_rpow hn_pos.ne'] at hpos; exact lt_irrefl 0 hpos
    · exact hlt
  rw [Real.log_rpow ha_pos, neg_mul]

/-- **Asymptotic exponential decay rate of the pointwise minimum joint-density integral.**
For any nonempty subset $T \subseteq \mathcal{H}$, dominating $\sigma$-finite measure $\mu$, and
positive weights $\eta(h) > 0$ ($h \in T$),
$\lim_{n \to \infty} -\frac{1}{n} \log \left(\int_{\mathcal{X}^n} \min_{h \in T} p(h, x^n)\,
d\mu^{\otimes n}\right) = C(P|_T)$ in $\overline{\mathbb{R}}$ (holding unconditionally for both
finite and infinite multivariate Chernoff information). -/
theorem tendsto_neg_div_log_integral_sInf_jointDensity [Finite H]
    (P : H → Measure X) [∀ h, IsProbabilityMeasure (P h)]
    (μ : Measure X) [SigmaFinite μ] {T : Finset H} (hT : T.Nonempty)
    (hdom : ∀ h ∈ T, P h ≪ μ) {η : H → ℝ} (hη : ∀ h ∈ T, 0 < η h) :
    Tendsto (fun n : ℕ ↦
        -(((1 / (n : ℝ) : ℝ) : EReal) * ENNReal.log (ENNReal.ofReal
          (∫ x : Fin n → X, sInf ((fun h ↦ jointDensity P μ η n h x) '' (T : Set H))
            ∂Measure.pi fun _ : Fin n ↦ μ))))
      atTop (𝓝 (multChernoffInfo P T)) :=
  tendsto_neg_div_log_of_tendsto_rpow
    (fun n ↦ integral_nonneg fun x ↦ sInf_jointDensity_nonneg P μ (fun h hh ↦ (hη h hh).le) n x)
    (tendsto_rpow_integral_sInf_jointDensity P μ hT hdom hη)

/-- Finite real-valued specialization of `tendsto_neg_div_log_integral_sInf_jointDensity` when
$\mathrm{chernoffAffinity}\, P\, T > 0$ (i.e., $C(P|_T) < \infty$). -/
theorem tendsto_neg_div_log_integral_sInf_jointDensity_real [Finite H]
    (P : H → Measure X) [∀ h, IsProbabilityMeasure (P h)]
    (μ : Measure X) [SigmaFinite μ] {T : Finset H} (hT : T.Nonempty)
    (hdom : ∀ h ∈ T, P h ≪ μ) {η : H → ℝ} (hη : ∀ h ∈ T, 0 < η h)
    (haff : 0 < chernoffAffinity P T) :
    Tendsto (fun n : ℕ ↦ -(1 / (n : ℝ)) * Real.log
        (∫ x : Fin n → X, sInf ((fun h ↦ jointDensity P μ η n h x) '' (T : Set H))
          ∂Measure.pi fun _ : Fin n ↦ μ))
      atTop (𝓝 (-Real.log (chernoffAffinity P T))) :=
  tendsto_neg_div_log_real_of_tendsto_rpow
    (fun n ↦ integral_nonneg fun x ↦ sInf_jointDensity_nonneg P μ (fun h hh ↦ (hη h hh).le) n x)
    haff (tendsto_rpow_integral_sInf_jointDensity P μ hT hdom hη)

end AsymptoticChernoffIntegral

/-! ### Section III-C & Section V: Hypothesis Exclusion Optimal Bayes Risk and Equation (7) -/

section HypothesisExclusionExponent

variable {H X : Type*} [MeasurableSpace X]

/-- Pointwise identity for Hypothesis Exclusion posterior loss: for every $a \in \mathcal{H}$,
$\sum_{h \in \mathcal{H}} p(h, x^n) \ell_{\mathrm{HE}}(h, a) = p(a, x^n)$. -/
@[simp]
theorem sum_jointDensity_mul_heLoss [Fintype H] [DecidableEq H]
    (P : H → Measure X) (μ : Measure X) (η : H → ℝ) (n : ℕ) (x : Fin n → X) (a : H) :
    (∑ h : H, jointDensity P μ η n h x * heLoss h a) = jointDensity P μ η n a x := by
  simp [heLoss_def]

/-- **Integral representation of the Hypothesis Exclusion optimal Bayes risk (`main.tex:342–345`).**
For any $\sigma$-finite measure $\mu$ dominating all $P_h$,
$R_n(P, \eta, \ell_{\mathrm{HE}(\mathcal{H})}) =
\int_{\mathcal{X}^n} \min_{h \in \mathcal{H}} p(h, x^n)\, d\mu^{\otimes n}(x^n)$. -/
theorem optBayesRisk_heLoss_eq_integral_sInf_jointDensity [Fintype H] [Nonempty H] [DecidableEq H]
    (P : H → Measure X) [∀ h, IsProbabilityMeasure (P h)]
    (μ : Measure X) [SigmaFinite μ] (hdom : ∀ h : H, P h ≪ μ) (η : H → ℝ) (n : ℕ) :
    optBayesRisk P η (heLoss (H := H)) n =
      ∫ x : Fin n → X, sInf ((fun h ↦ jointDensity P μ η n h x) '' (Finset.univ : Finset H))
        ∂Measure.pi fun _ : Fin n ↦ μ := by
  rw [optBayesRisk_eq_integral_sInf_sum_jointDensity P μ hdom η (heLoss (H := H)) n]; simp

/-- **Subset-restricted Hypothesis Exclusion integral identity (Equations (35)–(36),
`main.tex:342–349`).** For any nonempty subset $T \subseteq \mathcal{H}$ with
$\sum_{h' \in T} \eta(h') > 0$,
$\int_{\mathcal{X}^n} \min_{h \in T} p(h, x^n)\, d\mu^{\otimes n}(x^n) =
(\sum_{h' \in T} \eta(h')) \, R_n(P|_T, \eta|_T, \ell_{\mathrm{HE}(T)})$,
where $P|_T(h) = P_h$ and $\eta|_T(h) = \eta(h) / \sum_{h' \in T} \eta(h')$ for $h \in T$. -/
theorem integral_sInf_jointDensity_eq_sum_mul_optBayesRisk_heLoss [DecidableEq H]
    (P : H → Measure X) [∀ h, IsProbabilityMeasure (P h)]
    (μ : Measure X) [SigmaFinite μ] {T : Finset H} (hT : T.Nonempty)
    (hdom : ∀ h ∈ T, P h ≪ μ) {η : H → ℝ} (hsum : 0 < ∑ h' ∈ T, η h') (n : ℕ) :
    (∫ x : Fin n → X, sInf ((fun h ↦ jointDensity P μ η n h x) '' (T : Set H))
        ∂Measure.pi fun _ : Fin n ↦ μ) =
      (∑ h' ∈ T, η h') *
        optBayesRisk (fun h : T ↦ P h.1) (fun h : T ↦ η h.1 / ∑ h' ∈ T, η h')
          (heLoss (H := T)) n := by
  have : Nonempty T := hT.to_subtype
  have hdomT : ∀ h : T, P h.1 ≪ μ := fun h ↦ hdom h.1 h.2
  rw [optBayesRisk_heLoss_eq_integral_sInf_jointDensity (fun h : T ↦ P h.1) μ hdomT,
    ← integral_const_mul]
  congr 1; ext x
  let S := (fun h : H ↦ jointDensity P μ η n h x) '' (T : Set H)
  let ST := (fun h : T ↦ jointDensity (fun h' : T ↦ P h'.1) μ
    (fun h' : T ↦ η h'.1 / ∑ h'' ∈ T, η h'') n h x) '' ((Finset.univ : Finset T) : Set T)
  change sInf S = (∑ h' ∈ T, η h') * sInf ST
  have hST_ne : ST.Nonempty := (Finset.coe_nonempty.mpr Finset.univ_nonempty).image _
  have hS_ne : S.Nonempty := (Finset.coe_nonempty.mpr hT).image _
  refine le_antisymm ?_ ?_
  · rw [← div_le_iff₀' hsum]
    refine le_csInf hST_ne ?_; rintro _ ⟨⟨h, hh⟩, -, rfl⟩
    refine (div_le_div_of_nonneg_right (sInf_jointDensity_le P μ hh η n x) hsum.le).trans
      (le_of_eq ?_)
    simp only [jointDensity_def]; ring
  · refine le_csInf hS_ne ?_; rintro _ ⟨h, hh, rfl⟩
    have hh' : h ∈ T := Finset.mem_coe.mp hh
    have hle : sInf ST ≤ jointDensity (fun h' : T ↦ P h'.1) μ
        (fun h' : T ↦ η h'.1 / ∑ h'' ∈ T, η h'') n ⟨h, hh'⟩ x :=
      csInf_le (Set.toFinite ST).bddBelow ⟨⟨h, hh'⟩, Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩
    refine (mul_le_mul_of_nonneg_left hle hsum.le).trans (le_of_eq ?_)
    simp only [jointDensity_def]; rw [← mul_assoc, mul_div_cancel₀ _ hsum.ne']

/-- **Asymptotic $n$-th root of the Hypothesis Exclusion optimal Bayes risk.** For any nonempty
finite state space $\mathcal{H}$ and prior $\eta$ with $\eta(h) > 0$ for all $h \in \mathcal{H}$,
$\lim_{n \to \infty} R_n(P, \eta, \ell_{\mathrm{HE}(\mathcal{H})})^{1/n} =
\mathrm{chernoffAffinity}\, P\, \mathrm{Finset.univ}$. -/
theorem tendsto_rpow_optBayesRisk_heLoss [Fintype H] [Nonempty H] [DecidableEq H]
    (P : H → Measure X) [∀ h, IsProbabilityMeasure (P h)]
    {η : H → ℝ} (hη : ∀ h : H, 0 < η h) :
    Tendsto (fun n : ℕ ↦ (optBayesRisk P η (heLoss (H := H)) n) ^ (1 / (n : ℝ)))
      atTop (𝓝 (chernoffAffinity P (Finset.univ : Finset H))) := by
  let μ := domMeasure P (Finset.univ : Finset H)
  have hdom : ∀ h : H, P h ≪ μ := fun h ↦ absolutelyContinuous_domMeasure P (Finset.mem_univ h)
  simp_rw [optBayesRisk_heLoss_eq_integral_sInf_jointDensity P μ hdom η]
  exact tendsto_rpow_integral_sInf_jointDensity P μ Finset.univ_nonempty
    (fun h _ ↦ hdom h) (fun h _ ↦ hη h)

/-- **Hypothesis Exclusion Error Exponent (Equation (7), , `main.tex:165`;
Mishra, Nussbaum, and Wilde 2024, Theorem 6).** For any nonempty finite state space $\mathcal{H}$,
strictly positive prior $\eta(h) > 0$, and probability distributions
$P = (P_h)_{h \in \mathcal{H}}$,
$\lim_{n \to \infty} -\frac{1}{n} \log R_n(P, \eta, \ell_{\mathrm{HE}(\mathcal{H})}) = C(P)$ in
$\overline{\mathbb{R}}$ (holding unconditionally for both overlapping and disjoint supports). -/
theorem tendsto_neg_div_log_optBayesRisk_heLoss [Fintype H] [Nonempty H] [DecidableEq H]
    (P : H → Measure X) [∀ h, IsProbabilityMeasure (P h)]
    {η : H → ℝ} (hη : ∀ h : H, 0 < η h) :
    Tendsto (fun n : ℕ ↦
        -(((1 / (n : ℝ) : ℝ) : EReal) *
          ENNReal.log (ENNReal.ofReal (optBayesRisk P η (heLoss (H := H)) n))))
      atTop (𝓝 (multChernoffInfo P (Finset.univ : Finset H))) := by
  let μ := domMeasure P (Finset.univ : Finset H)
  have hdom : ∀ h : H, P h ≪ μ := fun h ↦ absolutelyContinuous_domMeasure P (Finset.mem_univ h)
  simp_rw [optBayesRisk_heLoss_eq_integral_sInf_jointDensity P μ hdom η]
  exact tendsto_neg_div_log_integral_sInf_jointDensity P μ Finset.univ_nonempty
    (fun h _ ↦ hdom h) (fun h _ ↦ hη h)

/-- Finite real-valued specialization of Equation (7) when
$\mathrm{chernoffAffinity}\, P\, \mathrm{Finset.univ} > 0$ (i.e., $C(P) < \infty$). -/
theorem tendsto_neg_div_log_optBayesRisk_heLoss_real [Fintype H] [Nonempty H] [DecidableEq H]
    (P : H → Measure X) [∀ h, IsProbabilityMeasure (P h)]
    {η : H → ℝ} (hη : ∀ h : H, 0 < η h)
    (haff : 0 < chernoffAffinity P (Finset.univ : Finset H)) :
    Tendsto (fun n : ℕ ↦ -(1 / (n : ℝ)) * Real.log (optBayesRisk P η (heLoss (H := H)) n))
      atTop (𝓝 (-Real.log (chernoffAffinity P (Finset.univ : Finset H)))) := by
  let μ := domMeasure P (Finset.univ : Finset H)
  have hdom : ∀ h : H, P h ≪ μ := fun h ↦ absolutelyContinuous_domMeasure P (Finset.mem_univ h)
  simp_rw [optBayesRisk_heLoss_eq_integral_sInf_jointDensity P μ hdom η]
  exact tendsto_neg_div_log_integral_sInf_jointDensity_real P μ Finset.univ_nonempty
    (fun h _ ↦ hdom h) (fun h _ ↦ hη h) haff

end HypothesisExclusionExponent

end Papers.arxiv_2606_08895
