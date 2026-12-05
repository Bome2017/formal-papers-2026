module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: JungHo Lee, Edward H. Kennedy, "Minimax
   Rates for Learning Smooth Populations of Parameters", arXiv:2610.04135,
   https://arxiv.org/abs/2610.04135. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_04135.HeterogeneousLowerBound
public import Papers.arxiv_2610_04135.HomogeneousEstimator

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.Independence.Integration

/-!
# Heterogeneous Legendre–Hahn Series Estimator and Minimax Rate

Formalizes Section 5 and Appendix B of `arXiv:2610.04135`
(`main.tex`), constructing the inverse-information-weighted
Legendre–Hahn series estimator under trial heterogeneity and proving its pointwise risk upper bound
and minimax rate optimality:

1. **Heterogeneous Legendre coefficient estimator (`\eqref{eq:legendre_coeff_estimator_het}`)**:
   `legendreCoeffEstHet`, `legendreCoeffEstHet_def`, `measurable_legendreCoeffEstHet`,
   `legendreCoeffEstHet_const`, and unbiasedness `integral_legendreCoeffEstHet`.
2. **Legendre–Hahn series estimator under trial heterogeneity (Definition 4)**:
`heterogeneousEstimator`,
   `heterogeneousEstimator_def`, `measurable_heterogeneousEstimator`,
   `heterogeneousEstimator_const`, and `integral_heterogeneousEstimator`.
3. **Heterogeneous variance sum & pointwise risk upper bound (Theorem 6)**:
`heterogeneousVarianceSum`,
   `heterogeneous_upper_bound`, `sqrt_mse_heterogeneousEstimator_le`,
   `pointwiseRisk_heterogeneousEstimator_le`, and `worstCaseRisk_heterogeneousEstimator_le`.
4. **Minimax rate under trial heterogeneity (Corollary 4)**: `heterogeneous_minimax_rate`.

## Main declarations

* `legendreCoeffEstHet`, `legendreCoeffEstHet_def`, `measurable_legendreCoeffEstHet`,
  `legendreCoeffEstHet_const`, `integral_legendreCoeffEstHet`
* `heterogeneousEstimator`, `heterogeneousEstimator_def`, `measurable_heterogeneousEstimator`,
  `heterogeneousEstimator_const`, `integral_heterogeneousEstimator`
* `heterogeneousVarianceSum`, `heterogeneousVarianceSum_def`, `heterogeneousVarianceSum_nonneg`,
  `heterogeneousVarianceSum_mono`, `heterogeneousVarianceSum_const`
* `heterogeneous_upper_bound`, `sqrt_mse_heterogeneousEstimator_le`,
  `pointwiseRisk_heterogeneousEstimator_le`, `worstCaseRisk_heterogeneousEstimator_le`
* `heterogeneous_minimax_rate`

## Source correspondence

* `main.tex` (`arXiv:2610.04135`):
  - `\label{eq:legendre_coeff_estimator_het}` (`legendreCoeffEstHet`).
  - `\label{def:heterogeneous_estimator}` (`heterogeneousEstimator`).
  - `\label{thm:heterogeneous_upper_bound}` (`heterogeneous_upper_bound`).
  - `\label{cor:heterogeneous_minimax_rate}` (`heterogeneous_minimax_rate`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal BigOperators Nat Polynomial

namespace Papers.arxiv_2610_04135

/-! ### Section 1: Heterogeneous Legendre Coefficient & Series Estimator (Definition 4) -/

section HeterogeneousEstimatorDef

/-- Heterogeneous Legendre coefficient estimator `\eqref{eq:legendre_coeff_estimator_het}`:
$\widehat{\theta}_k = \mathcal{I}_k^{-1} \sum_{i : t_i \ge k} \sqrt{\lambda_{t_i, k}}\,
\psi_{k, t_i}(X_i)$. -/
def legendreCoeffEstHet {n : ℕ} (t : Fin n → ℕ) (k : ℕ) (X : Fin n → ℕ) : ℝ :=
  (aggregateInfo t k)⁻¹ *
    ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ k ≤ t i),
      Real.sqrt (bernsteinDurrmeyerEigenval (t i) k) *
        hahnPolynomial k (t i) (X i)

/-- Definitional unfolding of `legendreCoeffEstHet`. -/
lemma legendreCoeffEstHet_def {n : ℕ} (t : Fin n → ℕ) (k : ℕ) (X : Fin n → ℕ) :
    legendreCoeffEstHet t k X =
      (aggregateInfo t k)⁻¹ *
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ k ≤ t i),
          Real.sqrt (bernsteinDurrmeyerEigenval (t i) k) *
            hahnPolynomial k (t i) (X i) := rfl

/-- Measurability of `legendreCoeffEstHet t k` on the discrete sample space `Fin n → ℕ`. -/
@[fun_prop]
theorem measurable_legendreCoeffEstHet {n : ℕ} (t : Fin n → ℕ) (k : ℕ) :
    Measurable (legendreCoeffEstHet t k) :=
  measurable_of_countable _

/-- Reduction of `legendreCoeffEstHet` to `legendreCoeffEstHomo` under equal trial counts
$t_i = t_0$ with $n \ge 1$ and $k \le t_0$. -/
theorem legendreCoeffEstHet_const {n : ℕ} (hn : 1 ≤ n) (t₀ k : ℕ) (hk : k ≤ t₀)
    (X : Fin n → ℕ) :
    legendreCoeffEstHet (fun _ : Fin n ↦ t₀) k X = legendreCoeffEstHomo t₀ k X := by
  have hfilt : (Finset.univ.filter (fun _ : Fin n ↦ k ≤ t₀)) = Finset.univ := by
    ext i; simp [hk]
  rw [legendreCoeffEstHet_def, aggregateInfo_const, hfilt, ← Finset.mul_sum,
    legendreCoeffEstHomo_def]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlam_pos : 0 < bernsteinDurrmeyerEigenval t₀ k :=
    bernsteinDurrmeyerEigenval_pos hk
  have hsqrt_ne : Real.sqrt (bernsteinDurrmeyerEigenval t₀ k) ≠ 0 :=
    (Real.sqrt_pos.mpr hlam_pos).ne'
  have hsq : Real.sqrt (bernsteinDurrmeyerEigenval t₀ k) *
      Real.sqrt (bernsteinDurrmeyerEigenval t₀ k) =
      bernsteinDurrmeyerEigenval t₀ k := Real.mul_self_sqrt hlam_pos.le
  field_simp [hn0, hlam_pos.ne', hsqrt_ne]
  rw [Real.sq_sqrt hlam_pos.le]

private lemma integrable_sample {n : ℕ} {t : Fin n → ℕ} {s L pMax : ℝ} {p : ℝ → ℝ}
    (hp : p ∈ holderDensityClass s L pMax) (g : (Fin n → ℕ) → ℝ) :
    Integrable g (binomialSampleMeasure t p) :=
  integrable_of_binomialSampleMeasure t hp (measurable_of_countable g)

private lemma integral_pi_eval {n : ℕ} (μ : Fin n → Measure ℕ) [∀ i, IsProbabilityMeasure (μ i)]
    (i : Fin n) (g : ℕ → ℝ) :
    ∫ X : Fin n → ℕ, g (X i) ∂Measure.pi μ = ∫ x, g x ∂μ i := by
  have hmp := measurePreserving_eval μ i
  rw [← integral_map_of_stronglyMeasurable hmp.measurable
    (measurable_of_countable g).stronglyMeasurable, hmp.map_eq]

/-- Unbiasedness of `legendreCoeffEstHet t k` for $1 \le n$ and $k \le T = \max_i t_i$:
$\mathbb{E}_p[\widehat{\theta}_k] = \int_0^1 p(q)\,\varphi_k(q)\,dq$. -/
theorem integral_legendreCoeffEstHet {n : ℕ} (hn : 1 ≤ n) (t : Fin n → ℕ) (k : ℕ)
    (hk : k ≤ maxTrials t) {s L pMax : ℝ} {p : ℝ → ℝ}
    (hp : p ∈ holderDensityClass s L pMax) :
    ∫ X : Fin n → ℕ, legendreCoeffEstHet t k X ∂binomialSampleMeasure t p =
      ∫ q in (0 : ℝ)..1, p q * Polynomial.shiftedLegendreOrthonormal k q := by
  have hP : ∀ i : Fin n, IsProbabilityMeasure (binomialMixtureMeasure (t i) p) := fun i ↦
    isProbabilityMeasure_binomialMixtureMeasure (t i) hp
  have := isProbabilityMeasure_binomialSampleMeasure t hp
  have hIk_pos : 0 < aggregateInfo t k := aggregateInfo_pos_of_le hn t hk
  simp_rw [legendreCoeffEstHet_def]
  rw [integral_const_mul, binomialSampleMeasure_def,
    integral_finsetSum _ fun i _ ↦ by
      rw [← binomialSampleMeasure_def]
      exact integrable_sample hp _]
  have hterm : ∀ i ∈ Finset.univ.filter (fun i : Fin n ↦ k ≤ t i),
      (∫ X : Fin n → ℕ,
        Real.sqrt (bernsteinDurrmeyerEigenval (t i) k) *
          hahnPolynomial k (t i) (X i)
        ∂Measure.pi fun j : Fin n ↦ binomialMixtureMeasure (t j) p) =
        bernsteinDurrmeyerEigenval (t i) k *
          ∫ q in (0 : ℝ)..1, p q * Polynomial.shiftedLegendreOrthonormal k q := by
    intro i hi
    have hkti : k ≤ t i := (Finset.mem_filter.mp hi).2
    rw [integral_const_mul, integral_pi_eval (fun j ↦ binomialMixtureMeasure (t j) p) i
      (fun x ↦ hahnPolynomial k (t i) x),
      singular_system_expectation (t i) k hkti hp, ← mul_assoc,
      Real.mul_self_sqrt (bernsteinDurrmeyerEigenval_nonneg (t i) k)]
  have hsum_eq :
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ k ≤ t i),
        bernsteinDurrmeyerEigenval (t i) k = aggregateInfo t k := by
    rw [aggregateInfo_def, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs with hkti
    · rfl
    · exact (bernsteinDurrmeyerEigenval_eq_zero_of_lt (not_le.mp hkti)).symm
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul,
    hsum_eq, ← mul_assoc, inv_mul_cancel₀ hIk_pos.ne', one_mul]

/-- **Definition 4**: Legendre–Hahn series estimator
under trial heterogeneity,
$\widehat{p}_m^{\mathrm{het}}(q) = \sum_{k=0}^{2m} \eta(k/m)\,\widehat{\theta}_k\,\varphi_k(q)$. -/
def heterogeneousEstimator (η : ℝ → ℝ) {n : ℕ} (t : Fin n → ℕ) (m : ℕ)
    (X : Fin n → ℕ) (q : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (2 * m + 1),
    η ((k : ℝ) / (m : ℝ)) * legendreCoeffEstHet t k X *
      Polynomial.shiftedLegendreOrthonormal k q

/-- Definitional unfolding of `heterogeneousEstimator`. -/
lemma heterogeneousEstimator_def (η : ℝ → ℝ) {n : ℕ} (t : Fin n → ℕ) (m : ℕ)
    (X : Fin n → ℕ) (q : ℝ) :
    heterogeneousEstimator η t m X q =
      ∑ k ∈ Finset.range (2 * m + 1),
        η ((k : ℝ) / (m : ℝ)) * legendreCoeffEstHet t k X *
          Polynomial.shiftedLegendreOrthonormal k q := rfl

/-- Measurability of `fun X ↦ heterogeneousEstimator η t m X u`. -/
@[fun_prop]
theorem measurable_heterogeneousEstimator (η : ℝ → ℝ) {n : ℕ} (t : Fin n → ℕ) (m : ℕ) (u : ℝ) :
    Measurable (fun X : Fin n → ℕ ↦ heterogeneousEstimator η t m X u) :=
  measurable_of_countable _

/-- Reduction of `heterogeneousEstimator` to `legendreHahnEstimator` under equal trial counts
$t_i = t_0$ with $n \ge 1$ and $2m \le t_0$. -/
theorem heterogeneousEstimator_const (η : ℝ → ℝ) {n : ℕ} (hn : 1 ≤ n) (t₀ m : ℕ)
    (hmt : 2 * m ≤ t₀) (X : Fin n → ℕ) (q : ℝ) :
    heterogeneousEstimator η (fun _ : Fin n ↦ t₀) m X q =
      legendreHahnEstimator η t₀ m X q := by
  rw [heterogeneousEstimator_def, legendreHahnEstimator_def]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkt : k ≤ t₀ := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)).trans hmt
  rw [legendreCoeffEstHet_const hn t₀ k hkt X]

/-- Unbiasedness of `heterogeneousEstimator`: $\mathbb{E}_p[\widehat{p}_m^{\mathrm{het}}(u)] =
(V_m p)(u)$ whenever $1 \le n$ and $2m \le T = \max_i t_i$. -/
theorem integral_heterogeneousEstimator (η : ℝ → ℝ) {n : ℕ} (hn : 1 ≤ n) (t : Fin n → ℕ)
    {m : ℕ} (hmT : 2 * m ≤ maxTrials t) {s L pMax : ℝ} {p : ℝ → ℝ}
    (hp : p ∈ holderDensityClass s L pMax) (u : ℝ) :
    ∫ X : Fin n → ℕ, heterogeneousEstimator η t m X u ∂binomialSampleMeasure t p =
      filteredLegendreOp η m p u := by
  have := isProbabilityMeasure_binomialSampleMeasure t hp
  simp_rw [heterogeneousEstimator_def]
  rw [integral_finsetSum _ fun k _ ↦ integrable_sample hp _, filteredLegendreOp_def]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkT : k ≤ maxTrials t := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)).trans hmT
  have hfun : (fun X : Fin n → ℕ ↦
      η ((k : ℝ) / (m : ℝ)) * legendreCoeffEstHet t k X *
        Polynomial.shiftedLegendreOrthonormal k u) =
      fun X : Fin n → ℕ ↦
        (η ((k : ℝ) / (m : ℝ)) * Polynomial.shiftedLegendreOrthonormal k u) *
          legendreCoeffEstHet t k X := by
    ext X; ring
  rw [hfun, integral_const_mul, integral_legendreCoeffEstHet hn t k hkT hp]
  ring

end HeterogeneousEstimatorDef

/-! ### Section 2: Heterogeneous Variance Sum & Upper Bound (Theorem 6) -/

section HeterogeneousUpperBound

/-- Heterogeneous variance sum $S_{m, \mathbf{t}}(u) = \sum_{k=0}^m \varphi_k(u)^2 / \mathcal{I}_k$
from `main.tex`. -/
def heterogeneousVarianceSum {n : ℕ} (t : Fin n → ℕ) (m : ℕ) (u : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (m + 1),
    (Polynomial.shiftedLegendreOrthonormal k u) ^ 2 / aggregateInfo t k

/-- Definitional unfolding of `heterogeneousVarianceSum`. -/
lemma heterogeneousVarianceSum_def {n : ℕ} (t : Fin n → ℕ) (m : ℕ) (u : ℝ) :
    heterogeneousVarianceSum t m u =
      ∑ k ∈ Finset.range (m + 1),
        (Polynomial.shiftedLegendreOrthonormal k u) ^ 2 / aggregateInfo t k := rfl

/-- Nonnegativity of `heterogeneousVarianceSum`. -/
theorem heterogeneousVarianceSum_nonneg {n : ℕ} (t : Fin n → ℕ) (m : ℕ) (u : ℝ) :
    0 ≤ heterogeneousVarianceSum t m u :=
  Finset.sum_nonneg fun k _ ↦ div_nonneg (sq_nonneg _) (aggregateInfo_nonneg t k)

/-- Monotonicity of `heterogeneousVarianceSum` in the truncation degree `m`. -/
theorem heterogeneousVarianceSum_mono {n : ℕ} (t : Fin n → ℕ) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂)
    (u : ℝ) :
    heterogeneousVarianceSum t m₁ u ≤ heterogeneousVarianceSum t m₂ u := by
  rw [heterogeneousVarianceSum_def, heterogeneousVarianceSum_def]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (Nat.add_le_add_right hm 1))
    fun k _ _ ↦ div_nonneg (sq_nonneg _) (aggregateInfo_nonneg t k)

/-- Under equal trial counts $t_i = t_0$, $S_{m, \mathbf{t}}(u) = S_m(u) / n$. -/
theorem heterogeneousVarianceSum_const {n : ℕ} (t₀ m : ℕ) (u : ℝ) :
    heterogeneousVarianceSum (fun _ : Fin n ↦ t₀) m u = invEigenSum t₀ m u / (n : ℝ) := by
  rw [heterogeneousVarianceSum_def, invEigenSum_def, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [aggregateInfo_const, div_eq_mul_inv, mul_inv, div_eq_mul_inv]
  ring

private lemma filteredLegendreOp_sub_het (η : ℝ → ℝ) (m : ℕ) {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 1) (hg : IntervalIntegrable g volume 0 1) (q : ℝ) :
    filteredLegendreOp η m (fun v ↦ f v - g v) q =
      filteredLegendreOp η m f q - filteredLegendreOp η m g q := by
  simp only [filteredLegendreOp_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hc : ContinuousOn (Polynomial.shiftedLegendreOrthonormal k) (Set.uIcc 0 1) :=
    (Polynomial.continuous_shiftedLegendreOrthonormal k).continuousOn
  have hsub : (fun v ↦ (f v - g v) * Polynomial.shiftedLegendreOrthonormal k v) =
      fun v ↦ f v * Polynomial.shiftedLegendreOrthonormal k v -
        g v * Polynomial.shiftedLegendreOrthonormal k v := by
    ext v; ring
  rw [hsub, intervalIntegral.integral_sub (hf.mul_continuousOn hc) (hg.mul_continuousOn hc)]
  ring

private lemma filteredLegendreOp_smul_het (η : ℝ → ℝ) (m : ℕ) (c : ℝ) (f : ℝ → ℝ) (q : ℝ) :
    filteredLegendreOp η m (c • f) q = c * filteredLegendreOp η m f q := by
  simp only [filteredLegendreOp_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsmul : (fun v ↦ (c • f) v * Polynomial.shiftedLegendreOrthonormal k v) =
      fun v ↦ c * (f v * Polynomial.shiftedLegendreOrthonormal k v) := by
    ext v; simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [hsmul, intervalIntegral.integral_const_mul]
  ring

private lemma bias_bound_filteredLegendreOp {η : ℝ → ℝ} (hη : IsSmoothCutoff η)
    {s L : ℝ} (hs : 0 < s) :
    ∃ C_bias > 0, ∀ (m : ℕ) (u : ℝ) (p : ℝ → ℝ) (pMax : ℝ),
      1 ≤ m → u ∈ Set.Icc (0 : ℝ) 1 → p ∈ holderDensityClass s L pMax →
      |filteredLegendreOp η m p u - p u| ≤ C_bias * (m : ℝ) ^ (-s) := by
  obtain ⟨C_op, hC_op, hOp⟩ := filtered_legendre_supNorm_bound hη
  obtain ⟨C_jac, hC_jac, hJac⟩ := Polynomial.exists_poly_abs_sub_eval_le_of_holderNormIcc hs
  refine ⟨(C_op + 1) * C_jac * max L 1, by positivity, fun m u p pMax hm hu hp ↦ ?_⟩
  obtain ⟨_, _, hp_cd, hp_holder, hp_norm, -⟩ := (mem_holderDensityClass_iff s L pMax p).mp hp
  obtain ⟨P, hP_deg, hP_bd⟩ := hJac p hp_cd hp_holder m hm
  have hL_le : Real.holderNormIcc s p ≤ max L 1 := hp_norm.trans (le_max_left L 1)
  have hdiff_cont : ContinuousOn (fun x ↦ p x - P.eval x) (Set.Icc 0 1) :=
    hp_cd.continuousOn.sub P.continuous.continuousOn
  have hdiff_sup : Real.supNormIcc (fun x ↦ p x - P.eval x) ≤
      C_jac * max L 1 * (m : ℝ) ^ (-s) := by
    refine Real.supNormIcc_le (by positivity) fun x hx ↦ ?_
    exact (hP_bd x hx).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hL_le hC_jac.le) (Real.rpow_nonneg (Nat.cast_nonneg m) _))
  have hdecomp : filteredLegendreOp η m p u - p u =
      filteredLegendreOp η m (fun x ↦ p x - P.eval x) u - (p u - P.eval u) := by
    rw [filteredLegendreOp_sub_het η m (hp_cd.continuousOn.intervalIntegrable_of_Icc zero_le_one)
      (P.continuous.intervalIntegrable 0 1) u, filteredLegendreOp_reproduces_poly hη hm hP_deg u]
    ring
  have hV_sup : Real.supNormIcc (filteredLegendreOp η m (fun x ↦ p x - P.eval x)) ≤
      C_op * Real.supNormIcc (fun x ↦ p x - P.eval x) := by
    set M : ℝ := Real.supNormIcc (fun x ↦ p x - P.eval x)
    have hM_nn : 0 ≤ M := Real.supNormIcc_nonneg _
    rcases eq_or_lt_of_le hM_nn with hM0 | hM_pos
    · have hf0 : ∀ v ∈ Set.Icc (0 : ℝ) 1, p v - P.eval v = 0 := fun v hv ↦
        abs_nonpos_iff.mp ((Real.abs_le_supNormIcc hdiff_cont hv).trans hM0.symm.le)
      have hV0 : ∀ q : ℝ, filteredLegendreOp η m (fun x ↦ p x - P.eval x) q = 0 := fun q ↦ by
        rw [filteredLegendreOp_def]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        have hint0 : ∫ v in (0 : ℝ)..1,
            (p v - P.eval v) * Polynomial.shiftedLegendreOrthonormal k v = 0 := by
          rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
          refine setIntegral_eq_zero_of_forall_eq_zero fun v hv ↦ ?_
          rw [hf0 v (Ioo_subset_Icc_self hv), zero_mul]
        rw [hint0, mul_zero, zero_mul]
      rw [Real.supNormIcc_congr (fun q _ ↦ hV0 q), Real.supNormIcc_const, abs_zero, ← hM0, mul_zero]
    · have hscale_meas :
          AEStronglyMeasurable (M⁻¹ • fun x ↦ p x - P.eval x)
            (volume.restrict (Set.Icc 0 1)) :=
        (continuousOn_const.mul hdiff_cont).aestronglyMeasurable measurableSet_Icc
      have hscale_bd :
          ∀ᵐ v ∂volume.restrict (Set.Icc 0 1), |(M⁻¹ • fun x ↦ p x - P.eval x) v| ≤ 1 := by
        refine (ae_restrict_mem measurableSet_Icc).mono fun v hv ↦ ?_
        rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hM_pos)]
        exact (mul_le_mul_of_nonneg_left (Real.abs_le_supNormIcc hdiff_cont hv)
          (inv_pos.mpr hM_pos).le).trans_eq (inv_mul_cancel₀ hM_pos.ne')
      have h1 := hOp m hm (M⁻¹ • fun x ↦ p x - P.eval x) hscale_meas hscale_bd
      have hV_scale :
          filteredLegendreOp η m (M⁻¹ • fun x ↦ p x - P.eval x) =
            M⁻¹ • filteredLegendreOp η m (fun x ↦ p x - P.eval x) := by
        ext q; rw [Pi.smul_apply, smul_eq_mul, filteredLegendreOp_smul_het]
      rw [hV_scale, Real.supNormIcc_smul, abs_of_pos (inv_pos.mpr hM_pos),
        inv_mul_le_iff₀ hM_pos] at h1
      linarith [mul_comm M C_op]
  have hV_cont :
      ContinuousOn (filteredLegendreOp η m (fun x ↦ p x - P.eval x)) (Set.Icc 0 1) := by
    have hcont : Continuous (fun q ↦ filteredLegendreOp η m (fun x ↦ p x - P.eval x) q) := by
      simp_rw [filteredLegendreOp_def]
      fun_prop
    exact hcont.continuousOn
  rw [hdecomp]
  calc |filteredLegendreOp η m (fun x ↦ p x - P.eval x) u - (p u - P.eval u)|
      ≤ |filteredLegendreOp η m (fun x ↦ p x - P.eval x) u| + |p u - P.eval u| := abs_sub _ _
    _ ≤ C_op * Real.supNormIcc (fun x ↦ p x - P.eval x) +
          Real.supNormIcc (fun x ↦ p x - P.eval x) :=
        add_le_add ((Real.abs_le_supNormIcc hV_cont hu).trans hV_sup)
          (Real.abs_le_supNormIcc hdiff_cont hu)
    _ = (C_op + 1) * Real.supNormIcc (fun x ↦ p x - P.eval x) := by ring
    _ ≤ (C_op + 1) * (C_jac * max L 1 * (m : ℝ) ^ (-s)) :=
        mul_le_mul_of_nonneg_left hdiff_sup (by positivity)
    _ = (C_op + 1) * C_jac * max L 1 * (m : ℝ) ^ (-s) := by ring

private lemma binomialMixtureMeasure_eq_sum_dirac_het (t : ℕ) (p : ℝ → ℝ) :
    binomialMixtureMeasure t p =
      ∑ x ∈ Finset.range (t + 1), (binomialMixtureMeasure t p) {x} • Measure.dirac x := by
  refine Measure.ext_of_singleton fun k ↦ ?_
  rw [_root_.sum_apply]
  by_cases hk : k ∈ Finset.range (t + 1)
  · rw [Finset.sum_eq_single k (fun x _ hxk ↦ by simp [hxk]) (fun h ↦ absurd hk h)]
    simp
  · rw [Finset.sum_eq_zero fun x hx ↦ by
        have hxk : x ≠ k := fun h ↦ hk (h ▸ hx)
        simp [hxk]]
    have hkt : k ∈ (Set.Iic t)ᶜ := by
      simp only [Finset.mem_range, not_lt] at hk
      simpa [Set.mem_Iic] using hk
    exact measure_mono_null (Set.singleton_subset_iff.mpr hkt)
      (binomialMixtureMeasure_compl_Iic_eq_zero t p)

private lemma integrable_of_binomialMixtureMeasure_het (t : ℕ) {s L pMax : ℝ} {p : ℝ → ℝ}
    (hp : p ∈ holderDensityClass s L pMax) (g : ℕ → ℝ) :
    Integrable g (binomialMixtureMeasure t p) := by
  have := isProbabilityMeasure_binomialMixtureMeasure t hp
  rw [binomialMixtureMeasure_eq_sum_dirac_het t p]
  exact integrable_finsetSum_measure.mpr fun x _ ↦
    (integrable_dirac (by simp)).smul_measure (measure_ne_top _ _)

private lemma integral_binomialMixtureMeasure_eq_sum_het (t : ℕ) {s L pMax : ℝ} {p : ℝ → ℝ}
    (hp : p ∈ holderDensityClass s L pMax) (f : ℕ → ℝ) :
    ∫ x, f x ∂binomialMixtureMeasure t p =
      ∑ x ∈ Finset.range (t + 1), (binomialMixtureMeasure t p).real {x} * f x := by
  have := isProbabilityMeasure_binomialMixtureMeasure t hp
  nth_rw 1 [binomialMixtureMeasure_eq_sum_dirac_het t p]
  rw [integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [integral_smul_measure, integral_dirac, smul_eq_mul, measureReal_def]
  · exact fun x _ ↦ (integrable_dirac (by simp)).smul_measure (measure_ne_top _ _)

private lemma integral_pi_mul_eval_het_eq_zero {n : ℕ} (μ : Fin n → Measure ℕ)
    [∀ i, IsProbabilityMeasure (μ i)] {i j : Fin n} (hij : i ≠ j) (g : Fin n → ℕ → ℝ)
    (hg_mean : ∀ r : Fin n, ∫ x, g r x ∂μ r = 0) :
    ∫ X : Fin n → ℕ, g i (X i) * g j (X j) ∂Measure.pi μ = 0 := by
  have hindep := ProbabilityTheory.iIndepFun_pi (μ := μ)
    (X := fun _ (x : ℕ) ↦ x) (fun _ ↦ aemeasurable_id)
  have hij' : IndepFun (fun X : Fin n → ℕ ↦ g i (X i)) (fun X : Fin n → ℕ ↦ g j (X j))
      (Measure.pi μ) :=
    (hindep.indepFun hij).comp (measurable_of_countable (g i)) (measurable_of_countable (g j))
  rw [hij'.integral_fun_mul_eq_mul_integral
    (measurable_of_countable (fun X : Fin n → ℕ ↦ g i (X i))).aestronglyMeasurable
    (measurable_of_countable (fun X : Fin n → ℕ ↦ g j (X j))).aestronglyMeasurable,
    integral_pi_eval μ i (g i), hg_mean i, zero_mul]

private lemma variance_bound_heterogeneousEstimator {η : ℝ → ℝ} (hη : IsSmoothCutoff η)
    {n : ℕ} (hn : 1 ≤ n) (t : Fin n → ℕ) {m : ℕ} (hmT : 2 * m ≤ maxTrials t) (u : ℝ)
    {s L pMax : ℝ} {p : ℝ → ℝ} (hp : p ∈ holderDensityClass s L pMax) :
    ∫ X : Fin n → ℕ, (heterogeneousEstimator η t m X u - filteredLegendreOp η m p u) ^ 2
      ∂binomialSampleMeasure t p ≤
      pMax * heterogeneousVarianceSum t (2 * m) u := by
  have hP_coord : ∀ i : Fin n, IsProbabilityMeasure (binomialMixtureMeasure (t i) p) := fun i ↦
    isProbabilityMeasure_binomialMixtureMeasure (t i) hp
  have := isProbabilityMeasure_binomialSampleMeasure t hp
  obtain ⟨_, _, _, _, _, hp_sup⟩ := (mem_holderDensityClass_iff s L pMax p).mp hp
  have hpMax_nn : 0 ≤ pMax := (Real.supNormIcc_nonneg p).trans hp_sup
  let b : ℝ := filteredLegendreOp η m p u
  let h : Fin n → ℕ → ℝ := fun i x ↦
    ∑ k ∈ (Finset.range (2 * m + 1)).filter (fun k : ℕ ↦ k ≤ t i),
      η ((k : ℝ) / (m : ℝ)) *
        (Real.sqrt (bernsteinDurrmeyerEigenval (t i) k) / aggregateInfo t k) *
        Polynomial.shiftedLegendreOrthonormal k u *
        hahnPolynomial k (t i) x
  have hest_sum (X : Fin n → ℕ) :
      heterogeneousEstimator η t m X u = ∑ i : Fin n, h i (X i) := by
    rw [heterogeneousEstimator_def]
    simp_rw [legendreCoeffEstHet_def, h]
    have hterm : ∀ k ∈ Finset.range (2 * m + 1),
        η ((k : ℝ) / (m : ℝ)) *
          ((aggregateInfo t k)⁻¹ *
            ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ k ≤ t i),
              Real.sqrt (bernsteinDurrmeyerEigenval (t i) k) *
                hahnPolynomial k (t i) (X i)) *
          Polynomial.shiftedLegendreOrthonormal k u =
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ k ≤ t i),
          η ((k : ℝ) / (m : ℝ)) *
            (Real.sqrt (bernsteinDurrmeyerEigenval (t i) k) / aggregateInfo t k) *
            Polynomial.shiftedLegendreOrthonormal k u *
            hahnPolynomial k (t i) (X i) := by
      intro k _
      have hmul :
          (aggregateInfo t k)⁻¹ *
            ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ k ≤ t i),
              Real.sqrt (bernsteinDurrmeyerEigenval (t i) k) *
                hahnPolynomial k (t i) (X i) =
            ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ k ≤ t i),
              (aggregateInfo t k)⁻¹ *
                (Real.sqrt (bernsteinDurrmeyerEigenval (t i) k) *
                  hahnPolynomial k (t i) (X i)) :=
        Finset.mul_sum (R := ℝ) _ _ _
      have hmul2 :
          (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ k ≤ t i),
            (aggregateInfo t k)⁻¹ *
              (Real.sqrt (bernsteinDurrmeyerEigenval (t i) k) *
                hahnPolynomial k (t i) (X i))) *
            (η ((k : ℝ) / (m : ℝ)) * Polynomial.shiftedLegendreOrthonormal k u) =
            ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ k ≤ t i),
              ((aggregateInfo t k)⁻¹ *
                (Real.sqrt (bernsteinDurrmeyerEigenval (t i) k) *
                  hahnPolynomial k (t i) (X i))) *
                (η ((k : ℝ) / (m : ℝ)) * Polynomial.shiftedLegendreOrthonormal k u) :=
        Finset.sum_mul (R := ℝ) _ _ _
      rw [mul_comm (η _), mul_assoc, hmul, hmul2]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [div_eq_mul_inv]
      ring
    rw [Finset.sum_congr rfl hterm]
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
  let μ : Fin n → ℕ → ℝ := fun i x ↦ h i x - ∫ y, h i y ∂binomialMixtureMeasure (t i) p
  have hsum_mean : ∑ i : Fin n, ∫ y, h i y ∂binomialMixtureMeasure (t i) p = b := by
    have h1 : ∑ i : Fin n, ∫ y, h i y ∂binomialMixtureMeasure (t i) p =
        ∫ X : Fin n → ℕ, ∑ i : Fin n, h i (X i) ∂binomialSampleMeasure t p := by
      rw [binomialSampleMeasure_def,
        integral_finsetSum _ fun i _ ↦ by
          rw [← binomialSampleMeasure_def]
          exact integrable_sample hp _]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact (integral_pi_eval (fun j ↦ binomialMixtureMeasure (t j) p) i (h i)).symm
    rw [h1]
    simp_rw [← hest_sum]
    exact integral_heterogeneousEstimator η hn t hmT hp u
  have hμ_mean (i : Fin n) : ∫ y, μ i y ∂binomialMixtureMeasure (t i) p = 0 := by
    dsimp only [μ]
    rw [integral_sub (integrable_of_binomialMixtureMeasure_het (t i) hp (h i))
      (integrable_const _), integral_const]
    simp [sub_self]
  have hcross (i j : Fin n) (hij : i ≠ j) :
      ∫ X : Fin n → ℕ, μ i (X i) * μ j (X j) ∂binomialSampleMeasure t p = 0 := by
    rw [binomialSampleMeasure_def]
    exact integral_pi_mul_eval_het_eq_zero (fun r ↦ binomialMixtureMeasure (t r) p) hij μ hμ_mean
  have hdiag (i : Fin n) :
      ∫ X : Fin n → ℕ, μ i (X i) * μ i (X i) ∂binomialSampleMeasure t p =
        ∫ y, (μ i y) ^ 2 ∂binomialMixtureMeasure (t i) p := by
    rw [binomialSampleMeasure_def]
    simpa only [sq] using
      integral_pi_eval (fun r ↦ binomialMixtureMeasure (t r) p) i (fun y ↦ μ i y * μ i y)
  have hvar_split :
      ∫ X : Fin n → ℕ, (heterogeneousEstimator η t m X u - b) ^ 2
        ∂binomialSampleMeasure t p =
        ∑ i : Fin n, ∫ y, (μ i y) ^ 2 ∂binomialMixtureMeasure (t i) p := by
    have hfun : (fun X : Fin n → ℕ ↦ (heterogeneousEstimator η t m X u - b) ^ 2) =
        fun X : Fin n → ℕ ↦ ∑ i : Fin n, ∑ j : Fin n, μ i (X i) * μ j (X j) := by
      ext X
      rw [hest_sum X, ← hsum_mean, ← Finset.sum_sub_distrib, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
    rw [hfun, integral_finsetSum _ fun i _ ↦ integrable_sample hp _]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ integrable_sample hp _,
      Finset.sum_eq_single i (fun j _ hji ↦ hcross i j hji.symm)
        (fun hi ↦ absurd (Finset.mem_univ i) hi), hdiag i]
  have hsecond (i : Fin n) :
      ∫ y, (μ i y) ^ 2 ∂binomialMixtureMeasure (t i) p ≤
        ∫ y, (h i y) ^ 2 ∂binomialMixtureMeasure (t i) p := by
    set m_i : ℝ := ∫ y, h i y ∂binomialMixtureMeasure (t i) p
    have hint_h := integrable_of_binomialMixtureMeasure_het (t i) hp (h i)
    have hint_h2 := integrable_of_binomialMixtureMeasure_het (t i) hp (fun y ↦ (h i y) ^ 2)
    have hsub_eq : (fun y : ℕ ↦ (μ i y) ^ 2) =
        fun y : ℕ ↦ ((h i y) ^ 2 - 2 * m_i * h i y) + m_i ^ 2 := by
      ext y; dsimp only [μ, m_i]; ring
    rw [hsub_eq,
      integral_add (f := fun y : ℕ ↦ (h i y) ^ 2 - 2 * m_i * h i y)
        (g := fun _ : ℕ ↦ m_i ^ 2) (hint_h2.sub (hint_h.const_mul _)) (integrable_const _),
      integral_sub (f := fun y : ℕ ↦ (h i y) ^ 2) (g := fun y : ℕ ↦ 2 * m_i * h i y)
        hint_h2 (hint_h.const_mul _),
      integral_const_mul, integral_const]
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
    nlinarith [sq_nonneg m_i]
  have hcoord_bound (i : Fin n) :
      ∫ y, (h i y) ^ 2 ∂binomialMixtureMeasure (t i) p ≤
        pMax * ∑ k ∈ (Finset.range (2 * m + 1)).filter (fun k : ℕ ↦ k ≤ t i),
          η ((k : ℝ) / (m : ℝ)) ^ 2 *
            (bernsteinDurrmeyerEigenval (t i) k / (aggregateInfo t k) ^ 2) *
            (Polynomial.shiftedLegendreOrthonormal k u) ^ 2 := by
    rw [integral_binomialMixtureMeasure_eq_sum_het (t i) hp]
    let S_i : Finset ℕ := (Finset.range (2 * m + 1)).filter (fun k : ℕ ↦ k ≤ t i)
    let a_i : ℕ → ℝ := fun k ↦
      η ((k : ℝ) / (m : ℝ)) *
        (Real.sqrt (bernsteinDurrmeyerEigenval (t i) k) / aggregateInfo t k) *
        Polynomial.shiftedLegendreOrthonormal k u
    calc ∑ x ∈ Finset.range (t i + 1), (binomialMixtureMeasure (t i) p).real {x} * (h i x) ^ 2
        ≤ ∑ x ∈ Finset.range (t i + 1), (pMax / ((t i : ℝ) + 1)) * (h i x) ^ 2 :=
          Finset.sum_le_sum fun x _ ↦
            mul_le_mul_of_nonneg_right (binomialMixtureMeasure_real_singleton_le (t i) x hp)
              (sq_nonneg _)
      _ = pMax * discreteInner (t i) (h i) (h i) := by
          rw [discreteInner_def, ← Finset.mul_sum]
          simp_rw [sq]
          have ht1 : ((t i : ℝ) + 1) ≠ 0 := by positivity
          field_simp [ht1]
      _ = pMax * ∑ k ∈ S_i,
            η ((k : ℝ) / (m : ℝ)) ^ 2 *
              (bernsteinDurrmeyerEigenval (t i) k / (aggregateInfo t k) ^ 2) *
              (Polynomial.shiftedLegendreOrthonormal k u) ^ 2 := by
          congr 1
          have hinner_prod : discreteInner (t i) (h i) (h i) =
              ∑ k ∈ S_i, ∑ ℓ ∈ S_i,
                (a_i k * a_i ℓ) *
                  discreteInner (t i) (hahnPolynomial k (t i))
                    (hahnPolynomial ℓ (t i)) := by
            simp only [discreteInner_def, h, S_i, a_i]
            rw [Finset.mul_sum]
            simp_rw [Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun ℓ _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
            ring
          rw [hinner_prod]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hkti : k ≤ t i := (Finset.mem_filter.mp hk).2
          have hdiag_k :
              (∑ ℓ ∈ S_i,
                (a_i k * a_i ℓ) *
                  discreteInner (t i) (hahnPolynomial k (t i))
                    (hahnPolynomial ℓ (t i))) = a_i k * a_i k := by
            rw [Finset.sum_eq_single k (fun ℓ hℓ hℓk ↦ ?_) (fun hnk ↦ absurd hk hnk)]
            · rw [discreteInner_hahnPolynomial hkti hkti]
              simp
            · have hℓti : ℓ ≤ t i := (Finset.mem_filter.mp hℓ).2
              rw [discreteInner_hahnPolynomial hkti hℓti]
              split_ifs with heq
              · exact absurd heq hℓk.symm
              · exact mul_zero _
          rw [hdiag_k]
          dsimp only [a_i]
          have hsq : Real.sqrt (bernsteinDurrmeyerEigenval (t i) k) *
              Real.sqrt (bernsteinDurrmeyerEigenval (t i) k) =
              bernsteinDurrmeyerEigenval (t i) k :=
            Real.mul_self_sqrt (bernsteinDurrmeyerEigenval_nonneg (t i) k)
          calc η ((k : ℝ) / (m : ℝ)) *
                (Real.sqrt (bernsteinDurrmeyerEigenval (t i) k) / aggregateInfo t k) *
                Polynomial.shiftedLegendreOrthonormal k u *
                (η ((k : ℝ) / (m : ℝ)) *
                  (Real.sqrt (bernsteinDurrmeyerEigenval (t i) k) / aggregateInfo t k) *
                  Polynomial.shiftedLegendreOrthonormal k u)
              = η ((k : ℝ) / (m : ℝ)) ^ 2 *
                  ((Real.sqrt (bernsteinDurrmeyerEigenval (t i) k) *
                    Real.sqrt (bernsteinDurrmeyerEigenval (t i) k)) /
                    (aggregateInfo t k) ^ 2) *
                  (Polynomial.shiftedLegendreOrthonormal k u) ^ 2 := by ring
            _ = η ((k : ℝ) / (m : ℝ)) ^ 2 *
                  (bernsteinDurrmeyerEigenval (t i) k / (aggregateInfo t k) ^ 2) *
                  (Polynomial.shiftedLegendreOrthonormal k u) ^ 2 := by rw [hsq]
  calc ∫ X : Fin n → ℕ, (heterogeneousEstimator η t m X u - b) ^ 2
        ∂binomialSampleMeasure t p
      = ∑ i : Fin n, ∫ y, (μ i y) ^ 2 ∂binomialMixtureMeasure (t i) p := hvar_split
    _ ≤ ∑ i : Fin n, ∫ y, (h i y) ^ 2 ∂binomialMixtureMeasure (t i) p :=
        Finset.sum_le_sum fun i _ ↦ hsecond i
    _ ≤ ∑ i : Fin n,
          pMax * ∑ k ∈ (Finset.range (2 * m + 1)).filter (fun k : ℕ ↦ k ≤ t i),
            η ((k : ℝ) / (m : ℝ)) ^ 2 *
              (bernsteinDurrmeyerEigenval (t i) k / (aggregateInfo t k) ^ 2) *
              (Polynomial.shiftedLegendreOrthonormal k u) ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ hcoord_bound i
    _ = pMax * ∑ k ∈ Finset.range (2 * m + 1),
          η ((k : ℝ) / (m : ℝ)) ^ 2 *
            ((∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ k ≤ t i),
              bernsteinDurrmeyerEigenval (t i) k) / (aggregateInfo t k) ^ 2) *
            (Polynomial.shiftedLegendreOrthonormal k u) ^ 2 := by
        rw [← Finset.mul_sum]
        congr 1
        simp_rw [Finset.sum_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_div, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        split_ifs <;> ring
    _ ≤ pMax * heterogeneousVarianceSum t (2 * m) u := by
        rw [heterogeneousVarianceSum_def]
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk ↦ ?_) hpMax_nn
        have hkT : k ≤ maxTrials t := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)).trans hmT
        have hIk_pos : 0 < aggregateInfo t k := aggregateInfo_pos_of_le hn t hkT
        have hsum_eq :
            ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ k ≤ t i),
              bernsteinDurrmeyerEigenval (t i) k = aggregateInfo t k := by
          rw [aggregateInfo_def, Finset.sum_filter]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          split_ifs with hkti
          · rfl
          · exact (bernsteinDurrmeyerEigenval_eq_zero_of_lt (not_le.mp hkti)).symm
        rw [hsum_eq,
          show aggregateInfo t k / (aggregateInfo t k) ^ 2 = (aggregateInfo t k)⁻¹ by
            field_simp [hIk_pos.ne']]
        have hη_sq : η ((k : ℝ) / (m : ℝ)) ^ 2 ≤ 1 := by
          have h01 := hη.2.1 ((k : ℝ) / (m : ℝ))
          nlinarith
        calc η ((k : ℝ) / (m : ℝ)) ^ 2 * (aggregateInfo t k)⁻¹ *
                (Polynomial.shiftedLegendreOrthonormal k u) ^ 2
            ≤ 1 * (aggregateInfo t k)⁻¹ *
                (Polynomial.shiftedLegendreOrthonormal k u) ^ 2 :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hη_sq (inv_nonneg.mpr hIk_pos.le)) (sq_nonneg _)
          _ = (Polynomial.shiftedLegendreOrthonormal k u) ^ 2 / aggregateInfo t k := by
              rw [one_mul, div_eq_mul_inv, mul_comm]

/-- **Theorem 6**: pointwise mean squared error upper
bound for the Legendre–Hahn series estimator $\widehat{p}_m^{\mathrm{het}}(u)$ under trial
heterogeneity, $1 \le n$, $1 \le m$, $2m \le T = \max_i t_i$, and
$p \in \mathcal{H}^s(L, p_{\max})$. -/
theorem heterogeneous_upper_bound {η : ℝ → ℝ} (hη : IsSmoothCutoff η) {s L pMax : ℝ} (hs : 0 < s) :
    ∃ C > 0, ∀ {n : ℕ} (t : Fin n → ℕ) (m : ℕ) (u : ℝ) (p : ℝ → ℝ),
      1 ≤ n → 1 ≤ m → 2 * m ≤ maxTrials t → u ∈ Set.Icc (0 : ℝ) 1 →
      p ∈ holderDensityClass s L pMax →
      ∫ X : Fin n → ℕ, (heterogeneousEstimator η t m X u - p u) ^ 2
        ∂binomialSampleMeasure t p ≤
        C * ((m : ℝ) ^ (-2 * s) + pMax * heterogeneousVarianceSum t (2 * m) u) := by
  obtain ⟨C_bias, hC_bias, hBias⟩ := bias_bound_filteredLegendreOp hη (L := L) hs
  refine ⟨max (C_bias ^ 2) 1, by positivity, fun {n} t m u p hn hm1 hmT hu hp ↦ ?_⟩
  have := isProbabilityMeasure_binomialSampleMeasure t hp
  let b : ℝ := filteredLegendreOp η m p u
  have hdecomp :
      ∫ X : Fin n → ℕ, (heterogeneousEstimator η t m X u - p u) ^ 2
        ∂binomialSampleMeasure t p =
        (∫ X : Fin n → ℕ, (heterogeneousEstimator η t m X u - b) ^ 2
          ∂binomialSampleMeasure t p) + (b - p u) ^ 2 := by
    have hfun : (fun X : Fin n → ℕ ↦ (heterogeneousEstimator η t m X u - p u) ^ 2) =
        fun X : Fin n → ℕ ↦
          ((heterogeneousEstimator η t m X u - b) ^ 2 +
            2 * (b - p u) * (heterogeneousEstimator η t m X u - b)) + (b - p u) ^ 2 := by
      ext X; ring
    rw [hfun,
      integral_add (f := fun X : Fin n → ℕ ↦ (heterogeneousEstimator η t m X u - b) ^ 2 +
        2 * (b - p u) * (heterogeneousEstimator η t m X u - b))
        (g := fun _ : Fin n → ℕ ↦ (b - p u) ^ 2) (integrable_sample hp _) (integrable_sample hp _),
      integral_add (f := fun X : Fin n → ℕ ↦ (heterogeneousEstimator η t m X u - b) ^ 2)
        (g := fun X : Fin n → ℕ ↦ 2 * (b - p u) * (heterogeneousEstimator η t m X u - b))
        (integrable_sample hp _) (integrable_sample hp _),
      integral_const_mul,
      integral_sub (f := fun X : Fin n → ℕ ↦ heterogeneousEstimator η t m X u)
        (g := fun _ : Fin n → ℕ ↦ b) (integrable_sample hp _) (integrable_sample hp _),
      integral_heterogeneousEstimator η hn t hmT hp u, integral_const]
    simp [b, sub_self]
  have hbias_sq : (b - p u) ^ 2 ≤ max (C_bias ^ 2) 1 * (m : ℝ) ^ (-2 * s) := by
    have h1 := hBias m u p pMax hm1 hu hp
    have h2 : (b - p u) ^ 2 ≤ C_bias ^ 2 * ((m : ℝ) ^ (-s)) ^ 2 := by
      rw [← sq_abs, ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have hrpow : ((m : ℝ) ^ (-s)) ^ 2 = (m : ℝ) ^ (-2 * s) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg m)]
      congr 1; push_cast; ring
    rw [hrpow] at h2
    exact h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg (Nat.cast_nonneg m) _))
  have hvar := variance_bound_heterogeneousEstimator hη hn t hmT u hp
  have hvar_le :
      ∫ X : Fin n → ℕ, (heterogeneousEstimator η t m X u - b) ^ 2
        ∂binomialSampleMeasure t p ≤
        max (C_bias ^ 2) 1 * (pMax * heterogeneousVarianceSum t (2 * m) u) := by
    obtain ⟨_, _, _, _, _, hp_sup⟩ := (mem_holderDensityClass_iff s L pMax p).mp hp
    have hpMax_nn : 0 ≤ pMax := (Real.supNormIcc_nonneg p).trans hp_sup
    have hrhs_nn : 0 ≤ pMax * heterogeneousVarianceSum t (2 * m) u :=
      mul_nonneg hpMax_nn (heterogeneousVarianceSum_nonneg t (2 * m) u)
    exact hvar.trans (le_mul_of_one_le_left hrhs_nn (le_max_right _ _))
  rw [hdecomp, mul_add, add_comm]
  exact add_le_add hbias_sq hvar_le

private lemma sqrt_add_le_sqrt_add_sqrt_het {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  rw [Real.sqrt_le_left (by positivity), add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
  nlinarith [Real.sqrt_nonneg a, Real.sqrt_nonneg b]

private lemma integral_abs_le_sqrt_integral_sq_het {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ}
    (hf : Integrable f μ) (hf2 : Integrable (fun ω ↦ (f ω) ^ 2) μ) :
    ∫ ω, |f ω| ∂μ ≤ Real.sqrt (∫ ω, (f ω) ^ 2 ∂μ) := by
  let r : ℝ := ∫ ω, |f ω| ∂μ
  have hr_nn : 0 ≤ r := integral_nonneg fun _ ↦ abs_nonneg _
  have hpt : ∫ ω, (2 * r * |f ω|) ∂μ ≤ ∫ ω, ((f ω) ^ 2 + r ^ 2) ∂μ := by
    refine integral_mono (hf.abs.const_mul _) (hf2.add (integrable_const _)) fun ω ↦ ?_
    nlinarith [sq_nonneg (|f ω| - r), sq_abs (f ω)]
  rw [integral_const_mul, integral_add hf2 (integrable_const _), integral_const] at hpt
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul] at hpt
  have hsq : r ^ 2 ≤ ∫ ω, (f ω) ^ 2 ∂μ := by
    have : 2 * r * r ≤ (∫ ω, (f ω) ^ 2 ∂μ) + r ^ 2 := hpt
    linarith [sq r]
  calc r = Real.sqrt (r ^ 2) := (Real.sqrt_sq hr_nn).symm
    _ ≤ Real.sqrt (∫ ω, (f ω) ^ 2 ∂μ) := Real.sqrt_le_sqrt hsq

/-- Root mean squared error corollary of Theorem 6. -/
theorem sqrt_mse_heterogeneousEstimator_le {η : ℝ → ℝ} (hη : IsSmoothCutoff η)
    {s L pMax : ℝ} (hs : 0 < s) :
    ∃ C > 0, ∀ {n : ℕ} (t : Fin n → ℕ) (m : ℕ) (u : ℝ) (p : ℝ → ℝ),
      1 ≤ n → 1 ≤ m → 2 * m ≤ maxTrials t → u ∈ Set.Icc (0 : ℝ) 1 →
      p ∈ holderDensityClass s L pMax →
      Real.sqrt (∫ X : Fin n → ℕ, (heterogeneousEstimator η t m X u - p u) ^ 2
        ∂binomialSampleMeasure t p) ≤
        C * ((m : ℝ) ^ (-s) + Real.sqrt (pMax * heterogeneousVarianceSum t (2 * m) u)) := by
  obtain ⟨C, hC, hUB⟩ := heterogeneous_upper_bound hη (L := L) (pMax := pMax) hs
  refine ⟨Real.sqrt C, Real.sqrt_pos.mpr hC, fun {n} t m u p hn hm1 hmT hu hp ↦ ?_⟩
  obtain ⟨_, _, _, _, _, hp_sup⟩ := (mem_holderDensityClass_iff s L pMax p).mp hp
  have hpMax_nn : 0 ≤ pMax := (Real.supNormIcc_nonneg p).trans hp_sup
  have h1 := Real.sqrt_le_sqrt (hUB t m u p hn hm1 hmT hu hp)
  rw [Real.sqrt_mul hC.le] at h1
  have hrpow : Real.sqrt ((m : ℝ) ^ (-2 * s)) = (m : ℝ) ^ (-s) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (Nat.cast_nonneg m)]
    congr 1; ring
  have hvar_nn : 0 ≤ pMax * heterogeneousVarianceSum t (2 * m) u :=
    mul_nonneg hpMax_nn (heterogeneousVarianceSum_nonneg t (2 * m) u)
  have hsplit :=
    sqrt_add_le_sqrt_add_sqrt_het (Real.rpow_nonneg (Nat.cast_nonneg m) (-2 * s)) hvar_nn
  rw [hrpow] at hsplit
  exact h1.trans (mul_le_mul_of_nonneg_left hsplit (Real.sqrt_nonneg C))

/-- Pointwise $L^1$ risk corollary of Theorem 6. -/
theorem pointwiseRisk_heterogeneousEstimator_le {η : ℝ → ℝ} (hη : IsSmoothCutoff η)
    {s L pMax : ℝ} (hs : 0 < s) :
    ∃ C > 0, ∀ {n : ℕ} (t : Fin n → ℕ) (m : ℕ) (u : ℝ) (p : ℝ → ℝ),
      1 ≤ n → 1 ≤ m → 2 * m ≤ maxTrials t → u ∈ Set.Icc (0 : ℝ) 1 →
      p ∈ holderDensityClass s L pMax →
      pointwiseRisk t (fun X ↦ heterogeneousEstimator η t m X u) p u ≤
        C * ((m : ℝ) ^ (-s) + Real.sqrt (pMax * heterogeneousVarianceSum t (2 * m) u)) := by
  obtain ⟨C, hC, hSqrt⟩ := sqrt_mse_heterogeneousEstimator_le hη (L := L) (pMax := pMax) hs
  refine ⟨C, hC, fun {n} t m u p hn hm1 hmT hu hp ↦ ?_⟩
  have := isProbabilityMeasure_binomialSampleMeasure t hp
  rw [pointwiseRisk_def]
  exact (integral_abs_le_sqrt_integral_sq_het
    (integrable_sample hp _) (integrable_sample hp _)).trans
    (hSqrt t m u p hn hm1 hmT hu hp)

/-- Worst-case pointwise $L^1$ risk corollary over `holderDensityClass s L pMax` for the
heterogeneous Legendre–Hahn series estimator. -/
theorem worstCaseRisk_heterogeneousEstimator_le {η : ℝ → ℝ} (hη : IsSmoothCutoff η)
    {s L pMax : ℝ} (hs : 0 < s) (hne : (holderDensityClass s L pMax).Nonempty) :
    ∃ C > 0, ∀ {n : ℕ} (t : Fin n → ℕ) (m : ℕ) (u : ℝ),
      1 ≤ n → 1 ≤ m → 2 * m ≤ maxTrials t → u ∈ Set.Icc (0 : ℝ) 1 →
      worstCaseRisk t s L pMax u (fun X ↦ heterogeneousEstimator η t m X u) ≤
        C * ((m : ℝ) ^ (-s) + Real.sqrt (pMax * heterogeneousVarianceSum t (2 * m) u)) := by
  obtain ⟨C, hC, hPt⟩ := pointwiseRisk_heterogeneousEstimator_le hη (L := L) (pMax := pMax) hs
  refine ⟨C, hC, fun {n} t m u hn hm1 hmT hu ↦ ?_⟩
  rw [worstCaseRisk_def]
  refine csSup_le (hne.image _) ?_
  rintro _ ⟨p, hp, rfl⟩
  exact hPt t m u p hn hm1 hmT hu hp

end HeterogeneousUpperBound

/-! ### Section 3: Minimax Rate Under Trial Heterogeneity (Corollary 4) -/

section HeterogeneousMinimaxRate

/-- Upper bound half of Corollary 4: for every
admissible degree $m \in \mathcal{M}_{\mathbf{t}}$, the heterogeneous minimax risk is at most
$C_{\mathrm{ub}} (m^{-s} + \sqrt{m / \mathcal{I}_m})$. -/
theorem minimaxRiskHet_le_of_mem_admissibleDegreesHetero
    {η : ℝ → ℝ} (hη : IsSmoothCutoff η) {s L pMax : ℝ} (hs : 0 < s)
    (hne : (holderDensityClass s L pMax).Nonempty)
    {δ : ℝ} {R W₀ : ℕ} {c_blk C_blk ρ : ℝ} {m₀ t₀ : ℕ}
    (h_homo : IsAdmissibleHomoConstants δ (Real.holderIntPart s) R W₀ c_blk C_blk ρ m₀ t₀)
    {u : ℝ} (hu : u ∈ Set.Icc δ (1 - δ)) :
    ∃ C_ub > 0, ∀ {n : ℕ} (t : Fin n → ℕ), 1 ≤ n →
      IsAdmissibleHeteroConstants t δ (Real.holderIntPart s) R W₀ c_blk C_blk ρ m₀ t₀ →
      ∀ m ∈ admissibleDegreesHetero ρ m₀ t,
        minimaxRiskHet n t s L pMax u ≤
          C_ub * ((m : ℝ) ^ (-s) + Real.sqrt ((m : ℝ) / aggregateInfo t m)) := by
  obtain ⟨C_est, hC_est, hEst⟩ :=
    worstCaseRisk_heterogeneousEstimator_le hη (L := L) (pMax := pMax) hs hne
  obtain ⟨C_φ, hC_φ_pos, hC_φ⟩ := exists_shiftedLegendreOrthonormal_bound h_homo.hδ
  obtain ⟨p₀, hp₀⟩ := hne
  obtain ⟨_, _, _, _, _, hp₀_sup⟩ := (mem_holderDensityClass_iff s L pMax p₀).mp hp₀
  have hpMax_nn : 0 ≤ pMax := (Real.supNormIcc_nonneg p₀).trans hp₀_sup
  have hu01 : u ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(lt_of_lt_of_le h_homo.hδ.1 hu.1).le, by linarith [h_homo.hδ.1, hu.2]⟩
  let C_ub : ℝ := C_est * max ((3 : ℝ) ^ s) (Real.sqrt (max pMax 1 * (2 * C_φ ^ 2)))
  refine ⟨C_ub, by positivity, fun {n} t hn h m hm ↦ ?_⟩
  have hm_ge_m₀ : m₀ ≤ m := le_of_mem_admissibleDegreesHomo hm
  have hm_ge4 : 4 ≤ m := by
    have := h_homo.hm₀; have := h_homo.hW₀; omega
  have hmT : m ≤ maxTrials t := le_maxTrials_of_mem_admissibleDegreesHetero h hm
  let j : ℕ := m / 2
  have hj1 : 1 ≤ j := by omega
  have h2jm : 2 * j ≤ m := Nat.mul_div_le m 2
  have h2jT : 2 * j ≤ maxTrials t := h2jm.trans hmT
  have hm_le_3j : (m : ℝ) ≤ 3 * (j : ℝ) := by exact_mod_cast (by omega : m ≤ 3 * j)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hj_pos : (0 : ℝ) < (j : ℝ) := by positivity
  have hbias_j : (j : ℝ) ^ (-s) ≤ (3 : ℝ) ^ s * (m : ℝ) ^ (-s) := by
    calc (j : ℝ) ^ (-s)
        = (3 : ℝ) ^ s * (3 * (j : ℝ)) ^ (-s) := by
            rw [Real.mul_rpow (by positivity) hj_pos.le, Real.rpow_neg (by positivity),
              Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3), ← mul_assoc,
              mul_inv_cancel₀ (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3) s).ne', one_mul]
      _ ≤ (3 : ℝ) ^ s * (m : ℝ) ^ (-s) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_nonpos hm_pos hm_le_3j (by linarith)) (by positivity)
  have hIm_pos : 0 < aggregateInfo t m := aggregateInfo_pos_of_le hn t hmT
  have hS_le :
      heterogeneousVarianceSum t (2 * j) u ≤ 2 * C_φ ^ 2 * ((m : ℝ) / aggregateInfo t m) := by
    have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
    calc heterogeneousVarianceSum t (2 * j) u
        ≤ heterogeneousVarianceSum t m u := heterogeneousVarianceSum_mono t h2jm u
      _ ≤ ∑ k ∈ Finset.range (m + 1), C_φ ^ 2 / aggregateInfo t m := by
          rw [heterogeneousVarianceSum_def]
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have hφ_sq : (Polynomial.shiftedLegendreOrthonormal k u) ^ 2 ≤ C_φ ^ 2 := by
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hC_φ k u hu) 2
          exact div_le_div₀ (by positivity) hφ_sq hIm_pos (aggregateInfo_antitone t hkm)
      _ = ((m : ℝ) + 1) * (C_φ ^ 2 / aggregateInfo t m) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      _ ≤ (2 * (m : ℝ)) * (C_φ ^ 2 / aggregateInfo t m) :=
          mul_le_mul_of_nonneg_right (by linarith) (div_nonneg (sq_nonneg _) hIm_pos.le)
      _ = 2 * C_φ ^ 2 * ((m : ℝ) / aggregateInfo t m) := by ring
  have hvar_j :
      Real.sqrt (pMax * heterogeneousVarianceSum t (2 * j) u) ≤
        Real.sqrt (max pMax 1 * (2 * C_φ ^ 2)) * Real.sqrt ((m : ℝ) / aggregateInfo t m) := by
    rw [← Real.sqrt_mul (by positivity),
      show max pMax 1 * (2 * C_φ ^ 2) * ((m : ℝ) / aggregateInfo t m) =
        max pMax 1 * (2 * C_φ ^ 2 * ((m : ℝ) / aggregateInfo t m)) by ring]
    exact Real.sqrt_le_sqrt
      (mul_le_mul (le_max_left pMax 1) hS_le
        (heterogeneousVarianceSum_nonneg t (2 * j) u) (by positivity))
  calc minimaxRiskHet n t s L pMax u
      ≤ worstCaseRisk t s L pMax u (fun X : Fin n → ℕ ↦ heterogeneousEstimator η t j X u) :=
        minimaxRiskHet_le_worstCaseRisk t s L pMax u (measurable_heterogeneousEstimator η t j u)
    _ ≤ C_est * ((j : ℝ) ^ (-s) + Real.sqrt (pMax * heterogeneousVarianceSum t (2 * j) u)) :=
        hEst t j u hn hj1 h2jT hu01
    _ ≤ C_est * ((3 : ℝ) ^ s * (m : ℝ) ^ (-s) +
          Real.sqrt (max pMax 1 * (2 * C_φ ^ 2)) * Real.sqrt ((m : ℝ) / aggregateInfo t m)) :=
        mul_le_mul_of_nonneg_left (add_le_add hbias_j hvar_j) hC_est.le
    _ ≤ C_ub * ((m : ℝ) ^ (-s) + Real.sqrt ((m : ℝ) / aggregateInfo t m)) := by
        dsimp only [C_ub]
        rw [mul_assoc C_est]
        refine mul_le_mul_of_nonneg_left ?_ hC_est.le
        rw [mul_add]
        exact add_le_add
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hm_pos.le _))
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))

/-- **Corollary 4 (`\label{cor:heterogeneous_minimax_rate}`, minimax rate under trial
heterogeneity)**: for $u \in [\delta, 1 - \delta]$, $L, p_{\max} > 1$, and Assumption 2, there exist
$0 < c_{\mathrm{lb}} \le C_{\mathrm{ub}}$ such that
$\mathcal{R}_{n, \mathbf{t}} \asymp \min_{m \in \mathcal{M}_{\mathbf{t}}}
\{m^{-s} + \sqrt{m / \mathcal{I}_m}\}$. -/
theorem heterogeneous_minimax_rate {s : ℝ} (hs : 0 < s)
    {δ : ℝ} {R W₀ : ℕ} {c_blk C_blk ρ : ℝ} {m₀ t₀ : ℕ}
    (h_homo : IsAdmissibleHomoConstants δ (Real.holderIntPart s) R W₀ c_blk C_blk ρ m₀ t₀)
    {u : ℝ} (hu : u ∈ Set.Icc δ (1 - δ))
    {L pMax : ℝ} (hL : 1 < L) (hpMax : 1 < pMax) :
    ∃ (c_lb C_ub : ℝ), 0 < c_lb ∧ 0 < C_ub ∧
      ∀ {n : ℕ} (t : Fin n → ℕ), 1 ≤ n →
        IsAdmissibleHeteroConstants t δ (Real.holderIntPart s) R W₀ c_blk C_blk ρ m₀ t₀ →
        (∀ m ∈ admissibleDegreesHetero ρ m₀ t,
          minimaxRiskHet n t s L pMax u ≤
            C_ub * ((m : ℝ) ^ (-s) + Real.sqrt ((m : ℝ) / aggregateInfo t m))) ∧
        (∃ m ∈ admissibleDegreesHetero ρ m₀ t,
          c_lb * ((m : ℝ) ^ (-s) + Real.sqrt ((m : ℝ) / aggregateInfo t m)) ≤
            minimaxRiskHet n t s L pMax u) := by
  obtain ⟨η, hη⟩ := exists_isSmoothCutoff
  obtain ⟨C_ub, hC_ub, hUB⟩ := minimaxRiskHet_le_of_mem_admissibleDegreesHetero
    hη hs ⟨fun _ ↦ 1, one_mem_holderDensityClass hL.le hpMax.le⟩ h_homo hu
  obtain ⟨c_lb, hc_lb, hLB⟩ := heterogeneous_lower_bound hs hu hL hpMax
    (R := R) (W₀ := W₀) (c_blk := c_blk) (C_blk := C_blk) (ρ := ρ) (m₀ := m₀) (t₀ := t₀)
  exact ⟨c_lb, C_ub, hc_lb, hC_ub, fun t hn h ↦ ⟨hUB t hn h, hLB t hn h⟩⟩

end HeterogeneousMinimaxRate

end Papers.arxiv_2610_04135
