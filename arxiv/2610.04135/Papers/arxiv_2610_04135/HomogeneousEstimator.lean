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

public import PaperLib.Analysis.Approximation.AlgebraicJackson
public import Papers.arxiv_2610_04135.BernsteinDurrmeyer
public import Papers.arxiv_2610_04135.Setup

import PaperLib.Analysis.OrthogonalPolynomials.LegendreMehler
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.Independence.Integration

/-!
# Legendre–Hahn Series Estimator and Homogeneous Risk Upper Bound

Formalizes Sections 4.1–4.2 of `arXiv:2610.04135` (`main.tex`),
constructing the regularized orthogonal series estimator in the singular system of the binomial
mixture operator and proving its pointwise bias–variance upper bound under homogeneous trials:

1. **Singular-system expectation identities (Proposition 1)**:
   `singular_system_cond_expectation` and `singular_system_expectation`
   (`\eqref{eq:coefficient_identity}`).
2. **Smooth cutoff & Legendre–Hahn series estimator (Definition 3)**: `IsSmoothCutoff`,
`exists_isSmoothCutoff`,
   `legendreCoeffEstHomo` (`\eqref{eq:coefficient_estimator}`), `legendreHahnEstimator`
   (`\eqref{eq:legendre_hahn_estimator}`), `measurable_legendreHahnEstimator`,
   `filteredLegendreOp`, `integral_legendreHahnEstimator`, and `filteredLegendreOp_reproduces_poly`.
3. **Uniform $L^\infty([0, 1])$ stability (Lemma 7)**:
   `filtered_legendre_supNorm_bound` via three-fold discrete summation by parts and positivity of
   `Polynomial.filteredLegendreKernel`.
4. **Homogeneous pointwise risk upper bound (Theorem 4)**:
   `upper_bound`, `sqrt_mse_legendreHahnEstimator_le`, `pointwiseRisk_legendreHahnEstimator_le`,
   and `worstCaseRisk_legendreHahnEstimator_le`.

## Main declarations

* `singular_system_cond_expectation`, `singular_system_expectation`
* `IsSmoothCutoff`, `exists_isSmoothCutoff`, `legendreCoeffEstHomo`, `legendreCoeffEstHomo_def`,
  `legendreHahnEstimator`, `legendreHahnEstimator_def`, `measurable_legendreHahnEstimator`,
  `filteredLegendreOp`, `filteredLegendreOp_def`, `integral_legendreHahnEstimator`,
  `filteredLegendreOp_reproduces_poly`
* `filtered_legendre_supNorm_bound`
* `upper_bound`, `sqrt_mse_legendreHahnEstimator_le`, `pointwiseRisk_legendreHahnEstimator_le`,
  `worstCaseRisk_legendreHahnEstimator_le`

## Source correspondence

* `main.tex` (`arXiv:2610.04135`):
  - `\label{sec:proposed_estimator}`.
  - `\label{sec:upper_bias_variance}`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal BigOperators Nat Polynomial

namespace Papers.arxiv_2610_04135

/-! ### Section 1: Singular System Expectation Identities (Proposition 1) -/

section SingularSystem

private lemma binomialMixtureMeasure_eq_sum_dirac (t : ℕ) (p : ℝ → ℝ) :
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

private lemma integral_binomialMixtureMeasure_eq_sum (t : ℕ) {s L pMax : ℝ} {p : ℝ → ℝ}
    (hp : p ∈ holderDensityClass s L pMax) (f : ℕ → ℝ) :
    ∫ x, f x ∂binomialMixtureMeasure t p =
      ∑ x ∈ Finset.range (t + 1), (binomialMixtureMeasure t p).real {x} * f x := by
  have := isProbabilityMeasure_binomialMixtureMeasure t hp
  nth_rw 1 [binomialMixtureMeasure_eq_sum_dirac t p]
  rw [integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [integral_smul_measure, integral_dirac, smul_eq_mul, measureReal_def]
  · exact fun x _ ↦ (integrable_dirac (by simp)).smul_measure (measure_ne_top _ _)

/-- **Proposition 1**: conditional expectation of the $k$-th
normalized Hahn polynomial $\psi_{k, t}(X)$ given $Q = q$ equals
$\sqrt{\lambda_{t, k}} \varphi_k(q)$ for all $k \le t$. -/
theorem singular_system_cond_expectation {k t : ℕ} (hk : k ≤ t) (q : ℝ) :
    ∑ x ∈ Finset.range (t + 1),
        hahnPolynomial k t x * (bernsteinPolynomial ℝ t x).eval q =
      Real.sqrt (bernsteinDurrmeyerEigenval t k) *
        Polynomial.shiftedLegendreOrthonormal k q :=
  sum_bernsteinPolynomial_mul_hahnPolynomial hk q

/-- **Proposition 1 (`\eqref{eq:coefficient_identity}`)**: unconditional expectation of
$\psi_{k, t}(X)$ under `binomialMixtureMeasure t p` equals
$\sqrt{\lambda_{t, k}} \langle p, \varphi_k \rangle_{L^2([0, 1])}$ for all $k \le t$. -/
theorem singular_system_expectation (t k : ℕ) (hk : k ≤ t) {s L pMax : ℝ} {p : ℝ → ℝ}
    (hp : p ∈ holderDensityClass s L pMax) :
    ∫ x, hahnPolynomial k t x ∂binomialMixtureMeasure t p =
      Real.sqrt (bernsteinDurrmeyerEigenval t k) *
        ∫ q in (0 : ℝ)..1, p q * Polynomial.shiftedLegendreOrthonormal k q := by
  obtain ⟨hp_nn, _, hp_cd, -⟩ := (mem_holderDensityClass_iff s L pMax p).mp hp
  have hint : ∀ x ∈ Finset.range (t + 1),
      IntervalIntegrable (fun q : ℝ ↦
        hahnPolynomial k t x * ((bernsteinPolynomial ℝ t x).eval q * p q))
        volume 0 1 := fun x _ ↦
    ((hp_cd.continuousOn.intervalIntegrable_of_Icc zero_le_one).continuousOn_mul
      (bernsteinPolynomial ℝ t x).continuous.continuousOn).const_mul _
  rw [integral_binomialMixtureMeasure_eq_sum t hp]
  simp_rw [binomialMixtureMeasure_real_singleton t _ hp_cd.continuousOn hp_nn,
    binomialMixtureOp_def, mul_comm _ (hahnPolynomial k t _),
    ← intervalIntegral.integral_const_mul]
  rw [← intervalIntegral.integral_finsetSum hint]
  refine intervalIntegral.integral_congr fun q _ ↦ ?_
  have hsum : ∑ x ∈ Finset.range (t + 1),
      hahnPolynomial k t x * ((bernsteinPolynomial ℝ t x).eval q * p q) =
      (∑ x ∈ Finset.range (t + 1),
        hahnPolynomial k t x * (bernsteinPolynomial ℝ t x).eval q) * p q := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun x _ ↦ by ring
  rw [hsum, singular_system_cond_expectation hk q]
  ring

end SingularSystem

/-! ### Section 2: Smooth Cutoff and Legendre–Hahn Series Estimator (Definition 3) -/

section EstimatorDefinition

/-- Smooth cutoff condition from Definition 3:
$\eta \in C^\infty(\mathbb{R})$ with $0 \le \eta \le 1$, $\eta(v) = 1$ for $v \le 1$, and
$\eta(v) = 0$ for $v \ge 2$. -/
def IsSmoothCutoff (η : ℝ → ℝ) : Prop :=
  ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) η ∧
    (∀ v, 0 ≤ η v ∧ η v ≤ 1) ∧
    (∀ v ≤ 1, η v = 1) ∧
    (∀ v ≥ 2, η v = 0)

/-- Existence of a smooth cutoff function satisfying `IsSmoothCutoff`, constructed from Mathlib's
`ContDiffBump` on `[0, 1]` with support inside `[-2, 2]`. -/
theorem exists_isSmoothCutoff : ∃ η : ℝ → ℝ, IsSmoothCutoff η := by
  let f : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  refine ⟨fun v ↦ if v ≤ 0 then 1 else (f : ℝ → ℝ) v, ?_, ?_, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    rcases lt_or_ge x 1 with hx1 | hx1
    · have hev : (fun v ↦ if v ≤ 0 then (1 : ℝ) else (f : ℝ → ℝ) v) =ᶠ[nhds x]
          fun _ ↦ (1 : ℝ) := by
        filter_upwards [Iio_mem_nhds hx1] with v hv
        split_ifs with hv0
        · rfl
        · refine f.one_of_mem_closedBall ?_
          rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_pos (not_le.mp hv0)]
          exact (Set.mem_Iio.mp hv).le
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · have hev : (fun v ↦ if v ≤ 0 then (1 : ℝ) else (f : ℝ → ℝ) v) =ᶠ[nhds x] f := by
        filter_upwards [Ioi_mem_nhds (lt_of_lt_of_le zero_lt_one hx1)] with v hv
        exact ite_eq_right_iff.mpr fun hle ↦ absurd (Set.mem_Ioi.mp hv) (not_lt.mpr hle)
      exact (f.contDiff (n := (⊤ : ℕ∞))).contDiffAt.congr_of_eventuallyEq hev
  · intro v
    dsimp only
    split_ifs
    · exact ⟨zero_le_one, le_rfl⟩
    · exact ⟨f.nonneg, f.le_one⟩
  · intro v hv
    dsimp only
    split_ifs with hv0
    · rfl
    · refine f.one_of_mem_closedBall ?_
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_pos (not_le.mp hv0)]
      exact hv
  · intro v hv
    dsimp only
    have hv0 : ¬ v ≤ 0 := not_le.mpr (lt_of_lt_of_le (by norm_num) hv)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hv0]
    refine f.zero_of_le_dist ?_
    rw [Real.dist_eq, sub_zero, abs_of_pos (not_le.mp hv0)]
    exact hv

/-- Empirical unbiased estimator $\widehat{\theta}_k$ of the $k$-th shifted Legendre coefficient
under homogeneous trial counts $t$ (Eq. `\eqref{eq:coefficient_estimator}`). -/
def legendreCoeffEstHomo {n : ℕ} (t k : ℕ) (X : Fin n → ℕ) : ℝ :=
  ((n : ℝ) * Real.sqrt (bernsteinDurrmeyerEigenval t k))⁻¹ *
    ∑ i : Fin n, hahnPolynomial k t (X i)

/-- Definitional unfolding of `legendreCoeffEstHomo`. -/
lemma legendreCoeffEstHomo_def {n : ℕ} (t k : ℕ) (X : Fin n → ℕ) :
    legendreCoeffEstHomo t k X =
      ((n : ℝ) * Real.sqrt (bernsteinDurrmeyerEigenval t k))⁻¹ *
        ∑ i : Fin n, hahnPolynomial k t (X i) := rfl

/-- Regularized Legendre–Hahn series estimator $\widehat{p}_m(q)$ under homogeneous trial counts $t$
(Definition 3, Eq. `\eqref{eq:legendre_hahn_estimator}`). -/
def legendreHahnEstimator {n : ℕ} (η : ℝ → ℝ) (t m : ℕ) (X : Fin n → ℕ) (q : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (2 * m + 1),
    η ((k : ℝ) / (m : ℝ)) * legendreCoeffEstHomo t k X *
      Polynomial.shiftedLegendreOrthonormal k q

/-- Definitional unfolding of `legendreHahnEstimator`. -/
lemma legendreHahnEstimator_def {n : ℕ} (η : ℝ → ℝ) (t m : ℕ) (X : Fin n → ℕ) (q : ℝ) :
    legendreHahnEstimator η t m X q =
      ∑ k ∈ Finset.range (2 * m + 1),
        η ((k : ℝ) / (m : ℝ)) * legendreCoeffEstHomo t k X *
          Polynomial.shiftedLegendreOrthonormal k q := rfl

/-- Measurability of `legendreHahnEstimator η t m · q` on `Fin n → ℕ`. -/
@[fun_prop]
theorem measurable_legendreHahnEstimator {n : ℕ} (η : ℝ → ℝ) (t m : ℕ) (q : ℝ) :
    Measurable (fun X : Fin n → ℕ ↦ legendreHahnEstimator η t m X q) :=
  measurable_of_countable _

/-- Smoothed Legendre series approximation operator
$V_m f(q) = \sum_{k=0}^{2m} \eta(k/m) \langle f, \varphi_k \rangle_{L^2([0, 1])} \varphi_k(q)$. -/
def filteredLegendreOp (η : ℝ → ℝ) (m : ℕ) (f : ℝ → ℝ) (q : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (2 * m + 1),
    η ((k : ℝ) / (m : ℝ)) *
      (∫ v in (0 : ℝ)..1, f v * Polynomial.shiftedLegendreOrthonormal k v) *
      Polynomial.shiftedLegendreOrthonormal k q

/-- Definitional unfolding of `filteredLegendreOp`. -/
lemma filteredLegendreOp_def (η : ℝ → ℝ) (m : ℕ) (f : ℝ → ℝ) (q : ℝ) :
    filteredLegendreOp η m f q =
      ∑ k ∈ Finset.range (2 * m + 1),
        η ((k : ℝ) / (m : ℝ)) *
          (∫ v in (0 : ℝ)..1, f v * Polynomial.shiftedLegendreOrthonormal k v) *
          Polynomial.shiftedLegendreOrthonormal k q := rfl

private lemma integrable_sample {n t : ℕ} {s L pMax : ℝ} {p : ℝ → ℝ}
    (hp : p ∈ holderDensityClass s L pMax) (g : (Fin n → ℕ) → ℝ) :
    Integrable g (binomialSampleMeasure (fun _ : Fin n ↦ t) p) :=
  integrable_of_binomialSampleMeasure (fun _ : Fin n ↦ t) hp (measurable_of_countable g)

private lemma integral_pi_eval {n : ℕ} (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (i : Fin n) (g : ℕ → ℝ) :
    ∫ X : Fin n → ℕ, g (X i) ∂Measure.pi (fun _ : Fin n ↦ μ) = ∫ x, g x ∂μ := by
  have hmp := measurePreserving_eval (fun _ : Fin n ↦ μ) i
  rw [← integral_map_of_stronglyMeasurable hmp.measurable
    (measurable_of_countable g).stronglyMeasurable, hmp.map_eq]

private lemma integral_legendreCoeffEstHomo {n t k : ℕ} (hn : 1 ≤ n) (hk : k ≤ t)
    {s L pMax : ℝ} {p : ℝ → ℝ} (hp : p ∈ holderDensityClass s L pMax) :
    ∫ X : Fin n → ℕ, legendreCoeffEstHomo t k X ∂binomialSampleMeasure (fun _ ↦ t) p =
      ∫ q in (0 : ℝ)..1, p q * Polynomial.shiftedLegendreOrthonormal k q := by
  have := isProbabilityMeasure_binomialMixtureMeasure t hp
  have := isProbabilityMeasure_binomialSampleMeasure (fun _ : Fin n ↦ t) hp
  have hcoord (i : Fin n) :
      ∫ X : Fin n → ℕ, hahnPolynomial k t (X i)
        ∂binomialSampleMeasure (fun _ ↦ t) p =
        ∫ x, hahnPolynomial k t x ∂binomialMixtureMeasure t p := by
    rw [binomialSampleMeasure_def]
    exact integral_pi_eval (binomialMixtureMeasure t p) i (hahnPolynomial k t)
  simp_rw [legendreCoeffEstHomo_def]
  rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ integrable_sample hp _]
  simp_rw [hcoord, singular_system_expectation t k hk hp]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hl0 : Real.sqrt (bernsteinDurrmeyerEigenval t k) ≠ 0 :=
    (Real.sqrt_pos.mpr (bernsteinDurrmeyerEigenval_pos hk)).ne'
  field_simp [hn0, hl0]

/-- Unbiasedness of the Legendre–Hahn estimator with respect to the smoothed target $V_m p$:
$\mathbb{E}_p[\widehat{p}_m(q)] = (V_m p)(q)$ for $1 \le n$, $2m \le t$. -/
theorem integral_legendreHahnEstimator {n t m : ℕ} (η : ℝ → ℝ) (hn : 1 ≤ n)
    (hm : 2 * m ≤ t) {s L pMax : ℝ} {p : ℝ → ℝ}
    (hp : p ∈ holderDensityClass s L pMax) (q : ℝ) :
    ∫ X : Fin n → ℕ, legendreHahnEstimator η t m X q ∂binomialSampleMeasure (fun _ ↦ t) p =
      filteredLegendreOp η m p q := by
  simp_rw [legendreHahnEstimator_def]
  rw [filteredLegendreOp_def, integral_finsetSum _ fun k _ ↦ integrable_sample hp _]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkt : k ≤ t := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)).trans hm
  have hpull :
      (fun X : Fin n → ℕ ↦
        η ((k : ℝ) / (m : ℝ)) * legendreCoeffEstHomo t k X *
          Polynomial.shiftedLegendreOrthonormal k q) =
      fun X : Fin n → ℕ ↦
        (η ((k : ℝ) / (m : ℝ)) * Polynomial.shiftedLegendreOrthonormal k q) *
          legendreCoeffEstHomo t k X := by
    ext X; ring
  rw [hpull, integral_const_mul, integral_legendreCoeffEstHomo hn hkt hp]
  ring

/-- Polynomial reproduction property of `filteredLegendreOp`: for `IsSmoothCutoff η`, `1 ≤ m`,
and any real polynomial `P` of degree `≤ m`,
`filteredLegendreOp η m (fun v ↦ P.eval v) q = P.eval q`. -/
theorem filteredLegendreOp_reproduces_poly {η : ℝ → ℝ} (hη : IsSmoothCutoff η)
    {m : ℕ} (hm : 1 ≤ m) {P : ℝ[X]} (hP : P.natDegree ≤ m) (q : ℝ) :
    filteredLegendreOp η m (fun v ↦ P.eval v) q = P.eval q := by
  have hP_deg : P.degree < ((m + 1 : ℕ) : WithBot ℕ) := by
    by_cases hP0 : P = 0
    · simp [hP0]
    · rw [Polynomial.degree_eq_natDegree hP0, Nat.cast_lt]; omega
  have hproj := Polynomial.legendreProj_eval_eq_of_degree_lt hP_deg q
  rw [Polynomial.legendreProj_apply] at hproj
  have hsplit : Finset.range (2 * m + 1) =
      Finset.range (m + 1) ∪ Finset.Ico (m + 1) (2 * m + 1) := by
    ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range (m + 1)) (Finset.Ico (m + 1) (2 * m + 1)) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_range, Finset.mem_Ico] at hk1 hk2
    omega
  rw [filteredLegendreOp_def, hsplit, Finset.sum_union hdisj]
  have hlow :
      ∑ k ∈ Finset.range (m + 1),
        η ((k : ℝ) / (m : ℝ)) *
          (∫ v in (0 : ℝ)..1, P.eval v * Polynomial.shiftedLegendreOrthonormal k v) *
          Polynomial.shiftedLegendreOrthonormal k q = P.eval q := by
    rw [← hproj]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkm : (k : ℝ) / (m : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [hη.2.2.1 _ hkm, one_mul, Polynomial.legendreCoeff_def]
  have hhigh :
      ∑ k ∈ Finset.Ico (m + 1) (2 * m + 1),
        η ((k : ℝ) / (m : ℝ)) *
          (∫ v in (0 : ℝ)..1, P.eval v * Polynomial.shiftedLegendreOrthonormal k v) *
          Polynomial.shiftedLegendreOrthonormal k q = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hmk : m + 1 ≤ k := (Finset.mem_Ico.mp hk).1
    obtain ⟨c, hc⟩ := Polynomial.exists_eq_sum_shiftedLegendreOrthonormal
      (hP_deg.trans_le (WithBot.coe_le_coe.mpr hmk))
    have horth : ∫ v in (0 : ℝ)..1, P.eval v * Polynomial.shiftedLegendreOrthonormal k v = 0 := by
      have hfun : (fun v ↦ P.eval v * Polynomial.shiftedLegendreOrthonormal k v) =
          fun v ↦ ∑ j ∈ Finset.range k,
            c j * (Polynomial.shiftedLegendreOrthonormal j v *
              Polynomial.shiftedLegendreOrthonormal k v) := by
        ext v; rw [hc v, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      have hint_j : ∀ j ∈ Finset.range k,
          IntervalIntegrable (fun v ↦ c j * (Polynomial.shiftedLegendreOrthonormal j v *
            Polynomial.shiftedLegendreOrthonormal k v)) volume 0 1 := fun j _ ↦
        (continuous_const.mul ((Polynomial.continuous_shiftedLegendreOrthonormal j).mul
          (Polynomial.continuous_shiftedLegendreOrthonormal k))).intervalIntegrable 0 1
      rw [hfun, intervalIntegral.integral_finsetSum hint_j]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [intervalIntegral.integral_const_mul, Polynomial.integral_shiftedLegendreOrthonormal_mul,
        ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_range.mp hj).ne, mul_zero]
    rw [horth, mul_zero, zero_mul]
  rw [hlow, hhigh, add_zero]

end EstimatorDefinition

/-! ### Section 3: Uniform Supremum Bound on $V_m$ (Lemma 7) -/

section FilteredLegendreBound

private def fwdDiff1 (g : ℕ → ℝ) (j : ℕ) : ℝ := g j - g (j + 1)
private def fwdDiff2 (g : ℕ → ℝ) (j : ℕ) : ℝ := fwdDiff1 (fwdDiff1 g) j
private def fwdDiff3 (g : ℕ → ℝ) (j : ℕ) : ℝ := fwdDiff1 (fwdDiff2 g) j

private lemma fwdDiff3_eq (g : ℕ → ℝ) (j : ℕ) :
    fwdDiff3 g j = g j - 3 * g (j + 1) + 3 * g (j + 2) - g (j + 3) := by
  simp only [fwdDiff3, fwdDiff2, fwdDiff1]
  ring

private lemma sum_Ico_sub (f : ℕ → ℝ) {k N : ℕ} (hkN : k ≤ N) :
    ∑ j ∈ Finset.Ico k N, (f j - f (j + 1)) = f k - f N := by
  induction N, hkN using Nat.le_induction with
  | base => simp
  | succ m hkm ih =>
    rw [Finset.sum_Ico_succ_top hkm, ih]
    ring

private lemma sum_Ico_fwdDiff1 {g : ℕ → ℝ} {k N : ℕ} (hkN : k ≤ N) (hgN : g N = 0) :
    ∑ j ∈ Finset.Ico k N, fwdDiff1 g j = g k := by
  change ∑ j ∈ Finset.Ico k N, (g j - g (j + 1)) = g k
  rw [sum_Ico_sub g hkN, hgN, sub_zero]

private lemma sum_Ico_fwdDiff2 {g : ℕ → ℝ} {k N : ℕ} (hkN : k ≤ N)
    (hgN : g N = 0) (hgN1 : g (N + 1) = 0) :
    ∑ j ∈ Finset.Ico k N, ((j - k + 1 : ℕ) : ℝ) * fwdDiff2 g j = g k := by
  have h1N : fwdDiff1 g N = 0 := by simp [fwdDiff1, hgN, hgN1]
  have hterm : ∀ j ∈ Finset.Ico k N,
      ((j - k + 1 : ℕ) : ℝ) * fwdDiff2 g j =
        (((j - k + 1 : ℕ) : ℝ) * fwdDiff1 g j -
          ((j + 1 - k + 1 : ℕ) : ℝ) * fwdDiff1 g (j + 1)) +
        fwdDiff1 g (j + 1) := by
    intro j hj
    have hkj : k ≤ j := (Finset.mem_Ico.mp hj).1
    have hcast : ((j + 1 - k + 1 : ℕ) : ℝ) = ((j - k + 1 : ℕ) : ℝ) + 1 := by
      have : j + 1 - k + 1 = (j - k + 1) + 1 := by omega
      rw [this, Nat.cast_add, Nat.cast_one]
    simp only [fwdDiff2, fwdDiff1]
    rw [hcast]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib,
    sum_Ico_sub (fun j ↦ ((j - k + 1 : ℕ) : ℝ) * fwdDiff1 g j) hkN, h1N, mul_zero, sub_zero]
  have hshift : ∑ j ∈ Finset.Ico k N, fwdDiff1 g (j + 1) =
      ∑ j ∈ Finset.Ico (k + 1) (N + 1), fwdDiff1 g j := by
    have h1 := Finset.sum_Ico_add (f := fwdDiff1 g) k N 1
    refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans h1
    rw [add_comm 1 j]
  rw [hshift, sum_Ico_fwdDiff1 (Nat.add_le_add_right hkN 1) hgN1, fwdDiff1]
  simp only [Nat.sub_self, zero_add, Nat.cast_one, one_mul]
  ring

private lemma sum_Ico_fwdDiff3 {g : ℕ → ℝ} {k N : ℕ} (hkN : k ≤ N)
    (hgN : g N = 0) (hgN1 : g (N + 1) = 0) (hgN2 : g (N + 2) = 0) :
    ∑ j ∈ Finset.Ico k N, (((j - k + 2).choose 2 : ℕ) : ℝ) * fwdDiff3 g j = g k := by
  have h2N : fwdDiff2 g N = 0 := by simp [fwdDiff2, fwdDiff1, hgN, hgN1, hgN2]
  have hterm : ∀ j ∈ Finset.Ico k N,
      (((j - k + 2).choose 2 : ℕ) : ℝ) * fwdDiff3 g j =
        ((((j - k + 2).choose 2 : ℕ) : ℝ) * fwdDiff2 g j -
          (((j + 1 - k + 2).choose 2 : ℕ) : ℝ) * fwdDiff2 g (j + 1)) +
        ((j + 1 - k + 1 : ℕ) : ℝ) * fwdDiff2 g (j + 1) := by
    intro j hj
    have hkj : k ≤ j := (Finset.mem_Ico.mp hj).1
    have hpas : ((j + 1 - k + 2).choose 2 : ℝ) =
        ((j - k + 2).choose 2 : ℝ) + ((j + 1 - k + 1 : ℕ) : ℝ) := by
      have hnat : (j + 1 - k + 2).choose 2 = (j - k + 2).choose 2 + (j + 1 - k + 1) := by
        have heq1 : j + 1 - k + 2 = (j - k + 2) + 1 := by omega
        have heq2 : j + 1 - k + 1 = j - k + 2 := by omega
        rw [heq1, heq2, Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
      exact_mod_cast hnat
    simp only [fwdDiff3, fwdDiff1]
    rw [hpas]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib,
    sum_Ico_sub (fun j ↦ (((j - k + 2).choose 2 : ℕ) : ℝ) * fwdDiff2 g j) hkN,
    h2N, mul_zero, sub_zero]
  have hshift :
      ∑ j ∈ Finset.Ico k N, ((j + 1 - k + 1 : ℕ) : ℝ) * fwdDiff2 g (j + 1) =
        ∑ j ∈ Finset.Ico (k + 1) (N + 1),
          (((j - (k + 1) + 1 : ℕ) : ℝ) * fwdDiff2 g j + fwdDiff2 g j) := by
    have h1 := Finset.sum_Ico_add
      (f := fun j ↦ ((j - (k + 1) + 1 : ℕ) : ℝ) * fwdDiff2 g j + fwdDiff2 g j) k N 1
    refine (Finset.sum_congr rfl fun j hj ↦ ?_).trans h1
    have hkj : k ≤ j := (Finset.mem_Ico.mp hj).1
    have heq : ((1 + j - (k + 1) + 1 : ℕ) : ℝ) = ((j + 1 - k + 1 : ℕ) : ℝ) - 1 := by
      have : 1 + j - (k + 1) + 1 + 1 = j + 1 - k + 1 := by omega
      rw [← this]; push_cast; ring
    rw [heq, add_comm 1 j]
    ring
  have h1N1 : fwdDiff1 g (N + 1) = 0 := by simp [fwdDiff1, hgN1, hgN2]
  rw [hshift, Finset.sum_add_distrib,
    sum_Ico_fwdDiff2 (Nat.add_le_add_right hkN 1) hgN1 hgN2]
  change _ + (g (k + 1) + ∑ j ∈ Finset.Ico (k + 1) (N + 1), fwdDiff1 (fwdDiff1 g) j) = _
  rw [sum_Ico_fwdDiff1 (Nat.add_le_add_right hkN 1) h1N1]
  simp only [Nat.sub_self, zero_add, Nat.choose_self, Nat.cast_one, one_mul,
    fwdDiff2, fwdDiff1]
  ring

private lemma filteredLegendreOp_eq_sum_kernel (η : ℝ → ℝ) (m : ℕ) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 1) (q : ℝ)
    (hgN : η (((2 * m + 1 : ℕ) : ℝ) / (m : ℝ)) = 0)
    (hgN1 : η (((2 * m + 2 : ℕ) : ℝ) / (m : ℝ)) = 0)
    (hgN2 : η (((2 * m + 3 : ℕ) : ℝ) / (m : ℝ)) = 0) :
    filteredLegendreOp η m f q =
      ∑ j ∈ Finset.range (2 * m + 1),
        fwdDiff3 (fun r : ℕ ↦ η ((r : ℝ) / (m : ℝ))) j *
          ∫ v in (0 : ℝ)..1, Polynomial.filteredLegendreKernel j q v * f v := by
  let g : ℕ → ℝ := fun r ↦ η ((r : ℝ) / (m : ℝ))
  let N : ℕ := 2 * m + 1
  have hinner (k : ℕ) (hk : k ∈ Finset.range N) :
      g k * (∫ v in (0 : ℝ)..1, f v * Polynomial.shiftedLegendreOrthonormal k v) *
        Polynomial.shiftedLegendreOrthonormal k q =
      ∑ j ∈ Finset.range N,
        if k ≤ j then
          fwdDiff3 g j * (((j - k + 2).choose 2 : ℕ) : ℝ) *
            Polynomial.shiftedLegendreOrthonormal k q *
            (∫ v in (0 : ℝ)..1, f v * Polynomial.shiftedLegendreOrthonormal k v)
        else 0 := by
    have hkN : k ≤ N := (Finset.mem_range.mp hk).le
    have hgk : g k = ∑ j ∈ Finset.Ico k N, (((j - k + 2).choose 2 : ℕ) : ℝ) * fwdDiff3 g j :=
      (sum_Ico_fwdDiff3 hkN hgN hgN1 hgN2).symm
    rw [hgk, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_filter]
    refine Finset.sum_bij (fun j _ ↦ j)
      (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2,
        (Finset.mem_Ico.mp hj).1⟩)
      (fun _ _ _ _ h ↦ h)
      (fun j hj ↦ ⟨j, Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hj).2,
        Finset.mem_range.mp (Finset.mem_filter.mp hj).1⟩, rfl⟩)
      (fun j _ ↦ by ring)
  rw [filteredLegendreOp_def]
  change ∑ k ∈ Finset.range N, _ = _
  rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjN : j < N := Finset.mem_range.mp hj
  have hsplit :
      (∑ k ∈ Finset.range N,
        if k ≤ j then
          fwdDiff3 g j * (((j - k + 2).choose 2 : ℕ) : ℝ) *
            Polynomial.shiftedLegendreOrthonormal k q *
            (∫ v in (0 : ℝ)..1, f v * Polynomial.shiftedLegendreOrthonormal k v)
        else 0) =
      ∑ k ∈ Finset.range (j + 1),
        fwdDiff3 g j * (((j - k + 2).choose 2 : ℕ) : ℝ) *
          Polynomial.shiftedLegendreOrthonormal k q *
          (∫ v in (0 : ℝ)..1, f v * Polynomial.shiftedLegendreOrthonormal k v) := by
    rw [← Finset.sum_filter]
    congr 1
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hsplit]
  have hint_term : ∀ k ∈ Finset.range (j + 1),
      IntervalIntegrable (fun v ↦
        (((j - k + 2).choose 2 : ℕ) : ℝ) * Polynomial.shiftedLegendreOrthonormal k q *
          Polynomial.shiftedLegendreOrthonormal k v * f v) volume 0 1 := fun k _ ↦
    hf.continuousOn_mul (by fun_prop : Continuous fun v ↦ _).continuousOn
  have hpull_sum :
      ∑ k ∈ Finset.range (j + 1),
        fwdDiff3 g j * (((j - k + 2).choose 2 : ℕ) : ℝ) *
          Polynomial.shiftedLegendreOrthonormal k q *
          (∫ v in (0 : ℝ)..1, f v * Polynomial.shiftedLegendreOrthonormal k v) =
      fwdDiff3 g j * ∑ k ∈ Finset.range (j + 1),
        ∫ v in (0 : ℝ)..1,
          (((j - k + 2).choose 2 : ℕ) : ℝ) * Polynomial.shiftedLegendreOrthonormal k q *
            Polynomial.shiftedLegendreOrthonormal k v * f v := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have heq_int :
        ∫ v in (0 : ℝ)..1, f v * Polynomial.shiftedLegendreOrthonormal k v =
        ∫ v in (0 : ℝ)..1, Polynomial.shiftedLegendreOrthonormal k v * f v :=
      intervalIntegral.integral_congr fun v _ ↦ mul_comm _ _
    rw [heq_int,
      show fwdDiff3 g j * (((j - k + 2).choose 2 : ℕ) : ℝ) *
          Polynomial.shiftedLegendreOrthonormal k q *
          ∫ v in (0 : ℝ)..1, Polynomial.shiftedLegendreOrthonormal k v * f v =
        fwdDiff3 g j * ((((j - k + 2).choose 2 : ℕ) : ℝ) *
          Polynomial.shiftedLegendreOrthonormal k q *
          ∫ v in (0 : ℝ)..1, Polynomial.shiftedLegendreOrthonormal k v * f v) by ring,
      ← intervalIntegral.integral_const_mul]
    congr 2
    ext v
    ring
  rw [hpull_sum, ← intervalIntegral.integral_finsetSum hint_term]
  congr 1
  refine intervalIntegral.integral_congr fun v _ ↦ ?_
  rw [Polynomial.filteredLegendreKernel_def, Finset.sum_mul]

private lemma abs_sub_le_mul_of_deriv_le {ψ : ℝ → ℝ} (hψ : Differentiable ℝ ψ)
    {a b M : ℝ} (hab : a ≤ b) (hbd : ∀ t ∈ Set.Icc a b, |deriv ψ t| ≤ M) :
    |ψ b - ψ a| ≤ M * (b - a) := by
  have h1 := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ ↦ (hψ t).hasDerivAt.hasDerivWithinAt)
    (fun t ht ↦ by simpa only [Real.norm_eq_abs] using hbd t ht)
    ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩
  simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] using h1

private lemma abs_fwdDiff3_le_of_contDiff {η : ℝ → ℝ} (hη : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) η) :
    ∃ M ≥ 0, ∀ m : ℕ, 1 ≤ m → ∀ j ≤ 2 * m,
      |fwdDiff3 (fun r : ℕ ↦ η ((r : ℝ) / (m : ℝ))) j| ≤ M * ((m : ℝ)⁻¹) ^ 3 := by
  have hc3 : Continuous (iteratedDeriv 3 η) :=
    hη.continuous_iteratedDeriv 3 (WithTop.coe_le_coe.mpr le_top)
  let S : Set ℝ := (fun t ↦ |iteratedDeriv 3 η t|) '' Set.Icc 0 5
  have hS_bdd : BddAbove S := (isCompact_Icc.image_of_continuousOn hc3.abs.continuousOn).bddAbove
  let M : ℝ := sSup S
  have hM_nn : 0 ≤ M := (abs_nonneg (iteratedDeriv 3 η 0)).trans
    (le_csSup hS_bdd ⟨0, ⟨le_rfl, by norm_num⟩, rfl⟩)
  refine ⟨M, hM_nn, fun m hm j hj ↦ ?_⟩
  let h : ℝ := (m : ℝ)⁻¹
  have hh_pos : 0 < h := inv_pos.mpr (by positivity)
  have hh_le_one : h ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hm)
  have hdiff (k : ℕ) : Differentiable ℝ (iteratedDeriv k η) :=
    hη.differentiable_iteratedDeriv k (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top k))
  let ϕ₁ : ℝ → ℝ := fun x ↦ η x - η (x + h)
  let ϕ₂ : ℝ → ℝ := fun x ↦ ϕ₁ x - ϕ₁ (x + h)
  let ϕ₃ : ℝ → ℝ := fun x ↦ ϕ₂ x - ϕ₂ (x + h)
  have hϕ₁_d : deriv ϕ₁ = fun x ↦ deriv η x - deriv η (x + h) := by
    ext x
    have hd := ((hdiff 0 x).hasDerivAt).fun_sub
      (((hdiff 0 (x + h)).hasDerivAt).comp x ((hasDerivAt_id x).add_const h))
    simpa [ϕ₁, iteratedDeriv_zero] using hd.deriv
  have hϕ₁_dd : deriv (deriv ϕ₁) = fun x ↦ iteratedDeriv 2 η x - iteratedDeriv 2 η (x + h) := by
    ext x
    rw [hϕ₁_d, iteratedDeriv_succ, iteratedDeriv_one]
    have hd := ((hdiff 1 x).hasDerivAt).fun_sub
      (((hdiff 1 (x + h)).hasDerivAt).comp x ((hasDerivAt_id x).add_const h))
    simpa only [iteratedDeriv_one, Function.comp_def, id_eq, add_zero, mul_one] using hd.deriv
  have hϕ₁_diff : Differentiable ℝ ϕ₁ := fun x ↦
    (hdiff 0 x).fun_sub ((hdiff 0 (x + h)).comp x (differentiableAt_id.add_const h))
  have hϕ₁'_diff : Differentiable ℝ (deriv ϕ₁) := by
    rw [hϕ₁_d]
    intro x
    simpa only [iteratedDeriv_one, Function.comp_def, id_eq] using
      (hdiff 1 x).fun_sub ((hdiff 1 (x + h)).comp x (differentiableAt_id.add_const h))
  have hϕ₂_diff : Differentiable ℝ ϕ₂ := fun x ↦
    (hϕ₁_diff x).fun_sub ((hϕ₁_diff (x + h)).comp x (differentiableAt_id.add_const h))
  have hϕ₂_d : deriv ϕ₂ = fun x ↦ deriv ϕ₁ x - deriv ϕ₁ (x + h) := by
    ext x
    have hd := ((hϕ₁_diff x).hasDerivAt).fun_sub
      (((hϕ₁_diff (x + h)).hasDerivAt).comp x ((hasDerivAt_id x).add_const h))
    simpa [ϕ₂] using hd.deriv
  have hbd1 : ∀ y ∈ Set.Icc (0 : ℝ) 4, |deriv (deriv ϕ₁) y| ≤ M * h := by
    intro y hy
    rw [hϕ₁_dd, abs_sub_comm]
    have hstep := abs_sub_le_mul_of_deriv_le (hdiff 2)
      (by linarith : y ≤ y + h) fun t ht ↦ by
        rw [← iteratedDeriv_succ]
        exact le_csSup hS_bdd ⟨t, ⟨hy.1.trans ht.1, by linarith [hy.2, ht.2, hh_le_one]⟩, rfl⟩
    simpa [add_sub_cancel_left] using hstep
  have hbd2 : ∀ z ∈ Set.Icc (0 : ℝ) 3, |deriv ϕ₂ z| ≤ M * h ^ 2 := by
    intro z hz
    rw [hϕ₂_d, abs_sub_comm]
    have hstep := abs_sub_le_mul_of_deriv_le hϕ₁'_diff
      (by linarith : z ≤ z + h) fun t ht ↦
        hbd1 t ⟨hz.1.trans ht.1, by linarith [hz.2, ht.2, hh_le_one]⟩
    simpa [add_sub_cancel_left, sq, mul_assoc] using hstep
  have hbd3 : ∀ x ∈ Set.Icc (0 : ℝ) 2, |ϕ₃ x| ≤ M * h ^ 3 := by
    intro x hx
    dsimp only [ϕ₃]
    rw [abs_sub_comm]
    have hstep := abs_sub_le_mul_of_deriv_le hϕ₂_diff
      (by linarith : x ≤ x + h) fun t ht ↦
        hbd2 t ⟨hx.1.trans ht.1, by linarith [hx.2, ht.2, hh_le_one]⟩
    simpa [add_sub_cancel_left, pow_succ, mul_assoc] using hstep
  have hxm : (j : ℝ) / (m : ℝ) ∈ Set.Icc (0 : ℝ) 2 := by
    refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ (by positivity)]
    exact_mod_cast hj
  have heq_fd : fwdDiff3 (fun r : ℕ ↦ η ((r : ℝ) / (m : ℝ))) j = ϕ₃ ((j : ℝ) / (m : ℝ)) := by
    rw [fwdDiff3_eq]
    dsimp only [ϕ₃, ϕ₂, ϕ₁, h]
    have ha1 : (((j + 1 : ℕ) : ℝ) / (m : ℝ)) = (j : ℝ) / (m : ℝ) + (m : ℝ)⁻¹ := by
      push_cast; ring
    have ha2 : (((j + 2 : ℕ) : ℝ) / (m : ℝ)) = (j : ℝ) / (m : ℝ) + (m : ℝ)⁻¹ + (m : ℝ)⁻¹ := by
      push_cast; ring
    have ha3 : (((j + 3 : ℕ) : ℝ) / (m : ℝ)) =
        (j : ℝ) / (m : ℝ) + (m : ℝ)⁻¹ + (m : ℝ)⁻¹ + (m : ℝ)⁻¹ := by
      push_cast; ring
    rw [ha1, ha2, ha3]
    ring
  rw [heq_fd]
  exact hbd3 _ hxm

private lemma sum_range_choose_two (N : ℕ) :
    ∑ j ∈ Finset.range N, (j + 2).choose 2 = (N + 2).choose 3 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, show N + 1 + 2 = (N + 2) + 1 by omega,
      Nat.choose_succ_succ (N + 2) 2]
    ring

private lemma choose_two_m_add_three_le {m : ℕ} (hm : 1 ≤ m) :
    (((2 * m + 3).choose 3 : ℕ) : ℝ) ≤ 10 * (m : ℝ) ^ 3 := by
  have hnat : (2 * m + 3).choose 3 * 6 = (2 * m + 3) * (2 * m + 2) * (2 * m + 1) := by
    have h3 : (2 * m + 3).choose 3 * 3 ! * (2 * m).factorial = (2 * m + 3)! := by
      simpa [Nat.add_sub_cancel_left] using Nat.choose_mul_factorial_mul_factorial
        (by omega : 3 ≤ 2 * m + 3)
    have hfac : (2 * m + 3)! = (2 * m + 3) * (2 * m + 2) * (2 * m + 1) * (2 * m).factorial := by
      simp [Nat.factorial_succ, mul_assoc]
    have hpos : 0 < (2 * m).factorial := Nat.factorial_pos _
    simp only [Nat.factorial_succ, Nat.factorial_zero] at h3
    nlinarith
  have hcast : (((2 * m + 3).choose 3 : ℕ) : ℝ) * 6 =
      (2 * (m : ℝ) + 3) * (2 * (m : ℝ) + 2) * (2 * (m : ℝ) + 1) := by
    exact_mod_cast hnat
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  nlinarith [sq_nonneg (m : ℝ)]

/-- **Lemma 7**: the smoothed Legendre series operators $V_m$
are uniformly bounded on $L^\infty([0, 1])$ over all $m \ge 1$. -/
theorem filtered_legendre_supNorm_bound {η : ℝ → ℝ} (hη : IsSmoothCutoff η) :
    ∃ C > 0, ∀ m : ℕ, 1 ≤ m → ∀ f : ℝ → ℝ,
      AEStronglyMeasurable f (volume.restrict (Set.Icc 0 1)) →
      (∀ᵐ v ∂volume.restrict (Set.Icc 0 1), |f v| ≤ 1) →
      Real.supNormIcc (filteredLegendreOp η m f) ≤ C := by
  obtain ⟨M, hM_nn, hM⟩ := abs_fwdDiff3_le_of_contDiff hη.1
  refine ⟨10 * M + 1, by positivity, fun m hm f hf_meas hf_bd ↦ ?_⟩
  have hm_pos : (0 : ℝ) < m := by positivity
  have hf_intOn : IntegrableOn f (Set.Icc (0 : ℝ) 1) volume :=
    (continuous_const (y := (1 : ℝ))).integrableOn_Icc.mono' hf_meas
      (hf_bd.mono fun v hv ↦ by simpa [Real.norm_eq_abs] using hv)
  have hf_int : IntervalIntegrable f volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
      (hf_intOn.mono_set Set.Ioc_subset_Icc_self)
  have hg_zero (a : ℕ) (ha : 1 ≤ a) : η (((2 * m + a : ℕ) : ℝ) / (m : ℝ)) = 0 := by
    refine hη.2.2.2 _ ?_
    rw [ge_iff_le, le_div_iff₀ hm_pos]
    exact_mod_cast (by omega : 2 * m ≤ 2 * m + a)
  refine Real.supNormIcc_le (by positivity) fun q hq ↦ ?_
  rw [filteredLegendreOp_eq_sum_kernel η m hf_int q
    (hg_zero 1 le_rfl) (hg_zero 2 (by omega)) (hg_zero 3 (by omega))]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ j ∈ Finset.range (2 * m + 1),
        |fwdDiff3 (fun r : ℕ ↦ η ((r : ℝ) / (m : ℝ))) j *
          ∫ v in (0 : ℝ)..1, Polynomial.filteredLegendreKernel j q v * f v|
      ≤ ∑ j ∈ Finset.range (2 * m + 1),
          (M * ((m : ℝ)⁻¹) ^ 3) * (((j + 2).choose 2 : ℕ) : ℝ) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hjm : j ≤ 2 * m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [abs_mul]
        have hker_int :
            |∫ v in (0 : ℝ)..1, Polynomial.filteredLegendreKernel j q v * f v| ≤
              (((j + 2).choose 2 : ℕ) : ℝ) := by
          have hint_prod : IntervalIntegrable
              (fun v ↦ Polynomial.filteredLegendreKernel j q v * f v) volume 0 1 :=
            hf_int.continuousOn_mul
              (Polynomial.continuous_filteredLegendreKernel_right j q).continuousOn
          have hint_abs : IntegrableOn
              (fun v ↦ |Polynomial.filteredLegendreKernel j q v * f v|) (Set.Ioc 0 1) volume :=
            ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hint_prod).abs
          have hf_bd_Ioc : ∀ᵐ v ∂volume.restrict (Set.Ioc (0 : ℝ) 1), |f v| ≤ 1 :=
            ae_mono (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl) hf_bd
          calc |∫ v in (0 : ℝ)..1, Polynomial.filteredLegendreKernel j q v * f v|
              ≤ ∫ v in (0 : ℝ)..1, |Polynomial.filteredLegendreKernel j q v * f v| :=
                intervalIntegral.abs_integral_le_integral_abs zero_le_one
            _ ≤ ∫ v in (0 : ℝ)..1, Polynomial.filteredLegendreKernel j q v := by
                rw [intervalIntegral.integral_of_le zero_le_one,
                  intervalIntegral.integral_of_le zero_le_one]
                refine integral_mono_ae hint_abs
                  ((Polynomial.continuous_filteredLegendreKernel_right j q).integrableOn_Ioc) ?_
                filter_upwards [ae_restrict_mem measurableSet_Ioc, hf_bd_Ioc] with v hv hv_bd
                have hK_nn := Polynomial.filteredLegendreKernel_nonneg j hq
                  (Set.Ioc_subset_Icc_self hv)
                rw [abs_mul, abs_of_nonneg hK_nn]
                exact mul_le_of_le_one_right hK_nn hv_bd
            _ = (((j + 2).choose 2 : ℕ) : ℝ) :=
                Polynomial.integral_filteredLegendreKernel j q
        exact mul_le_mul (hM m hm j hjm) hker_int (abs_nonneg _)
          (mul_nonneg hM_nn (by positivity))
    _ = M * ((m : ℝ)⁻¹) ^ 3 * (((2 * m + 3).choose 3 : ℕ) : ℝ) := by
        rw [← Finset.mul_sum]
        congr 1
        exact_mod_cast sum_range_choose_two (2 * m + 1)
    _ ≤ M * ((m : ℝ)⁻¹) ^ 3 * (10 * (m : ℝ) ^ 3) :=
        mul_le_mul_of_nonneg_left (choose_two_m_add_three_le hm)
          (mul_nonneg hM_nn (by positivity))
    _ = 10 * M := by
        have hm0 : (m : ℝ) ≠ 0 := hm_pos.ne'
        field_simp [hm0]
    _ ≤ 10 * M + 1 := by linarith

end FilteredLegendreBound

/-! ### Section 4: Homogeneous Pointwise Risk Upper Bound (Theorem 4) -/

section HomogeneousUpperBound

private lemma filteredLegendreOp_sub (η : ℝ → ℝ) (m : ℕ) {f g : ℝ → ℝ}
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

private lemma filteredLegendreOp_smul (η : ℝ → ℝ) (m : ℕ) (c : ℝ) (f : ℝ → ℝ) (q : ℝ) :
    filteredLegendreOp η m (c • f) q = c * filteredLegendreOp η m f q := by
  simp only [filteredLegendreOp_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsmul : (fun v ↦ (c • f) v * Polynomial.shiftedLegendreOrthonormal k v) =
      fun v ↦ c * (f v * Polynomial.shiftedLegendreOrthonormal k v) := by
    ext v; simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [hsmul, intervalIntegral.integral_const_mul]
  ring

private lemma filteredLegendreOp_supNorm_le_mul {η : ℝ → ℝ} {C : ℝ}
    (hbd : ∀ m : ℕ, 1 ≤ m → ∀ f : ℝ → ℝ,
      AEStronglyMeasurable f (volume.restrict (Set.Icc 0 1)) →
      (∀ᵐ v ∂volume.restrict (Set.Icc 0 1), |f v| ≤ 1) →
      Real.supNormIcc (filteredLegendreOp η m f) ≤ C)
    {m : ℕ} (hm : 1 ≤ m) {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1)) :
    Real.supNormIcc (filteredLegendreOp η m f) ≤ C * Real.supNormIcc f := by
  set M : ℝ := Real.supNormIcc f
  have hM_nn : 0 ≤ M := Real.supNormIcc_nonneg f
  rcases eq_or_lt_of_le hM_nn with hM0 | hM_pos
  · have hf0 : ∀ v ∈ Set.Icc (0 : ℝ) 1, f v = 0 := fun v hv ↦
      abs_nonpos_iff.mp ((Real.abs_le_supNormIcc hf hv).trans hM0.symm.le)
    have hV0 : ∀ q : ℝ, filteredLegendreOp η m f q = 0 := fun q ↦ by
      rw [filteredLegendreOp_def]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hint0 : ∫ v in (0 : ℝ)..1, f v * Polynomial.shiftedLegendreOrthonormal k v = 0 := by
        rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
        refine setIntegral_eq_zero_of_forall_eq_zero fun v hv ↦ ?_
        rw [hf0 v (Ioo_subset_Icc_self hv), zero_mul]
      rw [hint0, mul_zero, zero_mul]
    rw [Real.supNormIcc_congr (fun q _ ↦ hV0 q), Real.supNormIcc_const, abs_zero, ← hM0, mul_zero]
  · have hscale_cont : ContinuousOn (M⁻¹ • f) (Set.Icc 0 1) := continuousOn_const.mul hf
    have hscale_meas : AEStronglyMeasurable (M⁻¹ • f) (volume.restrict (Set.Icc 0 1)) :=
      hscale_cont.aestronglyMeasurable measurableSet_Icc
    have hscale_bd : ∀ᵐ v ∂volume.restrict (Set.Icc 0 1), |(M⁻¹ • f) v| ≤ 1 := by
      refine (ae_restrict_mem measurableSet_Icc).mono fun v hv ↦ ?_
      rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hM_pos)]
      exact (mul_le_mul_of_nonneg_left (Real.abs_le_supNormIcc hf hv)
        (inv_pos.mpr hM_pos).le).trans_eq (inv_mul_cancel₀ hM_pos.ne')
    have h1 := hbd m hm (M⁻¹ • f) hscale_meas hscale_bd
    have hV_scale : filteredLegendreOp η m (M⁻¹ • f) = M⁻¹ • filteredLegendreOp η m f := by
      ext q; rw [Pi.smul_apply, smul_eq_mul, filteredLegendreOp_smul]
    rw [hV_scale, Real.supNormIcc_smul, abs_of_pos (inv_pos.mpr hM_pos),
      inv_mul_le_iff₀ hM_pos] at h1
    linarith [mul_comm M C]

private lemma bias_bound_legendreHahn {η : ℝ → ℝ} (hη : IsSmoothCutoff η)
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
    rw [filteredLegendreOp_sub η m (hp_cd.continuousOn.intervalIntegrable_of_Icc zero_le_one)
      (P.continuous.intervalIntegrable 0 1) u, filteredLegendreOp_reproduces_poly hη hm hP_deg u]
    ring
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
        add_le_add
          ((Real.abs_le_supNormIcc hV_cont hu).trans
            (filteredLegendreOp_supNorm_le_mul hOp hm hdiff_cont))
          (Real.abs_le_supNormIcc hdiff_cont hu)
    _ = (C_op + 1) * Real.supNormIcc (fun x ↦ p x - P.eval x) := by ring
    _ ≤ (C_op + 1) * (C_jac * max L 1 * (m : ℝ) ^ (-s)) :=
        mul_le_mul_of_nonneg_left hdiff_sup (by positivity)
    _ = (C_op + 1) * C_jac * max L 1 * (m : ℝ) ^ (-s) := by ring

private lemma integrable_of_binomialMixtureMeasure (t : ℕ) {s L pMax : ℝ} {p : ℝ → ℝ}
    (hp : p ∈ holderDensityClass s L pMax) (g : ℕ → ℝ) :
    Integrable g (binomialMixtureMeasure t p) := by
  have := isProbabilityMeasure_binomialMixtureMeasure t hp
  rw [binomialMixtureMeasure_eq_sum_dirac t p]
  exact integrable_finsetSum_measure.mpr fun x _ ↦
    (integrable_dirac (by simp)).smul_measure (measure_ne_top _ _)

private lemma integral_pi_mul_eval_eq_zero {n : ℕ} (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {i j : Fin n} (hij : i ≠ j) (g : ℕ → ℝ)
    (hg_mean : ∫ x, g x ∂μ = 0) :
    ∫ X : Fin n → ℕ, g (X i) * g (X j) ∂Measure.pi (fun _ : Fin n ↦ μ) = 0 := by
  have hindep := ProbabilityTheory.iIndepFun_pi (μ := fun _ : Fin n ↦ μ)
    (X := fun _ (x : ℕ) ↦ x) (fun _ ↦ aemeasurable_id)
  have hij' : IndepFun (fun X : Fin n → ℕ ↦ g (X i)) (fun X : Fin n → ℕ ↦ g (X j))
      (Measure.pi fun _ : Fin n ↦ μ) :=
    (hindep.indepFun hij).comp (measurable_of_countable g) (measurable_of_countable g)
  rw [hij'.integral_fun_mul_eq_mul_integral
    (measurable_of_countable (fun X : Fin n → ℕ ↦ g (X i))).aestronglyMeasurable
    (measurable_of_countable (fun X : Fin n → ℕ ↦ g (X j))).aestronglyMeasurable,
    integral_pi_eval μ i g, hg_mean, zero_mul]

private lemma variance_bound_legendreHahn {η : ℝ → ℝ} (hη : IsSmoothCutoff η)
    {n t m : ℕ} (hn : 1 ≤ n) (hmt : 2 * m ≤ t) (u : ℝ)
    {s L pMax : ℝ} {p : ℝ → ℝ} (hp : p ∈ holderDensityClass s L pMax) :
    ∫ X : Fin n → ℕ, (legendreHahnEstimator η t m X u - filteredLegendreOp η m p u) ^ 2
      ∂binomialSampleMeasure (fun _ ↦ t) p ≤
      pMax * (∑ k ∈ Finset.range (2 * m + 1),
        (bernsteinDurrmeyerEigenval t k)⁻¹ *
          (Polynomial.shiftedLegendreOrthonormal k u) ^ 2) / (n : ℝ) := by
  have := isProbabilityMeasure_binomialMixtureMeasure t hp
  have := isProbabilityMeasure_binomialSampleMeasure (fun _ : Fin n ↦ t) hp
  obtain ⟨_, _, _, _, _, hp_sup⟩ := (mem_holderDensityClass_iff s L pMax p).mp hp
  have hpMax_nn : 0 ≤ pMax := (Real.supNormIcc_nonneg p).trans hp_sup
  let b : ℝ := filteredLegendreOp η m p u
  let h : ℕ → ℝ := fun x ↦
    ∑ k ∈ Finset.range (2 * m + 1),
      η ((k : ℝ) / (m : ℝ)) *
        (Polynomial.shiftedLegendreOrthonormal k u /
          Real.sqrt (bernsteinDurrmeyerEigenval t k)) *
        hahnPolynomial k t x
  have hest_sum (X : Fin n → ℕ) :
      legendreHahnEstimator η t m X u = (n : ℝ)⁻¹ * ∑ i : Fin n, h (X i) := by
    rw [legendreHahnEstimator_def]
    simp_rw [legendreCoeffEstHomo_def]
    have hterm : ∀ k ∈ Finset.range (2 * m + 1),
        η ((k : ℝ) / (m : ℝ)) *
          (((n : ℝ) * Real.sqrt (bernsteinDurrmeyerEigenval t k))⁻¹ *
            ∑ i : Fin n, hahnPolynomial k t (X i)) *
          Polynomial.shiftedLegendreOrthonormal k u =
        ∑ i : Fin n, (n : ℝ)⁻¹ *
          (η ((k : ℝ) / (m : ℝ)) *
            (Polynomial.shiftedLegendreOrthonormal k u /
              Real.sqrt (bernsteinDurrmeyerEigenval t k)) *
            hahnPolynomial k t (X i)) := by
      intro k _
      rw [← mul_assoc (η _), Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_inv, div_eq_mul_inv]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    rfl
  have hh_mean : ∫ x, h x ∂binomialMixtureMeasure t p = b := by
    dsimp only [h, b]
    rw [integral_finsetSum _ fun k _ ↦ integrable_of_binomialMixtureMeasure t hp _,
      filteredLegendreOp_def]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkt : k ≤ t := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)).trans hmt
    have hl0 : Real.sqrt (bernsteinDurrmeyerEigenval t k) ≠ 0 :=
      (Real.sqrt_pos.mpr (bernsteinDurrmeyerEigenval_pos hkt)).ne'
    rw [integral_const_mul, singular_system_expectation t k hkt hp]
    field_simp [hl0]
  have hcoord_mean : ∫ x, (h x - b) ∂binomialMixtureMeasure t p = 0 := by
    rw [integral_sub (integrable_of_binomialMixtureMeasure t hp h) (integrable_const b),
      hh_mean, integral_const]
    simp [sub_self]
  have hcross (i j : Fin n) (hij : i ≠ j) :
      ∫ X : Fin n → ℕ, (h (X i) - b) * (h (X j) - b)
        ∂binomialSampleMeasure (fun _ ↦ t) p = 0 := by
    rw [binomialSampleMeasure_def]
    exact integral_pi_mul_eval_eq_zero (binomialMixtureMeasure t p) hij
      (fun x ↦ h x - b) hcoord_mean
  have hdiag (i : Fin n) :
      ∫ X : Fin n → ℕ, (h (X i) - b) * (h (X i) - b)
        ∂binomialSampleMeasure (fun _ ↦ t) p =
        ∫ x, (h x - b) ^ 2 ∂binomialMixtureMeasure t p := by
    rw [binomialSampleMeasure_def]
    simpa only [sq] using
      integral_pi_eval (binomialMixtureMeasure t p) i (fun x ↦ (h x - b) * (h x - b))
  have hvar_n :
      ∫ X : Fin n → ℕ, (legendreHahnEstimator η t m X u - b) ^ 2
        ∂binomialSampleMeasure (fun _ ↦ t) p =
        (n : ℝ)⁻¹ * ∫ x, (h x - b) ^ 2 ∂binomialMixtureMeasure t p := by
    have hfun : (fun X : Fin n → ℕ ↦ (legendreHahnEstimator η t m X u - b) ^ 2) =
        fun X : Fin n → ℕ ↦ ((n : ℝ)⁻¹) ^ 2 *
          ∑ i : Fin n, ∑ j : Fin n, (h (X i) - b) * (h (X j) - b) := by
      ext X
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [hest_sum X, show (n : ℝ)⁻¹ * ∑ i : Fin n, h (X i) - b =
          (n : ℝ)⁻¹ * ∑ i : Fin n, (h (X i) - b) by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_sub, inv_mul_cancel_left₀ hn0],
        mul_pow, sq (∑ i : Fin n, (h (X i) - b)), Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
    rw [hfun, integral_const_mul, integral_finsetSum _ fun i _ ↦ integrable_sample hp _]
    have hrow (i : Fin n) :
        ∫ X : Fin n → ℕ, ∑ j : Fin n, (h (X i) - b) * (h (X j) - b)
          ∂binomialSampleMeasure (fun _ ↦ t) p =
          ∫ x, (h x - b) ^ 2 ∂binomialMixtureMeasure t p := by
      rw [integral_finsetSum _ fun j _ ↦ integrable_sample hp _,
        Finset.sum_eq_single i (fun j _ hji ↦ hcross i j hji.symm)
          (fun hi ↦ absurd (Finset.mem_univ i) hi), hdiag i]
    simp_rw [hrow]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hn0]
  have hint_h := integrable_of_binomialMixtureMeasure t hp h
  have hint_h2 := integrable_of_binomialMixtureMeasure t hp (fun x ↦ h x ^ 2)
  have hsecond :
      ∫ x, (h x - b) ^ 2 ∂binomialMixtureMeasure t p ≤
        ∫ x, h x ^ 2 ∂binomialMixtureMeasure t p := by
    have hsub_eq : (fun x : ℕ ↦ (h x - b) ^ 2) =
        fun x : ℕ ↦ (h x ^ 2 - 2 * b * h x) + b ^ 2 := by ext x; ring
    rw [hsub_eq,
      integral_add (f := fun x : ℕ ↦ h x ^ 2 - 2 * b * h x) (g := fun _ : ℕ ↦ b ^ 2)
        (hint_h2.sub (hint_h.const_mul _)) (integrable_const _),
      integral_sub (f := fun x : ℕ ↦ h x ^ 2) (g := fun x : ℕ ↦ 2 * b * h x)
        hint_h2 (hint_h.const_mul _),
      integral_const_mul, hh_mean, integral_const]
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
    nlinarith [sq_nonneg b]
  have hdisc_bound : ∫ x, h x ^ 2 ∂binomialMixtureMeasure t p ≤
      pMax * ∑ k ∈ Finset.range (2 * m + 1),
        (bernsteinDurrmeyerEigenval t k)⁻¹ *
          (Polynomial.shiftedLegendreOrthonormal k u) ^ 2 := by
    rw [integral_binomialMixtureMeasure_eq_sum t hp]
    calc ∑ x ∈ Finset.range (t + 1), (binomialMixtureMeasure t p).real {x} * h x ^ 2
        ≤ ∑ x ∈ Finset.range (t + 1), (pMax / ((t : ℝ) + 1)) * h x ^ 2 := by
          refine Finset.sum_le_sum fun x _ ↦ ?_
          exact mul_le_mul_of_nonneg_right
            (binomialMixtureMeasure_real_singleton_le t x hp) (sq_nonneg _)
      _ = pMax * discreteInner t h h := by
          rw [discreteInner_def, ← Finset.mul_sum]
          simp_rw [sq]
          have ht1 : ((t : ℝ) + 1) ≠ 0 := by positivity
          field_simp [ht1]
      _ = pMax * ∑ k ∈ Finset.range (2 * m + 1),
            η ((k : ℝ) / (m : ℝ)) ^ 2 *
              ((bernsteinDurrmeyerEigenval t k)⁻¹ *
                (Polynomial.shiftedLegendreOrthonormal k u) ^ 2) := by
          congr 1
          let a : ℕ → ℝ := fun k ↦
            η ((k : ℝ) / (m : ℝ)) *
              (Polynomial.shiftedLegendreOrthonormal k u /
                Real.sqrt (bernsteinDurrmeyerEigenval t k))
          have hinner_prod : discreteInner t h h =
              ∑ k ∈ Finset.range (2 * m + 1), ∑ ℓ ∈ Finset.range (2 * m + 1),
                (a k * a ℓ) *
                  discreteInner t (hahnPolynomial k t)
                    (hahnPolynomial ℓ t) := by
            simp only [discreteInner_def, h, a]
            rw [Finset.mul_sum]
            simp_rw [Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun ℓ _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
            ring
          rw [hinner_prod]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hkt : k ≤ t := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)).trans hmt
          have hdiag_k :
              (∑ ℓ ∈ Finset.range (2 * m + 1),
                (a k * a ℓ) *
                  discreteInner t (hahnPolynomial k t)
                    (hahnPolynomial ℓ t)) = a k * a k := by
            rw [Finset.sum_eq_single k (fun ℓ hℓ hℓk ↦ ?_) (fun hnk ↦ absurd hk hnk)]
            · rw [discreteInner_hahnPolynomial hkt hkt]
              simp
            · have hℓt : ℓ ≤ t := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ)).trans hmt
              rw [discreteInner_hahnPolynomial hkt hℓt]
              split_ifs with heq
              · exact absurd heq hℓk.symm
              · exact mul_zero _
          rw [hdiag_k]
          dsimp only [a]
          have hsq : Real.sqrt (bernsteinDurrmeyerEigenval t k) *
              Real.sqrt (bernsteinDurrmeyerEigenval t k) =
              bernsteinDurrmeyerEigenval t k :=
            Real.mul_self_sqrt (bernsteinDurrmeyerEigenval_nonneg t k)
          calc η ((k : ℝ) / (m : ℝ)) *
                (Polynomial.shiftedLegendreOrthonormal k u /
                  Real.sqrt (bernsteinDurrmeyerEigenval t k)) *
                (η ((k : ℝ) / (m : ℝ)) *
                  (Polynomial.shiftedLegendreOrthonormal k u /
                    Real.sqrt (bernsteinDurrmeyerEigenval t k)))
              = η ((k : ℝ) / (m : ℝ)) ^ 2 *
                  ((Real.sqrt (bernsteinDurrmeyerEigenval t k) *
                    Real.sqrt (bernsteinDurrmeyerEigenval t k))⁻¹ *
                    Polynomial.shiftedLegendreOrthonormal k u ^ 2) := by
                rw [mul_inv]; ring
            _ = η ((k : ℝ) / (m : ℝ)) ^ 2 *
                  ((bernsteinDurrmeyerEigenval t k)⁻¹ *
                    Polynomial.shiftedLegendreOrthonormal k u ^ 2) := by
                rw [hsq]
      _ ≤ pMax * ∑ k ∈ Finset.range (2 * m + 1),
            (bernsteinDurrmeyerEigenval t k)⁻¹ *
              (Polynomial.shiftedLegendreOrthonormal k u) ^ 2 := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) hpMax_nn
          have hη_sq : η ((k : ℝ) / (m : ℝ)) ^ 2 ≤ 1 := by
            have h01 := hη.2.1 ((k : ℝ) / (m : ℝ))
            nlinarith
          exact mul_le_of_le_one_left
            (mul_nonneg (inv_nonneg.mpr (bernsteinDurrmeyerEigenval_nonneg t k))
              (sq_nonneg _)) hη_sq
  rw [hvar_n, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (hsecond.trans hdisc_bound) (by positivity)

/-- **Theorem 4**: pointwise mean squared error upper bound for the
Legendre–Hahn series estimator $\widehat{p}_m(u)$ under homogeneous trial counts $t$,
$1 \le n$, $1 \le m$, $2m \le t$, and $p \in \mathcal{H}^s(L, p_{\max})$. -/
theorem upper_bound {η : ℝ → ℝ} (hη : IsSmoothCutoff η) {s L pMax : ℝ} (hs : 0 < s) :
    ∃ C > 0, ∀ (n t m : ℕ) (u : ℝ) (p : ℝ → ℝ),
      1 ≤ n → 1 ≤ m → 2 * m ≤ t → u ∈ Set.Icc (0 : ℝ) 1 →
      p ∈ holderDensityClass s L pMax →
      ∫ X : Fin n → ℕ, (legendreHahnEstimator η t m X u - p u) ^ 2
        ∂binomialSampleMeasure (fun _ ↦ t) p ≤
        C * ((m : ℝ) ^ (-2 * s) +
          pMax * (∑ k ∈ Finset.range (2 * m + 1),
            (bernsteinDurrmeyerEigenval t k)⁻¹ *
              (Polynomial.shiftedLegendreOrthonormal k u) ^ 2) / (n : ℝ)) := by
  obtain ⟨C_bias, hC_bias, hBias⟩ := bias_bound_legendreHahn hη (L := L) hs
  refine ⟨max (C_bias ^ 2) 1, by positivity, fun n t m u p hn hm1 hmt hu hp ↦ ?_⟩
  have := isProbabilityMeasure_binomialSampleMeasure (fun _ : Fin n ↦ t) hp
  let b : ℝ := filteredLegendreOp η m p u
  have hdecomp :
      ∫ X : Fin n → ℕ, (legendreHahnEstimator η t m X u - p u) ^ 2
        ∂binomialSampleMeasure (fun _ ↦ t) p =
        (∫ X : Fin n → ℕ, (legendreHahnEstimator η t m X u - b) ^ 2
          ∂binomialSampleMeasure (fun _ ↦ t) p) + (b - p u) ^ 2 := by
    have hfun : (fun X : Fin n → ℕ ↦ (legendreHahnEstimator η t m X u - p u) ^ 2) =
        fun X : Fin n → ℕ ↦
          ((legendreHahnEstimator η t m X u - b) ^ 2 +
            2 * (b - p u) * (legendreHahnEstimator η t m X u - b)) + (b - p u) ^ 2 := by
      ext X; ring
    rw [hfun,
      integral_add (f := fun X : Fin n → ℕ ↦ (legendreHahnEstimator η t m X u - b) ^ 2 +
        2 * (b - p u) * (legendreHahnEstimator η t m X u - b))
        (g := fun _ : Fin n → ℕ ↦ (b - p u) ^ 2) (integrable_sample hp _) (integrable_sample hp _),
      integral_add (f := fun X : Fin n → ℕ ↦ (legendreHahnEstimator η t m X u - b) ^ 2)
        (g := fun X : Fin n → ℕ ↦ 2 * (b - p u) * (legendreHahnEstimator η t m X u - b))
        (integrable_sample hp _) (integrable_sample hp _),
      integral_const_mul,
      integral_sub (f := fun X : Fin n → ℕ ↦ legendreHahnEstimator η t m X u)
        (g := fun _ : Fin n → ℕ ↦ b) (integrable_sample hp _) (integrable_sample hp _),
      integral_legendreHahnEstimator η hn hmt hp u, integral_const]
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
  have hvar := variance_bound_legendreHahn hη hn hmt u hp
  have hvar_le :
      ∫ X : Fin n → ℕ, (legendreHahnEstimator η t m X u - b) ^ 2
        ∂binomialSampleMeasure (fun _ ↦ t) p ≤
        max (C_bias ^ 2) 1 *
          (pMax * (∑ k ∈ Finset.range (2 * m + 1),
            (bernsteinDurrmeyerEigenval t k)⁻¹ *
              (Polynomial.shiftedLegendreOrthonormal k u) ^ 2) / (n : ℝ)) := by
    obtain ⟨_, _, _, _, _, hp_sup⟩ := (mem_holderDensityClass_iff s L pMax p).mp hp
    have hpMax_nn : 0 ≤ pMax := (Real.supNormIcc_nonneg p).trans hp_sup
    have hrhs_nn : 0 ≤ pMax * (∑ k ∈ Finset.range (2 * m + 1),
        (bernsteinDurrmeyerEigenval t k)⁻¹ *
          (Polynomial.shiftedLegendreOrthonormal k u) ^ 2) / (n : ℝ) := by
      refine div_nonneg (mul_nonneg hpMax_nn (Finset.sum_nonneg fun k _ ↦ ?_)) (Nat.cast_nonneg n)
      exact mul_nonneg (inv_nonneg.mpr (bernsteinDurrmeyerEigenval_nonneg t k))
        (sq_nonneg _)
    exact hvar.trans (le_mul_of_one_le_left hrhs_nn (le_max_right _ _))
  rw [hdecomp, mul_add, add_comm]
  exact add_le_add hbias_sq hvar_le

private lemma sqrt_add_le_sqrt_add_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  rw [Real.sqrt_le_left (by positivity), add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
  nlinarith [Real.sqrt_nonneg a, Real.sqrt_nonneg b]

/-- Root mean squared error corollary of Theorem 4. -/
theorem sqrt_mse_legendreHahnEstimator_le {η : ℝ → ℝ} (hη : IsSmoothCutoff η)
    {s L pMax : ℝ} (hs : 0 < s) :
    ∃ C > 0, ∀ (n t m : ℕ) (u : ℝ) (p : ℝ → ℝ),
      1 ≤ n → 1 ≤ m → 2 * m ≤ t → u ∈ Set.Icc (0 : ℝ) 1 →
      p ∈ holderDensityClass s L pMax →
      Real.sqrt (∫ X : Fin n → ℕ, (legendreHahnEstimator η t m X u - p u) ^ 2
        ∂binomialSampleMeasure (fun _ ↦ t) p) ≤
        C * ((m : ℝ) ^ (-s) +
          Real.sqrt (pMax * (∑ k ∈ Finset.range (2 * m + 1),
            (bernsteinDurrmeyerEigenval t k)⁻¹ *
              (Polynomial.shiftedLegendreOrthonormal k u) ^ 2) / (n : ℝ))) := by
  obtain ⟨C, hC, hUB⟩ := upper_bound hη (L := L) (pMax := pMax) hs
  refine ⟨Real.sqrt C, Real.sqrt_pos.mpr hC, fun n t m u p hn hm1 hmt hu hp ↦ ?_⟩
  obtain ⟨_, _, _, _, _, hp_sup⟩ := (mem_holderDensityClass_iff s L pMax p).mp hp
  have hpMax_nn : 0 ≤ pMax := (Real.supNormIcc_nonneg p).trans hp_sup
  have h1 := Real.sqrt_le_sqrt (hUB n t m u p hn hm1 hmt hu hp)
  rw [Real.sqrt_mul hC.le] at h1
  have hrpow : Real.sqrt ((m : ℝ) ^ (-2 * s)) = (m : ℝ) ^ (-s) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (Nat.cast_nonneg m)]
    congr 1; ring
  have hvar_nn : 0 ≤ pMax * (∑ k ∈ Finset.range (2 * m + 1),
      (bernsteinDurrmeyerEigenval t k)⁻¹ *
        (Polynomial.shiftedLegendreOrthonormal k u) ^ 2) / (n : ℝ) := by
    refine div_nonneg (mul_nonneg hpMax_nn (Finset.sum_nonneg fun k _ ↦ ?_)) (Nat.cast_nonneg n)
    exact mul_nonneg (inv_nonneg.mpr (bernsteinDurrmeyerEigenval_nonneg t k))
      (sq_nonneg _)
  have hsplit := sqrt_add_le_sqrt_add_sqrt (Real.rpow_nonneg (Nat.cast_nonneg m) (-2 * s)) hvar_nn
  rw [hrpow] at hsplit
  exact h1.trans (mul_le_mul_of_nonneg_left hsplit (Real.sqrt_nonneg C))

private lemma integral_abs_le_sqrt_integral_sq {Ω : Type*} [MeasurableSpace Ω]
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

/-- Pointwise $L^1$ risk corollary of Theorem 4 via Cauchy–Schwarz
($\mathbb{E}|Z| \le (\mathbb{E} Z^2)^{1/2}$). -/
theorem pointwiseRisk_legendreHahnEstimator_le {η : ℝ → ℝ} (hη : IsSmoothCutoff η)
    {s L pMax : ℝ} (hs : 0 < s) :
    ∃ C > 0, ∀ (n t m : ℕ) (u : ℝ) (p : ℝ → ℝ),
      1 ≤ n → 1 ≤ m → 2 * m ≤ t → u ∈ Set.Icc (0 : ℝ) 1 →
      p ∈ holderDensityClass s L pMax →
      pointwiseRisk (fun _ : Fin n ↦ t) (fun X ↦ legendreHahnEstimator η t m X u) p u ≤
        C * ((m : ℝ) ^ (-s) +
          Real.sqrt (pMax * (∑ k ∈ Finset.range (2 * m + 1),
            (bernsteinDurrmeyerEigenval t k)⁻¹ *
              (Polynomial.shiftedLegendreOrthonormal k u) ^ 2) / (n : ℝ))) := by
  obtain ⟨C, hC, hSqrt⟩ := sqrt_mse_legendreHahnEstimator_le hη (L := L) (pMax := pMax) hs
  refine ⟨C, hC, fun n t m u p hn hm1 hmt hu hp ↦ ?_⟩
  have := isProbabilityMeasure_binomialSampleMeasure (fun _ : Fin n ↦ t) hp
  rw [pointwiseRisk_def]
  exact (integral_abs_le_sqrt_integral_sq (integrable_sample hp _) (integrable_sample hp _)).trans
    (hSqrt n t m u p hn hm1 hmt hu hp)

/-- Worst-case pointwise $L^1$ risk corollary over `holderDensityClass s L pMax` for the
Legendre–Hahn series estimator. -/
theorem worstCaseRisk_legendreHahnEstimator_le {η : ℝ → ℝ} (hη : IsSmoothCutoff η)
    {s L pMax : ℝ} (hs : 0 < s) (hne : (holderDensityClass s L pMax).Nonempty) :
    ∃ C > 0, ∀ (n t m : ℕ) (u : ℝ),
      1 ≤ n → 1 ≤ m → 2 * m ≤ t → u ∈ Set.Icc (0 : ℝ) 1 →
      worstCaseRisk (fun _ : Fin n ↦ t) s L pMax u (fun X ↦ legendreHahnEstimator η t m X u) ≤
        C * ((m : ℝ) ^ (-s) +
          Real.sqrt (pMax * (∑ k ∈ Finset.range (2 * m + 1),
            (bernsteinDurrmeyerEigenval t k)⁻¹ *
              (Polynomial.shiftedLegendreOrthonormal k u) ^ 2) / (n : ℝ))) := by
  obtain ⟨C, hC, hPt⟩ := pointwiseRisk_legendreHahnEstimator_le hη (L := L) (pMax := pMax) hs
  refine ⟨C, hC, fun n t m u hn hm1 hmt hu ↦ ?_⟩
  rw [worstCaseRisk_def]
  refine csSup_le (hne.image _) ?_
  rintro _ ⟨p, hp, rfl⟩
  exact hPt n t m u p hn hm1 hmt hu hp

end HomogeneousUpperBound

end Papers.arxiv_2610_04135
