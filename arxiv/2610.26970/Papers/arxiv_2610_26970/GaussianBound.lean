module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zijie Gu, "Gaussian Lower Bounds for
   Distinct Subset Sums in Higher Dimensions", arXiv:2610.26970,
   https://arxiv.org/abs/2610.26970v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Gaussian.Lattice.RademacherKernel
public import PaperLib.Probability.Gaussian.Lattice.ThetaBound
public import Papers.arxiv_2610_26970.Defs
public import TauCeti.Analysis.Matrix.Sqrt

import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Gaussian Comparison Framework and Main Lower Bound for Distinct Subset Sums

Gaussian-kernel lower and upper bounds on normalised random subset sums, the general positive
definite quadratic-form lower bound on the maximum coordinate of admissible sequences in
$\mathbb Z_{\ge 0}^k$, and the main asymptotic lower bound (`arXiv:2610.26970v1`), proved under
standard Lean axioms.

## Main declarations

In namespace `Papers.arxiv_2610_26970`:
* **Rademacher bridge & bounded-sum Gaussian lower bound**: `signIndicator_injective`,
  `integral_pi_rademacher_eq_sum_signIndicator`, `gaussian_cosine_identity`,
  `rademacher_exp_neg_mul_norm_sq_eq_cos_prod`, `signIndicator_exp_neg_mul_norm_sq_eq_cos_prod`,
  `rademacher_gaussian_kernel_ge_det`, `signIndicator_gaussian_kernel_ge_det`,
  `rademacher_gaussian_kernel_ge_trace`, `signIndicator_gaussian_kernel_ge_trace`,
  `exists_const_rademacher_gaussian_kernel_ge`, `exists_const_signIndicator_gaussian_kernel_ge`.
* **Gaussian lattice & geometric upper bounds**: `centeredCube_quadForm_average`,
  `summable_gaussian_lattice_sum`, `gaussian_lattice_sum_le`,
  `isBigO_gaussian_lattice_exp_factor`, `gaussianKernelExpectation_le_lattice_tsum`,
  `gaussianKernelExpectation_le_geometric`, `exp_lattice_trace_correction_le`,
  `exists_const_exp_lattice_trace_correction_le`.
* **General quadratic-form lower bound**: `sqrtNormalisedVec`, `norm_sq_sqrtNormalisedVec`,
  `norm_sq_sqrtNormalisedVec_le_cubeQuadMax`, `quadForm_normalisedSubsetSum_eq_norm_sq`,
  `gaussianKernelExpectation_eq_pi_rademacher`, `gaussianKernelExpectation_ge_det`,
  `gaussianKernelExpectation_ge_quadForm`, `quadFormScaleFn`, `tendsto_quadFormScaleFn_atTop`,
  `exists_consts_normalisedRatio_ge_quadFormScaleFn`, `exists_nat_maxCoord_ge_quadFormConst_sub`,
  `exists_tendsto_zero_maxCoord_ge_quadFormConst`, `exists_nat_minMaxCoord_ge_quadFormConst_sub`,
  `exists_tendsto_zero_minMaxCoord_ge_quadFormConst`.
* **Main asymptotic lower bound & two-sided sandwich**:
  `exists_nat_maxCoord_ge_gaussianBoundConst_sub`,
  `exists_tendsto_zero_maxCoord_ge_gaussianBoundConst`,
  `exists_nat_minMaxCoord_ge_gaussianBoundConst_sub`,
  `exists_tendsto_zero_minMaxCoord_ge_gaussianBoundConst`,
  `exists_tendsto_zero_minMaxCoord_sandwich`, `axisBinarySeq_two_gaussianBound_witness`.

## Source correspondence

Corresponds to `Erdos_Distinct_Sum_Problem.tex`:
* `\label{lem:gaussian-probability}`, `\label{eq:gaussian-comparison}`:
  `integral_pi_rademacher_eq_sum_signIndicator`, `gaussian_cosine_identity`,
  `rademacher_exp_neg_mul_norm_sq_eq_cos_prod`, `signIndicator_exp_neg_mul_norm_sq_eq_cos_prod`,
  `rademacher_gaussian_kernel_ge_det`, `signIndicator_gaussian_kernel_ge_det`,
  `rademacher_gaussian_kernel_ge_trace`, `signIndicator_gaussian_kernel_ge_trace`,
  `exists_const_rademacher_gaussian_kernel_ge`, `exists_const_signIndicator_gaussian_kernel_ge`.
* `\label{lem:gaussian-lattice}`,
  `\label{eq:geometric-bound}`: `centeredCube_quadForm_average`, `summable_gaussian_lattice_sum`,
  `gaussian_lattice_sum_le`, `isBigO_gaussian_lattice_exp_factor`,
  `gaussianKernelExpectation_le_lattice_tsum`, `gaussianKernelExpectation_le_geometric`,
  `exp_lattice_trace_correction_le`, `exists_const_exp_lattice_trace_correction_le`.
* `\label{prop:quadratic-bound}`, `\label{eq:quadratic-probability}`: `sqrtNormalisedVec`,
  `quadForm_normalisedSubsetSum_eq_norm_sq`, `gaussianKernelExpectation_ge_quadForm`,
  `quadFormScaleFn`, `tendsto_quadFormScaleFn_atTop`,
  `exists_consts_normalisedRatio_ge_quadFormScaleFn`, `exists_nat_maxCoord_ge_quadFormConst_sub`,
  `exists_tendsto_zero_maxCoord_ge_quadFormConst`, `exists_nat_minMaxCoord_ge_quadFormConst_sub`,
  `exists_tendsto_zero_minMaxCoord_ge_quadFormConst`.
* `\label{mainthe}`, `\label{sec:conclusion}`:
  `gaussianKernelExpectation_ge_det`, `exists_nat_maxCoord_ge_gaussianBoundConst_sub`,
  `exists_tendsto_zero_maxCoord_ge_gaussianBoundConst`,
  `exists_nat_minMaxCoord_ge_gaussianBoundConst_sub`,
  `exists_tendsto_zero_minMaxCoord_ge_gaussianBoundConst`,
  `exists_tendsto_zero_minMaxCoord_sandwich`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_26970

open Filter MeasureTheory PaperLib ProbabilityTheory Set Matrix
open scoped ENNReal NNReal InnerProductSpace MatrixOrder

/-! ### 1. Finite subset-sum / Rademacher bridge and Gaussian-kernel lower bound -/

/-- The signed subset-membership map `signIndicator : Finset (Fin n) → Fin n → ℝ` is injective. -/
theorem signIndicator_injective {n : ℕ} : Function.Injective (@signIndicator n) := by
  intro S T hST; ext i; have hi := congrFun hST i
  by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> simp [hS, hT] at hi ⊢ <;> norm_num at hi

private lemma range_signIndicator (n : ℕ) :
    Set.range (@signIndicator n) = Set.univ.pi (fun _ : Fin n ↦ ({(-1 : ℝ), 1} : Set ℝ)) := by
  ext r; constructor
  · rintro ⟨S, rfl⟩ i -; by_cases hi : i ∈ S <;> simp [hi]
  · intro hr; classical
    refine ⟨Finset.univ.filter (fun i ↦ r i = 1), funext fun i ↦ ?_⟩
    rcases hr i (Set.mem_univ i) with hneg | hpos
    · rw [signIndicator_of_notMem (by rw [Finset.mem_filter]; simp [hneg]; norm_num), hneg]
    · rw [Set.mem_singleton_iff] at hpos
      rw [signIndicator_of_mem (by simp [hpos]), hpos]

private lemma pi_rademacherMeasure_singleton_signIndicator {n : ℕ} (S : Finset (Fin n)) :
    Measure.pi (fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure) {signIndicator S} =
      (1 / 2 : ℝ≥0∞) ^ n := by
  have hset : ({signIndicator S} : Set (Fin n → ℝ)) =
      Set.univ.pi (fun i : Fin n ↦ {signIndicator S i}) := by ext r; simp [funext_iff]
  have hfac (i : Fin n) :
      TauCeti.Probability.rademacherMeasure {signIndicator S i} = (1 / 2 : ℝ≥0∞) := by
    rw [TauCeti.Probability.rademacherMeasure_singleton]; by_cases hi : i ∈ S <;> simp [hi]
  rw [hset, Measure.pi_pi]; simp [hfac]

private lemma pi_rademacherMeasure_eq_sum_dirac (n : ℕ) :
    Measure.pi (fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure) =
      ∑ S : Finset (Fin n), ((1 / 2 : ℝ≥0∞) ^ n) • Measure.dirac (signIndicator S) := by
  classical
  set μ : Measure (Fin n → ℝ) :=
    Measure.pi (fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure)
  let Kfin : Finset (Fin n → ℝ) := Finset.univ.image (@signIndicator n)
  have hK_coe : (Kfin : Set (Fin n → ℝ)) =
      Set.univ.pi (fun _ : Fin n ↦ ({(-1 : ℝ), 1} : Set ℝ)) := by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, range_signIndicator]
  have hK_meas : MeasurableSet (Kfin : Set (Fin n → ℝ)) := Kfin.measurableSet
  have hrad_pair : TauCeti.Probability.rademacherMeasure ({(-1 : ℝ), 1} : Set ℝ) = 1 := by
    have hpair : ({(-1 : ℝ), 1} : Set ℝ) = ↑({(-1 : ℝ), 1} : Finset ℝ) := by simp
    rw [hpair, ← sum_measure_singleton, Finset.sum_pair (by norm_num),
      TauCeti.Probability.rademacherMeasure_singleton,
      TauCeti.Probability.rademacherMeasure_singleton]
    simpa [one_div] using ENNReal.inv_two_add_inv_two
  have hμKc : μ (Kfin : Set (Fin n → ℝ))ᶜ = 0 := by
    have hμK : μ (Kfin : Set (Fin n → ℝ)) = 1 := by rw [hK_coe, Measure.pi_pi]; simp [hrad_pair]
    rw [measure_compl hK_meas (measure_ne_top μ _), measure_univ, hμK, tsub_self]
  refine Measure.ext fun E hE ↦ ?_
  have hdiff : μ (E \ (Kfin : Set (Fin n → ℝ))) = 0 :=
    measure_mono_null (Set.sdiff_subset_compl (s := E) (t := (Kfin : Set (Fin n → ℝ)))) hμKc
  have hinter : μ E = μ (E ∩ (Kfin : Set (Fin n → ℝ))) := by
    rw [← measure_inter_add_sdiff E hK_meas, hdiff, add_zero]
  let F : Finset (Finset (Fin n)) := Finset.univ.filter (fun S ↦ signIndicator S ∈ E)
  have hEK : E ∩ (Kfin : Set (Fin n → ℝ)) = ↑(F.image (@signIndicator n)) := by
    ext r; simp only [Set.mem_inter_iff, Finset.mem_coe, Kfin, F, Finset.mem_image,
      Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨hrE, S, hSr⟩ ↦ ⟨S, hSr.symm ▸ hrE, hSr⟩, fun ⟨S, hSE, hSr⟩ ↦ ⟨hSr ▸ hSE, S, hSr⟩⟩
  rw [hinter, hEK, ← sum_measure_singleton (s := F.image (@signIndicator n)),
    Finset.sum_image (fun _ _ _ _ h ↦ signIndicator_injective h)]
  simp only [one_div, sum_apply, smul_apply, Measure.dirac_apply' _ hE, Set.indicator_apply,
    Pi.one_apply, smul_eq_mul, mul_boole, F, Finset.sum_filter]
  exact Finset.sum_congr rfl fun S _ ↦ by
    by_cases hSE : signIndicator S ∈ E
    · simp only [hSE, ↓reduceIte, ← one_div]
      exact pi_rademacherMeasure_singleton_signIndicator S
    · simp [hSE]

private lemma integrable_and_integral_sum_smul_dirac {ι α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (s : Finset ι) {c : ℝ≥0∞} (hc : c ≠ ⊤) (x : ι → α)
    (f : α → ℝ) :
    Integrable f (∑ i ∈ s, c • Measure.dirac (x i)) ∧
      (∫ a, f a ∂(∑ i ∈ s, c • Measure.dirac (x i))) = c.toReal * ∑ i ∈ s, f (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    obtain ⟨hint_s, hval_s⟩ := ih
    have hint_i : Integrable f (c • Measure.dirac (x i)) :=
      (integrable_dirac (a := x i) eNorm_lt_top).smul_measure hc
    rw [Finset.sum_insert hi]
    refine ⟨hint_i.add_measure hint_s, ?_⟩
    rw [integral_add_measure hint_i hint_s, integral_smul_measure, integral_dirac, smul_eq_mul,
      hval_s, Finset.sum_insert hi, mul_add]

/-- Exact expectation bridge between the `n`-fold Rademacher product measure and the uniform
average over all `2^n` subsets `S : Finset (Fin n)` via `signIndicator S`. -/
theorem integral_pi_rademacher_eq_sum_signIndicator {n : ℕ} (f : (Fin n → ℝ) → ℝ) :
    (∫ r : Fin n → ℝ, f r ∂Measure.pi (fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure)) =
      ((2 : ℝ) ^ n)⁻¹ * ∑ S : Finset (Fin n), f (signIndicator S) := by
  have hc_ne : ((1 / 2 : ℝ≥0∞) ^ n) ≠ ⊤ := ENNReal.pow_ne_top (by simp)
  have htoReal : ((1 / 2 : ℝ≥0∞) ^ n).toReal = ((2 : ℝ) ^ n)⁻¹ := by
    rw [ENNReal.toReal_pow, one_div, ENNReal.toReal_inv, ENNReal.toReal_ofNat, inv_pow]
  rw [pi_rademacherMeasure_eq_sum_dirac n,
    (integrable_and_integral_sum_smul_dirac Finset.univ hc_ne (@signIndicator n) f).2, htoReal]

/-- Standard Gaussian cosine identity in `EuclideanSpace ℝ (Fin k)`: for `0 ≤ t` and any vector
`x`, $\mathbb E_G \cos(\sqrt{2t}\,\langle G, x\rangle) = e^{-t\|x\|_2^2}$. -/
theorem gaussian_cosine_identity {k : ℕ} {t : ℝ} (ht : 0 ≤ t) (x : EuclideanSpace ℝ (Fin k)) :
    (∫ g : EuclideanSpace ℝ (Fin k), Real.cos (Real.sqrt (2 * t) * ⟪g, x⟫_ℝ)
        ∂stdGaussian (EuclideanSpace ℝ (Fin k))) = Real.exp (-t * ‖x‖ ^ 2) :=
  ProbabilityTheory.integral_cos_sqrt_two_mul_inner_stdGaussian ht x

/-- Exact cosine-product representation for the Gaussian-kernel expectation of a normalised
independent Rademacher sum in `EuclideanSpace ℝ (Fin k)`. -/
theorem rademacher_exp_neg_mul_norm_sq_eq_cos_prod {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {k n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 ≤ t)
    (z : Fin n → EuclideanSpace ℝ (Fin k)) {r : Fin n → Ω → ℝ} (hr_indep : iIndepFun r P)
    (hr_law : ∀ i, HasLaw (r i) TauCeti.Probability.rademacherMeasure P) :
    (∫ ω, Real.exp (-t * ‖((Real.sqrt (n : ℝ))⁻¹) • ∑ i : Fin n, r i ω • z i‖ ^ 2) ∂P) =
      ∫ g : EuclideanSpace ℝ (Fin k),
        (∏ i : Fin n, Real.cos (Real.sqrt (2 * t / (n : ℝ)) * ⟪g, z i⟫_ℝ))
        ∂stdGaussian (EuclideanSpace ℝ (Fin k)) :=
  ProbabilityTheory.integral_exp_neg_mul_norm_sq_rademacher_eq hn ht z hr_indep hr_law

/-- Exact cosine-product representation for the uniform `2^{-n}` subset-sign average of
$\exp(-t \|n^{-1/2}\sum_{i=1}^n r_i(S) z_i\|_2^2)$. -/
theorem signIndicator_exp_neg_mul_norm_sq_eq_cos_prod {k n : ℕ} (hn : 1 ≤ n) {t : ℝ}
    (ht : 0 ≤ t) (z : Fin n → EuclideanSpace ℝ (Fin k)) :
    ((2 : ℝ) ^ n)⁻¹ * (∑ S : Finset (Fin n),
        Real.exp (-t * ‖((Real.sqrt (n : ℝ))⁻¹) • ∑ i : Fin n, signIndicator S i • z i‖ ^ 2)) =
      ∫ g : EuclideanSpace ℝ (Fin k),
        (∏ i : Fin n, Real.cos (Real.sqrt (2 * t / (n : ℝ)) * ⟪g, z i⟫_ℝ))
        ∂stdGaussian (EuclideanSpace ℝ (Fin k)) := by
  rw [← integral_pi_rademacher_eq_sum_signIndicator
    (fun r ↦ Real.exp (-t * ‖((Real.sqrt (n : ℝ))⁻¹) • ∑ i : Fin n, r i • z i‖ ^ 2))]
  exact ProbabilityTheory.integral_pi_rademacher_exp_neg_mul_norm_sq_eq hn ht z

/-- Explicit non-asymptotic covariance-determinant lower bound for the Gaussian-kernel expectation
of a bounded independent Rademacher vector sum in `EuclideanSpace ℝ (Fin k)`. -/
theorem rademacher_gaussian_kernel_ge_det {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) {b t : ℝ} (hb : 0 < b) (ht : 0 < t)
    {z : Fin n → EuclideanSpace ℝ (Fin k)} (hz : ∀ i, ‖z i‖ ^ 2 ≤ b) {r : Fin n → Ω → ℝ}
    (hr_indep : iIndepFun r P)
    (hr_law : ∀ i, HasLaw (r i) TauCeti.Probability.rademacherMeasure P) :
    ((1 + (2 * t) • ProbabilityTheory.empiricalGramMatrix z).det) ^ (-1 / 2 : ℝ) -
        129 * t ^ 2 * b ^ 2 * (k : ℝ) * ((k : ℝ) + 2) / (n : ℝ) ≤
      ∫ ω, Real.exp (-t * ‖((Real.sqrt (n : ℝ))⁻¹) • ∑ i : Fin n, r i ω • z i‖ ^ 2) ∂P :=
  ProbabilityTheory.integral_exp_neg_mul_norm_sq_rademacher_ge_det hk hn hb ht hz hr_indep hr_law

/-- Explicit non-asymptotic covariance-determinant lower bound for the uniform `2^{-n}`
subset-sign average of $\exp(-t \|n^{-1/2}\sum_{i=1}^n r_i(S) z_i\|_2^2)$. -/
theorem signIndicator_gaussian_kernel_ge_det {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) {b t : ℝ}
    (hb : 0 < b) (ht : 0 < t) {z : Fin n → EuclideanSpace ℝ (Fin k)}
    (hz : ∀ i, ‖z i‖ ^ 2 ≤ b) :
    ((1 + (2 * t) • ProbabilityTheory.empiricalGramMatrix z).det) ^ (-1 / 2 : ℝ) -
        129 * t ^ 2 * b ^ 2 * (k : ℝ) * ((k : ℝ) + 2) / (n : ℝ) ≤
      ((2 : ℝ) ^ n)⁻¹ * ∑ S : Finset (Fin n),
        Real.exp (-t * ‖((Real.sqrt (n : ℝ))⁻¹) • ∑ i : Fin n, signIndicator S i • z i‖ ^ 2) := by
  rw [← integral_pi_rademacher_eq_sum_signIndicator
    (fun r ↦ Real.exp (-t * ‖((Real.sqrt (n : ℝ))⁻¹) • ∑ i : Fin n, r i • z i‖ ^ 2))]
  exact ProbabilityTheory.integral_pi_rademacher_exp_neg_mul_norm_sq_ge_det hk hn hb ht hz

/-- Explicit non-asymptotic trace lower bound $(1 + 2tb/k)^{-k/2} - C_{k,b,t}/n$ for the
Gaussian-kernel expectation of a bounded independent Rademacher vector sum. -/
theorem rademacher_gaussian_kernel_ge_trace {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) {b t : ℝ} (hb : 0 < b) (ht : 0 < t)
    {z : Fin n → EuclideanSpace ℝ (Fin k)} (hz : ∀ i, ‖z i‖ ^ 2 ≤ b) {r : Fin n → Ω → ℝ}
    (hr_indep : iIndepFun r P)
    (hr_law : ∀ i, HasLaw (r i) TauCeti.Probability.rademacherMeasure P) :
    (1 + 2 * t * b / (k : ℝ)) ^ (-(k : ℝ) / 2) -
        129 * t ^ 2 * b ^ 2 * (k : ℝ) * ((k : ℝ) + 2) / (n : ℝ) ≤
      ∫ ω, Real.exp (-t * ‖((Real.sqrt (n : ℝ))⁻¹) • ∑ i : Fin n, r i ω • z i‖ ^ 2) ∂P :=
  ProbabilityTheory.integral_exp_neg_mul_norm_sq_rademacher_ge hk hn hb ht hz hr_indep hr_law

/-- Explicit non-asymptotic trace lower bound $(1 + 2tb/k)^{-k/2} - C_{k,b,t}/n$ for the uniform
`2^{-n}` subset-sign average of $\exp(-t \|n^{-1/2}\sum_{i=1}^n r_i(S) z_i\|_2^2)$. -/
theorem signIndicator_gaussian_kernel_ge_trace {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) {b t : ℝ}
    (hb : 0 < b) (ht : 0 < t) {z : Fin n → EuclideanSpace ℝ (Fin k)}
    (hz : ∀ i, ‖z i‖ ^ 2 ≤ b) :
    (1 + 2 * t * b / (k : ℝ)) ^ (-(k : ℝ) / 2) -
        129 * t ^ 2 * b ^ 2 * (k : ℝ) * ((k : ℝ) + 2) / (n : ℝ) ≤
      ((2 : ℝ) ^ n)⁻¹ * ∑ S : Finset (Fin n),
        Real.exp (-t * ‖((Real.sqrt (n : ℝ))⁻¹) • ∑ i : Fin n, signIndicator S i • z i‖ ^ 2) := by
  rw [← integral_pi_rademacher_eq_sum_signIndicator
    (fun r ↦ Real.exp (-t * ‖((Real.sqrt (n : ℝ))⁻¹) • ∑ i : Fin n, r i • z i‖ ^ 2))]
  exact ProbabilityTheory.integral_pi_rademacher_exp_neg_mul_norm_sq_ge hk hn hb ht hz

/-- Uniform $O_{k,b,t}(n^{-1})$ Gaussian-kernel lower bound over all sample sizes `n ≥ 1`,
bounded vector arrays `z`, and independent Rademacher sign families. -/
theorem exists_const_rademacher_gaussian_kernel_ge.{u} {k : ℕ} (hk : 1 ≤ k) {b t : ℝ}
    (hb : 0 < b) (ht : 0 < t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ⦃n : ℕ⦄, 1 ≤ n →
      ∀ (z : Fin n → EuclideanSpace ℝ (Fin k)), (∀ i, ‖z i‖ ^ 2 ≤ b) →
      ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) (r : Fin n → Ω → ℝ),
        iIndepFun r P → (∀ i, HasLaw (r i) TauCeti.Probability.rademacherMeasure P) →
        (1 + 2 * t * b / (k : ℝ)) ^ (-(k : ℝ) / 2) - C / (n : ℝ) ≤
          ∫ ω, Real.exp (-t * ‖((Real.sqrt (n : ℝ))⁻¹) • ∑ i : Fin n, r i ω • z i‖ ^ 2) ∂P :=
  ⟨129 * t ^ 2 * b ^ 2 * (k : ℝ) * ((k : ℝ) + 2), by positivity,
    fun _ hn _ hz _ _ _ _ hr_indep hr_law ↦
      rademacher_gaussian_kernel_ge_trace hk hn hb ht hz hr_indep hr_law⟩

/-- Uniform $O_{k,b,t}(n^{-1})$ Gaussian-kernel lower bound for the finite `2^{-n}` subset-sign
average across all `n ≥ 1` and bounded vector arrays `z` with `∀ i, ‖z i‖ ^ 2 ≤ b`. -/
theorem exists_const_signIndicator_gaussian_kernel_ge {k : ℕ} (hk : 1 ≤ k) {b t : ℝ}
    (hb : 0 < b) (ht : 0 < t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ⦃n : ℕ⦄, 1 ≤ n →
      ∀ (z : Fin n → EuclideanSpace ℝ (Fin k)), (∀ i, ‖z i‖ ^ 2 ≤ b) →
        (1 + 2 * t * b / (k : ℝ)) ^ (-(k : ℝ) / 2) - C / (n : ℝ) ≤
          ((2 : ℝ) ^ n)⁻¹ * ∑ S : Finset (Fin n),
            Real.exp (-t * ‖((Real.sqrt (n : ℝ))⁻¹) •
              ∑ i : Fin n, signIndicator S i • z i‖ ^ 2) :=
  ⟨129 * t ^ 2 * b ^ 2 * (k : ℝ) * ((k : ℝ) + 2), by positivity,
    fun _ hn _ hz ↦ signIndicator_gaussian_kernel_ge_trace hk hn hb ht hz⟩

/-! ### 2. Uniform Gaussian lattice sum upper bound and geometric subset-sum bound -/

/-- Exact cube-averaging identity for a quadratic form over $[-h/2, h/2)^k$: the linear
cross-term vanishes and the second-moment correction equals $\frac{h^2}{12}\mathrm{tr}(A)$. -/
theorem centeredCube_quadForm_average {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) {h : ℝ}
    (hh : 0 < h) (ξ : Fin k → ℝ) :
    (⨍ u : Fin k → ℝ in Set.pi Set.univ (fun _ : Fin k ↦ Set.Ico (-h / 2) (h / 2)),
        (ξ + u) ⬝ᵥ (A *ᵥ (ξ + u))) = ξ ⬝ᵥ (A *ᵥ ξ) + h ^ 2 / 12 * A.trace :=
  ProbabilityTheory.setAverage_centeredCube_quadForm A hh ξ

/-- Summability of the translated anisotropic Gaussian lattice series
$\sum_{z \in \mathbb Z^k} \exp(-t [h(z + \theta)]^{\mathsf T} A [h(z + \theta)])$ for positive
definite `A`, `0 < t`, `0 < h`, and arbitrary shift `θ`. -/
theorem summable_gaussian_lattice_sum {k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ} (hA : A.PosDef)
    {t h : ℝ} (ht : 0 < t) (hh : 0 < h) (θ : Fin k → ℝ) :
    Summable (fun z : Fin k → ℤ ↦ Real.exp (-t * ((h • ((fun j ↦ (z j : ℝ)) + θ)) ⬝ᵥ
      (A *ᵥ (h • ((fun j ↦ (z j : ℝ)) + θ)))))) := by
  simpa only [← ProbabilityTheory.anisotropicLatticeTerm_def] using
    ProbabilityTheory.summable_anisotropicLatticeTerm hA ht hh θ

/-- Uniform upper bound on the translated anisotropic Gaussian lattice sum over $\mathbb Z^k$,
independent of the translation vector `θ`. -/
theorem gaussian_lattice_sum_le {k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ} (hA : A.PosDef)
    {t h : ℝ} (ht : 0 < t) (hh : 0 < h) (θ : Fin k → ℝ) :
    (∑' z : Fin k → ℤ, Real.exp (-t * ((h • ((fun j ↦ (z j : ℝ)) + θ)) ⬝ᵥ
        (A *ᵥ (h • ((fun j ↦ (z j : ℝ)) + θ)))))) ≤
      Real.exp (t * h ^ 2 * A.trace / 12) * h ^ (-(k : ℝ)) *
        ((Real.pi / t) ^ ((k : ℝ) / 2) / Real.sqrt A.det) := by
  simpa only [← ProbabilityTheory.anisotropicLatticeTerm_def] using
    ProbabilityTheory.tsum_anisotropicLatticeTerm_le hA ht hh θ

/-- As $h \to 0$, the exponential trace correction factor $\exp(t h^2 \mathrm{tr}(A) / 12)$ in
the Gaussian lattice upper bound is $1 + O_{A, t}(h^2)$ uniformly in $\theta \in \mathbb R^k$. -/
theorem isBigO_gaussian_lattice_exp_factor {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (t : ℝ) :
    ((fun h : ℝ ↦ Real.exp (t * h ^ 2 * A.trace / 12) - 1) =O[nhds 0] fun h : ℝ ↦ h ^ 2) ∧
      ∀ h₀ : ℝ, 0 < h₀ → ∃ C : ℝ, 0 ≤ C ∧ ∀ ⦃h : ℝ⦄, 0 < h → h ≤ h₀ → ∀ _θ : Fin k → ℝ,
        |Real.exp (t * h ^ 2 * A.trace / 12) - 1| ≤ C * h ^ 2 := by
  refine ⟨ProbabilityTheory.isBigO_exp_mul_sq_trace_sub_one A t, fun h₀ _ ↦ ?_⟩
  let c : ℝ := |t * A.trace / 12|
  refine ⟨c * Real.exp (c * h₀ ^ 2), by positivity, fun h hh hhle _ ↦ ?_⟩
  let u : ℝ := t * h ^ 2 * A.trace / 12
  have hu_abs : |u| ≤ c * h ^ 2 := by
    rw [show u = (t * A.trace / 12) * h ^ 2 by dsimp [u]; ring, abs_mul,
      abs_of_nonneg (sq_nonneg h)]
  have hle_top : |u| ≤ c * h₀ ^ 2 :=
    hu_abs.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh.le hhle 2) (abs_nonneg _))
  have hexp_diff : |Real.exp u - 1| ≤ |u| * Real.exp |u| := by
    rcases le_total 0 u with hu0 | hu0
    · rw [abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp hu0)), abs_of_nonneg hu0]
      have h1 : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
      have h2 : (1 - u) * Real.exp u ≤ 1 :=
        (mul_le_mul_of_nonneg_right h1 (Real.exp_pos u).le).trans_eq
          (by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero])
      linarith
    · rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr hu0)), neg_sub]
      have h1 : 1 - Real.exp u ≤ -u := by linarith [Real.add_one_le_exp u]
      have h2 : -u = |u| := (abs_of_nonpos hu0).symm
      nlinarith [Real.one_le_exp (abs_nonneg u), abs_nonneg u]
  calc |Real.exp u - 1| ≤ |u| * Real.exp |u| := hexp_diff
    _ ≤ (c * h ^ 2) * Real.exp (c * h₀ ^ 2) :=
        mul_le_mul hu_abs (Real.exp_le_exp.mpr hle_top) (Real.exp_pos _).le (by positivity)
    _ = (c * Real.exp (c * h₀ ^ 2)) * h ^ 2 := by ring

/-- For an admissible sequence `a`, `gaussianKernelExpectation a A t` is bounded above by `2^{-n}`
times a translated Gaussian lattice sum with spacing `h = latticeSpacing a`. -/
theorem gaussianKernelExpectation_le_lattice_tsum {n k : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n)
    {A : Matrix (Fin k) (Fin k) ℝ} (hA : A.PosDef) {t : ℝ} (ht : 0 < t)
    {a : Fin n → Fin k → ℕ} (ha : IsAdmissible a) :
    ∃ θ : Fin k → ℝ, gaussianKernelExpectation a A t ≤ ((2 : ℝ) ^ n)⁻¹ *
      ∑' z : Fin k → ℤ, ProbabilityTheory.anisotropicLatticeTerm A t (latticeSpacing a) θ z := by
  classical
  have hM : 1 ≤ maxCoord a := one_le_maxCoord hk hn ha
  have hh : 0 < latticeSpacing a := latticeSpacing_pos hM hn
  obtain ⟨θ, hθ⟩ := exists_theta_normalisedSubsetSum_mem_lattice hM hn
  refine ⟨θ, ?_⟩
  let zMap : Finset (Fin n) → Fin k → ℤ := fun S ↦ (hθ S).choose
  have hzMap_spec (S : Finset (Fin n)) :
      (normalisedSubsetSum a S).ofLp = latticeSpacing a • ((fun j ↦ (zMap S j : ℝ)) + θ) := by
    ext j; rw [Pi.smul_apply, Pi.add_apply, smul_eq_mul]; exact (hθ S).choose_spec j
  have hzMap_inj : Function.Injective zMap := fun S T hST ↦
    normalisedSubsetSum_injective hk hn ha <| by
      ext j
      exact congrFun ((hzMap_spec S).trans (hST ▸ (hzMap_spec T).symm)) j
  rw [gaussianKernelExpectation_def]; gcongr
  calc ∑ S : Finset (Fin n),
        Real.exp (-t * ((normalisedSubsetSum a S).ofLp ⬝ᵥ (A *ᵥ (normalisedSubsetSum a S).ofLp)))
      = ∑ S : Finset (Fin n),
          ProbabilityTheory.anisotropicLatticeTerm A t (latticeSpacing a) θ (zMap S) :=
        Finset.sum_congr rfl fun S _ ↦ by
          rw [hzMap_spec S, ← ProbabilityTheory.anisotropicLatticeTerm_def]
    _ = ∑ z ∈ Finset.univ.image zMap,
          ProbabilityTheory.anisotropicLatticeTerm A t (latticeSpacing a) θ z :=
        (Finset.sum_image (fun _ _ _ _ h ↦ hzMap_inj h)).symm
    _ ≤ ∑' z : Fin k → ℤ, ProbabilityTheory.anisotropicLatticeTerm A t (latticeSpacing a) θ z :=
        (ProbabilityTheory.summable_anisotropicLatticeTerm hA ht hh θ).sum_le_tsum _
          fun z _ ↦ ProbabilityTheory.anisotropicLatticeTerm_nonneg A t (latticeSpacing a) θ z

/-- Geometric upper bound on `gaussianKernelExpectation a A t` for any admissible sequence `a`,
positive definite matrix `A`, and parameter `t > 0`:
$$Q_t \le e^{t\,\mathrm{tr}(A)/(3 M^2 n)}\,\frac{1}{2^n}\left(\frac{M\sqrt{n}}{2}\right)^k
  \frac{(\pi/t)^{k/2}}{\sqrt{\det A}}.$$ -/
theorem gaussianKernelExpectation_le_geometric {n k : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n)
    {A : Matrix (Fin k) (Fin k) ℝ} (hA : A.PosDef) {t : ℝ} (ht : 0 < t)
    {a : Fin n → Fin k → ℕ} (ha : IsAdmissible a) :
    gaussianKernelExpectation a A t ≤
      Real.exp (t * A.trace / (3 * (maxCoord a : ℝ) ^ 2 * (n : ℝ))) *
        ((2 : ℝ) ^ n)⁻¹ * ((maxCoord a : ℝ) * Real.sqrt (n : ℝ) / 2) ^ k *
        ((Real.pi / t) ^ ((k : ℝ) / 2) / Real.sqrt A.det) := by
  have hM : 1 ≤ maxCoord a := one_le_maxCoord hk hn ha
  have hM_pos : 0 < (maxCoord a : ℝ) := Nat.cast_pos.mpr hM
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hh : 0 < latticeSpacing a := latticeSpacing_pos hM hn
  obtain ⟨θ, hle_tsum⟩ := gaussianKernelExpectation_le_lattice_tsum hk hn hA ht ha
  have htsum := ProbabilityTheory.tsum_anisotropicLatticeTerm_le hA ht hh θ
  have hexp_arg : t * (latticeSpacing a) ^ 2 * A.trace / 12 =
      t * A.trace / (3 * (maxCoord a : ℝ) ^ 2 * (n : ℝ)) := by
    rw [latticeSpacing_def, div_pow, mul_pow, Real.sq_sqrt hn_pos.le]
    field_simp [hM_pos.ne', hn_pos.ne']; ring
  have hrpow : (latticeSpacing a) ^ (-(k : ℝ)) =
      ((maxCoord a : ℝ) * Real.sqrt (n : ℝ) / 2) ^ k := by
    have hinv : latticeSpacing a = (((maxCoord a : ℝ) * Real.sqrt (n : ℝ) / 2))⁻¹ := by
      rw [latticeSpacing_def, inv_div]
    rw [hinv, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), neg_neg,
      Real.rpow_natCast]
  calc gaussianKernelExpectation a A t
      ≤ ((2 : ℝ) ^ n)⁻¹ * (Real.exp (t * (latticeSpacing a) ^ 2 * A.trace / 12) *
          (latticeSpacing a) ^ (-(k : ℝ)) * ((Real.pi / t) ^ ((k : ℝ) / 2) / Real.sqrt A.det)) :=
        hle_tsum.trans (mul_le_mul_of_nonneg_left htsum (by positivity))
    _ = Real.exp (t * A.trace / (3 * (maxCoord a : ℝ) ^ 2 * (n : ℝ))) *
          ((2 : ℝ) ^ n)⁻¹ * ((maxCoord a : ℝ) * Real.sqrt (n : ℝ) / 2) ^ k *
          ((Real.pi / t) ^ ((k : ℝ) / 2) / Real.sqrt A.det) := by rw [hexp_arg, hrpow]; ring

/-- Explicit uniform $1 + O_{A, t}(n^{-1})$ upper bound on the exponential trace correction factor
$\exp(t\,\mathrm{tr}(A) / (3 M^2 n))$ across all sample sizes `n ≥ 1` and admissible sequences. -/
theorem exp_lattice_trace_correction_le {n k : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n)
    {A : Matrix (Fin k) (Fin k) ℝ} (hA : A.PosDef) {t : ℝ} (ht : 0 < t)
    {a : Fin n → Fin k → ℕ} (ha : IsAdmissible a) :
    Real.exp (t * A.trace / (3 * (maxCoord a : ℝ) ^ 2 * (n : ℝ))) ≤
      1 + (t * A.trace / 3 * Real.exp (t * A.trace / 3)) / (n : ℝ) := by
  have hne : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp hk
  have htr_pos : 0 < A.trace := by
    classical
    rw [hA.isHermitian.trace_eq_sum_eigenvalues]
    exact Finset.sum_pos (fun i _ ↦ hA.eigenvalues_pos i) Finset.univ_nonempty
  have hM : (1 : ℝ) ≤ (maxCoord a : ℝ) := Nat.one_le_cast.mpr (one_le_maxCoord hk hn ha)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hM2 : (1 : ℝ) ≤ (maxCoord a : ℝ) ^ 2 := by nlinarith
  let u : ℝ := t * A.trace / (3 * (maxCoord a : ℝ) ^ 2 * (n : ℝ))
  let u₁ : ℝ := (t * A.trace / 3) / (n : ℝ)
  let u₀ : ℝ := t * A.trace / 3
  have hu_pos : 0 < u := by dsimp [u]; positivity
  have hu_le_u1 : u ≤ u₁ := by
    change t * A.trace / (3 * (maxCoord a : ℝ) ^ 2 * (n : ℝ)) ≤ (t * A.trace / 3) / (n : ℝ)
    rw [div_div]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
  have hu_le_u0 : u ≤ u₀ := hu_le_u1.trans (div_le_self (by positivity : 0 ≤ t * A.trace / 3) hn1)
  have h1 : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
  have h2 : (1 - u) * Real.exp u ≤ 1 :=
    (mul_le_mul_of_nonneg_right h1 (Real.exp_pos u).le).trans_eq
      (by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero])
  have h3 : Real.exp u - 1 ≤ u₁ * Real.exp u₀ :=
    (show Real.exp u - 1 ≤ u * Real.exp u by linarith).trans
      (mul_le_mul hu_le_u1 (Real.exp_le_exp.mpr hu_le_u0) (Real.exp_pos u).le (by positivity))
  exact (show Real.exp u ≤ 1 + u₁ * Real.exp u₀ by linarith).trans_eq (by dsimp [u₁, u₀]; ring)

/-- Existential uniform $1 + O_{A, t}(n^{-1})$ formulation for the exponential trace correction
factor across all `n ≥ 1` and all admissible sequences `a : Fin n → Fin k → ℕ`. -/
theorem exists_const_exp_lattice_trace_correction_le {k : ℕ} (hk : 1 ≤ k)
    {A : Matrix (Fin k) (Fin k) ℝ} (hA : A.PosDef) {t : ℝ} (ht : 0 < t) :
    ∃ β : ℝ, 0 ≤ β ∧ ∀ ⦃n : ℕ⦄, 1 ≤ n → ∀ a : Fin n → Fin k → ℕ, IsAdmissible a →
      Real.exp (t * A.trace / (3 * (maxCoord a : ℝ) ^ 2 * (n : ℝ))) ≤ 1 + β / (n : ℝ) := by
  have hne : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp hk
  have htr_pos : 0 < A.trace := by
    classical
    rw [hA.isHermitian.trace_eq_sum_eigenvalues]
    exact Finset.sum_pos (fun i _ ↦ hA.eigenvalues_pos i) Finset.univ_nonempty
  exact ⟨t * A.trace / 3 * Real.exp (t * A.trace / 3), by positivity,
    fun _ hn _ ha ↦ exp_lattice_trace_correction_le hk hn hA ht ha⟩

/-! ### 3. General quadratic-form lower bound on `maxCoord` and `minMaxCoord` -/

/-- Matrix-square-root transformed normalised vector $z_i = A^{1/2} u_i$ in
`EuclideanSpace ℝ (Fin k)`. -/
noncomputable def sqrtNormalisedVec {n k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ)
    (a : Fin n → Fin k → ℕ) (i : Fin n) : EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 (CFC.sqrt A *ᵥ (normalisedVec a i).ofLp)

/-- Unapplied definitional equation for `sqrtNormalisedVec`. -/
theorem sqrtNormalisedVec_def {n k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ)
    (a : Fin n → Fin k → ℕ) :
    sqrtNormalisedVec A a = fun i ↦ WithLp.toLp 2 (CFC.sqrt A *ᵥ (normalisedVec a i).ofLp) := by
  ext i; rw [sqrtNormalisedVec]

/-- Underlying-vector evaluation of `sqrtNormalisedVec A a i`. -/
@[simp, grind =] theorem sqrtNormalisedVec_apply {n k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ)
    (a : Fin n → Fin k → ℕ) (i : Fin n) :
    (sqrtNormalisedVec A a i).ofLp = CFC.sqrt A *ᵥ (normalisedVec a i).ofLp := by
  rw [sqrtNormalisedVec]

private lemma norm_sq_sqrt_mulVec {k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ} (hA : A.PosSemidef)
    (x : Fin k → ℝ) :
    ‖(WithLp.toLp 2 (CFC.sqrt A *ᵥ x) : EuclideanSpace ℝ (Fin k))‖ ^ 2 = x ⬝ᵥ (A *ᵥ x) := by
  have hsymm : (CFC.sqrt A)ᵀ = CFC.sqrt A := by
    have hh := (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg A)).isHermitian
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hh.eq
  have hsq : CFC.sqrt A * CFC.sqrt A = A := CFC.sqrt_mul_sqrt_self A hA.nonneg
  have hsum : ‖(WithLp.toLp 2 (CFC.sqrt A *ᵥ x) : EuclideanSpace ℝ (Fin k))‖ ^ 2 =
      (CFC.sqrt A *ᵥ x) ⬝ᵥ (CFC.sqrt A *ᵥ x) := by
    rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, Real.norm_eq_abs, sq]
  rw [hsum]
  conv_lhs => arg 1; rw [← Matrix.vecMul_transpose, hsymm]
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hsq, ← Matrix.dotProduct_mulVec]

/-- For positive semidefinite `A`, `‖sqrtNormalisedVec A a i‖ ^ 2` equals the quadratic form
`(normalisedVec a i).ofLp ⬝ᵥ (A *ᵥ (normalisedVec a i).ofLp)`. -/
theorem norm_sq_sqrtNormalisedVec {n k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ} (hA : A.PosSemidef)
    (a : Fin n → Fin k → ℕ) (i : Fin n) :
    ‖sqrtNormalisedVec A a i‖ ^ 2 =
      (normalisedVec a i).ofLp ⬝ᵥ (A *ᵥ (normalisedVec a i).ofLp) := by
  rw [sqrtNormalisedVec_def]; exact norm_sq_sqrt_mulVec hA (normalisedVec a i).ofLp

/-- When `A` is positive semidefinite and `1 ≤ maxCoord a`, every transformed vector
`sqrtNormalisedVec A a i` satisfies `‖sqrtNormalisedVec A a i‖ ^ 2 ≤ cubeQuadMax A`. -/
theorem norm_sq_sqrtNormalisedVec_le_cubeQuadMax {n k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ}
    (hA : A.PosSemidef) {a : Fin n → Fin k → ℕ} (hM : 1 ≤ maxCoord a) (i : Fin n) :
    ‖sqrtNormalisedVec A a i‖ ^ 2 ≤ cubeQuadMax A := by
  rw [norm_sq_sqrtNormalisedVec hA]
  exact quadForm_le_cubeQuadMax A (normalisedVec_mem_unitCube hM i)

/-- Identity expressing the quadratic form $Y(S)^{\mathsf T} A Y(S)$ as the squared Euclidean norm
$\left\|\frac{1}{\sqrt{n}}\sum_{i=1}^n r_i(S) z_i\right\|_2^2$ for $z_i = A^{1/2} u_i$. -/
theorem quadForm_normalisedSubsetSum_eq_norm_sq {n k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ}
    (hA : A.PosSemidef) (a : Fin n → Fin k → ℕ) (S : Finset (Fin n)) :
    (normalisedSubsetSum a S).ofLp ⬝ᵥ (A *ᵥ (normalisedSubsetSum a S).ofLp) =
      ‖((Real.sqrt (n : ℝ))⁻¹) •
        ∑ i : Fin n, signIndicator S i • sqrtNormalisedVec A a i‖ ^ 2 := by
  have hlin : ((Real.sqrt (n : ℝ))⁻¹) • ∑ i : Fin n, signIndicator S i • sqrtNormalisedVec A a i =
      WithLp.toLp 2 (CFC.sqrt A *ᵥ (normalisedSubsetSum a S).ofLp) := by
    ext j
    have hlhs : (((Real.sqrt (n : ℝ))⁻¹) •
        ∑ i : Fin n, signIndicator S i • sqrtNormalisedVec A a i) j = (Real.sqrt (n : ℝ))⁻¹ *
          ∑ i : Fin n, signIndicator S i *
            ∑ l : Fin k, CFC.sqrt A j l * ((maxCoord a : ℝ)⁻¹ * (a i l : ℝ)) := by
      simp [PiLp.smul_apply, Matrix.mulVec, dotProduct]
    have hrhs : (WithLp.toLp 2 (CFC.sqrt A *ᵥ (normalisedSubsetSum a S).ofLp) :
        EuclideanSpace ℝ (Fin k)) j = ∑ l : Fin k, CFC.sqrt A j l * ((Real.sqrt (n : ℝ))⁻¹ *
          ∑ i : Fin n, signIndicator S i * ((maxCoord a : ℝ)⁻¹ * (a i l : ℝ))) := by
      simp [Matrix.mulVec, dotProduct]
    rw [hlhs, hrhs, Finset.mul_sum]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hlin, norm_sq_sqrt_mulVec hA]

/-- Representation of `gaussianKernelExpectation a A t` as an expectation over the `n`-fold
product Rademacher measure applied to `sqrtNormalisedVec A a`. -/
theorem gaussianKernelExpectation_eq_pi_rademacher {n k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ}
    (hA : A.PosSemidef) (a : Fin n → Fin k → ℕ) (t : ℝ) :
    gaussianKernelExpectation a A t = ∫ r : Fin n → ℝ,
      Real.exp (-t * ‖((Real.sqrt (n : ℝ))⁻¹) • ∑ i : Fin n, r i • sqrtNormalisedVec A a i‖ ^ 2)
      ∂Measure.pi (fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure) := by
  rw [integral_pi_rademacher_eq_sum_signIndicator, gaussianKernelExpectation_def]
  congr 1; exact Finset.sum_congr rfl fun S _ ↦ by rw [quadForm_normalisedSubsetSum_eq_norm_sq hA]

/-- Covariance-retaining Gaussian-kernel lower bound on `gaussianKernelExpectation a A t` with
explicit uniform $O_{A, k, t}(n^{-1})$ error term, valid even when the empirical Gram matrix is
singular. -/
theorem gaussianKernelExpectation_ge_det {n k : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n)
    {A : Matrix (Fin k) (Fin k) ℝ} (hA : A.PosDef) {t : ℝ} (ht : 0 < t)
    {a : Fin n → Fin k → ℕ} (ha : IsAdmissible a) :
    ((1 + (2 * t) • ProbabilityTheory.empiricalGramMatrix (sqrtNormalisedVec A a)).det) ^
        (-1 / 2 : ℝ) -
      129 * t ^ 2 * cubeQuadMax A ^ 2 * (k : ℝ) * ((k : ℝ) + 2) / (n : ℝ) ≤
        gaussianKernelExpectation a A t := by
  rw [gaussianKernelExpectation_eq_pi_rademacher hA.posSemidef]
  exact ProbabilityTheory.integral_pi_rademacher_exp_neg_mul_norm_sq_ge_det hk hn
    (cubeQuadMax_pos hk hA) ht
    (fun i ↦ norm_sq_sqrtNormalisedVec_le_cubeQuadMax hA.posSemidef (one_le_maxCoord hk hn ha) i)

/-- Explicit non-asymptotic quadratic-form lower bound on `gaussianKernelExpectation a A t`:
$$Q_t \ge \left(1 + \frac{2 t b_A}{k}\right)^{-k/2} - \frac{129\, t^2 b_A^2 k(k+2)}{n}.$$ -/
theorem gaussianKernelExpectation_ge_quadForm {n k : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n)
    {A : Matrix (Fin k) (Fin k) ℝ} (hA : A.PosDef) {t : ℝ} (ht : 0 < t)
    {a : Fin n → Fin k → ℕ} (ha : IsAdmissible a) :
    (1 + 2 * t * cubeQuadMax A / (k : ℝ)) ^ (-(k : ℝ) / 2) -
        129 * t ^ 2 * cubeQuadMax A ^ 2 * (k : ℝ) * ((k : ℝ) + 2) / (n : ℝ) ≤
      gaussianKernelExpectation a A t := by
  rw [gaussianKernelExpectation_eq_pi_rademacher hA.posSemidef]
  exact ProbabilityTheory.integral_pi_rademacher_exp_neg_mul_norm_sq_ge hk hn
    (cubeQuadMax_pos hk hA) ht
    (fun i ↦ norm_sq_sqrtNormalisedVec_le_cubeQuadMax hA.posSemidef (one_le_maxCoord hk hn ha) i)

/-- Finite-parameter scaling function
$F_A(t) = 2\sqrt{t/\pi}\,(\det A)^{1/(2k)}\,(1 + 2 t b_A / k)^{-1/2}$. -/
noncomputable def quadFormScaleFn {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (t : ℝ) : ℝ :=
  2 * Real.sqrt (t / Real.pi) * A.det ^ (1 / (2 * (k : ℝ))) *
    (1 + 2 * t * cubeQuadMax A / (k : ℝ)) ^ (-1 / 2 : ℝ)

/-- Unapplied definitional equation for `quadFormScaleFn`. -/
theorem quadFormScaleFn_def {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) :
    quadFormScaleFn A = fun t ↦ 2 * Real.sqrt (t / Real.pi) * A.det ^ (1 / (2 * (k : ℝ))) *
      (1 + 2 * t * cubeQuadMax A / (k : ℝ)) ^ (-1 / 2 : ℝ) := by ext t; rw [quadFormScaleFn]

/-- Evaluation of `quadFormScaleFn A t`. -/
@[simp, grind =] theorem quadFormScaleFn_apply {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (t : ℝ) :
    quadFormScaleFn A t = 2 * Real.sqrt (t / Real.pi) * A.det ^ (1 / (2 * (k : ℝ))) *
      (1 + 2 * t * cubeQuadMax A / (k : ℝ)) ^ (-1 / 2 : ℝ) := by rw [quadFormScaleFn]

/-- For `1 ≤ k`, positive definite `A`, and `0 < t`, `quadFormScaleFn A t` is positive. -/
theorem quadFormScaleFn_pos {k : ℕ} (hk : 1 ≤ k) {A : Matrix (Fin k) (Fin k) ℝ} (hA : A.PosDef)
    {t : ℝ} (ht : 0 < t) : 0 < quadFormScaleFn A t := by
  have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have hb_pos : 0 < cubeQuadMax A := cubeQuadMax_pos hk hA
  rw [quadFormScaleFn_apply]
  exact mul_pos (mul_pos (mul_pos zero_lt_two (Real.sqrt_pos.mpr (div_pos ht Real.pi_pos)))
    (Real.rpow_pos_of_pos hA.det_pos _)) (Real.rpow_pos_of_pos (by positivity) _)

/-- As $t \to \infty$, `quadFormScaleFn A t` converges to `quadFormConst A`. -/
theorem tendsto_quadFormScaleFn_atTop {k : ℕ} (hk : 1 ≤ k) {A : Matrix (Fin k) (Fin k) ℝ}
    (hA : A.PosDef) :
    Filter.Tendsto (quadFormScaleFn A) Filter.atTop (nhds (quadFormConst A)) := by
  have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have hb_pos : 0 < cubeQuadMax A := cubeQuadMax_pos hk hA
  let c : ℝ := 2 / Real.sqrt Real.pi * A.det ^ (1 / (2 * (k : ℝ)))
  have hev : quadFormScaleFn A =ᶠ[Filter.atTop]
      fun t : ℝ ↦ c * (t⁻¹ + 2 * cubeQuadMax A / (k : ℝ)) ^ (-1 / 2 : ℝ) := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
    have hfac : 1 + 2 * t * cubeQuadMax A / (k : ℝ) =
        t * (t⁻¹ + 2 * cubeQuadMax A / (k : ℝ)) := by field_simp [ht.ne', hk_pos.ne']
    have htrpow : t ^ (-1 / 2 : ℝ) = (Real.sqrt t)⁻¹ := by
      rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.rpow_neg ht.le, ← Real.sqrt_eq_rpow]
    rw [quadFormScaleFn_apply, Real.sqrt_div ht.le, hfac, Real.mul_rpow ht.le (by positivity),
      htrpow]
    dsimp [c]; field_simp [(Real.sqrt_pos.mpr ht).ne', (Real.sqrt_pos.mpr Real.pi_pos).ne']
  have hlim_val : c * (0 + 2 * cubeQuadMax A / (k : ℝ)) ^ (-1 / 2 : ℝ) = quadFormConst A := by
    rw [zero_add, show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.rpow_neg (by positivity),
      ← Real.sqrt_eq_rpow, Real.sqrt_div (by positivity : 0 ≤ 2 * cubeQuadMax A),
      Real.sqrt_mul zero_le_two]
    dsimp [c]
    rw [quadFormConst_def, Real.sqrt_div (by positivity : 0 ≤ 2 * (k : ℝ)),
      Real.sqrt_mul zero_le_two]
    field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne', (Real.sqrt_pos.mpr Real.pi_pos).ne',
      (Real.sqrt_pos.mpr hk_pos).ne', (Real.sqrt_pos.mpr hb_pos).ne']
    rw [Real.sq_sqrt zero_le_two, mul_comm]
  rw [← hlim_val]
  exact Filter.Tendsto.congr' hev.symm (Filter.Tendsto.const_mul c
    ((tendsto_inv_atTop_zero.add tendsto_const_nhds).rpow_const
      (Or.inl (by linarith [div_pos (mul_pos zero_lt_two hb_pos) hk_pos]))))

/-- Explicit finite-`n` lower bound on the normalised ratio $R_n = M(\Sigma)\sqrt{n}/2^{n/k}$ in
terms of `quadFormScaleFn A t` and constants $\alpha_t, \beta_t \ge 0$ depending only on
`A`, `k`, and `t`. -/
theorem exists_consts_normalisedRatio_ge_quadFormScaleFn {k : ℕ} (hk : 1 ≤ k)
    {A : Matrix (Fin k) (Fin k) ℝ} (hA : A.PosDef) {t : ℝ} (ht : 0 < t) :
    ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ ∀ ⦃n : ℕ⦄, 1 ≤ n → α ≤ (n : ℝ) →
      ∀ a : Fin n → Fin k → ℕ, IsAdmissible a →
        quadFormScaleFn A t * ((1 - α / (n : ℝ)) / (1 + β / (n : ℝ))) ^ (1 / (k : ℝ)) ≤
          (maxCoord a : ℝ) * Real.sqrt (n : ℝ) / (2 : ℝ) ^ ((n : ℝ) / (k : ℝ)) := by
  have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have hb_pos : 0 < cubeQuadMax A := cubeQuadMax_pos hk hA
  have hdet_pos : 0 < A.det := hA.det_pos
  obtain ⟨β, hβ0, hβ_bound⟩ := exists_const_exp_lattice_trace_correction_le hk hA ht
  let L : ℝ := (1 + 2 * t * cubeQuadMax A / (k : ℝ)) ^ (-(k : ℝ) / 2)
  let c : ℝ := 129 * t ^ 2 * cubeQuadMax A ^ 2 * (k : ℝ) * ((k : ℝ) + 2)
  have hL_pos : 0 < L := Real.rpow_pos_of_pos (by positivity) _
  let α : ℝ := c / L
  refine ⟨α, β, by dsimp [α, c]; positivity, hβ0, fun n hn hαn a ha ↦ ?_⟩
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  let R : ℝ := (maxCoord a : ℝ) * Real.sqrt (n : ℝ) / (2 : ℝ) ^ ((n : ℝ) / (k : ℝ))
  have hR_nonneg : 0 ≤ R := by dsimp [R]; positivity
  have hRk : ((2 : ℝ) ^ n)⁻¹ * ((maxCoord a : ℝ) * Real.sqrt (n : ℝ) / 2) ^ k = (R / 2) ^ k := by
    have h2pow : ((2 : ℝ) ^ ((n : ℝ) / (k : ℝ))) ^ k = (2 : ℝ) ^ n := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, div_mul_cancel₀ _ hk_pos.ne',
        Real.rpow_natCast]
    have hR2 : R / 2 = ((maxCoord a : ℝ) * Real.sqrt (n : ℝ) / 2) /
        (2 : ℝ) ^ ((n : ℝ) / (k : ℝ)) := by dsimp [R]; ring
    rw [hR2, div_pow _ ((2 : ℝ) ^ ((n : ℝ) / (k : ℝ))) k, h2pow]; ring
  let K : ℝ := (Real.pi / t) ^ ((k : ℝ) / 2) / Real.sqrt A.det
  have hK_pos : 0 < K :=
    div_pos (Real.rpow_pos_of_pos (div_pos Real.pi_pos ht) _) (Real.sqrt_pos.mpr hdet_pos)
  have h1β_pos : 0 < 1 + β / (n : ℝ) := by positivity
  have h1α_nonneg : 0 ≤ 1 - α / (n : ℝ) := sub_nonneg.mpr ((div_le_one hn_pos).mpr hαn)
  have hineq_Qt : L * (1 - α / (n : ℝ)) ≤ (1 + β / (n : ℝ)) * (R / 2) ^ k * K := by
    calc L * (1 - α / (n : ℝ)) = L - c / (n : ℝ) := by
          dsimp [α]; field_simp [hL_pos.ne', hn_pos.ne']
      _ ≤ gaussianKernelExpectation a A t := gaussianKernelExpectation_ge_quadForm hk hn hA ht ha
      _ ≤ Real.exp (t * A.trace / (3 * (maxCoord a : ℝ) ^ 2 * (n : ℝ))) *
            (((2 : ℝ) ^ n)⁻¹ * ((maxCoord a : ℝ) * Real.sqrt (n : ℝ) / 2) ^ k) * K := by
          simpa only [mul_assoc, K] using gaussianKernelExpectation_le_geometric hk hn hA ht ha
      _ ≤ (1 + β / (n : ℝ)) * (R / 2) ^ k * K := by
          rw [hRk]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hβ_bound hn a ha)
            (pow_nonneg (div_nonneg hR_nonneg zero_le_two) k)) hK_pos.le
  have hRk_ge : (L / K) * ((1 - α / (n : ℝ)) / (1 + β / (n : ℝ))) ≤ (R / 2) ^ k := by
    rw [div_mul_div_comm, div_le_iff₀ (mul_pos hK_pos h1β_pos)]; linarith
  have hroot := Real.rpow_le_rpow (by positivity) hRk_ge (by positivity : 0 ≤ 1 / (k : ℝ))
  have hrhs_root : (((R / 2) ^ k) : ℝ) ^ (1 / (k : ℝ)) = R / 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg hR_nonneg zero_le_two),
      mul_one_div_cancel hk_pos.ne', Real.rpow_one]
  have hlhs_fac : 2 * (L / K) ^ (1 / (k : ℝ)) = quadFormScaleFn A t := by
    have hLK : L / K = (t / Real.pi) ^ ((k : ℝ) / 2) * Real.sqrt A.det *
        (1 + 2 * t * cubeQuadMax A / (k : ℝ)) ^ (-(k : ℝ) / 2) := by
      dsimp [L, K]
      have hinv_pi : ((Real.pi / t) ^ ((k : ℝ) / 2))⁻¹ = (t / Real.pi) ^ ((k : ℝ) / 2) := by
        rw [← Real.inv_rpow (by positivity), inv_div]
      rw [div_div_eq_mul_div, div_eq_mul_inv, hinv_pi]; ring
    rw [hLK, Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (Real.sqrt_nonneg _), ← Real.rpow_mul (by positivity),
      show ((k : ℝ) / 2) * (1 / (k : ℝ)) = (1 / 2 : ℝ) by field_simp [hk_pos.ne'],
      ← Real.sqrt_eq_rpow, Real.sqrt_eq_rpow A.det, ← Real.rpow_mul hdet_pos.le,
      show (1 / 2 : ℝ) * (1 / (k : ℝ)) = 1 / (2 * (k : ℝ)) by ring,
      ← Real.rpow_mul (by positivity),
      show (-(k : ℝ) / 2) * (1 / (k : ℝ)) = (-1 / 2 : ℝ) by field_simp [hk_pos.ne'],
      quadFormScaleFn_apply]
    ring
  rw [Real.mul_rpow (div_nonneg hL_pos.le hK_pos.le) (div_nonneg h1α_nonneg h1β_pos.le),
    hrhs_root] at hroot
  have hmul2 := mul_le_mul_of_nonneg_left hroot zero_le_two
  rwa [← mul_assoc, hlhs_fac, mul_div_cancel₀ _ two_ne_zero] at hmul2

/-- Uniform asymptotic quadratic-form lower bound on `maxCoord a`: for every `1 ≤ k`, positive
definite `A`, and `δ > 0`, there exists a threshold `n₀` depending only on `A`, `k`, and `δ` such
that $(C(A) - \delta)\,2^{n/k}/\sqrt{n} \le M(\Sigma)$ for all `n ≥ n₀` and all admissible
sequences of length `n`. -/
theorem exists_nat_maxCoord_ge_quadFormConst_sub {k : ℕ} (hk : 1 ≤ k)
    {A : Matrix (Fin k) (Fin k) ℝ} (hA : A.PosDef) {δ : ℝ} (hδ : 0 < δ) :
    ∃ n₀ : ℕ, ∀ ⦃n : ℕ⦄, n₀ ≤ n → ∀ a : Fin n → Fin k → ℕ, IsAdmissible a →
      (quadFormConst A - δ) * (2 : ℝ) ^ ((n : ℝ) / (k : ℝ)) / Real.sqrt (n : ℝ) ≤
        (maxCoord a : ℝ) := by
  obtain ⟨t, ht_ge, ht_pos⟩ := (((tendsto_quadFormScaleFn_atTop hk hA).eventually
    (Ioi_mem_nhds (sub_lt_self (quadFormConst A) (half_pos hδ)))).and
    (Filter.eventually_gt_atTop (0 : ℝ))).exists
  obtain ⟨α, β, _, _, hR_bound⟩ := exists_consts_normalisedRatio_ge_quadFormScaleFn hk hA ht_pos
  have hα_lim : Filter.Tendsto (fun n : ℕ ↦ α / (n : ℝ)) Filter.atTop (nhds 0) := by
    simpa using tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hβ_lim : Filter.Tendsto (fun n : ℕ ↦ β / (n : ℝ)) Filter.atTop (nhds 0) := by
    simpa using tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hrat : Filter.Tendsto (fun n : ℕ ↦ (1 - α / (n : ℝ)) / (1 + β / (n : ℝ)))
      Filter.atTop (nhds ((1 - 0) / (1 + 0))) :=
    (tendsto_const_nhds.sub hα_lim).div (tendsto_const_nhds.add hβ_lim) (by norm_num)
  have hseq_lim : Filter.Tendsto (fun n : ℕ ↦ quadFormScaleFn A t *
      ((1 - α / (n : ℝ)) / (1 + β / (n : ℝ))) ^ (1 / (k : ℝ)))
      Filter.atTop (nhds (quadFormScaleFn A t)) := by
    simpa using (hrat.rpow_const (Or.inl (by norm_num))).const_mul (quadFormScaleFn A t)
  have hn_ev := (hseq_lim.eventually
    (Ioi_mem_nhds (sub_lt_self (quadFormScaleFn A t) (half_pos hδ)))).and
    ((Filter.eventually_ge_atTop (1 : ℕ)).and
      (tendsto_natCast_atTop_atTop.eventually (Filter.eventually_ge_atTop α)))
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.mp hn_ev
  refine ⟨n₀, fun n hn a ha ↦ ?_⟩
  obtain ⟨hseq_gt, hn1, hαn⟩ := hn₀ n hn
  have hle_R : quadFormConst A - δ ≤
      (maxCoord a : ℝ) * Real.sqrt (n : ℝ) / (2 : ℝ) ^ ((n : ℝ) / (k : ℝ)) :=
    (by linarith [Set.mem_Ioi.mp ht_ge, Set.mem_Ioi.mp hseq_gt] :
      quadFormConst A - δ ≤ _).trans (hR_bound hn1 hαn a ha)
  have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn1)
  rw [div_le_iff₀ hsq_pos]
  rwa [le_div_iff₀ (Real.rpow_pos_of_pos zero_lt_two _)] at hle_R

/-- Uniform $o(1)$ error-sequence formulation of the general quadratic-form lower bound: there
exists `err : ℕ → ℝ` depending only on `A`, `k`, and `n` with `err n → 0` as `n → ∞` such that
$(C(A) - \mathrm{err}(n))\,2^{n/k}/\sqrt{n} \le M(\Sigma)$ for all `n ≥ 1` and all admissible
sequences `a`. -/
theorem exists_tendsto_zero_maxCoord_ge_quadFormConst {k : ℕ} (hk : 1 ≤ k)
    {A : Matrix (Fin k) (Fin k) ℝ} (hA : A.PosDef) :
    ∃ err : ℕ → ℝ, Filter.Tendsto err Filter.atTop (nhds 0) ∧
      ∀ ⦃n : ℕ⦄, 1 ≤ n → ∀ a : Fin n → Fin k → ℕ, IsAdmissible a →
        (quadFormConst A - err n) * (2 : ℝ) ^ ((n : ℝ) / (k : ℝ)) / Real.sqrt (n : ℝ) ≤
          (maxCoord a : ℝ) := by
  let Rmin : ℕ → ℝ := fun n ↦
    (minMaxCoord k n : ℝ) * Real.sqrt (n : ℝ) / (2 : ℝ) ^ ((n : ℝ) / (k : ℝ))
  let err : ℕ → ℝ := fun n ↦ max 0 (quadFormConst A - Rmin n)
  refine ⟨err, tendsto_order.mpr ⟨fun b hb ↦ Filter.Eventually.of_forall fun _ ↦
    hb.trans_le (le_max_left _ _), fun δ hδ ↦ ?_⟩, fun n hn a ha ↦ ?_⟩
  · obtain ⟨n₀, hn₀⟩ := exists_nat_maxCoord_ge_quadFormConst_sub hk hA (half_pos hδ)
    refine Filter.eventually_atTop.mpr ⟨max n₀ 1, fun n hn ↦ ?_⟩
    have hn_ge1 : 1 ≤ n := (le_max_right n₀ 1).trans hn
    obtain ⟨a₀, ha₀, hmin⟩ := exists_isAdmissible_maxCoord_eq_minMaxCoord hk n
    have hbound := hmin ▸ hn₀ ((le_max_left n₀ 1).trans hn) a₀ ha₀
    have hRmin_ge : quadFormConst A - δ / 2 ≤ Rmin n := by
      dsimp [Rmin]; rw [le_div_iff₀ (Real.rpow_pos_of_pos zero_lt_two _)]
      rwa [div_le_iff₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn_ge1))] at hbound
    exact max_lt hδ (by linarith)
  · have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
    have h2_pos : 0 < (2 : ℝ) ^ ((n : ℝ) / (k : ℝ)) := Real.rpow_pos_of_pos zero_lt_two _
    have hsub : quadFormConst A - err n ≤ Rmin n := by
      dsimp [err]; linarith [le_max_right (0 : ℝ) (quadFormConst A - Rmin n)]
    calc (quadFormConst A - err n) * (2 : ℝ) ^ ((n : ℝ) / (k : ℝ)) / Real.sqrt (n : ℝ)
        ≤ Rmin n * (2 : ℝ) ^ ((n : ℝ) / (k : ℝ)) / Real.sqrt (n : ℝ) := by gcongr
      _ = (minMaxCoord k n : ℝ) := by dsimp [Rmin]; field_simp [hsq_pos.ne', h2_pos.ne']
      _ ≤ (maxCoord a : ℝ) := Nat.cast_le.mpr (minMaxCoord_le_maxCoord ha)

/-- Threshold lower bound for `minMaxCoord k n` associated to positive definite `A`. -/
theorem exists_nat_minMaxCoord_ge_quadFormConst_sub {k : ℕ} (hk : 1 ≤ k)
    {A : Matrix (Fin k) (Fin k) ℝ} (hA : A.PosDef) {δ : ℝ} (hδ : 0 < δ) :
    ∃ n₀ : ℕ, ∀ ⦃n : ℕ⦄, n₀ ≤ n →
      (quadFormConst A - δ) * (2 : ℝ) ^ ((n : ℝ) / (k : ℝ)) / Real.sqrt (n : ℝ) ≤
        (minMaxCoord k n : ℝ) := by
  obtain ⟨n₀, hn₀⟩ := exists_nat_maxCoord_ge_quadFormConst_sub hk hA hδ
  exact ⟨n₀, fun n hn ↦ let ⟨a, ha, h_eq⟩ := exists_isAdmissible_maxCoord_eq_minMaxCoord hk n
    h_eq ▸ hn₀ hn a ha⟩

/-- Uniform $o(1)$ error-sequence lower bound for `minMaxCoord k n` associated to `A`. -/
theorem exists_tendsto_zero_minMaxCoord_ge_quadFormConst {k : ℕ} (hk : 1 ≤ k)
    {A : Matrix (Fin k) (Fin k) ℝ} (hA : A.PosDef) :
    ∃ err : ℕ → ℝ, Filter.Tendsto err Filter.atTop (nhds 0) ∧ ∀ ⦃n : ℕ⦄, 1 ≤ n →
      (quadFormConst A - err n) * (2 : ℝ) ^ ((n : ℝ) / (k : ℝ)) / Real.sqrt (n : ℝ) ≤
        (minMaxCoord k n : ℝ) := by
  obtain ⟨err, herr, hbound⟩ := exists_tendsto_zero_maxCoord_ge_quadFormConst hk hA
  exact ⟨err, herr, fun n hn ↦
    let ⟨a, ha, h_eq⟩ := exists_isAdmissible_maxCoord_eq_minMaxCoord hk n
    h_eq ▸ hbound hn a ha⟩

/-! ### 4. Main theorem (`gaussianBoundConst k`) and two-sided `minMaxCoord` bounds -/

/-- Main asymptotic lower bound in uniform `δ`-`n₀` form: for every `1 ≤ k` and `δ > 0`, there
exists `n₀` depending only on `k` and `δ` with $(C_k - \delta)\,2^{n/k}/\sqrt{n} \le M(\Sigma)$
for all `n ≥ n₀` and all admissible sequences of length `n` in $\mathbb N^k$. -/
theorem exists_nat_maxCoord_ge_gaussianBoundConst_sub {k : ℕ} (hk : 1 ≤ k) {δ : ℝ} (hδ : 0 < δ) :
    ∃ n₀ : ℕ, ∀ ⦃n : ℕ⦄, n₀ ≤ n → ∀ a : Fin n → Fin k → ℕ, IsAdmissible a →
      (gaussianBoundConst k - δ) * (2 : ℝ) ^ ((n : ℝ) / (k : ℝ)) / Real.sqrt (n : ℝ) ≤
        (maxCoord a : ℝ) :=
  quadFormConst_optimalMatrix hk ▸
    exists_nat_maxCoord_ge_quadFormConst_sub hk (optimalMatrix_posDef k) hδ

/-- Main asymptotic lower bound in uniform $o(1)$ error-sequence form: for every `1 ≤ k`, there
exists `err : ℕ → ℝ` depending only on `k` and `n` with `err n → 0` as `n → ∞` such that
$(C_k - \mathrm{err}(n))\,2^{n/k}/\sqrt{n} \le M(\Sigma)$ for all `n ≥ 1` and all admissible
sequences `a`. -/
theorem exists_tendsto_zero_maxCoord_ge_gaussianBoundConst {k : ℕ} (hk : 1 ≤ k) :
    ∃ err : ℕ → ℝ, Filter.Tendsto err Filter.atTop (nhds 0) ∧
      ∀ ⦃n : ℕ⦄, 1 ≤ n → ∀ a : Fin n → Fin k → ℕ, IsAdmissible a →
        (gaussianBoundConst k - err n) * (2 : ℝ) ^ ((n : ℝ) / (k : ℝ)) / Real.sqrt (n : ℝ) ≤
          (maxCoord a : ℝ) :=
  quadFormConst_optimalMatrix hk ▸
    exists_tendsto_zero_maxCoord_ge_quadFormConst hk (optimalMatrix_posDef k)

/-- Main asymptotic lower bound for $m_k(n)$ in `δ`-`n₀` threshold form. -/
theorem exists_nat_minMaxCoord_ge_gaussianBoundConst_sub {k : ℕ} (hk : 1 ≤ k) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ n₀ : ℕ, ∀ ⦃n : ℕ⦄, n₀ ≤ n →
      (gaussianBoundConst k - δ) * (2 : ℝ) ^ ((n : ℝ) / (k : ℝ)) / Real.sqrt (n : ℝ) ≤
        (minMaxCoord k n : ℝ) :=
  quadFormConst_optimalMatrix hk ▸
    exists_nat_minMaxCoord_ge_quadFormConst_sub hk (optimalMatrix_posDef k) hδ

/-- Main asymptotic lower bound for $m_k(n)$ in $o(1)$ error-sequence form. -/
theorem exists_tendsto_zero_minMaxCoord_ge_gaussianBoundConst {k : ℕ} (hk : 1 ≤ k) :
    ∃ err : ℕ → ℝ, Filter.Tendsto err Filter.atTop (nhds 0) ∧ ∀ ⦃n : ℕ⦄, 1 ≤ n →
      (gaussianBoundConst k - err n) * (2 : ℝ) ^ ((n : ℝ) / (k : ℝ)) / Real.sqrt (n : ℝ) ≤
        (minMaxCoord k n : ℝ) :=
  quadFormConst_optimalMatrix hk ▸
    exists_tendsto_zero_minMaxCoord_ge_quadFormConst hk (optimalMatrix_posDef k)

/-- Concluding two-sided asymptotic bounds on $m_k(n)$: for every `1 ≤ k`, there exists
`err : ℕ → ℝ` tending to `0` such that for all `n ≥ 1`,
$$(C_k - \mathrm{err}(n))\,\frac{2^{n/k}}{\sqrt{n}} \le m_k(n) \le 2^{\lceil n/k\rceil - 1}.$$ -/
theorem exists_tendsto_zero_minMaxCoord_sandwich {k : ℕ} (hk : 1 ≤ k) :
    ∃ err : ℕ → ℝ, Filter.Tendsto err Filter.atTop (nhds 0) ∧ ∀ ⦃n : ℕ⦄, 1 ≤ n →
      (gaussianBoundConst k - err n) * (2 : ℝ) ^ ((n : ℝ) / (k : ℝ)) / Real.sqrt (n : ℝ) ≤
          (minMaxCoord k n : ℝ) ∧
        (minMaxCoord k n : ℝ) ≤ (2 : ℝ) ^ ((⌈(n : ℝ) / (k : ℝ)⌉₊ : ℝ) - 1) := by
  obtain ⟨err, herr, hlow⟩ := exists_tendsto_zero_minMaxCoord_ge_gaussianBoundConst hk
  exact ⟨err, herr, fun _ hn ↦ ⟨hlow hn, minMaxCoord_le_two_rpow_ceil hk hn⟩⟩

/-- Concrete non-vacuity witness in dimension `k = 2` on `axisBinarySeq 2 n`: for sufficiently
large `n`, `axisBinarySeq 2 n` is admissible with strictly positive Gaussian lower bound
$\frac{1}{2}\,2^{n/2}/\sqrt{n} < (\sqrt{2\sqrt{3}/\pi} - 1/10)\,2^{n/2}/\sqrt{n}
  \le 2^{\lfloor(n-1)/2\rfloor}$. -/
theorem axisBinarySeq_two_gaussianBound_witness :
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ ⦃n : ℕ⦄, n₀ ≤ n → IsAdmissible (axisBinarySeq 2 n) ∧
      (1 / 2 : ℝ) * (2 : ℝ) ^ ((n : ℝ) / 2) / Real.sqrt (n : ℝ) <
        (Real.sqrt (2 * Real.sqrt 3 / Real.pi) - 1 / 10) *
          (2 : ℝ) ^ ((n : ℝ) / 2) / Real.sqrt (n : ℝ) ∧
      (Real.sqrt (2 * Real.sqrt 3 / Real.pi) - 1 / 10) *
          (2 : ℝ) ^ ((n : ℝ) / 2) / Real.sqrt (n : ℝ) ≤ ((2 ^ ((n - 1) / 2) : ℕ) : ℝ) := by
  obtain ⟨n₀, hn₀⟩ :=
    exists_nat_maxCoord_ge_gaussianBoundConst_sub (k := 2) (by omega) (δ := 1 / 10) (by norm_num)
  have hc_gt : (3 / 5 : ℝ) < Real.sqrt (2 * Real.sqrt 3 / Real.pi) - 1 / 10 := by
    have h1 : (7 / 10 : ℝ) < Real.sqrt (2 * Real.sqrt 3 / Real.pi) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7 / 10)]
      refine Real.sqrt_lt_sqrt (by positivity) ?_
      have h3 : (17 / 10 : ℝ) < Real.sqrt 3 :=
        (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 17 / 10)) ▸
          Real.sqrt_lt_sqrt (by positivity) (by norm_num)
      rw [lt_div_iff₀ Real.pi_pos]; linarith [Real.pi_lt_four]
    linarith
  refine ⟨max n₀ 1, le_max_right n₀ 1, fun n hn ↦ ?_⟩
  have hn_ge1 : 1 ≤ n := (le_max_right n₀ 1).trans hn
  have hadm : IsAdmissible (axisBinarySeq 2 n) := isAdmissible_axisBinarySeq (by omega)
  have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn_ge1)
  have h2_pos : 0 < (2 : ℝ) ^ ((n : ℝ) / 2) := Real.rpow_pos_of_pos zero_lt_two _
  refine ⟨hadm,
    div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (by linarith) h2_pos) hsq_pos, ?_⟩
  have hmain := hn₀ ((le_max_left n₀ 1).trans hn) (axisBinarySeq 2 n) hadm
  rwa [gaussianBoundConst_two, maxCoord_axisBinarySeq (by omega) hn_ge1, Nat.cast_ofNat] at hmain

end Papers.arxiv_2610_26970
