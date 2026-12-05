module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Tian, "Normalized Orbit Frames and
   Essential Spectrum", arXiv:2609.23804, https://arxiv.org/abs/2609.23804. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.NilfactorGowers.TorusEquidistribution
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import PaperLib.Dynamics.Ergodic.SubadditiveOptimization.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Topology.UrysohnsLemma

/-!
# Circle Haar Measure, Fejér Domination, Arclength Distance, and Weak Compactness

Harmonic-analytic and measure-theoretic foundations on the unit circle `Metric.sphere (0 : ℂ) 1`
and closed unit disk `Metric.closedBall (0 : ℂ) 1` for James Tian, *Normalized Orbit Frames and
Essential Spectrum* (`arXiv:2609.23804`, Sections 3–4):

* Normalized Haar probability measure `haarCircle` on `Metric.sphere (0 : ℂ) 1`, monomial
  orthogonality `integral_pow_mul_conj_pow_haarCircle`, polynomial Parseval identity
  `integral_poly_norm_sq_haarCircle`, and Bessel inequality `tsum_inner_monomial_haarCircle_le`.
* Fejér Cesàro mean domination `measure_le_of_poly_sq_le` (`thm:3-3`, `thm:3-5`): if a finite
  Borel measure `σ` on `Metric.sphere (0 : ℂ) 1` satisfies
  `∫ z, ‖p.eval z‖ ^ 2 ∂σ ≤ B * ∫ z, ‖p.eval z‖ ^ 2 ∂haarCircle` for all polynomials `p`, then
  `σ ≤ ENNReal.ofReal B • haarCircle`.
* Arclength distance `arcDist z w = 2 * Real.arcsin (‖z - w‖ / 2)` on `Metric.sphere (0 : ℂ) 1`,
  triangle inequality `arcDist_triangle`, and arc measure bound `haarCircle_arcBall_le`
  (`prop:4-3`).
* Sequential weak compactness and unique-subsequential-limit convergence on
  `ProbabilityMeasure (Metric.closedBall (0 : ℂ) 1)` (`lem:3-2`, `thm:3-3`, `thm:3-5`).

## Main declarations

* `haarCircle`, `integral_haarCircle_eq`, `integral_pow_mul_conj_pow_haarCircle`,
  `integral_poly_norm_sq_haarCircle`, `tsum_inner_monomial_haarCircle_le`,
  `measure_le_of_poly_sq_le`
* `arcDist`, `arcDist_nonneg`, `arcDist_self`, `arcDist_comm`, `arcDist_le_pi`,
  `norm_sub_le_arcDist`, `arcDist_triangle`, `haarCircle_arcBall_le`
* `diskProbabilityMeasure`, `exists_subseq_tendsto_diskProbabilityMeasure`,
  `tendsto_of_all_subseq_tendsto_diskProbabilityMeasure`

## Source correspondence

From `orbit.tex` (`arXiv:2609.23804`, Sections 3–4):

* Section 3: `haarCircle`,
  `integral_poly_norm_sq_haarCircle`, `tsum_inner_monomial_haarCircle_le`,
  `measure_le_of_poly_sq_le`, `diskProbabilityMeasure`,
  `exists_subseq_tendsto_diskProbabilityMeasure`,
  `tendsto_of_all_subseq_tendsto_diskProbabilityMeasure`.
* Section 4: `arcDist`, `arcDist_triangle`,
  `haarCircle_arcBall_le`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ComplexConjugate ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2609_23804

/-! ### Normalized Haar measure on the unit circle -/

section HaarCircle

/-- Unit-circle parametrization `t ↦ exp(2π i t)`. -/
noncomputable def circleParam (t : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * t * Complex.I)

private lemma continuous_circleParam : Continuous circleParam := by
  unfold circleParam
  fun_prop

private lemma norm_circleParam (t : ℝ) : ‖circleParam t‖ = 1 := by
  unfold circleParam
  have harg : (2 * Real.pi * t : ℂ) * Complex.I = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

private lemma circleParam_mem_sphere (t : ℝ) : circleParam t ∈ Metric.sphere (0 : ℂ) 1 := by
  simp [norm_circleParam t]

private lemma circleParam_periodic (t : ℝ) (k : ℤ) : circleParam (t + (k : ℝ)) = circleParam t := by
  unfold circleParam
  have harg : (2 * Real.pi * ((t + (k : ℝ) : ℝ) : ℂ)) * Complex.I =
      (2 * Real.pi * (t : ℂ)) * Complex.I + (k : ℤ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma circleParam_eq_charExp (t : ℝ) :
    circleParam t = AddCircle.charExp ((t : ℝ) : AddCircle (1 : ℝ)) := by
  unfold circleParam
  rw [AddCircle.charExp_def]
  congr 1
  ring

private noncomputable def thetaOf (z : ℂ) : ℝ :=
  Complex.arg z / (2 * Real.pi)

private lemma measurable_thetaOf : Measurable thetaOf :=
  Complex.measurable_arg.div_const _

private lemma circleParam_thetaOf {z : ℂ} (hz : z ∈ Metric.sphere (0 : ℂ) 1) :
    circleParam (thetaOf z) = z := by
  rw [Metric.mem_sphere, dist_zero_right] at hz
  unfold circleParam thetaOf
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast (mul_ne_zero two_ne_zero Real.pi_ne_zero)
  have harg : (2 * Real.pi * ((Complex.arg z / (2 * Real.pi) : ℝ) : ℂ)) * Complex.I =
      (Complex.arg z : ℂ) * Complex.I := by
    push_cast
    field_simp [hpi]
  rw [harg]
  have hnorm := Complex.norm_mul_exp_arg_mul_I z
  rw [hz, Complex.ofReal_one, one_mul] at hnorm
  exact hnorm

/-- Normalized Haar probability measure `m_𝕋` on the unit circle `Metric.sphere (0 : ℂ) 1`. -/
noncomputable def haarCircle : Measure ℂ :=
  Measure.map circleParam ((volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) 1))

/-- Definitional equation for `haarCircle`. -/
theorem haarCircle_def :
    haarCircle = Measure.map circleParam ((volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) 1)) := by
  unfold haarCircle
  rfl

instance isProbabilityMeasure_haarCircle : IsProbabilityMeasure haarCircle := by
  refine ⟨?_⟩
  rw [haarCircle_def, Measure.map_apply continuous_circleParam.measurable MeasurableSet.univ]
  simp [Real.volume_Ioc]

/-- `haarCircle` vanishes outside `Metric.sphere (0 : ℂ) 1`. -/
theorem haarCircle_sphere_compl : haarCircle (Metric.sphere (0 : ℂ) 1)ᶜ = 0 := by
  rw [haarCircle_def, Measure.map_apply continuous_circleParam.measurable
    Metric.isClosed_sphere.measurableSet.compl]
  have hemp : circleParam ⁻¹' (Metric.sphere (0 : ℂ) 1)ᶜ = ∅ := by
    ext t
    simp only [mem_preimage, mem_compl_iff, mem_empty_iff_false, iff_false, not_not]
    exact circleParam_mem_sphere t
  rw [hemp, measure_empty]

/-- `haarCircle` vanishes outside `Metric.closedBall (0 : ℂ) 1`. -/
theorem haarCircle_closedBall_compl : haarCircle (Metric.closedBall (0 : ℂ) 1)ᶜ = 0 :=
  measure_mono_null (Set.compl_subset_compl.mpr Metric.sphere_subset_closedBall)
    haarCircle_sphere_compl

/-- Integration against `haarCircle` expressed on `Set.Ioc (0 : ℝ) 1`. -/
theorem integral_haarCircle_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℂ → E} (hf : AEStronglyMeasurable f haarCircle) :
    ∫ z, f z ∂haarCircle =
      ∫ t in Set.Ioc (0 : ℝ) 1, f (Complex.exp (2 * Real.pi * t * Complex.I)) :=
  integral_map continuous_circleParam.aemeasurable hf

private lemma starRingEnd_circleParam (t : ℝ) :
    starRingEnd ℂ (circleParam t) = Complex.exp (-(2 * Real.pi * t * Complex.I)) := by
  unfold circleParam
  rw [← Complex.exp_conj]
  congr 1
  simp [map_mul, Complex.conj_ofReal, map_ofNat]

/-- Monomial orthogonality `∫ z^m * conj z^n dm_𝕋 = δ_{m, n}` on `Metric.sphere (0 : ℂ) 1`. -/
theorem integral_pow_mul_conj_pow_haarCircle (m n : ℕ) :
    ∫ z, z ^ m * (starRingEnd ℂ z) ^ n ∂haarCircle = if m = n then 1 else 0 := by
  have hcont : Continuous (fun z : ℂ ↦ z ^ m * (starRingEnd ℂ z) ^ n) := by fun_prop
  rw [integral_haarCircle_eq hcont.aestronglyMeasurable]
  have heq : (fun t : ℝ ↦
      Complex.exp (2 * Real.pi * t * Complex.I) ^ m *
        (starRingEnd ℂ (Complex.exp (2 * Real.pi * t * Complex.I))) ^ n) =
      fun t : ℝ ↦ AddCircle.charExp (((((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * t : ℝ) :
        AddCircle (1 : ℝ)) := by
    ext t
    have hpow1 : (circleParam t) ^ m = Complex.exp ((m : ℕ) * (2 * Real.pi * t * Complex.I)) := by
      unfold circleParam
      rw [← Complex.exp_nat_mul]
    have hpow2 : (starRingEnd ℂ (circleParam t)) ^ n =
        Complex.exp ((n : ℕ) * (-(2 * Real.pi * t * Complex.I))) := by
      rw [starRingEnd_circleParam, ← Complex.exp_nat_mul]
    change (circleParam t) ^ m * (starRingEnd ℂ (circleParam t)) ^ n = _
    rw [hpow1, hpow2, ← Complex.exp_add, ← circleParam_eq_charExp]
    unfold circleParam
    congr 1
    push_cast
    ring
  rw [heq, AddCircle.integral_charExp_int_Ioc ((m : ℤ) - (n : ℤ))]
  have hiff : ((m : ℤ) - (n : ℤ) = 0) ↔ m = n := by omega
  by_cases hmn : m = n
  · simp [hmn]
  · have hne : (m : ℤ) - (n : ℤ) ≠ 0 := fun h ↦ hmn (hiff.mp h)
    simp [hmn, hne]

private lemma integrable_of_continuous_closedBall {μ : Measure ℂ} [IsFiniteMeasure μ]
    (hcl : μ (Metric.closedBall (0 : ℂ) 1)ᶜ = 0) {E : Type*} [NormedAddCommGroup E]
    {f : ℂ → E} (hf : Continuous f) : Integrable f μ := by
  obtain ⟨M, hM⟩ :=
    (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hf.continuousOn
  refine Integrable.of_bound hf.aestronglyMeasurable (max M 0) ?_
  filter_upwards [compl_mem_ae_iff.mpr hcl] with z hz
  rw [compl_compl] at hz
  exact (hM z hz).trans (le_max_left _ _)

private lemma integrable_finset_sum_haarCircle {ι : Type*} (s : Finset ι)
    (f : ι → ℂ → ℂ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Integrable (fun z ↦ ∑ i ∈ s, f i z) haarCircle := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s' ha ih =>
      simp only [Finset.sum_insert ha]
      exact (integrable_of_continuous_closedBall haarCircle_closedBall_compl
        (hf a (Finset.mem_insert_self a s'))).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_haarCircle {ι : Type*} (s : Finset ι)
    (f : ι → ℂ → ℂ) (hf : ∀ i ∈ s, Continuous (f i)) :
    (∫ z, ∑ i ∈ s, f i z ∂haarCircle) = ∑ i ∈ s, ∫ z, f i z ∂haarCircle := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s' ha ih =>
      simp only [Finset.sum_insert ha]
      rw [integral_add
        (integrable_of_continuous_closedBall haarCircle_closedBall_compl
          (hf a (Finset.mem_insert_self a s')))
        (integrable_finset_sum_haarCircle s' f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Parseval identity for complex polynomials on `haarCircle`. -/
theorem integral_poly_norm_sq_haarCircle (p : Polynomial ℂ) :
    ∫ z, ‖p.eval z‖ ^ 2 ∂haarCircle = ∑ n ∈ p.support, ‖p.coeff n‖ ^ 2 := by
  apply Complex.ofReal_injective
  have hint_lhs : ((∫ z, ‖p.eval z‖ ^ 2 ∂haarCircle : ℝ) : ℂ) =
      ∫ z, ((‖p.eval z‖ ^ 2 : ℝ) : ℂ) ∂haarCircle :=
    (integral_ofReal).symm
  rw [hint_lhs, Complex.ofReal_sum]
  have hfn : (fun z : ℂ ↦ ((‖p.eval z‖ ^ 2 : ℝ) : ℂ)) =
      fun z : ℂ ↦ ∑ m ∈ p.support, ∑ n ∈ p.support,
        starRingEnd ℂ (p.coeff m) * p.coeff n * (z ^ n * (starRingEnd ℂ z) ^ m) := by
    ext z
    rw [Complex.ofReal_pow, ← Complex.conj_mul', Polynomial.eval_eq_sum]
    change starRingEnd ℂ (∑ m ∈ p.support, p.coeff m * z ^ m) *
        (∑ n ∈ p.support, p.coeff n * z ^ n) = _
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp only [map_mul, map_pow]
    ring
  rw [hfn, integral_finset_sum_haarCircle p.support _ (fun m _ ↦ by fun_prop)]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [integral_finset_sum_haarCircle p.support _ (fun n _ ↦ by fun_prop)]
  have hterm : ∀ n ∈ p.support,
      (∫ z, starRingEnd ℂ (p.coeff m) * p.coeff n * (z ^ n * (starRingEnd ℂ z) ^ m) ∂haarCircle) =
        if n = m then ((‖p.coeff m‖ ^ 2 : ℝ) : ℂ) else 0 := by
    intro n _
    rw [integral_const_mul, integral_pow_mul_conj_pow_haarCircle n m]
    by_cases hnm : n = m
    · subst hnm
      simp [Complex.conj_mul', Complex.ofReal_pow]
    · simp [hnm]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' p.support m]
  simp [hm]

/-- Bessel inequality on `haarCircle` for the monomial sequence `(z ↦ z ^ n)_{n ≥ 0}`. -/
theorem tsum_inner_monomial_haarCircle_le (f : Lp ℂ 2 haarCircle) :
    Summable (fun n : ℕ ↦ ‖∫ z, (starRingEnd ℂ z) ^ n * (f : ℂ → ℂ) z ∂haarCircle‖ ^ 2) ∧
      (∑' n : ℕ, ‖∫ z, (starRingEnd ℂ z) ^ n * (f : ℂ → ℂ) z ∂haarCircle‖ ^ 2) ≤ ‖f‖ ^ 2 := by
  have hu_mem : ∀ n : ℕ, MemLp (fun z : ℂ ↦ z ^ n) 2 haarCircle := fun n ↦ by
    refine MemLp.of_bound (by fun_prop) 1 ?_
    filter_upwards [compl_mem_ae_iff.mpr haarCircle_sphere_compl] with z hz
    rw [compl_compl, Metric.mem_sphere, dist_zero_right] at hz
    simp [hz]
  let u : ℕ → Lp ℂ 2 haarCircle := fun n ↦ (hu_mem n).toLp _
  have hu_ae : ∀ n : ℕ, (u n : ℂ → ℂ) =ᵐ[haarCircle] fun z : ℂ ↦ z ^ n :=
    fun n ↦ (hu_mem n).coeFn_toLp
  have hu_inner : ∀ (n : ℕ) (g : Lp ℂ 2 haarCircle),
      ⟪u n, g⟫_ℂ = ∫ z, (starRingEnd ℂ z) ^ n * (g : ℂ → ℂ) z ∂haarCircle := by
    intro n g
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hu_ae n] with z hz
    rw [hz, RCLike.inner_apply, map_pow, mul_comm]
  have hu_orth : Orthonormal ℂ u := by
    rw [orthonormal_iff_ite]
    intro m n
    rw [hu_inner m (u n)]
    have hae : (fun z : ℂ ↦ (starRingEnd ℂ z) ^ m * (u n : ℂ → ℂ) z) =ᵐ[haarCircle]
        fun z : ℂ ↦ z ^ n * (starRingEnd ℂ z) ^ m := by
      filter_upwards [hu_ae n] with z hz
      rw [hz, mul_comm]
    rw [integral_congr_ae hae, integral_pow_mul_conj_pow_haarCircle n m]
    by_cases hmn : m = n <;> simp [hmn, eq_comm]
  have hfin : ∀ s : Finset ℕ,
      ∑ n ∈ s, ‖∫ z, (starRingEnd ℂ z) ^ n * (f : ℂ → ℂ) z ∂haarCircle‖ ^ 2 ≤ ‖f‖ ^ 2 := by
    intro s
    simp_rw [← hu_inner _ f]
    exact hu_orth.sum_inner_products_le f
  have hsum := summable_of_sum_le (fun _ ↦ sq_nonneg _) hfin
  exact ⟨hsum, hsum.tsum_le_of_sum_le hfin⟩

private lemma fejerKernel_sub_eq_poly_norm_sq {K : ℕ} (hK : 1 ≤ K) (t u : ℝ) :
    AddCircle.fejerKernel K (t - u) =
      ‖(((Real.sqrt (K : ℝ))⁻¹ : ℂ) •
          ∑ m ∈ Finset.range K,
            Polynomial.monomial m ((starRingEnd ℂ (circleParam u)) ^ m)).eval
        (circleParam t)‖ ^ 2 := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnorm_c : ‖((Real.sqrt (K : ℝ))⁻¹ : ℂ)‖ ^ 2 = (K : ℝ)⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
      Real.sq_sqrt hK_pos.le]
  have heval_sum :
      (∑ m ∈ Finset.range K,
        Polynomial.monomial m ((starRingEnd ℂ (circleParam u)) ^ m)).eval (circleParam t) =
      ∑ m ∈ Finset.range K,
        (Polynomial.monomial m ((starRingEnd ℂ (circleParam u)) ^ m)).eval (circleParam t) := by
    induction Finset.range K using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => simp [ha, ih]
  rw [AddCircle.fejerKernel_def, Polynomial.eval_smul, heval_sum,
    smul_eq_mul, norm_mul, mul_pow, hnorm_c]
  refine congrArg (fun x : ℂ ↦ (K : ℝ)⁻¹ * ‖x‖ ^ 2) ?_
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Polynomial.eval_monomial]
  have hchar : AddCircle.charExp ((((m : ℝ) * (t - u) : ℝ)) : AddCircle (1 : ℝ)) =
      (circleParam t * starRingEnd ℂ (circleParam u)) ^ m := by
    rw [← circleParam_eq_charExp, starRingEnd_circleParam]
    unfold circleParam
    rw [← Complex.exp_add, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [hchar, mul_pow, mul_comm]

private lemma integral_unitCubeMeasure_one (h : ℝ → ℝ) (hh : Continuous h) :
    (∫ y : Fin 1 → ℝ, h (y 0) ∂AddCircle.unitCubeMeasure 1) =
      ∫ u in Set.Ioc (0 : ℝ) 1, h u := by
  rw [AddCircle.unitCubeMeasure_def]
  let ν : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) 1)
  have : IsProbabilityMeasure ν := ⟨by simp [ν, Real.volume_Ioc]⟩
  have hmp := measurePreserving_eval (fun _ : Fin 1 ↦ ν) 0
  have hmap : Measure.map (Function.eval 0) (Measure.pi fun _ : Fin 1 ↦ ν) = ν := hmp.map_eq
  calc (∫ y : Fin 1 → ℝ, h (y 0) ∂Measure.pi fun _ : Fin 1 ↦ ν)
      = ∫ u, h u ∂Measure.map (Function.eval 0) (Measure.pi fun _ : Fin 1 ↦ ν) :=
        (integral_map (measurable_pi_apply 0).aemeasurable hh.aestronglyMeasurable).symm
    _ = ∫ u in Set.Ioc (0 : ℝ) 1, h u := by rw [hmap]

private lemma integral_fejerKernel_sub_Ioc {K : ℕ} (hK : 1 ≤ K) (t : ℝ) :
    ∫ u in Set.Ioc (0 : ℝ) 1, AddCircle.fejerKernel K (t - u) = 1 := by
  have h1 := AddCircle.integral_unitCubeMeasure_sub_periodic (d := 1)
    (f := fun x : Fin 1 → ℝ ↦ AddCircle.fejerKernel K (x 0))
    ((AddCircle.continuous_fejerKernel K).comp (continuous_apply 0)).aestronglyMeasurable
    (fun x k ↦ by
      have hper : AddCircle.fejerKernel K (x 0 + (k 0 : ℝ)) = AddCircle.fejerKernel K (x 0) := by
        simp [AddCircle.fejerKernel_def]
      exact hper)
    (fun _ ↦ t)
  rw [integral_unitCubeMeasure_one (fun s ↦ AddCircle.fejerKernel K (t - s))
        ((AddCircle.continuous_fejerKernel K).comp (continuous_const.sub continuous_id)),
    integral_unitCubeMeasure_one (fun s ↦ AddCircle.fejerKernel K s)
        (AddCircle.continuous_fejerKernel K),
    AddCircle.integral_fejerKernel K hK] at h1
  exact h1

private lemma fejerKernel_sub_comm (K : ℕ) (t u : ℝ) :
    AddCircle.fejerKernel K (t - u) = AddCircle.fejerKernel K (u - t) := by
  rw [AddCircle.fejerKernel_def, AddCircle.fejerKernel_def]
  congr 2
  have hsum :
      (∑ m ∈ Finset.range K,
        AddCircle.charExp (((m : ℝ) * (t - u) : ℝ) : AddCircle (1 : ℝ))) =
        starRingEnd ℂ
          (∑ m ∈ Finset.range K,
            AddCircle.charExp (((m : ℝ) * (u - t) : ℝ) : AddCircle (1 : ℝ))) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← circleParam_eq_charExp, ← circleParam_eq_charExp, starRingEnd_circleParam]
    unfold circleParam
    congr 1
    push_cast
    ring
  rw [hsum, RCLike.norm_conj]

private lemma periodic_fract {f : ℝ → ℝ} (hper : ∀ u : ℝ, ∀ k : ℤ, f (u + (k : ℝ)) = f u)
    (x : ℝ) : f (Int.fract x) = f x := by
  calc f (Int.fract x) = f (Int.fract x + (⌊x⌋ : ℝ)) := (hper (Int.fract x) ⌊x⌋).symm
    _ = f x := by rw [Int.fract_add_floor]

private lemma integral_le_of_poly_sq_le_continuous {σ : Measure ℂ} [IsFiniteMeasure σ]
    (hsph : σ (Metric.sphere (0 : ℂ) 1)ᶜ = 0) {B : ℝ} (_hB : 0 ≤ B)
    (hpoly : ∀ p : Polynomial ℂ,
      ∫ z, ‖p.eval z‖ ^ 2 ∂σ ≤ B * ∫ z, ‖p.eval z‖ ^ 2 ∂haarCircle)
    (f : C(ℂ, ℝ)) (hf_nonneg : ∀ z ∈ Metric.sphere (0 : ℂ) 1, 0 ≤ f z) :
    ∫ z, f z ∂σ ≤ B * ∫ z, f z ∂haarCircle := by
  let g : ℝ → ℝ := fun u ↦ f (circleParam u)
  have hg_cont : Continuous g := f.continuous.comp continuous_circleParam
  have hg_per : ∀ (u : ℝ) (k : ℤ), g (u + (k : ℝ)) = g u := fun u k ↦ by
    simp [g, circleParam_periodic]
  have hg_nonneg : ∀ u : ℝ, 0 ≤ g u := fun u ↦ hf_nonneg _ (circleParam_mem_sphere u)
  let ν : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) 1)
  have hν_fin : IsFiniteMeasure ν := ⟨by simp [ν, Real.volume_Ioc]⟩
  let cesaro : ℕ → ℂ → ℝ := fun K z ↦
    ∫ u in Set.Ioc (0 : ℝ) 1, AddCircle.fejerKernel K (thetaOf z - u) * g u
  have h_step : ∀ K : ℕ, 1 ≤ K → ∫ z, cesaro K z ∂σ ≤ B * ∫ z, f z ∂haarCircle := by
    intro K hK
    have hint_prod : Integrable (fun p : ℂ × ℝ ↦
        AddCircle.fejerKernel K (thetaOf p.1 - p.2) * g p.2) (σ.prod ν) := by
      obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (AddCircle.continuous_fejerKernel K).continuousOn
      obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont.continuousOn
      have hmeas : AEStronglyMeasurable (fun p : ℂ × ℝ ↦
          AddCircle.fejerKernel K (thetaOf p.1 - p.2) * g p.2) (σ.prod ν) :=
        (((AddCircle.continuous_fejerKernel K).measurable.comp
          ((measurable_thetaOf.comp measurable_fst).sub measurable_snd)).mul
          (hg_cont.measurable.comp measurable_snd)).aestronglyMeasurable
      refine Integrable.of_bound hmeas (max |M₁| 0 * max |M₂| 0) ?_
      refine Eventually.of_forall fun p ↦ ?_
      have hfk_per : ∀ (u : ℝ) (k : ℤ),
          AddCircle.fejerKernel K (u + (k : ℝ)) = AddCircle.fejerKernel K u := fun u k ↦ by
        simp [AddCircle.fejerKernel_def]
      have hper_fk : ∀ x : ℝ, ‖AddCircle.fejerKernel K x‖ ≤ max |M₁| 0 := by
        intro x
        have hfr : Int.fract x ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩
        rw [← periodic_fract hfk_per x]
        exact (hM₁ (Int.fract x) hfr).trans ((le_abs_self M₁).trans (le_max_left _ _))
      have hper_g : ∀ x : ℝ, ‖g x‖ ≤ max |M₂| 0 := by
        intro x
        have hfr : Int.fract x ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩
        rw [← periodic_fract hg_per x]
        exact (hM₂ (Int.fract x) hfr).trans ((le_abs_self M₂).trans (le_max_left _ _))
      rw [norm_mul]
      exact mul_le_mul (hper_fk _) (hper_g _) (norm_nonneg _) (le_max_right _ _)
    have hfub : (∫ z, cesaro K z ∂σ) =
        ∫ u in Set.Ioc (0 : ℝ) 1, g u * ∫ z, AddCircle.fejerKernel K (thetaOf z - u) ∂σ := by
      dsimp [cesaro, ν]
      rw [integral_integral_swap hint_prod]
      refine setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ ?_
      simp_rw [mul_comm _ (g u)]
      rw [integral_const_mul]
    have h_inner : ∀ u : ℝ,
        ∫ z, AddCircle.fejerKernel K (thetaOf z - u) ∂σ ≤ B := by
      intro u
      let P : Polynomial ℂ := ((Real.sqrt (K : ℝ))⁻¹ : ℂ) •
        ∑ m ∈ Finset.range K, Polynomial.monomial m ((starRingEnd ℂ (circleParam u)) ^ m)
      have hae_σ : (fun z : ℂ ↦ AddCircle.fejerKernel K (thetaOf z - u)) =ᵐ[σ]
          fun z : ℂ ↦ ‖P.eval z‖ ^ 2 := by
        filter_upwards [compl_mem_ae_iff.mpr hsph] with z hz
        rw [compl_compl] at hz
        rw [fejerKernel_sub_eq_poly_norm_sq hK (thetaOf z) u, circleParam_thetaOf hz]
      have hae_haar : (fun z : ℂ ↦ ‖P.eval z‖ ^ 2) =ᵐ[haarCircle]
          fun z : ℂ ↦ AddCircle.fejerKernel K (thetaOf z - u) := by
        filter_upwards [compl_mem_ae_iff.mpr haarCircle_sphere_compl] with z hz
        rw [compl_compl] at hz
        rw [fejerKernel_sub_eq_poly_norm_sq hK (thetaOf z) u, circleParam_thetaOf hz]
      have h_haar_val : (∫ z, AddCircle.fejerKernel K (thetaOf z - u) ∂haarCircle) = 1 := by
        have hmeas_fk : AEStronglyMeasurable (fun z : ℂ ↦ AddCircle.fejerKernel K (thetaOf z - u))
            haarCircle :=
          ((AddCircle.continuous_fejerKernel K).measurable.comp
            (measurable_thetaOf.sub measurable_const)).aestronglyMeasurable
        rw [integral_haarCircle_eq hmeas_fk]
        change (∫ t in Set.Ioc (0 : ℝ) 1,
          AddCircle.fejerKernel K (thetaOf (circleParam t) - u)) = 1
        have heq_t : (fun t : ℝ ↦ AddCircle.fejerKernel K (thetaOf (circleParam t) - u)) =
            fun t : ℝ ↦ AddCircle.fejerKernel K (u - t) := by
          ext t
          rw [fejerKernel_sub_eq_poly_norm_sq hK (thetaOf (circleParam t)) u,
            circleParam_thetaOf (circleParam_mem_sphere t),
            ← fejerKernel_sub_eq_poly_norm_sq hK t u, fejerKernel_sub_comm]
        rw [heq_t, integral_fejerKernel_sub_Ioc hK u]
      calc ∫ z, AddCircle.fejerKernel K (thetaOf z - u) ∂σ
          = ∫ z, ‖P.eval z‖ ^ 2 ∂σ := integral_congr_ae hae_σ
        _ ≤ B * ∫ z, ‖P.eval z‖ ^ 2 ∂haarCircle := hpoly P
        _ = B * ∫ z, AddCircle.fejerKernel K (thetaOf z - u) ∂haarCircle := by
            rw [integral_congr_ae hae_haar]
        _ = B := by rw [h_haar_val, mul_one]
    have h_haar_f : (∫ t in Set.Ioc (0 : ℝ) 1, g t) = ∫ z, f z ∂haarCircle := by
      rw [integral_haarCircle_eq f.continuous.aestronglyMeasurable]
      rfl
    have hint_lhs : IntegrableOn
        (fun u : ℝ ↦ g u * ∫ z, AddCircle.fejerKernel K (thetaOf z - u) ∂σ)
        (Set.Ioc (0 : ℝ) 1) volume := by
      have h1 := Integrable.integral_prod_right hint_prod
      have h2 : (fun u : ℝ ↦ ∫ z, AddCircle.fejerKernel K (thetaOf z - u) * g u ∂σ) =
          fun u : ℝ ↦ g u * ∫ z, AddCircle.fejerKernel K (thetaOf z - u) ∂σ := by
        ext u
        simp_rw [mul_comm _ (g u)]
        rw [integral_const_mul]
      rw [h2] at h1
      exact h1
    rw [hfub, ← h_haar_f, ← integral_const_mul]
    refine setIntegral_mono_on hint_lhs
      ((continuous_const.mul hg_cont).integrableOn_Ioc)
      measurableSet_Ioc fun u _ ↦ ?_
    exact (mul_le_mul_of_nonneg_left (h_inner u) (hg_nonneg u)).trans_eq (mul_comm _ _)
  -- Uniform convergence of `cesaro K z` to `f z` on `Metric.sphere (0 : ℂ) 1` as `K → ∞`.
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont.continuousOn
  have hg_bound : ∀ x : ℝ, |g x| ≤ max |M| 0 := by
    intro x
    have hfr : Int.fract x ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩
    rw [← periodic_fract hg_per x]
    exact (hM (Int.fract x) hfr).trans ((le_abs_self M).trans (le_max_left _ _))
  let B₀ : ℝ := max |M| 0
  have hB₀ : 0 ≤ B₀ := le_max_right _ _
  have h_unif : ∀ ε > 0, ∀ᶠ K : ℕ in atTop, ∀ z ∈ Metric.sphere (0 : ℂ) 1,
      |cesaro K z - f z| ≤ ε := by
    intro ε hε
    have hg_ucont : UniformContinuous g := by
      -- Continuous `1`-periodic function on `ℝ` is uniformly continuous via `[-1, 2]`.
      have huc := (isCompact_Icc (a := (-1 : ℝ)) (b := 2)).uniformContinuousOn_of_continuous
        hg_cont.continuousOn
      rw [Metric.uniformContinuousOn_iff] at huc
      rw [Metric.uniformContinuous_iff]
      intro ε' hε'
      obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := huc ε' hε'
      refine ⟨min δ₀ (1 / 2), lt_min hδ₀_pos (by norm_num), fun x y hxy ↦ ?_⟩
      let x₀ := Int.fract x
      let y' := x₀ + (y - x)
      have hx₀_mem : x₀ ∈ Set.Icc (-1 : ℝ) 2 := ⟨by linarith [Int.fract_nonneg x],
        by linarith [Int.fract_lt_one x]⟩
      have hy'_mem : y' ∈ Set.Icc (-1 : ℝ) 2 := by
        rw [Real.dist_eq, abs_sub_comm] at hxy
        have hlt1 : |y - x| < 1 / 2 := lt_of_lt_of_le hxy (min_le_right _ _)
        obtain ⟨h1, h2⟩ := abs_lt.mp hlt1
        exact ⟨by linarith [Int.fract_nonneg x], by linarith [Int.fract_lt_one x]⟩
      have hdist : dist y' x₀ < δ₀ := by
        rw [Real.dist_eq, show y' - x₀ = y - x by ring]
        rw [Real.dist_eq, abs_sub_comm] at hxy
        exact lt_of_lt_of_le hxy (min_le_left _ _)
      have hgx : g x = g x₀ := (periodic_fract hg_per x).symm
      have hgy : g y = g y' := by
        have : y = y' + (⌊x⌋ : ℝ) := by
          dsimp [y', x₀]
          linarith [Int.fract_add_floor x]
        rw [this]
        exact hg_per y' ⌊x⌋
      rw [hgx, hgy, dist_comm]
      exact hδ₀ y' hy'_mem x₀ hx₀_mem hdist
    rw [Metric.uniformContinuous_iff] at hg_ucont
    obtain ⟨δ, hδ_pos, hδ⟩ := hg_ucont (ε / 2) (half_pos hε)
    set δ₁ := min δ (1 / 4)
    have hδ₁_pos : 0 < δ₁ := lt_min hδ_pos (by norm_num)
    have hδ₁_le_quarter : δ₁ ≤ 1 / 4 := min_le_right _ _
    -- Choose `K ≥ 1` large enough that `2 * B₀ / (4 * K * δ₁ ^ 2) ≤ ε / 2`.
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * B₀ / (4 * δ₁ ^ 2 * (ε / 2)))
    filter_upwards [eventually_ge_atTop (max 1 N₀)] with K hK z hz
    have hK1 : 1 ≤ K := le_trans (le_max_left 1 N₀) hK
    have hKN₀ : N₀ ≤ K := le_trans (le_max_right 1 N₀) hK
    have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
    set t := thetaOf z
    have hfz : f z = g t := by simp [g, t, circleParam_thetaOf hz]
    -- Change variables `s = t - u` via periodicity.
    have h_cesaro_shift : cesaro K z =
        ∫ s in Set.Ioc (0 : ℝ) 1, AddCircle.fejerKernel K s * g (t - s) := by
      have h1 := AddCircle.integral_unitCubeMeasure_sub_periodic (d := 1)
        (f := fun x : Fin 1 → ℝ ↦ AddCircle.fejerKernel K (x 0) * g (t - x 0))
        (((AddCircle.continuous_fejerKernel K).comp (continuous_apply 0)).mul
          (hg_cont.comp (continuous_const.sub (continuous_apply 0)))).aestronglyMeasurable
        (fun x k ↦ by
          have hfk : AddCircle.fejerKernel K (x 0 + (k 0 : ℝ)) = AddCircle.fejerKernel K (x 0) := by
            simp [AddCircle.fejerKernel_def]
          have hgk : g (t - (x 0 + (k 0 : ℝ))) = g (t - x 0) := by
            have : t - (x 0 + (k 0 : ℝ)) = (t - x 0) + (-(k 0) : ℤ) := by push_cast; ring
            rw [this, hg_per]
          rw [hfk, hgk])
        (fun _ ↦ t)
      rw [integral_unitCubeMeasure_one (fun s ↦ AddCircle.fejerKernel K s * g (t - s))
            ((AddCircle.continuous_fejerKernel K).mul
              (hg_cont.comp (continuous_const.sub continuous_id))),
        integral_unitCubeMeasure_one (fun u ↦ AddCircle.fejerKernel K (t - u) * g (t - (t - u)))
            (((AddCircle.continuous_fejerKernel K).comp
              (continuous_const.sub continuous_id)).mul
              (hg_cont.comp (continuous_const.sub (continuous_const.sub continuous_id))))]
        at h1
      simp only [sub_sub_cancel] at h1
      dsimp only [cesaro]
      rw [show thetaOf z = t from rfl]
      exact h1
    rw [hfz, h_cesaro_shift]
    have h_gt_eq : g t = ∫ s in Set.Ioc (0 : ℝ) 1, AddCircle.fejerKernel K s * g t := by
      rw [integral_mul_const, AddCircle.integral_fejerKernel K hK1, one_mul]
    rw [h_gt_eq, ← integral_sub
      (f := fun s : ℝ ↦ AddCircle.fejerKernel K s * g (t - s))
      (g := fun s : ℝ ↦ AddCircle.fejerKernel K s * g t)
      (((AddCircle.continuous_fejerKernel K).mul
        (hg_cont.comp (continuous_const.sub continuous_id))).integrableOn_Ioc)
      (((AddCircle.continuous_fejerKernel K).mul continuous_const).integrableOn_Ioc)]
    simp only [← mul_sub]
    let S₁ : Set ℝ := {s ∈ Set.Ioc (0 : ℝ) 1 | s < δ₁ ∨ 1 - δ₁ < s}
    let S₂ : Set ℝ := Set.Ioc (0 : ℝ) 1 \ S₁
    have hS₁_meas : MeasurableSet S₁ :=
      measurableSet_Ioc.inter ((isOpen_lt continuous_id continuous_const).union
        (isOpen_lt continuous_const continuous_id)).measurableSet
    have hS₂_meas : MeasurableSet S₂ := measurableSet_Ioc.diff hS₁_meas
    have hS₁_sub : S₁ ⊆ Set.Ioc (0 : ℝ) 1 := fun _ hs ↦ hs.1
    have hunion : Set.Ioc (0 : ℝ) 1 = S₁ ∪ S₂ := by
      ext s
      simp only [S₁, S₂, mem_union, Set.mem_sdiff, Set.mem_ofPred_eq]
      tauto
    have hdisj : Disjoint S₁ S₂ := disjoint_sdiff_self_right
    have hint_diff : IntegrableOn (fun s : ℝ ↦ AddCircle.fejerKernel K s * (g (t - s) - g t))
        (Set.Ioc (0 : ℝ) 1) volume :=
      ((AddCircle.continuous_fejerKernel K).mul
        ((hg_cont.comp (continuous_const.sub continuous_id)).sub continuous_const)).integrableOn_Ioc
    rw [hunion, setIntegral_union hdisj hS₂_meas
      (hint_diff.mono_set hS₁_sub) (hint_diff.mono_set Set.sdiff_subset)]
    have h_part1 : ‖∫ s in S₁, AddCircle.fejerKernel K s * (g (t - s) - g t)‖ ≤ ε / 2 := by
      calc ‖∫ s in S₁, AddCircle.fejerKernel K s * (g (t - s) - g t)‖
          ≤ ∫ s in S₁, ‖AddCircle.fejerKernel K s * (g (t - s) - g t)‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ s in S₁, AddCircle.fejerKernel K s * (ε / 2) := by
            refine setIntegral_mono_on (hint_diff.mono_set hS₁_sub).norm
              (((AddCircle.continuous_fejerKernel K).mul continuous_const).integrableOn_Ioc.mono_set
                hS₁_sub) hS₁_meas fun s hs ↦ ?_
            rw [norm_mul, Real.norm_of_nonneg (AddCircle.fejerKernel_nonneg K s)]
            refine mul_le_mul_of_nonneg_left ?_ (AddCircle.fejerKernel_nonneg K s)
            rcases hs.2 with hlt | hgt
            · have hdist : dist (t - s) t < δ := by
                rw [Real.dist_eq, show t - s - t = -s by ring, abs_neg, abs_of_pos hs.1.1]
                exact lt_of_lt_of_le hlt (min_le_left _ _)
              exact (hδ hdist).le
            · have heq : g (t - s) = g (t + (1 - s)) := by
                have : t + (1 - s) = (t - s) + (1 : ℤ) := by push_cast; ring
                rw [this, hg_per]
              rw [heq]
              have h1s_nonneg : 0 ≤ 1 - s := sub_nonneg.mpr hs.1.2
              have hdist : dist (t + (1 - s)) t < δ := by
                rw [Real.dist_eq, add_sub_cancel_left, abs_of_nonneg h1s_nonneg]
                exact lt_of_lt_of_le (by linarith) (min_le_left _ _)
              exact (hδ hdist).le
        _ ≤ ∫ s in Set.Ioc (0 : ℝ) 1, AddCircle.fejerKernel K s * (ε / 2) := by
            refine setIntegral_mono_set
              (((AddCircle.continuous_fejerKernel K).mul continuous_const).integrableOn_Ioc)
              (Eventually.of_forall fun s ↦ mul_nonneg (AddCircle.fejerKernel_nonneg K s)
                (half_pos hε).le)
              (Eventually.of_forall fun s hs ↦ hs.1)
        _ = ε / 2 := by
            rw [integral_mul_const, AddCircle.integral_fejerKernel K hK1, one_mul]
    have h_part2 : ‖∫ s in S₂, AddCircle.fejerKernel K s * (g (t - s) - g t)‖ ≤ ε / 2 := by
      have htail_bound : ∀ s ∈ S₂,
          ‖AddCircle.fejerKernel K s * (g (t - s) - g t)‖ ≤
            (1 / (4 * (K : ℝ) * δ₁ ^ 2)) * (2 * B₀) := by
        intro s hs
        simp only [S₂, S₁, Set.mem_sdiff, Set.mem_ofPred_eq, not_and, not_or, not_lt] at hs
        rcases hs with ⟨⟨hs0, hs1⟩, hnot⟩
        obtain ⟨hge1, hle2⟩ := hnot ⟨hs0, hs1⟩
        have hs_ne : (s : AddCircle (1 : ℝ)) ≠ 0 := by
          intro h0
          rw [AddCircle.coe_eq_zero_iff] at h0
          obtain ⟨k, hk⟩ := h0
          simp only [zsmul_eq_mul, mul_one] at hk
          have hk_eq : (k : ℝ) = s := hk
          have hk0 : (0 : ℝ) < (k : ℝ) := hk_eq ▸ hs0
          have hk1 : (k : ℝ) ≤ ((1 : ℤ) : ℝ) := by norm_num; exact hk_eq ▸ hs1
          have : k = 1 := by
            have : (0 : ℤ) < k := Int.cast_pos.mp hk0
            have : k ≤ 1 := Int.cast_le.mp hk1
            omega
          subst this
          simp at hk_eq
          linarith
        have hnorm_ac : δ₁ ≤ ‖(s : AddCircle (1 : ℝ))‖ := by
          rw [AddCircle.norm_eq]
          set m : ℤ := round ((1 : ℝ)⁻¹ * s)
          rcases le_or_gt m 0 with hm | hm
          · have hm_real : (m : ℝ) ≤ 0 := Int.cast_nonpos.mpr hm
            have hnonneg : 0 ≤ s - (m : ℝ) * 1 := by linarith
            rw [abs_of_nonneg hnonneg]
            linarith
          · have hm1 : (1 : ℤ) ≤ m := hm
            have hm_real : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
            have hnonpos : s - (m : ℝ) * 1 ≤ 0 := by linarith
            rw [abs_of_nonpos hnonpos]
            linarith
        have hfk_le : AddCircle.fejerKernel K s ≤ 1 / (4 * (K : ℝ) * δ₁ ^ 2) := by
          calc AddCircle.fejerKernel K s
              ≤ 1 / (4 * (K : ℝ) * ‖(s : AddCircle (1 : ℝ))‖ ^ 2) :=
                AddCircle.fejerKernel_le_tail hK1 hs_ne
            _ ≤ 1 / (4 * (K : ℝ) * δ₁ ^ 2) := by
                gcongr
        have hg_diff : ‖g (t - s) - g t‖ ≤ 2 * B₀ := by
          calc ‖g (t - s) - g t‖ ≤ ‖g (t - s)‖ + ‖g t‖ := norm_sub_le _ _
            _ ≤ B₀ + B₀ := add_le_add (hg_bound _) (hg_bound _)
            _ = 2 * B₀ := by ring
        rw [norm_mul, Real.norm_of_nonneg (AddCircle.fejerKernel_nonneg K s)]
        exact mul_le_mul hfk_le hg_diff (norm_nonneg _) (by positivity)
      have hS₂_ne_top : volume S₂ ≠ ⊤ :=
        ne_of_lt (lt_of_le_of_lt (measure_mono Set.sdiff_subset) (by simp [Real.volume_Ioc]))
      calc ‖∫ s in S₂, AddCircle.fejerKernel K s * (g (t - s) - g t)‖
          ≤ ∫ s in S₂, ‖AddCircle.fejerKernel K s * (g (t - s) - g t)‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ _ in S₂, (1 / (4 * (K : ℝ) * δ₁ ^ 2)) * (2 * B₀) :=
            setIntegral_mono_on (hint_diff.mono_set Set.sdiff_subset).norm
              (integrableOn_const hS₂_ne_top) hS₂_meas htail_bound
        _ = volume.real S₂ * ((1 / (4 * (K : ℝ) * δ₁ ^ 2)) * (2 * B₀)) := by
            simp [mul_comm]
        _ ≤ 1 * ((1 / (4 * (K : ℝ) * δ₁ ^ 2)) * (2 * B₀)) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have hle : volume S₂ ≤ volume (Set.Ioc (0 : ℝ) 1) :=
              measure_mono Set.sdiff_subset
            rw [Real.volume_Ioc, sub_zero, ENNReal.ofReal_one] at hle
            have h1 := ENNReal.toReal_mono ENNReal.one_ne_top hle
            simpa [measureReal_def] using h1
        _ ≤ ε / 2 := by
            rw [one_mul]
            have hK_gt : 2 * B₀ / (4 * δ₁ ^ 2 * (ε / 2)) < (K : ℝ) :=
              lt_of_lt_of_le hN₀ (Nat.cast_le.mpr hKN₀)
            rw [div_lt_iff₀ (by positivity)] at hK_gt
            have hden : 0 < 4 * (K : ℝ) * δ₁ ^ 2 := by positivity
            rw [one_div_mul_eq_div, div_le_iff₀ hden]
            linarith
    calc ‖(∫ s in S₁, AddCircle.fejerKernel K s * (g (t - s) - g t)) +
            (∫ s in S₂, AddCircle.fejerKernel K s * (g (t - s) - g t))‖
        ≤ ‖∫ s in S₁, AddCircle.fejerKernel K s * (g (t - s) - g t)‖ +
            ‖∫ s in S₂, AddCircle.fejerKernel K s * (g (t - s) - g t)‖ := norm_add_le _ _
      _ ≤ ε / 2 + ε / 2 := add_le_add h_part1 h_part2
      _ = ε := add_halves ε
  -- Pass to the limit `K → ∞` in `∫ z, cesaro K z ∂σ ≤ B * ∫ z, f z ∂haarCircle`.
  have h_cesaro_bound : ∀ (K : ℕ) (z : ℂ), ‖cesaro K z‖ ≤ B₀ := by
    intro K z
    by_cases hK0 : K = 0
    · subst hK0
      simp [cesaro, AddCircle.fejerKernel_zero_order, hB₀]
    have hK1 : 1 ≤ K := Nat.one_le_iff_ne_zero.mpr hK0
    calc ‖cesaro K z‖
        ≤ ∫ u in Set.Ioc (0 : ℝ) 1, ‖AddCircle.fejerKernel K (thetaOf z - u) * g u‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ u in Set.Ioc (0 : ℝ) 1, AddCircle.fejerKernel K (thetaOf z - u) * B₀ := by
          refine setIntegral_mono_on
            (((AddCircle.continuous_fejerKernel K).comp
              (continuous_const.sub continuous_id)).mul hg_cont).integrableOn_Ioc.norm
            (((AddCircle.continuous_fejerKernel K).comp
              (continuous_const.sub continuous_id)).mul continuous_const).integrableOn_Ioc
            measurableSet_Ioc fun u _ ↦ ?_
          rw [norm_mul, Real.norm_of_nonneg (AddCircle.fejerKernel_nonneg K _)]
          exact mul_le_mul_of_nonneg_left (hg_bound u) (AddCircle.fejerKernel_nonneg K _)
      _ = B₀ := by
          rw [integral_mul_const, integral_fejerKernel_sub_Ioc hK1 (thetaOf z), one_mul]
  have h_lim : Tendsto (fun K : ℕ ↦ ∫ z, cesaro K z ∂σ) atTop (𝓝 (∫ z, f z ∂σ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ B₀)
      (fun K ↦ (((AddCircle.continuous_fejerKernel K).measurable.comp
        ((measurable_thetaOf.comp measurable_fst).sub measurable_snd)).mul
        (hg_cont.measurable.comp measurable_snd)).aestronglyMeasurable.integral_prod_right')
      (integrable_const B₀)
      (fun K ↦ Eventually.of_forall fun z ↦ h_cesaro_bound K z) ?_
    filter_upwards [compl_mem_ae_iff.mpr hsph] with z hz
    rw [compl_compl] at hz
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp (h_unif (ε / 2) (half_pos hε))
    exact ⟨N, fun K hK ↦ lt_of_le_of_lt (hN K hK z hz) (half_lt_self hε)⟩
  exact le_of_tendsto_of_tendsto h_lim tendsto_const_nhds
    (eventually_atTop.mpr ⟨1, fun K hK ↦ h_step K hK⟩)

/-- **Fejér–Riesz domination (`thm:3-3`, `thm:3-5`)**: if `σ` is a finite Borel measure on
`Metric.sphere (0 : ℂ) 1` and `0 ≤ B` satisfies
`∫ z, ‖p.eval z‖ ^ 2 ∂σ ≤ B * ∫ z, ‖p.eval z‖ ^ 2 ∂haarCircle` for all polynomials `p`, then
`σ ≤ ENNReal.ofReal B • haarCircle`. -/
theorem measure_le_of_poly_sq_le {σ : Measure ℂ} [IsFiniteMeasure σ]
    (hsph : σ (Metric.sphere (0 : ℂ) 1)ᶜ = 0) {B : ℝ} (hB : 0 ≤ B)
    (hpoly : ∀ p : Polynomial ℂ,
      ∫ z, ‖p.eval z‖ ^ 2 ∂σ ≤ B * ∫ z, ‖p.eval z‖ ^ 2 ∂haarCircle) :
    σ ≤ ENNReal.ofReal B • haarCircle := by
  let μB : Measure ℂ := ENNReal.ofReal B • haarCircle
  have hμB_fin : IsFiniteMeasure μB := by
    refine ⟨?_⟩
    dsimp [μB]
    rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top haarCircle _)
  have h_open : ∀ U : Set ℂ, IsOpen U → ∀ K : Set ℂ, IsCompact K → K ⊆ U →
      σ K ≤ ENNReal.ofReal B * haarCircle U := by
    intro U hUopen K hK hKU
    obtain ⟨χ₀, hχ₀K, hχ₀U, hχ₀01⟩ := exists_continuous_zero_one_of_isCompact hK
      hUopen.isClosed_compl (Set.disjoint_compl_right_iff_subset.mpr hKU)
    let χ : C(ℂ, ℝ) := 1 - χ₀
    have hχK : ∀ z ∈ K, χ z = 1 := fun z hz ↦ by simp [χ, hχ₀K hz]
    have hχU : ∀ z ∈ Uᶜ, χ z = 0 := fun z hz ↦ by simp [χ, hχ₀U hz]
    have hχ_nonneg : ∀ z : ℂ, 0 ≤ χ z := fun z ↦ by
      have := (hχ₀01 z).2; simp [χ]; linarith
    have hχ_le_one : ∀ z : ℂ, χ z ≤ 1 := fun z ↦ by
      have := (hχ₀01 z).1; simp [χ]; linarith
    have h_int_le := integral_le_of_poly_sq_le_continuous hsph hB hpoly χ
      (fun z _ ↦ hχ_nonneg z)
    have hχ_int_σ : Integrable χ σ := integrable_of_continuous_closedBall
      (measure_mono_null (Set.compl_subset_compl.mpr Metric.sphere_subset_closedBall) hsph)
      χ.continuous
    have hχ_int_haar : Integrable χ haarCircle :=
      integrable_of_continuous_closedBall haarCircle_closedBall_compl χ.continuous
    have hσK : σ K ≤ ENNReal.ofReal (∫ z, χ z ∂σ) := by
      have h1 : σ K = ENNReal.ofReal (∫ _ in K, (1 : ℝ) ∂σ) := by
        rw [integral_const, smul_eq_mul, mul_one, Measure.real, Measure.restrict_apply_univ,
          ENNReal.ofReal_toReal (measure_ne_top σ K)]
      rw [h1]
      refine ENNReal.ofReal_le_ofReal ?_
      calc ∫ _ in K, (1 : ℝ) ∂σ ≤ ∫ z in K, χ z ∂σ :=
            setIntegral_mono_on (integrableOn_const (measure_ne_top σ _))
              hχ_int_σ.integrableOn hK.measurableSet (fun z hz ↦ (hχK z hz).ge)
        _ ≤ ∫ z, χ z ∂σ :=
            setIntegral_le_integral hχ_int_σ (Eventually.of_forall hχ_nonneg)
    have hhaarU : ENNReal.ofReal (∫ z, χ z ∂haarCircle) ≤ haarCircle U := by
      rw [ofReal_integral_eq_lintegral_ofReal hχ_int_haar (Eventually.of_forall hχ_nonneg)]
      have h2 : haarCircle U = ∫⁻ z in U, (1 : ℝ≥0∞) ∂haarCircle := by simp
      rw [h2, ← lintegral_indicator hUopen.measurableSet]
      refine lintegral_mono fun z ↦ ?_
      by_cases hzU : z ∈ U
      · simp [indicator_of_mem hzU, ENNReal.ofReal_le_one.mpr (hχ_le_one z)]
      · have hzero : χ z = 0 := hχU z hzU
        simp [indicator_of_notMem hzU, hzero]
    calc σ K ≤ ENNReal.ofReal (∫ z, χ z ∂σ) := hσK
      _ ≤ ENNReal.ofReal (B * ∫ z, χ z ∂haarCircle) := ENNReal.ofReal_le_ofReal h_int_le
      _ = ENNReal.ofReal B * ENNReal.ofReal (∫ z, χ z ∂haarCircle) :=
          ENNReal.ofReal_mul hB
      _ ≤ ENNReal.ofReal B * haarCircle U := by gcongr
  have h_compact : ∀ K : Set ℂ, IsCompact K → σ K ≤ μB K := by
    intro K hK
    dsimp [μB]
    rw [smul_apply, smul_eq_mul]
    by_cases hKne : K = ∅
    · subst hKne; simp
    have hKne' : K.Nonempty := Set.nonempty_iff_ne_empty.mpr hKne
    have h_anti : Antitone (fun n : ℕ ↦ Metric.thickening (1 / ((n : ℝ) + 1)) K) :=
      fun m n hmn ↦ Metric.thickening_mono (by gcongr) K
    have h_inter : (⋂ n : ℕ, Metric.thickening (1 / ((n : ℝ) + 1)) K) = K := by
      refine Subset.antisymm (fun x hx ↦ ?_)
        (subset_iInter fun n ↦ Metric.self_subset_thickening (by positivity) K)
      rw [mem_iInter] at hx
      rw [hK.isClosed.mem_iff_infDist_zero hKne']
      refine le_antisymm ?_ Metric.infDist_nonneg
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
      obtain ⟨y, hyK, hxy⟩ := Metric.mem_thickening_iff.mp (hx N)
      have h1 : Metric.infDist x K ≤ dist x y := Metric.infDist_le_dist_of_mem hyK
      have h2 : (1 : ℝ) / ((N : ℝ) + 1) ≤ ε := by
        rw [div_le_iff₀ (by positivity)]
        rw [div_lt_iff₀ hε] at hN
        linarith
      linarith
    have h_tendsto := tendsto_measure_iInter_atTop
      (s := fun n : ℕ ↦ Metric.thickening (1 / ((n : ℝ) + 1)) K)
      (fun n ↦ (Metric.isOpen_thickening
        (δ := 1 / ((n : ℝ) + 1)) (E := K)).measurableSet.nullMeasurableSet)
      h_anti ⟨0, measure_ne_top haarCircle _⟩
    rw [h_inter] at h_tendsto
    have h_tendsto_mul := ENNReal.Tendsto.const_mul h_tendsto
      (Or.inr (ENNReal.ofReal_ne_top (r := B)))
    exact ge_of_tendsto' h_tendsto_mul fun n ↦
      h_open (Metric.thickening (1 / ((n : ℝ) + 1)) K) Metric.isOpen_thickening K hK
        (Metric.self_subset_thickening (by positivity) K)
  rw [Measure.le_iff]
  intro s hs
  rw [hs.measure_eq_iSup_isCompact_of_ne_top (measure_ne_top σ s)]
  refine iSup_le fun K ↦ iSup_le fun hKs ↦ iSup_le fun hK ↦ ?_
  exact (h_compact K hK).trans (measure_mono hKs)

end HaarCircle

/-! ### Arclength distance on the unit circle -/

section ArcDist

/-- Arclength distance `d_𝕋(z, w) = 2 * arcsin(|z - w| / 2)` on the unit circle, with values in
`[0, π]` (`eq:d-6`). -/
noncomputable def arcDist (z w : ℂ) : ℝ :=
  2 * Real.arcsin (‖z - w‖ / 2)

/-- Definitional equation for `arcDist`. -/
theorem arcDist_def (z w : ℂ) : arcDist z w = 2 * Real.arcsin (‖z - w‖ / 2) := by
  unfold arcDist
  rfl

/-- Nonnegativity of `arcDist`. -/
theorem arcDist_nonneg (z w : ℂ) : 0 ≤ arcDist z w :=
  mul_nonneg two_pos.le (Real.arcsin_nonneg.mpr (div_nonneg (norm_nonneg _) two_pos.le))

/-- Zero self-distance for `arcDist`. -/
@[simp] theorem arcDist_self (z : ℂ) : arcDist z z = 0 := by
  simp [arcDist_def]

/-- Symmetry of `arcDist`. -/
theorem arcDist_comm (z w : ℂ) : arcDist z w = arcDist w z := by
  simp [arcDist_def, norm_sub_rev]

/-- Upper bound `arcDist z w ≤ π`. -/
theorem arcDist_le_pi (z w : ℂ) : arcDist z w ≤ Real.pi := by
  have h := Real.arcsin_le_pi_div_two (‖z - w‖ / 2)
  rw [arcDist_def]
  linarith

/-- Chordal distance is bounded above by arclength distance (`‖z - w‖ ≤ arcDist z w`) for
`z, w ∈ Metric.sphere (0 : ℂ) 1`. -/
theorem norm_sub_le_arcDist {z w : ℂ}
    (hz : z ∈ Metric.sphere (0 : ℂ) 1) (hw : w ∈ Metric.sphere (0 : ℂ) 1) :
    ‖z - w‖ ≤ arcDist z w := by
  rw [Metric.mem_sphere, dist_zero_right] at hz hw
  have hle2 : ‖z - w‖ ≤ 2 := by
    calc ‖z - w‖ ≤ ‖z‖ + ‖w‖ := norm_sub_le z w
      _ = 2 := by rw [hz, hw]; norm_num
  have hx0 : 0 ≤ ‖z - w‖ / 2 := by positivity
  have hx1 : ‖z - w‖ / 2 ≤ 1 := by linarith
  have hsin := Real.sin_le (Real.arcsin_nonneg.mpr hx0)
  rw [Real.sin_arcsin (by linarith) hx1] at hsin
  rw [arcDist_def]
  linarith

private lemma norm_circleParam_sub_one (t : ℝ) :
    ‖circleParam t - 1‖ = 2 * |Real.sin (Real.pi * t)| := by
  have hexp : circleParam t - 1 =
      2 * Complex.I * Real.sin (Real.pi * t) * Complex.exp (Real.pi * t * Complex.I) := by
    unfold circleParam
    have h1 : Complex.exp (2 * Real.pi * t * Complex.I) =
        Complex.exp (Real.pi * t * Complex.I) * Complex.exp (Real.pi * t * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; ring
    have h2 : (1 : ℂ) =
        Complex.exp (Real.pi * t * Complex.I) * Complex.exp (-(Real.pi * t * Complex.I)) := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    have harg1 : (Real.pi * t : ℂ) * Complex.I = ((Real.pi * t : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    have harg2 : -(((Real.pi * t : ℝ) : ℂ) * Complex.I) =
        ((-(Real.pi * t) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    have hsin : Complex.exp (Real.pi * t * Complex.I) - Complex.exp (-(Real.pi * t * Complex.I)) =
        2 * Complex.I * Real.sin (Real.pi * t) := by
      rw [harg1, harg2, Complex.exp_mul_I, Complex.exp_mul_I]
      simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_sin]
      ring
    calc Complex.exp (2 * Real.pi * t * Complex.I) - 1
        = Complex.exp (Real.pi * t * Complex.I) *
            (Complex.exp (Real.pi * t * Complex.I) - Complex.exp (-(Real.pi * t * Complex.I))) := by
          rw [h1, h2]; ring
      _ = 2 * Complex.I * Real.sin (Real.pi * t) * Complex.exp (Real.pi * t * Complex.I) := by
          rw [hsin]; ring
  have hnorm_exp : ‖Complex.exp (Real.pi * t * Complex.I)‖ = 1 := by
    have harg : (Real.pi * t : ℂ) * Complex.I = ((Real.pi * t : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  rw [hexp, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I,
    Complex.norm_real, Real.norm_eq_abs, hnorm_exp]
  ring

private lemma arcDist_circleParam_one_eq_abs {t : ℝ} (ht1 : -1 / 2 ≤ t) (ht2 : t ≤ 1 / 2) :
    arcDist (circleParam t) 1 = 2 * Real.pi * |t| := by
  rw [arcDist_def, norm_circleParam_sub_one, mul_div_cancel_left₀ _ two_ne_zero]
  rcases le_total 0 t with ht | ht
  · have hsin_nonneg : 0 ≤ Real.sin (Real.pi * t) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le ht)
        (by nlinarith [Real.pi_pos])
    rw [abs_of_nonneg hsin_nonneg, abs_of_nonneg ht,
      Real.arcsin_sin (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])]
    ring
  · have hsin_nonpos : Real.sin (Real.pi * t) ≤ 0 := by
      have h1 : 0 ≤ Real.sin (Real.pi * (-t)) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le (neg_nonneg.mpr ht))
          (by nlinarith [Real.pi_pos])
      rw [mul_neg, Real.sin_neg] at h1
      linarith
    rw [abs_of_nonpos hsin_nonpos, abs_of_nonpos ht, ← Real.sin_neg, ← mul_neg,
      Real.arcsin_sin (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])]
    ring

private lemma arcDist_circleParam_one_le (t : ℝ) :
    arcDist (circleParam t) 1 ≤ 2 * Real.pi * |t| := by
  rw [arcDist_def, norm_circleParam_sub_one, mul_div_cancel_left₀ _ two_ne_zero]
  by_cases hle1 : Real.pi * |t| ≤ Real.pi / 2
  · have hpi_le : Real.pi * |t| ≤ Real.pi := by linarith [Real.pi_pos]
    have hsin_eq : |Real.sin (Real.pi * t)| = Real.sin (Real.pi * |t|) := by
      rcases le_total 0 t with ht | ht
      · have hnonneg : 0 ≤ Real.sin (Real.pi * t) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le ht)
            (by rwa [abs_of_nonneg ht] at hpi_le)
        rw [abs_of_nonneg hnonneg, abs_of_nonneg ht]
      · have hnonneg : 0 ≤ Real.sin (Real.pi * (-t)) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le (neg_nonneg.mpr ht))
            (by rw [abs_of_nonpos ht] at hpi_le; exact hpi_le)
        have hneg : Real.sin (Real.pi * t) ≤ 0 := by
          rw [mul_neg, Real.sin_neg] at hnonneg
          linarith
        rw [abs_of_nonpos hneg, abs_of_nonpos ht, ← Real.sin_neg, ← mul_neg]
    rw [hsin_eq, Real.arcsin_sin (by nlinarith [Real.pi_pos, abs_nonneg t]) hle1]
    linarith
  · push Not at hle1
    have hpi : Real.arcsin |Real.sin (Real.pi * t)| ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
    linarith

private lemma exists_param_half_of_mem_sphere {z : ℂ} (hz : z ∈ Metric.sphere (0 : ℂ) 1) :
    ∃ t : ℝ, -1 / 2 ≤ t ∧ t ≤ 1 / 2 ∧ circleParam t = z := by
  refine ⟨thetaOf z, ?_, ?_, circleParam_thetaOf hz⟩
  · unfold thetaOf
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)]
    linarith [Complex.neg_pi_lt_arg z]
  · unfold thetaOf
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)]
    linarith [Complex.arg_le_pi z]

/-- Triangle inequality for `arcDist` on `Metric.sphere (0 : ℂ) 1`. -/
theorem arcDist_triangle {z u w : ℂ}
    (hz : z ∈ Metric.sphere (0 : ℂ) 1) (hu : u ∈ Metric.sphere (0 : ℂ) 1)
    (hw : w ∈ Metric.sphere (0 : ℂ) 1) :
    arcDist z w ≤ arcDist z u + arcDist u w := by
  have hrot : ∀ a b c : ℂ, c ∈ Metric.sphere (0 : ℂ) 1 →
      arcDist (a * starRingEnd ℂ c) (b * starRingEnd ℂ c) = arcDist a b := by
    intro a b c hc
    rw [Metric.mem_sphere, dist_zero_right] at hc
    rw [arcDist_def, arcDist_def, ← sub_mul, norm_mul, Complex.norm_conj, hc, mul_one]
  have hzu_mem : z * starRingEnd ℂ u ∈ Metric.sphere (0 : ℂ) 1 := by
    rw [Metric.mem_sphere, dist_zero_right] at hz hu ⊢
    rw [norm_mul, Complex.norm_conj, hz, hu, mul_one]
  have hwu_mem : w * starRingEnd ℂ u ∈ Metric.sphere (0 : ℂ) 1 := by
    rw [Metric.mem_sphere, dist_zero_right] at hw hu ⊢
    rw [norm_mul, Complex.norm_conj, hw, hu, mul_one]
  obtain ⟨α, hα1, hα2, hα_eq⟩ := exists_param_half_of_mem_sphere hzu_mem
  obtain ⟨β, hβ1, hβ2, hβ_eq⟩ := exists_param_half_of_mem_sphere hwu_mem
  have h1 : arcDist z u = arcDist (circleParam α) 1 := by
    rw [← hrot z u u hu, mul_conj_of_norm_eq_one, ← hα_eq]
    rw [Metric.mem_sphere, dist_zero_right] at hu; exact hu
  have h2 : arcDist u w = arcDist (circleParam β) 1 := by
    rw [arcDist_comm u w, ← hrot w u u hu, mul_conj_of_norm_eq_one, ← hβ_eq]
    rw [Metric.mem_sphere, dist_zero_right] at hu; exact hu
  have h3 : arcDist z w = arcDist (circleParam (α - β)) 1 := by
    rw [← hrot z w u hu, ← hα_eq, ← hβ_eq]
    have hrot_β : circleParam α * starRingEnd ℂ (circleParam β) = circleParam (α - β) := by
      unfold circleParam
      have hconj : starRingEnd ℂ (Complex.exp (2 * Real.pi * β * Complex.I)) =
          Complex.exp (-(2 * Real.pi * β * Complex.I)) := by
        rw [← Complex.exp_conj]
        congr 1
        simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
        ring
      rw [hconj, ← Complex.exp_add]
      congr 1; push_cast; ring
    rw [← hrot (circleParam α) (circleParam β) (circleParam β) (circleParam_mem_sphere β),
      mul_conj_of_norm_eq_one (norm_circleParam β), hrot_β]
  rw [h1, h2, h3, arcDist_circleParam_one_eq_abs hα1 hα2, arcDist_circleParam_one_eq_abs hβ1 hβ2]
  calc arcDist (circleParam (α - β)) 1
      ≤ 2 * Real.pi * |α - β| := arcDist_circleParam_one_le (α - β)
    _ ≤ 2 * Real.pi * (|α| + |β|) := by
        gcongr
        exact abs_sub α β
    _ = 2 * Real.pi * |α| + 2 * Real.pi * |β| := by ring
where
  mul_conj_of_norm_eq_one {u : ℂ} (hu : ‖u‖ = 1) : u * starRingEnd ℂ u = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu, one_pow, Complex.ofReal_one]

/-- Normalized Haar measure of an arclength ball on `Metric.sphere (0 : ℂ) 1` is at most
`r / π` for `0 ≤ r`. -/
theorem haarCircle_arcBall_le {ζ : ℂ} (hζ : ζ ∈ Metric.sphere (0 : ℂ) 1)
    {r : ℝ} (hr : 0 ≤ r) :
    haarCircle {w ∈ Metric.sphere (0 : ℂ) 1 | arcDist ζ w ≤ r} ≤ ENNReal.ofReal (r / Real.pi) := by
  by_cases hr_pi : Real.pi ≤ r
  · have hle1 : haarCircle {w ∈ Metric.sphere (0 : ℂ) 1 | arcDist ζ w ≤ r} ≤ 1 :=
      prob_le_one
    have hge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (r / Real.pi) := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal ((one_le_div Real.pi_pos).mpr hr_pi)
    exact hle1.trans hge1
  push Not at hr_pi
  obtain ⟨t₀, _, _, ht₀⟩ := exists_param_half_of_mem_sphere hζ
  have hset_meas : MeasurableSet {w ∈ Metric.sphere (0 : ℂ) 1 | arcDist ζ w ≤ r} :=
    Metric.isClosed_sphere.measurableSet.inter
      (isClosed_le (continuous_const.mul (Real.continuous_arcsin.comp
        ((continuous_const.sub continuous_id).norm.div_const 2))) continuous_const).measurableSet
  rw [haarCircle_def, Measure.map_apply continuous_circleParam.measurable hset_meas]
  have hmp := AddCircle.measurePreserving_fract_add_Ioc (-t₀)
  let A : Set ℝ := {s ∈ Set.Icc (0 : ℝ) 1 | arcDist (circleParam s) 1 ≤ r}
  have hA_meas : MeasurableSet A :=
    measurableSet_Icc.inter
      (isClosed_le (continuous_const.mul (Real.continuous_arcsin.comp
        ((continuous_circleParam.sub continuous_const).norm.div_const 2)))
          continuous_const).measurableSet
  have hpre :
      (circleParam ⁻¹' {w ∈ Metric.sphere (0 : ℂ) 1 | arcDist ζ w ≤ r}) ∩ Set.Ioc (0 : ℝ) 1 =
      (fun t : ℝ ↦ Int.fract (t + -t₀)) ⁻¹' A ∩ Set.Ioc (0 : ℝ) 1 := by
    ext t
    simp only [A, mem_inter_iff, mem_preimage, Set.mem_ofPred_eq, circleParam_mem_sphere, true_and]
    refine and_congr_left fun _ ↦ ?_
    have hfr_mem : Int.fract (t + -t₀) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
    have hparam_fr : circleParam (Int.fract (t + -t₀)) = circleParam (t - t₀) := by
      have := circleParam_periodic (Int.fract (t + -t₀)) ⌊t + -t₀⌋
      simpa [Int.fract, sub_eq_add_neg] using this.symm
    have hdist_eq : arcDist ζ (circleParam t) = arcDist (circleParam (t - t₀)) 1 := by
      rw [← ht₀, arcDist_def, arcDist_def]
      congr 2
      have hsub : circleParam t₀ - circleParam t =
          circleParam t₀ * (1 - circleParam (t - t₀)) := by
        unfold circleParam
        rw [mul_sub, mul_one, ← Complex.exp_add]
        congr 2; push_cast; ring
      rw [hsub, norm_mul, norm_circleParam, one_mul, norm_sub_rev]
    rw [hdist_eq, ← hparam_fr]
    exact ⟨fun hle ↦ ⟨hfr_mem, hle⟩, fun ⟨_, hle⟩ ↦ hle⟩
  rw [Measure.restrict_apply' measurableSet_Ioc, hpre,
    ← Measure.restrict_apply' measurableSet_Ioc, hmp.measure_preimage hA_meas.nullMeasurableSet,
    Measure.restrict_apply hA_meas]
  have hsub_union : A ∩ Set.Ioc (0 : ℝ) 1 ⊆
      Set.Icc (0 : ℝ) (r / (2 * Real.pi)) ∪ Set.Icc (1 - r / (2 * Real.pi)) 1 := by
    intro s ⟨⟨⟨hs0, hs1⟩, hdist⟩, _⟩
    by_cases hhalf : s ≤ 1 / 2
    · left
      rw [arcDist_circleParam_one_eq_abs (by linarith) hhalf, abs_of_nonneg hs0] at hdist
      refine ⟨hs0, ?_⟩
      rwa [le_div_iff₀ (by positivity), mul_comm]
    · right
      push Not at hhalf
      have hper : circleParam s = circleParam (s - 1) := by
        have := circleParam_periodic (s - 1) 1
        simpa using this
      rw [hper, arcDist_circleParam_one_eq_abs (by linarith) (by linarith),
        abs_of_nonpos (by linarith), neg_sub] at hdist
      refine ⟨?_, hs1⟩
      have hle : 1 - s ≤ r / (2 * Real.pi) := by
        rw [le_div_iff₀ (by positivity), mul_comm]
        exact hdist
      linarith
  have hvol_le : volume (A ∩ Set.Ioc (0 : ℝ) 1) ≤ ENNReal.ofReal (r / Real.pi) := by
    calc volume (A ∩ Set.Ioc (0 : ℝ) 1)
        ≤ volume (Set.Icc (0 : ℝ) (r / (2 * Real.pi)) ∪
            Set.Icc (1 - r / (2 * Real.pi)) 1) := measure_mono hsub_union
      _ ≤ volume (Set.Icc (0 : ℝ) (r / (2 * Real.pi))) +
            volume (Set.Icc (1 - r / (2 * Real.pi)) 1) := measure_union_le _ _
      _ = ENNReal.ofReal (r / (2 * Real.pi) - 0) +
            ENNReal.ofReal (1 - (1 - r / (2 * Real.pi))) := by
          rw [Real.volume_Icc, Real.volume_Icc]
      _ = ENNReal.ofReal (r / Real.pi) := by
          simp only [sub_zero, sub_sub_cancel]
          rw [← ENNReal.ofReal_add (div_nonneg hr (by positivity)) (div_nonneg hr (by positivity))]
          congr 1
          ring
  exact hvol_le

end ArcDist

/-! ### Weak convergence on `ProbabilityMeasure (Metric.closedBall (0 : ℂ) 1)` -/

section WeakConvergence

/-- Package a probability measure `μ` on `ℂ` supported in `Metric.closedBall (0 : ℂ) 1` as a
`ProbabilityMeasure (Metric.closedBall (0 : ℂ) 1)`. -/
noncomputable def diskProbabilityMeasure (μ : Measure ℂ) [IsProbabilityMeasure μ]
    (hμ : μ (Metric.closedBall (0 : ℂ) 1)ᶜ = 0) :
    ProbabilityMeasure (Metric.closedBall (0 : ℂ) 1) :=
  ⟨Measure.comap Subtype.val μ, by
    refine ⟨?_⟩
    have hemb : MeasurableEmbedding (Subtype.val : Metric.closedBall (0 : ℂ) 1 → ℂ) :=
      MeasurableEmbedding.subtype_coe Metric.isClosed_closedBall.measurableSet
    rw [hemb.comap_apply, Set.image_univ, Subtype.range_val]
    calc μ (Metric.closedBall (0 : ℂ) 1)
        = μ (Metric.closedBall (0 : ℂ) 1) + μ (Metric.closedBall (0 : ℂ) 1)ᶜ := by
            rw [hμ, add_zero]
      _ = μ (Metric.closedBall (0 : ℂ) 1 ∪ (Metric.closedBall (0 : ℂ) 1)ᶜ) :=
            (measure_union disjoint_compl_right
              Metric.isClosed_closedBall.measurableSet.compl).symm
      _ = 1 := by simp⟩

/-- Pushforward of `diskProbabilityMeasure μ hμ` along `Subtype.val` recovers `μ`. -/
theorem map_subtypeVal_diskProbabilityMeasure (μ : Measure ℂ) [IsProbabilityMeasure μ]
    (hμ : μ (Metric.closedBall (0 : ℂ) 1)ᶜ = 0) :
    Measure.map Subtype.val (diskProbabilityMeasure μ hμ : Measure (Metric.closedBall (0 : ℂ) 1)) =
      μ := by
  have hemb : MeasurableEmbedding (Subtype.val : Metric.closedBall (0 : ℂ) 1 → ℂ) :=
    MeasurableEmbedding.subtype_coe Metric.isClosed_closedBall.measurableSet
  ext s hs
  rw [Measure.map_apply hemb.measurable hs, diskProbabilityMeasure, ProbabilityMeasure.coe_mk,
    hemb.comap_apply, Subtype.image_preimage_coe]
  refine le_antisymm (measure_mono Set.inter_subset_right) ?_
  calc μ s ≤ μ (Metric.closedBall (0 : ℂ) 1 ∩ s ∪ (Metric.closedBall (0 : ℂ) 1)ᶜ) :=
        measure_mono fun x hx ↦ by
          by_cases h : x ∈ Metric.closedBall (0 : ℂ) 1 <;> simp [hx, h]
    _ ≤ μ (Metric.closedBall (0 : ℂ) 1 ∩ s) + μ (Metric.closedBall (0 : ℂ) 1)ᶜ :=
        measure_union_le _ _
    _ = μ (Metric.closedBall (0 : ℂ) 1 ∩ s) := by rw [hμ, add_zero]

/-- Integration against `diskProbabilityMeasure μ hμ` agrees with integration against `μ`. -/
theorem integral_diskProbabilityMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure ℂ) [IsProbabilityMeasure μ] (hμ : μ (Metric.closedBall (0 : ℂ) 1)ᶜ = 0)
    {f : ℂ → E} (hf : AEStronglyMeasurable f μ) :
    ∫ x : Metric.closedBall (0 : ℂ) 1, f x
        ∂(diskProbabilityMeasure μ hμ : Measure (Metric.closedBall (0 : ℂ) 1)) =
      ∫ z : ℂ, f z ∂μ := by
  have hemb : MeasurableEmbedding (Subtype.val : Metric.closedBall (0 : ℂ) 1 → ℂ) :=
    MeasurableEmbedding.subtype_coe Metric.isClosed_closedBall.measurableSet
  have h1 : (∫ x : Metric.closedBall (0 : ℂ) 1, f x
      ∂(diskProbabilityMeasure μ hμ : Measure (Metric.closedBall (0 : ℂ) 1))) =
      ∫ z : ℂ, f z ∂Measure.map Subtype.val
        (diskProbabilityMeasure μ hμ : Measure (Metric.closedBall (0 : ℂ) 1)) := by
    refine (integral_map hemb.measurable.aemeasurable ?_).symm
    rwa [map_subtypeVal_diskProbabilityMeasure μ hμ]
  rw [h1, map_subtypeVal_diskProbabilityMeasure μ hμ]

/-- Every sequence in `ProbabilityMeasure (Metric.closedBall (0 : ℂ) 1)` admits a weakly
convergent subsequence (`lem:3-2`, `thm:3-3`). -/
theorem exists_subseq_tendsto_diskProbabilityMeasure
    (η : ℕ → ProbabilityMeasure (Metric.closedBall (0 : ℂ) 1)) :
    ∃ (σ : ProbabilityMeasure (Metric.closedBall (0 : ℂ) 1)) (φ : ℕ → ℕ),
      StrictMono φ ∧ Tendsto (η ∘ φ) atTop (𝓝 σ) := by
  have hseq : IsSeqCompact (Set.univ : Set (ProbabilityMeasure (Metric.closedBall (0 : ℂ) 1))) :=
    Dynamics.isSeqCompact_of_isCompact_probabilityMeasure Dynamics.isCompact_probabilityMeasure_univ
  obtain ⟨σ, _, φ, hφ_mono, hφ_lim⟩ := hseq (fun _ ↦ Set.mem_univ _)
  exact ⟨σ, φ, hφ_mono, hφ_lim⟩

/-- If every weakly convergent subsequence of `η : ℕ → ProbabilityMeasure (Metric.closedBall 0 1)`
converges to `σ`, then the full sequence `η` converges weakly to `σ` (`thm:3-5`). -/
theorem tendsto_of_all_subseq_tendsto_diskProbabilityMeasure
    {η : ℕ → ProbabilityMeasure (Metric.closedBall (0 : ℂ) 1)}
    {σ : ProbabilityMeasure (Metric.closedBall (0 : ℂ) 1)}
    (h : ∀ (φ : ℕ → ℕ) (μ : ProbabilityMeasure (Metric.closedBall (0 : ℂ) 1)),
      StrictMono φ → Tendsto (η ∘ φ) atTop (𝓝 μ) → μ = σ) :
    Tendsto η atTop (𝓝 σ) := by
  refine Filter.tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  obtain ⟨ks, hks_mono, hns_ks_mono⟩ := strictMono_subseq_of_tendsto_atTop hns
  obtain ⟨μ, ms, hms_mono, hμ_lim⟩ :=
    exists_subseq_tendsto_diskProbabilityMeasure (η ∘ (ns ∘ ks))
  have hfull_mono : StrictMono ((ns ∘ ks) ∘ ms) := hns_ks_mono.comp hms_mono
  have hμ_eq : μ = σ := h ((ns ∘ ks) ∘ ms) μ hfull_mono hμ_lim
  refine ⟨ks ∘ ms, ?_⟩
  simpa [Function.comp_def, hμ_eq] using hμ_lim

end WeakConvergence

end Papers.arxiv_2609_23804

end

