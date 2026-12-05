module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Filip Bělík, Akil Narayan, John Turnage,
   "Constructive Tchakaloff results and well-conditioned quadrature through randomized least
   squares", arXiv:2609.09506, https://arxiv.org/abs/2609.09506. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_09506.Concentration
public import Papers.arxiv_2609_09506.Subspaces

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Formalization Notes: Counterexamples and Sharp Repairs

Formalizes two genuine Case-1 source discrepancies in `arXiv:2609.09506` and their sharp repairs:
1. `lem:finite-K-isolated-zero` (`subspaces.tex:125-140`): missing exterior lower bound
   (`subspaces.tex:152`). Counterexample on `[-1, 1] ∪ [2, 3] ⊂ ℝ¹`; links to
   `isRelAdmissible_of_finite_K_isolated_zero` (`Subspaces.lean`).
2. `lem:quant-sample-complexity` (`preliminaries.tex:684-706`, `lemmas.tex:4-67`): pure `O(·)`
   bound fails as `σ → ∞`. Counterexample on `[0, 1]` (`r = 4`, `ξ = 1/2`), plus sharp repairs
   `quant_sample_complexity_of_le` (`σ ≤ σ₀`) and `quant_sample_complexity_unconditional`.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_09506

open MeasureTheory Filter ProbabilityTheory Complex
open scoped ENNReal NNReal Topology BigOperators Interval Matrix.Norms.L2Operator

attribute [local instance] Matrix.l2OpNormedAlgebraReal

/-! ### 1. Erratum 1: Isolated Zero Without Exterior Lower Bound (`lem:finite-K-isolated-zero`) -/

section IsolatedZeroCounterexample

private def equivEuc1 : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)

private lemma equivEuc1_apply (x : EuclideanSpace ℝ (Fin 1)) : equivEuc1 x = x 0 := rfl

private lemma volume_preserving_equivEuc1 : MeasurePreserving equivEuc1 volume volume :=
  (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1))

private lemma euc1_norm_eq_abs (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x 0| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, Real.sqrt_sq (abs_nonneg _)]

private lemma euc1_eq_zero_iff (x : EuclideanSpace ℝ (Fin 1)) : x = 0 ↔ x 0 = 0 :=
  ⟨fun h ↦ by simp [h], fun h ↦ by ext i; fin_cases i; exact h⟩

/-- Ambient domain `D = {x ∈ ℝ¹ | x₀ ∈ [-1, 1] ∪ [2, 3]}` for Erratum 1. -/
def isoZeroDomain : Set (EuclideanSpace ℝ (Fin 1)) :=
  { x | x 0 ∈ Set.Icc (-1 : ℝ) 1 ∪ Set.Icc 2 3 }

lemma isoZeroDomain_def :
    isoZeroDomain =
      { x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc (-1 : ℝ) 1 ∪ Set.Icc 2 3 } := by rfl

@[simp]
lemma mem_isoZeroDomain_iff (x : EuclideanSpace ℝ (Fin 1)) :
    x ∈ isoZeroDomain ↔ x 0 ∈ Set.Icc (-1 : ℝ) 1 ∪ Set.Icc 2 3 := by rfl

private lemma measurable_euc1_coord : Measurable (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) :=
  (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable

lemma measurableSet_isoZeroDomain : MeasurableSet isoZeroDomain :=
  measurable_euc1_coord (measurableSet_Icc.union measurableSet_Icc)

/-- Bounded Lebesgue density `1/3` on `isoZeroDomain` and `0` outside. -/
def isoZeroDensity (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  isoZeroDomain.indicator (fun _ ↦ 1 / 3) x

lemma isoZeroDensity_def :
    isoZeroDensity = isoZeroDomain.indicator (fun _ ↦ (1 / 3 : ℝ)) := by rfl

@[simp]
lemma isoZeroDensity_apply (x : EuclideanSpace ℝ (Fin 1)) :
    isoZeroDensity x = isoZeroDomain.indicator (fun _ ↦ (1 / 3 : ℝ)) x := by rfl

private lemma measurable_isoZeroDensity : Measurable isoZeroDensity :=
  measurable_const.indicator measurableSet_isoZeroDomain

private lemma isoZeroDensity_nonneg (x : EuclideanSpace ℝ (Fin 1)) : 0 ≤ isoZeroDensity x :=
  Set.indicator_nonneg (fun _ _ ↦ by norm_num) x

private lemma isoZeroDensity_le (x : EuclideanSpace ℝ (Fin 1)) : isoZeroDensity x ≤ 1 / 3 := by
  simp only [isoZeroDensity_apply, Set.indicator]; split_ifs <;> norm_num

/-- Probability measure `μ = (1/3) · vol|_D` on `EuclideanSpace ℝ (Fin 1)`. -/
def isoZeroMeasure : Measure (EuclideanSpace ℝ (Fin 1)) :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (isoZeroDensity x))

lemma isoZeroMeasure_def :
    isoZeroMeasure = volume.withDensity (fun x ↦ ENNReal.ofReal (isoZeroDensity x)) := by rfl

private lemma volume_isoZeroDomain : volume isoZeroDomain = 3 := by
  have hdisj : Disjoint (Set.Icc (-1 : ℝ) 1) (Set.Icc (2 : ℝ) 3) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.2, h2.1]
  rw [show isoZeroDomain = equivEuc1 ⁻¹' (Set.Icc (-1 : ℝ) 1 ∪ Set.Icc 2 3) from rfl,
    volume_preserving_equivEuc1.measure_preimage
      (measurableSet_Icc.union measurableSet_Icc).nullMeasurableSet,
    measure_union hdisj measurableSet_Icc, Real.volume_Icc, Real.volume_Icc]; norm_num

/-- `isoZeroMeasure` is a probability measure on `EuclideanSpace ℝ (Fin 1)`. -/
theorem isProbabilityMeasure_isoZeroMeasure : IsProbabilityMeasure isoZeroMeasure := ⟨by
  have hfun : (fun x : EuclideanSpace ℝ (Fin 1) ↦ ENNReal.ofReal (isoZeroDensity x)) =
      isoZeroDomain.indicator (fun _ ↦ ENNReal.ofReal (1 / 3)) := by
    ext x; by_cases hx : x ∈ isoZeroDomain <;> simp [isoZeroDensity_apply, hx]
  rw [isoZeroMeasure_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, hfun,
    lintegral_indicator measurableSet_isoZeroDomain, setLIntegral_const, volume_isoZeroDomain,
    show (3 : ℝ≥0∞) = ENNReal.ofReal 3 from by norm_num,
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 3)]; norm_num⟩

/-- Orthonormal two-function family `φ₀(x) = (3/2) |x₀|^{1/4} 1_{[-1,1]}(x₀)` and
`φ₁(x) = √3 1_{[2,3]}(x₀)`. -/
def isoZeroBasis : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℂ := fun i x ↦
  if i = 0 then
    if x 0 ∈ Set.Icc (-1 : ℝ) 1 then (((3 / 2 : ℝ) * |x 0| ^ (1 / 4 : ℝ) : ℝ) : ℂ) else 0
  else if x 0 ∈ Set.Icc (2 : ℝ) 3 then ((Real.sqrt 3 : ℝ) : ℂ) else 0

lemma isoZeroBasis_def : isoZeroBasis = fun i x ↦
    if i = 0 then
      if x 0 ∈ Set.Icc (-1 : ℝ) 1 then (((3 / 2 : ℝ) * |x 0| ^ (1 / 4 : ℝ) : ℝ) : ℂ) else 0
    else if x 0 ∈ Set.Icc (2 : ℝ) 3 then ((Real.sqrt 3 : ℝ) : ℂ) else 0 := by rfl

@[simp]
lemma isoZeroBasis_apply_zero (x : EuclideanSpace ℝ (Fin 1)) : isoZeroBasis 0 x =
    if x 0 ∈ Set.Icc (-1 : ℝ) 1 then (((3 / 2 : ℝ) * |x 0| ^ (1 / 4 : ℝ) : ℝ) : ℂ) else 0 := by
  rfl

@[simp]
lemma isoZeroBasis_apply_one (x : EuclideanSpace ℝ (Fin 1)) : isoZeroBasis 1 x =
    if x 0 ∈ Set.Icc (2 : ℝ) 3 then ((Real.sqrt 3 : ℝ) : ℂ) else 0 := by rfl

private lemma measurable_isoZeroBasis (i : Fin 2) : Measurable (isoZeroBasis i) := by
  fin_cases i
  · change Measurable (fun x ↦ isoZeroBasis 0 x); simp_rw [isoZeroBasis_apply_zero]
    exact Measurable.ite (measurable_euc1_coord measurableSet_Icc)
      (Complex.continuous_ofReal.measurable.comp (measurable_const.mul
        ((continuous_abs.measurable.comp measurable_euc1_coord).pow_const _)))
      measurable_const
  · change Measurable (fun x ↦ isoZeroBasis 1 x); simp_rw [isoZeroBasis_apply_one]
    exact Measurable.ite (measurable_euc1_coord measurableSet_Icc)
      measurable_const measurable_const

private lemma integral_isoZeroMeasure_eq_real_pieces {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : ℝ → E) (hf1 : IntegrableOn f (Set.Icc (-1 : ℝ) 1) volume)
    (hf2 : IntegrableOn f (Set.Icc (2 : ℝ) 3) volume) : ∫ x, f (x 0) ∂isoZeroMeasure =
      (1 / 3 : ℝ) • ((∫ t in Set.Icc (-1 : ℝ) 1, f t) + ∫ t in Set.Icc (2 : ℝ) 3, f t) := by
  have hm : AEMeasurable (fun x ↦ ENNReal.ofReal (isoZeroDensity x)) volume :=
    measurable_isoZeroDensity.ennreal_ofReal.aemeasurable
  rw [isoZeroMeasure_def, integral_withDensity_eq_integral_toReal_smul₀ hm
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  let g : ℝ → E := fun t ↦
    (1 / 3 : ℝ) • ((Set.Icc (-1 : ℝ) 1).indicator f t + (Set.Icc (2 : ℝ) 3).indicator f t)
  have hdisj : Disjoint (Set.Icc (-1 : ℝ) 1) (Set.Icc (2 : ℝ) 3) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.2, h2.1]
  have hfun : (fun x : EuclideanSpace ℝ (Fin 1) ↦
      (ENNReal.ofReal (isoZeroDensity x)).toReal • f (x 0)) = fun x ↦ g (equivEuc1 x) := by
    ext x; rw [ENNReal.toReal_ofReal (isoZeroDensity_nonneg x), isoZeroDensity_apply,
      equivEuc1_apply]; by_cases hx : x ∈ isoZeroDomain
    · rw [Set.indicator_of_mem hx]; rcases (mem_isoZeroDomain_iff x).mp hx with h1 | h2
      · simp [g, h1, Set.disjoint_left.mp hdisj h1]
      · simp [g, h2, Set.disjoint_right.mp hdisj h2]
    · have hnot := (mem_isoZeroDomain_iff x).not.mp hx; rw [Set.mem_union, not_or] at hnot
      simp [g, hx, hnot.1, hnot.2]
  rw [hfun, volume_preserving_equivEuc1.integral_comp']
  simp only [g, integral_smul, integral_add ((integrable_indicator_iff measurableSet_Icc).mpr hf1)
    ((integrable_indicator_iff measurableSet_Icc).mpr hf2), integral_indicator measurableSet_Icc]

private lemma intervalIntegral_abs_rpow_half : ∫ t in (-1 : ℝ)..1, |t| ^ (1 / 2 : ℝ) = 4 / 3 := by
  have hc : Continuous (fun t : ℝ ↦ |t| ^ (1 / 2 : ℝ)) :=
    continuous_abs.rpow_const fun _ ↦ Or.inr (by norm_num)
  have hhalf : ∫ t in (0 : ℝ)..1, |t| ^ (1 / 2 : ℝ) = 2 / 3 := by
    rw [intervalIntegral.integral_congr (g := fun t : ℝ ↦ t ^ (1 / 2 : ℝ)) fun t ht ↦ by
        rw [Set.uIcc_of_le zero_le_one] at ht; rw [abs_of_nonneg ht.1],
      _root_.integral_rpow (Or.inl (by norm_num))]; norm_num
  have hneg : ∫ t in (-1 : ℝ)..0, |t| ^ (1 / 2 : ℝ) = 2 / 3 := by
    have hcomp := intervalIntegral.integral_comp_neg
      (f := fun t : ℝ ↦ |t| ^ (1 / 2 : ℝ)) (a := -1) (b := 0)
    simp only [abs_neg, neg_zero, neg_neg] at hcomp; rw [hcomp, hhalf]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-1) 0)
    (hc.intervalIntegrable 0 1), hneg, hhalf]; norm_num

/-- The two-function basis `isoZeroBasis` is `L²(isoZeroMeasure)`-orthonormal. -/
theorem isL2Orthonormal_isoZero : IsL2Orthonormal isoZeroMeasure isoZeroBasis := by
  have : IsProbabilityMeasure isoZeroMeasure := isProbabilityMeasure_isoZeroMeasure
  have hmem : ∀ i : Fin 2, MemLp (isoZeroBasis i) 2 isoZeroMeasure := fun i ↦
    MemLp.of_bound (measurable_isoZeroBasis i).aestronglyMeasurable 2 (ae_of_all _ fun x ↦ by
      fin_cases i
      · change ‖isoZeroBasis 0 x‖ ≤ 2; rw [isoZeroBasis_apply_zero]; split_ifs with h
        · have hr := Real.rpow_le_one (abs_nonneg (x 0)) (abs_le.mpr ⟨h.1, h.2⟩)
            (by norm_num : (0 : ℝ) ≤ 1 / 4)
          rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]; linarith
        · norm_num
      · change ‖isoZeroBasis 1 x‖ ≤ 2; rw [isoZeroBasis_apply_one]; split_ifs
        · rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
          exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
        · norm_num)
  rw [isL2Orthonormal_def]; refine ⟨measurable_isoZeroBasis, hmem, fun i j ↦ ?_⟩
  have hdisj : ∀ t : ℝ, ¬ (t ∈ Set.Icc (-1 : ℝ) 1 ∧ t ∈ Set.Icc (2 : ℝ) 3) :=
    fun t ⟨h1, h2⟩ ↦ by linarith [h1.2, h2.1]
  fin_cases i <;> fin_cases j <;> simp only [↓reduceIte]
  · let f0 : ℝ → ℂ := fun t ↦
      if t ∈ Set.Icc (-1 : ℝ) 1 then (((9 / 4 : ℝ) * |t| ^ (1 / 2 : ℝ) : ℝ) : ℂ) else 0
    have hfun : (fun x ↦ star (isoZeroBasis 0 x) * isoZeroBasis 0 x) = fun x ↦ f0 (x 0) := by
      ext x; rw [isoZeroBasis_apply_zero]; by_cases h : x 0 ∈ Set.Icc (-1 : ℝ) 1
      · simp only [h, ↓reduceIte, f0, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
        congr 1; rw [show (3 / 2 : ℝ) * |x 0| ^ (1 / 4 : ℝ) * ((3 / 2 : ℝ) *
            |x 0| ^ (1 / 4 : ℝ)) = (9 / 4 : ℝ) * (|x 0| ^ (1 / 4 : ℝ) *
            |x 0| ^ (1 / 4 : ℝ)) by ring, ← Real.rpow_add' (abs_nonneg _) (by norm_num)]
        norm_num
      · simp only [h, ↓reduceIte, f0, mul_zero, star_zero]
    have hf0_z : ∀ t ∈ Set.Icc (2 : ℝ) 3, f0 t = 0 := fun t ht ↦ by
      simp only [f0, ite_eq_right_iff.mpr fun h1 ↦ absurd ⟨h1, ht⟩ (hdisj t)]
    have hf0_c : Continuous (fun t : ℝ ↦ (((9 / 4 : ℝ) * |t| ^ (1 / 2 : ℝ) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (continuous_const.mul (continuous_abs.rpow_const fun _ ↦
        Or.inr (by norm_num)))
    have hf0_1 : IntegrableOn f0 (Set.Icc (-1 : ℝ) 1) volume :=
      hf0_c.continuousOn.integrableOn_Icc.congr_fun
        (fun t ht ↦ by simp only [f0, ht, ↓reduceIte]) measurableSet_Icc
    have hi1 : ∫ t in Set.Icc (-1 : ℝ) 1, f0 t = (3 : ℂ) := by
      rw [setIntegral_congr_fun measurableSet_Icc
          (g := fun t : ℝ ↦ (((9 / 4 : ℝ) * |t| ^ (1 / 2 : ℝ) : ℝ) : ℂ))
          (fun t ht ↦ by simp only [f0, ht, ↓reduceIte]),
        integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
        intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul,
        intervalIntegral_abs_rpow_half]; norm_num
    change ∫ x, star (isoZeroBasis 0 x) * isoZeroBasis 0 x ∂isoZeroMeasure = 1
    rw [hfun, integral_isoZeroMeasure_eq_real_pieces f0 hf0_1
      (integrableOn_zero.congr_fun (fun t ht ↦ (hf0_z t ht).symm) measurableSet_Icc), hi1,
      setIntegral_eq_zero_of_forall_eq_zero hf0_z, add_zero, Complex.real_smul]; norm_num
  · change ∫ x, star (isoZeroBasis 0 x) * isoZeroBasis 1 x ∂isoZeroMeasure = 0
    refine integral_eq_zero_of_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only; rw [isoZeroBasis_apply_zero, isoZeroBasis_apply_one]; split_ifs with h1 h2
    · exact absurd ⟨h1, h2⟩ (hdisj (x 0))
    all_goals simp
  · change ∫ x, star (isoZeroBasis 1 x) * isoZeroBasis 0 x ∂isoZeroMeasure = 0
    refine integral_eq_zero_of_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only; rw [isoZeroBasis_apply_zero, isoZeroBasis_apply_one]; split_ifs with h1 h2
    · exact absurd ⟨h2, h1⟩ (hdisj (x 0))
    all_goals simp
  · let f1 : ℝ → ℂ := fun t ↦ if t ∈ Set.Icc (2 : ℝ) 3 then (3 : ℂ) else 0
    have hfun : (fun x ↦ star (isoZeroBasis 1 x) * isoZeroBasis 1 x) = fun x ↦ f1 (x 0) := by
      ext x; rw [isoZeroBasis_apply_one]; by_cases h : x 0 ∈ Set.Icc (2 : ℝ) 3
      · simp only [h, ↓reduceIte, f1, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
        rw [Real.mul_self_sqrt (by norm_num)]; norm_num
      · simp only [h, ↓reduceIte, f1, mul_zero, star_zero]
    have hf1_z : ∀ t ∈ Set.Icc (-1 : ℝ) 1, f1 t = 0 := fun t ht ↦ by
      simp only [f1, ite_eq_right_iff.mpr fun h2 ↦ absurd ⟨ht, h2⟩ (hdisj t)]
    have hf1_2 : IntegrableOn f1 (Set.Icc (2 : ℝ) 3) volume :=
      (continuousOn_const (c := (3 : ℂ))).integrableOn_Icc.congr_fun
        (fun t ht ↦ by simp only [f1, ht, ↓reduceIte]) measurableSet_Icc
    have hi2 : ∫ t in Set.Icc (2 : ℝ) 3, f1 t = (3 : ℂ) := by
      rw [setIntegral_congr_fun measurableSet_Icc (g := fun _ ↦ (3 : ℂ))
          (fun t ht ↦ by simp only [f1, ht, ↓reduceIte]),
        setIntegral_const, Real.volume_real_Icc]; norm_num
    change ∫ x, star (isoZeroBasis 1 x) * isoZeroBasis 1 x ∂isoZeroMeasure = 1
    rw [hfun, integral_isoZeroMeasure_eq_real_pieces f1
      (integrableOn_zero.congr_fun (fun t ht ↦ (hf1_z t ht).symm) measurableSet_Icc) hf1_2,
      setIntegral_eq_zero_of_forall_eq_zero hf1_z, hi2, zero_add, Complex.real_smul]; norm_num

/-- Riesz functional `L(v) = ∫ star(φ₀) v dμ` with Riesz representer `φ₀`. -/
def isoZeroLfn : trialSubmodule isoZeroBasis →ₗ[ℂ] ℂ where
  toFun v := ∫ x, star (isoZeroBasis 0 x) * v.1 x ∂isoZeroMeasure
  map_add' u v := by
    have hi (w : trialSubmodule isoZeroBasis) := trialSubmodule_integrable_conj_mul
      isL2Orthonormal_isoZero (basis_mem_trialSubmodule isoZeroBasis 0) w.2
    simpa only [Submodule.coe_add, Pi.add_apply, mul_add] using integral_add (hi u) (hi v)
  map_smul' c v := by
    simpa [mul_left_comm, smul_eq_mul] using
      integral_const_mul c (fun x ↦ star (isoZeroBasis 0 x) * v.1 x)

@[simp]
lemma isoZeroLfn_apply (v : trialSubmodule isoZeroBasis) :
    isoZeroLfn v = ∫ x, star (isoZeroBasis 0 x) * v.1 x ∂isoZeroMeasure := by rfl

private lemma isoZeroLfn_basis :
    isoZeroLfn ⟨isoZeroBasis 0, basis_mem_trialSubmodule isoZeroBasis 0⟩ = 1 ∧
    isoZeroLfn ⟨isoZeroBasis 1, basis_mem_trialSubmodule isoZeroBasis 1⟩ = 0 :=
  ⟨by simpa [isoZeroLfn_apply] using isL2Orthonormal_isoZero.integral_conj_mul 0 0,
   by simpa [isoZeroLfn_apply] using isL2Orthonormal_isoZero.integral_conj_mul 0 1⟩

/-- The Riesz representer of `isoZeroLfn` is `isoZeroBasis 0`. -/
theorem rieszRep_isoZero : rieszRep isoZeroBasis isoZeroLfn = isoZeroBasis 0 := by
  rw [rieszRep_def, Fin.sum_univ_two, momentVector_def]
  obtain ⟨h0, h1⟩ := isoZeroLfn_basis; dsimp only; rw [h0, h1]; simp

/-- The dual operator norm of `isoZeroLfn` is `1`. -/
theorem funcOpNorm_isoZero : funcOpNorm isoZeroMeasure isoZeroBasis isoZeroLfn = 1 := by
  rw [funcOpNorm_eq_norm_momentVector isL2Orthonormal_isoZero, Fin.sum_univ_two, momentVector_def]
  obtain ⟨h0, h1⟩ := isoZeroLfn_basis; dsimp only; rw [h0, h1]; simp

/-- **Erratum 1 counterexample (`lem:finite-K-isolated-zero`)**: all literal compiled hypotheses
of `lem:finite-K-isolated-zero` hold in dimension `d = 1` with `c = 0`, `α = 1/4 < 1/2`,
`K < ∞`, `Q < ∞`, and bounded Lebesgue density `1/3`, yet relative admissibility fails because
`L = 0` and `k > 0` on the positive-measure exterior component `[2, 3]`. -/
theorem counterexample_finite_K_isolated_zero :
    ∃ (D : Set (EuclideanSpace ℝ (Fin 1))) (μ : Measure (EuclideanSpace ℝ (Fin 1)))
      (_ : IsProbabilityMeasure μ) (φ : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℂ)
      (Lfn : trialSubmodule φ →ₗ[ℂ] ℂ) (τsq w : EuclideanSpace ℝ (Fin 1) → ℝ)
      (c : EuclideanSpace ℝ (Fin 1)) (r₀ α : ℝ),
      MeasurableSet D ∧ μ Dᶜ = 0 ∧ c ∈ interior D ∧
      IsL2Orthonormal μ φ ∧ Lfn ≠ 0 ∧ IsSamplingDensity μ φ τsq ∧
      christoffelEssSup μ φ ≠ ⊤ ∧ samplingParamQ μ φ τsq ≠ ⊤ ∧
      0 < r₀ ∧ 0 < α ∧ α < (1 : ℝ) / 2 ∧
      rieszRep φ Lfn c = 0 ∧
      (∀ x ∈ Metric.ball c r₀ \ {c}, rieszRep φ Lfn x ≠ 0) ∧
      (∃ C > 0, ∀ x ∈ Metric.ball c r₀,
        C * ‖x - c‖ ^ α ≤ ‖rieszRep φ Lfn x‖ / funcOpNorm μ φ Lfn) ∧
      (Measurable w ∧ (∀ x, 0 ≤ w x ∧ w x ≤ 1 / 3) ∧
        samplingMeasure μ τsq = volume.withDensity (fun x ↦ ENNReal.ofReal (w x))) ∧
      (∃ C_ρ ≥ 0, ∀ s ⊆ D ∩ Metric.ball c r₀, MeasurableSet s →
        (samplingMeasure μ τsq).real s ≤ C_ρ * volume.real s) ∧
      ¬ IsRelAdmissible μ φ Lfn τsq := by
  have hprob := isProbabilityMeasure_isoZeroMeasure
  have hφ := isL2Orthonormal_isoZero
  let τsq : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 1
  have hD_null : isoZeroMeasure isoZeroDomainᶜ = 0 := by
    rw [isoZeroMeasure_def, withDensity_apply _ measurableSet_isoZeroDomain.compl,
      setLIntegral_eq_zero_iff measurableSet_isoZeroDomain.compl
        measurable_isoZeroDensity.ennreal_ofReal]
    filter_upwards with x hx
    rw [isoZeroDensity_apply, Set.indicator_of_notMem hx, ENNReal.ofReal_zero]
  have h0_int : (0 : EuclideanSpace ℝ (Fin 1)) ∈ interior isoZeroDomain :=
    mem_interior.mpr ⟨Metric.ball 0 1, fun x hx ↦ by
      rw [Metric.mem_ball, dist_zero_right, euc1_norm_eq_abs, abs_lt] at hx
      exact Or.inl ⟨hx.1.le, hx.2.le⟩, Metric.isOpen_ball, Metric.mem_ball_self one_pos⟩
  have hL_ne : isoZeroLfn ≠ 0 := fun h0 ↦ by
    have h1 := funcOpNorm_isoZero
    rw [h0, (funcOpNorm_eq_zero_iff hφ 0).mpr rfl] at h1; norm_num at h1
  have hτ : IsSamplingDensity isoZeroMeasure isoZeroBasis τsq := by
    rw [isSamplingDensity_def]
    exact ⟨measurable_const, fun _ ↦ zero_le_one, integrable_const 1, by simp [τsq],
      ae_of_all _ fun _ h ↦ absurd h one_ne_zero⟩
  have hk_bdd : ∀ x : EuclideanSpace ℝ (Fin 1), christoffel isoZeroBasis x ≤ 6 := fun x ↦ by
    rw [christoffel_def, Fin.sum_univ_two]
    have h0_le : ‖isoZeroBasis 0 x‖ ^ 2 ≤ 3 := by
      rw [isoZeroBasis_apply_zero]; split_ifs with h
      · have hr := Real.rpow_le_one (abs_nonneg (x 0)) (abs_le.mpr ⟨h.1, h.2⟩)
          (by norm_num : (0 : ℝ) ≤ 1 / 4)
        rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        have h1 := mul_le_of_le_one_right (by norm_num : (0 : ℝ) ≤ 3 / 2) hr
        have hnn : 0 ≤ (3 / 2 : ℝ) * |x 0| ^ (1 / 4 : ℝ) := by positivity
        have hsq := sq_le_sq' (by linarith) h1; linarith
      · norm_num
    have h1_le : ‖isoZeroBasis 1 x‖ ^ 2 ≤ 3 := by
      rw [isoZeroBasis_apply_one]; split_ifs
      · rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          Real.sq_sqrt (by norm_num)]
      · norm_num
    linarith
  have hK : christoffelEssSup isoZeroMeasure isoZeroBasis ≠ ⊤ := by
    rw [christoffelEssSup_def]; exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (essSup_le_of_ae_le _ (ae_of_all _ fun x ↦ ENNReal.ofReal_le_ofReal (hk_bdd x)))
  have hρ_eq : samplingMeasure isoZeroMeasure τsq = isoZeroMeasure := by
    rw [samplingMeasure_def]; simp [τsq]
  have hQ : samplingParamQ isoZeroMeasure isoZeroBasis τsq ≠ ⊤ := by
    rw [samplingParamQ_def, hρ_eq]; exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (essSup_le_of_ae_le _ (ae_of_all _ fun x ↦ by
        simp only [τsq, ENNReal.ofReal_one, div_one]; exact ENNReal.ofReal_le_ofReal (hk_bdd x)))
  have hL0 : rieszRep isoZeroBasis isoZeroLfn 0 = 0 := by simp [rieszRep_isoZero]
  have hL_ball_ne : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1 \ {0},
      rieszRep isoZeroBasis isoZeroLfn x ≠ 0 := fun x ⟨hx_ball, hx_ne⟩ ↦ by
    rw [Metric.mem_ball, dist_zero_right, euc1_norm_eq_abs, abs_lt] at hx_ball
    have hx0 : x 0 ≠ 0 := fun h0 ↦ hx_ne (by simp [(euc1_eq_zero_iff x).mpr h0])
    rw [rieszRep_isoZero, isoZeroBasis_apply_zero,
      ite_eq_left_iff.mpr fun h ↦ absurd ⟨hx_ball.1.le, hx_ball.2.le⟩ h, Complex.ofReal_ne_zero]
    exact mul_ne_zero (by norm_num) (Real.rpow_pos_of_pos (abs_pos.mpr hx0) _).ne'
  have hL_low : ∃ C > 0, ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1,
      C * ‖x - 0‖ ^ (1 / 4 : ℝ) ≤ ‖rieszRep isoZeroBasis isoZeroLfn x‖ /
        funcOpNorm isoZeroMeasure isoZeroBasis isoZeroLfn := by
    refine ⟨3 / 2, by norm_num, fun x hx ↦ ?_⟩
    rw [Metric.mem_ball, dist_zero_right, euc1_norm_eq_abs, abs_lt] at hx
    rw [rieszRep_isoZero, isoZeroBasis_apply_zero, ite_eq_left_iff.mpr fun h ↦
        absurd ⟨hx.1.le, hx.2.le⟩ h, funcOpNorm_isoZero, div_one, sub_zero, euc1_norm_eq_abs,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hdens_sub : ∃ C_ρ ≥ 0, ∀ s ⊆ isoZeroDomain ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1,
      MeasurableSet s → (samplingMeasure isoZeroMeasure τsq).real s ≤ C_ρ * volume.real s := by
    refine ⟨1 / 3, by norm_num, fun s hs hsm ↦ ?_⟩
    have hvn := ne_top_of_le_ne_top (measure_ball_ne_top (μ := volume))
      (measure_mono (hs.trans Set.inter_subset_right))
    rw [hρ_eq, measureReal_def, isoZeroMeasure_def, withDensity_apply _ hsm]
    refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hvn)
      ((setLIntegral_mono' hsm fun x _ ↦ ENNReal.ofReal_le_ofReal (isoZeroDensity_le x)).trans_eq
        (setLIntegral_const s _))).trans_eq ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num), measureReal_def]
  have hnot_adm : ¬ IsRelAdmissible isoZeroMeasure isoZeroBasis isoZeroLfn τsq := by
    intro hadm; have hnull := relTailProb_necessary_null hφ hL_ne hτ hadm
    let S23 : Set (EuclideanSpace ℝ (Fin 1)) := { x | x 0 ∈ Set.Icc (2 : ℝ) 3 }
    have hsub : S23 ⊆ { x | rieszRep isoZeroBasis isoZeroLfn x = 0 ∧
        0 < christoffel isoZeroBasis x } := fun x (hx : x 0 ∈ Set.Icc (2 : ℝ) 3) ↦ by
      have h0 : rieszRep isoZeroBasis isoZeroLfn x = 0 := by
        rw [rieszRep_isoZero, isoZeroBasis_apply_zero]
        exact ite_eq_right_iff.mpr fun h1 ↦ by linarith [h1.2, hx.1]
      refine ⟨h0, ?_⟩
      rw [christoffel_def, Fin.sum_univ_two]
      have h1_val : ‖isoZeroBasis 1 x‖ ^ 2 = 3 := by
        rw [isoZeroBasis_apply_one, ite_eq_left_iff.mpr fun h ↦ absurd hx h, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by norm_num)]
      linarith [sq_nonneg ‖isoZeroBasis 0 x‖]
    have hS23m : MeasurableSet S23 := measurable_euc1_coord measurableSet_Icc
    have hS23_pos : isoZeroMeasure S23 ≠ 0 := by
      rw [isoZeroMeasure_def, withDensity_apply _ hS23m,
        setLIntegral_congr_fun hS23m fun x (hx : x 0 ∈ Set.Icc (2 : ℝ) 3) ↦ by
          rw [isoZeroDensity_apply, Set.indicator_of_mem (Or.inr hx)],
        setLIntegral_const, show S23 = equivEuc1 ⁻¹' Set.Icc (2 : ℝ) 3 from rfl,
        volume_preserving_equivEuc1.measure_preimage measurableSet_Icc.nullMeasurableSet,
        Real.volume_Icc]; norm_num
    rw [hρ_eq] at hnull; exact hS23_pos (measure_mono_null hsub hnull)
  exact ⟨isoZeroDomain, isoZeroMeasure, hprob, isoZeroBasis, isoZeroLfn, τsq, isoZeroDensity,
    0, 1, 1 / 4, measurableSet_isoZeroDomain, hD_null, h0_int, hφ, hL_ne, hτ, hK, hQ,
    one_pos, by norm_num, by norm_num, hL0, hL_ball_ne, hL_low,
    ⟨measurable_isoZeroDensity, fun x ↦ ⟨isoZeroDensity_nonneg x, isoZeroDensity_le x⟩, hρ_eq⟩,
    hdens_sub, hnot_adm⟩

/-- Failure of the exterior lower bound hypothesis of `isRelAdmissible_of_finite_K_isolated_zero`
on `(isoZeroDomain, isoZeroMeasure, isoZeroBasis, isoZeroLfn)` over `isoZeroDomain \ B(0, 1)`. -/
theorem isoZero_fails_exterior_lower_bound :
    ¬ ∃ L_ext > 0, ∀ x ∈ isoZeroDomain \ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1,
      L_ext * funcOpNorm isoZeroMeasure isoZeroBasis isoZeroLfn ≤
        ‖rieszRep isoZeroBasis isoZeroLfn x‖ := by
  rintro ⟨L_ext, hLext_pos, hbd⟩
  let x₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (2 : ℝ))
  have h1 := hbd x₀ ⟨Or.inr ⟨by norm_num, by norm_num⟩, by
    rw [Metric.mem_ball, dist_zero_right, euc1_norm_eq_abs]; change ¬ |(2 : ℝ)| < 1; norm_num⟩
  have hx₀_not : x₀ 0 ∉ Set.Icc (-1 : ℝ) 1 := by
    change (2 : ℝ) ∉ Set.Icc (-1 : ℝ) 1; rintro ⟨_, h2⟩; norm_num at h2
  rw [funcOpNorm_isoZero, mul_one, rieszRep_isoZero, isoZeroBasis_apply_zero,
    ite_eq_right_iff.mpr fun h ↦ absurd h hx₀_not, norm_zero] at h1; linarith

end IsolatedZeroCounterexample

/-! ### 2. Erratum 2: Quantitative Sample Complexity Failure as `σ → ∞` and Sharp Repairs -/

section QuantitativeSampleComplexity

/-- Uniform measure on `[0, 1]` for the `lem:quant-sample-complexity` counterexample. -/
def quantCounterMeasure : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)

lemma quantCounterMeasure_def :
    quantCounterMeasure = volume.restrict (Set.Icc (0 : ℝ) 1) := by rfl

theorem isProbabilityMeasure_quantCounterMeasure : IsProbabilityMeasure quantCounterMeasure := ⟨by
  rw [quantCounterMeasure_def, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
    Real.volume_Icc]; norm_num⟩

/-- Constant unit orthonormal singleton basis `φ₀ ≡ 1`. -/
def quantCounterBasis : Fin 1 → ℝ → ℂ := fun _ _ ↦ 1

lemma quantCounterBasis_def : quantCounterBasis = fun (_ : Fin 1) (_ : ℝ) ↦ (1 : ℂ) := by rfl

@[simp]
lemma quantCounterBasis_apply (i : Fin 1) (x : ℝ) : quantCounterBasis i x = 1 := by rfl

/-- **Markov tail inequality** for `(cos γ)⁻¹ ∈ L^r_ρ`: for `0 < J` and `0 < r`,
`p_J ≤ C_r * J^{-r/2}`. -/
theorem relTailProb_le_integral_inv_rpow {D : Type*} [MeasurableSpace D]
    {μ : Measure D} {N : ℕ} {φ : Fin N → D → ℂ} (hφ : IsL2Orthonormal μ φ)
    (Lfn : trialSubmodule φ →ₗ[ℂ] ℂ) {τsq : D → ℝ} (hτ : IsSamplingDensity μ φ τsq)
    {r J : ℝ} (hr : 0 < r) (hJ : 0 < J)
    (hpos_ae : ∀ᵐ x ∂samplingMeasure μ τsq, 0 < cosGamma μ φ Lfn x)
    (hint_r : Integrable (fun x ↦ (cosGamma μ φ Lfn x)⁻¹ ^ r) (samplingMeasure μ τsq)) :
    relTailProb μ φ Lfn τsq J ≤
      (∫ x, (cosGamma μ φ Lfn x)⁻¹ ^ r ∂samplingMeasure μ τsq) * J ^ (-(r / 2)) := by
  let ρ := samplingMeasure μ τsq
  have : IsProbabilityMeasure ρ := isProbabilityMeasure_samplingMeasure hτ
  let E : Set D := { x : D | cosGamma μ φ Lfn x ≤ J ^ (-(1 / 2 : ℝ)) }
  have hEm : MeasurableSet E := (measurable_cosGamma hφ Lfn) measurableSet_Iic
  have hae_le : ∀ᵐ x ∂ρ, E.indicator (fun _ : D ↦ J ^ (r / 2)) x ≤
      (cosGamma μ φ Lfn x)⁻¹ ^ r := by
    filter_upwards [hpos_ae] with x hcx; by_cases hxE : x ∈ E
    · rw [Set.indicator_of_mem hxE]
      have hx_le : cosGamma μ φ Lfn x ≤ (J ^ (1 / 2 : ℝ))⁻¹ := by
        simpa [E, Real.rpow_neg hJ.le] using hxE
      have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg hJ.le _)
        ((le_inv_comm₀ hcx (Real.rpow_pos_of_pos hJ _)).mp hx_le) hr.le
      rwa [← Real.rpow_mul hJ.le, show (1 / 2 : ℝ) * r = r / 2 by ring] at hrpow
    · rw [Set.indicator_of_notMem hxE]; exact Real.rpow_nonneg (inv_nonneg.mpr hcx.le) _
  have hmono := integral_mono_ae ((integrable_const _).indicator hEm) hint_r hae_le
  rw [integral_indicator_const _ hEm, smul_eq_mul, mul_comm, ← relTailProb_eq_measureReal]
    at hmono
  exact ((le_mul_inv_iff₀ (Real.rpow_pos_of_pos hJ _)).mpr
    (hmono.trans_eq' (mul_comm _ _))).trans_eq (by rw [← Real.rpow_neg hJ.le])

/-- **Sufficient `L^r_ρ` criterion (`r ≥ 2`)** for relative admissibility. -/
theorem isRelAdmissible_of_integrable_inv_rpow {D : Type*} [MeasurableSpace D]
    {μ : Measure D} {N : ℕ} {φ : Fin N → D → ℂ} (hφ : IsL2Orthonormal μ φ)
    (Lfn : trialSubmodule φ →ₗ[ℂ] ℂ) {τsq : D → ℝ} (hτ : IsSamplingDensity μ φ τsq)
    (hQ : samplingParamQ μ φ τsq ≠ ⊤) {r : ℝ} (hr : 2 ≤ r)
    (hpos_ae : ∀ᵐ x ∂samplingMeasure μ τsq, 0 < cosGamma μ φ Lfn x)
    (hint_r : Integrable (fun x ↦ (cosGamma μ φ Lfn x)⁻¹ ^ r) (samplingMeasure μ τsq)) :
    IsRelAdmissible μ φ Lfn τsq := by
  refine isRelAdmissible_of_memLp_inv hφ Lfn hτ hQ hpos_ae ?_
  have hm_inv : Measurable (fun x ↦ (cosGamma μ φ Lfn x)⁻¹) := (measurable_cosGamma hφ Lfn).inv
  rw [memLp_two_iff_integrable_sq hm_inv.aestronglyMeasurable]
  refine hint_r.mono' (hm_inv.pow_const 2).aestronglyMeasurable ?_
  filter_upwards [hpos_ae] with x hcx
  have h1 : 1 ≤ (cosGamma μ φ Lfn x)⁻¹ := (one_le_inv₀ hcx).mpr (cosGamma_le_one hφ Lfn x)
  rw [Real.norm_of_nonneg (sq_nonneg _), ← Real.rpow_natCast, Nat.cast_ofNat]
  exact Real.rpow_le_rpow_of_exponent_le h1 hr

/-- **Erratum 2 counterexample (`lem:quant-sample-complexity`)**: on `[0, 1]` with `N = 1`,
`φ₀ ≡ 1`, `L = ∫ · dμ`, `τ² ≡ 1`, `r = 4 > 2`, and `ξ = 1 / 2`, we have `Q = 1`, `cos γ ≡ 1`,
`C_4 = 1 < ∞`, and relative admissibility, yet no uniform constant `C > 0` makes the claimed
`O((C_r / ξ)^{2/(r-2)} ((Q / σ²) log(4N / ξ))^{r/(r-2)})` bound hold for all `σ > 0`. -/
theorem counterexample_quant_sample_complexity :
    ∃ (μ : Measure ℝ) (_ : IsProbabilityMeasure μ) (φ : Fin 1 → ℝ → ℂ)
      (Lfn : trialSubmodule φ →ₗ[ℂ] ℂ) (τsq : ℝ → ℝ) (r ξ : ℝ),
      2 < r ∧ 0 < ξ ∧ ξ < 1 ∧
      IsL2Orthonormal μ φ ∧ Lfn ≠ 0 ∧ IsSamplingDensity μ φ τsq ∧
      samplingParamQ μ φ τsq ≠ ⊤ ∧ (samplingParamQ μ φ τsq).toReal = 1 ∧
      (∀ x, cosGamma μ φ Lfn x = 1) ∧
      Integrable (fun x ↦ (cosGamma μ φ Lfn x)⁻¹ ^ r) (samplingMeasure μ τsq) ∧
      ∫ x, (cosGamma μ φ Lfn x)⁻¹ ^ r ∂samplingMeasure μ τsq = 1 ∧
      IsRelAdmissible μ φ Lfn τsq ∧
      (¬ ∃ C > 0, ∀ σ > 0, ∃ J : ℝ, 1 ≤ J ∧ ∃ M : ℕ, 0 < M ∧
        (6 * (samplingParamQ μ φ τsq).toReal * J / σ ^ 2) *
          Real.log (4 * (1 : ℝ) / ξ) ≤ (M : ℝ) ∧
        (M : ℝ) ≤ (7 * (samplingParamQ μ φ τsq).toReal * J / σ ^ 2) *
          Real.log (4 * (1 : ℝ) / ξ) ∧
        1 - ξ < (Measure.pi fun _ : Fin M ↦ samplingMeasure μ τsq).real
          { ω : Fin M → ℝ |
            IsUnit (empGramian φ τsq ω) ∧
            IsExactOnV φ Lfn ω (lsWeights φ Lfn τsq ω) ∧
            ∀ m : Fin M,
              ‖(M : ℂ) * lsWeights φ Lfn τsq ω m - refWeight φ Lfn τsq (ω m)‖ ≤
                σ * ‖refWeight φ Lfn τsq (ω m)‖ } ∧
        (M : ℝ) ≤ C *
          (((∫ x, (cosGamma μ φ Lfn x)⁻¹ ^ r ∂samplingMeasure μ τsq) / ξ) ^ (2 / (r - 2))) *
          (((samplingParamQ μ φ τsq).toReal / σ ^ 2) *
            Real.log (4 * (1 : ℝ) / ξ)) ^ (r / (r - 2))) ∧
      (∀ C > 0, ∃ σ > 0, ∀ M : ℕ, 0 < M →
        C * (((∫ x, (cosGamma μ φ Lfn x)⁻¹ ^ r ∂samplingMeasure μ τsq) / ξ) ^ (2 / (r - 2))) *
          (((samplingParamQ μ φ τsq).toReal / σ ^ 2) *
            Real.log (4 * (1 : ℝ) / ξ)) ^ (r / (r - 2)) < (M : ℝ)) := by
  have hprob := isProbabilityMeasure_quantCounterMeasure
  have hφ : IsL2Orthonormal quantCounterMeasure quantCounterBasis := by
    rw [isL2Orthonormal_def]
    refine ⟨fun _ ↦ measurable_const, fun _ ↦ memLp_const 1, fun i j ↦ ?_⟩
    obtain rfl : i = j := Subsingleton.elim i j; simp [quantCounterBasis_apply]
  obtain ⟨hint, hL_eq, hnorm_eq, _⟩ :=
    rieszRep_integralFunctional_eq_one hφ (basis_mem_trialSubmodule quantCounterBasis 0)
  let Lfn := integralFunctional quantCounterMeasure quantCounterBasis hint
  let τsq : ℝ → ℝ := fun _ ↦ 1
  have hL_ne : Lfn ≠ 0 := fun h0 ↦ by
    have h1 := hnorm_eq
    rw [show integralFunctional quantCounterMeasure quantCounterBasis hint = Lfn from rfl, h0,
      (funcOpNorm_eq_zero_iff hφ 0).mpr rfl] at h1; norm_num at h1
  have hτ : IsSamplingDensity quantCounterMeasure quantCounterBasis τsq := by
    rw [isSamplingDensity_def]
    exact ⟨measurable_const, fun _ ↦ zero_le_one, integrable_const 1, by simp [τsq],
      ae_of_all _ fun _ h ↦ absurd h one_ne_zero⟩
  have hρ_eq : samplingMeasure quantCounterMeasure τsq = quantCounterMeasure := by
    rw [samplingMeasure_def]; simp [τsq]
  have hk_eq : ∀ x, christoffel quantCounterBasis x = 1 := fun x ↦ by
    simp [christoffel_def, quantCounterBasis_apply]
  have hQ_le1 : samplingParamQ quantCounterMeasure quantCounterBasis τsq ≤ ENNReal.ofReal 1 := by
    rw [samplingParamQ_def, hρ_eq]
    exact essSup_le_of_ae_le (ENNReal.ofReal 1) (ae_of_all _ fun x ↦ by simp [τsq, hk_eq x])
  have hQ : samplingParamQ quantCounterMeasure quantCounterBasis τsq ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hQ_le1
  have hQ_eq : (samplingParamQ quantCounterMeasure quantCounterBasis τsq).toReal = 1 :=
    le_antisymm (by simpa using ENNReal.toReal_mono ENNReal.ofReal_ne_top hQ_le1)
      ((ENNReal.ofReal_le_iff_le_toReal hQ).mp (by simpa using samplingParamQ_ge_dim hφ hτ))
  have hcos : ∀ x, cosGamma quantCounterMeasure quantCounterBasis Lfn x = 1 := fun x ↦ by
    rw [cosGamma_eq_of_pos hφ hL_ne (by rw [hk_eq x]; exact one_pos), hL_eq, hnorm_eq, hk_eq x]
    simp
  have hint4 : Integrable
      (fun x ↦ (cosGamma quantCounterMeasure quantCounterBasis Lfn x)⁻¹ ^ (4 : ℝ))
      (samplingMeasure quantCounterMeasure τsq) := by
    simp_rw [hcos, inv_one, Real.one_rpow]; rw [hρ_eq]; exact integrable_const 1
  have hC4 : ∫ x, (cosGamma quantCounterMeasure quantCounterBasis Lfn x)⁻¹ ^ (4 : ℝ)
      ∂samplingMeasure quantCounterMeasure τsq = 1 := by
    simp_rw [hcos, inv_one, Real.one_rpow]
    rw [hρ_eq, integral_const, probReal_univ, smul_eq_mul, mul_one]
  have hadm := isRelAdmissible_of_integrable_inv_rpow hφ Lfn hτ hQ (by norm_num : (2 : ℝ) ≤ 4)
    (ae_of_all _ fun x ↦ by rw [hcos]; exact one_pos) hint4
  have hforall : ∀ C > 0, ∃ σ > 0, ∀ M : ℕ, 0 < M →
      C * ((1 / (1 / 2 : ℝ)) ^ (2 / ((4 : ℝ) - 2))) *
        (((1 : ℝ) / σ ^ 2) * Real.log (4 * (1 : ℝ) / (1 / 2 : ℝ))) ^ ((4 : ℝ) / ((4 : ℝ) - 2)) <
        (M : ℝ) := fun C hC ↦ by
    let L8 : ℝ := Real.log (4 * (1 : ℝ) / (1 / 2 : ℝ))
    have hL8_pos : 0 < L8 := Real.log_pos (by norm_num)
    let σ : ℝ := max 2 (4 * C * L8 ^ 2)
    have hσ1 : 1 ≤ σ := by linarith [le_max_left 2 (4 * C * L8 ^ 2)]
    refine ⟨σ, by linarith, fun M hM ↦ ?_⟩
    have hrhs : C * ((1 / (1 / 2 : ℝ)) ^ (2 / ((4 : ℝ) - 2))) * (((1 : ℝ) / σ ^ 2) * L8) ^
        ((4 : ℝ) / ((4 : ℝ) - 2)) = (2 * C * L8 ^ 2) / σ ^ 4 := by
      rw [show (2 / ((4 : ℝ) - 2) : ℝ) = 1 by norm_num,
        show ((4 : ℝ) / ((4 : ℝ) - 2) : ℝ) = 2 by norm_num, Real.rpow_one, Real.rpow_two]; ring
    have hlt1 : (2 * C * L8 ^ 2) / σ ^ 4 < 1 := by
      rw [div_lt_one (pow_pos (by linarith) 4)]
      exact (by nlinarith [mul_pos hC (sq_pos_of_pos hL8_pos)] :
        2 * C * L8 ^ 2 < 4 * C * L8 ^ 2).trans_le ((le_max_right 2 (4 * C * L8 ^ 2)).trans
          (by nlinarith [pow_le_pow_left₀ zero_le_one hσ1 3]))
    exact (hrhs ▸ hlt1).trans_le (Nat.one_le_cast.mpr hM)
  refine ⟨quantCounterMeasure, hprob, quantCounterBasis, Lfn, τsq, 4, 1 / 2, by norm_num,
    by norm_num, by norm_num, hφ, hL_ne, hτ, hQ, hQ_eq, hcos, hint4, hC4, hadm, ?_, ?_⟩
  · rintro ⟨C, hC, hbound⟩; obtain ⟨σ, hσ_pos, hstrict⟩ := hforall C hC
    obtain ⟨_, _, M, hM_pos, _, _, _, hM_le⟩ := hbound σ hσ_pos
    rw [hC4, hQ_eq] at hM_le; exact absurd hM_le (not_le.mpr (hstrict M hM_pos))
  · simpa only [hC4, hQ_eq] using hforall

/-- Universal constant `C_r` (depending only on `r > 2`) for
`quant_sample_complexity_unconditional`. -/
def quantComplexityConst (r : ℝ) : ℝ :=
  7 * max (c₀_const ^ (-2 : ℝ)) (max 2 (56 ^ (2 / (r - 2))))

lemma quantComplexityConst_def (r : ℝ) : quantComplexityConst r =
    7 * max (c₀_const ^ (-2 : ℝ)) (max 2 (56 ^ (2 / (r - 2)))) := by rfl

lemma quantComplexityConst_pos (r : ℝ) : 0 < quantComplexityConst r := by
  have : (2 : ℝ) ≤ max (c₀_const ^ (-2 : ℝ)) (max 2 (56 ^ (2 / (r - 2)))) :=
    le_max_of_le_right (le_max_left _ _)
  rw [quantComplexityConst_def]; linarith

/-- Explicit constant `C_{r, σ₀}` (depending only on `r > 2` and `σ₀ > 0`) for
`quant_sample_complexity_of_le`. -/
def quantComplexityConstLe (r σ₀ : ℝ) : ℝ :=
  quantComplexityConst r * max 1 (σ₀ ^ (2 * r / (r - 2)))

lemma quantComplexityConstLe_def (r σ₀ : ℝ) : quantComplexityConstLe r σ₀ =
    quantComplexityConst r * max 1 (σ₀ ^ (2 * r / (r - 2))) := by rfl

lemma quantComplexityConstLe_pos (r σ₀ : ℝ) : 0 < quantComplexityConstLe r σ₀ := by
  rw [quantComplexityConstLe_def]
  exact mul_pos (quantComplexityConst_pos r) (lt_of_lt_of_le zero_lt_one (le_max_left _ _))

private lemma one_le_sampling_Q_mul_log {D : Type*} [MeasurableSpace D] {μ : Measure D}
    {N : ℕ} (hN : 0 < N) {φ : Fin N → D → ℂ} (hφ : IsL2Orthonormal μ φ) {τsq : D → ℝ}
    (hτ : IsSamplingDensity μ φ τsq) (hQ : samplingParamQ μ φ τsq ≠ ⊤) {ξ : ℝ} (hξ0 : 0 < ξ)
    (hξ1 : ξ < 1) : 1 ≤ (samplingParamQ μ φ τsq).toReal * Real.log (4 * (N : ℝ) / ξ) := by
  have hQ1 : 1 ≤ (samplingParamQ μ φ τsq).toReal := (ENNReal.ofReal_le_iff_le_toReal hQ).mp (by
    simpa using le_trans (by exact_mod_cast hN : (1 : ℝ≥0∞) ≤ N) (samplingParamQ_ge_dim hφ hτ))
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  have hlog : (1 : ℝ) < Real.log (4 * (N : ℝ) / ξ) := Real.log_exp 1 ▸
    Real.log_lt_log (Real.exp_pos 1)
      ((lt_trans Real.exp_one_lt_d9 (by norm_num) : Real.exp 1 < 4).trans_le
        ((le_div_iff₀ hξ0).mpr (by nlinarith)))
  exact one_le_mul_of_one_le_of_one_le hQ1 hlog.le

private lemma one_le_integral_inv_rpow {D : Type*} [MeasurableSpace D] {μ : Measure D} {N : ℕ}
    {φ : Fin N → D → ℂ} (hφ : IsL2Orthonormal μ φ) (Lfn : trialSubmodule φ →ₗ[ℂ] ℂ)
    {τsq : D → ℝ} (hτ : IsSamplingDensity μ φ τsq) {r : ℝ} (hr : 0 ≤ r)
    (hpos_ae : ∀ᵐ x ∂samplingMeasure μ τsq, 0 < cosGamma μ φ Lfn x)
    (hint_r : Integrable (fun x ↦ (cosGamma μ φ Lfn x)⁻¹ ^ r) (samplingMeasure μ τsq)) :
    1 ≤ ∫ x, (cosGamma μ φ Lfn x)⁻¹ ^ r ∂samplingMeasure μ τsq := by
  have : IsProbabilityMeasure (samplingMeasure μ τsq) := isProbabilityMeasure_samplingMeasure hτ
  simpa using integral_mono_ae (integrable_const 1) hint_r (hpos_ae.mono fun x hcx ↦
    Real.one_le_rpow ((one_le_inv₀ hcx).mpr (cosGamma_le_one hφ Lfn x)) hr)

/-- **Sharp unconditional quantitative sample complexity (`∀ σ > 0`)**: under `r > 2`, `Q < ∞`,
`cos γ > 0` `ρ`-a.e., and `(cos γ)⁻¹ ∈ L^r_ρ`, relative admissibility holds and `M` satisfies the
`O(max ((C_r/ξ)^{2/(r-2)} ((Q/σ²) log(4N/ξ))^{r/(r-2)}) (Q log(4N/ξ)))` window bound. -/
theorem quant_sample_complexity_unconditional
    {D : Type*} [MeasurableSpace D] {μ : Measure D} {N : ℕ} (hN : 0 < N)
    {φ : Fin N → D → ℂ} (hφ : IsL2Orthonormal μ φ) (Lfn : trialSubmodule φ →ₗ[ℂ] ℂ)
    {τsq : D → ℝ} (hτ : IsSamplingDensity μ φ τsq)
    (hQ : samplingParamQ μ φ τsq ≠ ⊤) {r : ℝ} (hr : 2 < r)
    (hpos_ae : ∀ᵐ x ∂samplingMeasure μ τsq, 0 < cosGamma μ φ Lfn x)
    (hint_r : Integrable (fun x ↦ (cosGamma μ φ Lfn x)⁻¹ ^ r) (samplingMeasure μ τsq))
    {ξ : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ < 1) :
    IsRelAdmissible μ φ Lfn τsq ∧
      ∀ {σ : ℝ}, 0 < σ → ∃ J : ℝ, 1 ≤ J ∧ ∃ M : ℕ, 0 < M ∧
        (6 * (samplingParamQ μ φ τsq).toReal * J / σ ^ 2) *
          Real.log (4 * (N : ℝ) / ξ) ≤ (M : ℝ) ∧
        (M : ℝ) ≤ (7 * (samplingParamQ μ φ τsq).toReal * J / σ ^ 2) *
          Real.log (4 * (N : ℝ) / ξ) ∧
        1 - ξ < (Measure.pi fun _ : Fin M ↦ samplingMeasure μ τsq).real
          { ω : Fin M → D |
            IsUnit (empGramian φ τsq ω) ∧ IsExactOnV φ Lfn ω (lsWeights φ Lfn τsq ω) ∧
            ∀ m : Fin M,
              ‖(M : ℂ) * lsWeights φ Lfn τsq ω m - refWeight φ Lfn τsq (ω m)‖ ≤
                σ * ‖refWeight φ Lfn τsq (ω m)‖ } ∧
        (M : ℝ) ≤ quantComplexityConst r * max
          ((((∫ x, (cosGamma μ φ Lfn x)⁻¹ ^ r ∂samplingMeasure μ τsq) / ξ) ^ (2 / (r - 2))) *
            (((samplingParamQ μ φ τsq).toReal / σ ^ 2) *
              Real.log (4 * (N : ℝ) / ξ)) ^ (r / (r - 2)))
          ((samplingParamQ μ φ τsq).toReal * Real.log (4 * (N : ℝ) / ξ)) := by
  have hadm := isRelAdmissible_of_integrable_inv_rpow hφ Lfn hτ hQ hr.le hpos_ae hint_r
  refine ⟨hadm, fun {σ} hσ ↦ ?_⟩
  let ρ := samplingMeasure μ τsq
  have : IsProbabilityMeasure ρ := isProbabilityMeasure_samplingMeasure hτ
  let Q : ℝ := (samplingParamQ μ φ τsq).toReal; let T₂ : ℝ := Q * Real.log (4 * (N : ℝ) / ξ)
  have hT₂_ge1 : 1 ≤ T₂ := one_le_sampling_Q_mul_log hN hφ hτ hQ hξ0 hξ1
  have hT₂_pos : 0 < T₂ := zero_lt_one.trans_le hT₂_ge1
  let A : ℝ := (Q / σ ^ 2) * Real.log (4 * (N : ℝ) / ξ)
  have hA_eq : A = T₂ / σ ^ 2 := by simp only [A, T₂]; ring
  have hA_pos : 0 < A := (div_pos hT₂_pos (sq_pos_of_pos hσ)).trans_eq hA_eq.symm
  let C_r : ℝ := ∫ x, (cosGamma μ φ Lfn x)⁻¹ ^ r ∂ρ
  have hCr_ge1 : 1 ≤ C_r := one_le_integral_inv_rpow hφ Lfn hτ (by linarith) hpos_ae hint_r
  have hCr_pos : 0 < C_r := zero_lt_one.trans_le hCr_ge1
  have hr_pos : 0 < r := zero_lt_two.trans hr; have hr2_pos : 0 < r - 2 := sub_pos.mpr hr
  let T₁ : ℝ := (C_r / ξ) ^ (2 / (r - 2)) * A ^ (r / (r - 2))
  let J : ℝ := max 1 (max (σ ^ 2 / c₀_const ^ 2) (max (σ ^ 2 / T₂)
    (max ((2 * C_r) ^ (2 / r)) ((56 * A * C_r / ξ) ^ (2 / (r - 2))))))
  have hJ1 : 1 ≤ J := le_max_left _ _; have hJ_pos : 0 < J := zero_lt_one.trans_le hJ1
  have hJ_c0 : σ ^ 2 / c₀_const ^ 2 ≤ J := le_max_of_le_right (le_max_left _ _)
  have hJ_B : σ ^ 2 / T₂ ≤ J := le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  have hJ_half : (2 * C_r) ^ (2 / r) ≤ J :=
    le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
  have hJ_tail : (56 * A * C_r / ξ) ^ (2 / (r - 2)) ≤ J :=
    le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))
  have hp_markov := relTailProb_le_integral_inv_rpow hφ Lfn hτ hr_pos hJ_pos hpos_ae hint_r
  have hr_le : ρ.real (relGoodSet μ φ Lfn J)ᶜ ≤ 1 / 2 := by
    have hpow : 2 * C_r ≤ J ^ (r / 2) := by
      have h1 := Real.rpow_le_rpow (by positivity) hJ_half (by linarith : 0 ≤ r / 2)
      rwa [← Real.rpow_mul (by positivity),
        show (2 / r) * (r / 2) = 1 by field_simp [hr_pos.ne'], Real.rpow_one] at h1
    rw [← relTailProb_def]
    refine hp_markov.trans ?_
    rw [Real.rpow_neg hJ_pos.le, ← div_eq_mul_inv]
    exact (div_le_div_of_nonneg_left hCr_pos.le (by positivity) hpow).trans_eq
      (by field_simp [hCr_pos.ne'])
  have h2N_eq : 2 * (N : ℝ) / (ξ / 2) = 4 * (N : ℝ) / ξ := by ring
  have hB_ge : 1 ≤ (Q * J / σ ^ 2) * Real.log (2 * (N : ℝ) / (ξ / 2)) := by
    rw [h2N_eq, show (Q * J / σ ^ 2) * Real.log (4 * (N : ℝ) / ξ) = A * J by simp only [A]; ring,
      hA_eq, div_mul_eq_mul_div, one_le_div (sq_pos_of_pos hσ)]
    exact (div_le_iff₀' hT₂_pos).mp hJ_B
  have hcompat : (14 * Q * J * ρ.real (relGoodSet μ φ Lfn J)ᶜ / σ ^ 2) *
      Real.log (2 * (N : ℝ) / (ξ / 2)) < Real.log (1 / (1 - ξ / 2)) := by
    rw [h2N_eq, ← relTailProb_def, show (14 * Q * J * relTailProb μ φ Lfn τsq J / σ ^ 2) *
        Real.log (4 * (N : ℝ) / ξ) = 14 * A * J * relTailProb μ φ Lfn τsq J by
      simp only [A]; ring]
    have hpow_le : J ^ (-((r - 2) / 2)) ≤ ξ / (56 * A * C_r) := by
      have h1 := Real.rpow_le_rpow_of_nonpos
        (by positivity : 0 < (56 * A * C_r / ξ) ^ (2 / (r - 2))) hJ_tail
        (by linarith : -((r - 2) / 2) ≤ 0)
      rwa [← Real.rpow_mul (by positivity),
        show (2 / (r - 2)) * -((r - 2) / 2) = -1 by field_simp [hr2_pos.ne'],
        Real.rpow_neg_one, inv_div] at h1
    have h14_le : 14 * A * J * relTailProb μ φ Lfn τsq J ≤ ξ / 4 := by
      have hJ_rpow : J * J ^ (-(r / 2)) = J ^ (-((r - 2) / 2)) := by
        nth_rw 1 [← Real.rpow_one J]; rw [← Real.rpow_add hJ_pos]; congr 1; ring
      have hstep := mul_le_mul_of_nonneg_left hp_markov (show 0 ≤ 14 * A * J by positivity)
      rw [show 14 * A * J * (C_r * J ^ (-(r / 2))) = 14 * A * C_r * (J * J ^ (-(r / 2))) by ring,
        hJ_rpow] at hstep
      exact hstep.trans ((mul_le_mul_of_nonneg_left hpow_le (by positivity)).trans_eq
        (by field_simp [hA_pos.ne', hCr_pos.ne']; norm_num))
    have hlog := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 - ξ / 2)
    rw [one_div, Real.log_inv]; linarith
  have hG_meas := measurableSet_relGoodSet hφ Lfn J
  obtain ⟨M, hM_pos, hM_lo, hM_hi, hRM_gt, hSM_imp⟩ := admissible_M_window hN hφ hτ hQ hG_meas
    (by linarith) (by linarith) (by linarith) (by linarith) hσ hJ1 hr_le hB_ge hcompat
  have hσ_c0 : σ / Real.sqrt J ≤ c₀_const := (div_le_iff₀ (Real.sqrt_pos.mpr hJ_pos)).mpr
    (((sq_le_sq₀ hσ.le (mul_nonneg (Real.sqrt_nonneg _) c₀_const_pos.le)).mp (by
      rw [mul_pow, Real.sq_sqrt hJ_pos.le]
      exact (div_le_iff₀ (sq_pos_of_pos c₀_const_pos)).mp hJ_c0)).trans_eq (mul_comm _ _))
  have hSM_ge := hSM_imp hσ_c0; rw [h2N_eq] at hM_lo hM_hi
  let ρM : Measure (Fin M → D) := Measure.pi fun _ : Fin M ↦ ρ
  let RM : Set (Fin M → D) := { ω | ∀ m : Fin M, ω m ∈ relGoodSet μ φ Lfn J }
  let SM : Set (Fin M → D) :=
    { ω | IsUnit (empGramian φ τsq ω) ∧ ‖(empGramian φ τsq ω)⁻¹ - 1‖ ≤ σ / Real.sqrt J }
  have hRM_meas : MeasurableSet RM := by
    have heq : RM = Set.pi Set.univ fun _ : Fin M ↦ relGoodSet μ φ Lfn J := by ext; simp [RM]
    exact heq ▸ MeasurableSet.univ_pi fun _ ↦ hG_meas
  have hSM_meas := measurableSet_inv_gramian_good hφ hτ.measurable (σ / Real.sqrt J) (M := M)
  have hinter_gt : 1 - ξ < ρM.real (RM ∩ SM) := by
    have hcomp_lt : ρM.real (RM ∩ SM)ᶜ < ξ := by
      rw [Set.compl_inter]; refine (measureReal_union_le _ _).trans_lt ?_
      rw [measureReal_compl hRM_meas, measureReal_compl hSM_meas, probReal_univ]; linarith
    rw [measureReal_compl (hRM_meas.inter hSM_meas), probReal_univ] at hcomp_lt; linarith
  have hsub : RM ∩ SM ⊆ { ω : Fin M → D |
      IsUnit (empGramian φ τsq ω) ∧ IsExactOnV φ Lfn ω (lsWeights φ Lfn τsq ω) ∧
      ∀ m : Fin M, ‖(M : ℂ) * lsWeights φ Lfn τsq ω m - refWeight φ Lfn τsq (ω m)‖ ≤
        σ * ‖refWeight φ Lfn τsq (ω m)‖ } := fun ω ⟨hωR, hωS⟩ ↦
    ⟨hωS.1, isExactOnV_lsWeights Lfn hωS.1, fun m ↦
      (deterministic_good_node_bounds hφ Lfn hωS.1 hJ1 hσ hωS.2 m (hτ.nonneg (ω m))).2
        ((mem_relGoodSet_iff μ φ Lfn J (ω m)).mp (hωR m))⟩
  let K : ℝ := max (c₀_const ^ (-2 : ℝ)) (max 2 (56 ^ (2 / (r - 2))))
  have hK_ge2 : 2 ≤ K := le_max_of_le_right (le_max_left _ _)
  have hK_ge1 : 1 ≤ K := one_le_two.trans hK_ge2; have hK_nn : 0 ≤ K := zero_le_one.trans hK_ge1
  have hT_pos : 0 < max T₁ T₂ := lt_of_lt_of_le hT₂_pos (le_max_right _ _)
  have hCr_div : 1 ≤ (C_r / ξ) ^ (2 / (r - 2)) :=
    Real.one_le_rpow ((one_le_div hξ0).mpr (by linarith)) (by positivity)
  have hC_le : C_r ^ (2 / (r - 2)) ≤ (C_r / ξ) ^ (2 / (r - 2)) :=
    Real.rpow_le_rpow hCr_pos.le ((le_div_iff₀ hξ0).mpr (by nlinarith)) (by positivity)
  have hA_J_le : A * J ≤ K * max T₁ T₂ := by
    have h1 : A * 1 ≤ K * max T₁ T₂ := by
      rw [mul_one]; rcases le_or_gt A 1 with hA1 | hA1
      · exact (hA1.trans hT₂_ge1).trans
          ((le_max_right _ _).trans (le_mul_of_one_le_left hT_pos.le hK_ge1))
      · have hAr := (Real.rpow_one A).symm.trans_le
          (Real.rpow_le_rpow_of_exponent_le hA1.le ((one_le_div hr2_pos).mpr (sub_le_self r
            zero_le_two)))
        exact ((by simpa using hAr : A ≤ 1 * A ^ (r / (r - 2))).trans
          (mul_le_mul_of_nonneg_right hCr_div (by positivity))).trans
          ((le_max_left _ _).trans (le_mul_of_one_le_left hT_pos.le hK_ge1))
    have h2 : A * (σ ^ 2 / c₀_const ^ 2) ≤ K * max T₁ T₂ := by
      rw [(show A * (σ ^ 2 / c₀_const ^ 2) = c₀_const ^ (-2 : ℝ) * T₂ by
        rw [hA_eq, Real.rpow_neg c₀_const_pos.le, Real.rpow_two]
        field_simp [hσ.ne', c₀_const_pos.ne'])]
      exact mul_le_mul (le_max_left _ _) (le_max_right _ _) hT₂_pos.le hK_nn
    have h3 : A * (σ ^ 2 / T₂) ≤ K * max T₁ T₂ :=
      (show A * (σ ^ 2 / T₂) = 1 by rw [hA_eq]; field_simp [hσ.ne', hT₂_pos.ne']) ▸
        (hT₂_ge1.trans (le_max_right _ _)).trans (le_mul_of_one_le_left hT_pos.le hK_ge1)
    have h4 : A * (2 * C_r) ^ (2 / r) ≤ K * max T₁ T₂ := by
      let Y : ℝ := A * C_r ^ (2 / r)
      have hY_bd : Y ≤ max T₁ T₂ := by
        rcases le_or_gt Y 1 with hY1 | hY1
        · exact hY1.trans (hT₂_ge1.trans (le_max_right _ _))
        · have hYr := (Real.rpow_one Y).symm.trans_le (Real.rpow_le_rpow_of_exponent_le hY1.le
            ((one_le_div hr2_pos).mpr (sub_le_self r zero_le_two)))
          have hYeq : Y ^ (r / (r - 2)) = C_r ^ (2 / (r - 2)) * A ^ (r / (r - 2)) := by
            dsimp only [Y]; rw [Real.mul_rpow hA_pos.le (by positivity), ← Real.rpow_mul
              hCr_pos.le, show (2 / r) * (r / (r - 2)) = 2 / (r - 2) by
                field_simp [hr_pos.ne', hr2_pos.ne'], mul_comm]
          exact hYr.trans ((hYeq.symm ▸ mul_le_mul_of_nonneg_right hC_le
            (by positivity)).trans (le_max_left _ _))
      have h2_le : (2 : ℝ) ^ (2 / r) ≤ 2 := (Real.rpow_le_rpow_of_exponent_le (by norm_num)
        ((div_le_one hr_pos).mpr hr.le)).trans_eq (Real.rpow_one 2)
      rw [Real.mul_rpow zero_le_two hCr_pos.le, mul_left_comm]
      exact mul_le_mul (h2_le.trans hK_ge2) hY_bd (by positivity) hK_nn
    have h5 : A * (56 * A * C_r / ξ) ^ (2 / (r - 2)) ≤ K * max T₁ T₂ := by
      have hA_exp : A * A ^ (2 / (r - 2)) = A ^ (r / (r - 2)) := by
        nth_rw 1 [← Real.rpow_one A]; rw [← Real.rpow_add hA_pos]; congr 1
        field_simp [hr2_pos.ne']; ring
      rw [show 56 * A * C_r / ξ = 56 * ((C_r / ξ) * A) by ring,
        Real.mul_rpow (by norm_num) (by positivity),
        Real.mul_rpow (div_nonneg hCr_pos.le hξ0.le) hA_pos.le,
        show A * (56 ^ (2 / (r - 2)) * ((C_r / ξ) ^ (2 / (r - 2)) * A ^ (2 / (r - 2)))) =
          56 ^ (2 / (r - 2)) * ((C_r / ξ) ^ (2 / (r - 2)) * (A * A ^ (2 / (r - 2)))) by ring,
        hA_exp]
      exact mul_le_mul (le_max_of_le_right (le_max_right _ _)) (le_max_left _ _)
        (by positivity) hK_nn
    dsimp only [J]; simp only [mul_max_of_nonneg _ _ hA_pos.le]
    exact max_le h1 (max_le h2 (max_le h3 (max_le h4 h5)))
  exact ⟨J, hJ1, M, hM_pos, hM_lo, hM_hi, lt_of_lt_of_le hinter_gt (measureReal_mono hsub), by
    rw [quantComplexityConst_def, mul_assoc]
    exact hM_hi.trans ((by simp only [A]; ring :
      (7 * Q * J / σ ^ 2) * Real.log (4 * (N : ℝ) / ξ) = 7 * (A * J)) ▸
      mul_le_mul_of_nonneg_left hA_J_le (by norm_num))⟩

/-- Existential form of `quant_sample_complexity_unconditional` highlighting `C > 0` depending
solely on `r > 2`. -/
theorem quant_sample_complexity_unconditional_exists {r : ℝ} (hr : 2 < r) :
    ∃ C > 0, ∀ {D : Type*} [MeasurableSpace D] {μ : Measure D} {N : ℕ}, 0 < N →
      ∀ {φ : Fin N → D → ℂ}, IsL2Orthonormal μ φ → ∀ Lfn : trialSubmodule φ →ₗ[ℂ] ℂ,
      ∀ {τsq : D → ℝ}, IsSamplingDensity μ φ τsq → samplingParamQ μ φ τsq ≠ ⊤ →
      (∀ᵐ x ∂samplingMeasure μ τsq, 0 < cosGamma μ φ Lfn x) →
      Integrable (fun x ↦ (cosGamma μ φ Lfn x)⁻¹ ^ r) (samplingMeasure μ τsq) →
      ∀ {ξ : ℝ}, 0 < ξ → ξ < 1 → ∀ {σ : ℝ}, 0 < σ →
        ∃ J : ℝ, 1 ≤ J ∧ ∃ M : ℕ, 0 < M ∧
          (6 * (samplingParamQ μ φ τsq).toReal * J / σ ^ 2) *
            Real.log (4 * (N : ℝ) / ξ) ≤ (M : ℝ) ∧
          (M : ℝ) ≤ (7 * (samplingParamQ μ φ τsq).toReal * J / σ ^ 2) *
            Real.log (4 * (N : ℝ) / ξ) ∧
          1 - ξ < (Measure.pi fun _ : Fin M ↦ samplingMeasure μ τsq).real
            { ω : Fin M → D |
              IsUnit (empGramian φ τsq ω) ∧ IsExactOnV φ Lfn ω (lsWeights φ Lfn τsq ω) ∧
              ∀ m : Fin M,
                ‖(M : ℂ) * lsWeights φ Lfn τsq ω m - refWeight φ Lfn τsq (ω m)‖ ≤
                  σ * ‖refWeight φ Lfn τsq (ω m)‖ } ∧
          (M : ℝ) ≤ C * max
            ((((∫ x, (cosGamma μ φ Lfn x)⁻¹ ^ r ∂samplingMeasure μ τsq) / ξ) ^ (2 / (r - 2))) *
              (((samplingParamQ μ φ τsq).toReal / σ ^ 2) *
                Real.log (4 * (N : ℝ) / ξ)) ^ (r / (r - 2)))
            ((samplingParamQ μ φ τsq).toReal * Real.log (4 * (N : ℝ) / ξ)) :=
  ⟨quantComplexityConst r, quantComplexityConst_pos r,
    fun {_} _ {_ _} hN {_} hφ Lfn {_} hτ hQ hpos hint {_} hξ0 hξ1 {_} hσ ↦
      (quant_sample_complexity_unconditional hN hφ Lfn hτ hQ hr hpos hint hξ0 hξ1).2 hσ⟩

/-- **Sharp bounded-`σ` sample complexity (`0 < σ ≤ σ₀`)**: under `r > 2`, `Q < ∞`,
`cos γ > 0` `ρ`-a.e., `(cos γ)⁻¹ ∈ L^r_ρ`, and `0 < σ₀`, relative admissibility holds and `M`
satisfies `O((C_r / ξ)^{2/(r-2)} ((Q / σ²) log(4N / ξ))^{r/(r-2)})` for all `0 < σ ≤ σ₀`. -/
theorem quant_sample_complexity_of_le
    {D : Type*} [MeasurableSpace D] {μ : Measure D} {N : ℕ} (hN : 0 < N)
    {φ : Fin N → D → ℂ} (hφ : IsL2Orthonormal μ φ) (Lfn : trialSubmodule φ →ₗ[ℂ] ℂ)
    {τsq : D → ℝ} (hτ : IsSamplingDensity μ φ τsq)
    (hQ : samplingParamQ μ φ τsq ≠ ⊤) {r : ℝ} (hr : 2 < r)
    (hpos_ae : ∀ᵐ x ∂samplingMeasure μ τsq, 0 < cosGamma μ φ Lfn x)
    (hint_r : Integrable (fun x ↦ (cosGamma μ φ Lfn x)⁻¹ ^ r) (samplingMeasure μ τsq))
    {ξ σ₀ : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ < 1) (hσ₀ : 0 < σ₀) :
    IsRelAdmissible μ φ Lfn τsq ∧
      ∀ {σ : ℝ}, 0 < σ → σ ≤ σ₀ → ∃ J : ℝ, 1 ≤ J ∧ ∃ M : ℕ, 0 < M ∧
        (6 * (samplingParamQ μ φ τsq).toReal * J / σ ^ 2) *
          Real.log (4 * (N : ℝ) / ξ) ≤ (M : ℝ) ∧
        (M : ℝ) ≤ (7 * (samplingParamQ μ φ τsq).toReal * J / σ ^ 2) *
          Real.log (4 * (N : ℝ) / ξ) ∧
        1 - ξ < (Measure.pi fun _ : Fin M ↦ samplingMeasure μ τsq).real
          { ω : Fin M → D |
            IsUnit (empGramian φ τsq ω) ∧ IsExactOnV φ Lfn ω (lsWeights φ Lfn τsq ω) ∧
            ∀ m : Fin M,
              ‖(M : ℂ) * lsWeights φ Lfn τsq ω m - refWeight φ Lfn τsq (ω m)‖ ≤
                σ * ‖refWeight φ Lfn τsq (ω m)‖ } ∧
        (M : ℝ) ≤ quantComplexityConstLe r σ₀ *
          (((∫ x, (cosGamma μ φ Lfn x)⁻¹ ^ r ∂samplingMeasure μ τsq) / ξ) ^ (2 / (r - 2))) *
            (((samplingParamQ μ φ τsq).toReal / σ ^ 2) *
              Real.log (4 * (N : ℝ) / ξ)) ^ (r / (r - 2)) := by
  obtain ⟨hadm, hmain⟩ :=
    quant_sample_complexity_unconditional hN hφ Lfn hτ hQ hr hpos_ae hint_r hξ0 hξ1
  refine ⟨hadm, fun {σ} hσ hσσ₀ ↦ ?_⟩
  obtain ⟨J, hJ1, M, hM_pos, hM_lo, hM_hi, hprob, hM_bd⟩ := hmain hσ
  let Q : ℝ := (samplingParamQ μ φ τsq).toReal; let T₂ : ℝ := Q * Real.log (4 * (N : ℝ) / ξ)
  have hT₂_ge1 := one_le_sampling_Q_mul_log hN hφ hτ hQ hξ0 hξ1
  have hT₂_pos : 0 < T₂ := zero_lt_one.trans_le hT₂_ge1
  let C_r : ℝ := ∫ x, (cosGamma μ φ Lfn x)⁻¹ ^ r ∂samplingMeasure μ τsq
  have hCr_ge1 := one_le_integral_inv_rpow hφ Lfn hτ (by linarith) hpos_ae hint_r
  have hr2_pos : 0 < r - 2 := sub_pos.mpr hr
  let A : ℝ := (Q / σ ^ 2) * Real.log (4 * (N : ℝ) / ξ)
  have hA_eq : A = T₂ / σ ^ 2 := by simp only [A, T₂]; ring
  have hA_nn : 0 ≤ A := hA_eq ▸ div_nonneg hT₂_pos.le (sq_nonneg _)
  let T₁ : ℝ := (C_r / ξ) ^ (2 / (r - 2)) * A ^ (r / (r - 2))
  have hCr_div : 1 ≤ (C_r / ξ) ^ (2 / (r - 2)) :=
    Real.one_le_rpow ((one_le_div hξ0).mpr (by linarith)) (by positivity)
  have hT₁_nn : 0 ≤ T₁ := mul_nonneg (zero_le_one.trans hCr_div) (Real.rpow_nonneg hA_nn _)
  have hT₂_le : T₂ ≤ σ₀ ^ (2 * r / (r - 2)) * T₁ := by
    have hσ_le : T₂ / σ₀ ^ 2 ≤ A := hA_eq ▸
      div_le_div_of_nonneg_left hT₂_pos.le (sq_pos_of_pos hσ) (sq_le_sq' (by linarith) hσσ₀)
    have hrpow_le : (T₂ / σ₀ ^ 2) ^ (r / (r - 2)) ≤ T₁ :=
      (Real.rpow_le_rpow (div_nonneg hT₂_pos.le (sq_nonneg _)) hσ_le (by positivity)).trans
        (le_mul_of_one_le_left (Real.rpow_nonneg hA_nn _) hCr_div)
    have hT₂_pow : T₂ ≤ T₂ ^ (r / (r - 2)) := (Real.rpow_one T₂).symm.trans_le
      (Real.rpow_le_rpow_of_exponent_le hT₂_ge1 ((one_le_div hr2_pos).mpr (by linarith)))
    rw [Real.div_rpow hT₂_pos.le (sq_nonneg _), show σ₀ ^ 2 = σ₀ ^ (2 : ℝ) by norm_num,
      ← Real.rpow_mul hσ₀.le, show (2 : ℝ) * (r / (r - 2)) = 2 * r / (r - 2) by ring,
      div_le_iff₀ (Real.rpow_pos_of_pos hσ₀ _), mul_comm] at hrpow_le
    exact hT₂_pow.trans hrpow_le
  have hmax_le : max T₁ T₂ ≤ max 1 (σ₀ ^ (2 * r / (r - 2))) * T₁ := max_le
    (le_mul_of_one_le_left hT₁_nn (le_max_left _ _))
    (hT₂_le.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hT₁_nn))
  exact ⟨J, hJ1, M, hM_pos, hM_lo, hM_hi, hprob, by
    rw [quantComplexityConstLe_def, mul_assoc, mul_assoc]
    exact hM_bd.trans (mul_le_mul_of_nonneg_left hmax_le (quantComplexityConst_pos r).le)⟩

end QuantitativeSampleComplexity

end Papers.arxiv_2609_09506

end
