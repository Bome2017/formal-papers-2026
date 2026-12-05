module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yong Jiao, Sijie Luo, and Lian Wu,
   "The Sharp Scale Inequality for the Schatten Trace Class", arXiv:2610.21445,
   https://arxiv.org/abs/2610.21445. Original paper copyright (c) 2026 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_21445.TorusExtension

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Finite-Dimensional Sharp Scale Inequality (Steps I and II)

Formalization of Steps I and II of Section 6 of Yong Jiao, Sijie Luo, and
Lian Wu, *The Sharp Scale Inequality for the Schatten Trace Class* (`arXiv:2610.21445`):
global `L²([0, m)^n)` approximation, global `L²` gradient bound, fundamental-theorem-of-calculus
+ Minkowski shift bound, Step I, and Step II (arbitrary
finite-dimensional matrices via `matHermitianDilation`).

## Main declarations

- `torus_smoothMixApprox_sub_sq_le`.
- `torus_smoothMixApprox_fderiv_sq_le`.
- `torus_smoothMixApprox_shift_sq_le`.
- `hermitian_matrix_sharp_scale_sqrt_le` (Step I).
- `finite_dim_matrix_sharp_scale_sqrt_le` (Step II).

## Source correspondence

Corresponds to `Schatten-class-geometry-JLW.tex`, Section 6
(`\label{full proof}`, Steps I and II, equations `\label{eq:globalapprox}` through
`\label{self-adjoint case}`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2610_21445

open Filter Matrix MeasureTheory PaperLib ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal Matrix.Norms.Frobenius

attribute [local instance] frobeniusESeminormedAddMonoid frobeniusCompleteSpace

section TorusSmoothing

private lemma measurable_schattenNorm_sub_continuous_of_finite_range
    {α : Type*} [MeasurableSpace α] [TopologicalSpace α] [OpensMeasurableSpace α]
    {d : Type*} [Fintype d] [DecidableEq d]
    {F g : α → Matrix d d ℂ} (hF_meas : Measurable F) (hF_fin : (Set.range F).Finite)
    (hg_cont : Continuous g) :
    Measurable (fun z ↦ schattenNorm 1 (F z - g z)) := by
  classical
  let S : Finset (Matrix d d ℂ) := hF_fin.toFinset
  have heq : (fun z ↦ schattenNorm 1 (F z - g z)) =
      fun z ↦ ∑ A ∈ S, {y | F y = A}.indicator (fun y ↦ schattenNorm 1 (A - g y)) z := by
    ext z
    have hz : F z ∈ S := hF_fin.mem_toFinset.mpr ⟨z, rfl⟩
    rw [Finset.sum_eq_single (F z)]
    · simp
    · intro A _ hne
      simp [Set.indicator, Ne.symm hne]
    · intro hnot; exact absurd hz hnot
  rw [heq]
  refine Finset.measurable_sum S fun A _ ↦ ?_
  refine Measurable.indicator ?_ (hF_meas (measurableSet_singleton A))
  exact (continuous_schattenNorm_one.comp (continuous_const.sub hg_cont)).measurable

private lemma measurable_schattenNorm_sub_of_finite_range
    {α : Type*} [MeasurableSpace α]
    {d : Type*} [Fintype d] [DecidableEq d]
    {F₁ F₂ : α → Matrix d d ℂ}
    (hF₁_meas : Measurable F₁) (hF₁_fin : (Set.range F₁).Finite)
    (hF₂_meas : Measurable F₂) (hF₂_fin : (Set.range F₂).Finite) :
    Measurable (fun z ↦ schattenNorm 1 (F₁ z - F₂ z)) := by
  classical
  let S₁ : Finset (Matrix d d ℂ) := hF₁_fin.toFinset
  let S₂ : Finset (Matrix d d ℂ) := hF₂_fin.toFinset
  have heq : (fun z ↦ schattenNorm 1 (F₁ z - F₂ z)) =
      fun z ↦ ∑ A ∈ S₁, ∑ B ∈ S₂,
        ({y | F₁ y = A} ∩ {y | F₂ y = B}).indicator (fun _ ↦ schattenNorm 1 (A - B)) z := by
    ext z
    have hz₁ : F₁ z ∈ S₁ := hF₁_fin.mem_toFinset.mpr ⟨z, rfl⟩
    have hz₂ : F₂ z ∈ S₂ := hF₂_fin.mem_toFinset.mpr ⟨z, rfl⟩
    rw [Finset.sum_eq_single (F₁ z)]
    · rw [Finset.sum_eq_single (F₂ z)]
      · simp
      · intro B _ hne
        simp [Set.indicator, Ne.symm hne]
      · intro hnot; exact absurd hz₂ hnot
    · intro A _ hne
      refine Finset.sum_eq_zero fun B _ ↦ ?_
      simp [Set.indicator, Ne.symm hne]
    · intro hnot; exact absurd hz₁ hnot
  rw [heq]
  refine Finset.measurable_sum S₁ fun A _ ↦ Finset.measurable_sum S₂ fun B _ ↦ ?_
  refine Measurable.indicator measurable_const ?_
  exact (hF₁_meas (measurableSet_singleton A)).inter (hF₂_meas (measurableSet_singleton B))

private lemma integrableOn_torusCube_of_bounded {n m : ℕ} {φ : (Fin n → ℝ) → ℝ}
    (hφ_meas : Measurable φ) {C : ℝ} (hφ_bdd : ∀ z, ‖φ z‖ ≤ C) :
    IntegrableOn φ (torusCube n m) := by
  have hfin : volume (torusCube n m) < ⊤ := by
    rw [volume_torusCube]; exact ENNReal.ofReal_lt_top
  have : Fact (volume (torusCube n m) < ⊤) := ⟨hfin⟩
  exact Integrable.of_bound hφ_meas.aestronglyMeasurable C (Eventually.of_forall hφ_bdd)

private lemma integrableOn_finset_sum_torusCube {n m : ℕ} {ι : Type*} (s : Finset ι)
    {φ : ι → (Fin n → ℝ) → ℝ} (hφ : ∀ i ∈ s, IntegrableOn (φ i) (torusCube n m)) :
    IntegrableOn (fun z ↦ ∑ i ∈ s, φ i z) (torusCube n m) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hzero : (fun _ : Fin n → ℝ ↦ ∑ i ∈ (∅ : Finset ι), φ i ‹_›) = 0 := by
      ext z; simp
    rw [hzero]
    exact integrableOn_zero
  | insert a s ha ih =>
    have hfun : (fun z ↦ ∑ i ∈ insert a s, φ i z) = (fun z ↦ φ a z + ∑ i ∈ s, φ i z) :=
      funext fun z ↦ Finset.sum_insert ha
    rw [hfun]
    exact (hφ a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hφ i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_torusCube {n m : ℕ} {ι : Type*} (s : Finset ι)
    {φ : ι → (Fin n → ℝ) → ℝ} (hφ : ∀ i ∈ s, IntegrableOn (φ i) (torusCube n m)) :
    ∫ z in torusCube n m, ∑ i ∈ s, φ i z = ∑ i ∈ s, ∫ z in torusCube n m, φ i z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | insert a s ha ih =>
    have hfun : (fun z ↦ ∑ i ∈ insert a s, φ i z) = (fun z ↦ φ a z + ∑ i ∈ s, φ i z) :=
      funext fun z ↦ Finset.sum_insert ha
    rw [hfun, Finset.sum_insert ha,
      integral_add (hφ a (Finset.mem_insert_self a s))
        (integrableOn_finset_sum_torusCube s fun i hi ↦ hφ i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hφ i (Finset.mem_insert_of_mem hi)]

private lemma finite_range_uniform_bound {α : Type*} {d : Type*} [Fintype d] [DecidableEq d]
    {F : α → Matrix d d ℂ} (hF_fin : (Set.range F).Finite) :
    ∃ M₀ : ℝ, 0 ≤ M₀ ∧ ∀ y₁ y₂ : α, schattenNorm 1 (F y₁ - F y₂) ≤ M₀ := by
  classical
  let S : Finset (Matrix d d ℂ) := hF_fin.toFinset
  refine ⟨∑ A ∈ S, ∑ B ∈ S, schattenNorm 1 (A - B),
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ schattenNorm_nonneg 1 _, ?_⟩
  intro y₁ y₂
  have hy₁ : F y₁ ∈ S := hF_fin.mem_toFinset.mpr ⟨y₁, rfl⟩
  have hy₂ : F y₂ ∈ S := hF_fin.mem_toFinset.mpr ⟨y₂, rfl⟩
  refine (Finset.single_le_sum (fun B _ ↦ schattenNorm_nonneg 1 (F y₁ - B)) hy₂).trans ?_
  exact Finset.single_le_sum (fun A _ ↦ Finset.sum_nonneg fun _ _ ↦ schattenNorm_nonneg 1 _) hy₁

private lemma finite_range_uniform_sq_bound {α : Type*} {d : Type*} [Fintype d] [DecidableEq d]
    {F : α → Matrix d d ℂ} (hF_fin : (Set.range F).Finite) :
    ∃ B₀ : ℝ, 0 ≤ B₀ ∧ ∀ y₁ y₂ : α, schattenNorm 1 (F y₁ - F y₂) ^ 2 ≤ B₀ := by
  obtain ⟨M₀, hM₀, hbound⟩ := finite_range_uniform_bound hF_fin
  refine ⟨M₀ ^ 2, sq_nonneg M₀, fun y₁ y₂ ↦ sq_le_sq.mpr ?_⟩
  rw [abs_of_nonneg (schattenNorm_nonneg 1 _), abs_of_nonneg hM₀]
  exact hbound y₁ y₂

private lemma smoothMixApprox_uniform_bounds {n : ℕ} {d : Type*} [Fintype d] [DecidableEq d]
    {F : (Fin n → ℝ) → Matrix d d ℂ} (hF_meas : Measurable F)
    (hF_sa : ∀ y, (F y).IsHermitian) (hF_fin : (Set.range F).Finite) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ z, schattenNorm 1 (smoothMixApprox F z - F z) ^ 2 ≤ C) ∧
      (∀ j : Fin n, ∀ z,
        schattenNorm 1 (fderiv ℝ (smoothMixApprox F) z (Pi.single j 1)) ^ 2 ≤ C) := by
  obtain ⟨M₀, hM₀_nonneg, hdiff_le⟩ := finite_range_uniform_bound hF_fin
  have h_int_le : ∀ z : Fin n → ℝ,
      ∫ w : Fin n → ℝ, schattenNorm 1 (F (z + w) - F z) ∂smoothMixMeasure n ≤ M₀ := by
    intro z
    have hmeas : Measurable (fun w : Fin n → ℝ ↦ schattenNorm 1 (F (z + w) - F z)) :=
      measurable_schattenNorm_sub_continuous_of_finite_range
        (hF_meas.comp (measurable_const.add measurable_id))
        (hF_fin.subset (Set.range_comp_subset_range _ _)) continuous_const
    have hint : Integrable (fun w : Fin n → ℝ ↦ schattenNorm 1 (F (z + w) - F z))
        (smoothMixMeasure n) :=
      Integrable.of_bound hmeas.aestronglyMeasurable M₀ (Eventually.of_forall fun w ↦ by
        rw [Real.norm_of_nonneg (schattenNorm_nonneg 1 _)]; exact hdiff_le _ _)
    simpa using integral_mono hint (integrable_const M₀) fun w ↦ hdiff_le _ _
  have hsqrt70 : (1 : ℝ) ≤ √70 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  refine ⟨(6 * √70 * M₀) ^ 2, sq_nonneg _, fun z ↦ ?_, fun j z ↦ ?_⟩
  · have h1 : schattenNorm 1 (smoothMixApprox F z - F z) ≤ 6 * √70 * M₀ := by
      calc schattenNorm 1 (smoothMixApprox F z - F z)
          ≤ 3 * ∫ w : Fin n → ℝ, schattenNorm 1 (F (z + w) - F z) ∂smoothMixMeasure n :=
            schattenNorm_one_smoothMixApprox_sub_le hF_meas hF_sa hF_fin z
        _ ≤ 3 * M₀ := mul_le_mul_of_nonneg_left (h_int_le z) (by norm_num)
        _ ≤ 6 * √70 * M₀ := by nlinarith
    exact sq_le_sq.mpr (by
      rw [abs_of_nonneg (schattenNorm_nonneg 1 _),
        abs_of_nonneg (mul_nonneg (by positivity) hM₀_nonneg)]
      exact h1)
  · have h1 : schattenNorm 1 (fderiv ℝ (smoothMixApprox F) z (Pi.single j 1)) ≤ 6 * √70 * M₀ := by
      have hj_le : schattenNorm 1 (fderiv ℝ (smoothMixApprox F) z (Pi.single j 1)) ≤
          √(∑ i : Fin n,
            schattenNorm 1 (fderiv ℝ (smoothMixApprox F) z (Pi.single i 1)) ^ 2) := by
        rw [← Real.sqrt_sq (schattenNorm_nonneg 1 _)]
        refine Real.sqrt_le_sqrt ?_
        exact Finset.single_le_sum
          (fun i _ ↦ sq_nonneg (schattenNorm 1 (fderiv ℝ (smoothMixApprox F) z (Pi.single i 1))))
          (Finset.mem_univ j)
      exact hj_le.trans
        ((sqrt_sum_schattenNorm_one_fderiv_smoothMixApprox_le hF_meas hF_sa hF_fin z).trans
          (mul_le_mul_of_nonneg_left (h_int_le z) (by positivity)))
    exact sq_le_sq.mpr (by
      rw [abs_of_nonneg (schattenNorm_nonneg 1 _),
        abs_of_nonneg (mul_nonneg (by positivity) hM₀_nonneg)]
      exact h1)

private lemma integral_mul_le_sqrt_mul_sqrt {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {u v : α → ℝ} (hu2 : Integrable (fun x ↦ u x ^ 2) μ)
    (hv2 : Integrable (fun x ↦ v x ^ 2) μ) (huv : Integrable (fun x ↦ u x * v x) μ) :
    ∫ x, u x * v x ∂μ ≤ √(∫ x, u x ^ 2 ∂μ) * √(∫ x, v x ^ 2 ∂μ) := by
  let A : ℝ := √(∫ x, u x ^ 2 ∂μ)
  let B : ℝ := √(∫ x, v x ^ 2 ∂μ)
  have hA0 : 0 ≤ A := Real.sqrt_nonneg _
  have hB0 : 0 ≤ B := Real.sqrt_nonneg _
  have hA2 : A ^ 2 = ∫ x, u x ^ 2 ∂μ := Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
  have hB2 : B ^ 2 = ∫ x, v x ^ 2 ∂μ := Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
  have hexp : ∀ x, (B * u x - A * v x) ^ 2 =
      (B ^ 2 * u x ^ 2 + A ^ 2 * v x ^ 2) - 2 * A * B * (u x * v x) := fun x ↦ by ring
  have hnonneg : 0 ≤ ∫ x, (B * u x - A * v x) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hsub : ∫ x, ((B ^ 2 * u x ^ 2 + A ^ 2 * v x ^ 2) - 2 * A * B * (u x * v x)) ∂μ =
      (∫ x, (B ^ 2 * u x ^ 2 + A ^ 2 * v x ^ 2) ∂μ) - ∫ x, 2 * A * B * (u x * v x) ∂μ :=
    integral_sub ((hu2.const_mul (B ^ 2)).add (hv2.const_mul (A ^ 2)))
      (huv.const_mul (2 * A * B))
  have hadd : ∫ x, (B ^ 2 * u x ^ 2 + A ^ 2 * v x ^ 2) ∂μ =
      (∫ x, B ^ 2 * u x ^ 2 ∂μ) + ∫ x, A ^ 2 * v x ^ 2 ∂μ :=
    integral_add (hu2.const_mul (B ^ 2)) (hv2.const_mul (A ^ 2))
  have heq : ∫ x, (B * u x - A * v x) ^ 2 ∂μ =
      B ^ 2 * (∫ x, u x ^ 2 ∂μ) + A ^ 2 * (∫ x, v x ^ 2 ∂μ) -
        2 * A * B * (∫ x, u x * v x ∂μ) := by
    rw [integral_congr_ae (Eventually.of_forall hexp), hsub, hadd,
      integral_const_mul, integral_const_mul, integral_const_mul]
  rw [heq, ← hA2, ← hB2] at hnonneg
  rcases eq_or_lt_of_le (mul_nonneg hA0 hB0) with hAB0 | hABpos
  · have hzero : ∫ x, u x * v x ∂μ = 0 := by
      rcases mul_eq_zero.mp hAB0.symm with hA | hB
      · have hu_eq : (fun x ↦ u x ^ 2) =ᵐ[μ] 0 := by
          refine (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hu2).mp ?_
          rw [← hA2, hA, sq, mul_zero]
        have huv_eq : (fun x ↦ u x * v x) =ᵐ[μ] 0 := by
          filter_upwards [hu_eq] with x hx
          have : u x = 0 := sq_eq_zero_iff.mp hx
          simp [this]
        exact integral_eq_zero_of_ae huv_eq
      · have hv_eq : (fun x ↦ v x ^ 2) =ᵐ[μ] 0 := by
          refine (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hv2).mp ?_
          rw [← hB2, hB, sq, mul_zero]
        have huv_eq : (fun x ↦ u x * v x) =ᵐ[μ] 0 := by
          filter_upwards [hv_eq] with x hx
          have : v x = 0 := sq_eq_zero_iff.mp hx
          simp [this]
        exact integral_eq_zero_of_ae huv_eq
    linarith
  · have hle : 2 * A * B * ∫ x, u x * v x ∂μ ≤ 2 * A * B * (A * B) := by linarith
    exact le_of_mul_le_mul_left hle (by linarith)

private lemma sq_integral_le_integral_sq_prob {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {φ : α → ℝ}
    (hφ_meas : Measurable φ) {M : ℝ} (hφ_bdd : ∀ x, ‖φ x‖ ≤ M) :
    (∫ x, φ x ∂μ) ^ 2 ≤ ∫ x, φ x ^ 2 ∂μ := by
  have hφ1 : Integrable φ μ :=
    Integrable.of_bound hφ_meas.aestronglyMeasurable M (Eventually.of_forall hφ_bdd)
  have hφ2 : Integrable (fun x ↦ φ x ^ 2) μ :=
    Integrable.of_bound (hφ_meas.pow_const 2).aestronglyMeasurable (M ^ 2)
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
        exact sq_le_sq.mpr (by
          rw [abs_abs, abs_of_nonneg ((norm_nonneg _).trans (hφ_bdd x))]
          exact hφ_bdd x))
  have hcs := integral_mul_le_sqrt_mul_sqrt (u := φ) (v := fun _ ↦ (1 : ℝ)) hφ2
    (integrable_const ((1 : ℝ) ^ 2)) (by simpa using hφ1)
  have h1 : ∫ _ : α, (1 : ℝ) ^ 2 ∂μ = 1 := by simp
  have h1' : ∫ x, φ x * (1 : ℝ) ∂μ = ∫ x, φ x ∂μ := by simp
  rw [h1, h1', Real.sqrt_one, mul_one] at hcs
  have hcs' := integral_mul_le_sqrt_mul_sqrt (u := fun x ↦ -φ x) (v := fun _ ↦ (1 : ℝ))
    (by simpa [neg_sq] using hφ2) (integrable_const ((1 : ℝ) ^ 2)) (by simpa using hφ1.neg)
  simp only [neg_sq, mul_one, one_pow, integral_const, probReal_univ, smul_eq_mul,
    Real.sqrt_one, integral_neg] at hcs'
  calc (∫ x, φ x ∂μ) ^ 2
      ≤ (√(∫ x, φ x ^ 2 ∂μ)) ^ 2 :=
        sq_le_sq.mpr (by
          rw [abs_of_nonneg (Real.sqrt_nonneg _)]
          exact abs_le.mpr ⟨by linarith, hcs⟩)
    _ = ∫ x, φ x ^ 2 ∂μ := Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)

private lemma smoothMixApprox_sub_sq_le_nine_integral {n : ℕ} {d : Type*}
    [Fintype d] [DecidableEq d]
    {F : (Fin n → ℝ) → Matrix d d ℂ} (hF_meas : Measurable F)
    (hF_sa : ∀ y, (F y).IsHermitian) (hF_fin : (Set.range F).Finite) (z : Fin n → ℝ) :
    schattenNorm 1 (F z - smoothMixApprox F z) ^ 2 ≤
      9 * ∫ w : Fin n → ℝ, schattenNorm 1 (F (z + w) - F z) ^ 2 ∂smoothMixMeasure n := by
  obtain ⟨M₀, _, hdiff_le⟩ := finite_range_uniform_bound hF_fin
  have h1 : schattenNorm 1 (F z - smoothMixApprox F z) ≤
      3 * ∫ w : Fin n → ℝ, schattenNorm 1 (F (z + w) - F z) ∂smoothMixMeasure n := by
    rw [schattenNorm_one_sub_comm]
    exact schattenNorm_one_smoothMixApprox_sub_le hF_meas hF_sa hF_fin z
  have h2 : schattenNorm 1 (F z - smoothMixApprox F z) ^ 2 ≤
      9 * (∫ w : Fin n → ℝ, schattenNorm 1 (F (z + w) - F z) ∂smoothMixMeasure n) ^ 2 := by
    calc schattenNorm 1 (F z - smoothMixApprox F z) ^ 2
        ≤ (3 * ∫ w : Fin n → ℝ, schattenNorm 1 (F (z + w) - F z) ∂smoothMixMeasure n) ^ 2 :=
          sq_le_sq.mpr (by
            rw [abs_of_nonneg (schattenNorm_nonneg 1 _),
              abs_of_nonneg (mul_nonneg (by norm_num) (integral_nonneg fun _ ↦
                schattenNorm_nonneg 1 _))]
            exact h1)
      _ = 9 * (∫ w : Fin n → ℝ,
            schattenNorm 1 (F (z + w) - F z) ∂smoothMixMeasure n) ^ 2 := by
          ring
  have hcs : (∫ w : Fin n → ℝ, schattenNorm 1 (F (z + w) - F z) ∂smoothMixMeasure n) ^ 2 ≤
      ∫ w : Fin n → ℝ, schattenNorm 1 (F (z + w) - F z) ^ 2 ∂smoothMixMeasure n := by
    have hm : Measurable (fun w : Fin n → ℝ ↦ schattenNorm 1 (F (z + w) - F z)) :=
      measurable_schattenNorm_sub_continuous_of_finite_range
        (hF_meas.comp (measurable_const.add measurable_id))
        (hF_fin.subset (Set.range_comp_subset_range _ _)) continuous_const
    exact sq_integral_le_integral_sq_prob hm fun w ↦ by
      rw [Real.norm_of_nonneg (schattenNorm_nonneg 1 _)]; exact hdiff_le _ _
  exact h2.trans (mul_le_mul_of_nonneg_left hcs (by norm_num))

private lemma sum_fderiv_smoothMixApprox_sq_le_const_integral {n : ℕ} {d : Type*}
    [Fintype d] [DecidableEq d]
    {F : (Fin n → ℝ) → Matrix d d ℂ} (hF_meas : Measurable F)
    (hF_sa : ∀ y, (F y).IsHermitian) (hF_fin : (Set.range F).Finite) (z : Fin n → ℝ) :
    ∑ j : Fin n, schattenNorm 1 (fderiv ℝ (smoothMixApprox F) z (Pi.single j 1)) ^ 2 ≤
      (6 * √70) ^ 2 *
        ∫ w : Fin n → ℝ, schattenNorm 1 (F (z + w) - F z) ^ 2 ∂smoothMixMeasure n := by
  obtain ⟨M₀, _, hdiff_le⟩ := finite_range_uniform_bound hF_fin
  have h1 := sqrt_sum_schattenNorm_one_fderiv_smoothMixApprox_le hF_meas hF_sa hF_fin z
  have h2 : ∑ j : Fin n, schattenNorm 1 (fderiv ℝ (smoothMixApprox F) z (Pi.single j 1)) ^ 2 ≤
      (6 * √70) ^ 2 *
        (∫ w : Fin n → ℝ, schattenNorm 1 (F (z + w) - F z) ∂smoothMixMeasure n) ^ 2 := by
    calc ∑ j : Fin n, schattenNorm 1 (fderiv ℝ (smoothMixApprox F) z (Pi.single j 1)) ^ 2
        = (√(∑ j : Fin n,
            schattenNorm 1 (fderiv ℝ (smoothMixApprox F) z (Pi.single j 1)) ^ 2)) ^ 2 :=
          (Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).symm
      _ ≤ (6 * √70 *
            ∫ w : Fin n → ℝ, schattenNorm 1 (F (z + w) - F z) ∂smoothMixMeasure n) ^ 2 :=
          sq_le_sq.mpr (by
            rw [abs_of_nonneg (Real.sqrt_nonneg _),
              abs_of_nonneg (mul_nonneg (by positivity)
                (integral_nonneg fun _ ↦ schattenNorm_nonneg 1 _))]
            exact h1)
      _ = (6 * √70) ^ 2 *
            (∫ w : Fin n → ℝ, schattenNorm 1 (F (z + w) - F z) ∂smoothMixMeasure n) ^ 2 := by
          ring
  have hcs : (∫ w : Fin n → ℝ, schattenNorm 1 (F (z + w) - F z) ∂smoothMixMeasure n) ^ 2 ≤
      ∫ w : Fin n → ℝ, schattenNorm 1 (F (z + w) - F z) ^ 2 ∂smoothMixMeasure n := by
    have hm : Measurable (fun w : Fin n → ℝ ↦ schattenNorm 1 (F (z + w) - F z)) :=
      measurable_schattenNorm_sub_continuous_of_finite_range
        (hF_meas.comp (measurable_const.add measurable_id))
        (hF_fin.subset (Set.range_comp_subset_range _ _)) continuous_const
    exact sq_integral_le_integral_sq_prob hm fun w ↦ by
      rw [Real.norm_of_nonneg (schattenNorm_nonneg 1 _)]; exact hdiff_le _ _
  exact h2.trans (mul_le_mul_of_nonneg_left hcs (sq_nonneg _))

/-- **Global `L²` approximation bound**:
for any Hermitian discrete-torus map `f : (Fin n → ZMod m) → Matrix d d ℂ` (`[NeZero m]`),
with `F = periodicFloorExt f` and `g = smoothMixApprox F`,
`m⁻ⁿ ∫_{z ∈ [0, m)^n} ‖F(z) - g(z)‖₁² dz ≤ 9 * 𝔼_{(x, ε)} ‖f(x + ε) - f(x)‖₁²`. -/
theorem torus_smoothMixApprox_sub_sq_le {n m : ℕ} [NeZero m] {d : Type*} [Fintype d] [DecidableEq d]
    (f : (Fin n → ZMod m) → Matrix d d ℂ) (hf_sa : ∀ x, (f x).IsHermitian) :
    let F := periodicFloorExt f
    let g := smoothMixApprox F
    (m : ℝ)⁻¹ ^ n * ∫ z in torusCube n m, schattenNorm 1 (F z - g z) ^ 2 ≤
      9 * 𝔼 p : (Fin n → ZMod m) × (Fin n → ({-1, 0, 1} : Finset ℤ)),
        schattenNorm 1 (f (Metric.metricCotypeTernaryShift p.1 p.2) - f p.1) ^ 2 := by
  dsimp only
  have hF_meas : Measurable (periodicFloorExt f) := measurable_periodicFloorExt f
  have hF_sa : ∀ y, (periodicFloorExt f y).IsHermitian := isHermitian_periodicFloorExt hf_sa
  have hF_fin : (Set.range (periodicFloorExt f)).Finite := finite_range_periodicFloorExt f
  obtain ⟨C, _, hC_sub, _⟩ := smoothMixApprox_uniform_bounds hF_meas hF_sa hF_fin
  obtain ⟨B₀, _, hB₀_pt⟩ := finite_range_uniform_sq_bound hF_fin
  have hg_c1 : ContDiff ℝ 1 (smoothMixApprox (periodicFloorExt f)) :=
    contDiff_smoothMixApprox_one hF_meas hF_fin
  have hLHS_meas : Measurable (fun z : Fin n → ℝ ↦
      schattenNorm 1 (periodicFloorExt f z - smoothMixApprox (periodicFloorExt f) z) ^ 2) :=
    (measurable_schattenNorm_sub_continuous_of_finite_range
      hF_meas hF_fin hg_c1.continuous).pow_const 2
  let R : (Fin n → ℝ) → ℝ := fun z ↦
    9 * ∫ w : Fin n → ℝ,
      schattenNorm 1 (periodicFloorExt f (z + w) - periodicFloorExt f z) ^ 2 ∂smoothMixMeasure n
  have hR_meas : Measurable R := by
    have hp : Measurable (fun q : (Fin n → ℝ) × (Fin n → ℝ) ↦
        schattenNorm 1 (periodicFloorExt f (q.1 + q.2) - periodicFloorExt f q.1) ^ 2) :=
      (measurable_schattenNorm_sub_of_finite_range
        (hF_meas.comp (measurable_fst.add measurable_snd))
        (hF_fin.subset (Set.range_comp_subset_range _ _))
        (hF_meas.comp measurable_fst)
        (hF_fin.subset (Set.range_comp_subset_range _ _))).pow_const 2
    exact measurable_const.mul hp.stronglyMeasurable.integral_prod_right'.measurable
  have hR_bdd : ∀ z, ‖R z‖ ≤ 9 * B₀ := by
    intro z
    rw [Real.norm_of_nonneg (mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ sq_nonneg _))]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    have hm : Measurable (fun w : Fin n → ℝ ↦
        schattenNorm 1 (periodicFloorExt f (z + w) - periodicFloorExt f z) ^ 2) :=
      (measurable_schattenNorm_sub_continuous_of_finite_range
        (hF_meas.comp (measurable_const.add measurable_id))
        (hF_fin.subset (Set.range_comp_subset_range _ _)) continuous_const).pow_const 2
    have hint : Integrable (fun w : Fin n → ℝ ↦
        schattenNorm 1 (periodicFloorExt f (z + w) - periodicFloorExt f z) ^ 2)
        (smoothMixMeasure n) :=
      Integrable.of_bound hm.aestronglyMeasurable B₀ (Eventually.of_forall fun w ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hB₀_pt _ _)
    simpa using integral_mono hint (integrable_const B₀) fun w ↦ hB₀_pt _ _
  have hLHS_int : IntegrableOn (fun z : Fin n → ℝ ↦
      schattenNorm 1 (periodicFloorExt f z - smoothMixApprox (periodicFloorExt f) z) ^ 2)
      (torusCube n m) :=
    integrableOn_torusCube_of_bounded hLHS_meas fun z ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _), schattenNorm_one_sub_comm]
      exact hC_sub z
  have hR_int : IntegrableOn R (torusCube n m) := integrableOn_torusCube_of_bounded hR_meas hR_bdd
  calc (m : ℝ)⁻¹ ^ n * ∫ z in torusCube n m,
          schattenNorm 1 (periodicFloorExt f z - smoothMixApprox (periodicFloorExt f) z) ^ 2
      ≤ (m : ℝ)⁻¹ ^ n * ∫ z in torusCube n m, R z :=
        mul_le_mul_of_nonneg_left (setIntegral_mono_on hLHS_int hR_int (measurableSet_torusCube n m)
          fun z _ ↦ smoothMixApprox_sub_sq_le_nine_integral hF_meas hF_sa hF_fin z)
          (by positivity)
    _ = 9 * ((m : ℝ)⁻¹ ^ n * ∫ z in torusCube n m,
          ∫ w : Fin n → ℝ,
            schattenNorm 1 (periodicFloorExt f (z + w) - periodicFloorExt f z) ^ 2
              ∂smoothMixMeasure n) := by
        rw [integral_const_mul]; ring
    _ = 9 * 𝔼 p : (Fin n → ZMod m) × (Fin n → ({-1, 0, 1} : Finset ℤ)),
          schattenNorm 1 (f (Metric.metricCotypeTernaryShift p.1 p.2) - f p.1) ^ 2 := by
        rw [torus_short_shift_identity]

/-- **Global `L²` gradient bound**:
for any Hermitian discrete-torus map `f : (Fin n → ZMod m) → Matrix d d ℂ` (`[NeZero m]`),
with `F = periodicFloorExt f` and `g = smoothMixApprox F`,
`∑ j, m⁻ⁿ ∫_{z ∈ [0, m)^n} ‖∂_j g(z)‖₁² dz ≤ (6 * √70)² * 𝔼_{(x, ε)} ‖f(x + ε) - f(x)‖₁²`. -/
theorem torus_smoothMixApprox_fderiv_sq_le {n m : ℕ} [NeZero m] {d : Type*}
    [Fintype d] [DecidableEq d]
    (f : (Fin n → ZMod m) → Matrix d d ℂ) (hf_sa : ∀ x, (f x).IsHermitian) :
    let F := periodicFloorExt f
    let g := smoothMixApprox F
    ∑ j : Fin n, (m : ℝ)⁻¹ ^ n *
        ∫ z in torusCube n m, schattenNorm 1 (fderiv ℝ g z (Pi.single j 1)) ^ 2 ≤
      (6 * √70) ^ 2 * 𝔼 p : (Fin n → ZMod m) × (Fin n → ({-1, 0, 1} : Finset ℤ)),
        schattenNorm 1 (f (Metric.metricCotypeTernaryShift p.1 p.2) - f p.1) ^ 2 := by
  dsimp only
  have hF_meas : Measurable (periodicFloorExt f) := measurable_periodicFloorExt f
  have hF_sa : ∀ y, (periodicFloorExt f y).IsHermitian := isHermitian_periodicFloorExt hf_sa
  have hF_fin : (Set.range (periodicFloorExt f)).Finite := finite_range_periodicFloorExt f
  obtain ⟨C, _, _, hC_deriv⟩ := smoothMixApprox_uniform_bounds hF_meas hF_sa hF_fin
  obtain ⟨B₀, _, hB₀_pt⟩ := finite_range_uniform_sq_bound hF_fin
  have hg_c1 : ContDiff ℝ 1 (smoothMixApprox (periodicFloorExt f)) :=
    contDiff_smoothMixApprox_one hF_meas hF_fin
  have hterm_meas : ∀ j : Fin n,
      Measurable (fun z : Fin n → ℝ ↦
        schattenNorm 1 (fderiv ℝ (smoothMixApprox (periodicFloorExt f)) z (Pi.single j 1)) ^ 2) :=
    fun j ↦ (continuous_schattenNorm_one.comp
      ((hg_c1.continuous_fderiv one_ne_zero).clm_apply continuous_const)).measurable.pow_const 2
  have hterm_int : ∀ j : Fin n,
      IntegrableOn (fun z : Fin n → ℝ ↦
        schattenNorm 1 (fderiv ℝ (smoothMixApprox (periodicFloorExt f)) z (Pi.single j 1)) ^ 2)
        (torusCube n m) := fun j ↦
    integrableOn_torusCube_of_bounded (hterm_meas j) fun z ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hC_deriv j z
  let R : (Fin n → ℝ) → ℝ := fun z ↦
    (6 * √70) ^ 2 * ∫ w : Fin n → ℝ,
      schattenNorm 1 (periodicFloorExt f (z + w) - periodicFloorExt f z) ^ 2 ∂smoothMixMeasure n
  have hR_meas : Measurable R := by
    have hp : Measurable (fun q : (Fin n → ℝ) × (Fin n → ℝ) ↦
        schattenNorm 1 (periodicFloorExt f (q.1 + q.2) - periodicFloorExt f q.1) ^ 2) :=
      (measurable_schattenNorm_sub_of_finite_range
        (hF_meas.comp (measurable_fst.add measurable_snd))
        (hF_fin.subset (Set.range_comp_subset_range _ _))
        (hF_meas.comp measurable_fst)
        (hF_fin.subset (Set.range_comp_subset_range _ _))).pow_const 2
    exact measurable_const.mul hp.stronglyMeasurable.integral_prod_right'.measurable
  have hR_bdd : ∀ z, ‖R z‖ ≤ (6 * √70) ^ 2 * B₀ := by
    intro z
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _))]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    have hm : Measurable (fun w : Fin n → ℝ ↦
        schattenNorm 1 (periodicFloorExt f (z + w) - periodicFloorExt f z) ^ 2) :=
      (measurable_schattenNorm_sub_continuous_of_finite_range
        (hF_meas.comp (measurable_const.add measurable_id))
        (hF_fin.subset (Set.range_comp_subset_range _ _)) continuous_const).pow_const 2
    have hint : Integrable (fun w : Fin n → ℝ ↦
        schattenNorm 1 (periodicFloorExt f (z + w) - periodicFloorExt f z) ^ 2)
        (smoothMixMeasure n) :=
      Integrable.of_bound hm.aestronglyMeasurable B₀ (Eventually.of_forall fun w ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hB₀_pt _ _)
    simpa using integral_mono hint (integrable_const B₀) fun w ↦ hB₀_pt _ _
  have hR_int : IntegrableOn R (torusCube n m) := integrableOn_torusCube_of_bounded hR_meas hR_bdd
  calc ∑ j : Fin n, (m : ℝ)⁻¹ ^ n *
          ∫ z in torusCube n m,
            schattenNorm 1 (fderiv ℝ (smoothMixApprox (periodicFloorExt f)) z (Pi.single j 1)) ^ 2
      = (m : ℝ)⁻¹ ^ n * ∑ j : Fin n,
          ∫ z in torusCube n m,
            schattenNorm 1
              (fderiv ℝ (smoothMixApprox (periodicFloorExt f)) z (Pi.single j 1)) ^ 2 := by
        rw [Finset.mul_sum]
    _ = (m : ℝ)⁻¹ ^ n * ∫ z in torusCube n m,
          ∑ j : Fin n,
            schattenNorm 1
              (fderiv ℝ (smoothMixApprox (periodicFloorExt f)) z (Pi.single j 1)) ^ 2 := by
        rw [integral_finset_sum_torusCube _ fun j _ ↦ hterm_int j]
    _ ≤ (m : ℝ)⁻¹ ^ n * ∫ z in torusCube n m, R z :=
        mul_le_mul_of_nonneg_left
          (setIntegral_mono_on
            (integrableOn_finset_sum_torusCube _ fun j _ ↦ hterm_int j) hR_int
            (measurableSet_torusCube n m) fun z _ ↦
              sum_fderiv_smoothMixApprox_sq_le_const_integral hF_meas hF_sa hF_fin z)
          (by positivity)
    _ = (6 * √70) ^ 2 * ((m : ℝ)⁻¹ ^ n * ∫ z in torusCube n m,
          ∫ w : Fin n → ℝ,
            schattenNorm 1 (periodicFloorExt f (z + w) - periodicFloorExt f z) ^ 2
              ∂smoothMixMeasure n) := by
        rw [integral_const_mul]; ring
    _ = (6 * √70) ^ 2 * 𝔼 p : (Fin n → ZMod m) × (Fin n → ({-1, 0, 1} : Finset ℤ)),
          schattenNorm 1 (f (Metric.metricCotypeTernaryShift p.1 p.2) - f p.1) ^ 2 := by
        rw [torus_short_shift_identity]

private lemma integral_sq_integral_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (H : α → β → ℝ) (hH_meas : Measurable (Function.uncurry H))
    {M : ℝ} (hM : 0 ≤ M) (hH_bdd : ∀ z t, 0 ≤ H z t ∧ H z t ≤ M) :
    ∫ z, (∫ t, H z t ∂ν) ^ 2 ∂μ = ∫ s, ∫ t, (∫ z, H z s * H z t ∂μ) ∂ν ∂ν := by
  have h_pair (z : α) : (∫ t, H z t ∂ν) ^ 2 = ∫ s, ∫ t, H z s * H z t ∂ν ∂ν := by
    rw [sq, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
    dsimp only
    rw [mul_comm, ← integral_const_mul]
  simp_rw [h_pair]
  let Φ : α × (β × β) → ℝ := fun q ↦ H q.1 q.2.1 * H q.1 q.2.2
  have hΦ_meas : Measurable Φ :=
    (hH_meas.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul
      (hH_meas.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  have hΦ_int : Integrable Φ (μ.prod (ν.prod ν)) :=
    Integrable.of_bound hΦ_meas.aestronglyMeasurable (M * M) (Eventually.of_forall fun q ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (hH_bdd _ _).1 (hH_bdd _ _).1)]
      exact mul_le_mul (hH_bdd _ _).2 (hH_bdd _ _).2 (hH_bdd _ _).1 hM)
  have hΦ_slice (z : α) : Integrable (fun p : β × β ↦ Φ (z, p)) (ν.prod ν) :=
    Integrable.of_bound
      (hΦ_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable (M * M)
      (Eventually.of_forall fun p ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (hH_bdd _ _).1 (hH_bdd _ _).1)]
        exact mul_le_mul (hH_bdd _ _).2 (hH_bdd _ _).2 (hH_bdd _ _).1 hM)
  calc ∫ z, (∫ s, ∫ t, H z s * H z t ∂ν ∂ν) ∂μ
      = ∫ z, (∫ p : β × β, Φ (z, p) ∂(ν.prod ν)) ∂μ := by
        refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
        exact (integral_prod (fun p : β × β ↦ Φ (z, p)) (hΦ_slice z)).symm
    _ = ∫ q, Φ q ∂(μ.prod (ν.prod ν)) := (integral_prod Φ hΦ_int).symm
    _ = ∫ p : β × β, (∫ z, Φ (z, p) ∂μ) ∂(ν.prod ν) := integral_prod_symm Φ hΦ_int
    _ = ∫ s, ∫ t, (∫ z, H z s * H z t ∂μ) ∂ν ∂ν :=
        integral_prod (fun p : β × β ↦ ∫ z, Φ (z, p) ∂μ) hΦ_int.integral_prod_right

private lemma smoothMixApprox_shift_sq_le_aux {n m : ℕ} {d : Type*}
    [Fintype d] [DecidableEq d]
    {g : (Fin n → ℝ) → Matrix d d ℂ} (hg_c1 : ContDiff ℝ 1 g)
    (j : Fin n) (hg_per : ∀ z : Fin n → ℝ, g (z + (m : ℝ) • Pi.single j 1) = g z)
    {C : ℝ} (hC0 : 0 ≤ C)
    (hC_deriv : ∀ z : Fin n → ℝ, schattenNorm 1 (fderiv ℝ g z (Pi.single j 1)) ^ 2 ≤ C) :
    (m : ℝ)⁻¹ ^ n *
        ∫ z in torusCube n m,
          schattenNorm 1 (g (z + ((m / 2 : ℕ) : ℝ) • Pi.single j 1) - g z) ^ 2 ≤
      ((m / 2 : ℕ) : ℝ) ^ 2 *
        ((m : ℝ)⁻¹ ^ n *
          ∫ z in torusCube n m, schattenNorm 1 (fderiv ℝ g z (Pi.single j 1)) ^ 2) := by
  let T : ℝ := ((m / 2 : ℕ) : ℝ)
  have hT0 : 0 ≤ T := Nat.cast_nonneg _
  let H : (Fin n → ℝ) → ℝ → ℝ := fun z t ↦
    schattenNorm 1 (fderiv ℝ g (z + t • Pi.single j 1) (Pi.single j 1))
  have hH_cont : Continuous (Function.uncurry H) :=
    continuous_schattenNorm_one.comp
      (((hg_c1.continuous_fderiv one_ne_zero).comp
        (continuous_fst.add (continuous_snd.smul continuous_const))).clm_apply continuous_const)
  have hH_meas : Measurable (Function.uncurry H) := hH_cont.measurable
  have hH_bdd : ∀ z t, 0 ≤ H z t ∧ H z t ≤ √C := fun z t ↦
    ⟨schattenNorm_nonneg 1 _, Real.le_sqrt_of_sq_le (hC_deriv (z + t • Pi.single j 1))⟩
  let D_j : ℝ := ∫ z in torusCube n m, schattenNorm 1 (fderiv ℝ g z (Pi.single j 1)) ^ 2
  have hD_nonneg : 0 ≤ D_j := setIntegral_nonneg (measurableSet_torusCube n m) fun _ _ ↦ sq_nonneg _
  have hD_shift (t : ℝ) : ∫ z in torusCube n m, H z t ^ 2 = D_j := by
    refine integral_torusCube_add_single_eq_of_periodic (m := m) (C := C)
      (φ := fun z ↦ schattenNorm 1 (fderiv ℝ g z (Pi.single j 1)) ^ 2) ?_ ?_ j (fun z ↦ ?_) t
    · exact (continuous_schattenNorm_one.comp
        ((hg_c1.continuous_fderiv one_ne_zero).clm_apply continuous_const)).measurable.pow_const 2
    · intro z
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hC_deriv z
    · have harg : (fun y : Fin n → ℝ ↦ g (y + (m : ℝ) • Pi.single j 1)) = g := funext hg_per
      have hfd : fderiv ℝ g (z + (m : ℝ) • Pi.single j 1) = fderiv ℝ g z := by
        have hcomp :=
          (hg_c1.differentiable one_ne_zero (z + (m : ℝ) • Pi.single j 1)).hasFDerivAt.comp z
            ((hasFDerivAt_id z).add_const ((m : ℝ) • Pi.single j 1))
        have h1 : fderiv ℝ (fun y : Fin n → ℝ ↦ g (y + (m : ℝ) • Pi.single j 1)) z =
            fderiv ℝ g (z + (m : ℝ) • Pi.single j 1) :=
          hcomp.fderiv
        rw [← h1, harg]
      simp [hfd]
  have h_ftc (z : Fin n → ℝ) :
      schattenNorm 1 (g (z + T • Pi.single j 1) - g z) ≤ ∫ t in Set.Ioc (0 : ℝ) T, H z t := by
    let γ : ℝ → Matrix d d ℂ := fun t ↦ g (z + t • Pi.single j 1)
    let γ' : ℝ → Matrix d d ℂ := fun t ↦ fderiv ℝ g (z + t • Pi.single j 1) (Pi.single j 1)
    have hγ_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) T, HasDerivAt γ (γ' t) t := by
      intro t _
      have hline : HasDerivAt (fun s : ℝ ↦ z + s • (Pi.single j 1 : Fin n → ℝ))
          (Pi.single j 1) t := by
        simpa using
          (HasDerivAt.smul_const (hasDerivAt_id t) (Pi.single j 1 : Fin n → ℝ)).const_add z
      exact (hg_c1.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t hline
    have hγ'_cont : Continuous γ' := by
      have hfd_cont : Continuous (fderiv ℝ g) := hg_c1.continuous_fderiv one_ne_zero
      have hline_cont : Continuous (fun t : ℝ ↦ z + t • (Pi.single j 1 : Fin n → ℝ)) := by
        fun_prop
      exact (hfd_cont.comp hline_cont).clm_apply continuous_const
    have hftc_eq : g (z + T • Pi.single j 1) - g z = intervalIntegral γ' 0 T volume := by
      have h0 : γ 0 = g z := by simp [γ]
      have hT : γ T = g (z + T • Pi.single j 1) := rfl
      rw [← hT, ← h0, intervalIntegral.integral_eq_sub_of_hasDerivAt hγ_deriv
        (hγ'_cont.intervalIntegrable 0 T)]
    rw [hftc_eq, intervalIntegral.integral_of_le hT0]
    exact schattenNorm_one_integral_le hγ'_cont.integrableOn_Ioc
  let μz : Measure (Fin n → ℝ) := volume.restrict (torusCube n m)
  let μt : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) T)
  have hμz_fin : IsFiniteMeasure μz :=
    ⟨by rw [Measure.restrict_apply_univ, volume_torusCube]; exact ENNReal.ofReal_lt_top⟩
  have hμt_fin : IsFiniteMeasure μt :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have h_step1 : ∫ z in torusCube n m, schattenNorm 1 (g (z + T • Pi.single j 1) - g z) ^ 2 ≤
      ∫ z, (∫ t, H z t ∂μt) ^ 2 ∂μz := by
    refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _) ?_
      (Eventually.of_forall fun z ↦ ?_)
    · refine Integrable.of_bound
        ((hH_meas.stronglyMeasurable.integral_prod_right').measurable.pow_const
          2).aestronglyMeasurable
        ((T * √C) ^ 2) (Eventually.of_forall fun z ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hlin : ∫ t, H z t ∂μt ≤ T * √C := by
        have hint1 : Integrable (H z) μt :=
          Integrable.of_bound
            (hH_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
            (√C) (Eventually.of_forall fun t ↦ by
              rw [Real.norm_of_nonneg (hH_bdd z t).1]
              exact (hH_bdd z t).2)
        calc ∫ t, H z t ∂μt ≤ ∫ _ : ℝ, √C ∂μt :=
              integral_mono hint1 (integrable_const _) fun t ↦ (hH_bdd z t).2
          _ = T * √C := by
              simp [μt, Measure.real, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hT0]
      exact sq_le_sq.mpr (by
        rw [abs_of_nonneg (integral_nonneg fun _ ↦ (hH_bdd _ _).1),
          abs_of_nonneg (mul_nonneg hT0 (Real.sqrt_nonneg C))]
        exact hlin)
    · exact sq_le_sq.mpr (by
        rw [abs_of_nonneg (schattenNorm_nonneg 1 _),
          abs_of_nonneg (integral_nonneg fun _ ↦ (hH_bdd _ _).1)]
        exact h_ftc z)
  have h_cs_inner (s t : ℝ) : ∫ z, H z s * H z t ∂μz ≤ D_j := by
    have hu2 : Integrable (fun z ↦ H z s ^ 2) μz :=
      Integrable.of_bound
        ((hH_meas.comp (measurable_id.prodMk measurable_const)).pow_const 2).aestronglyMeasurable
        C (Eventually.of_forall fun z ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hC_deriv (z + s • Pi.single j 1))
    have hv2 : Integrable (fun z ↦ H z t ^ 2) μz :=
      Integrable.of_bound
        ((hH_meas.comp (measurable_id.prodMk measurable_const)).pow_const 2).aestronglyMeasurable
        C (Eventually.of_forall fun z ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hC_deriv (z + t • Pi.single j 1))
    have huv : Integrable (fun z ↦ H z s * H z t) μz :=
      Integrable.of_bound
        ((hH_meas.comp (measurable_id.prodMk measurable_const)).mul
          (hH_meas.comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable
        C (Eventually.of_forall fun z ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (hH_bdd z s).1 (hH_bdd z t).1)]
          calc H z s * H z t ≤ √C * √C :=
                mul_le_mul (hH_bdd z s).2 (hH_bdd z t).2 (hH_bdd z t).1 (Real.sqrt_nonneg C)
            _ = C := Real.mul_self_sqrt hC0)
    calc ∫ z, H z s * H z t ∂μz
        ≤ √(∫ z, H z s ^ 2 ∂μz) * √(∫ z, H z t ^ 2 ∂μz) :=
          integral_mul_le_sqrt_mul_sqrt hu2 hv2 huv
      _ = √D_j * √D_j := by rw [hD_shift s, hD_shift t]
      _ = D_j := Real.mul_self_sqrt hD_nonneg
  have h_sq_le : ∫ z in torusCube n m, schattenNorm 1 (g (z + T • Pi.single j 1) - g z) ^ 2 ≤
      T ^ 2 * D_j := by
    calc ∫ z in torusCube n m, schattenNorm 1 (g (z + T • Pi.single j 1) - g z) ^ 2
        ≤ ∫ s, ∫ t, (∫ z, H z s * H z t ∂μz) ∂μt ∂μt :=
          h_step1.trans_eq (integral_sq_integral_eq H hH_meas (Real.sqrt_nonneg C) hH_bdd)
      _ ≤ ∫ _ : ℝ, ∫ _ : ℝ, D_j ∂μt ∂μt := by
          refine integral_mono_of_nonneg
            (Eventually.of_forall fun s ↦ integral_nonneg fun t ↦
              integral_nonneg fun z ↦ mul_nonneg (hH_bdd z s).1 (hH_bdd z t).1)
            (integrable_const _) (Eventually.of_forall fun s ↦ ?_)
          refine integral_mono_of_nonneg
            (Eventually.of_forall fun t ↦
              integral_nonneg fun z ↦ mul_nonneg (hH_bdd z s).1 (hH_bdd z t).1)
            (integrable_const D_j) (Eventually.of_forall fun t ↦ h_cs_inner s t)
      _ = T ^ 2 * D_j := by
          simp [μt, Measure.real, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hT0]
          ring
  calc (m : ℝ)⁻¹ ^ n *
        ∫ z in torusCube n m, schattenNorm 1 (g (z + T • Pi.single j 1) - g z) ^ 2
      ≤ (m : ℝ)⁻¹ ^ n * (T ^ 2 * D_j) := mul_le_mul_of_nonneg_left h_sq_le (by positivity)
    _ = T ^ 2 * ((m : ℝ)⁻¹ ^ n * D_j) := by ring

/-- **Fundamental theorem of calculus + Minkowski bound**:
for any Hermitian discrete-torus map `f : (Fin n → ZMod m) → Matrix d d ℂ` (`[NeZero m]`),
with `F = periodicFloorExt f` and `g = smoothMixApprox F`,
`(m⁻ⁿ ∫_{z ∈ [0, m)^n} ‖g(z + (m/2) e_j) - g(z)‖₁² dz) ≤`
`((m / 2 : ℕ) : ℝ)² * (m⁻ⁿ ∫_{z ∈ [0, m)^n} ‖∂_j g(z)‖₁² dz)`. -/
theorem torus_smoothMixApprox_shift_sq_le {n m : ℕ} [NeZero m] {d : Type*}
    [Fintype d] [DecidableEq d]
    (f : (Fin n → ZMod m) → Matrix d d ℂ) (hf_sa : ∀ x, (f x).IsHermitian) (j : Fin n) :
    let F := periodicFloorExt f
    let g := smoothMixApprox F
    (m : ℝ)⁻¹ ^ n *
        ∫ z in torusCube n m,
          schattenNorm 1 (g (z + ((m / 2 : ℕ) : ℝ) • Pi.single j 1) - g z) ^ 2 ≤
      ((m / 2 : ℕ) : ℝ) ^ 2 *
        ((m : ℝ)⁻¹ ^ n *
          ∫ z in torusCube n m, schattenNorm 1 (fderiv ℝ g z (Pi.single j 1)) ^ 2) := by
  dsimp only
  have hF_meas : Measurable (periodicFloorExt f) := measurable_periodicFloorExt f
  have hF_sa : ∀ y, (periodicFloorExt f y).IsHermitian := isHermitian_periodicFloorExt hf_sa
  have hF_fin : (Set.range (periodicFloorExt f)).Finite := finite_range_periodicFloorExt f
  obtain ⟨C, hC0, _, hC_deriv⟩ := smoothMixApprox_uniform_bounds hF_meas hF_sa hF_fin
  exact smoothMixApprox_shift_sq_le_aux (contDiff_smoothMixApprox_one hF_meas hF_fin) j
    (fun z ↦ smoothMixApprox_periodic_single m j (periodicFloorExt_periodic_single f j) z)
    hC0 (hC_deriv j)

end TorusSmoothing

/-! ### 3. Step I (Hermitian Matrices) and Step II (Arbitrary Finite Matrices) -/

section FiniteDimMain

private lemma euclidean_l2_triangle {n : ℕ} (a b c : Fin n → ℝ)
    (ha : ∀ j, 0 ≤ a j) (hb : ∀ j, 0 ≤ b j) (hc : ∀ j, 0 ≤ c j)
    (hle : ∀ j, a j ≤ b j + c j) :
    √(∑ j : Fin n, a j ^ 2) ≤ √(∑ j : Fin n, b j ^ 2) + √(∑ j : Fin n, c j ^ 2) := by
  let vb : PiLp 2 (fun _ : Fin n ↦ ℝ) := WithLp.toLp 2 b
  let vc : PiLp 2 (fun _ : Fin n ↦ ℝ) := WithLp.toLp 2 c
  have hvb : ‖vb‖ = √(∑ j : Fin n, b j ^ 2) := by
    rw [PiLp.norm_eq_of_L2]; simp [vb, Real.norm_eq_abs, sq_abs]
  have hvc : ‖vc‖ = √(∑ j : Fin n, c j ^ 2) := by
    rw [PiLp.norm_eq_of_L2]; simp [vc, Real.norm_eq_abs, sq_abs]
  have hbc : ‖vb + vc‖ = √(∑ j : Fin n, (b j + c j) ^ 2) := by
    rw [PiLp.norm_eq_of_L2]; simp [vb, vc, Real.norm_eq_abs, sq_abs]
  have hsum_le : √(∑ j : Fin n, a j ^ 2) ≤ √(∑ j : Fin n, (b j + c j) ^ 2) := by
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ ↦ ?_)
    exact sq_le_sq.mpr (by
      rw [abs_of_nonneg (ha j), abs_of_nonneg (add_nonneg (hb j) (hc j))]
      exact hle j)
  calc √(∑ j : Fin n, a j ^ 2)
      ≤ √(∑ j : Fin n, (b j + c j) ^ 2) := hsum_le
    _ = ‖vb + vc‖ := hbc.symm
    _ ≤ ‖vb‖ + ‖vc‖ := norm_add_le vb vc
    _ = √(∑ j : Fin n, b j ^ 2) + √(∑ j : Fin n, c j ^ 2) := by rw [hvb, hvc]

private lemma l2_measure_triangle {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] {a b : α → ℝ}
    (ha_meas : Measurable a) (hb_meas : Measurable b)
    (ha0 : ∀ z, 0 ≤ a z) (hb0 : ∀ z, 0 ≤ b z)
    {Ca Cb : ℝ} (ha_bdd : ∀ z, a z ^ 2 ≤ Ca) (hb_bdd : ∀ z, b z ^ 2 ≤ Cb) :
    √(∫ z, (a z + b z) ^ 2 ∂μ) ≤ √(∫ z, a z ^ 2 ∂μ) + √(∫ z, b z ^ 2 ∂μ) := by
  have ha2 : Integrable (fun z ↦ a z ^ 2) μ :=
    Integrable.of_bound (ha_meas.pow_const 2).aestronglyMeasurable Ca
      (Eventually.of_forall fun z ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact ha_bdd z)
  have hb2 : Integrable (fun z ↦ b z ^ 2) μ :=
    Integrable.of_bound (hb_meas.pow_const 2).aestronglyMeasurable Cb
      (Eventually.of_forall fun z ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hb_bdd z)
  have hab : Integrable (fun z ↦ a z * b z) μ :=
    Integrable.of_bound (ha_meas.mul hb_meas).aestronglyMeasurable (max Ca Cb)
      (Eventually.of_forall fun z ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (ha0 z) (hb0 z))]
        nlinarith [ha0 z, hb0 z, ha_bdd z, hb_bdd z, sq_nonneg (a z - b z),
          le_max_left Ca Cb, le_max_right Ca Cb])
  have hexp : ∀ z, (a z + b z) ^ 2 = (a z ^ 2 + b z ^ 2) + 2 * (a z * b z) := fun z ↦ by ring
  have hadd1 : ∫ z, ((a z ^ 2 + b z ^ 2) + 2 * (a z * b z)) ∂μ =
      (∫ z, (a z ^ 2 + b z ^ 2) ∂μ) + ∫ z, 2 * (a z * b z) ∂μ :=
    integral_add (ha2.add hb2) (hab.const_mul 2)
  have hadd2 : ∫ z, (a z ^ 2 + b z ^ 2) ∂μ = (∫ z, a z ^ 2 ∂μ) + ∫ z, b z ^ 2 ∂μ :=
    integral_add ha2 hb2
  have heq : ∫ z, (a z + b z) ^ 2 ∂μ =
      (∫ z, a z ^ 2 ∂μ) + (∫ z, b z ^ 2 ∂μ) + 2 * (∫ z, a z * b z ∂μ) := by
    rw [integral_congr_ae (Eventually.of_forall hexp), hadd1, hadd2, integral_const_mul]
  have hsq_le : ∫ z, (a z + b z) ^ 2 ∂μ ≤
      (√(∫ z, a z ^ 2 ∂μ) + √(∫ z, b z ^ 2 ∂μ)) ^ 2 := by
    rw [heq]
    have hcs := integral_mul_le_sqrt_mul_sqrt ha2 hb2 hab
    have hA2 : √(∫ z, a z ^ 2 ∂μ) ^ 2 = ∫ z, a z ^ 2 ∂μ :=
      Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
    have hB2 : √(∫ z, b z ^ 2 ∂μ) ^ 2 = ∫ z, b z ^ 2 ∂μ :=
      Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
    nlinarith [Real.sqrt_nonneg (∫ z, a z ^ 2 ∂μ), Real.sqrt_nonneg (∫ z, b z ^ 2 ∂μ)]
  exact Real.sqrt_le_iff.mpr ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), hsq_le⟩

private lemma l2_measure_three_triangle {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] {u₀ u₁ u₂ u₃ : α → ℝ}
    (hu₀_meas : Measurable u₀) (hu₁_meas : Measurable u₁)
    (hu₂_meas : Measurable u₂) (hu₃_meas : Measurable u₃)
    (hu₀0 : ∀ z, 0 ≤ u₀ z) (hu₁0 : ∀ z, 0 ≤ u₁ z)
    (hu₂0 : ∀ z, 0 ≤ u₂ z) (hu₃0 : ∀ z, 0 ≤ u₃ z)
    {C₀ C₁ C₂ C₃ : ℝ}
    (hu₀_bdd : ∀ z, u₀ z ^ 2 ≤ C₀) (hu₁_bdd : ∀ z, u₁ z ^ 2 ≤ C₁)
    (hu₂_bdd : ∀ z, u₂ z ^ 2 ≤ C₂) (hu₃_bdd : ∀ z, u₃ z ^ 2 ≤ C₃)
    (h_pt : ∀ z, u₀ z ≤ (u₁ z + u₂ z) + u₃ z)
    {w : ℝ} (hw : 0 ≤ w) :
    √(w * ∫ z, u₀ z ^ 2 ∂μ) ≤
      √(w * ∫ z, u₁ z ^ 2 ∂μ) + √(w * ∫ z, u₂ z ^ 2 ∂μ) + √(w * ∫ z, u₃ z ^ 2 ∂μ) := by
  have hu₀_int : Integrable (fun z ↦ u₀ z ^ 2) μ :=
    Integrable.of_bound (hu₀_meas.pow_const 2).aestronglyMeasurable C₀
      (Eventually.of_forall fun z ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hu₀_bdd z)
  have hu₁₂_bdd : ∀ z, (u₁ z + u₂ z) ^ 2 ≤ 2 * (C₁ + C₂) := fun z ↦ by
    nlinarith [sq_nonneg (u₁ z - u₂ z), hu₁_bdd z, hu₂_bdd z]
  have hu₁₂₃_bdd : ∀ z, ((u₁ z + u₂ z) + u₃ z) ^ 2 ≤ 2 * (2 * (C₁ + C₂) + C₃) := fun z ↦ by
    nlinarith [sq_nonneg ((u₁ z + u₂ z) - u₃ z), hu₁₂_bdd z, hu₃_bdd z]
  have hu₁₂₃_int : Integrable (fun z ↦ ((u₁ z + u₂ z) + u₃ z) ^ 2) μ :=
    Integrable.of_bound (((hu₁_meas.add hu₂_meas).add hu₃_meas).pow_const 2).aestronglyMeasurable
      (2 * (2 * (C₁ + C₂) + C₃)) (Eventually.of_forall fun z ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hu₁₂₃_bdd z)
  have hm2 := l2_measure_triangle μ (hu₁_meas.add hu₂_meas) hu₃_meas
    (fun z ↦ add_nonneg (hu₁0 z) (hu₂0 z)) hu₃0 hu₁₂_bdd hu₃_bdd
  have hm3 := l2_measure_triangle μ hu₁_meas hu₂_meas hu₁0 hu₂0 hu₁_bdd hu₂_bdd
  have h_int_u0 : ∫ z, u₀ z ^ 2 ∂μ ≤
      (√(∫ z, u₁ z ^ 2 ∂μ) + √(∫ z, u₂ z ^ 2 ∂μ) + √(∫ z, u₃ z ^ 2 ∂μ)) ^ 2 := by
    have hm1 : ∫ z, u₀ z ^ 2 ∂μ ≤ ∫ z, ((u₁ z + u₂ z) + u₃ z) ^ 2 ∂μ :=
      integral_mono hu₀_int hu₁₂₃_int fun z ↦ sq_le_sq.mpr (by
        rw [abs_of_nonneg (hu₀0 z),
          abs_of_nonneg (add_nonneg (add_nonneg (hu₁0 z) (hu₂0 z)) (hu₃0 z))]
        exact h_pt z)
    have hsq2 : ∫ z, ((u₁ z + u₂ z) + u₃ z) ^ 2 ∂μ ≤
        (√(∫ z, (u₁ z + u₂ z) ^ 2 ∂μ) + √(∫ z, u₃ z ^ 2 ∂μ)) ^ 2 := by
      have hnonneg : 0 ≤ √(∫ z, (u₁ z + u₂ z) ^ 2 ∂μ) + √(∫ z, u₃ z ^ 2 ∂μ) :=
        add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      calc ∫ z, ((u₁ z + u₂ z) + u₃ z) ^ 2 ∂μ
          = √(∫ z, ((u₁ z + u₂ z) + u₃ z) ^ 2 ∂μ) ^ 2 :=
            (Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)).symm
        _ ≤ (√(∫ z, (u₁ z + u₂ z) ^ 2 ∂μ) + √(∫ z, u₃ z ^ 2 ∂μ)) ^ 2 :=
            sq_le_sq.mpr (by
              rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg hnonneg]; exact hm2)
    refine hm1.trans (hsq2.trans (sq_le_sq.mpr ?_))
    rw [abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)),
      abs_of_nonneg (add_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
        (Real.sqrt_nonneg _))]
    linarith
  rw [Real.sqrt_mul hw, Real.sqrt_mul hw, Real.sqrt_mul hw, Real.sqrt_mul hw,
    ← mul_add, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg w)
  exact Real.sqrt_le_iff.mpr
    ⟨add_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _),
     h_int_u0⟩

private lemma coord_triangle_bound {n m : ℕ} [NeZero m] {d : Type*} [Fintype d] [DecidableEq d]
    (f : (Fin n → ZMod m) → Matrix d d ℂ)
    (F g : (Fin n → ℝ) → Matrix d d ℂ)
    (hF_meas : Measurable F) (hF_fin : (Set.range F).Finite) (hg_cont : Continuous g)
    (hF_long : ∀ j : Fin n,
      (m : ℝ)⁻¹ ^ n *
          ∫ z in torusCube n m,
            schattenNorm 1 (F (z + ((m / 2 : ℕ) : ℝ) • Pi.single j 1) - F z) ^ 2 =
        𝔼 x : Fin n → ZMod m,
          schattenNorm 1 (f (x + Pi.single j ((m / 2 : ℕ) : ZMod m)) - f x) ^ 2)
    (h_fg_shift : ∀ j : Fin n,
      (m : ℝ)⁻¹ ^ n *
          ∫ z in torusCube n m,
            schattenNorm 1
              (F (z + ((m / 2 : ℕ) : ℝ) • Pi.single j 1) -
                g (z + ((m / 2 : ℕ) : ℝ) • Pi.single j 1)) ^ 2 =
        (m : ℝ)⁻¹ ^ n * ∫ z in torusCube n m, schattenNorm 1 (F z - g z) ^ 2)
    {M₀ C : ℝ} (hM₀ : 0 ≤ M₀)
    (hF_bdd : ∀ y₁ y₂ : Fin n → ℝ, schattenNorm 1 (F y₁ - F y₂) ≤ M₀)
    (hC_sub : ∀ z : Fin n → ℝ, schattenNorm 1 (g z - F z) ^ 2 ≤ C)
    (j : Fin n) :
    √(𝔼 x : Fin n → ZMod m,
        schattenNorm 1 (f (x + Pi.single j ((m / 2 : ℕ) : ZMod m)) - f x) ^ 2) ≤
      2 * √((m : ℝ)⁻¹ ^ n * ∫ z in torusCube n m, schattenNorm 1 (F z - g z) ^ 2) +
        √((m : ℝ)⁻¹ ^ n *
          ∫ z in torusCube n m,
            schattenNorm 1 (g (z + ((m / 2 : ℕ) : ℝ) • Pi.single j 1) - g z) ^ 2) := by
  rw [← hF_long j]
  let hvec : Fin n → ℝ := ((m / 2 : ℕ) : ℝ) • Pi.single j 1
  let u₁ : (Fin n → ℝ) → ℝ := fun z ↦ schattenNorm 1 (F (z + hvec) - g (z + hvec))
  let u₂ : (Fin n → ℝ) → ℝ := fun z ↦ schattenNorm 1 (g (z + hvec) - g z)
  let u₃ : (Fin n → ℝ) → ℝ := fun z ↦ schattenNorm 1 (g z - F z)
  let u₀ : (Fin n → ℝ) → ℝ := fun z ↦ schattenNorm 1 (F (z + hvec) - F z)
  have hu₁_meas : Measurable u₁ :=
    measurable_schattenNorm_sub_continuous_of_finite_range
      (hF_meas.comp (measurable_id.add measurable_const))
      (hF_fin.subset (Set.range_comp_subset_range _ _))
      (hg_cont.comp (continuous_id.add continuous_const))
  have hu₂_meas : Measurable u₂ :=
    (continuous_schattenNorm_one.comp
      ((hg_cont.comp (continuous_id.add continuous_const)).sub hg_cont)).measurable
  have hu₃_meas : Measurable u₃ := by
    have heq : u₃ = fun z ↦ schattenNorm 1 (F z - g z) :=
      funext fun z ↦ schattenNorm_one_sub_comm _ _
    rw [heq]
    exact measurable_schattenNorm_sub_continuous_of_finite_range hF_meas hF_fin hg_cont
  have hu₀_meas : Measurable u₀ :=
    measurable_schattenNorm_sub_of_finite_range
      (hF_meas.comp (measurable_id.add measurable_const))
      (hF_fin.subset (Set.range_comp_subset_range _ _))
      hF_meas hF_fin
  have h_pt (z : Fin n → ℝ) : u₀ z ≤ (u₁ z + u₂ z) + u₃ z := by
    have heq : F (z + hvec) - F z =
        ((F (z + hvec) - g (z + hvec)) + (g (z + hvec) - g z)) + (g z - F z) := by abel
    have h1 : u₀ z ≤
        schattenNorm 1 ((F (z + hvec) - g (z + hvec)) + (g (z + hvec) - g z)) + u₃ z := by
      dsimp only [u₀, u₃]
      rw [heq]
      exact schattenNorm_add_le le_rfl _ _
    have h2 : schattenNorm 1 ((F (z + hvec) - g (z + hvec)) + (g (z + hvec) - g z)) ≤
        u₁ z + u₂ z :=
      schattenNorm_add_le le_rfl _ _
    exact h1.trans (add_le_add h2 le_rfl)
  have hu0_bdd : ∀ z, u₀ z ^ 2 ≤ M₀ ^ 2 := fun z ↦ sq_le_sq.mpr (by
    rw [abs_of_nonneg (schattenNorm_nonneg 1 _), abs_of_nonneg hM₀]; exact hF_bdd (z + hvec) z)
  have hu1_bdd : ∀ z, u₁ z ^ 2 ≤ C := fun z ↦ by
    simpa [u₁, schattenNorm_one_sub_comm] using hC_sub (z + hvec)
  have hu3_bdd : ∀ z, u₃ z ^ 2 ≤ C := hC_sub
  have hu2_bdd : ∀ z, u₂ z ^ 2 ≤ (2 * √C + M₀) ^ 2 := fun z ↦ by
    have heq : g (z + hvec) - g z =
        ((g (z + hvec) - F (z + hvec)) + (F z - g z)) + (F (z + hvec) - F z) := by abel
    have h1a : u₂ z ≤
        schattenNorm 1 ((g (z + hvec) - F (z + hvec)) + (F z - g z)) + u₀ z := by
      dsimp only [u₂, u₀]
      rw [heq]
      exact schattenNorm_add_le le_rfl _ _
    have h1b : schattenNorm 1 ((g (z + hvec) - F (z + hvec)) + (F z - g z)) ≤
        schattenNorm 1 (g (z + hvec) - F (z + hvec)) + schattenNorm 1 (F z - g z) :=
      schattenNorm_add_le le_rfl _ _
    have h1c : schattenNorm 1 (g (z + hvec) - F (z + hvec)) = u₁ z :=
      schattenNorm_one_sub_comm _ _
    have h1d : schattenNorm 1 (F z - g z) = u₃ z :=
      schattenNorm_one_sub_comm _ _
    have h1' : u₁ z ≤ √C := Real.le_sqrt_of_sq_le (hu1_bdd z)
    have h3' : u₃ z ≤ √C := Real.le_sqrt_of_sq_le (hu3_bdd z)
    have h2 : u₂ z ≤ 2 * √C + M₀ := by
      have htri : u₂ z ≤ (u₁ z + u₃ z) + u₀ z := by
        rw [h1c, h1d] at h1b
        exact h1a.trans (add_le_add h1b le_rfl)
      have hsum : (u₁ z + u₃ z) + u₀ z ≤ (√C + √C) + M₀ :=
        add_le_add (add_le_add h1' h3') (hF_bdd (z + hvec) z)
      calc u₂ z ≤ (u₁ z + u₃ z) + u₀ z := htri
        _ ≤ (√C + √C) + M₀ := hsum
        _ = 2 * √C + M₀ := by ring
    exact sq_le_sq.mpr (by
      rw [abs_of_nonneg (schattenNorm_nonneg 1 _),
        abs_of_nonneg (add_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg C)) hM₀)]
      exact h2)
  have hfin : IsFiniteMeasure (volume.restrict (torusCube n m)) :=
    ⟨by rw [Measure.restrict_apply_univ, volume_torusCube]; exact ENNReal.ofReal_lt_top⟩
  have hu1_eq : (m : ℝ)⁻¹ ^ n * ∫ z in torusCube n m, u₁ z ^ 2 =
      (m : ℝ)⁻¹ ^ n * ∫ z in torusCube n m, schattenNorm 1 (F z - g z) ^ 2 :=
    h_fg_shift j
  have hu3_eq : (m : ℝ)⁻¹ ^ n * ∫ z in torusCube n m, u₃ z ^ 2 =
      (m : ℝ)⁻¹ ^ n * ∫ z in torusCube n m, schattenNorm 1 (F z - g z) ^ 2 := by
    congr 1
    refine setIntegral_congr_fun (measurableSet_torusCube n m) fun z _ ↦ ?_
    rw [schattenNorm_one_sub_comm]
  have hu0_nn : ∀ z, 0 ≤ u₀ z := fun _ ↦ schattenNorm_nonneg 1 _
  have hu1_nn : ∀ z, 0 ≤ u₁ z := fun _ ↦ schattenNorm_nonneg 1 _
  have hu2_nn : ∀ z, 0 ≤ u₂ z := fun _ ↦ schattenNorm_nonneg 1 _
  have hu3_nn : ∀ z, 0 ≤ u₃ z := fun _ ↦ schattenNorm_nonneg 1 _
  change √((m : ℝ)⁻¹ ^ n * ∫ z in torusCube n m, u₀ z ^ 2) ≤
    2 * √((m : ℝ)⁻¹ ^ n * ∫ z in torusCube n m, schattenNorm 1 (F z - g z) ^ 2) +
      √((m : ℝ)⁻¹ ^ n * ∫ z in torusCube n m, u₂ z ^ 2)
  generalize u₀ = v₀ at hu₀_meas hu0_nn hu0_bdd h_pt ⊢
  generalize u₁ = v₁ at hu₁_meas hu1_nn hu1_bdd h_pt hu1_eq
  generalize u₂ = v₂ at hu₂_meas hu2_nn hu2_bdd h_pt ⊢
  generalize u₃ = v₃ at hu₃_meas hu3_nn hu3_bdd h_pt hu3_eq
  have h_sqrt_v0 := l2_measure_three_triangle (volume.restrict (torusCube n m))
    hu₀_meas hu₁_meas hu₂_meas hu₃_meas hu0_nn hu1_nn hu2_nn hu3_nn
    hu0_bdd hu1_bdd hu2_bdd hu3_bdd h_pt (w := (m : ℝ)⁻¹ ^ n) (by positivity)
  rw [hu1_eq, hu3_eq] at h_sqrt_v0
  linarith

/-- **Step I**: sharp scale inequality for discrete-torus mappings
`f : (Fin n → ZMod m) → Matrix d d ℂ` taking Hermitian values (`Even m`, `2 ≤ m`). -/
theorem hermitian_matrix_sharp_scale_sqrt_le {n m : ℕ} [NeZero m] (hm_even : Even m)
    {d : Type*} [Fintype d] [DecidableEq d]
    (f : (Fin n → ZMod m) → Matrix d d ℂ) (hf_sa : ∀ x, (f x).IsHermitian) :
    √(∑ j : Fin n, 𝔼 x : Fin n → ZMod m,
        schattenNorm 1 (f (x + Pi.single j ((m / 2 : ℕ) : ZMod m)) - f x) ^ 2) ≤
      (3 * √70 * (m : ℝ) + 6 * √(n : ℝ)) *
        √(𝔼 p : (Fin n → ZMod m) × (Fin n → ({-1, 0, 1} : Finset ℤ)),
          schattenNorm 1 (f (Metric.metricCotypeTernaryShift p.1 p.2) - f p.1) ^ 2) := by
  have hF_meas : Measurable (periodicFloorExt f) := measurable_periodicFloorExt f
  have hF_sa : ∀ y, (periodicFloorExt f y).IsHermitian := isHermitian_periodicFloorExt hf_sa
  have hF_fin : (Set.range (periodicFloorExt f)).Finite := finite_range_periodicFloorExt f
  obtain ⟨M₀, hM₀, hF_bdd⟩ := finite_range_uniform_bound hF_fin
  obtain ⟨C, _, hC_sub, _⟩ := smoothMixApprox_uniform_bounds hF_meas hF_sa hF_fin
  have hg_c1 : ContDiff ℝ 1 (smoothMixApprox (periodicFloorExt f)) :=
    contDiff_smoothMixApprox_one hF_meas hF_fin
  let R₀ : ℝ := 𝔼 p : (Fin n → ZMod m) × (Fin n → ({-1, 0, 1} : Finset ℤ)),
    schattenNorm 1 (f (Metric.metricCotypeTernaryShift p.1 p.2) - f p.1) ^ 2
  have hR₀_nonneg : 0 ≤ R₀ := Finset.expect_nonneg fun _ _ ↦ sq_nonneg _
  let w : ℝ := (m : ℝ)⁻¹ ^ n
  have hw_nonneg : 0 ≤ w := by positivity
  let E_fg : ℝ := w * ∫ z in torusCube n m,
    schattenNorm 1 (periodicFloorExt f z - smoothMixApprox (periodicFloorExt f) z) ^ 2
  have hE_fg_nonneg : 0 ≤ E_fg :=
    mul_nonneg hw_nonneg (setIntegral_nonneg (measurableSet_torusCube n m) fun _ _ ↦ sq_nonneg _)
  have hE_fg_le : E_fg ≤ 9 * R₀ := torus_smoothMixApprox_sub_sq_le f hf_sa
  have h_fg_shift (j : Fin n) :
      w * ∫ z in torusCube n m,
          schattenNorm 1
            (periodicFloorExt f (z + ((m / 2 : ℕ) : ℝ) • Pi.single j 1) -
              smoothMixApprox (periodicFloorExt f)
                (z + ((m / 2 : ℕ) : ℝ) • Pi.single j 1)) ^ 2 =
        E_fg := by
    dsimp only [E_fg, w]
    congr 1
    refine integral_torusCube_add_single_eq_of_periodic (m := m) (C := C)
      (φ := fun z ↦
        schattenNorm 1 (periodicFloorExt f z - smoothMixApprox (periodicFloorExt f) z) ^ 2)
      ?_ ?_ j (fun z ↦ ?_) _
    · exact (measurable_schattenNorm_sub_continuous_of_finite_range
        hF_meas hF_fin hg_c1.continuous).pow_const 2
    · intro z
      rw [Real.norm_of_nonneg (sq_nonneg _), schattenNorm_one_sub_comm]
      exact hC_sub z
    · rw [periodicFloorExt_periodic_single f j z,
        smoothMixApprox_periodic_single m j (periodicFloorExt_periodic_single f j) z]
  have h_coord_tri (j : Fin n) :
      √(𝔼 x : Fin n → ZMod m,
          schattenNorm 1 (f (x + Pi.single j ((m / 2 : ℕ) : ZMod m)) - f x) ^ 2) ≤
        2 * √E_fg +
          √(w * ∫ z in torusCube n m,
            schattenNorm 1
              (smoothMixApprox (periodicFloorExt f) (z + ((m / 2 : ℕ) : ℝ) • Pi.single j 1) -
                smoothMixApprox (periodicFloorExt f) z) ^ 2) :=
    coord_triangle_bound f (periodicFloorExt f) (smoothMixApprox (periodicFloorExt f))
      hF_meas hF_fin hg_c1.continuous (torus_long_shift_identity f) h_fg_shift hM₀ hF_bdd
      (fun z ↦ by simpa [schattenNorm_one_sub_comm] using hC_sub z) j
  let a : Fin n → ℝ := fun j ↦ √(𝔼 x : Fin n → ZMod m,
    schattenNorm 1 (f (x + Pi.single j ((m / 2 : ℕ) : ZMod m)) - f x) ^ 2)
  let b : Fin n → ℝ := fun _ ↦ 2 * √E_fg
  let c : Fin n → ℝ := fun j ↦ √(w * ∫ z in torusCube n m,
    schattenNorm 1
      (smoothMixApprox (periodicFloorExt f) (z + ((m / 2 : ℕ) : ℝ) • Pi.single j 1) -
        smoothMixApprox (periodicFloorExt f) z) ^ 2)
  have h_l2 := euclidean_l2_triangle a b c (fun _ ↦ Real.sqrt_nonneg _)
    (fun _ ↦ mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (fun _ ↦ Real.sqrt_nonneg _)
    h_coord_tri
  have ha_sq : ∑ j : Fin n, a j ^ 2 = ∑ j : Fin n, 𝔼 x : Fin n → ZMod m,
      schattenNorm 1 (f (x + Pi.single j ((m / 2 : ℕ) : ZMod m)) - f x) ^ 2 := by
    refine Finset.sum_congr rfl fun j _ ↦ Real.sq_sqrt (Finset.expect_nonneg fun _ _ ↦ sq_nonneg _)
  have hb_norm : √(∑ j : Fin n, b j ^ 2) = 2 * √(n : ℝ) * √E_fg := by
    simp only [b, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [Real.sqrt_mul (Nat.cast_nonneg n),
      Real.sqrt_sq (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))]
    ring
  have hc_le : √(∑ j : Fin n, c j ^ 2) ≤ 3 * √70 * (m : ℝ) * √R₀ := by
    have h_half : ((m / 2 : ℕ) : ℝ) = (m : ℝ) / 2 := by
      obtain ⟨k, rfl⟩ := hm_even
      have hk : (k + k) / 2 = k := by omega
      rw [hk]
      push_cast
      ring
    have hsum_c : ∑ j : Fin n, c j ^ 2 ≤ (3 * √70 * (m : ℝ)) ^ 2 * R₀ := by
      calc ∑ j : Fin n, c j ^ 2
          = ∑ j : Fin n, w * ∫ z in torusCube n m,
              schattenNorm 1
                (smoothMixApprox (periodicFloorExt f) (z + ((m / 2 : ℕ) : ℝ) • Pi.single j 1) -
                  smoothMixApprox (periodicFloorExt f) z) ^ 2 :=
            Finset.sum_congr rfl fun j _ ↦ Real.sq_sqrt (mul_nonneg hw_nonneg
              (setIntegral_nonneg (measurableSet_torusCube n m) fun _ _ ↦ sq_nonneg _))
        _ ≤ ∑ j : Fin n, ((m / 2 : ℕ) : ℝ) ^ 2 *
              (w * ∫ z in torusCube n m,
                schattenNorm 1
                  (fderiv ℝ (smoothMixApprox (periodicFloorExt f)) z (Pi.single j 1)) ^ 2) :=
            Finset.sum_le_sum fun j _ ↦ torus_smoothMixApprox_shift_sq_le f hf_sa j
        _ = ((m / 2 : ℕ) : ℝ) ^ 2 * ∑ j : Fin n,
              w * ∫ z in torusCube n m,
                schattenNorm 1
                  (fderiv ℝ (smoothMixApprox (periodicFloorExt f)) z (Pi.single j 1)) ^ 2 := by
            rw [← Finset.mul_sum]
        _ ≤ ((m / 2 : ℕ) : ℝ) ^ 2 * ((6 * √70) ^ 2 * R₀) :=
            mul_le_mul_of_nonneg_left (torus_smoothMixApprox_fderiv_sq_le f hf_sa) (sq_nonneg _)
        _ = (3 * √70 * (m : ℝ)) ^ 2 * R₀ := by rw [h_half]; ring
    calc √(∑ j : Fin n, c j ^ 2)
        ≤ √((3 * √70 * (m : ℝ)) ^ 2 * R₀) := Real.sqrt_le_sqrt hsum_c
      _ = √((3 * √70 * (m : ℝ)) ^ 2) * √R₀ := Real.sqrt_mul (sq_nonneg _) R₀
      _ = 3 * √70 * (m : ℝ) * √R₀ := by
          rw [Real.sqrt_sq (by positivity)]
  have hb_le : 2 * √(n : ℝ) * √E_fg ≤ 6 * √(n : ℝ) * √R₀ := by
    have hE_sqrt : √E_fg ≤ 3 * √R₀ := by
      calc √E_fg ≤ √(9 * R₀) := Real.sqrt_le_sqrt hE_fg_le
        _ = √9 * √R₀ := Real.sqrt_mul (by norm_num) R₀
        _ = 3 * √R₀ := by
            rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    calc 2 * √(n : ℝ) * √E_fg ≤ 2 * √(n : ℝ) * (3 * √R₀) :=
          mul_le_mul_of_nonneg_left hE_sqrt (by positivity)
      _ = 6 * √(n : ℝ) * √R₀ := by ring
  rw [← ha_sq]
  calc √(∑ j : Fin n, a j ^ 2)
      ≤ √(∑ j : Fin n, b j ^ 2) + √(∑ j : Fin n, c j ^ 2) := h_l2
    _ ≤ 6 * √(n : ℝ) * √R₀ + 3 * √70 * (m : ℝ) * √R₀ := by linarith [hb_norm]
    _ = (3 * √70 * (m : ℝ) + 6 * √(n : ℝ)) * √R₀ := by ring

/-- **Step II (`finite dimensional case`)**: sharp scale inequality for arbitrary complex matrix
mappings `f : (Fin n → ZMod m) → Matrix d d ℂ` (`Even m`, `2 ≤ m`), obtained by applying
Step I to the Hermitian dilation `matHermitianDilation ∘ f`. -/
theorem finite_dim_matrix_sharp_scale_sqrt_le {n m : ℕ} [NeZero m] (hm_even : Even m)
    {d : Type*} [Fintype d] [DecidableEq d]
    (f : (Fin n → ZMod m) → Matrix d d ℂ) :
    √(∑ j : Fin n, 𝔼 x : Fin n → ZMod m,
        schattenNorm 1 (f (x + Pi.single j ((m / 2 : ℕ) : ZMod m)) - f x) ^ 2) ≤
      (3 * √70 * (m : ℝ) + 6 * √(n : ℝ)) *
        √(𝔼 p : (Fin n → ZMod m) × (Fin n → ({-1, 0, 1} : Finset ℤ)),
          schattenNorm 1 (f (Metric.metricCotypeTernaryShift p.1 p.2) - f p.1) ^ 2) := by
  let ftilde : (Fin n → ZMod m) → Matrix (d ⊕ d) (d ⊕ d) ℂ :=
    fun x ↦ matHermitianDilation (f x)
  have h_step1 := hermitian_matrix_sharp_scale_sqrt_le hm_even ftilde
    fun x ↦ isHermitian_matHermitianDilation (f x)
  have h_lhs :
      ∑ j : Fin n, 𝔼 x : Fin n → ZMod m,
          schattenNorm 1 (ftilde (x + Pi.single j ((m / 2 : ℕ) : ZMod m)) - ftilde x) ^ 2 =
        ∑ j : Fin n, 𝔼 x : Fin n → ZMod m,
          schattenNorm 1 (f (x + Pi.single j ((m / 2 : ℕ) : ZMod m)) - f x) ^ 2 := by
    refine Finset.sum_congr rfl fun j _ ↦ Finset.expect_congr rfl fun x _ ↦ ?_
    dsimp only [ftilde]
    rw [← matHermitianDilation_sub, schattenNorm_one_matHermitianDilation]
  have h_rhs :
      𝔼 p : (Fin n → ZMod m) × (Fin n → ({-1, 0, 1} : Finset ℤ)),
          schattenNorm 1 (ftilde (Metric.metricCotypeTernaryShift p.1 p.2) - ftilde p.1) ^ 2 =
        𝔼 p : (Fin n → ZMod m) × (Fin n → ({-1, 0, 1} : Finset ℤ)),
          schattenNorm 1 (f (Metric.metricCotypeTernaryShift p.1 p.2) - f p.1) ^ 2 := by
    refine Finset.expect_congr rfl fun p _ ↦ ?_
    dsimp only [ftilde]
    rw [← matHermitianDilation_sub, schattenNorm_one_matHermitianDilation]
  simpa only [h_lhs, h_rhs] using h_step1

/-- Variant of `finite_dim_matrix_sharp_scale_sqrt_le` parameterized by arbitrary full `Finset`s
`sI` and `sK`, avoiding cross-environment `Fintype` instance comparison. -/
theorem finite_dim_matrix_sharp_scale_sqrt_le_of_forall_mem {n m : ℕ} [NeZero m] (hm_even : Even m)
    {d : Type*} [Fintype d] [DecidableEq d]
    (sI : Finset (Fin n → ZMod m))
    (sK : Finset ((Fin n → ZMod m) × (Fin n → ({-1, 0, 1} : Finset ℤ))))
    (hsI : ∀ x, x ∈ sI) (hsK : ∀ p, p ∈ sK)
    (f : (Fin n → ZMod m) → Matrix d d ℂ) :
    √(∑ j : Fin n, sI.expect fun x ↦
        schattenNorm 1 (f (x + Pi.single j ((m / 2 : ℕ) : ZMod m)) - f x) ^ 2) ≤
      (3 * √70 * (m : ℝ) + 6 * √(n : ℝ)) *
        √(sK.expect fun p ↦
          schattenNorm 1 (f (Metric.metricCotypeTernaryShift p.1 p.2) - f p.1) ^ 2) := by
  have eqI : sI = Finset.univ := Finset.ext fun x ↦ ⟨fun _ ↦ Finset.mem_univ x, fun _ ↦ hsI x⟩
  have eqK : sK = Finset.univ := Finset.ext fun p ↦ ⟨fun _ ↦ Finset.mem_univ p, fun _ ↦ hsK p⟩
  rw [eqI, eqK]
  exact finite_dim_matrix_sharp_scale_sqrt_le hm_even f

end FiniteDimMain

end Papers.arxiv_2610_21445
