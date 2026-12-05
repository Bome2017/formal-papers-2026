module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Haokun Sui, Feida Jiang, "Far field refraction problem with loss of energy in negative
refractive index material", arXiv:2603.11092 (v1), https://arxiv.org/abs/2603.11092v1.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2603_11092.NegativeRefraction.EllipsoidTrace

import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.Order.Filter.ENNReal

/-!
# Ellipsoid Refractor Measure, Weak Solutions, and Semicontinuity for `-1 < κ < 0`

Formalization of the Borel refractor measure `ellipsoidRefractorMeasure`, integrability and
nonnegativity of `f * ellipsoidFresnelTransmit`, scaling invariance of weak solutions (Section 4.3),
and weak-convergence Fatou/reverse-Fatou semicontinuity inequalities (Section 4.5) in Haokun Sui
and Feida Jiang, *Far field refraction problem with loss of energy in negative refractive index
material* (`arXiv:2603.11092v1`) for `-1 < κ < 0`.

## Main declarations

* **Ellipsoid refractor measure and weak solutions**: `ellipsoidRefractorMeasure`,
  `ellipsoidRefractorMeasure_apply`, `isFiniteMeasure_ellipsoidRefractorMeasure`,
  `ellipsoidFresnelTransmit_ae_mul_nonneg`, `integrableOn_mul_ellipsoidFresnelTransmit`,
  `ellipsoidRefractorMeasureVal_nonneg`, `ellipsoidRefractorMeasureVal_eq_zero_of_subset_singular`,
  `ellipsoidRefractorMeasure_eq_ofReal`, `ellipsoidRefractorMeasure_toReal_eq`,
  `ellipsoidRefractorTraceMeasure`, `ellipsoidRefractorTraceMeasure_apply`,
  `isFiniteMeasure_ellipsoidRefractorTraceMeasure`,
  `ellipsoidRefractorTraceMeasure_eq_ofReal_val`,
  `isEllipsoidWeakSolution_iff_measure`, `isEllipsoidWeakSolution_smul`.
* **Weak-convergence semicontinuity**: `limsup_ellipsoidRefractorMeasureVal_le_of_isCompact`,
  `ellipsoidRefractorMeasureVal_le_liminf_of_isOpen`.

## Source correspondence

`manuscript.tex` (`arXiv:2603.11092v1`):
`\label{def4.3}`–`\label{def4.4}` (`(4.6)`–`(4.7)`), `\label{rem4.3}`–`\label{rem4.4}`,
and the Fatou/reverse-Fatou measure semicontinuity bounds used in `\label{thm4.2}`–`\label{thm4.3}`.

## Source notes

None.
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace NNReal Topology

noncomputable section

namespace Papers.arxiv_2603_11092

/-! ### Section 4.3: Ellipsoid Refractor Measure and Scaling of Weak Solutions -/

/-- The Borel measure `G_Γ` on `UnitSphere n` associated with an ellipsoid refractor `ρ` and
emitting intensity `f`. -/
def ellipsoidRefractorMeasure {n : ℕ} (κ σ α β : ℝ) (S Sstar : Set (UnitSphere n))
    (ρ : UnitSphere n → ℝ) (f : UnitSphere n → ℝ) (hκ₁ : -1 < κ) (hκ₂ : κ < 0) (hS : IsCompact S)
    (hSstar : IsClosed Sstar) (hbd : sphereMeasure n (S \ interior S) = 0) (hadm : ∀ x ∈ S,
      ∀ m ∈ Sstar, κ ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), (m : EuclideanSpace ℝ (Fin n))⟫_ℝ)
    (hρ : IsEllipsoidRefractor κ S Sstar ρ) : Measure (UnitSphere n) :=
  Measure.ofMeasurable (fun F _ ↦ ∫⁻ x in ellipsoidTraceMap κ S Sstar ρ F,
      ENNReal.ofReal (f x * ellipsoidFresnelTransmit κ σ α β S Sstar ρ x) ∂(sphereMeasure n))
    (by simp) (fun {F} hF hdisj ↦ by
      rw [ellipsoidTraceMap_iUnion]
      exact lintegral_iUnion₀
        (fun i ↦ measurableSet_ellipsoidTraceMap_of_borel hκ₁ hκ₂ hS hSstar hbd hadm hρ (hF i))
        (fun i j hij ↦ measure_mono_null (ellipsoidTraceMap_inter_sdiff_subset_singularSet κ S
          Sstar ρ (hdisj hij)) (sphereMeasure_ellipsoidSingularSet_eq_zero hκ₁ hκ₂ hS hbd hadm hρ))
        _)

theorem ellipsoidRefractorMeasure_apply {n : ℕ} (κ σ α β : ℝ) (S Sstar : Set (UnitSphere n))
    (ρ : UnitSphere n → ℝ) (f : UnitSphere n → ℝ) (hκ₁ : -1 < κ) (hκ₂ : κ < 0) (hS : IsCompact S)
    (hSstar : IsClosed Sstar) (hbd : sphereMeasure n (S \ interior S) = 0) (hadm : ∀ x ∈ S,
      ∀ m ∈ Sstar, κ ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), (m : EuclideanSpace ℝ (Fin n))⟫_ℝ)
    (hρ : IsEllipsoidRefractor κ S Sstar ρ) {F : Set (UnitSphere n)} (hF : MeasurableSet F) :
    ellipsoidRefractorMeasure κ σ α β S Sstar ρ f hκ₁ hκ₂ hS hSstar hbd hadm hρ F =
      ∫⁻ x in ellipsoidTraceMap κ S Sstar ρ F,
        ENNReal.ofReal (f x * ellipsoidFresnelTransmit κ σ α β S Sstar ρ x) ∂(sphereMeasure n) :=
  Measure.ofMeasurable_apply F hF

/-- Finiteness of `ellipsoidRefractorMeasure` when `f` is integrable on `S`. -/
theorem isFiniteMeasure_ellipsoidRefractorMeasure {n : ℕ} {κ σ α β : ℝ}
    {S Sstar : Set (UnitSphere n)} {ρ : UnitSphere n → ℝ} {f : UnitSphere n → ℝ} (hκ₁ : -1 < κ)
    (hκ₂ : κ < 0) (hσ : 0 < σ) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β = 1) (hS : IsCompact S)
    (hSstar : IsClosed Sstar) (hbd : sphereMeasure n (S \ interior S) = 0) (hadm : ∀ x ∈ S,
      ∀ m ∈ Sstar, κ ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), (m : EuclideanSpace ℝ (Fin n))⟫_ℝ)
    (hρ : IsEllipsoidRefractor κ S Sstar ρ) (hf_int : IntegrableOn f S (sphereMeasure n)) :
    IsFiniteMeasure
      (ellipsoidRefractorMeasure κ σ α β S Sstar ρ f hκ₁ hκ₂ hS hSstar hbd hadm hρ) := by
  refine ⟨?_⟩
  rw [ellipsoidRefractorMeasure_apply _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ MeasurableSet.univ]
  have h1 : ∫⁻ x in ellipsoidTraceMap κ S Sstar ρ Set.univ,
      ENNReal.ofReal (f x * ellipsoidFresnelTransmit κ σ α β S Sstar ρ x) ∂(sphereMeasure n) ≤
      ∫⁻ x in S, ENNReal.ofReal (f x * ellipsoidFresnelTransmit κ σ α β S Sstar ρ x)
        ∂(sphereMeasure n) :=
    lintegral_mono' (Measure.restrict_mono (ellipsoidTraceMap_subset κ S Sstar ρ Set.univ) le_rfl)
      le_rfl
  have h2 : ∫⁻ x in S, ENNReal.ofReal (f x * ellipsoidFresnelTransmit κ σ α β S Sstar ρ x)
      ∂(sphereMeasure n) ≤ ∫⁻ x in S, ‖f x‖ₑ ∂(sphereMeasure n) := by
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem hS.isClosed.measurableSet] with x hx
    have ht_nn := ellipsoidFresnelTransmit_nonneg_of_mem hκ₁ hκ₂ hσ hα hβ hαβ hadm hρ hx
    have ht_le : ellipsoidFresnelTransmit κ σ α β S Sstar ρ x ≤ 1 :=
      ellipsoidFresnelTransmit_def .. ▸ fresnelTransmit_le_one hα hβ
    simpa [Real.eNorm_eq_ofReal_abs] using ENNReal.ofReal_le_ofReal
      ((mul_le_mul_of_nonneg_right (le_abs_self (f x)) ht_nn).trans
        ((mul_le_mul_of_nonneg_left ht_le (abs_nonneg (f x))).trans_eq (mul_one _)))
  exact (h1.trans h2).trans_lt hf_int.2

/-- Almost-everywhere nonnegativity of `x ↦ f x * ellipsoidFresnelTransmit ... x` on any trace set
`ellipsoidTraceMap κ S Sstar ρ F` when `0 ≤ f` on `S`. -/
theorem ellipsoidFresnelTransmit_ae_mul_nonneg {n : ℕ} {κ σ α β : ℝ} (hκ₁ : -1 < κ)
    (hκ₂ : κ < 0) (hσ : 0 < σ) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β = 1)
    {S Sstar : Set (UnitSphere n)} (hS : IsCompact S) (hadm : ∀ x ∈ S, ∀ m ∈ Sstar,
      κ ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), (m : EuclideanSpace ℝ (Fin n))⟫_ℝ)
    {ρ : UnitSphere n → ℝ} (hρ : IsEllipsoidRefractor κ S Sstar ρ) {f : UnitSphere n → ℝ}
    (hf_nonneg : ∀ x ∈ S, 0 ≤ f x) (F : Set (UnitSphere n)) :
    0 ≤ᵐ[(sphereMeasure n).restrict (ellipsoidTraceMap κ S Sstar ρ F)]
      fun x ↦ f x * ellipsoidFresnelTransmit κ σ α β S Sstar ρ x :=
  ae_restrict_of_ae_restrict_of_subset (ellipsoidTraceMap_subset κ S Sstar ρ F) (by
    filter_upwards [ae_restrict_mem hS.isClosed.measurableSet] with x hx
    exact mul_nonneg (hf_nonneg x hx)
      (ellipsoidFresnelTransmit_nonneg_of_mem hκ₁ hκ₂ hσ hα hβ hαβ hadm hρ hx))

/-- Integrability of `x ↦ f x * ellipsoidFresnelTransmit ... x` on `S` whenever `f` is integrable
on `S`. -/
theorem integrableOn_mul_ellipsoidFresnelTransmit {n : ℕ} {κ σ α β : ℝ}
    {S Sstar : Set (UnitSphere n)} {ρ : UnitSphere n → ℝ} {f : UnitSphere n → ℝ} (hκ₁ : -1 < κ)
    (hκ₂ : κ < 0) (hσ : 0 < σ) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β = 1) (hS : IsCompact S)
    (hSstar : IsClosed Sstar) (hbd : sphereMeasure n (S \ interior S) = 0) (hadm : ∀ x ∈ S,
      ∀ m ∈ Sstar, κ ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), (m : EuclideanSpace ℝ (Fin n))⟫_ℝ)
    (hρ : IsEllipsoidRefractor κ S Sstar ρ) (hf_int : IntegrableOn f S (sphereMeasure n)) :
    IntegrableOn (fun x ↦ f x * ellipsoidFresnelTransmit κ σ α β S Sstar ρ x)
      S (sphereMeasure n) := by
  refine Integrable.mono hf_int (hf_int.aestronglyMeasurable.mul
    (aestronglyMeasurable_ellipsoidFresnelTransmit hκ₁ hκ₂ hσ hS hSstar hbd hadm hρ)) ?_
  filter_upwards [ae_restrict_mem hS.isClosed.measurableSet] with x hx
  have ht_nn := ellipsoidFresnelTransmit_nonneg_of_mem hκ₁ hκ₂ hσ hα hβ hαβ hadm hρ hx
  have ht_le : ellipsoidFresnelTransmit κ σ α β S Sstar ρ x ≤ 1 :=
    ellipsoidFresnelTransmit_def .. ▸ fresnelTransmit_le_one hα hβ
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg ht_nn]
  exact mul_le_of_le_one_right (abs_nonneg (f x)) ht_le

/-- Nonnegativity of `ellipsoidRefractorMeasureVal` when `0 ≤ f` on `S`. -/
theorem ellipsoidRefractorMeasureVal_nonneg {n : ℕ} {κ σ α β : ℝ} (hκ₁ : -1 < κ)
    (hκ₂ : κ < 0) (hσ : 0 < σ) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β = 1)
    {S Sstar : Set (UnitSphere n)} (hS : IsClosed S) (hadm : ∀ x ∈ S, ∀ m ∈ Sstar,
      κ ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), (m : EuclideanSpace ℝ (Fin n))⟫_ℝ)
    {ρ : UnitSphere n → ℝ} (hρ : IsEllipsoidRefractor κ S Sstar ρ) {f : UnitSphere n → ℝ}
    (hf_nonneg : ∀ x ∈ S, 0 ≤ f x) (F : Set (UnitSphere n)) :
    0 ≤ ellipsoidRefractorMeasureVal κ σ α β S Sstar ρ f F := by
  rw [ellipsoidRefractorMeasureVal_def]
  exact integral_nonneg_of_ae (ellipsoidFresnelTransmit_ae_mul_nonneg hκ₁ hκ₂ hσ hα hβ hαβ
    hS.isCompact hadm hρ hf_nonneg F)

/-- Vanishing of `ellipsoidRefractorMeasureVal` on sets whose trace lies inside the singular set
`ellipsoidSingularSet κ S Sstar ρ`. -/
theorem ellipsoidRefractorMeasureVal_eq_zero_of_subset_singular {n : ℕ} {κ : ℝ}
    (σ α β : ℝ) (hκ₁ : -1 < κ) (hκ₂ : κ < 0) {S Sstar : Set (UnitSphere n)} (hS : IsClosed S)
    (hbd : sphereMeasure n (S \ interior S) = 0) (hadm : ∀ x ∈ S, ∀ m ∈ Sstar,
      κ ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), (m : EuclideanSpace ℝ (Fin n))⟫_ℝ)
    {ρ : UnitSphere n → ℝ} (hρ : IsEllipsoidRefractor κ S Sstar ρ) (f : UnitSphere n → ℝ)
    {F : Set (UnitSphere n)}
    (hF : ellipsoidTraceMap κ S Sstar ρ F ⊆ ellipsoidSingularSet κ S Sstar ρ) :
    ellipsoidRefractorMeasureVal κ σ α β S Sstar ρ f F = 0 := by
  rw [ellipsoidRefractorMeasureVal_def]
  have hnull : sphereMeasure n (ellipsoidTraceMap κ S Sstar ρ F) = 0 :=
    measure_mono_null hF
      (sphereMeasure_ellipsoidSingularSet_eq_zero hκ₁ hκ₂ hS.isCompact hbd hadm hρ)
  rw [Measure.restrict_eq_zero.mpr hnull, integral_zero_measure]

/-- Exact agreement between `ellipsoidRefractorMeasure` and `ENNReal.ofReal` of
`ellipsoidRefractorMeasureVal` on Borel sets. -/
theorem ellipsoidRefractorMeasure_eq_ofReal {n : ℕ} {κ σ α β : ℝ} {S Sstar : Set (UnitSphere n)}
    {ρ : UnitSphere n → ℝ} {f : UnitSphere n → ℝ} (hκ₁ : -1 < κ) (hκ₂ : κ < 0) (hσ : 0 < σ)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β = 1) (hS : IsCompact S) (hSstar : IsClosed Sstar)
    (hbd : sphereMeasure n (S \ interior S) = 0) (hadm : ∀ x ∈ S, ∀ m ∈ Sstar,
      κ ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), (m : EuclideanSpace ℝ (Fin n))⟫_ℝ)
    (hρ : IsEllipsoidRefractor κ S Sstar ρ) (hf_nonneg : ∀ x ∈ S, 0 ≤ f x)
    (hf_int : IntegrableOn f S (sphereMeasure n)) {F : Set (UnitSphere n)} (hF : MeasurableSet F) :
    ellipsoidRefractorMeasure κ σ α β S Sstar ρ f hκ₁ hκ₂ hS hSstar hbd hadm hρ F =
      ENNReal.ofReal (ellipsoidRefractorMeasureVal κ σ α β S Sstar ρ f F) :=
  (ellipsoidRefractorMeasure_apply _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hF).trans
    (ofReal_integral_eq_lintegral_ofReal
      ((integrableOn_mul_ellipsoidFresnelTransmit hκ₁ hκ₂ hσ hα hβ hαβ hS hSstar hbd hadm hρ
        hf_int).mono_set (ellipsoidTraceMap_subset κ S Sstar ρ F))
      (ellipsoidFresnelTransmit_ae_mul_nonneg hκ₁ hκ₂ hσ hα hβ hαβ hS hadm hρ hf_nonneg F)).symm

/-- Real-valued agreement `(ellipsoidRefractorMeasure ... F).toReal = ellipsoidRefractorMeasureVal
... F` on Borel sets. -/
theorem ellipsoidRefractorMeasure_toReal_eq {n : ℕ} {κ σ α β : ℝ} {S Sstar : Set (UnitSphere n)}
    {ρ : UnitSphere n → ℝ} {f : UnitSphere n → ℝ} (hκ₁ : -1 < κ) (hκ₂ : κ < 0) (hσ : 0 < σ)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β = 1) (hS : IsCompact S) (hSstar : IsClosed Sstar)
    (hbd : sphereMeasure n (S \ interior S) = 0) (hadm : ∀ x ∈ S, ∀ m ∈ Sstar,
      κ ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), (m : EuclideanSpace ℝ (Fin n))⟫_ℝ)
    (hρ : IsEllipsoidRefractor κ S Sstar ρ) (hf_nonneg : ∀ x ∈ S, 0 ≤ f x)
    (hf_int : IntegrableOn f S (sphereMeasure n)) {F : Set (UnitSphere n)} (hF : MeasurableSet F) :
    (ellipsoidRefractorMeasure κ σ α β S Sstar ρ f hκ₁ hκ₂ hS hSstar hbd hadm hρ F).toReal =
      ellipsoidRefractorMeasureVal κ σ α β S Sstar ρ f F := by
  rw [ellipsoidRefractorMeasure_eq_ofReal hκ₁ hκ₂ hσ hα hβ hαβ hS hSstar hbd hadm hρ hf_nonneg
    hf_int hF, ellipsoidRefractorMeasureVal_def]
  exact ENNReal.toReal_ofReal (integral_nonneg_of_ae
    (ellipsoidFresnelTransmit_ae_mul_nonneg hκ₁ hκ₂ hσ hα hβ hαβ hS hadm hρ hf_nonneg F))

/-- The refractor measure `G_Γ` defined directly on the trace σ-algebra
`ellipsoidTraceSubtypeSigmaAlgebra` on `Sstar`. -/
def ellipsoidRefractorTraceMeasure {n : ℕ} (κ σ α β : ℝ) (S Sstar : Set (UnitSphere n))
    (ρ : UnitSphere n → ℝ) (f : UnitSphere n → ℝ) (hκ₁ : -1 < κ) (hκ₂ : κ < 0)
    (hS : IsCompact S) (hbd : sphereMeasure n (S \ interior S) = 0)
    (hadm : ∀ x ∈ S, ∀ m ∈ Sstar,
      κ ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), (m : EuclideanSpace ℝ (Fin n))⟫_ℝ)
    (hρ : IsEllipsoidRefractor κ S Sstar ρ) :
    @Measure Sstar (ellipsoidTraceSubtypeSigmaAlgebra hκ₁ hκ₂ hS hbd hadm hρ) :=
  @Measure.ofMeasurable Sstar (ellipsoidTraceSubtypeSigmaAlgebra hκ₁ hκ₂ hS hbd hadm hρ)
    (fun F _ ↦ ∫⁻ x in ellipsoidTraceMap κ S Sstar ρ (Subtype.val '' F),
      ENNReal.ofReal (f x * ellipsoidFresnelTransmit κ σ α β S Sstar ρ x) ∂(sphereMeasure n))
    (by simp) (fun {F} hF hdisj ↦ by
      rw [Set.image_iUnion, ellipsoidTraceMap_iUnion]
      refine lintegral_iUnion₀ hF (fun i j hij ↦ ?_) _
      refine measure_mono_null (ellipsoidTraceMap_inter_sdiff_subset_singularSet κ S Sstar ρ ?_)
        (sphereMeasure_ellipsoidSingularSet_eq_zero hκ₁ hκ₂ hS hbd hadm hρ)
      exact Disjoint.image (hdisj hij) Subtype.val_injective.injOn
        (Set.subset_univ _) (Set.subset_univ _))

/-- Evaluation of `ellipsoidRefractorTraceMeasure` on a set `F : Set Sstar` measurable for
`ellipsoidTraceSubtypeSigmaAlgebra`. -/
theorem ellipsoidRefractorTraceMeasure_apply {n : ℕ} (κ σ α β : ℝ)
    (S Sstar : Set (UnitSphere n)) (ρ : UnitSphere n → ℝ) (f : UnitSphere n → ℝ)
    (hκ₁ : -1 < κ) (hκ₂ : κ < 0) (hS : IsCompact S)
    (hbd : sphereMeasure n (S \ interior S) = 0) (hadm : ∀ x ∈ S, ∀ m ∈ Sstar,
      κ ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), (m : EuclideanSpace ℝ (Fin n))⟫_ℝ)
    (hρ : IsEllipsoidRefractor κ S Sstar ρ) {F : Set Sstar}
    (hF : @MeasurableSet Sstar (ellipsoidTraceSubtypeSigmaAlgebra hκ₁ hκ₂ hS hbd hadm hρ) F) :
    ellipsoidRefractorTraceMeasure κ σ α β S Sstar ρ f hκ₁ hκ₂ hS hbd hadm hρ F =
      ∫⁻ x in ellipsoidTraceMap κ S Sstar ρ (Subtype.val '' F),
        ENNReal.ofReal (f x * ellipsoidFresnelTransmit κ σ α β S Sstar ρ x) ∂(sphereMeasure n) :=
  @Measure.ofMeasurable_apply Sstar (ellipsoidTraceSubtypeSigmaAlgebra hκ₁ hκ₂ hS hbd hadm hρ)
    _ _ _ F hF

/-- Finiteness of `ellipsoidRefractorTraceMeasure` on
`(Sstar, ellipsoidTraceSubtypeSigmaAlgebra)` when `f` is integrable on `S`. -/
theorem isFiniteMeasure_ellipsoidRefractorTraceMeasure {n : ℕ} {κ σ α β : ℝ}
    {S Sstar : Set (UnitSphere n)} {ρ : UnitSphere n → ℝ} {f : UnitSphere n → ℝ}
    (hκ₁ : -1 < κ) (hκ₂ : κ < 0) (hσ : 0 < σ) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β = 1)
    (hS : IsCompact S) (hSstar : IsClosed Sstar) (hbd : sphereMeasure n (S \ interior S) = 0)
    (hadm : ∀ x ∈ S, ∀ m ∈ Sstar,
      κ ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), (m : EuclideanSpace ℝ (Fin n))⟫_ℝ)
    (hρ : IsEllipsoidRefractor κ S Sstar ρ) (hf_int : IntegrableOn f S (sphereMeasure n)) :
    @IsFiniteMeasure Sstar (ellipsoidTraceSubtypeSigmaAlgebra hκ₁ hκ₂ hS hbd hadm hρ)
      (ellipsoidRefractorTraceMeasure κ σ α β S Sstar ρ f hκ₁ hκ₂ hS hbd hadm hρ) := by
  let : MeasurableSpace Sstar := ellipsoidTraceSubtypeSigmaAlgebra hκ₁ hκ₂ hS hbd hadm hρ
  refine ⟨?_⟩
  rw [ellipsoidRefractorTraceMeasure_apply κ σ α β S Sstar ρ f hκ₁ hκ₂ hS hbd hadm hρ
      MeasurableSet.univ,
    Set.image_univ, Subtype.range_coe_subtype, Set.ofPred_mem_eq]
  have htrace_sstar : ellipsoidTraceMap κ S Sstar ρ Sstar = S := by
    refine Subset.antisymm (ellipsoidTraceMap_subset κ S Sstar ρ Sstar) fun x hx ↦ ?_
    obtain ⟨m, hm, b, hb⟩ := hρ.2 x hx
    exact ⟨hx, m, hm, hm, b, hb⟩
  rw [htrace_sstar]
  exact lt_of_le_of_lt (lintegral_mono fun x ↦ (ENNReal.ofReal_le_ofReal (le_abs_self _)).trans_eq
    (Real.eNorm_eq_ofReal_abs _).symm) (integrableOn_mul_ellipsoidFresnelTransmit
      hκ₁ hκ₂ hσ hα hβ hαβ hS hSstar hbd hadm hρ hf_int).2

/-- Agreement of `ellipsoidRefractorTraceMeasure` with `ENNReal.ofReal` of
`ellipsoidRefractorMeasureVal` on sets measurable in `ellipsoidTraceSubtypeSigmaAlgebra`. -/
theorem ellipsoidRefractorTraceMeasure_eq_ofReal_val {n : ℕ} {κ σ α β : ℝ}
    {S Sstar : Set (UnitSphere n)} {ρ : UnitSphere n → ℝ} {f : UnitSphere n → ℝ}
    (hκ₁ : -1 < κ) (hκ₂ : κ < 0) (hσ : 0 < σ) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β = 1)
    (hS : IsCompact S) (hSstar : IsClosed Sstar) (hbd : sphereMeasure n (S \ interior S) = 0)
    (hadm : ∀ x ∈ S, ∀ m ∈ Sstar,
      κ ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), (m : EuclideanSpace ℝ (Fin n))⟫_ℝ)
    (hρ : IsEllipsoidRefractor κ S Sstar ρ) (hf_int : IntegrableOn f S (sphereMeasure n))
    (hf_nonneg : ∀ x ∈ S, 0 ≤ f x) {F : Set Sstar}
    (hF : @MeasurableSet Sstar (ellipsoidTraceSubtypeSigmaAlgebra hκ₁ hκ₂ hS hbd hadm hρ) F) :
    ellipsoidRefractorTraceMeasure κ σ α β S Sstar ρ f hκ₁ hκ₂ hS hbd hadm hρ F =
      ENNReal.ofReal (ellipsoidRefractorMeasureVal κ σ α β S Sstar ρ f (Subtype.val '' F)) := by
  rw [ellipsoidRefractorTraceMeasure_apply κ σ α β S Sstar ρ f hκ₁ hκ₂ hS hbd hadm hρ hF,
    ellipsoidRefractorMeasureVal_def]
  exact (ofReal_integral_eq_lintegral_ofReal
    ((integrableOn_mul_ellipsoidFresnelTransmit hκ₁ hκ₂ hσ hα hβ hαβ hS hSstar hbd hadm hρ
      hf_int).mono_set (ellipsoidTraceMap_subset κ S Sstar ρ (Subtype.val '' F)))
    (ellipsoidFresnelTransmit_ae_mul_nonneg hκ₁ hκ₂ hσ hα hβ hαβ hS hadm hρ hf_nonneg
      (Subtype.val '' F))).symm

/-- Characterization of `IsEllipsoidWeakSolution` in terms of `ellipsoidRefractorMeasure`. -/
theorem isEllipsoidWeakSolution_iff_measure {n : ℕ} {κ σ α β : ℝ}
    {S Sstar : Set (UnitSphere n)} {f : UnitSphere n → ℝ} {μ : Measure (UnitSphere n)}
    {ρ : UnitSphere n → ℝ} (hκ₁ : -1 < κ) (hκ₂ : κ < 0) (hσ : 0 < σ) (hα : 0 ≤ α)
    (hβ : 0 ≤ β) (hαβ : α + β = 1) (hS : IsCompact S) (hSstar : IsClosed Sstar)
    (hbd : sphereMeasure n (S \ interior S) = 0) (hadm : ∀ x ∈ S, ∀ m ∈ Sstar,
      κ ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), (m : EuclideanSpace ℝ (Fin n))⟫_ℝ)
    (hf_nonneg : ∀ x ∈ S, 0 ≤ f x) (hf_int : IntegrableOn f S (sphereMeasure n)) :
    IsEllipsoidWeakSolution κ σ α β S Sstar f μ ρ ↔
      ∃ hρ : IsEllipsoidRefractor κ S Sstar ρ, ∀ ω, MeasurableSet ω → ω ⊆ Sstar →
        μ ω ≤ ellipsoidRefractorMeasure κ σ α β S Sstar ρ f hκ₁ hκ₂ hS hSstar hbd hadm hρ ω := by
  refine ⟨fun ⟨hρ, hle⟩ ↦ ⟨hρ, fun ω hω hωS ↦ ?_⟩, fun ⟨hρ, hle⟩ ↦ ⟨hρ, fun ω hω hωS ↦ ?_⟩⟩
  · rw [ellipsoidRefractorMeasure_eq_ofReal hκ₁ hκ₂ hσ hα hβ hαβ hS hSstar hbd hadm hρ
      hf_nonneg hf_int hω]
    exact hle ω hω hωS
  · rw [← ellipsoidRefractorMeasure_eq_ofReal hκ₁ hκ₂ hσ hα hβ hαβ hS hSstar hbd hadm hρ
      hf_nonneg hf_int hω]
    exact hle ω hω hωS

/-- Scaling invariance of weak solutions: for any `c > 0`, `c • ρ` is a weak solution if and
only if `ρ` is. -/
theorem isEllipsoidWeakSolution_smul {n : ℕ} (κ σ α β : ℝ) (S Sstar : Set (UnitSphere n))
    (f : UnitSphere n → ℝ) (μ : Measure (UnitSphere n)) (ρ : UnitSphere n → ℝ) {c : ℝ}
    (hc : 0 < c) :
    IsEllipsoidWeakSolution κ σ α β S Sstar f μ (c • ρ) ↔
      IsEllipsoidWeakSolution κ σ α β S Sstar f μ ρ := by
  simp only [isEllipsoidWeakSolution_iff, isEllipsoidRefractor_smul hc,
    ellipsoidRefractorMeasureVal_smul κ σ α β S Sstar ρ f hc]

/-! ### Semicontinuity of Ellipsoid Refractor Measures Under Uniform Convergence -/

private lemma limsup_ofReal_indicator_eq {α : Type*} (F : ℕ → Set α) (y : α) :
    Filter.limsup (fun k ↦ ENNReal.ofReal ((F k).indicator (fun _ ↦ (1 : ℝ)) y)) atTop =
      (Filter.limsup F atTop).indicator (fun _ ↦ (1 : ℝ≥0∞)) y := by
  by_cases hfreq : ∃ᶠ k in atTop, y ∈ F k
  · rw [Set.indicator_of_mem (Filter.mem_limsup_iff_frequently_mem.mpr hfreq)]
    refine le_antisymm (limsup_le_of_le (h := Eventually.of_forall fun k ↦ by
        by_cases hy : y ∈ F k <;> simp [hy]))
      (le_limsup_of_frequently_le (hfreq.mono fun k hk ↦ by simp [hk]))
  · rw [Set.indicator_of_notMem (by rwa [Filter.mem_limsup_iff_frequently_mem])]
    rw [Filter.not_frequently] at hfreq
    have hev : (fun k ↦ ENNReal.ofReal ((F k).indicator (fun _ ↦ (1 : ℝ)) y)) =ᶠ[atTop]
        fun _ ↦ (0 : ℝ≥0∞) := hfreq.mono fun k hk ↦ by simp [hk]
    rw [limsup_congr hev, limsup_const]

private lemma liminf_ofReal_indicator_eq {α : Type*} (F : ℕ → Set α) (y : α) :
    Filter.liminf (fun k ↦ ENNReal.ofReal ((F k).indicator (fun _ ↦ (1 : ℝ)) y)) atTop =
      (Filter.liminf F atTop).indicator (fun _ ↦ (1 : ℝ≥0∞)) y := by
  by_cases hev : ∀ᶠ k in atTop, y ∈ F k
  · rw [Set.indicator_of_mem (Filter.mem_liminf_iff_eventually_mem.mpr hev)]
    have hfun : (fun k ↦ ENNReal.ofReal ((F k).indicator (fun _ ↦ (1 : ℝ)) y)) =ᶠ[atTop]
        fun _ ↦ (1 : ℝ≥0∞) := hev.mono fun k hk ↦ by simp [hk]
    rw [liminf_congr hfun, liminf_const]
  · rw [Set.indicator_of_notMem (by rwa [Filter.mem_liminf_iff_eventually_mem])]
    rw [Filter.not_eventually] at hev
    exact le_antisymm (liminf_le_of_frequently_le (hev.mono fun k hk ↦ by simp [hk])) zero_le

private lemma limsup_lintegral_le_of_aemeasurable {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {F : ℕ → α → ℝ≥0∞} (g : α → ℝ≥0∞) (hF : ∀ k, AEMeasurable (F k) μ)
    (hbound : ∀ k, F k ≤ᵐ[μ] g) (hfin : ∫⁻ a, g a ∂μ ≠ ⊤) :
    Filter.limsup (fun k ↦ ∫⁻ a, F k a ∂μ) atTop ≤
      ∫⁻ a, Filter.limsup (fun k ↦ F k a) atTop ∂μ := by
  simp_rw [fun k ↦ lintegral_congr_ae (hF k).ae_eq_mk]
  have hbound' : ∀ k, (hF k).mk (F k) ≤ᵐ[μ] g := fun k ↦ by
    filter_upwards [(hF k).ae_eq_mk, hbound k] with a ha hg using ha ▸ hg
  refine (limsup_lintegral_le g (fun k ↦ (hF k).measurable_mk) hbound' hfin).trans_eq ?_
  refine lintegral_congr_ae ?_
  filter_upwards [ae_all_iff.mpr fun k ↦ (hF k).ae_eq_mk.symm] with a ha
  simp_rw [ha]

private lemma ofReal_ellipsoidRefractorMeasureVal_eq {n : ℕ} {κ σ α β : ℝ} (hκ₁ : -1 < κ)
    (hκ₂ : κ < 0) (hσ : 0 < σ) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β = 1)
    {S Sstar : Set (UnitSphere n)} (hS : IsClosed S) (hSstar : IsClosed Sstar)
    (hbd : sphereMeasure n (S \ interior S) = 0) (hadm : ∀ x ∈ S, ∀ m' ∈ Sstar,
      κ ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), (m' : EuclideanSpace ℝ (Fin n))⟫_ℝ)
    {ρ : UnitSphere n → ℝ} (hρ : IsEllipsoidRefractor κ S Sstar ρ) {f : UnitSphere n → ℝ}
    (hf_nonneg : ∀ x ∈ S, 0 ≤ f x) (hf_int : IntegrableOn f S (sphereMeasure n))
    {F : Set (UnitSphere n)} (hF : MeasurableSet F) :
    ENNReal.ofReal (ellipsoidRefractorMeasureVal κ σ α β S Sstar ρ f F) =
      ∫⁻ x in S, ENNReal.ofReal (f x) *
        ENNReal.ofReal ((ellipsoidTraceMap κ S Sstar ρ F).indicator (fun _ ↦ (1 : ℝ)) x *
          ellipsoidFresnelTransmit κ σ α β S Sstar ρ x) ∂(sphereMeasure n) := by
  rw [← ellipsoidRefractorMeasure_eq_ofReal hκ₁ hκ₂ hσ hα hβ hαβ hS.isCompact hSstar hbd hadm hρ
      hf_nonneg hf_int hF, ellipsoidRefractorMeasure_apply _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hF]
  have hT_meas : NullMeasurableSet (ellipsoidTraceMap κ S Sstar ρ F)
      ((sphereMeasure n).restrict S) :=
    (measurableSet_ellipsoidTraceMap_of_borel hκ₁ hκ₂ hS.isCompact hSstar hbd hadm hρ hF).mono_ac
      Measure.restrict_le_self.absolutelyContinuous
  have h1 : ∫⁻ x in ellipsoidTraceMap κ S Sstar ρ F,
      ENNReal.ofReal (f x * ellipsoidFresnelTransmit κ σ α β S Sstar ρ x) ∂(sphereMeasure n) =
      ∫⁻ x in S, (ellipsoidTraceMap κ S Sstar ρ F).indicator (fun x ↦
        ENNReal.ofReal (f x * ellipsoidFresnelTransmit κ σ α β S Sstar ρ x)) x
        ∂(sphereMeasure n) := by
    rw [lintegral_indicator₀ hT_meas,
      Measure.restrict_restrict_of_subset (ellipsoidTraceMap_subset κ S Sstar ρ F)]
  rw [h1]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_mem hS.measurableSet] with x hxS
  by_cases hxT : x ∈ ellipsoidTraceMap κ S Sstar ρ F
  · rw [Set.indicator_of_mem hxT, Set.indicator_of_mem hxT, one_mul,
      ENNReal.ofReal_mul (hf_nonneg x hxS)]
  · rw [Set.indicator_of_notMem hxT, Set.indicator_of_notMem hxT, zero_mul, ENNReal.ofReal_zero,
      mul_zero]

private lemma aemeasurable_ofReal_indicator_transmit {n : ℕ} {κ σ α β : ℝ} (hκ₁ : -1 < κ)
    (hκ₂ : κ < 0) (hσ : 0 < σ) {S Sstar : Set (UnitSphere n)} (hS : IsClosed S)
    (hSstar : IsClosed Sstar) (hbd : sphereMeasure n (S \ interior S) = 0) (hadm : ∀ x ∈ S,
      ∀ m' ∈ Sstar, κ ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), (m' : EuclideanSpace ℝ (Fin n))⟫_ℝ)
    {ρ : UnitSphere n → ℝ} (hρ : IsEllipsoidRefractor κ S Sstar ρ) {f : UnitSphere n → ℝ}
    (hf_int : IntegrableOn f S (sphereMeasure n)) {F : Set (UnitSphere n)} (hF : MeasurableSet F) :
    AEMeasurable (fun x ↦ ENNReal.ofReal (f x) *
        ENNReal.ofReal ((ellipsoidTraceMap κ S Sstar ρ F).indicator (fun _ ↦ (1 : ℝ)) x *
          ellipsoidFresnelTransmit κ σ α β S Sstar ρ x)) ((sphereMeasure n).restrict S) :=
  (hf_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal).mul
    ((aemeasurable_const.indicator₀ ((measurableSet_ellipsoidTraceMap_of_borel hκ₁ hκ₂ hS.isCompact
      hSstar hbd hadm hρ hF).mono_ac Measure.restrict_le_self.absolutelyContinuous)).mul
      (aestronglyMeasurable_ellipsoidFresnelTransmit hκ₁ hκ₂ hσ hS.isCompact hSstar hbd hadm
        hρ).aemeasurable).ennreal_ofReal

private lemma ae_mem_sdiff_singular {n : ℕ} {κ : ℝ} (hκ₁ : -1 < κ) (hκ₂ : κ < 0)
    {S Sstar : Set (UnitSphere n)} (hS : IsClosed S) (hbd : sphereMeasure n (S \ interior S) = 0)
    (hadm : ∀ x ∈ S, ∀ m' ∈ Sstar,
      κ ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), (m' : EuclideanSpace ℝ (Fin n))⟫_ℝ)
    {ρ : UnitSphere n → ℝ} (hρ : IsEllipsoidRefractor κ S Sstar ρ) :
    ∀ᵐ x ∂((sphereMeasure n).restrict S), x ∈ S \ ellipsoidSingularSet κ S Sstar ρ := by
  have h1 := ae_restrict_mem hS.measurableSet (μ := sphereMeasure n)
  have h2 : ∀ᵐ x ∂((sphereMeasure n).restrict S), x ∉ ellipsoidSingularSet κ S Sstar ρ :=
    ae_restrict_of_ae (compl_mem_ae_iff.mpr (by
      simpa using sphereMeasure_ellipsoidSingularSet_eq_zero hκ₁ hκ₂ hS.isCompact hbd hadm hρ))
  filter_upwards [h1, h2] with x hxS hxE using ⟨hxS, hxE⟩

/-- Upper semicontinuity of `ellipsoidRefractorMeasureVal` on compact subsets `K ⊆ Sstar` under
uniform convergence of uniformly positively lower-bounded ellipsoid refractors. -/
theorem limsup_ellipsoidRefractorMeasureVal_le_of_isCompact {n : ℕ} {κ σ α β : ℝ} (hκ₁ : -1 < κ)
    (hκ₂ : κ < 0) (hσ : 0 < σ) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β = 1)
    {S Sstar K : Set (UnitSphere n)} (hS : IsClosed S) (hSstar : IsClosed Sstar)
    (hbd : sphereMeasure n (S \ interior S) = 0) (hadm : ∀ x ∈ S, ∀ m' ∈ Sstar,
      κ ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), (m' : EuclideanSpace ℝ (Fin n))⟫_ℝ)
    (hK : IsCompact K) (hK_sub : K ⊆ Sstar) {ρ_seq : ℕ → UnitSphere n → ℝ}
    {ρ : UnitSphere n → ℝ} {a₁ : ℝ} (ha₁ : 0 < a₁) (hbound : ∀ k, ∀ x ∈ S, a₁ ≤ ρ_seq k x)
    (hrefr : ∀ k, IsEllipsoidRefractor κ S Sstar (ρ_seq k))
    (htend : TendstoUniformlyOn ρ_seq ρ atTop S) {f : UnitSphere n → ℝ}
    (hf_nonneg : ∀ x ∈ S, 0 ≤ f x) (hf_int : IntegrableOn f S (sphereMeasure n)) :
    Filter.limsup (fun k ↦ ENNReal.ofReal
        (ellipsoidRefractorMeasureVal κ σ α β S Sstar (ρ_seq k) f K)) atTop ≤
      ENNReal.ofReal (ellipsoidRefractorMeasureVal κ σ α β S Sstar ρ f K) := by
  have hρ := isEllipsoidRefractor_of_tendstoUniformlyOn hκ₁ hκ₂ hSstar ha₁ hbound hrefr htend
  have hK_meas : MeasurableSet K := hK.isClosed.measurableSet
  simp_rw [ofReal_ellipsoidRefractorMeasureVal_eq hκ₁ hκ₂ hσ hα hβ hαβ hS hSstar hbd hadm
    (hrefr _) hf_nonneg hf_int hK_meas]
  rw [ofReal_ellipsoidRefractorMeasureVal_eq hκ₁ hκ₂ hσ hα hβ hαβ hS hSstar hbd hadm hρ hf_nonneg
    hf_int hK_meas]
  have hbound_F : ∀ k, (fun x ↦ ENNReal.ofReal (f x) *
      ENNReal.ofReal ((ellipsoidTraceMap κ S Sstar (ρ_seq k) K).indicator (fun _ ↦ (1 : ℝ)) x *
        ellipsoidFresnelTransmit κ σ α β S Sstar (ρ_seq k) x)) ≤ᵐ[(sphereMeasure n).restrict S]
      fun x ↦ ENNReal.ofReal (f x) := fun k ↦ by
    filter_upwards [ae_restrict_mem hS.measurableSet] with x _
    have hprod_le : (ellipsoidTraceMap κ S Sstar (ρ_seq k) K).indicator (fun _ ↦ (1 : ℝ)) x *
        ellipsoidFresnelTransmit κ σ α β S Sstar (ρ_seq k) x ≤ 1 := by
      by_cases hxT : x ∈ ellipsoidTraceMap κ S Sstar (ρ_seq k) K
      · simpa [hxT] using (ellipsoidFresnelTransmit_def .. ▸ fresnelTransmit_le_one hα hβ :
          ellipsoidFresnelTransmit κ σ α β S Sstar (ρ_seq k) x ≤ 1)
      · simp [hxT]
    exact mul_le_of_le_one_right' (ENNReal.ofReal_le_one.mpr hprod_le)
  have hfin : ∫⁻ x in S, ENNReal.ofReal (f x) ∂(sphereMeasure n) ≠ ⊤ :=
    ne_top_of_le_ne_top hf_int.2.ne (lintegral_mono fun x ↦ by
      simpa [Real.eNorm_eq_ofReal_abs] using ENNReal.ofReal_le_ofReal (le_abs_self (f x)))
  refine (limsup_lintegral_le_of_aemeasurable (fun x ↦ ENNReal.ofReal (f x))
    (fun k ↦ aemeasurable_ofReal_indicator_transmit hκ₁ hκ₂ hσ hS hSstar hbd hadm (hrefr k)
      hf_int hK_meas) hbound_F hfin).trans (lintegral_mono_ae ?_)
  filter_upwards [ae_mem_sdiff_singular hκ₁ hκ₂ hS hbd hadm hρ] with x hx
  rw [ENNReal.limsup_const_mul_of_ne_top ENNReal.ofReal_ne_top,
    limsup_ofReal_indicator_mul_ellipsoidFresnelTransmit hκ₁ hκ₂ hσ hSstar hadm hrefr hρ
      (fun y hy ↦ htend.tendsto_at hy) K hx, limsup_ofReal_indicator_eq]
  have hsub := limsup_ellipsoidTraceMap_subset hκ₁ hκ₂ hK hK_sub ha₁ hbound htend
  by_cases hxK : x ∈ ellipsoidTraceMap κ S Sstar ρ K
  · rw [Set.indicator_of_mem hxK, one_mul]
    have hle1 : (Filter.limsup (fun k ↦ ellipsoidTraceMap κ S Sstar (ρ_seq k) K) atTop).indicator
        (fun _ ↦ (1 : ℝ≥0∞)) x ≤ 1 := by
      by_cases hmem : x ∈ Filter.limsup (fun k ↦ ellipsoidTraceMap κ S Sstar (ρ_seq k) K) atTop <;>
        simp [hmem]
    exact mul_le_mul_right (mul_le_of_le_one_right' hle1) _
  · rw [Set.indicator_of_notMem hxK, Set.indicator_of_notMem (fun h ↦ hxK (hsub h)), zero_mul,
      ENNReal.ofReal_zero, mul_zero, mul_zero]

/-- Lower semicontinuity of `ellipsoidRefractorMeasureVal` on open subsets `G` under uniform
convergence of uniformly positively lower-bounded ellipsoid refractors. -/
theorem ellipsoidRefractorMeasureVal_le_liminf_of_isOpen {n : ℕ} {κ σ α β : ℝ} (hκ₁ : -1 < κ)
    (hκ₂ : κ < 0) (hσ : 0 < σ) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β = 1)
    {S Sstar G : Set (UnitSphere n)} (hS : IsClosed S) (hSstar : IsClosed Sstar)
    (hbd : sphereMeasure n (S \ interior S) = 0) (hadm : ∀ x ∈ S, ∀ m' ∈ Sstar,
      κ ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), (m' : EuclideanSpace ℝ (Fin n))⟫_ℝ)
    (hG : IsOpen G) {ρ_seq : ℕ → UnitSphere n → ℝ} {ρ : UnitSphere n → ℝ} {a₁ : ℝ}
    (ha₁ : 0 < a₁) (hbound : ∀ k, ∀ x ∈ S, a₁ ≤ ρ_seq k x)
    (hrefr : ∀ k, IsEllipsoidRefractor κ S Sstar (ρ_seq k))
    (htend : TendstoUniformlyOn ρ_seq ρ atTop S) {f : UnitSphere n → ℝ}
    (hf_nonneg : ∀ x ∈ S, 0 ≤ f x) (hf_int : IntegrableOn f S (sphereMeasure n)) :
    ENNReal.ofReal (ellipsoidRefractorMeasureVal κ σ α β S Sstar ρ f G) ≤
      Filter.liminf (fun k ↦ ENNReal.ofReal
        (ellipsoidRefractorMeasureVal κ σ α β S Sstar (ρ_seq k) f G)) atTop := by
  have hρ := isEllipsoidRefractor_of_tendstoUniformlyOn hκ₁ hκ₂ hSstar ha₁ hbound hrefr htend
  have hG_meas : MeasurableSet G := hG.measurableSet
  simp_rw [ofReal_ellipsoidRefractorMeasureVal_eq hκ₁ hκ₂ hσ hα hβ hαβ hS hSstar hbd hadm
    (hrefr _) hf_nonneg hf_int hG_meas]
  rw [ofReal_ellipsoidRefractorMeasureVal_eq hκ₁ hκ₂ hσ hα hβ hαβ hS hSstar hbd hadm hρ hf_nonneg
    hf_int hG_meas]
  refine le_trans (lintegral_mono_ae ?_) (lintegral_liminf_le' fun k ↦
    aemeasurable_ofReal_indicator_transmit hκ₁ hκ₂ hσ hS hSstar hbd hadm (hrefr k) hf_int hG_meas)
  filter_upwards [ae_mem_sdiff_singular hκ₁ hκ₂ hS hbd hadm hρ] with x hx
  rw [ENNReal.liminf_const_mul_of_ne_top ENNReal.ofReal_ne_top,
    liminf_ofReal_indicator_mul_ellipsoidFresnelTransmit hκ₁ hκ₂ hσ hSstar hadm hrefr hρ
      (fun y hy ↦ htend.tendsto_at hy) G hx, liminf_ofReal_indicator_eq]
  have hsub := ellipsoidTraceMap_subset_liminf_union_singular hκ₁ hκ₂ hSstar
    (hG.preimage continuous_subtype_val) ha₁ hbound hrefr htend
  by_cases hxG : x ∈ ellipsoidTraceMap κ S Sstar ρ G
  · rw [Set.indicator_of_mem hxG, Set.indicator_of_mem ((hsub hxG).resolve_right hx.2), one_mul,
      mul_one]
  · rw [Set.indicator_of_notMem hxG, zero_mul, ENNReal.ofReal_zero, mul_zero]; exact zero_le

end Papers.arxiv_2603_11092
