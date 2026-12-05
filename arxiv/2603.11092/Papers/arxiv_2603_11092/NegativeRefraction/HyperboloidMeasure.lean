module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Haokun Sui, Feida Jiang, "Far field refraction problem with loss of energy in negative
refractive index material", arXiv:2603.11092 (v1), https://arxiv.org/abs/2603.11092v1.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2603_11092.NegativeRefraction.HyperboloidTrace

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.Order.Filter.ENNReal

/-!
# Hyperboloid Refractor Measures, Weak Solutions, and Semicontinuity for `κ < -1`

Formalizes the real-valued and Borel hyperboloid refractor measures, their finiteness and
integrability properties, the weak solution predicate with positive scaling invariance, and
Fatou/reverse-Fatou semicontinuity inequalities along pointwise convergent sequences of
hyperboloid refractors for `κ < -1`.

## Main declarations

* **Real-valued refractor integral**:
  `Papers.arxiv_2603_11092.hyperboloidRefractorMeasureVal`,
  `Papers.arxiv_2603_11092.hyperboloidRefractorMeasureVal_def`,
  `Papers.arxiv_2603_11092.hyperboloidRefractorMeasureVal_smul`,
  `Papers.arxiv_2603_11092.integrableOn_mul_hyperboloidFresnelTransmit`,
  `Papers.arxiv_2603_11092.ae_nonneg_mul_hyperboloidFresnelTransmit`,
  `Papers.arxiv_2603_11092.hyperboloidRefractorMeasureVal_nonneg`,
  `Papers.arxiv_2603_11092.hyperboloidRefractorMeasureVal_mono`.
* **Borel refractor measure**:
  `Papers.arxiv_2603_11092.hyperboloidRefractorMeasure`,
  `Papers.arxiv_2603_11092.hyperboloidRefractorMeasure_apply`,
  `Papers.arxiv_2603_11092.hyperboloidRefractorMeasure_compl_sstar`,
  `Papers.arxiv_2603_11092.isFiniteMeasure_hyperboloidRefractorMeasure`,
  `Papers.arxiv_2603_11092.hyperboloidRefractorMeasure_eq_ofReal_val`,
  `Papers.arxiv_2603_11092.hyperboloidRefractorMeasure_toReal_eq_val`,
  `Papers.arxiv_2603_11092.hyperboloidRefractorMeasure_eq_lintegral_indicator`,
  `Papers.arxiv_2603_11092.hyperboloidRefractorTraceMeasure`,
  `Papers.arxiv_2603_11092.hyperboloidRefractorTraceMeasure_apply`,
  `Papers.arxiv_2603_11092.isFiniteMeasure_hyperboloidRefractorTraceMeasure`,
  `Papers.arxiv_2603_11092.hyperboloidRefractorTraceMeasure_eq_ofReal_val`.
* **Weak solutions & semicontinuity**:
  `Papers.arxiv_2603_11092.IsHyperboloidWeakSolution`,
  `Papers.arxiv_2603_11092.isHyperboloidWeakSolution_iff`,
  `Papers.arxiv_2603_11092.isHyperboloidWeakSolution_iff_real`,
  `Papers.arxiv_2603_11092.isHyperboloidWeakSolution_smul`,
  `Papers.arxiv_2603_11092.limsup_hyperboloidRefractorMeasure_le`,
  `Papers.arxiv_2603_11092.le_liminf_hyperboloidRefractorMeasure`.

## Source correspondence

Formalizes `manuscript.tex` (`arXiv:2603.11092v1`), Sections
3.3–3.4: `\label{def3.3}`,
and equation `\label{3.10}`.

## Source notes

None.
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace NNReal Topology

noncomputable section

namespace Papers.arxiv_2603_11092

/-! ### Real-Valued and Borel Hyperboloid Refractor Measures -/

/-- Real-valued refractor measure integral `∫ x in T_Γ(F), f x * t_Γ(x) ∂(sphereMeasure n)`. -/
def hyperboloidRefractorMeasureVal {n : ℕ} (κ σ α β : ℝ)
    (S Sstar : Set (UnitSphere n)) (ρ : UnitSphere n → ℝ) (f : UnitSphere n → ℝ)
    (F : Set (UnitSphere n)) : ℝ :=
  ∫ x in hyperboloidTraceMap κ S Sstar ρ F,
    f x * hyperboloidFresnelTransmit κ σ α β S Sstar ρ x ∂(sphereMeasure n)

/-- Definitional unfolding of `hyperboloidRefractorMeasureVal`. -/
theorem hyperboloidRefractorMeasureVal_def {n : ℕ} (κ σ α β : ℝ) (S Sstar : Set (UnitSphere n))
    (ρ : UnitSphere n → ℝ) (f : UnitSphere n → ℝ) (F : Set (UnitSphere n)) :
    hyperboloidRefractorMeasureVal κ σ α β S Sstar ρ f F = ∫ x in hyperboloidTraceMap κ S Sstar ρ F,
      f x * hyperboloidFresnelTransmit κ σ α β S Sstar ρ x ∂(sphereMeasure n) := rfl

/-- Positive scaling invariance of `hyperboloidRefractorMeasureVal`. -/
theorem hyperboloidRefractorMeasureVal_smul {n : ℕ} (κ σ α β : ℝ) (S Sstar : Set (UnitSphere n))
    (ρ : UnitSphere n → ℝ) (f : UnitSphere n → ℝ) {c : ℝ} (hc : 0 < c) (F : Set (UnitSphere n)) :
    hyperboloidRefractorMeasureVal κ σ α β S Sstar (fun x ↦ c * ρ x) f F =
      hyperboloidRefractorMeasureVal κ σ α β S Sstar ρ f F := by
  simp only [hyperboloidRefractorMeasureVal_def, hyperboloidTraceMap_smul κ S Sstar ρ hc F,
    hyperboloidFresnelTransmit_smul κ σ α β S Sstar ρ hc]

/-- Integrability on `S` of `f * hyperboloidFresnelTransmit` whenever `f` is integrable on `S`. -/
theorem integrableOn_mul_hyperboloidFresnelTransmit {n : ℕ} {κ σ ε α β : ℝ}
    (hκ : κ < -1) (hσ : 0 < σ) (hε : 0 < ε) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β = 1)
    {S Sstar : Set (UnitSphere n)} (hS : IsCompact S) (hSstar : IsClosed Sstar)
    (hS_null : sphereMeasure n (S \ interior S) = 0) (hsep : ∀ x ∈ S, ∀ m ∈ Sstar,
      1 / κ + ε ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), (m : EuclideanSpace ℝ (Fin n))⟫_ℝ)
    {ρ : UnitSphere n → ℝ} (hρ : IsHyperboloidRefractor κ S Sstar ρ)
    {f : UnitSphere n → ℝ} (hf_int : IntegrableOn f S (sphereMeasure n)) :
    IntegrableOn (fun x ↦ f x * hyperboloidFresnelTransmit κ σ α β S Sstar ρ x)
      S (sphereMeasure n) := by
  refine Integrable.mono hf_int (hf_int.1.mul (aestronglyMeasurable_hyperboloidFresnelTransmit
    (α := α) (β := β) hκ hσ hε hS hSstar hS_null hsep hρ)) ?_
  filter_upwards [ae_restrict_mem hS.isClosed.measurableSet] with x hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg
    (hyperboloidFresnelTransmit_nonneg (σ := σ) (α := α) (β := β) hκ hσ hε hα hβ hαβ hsep hρ hx)]
  exact mul_le_of_le_one_right (abs_nonneg _)
    (hyperboloidFresnelTransmit_mem_Icc (σ := σ) (α := α) (β := β)
      hκ hσ hε hα hβ hαβ hsep hρ hx).2

/-- Almost-everywhere nonnegativity of `f * hyperboloidFresnelTransmit` on any trace preimage
when `f` is nonnegative on `S`. -/
theorem ae_nonneg_mul_hyperboloidFresnelTransmit {n : ℕ} {κ σ ε α β : ℝ}
    (hκ : κ < -1) (hσ : 0 < σ) (hε : 0 < ε) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β = 1)
    {S Sstar : Set (UnitSphere n)} (hS : IsCompact S) (hsep : ∀ x ∈ S, ∀ m ∈ Sstar,
      1 / κ + ε ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), (m : EuclideanSpace ℝ (Fin n))⟫_ℝ)
    {ρ : UnitSphere n → ℝ} (hρ : IsHyperboloidRefractor κ S Sstar ρ)
    {f : UnitSphere n → ℝ} (hf_nn : ∀ x ∈ S, 0 ≤ f x) (F : Set (UnitSphere n)) :
    0 ≤ᵐ[(sphereMeasure n).restrict (hyperboloidTraceMap κ S Sstar ρ F)]
      fun x ↦ f x * hyperboloidFresnelTransmit κ σ α β S Sstar ρ x := by
  refine ae_mono (Measure.restrict_mono (hyperboloidTraceMap_subset κ S Sstar ρ F) le_rfl) ?_
  filter_upwards [ae_restrict_mem hS.isClosed.measurableSet] with x hx
  exact mul_nonneg (hf_nn x hx) (hyperboloidFresnelTransmit_nonneg (σ := σ) (α := α) (β := β)
    hκ hσ hε hα hβ hαβ hsep hρ hx)

/-- Nonnegativity of `hyperboloidRefractorMeasureVal` for nonnegative intensity `f` on `S`. -/
theorem hyperboloidRefractorMeasureVal_nonneg {n : ℕ} {κ σ ε α β : ℝ}
    (hκ : κ < -1) (hσ : 0 < σ) (hε : 0 < ε) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β = 1)
    {S Sstar : Set (UnitSphere n)} (hS : IsCompact S) (hsep : ∀ x ∈ S, ∀ m ∈ Sstar,
      1 / κ + ε ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), (m : EuclideanSpace ℝ (Fin n))⟫_ℝ)
    {ρ : UnitSphere n → ℝ} (hρ : IsHyperboloidRefractor κ S Sstar ρ)
    {f : UnitSphere n → ℝ} (hf_nn : ∀ x ∈ S, 0 ≤ f x) (F : Set (UnitSphere n)) :
    0 ≤ hyperboloidRefractorMeasureVal κ σ α β S Sstar ρ f F :=
  integral_nonneg_of_ae (ae_nonneg_mul_hyperboloidFresnelTransmit
    hκ hσ hε hα hβ hαβ hS hsep hρ hf_nn F)

/-- Monotonicity of `hyperboloidRefractorMeasureVal` under target set inclusion. -/
theorem hyperboloidRefractorMeasureVal_mono {n : ℕ} {κ σ ε α β : ℝ}
    (hκ : κ < -1) (hσ : 0 < σ) (hε : 0 < ε) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β = 1)
    {S Sstar : Set (UnitSphere n)} (hS : IsCompact S) (hSstar : IsClosed Sstar)
    (hS_null : sphereMeasure n (S \ interior S) = 0) (hsep : ∀ x ∈ S, ∀ m ∈ Sstar,
      1 / κ + ε ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), (m : EuclideanSpace ℝ (Fin n))⟫_ℝ)
    {ρ : UnitSphere n → ℝ} (hρ : IsHyperboloidRefractor κ S Sstar ρ)
    {f : UnitSphere n → ℝ} (hf_int : IntegrableOn f S (sphereMeasure n))
    (hf_nn : ∀ x ∈ S, 0 ≤ f x) {F₁ F₂ : Set (UnitSphere n)} (hF : F₁ ⊆ F₂) :
    hyperboloidRefractorMeasureVal κ σ α β S Sstar ρ f F₁ ≤
      hyperboloidRefractorMeasureVal κ σ α β S Sstar ρ f F₂ :=
  setIntegral_mono_set
    ((integrableOn_mul_hyperboloidFresnelTransmit hκ hσ hε hα hβ hαβ hS hSstar hS_null
      hsep hρ hf_int).mono_set (hyperboloidTraceMap_subset κ S Sstar ρ F₂))
    (ae_nonneg_mul_hyperboloidFresnelTransmit hκ hσ hε hα hβ hαβ hS hsep hρ hf_nn F₂)
    (Eventually.of_forall (hyperboloidTraceMap_mono κ S Sstar ρ hF))

section RefractorMeasure

variable {n : ℕ} {κ ε : ℝ} (hκ : κ < -1) (hε : 0 < ε) {S Sstar : Set (UnitSphere n)}
  (hS : IsCompact S) (hSstar : IsClosed Sstar) (hS_null : sphereMeasure n (S \ interior S) = 0)
  (hsep : ∀ x ∈ S, ∀ m ∈ Sstar,
    1 / κ + ε ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), (m : EuclideanSpace ℝ (Fin n))⟫_ℝ)
  {ρ : UnitSphere n → ℝ} (hρ : IsHyperboloidRefractor κ S Sstar ρ)

/-- The Borel refractor measure on `UnitSphere n` associated with a hyperboloid refractor `ρ` and
illumination intensity `f`. -/
def hyperboloidRefractorMeasure (σ α β : ℝ) (f : UnitSphere n → ℝ) :
    Measure (UnitSphere n) :=
  Measure.ofMeasurable (fun ω _ ↦ ∫⁻ x in hyperboloidTraceMap κ S Sstar ρ ω,
      ENNReal.ofReal (f x * hyperboloidFresnelTransmit κ σ α β S Sstar ρ x) ∂(sphereMeasure n))
    (by simp) (fun ω hω hdisj ↦ by
      rw [hyperboloidTraceMap_iUnion]; refine lintegral_iUnion₀
        (fun i ↦ measurableSet_hyperboloidTraceMap_of_borel hκ hε hS hSstar hS_null hsep hρ (hω i))
        (fun i j hij ↦ measure_mono_null (hyperboloidTraceMap_inter_subset_singular κ S Sstar ρ
          (hdisj hij)) (sphereMeasure_hyperboloidSingularSet_eq_zero hκ hε hS hS_null hsep hρ)) _)

/-- Evaluation of `hyperboloidRefractorMeasure` on a Borel measurable set `ω`. -/
theorem hyperboloidRefractorMeasure_apply (σ α β : ℝ) (f : UnitSphere n → ℝ)
    {ω : Set (UnitSphere n)} (hω : MeasurableSet ω) :
    hyperboloidRefractorMeasure hκ hε hS hSstar hS_null hsep hρ σ α β f ω =
      ∫⁻ x in hyperboloidTraceMap κ S Sstar ρ ω,
        ENNReal.ofReal (f x * hyperboloidFresnelTransmit κ σ α β S Sstar ρ x) ∂(sphereMeasure n) :=
  Measure.ofMeasurable_apply ω hω

/-- `hyperboloidRefractorMeasure` assigns zero measure to the complement of `Sstar`. -/
theorem hyperboloidRefractorMeasure_compl_sstar (σ α β : ℝ) (f : UnitSphere n → ℝ) :
    hyperboloidRefractorMeasure hκ hε hS hSstar hS_null hsep hρ σ α β f Sstarᶜ = 0 := by
  rw [hyperboloidRefractorMeasure_apply hκ hε hS hSstar hS_null hsep hρ σ α β f
    hSstar.measurableSet.compl, ← hyperboloidTraceMap_inter_sstar, compl_inter_self,
    hyperboloidTraceMap_empty, Measure.restrict_empty, lintegral_zero_measure]

/-- Finiteness of `hyperboloidRefractorMeasure` when `f` is integrable on `S`. -/
theorem isFiniteMeasure_hyperboloidRefractorMeasure {σ α β : ℝ} (hσ : 0 < σ) (hα : 0 ≤ α)
    (hβ : 0 ≤ β) (hαβ : α + β = 1) {f : UnitSphere n → ℝ}
    (hf_int : IntegrableOn f S (sphereMeasure n)) :
    IsFiniteMeasure (hyperboloidRefractorMeasure hκ hε hS hSstar hS_null hsep hρ σ α β f) := by
  refine ⟨?_⟩
  rw [hyperboloidRefractorMeasure_apply hκ hε hS hSstar hS_null hsep hρ σ α β f MeasurableSet.univ,
    hyperboloidTraceMap_univ hρ]
  exact lt_of_le_of_lt (lintegral_mono fun x ↦ (ENNReal.ofReal_le_ofReal (le_abs_self _)).trans_eq
    (Real.eNorm_eq_ofReal_abs _).symm) (integrableOn_mul_hyperboloidFresnelTransmit
      hκ hσ hε hα hβ hαβ hS hSstar hS_null hsep hρ hf_int).2

/-- Agreement of `hyperboloidRefractorMeasure` with `ENNReal.ofReal` of
`hyperboloidRefractorMeasureVal` on Borel measurable sets. -/
theorem hyperboloidRefractorMeasure_eq_ofReal_val {σ α β : ℝ}
    (hσ : 0 < σ) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β = 1)
    {f : UnitSphere n → ℝ} (hf_int : IntegrableOn f S (sphereMeasure n))
    (hf_nn : ∀ x ∈ S, 0 ≤ f x) {ω : Set (UnitSphere n)} (hω : MeasurableSet ω) :
    hyperboloidRefractorMeasure hκ hε hS hSstar hS_null hsep hρ σ α β f ω =
      ENNReal.ofReal (hyperboloidRefractorMeasureVal κ σ α β S Sstar ρ f ω) := by
  rw [hyperboloidRefractorMeasure_apply hκ hε hS hSstar hS_null hsep hρ σ α β f hω,
    hyperboloidRefractorMeasureVal_def]
  exact (ofReal_integral_eq_lintegral_ofReal
    ((integrableOn_mul_hyperboloidFresnelTransmit hκ hσ hε hα hβ hαβ hS hSstar hS_null
      hsep hρ hf_int).mono_set (hyperboloidTraceMap_subset κ S Sstar ρ ω))
    (ae_nonneg_mul_hyperboloidFresnelTransmit hκ hσ hε hα hβ hαβ hS hsep hρ hf_nn ω)).symm

/-- Agreement of `(hyperboloidRefractorMeasure ω).toReal` with `hyperboloidRefractorMeasureVal ω`
on Borel measurable sets. -/
theorem hyperboloidRefractorMeasure_toReal_eq_val {σ α β : ℝ}
    (hσ : 0 < σ) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β = 1)
    {f : UnitSphere n → ℝ} (hf_int : IntegrableOn f S (sphereMeasure n))
    (hf_nn : ∀ x ∈ S, 0 ≤ f x) {ω : Set (UnitSphere n)} (hω : MeasurableSet ω) :
    (hyperboloidRefractorMeasure hκ hε hS hSstar hS_null hsep hρ σ α β f ω).toReal =
      hyperboloidRefractorMeasureVal κ σ α β S Sstar ρ f ω := by
  rw [hyperboloidRefractorMeasure_eq_ofReal_val hκ hε hS hSstar hS_null hsep hρ hσ hα hβ hαβ
    hf_int hf_nn hω, ENNReal.toReal_ofReal
    (hyperboloidRefractorMeasureVal_nonneg hκ hσ hε hα hβ hαβ hS hsep hρ hf_nn ω)]

/-- Expression of `hyperboloidRefractorMeasure ω` as a Lebesgue integral over `S` of the trace
indicator against `sphereMeasure n`. -/
theorem hyperboloidRefractorMeasure_eq_lintegral_indicator (σ α β : ℝ)
    (f : UnitSphere n → ℝ) {ω : Set (UnitSphere n)} (hω : MeasurableSet ω) :
    hyperboloidRefractorMeasure hκ hε hS hSstar hS_null hsep hρ σ α β f ω =
      ∫⁻ x in S, (hyperboloidTraceMap κ S Sstar ρ ω).indicator (fun y ↦
        ENNReal.ofReal (f y * hyperboloidFresnelTransmit κ σ α β S Sstar ρ y)) x
        ∂(sphereMeasure n) := by
  rw [hyperboloidRefractorMeasure_apply hκ hε hS hSstar hS_null hsep hρ σ α β f hω]
  have hT_null : NullMeasurableSet (hyperboloidTraceMap κ S Sstar ρ ω)
      ((sphereMeasure n).restrict S) :=
    (measurableSet_hyperboloidTraceMap_of_borel hκ hε hS hSstar hS_null hsep hρ hω).mono_ac
      (Measure.absolutelyContinuous_of_le (Measure.restrict_le_self (s := S)))
  rw [lintegral_indicator₀ hT_null,
    Measure.restrict_restrict_of_subset (hyperboloidTraceMap_subset κ S Sstar ρ ω)]

/-- The refractor measure `G_Γ` defined directly on the trace σ-algebra
`hyperboloidTraceSubtypeSigmaAlgebra` on `Sstar`. -/
def hyperboloidRefractorTraceMeasure (σ α β : ℝ) (f : UnitSphere n → ℝ) :
    @Measure Sstar (hyperboloidTraceSubtypeSigmaAlgebra hκ hε hS hS_null hsep hρ) :=
  @Measure.ofMeasurable Sstar (hyperboloidTraceSubtypeSigmaAlgebra hκ hε hS hS_null hsep hρ)
    (fun F _ ↦ ∫⁻ x in hyperboloidTraceMap κ S Sstar ρ (Subtype.val '' F),
      ENNReal.ofReal (f x * hyperboloidFresnelTransmit κ σ α β S Sstar ρ x) ∂(sphereMeasure n))
    (by simp) (fun F hF hdisj ↦ by
      rw [Set.image_iUnion, hyperboloidTraceMap_iUnion]
      refine lintegral_iUnion₀ hF (fun i j hij ↦ ?_) _
      refine measure_mono_null (hyperboloidTraceMap_inter_subset_singular κ S Sstar ρ ?_)
        (sphereMeasure_hyperboloidSingularSet_eq_zero hκ hε hS hS_null hsep hρ)
      exact Disjoint.image (hdisj hij) Subtype.val_injective.injOn
        (Set.subset_univ _) (Set.subset_univ _))

/-- Evaluation of `hyperboloidRefractorTraceMeasure` on a set `F : Set Sstar` measurable for
`hyperboloidTraceSubtypeSigmaAlgebra`. -/
theorem hyperboloidRefractorTraceMeasure_apply (σ α β : ℝ) (f : UnitSphere n → ℝ)
    {F : Set Sstar}
    (hF : @MeasurableSet Sstar (hyperboloidTraceSubtypeSigmaAlgebra hκ hε hS hS_null hsep hρ) F) :
    hyperboloidRefractorTraceMeasure hκ hε hS hS_null hsep hρ σ α β f F =
      ∫⁻ x in hyperboloidTraceMap κ S Sstar ρ (Subtype.val '' F),
        ENNReal.ofReal (f x * hyperboloidFresnelTransmit κ σ α β S Sstar ρ x) ∂(sphereMeasure n) :=
  @Measure.ofMeasurable_apply Sstar (hyperboloidTraceSubtypeSigmaAlgebra hκ hε hS hS_null hsep hρ)
    _ _ _ F hF

/-- Finiteness of `hyperboloidRefractorTraceMeasure` on
`(Sstar, hyperboloidTraceSubtypeSigmaAlgebra)` when `f` is integrable on `S`. -/
theorem isFiniteMeasure_hyperboloidRefractorTraceMeasure (hSstar : IsClosed Sstar)
    {σ α β : ℝ} (hσ : 0 < σ) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β = 1)
    {f : UnitSphere n → ℝ} (hf_int : IntegrableOn f S (sphereMeasure n)) :
    @IsFiniteMeasure Sstar (hyperboloidTraceSubtypeSigmaAlgebra hκ hε hS hS_null hsep hρ)
      (hyperboloidRefractorTraceMeasure hκ hε hS hS_null hsep hρ σ α β f) := by
  let : MeasurableSpace Sstar := hyperboloidTraceSubtypeSigmaAlgebra hκ hε hS hS_null hsep hρ
  refine ⟨?_⟩
  rw [hyperboloidRefractorTraceMeasure_apply hκ hε hS hS_null hsep hρ σ α β f MeasurableSet.univ,
    Set.image_univ, Subtype.range_coe_subtype, Set.ofPred_mem_eq, hyperboloidTraceMap_sstar hρ]
  exact lt_of_le_of_lt (lintegral_mono fun x ↦ (ENNReal.ofReal_le_ofReal (le_abs_self _)).trans_eq
    (Real.eNorm_eq_ofReal_abs _).symm) (integrableOn_mul_hyperboloidFresnelTransmit
      hκ hσ hε hα hβ hαβ hS hSstar hS_null hsep hρ hf_int).2

/-- Agreement of `hyperboloidRefractorTraceMeasure` with `ENNReal.ofReal` of
`hyperboloidRefractorMeasureVal` on sets measurable in `hyperboloidTraceSubtypeSigmaAlgebra`. -/
theorem hyperboloidRefractorTraceMeasure_eq_ofReal_val (hSstar : IsClosed Sstar)
    {σ α β : ℝ} (hσ : 0 < σ) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β = 1)
    {f : UnitSphere n → ℝ} (hf_int : IntegrableOn f S (sphereMeasure n))
    (hf_nn : ∀ x ∈ S, 0 ≤ f x) {F : Set Sstar}
    (hF : @MeasurableSet Sstar (hyperboloidTraceSubtypeSigmaAlgebra hκ hε hS hS_null hsep hρ) F) :
    hyperboloidRefractorTraceMeasure hκ hε hS hS_null hsep hρ σ α β f F =
      ENNReal.ofReal (hyperboloidRefractorMeasureVal κ σ α β S Sstar ρ f (Subtype.val '' F)) := by
  rw [hyperboloidRefractorTraceMeasure_apply hκ hε hS hS_null hsep hρ σ α β f hF,
    hyperboloidRefractorMeasureVal_def]
  exact (ofReal_integral_eq_lintegral_ofReal
    ((integrableOn_mul_hyperboloidFresnelTransmit hκ hσ hε hα hβ hαβ hS hSstar hS_null
      hsep hρ hf_int).mono_set (hyperboloidTraceMap_subset κ S Sstar ρ (Subtype.val '' F)))
    (ae_nonneg_mul_hyperboloidFresnelTransmit hκ hσ hε hα hβ hαβ hS hsep hρ hf_nn
      (Subtype.val '' F))).symm

end RefractorMeasure

/-! ### Weak Solutions and Semicontinuity Inequalities -/

/-- Weak solution predicate for the far-field refraction problem with energy loss (`κ < -1`):
`ρ` is a hyperboloid refractor satisfying `μ ω ≤ ENNReal.ofReal (G_Γ ω)` for every Borel subset
`ω ⊆ Sstar`. -/
def IsHyperboloidWeakSolution {n : ℕ} (κ σ α β : ℝ) (S Sstar : Set (UnitSphere n))
    (f : UnitSphere n → ℝ) (μ : Measure (UnitSphere n)) (ρ : UnitSphere n → ℝ) : Prop :=
  IsHyperboloidRefractor κ S Sstar ρ ∧ ∀ ω : Set (UnitSphere n), MeasurableSet ω → ω ⊆ Sstar →
    μ ω ≤ ENNReal.ofReal (hyperboloidRefractorMeasureVal κ σ α β S Sstar ρ f ω)

/-- Definitional characterization of `IsHyperboloidWeakSolution`. -/
theorem isHyperboloidWeakSolution_iff {n : ℕ} (κ σ α β : ℝ) (S Sstar : Set (UnitSphere n))
    (f : UnitSphere n → ℝ) (μ : Measure (UnitSphere n)) (ρ : UnitSphere n → ℝ) :
    IsHyperboloidWeakSolution κ σ α β S Sstar f μ ρ ↔
      IsHyperboloidRefractor κ S Sstar ρ ∧ ∀ ω : Set (UnitSphere n), MeasurableSet ω → ω ⊆ Sstar →
        μ ω ≤ ENNReal.ofReal (hyperboloidRefractorMeasureVal κ σ α β S Sstar ρ f ω) := Iff.rfl

/-- Real-valued reformulation of `IsHyperboloidWeakSolution` for a finite Borel measure `μ`. -/
theorem isHyperboloidWeakSolution_iff_real {n : ℕ} {κ σ α β : ℝ} {S Sstar : Set (UnitSphere n)}
    {f : UnitSphere n → ℝ} {μ : Measure (UnitSphere n)} [IsFiniteMeasure μ] {ρ : UnitSphere n → ℝ}
    (hnonneg : ∀ ω, MeasurableSet ω → ω ⊆ Sstar →
      0 ≤ hyperboloidRefractorMeasureVal κ σ α β S Sstar ρ f ω) :
    IsHyperboloidWeakSolution κ σ α β S Sstar f μ ρ ↔
      IsHyperboloidRefractor κ S Sstar ρ ∧ ∀ ω : Set (UnitSphere n), MeasurableSet ω → ω ⊆ Sstar →
        μ.real ω ≤ hyperboloidRefractorMeasureVal κ σ α β S Sstar ρ f ω :=
  and_congr_right fun _ ↦ forall₃_congr fun ω hω _ ↦ by
    rw [Measure.real_def, ENNReal.le_ofReal_iff_toReal_le (measure_ne_top μ ω) (hnonneg ω hω ‹_›)]

/-- Positive scaling invariance of weak solutions: if `ρ` is a weak solution and `0 < c`, then
`fun x ↦ c * ρ x` is also a weak solution. -/
theorem isHyperboloidWeakSolution_smul {n : ℕ} {κ σ α β : ℝ} {S Sstar : Set (UnitSphere n)}
    {f : UnitSphere n → ℝ} {μ : Measure (UnitSphere n)} {ρ : UnitSphere n → ℝ}
    (hsol : IsHyperboloidWeakSolution κ σ α β S Sstar f μ ρ) {c : ℝ} (hc : 0 < c) :
    IsHyperboloidWeakSolution κ σ α β S Sstar f μ (fun x ↦ c * ρ x) := by
  refine ⟨(isHyperboloidRefractor_smul κ S Sstar ρ hc).mpr hsol.1, fun ω hω hsub ↦ ?_⟩
  rw [hyperboloidRefractorMeasureVal_smul κ σ α β S Sstar ρ f hc ω]; exact hsol.2 ω hω hsub

/-- Upper semicontinuity of hyperboloid refractor measures on compact sets along a pointwise
convergent sequence of hyperboloid refractors. -/
theorem limsup_hyperboloidRefractorMeasure_le {n : ℕ} {κ σ ε α β : ℝ}
    (hκ : κ < -1) (hσ : 0 < σ) (hε : 0 < ε) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β = 1)
    {S Sstar : Set (UnitSphere n)} (hS : IsCompact S) (hSstar : IsClosed Sstar)
    (hS_null : sphereMeasure n (S \ interior S) = 0)
    (hsep : ∀ x ∈ S, ∀ m ∈ Sstar,
      1 / κ + ε ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), (m : EuclideanSpace ℝ (Fin n))⟫_ℝ)
    {ρSeq : ℕ → UnitSphere n → ℝ} {ρ : UnitSphere n → ℝ}
    (hρSeq : ∀ k, IsHyperboloidRefractor κ S Sstar (ρSeq k))
    (hρ : IsHyperboloidRefractor κ S Sstar ρ)
    (hρ_pt : ∀ x ∈ S, Tendsto (fun k ↦ ρSeq k x) atTop (𝓝 (ρ x)))
    {f : UnitSphere n → ℝ} (hf_int : IntegrableOn f S (sphereMeasure n))
    (hf_nn : ∀ x ∈ S, 0 ≤ f x) {K : Set (UnitSphere n)} (hK : IsCompact K) :
    Filter.limsup (fun k ↦ hyperboloidRefractorMeasure hκ hε hS hSstar hS_null hsep (hρSeq k)
        σ α β f K) atTop ≤
      hyperboloidRefractorMeasure hκ hε hS hSstar hS_null hsep hρ σ α β f K := by
  let μS : Measure (UnitSphere n) := (sphereMeasure n).restrict S
  let K' : Set (UnitSphere n) := K ∩ Sstar
  have hK'_comp : IsCompact K' := hK.inter_right hSstar
  let F : ℕ → UnitSphere n → ℝ≥0∞ := fun k x ↦
    (hyperboloidTraceMap κ S Sstar (ρSeq k) K').indicator (fun y ↦
      ENNReal.ofReal (f y * hyperboloidFresnelTransmit κ σ α β S Sstar (ρSeq k) y)) x
  let F₀ : UnitSphere n → ℝ≥0∞ := fun x ↦
    (hyperboloidTraceMap κ S Sstar ρ K').indicator (fun y ↦
      ENNReal.ofReal (f y * hyperboloidFresnelTransmit κ σ α β S Sstar ρ y)) x
  have hF_meas : ∀ k, AEMeasurable (F k) μS := fun k ↦ by
    have hT_meas : MeasurableSet (hyperboloidTraceMap κ S Sstar (ρSeq k) K') :=
      (isClosed_hyperboloidTraceMap_of_isCompact (by linarith) hε hS hsep (hρSeq k)
        inter_subset_right hK'_comp).measurableSet
    exact ((hf_int.1.mul (aestronglyMeasurable_hyperboloidFresnelTransmit (α := α) (β := β)
      hκ hσ hε hS hSstar hS_null hsep (hρSeq k))).aemeasurable.ennreal_ofReal).indicator hT_meas
  let G : ℕ → UnitSphere n → ℝ≥0∞ := fun k ↦ (hF_meas k).mk (F k)
  have hbound : ∀ k, G k ≤ᵐ[μS] fun x ↦ ENNReal.ofReal (f x) := fun k ↦ by
    filter_upwards [(hF_meas k).ae_eq_mk,
      ae_restrict_mem hS.isClosed.measurableSet] with x hx_eq hxS
    change (hF_meas k).mk (F k) x ≤ ENNReal.ofReal (f x)
    rw [← hx_eq]
    by_cases hxT : x ∈ hyperboloidTraceMap κ S Sstar (ρSeq k) K'
    · simp only [F, indicator_of_mem hxT]
      exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (hf_nn x hxS)
        (hyperboloidFresnelTransmit_mem_Icc (σ := σ) (α := α) (β := β)
          hκ hσ hε hα hβ hαβ hsep (hρSeq k) hxS).2)
    · simp only [F, indicator_of_notMem hxT, zero_le]
  have hfin : ∫⁻ x, ENNReal.ofReal (f x) ∂μS ≠ ∞ := by
    refine ne_of_lt (lt_of_le_of_lt (lintegral_mono fun x ↦ ?_) hf_int.2)
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (le_abs_self _)
  have hEq_k : ∀ k, hyperboloidRefractorMeasure hκ hε hS hSstar hS_null hsep (hρSeq k)
      σ α β f K = ∫⁻ x, G k x ∂μS := fun k ↦ by
    rw [hyperboloidRefractorMeasure_eq_lintegral_indicator hκ hε hS hSstar hS_null hsep (hρSeq k)
        σ α β f hK.isClosed.measurableSet, ← hyperboloidTraceMap_inter_sstar]
    exact lintegral_congr_ae (hF_meas k).ae_eq_mk
  have hEq₀ : hyperboloidRefractorMeasure hκ hε hS hSstar hS_null hsep hρ σ α β f K =
      ∫⁻ x, F₀ x ∂μS := by
    rw [hyperboloidRefractorMeasure_eq_lintegral_indicator hκ hε hS hSstar hS_null hsep hρ
      σ α β f hK.isClosed.measurableSet, ← hyperboloidTraceMap_inter_sstar]
  simp_rw [hEq_k]; rw [hEq₀]
  refine (limsup_lintegral_le (fun x ↦ ENNReal.ofReal (f x))
    (fun k ↦ (hF_meas k).measurable_mk) hbound hfin).trans (lintegral_mono_ae ?_)
  have hE_null : μS (hyperboloidSingularSet κ S Sstar ρ) = 0 :=
    le_antisymm ((Measure.restrict_le_self _).trans_eq
      (sphereMeasure_hyperboloidSingularSet_eq_zero hκ hε hS hS_null hsep hρ)) (by positivity)
  have hE_ae : ∀ᵐ x ∂μS, x ∉ hyperboloidSingularSet κ S Sstar ρ :=
    ae_iff.mpr (measure_mono_null (fun _ hx ↦ not_not.mp hx) hE_null)
  have hall_eq : ∀ᵐ x ∂μS, ∀ k, G k x = F k x := ae_all_iff.mpr fun k ↦ (hF_meas k).ae_eq_mk.symm
  filter_upwards [ae_restrict_mem hS.isClosed.measurableSet, hE_ae, hall_eq] with x hxS hxE hGF
  have hF_fac : ∀ k, F k x = ENNReal.ofReal (f x) *
      (hyperboloidTraceMap κ S Sstar (ρSeq k) K').indicator
        (fun y ↦ ENNReal.ofReal (hyperboloidFresnelTransmit κ σ α β S Sstar (ρSeq k) y)) x :=
    fun k ↦ by
      by_cases hxT : x ∈ hyperboloidTraceMap κ S Sstar (ρSeq k) K' <;>
        simp [F, hxT, ENNReal.ofReal_mul (hf_nn x hxS)]
  have hG_fac : (fun k ↦ (hF_meas k).mk (F k) x) = fun k ↦ ENNReal.ofReal (f x) *
      (hyperboloidTraceMap κ S Sstar (ρSeq k) K').indicator
        (fun y ↦ ENNReal.ofReal (hyperboloidFresnelTransmit κ σ α β S Sstar (ρSeq k) y)) x :=
    funext fun k ↦ (hGF k).trans (hF_fac k)
  rw [hG_fac, ENNReal.limsup_const_mul_of_ne_top ENNReal.ofReal_ne_top,
    limsup_indicator_ofReal_hyperboloidFresnelTransmit hκ hσ hε hSstar hsep hρSeq hρ hρ_pt K'
      ⟨hxS, hxE⟩]
  have hsub := limsup_hyperboloidTraceMap_subset (by linarith) hε hsep
    (fun y hy ↦ hρ.pos (by linarith) hε hsep hy) hρ_pt inter_subset_right hK'_comp
  by_cases hxT₀ : x ∈ hyperboloidTraceMap κ S Sstar ρ K'
  · simp only [F₀, indicator_of_mem hxT₀, ENNReal.ofReal_mul (hf_nn x hxS)]
    by_cases hxL : x ∈ Filter.limsup (fun k ↦ hyperboloidTraceMap κ S Sstar (ρSeq k) K') atTop <;>
      simp [hxL]
  · simp [F₀, hxT₀, show x ∉ Filter.limsup (fun k ↦ hyperboloidTraceMap κ S Sstar (ρSeq k) K')
      atTop from fun h ↦ hxT₀ (hsub h)]

/-- Lower semicontinuity of hyperboloid refractor measures on open sets along a pointwise
convergent sequence of hyperboloid refractors. -/
theorem le_liminf_hyperboloidRefractorMeasure {n : ℕ} {κ σ ε α β : ℝ}
    (hκ : κ < -1) (hσ : 0 < σ) (hε : 0 < ε)
    {S Sstar : Set (UnitSphere n)} (hS : IsCompact S) (hSstar : IsClosed Sstar)
    (hS_null : sphereMeasure n (S \ interior S) = 0)
    (hsep : ∀ x ∈ S, ∀ m ∈ Sstar,
      1 / κ + ε ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), (m : EuclideanSpace ℝ (Fin n))⟫_ℝ)
    {ρSeq : ℕ → UnitSphere n → ℝ} {ρ : UnitSphere n → ℝ}
    (hρSeq : ∀ k, IsHyperboloidRefractor κ S Sstar (ρSeq k))
    (hρ : IsHyperboloidRefractor κ S Sstar ρ)
    (hρ_pt : ∀ x ∈ S, Tendsto (fun k ↦ ρSeq k x) atTop (𝓝 (ρ x)))
    {f : UnitSphere n → ℝ} (hf_int : IntegrableOn f S (sphereMeasure n))
    (hf_nn : ∀ x ∈ S, 0 ≤ f x) {U : Set (UnitSphere n)} (hU : IsOpen U) :
    hyperboloidRefractorMeasure hκ hε hS hSstar hS_null hsep hρ σ α β f U ≤
      Filter.liminf (fun k ↦ hyperboloidRefractorMeasure hκ hε hS hSstar hS_null hsep (hρSeq k)
        σ α β f U) atTop := by
  let μS : Measure (UnitSphere n) := (sphereMeasure n).restrict S
  let F : ℕ → UnitSphere n → ℝ≥0∞ := fun k x ↦
    (hyperboloidTraceMap κ S Sstar (ρSeq k) U).indicator (fun y ↦
      ENNReal.ofReal (f y * hyperboloidFresnelTransmit κ σ α β S Sstar (ρSeq k) y)) x
  let F₀ : UnitSphere n → ℝ≥0∞ := fun x ↦
    (hyperboloidTraceMap κ S Sstar ρ U).indicator (fun y ↦
      ENNReal.ofReal (f y * hyperboloidFresnelTransmit κ σ α β S Sstar ρ y)) x
  have hF_meas : ∀ k, AEMeasurable (F k) μS := fun k ↦ by
    have hT_null : NullMeasurableSet (hyperboloidTraceMap κ S Sstar (ρSeq k) U) μS :=
      (measurableSet_hyperboloidTraceMap_of_borel hκ hε hS hSstar hS_null hsep
        (hρSeq k) hU.measurableSet).mono_ac
        (Measure.absolutelyContinuous_of_le (Measure.restrict_le_self (s := S)))
    exact ((hf_int.1.mul (aestronglyMeasurable_hyperboloidFresnelTransmit (α := α) (β := β)
      hκ hσ hε hS hSstar hS_null hsep (hρSeq k))).aemeasurable.ennreal_ofReal).indicator₀ hT_null
  have hEq_k : ∀ k, hyperboloidRefractorMeasure hκ hε hS hSstar hS_null hsep (hρSeq k)
      σ α β f U = ∫⁻ x, F k x ∂μS := fun k ↦
    hyperboloidRefractorMeasure_eq_lintegral_indicator hκ hε hS hSstar hS_null hsep (hρSeq k)
      σ α β f hU.measurableSet
  have hEq₀ : hyperboloidRefractorMeasure hκ hε hS hSstar hS_null hsep hρ σ α β f U =
      ∫⁻ x, F₀ x ∂μS :=
    hyperboloidRefractorMeasure_eq_lintegral_indicator hκ hε hS hSstar hS_null hsep hρ
      σ α β f hU.measurableSet
  simp_rw [hEq_k]; rw [hEq₀]
  refine (lintegral_mono_ae ?_).trans (lintegral_liminf_le' hF_meas)
  have hE_null : μS (hyperboloidSingularSet κ S Sstar ρ) = 0 :=
    le_antisymm ((Measure.restrict_le_self _).trans_eq
      (sphereMeasure_hyperboloidSingularSet_eq_zero hκ hε hS hS_null hsep hρ)) (by positivity)
  have hE_ae : ∀ᵐ x ∂μS, x ∉ hyperboloidSingularSet κ S Sstar ρ :=
    ae_iff.mpr (measure_mono_null (fun _ hx ↦ not_not.mp hx) hE_null)
  have hsub := hyperboloidTraceMap_subset_liminf_union_singular (by linarith) hε hsep hρSeq hρ
    hρ_pt (hSstar.inter hU.isClosed_compl).isCompact
  filter_upwards [ae_restrict_mem hS.isClosed.measurableSet, hE_ae] with x hxS hxE
  have hF_fac : ∀ k, F k x = ENNReal.ofReal (f x) *
      (hyperboloidTraceMap κ S Sstar (ρSeq k) U).indicator
        (fun y ↦ ENNReal.ofReal (hyperboloidFresnelTransmit κ σ α β S Sstar (ρSeq k) y)) x :=
    fun k ↦ by
      by_cases hxT : x ∈ hyperboloidTraceMap κ S Sstar (ρSeq k) U <;>
        simp [F, hxT, ENNReal.ofReal_mul (hf_nn x hxS)]
  simp_rw [hF_fac]
  rw [ENNReal.liminf_const_mul_of_ne_top ENNReal.ofReal_ne_top,
    liminf_indicator_ofReal_hyperboloidFresnelTransmit hκ hσ hε hSstar hsep hρSeq hρ hρ_pt U
      ⟨hxS, hxE⟩]
  by_cases hxT₀ : x ∈ hyperboloidTraceMap κ S Sstar ρ U
  · simp [F₀, hxT₀, (hsub hxT₀).resolve_right hxE, ENNReal.ofReal_mul (hf_nn x hxS)]
  · simp [F₀, hxT₀]

end Papers.arxiv_2603_11092
