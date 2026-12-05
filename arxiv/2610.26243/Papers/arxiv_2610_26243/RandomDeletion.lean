module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey Kupavskii, Fedor Noskov, Georgy
   Sokolov, Nikolai Terekhov, "Families that intersect in an arithmetic progression",
   arXiv:2610.26243 (v1), https://arxiv.org/abs/2610.26243. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original authors is implied. See
   Papers/arxiv_2610_26243/README.md.
-/

public import PaperLib.Combinatorics.SetFamily.ArithmeticProgression
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Section 2: Reduction and Random-Deletion Inequality

Formalizes the up-closure and complementation reduction together with the random-deletion
inequality from Section 2 of Andrey Kupavskii, Fedor Noskov, Georgy Sokolov, and Nikolai
Terekhov, *Families that intersect in an arithmetic progression* (`arXiv:2610.26243v1`).

## Main declarations

- `APIntersecting.upperClosureFinset`, `APIntersecting.upperClosureFinset_def`,
  `APIntersecting.mem_upperClosureFinset`, `APIntersecting.isUpperSet_upperClosureFinset`,
  `APIntersecting.subset_upperClosureFinset`,
  `APIntersecting.uniformCubeMeasure_le_upperClosureFinset`.
- `APIntersecting.crossAPIntersecting_reduction`,
  `APIntersecting.crossAPIntersecting_mul_le_of_reduced`.
- `APIntersecting.condSurviveProb`, `APIntersecting.condSurviveProb_def`,
  `APIntersecting.condAPProb`, `APIntersecting.condAPProb_def`,
  `APIntersecting.integral_indicator_uniform`,
  `APIntersecting.random_deletion_inequality`.

## Source correspondence

`Families_that_intersect_in_an_arithmetic_progression.tex`
(`arXiv:2610.26243v1`, ):
- Lines 166–170 and  reduction: `APIntersecting.upperClosureFinset`,
  `APIntersecting.crossAPIntersecting_reduction`,
  `APIntersecting.crossAPIntersecting_mul_le_of_reduced`.
-  (`\eqref{eq:master-abstract}`): `APIntersecting.condSurviveProb`,
  `APIntersecting.condAPProb`, `APIntersecting.integral_indicator_uniform`,
  `APIntersecting.random_deletion_inequality`.

## Formalization Notes

None.
-/

@[expose] public section

namespace APIntersecting

open MeasureTheory

/-! ### 1. Up-closure and complementation reduction -/

section Reduction

/-- The upward closure `{A ⊆ Fin n | ∃ A₀ ∈ 𝒜, A₀ ⊆ A}` of a finset family `𝒜`. -/
def upperClosureFinset {n : ℕ} (𝒜 : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  Finset.univ.filter (fun A ↦ ∃ A₀ ∈ 𝒜, A₀ ⊆ A)

/-- Definitional unfolding of `APIntersecting.upperClosureFinset`. -/
theorem upperClosureFinset_def {n : ℕ} (𝒜 : Finset (Finset (Fin n))) :
    upperClosureFinset 𝒜 = Finset.univ.filter (fun A ↦ ∃ A₀ ∈ 𝒜, A₀ ⊆ A) := rfl

/-- Membership characterization for `APIntersecting.upperClosureFinset`. -/
@[simp, grind =]
theorem mem_upperClosureFinset {n : ℕ} {𝒜 : Finset (Finset (Fin n))} {A : Finset (Fin n)} :
    A ∈ upperClosureFinset 𝒜 ↔ ∃ A₀ ∈ 𝒜, A₀ ⊆ A := by
  simp [upperClosureFinset_def]

/-- The upward closure `upperClosureFinset 𝒜` is upward closed. -/
theorem isUpperSet_upperClosureFinset {n : ℕ} (𝒜 : Finset (Finset (Fin n))) :
    IsUpperSet (upperClosureFinset 𝒜 : Set (Finset (Fin n))) := by
  intro A B hAB hA
  rcases mem_upperClosureFinset.mp (Finset.mem_coe.mp hA) with ⟨A₀, hA₀, hA₀A⟩
  exact Finset.mem_coe.mpr (mem_upperClosureFinset.mpr ⟨A₀, hA₀, hA₀A.trans hAB⟩)

/-- Every family `𝒜` is contained in `upperClosureFinset 𝒜`. -/
theorem subset_upperClosureFinset {n : ℕ} (𝒜 : Finset (Finset (Fin n))) :
    𝒜 ⊆ upperClosureFinset 𝒜 :=
  fun _ hA ↦ mem_upperClosureFinset.mpr ⟨_, hA, Finset.Subset.rfl⟩

/-- Passing to `upperClosureFinset 𝒜` does not decrease uniform cube measure. -/
theorem uniformCubeMeasure_le_upperClosureFinset {n : ℕ} (𝒜 : Finset (Finset (Fin n))) :
    Finset.uniformCubeMeasure n 𝒜 ≤ Finset.uniformCubeMeasure n (upperClosureFinset 𝒜) :=
  Finset.uniformCubeMeasure_mono (subset_upperClosureFinset 𝒜)

/-- Up-closure and complementation convert any cross-`k`-AP-intersecting pair `(𝒜, ℬ)` into an
up-set `𝒜'` and a down-set `𝒞` of at least the same uniform measures such that `A \ C` contains
a `k`-AP for every `A ∈ 𝒜'` and `C ∈ 𝒞`. -/
theorem crossAPIntersecting_reduction {k n : ℕ} {𝒜 ℬ : Finset (Finset (Fin n))}
    (h : (𝒜 : Set (Finset (Fin n))).IsCrossAPIntersecting k n (ℬ : Set (Finset (Fin n)))) :
    let 𝒜' := upperClosureFinset 𝒜
    let 𝒞 := (upperClosureFinset ℬ).image compl
    IsUpperSet (𝒜' : Set (Finset (Fin n))) ∧
      IsLowerSet (𝒞 : Set (Finset (Fin n))) ∧
      (∀ A ∈ 𝒜', ∀ C ∈ 𝒞, ∃ Q ∈ Finset.arithProgsFin n k, Q ⊆ A \ C) ∧
      Finset.uniformCubeMeasure n 𝒜 ≤ Finset.uniformCubeMeasure n 𝒜' ∧
      Finset.uniformCubeMeasure n ℬ ≤ Finset.uniformCubeMeasure n 𝒞 := by
  refine ⟨isUpperSet_upperClosureFinset 𝒜,
    (Finset.isLowerSet_image_compl_iff _).mpr (isUpperSet_upperClosureFinset ℬ), ?_,
    uniformCubeMeasure_le_upperClosureFinset 𝒜, ?_⟩
  · have hup := h.upperClosure
    intro A hA C hC
    rcases mem_upperClosureFinset.mp hA with ⟨A₀, hA₀, hA₀A⟩
    rcases Finset.mem_image.mp hC with ⟨B, hB, rfl⟩
    rcases mem_upperClosureFinset.mp hB with ⟨B₀, hB₀, hB₀B⟩
    rcases hup ⟨A₀, Finset.mem_coe.mpr hA₀, hA₀A⟩ ⟨B₀, Finset.mem_coe.mpr hB₀, hB₀B⟩ with
      ⟨Q, hQ, hQsub⟩
    exact ⟨Q, hQ, by rwa [sdiff_compl]⟩
  · rw [Finset.uniformCubeMeasure_image_compl]
    exact uniformCubeMeasure_le_upperClosureFinset ℬ

/-- Any product-measure bound valid for all up-sets `𝒜'` and down-sets `𝒞` satisfying the
one-sided `k`-AP difference condition extends to arbitrary cross-`k`-AP-intersecting pairs
`(𝒜, ℬ)`. -/
theorem crossAPIntersecting_mul_le_of_reduced {k n : ℕ} {B : ℝ}
    (hB : ∀ 𝒜' 𝒞 : Finset (Finset (Fin n)),
      IsUpperSet (𝒜' : Set (Finset (Fin n))) →
      IsLowerSet (𝒞 : Set (Finset (Fin n))) →
      (∀ A ∈ 𝒜', ∀ C ∈ 𝒞, ∃ Q ∈ Finset.arithProgsFin n k, Q ⊆ A \ C) →
      Finset.uniformCubeMeasure n 𝒜' * Finset.uniformCubeMeasure n 𝒞 ≤ B)
    {𝒜 ℬ : Finset (Finset (Fin n))}
    (h : (𝒜 : Set (Finset (Fin n))).IsCrossAPIntersecting k n (ℬ : Set (Finset (Fin n)))) :
    Finset.uniformCubeMeasure n 𝒜 * Finset.uniformCubeMeasure n ℬ ≤ B := by
  obtain ⟨hup, hlow, hdiff, h𝒜, hℬ⟩ := crossAPIntersecting_reduction h
  have hmul : Finset.uniformCubeMeasure n 𝒜 * Finset.uniformCubeMeasure n ℬ ≤
      Finset.uniformCubeMeasure n (upperClosureFinset 𝒜) *
        Finset.uniformCubeMeasure n ((upperClosureFinset ℬ).image compl) :=
    mul_le_mul h𝒜 hℬ (Finset.uniformCubeMeasure_nonneg n ℬ)
      (Finset.uniformCubeMeasure_nonneg n (upperClosureFinset 𝒜))
  exact hmul.trans (hB _ _ hup hlow hdiff)

end Reduction

/-! ### 2. Random-deletion inequality -/

section RandomDeletion

/-- Conditional probability given `X` that `X \ Z ∈ 𝒞`. -/
noncomputable def condSurviveProb {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω)
    {n : ℕ} (X Z : Ω → Finset (Fin n)) (𝒞 : Finset (Finset (Fin n))) : Ω → ℝ :=
  μ[fun ω ↦ if X ω \ Z ω ∈ 𝒞 then (1 : ℝ) else 0 | MeasurableSpace.comap X inferInstance]

/-- Definitional unfolding of `APIntersecting.condSurviveProb`. -/
theorem condSurviveProb_def {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω)
    {n : ℕ} (X Z : Ω → Finset (Fin n)) (𝒞 : Finset (Finset (Fin n))) :
    condSurviveProb μ X Z 𝒞 =
      μ[fun ω ↦ if X ω \ Z ω ∈ 𝒞 then (1 : ℝ) else 0 |
        MeasurableSpace.comap X inferInstance] := rfl

/-- Conditional probability given `X` that `Z` contains a `k`-term arithmetic progression. -/
noncomputable def condAPProb {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω)
    {n : ℕ} (k : ℕ) (X Z : Ω → Finset (Fin n)) : Ω → ℝ :=
  μ[fun ω ↦ if ∃ Q ∈ Finset.arithProgsFin n k, Q ⊆ Z ω then (1 : ℝ) else 0 |
    MeasurableSpace.comap X inferInstance]

/-- Definitional unfolding of `APIntersecting.condAPProb`. -/
theorem condAPProb_def {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω)
    {n : ℕ} (k : ℕ) (X Z : Ω → Finset (Fin n)) :
    condAPProb μ k X Z =
      μ[fun ω ↦ if ∃ Q ∈ Finset.arithProgsFin n k, Q ⊆ Z ω then (1 : ℝ) else 0 |
        MeasurableSpace.comap X inferInstance] := rfl

/-- The expectation of the indicator of `X ∈ 𝒜` for a uniformly distributed random subset
`X : Ω → Finset (Fin n)` equals the uniform cube measure of `𝒜`. -/
theorem integral_indicator_uniform {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω)
    {n : ℕ} {𝒜 : Finset (Finset (Fin n))} {X : Ω → Finset (Fin n)}
    (hX_meas : Measurable X)
    (hX_unif : ∀ S : Finset (Fin n), μ.real (X ⁻¹' {S}) = (2 : ℝ)⁻¹ ^ n) :
    (∫ ω, (if X ω ∈ 𝒜 then (1 : ℝ) else 0) ∂μ) = Finset.uniformCubeMeasure n 𝒜 := by
  classical
  have hsum_fn : (fun ω ↦ if X ω ∈ 𝒜 then (1 : ℝ) else 0) =
      fun ω ↦ ∑ S ∈ 𝒜, (X ⁻¹' {S}).indicator (fun _ ↦ (1 : ℝ)) ω := by
    ext ω
    simp only [Set.indicator_apply, Set.mem_preimage, Set.mem_singleton_iff]
    by_cases hω : X ω ∈ 𝒜
    · simp only [hω, ↓reduceIte]
      rw [Finset.sum_eq_single (X ω) (fun S _ hS ↦ by simp [Ne.symm hS])
        (fun hAbs ↦ absurd hω hAbs)]
      simp
    · simp only [hω, ↓reduceIte]
      exact (Finset.sum_eq_zero fun S hS ↦ by
        simp [show X ω ≠ S from fun hEq ↦ hω (hEq ▸ hS)]).symm
  rw [hsum_fn, MeasureTheory.integral_finsetSum]
  · simp_rw [MeasureTheory.integral_indicator (hX_meas (MeasurableSet.singleton _)),
      MeasureTheory.setIntegral_const, smul_eq_mul, mul_one, hX_unif]
    rw [Finset.sum_const, nsmul_eq_mul, Finset.uniformCubeMeasure_def, inv_pow, div_eq_mul_inv]
  · intro S _
    rw [MeasureTheory.integrable_indicator_iff (hX_meas (MeasurableSet.singleton S))]
    refine MeasureTheory.integrableOn_const (fun htop ↦ ?_)
    have h0 := hX_unif S
    rw [Measure.real_def, htop, ENNReal.toReal_top] at h0
    exact absurd h0.symm (by positivity)

private lemma stronglyMeasurable_comap_eq_of_eq {Ω α : Type*}
    [mα : MeasurableSpace α] {X : Ω → α} {g : Ω → ℝ}
    (hg : StronglyMeasurable[MeasurableSpace.comap X mα] g)
    {ω₁ ω₂ : Ω} (hX : X ω₁ = X ω₂) : g ω₁ = g ω₂ := by
  rcases hg.measurable (MeasurableSet.singleton (g ω₁)) with ⟨U, _, hU⟩
  have h1 : X ω₁ ∈ U := by rw [← Set.mem_preimage, hU]; rfl
  have h2 : ω₂ ∈ g ⁻¹' {g ω₁} := by rw [← hU]; exact show X ω₂ ∈ U from hX ▸ h1
  exact h2.symm

private lemma integrable_of_stronglyMeasurable_comap {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsFiniteMeasure μ] {n : ℕ} {X : Ω → Finset (Fin n)}
    (hX_meas : Measurable X) {g : Ω → ℝ}
    (hg : StronglyMeasurable[MeasurableSpace.comap X inferInstance] g) :
    Integrable g μ := by
  classical
  let fiberVal : Finset (Fin n) → ℝ := fun S ↦ if h : ∃ ω, X ω = S then g h.choose else 0
  have hg_bound : ∀ ω : Ω, ‖g ω‖ ≤ ∑ S : Finset (Fin n), |fiberVal S| := by
    intro ω
    have hEx : ∃ ω', X ω' = X ω := ⟨ω, rfl⟩
    have hEq : g ω = fiberVal (X ω) := by
      rw [show fiberVal (X ω) = g hEx.choose by simp [fiberVal, hEx]]
      exact stronglyMeasurable_comap_eq_of_eq hg hEx.choose_spec.symm
    rw [Real.norm_eq_abs, hEq]
    exact Finset.single_le_sum (f := fun S ↦ |fiberVal S|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_univ (X ω))
  exact Integrable.of_bound (hg.mono hX_meas.comap_le).aestronglyMeasurable
    (∑ S : Finset (Fin n), |fiberVal S|) (ae_of_all μ hg_bound)

/-- Random-deletion inequality: if every `A ∈ 𝒜` and `C ∈ 𝒞` satisfy that `A \ C` contains a
`k`-AP, and `Z ⊆ X` is a random deletion set with `W(X) > 0` almost surely, then the product of
uniform cube measures of `𝒜` and `𝒞` is bounded by `𝔼[(μ_n(𝒞) / W(X)) · ℙ(Z contains a k-AP | X)]`.
-/
theorem random_deletion_inequality {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {n k : ℕ} {𝒜 𝒞 : Finset (Finset (Fin n))}
    (hdiff : ∀ A ∈ 𝒜, ∀ C ∈ 𝒞, ∃ Q ∈ Finset.arithProgsFin n k, Q ⊆ A \ C)
    {X Z : Ω → Finset (Fin n)}
    (hX_meas : Measurable X) (hZ_meas : Measurable Z)
    (hX_unif : ∀ S : Finset (Fin n), μ.real (X ⁻¹' {S}) = (2 : ℝ)⁻¹ ^ n)
    (hZX : ∀ ω, Z ω ⊆ X ω)
    (hW_pos : ∀ᵐ ω ∂μ, 0 < condSurviveProb μ X Z 𝒞 ω) :
    Finset.uniformCubeMeasure n 𝒜 * Finset.uniformCubeMeasure n 𝒞 ≤
      ∫ ω, (Finset.uniformCubeMeasure n 𝒞 / condSurviveProb μ X Z 𝒞 ω) *
        condAPProb μ k X Z ω ∂μ := by
  classical
  let indA : Ω → ℝ := fun ω ↦ if X ω ∈ 𝒜 then 1 else 0
  let indC : Ω → ℝ := fun ω ↦ if X ω \ Z ω ∈ 𝒞 then 1 else 0
  let indAP : Ω → ℝ := fun ω ↦ if ∃ Q ∈ Finset.arithProgsFin n k, Q ⊆ Z ω then 1 else 0
  have hindA_sm : StronglyMeasurable[MeasurableSpace.comap X inferInstance] indA := by
    have h𝒜_meas : MeasurableSet (𝒜 : Set (Finset (Fin n))) :=
      (Finset.finite_toSet 𝒜).measurableSet
    have hpre : MeasurableSet[MeasurableSpace.comap X inferInstance]
        (X ⁻¹' (𝒜 : Set (Finset (Fin n)))) := ⟨𝒜, h𝒜_meas, rfl⟩
    have hindA_eq : indA = (X ⁻¹' (𝒜 : Set (Finset (Fin n)))).indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω; simp [indA, Set.indicator_apply]
    rw [hindA_eq]
    exact (stronglyMeasurable_const :
      StronglyMeasurable[MeasurableSpace.comap X inferInstance] fun _ : Ω ↦ (1 : ℝ)).indicator
      hpre
  have hindC_meas : Measurable indC :=
    (measurable_of_countable (fun p : Finset (Fin n) × Finset (Fin n) ↦
      if p.1 \ p.2 ∈ 𝒞 then (1 : ℝ) else 0)).comp (hX_meas.prodMk hZ_meas)
  have hindC_int : Integrable indC μ := by
    refine Integrable.of_bound hindC_meas.aestronglyMeasurable 1 (ae_of_all μ fun ω ↦ ?_)
    dsimp [indC]; split_ifs <;> norm_num
  have hindAP_meas : Measurable indAP :=
    (measurable_of_countable (fun S : Finset (Fin n) ↦
      if ∃ Q ∈ Finset.arithProgsFin n k, Q ⊆ S then (1 : ℝ) else 0)).comp hZ_meas
  have hindAP_int : Integrable indAP μ := by
    refine Integrable.of_bound hindAP_meas.aestronglyMeasurable 1 (ae_of_all μ fun ω ↦ ?_)
    dsimp [indAP]; split_ifs <;> norm_num
  have hindAC_int : Integrable (indA * indC) μ := by
    have hmeas : Measurable (indA * indC) :=
      (hindA_sm.mono hX_meas.comap_le).measurable.mul hindC_meas
    refine Integrable.of_bound hmeas.aestronglyMeasurable 1 (ae_of_all μ fun ω ↦ ?_)
    dsimp [indA, indC]; split_ifs <;> norm_num
  have hpt : ∀ ω, (indA * indC) ω ≤ indAP ω := by
    intro ω
    dsimp [indA, indC, indAP]
    split_ifs with hA hC hAP
    · norm_num
    · exfalso
      rcases hdiff (X ω) hA (X ω \ Z ω) hC with ⟨Q, hQ, hQsub⟩
      rw [Finset.sdiff_sdiff_eq_self (hZX ω)] at hQsub
      exact hAP ⟨Q, hQ, hQsub⟩
    all_goals norm_num
  have hpull : μ[indA * indC | MeasurableSpace.comap X inferInstance] =ᵐ[μ]
      indA * μ[indC | MeasurableSpace.comap X inferInstance] :=
    condExp_mul_of_stronglyMeasurable_left hindA_sm hindAC_int hindC_int
  have hmono : μ[indA * indC | MeasurableSpace.comap X inferInstance] ≤ᵐ[μ]
      μ[indAP | MeasurableSpace.comap X inferInstance] :=
    condExp_mono hindAC_int hindAP_int (ae_of_all μ hpt)
  have hcond_le : ∀ᵐ ω ∂μ, indA ω * condSurviveProb μ X Z 𝒞 ω ≤ condAPProb μ k X Z ω := by
    filter_upwards [hpull, hmono] with ω h1 h2
    rw [condSurviveProb_def, condAPProb_def]
    exact h1.symm.trans_le h2
  let c : ℝ := Finset.uniformCubeMeasure n 𝒞
  have hc_nonneg : 0 ≤ c := Finset.uniformCubeMeasure_nonneg n 𝒞
  have hmul_le : ∀ᵐ ω ∂μ,
      c * indA ω ≤ (c / condSurviveProb μ X Z 𝒞 ω) * condAPProb μ k X Z ω := by
    filter_upwards [hcond_le, hW_pos] with ω hle hpos
    have hmul := mul_le_mul_of_nonneg_left hle (div_nonneg hc_nonneg hpos.le)
    have hleft : (c / condSurviveProb μ X Z 𝒞 ω) * (indA ω * condSurviveProb μ X Z 𝒞 ω) =
        c * indA ω := by
      field_simp [hpos.ne']
    exact hleft ▸ hmul
  have hlhs_int : Integrable (fun ω ↦ c * indA ω) μ :=
    (integrable_of_stronglyMeasurable_comap μ hX_meas hindA_sm).const_mul c
  have hrhs_sm : StronglyMeasurable[MeasurableSpace.comap X inferInstance]
      (fun ω ↦ (c / condSurviveProb μ X Z 𝒞 ω) * condAPProb μ k X Z ω) := by
    have hW_meas : Measurable[MeasurableSpace.comap X inferInstance] (condSurviveProb μ X Z 𝒞) := by
      rw [condSurviveProb_def]; exact stronglyMeasurable_condExp.measurable
    have hAP_meas : Measurable[MeasurableSpace.comap X inferInstance] (condAPProb μ k X Z) := by
      rw [condAPProb_def]; exact stronglyMeasurable_condExp.measurable
    exact ((measurable_const.div hW_meas).mul hAP_meas).stronglyMeasurable
  have hrhs_int : Integrable
      (fun ω ↦ (c / condSurviveProb μ X Z 𝒞 ω) * condAPProb μ k X Z ω) μ :=
    integrable_of_stronglyMeasurable_comap μ hX_meas hrhs_sm
  have hint_le := integral_mono_ae hlhs_int hrhs_int hmul_le
  rw [integral_const_mul, integral_indicator_uniform μ hX_meas hX_unif, mul_comm] at hint_le
  exact hint_le

end RandomDeletion

end APIntersecting
