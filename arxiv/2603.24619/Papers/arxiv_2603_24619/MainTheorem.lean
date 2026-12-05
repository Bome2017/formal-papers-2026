module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marko Lela, "The Born Rule as the Unique
   Refinement-Stable Induced Weight on Robust Record Sectors", arXiv:2603.24619 (v1),
   https://arxiv.org/abs/2603.24619. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FunctionalEquation.QuadraticCauchy
public import Papers.arxiv_2603_24619.ProfileReduction

/-!
# Main Uniqueness Theorem and Born Rule Realization

This module formalizes Section 5 of Marko Lela, *"The Born Rule as the Unique Refinement-Stable
Induced Weight on Robust Record Sectors"* (`arXiv:2603.24619v1`).

## Main declarations

- `cauchy_nonneg_additive` and `cauchy_nonneg_additive_nnreal`: Linearity of non-negative additive
  functions on `[0, ∞)` and `NNReal`.
- `RecordLayer.eq_const_mul_norm_sq_of_refinementStable`: Quadratic uniqueness for any
  non-negative, refinement-stable, binary-profile-invariant sector weight on a binary-saturated
  admissible Hilbert record layer.
- `RecordLayer.inducedWeight_eq_const_mul_norm_sq`: Structural uniqueness of the induced record
  weight `L.inducedWeight Ψ R = c * ‖projectedComponent R Ψ‖ ^ 2` under internal equivalence and
  admissible binary saturation.
- `RecordLayer.const_unique_of_nondegenerate`: Uniqueness of the proportionality constant `c` on
  any non-degenerate admissible Hilbert record layer.
- `dense_saturation_quadratic`, `dense_saturation_quadratic_of_subset_closure`,
  `dense_saturation_quadratic_nnreal`, and
  `RecordLayer.inducedWeight_eq_const_mul_norm_sq_of_dense_saturation`: Quadratic uniqueness under
  continuity of the norm profile and dense admissible saturation.
- `RecordLayer.valuation_biUnion_of_pairwiseDisjoint`,
  `RecordLayer.born_rule_of_sum_norm_sq_eq_one`, `RecordLayer.born_rule_of_normalized`, and
  `RecordLayer.born_rule_of_normalized_bundle`: Finite partition additivity of the extensive bundle
  valuation and realization of the standard Born rule `W_Ψ(S) = ‖Π_S Ψ‖ ^ 2` (`c = 1`) under
  normalization on a complete orthogonal family of robust record sectors.

## Source correspondence

- `\label{lem:cauchy}`: `cauchy_nonneg_additive` and `cauchy_nonneg_additive_nnreal`
- `\label{thm:quadratic-uniqueness}`: `RecordLayer.eq_const_mul_norm_sq_of_refinementStable`,
  `RecordLayer.inducedWeight_eq_const_mul_norm_sq`, and `RecordLayer.const_unique_of_nondegenerate`
- `\label{prop:dense-saturation}`: `dense_saturation_quadratic`,
  `dense_saturation_quadratic_of_subset_closure`, `dense_saturation_quadratic_nnreal`, and
  `RecordLayer.inducedWeight_eq_const_mul_norm_sq_of_dense_saturation`
- `\label{cor:normalized-quadratic-weight}`: `RecordLayer.valuation_biUnion_of_pairwiseDisjoint`,
  `RecordLayer.born_rule_of_sum_norm_sq_eq_one`, `RecordLayer.born_rule_of_normalized`, and
  `RecordLayer.born_rule_of_normalized_bundle`
-/

public section

namespace Papers.arxiv_2603_24619

section CauchyOnNonneg

/-- Every non-negative additive function `f : ℝ → ℝ` on `[0, ∞)` has the linear form
`f x = c * x` on `[0, ∞)` for some `c ≥ 0`. -/
theorem cauchy_nonneg_additive {f : ℝ → ℝ}
    (hf_nonneg : ∀ u : ℝ, 0 ≤ u → 0 ≤ f u)
    (hf_add : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → f (u + v) = f u + f v) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ x : ℝ, 0 ≤ x → f x = c * x :=
  Real.exists_nonneg_mul_eq_of_add_on_nonneg hf_nonneg hf_add

/-- Every additive function `f : NNReal → NNReal` has the linear form `f x = c * x` for some
`c : NNReal`. -/
theorem cauchy_nonneg_additive_nnreal {f : NNReal → NNReal}
    (hf_add : ∀ u v : NNReal, f (u + v) = f u + f v) :
    ∃ c : NNReal, ∀ x : NNReal, f x = c * x :=
  NNReal.exists_mul_eq_of_add hf_add

end CauchyOnNonneg

section QuadraticUniqueness

variable {𝕜 H Ω : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
  [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- Any non-negative, refinement-stable, binary-profile-invariant sector weight `W` on a
binary-saturated admissible Hilbert record layer `L` has the quadratic form
`W Ψ R = c * ‖projectedComponent R Ψ‖ ^ 2` for some constant `c ≥ 0`. -/
theorem RecordLayer.eq_const_mul_norm_sq_of_refinementStable
    (L : RecordLayer 𝕜 H Ω) (hSat : L.IsBinarySaturated)
    (W : H → ClosedSubmodule 𝕜 H → ℝ)
    (hW_nonneg : ∀ ⦃Ψ : H⦄, Ψ ∈ L.states → ∀ ⦃R : ClosedSubmodule 𝕜 H⦄,
      L.IsRobustSector R → 0 ≤ W Ψ R)
    (hW_stab : ∀ ⦃Ψ : H⦄, Ψ ∈ L.states → ∀ ⦃R R₁ R₂ : ClosedSubmodule 𝕜 H⦄,
      L.IsRobustSector R → L.IsAdmissibleRefinement Ψ R R₁ R₂ →
      W Ψ R = W Ψ R₁ + W Ψ R₂)
    (hW_eq : ∀ ⦃Ψ Ψ' : H⦄, Ψ ∈ L.states → Ψ' ∈ L.states →
      ∀ ⦃R R' : ClosedSubmodule 𝕜 H⦄, L.IsRobustSector R → L.IsRobustSector R' →
      L.BinaryRefinementEquiv Ψ R Ψ' R' → W Ψ R = W Ψ' R') :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ ⦃Ψ : H⦄, Ψ ∈ L.states →
      ∀ ⦃R : ClosedSubmodule 𝕜 H⦄, L.IsRobustSector R →
        W Ψ R = c * ‖projectedComponent R Ψ‖ ^ 2 := by
  classical
  let g : ℝ → ℝ := fun r ↦
    if h : ∃ Ψ : H, ∃ R : ClosedSubmodule 𝕜 H,
        Ψ ∈ L.states ∧ L.IsRobustSector R ∧ ‖projectedComponent R Ψ‖ = r then
      W h.choose h.choose_spec.choose
    else 0
  have hg_nonneg : ∀ r : ℝ, 0 ≤ r → 0 ≤ g r := by
    intro r _
    dsimp [g]
    split_ifs with h
    · exact hW_nonneg h.choose_spec.choose_spec.1 h.choose_spec.choose_spec.2.1
    · exact le_rfl
  have hg_rep : ∀ ⦃Ψ : H⦄, Ψ ∈ L.states → ∀ ⦃R : ClosedSubmodule 𝕜 H⦄,
      L.IsRobustSector R → W Ψ R = g ‖projectedComponent R Ψ‖ := by
    intro Ψ hΨ R hR
    have h : ∃ Ψ' : H, ∃ R' : ClosedSubmodule 𝕜 H,
        Ψ' ∈ L.states ∧ L.IsRobustSector R' ∧
          ‖projectedComponent R' Ψ'‖ = ‖projectedComponent R Ψ‖ :=
      ⟨Ψ, R, hΨ, hR, rfl⟩
    dsimp [g]
    split_ifs
    have hΨ' := h.choose_spec.choose_spec.1
    have hR' := h.choose_spec.choose_spec.2.1
    have hNorm := h.choose_spec.choose_spec.2.2
    exact hW_eq hΨ hΨ' hR hR'
      ((L.binaryRefinementEquiv_iff_norm_eq hSat hΨ hΨ' hR hR').2 hNorm.symm)
  have hg_pyth : ∀ r₁ r₂ : ℝ, 0 ≤ r₁ → 0 ≤ r₂ →
      g √(r₁ ^ 2 + r₂ ^ 2) = g r₁ + g r₂ := by
    intro r₁ r₂ hr₁ hr₂
    have hSat' := (L.isBinarySaturated_iff).mp hSat
    by_cases hNondeg : ∃ Ψ₀ ∈ L.states, ∃ R₀ : ClosedSubmodule 𝕜 H,
        L.IsRobustSector R₀ ∧ projectedComponent R₀ Ψ₀ ≠ 0
    · have hMem : √(r₁ ^ 2 + r₂ ^ 2) ∈ L.realizedNormSet := by
        rw [L.realizedNormSet_eq_Ici hNondeg, Set.mem_Ici]
        exact Real.sqrt_nonneg _
      obtain ⟨Ψ, hΨ, R, hR, hNorm⟩ := (L.mem_realizedNormSet_iff _).1 hMem
      have hSq : r₁ ^ 2 + r₂ ^ 2 = ‖projectedComponent R Ψ‖ ^ 2 := by
        rw [hNorm, Real.sq_sqrt (by positivity)]
      obtain ⟨R₁, R₂, hRef, h₁, h₂⟩ := hSat' hΨ hR hr₁ hr₂ hSq
      rw [← hNorm, ← hg_rep hΨ hR, hW_stab hΨ hR hRef,
        hg_rep hΨ hRef.isRobustSector_left, hg_rep hΨ hRef.isRobustSector_right, h₁, h₂]
    · push Not at hNondeg
      have hg_zero : ∀ x : ℝ, g x = 0 := by
        intro x
        dsimp [g]
        split_ifs with h
        · set Ψ := h.choose
          set R := h.choose_spec.choose
          have hΨ : Ψ ∈ L.states := h.choose_spec.choose_spec.1
          have hR : L.IsRobustSector R := h.choose_spec.choose_spec.2.1
          have hProj : projectedComponent R Ψ = 0 := hNondeg Ψ hΨ R hR
          have hSq : (0 : ℝ) ^ 2 + (0 : ℝ) ^ 2 = ‖projectedComponent R Ψ‖ ^ 2 := by
            simp [hProj]
          obtain ⟨R₁, R₂, hRef, h₁, h₂⟩ := hSat' hΨ hR le_rfl le_rfl hSq
          have hW : W Ψ R = g 0 := by simpa [hProj] using hg_rep hΨ hR
          have hW₁ : W Ψ R₁ = g 0 := by simpa [h₁] using hg_rep hΨ hRef.isRobustSector_left
          have hW₂ : W Ψ R₂ = g 0 := by simpa [h₂] using hg_rep hΨ hRef.isRobustSector_right
          have hAdd := hW_stab hΨ hR hRef
          rw [hW, hW₁, hW₂] at hAdd
          have hg0 : g 0 = 0 := by linarith
          exact hW.trans hg0
        · rfl
      rw [hg_zero _, hg_zero r₁, hg_zero r₂, add_zero]
  obtain ⟨c, hc, hgc⟩ := Real.exists_nonneg_mul_sq_of_pythagorean_add hg_nonneg hg_pyth
  exact ⟨c, hc, fun Ψ hΨ R hR ↦ (hg_rep hΨ hR).trans (hgc _ (norm_nonneg _))⟩

/-- Main structural uniqueness theorem: under internal equivalence and admissible binary
saturation, the induced record weight on any admissible Hilbert record layer has the quadratic
form `L.inducedWeight Ψ R = c * ‖projectedComponent R Ψ‖ ^ 2` for some constant `c ≥ 0`. -/
theorem RecordLayer.inducedWeight_eq_const_mul_norm_sq (L : RecordLayer 𝕜 H Ω)
    (hEq : L.HasInternalEquivalence) (hSat : L.IsBinarySaturated) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ ⦃Ψ : H⦄, Ψ ∈ L.states →
      ∀ ⦃R : ClosedSubmodule 𝕜 H⦄, L.IsRobustSector R →
        L.inducedWeight Ψ R = c * ‖projectedComponent R Ψ‖ ^ 2 :=
  L.eq_const_mul_norm_sq_of_refinementStable hSat L.inducedWeight
    (fun _ hΨ _ hR ↦ L.inducedWeight_nonneg hΨ hR)
    (fun _ hΨ _ _ _ hR hRef ↦ L.inducedWeight_add_of_isAdmissibleRefinement hΨ hR hRef)
    ((L.hasInternalEquivalence_iff).mp hEq)

/-- On any non-degenerate admissible Hilbert record layer, the proportionality constant `c` in
the quadratic representation `L.inducedWeight Ψ R = c * ‖projectedComponent R Ψ‖ ^ 2` is
uniquely determined. -/
theorem RecordLayer.const_unique_of_nondegenerate (L : RecordLayer 𝕜 H Ω)
    (hNondeg : ∃ Ψ₀ ∈ L.states, ∃ R₀ : ClosedSubmodule 𝕜 H,
      L.IsRobustSector R₀ ∧ projectedComponent R₀ Ψ₀ ≠ 0)
    {c₁ c₂ : ℝ}
    (hc₁ : ∀ ⦃Ψ : H⦄, Ψ ∈ L.states → ∀ ⦃R : ClosedSubmodule 𝕜 H⦄,
      L.IsRobustSector R → L.inducedWeight Ψ R = c₁ * ‖projectedComponent R Ψ‖ ^ 2)
    (hc₂ : ∀ ⦃Ψ : H⦄, Ψ ∈ L.states → ∀ ⦃R : ClosedSubmodule 𝕜 H⦄,
      L.IsRobustSector R → L.inducedWeight Ψ R = c₂ * ‖projectedComponent R Ψ‖ ^ 2) :
    c₁ = c₂ := by
  obtain ⟨Ψ₀, hΨ₀, R₀, hR₀, hProj⟩ := hNondeg
  have hSqNe : ‖projectedComponent R₀ Ψ₀‖ ^ 2 ≠ 0 :=
    pow_ne_zero 2 (norm_ne_zero_iff.mpr hProj)
  exact mul_right_cancel₀ hSqNe ((hc₁ hΨ₀ hR₀).symm.trans (hc₂ hΨ₀ hR₀))

end QuadraticUniqueness

section DenseSaturation

/-- If `g : ℝ → ℝ` is non-negative and continuous on `[0, ∞)` and for every `s ≥ 0` there exists
a dense subset `A ⊆ [0, s]` (as a subtype) on which `g s = g t + g √(s ^ 2 - t ^ 2)`, then
`g r = c * r ^ 2` on `[0, ∞)` for some `c ≥ 0`. -/
theorem dense_saturation_quadratic {g : ℝ → ℝ}
    (hg_nonneg : ∀ r : ℝ, 0 ≤ r → 0 ≤ g r)
    (hg_cont : ContinuousOn g (Set.Ici 0))
    (hg_dense : ∀ s : ℝ, 0 ≤ s → ∃ A : Set (Set.Icc 0 s), Dense A ∧
      ∀ t ∈ A, g s = g t + g √(s ^ 2 - (t : ℝ) ^ 2)) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ r : ℝ, 0 ≤ r → g r = c * r ^ 2 := by
  refine Real.exists_nonneg_mul_sq_of_dense_pythagorean_add hg_nonneg hg_cont ?_
  intro s hs
  obtain ⟨A, hA_dense, hA_eq⟩ := hg_dense s hs
  refine ⟨Subtype.val '' A, Subtype.coe_image_subset (Set.Icc 0 s) A, ?_, ?_⟩
  · intro x hx
    exact image_closure_subset_closure_image continuous_subtype_val
      ⟨⟨x, hx⟩, hA_dense _, rfl⟩
  · rintro t ⟨⟨t, ht_mem⟩, htA, rfl⟩
    exact hA_eq ⟨t, ht_mem⟩ htA

/-- Closure-inclusion formulation of quadratic rigidity under continuity on `[0, ∞)` and dense
Pythagorean splits on `A ⊆ [0, s]`. -/
theorem dense_saturation_quadratic_of_subset_closure {g : ℝ → ℝ}
    (hg_nonneg : ∀ r : ℝ, 0 ≤ r → 0 ≤ g r)
    (hg_cont : ContinuousOn g (Set.Ici 0))
    (hg_dense : ∀ s : ℝ, 0 ≤ s → ∃ A : Set ℝ, A ⊆ Set.Icc 0 s ∧ Set.Icc 0 s ⊆ closure A ∧
      ∀ t ∈ A, g s = g t + g √(s ^ 2 - t ^ 2)) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ r : ℝ, 0 ≤ r → g r = c * r ^ 2 :=
  Real.exists_nonneg_mul_sq_of_dense_pythagorean_add hg_nonneg hg_cont hg_dense

/-- Non-negative real (`NNReal`) formulation of quadratic rigidity under continuity and dense
Pythagorean splits. -/
theorem dense_saturation_quadratic_nnreal {g : NNReal → NNReal}
    (hg_cont : Continuous g)
    (hg_dense : ∀ s : NNReal, ∃ A : Set NNReal, A ⊆ Set.Icc 0 s ∧ Set.Icc 0 s ⊆ closure A ∧
      ∀ t ∈ A, g s = g t + g ⟨√((s : ℝ) ^ 2 - (t : ℝ) ^ 2), Real.sqrt_nonneg _⟩) :
    ∃ c : NNReal, ∀ r : NNReal, g r = c * r ^ 2 :=
  NNReal.exists_mul_sq_of_dense_pythagorean_add hg_cont hg_dense

variable {𝕜 H Ω : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
  [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- Dense-saturation uniqueness on a non-degenerate admissible Hilbert record layer: if the
induced weight factors through a continuous profile `g` on `[0, ∞)` and admissible binary
refinement norms are dense in `[0, ‖projectedComponent R Ψ‖]` for every `(Ψ, R)`, then
`L.inducedWeight Ψ R = c * ‖projectedComponent R Ψ‖ ^ 2` for some `c ≥ 0`. -/
theorem RecordLayer.inducedWeight_eq_const_mul_norm_sq_of_dense_saturation
    (L : RecordLayer 𝕜 H Ω)
    (hNondeg : ∃ Ψ₀ ∈ L.states, ∃ R₀ : ClosedSubmodule 𝕜 H,
      L.IsRobustSector R₀ ∧ projectedComponent R₀ Ψ₀ ≠ 0)
    {g : ℝ → ℝ} (hg_cont : ContinuousOn g (Set.Ici 0))
    (hg_rep : ∀ ⦃Ψ : H⦄, Ψ ∈ L.states → ∀ ⦃R : ClosedSubmodule 𝕜 H⦄,
      L.IsRobustSector R → L.inducedWeight Ψ R = g ‖projectedComponent R Ψ‖)
    (hDenseSat : ∀ ⦃Ψ : H⦄, Ψ ∈ L.states → ∀ ⦃R : ClosedSubmodule 𝕜 H⦄,
      L.IsRobustSector R →
      Set.Icc 0 ‖projectedComponent R Ψ‖ ⊆
        closure { r₁ : ℝ | ∃ R₁ R₂ : ClosedSubmodule 𝕜 H,
          L.IsAdmissibleRefinement Ψ R R₁ R₂ ∧ ‖projectedComponent R₁ Ψ‖ = r₁ }) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ ⦃Ψ : H⦄, Ψ ∈ L.states →
      ∀ ⦃R : ClosedSubmodule 𝕜 H⦄, L.IsRobustSector R →
        L.inducedWeight Ψ R = c * ‖projectedComponent R Ψ‖ ^ 2 := by
  have hg_nonneg : ∀ r : ℝ, 0 ≤ r → 0 ≤ g r := by
    intro r hr
    have hMem : r ∈ L.realizedNormSet := by
      rw [L.realizedNormSet_eq_Ici hNondeg, Set.mem_Ici]
      exact hr
    obtain ⟨Ψ, hΨ, R, hR, hNorm⟩ := (L.mem_realizedNormSet_iff r).1 hMem
    rw [← hNorm, ← hg_rep hΨ hR]
    exact L.inducedWeight_nonneg hΨ hR
  have hg_dense : ∀ s : ℝ, 0 ≤ s → ∃ A : Set ℝ, A ⊆ Set.Icc 0 s ∧ Set.Icc 0 s ⊆ closure A ∧
      ∀ t ∈ A, g s = g t + g √(s ^ 2 - t ^ 2) := by
    intro s hs
    have hMem : s ∈ L.realizedNormSet := by
      rw [L.realizedNormSet_eq_Ici hNondeg, Set.mem_Ici]
      exact hs
    obtain ⟨Ψ, hΨ, R, hR, hNorm⟩ := (L.mem_realizedNormSet_iff s).1 hMem
    refine ⟨{ r₁ : ℝ | ∃ R₁ R₂ : ClosedSubmodule 𝕜 H,
      L.IsAdmissibleRefinement Ψ R R₁ R₂ ∧ ‖projectedComponent R₁ Ψ‖ = r₁ }, ?_, ?_, ?_⟩
    · rintro t ⟨R₁, R₂, hRef, rfl⟩
      refine ⟨norm_nonneg _, ?_⟩
      have hSq := norm_sq_projectedComponent_of_isAdmissibleRefinement L hRef
      have hLeSq : ‖projectedComponent R₁ Ψ‖ ^ 2 ≤ s ^ 2 := by
        rw [← hNorm, hSq]
        exact le_add_of_nonneg_right (sq_nonneg _)
      exact (sq_le_sq₀ (norm_nonneg _) hs).mp hLeSq
    · simpa [hNorm] using hDenseSat hΨ hR
    · rintro t ⟨R₁, R₂, hRef, ht⟩
      have hSq := norm_sq_projectedComponent_of_isAdmissibleRefinement L hRef
      have hR₂_sq : ‖projectedComponent R₂ Ψ‖ ^ 2 = s ^ 2 - t ^ 2 := by
        rw [← hNorm, ← ht, hSq]
        ring
      have hR₂ : ‖projectedComponent R₂ Ψ‖ = √(s ^ 2 - t ^ 2) := by
        rw [← hR₂_sq, Real.sqrt_sq (norm_nonneg _)]
      have hAdd := L.inducedWeight_add_of_isAdmissibleRefinement hΨ hR hRef
      rw [hg_rep hΨ hR, hg_rep hΨ hRef.isRobustSector_left,
        hg_rep hΨ hRef.isRobustSector_right, hNorm, ht, hR₂] at hAdd
      exact hAdd
  obtain ⟨c, hc, hgc⟩ :=
    dense_saturation_quadratic_of_subset_closure hg_nonneg hg_cont hg_dense
  exact ⟨c, hc, fun Ψ hΨ R hR ↦ (hg_rep hΨ hR).trans (hgc _ (norm_nonneg _))⟩

end DenseSaturation

section BornRuleRealization

variable {𝕜 H Ω : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
  [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- Finite additivity of the extensive bundle valuation across a finite family of pairwise
disjoint continuation bundles whose sub-unions remain admissible. -/
theorem RecordLayer.valuation_biUnion_of_pairwiseDisjoint (L : RecordLayer 𝕜 H Ω)
    {Ψ : H} (hΨ : Ψ ∈ L.states) {ι : Type*} (s : Finset ι)
    (R : ι → ClosedSubmodule 𝕜 H) (hR : ∀ i ∈ s, L.IsRobustSector (R i))
    (hDisj : Pairwise fun i j ↦ Disjoint (L.bundle Ψ (R i)) (L.bundle Ψ (R j)))
    (hUnionMem : ∀ t ⊆ s, (⋃ i ∈ t, L.bundle Ψ (R i)) ∈ L.admissibleBundles) :
    L.valuation (⋃ i ∈ s, L.bundle Ψ (R i)) = ∑ i ∈ s, L.inducedWeight Ψ (R i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hEmptyMem : (∅ : Set Ω) ∈ L.admissibleBundles := by
      simpa using hUnionMem ∅ (Finset.empty_subset _)
    have hAdd := L.valuation_union hEmptyMem hEmptyMem
      (by simpa using hEmptyMem) (Set.disjoint_empty (∅ : Set Ω))
    rw [Set.empty_union] at hAdd
    have hVal : L.valuation (∅ : Set Ω) = 0 := by linarith
    simpa using hVal
  | insert a s ha ih =>
    have hRa : L.IsRobustSector (R a) := hR a (Finset.mem_insert_self a s)
    have hRs : ∀ i ∈ s, L.IsRobustSector (R i) :=
      fun i hi ↦ hR i (Finset.mem_insert_of_mem hi)
    have hUnionMem_s : ∀ t ⊆ s, (⋃ i ∈ t, L.bundle Ψ (R i)) ∈ L.admissibleBundles :=
      fun t ht ↦ hUnionMem t (ht.trans (Finset.subset_insert a s))
    have hEqUnion : (⋃ i ∈ insert a s, L.bundle Ψ (R i)) =
        L.bundle Ψ (R a) ∪ (⋃ i ∈ s, L.bundle Ψ (R i)) :=
      Finset.set_biUnion_insert a s (fun i ↦ L.bundle Ψ (R i))
    have hBa : L.bundle Ψ (R a) ∈ L.admissibleBundles := L.bundle_mem hΨ hRa
    have hBs : (⋃ i ∈ s, L.bundle Ψ (R i)) ∈ L.admissibleBundles :=
      hUnionMem_s s Finset.Subset.rfl
    have hBab : L.bundle Ψ (R a) ∪ (⋃ i ∈ s, L.bundle Ψ (R i)) ∈ L.admissibleBundles := by
      rw [← hEqUnion]
      exact hUnionMem (insert a s) Finset.Subset.rfl
    have hDisj_as : Disjoint (L.bundle Ψ (R a)) (⋃ i ∈ s, L.bundle Ψ (R i)) := by
      rw [Set.disjoint_iUnion₂_right]
      intro i hi
      exact hDisj (ne_of_mem_of_not_mem hi ha).symm
    rw [hEqUnion, L.valuation_union hBa hBs hBab hDisj_as,
      ih hRs hUnionMem_s, Finset.sum_insert ha, RecordLayer.inducedWeight_def]

/-- Born assignment from squared-norm normalization: if a finite family of robust record sectors
has squared projected norms summing to `1` and induced weights summing to `1` for some state
`Ψ₀ ∈ L.states`, then `L.inducedWeight Ψ S = ‖projectedComponent S Ψ‖ ^ 2` for all `Ψ` and `S`. -/
theorem RecordLayer.born_rule_of_sum_norm_sq_eq_one (L : RecordLayer 𝕜 H Ω)
    (hEq : L.HasInternalEquivalence) (hSat : L.IsBinarySaturated)
    {Ψ₀ : H} (hΨ₀ : Ψ₀ ∈ L.states)
    {ι : Type*} [Fintype ι] (R : ι → ClosedSubmodule 𝕜 H)
    (hR : ∀ i : ι, L.IsRobustSector (R i))
    (hSumSq : ∑ i : ι, ‖projectedComponent (R i) Ψ₀‖ ^ 2 = 1)
    (hTot : ∑ i : ι, L.inducedWeight Ψ₀ (R i) = 1) :
    ∀ ⦃Ψ : H⦄, Ψ ∈ L.states → ∀ ⦃S : ClosedSubmodule 𝕜 H⦄, L.IsRobustSector S →
      L.inducedWeight Ψ S = ‖projectedComponent S Ψ‖ ^ 2 := by
  obtain ⟨c, _, hc⟩ := L.inducedWeight_eq_const_mul_norm_sq hEq hSat
  have hc_one : c = 1 := by
    have hSum : ∑ i : ι, L.inducedWeight Ψ₀ (R i) =
        c * ∑ i : ι, ‖projectedComponent (R i) Ψ₀‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ hc hΨ₀ (hR i)
    rw [hTot, hSumSq, mul_one] at hSum
    exact hSum.symm
  intro Ψ hΨ S hS
  rw [hc hΨ hS, hc_one, one_mul]

/-- Born assignment as normalized realization: under internal equivalence and admissible binary
saturation, if a unit-norm state `Ψ₀ ∈ L.states` and a complete pairwise orthogonal family of
robust record sectors carry total induced weight `1`, then `L.inducedWeight Ψ S` equals
`‖projectedComponent S Ψ‖ ^ 2` for every state `Ψ ∈ L.states` and robust record sector `S`. -/
theorem RecordLayer.born_rule_of_normalized (L : RecordLayer 𝕜 H Ω)
    (hEq : L.HasInternalEquivalence) (hSat : L.IsBinarySaturated)
    {Ψ₀ : H} (hΨ₀ : Ψ₀ ∈ L.states) (hNorm : ‖Ψ₀‖ = 1)
    {ι : Type*} [Fintype ι] (R : ι → ClosedSubmodule 𝕜 H)
    (hR : ∀ i : ι, L.IsRobustSector (R i))
    (hOrtho : Pairwise fun i j ↦ (R i : Submodule 𝕜 H) ⟂ (R j : Submodule 𝕜 H))
    (hTop : (⨆ i : ι, R i) = ⊤)
    (hTot : ∑ i : ι, L.inducedWeight Ψ₀ (R i) = 1) :
    ∀ ⦃Ψ : H⦄, Ψ ∈ L.states → ∀ ⦃S : ClosedSubmodule 𝕜 H⦄, L.IsRobustSector S →
      L.inducedWeight Ψ S = ‖projectedComponent S Ψ‖ ^ 2 := by
  have hSumSq : ∑ i : ι, ‖projectedComponent (R i) Ψ₀‖ ^ 2 = 1 := by
    rw [norm_sq_projectedComponent_univ_of_iSup_eq_top R hOrtho hTop Ψ₀, hNorm, one_pow]
  exact L.born_rule_of_sum_norm_sq_eq_one hEq hSat hΨ₀ R hR hSumSq hTot

/-- Bundle-valuation form of the Born assignment: when the total admissible continuation bundle
`⋃ i, L.bundle Ψ₀ (R i)` of a complete pairwise orthogonal family of robust record sectors has
extensive bundle valuation `1` for a unit-norm state `Ψ₀ ∈ L.states`, the induced weight equals
`‖projectedComponent S Ψ‖ ^ 2` for every `Ψ ∈ L.states` and robust record sector `S`. -/
theorem RecordLayer.born_rule_of_normalized_bundle (L : RecordLayer 𝕜 H Ω)
    (hEq : L.HasInternalEquivalence) (hSat : L.IsBinarySaturated)
    {Ψ₀ : H} (hΨ₀ : Ψ₀ ∈ L.states) (hNorm : ‖Ψ₀‖ = 1)
    {ι : Type*} [Finite ι] (R : ι → ClosedSubmodule 𝕜 H)
    (hR : ∀ i : ι, L.IsRobustSector (R i))
    (hOrtho : Pairwise fun i j ↦ (R i : Submodule 𝕜 H) ⟂ (R j : Submodule 𝕜 H))
    (hTop : (⨆ i : ι, R i) = ⊤)
    (hDisj : Pairwise fun i j ↦ Disjoint (L.bundle Ψ₀ (R i)) (L.bundle Ψ₀ (R j)))
    (hUnionMem : ∀ t : Finset ι, (⋃ i ∈ t, L.bundle Ψ₀ (R i)) ∈ L.admissibleBundles)
    (hTot : L.valuation (⋃ i : ι, L.bundle Ψ₀ (R i)) = 1) :
    ∀ ⦃Ψ : H⦄, Ψ ∈ L.states → ∀ ⦃S : ClosedSubmodule 𝕜 H⦄, L.IsRobustSector S →
      L.inducedWeight Ψ S = ‖projectedComponent S Ψ‖ ^ 2 := by
  cases nonempty_fintype ι
  have hSumTot : ∑ i : ι, L.inducedWeight Ψ₀ (R i) = 1 := by
    have hEqUnion : (⋃ i : ι, L.bundle Ψ₀ (R i)) =
        (⋃ i ∈ (Finset.univ : Finset ι), L.bundle Ψ₀ (R i)) := by
      simp
    have hVal := L.valuation_biUnion_of_pairwiseDisjoint hΨ₀ Finset.univ R
      (fun i _ ↦ hR i) hDisj (fun t _ ↦ hUnionMem t)
    rw [← hEqUnion, hTot] at hVal
    exact hVal.symm
  exact L.born_rule_of_normalized hEq hSat hΨ₀ hNorm R hR hOrtho hTop hSumTot

end BornRuleRealization

end Papers.arxiv_2603_24619
