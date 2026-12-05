module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Elbau, Noemi Naujoks, "Invertibility
   of the Fourier diffraction relation in raster scan diffraction tomography", arXiv:2602.17344,
   https://arxiv.org/abs/2602.17344, DOI: https://doi.org/10.1088/1361-6420/aea594. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Papers.arxiv_2602_17344.Defs

/-!
# Two-Dimensional Coupling Graph and Intersection Structure

Structural classification of connected components of the two-dimensional coupling graph on
`regionYTwo k₀ ω ν`, together with the intersection characterization of `regionYOne k₀ ω ν`
and `regionYTwo k₀ ω ν`.

## Main declarations

* `couplingGraph_adj_iff`: simplified adjacency criterion for `couplingGraph` when `‖ν‖ = 1`.
* `two_dim_sphere_diff_eq_cases`: uniqueness up to antipodal swap for pairs on a circle in `Euc 2`
  with prescribed nonzero difference.
* `couplingSet_two_eq`: explicit formula for the two-dimensional coupling set `F_y` (`y = η - σ`,
  `η ≠ σ`).
* `nondegYTwo_quadruple_ne_zero`, `nondegYTwo_quadruple_pairwise_ne`,
  `mem_nondegYTwo_of_mem_component`, `mem_quadruple_of_reachable`: nonvanishing, pairwise
  distinctness, and component invariance on `nondegYTwo`.
* `IsOneEdgeComponent`, `IsTwoEdgeComponent`, `IsThreeEdgeComponent`, `IsFourEdgeComponent`,
  `connectedComponent_classification_of_mem_nondegYTwo`,
  `connectedComponent_cases_mutually_exclusive`: four-case classification and mutual exclusivity
  for connected components meeting `nondegYTwo`.
* `inter_translate_hemisphere_two`: intersection of two translated upper semicircles in `Euc 2`.
* `regionYOne_inter_regionYTwo_sdiff_zero`, `regionYOne_inter_regionYTwo_eq`: characterization of
  `regionYOne ∩ regionYTwo` in two dimensions.
* `component_inter_regionYOne_eq`: characterization of connected components meeting both
  `nondegYTwo` and `regionYOne`.

## Source correspondence

`coupling.tex` (Section 3.1) and `uniqueness.tex` (Section 6.1):
* `\label{lem:By2}`: `couplingSet_two_eq`.
* `\label{lem:distPts}`: `nondegYTwo_quadruple_ne_zero`, `nondegYTwo_quadruple_pairwise_ne`.
* `\label{lem:Zhk}`: `connectedComponent_classification_of_mem_nondegYTwo`,
  `connectedComponent_cases_mutually_exclusive`.
* `\label{lem:int_circles}`: `inter_translate_hemisphere_two`.
* `\label{lem:intY}`: `regionYOne_inter_regionYTwo_sdiff_zero`, `regionYOne_inter_regionYTwo_eq`.
* `\label{prop:vertexY1}`: `component_inter_regionYOne_eq`.

-/

@[expose] public section

open scoped EuclideanSpace InnerProductSpace RealInnerProductSpace Pointwise

namespace Papers.arxiv_2602_17344

/-! ### Coupling set symmetry, graph adjacency, and circle pairs -/

private lemma mem_couplingSet_symm_two {d : ℕ} {k₀ : ℝ} {ω ν y z : Euc d} (hν : ‖ν‖ = 1) :
    z ∈ couplingSet k₀ ω ν y ↔ y ∈ couplingSet k₀ ω ν z := by
  constructor <;> rintro ⟨η, hη, σ, hσ, rfl, rfl⟩ <;>
    refine ⟨η, hη, householderReflect ν σ, (householderReflect_mem_sigmaTwo_iff hν).2 hσ, rfl, ?_⟩
  · rw [householderReflect_householderReflect hν]
  · rw [householderReflect_householderReflect hν]

/-- When `‖ν‖ = 1`, adjacency in `couplingGraph k₀ ω ν` simplifies to `u.1 ≠ v.1` together with
`v.1 ∈ couplingSet k₀ ω ν u.1`. -/
theorem couplingGraph_adj_iff {k₀ : ℝ} {ω ν : Euc 2} (hν : ‖ν‖ = 1)
    {u v : regionYTwo k₀ ω ν} :
    (couplingGraph k₀ ω ν).Adj u v ↔ u.1 ≠ v.1 ∧ v.1 ∈ couplingSet k₀ ω ν u.1 := by
  rw [couplingGraph_adj_iff_symm, mem_couplingSet_symm_two hν, or_self]

private lemma eq_pairs_of_add_eq_add_and_sub_eq_sub {a b c d : Euc 2}
    (hadd : a + b = c + d) (hsub : a - b = c - d) : a = c ∧ b = d := by
  constructor <;> apply smul_right_injective (Euc 2) (by norm_num : (2 : ℝ) ≠ 0)
  · calc
      (2 : ℝ) • a = (a + b) + (a - b) := by module
      _ = (c + d) + (c - d) := by rw [hadd, hsub]
      _ = (2 : ℝ) • c := by module
  · calc
      (2 : ℝ) • b = (a + b) - (a - b) := by module
      _ = (c + d) - (c - d) := by rw [hadd, hsub]
      _ = (2 : ℝ) • d := by module

/-- Two pairs `(η, σ)` and `(η', σ')` on the circle of radius `k₀` in `Euc 2` with the same
nonzero difference `η - σ = η' - σ'` coincide up to negating and swapping (`η' = -σ ∧ σ' = -η`). -/
theorem two_dim_sphere_diff_eq_cases {k₀ : ℝ} {y η σ η' σ' : Euc 2}
    (hy : y ≠ 0) (hη : ‖η‖ = k₀) (hσ : ‖σ‖ = k₀) (hη' : ‖η'‖ = k₀) (hσ' : ‖σ'‖ = k₀)
    (hdiff : η - σ = y) (hdiff' : η' - σ' = y) :
    (η' = η ∧ σ' = σ) ∨ (η' = -σ ∧ σ' = -η) := by
  have hnorm : ‖η' + σ'‖ = ‖η + σ‖ := by
    have hsq1 : ‖η + σ‖ ^ 2 + ‖η - σ‖ ^ 2 = 2 * (‖η‖ ^ 2 + ‖σ‖ ^ 2) :=
      parallelogram_law_with_norm ℝ η σ
    have hsq2 : ‖η' + σ'‖ ^ 2 + ‖η' - σ'‖ ^ 2 = 2 * (‖η'‖ ^ 2 + ‖σ'‖ ^ 2) :=
      parallelogram_law_with_norm ℝ η' σ'
    rw [hη, hσ, hdiff] at hsq1
    rw [hη', hσ', hdiff'] at hsq2
    have hsq_eq : ‖η' + σ'‖ ^ 2 = ‖η + σ‖ ^ 2 := by linarith
    nlinarith [norm_nonneg (η' + σ'), norm_nonneg (η + σ)]
  by_cases hs : η + σ = 0
  · have hs' : η' + σ' = 0 := by rw [hs, norm_zero, norm_eq_zero] at hnorm; exact hnorm
    exact Or.inl (eq_pairs_of_add_eq_add_and_sub_eq_sub (hs'.trans hs.symm)
      (hdiff'.trans hdiff.symm))
  · have horth1 : ⟪y, η + σ⟫_ℝ = 0 := by
      rw [← hdiff, inner_sub_left, inner_add_right, inner_add_right, real_inner_self_eq_norm_sq,
        real_inner_self_eq_norm_sq, real_inner_comm σ η, hη, hσ]
      ring
    have horth2 : ⟪y, η' + σ'⟫_ℝ = 0 := by
      rw [← hdiff', inner_sub_left, inner_add_right, inner_add_right, real_inner_self_eq_norm_sq,
        real_inner_self_eq_norm_sq, real_inner_comm σ' η', hη', hσ']
      ring
    have hmem : η' + σ' ∈ ℝ ∙ (η + σ) :=
      Submodule.mem_span_singleton_of_inner_eq_zero_of_inner_eq_zero hy hs horth2 horth1
    rcases Submodule.mem_span_singleton.1 hmem with ⟨c, hc⟩
    have hc_abs : |c| = 1 := by
      have hn : ‖c • (η + σ)‖ = ‖η + σ‖ := by rw [hc, hnorm]
      rw [norm_smul, Real.norm_eq_abs] at hn
      exact mul_right_cancel₀ (norm_ne_zero_iff.2 hs) (hn.trans (one_mul _).symm)
    rcases (abs_eq (zero_le_one' ℝ)).1 hc_abs with rfl | rfl
    · rw [one_smul] at hc
      exact Or.inl (eq_pairs_of_add_eq_add_and_sub_eq_sub hc.symm (hdiff'.trans hdiff.symm))
    · rw [neg_one_smul] at hc
      refine Or.inr (eq_pairs_of_add_eq_add_and_sub_eq_sub ?_ ?_)
      · rw [← hc]; module
      · rw [hdiff', ← hdiff]; module

/-! ### Two-dimensional coupling set (`\label{lem:By2}`) -/

/-- Explicit characterization of the two-dimensional coupling set `F_y` (`\label{lem:By2}`) at a
nonzero difference `y = η - σ` with `η ∈ S_{e₂}` and `σ ∈ Σ₂`. -/
theorem couplingSet_two_eq {k₀ : ℝ} {ω ν η σ : Euc 2}
    (hη : η ∈ hemisphere k₀ (stdLastBasis 2)) (hσ : σ ∈ sigmaTwo k₀ ω ν) (hησ : η ≠ σ) :
    (η ∈ -sigmaTwo k₀ ω ν ∧ σ ∈ hemisphere k₀ (-stdLastBasis 2) →
      couplingSet k₀ ω ν (η - σ) =
        {η - householderReflect ν σ, householderReflect ν η - σ}) ∧
    (¬ (η ∈ -sigmaTwo k₀ ω ν ∧ σ ∈ hemisphere k₀ (-stdLastBasis 2)) →
      couplingSet k₀ ω ν (η - σ) = {η - householderReflect ν σ}) := by
  have hy0 : η - σ ≠ 0 := sub_ne_zero.2 hησ
  have hηn : ‖η‖ = k₀ := norm_eq_of_mem_hemisphere hη
  have hσn : ‖σ‖ = k₀ := norm_eq_of_mem_hemisphere (sigmaTwo_subset_hemisphere _ _ _ hσ)
  refine ⟨fun hcond ↦ ?_, fun hcond ↦ ?_⟩
  · ext z
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨η', hη', σ', hσ', hdiff, rfl⟩
      have hη'n : ‖η'‖ = k₀ := norm_eq_of_mem_hemisphere hη'
      have hσ'n : ‖σ'‖ = k₀ := norm_eq_of_mem_hemisphere (sigmaTwo_subset_hemisphere _ _ _ hσ')
      rcases two_dim_sphere_diff_eq_cases hy0 hηn hσn hη'n hσ'n rfl hdiff.symm with
        ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; rw [h1, h2]
      · right; rw [h1, h2, householderReflect_neg]; abel
    · rintro (rfl | rfl)
      · exact ⟨η, hη, σ, hσ, rfl, rfl⟩
      · exact ⟨-σ, neg_mem_hemisphere_iff.2 hcond.2, -η, Set.mem_neg.1 hcond.1,
          by abel, by rw [householderReflect_neg]; abel⟩
  · ext z
    simp only [Set.mem_singleton_iff]
    constructor
    · rintro ⟨η', hη', σ', hσ', hdiff, rfl⟩
      have hη'n : ‖η'‖ = k₀ := norm_eq_of_mem_hemisphere hη'
      have hσ'n : ‖σ'‖ = k₀ := norm_eq_of_mem_hemisphere (sigmaTwo_subset_hemisphere _ _ _ hσ')
      rcases two_dim_sphere_diff_eq_cases hy0 hηn hσn hη'n hσ'n rfl hdiff.symm with
        ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]
      · exact absurd ⟨Set.mem_neg.2 (h2 ▸ hσ'), neg_mem_hemisphere_iff.1 (h1 ▸ hη')⟩ hcond
    · rintro rfl
      exact ⟨η, hη, σ, hσ, rfl, rfl⟩

/-! ### Non-degenerate quadruple distinctness (`\label{lem:distPts}`) -/

private lemma ne_householderReflect_of_inner_ne_zero {d : ℕ} {ν x : Euc d}
    (hν0 : ν ≠ 0) (hx : ⟪x, ν⟫_ℝ ≠ 0) : x ≠ householderReflect ν x :=
  fun h ↦ hx ((householderReflect_eq_self_iff hν0).1 h.symm)

private lemma ne_zero_of_sub_notMem_span {ν a b : Euc 2}
    (hspan : a - b ∉ (ℝ ∙ ν : Set (Euc 2))) (heq : a = householderReflect ν b) : False := by
  apply hspan
  rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  refine ⟨-(2 * ⟪b, ν⟫_ℝ), ?_⟩
  rw [heq, householderReflect_def]
  module

private lemma ne_zero_of_householder_sub_notMem_span {ν a b : Euc 2}
    (hspan : a - b ∉ (ℝ ∙ ν : Set (Euc 2))) (heq : householderReflect ν a = b) : False := by
  apply hspan
  rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  refine ⟨2 * ⟪a, ν⟫_ℝ, ?_⟩
  rw [← heq, householderReflect_def]
  module

/-- Nonvanishing of the four coupled differences `{η - σ, η - H_ν σ, H_ν η - σ, H_ν η - H_ν σ}`
associated to a non-degenerate point `η - σ ∈ nondegYTwo k₀ ω ν` (`\label{lem:distPts}`). -/
theorem nondegYTwo_quadruple_ne_zero {k₀ : ℝ} {ω ν η σ : Euc 2}
    (hησ : η - σ ∈ nondegYTwo k₀ ω ν) :
    η - σ ≠ 0 ∧ η - householderReflect ν σ ≠ 0 ∧
      householderReflect ν η - σ ≠ 0 ∧
      householderReflect ν η - householderReflect ν σ ≠ 0 := by
  have hmem := mem_nondegYTwo.1 hησ
  have hinner : ⟪η - σ, ν⟫_ℝ ≠ 0 := hmem.2.2.2.1
  have hspan : η - σ ∉ (ℝ ∙ ν : Set (Euc 2)) := hmem.2.2.2.2
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h0; rw [h0, inner_zero_left] at hinner; exact hinner rfl
  · exact fun h0 ↦ ne_zero_of_sub_notMem_span hspan (sub_eq_zero.1 h0)
  · exact fun h0 ↦ ne_zero_of_householder_sub_notMem_span hspan (sub_eq_zero.1 h0)
  · intro h0
    apply hspan
    rw [SetLike.mem_coe, Submodule.mem_span_singleton]
    refine ⟨2 * ⟪η - σ, ν⟫_ℝ, ?_⟩
    have hH : householderReflect ν (η - σ) = 0 := by rw [householderReflect_sub]; exact h0
    rw [householderReflect_def] at hH
    linear_combination (norm := module) -hH

private lemma inner_sub_householderReflect_ne_zero {k₀ : ℝ} {ω ν η σ : Euc 2}
    (hν : ‖ν‖ = 1) (hησ : η - σ ∈ nondegYTwo k₀ ω ν)
    (hη : η ∈ hemisphere k₀ (stdLastBasis 2)) (hσ : σ ∈ sigmaTwo k₀ ω ν) :
    ⟪η - householderReflect ν σ, ν⟫_ℝ ≠ 0 := by
  have hmem := mem_nondegYTwo.1 hησ
  have hball : ‖η - σ‖ < 2 * k₀ := hmem.2.1
  have hspan : η - σ ∉ (ℝ ∙ ν : Set (Euc 2)) := hmem.2.2.2.2
  have hηn : ‖η‖ = k₀ := norm_eq_of_mem_hemisphere hη
  have hσn : ‖σ‖ = k₀ := norm_eq_of_mem_hemisphere (sigmaTwo_subset_hemisphere _ _ _ hσ)
  intro h0
  have hσ_inner : ⟪σ, ν⟫_ℝ = -⟪η, ν⟫_ℝ := by
    rw [inner_sub_left, inner_householderReflect_self hν] at h0; linarith
  by_cases hcase : σ = householderReflect ν η
  · exact ne_zero_of_householder_sub_notMem_span hspan hcase.symm
  · have hv0 : σ - householderReflect ν η ≠ 0 := sub_ne_zero.2 hcase
    have hν0 : ν ≠ 0 := fun h0ν ↦ by rw [h0ν, norm_zero] at hν; norm_num at hν
    have horth1 : ⟪σ - householderReflect ν η, ν⟫_ℝ = 0 := by
      rw [inner_sub_left, inner_householderReflect_self hν, hσ_inner]; ring
    have horth2 : ⟪σ - householderReflect ν η, σ + householderReflect ν η⟫_ℝ = 0 := by
      rw [inner_sub_left, inner_add_right, inner_add_right, real_inner_self_eq_norm_sq,
        real_inner_self_eq_norm_sq, real_inner_comm (householderReflect ν η) σ, hσn,
        norm_householderReflect hν, hηn]
      ring
    have hmem_span : σ + householderReflect ν η ∈ ℝ ∙ ν :=
      Submodule.mem_span_singleton_of_inner_eq_zero_of_inner_eq_zero hv0 hν0 horth2 horth1
    rcases Submodule.mem_span_singleton.1 hmem_span with ⟨c, hc⟩
    have hc_val : c = -(2 * ⟪η, ν⟫_ℝ) := by
      have hin := congrArg (fun x ↦ ⟪x, ν⟫_ℝ) hc
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hν, one_pow, mul_one,
        inner_add_left, inner_householderReflect_self hν, hσ_inner] at hin
      linarith
    have hσ_neg : σ = -η := by
      have hH : householderReflect ν η = η - (2 * ⟪η, ν⟫_ℝ) • ν := householderReflect_def ν η
      rw [hc_val, hH] at hc
      linear_combination (norm := module) -hc
    have hnorm_eq : ‖η - σ‖ = 2 * k₀ := by
      rw [hσ_neg, sub_neg_eq_add, ← two_smul ℝ η, norm_smul, Real.norm_of_nonneg (by norm_num),
        hηn]
    linarith

/-- Pairwise distinctness of the four points `{η - σ, η - H_ν σ, H_ν η - σ, H_ν η - H_ν σ}`
associated to a non-degenerate point `η - σ ∈ nondegYTwo k₀ ω ν` (`\label{lem:distPts}`). -/
theorem nondegYTwo_quadruple_pairwise_ne {k₀ : ℝ} {ω ν η σ : Euc 2}
    (hν : ‖ν‖ = 1) (hησ : η - σ ∈ nondegYTwo k₀ ω ν)
    (hη : η ∈ hemisphere k₀ (stdLastBasis 2)) (hσ : σ ∈ sigmaTwo k₀ ω ν) :
    η - σ ≠ η - householderReflect ν σ ∧
      η - σ ≠ householderReflect ν η - σ ∧
      η - σ ≠ householderReflect ν η - householderReflect ν σ ∧
      η - householderReflect ν σ ≠ householderReflect ν η - σ ∧
      η - householderReflect ν σ ≠ householderReflect ν η - householderReflect ν σ ∧
      householderReflect ν η - σ ≠ householderReflect ν η - householderReflect ν σ := by
  have hmem := mem_nondegYTwo.1 hησ
  have hball : ‖η - σ‖ < 2 * k₀ := hmem.2.1
  have hbad : η - σ ∉ badSetS k₀ ω ν := hmem.2.2.1
  have hinner : ⟪η - σ, ν⟫_ℝ ≠ 0 := hmem.2.2.2.1
  have hν0 : ν ≠ 0 := fun h0 ↦ by rw [h0, inner_zero_right] at hinner; exact hinner rfl
  have hην : ⟪η, ν⟫_ℝ ≠ 0 := fun h ↦ hbad ⟨η, hη, σ, hσ, rfl, Or.inl h⟩
  have hσν : ⟪σ, ν⟫_ℝ ≠ 0 := fun h ↦ hbad ⟨η, hη, σ, hσ, rfl, Or.inr h⟩
  have hηH : η ≠ householderReflect ν η := ne_householderReflect_of_inner_ne_zero hν0 hην
  have hσH : σ ≠ householderReflect ν σ := ne_householderReflect_of_inner_ne_zero hν0 hσν
  have h12 : η - householderReflect ν σ ≠ householderReflect ν η - σ := by
    intro heq
    have hnz := (nondegYTwo_quadruple_ne_zero hησ).2.1
    have hηn : ‖η‖ = k₀ := norm_eq_of_mem_hemisphere hη
    have hσn : ‖σ‖ = k₀ := norm_eq_of_mem_hemisphere (sigmaTwo_subset_hemisphere _ _ _ hσ)
    have hHηn : ‖householderReflect ν η‖ = k₀ := by rw [norm_householderReflect hν, hηn]
    have hHσn : ‖householderReflect ν σ‖ = k₀ := by rw [norm_householderReflect hν, hσn]
    rcases two_dim_sphere_diff_eq_cases hnz hηn hHσn hHηn hσn rfl heq.symm with
      ⟨h1, _⟩ | ⟨_, h2⟩
    · exact hηH h1.symm
    · have hnorm_eq : ‖η - σ‖ = 2 * k₀ := by
        rw [h2, sub_neg_eq_add, ← two_smul ℝ η, norm_smul, Real.norm_of_nonneg (by norm_num),
          hηn]
      linarith
  refine ⟨fun heq ↦ hσH (sub_right_inj.1 heq), fun heq ↦ hηH (sub_left_inj.1 heq),
    fun heq ↦ ne_householderReflect_of_inner_ne_zero hν0 hinner
      (by rw [householderReflect_sub]; exact heq),
    h12, fun heq ↦ hηH (sub_left_inj.1 heq), fun heq ↦ hσH (sub_right_inj.1 heq)⟩

private lemma mem_nondegYTwo_of_adj_aux {k₀ : ℝ} {ω ν η σ : Euc 2} (hν : ‖ν‖ = 1)
    (hησ : η - σ ∈ nondegYTwo k₀ ω ν)
    (hη : η ∈ hemisphere k₀ (stdLastBasis 2)) (hσ : σ ∈ sigmaTwo k₀ ω ν) :
    η - householderReflect ν σ ∈ nondegYTwo k₀ ω ν := by
  have hmem := mem_nondegYTwo.1 hησ
  have hbad : η - σ ∉ badSetS k₀ ω ν := hmem.2.2.1
  have hinner : ⟪η - σ, ν⟫_ℝ ≠ 0 := hmem.2.2.2.1
  have hspan : η - σ ∉ (ℝ ∙ ν : Set (Euc 2)) := hmem.2.2.2.2
  have hηn : ‖η‖ = k₀ := norm_eq_of_mem_hemisphere hη
  have hσn : ‖σ‖ = k₀ := norm_eq_of_mem_hemisphere (sigmaTwo_subset_hemisphere _ _ _ hσ)
  have hHσn : ‖householderReflect ν σ‖ = k₀ := by rw [norm_householderReflect hν, hσn]
  have hreg : η - householderReflect ν σ ∈ regionYTwo k₀ ω ν :=
    ⟨η, hη, householderReflect ν σ, (householderReflect_mem_sigmaTwo_iff hν).2 hσ, rfl⟩
  have hball : ‖η - householderReflect ν σ‖ < 2 * k₀ := by
    refine lt_of_le_of_ne (norm_le_of_mem_regionYTwo hreg) fun heq ↦ ?_
    have hpar : ‖η + householderReflect ν σ‖ ^ 2 + ‖η - householderReflect ν σ‖ ^ 2 =
        2 * (‖η‖ ^ 2 + ‖householderReflect ν σ‖ ^ 2) :=
      parallelogram_law_with_norm ℝ η (householderReflect ν σ)
    rw [heq, hηn, hHσn] at hpar
    have hsum0 : η + householderReflect ν σ = 0 :=
      norm_eq_zero.1 (sq_eq_zero_iff.1 (by linarith))
    have hσ_eq : σ = -householderReflect ν η := by
      have h1 : householderReflect ν σ = -η := eq_neg_of_add_eq_zero_right hsum0
      calc
        σ = householderReflect ν (householderReflect ν σ) :=
          (householderReflect_householderReflect hν σ).symm
        _ = householderReflect ν (-η) := by rw [h1]
        _ = -householderReflect ν η := householderReflect_neg ν η
    apply hinner
    rw [hσ_eq, sub_neg_eq_add, inner_add_left, inner_householderReflect_self hν, add_neg_cancel]
  have hnotbad : η - householderReflect ν σ ∉ badSetS k₀ ω ν := by
    rintro ⟨η', hη', σ', hσ', hdiff, hor⟩
    have hnz := (nondegYTwo_quadruple_ne_zero hησ).2.1
    have hη'n : ‖η'‖ = k₀ := norm_eq_of_mem_hemisphere hη'
    have hσ'n : ‖σ'‖ = k₀ := norm_eq_of_mem_hemisphere (sigmaTwo_subset_hemisphere _ _ _ hσ')
    rcases two_dim_sphere_diff_eq_cases hnz hηn hHσn hη'n hσ'n rfl hdiff.symm with
      ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rcases hor with h0 | h0
      · rw [h1] at h0; exact hbad ⟨η, hη, σ, hσ, rfl, Or.inl h0⟩
      · rw [h2, inner_householderReflect_self hν, neg_eq_zero] at h0
        exact hbad ⟨η, hη, σ, hσ, rfl, Or.inr h0⟩
    · rcases hor with h0 | h0
      · rw [h1, inner_neg_left, inner_householderReflect_self hν, neg_neg] at h0
        exact hbad ⟨η, hη, σ, hσ, rfl, Or.inr h0⟩
      · rw [h2, inner_neg_left, neg_eq_zero] at h0
        exact hbad ⟨η, hη, σ, hσ, rfl, Or.inl h0⟩
  have hnotspan : η - householderReflect ν σ ∉ (ℝ ∙ ν : Set (Euc 2)) := by
    intro hmem_span
    apply hspan
    rcases Submodule.mem_span_singleton.1 hmem_span with ⟨c, hc⟩
    rw [SetLike.mem_coe, Submodule.mem_span_singleton]
    refine ⟨c - 2 * ⟪σ, ν⟫_ℝ, ?_⟩
    calc
      (c - 2 * ⟪σ, ν⟫_ℝ) • ν = c • ν - (2 * ⟪σ, ν⟫_ℝ) • ν := sub_smul _ _ _
      _ = (η - householderReflect ν σ) - (2 * ⟪σ, ν⟫_ℝ) • ν := by rw [hc]
      _ = η - σ := by rw [householderReflect_def]; module
  exact mem_nondegYTwo.2 ⟨hreg, hball, hnotbad,
    inner_sub_householderReflect_ne_zero hν hησ hη hσ, hnotspan⟩

/-- Every vertex in the connected component of a non-degenerate vertex `u.1 ∈ nondegYTwo k₀ ω ν`
also lies in `nondegYTwo k₀ ω ν`. -/
theorem mem_nondegYTwo_of_mem_component {k₀ : ℝ} {ω ν : Euc 2} (hν : ‖ν‖ = 1)
    {u v : regionYTwo k₀ ω ν} (huv : (couplingGraph k₀ ω ν).Reachable u v)
    (hu : u.1 ∈ nondegYTwo k₀ ω ν) :
    v.1 ∈ nondegYTwo k₀ ω ν := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at huv
  induction huv with
  | refl => exact hu
  | tail _ hadj ih =>
    rcases mem_couplingSet.1 ((couplingGraph_adj_iff hν).1 hadj).2 with
      ⟨η, hη, σ, hσ, ha_eq, hb_eq⟩
    rw [hb_eq]
    exact mem_nondegYTwo_of_adj_aux hν (ha_eq ▸ ih) hη hσ

private lemma val_mem_of_reachable_of_closed {k₀ : ℝ} {ω ν : Euc 2} (hν : ‖ν‖ = 1)
    {S : Set (Euc 2)} (hclosed : ∀ x ∈ S, couplingSet k₀ ω ν x ⊆ S)
    {u v : regionYTwo k₀ ω ν} (hu : u.1 ∈ S) (huv : (couplingGraph k₀ ω ν).Reachable u v) :
    v.1 ∈ S := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at huv
  induction huv with
  | refl => exact hu
  | tail _ hadj ih => exact hclosed _ ih ((couplingGraph_adj_iff hν).1 hadj).2

/-- Any vertex `v` reachable from `u` with `u.1 = η - σ ∈ nondegYTwo k₀ ω ν` lies in the
quadruple `{η - σ, η - H_ν σ, H_ν η - σ, H_ν η - H_ν σ}`. -/
theorem mem_quadruple_of_reachable {k₀ : ℝ} {ω ν η σ : Euc 2} (hν : ‖ν‖ = 1)
    (hη : η ∈ hemisphere k₀ (stdLastBasis 2)) (hσ : σ ∈ sigmaTwo k₀ ω ν)
    {u v : regionYTwo k₀ ω ν} (hu : u.1 ∈ nondegYTwo k₀ ω ν) (huy : u.1 = η - σ)
    (huv : (couplingGraph k₀ ω ν).Reachable u v) :
    v.1 ∈ ({η - σ, η - householderReflect ν σ, householderReflect ν η - σ,
      householderReflect ν η - householderReflect ν σ} : Set (Euc 2)) := by
  have hησ : η - σ ∈ nondegYTwo k₀ ω ν := huy ▸ hu
  have hnz := nondegYTwo_quadruple_ne_zero hησ
  have hηn : ‖η‖ = k₀ := norm_eq_of_mem_hemisphere hη
  have hσn : ‖σ‖ = k₀ := norm_eq_of_mem_hemisphere (sigmaTwo_subset_hemisphere _ _ _ hσ)
  have hHηn : ‖householderReflect ν η‖ = k₀ := by rw [norm_householderReflect hν, hηn]
  have hHσn : ‖householderReflect ν σ‖ = k₀ := by rw [norm_householderReflect hν, hσn]
  refine val_mem_of_reachable_of_closed hν (S := {η - σ, η - householderReflect ν σ,
      householderReflect ν η - σ, householderReflect ν η - householderReflect ν σ}) ?_ ?_ huv
  · intro x hx z hz
    rcases mem_couplingSet.1 hz with ⟨η', hη', σ', hσ', hdiff, rfl⟩
    have hη'n : ‖η'‖ = k₀ := norm_eq_of_mem_hemisphere hη'
    have hσ'n : ‖σ'‖ = k₀ := norm_eq_of_mem_hemisphere (sigmaTwo_subset_hemisphere _ _ _ hσ')
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
    rcases hx with rfl | rfl | rfl | rfl
    · rcases two_dim_sphere_diff_eq_cases hnz.1 hηn hσn hη'n hσ'n rfl hdiff.symm with
        ⟨h1, h2⟩ | ⟨h1, h2⟩
      · right; left; rw [h1, h2]
      · right; right; left; rw [h1, h2, householderReflect_neg]; abel
    · rcases two_dim_sphere_diff_eq_cases hnz.2.1 hηn hHσn hη'n hσ'n rfl hdiff.symm with
        ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; rw [h1, h2, householderReflect_householderReflect hν]
      · right; right; right; rw [h1, h2, householderReflect_neg]; abel
    · rcases two_dim_sphere_diff_eq_cases hnz.2.2.1 hHηn hσn hη'n hσ'n rfl hdiff.symm with
        ⟨h1, h2⟩ | ⟨h1, h2⟩
      · right; right; right; rw [h1, h2]
      · left; rw [h1, h2, householderReflect_neg, householderReflect_householderReflect hν]; abel
    · rcases two_dim_sphere_diff_eq_cases hnz.2.2.2 hHηn hHσn hη'n hσ'n rfl hdiff.symm with
        ⟨h1, h2⟩ | ⟨h1, h2⟩
      · right; right; left; rw [h1, h2, householderReflect_householderReflect hν]
      · right; left; rw [h1, h2, householderReflect_neg, householderReflect_householderReflect hν]
        abel
  · simp [huy]

/-! ### Connected component classification (`\label{lem:Zhk}`) -/

/-- Case 1 component shape (`\label{lem:Zhk}`): two vertices `{η - σ, η - H_ν σ}` joined by a
single edge. -/
def IsOneEdgeComponent (k₀ : ℝ) (ω ν : Euc 2)
    (C : (couplingGraph k₀ ω ν).ConnectedComponent) : Prop :=
  ∃ η ∈ hemisphere k₀ (stdLastBasis 2), ∃ σ ∈ sigmaTwo k₀ ω ν,
    (η ∉ -sigmaTwo k₀ ω ν ∨
      (σ ∉ hemisphere k₀ (-stdLastBasis 2) ∧
        householderReflect ν σ ∉ hemisphere k₀ (-stdLastBasis 2))) ∧
    η - σ ∈ nondegYTwo k₀ ω ν ∧
    Subtype.val '' C.supp = {η - σ, η - householderReflect ν σ} ∧
    ∀ a b : regionYTwo k₀ ω ν, a ∈ C → b ∈ C →
      ((couplingGraph k₀ ω ν).Adj a b ↔
        (a.1 = η - σ ∧ b.1 = η - householderReflect ν σ) ∨
        (a.1 = η - householderReflect ν σ ∧ b.1 = η - σ))

theorem isOneEdgeComponent_def (k₀ : ℝ) (ω ν : Euc 2)
    (C : (couplingGraph k₀ ω ν).ConnectedComponent) :
    IsOneEdgeComponent k₀ ω ν C ↔
      ∃ η ∈ hemisphere k₀ (stdLastBasis 2), ∃ σ ∈ sigmaTwo k₀ ω ν,
        (η ∉ -sigmaTwo k₀ ω ν ∨
          (σ ∉ hemisphere k₀ (-stdLastBasis 2) ∧
            householderReflect ν σ ∉ hemisphere k₀ (-stdLastBasis 2))) ∧
        η - σ ∈ nondegYTwo k₀ ω ν ∧
        Subtype.val '' C.supp = {η - σ, η - householderReflect ν σ} ∧
        ∀ a b : regionYTwo k₀ ω ν, a ∈ C → b ∈ C →
          ((couplingGraph k₀ ω ν).Adj a b ↔
            (a.1 = η - σ ∧ b.1 = η - householderReflect ν σ) ∨
            (a.1 = η - householderReflect ν σ ∧ b.1 = η - σ)) :=
  Iff.rfl

/-- Case 2 component shape (`\label{lem:Zhk}`): three vertices
`{η - σ, η - H_ν σ, H_ν η - σ}` with two edges meeting at `η - σ`. -/
def IsTwoEdgeComponent (k₀ : ℝ) (ω ν : Euc 2)
    (C : (couplingGraph k₀ ω ν).ConnectedComponent) : Prop :=
  ∃ η ∈ (-sigmaTwo k₀ ω ν) ∩ hemisphere k₀ (stdLastBasis 2),
    ∃ σ ∈ sigmaTwo k₀ ω ν ∩ hemisphere k₀ (-stdLastBasis 2),
      householderReflect ν η ∉ hemisphere k₀ (stdLastBasis 2) ∧
      householderReflect ν σ ∉ hemisphere k₀ (-stdLastBasis 2) ∧
      η - σ ∈ nondegYTwo k₀ ω ν ∧
      Subtype.val '' C.supp = {η - σ, η - householderReflect ν σ, householderReflect ν η - σ} ∧
      ∀ a b : regionYTwo k₀ ω ν, a ∈ C → b ∈ C →
        ((couplingGraph k₀ ω ν).Adj a b ↔
          (a.1 = η - σ ∧ b.1 = η - householderReflect ν σ) ∨
          (a.1 = η - householderReflect ν σ ∧ b.1 = η - σ) ∨
          (a.1 = η - σ ∧ b.1 = householderReflect ν η - σ) ∨
          (a.1 = householderReflect ν η - σ ∧ b.1 = η - σ))

theorem isTwoEdgeComponent_def (k₀ : ℝ) (ω ν : Euc 2)
    (C : (couplingGraph k₀ ω ν).ConnectedComponent) :
    IsTwoEdgeComponent k₀ ω ν C ↔
      ∃ η ∈ (-sigmaTwo k₀ ω ν) ∩ hemisphere k₀ (stdLastBasis 2),
        ∃ σ ∈ sigmaTwo k₀ ω ν ∩ hemisphere k₀ (-stdLastBasis 2),
          householderReflect ν η ∉ hemisphere k₀ (stdLastBasis 2) ∧
          householderReflect ν σ ∉ hemisphere k₀ (-stdLastBasis 2) ∧
          η - σ ∈ nondegYTwo k₀ ω ν ∧
          Subtype.val '' C.supp =
            {η - σ, η - householderReflect ν σ, householderReflect ν η - σ} ∧
          ∀ a b : regionYTwo k₀ ω ν, a ∈ C → b ∈ C →
            ((couplingGraph k₀ ω ν).Adj a b ↔
              (a.1 = η - σ ∧ b.1 = η - householderReflect ν σ) ∨
              (a.1 = η - householderReflect ν σ ∧ b.1 = η - σ) ∨
              (a.1 = η - σ ∧ b.1 = householderReflect ν η - σ) ∨
              (a.1 = householderReflect ν η - σ ∧ b.1 = η - σ)) :=
  Iff.rfl

/-- Case 3 component shape (`\label{lem:Zhk}`): four vertices forming a three-edge path
`H_ν η - σ — η - σ — η - H_ν σ — H_ν η - H_ν σ`. -/
def IsThreeEdgeComponent (k₀ : ℝ) (ω ν : Euc 2)
    (C : (couplingGraph k₀ ω ν).ConnectedComponent) : Prop :=
  ∃ η ∈ (-sigmaTwo k₀ ω ν) ∩ hemisphere k₀ (stdLastBasis 2),
    ∃ σ ∈ sigmaTwo k₀ ω ν ∩ hemisphere k₀ (-stdLastBasis 2),
      householderReflect ν η ∉ hemisphere k₀ (stdLastBasis 2) ∧
      householderReflect ν σ ∈ hemisphere k₀ (-stdLastBasis 2) ∧
      η - σ ∈ nondegYTwo k₀ ω ν ∧
      Subtype.val '' C.supp = {η - σ, η - householderReflect ν σ, householderReflect ν η - σ,
        householderReflect ν η - householderReflect ν σ} ∧
      ∀ a b : regionYTwo k₀ ω ν, a ∈ C → b ∈ C →
        ((couplingGraph k₀ ω ν).Adj a b ↔
          (a.1 = η - σ ∧ b.1 = η - householderReflect ν σ) ∨
          (a.1 = η - householderReflect ν σ ∧ b.1 = η - σ) ∨
          (a.1 = η - σ ∧ b.1 = householderReflect ν η - σ) ∨
          (a.1 = householderReflect ν η - σ ∧ b.1 = η - σ) ∨
          (a.1 = η - householderReflect ν σ ∧
            b.1 = householderReflect ν η - householderReflect ν σ) ∨
          (a.1 = householderReflect ν η - householderReflect ν σ ∧
            b.1 = η - householderReflect ν σ))

theorem isThreeEdgeComponent_def (k₀ : ℝ) (ω ν : Euc 2)
    (C : (couplingGraph k₀ ω ν).ConnectedComponent) :
    IsThreeEdgeComponent k₀ ω ν C ↔
      ∃ η ∈ (-sigmaTwo k₀ ω ν) ∩ hemisphere k₀ (stdLastBasis 2),
        ∃ σ ∈ sigmaTwo k₀ ω ν ∩ hemisphere k₀ (-stdLastBasis 2),
          householderReflect ν η ∉ hemisphere k₀ (stdLastBasis 2) ∧
          householderReflect ν σ ∈ hemisphere k₀ (-stdLastBasis 2) ∧
          η - σ ∈ nondegYTwo k₀ ω ν ∧
          Subtype.val '' C.supp = {η - σ, η - householderReflect ν σ, householderReflect ν η - σ,
            householderReflect ν η - householderReflect ν σ} ∧
          ∀ a b : regionYTwo k₀ ω ν, a ∈ C → b ∈ C →
            ((couplingGraph k₀ ω ν).Adj a b ↔
              (a.1 = η - σ ∧ b.1 = η - householderReflect ν σ) ∨
              (a.1 = η - householderReflect ν σ ∧ b.1 = η - σ) ∨
              (a.1 = η - σ ∧ b.1 = householderReflect ν η - σ) ∨
              (a.1 = householderReflect ν η - σ ∧ b.1 = η - σ) ∨
              (a.1 = η - householderReflect ν σ ∧
                b.1 = householderReflect ν η - householderReflect ν σ) ∨
              (a.1 = householderReflect ν η - householderReflect ν σ ∧
                b.1 = η - householderReflect ν σ)) :=
  Iff.rfl

/-- Case 4 component shape (`\label{lem:Zhk}`): four vertices forming a four-cycle. -/
def IsFourEdgeComponent (k₀ : ℝ) (ω ν : Euc 2)
    (C : (couplingGraph k₀ ω ν).ConnectedComponent) : Prop :=
  ∃ η ∈ (-sigmaTwo k₀ ω ν) ∩ hemisphere k₀ (stdLastBasis 2),
    ∃ σ ∈ sigmaTwo k₀ ω ν ∩ hemisphere k₀ (-stdLastBasis 2),
      householderReflect ν η ∈ hemisphere k₀ (stdLastBasis 2) ∧
      householderReflect ν σ ∈ hemisphere k₀ (-stdLastBasis 2) ∧
      η - σ ∈ nondegYTwo k₀ ω ν ∧
      Subtype.val '' C.supp = {η - σ, η - householderReflect ν σ, householderReflect ν η - σ,
        householderReflect ν η - householderReflect ν σ} ∧
      ∀ a b : regionYTwo k₀ ω ν, a ∈ C → b ∈ C →
        ((couplingGraph k₀ ω ν).Adj a b ↔
          (a.1 = η - σ ∧ b.1 = η - householderReflect ν σ) ∨
          (a.1 = η - householderReflect ν σ ∧ b.1 = η - σ) ∨
          (a.1 = η - σ ∧ b.1 = householderReflect ν η - σ) ∨
          (a.1 = householderReflect ν η - σ ∧ b.1 = η - σ) ∨
          (a.1 = η - householderReflect ν σ ∧
            b.1 = householderReflect ν η - householderReflect ν σ) ∨
          (a.1 = householderReflect ν η - householderReflect ν σ ∧
            b.1 = η - householderReflect ν σ) ∨
          (a.1 = householderReflect ν η - σ ∧
            b.1 = householderReflect ν η - householderReflect ν σ) ∨
          (a.1 = householderReflect ν η - householderReflect ν σ ∧
            b.1 = householderReflect ν η - σ))

theorem isFourEdgeComponent_def (k₀ : ℝ) (ω ν : Euc 2)
    (C : (couplingGraph k₀ ω ν).ConnectedComponent) :
    IsFourEdgeComponent k₀ ω ν C ↔
      ∃ η ∈ (-sigmaTwo k₀ ω ν) ∩ hemisphere k₀ (stdLastBasis 2),
        ∃ σ ∈ sigmaTwo k₀ ω ν ∩ hemisphere k₀ (-stdLastBasis 2),
          householderReflect ν η ∈ hemisphere k₀ (stdLastBasis 2) ∧
          householderReflect ν σ ∈ hemisphere k₀ (-stdLastBasis 2) ∧
          η - σ ∈ nondegYTwo k₀ ω ν ∧
          Subtype.val '' C.supp = {η - σ, η - householderReflect ν σ, householderReflect ν η - σ,
            householderReflect ν η - householderReflect ν σ} ∧
          ∀ a b : regionYTwo k₀ ω ν, a ∈ C → b ∈ C →
            ((couplingGraph k₀ ω ν).Adj a b ↔
              (a.1 = η - σ ∧ b.1 = η - householderReflect ν σ) ∨
              (a.1 = η - householderReflect ν σ ∧ b.1 = η - σ) ∨
              (a.1 = η - σ ∧ b.1 = householderReflect ν η - σ) ∨
              (a.1 = householderReflect ν η - σ ∧ b.1 = η - σ) ∨
              (a.1 = η - householderReflect ν σ ∧
                b.1 = householderReflect ν η - householderReflect ν σ) ∨
              (a.1 = householderReflect ν η - householderReflect ν σ ∧
                b.1 = η - householderReflect ν σ) ∨
              (a.1 = householderReflect ν η - σ ∧
                b.1 = householderReflect ν η - householderReflect ν σ) ∨
              (a.1 = householderReflect ν η - householderReflect ν σ ∧
                b.1 = householderReflect ν η - σ)) :=
  Iff.rfl

private lemma image_supp_eq_of_closed {k₀ : ℝ} {ω ν : Euc 2} (hν : ‖ν‖ = 1)
    {C : (couplingGraph k₀ ω ν).ConnectedComponent} {u : regionYTwo k₀ ω ν} (huC : u ∈ C)
    {S : Set (Euc 2)} (huS : u.1 ∈ S) (hclosed : ∀ x ∈ S, couplingSet k₀ ω ν x ⊆ S)
    (hreach : ∀ x ∈ S, ∃ v : regionYTwo k₀ ω ν, (couplingGraph k₀ ω ν).Reachable u v ∧ v.1 = x) :
    Subtype.val '' C.supp = S := by
  ext x
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact val_mem_of_reachable_of_closed hν hclosed huS (C.reachable_of_mem_supp huC hv)
  · intro hx
    rcases hreach x hx with ⟨v, huv, rfl⟩
    have hvC : v ∈ C := by
      change u ∈ C.supp at huC
      change v ∈ C.supp
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at huC ⊢
      rw [← huC]
      exact (SimpleGraph.ConnectedComponent.eq.2 huv).symm
    exact ⟨v, hvC, rfl⟩

private lemma edge_iff_two {k₀ : ℝ} {ω ν p₀ p₁ : Euc 2} (hν : ‖ν‖ = 1)
    (h01 : p₀ ≠ p₁) (hF0 : couplingSet k₀ ω ν p₀ = {p₁}) (hF1 : couplingSet k₀ ω ν p₁ = {p₀})
    {a b : regionYTwo k₀ ω ν} (ha : a.1 ∈ ({p₀, p₁} : Set (Euc 2)))
    (hb : b.1 ∈ ({p₀, p₁} : Set (Euc 2))) :
    (couplingGraph k₀ ω ν).Adj a b ↔
      (a.1 = p₀ ∧ b.1 = p₁) ∨ (a.1 = p₁ ∧ b.1 = p₀) := by
  rw [couplingGraph_adj_iff hν]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
  rcases ha with ha_eq | ha_eq <;> rcases hb with hb_eq | hb_eq <;>
    rw [ha_eq, hb_eq] <;> simp only [hF0, hF1, Set.mem_singleton_iff] <;> grind

private lemma edge_iff_three {k₀ : ℝ} {ω ν p₀ p₁ p₂ : Euc 2} (hν : ‖ν‖ = 1)
    (h01 : p₀ ≠ p₁) (h02 : p₀ ≠ p₂) (h12 : p₁ ≠ p₂)
    (hF0 : couplingSet k₀ ω ν p₀ = {p₁, p₂})
    (hF1 : couplingSet k₀ ω ν p₁ = {p₀}) (hF2 : couplingSet k₀ ω ν p₂ = {p₀})
    {a b : regionYTwo k₀ ω ν} (ha : a.1 ∈ ({p₀, p₁, p₂} : Set (Euc 2)))
    (hb : b.1 ∈ ({p₀, p₁, p₂} : Set (Euc 2))) :
    (couplingGraph k₀ ω ν).Adj a b ↔
      (a.1 = p₀ ∧ b.1 = p₁) ∨ (a.1 = p₁ ∧ b.1 = p₀) ∨
      (a.1 = p₀ ∧ b.1 = p₂) ∨ (a.1 = p₂ ∧ b.1 = p₀) := by
  rw [couplingGraph_adj_iff hν]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
  rcases ha with ha_eq | ha_eq | ha_eq <;> rcases hb with hb_eq | hb_eq | hb_eq <;>
    rw [ha_eq, hb_eq] <;>
    simp only [hF0, hF1, hF2, Set.mem_insert_iff, Set.mem_singleton_iff] <;> grind

private lemma edge_iff_four_three {k₀ : ℝ} {ω ν p₀ p₁ p₂ p₃ : Euc 2} (hν : ‖ν‖ = 1)
    (h01 : p₀ ≠ p₁) (h02 : p₀ ≠ p₂) (h03 : p₀ ≠ p₃)
    (h12 : p₁ ≠ p₂) (h13 : p₁ ≠ p₃) (h23 : p₂ ≠ p₃)
    (hF0 : couplingSet k₀ ω ν p₀ = {p₁, p₂}) (hF1 : couplingSet k₀ ω ν p₁ = {p₀, p₃})
    (hF2 : couplingSet k₀ ω ν p₂ = {p₀}) (hF3 : couplingSet k₀ ω ν p₃ = {p₁})
    {a b : regionYTwo k₀ ω ν} (ha : a.1 ∈ ({p₀, p₁, p₂, p₃} : Set (Euc 2)))
    (hb : b.1 ∈ ({p₀, p₁, p₂, p₃} : Set (Euc 2))) :
    (couplingGraph k₀ ω ν).Adj a b ↔
      (a.1 = p₀ ∧ b.1 = p₁) ∨ (a.1 = p₁ ∧ b.1 = p₀) ∨
      (a.1 = p₀ ∧ b.1 = p₂) ∨ (a.1 = p₂ ∧ b.1 = p₀) ∨
      (a.1 = p₁ ∧ b.1 = p₃) ∨ (a.1 = p₃ ∧ b.1 = p₁) := by
  rw [couplingGraph_adj_iff hν]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
  rcases ha with ha_eq | ha_eq | ha_eq | ha_eq <;>
    rcases hb with hb_eq | hb_eq | hb_eq | hb_eq <;>
    rw [ha_eq, hb_eq] <;>
    simp only [hF0, hF1, hF2, hF3, Set.mem_insert_iff, Set.mem_singleton_iff] <;> grind

private lemma edge_iff_four_cycle {k₀ : ℝ} {ω ν p₀ p₁ p₂ p₃ : Euc 2} (hν : ‖ν‖ = 1)
    (h01 : p₀ ≠ p₁) (h02 : p₀ ≠ p₂) (h03 : p₀ ≠ p₃)
    (h12 : p₁ ≠ p₂) (h13 : p₁ ≠ p₃) (h23 : p₂ ≠ p₃)
    (hF0 : couplingSet k₀ ω ν p₀ = {p₁, p₂}) (hF1 : couplingSet k₀ ω ν p₁ = {p₀, p₃})
    (hF2 : couplingSet k₀ ω ν p₂ = {p₀, p₃}) (hF3 : couplingSet k₀ ω ν p₃ = {p₁, p₂})
    {a b : regionYTwo k₀ ω ν} (ha : a.1 ∈ ({p₀, p₁, p₂, p₃} : Set (Euc 2)))
    (hb : b.1 ∈ ({p₀, p₁, p₂, p₃} : Set (Euc 2))) :
    (couplingGraph k₀ ω ν).Adj a b ↔
      (a.1 = p₀ ∧ b.1 = p₁) ∨ (a.1 = p₁ ∧ b.1 = p₀) ∨
      (a.1 = p₀ ∧ b.1 = p₂) ∨ (a.1 = p₂ ∧ b.1 = p₀) ∨
      (a.1 = p₁ ∧ b.1 = p₃) ∨ (a.1 = p₃ ∧ b.1 = p₁) ∨
      (a.1 = p₂ ∧ b.1 = p₃) ∨ (a.1 = p₃ ∧ b.1 = p₂) := by
  rw [couplingGraph_adj_iff hν]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
  rcases ha with ha_eq | ha_eq | ha_eq | ha_eq <;>
    rcases hb with hb_eq | hb_eq | hb_eq | hb_eq <;>
    rw [ha_eq, hb_eq] <;>
    simp only [hF0, hF1, hF2, hF3, Set.mem_insert_iff, Set.mem_singleton_iff] <;> grind

private lemma couplingSet_left_reflect_eq_singleton {k₀ : ℝ} {ω ν η σ : Euc 2} (hν : ‖ν‖ = 1)
    (hη : η ∈ -sigmaTwo k₀ ω ν) (hσ : σ ∈ hemisphere k₀ (-stdLastBasis 2))
    (hHη : householderReflect ν η ∉ hemisphere k₀ (stdLastBasis 2))
    (hne : householderReflect ν η - σ ≠ 0) :
    couplingSet k₀ ω ν (householderReflect ν η - σ) = {η - σ} := by
  have hneg_σ : -σ ∈ hemisphere k₀ (stdLastBasis 2) := neg_mem_hemisphere_iff.2 hσ
  have hneg_Hη : -householderReflect ν η ∈ sigmaTwo k₀ ω ν := by
    rw [← householderReflect_neg]
    exact (householderReflect_mem_sigmaTwo_iff hν).2 (Set.mem_neg.1 hη)
  have h2eq : householderReflect ν η - σ = (-σ) - (-householderReflect ν η) := by abel
  have hne2 : -σ ≠ -householderReflect ν η := sub_ne_zero.1 (by rw [← h2eq]; exact hne)
  rw [h2eq, (couplingSet_two_eq hneg_σ hneg_Hη hne2).2]
  · simp only [householderReflect_neg, householderReflect_householderReflect hν]
    congr 1; abel
  · rintro ⟨_, h⟩; rw [neg_mem_hemisphere_iff, neg_neg] at h; exact hHη h

private lemma couplingSet_left_reflect_eq_pair {k₀ : ℝ} {ω ν η σ : Euc 2} (hν : ‖ν‖ = 1)
    (hη : η ∈ -sigmaTwo k₀ ω ν) (hσ : σ ∈ sigmaTwo k₀ ω ν ∩ hemisphere k₀ (-stdLastBasis 2))
    (hHη : householderReflect ν η ∈ hemisphere k₀ (stdLastBasis 2))
    (hne : householderReflect ν η - σ ≠ 0) :
    couplingSet k₀ ω ν (householderReflect ν η - σ) =
      {η - σ, householderReflect ν η - householderReflect ν σ} := by
  have hneg_σ : -σ ∈ hemisphere k₀ (stdLastBasis 2) := neg_mem_hemisphere_iff.2 hσ.2
  have hneg_Hη : -householderReflect ν η ∈ sigmaTwo k₀ ω ν := by
    rw [← householderReflect_neg]
    exact (householderReflect_mem_sigmaTwo_iff hν).2 (Set.mem_neg.1 hη)
  have h2eq : householderReflect ν η - σ = (-σ) - (-householderReflect ν η) := by abel
  have hne2 : -σ ≠ -householderReflect ν η := sub_ne_zero.1 (by rw [← h2eq]; exact hne)
  rw [h2eq, (couplingSet_two_eq hneg_σ hneg_Hη hne2).1
    ⟨Set.mem_neg.2 (by simpa using hσ.1), neg_mem_hemisphere_iff.2 (by simpa using hHη)⟩]
  simp only [householderReflect_neg, householderReflect_householderReflect hν]
  ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor <;> rintro (rfl | rfl) <;> [left; right; left; right] <;> abel

private lemma isOneEdgeComponent_supp_and_adj_of {k₀ : ℝ} {ω ν η σ : Euc 2} (hν : ‖ν‖ = 1)
    {C : (couplingGraph k₀ ω ν).ConnectedComponent} {u : regionYTwo k₀ ω ν} (huC : u ∈ C)
    (hη : η ∈ hemisphere k₀ (stdLastBasis 2)) (hσ : σ ∈ sigmaTwo k₀ ω ν)
    (hcond : η ∉ -sigmaTwo k₀ ω ν ∨
      (σ ∉ hemisphere k₀ (-stdLastBasis 2) ∧
        householderReflect ν σ ∉ hemisphere k₀ (-stdLastBasis 2)))
    (hησ : η - σ ∈ nondegYTwo k₀ ω ν) (hu_eq : u.1 = η - σ) :
    Subtype.val '' C.supp = {η - σ, η - householderReflect ν σ} ∧
      ∀ a b : regionYTwo k₀ ω ν, a ∈ C → b ∈ C →
        ((couplingGraph k₀ ω ν).Adj a b ↔
          (a.1 = η - σ ∧ b.1 = η - householderReflect ν σ) ∨
          (a.1 = η - householderReflect ν σ ∧ b.1 = η - σ)) := by
  have hnz := nondegYTwo_quadruple_ne_zero hησ
  have hne := nondegYTwo_quadruple_pairwise_ne hν hησ hη hσ
  have hHσ : householderReflect ν σ ∈ sigmaTwo k₀ ω ν :=
    (householderReflect_mem_sigmaTwo_iff hν).2 hσ
  have hF0 : couplingSet k₀ ω ν (η - σ) = {η - householderReflect ν σ} := by
    refine (couplingSet_two_eq hη hσ (sub_ne_zero.1 hnz.1)).2 ?_
    rintro ⟨h1, h2⟩
    rcases hcond with hn | ⟨hn, _⟩ <;> exact hn (by assumption)
  have hF1 : couplingSet k₀ ω ν (η - householderReflect ν σ) = {η - σ} := by
    rw [(couplingSet_two_eq hη hHσ (sub_ne_zero.1 hnz.2.1)).2]
    · simp [householderReflect_householderReflect hν]
    · rintro ⟨h1, h2⟩
      rcases hcond with hn | ⟨_, hn⟩ <;> exact hn (by assumption)
  have hclosed : ∀ x ∈ ({η - σ, η - householderReflect ν σ} : Set (Euc 2)),
      couplingSet k₀ ω ν x ⊆ {η - σ, η - householderReflect ν σ} := by
    intro x hx z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hz ⊢
    rcases hx with rfl | rfl <;> simp only [hF0, hF1, Set.mem_singleton_iff] at hz <;> tauto
  let u₁ : regionYTwo k₀ ω ν := ⟨η - householderReflect ν σ, ⟨η, hη, _, hHσ, rfl⟩⟩
  have hadj01 : (couplingGraph k₀ ω ν).Adj u u₁ := by
    rw [couplingGraph_adj_iff hν, hu_eq, hF0]; exact ⟨hne.1, rfl⟩
  have hsupp : Subtype.val '' C.supp = {η - σ, η - householderReflect ν σ} := by
    refine image_supp_eq_of_closed hν huC (by simp [hu_eq]) hclosed ?_
    rintro x (rfl | rfl)
    · exact ⟨u, .rfl, hu_eq⟩
    · exact ⟨u₁, hadj01.reachable, rfl⟩
  refine ⟨hsupp, fun a b ha hb ↦ edge_iff_two hν hne.1 hF0 hF1 ?_ ?_⟩
  · rw [← hsupp]; exact ⟨a, ha, rfl⟩
  · rw [← hsupp]; exact ⟨b, hb, rfl⟩

private lemma isOneEdgeComponent_of {k₀ : ℝ} {ω ν η σ : Euc 2} (hν : ‖ν‖ = 1)
    {C : (couplingGraph k₀ ω ν).ConnectedComponent} {u : regionYTwo k₀ ω ν} (huC : u ∈ C)
    (hη : η ∈ hemisphere k₀ (stdLastBasis 2)) (hσ : σ ∈ sigmaTwo k₀ ω ν)
    (hcond : η ∉ -sigmaTwo k₀ ω ν ∨
      (σ ∉ hemisphere k₀ (-stdLastBasis 2) ∧
        householderReflect ν σ ∉ hemisphere k₀ (-stdLastBasis 2)))
    (hησ : η - σ ∈ nondegYTwo k₀ ω ν) (hu_eq : u.1 = η - σ) :
    IsOneEdgeComponent k₀ ω ν C := by
  have ⟨hsupp, hedge⟩ := isOneEdgeComponent_supp_and_adj_of hν huC hη hσ hcond hησ hu_eq
  exact ⟨η, hη, σ, hσ, hcond, hησ, hsupp, hedge⟩

private lemma couplingSet_sub_eq_pair {k₀ : ℝ} {ω ν η σ : Euc 2}
    (hη : η ∈ (-sigmaTwo k₀ ω ν) ∩ hemisphere k₀ (stdLastBasis 2))
    (hσ : σ ∈ sigmaTwo k₀ ω ν ∩ hemisphere k₀ (-stdLastBasis 2)) (hne : η - σ ≠ 0) :
    couplingSet k₀ ω ν (η - σ) = {η - householderReflect ν σ, householderReflect ν η - σ} :=
  (couplingSet_two_eq hη.2 hσ.1 (sub_ne_zero.1 hne)).1 ⟨hη.1, hσ.2⟩

private lemma couplingSet_right_reflect_eq_pair {k₀ : ℝ} {ω ν η σ : Euc 2} (hν : ‖ν‖ = 1)
    (hη : η ∈ (-sigmaTwo k₀ ω ν) ∩ hemisphere k₀ (stdLastBasis 2))
    (hσ : σ ∈ sigmaTwo k₀ ω ν) (hHσ : householderReflect ν σ ∈ hemisphere k₀ (-stdLastBasis 2))
    (hne : η - householderReflect ν σ ≠ 0) :
    couplingSet k₀ ω ν (η - householderReflect ν σ) =
      {η - σ, householderReflect ν η - householderReflect ν σ} := by
  have hHσ_mem := (householderReflect_mem_sigmaTwo_iff hν).2 hσ
  rw [(couplingSet_two_eq hη.2 hHσ_mem (sub_ne_zero.1 hne)).1 ⟨hη.1, hHσ⟩,
    householderReflect_householderReflect hν]

private lemma image_supp_eq_of_four {k₀ : ℝ} {ω ν η σ : Euc 2} (hν : ‖ν‖ = 1)
    {C : (couplingGraph k₀ ω ν).ConnectedComponent} {u : regionYTwo k₀ ω ν} (huC : u ∈ C)
    (hη : η ∈ (-sigmaTwo k₀ ω ν) ∩ hemisphere k₀ (stdLastBasis 2))
    (hσ : σ ∈ sigmaTwo k₀ ω ν ∩ hemisphere k₀ (-stdLastBasis 2))
    (hHσ : householderReflect ν σ ∈ hemisphere k₀ (-stdLastBasis 2))
    (hησ : η - σ ∈ nondegYTwo k₀ ω ν) (hu_eq : u.1 = η - σ)
    (hF0 : couplingSet k₀ ω ν (η - σ) =
      {η - householderReflect ν σ, householderReflect ν η - σ})
    (hF1 : couplingSet k₀ ω ν (η - householderReflect ν σ) =
      {η - σ, householderReflect ν η - householderReflect ν σ})
    (hF2 : couplingSet k₀ ω ν (householderReflect ν η - σ) ⊆
      {η - σ, η - householderReflect ν σ, householderReflect ν η - σ,
        householderReflect ν η - householderReflect ν σ})
    (hF3 : couplingSet k₀ ω ν (householderReflect ν η - householderReflect ν σ) ⊆
      {η - σ, η - householderReflect ν σ, householderReflect ν η - σ,
        householderReflect ν η - householderReflect ν σ}) :
    Subtype.val '' C.supp = {η - σ, η - householderReflect ν σ, householderReflect ν η - σ,
      householderReflect ν η - householderReflect ν σ} := by
  have hne := nondegYTwo_quadruple_pairwise_ne hν hησ hη.2 hσ.1
  have hHσ_mem := (householderReflect_mem_sigmaTwo_iff hν).2 hσ.1
  have hneg_σ := neg_mem_hemisphere_iff.2 hσ.2
  have hneg_Hσ := neg_mem_hemisphere_iff.2 hHσ
  have hneg_Hη : -householderReflect ν η ∈ sigmaTwo k₀ ω ν := by
    rw [← householderReflect_neg]
    exact (householderReflect_mem_sigmaTwo_iff hν).2 (Set.mem_neg.1 hη.1)
  have hclosed : ∀ x ∈ ({η - σ, η - householderReflect ν σ, householderReflect ν η - σ,
      householderReflect ν η - householderReflect ν σ} : Set (Euc 2)),
      couplingSet k₀ ω ν x ⊆ {η - σ, η - householderReflect ν σ, householderReflect ν η - σ,
        householderReflect ν η - householderReflect ν σ} := by
    intro x hx z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · rw [hF0] at hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢; tauto
    · rw [hF1] at hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢; tauto
    · exact hF2 hz
    · exact hF3 hz
  let u₁ : regionYTwo k₀ ω ν := ⟨η - householderReflect ν σ, ⟨η, hη.2, _, hHσ_mem, rfl⟩⟩
  let u₂ : regionYTwo k₀ ω ν := ⟨householderReflect ν η - σ, ⟨-σ, hneg_σ, _, hneg_Hη, by abel⟩⟩
  let u₃ : regionYTwo k₀ ω ν :=
    ⟨householderReflect ν η - householderReflect ν σ, ⟨-householderReflect ν σ, hneg_Hσ, _,
      hneg_Hη, by abel⟩⟩
  have hadj01 : (couplingGraph k₀ ω ν).Adj u u₁ := by
    rw [couplingGraph_adj_iff hν, hu_eq, hF0]; exact ⟨hne.1, Or.inl rfl⟩
  have hadj02 : (couplingGraph k₀ ω ν).Adj u u₂ := by
    rw [couplingGraph_adj_iff hν, hu_eq, hF0]; exact ⟨hne.2.1, Or.inr rfl⟩
  have hadj13 : (couplingGraph k₀ ω ν).Adj u₁ u₃ := by
    rw [couplingGraph_adj_iff hν, hF1]; exact ⟨hne.2.2.2.2.1, Or.inr rfl⟩
  refine image_supp_eq_of_closed hν huC (by simp [hu_eq]) hclosed ?_
  rintro x (rfl | rfl | rfl | rfl)
  · exact ⟨u, .rfl, hu_eq⟩
  · exact ⟨u₁, hadj01.reachable, rfl⟩
  · exact ⟨u₂, hadj02.reachable, rfl⟩
  · exact ⟨u₃, hadj01.reachable.trans hadj13.reachable, rfl⟩

private lemma isTwoEdgeComponent_of {k₀ : ℝ} {ω ν η σ : Euc 2} (hν : ‖ν‖ = 1)
    {C : (couplingGraph k₀ ω ν).ConnectedComponent} {u : regionYTwo k₀ ω ν} (huC : u ∈ C)
    (hη : η ∈ (-sigmaTwo k₀ ω ν) ∩ hemisphere k₀ (stdLastBasis 2))
    (hσ : σ ∈ sigmaTwo k₀ ω ν ∩ hemisphere k₀ (-stdLastBasis 2))
    (hHη : householderReflect ν η ∉ hemisphere k₀ (stdLastBasis 2))
    (hHσ : householderReflect ν σ ∉ hemisphere k₀ (-stdLastBasis 2))
    (hησ : η - σ ∈ nondegYTwo k₀ ω ν) (hu_eq : u.1 = η - σ) :
    IsTwoEdgeComponent k₀ ω ν C := by
  classical
  have hnz := nondegYTwo_quadruple_ne_zero hησ
  have hne := nondegYTwo_quadruple_pairwise_ne hν hησ hη.2 hσ.1
  have hHσ_mem := (householderReflect_mem_sigmaTwo_iff hν).2 hσ.1
  have hneg_σ := neg_mem_hemisphere_iff.2 hσ.2
  have hneg_Hη : -householderReflect ν η ∈ sigmaTwo k₀ ω ν := by
    rw [← householderReflect_neg]
    exact (householderReflect_mem_sigmaTwo_iff hν).2 (Set.mem_neg.1 hη.1)
  have hF0 := couplingSet_sub_eq_pair hη hσ hnz.1
  have hF1 : couplingSet k₀ ω ν (η - householderReflect ν σ) = {η - σ} := by
    rw [(couplingSet_two_eq hη.2 hHσ_mem (sub_ne_zero.1 hnz.2.1)).2 (fun ⟨_, h⟩ ↦ hHσ h)]
    simp [householderReflect_householderReflect hν]
  have hF2 := couplingSet_left_reflect_eq_singleton hν hη.1 hσ.2 hHη hnz.2.2.1
  have hclosed : ∀ x ∈ ({η - σ, η - householderReflect ν σ,
      householderReflect ν η - σ} : Set (Euc 2)),
      couplingSet k₀ ω ν x ⊆
        {η - σ, η - householderReflect ν σ, householderReflect ν η - σ} := by
    intro x hx z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hz ⊢
    rcases hx with rfl | rfl | rfl <;>
      simp only [hF0, hF1, hF2, Set.mem_insert_iff, Set.mem_singleton_iff] at hz <;> tauto
  let u₁ : regionYTwo k₀ ω ν := ⟨η - householderReflect ν σ, ⟨η, hη.2, _, hHσ_mem, rfl⟩⟩
  let u₂ : regionYTwo k₀ ω ν := ⟨householderReflect ν η - σ, ⟨-σ, hneg_σ, _, hneg_Hη, by abel⟩⟩
  have hadj01 : (couplingGraph k₀ ω ν).Adj u u₁ := by
    rw [couplingGraph_adj_iff hν, hu_eq, hF0]; exact ⟨hne.1, Or.inl rfl⟩
  have hadj02 : (couplingGraph k₀ ω ν).Adj u u₂ := by
    rw [couplingGraph_adj_iff hν, hu_eq, hF0]; exact ⟨hne.2.1, Or.inr rfl⟩
  have hsupp : Subtype.val '' C.supp =
      {η - σ, η - householderReflect ν σ, householderReflect ν η - σ} := by
    refine image_supp_eq_of_closed hν huC (by simp [hu_eq]) hclosed ?_
    rintro x (rfl | rfl | rfl)
    · exact ⟨u, .rfl, hu_eq⟩
    · exact ⟨u₁, hadj01.reachable, rfl⟩
    · exact ⟨u₂, hadj02.reachable, rfl⟩
  refine ⟨η, hη, σ, hσ, hHη, hHσ, hησ, hsupp, fun a b ha hb ↦
    edge_iff_three hν hne.1 hne.2.1 hne.2.2.2.1 hF0 hF1 hF2 ?_ ?_⟩
  · rw [← hsupp]; exact ⟨a, ha, rfl⟩
  · rw [← hsupp]; exact ⟨b, hb, rfl⟩

private lemma isThreeEdgeComponent_of {k₀ : ℝ} {ω ν η σ : Euc 2} (hν : ‖ν‖ = 1)
    {C : (couplingGraph k₀ ω ν).ConnectedComponent} {u : regionYTwo k₀ ω ν} (huC : u ∈ C)
    (hη : η ∈ (-sigmaTwo k₀ ω ν) ∩ hemisphere k₀ (stdLastBasis 2))
    (hσ : σ ∈ sigmaTwo k₀ ω ν ∩ hemisphere k₀ (-stdLastBasis 2))
    (hHη : householderReflect ν η ∉ hemisphere k₀ (stdLastBasis 2))
    (hHσ : householderReflect ν σ ∈ hemisphere k₀ (-stdLastBasis 2))
    (hησ : η - σ ∈ nondegYTwo k₀ ω ν) (hu_eq : u.1 = η - σ) :
    IsThreeEdgeComponent k₀ ω ν C := by
  have hnz := nondegYTwo_quadruple_ne_zero hησ
  have hne := nondegYTwo_quadruple_pairwise_ne hν hησ hη.2 hσ.1
  have hF0 := couplingSet_sub_eq_pair hη hσ hnz.1
  have hF1 := couplingSet_right_reflect_eq_pair hν hη hσ.1 hHσ hnz.2.1
  have hF2 := couplingSet_left_reflect_eq_singleton hν hη.1 hσ.2 hHη hnz.2.2.1
  have hF3 : couplingSet k₀ ω ν (householderReflect ν η - householderReflect ν σ) =
      {η - householderReflect ν σ} := by
    simpa [householderReflect_householderReflect hν] using
      couplingSet_left_reflect_eq_singleton hν hη.1 hHσ hHη
        (by simpa [householderReflect_householderReflect hν] using hnz.2.2.2)
  have hsupp := image_supp_eq_of_four hν huC hη hσ hHσ hησ hu_eq hF0 hF1
    (by rw [hF2]; simp) (by rw [hF3]; simp)
  refine ⟨η, hη, σ, hσ, hHη, hHσ, hησ, hsupp, fun a b ha hb ↦
    edge_iff_four_three hν hne.1 hne.2.1 hne.2.2.1 hne.2.2.2.1 hne.2.2.2.2.1
      hne.2.2.2.2.2 hF0 hF1 hF2 hF3 ?_ ?_⟩
  · rw [← hsupp]; exact ⟨a, ha, rfl⟩
  · rw [← hsupp]; exact ⟨b, hb, rfl⟩

private lemma isFourEdgeComponent_of {k₀ : ℝ} {ω ν η σ : Euc 2} (hν : ‖ν‖ = 1)
    {C : (couplingGraph k₀ ω ν).ConnectedComponent} {u : regionYTwo k₀ ω ν} (huC : u ∈ C)
    (hη : η ∈ (-sigmaTwo k₀ ω ν) ∩ hemisphere k₀ (stdLastBasis 2))
    (hσ : σ ∈ sigmaTwo k₀ ω ν ∩ hemisphere k₀ (-stdLastBasis 2))
    (hHη : householderReflect ν η ∈ hemisphere k₀ (stdLastBasis 2))
    (hHσ : householderReflect ν σ ∈ hemisphere k₀ (-stdLastBasis 2))
    (hησ : η - σ ∈ nondegYTwo k₀ ω ν) (hu_eq : u.1 = η - σ) :
    IsFourEdgeComponent k₀ ω ν C := by
  have hnz := nondegYTwo_quadruple_ne_zero hησ
  have hne := nondegYTwo_quadruple_pairwise_ne hν hησ hη.2 hσ.1
  have hHσ_mem := (householderReflect_mem_sigmaTwo_iff hν).2 hσ.1
  have hF0 := couplingSet_sub_eq_pair hη hσ hnz.1
  have hF1 := couplingSet_right_reflect_eq_pair hν hη hσ.1 hHσ hnz.2.1
  have hF2 := couplingSet_left_reflect_eq_pair hν hη.1 hσ hHη hnz.2.2.1
  have hF3 : couplingSet k₀ ω ν (householderReflect ν η - householderReflect ν σ) =
      {η - householderReflect ν σ, householderReflect ν η - σ} := by
    simpa [householderReflect_householderReflect hν, Set.pair_comm] using
      couplingSet_left_reflect_eq_pair hν hη.1 ⟨hHσ_mem, hHσ⟩ hHη
        (by simpa [householderReflect_householderReflect hν] using hnz.2.2.2)
  have hsupp := image_supp_eq_of_four hν huC hη hσ hHσ hησ hu_eq hF0 hF1
    (by intro z hz; rw [hF2] at hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢
        tauto)
    (by intro z hz; rw [hF3] at hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢
        tauto)
  refine ⟨η, hη, σ, hσ, hHη, hHσ, hησ, hsupp, fun a b ha hb ↦
    edge_iff_four_cycle hν hne.1 hne.2.1 hne.2.2.1 hne.2.2.2.1 hne.2.2.2.2.1
      hne.2.2.2.2.2 hF0 hF1 hF2 hF3 ?_ ?_⟩
  · rw [← hsupp]; exact ⟨a, ha, rfl⟩
  · rw [← hsupp]; exact ⟨b, hb, rfl⟩

/-- Classification of connected components of `couplingGraph k₀ ω ν` containing a non-degenerate
vertex in `nondegYTwo k₀ ω ν` (`\label{lem:Zhk}`). -/
theorem connectedComponent_classification_of_mem_nondegYTwo {k₀ : ℝ} {ω ν : Euc 2}
    (hν : ‖ν‖ = 1) {C : (couplingGraph k₀ ω ν).ConnectedComponent}
    (hC : ∃ u ∈ C, u.1 ∈ nondegYTwo k₀ ω ν) :
    IsOneEdgeComponent k₀ ω ν C ∨ IsTwoEdgeComponent k₀ ω ν C ∨
      IsThreeEdgeComponent k₀ ω ν C ∨ IsFourEdgeComponent k₀ ω ν C := by
  rcases hC with ⟨u, huC, hu_nd⟩
  rcases mem_regionYTwo.1 u.2 with ⟨η, hη, σ, hσ, hu_eq⟩
  have hησ : η - σ ∈ nondegYTwo k₀ ω ν := hu_eq ▸ hu_nd
  by_cases hηneg : η ∈ -sigmaTwo k₀ ω ν
  · by_cases hσs : σ ∈ hemisphere k₀ (-stdLastBasis 2) <;>
        by_cases hHσs : householderReflect ν σ ∈ hemisphere k₀ (-stdLastBasis 2)
    · by_cases hHηs : householderReflect ν η ∈ hemisphere k₀ (stdLastBasis 2)
      · right; right; right
        exact isFourEdgeComponent_of hν huC ⟨hηneg, hη⟩ ⟨hσ, hσs⟩ hHηs hHσs hησ hu_eq
      · right; right; left
        exact isThreeEdgeComponent_of hν huC ⟨hηneg, hη⟩ ⟨hσ, hσs⟩ hHηs hHσs hησ hu_eq
    · by_cases hHηs : householderReflect ν η ∈ hemisphere k₀ (stdLastBasis 2)
      · right; right; left
        have h1 : -σ ∈ (-sigmaTwo k₀ ω ν) ∩ hemisphere k₀ (stdLastBasis 2) :=
          ⟨by simpa using hσ, neg_mem_hemisphere_iff.2 hσs⟩
        have h2 : -η ∈ sigmaTwo k₀ ω ν ∩ hemisphere k₀ (-stdLastBasis 2) :=
          ⟨Set.mem_neg.1 hηneg, neg_mem_hemisphere_iff.2 (by simpa using hη)⟩
        have h3 : householderReflect ν (-σ) ∉ hemisphere k₀ (stdLastBasis 2) := by
          rw [householderReflect_neg, neg_mem_hemisphere_iff]; exact hHσs
        have h4 : householderReflect ν (-η) ∈ hemisphere k₀ (-stdLastBasis 2) := by
          rw [householderReflect_neg, neg_mem_hemisphere_iff]; simpa using hHηs
        refine isThreeEdgeComponent_of hν huC h1 h2 h3 h4 ?_ ?_
        · have : -σ - -η = η - σ := by abel
          rw [this]; exact hησ
        · rw [hu_eq]; abel
      · right; left
        exact isTwoEdgeComponent_of hν huC ⟨hηneg, hη⟩ ⟨hσ, hσs⟩ hHηs hHσs hησ hu_eq
    · have hHσ_mem : householderReflect ν σ ∈ sigmaTwo k₀ ω ν :=
        (householderReflect_mem_sigmaTwo_iff hν).2 hσ
      have hne := nondegYTwo_quadruple_pairwise_ne hν hησ hη hσ
      let u₁ : regionYTwo k₀ ω ν := ⟨η - householderReflect ν σ, ⟨η, hη, _, hHσ_mem, rfl⟩⟩
      have hadj01 : (couplingGraph k₀ ω ν).Adj u u₁ := by
        rw [couplingGraph_adj_iff hν, hu_eq]; refine ⟨hne.1, ⟨η, hη, σ, hσ, rfl, rfl⟩⟩
      have hu₁C : u₁ ∈ C := (C.mem_supp_congr_adj hadj01).1 huC
      have hu₁_nd : η - householderReflect ν σ ∈ nondegYTwo k₀ ω ν :=
        mem_nondegYTwo_of_mem_component hν hadj01.reachable hu_nd
      by_cases hHηs : householderReflect ν η ∈ hemisphere k₀ (stdLastBasis 2)
      · right; right; left
        have hneg_Hη : -householderReflect ν η ∈ sigmaTwo k₀ ω ν := by
          rw [← householderReflect_neg]
          exact (householderReflect_mem_sigmaTwo_iff hν).2 (Set.mem_neg.1 hηneg)
        let u₃ : regionYTwo k₀ ω ν :=
          ⟨householderReflect ν η - householderReflect ν σ,
            ⟨-householderReflect ν σ, neg_mem_hemisphere_iff.2 hHσs,
              -householderReflect ν η, hneg_Hη, by abel⟩⟩
        have hadj13 : (couplingGraph k₀ ω ν).Adj u₁ u₃ := by
          rw [couplingGraph_adj_iff hν]
          exact ⟨hne.2.2.2.2.1, ⟨-householderReflect ν σ, neg_mem_hemisphere_iff.2 hHσs,
            -η, Set.mem_neg.1 hηneg, by dsimp [u₁]; abel,
            by dsimp [u₃]; rw [householderReflect_neg]; abel⟩⟩
        have hu₃C : u₃ ∈ C := (C.mem_supp_congr_adj hadj13).1 hu₁C
        have hu₃_nd : (-householderReflect ν σ) - (-householderReflect ν η) ∈
            nondegYTwo k₀ ω ν := by
          have : (-householderReflect ν σ) - (-householderReflect ν η) = u₃.1 := by
            dsimp [u₃]; abel
          rw [this]
          exact mem_nondegYTwo_of_mem_component hν
            (hadj01.reachable.trans hadj13.reachable) hu_nd
        have h1 : -householderReflect ν σ ∈ (-sigmaTwo k₀ ω ν) ∩ hemisphere k₀ (stdLastBasis 2) :=
          ⟨by simpa using hHσ_mem, neg_mem_hemisphere_iff.2 hHσs⟩
        have h2 : -householderReflect ν η ∈ sigmaTwo k₀ ω ν ∩ hemisphere k₀ (-stdLastBasis 2) :=
          ⟨hneg_Hη, neg_mem_hemisphere_iff.2 (by simpa using hHηs)⟩
        have h3 : householderReflect ν (-householderReflect ν σ) ∉
            hemisphere k₀ (stdLastBasis 2) := by
          rw [householderReflect_neg, householderReflect_householderReflect hν,
            neg_mem_hemisphere_iff]
          exact hσs
        have h4 : householderReflect ν (-householderReflect ν η) ∈
            hemisphere k₀ (-stdLastBasis 2) := by
          rw [householderReflect_neg, householderReflect_householderReflect hν,
            neg_mem_hemisphere_iff]
          simpa using hη
        exact isThreeEdgeComponent_of hν hu₃C h1 h2 h3 h4 hu₃_nd (by dsimp [u₃]; abel)
      · right; left
        have h4 : householderReflect ν (householderReflect ν σ) ∉
            hemisphere k₀ (-stdLastBasis 2) := by
          rw [householderReflect_householderReflect hν]; exact hσs
        exact isTwoEdgeComponent_of hν hu₁C ⟨hηneg, hη⟩ ⟨hHσ_mem, hHσs⟩ hHηs h4 hu₁_nd rfl
    · left
      exact isOneEdgeComponent_of hν huC hη hσ (Or.inr ⟨hσs, hHσs⟩) hησ hu_eq
  · left
    exact isOneEdgeComponent_of hν huC hη hσ (Or.inl hηneg) hησ hu_eq

private lemma not_three_pairwise_ne_in_pair {α : Type*} {a b x y z : α}
    (hx : x ∈ ({a, b} : Set α)) (hy : y ∈ ({a, b} : Set α)) (hz : z ∈ ({a, b} : Set α))
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) : False := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;>
    first | exact hxy rfl | exact hxz rfl | exact hyz rfl

private lemma not_four_pairwise_ne_in_triple {α : Type*} {a b c w x y z : α}
    (hw : w ∈ ({a, b, c} : Set α)) (hx : x ∈ ({a, b, c} : Set α))
    (hy : y ∈ ({a, b, c} : Set α)) (hz : z ∈ ({a, b, c} : Set α))
    (hwx : w ≠ x) (hwy : w ≠ y) (hwz : w ≠ z)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) : False := by
  rcases hw with rfl | rfl | rfl <;> rcases hx with rfl | rfl | rfl <;>
      rcases hy with rfl | rfl | rfl <;> rcases hz with rfl | rfl | rfl <;>
    first
      | exact hwx rfl | exact hwy rfl | exact hwz rfl
      | exact hxy rfl | exact hxz rfl | exact hyz rfl

/-- Mutual exclusivity of the four connected-component shapes in
`connectedComponent_classification_of_mem_nondegYTwo` (`\label{lem:Zhk}`). -/
theorem connectedComponent_cases_mutually_exclusive {k₀ : ℝ} {ω ν : Euc 2} (hν : ‖ν‖ = 1)
    (C : (couplingGraph k₀ ω ν).ConnectedComponent) :
    ¬ (IsOneEdgeComponent k₀ ω ν C ∧ IsTwoEdgeComponent k₀ ω ν C) ∧
      ¬ (IsOneEdgeComponent k₀ ω ν C ∧ IsThreeEdgeComponent k₀ ω ν C) ∧
      ¬ (IsOneEdgeComponent k₀ ω ν C ∧ IsFourEdgeComponent k₀ ω ν C) ∧
      ¬ (IsTwoEdgeComponent k₀ ω ν C ∧ IsThreeEdgeComponent k₀ ω ν C) ∧
      ¬ (IsTwoEdgeComponent k₀ ω ν C ∧ IsFourEdgeComponent k₀ ω ν C) ∧
      ¬ (IsThreeEdgeComponent k₀ ω ν C ∧ IsFourEdgeComponent k₀ ω ν C) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨⟨_, _, _, _, _, _, hsupp1, _⟩, ⟨η₂, hη₂, σ₂, hσ₂, _, _, hnd2, hsupp2, _⟩⟩
    have hne := nondegYTwo_quadruple_pairwise_ne hν hnd2 hη₂.2 hσ₂.1
    rw [hsupp1] at hsupp2
    exact not_three_pairwise_ne_in_pair (hsupp2.symm.subset (by simp))
      (hsupp2.symm.subset (by simp)) (hsupp2.symm.subset (by simp)) hne.1 hne.2.1 hne.2.2.2.1
  · rintro ⟨⟨_, _, _, _, _, _, hsupp1, _⟩, ⟨η₃, hη₃, σ₃, hσ₃, _, _, hnd3, hsupp3, _⟩⟩
    have hne := nondegYTwo_quadruple_pairwise_ne hν hnd3 hη₃.2 hσ₃.1
    rw [hsupp1] at hsupp3
    exact not_three_pairwise_ne_in_pair (hsupp3.symm.subset (by simp))
      (hsupp3.symm.subset (by simp)) (hsupp3.symm.subset (by simp)) hne.1 hne.2.1 hne.2.2.2.1
  · rintro ⟨⟨_, _, _, _, _, _, hsupp1, _⟩, ⟨η₄, hη₄, σ₄, hσ₄, _, _, hnd4, hsupp4, _⟩⟩
    have hne := nondegYTwo_quadruple_pairwise_ne hν hnd4 hη₄.2 hσ₄.1
    rw [hsupp1] at hsupp4
    exact not_three_pairwise_ne_in_pair (hsupp4.symm.subset (by simp))
      (hsupp4.symm.subset (by simp)) (hsupp4.symm.subset (by simp)) hne.1 hne.2.1 hne.2.2.2.1
  · rintro ⟨⟨_, _, _, _, _, _, _, hsupp2, _⟩, ⟨η₃, hη₃, σ₃, hσ₃, _, _, hnd3, hsupp3, _⟩⟩
    have hne := nondegYTwo_quadruple_pairwise_ne hν hnd3 hη₃.2 hσ₃.1
    rw [hsupp2] at hsupp3
    exact not_four_pairwise_ne_in_triple (hsupp3.symm.subset (by simp))
      (hsupp3.symm.subset (by simp)) (hsupp3.symm.subset (by simp))
      (hsupp3.symm.subset (by simp))
      hne.1 hne.2.1 hne.2.2.1 hne.2.2.2.1 hne.2.2.2.2.1 hne.2.2.2.2.2
  · rintro ⟨⟨_, _, _, _, _, _, _, hsupp2, _⟩, ⟨η₄, hη₄, σ₄, hσ₄, _, _, hnd4, hsupp4, _⟩⟩
    have hne := nondegYTwo_quadruple_pairwise_ne hν hnd4 hη₄.2 hσ₄.1
    rw [hsupp2] at hsupp4
    exact not_four_pairwise_ne_in_triple (hsupp4.symm.subset (by simp))
      (hsupp4.symm.subset (by simp)) (hsupp4.symm.subset (by simp))
      (hsupp4.symm.subset (by simp))
      hne.1 hne.2.1 hne.2.2.1 hne.2.2.2.1 hne.2.2.2.2.1 hne.2.2.2.2.2
  · rintro ⟨⟨η₃, hη₃, σ₃, hσ₃, _, _, hnd3, hsupp3, hedge3⟩,
        ⟨η₄, hη₄, σ₄, hσ₄, _, _, hnd4, hsupp4, hedge4⟩⟩
    have hne3 := nondegYTwo_quadruple_pairwise_ne hν hnd3 hη₃.2 hσ₃.1
    have hne4 := nondegYTwo_quadruple_pairwise_ne hν hnd4 hη₄.2 hσ₄.1
    have ha_ex : ∃ a ∈ C, a.1 = householderReflect ν η₃ - σ₃ := by
      have hm : householderReflect ν η₃ - σ₃ ∈ Subtype.val '' C.supp := by rw [hsupp3]; simp
      exact hm
    rcases ha_ex with ⟨a, haC, ha_eq⟩
    have get_vertex : ∀ x ∈ ({η₄ - σ₄, η₄ - householderReflect ν σ₄,
        householderReflect ν η₄ - σ₄,
        householderReflect ν η₄ - householderReflect ν σ₄} : Set (Euc 2)),
        ∃ v ∈ C, v.1 = x := by
      intro x hx; exact (by rw [hsupp4]; exact hx : x ∈ Subtype.val '' C.supp)
    obtain ⟨v₀, hv₀C, hv₀⟩ := get_vertex (η₄ - σ₄) (by simp)
    obtain ⟨v₁, hv₁C, hv₁⟩ := get_vertex (η₄ - householderReflect ν σ₄) (by simp)
    obtain ⟨v₂, hv₂C, hv₂⟩ := get_vertex (householderReflect ν η₄ - σ₄) (by simp)
    obtain ⟨v₃, hv₃C, hv₃⟩ :=
      get_vertex (householderReflect ν η₄ - householderReflect ν σ₄) (by simp)
    have two_nbrs : ∃ b₁ ∈ C, ∃ b₂ ∈ C, b₁.1 ≠ b₂.1 ∧
        (couplingGraph k₀ ω ν).Adj a b₁ ∧ (couplingGraph k₀ ω ν).Adj a b₂ := by
      have ha4 : a.1 ∈ ({η₄ - σ₄, η₄ - householderReflect ν σ₄, householderReflect ν η₄ - σ₄,
          householderReflect ν η₄ - householderReflect ν σ₄} : Set (Euc 2)) := by
        rw [← hsupp4]; exact ⟨a, haC, rfl⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha4
      rcases ha4 with h0 | h1 | h2 | h3
      · refine ⟨v₁, hv₁C, v₂, hv₂C, ?_, ?_, ?_⟩
        · rw [hv₁, hv₂]; exact hne4.2.2.2.1
        · rw [hedge4 a v₁ haC hv₁C, h0, hv₁]; simp
        · rw [hedge4 a v₂ haC hv₂C, h0, hv₂]; simp
      · refine ⟨v₀, hv₀C, v₃, hv₃C, ?_, ?_, ?_⟩
        · rw [hv₀, hv₃]; exact hne4.2.2.1
        · rw [hedge4 a v₀ haC hv₀C, h1, hv₀]; simp
        · rw [hedge4 a v₃ haC hv₃C, h1, hv₃]; simp
      · refine ⟨v₀, hv₀C, v₃, hv₃C, ?_, ?_, ?_⟩
        · rw [hv₀, hv₃]; exact hne4.2.2.1
        · rw [hedge4 a v₀ haC hv₀C, h2, hv₀]; simp
        · rw [hedge4 a v₃ haC hv₃C, h2, hv₃]; simp
      · refine ⟨v₁, hv₁C, v₂, hv₂C, ?_, ?_, ?_⟩
        · rw [hv₁, hv₂]; exact hne4.2.2.2.1
        · rw [hedge4 a v₁ haC hv₁C, h3, hv₁]; simp
        · rw [hedge4 a v₂ haC hv₂C, h3, hv₂]; simp
    rcases two_nbrs with ⟨b₁, hb₁C, b₂, hb₂C, hne_b, hadj1, hadj2⟩
    have hb₁_eq : b₁.1 = η₃ - σ₃ := by
      rw [hedge3 a b₁ haC hb₁C, ha_eq] at hadj1
      simpa [hne3.2.1.symm, hne3.2.2.2.1.symm, hne3.2.2.2.2.symm] using hadj1
    have hb₂_eq : b₂.1 = η₃ - σ₃ := by
      rw [hedge3 a b₂ haC hb₂C, ha_eq] at hadj2
      simpa [hne3.2.1.symm, hne3.2.2.2.1.symm, hne3.2.2.2.2.symm] using hadj2
    exact hne_b (hb₁_eq.trans hb₂_eq.symm)

/-! ### Hemisphere intersections and `𝒴₁ ∩ 𝒴₂` (`\label{lem:int_circles}`, `\label{lem:intY}`) -/

/-- Intersection of two translated upper semicircles in `Euc 2` with distinct centers on
`Metric.sphere 0 k₀` (`\label{lem:int_circles}`). -/
theorem inter_translate_hemisphere_two {k₀ : ℝ} {σ₁ σ₂ : Euc 2}
    (hσ₁ : σ₁ ∈ Metric.sphere (0 : Euc 2) k₀) (hσ₂ : σ₂ ∈ Metric.sphere (0 : Euc 2) k₀)
    (hne : σ₁ ≠ σ₂) :
    (σ₁ ∈ hemisphere k₀ (stdLastBasis 2) ∧ σ₂ ∈ hemisphere k₀ (stdLastBasis 2) →
      ((fun x ↦ x + σ₁) '' hemisphere k₀ (stdLastBasis 2)) ∩
        ((fun x ↦ x + σ₂) '' hemisphere k₀ (stdLastBasis 2)) = {σ₁ + σ₂}) ∧
    (σ₁ ∈ hemisphere k₀ (-stdLastBasis 2) ∧ σ₂ ∈ hemisphere k₀ (-stdLastBasis 2) →
      ((fun x ↦ x + σ₁) '' hemisphere k₀ (stdLastBasis 2)) ∩
        ((fun x ↦ x + σ₂) '' hemisphere k₀ (stdLastBasis 2)) = {0}) ∧
    (¬ (σ₁ ∈ hemisphere k₀ (stdLastBasis 2) ∧ σ₂ ∈ hemisphere k₀ (stdLastBasis 2)) →
      ¬ (σ₁ ∈ hemisphere k₀ (-stdLastBasis 2) ∧ σ₂ ∈ hemisphere k₀ (-stdLastBasis 2)) →
      ((fun x ↦ x + σ₁) '' hemisphere k₀ (stdLastBasis 2)) ∩
        ((fun x ↦ x + σ₂) '' hemisphere k₀ (stdLastBasis 2)) = ∅) := by
  have hn₁ : ‖σ₁‖ = k₀ := by simpa [Metric.mem_sphere, dist_zero_right] using hσ₁
  have hn₂ : ‖σ₂‖ = k₀ := by simpa [Metric.mem_sphere, dist_zero_right] using hσ₂
  have hdisj : ¬ ((σ₁ ∈ hemisphere k₀ (stdLastBasis 2) ∧ σ₂ ∈ hemisphere k₀ (stdLastBasis 2)) ∧
      (σ₁ ∈ hemisphere k₀ (-stdLastBasis 2) ∧ σ₂ ∈ hemisphere k₀ (-stdLastBasis 2))) := by
    rintro ⟨⟨h1, _⟩, ⟨h2, _⟩⟩
    have p1 := inner_pos_of_mem_hemisphere h1
    have p2 := inner_pos_of_mem_hemisphere h2
    rw [inner_neg_right] at p2
    linarith
  have mem_iff : ∀ y : Euc 2,
      y ∈ ((fun x ↦ x + σ₁) '' hemisphere k₀ (stdLastBasis 2)) ∩
          ((fun x ↦ x + σ₂) '' hemisphere k₀ (stdLastBasis 2)) ↔
        (y = σ₁ + σ₂ ∧ σ₁ ∈ hemisphere k₀ (stdLastBasis 2) ∧
          σ₂ ∈ hemisphere k₀ (stdLastBasis 2)) ∨
        (y = 0 ∧ σ₁ ∈ hemisphere k₀ (-stdLastBasis 2) ∧
          σ₂ ∈ hemisphere k₀ (-stdLastBasis 2)) := by
    intro y
    constructor
    · rintro ⟨⟨η₁, hη₁, rfl⟩, ⟨η₂, hη₂, h2⟩⟩
      by_cases hy0 : η₁ + σ₁ = 0
      · right
        refine ⟨hy0, neg_mem_hemisphere_iff.1 ?_, neg_mem_hemisphere_iff.1 ?_⟩
        · have : -σ₁ = η₁ := (eq_neg_of_add_eq_zero_left hy0).symm
          rwa [this]
        · have : -σ₂ = η₂ := by
            refine (eq_neg_of_add_eq_zero_left ?_).symm
            rw [← hy0]; exact h2
          rwa [this]
      · left
        have hη₁n : ‖η₁‖ = k₀ := norm_eq_of_mem_hemisphere hη₁
        have hη₂n : ‖η₂‖ = k₀ := norm_eq_of_mem_hemisphere hη₂
        have hdiff1 : η₁ - (-σ₁) = η₁ + σ₁ := by abel
        have hdiff2 : η₂ - (-σ₂) = η₁ + σ₁ := by rw [sub_neg_eq_add]; exact h2
        rcases two_dim_sphere_diff_eq_cases hy0 hη₁n (by simpa using hn₁) hη₂n
            (by simpa using hn₂) hdiff1 hdiff2 with ⟨_, hneg⟩ | ⟨hη2_eq, hneg⟩
        · exact absurd (neg_inj.1 hneg).symm hne
        · have hη₁_eq : η₁ = σ₂ := by
            have := congrArg Neg.neg hneg
            simpa using this.symm
          have hσ₁_mem : σ₁ ∈ hemisphere k₀ (stdLastBasis 2) := by
            simpa [hη2_eq] using hη₂
          refine ⟨by rw [hη₁_eq, add_comm], hσ₁_mem, hη₁_eq ▸ hη₁⟩
    · rintro (⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩)
      · exact ⟨⟨σ₂, h2, add_comm σ₂ σ₁⟩, ⟨σ₁, h1, rfl⟩⟩
      · exact ⟨⟨-σ₁, neg_mem_hemisphere_iff.2 h1, neg_add_cancel σ₁⟩,
          ⟨-σ₂, neg_mem_hemisphere_iff.2 h2, neg_add_cancel σ₂⟩⟩
  refine ⟨fun hup ↦ ?_, fun hlow ↦ ?_, fun hup hlow ↦ ?_⟩
  · ext y
    rw [mem_iff]
    simp only [Set.mem_singleton_iff]
    exact ⟨fun h ↦ h.elim And.left fun h ↦ absurd ⟨hup, h.2⟩ hdisj, fun h ↦ Or.inl ⟨h, hup⟩⟩
  · ext y
    rw [mem_iff]
    simp only [Set.mem_singleton_iff]
    exact ⟨fun h ↦ h.elim (fun h ↦ absurd ⟨h.2, hlow⟩ hdisj) And.left,
      fun h ↦ Or.inr ⟨h, hlow⟩⟩
  · ext y
    rw [mem_iff]
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro (⟨_, h⟩ | ⟨_, h⟩) <;> [exact hup h; exact hlow h]

/-- Characterization of `(regionYOne k₀ ω ν ∩ regionYTwo k₀ ω ν) \ {0}` (`\label{lem:intY}`). -/
theorem regionYOne_inter_regionYTwo_sdiff_zero (k₀ : ℝ) (ω ν : Euc 2) :
    (regionYOne k₀ ω ν ∩ regionYTwo k₀ ω ν) \ {0} =
      {y | ∃ η ∈ (-sigmaOne k₀ ω ν) ∩ hemisphere k₀ (stdLastBasis 2),
        ∃ σ ∈ sigmaTwo k₀ ω ν ∩ hemisphere k₀ (-stdLastBasis 2), y = η - σ} := by
  ext y
  simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨⟨η₁, hη₁, σ₁, hσ₁, hy1⟩, ⟨η₂, hη₂, σ₂, hσ₂, hy2⟩⟩, hy0⟩
    have hne : -σ₁ ≠ -σ₂ := fun heq ↦
      (Set.disjoint_left.1 (disjoint_sigmaOne_sigmaTwo k₀ ω ν)) (neg_inj.1 heq ▸ hσ₁) hσ₂
    have h1 : -σ₁ ∈ Metric.sphere (0 : Euc 2) k₀ := by
      simpa [Metric.mem_sphere, dist_zero_right] using
        norm_eq_of_mem_hemisphere (sigmaOne_subset_hemisphere _ _ _ hσ₁)
    have h2 : -σ₂ ∈ Metric.sphere (0 : Euc 2) k₀ := by
      simpa [Metric.mem_sphere, dist_zero_right] using
        norm_eq_of_mem_hemisphere (sigmaTwo_subset_hemisphere _ _ _ hσ₂)
    have hy_int : y ∈ ((fun x ↦ x + (-σ₁)) '' hemisphere k₀ (stdLastBasis 2)) ∩
        ((fun x ↦ x + (-σ₂)) '' hemisphere k₀ (stdLastBasis 2)) := by
      refine ⟨⟨η₁, hη₁, ?_⟩, ⟨η₂, hη₂, ?_⟩⟩
      · change η₁ + -σ₁ = y; rw [hy1]; abel
      · change η₂ + -σ₂ = y; rw [hy2]; abel
    have hint := inter_translate_hemisphere_two h1 h2 hne
    by_cases hup : -σ₁ ∈ hemisphere k₀ (stdLastBasis 2) ∧ -σ₂ ∈ hemisphere k₀ (stdLastBasis 2)
    · rw [hint.1 hup] at hy_int
      rcases hy_int with rfl
      refine ⟨-σ₁, ⟨Set.mem_neg.2 (by simpa using hσ₁), hup.1⟩,
        σ₂, ⟨hσ₂, neg_mem_hemisphere_iff.1 hup.2⟩, by abel⟩
    · by_cases hlow : -σ₁ ∈ hemisphere k₀ (-stdLastBasis 2) ∧
          -σ₂ ∈ hemisphere k₀ (-stdLastBasis 2)
      · rw [hint.2.1 hlow] at hy_int
        exact absurd hy_int hy0
      · rw [hint.2.2 hup hlow] at hy_int
        exact absurd hy_int (Set.notMem_empty y)
  · rintro ⟨η, ⟨hη1, hη2⟩, σ, ⟨hσ1, hσ2⟩, rfl⟩
    refine ⟨⟨⟨-σ, neg_mem_hemisphere_iff.2 hσ2, -η, Set.mem_neg.1 hη1, by abel⟩,
      ⟨η, hη2, σ, hσ1, rfl⟩⟩, ?_⟩
    intro h0
    have p1 := inner_pos_of_mem_hemisphere hη2
    have p2 := inner_pos_of_mem_hemisphere hσ2
    rw [inner_neg_right] at p2
    have p3 : ⟪η - σ, stdLastBasis 2⟫_ℝ = 0 := by rw [h0, inner_zero_left]
    rw [inner_sub_left] at p3
    linarith

/-- Full characterization of `regionYOne k₀ ω ν ∩ regionYTwo k₀ ω ν` including `0`
(`\label{lem:intY}`). -/
theorem regionYOne_inter_regionYTwo_eq (k₀ : ℝ) (ω ν : Euc 2) :
    ((sigmaOne k₀ ω ν ∩ hemisphere k₀ (stdLastBasis 2)).Nonempty ∧
        (sigmaTwo k₀ ω ν ∩ hemisphere k₀ (stdLastBasis 2)).Nonempty →
      regionYOne k₀ ω ν ∩ regionYTwo k₀ ω ν =
        insert 0 {y | ∃ η ∈ (-sigmaOne k₀ ω ν) ∩ hemisphere k₀ (stdLastBasis 2),
          ∃ σ ∈ sigmaTwo k₀ ω ν ∩ hemisphere k₀ (-stdLastBasis 2), y = η - σ}) ∧
    (¬ ((sigmaOne k₀ ω ν ∩ hemisphere k₀ (stdLastBasis 2)).Nonempty ∧
        (sigmaTwo k₀ ω ν ∩ hemisphere k₀ (stdLastBasis 2)).Nonempty) →
      regionYOne k₀ ω ν ∩ regionYTwo k₀ ω ν =
        {y | ∃ η ∈ (-sigmaOne k₀ ω ν) ∩ hemisphere k₀ (stdLastBasis 2),
          ∃ σ ∈ sigmaTwo k₀ ω ν ∩ hemisphere k₀ (-stdLastBasis 2), y = η - σ}) := by
  have h0_iff : 0 ∈ regionYOne k₀ ω ν ∩ regionYTwo k₀ ω ν ↔
      (sigmaOne k₀ ω ν ∩ hemisphere k₀ (stdLastBasis 2)).Nonempty ∧
        (sigmaTwo k₀ ω ν ∩ hemisphere k₀ (stdLastBasis 2)).Nonempty := by
    constructor
    · rintro ⟨⟨η₁, hη₁, σ₁, hσ₁, h1⟩, ⟨η₂, hη₂, σ₂, hσ₂, h2⟩⟩
      exact ⟨⟨σ₁, hσ₁, eq_of_sub_eq_zero h1.symm ▸ hη₁⟩,
        ⟨σ₂, hσ₂, eq_of_sub_eq_zero h2.symm ▸ hη₂⟩⟩
    · rintro ⟨⟨σ₁, hσ₁, h1⟩, ⟨σ₂, hσ₂, h2⟩⟩
      exact ⟨⟨σ₁, h1, σ₁, hσ₁, (sub_self σ₁).symm⟩, ⟨σ₂, h2, σ₂, hσ₂, (sub_self σ₂).symm⟩⟩
  have hsdiff := regionYOne_inter_regionYTwo_sdiff_zero k₀ ω ν
  refine ⟨fun hne ↦ ?_, fun hne ↦ ?_⟩
  · ext y
    by_cases hy0 : y = 0
    · subst hy0
      exact iff_of_true (h0_iff.2 hne) (Set.mem_insert 0 _)
    · have hmem : y ∈ regionYOne k₀ ω ν ∩ regionYTwo k₀ ω ν ↔
          y ∈ (regionYOne k₀ ω ν ∩ regionYTwo k₀ ω ν) \ {0} := by
        simp [hy0]
      rw [hmem, hsdiff]
      exact (Set.mem_insert_iff.trans (or_iff_right hy0)).symm
  · ext y
    by_cases hy0 : y = 0
    · subst hy0
      have h0not : (0 : Euc 2) ∉ regionYOne k₀ ω ν ∩ regionYTwo k₀ ω ν := by rwa [h0_iff]
      have h0notR : (0 : Euc 2) ∉ {y | ∃ η ∈ (-sigmaOne k₀ ω ν) ∩ hemisphere k₀ (stdLastBasis 2),
          ∃ σ ∈ sigmaTwo k₀ ω ν ∩ hemisphere k₀ (-stdLastBasis 2), y = η - σ} := by
        rw [← hsdiff]; simp
      exact iff_of_false h0not h0notR
    · have hmem : y ∈ regionYOne k₀ ω ν ∩ regionYTwo k₀ ω ν ↔
          y ∈ (regionYOne k₀ ω ν ∩ regionYTwo k₀ ω ν) \ {0} := by
        simp [hy0]
      rw [hmem, hsdiff]

/-! ### Graph components meeting `𝒴₁` (`\label{prop:vertexY1}`) -/

/-- Any connected component `C` of `couplingGraph k₀ ω ν` containing a vertex of `nondegYTwo k₀ ω ν`
and a vertex in `regionYOne k₀ ω ν` is a two-vertex, one-edge component `{η - σ, η - H_ν σ}`
with `η ∈ (-Σ₁) ∩ S_{e₂}` and `σ ∈ Σ₂ ∩ S_{-e₂}`, and `C ⊆ regionYOne` iff `H_ν σ ∈ S_{-e₂}`
(`\label{prop:vertexY1}`). -/
theorem component_inter_regionYOne_eq {k₀ : ℝ} {ω ν : Euc 2} (hν : ‖ν‖ = 1)
    {C : (couplingGraph k₀ ω ν).ConnectedComponent}
    (hC : ∃ u ∈ C, u.1 ∈ nondegYTwo k₀ ω ν)
    (hY1 : ∃ v ∈ C, v.1 ∈ regionYOne k₀ ω ν) :
    ∃ η ∈ (-sigmaOne k₀ ω ν) ∩ hemisphere k₀ (stdLastBasis 2),
      ∃ σ ∈ sigmaTwo k₀ ω ν ∩ hemisphere k₀ (-stdLastBasis 2),
        η - σ ∈ nondegYTwo k₀ ω ν ∧
        η - σ ≠ η - householderReflect ν σ ∧
        Subtype.val '' C.supp = {η - σ, η - householderReflect ν σ} ∧
        (∀ a b : regionYTwo k₀ ω ν, a ∈ C → b ∈ C →
          ((couplingGraph k₀ ω ν).Adj a b ↔
            (a.1 = η - σ ∧ b.1 = η - householderReflect ν σ) ∨
            (a.1 = η - householderReflect ν σ ∧ b.1 = η - σ))) ∧
        (Subtype.val '' C.supp ⊆ regionYOne k₀ ω ν ↔
          householderReflect ν σ ∈ hemisphere k₀ (-stdLastBasis 2)) := by
  rcases hC with ⟨u, huC, hu_nd⟩
  rcases hY1 with ⟨v, hvC, hv_Y1⟩
  have hv_nd : v.1 ∈ nondegYTwo k₀ ω ν :=
    mem_nondegYTwo_of_mem_component hν (C.reachable_of_mem_supp huC hvC) hu_nd
  have hv_nz : v.1 ≠ 0 := by
    intro h0
    have hinner := (mem_nondegYTwo.1 hv_nd).2.2.2.1
    rw [h0, inner_zero_left] at hinner
    exact hinner rfl
  have hv_int : v.1 ∈ (regionYOne k₀ ω ν ∩ regionYTwo k₀ ω ν) \ {0} := ⟨⟨hv_Y1, v.2⟩, hv_nz⟩
  rw [regionYOne_inter_regionYTwo_sdiff_zero] at hv_int
  rcases hv_int with ⟨η, hη, σ, hσ, hv_eq⟩
  have hη_not_S2 : η ∉ -sigmaTwo k₀ ω ν := fun hmem ↦
    (Set.disjoint_left.1 (disjoint_sigmaOne_sigmaTwo k₀ ω ν))
      (Set.mem_neg.1 hη.1) (Set.mem_neg.1 hmem)
  have hησ_nd : η - σ ∈ nondegYTwo k₀ ω ν := hv_eq ▸ hv_nd
  have hne := nondegYTwo_quadruple_pairwise_ne hν hησ_nd hη.2 hσ.1
  obtain ⟨hsupp_eq, hedge_eq⟩ :=
    isOneEdgeComponent_supp_and_adj_of hν hvC hη.2 hσ.1 (Or.inl hη_not_S2) hησ_nd hv_eq
  refine ⟨η, hη, σ, hσ, hησ_nd, hne.1, hsupp_eq, hedge_eq, ?_⟩
  constructor
  · intro hsub
    have hmem_Y1 : η - householderReflect ν σ ∈ regionYOne k₀ ω ν :=
      hsub (by rw [hsupp_eq]; simp)
    have hnz1 : η - householderReflect ν σ ≠ 0 := (nondegYTwo_quadruple_ne_zero hησ_nd).2.1
    have hmem_Y2 : η - householderReflect ν σ ∈ regionYTwo k₀ ω ν :=
      ⟨η, hη.2, householderReflect ν σ, (householderReflect_mem_sigmaTwo_iff hν).2 hσ.1, rfl⟩
    have hint1 : η - householderReflect ν σ ∈ (regionYOne k₀ ω ν ∩ regionYTwo k₀ ω ν) \ {0} :=
      ⟨⟨hmem_Y1, hmem_Y2⟩, hnz1⟩
    rw [regionYOne_inter_regionYTwo_sdiff_zero] at hint1
    rcases hint1 with ⟨η₁, hη₁, σ₁, hσ₁, heq⟩
    have hηn : ‖η‖ = k₀ := norm_eq_of_mem_hemisphere hη.2
    have hHσn : ‖householderReflect ν σ‖ = k₀ := by
      rw [norm_householderReflect hν]
      exact norm_eq_of_mem_hemisphere (sigmaTwo_subset_hemisphere _ _ _ hσ.1)
    have hη₁n : ‖η₁‖ = k₀ := norm_eq_of_mem_hemisphere hη₁.2
    have hσ₁n : ‖σ₁‖ = k₀ :=
      norm_eq_of_mem_hemisphere (sigmaTwo_subset_hemisphere _ _ _ hσ₁.1)
    rcases two_dim_sphere_diff_eq_cases hnz1 hηn hHσn hη₁n hσ₁n rfl heq.symm with
      ⟨_, hσ_eq⟩ | ⟨hneg_eq, _⟩
    · exact hσ_eq ▸ hσ₁.2
    · exfalso
      have hHσ_mem : householderReflect ν σ ∈ sigmaTwo k₀ ω ν :=
        (householderReflect_mem_sigmaTwo_iff hν).2 hσ.1
      have hHσ_S1 : householderReflect ν σ ∈ sigmaOne k₀ ω ν := by
        have := Set.mem_neg.1 hη₁.1
        rw [hneg_eq, neg_neg] at this
        exact this
      exact (Set.disjoint_left.1 (disjoint_sigmaOne_sigmaTwo k₀ ω ν)) hHσ_S1 hHσ_mem
  · intro hHσ_hem
    rw [hsupp_eq]
    rintro x (rfl | rfl)
    · exact hv_eq ▸ hv_Y1
    · exact ⟨-householderReflect ν σ, neg_mem_hemisphere_iff.2 hHσ_hem,
        -η, Set.mem_neg.1 hη.1, by abel⟩

end Papers.arxiv_2602_17344

end
