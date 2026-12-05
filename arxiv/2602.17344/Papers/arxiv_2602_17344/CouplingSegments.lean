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

public import Mathlib.Analysis.Convex.Segment
public import Papers.arxiv_2602_17344.Defs

import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import Papers.arxiv_2602_17344.CouplingSets

/-!
# Line Segments and Overlapping Shifted Coupling Sets

Closed-interval and closed-segment structure of `Λ_y` and `L_y`, relative openness of the coupling
set `F_y` inside `L_y` (`\label{lem:Ly}`), and overlapping open segments of shifted coupling sets
`F_y ∩ F_{ỹ}` along `y + ℝν` in dimensions `d ≥ 3` (repaired `\label{lem:openBy}`).

## Main declarations

* `segmentLine_eq_image`, `isCompact_segmentLambda`, `isClosed_segmentLambda`,
  `isCompact_segmentLine`, `isClosed_segmentLine`: explicit sphere-intersection image formula and
  compactness/closedness of `Λ_y` and `L_y`.
* `isPreconnected_segmentLambda`, `ordConnected_segmentLambda`, `segmentLambda_eq_Icc`,
  `exists_segmentLambda_eq_Icc`, `convex_segmentLine`, `exists_segmentLine_eq_segment`: closed
  interval structure of `Λ_y` and closed line-segment structure of `L_y` for `d ≥ 3`.
* `couplingSet_subset_segmentLine`, `isOpen_preimage_couplingSet_segmentLine`,
  `exists_isOpen_couplingSet_eq_segmentLine_inter`: inclusion `F_y ⊆ L_y` and relative openness of
  `F_y` inside `L_y`.
* `couplingSet_subset_singleton_zero_of_mem_span_sdiff_zero`,
  `exists_ne_couplingSet_inter_openSegment`, `exists_couplingSet_inter_openSegment`: existence of
  a shifted point `ỹ` on `y + ℝν` whose coupling set intersects `F_y` in a non-empty open line
  segment when `d ≥ 3`.

## Source correspondence

`coupling.tex`:
* `\label{lem:Ly}`, `\label{eq:Ly}`, `\label{eq:Lambday}` (`coupling.tex:224-249`):
  `segmentLine_eq_image`, `isCompact_segmentLambda`, `isClosed_segmentLambda`,
  `isCompact_segmentLine`, `isClosed_segmentLine`, `isPreconnected_segmentLambda`,
  `ordConnected_segmentLambda`, `segmentLambda_eq_Icc`, `exists_segmentLambda_eq_Icc`,
  `convex_segmentLine`, `exists_segmentLine_eq_segment`, `couplingSet_subset_segmentLine`,
  `isOpen_preimage_couplingSet_segmentLine`, `exists_isOpen_couplingSet_eq_segmentLine_inter`.
* `\label{lem:openBy}` (`coupling.tex:255-280`, with repaired hypothesis):
  `couplingSet_subset_singleton_zero_of_mem_span_sdiff_zero`,
  `exists_couplingSet_inter_openSegment`, `exists_ne_couplingSet_inter_openSegment`.

-/

@[expose] public section

open scoped InnerProductSpace RealInnerProductSpace Topology Pointwise

namespace Papers.arxiv_2602_17344

/-! ### Geometric and linear-algebraic helpers -/

private lemma norm_unit_smul {d : ℕ} {v : Euc d} (hv : v ≠ 0) : ‖(1 / ‖v‖) • v‖ = 1 := by
  rw [norm_smul, Real.norm_of_nonneg (one_div_nonneg.2 (norm_nonneg v)),
    one_div_mul_cancel (norm_ne_zero_iff.2 hv)]

private lemma norm_smul_unit_smul {d : ℕ} {v : Euc d} (hv : v ≠ 0) :
    ‖v‖ • ((1 / ‖v‖) • v) = v := by
  rw [smul_smul, mul_one_div, div_self (norm_ne_zero_iff.2 hv), one_smul]

private lemma inner_proj_sub_self {d : ℕ} {w e : Euc d} (he : ‖e‖ = 1) :
    ⟪w - ⟪w, e⟫_ℝ • e, e⟫_ℝ = 0 := by
  rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he]; ring

private lemma norm_sub_proj_sq {d : ℕ} {w e : Euc d} (he : ‖e‖ = 1) :
    ‖w - ⟪w, e⟫_ℝ • e‖ ^ 2 = ‖w‖ ^ 2 - ⟪w, e⟫_ℝ ^ 2 := by
  rw [norm_sub_sq_real, norm_smul, real_inner_smul_right, he, mul_one, Real.norm_eq_abs, sq_abs]
  ring

private lemma norm_add_sq_ortho {d : ℕ} {x y : Euc d} (hxy : ⟪x, y⟫_ℝ = 0) :
    ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by rw [norm_add_sq_real, hxy]; ring

private lemma norm_add_three_ortho_sq {d : ℕ} {e₀ e₁ e₂ : Euc d}
    (h0 : ‖e₀‖ = 1) (h1 : ‖e₁‖ = 1) (h2 : ‖e₂‖ = 1)
    (h01 : ⟪e₀, e₁⟫_ℝ = 0) (h02 : ⟪e₀, e₂⟫_ℝ = 0) (h12 : ⟪e₁, e₂⟫_ℝ = 0) (a b c : ℝ) :
    ‖a • e₀ + b • e₁ + c • e₂‖ ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 := by
  have hab : ⟪a • e₀, b • e₁⟫_ℝ = 0 := by
    rw [real_inner_smul_left, real_inner_smul_right, h01, mul_zero, mul_zero]
  have habc : ⟪a • e₀ + b • e₁, c • e₂⟫_ℝ = 0 := by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_right, h02, h12]; ring
  rw [norm_add_sq_ortho habc, norm_add_sq_ortho hab, norm_smul, norm_smul, norm_smul, h0, h1, h2,
    mul_one, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
    sq_abs, sq_abs, sq_abs]

private lemma mid_inner_eq_zero_and_norm_sq {d : ℕ} {k₀ : ℝ} {y σ : Euc d}
    (hσ : ‖σ‖ = k₀) (hη : ‖σ + y‖ = k₀) :
    ⟪σ + (1 / 2 : ℝ) • y, y⟫_ℝ = 0 ∧ ‖σ + (1 / 2 : ℝ) • y‖ ^ 2 = k₀ ^ 2 - ‖y‖ ^ 2 / 4 := by
  have hsum_sq := norm_add_sq_real σ y
  rw [hσ, hη] at hsum_sq
  have hinner : ⟪σ, y⟫_ℝ = -(‖y‖ ^ 2 / 2) := by linarith
  refine ⟨by rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hinner]; ring,
    by rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg (by norm_num),
      hσ, hinner]; ring⟩

private lemma inner_eq_mid_plus_proj {d : ℕ} {k₀ : ℝ} {ν y σ' : Euc d}
    (hσ'1 : ‖σ'‖ = k₀) (hσ'2 : ‖σ' + y‖ = k₀) :
    ⟪σ', ν⟫_ℝ = -(1 / 2 : ℝ) * ⟪y, ν⟫_ℝ +
      ⟪σ' + (1 / 2 : ℝ) • y, ν - (⟪ν, y⟫_ℝ / ‖y‖ ^ 2) • y⟫_ℝ := by
  have hmid' := mid_inner_eq_zero_and_norm_sq hσ'1 hσ'2
  calc ⟪σ', ν⟫_ℝ = ⟪-(1 / 2 : ℝ) • y, ν⟫_ℝ + ⟪σ' + (1 / 2 : ℝ) • y, ν⟫_ℝ := by
        conv_lhs => rw [show σ' = -(1 / 2 : ℝ) • y + (σ' + (1 / 2 : ℝ) • y) by module]
        rw [inner_add_left]
    _ = -(1 / 2 : ℝ) * ⟪y, ν⟫_ℝ + ⟪σ' + (1 / 2 : ℝ) • y, ν - (⟪ν, y⟫_ℝ / ‖y‖ ^ 2) • y⟫_ℝ := by
        conv_lhs => rhs; rw [show ν = (ν - (⟪ν, y⟫_ℝ / ‖y‖ ^ 2) • y) +
          (⟪ν, y⟫_ℝ / ‖y‖ ^ 2) • y by abel, inner_add_right, real_inner_smul_right]
        rw [real_inner_smul_left, hmid'.1, mul_zero, add_zero]

private lemma norm_eq_of_ortho_mid {d : ℕ} {k₀ : ℝ} (hk₀ : 0 ≤ k₀) {w y : Euc d}
    (hw_ortho : ⟪w, y⟫_ℝ = 0) (hw_sq : ‖w‖ ^ 2 = k₀ ^ 2 - ‖y‖ ^ 2 / 4) :
    ‖-(1 / 2 : ℝ) • y + w‖ = k₀ ∧ ‖-(1 / 2 : ℝ) • y + w + y‖ = k₀ := by
  have hwy : ⟪y, w⟫_ℝ = 0 := by rw [real_inner_comm]; exact hw_ortho
  have h1 : ‖-(1 / 2 : ℝ) • y + w‖ ^ 2 = k₀ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, real_inner_smul_left, hwy, mul_pow,
      show |-(1 / 2 : ℝ)| ^ 2 = (1 / 4 : ℝ) by norm_num, hw_sq]; ring
  have h2 : ‖-(1 / 2 : ℝ) • y + w + y‖ ^ 2 = k₀ ^ 2 := by
    rw [show -(1 / 2 : ℝ) • y + w + y = (1 / 2 : ℝ) • y + w by module, norm_add_sq_real,
      norm_smul, Real.norm_of_nonneg (by norm_num), real_inner_smul_left, hwy, mul_pow, hw_sq]; ring
  exact ⟨(sq_eq_sq₀ (norm_nonneg _) hk₀).1 h1, (sq_eq_sq₀ (norm_nonneg _) hk₀).1 h2⟩

private lemma mem_sigmaTwo_and_add_mem_hemisphere_iff {d : ℕ} {k₀ : ℝ} {ω ν y σ : Euc d}
    (hν : ‖ν‖ = 1) :
    σ ∈ sigmaTwo k₀ ω ν ∧ σ + y ∈ hemisphere k₀ (stdLastBasis d) ↔
      ‖σ‖ = k₀ ∧ ‖σ + y‖ = k₀ ∧ 0 < ⟪σ, ω⟫_ℝ ∧ 0 < ⟪σ, householderReflect ν ω⟫_ℝ ∧
        0 < ⟪σ + y, stdLastBasis d⟫_ℝ := by
  rw [sigmaTwo_eq_inter_openHalfSpace hν, mem_hemisphere]
  simp only [Set.mem_inter_iff, Metric.mem_sphere, dist_zero_right, mem_openHalfSpace]; tauto

private lemma exists_unit_ortho_pair {d : ℕ} (hd : 3 ≤ d) {e₀ e₁ : Euc d}
    (he₀ : ‖e₀‖ = 1) (he₁ : ‖e₁‖ = 1) (h01 : ⟪e₀, e₁⟫_ℝ = 0) :
    ∃ u : Euc d, ‖u‖ = 1 ∧ ⟪u, e₀⟫_ℝ = 0 ∧ ⟪u, e₁⟫_ℝ = 0 := by
  have hlt : Module.finrank ℝ (Submodule.span ℝ ({e₀, e₁} : Set (Euc d))) <
      Module.finrank ℝ (Euc d) := by
    calc Module.finrank ℝ (Submodule.span ℝ ({e₀, e₁} : Set (Euc d))) ≤
          ({e₀, e₁} : Set (Euc d)).toFinset.card := finrank_span_le_card ({e₀, e₁} : Set (Euc d))
      _ ≤ 2 := by simpa using Finset.card_le_two
      _ < d := by omega
      _ = Module.finrank ℝ (Euc d) := finrank_euclideanSpace_fin.symm
  obtain ⟨w, hw⟩ : ∃ w : Euc d, w ∉ Submodule.span ℝ ({e₀, e₁} : Set (Euc d)) := by
    by_contra h; push Not at h
    have htop : Submodule.span ℝ ({e₀, e₁} : Set (Euc d)) = ⊤ := eq_top_iff.2 fun x _ ↦ h x
    rw [htop, finrank_top] at hlt; exact lt_irrefl _ hlt
  let r := w - ⟪w, e₀⟫_ℝ • e₀ - ⟪w, e₁⟫_ℝ • e₁
  have hr_ne : r ≠ 0 := fun hr0 ↦ hw (by
    have hw_eq : w = ⟪w, e₀⟫_ℝ • e₀ + ⟪w, e₁⟫_ℝ • e₁ := by
      have : w - (⟪w, e₀⟫_ℝ • e₀ + ⟪w, e₁⟫_ℝ • e₁) = 0 := by simpa [r, sub_sub] using hr0
      exact sub_eq_zero.1 this
    rw [hw_eq]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert e₀ _)))
      (Submodule.smul_mem _ _ (Submodule.subset_span
        (Set.mem_insert_of_mem _ (Set.mem_singleton _)))))
  have h10 : ⟪e₁, e₀⟫_ℝ = 0 := by rw [real_inner_comm]; exact h01
  have hr0 : ⟪r, e₀⟫_ℝ = 0 := by
    dsimp only [r]; rw [inner_sub_left, inner_sub_left, real_inner_smul_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq, he₀, h10]; ring
  have hr1 : ⟪r, e₁⟫_ℝ = 0 := by
    dsimp only [r]; rw [inner_sub_left, inner_sub_left, real_inner_smul_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq, he₁, h01]; ring
  exact ⟨(1 / ‖r‖) • r, norm_unit_smul hr_ne,
    by rw [real_inner_smul_left, hr0, mul_zero], by rw [real_inner_smul_left, hr1, mul_zero]⟩

private lemma ortho_three_absurd {d : ℕ} (hd : d < 3) {e₀ e₁ e₂ : Euc d}
    (h0 : ‖e₀‖ = 1) (h1 : ‖e₁‖ = 1) (h2 : ‖e₂‖ = 1)
    (h01 : ⟪e₀, e₁⟫_ℝ = 0) (h02 : ⟪e₀, e₂⟫_ℝ = 0) (h12 : ⟪e₁, e₂⟫_ℝ = 0) : False := by
  let v : Fin 3 → Euc d := ![e₀, e₁, e₂]
  have hv : Orthonormal ℝ v := ⟨fun i ↦ by fin_cases i <;> simp [v, h0, h1, h2],
    fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp [v, h01, h02, h12, real_inner_comm] at hij ⊢⟩
  have hle : Fintype.card (Fin 3) ≤ Module.finrank ℝ (Euc d) :=
    hv.linearIndependent.fintype_card_le_finrank
  rw [Fintype.card_fin, finrank_euclideanSpace_fin] at hle
  omega

/-! ### Closed-interval and closed-segment structure of `Λ_y` and `L_y` (`\label{lem:Ly}`) -/

/-- Direct sphere-intersection parameterization of `L_y` (`\label{eq:Ly}`):
`L_y = {y + 2⟪σ, ν⟫ν | σ ∈ 𝕊^{d-1}_{k₀} ∩ (𝕊^{d-1}_{k₀} - y)}`. -/
theorem segmentLine_eq_image {d : ℕ} (k₀ : ℝ) (ν y : Euc d) :
    segmentLine k₀ ν y =
      (fun σ ↦ y + (2 * ⟪σ, ν⟫_ℝ) • ν) ''
        (Metric.sphere (0 : Euc d) k₀ ∩ ((fun s ↦ s - y) '' Metric.sphere (0 : Euc d) k₀)) := by
  ext z
  simp only [mem_segmentLine, segmentLambda_def, Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨lam, ⟨σ, hσ, rfl⟩, rfl⟩
    exact ⟨σ, hσ, rfl⟩
  · rintro ⟨σ, hσ, rfl⟩
    exact ⟨⟪σ, ν⟫_ℝ, ⟨σ, hσ, rfl⟩, rfl⟩

/-- The parameter set `Λ_y` is compact in `ℝ`. -/
theorem isCompact_segmentLambda {d : ℕ} (k₀ : ℝ) (ν y : Euc d) :
    IsCompact (segmentLambda k₀ ν y) := by
  have h_eq : segmentLambda k₀ ν y =
      (fun σ : Euc d ↦ ⟪σ, ν⟫_ℝ) ''
        (Metric.sphere (0 : Euc d) k₀ ∩ Metric.sphere (-y) k₀) := by
    ext lam
    simp only [mem_segmentLambda, Set.mem_image, Set.mem_inter_iff, Metric.mem_sphere,
      dist_eq_norm, sub_zero, sub_neg_eq_add, and_assoc]
  rw [h_eq]
  exact ((isCompact_sphere (0 : Euc d) k₀).inter_right Metric.isClosed_sphere).image
    (continuous_id.inner continuous_const)

/-- The parameter set `Λ_y` is closed in `ℝ`. -/
theorem isClosed_segmentLambda {d : ℕ} (k₀ : ℝ) (ν y : Euc d) :
    IsClosed (segmentLambda k₀ ν y) :=
  (isCompact_segmentLambda k₀ ν y).isClosed

/-- The line segment `L_y` is compact in `ℝ^d`. -/
theorem isCompact_segmentLine {d : ℕ} (k₀ : ℝ) (ν y : Euc d) :
    IsCompact (segmentLine k₀ ν y) := by
  have h_eq : segmentLine k₀ ν y = (fun lam : ℝ ↦ y + (2 * lam) • ν) '' segmentLambda k₀ ν y := by
    ext z
    simp only [mem_segmentLine, Set.mem_image, eq_comm]
  rw [h_eq]
  exact (isCompact_segmentLambda k₀ ν y).image
    (continuous_const.add ((continuous_const.mul continuous_id).smul continuous_const))

/-- The line segment `L_y` is closed in `ℝ^d`. -/
theorem isClosed_segmentLine {d : ℕ} (k₀ : ℝ) (ν y : Euc d) :
    IsClosed (segmentLine k₀ ν y) :=
  (isCompact_segmentLine k₀ ν y).isClosed

/-- For `d ≥ 3`, the parameter set `Λ_y` is preconnected in `ℝ`. -/
theorem isPreconnected_segmentLambda {d : ℕ} (hd : 3 ≤ d) (k₀ : ℝ) (ν y : Euc d) :
    IsPreconnected (segmentLambda k₀ ν y) := by
  by_cases hk₀ : 0 ≤ k₀
  · by_cases hrad : 0 ≤ k₀ ^ 2 - ‖y‖ ^ 2 / 4
    · let H : Submodule ℝ (Euc d) := (ℝ ∙ y)ᗮ
      let r : ℝ := Real.sqrt (k₀ ^ 2 - ‖y‖ ^ 2 / 4)
      have hfin : 2 ≤ Module.finrank ℝ H := by
        have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ y)
        have hspan : Module.finrank ℝ (ℝ ∙ y) ≤ 1 := by
          calc Module.finrank ℝ (ℝ ∙ y) ≤ ({y} : Set (Euc d)).toFinset.card :=
                finrank_span_le_card ({y} : Set (Euc d))
            _ = 1 := by simp
        rw [finrank_euclideanSpace_fin] at hsum
        dsimp only [H]; omega
      have hrank : 1 < Module.rank ℝ H := by
        rw [← Module.finrank_eq_rank]
        exact Nat.one_lt_cast.2 (by omega)
      have h_eq : segmentLambda k₀ ν y =
          (fun w : H ↦ ⟪-(1 / 2 : ℝ) • y + (w : Euc d), ν⟫_ℝ) '' Metric.sphere (0 : H) r := by
        ext lam
        simp only [mem_segmentLambda, Set.mem_image, Metric.mem_sphere, dist_zero_right]
        constructor
        · rintro ⟨σ, hσ, hη, rfl⟩
          obtain ⟨hortho, hsq⟩ := mid_inner_eq_zero_and_norm_sq hσ hη
          have hw_mem : σ + (1 / 2 : ℝ) • y ∈ H :=
            Submodule.mem_orthogonal_singleton_iff_inner_left.2 hortho
          refine ⟨⟨σ + (1 / 2 : ℝ) • y, hw_mem⟩, ?_, ?_⟩
          · change ‖σ + (1 / 2 : ℝ) • y‖ = r
            dsimp only [r]
            rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
          · congr 1
            module
        · rintro ⟨⟨w, hw⟩, hw_norm, rfl⟩
          change ‖w‖ = r at hw_norm
          have hw_ortho : ⟪w, y⟫_ℝ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_left.1 hw
          have hw_sq : ‖w‖ ^ 2 = k₀ ^ 2 - ‖y‖ ^ 2 / 4 := by
            rw [hw_norm]
            exact Real.sq_sqrt hrad
          obtain ⟨hn1, hn2⟩ := norm_eq_of_ortho_mid hk₀ hw_ortho hw_sq
          exact ⟨-(1 / 2 : ℝ) • y + w, hn1, hn2, rfl⟩
      rw [h_eq]
      exact (isPreconnected_sphere hrank (0 : H) r).image _
        ((continuous_const.add continuous_subtype_val).inner continuous_const).continuousOn
    · convert isPreconnected_empty
      ext lam
      simp only [mem_segmentLambda, Set.mem_empty_iff_false, iff_false]
      rintro ⟨σ, hσ, hη, _⟩
      have hmid := (mid_inner_eq_zero_and_norm_sq hσ hη).2
      have hnn : 0 ≤ ‖σ + (1 / 2 : ℝ) • y‖ ^ 2 := sq_nonneg _
      linarith
  · convert isPreconnected_empty
    ext lam
    simp only [mem_segmentLambda, Set.mem_empty_iff_false, iff_false]
    rintro ⟨σ, hσ, _, _⟩
    linarith [norm_nonneg σ]

/-- For `d ≥ 3`, the parameter set `Λ_y` is order-connected in `ℝ`. -/
theorem ordConnected_segmentLambda {d : ℕ} (hd : 3 ≤ d) (k₀ : ℝ) (ν y : Euc d) :
    (segmentLambda k₀ ν y).OrdConnected :=
  isPreconnected_iff_ordConnected.1 (isPreconnected_segmentLambda hd k₀ ν y)

/-- For `d ≥ 3`, every nonempty `Λ_y` equals the closed interval `[inf Λ_y, sup Λ_y]`. -/
theorem segmentLambda_eq_Icc {d : ℕ} (hd : 3 ≤ d) {k₀ : ℝ} {ν y : Euc d}
    (hne : (segmentLambda k₀ ν y).Nonempty) :
    segmentLambda k₀ ν y = Set.Icc (sInf (segmentLambda k₀ ν y)) (sSup (segmentLambda k₀ ν y)) :=
  eq_Icc_of_connected_compact ⟨hne, isPreconnected_segmentLambda hd k₀ ν y⟩
    (isCompact_segmentLambda k₀ ν y)

/-- For `d ≥ 3`, `Λ_y` is always a closed interval `Set.Icc a b` in `ℝ` (`\label{eq:Lambday}`). -/
theorem exists_segmentLambda_eq_Icc {d : ℕ} (hd : 3 ≤ d) (k₀ : ℝ) (ν y : Euc d) :
    ∃ a b : ℝ, segmentLambda k₀ ν y = Set.Icc a b := by
  by_cases hne : (segmentLambda k₀ ν y).Nonempty
  · exact ⟨_, _, segmentLambda_eq_Icc hd hne⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    exact ⟨1, 0, by simp [hne]⟩

/-- For `d ≥ 3`, `L_y` is convex in `ℝ^d`. -/
theorem convex_segmentLine {d : ℕ} (hd : 3 ≤ d) (k₀ : ℝ) (ν y : Euc d) :
    Convex ℝ (segmentLine k₀ ν y) := by
  rintro z₁ ⟨lam₁, hlam₁, rfl⟩ z₂ ⟨lam₂, hlam₂, rfl⟩ a b ha hb hab
  refine ⟨a * lam₁ + b * lam₂, (ordConnected_segmentLambda hd k₀ ν y).convex hlam₁ hlam₂ ha hb hab,
    ?_⟩
  have hy : y = (a + b) • y := by rw [hab, one_smul]
  conv_rhs => rw [hy]
  module

/-- For `d ≥ 3`, every nonempty `L_y` is a closed Euclidean line segment `segment ℝ p q` on
`y + ℝν` (`\label{eq:Ly}`). -/
theorem exists_segmentLine_eq_segment {d : ℕ} (hd : 3 ≤ d) {k₀ : ℝ} {ν y : Euc d}
    (hne : (segmentLine k₀ ν y).Nonempty) :
    ∃ p q : Euc d, segmentLine k₀ ν y = segment ℝ p q := by
  obtain ⟨_, lam₀, hlam₀, _⟩ := hne
  have hIcc := segmentLambda_eq_Icc hd ⟨lam₀, hlam₀⟩
  set a := sInf (segmentLambda k₀ ν y)
  set b := sSup (segmentLambda k₀ ν y)
  have hab : a ≤ b := by
    have hmem : lam₀ ∈ Set.Icc a b := hIcc ▸ hlam₀
    exact hmem.1.trans hmem.2
  refine ⟨y + (2 * a) • ν, y + (2 * b) • ν, ?_⟩
  ext z
  rw [mem_segmentLine, hIcc, segment_eq_image]
  constructor
  · rintro ⟨lam, ⟨hla, hlb⟩, rfl⟩
    rcases eq_or_lt_of_le hab with heq | hlt
    · have hlam : lam = a := le_antisymm (hlb.trans heq.symm.le) hla
      exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [hlam]⟩
    · refine ⟨(lam - a) / (b - a), ⟨div_nonneg (sub_nonneg.2 hla) (sub_nonneg.2 hlt.le),
          (div_le_one (sub_pos.2 hlt)).2 (sub_le_sub_right hlb a)⟩, ?_⟩
      have hlin : (1 - (lam - a) / (b - a)) * (2 * a) + ((lam - a) / (b - a)) * (2 * b) =
          2 * lam := by
        field_simp [(sub_pos.2 hlt).ne']
        ring
      calc (1 - (lam - a) / (b - a)) • (y + (2 * a) • ν) +
            ((lam - a) / (b - a)) • (y + (2 * b) • ν)
          = ((1 - (lam - a) / (b - a)) + (lam - a) / (b - a)) • y +
              ((1 - (lam - a) / (b - a)) * (2 * a) + ((lam - a) / (b - a)) * (2 * b)) • ν := by
              module
        _ = y + (2 * lam) • ν := by rw [sub_add_cancel, one_smul, hlin]
  · rintro ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
    refine ⟨(1 - θ) * a + θ * b, ⟨?_, ?_⟩, ?_⟩
    · nlinarith
    · nlinarith
    · module

/-! ### Relative openness of `F_y` inside the line segment `L_y` -/

/-- Every coupling set `F_y` is contained in the line segment `L_y`. -/
theorem couplingSet_subset_segmentLine {d : ℕ} (k₀ : ℝ) (ω ν y : Euc d) :
    couplingSet k₀ ω ν y ⊆ segmentLine k₀ ν y := by
  intro z hz
  rw [couplingSet_eq_image] at hz
  obtain ⟨σ, ⟨hσ, ⟨η, hη, hsub⟩⟩, rfl⟩ := hz
  dsimp only at hsub
  refine mem_segmentLine.2 ⟨⟪σ, ν⟫_ℝ, mem_segmentLambda.2 ⟨σ, ?_, ?_, rfl⟩, rfl⟩
  · exact norm_eq_of_mem_hemisphere (sigmaTwo_subset_hemisphere _ _ _ hσ)
  · rw [← eq_add_of_sub_eq hsub]
    exact norm_eq_of_mem_hemisphere hη

private lemma exists_delta_open_rotation {d : ℕ} {k₀ : ℝ} (hk₀ : 0 < k₀) {ω ν y σ u : Euc d}
    (hν : ‖ν‖ = 1) (hσ : σ ∈ sigmaTwo k₀ ω ν) (hη : σ + y ∈ hemisphere k₀ (stdLastBasis d))
    (hu_norm : ‖u‖ = 1) (hu_y : ⟪u, y⟫_ℝ = 0) (hu_w : ⟪u, σ + (1 / 2 : ℝ) • y⟫_ℝ = 0)
    {B : ℝ} (hB : 0 < B) :
    ∃ δ ∈ Set.Ioo 0 B, ∀ θ ∈ Set.Icc (-δ) δ,
      let w₀ := σ + (1 / 2 : ℝ) • y
      let γ := -(1 / 2 : ℝ) • y + (Real.cos θ) • w₀ + (‖w₀‖ * Real.sin θ) • u
      γ ∈ sigmaTwo k₀ ω ν ∧ γ + y ∈ hemisphere k₀ (stdLastBasis d) := by
  have hσ_mem := (mem_sigmaTwo_and_add_mem_hemisphere_iff hν).1 ⟨hσ, hη⟩
  obtain ⟨hσ_norm, hη_norm, hσω, hσHω, hηe⟩ := hσ_mem
  have hmid := mid_inner_eq_zero_and_norm_sq hσ_norm hη_norm
  set w₀ := σ + (1 / 2 : ℝ) • y
  have hw₀u : ⟪w₀, u⟫_ℝ = 0 := by rw [real_inner_comm]; exact hu_w
  let γ : ℝ → Euc d := fun θ ↦ -(1 / 2 : ℝ) • y + (Real.cos θ) • w₀ + (‖w₀‖ * Real.sin θ) • u
  have hγ_norm (θ : ℝ) : ‖γ θ‖ = k₀ ∧ ‖γ θ + y‖ = k₀ := by
    let w := (Real.cos θ) • w₀ + (‖w₀‖ * Real.sin θ) • u
    have hw_ortho : ⟪w, y⟫_ℝ = 0 := by
      simp [w, inner_add_left, real_inner_smul_left, hmid.1, hu_y]
    have hwu : ⟪(Real.cos θ) • w₀, (‖w₀‖ * Real.sin θ) • u⟫_ℝ = 0 := by
      rw [real_inner_smul_left, real_inner_smul_right, hw₀u, mul_zero, mul_zero]
    have hw_sq : ‖w‖ ^ 2 = k₀ ^ 2 - ‖y‖ ^ 2 / 4 := by
      rw [norm_add_sq_ortho hwu, norm_smul, norm_smul, hu_norm, mul_one, Real.norm_eq_abs,
        Real.norm_eq_abs, mul_pow, sq_abs, sq_abs, mul_pow]
      calc Real.cos θ ^ 2 * ‖w₀‖ ^ 2 + ‖w₀‖ ^ 2 * Real.sin θ ^ 2 =
            ‖w₀‖ ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
        _ = ‖w₀‖ ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
        _ = k₀ ^ 2 - ‖y‖ ^ 2 / 4 := hmid.2
    simpa [γ, w, add_assoc] using norm_eq_of_ortho_mid hk₀.le hw_ortho hw_sq
  have hγ0 : γ 0 = σ := by
    simp only [γ, Real.cos_zero, one_smul, Real.sin_zero, mul_zero, zero_smul, add_zero]
    dsimp only [w₀]; module
  have hcont_γ : Continuous γ :=
    ((continuous_const.add ((Real.continuous_cos).smul continuous_const)).add
      ((continuous_const.mul Real.continuous_sin).smul continuous_const))
  have h_nhds : ∀ᶠ θ in 𝓝 (0 : ℝ),
      0 < ⟪γ θ, ω⟫_ℝ ∧ 0 < ⟪γ θ, householderReflect ν ω⟫_ℝ ∧
        0 < ⟪γ θ + y, stdLastBasis d⟫_ℝ :=
    ((hcont_γ.continuousAt.inner continuousAt_const).eventually
      ((isOpen_lt continuous_const continuous_id).mem_nhds (by simpa [hγ0] using hσω))).and
      (((hcont_γ.continuousAt.inner continuousAt_const).eventually
        ((isOpen_lt continuous_const continuous_id).mem_nhds (by simpa [hγ0] using hσHω))).and
      (((hcont_γ.continuousAt.add continuousAt_const).inner continuousAt_const).eventually
        ((isOpen_lt continuous_const continuous_id).mem_nhds (by simpa [hγ0] using hηe))))
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 h_nhds
  let δ := min r (B / 2)
  refine ⟨δ, ⟨lt_min hr_pos (half_pos hB), lt_of_le_of_lt (min_le_right _ _) (half_lt_self hB)⟩,
    fun θ hθ ↦ ?_⟩
  have hball : θ ∈ Metric.closedBall (0 : ℝ) r := by
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le]
    exact ⟨le_trans (neg_le_neg (min_le_left r (B / 2))) hθ.1,
      le_trans hθ.2 (min_le_left r (B / 2))⟩
  obtain ⟨hω, hHω, hed⟩ := hr_sub hball
  exact (mem_sigmaTwo_and_add_mem_hemisphere_iff hν).2 ⟨(hγ_norm θ).1, (hγ_norm θ).2, hω, hHω, hed⟩

private lemma exists_sin_cos_ivt_openIoo {lam₀ a c δ : ℝ} (hc : 0 < c) (hδ_pos : 0 < δ)
    (hδ_lt : δ < Real.pi / 2) (hsmall : |a| * Real.sin δ < c / 2) :
    ∃ ε > 0, ∀ lam ∈ Set.Ioo (lam₀ - ε) (lam₀ + ε),
      ∃ θ ∈ Set.Icc (-δ) δ, lam₀ - a * (1 - Real.cos θ) + c * Real.sin θ = lam := by
  have hsin_pos : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ_pos (by linarith [Real.pi_pos])
  have hcos_nonneg : 0 ≤ Real.cos δ :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hδ_lt.le⟩
  have h1mcos : 0 ≤ 1 - Real.cos δ ∧ 1 - Real.cos δ ≤ Real.sin δ ^ 2 := by
    have hmul : (1 - Real.cos δ) * (1 + Real.cos δ) = Real.sin δ ^ 2 := by
      nlinarith [Real.cos_sq_add_sin_sq δ]
    have hge1 : 1 ≤ 1 + Real.cos δ := by linarith
    exact ⟨sub_nonneg.2 (Real.cos_le_one δ), by nlinarith⟩
  have habs_err : |a * (1 - Real.cos δ)| < (c / 2) * Real.sin δ := by
    rw [abs_mul, abs_of_nonneg h1mcos.1]
    calc |a| * (1 - Real.cos δ) ≤ |a| * (Real.sin δ ^ 2) :=
          mul_le_mul_of_nonneg_left h1mcos.2 (abs_nonneg a)
      _ = (|a| * Real.sin δ) * Real.sin δ := by ring
      _ < (c / 2) * Real.sin δ := mul_lt_mul_of_pos_right hsmall hsin_pos
  let f : ℝ → ℝ := fun θ ↦ lam₀ - a * (1 - Real.cos θ) + c * Real.sin θ
  have hf_hi : lam₀ + (c / 2) * Real.sin δ < f δ := by
    have hle := le_abs_self (a * (1 - Real.cos δ)); dsimp only [f]; linarith
  have hf_lo : f (-δ) < lam₀ - (c / 2) * Real.sin δ := by
    have hle := neg_abs_le (a * (1 - Real.cos δ))
    dsimp only [f]; rw [Real.cos_neg, Real.sin_neg]; linarith
  refine ⟨(c / 2) * Real.sin δ, mul_pos (half_pos hc) hsin_pos, fun lam hlam ↦ ?_⟩
  have hcont_f : Continuous f :=
    ((continuous_const.sub (continuous_const.mul (continuous_const.sub Real.continuous_cos))).add
      (continuous_const.mul Real.continuous_sin))
  exact intermediate_value_Icc (by linarith : -δ ≤ δ) hcont_f.continuousOn
    ⟨by linarith [hlam.1, hf_lo], by linarith [hlam.2, hf_hi]⟩

private lemma exists_openIoo_levelCoupling_of_ortho_dir {d : ℕ} {k₀ : ℝ} (hk₀ : 0 < k₀)
    {ω ν y σ u : Euc d} (hν : ‖ν‖ = 1) (hσ : σ ∈ sigmaTwo k₀ ω ν)
    (hη : σ + y ∈ hemisphere k₀ (stdLastBasis d))
    (hw₀_pos : 0 < ‖σ + (1 / 2 : ℝ) • y‖) (hu_norm : ‖u‖ = 1) (hu_y : ⟪u, y⟫_ℝ = 0)
    (hu_w : ⟪u, σ + (1 / 2 : ℝ) • y⟫_ℝ = 0) (hu_ν : 0 < ⟪u, ν⟫_ℝ) :
    ∃ ε > 0, ∀ lam ∈ Set.Ioo (⟪σ, ν⟫_ℝ - ε) (⟪σ, ν⟫_ℝ + ε),
      (levelCoupling k₀ ω ν y lam).Nonempty := by
  set w₀ := σ + (1 / 2 : ℝ) • y
  let a : ℝ := ⟪w₀, ν⟫_ℝ
  let c : ℝ := ‖w₀‖ * ⟪u, ν⟫_ℝ
  have hc_pos : 0 < c := mul_pos hw₀_pos hu_ν
  have hB_pos : 0 < min (Real.pi / 2) (c / (2 * (|a| + 1))) :=
    lt_min (by positivity) (div_pos hc_pos (by positivity))
  obtain ⟨δ, ⟨hδ_pos, hδ_lt⟩, hδ_rot⟩ :=
    exists_delta_open_rotation hk₀ hν hσ hη hu_norm hu_y hu_w hB_pos
  have hsmall : |a| * Real.sin δ < c / 2 := by
    have hsin_lt : Real.sin δ < δ := Real.sin_lt hδ_pos
    have hδ_c : δ < c / (2 * (|a| + 1)) := lt_of_lt_of_le hδ_lt (min_le_right _ _)
    calc |a| * Real.sin δ ≤ |a| * δ := mul_le_mul_of_nonneg_left hsin_lt.le (abs_nonneg _)
      _ ≤ (|a| + 1) * δ := mul_le_mul_of_nonneg_right (by linarith) hδ_pos.le
      _ < (|a| + 1) * (c / (2 * (|a| + 1))) := mul_lt_mul_of_pos_left hδ_c (by positivity)
      _ = c / 2 := by
        have hne : |a| + 1 ≠ 0 := by positivity
        field_simp [hne]
  obtain ⟨ε, hε_pos, hε_ivt⟩ :=
    exists_sin_cos_ivt_openIoo hc_pos hδ_pos (lt_of_lt_of_le hδ_lt (min_le_left _ _)) hsmall
  refine ⟨ε, hε_pos, fun lam hlam ↦ ?_⟩
  obtain ⟨θ, hθ_icc, hθ_eq⟩ := hε_ivt lam hlam
  obtain ⟨hγ_sig, hγ_hem⟩ := hδ_rot θ hθ_icc
  let γ := -(1 / 2 : ℝ) • y + (Real.cos θ) • w₀ + (‖w₀‖ * Real.sin θ) • u
  refine ⟨γ, mem_levelCoupling.2 ⟨hγ_sig, hγ_hem, ?_⟩⟩
  have hσ_decomp : ⟪σ, ν⟫_ℝ = -(1 / 2 : ℝ) * ⟪y, ν⟫_ℝ + a := by
    have hσ_eq : σ = -(1 / 2 : ℝ) • y + w₀ := by dsimp only [w₀]; module
    conv_lhs => rw [hσ_eq]
    rw [inner_add_left, real_inner_smul_left]
  have hγ_inner : ⟪γ, ν⟫_ℝ = ⟪σ, ν⟫_ℝ - a * (1 - Real.cos θ) + c * Real.sin θ := by
    simp only [γ, inner_add_left, real_inner_smul_left]
    rw [hσ_decomp]; dsimp only [a, c]; ring
  rw [hγ_inner, hθ_eq]

private lemma exists_openIoo_levelCoupling_zero {d : ℕ} {k₀ : ℝ} (hk₀ : 0 < k₀)
    {ω ν σ : Euc d} (hν : ‖ν‖ = 1) (hσ : σ ∈ sigmaTwo k₀ ω ν)
    (hη : σ ∈ hemisphere k₀ (stdLastBasis d)) :
    ∃ ε > 0, ∀ lam ∈ Set.Ioo (⟪σ, ν⟫_ℝ - ε) (⟪σ, ν⟫_ℝ + ε),
      (levelCoupling k₀ ω ν 0 lam).Nonempty := by
  have hη' : σ + 0 ∈ hemisphere k₀ (stdLastBasis d) := by rwa [add_zero]
  have hσ_mem := (mem_sigmaTwo_and_add_mem_hemisphere_iff hν).1 ⟨hσ, hη'⟩
  have hσ_norm : ‖σ‖ = k₀ := hσ_mem.1
  have hσHω : 0 < ⟪σ, householderReflect ν ω⟫_ℝ := hσ_mem.2.2.2.1
  have hσ_not_span : σ ∉ (ℝ ∙ ν : Set (Euc d)) := by
    rintro hmem
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hmem
    have hH : householderReflect ν (c • ν) = -(c • ν) := by
      rw [householderReflect_smul, householderReflect_def, real_inner_self_eq_norm_sq, hν,
        one_pow, mul_one]
      module
    rw [← inner_householderReflect_left, hH, inner_neg_left] at hσHω
    linarith
  let uRaw := ν - (⟪ν, σ⟫_ℝ / k₀ ^ 2) • σ
  have huRaw_ne : uRaw ≠ 0 := fun h0 ↦ hσ_not_span (by
    have hν_eq : ν = (⟪ν, σ⟫_ℝ / k₀ ^ 2) • σ := sub_eq_zero.1 h0
    have hc_ne : ⟪ν, σ⟫_ℝ / k₀ ^ 2 ≠ 0 := fun hc0 ↦ by
      rw [hc0, zero_smul] at hν_eq; rw [hν_eq, norm_zero] at hν; norm_num at hν
    exact Submodule.mem_span_singleton.2 ⟨(⟪ν, σ⟫_ℝ / k₀ ^ 2)⁻¹, by
      conv_lhs => rhs; rw [hν_eq]
      rw [smul_smul, inv_mul_cancel₀ hc_ne, one_smul]⟩)
  have huRaw_σ : ⟪uRaw, σ⟫_ℝ = 0 := by
    dsimp only [uRaw]
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hσ_norm,
      div_mul_cancel₀ _ (pow_ne_zero 2 hk₀.ne'), sub_self]
  have huRaw_ν : ⟪uRaw, ν⟫_ℝ = ‖uRaw‖ ^ 2 := by
    calc ⟪uRaw, ν⟫_ℝ = ⟪uRaw, uRaw + (⟪ν, σ⟫_ℝ / k₀ ^ 2) • σ⟫_ℝ := by dsimp only [uRaw]; abel_nf
      _ = ‖uRaw‖ ^ 2 := by
        rw [inner_add_right, real_inner_smul_right, huRaw_σ, mul_zero, add_zero,
          real_inner_self_eq_norm_sq]
  let u := (1 / ‖uRaw‖) • uRaw
  have hu_ν : 0 < ⟪u, ν⟫_ℝ := by
    rw [real_inner_smul_left, huRaw_ν, sq, mul_comm ‖uRaw‖ ‖uRaw‖, ← mul_assoc,
      one_div_mul_cancel (norm_ne_zero_iff.2 huRaw_ne), one_mul]
    exact norm_pos_iff.2 huRaw_ne
  exact exists_openIoo_levelCoupling_of_ortho_dir hk₀ hν hσ hη'
    (by simpa [hσ_norm] using hk₀) (norm_unit_smul huRaw_ne) (by simp)
    (by simp [real_inner_smul_left, huRaw_σ]) hu_ν

private lemma exists_nhds_levelCoupling_of_pos_norm_lt3 {d : ℕ} {k₀ : ℝ} (hd_lt3 : d < 3)
    {ω ν y σ : Euc d} (hν : ‖ν‖ = 1) (hy_ne : y ≠ 0) (hw₀_pos : 0 < ‖σ + (1 / 2 : ℝ) • y‖)
    (hσ : σ ∈ sigmaTwo k₀ ω ν) (hη : σ + y ∈ hemisphere k₀ (stdLastBasis d)) :
    ∃ ε > 0, ∀ lam ∈ segmentLambda k₀ ν y, |lam - ⟪σ, ν⟫_ℝ| < ε →
      (levelCoupling k₀ ω ν y lam).Nonempty := by
  have hσ_mem := (mem_sigmaTwo_and_add_mem_hemisphere_iff hν).1 ⟨hσ, hη⟩
  have hmid := mid_inner_eq_zero_and_norm_sq hσ_mem.1 hσ_mem.2.1
  set w₀ := σ + (1 / 2 : ℝ) • y
  let νy := ν - (⟪ν, y⟫_ℝ / ‖y‖ ^ 2) • y
  have hlam₀ : ⟪σ, ν⟫_ℝ = -(1 / 2 : ℝ) * ⟪y, ν⟫_ℝ + ⟪w₀, νy⟫_ℝ :=
    inner_eq_mid_plus_proj hσ_mem.1 hσ_mem.2.1
  let e₀ : Euc d := (1 / ‖y‖) • y
  let e₁ : Euc d := (1 / ‖w₀‖) • w₀
  have he₀_norm : ‖e₀‖ = 1 := norm_unit_smul hy_ne
  have he₁_norm : ‖e₁‖ = 1 := norm_unit_smul (norm_pos_iff.1 hw₀_pos)
  have h01 : ⟪e₀, e₁⟫_ℝ = 0 := by
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm, hmid.1, mul_zero, mul_zero]
  have htwo_vals (σ' : Euc d) (hσ'1 : ‖σ'‖ = k₀) (hσ'2 : ‖σ' + y‖ = k₀) :
      ⟪σ', ν⟫_ℝ = ⟪σ, ν⟫_ℝ ∨ ⟪σ', ν⟫_ℝ = -(1 / 2 : ℝ) * ⟪y, ν⟫_ℝ - ⟪w₀, νy⟫_ℝ := by
    have hmid' := mid_inner_eq_zero_and_norm_sq hσ'1 hσ'2
    let w' := σ' + (1 / 2 : ℝ) • y
    let r := w' - ⟪w', e₁⟫_ℝ • e₁
    have hr_zero : r = 0 := by
      by_contra hr_ne
      have hr_e₀ : ⟪r, e₀⟫_ℝ = 0 := by
        have hw'_e₀ : ⟪w', e₀⟫_ℝ = 0 := by
          dsimp only [w', e₀]; rw [real_inner_smul_right, hmid'.1, mul_zero]
        have h10 : ⟪e₁, e₀⟫_ℝ = 0 := by rw [real_inner_comm]; exact h01
        dsimp only [r]; rw [inner_sub_left, real_inner_smul_left, h10, hw'_e₀, mul_zero, sub_zero]
      exact ortho_three_absurd hd_lt3 he₀_norm he₁_norm (norm_unit_smul hr_ne) h01
        (by rw [real_inner_comm, real_inner_smul_left, hr_e₀, mul_zero])
        (by rw [real_inner_comm, real_inner_smul_left, inner_proj_sub_self he₁_norm, mul_zero])
    have hw'_col : w' = ⟪w', e₁⟫_ℝ • e₁ := sub_eq_zero.1 hr_zero
    have hcoeff_sq : ⟪w', e₁⟫_ℝ ^ 2 = ‖w₀‖ ^ 2 := by
      have hw'_sq : ‖w'‖ ^ 2 = ‖w₀‖ ^ 2 := hmid'.2.trans hmid.2.symm
      conv_lhs at hw'_sq => rw [hw'_col, norm_smul, Real.norm_eq_abs, he₁_norm, mul_one, sq_abs]
      exact hw'_sq
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hcoeff_sq with hpos_c | hneg_c
    · left
      have hw'_eq : w' = w₀ := by
        rw [hw'_col, hpos_c]; exact norm_smul_unit_smul (norm_pos_iff.1 hw₀_pos)
      rw [inner_eq_mid_plus_proj hσ'1 hσ'2, hlam₀]; dsimp only [w'] at hw'_eq; rw [hw'_eq]
    · right
      have hw'_eq : w' = -w₀ := by
        rw [hw'_col, hneg_c, neg_smul, norm_smul_unit_smul (norm_pos_iff.1 hw₀_pos)]
      rw [inner_eq_mid_plus_proj hσ'1 hσ'2]; dsimp only [w'] at hw'_eq
      rw [hw'_eq, inner_neg_left]; ring
  let lam₁ := -(1 / 2 : ℝ) * ⟪y, ν⟫_ℝ - ⟪w₀, νy⟫_ℝ
  by_cases hdiff : lam₁ = ⟪σ, ν⟫_ℝ
  · refine ⟨1, one_pos, fun lam hlam _ ↦ ?_⟩
    obtain ⟨σ', hσ'1, hσ'2, rfl⟩ := mem_segmentLambda.1 hlam
    rw [(htwo_vals σ' hσ'1 hσ'2).elim id (fun h2 ↦ h2.trans hdiff)]
    exact ⟨σ, mem_levelCoupling.2 ⟨hσ, hη, rfl⟩⟩
  · refine ⟨|lam₁ - ⟪σ, ν⟫_ℝ| / 2, half_pos (abs_pos.2 (sub_ne_zero.2 hdiff)),
        fun lam hlam hdist ↦ ?_⟩
    obtain ⟨σ', hσ'1, hσ'2, rfl⟩ := mem_segmentLambda.1 hlam
    rcases htwo_vals σ' hσ'1 hσ'2 with h1 | h2
    · rw [h1]; exact ⟨σ, mem_levelCoupling.2 ⟨hσ, hη, rfl⟩⟩
    · exfalso; rw [h2] at hdist; change |lam₁ - ⟪σ, ν⟫_ℝ| < |lam₁ - ⟪σ, ν⟫_ℝ| / 2 at hdist
      linarith [abs_pos.2 (sub_ne_zero.2 hdiff)]

private lemma exists_nhds_levelCoupling_of_pos_norm_ge3_endpoint {d : ℕ} (hd3 : 3 ≤ d)
    {k₀ : ℝ} (hk₀ : 0 < k₀) {ω ν y σ : Euc d} (hν : ‖ν‖ = 1) (hy_ne : y ≠ 0)
    (hw₀_pos : 0 < ‖σ + (1 / 2 : ℝ) • y‖) (hσ : σ ∈ sigmaTwo k₀ ω ν)
    (hη : σ + y ∈ hemisphere k₀ (stdLastBasis d))
    (hνy_ne : ν - (⟪ν, y⟫_ℝ / ‖y‖ ^ 2) • y ≠ 0)
    (heq_cs : |⟪σ + (1 / 2 : ℝ) • y, ν - (⟪ν, y⟫_ℝ / ‖y‖ ^ 2) • y⟫_ℝ| =
      ‖σ + (1 / 2 : ℝ) • y‖ * ‖ν - (⟪ν, y⟫_ℝ / ‖y‖ ^ 2) • y‖) :
    ∃ ε > 0, ∀ lam ∈ segmentLambda k₀ ν y, |lam - ⟪σ, ν⟫_ℝ| < ε →
      (levelCoupling k₀ ω ν y lam).Nonempty := by
  have hσ_mem := (mem_sigmaTwo_and_add_mem_hemisphere_iff hν).1 ⟨hσ, hη⟩
  have hmid := mid_inner_eq_zero_and_norm_sq hσ_mem.1 hσ_mem.2.1
  set w₀ := σ + (1 / 2 : ℝ) • y
  set νy := ν - (⟪ν, y⟫_ℝ / ‖y‖ ^ 2) • y
  have hνy_pos : 0 < ‖νy‖ := norm_pos_iff.2 hνy_ne
  have hνy_y : ⟪νy, y⟫_ℝ = 0 := by
    dsimp only [νy]
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.2 hy_ne)), sub_self]
  have hν_decomp : ν = νy + (⟪ν, y⟫_ℝ / ‖y‖ ^ 2) • y := by dsimp only [νy]; abel
  have hlam₀ : ⟪σ, ν⟫_ℝ = -(1 / 2 : ℝ) * ⟪y, ν⟫_ℝ + ⟪w₀, νy⟫_ℝ :=
    inner_eq_mid_plus_proj hσ_mem.1 hσ_mem.2.1
  let e₀ : Euc d := (1 / ‖y‖) • y
  let e₁ : Euc d := (1 / ‖νy‖) • νy
  have he₁_norm : ‖e₁‖ = 1 := norm_unit_smul hνy_ne
  have h01 : ⟪e₀, e₁⟫_ℝ = 0 := by
    rw [real_inner_comm, real_inner_smul_left, real_inner_smul_right, hνy_y, mul_zero, mul_zero]
  obtain ⟨u, hu_norm, hu_e₀, hu_e₁⟩ :=
    exists_unit_ortho_pair hd3 (norm_unit_smul hy_ne) he₁_norm h01
  have hu_y : ⟪u, y⟫_ℝ = 0 := by
    conv_lhs => rhs; rw [← norm_smul_unit_smul hy_ne]
    rw [real_inner_smul_right, hu_e₀, mul_zero]
  have hu_ν : ⟪u, ν⟫_ℝ = 0 := by
    have h0_e₁ : ⟪u, ‖νy‖ • e₁⟫_ℝ = 0 := by rw [real_inner_smul_right, hu_e₁, mul_zero]
    have h0_y : ⟪u, (⟪ν, y⟫_ℝ / ‖y‖ ^ 2) • y⟫_ℝ = 0 := by
      rw [real_inner_smul_right, hu_y, mul_zero]
    have hνy_eq : νy = ‖νy‖ • e₁ := (norm_smul_unit_smul hνy_ne).symm
    conv_lhs => rhs; rw [hν_decomp, hνy_eq]
    rw [inner_add_right, h0_e₁, h0_y, add_zero]
  have hw₀_col : w₀ = ⟪w₀, e₁⟫_ℝ • e₁ := by
    have hdot : ⟪w₀, e₁⟫_ℝ ^ 2 = ‖w₀‖ ^ 2 := by
      have heq_sq : ⟪w₀, νy⟫_ℝ ^ 2 = (‖w₀‖ * ‖νy‖) ^ 2 := by rw [← sq_abs ⟪w₀, νy⟫_ℝ, heq_cs]
      dsimp only [e₁]; rw [real_inner_smul_right, mul_pow, one_div_pow]
      calc (1 / ‖νy‖ ^ 2) * ⟪w₀, νy⟫_ℝ ^ 2 = (1 / ‖νy‖ ^ 2) * (‖w₀‖ * ‖νy‖) ^ 2 := by rw [heq_sq]
        _ = ‖w₀‖ ^ 2 := by field_simp [hνy_pos.ne']
    exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 (by
      rw [norm_sub_proj_sq he₁_norm, hdot, sub_self])))
  have hu_w₀ : ⟪u, w₀⟫_ℝ = 0 := by
    conv_lhs => rhs; rw [hw₀_col]
    rw [real_inner_smul_right, hu_e₁, mul_zero]
  obtain ⟨δ, ⟨hδ_pos, _⟩, hδ_rot⟩ :=
    exists_delta_open_rotation hk₀ hν hσ hη hu_norm hu_y hu_w₀
      (by positivity : (0 : ℝ) < Real.pi / 2)
  let f : ℝ → ℝ := fun θ ↦ -(1 / 2 : ℝ) * ⟪y, ν⟫_ℝ + Real.cos θ * ⟪w₀, νy⟫_ℝ
  have hcos_lt_one : Real.cos δ < 1 := by
    have := Real.strictAntiOn_cos ⟨le_rfl, by linarith [Real.pi_pos]⟩
      ⟨hδ_pos.le, by linarith [Real.pi_pos]⟩ hδ_pos
    simpa using this
  have hbound (lam : ℝ) (hlam : lam ∈ segmentLambda k₀ ν y) :
      |lam - (-(1 / 2 : ℝ) * ⟪y, ν⟫_ℝ)| ≤ ‖w₀‖ * ‖νy‖ := by
    obtain ⟨σ', hσ'1, hσ'2, rfl⟩ := mem_segmentLambda.1 hlam
    have hmid' := mid_inner_eq_zero_and_norm_sq hσ'1 hσ'2
    have hw'_norm : ‖σ' + (1 / 2 : ℝ) • y‖ = ‖w₀‖ :=
      (sq_eq_sq₀ (norm_nonneg _) hw₀_pos.le).1 (hmid'.2.trans hmid.2.symm)
    have hcs' := abs_real_inner_le_norm (σ' + (1 / 2 : ℝ) • y) νy
    rw [hw'_norm] at hcs'
    rwa [inner_eq_mid_plus_proj hσ'1 hσ'2, add_sub_cancel_left]
  refine ⟨(1 - Real.cos δ) * (‖w₀‖ * ‖νy‖),
    mul_pos (sub_pos.2 hcos_lt_one) (mul_pos hw₀_pos hνy_pos), fun lam hlam hdist ↦ ?_⟩
  have hmem_icc : lam ∈ Set.Icc (f δ) (f 0) ∨ lam ∈ Set.Icc (f 0) (f δ) := by
    rcases (abs_eq (mul_nonneg hw₀_pos.le hνy_pos.le)).1 heq_cs with hpos_s | hneg_s
    · have h1 := (abs_le.1 (hbound lam hlam)).2; have h2 := (abs_sub_lt_iff.1 hdist).2
      left; refine ⟨?_, ?_⟩ <;> dsimp only [f]
      · rw [hlam₀, hpos_s] at h2; rw [hpos_s]; linarith
      · rw [Real.cos_zero, one_mul, hpos_s]; linarith
    · have h1 := (abs_le.1 (hbound lam hlam)).1; have h2 := (abs_sub_lt_iff.1 hdist).1
      right; refine ⟨?_, ?_⟩ <;> dsimp only [f]
      · rw [Real.cos_zero, one_mul, hneg_s]; linarith
      · rw [hlam₀, hneg_s] at h2; rw [hneg_s]; linarith
  have hcont_f : Continuous f := continuous_const.add (Real.continuous_cos.mul continuous_const)
  obtain ⟨θ, hθ_icc, hθ_eq⟩ : ∃ θ ∈ Set.Icc 0 δ, f θ = lam :=
    hmem_icc.elim (fun h ↦ intermediate_value_Icc' hδ_pos.le hcont_f.continuousOn h)
      (fun h ↦ intermediate_value_Icc hδ_pos.le hcont_f.continuousOn h)
  obtain ⟨hγ_sig, hγ_hem⟩ := hδ_rot θ ⟨by linarith [hθ_icc.1], hθ_icc.2⟩
  let γ := -(1 / 2 : ℝ) • y + (Real.cos θ) • w₀ + (‖w₀‖ * Real.sin θ) • u
  refine ⟨γ, mem_levelCoupling.2 ⟨hγ_sig, hγ_hem, ?_⟩⟩
  have hw₀_ν : ⟪w₀, ν⟫_ℝ = ⟪w₀, νy⟫_ℝ := by
    conv_lhs => rw [hν_decomp]
    rw [inner_add_right, real_inner_smul_right, hmid.1, mul_zero, add_zero]
  simp only [γ, inner_add_left, real_inner_smul_left, hw₀_ν, hu_ν, mul_zero, add_zero]
  exact hθ_eq

private lemma exists_nhds_levelCoupling_of_pos_norm_ge3 {d : ℕ} (hd3 : 3 ≤ d) {k₀ : ℝ}
    (hk₀ : 0 < k₀) {ω ν y σ : Euc d} (hν : ‖ν‖ = 1) (hy_ne : y ≠ 0)
    (hw₀_pos : 0 < ‖σ + (1 / 2 : ℝ) • y‖) (hσ : σ ∈ sigmaTwo k₀ ω ν)
    (hη : σ + y ∈ hemisphere k₀ (stdLastBasis d)) :
    ∃ ε > 0, ∀ lam ∈ segmentLambda k₀ ν y, |lam - ⟪σ, ν⟫_ℝ| < ε →
      (levelCoupling k₀ ω ν y lam).Nonempty := by
  have hσ_mem := (mem_sigmaTwo_and_add_mem_hemisphere_iff hν).1 ⟨hσ, hη⟩
  have hmid := mid_inner_eq_zero_and_norm_sq hσ_mem.1 hσ_mem.2.1
  set w₀ := σ + (1 / 2 : ℝ) • y
  let νy := ν - (⟪ν, y⟫_ℝ / ‖y‖ ^ 2) • y
  have hνy_y : ⟪νy, y⟫_ℝ = 0 := by
    dsimp only [νy]
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.2 hy_ne)), sub_self]
  have hν_decomp : ν = νy + (⟪ν, y⟫_ℝ / ‖y‖ ^ 2) • y := by dsimp only [νy]; abel
  by_cases hνy : νy = 0
  · refine ⟨1, one_pos, fun lam hlam _ ↦ ?_⟩
    obtain ⟨σ', hσ'1, hσ'2, rfl⟩ := mem_segmentLambda.1 hlam
    have hmid' := mid_inner_eq_zero_and_norm_sq hσ'1 hσ'2
    have hν_line : ν = (⟪ν, y⟫_ℝ / ‖y‖ ^ 2) • y := sub_eq_zero.1 hνy
    have hval (τ : Euc d) (hτ : ⟪τ + (1 / 2 : ℝ) • y, y⟫_ℝ = 0) :
        ⟪τ, ν⟫_ℝ = -(1 / 2 : ℝ) * ⟪y, ν⟫_ℝ := by
      have hmid_ν : ⟪τ + (1 / 2 : ℝ) • y, ν⟫_ℝ = 0 := by
        conv_lhs => rhs; rw [hν_line]
        rw [real_inner_smul_right, hτ, mul_zero]
      conv_lhs => lhs; rw [show τ = -(1 / 2 : ℝ) • y + (τ + (1 / 2 : ℝ) • y) by module]
      rw [inner_add_left, real_inner_smul_left, hmid_ν, add_zero]
    rw [(hval σ' hmid'.1).trans (hval σ hmid.1).symm]
    exact ⟨σ, mem_levelCoupling.2 ⟨hσ, hη, rfl⟩⟩
  · have hνy_pos : 0 < ‖νy‖ := norm_pos_iff.2 hνy
    rcases lt_or_eq_of_le (abs_real_inner_le_norm w₀ νy) with hlt_cs | heq_cs
    · let e₁ : Euc d := (1 / ‖νy‖) • νy
      let ew : Euc d := (1 / ‖w₀‖) • w₀
      let uRaw : Euc d := e₁ - ⟪e₁, ew⟫_ℝ • ew
      have he₁_norm : ‖e₁‖ = 1 := norm_unit_smul hνy
      have hew_norm : ‖ew‖ = 1 := norm_unit_smul (norm_pos_iff.1 hw₀_pos)
      have hdot_lt : |⟪e₁, ew⟫_ℝ| < 1 := by
        have hdot_eq : ⟪e₁, ew⟫_ℝ = ⟪w₀, νy⟫_ℝ / (‖w₀‖ * ‖νy‖) := by
          rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm νy w₀]; ring
        rw [hdot_eq, abs_div, abs_of_pos (mul_pos hw₀_pos hνy_pos)]
        exact (div_lt_one (mul_pos hw₀_pos hνy_pos)).2 hlt_cs
      have huRaw_sq : ‖uRaw‖ ^ 2 = 1 - ⟪e₁, ew⟫_ℝ ^ 2 := by
        simpa [uRaw, he₁_norm] using norm_sub_proj_sq hew_norm (w := e₁)
      have huRaw_pos : 0 < ‖uRaw‖ := by
        have h1 : ⟪e₁, ew⟫_ℝ ^ 2 < 1 := by
          have := (sq_lt_sq₀ (abs_nonneg ⟪e₁, ew⟫_ℝ) zero_le_one).2 hdot_lt
          simpa [sq_abs] using this
        have hsq : 0 < ‖uRaw‖ ^ 2 := by linarith
        exact norm_pos_iff.2 (fun h0 ↦ by simp [h0] at hsq)
      let u := (1 / ‖uRaw‖) • uRaw
      have hu_y : ⟪u, y⟫_ℝ = 0 := by
        have he₁_y : ⟪e₁, y⟫_ℝ = 0 := by simp [e₁, real_inner_smul_left, hνy_y]
        have huRaw_y : ⟪uRaw, y⟫_ℝ = 0 := by
          simp [uRaw, inner_sub_left, real_inner_smul_left, he₁_y, ew, hmid.1]
        simp [u, real_inner_smul_left, huRaw_y]
      have hu_w₀ : ⟪u, w₀⟫_ℝ = 0 := by
        have huRaw_w₀ : ⟪uRaw, w₀⟫_ℝ = 0 := by
          conv_lhs => rhs; rw [← norm_smul_unit_smul (norm_pos_iff.1 hw₀_pos)]
          rw [real_inner_smul_right, inner_proj_sub_self hew_norm, mul_zero]
        simp [u, real_inner_smul_left, huRaw_w₀]
      have hu_ν : 0 < ⟪u, ν⟫_ℝ := by
        have h_eq : ⟪e₁, ew⟫_ℝ * ⟪ew, e₁⟫_ℝ = ⟪e₁, ew⟫_ℝ ^ 2 := by rw [real_inner_comm ew e₁, sq]
        have h_sub : ⟪e₁ - ⟪e₁, ew⟫_ℝ • ew, e₁⟫_ℝ = ⟪e₁, e₁⟫_ℝ - ⟪e₁, ew⟫_ℝ * ⟪ew, e₁⟫_ℝ := by
          rw [inner_sub_left]; congr 1; rw [real_inner_smul_left]
        have huRaw_e₁ : ⟪uRaw, e₁⟫_ℝ = ‖uRaw‖ ^ 2 := by
          calc ⟪uRaw, e₁⟫_ℝ = ⟪e₁, e₁⟫_ℝ - ⟪e₁, ew⟫_ℝ * ⟪ew, e₁⟫_ℝ := h_sub
            _ = 1 - ⟪e₁, ew⟫_ℝ ^ 2 := by rw [real_inner_self_eq_norm_sq, he₁_norm, one_pow, h_eq]
            _ = ‖uRaw‖ ^ 2 := huRaw_sq.symm
        have hval : ⟪u, ν⟫_ℝ = ‖uRaw‖ * ‖νy‖ := by
          calc ⟪u, ν⟫_ℝ = ⟪u, νy⟫_ℝ := by
                conv_lhs => rw [hν_decomp]
                rw [inner_add_right, real_inner_smul_right, hu_y, mul_zero, add_zero]
            _ = ‖νy‖ * ((1 / ‖uRaw‖) * ⟪uRaw, e₁⟫_ℝ) := by
                conv_lhs => rhs; rw [← norm_smul_unit_smul hνy]
                rw [real_inner_smul_right, real_inner_smul_left]
            _ = ‖uRaw‖ * ‖νy‖ := by rw [huRaw_e₁, sq]; field_simp [huRaw_pos.ne']
        exact hval ▸ mul_pos huRaw_pos hνy_pos
      obtain ⟨ε, hε_pos, hε⟩ := exists_openIoo_levelCoupling_of_ortho_dir hk₀ hν hσ hη
        hw₀_pos (norm_unit_smul (norm_pos_iff.1 huRaw_pos)) hu_y hu_w₀ hu_ν
      exact ⟨ε, hε_pos, fun lam _ hdist ↦
        hε lam (by rw [abs_sub_lt_iff] at hdist; exact ⟨by linarith, by linarith⟩)⟩
    · exact exists_nhds_levelCoupling_of_pos_norm_ge3_endpoint hd3 hk₀ hν hy_ne hw₀_pos
        hσ hη hνy heq_cs

/-- The coupling set `F_y` is relatively open in the line segment `L_y`. -/
theorem isOpen_preimage_couplingSet_segmentLine {d : ℕ} {k₀ : ℝ} (hk₀ : 0 < k₀)
    {ω ν : Euc d} (hν : ‖ν‖ = 1) (y : Euc d) :
    IsOpen ((Subtype.val : segmentLine k₀ ν y → Euc d) ⁻¹' couplingSet k₀ ω ν y) := by
  rw [Metric.isOpen_iff]
  rintro ⟨z, hzL⟩ hzF
  change z ∈ couplingSet k₀ ω ν y at hzF
  rw [couplingSet_eq_image] at hzF
  obtain ⟨σ, ⟨hσ, ⟨η, hη, hsub⟩⟩, rfl⟩ := hzF
  have hη_hem : σ + y ∈ hemisphere k₀ (stdLastBasis d) := (eq_add_of_sub_eq hsub) ▸ hη
  have hσ_norm : ‖σ‖ = k₀ := norm_eq_of_mem_hemisphere (sigmaTwo_subset_hemisphere _ _ _ hσ)
  have hη_norm : ‖σ + y‖ = k₀ := norm_eq_of_mem_hemisphere hη_hem
  have hy_le : ‖y‖ ≤ 2 * k₀ := by
    calc ‖y‖ = ‖(σ + y) - σ‖ := by abel_nf
      _ ≤ ‖σ + y‖ + ‖σ‖ := norm_sub_le _ _
      _ = 2 * k₀ := by rw [hη_norm, hσ_norm]; ring
  have h_eps : ∃ ε > 0, ∀ lam ∈ segmentLambda k₀ ν y, |lam - ⟪σ, ν⟫_ℝ| < ε →
      (levelCoupling k₀ ω ν y lam).Nonempty := by
    rcases eq_or_lt_of_le hy_le with hy_eq | hy_lt
    · refine ⟨1, one_pos, fun lam hlam _ ↦ ?_⟩
      obtain ⟨σ', hσ'1, hσ'2, rfl⟩ := mem_segmentLambda.1 hlam
      have hpar1 := parallelogram_law_with_norm ℝ σ (σ + y)
      have hpar2 := parallelogram_law_with_norm ℝ σ' (σ' + y)
      rw [show σ - (σ + y) = -y by abel, norm_neg, hy_eq, hσ_norm, hη_norm] at hpar1
      rw [show σ' - (σ' + y) = -y by abel, norm_neg, hy_eq, hσ'1, hσ'2] at hpar2
      have hsum1 : σ + (σ + y) = 0 := norm_eq_zero.1 (sq_eq_zero_iff.1 (by linarith))
      have hsum2 : σ' + (σ' + y) = 0 := norm_eq_zero.1 (sq_eq_zero_iff.1 (by linarith))
      have h1 : (2 : ℝ) • σ + y = 0 := by rw [← hsum1]; module
      have h2 : (2 : ℝ) • σ' + y = 0 := by rw [← hsum2]; module
      rw [smul_right_injective (Euc d) (by norm_num : (2 : ℝ) ≠ 0)
        (add_right_cancel (h2.trans h1.symm))]
      exact ⟨σ, mem_levelCoupling.2 ⟨hσ, hη_hem, rfl⟩⟩
    · by_cases hy0 : y = 0
      · subst hy0
        obtain ⟨ε, hε_pos, hε⟩ :=
          exists_openIoo_levelCoupling_zero hk₀ hν hσ (by simpa using hη_hem)
        exact ⟨ε, hε_pos, fun lam _ hdist ↦
          hε lam (by rw [abs_sub_lt_iff] at hdist; exact ⟨by linarith, by linarith⟩)⟩
      · have hmid := mid_inner_eq_zero_and_norm_sq hσ_norm hη_norm
        have hr_pos_sq : 0 < k₀ ^ 2 - ‖y‖ ^ 2 / 4 := by
          have hsq : ‖y‖ ^ 2 < (2 * k₀) ^ 2 := (sq_lt_sq₀ (norm_nonneg y) (by positivity)).2 hy_lt
          linarith
        have hw₀_pos : 0 < ‖σ + (1 / 2 : ℝ) • y‖ := by
          have hsq0 : 0 < ‖σ + (1 / 2 : ℝ) • y‖ ^ 2 := hmid.2.symm ▸ hr_pos_sq
          exact norm_pos_iff.2 (fun h0 ↦ by rw [h0, norm_zero] at hsq0; norm_num at hsq0)
        by_cases hd3 : 3 ≤ d
        · exact exists_nhds_levelCoupling_of_pos_norm_ge3 hd3 hk₀ hν hy0 hw₀_pos hσ hη_hem
        · exact exists_nhds_levelCoupling_of_pos_norm_lt3 (lt_of_not_ge hd3) hν hy0 hw₀_pos hσ
            hη_hem
  obtain ⟨ε, hε_pos, hε⟩ := h_eps
  refine ⟨2 * ε, mul_pos two_pos hε_pos, ?_⟩
  rintro ⟨z', hz'L⟩ hz'dist
  change dist z' (y + (2 * ⟪σ, ν⟫_ℝ) • ν) < 2 * ε at hz'dist
  obtain ⟨lam, hlam, rfl⟩ := mem_segmentLine.1 hz'L
  have hdist_eq :
      dist (y + (2 * lam) • ν) (y + (2 * ⟪σ, ν⟫_ℝ) • ν) = 2 * |lam - ⟪σ, ν⟫_ℝ| := by
    rw [dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, ← mul_sub, norm_smul, hν, mul_one,
      Real.norm_eq_abs, abs_mul, abs_of_pos two_pos]
  rw [hdist_eq] at hz'dist
  exact mem_couplingSet_iff_nonempty_levelCoupling.2 ⟨lam, rfl, hε lam hlam (by linarith)⟩

/-- Equivalently, `F_y = L_y ∩ U` for an open set `U ⊆ ℝ^d`. -/
theorem exists_isOpen_couplingSet_eq_segmentLine_inter {d : ℕ} {k₀ : ℝ} (hk₀ : 0 < k₀)
    {ω ν : Euc d} (hν : ‖ν‖ = 1) (y : Euc d) :
    ∃ U : Set (Euc d), IsOpen U ∧ couplingSet k₀ ω ν y = segmentLine k₀ ν y ∩ U := by
  have hopen := isOpen_preimage_couplingSet_segmentLine hk₀ hν (ω := ω) y
  rw [isOpen_induced_iff] at hopen
  obtain ⟨U, hU_open, hU_eq⟩ := hopen
  refine ⟨U, hU_open, ?_⟩
  ext z
  refine ⟨fun hz ↦ ⟨couplingSet_subset_segmentLine k₀ ω ν y hz, ?_⟩, fun ⟨hzL, hzU⟩ ↦ ?_⟩
  · have hz_pre : (⟨z, couplingSet_subset_segmentLine k₀ ω ν y hz⟩ : segmentLine k₀ ν y) ∈
        (Subtype.val : segmentLine k₀ ν y → Euc d) ⁻¹' couplingSet k₀ ω ν y := hz
    rwa [← hU_eq] at hz_pre
  · have hz_pre : (⟨z, hzL⟩ : segmentLine k₀ ν y) ∈
        (Subtype.val : segmentLine k₀ ν y → Euc d) ⁻¹' U := hzU
    rwa [hU_eq] at hz_pre

/-! ### Overlapping shifted coupling sets in dimensions `d ≥ 3` -/

/-- Counterexample showing why `y ∈ ℝν \ {0}` must be excluded for overlapping open segments:
when `‖ν‖ = 1` and `y ∈ ℝν \ {0}`, every element of `F_y` equals `0`. -/
theorem couplingSet_subset_singleton_zero_of_mem_span_sdiff_zero {d : ℕ} {k₀ : ℝ}
    {ω ν y : Euc d} (hν : ‖ν‖ = 1) (hy : y ∈ (ℝ ∙ ν : Set (Euc d)) \ {0}) :
    couplingSet k₀ ω ν y ⊆ {0} := by
  rintro z hz
  obtain ⟨c, hc_eq⟩ := Submodule.mem_span_singleton.1 hy.1
  have hc_ne : c ≠ 0 := by rintro rfl; apply hy.2; simpa using hc_eq.symm
  rw [couplingSet_eq_image] at hz
  obtain ⟨σ, ⟨hσ, ⟨η, hη, hsub⟩⟩, rfl⟩ := hz
  dsimp only
  have hσ_norm : ‖σ‖ = k₀ := norm_eq_of_mem_hemisphere (sigmaTwo_subset_hemisphere _ _ _ hσ)
  have hη_norm : ‖σ + y‖ = k₀ := (eq_add_of_sub_eq hsub) ▸ norm_eq_of_mem_hemisphere hη
  have hy_sq : ‖y‖ ^ 2 = c ^ 2 := by rw [← hc_eq, norm_smul, hν, mul_one, Real.norm_eq_abs, sq_abs]
  have hinner_c : ⟪σ, ν⟫_ℝ = -(c / 2) := by
    have hsum_sq := norm_add_sq_real σ y
    rw [hσ_norm, hη_norm, hy_sq] at hsum_sq
    have h1 : 2 * ⟪σ, y⟫_ℝ + c ^ 2 = 0 := by linarith
    rw [← hc_eq, real_inner_smul_right] at h1
    linarith [(mul_eq_zero.1 (by linarith : c * (2 * ⟪σ, ν⟫_ℝ + c) = 0)).resolve_left hc_ne]
  rw [Set.mem_singleton_iff, ← hc_eq, hinner_c]
  ext i; simp; ring

private lemma exists_ortho_frame_for_openBy {d : ℕ} (hd : 3 ≤ d) {k₀ : ℝ} (hk₀ : 0 < k₀)
    {ω ν y : Euc d} (hν : ‖ν‖ = 1) (hy_lt : ‖y‖ < 2 * k₀) (hy_span : y ∉ (ℝ ∙ ν : Set (Euc d)))
    (hFy : (couplingSet k₀ ω ν y).Nonempty) :
    let e₀ := (1 / ‖y‖) • y
    let νy := ν - ⟪ν, e₀⟫_ℝ • e₀
    let e₁ := (1 / ‖νy‖) • νy
    ‖e₀‖ = 1 ∧ 0 < ‖νy‖ ∧ ‖e₁‖ = 1 ∧ ⟪e₀, e₁⟫_ℝ = 0 ∧ ν = ⟪ν, e₀⟫_ℝ • e₀ + ‖νy‖ • e₁ ∧
      ∃ e₂ : Euc d, ‖e₂‖ = 1 ∧ ⟪e₂, e₀⟫_ℝ = 0 ∧ ⟪e₂, e₁⟫_ℝ = 0 ∧
        ∃ (α₁ β₁ : ℝ) (σ₁ : Euc d),
          0 < β₁ ∧ (‖y‖ / 2) ^ 2 + α₁ ^ 2 + β₁ ^ 2 = k₀ ^ 2 ∧
          σ₁ = (-(‖y‖ / 2)) • e₀ + α₁ • e₁ + β₁ • e₂ ∧
          0 < ⟪σ₁, ω⟫_ℝ ∧ 0 < ⟪σ₁, householderReflect ν ω⟫_ℝ ∧
          0 < ⟪σ₁ + y, stdLastBasis d⟫_ℝ := by
  have hy_ne : y ≠ 0 := fun h0 ↦ hy_span (h0 ▸ Submodule.zero_mem _)
  obtain ⟨z₀, hz₀⟩ := hFy
  rw [couplingSet_eq_image] at hz₀
  obtain ⟨σ₀, ⟨hσ₀, ⟨η₀, hη₀, hsub₀⟩⟩, _⟩ := hz₀
  have hη₀_hem : σ₀ + y ∈ hemisphere k₀ (stdLastBasis d) := (eq_add_of_sub_eq hsub₀) ▸ hη₀
  have hσ₀_mem := (mem_sigmaTwo_and_add_mem_hemisphere_iff hν).1 ⟨hσ₀, hη₀_hem⟩
  have hmid₀ := mid_inner_eq_zero_and_norm_sq hσ₀_mem.1 hσ₀_mem.2.1
  set w₀ := σ₀ + (1 / 2 : ℝ) • y
  have hw₀_pos : 0 < ‖w₀‖ := by
    have hsq : ‖y‖ ^ 2 < (2 * k₀) ^ 2 := (sq_lt_sq₀ (norm_nonneg y) (by positivity)).2 hy_lt
    have hsq0 : 0 < ‖w₀‖ ^ 2 := by rw [hmid₀.2]; linarith
    exact norm_pos_iff.2 (fun h0 ↦ by rw [h0, norm_zero] at hsq0; norm_num at hsq0)
  let e₀ : Euc d := (1 / ‖y‖) • y
  have he₀_norm : ‖e₀‖ = 1 := norm_unit_smul hy_ne
  let νy : Euc d := ν - ⟪ν, e₀⟫_ℝ • e₀
  have hνy_e₀ : ⟪νy, e₀⟫_ℝ = 0 := inner_proj_sub_self he₀_norm
  have hνy_ne : νy ≠ 0 := fun h0 ↦ hy_span (by
    have hν_eq : ν = (⟪ν, e₀⟫_ℝ / ‖y‖) • y := by
      conv_lhs => rw [sub_eq_zero.1 h0]
      change ⟪ν, e₀⟫_ℝ • ((1 / ‖y‖) • y) = (⟪ν, e₀⟫_ℝ / ‖y‖) • y; rw [smul_smul, mul_one_div]
    have hc_ne : ⟪ν, e₀⟫_ℝ / ‖y‖ ≠ 0 := fun hc0 ↦ by
      rw [hc0, zero_smul] at hν_eq; rw [hν_eq, norm_zero] at hν; norm_num at hν
    exact Submodule.mem_span_singleton.2 ⟨(⟪ν, e₀⟫_ℝ / ‖y‖)⁻¹, by
      conv_lhs => rhs; rw [hν_eq]
      rw [smul_smul, inv_mul_cancel₀ hc_ne, one_smul]⟩)
  have hνy_pos : 0 < ‖νy‖ := norm_pos_iff.2 hνy_ne
  let e₁ : Euc d := (1 / ‖νy‖) • νy
  have he₁_norm : ‖e₁‖ = 1 := norm_unit_smul hνy_ne
  have h01 : ⟪e₀, e₁⟫_ℝ = 0 := by rw [real_inner_comm, real_inner_smul_left, hνy_e₀, mul_zero]
  have h10 : ⟪e₁, e₀⟫_ℝ = 0 := by rw [real_inner_comm]; exact h01
  have hν_decomp : ν = ⟪ν, e₀⟫_ℝ • e₀ + ‖νy‖ • e₁ := by
    rw [norm_smul_unit_smul hνy_ne]; dsimp only [νy]; abel
  refine ⟨he₀_norm, hνy_pos, he₁_norm, h01, hν_decomp, ?_⟩
  have hy_e₀ : y = ‖y‖ • e₀ := (norm_smul_unit_smul hy_ne).symm
  have hhalf_y : -(1 / 2 : ℝ) • y = (-(‖y‖ / 2)) • e₀ := by
    nth_rw 1 [hy_e₀]
    module
  have hw₀_e₀ : ⟪w₀, e₀⟫_ℝ = 0 := by simp [e₀, real_inner_smul_right, hmid₀.1]
  let wPerp := w₀ - ⟪w₀, e₁⟫_ℝ • e₁
  by_cases hwPerp_ne : wPerp = 0
  · obtain ⟨e₂, he₂_norm, he₂_0, he₂_1⟩ := exists_unit_ortho_pair hd he₀_norm he₁_norm h01
    have hw₀_col : w₀ = ⟪w₀, e₁⟫_ℝ • e₁ := sub_eq_zero.1 hwPerp_ne
    have he₂_y : ⟪e₂, y⟫_ℝ = 0 := by rw [hy_e₀, real_inner_smul_right, he₂_0, mul_zero]
    have he₂_w₀ : ⟪e₂, w₀⟫_ℝ = 0 := by rw [hw₀_col, real_inner_smul_right, he₂_1, mul_zero]
    obtain ⟨δ, ⟨hδ_pos, _⟩, hδ_rot⟩ := exists_delta_open_rotation hk₀ hν hσ₀ hη₀_hem he₂_norm
      he₂_y he₂_w₀ (by positivity : (0 : ℝ) < Real.pi / 2)
    obtain ⟨hγ_sig, hγ_hem⟩ := hδ_rot δ ⟨by linarith, le_rfl⟩
    have hγ_mem := (mem_sigmaTwo_and_add_mem_hemisphere_iff hν).1 ⟨hγ_sig, hγ_hem⟩
    let γ := -(1 / 2 : ℝ) • y + (Real.cos δ) • w₀ + (‖w₀‖ * Real.sin δ) • e₂
    have hγ_eq : γ = (-(‖y‖ / 2)) • e₀ + (Real.cos δ * ⟪w₀, e₁⟫_ℝ) • e₁ +
        (‖w₀‖ * Real.sin δ) • e₂ := by
      have h2 : (Real.cos δ) • w₀ = (Real.cos δ * ⟪w₀, e₁⟫_ℝ) • e₁ := by
        nth_rw 1 [hw₀_col]
        rw [smul_smul]
      dsimp only [γ]; rw [hhalf_y, h2]
    refine ⟨e₂, he₂_norm, he₂_0, he₂_1, Real.cos δ * ⟪w₀, e₁⟫_ℝ, ‖w₀‖ * Real.sin δ, γ,
      mul_pos hw₀_pos (Real.sin_pos_of_pos_of_lt_pi hδ_pos (by linarith [Real.pi_pos])),
      ?_, hγ_eq, hγ_mem.2.2.1, hγ_mem.2.2.2.1, hγ_mem.2.2.2.2⟩
    have hsq_e₁ : ⟪w₀, e₁⟫_ℝ ^ 2 = ‖w₀‖ ^ 2 := by
      have hsq : ‖w₀‖ ^ 2 = ‖⟪w₀, e₁⟫_ℝ • e₁‖ ^ 2 := by rw [← hw₀_col]
      simpa [norm_smul, Real.norm_eq_abs, he₁_norm, sq_abs] using hsq.symm
    calc (‖y‖ / 2) ^ 2 + (Real.cos δ * ⟪w₀, e₁⟫_ℝ) ^ 2 + (‖w₀‖ * Real.sin δ) ^ 2 =
          ‖y‖ ^ 2 / 4 + ‖w₀‖ ^ 2 * (Real.cos δ ^ 2 + Real.sin δ ^ 2) := by
          rw [mul_pow, mul_pow, hsq_e₁]; ring
      _ = k₀ ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one, hmid₀.2]; ring
  · have hwPerp_pos : 0 < ‖wPerp‖ := norm_pos_iff.2 hwPerp_ne
    let e₂ : Euc d := (1 / ‖wPerp‖) • wPerp
    have hwPerp_0 : ⟪wPerp, e₀⟫_ℝ = 0 := by
      dsimp only [wPerp]
      rw [inner_sub_left, real_inner_smul_left, h10, hw₀_e₀, mul_zero, sub_zero]
    have hσ₀_eq : σ₀ = (-(‖y‖ / 2)) • e₀ + ⟪w₀, e₁⟫_ℝ • e₁ + ‖wPerp‖ • e₂ := by
      rw [norm_smul_unit_smul hwPerp_ne, ← hhalf_y]; dsimp only [wPerp, w₀]; module
    have hsq_sum : (‖y‖ / 2) ^ 2 + ⟪w₀, e₁⟫_ℝ ^ 2 + ‖wPerp‖ ^ 2 = k₀ ^ 2 := by
      have hwPerp_sq : ‖wPerp‖ ^ 2 = ‖w₀‖ ^ 2 - ⟪w₀, e₁⟫_ℝ ^ 2 := norm_sub_proj_sq he₁_norm
      linarith [hmid₀.2]
    exact ⟨e₂, norm_unit_smul hwPerp_ne,
      by dsimp only [e₂]; rw [real_inner_smul_left, hwPerp_0, mul_zero],
      by dsimp only [e₂]; rw [real_inner_smul_left, inner_proj_sub_self he₁_norm, mul_zero],
      ⟪w₀, e₁⟫_ℝ, ‖wPerp‖, σ₀, hwPerp_pos, hsq_sum, hσ₀_eq,
      hσ₀_mem.2.2.1, hσ₀_mem.2.2.2.1, hσ₀_mem.2.2.2.2⟩

private lemma exists_shift_params_for_openBy {d : ℕ} {k₀ : ℝ} (hk₀ : 0 < k₀)
    {ω ν y e₀ e₁ e₂ σ₁ : Euc d} {α₁ β₁ : ℝ}
    (hν : ‖ν‖ = 1) (hy_ne : y ≠ 0) (hy_lt : ‖y‖ < 2 * k₀)
    (he₀_norm : ‖e₀‖ = 1) (he₁_norm : ‖e₁‖ = 1) (he₂_norm : ‖e₂‖ = 1)
    (hy_e₀ : y = ‖y‖ • e₀) (h01 : ⟪e₀, e₁⟫_ℝ = 0) (he₂_0 : ⟪e₂, e₀⟫_ℝ = 0)
    (he₂_1 : ⟪e₂, e₁⟫_ℝ = 0) (hνy_pos : 0 < ‖ν - ⟪ν, e₀⟫_ℝ • e₀‖)
    (hν_decomp : ν = ⟪ν, e₀⟫_ℝ • e₀ + ‖ν - ⟪ν, e₀⟫_ℝ • e₀‖ • e₁)
    (hβ₁_pos : 0 < β₁) (hsq_sum : (‖y‖ / 2) ^ 2 + α₁ ^ 2 + β₁ ^ 2 = k₀ ^ 2)
    (hσ₁_eq : σ₁ = (-(‖y‖ / 2)) • e₀ + α₁ • e₁ + β₁ • e₂)
    (hσ₁ω : 0 < ⟪σ₁, ω⟫_ℝ) (hσ₁Hω : 0 < ⟪σ₁, householderReflect ν ω⟫_ℝ)
    (hσ₁ed : 0 < ⟪σ₁ + y, stdLastBasis d⟫_ℝ) :
    ∃ (δ₁ ηs lam₀ ε : ℝ) (σ' : ℝ × ℝ → Euc d) (slope intercept : ℝ → ℝ),
      0 < δ₁ ∧ 0 < ηs ∧ 0 < ε ∧ 0 < slope 0 ∧ 0 < slope δ₁ ∧ ‖y + δ₁ • ν‖ < 2 * k₀ ∧
        |δ₁ / 2 + (slope δ₁ * α₁ + intercept δ₁) - lam₀| < ε / 2 ∧
        (3 / 2 : ℝ) * ε < slope δ₁ * ηs ∧ lam₀ = slope 0 * α₁ + intercept 0 ∧
        ε = slope 0 * ηs / 2 ∧
        (∀ s ∈ Set.Ioo (α₁ - ηs) (α₁ + ηs),
          σ' (0, s) ∈ sigmaTwo k₀ ω ν ∧ σ' (0, s) + y ∈ hemisphere k₀ (stdLastBasis d) ∧
            ⟪σ' (0, s), ν⟫_ℝ = slope 0 * s + intercept 0) ∧
        (∀ s ∈ Set.Ioo (α₁ - ηs) (α₁ + ηs),
          σ' (δ₁, s) ∈ sigmaTwo k₀ ω ν ∧
            σ' (δ₁, s) + (y + δ₁ • ν) ∈ hemisphere k₀ (stdLastBasis d) ∧
            ⟪σ' (δ₁, s), ν⟫_ℝ = slope δ₁ * s + intercept δ₁) := by
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.2 hy_ne
  set νy := ν - ⟪ν, e₀⟫_ℝ • e₀
  let y'₀ : ℝ → ℝ := fun δ ↦ ‖y‖ + δ * ⟪ν, e₀⟫_ℝ
  let y'₁ : ℝ → ℝ := fun δ ↦ δ * ‖νy‖
  let c₀ : ℝ × ℝ → ℝ := fun p ↦ -(((y'₀ p.1) ^ 2 + (y'₁ p.1) ^ 2) / 2 + p.2 * y'₁ p.1) / y'₀ p.1
  let radSq : ℝ × ℝ → ℝ := fun p ↦ k₀ ^ 2 - (c₀ p) ^ 2 - p.2 ^ 2
  let σ' : ℝ × ℝ → Euc d := fun p ↦ c₀ p • e₀ + p.2 • e₁ + Real.sqrt (radSq p) • e₂
  let slope : ℝ → ℝ := fun δ ↦ ‖νy‖ - ⟪ν, e₀⟫_ℝ * y'₁ δ / y'₀ δ
  let intercept : ℝ → ℝ := fun δ ↦ -(⟪ν, e₀⟫_ℝ * ((y'₀ δ) ^ 2 + (y'₁ δ) ^ 2) / (2 * y'₀ δ))
  have hy'₀_0 : y'₀ 0 = ‖y‖ := by simp [y'₀]
  have hy'₁_0 : y'₁ 0 = 0 := by simp [y'₁]
  have hc₀_0 : c₀ (0, α₁) = -(‖y‖ / 2) := by
    dsimp only [c₀]; rw [hy'₀_0, hy'₁_0]; field_simp [hy_pos.ne']; ring
  have hrad_0 : radSq (0, α₁) = β₁ ^ 2 := by dsimp only [radSq]; rw [hc₀_0]; linarith
  have hσ'_0 : σ' (0, α₁) = σ₁ := by
    dsimp only [σ']; rw [hc₀_0, hrad_0, Real.sqrt_sq hβ₁_pos.le]; exact hσ₁_eq.symm
  have hslope_0 : slope 0 = ‖νy‖ := by simp [slope, hy'₁_0]
  have hcont_y'₀ : Continuous y'₀ := continuous_const.add (continuous_id.mul continuous_const)
  have hcont_y'₁ : Continuous y'₁ := continuous_id.mul continuous_const
  have hcont_c₀ : ContinuousAt c₀ (0, α₁) :=
    (((((hcont_y'₀.comp continuous_fst).pow 2).add
      ((hcont_y'₁.comp continuous_fst).pow 2)).div_const 2 |>.add
      (continuous_snd.mul (hcont_y'₁.comp continuous_fst))).neg.continuousAt).div
      (hcont_y'₀.comp continuous_fst).continuousAt (by simp [hy'₀_0, hy_pos.ne'])
  have hcont_rad : ContinuousAt radSq (0, α₁) :=
    (continuousAt_const.sub (hcont_c₀.pow 2)).sub (continuous_snd.continuousAt.pow 2)
  have hcont_σ' : ContinuousAt σ' (0, α₁) :=
    ((hcont_c₀.smul continuousAt_const).add
      (continuous_snd.continuousAt.smul continuousAt_const)).add
      (hcont_rad.sqrt.smul continuousAt_const)
  have hcont_slope : ContinuousAt slope 0 := continuousAt_const.sub
    ((continuousAt_const.mul hcont_y'₁.continuousAt).div
      hcont_y'₀.continuousAt (by simp [hy'₀_0, hy_pos.ne']))
  have hcont_intercept : ContinuousAt intercept 0 :=
    ((continuousAt_const.mul ((hcont_y'₀.continuousAt.pow 2).add
      (hcont_y'₁.continuousAt.pow 2))).div (continuousAt_const.mul hcont_y'₀.continuousAt)
      (by simp [hy'₀_0, hy_pos.ne'])).neg
  have hev_pair : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, α₁),
      0 < radSq p ∧ 0 < ⟪σ' p, ω⟫_ℝ ∧ 0 < ⟪σ' p, householderReflect ν ω⟫_ℝ ∧
        0 < ⟪σ' p + (y + p.1 • ν), stdLastBasis d⟫_ℝ :=
    (hcont_rad.eventually (isOpen_Ioi.mem_nhds (by rw [hrad_0]; exact pow_pos hβ₁_pos 2))).and
      (((hcont_σ'.inner continuousAt_const).eventually
        ((isOpen_lt continuous_const continuous_id).mem_nhds (by simpa [hσ'_0] using hσ₁ω))).and
      (((hcont_σ'.inner continuousAt_const).eventually
        ((isOpen_lt continuous_const continuous_id).mem_nhds (by simpa [hσ'_0] using hσ₁Hω))).and
      (((hcont_σ'.add (continuousAt_const.add
        (continuous_fst.continuousAt.smul continuousAt_const))).inner
          continuousAt_const).eventually
        ((isOpen_lt continuous_const continuous_id).mem_nhds (by simpa [hσ'_0] using hσ₁ed)))))
  rw [nhds_prod_eq, Filter.eventually_prod_iff] at hev_pair
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := hev_pair
  obtain ⟨ηs, hηs_pos, hηs_sub⟩ : ∃ ηs > 0, ∀ s ∈ Set.Ioo (α₁ - ηs) (α₁ + ηs), Q s := by
    obtain ⟨ηs, hηs_pos, hsub⟩ := Metric.mem_nhds_iff.1 hQ
    exact ⟨ηs, hηs_pos, fun s hs ↦ hsub (Metric.mem_ball.2
      (by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩))⟩
  let lam₀ : ℝ := slope 0 * α₁ + intercept 0
  let ε : ℝ := slope 0 * ηs / 2
  have hε_pos : 0 < ε := by dsimp only [ε]; rw [hslope_0]; positivity
  have h_delta : ∀ᶠ δ : ℝ in 𝓝 (0 : ℝ),
      P δ ∧ 0 < y'₀ δ ∧ ‖y + δ • ν‖ < 2 * k₀ ∧ 0 < slope δ ∧
        |δ / 2 + (slope δ * α₁ + intercept δ) - lam₀| < ε / 2 ∧
        (3 / 2 : ℝ) * ε < slope δ * ηs := by
    refine hP.and ((hcont_y'₀.continuousAt.eventually
      (isOpen_Ioi.mem_nhds (by simp [hy'₀_0, hy_pos]))).and
      (((continuous_const.add (continuous_id.smul continuous_const)).norm.continuousAt.eventually
      (isOpen_Iio.mem_nhds (by simpa using hy_lt))).and
      ((hcont_slope.eventually (isOpen_Ioi.mem_nhds (by simp [hslope_0, hνy_pos]))).and ?_)))
    have hcont_mid : ContinuousAt (fun δ : ℝ ↦ δ / 2 + (slope δ * α₁ + intercept δ)) 0 :=
      (continuousAt_id.div_const 2).add ((hcont_slope.mul continuousAt_const).add hcont_intercept)
    exact (((hcont_mid.sub continuousAt_const).norm).eventually
      (isOpen_Iio.mem_nhds (by simp [hε_pos]))).and
      ((hcont_slope.mul continuousAt_const).eventually (isOpen_Ioi.mem_nhds (by
        change (3 / 2 : ℝ) * (slope 0 * ηs / 2) < slope 0 * ηs
        rw [hslope_0]; linarith [mul_pos hνy_pos hηs_pos])))
  obtain ⟨rδ, hrδ_pos, hrδ_sub⟩ := Metric.mem_nhds_iff.1 h_delta
  let δ₁ : ℝ := rδ / 2
  have hδ₁_pos : 0 < δ₁ := half_pos hrδ_pos
  obtain ⟨hP0, hy'₀_0_pos, _, hslope0_pos, _, _⟩ := hrδ_sub (Metric.mem_ball_self hrδ_pos)
  obtain ⟨hP1, hy'₀_1_pos, hy1_lt, hslope1_pos, hmid1_lt, hwidth1_lt⟩ := hrδ_sub
    (Metric.mem_ball.2
      (by rw [Real.dist_eq, sub_zero, abs_of_pos hδ₁_pos]; exact half_lt_self hrδ_pos))
  have hbuild (δ s : ℝ) (hPδ : P δ) (hs : s ∈ Set.Ioo (α₁ - ηs) (α₁ + ηs))
      (hy'₀_pos : 0 < y'₀ δ) :
      σ' (δ, s) ∈ sigmaTwo k₀ ω ν ∧
      σ' (δ, s) + (y + δ • ν) ∈ hemisphere k₀ (stdLastBasis d) ∧
      ⟪σ' (δ, s), ν⟫_ℝ = slope δ * s + intercept δ := by
    obtain ⟨hrad_pos, hω, hHω, hed⟩ := hPQ hPδ (hηs_sub s hs)
    have h02 : ⟪e₀, e₂⟫_ℝ = 0 := by rw [real_inner_comm]; exact he₂_0
    have h12 : ⟪e₁, e₂⟫_ℝ = 0 := by rw [real_inner_comm]; exact he₂_1
    have hnorm_σ' : ‖σ' (δ, s)‖ = k₀ := (sq_eq_sq₀ (norm_nonneg _) hk₀.le).1 (by
      dsimp only [σ']; rw [norm_add_three_ortho_sq he₀_norm he₁_norm he₂_norm h01 h02 h12,
        Real.sq_sqrt hrad_pos.le]; dsimp only [radSq]; ring)
    have hnorm_η' : ‖σ' (δ, s) + (y + δ • ν)‖ = k₀ := (sq_eq_sq₀ (norm_nonneg _) hk₀.le).1 (by
      have hshift_eq : y + δ • ν = y'₀ δ • e₀ + y'₁ δ • e₁ := by
        rw [hy_e₀, hν_decomp]; dsimp only [y'₀, y'₁]; module
      have hsum_vec : σ' (δ, s) + (y + δ • ν) =
          (c₀ (δ, s) + y'₀ δ) • e₀ + (s + y'₁ δ) • e₁ + Real.sqrt (radSq (δ, s)) • e₂ := by
        rw [hshift_eq]; dsimp only [σ']; module
      rw [hsum_vec, norm_add_three_ortho_sq he₀_norm he₁_norm he₂_norm h01 h02 h12,
        Real.sq_sqrt hrad_pos.le]
      have hc₀_lin : 2 * c₀ (δ, s) * y'₀ δ + 2 * s * y'₁ δ + y'₀ δ ^ 2 + y'₁ δ ^ 2 = 0 := by
        dsimp only [c₀]; field_simp [hy'₀_pos.ne']; ring
      dsimp only [radSq]; linarith)
    have hmem := (mem_sigmaTwo_and_add_mem_hemisphere_iff hν).2 ⟨hnorm_σ', hnorm_η', hω, hHω, hed⟩
    refine ⟨hmem.1, hmem.2, ?_⟩
    have h10 : ⟪e₁, e₀⟫_ℝ = 0 := by rw [real_inner_comm]; exact h01
    have he₁_ν : ⟪e₁, ν⟫_ℝ = ‖νy‖ := by
      rw [hν_decomp, inner_add_right, real_inner_smul_right, real_inner_smul_right, h10,
        real_inner_self_eq_norm_sq, he₁_norm]; ring
    have he₂_ν : ⟪e₂, ν⟫_ℝ = 0 := by
      rw [hν_decomp, inner_add_right, real_inner_smul_right, real_inner_smul_right, he₂_0, he₂_1]
      ring
    calc ⟪σ' (δ, s), ν⟫_ℝ = c₀ (δ, s) * ⟪ν, e₀⟫_ℝ + s * ‖νy‖ := by
          simp only [σ', inner_add_left, real_inner_smul_left, real_inner_comm e₀ ν, he₁_ν, he₂_ν,
            mul_zero, add_zero]
      _ = slope δ * s + intercept δ := by
          dsimp only [c₀, slope, intercept]; field_simp [hy'₀_pos.ne']; ring
  exact ⟨δ₁, ηs, lam₀, ε, σ', slope, intercept, hδ₁_pos, hηs_pos, hε_pos, hslope0_pos,
    hslope1_pos, hy1_lt, hmid1_lt, hwidth1_lt, rfl, rfl,
    fun s hs ↦ by simpa using hbuild 0 s hP0 hs hy'₀_0_pos,
    fun s hs ↦ hbuild δ₁ s hP1 hs hy'₀_1_pos⟩

/-- In dimension `d ≥ 3`, for any `y ∈ ℬ^d_{2k₀} \ ℝν` with `F_y` non-empty, there exists a
distinct point `ỹ ∈ ℬ^d_{2k₀} ∩ (y + ℝν)` (`ỹ ≠ y`) such that `F_y ∩ F_{ỹ}` contains a
non-empty open line segment on `y + ℝν`. -/
theorem exists_ne_couplingSet_inter_openSegment {d : ℕ} (hd : 3 ≤ d) {k₀ : ℝ} (hk₀ : 0 < k₀)
    {ω ν y : Euc d} (hν : ‖ν‖ = 1) (hy_ball : y ∈ Metric.ball 0 (2 * k₀))
    (hy_span : y ∉ (ℝ ∙ ν : Set (Euc d)))
    (hFy : (couplingSet k₀ ω ν y).Nonempty) :
    ∃ ytilde ∈ Metric.ball 0 (2 * k₀),
      ytilde ∈ ({y} + (ℝ ∙ ν : Set (Euc d))) ∧ ytilde ≠ y ∧
      ∃ a b : ℝ, a < b ∧
        {y + (2 * lam) • ν | lam ∈ Set.Ioo a b} ⊆
          couplingSet k₀ ω ν y ∩ couplingSet k₀ ω ν ytilde := by
  have hy_lt : ‖y‖ < 2 * k₀ := by simpa [Metric.mem_ball, dist_zero_right] using hy_ball
  have hy_ne : y ≠ 0 := fun h0 ↦ hy_span (h0 ▸ Submodule.zero_mem _)
  set e₀ := (1 / ‖y‖) • y
  set νy := ν - ⟪ν, e₀⟫_ℝ • e₀
  set e₁ := (1 / ‖νy‖) • νy
  obtain ⟨he₀_norm, hνy_pos, he₁_norm, h01, hν_decomp,
      e₂, he₂_norm, he₂_0, he₂_1, α₁, β₁, σ₁, hβ₁_pos, hsq_sum, hσ₁_eq,
      hσ₁ω, hσ₁Hω, hσ₁ed⟩ := exists_ortho_frame_for_openBy hd hk₀ hν hy_lt hy_span hFy
  obtain ⟨δ₁, ηs, lam₀, ε, σ', slope, intercept, hδ₁_pos, hηs_pos, hε_pos, hslope0_pos,
      hslope1_pos, hy1_lt, hmid1_lt, hwidth1_lt, hlam₀_eq, hε_eq, hbuild0, hbuild1⟩ :=
    exists_shift_params_for_openBy hk₀ hν hy_ne hy_lt he₀_norm he₁_norm he₂_norm
      (norm_smul_unit_smul hy_ne).symm h01 he₂_0 he₂_1 hνy_pos hν_decomp hβ₁_pos hsq_sum hσ₁_eq
      hσ₁ω hσ₁Hω hσ₁ed
  let ytilde := y + δ₁ • ν
  refine ⟨ytilde, by simpa [Metric.mem_ball, dist_zero_right] using hy1_lt,
    Set.add_mem_add (Set.mem_singleton y) (Submodule.smul_mem _ _ (Submodule.subset_span
      (Set.mem_singleton ν))), ?_, lam₀ - ε / 2, lam₀ + ε / 2, by linarith, ?_⟩
  · intro h_eq
    rcases smul_eq_zero.1 (by simpa [ytilde] using h_eq : δ₁ • ν = 0) with hδ0 | hν0
    · linarith
    · rw [hν0, norm_zero] at hν; norm_num at hν
  · rintro z ⟨lam, hlam, rfl⟩
    constructor
    · let s₀ := (lam - intercept 0) / slope 0
      have hs₀_mem : s₀ ∈ Set.Ioo (α₁ - ηs) (α₁ + ηs) := by
        have hs₀_diff : |s₀ - α₁| < ηs := by
          rw [show s₀ - α₁ = (lam - lam₀) / slope 0 by
            dsimp only [s₀]; rw [hlam₀_eq]; field_simp [hslope0_pos.ne']; ring,
            abs_div, abs_of_pos hslope0_pos, div_lt_iff₀ hslope0_pos]
          have h1 : |lam - lam₀| < ε / 2 := abs_lt.2 ⟨by linarith [hlam.1], by linarith [hlam.2]⟩
          have h2 : ε / 2 < ηs * slope 0 := by rw [hε_eq]; linarith [mul_pos hslope0_pos hηs_pos]
          linarith
        rw [abs_sub_lt_iff] at hs₀_diff; exact ⟨by linarith, by linarith⟩
      obtain ⟨hσ', hη', hinner⟩ := hbuild0 s₀ hs₀_mem
      have hinner_lam : ⟪σ' (0, s₀), ν⟫_ℝ = lam := by
        rw [hinner]; dsimp only [s₀]; field_simp [hslope0_pos.ne']; ring
      rw [couplingSet_eq_image]
      refine ⟨σ' (0, s₀), ⟨hσ', ⟨σ' (0, s₀) + y, hη', by dsimp only; abel⟩⟩, ?_⟩
      dsimp only; rw [hinner_lam]
    · let s₁ := (lam - δ₁ / 2 - intercept δ₁) / slope δ₁
      have hs₁_mem : s₁ ∈ Set.Ioo (α₁ - ηs) (α₁ + ηs) := by
        have hs₁_diff : |s₁ - α₁| < ηs := by
          rw [show s₁ - α₁ = (lam - (δ₁ / 2 + (slope δ₁ * α₁ + intercept δ₁))) / slope δ₁ by
            dsimp only [s₁]; field_simp [hslope1_pos.ne']; ring,
            abs_div, abs_of_pos hslope1_pos, div_lt_iff₀ hslope1_pos]
          have hlam_abs : |lam - lam₀| < ε / 2 :=
            abs_lt.2 ⟨by linarith [hlam.1], by linarith [hlam.2]⟩
          have htri : |lam - (δ₁ / 2 + (slope δ₁ * α₁ + intercept δ₁))| ≤
              |lam - lam₀| + |δ₁ / 2 + (slope δ₁ * α₁ + intercept δ₁) - lam₀| := by
            simpa [abs_sub_comm] using
              abs_add_le (lam - lam₀) (lam₀ - (δ₁ / 2 + (slope δ₁ * α₁ + intercept δ₁)))
          linarith
        rw [abs_sub_lt_iff] at hs₁_diff; exact ⟨by linarith, by linarith⟩
      obtain ⟨hσ', hη', hinner⟩ := hbuild1 s₁ hs₁_mem
      have hinner_lam : ⟪σ' (δ₁, s₁), ν⟫_ℝ = lam - δ₁ / 2 := by
        rw [hinner]; dsimp only [s₁]; field_simp [hslope1_pos.ne']; ring
      rw [couplingSet_eq_image]
      refine ⟨σ' (δ₁, s₁), ⟨hσ', ⟨σ' (δ₁, s₁) + ytilde, hη', by dsimp only; abel⟩⟩, ?_⟩
      dsimp only [ytilde]; rw [hinner_lam, add_assoc, ← add_smul]; congr 2; ring

/-- In dimension `d ≥ 3`, for any `y ∈ ℬ^d_{2k₀} \ (ℝν \ {0})` with `F_y` non-empty, there exists
`ỹ ∈ ℬ^d_{2k₀} ∩ (y + ℝν)` such that `F_y ∩ F_{ỹ}` contains a non-empty open line segment on
`y + ℝν`. -/
theorem exists_couplingSet_inter_openSegment {d : ℕ} (hd : 3 ≤ d) {k₀ : ℝ} (hk₀ : 0 < k₀)
    {ω ν y : Euc d} (hν : ‖ν‖ = 1) (hy_ball : y ∈ Metric.ball 0 (2 * k₀))
    (hy_span : y ∉ ((ℝ ∙ ν : Set (Euc d)) \ {0}))
    (hFy : (couplingSet k₀ ω ν y).Nonempty) :
    ∃ ytilde ∈ Metric.ball 0 (2 * k₀),
      ytilde ∈ ({y} + (ℝ ∙ ν : Set (Euc d))) ∧
      ∃ a b : ℝ, a < b ∧
        {y + (2 * lam) • ν | lam ∈ Set.Ioo a b} ⊆
          couplingSet k₀ ω ν y ∩ couplingSet k₀ ω ν ytilde := by
  by_cases hy0 : y = 0
  · subst hy0
    obtain ⟨z, hz⟩ := hFy
    rw [couplingSet_eq_image] at hz
    obtain ⟨σ, ⟨hσ, ⟨η, hη, hsub⟩⟩, _⟩ := hz
    obtain ⟨ε, hε_pos, hε⟩ := exists_openIoo_levelCoupling_zero hk₀ hν hσ
      ((by simpa using hsub.symm : σ = η) ▸ hη)
    have h0_mem : (0 : Euc d) ∈ ({(0 : Euc d)} + (ℝ ∙ ν : Set (Euc d))) := by
      simpa only [add_zero] using Set.add_mem_add (Set.mem_singleton 0)
        (Submodule.zero_mem (ℝ ∙ ν : Submodule ℝ (Euc d)))
    refine ⟨0, hy_ball, h0_mem, ⟪σ, ν⟫_ℝ - ε, ⟪σ, ν⟫_ℝ + ε, by linarith, fun z hz' ↦ ?_⟩
    obtain ⟨lam, hlam, rfl⟩ := hz'
    rw [Set.inter_self]
    exact mem_couplingSet_iff_nonempty_levelCoupling.2 ⟨lam, rfl, hε lam hlam⟩
  · obtain ⟨ytilde, hy_b, hy_s, _, a, b, hab, hsub⟩ :=
      exists_ne_couplingSet_inter_openSegment hd hk₀ hν hy_ball (fun h ↦ hy_span ⟨h, hy0⟩) hFy
    exact ⟨ytilde, hy_b, hy_s, a, b, hab, hsub⟩

end Papers.arxiv_2602_17344

end
