module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Terence L. J. Harris, Pertti Mattila, "On
   the parabolic Hausdorff dimension of orthogonal projections", arXiv:2606.27191,
   https://arxiv.org/abs/2606.27191. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_27191.HomogeneousProjections

import PaperLib.Analysis.TwoEndsFurstenberg.Frostman
import PaperLib.MeasureTheory.Geometric.FrostmanLemma
import PaperLib.MeasureTheory.Geometric.SymbolicFrostman
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Geometry.Euclidean.Volume.Measure
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Topology.Sequences
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Sharpness Examples for Homogeneous Parabolic Projections

Complete formalization of all Section 4 sharpness constructions (`main.tex`, lines 395, 423–428)
of Harris–Mattila under standard Lean axioms:

1. Exact parabolic dimension formula $\dim(H_k \times T) = k + 2 \dim_E T$ for vertical products.
2. Cylinder examples $A = B \times \mathbb{R}$ showing sharpness of `projhom1_parabolicDim_ge`.
3. Horizontal subsets $A \subseteq H_n$ showing sharpness of Parts 1 and 2 of `projhom2`.
4. Vertical products $A = H_n \times B$ and a full-dimension Lebesgue-null Cantor union witness
   $B \subseteq [0, 1]$ with $\dim_E B = 1$, $\mathcal{L}^1(B) = 0$ for Part 3 of `projhom2`.

## Main declarations

- `Papers.arxiv_2606_27191.parabolicDim_timeSet_eq`: $\dim(H_k \times T) = k + 2 \dim_E T$.
- `Papers.arxiv_2606_27191.projhom1_sharp_cylinder`: cylinder sharpness for `projhom1`.
- `Papers.arxiv_2606_27191.projhom2_sharp_horizontal`: horizontal sharpness for `projhom2`.
- `Papers.arxiv_2606_27191.projhom2_sharp_product`,
  `Papers.arxiv_2606_27191.projhom2_sharp_product_null`: product sharpness and full-dimension
  Lebesgue-null witness for Part 3 of `projhom2`.

## Source correspondence

- `main.tex` (`arXiv:2606.27191`): Section 4 (`lines 395,
  423–428`), sharpness examples for `\label{projhom1}` and `\label{projhom2}`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_27191

open Filter MeasureTheory Metric Module Set Topology
open scoped ENNReal NNReal InnerProductSpace

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

private lemma le_of_sq_le_sq_hs {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b :=
  (le_abs_self a).trans (abs_of_nonneg hb ▸ sq_le_sq.mp h)

private def realToEuclid1 : ℝ ≃ₗᵢ[ℝ] Euc 1 where
  toFun t := WithLp.toLp 2 fun _ : Fin 1 ↦ t
  invFun v := v.ofLp 0
  left_inv _ := rfl
  right_inv v := by ext i; obtain rfl := Fin.eq_zero i; rfl
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl
  norm_map' t := by simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]

private lemma exists_frostman_on_euc {d : ℕ} {E : Set (Euc d)} (hE : MeasurableSet E)
    (hE_ne : E.Nonempty) {α : ℝ} (hα : 0 ≤ α) (hlt : α = 0 ∨ ENNReal.ofReal α < dimH E) :
    ∃ (μ : Measure (Euc d)) (C : ℝ≥0∞),
      IsFiniteMeasure μ ∧ μ Eᶜ = 0 ∧ 0 < μ E ∧ IsFrostmanMeasure μ α C ⊤ := by
  rcases hlt with rfl | hlt
  · refine ⟨Measure.dirac hE_ne.some, 1, inferInstance, ?_, ?_, ENNReal.zero_lt_top,
      ENNReal.one_ne_top, fun x r _ ↦ ?_⟩
    · rw [Measure.dirac_apply' _ hE.compl]; simp [hE_ne.some_mem]
    · rw [Measure.dirac_apply' _ hE]; simp [hE_ne.some_mem]
    · rw [ENNReal.rpow_zero, mul_one]; exact (measure_mono (subset_univ _)).trans_eq (by simp)
  · let αnn : ℝ≥0 := ⟨α, hα⟩
    have hH : 0 < μH[α] E := (hausdorffMeasure_of_lt_dimH (d := αnn)
      (by rwa [ENNReal.ofReal_eq_coe_nnreal hα] at hlt)) ▸ ENNReal.zero_lt_top
    exact MeasureTheory.exists_frostmanMeasure_of_measurableSet hα hE hH

private lemma ofReal_add_le_parabolicDim_prod {n : ℕ} {B₁ : Set (Euc n)} {B₂ : Set ℝ}
    (hB₁ : MeasurableSet B₁) (hB₁_ne : B₁.Nonempty) (hB₂ : MeasurableSet B₂)
    (hB₂_ne : B₂.Nonempty) {α₁ α₂ : ℝ} (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂)
    (hlt₁ : α₁ = 0 ∨ ENNReal.ofReal α₁ < dimH B₁)
    (hlt₂ : α₂ = 0 ∨ ENNReal.ofReal α₂ < dimH B₂) :
    ENNReal.ofReal (α₁ + 2 * α₂) ≤
      parabolicDim {p : Euc (n + 1) | spatialPart p ∈ B₁ ∧ timePart p ∈ B₂} := by
  let B₂' : Set (Euc 1) := realToEuclid1 '' B₂
  have hB₂' : MeasurableSet B₂' :=
    realToEuclid1.toHomeomorph.measurableEmbedding.measurableSet_image.mpr hB₂
  have hdim₂ : dimH B₂' = dimH B₂ := realToEuclid1.isometry.dimH_image B₂
  obtain ⟨μ₁, C₁, _, _, hpos₁, hF₁⟩ := exists_frostman_on_euc hB₁ hB₁_ne hα₁ hlt₁
  obtain ⟨μ₂, C₂, _, _, hpos₂, hF₂⟩ :=
    exists_frostman_on_euc hB₂' (hB₂_ne.image _) hα₂ (hdim₂.symm ▸ hlt₂)
  let φ : Euc n × Euc 1 → ParabolicSpace n := fun z ↦ toParabolic n (mkSpaceTime z.1 (z.2.ofLp 0))
  have hφ_cont : Continuous φ := by
    rw [show φ = fun z ↦ toParabolic n (spatialIncl z.1 + (z.2.ofLp 0) • verticalUnit n) from
      funext fun z ↦ by simp [φ, mkSpaceTime_def]]
    exact (toParabolic n).continuous.comp
      ((spatialIncl.continuous.comp continuous_fst).add
        (((continuous_apply 0).comp
          ((PiLp.continuous_ofLp 2 (fun _ : Fin 1 ↦ ℝ)).comp continuous_snd)).smul
          continuous_const))
  let ν : Measure (ParabolicSpace n) := (μ₁.prod μ₂).map φ
  have hFrost : IsFrostmanMeasure ν (α₁ + 2 * α₂) (C₁ * C₂) 1 := by
    refine ⟨zero_lt_one, ENNReal.mul_ne_top hF₁.const_ne_top hF₂.const_ne_top, fun p r hr1 ↦ ?_⟩
    lift r to ℝ≥0 using (hr1.trans_lt ENNReal.one_lt_top).ne
    rw [Metric.closedEBall_coe,
      Measure.map_apply hφ_cont.measurable isClosed_closedBall.measurableSet]
    let S₁ := Metric.closedBall (spatialPart p.toEuclid) r
    let S₂ := Metric.closedBall (realToEuclid1 (timePart p.toEuclid)) ((r : ℝ) ^ 2)
    have hsub : φ ⁻¹' Metric.closedBall p r ⊆ S₁ ×ˢ S₂ := fun ⟨x, y⟩ hxy ↦ by
      rw [mem_preimage, Metric.mem_closedBall, dist_parabolicSpace_def, toEuclid_toParabolic,
        show mkSpaceTime x (y.ofLp 0) - p.toEuclid =
          mkSpaceTime (x - spatialPart p.toEuclid) (y.ofLp 0 - timePart p.toEuclid) by
          rw [mkSpaceTime_sub, mkSpaceTime_spatialPart_timePart]] at hxy
      refine ⟨?_, ?_⟩
      · simpa [S₁, Metric.mem_closedBall, dist_eq_norm] using
          (norm_spatialPart_le_parabolicNorm _).trans hxy
      · have ht := (abs_timePart_le_parabolicNorm_sq _).trans
          (pow_le_pow_left₀ (parabolicNorm_nonneg _) hxy 2)
        have hd : dist y (realToEuclid1 (timePart p.toEuclid)) =
            |y.ofLp 0 - timePart p.toEuclid| := by
          rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_one]
          simp [realToEuclid1, Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
        simpa [S₂, Metric.mem_closedBall, hd] using ht
    have h1 := hF₁.measure_closedBall_le_of_top (spatialPart p.toEuclid) r.coe_nonneg
    have h2 := hF₂.measure_closedBall_le_of_top
      (realToEuclid1 (timePart p.toEuclid)) (sq_nonneg r)
    calc (μ₁.prod μ₂) (φ ⁻¹' Metric.closedBall p r)
        ≤ (μ₁.prod μ₂) (S₁ ×ˢ S₂) := measure_mono hsub
      _ = μ₁ S₁ * μ₂ S₂ := Measure.prod_prod S₁ S₂
      _ ≤ (C₁ * ENNReal.ofReal r ^ α₁) * (C₂ * ENNReal.ofReal ((r : ℝ) ^ 2) ^ α₂) :=
          mul_le_mul' h1 h2
      _ = (C₁ * C₂) * (r : ℝ≥0∞) ^ (α₁ + 2 * α₂) := by
          rw [ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_pow r.coe_nonneg,
            ENNReal.ofReal_coe_nnreal, show (r : ℝ≥0∞) ^ 2 = (r : ℝ≥0∞) ^ (2 : ℝ) by norm_cast,
            ← ENNReal.rpow_mul, mul_mul_mul_comm]
          congr 1; rcases eq_or_ne (r : ℝ≥0∞) 0 with hr0 | hr0
          · rcases eq_or_lt_of_le hα₁ with rfl | h1 <;> rcases eq_or_lt_of_le hα₂ with rfl | h2
            · simp [hr0]
            · simp [hr0, ENNReal.zero_rpow_of_pos (mul_pos zero_lt_two h2)]
            · simp [hr0, ENNReal.zero_rpow_of_pos h1]
            · simp [hr0, ENNReal.zero_rpow_of_pos h1,
                ENNReal.zero_rpow_of_pos (mul_pos zero_lt_two h2),
                ENNReal.zero_rpow_of_pos (add_pos h1 (mul_pos zero_lt_two h2))]
          · exact (ENNReal.rpow_add _ _ hr0 ENNReal.coe_ne_top).symm
  let A : Set (Euc (n + 1)) := {p | spatialPart p ∈ B₁ ∧ timePart p ∈ B₂}
  have hA_meas : MeasurableSet A :=
    (hB₁.preimage spatialPart.continuous.measurable).inter
      (hB₂.preimage timePart.continuous.measurable)
  have hν_pos : ν (toParabolic n '' A) ≠ 0 := by
    rw [Measure.map_apply hφ_cont.measurable
      ((toParabolic n).measurableEmbedding.measurableSet_image.mpr hA_meas)]
    have hprod_sub : B₁ ×ˢ B₂' ⊆ φ ⁻¹' (toParabolic n '' A) := by
      rintro ⟨x, y⟩ ⟨hx, t, ht, rfl⟩
      exact ⟨mkSpaceTime x t, ⟨by simp [hx], by simp [ht]⟩, by simp [φ, realToEuclid1]⟩
    have hpos : 0 < (μ₁.prod μ₂) (B₁ ×ˢ B₂') := by
      rw [Measure.prod_prod]; exact ENNReal.mul_pos hpos₁.ne' hpos₂.ne'
    exact (hpos.trans_le (measure_mono hprod_sub)).ne'
  rw [parabolicDim_def]; exact hFrost.ofReal_le_dimH hν_pos

private lemma exists_dimH_approx {X : Type*} [EMetricSpace X] (E : Set X) (hfin : dimH E ≠ ⊤)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ α : ℝ, 0 ≤ α ∧ (α = 0 ∨ ENNReal.ofReal α < dimH E) ∧ dimH E ≤ ENNReal.ofReal (α + δ) := by
  by_cases h0 : dimH E = 0
  · exact ⟨0, le_rfl, Or.inl rfl, by simp [h0]⟩
  · let α := max 0 ((dimH E).toReal - δ)
    refine ⟨α, le_max_left _ _, Or.inr ?_, ?_⟩
    · rw [← ENNReal.ofReal_toReal hfin]
      exact (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos h0 hfin)).mpr
        (max_lt (ENNReal.toReal_pos h0 hfin) (by linarith))
    · rw [← ENNReal.ofReal_toReal hfin]
      exact ENNReal.ofReal_le_ofReal (by linarith [le_max_right (0 : ℝ) ((dimH E).toReal - δ)])

private lemma dimH_add_two_mul_le_parabolicDim_prod {n : ℕ} {B₁ : Set (Euc n)} {B₂ : Set ℝ}
    (hB₁ : MeasurableSet B₁) (hB₁_ne : B₁.Nonempty) (hB₂ : MeasurableSet B₂)
    (hB₂_ne : B₂.Nonempty) :
    dimH B₁ + 2 * dimH B₂ ≤
      parabolicDim {p : Euc (n + 1) | spatialPart p ∈ B₁ ∧ timePart p ∈ B₂} := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hε3 : (0 : ℝ) < (ε : ℝ) / 3 := by positivity
  obtain ⟨α₁, hα₁, hlt₁, hle₁⟩ := exists_dimH_approx B₁ (Real.dimH_ne_top B₁) hε3
  obtain ⟨α₂, hα₂, hlt₂, hle₂⟩ := exists_dimH_approx B₂ (Real.dimH_ne_top B₂) hε3
  calc dimH B₁ + 2 * dimH B₂
      ≤ ENNReal.ofReal (α₁ + (ε : ℝ) / 3) + 2 * ENNReal.ofReal (α₂ + (ε : ℝ) / 3) :=
        add_le_add hle₁ (mul_le_mul_right hle₂ 2)
    _ = ENNReal.ofReal (α₁ + 2 * α₂) + ε := by
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
          ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_add (by positivity) ε.coe_nonneg]
        congr 1; ring
    _ ≤ parabolicDim {p | spatialPart p ∈ B₁ ∧ timePart p ∈ B₂} + ε :=
        add_le_add_left
          (ofReal_add_le_parabolicDim_prod hB₁ hB₁_ne hB₂ hB₂_ne hα₁ hα₂ hlt₁ hlt₂) _

/-- Parabolic Hausdorff dimension of a vertical product $H_k \times T \subseteq \mathbb{P}^k$
for any nonempty Borel set $T \subseteq \mathbb{R}$. -/
theorem parabolicDim_timeSet_eq (k : ℕ) {T : Set ℝ} (hT : MeasurableSet T) (hT_ne : T.Nonempty) :
    parabolicDim {p : EuclideanSpace ℝ (Fin (k + 1)) | timePart p ∈ T} = k + 2 * dimH T := by
  refine le_antisymm ?_ ?_
  · have hrank : Module.finrank ℝ (verticalAxis k) = 1 := by
      rw [verticalAxis_def, finrank_span_singleton (fun h0 ↦ by simpa using congrArg norm h0)]
    let U₀ : projectionGrassmannian (Euc (k + 1)) 1 :=
      ⟨(verticalAxis k).starProjection,
        starProjection_mem_projectionGrassmannian_iff.mpr hrank⟩
    have hU₀ : IsParabolicHomogeneous (LinearMap.range U₀.1.toLinearMap) := by
      rw [Submodule.range_starProjection]
      exact (isParabolicHomogeneous_iff_horizontal_or_vertical _).mpr
        (Or.inr ((isVerticalSubspace_def _).mpr le_rfl))
    have hperp : (LinearMap.range U₀.1.toLinearMap)ᗮ = horizontalPlane k := by
      rw [Submodule.range_starProjection]; ext p
      simp only [Submodule.mem_orthogonal, mem_verticalAxis_iff, mem_horizontalPlane_iff]
      refine ⟨fun hp ↦ ?_, fun hp q hq ↦ by
        rw [inner_eq_spatial_add_time, hq, hp, inner_zero_left, mul_zero, add_zero]⟩
      simpa [inner_eq_spatial_add_time] using hp (verticalUnit k) (by simp)
    have hdim_H : parabolicDim (horizontalPlane k : Set (Euc (k + 1))) = k := by
      rw [parabolicDim_submodule_of_isHorizontalSubspace
          ((isHorizontalSubspace_def _).mpr le_rfl),
        ← range_spatialIncl_eq_horizontalPlane k,
        LinearMap.finrank_range_of_inj spatialIncl.injective, finrank_euclideanSpace_fin]
    have himg : U₀.1 '' {p : Euc (k + 1) | timePart p ∈ T} =
        (fun t : ℝ ↦ t • verticalUnit k) '' T := by
      have hp_proj : ∀ q : Euc (k + 1),
          (verticalAxis k).starProjection q = timePart q • verticalUnit k := fun q ↦ by
        have h0 : (verticalAxis k).starProjection (spatialIncl (spatialPart q)) = 0 :=
          (Submodule.starProjection_apply_eq_zero_iff (verticalAxis k)).mpr fun w hw ↦ by
            rw [mem_verticalAxis_iff] at hw; rw [inner_eq_spatial_add_time, hw]; simp
        have hv : (verticalAxis k).starProjection (verticalUnit k) = verticalUnit k :=
          Submodule.starProjection_eq_self_iff.mpr
            (verticalAxis_def k ▸ Submodule.subset_span rfl)
        conv_lhs => rw [← mkSpaceTime_spatialPart_timePart q, mkSpaceTime_def, map_add, map_smul,
          h0, hv, zero_add]
      ext p; constructor
      · rintro ⟨q, hqT, rfl⟩; exact ⟨timePart q, hqT, (hp_proj q).symm⟩
      · rintro ⟨t, htT, rfl⟩
        refine ⟨t • verticalUnit k, by simpa using htT, ?_⟩
        exact Submodule.starProjection_eq_self_iff.mpr
          (verticalAxis_def k ▸ Submodule.smul_mem _ _ (Submodule.subset_span rfl))
    have hiso : Isometry (fun t : ℝ ↦ t • verticalUnit k) := Isometry.of_dist_eq fun t u ↦ by
      rw [dist_eq_norm, ← sub_smul, norm_smul, norm_verticalUnit, mul_one, Real.norm_eq_abs,
        Real.dist_eq]
    have hnh : ¬ IsHorizontalSubspace (verticalAxis k) := fun hH ↦ by
      have ht := isHorizontalSubspace_iff.mp hH (verticalUnit k)
        (isVerticalSubspace_iff.mp ((isVerticalSubspace_def _).mpr le_rfl))
      simp at ht
    have hdim_img : parabolicDim (U₀.1 '' {p : Euc (k + 1) | timePart p ∈ T}) = 2 * dimH T := by
      rw [himg, parabolicDim_eq_two_mul_dimH_of_finrank_eq_one hnh hrank (by
        rintro _ ⟨t, _, rfl⟩; exact verticalAxis_def k ▸ Submodule.smul_mem _ _
          (Submodule.subset_span rfl)), hiso.dimH_image]
    have h := parabolicDim_image_ge_of_isParabolicHomogeneous U₀ hU₀ {p | timePart p ∈ T}
    exact h.trans_eq (by rw [hperp, hdim_H, hdim_img, add_comm])
  · have h := dimH_add_two_mul_le_parabolicDim_prod (n := k) MeasurableSet.univ Set.univ_nonempty
      hT hT_ne
    rw [Real.dimH_univ_eq_finrank, finrank_euclideanSpace_fin] at h; simpa using h

/-- Sharpness of the horizontal projection theorem via cylinders $A = B \times \mathbb{R}$. -/
theorem projhom1_sharp_cylinder {n m : ℕ} (hm : m ≤ n)
    {B : Set (EuclideanSpace ℝ (Fin n))} (hB : MeasurableSet B) (hB_ne : B.Nonempty) :
    parabolicDim {p : EuclideanSpace ℝ (Fin (n + 1)) | spatialPart p ∈ B} = dimH B + 2 ∧
      parabolicDim (horizontalProj n '' {p | spatialPart p ∈ B}) =
        parabolicDim {p | spatialPart p ∈ B} - 2 ∧
      (dimH B ≤ m → ∀ᵐ P ∂(grassmannianMeasure n m hm),
        parabolicDim ((liftHorizontalProj P).1 '' {p | spatialPart p ∈ B}) =
          parabolicDim {p | spatialPart p ∈ B} - 2) := by
  let A : Set (Euc (n + 1)) := {p | spatialPart p ∈ B}
  have hpi : spatialPart '' A = B := by
    ext x
    exact ⟨fun ⟨p, hp, hpx⟩ ↦ hpx ▸ hp, fun hx ↦ ⟨mkSpaceTime x 0, by simp [A, hx], by simp⟩⟩
  have hdimA : parabolicDim A = dimH B + 2 := by
    refine le_antisymm ?_ ?_
    · have h := parabolicDim_horizontalProj_ge A
      rwa [parabolicDim_horizontalProj_eq_dimH_spatialPart, hpi] at h
    · have h :=
        dimH_add_two_mul_le_parabolicDim_prod hB hB_ne MeasurableSet.univ Set.univ_nonempty
      rw [Real.dimH_univ] at h; simpa [A] using h
  refine ⟨hdimA, ?_, fun hBm ↦ ?_⟩
  · rw [parabolicDim_horizontalProj_eq_dimH_spatialPart, hpi, hdimA,
      ENNReal.add_sub_cancel_right ENNReal.ofNat_ne_top]
  · filter_upwards [marstrand_projection_dimH hm hB hBm] with P hP
    rw [(parabolicDim_liftHorizontalProj_eq P A).1, hpi, hP, hdimA,
      ENNReal.add_sub_cancel_right ENNReal.ofNat_ne_top]

/-- Sharpness upper bound for vertical projections on horizontal subsets $A \subseteq H_n$. -/
theorem projhom2_sharp_horizontal {n m : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hA : A ⊆ (horizontalPlane n : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) m) :
    parabolicDim ((verticalLiftProj P).1 '' A) ≤ min (parabolicDim A) m := by
  refine le_min (parabolicDim_verticalLiftProj_le P A) ?_
  have hsub : (verticalLiftProj P).1 '' A ⊆
      (LinearMap.range (liftHorizontalProj P).1.toLinearMap : Set (Euc (n + 1))) := by
    rintro _ ⟨p, hpA, rfl⟩
    refine ⟨p, ?_⟩
    change (liftHorizontalProj P).1 p = (verticalLiftProj P).1 p
    simp [liftHorizontalProj_apply, verticalLiftProj_apply, mem_horizontalPlane_iff.mp (hA hpA)]
  exact (parabolicDim_mono hsub).trans_eq
    (parabolicDim_range_of_isHorizontalSubspace (liftHorizontalProj P)
      (isHorizontalSubspace_range_liftHorizontalProj P))

private def projRangeIso {n m : ℕ} (P : projectionGrassmannian (Euc n) m) :
    Euc m ≃ₗᵢ[ℝ] ↥(LinearMap.range P.1.toLinearMap) :=
  ((stdOrthonormalBasis ℝ (LinearMap.range P.1.toLinearMap)).reindex
    (finCongr (finrank_range_of_mem_projectionGrassmannian P.2))).repr.symm

private def verticalRangeIso {n m : ℕ} (P : projectionGrassmannian (Euc n) m) :
    Euc (m + 1) →ₗᵢ[ℝ] Euc (n + 1) where
  toFun q := mkSpaceTime (projRangeIso P (spatialPart q)).1 (timePart q)
  map_add' q₁ q₂ := by simp [mkSpaceTime_add]
  map_smul' c q := by simp [mkSpaceTime_smul]
  norm_map' q := by
    have hnorm : ‖(projRangeIso P (spatialPart q)).1‖ = ‖spatialPart q‖ :=
      (projRangeIso P).norm_map (spatialPart q)
    refine le_antisymm ?_ ?_ <;> refine le_of_sq_le_sq_hs (norm_nonneg _) ?_ <;>
      simp [norm_sq_eq_spatial_add_time, hnorm]

private lemma verticalRangeIso_image_timeSet {n m : ℕ}
    (P : projectionGrassmannian (Euc n) m) (B : Set ℝ) :
    (verticalLiftProj P).1 '' {p : Euc (n + 1) | timePart p ∈ B} =
      verticalRangeIso P '' {q : Euc (m + 1) | timePart q ∈ B} := by
  ext y; constructor
  · rintro ⟨p, hpB, rfl⟩
    refine ⟨mkSpaceTime ((projRangeIso P).symm ⟨P.1 (spatialPart p), LinearMap.mem_range_self _ _⟩)
      (timePart p), by simpa using hpB, ?_⟩
    simp [verticalRangeIso, verticalLiftProj_apply]
  · rintro ⟨q, hqB, rfl⟩
    refine ⟨verticalRangeIso P q, by simpa [verticalRangeIso] using hqB, ?_⟩
    obtain ⟨x, hx⟩ := (projRangeIso P (spatialPart q)).2
    have hPx : P.1 (projRangeIso P (spatialPart q)).1 = (projRangeIso P (spatialPart q)).1 := by
      rw [← hx]; exact congr($(P.2.2.1.eq) x)
    simp [verticalRangeIso, verticalLiftProj_apply, hPx]

private lemma parabolicNorm_verticalRangeIso {n m : ℕ}
    (P : projectionGrassmannian (Euc n) m) (q : Euc (m + 1)) :
    parabolicNorm (verticalRangeIso P q) = parabolicNorm q := by
  have hnorm : ‖(projRangeIso P (spatialPart q)).1‖ = ‖spatialPart q‖ :=
    (projRangeIso P).norm_map (spatialPart q)
  simp [verticalRangeIso, parabolicNorm_def, hnorm]

/-- Sharpness of the vertical projection theorem (Part 3) on products $A = H_n \times B$:
`m ≤ n` guarantees `projectionGrassmannian (Euc n) m` is nonempty, and every `P` attains exact
sharpness `dim (V_P(A)) = m + 2 dim_E B = dim A + m - n`. -/
theorem projhom2_sharp_product {n m : ℕ} (hm : m ≤ n)
    {B : Set ℝ} (hB : MeasurableSet B) (hB_ne : B.Nonempty) :
    parabolicDim {p : EuclideanSpace ℝ (Fin (n + 1)) | timePart p ∈ B} = n + 2 * dimH B ∧
      Nonempty (projectionGrassmannian (EuclideanSpace ℝ (Fin n)) m) ∧
      ∀ P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) m,
        parabolicDim ((verticalLiftProj P).1 ''
            {p : EuclideanSpace ℝ (Fin (n + 1)) | timePart p ∈ B}) = m + 2 * dimH B ∧
          parabolicDim ((verticalLiftProj P).1 ''
              {p : EuclideanSpace ℝ (Fin (n + 1)) | timePart p ∈ B}) =
            parabolicDim {p : EuclideanSpace ℝ (Fin (n + 1)) | timePart p ∈ B} + m - n := by
  have hdimA := parabolicDim_timeSet_eq n hB hB_ne
  refine ⟨hdimA, ⟨stdCoordProj n m hm⟩, fun P ↦ ?_⟩
  have hiso : Isometry fun q : ParabolicSpace m ↦ toParabolic n (verticalRangeIso P q.toEuclid) :=
    Isometry.of_dist_eq fun q₁ q₂ ↦ by
      simp [dist_parabolicSpace_def, ← map_sub, parabolicNorm_verticalRangeIso]
  have hdim_img :
      parabolicDim ((verticalLiftProj P).1 ''
        {p : EuclideanSpace ℝ (Fin (n + 1)) | timePart p ∈ B}) = m + 2 * dimH B := by
    rw [verticalRangeIso_image_timeSet, parabolicDim_def,
      show toParabolic n '' (verticalRangeIso P '' {q | timePart q ∈ B}) =
        (fun q : ParabolicSpace m ↦ toParabolic n (verticalRangeIso P q.toEuclid)) ''
          (toParabolic m '' {q | timePart q ∈ B}) by ext; simp [toParabolic_def],
      hiso.dimH_image, ← parabolicDim_def, parabolicDim_timeSet_eq m hB hB_ne]
  refine ⟨hdim_img, ?_⟩
  rw [hdim_img, hdimA,
    show (n : ℝ≥0∞) + 2 * dimH B + m - n = (2 * dimH B + m + n) - n by ring_nf,
    ENNReal.add_sub_cancel_right (ENNReal.natCast_ne_top n), add_comm]

private def cantorEval (ρ : ℝ) (ω : ℕ → Bool) : ℝ :=
  ∑' k : ℕ, if ω k then (1 - ρ) * ρ ^ k else 0

private lemma summable_cantorEval {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (ω : ℕ → Bool) :
    Summable fun k : ℕ ↦ if ω k then (1 - ρ) * ρ ^ k else 0 :=
  Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
    (fun _ ↦ by split_ifs <;> [exact le_rfl; positivity])
    ((summable_geometric_of_lt_one hρ0.le hρ1).mul_left (1 - ρ))

private lemma sum_add_tsum_nat_add_real {f : ℕ → ℝ} (hf : Summable f) (k : ℕ) :
    ∑' i, f i = (∑ i ∈ Finset.range k, f i) + ∑' i, f (i + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ih, Finset.sum_range_succ, add_assoc]
    congr 1
    have hsplit := (hf.comp_injective (add_left_injective k)).tsum_eq_zero_add
    dsimp [Function.comp_def] at hsplit
    rw [zero_add] at hsplit
    rw [hsplit]
    congr 1
    refine tsum_congr fun i ↦ ?_
    ring_nf

private lemma cantor_tail_le {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (ω : ℕ → Bool) (k : ℕ) :
    0 ≤ (∑' i : ℕ, if ω (i + k) then (1 - ρ) * ρ ^ (i + k) else 0) ∧
      (∑' i : ℕ, if ω (i + k) then (1 - ρ) * ρ ^ (i + k) else 0) ≤ ρ ^ k := by
  have hs := (summable_cantorEval hρ0 hρ1 ω).comp_injective (add_left_injective k)
  refine ⟨tsum_nonneg fun _ ↦ by split_ifs <;> positivity, ?_⟩
  have hgeom : (∑' i : ℕ, (1 - ρ) * ρ ^ (i + k)) = ρ ^ k := by
    simp_rw [pow_add, ← mul_assoc]; rw [tsum_mul_right, tsum_mul_left,
      tsum_geometric_of_lt_one hρ0.le hρ1]
    have h1ρ : 1 - ρ ≠ 0 := sub_ne_zero.mpr hρ1.ne'; field_simp [h1ρ]
  exact hgeom ▸ hs.tsum_le_tsum (fun _ ↦ by split_ifs <;> [exact le_rfl; positivity])
    (((summable_geometric_of_lt_one hρ0.le hρ1).comp_injective (add_left_injective k)).mul_left _)

private lemma cantorSet_props {ρ : ℝ} (hρ0 : 0 < ρ) (hρ2 : ρ < 1 / 2) :
    MeasurableSet (Set.range (cantorEval ρ)) ∧ Set.range (cantorEval ρ) ⊆ Set.Icc 0 1 ∧
      volume (Set.range (cantorEval ρ)) = 0 ∧
      ENNReal.ofReal (Real.log 2 / (-Real.log ρ)) ≤ dimH (Set.range (cantorEval ρ)) := by
  have hρ1 : ρ < 1 := by linarith
  let C := Set.range (cantorEval ρ)
  have hcont : Continuous (cantorEval ρ) :=
    continuous_tsum (fun j ↦ ((continuous_of_discreteTopology : Continuous fun b : Bool ↦
      if b then (1 - ρ) * ρ ^ j else 0).comp (continuous_apply j)))
      ((summable_geometric_of_lt_one hρ0.le hρ1).mul_left (1 - ρ)) fun _ _ ↦ by
        rw [Real.norm_of_nonneg (by split_ifs <;> positivity)]
        split_ifs <;> [exact le_rfl; positivity]
  have hcomp : IsCompact C := by simpa [C] using isCompact_univ.image hcont
  have hsub : C ⊆ Set.Icc 0 1 := by
    rintro _ ⟨ω, rfl⟩; simpa [cantorEval] using cantor_tail_le hρ0 hρ1 ω 0
  have hvol : volume C = 0 := by
    refine nonpos_iff_eq_zero.mp (le_of_tendsto_of_tendsto' tendsto_const_nhds
      (show Tendsto (fun N : ℕ ↦ ENNReal.ofReal ((2 * ρ) ^ N)) atTop (𝓝 0) from
        ENNReal.ofReal_zero ▸ (ENNReal.continuous_ofReal.tendsto 0).comp
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by linarith))) fun N ↦ ?_)
    let S (w : Fin N → Bool) : ℝ := ∑ i : Fin N, if w i then (1 - ρ) * ρ ^ (i : ℕ) else 0
    have hcov : C ⊆ ⋃ w : Fin N → Bool, Set.Icc (S w) (S w + ρ ^ N) := by
      rintro _ ⟨ω, rfl⟩; refine mem_iUnion.mpr ⟨fun i : Fin N ↦ ω i, ?_⟩
      have hsplit := sum_add_tsum_nat_add_real (summable_cantorEval hρ0 hρ1 ω) N
      have ht := cantor_tail_le hρ0 hρ1 ω N
      rw [show (∑ i ∈ Finset.range N, if ω i then (1 - ρ) * ρ ^ i else 0) =
        S (fun i ↦ ω i) from (Fin.sum_univ_eq_sum_range _ N).symm] at hsplit
      rw [cantorEval, hsplit]; exact ⟨by linarith, by linarith⟩
    calc volume C ≤ ∑ w : Fin N → Bool, volume (Set.Icc (S w) (S w + ρ ^ N)) :=
          (measure_mono hcov).trans (measure_iUnion_fintype_le _ _)
      _ = ENNReal.ofReal ((2 * ρ) ^ N) := by
          simp_rw [Real.volume_Icc, add_sub_cancel_left, Finset.sum_const, Finset.card_univ,
            Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast, Nat.cast_pow, Nat.cast_ofNat,
            ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ N)]
          rw [mul_pow]
  let mρ := PiNat.weightedSymMetricSpace (fun _ : Bool ↦ ρ) (fun _ ↦ hρ0) (fun _ ↦ hρ1)
  let K : ℝ≥0 := ⟨(1 - 2 * ρ)⁻¹, inv_nonneg.mpr (by linarith)⟩
  have hanti : @AntilipschitzWith (ℕ → Bool) ℝ mρ.toPseudoEMetricSpace _ K (cantorEval ρ) := by
    refine @AntilipschitzWith.of_le_mul_dist (ℕ → Bool) ℝ mρ.toPseudoMetricSpace _ K
      (cantorEval ρ) fun ω ω' ↦ ?_
    rcases eq_or_ne ω ω' with rfl | hne; · simp
    set k := PiNat.firstDiff ω ω'
    have hdist : @dist (ℕ → Bool) mρ.toDist ω ω' = ρ ^ k := by
      rw [PiNat.weightedSymMetricSpace_dist_eq, PiNat.weightedSymDist_of_ne _ hne,
        Finset.prod_const, Finset.card_range]
    have hagree : ∀ j < k, ω j = ω' j := fun _ hj ↦ PiNat.apply_eq_of_lt_firstDiff hj
    have hne_k : ω k ≠ ω' k := PiNat.apply_firstDiff_ne hne
    have h1 := sum_add_tsum_nat_add_real (summable_cantorEval hρ0 hρ1 ω) (k + 1)
    have h2 := sum_add_tsum_nat_add_real (summable_cantorEval hρ0 hρ1 ω') (k + 1)
    have hpref : (∑ i ∈ Finset.range k, if ω i then (1 - ρ) * ρ ^ i else 0) =
        ∑ i ∈ Finset.range k, if ω' i then (1 - ρ) * ρ ^ i else 0 :=
      Finset.sum_congr rfl fun j hj ↦ by rw [hagree j (Finset.mem_range.mp hj)]
    rw [Finset.sum_range_succ, hpref] at h1; rw [Finset.sum_range_succ] at h2
    have hmain : |((if ω k then (1 - ρ) * ρ ^ k else 0) -
        (if ω' k then (1 - ρ) * ρ ^ k else 0))| = (1 - ρ) * ρ ^ k := by
      cases hω : ω k <;> cases hω' : ω' k <;>
        simp_all [abs_of_nonneg (by positivity : 0 ≤ (1 - ρ) * ρ ^ k)]
    have ht1 := cantor_tail_le hρ0 hρ1 ω (k + 1)
    have ht2 := cantor_tail_le hρ0 hρ1 ω' (k + 1)
    rw [pow_succ'] at ht1 ht2
    have htail : |(∑' i, if ω (i + (k + 1)) then (1 - ρ) * ρ ^ (i + (k + 1)) else 0) -
        (∑' i, if ω' (i + (k + 1)) then (1 - ρ) * ρ ^ (i + (k + 1)) else 0)| ≤ ρ * ρ ^ k := by
      rw [abs_le]; constructor <;> linarith
    have hdiff : cantorEval ρ ω - cantorEval ρ ω' =
        ((if ω k then (1 - ρ) * ρ ^ k else 0) - (if ω' k then (1 - ρ) * ρ ^ k else 0)) +
        ((∑' i, if ω (i + (k + 1)) then (1 - ρ) * ρ ^ (i + (k + 1)) else 0) -
          (∑' i, if ω' (i + (k + 1)) then (1 - ρ) * ρ ^ (i + (k + 1)) else 0)) := by
      dsimp only [cantorEval]; linarith
    have hlow : (1 - 2 * ρ) * ρ ^ k ≤ |cantorEval ρ ω - cantorEval ρ ω'| := by
      have htri := abs_sub_abs_le_abs_sub
        ((if ω k then (1 - ρ) * ρ ^ k else 0) - (if ω' k then (1 - ρ) * ρ ^ k else 0))
        (-((∑' i, if ω (i + (k + 1)) then (1 - ρ) * ρ ^ (i + (k + 1)) else 0) -
          (∑' i, if ω' (i + (k + 1)) then (1 - ρ) * ρ ^ (i + (k + 1)) else 0)))
      rw [abs_neg, sub_neg_eq_add, ← hdiff, hmain] at htri; linarith
    rw [hdist, Real.dist_eq, show (K : ℝ) = (1 - 2 * ρ)⁻¹ from rfl, inv_mul_eq_div,
      le_div_iff₀ (by linarith)]
    linarith
  have hpi_dim : @dimH (ℕ → Bool) PiNat.metricSpace.toEMetricSpace Set.univ = 1 := by
    have h1 := MeasureTheory.dimH_univ_weightedSym_bool
    rw [PiNat.dimH_weightedSymMetricSpace_const (A := Bool) (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num) Set.univ, show Real.log 2 / (-Real.log (1 / 2)) = 1 by
      rw [one_div, Real.log_inv, neg_neg, div_self (Real.log_pos one_lt_two).ne']] at h1
    simpa using h1
  have hdim_img := @AntilipschitzWith.le_dimH_image (ℕ → Bool) ℝ mρ.toEMetricSpace _ K
    (cantorEval ρ) hanti Set.univ
  rw [PiNat.dimH_weightedSymMetricSpace_const (A := Bool) hρ0 hρ1 Set.univ, hpi_dim, mul_one,
    image_univ] at hdim_img
  exact ⟨hcomp.isClosed.measurableSet, hsub, hvol, hdim_img⟩

/-- Full-dimension Lebesgue-null vertical sharpness witness for Part 3. -/
theorem projhom2_sharp_product_null (n m : ℕ) (hm : m ≤ n) :
    ∃ B : Set ℝ, MeasurableSet B ∧ B ⊆ Set.Icc 0 1 ∧ volume B = 0 ∧ dimH B = 1 ∧
      let A : Set (EuclideanSpace ℝ (Fin (n + 1))) := {p | timePart p ∈ B}
      MeasurableSet A ∧ parabolicDim A = n + 2 ∧
        Nonempty (projectionGrassmannian (EuclideanSpace ℝ (Fin n)) m) ∧
        ∀ P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) m,
          parabolicDim ((verticalLiftProj P).1 '' A) = m + 2 ∧
            parabolicDim ((verticalLiftProj P).1 '' A) = parabolicDim A + m - n ∧
            volume (timePart '' ((verticalLiftProj P).1 '' A)) = 0 ∧
            μH[(m + 1 : ℝ)] ((verticalLiftProj P).1 '' A) = 0 ∧
            (volume : Measure (LinearMap.range (verticalLiftProj P).1.toLinearMap))
              ((verticalLiftProj P).1.toLinearMap.rangeRestrict '' A) = 0 := by
  let ρ : ℕ → ℝ := fun j ↦ 1 / 2 - 1 / ((j : ℝ) + 4)
  have hρ_bd : ∀ j, 0 < ρ j ∧ ρ j < 1 / 2 := fun j ↦ by
    have h4 : (4 : ℝ) ≤ (j : ℝ) + 4 := by linarith [Nat.cast_nonneg (α := ℝ) j]
    have hinv : 1 / ((j : ℝ) + 4) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) h4
    have hpos : 0 < 1 / ((j : ℝ) + 4) := by positivity
    exact ⟨by dsimp [ρ]; linarith, by dsimp [ρ]; linarith⟩
  let B := ⋃ j : ℕ, Set.range (cantorEval (ρ j))
  have hB_meas : MeasurableSet B := MeasurableSet.iUnion fun j ↦
    (cantorSet_props (hρ_bd j).1 (hρ_bd j).2).1
  have hB_sub : B ⊆ Set.Icc 0 1 := iUnion_subset fun j ↦
    (cantorSet_props (hρ_bd j).1 (hρ_bd j).2).2.1
  have hB_vol : volume B = 0 := measure_iUnion_null fun j ↦
    (cantorSet_props (hρ_bd j).1 (hρ_bd j).2).2.2.1
  have hB_dim : dimH B = 1 := by
    refine le_antisymm ((dimH_mono (subset_univ B)).trans_eq Real.dimH_univ) ?_
    have htend_ρ : Tendsto ρ atTop (𝓝 (1 / 2 : ℝ)) := by
      have h0 : Tendsto (fun j : ℕ ↦ 1 / ((j : ℝ) + 4)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (by simpa [Function.comp_def] using
          tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 4))
      simpa [ρ] using (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub h0
    have hlog_ne : Real.log (1 / 2 : ℝ) ≠ 0 := (Real.log_neg (by norm_num) (by norm_num)).ne
    have htend_dim : Tendsto (fun j : ℕ ↦ ENNReal.ofReal (Real.log 2 / (-Real.log (ρ j))))
        atTop (𝓝 1) := by
      rw [← ENNReal.ofReal_one]; refine ENNReal.continuous_ofReal.tendsto 1 |>.comp ?_
      have ht := (tendsto_const_nhds (x := Real.log 2)).div
        ((Real.continuousAt_log (by norm_num : (1 / 2 : ℝ) ≠ 0)).tendsto.comp htend_ρ).neg
        (neg_ne_zero.mpr hlog_ne)
      simpa [Pi.div_def, one_div, Real.log_inv, div_self (Real.log_pos one_lt_two).ne'] using ht
    exact le_of_tendsto htend_dim (Eventually.of_forall fun j ↦
      (cantorSet_props (hρ_bd j).1 (hρ_bd j).2).2.2.2.trans
        (dimH_mono (subset_iUnion (fun i ↦ Set.range (cantorEval (ρ i))) j)))
  have hB_ne : B.Nonempty := ⟨cantorEval (ρ 0) (fun _ ↦ false),
    mem_iUnion.mpr ⟨0, fun _ ↦ false, rfl⟩⟩
  refine ⟨B, hB_meas, hB_sub, hB_vol, hB_dim, ?_⟩
  let A : Set (Euc (n + 1)) := {p | timePart p ∈ B}
  obtain ⟨hdimA, hP_ne, hP_dim⟩ := projhom2_sharp_product hm hB_meas hB_ne
  rw [hB_dim, mul_one] at hdimA
  refine ⟨hB_meas.preimage timePart.continuous.measurable, hdimA, hP_ne, fun P ↦ ?_⟩
  obtain ⟨hP1, hP2⟩ := hP_dim P; rw [hB_dim, mul_one] at hP1
  have htime_img : timePart '' ((verticalLiftProj P).1 '' A) = B := by
    ext t; constructor
    · rintro ⟨_, ⟨p, hpB, rfl⟩, rfl⟩
      have hp' : timePart p ∈ B := hpB
      simpa using hp'
    · intro htB
      exact ⟨mkSpaceTime 0 t, ⟨mkSpaceTime 0 t, by simpa [A] using htB, by simp⟩, by simp⟩
  have hμH : μH[(m + 1 : ℝ)] ((verticalLiftProj P).1 '' A) = 0 := by
    have hvol0 :
        (volume : Measure (Euc (m + 1))) {q : Euc (m + 1) | timePart q ∈ B} = 0 := by
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) (Fin.last m)
      have hmp1 := PiLp.volume_preserving_ofLp (Fin (m + 1))
      have hmp2 := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ)
        (Fin.last m)
      have hpre :
          {q : Euc (m + 1) | timePart q ∈ B} = WithLp.ofLp ⁻¹' (e ⁻¹' (B ×ˢ Set.univ)) := by
        ext q; simp [e, timePart_apply]
      rw [hpre, hmp1.measure_preimage
          (((hB_meas.prod MeasurableSet.univ).preimage hmp2.measurable).nullMeasurableSet),
        hmp2.measure_preimage (hB_meas.prod MeasurableSet.univ).nullMeasurableSet,
        Measure.volume_eq_prod, Measure.prod_prod, hB_vol, zero_mul]
    rw [verticalRangeIso_image_timeSet,
      (verticalRangeIso P).isometry.hausdorffMeasure_image
        (Or.inl (by positivity : (0 : ℝ) ≤ m + 1))]
    have hμHE : (μHE[m + 1] : Measure (Euc (m + 1))) {q | timePart q ∈ B} = 0 := by
      rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume]; exact hvol0
    rw [Measure.euclideanHausdorffMeasure_def, smul_apply, ENNReal.smul_def, smul_eq_mul,
      mul_eq_zero] at hμHE
    rcases hμHE with hc0 | h0
    · exact absurd hc0
        (by exact_mod_cast Measure.addHaarScalarFactor_volume_hausdorffMeasure_ne_zero _)
    · simpa [Nat.cast_add, Nat.cast_one] using h0
  have hvol_range : (volume : Measure (LinearMap.range (verticalLiftProj P).1.toLinearMap))
      ((verticalLiftProj P).1.toLinearMap.rangeRestrict '' A) = 0 := by
    by_contra hne
    have hpos := (volume_range_proj_pos_iff_hausdorffMeasure_pos (verticalLiftProj P) A).mp
      (pos_iff_ne_zero.mpr hne)
    rw [Nat.cast_add, Nat.cast_one, hμH] at hpos; exact hpos.false
  have htime_vol : volume (timePart '' ((verticalLiftProj P).1 '' A)) = 0 := by
    rw [htime_img, hB_vol]
  exact ⟨hP1, hP2, htime_vol, hμH, hvol_range⟩

end Papers.arxiv_2606_27191
