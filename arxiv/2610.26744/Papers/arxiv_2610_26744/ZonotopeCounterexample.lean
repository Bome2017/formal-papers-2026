module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Meyer, "Finite convexification by
   Minkowski summation", arXiv:2610.26744, https://arxiv.org/abs/2610.26744. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_26744.Defs

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Planar Zonotope Counterexample to Uniform Boundedness

Formalization of Proposition 2.5 from Mark Meyer's paper
"Finite convexification by Minkowski summation" (`arXiv:2610.26744`), showing that in $\mathbb{R}^2$
the uniform boundedness condition $\sup_{u \in \mathbb{S}^1} \rho^{(K_u^*)}(A_u) < \infty$ is
strictly stronger than pointwise finiteness $\rho^{(K_u^*)}(A_u) < \infty$ for all
$u \in \mathbb{S}^1$.

## Main declarations

- `Papers.arxiv_2610_26744.proposition_planar_uniform_boundedness_essential`: Proposition 2.5.

## Source correspondence

Compiled source:
`generalized_schneider_index/2_MEYER_generalized_index.tex`
(`arXiv:2610.26744`), Section 2.1 (`\subsection{The planar case $n=2$}`, Proposition 2.5).

## Formalization Notes

None.
-/

public section

open Set Filter Topology MeasureTheory
open scoped Pointwise RealInnerProductSpace ENNReal

namespace Papers.arxiv_2610_26744

/-! ### 1. General symmetry, frontier, and segment helpers -/

section Helpers

private lemma centroid_neg_image {k : ℕ} (S : Set (EuclideanSpace ℝ (Fin k))) :
    Convex.centroid (Neg.neg '' S) = -Convex.centroid S := by
  let f := LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin k))
  have hf_app : ∀ x : EuclideanSpace ℝ (Fin k), f x = -x := fun _ ↦ rfl
  have hpre : f ⁻¹' S = Neg.neg '' S := by
    ext x; simp only [hf_app, mem_preimage, mem_image]
    exact ⟨fun h ↦ ⟨-x, h, neg_neg x⟩, fun ⟨y, hy, hyx⟩ ↦ by simpa [← hyx] using hy⟩
  have hmp : MeasurePreserving f volume volume := f.measurePreserving
  have hemb : MeasurableEmbedding f := f.toHomeomorph.measurableEmbedding
  have hvol : volume.real (Neg.neg '' S) = volume.real S := by
    rw [← hpre]; simp only [Measure.real, hmp.measure_preimage_emb hemb S]
  have hint : ∫ x in Neg.neg '' S, x = -∫ x in S, x := by
    have h1 := hmp.setIntegral_preimage_emb hemb (fun x : EuclideanSpace ℝ (Fin k) ↦ x) S
    rw [hpre] at h1
    have h2 : ∫ x in Neg.neg '' S, f x = -∫ x in Neg.neg '' S, x := by
      simp_rw [hf_app]; exact integral_neg _
    exact neg_eq_iff_eq_neg.mp (h2.symm.trans h1)
  rw [Convex.centroid_def, Convex.centroid_def, hvol, hint, smul_neg]

private lemma relativeCentroid_eq_zero_of_neg_mem {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {G : Set E}
    (h0 : (0 : E) ∈ G) (hneg : ∀ x ∈ G, -x ∈ G) :
    relativeCentroid G = 0 := by
  set F := vectorSpan ℝ G
  let b := stdOrthonormalBasis ℝ F
  let coordG : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ F))) :=
    b.repr '' (F.orthogonalProjectionOnto '' G)
  have hcoord_neg : Neg.neg '' coordG = coordG := by
    ext z; simp only [coordG, mem_image]
    constructor
    · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
      exact ⟨F.orthogonalProjectionOnto (-x), ⟨-x, hneg x hx, rfl⟩, by simp [map_neg]⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨b.repr (F.orthogonalProjectionOnto (-x)),
        ⟨F.orthogonalProjectionOnto (-x), ⟨-x, hneg x hx, rfl⟩, rfl⟩, by simp [map_neg]⟩
  have hcent_neg : Convex.centroid coordG = -Convex.centroid coordG :=
    (congrArg Convex.centroid hcoord_neg.symm).trans (centroid_neg_image coordG)
  have hcent_zero : Convex.centroid coordG = 0 := by
    have h2 : (2 : ℝ) • Convex.centroid coordG = 0 := by
      rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr hcent_neg
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  rw [relativeCentroid_eq_add_centroid h0]; simp only [coordG] at hcent_zero
  rw [hcent_zero, map_zero, map_zero, sub_self, map_zero, add_zero]

private lemma centeredSet_eq_self_of_neg_mem {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {G : Set E}
    (h0 : (0 : E) ∈ G) (hneg : ∀ x ∈ G, -x ∈ G) :
    centeredSet G = G := by
  rw [centeredSet_def, relativeCentroid_eq_zero_of_neg_mem h0 hneg, neg_zero, zero_vadd]

private lemma exposedSet_neg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Set E} (hneg : ∀ x ∈ S, -x ∈ S) (u : E) :
    exposedSet S (-u) = Neg.neg '' exposedSet S u := by
  have hsupp : supportFun S (-u) = supportFun S u := by
    simp only [supportFun_def]
    congr 1; ext r; simp only [mem_image]
    exact ⟨fun ⟨x, hx, h⟩ ↦ ⟨-x, hneg x hx, by simpa [inner_neg_left, inner_neg_right] using h⟩,
      fun ⟨x, hx, h⟩ ↦ ⟨-x, hneg x hx, by simpa [inner_neg_left, inner_neg_right] using h⟩⟩
  ext x
  simp only [exposedSet_def, mem_ofPred_eq, mem_image, hsupp]
  constructor
  · rintro ⟨hxS, hxu⟩
    exact ⟨-x, ⟨hneg x hxS, by simpa [inner_neg_left, inner_neg_right] using hxu⟩, neg_neg x⟩
  · rintro ⟨y, ⟨hyS, hyu⟩, rfl⟩
    exact ⟨hneg y hyS, by simpa [inner_neg_left, inner_neg_right] using hyu⟩

private lemma exposedSet_subset_frontier {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {S : Set E} (hS : IsCompact S) {u : E} (hu : u ≠ 0) :
    exposedSet S u ⊆ frontier S := by
  intro x hx
  rw [exposedSet_def] at hx
  refine ⟨subset_closure hx.1, fun hxint ↦ ?_⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hxint)
  have hunorm : 0 < ‖u‖ := norm_pos_iff.mpr hu
  let y : E := x + (ε / (2 * ‖u‖)) • u
  have hyS : y ∈ S := by
    apply hball
    have hyx : y - x = (ε / (2 * ‖u‖)) • u := add_sub_cancel_left x _
    rw [Metric.mem_ball, dist_eq_norm, hyx, norm_smul, Real.norm_of_nonneg (by positivity)]
    have h1 : ε / (2 * ‖u‖) * ‖u‖ = ε / 2 := by field_simp [hunorm.ne']
    linarith
  have hbnd : BddAbove ((fun z : E ↦ ⟪z, u⟫) '' S) :=
    (hS.image (continuous_id.inner continuous_const)).bddAbove
  have hle : ⟪y, u⟫ ≤ supportFun S u := by
    rw [supportFun_def]; exact le_csSup hbnd ⟨y, hyS, rfl⟩
  have hgt : ⟪x, u⟫ < ⟪y, u⟫ := by
    have hcalc : ⟪y, u⟫ = ⟪x, u⟫ + (ε / 2) * ‖u‖ := by
      simp only [y, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
      field_simp [hunorm.ne']
    have hpos : 0 < (ε / 2) * ‖u‖ := by positivity
    linarith
  linarith [hx.2]

private def symmSeg {E : Type*} [AddCommGroup E] [Module ℝ E] (v : E) (r : ℝ) : Set E :=
  { y | ∃ s ∈ Set.Icc (-r) r, y = s • v }

private def openSymmSeg {E : Type*} [AddCommGroup E] [Module ℝ E] (v : E) (r : ℝ) : Set E :=
  { y | ∃ s ∈ Set.Ioo (-r) r, y = s • v }

private lemma symmSeg_props {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : E) {r : ℝ} (hr : 0 < r) :
    IsCompact (symmSeg v r) ∧ (symmSeg v r).Nonempty ∧ Convex ℝ (symmSeg v r) ∧
      (0 : E) ∈ symmSeg v r ∧ ∀ y ∈ symmSeg v r, -y ∈ symmSeg v r := by
  have heq : symmSeg v r = (fun s : ℝ ↦ s • v) '' Set.Icc (-r) r := by
    ext y; simp only [symmSeg, mem_ofPred_eq, mem_image]
    exact ⟨fun ⟨s, hs, hy⟩ ↦ ⟨s, hs, hy.symm⟩, fun ⟨s, hs, hy⟩ ↦ ⟨s, hs, hy.symm⟩⟩
  have h0 : (0 : E) ∈ symmSeg v r := ⟨0, ⟨by linarith, by linarith⟩, (zero_smul ℝ v).symm⟩
  refine ⟨heq ▸ isCompact_Icc.image (continuous_id.smul continuous_const), ⟨0, h0⟩, ?_, h0, ?_⟩
  · rintro _ ⟨s₁, hs₁, rfl⟩ _ ⟨s₂, hs₂, rfl⟩ a b ha hb hab
    exact ⟨a * s₁ + b * s₂, ⟨by nlinarith [hs₁.1, hs₂.1], by nlinarith [hs₁.2, hs₂.2]⟩,
      by rw [add_smul, mul_smul, mul_smul]⟩
  · rintro _ ⟨s, hs, rfl⟩
    exact ⟨-s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, (neg_smul s v).symm⟩

private lemma intrinsicInterior_symmSeg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : E} (hv : v ≠ 0) {r : ℝ} (hr : 0 < r) :
    intrinsicInterior ℝ (symmSeg v r) = openSymmSeg v r := by
  have hvnorm : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hspan : affineSpan ℝ (symmSeg v r) = AffineSubspace.mk' 0 (Submodule.span ℝ {v}) := by
    apply le_antisymm
    · rw [affineSpan_le]; rintro _ ⟨s, _, rfl⟩
      change s • v ∈ AffineSubspace.mk' 0 (Submodule.span ℝ {v})
      rw [AffineSubspace.mem_mk', vsub_eq_sub, sub_zero]
      exact Submodule.mem_span_singleton.mpr ⟨s, rfl⟩
    · intro x hx
      change x ∈ AffineSubspace.mk' 0 (Submodule.span ℝ {v}) at hx
      rw [AffineSubspace.mem_mk', vsub_eq_sub, sub_zero, Submodule.mem_span_singleton] at hx
      obtain ⟨s, rfl⟩ := hx
      have h0 : (0 : E) ∈ affineSpan ℝ (symmSeg v r) :=
        subset_affineSpan ℝ _ ⟨0, ⟨by linarith, by linarith⟩, (zero_smul ℝ v).symm⟩
      have hrv : r • v ∈ affineSpan ℝ (symmSeg v r) :=
        subset_affineSpan ℝ _ ⟨r, ⟨by linarith, le_rfl⟩, rfl⟩
      have hdir : v ∈ (affineSpan ℝ (symmSeg v r)).direction := by
        have h1 := AffineSubspace.vsub_mem_direction hrv h0
        rw [vsub_eq_sub, sub_zero] at h1
        simpa [hr.ne'] using (affineSpan ℝ (symmSeg v r)).direction.smul_mem r⁻¹ h1
      simpa using AffineSubspace.vadd_mem_of_mem_direction
        ((affineSpan ℝ (symmSeg v r)).direction.smul_mem s hdir) h0
  ext x
  rw [mem_intrinsicInterior]
  constructor
  · rintro ⟨y, hyint, rfl⟩
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hyint)
    obtain ⟨s, hs, hys⟩ := hball (Metric.mem_ball_self hδ)
    have hstep : ∀ σ : ℝ, σ ^ 2 = 1 → s ≠ σ * r := by
      intro σ hσ heq
      let t : ℝ := s + σ * (δ / (2 * ‖v‖))
      have ht_aff : t • v ∈ affineSpan ℝ (symmSeg v r) := by
        rw [hspan, AffineSubspace.mem_mk', vsub_eq_sub, sub_zero]
        exact Submodule.mem_span_singleton.mpr ⟨t, rfl⟩
      obtain ⟨t', ht', htt'⟩ := hball (show (⟨t • v, ht_aff⟩ : affineSpan ℝ (symmSeg v r)) ∈
          Metric.ball y δ by
        have hσ_abs : |σ| = 1 :=
          (sq_eq_one_iff.mp hσ).elim (fun h ↦ by simp [h]) (fun h ↦ by simp [h])
        rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm, hys, ← sub_smul, norm_smul,
          Real.norm_eq_abs, show t - s = σ * (δ / (2 * ‖v‖)) by simp only [t]; ring,
          abs_mul, hσ_abs, one_mul, abs_of_pos (by positivity)]
        have h1 : δ / (2 * ‖v‖) * ‖v‖ = δ / 2 := by field_simp [hvnorm.ne']
        linarith)
      have hteq : t = t' := smul_left_injective ℝ hv htt'
      have hpos : 0 < δ / (2 * ‖v‖) := by positivity
      rcases sq_eq_one_iff.mp hσ with rfl | rfl
      · linarith [ht'.2]
      · linarith [ht'.1]
    refine ⟨s, ⟨lt_of_le_of_ne hs.1 (fun h ↦ hstep (-1) (by norm_num) (by linarith)),
      lt_of_le_of_ne hs.2 (fun h ↦ hstep 1 (by norm_num) (by linarith))⟩, hys⟩
  · rintro ⟨s, hs, rfl⟩
    refine ⟨⟨s • v, subset_affineSpan ℝ _ ⟨s, ⟨hs.1.le, hs.2.le⟩, rfl⟩⟩, ?_, rfl⟩
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
    let m : ℝ := min (r - s) (s - -r)
    have hm : 0 < m := lt_min (by linarith [hs.2]) (by linarith [hs.1])
    refine ⟨m * ‖v‖, mul_pos hm hvnorm, fun z hz ↦ ?_⟩
    have hz_mem : (z : E) ∈ AffineSubspace.mk' 0 (Submodule.span ℝ {v}) := hspan ▸ z.2
    rw [AffineSubspace.mem_mk', vsub_eq_sub, sub_zero, Submodule.mem_span_singleton] at hz_mem
    obtain ⟨t, htz⟩ := hz_mem
    rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm, ← htz, ← sub_smul, norm_smul,
      Real.norm_eq_abs] at hz
    have hts := abs_lt.mp ((mul_lt_mul_iff_left₀ hvnorm).mp hz)
    have hm1 : m ≤ r - s := min_le_left _ _
    have hm2 : m ≤ s - -r := min_le_right _ _
    exact ⟨t, ⟨by linarith, by linarith⟩, htz.symm⟩

private lemma intrinsicInterior_vadd_symmSeg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x₀ : E) {v : E} (hv : v ≠ 0) {r : ℝ} (hr : 0 < r) :
    intrinsicInterior ℝ (x₀ +ᵥ symmSeg v r) = x₀ +ᵥ openSymmSeg v r := by
  let φ := (AffineIsometryEquiv.constVAdd ℝ E x₀).toAffineIsometry
  have himg : φ '' symmSeg v r = x₀ +ᵥ symmSeg v r := by
    ext z; simp only [φ, AffineIsometryEquiv.coe_toAffineIsometry,
      AffineIsometryEquiv.coe_constVAdd, mem_image, mem_vadd_set]
  rw [← himg, AffineIsometry.intrinsicInterior_image, intrinsicInterior_symmSeg hv hr]
  ext z; simp only [φ, AffineIsometryEquiv.coe_toAffineIsometry,
    AffineIsometryEquiv.coe_constVAdd, mem_image, mem_vadd_set]

end Helpers

/-! ### 2. Planar directions, angles, and weights -/

section PlanarDirections

private noncomputable def vec2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x, y]

private lemma inner_vec2 (x₁ y₁ x₂ y₂ : ℝ) :
    ⟪vec2 x₁ y₁, vec2 x₂ y₂⟫ = x₁ * x₂ + y₁ * y₂ := by
  simp only [vec2, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private lemma norm_vec2_eq_one_of_sq_add_sq {x y : ℝ} (h : x ^ 2 + y ^ 2 = 1) :
    ‖vec2 x y‖ = 1 := by
  have hsq : ‖vec2 x y‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_vec2]; linarith [sq x, sq y]
  nlinarith [norm_nonneg (vec2 x y)]

private lemma eq_vec2 (z : EuclideanSpace ℝ (Fin 2)) : z = vec2 (z 0) (z 1) := by
  ext i; fin_cases i <;> rfl

private noncomputable def theta (j : ℕ) : ℝ :=
  (Real.pi / 4) * (1 / 2 : ℝ) ^ j

private lemma theta_pos (j : ℕ) : 0 < theta j := by unfold theta; positivity
private lemma theta_le_pi_div_four (j : ℕ) : theta j ≤ Real.pi / 4 := by
  unfold theta; have h1 : (1 / 2 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  nlinarith [Real.pi_pos]
private lemma theta_strictAnti : StrictAnti theta := by
  intro j k hjk; unfold theta
  have hpow : (1 / 2 : ℝ) ^ k < (1 / 2 : ℝ) ^ j :=
    pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) hjk
  nlinarith [Real.pi_pos]
private lemma theta_sub_succ (j : ℕ) : theta j - theta (j + 1) = theta (j + 1) := by
  unfold theta; rw [pow_succ]; ring
private lemma theta_pred_sub {j : ℕ} (hj : 0 < j) : theta (j - 1) - theta j = theta j := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'; exact theta_sub_succ m

private noncomputable def vecV (j : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  vec2 (Real.cos (theta j)) (Real.sin (theta j))
private noncomputable def vecU (j : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  vec2 (-Real.sin (theta j)) (Real.cos (theta j))
private lemma norm_vecV (j : ℕ) : ‖vecV j‖ = 1 :=
  norm_vec2_eq_one_of_sq_add_sq (by rw [add_comm]; exact Real.sin_sq_add_cos_sq (theta j))
private lemma norm_vecU (j : ℕ) : ‖vecU j‖ = 1 :=
  norm_vec2_eq_one_of_sq_add_sq (by rw [neg_sq]; exact Real.sin_sq_add_cos_sq (theta j))
private lemma vecV_ne_zero (j : ℕ) : vecV j ≠ 0 := by
  intro h; have hn := norm_vecV j; rw [h, norm_zero] at hn; norm_num at hn
private lemma vecU_ne_zero (j : ℕ) : vecU j ≠ 0 := by
  intro h; have hn := norm_vecU j; rw [h, norm_zero] at hn; norm_num at hn
private lemma vecU_mem_sphere (j : ℕ) :
    vecU j ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by simp [norm_vecU]

private lemma inner_vecV_vecU (k j : ℕ) :
    ⟪vecV k, vecU j⟫ = Real.sin (theta k - theta j) := by
  simp only [vecV, vecU, inner_vec2, Real.sin_sub]; ring
private lemma inner_vecV_vecU_self (j : ℕ) : ⟪vecV j, vecU j⟫ = 0 := by
  rw [inner_vecV_vecU, sub_self, Real.sin_zero]
private lemma inner_vecV_vecU_pos_of_lt {k j : ℕ} (hkj : k < j) : 0 < ⟪vecV k, vecU j⟫ := by
  rw [inner_vecV_vecU]
  exact Real.sin_pos_of_pos_of_lt_pi (by linarith [theta_strictAnti hkj])
    (by linarith [theta_le_pi_div_four k, theta_pos j, Real.pi_pos])
private lemma inner_vecV_vecU_neg_of_gt {k j : ℕ} (hjk : j < k) : ⟪vecV k, vecU j⟫ < 0 := by
  rw [inner_vecV_vecU, show Real.sin (theta k - theta j) = -Real.sin (theta j - theta k) by
    rw [← Real.sin_neg, neg_sub], neg_lt_zero]
  exact Real.sin_pos_of_pos_of_lt_pi (by linarith [theta_strictAnti hjk])
    (by linarith [theta_le_pi_div_four j, theta_pos k, Real.pi_pos])
private lemma inner_vecV_vecU_ne_zero {k j : ℕ} (hkj : k ≠ j) : ⟪vecV k, vecU j⟫ ≠ 0 := by
  rcases lt_trichotomy k j with hlt | rfl | hgt
  · exact (inner_vecV_vecU_pos_of_lt hlt).ne'
  · exact (hkj rfl).elim
  · exact (inner_vecV_vecU_neg_of_gt hgt).ne

private lemma abs_inner_vecV_vecU_ge {k j : ℕ} (hkj : k ≠ j) :
    Real.sin (theta (j + 1)) ≤ |⟪vecV k, vecU j⟫| := by
  rw [inner_vecV_vecU]
  rcases lt_trichotomy k j with hlt | rfl | hgt
  · have hj_pos : 0 < j := Nat.zero_lt_of_lt hlt
    have h1 : theta (j - 1) ≤ theta k := theta_strictAnti.antitone (Nat.le_sub_one_of_lt hlt)
    have h2 : theta (j + 1) < theta j := theta_strictAnti (Nat.lt_succ_self j)
    have h3 : theta j ≤ theta k - theta j := by linarith [theta_pred_sub hj_pos]
    rw [abs_of_nonneg ((inner_vecV_vecU k j) ▸ (inner_vecV_vecU_pos_of_lt hlt).le)]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [theta_pos (j + 1), Real.pi_pos])
      (by linarith [theta_le_pi_div_four k, theta_pos j, Real.pi_pos]) (by linarith)
  · exact (hkj rfl).elim
  · have h1 : theta k ≤ theta (j + 1) := theta_strictAnti.antitone (Nat.succ_le_of_lt hgt)
    rw [abs_of_neg ((inner_vecV_vecU k j) ▸ inner_vecV_vecU_neg_of_gt hgt), ← Real.sin_neg, neg_sub]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [theta_pos (j + 1), Real.pi_pos])
      (by linarith [theta_le_pi_div_four j, theta_pos k, Real.pi_pos])
      (by linarith [theta_sub_succ j])

private lemma sin_theta_succ_pos (j : ℕ) : 0 < Real.sin (theta (j + 1)) :=
  Real.sin_pos_of_pos_of_lt_pi (theta_pos (j + 1))
    (by linarith [theta_le_pi_div_four (j + 1), Real.pi_pos])

private lemma eq_inner_smul_vecV_add_inner_smul_vecU (j : ℕ) (w : EuclideanSpace ℝ (Fin 2)) :
    w = ⟪w, vecV j⟫ • vecV j + ⟪w, vecU j⟫ • vecU j := by
  have hsc : Real.sin (theta j) ^ 2 + Real.cos (theta j) ^ 2 = 1 :=
    Real.sin_sq_add_cos_sq (theta j)
  have hw := eq_vec2 w
  have hv : ⟪w, vecV j⟫ = w 0 * Real.cos (theta j) + w 1 * Real.sin (theta j) := by
    conv_lhs => rw [hw]; simp only [vecV, inner_vec2]
  have hu : ⟪w, vecU j⟫ = w 0 * (-Real.sin (theta j)) + w 1 * Real.cos (theta j) := by
    conv_lhs => rw [hw]; simp only [vecU, inner_vec2]
  rw [hv, hu]
  ext i; fin_cases i
  · simp [vecV, vecU, vec2]; linear_combination (-w 0) * hsc
  · simp [vecV, vecU, vec2]; linear_combination (-w 1) * hsc

private lemma eq_pm_vecU_of_inner_vecV_eq_zero {u : EuclideanSpace ℝ (Fin 2)}
    (hu : ‖u‖ = 1) {j : ℕ} (horth : ⟪vecV j, u⟫ = 0) :
    u = vecU j ∨ u = -vecU j := by
  have horth' : ⟪u, vecV j⟫ = 0 := by rw [real_inner_comm]; exact horth
  have hu_eq : u = ⟪u, vecU j⟫ • vecU j := by
    have h1 := eq_inner_smul_vecV_add_inner_smul_vecU j u
    rw [horth', zero_smul, zero_add] at h1; exact h1
  have habs : |⟪u, vecU j⟫| = 1 := by
    have hn : ‖u‖ = |⟪u, vecU j⟫| := by
      conv_lhs => rw [hu_eq, norm_smul, norm_vecU, mul_one, Real.norm_eq_abs]
    linarith
  rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp habs with h1 | hm1
  · left; rw [hu_eq, h1, one_smul]
  · right; rw [hu_eq, hm1, neg_one_smul]

private noncomputable def weightA (j : ℕ) : ℝ := (1 / 2 : ℝ) ^ (j + 2)
private noncomputable def weightB (j : ℕ) : ℝ := (1 / 2 : ℝ) ^ (2 * j + 3)
private lemma weightA_pos (j : ℕ) : 0 < weightA j := by unfold weightA; positivity
private lemma weightA_le_one (j : ℕ) : weightA j ≤ 1 := by
  unfold weightA; exact pow_le_one₀ (by norm_num) (by norm_num)
private lemma weightB_pos (j : ℕ) : 0 < weightB j := by unfold weightB; positivity

private lemma summable_weightA : Summable weightA := by
  have heq : weightA = fun j : ℕ ↦ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ j := by
    ext j; unfold weightA; rw [pow_add]; ring
  rw [heq]; exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (1 / 4)

private lemma summable_weightB : Summable weightB := by
  have heq : weightB = fun j : ℕ ↦ (1 / 8 : ℝ) * (1 / 4 : ℝ) ^ j := by
    ext j; unfold weightB; rw [pow_add, pow_mul]; norm_num; ring
  rw [heq]; exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (1 / 8)

private lemma weightA_div_weightB (j : ℕ) :
    weightA j / weightB j = (2 : ℝ) ^ (j + 1) := by
  unfold weightA weightB
  rw [one_div, inv_pow, inv_pow, div_eq_mul_inv, inv_inv,
    show 2 * j + 3 = (j + 1) + (j + 2) by ring, pow_add (2 : ℝ) (j + 1) (j + 2),
    mul_comm ((2 : ℝ) ^ (j + 1)), ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

end PlanarDirections

/-! ### 3. Infinite planar zonotopes and their exposed faces -/

section InfiniteZonotopes

private abbrev Cube := ℕ → Set.Icc (-1 : ℝ) 1

private noncomputable def zonoMap (w : ℕ → ℝ) (t : Cube) : EuclideanSpace ℝ (Fin 2) :=
  ∑' j : ℕ, ((t j : ℝ) * w j) • vecV j

private noncomputable def zonoSet (w : ℕ → ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  Set.range (zonoMap w)

private lemma summable_zonoTerm {w : ℕ → ℝ} (hw_nn : ∀ j, 0 ≤ w j) (hw_sum : Summable w)
    (t : Cube) :
    Summable (fun j : ℕ ↦ ((t j : ℝ) * w j) • vecV j) := by
  refine Summable.of_norm_bounded hw_sum fun j ↦ ?_
  rw [norm_smul, norm_vecV, mul_one, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nn j)]
  have ht : |(t j : ℝ)| ≤ 1 := abs_le.mpr (t j).2
  nlinarith [hw_nn j]

private lemma continuous_zonoMap {w : ℕ → ℝ} (hw_nn : ∀ j, 0 ≤ w j) (hw_sum : Summable w) :
    Continuous (zonoMap w) := by
  refine continuous_tsum (fun j ↦ ?_) hw_sum (fun j t ↦ ?_)
  · have hcoord : Continuous (fun p : Cube ↦ p j) := continuous_pi_iff.mp continuous_id j
    exact ((continuous_subtype_val.comp hcoord).mul continuous_const).smul continuous_const
  · rw [norm_smul, norm_vecV, mul_one, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nn j)]
    have ht : |(t j : ℝ)| ≤ 1 := abs_le.mpr (t j).2
    nlinarith [hw_nn j]

private lemma isCompact_zonoSet {w : ℕ → ℝ} (hw_nn : ∀ j, 0 ≤ w j) (hw_sum : Summable w) :
    IsCompact (zonoSet w) :=
  isCompact_range (continuous_zonoMap hw_nn hw_sum)

private lemma zero_mem_zonoSet (w : ℕ → ℝ) : (0 : EuclideanSpace ℝ (Fin 2)) ∈ zonoSet w :=
  ⟨fun _ ↦ ⟨0, by norm_num⟩, by simp [zonoMap]⟩

private lemma neg_mem_zonoSet {w : ℕ → ℝ} {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ zonoSet w) :
    -x ∈ zonoSet w := by
  obtain ⟨t, rfl⟩ := hx
  refine ⟨fun j ↦ ⟨-(t j : ℝ), ⟨by linarith [(t j).2.2], by linarith [(t j).2.1]⟩⟩, ?_⟩
  simp only [zonoMap]
  rw [← tsum_neg]
  congr 1; ext j; simp [neg_mul, neg_smul]

private lemma convex_zonoSet {w : ℕ → ℝ} (hw_nn : ∀ j, 0 ≤ w j) (hw_sum : Summable w) :
    Convex ℝ (zonoSet w) := by
  rintro _ ⟨t₁, rfl⟩ _ ⟨t₂, rfl⟩ a b ha hb hab
  refine ⟨fun j ↦ ⟨a * (t₁ j : ℝ) + b * (t₂ j : ℝ),
    convex_Icc (-1 : ℝ) 1 (t₁ j).2 (t₂ j).2 ha hb hab⟩, ?_⟩
  simp only [zonoMap]
  have hs₁ := summable_zonoTerm hw_nn hw_sum t₁
  have hs₂ := summable_zonoTerm hw_nn hw_sum t₂
  rw [← hs₁.tsum_const_smul a, ← hs₂.tsum_const_smul b,
    ← (hs₁.const_smul a).tsum_add (hs₂.const_smul b)]
  congr 1; ext j; simp only [smul_smul, ← add_smul]; ring_nf

private lemma finrank_vectorSpan_zonoSet {w : ℕ → ℝ} (hw_pos : ∀ j, 0 < w j) :
    Module.finrank ℝ (vectorSpan ℝ (zonoSet w)) = 2 := by
  have he_mem : ∀ k : ℕ, w k • vecV k ∈ zonoSet w := fun k ↦
    ⟨fun j ↦ if j = k then ⟨1, by norm_num⟩ else ⟨0, by norm_num⟩, by
      simp only [zonoMap]; rw [tsum_eq_single k]; · simp
      · intro j hjk; simp [hjk]⟩
  have hv_span : ∀ k : ℕ, vecV k ∈ vectorSpan ℝ (zonoSet w) := by
    intro k
    have h1 : w k • vecV k -ᵥ (0 : EuclideanSpace ℝ (Fin 2)) ∈ vectorSpan ℝ (zonoSet w) := by
      rw [vectorSpan_def]
      exact Submodule.subset_span (vsub_mem_vsub (he_mem k) (zero_mem_zonoSet w))
    rw [vsub_eq_sub, sub_zero] at h1
    simpa [(hw_pos k).ne'] using (vectorSpan ℝ (zonoSet w)).smul_mem (w k)⁻¹ h1
  have hli : LinearIndependent ℝ ![vecV 0, vecV 1] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at hc
    have hinner : ⟪c 0 • vecV 0 + c 1 • vecV 1, vecU 1⟫ = 0 := by rw [hc, inner_zero_left]
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
      inner_vecV_vecU_self 1, mul_zero, add_zero] at hinner
    have hc0 : c 0 = 0 :=
      (mul_eq_zero.mp hinner).resolve_right (inner_vecV_vecU_ne_zero (by norm_num))
    rw [hc0, zero_smul, zero_add] at hc
    have hc1 : c 1 = 0 := (smul_eq_zero.mp hc).resolve_right (vecV_ne_zero 1)
    intro i; fin_cases i <;> assumption
  have hle_span :
      Submodule.span ℝ (Set.range ![vecV 0, vecV 1]) ≤ vectorSpan ℝ (zonoSet w) := by
    rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; fin_cases i
    · exact hv_span 0
    · exact hv_span 1
  have hcard : Module.finrank ℝ (Submodule.span ℝ (Set.range ![vecV 0, vecV 1])) = 2 := by
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  have hfin_ge := Submodule.finrank_mono hle_span
  have hfin_le := Submodule.finrank_le (vectorSpan ℝ (zonoSet w))
  have h2 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
  omega

private lemma zonoMap_sub_of_eq_except_two (w : ℕ → ℝ) (hw_nn : ∀ i, 0 ≤ w i) (hw_sum : Summable w)
    (t' t : Cube) {j k₀ : ℕ} (hkj : k₀ ≠ j) (heq : ∀ i, i ≠ j → i ≠ k₀ → t' i = t i) :
    zonoMap w t' - zonoMap w t =
      (((t' j : ℝ) - (t j : ℝ)) * w j) • vecV j +
        (((t' k₀ : ℝ) - (t k₀ : ℝ)) * w k₀) • vecV k₀ := by
  have hs_t' := summable_zonoTerm hw_nn hw_sum t'
  have hs_t := summable_zonoTerm hw_nn hw_sum t
  simp only [zonoMap]
  rw [← hs_t'.tsum_sub hs_t, (hs_t'.sub hs_t).tsum_eq_add_tsum_ite j]
  have htail : (∑' i : ℕ, ite (i = j) 0
      (((t' i : ℝ) * w i) • vecV i - ((t i : ℝ) * w i) • vecV i)) =
      (((t' k₀ : ℝ) - (t k₀ : ℝ)) * w k₀) • vecV k₀ := by
    rw [tsum_eq_single k₀]
    · simp [hkj, sub_mul, sub_smul]
    · intro i hik
      split_ifs with hij
      · rfl
      · simp [heq i hij hik]
  rw [htail]; congr 1; simp [sub_mul, sub_smul]

private lemma inner_zonoMap {w : ℕ → ℝ} (hw_nn : ∀ j, 0 ≤ w j) (hw_sum : Summable w)
    (t : Cube) (u : EuclideanSpace ℝ (Fin 2)) :
    ⟪zonoMap w t, u⟫ = ∑' j : ℕ, (t j : ℝ) * w j * ⟪vecV j, u⟫ := by
  have hmap := (innerSL ℝ u).map_tsum (summable_zonoTerm hw_nn hw_sum t)
  simpa [zonoMap, innerSL_apply_apply, real_inner_comm u, real_inner_smul_left, mul_assoc]
    using hmap

private noncomputable def maxCoeff (u : EuclideanSpace ℝ (Fin 2)) : Cube :=
  fun k ↦ if 0 ≤ ⟪vecV k, u⟫ then ⟨1, by norm_num⟩ else ⟨-1, by norm_num⟩
private lemma maxCoeff_mul_inner (u : EuclideanSpace ℝ (Fin 2)) (k : ℕ) :
    (maxCoeff u k : ℝ) * ⟪vecV k, u⟫ = |⟪vecV k, u⟫| := by
  simp only [maxCoeff]; split_ifs with h
  · simp [abs_of_nonneg h]
  · push Not at h; simp [abs_of_neg h]
private lemma maxCoeff_pm_one (u : EuclideanSpace ℝ (Fin 2)) (k : ℕ) :
    (maxCoeff u k : ℝ) = 1 ∨ (maxCoeff u k : ℝ) = -1 := by
  simp only [maxCoeff]; split_ifs <;> simp

private lemma summable_weight_abs_inner {w : ℕ → ℝ} (hw_nn : ∀ j, 0 ≤ w j) (hw_sum : Summable w)
    (u : EuclideanSpace ℝ (Fin 2)) :
    Summable (fun k : ℕ ↦ w k * |⟪vecV k, u⟫|) := by
  refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (hw_nn k) (abs_nonneg _))
    (fun k ↦ mul_le_mul_of_nonneg_left ?_ (hw_nn k)) (hw_sum.mul_right ‖u‖)
  calc |⟪vecV k, u⟫| ≤ ‖vecV k‖ * ‖u‖ := abs_real_inner_le_norm (vecV k) u
    _ = ‖u‖ := by rw [norm_vecV, one_mul]

private lemma cube_term_le_abs {w : ℕ → ℝ} (hw_nn : ∀ j, 0 ≤ w j) (t : Cube)
    (u : EuclideanSpace ℝ (Fin 2)) (k : ℕ) :
    (t k : ℝ) * w k * ⟪vecV k, u⟫ ≤ w k * |⟪vecV k, u⟫| := by
  have ht_le : |(t k : ℝ)| ≤ 1 := abs_le.mpr (t k).2
  calc (t k : ℝ) * w k * ⟪vecV k, u⟫
    _ ≤ |(t k : ℝ) * w k * ⟪vecV k, u⟫| := le_abs_self _
    _ = |(t k : ℝ)| * w k * |⟪vecV k, u⟫| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (hw_nn k)]
    _ ≤ 1 * w k * |⟪vecV k, u⟫| :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht_le (hw_nn k)) (abs_nonneg _)
    _ = w k * |⟪vecV k, u⟫| := by rw [one_mul]

private lemma supportFun_zonoSet {w : ℕ → ℝ} (hw_nn : ∀ j, 0 ≤ w j) (hw_sum : Summable w)
    (u : EuclideanSpace ℝ (Fin 2)) :
    supportFun (zonoSet w) u = ∑' k : ℕ, w k * |⟪vecV k, u⟫| := by
  have hbnd : BddAbove ((fun x : EuclideanSpace ℝ (Fin 2) ↦ ⟪x, u⟫) '' zonoSet w) :=
    ((isCompact_zonoSet hw_nn hw_sum).image (continuous_id.inner continuous_const)).bddAbove
  have himg_ne : ((fun x : EuclideanSpace ℝ (Fin 2) ↦ ⟪x, u⟫) '' zonoSet w).Nonempty :=
    ⟨⟪0, u⟫, 0, zero_mem_zonoSet w, rfl⟩
  rw [supportFun_def]
  apply le_antisymm
  · refine csSup_le himg_ne ?_
    rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
    dsimp only; rw [inner_zonoMap hw_nn hw_sum]
    have hs1 : Summable (fun k : ℕ ↦ (t k : ℝ) * w k * ⟪vecV k, u⟫) := by
      have hmap := (innerSL ℝ u).summable (summable_zonoTerm hw_nn hw_sum t)
      simpa [innerSL_apply_apply, real_inner_comm u, real_inner_smul_left, mul_assoc] using hmap
    exact hs1.tsum_le_tsum (cube_term_le_abs hw_nn t u) (summable_weight_abs_inner hw_nn hw_sum u)
  · refine le_csSup hbnd ⟨zonoMap w (maxCoeff u), ⟨maxCoeff u, rfl⟩, ?_⟩
    dsimp only; rw [inner_zonoMap hw_nn hw_sum]
    congr 1; ext k
    rw [mul_assoc, mul_comm (w k), ← mul_assoc, maxCoeff_mul_inner, mul_comm]

private lemma zonoMap_mem_exposedSet_iff {w : ℕ → ℝ} (hw_nn : ∀ j, 0 ≤ w j) (hw_sum : Summable w)
    (u : EuclideanSpace ℝ (Fin 2)) (t : Cube) :
    zonoMap w t ∈ exposedSet (zonoSet w) u ↔
      ∀ k : ℕ, (t k : ℝ) * w k * ⟪vecV k, u⟫ = w k * |⟪vecV k, u⟫| := by
  rw [exposedSet_def, mem_ofPred_eq, supportFun_zonoSet hw_nn hw_sum, inner_zonoMap hw_nn hw_sum]
  refine (and_iff_right_of_imp (fun _ ↦ ⟨t, rfl⟩)).trans ?_
  have hs1 : Summable (fun k : ℕ ↦ (t k : ℝ) * w k * ⟪vecV k, u⟫) := by
    have hmap := (innerSL ℝ u).summable (summable_zonoTerm hw_nn hw_sum t)
    simpa [innerSL_apply_apply, real_inner_comm u, real_inner_smul_left, mul_assoc] using hmap
  have hs2 := summable_weight_abs_inner hw_nn hw_sum u
  have hdiff_nn : ∀ k : ℕ, 0 ≤ w k * |⟪vecV k, u⟫| - (t k : ℝ) * w k * ⟪vecV k, u⟫ :=
    fun k ↦ sub_nonneg.mpr (cube_term_le_abs hw_nn t u k)
  have hsum_eq : (∑' k : ℕ, (w k * |⟪vecV k, u⟫| - (t k : ℝ) * w k * ⟪vecV k, u⟫)) = 0 ↔
      ∀ k : ℕ, w k * |⟪vecV k, u⟫| - (t k : ℝ) * w k * ⟪vecV k, u⟫ = 0 := by
    refine ⟨fun h0 k ↦ le_antisymm ?_ (hdiff_nn k), fun hall ↦ by simp [hall]⟩
    have hle := (hs2.sub hs1).le_tsum k (fun i _ ↦ hdiff_nn i)
    linarith
  rw [eq_comm, ← sub_eq_zero, ← hs2.tsum_sub hs1, hsum_eq]
  simp only [sub_eq_zero]
  exact forall_congr' fun _ ↦ eq_comm

private lemma coeff_eq_maxCoeff_of_mem_exposedSet {w : ℕ → ℝ} (hw_pos : ∀ j, 0 < w j)
    (hw_sum : Summable w) {u : EuclideanSpace ℝ (Fin 2)} {t : Cube}
    (ht : zonoMap w t ∈ exposedSet (zonoSet w) u) {k : ℕ} (hk : ⟪vecV k, u⟫ ≠ 0) :
    (t k : ℝ) = (maxCoeff u k : ℝ) := by
  have h := (zonoMap_mem_exposedSet_iff (fun j ↦ (hw_pos j).le) hw_sum u t).mp ht k
  rw [← maxCoeff_mul_inner u k] at h
  have h1 : ((t k : ℝ) - (maxCoeff u k : ℝ)) * (w k * ⟪vecV k, u⟫) = 0 := by linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right (mul_ne_zero (hw_pos k).ne' hk))

private noncomputable def faceCenter (w : ℕ → ℝ) (j : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  ∑' k : ℕ, if k = j then 0 else ((maxCoeff (vecU j) k : ℝ) * w k) • vecV k

private lemma zonoMap_eq_faceCenter_add {w : ℕ → ℝ} (hw_nn : ∀ j, 0 ≤ w j) (hw_sum : Summable w)
    (j : ℕ) {t : Cube} (ht : ∀ k : ℕ, k ≠ j → (t k : ℝ) = (maxCoeff (vecU j) k : ℝ)) :
    zonoMap w t = faceCenter w j + ((t j : ℝ) * w j) • vecV j := by
  rw [zonoMap, (summable_zonoTerm hw_nn hw_sum t).tsum_eq_add_tsum_ite j, add_comm]
  congr 1; simp only [faceCenter]; congr 1; ext k; split_ifs with hkj
  · rfl
  · rw [ht k hkj]

private lemma exposedSet_zonoSet_vecU {w : ℕ → ℝ} (hw_pos : ∀ j, 0 < w j) (hw_sum : Summable w)
    (j : ℕ) :
    exposedSet (zonoSet w) (vecU j) = faceCenter w j +ᵥ symmSeg (vecV j) (w j) := by
  have hw_nn : ∀ k, 0 ≤ w k := fun k ↦ (hw_pos k).le
  ext x; simp only [mem_vadd_set, symmSeg, mem_ofPred_eq]
  constructor
  · intro hx
    have hx' := hx; rw [exposedSet_def] at hx'
    obtain ⟨t, rfl⟩ := hx'.1
    have hcoeff : ∀ k : ℕ, k ≠ j → (t k : ℝ) = (maxCoeff (vecU j) k : ℝ) := fun k hkj ↦
      coeff_eq_maxCoeff_of_mem_exposedSet hw_pos hw_sum hx (inner_vecV_vecU_ne_zero hkj)
    refine ⟨((t j : ℝ) * w j) • vecV j, ⟨(t j : ℝ) * w j,
      ⟨by nlinarith [(t j).2.1, hw_pos j], by nlinarith [(t j).2.2, hw_pos j]⟩, rfl⟩,
      (zonoMap_eq_faceCenter_add hw_nn hw_sum j hcoeff).symm⟩
  · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
    let t : Cube := fun k ↦
      if k = j then ⟨s / w j, ⟨by rw [le_div_iff₀ (hw_pos j)]; linarith [hs.1],
        by rw [div_le_iff₀ (hw_pos j)]; linarith [hs.2]⟩⟩
      else maxCoeff (vecU j) k
    have ht_eq : zonoMap w t = faceCenter w j +ᵥ s • vecV j := by
      have h1 := zonoMap_eq_faceCenter_add hw_nn hw_sum j (t := t) fun k hkj ↦ by
        dsimp only [t]; simp [hkj]
      have htj : (t j : ℝ) = s / w j := by dsimp only [t]; simp
      rw [htj, div_mul_cancel₀ _ (hw_pos j).ne', ← vadd_eq_add] at h1
      exact h1
    rw [← ht_eq, zonoMap_mem_exposedSet_iff hw_nn hw_sum]
    intro k; by_cases hkj : k = j
    · subst hkj; simp [inner_vecV_vecU_self]
    · have htk : (t k : ℝ) = (maxCoeff (vecU j) k : ℝ) := by dsimp only [t]; simp [hkj]
      rw [htk, mul_assoc, mul_comm (w k), ← mul_assoc, maxCoeff_mul_inner, mul_comm]

private lemma exposedSet_zonoSet_neg_vecU {w : ℕ → ℝ} (hw_pos : ∀ j, 0 < w j) (hw_sum : Summable w)
    (j : ℕ) :
    exposedSet (zonoSet w) (-vecU j) = (-faceCenter w j) +ᵥ symmSeg (vecV j) (w j) := by
  rw [exposedSet_neg (fun _ hx ↦ neg_mem_zonoSet hx), exposedSet_zonoSet_vecU hw_pos hw_sum]
  ext z; simp only [mem_image, mem_vadd_set, symmSeg, mem_ofPred_eq, vadd_eq_add]
  constructor
  · rintro ⟨_, ⟨_, ⟨s, hs, rfl⟩, rfl⟩, rfl⟩
    exact ⟨(-s) • vecV j, ⟨-s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, rfl⟩, by
      rw [neg_add, neg_smul]⟩
  · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
    exact ⟨faceCenter w j + (-s) • vecV j,
      ⟨(-s) • vecV j, ⟨-s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, rfl⟩, rfl⟩,
      by rw [neg_add, neg_smul, neg_neg]⟩

private lemma exposedSet_zonoSet_other {w : ℕ → ℝ} (hw_pos : ∀ j, 0 < w j) (hw_sum : Summable w)
    {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) (hne : ∀ j : ℕ, u ≠ vecU j ∧ u ≠ -vecU j) :
    exposedSet (zonoSet w) u = {zonoMap w (maxCoeff u)} := by
  have hw_nn : ∀ k, 0 ≤ w k := fun k ↦ (hw_pos k).le
  have horth : ∀ k : ℕ, ⟪vecV k, u⟫ ≠ 0 := fun k h0 ↦
    (eq_pm_vecU_of_inner_vecV_eq_zero hu h0).elim (hne k).1 (hne k).2
  ext x; simp only [mem_singleton_iff]
  constructor
  · intro hx
    have hx' := hx; rw [exposedSet_def] at hx'
    obtain ⟨t, rfl⟩ := hx'.1
    congr 1; ext k
    exact coeff_eq_maxCoeff_of_mem_exposedSet hw_pos hw_sum hx (horth k)
  · rintro rfl
    rw [zonoMap_mem_exposedSet_iff hw_nn hw_sum]
    intro k; rw [mul_assoc, mul_comm (w k), ← mul_assoc, maxCoeff_mul_inner, mul_comm]

end InfiniteZonotopes

/-! ### 4. Boundary excision set `A` and openness of relative interiors -/

section BoundaryExcision

private noncomputable def setC : Set (EuclideanSpace ℝ (Fin 2)) := zonoSet weightA
private lemma setC_def : setC = zonoSet weightA := rfl
private lemma isClosed_setC : IsClosed setC :=
  (isCompact_zonoSet (fun k ↦ (weightA_pos k).le) summable_weightA).isClosed
private noncomputable def setK : Set (EuclideanSpace ℝ (Fin 2)) := zonoSet weightB
private noncomputable def openFaceC (j : ℕ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  intrinsicInterior ℝ (exposedSet setC (vecU j))
private noncomputable def openFaceCNeg (j : ℕ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  intrinsicInterior ℝ (exposedSet setC (-vecU j))
private noncomputable def setA : Set (EuclideanSpace ℝ (Fin 2)) :=
  frontier setC \ ⋃ j : ℕ, (openFaceC j ∪ openFaceCNeg j)
private lemma setA_def :
    setA = frontier setC \ ⋃ j : ℕ, (openFaceC j ∪ openFaceCNeg j) := rfl

private lemma openFaceC_eq (j : ℕ) :
    openFaceC j = faceCenter weightA j +ᵥ openSymmSeg (vecV j) (weightA j) := by
  unfold openFaceC setC
  rw [exposedSet_zonoSet_vecU weightA_pos summable_weightA j,
    intrinsicInterior_vadd_symmSeg (faceCenter weightA j) (vecV_ne_zero j) (weightA_pos j)]

private lemma openFaceCNeg_eq (j : ℕ) :
    openFaceCNeg j = (-faceCenter weightA j) +ᵥ openSymmSeg (vecV j) (weightA j) := by
  unfold openFaceCNeg setC
  rw [exposedSet_zonoSet_neg_vecU weightA_pos summable_weightA j,
    intrinsicInterior_vadd_symmSeg (-faceCenter weightA j) (vecV_ne_zero j) (weightA_pos j)]

private lemma exists_cube_of_mem_openFaceC (m : ℕ) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ openFaceC m) :
    ∃ tm : Cube, zonoMap weightA tm = x ∧ (tm m : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := by
  rw [openFaceC_eq, mem_vadd_set, openSymmSeg] at hx
  obtain ⟨_, ⟨s, hs, rfl⟩, heq⟩ := hx
  let tm : Cube := fun k ↦
    if k = m then ⟨s / weightA m, ⟨by rw [le_div_iff₀ (weightA_pos m)]; linarith [hs.1],
      by rw [div_le_iff₀ (weightA_pos m)]; linarith [hs.2]⟩⟩
    else maxCoeff (vecU m) k
  refine ⟨tm, ?_, ?_⟩
  · have h1 := zonoMap_eq_faceCenter_add (fun k ↦ (weightA_pos k).le) summable_weightA m
      (t := tm) fun k hkm ↦ by dsimp only [tm]; simp [hkm]
    have htm : (tm m : ℝ) = s / weightA m := by dsimp only [tm]; simp
    rw [htm, div_mul_cancel₀ _ (weightA_pos m).ne', ← vadd_eq_add] at h1
    exact h1.trans heq
  · dsimp only [tm]; simp only [↓reduceIte]
    exact ⟨by rw [lt_div_iff₀ (weightA_pos m)]; linarith [hs.1],
      by rw [div_lt_iff₀ (weightA_pos m)]; linarith [hs.2]⟩

private lemma exists_cube_of_mem_openFaceCNeg (m : ℕ) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ openFaceCNeg m) :
    ∃ tm : Cube, zonoMap weightA tm = -x ∧ (tm m : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := by
  rw [openFaceCNeg_eq, mem_vadd_set, openSymmSeg] at hx
  obtain ⟨_, ⟨s, hs, rfl⟩, heq⟩ := hx
  let tm : Cube := fun k ↦
    if k = m then ⟨(-s) / weightA m, ⟨by rw [le_div_iff₀ (weightA_pos m)]; linarith [hs.2],
      by rw [div_le_iff₀ (weightA_pos m)]; linarith [hs.1]⟩⟩
    else maxCoeff (vecU m) k
  refine ⟨tm, ?_, ?_⟩
  · have h1 := zonoMap_eq_faceCenter_add (fun k ↦ (weightA_pos k).le) summable_weightA m
      (t := tm) fun k hkm ↦ by dsimp only [tm]; simp [hkm]
    have htm : (tm m : ℝ) = (-s) / weightA m := by dsimp only [tm]; simp
    rw [htm, div_mul_cancel₀ _ (weightA_pos m).ne'] at h1
    have heq' : (-faceCenter weightA m) + s • vecV m = x := by simpa [vadd_eq_add] using heq
    calc zonoMap weightA tm = faceCenter weightA m + (-s) • vecV m := h1
      _ = -((-faceCenter weightA m) + s • vecV m) := by rw [neg_add, neg_neg, neg_smul]
      _ = -x := by rw [heq']
  · dsimp only [tm]; simp only [↓reduceIte]
    exact ⟨by rw [lt_div_iff₀ (weightA_pos m)]; linarith [hs.2],
      by rw [div_lt_iff₀ (weightA_pos m)]; linarith [hs.1]⟩

private lemma interior_setC_of_two_strict_coeffs {t : Cube} {j k₀ : ℕ} (hkj : k₀ ≠ j)
    (htj : (t j : ℝ) ∈ Set.Ioo (-1 : ℝ) 1) (htk : (t k₀ : ℝ) ∈ Set.Ioo (-1 : ℝ) 1) :
    zonoMap weightA t ∈ _root_.interior setC := by
  let y := zonoMap weightA t
  have ha1 : weightA j * ⟪vecV j, vecU k₀⟫ ≠ 0 :=
    mul_ne_zero (weightA_pos j).ne' (inner_vecV_vecU_ne_zero hkj.symm)
  have ha2 : weightA k₀ * ⟪vecV k₀, vecU j⟫ ≠ 0 :=
    mul_ne_zero (weightA_pos k₀).ne' (inner_vecV_vecU_ne_zero hkj)
  let ε : ℝ := min (min (1 - (t j : ℝ)) ((t j : ℝ) + 1)) (min (1 - (t k₀ : ℝ)) ((t k₀ : ℝ) + 1))
  have hε : 0 < ε := lt_min (lt_min (by linarith [htj.2]) (by linarith [htj.1]))
    (lt_min (by linarith [htk.2]) (by linarith [htk.1]))
  let m : ℝ := min |weightA j * ⟪vecV j, vecU k₀⟫| |weightA k₀ * ⟪vecV k₀, vecU j⟫|
  have hm : 0 < m := lt_min (abs_pos.mpr ha1) (abs_pos.mpr ha2)
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  refine ⟨ε * m, mul_pos hε hm, fun z hz ↦ ?_⟩
  let α : ℝ := ⟪z - y, vecU k₀⟫ / (weightA j * ⟪vecV j, vecU k₀⟫)
  let β : ℝ := ⟪z - y, vecU j⟫ / (weightA k₀ * ⟪vecV k₀, vecU j⟫)
  have hdist : ‖z - y‖ < ε * m := by simpa [Metric.mem_ball, dist_eq_norm] using hz
  have hα_abs : |α| < ε := by
    rw [abs_div, div_lt_iff₀ (abs_pos.mpr ha1)]
    have hnum : |⟪z - y, vecU k₀⟫| ≤ ‖z - y‖ := by
      simpa [norm_vecU] using abs_real_inner_le_norm (z - y) (vecU k₀)
    have hm1 : m ≤ |weightA j * ⟪vecV j, vecU k₀⟫| := min_le_left _ _
    nlinarith
  have hβ_abs : |β| < ε := by
    rw [abs_div, div_lt_iff₀ (abs_pos.mpr ha2)]
    have hnum : |⟪z - y, vecU j⟫| ≤ ‖z - y‖ := by
      simpa [norm_vecU] using abs_real_inner_le_norm (z - y) (vecU j)
    have hm2 : m ≤ |weightA k₀ * ⟪vecV k₀, vecU j⟫| := min_le_right _ _
    nlinarith
  have hα_bounds := abs_lt.mp hα_abs
  have hβ_bounds := abs_lt.mp hβ_abs
  have hε1 : ε ≤ 1 - (t j : ℝ) := (min_le_left _ _).trans (min_le_left _ _)
  have hε2 : ε ≤ (t j : ℝ) + 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hε3 : ε ≤ 1 - (t k₀ : ℝ) := (min_le_right _ _).trans (min_le_left _ _)
  have hε4 : ε ≤ (t k₀ : ℝ) + 1 := (min_le_right _ _).trans (min_le_right _ _)
  let t' : Cube := fun i ↦
    if i = j then ⟨(t j : ℝ) + α, ⟨by linarith, by linarith⟩⟩
    else if i = k₀ then ⟨(t k₀ : ℝ) + β, ⟨by linarith, by linarith⟩⟩
    else t i
  have hspan_eq : z - y = (α * weightA j) • vecV j + (β * weightA k₀) • vecV k₀ := by
    let d : EuclideanSpace ℝ (Fin 2) :=
      (z - y) - ((α * weightA j) • vecV j + (β * weightA k₀) • vecV k₀)
    have hdk : ⟪d, vecU k₀⟫ = 0 := by
      simp only [d, α, inner_sub_left, inner_add_left, real_inner_smul_left,
        inner_vecV_vecU_self k₀, mul_zero, add_zero]
      rw [mul_assoc, div_mul_cancel₀ _ ha1, sub_self]
    have hdj : ⟪d, vecU j⟫ = 0 := by
      simp only [d, β, inner_sub_left, inner_add_left, real_inner_smul_left,
        inner_vecV_vecU_self j, mul_zero, zero_add]
      rw [mul_assoc, div_mul_cancel₀ _ ha2, sub_self]
    have hd_coord := eq_vec2 d
    rw [hd_coord] at hdk hdj; simp only [vecU, inner_vec2] at hdk hdj
    have hsin_ne : Real.sin (theta j - theta k₀) ≠ 0 :=
      inner_vecV_vecU j k₀ ▸ inner_vecV_vecU_ne_zero hkj.symm
    have hcomb0 : (d 0) * Real.sin (theta j - theta k₀) = 0 := by
      rw [Real.sin_sub]
      linear_combination Real.cos (theta j) * hdk - Real.cos (theta k₀) * hdj
    have hcomb1 : (d 1) * Real.sin (theta j - theta k₀) = 0 := by
      rw [Real.sin_sub]
      linear_combination Real.sin (theta j) * hdk - Real.sin (theta k₀) * hdj
    have hd0 : d 0 = 0 := (mul_eq_zero.mp hcomb0).resolve_right hsin_ne
    have hd1 : d 1 = 0 := (mul_eq_zero.mp hcomb1).resolve_right hsin_ne
    have hd_zero : d = 0 := by rw [hd_coord, hd0, hd1]; ext i; fin_cases i <;> rfl
    exact sub_eq_zero.mp hd_zero
  rw [setC_def]; refine ⟨t', ?_⟩
  have hdiff := zonoMap_sub_of_eq_except_two weightA (fun i ↦ (weightA_pos i).le) summable_weightA
    t' t hkj (fun i hij hik ↦ by simp [t', hij, hik])
  have hdiff' : zonoMap weightA t' - y =
      (α * weightA j) • vecV j + (β * weightA k₀) • vecV k₀ := by simpa [t', hkj, y] using hdiff
  calc zonoMap weightA t' = y + (zonoMap weightA t' - y) := (add_sub_cancel y _).symm
    _ = y + (z - y) := by rw [hdiff', hspan_eq]
    _ = z := add_sub_cancel y z

private lemma interior_setC_of_three_inward_dirs {t : Cube} {j k₀ m : ℕ}
    (hjk : k₀ ≠ j) (hjm : m ≠ j) (hkm : k₀ ≠ m)
    (htj : (t j : ℝ) ∈ Set.Ioo (-1 : ℝ) 1)
    {σ : ℝ} (hσ_sq : σ ^ 2 = 1) (hσ_pos : 0 < σ * ⟪vecV k₀, vecU j⟫)
    (εk : ℝ) (hεk : 0 < εk)
    (htk_in : ∀ α : ℝ, 0 ≤ α → α ≤ εk → (t k₀ : ℝ) + σ * α ∈ Set.Icc (-1 : ℝ) 1)
    (hm_neg : ⟪vecV m, vecU j⟫ < 0)
    (εm : ℝ) (hεm : 0 < εm)
    (htm_in : ∀ β : ℝ, 0 ≤ β → β ≤ εm → (t m : ℝ) + β ∈ Set.Icc (-1 : ℝ) 1) :
    zonoMap weightA t ∈ _root_.interior setC := by
  let y := zonoMap weightA t
  let q₁ : ℝ := σ * weightA k₀ * ⟪vecV k₀, vecU j⟫
  let q₂ : ℝ := weightA m * ⟪vecV m, vecU j⟫
  have hq₁ : 0 < q₁ := by
    have : q₁ = weightA k₀ * (σ * ⟪vecV k₀, vecU j⟫) := by simp only [q₁]; ring
    rw [this]; exact mul_pos (weightA_pos k₀) hσ_pos
  have hq₂ : q₂ < 0 := mul_neg_of_pos_of_neg (weightA_pos m) hm_neg
  let εj : ℝ := min (1 - (t j : ℝ)) ((t j : ℝ) + 1)
  have hεj : 0 < εj := lt_min (by linarith [htj.2]) (by linarith [htj.1])
  let B₁ : ℝ := min εk (εj * weightA j / (2 * (weightA k₀ + 1)))
  let B₂ : ℝ := min εm (εj * weightA j / (2 * (weightA m + 1)))
  have hB₁ : 0 < B₁ := lt_min hεk
    (div_pos (mul_pos hεj (weightA_pos j)) (mul_pos two_pos (by linarith [weightA_pos k₀])))
  have hB₂ : 0 < B₂ := lt_min hεm
    (div_pos (mul_pos hεj (weightA_pos j)) (mul_pos two_pos (by linarith [weightA_pos m])))
  let δ : ℝ := min (min (B₁ * q₁) (B₂ * (-q₂))) (εj * weightA j / 2)
  have hδ : 0 < δ := lt_min (lt_min (mul_pos hB₁ hq₁) (mul_pos hB₂ (neg_pos.mpr hq₂)))
    (div_pos (mul_pos hεj (weightA_pos j)) two_pos)
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  refine ⟨δ, hδ, fun z hz ↦ ?_⟩
  have hdist : ‖z - y‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hz
  let s_u : ℝ := ⟪z - y, vecU j⟫
  have hs_u_abs : |s_u| < δ := by
    simpa [s_u, norm_vecU] using (abs_real_inner_le_norm (z - y) (vecU j)).trans_lt (by
      simpa [norm_vecU] using hdist)
  let α : ℝ := if 0 ≤ s_u then s_u / q₁ else 0
  let β : ℝ := if 0 ≤ s_u then 0 else s_u / q₂
  have hα_nn : 0 ≤ α := by
    simp only [α]; split_ifs with h
    · exact div_nonneg h hq₁.le
    · exact le_rfl
  have hβ_nn : 0 ≤ β := by
    simp only [β]; split_ifs with h
    · exact le_rfl
    · push Not at h; rw [← neg_div_neg_eq]
      exact div_nonneg (neg_nonneg.mpr h.le) (neg_nonneg.mpr hq₂.le)
  have hα_le : α ≤ B₁ := by
    simp only [α]; split_ifs with h
    · rw [div_le_iff₀ hq₁]
      have h1 := (abs_lt.mp hs_u_abs).2
      have h2 : δ ≤ B₁ * q₁ := (min_le_left _ _).trans (min_le_left _ _)
      linarith
    · exact hB₁.le
  have hβ_le : β ≤ B₂ := by
    simp only [β]; split_ifs with h
    · exact hB₂.le
    · push Not at h
      have h1 := (abs_lt.mp hs_u_abs).1
      have h2 : δ ≤ B₂ * (-q₂) := (min_le_left _ _).trans (min_le_right _ _)
      rw [show s_u / q₂ = (-s_u) / (-q₂) by field_simp [hq₂.ne], div_le_iff₀ (neg_pos.mpr hq₂)]
      linarith
  let w : EuclideanSpace ℝ (Fin 2) :=
    (z - y) - ((α * σ * weightA k₀) • vecV k₀ + (β * weightA m) • vecV m)
  have hw_orth : ⟪w, vecU j⟫ = 0 := by
    simp only [w, inner_sub_left, inner_add_left, real_inner_smul_left]
    have hterm : α * σ * weightA k₀ * ⟪vecV k₀, vecU j⟫ + β * weightA m * ⟪vecV m, vecU j⟫ =
        α * q₁ + β * q₂ := by simp only [q₁, q₂]; ring
    rw [hterm, ← inner_sub_left]; change s_u - (α * q₁ + β * q₂) = 0
    simp only [α, β]; split_ifs
    · rw [div_mul_cancel₀ _ hq₁.ne', zero_mul, add_zero, sub_self]
    · rw [zero_mul, zero_add, div_mul_cancel₀ _ hq₂.ne, sub_self]
  let γ : ℝ := ⟪w, vecV j⟫ / weightA j
  have hw_eq_gamma : w = (γ * weightA j) • vecV j := by
    rw [div_mul_cancel₀ _ (weightA_pos j).ne']
    have h1 := eq_inner_smul_vecV_add_inner_smul_vecU j w
    rw [hw_orth, zero_smul, add_zero] at h1; exact h1
  have hγ_abs : |γ| ≤ εj := by
    rw [abs_div, abs_of_pos (weightA_pos j), div_le_iff₀ (weightA_pos j)]
    have hσ_abs : |σ| = 1 :=
      (sq_eq_one_iff.mp hσ_sq).elim (fun h ↦ by simp [h]) (fun h ↦ by simp [h])
    have hw_norm : ‖w‖ ≤ ‖z - y‖ + (α * weightA k₀ + β * weightA m) := by
      have htri1 := norm_sub_le (z - y)
        ((α * σ * weightA k₀) • vecV k₀ + (β * weightA m) • vecV m)
      have htri2 := norm_add_le ((α * σ * weightA k₀) • vecV k₀) ((β * weightA m) • vecV m)
      have hn1 : ‖(α * σ * weightA k₀) • vecV k₀‖ = α * weightA k₀ := by
        rw [norm_smul, norm_vecV, mul_one, Real.norm_eq_abs, abs_mul, abs_mul,
          abs_of_nonneg hα_nn, hσ_abs, mul_one, abs_of_nonneg (weightA_pos k₀).le]
      have hn2 : ‖(β * weightA m) • vecV m‖ = β * weightA m := by
        rw [norm_smul, norm_vecV, mul_one, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg hβ_nn, abs_of_nonneg (weightA_pos m).le]
      linarith
    have hnum_nn : 0 ≤ εj * weightA j := mul_nonneg hεj.le (weightA_pos j).le
    have hα_term : α * weightA k₀ ≤ εj * weightA j / 4 := by
      have h1 := mul_le_mul_of_nonneg_right (hα_le.trans (min_le_right _ _)) (weightA_pos k₀).le
      have hpos : 0 < 2 * (weightA k₀ + 1) := by linarith [weightA_pos k₀]
      have hk1 := weightA_le_one k₀
      refine h1.trans ?_; rw [div_mul_eq_mul_div, div_le_div_iff₀ hpos (by norm_num)]; nlinarith
    have hβ_term : β * weightA m ≤ εj * weightA j / 4 := by
      have h1 := mul_le_mul_of_nonneg_right (hβ_le.trans (min_le_right _ _)) (weightA_pos m).le
      have hpos : 0 < 2 * (weightA m + 1) := by linarith [weightA_pos m]
      have hm1 := weightA_le_one m
      refine h1.trans ?_; rw [div_mul_eq_mul_div, div_le_div_iff₀ hpos (by norm_num)]; nlinarith
    have hδ_le : δ ≤ εj * weightA j / 2 := min_le_right _ _
    have hw_inner : |⟪w, vecV j⟫| ≤ ‖w‖ := by
      simpa [norm_vecV] using abs_real_inner_le_norm w (vecV j)
    linarith
  have hγ_bounds := abs_le.mp hγ_abs
  have hεj1 : εj ≤ 1 - (t j : ℝ) := min_le_left _ _
  have hεj2 : εj ≤ (t j : ℝ) + 1 := min_le_right _ _
  let t₁ : Cube := fun i ↦
    if i = j then ⟨(t j : ℝ) + γ, ⟨by linarith, by linarith⟩⟩
    else if i = k₀ then ⟨(t k₀ : ℝ) + σ * α, htk_in α hα_nn (hα_le.trans (min_le_left _ _))⟩
    else t i
  let t' : Cube := fun i ↦
    if i = m then ⟨(t m : ℝ) + β, htm_in β hβ_nn (hβ_le.trans (min_le_left _ _))⟩
    else t₁ i
  rw [setC_def]; refine ⟨t', ?_⟩
  have hw_nn : ∀ i, 0 ≤ weightA i := fun i ↦ (weightA_pos i).le
  have hd1 := zonoMap_sub_of_eq_except_two weightA hw_nn summable_weightA t₁ t hjk
    (fun i hij hik ↦ by simp [t₁, hij, hik])
  have hd2 := zonoMap_sub_of_eq_except_two weightA hw_nn summable_weightA t' t₁ hjm
    (fun i _ him ↦ by simp [t', him])
  have hd1' : zonoMap weightA t₁ - y =
      (γ * weightA j) • vecV j + (α * σ * weightA k₀) • vecV k₀ := by
    simpa [t₁, hjk, mul_comm σ α, y] using hd1
  have hd2' : zonoMap weightA t' - zonoMap weightA t₁ = (β * weightA m) • vecV m := by
    simpa [t', t₁, hjm, hjm.symm, hkm.symm] using hd2
  calc zonoMap weightA t'
    _ = y + ((zonoMap weightA t₁ - y) + (zonoMap weightA t' - zonoMap weightA t₁)) := by abel
    _ = y + (w + ((α * σ * weightA k₀) • vecV k₀ + (β * weightA m) • vecV m)) := by
        rw [hd1', hd2', hw_eq_gamma, add_assoc]
    _ = y + (z - y) := by simp only [w, sub_add_cancel]
    _ = z := add_sub_cancel y z

private lemma summable_ite_zonoTerm (j : ℕ) (c : Cube) :
    Summable (fun k : ℕ ↦
      if k = j then (0 : EuclideanSpace ℝ (Fin 2)) else ((c k : ℝ) * weightA k) • vecV k) := by
  have hw_nn : ∀ k, 0 ≤ weightA k := fun k ↦ (weightA_pos k).le
  refine Summable.of_norm_bounded summable_weightA fun k ↦ ?_
  split_ifs
  · simp [hw_nn k]
  · rw [norm_smul, norm_vecV, mul_one, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nn k)]
    have ht := abs_le.mpr (c k).2; nlinarith [hw_nn k]

private lemma openFaceC_nhds_in_frontier (j : ℕ) {y₀ : EuclideanSpace ℝ (Fin 2)}
    (hy₀ : y₀ ∈ openFaceC j) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ frontier setC, y ∈ Metric.ball y₀ δ → y ∈ openFaceC j := by
  rw [openFaceC_eq, mem_vadd_set, openSymmSeg] at hy₀
  obtain ⟨_, ⟨s₀, hs₀, rfl⟩, rfl⟩ := hy₀
  let cj : ℝ := Real.sin (theta (j + 1))
  have hcj : 0 < cj := sin_theta_succ_pos j
  have hs₀_abs : |s₀| < weightA j := abs_lt.mpr hs₀
  let δ : ℝ := min ((weightA j - |s₀|) / (2 * (1 + 1 / cj))) (cj * weightA (j + 1))
  have hδ : 0 < δ := lt_min (by have := sub_pos.mpr hs₀_abs; positivity)
    (mul_pos hcj (weightA_pos (j + 1)))
  refine ⟨δ, hδ, fun y hy_fr hy_ball ↦ ?_⟩
  have hy_mem : y ∈ setC := isClosed_setC.closure_eq ▸ hy_fr.1
  rw [setC_def] at hy_mem
  obtain ⟨t, rfl⟩ := hy_mem
  have hw_nn : ∀ k, 0 ≤ weightA k := fun k ↦ (weightA_pos k).le
  let tStar : Cube := maxCoeff (vecU j)
  let f : ℕ → ℝ := fun k ↦ if k = j then 0 else |(tStar k : ℝ) - (t k : ℝ)| * weightA k
  have hf_nn : ∀ k, 0 ≤ f k := fun k ↦ by
    simp only [f]; split_ifs
    · exact le_rfl
    · exact mul_nonneg (abs_nonneg _) (hw_nn k)
  have hf_sum : Summable f := by
    refine Summable.of_nonneg_of_le hf_nn (fun k ↦ ?_) (summable_weightA.mul_left 2)
    simp only [f]; split_ifs
    · linarith [hw_nn k]
    · have h1 : |(tStar k : ℝ) - (t k : ℝ)| ≤ 2 :=
        (abs_sub _ _).trans (by linarith [abs_le.mpr (tStar k).2, abs_le.mpr (t k).2])
      nlinarith [hw_nn k]
  have hs_t := summable_zonoTerm hw_nn summable_weightA t
  have hs_star := summable_ite_zonoTerm j tStar
  have hs_t_ite := summable_ite_zonoTerm j t
  have hinner_diff : ⟪(faceCenter weightA j +ᵥ s₀ • vecV j) - zonoMap weightA t, vecU j⟫ =
      ∑' k : ℕ, f k * |⟪vecV k, vecU j⟫| := by
    have hy₀_rep : faceCenter weightA j +ᵥ s₀ • vecV j =
        (∑' k : ℕ, if k = j then 0 else ((tStar k : ℝ) * weightA k) • vecV k) + s₀ • vecV j := rfl
    rw [hy₀_rep, zonoMap, hs_t.tsum_eq_add_tsum_ite j, add_comm (((t j : ℝ) * weightA j) • vecV j)]
    have hvec_diff : ((∑' k : ℕ, if k = j then 0 else ((tStar k : ℝ) * weightA k) • vecV k) +
        s₀ • vecV j) - ((∑' k : ℕ, if k = j then 0 else ((t k : ℝ) * weightA k) • vecV k) +
        ((t j : ℝ) * weightA j) • vecV j) =
        (∑' k : ℕ, ((if k = j then 0 else ((tStar k : ℝ) * weightA k) • vecV k) -
          (if k = j then 0 else ((t k : ℝ) * weightA k) • vecV k))) +
        (s₀ - (t j : ℝ) * weightA j) • vecV j := by
      rw [hs_star.tsum_sub hs_t_ite, sub_smul]; abel
    rw [hvec_diff, inner_add_left, real_inner_smul_left, inner_vecV_vecU_self j, mul_zero,
      add_zero, real_inner_comm]
    have hmap := (innerSL ℝ (vecU j)).map_tsum (hs_star.sub hs_t_ite)
    simp only [innerSL_apply_apply] at hmap
    rw [hmap]; congr 1; ext k; by_cases hkj : k = j
    · simp [f, hkj]
    · simp only [hkj, ↓reduceIte, f, inner_sub_right, real_inner_smul_right]
      have hcomm : ⟪vecU j, vecV k⟫ = ⟪vecV k, vecU j⟫ := real_inner_comm _ _
      rw [hcomm]
      have hmax := maxCoeff_mul_inner (vecU j) k
      have h1 : ((tStar k : ℝ) - (t k : ℝ)) * ⟪vecV k, vecU j⟫ =
          |⟪vecV k, vecU j⟫| - (t k : ℝ) * ⟪vecV k, vecU j⟫ := by simp only [tStar]; linarith
      have ht_le : |(t k : ℝ)| ≤ 1 := abs_le.mpr (t k).2
      have hle : (t k : ℝ) * ⟪vecV k, vecU j⟫ ≤ |⟪vecV k, vecU j⟫| :=
        (le_abs_self _).trans ((abs_mul _ _).le.trans
          (by simpa using mul_le_mul_of_nonneg_right ht_le (abs_nonneg ⟪vecV k, vecU j⟫)))
      have habs : |((tStar k : ℝ) - (t k : ℝ)) * ⟪vecV k, vecU j⟫| =
          ((tStar k : ℝ) - (t k : ℝ)) * ⟪vecV k, vecU j⟫ := abs_of_nonneg (by linarith)
      calc (tStar k : ℝ) * weightA k * ⟪vecV k, vecU j⟫ - (t k : ℝ) * weightA k * ⟪vecV k, vecU j⟫
        _ = weightA k * (((tStar k : ℝ) - (t k : ℝ)) * ⟪vecV k, vecU j⟫) := by ring
        _ = weightA k * |((tStar k : ℝ) - (t k : ℝ)) * ⟪vecV k, vecU j⟫| := by rw [habs]
        _ = |(tStar k : ℝ) - (t k : ℝ)| * weightA k * |⟪vecV k, vecU j⟫| := by rw [abs_mul]; ring
  have hsum_f_bnd : cj * ∑' k : ℕ, f k < δ := by
    rw [← smul_eq_mul, ← hf_sum.tsum_const_smul cj]
    have hle1 : ∑' k : ℕ, cj • f k ≤ ∑' k : ℕ, f k * |⟪vecV k, vecU j⟫| := by
      refine (hf_sum.const_smul cj).tsum_le_tsum (fun k ↦ ?_)
        ((hf_sum.mul_right ‖vecU j‖).of_nonneg_of_le (fun k ↦ mul_nonneg (hf_nn k) (abs_nonneg _))
          (fun k ↦ mul_le_mul_of_nonneg_left
            (by simpa [norm_vecV] using abs_real_inner_le_norm (vecV k) (vecU j)) (hf_nn k)))
      by_cases hkj : k = j
      · simp [f, hkj]
      · simp only [smul_eq_mul, mul_comm cj]
        exact mul_le_mul_of_nonneg_left (abs_inner_vecV_vecU_ge hkj) (hf_nn k)
    have hle2 : ⟪(faceCenter weightA j +ᵥ s₀ • vecV j) - zonoMap weightA t, vecU j⟫ < δ := by
      have h1 := real_inner_le_norm
        ((faceCenter weightA j +ᵥ s₀ • vecV j) - zonoMap weightA t) (vecU j)
      have h2 : ‖(faceCenter weightA j +ᵥ s₀ • vecV j) - zonoMap weightA t‖ < δ := by
        rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hy_ball; exact hy_ball
      rw [norm_vecU, mul_one] at h1; linarith
    linarith
  have htail_norm : ‖∑' k : ℕ, ((if k = j then 0 else ((t k : ℝ) * weightA k) • vecV k) -
      (if k = j then 0 else ((tStar k : ℝ) * weightA k) • vecV k))‖ ≤ ∑' k : ℕ, f k := by
    have hterm_bnd : ∀ k : ℕ,
        ‖(if k = j then (0 : EuclideanSpace ℝ (Fin 2)) else ((t k : ℝ) * weightA k) • vecV k) -
          (if k = j then 0 else ((tStar k : ℝ) * weightA k) • vecV k)‖ ≤ f k := by
      intro k; by_cases hkj : k = j
      · simp [f, hkj]
      · simp only [hkj, ↓reduceIte, f, ← sub_smul, ← sub_mul, norm_smul, norm_vecV, mul_one,
          Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nn k), abs_sub_comm, le_rfl]
    have hs1 := hs_t_ite.sub hs_star
    exact (norm_tsum_le_tsum_norm hs1.norm).trans (hs1.norm.tsum_le_tsum hterm_bnd hf_sum)
  have hdiff_split : ((t j : ℝ) * weightA j - s₀) • vecV j =
      (zonoMap weightA t - (faceCenter weightA j +ᵥ s₀ • vecV j)) -
      (∑' k : ℕ, ((if k = j then 0 else ((t k : ℝ) * weightA k) • vecV k) -
        (if k = j then 0 else ((tStar k : ℝ) * weightA k) • vecV k))) := by
    rw [zonoMap, hs_t.tsum_eq_add_tsum_ite j, add_comm (((t j : ℝ) * weightA j) • vecV j),
      hs_t_ite.tsum_sub hs_star, sub_smul]
    simp only [faceCenter, vadd_eq_add]; abel
  have ht_j_close : |(t j : ℝ) * weightA j - s₀| < (weightA j - |s₀|) / 2 := by
    have hnorm_eq : ‖((t j : ℝ) * weightA j - s₀) • vecV j‖ = |(t j : ℝ) * weightA j - s₀| := by
      rw [norm_smul, norm_vecV, mul_one, Real.norm_eq_abs]
    have hdist_lt : ‖zonoMap weightA t - (faceCenter weightA j +ᵥ s₀ • vecV j)‖ < δ := by
      simpa [Metric.mem_ball, dist_eq_norm] using hy_ball
    have hsum_lt : ∑' k : ℕ, f k < δ / cj := (lt_div_iff₀' hcj).mpr hsum_f_bnd
    have htri : |(t j : ℝ) * weightA j - s₀| < δ * (1 + 1 / cj) := by
      rw [← hnorm_eq, hdiff_split]
      have h1 := norm_sub_le (zonoMap weightA t - (faceCenter weightA j +ᵥ s₀ • vecV j))
        (∑' k : ℕ, ((if k = j then 0 else ((t k : ℝ) * weightA k) • vecV k) -
          (if k = j then 0 else ((tStar k : ℝ) * weightA k) • vecV k)))
      linarith [show δ + δ / cj = δ * (1 + 1 / cj) by ring]
    have hδ_le1 : δ ≤ (weightA j - |s₀|) / (2 * (1 + 1 / cj)) := min_le_left _ _
    have hpos : 0 < 1 + 1 / cj := by positivity
    have hδ_mul : δ * (1 + 1 / cj) ≤ (weightA j - |s₀|) / 2 := by
      refine (mul_le_mul_of_nonneg_right hδ_le1 hpos.le).trans_eq ?_; field_simp [hpos.ne']
    linarith
  have htj_strict : (t j : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := by
    have habs_tj : |(t j : ℝ) * weightA j| < weightA j := by
      have h1 : |(t j : ℝ) * weightA j| ≤ |s₀| + |(t j : ℝ) * weightA j - s₀| := by
        simpa using abs_add_le s₀ ((t j : ℝ) * weightA j - s₀)
      linarith
    rw [abs_mul, abs_of_pos (weightA_pos j)] at habs_tj
    exact abs_lt.mp ((mul_lt_iff_lt_one_left (weightA_pos j)).mp habs_tj)
  have hstar_succ : (tStar (j + 1) : ℝ) = -1 := by
    have hneg_inner : ⟪vecV (j + 1), vecU j⟫ < 0 := inner_vecV_vecU_neg_of_gt (Nat.lt_succ_self j)
    simp only [tStar, maxCoeff, not_le.mpr hneg_inner, ↓reduceIte]
  have hsucc_lt_one : (t (j + 1) : ℝ) < 1 := by
    have hf_succ : f (j + 1) = ((t (j + 1) : ℝ) + 1) * weightA (j + 1) := by
      simp only [f, Nat.succ_ne_self, ↓reduceIte, hstar_succ]
      have habs : |-1 - (t (j + 1) : ℝ)| = (t (j + 1) : ℝ) + 1 := by
        rw [← abs_neg, show -(-1 - (t (j + 1) : ℝ)) = (t (j + 1) : ℝ) + 1 by ring]
        exact abs_of_nonneg (by linarith [(t (j + 1)).2.1])
      rw [habs]
    have hf_le : f (j + 1) ≤ ∑' k : ℕ, f k := hf_sum.le_tsum (j + 1) (fun k _ ↦ hf_nn k)
    have hδ_le2 : δ ≤ cj * weightA (j + 1) := min_le_right _ _
    have hlt_w : ((t (j + 1) : ℝ) + 1) * weightA (j + 1) < weightA (j + 1) := by
      nlinarith [weightA_pos (j + 1)]
    nlinarith [weightA_pos (j + 1)]
  by_cases hall : ∀ k : ℕ, k ≠ j → (t k : ℝ) = (tStar k : ℝ)
  · rw [openFaceC_eq, mem_vadd_set, openSymmSeg]
    refine ⟨((t j : ℝ) * weightA j) • vecV j,
      ⟨(t j : ℝ) * weightA j, ⟨by nlinarith [htj_strict.1, weightA_pos j],
        by nlinarith [htj_strict.2, weightA_pos j]⟩, rfl⟩,
      (zonoMap_eq_faceCenter_add hw_nn summable_weightA j hall).symm⟩
  · push Not at hall
    obtain ⟨k₀, hkj, hne_star⟩ := hall
    by_cases hk_succ : k₀ = j + 1
    · subst hk_succ
      have hgt_m1 : -1 < (t (j + 1) : ℝ) :=
        lt_of_le_of_ne (t (j + 1)).2.1 fun heq ↦ hne_star (heq.symm.trans hstar_succ.symm)
      exact (hy_fr.2 (interior_setC_of_two_strict_coeffs (Nat.succ_ne_self j)
        htj_strict ⟨hgt_m1, hsucc_lt_one⟩)).elim
    · have hinner_k0 : ⟪vecV k₀, vecU j⟫ ≠ 0 := inner_vecV_vecU_ne_zero hkj
      have hintC : zonoMap weightA t ∈ _root_.interior setC := by
        rcases lt_or_gt_of_ne hinner_k0 with hneg | hpos
        · have hstar_m1 : (tStar k₀ : ℝ) = -1 := by
            simp only [tStar, maxCoeff, not_le.mpr hneg, ↓reduceIte]
          have hgt_m1 : -1 < (t k₀ : ℝ) :=
            lt_of_le_of_ne (t k₀).2.1 fun heq ↦ hne_star (heq.symm.trans hstar_m1.symm)
          refine interior_setC_of_three_inward_dirs hkj (Nat.succ_ne_self j) hk_succ htj_strict
            (σ := -1) (by norm_num) (by nlinarith)
            ((t k₀ : ℝ) + 1) (by linarith) (fun α hα0 hα1 ↦ ⟨by linarith, by linarith [(t k₀).2.2]⟩)
            (inner_vecV_vecU_neg_of_gt (Nat.lt_succ_self j))
            (1 - (t (j + 1) : ℝ)) (by linarith)
            (fun β hβ0 hβ1 ↦ ⟨by linarith [(t (j + 1)).2.1], by linarith⟩)
        · have hstar_p1 : (tStar k₀ : ℝ) = 1 := by
            simp only [tStar, maxCoeff, hpos.le, ↓reduceIte]
          have hlt_p1 : (t k₀ : ℝ) < 1 :=
            lt_of_le_of_ne (t k₀).2.2 fun heq ↦ hne_star (heq.trans hstar_p1.symm)
          refine interior_setC_of_three_inward_dirs hkj (Nat.succ_ne_self j) hk_succ htj_strict
            (σ := 1) (by norm_num) (by nlinarith)
            (1 - (t k₀ : ℝ)) (by linarith) (fun α hα0 hα1 ↦ ⟨by linarith [(t k₀).2.1], by linarith⟩)
            (inner_vecV_vecU_neg_of_gt (Nat.lt_succ_self j))
            (1 - (t (j + 1) : ℝ)) (by linarith)
            (fun β hβ0 hβ1 ↦ ⟨by linarith [(t (j + 1)).2.1], by linarith⟩)
      exact (hy_fr.2 hintC).elim

private lemma frontier_setC_neg_image : Neg.neg '' frontier setC = frontier setC := by
  have hC_neg : Neg.neg '' setC = setC := by
    ext x; simp only [setC_def, mem_image]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ neg_mem_zonoSet hy,
      fun hx ↦ ⟨-x, neg_mem_zonoSet hx, neg_neg x⟩⟩
  let φ := Homeomorph.neg (EuclideanSpace ℝ (Fin 2))
  simpa [φ, hC_neg] using φ.image_frontier setC

private lemma openFaceCNeg_eq_neg_image (j : ℕ) :
    openFaceCNeg j = Neg.neg '' openFaceC j := by
  unfold openFaceCNeg openFaceC
  rw [exposedSet_neg (fun _ hy ↦ setC_def ▸ neg_mem_zonoSet (setC_def ▸ hy))]
  let φ :=
    (LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin 2))).toLinearIsometry.toAffineIsometry
  simpa [φ] using AffineIsometry.intrinsicInterior_image φ (exposedSet setC (vecU j))

private lemma isClosed_setA : IsClosed setA := by
  have hw_nn : ∀ k, 0 ≤ weightA k := fun k ↦ (weightA_pos k).le
  have hU_pos : ∀ j : ℕ, ∃ U : Set (EuclideanSpace ℝ (Fin 2)),
      IsOpen U ∧ frontier setC ∩ U = openFaceC j := by
    intro j; choose δ hδ_pos hδ_sub using fun y : openFaceC j ↦ openFaceC_nhds_in_frontier j y.2
    refine ⟨⋃ y : openFaceC j, Metric.ball y.1 (δ y), isOpen_iUnion fun _ ↦ Metric.isOpen_ball, ?_⟩
    ext x; simp only [mem_inter_iff, mem_iUnion]
    refine ⟨fun ⟨hx_fr, y, hy_ball⟩ ↦ hδ_sub y x hx_fr hy_ball, fun hx_face ↦ ?_⟩
    have hx_fr : x ∈ frontier setC :=
      exposedSet_subset_frontier (isCompact_zonoSet hw_nn summable_weightA)
        (vecU_ne_zero j) (intrinsicInterior_subset hx_face)
    exact ⟨hx_fr, ⟨x, hx_face⟩, Metric.mem_ball_self (hδ_pos ⟨x, hx_face⟩)⟩
  have hU_neg : ∀ j : ℕ, ∃ V : Set (EuclideanSpace ℝ (Fin 2)),
      IsOpen V ∧ frontier setC ∩ V = openFaceCNeg j := by
    intro j; obtain ⟨U, hU_open, hU_eq⟩ := hU_pos j
    refine ⟨Neg.neg '' U, (Homeomorph.neg _).isOpenMap U hU_open, ?_⟩
    rw [← frontier_setC_neg_image, ← Set.image_inter neg_injective, hU_eq,
      openFaceCNeg_eq_neg_image j]
  choose U hU_open hU_eq using hU_pos; choose V hV_open hV_eq using hU_neg
  have heq : setA = frontier setC \ ⋃ j : ℕ, (U j ∪ V j) := by
    rw [setA_def]; ext x; simp only [Set.mem_sdiff, mem_iUnion, mem_union]
    refine and_congr_right fun hx_fr ↦ not_congr (exists_congr fun j ↦ ?_)
    have h1 : x ∈ openFaceC j ↔ x ∈ U j := by rw [← hU_eq j]; simp [hx_fr]
    have h2 : x ∈ openFaceCNeg j ↔ x ∈ V j := by rw [← hV_eq j]; simp [hx_fr]
    rw [h1, h2]
  rw [heq]; exact isClosed_frontier.sdiff (isOpen_iUnion fun j ↦ (hU_open j).union (hV_open j))

private lemma isCompact_setA : IsCompact setA :=
  (isCompact_zonoSet (fun k ↦ (weightA_pos k).le) summable_weightA).of_isClosed_subset isClosed_setA
    (fun x hx ↦ show x ∈ setC from isClosed_setC.closure_eq ▸ (setA_def ▸ hx).1.1)

private lemma supportFun_setC_vecU_pos (j : ℕ) : 0 < supportFun setC (vecU j) := by
  rw [setC_def, supportFun_zonoSet (fun k ↦ (weightA_pos k).le) summable_weightA]
  have hs := summable_weight_abs_inner (fun k ↦ (weightA_pos k).le) summable_weightA (vecU j)
  have hle := hs.le_tsum (j + 1) (fun k _ ↦ mul_nonneg (weightA_pos k).le (abs_nonneg _))
  have hpos : 0 < weightA (j + 1) * |⟪vecV (j + 1), vecU j⟫| :=
    mul_pos (weightA_pos (j + 1)) (abs_pos.mpr (inner_vecV_vecU_ne_zero (Nat.succ_ne_self j)))
  linarith

private lemma disjoint_exposedSet_setC_vecU_neg (j : ℕ) :
    Disjoint (exposedSet setC (vecU j)) (exposedSet setC (-vecU j)) := by
  rw [Set.disjoint_left]; intro x hx1 hx2; rw [exposedSet_def] at hx1 hx2
  have hw_nn : ∀ k, 0 ≤ weightA k := fun k ↦ (weightA_pos k).le
  have hsupp_neg : supportFun setC (-vecU j) = supportFun setC (vecU j) := by
    rw [setC_def, supportFun_zonoSet hw_nn summable_weightA,
      supportFun_zonoSet hw_nn summable_weightA]
    congr 1; ext k; simp [inner_neg_right, abs_neg]
  have h2 := hx2.2; rw [inner_neg_right, hx1.2, hsupp_neg] at h2
  linarith [supportFun_setC_vecU_pos j]

private lemma not_mem_openFace_of_mem_exposedSet {u : EuclideanSpace ℝ (Fin 2)}
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ exposedSet setC u) {m : ℕ}
    (horth : ⟪vecV m, u⟫ ≠ 0) :
    x ∉ openFaceC m ∧ x ∉ openFaceCNeg m := by
  constructor
  · intro hm; obtain ⟨tm, rfl, htm⟩ := exists_cube_of_mem_openFaceC m hm
    have hc := coeff_eq_maxCoeff_of_mem_exposedSet weightA_pos summable_weightA
      (setC_def ▸ hx) horth
    rcases maxCoeff_pm_one u m with h1 | hm1 <;> linarith [htm.1, htm.2]
  · intro hm; obtain ⟨tm, htm_eq, htm⟩ := exists_cube_of_mem_openFaceCNeg m hm
    have hx_neg : zonoMap weightA tm ∈ exposedSet (zonoSet weightA) (-u) := by
      rw [htm_eq, exposedSet_neg (fun _ hy ↦ neg_mem_zonoSet hy)]; exact ⟨x, setC_def ▸ hx, rfl⟩
    have horth_neg : ⟪vecV m, -u⟫ ≠ 0 := by rwa [inner_neg_right, neg_ne_zero]
    have hc := coeff_eq_maxCoeff_of_mem_exposedSet weightA_pos summable_weightA hx_neg horth_neg
    rcases maxCoeff_pm_one (-u) m with h1 | hm1 <;> linarith [htm.1, htm.2]

private noncomputable def extremePointC (j : ℕ) (sgn : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  faceCenter weightA j + (sgn * weightA j) • vecV j

private lemma extremePointC_mem_setA (j : ℕ) {sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1) :
    extremePointC j sgn ∈ setA := by
  have hw_nn : ∀ k, 0 ≤ weightA k := fun k ↦ (weightA_pos k).le
  have hexp : extremePointC j sgn ∈ exposedSet setC (vecU j) := by
    rw [setC_def, exposedSet_zonoSet_vecU weightA_pos summable_weightA j, mem_vadd_set, symmSeg]
    refine ⟨(sgn * weightA j) • vecV j, ⟨sgn * weightA j, ⟨?_, ?_⟩, rfl⟩, rfl⟩ <;>
      rcases hsgn with rfl | rfl <;> linarith [weightA_pos j]
  have hfr : extremePointC j sgn ∈ frontier setC :=
    exposedSet_subset_frontier (isCompact_zonoSet hw_nn summable_weightA) (vecU_ne_zero j) hexp
  rw [setA_def]; refine ⟨hfr, ?_⟩
  simp only [mem_iUnion, mem_union, not_exists, not_or]
  intro m; by_cases hmj : m = j
  · subst hmj
    refine ⟨fun hm ↦ ?_, fun hm ↦ Set.disjoint_left.mp (disjoint_exposedSet_setC_vecU_neg m)
      hexp (intrinsicInterior_subset hm)⟩
    rw [openFaceC_eq, mem_vadd_set, openSymmSeg] at hm
    obtain ⟨_, ⟨s, hs, rfl⟩, heq⟩ := hm; unfold extremePointC at heq
    have heq' : faceCenter weightA m + s • vecV m =
        faceCenter weightA m + (sgn * weightA m) • vecV m := by simpa [vadd_eq_add] using heq
    have hsc : s = sgn * weightA m := smul_left_injective ℝ (vecV_ne_zero m) (add_left_cancel heq')
    rcases hsgn with rfl | rfl <;> linarith [hs.1, hs.2]
  · exact not_mem_openFace_of_mem_exposedSet hexp (inner_vecV_vecU_ne_zero hmj)

private lemma setA_nonempty : setA.Nonempty :=
  ⟨extremePointC 0 1, extremePointC_mem_setA 0 (Or.inl rfl)⟩

private lemma setA_neg : ∀ x ∈ setA, -x ∈ setA := by
  intro x hx; rw [setA_def] at hx ⊢
  refine ⟨frontier_setC_neg_image ▸ ⟨x, hx.1, rfl⟩, ?_⟩
  have hx2 := hx.2; simp only [mem_iUnion, mem_union, not_exists, not_or] at hx2 ⊢
  intro j
  refine ⟨fun hm ↦ (hx2 j).2 (openFaceCNeg_eq_neg_image j ▸ ⟨-x, hm, neg_neg x⟩), fun hm ↦ ?_⟩
  rw [openFaceCNeg_eq_neg_image j] at hm; obtain ⟨y, hy, hyx⟩ := hm
  exact (hx2 j).1 ((neg_injective hyx) ▸ hy)

private lemma supportFun_setA_eq_setC (u : EuclideanSpace ℝ (Fin 2))
    {x₀ : EuclideanSpace ℝ (Fin 2)} (hx₀A : x₀ ∈ setA) (hx₀C : x₀ ∈ exposedSet setC u) :
    supportFun setA u = supportFun setC u := by
  have hx₀_inner : ⟪x₀, u⟫ = supportFun setC u := (exposedSet_def setC u ▸ hx₀C).2
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ⟪x, u⟫
  have hf : Continuous f := continuous_id.inner continuous_const
  apply le_antisymm
  · rw [supportFun_def]; refine csSup_le (setA_nonempty.image _) ?_
    rintro _ ⟨x, hxA, rfl⟩
    have hxC : x ∈ setC := isClosed_setC.closure_eq ▸ (setA_def ▸ hxA).1.1
    rw [supportFun_def]
    exact le_csSup ((isCompact_zonoSet (fun k ↦ (weightA_pos k).le) summable_weightA).image
      hf).bddAbove ⟨x, hxC, rfl⟩
  · rw [← hx₀_inner, supportFun_def]
    exact le_csSup (isCompact_setA.image hf).bddAbove ⟨x₀, hx₀A, rfl⟩

private lemma exposedSet_setA_vecU (j : ℕ) :
    exposedSet setA (vecU j) = {extremePointC j (-1), extremePointC j 1} := by
  have hp_mem : extremePointC j 1 ∈ setA := extremePointC_mem_setA j (Or.inl rfl)
  have hp_expC : extremePointC j 1 ∈ exposedSet setC (vecU j) := by
    rw [setC_def, exposedSet_zonoSet_vecU weightA_pos summable_weightA j, mem_vadd_set, symmSeg]
    exact ⟨(1 * weightA j) • vecV j,
      ⟨1 * weightA j, ⟨by linarith [weightA_pos j], by linarith⟩, rfl⟩, rfl⟩
  have hsupp_eq := supportFun_setA_eq_setC (vecU j) hp_mem hp_expC
  ext x; simp only [exposedSet_def, mem_ofPred_eq, hsupp_eq, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨hxA, hxu⟩
    have hxA' := hxA; rw [setA_def] at hxA'
    have hxC : x ∈ setC := isClosed_setC.closure_eq ▸ hxA'.1.1
    have hx_not_open : x ∉ openFaceC j := fun ho ↦ hxA'.2 (mem_iUnion.mpr ⟨j, Or.inl ho⟩)
    have hx_expC : x ∈ exposedSet (zonoSet weightA) (vecU j) := by
      rw [exposedSet_def]; exact ⟨hxC, hxu⟩
    rw [exposedSet_zonoSet_vecU weightA_pos summable_weightA j, mem_vadd_set, symmSeg] at hx_expC
    obtain ⟨_, ⟨s, hs, rfl⟩, rfl⟩ := hx_expC
    rcases eq_or_lt_of_le hs.1 with hs_m | hs_gt
    · left; simp only [extremePointC, vadd_eq_add, ← hs_m, neg_one_mul]
    · right; have hs_p : s = weightA j := by
        by_contra hne; apply hx_not_open
        rw [openFaceC_eq, mem_vadd_set, openSymmSeg]
        exact ⟨s • vecV j, ⟨s, ⟨hs_gt, lt_of_le_of_ne hs.2 hne⟩, rfl⟩, rfl⟩
      simp only [extremePointC, vadd_eq_add, hs_p, one_mul]
  · rintro (rfl | rfl)
    · refine ⟨extremePointC_mem_setA j (Or.inr rfl), ?_⟩
      have hm_expC : extremePointC j (-1) ∈ exposedSet setC (vecU j) := by
        rw [setC_def, exposedSet_zonoSet_vecU weightA_pos summable_weightA j, mem_vadd_set, symmSeg]
        exact ⟨(-1 * weightA j) • vecV j,
          ⟨-1 * weightA j, ⟨by linarith, by linarith [weightA_pos j]⟩, rfl⟩, rfl⟩
      exact (exposedSet_def setC (vecU j) ▸ hm_expC).2
    · exact ⟨hp_mem, (exposedSet_def setC (vecU j) ▸ hp_expC).2⟩

private lemma exposedSet_setA_neg_vecU (j : ℕ) :
    exposedSet setA (-vecU j) = {-extremePointC j (-1), -extremePointC j 1} := by
  rw [exposedSet_neg setA_neg (vecU j), exposedSet_setA_vecU j]
  ext x; simp only [mem_image, mem_insert_iff, mem_singleton_iff]
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ hy.elim (fun h ↦ Or.inl (hyx ▸ congr_arg _ h))
    (fun h ↦ Or.inr (hyx ▸ congr_arg _ h)),
    fun hx ↦ hx.elim (fun h ↦ ⟨extremePointC j (-1), Or.inl rfl, h.symm⟩)
      (fun h ↦ ⟨extremePointC j 1, Or.inr rfl, h.symm⟩)⟩

private lemma exposedSet_setA_other {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1)
    (hne : ∀ j : ℕ, u ≠ vecU j ∧ u ≠ -vecU j) :
    exposedSet setA u = {zonoMap weightA (maxCoeff u)} := by
  have hw_nn : ∀ k, 0 ≤ weightA k := fun k ↦ (weightA_pos k).le
  let x₀ := zonoMap weightA (maxCoeff u)
  have hx₀_expC : x₀ ∈ exposedSet setC u := by
    rw [setC_def, exposedSet_zonoSet_other weightA_pos summable_weightA hu hne]; rfl
  have hx₀_A : x₀ ∈ setA := by
    have hfr : x₀ ∈ frontier setC :=
      exposedSet_subset_frontier (isCompact_zonoSet hw_nn summable_weightA)
        (by intro h0; rw [h0, norm_zero] at hu; norm_num at hu) hx₀_expC
    rw [setA_def]; refine ⟨hfr, ?_⟩
    simp only [mem_iUnion, mem_union, not_exists, not_or]
    intro m; refine not_mem_openFace_of_mem_exposedSet hx₀_expC fun h0 ↦ ?_
    exact (eq_pm_vecU_of_inner_vecV_eq_zero hu h0).elim (hne m).1 (hne m).2
  have hsupp_eq := supportFun_setA_eq_setC u hx₀_A hx₀_expC
  ext x; simp only [exposedSet_def, mem_ofPred_eq, hsupp_eq, mem_singleton_iff]
  constructor
  · rintro ⟨hxA, hxu⟩
    have hxC : x ∈ setC := isClosed_setC.closure_eq ▸ (setA_def ▸ hxA).1.1
    have hx_expC : x ∈ exposedSet (zonoSet weightA) u := by rw [exposedSet_def]; exact ⟨hxC, hxu⟩
    rwa [exposedSet_zonoSet_other weightA_pos summable_weightA hu hne, mem_singleton_iff] at hx_expC
  · rintro rfl; exact ⟨hx₀_A, (exposedSet_def setC u ▸ hx₀_expC).2⟩

end BoundaryExcision

/-! ### 5. Covering radius calculations and Proposition 2.5 -/

section MainTheorem

private lemma coveringRadius_twoPoints_symmSeg (x₀ : EuclideanSpace ℝ (Fin 2))
    {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    coveringRadius (symmSeg v b) {x₀ + (-1 * a) • v, x₀ + (1 * a) • v} =
      ENNReal.ofReal (a / b) := by
  let P : Set (EuclideanSpace ℝ (Fin 2)) := {x₀ + (-1 * a) • v, x₀ + (1 * a) • v}
  have hx₀_hull : x₀ ∈ convexHull ℝ P := by
    have hcomb := (convex_convexHull ℝ P) (subset_convexHull ℝ P (mem_insert _ _))
      (subset_convexHull ℝ P (mem_insert_of_mem _ (mem_singleton _)))
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
    have heq : (1 / 2 : ℝ) • (x₀ + (-1 * a) • v) + (1 / 2 : ℝ) • (x₀ + (1 * a) • v) = x₀ := by
      module
    rwa [heq] at hcomb
  have hhull_sub : convexHull ℝ P ⊆ { z | ∃ s ∈ Set.Icc (-a) a, z = x₀ + s • v } := by
    refine convexHull_min ?_ ?_
    · rintro z (rfl | rfl)
      · exact ⟨-a, ⟨le_rfl, by linarith⟩, by simp⟩
      · exact ⟨a, ⟨by linarith, le_rfl⟩, by simp⟩
    · rintro _ ⟨s₁, hs₁, rfl⟩ _ ⟨s₂, hs₂, rfl⟩ c₁ c₂ hc₁ hc₂ hsum
      refine ⟨c₁ * s₁ + c₂ * s₂, ⟨by nlinarith [hs₁.1, hs₂.1], by nlinarith [hs₁.2, hs₂.2]⟩, ?_⟩
      calc c₁ • (x₀ + s₁ • v) + c₂ • (x₀ + s₂ • v)
        _ = (c₁ + c₂) • x₀ + (c₁ * s₁ + c₂ * s₂) • v := by module
        _ = x₀ + (c₁ * s₁ + c₂ * s₂) • v := by rw [hsum, one_smul]
  apply le_antisymm
  · refine coveringRadius_le_of_subset (div_pos ha hb) fun z hz ↦ ?_
    obtain ⟨s, hs, rfl⟩ := hhull_sub hz
    by_cases hs_nn : 0 ≤ s
    · refine ⟨x₀ + (1 * a) • v, by simp, (a / b) • (((s - a) * b / a) • v),
        ⟨((s - a) * b / a) • v, ⟨(s - a) * b / a,
          ⟨by rw [le_div_iff₀ ha]; nlinarith [hs.1],
            by rw [div_le_iff₀ ha]; nlinarith [hs.2]⟩, rfl⟩, rfl⟩, ?_⟩
      dsimp only; rw [smul_smul, add_assoc, ← add_smul]; congr 2; field_simp [ha.ne', hb.ne']; ring
    · push Not at hs_nn
      refine ⟨x₀ + (-1 * a) • v, by simp, (a / b) • (((s + a) * b / a) • v),
        ⟨((s + a) * b / a) • v, ⟨(s + a) * b / a,
          ⟨by rw [le_div_iff₀ ha]; nlinarith [hs.1],
            by rw [div_le_iff₀ ha]; nlinarith [hs.2]⟩, rfl⟩, rfl⟩, ?_⟩
      dsimp only; rw [smul_smul, add_assoc, ← add_smul]; congr 2; field_simp [ha.ne', hb.ne']; ring
  · rw [coveringRadius_def]; refine le_sInf ?_
    rintro _ ⟨t, ht, rfl, hsub⟩
    obtain ⟨p, hp, _, ⟨_, ⟨r, hr, rfl⟩, rfl⟩, hxeq⟩ := hsub hx₀_hull
    dsimp only at hxeq; simp only [mem_insert_iff, mem_singleton_iff] at hp
    rcases hp with rfl | rfl
    · have h1 : ((-1 * a + t * r) • v) = 0 := add_left_cancel (by
        calc x₀ + (-1 * a + t * r) • v = (x₀ + (-1 * a) • v) + t • (r • v) := by module
          _ = x₀ + 0 := by rw [hxeq, add_zero])
      have hsc : -1 * a + t * r = 0 := (smul_eq_zero.mp h1).resolve_right hv
      exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ hb).mpr (by nlinarith [hr.2]))
    · have h1 : ((1 * a + t * r) • v) = 0 := add_left_cancel (by
        calc x₀ + (1 * a + t * r) • v = (x₀ + (1 * a) • v) + t • (r • v) := by module
          _ = x₀ + 0 := by rw [hxeq, add_zero])
      have hsc : 1 * a + t * r = 0 := (smul_eq_zero.mp h1).resolve_right hv
      exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ hb).mpr (by nlinarith [hr.1]))

private lemma coveringRadius_vecU (j : ℕ) :
    coveringRadius (centeredSet (exposedSet setK (vecU j))) (exposedSet setA (vecU j)) =
      ENNReal.ofReal ((2 : ℝ) ^ (j + 1)) := by
  obtain ⟨hcomp, hne, hconv, h0, hneg⟩ := symmSeg_props (vecV j) (weightB_pos j)
  have hK_cent : centeredSet (exposedSet setK (vecU j)) = symmSeg (vecV j) (weightB j) := by
    rw [setK, exposedSet_zonoSet_vecU weightB_pos summable_weightB j,
      centeredSet_vadd hcomp hne hconv (faceCenter weightB j),
      centeredSet_eq_self_of_neg_mem h0 hneg]
  rw [hK_cent, exposedSet_setA_vecU j]; unfold extremePointC
  rw [coveringRadius_twoPoints_symmSeg (faceCenter weightA j) (vecV_ne_zero j)
    (weightA_pos j) (weightB_pos j), weightA_div_weightB j]

private lemma coveringRadius_neg_vecU (j : ℕ) :
    coveringRadius (centeredSet (exposedSet setK (-vecU j))) (exposedSet setA (-vecU j)) =
      ENNReal.ofReal ((2 : ℝ) ^ (j + 1)) := by
  obtain ⟨hcomp, hne, hconv, h0, hneg⟩ := symmSeg_props (vecV j) (weightB_pos j)
  have hK_cent : centeredSet (exposedSet setK (-vecU j)) = symmSeg (vecV j) (weightB j) := by
    rw [setK, exposedSet_zonoSet_neg_vecU weightB_pos summable_weightB j,
      centeredSet_vadd hcomp hne hconv (-faceCenter weightB j),
      centeredSet_eq_self_of_neg_mem h0 hneg]
  rw [hK_cent, exposedSet_setA_neg_vecU j]
  have heq : ({-extremePointC j (-1), -extremePointC j 1} : Set (EuclideanSpace ℝ (Fin 2))) =
      {(-faceCenter weightA j) + (-1 * weightA j) • vecV j,
        (-faceCenter weightA j) + (1 * weightA j) • vecV j} := by
    ext x; simp only [extremePointC, mem_insert_iff, mem_singleton_iff]
    constructor <;> rintro (rfl | rfl) <;> [right; left; right; left] <;>
      · rw [neg_add, ← neg_smul]; congr 2; ring
  rw [heq, coveringRadius_twoPoints_symmSeg (-faceCenter weightA j) (vecV_ne_zero j)
    (weightA_pos j) (weightB_pos j), weightA_div_weightB j]

/-- **Proposition 2.5** (`arXiv:2610.26744`, Section 2.1): In $\mathbb{R}^2$, the uniform
boundedness condition $\sup_{u \in \mathbb{S}^1} \rho^{(K_u^*)}(A_u) < \infty$ cannot be weakened
to pointwise finiteness $\rho^{(K_u^*)}(A_u) < \infty$ for each $u \in \mathbb{S}^1$. -/
theorem proposition_planar_uniform_boundedness_essential :
    ∃ (K A : Set (EuclideanSpace ℝ (Fin 2))),
      IsCompact K ∧ Convex ℝ K ∧ Module.finrank ℝ (vectorSpan ℝ K) = 2 ∧
      IsCompact A ∧ A.Nonempty ∧
      (∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        coveringRadius (centeredSet (exposedSet K u.1)) (exposedSet A u.1) < ⊤) ∧
      (⨆ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        coveringRadius (centeredSet (exposedSet K u.1)) (exposedSet A u.1)) = ⊤ := by
  have hwB_nn : ∀ j, 0 ≤ weightB j := fun j ↦ (weightB_pos j).le
  refine ⟨setK, setA, isCompact_zonoSet hwB_nn summable_weightB,
    convex_zonoSet hwB_nn summable_weightB, finrank_vectorSpan_zonoSet weightB_pos,
    isCompact_setA, setA_nonempty, ?_, ?_⟩
  · intro u
    by_cases hex : ∃ j : ℕ, u.1 = vecU j ∨ u.1 = -vecU j
    · obtain ⟨j, hj | hj⟩ := hex
      · rw [hj, coveringRadius_vecU j]; exact ENNReal.ofReal_lt_top
      · rw [hj, coveringRadius_neg_vecU j]; exact ENNReal.ofReal_lt_top
    · push Not at hex
      have hu_norm : ‖u.1‖ = 1 := by simp
      have hK_c : IsCompact setK := isCompact_zonoSet hwB_nn summable_weightB
      rw [exposedSet_setA_other hu_norm hex,
        coveringRadius_eq_zero_of_convex (convex_singleton _)
          (zero_mem_centeredSet (isCompact_exposedSet hK_c ⟨0, zero_mem_zonoSet weightB⟩ u.1)
            (exposedSet_nonempty hK_c ⟨0, zero_mem_zonoSet weightB⟩ u.1)
            (convex_exposedSet hK_c ⟨0, zero_mem_zonoSet weightB⟩
              (convex_zonoSet hwB_nn summable_weightB) u.1))]
      exact ENNReal.zero_lt_top
  · rw [iSup_eq_top]; intro b hb
    obtain ⟨n, hn⟩ := exists_nat_gt b.toReal
    refine ⟨⟨vecU n, vecU_mem_sphere n⟩, ?_⟩
    rw [coveringRadius_vecU n, (ENNReal.ofReal_toReal hb.ne).symm]
    refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr ?_
    have hpow : (n : ℝ) < (2 : ℝ) ^ (n + 1) := by
      exact_mod_cast lt_trans (Nat.lt_succ_self n) Nat.lt_two_pow_self
    linarith

end MainTheorem
end Papers.arxiv_2610_26744
