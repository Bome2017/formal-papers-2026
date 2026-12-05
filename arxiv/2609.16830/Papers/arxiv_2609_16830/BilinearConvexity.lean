module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarthak Sourav Dash, Abhinav Jha,
   "Bilinearity Preserving Algebraic Flux Correction", arXiv:2609.16830,
   https://arxiv.org/abs/2609.16830. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_16830.Defs

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Sequences
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Bilinear Maximum Principle, Bilinear Convexity, and Explicit Limiter Parameters

Formalization of Section 3.1 (`sec:meshclass`) and Section 3.2 `general_formula` of
`Bilinearity_Preserving.tex`:

* `ex:counterexample` (`fig:1`): 9-node parallelogram patch on `u(x,y) = -x*y` violating the
  weak bilinear maximum principle, bilinear convexity, and every `μ` bound.
* `lem:BMP2` (`eq:BMP2`): equivalence of `SatisfiesWeakBMP` and `SatisfiesZeroBMP`, sharp
  equivalence for `SatisfiesStrictBMP`, and `lem_BMP2_strictness_counterexample` showing that
  zero-normalized weak BMP without strictness fails to imply `SatisfiesStrictBMP` even on a
  non-degenerate `Q_1`-spanning 4-parallelogram patch.
* `thm:BMPiffBC`: equivalence `SatisfiesWeakBMP ↔ IsBilinearlyConvex`, and sharp strict
  equivalence `SatisfiesStrictBMP ↔ IsStrictlyBilinearlyConvex ∧ IsQ1Spanning`.
* `general_formula`: explicit parameter `μ = 1 / α_min - 1` under the support-attainment
  hypothesis, and unconditionally for strictly bilinearly convex patches.
* `Prop:Existence`: unconditional equivalence `(∃ μ > 0, SatisfiesBilinearMuBound ... μ) ↔
  IsStrictlyBilinearlyConvex`, conditional equivalence with `SatisfiesStrictBMP` under
  `IsQ1Spanning`, and `prop_existence_three_quad_counterexample` on a non-degenerate 3-convex-quad
  patch.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_16830

open scoped InnerProductSpace

/-! ### 1. Planar Determinant Helper and General Convex-Hull Lemmas -/

section Helpers

/-- Planar 2D determinant `u₀ v₁ - u₁ v₀` for checking non-degeneracy of patch elements. -/
def det2D (u v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  u 0 * v 1 - u 1 * v 0

/-- Definitional unfolding of `det2D`. -/
theorem det2D_def (u v : EuclideanSpace ℝ (Fin 2)) :
    det2D u v = u 0 * v 1 - u 1 * v 0 := by rfl

/-- Evaluation formula for `det2D`. -/
@[simp, grind =]
theorem det2D_apply (u v : EuclideanSpace ℝ (Fin 2)) :
    det2D u v = u 0 * v 1 - u 1 * v 0 := by rfl

/-- Monotonicity of `SatisfiesBilinearMuBound` in the parameter `μ`. -/
theorem SatisfiesBilinearMuBound.mono {ι : Type*} {S : Finset ι} (hS : S.Nonempty)
    {x : ι → EuclideanSpace ℝ (Fin 2)} {x₀ : EuclideanSpace ℝ (Fin 2)} {μ₁ μ₂ : ℝ}
    (hμ : μ₁ ≤ μ₂) (h : SatisfiesBilinearMuBound S hS x x₀ μ₁) :
    SatisfiesBilinearMuBound S hS x x₀ μ₂ := by
  rw [satisfiesBilinearMuBound_def] at h ⊢
  intro p hp
  have hnonneg : 0 ≤ max (p x₀) (patchMax S hS fun j ↦ p (x j)) - p x₀ :=
    sub_nonneg.mpr (le_max_left _ _)
  exact (h p hp).trans (mul_le_mul_of_nonneg_right hμ hnonneg)

private theorem exists_weights_of_mem_convexHull_image {ι E : Type*} [AddCommGroup E]
    [Module ℝ E] (S : Finset ι) (g : ι → E) {y : E}
    (hy : y ∈ convexHull ℝ (g '' (S : Set ι))) :
    ∃ α : ι → ℝ, (∀ j ∈ S, 0 ≤ α j) ∧ ∑ j ∈ S, α j = 1 ∧ ∑ j ∈ S, α j • g j = y := by
  classical
  have himg : (g '' (S : Set ι)) = ↑(S.image g) := by simp
  rw [himg, Finset.convexHull_eq] at hy
  obtain ⟨w, hw0, hw1, hsum⟩ := hy
  have hmaps : ∀ j ∈ S, g j ∈ S.image g := fun j hj ↦ Finset.mem_image_of_mem g hj
  let fiberSum : E → ℝ := fun p ↦ ∑ j ∈ S with g j = p, (1 : ℝ)
  let α : ι → ℝ := fun j ↦ if g j ∈ S.image g then w (g j) / fiberSum (g j) else 0
  have hfiber_pos : ∀ p ∈ S.image g, 0 < fiberSum p := by
    intro p hp
    obtain ⟨j, hjS, hjp⟩ := Finset.mem_image.mp hp
    have hjmem : j ∈ S.filter (fun k ↦ g k = p) := Finset.mem_filter.mpr ⟨hjS, hjp⟩
    have hcard : 0 < (S.filter (fun k ↦ g k = p)).card := Finset.card_pos.mpr ⟨j, hjmem⟩
    simpa [fiberSum] using Nat.cast_pos (α := ℝ).mpr hcard
  have hα_simp : ∀ j ∈ S, α j = w (g j) / fiberSum (g j) := fun j hj ↦ by
    dsimp [α]
    exact ite_eq_left_iff.mpr fun hnot ↦ absurd (hmaps j hj) hnot
  refine ⟨α, fun j hj ↦ ?_, ?_, ?_⟩
  · rw [hα_simp j hj]
    exact div_nonneg (hw0 _ (hmaps j hj)) (hfiber_pos _ (hmaps j hj)).le
  · calc ∑ j ∈ S, α j
        = ∑ p ∈ S.image g, ∑ j ∈ S with g j = p, α j :=
            (Finset.sum_fiberwise_of_maps_to hmaps α).symm
      _ = ∑ p ∈ S.image g, w p := by
            refine Finset.sum_congr rfl fun p hp ↦ ?_
            have hne : fiberSum p ≠ 0 := (hfiber_pos p hp).ne'
            calc ∑ j ∈ S with g j = p, α j
                = ∑ j ∈ S with g j = p, w p / fiberSum p := by
                    refine Finset.sum_congr rfl fun j hj ↦ ?_
                    obtain ⟨hjS, hjp⟩ := Finset.mem_filter.mp hj
                    rw [hα_simp j hjS, hjp]
              _ = fiberSum p * (w p / fiberSum p) := by
                    rw [Finset.sum_const, nsmul_eq_mul]
                    simp [fiberSum]
              _ = w p := by field_simp
      _ = 1 := hw1
  · calc ∑ j ∈ S, α j • g j
        = ∑ p ∈ S.image g, ∑ j ∈ S with g j = p, α j • g j :=
            (Finset.sum_fiberwise_of_maps_to hmaps (fun j ↦ α j • g j)).symm
      _ = ∑ p ∈ S.image g, w p • p := by
            refine Finset.sum_congr rfl fun p hp ↦ ?_
            have hne : fiberSum p ≠ 0 := (hfiber_pos p hp).ne'
            calc ∑ j ∈ S with g j = p, α j • g j
                = ∑ j ∈ S with g j = p, (w p / fiberSum p) • p := by
                    refine Finset.sum_congr rfl fun j hj ↦ ?_
                    obtain ⟨hjS, hjp⟩ := Finset.mem_filter.mp hj
                    rw [hα_simp j hjS, hjp]
              _ = (∑ j ∈ S with g j = p, (w p / fiberSum p)) • p := by
                    rw [← Finset.sum_smul]
              _ = (fiberSum p * (w p / fiberSum p)) • p := by
                    rw [Finset.sum_const, nsmul_eq_mul]
                    simp [fiberSum]
              _ = w p • p := by congr 1; field_simp
      _ = y := by simpa [Finset.centerMass, hw1] using hsum

private theorem q1Poly_from_vec_mem {v : EuclideanSpace ℝ (Fin 3)}
    (x₀ : EuclideanSpace ℝ (Fin 2)) :
    (fun z : EuclideanSpace ℝ (Fin 2) ↦ ⟪v, liftBilinear2D x₀ z⟫_ℝ) ∈ q1Space2D := by
  rw [mem_q1Space2D_iff]
  refine ⟨-v 0 * x₀ 0 - v 1 * x₀ 1 + v 2 * (x₀ 0 * x₀ 1),
    v 0 - v 2 * x₀ 1, v 1 - v 2 * x₀ 0, v 2, fun z ↦ ?_⟩
  rw [inner_liftBilinear2D_eq]
  ring

private theorem q1Poly_from_vec_apply_center (v : EuclideanSpace ℝ (Fin 3))
    (x₀ : EuclideanSpace ℝ (Fin 2)) :
    ⟪v, liftBilinear2D x₀ x₀⟫_ℝ = 0 := by
  simp

private theorem sum_weights_inner_eq_zero {ι : Type*} {S : Finset ι}
    {x : ι → EuclideanSpace ℝ (Fin 2)} {x₀ : EuclideanSpace ℝ (Fin 2)}
    {α : ι → ℝ} (hα_zero : ∑ j ∈ S, α j • liftBilinear2D x₀ (x j) = 0)
    (v : EuclideanSpace ℝ (Fin 3)) :
    ∑ j ∈ S, α j * ⟪v, liftBilinear2D x₀ (x j)⟫_ℝ = 0 := by
  have h : ⟪v, ∑ j ∈ S, α j • liftBilinear2D x₀ (x j)⟫_ℝ = 0 := by
    rw [hα_zero, inner_zero_right]
  simpa [inner_sum, inner_smul_right] using h

private theorem isStrictlyBilinearlyConvex_or_exists_nonneg_pos_of_isBilinearlyConvex
    {ι : Type*} {S : Finset ι} (hS : S.Nonempty)
    {x : ι → EuclideanSpace ℝ (Fin 2)} {x₀ : EuclideanSpace ℝ (Fin 2)}
    (hbc : IsBilinearlyConvex S x x₀) :
    IsStrictlyBilinearlyConvex S x x₀ ∨
      ∃ v : EuclideanSpace ℝ (Fin 3),
        (∀ j ∈ S, 0 ≤ ⟪v, liftBilinear2D x₀ (x j)⟫_ℝ) ∧
        (∃ j₀ ∈ S, 0 < ⟪v, liftBilinear2D x₀ (x j₀)⟫_ℝ) := by
  classical
  let g : ι → EuclideanSpace ℝ (Fin 3) := fun j ↦ liftBilinear2D x₀ (x j)
  let L : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) := Submodule.span ℝ (g '' (S : Set ι))
  by_cases hL : L = ⊥
  · left
    rw [isStrictlyBilinearlyConvex_def]
    have hcard : 0 < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
    refine ⟨fun _ ↦ (S.card : ℝ)⁻¹, fun _ _ ↦ inv_pos.mpr hcard, ?_, ?_⟩
    · simp [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard.ne']
    · refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hg0 : g j = 0 := by
        have hmem : g j ∈ L := Submodule.subset_span ⟨j, hj, rfl⟩
        rwa [hL, Submodule.mem_bot] at hmem
      simp [g, hg0]
  · let gL : ι → L := fun j ↦ if h : g j ∈ L then ⟨g j, h⟩ else 0
    have hgL_coe : ∀ j ∈ S, (gL j : EuclideanSpace ℝ (Fin 3)) = g j := fun j hj ↦ by
      have hmem : g j ∈ L := Submodule.subset_span ⟨j, hj, rfl⟩
      simp [gL, hmem]
    have hgL_img : L.subtype '' (gL '' (S : Set ι)) = g '' (S : Set ι) := by
      ext y
      constructor
      · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩
        exact ⟨j, hj, (hgL_coe j hj).symm⟩
      · rintro ⟨j, hj, rfl⟩
        exact ⟨gL j, ⟨j, hj, rfl⟩, hgL_coe j hj⟩
    let CL : Set L := convexHull ℝ (gL '' (S : Set ι))
    have hCL_conv : Convex ℝ CL := convex_convexHull ℝ _
    have hCL_cpct : IsCompact CL := (S.finite_toSet.image gL).isCompact.convexHull
    have hCL_img : L.subtype '' CL = convexHull ℝ (g '' (S : Set ι)) := by
      change L.subtype '' convexHull ℝ (gL '' (S : Set ι)) = convexHull ℝ (g '' (S : Set ι))
      rw [LinearMap.image_convexHull, hgL_img]
    have h0_CL : (0 : L) ∈ CL := by
      rw [isBilinearlyConvex_def] at hbc
      change (0 : EuclideanSpace ℝ (Fin 3)) ∈ convexHull ℝ (g '' (S : Set ι)) at hbc
      rw [← hCL_img] at hbc
      obtain ⟨z, hz, hz0⟩ := hbc
      have hz' : z = 0 := L.subtype_injective (hz0.trans (map_zero L.subtype).symm)
      rwa [← hz']
    have hspanL : Submodule.span ℝ (gL '' (S : Set ι)) = ⊤ := by
      apply Submodule.map_injective_of_injective L.injective_subtype
      rw [Submodule.map_span, hgL_img, Submodule.map_top, Submodule.range_subtype]
    have haffL : affineSpan ℝ (gL '' (S : Set ι)) = ⊤ := by
      have h0_aff : (0 : L) ∈ affineSpan ℝ (gL '' (S : Set ι)) :=
        convexHull_subset_affineSpan (gL '' (S : Set ι)) h0_CL
      have hdir : (affineSpan ℝ (gL '' (S : Set ι))).direction = ⊤ := by
        rw [eq_top_iff, ← hspanL, Submodule.span_le]
        intro y hy
        have hy_aff : y ∈ affineSpan ℝ (gL '' (S : Set ι)) :=
          subset_affineSpan ℝ (gL '' (S : Set ι)) hy
        simpa [vsub_eq_sub, sub_zero] using AffineSubspace.vsub_mem_direction hy_aff h0_aff
      rw [eq_top_iff]
      intro z _
      have hz_dir : z ∈ (affineSpan ℝ (gL '' (S : Set ι))).direction := by
        rw [hdir]
        trivial
      simpa [vadd_eq_add, add_zero] using
        AffineSubspace.vadd_mem_of_mem_direction hz_dir h0_aff
    have hint_ne : (interior CL).Nonempty :=
      interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr haffL
    by_cases h0_int : (0 : L) ∈ interior CL
    · left
      rw [isStrictlyBilinearlyConvex_def]
      have hcard : 0 < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
      let b : L := S.centerMass (fun _ ↦ (1 : ℝ)) gL
      have hb_CL : b ∈ CL := by
        refine Finset.centerMass_mem_convexHull S (fun _ _ ↦ zero_le_one) ?_
          fun j hj ↦ ⟨j, hj, rfl⟩
        simpa using hcard
      have ht_exists : ∃ t : ℝ, 0 < t ∧ (-t) • b ∈ CL := by
        have hnhds : CL ∈ nhds (0 : L) := mem_interior_iff_mem_nhds.mp h0_int
        have hcont : ContinuousAt (fun t : ℝ ↦ (-t) • b) 0 :=
          (continuous_neg.smul continuous_const).continuousAt
        have h0' : ((-0 : ℝ) • b) = 0 := by simp
        have hpre : (fun t : ℝ ↦ (-t) • b) ⁻¹' CL ∈ nhds (0 : ℝ) := by
          apply hcont.preimage_mem_nhds
          simpa [h0'] using hnhds
        obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hpre
        refine ⟨δ / 2, half_pos hδ, hball ?_⟩
        rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg (half_pos hδ).le]
        linarith
      obtain ⟨t, ht_pos, htb_CL⟩ := ht_exists
      have htb_C : L.subtype ((-t) • b) ∈ convexHull ℝ (g '' (S : Set ι)) := by
        rw [← hCL_img]
        exact ⟨(-t) • b, htb_CL, rfl⟩
      obtain ⟨β, hβ0, hβ1, hβsum⟩ := exists_weights_of_mem_convexHull_image S g htb_C
      let α : ι → ℝ := fun j ↦ (t / (S.card : ℝ) + β j) / (1 + t)
      have h1t : 0 < 1 + t := by linarith
      refine ⟨α, fun j hj ↦ ?_, ?_, ?_⟩
      · exact div_pos (add_pos_of_pos_of_nonneg (div_pos ht_pos hcard) (hβ0 j hj)) h1t
      · calc ∑ j ∈ S, α j
            = ∑ j ∈ S, (t / (S.card : ℝ) + β j) / (1 + t) := rfl
          _ = (∑ j ∈ S, (t / (S.card : ℝ) + β j)) / (1 + t) :=
                (Finset.sum_div _ _ _).symm
          _ = ((∑ _j ∈ S, (t / (S.card : ℝ))) + ∑ j ∈ S, β j) / (1 + t) := by
                rw [Finset.sum_add_distrib]
          _ = (t + 1) / (1 + t) := by
                rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hcard.ne', hβ1]
          _ = 1 := by field_simp [h1t.ne']; ring
      · have hLb : L.subtype b = (S.card : ℝ)⁻¹ • ∑ j ∈ S, g j := by
          have hb_eq : b = (S.card : ℝ)⁻¹ • ∑ j ∈ S, gL j := by
            dsimp [b]
            rw [Finset.centerMass]
            simp only [Finset.sum_const, nsmul_eq_mul, mul_one, one_smul]
          rw [hb_eq, map_smul, map_sum]
          congr 1
          exact Finset.sum_congr rfl fun j hj ↦ hgL_coe j hj
        have hsum_comb :
            ∑ j ∈ S, (t / (S.card : ℝ) + β j) • g j = 0 := by
          simp_rw [add_smul, Finset.sum_add_distrib, div_eq_mul_inv, mul_smul, ← Finset.smul_sum]
          rw [hβsum, ← hLb]
          have hsub : L.subtype ((-t) • b) = -(t • L.subtype b) := by
            rw [map_smul, neg_smul]
          rw [hsub, add_neg_cancel]
        calc ∑ j ∈ S, α j • g j
            = ∑ j ∈ S, (1 + t)⁻¹ • ((t / (S.card : ℝ) + β j) • g j) := by
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                dsimp [α]
                rw [div_eq_inv_mul, mul_smul]
          _ = (1 + t)⁻¹ • ∑ j ∈ S, (t / (S.card : ℝ) + β j) • g j :=
                (Finset.smul_sum).symm
          _ = 0 := by rw [hsum_comb, smul_zero]
    · right
      obtain ⟨m, hm_int⟩ := hint_ne
      have hnot_mem : ∀ n : ℕ, (-((n : ℝ) + 1)⁻¹) • m ∉ CL := by
        intro n hn
        let t : ℝ := ((n : ℝ) + 1)⁻¹
        have ht_pos : 0 < t := inv_pos.mpr (by positivity)
        have h1t : 0 < 1 + t := by linarith
        have hcombo : (1 / (1 + t)) • ((-t) • m) + (t / (1 + t)) • m = (0 : L) := by
          rw [smul_smul, ← add_smul]
          have hc : 1 / (1 + t) * -t + t / (1 + t) = 0 := by field_simp [h1t.ne']; ring
          rw [hc, zero_smul]
        have h0_mem : (0 : L) ∈ interior CL := by
          rw [← hcombo]
          exact hCL_conv.combo_self_interior_mem_interior hn hm_int
            (div_nonneg zero_le_one h1t.le) (div_pos ht_pos h1t)
            (by field_simp [h1t.ne'])
        exact h0_int h0_mem
      have hsep : ∀ n : ℕ, ∃ f : StrongDual ℝ L, ∃ u : ℝ,
          f ((-((n : ℝ) + 1)⁻¹) • m) < u ∧ ∀ y ∈ CL, u < f y := fun n ↦
        geometric_hahn_banach_point_closed hCL_conv hCL_cpct.isClosed (hnot_mem n)
      choose f u hfu1 hfu2 using hsep
      let w : ℕ → L := fun n ↦ (InnerProductSpace.toDual ℝ L).symm (f n)
      have hw_ne : ∀ n : ℕ, w n ≠ 0 := fun n hwn ↦ by
        have hlt : ⟪w n, (-((n : ℝ) + 1)⁻¹) • m⟫_ℝ < ⟪w n, (0 : L)⟫_ℝ := by
          rw [InnerProductSpace.toDual_symm_apply, InnerProductSpace.toDual_symm_apply]
          exact (hfu1 n).trans (hfu2 n 0 h0_CL)
        simp [hwn] at hlt
      let vseq : ℕ → EuclideanSpace ℝ (Fin 3) := fun n ↦ ((‖w n‖⁻¹ : ℝ) • w n : L)
      have hv_mem : ∀ n, vseq n ∈ (L : Set (EuclideanSpace ℝ (Fin 3))) ∩ Metric.sphere 0 1 :=
        fun n ↦ by
          refine ⟨((‖w n‖⁻¹ : ℝ) • w n).2, ?_⟩
          rw [Metric.mem_sphere, dist_zero_right]
          change ‖(‖w n‖⁻¹ : ℝ) • w n‖ = 1
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hw_ne n))]
      have hcpct : IsCompact ((L : Set (EuclideanSpace ℝ (Fin 3))) ∩ Metric.sphere 0 1) :=
        (isCompact_sphere (0 : EuclideanSpace ℝ (Fin 3)) 1).inter_left
          L.isClosed_of_finiteDimensional
      obtain ⟨v, ⟨hvL, hvsph⟩, φ, hφ_mono, hφ_lim⟩ := hcpct.tendsto_subseq hv_mem
      have hv_nonneg : ∀ j ∈ S, 0 ≤ ⟪v, g j⟫_ℝ := fun j hj ↦ by
        have hLHS_lim : Filter.Tendsto
            (fun n ↦ -(((φ n : ℝ) + 1)⁻¹) * ⟪vseq (φ n), (m : EuclideanSpace ℝ (Fin 3))⟫_ℝ)
            Filter.atTop (nhds 0) := by
          have ht0 : Filter.Tendsto (fun n : ℕ ↦ -(((φ n : ℝ) + 1)⁻¹))
              Filter.atTop (nhds (0 : ℝ)) := by
            have h1 : Filter.Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) Filter.atTop (nhds 0) :=
              tendsto_inv_atTop_zero.comp
                (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
            simpa using (h1.comp hφ_mono.tendsto_atTop).neg
          have hdot : Filter.Tendsto
              (fun n ↦ ⟪vseq (φ n), (m : EuclideanSpace ℝ (Fin 3))⟫_ℝ)
              Filter.atTop (nhds ⟪v, (m : EuclideanSpace ℝ (Fin 3))⟫_ℝ) :=
            (hφ_lim.inner tendsto_const_nhds)
          simpa using ht0.mul hdot
        have hRHS_lim : Filter.Tendsto (fun n ↦ ⟪vseq (φ n), g j⟫_ℝ)
            Filter.atTop (nhds ⟪v, g j⟫_ℝ) :=
          hφ_lim.inner tendsto_const_nhds
        have hineq : ∀ n : ℕ,
            -(((φ n : ℝ) + 1)⁻¹) * ⟪vseq (φ n), (m : EuclideanSpace ℝ (Fin 3))⟫_ℝ ≤
              ⟪vseq (φ n), g j⟫_ℝ := fun n ↦ by
          have hnorm_pos : 0 < ‖w (φ n)‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr (hw_ne (φ n)))
          have hlt_f : f (φ n) ((-((φ n : ℝ) + 1)⁻¹) • m) < f (φ n) (gL j) :=
            (hfu1 (φ n)).trans (hfu2 (φ n) (gL j) (subset_convexHull ℝ _ ⟨j, hj, rfl⟩))
          have hlt_w :
              ⟪(w (φ n) : EuclideanSpace ℝ (Fin 3)),
                  (-((φ n : ℝ) + 1)⁻¹) • (m : EuclideanSpace ℝ (Fin 3))⟫_ℝ <
                ⟪(w (φ n) : EuclideanSpace ℝ (Fin 3)),
                  (gL j : EuclideanSpace ℝ (Fin 3))⟫_ℝ := by
            have h1a :
                ⟪w (φ n), (-((φ n : ℝ) + 1)⁻¹) • m⟫_ℝ =
                  f (φ n) ((-((φ n : ℝ) + 1)⁻¹) • m) :=
              InnerProductSpace.toDual_symm_apply (E := ↥L)
            have h1b : ⟪w (φ n), gL j⟫_ℝ = f (φ n) (gL j) :=
              InnerProductSpace.toDual_symm_apply (E := ↥L)
            rw [Submodule.coe_inner, Submodule.coe_smul_of_tower] at h1a
            rw [Submodule.coe_inner] at h1b
            linarith [hlt_f]
          have hlt_v :
              ⟪(‖w (φ n)‖⁻¹ : ℝ) • (w (φ n) : EuclideanSpace ℝ (Fin 3)),
                  (-((φ n : ℝ) + 1)⁻¹) • (m : EuclideanSpace ℝ (Fin 3))⟫_ℝ <
                ⟪(‖w (φ n)‖⁻¹ : ℝ) • (w (φ n) : EuclideanSpace ℝ (Fin 3)),
                  (gL j : EuclideanSpace ℝ (Fin 3))⟫_ℝ := by
            rw [real_inner_smul_left, real_inner_smul_left]
            exact mul_lt_mul_of_pos_left hlt_w hnorm_pos
          rw [real_inner_smul_right, hgL_coe j hj] at hlt_v
          simpa [vseq, Submodule.coe_smul_of_tower] using hlt_v.le
        exact le_of_tendsto_of_tendsto' hLHS_lim hRHS_lim hineq
      have hv_ne : v ≠ 0 := by
        intro h0
        rw [Metric.mem_sphere, dist_zero_right, h0, norm_zero] at hvsph
        norm_num at hvsph
      have hex_pos : ∃ j₀ ∈ S, 0 < ⟪v, g j₀⟫_ℝ := by
        by_contra hnone
        push Not at hnone
        have hall0 : ∀ j ∈ S, ⟪v, g j⟫_ℝ = 0 := fun j hj ↦
          le_antisymm (hnone j hj) (hv_nonneg j hj)
        have horth : ∀ z ∈ L, ⟪v, z⟫_ℝ = 0 := by
          intro z hz
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
          · rintro _ ⟨j, hj, rfl⟩
            exact hall0 j hj
          · simp
          · intro u₁ u₂ _ _ hu₁ hu₂
            rw [inner_add_right, hu₁, hu₂, add_zero]
          · intro r u _ hu
            rw [inner_smul_right, hu, mul_zero]
        exact hv_ne (inner_self_eq_zero.mp (horth v hvL))
      exact ⟨v, hv_nonneg, hex_pos⟩

end Helpers

/-! ### 2. Example 1 (`ex:counterexample`, Fig. 1) -/

section CounterexampleFig1

/-- Central node `O = (0, 0)` of the parallelogram patch in `fig:1`. -/
def fig1Center : EuclideanSpace ℝ (Fin 2) := 0

/-- Definitional unfolding of `fig1Center`. -/
theorem fig1Center_def : fig1Center = (0 : EuclideanSpace ℝ (Fin 2)) := by rfl

/-- Surrounding 8 nodes `A, B, C, D, D', C', B', A'` of the parallelogram patch in `fig:1`:
`D=(2,1), C=(6,7), B=(4,6), A=(2,5), D'=(-2,-1), C'=(-2,-5), B'=(-4,-6), A'=(-6,-7)`. -/
def fig1Node : Fin 8 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![2, 1],
    WithLp.toLp 2 ![6, 7],
    WithLp.toLp 2 ![4, 6],
    WithLp.toLp 2 ![2, 5],
    WithLp.toLp 2 ![-2, -1],
    WithLp.toLp 2 ![-2, -5],
    WithLp.toLp 2 ![-4, -6],
    WithLp.toLp 2 ![-6, -7]]

/-- Definitional unfolding of `fig1Node`. -/
theorem fig1Node_def :
    fig1Node =
      ![WithLp.toLp 2 ![2, 1],
        WithLp.toLp 2 ![6, 7],
        WithLp.toLp 2 ![4, 6],
        WithLp.toLp 2 ![2, 5],
        WithLp.toLp 2 ![-2, -1],
        WithLp.toLp 2 ![-2, -5],
        WithLp.toLp 2 ![-4, -6],
        WithLp.toLp 2 ![-6, -7]] := by rfl

/-- The four elements of `fig:1` (`(O,D,C,B)`, `(O,B,A,D')`, `(O,D',A',B')`, `(O,B',C',D)`)
are non-degenerate positively oriented parallelograms (`det2D = 8 > 0`). -/
theorem fig1_parallelograms :
    fig1Node 1 = fig1Node 0 + fig1Node 2 ∧ 0 < det2D (fig1Node 0) (fig1Node 2) ∧
      fig1Node 3 = fig1Node 2 + fig1Node 4 ∧ 0 < det2D (fig1Node 2) (fig1Node 4) ∧
      fig1Node 7 = fig1Node 4 + fig1Node 6 ∧ 0 < det2D (fig1Node 4) (fig1Node 6) ∧
      fig1Node 5 = fig1Node 6 + fig1Node 0 ∧ 0 < det2D (fig1Node 6) (fig1Node 0) := by
  rw [fig1Node_def]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i; fin_cases i <;> norm_num
  · simp [det2D_apply]; norm_num
  · ext i; fin_cases i <;> norm_num
  · simp [det2D_apply]; norm_num
  · ext i; fin_cases i <;> norm_num
  · simp [det2D_apply]; norm_num
  · ext i; fin_cases i <;> norm_num
  · simp [det2D_apply]; norm_num

/-- Formalization of `ex:counterexample`: on the `fig:1` parallelogram patch, `u(x,y) = -x*y`
attains its strict global maximum `0` at `O = (0,0)` with all neighbor values `< 0` (`-2`,
`-10`, `-24`, `-42`), so the weak BMP, strict BMP, bilinear convexity, and every `μ` bound
fail. -/
theorem ex_counterexample :
    let u := q1Poly2D 0 0 0 (-1)
    u ∈ q1Space2D ∧ u fig1Center = 0 ∧
      (∀ j : Fin 8, u (fig1Node j) < 0) ∧
      patchMin Finset.univ Finset.univ_nonempty (fun j ↦ u (fig1Node j)) = -42 ∧
      patchMax Finset.univ Finset.univ_nonempty (fun j ↦ u (fig1Node j)) = -2 ∧
      ¬ SatisfiesWeakBMP Finset.univ Finset.univ_nonempty fig1Node fig1Center ∧
      ¬ SatisfiesStrictBMP Finset.univ Finset.univ_nonempty fig1Node fig1Center ∧
      ¬ IsBilinearlyConvex Finset.univ fig1Node fig1Center ∧
      ∀ μ : ℝ,
        ¬ SatisfiesBilinearMuBound Finset.univ Finset.univ_nonempty fig1Node fig1Center μ := by
  intro u
  have hu_mem : u ∈ q1Space2D := q1Poly2D_mem_q1Space2D 0 0 0 (-1)
  have hu_center : u fig1Center = 0 := by
    rw [fig1Center_def]
    simp [u, q1Poly2D_apply]
  have hu_vals : ∀ j : Fin 8, u (fig1Node j) < 0 := fun j ↦ by
    rw [fig1Node_def]
    fin_cases j <;> simp [u, q1Poly2D_apply]
  have hu_min : patchMin Finset.univ Finset.univ_nonempty (fun j ↦ u (fig1Node j)) = -42 := by
    apply le_antisymm
    · refine (patchMin_le_apply Finset.univ_nonempty _ (Finset.mem_univ (1 : Fin 8))).trans ?_
      rw [fig1Node_def]
      simp [u, q1Poly2D_apply]
      norm_num
    · rw [le_patchMin_iff]
      intro j _
      rw [fig1Node_def]
      fin_cases j <;> simp [u, q1Poly2D_apply] <;> norm_num
  have hu_max : patchMax Finset.univ Finset.univ_nonempty (fun j ↦ u (fig1Node j)) = -2 := by
    apply le_antisymm
    · rw [patchMax_le_iff]
      intro j _
      rw [fig1Node_def]
      fin_cases j <;> simp [u, q1Poly2D_apply] <;> norm_num
    · refine le_trans ?_ (apply_le_patchMax Finset.univ_nonempty _ (Finset.mem_univ (0 : Fin 8)))
      rw [fig1Node_def]
      simp [u, q1Poly2D_apply]
  have hnot_weak : ¬ SatisfiesWeakBMP Finset.univ Finset.univ_nonempty fig1Node fig1Center := by
    intro hweak
    rw [satisfiesWeakBMP_def] at hweak
    have hle := (hweak u hu_mem).2
    rw [hu_center, hu_max] at hle
    norm_num at hle
  have hnot_strict :
      ¬ SatisfiesStrictBMP Finset.univ Finset.univ_nonempty fig1Node fig1Center := fun h ↦ by
    rw [satisfiesStrictBMP_def] at h
    exact hnot_weak h.1
  have hnot_bc : ¬ IsBilinearlyConvex Finset.univ fig1Node fig1Center := by
    rw [isBilinearlyConvex_iff_exists_weights]
    rintro ⟨α, hα0, hα1, hαzero⟩
    have hsum_pos : 0 < ∑ j : Fin 8, α j * (liftBilinear2D fig1Center (fig1Node j) 2) := by
      have hle : ∀ j : Fin 8, α j * 2 ≤ α j * (liftBilinear2D fig1Center (fig1Node j) 2) := by
        intro j
        refine mul_le_mul_of_nonneg_left ?_ (hα0 j (Finset.mem_univ j))
        rw [fig1Center_def, fig1Node_def, liftBilinear2D_apply_two]
        fin_cases j <;> simp <;> norm_num
      calc (0 : ℝ) < 2 := by norm_num
        _ = (∑ j : Fin 8, α j) * 2 := by rw [hα1, one_mul]
        _ = ∑ j : Fin 8, α j * 2 := Finset.sum_mul _ _ _
        _ ≤ ∑ j : Fin 8, α j * (liftBilinear2D fig1Center (fig1Node j) 2) :=
              Finset.sum_le_sum fun j _ ↦ hle j
    have hsum_zero : ∑ j : Fin 8, α j * (liftBilinear2D fig1Center (fig1Node j) 2) = 0 := by
      have hcoord := congrFun (congrArg WithLp.ofLp hαzero) 2
      simpa [Finset.sum_apply, PiLp.smul_apply, smul_eq_mul] using hcoord
    linarith
  have hnot_mu :
      ∀ μ : ℝ,
        ¬ SatisfiesBilinearMuBound Finset.univ Finset.univ_nonempty fig1Node fig1Center μ := by
    intro μ hmu
    rw [satisfiesBilinearMuBound_def] at hmu
    have hle := hmu u hu_mem
    rw [hu_center, hu_min, hu_max] at hle
    norm_num at hle
  exact ⟨hu_mem, hu_center, hu_vals, hu_min, hu_max, hnot_weak, hnot_strict, hnot_bc, hnot_mu⟩

end CounterexampleFig1

/-! ### 3. Zero-Normalized Equivalence (`lem:BMP2`) and 4-Parallelogram Counterexample -/

section LemmaBMP2

/-- Weak equivalence in `lem:BMP2` (`eq:BMP2`): `SatisfiesWeakBMP` holds iff `SatisfiesZeroBMP`
holds. -/
theorem satisfiesWeakBMP_iff_satisfiesZeroBMP {ι : Type*} {S : Finset ι} (hS : S.Nonempty)
    {x : ι → EuclideanSpace ℝ (Fin 2)} {x₀ : EuclideanSpace ℝ (Fin 2)} :
    SatisfiesWeakBMP S hS x x₀ ↔ SatisfiesZeroBMP S hS x x₀ := by
  rw [satisfiesWeakBMP_def, satisfiesZeroBMP_def]
  constructor
  · intro h p hp hp0
    have hminmax := h p hp
    rwa [hp0] at hminmax
  · intro h p hp
    let q : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ p z - p x₀
    have hq_mem : q ∈ q1Space2D :=
      Submodule.sub_mem q1Space2D hp (const_mem_q1Space2D (p x₀))
    have hq0 : q x₀ = 0 := sub_self (p x₀)
    have hq_minmax := h q hq_mem hq0
    change patchMin S hS (fun j ↦ p (x j) - p x₀) ≤ 0 ∧
      0 ≤ patchMax S hS (fun j ↦ p (x j) - p x₀) at hq_minmax
    rw [patchMin_sub_const, patchMax_sub_const, sub_nonpos, sub_nonneg] at hq_minmax
    exact hq_minmax

/-- Sharp strict equivalence repairing `lem:BMP2`: `SatisfiesStrictBMP` holds iff both
`SatisfiesZeroBMP` holds and any `p ∈ Q_1(ℝ^2)` vanishing at `x₀` attains `0` as `patchMin` or
`patchMax` only when `p` is globally constant. -/
theorem satisfiesStrictBMP_iff_strictZeroBMP {ι : Type*} {S : Finset ι} (hS : S.Nonempty)
    {x : ι → EuclideanSpace ℝ (Fin 2)} {x₀ : EuclideanSpace ℝ (Fin 2)} :
    SatisfiesStrictBMP S hS x x₀ ↔
      SatisfiesZeroBMP S hS x x₀ ∧
        ∀ p ∈ q1Space2D, p x₀ = 0 →
          (patchMin S hS (fun j ↦ p (x j)) = 0 ↔ ∃ c : ℝ, ∀ z, p z = c) ∧
            (patchMax S hS (fun j ↦ p (x j)) = 0 ↔ ∃ c : ℝ, ∀ z, p z = c) := by
  rw [satisfiesStrictBMP_def, satisfiesWeakBMP_iff_satisfiesZeroBMP]
  constructor
  · rintro ⟨hzero, hstrict⟩
    refine ⟨hzero, fun p hp hp0 ↦ ?_⟩
    obtain ⟨hmin, hmax⟩ := hstrict p hp
    rw [hp0, eq_comm] at hmin hmax
    exact ⟨hmin, hmax⟩
  · rintro ⟨hzero, hstrict⟩
    refine ⟨hzero, fun p hp ↦ ?_⟩
    let q : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ p z - p x₀
    have hq_mem : q ∈ q1Space2D :=
      Submodule.sub_mem q1Space2D hp (const_mem_q1Space2D (p x₀))
    have hq0 : q x₀ = 0 := sub_self (p x₀)
    obtain ⟨hq_min, hq_max⟩ := hstrict q hq_mem hq0
    have hq_min' : patchMin S hS (fun j ↦ q (x j)) = patchMin S hS (fun j ↦ p (x j)) - p x₀ :=
      patchMin_sub_const hS (fun j ↦ p (x j)) (p x₀)
    have hq_max' : patchMax S hS (fun j ↦ q (x j)) = patchMax S hS (fun j ↦ p (x j)) - p x₀ :=
      patchMax_sub_const hS (fun j ↦ p (x j)) (p x₀)
    have hconst_iff : (∃ c : ℝ, ∀ z, q z = c) ↔ ∃ c : ℝ, ∀ z, p z = c := by
      constructor
      · rintro ⟨c, hc⟩
        refine ⟨c + p x₀, fun z ↦ ?_⟩
        have hcz := hc z
        dsimp [q] at hcz
        linarith
      · rintro ⟨c, hc⟩
        refine ⟨c - p x₀, fun z ↦ ?_⟩
        dsimp [q]
        rw [hc z]
    constructor
    · rw [← hconst_iff, ← hq_min, hq_min', sub_eq_zero, eq_comm]
    · rw [← hconst_iff, ← hq_max, hq_max', sub_eq_zero, eq_comm]

/-- Eight neighbors `(1,0), (2,1), (1,1), (0,1), (-1,0), (-2,-1), (-1,-1), (0,-1)` of a
non-degenerate 4-parallelogram patch around `0` falsifying the literal strictness claim in
`lem:BMP2`. -/
def bmp2StrictNode : Fin 8 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![1, 0],
    WithLp.toLp 2 ![2, 1],
    WithLp.toLp 2 ![1, 1],
    WithLp.toLp 2 ![0, 1],
    WithLp.toLp 2 ![-1, 0],
    WithLp.toLp 2 ![-2, -1],
    WithLp.toLp 2 ![-1, -1],
    WithLp.toLp 2 ![0, -1]]

/-- Definitional unfolding of `bmp2StrictNode`. -/
theorem bmp2StrictNode_def :
    bmp2StrictNode =
      ![WithLp.toLp 2 ![1, 0],
        WithLp.toLp 2 ![2, 1],
        WithLp.toLp 2 ![1, 1],
        WithLp.toLp 2 ![0, 1],
        WithLp.toLp 2 ![-1, 0],
        WithLp.toLp 2 ![-2, -1],
        WithLp.toLp 2 ![-1, -1],
        WithLp.toLp 2 ![0, -1]] := by rfl

/-- The four elements around `0` in `bmp2StrictNode` are non-degenerate parallelograms with
orientation determinant `1 > 0`. -/
theorem bmp2Strict_parallelograms :
    bmp2StrictNode 1 = bmp2StrictNode 0 + bmp2StrictNode 2 ∧
      0 < det2D (bmp2StrictNode 0) (bmp2StrictNode 2) ∧
      bmp2StrictNode 3 = bmp2StrictNode 2 + bmp2StrictNode 4 ∧
      0 < det2D (bmp2StrictNode 2) (bmp2StrictNode 4) ∧
      bmp2StrictNode 5 = bmp2StrictNode 4 + bmp2StrictNode 6 ∧
      0 < det2D (bmp2StrictNode 4) (bmp2StrictNode 6) ∧
      bmp2StrictNode 7 = bmp2StrictNode 6 + bmp2StrictNode 0 ∧
      0 < det2D (bmp2StrictNode 6) (bmp2StrictNode 0) := by
  rw [bmp2StrictNode_def]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i; fin_cases i <;> norm_num
  · simp [det2D_apply]
  · ext i; fin_cases i <;> norm_num
  · simp [det2D_apply]
  · ext i; fin_cases i <;> norm_num
  · simp [det2D_apply]
  · ext i; fin_cases i <;> norm_num
  · simp [det2D_apply]

/-- Counterexample to the literal `lem:BMP2` statement: on the `Q_1`-spanning 4-parallelogram
patch `bmp2StrictNode` around `0`, `SatisfiesZeroBMP` and `SatisfiesWeakBMP` hold (since
`0 = 1/2 P(1,0) + 1/2 P(-1,0)`), yet `p(x,y) = x*y` satisfies `p(0) = 0 = patchMin` without
being constant, so `SatisfiesStrictBMP`, `IsStrictlyBilinearlyConvex`, and every `μ` bound
fail. -/
theorem lem_BMP2_strictness_counterexample :
    IsQ1Spanning Finset.univ bmp2StrictNode 0 ∧
      IsBilinearlyConvex Finset.univ bmp2StrictNode 0 ∧
      SatisfiesZeroBMP Finset.univ Finset.univ_nonempty bmp2StrictNode 0 ∧
      SatisfiesWeakBMP Finset.univ Finset.univ_nonempty bmp2StrictNode 0 ∧
      ¬ SatisfiesStrictBMP Finset.univ Finset.univ_nonempty bmp2StrictNode 0 ∧
      ¬ IsStrictlyBilinearlyConvex Finset.univ bmp2StrictNode 0 ∧
      ∀ μ : ℝ,
        ¬ SatisfiesBilinearMuBound Finset.univ Finset.univ_nonempty bmp2StrictNode 0 μ := by
  have hspan : IsQ1Spanning Finset.univ bmp2StrictNode 0 := by
    rw [isQ1Spanning_iff_forall_q1]
    intro p hp hconst
    obtain ⟨b, c, d, hcent⟩ := exists_coeff_of_mem_q1Space2D_centered hp 0
    have h0 := hconst 0 (Finset.mem_univ _)
    have h2 := hconst 2 (Finset.mem_univ _)
    have h3 := hconst 3 (Finset.mem_univ _)
    have h0' := hcent (bmp2StrictNode 0)
    have h2' := hcent (bmp2StrictNode 2)
    have h3' := hcent (bmp2StrictNode 3)
    simp only [bmp2StrictNode_def, PiLp.zero_apply, sub_zero, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons,
      Matrix.head_cons] at h0 h2 h3 h0' h2' h3'
    have hb : b = 0 := by linarith
    have hc : c = 0 := by linarith
    have hd : d = 0 := by linarith
    exact (q1Space2D_const_iff_of_centered hcent).mpr ⟨hb, hc, hd⟩
  have hbc : IsBilinearlyConvex Finset.univ bmp2StrictNode 0 := by
    rw [isBilinearlyConvex_iff_exists_weights]
    let α : Fin 8 → ℝ := fun j ↦ if j = 0 ∨ j = 4 then 1 / 2 else 0
    refine ⟨α, fun j _ ↦ ?_, ?_, ?_⟩
    · dsimp [α]; split_ifs <;> norm_num
    · rw [Fin.sum_univ_eight]
      simp [α]
      norm_num
    · rw [Fin.sum_univ_eight, bmp2StrictNode_def]
      ext i
      fin_cases i <;> simp [α, liftBilinear2D_apply_zero, liftBilinear2D_apply_one,
        liftBilinear2D_apply_two]
  have hzero : SatisfiesZeroBMP Finset.univ Finset.univ_nonempty bmp2StrictNode 0 := by
    rw [satisfiesZeroBMP_def]
    intro p hp hp0
    obtain ⟨b, c, d, hcent⟩ := exists_coeff_of_mem_q1Space2D_centered hp 0
    have hsum :
        (1 / 2 : ℝ) * p (bmp2StrictNode 0) + (1 / 2 : ℝ) * p (bmp2StrictNode 4) = 0 := by
      have h0' := hcent (bmp2StrictNode 0)
      have h4' := hcent (bmp2StrictNode 4)
      simp [bmp2StrictNode_def, hp0] at h0' h4' ⊢
      linarith
    constructor
    · rw [patchMin_def, Finset.inf'_le_iff]
      by_cases hle : p (bmp2StrictNode 0) ≤ 0
      · exact ⟨0, Finset.mem_univ _, hle⟩
      · exact ⟨4, Finset.mem_univ _, by linarith⟩
    · rw [patchMax_def, Finset.le_sup'_iff]
      by_cases hge : 0 ≤ p (bmp2StrictNode 0)
      · exact ⟨0, Finset.mem_univ _, hge⟩
      · exact ⟨4, Finset.mem_univ _, by linarith⟩
  have hweak : SatisfiesWeakBMP Finset.univ Finset.univ_nonempty bmp2StrictNode 0 :=
    (satisfiesWeakBMP_iff_satisfiesZeroBMP Finset.univ_nonempty).mpr hzero
  have hnot_strict :
      ¬ SatisfiesStrictBMP Finset.univ Finset.univ_nonempty bmp2StrictNode 0 := by
    intro hstrict
    rw [satisfiesStrictBMP_def] at hstrict
    let p := q1Poly2D 0 0 0 1
    have hp_mem : p ∈ q1Space2D := q1Poly2D_mem_q1Space2D 0 0 0 1
    have hp0 : p 0 = 0 := by simp [p, q1Poly2D_apply]
    have hp_min :
        patchMin Finset.univ Finset.univ_nonempty (fun j ↦ p (bmp2StrictNode j)) = 0 := by
      apply le_antisymm
      · refine (patchMin_le_apply Finset.univ_nonempty _ (Finset.mem_univ (0 : Fin 8))).trans ?_
        rw [bmp2StrictNode_def]
        simp [p, q1Poly2D_apply]
      · rw [le_patchMin_iff]
        intro j _
        rw [bmp2StrictNode_def]
        fin_cases j <;> simp [p, q1Poly2D_apply]
    obtain ⟨c, hc⟩ := (hstrict.2 p hp_mem).1.mp (hp0.trans hp_min.symm)
    have h0' := hc 0
    have h2' := hc (bmp2StrictNode 2)
    rw [bmp2StrictNode_def] at h2'
    simp [p, q1Poly2D_apply] at h0' h2'
    linarith
  have hnot_sbc : ¬ IsStrictlyBilinearlyConvex Finset.univ bmp2StrictNode 0 := by
    rw [isStrictlyBilinearlyConvex_def]
    rintro ⟨α, hαpos, _, hαzero⟩
    have h2 : ∑ j : Fin 8, α j * liftBilinear2D 0 (bmp2StrictNode j) 2 = 0 := by
      have hcoord := congrFun (congrArg WithLp.ofLp hαzero) 2
      simpa [Finset.sum_apply, PiLp.smul_apply, smul_eq_mul] using hcoord
    have hnonneg : ∀ j ∈ (Finset.univ : Finset (Fin 8)),
        0 ≤ α j * liftBilinear2D 0 (bmp2StrictNode j) 2 := fun j hj ↦ by
      refine mul_nonneg (hαpos j hj).le ?_
      rw [bmp2StrictNode_def, liftBilinear2D_apply_two]
      fin_cases j <;> simp
    have hterm2 :=
      (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp h2 (2 : Fin 8) (Finset.mem_univ _)
    have hval2 : liftBilinear2D 0 (bmp2StrictNode 2) 2 = 1 := by
      rw [bmp2StrictNode_def, liftBilinear2D_apply_two]
      simp
    have hα2_pos : 0 < α 2 := hαpos 2 (Finset.mem_univ _)
    rw [hval2, mul_one] at hterm2
    linarith
  have hnot_mu :
      ∀ μ : ℝ,
        ¬ SatisfiesBilinearMuBound Finset.univ Finset.univ_nonempty bmp2StrictNode 0 μ := by
    intro μ hmu
    rw [satisfiesBilinearMuBound_def] at hmu
    let q := q1Poly2D 0 0 0 (-1)
    have hq_mem : q ∈ q1Space2D := q1Poly2D_mem_q1Space2D 0 0 0 (-1)
    have hq0 : q 0 = 0 := by simp [q, q1Poly2D_apply]
    have hq_max :
        patchMax Finset.univ Finset.univ_nonempty (fun j ↦ q (bmp2StrictNode j)) = 0 := by
      apply le_antisymm
      · rw [patchMax_le_iff]
        intro j _
        rw [bmp2StrictNode_def]
        fin_cases j <;> simp [q, q1Poly2D_apply]
      · refine le_trans ?_
          (apply_le_patchMax Finset.univ_nonempty _ (Finset.mem_univ (0 : Fin 8)))
        rw [bmp2StrictNode_def]
        simp [q, q1Poly2D_apply]
    have hq_min_le :
        patchMin Finset.univ Finset.univ_nonempty (fun j ↦ q (bmp2StrictNode j)) ≤ -1 := by
      refine (patchMin_le_apply Finset.univ_nonempty _ (Finset.mem_univ (2 : Fin 8))).trans ?_
      rw [bmp2StrictNode_def]
      simp [q, q1Poly2D_apply]
    have hle := hmu q hq_mem
    rw [hq0, hq_max, max_self, sub_self, mul_zero] at hle
    have hmin_le0 :
        min 0 (patchMin Finset.univ Finset.univ_nonempty fun j ↦ q (bmp2StrictNode j)) ≤ -1 :=
      min_le_of_right_le hq_min_le
    linarith
  exact ⟨hspan, hbc, hzero, hweak, hnot_strict, hnot_sbc, hnot_mu⟩

end LemmaBMP2

/-! ### 4. Equivalence of Bilinear Maximum Principle and Bilinear Convexity (`thm:BMPiffBC`) -/

section TheoremBMPiffBC

/-- Weak part of `thm:BMPiffBC`: `SatisfiesWeakBMP` holds iff `IsBilinearlyConvex` holds. -/
theorem satisfiesWeakBMP_iff_isBilinearlyConvex {ι : Type*} {S : Finset ι} (hS : S.Nonempty)
    {x : ι → EuclideanSpace ℝ (Fin 2)} {x₀ : EuclideanSpace ℝ (Fin 2)} :
    SatisfiesWeakBMP S hS x x₀ ↔ IsBilinearlyConvex S x x₀ := by
  constructor
  · intro hweak
    by_contra hnot_bc
    rw [isBilinearlyConvex_def] at hnot_bc
    let g : ι → EuclideanSpace ℝ (Fin 3) := fun j ↦ liftBilinear2D x₀ (x j)
    let C : Set (EuclideanSpace ℝ (Fin 3)) := convexHull ℝ (g '' (S : Set ι))
    have hC_conv : Convex ℝ C := convex_convexHull ℝ _
    have hC_cpct : IsCompact C := (S.finite_toSet.image g).isCompact.convexHull
    obtain ⟨f, u, hfu1, hfu2⟩ :=
      geometric_hahn_banach_point_closed hC_conv hC_cpct.isClosed hnot_bc
    let v : EuclideanSpace ℝ (Fin 3) :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm f
    have hv_pos : ∀ j ∈ S, 0 < ⟪v, g j⟫_ℝ := fun j hj ↦ by
      have hu0 : 0 < u := by simpa using hfu1
      have hfy : u < f (g j) := hfu2 (g j) (subset_convexHull ℝ _ ⟨j, hj, rfl⟩)
      have hvw : f (g j) = ⟪v, g j⟫_ℝ := (InnerProductSpace.toDual_symm_apply).symm
      linarith
    let p : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ ⟪v, liftBilinear2D x₀ z⟫_ℝ
    have hp_mem : p ∈ q1Space2D := q1Poly_from_vec_mem x₀
    have hp0 : p x₀ = 0 := q1Poly_from_vec_apply_center v x₀
    have hp_min_pos : 0 < patchMin S hS (fun j ↦ p (x j)) := by
      obtain ⟨j, hj, hjeq⟩ := exists_mem_eq_patchMin hS (fun j ↦ p (x j))
      rw [← hjeq]
      exact hv_pos j hj
    rw [satisfiesWeakBMP_def] at hweak
    have hle := (hweak p hp_mem).1
    rw [hp0] at hle
    linarith
  · intro hbc
    rw [isBilinearlyConvex_iff_exists_weights] at hbc
    obtain ⟨α, hα0, hα1, hαzero⟩ := hbc
    rw [satisfiesWeakBMP_iff_satisfiesZeroBMP, satisfiesZeroBMP_def]
    intro p hp hp0
    obtain ⟨b, c, d, hcent⟩ := exists_coeff_of_mem_q1Space2D_centered hp x₀
    let v : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![b, c, d]
    have hp_inner : ∀ z, p z = ⟪v, liftBilinear2D x₀ z⟫_ℝ := fun z ↦ by
      rw [inner_liftBilinear2D_eq, hcent z, hp0, zero_add]
      rfl
    have hsum_p : ∑ j ∈ S, α j * p (x j) = 0 := by
      simp_rw [hp_inner]
      exact sum_weights_inner_eq_zero hαzero v
    constructor
    · have hle : patchMin S hS (fun j ↦ p (x j)) ≤ ∑ j ∈ S, α j * p (x j) := by
        calc patchMin S hS (fun j ↦ p (x j))
            = (∑ j ∈ S, α j) * patchMin S hS (fun j ↦ p (x j)) := by rw [hα1, one_mul]
          _ = ∑ j ∈ S, α j * patchMin S hS (fun j ↦ p (x j)) := Finset.sum_mul _ _ _
          _ ≤ ∑ j ∈ S, α j * p (x j) := Finset.sum_le_sum fun j hj ↦
                mul_le_mul_of_nonneg_left (patchMin_le_apply hS _ hj) (hα0 j hj)
      linarith
    · have hge : ∑ j ∈ S, α j * p (x j) ≤ patchMax S hS (fun j ↦ p (x j)) := by
        calc ∑ j ∈ S, α j * p (x j)
            ≤ ∑ j ∈ S, α j * patchMax S hS (fun j ↦ p (x j)) :=
                Finset.sum_le_sum fun j hj ↦
                  mul_le_mul_of_nonneg_left (apply_le_patchMax hS (fun j ↦ p (x j)) hj)
                    (hα0 j hj)
          _ = (∑ j ∈ S, α j) * patchMax S hS (fun j ↦ p (x j)) :=
                (Finset.sum_mul _ _ _).symm
          _ = patchMax S hS (fun j ↦ p (x j)) := by rw [hα1, one_mul]
      linarith

/-- Sharp strict equivalence in `thm:BMPiffBC`: `SatisfiesStrictBMP` holds iff the patch is
strictly bilinearly convex and `Q_1`-spanning. -/
theorem satisfiesStrictBMP_iff_isStrictlyBilinearlyConvex_and_isQ1Spanning {ι : Type*}
    {S : Finset ι} (hS : S.Nonempty)
    {x : ι → EuclideanSpace ℝ (Fin 2)} {x₀ : EuclideanSpace ℝ (Fin 2)} :
    SatisfiesStrictBMP S hS x x₀ ↔
      IsStrictlyBilinearlyConvex S x x₀ ∧ IsQ1Spanning S x x₀ := by
  constructor
  · intro hstrict
    have hweak : SatisfiesWeakBMP S hS x x₀ := (satisfiesStrictBMP_def S hS x x₀).mp hstrict |>.1
    have hbc : IsBilinearlyConvex S x x₀ :=
      (satisfiesWeakBMP_iff_isBilinearlyConvex hS).mp hweak
    have hspan : IsQ1Spanning S x x₀ := by
      rw [isQ1Spanning_iff_forall_q1]
      intro p hp hconst
      have hmin : patchMin S hS (fun j ↦ p (x j)) = p x₀ := by
        apply le_antisymm
        · have ⟨j, hj⟩ := hS
          exact (patchMin_le_apply hS _ hj).trans (hconst j hj).le
        · rw [le_patchMin_iff]
          intro j hj
          exact (hconst j hj).ge
      rw [satisfiesStrictBMP_def] at hstrict
      exact (hstrict.2 p hp).1.mp hmin.symm
    rcases isStrictlyBilinearlyConvex_or_exists_nonneg_pos_of_isBilinearlyConvex hS hbc with
        hsbc | ⟨v, hv_nonneg, j₀, hj₀, hv_pos⟩
    · exact ⟨hsbc, hspan⟩
    · exfalso
      let p : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ ⟪v, liftBilinear2D x₀ z⟫_ℝ
      have hp_mem : p ∈ q1Space2D := q1Poly_from_vec_mem x₀
      have hp0 : p x₀ = 0 := q1Poly_from_vec_apply_center v x₀
      have hmin_eq : p x₀ = patchMin S hS (fun j ↦ p (x j)) := by
        rw [hp0]
        symm
        apply le_antisymm
        · rw [satisfiesWeakBMP_def] at hweak
          simpa [hp0] using (hweak p hp_mem).1
        · rw [le_patchMin_iff]
          exact hv_nonneg
      rw [satisfiesStrictBMP_def] at hstrict
      obtain ⟨c, hc⟩ := (hstrict.2 p hp_mem).1.mp hmin_eq
      have h0 := hc x₀
      have hj0 := hc (x j₀)
      rw [hp0] at h0
      dsimp [p] at hj0
      linarith
  · rintro ⟨hsbc, hspan⟩
    have hweak : SatisfiesWeakBMP S hS x x₀ :=
      (satisfiesWeakBMP_iff_isBilinearlyConvex hS).mpr hsbc.isBilinearlyConvex
    rw [satisfiesStrictBMP_iff_strictZeroBMP hS]
    refine ⟨(satisfiesWeakBMP_iff_satisfiesZeroBMP hS).mp hweak, fun p hp hp0 ↦ ?_⟩
    obtain ⟨α, hαpos, hα1, hαzero⟩ := (isStrictlyBilinearlyConvex_def S x x₀).mp hsbc
    obtain ⟨b, c, d, hcent⟩ := exists_coeff_of_mem_q1Space2D_centered hp x₀
    let v : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![b, c, d]
    have hp_inner : ∀ z, p z = ⟪v, liftBilinear2D x₀ z⟫_ℝ := fun z ↦ by
      rw [inner_liftBilinear2D_eq, hcent z, hp0, zero_add]
      rfl
    have hsum_p : ∑ j ∈ S, α j * p (x j) = 0 := by
      simp_rw [hp_inner]
      exact sum_weights_inner_eq_zero hαzero v
    constructor
    · constructor
      · intro hmin
        have hnonneg : ∀ j ∈ S, 0 ≤ α j * p (x j) := fun j hj ↦
          mul_nonneg (hαpos j hj).le (hmin ▸ patchMin_le_apply hS _ hj)
        have hall0 : ∀ j ∈ S, p (x j) = p x₀ := fun j hj ↦ by
          have hterm := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum_p j hj
          have hpx : p (x j) = 0 := (mul_eq_zero.mp hterm).resolve_left (hαpos j hj).ne'
          exact hpx.trans hp0.symm
        exact (isQ1Spanning_iff_forall_q1.mp hspan) p hp hall0
      · rintro ⟨k, hk⟩
        have hk0 : k = 0 := by simpa [hp0] using (hk x₀).symm
        have hconst0 : ∀ z, p z = 0 := fun z ↦ (hk z).trans hk0
        apply le_antisymm
        · have ⟨j, hj⟩ := hS
          exact (patchMin_le_apply hS _ hj).trans (hconst0 (x j)).le
        · rw [le_patchMin_iff]
          intro j _
          exact (hconst0 (x j)).ge
    · constructor
      · intro hmax
        have hsum_neg : ∑ j ∈ S, α j * (-p (x j)) = 0 := by
          simp_rw [mul_neg, Finset.sum_neg_distrib, hsum_p, neg_zero]
        have hnonneg : ∀ j ∈ S, 0 ≤ α j * (-p (x j)) := fun j hj ↦
          mul_nonneg (hαpos j hj).le
            (neg_nonneg.mpr (hmax ▸ apply_le_patchMax hS (fun j ↦ p (x j)) hj))
        have hall0 : ∀ j ∈ S, p (x j) = p x₀ := fun j hj ↦ by
          have hterm := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum_neg j hj
          have hneg : -p (x j) = 0 := (mul_eq_zero.mp hterm).resolve_left (hαpos j hj).ne'
          exact (neg_eq_zero.mp hneg).trans hp0.symm
        exact (isQ1Spanning_iff_forall_q1.mp hspan) p hp hall0
      · rintro ⟨k, hk⟩
        have hk0 : k = 0 := by simpa [hp0] using (hk x₀).symm
        have hconst0 : ∀ z, p z = 0 := fun z ↦ (hk z).trans hk0
        apply le_antisymm
        · rw [patchMax_le_iff]
          intro j _
          exact (hconst0 (x j)).le
        · have ⟨j, hj⟩ := hS
          exact (hconst0 (x j)).ge.trans (apply_le_patchMax hS (fun j ↦ p (x j)) hj)

/-- Under `IsQ1Spanning`, `SatisfiesStrictBMP` is equivalent to `IsStrictlyBilinearlyConvex`. -/
theorem satisfiesStrictBMP_iff_isStrictlyBilinearlyConvex_of_isQ1Spanning {ι : Type*}
    {S : Finset ι} (hS : S.Nonempty)
    {x : ι → EuclideanSpace ℝ (Fin 2)} {x₀ : EuclideanSpace ℝ (Fin 2)}
    (hspan : IsQ1Spanning S x x₀) :
    SatisfiesStrictBMP S hS x x₀ ↔ IsStrictlyBilinearlyConvex S x x₀ := by
  rw [satisfiesStrictBMP_iff_isStrictlyBilinearlyConvex_and_isQ1Spanning hS]
  exact and_iff_left hspan

end TheoremBMPiffBC

/-! ### 5. Explicit Geometric Limiter Parameter (`general_formula`) -/

section GeneralFormula

/-- If `T` has at least two elements and positive weights summing to at most `1`, then
`1 / α_min - 1 > 0`. -/
theorem one_div_inf_sub_one_pos_of_one_lt_card {ι : Type*} {T : Finset ι} (hT : T.Nonempty)
    {α : ι → ℝ} (hα_pos : ∀ j ∈ T, 0 < α j) (hα_sum : ∑ j ∈ T, α j ≤ 1)
    (hcard : 1 < T.card) :
    0 < 1 / T.inf' hT α - 1 := by
  classical
  obtain ⟨k, hkT, hk_eq⟩ := Finset.exists_mem_eq_inf' hT α
  have hrest : (T.erase k).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro he
    have hc : (T.erase k).card = 0 := by rw [he, Finset.card_empty]
    rw [Finset.card_erase_of_mem hkT] at hc
    omega
  obtain ⟨m, hm⟩ := hrest
  have hmT : m ∈ T := Finset.mem_of_mem_erase hm
  have hmk : m ≠ k := Finset.ne_of_mem_erase hm
  have hle2 : α k + α m ≤ ∑ j ∈ T, α j := by
    have hsub : ({k, m} : Finset ι) ⊆ T := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    have hsum2 := Finset.sum_le_sum_of_subset_of_nonneg (f := α) hsub fun j hj _ ↦
      (hα_pos j hj).le
    simpa [Finset.sum_pair hmk.symm] using hsum2
  have hk_lt_one : α k < 1 := by linarith [hα_pos m hmT]
  have hk_pos : 0 < α k := hα_pos k hkT
  rw [hk_eq, sub_pos, lt_div_iff₀ hk_pos, one_mul]
  exact hk_lt_one

/-- Formalization of `general_formula`: if convex weights `{α_j}_{j ∈ S}` represent `0` in `ℝ³`
and every `p ∈ Q_1(ℝ^2)` attains its patch minimum over `S` inside the support
`T = {j ∈ S | α_j > 0}`, then `μ = 1 / (min_{j ∈ T} α_j) - 1 ≥ 0` satisfies
`SatisfiesBilinearMuBound S hS x x₀ μ`. -/
theorem mu_bound_of_bilinearlyConvex_of_min_in_support {ι : Type*} {S T : Finset ι}
    (hS : S.Nonempty) (hT : T.Nonempty)
    {x : ι → EuclideanSpace ℝ (Fin 2)} {x₀ : EuclideanSpace ℝ (Fin 2)}
    {α : ι → ℝ} (hα_nonneg : ∀ j ∈ S, 0 ≤ α j) (hα_sum : ∑ j ∈ S, α j = 1)
    (hα_zero : ∑ j ∈ S, α j • liftBilinear2D x₀ (x j) = 0)
    (hT_mem : ∀ j, j ∈ T ↔ j ∈ S ∧ 0 < α j)
    (hmin : ∀ p ∈ q1Space2D,
      ∃ k ∈ T, p (x k) = patchMin S hS (fun j ↦ p (x j))) :
    0 ≤ 1 / T.inf' hT α - 1 ∧
      SatisfiesBilinearMuBound S hS x x₀ (1 / T.inf' hT α - 1) := by
  classical
  have hT_sub : T ⊆ S := fun j hj ↦ ((hT_mem j).mp hj).1
  have hα_T_pos : ∀ j ∈ T, 0 < α j := fun j hj ↦ ((hT_mem j).mp hj).2
  have hinf_pos : 0 < T.inf' hT α := (Finset.lt_inf'_iff hT).mpr hα_T_pos
  have hinf_le_one : T.inf' hT α ≤ 1 := by
    obtain ⟨j₀, hj₀⟩ := hT
    have hj₀_S : j₀ ∈ S := hT_sub hj₀
    have hle_sum : α j₀ ≤ ∑ j ∈ S, α j :=
      Finset.single_le_sum (fun j hj ↦ hα_nonneg j hj) hj₀_S
    exact (Finset.inf'_le α hj₀).trans (hle_sum.trans hα_sum.le)
  have hμ_nonneg : 0 ≤ 1 / T.inf' hT α - 1 := by
    rw [sub_nonneg, le_div_iff₀ hinf_pos, one_mul]
    exact hinf_le_one
  refine ⟨hμ_nonneg, ?_⟩
  have hbc : IsBilinearlyConvex S x x₀ :=
    (isBilinearlyConvex_iff_exists_weights S x x₀).mpr ⟨α, hα_nonneg, hα_sum, hα_zero⟩
  have hweak : SatisfiesWeakBMP S hS x x₀ :=
    (satisfiesWeakBMP_iff_isBilinearlyConvex hS).mpr hbc
  rw [satisfiesBilinearMuBound_def]
  intro p hp
  have hminmax := (satisfiesWeakBMP_def S hS x x₀).mp hweak p hp
  rw [min_eq_right hminmax.1, max_eq_right hminmax.2]
  let q : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ p z - p x₀
  have hq_mem : q ∈ q1Space2D :=
    Submodule.sub_mem q1Space2D hp (const_mem_q1Space2D (p x₀))
  have hq0 : q x₀ = 0 := sub_self (p x₀)
  obtain ⟨b, c, d, hcent⟩ := exists_coeff_of_mem_q1Space2D_centered hq_mem x₀
  let v : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![b, c, d]
  have hq_inner : ∀ z, q z = ⟪v, liftBilinear2D x₀ z⟫_ℝ := fun z ↦ by
    rw [inner_liftBilinear2D_eq, hcent z, hq0, zero_add]
    rfl
  have hsum_q : ∑ j ∈ S, α j * q (x j) = 0 := by
    simp_rw [hq_inner]
    exact sum_weights_inner_eq_zero hα_zero v
  obtain ⟨k, hkT, hk_eq⟩ := hmin p hp
  have hkS : k ∈ S := hT_sub hkT
  have hαk_pos : 0 < α k := hα_T_pos k hkT
  have hinf_le_k : T.inf' hT α ≤ α k := Finset.inf'_le α hkT
  let M : ℝ := patchMax S hS (fun j ↦ p (x j)) - p x₀
  have hM_nonneg : 0 ≤ M := sub_nonneg.mpr hminmax.2
  have hq_le_M : ∀ j ∈ S, q (x j) ≤ M := fun j hj ↦
    sub_le_sub_right (apply_le_patchMax hS (fun i ↦ p (x i)) hj) (p x₀)
  have hsum_split :
      α k * q (x k) + ∑ j ∈ S.erase k, α j * q (x j) = 0 := by
    rw [← hsum_q]
    exact Finset.add_sum_erase S (fun j ↦ α j * q (x j)) hkS
  have hsum_erase_weights : ∑ j ∈ S.erase k, α j = 1 - α k := by
    have hadd := Finset.add_sum_erase S α hkS
    linarith
  have herase_le :
      ∑ j ∈ S.erase k, α j * q (x j) ≤ (1 - α k) * M := by
    calc ∑ j ∈ S.erase k, α j * q (x j)
        ≤ ∑ j ∈ S.erase k, α j * M := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hjS := Finset.mem_of_mem_erase hj
            exact mul_le_mul_of_nonneg_left (hq_le_M j hjS) (hα_nonneg j hjS)
      _ = (∑ j ∈ S.erase k, α j) * M := (Finset.sum_mul _ _ _).symm
      _ = (1 - α k) * M := by rw [hsum_erase_weights]
  have hneg_qk_le : α k * (-q (x k)) ≤ (1 - α k) * M := by linarith
  have hdiv_k : -q (x k) ≤ (1 / α k - 1) * M := by
    have h1 : -q (x k) ≤ ((1 - α k) / α k) * M := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hαk_pos]
      linarith
    have h2 : (1 - α k) / α k = 1 / α k - 1 := by field_simp [hαk_pos.ne']
    rwa [← h2]
  have hrecip_le : 1 / α k - 1 ≤ 1 / T.inf' hT α - 1 :=
    sub_le_sub_right (one_div_le_one_div_of_le hinf_pos hinf_le_k) 1
  have hbound : -q (x k) ≤ (1 / T.inf' hT α - 1) * M :=
    hdiv_k.trans (mul_le_mul_of_nonneg_right hrecip_le hM_nonneg)
  have hlhs : -q (x k) = p x₀ - patchMin S hS (fun j ↦ p (x j)) := by
    dsimp [q]
    rw [hk_eq]
    ring
  rwa [hlhs] at hbound

/-- Unconditional specialization of `general_formula` for strictly bilinearly convex patches
(`T = S`). -/
theorem mu_bound_of_strictlyBilinearlyConvex {ι : Type*} {S : Finset ι} (hS : S.Nonempty)
    {x : ι → EuclideanSpace ℝ (Fin 2)} {x₀ : EuclideanSpace ℝ (Fin 2)}
    {α : ι → ℝ} (hα_pos : ∀ j ∈ S, 0 < α j) (hα_sum : ∑ j ∈ S, α j = 1)
    (hα_zero : ∑ j ∈ S, α j • liftBilinear2D x₀ (x j) = 0) :
    0 ≤ 1 / S.inf' hS α - 1 ∧
      SatisfiesBilinearMuBound S hS x x₀ (1 / S.inf' hS α - 1) := by
  refine mu_bound_of_bilinearlyConvex_of_min_in_support hS hS
    (fun j hj ↦ (hα_pos j hj).le) hα_sum hα_zero
    (fun j ↦ ⟨fun hj ↦ ⟨hj, hα_pos j hj⟩, fun ⟨hj, _⟩ ↦ hj⟩) ?_
  intro p _
  exact exists_mem_eq_patchMin hS (fun j ↦ p (x j))

end GeneralFormula

/-! ### 6. Existence of `μ > 0` (`Prop:Existence`) and 3-Quad Counterexample -/

section PropExistence

/-- Sharp unconditional version of `Prop:Existence`: a finite constant `μ > 0` satisfying
`SatisfiesBilinearMuBound` exists if and only if the patch is strictly bilinearly convex. -/
theorem exists_mu_iff_isStrictlyBilinearlyConvex {ι : Type*} {S : Finset ι} (hS : S.Nonempty)
    {x : ι → EuclideanSpace ℝ (Fin 2)} {x₀ : EuclideanSpace ℝ (Fin 2)} :
    (∃ μ : ℝ, 0 < μ ∧ SatisfiesBilinearMuBound S hS x x₀ μ) ↔
      IsStrictlyBilinearlyConvex S x x₀ := by
  constructor
  · rintro ⟨μ, hμ_pos, hmu⟩
    have hzero : SatisfiesZeroBMP S hS x x₀ := by
      rw [satisfiesZeroBMP_def]
      intro p hp hp0
      have hpos_max : ∀ q ∈ q1Space2D, q x₀ = 0 →
          0 ≤ patchMax S hS (fun j ↦ q (x j)) := by
        intro q hq hq0
        by_contra hlt
        push Not at hlt
        have hmin_lt : patchMin S hS (fun j ↦ q (x j)) < 0 :=
          (patchMin_le_patchMax hS _).trans_lt hlt
        have hle := (satisfiesBilinearMuBound_def S hS x x₀ μ).mp hmu q hq
        rw [hq0, max_eq_left hlt.le, min_eq_right hmin_lt.le, sub_self, mul_zero] at hle
        linarith
      constructor
      · have hneg := hpos_max (-p) (Submodule.neg_mem q1Space2D hp) (by simp [hp0])
        have hmin_neg : patchMax S hS (fun j ↦ (-p) (x j)) =
            -patchMin S hS (fun j ↦ p (x j)) := by
          simp [patchMax_neg]
        rw [hmin_neg, neg_nonneg] at hneg
        exact hneg
      · exact hpos_max p hp hp0
    have hweak : SatisfiesWeakBMP S hS x x₀ :=
      (satisfiesWeakBMP_iff_satisfiesZeroBMP hS).mpr hzero
    have hbc : IsBilinearlyConvex S x x₀ :=
      (satisfiesWeakBMP_iff_isBilinearlyConvex hS).mp hweak
    rcases isStrictlyBilinearlyConvex_or_exists_nonneg_pos_of_isBilinearlyConvex hS hbc with
        hsbc | ⟨v, hv_nonneg, j₀, hj₀, hv_pos⟩
    · exact hsbc
    · exfalso
      let p : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ -⟪v, liftBilinear2D x₀ z⟫_ℝ
      have hp_mem : p ∈ q1Space2D :=
        Submodule.neg_mem q1Space2D (q1Poly_from_vec_mem x₀)
      have hp0 : p x₀ = 0 := by
        dsimp [p]
        rw [q1Poly_from_vec_apply_center, neg_zero]
      have hp_nonpos : ∀ j ∈ S, p (x j) ≤ 0 := fun j hj ↦ neg_nonpos.mpr (hv_nonneg j hj)
      have hp_max_le : patchMax S hS (fun j ↦ p (x j)) ≤ 0 :=
        (patchMax_le_iff hS).mpr hp_nonpos
      have hp_min_lt : patchMin S hS (fun j ↦ p (x j)) < 0 :=
        (patchMin_le_apply hS _ hj₀).trans_lt (neg_lt_zero.mpr hv_pos)
      have hle := (satisfiesBilinearMuBound_def S hS x x₀ μ).mp hmu p hp_mem
      rw [hp0, max_eq_left hp_max_le, min_eq_right hp_min_lt.le, sub_self, mul_zero] at hle
      linarith
  · intro hsbc
    obtain ⟨α, hαpos, hαsum, hαzero⟩ := (isStrictlyBilinearlyConvex_def S x x₀).mp hsbc
    obtain ⟨hμ_nonneg, hmu⟩ := mu_bound_of_strictlyBilinearlyConvex hS hαpos hαsum hαzero
    refine ⟨max 1 (1 / S.inf' hS α - 1), lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
    exact hmu.mono hS (le_max_right _ _)

/-- Conditional form of `Prop:Existence` matching the paper's full-rank regime: under
`IsQ1Spanning`, existence of `μ > 0` satisfying `SatisfiesBilinearMuBound` holds iff
`SatisfiesStrictBMP` holds. -/
theorem prop_existence_of_isQ1Spanning {ι : Type*} {S : Finset ι} (hS : S.Nonempty)
    {x : ι → EuclideanSpace ℝ (Fin 2)} {x₀ : EuclideanSpace ℝ (Fin 2)}
    (hspan : IsQ1Spanning S x x₀) :
    (∃ μ : ℝ, 0 < μ ∧ SatisfiesBilinearMuBound S hS x x₀ μ) ↔
      SatisfiesStrictBMP S hS x x₀ := by
  rw [exists_mu_iff_isStrictlyBilinearlyConvex hS,
    satisfiesStrictBMP_iff_isStrictlyBilinearlyConvex_of_isQ1Spanning hS hspan]

/-- Six neighbors `(1,0), (-1,2), (-1,1), (-2,0), (-1,-1), (-1,-2)` of an admissible
three-convex-quad patch around `0` where `IsStrictlyBilinearlyConvex` holds yet `IsQ1Spanning`
and `SatisfiesStrictBMP` fail. -/
def threeQuadNode : Fin 6 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![1, 0],
    WithLp.toLp 2 ![-1, 2],
    WithLp.toLp 2 ![-1, 1],
    WithLp.toLp 2 ![-2, 0],
    WithLp.toLp 2 ![-1, -1],
    WithLp.toLp 2 ![-1, -2]]

/-- Definitional unfolding of `threeQuadNode`. -/
theorem threeQuadNode_def :
    threeQuadNode =
      ![WithLp.toLp 2 ![1, 0],
        WithLp.toLp 2 ![-1, 2],
        WithLp.toLp 2 ![-1, 1],
        WithLp.toLp 2 ![-2, 0],
        WithLp.toLp 2 ![-1, -1],
        WithLp.toLp 2 ![-1, -2]] := by rfl

/-- The three quadrilaterals `(0, q₀, q₁, q₂)`, `(0, q₂, q₃, q₄)`, and `(0, q₄, q₅, q₀)` around
`0` are strictly convex quadrilaterals (all twelve consecutive edge determinants are strictly
positive). -/
theorem threeQuad_convex_quads :
    (0 < det2D (threeQuadNode 0) (threeQuadNode 1 - threeQuadNode 0) ∧
      0 < det2D (threeQuadNode 1 - threeQuadNode 0) (threeQuadNode 2 - threeQuadNode 1) ∧
      0 < det2D (threeQuadNode 2 - threeQuadNode 1) (-threeQuadNode 2) ∧
      0 < det2D (-threeQuadNode 2) (threeQuadNode 0)) ∧
      (0 < det2D (threeQuadNode 2) (threeQuadNode 3 - threeQuadNode 2) ∧
        0 < det2D (threeQuadNode 3 - threeQuadNode 2) (threeQuadNode 4 - threeQuadNode 3) ∧
        0 < det2D (threeQuadNode 4 - threeQuadNode 3) (-threeQuadNode 4) ∧
        0 < det2D (-threeQuadNode 4) (threeQuadNode 2)) ∧
      (0 < det2D (threeQuadNode 4) (threeQuadNode 5 - threeQuadNode 4) ∧
        0 < det2D (threeQuadNode 5 - threeQuadNode 4) (threeQuadNode 0 - threeQuadNode 5) ∧
        0 < det2D (threeQuadNode 0 - threeQuadNode 5) (-threeQuadNode 0) ∧
        0 < det2D (-threeQuadNode 0) (threeQuadNode 4)) := by
  rw [threeQuadNode_def]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;>
    simp [det2D_apply] <;> norm_num

/-- Counterexample to the unconditional `Prop:Existence` equivalence (and unconditional strict
part of `thm:BMPiffBC`): on the strictly convex 3-quad patch `threeQuadNode` around `0`,
`IsStrictlyBilinearlyConvex` holds with positive weights `(5/9, 1/12, 1/12, 1/9, 1/12, 1/12)` and
`μ = 11 > 0` satisfies `SatisfiesBilinearMuBound`, yet `IsQ1Spanning` and `SatisfiesStrictBMP`
fail on the non-constant bilinear polynomial `p(x,y) = y + x*y`. -/
theorem prop_existence_three_quad_counterexample :
    IsStrictlyBilinearlyConvex Finset.univ threeQuadNode 0 ∧
      (0 < (11 : ℝ) ∧
        SatisfiesBilinearMuBound Finset.univ Finset.univ_nonempty threeQuadNode 0 11) ∧
      ¬ IsQ1Spanning Finset.univ threeQuadNode 0 ∧
      ¬ SatisfiesStrictBMP Finset.univ Finset.univ_nonempty threeQuadNode 0 := by
  let α : Fin 6 → ℝ := ![5 / 9, 1 / 12, 1 / 12, 1 / 9, 1 / 12, 1 / 12]
  have hα_pos : ∀ j ∈ (Finset.univ : Finset (Fin 6)), 0 < α j := fun j _ ↦ by
    fin_cases j <;> simp [α]
  have hα_sum : ∑ j : Fin 6, α j = 1 := by
    rw [Fin.sum_univ_six]
    simp [α]
    norm_num
  have hα_zero : ∑ j : Fin 6, α j • liftBilinear2D 0 (threeQuadNode j) = 0 := by
    rw [Fin.sum_univ_six, threeQuadNode_def]
    ext i
    fin_cases i <;>
      norm_num [α, liftBilinear2D_apply_zero, liftBilinear2D_apply_one,
        liftBilinear2D_apply_two]
  have hsbc : IsStrictlyBilinearlyConvex Finset.univ threeQuadNode 0 :=
    (isStrictlyBilinearlyConvex_def Finset.univ threeQuadNode 0).mpr
      ⟨α, hα_pos, hα_sum, hα_zero⟩
  have hinf : (Finset.univ : Finset (Fin 6)).inf' Finset.univ_nonempty α = 1 / 12 := by
    apply le_antisymm
    · refine (Finset.inf'_le α (Finset.mem_univ (1 : Fin 6))).trans ?_
      simp [α]
    · rw [Finset.le_inf'_iff]
      intro j _
      fin_cases j <;> simp [α] <;> norm_num
  have hmu11 : SatisfiesBilinearMuBound Finset.univ Finset.univ_nonempty threeQuadNode 0 11 := by
    have hbound := (mu_bound_of_strictlyBilinearlyConvex Finset.univ_nonempty
      hα_pos hα_sum hα_zero).2
    rw [hinf] at hbound
    norm_num at hbound
    exact hbound
  let p := q1Poly2D 0 0 1 1
  have hp_mem : p ∈ q1Space2D := q1Poly2D_mem_q1Space2D 0 0 1 1
  have hp0 : p 0 = 0 := by simp [p, q1Poly2D_apply]
  have hp_nodes : ∀ j : Fin 6, p (threeQuadNode j) = 0 := fun j ↦ by
    rw [threeQuadNode_def]
    fin_cases j <;> simp [p, q1Poly2D_apply]
  have hp_not_const : ¬ ∃ c : ℝ, ∀ z, p z = c := by
    rintro ⟨c, hc⟩
    have h0' := hc 0
    have h1' := hc (WithLp.toLp 2 ![0, 1])
    simp [p, q1Poly2D_apply] at h0' h1'
    linarith
  have hnot_span : ¬ IsQ1Spanning Finset.univ threeQuadNode 0 := by
    rw [isQ1Spanning_iff_forall_q1]
    intro hspan
    exact hp_not_const (hspan p hp_mem fun j _ ↦ (hp_nodes j).trans hp0.symm)
  have hnot_strict :
      ¬ SatisfiesStrictBMP Finset.univ Finset.univ_nonempty threeQuadNode 0 := by
    intro hstrict
    rw [satisfiesStrictBMP_iff_isStrictlyBilinearlyConvex_and_isQ1Spanning Finset.univ_nonempty]
      at hstrict
    exact hnot_span hstrict.2
  exact ⟨hsbc, ⟨by norm_num, hmu11⟩, hnot_span, hnot_strict⟩

end PropExistence

end Papers.arxiv_2609_16830

end
